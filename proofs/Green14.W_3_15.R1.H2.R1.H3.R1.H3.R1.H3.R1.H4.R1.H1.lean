import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H3.R1.H4.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` red, the next red cell at `p` and all cells strictly between blue,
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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val = 217 ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | hxm
    · dsimp only at h108; subst h108; exact hr108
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
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR119 : Nat := 0x801010000000000000000000000000
def rootB119 : Nat := 0x20000000000000000000000027fe480000000000000000000000000

lemma r_bits119 : ∀ x : Fin 218, Bit rootR119 x.val → x.val = 108 ∨ x.val = 119 ∨ x.val ∈ ([100] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits119 : ∀ x : Fin 218, Bit rootB119 x.val → (108 < x.val ∧ x.val < 119) ∨ x.val = 217 ∨ x.val ∈ ([106, 121, 103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed119 : ClosedState 218 (rootR119, rootB119) :=
(br 122
(br 133
(br 101
(br 123
(br 85
(k 7 10 0x4c9ccbf2bc4b56a8f1324a96105d1b662993054a4b44ee3a96c6d6b69232a088b9cd660e7196089bc652916652cb6c20af1ce5b1725ab58d8c121a96898a163a999cd4c282734b84296ad72bc4c9ce624c54a77)
(br 76
(k 7 10 0x4d5314a48b8972cd31156530d0b72ce9221a9bce45788f48c6e6227e83966814a457cde8240c7f25c3ea248dcc498897a7acde31d0b52bc9e2d4a52ccaf3093107b2ccea52d85524c5411665694b614b8ad2c298abcb7153a0a62b3398ad2dc4bacc59abde32d)
(br 139
(k 6 8 0xb72cc5994a931662d48ca14c1528b321f3154a3c469224c4c147abc30a5a1cc5a9668fa29332cd4394899a86a2a461a97)
(k 7 10 0x91073378f6971521f5625295a4b56a931074986ba55665295e6316186a5a2a496a94ad37856ab2a0cb4fa1f45794b2d2b612750a95b898aa44c52f5a982a54791d2a49fab46ba95264b50d21a9cc752f3b0954192e2b526598932945995e9c90a7da087d11e21526b111ea51260a93ebc52ead07d4bacc3eabe6614b2d2b61329))))
(br 95
(k 7 11 0x2ac244de1231b8b91b4cc74558ab26e5a305171829986a5426cbb25c3dabe6646c972be2e20ebb25c2ecc6af4ca344292a4c842a7cce24c993f92e2349957ab426c9f488f18782a60f1b3f860cdc41936b78182b9e25889917c7b54cc4c12c64982ba6e67075d93340d0d1528112d949438ebc52e26c4a67e4a6667b1094c98d5e7d)
(br 88
(k 7 13 0x23a5aa4a304b36b88ea142d51786925262a8dd494a2f598eaa48ebc4cf1b15a23cab3c6ba24cab0d7a489310ab354c6c59bc63b0f16a13e1ed37232ba4955278a0c43eba7898cfa2a4f146abc1668f928b6ccc83c6d1a43cf122ea4883a2e7d5487d59c6e3a1f298a2f1b0fa4d95e60cce1abb03da6c92a529f338a79fe4d9ec7fa94ee27c911765aa6d6e2d49f136750b333d7c424f65289159ca5af03)
(br 151
(k 6 9 0x78a4cb325a56a1a4b486ad478ab4ee252869e2ad2d51b331ae5b9233fc6c559374f89b246ab3b90d16a1e55a425567715a5a9293ca352e2643ea4446a5d6f03)
(k 7 11 0x55c3d1b21e8d9f491a370d16a398ab548ab4b961265772d12e55855a5d6a25b3120e4b9f50d5d9c4869661667340c46a1a975aa044b95a26c995d84b92d6612f315abc45d939117479cd0322ebb25c96c113e3c4a933a06132608ff4fcb5762d4bb2045abc51b67)))))
(br 89
(br 48
(br 86
(br 160
(k 6 10 0x44d2f05bcfd1626d2e55d5e44c79334e72904bc4cba22f4b43d3f41cf24cc92c3d628f14b96a720ff2d83bc4929253a92515d58c76761649fd2466a26579b652c7)
(br 61
(k 6 11 0x58ccd0735c94bdc7b8af9983f916f71eeaf948af5c4458fe57ca4998d95c898f25149aa52a1668997b9cc1fcaf839ee8f2724ce5a4e63a1334f1173394bc44a53b45899a4b4b2770f47936c7)
(k 7 10 0xfe39ca49cbc445b1c2e86f3c933589294e52f7ba3c52d0f3dd1e14f7b8f799ca5e22528b0de8f6394915e7bca48ea52f115e879194a5ee8f11e45b1f0639031e6b013c4f22bc97212c712ef1898479d4992dc41a7dee22c7331c22d8e4fa8496a52f166929252f112e21a6f45b1c4663a4365227cf79aa3d6357)))
(k 7 12 0x47425ecd99ca52d0af31cfb390af31cfa66c94949e27b949272a4bdc4a6aa3e68a27e6acd8da1458886c5dee27294c349cc74b08f21d5ee52cb0a94b52ecb60e25a97974790fab192a3c4884fd1b589ef1d428c72367bc741752254cb4fa27c8b25a4d6524a64a9125292aa59ab701cdee5335c949ee3de372f968839498dbde3a12d7ba5f612d61a9908f31cfa10247a36b5968631ec7cad61ac1))
(br 169
(br 141
(br 102
(k 6 8 0x4a53912b2507b24cce284de276672fa9a9cd3e850ae3793e424731e2af31cf6ad1224a64a84839a462eb7)
(k 7 9 0xc11ee6ba645f8c735d2b25182b50afa48c12c34b48c5c5aa720faa92fe4a53cd729e1f536bf22ef7428399566bbdd331d14f1eec13e85896148a3c488734ab062e5a8d70d7398ce950ce57afca5a6af74cc34809e21ccc13c52a1cdee1fcf121562163290e66395f332023052a5f9632529709264f6ad))
(br 131
(k 4 5 0x63ca43365217ec157ccc8e94112b3326652f7)
(br 146
(k 6 11 0x6ba648ba3c3cab6965f99aaf1824748987526448c5d2b2d47aec3c99a1ccd72dd5622e952c51f0f01bd1e959692d2be6f2fc2551f0f3e823e96792fcb10de955686f2dd9ac7)
(k 7 9 0xaf16a8490c63896b361e4a5ee73057132737baae1ef33264999335778850932af35cc7a0ce4668e60fa8522e4ca444a5393e92d10b394c9cdee4258eb70fe639ee246f7399760f78cccc4263335044cfac7a59131321ce2e955dcb6ae1ef19232ad43418f13a09135acb672c1))))
(br 37
(br 180
(k 7 11 0x898c758863cb52a8f11e7887d3358e19a911b485272929f6523de2e1f5130faf74cadc4a59a868bb19b0d132730bb4aa3c3e92ac7969314a5e24a4b5265ef070fa1f51e4b44e65a7d6384ccfa5ad7c96aca9aa647bc5e1ac1)
(br 191
(k 7 12 0x1174fcaf3dc5b8732ee2e7bcb48b9ae5b8cd57896c1d7635cb781907091668a93eadcad7bca4578c15d91741c60b5e6635c2fd32b78189916e4ca4445ac452d3331305ef0d22e4b43dca445933397b856a728b2656e26494932f72be0ef112222d0a143393e8949bd0929696a2c0f28b668e642d0422d4339568bf1be0e0a13e8379d52b2d6084793352cfb5f1334e6be22c3eb06961f46f96cee4ac7)
(br 131
(k 6 9 0x92b1d2916266c34509224c4a5b061a1bc2894225d82489f58f2d26233652294ad2546392e244ce7d2665af12525a90d2dd32f7)
(k 7 11 0xcd5084ba3d63290336af0d31d4222666d5cc707d28932f778ce44b61a19b0315a368fa40d0af7948a118e244a1949f46389da461a78a528b25a45a264a4f17ba6672b72268b9ee232ad1f40fb13abcb58e525312af2d2273986b045699a52d1e2bf332af3b15a6695f96d2d8f25))))
(br 180
(br 26
(k 6 10 0x8396e6087d6389918e7d5f9072dc8d87d39a65ef2d1034a4c792a0e2644cbdc42ac6371d1323e8b7265e22641e5f2b560c3496a4a10a5394896c5c48ca463c956ecd)
(k 7 12 0x123132663eac45887d2d5ee35cbf42c6c4f8b1378cd09128672929f4f63c51b42c1c10f52e2e45a448966848a5ca0a533922e94c94fa212458fabf0fab11e263b350ab721a1e28dc7443522c523640e1a21b1b789f57e1cd0726a8ea5b1b7ba643dd6a31c31d7f2d2be8b8f74cc34fac1))
(br 102
(k 6 10 0x48943352524b529253253dc1ca081cd3e4597475968c79a849936671414f9ccc71262b8a137a2e52ad1414958e788b12a4b0a4652b7)
(br 150
(k 7 9 0x31c639cc0ded7156224c637b1e967916e5d90757863116ab0a13c55a6f63c4c4c84cabd5a3050d182c7132f118ea13eafc6b95e2667220c8f16e6b99c7b5488f0a13eadc45ab452ec25be82993983d9f45696e8b08939a65e2f7)
(k 7 11 0x25e9c8ab31c58c6e6a0bf5499c7b9cc5096229ef778a2c0e6899bd1e284b13c516c794ab47b9033de5241d390bfafc958e264ad21453e72f714942ac6364e47bc6de31d02de0635e372f1333eac4a5bde921ef4b4fc56cce520b791d25357888b264b51329111e2255a3dd32f1132afb06730d)))))))
(br 93
(br 96
(k 6 8 0x2965a86c4cb111b25aff0c68b9330d3eafc0a6734f89f2651e21a970529f43991e9996c1c4794a23c734fc5c9695)
(br 131
(k 7 12 0x1295b4cd2530d2623364a3365286a549884ab3652f122e5a917948254fa5a8bf255333112b398684cafe3a08d4a97e9f2669b1365092a8366c6c23c992d45b9252d4e24c9f478b1411f17b8a86262d44ce1a990f64ca859a2a43d87b3ea8438a344d8573fa657e4944f89f3e9015aa3c9284f94c931cc47c4e2e27d6a7109350cfe4f936478a59cc9b46a652b2d)
(k 7 12 0x25a950679b8f6bf0be3db344aa94970fa2ad2a2c43d863ace7b96a56620ea55a55f28f18e45c4962ef920298a645a8f98b88bcc5330d13e1cc7b22ef947a352a1f28f588c71178e90d4b4499b41f4a7174ccc4f95f863cc4f911798a659b1b1579685ace4999f9f21f49b5881d6269724a17d33313e59ab7)))
(br 85
(k 7 12 0x14b0f1392a56a2d54a0b56bbdc91afd0b1b21a3690346cf79192d2bc4ac3c27952398989ce1a8ec6c918399530d4b636f76ba64214de459365fb047b8819238dafc48942f78e84bc5c89a2ca112e996281832d57c4cf75aadc6b8d71cdee2268b4258e1af0f40c5aa7260bdc3e444936c192a12c7a98589435fc3c5fc0c294730a5789f31345a4a12f44e8658a5e12c722691bdceead)
(br 77
(br 91
(k 7 11 0x31c49a464ca347890952d291d52e2af291e260a655e24a84a5d8f13132206913049722cfa212852129722d1abf08b2bcc13e84a6468b5696ab110245a1246c974fc4596af123692c1e7610325263099493112546caf9897c57c1c8d898cd5e24e4a9d050286a2532cd)
(br 95
(k 6 10 0x48c9f31c3f95e1447b33a6425b234e48dc34fac10182633e92343532af24ac79691d43448cfa2559b258d84a49f969f494a5a8d2764c8554f6a994b344c89994c366707)
(k 7 13 0xb103db355e99131668cd23c4a99a995a9631b13397899be52a026529b0c94f6a0c8cf96687f25d62ad08d8e6ad14a52d6b2d16b0d3c89f18c86a64a5266a9ab52a40cad0b51f6670d58b040fb078987b668434cd94c1c1ecfa66c95522958241c84861929ec306670d0ae3d94a839829520e4252540c3e4973ea1b333db355ac7)))
(br 73
(br 91
(k 7 11 0x1133dcbf10d3c55acd1ee8d8c73dd1e20ef78988531c974243355ab50f146d5a5fa2e7f3b1622b57e668569f5ee3dc4fd5a8ba08ad3351b92866cc4368fa668591b55b3f84ca43348f879317b88699a914a48f8dc5c4fe2609136c0c8b27e488fa975f8409f478ab5ee1e34109e45931369694bafc87b5d9a99)
(k 7 9 0x40c4a686af669627bab42369c9bd1e3364a5787ba1b0758b1c8e863a447b9ec3dd0ab10fa1f48d38abe0e1b43e9fc3ea5c4b84bcfe5e8db34af4c89728683bdcaf46c7b95e4fd334bc342724e52e7b9ee7e25c7f0b2af83bc55abf))
(k 6 9 0x264ad304cd13e43498b3446e1a3fd9aa14c86f48c970ce4bc8ed0d2eff5687fab582bf1521e27fcfd5a17e3355b3f9d8f70dabf0da44b35320dacd12e7d35cc507391ab652b7)))))))
(br 145
(br 101
(br 88
(br 69
(k 7 10 0x1fe86cfc102fd8b8579ec9f0c28786ccc2a68e5b89117caf8bc3c4396e4c4f98b88690d7ca1cb72783ea05220a2b71295667b177fc6c15dfe4dc51cfa574f8ff0fa9b5b8772350f0310e5b9fe1ac4f90e7d10eb38188ed1c59ade1e27cb71ec3e92a46a1e1af1)
(br 87
(k 6 9 0x8720c8690e49ca98ba3446ad43f4f98d9254a4ca2a51d24f293f50222f1b3f5fe0634893f1710e3dcce1a27c86d3443e82fd1364390f4fc95e27d)
(k 7 11 0x24c653fc45d6e4d93e49aa44393d3f64a27cfa26aa2bf44393e49cf62e910ff4d926b509b5b8854f88b96a9313e24e2e5ac3427cfa5abc4cf0f11d4350e27c33a1c2b53e439864a0c13b92533a6cb712594a7c21b3149582873e8b71822949e875ac0c7e84f90e55c0d5a4ec7ca1c7fcc43fe372920e81a1f412061229f21e37253e8196369307186aad6a7f)))
(br 95
(k 7 11 0x87a064da2ca0a5c09e339f536911164352e990feab04fcccce3f894a1a7b4b8409f4869fe7b11a3eadd16a90f622dfe8087b2acff608ff2ae82ad1220ff43696631ed320f69721a7fa655a10f3dd3c15d2e41d0f30d0441c8cc34f7331524bc5d1aaf)
(br 74
(k 7 12 0x11b25aff2523fe866b88b8689f3fd0d6094335d0d78ab410ec12463622c992443d8ae8c9f2c186887a064b8978b94c9912e7d40834d2d4f4fa0fe4b9a73d92c1c3d93f0f13221d170d78acc1fdfe3c5261e28d88169c1c4b582ff23298c0c4be9a469f30d43ad43b8b58187c903434f943ad5a625b172d52eab)
(br 67
(br 165
(k 7 11 0x4dad4ab2b4529324898229b0d5a93c599567f10d5a85ac6c83a656614ab555b4c869662d53646cff5288d56a2c18a5315cb72d50245cb55582451ab72acad2d61a9724a46496c5dfe46cf180896bfc813c60e0e2489e28d11a78a661aaf)
(br 158
(k 7 11 0x22cff1163c56b0d16a136b52dc9c3c50d21a8b599074356a204b0c355f330ab789fe0ca78902af09978acc40ad60e0c14dad61ad30af4c9364688b8af2cd164cd84f16284cacd0a0678bc9c85528404da40a1486a6d6b1b)
(k 7 9 0xf13fc11a8b78c3478852cb60e86b4c25e2e3060f331fe27c992945aa6cc2264b578c6c5991a26ac1528559494dc744b9314dc356b03086bc5162b4b59385abc45a8f145c3666202869f2b50b52b4a546a2e362d459c1c5ac35a65743054a4356b5911b3c63a2dcad136b53061a7d0b52b5e28dc06072f)))
(br 151
(k 7 11 0xfe930fe45a7c12ead2a4f616b0d46d261e33349456a2d3e40d1b5b94454886a5d5a25d6625d6e7526e206b7788b78d89f2ddfe16a7f0ee8b093488f6972068dade1a990d346c3f8d7034c8770ee939fc81a5d6aab)
(br 60
(k 7 10 0x3f87d4b8789f53eb318a4a46312f174692946c45a2eff52878a344d9f532af10d4d90d1fd26b50af25e2e46c42c3d3210f40683275aaac1224c91b175783fd32af25cae25c3fc4cbc60e86abcf615f1707735d36b50fe434ee15ed73d90f434ae9910d4c9418ba5d574b)
(k 7 10 0x2d424daeb30215325ab5da6ab0ff1e291086a98d8913c4ab2a4a587a7c338549a516b70b72d61a0fa4faccb52dde20b560c3cd355a5c4b87b488409e2434f93925ca93c45b8d725cae434f74b4c878bf44f916a913e3da458a05750696995a92946c4493246c8dc5d16ff12244aad4aaf)))))))
(br 105
(br 86
(k 7 12 0x14f1b41c468f6609e30d07f9e286a5cf63fd0d4f90d5582ae1ac150447e3a27cab86bc4f32f0e655a1e47cd77fa1a12539a7d8225aff2868daae0240c92c050725e46cab53c35e2950993d850895a1d1d56282788f1928ff3c5327b578318ae8b26486899788ae494f18f9ec2ba4a4caad2e4352f53c4c9985153e8b29ce6089a2d3b4b9ec9f7887ead697a641cc8b29a5ea72d556f7)
(br 96
(br 85
(k 5 7 0x10e59a2c529661dd369925a8687ba7c8759ad4a6a1a4092d4351b4bd122366d3f436cb54aa7)
(k 7 13 0x5092aff07c9f4a6c350e1fa44c9596bfc3f52d7f8ca8752a6c979ee4d92a1e46b90235ce61cc9b35e1a955aa7c7b8869f4996b8fd083a6ea6810813e92f4a8b5969fa254978ae992d67b1b0465315092b4b1653e6669b3e8a6a6d6b0d4389512d4f63686ad53eb310d4094a26c8d9cd2a12d4a8fa81053b5a0e0d6458f94d9f65f0d25e4f4fd4b54a4f436cb50d5a85b26c6914a86936f93ec6d0ea7))
(br 126
(k 7 10 0x7b3ba643dd0a1dd32a1142225e280885a09414cb14272789ec3da849b3e8204fa89a6d32af11b4395627d2f252912528da658aa72663f9ee0734bd329729d560a5539e4f74f8c5061948aba086d0833578a9494a3678a64a0aa6514f18988cd4e5e585413c5019e88122cab7ba150eb3)
(br 131
(k 7 10 0x990fa7b1264c89e92b1b3fd0d43ad44387d2d446cff3c4fa7b6283e9ec4b6263ca6536af08127af14d93d8d95346c4be7a3c4fa8ea6d324a4f124a61266869e27d1338d9e29914a4a9fc92899a8e9b21cfa4cabcf6b309e9ad8a18a4a96a468a1496966b26d0e4a4f14ac43a7b1b15307d92bc4d74b26d32a7)
(k 7 12 0x359f49f6b90127a610f1a6a7a7d43accab0599e4954f84aa7dae5844d86ba7c9b38cc50143ad478a0629cd71ae9587896aac4abc6261575d1e31d09b2863aff1fe78c4e5e136b5136a92544d9664d49b5384092b39156852a5af3d0b34389f6b89f2352f5392f8ec0c2bc9b4385aa7cab6bbfc52ea646a4a10f4b96a3a06b55b5c6ba6ca713e2a50eb39ec063699)))))
(br 89
(br 141
(br 83
(k 7 12 0x22c9928a9eb042056a3f54a54d2724eacc342a6a63064f4d08b9cd833d4a81e52a509ec48add9b610b525e954388955839aad2f1253995e574c822a5e7325e8b31422c4a4bab29cd22cd5b8a508b3ea843f54a66a24953dd2c43ca1369fa2658a21a96b052a284585fab766cd40ba5b19c30a068b2a56e13e3199c7b2525d7e881a2d823f54a0fac14a84185b3ea447b03eadd22670fa2ea2d9ab1)
(br 61
(k 7 11 0x13d27b5b0cd49adc4a50a18258a1c94adc86a5a94b5eb615c66add267d0d7338b38fd93a1c214ce57b5eb62bd264d435c8742cf5ee990c24f5ae2cb4b14a4acf60e27a7f2bc2b47d5892966add2725152668993995e19a793f5019e842c04fd3083993e19d3d43a560e59c30d7c5086166a7c428854c88b9e8594d458aa4c2870b29aabdef33)
(br 72
(k 7 10 0x3351904dd4cae1f53e1f563291260e69f21e662fc9f35c194c2525619ea1e4a4d44f9634510e5153ecd0d219c559fd621cc4a96d3f3d8ba143e4858b87c9fcfac10b126cfa4588bad8cd0cd33c5c7d1628b498fd4b4a9cf5eeb70b77b89b4d5652b90d9789789b9e9ee7d4f8b72aca488598afd2f262a4bde3a99)
(k 7 10 0x85509828724c0faa95ba2c2c50e1019ea1d0b33078942874283e4fa876096f2513d808f11259ec04ae5646d524acbc63a9914a4989aa3a932ac7896250a1d0a136939fa9ea1d8210f0725e35cae43c3428652fd15643c753224c21527171367d1524750a99097a64a99ea2d6e65))))
(br 85
(k 7 12 0xc12dc504b1459413c982fd22625e1a264968f2b556805fa09e52e990f6a77e8a714e9716a7f60c9c5392e1167b07f25cf245d0d5a25c871328b8b145d0c539edfa1fc5aa1ca728697608734b4c102c8ca4f89a2d6f0f0bf4c94e2fd6e4bcf20f697bf45f90eb74585ad34ad3f50d60c0c16b4d6089929c438a7264e74d5b893a5b01978912dca7282506268f8739ea645053d516b625e4b1133da5a2dfaf7)
(br 120
(br 91
(k 6 9 0x91214731131333d4289126ca76699c5887319ca766c0cad93681a5a2667e9705051d4ca14d6334f6f710f44e7a40e3a2c5fa2458a194b1668398db411ed5a8b)
(br 131
(k 6 9 0x15e870ce504b14b92d3f92d0fe790fe998d6674fcec21cfa27a66a7d0a0b13e92a3cd055a12a9f4ca6c14f0f14f033c89dc3c66c0cce087534f34b29cfe2629ea1c53b35ee10e4cd2d5e7b)
(k 7 11 0x43ca5a1ed740c43e7a952d610e8ba1843c4ca492b2529622e1f43a09131323dd174310f44e8e43daf253dab493a2e3353e22d4b4388713f40d0e8b0f2970f24cabed645caf2829729643c58d2d1687a183354e2c62e930919da7c99a064cd3653c81dac81a676745a1cce2bc564aca7b5d8fa2c7f0af3e93d44d332721e21d1666a9cf6fd)))
(br 134
(br 96
(k 6 10 0x2cb4b0b797839d34f69b136b10f6ad12f4393eb52662c67640d27a6a5f1924e266061ee1e45897a1c81adc87a4e81ac4a69ecfa25e4fd356b3109752e1e27c4da1d2f9989b1ee4ef9)
(k 7 12 0x7522c1e64f3108b9788b58887a0699d1c3395f27116b13dab45894b0ce3ca5a57a6d32137030952661e26606999e44d87fa5cb4a5abcf70711614f3f20eb0cb448962a6a2e1e0cea716297a2e06b7022d9b614887b116bf0a73db35421e493a666711799a2d6222c5b8f648afc4f96e3db3449e9b2f0939f4ce45ac632fd))
(br 148
(k 7 11 0xb70af3dc9c2823dd2c8b5bbdc56858d34a093f92b356f0313e5153f58899a2ca09622c56f4b8b86693f4cd27589ee6727e9994e9394d267617b9ec15e9626c9722e7e7bade32fd12a132256669b938a6a7a954cdee26c4da4e793de0707)
(k 7 9 0x2dca0bf53916f0f1fb330af4396f4b1825b8732bd329b24a15efd9994e494579f4a5a9e9a2bd2515f3315e398afa5a9cc60cf0f25a8e9faf7296af4c9ec25e3dcb44b9eeb724e7bab626334ad8187bd045bc642de824fc5c898f72b63dd6f17a09132c422d6e3dbdc858ca05fb45))))))
(br 85
(br 91
(k 7 11 0x3052d1363f4a12d58aaf077458b522d0e2de8b5fc0c224ee22d5a434ad3f69608521d36b53167a4b4c11414e49b5aabc21af1568a0a7af162a2e2615a62a2d7f0f048a9c9923a6295a8b5f89929c3590eb5a989922c4cb14214874d87353ad67b1b1164c899508899fb41284996284ca5c8b5688b22496a3ac52b56af7)
(k 7 12 0x9bc941226d9ec5c4583dd3e3da2d421ee27a9a9b63717142285ee8b42bf40f78ea16361ed2f10a36c6cfe18a773dd1657a642648ba68f71170f9eb04428a0c5ca73984be4e8da64fe16f39a9c5393950cef0f10e53c0c3dbdd16ad16a7b812e7986c9caf0f24ac3cf709f3590112b0d2b94e1ad5e27b017bc6d3249c3cc3c2d4a739c6c5abdd5ad7))
(br 129
(br 91
(br 69
(k 7 12 0x4750d10e535ee46cff434a6ca5627d1493c46d43a3494ad21f51f3086d46b3432865234234e232b36622c88d868a930460ac4fabf21a434fa2c48ca8250652cd7f9013c4b11e28d43955434f14043e8b34139ab42ba737b95d5fb14468609f48d5f8a0a3428ab47ea9a92a528690d21b4d609f5621323a95c465313c50dae91f929459a9b)
(k 7 10 0x29d6266cec3d8cd2d9543d99c9da56f70b13e99a2fccd4c8872b673538650e6a75ac6c3e9324b88d4751b4356a1f5820fa910fa4ca142825729cfac15f846e4a7d28292abaa6b049711b29ac13ead5620fa4c99c338e640d041f51f19d322052219c4c6a71b39c949f8738dad59a9b))
(k 7 12 0x67669eead03c8670e67b78c955a1ff4d2b50d608c110ead1628e99a10e4fa9d5b250cd4f8c11fd0eb58da6c3de0e04bac4f27bc1cd615b2526439a9e36574669293ec941527d5388d14258a827d33bf421e4a46d42850ce8388e93f258da64262a74a863162873eb053621b2f21a4bdfead25286829a5c677fbf4535fe21e1ac104cbdd3e162610da8d43c6d16bf))
(k 6 10 0x10f1feaf838ff7e8ff609f4608af22d3228a949f4cd92a847ec347fa1a47d0d2b25178878c7c8fd2d2e4942d4753588166d04334ea3fd0d4cbf4494b28fa1af1578cd1cc8ea3ef14361eb7))))))
(br 127
(br 105
(br 137
(k 7 12 0xdead1829715aab182285fabb25a5d8bb2adfa0ab5dcb58225c9b22cab06f1dd5641e5347272156c11569796c7d5b4112983894c1d7625307142fd578a0a958204a4c2a13dabc252a14ec948fa753da5c0a194a958e8b23a948959c8c186a6d5b33056a5c2a51a56c1e522344b9572f08fa5d5a26d5e25d5625d075dd065a09756a2ca18ea6443932568a0cb60e10d43a6d82b5)
(br 74
(k 6 9 0x4ca0296b045a9964cd5a09b5ac9d830d036ad5964bd4d18e5d93e6d60c64272ad2ee6617655cc44f9573d0675dcb5320ab6b87f43846a1ebf3106713f27a6c643191e23c7c99d075dcb56b1b)
(br 67
(k 6 8 0x13313665982b50af839fa65c74a08ab7e852ad5960fac1196b597c642bc23cfaa9998af4c8af27cab13e8111e0fa4f49b314daa4429964dbe56b1b)
(k 7 12 0x29b1b2372914d938ad94c3465893ad60e15e54ccc2a49f5d89b579560d6ab6ba64b58dcf48c899548cb13e23f41276434eb334b9327b21a9b099ca61a252a6bc63a4ee328b5682b6764ca7c8ea1a9b5a85091f56a2c0548da6b9eb5e361ae3a9924e6bad5572f))))
(br 101
(br 129
(k 6 8 0x2fcab12a2550eb5a6cc422c98ad50e4c5620da46cc57f190992d4b19f893a648cad6622d44cc9d830d0b72ade22ac98ad50e22c26ebe43a956246d7f1d)
(k 7 11 0x2ec5da4f2b16a060a54b15acee322c63b630ad2c4b53f8b1579194747e8479cc8396c5d77530af3042ae62b593858abc4397e58c9e3a49e2f430b72ace6132459ac7f16ebb4183e50e3c52a630f235c8f4a8479b4f92550e730813c52a4393d47562835a8a5abcbb08f968af2fe62732964a54b39d0c2fcb12b896d4cd63e44a963315da0e2f1b))
(br 93
(br 141
(br 153
(k 6 10 0x41ca731c5398f5f18e276319b46b44c369f2cd539bc669627c866a9cc73d8639ecf9a287b31d2a831320e69f8395b1a49529c5890a2c92b0712ac73d836cc4fd4b582bf)
(br 139
(k 5 7 0x19a4a97e11e952fd072d05f98b494f65a12a58a0c41afe6353)
(k 7 12 0x951bc5fc0ca49524aa0c5f9136396e2fc8313f070a141b1c508e628506b73e8bf20c4fc1cb74cd3c4694a14a36a66a64f420d539ed24f93c88d14a46a2c1ecfa46aa496a520de992ae3a6d898990f66090320d327d0f67ca357e26446863264f644d249ca3226491286526d3e59a4f446a7b1340c608c64f52d4cd4d2aa713d475626285d1e47cb354e214992628392d7ca3d2ab5)))
(br 131
(k 7 10 0x11d22e831624a9824c54b2fc95a689513ecd07d254a6b19484b12a630954b91ef909525897254c68d17e2353d4a8cd2fcb2254cd2fd0a9f106b18bccc1754699b3394a3a11a3308d9dadc284ea4c94946846a8446a3d2a4b2829988d284a92554e4c9ee5b13)
(k 7 12 0x132839f92e7cc4c1f6825899b030959685f84fafe9a11e4fa54bf96c5c1ed7e58858cc5394ac36665342fcb13ec644e54d4ac36060ea4c8994a8b71ec4da94a9a56af2d89b0429d176683dafccd1628e8b186d6c86b06661829b11649cce46582bf14243512cd8184c916b70f6af0f6a706d3387b578b72ac509ed164ad1d0a13e91b2db4a5c8e86712e539ee5aa52822dc4c9ec4d94ea596b0626fd)))
(br 129
(br 85
(k 5 6 0x46d5a2b582a70a760afc4c83052f1f5a9313054eb7)
(br 69
(k 7 12 0x8ea645047ba588ca529f66ab498a368687b8cb0421ca78d829d0d94a328eab499a264bd438ea32fd4b91b0a79dc6582bf03ea6d82448439629b23a94ab498afc8607d58a6cae1629b23a94a9a25e82ad8f8b14ad2f0cd2c67e832fc8f81ed413e91b4d8c86d9487d236624bd2986d2d4eb7)
(k 6 9 0x5292ead10d504fa21a792554ec10797e919608609f4952b498a3ab58db5c4c88519d2e058d06327d0a74ccfb0d60afc4492e4651f608c14c85fb054e21a872c56ab7)))
(k 7 9 0x296af14e5ac6c47d5a468fa5aa5c41d5e1829ca9e3612d3e9430725a86b0666bf13b7e850902fd25ac13e8fd1e2a0ab4c153896c1c7c8f98f8f9508f986ab486b0666c706b5b9ae3048ea5af95393d1eca54c496a3a4e55af94182c51d6bad48ea7a3fc5e862b67c9827eabc264b55b87c9cd4f1b15a3f49694747e82ad4589c92d97a36ad25ac153b1e26ab)))))
(br 139
(br 101
(br 153
(br 73
(k 7 11 0x5896a2c4f7549768f2fc2cdfa2461a9712a4bc40a556a12ef756818682975f9cc97886c3d2a43d625f85aa3cbf282977bc9c569624653152842ac42569a4295ab5338ad398b30de9ba9516434a52d4ad4ba1c5493743562398ad14a4aaa516d7)
(br 79
(k 6 8 0x304b118a2c4fa911165052e939ae4f4b15795c35d52116a55897643cbb59a3c10ab12a4ce2a51612a1f46143acd2e18b3d2c55e81)
(k 7 12 0x1313e48b2cc8f16a56952971525291f531762ccb10b3308f74289539a9459a6225a957caa51e234f94bc691f223c2b6827380d1434a62609230d4bcec529525885492a8b59b5c5895a5280b34139a1aad0da4a90286ad52e3e44b9f3451f258b0458a3b6b061418a539d4d5e07ca0e7615a9910260a54809f2a508e91a99cc8b2bc20f2f4765223a9186a5d6687)))
(br 161
(br 123
(k 7 11 0xb52ccaf294a925ea994ba2c2412e8da2a37352361cc47ac61f3112225e9124eb159858a1d8255c478e69198c342cd0a5492e08759ac697290959e95d49cda294b17e8224b32dc9c73a984ad3459bf65341)
(br 135
(k 7 10 0x989f61a9f0d6ab1322297e0eef917f1d12a5fd1d567313e479ae23cce14a8d15658a7c185628f5786ba15160eeab2bc47a54bf3987313f1b1322347d4f92b0d5d98c294ce459413e4f22049ebe52a2ec9715af95f86bcdd0d1231b10a54a2c93aed6293)
(k 7 10 0x504bf2c45897ebb282559774b1622c45b8ae55a5e960912955e635dc244392a5f8730b14999d0a2fc26e933395eb1548631f273162afa59370af31d2cbf5dc6c579561095597e73498952c4bf5d82355e6308d57aee9727)))
(br 169
(br 141
(k 7 9 0x534e72f2534529e4395e4bc5495ebf0def739cc4122f7938529646f398a5122b30def95486094a6f25460afd772d0c1294b34793d4350e23d760d67b98c4891e5b956830a8be65a294b31b67a875784cadc579228721af716ebb10e5795ce74b)
(k 7 10 0x11f2f52cbf057a589f23c8358abc479618692d2fcb17e84795f4b848bf93aec10a73558735b8a6c9c734788311e989cd5e24c4498252aac4486718c5490a83529828f1074b098aad122ad4a609ce76f7))
(br 89
(k 7 10 0x21a6b08739c9c1cd5622c7352cf20da694a88b58c3c25437ac51ebb07b98d1e4f956254b11575b25a2dcaf9ebdee612f2c6930d08558c7452d02608bb58cf4ca5bcbb1ee2e75756e7a3e696630653390e931ee0a68739aad231b)
(k 7 11 0x12724f4b0b10e7832bc6c4755686a5627aa530636f712e156a52fc97938a53f4790dabaa5486afc52ac61e25ca5435317b9271564a9630f11e98bde562b4a52a452ac45494a3e4a55899439cac2c4fa62a445494a17c874584a97e58ced7623b071533123aa511e4397ef939e0e3693)))))
(br 93
(br 137
(k 7 10 0xb159a3cf914a2cd1f2d059cb52a2cd1ef10b18695716667788a0962b347859bc50d1628f49850a9556fd12d436aea191ec125a94846cb5e30721a5592e83982305073e61225d0721ac19689741de2b7)
(br 141
(br 89
(k 7 11 0x1829518291132af13d25532a7039a14cd509322c4cd478bf2c4cd328479333d11ecd539bc4a9622c59a2657e57922931320fa992b842afce621eb11a4cd06f669cd1e43c9511ecd53858885668739ec3c39afd229f)
(k 7 12 0xa523cab2dc0af0f48a7c44922af29c4788f578ab06360c3c21ac1a9d2d4e791f22154ab1047a7d120e69f83857d0f4fa250708f37be54ecd09930496a770fa98a5418a549860aa70f2ad4e3e4a9a0e334b12d5f2934780da8f87956530c1a998c9320e7c94a609cd3e951564f8934c84a90a7315e93838937c8ab08539a7d82bf))
(k 7 12 0x11e9712d4aa9496be41f35387a12b727a5887318d2ac104f9cc6324d298484cd2de3070a558849a859afd0a72bd9a3355b21a47abd2e5283e90abf3341f51eb1598531cc5f962931e239878cec5f9cc94a1aaf318b12fd275b11e4b5e26921a43486a5af19d8a5bc48f2584797e9326e9f39a560e2bc26e9f4a842a7d7e731664f92a58a3c5f9620e69f4ac358333)))
(br 89
(br 141
(br 72
(br 158
(k 6 9 0xfd3044a8ab52d848483f91457a985d0ba7f58d2c3988f30484a14d25889a9cc399351d85d254b622556853353e08955a163b0f)
(k 7 11 0x2a6732a50714b2e8256a34b60be43c5612e9494c5354c87325a9ac9d830d1297b8ab24d7e25296bdc96a534b2b894a6af74f89aa9642d265e2974510b3558bf42a6a2a4a6a5d4fd58843cab4fac42ace63fafc43e92f742c742c6924b6a29892d4a5315b9359294b544a5ca43396f357e92510f4fcd50acd))
(br 83
(k 7 12 0x8b3dc87cf43eac46093210e8f2654a11f3d5a9534a9cc7e9322ad832706d2650e5b84ca54de11e7d58aa44c92a0d34d2dc997b962f1116608304e63faae5e4952d2930d16e2bd32255833da98a921a2e9fc8b58d2c58898a03530afd4e62f90f24aa7c6914d3eac51e0faa92256ecd)
(br 50
(k 7 10 0x23cc10c197a6531183451833528a949299294997bf42635fa289392b345b8b147854cc53217f31152589435117e7b963494295353c529535115b4cd65e31d0c1a985d588609a498c745499a42ac61f3d)
(k 7 12 0xad3fa5457a641fc734a99a1fd621ccaf7ba3c0e6f747adc428b52667ba14ce3f95e4f55f19af11ee6692b5339a7c28473428af4c9ac668b5a76a95ba2c3dc2faa5162d4c11e2ad13d34a14fe13f5b1fc5b8fe4fbdce6ab))))
(k 7 12 0x578f14bbf47e98240a1a584586826f2c24b4792d4750778cec23e8223df215e991524badcd6060a452f431e3070f92c5414b896a1260a5caf0b17ebdcc68f2dd2c2b4504b1a2a1afd21ac1998a2bf5ee4b4f70b1475fb337892530423d62fd1627cade968b24a969417e857182a713256982498c153a5e4e11d5b91d2974147bf5eeab))
(k 7 11 0x56bc47ba15131d0912145694e732bd1260d4c24a98a5b5343be44746d4c848c750a7c88b20c399068560afc39a862a6572a66b29cda54ca9dbc2b4e6a705690b5339d6d122bd4ad71823e43e58aaf1414292e60bdd6f13))))
(br 124
(br 85
(br 137
(k 6 8 0xb73045396a2d56e4ec93cbd830d1539c8b516ab716a5456e63a16371d23e2dca716e8b8d88dcd48d98245ce61e5064e23f254248fd044b91644a9d8ead)
(k 7 12 0x69c9d0d036b064e1972d2b657091a626a9e9434ee5b0925a8ead5970f11d4b4ad538b71379daa72d08558c756a26e93847c9c45a1cc7a5ab44ecb4d4e4a2b54e087a5d4c93cbd6b2d093ad65e116ad5fc76022b41cd5aa716e2dd0232d6224e7960ad61a0e2950872de962dd7693c3452e9a2c44397ec10e3519aab6131b))
(br 91
(k 7 11 0x6bac52d21e21e84d4d772b053b350619aa75995325e9311a29d9abb0fa4287d214cd30842c247d19aa7a9ace9a04dd36967d0cb1765fa6a3a850c22d509a9b34c624c92a5e49448c24a7a9acd0f1b135496361f4cd43c66c6d364f5355d91b24a8784293566d7e369b31826e3b0f24a8e90929e6a1675f97c6d0f13)
(br 157
(br 101
(k 6 9 0x10743434c9e97e58a4e6e4f4bf0ce6bac45c4c196a7e1b0f0ce2fe0e0a92eeae670fe5dc1d3e16285166910c28b11d5295a730ad499667f0935ab4d0f1b)
(br 105
(k 7 10 0x4fa55765ac2443c4c548955d89f5a84aa7d4e2a449ad44e5275a94d4750d49552a743897a7cc709b5a93359a1d1d42c6c8490d5989bc9c47c3d1b11b16a53c9d2b0d4f88f0433e96a53c349ca4f0f44c4d90d5989c9f52d1393e95f4b52b0d53c6d0ec1)
(k 7 11 0x46d0d304295824254156926c710d998ad30456c258e41cc18792731c66a9c19c7f838cd5387d21442b358e930851cccd83a4e185271cc0f28f338e6cd53a7c99a0e174c15386f2fd0733909638b2a3e5aa134b9387f2e2336c280a3c66a142d61a96b04c2878dacc24e12898c712729d1e9f8d9274944797f1b434504c2c724a334bf12a29d334259a8f8d90f12a8f86a7e0e10f4aa3d1b43582bb)))
(br 151
(k 7 11 0xfac110ec702b6828763831ca73dd7c26d8e53a4f4d1093390963866a3a85304c240484d2e4e878dacc08b499662b4b339a1e36cb0c78392786a360899f4f6b32a446d3eb528886aa449e1289a364cca186accea1334dc3452e6e52d1d49ea652d3386c1c4d90d3d92731eb71323a29cb58690d1275a9674d84c6d0ed3)
(k 6 9 0x10944cad12b6990d5dc1c0ee86cce0e4b458cce1ecb043d0799a3d0d5d892c2496c3da641d0d0fa99c3d969f)))))
(br 85
(br 90
(k 7 14 0x97c9cf724f0d1ee214b1a18f769c3c214b723c43aa67a7b8439eea9988873dde258859bc45b8794795729cd33dce21e4f74ccc61a10e7baa489196a51a6b380c6c9c996264b732d01196f19796246ca6a62b71274b94110f3152b2def031413c56e0ad78add2e529411ee8dbc56713)
(br 82
(k 7 11 0x7bb2c34e5e2832b7bbf49e9ee282f765c3c92a7a2622cde34f7b9513c5fa2b44be4e6b8857ba65251163c8bb31cdaa780c6c2b4cb22c3ba64a715af1978f14049946c4cb2def031423f68229cad2a5e313)
(br 86
(k 7 10 0x10f0f136a023c61b1b1eed31324594e588997bc0c40e5e1e280c6c78c0dee31e26891ee1019dbdda614ef12c465bde0621af15043c6776989a5c1a73989881a2669a36852068d8a6799283dd425888978c4c9da5f0346d161cc5f9ee6d0f7809e532b3)
(k 7 12 0x10f44d0321e81a5e89b4cf711210e6b24c7f3dd671b1ee2fcb37e90f40d968d881cc48925c142551e606698938dace4a6f22687a0622497acdfa2247bace368b06bc6e1e0b380c6c9886b59c0e5e40c59c6d7e0f18d9a6b325e2628420e36d725e283398994953e36b37ba64659fa2cc7ba26b720244e82fd4594e1cc851ec69825d02fd89d0425cb37ba37011ee878858d8f781cc532c5))))
(br 91
(br 129
(br 123
(k 6 9 0x16a538bf286833b14e63cac539315ac6c26636b30975a898bc43ed0532cb0f14c878cfd474bd0e0f64b87d59dae521b4bf25d413c6768b)
(br 95
(k 6 9 0x13f13d2239a4c409664b91a42a6ccb126122934c94f1b2864a41dd2653a1e7e97859941244da9329e768b)
(k 7 11 0x196f115a5a8b54d89cbc54114f519d8a754426e8253916b32a245a5e5246d2923694a8422e534112e44966f14cc4c5068e506769792f141569bc4098e7d29ea226ccb0974d997290915396b0d0b39d93665bc67e264b506d5aa9e3629c2354e7b0c2b30c249a5d168713665a366384dad4869f57626cad22697a76506be7d08b3e90a63116873d8ad16a9b4b81062dced224a50d459f449a8245a1566b1)))
(br 137
(k 7 10 0x8da14af1393e96a46cc742886d6de28915f8d95e63c1c3c529a0878c356a971e227ec78c8494a78dc1e52285413c532bb0f145853ab6732730d099adbc61e0fa9b0de3ecec1633b56a2d8e12e539413c5335b2d68b7b93924a4c95aa925eada1442bc636b3)
(k 7 11 0x20e15ef12fc59ac4116b35897f3b878f14341ce0f5313294cadeecb2b620cb57b85890e4ca14a91532510e7b962b5498a72a4991075aac5761e2bf3dd2f10a45b5c2850a5492210aa945842cc46bbc5334f10f6bc94378a95884e5ee9162a9d671b)))
(br 151
(br 105
(k 7 11 0x92b1c4b91e6390d26d4223e86a269726de2ad0a59893b4a49db1d221fd424cacc83a368690313307548a121af156886a37315aa4c5696646d2929af1818b532c0ba3cd35e2ad86a7c86a0e23c83b155241c2a637315a83e96a22d23512373110d3e8c72671b42a856687)
(br 101
(k 7 10 0xb549966f746c589e33324e1515aa4cb37bc1c1ce4e11ea92cdee152ad1ee4fd0eb57887ba4c59a1e37011162fd32546522b4b54389727c2d4b64baa28d8b37ba1ebe2c45890d1b55a872aa98a7de303)
(k 7 10 0x25c43b1c5388d438a7789072648d2153629c8514e992a2ad57c4295af1498a717e21d5a9b63c0c4b8851fa96a1d8e0f709792d46bf2915a07da89eebec781842933011fa5455a44d01429326f1294054f429274cafc7e94d526032d067538877b8851ec876382a532a708510ea980ccd4fa9d7e36b3)))
(br 157
(br 67
(k 7 12 0xc711b588b12b58e0db1b0fe4592ead13242836c6d5a2344fa1537075fc0c7891699a1e2b4fd6395f3c4869516393950d2778ab453d137895d0cf415458efd030d7e8286c1e0623cfd2b485151afc4c3fafc09ef1215af3d8dacc29cb310a788a8c3d0154b5d138d878acdfad30934cc731625f9fcd39388b34c2cd6241cad5f9a67f8d90709798c3478ab441ca549ac5eecb)
(br 79
(k 6 10 0x236bb236d30f187b2c1faf10ad3f88142c6d665d92720f1b0de1fcfa2b485295170f65ac415afd69bdc5d88b25cbb6581f5e2990e6ad09b428a739c1e06bf)
(k 7 11 0xcb41c3c56635c6c0f64cc0d4e434f14b97614137a942a30746d66850b37ea3d8f1310d3f5a646d0d29af10d778ab596f71753f485639760fb070fafd29e851e28da1aad5986724e879ee43cf746e0e7f07f87b5d96b10789f6061ee53a66360b14291b4353303838868973dde303116538ff1b569073dc7b87f1ce0e4bab596bf)))
(br 79
(k 7 12 0x20e99aec9e8fd7bb4c0f187a1b3358898ccd7ecb08119656c3465bc5627bc0c7b842c6c9b5f87f244928f17e9ec9296a8f24a5aab46b8d75897e1fd0e35cb57ba149394e214f11cdee3ddae995990f40c529665fbf429e028789b23d2758893a1459a657f1b5d8539af1b0f67e93d8da1c7ebdda61a657a1c93885244a541e362050729606b11078191b5dafd9753)
(k 6 8 0x16713113599a7430d387887acc78cfe27251a6818c789bf459976698bb81c1c49cb1a4e536670f5888b2b57e4c501435190a554b5c4a4f15690758cadeecb)))))))))))
(br 126
(br 98
(br 127
(br 105
(k 7 10 0x20e14a8e93326741899ed5a97044cec44c6d0e9f09729a3665888c4c8ba368fcf4fa14a48cf612af0a99f31746d4a14f35a5c84932a127a435129f9781ed4a9789aec25ca52228eb5d3226ea1a1c2828996c4c7ccf62e2824dd0f4b4bc1b4f952cf612ab)
(k 7 12 0xf9538f9849cc5797f2314b4b95f1340c505561564fc6c2a5278b89184abe7a15a55c6c49e2e50e12af43b2c15f174245bd8e562ad5329a838d829684c1d3e7cc5d1b9990929255c6c868f941e1213d4799ca73792f3314a19cb74492f0397899122af2822be2e45df21524cd060e8f12223df22972d1333d83a9c294ce0f6a5969175053357a5e262848513340d3e8920e3da444f95248a657ebb))
(br 142
(br 95
(k 6 9 0x2532b1231b22c07b9196e73ad88527ca92645e952918dacc54832a84af498911231b122734f84895e651271b8baec95887a2c87c4c4590a54c6d0e1528b4255eab)
(br 123
(k 7 11 0x15f231124bc4c29c4b9534189b5c25d17a2945117379195617a2ad53410ab93952430af4f9015295259122545495050e858dacc3992e22d5a09743abc418c6a510eb38b825e033312f2b10b1b0872bd421cd3a2cd2245c8722e814bd4d6e0af296a659c5c95c2556cb08f0f6ad4b86f21d4e21d6612329676ad12e7c94b2b4f87714aad0976b94152cad56d3)
(br 137
(k 7 11 0x88a3625c8da2516b712e45d5e10e8ba2c91a2eaf08ba2d1256a5e8a24c8710a48ade36b30f612e7b21c7cc5e8a21e36d314e4b857d1c9741d261bc4ad1f538b812e99a9a04bd5baec224a5a48a745df22ccf914ebd116a11174951295a06a2888971a65d8812252e6f0976ba1682ab)
(k 7 10 0x11b1562a4426de5498455c9e36b31f225cb32ac48e4e4b916af40b2c2f4818d8ee236bd14e80a060ed3129458d75588b2ac9da5255c0ca4a031b599070dea50915e9f3091f22ad4a5d5d8959564ae362b481b489735d072b6a75114e558a535cba41d0ea11095ec45a72f))))
(br 124
(br 132
(k 6 9 0x11765865cf495a2751559c41a72f14a4e830a95572b9ec4425e959cc52c6cb2047b4cbb08f95aaec2a530d049da5e2fd5626f17a288f32c95a2ed346c8d8f7959272ab2b89aae82a1)
(br 107
(k 6 9 0xf240a5c8b45c52cf795a4f41045ab5e24f683251254ce3e2668b266af8bb2c25f2b8893d8785065e92aae262bca71965bd3d42aae2ed3)
(br 137
(k 7 12 0x236a912f516769715a8b08b8babc297174951e282972a68a277118d8871454bcec5791717789f41174546e225152578a9421ca55983ea1c43c5d5e1bc8753b4c1e3174988ba24a15b8931e27b52aec1395bbdcd38b845ab4bf4f68249c9715a9ea2cd39295e1134114e8bcf4508ad78c954aab)
(k 7 11 0xab10f1b17669a845d9a6f12da938f729f2fa287bb2cbb08f0c2aba0a2ed39ec444353d8ba565ac7b34c3dd162de2eab1179eb2e461525dafe3622f1b2ec2569194e2eab93883c8c659a71746c1c54f271971f19643d17699560f641c9765c8c65977173581ce66cb22ed343cf48bbde76af))))
(br 145
(br 137
(k 7 11 0x3dc86a2c2b4894b97e5295eab12e1ed5e1ee7b28281a2845a95562bc9ea8a918684595e595414b94f4315e4bc1cb711649d5e7b78acc09d3c4fa7b578274d645a1c97a82ab1423e8a29e2a51f55a7b4b878a1c52aad4ed3)
(br 87
(k 7 12 0x27645a363d91b1ee4eb32763db4c22d022448b86a3ecb10d46ec28f83c5230d65bec5b8cb34cab4b8ab21d521228b3ec439f5e2544539f6f10fa6594e8b8a9152877dc468a21c9f10e7b12278881a0b2e4f3d0409ec204ae3ed3e3dd1566f71273d88b94193a4c7b7d8fb0a13dd1556bf)
(k 6 9 0x21afb17e15d0e3ed1b2fd3e0e6bf23688bdcf6b332c4f873438fe07b4393e7307d3ed0e3d9fe4e21c88bdda625c4ba1d96a5)))
(br 139
(br 89
(br 137
(k 6 9 0x1234b0fb9ea722ae5af7093229f6af0ce47aec1bd7669cbcad9ee5d902a290756de234cf72955741)
(k 7 11 0xbf0ae871965fa7c3c855b4cbb978bb4f87f10e9799c7d956f793a94498cb46cfb2b8930a949e3665a1e8232d1b23efb0e21ad22515033d236f74fabc52825d2252cf4f2122479572d7b825d974b4391b13d41d0ed39787d244f713352cd36593d8d956872fd3e2ac7ba7acb27b1b23665d6c5d9968dc1e8309))
(br 131
(k 5 8 0xf12bca08c618c47a7e6649c2448927130972ee1210f3357b2c126af9ea5e43843bc626d3)
(k 7 11 0x5dc4c2b59622d56d7029aac89ab29e88a93a98ab1e293a0abc4e45593f27658bf5d93d6984e95ecb11657aac4295e4f52f55b4daf4d0bf57855c2421c9f99abd964f5a61223c4fabb89a5c27d16578af5593b0a649cbd135d82b92f7899c22657a48358fa970d67f2297a0feab15678a2d5b776989d9ae57d4c48a7c50cd3bb8abadd04a98aba09e425ea6698d34fa1c34c5798ea61a6aba0bdd96a5)))
(br 151
(k 7 12 0x2ec5b84396e8b2acd39f8ab2ec55b4d2f131565d856af5a709093538975588694e558994257a9769b5c25d5614c4b9aca74ac559dc894f57628a591413eedabd69a945f854d14a2a367d085a790d9e90d5fa46261f76d49d130f7405f745129b6d3d3d5294510a39922bcaf612b3)
(br 137
(k 6 9 0x34c34d1b1171f3dacc2957695855d2e8daccbb9da4c225762769722d1f1231b59adc1ec4f6f2a5539f64b496af612112bd2a682ab)
(k 7 12 0xd33ed2b14e5bc6c0ce5b94f1b3ee76af0b714aab36c242adf62dcab8d9a6d714e848a793da0ced2706d9ec256652d272821b6131b6590f0af59c7c849af1b7d8a543c4f61214b3d9dc6da6871536b9662dc54d04274ad2ac55a967709658559671f7d9092771f69bdc2ecb32ae4e2ce12bf))))))))
(br 82
(br 86
(br 101
(k 7 12 0x1272bc8c5152713e59916d72bc5c4baac88bfc2adae1fe5735c2b9297fb4d3e246572ad2f4b08b9cc97808f923650d338ba46576088d8c19395c3ece6899e8ff1667304f2ba2c2ba5e968711669881a2c215a62150345a7e3640c42b4c4fe464f52969a068b7fac49487312e6ba4e762761f5a6730e61cd668728a428a29cd2e938b8a10b34392f173ed56f7)
(br 105
(br 88
(k 6 10 0x27e569197c9b0935385729c42c5d3f1b3c49da46c713e1294f6865747c948b5c5ca1a3f3b9ea7c94a32287299eb1d160ce4b96536ff)
(br 123
(k 6 11 0x22e1167dca4ab157178ca843d956c11264f8514d7a1a4c399ae586969196123e769f4589311e2c33b39a7df63ec9d9af2923e898d797a768f276c73d8b3116d727689a3d5711)
(k 7 12 0x83c945392e1cd1b3c53e54d4155c5c94bfc7f84fc7d1748e8b11282609e2476932f035cae55c5c8ba36ffa084f9af17609173ec117778b93e55c248b86d5593ed707331cf629d3e4d46d55cec2c8daff88cf47884bbc64625ca72c222d4123692f18b845d12d70574591144b1c47e469706d458794491ea755899cb5194f496a3b491ae6392e55a8e99d05ff13)))
(br 89
(br 145
(k 7 12 0x4299c7d9327319a1942bbc63e405192bb110f23e8cb3d27a2c78a3639a7c4f64e1e44123655c04a5bc47da850e3c4b09f31b588fb22d9a24efb7b9fc1427b3ec9e87b7bc6e4e11646d277da1c459f6f7398a0bec2ba2d9a08b3cd85e2af0e615d163f89927a8b3ec574fb8ca4a6516222cfb3f96f2bd050e2336f0c27d9167f24a494afa28f152c45ac6771f23a444fba2bdcf6c7)
(br 139
(k 6 11 0x13378a2c7baac49cfe45893a1d13282cd57897d1488cf5eefb03e4c6893f9331fd3e3c43c6b2a58579ed0478af50e1fc3fa7d6227c871bc4595c93669014f5ef1b)
(k 7 12 0x5899a7b93d3de231b1ae1e2f927b41425033ed0e7b8f71258e9f28b07344b1e26ab1e2639498d96223cc73c463aae2613f3d14b2831b9ea1c438ab6b98f1307f4798eb18888b1e2af29655b1c506923c4b192c6df33b18e818a497b018d8a4a8484a070155839a4f1b7c88d9ccf7039c6d03439ae3edee8b27a819f67f132459033d8f755b1e232f)))
(k 7 12 0x669199d9fe1dc5f14d1f43c8c44d034388f92f137f92521c50b34928fa8f919495431319a1d4571fd0efb91a6c848970f9474c689539031324ed4e4ee4b238f9237d891a84fb438539f7237b84d6c2a4a2c4f5259192522d131f11242916a107721c2bd0e46fb89aac97a2644e2e296ff19a9f8183de22fb4981bd9b034d8439171b3dc504f9a58897880a7413c94b292f145a258e4b88c9f7117bc4d56d7))))
(br 80
(br 146
(br 124
(k 6 10 0x6125c7322e83b4c8387f8d98eb308b8daac16663c1d176997655cbc478d363ac446d662368745da645d76060a6d0e2ed273b6381ccc2c111630a155713)
(k 7 11 0x174af2ec5dcbc22c7b598c75db345786541c5d3356633577170bb2e8ca91a2e4bc40c655db34b194d74668d39795e32cd3ae929918214e657916b3162cb2263065e58b4ca08cd94aee2e5922e34c81accbb246c70d38ea4e84aae5e157170932ad8f23899622364dacc8baec91b1d9b35))
(br 140
(k 7 13 0xff3342ae3b130675d9a72f0bb32e2e0adaecce3dcb16591f170cd40d135d86169bfeda0ce3da1cc11267faec21c7b53abc7f95d9187bb2c8f4be2e8b3296489881a572923d3e2ec94b4e5e9d8f744d560fb29e369f1ec89b4ccb31cab918cb0cd5d9a72923c8988f97aae2e226ab0e641a0629d1750626bb116cb0fa44cb130b4dfe6d)
(k 7 11 0x13b0ab8dbfc22c97658c12ada717069bfe362ec8daccd38b8bb0fa45ccab317655c0c55840d666543b4e3b2f06528253c6c214658dc5d6625f1b0f6652068ebfc4ac7741cae23a891dd07398cb175db342ecab8b8699665d994ab11e55c5e6a45c69873282c79da2eb30c79d9328baeca08bb8baae3b130c79a8978cb2adef358b87320ec70babb0bb328baab1662573555bdc61566037c6e2f495db363b01)))
(br 128
(br 145
(k 6 10 0x24eab0a93e9f666a6c46cab14e92b1e5e2adee27c44a1c1527d43bc443aae761ee8925a7d04c95e365588763cf64e24a7310ec71255ea259ab30654383ee7aaf4e8af25d56cb)
(br 139
(k 7 12 0x2244591b558cd57bec46cf12ae5e50d9abb1e211f190af9d8af3de8a23cab93cf415d9a1ef3593a25f62a60932ed0a594f94120cf49289dd067b0714119b1da491d4957a898dacc558af1f66baac39acc9aa362bcd7999ae7a1cca0c6cafa833312f4b438a9a3c2350631abc439192251eb30548e75332aadeecb)
(k 7 8 0x136c714e66aec496369d9031131b97acccb23681881c94819965e4ac32c6deeab166558879d92b2771b0af9dbee7a35cb31aefb0fb24e763ed56cb7b853c0c22df6d70ab53aec504fa4ee7a4de067dace5f11)))
(br 68
(br 140
(k 6 8 0x45d661aef75585d8ff2ada717a49842ac5594eff19659c5e9245c91a5e7d8678bacd7a9112315e870b32ae46f74beba11359c5c4ee8afb29d7b11)
(br 146
(k 7 12 0x156cb11e55acc44d66226b332e2e156b332e3b511764ca7632d0e20689acd7a44d562acd311e838d324e66c6c2ae3669dbcc2b315e5d956cb8b889aac1cd6634caf5598ebd918d332c69977070cb2cede32cb3a5c6c52d66558c72ad77137cd04226c755818d9b173e57644c668cd9ac8c506265043fcd59b1710e4ee0e8b88bd146998eab89be566f1)
(k 7 10 0x26b173e4539fe2770f44df225e2cd3f3505d65976f98bd444ad3b49d5689863acc2ce1e89aae467f8cb1febb26e24f358dacc35d139aaae2f4119634c7fb2ce61973b3fcd707b9d87dcfc63d2e273508f698af22c42b4dae45d96f955846e7622f4b89cd445e96f905598f3b8f8fb9794591d756618f3b0d6ff18e55c4d7711)))
(br 62
(br 140
(k 7 14 0x8713a165feb110e44cd348d82c70b14f8b1305febb176308d35884dc8cbb2468bb4d82a70d357822e2efb1ff0310e8b9132bb2f7fb4d82d7047c5c4dd4546d1663a2622dee24ef736815e3663a1d53233088f0fb479442368b4389dc6e262467dd75ee5905723d0ea98886711754a3c2a6760f633a1c9391b1d62b3)
(k 7 11 0xbb8b91329689c6df227c4d90759a1d534129206743c8cbb35cb354843a2e52626b37cbc434cbb12734d0ecb8b89d88da9e2e29c91a6d0ed311b43b2df2c122e2c88bacc1165791f418bb2d5218e8dacc4e98e78b4c8db2df2b1))
(k 7 12 0x9b5d99612643c8d175998410efb638fb2ac9334d4e1fc8b2bc55aa5ae116af15e870fb55bdd9624c45d0e49abc309fc10e7340cda8b1131f6f749916a959c441a6ab47866ca55f4ec7b99b174bc8fa12870f71eea955a2e8f5992345cff296871562ce2ef765a4434ccb438fb558a732e461a68990e9b196425a68f25e89a9dfe34c69b5c6988f7bb2e2ec1))))))
(br 146
(br 124
(br 137
(k 7 11 0x2dc45d42bb0fa21d221228916e9ba2a5e6bacc52d6e1ecb1305a69d060a1d8e1ec8724c63cbc25c9378b5c1947543b0566ad12648d36246821369d136ad60af42bce2488d32bc48d051216e78a245ba853a1a69b35c78922892de3597622e3ea1428a749c425663c5ae970b752d1b4393f6ba2c5389722d09284b1304f18fb1d5aab)
(k 7 12 0x17ebd47417a8926cad4396224460a4e9d21293ab57f1b15e18248893b055a47d09a5a1c21c9b56ac48e97a21cbdb7afe36b32125897abb099a0ea184a7a58858c745f83aa1d822ac8558c24304f13cb5d5acb11714287598d71430955909588af22ed74e89110e9b35d7ad3))
(br 145
(br 102
(br 89
(br 94
(k 5 8 0x3d9cc26ca7a8a82650e62dc9f24e36850e6910b74d92e81)
(k 7 15 0x26c15d36a0a1c2b8fe7b07f3da829f1354289a9551222e651ece29309aa155a46c7f24c9b29cfa29ce2b109b3ec21b2f459f622d2f474ca53d7c474cb45438651164bab43299d26184a74f88b46c6515f0729cf6a11191c48a2c6f12049986749c6d0a14e932a6505f6b2a3a8721a4a536b732a4415d1622cf62049da527b24c8a18f3b4a4b713b63a4ccaa9))
(k 7 10 0x50b1c4c9515eadc2f4a91429f4d93729d262b4a91522f4994ed4e7b0a92c61a3e91b19d4293638ad2770d1f42254e0e66156a2c5897a194bd8f83c93353869653ea6d6f0321a1ed170af5e952878d85695cb105edbd474d8bd2653b539ed8efb))
(br 137
(k 7 11 0xad3c4a7156bf21a9c95226cad78adc21af15b8f1599562dc8396eb30bd5995aaba5a5c3c50d2f56e3056625ca714ebf07325d124355a50add570f0b74d9562750d3c55a0971cd6e9b17eab3ed7aaf01963e8759865504bd17ab74d8851f4bd4994717a1e45ea1d5b590bd4489d5095b1d55b1c25ca75884d50d56a5c7893aaf3d853a750e30485284ad43556099438ab4bacc3b8773d89d43a6d7ad3)
(k 7 12 0x2b4fb1e226a8756cf4b12b25f9620cb3ecea870f6658c77dafd5a2b4a98f6a0afd7b450cb4483bc0e020e2b35e855c055a26c2f536c734c4c951404c72b50e2029b5eacc8c88198ead43880aa3030b380942c717ad34daae5e32c50a144d48543ab56213a9b18e2a636b315e46c9d43b2c285014e845a1c5098e9b4288554aac3593624501558ab59af57f1d)))
(br 139
(br 89
(k 7 12 0xbf8dc745d8f12ada71313d8d843a849ea649ea7da6d70559fe3609ed0636505f6871f6bf5789f09e9fe36876b855dbc9315f1f89ab44b9a627d455784cb4c5650f1b6b91317f1b8e87da271941cbf1518d9f61cc8f15c69aae268948af42834b4b95e458a10ca3e8e2935d8a8cbcb115a2845ea24ce224ad1951f417d9412b222682a894c4dea280a834509153b5e36cd)
(k 6 9 0x22caf668cd89aec2b55ecb15e2b626d31766584fb2d5e32c4fb4dae2ac55b4cbb89b0454d5e58d1b2bccd44d762c4a144da707))
(br 89
(br 102
(k 6 9 0xa0af512a29af1b17a08bb5cfcb5cce0657c56a026bd4e36b715f31d29818bd5dcbc2bf1ba49025890315f81dbe8246c8f206022b5e33b)
(k 7 12 0x2767d2062dc16e9b21ea6ab8dafc639ae18e78cfd1b34d0e1335147d335b8890e244a4d1f55c4c15751898872a2c72a2ab4a606284b169cbc2c5962c4bf8d9031af1b13222d1bafc4d6e5046bbc4b19d8d331c89a2c818c789a6ca496280cee5e0a2308ca2c4ab3517e4555ab45f838922ab8996954e5e2df1b2fd13a08870731c4858dafe02bd))
(br 131
(k 6 13 0x87a36b70bd49b1c8d8bd4bd3613693638ad27644e367d2840a1949325ea4ea69da6d6f0308da7d7e2dc9f08dc0d3ea1668cd44d7abb20628494aa57e2a562cb0ad2f65ed3)
(k 7 12 0x335772b256d305697e2ad372f42c0c498c62ed32438872656e2c5413c6761e29d2b5571325e638cd17a973c56e0bd49afc1f52e285122b49717e4ca76894593b2f4971329d91f5ea2536b7818b106b9ed5a5ecbda62b446d035bafd96214ad1122b4bd69cbc24e3610e4da74852f606bf0d35092e10254a853a1c57a34c8b25d5a2444094278a74ad18e5792e53a82bd44c4d573f))))))
(br 66
(br 128
(k 7 13 0x12faaa6a31cab2ce7a5fc8c5d966558a12468dacc5ba2d7e26c4dadcab22e46e66b31a62b4ab658ab15b3346d66f72462648b818549566b164a1282b38dafd0f1d176598ab04bd4d6e55b2cb37b859ccc559671b5f843b2d071ee438a12648da7ce6b38bc2427d7a5b9171ef1d558f74bc7bc7497a7b1759b5c48cfb5f822d371d5b854d1b4fa85175d87dcf4aad051718e4084ed1722d155a5ec7566cd)
(br 86
(br 102
(k 7 11 0x1e2b724648cb735d2648cd711991add1703049c8d7e0f69b63bec2dd168995f283498d845d454142519283499d8b74bca4a6aa0c6df22dc9f13db29f4438f149a2c46d1943bee460b199a2c919f6f746ca4cd62eb3)
(br 132
(k 7 11 0x791a65996465907698ab27d2f59a263fd7e2cdee610976989ebe5961ae971ee44daef955823687a9a4c39a7c3de3a7caad66711557c87caac7cb2c7ca6ab343869c75353e5ee26acb2ccab5fa84156875984bbfda62ad173fc559fe9ebe596b1)
(br 107
(k 6 9 0xd30f6b322eab28a292d3157138e9e423ab33788dacccb3e91722681c4489be42cd17506271d459f68710e558b32aea27c8d30ab9fbee22f7)
(br 127
(k 6 9 0x1331631f1414764699afc40cfa0a3233e5160faa0c4d8e9b0b18e8bfa0a2eab10327b1ba0a2e16e8b90f1b16243c0d16cb2668b87b3e8a1a2c7d223553c88ba7c4f9f562d3)
(br 137
(k 7 11 0x8b1f6bf31c3de2e18f237daac8b8ab2671b8e9457d8f94d491d14639e288a831d45acc2dd1648df69b12669843cbd662374f5b8c70d331cb722d1469a8a63d9646284c712faaacdf2126b32dc6998e284b15bcec5f98e50566878e88eace2e7d)
(k 6 10 0x7d59a7cab166659f68713e55858a2cc712f48d16bf08b81832c454146646ab18e22319458f11bcab1e255a2e064cd41283498dacc509e2266a0c6c8b588b1166a17bb2d0f1d))))))
(br 80
(br 170
(k 7 12 0x1090b3439095b9571329a7c855be62617e3e87b25d17418c8f917ecb1f2bb34e12ff2322ac69ac4bf7f83dcc7a2a2c5b98e599a67d8983e87b45acd9b23166558a7a0eb343863a6d07136b72ecab89883acc42656ab7b865a46819575d1164cd257e0ff6998ef911b598b33e59641da6875884dafc7f89741d3ebb13b848bf2468745841ce663cec8397f1b37acd9b1d)
(br 140
(k 6 9 0x4cd132c4658b15d8bb8988b1f5a6ff1162a4fb231135993e44d6e44d561f42ecf6a0a2d097f8b72ac659a69723a3dccd4f962b38b913334611ee899625f99a8b17e899f64745)
(k 7 13 0x43d13226ff059cccf77cc5c266bb40cd37fca42ccb72ae26244d78b8b366cd446d762ee0610e2ed44a7a2f1b598ab10759a1da6132b709b41d0e504995ba2eb31320ba69d162ebb22eab8991734c21c9945e36b3132a08878baadee3fd171ee22d772b2828b95610e378fb5359c6c4d89945d7645d4155c4c4c917035f9031164c86320f1b28b138baec4591b8bacd9b1d)))
(br 140
(k 7 10 0x7dafcd320e66aec5d9964748b4242fccd489f536b708b3ec489f57e3fd966baa4849f626e462448b9f72325ce22fc8b12289c5c89bec7da2ed744aac2ecab7f86d13e47bfd9618efb20ebb3eac447622408d7474cd3891d1f55211d8baac5fa7c7d91d27e2e891178e994498f63353e7d48869c74cd0ba24648e2693639f562b3)
(k 5 8 0x4cc4d36659aeb704fb3646264d78884fa462eb31ae05fbdcd788bec44cd79ac5d22ab)))))
(br 58
(br 86
(br 170
(br 145
(k 7 12 0x5043da22a09f6872c47d88b32c6389393bed7e22c17b4588bedeeaf05798e9b22c69d1c93a78d349cab1474d956c7a08939eebf14193abc4e50ec77dc4c22ca12c67222e321a68da075b5bd33a0bfc5b98e31d364644992f33504a896246cc7a0a2d6621c21d1643526bf2823db1df6cd)
(br 127
(k 6 9 0x57c1c1f666971f25052ec718e0fa9712e8b5b8c15fc0c848e65062681aac2c4bf3e839a1e1245b2c889119784e6b74120e57883ce52f338989b23e8ca5d62d3)
(k 7 11 0x1274250327697b4c34e8284c4c5787dbddae0bf2bcf6fb898932dc44deeab09755b2e133f0082d797a2c4395efba2847e2658cec434a989cbcfa0f755d4c899633b84acc25dae276b332d0e42556c125e4bc425114399a3365f1b59888a3ed70e64bc25960d745c4c95a2610e738dc2556f9)))
(br 162
(br 145
(k 7 9 0xd37f8cb57c5c69889abccd8f89b222af335668b18e44d3617e899ee7b5799afb1fe3ec7dbdd5e6691314159b345987b7dafd525ec645888b1f6c732c7dabcd37884b98e69c4c22e2e7d8fb5fabe230d)
(k 7 11 0x1671335c4d996698b74bd667d0f76b85ba5f4f89a2c23e9789c24599260d7458e71355a5efb11657857b2d2e12e6b95ecb1134bb4d821fcaf2265799a970af47843b2d2e570af7d9a68d91b12f332beb7410fb34eef2f09749d0e22c9766ac567170af1e5a6459332ac2fcd745c0c89b4d2e0c789a6c89aac58b2c4cd4189962d39f863c4c3995e45b2c558b11161ecfb134bb4d82ff))
(br 154
(k 7 11 0xb331c7d8fb7b87da023ee1b231962cdf717acabc2ccab7c855be4558c77dc8c599a655c5ec248c2c516f94461b130f90e717b091186855be5ee0cb608a0c4df26f0c1aca2c9fbed0ed716234cb380c24819f6049bec388c28b91d8566cd)
(k 7 10 0x7dc8ccb09791acc5049759ac4659f61f7235f89db2cfb7babc86a7e21a7d598ab7c8fb46488c364713141898699f72f2adee3dd137cb5c40d13559966985058f1332c58b4cfa35c4b89758b4e66434a19ae86954889196090d589f516ff2367fa462ccfb9ca52cd))))
(br 134
(br 102
(k 6 10 0x1f6bf2ec2fc18efb3dabc4cade469b10e08799a44b197894a44b110e5b95e4bccc63871438f65ba2cfb918b89f29aa444bac62eb3)
(br 94
(k 6 10 0x2fc5d92e43a265fa6cb31f26997e35caf1f29aa45671708744d3659c24578912bd120489ed5ebf918af0f697a4566fb)
(k 7 11 0x899fe32d133fd42bf01de12f926e26244ff5faec0f7133fd7e658cb2ec97a46515fed34dac42fd2626c28a7b7dafc21df6cb918d32ec25e8acb8b83d936d32665fa26bb22ecb7fabc50962116ff658892229b89845bfe0609922e269b32e46b71563eda62dcab6b8b1226af11384aac89a0691add361095b95e873dc20eaf8ba1241dfeb1658cb3ec7d95648c91c5d9727145919f3131034d95665bfd7e9d)))
(br 128
(k 6 8 0xb32bc97b5c5dd5e4b8b72bcab6096634c25d5e4eb2cb39ac5c639565984cd557e166f7099aaa6abf5782bacd9b23)
(br 140
(br 170
(k 7 11 0x899ae8b15e6bbec5b95e59aba2cd527d1661f57e34c8b17efb898699667d03d956bf12713938b37bbed5e2f422cfb54afca08266a92bc6d2258acd9b2315634e5e2ee26668d332d621767d2268186b91a2d7eff)
(k 7 11 0x1f51335c244ca2dc4da26bf2cc89abcfb2306b23c60b5d1632cd384825d035b97e9b34c54aecfaff24e54859994fb5e832cabadabc65a5c508cb5795658b043289166962b38b85d9a67d15644d5e891064fe262fc7d819a6971762fd96899a6c17f82856e6582dd52cd5999419a89a6d6e0f6a95f8b1162a9599f64745))
(k 6 9 0x1ae2ecab899bc7d069cbc81afe364b626ff0c1469f21828d9ac5c176559bc639f626132af133139186997733069976f989ce5fe2ac58bfe1355)))))
(br 50
(br 154
(br 86
(br 67
(k 7 10 0x19709196506062830380c7429c8bb0a822268ea2d4206d145f72719655c760323089d041c4a189c25562368b65be414e84c4d5629e0645c8bc2596c10798889195e570fe9b1f68495e45a4ce2608f95151d127aac2542b3)
(k 7 9 0xcb142ab0a155be455acc48da616628a2d6e116b7638a7246c712363880c8d4eab23a80adcf29b1665b849ace2e0937d996bf1013d89359bdc3d9619ca831391abc478b72ad1624c40d265b9113e5568ba2c822ccd308b659667ca4c2ccf945aadeed7))
(br 94
(k 6 9 0xb314ec12469b2bc0fe57a24998891760b5c5d957091ae8e85f9af030f78eb4e7e26d17608af25e434fb5fa6e4701)
(k 7 11 0x113045c8c5dc5e268e860aee12bf18e7d92381976a702454e30491265370d1175da862610f036badc449ee5f96e32d0e17e930bf5db062e3ecf128478c347b97f0191abc55887196b722e7daad2248c55be45596e3ed5f1111757bc48188ba5e876987340d6e45c8bc9d0955b061a0f6ab555422dc93aac0875b97f038ecfcc11965f95629c55c75364ccfb3c465c9c2ad331d57c8e029d)))
(br 170
(br 145
(br 94
(k 6 8 0x1a69b0935f96607b5fabccd4dbec26ca8c7cc717f018ea643ecab2cd0e57824d8f13202bf4d880a4c80a359aa7)
(br 70
(k 6 8 0xbf17e66abc40d7e31d9aa718e538cd57863c4cf7136cd5bcec5b89b5fa645f880afdf6116b710d60b1d3620645adcad1f6af659a687)
(k 7 11 0x10e999f62ac55adc7b53c643dd5e22dfe15e932644e4aa8b1a6639f6261ee5794f504fb63c4c4d9334594eff49d0ead08b21d5a21d7e5b889a850d59b348094213255c055218e80aa431c871ed66a1668439568b267192bb511564393224c9921e9e10ec7136abaec442cd9a54d055b1d)))
(br 127
(k 7 11 0xc71370334cbb2ac24576264872f5831f17665c9c0c13eadcbd4d8cb579560f7030bd5dc1c2f626c153c6444d09b2a3a34c265771319669a1c6597681afd1a0c6bb66a844581f5f283638b717ec1818731163054163c4d035583ea1240d16871094e916bf65857ccc8e9e5a6ad)
(br 124
(k 6 9 0xbd0639a65dc4d4e8d0bb9d8d343a841ef1d6584be1a789391cd568b08722d56c789941078a1e9e99c744387355c2459b3636ad)
(br 142
(k 7 11 0xbf2dc56b4c5b878926ad43b2c40c84b5d5aab15e17ab781887658af698bd24e81ab5567b1a6439371a65dcbc65ced2613b7bb2c8daec31e5e26ca129e77035bc1c2dd225e85390933cec872a67b508cd061afaa73311644d1b4ca672f03c56e43ccc93898870de45a129366cec84913a0aad5ab3)
(k 6 10 0x15a57a4cb72ac4689b35caf5e89b116d70fb89abd5a2bcfa849ec4d90332cd320669cbd0e1af035b8ad2f556c12129396e9d83ec4c46cfad7978fb2657ab3)))))
(br 86
(br 145
(k 6 9 0x590f649aa426caf88914789828d0932748a21d1a2357b6118250a96166af7b99a2dc4996ecd548f75ec646099a126af26c49b346395e45a1de20b74598e69c4c3ee265fabe230d)
(k 7 11 0x35e5efb40c43b2c81aacd30cd8c843b2c81aacd32a6031d20644d5621d9669bfc698cb438bd55843b2c43aae2e0c789aac22d7ecb09ed37fb0416e7d479364386ba2caf15e459f52608a8b17a8f0cd4595e938b94f45c4cd1789c663ab3))
(br 94
(k 7 10 0xe288a9c4d8ab24c7b53cfc53c8c2acbb539134db04578732bd1d0cd53c8c5799b1744acc3ed261f3173ed562ad7e15e93598f90af91bec7cc25361f73b22260bfd170f678966112b32ec9b60cbc99abef919a2cd5e3e55b1f34f4dc8d4f0d)
(br 102
(k 7 10 0x26c9315248d42bf08c943237dabc23448e7689538f948d36b7031a9dfe2821be3a24ccea129e2e21aa77caec8c829e764662e33a4c8e9f28712345e1a47632b748886a1c2ec5c1bc873388723717a4c748c90d919ed42b3)
(br 78
(k 6 10 0x55c74a7a66ff19654d1d55c5c7d822c7b99ade064bd1354cfc8c845cfb57c461a50c8c52d6e69956f914e5b889c5d0955821da6a72dc899f684aace626ccb21a1162e48d2f7daae4ec1)
(k 7 11 0x26635cec8718e65a0618e9b0c6cb23a7fa2e91a2d7e45c8bb0489be576a11766b99645d7ea91175d8d726c872ecf62fcb79184598f0d34c86aedf2a71112dcff3dc7da1c49c5d123ecbb60865c644d8cb438fb5fc3646af)))))))
(br 154
(br 42
(br 86
(br 102
(k 5 7 0x86adcc791c0c4343db1e46fb10e2c4614f91224687236933891b1f6a0c8c86c5d42b3)
(br 107
(k 6 9 0x1ec44aac8b93952d568b156274f60e6af4987cd85410e663957114590427e87a2e2618e87adf1339a9608b88c4e06871662cd0e4f8cb2ccf9498872249d226699667ca2d56f7)
(br 87
(k 6 7 0x8b24f1b32c86a028bbec8b99645df6bf236658b094280c8df6f71178687dc8d17938b72832345c8b94124c7b91bece713)
(k 7 12 0x50aac2aa8355b043dd32b324646d6622d962aa8b2fccb14eab31cb3818b3434fb13a3f9163047b3987b93b2e12116b70fb4e8a145aac559f6c70fb2658e45ace26871f2918b32065264eab9794b1961fcc718e7959c9c8ec0d0e08eb4d5649e3755588d303cacd16b70731e56e3ed4143b1e269b))))
(br 134
(k 7 12 0x15ecb16e1dcf6a716ea103dbecbb57a2457887223135ba6c4cc994d8a189822ebb60a861245d5ebf1a635ca1558d714211144aad4e3e5114dc4d6e1f665bdc8b94e4d9431357927183130cb60c5c89be480c8d7e9d0c15389922e915992f44c97a27234d84cc8d7ebd1363c53248d42cd)
(k 7 10 0x5d99ccb2dc5d99644d6ef93040873396f137c91391d54658a75b8659571760aaa9d1173388b99d6613b21cceb31035f8a759c8eaacd1763dd5e2857e26c4da34539664bd365fa657a2dcd73ec57b4c7b8f757b2c26e3a7d91d48d1765afd3b01)))
(br 86
(k 7 11 0xc732cd32cc3893c304559c5966989959bdc609f659956bf0e218e7120822d667127425ce2ab58a6c3d9265b84f8f6b332dee265171f6935fabc45d1622471558a0aac559ec5b9568b07388a8293208b334c9f09db2cfb88a4c22ce2ab7bb5c09dd86467b1ae45d1b59a4ce2cd)
(k 7 13 0x8babcd70bb32cbf5787babcb76b89114ef9123234dc342fcb74d9ae3dc8ba46bf57c0432d5e6b8b74d85ba6c69956af1562acd38bb5c0e64dade260f1919ecb71f6ab1971757855c5daf3d4485b8fb55a6c45d9629c8bb2cf7196bf91abc7ba2ed780a7448932cd)))
(br 86
(br 145
(k 6 8 0x11a2269b17eaf228539f711aadc4498fb438f234cfb46af42be221f4a73fcaf4387dabd7e14ec734c29d8e69bc6270d)
(k 7 11 0x2dc872ac55c7423a73659571710e5f8bf65863c4d562ada6ff0af4990e558ab8e88b2adfe49c7d855a2e26f12266bc0ca49033c57b1d2066587f22d5669bfcf73f1134d8ff31d564ed273fc3995f176581f5fe9b1ee8989f29e5e7369b045e8872c434cf23991b3ecfe3dd5e9f0f1458f157a4e2eb3))
(br 94
(k 5 8 0x1669113a5f8bb3054e0677c8f68d246814d8a70fb4d8f959a44e30d)
(br 78
(k 7 11 0xf91964db046989b57810f2f69b054e1f34b48c48d37035b8f71eeb72c5963057e7d1ee32d5e32d7e45c8ba22fb558af2de023ecd32fc45df6af091a228b81adc888733062e7daae1a890cb7f956474a745d6e4650d918d345d2349c86a3455cbd822dc4256eab34df2a1)
(k 7 10 0xaaa9c5f8cb2fd5e1237dabc7ca46b74d92f4ecff45c5fc8d4f0d0cb5794e2bc913057e44444d5ef916ec14d8579627b136c18c8af306027d1333ed178685faed3e21c43646fb45d5e1177d9a6af22ebb10d5dcecb753a2434d5e5f8ff5d996524ff435175b8cb5545fc36460bb7f8d332c8997ebb8bc35820875f99cb716260b4c8da1a8bb2c44eaa44c89877a597f1786aedf2a1)))))))))))
(br 134
(br 90
(br 101
(br 127
(k 7 11 0x1365584d956c139c9c11e6d11a2365a90b04f2263533e43e696c14389fa0e7ca0d2358abc4c8734a9534daec23d5640847c9c41c634ed1b213c88b0ea55a4635e769b5889d9bc631627caad2a0e29b2544d95c4d9fd0ed323a2c63225e9bc864610b559dd1907911a872fa6e620ee9b22cbe91a54d2fa6a1d8303)
(br 107
(k 7 10 0x49c55bdc3dd56fb25e16665a9c6d03097a3d56d316627e4fe673b4b8a9a66819b56e3dc43b4ca988f699671b55c74999a654c58cccaf34d8211657a645692743cca2666f21da69559c5c8c88ca3c8da6681a6d822bc3f87f56a5566243333dcab4bc2c578873f887aacaca3a992543e9829b081a66694750e972789925460a6c2b23fbc63623a4f1fe06873284da1da723)
(br 87
(k 7 11 0x1e430532f712791ac431932132b318dee11b3e9829b58c2c4c4da1027326c99839f226485c8499bdd2e1324d93c3589b58bc49791adc3b9311e293c8d061dd321827c9e5362168e9b485b04f91f2d34792eab28e1a731a988d182b19d85992e60d4c69a3460ac62e54c8d13ab191848d3265246559a6711234cab44cacc5693338a5e3a20e972b5f287)
(br 77
(k 7 10 0x34c2ac8769cc43f90e2ac3a92a876981dcf25587d2547143b4e632320e40c9d9333327c2c266951f49e24cab0fa4aa1da62dc43a5e7d254c1176b184be41dcd220e654c883a4cb73e8a6a348399485956469c4216772de0e2ddf27d58813328bc6468b2b21172328c0c3e8e2d325d0f1d)
(br 132
(k 7 11 0xf70970734992e69569074cc84b11072ccd39389981856c04714ba1c254e6182951827325d0ef9127479261666f24d2e1c49920e7c9e4a6932408e260a54e61948cccc27916404c139d2c1cd67272669718249b4d0f17)
(k 7 11 0x15af140c40e0e62db40fa3ba2e46939071c4ad7b81bcb19e9f4710f1368e2ad9984e9f44eab6064f11b15af74991b0f140e7e8b16683bdd32277273c4b11630324e81c8d074e99455891a0e3eac53ad3))))))
(br 91
(br 93
(k 7 11 0x113113330a7839f30914d40dfe899f4808fa44d1d3e46344b344762619a7fccc8ec0e0e0b238a348190b474bd446267d4b85ec4c97a064bd1189bfc9d93344d034c9033191b5ec743a8cd4c8398cecd5ec2d122265929a791333fe962f59a89a25f29b)
(br 85
(br 129
(k 6 8 0xa7888278aa890ca2254ead8ea1c0ee7985bfc25c23b114493e264750e1a449a032f126226031d11260c2cf29b)
(br 137
(k 7 12 0xf92363e427a25e21070b112f9a5abc446167c88921ef930443dae579f26093e725486d1176ba2436be5e28b090a228926e164c4c13e6ae4bd1d3e6360f144c74f9879cc3888ea17573fd1255cff56847511ada3e85a253697)
(k 7 9 0x98d6ea6d728a1cca94be631109b57a12f914e5489b2b453a25e31d1366b8609cc88c855e7bc2c4b921136f1578971211e58a4dabe9626c438f2d70836b93678abe360f998a6c4f4e6d70f19e93d90c761f23)))
(br 77
(br 129
(br 136
(k 6 10 0x8b25c328fa18d1215b28a24931f6264f23a3489d4fcc12d8c14592e870fab11fe89a8a48c898e95725f231073ed2e6279)
(k 7 13 0x234ac9e52109eb112f2350e18277235624bc8d26a2c52f25f532369aa72a6653ccc483a5e262a29cc989e6a6cd23e91a5e1e52f2b313989134bd82246609dc3ca364225c98b053958bfc2748d20279918adc843cac60e19a899cc809e480a42a6a764ca2d120c65ec4c38a1cb14bc7425c3eb05622259a22490a9252c9998b04f30b))
(br 137
(k 7 14 0xf923a7c99c25e85a3b3123b213c48da97114494b3c458a2278d7df24e427d2d828b131484f129711449119187d222bd7c8968bd1f2633ed2ca9a773960abc57d5b989e2918c14e5f30f0fa56d0b4cc9e2234b25f337f911111476b6476664455985ceeae494513c41a5121cc6b3eb043ec457a97)
(k 6 10 0x334669127c9833308b788bd1e4e655422475264e63e489112675ed4d9b1b12546ce613d8288860ccd23908755885ea259aaf162668a99212c51b339d97a97)))
(k 7 11 0x972768ba263dd5aaf2aecd0808731ee6d78ab63a194bd0daa744e222128992366ab433646a78d873858a6bfc52d0f111fe66c8c21c7d535fec119a893148491d89884cbc97c4491851a6c85fe23a892d32366ab4a6a3a85a222764cc750b4483ec450b60b5d1703))))
(br 105
(br 96
(br 127
(k 6 11 0x242ad0d72d9174cdf69513eab1620f29f13e47d3337b5e765583e499cbcde4fa557a23490a66790de27cce95a6825f4b90a7281a4f5b20f6f1139c8771f26793ccd0e9b)
(br 107
(k 6 8 0x25e9b09d9e55a9f058c6d2f5390f46d2f4d880dad2f0fe93c6d3f2325e25497a1cb1539334bc07920a567a56c6d3f17)
(k 7 10 0x162a715b979f25591122e88ac427a652266b2f12a3ebe54e8713b538938e6954f9562ac236734aa7c14b46d3e953991343a9e2f091629793e24e7925e8955893a5424f1b9d86524e7d97a1c3caadf21fc7712a19cf21e64e9f14bb58b7c0cf2898770d25315c9793c998ae6793a1e469b)))
(br 86
(k 7 10 0x2553eb3112ff0954fc8c49847ace762cd5625e41e3a9b0956baac3c95e4bdae9f91855cbc3ac1dff210954f82868dd653eaf918ab7f84f9571b16691c84f78ec044ec9b499fe475563fc6b8d726e469f1fe49daeab3c8631bc53a3aab89855b5def11)
(br 71
(k 7 12 0x9e93626e02b305590e9b8dcc50725e8495e27cab25e9d91b237614e525a9a1c3e907438ab0fa874d9466221c49d361f65864f3b43c9602f923a1f552598a92621f63b5b4d8979f24663aa726e762333b2bc2a65e9b49849cf29b0f2d74f87c8d797a2497976939e44f4f73e46bcbd120afa9c9cf33109b388f72ed273cc7557112262ad0e6b8893e53610e54d2f99a6e0eff)
(k 5 8 0x14e29288a3a194a692663234da1c254b10571fe9699a1d36ff))))
(br 93
(k 7 11 0xcd08d25e66ff1fe474ff0fe3e90f8e91b3b0b34aaf5369f0791c53e27c4fc1dfe4ec83c5c45d2713098a4258cce0eff3e8792c488911abc4c99a26ff20e0f30799883ced669f17a225079d8b117b137c883cecbd858839f622934d8892f4f91077c97a9f3fc599122ce4a2669f83c5d9a8f11227c4452b0b838b31ff078489f1fe8913e12a8999e16b313e7f896a233147617074d842e624490b83a559a99)
(br 89
(br 96
(br 133
(k 6 8 0x6741c5ea5c1569b4bc4c2ba0e2664289931099a59434bcd5eeaf0819e4de18c819bd2a4ecab98d2e13632913314c8569e425e8a98a553ed7)
(k 7 12 0x83a6c8d89789cbc2265e46d1310e4bcbd36ab01e636d74aa7c348d72bd3e21c9f13ed72a64ac26961ccd79789398dee7d845a1c4b9eeab89c5c4f521117114385593143d0f4b44ea62069b22cab978bd17aaf103b5a5e8db5d3f230f23e82acfe7908f439f65e21cf75785850295848ab045a9c95328a49f53656a1e26f9))
(br 86
(br 171
(k 7 10 0x15e4bc4c8999af91368d913336771d1363c5114bd3b8da7c0f31d4d88ec4daeab0795788b3ecf16691112e57bc6271703ea4288a5e264444f8af21242444f125cc7130499d4c278bdd5e474752ac90a267bc45ae1131d1364b9d44768aacc044f93949bc59b0b)
(br 50
(k 7 11 0x8f136478af4cc2c1e313335161ae95336166f1aeab0671fd364750b3c59a49cf7132f12462663a85c855e9322e45e5e12622d3b4c9274dc76421164da371d7891b09e338e6458fb2f3e481a367b95e6915e939ee24e068dc762287)
(k 7 10 0x213174bc4d91d4388b6695f012265790b7b8d721e071107d7b89f3e436c750e66bc444e3a49d137c888c0c88bee5e25f1324e89be489878c4e771d49927049a032f8ec0c4b9ae7b9f288893a5b1197c4d562bcd7081c762226e0e27f0323a8b97a1e464f)))
(br 76
(br 142
(k 7 11 0x5544a0f039d84cd0397a226545856c3d154e6bd8da1c126438938899421e2689adabc979ee20c9d8738da1c78a6288a2cca22d2f0c6558734388b37c6d12d710e22685a3c8b26281916873282bc9f2144c818bd8da1d129b)
(k 7 11 0x44d1b3dc4255b3ed135785ec6daf172632315b2133d8da0e06b98af6461033caf6229f12740d1baca2246e62045a1e068dcc5360ca899ce1222c972ac438a9458e71b48daf2f107989135649a93731579213dc9786f196375925e8dcc5af0b))
(br 71
(k 7 11 0xf947455a248ea6c37926439562ad371115e49d0910eaf7c8af88bec26e5e4f8870714f9ccaf2624c65e4fb362e1f4af0f29b073448795e87332a1c328819c85ecbc3a9013c90230ceec2cd7c8669bc57889669369309b5e95f2a70f53a1c272433e99a839369f2ae3b1b055d2f131e5363dc6320e899117ba4d5f0b)
(k 6 9 0x22e13d34a6e462069b9791b23681a6e3a87091d2d5e45e122548712abd4da7c4c51d4d837a5d9b0b)))))
(br 85
(k 7 11 0x44425d317bc2ca9c6c23a2795e45a249788c4c978f725e16224af112738d822e5e1b63a85cc488a5e8911185a5e978991112d4fd2f2f15f1b91a641ce368588f22c42d1d909e249d3f88a241a62247cf78ea16978991b2370f13f97a5e46ad)
(k 7 10 0x27c99123444a59628dc5d3ec10ff21d4e23699b053e18a5692160a7e068b2064448da6456a5e164452f46c8da5e8913e4392ead919032662c49dc8606ff23693a0723121579574bc90962af13b378b1484c6979982557a738d919495210df1b81c2d829b)))))))
(br 98
(br 107
(br 101
(k 7 11 0x22c9912699a4681a74246994b8731318bb4c848774ca5d3aab1231f6ab263174e88bcf4f748abc919f213f4b1bc85bdc458fb266421bd2a7bdccee22c9945c4f927231f68b9b44a53e2533326616971a6459334a9eef9b0891a647ca47332467cbec7c85d1b663179eaa434c8b2129797897439ee21cf7888fb0f22beb3233e5e2264971273f0937d8974cc8e42ad)
(br 85
(k 7 10 0x2266989522ea9226368f089a2d120a74961f23125579171308939c6d3ab710b44c87c8d1b39844c6c3d90f52d1313458f713f97c8c44c4d2e9910b476261ce46789a624c2f89e07b78c467e3c5f31311388b4d1624a1e54f2323a91b4c4764a84c4d2ead)
(k 7 9 0x7cadc99a42af17a5387ba7c93568274ad3d90b445128b5bc0c538892455e2a4a74c83da9c3da7cab90e9356bec24492aa4af2763e4caa7478931162b289909ee9f0f24752f45897a4689c95093da5d5ad3)))
(br 87
(br 101
(br 123
(k 5 6 0x84be484adcab1f70b153368832a6534b84b90f337c843a456717)
(br 144
(k 5 8 0x48c8eccd2507b7fa162c22748d2869b2791bec34dff09)
(k 7 11 0x133123253e424612ff13a468b748c5c20f1b49e4a0c31b0532b647278b9277d89d20ea112e9184848d11369f277246599232467b3e4ee25c9d11759a44a761053929114e62e45e13070d25151620250d65458b8f92cdf60f67ca8612ada5a1c586461f33b27f23998ff27c4eaac3c6467ca1df62461221c8d4444e91b31069516c28111a359392371143a462f3d)))
(br 91
(k 7 9 0x3c4448f189a2c3e6969191b1f3230f9a5c4e2e1ef0b48c92a723e5177889388c4d1684aac46853489170893890247523339e95d495094ce420978ba128d13d14ce245cca9128485875888752f488aae4a4b54b8ba2626bb)
(br 86
(k 6 15 0x1233d88949bec17a97044d213dcc275a28d28f85830a3cf646c8dc248b3ed0e46cfb06d44c8444afc7da131349884c6cfb3dc894facc7f8f627d232127dbfe421ee26d3)
(k 7 11 0x1670b48c48913132425f889112bf89c94a7252243459f88729c59bde26fb043ceda6899131572185885a27250ab44c5e221f259a1cab42c7c89344853953186b2870a92a691b0912f712642457a99318ecf567178da3c1ec3dd2c9d8934cca79194b13e48cf62f1b0c30b5985f93f3b14b3dbfc9b86327e965fc5c9097f0b5d88714b929ec4990ea5c5c8b9431434b84bfda707))))
(br 72
(br 91
(k 7 11 0x10313d4463665a1c8d93346d6646c59cec8b81afc54ebea78e6858b31cc9765a06f71075d89712eb341d1d65a070910729d76ff0bf81844c0d1644432cf442e9681a649689985a5d6629c990f236a5d7713)
(br 101
(k 6 9 0x11d0de952168bbdc1dcf68384bc1d4241c4ba2e45e0e954faec7b8fe49d3b4f5073d897a5d2605319d099da553e1f64cc8c69c5c4b9330920e9ec750eb3)
(br 89
(k 7 11 0x9f27692c741d62f090ce699167d8a5c9509839ec46c7b9791b4f9130ce474c621ef74fc6e2e85a3c46c8748c4b97e2bc5ea648cf611b8bbdc35afd3e2235b40e3a07b5fc4e1621d270a7338e71b1f6f706b5faec84ac33317627e7685a5e5e99)
(k 6 8 0xfb1269912a4951e0f7071fe8f5488e88791a2f0753b4c4994e255094f84764a84c1cf642c6f20e549ec34c8da13074aa7d1e3fd0b27c7b13e27d7e97276978633c89f40c935fc1d32bb))))
(br 67
(br 105
(k 5 6 0x549664251b53c1c59a4a84888cf50753a3c8ba121c566cb)
(k 7 11 0x398fead13256a128b0fe4589192387891a9e3673236919fc8da463c6268b5690f1117b8425f34b4b84fd4b88ab51713073223135387cab5171b5baac25e7e242ad458ad29c8b2a6362b44ba66121333d2fc4cab44c8791947156a2c4b65e2656e2f55a9789acc2653a2cd163dc56ccd2e25c4eadc3886525d32b3166116a17c87b4bab6122b5fecb))
(k 7 11 0x12f56b4ccb087c8532b313a32ca1a76bb4c8d332c9daed430709f2b6765585117659956469c662276bb32cb70f756aad42f9103558ab40d9627c4aa2eab6985696eab1123ee224256e4b42aa6213e9513e9984cce0ebb00f75b3ca5d5a7db4c2ecab93a067d83faacb7132bb84b2ce6ff)))))
(br 74
(br 101
(br 107
(br 86
(k 6 9 0x48cf949bec24df68b9a42ce2e588fb90846df72378d64928f746d033fd1648491bc4c17d845b062f451f240e4258881bfc45c5d8309)
(k 7 11 0x13345d821fd261a69f0fe933b860ccc69c5ec23ed174cc9f1233fa4c3e86d8b8671246d49b4e7a34cf90fac11833342536b107b3e4e61ecf97b9091f317699094baac4ca124e5358b8a9153332644ee228b42454da687a4e21e9717b08f91332321e27d22116872666f0f29f69c5e7ab3))
(br 127
(k 7 11 0x2122c4c17d8559b50717ec139c9c48413e37c2536c15688ba7d6245d56d315a17e6d305322b42fe9a6d0bf27e52a6b0613031320839dc1e12304f97d84c9ccd34788340d7e30449df63046d8bb4c4cc0d3ebb)
(br 132
(k 7 9 0x398bb3a8699674b25d0f2f1ee4f87f43860ab443acce6182ad2cd2e1264fc1d773b0e647d2eab1075d9075996223c4b9bd822ec5d92f3b17625d5659d844ed274fb05222ecad0deb309dd6d2eab398b13e4b31ee939a6c10b3a5a66134ab69a5d0f17)
(k 7 9 0x1668727cab1f723097acd0e3dd562ac87588b31b448cc19accd3f1718241c9713ec140e4a304549829991923182990ab8191b7c881ac44baae461332d2a71b26f0385c945497624ab19187b2c43a932bb85cce629b))))
(br 96
(br 93
(br 127
(k 7 9 0x7f23c848fa7b11e5fa645f8fa2fc999f6528bac4978bfaa8572a6631ee962647b8987b0f75581933264637da9c4b4e624e737d893bec29c5da6266061453c99c5ea5231a2e91161298674d917839735f9ce669f)
(k 7 10 0xbf3ec4c5f97b0913b7c90312f7dbe4819f7311324454f3b4d8bd0e7330735ecbc8fcee129f12e2b8fb0f2994f86725e270b14e29c9baf4d34f86994e633e84b94e49d62630ee3987d95c9accc879a66d93a7d2317))
(br 89
(br 107
(k 7 9 0x4ce26f92369f0f64cda61f6372f0e6968ce19d2f46c93a06399ed4e18e7b0f618e7b20cf44b93b494333da6cfb23067999291ed1614f33cc5321bc3792e9b3ec2c859164ed4b69854ce73d13e2b8b645d2e3717)
(k 7 11 0x15d51e5f0310f1b0e222cca51c92b1cf654d3f23103a390333a0e266a5bec52cae996386f4bc2c538a74fa3648d253d85fa7df63e431c6c4953efb8b84ccfb7ca7c7d8fa4ccbc15cfa4cc8d372712e11ef731c97858a3a4e7bafca73d9250da1b45d4594e3ec4426d2e4cd1653be445c5d0f1317a4bc39ced3e4ed1346d0e03790e1cd3ed325cec698de8b0739ac6e2f09))
(br 105
(k 7 10 0x104539d83ec6d2f4d92727293ced4e871ae3ed3d8493629e41c24d70a793a6e769f07d4d8458fab14393e0e633a6c83907b18d744d2797a1d4f2311b3ec3eac446e126b85167ad77d9bc16e762c4f98d92f45a1d4e46cfb0419ce768dc247d844a0e36d74fc5c1163dab422e5222d0e8bac52e19c8b266849ec83a666f10e22c6f33897a1cfab14d93b1b5170b63d8674dccc8b92799bed3eff)
(br 107
(k 6 10 0x14e0e6bd4fbec1cd3e7f93346c808cf279184cc6c2b4e618d2f338590b0a78093b4e4fa7b27629c7d9187d85c6c14f98a767b919234844ee52b17f8948fab18599e069b)
(k 7 10 0x216212ad7fbec3d809981cc54e7b9188d14d4e6667b11a4cc4c2764ca9cf7037fa169b0b12870b7f87b42418e66ff7d84bc2c3392f132461bdfe19e17030e69987349e464cc8712e7b8983990e1e48798c8ca6837d565eff81a9d36bf)))))
(br 86
(br 107
(br 136
(k 6 8 0x40cab48c81a2c339523dd26fb22e40d4e7d9a44d89755893225f63ed0b1562ae7e4bc4d0345897a168b45d6745)
(k 7 11 0x24c8d8979187ca2c9789aac45a2e91b4c9192342d2e42df29b24646e2e40c85ccc22e1634e2f391ee69cbc9645e4eb307b425336981fda67b225f60de46eb2b385863a64fb14e7dc6e472116624c8b926ab26d3a1f681a4c91b4c8baccfe156a725f094bac492893ce5257d8fb34cacc6cb4c96462ac8dacc59b4e2ef1))
(br 102
(k 7 10 0x1170324651497cf491c96023e5e2fb1f61f6872524852546df67b9193f48c4c8fb3da6e16c708b91a163ec639f70b90846df6237594ee4b2328a19c979dc2cabc5e021f73b0fb22d0e4f84518e8b3dc8c459f70b1263786fabc5de2b3)
(br 132
(k 5 7 0x10343ac42434d81b1c4b8975891b404b18bacc83a024bc1ece280d344dc1dfed3)
(k 7 10 0xab07b4c8ab53c8c0f2fb7c91b26646b334c25c8b9fa46082b11f692bc5f227eab1f723638fb1f6a925c588b1444824bcb1236f938a2d6624a97c8cd3222446aa4469e10e8b266c222cc726692a5ce2b34dc4c2473345891a2e0626689a069b12191a06ab1274ce9a152839fa46fb6391722c9981a69a7b225f72125a99c044ba0e1ec559b49734ac5a6ff))))
(br 76
(br 89
(k 7 12 0x46c3992f15d53230aecbe064bc9f177538d87b22c4b47946cf697b1e4628e670bf5dc1ca59f651d4b88b1e173117e63881cbd1622297cf45d98ebf3e88599c45a1c91a5e19e16c74dc4c27c4f9cd770923646e5e46e161113d87b8dc8c4452191cbc80a4298a230b63888cbc80a6288c2d16d7)
(br 93
(k 6 9 0x931ed0908da07314f82fcc50785a6c20731368f64feaa4fd318888305584cce0eff10b9f89f039cdd3f0b9887b25a84a7d170734fc2e0ecd)
(k 7 11 0x9f0893fa6c7d87b4d83d83bb36169308dcc5078592340c4b53f98c2c85c6cf69b54b1c42c7f07b2366d50b3526142cd4583fa9c4c50785833a372344cf6a94dafc4bd0b42446e1625e554484c4f254c0c8d8731e663233da6d8e25e8d9cc1132f89a1624b2f46e46c725e45e368587b25e8989a2daeab)))
(br 71
(br 131
(k 6 9 0x3362e85acc9d87314248cec39c5e1227c9ea67176684899a2c4fa244730e2cd84ccdfebb099aedfed3)
(k 7 12 0x735e94efb31c2a5ee42c85c6c29e72789531345892c4d2eab06ba2725559fed322e142f984898c2c24a8baac7b89c4493a129ebe52211720c4dfe27d9abb1174961224b1766853a4a22cf78bc4c99b3492a2f0911b8b88bc6e1226678ced9a53b0839977092024d662cd0f78b8f745cfb119ea32b3))
(br 131
(br 93
(k 7 10 0x4244c43e94f3b4da129f1a6488e666c5c25cfa2cc6366c2c0c618e96a722e4c65a1f4ce84a7c31a5e6669bfc26725978598a5a7c63accfb0b668488e669cbc39cee120672632d3e8b0cb494d542ad36133334dfe7b)
(k 7 13 0x97a76a914e84a4c4dc2c2771b18e4ec2bcc52f334dafc539331255888753c8d3624ab145e12109589ec425629b7fb4c14f3b46d3e25e88c94f6123312224a47991a16712462167198ccc8884d0f26994e6208dc8d0b2166f0b8794a488a179107f91a176129cc4e3254d93918e37ccc0f36131e46a71592f5659891b31e172508710f2507f5e98e43a9e4646e2e25c6f859c59a1c48dc5e12b3))
(k 7 10 0x7fc2c459525589b53c4c2aca7789138d9eefb0fb2464ee06a74d8fb40dfec70fb8188dbed8e24a91938671f6f729c53d3d2fd0e8b89acc9285f8592c69e7d29e2644d032068b29dfebb14e2068da6c3f98efb5891b123539172d55834a9c7d2168d93b81a2d66d7)))))))
(br 102
(br 146
(br 89
(br 86
(k 7 11 0x1fc78a2c1e250c750e1a51d4993c22e2e5850113bb2c86175707d1c53642c891fd3e4ed29499ec4055942d1720658ca4fa09b24c8b3dc8c4bc2c3d87b4d92e2dc7f2bc9749cec4b91717389147896211d43a6c7890bb0a4ce22527f0f68b1173fa4c8d9167da1d4265)
(k 7 12 0x10315258858923313e91240d2d46caf50c8c1f536489122bd430b0878190f40cc71fcaf1362aa1e468b852d8e5792f31859c4448f10bb9da36b1328589962e8f0911544bc1c9b38885aca9120e19c8b4dac4fa10346d264dac487a069f9174750b459178da448d92945d16a932826eca8b88b46e3a8599446c80a9ce64baf512b7))
(br 93
(k 6 9 0x32cec32af4226a724c9f44c5c4b86545c4746598af512b72162fcf60fabf4b878c750b16e29c7b26b1716e638f70b98955129909917a4c5214cd329b1324be6641a861707)
(br 125
(k 4 7 0x42c4d83c5367b6391b4cd315f9015655b23)
(br 133
(k 6 9 0xaf2b41ec91ab499a46296bd98a6536c72662bc338af838891f58e9b05f98913034c95abf24644840d7f3117a94c8d264b5071629893181ca48385598a648089d23657912992527d98af536b7)
(k 7 11 0x18f231e24be623c50f91adc5698e1e2892b57e1ec8915a44a2c3c92244a0e98a6d6e0949ed36ad094aa41e5e280ab4f649b1c4588b56afc4fe768d8297314057e35458489128b09998a027909d43a524c8672757b534dade4703)))))
(br 58
(br 86
(k 7 11 0x1194a6173f48c91afc0973dcf6bf13346e460ce3ba2e7eb785a4c27f0b3e428b1b45c8d8e48cf91ee919f2935fbec919238d846cfb3dc8c4c8f941c9728a7b999f70b63899c1d235ba6c97a3646d2f7d89322cfb91889a2cfb859650fbb2cbc498af3ed367b1554586b98e8b308c77dc2e4225efb2667da2f45809170fb3f9169b10baba5d62b3)
(k 7 13 0x9163cce76b345c4bd0b4d97e45c6bc2d5e5da6415e99132c78584ca6d760feb10fa9123c18e5792f339189b25e168b9c5670717e0995fa2e065d82f6723b8379314a60e9cd4c839de661c5394585f225330b4d8a92c50b09b0fa9712f170ba388b19ca2e164b21e7ba3606f4bc2e668491b8bd4d66b7))
(br 154
(k 7 10 0x31d362163ee469b5793140d2f01b5272f2aa857e1364c54242d1713f2f44955769905da9d224e93227448d3613655d17031e298c2c8594ebb44a64aab704ca767b918fb1327b8589322c4d92e45acd620da931f67b31c49a2e1f64191757368af1b4f6b35088b1f29b24622d6e9312643acc48d8e0fb85a2f5759a84aaad)
(br 50
(br 91
(k 7 9 0x3dd1b0b1568bb0e69b37ccc7c93a2c2b35487ca46930a321216f156a2c122f98d8913dc5891d48c6d660e248c744e95a48c8e065da9c85a4648d0b8d90b48cf91524893a6f9993b1f26321681a747ca76a924642d66ad458bb17657d122375f59c742ee26123531675f8dbe499a0640d3d8dc8d4e2ec5495a7b93114bbaa44b18dace2f45)
(br 86
(k 7 11 0x48c48cf940d0e266ff42d2f18f2340cf68b216236634ee4625f2343814e878dc8dae9b25e25e8dc8cf95fa4c464f19988da6c8b1427d92f45a1c8da4e460fe9b0a137a2c3f9169385887126f12c62e0a28b13645c8c4d8389426f45c2c7d87f4d92350a1c3ecfe48c7dc2d5e1af3b1f297a1c3dd432945a4eaab3)
(k 6 7 0x3d97abb2764e66684acc17b55133a2ced66f9176244b159c5c5f8c78592f0a13dc8c0e3334dc2d6642c509ed7707)))
(k 0 0 0x0)))))
(br 86
(br 146
(br 137
(br 96
(k 5 8 0xaf25e16632462ae6babc97859ec4bd3622c5559a1ca2a12ab)
(br 89
(k 7 11 0x4242ae3a58d1516710d2890934590b24d2e88893789627d03ea12a1486ea485119682c50bb0c468a7509b23c876388f26c93548d7578ab16f031e288ac2d745843a6c8ea168f1113c47157a4c91a5e858f18ea2e8a651164d8f91ed0e4989b24c41b1c8b2bc12797be49e32a1d421aeaf13255b1e42089a28af9cc75e255)
(k 7 11 0xd326c52e22b745cab16e4984592ed7206b734cf62069d22c975589d2bc97272b1444499ae22d6e698b74d89c95556f18ecfc698ab136972bcc734e2234c1ed3655a84b18789b35caf156c70973db4de32318e4994b25cf108797b1d361ed113c41e2fb5792e936b849d3ac727278a2c84a5d56f9)))
(br 107
(k 7 12 0x3e43d93ec13c43ed1649e2212ecb11e47d2ed37888b25c93c44c11f6919a6f13ccbc818f97d8538fb231f6f9475e225eb320632b2d821f73f88a1c699f64ee061593cace172107d4d88f3c826e69ced66859592527d0eb4591a6c7da462ce0669a4cfe21655966699d52e48c918f7032463db2cab07d788fb93a064ba4c0fa7791b4d3ab1)
(br 87
(k 7 11 0x32cac8f1a29ecb70c1659662dcf645d2369a7c4456660a8b0b0a14063651454e2e7cc6e9622e4e52728493c06b2b37d86949d0907b88d143f92780d6596870fb9d8889d431c973c9833b85c8431d4b3d92345c938d8b32467b12345e8a937d887145919ed962f44c92e7b24e16bf)
(k 7 13 0x4ba1c4f9e4b125f0309f3c87d58b4c558524fa406b27959be42d303808d3788b70ab599fc59a461fd56d35893343c78cfca2a228b2ac1e2553f9571b04e91711526462fe0e3c511598ab22c3db1c80acc41cb33288b3c50153afcab03080c9c80c0cf12a92e3c50320711459071ec40e46839953acb43c7416665438655f90334c972ce02588a12c4c12ac4b96260b2c63863a1c3eafd4249d6260bedf309))))
(br 154
(br 132
(k 6 9 0xca8712f59bdc21e3689843cbe667bbe4559668b865196757cac42ce2f0117e8999644c8dacc1950ecb34e2ec1)
(br 107
(k 6 11 0x97237590935790b3e5164bc4c3ec9785bdc45cfb899032d29920669a9c46d3f126892a8da2268afb7bc4427ca77b865c5c8b29c8b94e5543b0446859c5cfe22e7f22e7da74ca1fc93a069d25ceab1)
(br 87
(k 7 11 0x50c88849c45171334c445170b29c14549d968712765afe4618212661a2afcf744e16465018eccc1264fa3b1b113296f72fcc30b599136989d25d270973cd145092780d651d65c5c9da169189f42d17a593b42d179c844cbf50a032345e4efb)
(br 77
(k 7 10 0x7d9fc9d1f6750fb6395425ea76083acbe023edf234c99889e4659a6b1103889032364060655438a758c7425d6e3e58e12eb709e3e4cac734d4225c8b2ccd358831e17330aaa76082acb763d3c59bee2313)
(k 7 10 0xf922cc10e681916b709ca3688be5f6c714545acc8b8b1445162cc91a22c77d9d45998e117232cc459f6f95083e51681adcc7888a76095491a3623711599276589d11145911539b523222b381865c0481c44ab1d)))))
(br 162
(br 58
(br 145
(k 6 9 0x4da1721136b104dabe231317e21c9b25d6226cf197ccc3c96234e271718e69842e5f21206b17f9132348dc2c599967b57a2c44d0e6597e0f29b6b9116382de7b9fc849fafc7944d5efb)
(br 89
(k 6 10 0x11312f89a2c43a5e57bec978f731df69988b4cdae1219ca3653ca795e228b4cc4e642fb57c2c439622c511899ae23c89a235314280c2d5f17)
(k 7 11 0x1f431d7eaf24ea18ab34e5eff1161a73b2acf118ea91366bcbdf7111167d841abe4ce970324297b4c978d393a66fb7fd342ac7fbed8e3fc3c65e34c9388b5d1645c24e2e7fbec418e649c2d5e8922623ed340d13459332b64263e2c667031164be124be66d37f858a5ed332e2e2228b45c9988b31dfe22d3357cfe1697)))
(br 50
(br 89
(k 7 10 0x4ee131d15f0b1ee398fe21d5f170b11fc879d96e9b10945c84cecfe48d0b45c889e221ce33b57a4c42dae2dc939d9562232f2671d4390b4762e8b127898459f6875788b2be1624e878b85bc4cb108da070945cfe9327655a2e8b15e45a1e3aa1)
(br 96
(k 6 10 0x1217f88d5f9ae57a2c7fa461e61648d0b6ba6c45845bfc9b63aac49d0e2129d212875595e4cd3618d1726691a1d16cb0a722e468b855a2c8f1f684a4e99a6dfed3)
(k 7 10 0x1f4af24e2ae5eff0d393921548b1406064ec8b78c7444d0353897cedf618cab2068745c44498514d92f32e6646ccb126d38b81fcc7222af3dcec57a85f610e13a57c451b3dcec27606b7538b731c50a42ff26c31a2eaf20618f1d289033da1d1723)))
(br 89
(k 6 12 0x11322c5fa5f33087579134bc874d98efb06f2dc9321cab4588b7888707b24c8745bc46990ea199890c0e131d0ab4588b0c79d9167b2f66631c5eabdf70b10e3188724c97a3a8b898c124f013c4f317)
(br 96
(k 6 9 0xf285889c8d2f2670b63a6c7b8731f72763aac4e91a4cd0e4cd3622eaf22f274fb2c5583cbfc39b5d3e23513222979e536d3)
(br 145
(k 6 9 0x126d318e3da6c2fd4278ccc659a71709f1ee763fd42fb12123b119d9035ba9c2067b43888863bee423ede27b5783da5e8725ea10ab5369e7dc85fe18f2118e69c4429d8e69bc6268b)
(k 7 11 0x10f0334cfb2669ddac9098c4ed334d9034ed33459e493a764edf7111274cdf6213218188fc844d93e459e5a6ff19669a0634e0229c659568b7891340469c85fe3fc9b1e2af8588b22681a9c42d169d86ba2e5efb88cfc45d5e090bfd6e2427ba7dae8b818d7227170ff8188b31e26a7558af3fc27cff45d0b4bd16d7216c77d897b5c97bec27cf257c5c25e794f91755bfda689))))))
(br 58
(br 170
(br 132
(k 4 6 0x25ca14390334e4232c83b4d62ff)
(br 127
(k 6 11 0xc734c44c47e472f42d5665a069922248d1334e421f6068b09724303226c7162d74d84d8f721136b169ccc2c64e17e5798e699ee42fb)
(k 7 12 0xf63ed0e34d632307b265333ee461ee34b2cd342c69929466174f0bf50ccc78bee76af0fa0f955a5e2cd233e4aa8b2467c88190b97a85667da780fb2134acc59be666444f948c97a421ee63c2e72b37dc4c29f212c56612f46d0ba7a667dc841fc99b4d364bac6464cd2d7c9031a424c9b2aaba969f622d7)))
(k 7 12 0x9dc85274bc8992740d0e7bca43fe4235cf744c45936659668794ccc4d9ae2bcd78592342c7ca46558f197c4cff2268db5d161fe6bcbc49e864fe5f297dd6442cff909217d9a412eb332d0e17e43c8c2ccfb94a3280885c6e433b5791b3ed0b13ab11f626cb3a7c45ae4a52125b118991149c2468b58a5333113699972d10769c85fe7d))
(br 132
(k 5 7 0x438d32cd633b2068daac156738ebe4608c1818b113707698791a6b12fc81a1d96ff)
(br 142
(k 7 10 0xa940c50d3b88c9cf11a621cab9188b10f030ab9192f18566c74cc849093f49cf7659213de164eda60f655936a727e9da8697a2e075d08d92f81da6221f29b10b4dacde242c819a70748c50accab90d3c8c9622dc32d0f2f788979ec97c8c4bd1650ace4333)
(br 127
(k 6 9 0x31c7315622d9723117130f64fd8e3052345bec7db4c34d2313647b05f7270c18989cb1df620e4e5292f5829b22da733232979274be224be462669b22c45a9d8303)
(k 7 12 0x14f3b1563c8a7588b313ac743c8c32cd33ee76183330bf3d8cb3ed0f2791899bdc94afe16af2469da1697a724e5f642e6613b8dbe43ecab93c8c47e3693cbeb229c9d348d32ccb726631e5ef908b5b95e6392f59c2c9f8c7a18fb93c8cfb13116a78979edf634c81a1d8229eae9f566266932649c94f90a228b8591f227337c897c9c43c6c3050f3308717cb7b2c8646d7))))))))
(br 94
(br 146
(br 95
(k 6 7 0x911314d95f0b21625e2693c442bd261949787d85cb5360fa85a5c1eabd669913626e1e246ab26280c6ce644c4d84ea6e670b4b83ea4513424515224c41bd13114ea6e06b7)
(br 137
(k 7 12 0xca3888948acd230bb2be8a23d52f904e952654794e598ab2dc9929cee0afd152d47885a5d6eb34494527487c750b2644b92d489031dd3ab74dcc44bd36558f61ecb78187b05babcbb132c74dc2e5b1115e2ac3eaed4e0af25e1688a256625a3ec441a6654e8faf918e5b888adc388fac796c2d36c1)
(k 7 10 0xf945d091171114c60f0b11183a7d66af0ee3298223c559667113265b0b5c6996e2ddae46cfb48cf9047abd134b59869ce52714e5993b031563054e3053618288932b357860aacd34ed2cca871f65597634c3050793a45095988393260c0d0904e99606305a6874d899c2cfb12eb311e60b4daf2f)))
(br 58
(k 7 10 0x598975f91357a6c5f9363dd5e6b8a92ccd72066998e9b246afa2bec21cbf4d90925c910bf99a129b59c1c42517222fb5785dbed5642c5792d89c5c8b8f788bec83c25668f16644c972ed362cc4390b89896a5d7e9b99891a3685aacbb12d222f74bace2e40c9b2ce12b7)
(br 50
(br 162
(k 7 10 0x136af09b2ce362be2635e06a714e4d9ae48d5efb07144881599179884d9c5f2167171ee4ed5efb88a3c4d97626c7d9987baacb32ee2e3dd03136bb53adc0e6ab07315f3b44acc3fd12bb539231772f23669a1c426de2ec85abcb73ec4d36c1)
(br 170
(k 6 8 0x579666ba4c5b98230666305f69b103468bb8396e60a9c7d8ff5d860c4d361ecc16b83db1caf5f8b09e2af30566991e288853c464683843bfc7fa269b35d829d)
(k 7 10 0x9d1033ecaa4ea9c0e3614489d9893115e8159859a9cfb88a3c1ed236390b22691a169b578af5d88b93185a22af59a6415eab2ecb38b888a6cbb5389b2ecb34cadc0d72be6284a656645c97c8c8ba12ab2ed4e12f9893189a6443a273342536c1)))
(k 7 10 0x26c5f8549c46995e7d4dbec3ecbb4ed1a388bb3ea9c538814d8b326ca7388bb2cc48a229b3eadc0fa915994e22697a047110b444f912f48ce6b7899f536c10914d8819768d538a70c7898c72ee5e9b2fc5fa5eb34c8a72fc424f6266469b1ee81acd6e29c89a6d8335))))
(br 101
(br 50
(br 96
(k 5 6 0x18d1e495094d92545d0943ac48b9177f839c5e12ab)
(k 7 12 0x938fb7fc4445a124cc744c9f684cd484881c94fa35c69a0687559031ae7fa2d6e49450dff091a6fb4cd5e7b11b34d0e939256b86bc953645c81bec99558a910f0310f273fd7e1256bc3c3e8874cc0c439fe8b5b82c68b17127558f61b50efb10e3da64594b11dc7ba587b5491d78c955f23093c963a84840d398ec95094d89b212930fe4750981a1d7e40cff5b89dccc7fc251716e2c4f643c955f07))
(br 146
(k 7 10 0x2bc2adae42d2357860a1c4b982d712eaf2c890abc918753d982b13e9dc4c6162ac918fab73c891c0c972ad0e1033e9ecc10ee444773ec8d629b03e9e51d4256e23a50a6c339a61d4fe7d5891d4ed17079a58a93c563232430b57c1c57a3a848811f6755086349c85abd0921e8da0640e4646d2740e0e444f14bc74fabf)
(k 7 11 0x42c5fc5c4397e8bc8c579ec3ec7bc5d56c116e1233ba655e48d7e2dcaf117a6a22bf3049192e2ad82452c860afc579364550cd444662579ae7f8aba4f3135d458b855b5ca28ab21cbf98a46af7d81dc9797aacb78490910e5785d5fbed423dc4450e7badc3d923445364e51183ac442d5e45e4e7fafcfa75)))
(br 91
(br 85
(br 129
(k 6 8 0x1133fd090ca4ca4a84afc1dd1143a122fc8911311899fea703ccc6164761223a88a24889118e9954e9b)
(k 7 12 0x35c9b2fcf714e4d88ea9c8484cb5d125f9094d9090ca495131d53d4ce62849b49c6c46cf98b8bf4c887a6c87afe4a02c912328659eb5ce71b1ae8ec3d4f2322e1cc1b488be4c1329128b5f936425422246b21c88a1e1944466a897b9cc44460a7288cd5122cb4b32a2d4e29689136c7065539128b1127ca968d923879cc42d11a5a5e4b13))
(br 77
(br 129
(k 7 10 0x971826511127288c766a48d1d444caa727241c83ce44a5397fb04ca42ca6a72ff3a9139accc2fc75a698309262859132c4bf21e3a25f072621963a3c8329f5632342cee42d5348c2c6de85d2c91a5e2fe7f1d44e2325)
(k 7 12 0x2467522c63a961d637250ca3066a9286523b25949230e70725ceb330c1998c14469623b339c84bd84c10a7a5a37110559990f53ce66a236a590f9c9e34f2c24c4f99c87360cccca2464bd844bce49192f113a8754a5355950b2bef915f1123a7cce487a227ca3af111f23b33afa521e31f42ea608a3a8fb4b88a5e4b13))
(k 6 10 0x444c132a1d0911221ccaff0c1329131306543a1230453c46261d491982657fafc4fcc13e912d70fa27e4b9ef135f9ae48c2648744cca425133eafc84a860693)))
(br 96
(br 85
(k 7 12 0x12f44c44df2871653e481cbd22a724629e061dc53cd6269b11345832a1c4d65e123357cc4d4e4d47ca5e6525e2c52f93a27254db4c89a72398a7081224e6fb93829e4681c9c8b85553c4c46d2f89a07099a86942481c9c9ac4e4a48c91a127f892b1cf722e274b0c73dc8b89ce48b913539ee7310648e8e39925425173ec7dc8cfe7bc9c9291349d099a927424ffb2c0ccabf)
(k 7 12 0x1033d90e9b10b40d360919ecca0f69b92bed4ed70849fe631ff034586514f030cb2324e24e949bc6399a2623606ff10337907494c70b4dafc3e8651fe48cff4452f5350e7d4d86b9bc6ba7c4d49b91a2e48c93cedf216c6b22c9b9793b24e9dd955327c2d911359372f2aa1d4ed3))
(k 7 11 0x9b092a6d62494ff57b4c929563ed5e1a681c9454bed8e2064daad4f1116215efb04bac6169b928fb03ec95270b63832cec1f7114950e3edfeaf69a3c2bc928216838dcc420e372332878c6c46e631344aadae24c46d131ff0398881a4ec79188957aad7e99))))))))))
(br 102
(br 89
(br 91
(br 128
(k 6 9 0x4b936458a92b61615b0ba29d47ba060c29b8d88485b1f6468bc6e7a22d3b22f1b1e263917506371d2768da2e486174556a1491a169084991f3b18e8da1d175489721e819cc0c29b42c6d7b25)
(k 7 10 0x11741d0324a8911643c24d17038e84ee3b552534585a2e2366bc3c27c45a4e470392ab424a715889aa4a21493aac6c8dc5c0e71b31e6a92c2d5b09089b1d0a18e7bc4d0b17e2f5371ba2885828d146f29e37531174288589cf5120b13c51b8ea1442d8e8dcd55af9))
(br 86
(br 124
(k 6 9 0x3ed0b21283a2e8e9948b9177da3c20e7b91955202a52773585b1c45e3a96bc478aaa4ec93d049d927a0ad6024ed535248b96b018e8c755cb5425413ee6b1b)
(br 120
(k 7 11 0xadc0513030c96770320626cfa5051d5a91d40d167d913116a0d0c87a072515f1b4992520210f018dd053e4b54921e83cf45292b0110f41eba0ff07a488b4ac94f72320215f3b22c49c6c0f295a0bee4b172529c89346c9b893a1c063a112a5097999168ba565b0b)
(k 7 11 0x4bc3991e63cec9dc6c22c909628f9e9418dc5c07b39d56521ed8e9788ccd6360de3db1c1947b4d54258ca64b0b10e638424b543cbc49cee36207411ee3ed252b89f15c24e5754a1e831b08b3ed1ba0852d651d2b3253db1e4608795f2547bec478de4f9254984389ea2cdf330e65728a92a4e831b8b8296ae3da8697d1426d3b3388bd04e625a9293745e8a6157c6c9287ba2945494c6243453ab1e1701)))
(br 131
(br 133
(k 5 8 0x37a949512e1bd2a7145cb511b4291b5ac744cd0245cbd12b3b8d98f25)
(k 7 10 0x710f642a8410a9f8dc043c53e899012549f8dbe45797612a29d374ee032512a80cf6371713714e7cc6c1ef3d4abc50e13d7c84ac95e24ce3612ab57ba1c3f873999e28d8f146dee9f4284054b3d09f2bcc780895789f42847898e895281ce031b0fe3c8799ebc478b1d2aa713d4cc4aa9e362558e112a5079538fe4a58e9578c94f723))
(br 141
(br 71
(k 6 12 0x5ecde5e9d89dcdd5f449534dc043ec1954e5a8de849f753988979459da244296a9b80be402bebf533ee8af9988893ee4a2954517b25808408e2951f62760e295294de3193b4f8d55321c067b17)
(k 7 12 0x5060292b1c2ee4e7b8496027bc8c4a9425152580c2dae1124a90b4dc058e7b05d91e2e7b88ea4693c058e9310b45d2a1af0b08980c5d4231d266f1174a82567b178493d0a59ec5c2d5371d80895405f2871254f52a23b0342d17449f24f4952a6a18490b45c2f53b339ae918bf8bc9449d360b2bd5fc741657a0bd5abde462ecad97a438bcf6029f))
(k 4 7 0x10144c282a9c6457a2414b4144bc5f717)))))
(br 93
(br 91
(k 7 11 0x1074649888192a06890891133b5a88506546d039291b5aa257b0110724abd8088ea6a92ced292644960278af6630b0de235535aa7a1948525e21636b580be41f56a0c681a2e2d5fe89789174747d046e3a8bad60e8d28a0c6b5236bd8e8b57fa260226654e3646ad4a091b44ebe0de46cc7315aa25f2a7)
(br 131
(k 7 10 0x81b1c2554ef923646e064ccf146df29f1e2496362029ec6e8623c859991b24af131c5c38a2e2ca954c96a8e91b4ce4b0b23216a528b514a46d5666a78082ab4d1c48f99c04848838d84049facc26660f65abc6273d4a88312b33159476569d9192550699c2542ff)
(k 7 12 0x9b1067fa842b717378f6bf142039cdd2750c74ff17e44c5e0222e957ca7c214b52f60206f9ec042d602898b90114e7b202897f91713b45d3e95029a7d2a2f5175ac05f20329ed430910212746d129327d7b010938092f1792a3c52a2e295429881c489a866b319783da849b98e3d863a854a1f43fa5ea14bc2e4a11b4abfc81a2e23a9aa2496a56173111218e8981853512fb8bc95e299)))
(br 125
(k 7 11 0x9922e91a4a8488b4d5f2ad0ad40636859f29b2462b62e2b616af1fe14b0b92901465354949b29a237010953d94b0945bfc9ea4a1ec46d2a52a1c438f72580c8c429215284dc2e6af956b1c439251ff094c880a322133344cf6ff27f0b23692c8c4a91b9abe478a1646e46237357ca4d5abf)
(br 129
(br 91
(k 7 10 0x9ac652507b9fa0ead26a5345aa663a29c264ae3da3a9b02ccc49ac7d3622c2ca6e3a89929492472111650cf71d08b47cd791c955af12623e9ae15a53d8d3b458d7114592045a8614293abd4d8932629b1133b0d7131aaa6d7b258581cd12a72b444b5c43a765683993b4d15b3b35d128b10a5a9252d66216a592f88524b3110a2764ad73d898c94d744a6e3b01)
(k 7 10 0x1f4a1224994f93b14b0b1252d603234dc6c3c53e038c963af14990b0671449f12a7b92c8d36ad1322128da4a99054c964707097a1c809ee46ad4db1c4493627c8710e9b509313c51d1e3254c842850a1c9f92c760e42cff48c448773de1691a4d5abf))
(br 133
(br 77
(k 7 11 0xf11331b13346e4b0704f9255ec0636d71015e9258390917a52c95324a4555e284945809d4992469ca0e9298c466724064a097aaa4a7d998a29f499496467b56b1c46e8a5aa12265e212d2cbc4f9569318c899d1483a36b516a3895a2631ba29d48d9552d65abd8089497b312668d90f4cd1b5ec064ab7)
(k 6 9 0x1ae236a112f255fa6446e7e8083ecfde24d5f23e5aead1323ea321171b8084ea5e4a0898092392abd0f6b9231553c501a18fb3f3e55ab7))
(k 5 8 0x41c7cb1c98965929258ea1225f3d5149e9453e9355698c039c6cfb4598af5f2b7))))))
(br 98
(br 136
(br 142
(br 85
(k 7 10 0x2d47ca2c970872fe4a5aaa41a67f2a51e45a945396a848a916ef934a741a638a5dae3dc655283de3ea522625deed754869a7eff12e59c2642991767b8f735c399af214c82eabc89b5d1640e4a16625e2681bdc7f8cb212267bbe56a891f22642fd6709398f70b37bc4c5f84de7b0959c6c3b83b9445e9f2711f2599eb4d0e43c399171b1f289884be67ad326222636506263e5a691bddae85)
(br 127
(k 6 10 0x8daa52740c4c8bf11a4293244c84c653441a06898835fa655246d2f12e4b54f135eaec2f65e25cbb8989f1044b90e5926642d3)
(br 141
(k 7 11 0x59bdc4cafc42cf74255e166995f8b309959cbd4e7b17659913578899953d34d4e1325729d7e9307ccec992f65e4dc5994aa735e4214e5a932b37b848acc84932bb5fa7c10345a247b122b39d844c84afc4c4e92244bdcc608b6ba242fd22b34c848acc89aed7ab7085a78bf8088b244992d448e7a2caa4a78ca56a15ee0592f50b3d848593e452a4f0965852cf5a687)
(br 78
(k 6 10 0x48457afc898f744d160faad2dc4993e319325ba2d7f031214993e4f46b22d0e27d253db4c42c872ddee213379092526552cb)
(k 7 11 0x34c4eeaa2fe4b03206495a72342c69a062cc8b16ea77bc4c22c7bc2d662bca9658af16a84a4da61ee10abd26616b31264592f9588704bab53ef79db4c5fa42bb13b908af1330b7bb2ce7370f72421cd3726ebd7bc2d664bc4ecfa4c88957c8483c4d762132f1099bc84548992a616f7658909ee9f13790a2615a9f7bcec20f37908877c8994ec875481acbba9a8b095ecbda68f)))))
(br 158
(br 105
(br 127
(k 7 11 0x16a8f1568b9323da5c8d847aec1f4f6af25caba5823daeab11e3dabc44a5e264f0fa45cd78d8bb84844932410974cc244b8a9479061fc3faed12a50a51ed5e265764b91723efb46c5495b5d8a53f92f3b4f9f6425d08baa52e295761f67b5787cc5c99559ac4b8a5cb52108f5ec243fab71b4f91b19717112b517b091f23dbed5e45cb54255687)
(br 107
(k 6 8 0xa915a971233dabc9d92624d5a1cc972a532a707d78a3625e123ec3fc6d0e48d3b3edee9f14a328ba0bb4145cb54493112e8ba9509369310519888f7cc250aab)
(br 132
(k 7 10 0xbb0735e87356a5c5392e488a725d4a2355f1728e29caf35a4c46c8f5293b0bb5ecbce614b3b25e9d9cdee9f2962ce3652c853291b51c328f9389073b17b2f3987cab73b17b2f47a1c1665e9f2874285d4c4b34c81851e4590e25ead4b9b54aab)
(k 7 11 0x22e6b21e8da1c97a468b956f72468b8a77da36878fb438539cc65a74b5a828f11e21d963daadef3b14e5aa2e0a53e62efba284487dbc4fa9f2ac7b0f17da1e76af129379070fa4a54a9720eaf3d8fb23c9c9f72911646a5e7c8f69d15e5994ef146d0e2823d898a15f28707b7ba955713))))
(br 93
(br 137
(k 7 11 0xf146c0cf093c68e4b85abc60e931225794a47c5c848f9a2a528d89178adc4281b54e8d06d539526f478a58df2d46d3225ca72656e53c4692aa7152993dbfc132a72dce60d22ea255e12e1746d539ed4aab)
(br 127
(k 7 9 0x244691f67e4fcf984cac5b8bf53c6c52855a24d625d2a14b2b7c92d424fb20e1f64241e5a41c42be6132b14e2dd131b39d8c97a5614af90d6bd27e5ea2e958493b9684c94a833ec3f9071714a4ecf6a72de3753)
(k 7 11 0x55a373b2568d8fba280faf11cd3e5b9566b0f6bf9dabc5393e599223ed4a2dd5e4bc9f0f6a70c6499062f567172de3646c5f1325ed8c5e89f24d2a59cecaf4783da95562dc29ccb1ed4a215f32b15697bec4bd4e5bc6c58e569dc1ce709)))
(br 101
(br 123
(k 6 10 0x2ac4b89755cec3ed5650d538b87322c55aa48b96a244c2399e2639dabc4b8e6978af2cc9d8b839a756e2cc979cd570925e0f9368e7631524b8fb424da39d4d56d7)
(br 87
(k 7 10 0x12309d3d93e12e47a948ba34c254878a7cff1f6ab449748d8f1276760d744bed562368906984a756e46c48c24fb7f822637532ce2e13ea90ae32956a5244488f69d919ac27cfa1fea5234c24ecff44838c266a3ec3ece6ff2362cca9cfe9709368294a74b14afb48df287)
(k 6 9 0x27621d6e55a2f09097848932dcab6b9ff3f15625e760fe2ad2f3b1565b9ce12152932dc4b8e6ab6bc3c0b34396f4b0a52cd0e2cd6e7384855a1c36addfe3fc3fa7c36adcab1564faa5af1b)))
(br 89
(br 137
(k 6 9 0xab3c451529212aba5a5c23ea654ca59ee523ec41cf93ea4c8f8a7a59ede2af0b71ee8a15a8b15e539ecb77895312e54a1ca555bdc06743bee5e116a73dd5622c5ea456f1b)
(k 7 10 0x677dc3cf729654c6c5155a3c4f622ef78d8a507baf68a9f1e2931ee91a767b7dabc43a5e948f755894d4c87ced2f3989f2ac1e8da872dc27cce27e2e1ad6e1943f89eab25ea99cc30af50e8513e54d0e5b8b50fe9f8bd2e3709))
(br 85
(k 7 11 0x11b25c45d3a2d47cc5d2ef722611713989f2164611c4569b52e036ade2731226f939c2406d2f56e738dbfca5098913349b47ca4a8496a9d5babc3da464bc7d9e20ba7baf8f197c4d1629489578458e621d0b4314b23878448699f94a1b662214ad7c8b5a765b1ccb5a7696a2cf71310a3d8a54cc8dee06d449cc0da8f1ed12af05d4494a1ec89294da8b2621ee121ee479b48ba54d2850d22666252aa636d7)
(k 6 9 0x22cf714a0da52a2d5a1e28b3da9c49878c8cf6af246848871ee4bd2946cf1539ee2646d091e23dabd26bf))))))
(br 150
(br 137
(br 93
(k 7 9 0x29cf67323c94adc1ed4aab044a3cab4b8a99e255a256f0b0f65ba2e8489317aa793b9294e7b2dde30716ea78912fc48d3d2e29c99528972dd6d4484689939a9c1f56e972aa4eeda5b6968f14e4c859a79ee0e2f45faa45a94b53a5662ff)
(k 7 11 0x12ebf0f12c9168496aaf13a2129756885abcb6a62f74483da5c8b12e4596a890a54fd16514a50f72c8e3094bab5ae1167b15e895faac3995656d5a2ad7e15e9dbc60e0994894b0de56913573ea5caba0eaf8583dbc51715a4b91b48adc2b51e78c2c4497e4255aab7bacc41c7b918ad2cca79789d09722d5af18b91725dfe0a54587bc252ead22556d3))
(br 105
(k 6 8 0x10922e9fa62ff22e1eccb7fc1c2f4ad848a5c245dbfe0f2f1fe52d2b1763fe970784c845994e8b93b20f4145d4a2ac4ed1e55d05ae052a7d5b3b07b97aa69da3c56aae12f7)
(br 101
(k 7 11 0x6ba0f3f46c7faec8d85293b0924e1fdfe849b535a5a1c4953b579ae20dfe20e10e594ba74990c22bc55a5cbb2ca9613210b33d93e13b39c1d4a2d44baadae2d4ab11e4faedfe16625e7355c9c42d6655a5c4790b399febb84a5485855b5d090ab4a9533122e55a945295e630a998a9e0974aaacad2961273a98294294e70956a1c4b90957c2c84ade86217311572742566f7)
(k 7 11 0x35c22d0957afc448f72fe6222d4a3fca52bc29489909317bb5e16112b71317bb5c0b27b4ba9646ab0f73d87f22c98bdd4a1e2ad093bdde27b5782b602224ad7ba945f9177babe361ccf71173b1317b97eaf1ee5787d2bc569cd2f0985acc2ad072770b2654a14aab42e122948914e7b2568f41dfe132a542483bfe5e0faaf1564ac5bd86170920e14b2b41bfe420e655c2442cab3dabc4b87ba9bfd7ebb))))
(br 146
(br 78
(k 7 9 0x484ab40c25caf5587b2247d81c4c1f49122e0608945c4caf7d8f944caf55afc9393f40d279792a20eaf09383a06a590b2c818879d907277215787b14b210a3d2d3b3d9968793855cbc0f6ab44be626d3)
(br 94
(k 7 11 0x59abc4fb4c9790789aec5d9a70f09f2dcbf848972de266bc0c9385f99cd38187b0f4858485dbec5dc2d272161ed0b599a65b97f03a29cc42d6625f0944d7644c5d8489ec6b2ee132f69a3c939ae295a62955e2541850e39a1612ab)
(br 86
(k 7 11 0xa51a6d70af424d77d8f149d968712f849ae9d9033ed0ba290b25e9db4d1e34c7d84f9f59669abc24d968187d295a6d77884593b69a94399164b9a6d755c842cce655845926fb42d5ebf048d534539852e4ea2accd347857a4c7c93f6ba068b28a81acc3db4de240c2ca5cd313f7ca2d5713)
(k 7 11 0x24e81a8a9527655c8434d522a57e0f6478d355a2642af20640cd31f6ab90b5c878a9818598b783c8441d7659a542fcd332cb7a2be4e60d393be4951f283c851e07b5facc3da9489a77070fb32d5e44da6f97886ba5454afc78c869a7d))))
(br 86
(br 82
(k 6 8 0x6b9171055e0daab4bc4c0dab38d8737d9270e71b65a1c819171f67f22d66216439cd960e69f45da625c2cd1330a2c1851634d134b9b556f7)
(k 7 12 0x2dc4592e7baac8d8ab7bacc1f2b7085a5c82b38991325e55b4c1c52ecb11e4f93255acdee2ac972cd7e50c22cf77c92f133ec399ee43c97bddf61ce36b323693839d0deecb43c248b9f649d1b16717658398c285d142ccd32cc26423ec42e8ab35f81ed3acb11b4f90b47acdee13a592248588724e9320d5626af10323687908870975a906261cd1340ccb0414fb4c89aadeed7))
(br 94
(k 7 10 0x3ec84b4c52a12295763edae9514a2065dd3c5992b69976738491b34daf2f02de1273958b714abb24e5babe9e3ed1313112215ae49c3ee26891f685d3d662cc3b9129f22e84aada6f710a12f134384ea4c2b8e6b348848bed5ebf)
(br 78
(k 6 11 0x732429384c2d0314f29c8ba2557130ab8987b112995295ed3087082ada6243aac9f8f721e62b7848f725c7da1d4a0b2b08fb44c841edf62256a8bbdd5ecb10308945c4d6ebf)
(k 7 9 0xd3439ee89254236ab4a8699f69f2a669aadeed713e45cab54c47a7d962074f1563c676fb3da942dca7488bb2065dadc5d8e6bf8489f25c89adc819a6a76b90334c39912bb0d6cb52885a2e24d6f130b745d96f70b545cfb659a6871f685afd5e8d))))))))
(br 124
(br 146
(br 132
(k 6 9 0x2367355ab49797e17efb11b43b2c4590aab56842aad3aa108db2cd38397e2ad3a34cbb0d38397e515ecc416f372768f46cfa1973746d5a4e8b70ea3cab55721)
(br 107
(k 5 8 0x4cc4e8578a745c4de2fb056c4d2e2748f57a4eab15e7890b99b2c0ab78cf626d3)
(br 87
(k 7 11 0x7dc9cb085349e023ed5a48ccb34e0f1b21618e2e5b95615b1b11e65c5c699970743d2c3c60f3d28e9da2e4ec7d9a7173f84f45d34d971716e4793b0ba2957211664991b3ed0b56afc13b3ebc49d3d90b24d1e3c55a1e25eaed6e17a112f14eadd5713)
(k 7 9 0x5997f1b32c80b4c5688b1e2a5a5d5625c3c55a8b15b1b598f123c53a749eaada61e2ad2dc4b91622de28dacc41d6623c6f53b4cfb1311e78a4e14b3fc1c1e6021fc7978ab6365d89eaac7892f47c1da610e7308ba2cd3479572146d96a5))))
(br 142
(br 101
(k 7 10 0x7f9c531202848b71a7178dcbc8b93b41c42c24a1a6669c5e6e425178d8bb1071b34d237fc841feb54267e175391423890b0969847c5e6616b3915640428c855a858da1c15a4bc044e55e56ced1b43880a36875b95310f1b8b88710b0916669c5d56f7)
(k 7 12 0x9d22cb51ef130a750e1e3dd3989adc16a892125aab4e622caf9c87315a874288b11649c53a12734eab57f1b0ab8096e8393943d451eeab898a91125a9534d10244ce444952711168496aad2121850e858dacc848af3fe66899138387b27c8ba4c3fd4e2be2e8496a8f055ad5093988d2255eb709f7fa1636bb12f9590945ca7a1d13428ff2127b14e24c8754853a1d42711fe43a160ed3))
(br 154
(k 7 13 0x53427d4e5fa745584eaac8da1e1211ba6aec44d09369094eaad5e15e44d3aab6badc5753d9d84f95643bec46ad55e42c5b9570f6b8485573d84b2c46e4e6590f42d1b578fb32d0b6b89d16f1b07d9165289d22daf4387a4e7b8fb29636ab8980e70b55c8444d572f0874ec3caae42cb039afccb50c6e12ad)
(br 132
(k 6 13 0x2ac97acc2ae2623576b715a4284f97b3b01ec73308e28d2548599bfd7623c2955eff69c1c5987155822c8f21ec26152847c5792f17b09c55acb)
(k 7 11 0x57aecd31665d9a70f1fe788ab9cc4c44de222eaf3fda63c429e66ff5dc1c2bcd715ef12ae1e584d72c2af2acff8bb2c45c936b8a555913598bb35cff17655c4d6e4ecab1375867655abc4996e55b5c23cab9d89da3cab0bb4557852a2c99abc55b4daf172965d8a5abca90954faeda6ff6583ec8d170cb91a2ea507d78c4c9983ec8d9611752aec8b87b32cfaaf69bfe0f21)))))
(br 132
(br 142
(br 131
(k 6 9 0x2361ce76bf04890abd48636b31fe9b9034dcff5f9015e86340c50a1439a3681a6642bb05da072f26ef7ae89310e49c6d0390b2c9e8bb15b299089eca443c6e2e2cd212f65e242af2edfed3)
(br 89
(k 6 11 0x27a5fc947b865242aba78cb13f1b9e84fc6d7e85282574b74bd1b9082ad1ba7a7a5fd44e280a643892f0e6bf3de022ac328e64c90b3c8c21a6819e46155d0d2f09930c6e42ad)
(k 7 10 0x858daad0317e97a425eaec2069d5b8912755e2429d3fd5a2bd0355b2c4f5768195640c2ae42d35693d039ade0627616bf9289311639adcab24248aec256a14c8a14855ad397856a6b2f0ad2ca1c1cd5a5b956f716e4990e5584c95a731264f90e9d13242aaeb72165a5c9789913d9082ecbcf750ab5a626b2f26a2ca1c40556f713240c30abc9756c8596a5)))
(br 127
(br 158
(k 7 10 0x529ce36ab0908a74a9ec2554ea58d86312b3b1594a8855ecce0ebb1562649f0dab707336aaca58d89d04f9c4da91061244da90a955e264a527c52a5576cb12a5e86d25f414855a17a2f50a9f2ac991223093256a96362bcab2644846d288c248a959607f52aec18d1a3d90e5eabe0ed3)
(k 6 11 0x25c023c9f2dce69990cce0ebb14a56835abc4787111e99a5aee0ed30988ad52a0f4b4855e295075d89515aa541da6cb))
(br 133
(br 146
(k 7 10 0x274ab2f4958bb2552165a941cc2dce64baf6c223680af57e12ebf56acc4a97a2bcb32dc6596e9d0bb2cd324bd6ebda78b74d42de065dcbc5da544e957210795daf4ee2527d1325ba744b9665793a55af57f31)
(br 150
(k 7 11 0xe721077399e4f72fc25d563dc23c973c9ee7359ab42fd2e1ae97558ad3dc9715a73599612c2995dcbc2ac8f7b86113a4887747bdd5e0a5a1c84af26259bdce609325e73559dc90895398254e6ab294a608a732bcef610e690839d85eead4b8908734ad8576cb)
(k 6 12 0x10f52e62599213ba562757e2ad3797adc2bd7f1b1179b8a51c4855590325c989cc854eb2c578734bd2e21eaac85ee1014bb2c50caf556421ce02b33c97ead)))
(br 131
(k 6 11 0x10a1fe971b13e4cd2e25d5ecb12644e5244d1e0bbad69f5987149cdc598c74b8daec4ae5224c878db4c2bd9609f99a268f5d9a72d)
(br 101
(k 7 11 0x2cd312629d16652ab40c36152848d85662823dea76198cb449835d32b72d4af0975b95e9d12ea18952648569aae6228248ddc30836986ef610da2eac225cbb4ccc54a12a909f44289138847a44a5b09b4b0a8290ab5673d)
(k 7 10 0x1a625255cf566ad099cf49127aa55d93d03ca5c30a7a7f55ab42ae7b31698bb0ab9e95ad359cbc598bf988d32ec5595a29d76a50a9a150e264a0ab45ea169e1419390a875a871264ad10e854face7b1b))))))
(br 120
(br 127
(k 7 13 0x10717669a9e1cc5baed4e1af231edf71b14d29ca085d9a69fa69f636226a69f491b2c2bcad3eb4e0f210975696e266899133d8a7045ec2954fccc53c4ce30714d41e2e2349153add7607b1c57707236558ab89ab5a62ec56d05972d)
(br 133
(k 5 7 0x13b213dd6e3dcb565abc5d8b30e2bb12e5fab4b78988997ead14556a2c24cb383c5d5f2d)
(br 139
(k 6 9 0x2cc852dc4ed1b0b71c626bb0ad89b4e0f2d14a35e465d966274ad35c56a96022461214fabd6629b2152ab5f62bd1b226bb08789b4e0f25)
(k 7 11 0x14d4f556d724a69892c3d5e25cd32bd2d1a72589857c4cd32adaead15e27c27cfaad15e2be767b9683e887a5abc1ed5f139285794e568b329eaf3dcb42bcf61ee272569c1c5a89d80892a7b0f40dae1eeab1ee8b0a77bcb52589adc59892a1d2124216e6b1e67b0f10e2d67a21c3ecf64b07579254b45bc0c928ab9ec3daecb))))
(br 142
(br 95
(k 4 5 0xbb1165588524eb38da1c5d9662cd5aaf)
(br 123
(k 6 9 0x246d729636ab156216360852de829bc6e0eb334c5689d2b4a5a69172dc5687397a0e87a9859a1cb78d92b2072f46d56cb)
(k 7 11 0xd3246cb09d20597330432cd0740856acd7b1b1271af1b40d56236ad59821d2f331564b84ba1cab39c9c3f8e654c6c4b9570365855a6425e66ff5dcbc266ff5d85597659a645d966858d857a36ab40c57aecb35b88bd34534b221d0b1b11b4ad06698b52648591bfd96236cb13745e36b30999baec438a92d4997fb4e0e40c4b94a8d9237fb2c1863646e6eb30f246c6f7fb4d5b21)))
(br 127
(k 6 9 0x15f0b41c5fc6c4856e14f4d2dc52a663625e85a6425e46d36433383aec264ad8d93115a7d0871ae96af2ee0ed315e558ad15b1b41d0e2ee5e5745d8bb69d3e42cb)
(br 107
(k 7 11 0x2bd96a507b69852cb55613a5ea5ad313a5ea5aab8d96e2ac9d1568d834cd63dd3c774ec94558878dcb597232665b83ec4c9dd3b216591b0eeb712e1327790b2e5a11e2a455a5c4ba7596a517b230a5236819ed3a5ed3e4b0b)
(k 7 9 0x42d331b41c9aab42b636264ad91a172510b4caec46d162ad2e2ec9724a4c8979dc861615a7baac93a7455a3649d3b258bb2c5b99632cab14193c6e5a2ac55a36872fe4a11a25d274e95acb11e658bd236ad2fe8215a874fc962e11ba2ab465ac28d8cb495564944b966ada2c8483afe16af))))))))
(br 94
(br 146
(br 132
(br 133
(br 95
(k 5 8 0x558af3284da5c6531cfb3116e56be45b891338fe2655e2052eb3)
(br 74
(k 7 10 0x479cc2b9fc8da06671018c95a0e6630ea57096816084d95b4b43e22970f90c61cd3ec14d8f9226975584bd824ca6c26ea59cd82ad59b5c608c10c1529ece64052655b1c638974285f294b331d321dc8996a97122f90ca8cacd1e1372b9fc9b99c2b9029713739a7d82bb)
(k 6 8 0x478cab3057c4566ad18e4cd0331d3631d5a0fa97111a7911569e5672f18235cb316625daeaf0b76089759aec304974db1cfa1cc61304889829731d5b13)))
(br 124
(k 7 10 0x7d92f69897a4566236b75f855b4cbb08f5988f6988da7d7655a452b31055aec5b8bb55d2e2631cbb7d84f8f67322651e5e8f69c445b84db4d0e2ac875688dacc4ed1b43851ce6594fb4c3982c9cd1b4faed2ac1)
(br 136
(br 74
(k 7 11 0x17659a4c23d2e59aac898bb9d8972eca99cc44d0320a45567b12e639f6598ab126c726e26c872ac571ce52b3818a541ca591e638e67b12e528f6ab5dcbc2cdf61835316660bed761772f12e59afe069f)
(k 7 11 0x34c9b8b341d13a991e2fcf69317e253035985aa6cb36987b5dcbc898304e7135d85f9ce06b704dcbcbf8193d1a65d9672f08581afce6166d32ed1e9f09731cb3898b317e6b9667331e062ccd740c5f966732bcc77d89f11e4d92e4f9272f69889a146113e5994a1a74b4bd134b9e556ad))
(k 5 7 0x2568d9ac871195da0669cbc59afc698b52157618e9baee5e2acd346d0e2cd7f01))))
(br 124
(br 141
(k 6 13 0x4495aaf1a6184304c36f0ad41cc1b7a3f272de8fd2d6634d271a60c2a559d2e0287041e9691529074064e20e9b49da626c60a9576952de2be1626caf80afc10b313046391e56d951f5586154d6f13)
(br 147
(k 6 10 0x294b33c88f2ad2abb12a23cc1182bb11eaf8bbec27cb32ecab8b832937474be2283b4c638bb26c7b0f2579f62c2fb97857accbb8ba3c8bb068a15e69a3cad3055713)
(k 7 9 0x1825babc29e22c72cc5591ebb1ae8b92383b4c5d85fa6d8e2cc3d95abf578ad2bc56b1daf0b1768e8255a65dcc60e2ecc72bc4a8c797b5e162bcd331c5495e5396f4513b15f0b478afd156f312b24e90b176b7a285b87d1850e9b63b062733)))
(br 128
(br 107
(k 7 10 0x4cc59a2e16e8591c6c31e162ce6693cbc31d0f559f64cd0f698a58c72754b4dc8e061667d1333110aa509b81d64529671710a529671d8da1c34c59c6e2e4cc55c3c3293631cf7032062ac9f42c6e46236ab2cc3d9321f4a560a6e1695)
(br 142
(k 6 9 0x12f09b63c0c4d82dd368559c6c49da626c4da74c715a14eb74e9a6ab81821b4c4291252aac5a8432ad0ab38da1c85842aae36099214d69b818af0e642c6d66bf)
(k 7 12 0x7d25e27da60ab9f93abf163558c72aed32f818ab2743db1c41d1b6987b63a552f1563ed8e4e89d19636bf918972ecc74bc2dd3a638998dafe17310fe428e610b1b9d88dc5e4e25f0325e4ac8c25d2b0b63896a4f2f2224c982955da9445e361a60d2b38dc5c46d6723439170ab98c8c1c49998c2d7eaf)))
(br 129
(br 107
(k 4 6 0xfb2469b2467b067305361ec5759c2c6396f13)
(k 7 13 0xf6ab42c262934d90b2ac9352b1c438276a755a16c752d2c156ad2ce3a18ebb176a72b455a52b35289d1ac5d8bb1ecab4b96e63cc44a87113a5598e6b8ed444f86399c9f9a6711f663294dcbc2cd0b2ae3a27ca7c2d1d2174507d2ce3b511573f16e9d4dafc1ed562947d52e5254c2fe5f291ecb7a2863a7e931665d94e7b07b378c153aac1cd663eadea313))
(k 7 12 0x15e63c4c31cab89aec4be26d316e5583ec4d662cc59c4cbf5784da552f055cfa9741d1e55c4d762bc4c6469b35c5d8734dc4c2554a256621129b8989b6ba658f0b49c698498399ed56d77d863852e46c74d94f6ba541f5314d93157afe170f)))))
(br 142
(br 86
(k 7 12 0x2aa9ec6cab1a655d04514fa44c5f9ee6bc0d4e15669a941671b0f2d384a147ba13459e8599a68d8ff31cab81cbc8d8599ce07130b38d91b236b32ae06bf23646d6614aab53bdeab1103de3689a66b334d0a2fc5fc2c25cc789a6c53aac898f7818bf266f785acc7f85292eff898a57bb4eaaf118e40d1b5591b5982150e52aacd3156266858dacdee2157f01)
(br 128
(br 95
(k 5 7 0x81a9c4d89b81a644c84cc0e233510e40d1b42536262aac6d561ccf12ac4dc6d6685)
(br 123
(k 5 8 0xd709d5b84ba144788942c6daeab34c4c96e3d8b75584cad4a4a0e08e872dcab9ea1636b3)
(k 7 10 0x4dc8c69c245dccc29d3a4c8ab132bb528b32acd7156b75a8d331cb716eb30d3558b72ad66d742c6c26c42b5e3626e06294559cc2de6681a6d760d7428d72dd371b59cbc4fc88933274cd660ca5a8ab10a157555aa6e5eb78182d53707698b735c52832add6a42aac059124f69b4287ca6d6ad313227a715a8308e234c472acb33d42ace3687)))
(br 140
(k 6 9 0x41c2dcbf818ab7b840d7e40e2634c85acdef453e82adef2304e94aab7bc4c274f65b97e1ecab7bc0d4e0ab7b90b44d1e40cf75ba2434e5e898ab7b9c56b11)
(k 7 11 0x11742accbb41c48c16eb591aadee0a55383dd0ad75aaac2947313ed742accbb8dc44599765b8b58d90311b40e6a136c72ccbb52a6424687c0d4aa72269ead6222ccd30e22cd0b1b26e40dfe10e5d8b55ba6c85acc16e9b2cd0abf8dc4426cbf8190f26c2950ed327ab308bacd0abf8dbc4fb31))))
(br 154
(br 128
(k 7 11 0x2bc34e2f090af35e4685adc69966558d30a57baacbb8b884aecc735e16c113648e069385997e5d98f0b84863c2daf2f17e97869c3c16e4cd8cabdd65f039887da1cbf3dd5e4c50b3ec879ee81a4eb30594aaed4a12afb34d0312f7dbddaf11)
(br 136
(br 86
(k 7 9 0x598c77d8599ccfb4dc4c8da1644c7bd15f6af0fb4a9033ee26156a70853dbedeed707b89a5e44e1635d130d79ec3c699ae63c0df63ec44daeab1322bdf6b309f7db4deea502c9e46569834cc73ca95f604792655bdda6a53687b9847d8fb35d5646d6613e49956f7699650b09)
(br 140
(k 7 10 0x11334c5f8b7899af0345c4d82be16891c56644d03156f76bad46b83992e5b9ee2616f130f6a50f65b9eed781a9c5982ad8e890ceb34d94a46cf76b92f514d725f130d7aea964ac3c5994b4fe261573f6bbdd1e2147312a2bd7f0f13f52e26215aef70a7898d77bc0cf6fb)
(br 74
(k 7 10 0x3dd1b0b37bc4c7da1e8db5c0738d9ed5618e7b7d88bd2c4bdeefb0e71b5983d936304e6595dc242267b5582153e56ce71b598ab2d4558f6732a68da7d760ea7317e27d670f0399ed56c715643d3ebb7d94b2d46ba6435d6b1b12e29f0f6b8975f98e53c9b5dc26161561ed271326e5586725e165d98f2f1f64cafe0731)
(k 6 9 0x1aeb543c2bcd72feb62ecea87bec0873a96e9b9785bd04fb898995fc0c52a626b8af44c0aeab27d0ad78d8d316615c7b55c4c2ada67d96344cb38db5def3d))))
(k 6 10 0x11710afb266631b2362148da6662164b32ec27da65d8478ca4dce6bb85cc582254b7059bde162ce5e2ecb31a65dc5d2ac18c91b1a634d560e6b385b055b09)))
(br 74
(br 93
(k 7 11 0x7fbe478829636ff80a641373144e1611f09226f18b9310d398be4539329ebc4999a7017fc1c5282c9cc338e61cd3e97c2e1245d097c9190fe236a739897a9cfb017fb0427c4cc2d3624e978c79da9c45ce6c125e8587363a654a42c479573d848c1183551556091f5311e837f88f2125ac2c4b91e1cd4eff2ac24eab849ee2711)
(br 105
(k 6 9 0x41c4f898a333b05952a6dfec108bab51b7f84dbfd1783bc441e621331b6b84db0448d370746dff0108f22ef13fe0e45d0940582f9)
(k 7 11 0x4cb1c63b5c44e0e4c923132265e2ff08892f44d827384c2d8e11b98c4460c05ae9b06382c882976ba9c25e270916a44d2e8f888899013c646a7080d0ce70911153a12226a76ba5d5aab20e609e225e47956973de221ee55c45010971367f83bc6461af0f3dc899ae0c62a6733a902c144612978588caab2722e7342c23e62f907398891a16736b891ad64f01262a7a2e42d1748bc636b3)))
(br 86
(k 7 11 0x216899a71121688c8cb3055536f189901a0831d363fda6f199859c462e2cc4b8f742d67111662269769b06127513644422697222895388990f4384b1d560f230c4484c047bbc43c64611339c4489bc676504f920278c8c889e3178d9113c484bdc78c4e16af59889b042c30945e26276849ecab7bc4407b97a5e267bbc5a6a5)
(br 128
(k 7 12 0x1091667d1365f897a6cfb55236579ae91849e36b30ff8389b35cf90faff8d826d1e7d88b4d0e212b335dee2acb3212bb97ad41329b6b8a723cc1558ff09b3e9132f5d849e8255c449da5e85a3c91a1697a6566a5)
(k 7 12 0x107216c13e426d4a10b4ca960ef12367f88f41cff898d316a871fe3fda613cbb25c735bc4d3610b89a3c85c6d6607389a6cb35fc442dc5ac1e6253d1710b89a943fc5dc2e26b515646d663fc2acc23dce74145da65d859abc9b11e7bc4cd71565d89b69bfd6b3d88a243fd0b4bd8205991b138bd142ed4e0fe39acc1ee26bb34cfaa50b334d822ccd344c36a3cb7448bb34c34e0e9b09b27cfab338ad62319)))))))
(br 90
(br 142
(br 86
(br 89
(k 7 11 0x10142c42cf29f27665a1c4987b932cb4392313343b2d0b39cdc4da263de168f0ae3e50142cde15ef749888a825253d9089b809e4f74f88540c524a980d050f1b13d909f212e9b35c24e0687226818ca6bbde220f29b1ee9185d81a368780aac2ae7a8086f22e932acd789857a4c9f2adee1968d9ae46d56819b42267a80c844f6464953640e7640636a910a44be50ef1)
(br 105
(k 4 6 0x2ac6b9ee287213de032304ca6dfe3dd2707)
(br 101
(k 7 11 0xab25c2be863e8976b8499f47fa4699a0755246d727c848f923246ff2021fdfef19f84fe0284d0c7fc8e4e27f013e6661263c6aa6d06d808f17c98e36293012032181a1c49841add5e3c4909038890378d54998f181c7d0e2adaef7)
(k 7 10 0x889e2f713b18cfa444f11e27fa5d0e44c4e91140636195e28749c0c2ab21818973c4889e2f989a6c10f2323f134b843c8c78c4e1e0da3c4b27310e8b8d90144d218188f2231f7baac3fe222dde248d3612f430f19f93f3dd2f1348d56d7))))
(br 128
(br 101
(br 67
(k 7 11 0x25c9b04eb4e367892334dfe511254e92e81085559322746ba3e9911f28a6e460d6992749b838f710a9b7c8929234cc9d0352994818657b832cbde27fa363dd1b40e2249c3e49f3313b031f31b92a244095f48c83b4cda46d0334d361a68f5585593d2e71)
(k 7 12 0x6bc8d3313b48d6e1aea934e2e35d571b15625c81aad4a46dae0bb4792e6f13a4c92eb70976b94aab2ecbc558f13fc81aac9e0d77893cff0d3479ae294d72bd3f48d0735995320eed729423d4a6511e23d4a4b9f4bb2114a5789728a8da95262bd6e1a68db5c44a56818858da9556f7))
(br 89
(k 6 10 0xab09f21cab9e8874dc6c21da685a22156f721c21e764de2e55cf443a6e368f10e4d9251572f0f7a0c6d129921642d534091e2768bcf4f71ee9e87fa9a1e3707)
(k 7 10 0x41e2e9d86f39a3c46d0e7ca0ed31031cd562247d5dadc27c6b4289f24c4fced1e1132f41d3224621c857cc6d076990b12f486764caec978ab266427cc6c2ac879795526643035ba6c5b89916f034d82dd5e4464e10b117bc8c538a9a3e7a2953649c851eea9328711ee991417ba15131b55811eab7bc449084c90a6d10b239ec6da6d7)))
(br 140
(k 7 10 0x2dd07126cb16e65a0e7120e65ac44d423cfa196932dccaa99d881c4cb108f6996685996f731822c9b5bc0c47acc26d1e3286d11ea938b4c81b2d0e0cb368f759a4c71085a46937b85bc0c2de2681bde6a890da40cf732aa55711)
(br 146
(k 6 9 0x2170f089a249d9a87154c0c59865c1cb32c503091138da220a98db2d62f909f9f5961671b32c8d95665c8cb1878438facb2c6062cc21cfaa911e5bbe626f1)
(br 68
(k 7 12 0x46c8da1447aec55adc2664f3de6e4ae36559fecb0f989847a36b332c48d03aeaadef1117613655b5c898997bace3621cd71fe85a0640e5e55cf989a6d6e12340d0b279ff2121cf765bc48d8cb1671b5582ce3689a46ab226ff908d7246b332c46d565bc4c46d665d823daf1b55849a8614f438989b13c49a9e46ab2ed6e286b724c49a86ab65c3c1af1b558ab264b75d857a368765bfde33d)
(k 6 8 0x44441d360a3071531147b4c9e89b7ca2246c8da228f83acc3e536b70ff5493720e958874dc6c9790e2471b34d62ff7c89309b81a1de2cb))))))
(br 146
(br 124
(br 86
(k 6 8 0x46c49d56788ab8d88d9e29b2ad6f13196599562cccb09734aae2227cab1568da1c43b2d830916e2164f926b390893c6cfb32d0e21c932de26af)
(br 62
(k 7 12 0x2be9d46e269b0e678a3609321d5e89a243c90e9b12144e37074794f11b43c1c46d0e9b60acc27c8da1d3610ea7093a269d46d0e9b6089792b3b15f4ee129f0c154e36445017d84ed5328d1499cbc9db05368747b4c99a3624c876989722ed346d4a136631212c68ab712e875784d9074996e730735bd2c4996e43a5e12cb)
(k 6 9 0x32c21cab1d53632d4a294b7097b4d0e8f1276996e34ca52bd96ab448d310ecb2ac9b4acb442c8896d78c4d3644443c044ab05a69d)))
(br 136
(br 74
(k 6 8 0x32cb30ab27597310ad348fa5dc4c0d2872ad2e41c49a3cab5d84fd34ab59c243053649d0310343a5d96196859ccf15992321eb3216988d22b52d84a5d56d7)
(k 7 12 0x10b4bd369d0d34e8ad6b95f4511e27596a521219425f0398897b2e4e40e26894e8b356cd425e4fa169b598fb42cbb20ed31a6c117620ea6a6cd781adc21c9342d2e4ed2f42d4acb208cb40d0b136659a655b0507069b0acd5a42c818bb2be174513b25b2f25aab42d662173b49d96a544c843e8b19885b9f459ab62609727cba43ab53112e21d667d6b8ab4f465085accd34786f659f54aa9))
(br 133
(k 7 12 0x8f46cbb32cb72ac4a96590cb41d481cd56e9d047cb56612f2165a94aea6a2ac8392ecb2ce42af1214d89792a90a6c4b94a4aaae5a206a5136c125d3ad70591dd962dc55b5c9092acb2b52e1f445936d70e68192ecb60823d372d2424aab56709)
(k 7 10 0x274af2943e95a1f4ad81b5d1313a969315655e4f4cb5289b136d3236b313a40b2c27596b7159294aeab26669a060fa52cf6369f6bc045d96644c52c6cbb83852b5c13eaf59ab5f62b428aad59a7c11b9da4f3d59893cbd96a524614aab14a60a7df6304a9a95236588dcf56613d59d0460a369f69b5e0317))))
(br 128
(br 127
(k 7 11 0x1332114b2a4958db5c91839b5e36ab2460feab22c8f2e84d95e61236730ab6b85757d2c4d95e55c9cf2246a1941234f9a5abc318e71b1032743b2c88899cbd072e907444994d88f11a9b29497a659611b98a644f8479cc834cc1d2abb13b48d968d84ca6e0e08fa5a362a60e9b09926cae469f2cb4381ce764ed36c1152938993e5771b1325dc1d2ad3)
(br 133
(k 6 9 0x41c8dc842656625d3b4bd96a51434bd2e25d6e25d9614a59cbd7709055b04a2ab642af0cb3051b9080971ccde9babb06960b3548e71b25e5ed7)
(k 7 11 0x294b30a56b8a55d92f27ca7176938872ad534159c6c06da0ced0e35cf75b87ba948da569395d560ab27a965ecb1ee51c46dae1f64f532623eced0ed327634e2254d3b8da5e174bb08f9d897276f755b2d4a32c32cc12b6771b57be4236d332e4e32c88aac5ba4ea58b72a44ac9d371b9884c9961528769c6c2a636ab6b84bdae60aac939ae25e4f4e94b49c9755b2d4b23)))
(br 124
(k 6 10 0x4d89b1131141d6626c44bfc4a8957fc1c44c45a608dd35114da256e156ff1a67fce47bc443de2214d3c91b43a6ca27d069aadfe4e54d445369565cc449d09599090af60bfd96ad)
(br 136
(br 86
(k 6 10 0x11b04a92ef76baac7ba16939ae42e2632cd37f9f42adae2cc57c66162ac6b982cb182d37fd14226ab598cb216b324289b4ce65864e02ccd3611c5571332c55a267bc2d2f09)
(br 140
(k 6 9 0x32c46a6c3692ed72cc698cb1fed34390b34dee4d626891135d9a62168f2171b5982dc8f89aec21d1ed3069a3d0e85acd527d11e11e55c4d663fd9695)
(k 7 9 0x1075dbfc4b87315697659072cd77090ff4259642556d71663dd9629545578ab23cb3898ab6b82bd4acb2ec3e84f52b4dfe8917669883a3d660fe6095d0b65843a6d520b3a59e4579aef70d37f88f2adef5d08f7b8ab89855bddae10ecb34c5dc4dfe6d4491b0e642d1347aac2ae268d89b85acc8590b4da2652c8f13255c4dfebb1568590b4d855bddae2ac4dd4cbb7fb2d2b31)))
(k 7 12 0xd320ebb0f7a9a5ecb20e60997190d32ee0e4ac20ea727695a7ce6d3608399773141c5d85739acc40a5c4bc5747b05969501cd96b3b087325e422cccb156d360ab424297c1cc199a3241cc14a95a286af2de7315a3052b2712abb65810e7d4db0421cfacb09b2ee0e1cccb26d82951364844da5582ad69bfc12a9712a97aed9610238b2c3992e97b063207fc6642973055b0b))))))
(br 86
(br 142
(br 82
(br 105
(k 7 12 0x65a4c94a767b2adeea112646dfe2568d98527558a1a367fd6d45286ab9ec8418d261431b4f98e285fe8bac431d627ba421628998c18e133d0f79b98e44dfe8b20725af87ba4c90a5e899557b9cc7ba3c424f73db1e7631d1b48c933fd32081d0cf32f040d164bd0cf29ec8429e071308f5393248c5e67a5763f3b44d16f755c442ae223dc459564ccbe06117132c44d95645c85fe4be4af1)
(br 101
(k 7 11 0x3e428c063681a1c3e6367fa06b107343956f71ee424f721e7b9ce6e18652202858d91b7f929162ff81a2c45cff278999cc84c9d0e20c439cdeeaf0c21014ca2ef70b2873988ba132121c3b8e681bdd5697)
(br 89
(br 120
(k 5 8 0xf755c4c45a7621cc73dd57030c78988b31d624a4ab7bc2c7b93345e430122725)
(br 129
(k 6 7 0x7f13e277452471b439cc7b88da132706545c450eab0f74c8de57d0f2232343925112990fe43c2556c7)
(k 7 11 0x41c99a8a7b9cc88a021331110e93933013db1c8790163839a65eeab055b1cf742c4c3985592363c04c2242af43c89962c71164c87f23d56f788c2c55a021e4873e4439ef110ba3c86d439ef0139858a266345c888f92851140541a9a1c6b98e3f9114050e7baad0a14258c24f90f90daab43a5f011328bbde4f1b)))
(k 7 11 0x1ee81a4c25d2181a6c23678d0c7b90a78c4d1621e7bc8c459ef134baac41d4940499933231fe46e460f723978406472f43c0c21d2e3c647134d8a0a1210e858dd0c809019e892c448da5b019793d4064226439a9def230a7a1878d0c8fc065e405ef030730c28b1ee8525d038886d3e52f29e39d0d2578c4d56c7))))
(br 146
(br 124
(k 6 8 0x3c4c7113788b145c428a13c4ca878dacc9990110ab18d8499f5e2cb0d74591363a4e44c9390ab1226f140636ab)
(k 7 13 0xab59cd424ecb40d0e40cab12e93b2c32acd7ea126ab105fc2e1e12ecb25ed342e1242c26e5e5462644da6658871f57e9d10e4db1c5981133f48d272f44cb2ab81c442a65e19681cd46390346d66a9439032ac39b2c8d8e646d5eb35fc041970f25e2dc8735e465988b03ae831e0687166bf12e9180e2872656f0359c4d52f1))
(br 66
(br 132
(k 7 13 0x934393e48507399ef0309781b5c10e9710e554e69381afc398a1c0d0e40dee2867b5f8a1c6daeab073948bf3de1627c404f25f9cc3883896250ced53aa87380a1e360bf3deab031625f8439c67a80c6d56b30970976baac2adae9f588972ccab7bb4c4b9263fcab50897808b70b390a4c509aeab7b871156a15f8f90e259c048392e2ac4d599f2a1438ab1567b41c1ee8755acc3fcabaabe562cb)
(br 139
(k 4 6 0x1aeab1018dacc7f843c6cf780b2cd3)
(br 69
(k 7 11 0x5f9ec3c488bdd7e932dc5884f944635f903658792c5a62fd56ff18e4f8b35ba6c7f8b79d9563c4f93c89f24c4f926511a689aadeed71f21e33d232aac44ff27f01918f92dca18f78885778942a0aae2613b6b9570f14f89be48dc047ba2624e37115991b1ee8dc059625cb31dc658a1bc5670104ba467bd54b225d7e24dae3c4328b2ab59c460687)
(br 153
(k 6 10 0x43cff12621c69a6cb73d88735c9b34c43a16cb4b821d6e9dc0d0b59d540f19ec4d6665be40b7658afc6d672118e658c759cbd3626c1be36b31e28db2d0f01)
(k 7 12 0x50aac25da65590b44d1b59b5c599561268090155ace3665a1c3c6422ccd33c626126f15f96246c89a6c3c6463c60640636b31018db2d0e25c89a6c9f24c3d93e498d31fd3426d6e226d342c69bdcf646cd34f9273b16729063c4d3631cf10aabc4f93f9271b5987cc6cf71ef0365a1e9e7d)))))
(br 154
(br 42
(k 6 9 0x618584e88755d54d781cfc8188dc9d032368c9cd67090734585f90f1b84be41f273659a617e32d0e9d31e0610f434bc4389b97b1d6701)
(k 7 11 0x6bcf501206274c714eab7cc4c34ccb2aeaa265660f6cb236b35793b26484aadaef71965596613acb57afc34e4e42cab34cc21e48b23280a760642c5b92655b5c425016588b32d1b116ab81a1cda31cab50e460939d95643a2caea6421c39aacda10e398871cd566d9ea330959845acc5751b45b2c3c9014e95d35d162367384aadf265))
(br 162
(k 7 11 0x10940469c9d031214594380bc443aa418f4317e43aa6034d0cba4a241ccf740c43aa51640d4e8c9e3230a981a1640e1215f34e2f212a602b315634e4e42ccb116d37887f202a4a746b90e8b819522422ca4c9b206a72062335d7ba2c7fbc6461362bd26549f440e765590e8b0938189326c9da868b85a7af107b8e70b466ba21d1981c256665)
(br 124
(k 6 9 0x10ec7089a2dee44e664cd3b21e36b308dcee124cd523c4ff1fe8d8f750d1b4cde28745b2c222f746c4ed378dc24e6ab)
(k 7 11 0x42469c9ca91ef030d37f8af1fe163dc8781bc41eeb710ebf818ff69903212d7558932ac42526d72bc12709939e22760687659b422d8e1cca98da4e2ac1af5d55a9dee31e072309b21ca1a4e061264cabc9b8587b95e9322c9920622def5d88840d0f3b1627b8bf818f739c2c24f4369873858878186d48636ab84acc5999626d8e6993b196877b93b9388726cc78187f07f21e76cb34c5f8b343c0e1307)))))))
(br 132
(br 124
(k 7 11 0x25dae24d5e1ed8f0b1268d84ea2c3aabdae07b4dc2d8efb0737d857a4f110ea43b044bac51e0fb43ced0b63893cee36b313b45933398a9a1cb716e3050e7313e5b8c143a1636cb2969388da1cd74592763835e970b44ccb4b91331d272567d93b57e263053b26e53d7e376f07963c2ce6ab)
(br 133
(k 7 12 0x2bc3991e55a5c28556c70ab81855932d74590363855d3ccb4b94b25c32afd5e484888e280a54e622280cd4565354c8b725cc79d93b55c843f9164b98eb115ebf1622b273808c7444e295c2acc6384d966d731d6215c948ea731363992ecb07539b1cac8b33a8751c652d74a8972bd7ec1)
(br 85
(k 6 9 0x32d1340c939f66994381d3444dae2c8d335d0a32d2a97069d7cb252d13a98c734e5ea524221d132cb041cd03348c2388b21c53234cfb44caeb3)
(k 7 11 0xc73dbec1ccc740cf658acc938af25c4ba763ecb0b37d9a63ec93b2cd315e818af47ace7693206658995995f41c996990314afb073819f6b31663992981b2d0e3ecd7206b332cd349cbc47d2e1ccc759883a747325e4bcea976590732cc7097277074994e7381adc1073064e2552e9d659f629d6f17e6b96673818b11474bcf27323da69f))))
(br 107
(br 124
(k 7 11 0x3ed2331c91cb43c5963c5f73f49c7d99693c5c5784b8e679638af0aba1966c7908a78b30fb318ea4ea2eb35f08b478b31626363cee670b13a29de263857bc52621c3d93352d16f15989fa5c39a7678b1c4b89d39c9d5713)
(br 120
(k 7 10 0x20721226819a640cd33ecfc81a5c4292a3eacc1574315e9325e90b4df68187b24cab89a9427d165589327da659c5c8984d94e49ac6061970f13e27c9358c0d133e92f2c434c9b889e45583d8ceb11e607492067d92e136558f6a73ca554b23)
(k 6 9 0x9195659b1c5991e55852acd8f211669195d5894390c3c9f8af14385b1cd3528af34c39b1d823044fd43ae90aa587bec305364991642c93af93248d2144ce609959c2d8f03)))
(br 137
(br 124
(k 6 9 0x15e25ef145bec3c51b4dadc998c1938af14a9578a36b313327226c8b43b0676c70b729e3646ca545893acd2e091a74a645c7cac94e9b21693a3678a958eab)
(k 7 11 0x18e9518ea90a9578b363c2c2ad2e10e8bbec5488f4ba0f0b579a62ac598994d8a555c2d8f2149c21c4eadcab5383eadc55acd270309dc0c958382bc7b7dcfc49a8eb3a289334c49accfa24d2f1a6ab18e9552824d5eb31a7078b8c734caf18e699f4699452ad6631cd34aa9646f1))
(br 87
(k 7 11 0x5142244facc90a944489327d664854b457dc5c46d96698a9a08cb236b334d3e46cf191c0478a8a3c44853f275159628a7b27d216984fd2c4fc84164a94397e2cc930e69f09327d671790d15f7112222ccc118218f1159d164224cb30c73d96649d157f0b0c74851b3c5663c59626e63c844f90e8bbc5f621d2123c52cf25f8b343c6c85b1d8207d43ced17047acc938bbee4ef9)
(k 7 12 0xfb25e41c979d8c112a9755b2c498c14f8c155b4c81acc1571b59be44cc88a2ef145839c04839f2f18d83fc1c78a2287819331f31b10b998594855697659212550307325e4229e064bcb1485e3116990742c2c47b12a47e42f17d87326cab2cc559672d8596f1670b81c44305f641cf10df2f59837c2d56f96392f2acb30e64bb2c9096297b4c7d901659a71703fc5c2967f9d956202589fe2f1b59be64ea5))))))
(br 101
(br 128
(k 6 8 0x22c459ee8f22e7b91b439cc7b9334ed0e21e36484877fabc8ba367faec21e4e4844ea1e061332121d5e247270854dc0d2e4f4652241cea72b2124cc0c3792b1134142c6deeab)
(k 7 11 0x244b10872ae0622def1112f3dc87a068dac62225e43c44a495246df2b1929f42ad0a9288b2ac2adeeaf2427faee22891fe8390735883abd0e7b94d215623dd5626b2f2c64a4bc5162e2bd56f78c92510a92cec92a1c5250a92c5c42aadf2a1))
(br 76
(k 7 11 0x495a65d967110bb97a4af107ba42c7559762baf74f52559859bdd211772f2272578a248391b4385d9661753569cbe4aa109b6392f49432c0d1b23e9b1031765e7ba8431c25e5f273de4610af71121e536c78db5d5641c63cbc4bd8e9b06d485fe979432072f0db1b55a9d7642c8f0449ccde48c734dc6c7b936f111b979078582a6373d1263dc1c2a65e90a6e46c72067b89b0e68963aad6701)
(br 71
(k 7 11 0x88c2c20e88a4a9385b1c465ee24a8b89845a243dd53018daac888f192822e7e87919639ef1149616444589e3252229e8f192a24af8a79d9074f4ba45dee20e6d282852250e26c45a2444bdd57018dacc3de2220e3c6364da1e4a25e899ef118c8ff2ad42d3)
(br 66
(k 7 12 0x21e0240556c70c744846e427d1ae02bb1a606b26e02c75589f31c2ad8e8926c92a1246e2f075da8424ca15889b116890c72028b449431b55b5c858793dd3e40d273de8a439e210b37916896389b08b439644590337a255610e8b98e31d5701063c8c9f21cab8090144c2acc32150a6c318f77893b2427bd7d8e3c62e10137b1c92a2e7f55a2636143213dc8d8f27ba7c50a1c24e4a24d0b37b1e0eb3)
(k 7 9 0x26c2bd42d31293fe12638ff31d4ebb109a685898c7caba54a1e4a9494d0b191a5e9dc958eb30a93e98e0c744aed4e18f0334c1f5a6af6b8634ec34e768726226e031b226f127621e0221c9eced12c7599032a431d3622d6649d1b40c5953c0431d6635d162ce4a31cbb1749d53a255711)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 119 (by decide) [100] [106, 121, 103] (by decide) OMA.W315FirstRed.r_bits119 OMA.W315FirstRed.b_bits119
      OMA.W315FirstRed.closed119 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
