import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1.H4.R1.H1`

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

def rootR115 : Nat := 0x881000000000000000000000000000
def rootB115 : Nat := 0x200000000000000000000000007e800820000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 108 ∨ x.val = 115 ∨ x.val ∈ ([119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 < x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([89, 107, 95] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 93
(br 102
(br 121
(br 132
(br 92
(k 5 9 0x1271d04bd54b58e85aa5c3a53e4db3e6a810aaa863a0a1a68ba42db47b9aa34206aab1)
(br 80
(k 7 11 0xc92428ea942c4a59288d8e9941ee4a8aa6a3252a4550739892ac41ed0733c9592b24cb291259088aa3a9915924e2ab10e6328b13ba969211a891de6a4ac6c8a874c95154c899a4f15588929dc126cf92995920ce3f88b1feb325474a4a6b1552b1c46e4a8ea529a93519e529d32513309b35a4a4b15a9833e5325454749361548510a6f3bcd6da81)
(k 7 11 0x5ec6c52a0427d321956246d7a22a5285b9cd7b1b44cc44853252832cc57a195620fb968ca891f503251255e94a0de40a6444af440a9636e90934c99218ea532463a644c99241908bd1269917a46a2507262f912532832c6cc798a94c22647ca4cc9388fb32442933210732d4aca7cd7610949aec325282137b89e4979aba50295135678555f31b31ce246c1dd264b9948a92e45b1d62ad)))
(br 124
(k 7 10 0x1151f71b24245e5209f8fa649095f173ed0214a64c5c87a2f291161c5458b9f64cc6e62951551171f093aabee365554324efb63ab44f93230844a7ca50898da66620fb8d95a9318e993882c3155aa640fb33c56c2a511bb18a0c5d292da7d02c5)
(br 126
(k 7 11 0x15b2906f26542c72e45c87d0fb3194c3ca08a5495424a55a2958a2048d2c573170af4a8b1a54c528502254ad1024cb14a19488b63c5464902325222949ac55422b4a147426e9b67c96a23265233c89254292cf224fa7dab44cb14a691d293638aa86822f4a51328d3143ed1ab90b129aa53ba842f4a24c8a492a992f6828914a2f4a57d899a09414f89917b4144a6e631b)
(br 138
(br 99
(k 5 8 0xfb0acc949998a941333152b14a087f22d62ad116494fbbb8e60fefb9393f22e9ea1)
(br 141
(k 6 8 0x13124a286825f27a988ad286836327a266625a85bcfe4a9b0a126d025052a2549ba284a94c2667e9b98c2c988a114256ac69a24462a045251a58502a10714d943319a889254c51624ca8458ab682fb)
(k 7 12 0x9516a2c2a126df7350a624a9aa2429535a4a4a7750885a7d8a25e96a65253ed375923e3ec7d92825d7b254a9255098b4108b4888d122a5628bd2952a141929d2951165794ac540d14928a7a65d223498a6474a052a11a161a7a35029f29e83a658a49422e664ca4b6113292a6c85d3c46890d1d3215b9cd6485d3d03075084ca44a11493e8f245ac55b29)))
(k 7 10 0x264bd2948d98e26d7a52a530f2528d93126d7a0ca9128450c6d4a29450b3d030b1720a167cd50226ccf4a53226ca152c849b8ad2865226d025ca4233d251124dcc63624c569426f143252944d9425693d8d8a163a661e25240a660f1d)))))
(br 129
(br 116
(br 82
(k 7 12 0x1211d441cecbd10b9284cd662a496124253b516428126290925485318585a9d4bd9a8770ee2fddc569123b93f271313bd8c22a4285a6e8226c4f492299369f09290a9e771b050c9e1224453a86324ac8c88b95a7b4d90bfc53453cd63223614517359083c9334d09b33cee4af1)
(k 7 10 0x2545bccc286369f89b2862a27e52811724d84dca294c554208ab1d36915b883a84ff12a50a0494ae53eed0ed8d91b84a1a1127898f4d9093f3b43c94278d364a3fd2724a86cfc4f58a4a937311369dc1e5209b4089b63bb44c537298aa641ed463c53e29e7b253072254e09f428c73c51b4ccc446e62949030712563820ca3351be3640a2536bd))
(br 126
(br 141
(k 7 11 0x9d8df494f44a98b3111908da68bd38cc676294c925e98a66f2a72b2948f12866a194f1132a18e819e770733d93250b92855108d44cc66afb09f4a9724952950836a84951425ca7e62ed11529cfa2f4c93ec7d1326497aa744852a249f4a844a943ec5411d26cf568c914a408ee959742166252a2a9f13252902324a59aa254341)
(br 69
(k 6 9 0x13b4a4284c5949fe0e33178c7427e522669dc744fca5e22848913b50a95ff190a116f414a4ca26e94a850203ed05299bab44a4999ba85ff1526a949930d)
(br 51
(k 7 10 0x78cec6494329064d76530d1299b8b1324a59dc6456972224b9988c91bced265431d25e11b37a7838942c743450ca5367fc54284c51e25ccc63a14a2f663418c8768992f6833713276a832f8ad8c4a61a253253ee321bc29542ed0a52154262a663b51)
(k 6 9 0x4d4a4942628f198c747da83191fe3b5419b8a0cdd2f3fc545090226c9f21a7fa9d1243450b1d260ff4994e4f489292e4ff4350a4343eca24a527190a74495a628a71469950c74ab51))))
(br 131
(br 157
(k 7 10 0x1025cc745a54e29c7f2526750c9492840943259489f155bba7ea719e363b573092321926792bc44a53e4a45d4c89b29d7a51d59588831424c9367f2529f4084cab44ca9c10abd9ea6d6e1093f906a109933a6c30a9d930d)
(k 7 11 0x13750a63150a126dda534c9788f1908ed1424da062a284aca6c538634daf45094e4db261b2f050bb50911250a629b8d85193e7533cbd29e2dcad19ea12fa644c57a24a634ca6e1a2629b0ba9f13ecf5cc74284b976a8e4266e284953b686132ad1026490933d32a11da3c5924098a324ed205425ca7cbe2dc92b245cbb4849da4b0f12e53e8698d3729))
(br 86
(k 7 11 0x869e27521286a2b290f126ceab7143498eacf236948b58e8c79291d16f25788495e2496a33f2a2cf19f29868a14752913d7f84dc6d8f418aa64545354a61a4d4419464cc359e06da0a526529ec726a94c344365eff8aac428692236fba0831df6b11fe63a86124743169a9dc95e2a5)
(br 91
(k 7 11 0x929128c8992261b3b09a94a591134d1f6324fe1aff0892964a1c44263617b096392512564d349978a26624851b24a890812c4992f64a4a492af48da6663153e9354753b212bd23a990e26485a9d4bd16a99988b14a4bd2662b2f115588894c89ba7e5f0ce895ec961a9b1025394a17c894c82f91299868a729a92a95e2c5)
(br 81
(k 7 10 0xed1491373150c744c4a133c548a84c9c67f0d1fe0cb314352a1328921b1533d425c90d22498a95370911214a20512990f653af4204ce3b4811bd42cfa790d4244c8ed67a864e0ce37a95372511220c99132448ed2326f67a8444ae64e224a68898acf444c65fe1330d22444a95371b)
(br 76
(br 146
(k 7 10 0x17c17d26cf1e22c2cf40a7c7898ea5236869e2a7129585da33c67c3449b1e9ea10f64a5598ab1450959425022858e16a50c74b0b261a2828e97c63cede2890da434c746c43553979578dd6463a36ed8a837903591311f5e2c94483cb1c813c4890de3c4c733a854a9b)
(k 7 10 0x13d48478931137555098b1d0c729c63a6e6226c26d8f315086f31d8b1522a6798a5080ee3a8aa851245489538b296b312521c521acc55370d07fa56124c4a4aaaa13163a05ad86629509baaa85da05f98a54a13147fa2425349508ed12a930e35327f0b98a6e2a4bd3b18b3d0f12d63a2d592892628aa6e1b1b))
(k 6 9 0x14e3249f509ec554a2a50a75ea2449542cf1362629f4a8a50774fb3c5a93f3150bb433e3a5889b29d7b0d))))))))
(br 153
(br 86
(br 124
(k 7 9 0x22ac7099aac6c4f62a2663eff18a2dc93aa98e26b1b0ff49c56c27126a47e2a22ac723aff0cf264e224c9919e6fb1c6eaa9111b9a83cd862a454ff9e9150758abfd292cb1baaac445d1694a7a47e5a099638998fd563af1)
(br 88
(k 5 7 0x1f60f2514a8399efd29233e6b0910922e5224c3688b2cd8e3620c8b6389320c4c8ea94a2dff15)
(k 7 12 0x3f50913b18d22b70e91b4de2e4ff9aa129319e2367f973410c32923a7fbc5267522a4a85b95e4592b090da6f8d84ac24ae8db1d2823692b157f81ed2b0924e22c837fc558e554b54949578a644263a22afd28709a091d45450a82fd426364258e1d31d28315143097f883cb5251423a4da8f90f3fca363c75e2a5)))
(br 92
(k 6 10 0x2d4212954f9eddb0707b25d2618d4e1da9ac6d094f88d1024d51a7b5789321562fd1310652163a94a5ccf49ba4378ee16b2d4252e3fc8c9130909598bf41f5db074f842c243bc1d62a3)
(br 98
(br 124
(k 7 10 0x3fc7fa7c1e2894f94afd0a29c55e0ba7f98d4e20489129409fe854f94b0714e2043fd3e893183c53e890738d98e485fe78a369a2be52b720e22b53409156389e9272f3f5077f87f8e6b711a9f31e3699)
(k 7 12 0xaf3da348ba942bd024685152883ac28d94adc4a5021bd1b2dcfb2b294c1ce63ed8e525214bc526c31b253077fa644f8a6cb5255290b43d0714d96a4aa55bbc4578a75b85bc2c94c1cff4c8b0a8298a430b081aca430723657a3aff24af152ba4224a18e82860e9f2bd0220eff20494a2c42c6d322626523aa12964551737d0492bc54afd))
(br 80
(br 81
(k 6 9 0x42d073fc7e9073fc3bd8e2a550ed98a2a8388941ccfb188941dff1b1293b92e1dc977684be2ac729d1a41c94a5d621ec4098e890ff4bc1d3219437906c72059f09)
(br 131
(k 7 9 0x99115acac494a047eb243b93b2bc9f949154a52540bb4908998abfc215da14d429dd4a2bd1a10b1910a4ac24ed6487f9da5f1da3b64a5862a4549584abc92a2aa74c9cc8a8f151676133157f94511aff32484a06522bc7733dda83)
(br 116
(k 6 9 0x424a246e531525297212cf1298a820e6b0b4259e81115979da19f2949442c7463c56564951544a64a691b289326791923a8aa641f8f74d3989933d26a5)
(k 7 10 0x1dcfb3fc27d121ccee67c2446dda0ffa4a252f8a84a92b76c2c1ed2a9792f44c264a9922e4c6c645d164be1227c89131464e6a58d8b10af289262bd631516249a5ce220440c54529298a915296372b1498a92f92a2532294991da23657c551a4c9c43b8954c83bc6d092bd1a23684d254b4d236a6b24f6fd))))
(br 74
(br 116
(k 6 9 0x2bccf083bfd4e1da733fc83a055e9907712d425029751887a0ef13fd4e225071c48157af43b493328cf488b08f33514384d0521408fd49485cd5e2a5)
(br 81
(k 7 10 0xff2162047c9da731024954af1839077fcb47ea5224a774090b639fe552aa3f4f9a28932943bbb6621f4a71354694e731dec617aa70d69f7fc6c5e89287e61529023fc9296a46a053e2344cbfd4e4952917aff4b820471468ca7b11aa525d8f09)
(br 76
(k 7 10 0x4860ef11fef93f41fb413e502505217fc543fe0e50c930f6c98dc248a8c924e12256ed7c92946cf17e85f2bd29057bb4c98da52730734f8b29cd4e52bc60f31242949fa242b090798a7caf31dda11283d1c3d94a83d544c4e64f98e5289f83b26124bd0f4a5e325)
(k 7 11 0x22612325f29f2123b87f9e34b07fcb5db610e67f92540c253e3247fc845ea4af15387f9093c5925ea9c9897aaf388a7048bb4c9399fe40a7d0b0712e1fe712529abc4a51121ece6bd538f1102854f898a6a8d13139af55efd))))
(k 7 14 0x4a62a9911b41e2a78af4242a5264bd848650531cd0b1d424fd14a4c97b159885352f529fa295f217a714862b1f13251bedfe11a64ad441cfd52cc5e289084c753b8da52324a507d83a65e3251354688d648712149aa257a2771b1faf152c647f8f111248cec83a3641de2475217f9454a20f2921e52bc4ff4c87fa14296367f9e2992257ae9))))))
(br 141
(br 81
(br 177
(br 51
(k 7 10 0x7d2328d07749ab4b913210d028399ea10a2a6b0d11a4ccc5f2184812654a2629ea347d21a9ea059e9509511a50cd4504c2a584846a551529486cd62e066a57d915255321f2932dc8d264a517233e7a86a056a89)
(k 7 13 0xfaa71729f20c8c84653146a553e264bd539cc5e96e4094a1725a94244c744abe47caf4a53998e47440843588955ec542c46184a944a8b156be64e771194353656881508832349120440a84860b2ad5285e9329b1264890d42ab5f21330d2847c98e2cab59e6f))
(br 77
(k 7 11 0x17a6714a4359e7c9bc469da408992348128884a1ab74499e1792d6b30d7c98c318839f281294ee234a53388920e449f423451398a5264f94485ec2cf95acc4979f30d5b8b52b30d102a521655ce686b3cdf831159284cc54f114aed988a094d5299e73132897e8535315299e7314ab514e264a533a26120ea67ac4990a267af61a0b5264ce5392b310518496a2dc6f4cc35f353)
(br 127
(k 6 10 0xa53e452932890a18a94a7c88d294994499cb71325a9729f0f92955a6f14d4a42333f5098c95468954c87c9c57aa7)
(br 147
(k 7 13 0x524ee284cf150b9a685092a6752e2a528474dead6793e5051d26512fd1424a895205122b56a16252ab4de474b12f4a53b8b915a6f29277a58a51bc9f33c2863a4314225481224a53b93e5514a6791d4d5122256a67a8c246797a2848920e6a2f499224cf8ec342661a294b10e25899c489bd5af9)
(k 6 11 0x2e4fa9f1ec225fa22612839ac2455a6f13d4c51a23438a157aa71124897a4c8ac94b50ddb0726a20eed24e62f914d3ba94299075a9575cc35d4c868ed83d0ccecf4a88941d723b48d2654273)))))
(br 73
(br 86
(k 7 11 0xa6a2b4142433e1a435e23a6822d45acd46d34c748e91d4250d9f8893c69a434a09b4869462a67a642ca509f66d22f0d8aac48487f9f715143a0bf496a4af1b289544a943c4715258a29a38d55f610ab11328b8ca9111d9fa6a45e7271869173ed092d686f9)
(br 77
(k 7 12 0x3e47511239d3476b3c2845292a44bee9a2547da24ea28652670ce1f48e9f30d4fa141c5da5a898bf5093ea1ab70a14a59e3ec5cd04b53a85a944509022d4a3150517ea12cf768510de39b3d4ae908abed123e91522b615091d16b3d2625299f41748b54a93f3e52f27ead9f248c761a99)
(k 7 11 0xa1a626719ee90ed324f9428472d5d29f112408f93892974abc2f98e1f30957a64849da216849d484b3dd21d47b2255e58ae4215123e91a3e56a234949f36111335578513a54a1ff3d31d32c52525cd531db638a86f20493ac677226b60da7714a62a6a89a68c90899a92a36d34f611976c548c8b13b4ef4d3882534576c54a51414d612cf7487fb1c17eb697a2532a1)))
(br 65
(br 76
(k 7 13 0x18a2b4c52862aff2628ab1c5098a811414c512295d2bd1318ec3454e1a434c75694162be45690d21a893a4a14289b2b4a120456942ff27a434ad26289a9ade2a1f73d0f144ba4ad2854b71053cc4fa29dd20bf252948150bb495)
(br 82
(k 7 12 0x74c24fd2827686784d8c539da25613430f16286d2547b1da85509210778ca84f144d34214fd988fd13544a16326295a54c9a881a0bec77748fd29c4f512509d30914226dd2ed9d86f16ea703bc643bbb50aa1314ada6944378e92b495849da2b5f675032662a7448205fa674a89b225d2bd)
(k 7 11 0x102204e95ea543c471468713a57a0c91f26f869c56217a4c6731920e122bd8a9f4929311861289109a9c356e9b1097c87c9bc86adc86a0e18d298a9f29158ab42561228b15095aaa8b07768a69413b4cf1524a495db0720e0da6f28a5d8aab42e85f9a9fe76a1562424fd41d92a10ed21af948842c648a8f63fd0aa11f2c546883a34436a646adc369427b6488d0e632828a334d1c54142a257aa7)))
(br 57
(br 177
(br 87
(k 6 10 0x3248b88d204a57d8b9254a17684d5f68d38bf429ced5297ae92dc283153b5363b5424352145531504f927a98bb52a99)
(br 83
(k 6 8 0x3e4c912a09671448f94c50abd10941ca25e8e923290a850aa50fa144bd42919315221a4c912128a947ea12bd44adca98a629442cc49f0ae95b7862be412aed9ec1c64c34a4a7aa0c56ae99)
(br 77
(k 7 13 0x768cf4097a52ba4294ee1f2b50cfb7c24748fa50bb53e85112748a112ac92163e9d250bb53e4344be2aa122a7d37a64454bd84941424848511b5da7d9887ea0eed059528895ec2632b716e1095ba266226212b31284e99dc245093b98bf498c2d4a1125116e71284a090d50a662a4ecc93b60e425413ec95435f267)
(k 6 9 0xbe3c4e92654a950a5429324d47490aa53ba84234811f56a234409dae95c85aba41f2815a99285131469924b5315053d2fa652a41ce91191dd4a474c93b60e85265429f))))
(br 161
(k 7 11 0x46840be56a2053516a46bb5720ed839f2b51328d0f94c8ed27b09839e52a0fd76cc4535fa74a56a516a8484acc52976c1d429f091285da20e7ca456e1f29516e2de9a895e883adc3da541a56e254f689648509ec9116e2f4f68914285528b712aa5095388a250bb44252ac94ca9c508954488d2644693295988a11d24ca543a54d849fa895285292b1714a4ac24508994abb60eaf)
(br 77
(k 7 11 0xde2f56f0911a5e86d4c8fd4250b5b8b7bf5da24a4cc3593311da7488920491098ad57a715b898d04b72175905198bb53315119496162144aa661212a50d3450b25fa2630b74a94294717490d4250a2543f5094359276a7d32cf0235fa3b532959885eadc4aa661af9)
(k 7 9 0x74b3c2d4998ab143a54a1d2868f17e94d9e950998a87752a845084c532f913229a952a11a951d2a526512af0a5454f917a43592895b8bd14d8ca12a514a5ebe50a24a84a951512af90a2534de64a2532a7))))
(br 161
(k 7 10 0x99254529321733b468a5234ee2f495234468654acec3151aaf3da9c4493b74931234c916a46a052a1f341234205f2b5628b51fb594d4ed5ca7c578912643b60e4ca34891324697221276a355e7b5388522420e76a15421433510750bb442b252a0a250cd4b7449249a8fd1314b52b0776ae53e63)
(k 7 13 0x14dfa2862a49d9e2f4a09e27fa648692a92b25129f1fe132c98688d1fe998a8997c8f9325634ec9aa2aff44a9c92a32868929db0b1dafd436622c5353b4812dc2651a3c886a652243502511f676959588bd2c4234e2ed2dc3ed0b76a66623ecfda09b62a1dae910d4d562ad21a856783790d0a3095baf478959249024250d5ba644949986892d05fac94483f5133123e7dab45e9092d56e4c8b764c35f29b))))))
(br 125
(br 81
(k 7 11 0xcea524a2e62eed26e5cbf42e4ff5897a31d4b1916226c9798d0b5ec3415b2786be49b937ab885d5d2717a434ff31c74a05334b9690b26e85a6c74c9cff9f86321a7fac4991428110d9390d1428133bf4e9b1c541bd4a17b35031a6d624c97b2f868b15c9154d4b18c71f099296821d3639ac9d0b6382667e52e9a9729456be44c97a52ba5ff09)
(br 116
(k 7 12 0x50c548ca2aed1431634192633c55095084de2aa176b3c3a90967850a434d33ce6039d4ccf15125a9c250214240c241d4144cf4d4194d49c85fea50a0a04c709596bfe121da8131e2a9908929c9b13681848511c632bd)
(br 126
(k 7 11 0x12f47ca1943639355cc9c33927a08ed97c6449d5e1272bd0629a04264a673b189ba4d530e6285036333c5424e4e24f5b1325ecc4cf97c34938a094d5e0e6afa98a7d444b8e62e526afa184499e6314a5ca1a8c9cec717)
(k 6 10 0x295370b0a0a6273a998f150bd44833cdd3709192acc340e7258484da866319e7c9cc485424da4e1b2f13f5887fd04a507fd8e72b18a90d142a509397a86b1848127439389924cb197c35f2ad))))
(br 133
(br 116
(br 161
(k 5 7 0x11d23af1132768993b6a20be993b67e3b41cd2a9957c8432925285024757309)
(br 81
(k 6 8 0x11525290d444d62a908b93c6628fd8c3b4ca2534f3b502294ed15540a66433f09abfcb99f91552e6f09)
(k 7 13 0x76264a69707629a7c408814c878cd4815e9da9b19e8aa125786755d0f424409da52933154d84cc7498c245b99e41d3133d3226444936512762269a671dccf52c844c85092aed2665715b19cc5697a4849bc25154c8f11dd4a67876c5440c26a60cf78a94988cf90d045e94a40c244552152bb484a2a434f190a66c6831314954a4c90915f159b857c84a9c550f11d3b6421db458ad8e5693)))
(br 131
(k 7 11 0x1464daf450d2ac904d9d56a589929488328c51cfc5a98a3252b434cc844a8a35cbb4589311f4993b47693273b184da972d2524c96a76cfc5a932436729690d98d8d47150b19088b45e5226451c5e5a2f44ab261af1)
(br 146
(k 7 11 0x4248aa567f242ed24231dda5854b31e2a14c8984a54969538ab1449867c244c4a633c56a69b212869264c50d4243ea1b15a9898a6454d331562adc4a4c7848a521ab18aab48698e8a8bd294ed2b65a31e1210294c245e94a31d322f4ed40cb536a3)
(k 7 10 0x1314550d4648e8b1789dab921a1325ecc44cc362a17b3176a6c6791522a67c3532232aa94f45e1b155885885d24d324754af1162474c752c2686ad03eaf62a455da3c47da688b3b48a9f42f5123ed3632132a30998ad4e1a4548fbc50d22a464f1a6a1a931e22661b43568a6933150899a94a4869a94bc58ab7))))
(br 126
(br 73
(k 7 10 0xc528422e3a58d31a08af22e9a55e5212b4d294529425c92b3176c64928c713528d8d162a663d544758e94a85323a4950399036333a85db150fa4cc3ca895e7895a5c8b12bcfa1cc14b3533d8d27508812845cbc58b17)
(k 7 11 0x3b4768ed8a99c44a2a7d13e5799317115aba1ea891545c3ec3d5e2ae768ed33c74768ed52c641f4a176c5441ca514b195097317b19ccc1aa6318a75e93215a50d8c8aa6450bb4a224e9954c5891d4654a285da475154cd8cce2334d1295b9db3141c3b653153ea0c58caa163318e71733829e6b0f1721ede24d450a94e6142c931c5d5f43))
(k 7 9 0xe902650287b156e455173c55af912624e5e8c8a5142ed1422d63da65064b52149d271d74bfc314e98e8a6ad47f9e2990f14c98e423b62a1e27d1024a5e276a844c9dae90e98e9458ad8d062e52924294bc68707))))))))
(br 92
(br 118
(br 81
(k 7 13 0x652b43b9d48192d8589f99a5440cfb42cca233332ad2a24cab27288a056a970b5255094fe365dc38ac709a192e1ccee1d440d1b989199990b96a544c62eb54f963070ea20e814fb042ac93a6717228549025053d4b5314ac6c8b86f3accec624f194cc5492b1ba69194744acc4329194452a3b84ad35114dcb616a5)
(br 116
(br 73
(k 7 11 0x10f42c88cac3a96a4450b1565ac6c7b4acc45aa5c2bcc69485123a949955a4b43c943294a96a5d52d0a21dd425490346d3e0cf1b4dd148690d88ad4eb0707526216495a0c6e121e47d2aca2a9a75888549d4ab8ea9449e12959f60a22e25f26b5132bf49e856d554515b359bc24948a98ec1c1f475289513c93550c3636cf)
(k 7 12 0x14d18223b1b42e0e75182ab09f26c958db3c42e3a49e2212b1b84a948583aa7cc113e43536cf8d91b3048db3c88a94e7530c141cea1e54a07b559545599418ccf5590d41c98c2d55217354f9d522217312aca533c3aa525299f070da3d90d6789f2c60e6314a4f95e15caf5594d2b43084a3aa54bccc41d2a4d92e1074aca48383ccd582754f931304975584a93e1d64f090ea55c454b03))
(br 96
(k 5 7 0x4c68b1113521e6b46888a12819ad4b3d12e2851a1cd4b2f)
(br 86
(k 7 10 0x2344450d0b286c268a5066a5aa4c4b89726d9e4d4a2c451a50481c454a79156678cf498cf948fb8c850cf6ab48833cc74327b03232468cf5aa4e229513622259435264a8819fc9352849d338cbec4ac352eb1)
(k 7 11 0x1d4a52552b42c3a94a25b0b4ad0c3a94a0db2707967d3d2b0308d222a6a94f2424267294f96c8893398a5b0b22246d0950d352a23446ad44688d5a9e4b138c1c2633b46850a365e4cd030e6234819e99d4a4d498a32a5588a127cb11265897c98942465630720697073142938ba94468cacf1514b42869b1ba18a118ccf99911262948a19aa771b819ed2afd)))))
(br 126
(br 82
(br 166
(k 7 12 0xf3464213110dac187a3479a666988539912112512028d3c446d1795a0e3cc3ea4ceea12ecbc468fe3e8fb14f699b47742ac436893c2469c74fae92663cc50c6d111e7197d8309ccd32ac19d1a508618cbce1211b331827324c50a32f312e464fed322296a32509ee2e950fb8c90945c4be32fb0513f89b37c6ece1074f5438dc5c28ccea2a3)
(br 155
(k 6 9 0x1e71d4441e6a38eccc0a1a4a63358da22fb046d263626b018ea23090fe285261e69e87f69a14d60d39dcb5114d52a1a67f24d621bc730f188ab29ad454717)
(k 7 12 0x9ac7c96c442132f79a5633e671d127998a8c75354f5e6135a5a574f69c5c1f632ac9454f6223cca319ee98e91729e254a3398bf4304a9ec7328e671f3ec5591b67ba66a11b35444469e2519d31dbc9141cd4e234fe4053d4c52645d1111b8487314e2f354a8a2c6488a333d4c49d99e8bcd5622768f8fb1b4f1286373514e84a671d7486f1173f8df671e61be6647d43286658bd454763)))
(br 88
(k 7 11 0xcf046eaa9167cd4408fe3b99e1175791769a12971564d85326e76cf9aa344ccee174fa36834e1299d3434e1299ca449c5e0e22ed31023ccbb0922e4099d2e46c9999c1e3358bb4d9e950da5353b4a5171de0e2ad9e45c8bb4c20477254ba4bc8ba764bd1741e96d386c252e85)
(br 70
(k 7 11 0x849f6ab276a703bd34f6608a783a844d94e29a7b30542444849833510929e6b3b9e9ac19c44abc2bca667b4c29b04f18b8810771c902c18486714d0733c1f4f6a11f65787d0c73750b065222479a5c7b15ec10f38b84b8f6f384c3e2295)
(k 7 9 0xe931446d4674a141758a0de4b956a34284bc5c55bec24cab7d9e25d4ac446985d84a0e678972846b182839078eba58a17429a7c8ba13070b6c1117a2a6ecf12e3cd176099f110ca4b9824cc6567cd52a81))))
(br 134
(br 88
(k 6 8 0x19e559271b12e49c1c9490784ba44d94329b2f24efb09569c5d2e4244b94649c5e0e254819a69726d9ead)
(k 7 10 0xab1f69aa4cc522e126ad7da5456849cbca35a8e92b44252707948950cf569a71714624d5a2b59efb0e94f8a33a526b5889d425d464260e425d23ee22445076288b91225e3aa341c12a69b3d0a25d0751c456a8118a15653cf49b8e94d45c75888b51742533b53931485115a9e484a560e2233512f25f35809e2889e4788fb88a555a8d))
(br 98
(br 136
(k 7 10 0x112f12d45a8a7254759791753cfb90a342867b14fa19a6c19091722e053a5a7df6c14a83acacfb07b4a92eab097298f69374cb425d6a538970a7959eca094e5ac1e423cc12e81a09f4a774c74878ff8d88b96a9322ea521e8d69846a9c2ad0ab581844a7c3e96a9329e8d22e5aa55e73d)
(k 6 10 0x8ba9408190a163a294a591f97a342050b1d7984cca5b4cf33b89529c5c368999e717468fb4ce5aa560c0425a81948a6c854a0f33ea4c9892e29cf383a7c34d2e15d289e67d49a963ae9))
(br 142
(br 90
(k 7 11 0xa1c853d1319786310350cd6ab126cf9ec444d93e4983c8e3039789f073a1a0633d268590c1c46880a349397ab4408852b425d025d8083ea3e7920246ca1ab70f889ae7a25ca4a868911a52a6ca689f6789726e7f3d13e4dd4214a970ba930be9fa1c1e42f30509dc45e86814b877838810ea7714340a5d561e67d08da87093ccfb074f9010ef0341c409e31b1020d65d80bcc4d91b9e8753ec454aa3)
(br 82
(br 116
(k 6 10 0x11b34c399261473f85867a4e366990f799f428b0143de621e970d354a4cdf330e699907699331a70f46de6a703ea4ca242d330a2f3508511d4794f84ed331ed950309)
(k 7 11 0x5d0ea29d57110798388da12cf2ac818a7a1c8484cbe22852228fa86445013c65ead1311f60229d0988842c0453a1311359170ad534f22a4bb331358094240c265e2661e54e5d22e53a145569a42c24a1aab1190bcc49de607588a870b46e82534751453e8c2f3999430ad216a3018b830d04a1c048da86839415569a42c851120612a3))
(k 5 8 0x3a91a40475203352ecbc3e935216861dcea1dd56a30975588510720e84b3e82789d526e9)))
(k 6 8 0xad14b0714a4bd0756c04e91a64f84aaac8d1f64aa4d5a12f5312eab0959d60e937489710b3eceaa541d4711))))))
(br 77
(br 116
(br 82
(br 120
(k 6 8 0x9a84c9f6171527640e9b252568d887d36624648cd3676fd067c04fd95a365941f499b19cc9328e171d)
(br 127
(k 6 9 0x103094041ce3627a85c6e122568da4ca390bb4939094fe16594a315f28932938dc7450636fd23229b2725e9d92795a625353b9ec85da282144a1a6c65fb03)
(br 141
(k 7 12 0xed4249ac549a927a0883142739dbf40b27376c4492a2a889417e89a8a9b3e82fd19eed2f612232ed494504a2fd9d8a144456e82fd8e9144c53b7683bd963b211319295a262a4c2498c957a0595a93e39cc5da0e749494768899fcc63b0b)
(k 6 11 0x3b52523292bf45e9da7ec9c5e9da33c8fa4f637ec243c9e6474fd6990725e4bea6fb081285fa4760283cac5ea3af308ec7e1280a0f3b01469a9dc85da55c4ed43638ec2ce745))))
(br 94
(br 121
(k 5 6 0x21684b3c969354961223b070be39c268a81125988989f72d4489ac259f1b)
(br 129
(k 6 8 0x46d0d13f46d4f192a29f8898dc9c5890226a898d935938a6a7f0192c245aa168784a90a44cd63231e4a3b44f96a6d0519aa263731)
(k 7 13 0x404ff46c4b99f0b10b16a76c6e6242d1b6790141cfb1e30b1da07f19c810aa8d4fe579dbb60f1b41d8c9a8fb928b54951926a7f9fb1b0ed8dc2e62237271019aa5aff25e85a370925a8ca1285827caf16a6728cd46f8dcc51218e7f8b584c7c3fe3287cac7fa62496130b4b90b1da37c6c97a161ce370967d4c26a8ea4b09858b5262ed2164350937b3e36a3)))
(br 90
(k 7 10 0x1b43c69a7d1154b4fa869d47f8fa569311f4ad434ea931fe3fd0d3aadc3c62a44451889a9bfe5a2073f127426074d86a64454fa1158d9a727069d2cea3ec261ab122242e2a8383a93e58888a166d48533318d85893249cbc4bc9e1a46d0d0a39330398c85feed)
(br 86
(k 7 10 0x2374121aed0fb63a1b110f38e8c78a881c1c95a0715768ed1e71d21b093aadc8e8ff47486c24ea2844e636511398dc1c43636cf76a4c40e1a1db294b51d12681c360e2551b31d0d679033c48dd9478d3d0d8aa644260e46d9e41dda8a903115768fb271353a93532c261ab1)
(k 7 13 0x222990f19293241ccf3e90725e12b110254867d0446e82933fd3202dca54d4d62a20e0e678ff4bac52afd25a4f91b498750ea9310d93a662a21b1b145524ea10ad386c9d9e0c618d0a24e5f3a8631d45119d264ad6e2146515c95a5e514cc542de762371d95c1c83a128689dc3636cf509071398d92f86c548690d205064b93b32a5562ed)))))
(br 81
(br 141
(br 82
(k 6 10 0xad4c45924a3b6627d1fa768ed4447ed045b8bd164df310c240c94fa24a8c921988fd2a7321224b2d1f4544a232bf51d3f8fb1f49947479851a6bf4638b28ec94ce89078d357a2f64a25a8e9fd12b5)
(br 103
(k 5 7 0x475093aab484af43ea6254e1a20542ed0a976884a3b0d56892a62fd0733ec248ec357a6f)
(br 68
(k 5 7 0x67468b720532fd1f243531888ff4c83e5098690d8e98d6eb5)
(br 124
(k 7 10 0xde32af44696a1ccb576a841db315e81a47698c4b98af48d5aa5458892ce57aad16a0eab5588a716aa9a8a6f0de7522a2554f4d468952450916a4acc51d4c828a652d662ed14538adc469222c897a62a2d8cca4c51d389bd7b0d)
(k 7 11 0xfb152ed2f429d1a768ed5890920d7b0d0634687d5ead42648d3b5422dd195e8bd23298bb67216ebd2b44ca856a2c484a62ac9095baf4424a72d51a589095ecd497a4e26662ed869444a424b0d5ec75022d5fe2f44b1313b98dda10d5e9dd6f07)))))
(br 133
(br 132
(k 5 8 0x7d2254ac7202bd26e1431d17a819fbcc3b663110fa1956a33ca556832d2d7b25)
(k 7 14 0x11a4c92e83c34ed0fa4e61a2b5191625e9294cc367f150b72656a1fc9741d7a0fe33c1d1152cb41e688cfcfa18e39c45259680995492aff96c44528ff588954691196c54f15a88d20eb112a998690d16a4c9e6264b59cc5452e5b255e86314a9525abd07752b1ddb312428a8f39f92d0639027d5287d5ea1a20298bfd0d5acff061da8113276b1cf1436c71d))
(br 121
(k 7 9 0x11d4242851a4c96efd1315e8bd2963a12737b3c8ea95fa2d43faf48933c3b8dea584cdc4464e848b51019791d11d32bf66ea523a8ca2a19f3749e12bdb19cc4c88d1f6125163a4743ee4f1522aa2a7e938679ce6f095e9371f2508a596c9c978f993c25fa81)
(br 129
(br 132
(k 6 10 0x17a6710d4dd7a6f0a14696231d4a4957a4b24e29b0d9f8b54362a21ab544886ca511ad98c4342f4a18089998828a661b1597876cc6222d4ad0caa510d4088152af64b53)
(k 7 11 0x21b152aa2661a508bd2964b1d4c43e94a98cdc2c55a47527455071274ba0f0d768ff11283c356a12d53529e42c5fa569da5e89baa725262ed52d449283e95a53d395e96aff8a8ff8e84755a4451d5aa345aac41bd6a9920e1224098d534baf61b3f))
(k 7 11 0x76c85fe3fc7cc348184892a22a50a537c566e4345298e40bf4869032593e0c638de3fc4bdf2a6c3562494fd204378ce76bfc33b1d4a3f43e9024a9daff31c44837c9df30d4c90d23286bf419e4b1524e4365e204c792c257b6b22a454f925e122f5150b124abda493327080a5cf9979153e64e1330d0c7a6af67f09b98ed1278abf44cc46c663)))))
(br 88
(br 86
(k 7 14 0x8d87d78c947d879c54ca1faa11f43ccda3e4fefb1f3398dc9c92915143251e625f25509f729a7c2442483c65da46d0314a83b4dfa0bd9cb4c4be9f033ec6986f1426781cdc40e730b8abfc499593b47ca0c7ca4e3624497a5e0606da6a2a67c948abb5a63ec4bced8ac0c4fd074551676b4dfe49449cbc7c826a67468f232be4cfa983098d271b22a8393567b4c4b86183c0e130d)
(br 134
(br 91
(k 6 9 0x1462a7d276658dbb409998c6d26b504c62a7d262657684bc243c8591447d4588b4b89da2c88cfc32aaf1b36cc56b03)
(k 7 10 0x8da4c97a36d324a4456a4edda12e952d613031152f5f624b1b1fe8b819290fb3b0df2f49425d074ac25a647d2503ab4cbd84c6c454fa92c0ccefd147217593b62a1db1b7c832bb41f62a32af47899e95418b513185a3695498b51f4910f2978ce8dcc419c3f8cf2f2171b9891b84c545a93e84c1e0699))
(br 126
(k 6 9 0x28a84a3476af45ec94514aac2531468f324a6752a848c99e1d6629292b46d274c481bfe2a40cf3078c65319d9e667529f43fc9912b7f8d340de267a789899c7896d3e95)
(k 7 10 0xfab7132799423cc46e627fadcfa098be636789b45b91b799e27d92ad4338ff5a8d39283e5317fa54424df254c8654548179af4849fe24e3623731819031079d9392d6631b1398d9039dbfd6e25f1541c9286527c4a8cab598c6c0955ac6e6216b319083692b318abfd32ed))))
(br 74
(br 121
(k 7 12 0x24c992947c8933249923612b5098cb5278084d4c9989f22654a732631b24a8184af45e94a3ee524249114b31045a367b118d83f8bf3d24e84af503150d224d113a91a4c446c453212d7a1cc989954a29502fd)
(br 86
(k 7 9 0x14b0311a52b4c5a8b597a4c4694a46d27671093fda62656b1f0fd40463c451b41880a96062947fa36f933d26fb030a0c755e8cf0e35920241e23454251a20e67a0c80c25323fc4690b46d33595147cc25270d)
(br 76
(br 134
(k 6 9 0x153424fd12d98c452707cc26a72f12d9893f4c622115b1cc60f0b222566763e612444c920c768cf64d4c2d69ab1aa69398c6c4448acbc44c9eb2224a8a4307848571b464a228907e2b8c64997e6303)
(br 152
(k 7 14 0x10b0ff5ac1c2a7115ac6c968c93e463c057b2508d8894126f112228392d8dc2d4a294ff5ec5440cc7858ff31d091652d60715978859ccc78891542d038384195c4450b3e6c6424f96983387e5519257a99cc54ce69f10b54ce612681aa6573fad636ed2568d8f101945fa0a76a50caed24ce71bb191145484a2a88bec294e71ba98572249f8187f873528fda6fd)
(k 6 9 0x11b41d111098d91b83a22ed1638d90746d118490328288c6dff152225051152bf43fc7fc452f8a88fa95117ec048d90b406a669a0644481a0481b1c7cc6e4e445012d4fd0c9408fb80af61325)))
(k 7 12 0x69a342069da9d252d469c25930d11b236624993181bb4929da69af44999286886a624c481c1d929f1fe84a6267a4dda0c9206130334c2261229c9f988ce33cfb1b5ea143b5261a74d0731e2d38ca627552898c6cd34043eea6819a67111f14a44c6d0320254e62fbac99d7afd))))
(br 60
(br 86
(k 7 11 0x991ff1512f4ede2638d39ba94528de3cc3ce2a8d0da9906f7f98e2072f78a94fa19e751033ce5ea5265427dd3c2de363e499206b77fad4144750a23ac0d6e15f1b25e8aa0f0322a8399ed3468f91db1520c8ac0d330d)
(br 90
(br 134
(k 6 9 0x7ca229f10b4ed034f93b40c3b8ced346927072362631ba991d0514ed1a54c51444eb3120290b2606b723683a5e1b6a64990725e3f93e17c655bcc60699)
(k 7 13 0xa5476028aadc27c998891542d6e202a5799154860e3ed0b11585adc0faa580bcc48616699e707a29cc84a22243093e64a508c9076a84909f53e85076c250b3e4849f353398514986581adc3b5429998c6c838ed475321119686d8ad4d035b91d44469c1c81adc999e869c1c9dadc69a3a96a6602ff))
(k 7 11 0x4944948d5b9074cc342624c5f267a0e9f428cf2360e640e1b3197c54698bf254c9030b1c1cea731262630d819956ea123611b679e67d4290b1423ed4c3ec0c46e62f35b8a129e7d4c8a110746e427d206b70c73e8cf18542991112af0128481212659b93d49492cc636f38e85b8c74c9f44c8735ba85daa5)))
(br 121
(k 7 11 0x25ec911d4486711d9ba24ca3f50912580d149ed4c989314467a9092150c6ce62148daa73d4844494580c744467afd40a9414b019d90925a8e94b019b92511144cf636b50e64242a68584c050222a7d466362133708584a0416a8984c6e7abd)
(br 105
(k 6 8 0x2f4235925297afd16a64867cf54a4f57a8511d4c5099790749c97a5309a585a9da6d0f13b5099eaf636494988bd84c6c7f9024c5255ecbea699)
(br 129
(k 7 9 0x2d4409dabd0674688d6497a22444cf54afd16a649531fa80ced4a1f5011022d6373d5ea147695b4bd7a4bc226b31b5a892af450bb4436b24359276ad43c64a90a7aa59d9254342f6624c50d4061315088cc56a52cf6a699)
(k 7 11 0x4697a679011426752bf47ea2a284212a1a6a9498a12b5212bd8dadc295023f5154352d2bc3f4ed98a4a86c6cda46d7a9904c90aa17690d2dd7a4247d11299212855a98c4690a4948aadc7fa1a84c6d7a17a10a39c35331b0898dc256a4548aa5a4cc444c9f6fd424534bd8490a8894d325fa4cc6d4b3d)))))))))
(br 82
(br 98
(br 116
(br 142
(k 6 11 0x51216911fa838bd85a0458ce61d49949a160e66f999a7370fd95845c447785aac93a1627e6f99bfc27e825383bc2e6b1b1224081de03339b91f4bd0f5593144636f3)
(k 7 12 0x4581f4e6f399c5488c6c88a17250fba68fb211358aa2241d1112587aacf1a687ec6d0729b119b881cd642534929f4bd85cc480a224d5113ce6e4f480af4fd408a0bf5118dc9c47d1b7e88b4f64227a90c0d01256505130b92cec4ce3e7e8aa9634ce833d908fb0daad1f62663681cf622ff))
(br 144
(br 96
(k 6 9 0x959f69d911859cc8ba0249e229dcdd1b0a11e46da69113e67a968418ef4f1a71724efb46aac9a915ae81f48da7c569a11b334465aff)
(k 7 12 0x8188169d14969434cca795ed38b94329731a6bc453666ff10b46d2612e419d51724e5794eaba19453fd1b50da61174f81c441a7271071425da6bfe2a3fc7fbe434cc92ec467a29aff4ec418411452669c465a222c78ea64534998589995855a2c99504a0c6ca0cacba3fca2c2c88a8b1b4189dc949da9c99a190727aff08d7fcbe665356318e8dc7478cec88bfe06b7))
(br 74
(br 126
(k 6 12 0x4c637593e4a2c44839314069a2771b45eb245cfb3ce232d08789898636d33990246dfe1a74b55845a1f2b46d8f4124a98847d1b4594e4ccc69a16469d2cc7a0a843a93b8f98e114f6f1)
(k 7 11 0x2772520e2ade69a91b3c50792be4938ff608c71e660d14bd9293b4bc47dfec13cc79c1e5b011fe11a8112593c0463a1731798730e646c2253d35bccff272027c89ec6d07a0bfd322044c9454c5e673132ff60c543ce8a1e68bcd445d151a1178793145a369a50c41b04939fe1cd8e992b24098e1ed56f39688188d7999331058cbf2d4cbfe7b11))
(br 151
(br 46
(k 7 10 0xf192be48b92792c0441e4a14f1b98bf41fead9aa7a22c649a6f97ec4440cf1a78f33986d132a90e6bdb19039b93334c26602f3938bd17a7d11aa709ea635339926997fc541dea24dcff26a79c6e623cc54cdc9a952ab3fc49a069988b79932c7808ab266231d)
(k 7 11 0x3fd0726a9291b8ebe456a5a928ad20631de74f24a4c9ce3b0124e7f93149cff44903156f31562f94ed3a78b724af30fac117a9939c5413315476661ec99306062acc7799174746093245903156988abcc9da2c8d9e23ce2a534c97e8d3889ec11b7eced273fcfe99266b7448f30fd8d88b8a8ab88b0499adc7e91b0a3155ea64e66b))
(k 7 11 0x56c2d0749492be49a9174b5822b64a4960e15b2579c04305077f85eadcc120e993992546d0769880c9d3179c5441e829893760915114c97c9310999a7414ca04a0b044550f5ba0e22e87cc48179982f922e7ca9a1071b50c9d9ff3334e823fd92fd10314f46bce3a0bcc99888dadc9934d037fc44d73d)))))
(br 86
(br 127
(br 116
(k 6 10 0x1011278cbb414ea0cd63651481d0632fd27e93926424a3858a2a832b4f54927aa4a829328e361e35d4d53d27ab49b478af6671d)
(k 7 12 0x4040f645c7da64467a80c5434e3e2074950c744062a699030fad397822e2a511f70123e7dc467a7925a49860a227b2368491b8a8c18ca2247aa87b21219e82d320e3e24c88a0df69513b8c8418ea20e77197e8831339ba168b10622e6e859d62ab10de12d85c25338f8978fe37af4fa1fc2c97a6f0ea5e99df6a3))
(br 120
(k 6 10 0x22f2b42c50e5a22c830da4050747d2b41103979634d22ef992cec6393334e3e18e3b8df630671be0685d3d464dd2b28a2ad0bae8da5ea771f27634cda5e9bdd31d)
(br 99
(k 7 11 0x1092136353c4a92e254b11e4fe3dc9c4063a4269e93ccc80a224251140492a2a8887d286025d97951287414441ddf7014a8532870925e14e4e9d9fd630303ba86121431d49e0220288c941fc771ee8650c74f242493c0417e5a92a4f114a9150be29c947f24a8aa2d62f323a1dc489bc1f4de224ef1db1892c0c8aa4b3303dd0e071da7884889246921f43d957438e9dc3e9337d9be4ea3)
(br 85
(br 116
(k 6 8 0x1118acdc17e37351fa1e66997c81d3e2b2f028c65da0ca8b7ecec3ce024d6225e89ac44348f3012364990979a84ef1d)
(k 7 12 0x2069da4f0111650cf617cfe3ec1863aa13bc243b92f47c929db432f86985f79c7c3ba863a40c8093d27a5984d0e761de4e0eea124a8ea17433ee9e790ee25c8308b1e602309dec625a92d0cfba784bd0d1f2f8fd4248f89784b4ca1c0c830819ec83a1c067625c1e602309de4e9511d12f4b5252031da19f74f212818538f9095251da19017dc9ceea3))
(br 141
(k 7 11 0x8ea4f412f29294122ab1a4c248ea4af9444565118a84cd063ae90f32f5d228c1952252542e98e8186324b5257ca54495f222c837eac4769fa8eba676444fb1f27da54298f91b45f1dd263e41bdf6490f97d95d06b10de3ecf932a8e4f65051a083f4bf2f3a54289)
(k 7 11 0x119455172329691f08b8cba5fb3b1468c9418ac9c3f5d20f33bba542146fda0879cbca0a66e928e031d0ee57874a0c932f8e941c404e92c5274304ac96b2122e98ebcc25a4ea3238809432510383d0492cd51d2e8489bc3aa4c74a2c799462c4e93ed267720e9f09))))))
(br 74
(br 126
(br 155
(br 121
(k 5 9 0x1170ca535358dcc496892a8b013292d234a1a68a19ac2422d0963956304e7190ee22d1b11)
(br 81
(k 5 10 0x19e830fb424992f51733e822f4cf45e6a6510949ceeab)
(br 76
(k 5 8 0x111109699fc99a0669a2c3ed2b22284a631b39aac404a184a4c88a7a46e1283)
(k 7 12 0x45497c2507078a4e6a17b354ae831b276a68f12057a2668b46c9db4d9e1dcaf5594c4653197884d054d1f684cd5d2126b1175a0a3669c2469cee2e262d3102835e99c33c45994a60ba7f1029f6988b911505178d94199941446578317a6788e3b8cf29d4c8b91b425179a917ac92ba0cece62f43f97a8ba765724e9db3d06c1))))
(br 166
(k 7 12 0x223310d2116691851b0123e939e69da5719080c551795a0e4ee32a12624f48d286c28c88d2b94123423941418fb46cc4309831920e3ccee8ca84e71b167a09111071b4b453a36627492b5085947c8dc2632ff2129687d963191163d9473146898a32f326542c723e8c91f3fc96a8254932235133114719889410f328e5b31464c212b87a3f312328fa2f3b426023a47b4642e9dd42ab)
(br 177
(k 7 11 0x12d22b411428491f9dcd40e7334ae2e8fd1432a36a0a2a2667dc7c33a56426871b9aba43ee2a8889dd647dcd5111569dd06361a632c25154d4558677fbe5118fcf44ae223c4ab8a8418fe994263f3125e9d85e8739d99c63a8dda515318887d9423fda645cbd4199c1ce765ea2ec10e61d4ab8d8c77da8e8319)
(k 7 11 0xf339c5c29f0334e5e2ae5634d338fcc48ca3e2ae2f091825798f2713d9991995bfc45ca0c6d1f8488fbe64e2adfe0f38ba3f0918e55c9e023b47dd047dc9cff8c897d1493d0495a3e67cd5d24ad1b27b171198b891185566388d466370915e27a4ca0e36639010ee6155c9c2ae7a8cbfef245))))
(br 118
(br 116
(k 7 9 0xb142d254848dc9c8390342cca4452107332c2e3640c454a1d3cf248c2d5731276a084cc566e26e0ca1dcf35da1c85560aa73263150ee8393b8c87732d96370904eecb1b2baa6c9e3210719257270a6fb0ca8ca8e42ff)
(k 7 11 0x14d424a68e73b3fc84a4e3994340d8e29e93d0c98c0d571108dc25214467a484a8a222ae4263c9e4a46c3d8e6a70e67f07b20e9e39d843fda64450b41ce74b1073c8ca41d4309032d954f29888d3c8591d2642c3cc44e6c798a6446d033ee4a8c9214451b18e85a37198491b4845854d8dc65fe0773093e42c30c84e71b2168d932a6bfc92a368887385b1e62a3))
(br 138
(br 127
(k 6 8 0x14d13d81c4480a222f54d444fa53429c45f6a3232969010fb968fb19a69011f7195eb04a6896d0496c4662534a6bee0241d1b11628c8324df681c467a99)
(br 147
(k 7 10 0x182749332b125848c74c9454dd8274ccc495192f53d84c6c2f4ab45d4d928ab31d1b4c813db1a0e824f62f1b609d2fb08131c9ea327d264d627b1b2aa8ba6a45484466365598f4d7d88131c4098e1cd5e4f5324513d8d957630af5598f210c13998e55d34a6f3)
(br 132
(k 7 11 0xf38ca4b2d1464c87d9cde73d22e3cd0b0a1a697b3339d1440c4fb4c2ba0c839cd8217a8126673518839427320e88abd333712f4c92525d467485f2648babde6ab13351865285322629fc2d2f17aa68a12354da7ccde6c724a30632283314657a2c42b2738bb0445c467b1b)
(k 7 12 0x1948120c5ea2e73156e90ba298ce079235833339bcc2acc779a060a6f314183bc44caaec61077898f591f631de7359088da670717a31d33030a6258e9a7bee6e3a51120c3c69e237072c506446567d0ab31d462acc779beca988dbccbe17a79d2c60d4ce622f1b44455a22f3236c13a6c62ac88a3460af69e530f131cfa31d1b3cc6392b39c447894759d4b39c1e5a5ea661731))))
(br 146
(k 6 9 0x325072631b10328b0b60ba43cd0b25f2714b85a0e79cee5b0118230902244813c8ca8c881137799469129b011025666ec1968c70f69112f5151b39b059309)
(k 7 10 0x2628c93179846e82195933107397c658309127425e63fd83012067d91f808c149c205831984ba4789a640442e13610ab3fe034d518a1d84baa9b313e49da3e93c05e62c21ce63092561ec8383bc479c053241cff1949bcf48bbe41ccb2329031923e8c87f3287f7fc05832d)))))
(br 80
(br 116
(br 142
(k 7 11 0x34cf31568d8f10732aa06660aa8179a240f6ab85a6679c6480840ccdfe1f5fb2b1328493350dfa4068a1554ca9b337f8a4bf5098d9e7270933c53e2acf121283c6ecacf1261ce8a3f556789631569315673858ab1093b686931ce363c41d4cf8d9e293212739993f1199985d84cdca4c6de677)
(k 7 11 0x21e85d7478d34564fa1570949e9b15056d0319496822ac40916959273b8cb63116496760ee8b55cde6a23f3524e789197f9b69afd24e08199a5f0949e2a46d0343c9dc2e4a4ecff27646d277f9b42ab3b39a063226ea694f9dc0c9dc2c8d95d10345328652ca8120685a36513bc249d86795a4e24c837dbfe42ed))
(br 88
(k 6 9 0xf10ee41a0e29a835b89894da7a4ec779c5427e3613b7fa0d6eed1377f879d3d8e3fc810b24dd02671e64ad3353c2c8db3b41ade3226a8b8839d9e7370f363b264afd)
(br 144
(br 118
(k 6 9 0xff464418e6770937f92b8d92720693cad4f92a644186b23681a864f3290b4dcab46cff9588321273157033bb040d68d21677398774192b1de06b7)
(k 7 12 0x15d23678d3493a5e1a642d14ff8392b1ff3340d6e4acfb0fb0b4dc0772ea2d1aab11aff6092724ec779c54698639e34f2260631ccf95884b3caaa163642c2ecac8325f3328a4050b0ef0955d0c1de8695a63035b91b40c42d1b41a06858385598e18e5597499a4884b1e860bb019ba24428ab4dcba7741de71d))
(br 151
(br 46
(k 7 9 0x78d3484cdc989353e6da26f31aea9b1507324cf3848a6d2484cd6024dc8f92b8dd348aa37413e6624dc839f263b264afd1037889bbcca2be6024dcf11033bcd46d3e66250c559097f98f0326e1de3663bce931d)
(k 7 11 0x93a9a5047fd34fb150734296e1a74f1cd324dde71d24a4c56a425192670739bb410a4cc746793255c5606212ab31cfd15663c55e61fe78c7478bf47890255c55a61a6799f446cc779c7445440c7455cd606204ab29ec7799a6fd4484cc0c4cb4c8aa3af35a9074249b8591b69b1509ba36f34296e49d331d20e455096091d455094c96eed08b609250a72c9036d4290729d325bbf4e66b))
(k 5 7 0x20ed33ccda41cb73ccfb1512b41e2a41d1b98885a0e7334e4aed)))))
(br 116
(br 144
(k 6 9 0x2ad150225573d1dd078d8ab1579ea921deab1b79c7481839aac81cec998d93d3ec4ed479ec0dfeed)
(k 7 11 0x7397c543fe5e2f6669dc644be12103039dc9499c748d9019d91b4448da07197f93b50c7fcccd3236f38e91499a0646dda3c51b25e9dc65fa06d3f8ee3cce72f13d5593d79cd62a1e27fccc202889ce8af31e64582ecf5064448941ce6524ef1b8ed8c1e499945164747b22a7ea3a8b103a7a76792648fa4a978bd3f6628e9019da255640c4f63b337f892c0c8eccde34d))
(br 144
(k 6 11 0x398f355907305fe1569d91ab70ab2ebccc1264cb010f183a363b5821daff5b8853062e3fcf14c89ea3252d43839cd1b799f45b826666ff8a9033cc558f180d0c788f18d91b79cc63a89)
(br 151
(k 7 10 0x34cf312273079a6273a287346636265e21325ec0d197f9f405db1bcc53e2a454cb03558997888aa5aab25a7ed14b19224c9947d87b999e6789327d3988aa3b337fc0498a3a9d915474bd7f90358d3b2129d8c998c6c17b3181bfcba89)
(k 7 11 0x454ed22a7d0399fec141c99bce2b0108957a76112af4ee9a64c948084ee867dc04328fa73a2839a77012255622488b26364650141d1b103448b73ec45fe324a282f662732bca08fd608bd98cee361331b41cfd445fe7d1337f845666ffa68ff64c04d73d))))))))
(br 87
(br 74
(br 121
(br 94
(k 5 9 0x1153e44f62a8cb0424a98d65353f93d10960cd4e71b109454f911729cc4e6ab119a28631cd4e81)
(k 7 11 0x2232918288a528d0e2749118da4c444e64443ca7af94990225b113e5564a50111545d07a291798be44490f45d1b5167b1146b147c88d608508938cac460a343051a6510f988be7c89923582739481967a8cca4a74094342517089ac8819ec9d560a17cc95190b1234a68c89923513311622c4be4489aa228d60cf636fd))
(br 96
(k 7 13 0x830e6408456667d9cc83222949118d9fe5346b143990222f350ca7fa367dc251a49d1b0b63fd162035939ccd3212e571026320d62fd266328849fe36455fe594424ca5d24a4266a425fe9f31854e2b2b115426b27499c8b8809fa9acccfb8c90b1fefb131564f97da362b5721645d2784d0c3f4f9426b2119a9a672d7f853bf5099ac6ce608dc266a2e9943f515465f654c632168da663f84a0506bd)
(br 86
(k 6 9 0x212631fe84b4c1e6128b1434b886be4973190125da6425068d28617c89698794b90741af476a527c9d2ac888a826d225fea288d91b4a50da1c1cf90757fa261293)
(br 116
(k 7 11 0x12d62a4c2eaac41d8a811fa9909acae362ae324652e4ccfb4d62a5054d4a60e2126511684c650786ac432833ac6320578c8cab1368b12ad2e29a9dac498a5a94a229983bb40e7338494385a3220c9594d2e25a94a6663096bb50940a0e0e237353fc348ff4d499989cc7f8ba40a0d12bd)
(br 76
(k 7 9 0x1152629ebb4448f94093d27b317690949c349894f3e5312261b11089a186549931263153e5da262ed2057b2529e9e8aacad3d7c8ff43446c6d4f1567f8938dcae623e440a2612fd131698f122aff204c63fc9988d4f637097e93350d2525292a848d8ca39cc5da0e64c50931d0c85a4e1b07)
(k 7 11 0x3e51113d7ca229325a8aa2e94a228d11aa18b16992545d0949c343fe663191769af440942164a949876d84a146880a24815e89712b46e6246d2b7c92b0f141cf484a360e4910d7c86b09ecee1a8383a0562205113e4a12227ca4c9aa12ab0e68d14e8ba667d87302e94d1335acaf455840cccc62567daad2645c7ca0e4bc247d69ac4e2fd))))))
(br 98
(br 116
(k 6 9 0x2244fa44368f12ad121f6935687992647556892ec449691541dfa4f43ccfb2d888fb4b4a7a466a22a4bcac4592e6541c2168b558ab79a263a810f3448892164ad338ea052ebd)
(br 144
(k 6 10 0x12b08da5b4c46913432660a689284ba225920a6891f5260ff3ea3a5329694a2e2787d0c6a73cd151b071fe4747db882ec75561b51d5088328a7d0a73346adc3e54220d174ccfb1f51ac1)
(k 7 9 0x7ca343c50d3daf4454f946b043189125d7aad1257c839cce2a86adc157257c8bd10141e8a29e628d8abcc3cd2655879a4d925685b95a975e860cc50d20e22f3179982f9236f1468444d35590d0f93f5ff334fa24d73d)))
(br 86
(k 7 11 0xf9434ed10d3c52ebd1333ccd38aa343ed0d8aa64494ed4352e14d161e222cfa7dc5450cc669c351a111369f27694386c953242484cd47f9e31512f2528669c357b4b0d2253337689a8f18ac4413532c544de2b2948bb5261ec1431d446364465242e1a78c553210b3c8b73ea5d7ae9)
(k 7 13 0x4d47507d8ca0e29c5434d324690d2172518234e4b4f1338aa4b070659283aa0c8d5b8832168d91b585259988da199583210fa4c96eb104c995199288398c83a6499ca62ae950bb48aa1a21286a6489929331c48a94b585014264a991014c912c128af39e84351b92a25d2bd))))
(br 127
(br 98
(br 116
(k 7 10 0x4b47d8a09f69f206a740ca4534fa267072531b9691b7ea6427ca78daf4568fb1264cc6c2256a3c4b53ec0e7a0753e8755a8754ccac4c95653526fb96c449f92608925d6e99b1a1627c5050a63a64a78d82fa649325ca70f62651231c914bade671d)
(br 74
(k 7 11 0x434819a7150a0a662a2f4997cc6c4f992558a73d88d2430d0fa8a8b197e3617e073d1121f7632fcb5331113e3e881aacbd538a14c49e842c0e227b0ce8d9a6f922532fd1324b47d5389689696c98a34a611b0146c96c44fd959cd3ec11324b44f6831b4ad3e2654e46d2603e8e715469159ea7c2647d90a2aa7998b525da707)
(br 144
(k 7 12 0x53c444f88553c1c27ca15a94eb70852353e53b049686741e1a4348229a9da36d34ce6249c83d8c83c2c97ccc42c6e3a991034456e5488396e8d53813d8da5a69a269b110c92369a88add074f88396f150ea5bc45327d)
(br 151
(k 7 10 0x2842447d468915eab48e8bd8a90386a6418d223e8e6a70f941d154c9422654e29c39a6455932933489913293126222ad1d93b4a4992f4a6970c1182634c92ea73e97434d5611a4c8e71b1f2264bd8aa3b3310d4885ec55113ec0d4e6b)
(k 6 10 0xf94548684097b338aadc2f62b071f216a4c9fca78ac6c07d8da354e23681a668916e8d4f88ac6c3e43987340ade2b332230334d324343c6671514e2f53278c6c4553222b3353c1cf33d)))))
(br 86
(br 62
(k 7 12 0xc61ec975b90d498975ed14b50d354a1a25d7b15031c55da434b51294588b31c551a18d3218345182266a725c8378c557a790fe3786322b4d10d50ca4789825550d889d51a404f141c4cde280a5c4a5da25e2ac15ea8c888a0c7486c44ea2844bd05da252ed2d44b91d4a5424b622755b93212ec15eba413b8cbf50d839820ce3fa8c46c8da67395ea0c40e523aa2c4592936a4e2ab1)
(br 72
(br 116
(k 5 8 0x5b90b46d571d06d458de86ac49908cc2d2e28c32a4c9ca32948ca8383982ed)
(k 7 12 0x474bd4348e97b3505ec7e66436071508d8697a4050d1565ecbe6a40c14e674b8a9e47c8f63ec834b88d10d525557caf4de18d4ea311976824cbe3e4a641d07557e80da8b20e6614c4785d5420e671f1164996146506fb8a88b24c369f224c8b8a94c5f20e4a4fb42e2a8386ac44a50621a6322c769ec83558790ed319fc83a0d7a95))
(k 7 14 0x51927151631916a538971ed410a72396b114a8419264758d54079304b1404a6971ee660a6976984ba548aac5064243e5071b2026096225c80be4c15eccd471f111304f99691b465da20c41a542550646d26b12be1bc4698c37a4e66254bd41a8e2afb16a3684fd124baae6a24d2a3b51d28899c760220e932371d88885a5d0758847d0b5ea5d82e9)))
(br 74
(br 126
(k 7 10 0x27c4c5da8484c9195ed8d4f1b22a8f97a10746cc4a14fccc2f54e28482284aa46c46d33534ce632b1094b9073c53e0e68925d4e4c41ed32a75489f2331541c848ce465a697589a48394e1e25341d3e1d48113e25d46bd968ab54a4420f294f894a84c1468831418398275588284f6284bf3127b1512b98b044ce2a4c53d8dc1d327d)
(br 134
(k 6 9 0x2f91214e069913f9087c912990539f913217d83692e3d9f60711127465292327d81ba424c5aa8ca6214b14192d25da707)
(br 118
(k 7 13 0x1154644c62a990850a3264a6731ec5f0fa498c9126b5554a9cb5332b9885aa644c5326d0d3649ee7a13e6d28c519ee331b051ca4aa85ad56133d0b52c5262d547318d93314628e3625c4ca3667318a92d12651c6e330703ecac3493331908519ec93a5685a5e320b18ca5296c6e0ee9)
(br 94
(k 7 12 0x46c14e1684a3244933424bee911984b043e5468d84c4a69f29c8334c8587ccce36a383901464464e69f2363ea9d820e641a668913384a3297146c141dd32d025e033351a36053999329f29c27c8d99c0453c65824c51b12ed3202404fa1d45f98cce0f15)
(k 6 10 0x3e49905f4ad331b10912b39cc533072624c636262999584c5557c9122fa65f71115622488c1c5f4cba44f63608d448fb9e98c398beab88a0e4c41fca6730399273d8da067d97d3315)))))
(br 80
(br 90
(k 5 10 0x1f24cc3451a168da0e2372f95c74243314bd325192b5b9d24251d4ae0eed272868b728e3a7d)
(br 118
(k 7 12 0x41c2dc5268ac19099412ba6adc1ad1ac19082fa4e5e46507518a2a1307749d486a0e3048cc6e4219ca99791941d4674a141d453a3439adc93978a951886d153509991d2729215d2911821332f3f4c18a91b18321182e9252296afc866285958288c685237158c89946c8a94990b04a4946fd0c1a2ba4ca4c52b1468c94574a631b0b116349163318acce0e7d)
(k 6 10 0x7d4353129c39881434fa6b03e68a9ac26361298a9f26099494c1e66a32c49887d3590920f1b5186d5884cc1dd285)))
(br 90
(k 6 9 0x2f4fa27707236ab262bd39a140c67d4593121a79224e6b703e98d1a40441e0225d07989f57aa31560d3217688946d7ae9)
(k 7 14 0x8da8c85040e5e91869d23a4264cac913274b04faed0216367da8e3241c10a6b99cbc4744690b1599a8e022368e81c66b038ca15d222a9912f809d28513574a24e6534c100c6399e56f313c67b1b11599c1c0c7154c898a3315609031cd0b2f081a668dcf48dc662a46e0e4551960a8c4c4819831942ba4fabd))))))
(br 132
(br 86
(br 72
(br 99
(k 7 11 0xf92c433e3ae90ed4b874914ed2f59f450f92accf2f54650d620d276aacb133dd335055be43b8f637af5460facf3e563251da50d6225ea1a5c859ed7a9508d518bd4aa5e15646a8c953888da22a3156959b8b128e1715)
(br 85
(k 7 10 0x455d2b711b50c9dba5067f146588f24bd357484ed4f50e6a76dd52a9713b26a4b9828a9765e4a89923a6974a9c3b6862f4798f326b433d9765e4344950d3fd0d6223a76d1488a3a76c542e8d258cd5d21e52a5f)
(k 7 10 0x25492ac442c50cee4a5d24a97925588832c52b4f12a265d25153526ea4c55252ec6c4ee0e4d62a22e8324c92aaa9aaa3437c89725ef97d90769c347483ba8c46d9ee9768a37c8a719e609f2a34689722d324d4f9149256b27c94333e6b251454d5d2ed0949de0e525f2265294ed174bc356265)))
(k 7 12 0x838a1679da932349924a525dab10cf30546bd125588b230451ac57b2908d3b4b21468d2648aac6923057b1b1012865e2f499285d223480af5460c4bd24a4690651b3d62c70cf76a524c88aa6451af60211649cbc5f1174bd294ecfe24cee2fc1c40d3b4190351b3d630d))
(br 74
(br 57
(br 96
(k 6 10 0x7f28c5351b53a640a69941caccccb65091a9f1060ca633b93146445d3796a325b2b29aa34929f64953da1a36c94f897bec56535b199497a2e8db254ebd)
(br 131
(k 6 8 0x26494a0499a369311b4edf30d1334c5372b246cee36ed10d4c925435f22873d496222822669a49a771b76ad43ce4a2aa9ec6dda46c9ecee1ac9)
(br 124
(k 6 9 0x4c4a12352d028cef318dbb429cca204eefd1da4888dbb4c998af48792f7d8429dc3b8815a97a649048313176a66370d)
(k 7 11 0x3b4c908db261a4b50d5a91b76a6415661748ab79879a7d32bd1927e91b3f4c9216994cdda42d35082ed11b53b257a13264c341931950bb47699232602bda69ec469325644cd4f352057a8910246d3213785ba43dc6dda234ed0f32fc4446cbe995a933102406b3251231b125465228087d1acfb40bcd7b15))))
(br 72
(k 6 9 0x13341d1928446502b12ac12ee90c64a49620e7707589930d13146441a325592ee95889f1033890b0764bb431e8225cc18c93e232fd0f64652ef35588ca5c4baac3db1d46bd)
(k 7 11 0x9f0be60876993318397427dda5e9dc60883bf56241ced508770c1469925097483ad636571624c89493264a84f63b4bd3252e28731192d3058af42fa665e1425f94c0c648c95088317d633b83c3476a1a28294a845f8a8284f6a727c2853e5f838a76089f2d4869824f5e6c9025d4d454354624aa35aaf52e811fa22af3588404813daf546c7)))
(br 80
(br 90
(k 6 9 0x15f3cd1751a042059e83a2a0ee83d361ab10a2be69a1464bd32f986897c5451be4486369dc1e3a46c8d8b721a999789974c544c96ef91d23a4a399c1dda73)
(br 118
(k 7 11 0x1aca31d23a4ee46556750e928e1a85060a3493979d21dd46650999dc6b978771ad2128cca2dc7e93248582455d26514674c6474947073a91b41c8da3286cbc46e627c983212363d9f218e0ea320ee9429cc2970720ee98a8751968a2ca85046b04e932d16421198da8cfd12951c1ca2ba502264b71324ed4d8c8a6a14ef1b067c6e8a8aba49892f4c52981c1e1a7d)
(k 6 9 0x1dd07073a29944d5224d4e66b26a8ca0e4a4a2be439cd4caa32c4648fa324b73987d1f2839ccba2443da0e143b19fdf273519624d5d285)))
(k 7 12 0x652144284c9d2c13ebb48a90a4c4c132842cec98983633263620d4316e2149997c0ce92c6a312581c061a1d297097456c6a34087487b3e54685115236c19e9d2304ca9916e28e9aa15d28939af4469924c57a1c4bd3261a10725cbaf31e6b711b8ea2212f634957aa3408ab20e3eadc9d9e6558889db073e53e3e57a851463e8a3389f24044f9467d4360e810d2558a3408e95ea24e6b5))))
(br 142
(br 116
(k 7 11 0xa296e6510d949d48550bb44988b558b7156a73490d20f1b4a422c773298eb723683b3c95a3685aadda1bc8311685a364a51b3c4c79994f79c5532ad0c729d6e455070a728a053e10b8a8b727e0f372231b12b80b1d32c5)
(k 7 10 0x3243e90386bb4648c9468ab0ab53a34ba21b033f44c50d2eadc39a1a8576a84538a74c8c929cd6c518a18abd4487ca0735454c5a784697ad326b03868818f978c943cd56789034cd8f0124e8d8c72d33581c34baad11a2ac8d10746c6c2ae06495078587741e36ed5086f1dc379273e4ee931154697af12163e47b20d1a49481a1a6f5eb1c4baad5aa3))
(br 98
(k 5 8 0x10d264bd569e4445923f511454c112e60a053e9511111196a053e45496c4532e9)
(br 86
(br 85
(k 5 9 0x8333ca1834eb3258f9253e5f61dad386a5c3cc60a0d627f16222a86ac53225441ac5da5f)
(k 7 9 0xed07da5582fd1f7151f67e9252862a4544a963257cc6c20e7e8a89320df220c41c542c5262c506f98d87492558a5da70d146454cf74860a2a7ca8d1a1e43b62ae94c87cbb47cc544ee7e24b1b8a8a8c6df30d589947c9da1f2a34692f3a532106954bc76a1a22b59928a4c55257ca8d7a1f2ed1f32527e494a320df30d45562c7))
(k 7 12 0x51be4c92344551b4650d97877519150ee8cca50d27ccf74bb4558e9589173ed921568dac423640a0d62c17e8c14cd591e61031960ac47e91979aac3e4c743486a04ee20632a35e8819f3254648cc348316311156968a120e36fd1f24cd2e67a8c4ed6267ba5da95)))))))))))
(br 105
(br 92
(br 106
(br 83
(br 126
(k 7 11 0x3e91b01102f343c57e56a592b12236aaec6a7891234a52067629b2b0da40a6c40d3cd72f0ab8b9592acaccee1e13d9dc3d1d27a8c94b98bce368710e58c8740a8c27685879310974089736c65e61b522b1)
(k 7 10 0x3694b1d136799211431b8ec1c8e82b5d29b2272b96a1f112469d8814eca18d841cbb5110e449373b11283c6d22157134ec33e261627f9dc6d5a48c2250f1b025a250f3b1199891344aae1f0d27645d0e21ce9878499f46791d26c2593629ced2e810cf1b49e1364909f3b4ba364301))
(br 90
(k 7 10 0x1030753cd370723a5695e15b1b51867ab467c75564c474c1c4750ea911a3a9564c50e6d4dc448d88da4d5e0ea56a254624c90a2275042cc446e7e989b63a874d92110a24e1f312b6678cf1d63a33d5b1155c344865607595a4d5e52d4641c469644d5d2908adc9d03439b5361cc4d52146b04908794791f45c2cc851acf10f9e888c9e1a8926a4388d909b55701)
(br 139
(k 7 11 0xfd404808a12c5fb2b15a3cd01a58fd0a7019d9ec3cc58cad4f475fa809ac8d90e254e64ad2e2843a4a6910fd26b019da964cc76973d89524480a5cd6af0fd267013589cc341ade6fd15f01a5898c34fd8da8c1fccf8084e55d3fcc49cb3e1a20345475fa0ad67c342849633d22fd2764eede4866252d3d6093d3a5210f74b67c066a23afd5284bb3e22ab)
(br 153
(k 6 10 0x931acad8a67b15e4bc1c0874ede7194752e232f32c55e23a0f75b79c6421d0b1b51bf43e89d9ed5a1265b1ac74919909ec43875498872f4d62b71d464f6615785e9ac2b63a8c8c2379ed4701)
(k 7 10 0x4651d4ac475fa2b61a475234ad3b80a5c17b233592312e489431d46449c84f6af090c8d1d80875484919ee1a47479c8dfaa309b1364bc760e21c4db3e2228c5e8758e8da9b8085092f0709783c744750f4389767c4449d2e4ec49cac9ec3d5e51c04fb41)))))
(br 126
(br 132
(br 82
(k 6 10 0x9ec4411e3a5373ba688dcf66a4f6230f05246da691f2f8c89728c4b9ec9786b9eaae2e4f451d2c9886d9ea14a4a624be324d5119e9ce36f30a4a865e285d31d)
(k 7 13 0x8728cab20e4a455937356792a8104f5564d9cc9726226cad88d2e8a2ac9ecec3ccad55d2c3a480cf5561ace94d9cc4765e2ad4b4ee2e979a840943294444da0248880b3d0250cd50a055c5e027325c50ca52a8d1355686d41c79a5d2a1566d41c55b3c2770d569e69742ac446922408a30e69b262659a84d531a58ad97aac9b13351c7f839334ba8d0a4c43cd4758a034d07ba3ca487a0298cd52abd))
(br 83
(br 82
(k 6 10 0x56498ab23d25e3c5d31d0e65649d3589ea635943bcc3a536ad2764d50e3a63a58c8ea328779a041e69d90f1b2571713b9ec3e6a205494c4e98e89b25a296f33c9cc4da1e2259)
(k 7 10 0x8518a932ac979562150e314972ac0db553a50acf8e9a42ad2e8390126b4f0879aced9e114874443c90a4bc758a81097a293127b0325c8f2b440e76e99a92f23a94ba42d8d674a6c678da8712936ced0a8d26a33c468f3355686d1e667d14678da87087cac974f05b36ced0ab1))
(br 139
(k 7 13 0x2b48ec6c2a3438e8a113d79a026b0d74fa582fa34a52f4b10a574c7474d3e560ec5323a8095a299ee76970fa4697a5885687b3a51a459a91d2227d2f58a14c6b4aabc2f4a5a58f347636a31e64f42c4eeada191f958cf295013584b94a6b33ca62f44a95b352940f73567914539d88fa86629d2971354690acf14278ab274a963aab)
(k 6 9 0x95c644c646256938cac41ac9db3d2e25f5b1d32b499471d0f32b45295b1d8d9394051f17a4ed63191199788774c752e29498af51f17b1917a52c748e9ff1b518c52c55f33))))
(br 134
(br 90
(k 7 11 0x8528c91ba474ab44d99e2629b429465688d204872429328c2df31439269b83c748095a5799e49c8e95b1b49843a023a48f9d25f202871d4ee8d4d83a51b0112744d1f2275b147014499e7524e898da67ab55711)
(br 83
(k 6 9 0x26a4ec6b2029b42a3428a42c463610b115589da5288a144ba223a603354688d2361b6269da1562ad13d8884848549c6e0ec5)
(k 7 12 0xa3126ad21451ac43d89756848c753dd6c3a9ad46bd1113d8234a6af6767b56856c6c6b088b1488d1429cd51a7b5782b64f4321e314858e8e9254b156c6d2608095a7b41d7b4b1078e95b1b518989dc7f33c4b92aa344467ba424d2e1fc8525d9ead55c5c408e9469075884da14a314626d0b075e880a3425d0748a02bd2524d65e47d274bd3ba6a0e26a9b67ac55b09)))
(br 142
(br 82
(br 116
(k 5 8 0x1e4851cd4f0f13626e1e504a78dc1c26cda9083d957432869ec6e2226d4228cab26c55a5d0309)
(k 7 12 0x1748525ead0d18d92f44d5aff06b23de68395a23e8229a358baf32b5a2232812843d8b5478d621c931568f2eb465e3cd0715579d3642266204d135bcc35868ab5574346d4709242518a33a90e678fa23cad27a90bcc8190a39c3d4e1e6a728c3ce7aab11e54a6d6a28c3992e546073d84890d344bd134d9d429c9ea4e42f30ad3f92e4851eab036aad1e4bc3aa1f43054966b73f3da1c3ea8da311))
(br 90
(k 6 9 0x41cad1019da9c215039888f439113ccd69b02067af305f79c06461e72146c9b83a4c26e2210f478bf1198aac46e22468486232b15a548a184c6d2607588a3d56cf)
(k 7 12 0x8da8c48d073290a48c9c94554c1ceae91363a526084c4454c05d29310974a6ceacf1a225cd24289b24c8f10974b3ceaab1113c65e3c6264442166a54c04f174a341ec8f25c9b8392f7989726c9aa12ab4288f24713569090858088584d44406464260e7551af44860e1f4ab0fa2e90a46956a78889722eaf20ea70999ed2b80846d5e7d1bca783a4c53aadd2c5)))
(br 98
(k 7 11 0x14b07045d5ebd83bc42968d1210a652cef1755b040533dabc8f94b8baac45e9e9da9d1ae99a9075ec045283dabcfa1013d895a7a7d49abc4692eab8b840a4c2251a1d30196a7aab5a88d4f454cb479d1496a7a48c4d4f11)
(br 94
(k 7 10 0x519335683a92aaf0753da36a326e0f2d1fe9192351828c9b91a560e45c4d92712e57ccd2af323e52e2ea39ac044d852e0e755189720e41dfe951a2a55691b11b478a51563da5c2ae8289a1ab425c8f1564d9ae7a26c8ba5c98abd2a0d69712eab26e5e11ea525d3151bce6b09)
(k 6 10 0x18215ac14690f52c2430428ba66b01096568ad5794615f2746c74cad261d483a34d10ea439b4a94d846c0424e89a564f479d27508d2248f279a236ab55711)))))))
(br 77
(br 90
(br 134
(br 100
(k 6 11 0x77a697a43cc5094743c91a043af637314451246d01227117c898d2e0e8f2020ea7988a0ead11a4c4b1484469633b20288a42759191d07d5890f318390122d12d5)
(br 142
(k 7 15 0x7124c42aacbd0e250b544bd0a025c6d03989453b3895a214d549881c445ae42d50519ec6d3e1f28f2b4d5559e4153119789dbe51e2de8197a7183881cfc2a637316aa1c2228d2f45591b43b56624448f7cc4c1651a0c2f948d7aa3)
(br 128
(k 6 9 0x93a12e912351af449d2351be43a4a5a1cab93c440559b69711938752f4877f93f4c6764ec51af646d5)
(k 7 11 0x13107d589274d098c6d528712f98af42c6627ccec9a9da889137ca0e16335444225aa51a0effa59132c4a335458af55e750ed3e43b6627ca163623c919c622163232361b4919f563316a850c9c49c8dd29f049a8450aa228c8dda126a16a8515133ac8d0788ab413b91ba56223d075e89ca471b1239dba5da44c8541df30f))))
(br 138
(br 127
(k 7 12 0x2548d97a0a98d9aa872f63a3551b4fcc46aa9a768870ae99089b550e48533318ea848e88f88b445e88f1f48728e22264bd838a307d3a86d4c87d1b50e21d7b4b6ac045351a4bca344cea23c7f255560da7925532ad)
(br 106
(k 6 10 0x1473a941568a18ec0c7997a50626264bd9885ecc4a18ec1c4d656296acc7ca10dae909f2f4a22f4da7d938891b51147c88c1c74cae6224e872633d14210c513ec863b01)
(br 85
(k 6 10 0x23b4123b314450113e1ae0299111294bd928a523a75688f92f4aca7b1180a3c8f8ed4451e4aab48486d2f64a4252a2555a4ac478d72747e02f31354451323e97c251a4455a4c48fc25dae9)
(br 141
(k 6 11 0x1134c425e89a3c89a65f32b1f217a954f450a6443a3c9aba6129f049c24ea42532ad10e5e95a1d4a4a62872b249a65422f53d44c52a8da31d0f9938a4a863a4be12f3)
(k 7 11 0x12f1270714a1d5dae92020e28d2f52a74bcc4bd3222299294938383aac48ea1c889da5692f8ea64cb37088c06621d288c064e81838d1e260992f60327131b0a8a74cacb09253a54a3e5325ec4ed64bc4ca6225f1d9b8e91d275a2cad2611128a9aba60327206222992f6033109f2b622838a6c9dd22b65f09a99592f4a4a94444a574a5f53474a9a5f0911a548bd38d15e68f)))))
(br 132
(br 129
(k 5 8 0xa6a3cf3404509a23449923e4a3b5d2a524a808bd265933106d88a3b07)
(br 147
(k 6 10 0x222ed4d487874a34bd79d34404c9a58b124cc98dcc4222909627d92897a431d3b542534ed7481b69a5ec94799472d1471d68a9446e624b51d6893b5bcc947497d1e4af9)
(k 7 11 0xa6899989fc929b411e7f64a23071a2a99264c4d1888c9294a69d4bd9289da27254bc649f24f53176a3b1b4c88d24cc91d48ea660e24b2f41c1a2a59ec6de612f36d34a6a9441d1b2d29a98bb5d27323627b1b27b1f1933176883b243692a68d348dbe441e024c443a94f968af64a4be3a85)))
(br 128
(k 7 12 0x7980bd3ed2e46ff83811f31a5a1ca38889894593c45d32d099324bd0d63ebe64e13b47b242a77d36a6423d0e51af6632504c5566d13174c7e4e11b3148c7fc1e42d520624698a0e6ac0e7a13a7f9ab235190720e9390781b56431d)
(br 124
(k 7 12 0x28c99132878998dd563aa111d979231431d838ed23a7d8884393251cb49c94642887265431d1929c89321c9f509464e49f4c89542bb637310798f351c465a12797a3c8da8e3ad10f311d47b444f9e67d938bd193314760e1469d047af68f2717a648d18ec6e2725)
(k 7 10 0x14d2773d528a9164753ce0ed51312c4d50b23693aa581c948d89cc6e62285318e8993544ad3d52a62e911b2472f50a631d81bb47f84767b075690349d352272120640e2623c90962f3939b64a21e64a24479aa21e873682963a87549f6621073a95b1312b76a4a495e727055bb53f317488795a08f529b5e72501ce7af39190328e6223ca352c75a311))))))
(br 94
(br 88
(k 7 11 0x35456bb42b62ad10ad28e2644c67aa8438ff136ac947992744d099286724ad58c8f3689ac0ad769a3157f8ed7e88da7e131f0799468115af1132568d146672ff0af0eab3d0632d58a8f91f26515ed5929f4455e624a655192545532255fa1fe7d3f5ab3108ace54633d5a6a84ea1e6513b559284be0e679192352ead848914e41fe2a4bab5db0d)
(br 81
(br 145
(k 7 10 0x2649c95aed12a56c1c46d1d3b6624748dcc64a3c51568be48c89123f1d928711e69598bf47fa3a13268a4b1d3584c9a292c763e4548ea4e124758ab55253e9390fd4abc4c70fd4c99409a32d4532d5496630125a474ad97a9a6a89110b1d23b0192893ab5db0d)
(k 7 12 0xff2371d4249e9079691d97a4b1307fab5018a925406121318aa132f08f3560284c9de6465254249395278cc63649424b478481468f257cdac849257c9ee27651278487fc062a3f493c251579878c1c9492563c26274f202354818a8405ff1547e9624b070f976bfe36204ff34483bc40fb47928f168be62739081979fe184910c3351019393947636476266f928ad10b1d4061249d2f2ab1b1318dce5db0d))
(br 74
(br 143
(k 6 8 0x6a88abb636ff24e798d52ad2792c048d90192c3429662071ac8a54ccc64a3fc4fcc5dafd10d2665e4bc7b19c9712298a034b7e94d22433a9452b263709)
(k 7 14 0x35480a27253b484a4a24afd212ad968f16ad9c8c9139286ac4e56649e68489bc26026b0f10f9505a315425198d90142440c55e610b1983863d0501929016a9f433d3e3c60e454a3c2465202ab798730f6528de3298e185572525e87a370910657bb5fa0f3309fc6791b3fcf13fa7c3f8ed3fd12af4c907132fd405ab311512527ca450f24693a77013264a19ead768fd214308913fab6130d))
(br 67
(k 6 11 0xc92120e2ed4263214a9913927cfa85988309028510f42bb61b1b0b23e8e20e2809a28547868a9533252627884e4853ed049933d53072321c487a26628694b80bf48ca4a868ff49e02d5)
(br 53
(k 7 10 0x79c2481a127f9e6d11023ccc93e884bccc944884bcda2a51258ea026a842c25e6345251030722a8092564a644053240b555e454f924a68c74c911b18481236d184bcd4b3d0717687d4284e922388f9425928f929090e27d14a4ec960e15ec94c8f1435ab13)
(k 6 11 0x13133cd139884cd515448ed86c6c455124c4f13ec1c4e8e22950a4c89d1c49126252b251f252a2788f1456820c784b3c8a9e355a78f191878c549733e1aad15a78a1ad5))))))
(br 100
(br 86
(br 88
(k 6 8 0x44441de241ccf25e13251fe84bb478a1247c8fd7425d3b8ca52597fbf44588b2890983893d6449c4599ceb450eb094b81f64b274259f0d)
(k 7 10 0x425110593d94a164eaf10754b8972a59f0d1aa41e4a355251ab018f8529ab1d11f7e90744de325a4880c7e6a1da8ed1488cd4475e2d514a9f94f8387529647252c83d9553503f954f72507f81a4ed5109639167528acf869e44a52578892c0492bc63e0fe7b0ea9733d013c61a95))
(k 7 10 0xd521a4352aed11e235fa22725264fd768266468109912e7d808ed869e44c9da24a49dda7b868a90faf183c4daaaf09798a12768a51f23fcf1529f4434ea717e90720f25090c9493d74fb1126225e3281bb440c978cbf493a360ea3e946464c60e24e954bc35aab1))
(br 99
(br 86
(br 82
(k 5 7 0x3c4424f11fa78c8e3e9507533a8c0fe462f8889fa495e323338338f18ebf430c266e79)
(br 76
(k 6 8 0x8083dc8e4a7921291a541da88d34f64459e53ced2cb118a8d505b3bc551324e549e216d4d8ac7646e9)
(k 7 11 0x1d27d0715364e9d93b7f8e981bb4435aa2133b21226b574bc3ccee1b1b768e94348ec05111d249e1aed1464edd289c24eacf2121e43a87568ba63a1e41d5a2e9888488f30d6a91f43447cf69523e46e3ae976aac3a4f667823af1446471f15d162229733c50a23158482470d74a44868f24f5d3117689194674c75a28d)))
(k 7 11 0x14b2945291b76a1421e892554a42542fd13a11b3da75dae90e97694a991014c84a9d303435dad5109749da4a8519d2ed4e815d02498f67d07d91bb412b31285fe1472380a65aaaf11111b3e8a31471168c754a6a8d146488939475ab0d1fe1d61aa31fe3561a951aa888754645186ba5daa9))
(k 7 11 0x13f092121e67d519070629a9374a51b3693f0956c5413e957494648c3f8fb2f46cac8fb27061ac88d9866b0956c344550d29455a5662236e90c27d2364d61aad84bf43c43e95b1583825d2a4ed153ecc5fa22a9cc4c3ec9e1ad5)))))
(br 87
(br 98
(br 116
(k 7 11 0x29d1798c6d2b24a16a9395c9c07352c7636475570f15a2b6222571d4092724e4c62f351571d4695b3cd3b1569dc3c4c51a889031722a18d172ad2f2b6ac04259021412cc751752bf456d2b8895b4ac53a2e68c6e3a06d98c448dc751a29b1526295c4479c754a11d08724ebb0fa091d799f487a3aa59298da9c2d8813594f3dc5dab07)
(br 137
(k 7 12 0x14f0d26a2bf3595be42f495a945eb25f3250c9a5835af48d13d35a1c51cb22f696633889ea4ac911a64ce48ec549c92d49592f13dc1c4d421c6364cf5070ea31cacab478894f446c5c44c944b54752b44f71104baf488a34c62f478a34b624a68c448b9a292bc492c34f6ad12106b8b8c91d6434b83846c1e2a2b69592b1227b2c821d926b24a8b9ee9707788a10f6ad45c8aa9e1ad5)
(br 144
(k 7 10 0xf91f31b2963e6363e6564f51708993c94d13dc44a28718e846d14f1a6868a4c8d9491d0598ebe4f18d835a94c9a59231933323a64c6c1f5934b3dc1c27a7d7f8650a6ced1a5323b2b8088da9e1a17429ccc99c8d1b1023a8a73187d49cac23602649453ad2e0ed5)
(br 158
(br 53
(k 6 9 0x10d4947c8f95292b4757a4c44c696f93c593070c93fd122ac5a8f6c94e8d11927b52c444acab7c90243d4a4451b51592fd0592054a103113c53a2050d3c52ad5)
(k 7 12 0x799aa7ecec5285329cfe4447ea22a5a2843cfb4106d22622b529eb71b07d6487cccd062228d111309a2a520e88aa4a67b0537986aa371d43c8b96af3388b547aac838c929d178d9aa41c13a55c9e2e87bcdf2495072b4d5262204ab7cbce2a4550d15a95c1de22acc93548110231e62a57e9e443e361f22f5e32b838878ab8b8812ae2af9798f12ac81102a57e91b45d0d3c5aa95))
(br 165
(k 7 11 0x91a2e354c992c1c496361e6a53260ef925a2f64a49429a8a93b562f0103daf60e11b016a883a0268a4a7b56880a628d23c6a84694df283a1c0a673259569579c5464a4a122bd3260e46c929ed5a0f24a94d072b4c90a635c5c41d0ea76ac3486a622d4a70a99691a45cb58694ec24942068a989ae0e1eda311)
(k 7 10 0xf7112669da1a7fb541ee460a73b8bbf493a2e2ae2a49e22f31159993323a476728a9aeb7070fd07cccd25299eec211ef921a7eb24889faf34489c9936183c6c3561a41cd63f4d53cd56454f93f47cc3c45662f38d92b4347ca571b0f145656456030714e63bf4236f14060e86b548393145dfa809310bd7ccac29a56ab8abceb295))))))
(br 90
(br 85
(k 6 8 0x2626a9da52964518f943c8a9f25ec04456427547b4487901126f99284ca6a76a244066a76c55d2424f912b23e8e4f52b49c55e695)
(br 53
(k 7 12 0x4050d4445051148e5a44c814462a11ed12863b0721ee921e2470d539234050750b547ca1a6891120ebd24683b560211f0764d2c448bd83889126d17c8589333187840c1c40a84242a54787ca8d26d18e93d1314261b0764c6c4a8d55151d498e9324bd2c29914e18d1ed5808a524cbd265f32b)
(br 141
(br 138
(k 6 10 0x13d515e711088ba5e6a712b4f85067b0979a549588941d2b398f347546a109f47546749113e54d474751d2a523a3aaf51ed106d255322548d1fd3e4443ab4526ad)
(k 7 11 0x111226aca630d1e6f921a7c9424455a23c23df2a368c744450d3e47fa62613f85f22286911435091e9b45088f68be4c74b0be474e9839113b45e9270d448891467d2842248123a7d51b45f3390895190e1d28f2b87ca8cad0ad86a123cdf29521ae949c9c49849a3ce9688749fd4243c9f3cc934a8f33a443b5443912c91e674a954e73))
(k 7 10 0x12a5095a2b4a16a86ac0439c250d7488f3ccd521ae921227e1aad2dcec569a228499088c964289a3df2474d523aa29aa791325ea56022b449c1c1f295a2bcc56942d5092be511318515e73d12a534f3a2c85268f8a84cc042755a1e68d24a992951f110e62228d264a547c544452640511264a528a9347b55d32b))))
(br 94
(br 104
(k 7 10 0x22af922a519010f709a1ab447891a8c8f808ad29687a3e132508cbb51d13d47c55fe254b111d23b153ea8c3fd1d8aa3df223c20c8f5288f8aab6131b28a2267b1ac7ca8d4a424404d74b4a91328e3a0fe35c6c9d147a5a3e4a51ca50d6ff1463d8992569535a04a594b51a3e2b07)
(br 86
(k 6 10 0x10d08f46e831522af11e23fe2a8483c5927b86d2c21a832593341c892128a9e27f2da544790641c41cc28a907789fc8aa3cb60eaf11e28a8edadc34f71304191e510fea58d84251b3c4fa86a0cf6a3)
(k 7 12 0xd521280d0c5198e6acc66642531109799ab3b2625164b2b3f92c1e6839134ae4af92268e2120bed5809f26149d15998f34ad1b0f39690d3e63626612611f22031783bc44c5e695c54fe5b1e66a9da1e66a9cc8fa3aac7c9253561a465fa26652e4a918381c4b192be4fd9592b20e8ba044adfa6acd483bfc7e9462253217c976ac8e026b)))
(br 100
(br 86
(k 6 8 0x1ed2520e4b859434f6d507b88a943e8ed1092cc94f61da849ee1b4b12e41cb6418994948dbb42ca4af14243b509adc34f713)
(k 7 10 0x5167a4353d2c51afd1327ebb42c9321633d7ea9483911089bc4fb07928a92c42ca96321ac48cd69d10e8d808930da8720e912369da343692eb186b548da0e86895a36831adfa0ca495331b3f5da0ed90c652b14a83c6c86a961f50d3b642232ed899ec3f69e95953226618c8a5c34fd839adaaa1))
(br 86
(k 6 8 0x16e2a7d0a18ac2488bb416cfe992942c86ad351e86899a0d46424ed099c3e2a9924e51d11122ed87b55d27b)
(k 7 12 0x9d0ed5483dc3d32d507d1151da65fa0d7252648abccfd52852c750d256454a5359f495956996aa843f4f35895623439c8cab6a874c340fb1558932fd1327e886c6d0f74bb47e94f86a0221c4190e79ac4ab8cb54da449151e70921e22b3d95bf54a9510f4ad1b25647c44285324451e51c754a46c47c44554fa4abfddad1))))))
(br 82
(br 85
(br 98
(k 7 12 0xfd0d149d1347c4423de28a86b23ca7889f27ecac7c89929c4851ed1889d23a474cadfb1d09ebe582445aa11ba0a773d7e9311fc39a9dd21fc689167547c3c4c4d18e8179354750f318a895cbc264fe4ad164492512aa73991b43d0f317e93124f171279ec3c4754260c55f211a459521ce3ae908b1a26d2a454a266293a1e22f301fda2ff889153c4f20ff1125a92bc6261e48ea2a7f23a88a2dd2ad)
(br 86
(k 6 9 0x2c9ec8a8da7f0f63a5a236a3c28c3aba6122971f7f84589a2c113298bf1f4591d495192128888f4d1fe238bf1f3d83b5092f9e5133fb1c7682fc7e121651f4b85f11c30a24fe0eaed0a33fb451ebd)
(br 104
(k 6 9 0x43d1d1424aa64a30baf3256878910a781cac21e2693c3ddac1043c3ce925a5363af35389090f0f06d93bcc92a9a7506d205e62c911484eb1d47ad44a8c1147371e74d1258e92587a1d1ebd)
(k 7 10 0x2cbb4242ed3aad423e1e798593cdd210ed51fa3b4fd4561e79ba582a7131799da6a847e130f4951906a985e7317e84bbcca31228f5ea541e68d8a89890392a4421e9f0f1217ccadda4ac6d7e8c112f84bccd505d799aa1cd331d23a878994750979bf58ea1))))
(br 69
(br 98
(k 7 15 0x8fa1efd44463a6441de23c6571720e87a1c9b91e10f156a91563bcc889fa838a7a56a4bf5114dc88b54c7978adc3d0320e6a9e7159e8d590890c8cfd21e8abcdd31d0e9878e981874c3c3552e78c5dfb3b043ba410e4eccd82f919256c468a789111f274a234515af12228a8ad78b554e3e58f13)
(br 90
(k 7 11 0x111192c111d2cc1c90a22f3a28989e7156a889a3cd5449031ab0f115a29aaf374a9c83982259e641daa4ad3e20f1523b0967a842761e8e88f5191113b8fc24ff4f8a5839a768f92c244788f51c75e6d1)
(br 96
(br 86
(k 5 6 0x115899093f6768f1fa44c972271584b1c277197e8a34443393f3725e2965351d362aff)
(k 7 12 0x33c67c25134ec89a7687a56648c93cc83b56623cc1968afd1fa798f332b5632274839e74574a9c3cd4e9b91e7f879c650f6392b29d370751ee268f1e6c73fe2a21f3125679c65aa950ff0ce418c7799f47993e8d8a90f1f32b7688706b29e9e838c93ce3204b53b54c795cbc8a9074ae623264b4b28a9bba5faa10a23fcba968a6b1cfa22b1340c90bfddad1))
(k 7 11 0x12afd1d24a942d50a16a8ff11e4651d7fc247f8a789c4440d1392a3a44e22f156b242328a9e2465e6fd0f18cb552a12b0cf3b276f38cbf5420789631f9dbf478a2a4547ecee3288bfc1254bebb1f9d81763a92ccd1f4b8f38ac24888f1228f164c4d5ac7))))
(br 61
(br 99
(k 6 11 0x79c5487bf43cd0f47cc924a9e94d830917a21ebd3ceb623e771922248a3a3f515445e6c521e79a2210e9dc3cf360b442c8f224f252984ac9d1e53488a12a691d46ad)
(k 7 14 0x7f9aa78a5c8aa2264868c44e98e8d1568950d188a1c819fae94fb14254d13a99244c3abfd5a3449d355e646cff354d12b5461db270a7a332d2373d8a9fa95030bf632a112d12a74bf4a61bd171867ac511b849153b5fed113b7fab53ec11096493a3e4f3212c91fac52b4b48819eb468a3f44ee5e89ab5e21a287091478938e71f1fe36262fd78a553e232f11138d847626f978b4478ab546bd))
(br 53
(br 83
(k 7 12 0x3ccfd32464b54236fd355e643cf390992355033248d9aaf31ab0f4381031579d2c8a8c9398399e6fd3b50f1b8484ea444c99f2b0879aa470f32626c1125609316a902354a69da7ccac479ab1d0d58ebcd42164f37488b90f0f47446e3af368ad4878689ccd57990f908f93c5920c248a54798d5879b50e21c345e74510e27af32bed139c6c39a2a2cb563a44474d1441d0e4cc6c8ab546abc626c5)
(k 7 12 0xed42493b44730de768c984af4689095aa4c799aa325fa768f31fe7eb552a6884ae2a4ac597e9daa10cf959e67e9aa9510318f15959e6d160842522f31fa4ae2a8c892a32c984b04182f9227079590979b457a4447eb251d24e31e263f57b2b62a5c1f31512784bcc839fe2134f49de6bd4a846d7b1d23a4269e46c92c442d696f993bcda2a3))
(br 141
(br 81
(k 6 8 0x2d420d821bc7f20d7a9511d3f9061068ec24f993a26d10cf24e12898750febd7f841c2420e132744c96ad)
(br 73
(k 6 9 0x6a858c252756b243fcb168b1c48531224e95388ad3495bb495a0f1d508b13a5a2b50fa4c839ba5a21cd4ec5)
(k 7 12 0x29c958a465420c56094d2a314c118262ba460a55a20c13c8b11e5e2548b142ccc929da304bd84c7c21515608ff589fd069f08989ebf67703455820ca874ed13628d11e4870d179ba4438874887eba5193453e9583e942fd6487ecc44f5fb0979b044769a4c9074393d0c94a90f3111d74b45e63e4fd1948e9f2d19db14e6a7)))
(br 149
(k 7 12 0x3cc3163e970c15098a315d29f07eced821747962a9c589d219e53c0c589d2fd9d8b124258a9de6830be1d2b5314e64bc6894262c84e98e8889326a9e72116ae993a4c5091f4a87ea0e304ad345e7451d247d5af122e305e667b5506045dfa95608c5749cc569d2f121e7ea2e3f67667b553e22658b5458bc46a8d5629150c5a28d54abf58273538e91e6c54dc62bc467b5479b1d264b)
(k 7 11 0x212bd3f4849fac11fad51aa60a84d111d7eb14ad18212b091825098afd16a62ba4e63a45e98a56bf5e21d29ea3a3a64a8cc0c5898afd6aa7c3a4c51179083a5db4584917465fac13987313d4c439c658262bf5aaa7)))))))
(br 127
(br 85
(k 7 12 0xfd1fa10e9f089996aa9176b047e83f65a8ca45011faed5e88ac7d015aa545a8915e92f40423d7b152428abb582d11120a7434b8b15e8a32c582455324744a92647c55a24451d11f3b9133fc550d5a85f23c2f9fc44cb107b8fa54bec71fa2272976b0522ad111808954f888bf44f95b152271d3488ec6c4f91e23d0f111154853e44602c111388ab56a23621e229f4041e62aad15a40d13888738dc75a2c5)
(br 86
(k 7 12 0x8fa869522a9abd0d5b4ac46a8fac912a58a7c17a5acf483254b14f92622ab122a84a22b514946962c10a49e27d3aa12454c176af5471b1324ecfa4f87d28c9f6093b0756aa8d8e10d3a8869d6261ab3b2267534a5c4aa7d927b0a314711608689e28d6390d1e41d52f1364891a32fd43491b54292c127ceb15588435624c91d4450d6ab1d228b)
(br 98
(k 6 12 0xb643b549ea6668c6c13364c1c4b44c95b43d2d13a088768c4437932d53d827cfa4c9a31d8daa44847ca2b6123ad10878acf636b5)
(br 90
(k 5 9 0x3b90ea112d80a2a1f2768998ad8484a2b3d8d8ed3543b6631b5088a93d8ec6c8ab05a29f)
(k 7 11 0x3b498a3286942d509aa2a8d7e89176915464524fb392448a93299c05aa202d54ab0427298a327d7e90d1f5aa11945bf446516d5648ed1191170d4bb54236837e88c9b4464d645a5daac709f7eb052a3b5a2b10d642499b5446612c12326a9825b0ee4c5124cd831b4f8c141c4560f0107ccccedaac6d462128a9354548acf43eac47c9824c5551f62a958da7da2bd)))))
(br 132
(br 90
(br 57
(k 7 9 0x76a2a608499dd4218229cec7c98229c6d2a1f22f5833b22a8ec6da29f02552560b26963e4609e6cf1e649440cf582c99d8932c22067a3e51d68a7c868479833d3e8f941cc14ab2636a71e6608ed749013cd121130f2024fa64e91f2f34a8f911ae913546b05a2ab)
(br 67
(k 7 12 0x50a8c41e024a92d3cd1d0faa30fa9f68883c74ed50a043254e749470d0a3508f31924f5e70313e1033d79c544f93d79a1e8553c6c4f8a7649263ccc91921d3274f9a33b2d864a9cd68f046d2f8a982711da60ba54e1d30114336bcd1243c8f3a42c4daf34a88894611e35be5e61ad832740c8ec55a2ab)
(k 6 10 0x182478f9474ad11e56b261a2c47995a8d24c81b2636a70f340a1a2f50a44c99a268b081458811bc7f25d2d1b8a88123c8ec345689333e3b1b93a8c2068f4351620417e2a67cf488ab48ab46369f)))
(br 94
(k 7 11 0xf3182224c12d90d0911ce3e8f3d8489ec8912239b06369f10225c7b80849de6a3b1c81609073e4c125d22a31311ade64050e53c7e9e68946522ab0f31e660a3c39c6d3e20e25535608878aa048f23a48c6d460d69528c454244d650d0f3544b049aa4a4950e8f55b442c53e2267b4b81858e7b0f6678d18a9831b5190d18e4ee1a7b28c8f0fe3051e24a454baad22ad)
(br 86
(k 7 10 0xa327c479da28d1a58b0444d1e27e3633c9786b243051a4c9923d83b62a8d24ecf11a7b5184bcea9d9ed2e4543ce2ab10754bb2516c711b92956236b10b1929454d5daab60897264b118208b352548fc952eab1d251874d15da2ae6a2ac99156b192b3d8e91)
(k 7 10 0xa11fa76a543e4c90cb355088124446d32a74a8752ac27cab21dd2324faa70734c90e21c915182161e8710a4c4ca9155a85dac11d28383ea14428faa1097408799b4c125d8e957e88d9f460b24a108a92ee963a55dab1))))
(br 137
(br 72
(k 7 11 0x2a4ad21a3c55a8b086b15523c4ed4356218a7b56a5c48ccf588ed6083b92e48d5b0d24a869253c5a2f95ea8c435920858d84393267c9606ed355822344b5256abc44c92522e0f114358aa7033d4244b5467ab58e26a14e5696453d42449b4d19284ae4aa126ad17cbb582434ed24af92b47cb457aab)
(br 62
(br 83
(k 7 11 0x10d35421e56c6dda445aac108dc75f2434f94451a4356210e67c551113b8795b0d6aad48888f7c9e246d3223a8795b076ab143b582888f9a2892bb42a42d8c6b58e9daf98d92527a4795ac57888911678962ad868f10da44c35aac9)
(k 7 10 0x264bd3e4cf05e9325b7898264ab46a8b13255a8b03c59288b15524ec4461a15d1a8b13a23a92b25e21113ab261a7b56a5c33cd158868bb4d5608cf1f2869d51d5a8830f17cb457a222cf2c4455e2bd0f15e91167c355aa3))
(br 100
(k 5 7 0x434a1083aa58a970c17687ca3c9e9130d5a89ebe48d87178c1d8a224c141daaa7)
(k 7 12 0x2f4c51463154f1b14f3b01170d50b1cc16a8755a97a12ea929c15b86c45f2ab62ce45895221a7690d7cc6c9db54868a0c1daa7cb144e9416a8d546ddac15382b3316a925948d59ac3431582f91d25e89ea4a8927614f354969ea134582ed55c3c22ad55095228d7a12333e1a711f2a788b83a8451b456a2a49708b46e0e46df2a71117caad8b1d))))
(br 142
(br 67
(br 98
(k 7 10 0x1fa7b1f31b4f44f636b51d20a6974594348d3b4cc479aa48d8f5b3d87cd64e94f5078daa49d842be53d27f078d86a96b151f33b222868777c8a13e4592160f1b28a9c285aa8884bc9e027e8fd445f2404fd2046a9d3359d8ac9d2774f6362228d2227b27e978932048bc069e9ec54688a927481ac89d9ebe5e6ab)
(k 7 11 0xd1508ed0ed9db54a11dad154b1c51af432481479aa4289faac6acee0251483c3410b0d9e851c848183c6c8091b83b54fa4948dc1c3567655c043691b67a9e22e0f0d3881de1a12c9328df31b14679a2c1aaa7206cf458d74f2363cd170750853bcc8f13aa3043d1ef979aada2b5))
(k 6 8 0x142c70ab818ab86ab4bd15a538a735b1468855c355a435251257cb457aa308b0f145a6456d164e9ec3d92eab5689325c2660283aa44b88b83a9d8ae9))
(k 7 11 0x28d9e55c4433cab88ac413a559a3257c84a95aa5cd42b69652d5652cab51c9602bd1e212563ab6220e93d87b55ab451b04a5933928a356af602d5043a7cad0f635d2c9aba6024b4e92b622c524a0ab51af44962ec1688d12b4e9162254b155c943a55b1181bb412a56aae4a2c455ab5da2c59246d253544b925518ed55ab57a1aaa92b58b0d)))))))))
(br 85
(br 129
(br 92
(br 96
(k 7 11 0x1213bc051ab504fad6233d13e8092113f119eb5423c88a328752929465117dbf49aa1e2620ea9f2b66a9ec6c9aa7b27848556272b49c27c9127224475aaa1cdb3188843ab47494b50d0e20546750439952243d3e52ce944cea50d5b3527a89b5652ed)
(br 103
(k 7 11 0x8d93d84a14498758891147ad44283a87542ad6230d0b52d89509716e268f88bb41e509978b53462623b0114e1d56b1114eb1869432544249ea8a7988a371376ab4398ad214a59d897c451946df615b1b475dafd0ad889fa20256cbd298693d07911f13568858e93586a7b11095a4e90d0c46cbc8f3cc056a24f1121a9ec6c164f31d129444f28dc4ddad5)
(br 159
(k 7 14 0x7515a51ad44b9e65b95a1ad46a50a38e89728e22ed286809e6569d251cad4061a50e3a7d8ad28da20ad43c6c43ca5da3a4a1ab47487b56a5c47686476028553af43a52e4d5292c67fc451d428a7c45f627b114756ac510d4391925e9dc34fe08728e3b0113556a7a49e1a3683ac363b115a90f13d2c64f0d25693c444f50e86ca49e93551c75dad5)
(k 7 11 0x4a51d53a14c53544292a4051d6293543494a3aed6a9e45e9da8ec243a4d50e980ab66a769fa1aa7e8a7a19e4958a7346871b4263a1db091ab191da3f4b53b4f23b63684c76d2a514646cf34454a23a3ac45da162fd3a4868fb7e891769543b56e799d2224a1cacfb3b5fa7910a7d9a23f5db1b0b73ccba244f34050a44dd3095e89717a8513547602799e48da3a23b1b88ad58b31))))
(br 82
(br 98
(br 142
(k 7 10 0x46c790ca508fd404f2446260f2d590a2c358fe9e8449fc7b2429e97c909314f5213c9dd8e992628883d93273149798ad9a9112c9765e898a6adc9944642a722279a364e88a9765e0b21ed8f1190a26d1)
(k 7 12 0xf343d010a7cc487a56c12b2a6b45d24d54d7884c696a2c2e03250b7d364a2568b6a89ecd40a72c8ee5d3c85946d35d226a9d29e53cd19dd36032108b305219a9217f822453a174f79d64799d222d833598c549287353a9e10f46cf5a22b42b49d92a644eb464e26a56839cacb2a70ad9eb45fe22c9d13141cf49aab62711))
(br 96
(br 86
(k 6 9 0x1150a744515465fe93d944654e76874cd52b4be2a10f4308322cbe3b90b43a864b4f09aa2c509d34920e2a5d)
(k 7 10 0x49495bb4eab517a7e843a76fd10ebd14d8a92f21d7a5980834c9420e773d12217506454b31922a7e9da7774a9ca68ac9f61dd168d8a8989dc979d32b465fa0ee4951514f21959cc21e4e4c62a1dc739083bd05554ac7392d3ddaa12564461e20c8f08facad60210680cf44191ebd8a841cc51510644e5687c9447898a7a594187504f2ca0e564ed3d0db4387c85dad1))
(br 94
(k 7 12 0x4790e13b253f4475e610f092764a5953c04404d64391d11da0c94479f7190f33fcc50153a248084bc24a77991e1e280a5c8f51a5428c8f8ea2a2e9151471da685d2dc42506a323642d4d0b5a6a16f3476128f92b443d90e3451e425f6504a0bf4f1141309a309a188f3ec7d91da1c2602ad2268d87d8833c54f358c8791122153643e825120420cf33f94646d095a881103594eb44194b584c064ae9)
(br 99
(br 86
(k 6 8 0x1fc3d93d44cfe5f0d1888d18e91d849dc455a224a797687b21c9ed0e12590793b9133f90ea110e4ed0944cfe424eefb)
(k 7 11 0x2dcd5075989f621476adc88b54b28916e4ca127dc044c898bcc4be9b0184880bedaa264fb7e890a77251333176a544296e2134d4c86121484adc1ce4246e26405253ca663a2361e5331d6a8fb12a997ea8497a3608926ca19ae227b1124d92f3badc9887f1cd42990f64c543494d64c44249d2cd0ceea38e8b728ddad1))
(k 7 11 0x1012569294e7984ec94f30d624a593bc75464f4425e74d23684c541aca38d92529b3d50e131d47b442268b56889a42ed508769cc8b0eda3c4dd211295d34ad084d34ba5194d74c5422c1e3314597642898899650b51c7422e265187712e2770b459944b916750592866590a4a20d2b246627374bb5a2b7)))))
(br 77
(br 99
(k 7 11 0x2b47917a56c246a9fa3ec4aa661a56521768d1127868e9909558dbb5fe264d18e8ed12574af48687b4392a74ab6134d1323ec997e879255da0ed4392afd24a8491b76ba474add7b3110e7492a2f4ad898ed7fa3a2f49792a74ab61315)
(br 94
(k 7 10 0x56a1c3561a7491e8916a538b54796e202871ac4794e8942cc4688b79f847c4c68c744790a5bcc6362b4b510135a16131512a7487b092ba4a24be028553885262e95b9cc569aa2247b86885988b53f4f323a84c0478a02d5358494e26895b1558844cc5d27f10e5883b4ea42cc5d2354ad3cc7b2de7e3cc7b2dd3a474ad1d2496b2f311e10b53255e65b93f74c061297)
(k 5 8 0x1d2b50f2568a6a7e98c443a909569631515a1e56e2628d47c756ad1)))
(br 72
(br 96
(k 7 13 0x44e225ec948088740450529a3a6b13226ff56c54222a77fbf47488d94ba1ca51124ea3252e915a2865298c4eaa26221265ac95550e26a12b415b098d8ad89ba66a2b4e93fc94a6b134c62a564284d1398a12829aa86a7a790f44c4e4aed092bb626d5)
(k 7 10 0x22a1fe4aad23a8a889c9489c55da28cad14256c4daab71156a8519d2ed688889ab0d19e7fa1298bb52a2267f90184c544464a8a9258492f44e3a76b3d5ac71197e909799aa4648cc2495bb4f61e48cc252e3cca0bf4a0b551210e4b9093b4ff3f1da7d90184c555a51555474475099fa632524a80c55a2bd))
(br 67
(br 96
(k 7 10 0x13943d7a56c94d511a5e95b1514e5085082ad0513254a61e287254a55aed0d1768fd3b53e252ed14e34c555aff0a73456a4a480cd5114955a22474a86ad08ca9e6b015e8e92841d543552de4d53d49d29a1ab5db09)
(k 7 11 0x6d7995b1110956c544491e50c8f5693f79c748486aa2515509a24248e96f42e134d1374be131556b1c4495543c225d3014a88ca026d202769ec87a028ea254e28ce96882163f913018494f3521268bfc94a2684bb55abd))
(br 127
(br 52
(k 7 11 0x1d30d2648a9152528ed0e12ad1d256b044a8c15696a2369f2b444a2a8316e56c754ebd17a4c4ad5a91d11ebd12647ab62ad121a8a90d88854c446390a548f3318e91122286a3b3f4c43f8ad3cc5488b054e13e1fd5b110b798c756a0569fe7f1115b151310ff3f88c75a2c5)
(k 7 10 0x509d450e3ab50fd4a8d176b1c2f92e4c4fd3a4b75384492eb768af41d442a7dda688508ed74a7d4ec108dcc5064553e18e97d3e3a256a18a6a66369f0bd26662831424e90a215331d5390d4542f8eb112624c48988c756a14d90ba498c451509d4553188c75a2c5))
(k 6 9 0x264ed4ab1c3a48a8ea3a53e1d6aaa176b04204ed6092a3cca196e50d471d68ad42dd1220424ac174a14495829d16e495d28953874d1c68a62f324a8ac052abd)))))))
(br 121
(br 92
(br 126
(k 7 9 0x4c45e850cd5ab1b25c6a91b5294628a939e52e28d2760895354aca7ac557c5c5195e45d199388714a608a7989ccaf8dbec2226b035a5e5e9ecd51a1ac9710236a1d4a28ca5cd52714a5194950d194bcbc93cc57b09)
(k 7 12 0x10a2025b94e85398429dc8f13e7b5185d534e957897a87130569d30b536971708535c9d2f0905a9cc0db4d5aabc2d61e2d55f3d88b1416b3d87a264fc5aa8c8babc36a325aa2f2780b5425c4bad67e57868cfc345463452ea50a568c464e0b568c463616ad11aa5289753ba61e28c9710f2052eb51274bd2e51a944b86b42a5e51851a949774af6131d))
(br 98
(br 87
(br 137
(k 6 10 0x11d0c15a8b54964e3ecb51844a95331112c113d2254f30916a596c444ac894693a2f4b7c9e4a4e63a24a2048b9f69338983279ebe44a85ed0512508891853d29e8d4588ed056a28494b042ed05f715)
(br 116
(k 6 7 0x13d88c6c8788d8589510b5ea264a4451b4b44d51146c562f3111246c1134f8acad1611b151130f4062f1d)
(k 7 12 0x13122af908d8ac04388932951224f17879277e86929545475318acf4989177c9278086553c98a26221f71524a7dc6c304a54c4ca44a9f170a5298ca3f47ea2af924b1144c9eb22a6a5ab70f14afd14b8bbe4879153e5318bc467a8728227b3187a2e4950f27b177ca0224a96a941fa96cad173111a968a5c94a65ac9e221c4508e247cac988928bf594c4e28906d11a5a9a622809590932fd15313894e2a95)))
(br 82
(br 99
(k 6 8 0x1fb1b43c4a90f1112a53d0f1510f7ea021ad4d0c27da1e2a12d43b46232712792880c9da2445159e849e9e68c065f1d24e2648b0bed19691b0fe35c9df22844ccc445b062b13)
(br 69
(k 6 9 0x11114f8590f151f258c878887321dfb1b22a9ea96535d30f1fa17c446174f29e878a88acc4d110f118d8aea2a195533122b3d87c74275f252e2213d98c549abe61f13)
(k 7 12 0x111494fb11388b447c868cf63a21e630f09d4c86b60860b450f2709929dfa45cd1888fd14e3a5a3118e868be44c9f6549a3118993d1a23467a29c8ea648eb45d33127a4ca4a3e5a3138787ca228929a4388aa4a9ebe4a5c048b17096c4515898fd3e67a9922e10f591aa2ecd54d8a935455f280bec89896c4e2280b464e7f)))
(k 7 12 0x44d9e3693c449e822d8298cd51a1fd0f31ca795a8b6ac542349d2b64e2242d66aad8d8428e26089356cd61ef90b9a7a56c7e2a456161114495b594f4d11ce4e14e2256b11089284adac842cc445a852622e92d650288be63653ca7be440893205f246d5b88cf42234f8a8812a44e6b6d144ba61e15a8b05d449f23db458f1d)))
(br 94
(br 132
(br 116
(k 7 10 0x4c4abadf1916a398688e74b5195f171361855e4c4c139c6c2be2e4c4c12de1969697898972627387cb4215124fd2f4b89fc043992ed152c744a857974813d84093130abc52e9a734490f15f4b4fd2e205012965190f46ce64bb454b25)
(br 104
(k 7 10 0x226ae8898d6a5a59254d42e85d35a964e7f14a23e9611e3fa964ea31022d54a14a50c5f9ad2e2e4d5258792529735898814d43f8b535a964e972964d64e24b0f18327a189ac9df6147929279ac4d3d29a9ad2e6273)
(k 7 12 0x989629b22e2a7274dc0408598c4ce610b3107f8d9ad368910f4096229ca2a829aa44b18c8912c64a15f1725f150c74fe5e85c942b2972b8d72780852e1642d228085f0ba973090f25d4f3510b47119488c2a598a5425d220ba9706149d8e4d5594ba968607752a8c48b1df6ad)))
(br 87
(k 6 8 0x10f3ecb516210f2631b449032574a6c8b87ca2b59203352b8989fa8cc3c3096b15a390128a8c91798c561695)
(br 82
(k 7 12 0x25f1542c74c3c4dc6c8da1f17085cfd2e6389b23e36fb14d8d889254e987a9c7cb447c8c72c298a54ad8ac4c4a95a4c5173edfa1f6ad7c8aca5efb45cb58081ae2f2d12f8ca6a2764b0168c9c29c539fcc74489156a0243dd244c8d90193a8c87ba5a31d)
(k 7 10 0xf91fa7ccc496c048a92f1922e20c8f7d88da5a23df715899352de3aad13508f4bc964e23725226b77cb44858e98e8456d73d1194552e9507f8aac47cc4e4e1f293a6295262b123ae98788a9d229d021257cc4d6e7324a689153e5624c4225a31d749fe369b))))
(br 99
(br 86
(k 7 9 0xf90a1459f71511625d2768c749a92e4d5118a8fb3a5121f71112f1d101445d222d43152ec243e64a087acbee2a4947d91715898f91f674c56124447ca2aa12274312e8aba63a9111d0978e92f8ac26b61ec93a2677a3843c241de2b138592f25f091427dc9c455427dc4cfea5)
(br 104
(k 6 9 0x89d0c93a268da4c8da1f5b26e9fc2c93a366b2622a43fc9c84913969ce861cd2735a24399324bcbaa1)
(k 7 11 0xda4254f2150e1f684cd54d2e8203152ea2c484bb090be174ee998ea9498a3a4bc97cc51d5292f29612fd026b13295f68d8a84594b317e88914f4acba4cc54175164ca963ad52369695e22698c2d164c46b29aa18494d29a6b23298c2df620298cb488cf5321f7270da49d2b39913310993ee4e1ae62a511211327578e651c9321e93dbc284da6b52c25fa4951324f0106d9890128f1952bf5aa95)))
(br 96
(k 7 10 0x10288c248484bb454aa71f288ab48489eba41fc7490e8b46a854a22cb51357488b50c24888fb3a51345a44a49461d3494b889a92972c91b4bca49f29ac4d16a556c544d4ca5292726b0914d9887793a9542294554a14388752c255afd09ea2e26043a268b46c544595e93bf542d5)
(k 7 13 0x1134b821ee944d1643d2e26f0b4fc1ccd71b51c754a0da4b52e4b54b1122252be428c96a5c3ee5aa5889f3131f223d4a3e4e60ad889fc58d34f92964e43c4e95b274b8a31cc2369a528ad7cc9c2b4e94682b8da8d889437c8651654a9796c2423711a6851a249b9f93f09b9fc449fa87094b9432869711f2724f010d62e9465351f115288744c49e3e568a53591ea37cc756ad1))))))
(br 137
(br 135
(br 124
(k 7 9 0x34476af45a90a4c9a2c521a9a89ab44c78e8c5344939c868c750d1295ebb636ad022c831f5690d2b57a122ad454a1a948ead5a24e4264e6a562adc5289c9a4a59a862a34bd14aad8a8455355aab49ab45dac1)
(br 96
(k 6 9 0xa08b92b66ab524a2245bc226de97a1b445be86ad9aaf44d542287355685acf45acb422637355c9d2ed)
(br 138
(k 5 7 0x314bd28222c5eabe53250c594a3ae90c5a0891968c53c8b73151628445b155ed5)
(k 7 12 0x1d32d3546ac3484bb49e89922cb59c8d578c744a51d4d493869da2d5093b50d3156e15ac73164a1db2917a62c75d2970934c96a24a475295b9330d3a58a2d40a7a1c266a8510a23e13250b529e1a2152584adce95e91b22c5e96aaf2964895e4c947284b73151624421512b953844ae56b0d6acc4768ad26b1b494e95e8874848c9d2688e918ed51d2d1988c792c75e2a5))))
(br 141
(br 86
(br 99
(k 6 8 0x109212c110e84a944d51186b3c68a3a087246731f9293544442525aca6c42a6a47e4a9186be42649b25a6aa44e207cc7e828b2a6fb4250f15)
(k 7 11 0x14ad113586a227c9153c54ac50b12362a7693924a8ad65f22d612495154894ac10c1528c15c8bd1272127693e3ec1438258ed278b6c14799ea31095e8bd52852b14bd8a8528a0a45dabd10e2254ac57c8d52d42c61ab96787ca1335048ce5f325106ed22a88cb5827f))
(br 142
(k 7 10 0x5aaf431d325a9418ab145a98a0e654b14b5988e92a4f1528932662ad10f15265e25eb59c8c72e453af4c53b42f5122f536b5988b967c3463886a9c48c957a0855a96f55e4a891522d50b2b62863a94bd12651ad44e56e4cb15a2f9)
(br 72
(k 7 9 0x182a111268cb42e62226c898ab544d857a24f97d83051335848c11fcada3eb768af4444f9989413fe5a22afb19e2258309182f99a8cf4543e57b650b75e8a106d32ae58273aa9414c455582a1126d13fe56ed14e14e895c86aa22951aa7ca6c889aa896384d62a3b5f29b2257b0d)
(k 7 12 0xa788b14bd2625288536982ed1da3b526f90c11fdda314bd182ed7c8749a25cad45cb547cb147caf450847c937c8a9abeb6896284cb547caf45ead536222fb5cc3672750d5638768ed509cd82182295d28abecf95e8989e25062b3d628f9868ed18a768a72bca09fd7af99584358e60b544d511868877cb148a9f21fd4e68af67283))))
(br 147
(br 86
(br 81
(k 6 10 0x7f21a2d5f2871f28f1225ca2a678bd50492cd4a5286ed8493524ced24a91295f3490a53e57a1f31f6084f2959e831f2f1)
(k 7 10 0x6298315076af62a1dab967c34454a55e8b5435114959e224b560c242d5a23b57a629352d582f9030af61a33e22314d1172629c4f23153a2d486a2292b3c92a86bd84814b594d4eda4c244394a564a562be5829726a8a9392764a4b49d222454f944522998689abe5f624b434d486d8ca196e12c7))
(k 7 12 0x111304929828a91524abd182ed8489917a2d4b167c942d6622e59f1115ed586862c44c19585e8af62be4578d52f5362bd8a154cf2bd730d9c9d41cc0c3553457aa39284cb1c5789d7cb16221095e9da52b44295f2c560a0c92982464d122ac10d1849f3255e87caf51125653eaa929555c8f968b05da0c150c55aa12aa32644d912d52e4518896aaf61a91))
(br 99
(br 86
(k 7 9 0x9723a22e4af923a92a9425ca5b04cf88848a5ccf86834616a578cb4529227d8a524532688a514ad13ed8253c6a8a39cd2c858e29125e4ae16a545c542dec174852b065a25ca18ba4488b52dbe4a0f997a529aa5e1a4d485d5e2b09)
(k 7 13 0x12f60a849548a5626448532a10859cc8b243635b8889cc8aa5a6b1dd46d18ea94849363a4a3132749468311558a22914ac3458e12425d210952c9484ba52abd11550915928cf1332d4561a21a74a4539455f6d514a4b445c563a304f94750d21af110d445167d911304a54ccb4ea434c10ffabc545bbe506c5))
(br 87
(br 165
(k 6 10 0x6297af92428a9318887697a5192931455aa17af995868b14f117b1518a5ebe44445aadd8a455ab0d9c9d4768328a33462a2aa754b57244bb5822e49b22b0d6a8d5254b922a3e5154dc9460b457a91)
(br 177
(k 6 9 0x1ab310e95e9ab1d18a474ed435aa7c88d4f4d53b5832116a2dc44a62e95e82cc44224b2e96285926ca56a8ed1aa5a9a21658b1160cb45e98a1da2257ad1315821dac1315d23a4a131462c35ab15)
(k 7 12 0x68c75313e428e3a16b313e57a6a98b3917a244d55c9a23b58217b310d5989cd3618a68a94749aa316235b11d1aa7328c715ecc431622c12ccb48e9aa608c57cc849490b9c862c2e3a09b6ac342f64b0ba38d52f4992d48eb44629aa8b3e657150bd112ed608c18a88aaf5061425c912ed2f43b5825ec552309)))
(br 81
(k 7 11 0x8e906a55bb4452884a94974a84256e8368847a443fa955abd0455a2a5418ed4b42f51f154884894b2d4555ac12424744895b6112e6094a5996876a444365296ab612b9109528a54a8c15090d3b5720ed50b044baf476ae44b5dad1488929e48b0f95067294a4ac10e94366a22a5d4365214abd304cf92c2494a4af11152957a14b1514b094458267cb55b4b)
(k 7 10 0x454f90d1182c59c9d42dc44b05da1a2b73057a9105a8a562c2e2286852a2c6892252cb44894a3b4a5859fec18a874a1b3521b292868fa1a2d6ab2517a688bd0ea2347574cd4a18baa560874aaab588cb612ad)))))))
(br 125
(br 81
(br 92
(k 6 8 0x29511434fd12a488eaed0974f93f49e02bd10e4654f2336396a3646444c350193b549687f2328fa1e7e3fc878da4ead)
(br 96
(k 6 9 0x494fd35515115569a2ed24e0f6ad8a8bd284e7090ed508913b448c555aff093c041fe2a93a0da24b54f1378abfc1dd072756a94294bd9b9420ba832d423e2abd12252bb5a2af)
(k 7 11 0x1272bca515a5295f151fe579222446a9277ec054a15e7fc34fd3554212748bb5a21f2830974550f0911b76841a44878abfc3ba955ac711b52830a7d011f21a602ff232910814192218602a5030c054aaf4a91b15f151f32711b4f92280c25a21f28311e4b88a9750f090ea7ca2aff202244d1186120868393a955abd)))
(br 99
(br 161
(k 6 11 0x1db21039942d5106adac8fd57843c9dff0d0734a8953155e7fc4420d5e564a51066895aed938f90916895aed7fc6c7e9a21d27ec04911fa731fa834a9294951b0879e955496b252c9d5b09)
(k 7 11 0x4e6369b1fa263110e998c56ae848e91d23a5a249d8a3a493b5480bf52a53b19cc4650d12b119887cc7dfe12a58bf64e24ead2f6121daff4245e8e92648576888ba5ab31021eb3275690af9306361191ab1104ac4536fd45662530a7091f2565821d2bd354ed988ad84c6ea683))
(br 87
(k 7 10 0x8aa22455d2b53b48d839a5441ac5fa09f44c6c8d93e809cc84a368374af428b1b9ea4210680d65117e91b23696c451527c29c04449119f94a2962a8374b14689722248d62888b14769014551150d8b2113e80ba4e6074b462aa51d2bd11574852c85a2ed11a0b3152432752b1506c1)
(br 141
(k 7 11 0x49c62bfc2c4e9b1ae4344ad5a86ad257249c749f24555aff62a4c49d4a24ea560a0c455822d4c1849fe8b1a212a74a0c871a24aa7c3fe563a5090e942cc53ea75e84ad42a509f9e9d309232509a274bfd821434f8a6c44f995bfd8a0e93f90e751fa5e9594d50d263116a8e976a44356623a59e60a7d7273)
(k 7 11 0x912b274a5eb9074c850d074cb6c7115c9fe2b613431a2628d52b572930c514ac1b1a2c126d55c8a524d8a15a5ac241a32152a0d821ab013f45cc345c84356c243557229480ae58a934b88a94ac525e2958afd1364058a4352f5cb544265e314ed90b04e727)))))
(br 133
(br 81
(br 92
(k 7 10 0x1011a256c4478856d2ce9848d14265abd2022b56ad5029d8e6a53daa5ac3446dd246daa0f156c6d4a25e122b56a2b4b52228da95a31d13f4ba9630460a44ad4e41ed22224eb31476362544aa4452e62609d65aed)
(br 87
(k 7 11 0x35495080af52a31c76b054265076b55421acbd4ac64508ed60a244b5065a91b11f4b3a52d495150e92132d4949ca4b1541cc57a11535a448a9394567e8da0dda0b7a1a2abd112b50e62633f2fa8d9114958e78d0cd6478444e99a8b3631e34341a963ad1)
(br 127
(k 5 7 0x254a18a522b093b4a6ad10952876a952a2951522aed56af45086325a7688f8a94d5ac1)
(k 7 12 0x6aa4a769255ea54456c624a1ce36ed1d28dc5522d129e568c72b4bd455a214f5eab4418fe2f4c73b878a0c6b1113a4b277a7850e5ab71112223bd0e5ac72c62cc6ce6d1528ad14abd0ed5683ba948aab5a2c743c745a8c17684b8e924492c054a955e839b1c4051d39ad49aa4a4958210735203251d31d52af48e91d528954957b15688a7a943a5254b88b164d12f4c78aa1d5b09))))
(br 161
(br 87
(br 104
(k 6 9 0x4449d109a59d2bd29a6288dd354a4e8e91d3095ec942de1290cb40ea8f31420e22a590824d12c508388a95d31d0759890f4e64a8e85298642ed)
(k 7 10 0x3049518294a42b924a1851190b142558e1aa20dd2955e876ba4475dad55c88eba4b5628bd4952d1425cbb582651aa172f1588a51aa99172b5908d510f92b14bd475d32b11192a3a264b5869da475258490f18301a58ed30486a3a88b16420bd928618eb15d289))
(br 99
(k 6 12 0x1426895a87121222444e6954ee5a8ea4a1cd3b04b6227390c75a20b7264c139c841ce62952b5daa523a869a276bfc2dda22652a2c55b09)
(br 135
(k 7 10 0x7362c8425ad15a8993a49aa4a96a5d8a3c4e95ecc462888a1ca56883454abd1124b89752b15d31d0ad15aed6085b982d126a58ab40e6d192ba57b090b590860c04d12028895ab5297099a909968d51ab2110a84ba63a42474c74a69cddab9)
(k 7 10 0x18a4b55aa5056cb56aff1aa6086a94d60c852d5aae44955a0ff29494a033549696ad3a57b091421da5ec245ebfd5a294749da8ebfda217b093449d9feb51d2ed24d723b4c10a55ea547f8e98eb143561a14ae98e91d5a91d848d53048eba5dab92222f5d2849313fcb97685b932a518ae98eb44e71b))))
(br 73
(k 6 10 0x106e957b144bae48792e12a62c44d56394c3b4b55c84552d4756ad111d68b155e8f25663868bb45cb5457972c5b1858e42c5454356630f74adc9c95a18ae98e8950c58acd6c64242456274cc6a71b)
(br 65
(br 87
(k 7 9 0x2428abb5d2a5142152ed74b54212894c43b49ac2525a9a95d2bd0d59a8b746d116888e91ab70c2d51a3119084562e6522e2635392a244e97a22495c463ad174b14688d111b2162846b14bd22a92bb5d2c1)
(k 7 10 0x314c114a628475e28aa95d2b71d21aa7491ea562909608d53146898aa522a6a8ed475155288ea951518a6a97b3139ba56e17a60c26a70f14a6a848936b10771fd4ae95e8ff1213a516a56288aba43a5da15ae98ac25831b))
(br 57
(br 177
(k 7 12 0x68c4662b70c58aa3e2d4c52f4ed98a1b1b1820ed6a982b916ac58da1c6897222b2b62982314b96a8b91aa76b0460a8268b16364c43b51d4c51ad11aab922a6a9daa11822e51d298c12951145656c55bc84958c725ac5298cf266360c552c3d5721a76c6daa95087c845c98b1d22a76a3b2bab84acb2af2328ea56112689371d98c3d6e2453919f3b12a4758a4750d4c5725316a3b4a55ea6e36e9)
(k 7 12 0x11b236d506aa1ab916ac58d86098a3550d3b5724c5a26b0975c94c43d6e6aa6cf34b18e57a12314c7889aa27d0f8da540c13162a9f57884a5c3b65692a9515878c129476d145e9db090a55e89f76cc636e9))
(k 6 8 0x182ed12a56af42f52e63a6c5a9da3a6128dae46a982454c17486a9b42649135b063625c5e9a3150bd17a76b462ab121e48ba51eaf))))))
(br 81
(br 127
(k 6 7 0x122ed1faa11158484e5f34376ab44a9725696a14a952e48fa86ad76af43b5421353abb57211584d255ac1)
(br 132
(k 7 11 0x454c1344305425c91268847bf47cc34449a3350cf7e91976d564e0c15092aed2f62a9107b4a88aaf5a21d5729f1425c85554a5ac9c5a97b1568c742f50e14a4d58267d8cc233d0a20d1d07f60923632925e91f63a1e2a1825e92359127352941825ed663e8310e478b93f92667c764ead)
(k 7 10 0x2843b5155e94a3b4aaa62bd57b443462a7685262ac152ab431d5a2f4b516aaf07349e220b3555262aa568c745e9821da92ab54a18e952855e3049f2b44c52256bb5721dab914a5e972ad8ebf43b58e22463ab4878e88957898a24b513144bb5730d)))
(br 73
(br 99
(k 6 10 0xf9092b14d157887bf476c35373118a122ed8687c93276a0dfb27099869d249499509252658a68c7414299528a562874a3ac5455a22544c53274b45daff0954ca2b09)
(k 7 12 0x26caf15a2bcb73a41e3215787327aaf5bc74ad5ab4484b3c2d5aa3b47684c4e6ed86b55120ad689fd4a0859e9d31d1d22d63a3a55b0d0e94895afd67ae48a91221442ab5f24d456be44592b39a4e2a63afd528b55c8f92947ca3a891d2434f93f4e929c5c3aa8a1d2898ea2c474b78688f7cad4d1578a9214a72227c898c5498be5218e95ab50e94f656568132799ec54e98eb45fec5))
(br 65
(br 99
(k 7 12 0x15a6892507ca2b599392aed86a44988ed749217c9252b28ea62ed86a6c494d13b4feaf0fd315154c8c5455a222b1f1f3630b17c9a24ad0ddaff09512aed9e90d344a110e9a87cc7e4aad11f56a56b217a4a821ea71f56d662b09)
(br 96
(k 6 8 0x2bc18a56cf439ba54a3a4b157bf4294d12b67a90848ab56226afd0e6bd10a39bb45693576c55d309)
(k 7 11 0xf12a642a514e4595ed503fd0aa73467a4a9093fc439a22154ea5748ff294488d54dac4849357f854d04d13c54ae93f884b4434562295d27f57af4344e925a8a851429153e54e3a5a2737f874b442664213568bfdd27f0a91f3153c6c63f4879faf19da2d4a45c6a9d27f10d3e62e3a4fe591110a59aba5fe7cb455ec5)))
(br 57
(br 161
(br 104
(k 5 8 0x92a6b31474f90f927b11628c13e5da16a62a24a53a63aff1f226ae95e85a94ab73a63b09)
(k 7 12 0x2130f47487448a574af4449093fdd2c103a5fe84bb45293574bf582a107e9fe24612891fef92957a95074b3c67cf4225aab51124f662254e967bb61a26ad529423aa55391d67c5c5291d258d52553e35467a5522ed7e8852dd3d14ae914a3a5dac184ae41fa9f475fe07ea54a6af23a87a964a4348ebfcf95a887a947cc7459e227ca564f4e98ebfd4ec5))
(br 177
(br 116
(k 6 10 0x18a76bf45ec2426295bf48494e68c757a474fd62a951517a969da234bd3b6120488eb6f9ac25413b5fac121211d8bbf5090ea4888d8ebb572cf)
(k 7 12 0x1aac12f50d16a4754ad12127e8cf86ae45c9093f582a11157fa826888abfca553b142f460c645ecc50d538ed2f48a982b56887ecc43b5fb1f19f0d5c876b047ea1ad55083bcac68c748ea9d8a7921a213194c46a9daa160886b54c15c860ad44f5fe87852cf63aa762a1c1224c62e855e853a14996283f57b3118aa56a99e95))
(k 6 9 0x2445e9a26292b2b1d233d3e2f4b948c34629363b5720cf4c5dab948874af474b0452b144c4e976ae656fd0b9769f24654b0f1d22f4cf13d359352f4ed74b053e21a74af61f09)))
(br 161
(br 41
(k 7 9 0x314c1244277354454e76ae46295a2b52a438993447ea129508543ab54a21276a1a9524e7f90943ab522c70894a823a8744b149505ac458a68a3cae2d448ae4c514a951da5296a435093f57a295112227e9d31d62a24d6af)
(k 7 11 0x63ab4266825ab142d4ad3cb4495068a258a63982e911e2c4e99d87fb047e9dae915ab13f849cff76a12ad3458e91085628616a9594455a354e92b56a112d52b5da23a56c5c9da4eed7e8fd2f51d16288ab4ed8487696ae97fae462862cf4da1dab922ec53d85a86b76ae476a84c56084758a7b305a2af))
(k 6 9 0x304c70588d6c13f98f09079212e963a6c5a9da3b5fa84ae418b151724f58b0d21f093689531423d624ab45f21d28f11e489ad82af)))))))))))
(br 81
(br 99
(br 133
(br 86
(br 137
(k 6 9 0x92c8ccf14a67c45330d121ab12f4d59185ecb54af124a4952e2959b0928e22cf315f3915e60c96964945ecb529ab81f6928cb5525063578bd60ce66715)
(br 127
(k 6 8 0xa527296a4699bec212975e9621da753354b4321a2967525c7dc567222cfb3b6469b11225cc12aa86c556245443b043c8fa975e88b2f4339d46f12d23a59a4a3e4d4889e32d2831da1a1d4a53)
(br 132
(k 6 10 0xcf455625e915469153354a22a8d2955e470a58ea4a0f652a1e0612c874b8a56688f17a46abc9fa6e878a974578a53b50e89)
(k 7 11 0x43488bb47690e5e8ed494f624aed60845a34871ec4351b598a84752abc58899c6c8b2bc86d662a48ca5355e2cd0a6478bd33c25cf13b91622c4594c99a3c96a5b18a09a276d6c29602788a568889295db4322a1e52e405113459e1e37f1a248d954a494ed4494d0e22c8aa3d435793746d251db0d10d11aedbaab3391114694a2f4a5a08a5689da92c8d371d))))
(br 104
(k 7 12 0x1171149445a4b4d23281a4a8708988b3c3b8b73e9369906b9995b9ba7ef352c7424a8724a994888d22a9914388a4a438654ca963aed125195da1624cc4e2a3b45bc5522194509331510ea6932a516e52c963a2dcb11124aa95e6cd)
(br 77
(br 128
(k 5 8 0x22292a944ca721334b40d1d4264abd24a49499578994957ad5)
(br 142
(k 6 9 0x142d52945297b411aa528b7448d5508b786a64309428da23091128c8a986972ed0995b94a247034257b25)
(k 7 11 0x10d262ed1430921a454ed98b54455aa76931455095ec943b6625c88d2661b111da2659a10ea10f644a65aa1f492cc43889998b357a24a455422bc992a61ad513192af47889986b347f99a5c89998bb4eb39081234996689976911454ed11557c945796e4cc35aa355194346a8ed9c8a094715eed98a127d929444b53992a5d7a91)))
(br 92
(k 6 9 0x233332068cc250d08ec0519999f640c359e69784af4999f647447512f384b34529612229cc6522584a3a728ea24eaed)
(k 7 15 0x294f30ff5ec045291560876a94cf21214d0944e4abd48819a5e982732be62496271519a4957b097985ebfc92c260361122354cd495e680a245e87faf6024cc5ec248aabc8ac4de7190b12661a21a305128cc4c2028ea26667dbfc8687d22b138cabdaa09ca363244abc2be2a0ef1579ac59aa1)))))
(br 125
(br 121
(br 153
(k 6 9 0x5e9ab191250959ac9d7a2952d2422948d8dcd452c959b0905895ecd50844a642be7aa7a32bd060c9e424069aa54a8bd0dea514a58b344d4a584c9c528713dabc51509b3884d352911b35a7a1d5b15)
(k 7 12 0x272b92bc66c56464245c8455425cd259a8710eaf8d8f919b091424d55b1589d6c5c8b98c8738aa12086ad14a7715b2d14ac114b1912515b1558841ab4b92557a52c264e30466be44959b09056c9e1260c5627470fd354b112a5caf4a5938d52944aab69aaf6266b))
(br 86
(br 153
(k 7 12 0x808cd848a0a96324a484c9c52abc17b7155420c755ec069aff1fe74a362034fa6a1e2b832121f2cd4250e1625ec545662a9ac264e3044e66b1524a9abe62622a7ca34595f2bd7f98c4569e1da9ac64294ed4d68b155782958315938f91472eaf4345414394f11a8911e9aa5848f94050929a469016ac55fe7b1da3e59a1714e68b155791593814b01a6a7a0c1a6dbeaa1ab01a7c55ff23)
(br 143
(k 6 10 0x2c418e267faf49c8ba91a1ca0a5244476d053512e7cca5234383d97489c8d7a410a566915849397fd7c1128adad2343891bfcf683)
(k 7 12 0x3dc564e2731b4b6822bd1b0cd4250e939278998c939ee6a11543c252726b130f6af9490344c44ca51da86a2a7e8bd0e4110eaf91d6c9383da0d1a49c44e4ac1227150cd41a27235886f2267fa12752272511392be449e127fa26c111589c8c12283939ed7a1dc9199ca69ec496ea919bd4b47)))
(br 128
(k 7 11 0x15efd12d888d16083fd2ac1a6847d32a6a54b97ea94266957fb54565190fd4964ea52bc3da3214a3d9ac7e9d683091338aa468fa32ff4a86aa1292cdca0a6a3a52523e8f270e71f1194c68e8fc8d364d45d4af91bf572bd)
(br 72
(k 6 9 0x58c34868b18a9f2cd0a94d92a455a25cbb42862a152e925622112918f7472c61ad521a435aa23f230a34792860c55091154268f254348d891d1e4b194a972bd)
(k 7 12 0x76ccc54891c7d7a9b0669ed7a2bd82950b12659ad11296a909355821a2cd58866ac425612c14c8669234d9ed7a226c117a4c51152889a127d262a560a543f4d53ea84434ed888a57e91548d316a90d21afd227250f6e95ea6c3b622b93ad1c4e99a22ac1142af3351a10ea126c5088744a46cd305aa3f44dbb4439fe4db543456222b3343932cd41848daa355fe57a844c46692398b55529b2e4eb39)))))
(br 141
(br 86
(br 103
(k 7 10 0x9abb52522a7ed04378fd529a21faa592d247c949379a2182f99292545667130a49bdfa1bdf2434a521ab19291399b3440ca4bf68224481a864a50c3a50e92bf4f92864dc35da2947b68c74495352969224a52d64aa9f63a19c529da7d8182c4b67d0fa89a343da44609422861a8726e2a294aa9c45551eb12859b09)
(br 153
(k 6 10 0x4744551d4d4c659497132464a5da52466d55f22af4915f9cc7c1637130692a101f6e6bdcfe4657e73558abfc3ccba0c63da35120ea3d90e37a959b09)
(br 143
(k 7 11 0x1130917c982ff0638ac247f9133fc91335f260ac4899fe849254244dbb5f260af41ff4144446bb486424ed7c9120bb274e4899fe56541226131560a1c4d8672585d2250ea51252823a9597cbb64e4942369a88a8315848ed21276d0dfe7b)
(k 6 9 0x89c551d19a8ebf4f91157cb447ea1a2be4e40cf911b0d8ebb4aa87c8b150d666a8189ad559a2444592243ac4589225091d3e4ed3e91326ca4a1a87155438de2faca362a26e43c5432b354b09))))
(br 121
(k 6 11 0xfabd2123f509669254245ea0c66a664e304cf8983399b3308966a4d5e951092bdfa0b13bc5484b3c8966a843f4bd0ca44b3612b9127818f916252c259ad1)
(br 142
(k 7 11 0x28421a769d4f62127552ae44cc6b1fa84a1b5b40d4219b094cc86a62ed5ca240cacd0caed212bd212a55ccf46a94a5e8fd4354113186bb44357a2e54b09ad90949476aa59e9b099234cf8193a4c449933151424491b093e59a206512069933d4ad1)
(br 156
(k 6 9 0x89936d52f44c5361d572ed0bd669aa0faa691966a862a0ca3aae5daff1da0e2bd929420990fab18ab35a2f91363364a0a92be4e25ebd98a6c3aae5db0d)
(k 7 11 0xaf162cd2f43e59ad1076c2582285f226cf61ecf986c7c2544c962948f67cb36127fccc8c8a1345f2848890994dbe61a3351109b5e99b151279289b21e62ed22a2e51976bfc66942335a2f90754545cc0ddb091099aa228a893bb64619a9b7cc36aa91)))))
(br 121
(k 7 11 0xa09a2cd125345f3131723362a1035cd3c81b463a206668a18ad3e1212966c2626099b054a66c551144e966b0a53345059a57ab62a24b2733e22334d12e4d648c688e956ccc99c0d1919a12d80a831d3355b1523a8a99a47456c54cd15a5ca1e5f09ad9ec476022b54f8a91524acd848af15b1d106cd918d51f2cd12a56c56268b)
(br 129
(br 77
(k 7 12 0x2951544d2712f29474a097a475a22731d76c8c3b4d1468769314cc8cf63b4d523466a65121948d5288e99cd114a0a30d91a62eda88ad3547b11a2ddda6aa244c5daa53c817b2386bb452b453a2f55b16e8904061a989457b15222a584d1c4463a7e8674257a6b)
(k 7 12 0x44c7f89989d1c4455a66b3c455821829117ab99c8bd17b1949e028e8b913a1db112271560a445cc06966b076ab731434ea17b27418488ea3588cb353abd24e7fa12c1aa8a6a944657b09808ed15b1ad4b1d0b78eb35a211d7697b3324f5b127ada4c3a94a4657a6b5c83aa9b270a6c264e475157fccc438cd93d6c25f0d282929f6124750966b3d5a7b))
(br 77
(k 7 11 0x132a52f445932d514a52e5a578ad4587d1aa5ec7ca14cc542b51a21daa5e99e22a8d13ab7458679d4274a2bd928b751c5e8bda3c8c8933d330d08b8a90d888a09322dda2cd1a267ab4a0af6722b42893abd92be41d2756688d144832457a26b1522a7caf497a4a1d66a88b3c88a955b09)
(k 7 11 0x60a54b93449497a678d1495f2ad19a6aa1a9499e5e906282454d1948af7cb344499e60b54bd9ca3a6b034562cd3562a4484c47d9cb35f25286ac55823e438c547c98291ca494a34a50f9428a5296f97885c539b5ccc4d541b5852d06971f8aa1d5a8b)))))))
(br 103
(br 96
(br 137
(k 7 11 0x2f4ed3543e57a34440d3aad769036a9ec1a2ed35522444bd17a4a94315355e621c7ca22768f69d2225ea3d5b4b0ad96a4a6a8951aaa1344ad8ac2c508d5032c954e41d42449a2ed488bd3547c92a50c55e60ed1d94a7f26a272f99285ed64a54d62a3e4af9d3352f5da870962d935444ed31a3d5b1b)
(br 132
(k 7 11 0xbd3b435d4c9d122509a24955b29296939275e9277e8a12b62af308ab456a4948a8489cc839aa4ad15e830cb447c552556c2c1cd4a2d4234e6a56887e9cd2740c285da5ec55222f4b5344a17988f58c50aaa4960623c650b27d2be979559f8ee2a871553e89282ea1c918ad6448cd4a5a4c9d5b1b)
(k 6 10 0xd51ad03155769a215a455a2f915afda49331b115858d540c23cf38a9ab0b029c56c63f49941ce71b4a88ac2c4f9e71b688f312a6883b1fb4956c6e4ea5)))
(br 94
(br 77
(br 141
(k 7 11 0xe922698c94ed19a76939928a0a55257e876cc4d1273257c8d184876a324e64a7d3451e911253469224af926a9295176c362643612ad22a6688a9bdf24c454ce691c95fa1d2cd1a2748a53e9ce12f30fd568379d5d20e6e9849311fb4115737a464a213253e5a31d)
(k 7 13 0xf91d24895b0913276a4a4e5257c8e9496132720e8a91d1016ac567e25a8ca3b0107e937356026fa08354df014c88ebe5a2551a29d9382062b2f4fc3a5024e8689cc68d951f2784bcc8a8494d189a6278a034b9681f5ab159f89aba4abc96130b))
(br 133
(k 7 10 0xa511b529f49ac248a89978879c562611b98c5492a0e2069f0d26219e9e10683cb6c6f11231966a5446e4a23e2a46d6378a261378090725080d5ce6494e941cd6121e27d09d43923351e2274f1418749a51ea58eb4410a6543847a466a23d4a21c529943c9d2a590e8f848d50fa84a3e26ad)
(br 141
(k 7 10 0x44c7ea948ca1a3b60ecd2c68e92779c243e8cd21e6a2c68520e879183ec25e6a7098bcd4a1847e9f2f3668cd2831319a89c65229511d9288ac9df223b03528f30fa9189842a4e24457e6af326f1d39a3c8e9f612d11f2948fda08a5a483446f47a44a09a2a58e892ac4d106547a948f9d286a1c42a4612214a524492865435da4886f21b3558a1c2450e0fab11f2929da912da3e26ad)
(k 7 9 0x15a4064b0919a49c9fb3493c052a42491c75a26b23a21a8ca559a24ad121aad849ec569a28ca3a254d15288aa559a11d3eb44ad24e8f84bcc476063e493a7256c35090914a9a256d6cf6212a70f979a543e8d6425e6d11f2849aa3e50947ab69713))))
(br 90
(br 102
(k 6 9 0x872346944c6c858f943486cf47c9db078d9413e5e6952368588b42c84a1a83c6e3a204d546c5893540c25e6a110d1d6362370d6a9f2ad)
(br 82
(k 5 7 0x4248aa130b25a23e12f34044589d3c49ba3e160fe1cd1e35a242e931459f6371d)
(br 132
(k 7 9 0xad15a3590d21d17030d13e927478a723d162068aa4e81135689ccd6f323a1e68ecdda20d32511f1156c2c1ccb2798929f42926541d0f1d5087c9f4f324e1f4448fa93234e71d688127157cb4427b1d68c44889424fa1d5b1b)
(k 7 11 0x40c83889868f943507509411f254a8454a7a29e1b1156c6c4450d13a478e29f21a6a86747aa55a27f373c5a30b21a798f306541e371d5091d68888a3d0b0a17c911868f95051154c6d5a50483a7296c2cd52828ec6c46daa46e3b0d0568eb2d35696858d11d63711115a58f32b4569a315434889a31d8dbe4fb13))))
(br 102
(k 7 11 0xfa8ca1b1b21a8486ac652524a8cce4929aa9cc36162324664a918d9231413e8cb2579a6c8584e89cc55254089b465ab0b4188108b4788f8d9aa28294c24a7a2d031579a8440dfa7c865849154248390d93a13134d85913592c250d859231f2869bc338fd3e4de910de850b27ea124d5f242491a6aa786a1c2c9420ba7d214b64d4f94343ea2e5937a3e36ad)
(br 137
(k 6 10 0x23ca590b47c24859369d1f31b1d23e9a2109a5a162ca3c7c9099a9a23e4a50917ccd4b31b56c543e93626c4bc43cd61292c6d5b0d16346cfa4e9112171510388a2a595689b46e1ad5)
(k 7 9 0xfa3f5e61f4fd43636d510b8a9fa22a7ebcd361e68f07d4fc6da2a50a1344929a23e4a5a4ab63624a56bf50d0ad8a89913b257ebcd372704fb46161f5e627e368693529c9b1254d9278cbcdfa3cc11e9f92c2c14247c54ba4f91549c456b29aa1c9b86c6d5b09))))))
(br 91
(br 104
(br 102
(br 121
(k 5 7 0x42c92c0c253452be8fcd626f92528d9254dd2916a296ab1b348449cca3a6e0709)
(br 133
(k 7 10 0xb529420d4a7308352bc4b924a14b2d14b557681ac7da0a04aaa5a1ac891f682738a88ea95e29908352885295358c841cd612294652064a032bc506a58e84c9223e9cc3ea062abd04c5e2859aa4a4963a20c911d28108148994266aa9c9f62b29)
(k 7 11 0x10635d549c8a0a6549b19f51f15512345132a6cb5f228a92a2b390a73995f559495b2622ca9c5aa466b8ec1c286498d73511b294f8892aa8d8ec2476a528ea12267454a42f529a293355e3af126a455459c88d2d4989963b1b7cc4c2654e495194552222d1326e8e22c1ec8953844d0d31425271b08d11a8998a6e3b03)))
(br 94
(k 7 11 0x4750742479899c745c9e2913d879c25371304194f133d9154742963a8ad1c84a7ea74dc0c8aa3a4754e122ed26289c551d8393107d8ac743ce4a1f62a2725acc5431f63b137c9150918ad8c7c853cc66af316b1d84c6c26c8da0e2a32852a0c9ca6de2455293c62606b9a8912164a2462a7314a60a5a92a2a81848a50969f62b291315544dd9e2b1b1153d832a0d4af18e848cd4a5215730b)
(br 118
(k 6 11 0x2e41231326e525cc0d0b04a4fb075781f36342ce6911729f28a8a91a42ce6620caf926626515152648d2963b1b)
(k 7 10 0xfb0346c8da1624626992167883e9551f507098dd348d8a1a061bc9b85bc44dc6d3226c85cdc4dae427b11b795281c6de71d2260fb1b236af0fa14d3ec5637094fa02206f10fa26d1a2346944c6c81884a244d889a93153ebe636638e828a7d88cb51b14b96835d2d2539a37090fa4d89b9b835a94f98dc75e6b5))))
(br 92
(br 106
(k 6 9 0x4cd0d0f68ea661371d76c0c474fa23a6b998fd4344294244c754e3f5111131d14d44cd448912a909b489130d76c6c3a837c7425c6b5ec0666089549d5db0b)
(br 94
(k 7 11 0x14e811fa9111d435224d853a048d9363b61691a2846c7598a1a771bd0b0704e626771da37a6d220f2a09032273328299c6de242e131d21701429ec425021f4809bd0aa523e998ca2128121536212f335884a5a7d08584a6c3c9193e909429ae1697)
(k 7 12 0x2944f88da166521689cd52246d0b4d4893abb44490a11b4d5fa1e6e98eccd4104bcd5e709408811fa91236853cd624350b1d34123b3320e3793528c24ea1f48910346d0b32a441dca232a0e449d5dacd)))
(br 77
(br 94
(br 141
(k 7 10 0x9cbb498be4539e6514cd1db319c92319089d54a29f2f347682103410e6918c8ed3e4289da47c677cce45a8b57cc7428a127cbcc42ce66aa46627d0992459a3e62624a5a95f451f313043a995b29e5e0a35385cc6722d492a1283a049111a10d6b313c63b0d)
(k 7 11 0xada620e30d8ad5c4a61a4343ec268e2128fc944e63ea3c35234b11d4967e55e261f53f919018fbcc1aa7d8a88ea4a1f65aa50811aa40c94fa102af4b61b15ab82062a84c94969e30d3a46a82bcfb154264a4b61a91a58b54344c4fa4c61b1511d74c267f0b1319b91944c3560286c749f8cf310fa748511ee1b09a393f1018a93191944809ed4e45439cc498a3a84a5c98a1a13331436ea4fd477499e1703))
(br 102
(br 121
(k 6 8 0x1027d1ad1f2063e42891a898d852bf4f932cc4a293781c944a67e849572521ad033f8593f48e06e9)
(br 133
(k 6 14 0x58a0d1d1e26a94a589642c8ed22ad53e87d1e207da6a6a514e9aa8b166323549f9dc6aa3a59205d21aa58a2c6aa3ab5869d44896221a91458b12c90d28292ba503291e22064a25292a05d24761a99)
(k 7 10 0x4a44c9ab1d86d5c868ed3e4789354a65b0d48d2c225fa214a2995f24d632294990b2839f291aa854ddaf99c8358751646398a263a1f2912646a87b9a8997cce448856d12b53a8a74cc761b1b08d122995384ca9e3a46432a53312429189d94ba48496a409aa14562144b54cc368f03)))
(k 7 14 0x16348a73314748e8b52c491226624e6323b542ff16a2863b0d0a18a88b2d4ed7f8b12d4ed1152bd6a76dc6621daa12d63a03ac85014c4fa5111d78a24528e95a9621454277272989d2296028e8b5789669a22d31476530b086ad4ed9c9230f7470ea94c2e3b0323a988918a83b5433121a504ed50c54ea40ca5236a5a1a78cc44368e8ec56be22b0d1f491a16a12765313)))
(br 80
(k 6 11 0x2d48dbf40ef1346d0b48bb443636859153048dc350b0c14ea1a1832985a462614e5a9db1b42ca58a4ce51d466361ac46d3f3a9de167d13329ced8d8ed85a45fe1ec8cc6c40c2d5ed5)
(k 7 12 0x3d860a0e7ca0cf38daf441b544e8f35a8262f33ec6d7b090a9266361da216aa869d269155989f57a1131b20ebd8ea02ff1163fe3644c92bb53a3a50d21a435131b6aa4457d29458bd3d88690d7ca2c5e9eeae4369622c4a516910f71d81889263073e50d11a4a43ea1a51588712c638a157a20e7d43533551f244e1a4646a9f30daa907466c691071264918685a98c9944c7636cd)))))
(br 102
(br 121
(br 124
(k 5 7 0x236a291331116264814d9f61f68d9cc8f98a54ad)
(br 126
(k 5 7 0x7dc9c26e4e0e240d15f7152b62e5f7171124f4ad081ad9414aa2666194ad255271b)
(k 7 11 0x26a9294b1724a2249b90c2c4094a8ec1c9494b4791d4a5021948110253daaa12b450852a54ca409aa8317a32931495aa495029b8585297a40c9c2b54a5e89540d14254651024aa24ad998a0a55271b7dc5493a5a2864a49c1854b3347893a6c92a630ba98951024aa86521338ea6b5b2557214a892b4569a44092652a54284ada4a3a948930f644a04a59e8a5988ad16a5091a899ad6e3709)))
(br 133
(br 86
(k 4 5 0x834fc743db5434506a5)
(br 65
(k 7 8 0x204454b240ac435562494e940af4234769d5122f54a950e99a894a062a4556211a40c547b6aa848a92a19432c55620a23da7491925839254e62a815e8e926e8dc947893b4d21c3c4d22ab2540af54ad1)
(k 7 11 0x4ca84b93444ca242643b60e8d5088b04ba1b445944c7406383ae4d13e941286e9455129f09944828c1eaa225724d5151153ed55a20f6b91624553240b44768d14ca267224a98c6cf110227d12b92863a6b0b99889986898c55aa1153b4fab11f63a56a76a349911a3eaf43eced8c85ebb6622526aa0535869d67224a81102bd10d3aa645093946e6246d3f74a363a9b)))
(br 125
(k 6 10 0x1f21d646b11fe7c8813d8f923325102fd91af44088174834d34e968a9486a2a2248aa05da7c87ea2aa146932099c6543350408cb6b8aa46b14188148cb93ace41a45168832b454aad)
(br 141
(br 86
(k 5 7 0x68a4c499d4998d12aa7114526f90f68aa1ad50c214526a5)
(br 142
(k 7 11 0x16446932a70653da0eb90f60b2a72660ea124a56ced2d48b27e6a27c998e9ada045a91a93848a127aa72ca2491912408ed3d8993588d2654e9b132528a52c89d294b514b557c8bd0895aa4c5a88f32a9612d1)
(k 7 11 0xbd2462c4bd8a9444a9a2f90a73457a7b06b1d52a14d849ada2a50751f489299073e47ea2a7ccd509418a51da4ca24d63f47b16a4ac1c895c845e5a8cbb52926aaac248a9554186b4a94526f153ebe5a29f0a7286323b5193d8ed44919232a18aa1a1158bac429e2ebd1d23462b290464fab15e8b9408589f44ca2481195a2ed83889434154899f62a1267d5ab45f339)))
(k 7 11 0x2647fc5445a95071124a9a256be40eb353b47ca0537530d54583aa6486af53723139474ad8a83b536752b51d8391d2b41f5366895b397c98c3e67245a4c749aa17a52ba52535475a3929132ff2529ac3468be67208d539a2591326aa6d338e8f929486b555a7b)))))
(br 94
(br 133
(br 146
(k 7 11 0x9cb0414732c25154054a4550940582952021949ca2a810a584a75064e40651a696a580c251d47b443f90e418a530418e271547ab40c28125a4b69654e72ed83931514a2a3b1b9186aa8b233b428a120f451a2a062a9b)
(br 58
(k 6 8 0x14b22a80a32a520e8a9158c92d80b043c4f63b60eb910930a2a789153c51ead06a9f5e24d47dc8ced3d8f120286ad496bb60e4345a9c42d4ed86ce4ad246409315ab562a9b)
(k 7 10 0x2b4951da8a9016094a8f0f69b079206ea3c53974a0c20e9b96a26464f1a286895ac184856bc4918f152b463a0654d9ec8088f2b612c1232a5be9244a94f4649b10946d4a60b44e64050d26b09a5868cd4d52d6721ec56a95e351)))
(br 125
(br 138
(k 6 11 0x234811229b0839ea327ea4a13f3d2471960a544091e48c9114599a7e36d121a2951e409ff011fe0bb251d51ead28a4d94e26d0223256ccd1ef3)
(k 7 13 0x246a71194fa024949aa471979ccc3f468a7d019188cccde603dd5652929311ee1b1b23645d13608d12b54a799011a24dbe64613151646496b30d1db133dcb4c36f2267e83f52591c666684d748d90e45c488eb1b494d621325b5868a7c86ab5013d9012268dc25e74b0871ed5a0ea8f2184d60279c2491c66661f291a32d11fa50632434fd918f7551824954a918b93dc04d727))
(br 141
(br 124
(k 7 9 0x4750d1f476898c8c769f64a48ced86a6c98aaa09f35d2c3f682f183955262f34da547891e08f8ab04f13f860c54f153ab498aaa9194a44d317695513a48ce64a44d451f55514a8f8a88f48c515552ca963ad1)
(br 82
(k 5 7 0x11d3cc8a8f3848fe23278a7cd69524a8aa3a47612d108f8a88ab04f1184fead)
(k 7 11 0x123102ed1e29523ab52b21f48176898bb5337fc542063b251fe267314752591861205da750ad768b92b5fa1db452d4849da750ad2633976c960e1da9b14f191234dc943fcfa1d51ead21292b462a510ca3592526a8ac25a22728accc7f5685123a9c9ac3b4ca7f4d8f315a4c5e725539ec1a2818a81033992a2ad124a8aab5da15b1515aed7f879a9c1cd3e79a54ad7e893a2aad14e56bce12c1)))
(k 7 12 0x4a9d411ec143ab4345225ad231a2f99ca3a4754b319ac1fe510a2630ff3e8a27521ad521b258a909246f1125a5c560e21a504d18ace493c95f29b0ad76a2a09b3e9d5e226ce9344b92b61224a9b1e28aab61a27292a6c78b4478ab5f27b0f94551e13a6a90945696a72e4f644c0fad51ccb58a84e8b547d1df327127809fa0fad58ac8d36f3))))
(br 96
(br 106
(k 6 10 0x115172ed23213f3d14f197ec6c12b3d8d9278c81f68a98c5d2780bcc0d73144d425ca02768952e69e4b450a2ca2a9a8a9f6330b)
(br 118
(k 7 12 0x1a265204b9a5a4e3fc8f204d18aa44455163fcf6ad081419253a4a12e5224f9a221294d54949fa848e94fcd489a4af93455b1b07497281488e92e672295a21455062ad12355a0eab94fbeca3a72235425c8a56890911f154955b0b)
(br 126
(k 6 10 0x99ade954f93329de60954f9e6569fc6b938a513e4f5e69514aad8ac6c20479a652a1e6952051a45c849e69507547ab54afb)
(k 7 12 0x29afb42d1e3e636a514a3e95a10b4f95a1cde63ee4f0940411af327d2a5c89f6888d56c4446da2f996ad4509621f27327a814f8205e6954690b08ba0c35a7e3627c84a0df60fa4cd1e160837da04399071b79a5442c40beca6c6d06478fb42d1b29b013eb454a1f6f908f2848b9a8ff23d2a3ec8f7ca34254d10b268d05f621d0b1fe3613348d167d282a6bedfe46ca6a2e164eafb08f0b47a955b15))))
(k 7 12 0x101273151128095a103154fc444e5f62b63628b1513a568a4a6ea6c54fb1b4fbe42168d93e7d8aac43c62a8588ba9b158d91149602a528a78852cdc9cbc61641c1762b0907d3187d1662ef920e0d67d7ca7c22a59a686b0b28f8ba96371d08095a41d3f111078d8f127e171d5a89cc649cc448da730b0b18d92b077689f22e799368114e4d95a32856a3251194fa19479c649b509edaab9)))))))
(br 77
(br 99
(br 137
(br 86
(br 103
(k 6 8 0x494928794cc35151224bda221a993ee232d2222b315979110fa45542455d32fa7897b261b091f24561212f8aa4af99c935444566132f4ee1b1b)
(br 82
(k 7 10 0x324bd24e4b525a98a10b2d197a1c7ca133b25eb78f94563e424f1454fe3314185821d43257c92f495e21f649c4bcb4b28725a9988d94446c615d923c5251f71122aadcbd0f4f1e2454f997843c548fbc64a4b62323)
(br 124
(k 6 8 0x2728dc742b8fe22cfb4287fce52f3ac345b91a2130d43cd44c88b2bc9ac6c5e9332f3884d6132f142a0c6d0f1510e4c8d1504f13a91549e5e264ff25)
(k 7 12 0x47418e3a751099aa221e28b1d2d18ea34a0a1292b24a0a12bd0994bc446964465f2d13292c3e1a222979d31d0a2c451a6497a4f52f4cc34748fa4cb54435924cc95e3231aa3a91a3c492c2c929617d9c57a3ec5b9fe4bcd5919c448e824b468a1a8b9cc2d321c4a10fb388d5509a3350ce97c8c4ca8222d426892d22daa22e5e132a1143418dbfd0f15))))
(br 94
(k 7 10 0xfb086b25f6326121f2c920440992a592a3c64915436363244893164abe4a992820833ec5442c35324c515848f915f15193090718ab3495a3a649ae4ab71234891b4b66246c3ea1aaf8a87d78b5478a824ca124944b4d4ff24a84ade625449d4bc9693ab79199ee9)
(br 106
(k 6 9 0x22a33e1a75040943159c9928725a4b51d7491533c8a99f210933285164cc61a99043512c9274a5458649430d14a50c54fab710d4c8f14364610222d1a1aceaa1142748469434786a662aaf)
(k 7 11 0xa3c4467b2532a92e47d952578973247c9f5095ba7419e92a048d24a54b251e25267a044d55e8d7487ca4c4762ae9246a09238ec9421b2392b242561a4b4511271b8a9d2a94c9094547489d948d18e9d4848d18e909346528d21a4c612c907d3467297a52f91a2849d28691d48e4a7c9554b43ed041f6825111274a362a995bb348d91e4551d4c88e8d1669d41e63a66a656ea5))))
(br 129
(br 91
(br 102
(k 7 10 0x3f44895b152624c5fa8a9d286a64266a24e84cc36164a4d53249191254e628ea6527251153e9725052144921455d20cb510fb1b2428aa167323a474f2244c98da2662ed23a9291d4948ea3692cc5da133257491b8ab44569121d4c9988ad528689d285d1c4cab62b09)
(k 6 10 0x246425252654b1d13b5293292bf492b543993d495122e4a512b4754a8998bb44ca1215b4d09964cc5db0d0d127690bb5fe22a5cbb492af6624951524a98cee12e9))
(br 86
(br 82
(k 6 9 0x68a230919c4f62250c6d2f0ce202849fdf69521288a3a9292f21c7ba789ea64ed27afb27725919e42326723c51a09e212f3ca1d42145a2cd)
(br 145
(k 7 11 0x993a43eea24e8672752a434515fa6aa4afb3c81fe4ac921a78b559a29e3cdd4218ff51275d27b23a4c91d338335927521cbd24e668798ea64ff2f0869e4953a5da68895336160f27b264545da4762250a1cff1b)
(k 7 10 0x4bc88a02849114061a952ce3ee9e1a54547480c261a7921a9392784ba46aa6a3c592cd216648fb3b497c35aa212299ed2a0fb3b64ed52f5d24ed2f43a5c6683b50eff8d8889db374bc4052abd2361315)))
(br 92
(k 6 9 0x84c349894aed087689478687921c98a544391ea576c446697a2121d6233121a131aaa8a7588c8ddae90ce48d015e901529290cf112529ac3c4399a2628752c75dafd)
(br 84
(k 7 11 0x1118ea948daf4436363450d88bb453ca1978ed3ed3a14ac98dbf41930d769f6d504c6228da661a46d1176833a9498a36997e876c3488bedaa9508dbf5323ed0d5e8fb6a890d045e8ea6a8f42730d42886d54ea5176ba48aa1a24c20c518aa1a998d8146629922a91beced0c93e9f676c6dfa4850d45428b238ca1abd0518abb5d23a42661a5062afb12174bb5aacd)
(k 6 9 0x84cc519404326628cc6c84aa23266225484a660325028b3495a09e20a2cd8c8338ca89256620ca8725602fd)))))
(br 125
(br 145
(k 7 14 0x3a4d59fab23569ecd1d3211fa748af2a53229515568cd1525eba4748c92959aad2185495a8708abf50e908fd6690cce0657ea552115a455aa435facd15221c995697ae9066bf4e9355525c8872655a5e96c2e4a92f4790a988a54e917acd7ed8ca76b07e9aacd3a4863f4668d52f5d2a91fa74ae466abce67b03b5923252a74aa4b90ea4c92743ab4fe2b2cd2621525f66cdd9f1b)
(k 7 11 0x769fa46d9ab925a8aa367491b668e933672ad0f2444d50a59584c8cea580bf52a22a84af425685aa62ad522afd668409154caa4b9212bd748ed10119d2a17b1f66bf419ccd54b54769aa425195eba6c6730994443b4c966bf44657ae908dcc52a44515749194351566b55524651119b0914f5ed2a7499b1522a192cd7cc6c66a123e64e338cd8dd8d5a83))
(br 102
(k 7 12 0x1153b64a9915ed513264ab4648ce5083ebb4c9579314352509998952ed6a9254c498cb468bc492c243e9229285ea4662265a315095d35a25343469aa58c9390512c8ed2e484b447d3ad3663635b9cc2663626476aa5aa494d124a689f4a6a5222533314356e93087abcad92886a642862b253b5aa283194348ab45255b892a327d5544ca8498bb492c363723)
(k 7 12 0x2b5e280a4ad52621cd2392bb41253d91aad354b7266470d14a769aa3b5724057a4e486a2a92876a36ffa5c8d5a8711b445154954a2a452926b7769253b448d32af2a5ab2112357898bb50d152938d8ed1525cc362256886a6457c948d9234ecaf90bb5aa95)))))
(br 103
(br 141
(br 57
(br 92
(k 7 10 0x3443a5aa66bec74bb4429aa528e9424ed344eb1d0769d4d51f676a95d24a99a9f0bd7e87ebedaa44c9512a3aba44ee26d5768051aacd5fafb1357ebb59a91089a7a74c257a6a824c47dbe6b096682af3566bec9e88166c25faf3)
(k 7 11 0x27af3021251408def3152c920c4c262fd3e5e63ecf943592951578e852c2d3e23a92c2c93aae4953d4d6df0979ba49789faf92f4dc6493e79d7c6e3ecf92630908f64c3519064cc5f6ed0994f90979cdede58c92a1a24a98d4df6c91d2455f684bceaecd))
(k 7 14 0x1fa6acc46a932cd0fd455aa3246aa4a7d22aa166bcc49c852c9523c92a0a57e8e96abeced212a4a4c3edaa4261a435db135c88ea4ae91154c52a0c228c25d2f3282769f2849413b509748ad86c4d7a1ab311fafb0e95e9aa222d54949ac555a2b47caf4a9b56722229aa5ead86c4c4257a11e7d24a84af427d233eab62a1444646d254f94964e8a9f4a97e925454fd6abcd627f))
(br 147
(k 7 10 0x354b5a72e91d26a932b1106bd2224cb24929da222ed4bab44c97a23c9d24a3fc355af924a889d24949aba57a5c8e91fc97a4a4bd2f0d56c248491522b112228cbf4669fb095889fa5b151d3011316696274c257a2e42b4d596af4588fd4453b2515a4057ad117a5c8b944c252e27b2d2029544c96ba49ea26295d3091a23a4bd27afd84ae4e6f3)
(k 7 11 0x3f4cd22ad51d26ac2c26486b559b2319a07d98c55aaf322a4be1222a84c0480ae4e612280b54ad859111095eba44465a84a7225b254e51ead8986aac46aae4335099aab45ea0c3a4d52b59a1114355a8094d73231114255a434b9212bd1edd2162536ac2c45509092bed318ab55621ab154257a354fd17a52913095cbce7e97)))
(br 91
(br 129
(br 102
(br 51
(br 134
(k 5 7 0xb11926a9446aa2442a6448962475325e8a9cc4b79273f64c944c97a5899309)
(k 7 14 0x2347b24b231a2a5065588b16a892a44d13d84cc5464c94d5449f4688d11f5232322899246a24ae424ed1375e84ad4a51324b2890f67d093ab88d9ba8ed13987ed05250bd44bb4ca22541264529332514a4c97ad1788bd1479ac24b09faed5ccc44851514590a2b47959479d91549492a267e484d1496465053b068a95153991347898512346aa444c6428ad1c6a915225da4ca4e5ee9))
(br 69
(br 133
(k 6 11 0x155a69ab194946894d35632929f43a91a5291b4954d288893453224499236891f4ae3cd253288ed35e33111949676ab9199fba490a62ae93726e994ee4b0d)
(br 83
(k 6 10 0x19252c8c78874a62f1919443243e9a28d91ca446868a6292bb4e9434a22c45bd4a5896446a44af3b0f158886a259263)
(k 7 12 0x354768ad3f652485aa7d22a94a8a32cc414532648916ac34ac8aec35aa21a74b543a8d594a3c869deb6431d22c88cbf50d0a32545486b5522224e927f0927f157991943486a25922251922ad113164aaf0da38f307d8a9d286cfc8e91579c6c8e90d488993b4d54751252cec92891989258aa1a3cc9174c8ede57)))
(br 57
(br 132
(k 7 13 0x4c5934b1932f10b98d1c4de4a112295a31b11d9e8bd324a58c91d3264b3b1a337a683a9194a69b47326623453152d474de2a47479cde0f6f1a247521465253a4496769ba52d1a6874a04713462a4ec8327cf33266357)
(br 78
(k 4 6 0x7d14a64a9c164913264a485d2ed)
(br 141
(k 7 10 0x3256713e799921314cc56c69342c8588e99367538dc1e325464d1a684f92264a9c3b4ea4f8574899293988f3122a71313456a15d22931a286c2e2b570c941ca592907768a0937489f4d18a95526ac94761a29468a649f4742b85742c6e9121a46b26636f)
(k 7 13 0x3c43e97274d048a8e99088acdcb998bb4d1089748869d299928b9768ed4752568864d2c295d2a6d1d2f21d4416a3f54d76cc43e9aae94348ab44749da6890e8e08398944c92941464a1f62a52a654e10d261a27d22a8ca4ae924b0d1353b5d20eae9164d11f69a2949992cc61679))))
(k 7 12 0x236910791d5729f162495225e9330d0f284846d645124c7d5be36b51098696a3b4b5218428fb290fa630b52e66274a1a21b313eced4f0716a6896f928b90d14296a3453246d22f198925122354db190db313e80cb313cad44c4992f6a725868b516a929256a9e49d74c8c3e9258688d1627d0e23ec256a1268f08a354da689f4408b56aba484a8e87c34f315))))
(br 116
(k 7 9 0x1452b4478f192ad45283acc51e4553194852c85feed24aad925426163b5254e90913b255aaf450525242ed24a0be7990ad6760a590a828b2568692b90ad4284a590bb5fe1e483a748a93a6722a13b29ada2e26d5)
(br 88
(k 6 8 0x5ac35071da5a892a12750e2b586a5c56847ab41d45b3ead62a0fb152949776b4422c56a5d1e45519227253e94225c3c8a264a268b13e64ad61ad5)
(br 60
(br 106
(k 7 10 0x5693d44a2cb527aed494458ad2e5da4443ac749dc056a8f2820892ccf52588a4218d3b809f4929015a894a3a18c5990d248ec95daa11134755a9293b44c89d1c97a8e9dc74c976897a7a9d9019fc756b0d)
(k 7 9 0x49c9428b1d808b519490a764a7d0ca8e8448fa731125a995db311254891a0ea9756884cd441d4d3ba23254e9232224764229c9398c1c92a9a534a3c44c626237da48ec4516895ac348a82e65f238e81d663112364f5317f87547c756a4548f2e410aa11f62a49485989cddad1))
(k 6 8 0x22a8ea948887d8ead49887350bb44744492f0d5a82656b3176b248a8ed0b198d431533b543264a6aa8e144649f54e20c910eab58a92ebd)))))
(br 121
(br 102
(br 135
(k 6 11 0x29a8925d071a2a549492bf42a67392c545053f8ea5a4565254c5b9291d10294c56e2e90b7ced1e4ee5226b095c94c504d13a94a4c4d17c9414c5fa282504b68f15a74ca62b5b)
(k 7 10 0x41d0b17294a17092121d28ac2e5242cfd10315a2a2c839454a48f4c4e98a88ac4e1249531263152422062ae985abc4fe6214157ab49aa8ad17c83ecc47c9314495b4128b257e9254553f135a48a53e66e19228a14a598dc6131b))
(k 6 9 0x25c899137ca0212f2584ad446e1225d62fd08d8da267492e21e8da2c87a5d5a23b0f0611ce3a27a73849f31b5ab4422a989ce36454f922b0f25c8488f46e2aaf89844d0b84abc5aa3a92c3dd2bd))
(br 137
(br 135
(br 94
(k 6 7 0xf922b2524a456b6af25c276729289d24b1f4b9314347d0a631d6d5ecd12d27646989294c45ad6d5e48d4158c78a752ee9)
(k 7 12 0x23ae90f18f9d2ad11d78ad49aa52ed03e63af15a88b25c92a747c92e25cf1adad61a3e496a5292c1ddac926a3a682282734c8e941d15949154348aba6e222a751397ca3a3c682991e28694f3b1324959329298f91d2075295d26778c7447a5315252538af4c8f92631d5ac36b64d49a94b3b193298c89abe44ee5a94c1ca3a532528e9da8294ba5dacd))
(br 141
(br 87
(k 5 9 0xcd15b150c75b22a9c9570b531d6e3a16a6697b3141c6696a2247d5ebe5926b1073a93293)
(br 51
(k 7 10 0xed1930d1e2a5064a15da3b5aa4e4f15a8b54e478b261b3107696a63af91d10aed68be45aa1a515413fca52b4476beb568c54648ad8a82b6998e9933126b158683c8a29490d4ccbc2d55a5051d16b35515a22d49986d7df2cd)
(k 7 12 0x66992930f96487c8514cb34488b2244b9afa1ad5106bd1aa2659a35492be53a2256a3e57ac953a3e37041af4b517a911da1656a5eb248e8c984b366208a7517a66a462b5721a538b511586b54868b13ea3e3e43a9630dad95b9e87d3451acd031d7df2c91b8ed1db091930d15b86b3468a1286c56ae8b)))
(br 87
(br 165
(k 7 11 0x444f91255e99a768669255ec54fa10d9cb365a4350721a769e33126286943156a9d41457a3c45ec55aa912524365a1a2718a925092c34e315a385f0d1948e95e9ee16ad17a3e509669aa355da17af91073e613471db0b92818cbd5ace45ac44a3c961ac9)
(k 7 8 0x74b34d50cd83cb41d59a4b57a4756a6abc423b073a59a23ca390278c1d7a5054707d5ec2dab1515a669da4951d2172d5a92911286cb6b63544b6770d426624ac4b5aa34532116d59486b075399f50d5ec2e2b57))
(k 6 10 0x7fad47fbb42e63ead076cb4c64247cd150d28909434ea1029d4b652cd19a869da24a5ac365a24acd2b43ead48fa530d84b24494244fa6895b1516a92c34e99680fb3192b2612bd))))
(br 102
(br 145
(k 6 10 0x3c4d11ab194344a51a234a535632a2ba44b61a8a90d0faa096ae99fa5c8ca4a34525aa9e241d2586abc98a2a49498b463216abd2661b1b24a0b9a6cc5e2344994541e6524ec95d30f)
(br 73
(k 6 9 0x1254c4346628699c8ca4a456aa7489998c3c868d19888d1d47d2366a9b42e4ead1a68369f4d1948769b532af)
(br 65
(k 7 11 0x10f076c943e9574eca22257b19a6c6c4fd5e4652524ae98784e5db250ed8f86d3ec650d15e244a5109b3af49939cc637532128a9a23c452a2b1b0fa76b563214a504ea5e9a24cbc4768afa9c6c465123e84ed1b1b76b566251468932f1355d363)
(k 7 11 0x9f1d62aaf0a541d150ed989451a3315062a91aaa721133164c6c3c69a3a5251e319528d13a62b0f0ed8f94d455a229a75354a50d1a6c7c7697a649aa7d8c876b54909e28aabc78c3c2f4998a9418c8a52f4c9266122247d0fa910fa8d2e51f76c6e6208d266422662aaf25698c3dd363))))
(k 7 10 0x4550d3b486b2488a1a8a9e2d521a76892bb48dc359221ac96a9cc29468ad432696d591892a1ab53b4132ff76b44399164b876a845c9155ac355ed53cc8456897869da1234595f15688b526278a2c788ed0a27d8aabc4a646976aac43c62a246f16a83aa533916b3f212bd4b8b524a769263b4b539b5441af55e474ed246425da54d2392af61ee9)))))
(br 121
(br 102
(br 132
(k 7 10 0x3265a4c51594c4c1035b1fe76485254b49a92a92ca68f0f09ec851d193254e9252853194921475733f1022052a12b4d3e6f60b949a8f6b081449f33b22aaa9d298d4cb7271493a531b888d2052a4c6164f53117a6491a2250335ad84f5358a89598d5c4d6635b1f622662242a0bed314acfd271b)
(br 138
(k 7 10 0x2342d4e2bd162a0885d3d3292ca41325ac3e8e54c24d6a4c9357dd8e4e8f0bd264b12ba16133311f225533410fab149c6c1267d988b5126997494726b0b16a3ed6c9fa4e919fd42d50713547e9ab413e8bd3564a2a68f1f224e6a717d84b4517da242d9f47da5494ba417c8a42e528e9396aa853281)
(k 6 10 0x13506a933311333f90c2c5a88192c3c51e4307046e8a7d988a0c6d5a2427d3ec8dcc52af9098d04fb24664c94ae131a09f5251354c67efb498949f44987f10295a3c961efd)))
(k 7 11 0x3f448602b507cc9e261f3252020637cc9e4a7908da4ef93eac56a2b52519492ac5fa465016ab2483a4646cd59891b7c91b0b5a3a3cd51415164a1c4d58ca062a3e493c05672366a9027d28240a02fb0e23f4f9456365c9ab314a9091239891b929238cbf40fb47479254c47d6a87d9c503155891d21e8dc9496a4b471134264e212898dcd41ab41969099a832d1453b563a2033f92a05d2bd))
(br 137
(br 94
(br 116
(k 5 7 0x811ec86a5a8ea6a8923a878713547b41cc420652849413fe5a2063a21f294b5db07)
(k 7 12 0x9c8e224476a24b564cc486be49c8e31510d48992991021f50964893b250f7688da4ec97c90b3b62a4c49103e96c769ce62c94cc941ec758a9239291b4aab4769121e3393e972236892367d928f122aa72d52538898a4ac94c925554789f55a0ad8aa648ac243e9932512544bb446871494eab547c1c918ff9889296b318692528e4c6160eb317f9f4ad11a5ac362ad5))
(br 100
(br 106
(k 6 10 0xa111193c34132509cc3db35277687d7881d5db272369dd5c929da7b86cc494a6296a422421f4b240c95e307)
(k 7 12 0x1251d43e64a8f0ea1d60e46ca5a7418d3a3e50725d273aa3e4a41c98921204fb254cbb41d4999890d7c858cc421f0d9193176a664a3b4265da750b131847bb5023b5332583b3424c4c449be64a459d4222751f66224a7d7c98d1e22444c3532b524a435113a88690d78c941ee1b119181d59b3913b86a6b1b495f219b552d42cc960ead))
(br 102
(br 106
(k 6 9 0x3dcc426ae9a7898a668e2b696252a113249902e9abc544992916b351323ad1e2a24a7b91c3494a429192d474994950251c40c75db07)
(k 7 12 0x476628a9f2754948a91b7cab41452976ba44a4f94984c52af911f293b60e2624c676ed0b5478675ca373520e8a9db2974a348a9f2102974564a51515494ed83ac494a1a282949293a91b8ecc415b1ba0a3a46e53150a25a9e222b53475418dbe5264547c83cd25395062a839d50241c94a1a43de3259188d9d292c3c839d5da99))
(k 5 8 0x2b4b115a0ad74c1d0d2d4408a94888ec1e3693bb5aab9))))
(br 125
(k 7 10 0x2b40eb1149962b508da4c86a656a5681630d93c94569331b7689d24e792c5fac91238d91b2b4a990625ca791bf52a3f56242c8da168374af42057a3b5320f9a9c6d921d2bd1fac9205062b47c9fa7521686a643a9154c88a9d66a1329515a769b69a15a750ea1455a997cc6d2646c64932ad17a2062a2f4c9868ad2822f632c98dbf646cd)
(br 102
(br 116
(k 6 9 0x4c5da7d26a76a3483a044c88d9a84cc55074084f97a4699c99769cc3b57a4249dbb51a1ed0740a0c266563da3693)
(k 7 11 0x14d4e45ec94435621070d49486ad4d15e8b53c509649c43c515126454e6ed988ed115769e3318388124c8ec8cc946e1a41cc921a8da4c4aa1b2324643c98c6c81a9bb64a9910d9192624c78a1b234c8f123648de30d64ab44c5193e84acc5324c56a929190fb252322064aa1099a9927318a892c544b8ad51e2b571ec2d499a9a470724b1b8692546490a8408d90a2a6741ec62345c9d47b12a998dcc5dad5))
(k 7 10 0x3a474a4c1268f8aac456891c8448d392a4738dbb5aab9092a65da2656a1e30d56876c6cf16a84cad449532ed12926646d59090d24aed0b586931485dad558b24494ed838e6418ad21a4c65a78c1cd59183b61a8348c4e5258aa3c76a4699098c94989f62ad55887d20458d0943e9a26a76d8e62730ed42525a9ac642498bb5258da0dd2bd))))))))
(br 121
(br 87
(br 69
(br 102
(k 7 13 0xd526406590d2cfe0cb2199a941f6c7354e24a43ed271b355450c98498682ad1078e88d2943d91e4a5d23887dcd529b0889a0a062a295fa22e2262a236366116a468b5225072e93d7ea0424cf2469c5f2c520e15a9593f7db1c9fa972915a52d3f83b562a45dfa31d2984a847c8639f2714692303c8ea47a0a5263a4d324246391f310a1194508cb471fd1f2152832c85073f5aa95)
(br 98
(br 137
(k 7 9 0x20f1d12931e9e262c92168d107b7a96962be44a7b3114ec18dc44234a9948ad8dbe4499f220c0d63a9ea4d0227a9aa5ac14c54a31d1b18eb7cd4f9091284b7b044894260c2e9f29469395049e95b4b14f3295b0b14baca52a394ba0c1dab15)
(br 116
(k 6 9 0x354a540420f2946832d154a14a6525285a6a8d15b456ac548aa36968a5c6d1a15a52c6e8b11032a24d22a4916a853ccb1541c894088a8e67922265528912051b31d1b1d)
(k 7 11 0x8ba1ef928a6ac549aa4a9693d515f21aa4693152d162b4b0ad2968a6090145414a8ad9e8afb539074ed3f15a3560f4b222408e260cf4764fd3b107309f7331fa889f31b11a1e46152cf441daa5282362ad5808ad7c91b41c53cc6234b29a1c889457c8565fa7ca231b31c50a3d4a405110e24ad07608859ccc798c551a4ad3d11a7ec05aa95)))
(br 106
(k 6 9 0xda4054a950ca48ca5227158ca8480848a8250c4ce98aab44387d28642464a17eb247e8a50fd9e9f63228b3d21e024648b898a36428cc052a08d89c548cbf542c1)
(br 99
(k 6 11 0x498acac4938aa541fc5f2164723c8d8a84c87d608c1464bb1550a944c90152913132e98e8593eca10fa7d9433352d4f10946a544751a4cba4504a14c92351c74cd51a52c4e2aad)
(k 7 11 0x254ad3a474c6c266959f474c6c32a854a1f48d4a446a7a46453cf46552c6d2a05d48e2674a341f49ac25134690b52c6d5b150ca5088da1d5a2348a8e7291598ac6d2afd0444f9a29f64a2528d87b29497a2c955a1f6ad039d151b5289756cf450ac5fac9)))))
(br 61
(br 102
(br 80
(k 7 9 0x4d45289ab54c24cc746a8d53fc94204c9928459a94b090c5949176a8629135b8dbf44c8fb44c40d6e360ca8ba1256cfa8d1029994840c2c13532524fa14aa3cc4c3710962193526ae926b3130d6c45d25a59fdab15)
(k 7 11 0x125133150a6484819eb54a514a908a58abec52c2414b09a5890b54a599c1c3e5f61f2fba8863a64d53a44c9aa24d3532612355d261a0ab4185078e84fa048d1d298a962a1531d204a57e88d41ca091a7d1023c8a246c5c204a52362afb7cb14235aa24c629ab178e88135411503173edfa1d4204ad2248dad88d29cd612b9))
(br 98
(br 116
(k 6 10 0xfa4c4c33341c2948985c9492a2e0fa3095239ccd278ec046a89abed4a52ca5c5c1f4814988152ccc4694afb2f8a592c542369652e2a14a4c51b4b4fe365351529e7d4964f11)
(br 137
(k 6 9 0x8bca49d1041b4a94e88d40d2d2714e7dc6c2768ab78fb15b258dbe48e8c17c88d949aa204bd35449be6823e4bd354a5928a0d2d1b53846a051b14f46ca5f715)
(k 7 11 0x49c1f26a94b278bbf411f33ad9f68dc5492a2e22e91cd449d3b254b60211ebd354a58ad2c52846cd48ba2a92a94c98090745c2968b157c856d149aa5b4f14f311125693b25888d524a50a9492a3a0daa58a9154764f01172939f6fd0da54c444793a6383fab6891f692ab636f9ac8a50c152bf452e2e2962af92364c545a5c467a87)))
(br 94
(k 7 10 0x4948acf484a7a479252133d7dab49a9fab924a26325849314648d224418ba3c9c62a216911352962b1b282d5569315cc4c42423ca740c768a05d3fa244ed1c8192892a034717225b0753a05aa2b48f236a79a84063a9d1034513a85c6d4ae9)
(k 7 10 0x2e44c94a4449920288a950e222257114cc55d2ad11b31d5a15a29d4b3d7eb047d9092c8c722284cd4f9109a59650e24ef98987dab491909b0a524ce8a8d8a514a7956cf5fac909987893c0445602e95684652743a43016491940448446c4e2a7ea858242ca2c1c574a9ad8576b70f839171f6171d266438a78e71d49dd227a8c9f440c5ca790c049ebf572d5))))
(br 73
(br 125
(k 7 10 0x54a26ad2228a9f2115a2c05114a91b3e5151154ac467a2942b68b15749110e24089aab636f9102a0c5626c5089be5094e840bf462be43e52a1f2950e2c540c568a294a0844a04717cb14504daad0e93e6423e6620892da644495af9a0a56360819abf572cd)
(br 133
(k 7 11 0x478aa5464ab4474808e98ea324e69e7d2d5aab9044ad622222958a9158989cc7446c5446d0f514e641c8d9c8a2c462a7d222b574b14266625c95a1f44ccc43eab43e96ac58a87d2428a915294ca9506a9f662b922430ab5d2cd)
(br 141
(k 7 11 0x3f452c552ac71fa6a92714a7cc4d5ac92e44fe42a08a0bf4296aa22683099e852933090f21e68245e5644be6621f35111e1b4f93ed055a45c1034144c25724c4a522a9894b0974b34294898e898a5498cf498881a0b35fa49d254c4a2a8298a545aa4a2b683130ada094911b318b8b0912815ab35f244d2b4f411a953a6622cf159ec5c9ea56a71159e8f989ad622c5)
(k 7 11 0x3f43e64ead22a24a957eb1c405921274a87d748aea9a7d16b1d90c04fd5cb541f3453562a3e493c044b64f1122220240d15f3154a828be47cc56264745452593c4499c1c4464b1574b1423e2a8b95a45517628991f45058a5cc5dfacd))))
(br 125
(br 102
(k 6 8 0x48ca54c47cc4c324a53f8ad15aa526a408a12054a9599c24294fe4d4bd2c4508ca57d1ea50ba284e28199c5429642276120baa2a062b0b)
(k 7 13 0x3f4ad18e4f91b2054a14a950c74aac5fac124e14b3d2c5fac92128a91589840c55624551356898a7a8d95992c24174c1a291e12d8e40c54b393b190818ac2d2a2328593346d4f350962c4ba4094b2574af45154a31c5297a40cac206b2894a852bf44694a28b3329d03154467a4445284ace6a5a2c55d22371124ef92527c97a2051b52c5626c5))
(br 133
(k 7 12 0x74af423731748e98ab146a88e9026a91d46ba58a08992ba57a3146aa845092a2264ae9669846a8a2b5462c745e8bd3154b25748a511d4094a3a51ac5226bd0a123502cd0a52358a50b562a15aa7b16227d15a649130619a88992ba57a14a9519252ab59b09)
(br 141
(k 7 11 0x6aac47caf4c91d22c4e9a48953a488b167a55e631708a9d2a5629131f2952c4e95e99325162528b14558264898a544eba57b0919a6094a3044957a953344552a2252b66b1466ab5f21315e87d60a5498a32b118a8acf45888d4f4facd7e8c10c14aaf45e98414d92a7a8ca557b1514256935204a54ab3613331fa0818aa94d560888a2b3d1f252c4c52ba58a11eb11124eba57aa7)
(br 149
(k 7 10 0x405113f5150c92f64f410812c489a2abd096a593c943e64e9f8bd3253f31e4a55e2e7f040c554a6497a628b16aa9c6497a6691711a5b9031562931474cd6a9013e5151ab2122ab1050a9602e91d2174812962acd1d8c5294629016a9453557a950952862ab11ab210a52f4d580ba4142618ab349733)
(k 7 10 0x41c18af913d3a5216ac04c33320e0d574af474b161ea70a5255fa324c756839a6695095308c13984a9ce9ae95e8ad2842f48199a559b090fe49e4a3346683ec657a952022f4d583ba474a02c5998899d266ab466893d1c4e903335ea56125b))))))))
(br 99
(br 69
(br 86
(k 7 11 0x87ba51512f8a848c549729a1c8890f7c82da16b10b12361691296a7a1e2b131253e87d4b84691325e99d3d627d0ba4bc7dcce9e878ac248c8444c2859e442a1e3a4bd0b23b6f25e125dc4a9634f29e878a9091574b53585c5626a51fa28e3fa17771428712f7c8877dd3c505623884cd0617138a845542991414bca18aac45553d8da2692b245088e9952d68a9612cd)
(k 7 13 0x4659e0e643cf4d6fd15917c8725685a667353e6256627150564fb31131524fb138a87dc65090d7317ea84d120243dfa52d138890b21c43a17138ab1444d8a1137cb143e58a9d6684ee426b217133348a8f21ad110d685c56263f59ac552adc4c51a2636d535420899f543156a845662a112a4bc25fa236fd25e12d1395a9f153459ab1))
(br 73
(br 92
(k 6 10 0x79429214d4a92eccc274ba19c3aa751b88b4497a36858d10bb21444f7090979d31d80a22c523a0eb1d4d612cd095ac6322863a43c7b46e12fd)
(k 7 11 0x1151f626c508a9f299629a2cd0a13a5aa474993458a0d122488c4ce98eb1522454fd23a3f480a232d12f3bc7532c502ec84a1a2643c463ad1528992568dbf446e2aa123a12a998aba41418dbf428877a0c5532c53459aa90fa42e124247d509156a92514a4ac25fa53c8dbf44ad0b9f90b848778dc5484b459ab1))
(br 65
(k 7 12 0x4750e314d52367dc56263551d3e48dbf48d8f914262d05f71566aa4454d5898bd3f6124547cb459ab1202888878a9621f71574840e768da1e3a4b52b1257ca5a3062afb46e2624ef92268182c67a4d5d33b93b3c49d337da37150508fa5d9d845535938954d6665d7da5e123f48dbe410c48cb5f68dc543a93224a5d588954d52564c259aad04cb16262f44ba36ad849033f50922b2b13356c6d9ab7)
(br 75
(k 6 10 0x13b7d93384b04d10a53352a335a2a919a275095e86895b84c7484bf54ab90cd95a461418ab34a1ab71d4250e3f5099d88899a48843264fba893a4ee128f19a213337d911455332227fa594e4ead)
(k 7 12 0x19afb19b093443e53a3a44c9a2878e8fd4757213532676611359dc0c7c99f27123158486a90f41244d1212c966ab48a888a1e3a5c8f9262fd282071a3bee5b1566aa442e5a4ea362628e88ca3a9d93c06663249d0da30922ad9293b33527274afc6df625e2a64243c74cd6889134406d68c751ab908699a16334fe48ab612a5)))))
(br 91
(br 69
(br 102
(k 7 10 0x8accc7c9fa84cdc264f9425a2424a7a2715569150818ac2d8b2908a94b079991514afd0fd44e36f9628f916a23d4b09689a44760e4cc4694ac5162ad8a91514ac57e9132364e94ac57cd142b447a95a214ac57e88f08d489022666226652c58a852c842773326ea2c2d4b2545422a99274e69dca5d303)
(k 7 11 0x28a4fe0e44b146493a0898da9d6a1f296a3a8da9c4b8978e9f5a21927d56c24344304d18d9f56a3e487a2aa2a367d568c112d1f49d60a2a305f31b62c4c3f63227602749094444f5019d9ad1308dd354e40c81ced1e56c94263035164289933515d31d688fd236a5c45154ec7ca2a46d153e696791318ea0e28b1d8091d8783cc96060cb458aba4445158dc4d8aa5))
(br 73
(k 6 8 0x1cd6ad18dc243447ca2ac58dc4c29d8ab9226858b9115629730b8791d0e7152621132574a2b0b8191d4245b08984ae44c839a65fa264b57cb149fa627cb4636cd)
(k 7 9 0x629ce371309125d5a0d139c6d130e6e95ec243a521398749ce160973b0a2ba4e70b819334ec3a57b0b08f35b452e34462913689ce36a515a6886895b090d194c2e1e1d284cec2964a848738ac2e063e4a50737e9f2992b417a735284cd4a737cb4636cd)))
(br 69
(k 7 13 0x21cca4abf4d50acccc812744f6129dc6d4e0fb450cb1b2329ba36957e9010978ca54988878aa85aaa508f3562a232957e8a10fafd8491566ac45390124243a8499a062371152b463a4bc5864a16240993259dc0c071a2bee4b3346c2946581a2a40e3aa112ea588f2068da9e4a0d71b25c47c0e3ad18484ad076a88f84a859ab5)
(br 73
(k 7 12 0x10944c505fa46e12cd081a94cd95899c25f61115694268c74888ad0fe7d7cc4c509f2cd1124f5135694240c89a7a7368c2636b508ec0493c444d48166c24335f6fd4b91d48c7b0fa0cf2f1aa7916b218e99b2b818275a224289d54399a33d5ac44a4937909d22967b093544744093d468e656cd612cd07da749ea14be1cc9ea16a2424fb66bf636b9)
(br 75
(k 7 11 0x109212cd12a255029495a1f6a57e88ccedaac121224e84ab62a095296333b7e93b6a88aa12ad66ac442474c2ce61faa520658c24cd9da2633480a94812744267a66cee4ebd1096684eab4d5608a71aa7d15a913357a4248088ca4e89cd612bd13584b342563224f358491f49e22fd127809197eb55727b)
(k 6 10 0x66af433612205fa8885e833cd59b0981ae449cfe8305299a953457a5a8bd212cd2367db5572731aa214d55c9131254f4e94e993095e96a0a52e5fb3b17a212bd3d8bd8d9ce06a7)))))))
(br 125
(br 87
(br 73
(br 102
(k 7 11 0x689d52510258bf4528a52348128ba44d43a932f98d82c63741173357e85ccd51722a9974cac266c20b55c98a813466a26a58a1d061a2ed3e5353f4eb391fa22e8f1c4998db246491546df23244d636f9a89094548aa369a9468204cc6e829ac550922a4b5358dbe5a2ad)
(br 98
(k 7 9 0x7f92309e54d0e8b212371314a49d92326220cb39202a506746d0f11326b2fd22a7fa6621b5993911294f922a549463611ba0a5315094b46724d636f944626ad1174a5114b85cc844bc469a11a810518dc444895a49d1b298a8a6c849bc5492a428accca0a6aa6a2f27242889118ac6d4ae9)
(k 6 8 0x89ab42c62a45622236294b147c55d20eb153e55ab521a0ca5a9331b769fa295092a2929f2acc9c46cf97691186c4d5ac9)))
(br 65
(br 96
(br 94
(k 6 8 0x1013a489a02295d32511394a4aed18e14b197491958bf40caa55693742e0264c242948148cd64248f204c74a840a556212b552b62715)
(k 7 15 0xa509546911504399115050b479029695a7512a2545d6883e9649547d3429cb24f5631752c541199d9278ba95d22343594d84a952a02ca3dd2a527a45e56206329558bf431d1a24274a8a732044467a299213a5a245511329654ac508aa4ee9528d140844c8f509d4748e968a94b22358e24a8aba562ed))
(br 86
(k 7 11 0xa511a22274bfc1962b1b52cd41fb278493524f099e93542626c921a2961225ca54566a12f4d10934922a53e424627154792707fc067a4a90b74cfc2373329e6b2332af428284a326d5091526b19425a24347ca1b3514b0964b3421286b34ea2027cc950e3a40cea18aa1d1a29a919257c90144c958accd7ac7)
(br 116
(k 7 11 0xfd3b49a9112234d4551a103254843994540c5492a2a27b4588964486ba4064e1cc658acd54ac5095a32a19a8691449ea0485935849338ca2ad122a1648dcd4a32b52b343352545c4d6671924b0b9591342c3292a40828b414794499b4493a054b19aa90b45e02bd)
(br 126
(k 7 10 0x2c44247b224a59e962c91125892b464891019aa1258ccd2abd08131eb2112c9222a59eb14535318d8ed324a58ca2a434768a16488f52c667605150c542c3335088953c6c53c366a4f531454248e663c6464c3646cd)
(k 7 10 0x1153b476b248a9f24654a344ea2541eca553c640ba6b1d54ad1a6b347c8f94342959b19538cd22a1c6aa6b68af4256a5668cd295921138cd542b2b18acac4ac057b2512a64853c68d0e4246e7b4544d8b11)))))
(br 137
(k 6 9 0x224d18abb58262a4488a366389494d821fecd1f2919238ab1d320a6c718266a3ca08f71b52ab43d9823348da4aed508894f58a0f71b4e55ac9)
(br 145
(k 6 9 0xc112a66ab41fac9539a231d5a1fb0d27a4464345628fd18e86ab59a7b1a227e7b6288ab449124258ce5821da7ea84c564868c5468a2b3d139438c9294519ed155a14ec90a62644c94cae53ab59b1b)
(k 7 11 0x3060246d92a712d4558218274a94c947c2c324e61da8ab04ad639fe22aff298c118274bb4fd1921d31563ab4748873a62ac50ea6495acd3d87695ac70ed58880c85192823fe9a4ae171552b044548ca955acd066c264a3f4ed33632c9478ad0ad8ab045296a2c49f76b44c53243a8a556992cd0cd649ce3733)))))
(br 99
(br 69
(br 86
(k 7 10 0x119043c54ad90a56e2b1b91894bb45296246cafa9f3943c5666ff0b14894a4b87f90f338ac248687cc9515588974551a494d54548d1f28aa65223e49714bbfa371543842e5b1142485c554b132328d8f924b09464355ff159994f21a3fca53562a7b0f9465fe514264a25343c6e463e43ac547cb249da9484923869418a9397ca6626cd)
(k 6 11 0x7ea552122a3b5a2628a79ff154accc62942535113f5154ac8c4552264c4c48c8311b869ab134a8d51aa2364788d944cf6ac659a830cd7e9aac950841bb44191e4cb35a2b1))
(br 86
(br 102
(k 6 8 0x1151f245646455fe99266494fd29867c3492c2686b122ad529a354b18a886b5486a12c921a649094551958cd59e43513455f28f)
(k 7 10 0x1133a48aac474892a2ab122ae98488aa4a99182bd125454f9588c960a3e267d10d4251559d7a13b96a2a99749252870d454ff10d496870922a3e51593a3d620632653a8f89a4443515ac9d24351148c8690388b3c4d52593a36f92a6a7c562649cb1c7d337f899be51522acf2a6b5a663d933a1a5e1287))
(k 6 9 0xd53a5fe21a992f4d5898d50ed749fa6ac7d0e3e48dbf4455da5eba44551ed566aa414cd5438c1488d1668792748aa327d11976a2a86a444a85ea563268c248a9153563268b351eb1)))
(br 73
(br 92
(k 7 11 0x10186b55110fd356323f613330a94e4be4e454a12ad4384a9d2488e93ad5539398ed21b391da1fceaad898910819a9aa7699d9b1b094ab44e96a44d5b118692903fa1b2989ab49ca8a89c45da4049a89576c4448d2fa7a270d6a888d3c2950f59335fb03)
(k 7 10 0x2068710a54894bb4515394ec36071320621c33c4e36cd2226a9158d8649aa568ad88c0c538a76483fc44889f55b1b89847c9468c44689931b2262230346d0ead84850a64272a13390d08590a629564c6c8aa1ad50d550ab59ab5))
(br 69
(k 7 9 0x3f49991b91b5488903479153b636405aab50e69191542e6681b04748c1769196a91740c81c648cac5fb3b07eba54a46c8f23274bf50d58868c6c3453e64ccc4f993035ac241d4c94790d6a8d513326681ced1e107196aa9d62cd)
(k 7 11 0x8489d35485a768494189ccd4a304d53f4e9424cd2327486ac659a14ac13a4ad89a13335e848c247e9336aa944790d569fa455aacd58a5c6688a9daa715b0913a6aa958227b1924b09056c952f131197eb357a3544bc4c2b64b093356303)))))
(br 129
(br 69
(br 103
(k 7 12 0xc93ebb4688769fa9132476a7e36121496028ca85aaa5236255fa6a90d8488f13e64c348d8a7bc4c992886a2a9f83886c1d196aa859ab110750931164c940446cd51db074fa0223c486631b0ba35a42d58ea848eb454a1c5011828da0e9f3244fa848eb448e8a58093e8f84814a4fa9e3685142991074953e8f1074fb559ab5)
(br 102
(br 86
(br 157
(k 6 8 0x2c4f12528eb45090d58c8f18eda46490d588e920f0d6a88ebc4d55292c9b865649d214a8f8488ea4b6f2166723292b55e2610f18388f3691248d620f644bc50d6a8653554b3d)
(k 7 12 0x505354743a9932923a326526522a8e9553a50d94b541ab41535358c8a0b562a23cf13563b632323c541282c9319454d4689e258993491238ca3a8ad04ea5051d4c88ec24525a2a0c546a94a2899319a69654343c69a649ec7ea1a1d5d32306893355436171594bfc8e845529298393526a6a9c62b13))
(br 98
(k 5 8 0x9d23422a8d4f93b291125393b1d112991321e515485d27e874a9b21495e2a5)
(br 104
(k 7 10 0x9491f15252ed11554925455325349d921496ca3a6475552a0c3fd45528992c458933298a841a648aaa429ca23291aa576cac768a5928a0bb44c94f298aa44235221754d5484ec75479e34d5281de36225e33123d331d)
(k 7 11 0x2649da943fe573310c495da2d48d2945aaa63a1d28d115494fa86ac4748893a676a5418b10ed2c4fa3fdd34d0fa74ca4868a574ced3e0ca4eca4434ca9294b3b4884ed132525278cc43b93b44c3592a7))))
(br 82
(br 98
(k 6 8 0xf11e2e9106790f1a6a227511b7ea640c28d908d53cc74889e24cc4c24a90bc4ba3c5013c81e67b211063cc95d33b)
(k 7 11 0x76c25132367e8b576cecff1fe3a432bf4ed9da9c464a2898831948c9194867a519d822c4c3c5ff4d0f2588789631974ced5ad51e27f8ff8aa3a0ff95bb42369a9d9331d22a3c63a5d90828eed47662222ff46cfb218982b51e534b529a513ec54ed58888a9b152761ce8a1948d7fbb5d2d1))
(br 72
(k 6 10 0xd53447f9aaad092b45da6a8ed149435fed5568d529c99629e456ac4355fee90929d2c10cad176832c555a21a44529838718aab5aa444c9234253156aab460a1a991078890746a758b13)
(k 7 9 0x53bb48690d56b244756a4552916256d15dad12522b63a12f4588b141271120eb156b547690d649a23b48cb2486ab456b44fb0916a2334d6a874a7c76a1a3b50d5ab254e4bd131d2d51ab110da1462ab15687509491e5158c545694d226758ead421475908998e8752b44bd13569627d8abb5a2ff)))))
(br 103
(br 92
(br 141
(k 7 13 0x44d5a244ad1cdfa66a9c889113561a0baf10eb111113c55285354ad8ead45a95ad115a15b35669414bca4b3452cf63b092d2a08b50ea51aa92b508cd44d2b15b3d095354ad9483ac4e2284d549ea7256c348215b0d4ac95b34959414a53556c4ebe2133d25313838d541c17e572f14a6a96b3d142294ada8c4c95a629eb363aed)
(k 7 10 0x434ed334fd12744cced5232356429385695588bb4d5899294740f2d59e8d566c9c76a0e4348ebb6226ac4eb67b08f2d6225699a4741e5138ec1c3c88f5a83ac4c95aac45da2227d0798ea4247622b522627e4fe52a1545418e9552a4972d47988bb5ab2b))
(k 7 9 0x21c8da2a76b441931b52a54958ed8d942cd109438494fa50a744e888a76370d89909274a18fa50a131b13a4d6128dc359aad10d23e226a8495e26aa94788ad6ab365622250ab4508a15691d15b113ec4c5091d68a944f992509a221c64c4d5b090c94a9421f50956b3636b5))
(br 99
(br 92
(k 6 10 0x424c52361edd2cd3f45883aaa5d2274748aaa8ae94e9d4f6448654bbb476868c74ed88843bb5faa5)
(br 88
(k 6 10 0xfa6a8fd25664c94d511b2665715668fd3554aa1106424993e90e354c952a548d91b454a57688acad9ad1)
(k 7 11 0x89668488faff44c8ea4a8ab35a23348ea363f656ff2371362a64848c53550b4adfe35626a114a7f895132c51d2d16684cb544cbf4ed1da91099628994aa942541dca2c54c8e9688d122ae976b3656344ff0d57fa546aa1c868a16ab361635452bf4509d2cd0a5334c94a8a53351362a64192cd4abb4489153b51d52855652ed257151331d66b4636a9)))
(br 102
(br 57
(k 6 7 0x4cb1464a9c76898d0e3ad12629498a68c2c628c5448ed68868ba6463f4abbb4316528da6662132a714e4cb143b529b0b462b2b)
(k 7 11 0x1f48f224ad12246d09568569ed3a5f0d1112998e899276561a31b0d18ccad5aff13a13331456363dc4c4ca121ec4a4f698bb57262894c54e9252ad264b16899c3446aa52ad8a84ed341855a23678c75a25c9d45c909568a968ca462909568f146da2992f8c53441f5722d499629a32318a27b1b68c55fe5b))
(br 137
(k 7 11 0xc516ad53b44f25c2e5da6a98a671aa5a8a1769e4314b983a745698a14e68b14ed1da9d1da6493b5b94876aa44bab476a74ea7b0ea648629aa345da911a31d1dac90ed68c56ae1424ca445098a56b2476a749e3b4991a25c98b311426889962c54cf1b)
(k 7 10 0x73062cace67915a0e646e3ab568c241aa76cacc63a890a5e522a49d19c974846a9da84ba4be18a6a9db432530b0a7629aa76cace6b90b18a83c8eb1d5a92116315768b92b4e90a13ca42445d32b2562e6421da99c2c76cadd2756a895c842d4993463a7912b9092b88ba58aff))))))
(br 99
(br 106
(k 5 8 0x86b34b1256af1e288a023c5014ca94455217fa262a59a52a841fe99548995295e454a522626c5)
(k 7 9 0xa52269918a23ad1529da3b47690f8a99a954cabc628958a9722550d12aed54868bb50d58862942449a29966c6c1da890878ea3d4a3fcb12bc4c9daa54a88744c7fa26991fe8991321e3ad11a2af628c5424d13b573110b12e5da2e4a2abc454d1949114cc4d8a4a44c612769d41dc7d9487691ca93a8ed45532d107d344ea948448ef154cb159ab7))
(br 87
(br 102
(k 7 12 0x879932524ad108cc24ed3a8754a58a4a4314b98ea52769d49968adc8ca6278a1a1318cbb572d50e21957218a52b45122e484a561e4d44d5a2c51638aa1e95338408beb91f48aa3268a5411b62cd4a2894f87d3b5091da21d4ad141ba450c08f1baa94da1c24a6ba4c2435093884a67e52c247f8998d89994c55a23a5611124c8c35d25a94a5452b4445d924cc35e2ad)
(br 98
(br 116
(k 7 9 0x2b68a8b12a4ae8b250d5534da294d5444fa4455a145172531346c544551a2442e68a4328241d7246964fa1a41f60e3295b454591b2364a4d31568c748da722362a788329b48d2b5161128d5a91d2b5a335)
(k 7 10 0x68a4a8f12522e22ad116d5040c54f14060e889aa9516a2e47897307444a7b54fa16e59143a7c442cae43557346a2c23b0747ad68a1a28f1e241d16d54ac842b50e8b88bcb515ab88395a6abc422dab15139515164b5a3112c86ac566b13))
(k 6 9 0x3c51574ab42b5d28693925d333e8975a8ad43c871d5dab9202494d58891d7891146cf186b2422b130998aba55a15a991d44d495aca26b97692122ab129ab7226ad14a1b44f9f4ad8aba56ad1)))
(br 76
(k 5 10 0x46ddad1226c5086bfc5f9fa368788aa4b534b840ac3154358a4fc8a95576c6da2cd)
(br 148
(k 6 11 0x1fe74a26ad2264cd72d50fa5c90f7488b89b14256a7a33331f4774584bc257243c9721a434fa0db33299334fcee8b568770eead4fc92a2a98c6da2cd)
(k 7 11 0x62bfcb92c4e944c629162b45ca5e662b4589dad18d8b13b61ecd076b44c57f8735c8ff2e462a5c5ca130f74915898e94c5150d556cfc3b41acd51d6887719d5b1b1313991d4569e62c3c56a5c879164b9093a48ea32f1568f162856bc45495a4587d2a4e71b68d359a75)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [119] [89, 107, 95] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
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
