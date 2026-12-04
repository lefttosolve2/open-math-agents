import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H3.R1.H4.R1.H2`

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

def rootR119 : Nat := 0x801000000000000000000000000000
def rootB119 : Nat := 0x20000000000000000000000027fe490000000000000000000000000

lemma r_bits119 : ∀ x : Fin 218, Bit rootR119 x.val → x.val = 108 ∨ x.val = 119 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits119 : ∀ x : Fin 218, Bit rootB119 x.val → (108 < x.val ∧ x.val < 119) ∨ x.val = 217 ∨ x.val ∈ ([106, 121, 103, 100] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed119 : ClosedState 218 (rootR119, rootB119) :=
(br 124
(br 85
(br 122
(br 141
(br 86
(br 93
(k 7 10 0x1fe84b1c1bcff9d8919aa9c8b8de4e5fe4266a287174056b4b1539ca6a50cc717ea79d93914f3b15357ea33589c3c5658280917a893b3fd1790848a3ca9a9d2a4d41648a459066f14e41bfc1662e935f8a69bc5661a16693172d5472d)
(br 99
(k 5 7 0xff21489c545091f42e6e2965b254242273987a5aa7)
(br 95
(k 7 11 0xa321248e2e7f0b7459173f93c5b88b1fc5ba4532226a1928911a54f39117519161fd0e4748d48c541bc84cd5233fc9c5b9260ea794a48d0de7f24e2e2cc28a864a1e555122aa91448a36121e4c51093884548d554e73)
(k 6 11 0x12d48cb121c9685a9fe472724e2d50ec510e29d0a4856a11a7145adc5b8529fe79254b7286598869672d8ba12234933fd6a873987721caac24b512d49c5d4629e9295550e13372125aa1cfecb))))
(br 70
(br 104
(k 6 10 0x4046596e1e45d9a45f96e7351d345d9962fd135b85d98a5fc9cc751ce45f96e4b58e2dc9e2dcc79c817d7e63a8e4e2dce61cc915d9c46587f93d7e3fd761cc1ac9ea32ed6e99)
(br 76
(k 6 9 0xcb14ebb0fe27976bf10162857c5d9629f3729c51c9c8ac5d7f2322e45ca75d8809dda628c41aed7eff0359cc8309ebb9090f8994622d7eb7)
(k 7 13 0xc710e0d22cb14a95fadc4590a4c5210a350cb5761528b18a454b226f01b088aa8aa6c06965da8d7e1295f94a7328c2c46a1cce218b6f29abd97170e24292b2430f5b98e2dcd35d89127c8ba4ebb07387922b75fc245d85fa2cbb5b8bb31cd342a9c4784e6b30128c29d0280a15a6102c55b87910b2120442a2ab116e43c0596b5)))
(br 78
(br 81
(k 6 10 0x26602c50af3156a1dc80c9da2d3212405270a157ce5a2c724a84917688d11cc45e4639c06961832d2034b4252526a80a3ad11064893e99938770ca5095e93a27250ca40b4672bf)
(br 91
(k 6 8 0x24c9ac4c316562bcc7808a514b9a85ad4e7313879ac5094e4050f3ba1c1ce021ce1e0a7a99cd22bf)
(k 7 10 0xa734c4064a43d4ec709f13ed36290114f390fe57aa43452257c9d7e99113539132c64e29c2454e6b09f43d0153a1da6101928969ada34b25a4be03271139292144d4e26b1368ce58e2429ac3c91c04a98d14f9233fe02730774c891cdcc792848b1da21a289cd56553ce49c925be9fe9a90d918d196c9d7ec1)))
(br 134
(k 7 13 0x11726444ca35d8a763a8442696424a74393589889c26868bb04538cb43ac415f0f8b90928c9ca657e25b1729c5f94e49a65769510a45c8b10f2ee128bd4445aa4e2409176082ec8b1708543a9c5da1f0950845e1e5d9e51316ea322a525394c4aabf4cb145b99632ca30a285698515d89f43c659a73911d28c8ea15a643d1d4e5975140854a2a42b2d621a69f1139cc3d82b5)
(br 142
(k 7 11 0x45e4251b2c34d7629d8ea118e45d96b10a74958e13242a857614642c5d256591328da2a501154d51cde2e2954e28469a3c5094aa36892144c3fa8d354c889a2e8b29c144a12ab0197a2690a650ac507903d9ca05a65d83ba4ed12ed462a45d88a976a368a24272a368a056e040a3d4658aa46890339658cb0a3358fec52ec519666f24280a6cb14c834902b710e5891721d46cb2ec43a4e53a6280b4d0ab5)
(k 7 11 0x28434d828710e1a2893cb14bf0bf2eda22fd429510f438a5a0d0f658953457643cbb69ad44c887923176591729c9aa65761ac65946bf1269aaeda216e51b446396e31c68cad0165977250af1b596242a75da6451a42525598a880cbe4e22ea7a848bb2c2448335b469629d76c15284a9153cb2c4a89517679808bb90a6414e93accf2c104aa6443b05a6164578fe83658b75d9b56b2d))))))
(br 101
(br 135
(br 145
(k 6 9 0x2dc3c9829735c609a73916a5f8b53c86b92e79568328f2992d61a12e7926a9ca82af34d1a0794b96e6ba646095f170d32bc9735b467b61)
(k 7 11 0x25a25d6a84cec1ccd70f2689269721268b1e7695d8c0959ea5cd7212c79dacc1ae63c8676d309ea94498f252ab642216a596877093908933ca5c484e6b70e669b5d321dcaf92a972dd6a27b2b16e9a89552cb45f9631d688d707949a5c5a8a584881294933c9ce2f43))
(br 105
(k 6 11 0x90bfd0d1ae978b5346861a33735e5630429583250fe4f9213b8af4ba64908ee4050eb512ad124ad791c549b9ae2544ba965b09)
(k 7 13 0x9695b0945c868ad1c491404d115a689e4c18ac8c8b88bcb656282c1424294489bd5b2d8584b56b152132b10e234ad21ece6ba1b2312d6bc5e96a326e10945697530b18ad8c8a892a965a22b1746a8e5648485ce4a08d19e8b5346720a51d4d76735e4b1501b54a62cf52d234d78aa1b4b91abc3444dd5b090ad84851a964a68cb616c7)))
(br 105
(k 7 11 0x12a2564e89aec80a3a52ad45a9535d91542521242b595a460a7afaee2613eb51274563a6bb165e9914244da227d0122a49e3ad15a88ec9c68c546ba1b090d12468d8aa1a24f2389ce58aa325691a268791543d4a176958a32ee2a87a965a4848987f1aca795c2442a86a6a5b0f369210eb3912193863c851321e730f4e92312f42c244b64e89a46a724e4b64687ad61ac1)
(br 145
(br 96
(k 7 9 0x139048a756e4e55e09d808794851556acd2f4b08722a7f8b9174b9212fc45c4c5aa1d6e29c53afc2d53ab79cc3c27e8627d0129e5e1e4979ac97a9d2e14b5ad0c5396a80cbcfe25e4bcfe345469d0fe53ab57f27)
(k 7 11 0x9721ad7939210874e92f3cc9c1e521242d7a1c3d5a24e9934546c509d97916578a7117a18a7979fc5388b45e870f5691702aa5a4ea648eb465e264d19cc9d46bf05296b2d68939628d16b8912b52e1023450162ce55e09093cbf4c96a9d041898ad439a227448ab4a95fa2c8990e44c874e95e5f88d68ce61eb7))
(br 137
(br 135
(k 6 9 0xbf10993aec4d612c70c74e9173910d4089096b43528568a73453b399ab044248b112d14851d08b8fcd68631caf23e8e91d86a2c8ed4e72b7)
(k 7 12 0x4bc6095aa1c844d55b09125958b79c95a1fead0ad90add7627493ab42b48baee4293b044e9762855b2516e4c9a22864b395fd2c608b714ac15d84e55eb71274e582c71395b982bb3689ca8cb1a964257656d1f9cadd1a1825b9175fd2c9ca8645c478a5a1a7297272b7a58529fe294b73fd1660c86aebb27655dfe8a92f22b5784b1c4b82a92f9a9fd7e4942c94250ca3535d98e0e6a560c9d5b41))
(br 133
(br 135
(k 5 7 0x1154b44b51684cd42657f3926a286bf96b04236864c6964c4a1cb57eb7)
(br 150
(k 7 10 0x60abc49452d0d5a0eead4a97ebb101438d1295820df4142452c9450452c969687166a1afd5ac7083235a226e2b62e2756f4b5f892d8c1dc972dec71f14d25cb7b185a9a359abcac5296f435d846a844e53a46b442871545943848a592ab58ea3)
(k 6 9 0x17e57adc4dc5f9474145ab52b0a0aecc72825f98ea356c946b982518569ae8b63cbc2dd5e6394b4e8c710e20cbb5197eb7468a0925a5aec47c8acbe821cd159bb1d5b09)))
(k 6 12 0x11542430451a42ad84d0422a8ba027fa5450cd7849ff21568ff2ae25e86a56086b5b816ad15ba4e6bd4c92835d1ab7a6c5c8bbfd472d00ee6bc854a9aab49eade862bc58b0435d2a58ab6a70f)))))))
(br 98
(br 107
(br 105
(br 126
(k 7 10 0xa0c44888d18a8d18ebfd0f10e4aa7a08543a9e864a5494953d2929ea4b6f2ee97170952941cdfe992067a5653b5044ca2e849e256cbba0cbd124ec4c8889eca344cc5250819c97d424c71bd132f68c4c429128b9132d71547429a5e65c5d0222e84cf484cbd2645451c5d4a2144f55542cbd1328e232b)
(br 101
(k 6 9 0x10d4753d91a572513d878aec8495bde3a990449426d97a1e10b1d95c244f6964948d11b3db783cc3d2717)
(br 136
(k 7 11 0x4ba9489127287158b9a250e128d040cf4f75290944895c955234489c251a8f084c765629d174267a22a9fd8447cf50e4ad3d21a898989ec949ea9d097ba141cc9bc267a44d210652367af78ea645286b256919dd3245e1a2651706b9e9ef093451aa3)
(k 7 11 0x4f49da7a1e5a32744c7b8bd2962a286132b21245d099e8f7287098e889a749ea26405ef1d92a649ea2e0c268cf61222e6b24e2a345174e93d2132b0d645526d18e849c5c24ce30986889a6411d469ae268ab44234d60ee68a7468a3527179c92b34491c3445cee9591768a764aa3))))
(br 145
(br 123
(k 5 8 0x4bc12e5690aa7152999ec444ad41405324ac9d518a14455b25)
(br 81
(k 6 8 0x4853945490a2ac727a92a2a4961b4b27a8e8294439a526fb1425295ad18acfc34446a3b3921b113589c97c77272fb21a8ea649ea2a8eb452727)
(br 87
(k 5 5 0x90a948d2724e5a224e4ab711247642235253c8fb45d2acb)
(k 7 11 0x1e44e8f2ad1a311098cf51d4291729c9d44409f1d4e8f3435689ea1b314749ca756e1e5970f13d47429cd14a93d529ee7e14a35a748ea4a794c88927445551a1932a521e43d3a4452110ed19fc7492925529218e9e55a0f30f23a8f88749cfd969708e95532568cb242990ad90a749e2b2978fb13ad1a1ab4cb43898c351d23aa1ab52524a86b2cf2c7))))
(br 137
(br 120
(k 7 9 0xd14ec949ca230d097ce52551845a3492a756e47c7b9166d1454fd168d88cf429d3a204a09ce5625e50c93a0a2c2ecaf9c8af93c5d121d43d946952722de62890154f6819ca629d68bf423c5da4c8b2a84550d459c4869e6b21e48aa254aad)
(br 125
(k 6 9 0xaf13d84a14226124ea4a4249d9e91186a6488a7224d274e5254ea1aa327e938894e62a14a9cc8439a724e4b2d14467a86890904592427127239a864aad)
(br 160
(k 7 10 0x1ee4f5323dd153467227e8949cf74f6228d1ee3dc8f21622112af1124250abb5baf428673849162af094867a92852a8469224798aab42067a205a249c5791725b28a105540b467255d3d297250ffa5a1f2b0ad638adabcbc4265f2739835b447fcf45457628e7e2b6c72eec72f2969f8b728ec72b0a33597628d262dc9d124f52549c54cadeefd)
(k 6 10 0xd10d12963a3466b4311654ce60828b1a3539cadc9ea5621a8b264a55ae6268909346a62b49d9025bb463afd))))
(br 125
(k 7 11 0xbb13f97a5c639549e91a8b08b43cbb9ec244bd165798e7b13a9292f8690f0734be23099ea6422c26a52c86870f12548686c7438979cc7f91552d0cf2ad04350997a4d0f4b93d4855e4f42867356c858ecb12713b3d97a4a17646cac84a7e4251b2f888499a4a52362a58c2f92552c9e2e445174bc2132f49c9e1aa3)
(br 133
(k 6 8 0x8b2bc458b75e87956d0431e5e31e6e0e72f49697090f3213dc13a2b61343908cb7b83c88d14aad45d0e2b0f)
(k 7 11 0x4f5214440795bd0c216c7119ec2488849a5612fd0b6a13530b73cd0e7a2b6430f08d11f3d8883fd1139926957e8529e55af12222b61254511077b1a4f097e87978a8c1e58e29717578837b83c9cc84926970e6af039d4e12f724a8b849bf44b926ad84a8e5622ea331c3ca2f0f0a5bf422ab54623ead4dd8e4753d87c2686cb))))))
(br 82
(br 86
(br 60
(k 7 15 0x9da376f27a27a4cc4d09a5d0c8ea7b170cb7da4e2875d8e89d85dd04fb264a7899272ee2f439e913929041dcb75d87348c1dc4c4a5412df257ed0d8ea121620c73908486273d21689cd422e2725638973fd96c111750c53c4d278a8116538a6c7a1c4c909671792bc49392346d278a9238e88d9ef3b18e59c9e4b01)
(k 7 12 0xc725c4f51d3fd772b286929fe8ec6c8da4e2368b8ec8c02ad0512c73f82264af14583a8da8b3052e1322c83fb1d422dcc744c849f1321e0da39d0d8e24b4332d820b2c70fba1a367f22d421f65528650c247f44a1c42c84b2d013996689825d3b88cf43995d4592f1d18280943259191345de2f70fb45d1a4948d2c80e7634858f413c51232c46b1cd2a3))
(br 126
(k 7 11 0xa0a8cf72264de12d322a398a33dd96831467b8a18da562a33114325919370e689931285ef2b69c74525271970919691cc696474a0cc5ee5052b898196473122309095d0da609337ced9650ccb2de47411a612ecb9da4f179ec3c51a260ff49e2e8dcac93a96958b731d13130a395bc49ea5644b4ef245c51bc44493d4c92a29cc730435ade261131b22e3b96f2b51d06c6bb)
(br 142
(k 7 11 0x48c1ccbb89c3c34e42519eecb1ee22b3f09d80c9cf7918a723c98a42409948498ea124ed169cbc4e890a4ed668921848891ee90d3cd163c6c3dd9628cf78d84ec6e46256a1142d169c94105323086928a752121a64de36a3689323daa85b9471b212cb09765c3c27ac74c8939bc43b1e9e28aa368c8c6394e849a2d33282c92334cc2a70c2185a7090975b8939a4699845951b451b11)
(br 158
(k 7 8 0x89b05111eecb1ee8a88bbdd962bc6f30489a12b72ccac34d1e2464cc4d6e48cd305369c5c899a64ed2791d0d8242445d5e638206226d4bced970f2424c888a42fb5190943c84a1e90c4d6e1dc1e44946c8582bb)
(k 7 12 0x32c5db045b9462ed0f1f68d8cb87d849253ca7146fb1a6d188889aed0f4045da570921ed160a342dcc12c8b7286c187887a4e993051180a74176419974f4ac5b99651d848b9f71121e3ee0212e651dd7644cfb95b051a2ed2b3444392a44c457b150b75d828cb73cc053a11e2bcf728c795bcac44d6e51aec7b91e5b92751c057b25)))))
(br 87
(br 91
(br 137
(k 6 9 0x1fb09112d11398b84bcad0f3c42f46d4491b39499642056a1a48e9fa4527278a4d122248ea16d15093d4ac95c6c4f69678c4427b4b8bce51a831533c45e9fb4144889345422230945d1abb)
(k 7 11 0x1062ec83a5841a349d9089d519dc5d86b3dd0611b214991d51a2447546d1176499462344251a5ea24d141c2c43ccb046c24e641d2cf21266d27424cf28d908a99cc46a0dee1fa892969d106475092ca35472b11b3f50646e020f29d2344494246a0e621fa5e8a33dd1a83a288d20325115484ee44a56b51595a9253f4f250b463b23))
(br 101
(k 7 12 0x12b1ee4492b1121a8ea049ea3b2312e445233f51d44888ced2b48d2a531412972b476a612b46d054b5188d12aa59ada627287cf50d2b2a2bf48a92b4e68a8d91c5c4a95548c83908958688921a4fe2b5915945d2a9085351d151a234034a362b5591a3e9f43e7afb12b368fd2566d5090d08afd4ac244490f12b2ba688122e87a561a4044ae6a9c9a49c91795a03451119acc51a1119ba46892427ba063ab5)
(br 81
(k 7 10 0xfd3a868c8e3a8920222e757e87d879929d4835ea548b9a284a3a0f2511a6023dd069d24e7b88aa3b1b44442c919fc6f398ba348e83edfe873a90b3f4346471d449231a3391a3014e8bf2370901844944d64bf9cbed1ac711da99264764626e93cae12224889fe775a893cad1313e80a3b236884ad126b1a244846c46567f24e2ed3)
(br 96
(k 5 9 0x849b66a7f8fd91a8448cfb3b9135d91511348ca68d9a489a468b8bb7dd1441c257e8d)
(br 71
(k 6 11 0x1171a29324a848fd3c62f130ea226224987f92624e4a7ea227511193aee1227224e4a47622755a9014ac43c44fd1014ac6da2d3)
(k 7 9 0x42491a268b078c4eaed10f18988ba55a6272a2a3ad113a4489f1d52b6b9194c3de4631d262fd1628b618b913176bf8489b93abf28a8fa129568c6c22d522f51234cfb0a2d13c53a44c47512873dc45d273de265151d91afd1a4ad13226d312e4493a8b89f4589f2fcc768c8dfa7b))))))
(br 67
(br 142
(br 105
(k 6 10 0x46c8da1428c89a162f3910284c448ba4642484dce3646d4d4e511909ee771fe29d2689842a848d65d3c9299620484a36233d0f625eb54789d23546d1)
(br 145
(k 7 11 0xfe45afc5f9a213aa734468b1e227b1ee2434f8d92563a148d96a4590f1fc8aa2d7e4945093a2b2a8bf4f2d163ab4284ad2748d68a8c6891623e49ab52e4942862ad16389ca868b1a2978787ea72a72d5257b92513a53c34ab50aa70ca3b91256ad636b7236cb)
(k 7 9 0x4fc39bdc63837927392be9cadc2dda2fd87c4c424e6548b30c280c94329018aad45b9261c4aaa1642515591469dd562309147179b8ad21442a045690a932be53dee54d7f1128610aa72d6a627242c84f78bade1f1b)))
(br 132
(br 135
(k 6 7 0x21642d5b352a615a8d85adc5b8c121439a96ad9ac6c5f9a64e90b10ba5c6d5a34e7b111265b911226a5ade36445a6fd)
(br 86
(k 7 11 0x1159fa4f4122225cf75bd2c5192e63a5e4dcb6d2d558885198f2f8a8f726ec792c2c24ebf9a91549449d7f3524a8a8799acdc4dd27b693744d499a87944e2b41b19371265bc9457d3739cd515aac6c08b43639158d8a331cf7126455471b9b83f622970fe8fa8e96cb0a365885456364bcff9392522b1b1277fd0c4952e8ac458efb)
(k 6 9 0x3f47b87b6390b46c63c45468d05551ac18d87ec456628d96304710d197a37350895e88f3455522f3d46c44adbfda69f)))
(br 127
(k 7 10 0x88a367eb1c938bf8d847ad449e22d169a7c4b8a39f8fb938939154448ad0e7efb1fa8ab458e504282fb2a94134c54a08fe5a91549cac91534b1df7358dab43ec34622d393a360d3233ec56a8a504d31b0e24088da289bc5cd268b4e2b01)
(br 86
(k 7 12 0x37a246d0da792f41e4c122cf71b4b59a9d4226224996e1131124c7ba22b7c09544ba360e3394f5357b9270a78d9fc4d6368b5f84b9e47b8aa890fb4b9c5662429aa7a3c515a7a828b14325127a19468dbec9aa4a0f3237eb458f5914663a36389821f71b3dcc7889a269)
(k 6 10 0x28cf7182495fac72367b93f47cf7518c12dca3638345a63057e8d2f434cbf788a37dc345197e68bf4eb3909ea151b0f7a9ce56e3449d4545fc342748da1cf58229c5fd045bb45fb0f)))))
(br 127
(br 52
(br 105
(k 5 8 0x17611b68a553f2707eaed2a44c44a8cff1731c51a3a8084c96b37274950958ac069677)
(br 99
(k 6 9 0x2168d9f64047ec744eab6467904cc6c44bf5768e88ad055b131fa60884a349d56909246fd2aa9aa3b1b4cafc46d230bb7ed05322ab1b15b0b8484ec04bb282445019a9119eab5f6a3)
(k 7 11 0xad3044747f3b901106569e48e95b135b8c11825691c772dca75fc6c08935c9d7e1e2892369342c959098e9155687e95b09a5a2e47460ab6aecb3b9092371d23e85a0c8dc056ea32364ad3d8488e1fb2b0fd4f65763a08c111df6256a30c17ec4e2e25e25441afe37631fa3ed412fe3713538a59e48da56a308dc54fda08fd78c4d6ebb)))
(br 105
(k 4 7 0xbb243012227e99614335cf52144d331d)
(br 141
(k 6 11 0x28c9f222a69fa6095a3ecd123afc7ea568088d2655a8e935424d155d7e771323f52a304ad5fa9c5093246a560a5c4da28d2f44c52ba0bf576504a0a5f150bf84cd55a8084c96a68c8e3ab7)
(k 7 11 0x212ad0cb848fb15b0bab92e2d5095ba8c1fb413c4fb979214252f07ed06ae3f697131fa52e132b5baec7e85195afb34448dfa992a856a3b212268ebf4f245497a4690c05822b456c2c111b1cf63ea1bee12c714611d3ccbc8ebf64611542686ad1765355a11abf86b05f727))))
(br 91
(k 7 11 0xfd23685a342fca342eae7b84d53da5a74a0af4b32b097afe371d11342d8e0bd23696790fd45683132fe367bab486895a264f3451a2b442af48aa3682bb0fd4f6568991d2273da191b28624ca09a33d7ec4ea650cf709d234ada1c86170f)
(br 136
(k 7 11 0x34c9bbed1b17669cac4bc4c14ebb4a85dc9d467b8ad14ebb1124695ac789d4c31d5a32cc73585dcf4aabf52a11a44b4c8e95acb7bcec4b9ee2349aab58f0b1a64f86344cfd5691b2569eb4e3a27c7710a4aa9cc75dcbc475464a8449a55a194519453a2b51d44cbb2275f0f731e7a8eced1abf)
(br 73
(k 6 8 0x176569472525689bf490946484ee4854e5fc6c08963cf61e4855acb1153f6363f5a646c7eb4e3a1dcc75d8bf3f55b2f)
(br 154
(k 7 11 0x12b07b92f3b42e1e1ef1d2b656cb242689962b4a332eb24752b2892b15b3b5fc9425cc7898305a6971a6a79587725cc78590b2b61f4324e49d3e4dc569a65dddc5dc9cee23a852744ea64ad5382358256d7d7f1b05fa349d9591b0a14cb4e3a2854311abf5689f1dcbf15aa731d772f)
(k 6 11 0x89d4d0b15a8ecbcbf11b50d5a6092b519962b4c128c9b8f725e56cba98c12ae8dab42b52ecb9d87ea7c639827eaec659fb1d08d60942234e2ad978a1143253f41e5a250ab44eb0495a3a56b2cdf59))))))))))
(br 86
(br 107
(br 93
(br 137
(k 7 14 0x1f70d4747d9a31521a1ec93127639288d245a202f9cc771bec6fd454b1c96822729fc343b8de9fc95f6550acd0468d0e2a444b7928fb44525869e47884f65f41b19114d4e2073afd0ca0cbe2a50d4b1221bc714cce42a96e73928789354bd2538d648ba4a918693912538cfc68c3e3a8b22a505357ea4a4d515449174be1b09)
(br 125
(k 6 9 0x25e45c84cbe1a27a97cb49fa5f0992d4c4789115497c25629325e4bd1742c39c264a1e478a5431926b18ad0c8b893c5e2a4be1aa3)
(k 7 15 0xeb11116a5212968d111684921a0a5a78c4490a968612d426868baa697c44ff3992121271132f1212d149a544548a878c56225294e8624a8aadc8a96f92c44ff399e4878495e311a18f149ac44b62e0e2889117fcb6124d51168a8c0e679928798a915878a99cc39a2252d0c92888c9509a189368a565b0b)))
(br 99
(br 145
(k 6 10 0x3463b3922b110891e49cb463a86a2b591a27b94628e2214baa94a990f2a73465f2d07b1cc1e4f639a9c4b50e4fc794b49d3db463a4b44b50e48b44a78ad0c9fa2a42c52e167928e5a28d0b445ef25)
(k 7 12 0x21eb308abfe134324e496a649515a1946fb088cb61a0a545a1268d0ca1ac62a25b5325a4b622b32421e4910e6998887952d0e4b0b24ea58de24b4b109345417e87392d4ca649447dfa8a8738e89192bc41cca792d06ae494ff5182735b7ea2b5922a92915acbc65e24a3c5a28722c4e91123aff45ce452a3a8a9419aa24213253f6223f5157f9ce8713))
(br 101
(k 6 9 0x6f42437a442dc6f3c8b19bd2a730f2968859e64a216794c890c3df62871f42c9384a5c8684292e9342e1242d1124cb392bdc23b3f91a2e23e7b89749cad4b8483bcfdf6a3)
(k 7 12 0xf143e268b0a724e264bdf61e6461a3231133791368c542c4798b91353a12852824f6221113cc549caae4f622a1a552273879232230924725037c8e4a917b848d0b3c91196891ac5117bc944448eac646a71418991185c2443eea2128aac4dafb0a1a232d25a50cf315919091234550e7989b452ebd))))
(br 82
(br 101
(br 75
(k 6 12 0x7d9e449a2e85cb4f723efd0f7166561661624d0b1a292890dbd0f42cd1969668622a96d4c2c8f24ad0c96a8e3e1cc9328df7091261094b5a290a4cb24fca38f91f165ef1d)
(k 7 12 0x3cadc4762e244c14051d929254744dcae49d56127da1c5bc3c2449e22f1d4250a2ab250774b64b09474e6f710ba19157d9fe1663a3ec2cc2446cf72c9a31d43a8c28447ce6898487bc4496c2c2172d2174339c264a21ca3147098a8851098fa1cf724a68a8e3ac7))
(br 99
(br 137
(k 7 12 0x14b49cf13ec1e31d889097e93b48e4b6f0c12451653a4a68912141449bc8a9e28b5984568325508a0a7a9dc95f759050a4268c3cae94e4c9a2f18e91d25e91d54a09e2508c1286aa758a852e3f2149d1511249ce6fb48cb18551b475458a4dbd1f3cbc64a30429d124ca4af1285fb43)
(k 7 12 0x10e4764343125a59414950943a427bacc3fe3e4552daa884d7cffa1a8c28c55547098a859887a9cb47b839a1cf7292a396c264b0b08728e2a43c50e7a96a4b119d83450e22d471527afd7f91150c97d24508b33cd3c50d1b1e6427ba64405ee5554390a9c80a37250b250946d18ec8c4ed279281ce1293c951b0e624e573c4a7434389e88745686ff49d46fb))
(br 93
(k 7 12 0x9314292c6c4d5174263a25ca79dd0c4752d1432524b1b3ec49e4a8ed0e424545ba7725859e43ee4e12d49d0929d0d2e4bca091f556771b096a6b1b39d4c87a5a45497cb64e84d0d4e95096c9e4a49e1212db1c7c939e3438b9277da8c2dc3c642a7125a09e2898f84854f1521690c94b21dc8ea4ab7508a1c541fe361dca7398a744c95f713)
(k 6 9 0x4be4e1f692a46368712247bdc8b90e444f13c9097b9fc84a263c501212918d814cf3090f323213134b92d2273d7b878c75150b2970b288c3c45c2c4bc4da2b7))))
(br 127
(br 93
(k 7 13 0xbeb729c55496a6afb8da547d8954544a9f7271224aa9e36bf0b7958b1276a0a6b594049092b2d2fe363eca718e5355c6394f1b2dec6831f68b834bed2e4ad6e9316a2d6567d847cae2e12d8ba125acac1be7a1c6aa34bed2e42493a7efb63a8c434a716a8aa6ab724245516c7ac84a6ae24c992f89eb71fac72a89ebc63a22b410c13f6825ad5446e2afb348a0bf44beba68a827dc552313)
(br 99
(br 138
(k 7 11 0x109436164fdf6a31a228ca0a12878d89121df62eaacbecd117e5892d22d0951d5617430737d887459495649f858a2c38beeb3552a8870837da8cd21165393446c8650d1b53d5445a8cb11f61944d459a28748868a1d218ec8c344fb43946459496085550efb8d88b14343b44a18878dbeceb13)
(k 7 9 0x91c750d21b2d0fb86853c8e3a850519d5f63ec7dc2c7523f098691325b1b0ea2a941344d3237e9091332d46c8d93f90c4c96a3690c8e3b5506890b438d8d1918a147e2624e89a9c93bed098691b44ca7850c85322c5215391b68c8e3b35))
(k 7 12 0x12344c4fc791158fc4da29712d53a1244c89a2da31b10d50d4e3c5f60fd49c5c45686aac24fb0b7cd6867d84a8506df3522a46aaa78d8abd0c399e355022a9cf1aac748991755e8629d577d851234b7038a456f57aac551621234a4d0b51afc2550b24cee42499344b55b90b16b1f1f65aa4d0e2c4873f885926a59a4474b5a1a1a1a5f75708acfdf68496a8715749c5d46cb)))
(br 132
(br 57
(br 91
(k 6 10 0x10f1557b88d28471485772b0ae4963e5d90e4d4b52831597925909254557f1b12d97846d0cd124abda58c743d0e7bc2c3dcbba58fd456824d61f13)
(br 136
(k 7 13 0x4551311b44ebe978b545525939158baec8b88aa3b378da1ecb12585b1c45ca731d764552512eb565c7c9d98e2549931d7625cc73dc8f9ef5312e219323ad7d960917bb2cc785d545f92f5d915032c85134c9434ed5944ceb2563bec49cf79291b8e83dd2ecb28296aaac73a890a5e899ee85b1d3213d3cc542cc957ab3)
(br 73
(k 6 9 0x51c5c50e2e979dc909158b8aaa6b431f72524a86aab1b9dafc556168b8fd345413ec9b93743d56362fe1e4b4a1216244a19dd55eecb)
(br 154
(k 7 10 0x46c496167db1c5392f63aec5a8862b8912248a10ea13ab2c28d2f5d851b0521344991827565cb41327729687a5c0fe85cde3687658909a2952657643d0b44d8f431222452a304de44d4346c8dcec7da572f468a89c45563697a829124a8693baab048abf)
(k 7 11 0xab8bb49e8697c4ca1a5efb0ee224912554e555254557f1b12e4a8952aa92a448a18ea13ab2c5a8b596889a5f255f88f9f7250fb3cb44518d2c108f9f72523755328795e9151a32524a8dd54d2910a34bd8e3dca365a86b26f)))))
(br 77
(k 5 9 0x2449392f25e652152e7bb044b9eeb721e4b842a4deecb1f68993593886c4d2e44e2ac7)
(br 67
(k 7 12 0x54e6a88c3cf72230b2231b1113f8a5cbcaca23434baf43f82ce6a7f938899f68b0da2a91a24c653fc6e2abf1ee4951585a36b72264b90b222fb92886c4d0b21afb9a95544c3da36afbed0b8ab1c252aac55261674b4b896c2d4b7b94316359a5d156388fd2c1c48a47d0b3ecea971268523e97a168bc5546cb)
(br 138
(k 6 8 0x15326e4dd8e93bec5f98e51c2c29d765b8acaaaa363959525415557f1b0a34b8bf28d8ecb12e5d97e638bb31d1b2fd6f13)
(k 7 10 0x659f70d0bd969294b61a9511195a268d92947c94c4d1b8687bced2b10b1b8ed54899ee2870f46d9646c4bb2e3a2362fe26c10bb17693afe375186cd421a50c4dee3de4e52c63aeeaa257534ee5a46c889470b18e28cde3f89328d2ecb9b8cb29cbb1635da5c25ec69da26c749df725)))))
(br 142
(br 77
(k 6 9 0xf71eea70798fa264f51387a36d1058c8e1e0d13fac4878d87f2225089378c9449ad5eecb1532ce36125888d12656ef18984849e495ee494f299242165ee3ca9c2850e1d5253cb4646c7)
(br 72
(br 145
(k 7 12 0xe610e5bd6e7ba2c8d92f50d1b39a9e6a22c45a36a78a85bce71b0e6f792afc46d0e4bb2c21f5d399e216289d0c58d3e2a1548090f46eaa65167154c88aaab2f11639d0c42c6d4e4e51b92b1c455134b91f4f51387a3628d960ca2acd5254558ed1)
(k 7 13 0x4b424c53c462af10d145d4622ad1639172868bafe1e0f192cedeecb0a32c5760f192a1d961ccb3196871e2f75b91517642c3c42a2b37638bb15550d0d53cd42c95fa1859554991bc53d7d2fa79598bc54938fd2eeaa1bde3255fc6c2ee367ba2a31c5d97ea711653a4c10b1b639bc266a64e6d6b706f638a147d6ed1878c71a31511b14259bdd7e27a49915764458e2722ed1f9f9398d9ee455bc95e313))
(k 7 11 0x1eea70fe43d16bf0f65254353ca18a8f14e4fd92b1c4b846c7ca14f61e1fa650aac3e3e7b07550c558ed121e7889743da23c50f5f83292f8ad742864678c9450a2a2de1e455e2d163c4c3c5015b8b78ba4a4949aa9c599263c64a1e245539fcb7850c96727891753e2a8b5f91520250c958f1b0d191824d1568c8d4628651a46d1638a310a8094278c94b58d8b524a5ac6deecb)))
(br 137
(br 72
(br 146
(k 7 12 0x49cf724e8d9eebd27e45868d4c8b8d9eeb71461f6a72de361fe4e2927914465554f10e2272aa99692b308a37a85eebf25e0f260c9c45ac6f18b90d1f6c14b84ad65112365fcd41bd1bac8bf9a9154e0e227ab29048af15baec8a8fb1427d9668fd063615348e9648e7e1fcbbb29549f94f0de5bd2c97cfd16457895506f2de969fc8c4fe469dbc5eec7)
(k 7 12 0xd14a88b3deaa0e355888a0aec22d421ee9959afc5396ed19abf45d9236386396f5d10b63a64a75f91b7d8c7176609ef171115d91b48d1163bed0a1f653a2ebb272b28a73de7aaaafd2a21ec71ee53a4ebf24e4e61f4f24e49d7646d8efb9ac347d8a711ab731d1616ebf31d323043c916f131c7e88b58e8631c5e98e872de374910f29d7e5d88b2ed6e6388731cb78dd568250c9331c2f565a1adda315))
(br 77
(k 6 9 0x9721d6ac112eb726a1d64a435153ec8ab4448ede5055528c94aa43486cd45bc54d223653c34869a27dcd446df7151665091b7dc96b2c7)
(k 7 9 0x1fc972d48b15945812e2a755ab0447c52e3e971158fc3da2b726a21aa718249c9d0f3988a92f9aa4b2704553c6cfe0712a94486a4a879cc8685592bc45392343d2f2a8715bc5516bf24697a8268891a5f4f2228dbee1a1ef4f50450b448dbee6a3449195997a2e2a2847d9d4b2a92aa8a1a08f1144aaa8275b695450844c7ca1a08f74e5159191b7dd664ac7)))
(br 72
(k 7 12 0x10f0aca3e4b1124a68c548a9413c64b171a27e8958682ecbf53c34d19a85fa644bd7ea711124d7f173462a4e5494ed4117f530a0dad7e93282524a12cd415fcd45d9170933685519506509bd7e63d664b1b045d765fa4c1be2f59929438a85fc342ee1b2f9abec7e8c729c958685f8a74bd8f0d9a868962518a39686f344a76094940636c71114bd1b3793246d4353afe2b23)
(k 5 7 0x1ef1b24a5a8b5919f6c11253ca5e1e6b27d829e1b3545646c7))))))))
(br 94
(br 104
(br 91
(k 7 12 0x2349296a2bc49b5e2a7928c0b26b8e891a59463f52528c928d72462a52cf488d2d5e2227ecc4d727a47d5e6b9e4bf87c8c5a94a296126b8bb4243cb5e2a1aebb0d7a5abe4b0b0af11e913c81a909b79558a9cd7e02acc45941a45471b23a47d221236352d2e234a50e291518a5246a09ae8928278a455e3f42463f1587887892abe828916a8d0831c62a92a457713)
(br 81
(k 6 9 0x12b1712abb08f8ea1c9392e24e956984aa2a92c5c4a9238a89392c9d7e911250a2929c53a127154952249c34927174aabca5)
(br 96
(k 5 7 0x912262127fd0d0e202489ad3642443d0ea53fd1ed3)
(k 7 12 0x8726caf15ebb0895790e4d94ad327e224a55788d25a955d89b2948d225a6d72261cc3fe86aaa4636578ff12aaf09ca55e3135d8439134a91c57891439ada644c45d2a445159789523626d36b86bc4c98a2644daed31ae8993144cd769c441ada647d5f233dbf44b95e0d7889fe830796ba4d7635d271156bcbc455fe44525455ae7924a8aa1e49cff126af8da548e9438a90111d3cc464e2771187a1da68f))))
(br 74
(br 81
(k 6 9 0x27c489093fd3f17222404f11f6917f87b1e54a972221e4929854a7714a1ef2511392cf5221dc4e52b404d71757b4c7b892bde4e4c498c5c49bed5e24efb7f87b98430a7c7ba4612bf)
(br 126
(k 6 9 0xd70bb7f95e2fd226bc5c48c244b8936990f042c3e26d728689aed4e21f1346c96aec7f926d384cc434dae5d8d7308af588a51a66f48d2249cf7226d32ec45c6f69b5c24d2329abce325)
(k 7 11 0x48c6b892d557f1348bdc21d2243d27092d5626f75f90943cf76b9cc7ba124890b3c8a7426be9711725cd7848a50d744cf24b6127353aec2450193a1e44dee2472743c44d2392bddae2444952b4bdf6d75d824d3621e9384c34438934d923258da142d55e80a2a214912be1a2447b9134bb5caf22e489aebb888f72267bb5c24daebb06ba5711296a689926af0e24886f80b4e4a8f)))
(br 128
(br 81
(k 3 3 0x8d11aaf22a5564a91)
(br 95
(k 5 6 0x3f9529b11546abc49e2a49cf792a4424a918d9eeb7)
(br 123
(k 6 11 0x11f258888dc9567270a72cc4fd0a5a821491aaa6e4ab79183d96a9b23da616e86a6c8f26eb38dc7410aa79188f15d14ca742c8e4ad7)
(k 7 10 0x8513aa52cc5b98e9b0972ec8f2de5ad705dbed4a14ad792a4e18257c8c60bec8eb4e2b3d27e4e92529cf631caf0856bc3d6e2cd821ae5acb61606b90ac79f92d87c45f60d78b9ecc116a92a3da61f6c71599296ad302ca94e6a71254891d4296a1fc914948552ace3687))))
(br 134
(br 107
(k 6 11 0x49bed1310a48b4c7b87da6c34cf74da4489968fb34d1e13b69bdd0b1114b8b88bb4e26fd22624b2344d5e44d76b7)
(br 95
(k 5 8 0x18e1fca94d88d2255e495231104991aff3287dc4522a31ee51a1e49522b7)
(k 7 11 0x3056224d0f428698feb13887f25cb544a1c1ec8f21484add129109d27a7ba26328e28510f5ba24e60ca852247b90948d1387add0ea707543a1e25b253ecb5938c123d2e44d092d5ee29c7b24648d4e46df685106424fb48b058e27c44dee9124e0cb117bc74478916090b0922247982b5698918b53c6371d246212852d6270f1ee84a456e9b)))
(br 68
(br 146
(k 7 11 0x4397e1a72389cc48e82fc8a913794a4ad1d889ec528a51417ba456612e698fb5058f1328227d1d88bdd368512e8d9ee5d90914b132571169a3c3dc599e47bd06261ee9b8585fcc5418d82367bd0523139c8f72be561117ba37238e976b7)
(k 7 12 0x654397e47c4442d1b4397eb71138788510b170bb5bad6371d22646cd325669cbc505ae2961f132fe1246d1348c851ae87976a553bf41a68f6b834cb3879761a6612edaf2d23d4a2471d1f62be4648da6d71a68f8a8a72442ccf2a526c454f27bb5d0a10f425156b9e415ea5889ee222a5878d72be2b2308495f418ac4d6f3d))
(k 7 12 0x69ce4939ee17eb18d9a71d1114e926af02dcc7aac4d0b15e63a4e7bc457e9116e2232744eb22268519442b0469ac511a287e96eaf10b1b2262de17391a69f98848e22f717e24d2358c6c58847bde22d38e86396ebf3dd229b1a685a261a68722a791a61953b133dec25883cb1cbb226af22ad306f4d8a689a1691bde22d7))))))
(br 90
(br 104
(k 7 11 0x80c9d099288796843cbe3ad313a424af9684093a21d1ed38ea8c4ea2a29446c265ac12265d90944e2a468a5085a0e9651abc1cc832ee170996815f1551c8c2942ce6b44abd471b1390bb9fa3f257893987c4e3ab722a4690f21f09146a512a21c9536abe5a246579a68709b6988f57ac45790e22eaf21d0246d4a46a8e3acb)
(br 101
(br 134
(k 6 9 0x7b8b18ea1f0910e55cee12a8723a809dda6ff12a52c519a64b91a5912387a54eeaf16e0ea80b4d0e164af43c1663a87b4d6212f0f4a8aca233b0871fe769311d9db4dee9b)
(k 7 11 0xff34ca30d37bc3c52cf245d462bca57bcac45d467bc7457857a3e563c4f78ec942bd2b92826caf8789915e8d41cc65a951ee34d15579fe0ee5190eff46869a1cb73dc48cb798911a2abc5b84d2628943bfc5b88943a1e52d5e518439352e23692a233b7ba965a10f2328caf0892150f1b10ed325669bde3b01))
(br 105
(k 7 11 0x23ca308f9597725132518a3176992c64a95236275661ef2d0db254787bc444791b49cf74cc966212788a369b7f89525aa324a8f5788f11e11ef7929218da6e3b0109539887a02652cc954389f3dc24e6288a031b4d83de227527d012bc27e621ef25809273dc9f88a6d1e202af518a713e0d7270def780a6d830d)
(k 6 7 0x26c26e270f226b30269e48527567010e690a26478ff12195a9486c4d6e0a740c349689928ca786bfd2abb))))
(br 126
(br 104
(br 74
(br 93
(k 7 9 0x13546c9ac4c43ca749e6a49ca2a5a2367b1739c248b94145ca78d8a725e2645da6ff22e4ad1b44ca98f189c7ce22568db4d1eaf0f650ce649911425464d43d8e28b2bd098984d6570f13b4bce23dc4c3dc5da6d7)
(k 7 9 0x26c5195f39c2449abc9889a8f673a1bfc9388b7f898a64a357c8c518912470fa18a350c4c28c7325e127f91726215e6f1b0732b92e23e2f2b0875090f9896745cd72310e51891a98874fd0f91c7d5ecb))
(br 78
(k 6 9 0x44c24f1d9189cb4c8ea4b233ab1c2464e14649c95e2494476bf353fce61fe879e2910e6495e275898650a34893c0caa3488eb27127609467391afc4e54b43e26d7)
(br 170
(k 6 8 0x424ff35c87b2c35e563fe3a4f4b187b4c639a617f0f34cc78e9ff2317e2fc73848d331c734d8a59e4b117639afdff1b)
(br 154
(k 7 12 0x226731a639a6c5fa44d712387a366991b938488e6bf2c4878e850d8f231624ac39d0d7f1b0a1ac63ad37f9ae1ae99142bf0aa69aec5da3eb7899348e8b712789a36bf4891d0bf39c6c31d2739c4d766b91d10e7511339aec51a2628c735fa4489b5ede21ca318e3061f138f994848cb34c48c8e1e2446396f0f2ec39b5e273d)
(k 7 12 0x45d1b1631d0f66096f1335c1cdfe1cd36488639d4910e6bb899ae3523a4187fa26735d8cb2dcbf489136b994958871638da2691afc8da26b7489170bf39c6c2dcc739c4d76246b18e86396f136bd6d3d)))))
(br 74
(br 93
(k 7 11 0x45ca796845a0c6ca094e8bc4c5092724c53a04e7090bf848bf23e2e4b91353bfc4ee3689a1214d1b8b909227174794127b174cabc8789988888cf62e24c813fe122bc38a2c49a6b09899171fe1de6b13109408999acada6d7078c948a24a44cd39eb5c4f4e6a74c8a09e29ec5c9722e89b5d46a5)
(k 7 11 0x13d21f31052cec98a3e5296323579af2508690d22ced5e34dfe34daf1721e508f734caf58c2445d096583dca748c9c92a2eaf08b28e96284e693c2424ca798bfe3629c444f64954126636f711729d232711651bfc4c4516aaf792a2e21f314cabe4645c8795e5713251a4ca70b355506878a10df551ec84941554dea348bde26bf))
(br 80
(br 82
(k 6 9 0x34c63b2c69a1c5d91d10f0945da72f1825b8c131d0e43c97b4d67130991325bc3cd763843d2b7bc25965dcc4608f76591348ccb0c74db4e3a0f769b047bb2e5634c699eecb6b92b44d7725)
(br 66
(k 6 9 0x16e6b8de1ff1b34c43bde2e1ae5bd2c95bde12cb10e16f899ee994d8f721ed32c23dcee3fd13136bb1c84909519410539dd03098991328d221dc8b1030934c84a8daebb)
(br 78
(k 5 8 0x2457f4529c6397f0918e4acb724e5b946bf488c718251afcea2ddaf25)
(br 170
(k 6 11 0x226b7136c735c44c9ca2b2357afc20c89b5d8e44d7610f3dd1591c74ff10f135fa2c2fd2218f136ba9c1ef0f46c4dc4d8e44d6e1632b0d732c4d760931cdff1b44d7f09)
(k 7 12 0x3fcd71af0f0b643c4c51a2c53a451d0c72fc31ce6bb32c24538bb32cb719432afe2e1766584d14659a6122655188dbfd7e17e8b122a789c54424ea0733dc87879aec709929d098d87514e45a454589afc424e6213136baeccb311325387f95eadd162e2fc5fc3c3b8ca5faee130d)))))
(br 68
(k 7 12 0x1454344893622dae8511324b2310f89b5d8e4c484a8c39adc1469184cd427e62146598e6b7488b778c957e9d12529648c59c6dee89844e8284ace7b0f25e87a2a43c4c94ef112f49e7b4189b5d8e3dca590f4adef0925648e1e15e519ef2b0c79dc3e123dc59c3c69b5e2f3d1ee95a3b256594124af11a645d4634cf10ab92fb18be7b4189b5d76a5)
(k 6 11 0xd72ecb113663848837926f18ec6c8ec8c3a923135f9ae9d1ae5d9964596226cc146829d366bb1d3a2fcbb2449b35c26c7fafd2234cbf84b041c50669a1e2dc84a4e9194b43e26bf488d36ba74cb0d)))))
(br 82
(br 142
(br 104
(k 6 10 0x1230652352d91a1c78a6425b1149419622929de4622a898da8c13d87a5b11439114554628e36097a1c3c4c93f46e4af189adc43d8e4b8af25a91b1c92a22d3438af34c8ac6d2d23546cb)
(k 7 14 0x3dccb2f495364454e085a7a9c929329b8d8429014ccbc1e54e1472d9894f80c44a29e3250a1a9d3188a4a8782ce8b2578c4c25b4f8090192c6d122470122644c69a274f9792144cf78da644bd1b44d3248d1392add42c714e4844c5e31312d97a22d74488d8c79092b4b41cd4ed397a649090f89add42bb22e48ca1c3e7a9291b0c7909ef2d808c721c42c84398d39291742bdd42cb))
(br 70
(k 6 10 0x1ae53a25011428528c6b94650b1c2ee2280942b71ae2be0235c95285017db2c658773ed17134612025d99542c1)
(k 7 11 0x89976b71aecb25e117135b92f65b445d96e6586bb2d2a21c9923c89adc34dfecb688c712abb0d191a26b7304608d37f8c72bcd36bb2c9b3d0ff1a65d98ed78892b2ee4a28c2254e9912211235cb2af88b2d2a1762ed6e1a6d765c944be9e9589ac15089912f4c946bb14226b0491863cbd96d702254f4cc6d762659653c4d60bfe0220c5b9472b183271465bb5da32d)))
(br 78
(br 96
(k 6 12 0x8317e69a462294e7d96592896a6d2313d53b4c91afe6a9126a7d84d94e508a15fcd5220a748cd61f130aa3ed2244d4e4d8c7247275fbfcb59fe9a93e17e89cd61f09)
(br 95
(k 7 11 0x92844c37c9e36f712544d1b41b1c7ba2cca91112af0afbec8da471d4055e4450949c85ce5fe46c474ca3dd2b1122e4d5f73918e7b8751a4815789abee4e31ca142cf789c9522a31fe8d87bcd62648cf70f148c6e3a46e024252344e1eb7)
(k 6 13 0x1123290a093329e444c4d3244d6e0ca9153889889a3a872be4a49cff7da12a322684add4242d2329cfb0d320323539f685212b74d92322691c943fdf691a8daec7)))
(k 7 12 0xee58c244f51e4452e53a448b880cd4932064a45e2254d1324c24e363c48f89c5d32af2261e296a132f4c9463c4fb88b5c44dee22e915d889bdc8b2ecab8f748c938dabd321fe57c2c8baec8593955626f751afc928acc6c445ef3b25a5fc2c516ab231239e97efb0a2d4d3b34e7287c5d5e2468babcd37f8bf12257ac6122c32521e69c5cfb092aa5ee424fb45c92a2f23579091271769ac5aecb)))))))))
(br 91
(br 101
(br 90
(br 67
(br 86
(k 5 9 0x4744548ac251d999cc508f749c3445906318e61cd271b23af108b142678d90b48d5eff)
(k 7 12 0x1eb233fcaf1431b15f330a528450ce4ce0f540c2d4b4cc40c252e47ca3a3f23236284d1b1c2c336823448f8accd5e3342130d99925858cd8dd55ee8303c62a869ff239f9ee0cf530cf230c691d6c284ce933de36494c51630d34468c56671d13991885a04af22e7e7b92d2a71d11e40b350d9992d21a969cc851fe7a95f392469797f150612253652b363701))
(br 76
(k 7 12 0x2fcf72ee5a1ef0143cbb86a6c80abc9ba36909ee2c4bf1e2f74d8b157c748e87308e9cd772f5098a136bb868909cd5b0918a568ad3c8ad45890ab55e1cc9324258a0d76ff23621e57cdcff0938ba4697c6e4222d7e2ed62f523a4191b3c576112479cc87a36832564c636bb7a823c3d39c3c309028311640aed8a46c45bfc0db553163620c629ddff213c55acd)
(br 139
(k 7 11 0x11d99c24f70a1a67218e90f1a31d126ad8492112e49afdea294809a29712e49ab59a7312e1eaa512e529947a8bb3dd4a814188dbd44086717e36cd4990b28b4354c87a4ce74f05f9cc6699d2652d76ff1ee4ac2b59a731624b5ee83a988ea1a4350681242224d12b59a73212436623463a224d11072b5868a8f9988689766a0646af)
(br 166
(br 49
(k 6 8 0x12b57a848790f336561ccf521ecd8d8bb1071b7fa4c88a1e7f9633fc2157656cbc5d962344f51f4ad66d4e369b)
(br 40
(k 7 9 0x4353684868a04f166ccc46d5a879093366650c66ccc963fc3fd095dcbc4cd364bb361625e5f99b2b09766ab43fd099799abba99cc87a122ed0f17f1b7a9150d156c6c398c54c63678c3d9a17f1b2edfe93)
(k 7 12 0x1e2830f526ca141c6c474bb8d8588f234942335531b3dd07530669fea91fea141d0c5099a2048f5788f434568fb2111a3eac4568facd4dccc19b0b5d9ee3366619d391ff1d19abb8d8f50e6cd0cd99a6e1e93)))
(br 49
(k 7 11 0x1fe28a8357a844bcbb9690f46cbb3de3a344a2c059a7aa945da1e25a8e94566d8c5892f5159b538d83eabc66c6d0f91a6c2ed1b0d1668fab14982b66f0d0bf3de3a66a243de1a8e91d4359a8513957a1e334b18d9f5362bc2bcfa2bcbb96a1aff0f74d95f1d508f508f2e901346232d11b1acbb909627bc742c6898091b68b354b71)
(k 6 10 0x86b3421e80a1a97669fe57887c3486bfc8da1af520286b3537231fe4359a7a886b366650d1b19b33258bf2132f1364bb36a673))))))
(br 102
(br 120
(k 6 9 0x21421f3d42a6448855cab314cc344891b4586ba2d0aad10f46d0a0832ac2ca18e70f2364d61e854c88556b444b9332668d4f891a669722d5ac5)
(br 95
(k 6 9 0xf50f594a6c4a4fa46c8aa1b4325323459231ce2ea91261f47bc5d220937a9f52e0cb293fd0d0655545149c6d16ad10f68a1a236ad236d14362a21691a5c918938da2dea99)
(br 135
(br 70
(k 6 8 0x1f4d11a2c70f5314fa4041f55ec599d341f58a295a32911b918c54988dc8d5e6b8449a2a539c5c359362991b23cbb1a262b1d0622a893d48d98ec51ead11ea68c2ce699)
(br 60
(k 6 10 0x8b9a3150af26cd78693526da2b110a53448ca62a3466aad1265c52ec50c5948598e7378ba94868a556898cd5156896353c40877989cc86b5d8a99)
(k 7 13 0x23c62a04b88d26b93648a1a26a7aa458e46c4db1e9a51236136a0c6e122e31b6898c62885454c53e891295a3291225491b344815d87ba1496c548a90a916388daa484d0d2d28696c2ce699048cccd19493314b438b8c51ea7d2241f666a1b45324cca1a677129e57c5c94a2e3392957c8e7a97)))
(br 145
(k 7 12 0x50480c5c4f936d11a2252d131502315013290113268a02ff9f84fa2ef514a4dc0494932d113ec58da2c808997a89f62abc9888362899295a2c70839fb333450e8b90121c62a169925a7aa8b174089eab440a62a2b148ab449fbd65245c9923b338690d404314ad4068223479998ad4591568a1c3e98a6895b2921a3151d8aa658e97)
(k 6 11 0x13310d454fa849a24c894ab48ab45012030d99cbc1a31529667170a58fa128690109995b462a434d112268c5456a962f53262435014c6668490d3d62e435313d5330b)))))
(br 98
(br 120
(k 4 4 0x48c91a2cff1764595ed7)
(k 7 12 0x1335287384a5c52856a1e12c710653490c74c2af1324393346d155284cbfc50a958e1e4870c2a15788f86549cfc4088b63ccc31c63a66998ea944367ef511740abd2f23212265236b9170d78bccd2318e5786945e124a4479031748dae799e863bd44763694845c8d8e31ec6a523a265ea5c50b849ccb18c791abc4c899294f21b4ad47542d79084c9cc18ce64b98ea51174185111f1799abdef0f))
(br 82
(br 135
(k 6 8 0x45c8ba3c22d5b2915a509ae166a12527d98bf4688a14a49bc5d6222f1b13323909ef1d023637170ca99908d70ca1ae8346c5d62f5)
(br 145
(k 6 10 0x23a8508bac5064d90e8d02c636f5948f534491404ad43a2c175ea568b18b9151850e15c8150abc6891d5688a8c2630f233a6d42c710e99843c74f5408f59482033343c758e97)
(k 7 12 0x2b65f4312997a2f33063c455a7ac2c98a02445015691f1acf768d4c979ae4cc42a5e8bc6e3a25e7315a8ea5c8eb1c4c95a92abe2a2bcc723684a528bd2dfa46c514d7a98929fa911fead35d0f4b133265175da4b2114b0e7156388eccd2e45c9918d772f2ba474e6a590b1fb451fb534bbde5aa1)))
(br 86
(br 122
(k 6 8 0x122b10bb908af22d0e13f8aa2c4ca2e6bc3d628d11a18e8d9090b43a5c4352e87824ce69115b9187349a2e36bf)
(br 107
(k 5 8 0xe6484ff5da843c859a4258c5652246b186c3c43d169991d42887a668b8a93348e4af1)
(br 127
(k 6 10 0xd112f8aa2c68897c5516c709922e2aaf0e6296d1247155788303cd2d3647d07236392f5da848d955264d18e821e471f50c9188b31e869927a24e5ed18abc42aa933995b12faaa4d16bf)
(k 7 13 0x13328729266c725e7bd4c2150e21a63a1d2f230911271b7b9630f0c7918871ee7313748d0ec7ad8c746c8dcdd2397a844b873879ee126912a4738dafc5f9622653646d0e4289b21c26e66a1a469791f43a2c8da5e31cbb1cc91a2caf9ea6443b462a2672f92bc44c90d31d0e25c794341e4d28587845532730734c8c642d0ec726a31d379287331e2b2f508971ee499cd7f09))))
(k 7 11 0xfa78ac443e126b8d7438ff31c4758e87589097ba846b9ee5f87d589a217657ac41531b39afc4cd178ebdd428d07d5486521ad70af8a8c7428855347a6b9f56209935aa52e116b11172661e27c8b26636a95f8bb46d0f21e9184bc8d3225b0f8b891a2c9923687c5d7ea91524588e9231b1528da2aaf9183d35c8b9332322e9387ac51af5))))))
(br 93
(br 120
(br 137
(br 94
(k 5 7 0x264e29b11d528991e4718aab44696a264918ab444694ac5)
(k 7 12 0xb53341af334852f8aab44789728d1214f3d46b1423a52a921c5a31523a6bc955a2943899a52ab48a8af9ea358b2910d24238c744f5558e87148c54246a69786f6bc955a669251faa111daa92f47d4335e4aad5290d09b8ea844359aad5aa64688b51395ab463a11ad113356a95fa334b586858d2150a94978479163dd2daead928449747114b46ce456c94224ad6694b57c342850214a4544bf58b17))
(br 133
(k 6 7 0x3145e8af62cc45a915568d15e85a92f68d34bd62bfc2661a4355a133356892121b1714a56ca58acd)
(br 141
(k 7 11 0xa386ad4c5294928b586892a9441936b5509a22c52f56c7414b31906a52d5420838aaf4b56891d2c52f12d39d2c90962835686325e7324c4682d4d34d3f512a30d28362bfc4ca2e97844ad61a23ea1a944cad55a2b4106554ccd49aad5a22247fb44fd4358acd)
(k 7 12 0xb5242a51a25e8b14bd5a24aa12b54a2d43f62a990e2bd43d371d16a23a7ea94b55091723a1e62abd2d5a247423e7a4be3f155689e8aa9f8f31562bfc8b887b450d9a8a18a858c75250930de90a2cba234633c87958c555a23a7ea85250f290ab54a57c3cbfd0d43c46a9a569fa86c5d8ad715a6892d83838a9b3f8791d868d71af0d25a4356aad344459feb1b162ecd))))
(br 135
(br 137
(k 7 13 0x50cfd4ad351317e848ab4628b53455a693066b1b1ea28660cd51d8d8cd152f52867eb1c122669c4f5a19530da38cd3d462b1d0d498d1314136813588146d0d41848ab41e502c50f2d1399148ea2a4559a25d8a712122be7260839acb398dbd6a699098c76363f515476a621260d4c53a667186af424d5a24d8a4751512668af44692e49b14e329)
(br 102
(br 141
(k 7 9 0x29c86a14a515a4d89968cd447926c50c62248f29a85ccc47d4ce607739ab49b49ad41324db444f932c539857b15268d2529684cc2c52933533990d3d45aaaa4c52d7ab46e23d4ad2524cb4494932c5216294ad266a6732bcd283)
(k 7 12 0x35e8649a64315272910629b2d425362b4c53455e24c796b90921268a3484ad44069a7939d4c4b51f0e6c512b9aa5ad7a98c7a1c2c8aa0e2b515a6856c551d29b31baa5a41c2d48d689a61213248c3494a1aad18e948a727c96a64e6d110b18f4d3c8c74a612c5a78792d42634d3c9294361215a80d36a64c616534d8ad3450d1124088f46b155e25b534a4a9c34344c5a9857b16528d047902c5a69e5af33))
(k 7 11 0x94c546bc3462a523d43cb5ea60c16ba34a514a5788d6bb14424e6529ae838d71aead1316bb169a7999cf46ba521296bb16160a5509435698b1d0a12d4c64753250e2ef58dc84474fd2b54a2955e294b5305364ac26d2626d071b7a847ab4f5435aeb1)))
(br 90
(br 165
(br 127
(k 7 12 0x8115a478ad435367912e1e51e45c4c2f536a313618aa3958d1315314366663111869ea26da228c99628959ea5d2130d0993c9472d5088f19a3ca6468a355a7301a58a68a63358d9338aa2e9691543450cb6e218cbd18a86c5e8a83)
(k 7 11 0x28b2d2f6164b4bd8d93346e1a9b08d2f45ec6c8dc353617a86a8d6f22e4b65626292a6e164f39c2445c68c56a618b0b45e8a28d532b420c734c8a2a1431a2546c50734f87320d3629a892148151b46362f4b12061acd0738b909a9896d161626c2a69b2659a7309b319322c62e831321330d3351222ecd0d22f93639d350a3451aa38dbd4a291b15a66d4d0d4c92551499c362e4950d13626c97a2b457b13))
(br 150
(k 7 11 0x1424dc6c509a285c2426d421367980a1aff2163d43ca6e36284ad1264d9071b15a50906444c626d272b12f5095b337fc840bb455094d12599d15a25290d046d7d1245c9941c6dea4cc4697b1b2170d4d839a243c90d44a6c4085d41a85fea30f25351242c225eb4d2367aa1a994d80d52b42e9b530f2408892067217413673468d69b1b688af9fe86944479e490a655acd)
(k 7 9 0x1371b11b56c244c8484a38fcce2aff0418e6c546915236455fe9945d5a3457b13256909171217fa6626f518a4cd134784c6671718b0b44e8a40454e3e47ab447e66d123e89a5699b15fe51444a2b010772391ead1154d48e0a246d1662d109f11e99112a3af89941b1636cd)))
(k 7 10 0x266cd29424b3333512bd1ea5e832ccd9ad114a4348f42dfe3d485b1c99bfe4212142dfe651fea53c849aa6ff2a70b21a31e2a0d23cb1d4a21a631a32945ccb3366ab4998ca23745435551177f9ae8e9954614b8bc6c1a273a68d74c8ff0f6d78ba8dea49439c24ff35c32a4a46deb210d76891d4c9e55a1150b01ac5db198e66266172f2168d90b46d0613292c6d0ba191b4bd2599c854aa1))))
(br 89
(br 141
(br 95
(k 7 12 0x4c4448fa488999a8cb0d2264fa028e9393c47348c948b8934c90e4bd35455258991584ab43e93a213151372548af42749326626274a321c7384b14519160ae39a455a146814e850ca52d4e427421d62a93386b39d4c508a996984496528b8b19366b4ca8cfaf50f548952136911233150439c5ea6404c52170945d46cd)
(br 120
(k 5 8 0x11d26c912b41fb0f2b54ac50a245d4a11232a9c45d0a1235532a8e1a1bd5a112a31858acd)
(k 7 11 0x2f489a9454e2660b142158a1f48560bd44b5ea4e52d091b1891a7ccd0915242922a718a1a55b41a9b344e95a4c51d52889a142971198a957a2431d4244d6a713628c50adaa90152941629093150d9ad4d9a7911d4393624484a6d3a10f1d4255a0a9d3cfb2d7a91523a6111d2b50a9b52848a7443e1a10648cb4fa43c914ebd582a1)))
(br 133
(br 135
(k 5 9 0x115212c50948f1a6d56a698a0209da7d358acd0e64793a26254ccd96a1d8ef5)
(k 7 10 0x15ac5226bd3d47b9552b47ace6525eb345e8ad8493155501155a9ab59a15ac708ba4696cd7acb47a8a507345612ad3d58ea107d6297a20432a459a27d3a3146299a5ed54194c5669eb3908bd4d9a849eaad4b892a12ad0a5a450992af4c51178698acd7bafc2b48ba622f448ab6670d899392944e62f0d1ee3dd3e44c9d9cb148b95596ab59af1))
(br 137
(br 135
(k 6 10 0x4bb34c735c21a94a5cfa4eb044e94a24c896698a7ad6c284fa1f44e8895ea9ce69987b93a849ce967b0992f5fa1155ece4d23d4bd60a6c1f5fa2761a2831535d5a305ea2641e50f0d3c460ca58a8b)
(k 7 11 0xc18fa5c09933bf44cab5422b516c7045e7a7d6697a5698a136fd2b542f718a66941ad862d1c970c53368e8ba5832a449b1254a52245ab414548a6e4abd11613a8ba2a6acd315eebf2724f466a263a6b8cd2f46ba742b57a628610859ca9d9af73d8cd132911ee99c744cab5362945162e45e1acd22a6bab42950656b1516f1))
(br 77
(k 7 12 0x3dc35d0f3ebd44ce02879fa6b9258e9ea9d078c74f247542a510e284794cab4638ad405ee31d0fa787a9fb0fa0886bf4489153f486a2b2f56a5c86bc666cd21e7b89124a892144a65a609ee7d4b8992b5e2bd)
(k 7 11 0x19af71ae529ea2c4a9112a52729d66c3c2759a53cd709d6b96c444f25f89d29d9a7387878a9478b358e17a43c748b90e45ce6cd7b9ec878879464b9ac27c918698a2749125d5a5b668a123e8323e304d69713a60c3dea4342dc3daf4b18a2b478a94528c75686515a7962a1e3a2fc0d2bf3061b0f7a8ad2670d404529229c95a296ada7ca44b8ad78c5c5051552d5a5f8ad78a1d9a8b)))))
(br 133
(br 81
(br 95
(br 102
(k 6 10 0x4a58aff062bfd324357a0614cbd4c594a0c455a22661a1a33945c997aa44344c59490d5e9153d49d435333f0b5434f53144db467209198b46c62d462a3462ca468af4688fa3fd8a99aa8d12d6031b)
(k 7 11 0x3c5133fc46e2a898869f5fe274349f468a34994dad44ea262ab1b13e7d7fb149293a78848c36268494b4050d315febd10d4c8815a91b45c54ca44367e09e54cb636993e86134481132912533f0c25090268a528b8a94cc6d1a4e53af5))
(br 80
(k 6 10 0x10124421c9cca44390994cb58e083a682ea4483969f4849392665a8d68bd40ba409e34d0e640cb5a2b509d8484cc052b7f83c4d14197443a748d579374340e6d18da128d275eac5)
(br 98
(k 7 11 0xf5434cd0fa52af43fd0d3d602334f50faaf06b4cbfd3e2bc8dbfc8db34f51ead141a341f5ea578ca234a291b7ad34e61f41f5074d7f8ff3d61a2029ccdd4b4e9391a34d1a28d1a2852569ca241ccff3b9069966ad441886cc44696b45578b57f8bd5288d22446828a14ee44a7c22d1268a0d9af1)
(br 104
(k 7 11 0x999ab344c8998dbd420cf596a9a1074d6684191232cb5092028b873a6bd49a90a22a849ce9a204899cb366e2632d1394d827cfb15848578e69f4e5eb4d0af2147d4f834d550622a9cd0d318bb3420d2539a122727d0d28366af636b51315e841932a505ac6eda294b5aacd59af1)
(k 6 8 0x4343e91af51394061ab51e25a8a6ad4fa132b57a8f12d61a25cb580b34968c722639ad64a3c441ad61a4944ca4a52cb496a6266ad602bd)))))
(br 73
(br 94
(k 6 9 0x262f10674dad478b1c970c7918d116a99c35e31322684bdc3fd094b9097bafc3296a2fcfa2d6022fc22536b586826e36b5455a2cd)
(br 102
(br 76
(k 6 8 0x1354c58a7910f62a5c4583bab636879eebf15a215a2f110d448aac6c399030f6289b237213c55ab5)
(br 139
(k 5 9 0x26e0e657cdda244cd156ad4bf09f6295af11eb0f)
(k 7 11 0x21e5f9f50116af51e25a8fa3c47d0fab5aaab4485315ab148d819e7256c6e6e5f8c52b5e2d111a35cc53c9e25f88da42c511b3ccc56a13e41c6cf12fda23f0bf868d709145afdea1627d1e28b568989f48b628629eb393c4bf68ca454d5a1f5013d43eab4c587886ab4c57884fd5a8b5f886a62809f48931490a0278a1a1a6aaad5a897a728aad456bc5a287)))
(br 98
(k 7 12 0xf143cbf16a638f54b85aabcd79097e5110990a260fa9722d7f291ea6b90f3c55f1721e9797e22a84a5c91c84bf7f8b525c4bafdea31e266ba645689731d4213142622974cc9ca4a88a2690abc9c90956a031b5a8975f8af1b50d27489ab5e23d46b94384c861e87)
(k 7 10 0x1eebf1e222cf73fd095fab4899fe4d8ad25d0f438673dc39c245fbfc7babc4b55f1708a9f55e7b86956a1da2b511a0faaf14d58c6d6a25243a858e2642752222b0d56a2c5a93a56c6c4c96a408b58d8974ec3d7ef5))))
(br 94
(k 7 10 0x31c4350656a5c9898e345e248c735a83ea632315a80ccd2f2f05ac9612f70af8a8f71f52e1fe86a0d6a1065ac35e31307346d6a514b53e8b58088d03ecb636b53c5a22d61acd16a454f122a78ad4cd418cd4c61e44dee4047d0835ac343ec952ebf)
(br 102
(k 7 10 0x11b4e468a1a56bc5071ae21ab58087d35d0d56ccc9c9458da0c2fe1a7a8b12943d50a8d6882c6a6973c55b291e254d5a54cf52b427cad8db456a2b4468f158ad5060fab51314ad6ad14045a8b53c4b1aa9aead99d348987aa3444ad4e622ad14c41ce1ef50b59cc34a63d486bc44c61ab52fe5e0f539c3dae99)
(k 7 10 0x5097f250c750b445f92221cbf809af0d22a92a12455253c62613222cc74396289c55a2ad21e4590d405823fcf16890d1091067d928ff86b040fb1b41852e2b0924b3199b469a4c489c3444e1ac14cad44ba4646d0f21e4ba0d0e2d50f2368ac8d622473f52cc789913133230ce1f4b541c6c91c3c5a93a46a5d7ef5)))))
(br 137
(br 77
(br 95
(k 7 11 0xcd2d44e89d2659a4957a21e8d9e31d4940d59a8ea4ad15acc45a91b8a92f46dea27448a3b1b928bd49446e4ab5988cd073496367baf446e4ab5252979299c92f4e636f5aa9f428c339227d7a843e12f54e892a74439331d5aa84264bd48a7219a5a97a4ea8e96474afa5f558d88ed7c4a525a5d1dee274b53f45e9395a9a494b061f0d)
(br 120
(k 7 10 0x264132a18ea941444be3e86a1d16455252e29795d32ad0994963a10f1d5a88fc55255689923443a15fad10512667a27a998e8fd11b4beab1d5692f51442bf45ac75a225e9c944b516a9986b3427441a154e4c96a15e995685a90b311fa2d63a8ac7da2bd)
(br 135
(k 7 11 0xa51a234672f521ab515a5a97a7ec54989a2265ea294f221a995ab34669ea1a2ad2749488d4cb34bd21ab59c84c54a14a794cb1c2658ed121abd7e94c7a8fd264f5528995684690afd6891520f3d2367ecc4d11392896b0d5e9a414335143157e87d12e9d7a89aa2afd13a5e91a54cfa5ace61ac1)
(br 90
(k 6 8 0x52c43506c10ad476360fb1b10d569459a4348acad835f056c6d0d66a6413b25474b23fc929a31b22260c3506bd)
(k 7 10 0x334bd19a5ed149d11f13aa14891f418f50fb152855e09160c7d2f4b15a7a9a2868c113aa35086b13a8689d5ec7d2f3f0a51a2ad2f460c563e1fa2b62a7d10d2b5fa434ad8aa64d146815e9956c54344419f50e20cad4cbf542c71411f4d166925344a29f57a1f4d14a43e9a34546821d8e4ebf542f7)))))
(br 120
(k 7 10 0x15e831a31d2463146691ad1a5b5c4359a0caa75e88d2746697a8310692a96d76284ce3aa52721fb4b6bb143395ecd10a9c9228eaf5a27b1127b857e7a65106a5c35ae21acd5f885294b527a94a3acd6888311757c8399917a5b5d8a8b19a5e889284bf22ad148897c36724348699489284bf2a29cb463b1b)
(br 95
(k 7 12 0x6299a5e8a7234c5334bdaad5c6297af716a6293a275222747a93b0d3fd293e9392735513a86cfd9a8b17a6693a9f89d2d4494fabd315ef2b129488cd3f43e98a19a2f86a0c6697a4ea468f4b2562752256d9a109aaa344753946b149d1ea62b365229cf7122934c8590932c9f48324a68a457b1b)
(k 7 10 0x3dc499ee7b19a5297a6b1063de56c50f75385910d31d068b628c718a0fb457ebdda28d145688c74290e305ea435253d53a1ec8ecac6898e8335d8aa1236918bd1fe86a2c4c8d15ec6d063dc68a2e3a3147d08bd2d8a9d4740a23ec6d17689172658acd2620fb1b68af656b5))))
(br 95
(br 127
(k 6 9 0x274b50f14e97a2ab2d069538f149c756b3117a4c5555ac049496a4a62e07d9ca636b4a43e87d66d5532f504491b09155849f460a64d619a8d5392b4744cc0526c5)
(br 77
(k 6 9 0xa1264689ea8d262849314764a7aa749ca3a21b3128932b50613451a408f5346522d50d34501288689ad0d06b409f532cd132345224c50d3451a16a8ab4439cc4fabd)
(k 7 13 0x1172648b8f192a7492af417b8329c93398b19f44a4e6c51223eaf62b0902047d235a3171526291a4eca4e62128d1f41b87d235a31711a5488d09ca5e6b24da27d8aa66c6f51a20b54491a4e9ac93288c5346521ac934c88ba1226b5b515a28d1fa535a28911214522a7212933984cb1431533551412658afd0c54491a3d5154888129a505455353562a248d28839a34915e896bd535097154cb46c6cd)))
(br 120
(k 6 8 0x16a9b0bd7eb444e55ec505ed558aff032ce45aa6e1a4d44c4657ed55a255486ce58acd0cd86912509250ca5ec35362f42be2eb5295a31d)
(br 90
(br 104
(k 7 10 0xa6895d362a7d0fabd25aa590a1f48d22292af4e69ccc45e8a69f43eaf62b090a5a2b2d8b92d057c5e574b0832e89f3ec541762b39a6bd42bcb69ba464d94d1365b4dc5ec8ce645cbd9c881224830fa9b26eaa9372f8ac74428fa204892144286b4f9454567251af8424a27d0fa4250a0c75f449cc57912419634ad393ea069a049a69f4855e901474469025353944880d150b6306b44abe2ecd)
(k 7 12 0x1013050911d3e843cb43eaf602ff1393ebd444a1a10e837a88522602cd21a7a896985394560214b30cc44c6728ec341863a98c057a2727d162f5434318855ec059a9b07f9ea8780906a111718c3e91295c544349d35d2e8a5552b25715848aaa03157f846d54a6cad0121aa6ce5ea5643990b212d7392031510e454ff4cc8e3a164a69f4404c2850519f8c6890c627cd627cee41a659ac5))
(br 80
(k 7 11 0x1a32b2627fa135507368c74849fe3de3a8504e55f4510a91c764a8490960a74a6a5a84896974991229d6081159cd6c8ac8e3a304994e65a7d2524c88ea5b638ba35a2f51173095b3052f4c9a21ce12425170e6d17a88ba2484a2e872355e3fcf51eb01087539a24cc7646c5)
(k 7 11 0x3d419515809eacd19a5e8bd3f4cd454fa7a8f50855ec761a3348e90a66a2abd80a6c669ea335073d6aa3d53e3d602184a72f440692aaa663ac505ed55fa2f63a09b20cb7314b51d2533517a8ba5345668668e680a64a2c5dead1))))))))))
(br 94
(br 105
(br 127
(br 104
(k 7 11 0x5797646d1e294c54cc749782c4e22aa95a6a7e364bc2564f1b47813e79a487d9caab1b09b4f9772f4c821d6a9b0f21e52a9f60c543588ba233b292aaa631b4f841e73230a647cec4c63a256ab1b5786b23c78cc4d71338e92f8aa37554d858a27334bc2563689cc576fd)
(br 98
(k 7 9 0xfb22abb10911f335dc1c78851cce0222e7113e51a148997e998ec6c4f62a28b2746e2e2965dcf61227b2f7dc44518a327cc223b514444dd3ef18b8a52d29f28e1214b46e629f4c89f2949911778a5576fd)
(br 74
(k 7 12 0xaa94f80a6e470745c1848f265064889923d3e22e7d93e715d8bb4cc39976a9bee031b0994d8998993327c41d32bb8da12fd1e226c4f9465d9594db0421eaa3e9332d6b31b80c540e248c5e7206f99ce536245f62c49b1846b977090b635977177e8555226b2aa9b117a5aee0e1f6a30b67da7c6b8b54386ba0333379334fa6c4b5334faed830d)
(br 128
(k 6 10 0x10735c3ee224450746c60a371508fa5a368387d60ad5368710a3ed3310b1baa8852349921afb11eaa9f62a21c3eb0491a367f5aa8c2d5461128ead48dc5532bf)
(k 7 13 0x51c6c294b5438b551c44428994454a44d2f5ac7451911a296abf2226b97e1aea57e9070fb2ed4b1112f88c567a890857d89f7e9821f6a35f80ca611f6720a34896355838a311ab112e911621235551985fa155469226f1f583331fa35d83090328fa42cbd822ec48d5622fb1339ca22444b18389f60ad5370d)))))
(br 145
(br 77
(br 134
(k 6 10 0x25e83b04474858d86f43e0e15537b5d8221e4fcc5fb3313e808c16b93324c9f4750135ca24cc51c04d732c944389f11b808ca874288727d82b5)
(br 146
(k 7 11 0x1012ab1d25e2fc973d8778d9137b9cc37898c1c98c4501968873056a9d021c938dc1e620f67e9d62641d112668dcc63a5541bc878dcc6026523a43926202879887124c80a1cfac722a31d150e663bde22d7)
(k 7 10 0x115979824760e88cf42960e13251a962220ec73c41e2875296b1b8e86507320ef1378733c532957ecc418f55454b588896c760e45451824cca995fc763701051c565e1eca2a762249d1d23a93c56362266b0e755122428f14acc5fad1)))
(br 107
(k 6 7 0x89c944b9664f91d494c74c90d31cf71112a3e83462a86a553e4941ee5f0d0659293386d840826f4a90d3ecf566c1)
(br 87
(br 61
(k 6 9 0x1250fa7322e92c343eb1c0a7174e9011f532444fd448f1101a5a760eb3073274c792878ce5018b85fa0f1b20ec73c4fac528a444fd46ce61acc54e8fd0fa62c1de2d1)
(k 7 11 0xb33441ad3a63c942fc89254c529889255321ada2fd0789ad0e274344c578cad270701f5a21fc7d1dd8af19587893a9335a8c0a6fd262992fc4a946c52cc254e2475326b4389914c51b14a7912b33453e254d12b6bf0bf2c8d1589ad271b))
(br 82
(k 6 10 0x1473130430a624c9827346c28d2b27dfaf111d2552e3051146d3ed11321ed2b4b93e27d2b222195a31d51b14224f63f462c443093788994262929963a48c6cf143844bf444c4444c6d3eb3)
(k 7 10 0x97095b14d178a8c3d92e25566315461ee1e494b518e8da644f91b51832c6cf14cacc998c74c84e98e7b9d89f24aa326636c513e4e946d18ea1c4f90743513519011458bc349518e1ce361ee27255f8fd46c9d12af108725e668bc344ce763de968dc956617f1d24e78a8da291)))))
(br 139
(br 107
(k 6 10 0x1fa14e1b3b05b4e8e72b13220c9560bec52e1a276a5cb53a7b1fa444f6af13a2549d328274a52b8fd3f9ee960de20292da52d3da743092260a230d9dacc2bd2a315253f42952ac19489524e1abb)
(br 82
(k 7 10 0x13f110e68dcc4f1096c467a1f652cf7472ee4a245fa891768387e9cc9192865988a32367da7cbb13e5dcf5821330778a548d941308874546588895a8c30bf5e2c507ba4e562663a2655e24a9ea8a3dc441cd2ac14f841a267dd1c46cf1274de1f5272b037cacca7887d8dc7546d1)
(br 87
(k 7 12 0x18afd28c7ea0e518c52540b343676714abf4629a24aa8eb24b0b3928957e878a54c50fed15190746d0e2444ea243ea1ea3afc92b444e53ac53d9748d9254050d3d89ec54b52022768e5dc956646d4507ba2a75a22249d07f51a358b1107d3f8891f43e9f671a28fb0fa7f0f6518fb388a33ed15a21e30712b5fbf43c4e23ea8d8a1f68da8c5d9e3070f1869323c46b68bf52a93)
(br 67
(k 6 10 0x1114e5010fd494518a32ea233989a127b0892ea223c57e3042cdfaf11322cdfa60d0c96166fd13a78d1c1fd7e3c567113dcec5992a4361231462a4e3b1b07992a26fb)
(k 7 10 0x215a2344c14aa7c184c14aacc4b8975988ec6d0d5191121b1b4f89f236a36889707b51c3417e7b51a3af1899f424b3d10a894f844449a8e1b45147404f65887137c957e0c1a290a4c64a9f24a78a8da227415989ce61a28ea398bc45d9faa393a78a7c46c9d3c53e10d4964e9d519bd2a91)))))
(br 151
(br 73
(k 7 12 0xd10fa46d8a41c8768c7483a2a3c4448fa2ed327dc458a24e8dc4493c55a2a50910f69f3e8612c52a27ca562895a3a5d99493c6c4f93b5290e8f68c248a92a4240fb557ba5711047d1cbb84bee4a4551109f2d6ab1d0f6428b547c25a224b091f71113731dfb1b988aaa5b251e28eccd0913147ad45dbee1a9b042a3da2588d18a89b3f44dbee1a27a890f74d839a6cfb254341fa84cde567db1447b4622d7)
(br 79
(k 7 12 0x314d11a23152513652b464e494c111ed16bc54a2a364951b448612644b64ac11152ee7a95a3d1b4a83ee6e8d9448d9858a26e93c6c26d1b42a2a5851b939768f68c24316123edae2c4c117e910fd305ee9b07e9829b7b9f6d737c346b9374d84ac7ba6e6f253e87b93b25448a5c94b58683e88f44a944ca8a478878dc247d8f6d76289b1ec93d6cbb0859dbdc4b54a9d127adc6da311)
(br 61
(k 7 12 0x21e27471338687dc4e4a910b334522bb166d702c9f4688b29b8e976344851372514695488435154dac44eacdae6f044cd18ea5cfa1d42a4995f909629a31d43844c9492afd2206584a1a689d498a1a51e4a9124a68c75362cdaf1118a2cc9b929a2224d1489313c419622c512e78b463a1e2970f14bb1483acd7644462a4a68c55aea5)
(k 6 10 0x4ed1521b1b44421b3b89a2222634622426a69b10988bee8e750715f9121f6b32952a68a448894a9d90d314bf8d8444ca5ac942d6230d1e2d14dc7452cd6445f643468a4a7dc4536d7))))
(br 79
(br 157
(k 7 11 0x7ba4ed147c24939017bc344a87d92b47c941ef2547b461226c92b5e1ac111e0d14798af79589b8689531484c343de6ed187bf46ba5a274316127ecdcf19583167b378781e51ed13145f93a1828747c942fe5a5ac364e3451d1a24490d314ce24a9b24ad14784ec950d3dc9def110b34a97e1a2790f27f0674aa4e6e24a68ac41270192a1a952fe4e49c62a4aa54450f1b)
(k 6 10 0x12ac1959cc16e56255f693a3e4b091ae35e4a11e60c24af0d147b5e564f50113d47b440f36147c964f1522a9689d14592d2e4e1468f15e4964e9d3c6571104da3dfaa1898c45f70f))
(br 73
(k 7 12 0x222294d7b5c9c529aebb0d75d884bdcfd0b12564b074dccc35e2a0af9ba3e127e87ba6c78abe0e2c4578af68a8c4e8e678afcd788cac23e4e6b8a32c61211f0935e22fb0f7868950f768a3e1243426e1a4a98b0f7e8fb21e5aa3cb124af731458893a3d0e7bb445a98a928af3dafc43d0e495624344dc94d17bb5e2226c869a2b107d315714cafc528af21a9b3390143a56373b)
(k 7 12 0x6bc4c44e726ba02212fba391352a3c8794709652c4e4a86b0422486a6c57b461e26c8d2864b89bf40e244a449b3f8c543525b7a024e50131e661fb314948eb154b1b141555fa13d44a9480ad452b4452a8a3c468d168ead9aefb9690110d4dad5091323d91ed18e847c4c26cd747bde4a11ed131447c34a38566029b60c964e4263711)))))))
(br 93
(br 125
(br 127
(k 7 11 0x1272522b29528c5652a2b4d147d5e671512a12e4788f51ab6af2d1099e82263f0123ead969011e467305094b4514c5b98b5516672786cbc4688fa5e8d8494b0972992b638a88f28c4d9c4890a3aa92f52ab44b8794987951895a5f732569ed8c5794e2d49947d4ce619ca323d069596c441a329095ac95552501538ad2258f338a89b224534e63890628c8f146539c6629504aa9cc7aaab65b1b)
(br 133
(k 7 10 0x4a463a5b0925296b5c23d5a68a5a4a52d86b0435e5a12713334d786cbc09b51cb662182a515e938988314a2958265126791621268f3cc544aa5f2d6b8c10936bca46b8c1244b1a3a3c58b1e1325051cb66224a8f31e12496264c5134bdaf11)
(br 139
(k 6 10 0xb30256227959abc59a9444cb35285394611e8959c6d9a22260a0c8f6b9bc5692d46d4a25489ab49288da4b314a895a2a3d5e4b4455a31b668ad495152230f4b5ae93)
(k 7 11 0x109212d712286879898a31628f849092b44247958a3daf251ae496271122226c1de36cd868345463895a7719a52a5e260d131546569dc86a5e124951112d1232556c24479324b458c255b0d6bcbc888345831512260c364e28b110b33cc944896260c3612042932b507992a461b271a21cd292264a628499cc9b86c265e9f))))
(br 120
(br 104
(k 6 9 0xa311556c4c49a6c8592618a9389abc3f4a38b8ba12b1710f99a7d0ba388bc4cde1fb131fa4a91f170fd4a96b1b49b3483897c5532123154755a47433ccc98c6c5389357c4dfaff)
(br 98
(k 5 8 0x12aa71334f8fd5384a91b3345d46692368987ea544adfb138babc3c869185faa5)
(k 7 12 0x9129c97883ccd26266169b11783849841d8e1699c1c49a168b9ff1b9688da7c83a6446d137fa9dfa44d0744444d4e41e66ff9e899a7c41e8e88c2c5aa669319a46d1141c9357c5e1a9522e0f32d52857ce499a2f0d09949a171589899a266f294868b14ca4d178e9152168f14a5241be673d8ac7c46d223c89523a969e5322547953d55fead)))
(br 90
(k 7 11 0x254d122245da2a314a4d99a26ccd8084f93143d269b126cd4a8cd08566936a368c6c9290b68889c2d3608949cc449c040f33346d3e49b459a8f0de49899a5487a4c1472d98c2d3628c4f8de49a144aa659b0d047b462a28d1141c28d2e83a6e1a146106479331b26707073308f3114acc41cccd4ac065aff)
(br 135
(k 7 11 0x3f5071ae35d362556235cc563a644352e46c58c360e63c2462a1a4352e63862b1d29435ae6f1312630d4a884c348698e46bf50789d1c314d19990751e1a1e6369f0fda49599e87ec24af35ccd9587ecae5212a912bcd719afd15e6bb061a2c496a1a951666888d4ab3637171ae8a99b0b)
(k 6 9 0x27d2f21b1722237cac448a356888c25174a82ec1c9921a4abf425602ad0795692ac199bfc568af35d0988835d5ac752899425ff0b)))))
(br 89
(br 125
(br 141
(k 6 10 0x4065a2b5554cc2d59b0186cbc2bd2651433a4e4e51456abccd0794555e4059b3324d0e2bccd53c8cb5a4649898a8a6728d4a0f25aa1c5729c80a4d5e21a98c3c8ac059b17)
(br 146
(k 7 9 0x12f99c4c23e33a7ec709025e169b99885cce2642c2fe164f8792d4589950f4784a8c99886cb676276ad23e99a2a9fb190b11356ccc2fe8b15aa84ba6cbf0bf29443a3e5b3b80abc3061a434565224ec5ec611e4ec5c5661b2f8082b4c186cbc4f90e8f1014e879609ec274f65150d4389d2fcad4fa8e8f27)
(k 7 10 0x2548bd5caba021cc45e4e89a3d5b15226147470912bcf637c5e4e91c344059a21aaba8e1244c848ad86a02979991342501122608c14056a62c364f2f25a47c56c2e1221697c254628af1454498ad05756d5e1614e8791a2f2d5793d14a9ba132d4c61f11)))
(br 133
(br 90
(k 7 11 0x8d9460954c9471b236479470703eaaaafa5c465b310a3d15ee514a58d8af13e1ccc2a31473309b295471b98896a121f48957d2ca2bde2244c8493657d1d83250a3998a319c9f8d851cc44cbc43e88f44c443eb055e44499a0e2646ca366c348897e5284aa64a326628e372514b4488f4cc9bc6d370d9899b01)
(k 7 11 0x19a8a9e42a6ad499255153135c6b95b0943e2241cc1097cce1a7d15e3de2629ec12b5af251256ba269991a5c28c2944ca560f2d9898a13f1b0cd8d8cd83ccc8d94b272cd83c5c89a661a2668ac4d5af10869e2ad0f71113a78c1d5e2131187884cb4244f61a47d2b41ee96a2a462684c95ee49488c24cd24a24c913d909568954cabe360f157cc4cd1e27bc4ca3c2546bf))
(br 141
(br 95
(k 7 10 0x7f2be2e9121c496d61f4b566a7c0cf2f15a80c5eb621c97a6cfe6f09b11593a4440523173d8f74f8992449d901a99fc2be2ea9d6d0f1122e21c73136a32bcd620e6f1252d53648a1cfe19b1749466941494e69f7bc8c28a92a44cd7b82462e929c43e922ad3f9452742b8594250f3b0c54c5011e22bab4b284c5d5e93)
(br 90
(k 7 12 0x614f827caf4aa64a3146cd9688528c4c90a66a263b31091926af44e7226c7d4f91328c27d3245d23519866210e4fc8d832511d4393b08f28d9b17378669bc264c1878a32663a87918cd21e8910e4da144d95e994993b48c60d3d0710a9b051944619888f7889b889f53f0d06311287919260f792a254a20e2146143cc411e52cb65e3050d2b31591c9d361ee43a263a21c8ea141bc9347a259b01)
(br 120
(k 7 10 0x42899a161a29452a827f5698a2eb312235510798cb499c352b3b22a4569226643dfa9598915629152629910f331492559aa786c8c23c4ca951d9891d1264893ecd4542469f24d5e4c53966a561a1e49ca62952958a5245262a96a944352aaf4755b17)
(k 6 10 0x15a7352c45d5e84a544750d5552243ac51309f0c28799887498506468553b34254a510a194892559a93446764b50d16299c744aa92aaa1acd918a519b3112b0d3162e79))))
(br 145
(br 120
(k 7 11 0x62bde7b1314b0f6474ca4dc9e1a2958b1121e1369f2630f868a50f2af62bf4a2a5a1c49c9332d14599bf4579394d8a74cd9b3d4a89503f92b3187a6c4cd221f53e262a4cccb587b344a96aaf8693b27d8b0708ba555e0af50e7b0d0de52cb4a1c564e28c3c9fc971153e932af3de264f63aad)
(br 78
(k 5 9 0x11118a29e62fd19aa58f64dc1c6b99a30511298cd838cd0dec1266964da5c4ca4a4dafc80982b5)
(br 134
(k 7 11 0x7ecec9b16a2d507578992bc6bb043f8c1264d72d0cd3c982fd4bd2c19b6141c9b51883d2d823f50710757860cbdaf4b20e569fa60a6d2f33111304fd338cd5660e132195826ba58c14cd3615a51c5c6294657a657e136a32628ea644db056b2722e44d82155566777f50d317e8912bc5955599b343fd2c5aa6e0f0f)
(k 6 11 0x4f49ec760f27125475114dbdc335ee3354619b392b4d74b93d19a4b537073f61f291015a86095a971ee60d1425cd6a32232fa592d3050f9d86f4d82be4e45d257bafcf673))))
(k 7 11 0x24e7bc944362f4b0f73d95a2b6522bc1c64af7aa825828a917bc95393dc5e96bf02760f1d13afd0c13dc36770f15a2663f61e57a1c57c1e760c59cbf44e6962fd230d4742be720fa48ce61a8eab62ef1)))))
(br 125
(br 99
(br 81
(k 7 11 0xcd378915f9114dc3414f45aa84dcb513a3c940df1341b1496a3646e4e10e9b66c048da26ad11186854d149192851d23255f98a494bf336024552524b0956c2c3061a194852228da6cbf8098a4a450eaa1a446b069b1524e91a233d2862ab0b8894309753a66378eb5560cb55aff)
(k 7 10 0x2b46bc446b86b99a7b53846d0eaf44d5b2318a4f5314b6224a4a6c5484a2a456233d14346d0f2d56bfc202cd12d80bfe3644c22aa2c8cf6bf098cb4d780a1a247151af2d56a1e220cb130a2c8cf6bf11b4b66284947a29236ba1e4a9b))
(br 107
(k 7 11 0x89a4c495271748c4e9325690d4dcbc88911499114dc3c42d094f84349585a7d823fd0f88858892c2499c365ead2167f92310d31cce5ec110e7fa1f114d9094352521f1122643962ad49a5c4350611e830953c93d0e2794795a93928899ec8691547a4e22af)
(br 81
(k 7 9 0x10d2bccd19a89c548891397bc48993e2761628aa59cd0d97c2478848a4c24d5e48c5e4a24b134244f9e24885b1229d80c365f272d666848c9c80b364619aa715f1713657a4f233d849523274f83349180c9c8990193cbc4059a57c5d271b2129695709113b0186c9e5e4251528ea184b98e972d888629ac80a9c569573ba4e36ff)
(k 6 7 0x43c869e297087c5d26af15e1229710192abc40438a555f1b49a6446ce61f49118b094b8ff256f11cd2546d5ead))))
(br 81
(br 95
(br 133
(k 7 11 0x88a2f0d0e248c941a2639689351de24958e18f2318f114348dc95373107d6387d2468a25ef1868f11223eb1e2b1307115f393ea362d51796a0228e49c5c49ad61a46c8dd8d1568b3418f1196a2a1f4ad2464b0921a4a98a8a88d9f41de970d07796c056a4c4ad31612ff)
(br 141
(br 127
(k 5 7 0x1092658a6b08ecc4fa2469c9c51a4044acc4dea70c525b318ba1293)
(br 73
(k 6 9 0x6295b2f25e3c463d56267d084c34d1a2886c5cd18a90931e4a9118e10d98939a29378e965098babc31e8a4a89186a0224f234bc84c5da2cd)
(k 7 10 0x4059a0d69d48c9c56c86bdd2266d8c56c6b938689f4468fa4aa9c6b6690114f0d0fd98d04539eed114e8ec95372304ab34919388d17498c455e123271014454e9b14f1397868c7429e3a2be2e475a22629b929c6467b24a6887d255252d691b464e49cad9ce12424b51f4b5a46950d61f46b91b459a9f)))
(k 7 12 0x4318c16b4798bfc274f148cde125344c5a2d047b8f794d549898a475153ebc5264754531462bf5ff2b13a1f5ee7fa6c849a21fe2e4b89553868a4b237b8c515f1529709125aabde5249c8bd2c7bd561a1398ba5e7d0e27922eaf11d8bbdde27b)))
(k 6 12 0x52b04fa9b14984ab4436364046524a40525609f44e68a236612aaa2b049929e1a8d4d896a3a4b4c12368d8a9f5252364da9d5a42c46d068e87d4755a8d62c8c6295a4d9392670d3147fab616f1))
(br 77
(br 133
(k 7 10 0x96a2aad1113d91e6091356a5c868ff21b1356bc431cf72230f4682362a2552f96b047b852a1c7b2b6472521e7bc452ed726231cfa18e7b9450a998c8e37251a28aa4a3dc52e5b2586c44f6344669ff550d18dcc446da31503fa4e361f58f2520e4958e7b898c8c938dc3532bf)
(k 6 9 0x1410c13ed54ad21a21d5a8d098bf5270f049cbe1a07d97a1d5af104abf48dc9662494fa0e678839a9e373124a46cf1889f497a46236a788c34f61271b3fcc722a31e4a7d0fe1fd0648c3532bf))
(k 6 9 0x7b9324b55a9743c9289943cf162b1c25a8da8b25578b121a1847da28c788abcf60fa45522b122a0fa7f9292aaf4c8789f5090fa1f61297244454f13e91b84abd5abf)))))))
(br 79
(br 105
(br 98
(br 127
(br 95
(k 6 9 0x3ec4f51d8495b2ee2a9903daed331b0bb548892349d1f67d5189d9f74756cbb4cc44868739087b9387b3ec8d8a846d56362648124e34a3576c12968d976fd)
(br 81
(k 6 8 0x13284d0c7e9129ed2c45e2a849094bd17a591791b2c2351d80877aa89929ab57ac6c88a362d4892222d69a7d1128d8a844cdd2f49d338692f4467afb)
(k 7 13 0x3d51d0549175dcee7b110a63b9eac1046d741f66f1513d3ebc55e47478cf55251c4f513175db2c32c995484b3ed6a099449a33143438cf5772f1827e8fd2d824eafa5927424f19dc44fd304f625f117d8fb53cf5047d651aa69eb01476361378a89bbede222484a2f3da5abd968704cad447829a369abb8d85a85346c545dc35820c28a9e2af09d921a5cf62ebb6588d996af2368baedfa95)))
(br 107
(k 7 12 0x23c47cdd2918223c8165a8465bc423c9922a8690d78b2d52152429454a4e72b3ec8b53cbc1fe2e91a1c9593229a52c54509e3177e884cacfb2958221286a2eaf65a548493b8684354e22d533b88bdc4550995846c5d3a3ec46c5c99c8e1a49c7ecad2f24b230ea91c341fa9ea9a7d959f7112961fdf64943ed34fd95c5de2a3)
(br 122
(k 6 10 0x21b3b938a39589d43646c121e43646cb26e9491e49cf6659374a6564a537848c132e1b2f10e3057e2b28713a4cafc4ea8e46272a292b4de9a11a87aac5423d6a1748753c365f1b)
(br 82
(k 7 11 0x11b02762ef19288d2751d8da8c5091e40892c7636cb22aa293b22f154688d3c41a48978c953a28cd18e93b11e40a1c9bd0447a367b1104394c87a36d1257154693a13b1708bcdd293688323d1b0907a2128b9246146cee7ac104391e8911b2cb040e69528c878d98481a092f3dc8950821e4b3b4c48ba2451cade2fd)
(br 87
(k 7 11 0xf10d14ea1c8d88bcec689e240cac299a284c6d2afd1025087d45d1a1f5e228aa5c5ca12248d87d91bc48143886a3481236918fa7dbc52acb23a4681c4898ba361a1fb2b1fa3f5a3230fa2ea62689fb170d19190d3f62e950894ae2e8d7885a9a3231a32711aa58d19393178c5d3aa3)
(k 7 11 0x1331a32325e88d6c7e8d188ceccb1595396a2472f5669e2d57f1b2761331d1213463a7ec5c8ecee363ec979974b26a86cec5fc6c8d8852d6768f43894c9c9ea4b4b3ec4ca224f5822fdfb2b1324f50d6091d8892b7e94f344bf8dcec468c12644c94e9e4ecbb3ee7a2d44ee8a8da5246d32a795850bf45b52a2549e9c51ac15fcbce709))))))
(br 90
(br 96
(k 7 11 0x8d6892b2d043cb5a2a50174e72d5088d11739cb5a3090a2cb60268bfc29a9a9e434a148d28a959d89b45c2997e49c8d4dcee120b67da54bf24ea684123d0e9b7fc342761e4ac7fcb62a25f3906149e7621d2791a5f2d25e7fd36362372f2365364f3b28aa4c8e1af5)
(br 81
(k 6 11 0x11d98bfcfabf04cafe36f510d0778bc6d5e46c999324c50d8bbedfe1322069b1b7aa541378aa4e7da687d43896bee2e29b2721d1e24f1107d959f7174e8af25a8ea9b2709d5289d57c5e36d1)
(br 76
(k 6 10 0x23646dfe9b1314248f92896cc492c26360bb98cb5fe9524e9881cc9b47c96124be3a25b310bb091625fa5f1d8d897cb44be624beab1d7fa849194d0ff5dc842b976bf8d847c551b1424dbfe5ef5)
(br 71
(k 7 12 0x4ac84bec1f6878aa132709b9883ea3a9b808f721da311084a02fb43a427b8fb4a8f51367a9e47aa1c2041bcc3597aa56363dc272873dd367d10f49d0e7bb46233b24e688791ea9516798a027aa1e36ff12a4550995884a232510e445ef0d12584a2a8e8873de1aa14d90925b111273ec543c93b43c75a21551274d8a8ff21c9b99c6deb2f)
(k 6 12 0x7f8a59ee9b869f4a6a8a7f8ff3eb44868a13469a2cc9b1370d0738ea564da84d123a24f513e94d2ebd65e3d44d9f48ea850e213253d49884e69af540c352a254529fea1345631b)))))
(br 122
(k 7 11 0x10286c8c68a36ff236b30a59089da3d0d3fc2664e539ff1b4aaec4e95b455fe5183fcfaa96584eb44cb0a92b94e3fd760b6a92d653c9d3a998dafc90a5e9e9379388f4bc2966f2b12a52a5b238a849e864b44a94b3d9da3e1e4b5fe0f2174ff50a543fd7623d4e23da24ccd129d4b2d8d9233fc4287b93c3d3a0f32748c142619985153cbc4592f53a744b53b8491b4ed2353a561ac1)
(br 126
(br 95
(k 6 9 0x11b25422d17399a2237253453b1d0c1868499771b29645e568d9cd2b09087265451968d97675117155091b4e8a1c5d231265dc6d2aff)
(br 96
(k 6 11 0x2eca11aed12744384dbdc8792a9446e4a14b15145564a59ea1a68c5dae0489765326e670d7f868ced2b46c9b1a2368cb1024b26cc34b102345fe9710d4091e7faec4f4d18b8a545e568d9ce1295)
(k 7 10 0x8ba04ff236f168a543ea946890d3c468bfcfa2854a22e84a048bbfc3e9fef14aac45892a2553d2468ba254ab31fe3fd4252892a95620a79dc6c1de1e25ea78dc246884ed66f14f54a16639cf50d84c5c8aa368bbfd2abb)))
(k 7 13 0x17e212425fe4cdae50849646d778b2d622049da5a46a6c43a76b585fcee6b0902364f014b6764b646104778bb5c94a4e29696aee2e1b6122ec771625d94c9b99bfd821f7273fc4a9fe48c8d4b5aec14ec341fe890c258a5423e4aa16584bd2343abe8bcf446a85823fcaf09388da54c73721e5ac1689250c242acc92ac44848724ab165a8458b463aa5)))))
(br 101
(br 120
(br 102
(k 7 11 0x5da653d1f4588fa4cc341d57657b4491a662bd0f46d333b9335187d22c37917333450aad0598b3b195f0f46e820f2972b4bb99851afcbb0b64c53d43646af4c8ad23623f3585aec85a364f52d12e3ccd646af68a548790f46c9e90b46e9a7eabcfa41d1b458972b445aee66c5)
(br 98
(k 6 12 0x7da8c7daec3587d4a90e4ec25676fb085a1e8fa22979d9f56615a9edac4695b29116fd12918e7a7e9f6463f44f5f63ea54ad08a9f461a094b28b377da3546af12e4cd1622d460c6a5c8d5ed7)
(k 7 11 0x2bc57b5c2c50a2fc2467d57ac45d91b4ec409152e8eb2357b452afd21a4a895928a0c6c438fb2820ff377d9f5461637dcdc9bc8d5f157f84cd169b1234be2a4cc7f8da1c22a4963f2324b1b438d151abe3a246455f6a303ec5646af09723aaca5e8b8accdaead)))
(br 135
(br 134
(k 7 12 0x26c62899c5d231222b62e7dced2aaf085568611063c942852ec9990659a5c9d95f174a98b0918a4693b45cf23052a50c60ced235f817d0a48e2a83091c54fa1f50a7958bd4578b12b4bb2bd3b3c93b4b8b18484192f3b20e4bc8d324b4205ea2052abf0ad599317a9e62ecd)
(br 141
(k 7 13 0x21450962a514a55452a8442ab4d15897e2bc18341c266e2ee0e4dda33b15f174abf49d95e2363a294af4ab149da2e4a845d1e85588b12142565abb3c85dcec549771715e5da551a2168ba46a92ed7ef520e2fe2e12abf25a7a9e4c22bd57127173b824e2ebb137999238babd1acd)
(k 7 11 0x2562e1625995e959dbf48eb141673b4a83eabd8a106b1106af68b349992d858c5236764cd438bbd45893b4a98a1433b16290a2d4a1628b234609e5ea2c4b32ed9a8f1338e95a1625fa8458ab42bc57cce624ed3384a55fa0ce48516304814ba949092aaf6284c5335d879599232055e9524258ab457b142be6691b459b29)))
(br 95
(k 7 9 0x246cd1ea4250d668952b48bb348bd5dfea31fe3fd2a7a8813fc4c9174ac359abb049a84d17f87faec2ee130d4a821e2b0911651bfd5a11556a2c91aa4409fea311abb7a92324c9199c49aec5044cb46c61eb177fa8d9b1b)
(br 125
(k 7 12 0x284d11468f22f1b14652cb1cdd5e45d76ff15e2c47faec91abe7b0d1ae84a364cc99a5f0911599b5e1a14c6f07f8a98ca58145473752e2aaf14324ca38b83f98c8328d0f1b7fab49993708d4348acf66f2314691c5cb1a673b578b32ed1b1430d84845ccc1828d8aa8c91a66af6b9213050922a28e96af2ec28e5252cbb07f2150ead9ac6dfec5)
(br 80
(br 145
(k 6 9 0x23a5290d4bccc9ca9645425b17a5bfd0d2b90d3f502af0914563a10a8a99d4a30434562fd3143f8cead7f8d145c3e93268a0456a2a9c8956895d5f1b)
(k 7 10 0xa50ad84acc35d5a6291752856c24d715aa54bccc8a966568ad2cd0e488ad4d88d185150b342a2a6752c6c4690d3f4fa6890d294ad5988e9fa1a3178aa950d0958691a8199abc2ec68a1aaf4a899a9686a36571154595eff5689791560a2c3fe2a1ff15a5abc569029722e949027faed4b2d))
(br 75
(k 7 10 0x25468b345693368a94506161847120cd199bd4344af4a94a1a29566899a16af2cdea81075668d7424cd5689dc5c9accd2a42c9792fbea6b337ac3452890ab5ea2b4d166866c56961eac119a30666c511d6289e92b337a8d17e89c9fa7d2644ab459aaf408fd0c52b55e2bc7ab0523330c17a9ae5156324b4b57c561b23)
(k 7 11 0x30486ab41ae8bbfd5a2b4c535d82a318203fa1e2b1d043c062af507f3e9164c9a222a8b19e2eff56c6c628f54aa7a15a3e9330da590d3d48da66c5309524dca0a1c9945c2b4f20c28b916c50e2c1438869852a578a81f68245462d05012bc6c4487a9f4c590a02ff22e458fd3ea059aaf)))))))
(br 93
(br 125
(k 7 10 0x266c114f2f05d60860cbe1291093a35829b22eaf2224cd82ff0955189e91a950e6a160a9425e8f4351b9394a4951146c23e4a8da8496b444d89b97c3612404d113250a032d08f889470d7fad45792f12f46ca51b28697c361221a9ec2449c4424e9b1b08d43666c108bc467a8686722ea504569a9e94cce6946a8dfec5)
(br 120
(br 102
(k 7 10 0x2d44cc28e170d3a8fd52a244362e45c4e62f0d8d82061b1725b33838a745dfa45c85a36a310796ccd32950937ea0e45d4645cfd21f07998b525a9aa563612aa341e16d109ca576385851cad338387729c449030d8d9174cc4ac6dfac5)
(k 7 11 0x3fe666b28c5788dabc8b8a11a298afe364551b45e66ff7ea54345feb50ce83822e8d51d8e224545197f4d8d8b19a4550ab330952257f1b7e8509748d21a7ea555ec518a3149dacdfa24a9511746b1546a5))
(br 95
(br 141
(k 7 10 0xe6a1434d1136849554c5fe14e4ca6c9dc261a950ff51ad42349311d40907469cdfec5048acc932b95924c3452a4692660cece62d44ca344c96b2d7fbd43452a2448d07368a55fa1a29118a8d0d140ad4469025a8816882c966738ba55462049a8de25502282c57fa8d32cd)
(k 7 10 0x22e6892a5a9474ed8a41cfd669cc4252a2358a1fa4c9469513251b159b291a2346aa285554a898a8d6a66846c24fd0a0a2546cd182888957e927839cd8aff0cd9487a89966cb61a16a62a8e95a8dff0b))
(br 90
(br 141
(k 7 10 0x3154d1014a89926a40d7d8a4d48f22ea368b344d89d974957a86112a8129ad16689b2542052acd4c8f5081669fe9508166b45472d0d1a69178684aa6441e1ab34d94a18aa37f820493a1567011464ca5442932c510b534429031751b459b4b21a5290d848d18e89509dc764258a14997a83c8814acec29e768ba144aa659b0f)
(k 7 9 0x24b0929af525e9db3452ce66689534468909629093352a73518a1276d12669b1074685d2772596bd48ba0ecd47d14838b17a9072972f4d88ba04a318a2052a99668f5336170d1328388f4989528480a1a9b1178695712a9996c1e661079994d296cd1332d95a5546ff))
(br 135
(k 7 9 0x255fb090f246bd43cb3483899a54c57eca42bd094a99a314cd2546692b478389112b091624abd5830d0a514e68932957a84aacc4790a4cbd59a3d4c523a7ea94425fa4261a0e649d35ea955084758a24deb2121a7e8344e68f265ea951ea8589523e761eb179988f49b351b1b)
(k 7 12 0x1ac8dbd4a59257e9291eb1b1553d666ff60a94539a21174a6967320f0d848c141c68bf55e21b077f841d1746e4afd52849a3c869fec10ba4cd1e42e52869ff072767f93526659d66bf1b7aa54668fd3054a3f50713b45dfa28d9a8122e2768199c34b1a2e0a7073f486a3ec199bfd2a97))))))
(br 89
(br 102
(br 141
(k 7 10 0x214215ea5288f4a9e47e92756893d0485c5d46bf117528fa0698b8fa85868289bc448f2a5568791fb3114e8b89cc5d030d4a87d0692046186c5c0e72342a9d8af12024ec5b4089b3d51723e5389b338b73b30826dee29d4126cce6113729d4133c9d0a1e411d4b67691c04f3275687d214a09e2691178094d45d237aa0546b5)
(k 7 11 0x1412d62a145a4a7b4b8bce43da725f9e2274f14bcde3d47b455434bcfa434f15aab4308793c4fa1847d4887d2fc4ccde314c23ebc4f62930d5a84349d87ced4f0706126291398c5408af12a569e61a2247d14aad14a9515ec578bf41850d1eec5789573dd6a15ef121a399e24b56856cb4bf2668b93383bc4a2a1a788f540ad5470b))
(br 98
(k 7 12 0x1eb0b0f7569eb1b15e8a856abe8242487bd616970a37a89d3d6161273e8e69d28e36bf0c1275ea2b50728d5e0e6ad21e51bd41a55aaf8588ac8c11556c44d24cc24123519ee6956abc1024cc5646f58dad456a0e5187d3d8532b47e92a4e95b171f4b58d87d2d6161466f52bc4568f1518873041f4a578929434f146d0ead26e8ba4ea35785697ec127a568994ed3b1107d4352e999294364f2f46e12fb)
(br 95
(k 7 10 0xfb07960a6c60a3709048c9d098dbf4398fd4a8144faa32643c636fd48a7449c8ac2c39a2b1b84ab48d84ba1e93bec9387d8a8e71b84846cce7bc3486b0536b520e0d6c139a1e51a160b53093b48e4e6704ec8d8248d5a7322e93a8e36f5)
(br 122
(k 6 9 0x9d2045d5189d25f0d4bcb50f0732e881276564c65d5a86187c6c24eb5968b54e897ccc5ac9c83c3e1a18456a848b8691845d4388713a4b4ba7353ad63723)
(k 7 12 0x50a4623683a8484c3c4d92545c99579af23212578794dbee1a952126ba745088a9e5f612afb578970df236b8972844b4eafb84ab48095a0ff4b2561a16d5663623683a8501a2cb449c91c5636ad13b3c8d240c355e25e7dc3443851cdcfb10f1b3aab612b5)))))
(br 95
(br 125
(k 6 9 0x1fe91a2c14f1b49d824255a73039c6c4b92939c255a930a38999aa761a25d1b062ca45a93262c368f278482664e4ac341f62aad12a1a55a3ead44ba2e8d8404c186dacb889d3068f2993b15fea3)
(br 133
(k 6 9 0x2d4264cef5334831ea66c3c5a848e6286a659af71ee3fcf51eecd56a4c22b1b276c67a8789178690745e3763668265096689bc258a1d4691f56a9746dfea3)
(k 7 12 0x399e29d0d145e2a3151739c244e4b5aa44092668a471545ec648d1739bd4129ab9dd2641e46037b4527638bb3468a824cac2265413c6622d4c53d692424d1ad8d13c4a498b41498810cd629494c5e23d53196d6c4ebdc274ad2d4d1a4a820decd78a4e2e34495274a0a2e4dda24eb345a84e983495162e06f4d5228ad254568bd647270cd22ef508d84a2e48d4155532c53588b8ad2d4c5ab9dd26ff)))
(k 7 12 0x126ad3147ba5a2bcf791b04254e651840abc68a2c68a8c4b95e2874b28e7fccd164dc8f031d5666ff51ab62a266ad15e41a544f52a49c99bfd0956a8e1a1827f15a60a5c094974e6ad8594315a84a1b2f99a2c6094b3dabc3062a849fe4e8c109d609461a15e0d2514e3612534b60c54938c17fa5e88c251a45c9d2224962eaf78a8d8afb))))))
(br 88
(br 105
(br 126
(br 104
(k 6 10 0xbf31c4093a9b117408931eca125d3aaf23a4e90f1161ae5e9dc4d8e8722a4c515418952aa7544421cce3ac4c3ec55179c812f553aa363a2aa9523576ff)
(br 74
(k 7 10 0x236af12f89a124d5238da1c4395e5d9174261a8d0878988d15f0d8b95528612812748b82cec257c5e7610f2f48c0f65dd1e4b1789bc4988cb9c9427888491348d1b4cafc84b2eaa45478c4c4bccc8dc249ea629945d76ff)
(k 7 11 0x1bc934da74788af2fc45d3b5790ea722a0a79dd14b29b468cb42c343c68a26eaa1fecb4291309b9cbfe2a23a512568e91dac9e495a3a9cbc64a294539968518e31d4a8d18e7fd56627d0f6498934d87d24b175786595c22d7ec72748e825e8b8ed3d8e854388a9f4bb176087a7b1cbb42cc44c9764e5093a8872662a18e8742d55fe32cff087658cec71e241d4763c954aa1)))
(br 134
(br 90
(k 7 10 0x836094e51c5c6590a9317eff0ea4ed264e4cb305fe9b22e3fd96af06558636839078789b09b8e89b0c649c5c99bfe72a15189b09b9da0c539370f6087fce442a7221483a8c9ca6cca4e48550c759687)
(k 7 11 0x20e7d18e48acc244ca9b06548afc3e9f61f582d71093fc2be2e45dfebb838bb35c1f5af230a72edaf170d74ec65408d723646cee6a24497b5e468713610943d552207d97a6dae49caa8f72945d76ff6084d90f090878babc2ee12ff0659289b21e5e25f097f8930ca78c964616643926658bb5d9695))
(br 90
(k 7 11 0x1027d5199607d8bd36367fa8432cda2127fb2c43a8cfad11fe1fe9b5189cbfd9632caf29452cc42fd9646d329308b83851a163620596870879c90a1dcaf0ca874c83b8da99aabfd420afa6a4c126af8dc5c870af8b91b14a4dcdd26273374393921dfecb68c740cb9d9f4265371d4982153965c750e2565dd348b93b45d26214572850f1d8d821d4268a8d3b25)
(k 6 9 0x10e9da2f2506592b2c6394e2160e24abb10e8565a843fcc765b4431cf1a3a5622ecb10ec73c5ae4f43fe7acb4a80fad792b2d421f42231d43b2da315))))
(br 101
(br 145
(br 99
(k 7 10 0x284d1142af1a2578a1126d17f9f42643fcecde142853c4999a3154387dc548310a21e2a8b23e7da8dfe454912643ed0ea36bab4929a20df151e48aa355a15b153f47f8ad8aa2c7e8d18aa4d42a508d8389924c328fa4cbc44fd069e843a8ccafb868a32648b21a21c8b8abed5a3ec49a3449a0da2cd)
(br 87
(k 7 11 0xcd0ee99344254ce3bad47a8a3ad61a3459a2347e88d7a99a818b98c3e90d8b8d1668d12854a13235d0f8b90d99a35ea7b0b58e8b59c87aa34b52943d50d4696a952487928420e9666a3ab5408a110d5aa4a7d21a9578a1c5f99a1f54a1f4474fa872649b5a8a2bf45ac348dbd51a4744768aa511652bf5423d53d11a4554278bf50d4a83da35ae57)
(br 81
(k 7 12 0x5a9dd172fa4c29486a362b5e29b8e8868658acdc2d63699c1d177a99a6f20e3ecb53ba2eff0fd4344fdf6ad7f899ab5ea106329e25ac3499bd4d12361d5e2ad6690d344569a2a12d486ccc92856c34f599c6e3a8724a8b815aff8aa1afb9f9171254a4f18a88d86a1e66d7)
(br 69
(k 7 11 0x1e2ad21a2b4b58ea6ca511d08ba362a2bab63624c3c91a910935696a2a5154697c46a6e1af521acd0789dc99498fd4742731556c5e36ff0ad335e216b1d868568a12d63a937f8ad2047aa3b0d3c6663345a91a235431d1ea4aa446689e3c52233446bd62a45cfb7fab63687)
(k 7 10 0x244b322e45dfe93061469e25499a1271d5aa6c5091a25478ab5226690d3347a89b3e9431d5aa1c7a90d4d97e1bc668cd78a1a9b24daf0f0ae2cde21270d3c5321264dc356a15a0ea4cad5362b43c55b250fa50ad50f1d1318e9fa4551d3ed5aff08749849c75329290f115499371d5abd6367f)))))
(br 120
(k 7 12 0x2d61b0b24a4949b8614bdef0d1ee5089b2848d9337b9961a875a89b0f7978673de7624a7f4da4c639ee22b2f999258da1d5b1d24a2bdf624e6624a28f3386a2a8722a042c76670d7b9f687a4d5ad72161ae7da15261af1f46c8da4c2d5358dc2c4d843c6d461f71b49cbe1acd1fa3f52a23e8dbf44fd1baac7450d164c9297dc555aff)
(br 125
(k 7 11 0xaf4242c6329dc8731e1228cc76bab42b66e10ead63863c2c57c5c28e5263ab5ae0fad122f3d10610f1b4988b9bc8d90b9fa1d46ad7fc54276930c74bd5a87848ad04893f43ab653157f8770935d994212bb4988751ab5af0d08ba2aa30aaa8e422ec4fd0ea38abfc24dfe43c6c8d8ff90841bfe2ac7569170ff8dcd48b89aa0c937fc55a210f0b10f1b0775ac5e1acd)
(br 135
(br 73
(k 7 13 0x2d49953c4a59a8e863c54997accc0fead668c71333511e63c55eb0b065669ea19eb643433bd52a46d372d4254ad28612fd0b584c3456894994b586b34869099b91b4360ef53f83f542a50cacd03ec76b6f56389bab4cd06599c344cd1a3cbd5af3b0a53350d3d4529ea959d8a53350d236f52f894ab4cd0792366ef5079236670d25286aedaf17)
(k 7 11 0x4ecd710d7a942af0468f55acecd74798c4a90d5a90d4888f0de910c14797dea13b9e91d2353d7aa3d4a3d50d1478698d5e43446a6e86bd5ae830ca0f33b7a9aeb315a0991beaaad1354c936d1668a694d46a3cc706f336373518e9bc55eb0b))
(br 95
(k 7 11 0x26c456168babc7a90f432363dc3d4b540abe2e2bcad0b557c348dbd6163d45a90b4aabc7a95ac72628688dbd4b52b495aaaedfe8308742d3b10e8b8d85aa6c917b8454faf56383d65e9d87aa12ad438874ecff45c6c4d922f707d7ab1c21ab5838849fead48894c2d0715b1b7aaeeaa93)
(br 90
(k 7 11 0x1434cc9d833a0d3619a834387aa3a7f10e21e2e336766749c6c24d4a24d3620d0e8687d28413ca94d88543a4e3a1270d66bdc12dea5284b6687d2630d33536434f51a2cd0f545e371d438a1434f57fa8c11d99a0c638b89ca2a832569ca2a63858837fabc334a3c354621aaf418cd3d47a90ea32723d656494f50c70d41abcbb8b8509ea86a8c22f21455ea86a0dff4b)
(k 6 10 0xff2bc4598e20c8bc955e18e858ea948e8a549845946872be2e28dfefd1256389b1462cd0a46e2a878e89308532a2a195468731e1228dfe2143f98e45d472510951c55aead)))))))
(br 93
(br 125
(br 102
(k 6 10 0x11b1464d91747cbc978ff45e36d121a8a91b4365e26ac722b0d8584ccd431e6b1b0834c88322c7f23c973ace5fe21a7fcf62ead)
(k 7 11 0x236931268ba9485a2e918988f122c724e1211e11f3350d8f0b1e3176bab44244fe5278b5c63a2624d4323cc76bc2c8d91b5285192729286f16bc5c4d6228d84ccde49b5c919cbfd5b1512a5684b8ef1311a32a5f274895e4bc10b2f84ab5ae226912bc56a2ad78589344c952bc4989156b5e2e4448bb04b512e6b8650ca94a2e6f48ab5ff0d))
(br 120
(k 7 11 0x2d42d51732b344756a1638b8f6fd52a84244af35e1a13b5292557a4c2768325d4a21a9357c5c4ce7aff7ea54474669ae75aa94a09397c4c63bfcd78a88aa3a9112f8a92f8ea94cd13d4a5fa8e91318f338abfd162448eb5c20dfecd4c84ce2ad7334a58b88b825f6337c5c59a4e269104ba4e764ec90967138ba948989d933134982ccdf4b8bb5e4aad)
(br 135
(k 7 11 0xad14a849ea57a54839071092bc344aa3cc74cc4c334b58688eb1d0d11e3f98f1b7a84591b436127f56823d1a50bf48393655d0757c352a265af3b0d17e86bab4fd94859ab4af23ad733460bd51e0dead15acd2bc60b5e1a14a2955a68c744a99a57c34578de4754a4ecaf49bd637171a218ead668c70af8b98e9ac6deb0b)
(k 7 12 0xcd46c4dc343d61a8f19b171a27a99a22283a6e1aff1fe3fd323d84d92aff7e859c948ba1689c3486bfd5a5a91b24a838c71be370b236ff7a91315a3d4b5264fd084a461aad8982d4ae63cee36930af86846c6dea4248dbd55b0b2563f4ad8d8992b52b18f1b498952b45692a991eab589bfeaabf))))
(br 89
(br 102
(k 7 12 0x24667073f483bd48b863cbc3cc5516ad13b25c7926e1a0f699c8e0e0f226653c8d1732c34638914394e4c5353cbd63610f2324c999bc9da170910e4792f1756c3c06585a2f3922e45ccb1b8685155448eaa6515586cbc6393543c6d5afb20e247072caaac6cca3ec1ae6f999f611bb2d262e852955af1)
(br 95
(br 86
(k 7 11 0x49424e3663c5424eaa49c49bc64a24e2b1326a0ce8d9961a0cac746e4a25c8b12f45b1d1b8a87898e8b1253f9171b8e89718e4be371504d62b1b3f9156390b4b996128707b906237173f995262163c636672167d87f24e36654383cc3492a2ac724a8e92593bc4f69110d87a4e22b0b638639ec8725f1510e91c9e36f5)
(k 6 11 0x4c9831321e8da1c43de29b10e11793bc4f69102b90f558d9e2fd1824d83dd0f46d273c8fa9348848c5c48c8dfa9d08b3e887a74244fa24d3b1b4c90d21e24636639f485a4687a7582f5))
(br 99
(k 7 13 0xa114f41c4c69f1d919f4879f61f66548892c8dae9d1fa9290724687bf542a521e789f6050c55167d91b0f68aa2e3a871167d9273da441278da84fa378f1285167da940f792bc4f6d791878860c55f7130fb8ac2445542495094bb5e16ad0c18d8c146e16f5)
(k 6 9 0x43445d22ad0d7254ad8693af51fa48d1721635e2f15568952366545c3286bd54a1c54fb23868ad46d0d45c9ac2c4e837a930d839214d637237ac3c12a91869270918b9fc4d9bc21a6348a5d5afb))))
(br 95
(br 125
(k 6 10 0x87a55321229560c344950d60ad443878a444b9174bd4778c9463a471589846e2691c55fe4250f49c3f9171b11b22e2a49c78a2e4a7d1279aa2a46d2792a4526ad)
(k 7 10 0x4754260ad42467fb04fa23a9950bd448d3a788aaa631b7fbf43fc439edfa454f51ee3fa5eb527246eaa1271b87a55323d487a1cff60c34305255a887a37237a87d12a46cf73e91a5ab0451d075789a95591bd63644dee998687b07d2461a46d0f7aa6425e4a236aac262a1558d9fcaaa2c977aab5270b))
(br 99
(br 125
(k 7 11 0x34428daf0d11b868ff28da2cd10e48d9a1f48726acd2128dc55fe42491848c9492a869cc56171307d9c90a0ea7d21e2aff1158591f4551350c9ac6dfe06321e2b432ab1b91b3516455130de4550ecd0ca8a9273db5c244a51bc8aa1e2621d9b0b26a42caa9c44e6aa9e9bc9188b9ca1e2a48d274a43e9bc29a2242e728786bfd46ad)
(k 7 13 0x3447aa843d616434a11fead045c555b0b788cd35c41dfaa107d7e88e9ae8d20d9ad10671d516334c6244a53351d1d55f1258990d555ff29379271293e94eff35cf6474cd4548dccc6bc94d143ab646a3))
(k 7 9 0x10d3d5131255688d1f61a7ac8c56a8c42d2e518579467d24645cff51ab62a09d288af3ea6c194f67fa8e1afb087ab53612e45484a1b2f4dab5f62b4d125e45d5af10ff9aa128b8d113932bfe2a45c9aaab2f86bed46cd)))))))
(br 105
(br 139
(br 98
(br 126
(k 6 9 0x17681444a4a7ac108ad85021168da9c97609e42ee362edfe1af1525cbb40d04176ffb1a6e2046554c6143a8428e562c23da54378f7135d84a912bb0899795e7b28daef1)
(k 7 12 0x2646ba8ccb3055d0ff1376b9ff616592b88829d841bd774f4ad828d0a37892b35d3b2514615e51d2e2224ea760857d2d9615f371829d95893b04cb8784ea644ea8c4e88722c9d53b041954657b2dae197210cac1111304cb46a04a5a66297211128d8892165bfd773d0486524e8cb7f9bd331d))
(br 90
(k 6 11 0x10f2eca70facb4741073fa5e993065a262858ea8465982087659472d25b2b4766e4763628cc14ec9410ecb256a396a3ad1)
(k 7 10 0x8925492a843fe7ad112150c744a942fd1254f55e7e81ee732150ea18e93d47492830994819ebf5aeb3081196ff9e8f11fe6b840cb42e995673d7e92510753d1342c7449626fd508cb4f43281eec2a13987b52c3dd85e21cc6bbfc6b87b59a067afd4aaec518d71f64a0fb539766ba567a4f5a2236a735c4ad4e5d8bb32dae116a72ecd79ea544389729c8792a85fac1)))
(br 127
(br 93
(k 6 10 0x1af3d11544daefd1824c5fa9525a46ccb41e3a7ea8442622242d7658976091325e4ac246b92f337e915484cb41d11226286431d1264aa26103411967afd4cb141333307b90c4e0e09596a6636f5)
(k 7 11 0x3462b474747a83e996d1196a157b1c7e84867b1132cfd4187eabc7e9327b1471b32e3a28c4f5f71132daec50aacb54232c87688cb46dea32c21d96f513665a8421d96d18ead43154647896bd5223f468c443ecb0a2c998fa7da6d423eca79f58a4bd2d7a92f68c55aec1))
(br 67
(br 157
(br 126
(k 6 9 0xcb1253c44da863a6b95b87acc9291e495136b831daf253e91b06589a364dc9542c122618f136b8a18e88b27a73879e2c5)
(k 7 11 0x87a26228dcc488a1ed12268d93a4245165a3053b11a3c9450d828d89d88889a234735e4a0c75bdaec14247b8a9152f76bc442a6230f9eb1460a3613a63b051b898429831b87bd478a12169639ee78c4e4a3d442a842a536c7132c58d8479e298a6c26612c516ad188868c45971d))
(br 145
(k 7 12 0x88a0e68ad4c509493b0f35d4ec10af6286bb158e11d7e8d792b1d667b09522a7ea84d13d5821f51d3f4f5598fd0c760c3c63c758a8b068c548ac951123afd63888c749d5a8fd3d418e7d8ab5d829b0fd182f587850ad46388525e9950a4a7aacc99a4a51932c58ec6c7e860c55ea4889487d4a5822840af3d3eb058f156b9152051b1156294268b1e3acb)
(k 7 12 0x10720e9b22262bec83b2c8a9ea4451526e78c94fa4e88499660c94f5969fa2268dbd522196c53ec639e231cf17ec4c6388b608c168c55ae2cc31e26c507b629535987eb14a13d4d163d6c0f27d285665aa6c5094f7a842a84f55a8f50c74cd3d8b1b09e7b8f523683a84d15ab2e3b2f)))
(br 73
(br 157
(k 6 10 0x474638c51ee8ead51f2512b1b32c7a98a4a87aad44858ad718ac765c3c24223c9d7bc956a2d5a24745d95284a1f3d62c441ae955d8a13c58afd)
(k 7 12 0x11522a3463a7ac6c629770732c4488ead5a24753d62c445d8284f197cad2362bf4938cb87a0e7d888cb4fdb884863a7eb14b591878aec23d4268ad65e7518e3d57621ecb1464867b070d751997231766b9258ecbc78942fd62ca41e29514241de3215d8a15a887a126ba4f3d06ba4f2b9e9298e93b216298e1aec72d46bb16460f54265648511344a18e9aec52d412e65509124aaee5e99))
(k 7 10 0x4c5371d3d411ec78eb14479223447ec4d156bb044458e48853d8a7ab1e3a455aeb3065a5d2a196975086741c65a5d8a41d6644daebb0a365892a5426daed11074ea36f5608f529d6a0d760a5c95a761f532a71334bb2c8ea8d8a23665c3c3f4cb9d832cfac74cc74d75989b22431e3ac528e8791118e68c54f56bb041ea8131d960fa68c7492a22d762abc578993f4894941d49d2663ac5639256baccf723)))))
(br 101
(br 90
(br 127
(k 7 12 0x4bd2121c4391568b344792f12d80a3b214587aa4cce23cd16690122c6699d0f1b23a10711474fa11d4b4ea475327745c8e99a4494b4748fa8660c54fa878091522e4188780cb421c999fc75eaa314241a027a88311196c050e10f0123a21e032320e4222a0fa31cb697013d54611247906d166abcbb)
(br 67
(k 7 11 0x296aebdccd2623999b2d19b151ea4b4e6668af8a84ba967d1825091168cb48dbd47a94268c54cdaaa0c52cf72971b9291a454973dc4ee0e25e1745246a58f54ec1ae774b3992f8ac6e5a66c0422240c8e7e4de6640450cddee019ccb2380c56371d)
(br 73
(k 7 10 0xd10d18e99a4c87ac3e2e1a292bde76971328b8d122f334b8f53361e731152ee5e3a91d4c91d2427a97c80a1e43e3a738b9013459b1b2027aa4245cce404d16688e9eb3b27680b361e23b371d51751885ddc9b25e4950134537a2cedee8f)
(k 7 12 0xa30a33350297276918f74187accd5339835a665dbd54628ccd5984051d336368793b7b90f28dea8f25668860d2deaaf31c5c6881ccb325663578519d48318dee7d9292f7a85da2f453dc5dcbc989313d53228cbb13190946738b8f725e766f14628d7643c514c2f725680a8d1e1eac108f95d155e639682168b013459b0b))))
(br 125
(br 102
(k 7 11 0x8f22f1b216c71332d0af2ee2f451ae242ff243175da1f3d2624ca5435e2a43d1b4082ed1b6112eaaa6642c512345c9091721e37451661e48921d8f2d2e92122f1b22f3d42c0441b4448c31e46ff46ca192268cde8246c4bc846386f8db466a4851731c4ca2e43a121048319642ff9e87fa245e58e910877f8449d43ca1d8f01286329178d89963b465aad)
(br 138
(k 7 11 0x10b203172aa5d8a32525558e8756c242432921ca32bcc79184b97690ca4878593723ca32bcbb8bb5c2b51648d8e14b9ba7b5307b07929a1d5b230aad4d6343a0d5e22c8324d761ae3051ac511a96c044c95e5dcf418cce24cee51d5731cde10b3cc4444c049143ab546ff)
(k 7 11 0x12931d1b17615d5e18250ca52e63911244a143c248ba522430b63b5c43d01444859febb4690f1ff1b11b97a971140415e519ccbb7f8650daa16bc855a24284d74638c12861210b90b1daead92831e7635e2e15a6ba8caf2edff211fe15e51bfd113055a3fd77091298bc3e7ac5)))
(br 135
(br 139
(k 6 10 0x246972bcd74848ac2cb308b1cd5a1613299d662b4c14b95f370f52b4c54983d4f23d51a475426357c6c498689ea83578fd13b90cf4255062368396bd5823d44ee7a7aa55668f)
(k 7 10 0x1ee2632931d9b33090b165225c8b08b9e8bb2bca5ae4789ea24a111d0f33d90b1490bd44867a4858acd63cec7ea6225d9a15e59b35ae8d859cf4314b39e849ace62fd097378c549c8468889315262ccdecd63c8c1bc4ba664225dee4a62a182569333725b1b7a88d2762b6526f4242bd2a5855a1029762a6457b459b0b))
(br 145
(br 75
(k 7 10 0x8a9fac1043c74d78aab453d63474d7568d760ccc1258ab5d8252caaccc8ab5d3b5687aab47aa2f4b2bca43d52d3f58205919d068711d9099a7b57a0435d8a4b4998089983ea1e2ad7608266427b23a6ba02474d78a8d7859bc8592d889fa35d1d8aa1d5ac7)
(k 7 11 0x22e22aad43a2c37861344c143a8c1ed021ecae22a6698c83a2dfe15c80856b04af153343e9850e1017f8cd4b4f540d2c80c6e2eaf0d74498a10e3791715569a2c715a11b8eacc7fab51616310f1b8a86bc5696572055e1fe8acbc8e95b210fd3ca6c7ea2a930ad9294b96a3a7e856bfc30b5c999a31d8aa1d8ea1))
(br 80
(br 150
(k 7 12 0x3dc454ff6ba2c498e64cd174ed0b9487ba4c570fd7ba5e73a9a5c4b87343b1c4593b45c418e70b4b89b42c42ce68763b040c2877b9072b48bb5d162175d52c2b65f1563acc8da0e15aa99cc46d0e832cc8da96638b9158594b7fabc8b8af25d2a126ff0dec725e5e49642bb)
(k 6 10 0x15b09031e5f0935d5b250c72167fabc57982d73e87fa2ec14684b98f2f0af8bb5cff56c548d859c6e5e2146392ead1fe8babe4241c1cd5a937bc748b9093fc4bc5e9623b0924deefd))
(k 7 10 0x4a494a4c3dd2931d5a22ac10c14250163ab666870ad346128883dd0699a1c5698e9383cec998f5958f5609764dc9b9651f56c5c2bcbb31e4a808c7305ea12a1ccb28745c991af290ea1f4594393b335326bb1d5b0b))))))
(br 93
(br 127
(br 125
(k 7 11 0x33a259a9eb142259a4850b96a648a90a1424aa665a3159b1b13d44828e2f3d4a84b90645d1a20d333d62c4450854e5b014a94f62b0424e4228418cce49c863619c9328e2280890c467a48517121aac6e5a45c8bd052d18c9e93f45e431146e2aad)
(br 120
(k 6 10 0x47489bf495089849d565f1d4c9faa1117236cd51933179a0a929491437907637eb1415597c4cb0a9224eab338a91b4ce3a20c970c6a71bc7928488a646691751d265aad)
(k 7 11 0x41e66a726cf51827ea5499a162229098cb28f8c1257116bab43d4c12b636839fa15599bd48b98f1b41cfda58569831b0f64ad33318974990707908c12b485a64a9a92aa98c569329397a8428e027a8f55392d12d4cc6c8ec1d42b5)))
(br 133
(k 7 12 0x3d4c51466091118ac18a9ea8d0d79092a8a9ea1af151336b8a5a8613251ae13294c4e2a287092423cb5e4ac77d9292aa9945de2ad24a8888dbd5214bc7a95e6ba55323d5823d5463d4285eb1b0996b86ba5e5e3d53b06324288a664ad73c888c2546c73c55b2d20e8d8a310778a652a46cfb4b60245ca588e8b25c2c74546de2a32658a2450120e40686c725a8dc3c96bec3c93244bc55acd)
(br 139
(br 120
(k 7 12 0x51932cd06f4cc749511d4c9faa12c69082967b1bdfb1328d6612d97a42a5a64b18b389bf54203fd2c8e44d064bbf52b2514625c8319a899bc6b8d74a99a4962644d667b0836ba8dfac529253e524acb1cce2a35e5a8e89792b3b051d8df6a5b5c5986fa594190c4e4aad)
(k 7 11 0x1454a47ea0f3307b9090615e3b9ea63a5892c84df1b0a140a5c4b64a28e8a2cc52e5aa18dad44f5fa166fd948fd2431d23a3065af58dc3c968669119698aa33068a182c516622b4390ab65228c2cd4392ab4518c14864a9895b2d10a56b3636fb))
(br 73
(k 7 11 0x1072d48398f0f0d73346bc865615b2124b291fa1be4a9989bc444e4a3c622fb2364b91b5a913314d71327e8a16291356a5de246d110f1569d456ca44955a9699a997dcbc14283c6c50b1e5a41c7e9ea3f4f54ac6c4498a48542c78791b49431d1262c4507037c4d665090f4a837c4e4a2266f2272562bf496a3a20c89a5c2ce266f92ab5e33b)
(k 6 10 0xc72544858ead2521dca72ce36a12764c8952b48ab1435e2a83a26a1266316266f22697bc91b4ce42f1)))))
(br 89
(br 102
(k 7 12 0xc5224b099422602b50f18e87da2e858792a62825aa2a24ba42bec42ad6031b101214f21ec3da9c46d4e6f91945254c5789454748510b015ac1ca093127b419da2e45c3d91e46e47314a91b6293b21e0f70f91a548bb15e2fd080c5cf2237013792126e80cb4319012450e8bc6df625a6f093524ca9123a41d17969e5e2ad)
(br 98
(k 7 9 0x3f421e9654c6c276468591d8d88726323237177e88b42d5a7918e8d89ea744ea7ac74c84ec45015192f4048ac444951543c6c4562232880c94f2c756bec879137e889c543f8df2511721e2a3dd3b0fb3dcff17929e55af1)
(br 80
(k 7 9 0x6f1367aa1d0712f9691b26e46e472f8ea6411b49a630f8991b35e5e2364dc950f91bf47d93644cf74bd1626c8b1fc3f9f65710a8a9be160fefb2a67dc2cfd50c8aa967d92393c6c42e9642d334554b2592393cbd0ead)
(k 6 11 0x7a95b3b1ea9312697c6c4f51280a2a9289dd044c94e3ecc5fa202266227b56c8c54d434551156c2c92a021bc276939fcf32556bec21f237e889c74d79286f1e4fb22a7e83cb5e4b2342d5af1))))
(br 99
(br 125
(br 81
(k 6 10 0x40488a4a7fb5c85b44274cd80892a23236bb1493913378929438ac4ccd35d0e28621e3f410c199a47552861d6ab2d22248943809133511f88cf5fe224cd4b43fcc643a2260c5490a1260c9616ad)
(k 7 12 0x132c51fe42e26094b5e2b0b62b0422b4327725859fe10935e17253c9214451b2233d09ebfc4892150b5e871501e4a1a1c2daf25439114d4484c6918b6aaa2b96d5550f4385c54919214561725899210cb1526a4b55591c6d9aad23621c1aea1439233cab64a2b59a9b))
(k 7 12 0x1a2ad15a3143791549646ad7881f65e474fd7fab48e868a351f0f1929f47ea4aa156c8c305fa49c3d37131254b891b5c87bd5821e48d03ea26c18a99a1e64a971138a9133dc2b9cc456272392a855a4a4872652620245525252438c13acb55a9711556bc5470b))
(k 7 13 0x2bc4ba6424af145ab5f623448d178aa6a97a2222d177e87992bc4919fe4862e48d173c4ff8a92197a4a22f1522aff3c622fb51b14999ee4ce5a878f5496461027f93a4551b2351891a6ca315e24f173fd46c51179e95e44c634a4ff45d1648d364a4328c71712d236022358a554b0923aa98d5aff51c55f6c1)))))))))))
(br 127
(br 94
(br 105
(br 126
(br 104
(br 85
(k 7 10 0x9f247190912be47394748e97646d2f50d3f151124be2ad70ee6b84fd5b3a8ff2f12a5887997cdd2ead13126b1321d1a286874f856a5c8797b048fa321e53e25c6bc6d1a8e83c93e48a1c4886d5da2ad725e5e8f)
(br 93
(k 6 9 0x1ae4b95f1325e45d15466a64e535469171e3154653e95232aa841cde628391f233550859888ea3f5924c67aacdd2eb1)
(k 7 11 0xb11625788ca54b14f94c9ba2e09529c5d114653e5b1ae24c5550e9758858ce421d2e41c973ac755e6b1261e31d57860d5d170f24ab5d3f1b2329b92333867439134648cc74d621d1e19c4bc4c1fe2a4bac42b52e22af1464ce958f8910874fcd5150bf4fa144f8f133a566219c33c8c5f90e6d17e3b842afcb13388543c544a90ec10b133823ceb1dac88d1d4855fa5eaa2368aa55ae9b)))
(br 132
(k 7 11 0x4dafc97b5c96a369525a305114b5299b8c1a4ab44292d4d55a2963a296ab6bae412e60a54894f84ab055a13647d574b6b854c9f968c146a54b15dc344dc94a3b5b23a2ee5b074893729496a262235cbb0ee4497e9f98b14a69659792d4bc27d1227d2b4d0bf97d969621d2f29a952c67719)
(br 76
(k 6 9 0x27cbb12f52b5c4189b6b84d9131b4f88d99cd741d76176a59da54a4ab4359315d89247497236a52369f1534454abba8852aec4c51144a7e76c5)
(br 139
(k 7 10 0x4f95689048a8e1abf0c12d8d645556305075d8ab2a6bb8ca5451891474d73589114b42b5d56b91821464f9274335e3608d3f92e49a54b15d84692f132543fa1a2965f1de3ea30de25ca655d0d1263fd0cbeb155ab40614fcb44fca6c25344b53f23a89374b496a7e225245697657176690ad5192a5fa7de2c5)
(k 7 11 0x8aa631326246d3e1827719d365dd5c474d614633ce4ad2631d4d8c55da5c8689bad8818a85dc35822949b27e62d710626d5a434c50b12aa9186a6ceb0710e1370d4b91b44dae1ae5f841e72a32c5370d04bc7d0d4d9aead0a327e5a8eb14ea61)))))
(br 138
(br 58
(br 86
(br 125
(k 6 9 0x1334fa8c28e0227c692c6c24ceb2304f12c4d194d0c3443cbc6aa13f2735e3280896a8b715645192660ca4e31b08fa7d465f96311)
(k 7 10 0x18ea318e6bccc51927170f28cc24d10834f8952fd2620f3345d46710614246bb452a1f43c6666f518849a23ecdd629b07d1830997829b04f14a8718981f66e9b25d621ae9b25e9724c8f68aec0971dcc34351a5e4656221a8fa46a346c788971fcf3438b8b125435d272f12a97a3da2ab))
(br 96
(k 4 4 0x44a7c8ca5455899a553ed1)
(br 81
(k 6 10 0x26c8f3ec589f40b15a881184b199ce5370d07d2d48d13f8da72694dc04409e20e35927c297655660e4cc84a6e99c1e9a2b3339c9a602950fba78f14463a2661f53383d351d808638a33345e72b9)
(k 7 9 0x3455e951a254a4c55458c36664356a9b05893e97b46aa35c5fc0449936b913ed10bf8089b5c89b27da3558d852b44b92aa86a6e0e851193c50e15efb2d4e21595aa1e022bc43a6cb5838fb11d5ac06220794fd2c9ba322ec43a6cabaacbda28f))))
(br 47
(br 86
(k 6 9 0x58c249791ed1137888d79788d1e68607fa5a8c25cf2498ff438b92f68aac445134bcb13e92f0f2b18491325483ac423cfa49cbda2bb)
(k 7 12 0x9f2c66e9fbec4d93f4b12e3ed263ed3f4312e4f8d15d9372f28627e9635c9f9e89b5a89f7d8a5a7c5da972f68a3c68a3a80858a5c8fa58b5203334d89526ca51629723d770707d23602202b9255564451d12a99ce43491b014d89f7da8c4cd36564ab099a6d1aa3808b15d9332c4d104dce4d199a553e1629727daec1))
(br 179
(br 25
(k 7 11 0x11e519a31b11b578c123d5608f2fd1b1b3ed47010897d9361f49b18a878d88487968c6d1e2367db14bf5184ab449b60a7c3449b4f8b512938b451e1fc8f838d126d82bb13140497c456a2372f68844a7c919194c5498da5e9b60b5c4f94645cd14989f24ce21fc8da5e931a28f5d847b4556163091aed14d89b22e9b8678fa7c8da4df6ad)
(br 36
(br 79
(k 7 12 0x9b13651ce5111562b443b05372303cb455743079338896084d9133747e22fb16a2b4892547d26df6525014661208e4da141ce9a7d0fa796884a8d2711a2809f62e56d6f12a7f6b878a5460c644a91247c050f1b)
(k 6 9 0x172a30b15a9a29b08f5487d0d6479a5462e46955c04498937d86f15d3634556ad08dcbcb14d9110dead23d56d70d1126b156982136b1237530c156a34fe25ea995c346a6559a484a351ebb))
(br 96
(k 5 8 0x2d5629b11e2b54663046b5d36871a2ab109344ab3ed5a344b14d92a9f)
(br 86
(k 6 8 0x9b27c9313e499761fc6f55c5c58c2423c935d88f558574db4428cde31851cdc96a6b1b0e6338af434f94305738c6d26fb)
(k 7 12 0x950d18d976930a995d6a9b126558874bd3626c8fbed3e0bb58a4c6baac2b90e9b111345aea52122e34d6887d224a58b87f6b87d2950e9f8d8932ec43a6e0e851764f835eb27141c6bc456a46c691ae5dcbc254798da7da28f12a5c9364e445e731b3ec9b21d062548392a5fa360229e84a2f1b3ed3ea3)))))
(br 36
(br 190
(k 7 11 0xb1344589a29b0fa18319435363c4c14a8f14458a1377d87fa5c451b12ac168a7c8ca1a41cc14a9116281f53260a7c3ea5da2212c51829525e0ce9f9eb451ebb08ca72b0a7c97a3da21f6b931458a5ed18891913ed160b5c07d5656a872551e1a48d17e9f4c9592b2956087d0fa4a9a44d89b3ea354701)
(br 93
(k 6 9 0x5692a62a645692b170933e936d107d689124d8c14aa7c2b511234fed71a24be6e2528d47468cbdae2360e8f)
(k 7 13 0x478ad4988493d0f278d84319262dd55a32718b172c29ea02688c62db5d3f1b11f23f530898d9825b4f84fc7d46445010ee33a36ad35d26fb1a216268ce4ce15c1468d3e8692351b4791b7da1e021625707f519626f568bf2c423e0268a1d3e46488c04d125ec125e952c5ae9b1a23045a9a28f0d2a3808c511ed14f8b1287170fe1e51ed15688f16268ab5aeab)))
(k 7 11 0xbb07f5a9769b078a54c53441f58a3ec9b68c453e25488b1445d3e4bb4576850bb4064e16a7125ed16b84dc04bb839012ec5aa349f1ae35d6a27ca1b5da32f88a3c3e8c54f8950d27d0d238a3602a313e1c489a2444c04808b14bdae7d4d901136d709b99a7c0ce9f7daed2a26cab14397a7da2c1)))))
(br 134
(br 96
(k 7 12 0x1f6a30a64ccb67da7c4faec5d899bed3ed72265893e0ae99a5c39a7c4a666a37d88486f488fa9723d7625e58c2556ad0589464e99480a5a9513951a26979627d1554b65e61998bb28d2f25497c9ca689719cd797ccdf628c4693e951296ba0eb10de2553e27c6f5d94b4cdaf2f8484b4674aa7c5191143c044a9394456297b5d6a9b)
(br 131
(k 6 8 0x58ccd09058a54be4cc99ce4ea1465f266849d5234b11d5aa121c45aac42c430ca6aa4a6727599a6c2c52f84a2e2344892f2f15594ac666bb)
(k 7 11 0x25c4d84d9c4794786ba3d12b51121ae8d27d2efb20211d4dcce722d533918b118c4503ad0e12ab11d0c20eb4d37ce66684a6c4bcc649bed2ea322e998fb12a2ae861aebb2ae5e9112b011f7114491750c18c935d9572f1f68488ba56724cd3f97cec99a2e4fe870109b97a521bc759ca2e4cdf626b2f84ac425e757dc452ead)))
(br 142
(k 7 11 0x26cc514ad1212629194c498c8c9193398ce536a3146898688be163553abc65e1e3433442c47929687095580a58f8fa9778cbd76ad17e68852ab4b512f47b45562ad3d27f194c6061ae35e62b534627112122644b602b5425365dc1c42572628f1555a2137072fe0217f01068a64ca17f013456a10e5fc04b9429b4629095c9a2a5a89011726895a6d0a7a8d72569a2a512d80c1ceb1b)
(br 150
(br 136
(k 7 14 0x26a4bd4b3b1139883a93e80a3cc128d133e9072257e25ea9a6cab047a2626bb6bad43153d4c67613f312e498a0ec5052d1e6e83ab6964f577091762ec9dc4d1a14aad146c54fc5c5284bb5caea3d0e5f8ad2248990ed715ac146849a8c4bafd3e3145c98a25d5aa5147438bb4b8bb10e976bcfc56b065efb)
(k 7 11 0x585229726452855976a597ab4a5856d2d77070d78c89f2ed194a8bb1567d91f1fe96a31294d9769556b044bd191312e5571711952bed4648c4f84fbed1e4ca963612f89cfc4ccb0a648cbee5ea523644e2f235684bd4657a54c509989a4699a6c8b8ad99c6c4bcfa4c95a62933127174aaee0ef115a4644da8c4251a11e5dc253e95608b2c644dc8e0e2644ab0441d2abb0c6549e25dccc18295a6bee3701))
(br 154
(br 136
(k 7 13 0x404818ad35e373d2fc5c913688c52b44b982d1398d15a8792fd1323623cad84cf5128d0c5039d6e6e9eab456d8a9e8bb98a261209b2adae895a852946c52e425dae5da244bab5f61d4d72b44daeda32f13625c4ba8d7225da226e973055ab113d2fd1246cf108d9e97f09112fb6291727b09212fb568ad9774b12fa1847ced5b9b842cf53115b4323e96234a5ab72f7dc243c98252c6da29f)
(k 7 12 0x10ea57da2e295a31b29626e46234a345d1956851a2f3360c04404d155856d244c95afb04da7cbb4ccc456c665e40480ab40d74997b444a95a255a3170954f8b1aba5f19608119b8a7c4fb5d0a11ed72ed3256a2412ad14f90ea515a688d78cb063709))
(k 6 8 0x46d07344176991a2ad97856a24a58d88da44bb83c248f86ba2636345093ecf197857aec5fab48d9f64c61273469312628d40c46aab1b3c53f11)))))))
(br 93
(br 125
(br 136
(br 138
(k 6 11 0x4bab44fb444f88f226a63ccf427e7a42d062175713f1b498c122413e53c6c8f9e924aa88f989d6a69512a1f5a25691b49ac4588ad4c6164f44bb153ea3)
(k 7 13 0xa54a98b3511a2972b1272f9ac244689793ea51455851a4fa266b1b08f56a7a304306c69f11f0b0c729a363392e5554a11e33a7c5793e8d12e6360d4d2a35ca525c9f9835397825e5e5f0759fab485815b553ac2e7e8f14e17c754b8569d51e4db062609f4ab044fa941f4be464c52b49b3aa5d472d))
(br 96
(k 7 12 0x46ab48ca5456a332f14a5188dd4d4d11931cbd2b01051cb533b293324e99a5427d2aa3a6829cca2652aa344c4a90a514922fcce5f0d1374c6a699857a342cf195665a56663532ae26357acccd2a2635735c975889714f1b89818d2e9b0ea4bab456a9d4715)
(br 141
(br 138
(k 7 11 0xaccf49988f264ad968ad0c5254894c9531128d2c55b599e8b0b1489162ad11e4fb466b630a38c8ad7884191a9511a4fa8c47b360223c45d5f530f29f68d345393e44913254b15689f5192722e8f1464db1c2551ed7198a71629f13649ab45393ea31019e8a344e3227cb168a3c9225447ac4338ad63a8cea1470116251c659a71)
(k 6 10 0x8ba3ca715aa526a16a952349f14e19daf2f14ecda6898d354b0911e214b54488552866a9428d4a66d365b01))
(k 6 9 0x9796c4c968a556c648c856c645354e264ad4bc7e5b0112e938a34ce7e2c2b493256a5e5b0d0e627c9714a44a9cc625d2629aa51263aa5d5a294434c653831d35334a93356896c049162a5d4709))))
(br 120
(br 131
(br 137
(k 6 8 0x12925229ca7c458b3d15e8ca62fd0d1b28c5ac81f52697978a70e3659893334653150469c4669f54e4cc98c5c1c59aa72652a24c971fc8f2167d568972971716ea708d538fe2b4b74bd3d8b2d)
(k 7 11 0x25a9e895b289516acd469631b098c552a5899b0b222254b53461645cd18da4c24e2e2c7154b6160c64790b16b4d3fd2c838da8c344952631b7e90110ba2a5ead2629516e4994e4792e19c5b25d3ec59688f19ca5a345392a47a96255365b0d13a89f4f52f3ea5c11a8f4a8ad58a0c2c88f27e96589e62b33))
(br 138
(k 7 11 0x28cb0a629925e98ad497b449e95a6888d1e58a0f25bb1417d325bc044b8795bb4429cde4bab65e25ec52b4d17eccc4b94e4c86f25d5a344569a2975b85bcccaf7ec4c1be664c8955a84751f3d688569a3494c62e1568f12a3c91aad28c58ce69993d8986f519254e0e31926cc50834cab44889323cf244ca9a3b3d41b456f1b)
(br 82
(k 6 9 0x51c0425cc72232d519f44ca9c8da224c5fa951178da2220d6e1071729dfac52324be522228d87d47e27532670b23e4dc4c9bc52626973ecbe5a44c3ea8e3aad)
(k 7 14 0x11e5b99aa71324756ed1023c76aaad23688b148b94e4d4b54c8c57e8b516ad1122c55b91328c2652a68bf444da2b72fcc4404cd1f4808fa9696a9b254c5202668fa5452d4d92b39518b519a89b44c55b84bd0b8992fa6cb42f96e25f553ac755a20651a544aab44894f4b4fac58888119a81a66672272d19a89abdfa97))))
(br 140
(br 137
(k 7 11 0xb12d51b08f1a25ab5e7e1c4a7346631d0a32b52e26d6e0af1f52a8d8b81c51a55a545ba954e0be7d2dc41cb641e168f1ae17e6229c9b839c56b2d272978a318ead5898254cab2349787d5ba041c56f312a6c15388125a9a9c46bac56a16f390b7a9c6c4a53149c1c4bcbda31514688911469073062e22a609acd74c5a2fd)
(br 129
(k 7 10 0x31d071b30468bf446c98c262a2d54a2dca760a8c344fd1a253d8e6bc6e2a3f52e1f582b109754d462125a9a2795b82dcabcd54d8aa0e364dcd725ca8a362351d9fa9cd10a317c3cade7e8dad6233d0b510a389bc1c62a838d9facd)
(br 141
(k 7 12 0x146c13342dd2631cb741d471520e6690731cd72fa54ee2b78aa0c57d0751956235531e45ba8c2269a234e2cd41a9c4a946195fa22b013069a2b4893066a2dca735d5641d154d435e6b0b0b0aa26723d2a98a034d41c243992624d5619b0712a66a1658c5506d1222389a22aca56b8a70e68f225074a84d5af1541d6227c4190a20ce2a716238a3d9a06941a9ca52caa6c1d46b5)
(k 7 11 0x16b2d88a3c16b1196adca995347bf411a4fc465a30509182a77ea8c42424d2ed17eac4569828e8d1425fb2f16e29c8ea9ad17eb34b18ad28cb79f98220ea312a51c4498963155a8b72ac5ba0e836888328ccd0951f546c10ad4994951cbe130b))))
(br 90
(br 128
(k 6 9 0x1354b444a2a2632d456220e6338734cce3158d8554713ecb60e9511e4e5151126bcb56e25a5563a8383b348a8cd4b92d3360e47438c6c41c9797ccc8aa0f4b5392d23a0e32d97ccd1b16e4bc2d36a3)
(br 134
(k 6 10 0x9729c8a8b14ba6c26d2e0e29b25cb0a253298cbc19a893884da8d1398adc0827d26d2e0b789cb5131125a1630910b5192a58cc66707)
(br 136
(k 6 9 0x1e50328d130b79684b9d44badd4658a6c2172d89823e5ad708f0ded796c4e7a8907d4b91b8a8899f60e25c8941c448e32d11354d0b96cec81a265f98a5493a7e8592f8193109f16f0b3ec5696d1)
(k 7 10 0x254cd08ddc52a812c496a5e0f28925e715b84aa8cb2ccd13838951464a87d1cc2b96e9b35e96718dcc48384a93e7d335318db4411f074a96246d074bca6a8c4ca5483ac66208941a149793553425e6715a5adca2a9a8ec1da309))))
(br 85
(k 7 10 0xc17ed8c2551e225ae4458a18aa385886ab488b160709155316227e8b730424e23158584796f1581b4462860a22ad222c5436c6306264c4c118aa312a28d8b110c52b56e3144b98aa4ab65e444c52b5470b848c13f51123cb708aa56c71b038ade2a7e9820559fa351d88c4d4f2d)
(br 137
(k 6 9 0x205310fa56b049885ba9a162dcad2665e42caba5e572dd830d182304b6fd15a2dc996290d22e1325e4a67da7b148a08f2ba5451b14b62b61711)
(br 153
(k 7 11 0x404b08ad8a8b4a2a40d861a1f4b718a8aa643eab6032f2623146295a912e2ac8ba4ccc62a4c5290a3336162465f7186824cfb2f80c1c3144bd230d83a62fd1078688d27c8698d2a1370d9788aa548aab43ec044faa60c29b8589f1023ed955342e9616e9b97c3546c1)
(k 6 9 0x62c5c669468ec0427d4627c9892651d951d83c243167a1538498d2a2b4950911f69e4fb15471112f5698a28c51ab49894711202a4cbe130b))))))))
(br 85
(br 91
(br 133
(k 6 9 0x10144cd70d7a597e28cbf8094b2bc8ec0c3a8ee214d6a35c92d12250d114bd2cbf5695752c28d4b88cb58b090aaa451d8184e5578ac4d5ed1)
(br 129
(k 6 10 0x468ad8fcdc8ec64278448e31d43ad426262a4c1e52f1f7e85695548cbe2a084a1d6a21d094b88f3ca4c3c90e21c479e52f1f8eb4421cbf8e81ba0cad11955656a1c74e6a7)
(br 141
(k 7 11 0x2d4899013c67ad126a1ae9709202405e28496a464c52b50120278cf54f65078947015a89aa2b19849a32f1fa35cad8a9e2247158094e46451c056a0c19aa2b1984860cd4fd68a349885fcc5e24b480c8c56bc54e848308ca51c056a17f230da52bc5a31d)
(k 6 10 0x147154e4fd18e31c9cabc86344d653d94a595e639468d1156894663cbc24caca7a6b27aaf68c748e96a1e26b52da25192b4e51d2d47e9193c63ad15798f13))))
(br 99
(br 125
(k 6 10 0x115058b5e2a80c6c1c52280825d1585c452a4049591b1162a8c8a9155891327e8aa8e1610643c54539010e643bc6172d11a8596309a1848a024688758c5636ad14e163154b55ac1)
(k 7 11 0x8e9070311d286d78a86917f1d80c6c225060718cc4daefd0a5788f14465a14a798181e5e258bf4404d28e96343162254794b5e21a52d80cbe4611a8ec4434c04b18dab4247010f2ad97962c1143568c522aad518b130442d2a56a8e3309))
(k 7 11 0x34468c6c53c0c8d8a61278ec8da2af044c744c6031722afb1014bd1d44c26364442263a4f91b444e6a781a147d89318b091128abec8ea9e36222a781ab493a128b849c5e460ef091f624e37178aa8c9791e8987dcfc29e232d12650e170956840d2cd17e823271314958a89527a8ec06461448ea3e6f0f2a744a1448ab636d7)))
(br 81
(br 95
(br 75
(br 133
(k 7 10 0x2021f4b586ccc4a61a8e87d8a87d8199c43532245295448ecc666475e2244b94c498ccc98c0c78d8e2a7918a1553ec45015a8a5c452f7d949123614c41237183a5f0d16583a5ef116397c06672d202122c52b686296b1c565e18a98d2e2309)
(k 6 9 0x968811e4c6a70752b51d31ccc788797ea5a932665389329c4f8a8bf4a8c46566b3c8629acad47462a632b84c0c2b4aba6701978969012b6132f49896a1a4ce132f4453efb))
(br 131
(k 7 11 0x1a431499cc5fa24c6317c349bde32b14e99a6c476020de931e23c58a809ae2e13f5518aaa95327e62fd0692ae9faac041bcd219d574fbc6664f5312631984c6c404953165a27e2a172569314a87d62cb4266ab012aa316c2244b91f5e21553ed9427cfb7198c54418ce0f2aa87596dc5294894798c366613e5ba0c3e8b24d99d6b0b)
(br 138
(k 7 13 0x8d4245bc4c8488d89d2c5b91d0ce8d5392f2ab1d2343c8911f5e28caaa9f15580c8cd65251940526266751222631d3e9bc338de404d68d15799a7c1dd22255723ea4c871b1018da2246c8d8d53efb03cdbcafa38988fa84a673706399d1cce2e484b14408794b50946e624c555889f56e09320491b09e298cccfb4258f0b)
(k 7 9 0x1fb4724c8eccc8e9264651d424d7032121264c8994ec364e4b622fb266272aac0cce265091014e61a5bd4f8eccd6e4e58f0b286132999277da4493cc65e08eb16a21368dcce62517e86109d93cbc4c96b390a7264b58ec6e0323))))
(br 99
(br 125
(k 6 12 0x4a49748e172d25b0112f0d12f0912e46c5448e0220cad2b220e9b0117256ac48ca362b1b0c52b52e8a915588f14340ca87528c52b4874bcb456c5617112025392a25c4250d99a344550d999bd5ac1)
(br 120
(k 6 9 0x839ac24e0e91a6229c7ea5a6f62cac5789912aa796a6c9194a14d17e6252a472b3cc0c2632303cc1c9656a5cfa40480a55330b)
(k 7 10 0x8a6b29c1511d69ec588cac18d4e9b29298a1a809320cab925497a22c50eaad84c2c8085c98afd959332a2408c6a74d88687d80a6c99858378c13e8b153ab4fd03eb051d4dc351b232068d812d0681d2c544cd4b9832b22a668cd41c6d4e15a15b1541c6c5692f4bc2e1319)))
(br 98
(k 6 9 0xb0a028892b20c7d195322347d1d4794ae130b216236918a9fa0d6469073346e03230b0cb6161ac838d880c6e2e4054ef1)
(br 92
(k 5 7 0x45d334244da13030808fb2d998a5466130b2365290a3c835c6e2e2154ef1)
(k 7 12 0x8ec343e91b4cc0484860c350126652c80cce172d3ea5c858919ad1f42d1a42d2e08325cfb0b84c642960214b1b4cbc44e50b8a885c463a0c18dc7c3ec2e321073947460c0c25aa59451d98a221f5830b869154743ec8c9693f55d0d2af2d97c2e02b511d5a88ec8e1a12d83a628aa074b11547c7d4c4234a35541c6d2b3063203ec56468d1234750a48c8d8abc419c669c51a0e216d0b238ead602a7)))))
(br 77
(br 95
(br 91
(k 6 10 0x1315aa130b25a4e8b92ab0116b0d85cccaa84569e5556a8348e621a33139c6c8e84bb46aa232555a3153e84e8cea722b3310a46eaa8e91b8ab440738eb4636b52570998898923332d48ec261b03)
(k 7 11 0x8aa9c456aa3e96a0fa6389abc262246ab159990115533a27315ac6c868895388c9ac4acc55568857a9c53cc4465554c54e68c0ce2fd0fb63833a9cb53450981a0e2745454e545a3037e909344689f42d4ae4750143873246674fcc448d07246a9c554e0ae7319d6a455a35524627e2afb8da147d898c6c4f0fd454f112355988898699e062031b1b47d99c8aaa58e2372321a89c1c8ea255e99))
(br 99
(k 7 12 0x16f3318253c4c41d2f608969827d5b8aa8a7569af613042665e8387d35d830d14efd46c8c8989510a568ad4b907135389740e131924629c20d2a99a884aa661647456a9c20ce221d5a7d1555692a9989bc40a539a56a60a556cb62611246c4452c045692a438ad46c56362665707356a344550d56c4d82fb)
(br 107
(k 7 10 0x18222a808b125eb586b0666972124251912f2c6670d4558288bec919194190122a952c56a214a911b150c1247154a9cdf71b18268a1a0d10b6c14692e8715a60ac632212d10b18ac6c1f4952c62a254b186b048ca3612e8f305624ac456b03)
(k 7 10 0x1231a257bc499a5c5a886a03330b59c95b4b4ba1c34468c8c9d3051a29cd1275e23f50d3c5091e28c915aa8f14663a4763ed14b8344c18aa1b390d12d92f1d5ac0c264d17896a106f12d6063c48ead55e4c4fd0ad96bc418333968c18c9f4446622230b8c91d86ad43f6468c91d1193ecfcc143b452f13))))
(br 73
(br 125
(k 5 8 0x11125e8492f4252e50d5ead0a79593e456024c89122aaf56c6c889114255ad7)
(br 133
(k 7 16 0x25c7896a3c606424ad212b94b8b51a2f112d3c5325a91518a5cbc666978991912eb91e28ca063c51957b459ab72122dc25f2d62a652e265e2c70aac54555224e93d6e18aaacbc992b446612b71614c40eb2d1e5221e6630d172f125f010f3095b85c95a3cc54968f30d83ccd2e46c6895a2d49545533075788aa1a80c1d0912280a658ebf)
(k 7 9 0x256a7888cd7ec64236a77e853c6c8dbf632265e2c70fd4364619ad14244b99b2b1064456a335a31b8c8ad34423a6d68c6de2b712e2aea1c75fa4644c56f0d42444868a75094bc46762b455442d0d2f1123a25c5cb1e5efd222848b6445094bade561a2fd2125aa2468c8c1cccd539093456e63c5636bf)))
(k 6 8 0x80b354f1b1322648d22ab1889012030d20258c243ac544b5121d52e8ac4444a12808758ac6d5ac7)))))))
(br 82
(br 105
(br 126
(br 93
(br 74
(k 7 12 0x32c46e9a9494d1274157c1c899328492d10319a68994265246d13a0884a34b127b41579414cc8cc253e67089cb516466123ea5c252a099c7d8a81ee629927b418d855d0626d7083d058a44d295054d0a665cdec21624fa37292a683a2aa68676bd067a5048fa961accba9d363317)
(br 88
(k 6 8 0x19d3106745a2e3e8b2ad119b191547449ca45067694c648cc5e6ea126e24e524f49ecd5378b88bcdd2eb9)
(k 7 10 0x4452eb92a63d93346e82c532c8aa322663622d518b9174de2245d1ba0b5c50531449075089ec24319f572224a093d41ee27d62853d725094f62a5c3e94d17c6744b5cd72f1726287b2adae0df831aeabb18888aba0b5d19292525aead13d465164f52eb92224f682c52293312f350ce1ec96d5d2e83d05eb13)))
(br 92
(k 7 11 0x870a14b9467b46c51b2c84a6c26d0e3c54650c3ed1d6245c52531328fa873d6268b162519361eb5d458a34787a9ec7aa2c9b4b8b6d4422e27490cb3111665c1c9b3d50e59079a4a52789130f30912f178893508b9bca562ad1318aa268e88fcf6224451d78843c4e3246421e5f1d25e94a328ea2e9e25e6b44d1d23647516a3998338d28e89aa7a653da8c9ea9625a9ea6a94d2cde2351d43aae2ed7)
(br 98
(k 7 11 0xc789c744f89f51b5c2269728dae8e9ac21ca67a8f505f519155a2268bd0451ca443a2711a388da27412229912d4a547176b851c4e3a7b115a0a961514ed5f419e91d2de6122e59e831510e3788bd1e824fd2d46cb22688a128b8f58e851c5c36a5c44932c75693b44c478de4ba642833d3c8a0a548751c5daeab)
(br 96
(k 7 10 0x950c745942478508fa872828f659374706122c43a6c30bd54245c4dccd2a9f03ec553622c9b11ba794126536959891714b44d16a125e5195d88a827d8c91b1334bc99a8e83150fa4ee83197ab5c2ae2e8f82ae2a2ae2741b188b4244a88b5888b1fd47179b848d37a0a535d256324dd2f163a0c4c99a2e51c7f22a8bcce8211652a3a484bc9528e32266a38a89726c2ba2cab89d05eaad)
(br 99
(k 7 11 0x5893644cb150c742253227a8aa328da268928489a5682d708fd2d234592f48ca3255564444a51f45ac45192a58c648a28c3faac465624651d2321f67b23a093b4f46bc4ca3d0d1f88897a77194751f78a2ec6252f11469788b4ecab89d05eaad)
(k 6 8 0x28c4fcf44d488cdd3e35c4fcde7a2866bd052a2227d11533d0c8bc7c33a2219c5fa0b5d46ad1474750e4a8af08b8ca7d422534706d9ec5c55cae45d2933cdd5ab1))))))
(br 122
(br 142
(k 7 11 0x5598f130f11e3335c89b5a86b1aeab2d532484ab11678ae44d95648490abaf145b1d5b2f056964b931cf631d162e496a4289ad536504991ed770715a639762ecd714d5495a4c50ac79984f5aebb4c8a928c50a14136d743947314856a0ba8f265a31b1318aa364c4d11a32728635cc735c0c5a9a31b9e86b2445acc45ad4440d0e63b465e236d108722e461774f8d974144fa45ab44d8bb378d745a6642cb)
(br 148
(k 7 12 0xd71a20a38db5d32c52e435d324cc89a7a9983aec8a9152669e485150c283cb68222b4768b2c6591346c89a8444d8e25576f110745c869e24e81a5a1b62b2f0b2a320e47a868f9ae9522a2e4c72ee5b1325e2ed2383c86822552117663c4c51a5e31e2631d1b4be43550bb8db5e66ad)
(br 160
(br 131
(k 6 10 0x7b5d84593665ab6472d172196b54182cb14c726ccb0cb97a268b5683d87d31d2d135dc544183f974c107d314a1a5936995d88b136378612e5167557c49d7665a655b21)
(br 101
(k 6 9 0x56d2306bab643190c14f9760df4d2ac9922d5a27a850419e9e4a318443a2dae49c5190e6bc8c93d2c2b4da4ccbceb15)
(k 7 11 0x16ad716a991561d49918e8b0c745aae2a1331522aab1365586723e9745ae4454ea9d89d9f5364551655b1e5ead29a29b038c8b91ae5d9f428d1628cfa1f65ead90868a846b9769504cd4ba6a8dae5d9f4a69764d95629ab928d16ad8a8a31af4b0a3459574329e8fcbc31c1d6668fa5d5a5dc4e5ac1)))
(k 7 11 0x13340c9f90a86c1056c8632cb1215692d60a66688c12b5332f1ae4849f35da31b04fb063e35ca4d3c6bccc2d443d553e1b53d132955d8609769908560b4454ad5af318d827d82a315a838a7cb5374cd46314b91aea93465ef18a83db04569722059615a5d9ae9dcb50360a2c6597632cc16b840b5d4610e9b0da54902d797ad6334d))))
(br 138
(br 86
(br 144
(br 139
(k 5 9 0x267490fa629463167a8f94507f518f74b7dc44458bb1ee9707050abc4f68e5054d8fa7e96cb)
(k 7 12 0x1126f25e7320e8323e4665e4ce0e8b07b51e2626c8b116cb918a10ea50a6cbb25e18e58d560e8b9992924e1ee674d445f66716b1ec6597663a0831cfe3a17622ca331dc4999784cd54319333d26f0309f11e4f98e6efb8891f13e318f71928268cf497c0c93bec4593615d97231764d8a13d96d26d1f31d1733a69f46592f8181bd8b0799833c45f693))
(br 155
(k 7 11 0x27c932acbb32c22d9688907157430cb5792f1103e98d969fa584fa2cab07f3193e7d979e478941608cb1ae8b13e2971131bee6a1f650d56b915e33b2c19d9618c677dc443c8fa27d16c12ca8c5586765897aede212624e828b32da23ec458febb32c9f60a544587f4d897a868b3ed2e22c83aeccb49833a2c2b9291427533b2d3eb1)
(br 166
(k 7 9 0x13508f2868258519789b43f83eb1d16d109b3688ba4ecb4f88b1b5119e89b2ac65a7e5e790de48d337886327d8247d3d3eca4a32c19aa8c4588b658ab6384ceab29505196083693e24cd297ca4639821b57234d041a4ce49c65a295)
(k 7 11 0x1ae83a4f414d42ae8683a233d28211655d06869514341e8247d3588a8c5d8c7458cb31cea4c87f14b458ded755cbc11997cd5414458223f117d851c44a18d197b14c155893a67070998392e6bcbd761493ac9c4cabc519264bd1655b5d9763))))
(br 142
(br 104
(k 6 9 0xc72e41acb12863ea1eaaa0c442e497a42b588a3c26ca163a64116c797923908555165acbc368fb3d4385d44562cb)
(k 7 11 0x43a1443c4499132222b143b2c5d835d7663d3c429329b8d84dac5216594f57d53243552274983a8498936558878da0e4c521505960a926de2a34f465a0f21a68a7cc46b90e5067a4dc6c9894258b2ca0865a1e6307429071961964da1cab5acf622b9132888cb24250a669e29b1b32d11176999e8899427b46ccb2ee0ec5))
(br 107
(br 96
(k 6 8 0x284951726287d9ed424a43dd3c9b4acb443a265858a4a443cc421e5361329368d29a26e2226e825349ba492126e97c4421c7b4b93741689412967d91f1ed4697d36327d)
(br 136
(k 6 10 0xf6afaecb59ea24aa89bbed4313f7d887a1996c24c52f4851222455ad422cdacb9eae413d51d0e2e28d3d7db143da5e1f56227c429174113655ad67ad1)
(k 7 11 0x7d08b99878d34fab9314b513d4c4ba2833d428b5172314baa30fa4d5415ca150e2e4b5142142ab5c8b52e5a2850b52e50278a8e9b1b1629489ea347da086d28294a36c24c4224308f2c5a0cf51912a2d5421434162d84ba1423eac42e67b41429192e43c952c50fa1e4899e9f65cc843e8b94596a255217da869acb)))
(br 93
(k 7 11 0x284c512a62cf4a798a970a104aa067b17a6c6c3e89e9ed722253d2658b1127a314a12ea222e4c5212425171f696a1a683eae4a6a850a27a95314a14cc1c28435b14a6a0e8ba551a226b90d6c5226a107b4b86714d3e959684460e6309b88919a6a5cfac10ce18c4f5f6679b8a12545352afb29a7d93858cf490a24a129e14ec29ea562e485314f43ee4250d35110a13da655ecb)
(br 79
(k 6 11 0x10aa10439f48f88b4410e7b88844bed1b51b14284d127a25632508284c34d4f5a25d11268c455e4f44293d889f562cb043916d14b48d5087dcb47d9a219d37334a8299434f3458ac1)
(k 7 9 0x28488b44c709b838aacb47d88ae4255463ed1e55b043ea5a12a67222af9b89523268cbe9a5843694355163490da7dc649792f368fad143b2c14307264874d91b628224a13450eb52c468a22143172d4888a150cbad1a3abd9683))))))
(br 142
(br 136
(k 7 11 0x43ad481b2c5a821d529b2ecfb190319573d848ab26cbb32d193a8cb25f031ae286a0cb52163c4d16ad2426392117655c4e820ab2ccf612c52365d9962ad1b3784f642157435065b13197034589bd5455a3681cf61232c3291b3e91b6ba8c659568f07547a6d6ab925e9e8359572f9385a9968749c65cbe064c46bcf6364fc4d9570346e26d1)
(k 7 11 0x122a3116b1172628c54c863a2c9b286ab0fa62942bb56cbc34468b145190eb93d851962ad3449eae5170727a28c63ac55a57527688908b14fc9cc721e06cb121aa8265426295b2fa4921688912c4166ab2118e164854392147ae44890e90b141ad56a6b467b1b1768c898936bb50855d3d7226da229e4dae4d18d88dc4c459565d88b2ad8e22e332f48431e5e26cc789b455af1))
(br 98
(br 136
(br 158
(k 7 11 0xada5c5d0902c9f4439b49f8485193e43c6d217d86b68d542ecada5a362ec4f95a5dc85f60c2ad68894a2e9d956ad0a37da7cbb84a342c86b296873685dd2c569766bab73b9087d1b46bcee37412760d683d2d3b8491b0bb83d2c43cee2e1ac4b952a313243cfdf72d)
(k 7 10 0x29b610d722e9daed1a4ea244693ad11099b917424fb51a2634489a6f17276fb0eb41554a09b642ad15a988ad898cb226bb838cb15aa30d61fd763dc1d310bba5c4e2e4bcab4ec43851ab66e9885190e7b1ac18cd6bb83d2e121ac51d4621c6ba8ec2652261ae7b51d0e2a546890f112e7551ab5f72d))
(k 7 12 0x3ecbb1611134d51b5e5b1b177072368b9f60ab44d0626224612acfb061a68d790c6d46ad18246c68b051a22e8da8d2f2ab215689913e5db2c5d8a5a669dd845190f4329b0425e5e9987d95665b047d897a5c8546ad14b5dc1e5a28c5dc1c4f976cb0955da643465228c1e6766120f21a0ab67b09))
(k 6 10 0x2ac9b32c9f4b49c8327cbb106184a96b843aa4439522a5af193e9311973d2ec51a6213cbb0dea99eb5d1223d5515628d52d72ed7311))))))
(br 101
(br 125
(br 138
(br 81
(br 86
(k 6 11 0x12926e8faaa8cd0511122a093e58dc42173f4f54b88845a350b488871bc77588692349f80cd42bc83a091747c57cdd0b88a544393e0f2398c68718e6f09f3c860b151a4199ece20d9a47d1721)
(k 7 12 0x9514127c9b010773cb1420d8a2ac6292b4d21c662544a9e4834f83058b612c71985cb448a02a6a222bc175aec518ebba0841b153e58cf420290d54b6d26e61bc85a1c1e4ce9fa791721c992824fd346ba82588831e53f119e9f44a93113d41c45121ae43a0e3252421e3eaf809214049aa536124280d34a6a52c129619ec62bcc19092b1162a342a6820cb41536322652a1ae41d058a53602cd))
(br 93
(k 5 7 0x45d2b53579cc11131dc54d6ba0c254ce5864e4fdae93)
(k 7 11 0xa6cf4cd0cd2b52687126478ad43866a4c8f16a56a1e367312621e4621c6b90e6310f230ad3b90e938da2c1333d236254a69f29a9e99b0111f438f647cb195d16ad919270f24399b430f6858cd2541d622509a287a9ab4e61a34b48468b3421cabb19744051245d376886b47c8b9ec440e6878fa16ad41abc91821e3f5339815d1f568cd80c8d164f48090e4ac8d56c7)))
(br 102
(k 6 10 0x8dcf456cb42b67a09331e7ebb13d46abe4220c89204c718e3b843c2c7b2c902af0c790ab65b4d18a2bda21074d8088fcf493946284835798f4d0c7588836889350cd55a31d7709)
(k 7 11 0x24e5dc044588d2a454c2d4657977110f242d4649d0e10ea31465798e730a324c838da3ebba694b0831e642bb49e6a2c6af27651b1c46906bb0e65d8872ac63d54d7106bb9ec6c33854a0c439cd5e1cd8e1dc639cc234c74b13e85aa546106755dcb62222280a74224799094280ab452c4fc9d4629683087569cc85a8d5e28d8e31d772d15e4893e2bc43b1ca3568c75dcf612c5)))
(br 90
(br 122
(k 7 10 0x11b91cc48b86ba0e7635e472108335d3b1912740c958a96b9771b9888110628dae5dd2d2f8cd348aa4642d4645d0b484175071557857946830f25794701938988fa456868314d8c94d8aa42d78192125a90b5d774113f40cd74588b49ca8a631b40d0e40ca906637a8261153012054611b8b90e85589030fa6bc8c81a368517628cbb6ba66431d)
(br 138
(k 7 11 0x68abc57c2c8ca63031562be1611e50c6443cc6061f433521a6a84439625359ad1aaa0c90a2250851a07215c91b40e624f49082ecf6834d26f1168c74418af558a322eaf26a87a58a33343c99a4512636a1e3622e5ba2c8fa8caf91c04918872c4cd419434593f136c12628c9414467a8b8191d02cc05568351b5c45946222635351741881a2c858b1336a681a0d6ebb)
(br 142
(k 7 11 0x484439622ec9366a8440a422ed733d16250c6446ca1abd9a5364e81b448da062067d98832c0e3249cbb40c12733a3cd7b291b98a8d722a4af46c57c9c4796e43c0da3110738da4e5d8bb11657c8e4246c8da472743848d16651238d976856688113f858a92ee366f0a99fa3647e4eab23693c8d4701)
(k 7 13 0x143191168195e95b44448a6a0da33d12711e6b90f1b9ec0450a56285761192e47da3a16a30af9e849cac54a330b5199c4c5128ca0c8d946d71313e88328daebb88851d2c97c9c20ca36baec147230452a6376342c50a6a36a1cba52cbb123459772f28c8f8818d873938da8742d334117615f4b2ecf249c50c8357d2d0e49cd7204a91530b51c46032d))))
(br 85
(br 81
(br 132
(k 6 8 0x4044053ac53f4628c78f88725ac785ab425ac78087723e875c890cb5416294321c4398f0b12250d0f1f5690b40e331d)
(k 7 11 0x42c8ed5c81d1c5c9ea8095a52d8a871158092a5690b24c9562b1c4ea7a969ae4b6023143b98f018a83aa027735dea09693b35629dc9fa36d707562901203410e72d44b1e3a99098a031b485ea203238a94b7e90115a9092b96bd435e464f68656c546ba46a1bf68223c871ae5f46943143a0c6e3b17))
(br 99
(k 7 10 0xfd4551b1ea7e9218e92d484e7630872562a7ec8c8e95a2868f0325a4b602246224a149c863a2b50115b212562a9915a2b6424048f887a1ab67a476324ec90cac474e763202569019ed0e5b091224f6022869521d5a485157a92746d0316339c851910e4049390c8e3ad1)
(k 7 12 0x56c24d145c8ba1c23a89284c52b6122830b1ad32485a2b70c5b18809ae864247aa3ad143c9c6888ec247aa3ad14385698b093456e3d45bcac8fab43b96e43c749f0308ad2e8e849154750b6889090b8a817507218eb46c615529a4ca2f012aa80b462a45deb4b06b244849a283a0cf6861ea8ac041ed0b7a9218ea6490880d353d8a88d9ad218eb4646af)))
(br 80
(br 126
(k 7 11 0x4dd2326e17658a0c58a4d038c84fa3a56a1c3363a56b1e468b29640cc711b66aecde454418c64dd271950c19c878cc0c24d8e43c8d17410b73992345923578536329bd4d7717049c65622bcbb2822ee9b196688315a732ee9709)
(br 138
(br 145
(k 6 8 0x2c4cd0d15b8ad1f45bb44cf030b12b4b943a2c19d3649830ab51d2825cc0516c715a31d168b866a42ad4c86b22c7b20da2af)
(k 7 11 0x11e439cc5d98e9307324e366f0bb2bd9a8318e585072b55e5d8af2ed0658cb0aaa80d34809128395a8739d2c33612688a9d34a0a1c37c2ce62ec569a23354d2b4df1b4988b127a6c24a6b443361268c2d07190995d835d268b1125688319a7368abe8737043a2c439be6a19ad19492118e5bd2e9a0c24cd0456a13292825561268d366f03))
(k 7 9 0x4ccb493854e96af12739b1c90894c1d2a97aee5b0923291a2e216a695e1bd5b2da08af2ec419272715a6395e5dc64638730d685a0d5e1cc4ad8e9320d772d84b349191b48e4250c8318f230df4145d9a1cc6395f2726e58894cde42bb176978bb2be6e15e6390f0b8cb3466c0e131d)))
(br 140
(br 65
(k 7 12 0x3f4cd40c3395aa323658a4266aec2dd1b141a599a6319b3bb183f67a9099a1ae7eb7918772c6b5a4266b5ca59fa909622b4fd66ade068b1277a893ac45dd2dfb1727a7e89ea251681845c059a1ad1f42d5e5351d3f480b35764848fa455a3f4ad58c2493a064f451d0b57d348dab62a035a171b40d6f551628f14da38d685abd9ad1)
(k 7 12 0x8198e2b4c75193731cd75dd3481ca446d0333a1c7ecec48a0258976cd04ab1c63ced1b49837b1cd70de43c6d461dc8719ab71ea8ecc45b8fd4750f1f0b92b67a14487a599ad78191523b3123a809015b9ac8ac7e468b1764994691c5c8199ad1))
(k 7 12 0x29b212ab2917248453eab2956a2c6288b56a5218a5ca7c5798a5cc74d70de2dcc245ab69b411af1709335e2e474b110ab7688d1818ad454852a44396f3f29b034592935c8711b6bc5d4652d274551757bd4589177a917b0a5650c5792a4d49556cf44594657bd68252d032071d98bf49099a2dc54a3a21e2a66c6d1615a8715a60c5d4628c56a1ccd242668c12974d8ac5d5f01))))))
(br 93
(br 126
(br 120
(br 137
(k 6 11 0x4cc49cb5726292b1726497a825c98a5052aab12d88897c663a2b44990645cde4bd2b55b168363172a488ba767d35e32156a4d058a4523a2249525a7d31682f5)
(k 7 11 0x1630fa2bd6341ac46286758d4d8cb3463a5e839533dd2c3ea2e2234115a6b98a1fc9fa8c5e5a25c41841b14df6333a8ca4a6a256a4b16822b4a0b1453c643159a18b1751d248a1195098acd0fa5c98aa3a68b11355262e4a531a7a8deb1b18a06728deb2b14d97cc63a28eb14ed378c931145458f5a8ca5358f86f282b719a464ded71495359aa78dc0c8ba2a5265e3d5623159b33))
(br 140
(br 137
(k 6 8 0x53c98d0435cde51d2d505ea750f5a0cec6b94e35d31a0aac5051d1ae3d5435116e558c13dd2e564765b17)
(br 129
(k 6 8 0xd70b266a843d8973392a54441c6cc15189d8679bd3d627d12a2dca7a5d62112d726ea166a2c4a833a859aa7)
(k 7 11 0x14255d8c54cf658c9397a543e92e0da67508569436553d3141ac44a8954b9065043d92733d3542cd09719cc13e82569b1f156d78b87d47d3184a8c499466b92d504a0ceec67a963334a32828898229e5695a694114129d2a669cc31d9a58a4d4241c3eadcd707d93a0e5b8cd6bd04a0a9b0919aa74189528d571b)))
(br 85
(k 7 13 0x18b412dd0911a18a53a08f6951272f25a3151da081fec7512de2e2542de82c584a8c4aa2e146c50b1b1547494c4107636b86b98e5396f6362cf6831b06b22a4aa8683032925265e446965251d18b118b846d2d5440ce96b1a2e7ad70831ac7b6ba62952b4a10a9256965e45de5a8dcf48a5dc5bcf43f88137cbc14e73638de45cff2bb1b148ea5652d5796bd68313)
(k 7 9 0x45ea6952128b8a7b148a45deaa309523e62a8e2e8eccc45c996294f4743e8309b4a79658b417ac4c29b33a483dcac4c69b0722e545298dbd52a17741e3b4909383d043d86d8e86d25533a0bd6262a266a97172528ec2441d9a23aa0c5c49ca5633305ba5f418ac0e6ea1))))
(br 136
(br 98
(br 125
(k 6 8 0x4f44a849904eb2d09544e5ac104bcb626ad26a1128da689f22a9f8c784a367a1134d0aba788344cb420e5a3ecf4be0d29793e31c9785cb4eaa3)
(br 120
(k 5 7 0x4dc8bcd44ad474d2b429f219583acac1d6574f257175196d29c226db1714629cf65bd3e272d)
(k 7 11 0x1ed2a908590fab7061908b27551cac4ec752668213bbc91449d8e2e13210317266f2451021ed3b309320b27b60c869f132168ea2e236122545396e49c84224752de56a30a70c6408dab79e91d4f6576313d4764313a091b4ac6b063c2d3295018f21a09d444ade562de16a315a18e8905492a6963d3d328b8591b49553c4e5aab)))
(br 142
(k 7 11 0x9b16e4b5034b94e2d60216e6ba8d0b0eb130976b94f038c9f40faa344e322d6621572f4844c5571353889c0c51a261bc8198e7ab53c485a364c53d89aadae8906344d6a5349720689bc4f615d3ea5c989ae1ae633ead54635c6b29c29e267b12e6ba8d56b90d78986bc4d038c8266ab2f0ea4cc4c9b84b98440d13459e499aac85e22271f14689b5d56ad)
(k 7 11 0x1214f4c6a36ba2420cf226e26519f47d8896b86bd7d073eae44a92d4f51247cd7568b91723e8a36bcf56a7885192f25e950fb2156d5426cfa2ad2b31859314de0622501126b91360834dd55329514e4d8fa19c83448a0aa6954ccf44a893909622365888d2c67a26e8b8ce8390d8d16ad09735cfa4c53d44863c2d011412f93f3d4a84d1127d5c82cd842c92b5556a8df715)))
(br 131
(br 120
(k 7 11 0x484569175098b290c75685569ab0ccc63ab40f631986aa9950825d4b999335b88d25d474d0c663ab58b2d14625452e2ea30ba4cc4e5a1321743eab4998989999d0642267210a14695ab125a20d5a46c4c95a668da8e52f52524a4ba46c62cce9a252a6879319f55a44d4d226a6ab57225aa5ac67d133130b13389996ccc27c9945d31a5c6d4715)
(br 90
(k 6 8 0x8acc489c644cc04589460b34189bd49d906455013d66689a9c4982fa7d46b919a243153d4cda689344e3aa1)
(br 140
(k 5 9 0x4a428d02808814050650d342869acd23a2e4a10ad3051a25c83519f62b0b075a08a7c2e5313)
(br 80
(k 7 10 0x9393390bd466a9a5c84a99b295351a23617151269386324e1285c74908a0bd43363b0995a162361330995c85265049508d8da1721212cd41846c548acbc80a12cd12f30612505eb219983ad0485ca49913b12b4f948952dcad30499a0bd6272d)
(k 6 9 0x9099b0912113ea3a0bd4425471d0ad20d630a6a3a09330b0c762850642c58484a85d2cc5ca5d3490ca5ea45c75264aa98a60ca4234a380d362b3318a1827d266164ed4f47453cfa0b34f62d05eb13)))))
(br 141
(br 122
(k 7 12 0xa594f0e74b4ca5460c843054e4ca3a53e53130a22e9513491aa6a3a5354b4f48d4762e22690ab49953490c769eab0850c72de26ad948a3a693548494c4c9553c645b8998e898a8e9ab5098a549493ec58b8ab6b88d5844596a5d16b4d5b9351474d22651c75321219fc754d15553e4244cda4a88d1ae6128cb1a4ca55af1)
(br 138
(br 133
(k 5 6 0x51aacf108326d6e6bcc4569464258e252835b842a0daf19)
(br 166
(k 7 11 0x2249b12766ab4808b92029525e892b449a0254cf682ab055b5e8228d7250ad42b67a2548513e4a972a340857214ad5086ba8c4b6aa956089914f4aab433a8d330de3c91b3d80bec2de5e45cb7292d751bc446a7a508fa404a11e50a20250b34955692f0fa53a558219c40a02c70fab71f65ab5d4719)
(k 7 11 0xa49e31d044942fba49497885ab5e33351322264acb6c24b69e0b7559331344850a659a8c829df6999ed0453e8229f2db092d1e31daa8608609331350cb4cda4854d2a99474cd80855cd5294b4cd8c87dc5c6b817682895b8b92828942aac254c55586394f417da667a45)))
(br 142
(k 6 9 0x5199b0104c95b21629421aea380aac51a9a5693229f2118ea355cb41af2b26d32264a314628d33219888926ca32425192128d3699808d75c853643010da90d555af1)
(k 7 11 0x14220ca36ba645692158e7a2b490cf5f60b739a64234c12646394eab2992156d36021474d121a09491b69aad22e535ae2256f3578b1415a50cd45692a50d36320a14c86724d5b3512a509412855b4d7d844942851421cc9320df6ad0a72846b95353a0e322842250639a9ca304498d4ead7dd36020954855b4114228d8a22c831bd5b4d12b62942525128ccd5e2cd))))
(br 151
(br 138
(k 7 11 0x15a6f15a4cc0418c9980860933014f48a971726b8a15b932b509698d5a2b532534a6ab44ba6602f10c551829936a3988b724c14c5ba6cfaa38cc2c5b9324f4ad5581dab45b9325cad44c95aa19bc0c639193c55a15af14c89914f949330b4b8569831913256bc446a5a2dc9916f639e90b56d055713)
(br 142
(k 6 9 0x42453418d2ead2660289cb44295a55a271905aa674d4d9332ad4d5c8634a499d34ab5b84d98489a07310a69be67014c93f4848cc4d034cd5af1)
(k 7 12 0x9799ae46bc04b7036a6e029921699890d34992b5f6264ad14d264ad998ad7dc7e5a2dcc10fb80ab4265f73d07d9cd4f2253260894a8c51a6629df72156cb61229b2d13390889a9e5ab713318ea385a26ad78b1414eb76288f961526272d568952dcad8c8484b17dab47db144ae9212631cb55aa18493b12a5b91f3c4998bea114efb56d3602cd)))
(br 96
(br 122
(k 6 8 0x242ada0aac20735227415684bd04fb19027d2f219989723f0b1562ac61116b94bc4e832d03d96e559cc3d85c9ed2f33a588bccc8fc2c8b8fb1922e4caad474d)
(k 7 11 0x99851a671fa6cb509046c8666818a1314ad55889a2c45ab440d13a0913949f63225c14d1a7913e22a8c28e928cc2c8582e616972ae83139688b94f26d19232633e8a12e4c52549b96889946594849556d05f64dc9085792e7d4ac64629193ea8c26cad518ad48543330519f633030c52e4ad298116ad29880a6cad31cce421014665b530ce25ca7334a8ad2049535c558c69712a9f51bee9b15))
(k 7 10 0x1619998a3c55a8cc544566681cf42ad8a235064b6562d44b542568612358af1998f181c84426327887d3d56a4acab08ea2666f12327aad5ae404f522eab22ef162a8c5388fc64f11e2d744901202971aef15688bbc58acd)))))))
(br 99
(br 85
(br 142
(br 137
(k 6 10 0xa3078975a2b7042a2c8ca9d126294168c44284c5a094efd0f16b94929f5535d4250488cb58a27f1148c3bbc5a2992428c92911668d153f50de22173f3f51b2aeb1a3743a08a72235d23e8ad065aad)
(k 7 14 0x44450e8250c95a87414255aa329e18a6895a55c42d8c8744d0c6295aa3a0c6c4f5122dd422dda249d1b4aca147c4567b4356a32284ad345e303029a9e020d79ec840ee5d688629e41dda25398a50976032f4c84854262a64978284bb4d90b456e40453ca7346032f20297a3721568ad7e829f014cb141651f45ab54723))
(br 126
(k 6 10 0x4c6831314d3d52a2132f5088d86f14e274162caca19114c9133c414e271153a1240d13226c524629e2743a0ab4a08315e229e33110891526f2ae8ba38d622d262148b53d0626d7)
(br 122
(k 6 9 0x3148b11544d0368adc538a0cb5151e225a8ad0e831345ab496829e066d4b489ab682c115a4284b626ad539a31b)
(br 138
(k 7 12 0x25460a84d1096b054228d2a910c551845a649eadc14e68cbe9ac1918a0cf42554691d36370121614e44942858d9133ed46d723ea188728e36045a56832f1ae8091f518d14052b4d1f622e822032f68a1c97c864647d2f46d438192f2874148626554aac0c426aa7da8c97c4c899093ed0e52535519112ab413c52a116950ee8768d0e16ad)
(k 7 10 0x2dc50626ad25a3a8a1d041cca385cb55b091f62de5a0a37d92144c85a8e572d3a8a346cf113212efb51cb5ae146a1a274127f3d0fb43844c2d46112fb264a789cb55b110a37d89d2b646222a30ad848a1a8df615a734cc2c5190ba1a5f231234ca4e54c6e5b01)))))
(br 125
(br 81
(k 7 11 0x95182b92444b62225e9b010c13190e3052e2548946b5c0b231a346fa688d2c4589650e08da6ccd1f909614644aa435585ab4849e2809154063625c9392f09282a691b156087b23e4b61687085cb4ea9724242e5a959bc0ed5a8d88b14629154251b5355acd)
(k 7 13 0x990d75c9a3110d7284d12e90b1a343203234a96251c174c6d789b04318f65351b4a90e58885a529508d285019aa528710b43962d1a189550d1b91846a372950521129a1c2e26ad101424a0c54406ca5885398d23a0c6d5acd222484d76091b09185739a369a950a18da1d5a9b))
(br 81
(br 120
(k 6 9 0x4c5fb231bc7a83dab49b8e8997e9e49186f358994d8631bc8e91f56c8d17131118ea02444aaca4994a8a0cb51d5c86f2c21d501a6ccd8a314575499192e7d05fa58aed0e468b079629bd5b0b)
(k 7 11 0x10b1ae35cad45d2c569bc26e3a292909f48b568609f5ae254ad7ec8c60a1226d198982b5fb2b2669b9183ec75010f53aa0295091d05098eae448602474a6c044463a80d04406c295c249996b144843ec065a18a6f0ea7da0850cc64399a304eb2d84ab61697))
(br 77
(k 7 11 0x6bd2c30489ab44b58256bd489bf696a1039a063f450cb626ada5bc447478ab666202b7202c112aad398fd4743d4fd60b5c3e98284ab6060eafd0755bc741cca11f5e24447d07539c7c45a865aad89a5c1332f7891b0fa184d12654280adc235aec103a9af2f4b8950fb214691b0fa458a098da24ccbd42ad8a88d27a7944c07d43c66271d0fa465821f5e250ab5fb23)
(k 6 10 0x22229ca1256d77e862c4419e566bbf5e246c46e622e4951f4c528656fd918789d48c9e3110f15ca1478a661693)))))
(br 107
(br 81
(br 125
(k 7 12 0x1111013c69a2aab69f62216288cd4954855b152220fa4855a6908a48e9a29697909ec4a831ccd5a9f8ab04536360795269a9ac6de20ad9aa52404f1a6c6c12f293da824693ec18a84fe7b211e254c6c9f89ecd637151560b24aa249f8a94d157577885f0593d93e754b8930892f90e3baad532d88b14316422b632314ad8aa02cd)
(k 7 12 0x4cb14958f691845c54a5bf63223a52dfab9296c57896a27f1d16b1509e8bbf47e8a5bf532c555c4c3d5820fa7a87d25dfac18c89591626ea5a2dfab9222c57888c936535eac14456b0325241862917358c1202cd99a36462c4ad1fa47646b91414a441a974d3e829a46d84d72320e2ec5789013d4f108780a0c9891d809ea23ab93fc8d6a3c4fd474b512d505233594b2a51f4cb15571b))
(br 129
(k 7 12 0x12e62c445cbf43c55a25e22464f17e818d2e4fc658234466a7c534fd66a0c4194b7e9ea4851d29b1923ad166bc56e264c10a68774f6831568866d36327aadc8e842ade7b115aa2c23e22246f522cb55b8a11215a942247298c9f45892a8d2428ca362d5150f319a6bd48cbf5829b)
(k 7 13 0x3056a08eab42a4f12163b110f1aebf572ab898b9334085d34ab98e433344e2ac17da2c19a4dab5110a4a63153d666c18588aab44a41373390d362ac110e8a98b117d81e268d0e2a08b8ec4e227eae488a46446264b48aab4fda5b155697066a9d8a3044fad4cd4583d4255f71591b053650c8ec4c1dc8f2ead48aa3a7e8fd3c92a4b48ed067a3f41fa8ea148ea789ae5571b)))
(br 85
(br 104
(k 7 10 0x2b4834752323b1306b8aa4289a5c8a921a691544e7a24323163a09e288c4e3aaf1357aa9a20c911eb019e88b568af15f234bc78857917012a6472115278c4e3b1b0912dea1ab62a256c123420d168dcf54d7a822e436f23ea911f8992f78d0e3b03)
(k 7 10 0x15e8da0622d46f510350a440a3a6c564622b2d8dc04164832b54e424a7818592071d4048493242c8594cf2ad4b87e9e365227414051d2964ad3da1c255e256919ad1f2064b44ae5a5985c248ea024740f65b0b41a6546c5))
(br 81
(k 6 9 0x465fa7acad1d4049692b7eae4359213062a80841c8c6b088cb4d72b059203334249996c2d2e2372d237353f485a3680d3420d018dc5de2c5)
(k 7 10 0x1e2b92b40f141d342cbf632484b12328ebc55acd0ad7895515a972d62a534a6a3421d4da0906b53c5ea4644ba3ef11322d65e47c59a6c8e3ad11063988ebc48da2a11b4d8e90160c8d1623b334b8d11e2671064756a475e28b1337e878a231d68a5e2619c58bd49f0972464ba855a1632b7a8536468d222a6ad421e9a978eb46069b))))))))
(br 88
(br 122
(br 101
(br 145
(br 129
(k 6 10 0xea558ab6081e4ff5d28295bf4a3371a29495627c46ca27f4cc9c27ca26089d22c9fa363453a459463a870432ba51459a2244834c96ab70fa4c96ad7)
(br 141
(k 7 12 0x15516e4193d78dc478883aa8a2aaa5956ca49495598a642caad909559889f0b733ab6527d27e2890e5589faa5331d1464cb5c9089e887519fdae1333f8ead4838995b8672ad3e2663ad108d28c67569af17)
(k 7 11 0x24c265267715a8ea1c23a4cc551a475e25aadc41cd73f85a9dc5a9828716ad79fa8c909418a883123153c6961447b0ea28932b70518ea1e7eaf083d051d4c91d5a88b932910d12653a3e8ea66a7d1d5792945c8e8f14fa648ead54727)))
(br 96
(k 5 7 0x28c4cc0c10e8b26421c8b56d0606bf20610e4c51f0328daeb5)
(k 7 11 0x40c8b10b41a861f44588b4cc751981bc449d7e24ebfa19198191b1565aa8d432fcc4988832bcaba8e6e28e5e12668d54b5129a7bc5198d8993443458e5789345afc2aca322cafa0ad4559322644189556a2e52f1a19411299b8559e48ba0afc9b91da0ad435c255fb31a0866cfc8b94c66071522a90a4e13b558d89dc6d262565dcc48ad049b927a0c756a46c266572105d9f52651ca5e307)))
(br 93
(br 131
(k 7 11 0x23a9995ca32428591712b2999a4c8d91b4992989898ced172435924227c56a4c7b8bd04469fa56a6e8683a8d1a2a343dc3445ab6ab2999afc98917909378e9174542e9332114268c7682b503ec5e660ad266828bc4c3362e50533339094f2648ba4c8da8c4a8a14c88b46d5b1319a285fa22c3e9649556cce52f1)
(k 7 12 0x2be9da2ead116ab07d8a87d4d61a2330d0ae459f60689afc8b9034cc81a2769339134cd5e119a5c4c2b71f789418cc0c94a82475e3334582fe671d26f0d12a81c66620aba0a533744c948af12e8b19c948d1256827b5f833a2e4ba2de3338a8952ac8981167da0c551799afd82fd0d77888e85d23a9f428c77eafcb5988aaca4475a28bcc4146899f653191269e89545cd799bc48c91d98ad62a2fd831b))
(br 85
(k 6 10 0x7b93c8d5e22afd097a868b8aab60650d0311a8e897a2d5b151174595f238dafc2148ec563612b4129ca0b45fa1e34304765f13252a0d0d171556b1c2069d5f881a2c9aa428c903a0b1d5ac1)
(br 81
(k 5 8 0x9724620e3695a9cc104c94e99c8e36236b560b5ca091b42d0e2171510b94c1de2c7)
(br 129
(k 7 11 0x11515a234b58aa2c789ec22e465a88d3f52e2d63ad116ac10931ed6e262a0ad582d704ad3b419ec977e9e2c7056a3a994585b8ce8b7e89b0ad5396e8b8d87946c5b91d7ea6c1d56e2832956846a643eadc8ebf49492f50e82ad28a2e2a42d1d24c47516b708723a94d0d16ad021e9ea1c7516fd4b89d13a9f2929aa82ad26d82bf)
(k 7 10 0x994a62ab71e29998f2f0868ad94ccd7e252f163c1c475a22dd075f98f1b2364cd1b6b84a50d83ccc2dc94c1eaa41c998ec6d7e182af1a29720e6088ec1cc13f52e1ec67264c13f55e2d51d8dafe269b))))))
(br 126
(br 105
(br 74
(br 154
(k 7 11 0x44c55cc460915a38869d52e2368aae50d43ccc4ce1a1d4ab0f631cce8789931234a13c62a8b09f26ebb98a6413e5dcc6370913189a362b51b919312862ad10912b572282ad6590d4f4509e2b98a98317)
(br 148
(k 6 10 0x50d1f43432e2e9892e2674f52e2a60a7c8ba1a4cd23838b911b0d8ace43062e142b911b318a881a2d178cd1c4dcc1454ce26e3d9568b4252e21b338393346e2ebb)
(k 7 11 0x139237314540db314c9a37d23e91a727521a454999a32322a4bc7c2e64623f61434b98ac5e720928726443a0c4c956bb98a3491a3e2e62e10f3d8abc441eaa1766210e4f977318d9450c789a0f55919238b883aecc108343b1c49a2eab8c8469451a47d3ad5446967ac8fb3d46427d0e55cc62b41)))
(br 66
(br 104
(k 6 10 0x56cec752641327d41afc4ed0656a4c22ead5ca5c1f5314983ea64fe22eb94baec465113890624717444fa9f097358fa204c7508aaa84ea22c7b32d3e87)
(k 7 11 0x8722e84c3421e627d1264f8da1b436cc4466cb0d3eafc9d9562135522e45d868645e3e50507232a09b4fa4243ba44b29f61aad05fd566a27c4fa2e1a5942eea30d3ea84639095952e12f090e25093350e3a47d0d56886a5d768b948998f61052e8b102368499426745c7435a1a84a450e0a6971dc52c56d0d2f0955856a73230f66591628577070912b6473512e22d5a25ca15dc562eb9))
(br 86
(br 138
(k 6 8 0x3f926bb1173baac4687545cfa8b11994a2e474da5649cca61a4bd39465a27107d4f92625c935d9292653621b292be8b9f48b88d94ae51614c990da8b0ee4bb455737)
(k 7 10 0x1f55522e591234d90745b442e51a1172c9bc28317919dd221327f20cd243420d54b9368559dcc72aac118e4e62f232acd45553241868a6b1f4344c91f849a3554b92341c4261a2530d83a5d3650483a461a3079cc64918bb6892386d149185ddc60e60d54fa75))
(k 7 10 0x1398b8911f57e4d515213554dc3441c752831521335aa8849d61aa124665a9e21e668489cc8e2e1173345c3e8abaac74436525590d4f62ebb8aae4339764c48ec8cbb176979a84b9345d9f48e91f4ba0e91d54ead114227da222eb92849c92ed19a832e2f191970d2aa9aa22515558c91920f559cb44ea9d))))
(br 101
(br 145
(br 104
(k 6 10 0x1367545c4d84d9d56e1e49d43c0c4f885454a21dc2de06bf16e2ba34ea11f56a3b0343a2c27475418511d516498832346d274930bea143b1c10e955f89510ecd50abc49c955784310f1f24d8eab)
(k 7 12 0x2628763a544399aa111b948c723b1b40e622848acf431d2b31a09f42151a4fd034e450a7c256369fa8240d3faeab6522068d334ad4545694227cfa852883499aa92628c8d6bf232f10c73ea321f55a15e1a8d3a86b24c35c0c428fa2452a1f51f56bc42b6c2a123a1fd1f568b92b5228d43a2c15a9ca1e3e2be4e07d9eab63717))
(br 120
(k 5 8 0x12b256b9116ad2ab1b1425cc7449c6507094a2e8715)
(br 95
(k 6 10 0x8da864c55510a689314ac6e0e12aaf2a6948989f6828b9a31b8aa0c21d1d8a8b1c1c45d4183c6d7623a8387d8ac6c36a0f2b63a4c439560fb413446895694cde2a115465299ba2c568874ad058303)
(k 7 11 0x459635797622a4aaed2651c1c9da2e2ed26819b4579828b841a2aaf22b036886391557a5450a86ad23a8da06988af1433fab62ad1a0aac9888b12b311165d943079d88d20e439bcab8d8ab30507455462df551a28514136a544e90a0f7534acc4579764292a4c5298dc1c2b495a09a315418952840a143d0441ca62a608a13da2c3681b52a872ae6221cab8ab460719))))
(br 93
(br 120
(k 5 6 0x99a2e9515a464ea45d294652b070672c68b979414d44ccf6362e42528b9bab66715)
(br 140
(k 7 12 0xa356c752543450a4acc4c111a379075f9562ad46254752cb07129a7c55071b0973a95617e754ec609f69e20e8520e7515a1d4fb1505f99d0725cea55a568228497a770712b310972ae5e98c55a21d49541cc18bc4c4a867095a769bae50a4aa2d2e2558206723cab9bd040fb419bca62b03)
(br 95
(k 7 10 0x98c6c8388b92986a628d29ccc9c90d9a845a648392e7b2ae6313050a4e0e23b3121ac110d94c548b917ac88d24e530799860c443465e1d4994a4cf1581cdc83a2a569422149987d89c1d156887d26646e0689a56634111d839074193118e83a4e3610a46c54989824360e2362a9923686927107531ee2a22b714360e75999414c43d8831ecfa379311ed16752ac8694228307273314aa662755)
(k 6 8 0x23a5189549c1c4a51d989171754aca60e475315044aca62b33129869410ada0ca62b03060ab40aa8f8ab4606117154c4a111e50ab48ab4682ab))))
(br 95
(br 129
(k 7 11 0x282952828ecd48d8344ea674d8b710e3a99d162631b558c723685068a74ce9b2ac4385693d6e59cce8b28c8c42843a5419cb7689d53612a6909594ae45690d2b450a1a85256722b4858ea1d16970c78d9361429923650686a7345564649f26649a4655ce51d2821f4e2434b91f66e1b4672869743ab5171512a55895135505223eab516c1)
(k 6 9 0x19c4aa5c5792a99099c1d164cd2e28e57579d42848b9a3438a943988a722aaf0952f8af8a8ad60b1e260e2508994e9a24aabc4a9421d51d68850d04a756b1e46ab))
(k 7 11 0xaf07568a5c14f193e8975c942a302b683158c8ad789821d48510e3a91d0fb6591a34a110a23291a6cea9768c0c1ec834a92e8a9e2142254fb2b9188ac0c56c6c8aa06f109350850a654e47ca756c8d460da8a93a429093aa84919151332341a542550640d1323f233ab4491a12688d150909868a1d045553208743539a32334ab556c7)))))
(br 134
(br 90
(br 136
(k 6 9 0x28e970b12e60bec2fd2e60c4c388752ee0e60b4c2628324cda83982156439071f526cb26da7271366b9a621c8eaac4c90e55cc59635d2e262233393eb5d8303)
(br 142
(k 5 8 0x2ec266d39884db4e46a3206265175dadc69a621332791b2c48d962ec9b32da707)
(br 154
(k 7 10 0x45afc44e62bb09b272d76989b5da8c818d721252e629b5dadc5864e40cd70bebb988d79194b3ed191f7610994dac2bb2ae34ec2d7117a59f7398ab2c5199626da628c9b2ac26d2ad34f903136a30954db4c6990351b2daec1)
(k 6 13 0x49afc89a06bb0672628acbd7622b39272d769a8c35e062274b5dadc40e7224cd3908d340ca397727988d30b590ce2438d755a2e4c8b5a2e8b2bc2adae8bb4e734b0832ee4efb8a8585a681b5e46cb))))
(br 74
(br 105
(k 7 11 0x15908b3dcfc9988d8bc54949093687522b2999cbc424ab6388b2ad734322e31c8735d317da124fcda0da5568709056d0e52fb296297394693950c5e2acb1165da12554bb99909438aac2422cbfaa89355577339488b32cbb8bc1c988d72ee428c86731cd79a91927cd7266556133543845ccd352ee2e27cbf2668499c5553e87133aaa329101bd365dcccce8bb5e52c1)
(br 101
(k 6 11 0x2871540c83a841770983982216af2ed5552e2a2131510ec181afc84909498c1426071917e468c72bc8b40d328bc8c458bf464bb119419273f36857c9e4660893106c72ec41abc91a2e2afb)
(k 7 11 0xab30491850d5b2355889d6422b094191545d0c41c44c17db1c4544ceaac1898af126c71825560f33859110a1c5516ad116c17d855916ad10e4688b19d36c181afc5089915b153044a6670711541c46b0666306274b033a665e0fa458f71360811b0b94cce0f555f88b04ba2e2225c0fa9b33afd83038c93f45435e7e4bcbc157559fc4444e528bb05f6bb)))
(br 102
(k 7 11 0x41c8a90928e0ecb1466591581c648189705f45a854622a8ba8597231650d7979428ccd52311657c554612ea313f27ea31358aa2e72c712e22e8b8aaed5a1d490d948ccd4639ae264912b64f23292106519272727f23ac83ac64a115a799ac5596fb)
(br 86
(br 138
(br 105
(k 6 10 0x12126cfb2728b28613645c865e1f7394beb2212cb2ec8b4de6a75212ab2b2564f207d9cd2d375dc5c7da1211b394bd096b84dd069f25c3aa6c933489726c9306f1d4b28d272aaa2d7329)
(k 7 11 0x40d56bb20651942cb1ae4fcc11428b286ab63845a651765c8c18e8b8593932e071926a21e520b92bb2981a2e16212c75588b6588bae47d4244ce9640e6e8b5dafc156252b8cce728b5f84ba2e8b5d8a31355c66689a2c4a61245d0d8e48463976519172960893106c7126bb10e2090941a8c24e6e91a2d96fb))
(br 66
(k 7 10 0xbb20e60b2c8585d9973f212c181c646597609399aee0ebf1462fcc7458c75591765c8c22d095d8bb32c888a350e52c79f865c86464cc910c72ee53552436560bec609760d25cca5f64ecbb13915694d752e3ea2e0645c60a0f390fb3495b4bd3941d73299992f30494c1e12d3)
(br 58
(k 7 11 0x2ec0ecd73d89b5db4c28596212cb8c8cb106147273d8694bb1cbb7d86392e8b1363d92efb25f3369cfc2ad8e22d3369a865146998e518ff2765c8c4cd762b68b2ed172862ee8b09129486caa2ccda707)
(br 50
(k 7 10 0x99a5d031f6a3206bf1071f6c151860c2606cb27643a4610f2310efb519093ed961f73f1f6c12432355b1c8c9f6848ab464fb9f9090835fcce0e3ed82bb03ba6cbb107aac241a49160bee52176d748c35d36c131c305f684a5e7650c4a686c1558cb41c558914bb062ed3)
(k 6 9 0x116c70b945a12bb25255b4c146fb639195d8fb2ada6196fb34ca114e84c64db3f19723036afcd3488ab53a2e2fc45b4e661965dafcab34e12c1)))))
(k 7 11 0x51846c0cfb28d82d7051a0ea135e4628460b5df6c710b40cfb4c899c2c45937035b89322c81ade468389b206ab60afc639ae4c6720eab92fe221728ba66758383293ebf1f626cfad760b4c13f3ac660611a49d0332c8c93a06bf4c9238b8a10752ae071928681afe1235c94c25271d427cd7b2a144bd3993cd5f6cb)))))
(br 138
(br 102
(br 101
(k 7 10 0xa086523c849a2871a32941c6422cbb4990751a064d4459a3298c94f2c287265170874588b6395ed191a840e2878c89368ad44591e518a310628dae71126142552bd4739146ad438bb292a32be2e2ec5d98ead1261e48b41b4532fb)
(k 7 12 0x569298c91b2d5a2b700a2ad27cd741c6468ad56f031ae5696a4e555116ad236d7508b927243a52c72262528d2d494a0e36d78ca8c1733951843d0d1b0ea0ab3543a8c50d3250d0e3aa2d5a08710e559c8878da8daefb10397a0e0935b91ed15a93911e5195a7510b56ca63224c8323c6392e25ca647a2c2aa8c264a3639ae8bc6df6bb))
(br 86
(br 105
(br 144
(k 7 14 0x23b494f450c1c11ab9459a24cc4f92e4cd26d11728baa8d15084d8f6d16b899a6f39445f7292aab09364589b50a64286960a6b9458284f74b5d8a30fa8b12723658a0b44a7d853d7dc5c1fe2e11eaa22d41345178f94224daeab08b9fc97b589b3388b136671fc7db1c973d913505173ec60ccd460fb6b28cb6c7c28e6efb8891f08b3ea4699d543ec665e25c44d333ea2c3452e5c8259fcfabb26e0e75)
(br 155
(k 7 12 0x25c3ed2ebb0534ba2c65923338d13ea6c4a499508338fabb25ca3095344ce3ea6cea206670ea50e52b9176bf4592c4588b106458cf171ae20cd32911620e4e50c7d3f89b1f4ce7565a7c09594929adae5161fdf64bd075d8509fc8b45c459a29187f1ddf72965a4c1fd9632d2632e2e6b9550fed135c126d13f8a48da7717c9745ae686ab)
(k 7 12 0x28c24e834f89f518499fd32cb1074ca2e4192e2651749aec3a8bb8b95f45d728b12f8f87f34686135a19dc975c85f1bdaeab1333a846b5e521f6ca27c83a868b8e8aa9f645ca4ab11da4c5c23a8da4a3222c97aa9d4b20d794d94286921aeabaac74da4f494d55194a845d0d19292a1aaa8cce49ca7b110b9a19f613e4d92e75aa8930ea976bca43c84c9571152425e8729aac75a271)))
(br 101
(br 125
(k 6 8 0x106ab28684a3693048c8d5624506c707f35d26bb04fd0f1b4983b86d43cfc43b1e468b0ee464a210cc122e43a2e4210494bc4b2a3)
(br 145
(k 7 14 0x15618367439af030672ca8c949563050ec71263f8f23a853e3749949f458d032ab1b3f91b63a6451c5c575723e965475715547d2845f91a3cd754143863c7ca15553210e9bd04164958dd3d5d9483cc6e2e8b142458ab22d8ed1)
(k 7 13 0xa14c906bb1e28c8771666ea315550529a49a278a3e465421e27d08b5f957551565d916a1499093c424e128baad471b14646d093440ef4984a8cc7558c75f8a32649ba2de3432520ee43d0d1f284849a3375588590f41177375f8752ac43a8484b5e3303)))
(br 93
(br 125
(k 6 11 0x121117410fe12f6344ca312e939f8752558244d330da31cea5323d173906928ceb1122e1566f1fdae4a46892a6ba2f394d48bcf4e31b)
(br 140
(k 6 11 0x9ba37411bc499355960689a2c9ab445192668850845d948d3ed3e2646e061a245d3e17291ae1426f5f8d749aac3887d28e1622cd11a2459f6260b9458fa68ce60675)
(k 7 10 0x28c5d4ce45a0f3325303216818d7898a30d147c0e6eab1261b436a4c49a2cfa50849c6c18e7da788b284459f683131094984b8a67b20e93458eb33aaafc0fb4f90a5e1f53720f2914189aab2f8587508b28ceb554f41e46d1d5164a4753ec1e664cd3d133a4c2e36f1)))
(br 99
(br 85
(k 6 9 0x42c4898228e7e5553f3465f230914bd1660c4c8f9430328253a16246d73eeb2284fb217555fc6c2aa1234555348fb4248b0fe45b461617c531e2a0a3a592ab090b23693f9abec5085345b450f43)
(k 7 10 0x3ec84874251b07b42e728d83455594c2e8606f9cc2e262e47d27b590af4346e460a73944c9aa5268a7229d0c8dc8d0e8b2324591910ea18d91925c45bc42728745a12a18583a916235832115528a16306426f2869c93f909392ca1df6a3))
(k 7 12 0x2161f6068b08b23e9b81a5c859f624681b05365591b2ac0f23adb4b2fb09f7db0546d707da5d26558a7142871432dd0719e3657ca1ca494a3b5599c2c10e7b50d579991721e36fb26e5c92f19d0e44d2916152616790794a5721650e1e61741a188725ea0c4c52617293e88750c0d16bf)))))
(br 104
(k 7 12 0x176b7156cb07d9a665a1cab8886597717196ab2ecf42ee0e24c0a28b46caf9ca6c498ea8baed6e4c442d04126d38bce596196819a6874f6227d04593645d76b7246cb9c8aab2d0334c81996126cb69a1c65aae231d)
(br 140
(k 5 8 0x272609f43ea0e5b83ec1ca36986d6586b9f582871a660996ab)
(k 7 11 0x16e444ea8baec8388751982d31134d8af49913458c1699075dafc2ed5209bce5370328ee228c938b822cd3499b50ecb2222ecd7658d308f8bb2c88a3683aecfa32cd31172ad9683136bb15634d36d7469031371b3ec5593283b4c8d9564caec21c6995f172ad0645d7617669c5cab6bb2e7a950b728c8bb2e721374da0ecb2fc8b90e1b532d311b5d9a6658cb34d0a1a66d4cd563aa1)))))
(br 102
(k 7 11 0x19646ccb9ac64b28658cb36ab66afb16e24d96b515a2d57613d6bcbdf6970b55d89ba84b565c1c554cb176aac1e5246ccb9a8bb46ccb8e86ba1410a871d6c335045b2d0b1d5c82acf41ae659f685b28cb2ec83a2c5d89322d973fa2c8428c8daec45b2eab1d5688551416b0b9c8b565c749196e8d8b50a328926fb65cd632f1)
(br 90
(k 6 9 0x34c81b2c65889aed2e918cb2ec90b4e0e98a845b8bb34e2283824e7e6d1432341d971920e28624cfacb08f55a073122681a5c44d7669c1e22d1)
(k 7 12 0x659b6122ecc718e51a06cba0aac40d6e6386d5d90b1af0365c6431cb244e4218e1d57646c9350d975536bc41571132cee264d16b921639271dcd731c0cb4d9d4a1aaeaaf136b4c559035b83c626a1aad8e22c45c2d7e12178cbc464d13ac45761d48510a3acbc44d561a2d71af5b3ac44458f1425574369a5c28d9628c9342d768c849aed7e3441ec42a2e870969c1c31ccb2a90a5163323)))))))
(br 91
(br 76
(br 90
(br 93
(br 102
(k 6 8 0x8e88184b5c6591d44c3422682f522a27b4d476423d490c568223f1d78ab423b0da8844a0f1d5364242440c5682c5)
(k 7 12 0x1ea4263b2b1370b08b29a83c24e66b86d4dccc4da13030ad848a114b39ab62a22a73808d723aa122a8eab4424e6c5103a0bd6425d1ea86a3a2b4b098a50c54a0bd4ba11e39aac34a5c569368b27c4c8693e23c52c9ba97314dc34da4b43152689c7499c360e1075088b569cc99a064190342e6e21298cb559a5a6e2a79101434634489f62885c34449ae2fc754222536a3))
(br 101
(k 7 9 0xda44a1c8a9e48a98a7a912cd08941915224c64990191a7e8b052caba1c54c622452c8956c7c33521aac2ce62b5014743c55a86a025391abc48ede8a909434419414248b56c545059b1d8f8869ea35e626d2261703)
(br 129
(k 7 10 0xad2621ae893167b090a38592624e7b11060a369f6288d82e8db4145b355b1523e2fca91b6368a8569ae8b30682f5262608459554d83ccc616bf18291a42d7a686bcc6230d1213c50922d5a4858a2aa315099586d8da4c7aa1a989128b02dc6c8b98a6d7f1d)
(k 7 9 0x5550d0ad45856d5636bf19a3352ec50e646d7e116bf89a6c1dd2123a810e69762aac628c51564da971f22a8689b8ecce2609398afcd7284a699a19a938e9091318ec566ac58d83d66229a9b0ca3bd2e1abf2844188094414e7e893bb1616a3))))
(br 98
(br 85
(br 57
(k 7 10 0x2ec2b63e2b617031fa35cad4065e40d1546d1a3d50d456163f50346e3b2314d449822b489aee5e4690985889aec89a46a1b1c978ecb45686bd2d464744065a84c7c8091556c2d8e21260a2b6325a4c5fa8a8fd60c4d762032325a4c66a28c858ea127ea2444e3a809635d95b151fa3f52d5db063741)
(k 6 12 0x4ec0e3a80a8c3a95a9711b51aec2791310620cbe609e58e25a891260f5131d24686c0448caea128aa5a86c2cee83518449146091335345766911b4494b46e4611b51a2576d7))
(br 95
(k 6 10 0x4748aa4691279094bc0c22284c0e564bc4d522c108d18315334d69f8d9234548910a274c19aa1219b214d636109b4abb370a24252f5581898cd5114550da5a7e16a3)
(br 145
(k 6 9 0x11540c2448999b53202c785a5c358a118303404fd9586b1ae40cd78ea8636404869038e9dc3592e9f85a8c4198ecb)
(k 7 11 0x12b1359988ea22650e2536392b23a530d641889212489c4a59f4a69f51c2c1ac476427909f95a16a318f133e823a53838a7a1a53979e442cbe41a8d221eb4d21286cbd9abb2065181e52641946d722a8488d29b0d3f51d999cd764549712f39b2c3054b456361de16a308a93352e0f714bcc1398a36baee5aa1))))
(br 122
(br 95
(k 7 11 0x17c40a5cc185a8c116692ad064bd1d4986913e24698d3e164997cc151c6c9092f8e842b44475266d8d84e93c4f95a0a70b36a2c45936679188309b24c8368c6c4d99c3454185a2e2a2168b4b90b26a9127d8303)
(br 120
(k 7 10 0x25caf9ca3b131134d8359cd571b2827ea9a29b3935d1a10b27a6e3b032163586b688419ae6b12f235a31b458871ad5e17443c2e06cb11541e42276a99ad06818a923e94a3ad18994623b1b40c8f89f1356aec1cd036590711fa09039aa257634491b2cb647cd723e236d79a91ba6a2494c1d0612989aed2ecd)
(k 7 10 0x23622c4f81a6ca319a3346b4595ecb0cd11e8fc4d7622da297089abd3625c3f682c18188fd050b51896c1d1b40d1323a4b503a0a8d76a1053a44ad81868c6caf236bb3591b15e47637231825dc0e4222a3f468a5c55e3e2369715a0aecc189946ab)))
(br 138
(br 102
(k 5 7 0x32caa90b5d9a29712e6590d5188b15545ab50d0f26595545b4606bf)
(k 7 11 0x30428d7e7d22417f0344d3617f1d5584cce68d1f42ae36a344d76a1045afe065db4485903458a1043a8646c74d8c723e2ba2c57a8447d160e74b48d5e10f2363bc5964bc3cc2c38c4c4de5e90a26a10a592f2f2e90b1368fcccf220e26f15d881a4c89aec859222ecc7349744b8a5c4d76795589710d8593323a932ab0b2170d48a2d7ead))
(br 154
(k 7 13 0x55b2ca5885a8e6681afc48d3340d7e5d8559e240d7f314351244c2472b46e3aa32ac51a26bb2262fd56518c1227315da354203992f1318e4bc8d5612f135da35a2fd1965d886aec1cd8e4343993d76895597e08b5fc2c85aac8990d2e8f2bb4b84bcbca5a6681c34508ab68bf646ad0fd5f86bc6c8d9762fd971d788bf868bb21abf5681cc8325d7615f2365bc5a2cd)
(k 7 12 0x23b035f94d24281c76470d0f12acbf36a0e22c40d7f0b18eab10390a26bb4b831d0355b2c4b891a1491d2d4632c6099606bf1961b576445214755610390a26bb4b903197219189740d7ead86846d4628c9b81afd0d1465f90d46d094289797f1b11b13a08559765fa163aa12065584bc0d7e5dab412e5fc76465d9234451d21c42afe06d17e88390b4bbc45d97f0d23a1771d7eb459b55))))))
(br 70
(br 85
(br 142
(br 129
(k 6 9 0xad2e42d976a718ab515a8c9155fc2421e3e978bf8d87ea2caba82aac6e6222cbb25cfd0f243ad4c59f8b5236f52de4e5458fbf646d1)
(br 145
(k 6 9 0x10162abd6a458fd12635a5da33f11548897a26fd68b1c0c25dd6fa1d055a53890b156a2fc4f31c6295a24c6b9e8fd5f9cda31b)
(k 7 12 0xc7039c844254262a8d772b28653cad34416b41316232b9097e315470b0d15098a2b4a13162a4f4d11a2bfa1931042b167aa19ac63a1c45afd0618a89454f11e32f0f5368c52d513211a245516bf498bf212a108a3096ac551c6c6395e31478b452e3f4af8a82d5e2a0aec5a9a29718a2ed6b311725696b15ab8c52d45abc45acc45c95a22d4e5ac56362b45da9c1a576b51767ea3225cfd116b578b467f13)))
(br 160
(br 122
(k 5 6 0x12148d15176538bb5acb4485a24547b569035ca2c959965d91632d6aaf)
(k 7 13 0x84863d0d1f4897244dae8b0bb98a1256a021766ba24ad8aad41a4b94c4688bbad9723445d9b6633d8d94b25c1a53189aee5a808b1a26bb1764d52d8db5d01788ad40440946d70d289aee2a1318894396856d0e2b0b2869e9438ac6e12c51121770929d4235d352c68189189d255a0bb31ec72b0c1b1c6c988658ca37032aa788c741c8c9f93f56e8a182bb9ac4da2fd))
(br 136
(k 7 12 0x46c55613031034594f0d17244d032ed4e46c60c4e2e2e4ad848459764bc4c3a9b48368bf42ece22ec5d946d743512569a2b5043a24da3ba8a296439b66252d2d15e8728cd2538af46c4b626bb8b82ab0b4394640d7f3512b9fc861246c39c0da2c5)
(br 148
(k 6 11 0x60ce61a7aafc6bae43d486abb15488f54364278ab44ae963f4f58d977170ad8da0640c52e2b135da9c2e5fa8689721b155695535d2b3058b090738490317e4e4d791c6dead1)
(k 7 10 0xbf2e4404d78a891a2715a7ab48da0644d76a70a5b2d5e5d898976f53f42ed8a2edeaf18dc5c20315568aac6dfa2862ee5f0b22a90c0c306ab1b62c2446de284848c6dea1e31b48d137eb444c5ae17721568d7628692046bcc4c18686b8715dcc4c1236d184844b5c46daec5788224e6bb0af91cfe02b5)))))
(br 93
(br 90
(br 166
(k 7 11 0x3141a496a12739988b81ab44c50d9990981a6c8a8ad15a731f6425d1360fa8f818869a29b27ce62628ca1a68a6d2679044ccd2b339361339b8e646d06896b8731f45962a8c8491d788713c6327a8f162881899c851d46506a725da2cd)
(k 7 10 0x3c486cc456c5425e263c9471122a4566a3c5313463a26a96c4c7928e223352d24289bd43e91256c5480a2b351033c94618a98cb6271128d7c2259a9689fc85ea19a890d266a5e6a09b2b6272d10d36a0e7988cec49899c851302cc6d06a3988568ce3d5071b8a913227111464c48a9f4c5998f589d060e2267d3352f17))
(br 120
(k 7 11 0x8928447626d104b9a32945c689d63a1136ba2e2aad08fc4d5a44d4e28d138b81cc698da072144da2f514ecd11b9a91ba68cd19b07126519071b223138b8948a3a69a491041c6e9acd539212373527e8dca5a2c5)
(br 140
(k 6 10 0x11321a0fb138a9e468942608689cca1306c64ec7545d1122f1d898a726283a2aa11153eb0546fd28245ca922ea18988ba8546f511540c8aa0d4ecd)
(k 7 12 0xd14247aa769990981c84609170fb15304cea310d999ea25721115a0a0290ccc3d68222cea3d62f135691328c530533c883a231789abc84b34127214bd5a4069a60895a8c45cb313889f58a24c35ccca6a0e628a0c1dea60c848b8a2c1cc129b318d93141cc199907534c16294129c95c5deaa30fd252a0bd4fa1fa7acec1b5eb29538f58bc4d432d))))
(br 101
(br 129
(k 7 10 0x33448cbf86a7491891485118aab47e8a931e2a7a8a924610d1f8aab5174121a88886afccd3a89b15a5493a3c9ccb58711647d9195a8ba68ad43ad447d0e21d6a6694d0a15f9d450a3e877e8bf11d5faa5ead1)
(br 99
(k 4 6 0x91d042b5e227421ab4cd91a2c48dfa7a99ad1)
(br 87
(k 5 10 0xa36327e94c8c3c5fa0530ae8b91ab62a629155a9e48588b2d63e87047cfb23a09238b96acd)
(k 7 11 0x1010a2a935c8c90a6e4559a2a4ad0e2358facd91a4c3f4f5335a219aa95a87a99ad119ab54987a90166c5c7e9ea2247d1aca2aa59ad11062fc794d8cd49ad64615b24d7f171129a90236952b51ea5a854bf4f55f8b54659ad139883a74a92b466a0c13556c557e930f1359fa17ef5548f54e9153d47a9a31d23b015a8570ae510ae43568b91f49d106358faa966c8d171b))))
(br 129
(br 69
(br 104
(k 6 8 0x47de29748c4d8874bad484a3acd088cec873293110e5fc450a12e91d155523a21cbf8cd94eafd262908489aea725c91aa6522fc43a5c43c8e3af5)
(k 7 13 0x3f494a83153c4505ea7e832c34f51eab51317eae4da222ad2222e662fd282f51554751185c352e11d38ad48e9224f8eab9091a6741a493390894a45111225cd0488a830ba19093e89186ab62abf11507d94a82fd5354e2d54d07da0c55ae0f12469194a9d417a88ebc44a54e1f53f152c2244f17ec8d72cd0d73e84d9f48a8bf9aae5fa11148a729b2fc5ab5e1ac1))
(br 77
(k 6 9 0x2b4c122a8689197ec17eccc06d33a757ea708ec64bf86c249191f4b8a69e4bf12325e3a877e88d9299cc851d1234767e8713947636bf7ab447a9118690d6082fe9a13c9743c75a2b5)
(k 7 12 0x95ad43d4fd5095ad10629ead1a68c534652898b5425411ead1289746896a14e68c8cf1629e48d8c53f6562b49d2786296385839b1657094bafc1ea78a325b538c55a8a6c66121532929b1d68b341af19669ea2fc7ea84c5998cd085ca57ec584889216bf0c11669ac55a86718a5b059669ed4ea3)))
(br 81
(br 133
(k 6 10 0x304a11019996a8888e87d8ca1ab52aa80b34f5a68cd236f594afc84a225051131d0e0b30122a80a2248cbf909f416ce2418f12cad69a0b2bf1214f9112c9f652c5)
(br 141
(k 7 14 0x1121114a54d47662bf548d72fd8215294a6b2b35d1d1035550bf4252a7203175fbd44748aa3b31465013d57eb5122808518c8f52531929b0154919247012c820e331514f230b5a09e291a25ae5341f68294c6429d5594bd4a6c057ecd2464243e9215ad35170fb294f8bf22507129908cd80c8c9aa22809236bbc4b2c5)
(k 6 11 0x4e4d71ea629af414742221f4a17ecad262d63e4acd74fd4e30422d7efd99d7ca5860bf4f199c5c22d7e668bf29dea1af4b4ad8b29)))
(br 133
(k 7 14 0x48d131824e51d535295fccd0924686a2a10d4b8869e28b34646c743ab4297136397e46da2f50878ca1a48487809a21a2808c14754d86ccc3d5014c51533c6d7eb512d668c77a92d4246697f3946e6a3150d88846dead11a2c71a215eb53458b2112ebf0809e24b9ac711f48cc25721e2b5628289131b2a5a2cda684b95e3158e7d0f52327ab3572568ad15a86ccd7e8b19a2fd5a2fd8b0919a7ab465293)
(k 6 8 0x2730d1a2f52465f9a2fd0ad8a856a1dfa25caf0d64e50ec77ad042747521dfa5ac441f58e86863d04d17aca44cd7e25c91b1d0e346531d)))))))
(br 136
(br 90
(br 52
(br 93
(k 6 9 0x28e62146d79ea24899462a6621372d8c9f41b47d3c81b5363e9e5138eb440fa970fa93278f2ad12622546c5)
(k 7 12 0x4fd4b12e3155eab12e226c522ad157c2c5f8d14d88eb44204569ae6d43b15571b1260e69d22c458c533a4e3610e44a755ecb11b11d5fc2cfa52c20d7f0b868475124ec6c2266a86c2d8aa30d76893d56844cf53117e9fc644585fd3495d7caaa62ab499314fd3622cab4bb463a27442d2e8b32cc1868932164ac9f49a8d8b03))
(br 58
(k 7 11 0x2b4c542c62a1b030835788eb463613657d2d9623ad12b57609b8eb4450e2aad4360679057c7c8da4d96476061cc5792e8312e224d157a36932628c93127f1d68a1b0385a1c18a98aec988bb09e9762c2e5a12e97aec5da970b8689326c4ba62bb1768d8d11170b2ee7e34662ab8ec4c24e362627d31425eaa226320e35598c750d81afc119859f57e1123eaedae40c20f4b5fc2e1a1131d20685c358aa3)
(k 7 10 0x872fd8b4d0a33e87d8186baac6bb2c2a8fabb62cf48ca0232cbb3e8ab15ecb2ed8b2d0bf35e16659135d89f2ec9bb5e070d17e518cb146bb3191b04bb14d1499470b32d0e32c8a8a344b5c5da2a4bb1440d0e89b45571d)))
(br 98
(k 7 13 0x518ad84c2c448a348859204fabb0ad849a211334aec5694b2b53a2ec9728ceb0913a5da9e5a176d126a36a148e9fa10e909470944897568971218e9fa89689d431caf2ec97b1a861ccbb25e2681a0aac1471b40cbb53bc414e68aae3652c84c2c11229d3b3534c6d463044e9830934606bf)
(br 86
(k 7 11 0x44c32a1c5da5c818d1638855d9093452e1a30b46caa94e68c0e2aab0449ce3625e06bf22622a4196155465a17153ca2de21a3131a3031033c8a0a9f5543626bb4b88b25c4863b4d10baa88745844d2f1d68cfc1170b04ba86d1aac0d0e40cf315558455171b12f50456e3a86a5c576ab1545c0d7e75)
(k 6 9 0x344f12ac34636bf20628d17789035f8d7424a755ae4819e2558425352a6631b40d7e40c53aac216a3a59552aaa781afe1a9d))))
(br 142
(br 58
(br 90
(br 81
(k 6 9 0x2244353126286d35124d8971525f50aec2031b49891c345353731999314550703ccce1b4d85afc919094fd1b2370742a9ac5)
(br 93
(k 5 8 0x46d034cc99a072f334a0c4c26c97569844b88325e2627c47a5d9b53)
(k 7 11 0x10746c18acd2fd124bdc424721688d13159a5fd3443a262026895398c6d7e9b1134b92144cc55783ca26d18daac335263355e06d859268715549b345694224da2bf8db2c5045fd55a24c424c9e771963453655984be48426d7ea124278a82ad2821374daa94156b44da126ab0bf4995646ccb17e9ba99cc788bf334ee8b44822e264250ed10d145afd2f03)))
(br 85
(k 6 11 0x177131729097e3d4c551c6c5c93a4b523404a6923a29139fa9e31e86f10bf35d123091b40d734156a2c4e98a11b80cbc85a072156c24505fa176fd50847926bb10344e2a2e6468b20689a5d5ad1)
(br 95
(k 6 9 0x274ad4584ba753627480a1acd315473304ea6cfa26da2282809e2ad126b94585c93a4059a8b1f5471b2824d8b921acd1724ba74a09e2ad458a126da303)
(br 120
(k 7 9 0xcd1134d86d226975dab48d97717172194974e881c6416cf644a46b96689bc548cc8c919e48999a832264cd135da069756a2c32cbb11650c7b4991c46caf4987945c8c4793663a0c22c9b819135da5d5ad1)
(k 7 10 0x28c68b3422c68c0cbb66ab42264259b0b1a30324244da2bb56895a16a329a7e95abb62a5c4b923639090fd91b460608718646c709756b453631d0318e81cbd964dc569ea9bc847e94145dea8cc4d7618431e469d18e216c7a088daee2ef51fa2ee2e84b1546a1)))))
(br 64
(br 90
(k 7 13 0x19a43d348d90e0629a25b9ec6d2ba6844afc4bb451703081cac8bc6d0b5fa8c4992310f0b087334ce938d8a153487818cd57b2c9e94629ca325cc612b51d3446e7b1514689c1c9990789a5e2ebb089579152bd03242976291327a89abc0ba939e89389c6c0be5949c0c9768862a7b1b40c8698a68c4c44d2b44a8d76ab)
(k 7 11 0x14ea111742556b905792e9b09763a8d4211653bc429c8b5f88b55ae453a850af50ab285964cd035f8bf32c5fa2d17236a77aa74859a222cd11a2cb212869a3031725560286a8d7e19701345e2cd17629c5db45421a3035f8972ec4ea2a81976a722a4dd417eb4556c5))
(br 85
(k 7 11 0x8dbd48b236538fd45ae432e2e8490353a744053a4b509504a0b4512c51135d8a1b1c1cd15a0c6cbb2829097f03848470dd0312136aed4e40c45522c7126bb0f29768ab48195e50531628a7224c52b5761127110397a4248c9fc0c499131b9ed344bab5a2b5)
(br 90
(br 139
(k 5 7 0x1071ea98c6ccb1161f52629c9328d0627a89a9ca34491f3452ebb)
(k 7 12 0x2ec998a734499afe06858d113acb91a2c1a323908d1247034cd7e9b098a431b18a5fc2cbb44a8c112cd0adce53695afe061a31519a51a2456a5d76334bf6589cc0cbb1214e926cb2262b59a315471baf8518a72fd161e497a6695afd3703126cb021b44f23159a2427d31546bba698c81a3614d68a4ca38591b40c40e9ad14d90324247de29d24d9687))
(k 7 11 0x3d453952cd0bb1a30366a26ad0f55c890a029b4e8d166891a5a68a6c42d9a8986396aed5a9713345d2f44cf55c88d976a7344236a342ae59a40c25d16cd32d3af104ea6c4c652334ad3169b0b9989d1ea4ea6c2159a215524253a56b2c1f5ea4c4f54e8b94059a62a8e36262b90a722d52f521a44b3425d163e8f5436463c69a0fd536aa8b0f1555164da9e629d21265ab444b1606bf)))))
(br 148
(br 58
(br 102
(k 6 10 0x2b447952d10bb569a29722a8d891a2c4fb459621a8b0a0a2d5a07d5ca2d3f1581822f1b7aa1b2310d99c1c434859f5225cc5546bf045a75ea62840eaa8b19647926615684bab5a2f1)
(br 98
(k 5 6 0x2ec2ed42284ad55c24518a35f9f42074d7a9e2d1)
(br 122
(k 6 11 0x11b48d0b5fa7455ae45f9064ba4235de2ad12e46ca35f8a3226bb509f45c8bf17697096c4d2e559035fa2d5b412262fe362fd9644d771708d8bf81a869ad1)
(k 7 13 0x2ac9ca12a1146083d55170b9988b81afc2ed2e1724bd1330d042e517215589325c106aa50490d55728b1167d5f84cd45aa9136ba2de24cc5d92f42d8e7d4254240c5092e55cbc658a19ed2f818ab15ea185a1c5587d4b90b50c4da22ac971762e50955899a068b5fc846597640e12a186ab417f0d0a35f9f53a1847d508789428708b81afd5afd))))
(k 7 11 0x2842161a9d11628d03538a1688bf1365360651a84fa2fc509395f9f465c5ca74ebd428d724546581f6670b5191581c34274aaa7e3642c3ec6d4681bd57e1ae8b345e2cd22aa0a66789a2346066592b35d561a2a10fd4f54e68bc576c5))
(br 90
(k 6 10 0x31465a029d0ab0d2bb8acf42fccb2ee3242ccb2ee032d1ae17715688bb14d5849f5dc558acd02fd3e6ba2e0640d561035fa4cab28e162bd03658a5c4c297334492f6ba8c44b35770d)
(k 7 11 0x14e68a84c117650556788a717689b4542fd19618284d2c85ccc48d4e27e13035f8a17e865c5c40c60c6d7ea77aa745d8d15097e1770d1af1525b0155848e026baaccb29a9eaede2c50cb2130321a84a744257245dea42e1aa35f88bbd4c5345e2cd)))))))
(br 142
(br 98
(br 145
(k 7 11 0x28268b4c63cb4a09a32710134853c8463c04d15689392ed30aa699213c896c04d2c725a9fb5d332f08569828c93939dcd724e875a8770d328cee202693fc9c40546c706b519a6d74cb2c3b90e6b8c728263afc90ab54e2027729cd706917e02c74c86b87963a65a31b0aeb1ea2544815384b98e8928428d8e31d7e9917ea92068225c8715ebf113a089998b1da2fd)
(br 105
(k 7 12 0x25a939ec849a297092234812f94268c5484a2a24ed1889fa8718e31cd73d92e263155a9158486b90f1510e9768cbc0f2429334115a4cb462b3d0508f6c71a29797c0c2a4d23451a4c5090e62edae99176132d7ad8992367a97b44f626a54d0d4f11a5490250a1c2488d2fcf4a79a32f8ac6c1a2d73d84cb1c2b56a68b5e2a4bc4c9a3110734c90268bf52f13)
(br 141
(k 7 12 0x34468cc48493268c548b853d0cf618ebb11328cc74caa66214256a9c98ad49a98e998acb421e7a2ec6ba2642225155f831eb72110abf0733b90e63cf45f8999ec56c6454a88be1a23c974852662b3d1521cd0abfa184c9ec6bcfc54cc42d5522a4c74c8612654315518d731c18e8995a7efd1326889950c562741)
(k 7 12 0x10e732125aa7aaf282c7109504849332d4493f2bd094b457d062aa30971ee4248431ceb2d425467ea5e15e63c8463941938428ff099fa8d972b1414b58e31c4ca428493750ca0d5e2aa3658c70c795c8434509a1976bf01d58e4bcb53225d6a28695a5e12a388c2c96a5e1764bcfc5d844a658e256a7aec29e894cb1d2f2d8888bcb48aaae152a39fd05fb131434be2b03))))
(br 90
(br 101
(k 7 11 0xbead27e6891c818f569a3c4c636819dc1ea8f69b5c57a461fda649e063d4af09d24c5f3bcc45c9a27aa3c69b5cbb2115a6885c8e28123ed19182749e3fc0c3fb4cbe246af0ad3f9271b0a1b44ea4ec0c34526d33691b11f0344a1c2a63621e0610a498be770a28fa1cd79189916421e86710eab90fe21bd4234b2ad8a8af2a22c91b2068dd5d3f989dc8710ea687146931464ea8f35d12a3)
(br 105
(k 7 11 0x23621e5e898d74ca6c439ae10e6d8886bc5424cea5f51ae40ea5dae4d73462240636176d73442fa34999882368d9eae450e36f513da1897b5e36d18aa3c4794324cee445216b889a3ca08a38088f68d0c9e8d1a1a26d78a9431a242b5e46ad)
(k 7 10 0x4ba2a27288a267e91a8c56a4622a78a9e26518ad68c6c4851e97a16242ad2228f15a53cbe064c48f35e361168f15a5389fbc52d6bcbc2b422d1eb94b8ada63571211c51f3f6bc442051e1e33d11eb92b4d16bc6e260be4f91747ae4205729711e15b114b85f25e261525f8db5d46bb)))
(br 86
(br 95
(k 7 10 0x89a36a123663d0c938a194327958a1b1e16554a12129394142917215e3438da074d14e8189929e4e22c9920222d22a763c8c3888b4893210346d168d1468b90346d16752c90921253c6d03212a30a745d578d84394f4181a2c216aba368b48b1e8628d032831b10344d764d5268b293092654315)
(br 99
(br 145
(k 6 10 0x167284519d4284f1484456868d9fb4146a2c234f2405212ea9ca0a4225f019a8a4a0250975218aa6450cfd9a8871e469a28998a843236a1c2c4053997c7cead1)
(k 7 11 0x50cd31a2a09e31320650496a7ef1a1817e9b43699ec85a362130b46d461eb413c6863c60628a7abc43f5eb4189a24212a3859a68187ed6c86d3c6891fa0d5c78cbc86cfc55dae8fcb6261a35522228e032d087ae94e4c9a2f127a89d0686970d3818f5344504c2489428590b45a8c2851b459a287a1897899a1bc47ea3621e87414b62715))
(br 93
(k 6 9 0x46c35e3613247b5da63c6072f1ae2162235e1629cd78da061af1b69c848b92e4fd1b6ba8c22a9f9b4504ba8b538a093568cfc45a8268c55ae47c7914188b4c5c911505ae8b1396bb452f13)
(k 7 10 0x11510a8a9e275115a09e291a271b08689a5c9fa468da8c1469323c8b87968a5c85348974548ac5cd11210f7133b92e44dae8b4687f23c4248ab451e22daf2f0ee6b91f131ae4288f9dc8f35e2a91a8cead30878d9232369908ab464e5d21268a1cfe484848426867f275a2878187f35c3d8ff2169847c590c2d72862b0903bb4d1b8ac5d46cb))))
(br 78
(k 7 11 0x34c8521248da2fd142a3246538d7449a299146428c7226a31a222e4c9a3437ac6c68885539554cc0e6229ca324e40c51c9dea9914e49c9caa29968bf646bf2868d9a6434819465fa848984893a07231031272791afc9094646d0309393c8d7ef54c8651d49890331e46bf0c71e31b34c2feab039889ca4eaf91bd5a2cb)
(br 122
(k 7 9 0x5da06246fd459151333148e36bf20629e3646d7629d8ea1115117238d91b5d99622da6b91135d8bf8d8af1531b658bf176a11fab94582fe36bb31c5d822e26bb8dae54e13529cd78daec5794681976bf4c85d9352fd331b1766390346d7efd07f2fe366387f31c8769b2da28d)
(k 7 12 0x32e32650a322e53c4d76115a4aab130892bc5497e5642632a3638a94d431d2631d768b29d095fa8434e5e8997e262bf176a745d09328bf17ea745e2ab91a6639760cad3132c72ee5e14e4baecc7898bb2ab1b40d4d4c4458a163c8d7ed105fa2e321aea344c555322c643c4e82c714e4ca12bf5088d9a7174245d94e34e132f11622d7669c4c458a1555315dafd7285))))))
(br 136
(br 98
(br 70
(br 132
(k 7 12 0x9ba87690d72ec3465e9bb4eb64ad432fd836d2425fd5497a9669885a8cbb40d7f3104bd8d7621c49c85a613e5d9af1b297031766bb4e6217257aec7db5c5f9fcf49f8c715a6ba5e16254a30a39fbec95a6228e6f0b12b3b5d8c14c5a72d13e6b846cd36b9371a75b2074f5dcbc56a9ea3176bf15a4f91b2b6d36b91b52c49d8d773d9a8c72ecd718e6b97d2b15)
(br 92
(k 5 8 0x12f2d89aeca3976d3176fb176a715e819ae2268f5d88f35c871dda6b5)
(br 52
(br 138
(k 6 10 0x24e8b98e53aec7d94f011a6d70ee518c710d2a4915e638a32bcd34f935568d38091b16ad36bd9c21cfe5198e28d4b2d5a65f)
(k 7 13 0xcb0a59dca5cf636346069692d2026bc6c68b4c68c0cbf3116f2ed4b3ecf18d8f19f91740c28da727117346b618ebb1a6d798c6c31d763c5af3f9aa1a24e819a7471a6ad22e63aee8a28d1323c639af3f0a34c62e6b98ebb96a245a9a28b8a322e68b4e4e2d60634d03868a32828bb4cc72ee5ac1))
(br 152
(k 6 8 0x12d34c899a74113e4b8eeb52168d8c78990169a1c2ee36404bb69a2634d6aaf0bb31e5a12b1314663cb63646c990e23b91f44ad5a6d701cda6d78da06d1)
(k 7 10 0x13f1ae812369fa548db452124245da64867f0d1822d473958c71f6af5d93f6bcb490a021cd761471b34daf151a644e821ae5dc6d133088db5d4e2366997c97304569764b51b34dae895a91b0838a88330b1c28cbb8db5c4e8d78d8bb31d82732bdf621c8f10e46ce67b22669b05a345)))))
(br 52
(br 138
(k 7 11 0x954043451e224956394ebb0a3449634fc5ac6d2ad70851e2699765e2a5461b4f14b52a4915e51941638af112a3051c5cd144b4d3e1a67dcb6021f6a3068a7ca7398fb2d5471b1a2d36b94134c63a1c2d4fb9aa8d5b6715a639768184fa1da61122d55b350caa916a96a55465f)
(br 96
(k 6 9 0xd3206bf4f8d380a7443a2642444ad546206855fab46985fa7e070d1039b917262d1698d1aa869a26d1a0bf4579461f6892658e4049f07f51ab5a622651a249929d772d)
(br 152
(k 6 10 0x4ac27f13a0bf49e8cb7ec241ae2ecbe36d067a505fb1b0c7a58bb275099bc0c5d9ae4354b3b8a3212872ec7eb5d1213e4cbf5a2d30c7a1854c6c63c2d462ecd731e260eea9225a72d)
(k 7 11 0x135569af1b2bc8991b9e92b44dfabb12fa0a1a2132f44e6ad316a4ade211795c6c52e56fda08bb23ca39684b58e938d78dd0c96a168d91b7da8d031438ba8268b4cf74d1521ae43a154628d3231ca32ed2a425014e87527a4b58f2b093a8e6a505a65052d63ab44f52d63aec5d90a2ee5ad74490b27453c4c6b95a41a26345a68715e554f163878cf52d5da54db3f))))
(br 58
(br 150
(k 7 12 0x27c7d9ec286975a8c72b251a5cbb7dc2c479462a45aa12972ecb928651854a8df6898a1ad5a68797851bec95a87093d84ca12c785cfc46d46152a3212952fe868985d8e69910e51ad50985cc4226c744889ab46b4b851a2689578699768f28d7250d1b14344b4d132125ac2d0ec1)
(k 6 10 0x155172f1242b518234469a7e60d0460ad68a28c872db2f84ab434e2e7d869cbd0b5ac34688aacc53e262aab465e27f1315b39cac0e6d189cc682fd))
(br 76
(k 6 9 0x6394ebb2b42b456cb58f0b12a504ba69a7c1131b518976991b4b6164fd090bb28c73a0c6c5192e28d135dcb47e92196b4cf6d7)
(br 64
(k 7 13 0x1a68f32e4256e368acf42ed1f2d1ae44d76fd27a456023042d52e25d4eb95d87ea2abb22b1b1a24b9773f16a3f5a2d36bcbc9ea5a809061a71734444d72a75d84b9773f12b1b1a2d36b9ec96a021ccaf4182d572975d9af0b04298273b186b9cd2725cafa1a062d45a8fd68a1da69f)
(br 79
(k 6 9 0xe71b07dc54c139d8c2d4fb1af418d8fb57d0c4266e78884a268247cbb5a91b237157da8c9b94e5ac0c345523c4b53453a42853531a09e317090d067b0914db489e9547fa0b4512d3)
(k 7 12 0x41a542ed728509753489abd7612e6b236776ba247ea2a4fd0d237154050e2253123669c54be8b578a833f6b8c729c34d5a9709729d76b911e0ef3f4a84b9a3631f668cfd12d719cbc4a8ad19456c246b93ad16986bd5c8984490a4ab5d473f202215af1b7d94d15a6bbede21722e4d79da145d8d751a246ba029586bc6e862ee2695a09ec2973141a0216b452830956a2a1e28abecd115a5d9aeb5a6a1b0b)))))))
(br 90
(br 134
(k 6 10 0x1136b847c4d72bb0c1518c193a06cb2025d95a6bb4c1b456b064e1d60644dae11a970e6a727e89b5d7649c870dad769cbc818c169a7c25d7623caba5daf0b)
(br 138
(br 105
(k 6 9 0x46846a1d370108f404bb368478ee7906d80a1d1ab908f2e890a6297a3cdad10693b9322866936ab44693f089344ad97d0cdad7)
(k 7 12 0xa342c418e66889ebc5471b0b19a67a22e2e66f634fe420be9735d46173554c4d7858d12b5170ba4aa9c4185f51b5e36173551a33181aec2a46d5c9a223446cc428caf348369a45d15e8d98a543ed554f4d2d1418af4bc8d8081d50e730692e8f2439fca35688d1e29528daecb))
(k 7 12 0xbb35c2eeca85ab428cd285c643ed46217435782351eb94042866936ab5a623ca75d8a334c28cbe11a6d47aedaf3f044d1e7dae41d6562b49acfe26d75da5c51810b36ae51e4ac4c6b85f4aa8d7612a255468d12a51c2d961a49f087809766ba35a7311720eea3808a3568b9404aa88d47ab5a6c1)))
(br 126
(br 70
(k 7 11 0x18265053d16322a6628922e538bf4c86560c349899663976951765f98247e2a4f66a22646e2ac72ed2a20c9986ab4455a634de223d0d578bb26a36b4e1240c4aaec2b52e3b90ed31a689b5d161168db5c89aed4eb91062fcc72ee2635cbb69a8a17e4c58e830d363b5cca2fc4c5066bb1c8d91b4267625d16bb4a89fa62c709723c7335d2a89aec97a2643b042666260afcead1)
(br 86
(k 7 11 0x2fcd42fcbbad91b0f2d38a91334d831713d9ac242558e5d8c15fa9c51469cd4f22ed2ad112a4d4954558e5fa6435e266597e34d13282cb9f8f126f41133550cb34e9697b462a2135511e8990343b458275)
(k 7 11 0x31c45afc555761e31b212119ae9a516d36bae4425961319aa2429e070d5f82fe5e750af658c169a7da29d1168d84547baa93f1b14d44a2b035f8689af2f03db44ea263136bd058e40c3455e9f051e624fcd2c7115a1abda341659152628acbc9f262535152073168d057695)))
(br 134
(k 7 11 0x40d4ec70af31df619532cb18e93a0626427e068544885a26c749c53c0d82bf1763ed271275fc0cd3a68d31328f94e85b1cbb4b91334c40d13538fb243136baec4cb2c7d92f8984b626fb85b1e7e1a617e8b85d1431df66923582ad051cfdf642d03207315f898cb50b40c42e621ec8d22651c2e7efb6389904c94f3f96c4c5364218f0b08f5ca367efb233035d87dabcc740c819ed9695)
(br 58
(k 7 11 0x79689fca313268b1c12151d044b98f2f8f86b9e23c4b2a30da4c9a32fa1b4c1e3174245f8d731d0f413468618e6b90f418fc6c18e4ccbe821765f9734142423e42a09432665ed19bc0c2fcc711eaa479ae32cbf0734ca12c718ed1a1c2c50d8e2eca1b1d2a22e4b9aebb31e4246c21ce663d0d7e2fc85b1c6bae463a0c5cbc546fb)
(br 69
(k 6 10 0x5fbc48317e4fa83432868d9433d93efb40c5cb4c40e6e155369e2c7a1c2c40d7e63a6413278b1e86286bf31cd78d8bf2ec46e86c77d8a1afe0631c3cae45cb5da68d)
(k 7 13 0xa331c2fd465d98efb0a34f932146a0b2cbb31cd218e9546c6c31df668c2c3466f0306d349438ba1211e4b93e7968932d3063beca7344aa849720d75197663bed092e45d8fb4258e831765cbc51a286c734c46d8e831965d98e6d348cc819a611fa5a86d38b86d0c72fe8632cbb9e97441a361240c25c8f3cb4da224e7f2fc81a16c72ed325f)))))))
(br 76
(br 122
(br 160
(k 7 11 0x35c8992390a2aad2165191522afd69b1449d1342d465789128c8b2b606bf21615a978990344e2a45456d2e8ac4dfabb0297633fc564e1de060d63c9fc6ba8e5a1d55e0d13ac55a6cb24e17e9f2ee2a177213685db165a34c89aedfac1)
(br 166
(k 7 12 0x42ca39692d28e36c513e5691b8081cc852a4d71b6b86bcc56a1469f60b4c46ca312d8d9a6579d4ee17c752b456cbc578fe699469f938a32be2e1471b34daecb1a634c78c6e7a22ad31a64c50196c6d2a3048dc5c970b58db5d46bb093a8caf91a1649c359265dc5ca78d90b1172317655cee53c6d1513e5db0606bf)
(k 7 11 0xa346c5693e6bb4c34d138a8d37e8fd0d346cf453c5636bb2060db558d90322f1b8a89ca8c9cabc93a2f1b91afc8da1a49d1735e464348d1a6ad8ab2c5192d28e3613e6bcbc6bc6da634c56a5c8ba26fd1e234e631b5d84593b0346c40d162165f5190b57c8d7e1e257a4e6983ba760645cd78dcc42bb033b8d1938af8b91b34daf236582ee070d25ac513e6884f9dd964050b2069f5fa758335)))
(br 126
(br 98
(k 7 11 0xd71a45d93e48e1a4acbb0bfaaa7c345a6d78dcc4698bb2b4f634d3e34e1211b5f97669cc495976c13483992ed36bca427c7729e3625c98b1e268481d6569188917cad1d626c72120c73acae364553130626bb0ee569a2d33483db4c1cc5da8cf628c730e651aed131b0891cc4b98e4598c4daf41)
(br 95
(k 6 9 0x45c94c0c1a33544868d558231ca32824fd0c4292a27eab0398c6c0bb68a1ac10752ed8f319ac4c488d62b4a1aa857cd5a2274652aa75214959895186c8c226bb578ad3452315)
(k 7 11 0xa126a8ab445352a46895a08147314251aa123e11b3589a2ad13a8688a7a0c6c68889a0c4dae4d489d055ac708926aa09954246c5392f13688899aea14295a23689d0468d34a094168c543d87b1ae6397e56448a6c6c31e831368cc52abb)))
(br 134
(br 101
(k 7 12 0x136b531429a8a9e68648646ad286404ad304ee730b51ce862d49591abc6b84f885c049f3b9aec51aeb52f8bf27c7760a8c4c65a4b6864b61649c90c2df64547b121aa9ae8d0ad9fc2c3acbe46c715a15a7f2469f2fe4e0eb3116a3c93a609a43fc24ee15a48c8d8f03)
(k 7 11 0x6ba547da16c711a31e16bf10b40c48c4d7642d0321696c4c4249146891404d23ee174363850e16c72ed7ead24648e9648d460eea30ee53c0d7e25c89a06a70b9cfdf689b5d7655489cb4569216b81a4f2c5276032363cbc9a863a4e81cd57e5a8c727c53aed8ac1))
(br 138
(k 7 10 0x1092fa623ab2c5da5426da61474165c048092f5d93e404bb27cba1dcc728eaaa7c4f98ebb13e4b8d33bc051a176c1344978fb18f1b34e9b010fe1dd460dd762ed016397cd2c525e4f936484d24bc696284f44d1b12e53cbc53a55761cc3bb4c484ba0be773c9fd965044065f2124242491858d25d0d32870939885d0d16956382174363a2d7ead)
(k 7 12 0xcb35c951a6ad12f84891a36d324698b2c91b5e830125e608cb0e72f90842d833523642c6b98f1ba6cc65a17c69cc52113125e7646cbf410a58f273658d39786092e75a18a1a5c5db06532d15a6b86997e9f608c735d17a19313ec9ec0c1827380a632197834cbf4693b3113ac10ee539cca18f634c319cc9eaed12d78dcd612c5)))))
(br 70
(br 160
(br 126
(k 7 12 0x5f8af65a242ecc730a54455495f8349ea84d0c53b5d8e22697117155dab446d13106569eb1529d0963836cbc84a8c539eb135d88dc243d9265da2ca75fa844488b2aa6d0bb459552ecd384d254222e4563689d642fc8745a4469c255ac1041b1d9607b41b1e46182cb2fe0632cbb34e2e26aaab048b94ebb12745ce629d16305315dafc9eb1cd78d86baecad30626d1)
(br 122
(k 6 10 0x1aeb522a18e81a9cb53c8bf31cbb96881afcbb28689b1d164851518e6bbc4b569ab44b54648d435787f28d0334caf5a90334da2cb)
(br 138
(br 86
(k 7 13 0x43ac6fb3fb2c4f90e5f9aea340c5a97e479ae53aec6094353b1c1a56ad317e5d8fb21261638bf34ccb2ecb90c151c269214cb518e611545d9a6b9789d48d9a6245f61ae63a8c87206bf84a845190344eae10e6bc4e363048991b44d0ec72fe86236bb091a1b1c899a6a18d78dae5e214ebf31d068b)
(k 7 11 0x1a635d728f15e699aea33044a8af5c88715e95418af21cb980878a8cd36bb2c34cd242e1218ebb0a2d712b011175d8796b8369a6028f2145d8c723ed7518d72fd0aa18d8aaac669146579a69f22e34d0e1e4ef010795191b638852d5a6d7658a310e34b4cbf2c669a263eece50aed82c5))
(k 7 10 0xb92b45192365c045365a568c76586b8b9a695b2d8d8cb49c6595b2d29a56c6e0221cc735c7da1642ec656da625e86ad0612565fa850a2b68956842cc67b1b1f6959762367331c39aeec618f1b4b68627cbb242ad69b0612c5))))
(br 148
(br 126
(k 6 9 0x25486ab481a4669ae42b58e5d9312857ea711b5f891a8c91942af659762b435ce248942b9698d314956a8ca3976bf60c5c8d8ad17625daeb9305a709)
(br 122
(k 6 9 0x2fca312250923908c741889b1de2ad17681856b1c89aec5d95abf8da9c788bb8d86bc6c244bea3143a3abd9717091c6c8db4d96d1)
(br 134
(k 7 10 0x50b1c9cafc7db141a6c72ee1220c63d7d2231c910f709508a73ed0990ab451939579a605f6ba8c2b4fe3154657c9c4e4ad9384315aa39fb1df6cb0872bcc75093651d7e3153e212458c35f212c556884b1576c1)
(k 7 12 0x34beca715ad11a24c4d127f2d97869cc636236a1afc50eaad321669a872d60c243ed9660851afd3e1a67db0428df6cba385fc6c8b9f6c15d846e12a31f6cb6b88da9c8d9a71708b9f645a46c22ed09149a1a2d833517284845d252218e5fa2d09508539174978964951a6538552e51618f397dc855b15))))
(br 126
(k 7 10 0x123988d778ae42b58e5d89110345cc4a15fa9c5c949508cb2eca1246245a6b9b08a3176bf44c5c95956b4d8205369ae5e3170a3608aab05318d8c169c242ec35cbb3d9821dc8765b4e2e0ee638896bb4c20d165548339976bf1226b976f18d93148c2ecad0e6c1a4b4e26d1)
(br 96
(k 7 10 0x69c04808b52b28b143848d32ee2f4956c545f881d255a32cbb176d344e2e848ad5ac340696997e56977178a9230a63bb4c9394369ad469b460217663aaea1c2c5fc6c5fc0c8da4225cc79788f554d143b4e12c5)
(br 101
(k 7 11 0x46c49e467a8f548501628ad236c58aa8c49d398693151d017a880b162aaf1014e61a1ae52e02c52b62ad324e46cd7405e22c64c50191c9e1a0af4f8a36b8af80b148d8fe5192163ab62afb2622bc6bcc456c862a18a4a9dc8712a46d46d77883c9fca3272af127456c29cb4e02b5098b1e36d1)
(br 86
(k 7 10 0xac8d21cd762ecbf212c74887da12c711684afd4216ad380c342fe462ec86a430346d4e8bbd444c91459212d5a628c50e0614e9129289a86368b5f8fb0be58516912468991b7da12a14858e40cb1bec7dc4d2f0539ae8b489431b5dc543d5158b9a234cf5908d38090134442e428089734da32f24268c6e12c5)
(k 7 12 0x1af1547ad45a9a21af173ed0a2ec42b5de234c6b97e8584b14428bb8b8bb68bd43d4869eaa16384e53b0d22ef55f89734c25d76d75a86b9ea8acc5213c50113f809e2fb18e439af0906bbc5f60b1bc5ae5dbd45d9af158b93184c6d8aa3)))))))
(br 148
(br 58
(br 126
(k 7 10 0x23295182ad0f521cd75685f97660a84438a17aab4c537d04286af182a3658a1942bf31450d5a62b06361a43058a9f12aaf2361ce4e57afe4628449a465d982ad0ee35cad51b15a7170bb5095a3051b2964dd472b34d8b09)
(br 86
(br 138
(k 7 12 0x484478a341141a1a2623c8b6992112130d0546d723622ef52e5461418dae516bf0435194914651a0909508fb78b2c7d8fb424e29694950c51a08fb788f53ed0950b1c7d847916b9a089735c8dbece235cfb7890b3ed0950aecb091e50a323ee4211647ae692c10c74384ac6c4ab4cc1349434be121fc34d136ba2c4aaed72d1)
(k 6 11 0xfb18250c43b065b0927e6992325e5a25e121a691b1cbf2e42ee7efb1766998b09908cb2ecd318e5dbec3dc25430d12d4845d98ef118e14573414585d8d791c6e2ef5))
(k 6 9 0x17e638c72fe72254a12fd3a3ec849f67b2121235fc9df69d65c342ee2e688b917e5ca2c5dc5d461465791b4ec5c4eb4596f50cb96821d832d84832e2f2d7a8fb15e699277d8d784b2e1ac5)))
(k 7 10 0xbf2e4cb069ae4a15dbf445d72658cb6895128469b2e1a06b9eda62ec35cbb3db4e2eb97ea543ed0965982305fa32cd17aa74959766b8a7345ea27d2d35e2a1aefb3d47dc359625a2e5770d6086b9035da9c5d8774f4bb22ad769c5dfac5))
(br 126
(k 6 9 0x5d98234c35cbb3d93e955cc5c2ed42608851766bb4d73091961067b639151a67b5d88b8f14fb2d3ad1)
(k 7 12 0x5c86bc551eb508b94e42aec42b5e2ac53d417e6bbed7222eb97a885a46bf4e8891729734cd75aa8c2472740c534245793d2fe4efb4e84ec5cd17a89190169c5c8086bc6de2fb629090b99190b9fc046b8d791c356acb01d49f96ae56a6292d09f53a2e68a75ea14e9d093a06bf4e92d6296a9f2ee1ac1)))))))))))
(br 94
(br 133
(br 91
(br 120
(br 104
(k 7 10 0x28c52cec296da1468548c41a9632cd048887a6d0a7b10651a96373117266a6a4c45d95a48c4d8a2ac32906a352cb45187917e146832ea444bd3612241c6d468517656d2f51a666224450d2256abc20d224daee2715136455761558da457e2649f2aa5aa6a9314d3a96a9b2959a194b5043a1a631510632a95471d)
(br 90
(k 6 9 0x4bc7451b3442a5e12f98c551d11acd38a0223b4d0a3a5a5e89ce448e0e334a27119a8ea2698a661a9b)
(br 76
(k 6 8 0x1152cc898832ee6225c7b936b38e994194436632f4d91d5fc044bd4a0bbb0a950d2c3158987925cf72fe3aad)
(br 139
(k 7 10 0x910912048551b34328cd1467ba461a33602b328a2cd15528a5436262fc59bde3aad17653c41d8d460ab98a8d5e0919c89756cb626c504894b4b3dce6898f719a89abc8e91d898f2974990f21a968858ebdc42a26475ee975991541c5597f4d20f3912e9f0859ac044e68a8a83c94e6a910a5558792327ba152e0be855fc7546b9)
(k 6 11 0x4744d94acd1354b5151014752ea5226474d63de8685518912367ba153610a971e566b91460f29725aa35c89752b141664da5e260b34bc4e2a3de3aad)))))
(br 132
(br 95
(k 7 12 0x4543ea628310e4d8ad406828cacc09d92cce62559311f4c54989d59c3c1f5261f5362029b2788724a4293a9b33c0c569293e9722321f64b4d4d9563144094b48c9566f715a20659a458a0b53e967254050210f98a029b4e91526235a6d729725aa6a369282449b8aa04ab688456322464a813e98a0f7351019a87bd05198ea142227d4887d4fc5572a3)
(br 90
(k 7 11 0x2ec98d2d1344aac495820d21b47319c6b88c9424d03978bb8994d49439c6d9b3144892cbc92b36029b12620d4b5191e15e93044d359a9b0fa5298240a8e6e1272f1262969bd345c4e7314db348aa6a1dc8326e6e20e96a38d91315e5d8e68aa5a43c2bcf28f26e4b4b28d56d1)
(br 85
(br 98
(k 7 11 0x11a73978790e68d519843c946d11a2888689e64a7bc3c2252e2343997643d2b4ba262225f4f4ac4b9850a56a3a22242d3c35cc3611ae44576890c2ad8ad0405f56a5cc28088d12e44ce6256732af131ba242b52e2b51a52d132ec43a5d12618882b4f2bb28da32d)
(br 86
(k 6 12 0x2449712d8f9ae08f244bebb25c309a273a1897599e48ca4a287414662a1e5010612e8f36331cbb96cbc8ca5a446961a31525b3f5d92d63c4c489194b566f7)
(k 7 13 0x25a92cbc819039b82e94511a594b12f638992f4dd4b8a94d445139692d8082edaf4d44c4b69af70732ccd72ee6a8acbe3218e81cbcf72331320622279878a5c3deeb392a248194f15e75262a1a329135e9653ca0cad195196352e262828cbde3a0b3489af4b25e5a28c9115ed78aae44b54a1cc89abc47a5e89aec52a8e6a11248946358a8579364490f21eaf5292d50d234b44c52a8e4ad1)))
(br 135
(k 6 11 0x4bacca195a62919599e4399194b856a32b33cc9429b1925d3626a96d2519494629358ca4a7959bdc167355c88d873274c7a6a24b998a0226da235c399024bc044db464acd)
(br 140
(k 7 12 0xc121460d14688814044997651b469a568d160cd4534c14d9460671cd3651b04fa56c542cd46173350c73e97256c565e4750113e28e02b92b48ea02b3a6901182244c13ea029b2ce4a9708aa0546166569a247902791a234502a3176529a2cda6866c04c11466bb448f0b1a5e262ccd151a064a0ad29576791153e9154d5a2a316626dae80852d353568b363683)
(k 6 10 0x5364a9b095866d4e03254d9f48a87580895a029b2ee4a8912b26d4ab90c23c8732e5133de562cc3caed12c50e65c85ccbcf74885ca1c61166798885d97602ad))))))
(br 138
(br 137
(br 90
(k 5 7 0x1362ed1341183191364788955cc50d1465d8bb11da1a626babd56d1)
(k 7 13 0x1cc9c982bb28c638c551c8c15a7928c429365195e7d0a33e896a8ca7aaeaf94b46328308131d12868915058a5c87917341568163a0c95367d23a488c783a56c505d18e5116661a0ab4b08ada0ae65a2b463ae24965a2b4f20e69b579827d8ca5c3c98228cc72bcc21414b6c24dd8c6b9234b23357122bb041d0d22a368aac40a1a5c8495193e87d68a04ab1550ef4130ae546bf))
(br 102
(br 104
(k 6 7 0x35c6bc9536136529ce32831030cf1b4d83eae48151afc24c40a8c44a5a9b9b89ca62aaa4c9ca8298a6e36b5)
(k 7 12 0x18e12297102bf2d5362362d4e69b31d13411365a8a7a457f0d09b31cfa046e83254d98e7d4887d2d4e3191064696a0675aa6d7e2d44c9715ac343093224a8da6d6a7331d121464bacc5a8b525c184675ac6d292b84951b28a0c970a2b539a6c4bb1cfb31131999318b828d7e61146639f682b9))
(br 95
(k 7 11 0x1f41f4ce2242ccce7d488675ac6c4a52225c6744c34ab1038d956d11665588da067d2ae621028da458a2ac8d96a9b136a368c744d9261a2931a29b818611f49b4b8a0a5331131b1c5c4c541b191b1e69e7d13e0f62fa469e1f4798eb4546b9)
(k 7 11 0x2ad450973a96634468a455615eab41cc4182b5818c187b5c2ad8a1cc3e9a23455683578912b4d110fa7acd7208f50d5a20d4abb282948919296a1729168aadae790d1558971a2ab12681ad5362ac2b4f2975c84c4e6b52acb314324d56bb6bcbc8c88d2d44196a8e8c120c970a2b5989f53623a9715e52aad8a4e49b883a591b8ead411522204a52aa918eaada21e43ecb49892268aad72a3))))
(br 134
(br 90
(k 7 13 0x1031ee51c4c3dd2e51b3466a4620e712262212d44b360228cbb2028da065d94497080a5c67226739984b59a671ce364b433b357625c4f1ce06899884e50151cc51360a6c4d8559cc8999aaf40c8999abb4494b40d82d7)
(br 76
(k 5 8 0x6291156c4c4753144d36335134bc8c51a367b887556063dca3898a3668819ee8528d36bf)
(br 62
(k 7 11 0x854da8ccd26628cf7a2839a6c12345305373391a348e91d2aa80b348e99a9b9982bcc1a5d14851338ebdccd8c9012b4c145c44c9b88c965a9713340c88bdd2e06b42913a5a5d664447b92596a5c46d3340cce914d82157246d9b4f0918ea629b13faaa5a4fd2d7bc4d46bf)
(k 6 8 0x11d101668818eccc8990166cb46b9eeab09126c898814da8e6609d32b349b818917bafc609662cca346cf75f90728a28d0b313045157266a3af78c9511aec10cd5dcc65b17))))
(br 128
(br 102
(k 7 12 0xbf26eb540c5f95150452d556b1b020646398973ea6c4d994a599846a8ca5688295a2a32ec9c8a5224aa9c6369b5acb421e670a587abe6e0a54db5c1ce9b198d8811027d1024eacd2e35c519266b8934dcdc595414dc6d6a2049d1464c53659c6d7f25)
(k 7 10 0x26cab2d64a25cab2ccb90ca46d6a9b96cc491a5a8389759899a5a975c88da34b5052d365a8daada2206650cb2d2ac4dad6eb1d0b5989ae263039284d9729735e5b2f20625c4bad65a2ac81c6c9d9285aa5c13b254bccc4e9570310a19d0e40d371b8e8d14744b93351cd572bf))
(br 146
(k 7 11 0xb32aa9b153aa95b132962d536123634ae26a30ab2634b51a26af2564d95a2b556c71314bd4a6b9462d463a5cab89aec4c6aa8e9ae474d73c9462ac9d09d9d9371d5fc0c345562747d4d8f21564ea1c4ea629b5fc3c314ad5585ad1462aad5e2ac2cf453eac65f9569128a5f92355ab62631c48e8e9daac4ed564ed7e91d163af7)
(br 104
(k 6 10 0x294398a34f9773135c5fbdc3c97e7bc3c48d1b5197f1d06baac39a6d6a24c55c52d12a589aad5e0835a9cc52aacb91311f4a541c4c2acbe314f62d4ab52c754616a55c4d772d)
(k 7 12 0xb93147ba5c26c4da5def1943ca590a25d6651936bf0b30c5214f659a8d7e7b8629664dafe1f4f14b0bba2a6e6225cbb12e519774b62cb48792d2068dcd57e25aa517f35568878f740d1b5fc74988c7899af2d62a6497a266b881a369b5f88d91328d1b96a6cfa07bc750738898a8b2d1ef1d44a6c89b5e32b5))))))))
(br 107
(br 136
(br 123
(k 7 12 0x49468a468d0e62952357bec143399734d24b2356a5c918890fb86b05234687d94592c8d2e1a31b2364dd1f035aa6c9ba5a0e7379290d25b0928a3e8a29950a155439947356c942b64a994b89b0814bc6410e4fcdd0a4bd2f0d5aacc28a7b9184f92e48acca3ac72329844e5aad26a96b142b567258480f647d4d1396a2497a5c96a94a294596c8df6474919672543489a3d6aab)
(br 137
(k 5 10 0x92bec0c25a9a2ab3044baceae2ad8e1325aa3c60d5c5a9564bcbd772d)
(br 151
(k 6 8 0xa52cd1516a4b92d45557630ad0f656a5e5a25d3284b1c2aa9991833c8d6a5d84d99d661cd09345571b)
(br 88
(k 7 11 0xd1177252d431cbb92bec1a2abb18b512a5689368aad762acfb63c5419d3606728a7b32c952e08e9952f253463207d608c147a6d6b030ce8c83eb04bb5a8d155c6c8c9a211e55ad455d3e62136499664cd54d123268ad63a1f6b92865acc44d92350d56d18a84db043c9ec48cb54d824e6e8525d6665098a4cba5aa3cc708f1a331244f250c8f5784b994b584aae4b0f)
(k 6 11 0x48c932ac4c5374d816b433cc94b1c546896b2d5591525c339253ca5a849cd670f1315a898ad566345571b1361f52e1374dc961e26d6b03)))))
(br 96
(br 93
(k 5 7 0xa526a495624d60211b298ac3c52897296262044251a4bcd563190735793620d4a11586ac4c6fb)
(br 89
(k 6 9 0x8aa021f632832324a52d4666a809232062a26652e336b55c30cbe1a972629284dc948dcc62a2049b27c9d8c9254d60221c4f9e44bcbd132a28cbde1ab5)
(br 77
(k 7 11 0x16a4bcf71064bd9e3216ab110f4b3de1f350b14191912a814b8215a24acd56b250c725d4a264a516a879288f31c1cda252a566a295254d65f0108da062bc6799c8d1a2473325b254b894a54b14b499bddf64ccf740c23d1ba58b18c92f96cd44be66818878dc8d6b0d12e1856a468971374c491c9682fb2628d1414c636b54a84951999a5c436668dad65e204973ec8ca1a1f6468d21a47ad56315)
(k 4 5 0x24b4b21a464893462aaf))))
(br 86
(k 7 11 0xb125a9709759859c6e2eab1124bd2efb24a162974be6681863aae37231355587b1a28d1a2aba68488bb286ab58cd497962934b8244659aa5c7b9354baad6709047bed762c458aec2ed62934692f22624e5e6122649509978f643926910ee25f331e4c27da12b14b8bb31c22697a5cc730d043ed766387987a36910f22eca1b1e128dac43ca3623c935db455715)
(br 76
(k 6 9 0xb387c6e6b313143ecb59892e59c942ce4a48c5ac952a3ec5dad4848c796a5e5f011034bc19497c8e4b2d4b86692f1131b91a6c8089b46d2f98acd6a48c9712f2d3dc7bcbdf70d)
(br 141
(k 7 12 0x52b348d08914662455a2434d107321c6766c064619b0152ad44d8b552aec4051919a9f41866a6c0c3314052a52a1c39a7d6ab31627b915404c2177352962e25440a470d14b015a9152cc5dcd612ab02c61268a6d1a2c506225152944aaed6a2245a8a0d0da3150bb848b53462b35295568f)
(k 7 10 0xbb40d0f3ecab12d13701425f60f30914b84abc49c3d565acc42c5364d4812c4f628689c2450d1384cd5569712e25e66878b581a940af58c65062c49b4b8535582c55e52aac9b5a8af2ec9b1418c871b0c4c5da121749357ac5f6176832d44256324d76126b157aada315))))))
(br 95
(br 81
(br 102
(br 73
(k 6 8 0x13346e622e4d18ac5c8a93f2f891899dc788ca2147d5ca5c1c47d58e4a0fa869d501578970fa38c5626c7)
(k 7 13 0x808ea8a96333d1c7897249492c0502970991f67221602c720299899cc501172d13c68e404d12032540c1c2bcd14250140830994264fb9f95e96a061a4fc970af8a9a33910199848c55a3075c91725b0710796ccde241d178d8f11f71943448c94264973147480c258e7b09d99a12212b90ce19e72f126a59a469d46e9e4344b8ea25cfab912e83bc6c69f))
(br 132
(k 7 11 0xb92964fc444658e3dd0a2ae967b102b318e1ec9f1944887b56a02855ca5c4bd1130840a032f13e95c452f2d23612ec5346231d12224440b465e137678d8ad18ec52c2b909f9ba8ed188c54409566390113a55d1cc7989375994715a51d22c78a93723a80a0444c7b48b1d2f25)
(br 92
(br 138
(k 6 12 0x13f126af09f83d8c31ceb130ee1e52f4f0ea3e90231c20e9cd14c3473d9132725f20e4b98e7d4984bd8d3f3314b5793524c811e6c717222fb07d2f83d97d220b27d0be918e93ed1)
(k 7 12 0xfb26241e264c68ef10977d9a3112020f2972373178cd47b9e2214751f48112e2fa4c57a9e8985f18e75309ec4d6c6a7a7e664c50726289a5456a9b451e2b1a268512e98cd62e3c44cd3f4b52f2f12e7bc45f70d1e23c68a3dd1b42a6a222789d47883dd3e23452223d8f149a14fa4d5a31d))
(br 87
(br 138
(k 6 10 0x15ab197c1f52275119434ea2c295aaab187da3d164a8126e4754b24a68d8e2eab0ea504fa7d8812464a0fa7d9d525898712547d94792a447d266622663ac7)
(k 7 13 0x98a3b5d22613268a74ab98ce441e8a2ae634b31d1b0ad4968a34672f709d2acc7968a5aac4c8c2c792a3b0112d8883dc468a31e622234518e0f325a3cc488a6307a584893130898995327b1ee8bacc4968e2062f079cc344756645d1d46e6214396a8f3122e5ad160ef1))
(k 7 12 0x101237110ce9d3c442892ce4fa4d480c8c7d933113db1c4469e46c1f69f11a887118e7d3a8f712f6313a55d3e4a0d19a9269d2ac3db1cbe214639e27d12e8121a2730d3c511494fa689ed371d18e7ba2a16b11788c73de1a3dc7b9078aa048a857e232d4ba2e445ef0d0389032d8ab1c41c933c863a4d1196859ce48ea5b112bf077bbc4fa25a7bbc44e9e263a4c7baad2313)))))
(br 86
(br 73
(br 87
(k 6 11 0x21a990fa4450d2e4f62230d83a5c7b91396a4a24af7a2a368093546d25848b0cb55553d131253ee23458698486a36282889f420e75a0985731528a89a3a8a883c4c30ca62e475321ec3dd0df6f1)
(k 7 11 0x21c4391587ae42331123af18985f5cbdc10f3f1558ec561e44d1d425250f13d9258396dee9114381a363c50320678bdd1b4890d3c4869e27d8994340c48bdc185668ac6e1209246e8ab1a2646e9f1520e46e2b1722b095c9fc3c465888f14883ebdc444917bc341f67e20e7d7bbc62624a911961245c3d93545687093eca2a5a4750a3c5118a9f57297))
(k 7 11 0x8e8c53ec3cc46121fd722133f21e8191363c552348aac12cf1207114b8998f18dd4c4b0ab87a067ba37114880ab92a44fef71e2978987f1f62ad23352967ba365589732c461210e4d47bc44f68a95c4190943a5486a2a8890d444f6990ca50d07868439943395e22970fa0c5889ed224a91d4cbc55eb3))
(br 76
(br 89
(k 7 12 0x21224a9b8ebdc8190d4d45ac4636444f71360c5b3a1c8aa6e231b1257bc0e3a262929ee81c449a8c588c6e126710d81a0e21c78c0e22476264949294b4a56162c46129723a9aa2a43d2a2451d86832cc509212690ce959288dad438a1234c9484a5602af)
(br 77
(k 7 11 0x89194d126e83c0423715689134247ba0711929f49295e7b891c958efb0675791119652057a4d112bcdd078d82d49f8dcd5e244c88c8c3d8fa44a4c8883fc9646a963cc4579ee40c99a0723338f740e221fc6731e5e18e7b16a898d86395f314760f0d)
(k 6 10 0x21212f0d8e892b1cfa22ac74888ea12972367888986b356a262893450d0ca389131b11b9887f2564b0f21a6883e9fe4a9118e1ee4a3c4c7838f18dc055e93)))
(br 131
(br 77
(k 7 10 0x247014542bd2640891cc52942c3431d113c66222640a8f158c8cd2733114798a161a7d18e57a8e2bd0226624d558d9ac8dace02252cd2371d0ca96cc61a0869ed5f4b113a5bde2325111869e2445ee24e3611d8dc04f1444e2b5)
(k 7 11 0x11b31c92bdc31e2a5ac4c4562e12e42c3515998f768ae4788556670d21b25308a2a32aac348e8b989c5489bc4fa4752523b152368a9e2c56888eb44809845c8c28b8c7928b968c54b18b9455a2f138abc8d9ee25cf78984fad47f3dc809e240a5d9a08ba4a4b4aa1c3e92530a4c404c2164f13e878b14752ba51e2a2069725489ed5eb3))
(br 136
(br 61
(k 7 12 0x10924a425225c9360fe9b1523faac3facd0f0f0fa43d721155ca5a84d2d369712e5492524b0916649557134891d092a4697134dbdc8491d246fb42536c712d43e622ad2231cf712347a291522659c94b9122c584887a5cc70e262a1ef77d85551509149b150d9fa1e971e243d264dd1c8689192bdcfa3dc7ba4da2af)
(k 7 12 0x13e4884c61eb125d0e0f73ea4443cf77d9a29d5ca4c898f73ed7243aac4f8973dc33a7cab48810e1e81a371d4250eb325ea5848c8659a1c972465999e1e6382766284cbc27e4a68a12678190d494bfc744f99dee10e7bd3c98ad509346369b))
(k 6 10 0x872e50911d0cf3b48833a7d9a2126143acc7b85cbdcc79d86d2cd0e932624c61a8488ea62b5788818612e5265b17240c932b9fc8189f59a46679b90d7b93312398c958e9b))))))
(br 99
(br 85
(br 132
(k 6 10 0x11344a02c112d9283ac45190ea1cd762572d465232524b0151a544951140546c50fb50e2a2032d203413ecc59a94d45496c94c5889414b40ee73444a396cbc3998af72828c91196c4d4aad)
(k 7 10 0x24444d46a512b8aabc578f74b495a8d4ac511d91a067b891bdc80c6d0a25f3144d829b046d224dc8e3a1ef1d44d4aad0c55187b30478ab67628e62122f723262a8c8ab0425af125315a1a4a3dd3f0529224394e7f2d88ab626fb))
(br 125
(br 81
(k 7 10 0x9748a028cae42e498c35018884cccd426026592a6c18258d33529ce1225af1454c125b1103b9e54a23d832589ab42e6222e492a6e8e9584dabd5a17ccd0cab9099c064a88a6e6226c2449b3164b2b24b0122a25e4aad849ec196122e622232b9488267254dcc44d8cb09808f115f112224962a4454b130795292e8ac255a87)
(k 6 11 0x264ad23c22a84c4d5a4c5233281ed2e25d0115ce6a548cf715b1360842484a632d3da4695246f70f79a8ad9295210ead96c4e229b))
(br 120
(k 7 10 0x9321a9b2463c91d7ba8c44d464dab448d3626c7babc8ac4d2644c52a6d5a2274b0f24c51d4dc8c4b4f62b50e97083c4d3196891ab63a2632d15aaf8ad05467d24628d1d8088ea6265868cd25e2949383cc52a475130952952389a6d5a99)
(br 75
(br 132
(k 6 8 0xb9314979768f25e5da6487a02c107b4a9434bcb144d76ad24a496024ac9b4a832c45724458a12234c043db0462c455a22a404ad9acbc4095a4ac9632a3)
(k 7 12 0xc112d3d9261370d45422b2f4e66719131a0931476032d5191328d5a226a3609f418aa5226ad5d840cf289ab43ec646694118a5690f1189cb54628d1943c9d11e569232054628c5195b1388cb443d019883eab626c14dc948aa768e8a32ee2647488c4d5a99))
(k 6 11 0x9284ca94b988a4c4d898a6e1a30414d51cc4c14dc8c24e0e227195185063aa32471356889a6d83153e9231370d1464c537114c84aa8cad0ad51b046697649c3e128d)))))
(br 93
(br 102
(k 7 11 0x26c6891a202b35aa7c8d9e2928f12d61a20439a373107346e631543498bc52a3c5a29916a7885a89c9333178a541ccf1a7acd3e0d149bec4990252ad49894af13b892a049a902b310d25b2540a6d2ea32022630d4056a434a58c8a514a5aacc263172665a2061a950814ab45e307)
(br 137
(br 120
(k 7 11 0x478a53b8a54ba8c51cae50d2e23a9723b479f89725f478a88fa5d154748acbd4aad0a53b80eafb96ab44bdf63ed2a5ac3496b152f110ee4c4b53441dcba4c95a176e27d9f8d11267d3c8993455e2b424d5e52c5c18a4aa4e72254ad2ea227d12a9909357b465b07)
(br 85
(k 5 8 0x533ecb54bc445296a305257d87768c5456a2260a2a3ed1992a2e4951111f3ed4aad3152f09)
(k 7 11 0x23c0fb5392a0456a5e92c246283eab51e08f92a54c524ab0ab4af110c13e9269a92f88c34838ee2223bc1cae4251741c3ec451e3447d20e772bc1824a60f153ea128f468305027d08f92c25114bc644b883cc50944483a231947a1ab511113192c25153b888b14ad4b88aab4af0c54c89b232954358245488c355a97024632b3928a3c358216757426224249fc44c124b1556a3caefb)))
(br 132
(br 151
(k 7 10 0x47c541368f33832a8c890caa53bbec5989526c2651139acd3e28cee1cc9b47ad40f6954f91e2b462a94eeab2069988f18aabb19110812991159cb676315190b3609464785756cb44d5115198a294c556aacbe1828115d3697)
(br 88
(k 5 8 0x88a36952371926a50d568cab41ee6a3ec47ad4ab8ab44328b313e8f8c9f612aaf5596a1952f25)
(br 81
(k 6 10 0x5f49a3c9f1a28c9f63ecb50a7acd6a9f9b99c5a82955a7f23d571711122a1e4811954b257d96a222928615698aa5559dc5588ca5452a6aad60855a54ad316222325ad7c9f9293697)
(br 74
(k 7 12 0x29468cd411ea195e6e4648d8b88f0652065a4066b434bb048b94345e6b1b0fa0d19acde8623d4311f3796c442b48f55850d5aa52cc41b048f2b8993048f4f8532ac7b18259911968fa8fa3857065608572ad5b431ec4096a9a8b588a3d2f2508f1ce5a4b5190e61cd3e8d3ec52a6a97609192625aa33358d824c8159a3c2b91e23c9f3cc3cfb11eb52524786095c7b40a5e4b67)
(k 6 8 0x46415e8f9ab44c5132244813451f2511268c44599115294745d5e454d11669bc451e24489222a1a3655a94ee26a52d0c23cab92c452ead)))))
(br 142
(k 6 8 0xd18abc4ab15a970ca628ab23ef156a945a8b54ba6c2ac8abc55a2ad5e4950743c9715af112e83ad536b1)
(br 87
(k 7 9 0x11b1e3071e225d82464d147a0f311f63ee1a304fb8c87d25afb888ad41de3451f61a2c141e621f4990ad9abee1a2b441967077894307d3ee8aad0ab23e62d10ae2328f4b8f183ace227924a3ee1a494f11e30d0ab98c552a455a2b1)
(k 7 11 0x24d6a78c1c3c60e9913e4bb045a92e2d4e7111e24ba8c8a89720e4bad4fb86ac44b4975698a7882b4c54bc44f1979194b460a4a96a5cab0574195610255cb52f11222569322666af14a88d8b52ae2a78cbc4d8ab2c225e9af162a8c608c1444f24b8c11e4e63ecca0c24b52ea355830869186c2a320e9978a5662a5))))))
(br 75
(br 136
(br 142
(k 6 8 0x4dc0d0926423cb52667f13096a6d1327eae3c606a323292a9e4645ac367e2b49923ca3146479ce6ef7)
(k 7 12 0x28e5a80d2c80c0d0f0992447d96a0e41c9912a8f9889ca3c3ee5aada288f7babca7843a8c9f40447c3df6b904dbecb528c999688f7b92d264988fab59c80aefb9aa4af7097d142ba45f62453215c2b9842ef552bd2cfb2d56c4c3ed122265a0328c2950ea329e696515ee52ca33dd8b2d5693113e50def2d14f5455729639d366e2b4a5996520ce87a9c961f09))
(br 86
(k 7 10 0x3ee2a78d14f71f60fb9aa465a264fb122609f62a0309f6669348de3131e210e91bc56246445c6142bc5ee0c32d21a78c8d471d055d0686bc8489832d43e929292f30432ac63228c8f2ae0244c48bdc32ac52709)
(br 96
(k 6 8 0x11926b3112544a32464fb1309a9eeaf048cd65b139cc3416243c943284b4acd61f0909b4d6624b43a88f4ac661301)
(k 7 11 0x11316248a02406133528a4648cd56268e8f743d0184a047ba263de3a43e1280880c265e991092125cc653e26b098094f26d15464819ee84a331d2324d84da328184c064a335131e34f098cb61a808b578a6c66a2692a3a2d67e2065a1f5ef199ca8c8c9ee968cdaa866a06721729303ec652d0573ed5626818a8cd12d8999b5522648d9b39788f78e85c92398cb4cd4760307))))
(br 90
(br 87
(k 7 12 0x21cf72123dd124d9018cc9443a264651d43def112624264a868954f84450d46d0e8980a2623b257ba64446624461a4464a4d87ba7d010fa51513334e244d033911d40a032525a4b68a899ef118ca8c27d1713e4c6025710d3290d4051246c25a3d110fa4953932a8e3287a588aa1a2221954719436728789887c6525435eec11e28991d3c5ee3c59a434f144486a227525b0113a0fb118687178a7e9707)
(br 67
(k 7 13 0x8e99a4054a8881c53e8ea0285304fe04dcc50988cbc30b34cf1b2223ed1184846e2331222264c14464b09a599b0f11d425326088d88f46cc14dcc51d28e92c26230310d8899a22260c9612494428e28693792c463af710747465889e2305091ee4c6aa8ec449891347622719283de2313102cd1ee4da0f1d8688108898275a3a724463a65226668f73c5118e9c63213238a6d1d42602a3)
(k 7 11 0x11280a949b0899ee89529371113649c1c2ad36c128c5188ebde26398227117ba2443e2244d03194054a0e2a3125848f14463af74da3c5189560888a8c8898292a569e465015287353c78c1ca36687f0ce8da0e84a54cd0718ebdd369f)))
(br 85
(k 7 11 0x10945c88972308b92962e15b4b84a1c4247da1311212ad43c3c3050e11d428c13094788a1e130323621cb1078ab54a5cc6e2e10e588b988a1458a3c44a02c11114394946562ad849fc8887fa79254443c55a44488ab64a7f23e2646c3087b085438e65388c963a10a568871cd8b1110f8cb0427d0a21c9f6081646d19622870ca4b4c27f5684650b472234b47c9612f7)
(br 120
(br 50
(k 7 9 0xcd087518a3529112970728d5e41d9a830b988c3c3dc4da1d0a8887d45c88a1d461467bc35331d04b50ea3117969fe261f73b0fa41d4a41c8894b4b9dcb48b9f745578af1173fac44d91e49932f70c62952343a8e3aad)
(k 7 9 0x66c6d110fa8d857bee231907f0c2a38e843a8e2645c89946711855ead1469da26117a5ced5e15e519f59b070428b952c769e15e1f63b4f07da7ae42bc9abdd0f7dc66222bccd27666a443dd723dc3e9334b5799a9f8387f0c52965a25af722e7dd2e8aaf0fb5191e3f91541c52c455f1322a429133dd1952c755a79))
(br 125
(k 7 11 0x2128733443c441ccf23299a6713e2b4a5a2a668cd4264b19111a7a324255a7919a0c34b889252b6126543a8c8999a15a1d439ab51f13888ad4448c91144888a3d5b258482b6132521e5694711039c455a2c23055a52d4787c96128f32bdc1e62a3dd154244de2a7bd543dccd84c3c66c064a44c11e792b8ad464969e46543d2c2b4e615b2da594b0e74529f0f32bde22af)
(br 65
(k 7 12 0x22a226233147423c992b4c143898c6c60a2239cb4408735688732c952a24aad58c24cd1032951333421a8ac1d11a599aaf11d22b130cd589948143a8cfa10e1a4814052a899628f26ea38811950ea31019290a568875189aa8d9b1b26a21e81a96950fab144c8aa4aa3a3b061319)
(k 6 10 0x3044669a13f35428c54c8615687321c992b4409262971925a3e4b090fe578af0e6a7c24b13391d4549910332c95092e4929153ed2d0e23292c7411e42994478e6ad11e8992c25ef11))))))))))))
(br 136
(br 105
(br 79
(br 107
(br 123
(k 6 10 0xd14968aad434ada5e8f0d1496469b1a22d61a3f4495223c9ed1f3b0ad9487323e6e07d4bcb460d454597bec628979296a2d4388791848556c9646ab)
(k 7 12 0xfd95a37571f686856c25569711268a1b270e61136f429252d495a3685848570fb3e95a7346c8f8188923655ab423e568d9f6d18a8892b4d115a68c251b1a31524a86c9e5e792364b917136315122247d9ec6cfe8715a15b150853d926362b55640d17236fb2d61ab1))
(br 132
(br 104
(k 6 10 0x4b9828d09b4284da1512529822249b1379ea9a7d24c6c1f460a35ee14528a157e06746e2a852b47b3c9cc3c8ad3151a21d12ab0fa1f5464b4890ea42b05ee2148943854e2a3d9cc3d8fb8aa1cf28f)
(k 7 11 0x2fc5f9cc8aa3c5997e47c94478ab43935137159797e1e4bf21c42aac42a3e7a079a3aa68708759aae4a8904ee3e9bbdc7bcb54a28cbf09bd2d2f399e62a0732acd41e48f2acbf1508d95cf2a59e85295647cb44795340ca98b39dd148acbce6559e64aad0a0cf4fa1f45f4491b1063b9cc4f52249d128f08f44aad0e24e8f2ad462b4a52a6b312740cf68f16644aadee46c2527b489cd7ec5))
(br 142
(k 7 11 0xa352ab4c50ad4063628d1e7889b11e789edee7d09b2fe025688762a64598b3237311312b9ee8f1627bc35364341312bd4cf74da3cfab50b12fc5fa5c8749e064bc26d57231362955a478a2a1a9b3dcedef2510e5f83aac45fa6c91a1dfad1)
(br 147
(k 7 10 0x2fc9b4be4b0311e2d4d155ab616a9b13715ac88f18a68a74ab518732757f0117e579362cc4db06769789da36932ee2e17e589829b5ac348ca6a86855ace4a08f27512434f15f9ed8a18a11f25569ed4a2d4d108f8094b68cd460c3423c60a1b2fa58a50c2428dac19dc9536f7)
(br 152
(k 6 9 0x9d88f43a2451b1451842c3d0ed1057439152d67a2754645c3b8fa494e230a8d8a454454f244bf5a2af1561c47d2b9470b5a166e43e8e575f8506df1b08195e769790343e8e8f0715aaad0e9b)
(k 7 12 0xa5c5c6891786c8c8bc6c1ee3e10e51d8e2efb15a6887d0e23f512c51128c90f46cf19eacd0e345624952d08962bf446d123ec7e9cd1b3c55a7908f448fb6293d4b5a28708923d8a12d30892964a29f4f2731f68f3c55a2741f6867325a4e9ec314e68f68bdd4b3b))))))
(br 85
(br 104
(br 107
(k 5 9 0x11d3c91b3d27a1e6621e62a4bcbc4bab487a5e8d897899ed010978988a9e443a5e5efd)
(k 7 12 0x2867956a5c474754ba4e0ea5a9dc2b4ea97898454759c9fcb50ea56a5d629b08b9367b454fe22a794791523d4623e9aaaaad15b154bae46094626d5a26f2f28d1e28d1d2b52ea50794787923a5dc4cf614a4ec754624c9ca5d62af0c584913425fa0a19ec8f3abf42d51f038e860964c522aaca3e1e1ecacc9cb90a391c760287))
(br 90
(k 6 9 0x87a028e94a8f10a6088f1ef0f4490d43c49e1a2cc8f7bc74e224a9889e9c63a8709da3e3af780a6c12f38a1d364488ea2a98c048aa6271262405312633da093d3dea64353197a251ed7)
(br 132
(br 98
(k 6 10 0x3dab48730a941068221cc2851ee30a344d489cb45d9af3d3d93d4782c6d7adc4c6bbdc3da1e823dea60ba39ab4bb10a4ad434bb5e5e89)
(br 86
(k 6 10 0x5154d28247e8a44ca1966a5968a30e64d9ae1e4bf2f8ad841cc26dee8f29ad70f2b39a92d0b33cc754a1e62b3d12225d4a2949126e3e112a512f3ded2914784b9e4b125ef7598911434b9e5af25)
(k 7 10 0x28313176455af2f10a488858787b21443c3d660e67b454856bcf44790f3d89b11e60a8e914acbb97c943a91d35cca28d434ac6bcf432cc66a4ad0f262d72871d27a8e9bd0a0af2b43d1d5282cc7451cac23c859eb5e2ab9)))
(br 139
(k 7 11 0x24a25d0a911223de1ea50809eca35787b52b142ce263dc59c4c4bdee9752ab497859cd515588ad244f624435a622358b6f0f60f27b1dc87469634708d62bdca6b925e468b31dc628a54394c979626f42891234935685366a21aafa2843c062a21d8a8d1722951256a44f6d7)
(br 146
(br 55
(k 6 9 0x1671d1ee11d47bde4e89a442258a25e8ebdd5aa524e22456a3b0d8990e5892f2c456922529ec4790d3dc75ee9b20229a25aad52cec26c913dc8deed7)
(k 7 11 0x3da44a544acc42912c50f78e8894346bbde5e25e852958251c8195f1c5ef1d1ef0f246d70aca3b234394b48d3b7bc04f69b0f70ae9edef1d1ee96c4d3625cc707f8e93b49d2d97bdd4a12ef76bab496a1e11e9b2b42b95a91043a6e4612239ab4871228f9dc7415a9715a9191856a5c8f9db5dee53))
(k 6 10 0x26c3a90ad713652898a029ea14529edae890a38085288f42c75eeb90a531e762c4b39388fa4ea3136b18e85b14ab3899136bab44291e5188523cae2267bcecf6c5))))))
(br 139
(br 61
(br 107
(k 5 7 0x4bd132c4a526a929195292946d32b3099296a61f68dc54f22e50d264a58990d45562af)
(br 87
(k 7 11 0x8ab449ab1487c950d13989a9647c58a26bb52c469724ed1f3a5315a3c58a5f83c57e91295662ed014b51543e621773d344b9176c51439aa2aad848fd3c417e9162ce4869e2ad15a44aee267f1579da9649e4a52c6444d5a6898a2ce1a49498c4d234ee8e1a28cbf489a7a8fc367345)
(k 7 12 0x2a2a58ada2c344ea1b2514b86a8a97b141f5662ccc50b3869f6720f1a3afc515ee789194345fb1672b3488b328c971464b8c515c94a1a789fd669156856966915dc4c225666898a2445f92e599cd5b090969e2bb6287f2ed0f598a3112b31e29756a94488854555a5490f1e29d59898a4e89ce5015193b14d9dab48ac052eb9)))
(br 73
(k 7 11 0x91ab4c50a36898a1f48a9cd5b091a256846b14ad5187f46456d1456d04455455694538a357e22a712725db4562af12f958a31772f6287dbdc8d9f65dcbd5aa51ee5f85197e589fd1926a17e2b2f9588920256c54a58d9454c417eada2c55f6b9052a64ad9e8ad2965e45562d7)
(k 7 10 0x109244425322b522182996b889906ad52aec8d93da9a5e162b94e8d74cacc44d2b1eefb5685cbed66294b935856a4456a95769710d0ad8698af1899312b4c548862cacad5292b25642922452369a8f18aac572a328697a0e2e672808bf2bc80a8eb316e763049ea630f04ca257e59c044cb5e362ccf743c98c040a699599474735df687)))
(br 73
(br 151
(br 107
(k 6 11 0x514c72b4b93147d091a6def2503595a4dc95ee9905c98b5b4555b090ad10a568f6b94b976d114a4b8972942b52f0914afdab8bb2a42b52efd9f8a51722b4da2b49fb45254ca5deefb)
(br 77
(k 7 11 0x10927213ad11a2b9bc9ac839ee439f4959253463a1733924a5ac750e27a4fe4b3b7ba3c41d6a40c4fe76f79283e91ef7569722d48abf49dbdda35523a5ac3421d4afb1258e89920ebf31d225d828ad4c72362d672872c4cf31)
(k 7 11 0xd11315550d4964e21a92c9d5a24f250d6993ed8a9105d9f5a22458a41c479f43ed2e2fe2a7356c24a08fa22612244bb4c9f62772b11e8dc75a228d1b1ec3de76fb2ed5aa50519d4912b4fa26283a442942fc567a83c748acac83a2aad8485f4ec4bcac2f99c839d41ed2ead6883f65656a5ca3a1df6b9)))
(br 145
(br 104
(k 6 11 0x8126f1b15b45a089741cf658abc439eea504ed0afdaa87b962ada29458aae44da7a13a5c97d46454652d5622744ba644b9ec19572a35fc7440e7a24a7b5887b26deed7)
(k 7 13 0x224ad0f651b14528851eea58e851c062a28d8ab9162294f6568f123695ae5467d15a18e7b2c55e2fc819eead8e8589edae26221daf531ee7b17e4dcc7275ef1d04e9eccab14dc942fc40e4a9b98852b14ad0fa98a6e822bc98a6cf626cad58832c0525021cbfaa9960292a6c58ab431c655197ec58e840e828e8f73d24af703d9964ab16ba640fb1d4c48ec3498a6536b5))
(br 157
(br 88
(k 6 8 0x19c6b9a2569b45f8836887d8fb32a1572434d710ab956a5c848ca2e47d428bf26c6bab4b93466a35c4d90d31c656bc0e4a7b)
(k 7 11 0x14ab90fa4491e87b5c529a246d1214a674d91e12544a64404d7448d768a3e8228647a8226e3b03089294ce26cfb47c3c2d51226d4b1b9ea1c2642bab512264ad4b84258eaf09fa464e4bab4f6bf24a495122b52e3ec35e5a35e4b411724253d4955b1d5284967e26cd7a6ab4495125355a68a94f6f7))
(k 6 10 0x57c3cac9ef270d758aec162d75d898a7a5ac74f726a8a96ab14dc0c6b89b35d621e28aabd275192515e5ca8c890f124b1557a13075fcac43e622fc7317e58a6c87848f72c5aefb))))
(br 67
(br 157
(br 77
(br 90
(k 6 7 0x3ec8edac6bcbc9d2031b07d308e225e7d60c3487931a3892d052f7b901112750dad721e1c5af312b85992f40c43989c63a8f)
(k 7 10 0xfb2025c8f77d9a275212434f77d83f92e7568d14424a39eefb3284ea3c5ca12689eceb350f13e9a2346721f6b97ba1a850fb9693746c2a65a89988fb8c8a0a5b093ed720f647cb5a2a50c74250d8e87b23d2d6b886c9e0249d1d2c68e404868a547c743295225e6552b5def25))
(k 7 11 0x2a47d8653da94132a5628832c5a221572224831726bd6c809aef77d832b142949d41b4435da22946bb44fab93da5c09aa24ea32d6df649444c24fb62829a642e6028789d419ec939f68f68abc2d5124b862c24fb2b61f66558a5c58a64929f6a93dafc24a80a664e16299a390901e67ab0d1e12a523a6ba02ad9293c68e993d891404b1a0287d6c43c8199d4a58d1df6b3))
(br 151
(br 107
(k 6 8 0x1ec9ec6d32b318a5ca1a688adae4f61ac1ecfa5cbddf6971259b98e869098d8851ee9721a7baa5f69b)
(k 7 11 0x344869722d45f98a6c21b5b89972113929a2314d128e127b1465283da9566fb2127da32455a24264a9ba39d428e7b929f61c4895f90905fa1475aabed722650946c92a127b0b94b93d599125fbed8a9104bb46a6868c72e48f21ab3132bf0a5454755c91ed156cf627ab32fe3621ab525b092062e49d9196a207553ab44819237bc95371d))
(br 77
(k 6 9 0xb916b31172869a2929d42c541496630f21a2d52598c043d9252d41ee4b59a98c7a092543562d71465c885204f13e84098e32c053227480a62654356a146b9275a226e650ca2a4b2c70ca2ca764b1d)
(k 7 11 0x5f8fa4750125ad7315322cc2763abf5a852abc5c9628ea5da213292a445cc06966b101475666b91d6288eacc4cb5d6a2cc5f9ae7d0a5599ae89146b9132c5a0c6c7885192e56e0e5f96478925721666bc046bb153220281a1f3128f1318f1d16663b5e4a1cc9d11d404d74b90151ae5a27b))))
(br 61
(br 151
(br 107
(k 6 9 0x84aeca515a1f6a53157231cb91252e929435eead22a5c2aa92ced2318ea57b9629b086c9522495364c4ad49532b3)
(br 77
(k 7 9 0x264d10fb4645fb4484c968e7528a2e66a2e50daa92324f0d3dc849ef4792a44514c71ef0d928752746713a9768c742b9258392e1e286a5c84b1d4621b5910d3aa5d62344fb28b0925247a1a63c95eead)
(k 7 13 0xb3479794bab444d4624e83aed1e1531d2ecad4b9f421b2744d464650d2262fe4f2559884d153527641e2651cf793c955a05e676f756a5c35aec3590949deeb318ea30b4ab73b56886c9d135193b44c86c9d66bf62a4425d8a3451e0c74a45e676f122a5c7898ea356897132359124bb15762269dc9444c24939277ba3d66a52124749d59884c9d4649d3b0d18e9224ed5b792752eb9)))
(br 104
(k 6 9 0xb914a13b7744c56ced722c4a2bddae971723b90157c4ec752e7b8b16ba6c26c4d9324e9de8e2760e18a2768afd4b9aeaf)
(k 7 10 0x2fcaf25c35c8d5794635d363f1365f8f157d1c14ac52e4ad4b8ad31421602b9518ad2e435e031521e569aea54d9bc988af22a63a6cd78083c6267ba9463a4f155682269756a949115ad762a644ed1348856a5c7bacd4a15a5fb1d47578990f756a5dae25a87c1cc7162d721f472520b31d35d8e4ebdd3725)))
(k 7 12 0x9d264899ee588d71726b9e47ec4c5cac656244a535cb935a5c315e2494ad11a93a3ac548848b14ad5291b1ee6b10a1ad2ed15ca8c5f92751907304ad1023aa8c5c9168214644d5a9712d92947a2c1d273dc7bb5e5e1a345454989ae86ad51a35c9920f1320ebf1e2f724e49e0e2e68e3c5ee92a8e3a3f425da3451a31521ab50914ec95629b)))))))
(br 93
(br 137
(br 85
(br 56
(k 5 6 0x25ad725a689f6af096bedaf3f22e5396a12f44b5df731)
(br 45
(k 6 9 0x15a6898b092bc35e5a3455e11e4bdaf2d316128915a5792f12f96c25af3f11225d2231484a3d5e11d96a32505128f25a7b6bcc4539a2c1)
(k 7 13 0x89254d108ca835781a121573dc5cabd7e5b31304344c54b8c5638851ed4e2127b6bcfc2465e09abf462cb62f4147496cbd1224aad2bc5052d84b5e7e24492b5c24a8e9b46f175128f0952fa8c689194b462d0512b798848ab4d160825b259fab44a98a56d045ba5a8c92a6293f56d5b2f18a1126156c754b63)))
(br 91
(k 6 10 0xc718b0d18f632526387d0fa52a9cd1113258188d25ca57ec642947d112d712ed1409451c51e4c519346360e32d86ad420e4bd14a556841e2e912958af1)
(br 73
(k 7 11 0x18a8131c5687d978ad2bc7d8bc3411eb33e9074a9a286ad41f4d12b92e638d16b917345fa23d170b1c5e8a7d344b583c643152e4fdae21ad73f459c268e0b3868b34783891f53b7cb62efb21a12e752955a41c8bacc3ca952a3ec83c5d8af1)
(k 7 11 0x10d46441c972955a0fa976284bb14a553bc45690d3e94a13d47a24d125b0d5aa324d423d124b8a35994b2d7d8b315aa5788568fa102c557c344086bd14a57ec64968fd5163215e528af2965b25e0f2d6282565ab386bc4f717))))
(br 125
(br 107
(k 6 9 0x4251aa993746c87a342b48f9bd4e7aab08dd4c2a68f87a4e7b1722a286a9c3d1b0e26889356c55560ab41927158bac44b51b10a38cfd564b4478c584cfd272f)
(k 7 12 0x12f0734f9569506746d3eb3046e5f370e658d1d3e9b08d4a9624dc234235827324d2a1e567174f846aa638a5468ac556af059a3d2a518b317d6226c7725e5e2cc59c9410b3d47a24a9a5e4790f54d2f398790be8f16a73928598c1a995c2fa3c469ce7a950972ccae39b142244ab06a626c609ce8e4bb453e4dc568952a6a5b191b3995f3d11a4fa8c569a2b10c5528be39cbd5709))
(br 129
(k 7 11 0x47cc468a4b370569e61e2cc92cf63278856aac55d652f939372b612910995a98e11eb55884de362c51eb53c53e21b1d4c56e9b12e3c98e789562d4f118a56aad4613b3cc3c2de36b515a6288c931a0ced4eab9e8ad12a44a9c4255b3711b137373e912b53c65ea512a494346769aa4b1958847ad56ed7)
(br 141
(br 85
(k 7 11 0xa74de629510f9ea3ead0892566ed126ec522e4dc9bab6129108ba12a3568c729d2a08ea5e899bc24a762a9427a892c49568abca990945cd13d9152a68c84288539a248ba56834d107379e9155890916a1224ac543698a89b19ce5ed7)
(k 7 10 0x869f4a71aed11a24f4a35ba0c8b860a7c6bc5d1a24c8ba0d6234421512529673d3cc3c5994a4363af105bcbc5bcf5124c4fa13e5bc54a5912736888a893a55669f084d2ea651add360b79ea245b8b351c054a224832cc1124511363418f297addaeb5))
(br 120
(k 3 4 0x9527ac52942c55b1d)
(br 85
(k 7 12 0x11d2544767e6089528e5a31493c5ca77ea942558a254b168abc8b94e68b5c6898a28e5a27a4f52a5693d2947362d044a9472db181ee5a2bc3db5e7a43c3d946a9cb662952863993d4bca0ac5aead1124a95e6bb441ed2a51b14b611aa312e8f2b4d10975684796f3d44b5c25ca51ce5e51b166f09)
(k 7 10 0x62d4c5ba3c5bb1c4a91d518b115e95295fb190c7a091a11a9310935cf7538b8478e68d4f89545c6badc9f24a52d4cf212257c5c849ae9358c3c2c4a34794a22423d264fa549688acde7a4d8a5c545ba24e6d184844addaeb5)))))))
(br 89
(br 125
(br 79
(k 7 12 0x2b4fb098fa5c47c8ca9ce626c8a9e2b90a7a9c24cf1b12e0f26725d26539091469793b4249aae4f267a3c0c13b3d3389d23d1b988a714e7319c975c88f8c5539cc47e760b59ea56a66725e130f22e8d87b0f278c6d263c415a79a29e25cc5427aac99ea70f2b29ec6c3d88725ea68bd2e3eaf094a468fc64f228d2e2361ee3f531e21e47d39c8d5e4949692da9cdc1467b1f12e338be2b4e64dcbe12f7)
(br 151
(k 6 10 0x8710ef70679888786c0c3dd563dc2e6ab032067baad0e5f8934b449c0c2fbdd2e91042c6c1f49f03206978988da066714681a1c1950ef70a5a1c7362a5e12ad14b1574da5ca5aaf0310e4dc6e6301)
(br 88
(k 6 11 0x25c51843ab4aa87b21c8f9a8bf92a45ee24448ab52f131221f662929150ca55c955b091ee22a87519171ee51a1c8a92324eaa97488952775529f354561eb9)
(br 61
(k 7 10 0x47d1729c6714e21ca79fa2ea3226212564f233d1d0e4054f0317e172849cd4e19c3c972849cd0f0f08f91953d2d0e29e4646c4994f0f8babc2a6ad919354941e5199aa4a10eab246bfaaa4452d222ad0e4795ead8987325a92d1e12f7)
(br 160
(k 7 14 0xa340d1b14a28d7317080abe9687848d14f12e5537b9318d8a314e08319546a7b1abd031462468af715e539ef1b9194b1e30f40caf2c687a06672068f9da1c2b50155d5e2e4f10b753878f1246857b842bdd570f75c99c8f8188710e7ba26850758aabe369310a488e610e8510a48a3dee1228f2b52eab)
(k 7 11 0x10f5389b2e52e6f0970b94a99e1e44caf7b8af8da4c9f96312d398ca47de2ad57839a125c99e1e1725328a8499dee10d4652256d152d4f5318da1c8985cc5e9624d170f1b1a9649a2ead57a364b42b6268da4c4392e47aadee57))))))
(br 141
(br 90
(br 79
(k 6 9 0x35ca507957873214796b87935c9b98a12950ce7b94643415e7a5fcc5193c9f42ae7a5f94f23e7bcf5195791f23af74d90d405193ddae71)
(k 7 11 0x14a6b9bc4d95e9327a808d71af452033186a1c4188aa96022adae5721e225ae22640e7a4ab5d0f98a3249c939af1580d044d8ce1f48acc493a5aa5808a510e9526c996bcbc4ee6e2ae1e35cf7919239893b13657a4ca8c8c4d9aeab8687106baadee1334143a24519ee9b2fe031d))
(br 85
(k 7 14 0x1ae8523e731825690e5c94a7f080a163a27c1419ea9e4f5ef1d4994180a157248cf743c4f5128328301528f743d192864bcf780d05aea72025690f2b48aa83015288514e4f9cc789fd72057488a74a9cdaf170ad35c6bac43143cab4fe9f27b1d9b855e7b1d27a8e91d5c98a5844ec75439655a7f1ae47442b5e7a4a842c75724758a56d1f569ce824c4a9a2e0873fc5d0a12a3cd4d1739cf61f09)
(br 95
(k 7 11 0x21c9f24cb73dc578af8e9224c4c5ad8af499ee18a9108533a6caf1223163a57a1c8e93ef7b5a6424e6e465154064e474af22a80c9d0e08c9f64e9f7b88710a9b0f73ea456f41151869158094124c8095c98a1e809ed5f1721e43e621e4655855a43c9dc758b09)
(k 7 11 0x13d869f435cca35d0a44c81cf54aa7061578e62029ec5c9ec252a588f71ae5895b35e7a7ba1445d7227b0927b179ad2cf30f09b2461a2bd5a5391d244569fc474de54cb14750f2327a247274deb64f54e9f0a52e54eb7a793b2464f6765bab43e922c51238795547c37cf6762146f5bae68215ec529eb0ae42449f2b55e5cc362ef1))))
(br 129
(br 85
(k 7 11 0x21c972dc8e8ad2dd4a793044d9134894a137238ebdc214b723e3a1fc9d3053647541529bc0b2858e879049d3d3d8ea02855c90f13d4489d2cc750152a9c23c0e260cc6032f27d360f780cbd4a21c439e44d90ef70809c50e194f22949b7ba3e3ab528e16f312634727b1da083dd3e56cbc989725698a8ad1e6f09)
(br 61
(k 6 8 0xce609f46b94aa722a09dae54e79496530f25214eb99190f09b86d65133de4e29cad14e4ee9f0d46421e8e5b92353cf491bde3af1)
(br 77
(k 7 10 0x20e97cec23b5b3de82b712f2c51d929412c486c74de3dd6f2323a2dc3fa124ea4e5e2dc5b99c5ba75099d85893e67274f724a86c7646bf23a0ca49ac42fcce9f27a5fc76760de9527c5196e4294b1d91bc42763a0f191c742770d80cbd0e424f72643de3a1d65e8f498c13dd3eb5)
(br 157
(br 53
(k 6 11 0x4ec1cd7122539ae2d448afc9e21a78c74b14bc315226ba652e464f133a4c2d4f121a1225cb56088ca0c8ebc44cafcce8713a4253246486ad582464bf3c4ce9f)
(k 7 11 0x10192ab625ca29e33d2fe3a3c46725d628724a27af12fe3ab710f19cf21e56a19c1e4b59e97e73ada7c5a97e478795b8899633f11d3e9322e56e794252e0794267a195629723af133a4c2d5193c5090b14b9e2275095fa448494eb90f246562d749884a44d72e53e35c53ae41e52684afd6e5b))
(k 5 8 0x84add2313e5f8b90d7588d72e53e3dc5317e7899ca38ed6e466b)))))
(br 137
(br 123
(k 7 11 0x1232dc4396f4b0855f8b116a78c764623abf5ba6c2645161b1756a3a26c7d10a4cc742655e28c853eab478873265259188528a733c492d2c8c9194f56da5ce62e0e67d0e6789856e915f9ec35e8254cd7968529fc15b1d928fc529227b125488489ed5a8eadcc2126969643db5d4e12647c756aab)
(br 147
(k 7 9 0x23278ac496a325acbc5690728f412aab191d2c1325ac36469b0a757845d5b0d7890928c48a127f28eaf5f9ec4d94a5c9064252229496c255a244d712d84ab52e5044298256ab72f0c25392d849ece6ab)
(k 7 12 0x2dc479193c51d5b9070fa5c87d2e63ab73588f2dcec495095ba6c2b9e27e856cb612ab0fd41e722dc4c96e574890947d5a1fb392b647956ada08ad425634b11d5b8b93c445cde4396f531e2b1a589716a8723a5f9e2b74d884afc5b8b7abbc4f6a304bcb4f14990e15af12b88bc2491a2efd1172c32356bc6820d64dc8c43bc63a20e2734b8bafc5690751eaa2b54a29d1762bc4f6af)))
(br 123
(k 7 10 0x26d411e25aa7c62a4a315e27b22e78956b92aa2fcb52ae0226cbf2adfb271254b96a28a568f72555b5c4c96a3c53e25c8cbc56e3c4f649416f4592a5cf11e2b54d85463258e7a852dc2d6afd150a28aad2dd2e0e671186bb2524a80ad5571d)
(br 135
(k 6 8 0x1ec35e0292a6c9e8fd98a4b290b12750a5b8a5a9d073cae407da794eb90f28a96b1d9ebc41fe82928a52e54e4f89e9e4bf8e8b949562ab)
(br 147
(k 7 11 0x264b529d1d1198b8c517f314c88e93eb917252c654efd0a7aa8c52fc53aac55ad65a2e4409721ed57418a85acbc5aa8c4c96abf8ec04aa89b52e8a51555428bf25e6b9518e994950bf48b15322b2a59ec628b92bd45a5a7c35e8ab18b832d6d3b2c52f2034b172ab53843d2c6bcbc19cc14da7c9789b51c756b0d)
(k 7 10 0x10135c3396e214ad1258fadd362dd571d0b75cd2c102974d9721372d13e808b70fe3ea7de2b9a5a8c3c4a3a0a3a2fcf13d8b53c427c87788f133a0f3b12a51a6ec60809ad0e78d041ad2e5a90778a7c45d075f89db1545789ee96af))))))))
(br 85
(br 107
(br 141
(k 7 12 0xa694a7da14b510ac71a2af063a1e7a588952c4c74323e2158e830879f8b70fb42b1e6221d4b1316a9e85691a891ed2a21535314b52b6214b7b1cc480a1315978b70875b8b52b45a9a2879f671ad842cf4f7a6a2498885254f7a69eea67304ac5c0dd0afb1124aad4d13995e162af3584748ecbd0a730f24050ac75388502a3558ec050aa73ec80ad5ef23)
(br 137
(k 7 9 0x4c523212539ec2d8afd8c57e125b15a7ea12879fa5c3982d51a733888f1ec7ea133f2d868bf6c6af1317d844a82fd3ed0a2249721d2356b1c47e821ee5a23a8758c4793b3d96e7e12629c744963aad0a78e8ad3165a16c73929ee46f7)
(br 125
(k 7 11 0x4b4f7231266284324d0f2f162a98848f343085236863dc5c4b8a6cf4f75339c3cb18f61c52a43ca1ac691c5562af0735690a0e691ab682214ad46839a54399c4873d87b15b0912a56c5562c70a98a90e2859790c97a5d26089adcbce625e9725e7312fa2a144b48649545399ee46f7)
(k 7 11 0x2026894e7b162af00e2433dcb64a4b54ec70a73d8b55891d16a68cb50d97c9c0732154e953dc3c4bd4e5a822602b50b5a4e7a8c8534be02a78e85323a4767ea2cbe4a25c8ea147304b94e3a97c955a10a214b656ce6a70afad7454ed2e4050a39c94f6f7))))
(br 91
(br 137
(k 7 13 0x14a62cb49aa4b032128c8f792a1a5f8f72bca54258a15e7bc5c96c25723f503689d45066281884a34a5519093158e3442258a68d048d57a0c84849c0ca0bde4a2067ba257e1ef17425729128268a061cdee21d23639093dc7bd8d2ead0c729c1267557b45fa1a35b8d8d10ad9fa9c499463454198d1e06224b931439a9cb514e26c895a93b17f5f92cfc5396a5756392c8def1d)
(br 129
(k 7 12 0xa714e7910192bdc1642ca1d4e40444d0429cb580cbc29d0a29d3abf4dcc448e76989a2b909b7b897818537419d8592fcc50de9b91bde4a21a89112f75a93b1cc4edeea52769189d5fa6c4187156839a943de02a19ec4c51952a74b287538218aab52fca3059439e5a31d286928bf988a0cc448a5715475724ad1d68829cf25fd0d5a4dd8b09)
(br 145
(k 7 12 0x11b43c494d157d1429e37310439ef3b5291b43d722e4c5112d157d046385ac06361a2a31a2973dd732f18e8da1e5790f2bcf71eea7345728d08762887569721ad1f4d8c514ad11a2b951828dfad15798e29c4da1ab509357b463647d3d2fe1e314b91229b23229602629192b41ccb30142a9c0638fc0536b514e569221648f8b2ad12ec54395e18c9d94cbd901b19ac318af93d2654442d7602594dc95ef1d)
(k 7 11 0x9b07b51ae47b856cbc3c9e31d0898e87b5c880a1d4b4139a9c2b4e6518a55787328d73171120e701529013dd36b50e65195ed117e4ad1d13139c3e7a0e70f4748ec55724750f6888ed0d1f23f1556830abc8ea8c28a82184d1469cd8b09))))
(br 99
(br 125
(br 88
(k 4 6 0x95212ad09a86d92c4d5a9112aaf)
(br 70
(k 6 9 0x891c6b287254428f6bf091afcc53d8c551abca392221d5b1313d3d87328d2a28d8a4d4c54555b09)
(k 7 11 0x9b11b5f844a6c91113318988952a144d912c108aa1c968f33d3de1208992a373f89ab457856a2451a554a22685226ad4d8a32b50e23646e631330412e8aa1e1210f3f89ab4af4108781896cf48dafea614748d0e9b10e950f7449034a98a56ced4a11248d22bf276c55793d21e48a54c5092a5b532073b43ab6127b)))
(br 132
(k 5 8 0x40c25b13989134be4ac111a3da5414aa78192d89a3ead14a4a87b2b51a1133992d52ab512c5)
(k 7 11 0x44a4489a54aaab4146f789b1443c9dbdcf65882258a0a691568ad0b27b4dbde3a4b44896248e3af78987ba4456a945289b609132471d7b98607251234aa5e48c44a1ac1182ad8992540417e894050a4ad04496032f98844c91bdcb22fc91bdd12852b63a1ec232f742c74608f70f23646dee246f74c4f60b32f60c04476460da8e964c581844c752f89ab54aa7)))
(br 61
(k 7 11 0x9b2448b922af20c7ba2e26cb9538a76890934484a9e86731225c8d157a8c2e5091e284aa70f3dce62442e61e48d4d5e2aeb9122af51bec0e6a721e364c51d878518e66f1724d98a21b1d314e6a793829d258ea6dee1a3471153151a48c5c8a98a929f668a1c6289192bdd5f230a79382b54f1b3f8b922e9151917117469229f95c7d8616292287578af23a9b1f692a45ef13)
(br 81
(k 5 8 0x24eb92bc2b522245033ed722355e2b4b92be465122e8188d4762627c57a3468c76465f)
(br 86
(k 5 7 0x7d98a89109224fe8723629e067b85744915224feb92a697a3a49c37c74f79190310939bee2a91)
(k 7 10 0x11d44d313144c512a70b9475133f8b1155316471d57b4421e7398a264c48d2c55efb0f70e6a74d840636911013ee369b1f629e0645ca747636b923681c262a2372b43d2f47445cfb8d94128681cde127ba4415e8246c53c0e5e424a78eae44c6123ddf611d3f91b4191b24e8dcbce6512061ce365753a6d1285)))))))
(br 125
(br 107
(br 73
(k 7 15 0x10a54d4c5896c3c9cc2269da46a727c5ca1a4fac50a4fd5227cf24244f9e4e62544f4f291a9ccf0312548e06246852a48614ea6a46852d896a8b2339bdc87a0640d625345b7b8f79182b66ef74f836932f797a5c1cd153c8919cd154a82dcfe2643c91c556203da5cb73b25aa2c8deeaf)
(k 7 10 0xb12bc8d858b1d1b159b3963033d858c3e2e40d0f43a9c2a76f2be361239e9ce069f21e7b85aa3c6707b92bde069782dec14ad4c39c0c09539c6ea6af13b81bdd3e29caf31c3386521c25d4e952c4f70307b338e6578874fd2f53c6c3298e3989f073a2cbc3998e7b92bde469b))
(br 99
(k 7 10 0x11e3dd592a4f703054a06893391e12b0f40cf6830a52e54608d56abca3a8246a6c568c52b4b9a088aae562a34392d14f51c0d1b09d25d36538953de76a51315163e15b45539eeaf0974a91b5f881d1d3128f4551ae4f723)
(br 81
(k 6 9 0x5c8235ef132e6466f15e455724ae2e2e68e2bd1a17c849729797a4c4fe262e51b12d51626f7918af22a4b6ae8dae62e2371312256c24ab8979fae65e7b0f751ce63dc4aa5d729f)
(k 7 12 0x1032064bcbc879ee112a73de069f15e29e068d87b7bc8c48c53a250a4550944d5a3d842a2a78ae44c5155ca1215a5727684a9cf67387825e5b42a6c979cc878185ca2439973237b81e33f43ab468a4a5687362a5f09115878f15690324697dd497bc50ab94b8b122b1720254e1e8da642e4ea454e246ce6ad057aba1e2b50143d4e7b8f79188dc049aa2b0f8b9ed5e93))))
(br 129
(br 91
(br 77
(br 95
(k 6 8 0x11d1a35524a12f4546e3a7d16a92c344b95b29d0a1945ac3468ae67e22a214b544d06361729f84832a25090cb252d53b31)
(k 7 11 0x182730fa973c48ead41f52e435e25a93c8ea4652c8ec8d2e1419ea331d435e227d010e28690d46cfb1d5abdc638d10899eab30f1ae3e885a09a323468ad2e50d7882e63ad10fa86bdd2e1f44bc344351a97cc42db5c4351b2766230c756a8708d988f71a28d8e83ec4c3a9a253cc44e94e48def1d8c91d435e2101988718ec348e9f56aa3))
(k 7 13 0x78c4c418d11f4b92752e2a4c73c484972425a29710968ad50e48d0f23ad11a243d4eb935cf215a5cc8dee244731ee474f284a5c4b8991f522345728496d7f3b10944c53ae4d73c9134242f8d1424e61f52eb95fcac898f15c87d2457e225135a8b9688d12fe131b08dc74fa04de56933ec24488fb135f8d108d39c258a212730f13da1d4e1267bb450921223a936894ebf3c572a3))
(br 107
(k 7 9 0x4ac5893d44d0619c44ea27b4bcec4a8529e67a09753cd5630f18e2c4f70f32b2986b31cce0e6793dc971ee9f09ea9cf27b8651c4952e562c73dc8c12f3b4387b24ac125d627b89ea1e1e1825b43d1b2362558223dee9f5a8b13dca08f78e865588952c51a671413451a2c4950993fa1cf75ac6c588872a29521ab13dd2e2548aac4f7469ee469b)
(br 95
(br 73
(br 77
(k 6 9 0x3444ec9410644c356a9923605727e368913a475ee84c1e761ef07087a093e31d418ec6e464c4870b59f8ff0711548ce6a731e5e85)
(k 7 11 0x12723a0978ea8d73230d129d720e70914e424beb92625560f1397cac438910e72f4490d08943c74539a2b991c6c688919282dc748321c912568ec241654eb9428a725c4b21e808891e286a5e3a872453221cb90fa849095ca143dde21f572911cc5c8b91f5ee1ccc584a5d5b3b))
(k 7 11 0x35a371d1ee24b234ea121ee359f5729f14633892a760e4754e7b93146c92a1a3393a84c1c8d941234b13393113b070b521c6e3b2310a2e48acc4ce4f525435554c63a29c6b10a4cc34a7aa73180cbd0e16a710fa5a92299262a892721a98a469da9e368490d225237ba153e9b))
(k 6 10 0x539ec53c8c21a92a9c2354e953de4648c831e2994250e9b12243c953154a13b0b262cae460a54d5559d9e61ea75c848d0f53a3453bc53693))))
(br 81
(br 141
(br 91
(k 7 10 0xa795ec521a45602406829b3441ee5cd3cfa539a31901ee3aa745d72f123a434a0a5e8ec05362131511a3eb044090aa568ad45c8b9424398a0cc53723288869a2346629b1a2538d14d88ed14850fb15a7ae51322a62c24f6bf)
(k 6 10 0x53c8c489722e52649d3e109399018ba4c848935ca7c5c95e8e89b0f74dc74de2e53f232885cc9c31d723dd5e27e4e1f499202a73463b2318e2d8a7344e32f17210da2ce50157c5cf6bf))
(br 91
(k 7 11 0x11a831e29183e9a2b94bc7416b2d848b9315fb2b0fa6397217efd21b2da992d2d49fafcf19783ec64d116a91c351a464adcb4f114a5f92e2e646f78ea6c869a26297214e5c865629a2fd3de4614e68bf468936f78c824572fd4243447d316b6f75f90d09cc5ca7a5b15e27b)
(k 6 11 0x78a4c1724a8f162a4e561ef254dc8c41c41cf74dc8cde3149fc8c3acc496a3a92c1d260f12f8eb2d25b253f456a8f0912791c341645163a929f4c591bdcf6bf)))
(br 91
(k 7 9 0x41ad44be62bf11a78886c8c835aabc435e2c72c64b475474d6434f114568bf6b63c63e9725a8c8915f9e225c58d2e1f57e91a091912f0d21a9112e91ab51a3c4b525a3e8f19da5c3ea1abf0591f41f52e5ac7e8a78c8e3af7)
(k 6 9 0x20d4f193c4468f12360e3c65e11a9943c8c41c8512a215727b5381ee46f70af3deaa3de4b073e9070a76390e8518e99212123095c90939a367b9892312d98a469914e4b9ee439ee1abf)))))))))
(br 105
(br 126
(br 107
(br 89
(k 6 10 0x1bc9f13e184f67f4bc122b93dc4c4f9322e54a870de1826faca5e56501182ad4f8a5dcca8d3c56c944b539a9d84b9404f640455ab68295)
(k 7 10 0xa592f42a7cac879a5837a6a4f97880a834b4bd0aab1726898a11aab0f29fa58b93145db465e2022747368a7ca19a2ab4a9ec578809725055a8d2b250e82955595912a2555b4111a4ac044a855d04f2d14fc544643da06c227c5690aab12abba88ab11240956c52541bd56ada0a942554a073a2ab2529e4870f64e947237352375939a553ec1))
(br 92
(br 85
(k 6 9 0x2142fa8c7b9a258c3c2769ad2cf74291d51c044aa6a50c2fc7d0da289aa2443a8a4ac65669110a4a91d5662a454a53f858a4c29535b487b91a2b1f26e2554522c352ead)
(br 73
(k 6 10 0x8ea026b10f5f95e404f1184bf43129515ee17e5e12e52bdd2f3598b2b15a808853c6a22c61f1b0c20ca97688892b61a62cec5289acbcad4052e5162afb)
(k 7 9 0x11b15afb13a389ac4a9014bacc8091f316568d9f6a309129495598a312a48ace3643c2366b017d8b34e51d2b28ea669ca6b0135a1c27448a1e80a55661fd4f20287296a7a028e97d461e2915784952d4f44c56ceca89132c6771d26a26a959dc052e7b)))
(br 87
(br 104
(k 6 9 0x565095143a90925d2a1a5394758b4d1261ec932c8409ec78a4cd623a9325a9c9ed8b070a62ae262566b0aca267b9cb1428d563dc7e8b2307dcd451a06ce28e3b15)
(k 7 12 0x2765dc3519404fb44c3ee3280a8c7d8993ed263ed19435013dafc868a5788971e2869f6935f89f3c49351ab4598d6406367d8229f741234b1498388eebb202730e64ba747d92329480a32b39dbc53e11a5894c47cb129c8d1514a8aa8d56952824ed2b7891b3c57e17e91504f1a982293322a78c6ca3c8ca7593b88aa574544df6157394543d8fb13f2ba2bc546c5))
(br 82
(k 7 12 0x5044089f43cbb44c64182899ccaba083da044f976c13c63295156598b323e59aaea22ec4b89528d3f433ec1ecc2254a34facc3f966aba083d829c7d569712a256769f6085992f1378ab44b529206c225cbb1135da06a227cbb25c8a9764ad2e8112b5189756aae825843dc4de2c5)
(br 132
(k 7 9 0x5695c812ac4b94617d270713e2b902254ad55acc25c86b052a2555626a95055bde6a25c9f4ab055a12e4c9bc811ee27e1a2fe033510d406b24066a95599cc8696227ca31ac35aada20c139a7cab4a98a09528d03190952161f0d122c5266466769ac056687)
(k 7 10 0xad146c517e8c9194f8ad55acc1ada246cab27719236409e28c95701598a3102b32ad8a871464b8bb25c4e9e2a32ccf612ead2829512e30acd561f6bf0789ed8aa301ed224b28e723c63ab31226898a2451d59aad0f13))))))
(br 131
(br 93
(k 5 7 0x15a58a4c78902928b149a4424e12789093c52ea50ca868c540913788952c526af)
(k 7 12 0x1e243612a39139ca02871e2424b93c5464cc6b4b909294b914a3c4344fa98c55722b442ae6125f02c4beb98a9e217c7584abd272b146598a51725f92d2642428258c55a3391a30117e58a8b1d5790d3c4b905995e51c24b98aa4b0117e24aa559c750f1b2128983aae43abc44b4eb09a390d126a5c54ac9e224d4b8aabc2bceb139c84c62ab90af4c62b09808578a515e933ac6e3a7b))
(br 96
(br 132
(k 7 12 0x68a940b33b4a50d3dab41eead04b959359da54e62b4952d6ac8ad3466ad78d8ad252b5a561a9f0f64ad1b6890d0ff1b56a8c35e1a8c9294350135e9607b4a8892553f0d9d89f0e66b9bc9ea1a808ca878dacc2b5621ae9529439848cd61aad2ccf60b31dce6954faec468874485ad0e89a25661ee971ee8d26a9111f4ba955aab)
(k 7 11 0x4c53e950574fb5c2cd569a8b323646d2a9f6bc042b9465d8f7558448fa5dd9535598b32669f2ed2a166912ec3f92e55ab6264d42c4f69d0f6950b13792abb12a1ed1b919299a82c479b7c6d2713b2dccc52e2a7fb5a7daf0d))
(br 86
(br 138
(k 7 9 0x344f1145a09456891b8094549c2ca4c8ec6de2af14646d261464ac04f61e30d5589717e937dae43c92a2ac9f24d6227ca0962937db5c0f252d0d5635cb38d8bb0bbacc6e024342355649b5c1bd5649ae5624b44f9354b9e5a309)
(br 134
(k 7 12 0x78dac5ca86ab1ee49bec788954895ebb0d7a8a02544126855c8bb24daeb140449972f13d9011e2af28a1632942ae52f4d129488916b83f92f130f678abcd709da4a913d9293c4794f92eb22c4588791d92a25c7f55a466a163090b14ab5cdeb307f5c9ae0d73d93f511aeb13c4f29492d3c62723)
(k 7 11 0xab294b312f52bed1d0b13468a9a87b2ec9497668aae862ecab1574327b1b1761ce864de364754355a440feab979698db454a0a5a0c75351293d86f5dcbc528589fe86ab0a58e83d957412c66b1b598a4a7aa5236558975cac49a8d74a90a26b434b91b2ad4ad1a6c242be4a42484aac7d89768ae66a3dc9723655ace3b01)))
(br 81
(br 128
(k 7 9 0x4d44e9572524e8dc7449d660f6952cc878ac243c4ab8a878a367b5f878cc52311b156294b3ed1b59abc95891cd4c54555652c9aa2b6b3d93d5351d2b2a69593ac5636b92124b9352e64629b092e62ad1)
(k 7 11 0x2bcb98abec4c5232cc98a4659c95222cc988b18a8a9d2d66af0b38d9564b4f1464bf3dae45acf698c4e724cd13172ab1e2988811bd671b8ec34172ab488bf2cc68aae3a18a5ca5c5c8ab62a945cc565614a215668ac763709))
(br 76
(k 7 12 0x1771b12a3eda2f105db5d1235c6b93ebb4c52a4a58a1ae890b0aee2a529666b93598a545288759b16370923a6b8af35d3a15e2ecb36bc944397e59c742b29f4a9665f8bf2cd0e1664f9269557c563701)
(k 7 11 0x13ed78abec8e8f11e2931e2ab2cd72095989129f0d6b36b859c745593ed73c81dd56d75dc345d887afd264345dcc49510ec512ad75587d0d78aa54c5224a6a2ad14f86ba54254de9f59843ae4d152c242acb34392a0f659a1d7e27da20ab6ba557701)))))))
(br 93
(br 125
(br 126
(k 7 12 0xaba082aec7418dc544a86f51b04b31662ad2a24c9f15a62aad46a515627c93ac962af12d4d52e59982304934d55e10255d04f12831952c4c49841a24a524d2a15f354b4a530626d714e12ed151889598b31665791a89282216028ca548ab4526cd)
(br 138
(k 7 10 0x156504f3250b14793e59c6c589061bd4659b04255324055a608c51566927d46a50ea24e4a4953256839a54b32ad82af1621631b558b123c564e6ada18b1162ad49b5c519412c5261a2a312a68a4e36cd)
(k 7 10 0x35ccd0b33064a494c155c9c214529bd9a146a51473135c37b364b1b0cd4c95a126af35ccd8d93115a4b626912bccd4b88da7c97c4c54e364fabc928af126519be36cd598af162d760c345792d8989326459c6d9af1)))
(br 137
(br 120
(k 6 11 0x2dcad16e56a5c24c6f56acc3d85392e4b2bc4a93962a04a518a4e4fa5288d57a4c56847d2d8ab796c1c1265bcb55e12a62cb42b4d1254c596abe0e3343dabd6623e59ab4bc94fa4b154afd)
(k 7 12 0x2dcad494c118a688ad15ed1212c5ad982fd02ae7a2ae632f41e12b50952b6c22b5a22ad824a44a9a2812d60e2ccaf294810d75689512b1f0f65bb5da2628950896bab456e82c552852ab4d160aadfa1517eaacb0a5c2ba5e5aacc25c559ee4a1c56f310919a96e55b061b2d15a60a0e14e4a9ae1bd668120e60907305064b8b337a3c5794a60aadfb19))
(br 141
(br 120
(k 6 7 0x8ab44b318a1471d808b3314839329598a94868a5126b34a962af21a4056620f0d21a9acc52a4c496c1da2cd)
(br 135
(k 7 12 0x60abcd704790a56cdd121379eb154a1316ba24ada6c247e9824054a20ca51067b6b852cf49acdc60a1a80a634d84a548495e435aeb10468dea727ca52985b9c444a034d08d5b93e1c4f731294e643501132308e33149b34023ab66a1226695f35869e4f60f2af4989e95b091aeb12627e8b18693d80b34deb3)
(br 90
(k 7 12 0xcd2962ce6e0b72ace641a24b36bc34264a3598b31666b255ae112479ae6f112b30b337d2c529661bd462cd273766c0435e024a8d7254cd448988a3336026f598a30448df013462a86d8c448b18690768d34434de1be02b3a5889126224e623b0751b44d72ce6f09)
(k 7 11 0x68d0cc5475310935898a4aabc15f414c52a1474162a94344689cd2ad71153065a4b55e2632d113636bc344c51d5287350dae2bca198aa510a4ab5e8301115a1897a7a89254ada690113529662951aead14ac5b189e9628315a4a9cc4a963430ad608c552a8e6f09))))
(br 153
(br 120
(k 5 6 0x51b444062aad10715afdb18950f2ad9da942cd3ba8a5a3f44faca58c1ec6cd)
(br 90
(k 6 9 0x66852addaf011322cd1e29a891124cb5c3991e4492ed15b8cd4ee0f090b7398a32dd076680828344addaf0d)
(k 7 12 0x3341033b97849abc47903638386895aa325583093f4609634899a57c3435e6a183654d61212266a5c4899ab3162ad2624badc4d6122c55e6bb061a59413e952c55f0d3360e12ac119b070b74894a4a962832126092a6694a14acd57a5dfb190b186839922579af0d0af1cda26bb356e29b0912a16727488952c55e1626f6bc3582294af35c3d859a7d2e46c248c95eb1166464d12028d57b35fb0f)))
(br 120
(k 5 6 0xa36292d4755aa51074a962af0950934bb45fa28e0ecd)
(k 7 13 0xcd464b543cab060aad19938c12bccd87c0435c57ac4cd87858b04af2945792ecd35e3228c60c9c6292a31546a51a2af25ed755bf4519fa16349d2e52a8cad3045958224ea324d2e52bf6321614de2a52a8c4549768adc49c1d6a09766962fd878579af3d28c8a8a352ab4c10e629473518a53051515a8cc76c72f14a1ce5e588c118aa551bf55709))))))
(br 89
(br 125
(br 128
(k 7 11 0x15efd43c928c18793d2fe373113d8d84794a5ccd4b496b0d97851465410a2a093456a328f1412691eaf11b4392a2d5ee51a964a4ed491e3351ee51858d56f74895f417ec9c49c504b544a328f929412d4bf0a25acf63625c512fc97c648c91b44d05facd)
(br 126
(k 7 10 0x3dc7b9295064e912367b946a514a057a2bc5415783c55e7b87bcd562156f7a0a1d22282f7464339467ba947b896c6546b90f23c63e283277babd3f631263dc931233521a928959ad655e3c5414654a1ec56e9e8ca1c953dc8cac5723c51924a8cd059b0f)
(k 7 12 0x66a8caf039d1e4a245820b14895f5115ec156c9c24466d1e4a609512bc92c4d5af72625c8f71ef354885724c2babd5b1b262668cd19b318d9830f10f6694711e55cb498a8255d8e4e262a0d8d5e27c570574fabd820ae53852c96822fe629f28257ab637151722e65a868bf336622630d8792d4355af1)))
(br 141
(br 120
(k 7 12 0xad5299a5ccb498c5421ea521eaf6289f43d72292a52bd5afd17e52c5693e9ca1f590ca1327b5fcd55e3dc4892b5941d722629512a912630f12a9ace59b0d05664ead19a98afe1a10e5797f318ac047e9ee2fe622045fa4c32adc5f99a47ad535868a33dc4896a5053142afe031d)
(br 90
(k 7 11 0x4c4cd47443d6115621466a3e1e265af4121ec19e9351f4264ded70514299b0f98c2428c4099d9a262609a61e5444c8e33115ec14f84f4bf8799b318e89f10e57923398d6990870f29f9ea5ec16bc346b99a5f9394c5590af4794a23d9b418a8d711ecd2964a08533a1cac9cca09264fabc27d821ad32d71461bd1ecd19a5189d9ae55d050a4bcd74ca967a24cab0ab47d063b01)
(br 95
(k 7 11 0x3da3aaf12d0e6428f31d488952629f10a91266a366823a79489ed5f0d092a463a454a0c9d5e12a9112b4166bf44ec932dd2210a10a932dd8b418e8b11265bd055a24caf0f6429fc4096e7387c248aa4a456128e8409ec9357893a44cd126af2884895e66c54579259389566bf68301)
(br 85
(k 7 13 0x12a8537b5c608872570215b98ab2d7474f249d1d1124ab5c48ae4ad7e8429821ad6e890a74296eb90a0cd50a950aead849252949514442d0602731225c852a3a89048982a0c9d0e58ab4b97e8a51aca0a1e0210e3ca24504b1428b187994328f223c6558ab6127f23a5c9279289aa731d25ab986a02f7)
(k 7 11 0x1cc851844d6134b1826ba021848584cf45787b6b9fa1fa9ed0602061498f73584a544f42dab43090a6584ac492a629e972495314f4b9398a535cb9308a52e4d7428929729ed053166832ac46b97235cb9398b935d0b5102c5726ba167a4d55966cc61a4d48e858ab66b494c4216a29885cd466b0d0489ece62dd9a1ec7316c932a64990d0b3d16e49b161279)))))
(br 137
(br 120
(k 6 9 0x15a297392b60f2d0bf9c8911f4564f658d1458ce55b0d28a15e5aa0a322321ed2a2fd8a919c87f25ca32bd5afd0f75b90d5682b6a399c65fb1d)
(k 7 10 0xf6f715a650ad3064e7b9e497a3a60ad45455a92c8c9792f123613055a6b9531ec5b95f3b12e245eeab9ccb43056a12256afc58d8256aae822ac2ad82ad35e5a304d72b633092722e42dab51d968af23aa30b940941489622de3a978c84b61a7b5f8ad2461ecc1968912c632224c52b683271412fc9cc65228e85716c2dc8a7325a6156bdd56fd))
(br 126
(k 7 13 0x4e9e29f2dcb74b09d3c53e58cec3c6027b13e3d8ad58aac8788cc9ca37891940492c3cf755a943c43989578a7e7643cbf3c4f6af0970f33b4f96252d010f30f3d92743cf755ae47b97e2e61e78878c3e1a504911e3398c94b4ecbf3c602cd)
(k 7 11 0x2b61e52c2bc7fa5cb60ef125a8a8cd0c18a9e2af35e9635c6695f079989f1e27b2c43d956c19383c9ae66adc608b13cd0c669572587c3441c7ba592743cf19d95612751a0f4b2822d53f3b17e2b507789ec60aac9a19aa31e2af15e518ab60c9cf7b589d2d4f12ad4b01)))))
(br 85
(br 107
(k 7 13 0x21b1325efb25e3454189bf44a9a256931224b93449e97268adcad848b70d653c8c4d246ac95a1aca75b9e61a0d668ade0225450d2753ade1bc812c2a09a335282b7ada249b8952b4d1a0c55fb1b14e498adc6cb1406460f650eb2fd1015bc8c949fa1ec893c8ad1fa34a1448d53539ed2b1b39c3c8aa2620e360d71b44d6e46c9a85bb465aa0c4dfaaf)
(br 91
(br 137
(k 5 7 0x8fbf4a5a122e441b15faa3139a5a1247c47da262d8dfaaf25a9aa8218b413c63a18afd91982f7)
(k 7 13 0x4052eb90c57e91528e02af13d2fe6227ac55789e90caf21a7e9e4bf5cc3c5698a4055e3f572f71e2506024350198a2a434f74485fcc450c8f80c54f74880b287538d1358c551c0462bdd4a48c7e852c7435c56022027892245869cc4761a3145050b1d80a8d7223a29e1e80972569a24f48aafe6229e1a7328e1211e9321a4551d8493d809ac62bdd5f1b))
(br 81
(k 6 10 0x2e509172fb44c849257d90d405098dcc4202689ac9348878c34b19e28ea03675c8935791b58c8dae449d6380abdf7151ee435013f64e1a21ad22fd4055e404406370d1ee57bf57323)
(br 86
(k 5 8 0x122fb48c43501919fc91c3c29c94a4ce64050d2448ac243f68686ae4ff1b0fb39a262e646f7)
(k 7 12 0x10d5c8b934501436134d0fe5790142479344e6406a626b09a1a2731172578b980c8c254d14350143d1d48a12141489e2809cd7257c548497257821a7342a4c1271da198b5b448869cc9318b1d0e649ae49a926af8a88a8f6730f71232739ae439926af7d8af3de262147b9ec464c57bc4c93a1e3f9eeb92868d81164e913dabe46fd)))))
(br 125
(br 107
(k 6 9 0xfd3061e08f296033d10e898da9c44e4a5455a7e8a9c94fd87a4c0ca8ca9c9f92844a9d827e88690d87a2b2524e8aa2610d3566bf526af)
(br 81
(k 7 10 0x115048a02fd938b9405ee14da0c06372311a12efd4565644caf12e8aae55a4bc8d80a4c928fd91a2a3c52e4547b97c3ca5d729f048c34f1122fd938d119a5449f24572fd12d455725799af1959131e2af2e55a0e2a6c6c22a989c54d8db34b91fa92a6a9888da6abe027b)
(k 7 11 0x6695f1517266c04878af46e2a435e2236af80a64869e28983de527325d724044ba2af157ab42b4e61e4f72752e246261224e90c546367ba1e7325a4eaa27ba1e975c8f743d9a26a8aa4e669654a54112ead0b638a9a7ba2cac49686a094f9ac3c0f7279ac055efd)))
(br 95
(br 141
(k 7 11 0x13e8eae4cd2bc5c99a8ebf45790d66c05092c6474af3344fae5fa23ab911a4ab34af8089f2dc9384868924f12c627c9393a4493b34474de5051d4984ad8d3eb921c54498b7246125c99a4251d57c1c78838c757266a123c47e94d86ae480b3416e2aa6c269e424fd4047e8cd809c41e2fd5ca134d93862bf50d42486ce478a124c66b1d21a9888d62c055e7b)
(k 6 7 0x20e4252920ef16282452625c26632b2625160e568b97e8fd47531131272c596c1de2139475e296cc61a7b))
(k 7 10 0x43428ad1314b97ec8cb50f64c65613a5c9ac8f7ec640854bae4d18e89ca3ab91fa8eb4441e72c53dbc43351d808d111d68c250d2461a315a08d14de3b015a91d19a2963b010a58ea62d13148091510aa58eae5e31b)))))))))
(br 91
(br 136
(br 90
(br 137
(br 93
(k 7 11 0x35cad2a68d95678cf42b4992c51e41d022b55614a6d2b5e32503ed4c3a9328f818d18d95624a892b5e31d0d1838891f43eb44c5408971361c521a2c1c3690226c973a9330b478d12b452c2d572d1564d8fa4ed1715653cfc9b0fb2d52d122172d988aba6d2f0d)
(br 85
(k 6 10 0x858ea96a248591b0d0753695a1171b23a56a5c8e95af74381ee6d30a341130b968978e852c9e89869d55e10d44a8c4491aaf1e31b6bb1428caf2b4d79688d2b52d848c547606d1)
(k 7 11 0x3eab4d723a9787d20c52c74d72b6be6318a5f8bf3a852a9cf74187d568add7daf3b11d44a1a56886c0d1b3e8869e28b12e78abd03628475174546da29321a23685a3a42e1a7d5f88da572d2be8dc75a211d31c6c4763678c84a3a3b0d236d16291b10345a575f20d236ba8c8e9213e89714732cc453a16a3a3a898690b20d1b49421cb12648d41c358246da29b)))
(br 107
(br 129
(k 7 12 0x10d9ba1629486b06768b10b29c9b68885d364a868d132c29676bb17657c21ced160e75f4d9445293e4d98c5da667a790a79f886b049e1b4a50fa86b051608b9fd1c3694a2949f0b65a1c494fa1f61a6881f5366d2959607d4d9b4a55dac446cc19188acdcf11130d21a9b4ae8e3046091b4367f235388126f0d3c576a3)
(br 81
(k 6 10 0x2ac2351d4367f230896287d3143eb462a4f468cb42ada31d8081e26529e5e2ed31194a7a9a2429ce6c148e1b1b)
(k 7 13 0xb125a8691568c6c58a430f068c8421e7a90c8e1e24323578af1cc399168708d399153cb4636ab12b48c91c84b1578f14543689095341448b152a2a8314a4d8b157c8c24254d05122aca98a9ce362466b22a4f51252a47210a545506b187b2c8d8528ab1a254d05131b4aea64ac296a71b3c836cc48588955c549593129429d1239aae375350e5e21763085a3e2a1a30b4487d52d0e4223c9894a8aa0d62bb)))
(br 132
(br 104
(k 7 10 0x54c9b25a9ea048a94b839ccab12e2ec87a3b4327a2a2a67324c58a3cab95b2ca58a3146732ee5a20c57a4c439cc454fa55ce6a39b90f25a56d2cbb034ab6971555c2c2ee7a2ee3a1764fcf42b696792aab12fc3e87d8ea8e2b1b13d0d2ad929252a6af9773d055a1cd2ad8aa3b03)
(br 98
(k 6 13 0x7315a36c549e91d8aa8c4ba2a4bcf748407344cb4ea4195a6d5583b9ccab275470b0e64b89d3488da1e734cb2c4d49aa8c4cc84e6bb0c190842d3e8ea8c9dafce703)
(k 7 11 0x1032ec5fa065d858c8440cbb8394a4ba059621ecb989f432cbb9691d23b0323e33a1e25d034563acb11e908519f502bb9e8bf40c50c8f95b2c9086b28d02bb92a241a48b0d273818ab40c909e5761e481895a75128389d2aaab4b86d8a9a442ce21b439a5c36c5686157158fa6596ad)))
(br 142
(br 129
(k 7 10 0x478f7448b13eb2c22d1b4ed62d11124ba168d885ab6974589f93a45d1ca1a8e25e7f0b1553287da0bdd9642ccb0fa659174523c28e9fc2ca737aada2870ea55a3649451def0110f3c962bb479212366d3e89f9679da5d232769f97e57647318683caac48e631b02dcfd0e43c43e628d3c89758a3da29b)
(br 101
(k 7 13 0x48d0b47d0e58abc8a9e24845fa6c47e464650d2328698a8185a1d2e21ab12957611f91a1d2128643646b157cfc8595613d44962af78c3c434d13685fd052b44885b44b12ed4a2fc4397f018ac6c1e254d8e1618455d06763c4870a7a5d0f0b46d262628c9b49da5ca523283a3e8dd06a6f7)
(k 7 10 0x4350f3dcaf13d8a8a39fb442470d629a222a812bc52b45571b032cfd2e495011f44e9158dcc50d4d83490315224194ab40a5c448ab909ee1219fa2546af62890962af032cdd0ea316217f154d9471b06513e1e90857a241ea9546ab68c2c16290a4d1ea990d2c4a3858d14050d0d151cc6364f48d9f54abb)))
(br 87
(br 101
(k 7 11 0x4ac3c67a7b91a25a6b3de8258cec909213dcb141c2c4192e4b54a21a69216ab9891f45c7891a31bdcb129e4495b0ba2d0c8fa7aa588358898a5a837bd4c868790692350656c36961851523e8710687a026b9e8d1314ad4364209978c356323)
(k 6 9 0x10d10d3491ac53448689d1ee8d21aa3628a368c6c8ca4a808fa203238683dd1a831125148990a4c41c894693a2728986a8d8a297151266d12d49cec8a8a596aada30b))
(br 82
(k 7 9 0x2172d036cc5367d4044c5124dd4509b96c6cfabb1768c93f12d3eaec41bde4a2365da5e7bcb6021eea911a1eea99693a890da3dc47ac5527d98b2c8d88dbdd9610f2d46c51aae160fa75043cf62a838189ec0c14135a0d96858cb7bcb676d1)
(k 7 13 0x8d274859972d096cad5365855c3cf79185f946a99572d157158589d456075d11a21f034ecd485a36818f722a711f59646c58c0d766d11511b2ad1b2d8587511f2581b4428d4b859ee4e42fce7018d8a3a0c9f24701818a994f1b14655d628cc0d770d)))))))
(br 98
(br 95
(br 137
(k 6 10 0x10d12548bc4849321e28690da5c2d66971a22aa9cb051659c6c4e9171d52222d3223556f713a4689322cfa2cc4692f78a2d230311a25b292749791dafc6cfa2364ecd4948f18b9648d91685c3522a3)
(k 7 10 0x9f9470b0f785853d0a998dacc92c0c22aab458b310259a5e16097409564ec2e1e116ab132b38da1c0971234b5994b51a74ab8591508d39aacaa91d42a2a234e6a310e4d4d239a3a0e73baaace361ccab13a511374fe162169dbb87d9d859cece75512645a765584991668d7c68aac346ab3b39a360709))
(br 120
(br 137
(k 7 11 0x97bf4236422b49191a5f0d0419a566295763dd572d0a5369074695a14a890bb44db4de1568110e55a367a205fb410915986929483235162149d20e8d51852ab556234a55da9c122a3a5857d2c975d8ad7b8a315a44aedfa15a2ed132d2967bacd2386c5c5190d559761770d4893a0879faad5a08990ab54b25)
(k 7 11 0xbb21642d6687156f715a91a7610ba2d0e9e20f3b28a55c8e4a0a523646ab2ee2eaf0da4693b3794e2ad1b8b81d6868b46c87c8c4363643616a30a33dd3a22d4ab312250d3b48d16cba7ae422e362368b65890c6d760891128b29e1b1b51892a8e06d7))
(br 85
(br 70
(br 132
(k 7 12 0x9fa5615b3f89cb41cd1b9e8730832b6970b438c71ac710735da2495a7e59519ee22c590973ded29fcb6273507335e7a42d0e7ba064acd7899b45c91227a15ebb5be3b1b12b96c2d139fc8413d1345a065d8bb40d464b896cc4e6d1)
(k 7 13 0x8b226bb09dcf64689bdc3de362427bc3e1611d456168728e462970d1762b5ef2d8993217252c8d1343cbb3dd4f4f1460ad4394620cad89a2e1611d9e9131b42c8e91d9ec8c96a7a2146125e3b137bd0448dee28c20e3691bdd5e43cf75c8a36b8bb1239c95af789c5c28c8b85a2622c42e1e7325a9723a80a8c1cd4703528bb12d8da8daed1))
(br 82
(br 150
(k 7 12 0x59c2d23216a58895dc4c878344e68963844c24449840f512d157844cc2895d8593452e6b0a78d87b121a094e68c764625e2615a36b1c56a5c5cd613295a8b10f40a43250b2569130906d6395ed185a1c45932688d191a26225764243291d4acbb44c8492a125909a2247ad185a8c4c51345c89d3cca46c92c2c63c8d4b4487321691a268b24689a5d5af7)
(k 7 12 0x81cf4fd21e68c741ef0f4e81b64af7569fa202592063b6910e7b9099e90f4053a44c8711345bdd5a11548616879ef4f4942cc2428c7ad18ed54909ee43d2b12387bde7a44ca33dc848897b8d15791b112f745546225764b8f63a21c4b97713569234ad131018d90191a5689a05fb41))
(br 76
(k 5 8 0x274ad12d60c842263644d1621e13e5a27f13a0a257612f8da824265a8948d46d7)
(br 64
(k 6 8 0x20c4ec743dc96c4d163f51368abc8e8f79692d8b848e3a1665a8b5388b25c6d47682b91414591357976d7)
(k 7 10 0x899ee6d4341ef0942ab44295e35d1644d762bcbb09e8b0dad149884c7496cd46bc341963a474a0b5c8e9ae657eb45468914e1ee63ab6265792d1b495843d2c59bde1e56cd6129d109aa91d3f6821a286843b45fa650f70df213463a44dfb411465da4a23a9737827a8d162161cca395a5c51aee132d44844d76d71163450927e96a124b5ef134ba1d5a75)))))
(br 135
(k 7 10 0x109a9aec4d4811b54a28691a952e46b2ca5a3685a1c579ae2ed4a43842e9eb925a658586872d85c249190931e1681c752e196b90993461681c7424ca52bc839ccc15dc251b212360b9a7c2d2e028a76a5266827311d4887352a0c2130bb09175ca5d96f7)
(br 75
(br 145
(k 6 12 0xa325a81a76cb27e90829a8a4e9028708da2c8596af27632cb328e9e8bae4282872664222d0b4fd6621c63c8416485a050d43a433f6589fc2d46818b3495ef1d21a31d4b7e90d4b61614545acdef13)
(k 7 10 0x4246b28ca1907358b324d174388350deecb11d2bcea1ae7618f1d4c93f1438ea0480ae4c74393b10eaf9288d264871472b051cae7e5da2452c9d31d0ead84c2c10d4c9ac56d262b456d051d9da2c838a9a5286a655b0b5985051723ad13dd6d2b0c73aa524cc2d4621681103454a409e714c94ac722e2651748c357713))
(k 6 8 0x2bcc722cd140c0b98aabcc743b2c4e98e40cb244ca090ba79331d90913474d7868a2c4c8d98f1d35da2a3))))))
(br 82
(br 126
(br 92
(k 6 10 0x81b2c8da4629e06b324622e060a99188781a2c22e471765a34849468190321e0874f45cf24750f2365a5c28e368184fd16d789bc46b8d75393b44cd78ba12ab)
(br 86
(k 6 8 0x11f89a6c84aac44d1f7893b44d4142556b323e4d66e1b49dd2d6618e89438c758845a0cb37bb2c47c55b5e26bb)
(br 128
(k 6 8 0xa0c3d1719651cac1673b41841b2cb3878308caa955c6c28d0f166aba0c0c4d966204598a998cf59723)
(br 140
(k 7 12 0x4099c1af3d8d9eea930a1467ba82832ad5223cc73c4abaea2ca714b3dd97170d72ccce548d732c54acc40cce54d046b8876592359d751640cab5387bb2e2e65041c4d3640dae28d0346d1329c5191341b5d767d)
(k 6 11 0x81ced661671b6bc3c15f17257096597614689aedaeab03ca46cb23691acd03878b7d04474bb8196f95a1e91d740a2329bc61a0aa55609765c8c274398ae4e9e44793ab1166f765c3cfb31)))))
(br 142
(br 85
(br 104
(k 7 11 0x39c2d2340c87a3618e57d0e162be466b0a1a7e8b2b2af31e161651f25caf31c184a913eb30f9190927ea925c246a72ca2e0687054b1e5a466071303d07a26cb64611a6b8da064551916744d062cab32d05791b3dd04bcab32d448f440d1ba0a6e1ce5a41a3616a3)
(k 7 13 0x16665bdc6594f03146506062cccb7b887c248d8cb7b85923d312ce07419e8f722ca78c87b9e23de06b31037bb2cbb1ee65aa64a891238a8cb1762c93d54d04a78d851c64a7166439474181846e82b31418d89fd0606cb7bc047b8f74b90342c81a16b320685a3e2ca1c48eaa51d0ba190342d672116d5752585c4c85a0689925919092644b62691a2d66f76392f485135dab47b889c2d1653a12b9))
(br 120
(k 6 8 0x11313703226bb10b4589d9956644d771906126536137234ec4cc2d664bc3cc844cc4d76ad0c7599465391b44d0b40d16b9)
(k 7 10 0x1e6069b1a2a332c26d8e2bcc713145c0d9618f0368a1c858c72ee2642ccb7b93b1472319685a7634646871766892308b68cee8a8381c645d90b9b87bcc47bab454b463627691b2c58c0c639a231c8b81a1d1a11b42d8eb310b24a9b63c0c8d8c744873073a1b1d5abb3cc3c10f0b4d848e8b036884b68689ab5761aca9bdc8f9eea19012b4b9466168188fa173f31d0391a1d9697)))
(br 138
(k 7 11 0xcb15a5cc2c202975c854b2caf40ca36bc8c12e458e67d659661a30308b5c8fa2c5a30b989231722e647031373e95a29e8b5c9a30b6bc3c5690b5cbc426885a126bcb454a024267a8d4490f40451b5d7235c98883849ae6d0a398a1228daf2d688d106d43c245db5d5aab)
(k 7 11 0x1033dc658639e6166bc3c11e8fb1e2623cc78192d42468ca485a3ec7242465ef456590f20689b1d76972061ed3b59976f120631ccb48c85a46819642770b63accd73c92340c4258f0b4389712385b1c2ca1690aee26165032cc59a069190b89b1deeab))))
(br 86
(br 138
(br 107
(k 5 8 0x5da470324268c2cf30f0cb91a36f123621f0b458484d1a19e576ab)
(k 7 11 0x10b0f1235972323648d968592320283d0455b460646c2ada30b0af15e531cc933eb2e9eb92063c4ab3c8b346d0342c3e8f12351631cf14cb2d0e31c639730f1965d8cb5cbc5622462e45caae168b0872ae170f09959c6c8d891558a72821d6aa8b5cc0d7e24648e069708b11f4b9a50e25c479d4993caada31d08785885c0c36a5c39aec3ab446387568a1d56099a1b2c4bc2c59c6c4c8ab46c0d7f09))
(br 146
(br 137
(k 6 9 0x2cc4da3e25a4dc2d8e1d5195da5c458994d836a0e4ba6441a0e4b9d576f10f71d5661770d23af79f896b1cf791aac818ab11655c0e1a24c45a9685a5c45c0ca594f51d4b8589155bdd66bf)
(br 107
(k 5 8 0xa1aeccb0a1a3cf70348cb321e9185dac606f121e4fd76ab)
(k 7 11 0x2ac9b63c8c91868aac55afe170f1e285826d8eb32ae46f70bb4ca5e4bd0e31d0f136971329d90e4dbc5622ac97a76f1137237b859a64ab28a22eba539961676785a1d7f031ee0a2d2cea795d88321e9093b50dee9720e7ba861e646f165abc7b90e42cea0f21cd670b878bb2149914b2b2a5a1cf7859039f9d465acd560faa1b2c558fa0e697aac0c87a961ccab81acd7f09)))
(br 142
(br 58
(br 104
(k 5 7 0x10318e8d8c781c8c2ee430f0bb2268b103aa9b67e31e46ab19610eab919218195b47e2697)
(br 132
(k 4 7 0x3da0e598589ef0b40d2e206a3a17213dd5755)
(br 160
(k 6 8 0xab19659a065dac41e30b48c81a1691aaeab211230b1b1e46abaaa33130f12ac91a26b9458cb0b945c2e1e2ac54ace360f145956872e606bf)
(k 7 11 0x10d4d485a569196231cbb40e5e2ee265fd54788f75fa869590f21cb13dc59afe160d73dbc443afe060f7aaa1abf0f6aabc45d87d2cd7e56d57198982aeaac70bf44d72166c74395e7b91a2c9184349d4bafe162fcc755878ac487afc3ebdd9628e8591342def5521e7bc656621a78c84b10fa86c4d774f))))
(br 66
(k 6 9 0x2ec5387d42566bf17e2fe121b54eab0d72fd1608b5f977071f89b4385f9649755a34116bf49840d1b43afd6635c86c6576b1)
(br 154
(k 6 10 0x176ab206bf07baae260f7559861613d9625e792c5135d90f2acbf81cfc31881b2ca0c2d0e31d0d4c85590e8b206859213dd9699344ca97212588bf156879035f99532b3)
(k 7 13 0xcb2fc4bac47b8f740c975f831ebaf71ee8da06bf4687bd75633b0cb10faea430b4b8f125d03a091653a1c2068b25d1aab0c718f031b6462bcc743c5fc0e0e2ac43b2d2e12e872c445a1e8da06bf216c759a64818876589755b4463903136c7688cb40d7e53de22828492368a35563444bac422d7e2c4bfa09a33b08b3d845c2ca7a82cb4b96640da2871a21a29746aaccb45))))
(br 134
(k 7 11 0x753caec78a468b92324717a2b2c48d9648c554eb3b8190353825d23a2b2e2e42e9eb91768585dbc45daacb38d91b918f181b5c3a82e4a29733f459d5e21564d8a29949145b1e46157033dc328aa9f4b93aa2d7e2ec5da5c15d57230994d9565dbc43dc8b5589aa44488ca8b1f566bfa78f712e78aee2f13)
(k 7 11 0x424d79fc6c439ee515354fd72097aacd4559d6126bb2c539456893f6bc0c5f87bcd5563c4bf0874598e68aae7e5547d47c9d4bc4c2350e7b9553453d3de8a11a589a2a7d54196ba53858b2cfa32e3e2ada3455c8a2b4468aae27231164be067b875504998d858a2c996388511346eaa75849aeb3)))))
(br 126
(br 66
(k 7 11 0x26c1073d44ca36b962bb14e48c264fa2a6031b23280c0e3a46e122242a6367d1179c8f7a39230d89afc4b97e2fc35e36f1518b12765fa9e062c5661af1711b6ba9d0955ae45c9ae35d7617e4c50e25c43a3676b935e0620c9748c4ad728dafe26d1)
(br 78
(k 7 12 0xbf10d5f9e221a7892e9b12e78ae425cc15c8fa0ea9b86afe2623abf3c48e973230ca0fb193ac4d66172932cc17e43ae4cb23054c8d7e7d65d3c918f12cc9d923a2b2d720b3a59357bafe271702ce1e5fa7b35448730938da26bf25d7309)
(br 104
(k 6 10 0x11340cab0c14d9732313628dae658a32ec35d322acbb35d82738d839afc39976ab89cd48988732c4b889c7d3125aad7240ca36b9942ae068490313181ac5366b91b31c43aae2675)
(k 7 11 0x8195622c43c6d0d2ae26bf13b57b2c1f465d15121471b40e2ad703a9ed153eac40fa8b2ad0d8991b48c918650fb4181cc4449453ea1b1313144c2536146bb283036bb041950e2466529c9193589c5d095593b10e21e2b230fa4ec7d498439942a4fb1591d3c91847e46af8ac5d9617e60a464c47d35e2a14e8732a2e06b9))))
(br 95
(k 7 10 0x48c7bc2c4e5554069e8bc6c4055553a4b0322e48cea22ca38587bc5d961d4a781ae49188b28e1614659c2dee48c26546890f148ace361e4f14644d8919dd549909b91a9c5590e4fd530cb234d8f115659937559dc96071d04da5c554fab30b33c5467bd1cea28d1b2369c87322e96f708d2ceab033c522055bc5173f2be53c0c4ed161d53655bdc59c6e3b13)
(k 7 9 0xab11ab909b4b95713089a6d2e558b31732315713a7829e6589aad32089476264daae4ac71567895e48c973c5720ea972ac8d9ee21e06f18e820665919e31d4c8f723246e46af8b91d1368eaac26d03206f78ebc64acb)))))))
(br 142
(br 85
(br 82
(br 146
(k 5 9 0xc254c6c7a8732a46168c3c879a2a1c0c16b1b425a2a344c15291286d251a12f7)
(br 166
(k 7 12 0xf153c8da1f172d480c2457896c8d8e81b444058a4252d27e968f4408d2424ba832368487b55c54d0446dd65a5968a8c1e36d14f4ca1355508f1425178094145d095c84c463d0de36d08b2bcda4694755689235048d4058a504a4887aac2468bc41ede24ae5b0156c8408196682817a9e2f7)
(br 141
(k 7 11 0x2e4c5404f517262a027a97439ab42658a20c1ac5262a4c5e283b3974448d69968a8c62aaa051a0edaaab45e21595969f234b485082968f14b49e4b4ca9980868aaa42bc491a5b0156c8422ef553e62f7)
(k 7 14 0x7340c54439a06b1d0632f721e34606455090d178cfc68c3c68c0cba212c71a30f568b93445058a185a22e496a8278b46ea5d14118512185425ca14508c76288b1ccaf1a2c73ba6410f1540d0f3c5162e52e424d11dc45879399858e0ba8d1dd76ad90863b445d8ad638c768c54282ad6381dd3256b1da2f189825b0125b214cb143c5064553722b41106f1083245e296915a0dd4ba20c6b4cb454743))))
(br 98
(br 144
(k 7 12 0x68a84ad18e2edae579dc2834f282894388957a8c9c94142ae45a9172d4ee45d415ca046ba6422c970d156b1c8ac3d39116689ee638d194a834d246a0c6d0e11346d033d8654ba2d7225d2321e91ce43ba2e5ad355e8d)
(k 7 13 0xb905dd365a2d4998dbd44b4e6234be43b448a871184814b91557868ab58e22b092d4808e28b11a612828aa063616b1b4552d099424c34111a378f5455092287a97d32a110d8dc048d89ccb44c9131b7aa12d151d6428cbe22d0ebf068d5e721413467f39081214c7a0d5e2b1312daba721ed2350896a369cbd66229a9cbd682f7))
(br 90
(k 6 8 0xd715e2bd124b84bc050d2b6423d53f25c3593f9891e897bb2c5190f40c308d246c8457c4cda2bd0311b211763c55f1310e5791a1597ad352534a8d12d1)
(br 86
(k 7 12 0x10f11546a2c5c91a970a1a2b09494d1a991ac71362edae26cd721cee26c6388b68a1d1a0f246a2c84a5d73211413453f5d8990c2a1d04d14958f13099456062344551a9111ab945afc48a3211a4ca44a17a8b35352584917265e2f7)
(k 7 10 0x1551b172f70aa2fe36284b97b9bc5f8755ca2c5fa267ba64428bfa69423dd72282b9459133dcbf4c90f2eaab8398bea3a6cb431cb787baba8e5a45ce44ca721b49c9eeb24c6ea2a57f1b68a345f878a7291a78bf4c878c6c8cbde2e48d033dc819eebf92859afc8dc5c8c942166bf349032502f966915fa65ea9d)))))
(br 76
(br 120
(br 104
(k 5 9 0x44c8d912a30da44e2aad112081a2c93aa9b4aba24eacd0c71068b4d92346c6f26235a0d46a5)
(br 122
(k 6 10 0x4fd3928cb10ad4ba36818b35893f09759d3c54cc5eecb2063dc9d518459ee931264d91610a9322c9b9fc0cda0969304b2467ea1c0ca34b84e95a8b1170f29af727ea1c0c4c67e8b869a7c6d66bf)
(k 7 9 0x6589b5fad45da94298bf818531355fc0e82cd08da066daa8bb52a845f9212fd1226c44936c752c0421caf32898966915f89b286aba259a2fc285269b17e97226668cd26d7e895ac343694a598b31674d19a5d98f4309fd54ca5ac34296425fc04a64845ac344397e66d5606ad)))
(br 95
(br 129
(k 6 9 0xf526c8785f54eaa9d18a50e2a4fdeb290872449b10a4d8b39dd56ce26c98d0424ca326cbe22c9b36d567f1b1369aa665267e27e65246ab0d)
(br 81
(k 6 9 0x94b1450cbe346527bbd44b4b525af77a99a8118a2cc9b0ca4297c2a4ca697a8d12259b1b19a1236299522335370d0cd449663d501244be9d)
(k 7 10 0x9d4348110214d3a86b2cb31662ce6e1eab394a1a8b0b394a6e224b3869011379291b090654399a24d230d4bccc4a52e25c94c544e92ef5498cd3d5363d47aa75670f24a06d499675325b297aa1af71361a5062b66d10a6293a6693c214cd34a2d262b432bd46288ba9e657ad6d671b)))
(br 135
(k 6 8 0x18a56a5ca51ee66921628a192a2435d5a4858ab31622b62be86c790890ab463aaa31e62c53459b1516232deef5)
(br 145
(k 7 11 0x1473f2033319b033dc7ba06484a380a74406673704993665908909a2c5518d70f7629ae28da2651a2917a8cd314d18ac6c46921629a22369b3144dab54228d212429780b1c6291a4cd035a858c6c35c9b58c0c998979fc84ca1471b40d230d)
(k 7 11 0x63c6c7aac408ab1e7e31e36874258aa31013470e14abb28d8a32c3992659b1c9b8c762a8eb62edae0bb50a94cd2266698e84a02ad2029c8cd4868683840503531032910280b1ca6c52264a5ee51bd52f2d0f55446ba853140480a5ea63dca3405158d8f72ec5295e97142809ea25d8a8115a2854a838a33dc98a4acd44c6e824cd1b036a6cd75dac462a1acd07321ccd62a8e6eb5)))))
(br 139
(br 135
(k 7 10 0xa50ad3d4a51ea52b5d06b11ae628c5344ada1b3452a9a46c2e4ad3459a73a19374c51999b2c232b5a685cb34ad788bf3dc9da624bac5ea484bf0b998b344c5eab18aa4c1a51935d5a2c4535e28dafdea48450bdd4a484a7bdd8a4c5251579aa4a52c659ab3)
(br 120
(k 7 12 0x5ca5d1b29a274b598bdc988f746e1a1945f92f0d5c95acd044ad4ad57b4425e9e5363246c4292244a74b5262a69318db357e08d1a512b506fa6a95a2a312e8d8f57b85f94d194bf1bd16214654bccc4497e568ca404ad52c6c5f85cd3d4d4bbdd9ab329a5a92144d4a0d2b5112cd68852ac55abb)
(br 140
(k 5 10 0x66aecabc242fc98b3673331251474d13ab35f90d08d28497294e753263330ad295064bacd96f7)
(k 7 12 0x40c247abdd450a3112cd80a2b1b101315024557256cb30c5336c6a38d9eebf0668d1438cb09328e9ad1579aeb5212598b943afe6629424d9624da2b10d1398d1262809a28949b3456da2a322a499665d9462cc5dac459a8eb2a1146bf8dcdc56897629a23145ab45464c4d16697e3dccd25c528a568d361229aa316351aec23cb92069af7098d8d4654ca95fc6deb2d))))
(br 67
(br 166
(br 138
(k 6 10 0x10917f552aab50bf3a8d752ae478878aa45c98f21aa85f98ea11722858f211162858eb1a4ab46697e5088f2e4c790902c50f1458812c4f15a850b1c63902b1206bfa0bd4335375a97e2b5e2d1)
(br 160
(k 7 11 0xa12aa50851cde32a52d4a494222c9731d62ad18a5f84495a7331cb917262a044694ad166c042aab9206d1528d15a9011033ad555af125a2fc5ca8e7e1e2bf87863ac478aa29fd9c40afe0631437ae5eef5)
(br 61
(k 6 13 0xd10ad84a5c8698e4cd7218b21564a51eab1345421f48b3451b2327e18eb133606246b17bc6452925669eb0f21a5cafc5c942528bf2b5162aaad3d42864641a95a2f1)
(k 7 11 0x1463d4d14da34869ea62a5c529ea295a2f10cb389123c5a22249762ad42ce36999334b85aa849d818b12843992651ad450963330d15ac266e142f58793743c2d56210a7a96b3f5fc0c4e53f58bde322b4f511637a9440c6d52b44295424495a2066d68ad5e36d))))
(br 146
(k 6 9 0xf740c296668d8f791a847b9ea40cf7528a5194589469766c64819038ca82b5091966678d89781afc528c5335662fc59ac5eb0f)
(br 156
(br 90
(k 6 10 0xaf28c2bd626d25c25c7728d0217f1986858994d12b43294256a5c8978db44486d344817ad0423e62569ea1a48162851cdda315)
(k 7 10 0x43d193c456a1a628c58a851b14819ee31546f5a09bc8ca2a25ca36290f464a1025d4659b1d43417a9f44d9153d5725698a19ab32b4b9102c54b85cab4c50b348902f52330d5f85fc34f503a93465669eab91434367e59ab5e28b058a862a2b42a57f156698a2fcf118e81946a1206638c751a35ead1))
(br 131
(k 6 9 0x68cb51508cb4506504d126eb5518548b98aafd162328b0c5408c52b573410834093a86ad52f3f0c522aada089ba1466995155056b1b2824356af7)
(br 141
(k 7 12 0x789d48d5cb349d29444ad47aa1e294f55085c912cd3d5e22757e1b4a55a9744046f0b326de25fa2d09668a162898c556a711964d8c53d61e484f750859836966655c936cd7886d2956a2743e96a9b24c1035ca6cda3da2cb35fa148aa824d9661ed41283153e858afcf12351620659a2abf43e125046912639a2478c556aad)
(br 86
(k 6 10 0x40d0f31c18e979fa2b090dab51298ab44849a2998cd3c4295a2735798e504f181b2c2581d52e879ccc784acc5f93f40de22fc8abc478ac4a53b8f117e4b8751646d78ac4a55c8972951a8b)
(k 7 13 0x1a2cd17e9d0da688d1206cb28d12b52941e2d1668a1275ea146689e4bf0b9a0a5ca162897284f1528c53d4d15a9012e48ab449d3d47a8f168a947a9a2b5ba974459a21e25fa2c5cc248a9e2d1668a308199a1297628225a2a35a9c4315168496a16aa33b8518c545c8c45bc462c3e9e1e28b21e81ad5ea2cd0f19659c0c5ca2d7e85)))))))
(br 58
(br 166
(br 95
(k 6 9 0x46966a925c54a2c3c55250a8c809012aa3dbc55a629a2cd02d8b2ad275162aacd51ae4519625c8973c5034e845ae4d1668f14356a9b)
(br 102
(k 6 9 0x4650104dac51a22de2b93442a46587b4d9660226c26d628d0de45bc5722344266e45636b514af168d540e7194184051984d4d2e2435508b24e36d15a82cd544b8d13dd0de2ad1166892ec5)
(br 123
(k 5 7 0x123097235eb0f0a94192f192a68698ab51ea5686f10d4dad596f1)
(k 7 12 0x6296c819666f20c62a5c2858e46cb931c3cc358a68c8c56a130f0c58da1ab51365c90d4055a286ad08345a95a2f121e788b53c536284b523478a2a9b9185a9e2bb29852aeccb16a5db5c59e3246c9d436468790d78a6e0622caf08f57b2c2cea19b8f58788f206323d5e2bb4183cc3c63a849759ac45296a3d54212d4da5cf11417aa858e3c57212157a34638f54bcb457972a12d58aa3))))
(br 148
(k 6 11 0x4257657a0cb328c568ad7a8f51bd33425432d20e92c64928cd8ac3c26d3f2333199a061419fbdc96c6c9fc0dea40ca315a7d15a2874f5ca2c4599ad18aafc1bc8b4655a17e8b7a8cd19a4da95a2f1)
(br 157
(br 95
(k 6 8 0x4594c335161363ed4d2e8304f7b8f1112cd0f644ae5162d48b4ba4c36836a749e4b898ce5254d8f1434b925c869e25ca25170310346cce4b8aaa330d27516b3)
(k 7 10 0x4055b2d43c8695a68bc496a322b456aec5a95a52b45e3130cb5a8f587886a62cb78bdc167099b8b34cd038ca1e434a12e4f512e52916ad78ac42a6ad808974e5078c8d14661e314ad137448abd4d2f0d5a844a2c0cab54b912cb2362b70d4c6729b08316a9722e7e112b522eb6ad26252b45e2cd))
(br 156
(k 7 13 0xc7898c57b97ef51132fdea4650f04893ab38d92e3149d51afe9e7d24653e628accc628629ed1a3148cb352e09125e6e5cbd48cc357e2e49fab456a5c5055a8978a2c3c6263157e3c59ad11465f8b128c68a1abf4d868cc4c5236abc359ab5)
(br 131
(k 6 7 0x11948c66cdc4566f4f10a2158a2c445afd5b4134449976435463984358aa357851cfc5f99b1b14256c5498c3536b5)
(br 141
(k 7 13 0xd73b9367b2cc893444dafd151627b88a9c48522d7e15245afda2f52129884d912f114f45afe023c61a3c51511538d553168b342fda22bc9891668a6c4d82ca6d7ea344ad410d66a256a4fd1578879116b1334f7918b322d7ead)
(k 7 11 0x12ecd112b508325d9a5a9193449d2d6ea5d18a25d9a25d6a710f54ccde849162256a8512e12ecd2c67e25cbf598b18aa46ad17e7a98a112d166866946895a8868f168b3450b14969e2f52d4ba19b2d48c66c3c45afc334a344ad4e2334f54242e57e225e28b086b3512b54286bacc919e25d1e2b109778b3448c9778c4c3c51681afd5b43)))))))
(br 148
(br 82
(k 6 9 0x4cc7a95a28d724254268cb424ab18193f7bc6435ccd3de6659a070f063985421848b287215689b28da2f1)
(br 70
(k 6 9 0x6689741d5a650de2b4b945a1285212c508da72bf7b9e22c52d40cab97250bde824b4f1206bf68bd42fc20563417a8a143cbf6290f1e31318e45ac4548b945afd5b15)
(br 88
(k 6 12 0x851035fc942367b92f555f92587a32554aaa45e221f4912e5d98e2ecda2fd17553462aad15a929a28c8599bd1978b34097aba4b038c91b2768da7ef7283035f856a2de2f5)
(k 7 10 0x78851916855faa443492b45225cb342cca35fb144b8495eb3121b2118a4c4b392a457e3d5e29d0cd3de1e4b8b324c97166915fab422d7e25c4fd51a7afc5f946a13e892bd53a494b93459a25ca10fa6892e4589d22c9759afd8a81))))
(br 157
(br 22
(br 88
(k 6 9 0x8ccccd1569943e9162b51984a145fc945d89fa36aeafd16929a2f51ee0d146a6c8784f5fa4cda26d2eb5)
(br 52
(k 6 10 0x869a2b516a464b54b8b578c4c878b578bdc3d8b5448f1599252b4b921292acd2ecd09765892a74789a2b54d9091f4b53444e93c8b15a5aa5d260f64d99c9722d66bf)
(k 7 10 0x10f1e3130b578bdc5c98a315a2cd09722ca64988b81afc3792e2b45ac35e28782b52ef1898f17b8c566881a6c4ba4c4b8f68b5fdc46288925d6a1a2f18990f3c5ee086a5c86a4d12b50b5809a2f1668cb22681a6c818b92d9164ccb5495094ba4c4e92e3349145acd7e81)))
(br 89
(k 6 8 0x10f3c4509e31306f78b345087aa2de2b109d3349b8d826ece678188119a56bc41eab11a6da2046948a7516bf)
(k 7 12 0x5a99a56bc48c9e2834dd0f1034d92645afc3d4b547996458569a48d1e2b1418a119ab52fc8d0f1568af5aac5263d54116a69232b1989b446d572b4788d1418f78797f391362d4d141d36e244c62bdc78b3449a06bfa0887ad51321ef716acd2fd0219a5d9368d1134dad47b99a83116bf34a2457976638cd2fe360f549afdef07)))
(br 88
(k 6 8 0x1251726b8f166a140d7a4c3cf156c54408a12fcfa3c449afcb34291522b413451af51ae4d97e14657cdda2106f72bcbb8388b19a435ae57a0c57a4cdab5)
(br 70
(k 6 9 0x43d26b921e418cb91abc8a8d14356a9b18a2d54165bdc339262e5162d49d22a8b40d36bf0f18ca025c9a213f1562b34629423141bcb254a8462b44be04d8e72d68bd43c5a2b524231e8268b1512a3)
(k 7 12 0x247593ea42a1274ad1463c942c51e2cd0a97a9722e4d13159a27536bf1ae579367b97e18a9326d9a0e6668d1579368951ad45698a6687d334c52b5063349d78859a744ea2c6688917d3a62a8c2153a9b5f85f9a25da7c9d1125fa6c205a22fc9b9e2d144a8d6a69))))))))))
(br 122
(br 88
(br 120
(k 7 11 0x27e83cbd232474d27621e5da5ca59b8a397c64214751425d234ada68af9185ac348d116ad97c544bd1b0ea2ce9f4d4588dd85322ec43d9ab38bcd408b59b36aa09950a34cd5d8378ee8b1451674f458bb8b9655b29)
(br 135
(k 7 12 0x4e95a20c9966c6d5d25698c54574972a5034e95a66c945688ab448aa059a15a8f16665b1eba92d044293225c599bc81a2c49966994e92318eb35683d9028325c41acd9b3503da36620668fa5099d675315e2951541a35020bad710a30b2c5d98245c0c3e87d4696a932cd1e1f5492bd8e22a932cd734d)
(br 140
(br 166
(k 7 11 0x2fc5f94a5aa045f9f42e52e1669f1f57e2ec932045d9268f5a904499524594631c8f5d8b911e63ab52e27ef712659c6d035f87d1ae811166597649a3d6b491460fa8d2d526af16a45516609155d8a51528d12e52ad5021ee57b2c458b554aed1e83)
(k 7 11 0x3051e63d7481a2a8d18ead1722ccad2358ecd1ee46d1613b0346e4a1224fa74ad33440ca32cd2e419d46695a8784859d5c5190d4188359bde2f351ee2fc832cc5d95a7d8d881a2a8d3348aab6828b8d714a59a47030a195bdc56c564b29))
(br 145
(k 7 10 0x9d2e44d53b250990b54dd34d7868a4a764b0329e5aa4a13a9f19a29aa9a79a35511a5ab5e631b15a8691b11a20d6b3fa68af07d334ea8115ab9a0c5428443516ad9f88d578d1494d781941494d17b94f344235a211b6f52c690fb45a7d54a7b5e3729)
(br 95
(k 6 10 0xa0a6294c54a588d2b54b8aa5ca5ac64548aa2c8aa4c4a531a7a1245aceab1b053eab1b98859a764a2b456907a2841d3e36a5d5652f71299bac64548ad055b03)
(k 7 11 0x11595a8c2347d4366235e123450d505298a8d720c4ba6606bb26214d98c0dae495315d8c14353123681c942ecc186a62818419ae818488115e1747d41b444d8fa60a066bd262b4d9b9030a18488335e2a811ae1ee819774d3e91546a3e82b5))))))
(br 82
(br 81
(k 7 10 0x972d48096a4a5e29d1172ad2962878c5cab4a5a28d0c73152e3456a25c68aac95ad480bc4ba22ac51095a95678b451b4d1823042cd3529265765990945cab3c5722525c85963a5c536822829aa9b638bbc460a02282c12caad8a14d4f9062829980bc45062e46e9ab5141555225055953656504789534d80aada32d)
(br 123
(k 7 10 0xb515af10f168a0c8790f21c995358224b0f262f10f1919072d68a6c25e324953146498a828d8784bc66061318dc3d2d0a2488da5492d535031941b2c50896a4a98c3d193c506b325e92aa60b29b3142466a98acd3a21329213355051a05981cac9898a919254c5670f0c5368c546a0e9a4942825939cac2a44c9cd670f196910a965a0e5a1519aa441b65a94bc55aab)
(br 137
(k 6 8 0xf125c629a2af097969e2454506bb092572d0a0a2e5a84ab556c725284850aac41d4329968a0cb456ca5e2bb)
(br 67
(k 7 12 0xb312e8301b69a8357892acd8e4c51981d1c7894163ab4425178d89d92925a0855cc449682c713641b069b0f1824e9665590345b5c25e7e638b38d8f1123551e2ad1413c6a30181cbc2aa835788b9f896aacf114278ab501638ad404d78d898a2b472468da4b0114232c8b5ab5e064d5314549891796c6c2e5824258f4d1365995355c961f59)
(k 6 13 0xc7045bc4495572d0a6a5b634b94258d570963865976367327e08b6896b4d136990b539aae3723022e5a84b1d56b30d132d6a534ad405297895d2832b11a91282ad0f1a8c055703)))))
(br 76
(br 160
(br 102
(k 6 9 0x819035fb443dda28796a4b9cc448a9bdd0328d7e2256a4ba0425c6d5688f90723689431771f448cb25e8921e3dcbb43ca6536063dc3bc0ca397b4662f1)
(k 7 13 0x13f252f743c9fc242ed56789315a897868a85465fcdcfb5d0f111a970fa5a8d146c0e5e0ba46b448118a235a2ab08d68bc54610278a5ca31065a8ea27c753691a14633a04fb031e21f5030f5f85aa3c41aacf1273297bd347b95e518a332d6a28d8225c5da347bd4d1e25c28d423dcaf28da3392ecd7948a31066b976b50da2eda28d5588b2eca378cb42acf181823cdabb898f1438f10cf0325c78a2d7ead))
(br 148
(br 120
(k 6 10 0x4c4b34893e9d13a3de9ecb2ec4597654ab4cd2720da28cbf392ed1a048cc4be244bb36a6c839dc2fa0d9ad1)
(k 7 12 0x40c68a8c0bed151a844e6064548696691142ada58a58676894384c0c2f89b24cda598a383833ace9f1baaafc81a363dcbf11b98b34a22fd0d3286d4544d946914c42b4d7336374f46851c6cf7508d740c46bdd150f70bf1b46b35a32316622659aa6a5a455a44d766b8bb50840d84a1848bb08b419ae5d9445785f9569120c9f519765f1ae5d9b5a32d))
(br 154
(br 120
(k 6 9 0x28cb32ec4991b9892e59881a372f3dd969d0f728d1ad119648d3625d314186d123230da4b8a327afc91b2ce221e5d93d1217c98a25a2cd)
(k 7 11 0x28428d431b0a350c0c2cc837ba06106519674b13a669033690959d5636bf1462865e2b50d2aa43a757e6685f91a9d2adee08d6bd34ad43446b36372313659ab22042cd22ab1946592659a757e19659a74a11568d7b89894446e6268a359b0f0b38b833502972ce1217e6d142518c297142b345ec22cd2f2fe021469d60822546399768d335a32d))
(br 120
(k 6 9 0x12321e346361ef0f09b669a25dc6c9f3122e0e61b5165d9468d68cb4176a39ba5a27c4b916ad28e5f15)
(br 150
(k 6 10 0x43ca32ecd10bf3454619c669ee5194c51b06a6811ee8f13630506599460e6499446daa8d73051e5d83ea8c399468d05f5186d4dafda31b2365f88323dee314bb34546ab)
(k 7 12 0x3444b956435150ce19d0a334ad45c6d7f55009f558dafc35c4f8dc8c5f99b0f988a9808919ee09ebf09f238dcc5a28d206878b3a590325e5e2ac8143433b444e5a3375190f136559830325c434819ca8d7ea11398686d43509509391b4918a39cc358252d0f4ae62b5))))))
(br 70
(br 160
(br 102
(k 6 9 0x62936910359452e22e46b90f1146c76289f2bd7335078a7caf628915c9b49f8b994a2e314b9a6a04878408a2850f791ce41465b4d4d92d0d244bc546d1)
(br 86
(k 5 8 0x31d0318e25b075dc4c57855a5d032c91640d8e8712e2e516bf)
(br 166
(k 7 10 0x31c4f94235d565d18e3448318f0f35e9681a1c3c4ab2c902688f1204d15c8ab62bdc13655a15ee2d60626cb92ad16136812e52ebf083b1c81508f10b2ab0c2c76293940cf70f1438e61ccabb1cb5a2a3)
(br 150
(k 7 9 0x55b44cb35c5792eb9172491564397e24461518c722624a2caf13e87a02975c8c72bca32ed4361172508bf1424bc4e762e428cdea11362ed4251b46522bc2e646a988b31e269b18ea343889ae42c902b510f91b455739)
(k 6 9 0x4546297268dd4284aa5aa8a18e5da84818a8b5346ea5d0f10de912058a24572424839bd4243cf74a5a285129a19299c92f3dd612c6579ef39ad82e63294ce449a0651cbe7e4a60f6d)))))
(br 148
(br 104
(k 7 9 0xa30bf4299a52e9b032369f8a126caba69b4a59397b89c9766bd365a534a6ce5e27b0f75f8bb28d3f1473978841aa49f272a308351aee5b0727228e7e29b3f8189b09b53eaa9ca8c53c9baaa726bb363614baaa1495d34a6a86aace5ef23)
(k 7 10 0x48ae446e46c506d20c4895b238d9317bafc4e58af119a2058a569427d0afa5a367b8ad0ad97a5d0729aa10af25d5a6b9135dd865a2b48999abb78c5c4ba2a28d420b92b68697584a19684b916ad083518a38da067bd557f09))
(k 7 10 0x48d7f0f3c415b1b9f91b33662202b917e519762eeb2a1a6c24b0896bdd1b3c6b618a81176a10af87c04499015199a33576f1a68f71ae5d8bb78c6c535ee66c3e63171392a84e636879e27b2367bc8d0a534558ab3da443da2cbb18e78a2e27323558891e27ba6a8e5a48c78a6c21d1778a8d9ad1)))
(br 148
(br 64
(k 6 9 0xf795ae4a14342968b29ea35f859b1c33a5641a8d427d116968fa18e57a85a2c517e2fc37a566ba864a84a744d92b27d095c94121468a5a28cf7a0ce43de82848a368d557e10751b45e2cd)
(k 7 12 0xcd19aa91221414b6267bab4c22a496b15469715232d3a12e459c55a68aac4e9077ba060da3ec6cf750422d518184da44a97bb46aa495410fa3dd9ad19c8971728b1843093f4588b81d055abf0d16695245d3a1648990e5f99a2ca9e8b1265dc5d5af10da968bf568f731c9b2ec63acc95a5a8693aa3378a32eca7c34fa25e5fd35a2a1))
(k 6 11 0x1098cae436a2e379a2a10f18bc343c61a2fd1321c89aac4d1824b92659a27173465ac50a359859aacbf6086b96719246a192a7421e1765ab94b9550a368cb4598975cd057e345e2cd))))))
(br 134
(br 88
(br 90
(k 7 11 0x4548da2a8c903306973922a81d1c23703aca9a28e9620e36d3632bb060ce5361e29b5dc4c51e9a4c91548c8aa0d96af1150ece2081c5696919c6b22a63ba6d96cd123578790b698b060626c91abc8c84f91c0d961334dc5576d7)
(k 7 10 0x4e4af0aabdd7e78c4c4f92346445afc45bc4eab935c6392e458bf3c4979da2e22e9e22a8b166f718f23117a2a2af18988aaedaead1254d9722e55a1728b45c1467d32a0e3222eb919422d364cd175ccd5e2cd))
(br 148
(k 7 11 0x1962851956898a358aaf03ea847b94681afcea25d396294f56ae46284bacc99c555a2b64631456a2e972aa56ccc4e52256bdd7f130bb5591322abb24660ccc43c0d1ad70a92b44e4fa9107da989b5189f5ca046295a994b93325a455034ceaa8b4c43e88b10b33aa89fa2cf74ce729118aaa83deaa75454fa14628d173340cf792a04428ea2455a272a362a657ecd)
(br 154
(br 76
(k 6 10 0x51d01146bb0c15a95aaf131304116f748afe96918ad22f39136bb3045692f4e58a9196c4c55881c8d31226c15ab5c5695113e224a5a6d766bcc56a11351a2491207315f891a6c4e5365da25e2cd)
(k 7 12 0x915fc4cd70b49e28b579ae2aca15cb1427317969250a34b62f395f89189143a773311259c5de2cd182272406b27ba26c512e7bb2d5e12ebf13f2ed2e51a259a2adaeb50809a50ea7a766ba260ea9b21caf17e60cecd717f132467b891b162a2e5e34f458a33dc51ab27ba5a7891446d26091305014bafe66b918296c4c89b5e2e1831513960c4c4e5125699626d82af1039889b60b5d6a8d))
(k 5 7 0x296bb16aaf013e471b5588954491cc42ed1213e47213056ad7))))
(br 138
(br 102
(br 148
(k 7 12 0xb0a4a45a0dae1ae8b59aa44b97e08d2657ea998859aa6327d1522a425d5f21aa8b335c59a5c458613aafec218422cc2a9244b18cab429499988266c33548a422fc1dd336140b1412651916bf3a84d9ae8b4688d2c69a1264dc3c628ca3ea5c22d1a28c8b3aafe72484b156ae40faad116a93a95535d4a09b294a957d3d31878912a451a04818ce2054645a657ed1)
(br 76
(k 6 10 0xad26ac518a3166b313445f89b20c19c5550546bf689535848b073a9aed8a810ad17944b1462cc56a283032b4c50fa62a6b3114f58e82d15fc6c6282ed1243ce2c519645ab52ec7)
(br 88
(k 6 10 0x43d4145ccb251ae598d72cd0e63c648d98ead09b878aa8fa6baa6812822aa9c9ac7d35e9b1b5ab44a6a462bc8ba9a798794d45d2eb9)
(k 7 11 0x28d7e27c35a8d6ad11174b868a7c975ab141aea9a08fa10e6b8c73e8a921ccb410fb4d8c89b21d1713643a2f41040d56834d5c843d2651c5c8bd0453d61a0d358a8d0b35490e21c43d054d10e8bcc45a8c726cb387c951248487a1d176284961e4666b414855a21c39d34928831acd7a6ad5a2a5))))
(br 86
(br 88
(k 6 9 0x9731c5f943a7a2c2e4f145845bc5761e24bacc78a2d8f131762ecb3638a4a9aa0aaab95f8d129ab931e33090a181867136599e61e11f1943d76d7)
(br 82
(k 7 11 0x2aca114255a322ec8b6bd04f13445d966559af210aba09e22868b0ef095d855d05ae157413c46b9726d4d65e2e455b5e42791ae1570935d2231d4278845ae6421430968a1c31d424b9e2166c7438599369192ec71a2f14c810ea163acc1b54222de2bb948d125c3baec689250ef4345a1296b1d5713)
(br 76
(k 6 9 0xb32acbb0a19b831cdb619686da0cbc5098e87156bf176b08a0aed562bc3465abb948b326c9748cab638910c72a92268ca5e313)
(k 7 10 0x52d210a7a2d7eb91a234543090935090e2428b3cb5c5f92e3455e2aca11a2f15d896a5c59a84ab63c4c3990e2836350c45c8e4221c53d16bf5c92918aab1222ae827921c2acb945afe121cc8b2ec27c8ba09e4399522825145a1dae2ec8cac28b11655b1c438c722d57410559e576296bb548ab6389117e7d314d745ca6268d))))
(br 82
(br 166
(k 7 10 0x464485965da8490b1422c9728d3e22cc187ae4163494942ad034dd55420a160a7c60a0c3e942bb8c84f946b52ac11f195895551a0da3091494856a2c4c18c9212051219caf25220d0255aed42106bb22c57916ab62972117032ada2d7)
(br 150
(k 7 12 0x264ab0d155d0441a1e2375b2c2122a3d4e4aab136c1aca1ca095220c48aada2a30a3c950e18b61495199788925655b14b9519a30914155a521568b2ee5e17268a2d0ed7060a8576438609a2285775331c25ebb509a2f14c826542bb949550b9609a29fcacd718a50aed5713)
(br 70
(k 7 10 0x1966bc646b956b915694b1448453d57413c58a5d0bb509724248b28d8a35d0e106c518b095582c576a12e43c50f2990651b162f6110e558bb8b8d75ca1443d193e84fca4bb2ad422ad7248d0f0655da1e95aad8ac1)
(k 7 10 0xb332c55b5c92a528b8a0d8525558cb2ed32a10f18b8f14382bd065d9af611432b55b1426c99106872ad13a08831aeab94b442430fac8d11766b851a268368c650f948c145c4ba1e8f117a0cdc4acbb50a1ec70d135e322bc639972b35c97925305138caed42166b124ad787ca6ba7d))))
(br 98
(k 7 13 0xb51f4b91561a32d94c4c2845a9a23b972aba6b5c0bf26cd65a2fc2466b2d89a6428d5e6b8c728d0e4c85855e84a0c4255ebb2c242a1245b5d562734b48420d565a92128e2f3108b24e2eb91762ae9e4bd2d9597f090c74c93915ebb55c4c11684aed1355b5e6a27ca58a59473151451906c145abc53d761b6aa9592b5fc2441a7295878d3d075dc4c508a1a268b55b5e5213eb91422d48b55b5e9a8d)
(k 7 11 0x26446cc13ea9ab1142484b1659a2af28a11b45438a14c8d1132bb789571329a2351229a47ac4fa1332d09b4f8bfaa8735dd354210e44d5f2d11b0458b657cdcfa8fa6ac5a309060c651a1422347d47aec16e9a4691b36a6d62d7)))))
(br 102
(br 120
(br 154
(k 7 11 0x50499087966a544c6445a2e2668bc65621174347d191173111651d54eab91022629f28d6d46985224ada5f314c889232832aa87a6d4ad10a5b0a8299a2e1468d295a21dc9ca2499a9f61146d1139286a7aed12aaa0468ac2a590845d3c22e9f5514ad1948bb344a529e68ca662c5)
(k 7 12 0x295174649f8b557842916ad116b9588892c20c28ba6b1413b45d4d37a2cc2ad52c842626f2aa8b628099c1d17553a9655b2917268844ce561034d3546d162841c41c972ccceaaad13345cb2c518ad1948ad4c9194048ca02b32c214c7717689a6b14114aa94db0cbd195d9662828926642ad0913b94d449292654d41955404ad4db454b2d))
(br 128
(k 6 10 0x29ac508925ec29c8b93169b4512343e4a0878dc646390246e762b50f2d10f8b841c0d1b43d0f25a08579a2731a291a34103254d8816295a970612349d31e4254854d072540c3e9aa5)
(br 146
(k 6 10 0x449a259afc4bad4408d128ab208159c3d0e2d420d670f2b4348835ab469aa510f2d66a9d826ce256c3cb5a6ac44188d902895a84ecc57e2fcad43d2b4ba6498962409a218b312057f29)
(k 7 14 0x13115a689734b062936bb35e6225689295a3371626b9431364992f552ccd75c8b34858a295a224cb314aa6932531264e89346932d798c3c4e90328d7213a4bd1b62cc53227cd140afc31e5e8d838a74ad0eab93469a32c7d344ad15ab316656b1c4996624d1a2152eb9588b32b408b3ac6d06d152c642e4d12c2c54683aae5021614bb142269b314c8a6c644cac2c52b45356a2052941b454b2d))))
(br 98
(br 120
(br 150
(k 7 10 0x910bf41d222355a20e9168ca456856d051a262a320f138b9a2af09f2ae82b9133504872ac565415197717266a0a2e68ceec25049dccc5994628ec628d7717146d1a68ae943909a33b2668ba8268c4d5aa5)
(k 7 12 0x368914ea04808b0c8501a288bd348958422e86a6d3cd198a3424e2e27c3dc054f45ae445d1a4e88d276c22876d29e8b9a3314a453d3b012e901277331465d85d80c5c90a522eca38b94505d3c8c244903214a5174f3469aa5))
(br 132
(br 154
(k 7 12 0x2b52d07987859a457e3056a09718473a0acd5a28697a5c0f2735697eb30ea9597ec196a642ed5a4ac4ae029d282ad55855c947ba429d155909eead8782ed422b52e24280a64c134489a9643ab557430bb40489ab5572f96a942fd22528bf34494956ad9f94b4dc90c3cbf9884bcb4bf11396931a0aad379789baab3f21e6897f318d90f10f559768925f2b1425188b28cbb1cd56d12fd828d)
(k 7 11 0x1a33743c5f931304a12fd0fae8ad68ca44b8ab56887976ab608c12cc97056a5ce6ab0c12cce65d8791f4519d52ec74c81b556a10a395b045d92e0c2ad55c84d10e65d8f7878872c32b2b52e12e993044ad828d1b421d139fab5574152860aac971762952f43090a654a7714a598971cd0ead097a1afc146bb608ab52b46532d))
(k 6 10 0x96b5c4869a96a646883c9434d908559465dc845d9464ee43333445d9474196a949189d4ee1e9692328c529612ad4546c855e21e9d11787a068d2672d5c84e8a596c85af35)))
(br 90
(br 146
(k 7 11 0x579ae992b29689b32c658d781d653aa509e8192e26ca36095a1824ba756232c2ed42608439ccab68cb54a284d12240e70f2ed124b8a160a6426d822fc9b4bac4305362ed1221ecb2ed4252c8328c519cd030eaab68a969b09)
(k 6 10 0x14590abc4c532d70976597614665609322ac6ba6682a51ae0ad4c9a34d14d90851d35a2a509b57946c13989b2fca68ad4c95340b2d2e5052f0992792f4d10244a020e74d50a957709))
(k 7 11 0x878c72ed4231d2e484f735d1355a942865243c43c656221f594a4acaac4798e145439ceb22ecc743e524a4aa94296d655777528971ec4b96699061879011852e31cbb174870f243a527b50863976a13448ca5a978b3164f27b98556a521e2065d92e8f166c78cac69b09)))))))))
(br 122
(br 101
(br 120
(br 138
(k 7 12 0x28cc711a870ba468592cd5a2344a91a56ca420ea3b18be2b5367511a2555a87999bc1fcbb56a644d90e2349957ad494854a6c93a692915e869534d209291474d0bb31ca3b8ab4b22e29490e6394f8dab40cf0f28caf9190f46c91abcc7ad859e7f233fd36927d)
(k 7 11 0x4750d21a8ea526f14f50e3a2b6527d13340c9350e3a94a648191d0f7a7ca4fa43d0315294a1af74c8639557bca43dd0b1d99d342bc1f53e57d1cce50c4de9aa1a527d16a99c34ee40c998a3d36068d9448d97d0f2313250451d3cfa0b3559992386c1c91a32206ab8bb9f9ef414cc1bcfe1bcce146ad438877bd3e5214f429bc21e863dc87a79f47ba663ab3))
(br 135
(br 142
(k 7 10 0x1dd431ef2522ab534437a2e68ae457867156af4189f2ac6f2184316a674986329a2762e93049c5cce579768352cdc9288d24cfa68933494dec7117a890253c59c5e9224c6bc8c49a9437acd5213e638ee6ba946bacd771b)
(br 166
(k 6 10 0x1192d48d0c2428f24dca48b2793e9151756a46c5aa2f191772be6f1546a3c428775a877568b545c5aa2e48d5f1546aac598b38493345e2ab91334686f4785f91a6111a669336b9bc98a4a8a9f526c7)
(k 7 10 0x274ad1a24cb345598eabd7495a6631e6315032aa5034e9151855a66c941bcab8a8ab31d5a22a8f2ac56b1eba24c812e449b1d9b411a24c8832ac3d93ed11ae9942a0646cc7246772e55a45cd126445d4abb40d1a049a653a63cc52318e41acd9b35)))
(br 95
(k 7 12 0x63aec21b47309522a4f612293638609bc86972639ec638be83a4d7733037d5442902aca0c6385f5da4e0e2ed8219c1226742a1c9489198c1e471b04d9ee66474c60ca5593b5d0be1ecab9a8ab37a144ccf6a94191d15a6120e41d312fa1526f709bc1c8713e4399e36555231724ce1b475785cd1c4ceab591362fa4d764cc9363c5419d0e09127c9bb8cdcc721e2a15a9120c9f0ce9b21d8303)
(br 90
(k 7 11 0x6bc9492b051510e3390310e55c6daf231234d92621caf35d02425312566b9832545451d8252c651e1828335d574d10333502464d740c92b045d94d235af15478831eed755d0481a3646e0e21c574a99bbdc4789d43c0d1b5288f2ac98c6e2b1d)
(br 85
(k 6 8 0xaf15ac723260a461af2354c6c141a9a1582214a911d42d0566f707745c875188ba355e15b2515b093458f1528291877a78f74d88e95a6f3450f03)
(k 7 12 0x3fc6c438fe504d133c0c15547666593450ea3094a3a6baa4439aecd998998aabc40cf78e88545e1a5689a8de9b27ca917612930acd4d7ba4d9a29a52bdca940d020ce45c6726e6ba2f7512af7429bca68f78e94d4a9851e295171ef094e85d4cf030c733c54638f735c9db1d26438438ea9d99c8aa4ca937ccc276a599c5d1b19))))))
(br 96
(br 95
(k 6 9 0x2544d9022458e7d04968251d358cacd8e26a9155ab41d64a9885590f92a376911bb4925a9c666a9d0ad2d6462b5472ee322368bd2c45a67234666b0d)
(k 7 12 0x4ea1ad70a6c357623c23d5a4ea6c31d5a4eacdae2b44ecd45688f3ed3426b171bd1e26a6329a6f86aec11f4d3e93b45d3ad741c6423252ed24bcd5665041ee8f5998f3556827c6f47aec409351bc7d47acc25d66c7a6c3c23e822a68f2069a4e91948d5386ad443440e321333587a756645c48e9325424425179ac6425d7654ca363d055aab))
(br 131
(br 95
(k 7 13 0x31c9d13a27cbba6c6c2a2f746c4293a46cceaa55442c6cf70ba1173346c99bdd26f15684fa4c536662b5e25d5dca45d8fa5653a1ee8dacd5b2508b2be9a0bb5ad363646ca6bc62e12f546ab3394c3415e8131cfa07b2e8b549aed1a15e5dc5ca495594cce1a4cd291274112a86d655b1516a10285a0842d06a21ee5461a40a4c91966a910d34526bb8d8b50b549b4424e7eb1d062b1d)
(k 7 11 0x56a3b1b3dc971174cc8194bc44563a47526142598b356ca5e2c709f0af8a9748bc34c64950d24a8ea1b1b4552643427f1547a3686a4d6a2671712615a4685d3a9493ed36662b42e8a13ed36571529e4f94d2651a6694f5685914556d2420d5a952eca5e2bb))
(br 141
(br 89
(k 7 10 0x4c9bde23c62e43c6f6baec7889abc62e7b91929a9abc42166b0f4388310aa16bb346b95a5591d4244387b6b9572587b1c3f93b4358e1020fa2fd35274f7b90d14263c750e4748e9771714f8ebdd3223a1fe52f1093a7bdc37b1c63a1d5abf)
(br 93
(k 7 13 0x6b9744f90b1d1a2cd1332666e8cc3453cee638d70c735e1f1d1a2cd4366210677049a6b438790d78c5c5fb1c87b5e9a7b16a23c67788d70ce6bc644d9aeb50cef114f94a624766e3398e4ddaf7d3788d474558a28e9dd1731d2635cbf266f1acc54879e21424a99c3c55a7735e9e4f96aa5)
(k 7 12 0x29a4295aa548c919234cb34ab12643446a3af742899116ad21a8e8932ad1d4295b3714d4d8932fbde4621c43aac43a4c4688bd661a2a4d18ea645583f9168745d26ad8a89345c3c63a56817c7da6a4d0af73dafc11d8aa85462fd1d0f70f498d72b44555b0934556c7)))
(br 146
(br 99
(k 6 10 0x2fc6159ab4a321e5f9ec24d4d8785da3aa12ad464d4255666f22a87a955a4715a6b8bb24cb322aa35086baec9311eb38784baec7b0f6b35f84b9668aab5565d0bf3d8a15283cc3cbf2ad66f7)
(k 7 11 0x27443d66cd13740d0f8e8d16685d2b44b9661f62a4fc6456a3a35d092be9b0f0ba4bad51e2d487c7428d2e28347564d78aab556bb10f40e3a475563dd0f0ab7ba1e81c8c9721eb34e8b30f791a2a59aad5abf))
(br 151
(k 7 11 0xa33dc7bc8c972ac335eed71e23c491a2a78a530d998b34b89f8180c2b399a2a78a2c78a6659a5c49a46252a0a4e2a59c0d5abf232788a13c4ab9588a87d8c89729445c55e2a309784a2aab129425155f90910e37a6b338cacd5ac7)
(k 7 11 0x3c566cd094c55561dc9712e3b9671d22e44d1715788ab2568ea52f1a7807b3ed463af186aec21e668490922c22e3ab38783d90f330ba8b788a0c550955b1c173099a859aec974cc2e4c7a0c0c3d96624cb25461af18e89f9ee932667ba7e7b206175e2638789edeeb394884a92a08c7ac8f12e52733127298a93f1570f3de46bf)))))))
(br 134
(br 102
(br 101
(k 7 11 0x10ea324cde65043ab5664ccacc960e8a831d26439bd178c88ea1c43a532518e9991a849d8ea438b348e6a4d532f11075186f22a98a463dd0336a1d363dc369233299c8aaed26b505d9aeb5908f7928af8a8b190ea30a324cee6baec5190ec72bc59bde6afb)
(br 89
(k 7 11 0x3288ace5254da8c429291475992a2b072ae1bcca8aab4928a324b0718e4ccc61950e45652ad50c8c99933a9a2e53e5e10e6f45d3512f2f5188735e36555154760f1922e2b63a11631d5737947392ab1b42843a2ea39abc4928750ea8745e6a21c9cb1cf710e7ba2e978f792d655afb)
(k 7 12 0x7727e8a92945d2ea312f4ba6410a773c4fb10a9751ae419e2a4b9154ca6c7d8ee3ec1eceaf14b84a69f192b2fb8aab45a9e3071e27d89322a2163aa31464ca0ebb5093f41d23454459e27d86f3ed2ebb1164392e7888710f597da8d5ac70fb2d53212f7da5d5ad7)))
(br 90
(br 107
(k 6 8 0x4da648f0ce97055a3e371509b8c827c0caf9188ca3cab17681923566369b156af8ab2c5353e2bd96207470fb23206a5a464ee333507d8d87d81c4536c1)
(k 7 13 0x23cc1182bf0a11963a46c4ec0cf741c7ba066d65a1c3de8e19c973de2646d078e84aa7c999ef4744d824551948d470ee0cf1b40c1e2934cd039fbdcda46cf783c7596262cb11b49467266631514688a5c4651d49c1d769b12660890a6678892a47598ad1c45d0660a0e41c4393731b068a98883456b33917e8ca4683c7596af))
(br 74
(br 107
(k 6 7 0x196af3dc59c6c639822bc92b1c54c6d5632c3eb051b230f75698e45576194639767bab5960c68b99582fb)
(br 92
(k 7 9 0x9731c8b11663c6cf6bf22e1e27b3ee222fc8bc648bbc60ebb1e27d8775583da2d174b8fb638bb1569127e8d878964a7a266d459ec9aa9a46eb3155fab4509e226caf4ec875f9198b843b1caf0bf2b69a59bddf6cb)
(k 7 11 0xca55c648384568e8d4c86d222591848d1064899582bf32c2666e7da323049932aec10e5591578a2c2458256a5c2cd318883da6d82f75f84c982bf17e7d032bc5663c556ad08b7d88b788ad55a458e22b5522a60bec9783e9233f88bc577130f14989b2ac935f9154645f9f6237373ee628aa64318bf3c527075d8fb1f618e32bb608988bf92a2e631425fa66455198b88bcc5f68326698c8d96af)))
(br 86
(br 107
(k 5 8 0x1668a8f6970936598e305762ec978deb324d2f191764958eab1763066624ac17b8a6b062afb)
(br 92
(k 7 10 0x3ec81afc2fe0622d8f2313f99aae970f1838bf116bb1f6c73d9d422e9712f078c9f63ed9607b91a5ca6bc489bed8e15649a44638c78d8999273b2474f27f13459ed7e8529e272a4a35199a84588b498519bc935dd3e9a2ec78c5c4b99618d7663beeb315)
(br 137
(k 7 10 0x773e9221dcb325c4b96745455e2bb078a1c9110f154583b9944cc5517245762cc7b0fbacc5478a2a914b822cf6b30fb9aaaa92a45eebf08ad65f628e4622aa31f6b3378f11f63ed23518f13ed66651e226b3f7dc550e4548ad552326a92a2afb28a8abc522c7)
(k 7 12 0x7b9228540c2cdee81aac9704d9845593343a14977ba0719266266874289b0ca3da1e064bc8c26c518b3aaa1e66f11e21944ba0f191664bbc536bb2464b899d5485789564644ba07231553d8ca42bc50ec70b322d0a25c8d916853d87f166c740c59a5cca10391a0e1fc81a3687599942ac9312655d4cda48cee2764394c5f59a1522bf))))
(k 7 13 0x494fb44caf2e51d08ea1caf509073ed72c724a8b82160e7d50881c753323a57c96461ef1d8c899788af7db2c24d0a31d0365824c33acd32609f62626275305360eacb57821cea4fb2d720fa9930460a6c41d2365abc2ad3224a4cc8d971d329354941964a81cc481c8c32acc929e30723a40e46494f183892c0e62cb26ac148afc2e4c123681a66cb9188ba529ab063207b24deecb305f6d7)))))
(br 138
(br 102
(br 99
(k 7 10 0x8cb2cb90a35c88b56a5c11657ae4d151884a5c51a1c89a2d5a23499132af21257a1d96fb08d518ad44d160af8ca8c9714644d5a8b31891c4c6bb2d260febb0faa324657a268b1a23ba26934c819672a3146ad0ad518a557b2d0ea1)
(br 101
(k 6 9 0x68ad443a8415319344ea24e2e40ca314652abc8cc6d0e2b44395ea10b335d5319057a1d42d194994578af41c57b5d1714657a1d421f46b9bcd145e1e126d72bc57a1df6b9)
(k 7 12 0x133251471903b9294b994aaa05464ca84077499945056a7da05464cb441b52643c34526a13ec2c9f69732ab41bc7d212973ed461f69756ae421ce246cce2e632212873ec464ca5ca5c41d024252e1f48e9950ea151841d179490f1fcfb28d0e0de84ca52e6556acc43d1b5991b4d89124d76424fb1095dae52ed7)))
(br 86
(br 107
(k 7 11 0x1f60df3348d2e87a6c4bacc4de0626c9313649ca61e5c81bcfea18db2c18c479726f11e5ca4e321bc37b061e24c37cdc3f92eb926649a3df6bb0a10de8f25d760de84a5d66c71966892e25c48868d5d1e4b94c3ecf284c4c84a4d76494d1222898870ba97a1c258eab)
(br 137
(k 7 12 0x15678a2ca325c23a469f68725ef107dce50eb91730745897926f11f6b94bafc3b92e3ed1e20ebf3ed720aa9f4cf2f02ed052945933077885ca5d56bb11e4bd43848a123c971bc2ab2f259f6875987d8c19c8c19198c87518f12fd23272fb1f65292f91a726f246284fb9ca1d1624556c7)
(br 132
(k 7 11 0x3ec55c644d89b6888f2e51b1734d8c877172977d94f12e5f55aec0a343cdd4210f03142a35585d9dc51a1df6cb0bb2cccb196879b85552659a1e360b38da0687559354654928e88d5572bf1f6819195185268659aac18e8659afc51967192f87d8a350b2d0ec7)
(br 142
(k 7 12 0xbf02ac8b36d0eb2f107f8d91b9188bc6d562e4ab87855cdd0f5d95d10f41638c72ac22d5622d8e87053d267d9f94345ae443ac6a7a2f1b5fd243385c90e7d26428487a0c6cfe46c43a8499a36f12ad4611e5cc3c9085c9fcdaf108b23a9eab5d8f146cab0a1d3d16b90ab4461e8d91b99a1d7e28cb311b37933234cd772462653365a1d8f551425d88b21d8e23c9b14663a1d56d1)
(k 7 11 0xb2bb1468db1c24d7e7d17e8b1e21bc87658876388b10e935fccc658935fc5c40c87a4cfe3ec7714d78965464b9161fc97206ab10e4fd1b3f92e930a6a4eaa14d117d9354a53f1e43c9e36d12ea3d56868b5f89495683a2e7f12623855a2cd1a18a324cfa771f60a3432867b1bc9345a5d774f)))))
(br 90
(br 107
(k 6 10 0xfa9b2ac558832ae361a3092ac8b9571b47aec046d0fa495e63479f536c115e4d90e26e3640c872364dd5e6329b194784aabd56cb)
(k 7 10 0x25a848d95612d1ed1157132945193219d078d9e25348d09bc6e631d47a6c45e3660a264251d4395e47483c6cf14dafc254d14788e8d1a6a2e8f5287d08d43d1e1b557312364c5075089ba3c36aada31d4d8ab46c36c2446d422068f2ada31d4391d21ea3a6e4dd0f8ba3c50a32f10ea2948f418a111ed18ea1c20d0f4a84a9b51d68aad5ecb))
(k 7 11 0x2cd7214910f338ff193ea6d82d71661829b0c18cb5cfa11946b052a45ca6a3b075094d4443e87da7a14a35caec464d73e845a5c5d92643a352a2127dc444b9168f2468523aa35c9a22cc9323b071268f50b1c18f5d3e917468d72e46bb1e9a4a54d45cd18e863a86460af31d434d0870ced737a363245c2bdae8eca445d1a2347d6b8d18ea3c5dae46ba3ac7878b935c6b972bb10e47abc46a126bb1df6cb))))
(br 102
(br 120
(k 7 10 0x4d54d26441d964cca42d49965c744fc3096663a2e420df4f0da4731c21d1b458deb313237b2e3aad2828b91657848ceaa332e6a2b4214decb8eae42ec21642b38389ace5071734d26a5cb1c9aacd462eca2b1d5a30a49d1459cd42850e49bec508a149ad59719)
(br 146
(k 7 10 0x1ec56a9494902971764d84caec9326e624bb5c1dcd7879f69b84da8487b466246d293dc4a61e7d9dc344a14fcdc8c9f68752b2c2b5f632ca324c49996a5508bb28c194f6ad4bb1c32936568659944e98e32ab61e08763ab5f626a9d276a6b1e32b3)
(k 7 12 0x1a28c96b1b04baecc713a63a36b3aa88cacc4bb1d4aad05697268c3c1bc56a4cb332a84fbaa84098ea123250b454a464d14c468a956acb14231da225c5dbed7221e5ab44639af198d84aeaa31e32a12622154210e7ba0cc78c89f26c4093a83878c77db449896635c9f21c21c858c9bd4235df6b96590f10f3ed963ec3a8c68bc65669d1f64bae47d88b21d424bb1d5b35)))
(br 142
(br 90
(k 6 9 0x3c48f23298b5c8da0ea11312863688a0ebf1034264a5550713649a0e23c8752996321ee8b90e57a94f150b2c838af21c8da950742596d1)
(br 82
(k 7 11 0x166a125e4a5190325d5ac71728c8a19294321f1b2e4a1a3287843cc7434bb1d5abb1a22b4b93463240cf731caf18ebb50b2c26256c3c819ef19658871164248b468a322d2ead638c732cbb2065dc3c6b976975c843c3c40d9643d031968763a35a3111722e54603dd3c47aa9b453eab212331756846516b9143575465989d95d3190f4345ab58ef1)
(br 120
(k 6 11 0x65d142669fa2cf73d92e1dc32a5c1dc479f92e6d5d84593311638672ecc73dc638b2a6ccc244930fe9b126879f9b59631ccb18e65a144451b3dd7e6388d94687659956755)
(br 136
(k 7 10 0x42556970f7558ab308a188759aae06cb097aa9ae8c90f25d7225c36b5d56bb0875990748d1a11659c3d194b89748cb31252c966871234c9094bb5d56c71762145c98ebb3d8bb8385c91c594b8aaa3290a1421d2e8199566bf2066b86baad8e2ad76d1)
(k 7 10 0xab4291981b2c49a06bf2ec5357610a81976cb8c82ad0acb31c639aea6aee1e286b931c5c98ea6aed7e7b0855d849ae57e1958e2fe4a971551af2587a32558878852ee6e4ea847ba06ab6590f2ac97638819ee6392d7eb3)))))
(br 86
(br 132
(k 7 12 0x2b288a530f3ecab21e7d956cb232878972edf655b1cbf045976a16397e31d2e10f40d56cb2fc43cfb3c8a340e32c73dd3425c87b5cca195193ec309af0f2ad9606f30c3c37976fb206ab25d8e18e4b1767d8c35913e2adef3510f40cf731c9932c44638ab31d0e3dd357eb3021e96b35f94d8794d7d8ab0da4187ba4d3632c1)
(k 6 8 0x1765196655b1c25cab7b855bdd7e5d8a32ecb32ad8f132064b976182bb478bb2cc305669763825e470f1664bbdd56d7))
(k 7 11 0x9d0ab46cda4eb2cbb13a5dc4c43d032ed96a529a558974e95d4e596af08f4d90f11f03659760cb879b556d70c113e6bc0c8897e974e843a150325c8189f20d8227d0f4bafc6592e13a9b60b5c4baee9b09)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 119 (by decide) [] [106, 121, 103, 100] (by decide) OMA.W315FirstRed.r_bits119 OMA.W315FirstRed.b_bits119
      OMA.W315FirstRed.closed119 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4) h3 h15
