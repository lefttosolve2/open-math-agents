import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1.H4.R1.H2`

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

def rootR115 : Nat := 0x81100000000000000000000000000
def rootB115 : Nat := 0x200000000000000000000000087e800820000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 108 ∨ x.val = 115 ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 < x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([89, 107, 95, 119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 97
(br 98
(br 91
(br 77
(k 7 11 0x12f3fc358f2434f166879334b70f1d24281e32f89a6e67668f116cf3031027888f9f31b21ef121eff27287c350a3c50d29a3fe7f0548bdc3e6363e5053cd031e22461af73791321a4951978d3d1f8791e8b074bfd01918ff958798190d3c4ff21a789ff2189889be4949fe234911d61b0520a3cc063e44446c0489a1ef10f648c3481bfdee97)
(br 83
(k 7 9 0x8d0e6990993e61e43cf38184c9f30f1f2f37ba140a5829ce3640c3fd9a43e0b1b0a19cd4af72da444163608dc165a66a952221e8196c20cba43441cf4b71b4c88d8f1205eea50f18da063c5ef3120646d2b7fa0a78cfd1a7f)
(br 82
(k 7 10 0x10f95a0c8da3c46d1e1fecd15b8dc14f741a4487a3646e6e236778f90320c878f13fdee6b89901236831ae567f0be4ad062572d47a5c26f1b4786b898730ea829ec8da768f1ae0e23a88bfcf90d7011337fa369bc1656af099d1479bc60e0598d9e73f2668dc7cee2432520a1be0679cdc2673782a4301479012370520246e0b370af9bc4d068b)
(k 7 11 0x23a49d4b45428b3657050f921b0595a5c94a3a20e8f82a443988323c39c7d2e41cb620e770fe48a3c335f219af979a0e36256731ee8522652e567f3583ce7e4be1f0708292279cfe0e770f94151387a0c86855668ba8f45a6443de246e1a4f5137c88f819ee1ef0d23483a9a46c152211e419ec869f220e0b2b4b92947420e2644ca69ae56f911d4792246d0611e419ad3395c155ea1))))
(br 83
(br 121
(br 117
(k 5 7 0x1359ec3c4f50a3dd3d3f91d81a1ef90f78c94b8e89aa8a96a543bbde3f01)
(k 7 11 0x8291714d52c142751d89a0af93fc6c4e8f198a0e09d899fdf30f23a416565bd1e41e1e24497a223e67a9d2789ec5c559373725f2b3fc0c8289d8884c91b1198896a0a992441327b8087b88a754a2271b2371f11b44e6a3c51b92a149a8288f34592a75f2f7087a36223a47490f3dd3b11091a6c154a29f334bc82cae0e23d1b20a6d4f4264f31d1452964a2073d8ea75f2d3))
(br 116
(k 6 8 0x88bdc27e52b3636ff14d11b2981866c65fe2774d11b298391b82a4496a7e8a915296362bcd346e0e4fcaf15f330c25499a39c6dff1d)
(br 131
(br 72
(k 5 9 0x23a8129452c144751a2573f2573343d1b829c410f0d46a1423a79819a633487a37052d9d699)
(k 7 10 0x19a8d07914acd4b91a7b0d39788d66a14578d346ceb4e8a925c40abc4e89d469c4b31d1024392a13a4bc7482b351a4c88ea0a5d20aa51d66f2567592d1e05b3ad7b152529799b0d42c3c43c8babc3c93b039d82353b0325a3c9454753a9710243d1a4c9214151ed30bd408a52049d3d8a52f51eaf9588ec85d701))
(br 136
(k 7 12 0x2748d3e42960a7c90b0f097668975287bb351a234cd1fe2359b2b4296443a2643c57c6d9a2572144c15f3343d3f958738db35fe23447a9426e1e998284c8ff3dd6c429331b7ba0c968a9235ee5791312f3322ef725f034e86d2548d2751e43c47a1ed30f64dbdc4da0d3301)
(br 141
(k 6 10 0x41414af19889abc5d64144eb35f30f21a7c8a5828a5334ff3e452c166a8310552a448a917868cd4d43adef0d468ff20c75c3d7a4347baf4cd7ca141cc7f215f21fc7ca15063fd0d4152299)
(k 7 10 0xeb8bbe495c1457a66699d70122a989d70f0a51e47c94a9d80835a9523031227b8f77c90f8290512d1e93a791d6f7079818978fa1e43d033acff531433f8d30f71e47aeb8f9de020feab0fe9b21a82a444ba067b89791895a067f0f2978ac065e99))))))
(br 87
(br 71
(br 131
(k 6 9 0x5ea2321122e92764ac6129b1599c14cd1111d71597a427493b236938287566d8492a02336b6498819d91d7590f2455b0e292cac5ec047ca225ed866643)
(k 7 11 0x4ec99bfceb0cd7c8914760b1b075cd61e23a8799b117f90f49448a3a52c6e0a25c8ba94eb80d0c19b35869357f8950a52aeaacd7c88929aa53e44dcbb1582852c3c5e836a554b0114b3c8a5c5d2af906d0cd449769a49d337c8691b53d4cd4b059282ed351522aa520a8ebfdd214acd22a4a89399a53e2a834dd4b0519a5552af914d8294d4ac06232b))
(br 116
(k 7 9 0x46c78a2a14b358dcacf711d1124451b52b3656ff26a8e89aa94917b91582c4c5e91b5286b9585e902972369311b2ca963a2948148c1c233175289719a932565619a89102970cd9aa54938cd8d9154648ac5e721358ab3656a541852c1522fb)
(k 7 11 0x1051fecd202156a513980a74d622455a941ef5b3e66a9d41c4c2fa561ee9d8082e99aa52427b99a9d41bec4b9264890d3c48dc4d121d72550852a2456e3aa123a80a74932f83c512a52728ea84414bd78902910f1958cd8e889a46723c53980a74d62729312e19a814e888a0b0f0e7014a895415265f0f1415223fc734a886aa42ece448bc5265323a17af1488733352a3e43c6528ea041e9e2bd4e9ace307)))
(br 85
(br 71
(br 75
(k 6 9 0x43e4b431053aa1f1f07fa0a757492a11d7fa0ae923a66c44e2242752426d21e7192cac9691a254a5928a52562301)
(br 69
(k 6 11 0x20a7cc6c3aa02445e70320a7c93340511798a6bcc6722a7c94b018192d14b0187cac3aa1e66825c750f8284751b43d2d8298539335e6264454ba5ea549b8829869a90a96031f)
(k 7 12 0x9bc0c79bac414f995925879057991f496021d67c9dd2b40e3ad314a2253520e1a41475c3c93a2e87bce4a3ac43e5aa58088d9d67ca0a7543c3a505334e2f30797588d69c063e0daa520c47512335f2711324690358d2d52c065620af310190a728ab4c23a89454a582c6c4be02404f23cd9aeb07c94a67566568087914a98ba505222cd79c0e6e7f)))
(br 121
(br 63
(k 7 11 0x2226d4daa45e8ba891024fc20e7e5d88888a3b3d24e448819cc4c444e240b35f29d139409133d82f99a7b8880bf3d9899b1111166c144fe231d2ea34335f23e63a475052e93127a1559af908d1767a0e3391759b3f88a6449c88ba4cd19a9b9b9012368395866a6e3e0bb0514d82c9df626c831ac45c3c44c6e26a5)
(k 6 9 0xeb13af91d63ed131c5f2811019aa3a47c8923f3f829748fa1f1112f9b8668e71b7d911414f949ceb23675a7e8b1d688854cfc8982b4e3e77))
(br 116
(k 6 9 0x159236a53fcac27f1b454ba47d150ff1b52c744e626052b34fe9b95c0c4fcce11a6781899224a52344494a46c0cfe040ce4ce334eb3f4bbec818bd1073d0894dc75033f92b2669fc752eff)
(k 7 9 0x1133e50311a4bcac899f62748d4d99c8326647da611a4593b2f81c04819fe3fd2f808791cc4e59a677d8d322c69917018f9254444bcbefb1474065e4143c87997c063e774b87540446c6b89d2c46cbe3bc7c415019690540e3a4161a3e50f2230366a6cfe99))))
(br 84
(br 76
(k 7 12 0x1d64abec79a0c444819ee82c6cae4461a434f77fa6c34c7fc6ceb8392d20a2ec34cd7d8828cb0705d828cb1f4583ecf73ce223de0b1b20b0d2028ebfd367720a3ec83398834e88386a1c20f293e9070fa1f6023abecbe22d0119b5b3ac41491c34ea436031f21a48905434ea43602fb3b87dc450697)
(br 116
(k 6 9 0x26e7e26e36ff23a79c4446cff8e8da1ff1d3a846e3a9311d3ba2cbb051f63b846e0a474f3839dd163fc95bc52e2367f20a7dcfc95a36ff4189ea3a7f11b8ebfc8a91536bc536a5)
(k 7 11 0x1f67b8fb2e85d106951f64d89d4397c80901416268b1f626e5612eff3dd06cd3dc4488a0a2952923a75267053b9291d50523a2948e9d6424a91b829dd26415132543363a1d60a714b91d06f388d343cbb0523a80a1f1143c1c3dd13041bde9b0152a3a47c831ee66a6c8788846e3e839dc26707399e28707f8d94d78a6e0af3)))
(br 82
(br 71
(br 78
(k 5 7 0x43e4a41e22176032f206839e280c84929077ca22cd)
(br 155
(k 6 8 0x83bac3ccee95a071b1058d8929078ab35d6911a626e061d24ac0c39c163620279a5479b35d67f0cd7c8f380832c7d1b82866d1d6f1e733838f1415191e63ce0aa122a82996068b)
(br 144
(k 6 10 0x23e12b11494bbc6e5705074a5c8325656ff24a3a482a2325256570307592888c3d2b0711d41516117054b53301)
(br 166
(k 7 11 0x8b3344464e999d6698958dbfc92915222951e28dc965703045e4e69c951ba192d22c4b52779b4d1b8f90324b2d1e281a2c8aa4e4b515b09e2d346e57051e634c99a370506d45a5a8db364a1334b51669bcc1b4618aa452b0712f75899c152e41d1f0bb2f4151701)
(k 6 9 0x40657033ac82a3a8c9054760283d4482a0283cb4749154465683b4c4548b80896c05114a8f34444b9a7078288cbc5054444452b0766847636ff2570540c4ac1dd363)))))
(br 116
(k 7 11 0xde4151d7fa444ccf383905236f38f87ba073720a416264fe0ef137a2c818838d91b7d841c6c46d13829137ba073710589bc516115414fa4157a8ec6c4ae4e81bfc4ae26f14d9fc4f62292a2a137030ef0727e465217bbee8a44c9b13641cade21f6959073f1f69599c4dbddfe97)
(br 76
(k 6 10 0x9111b1960e1963e8b06b89877255f6419033e4f725681a2b051ee2560a4911b4a905405eeff0f366a05367f080cb5ee4459a22280bdc44502cda293a17c3b9071113f3bc1dfe97)
(k 7 10 0x66a0af13ba2c698cd20a66bc4ff3ba5c4e897335fe13a978b84b99aff82c44338812744643dc95ee6692582a26f13f87723220e6e465137886b0f19ba0cfe1e3073b9743dccd20e6e20c6b9586b8391b26ef78999d16f3))))
(k 0 0 0x0)))))))
(br 102
(br 121
(br 91
(k 7 10 0x41c5291327f07519ac51a364589fa2e0e22d1b8f9dc958899fd0f4c91125683c155221e9fcec8b4ac43e631b52a0c4592512e7ca0f054c8639ac96cac95a3f1b20e8f841dbc7f9ba2d4a8f11343de2215f247e0a0bf3f20687a23311454292b47e0af94c8f923e47c15620de87895c463e8123c878f789bc54a9b)
(br 84
(k 7 13 0x2951d08d3b822ceb839f73f4193f1fd1f26c878e93ecfe835288d26c839a81d645dee0e7dcfc7f47c46cd47d92e52828c8bbdcfd0f83cb52b1110612eab149529131b07638a6e3e222970fe8fa962649c1fd1f55cfc4fcfec727eadc6df61173f2233343e0f05)
(br 82
(br 77
(k 7 12 0x6792c0c819f244c89a4e8dba4378be224cf258493527e3791e87a34378ce30cb6234724e81a1e6b03ba8e4e445058da1f1f12d88a3607b92c25114e91378bdc4961224a818890f2869bc26aa1259bc251128844903090fb4ad031196a0a43c93a1e7bc4de27f)
(k 7 10 0x47ceea320c7da424e8439ba3c0d6a33792e3ed1f0f789a3e8b2acee419034748792d83bc446d277d9070cf3774c2483a56237498f867256c79bc147da3e13b1b3ae564ad1f938973acc7a1c451e8d2267d91322284bed2a2ac32c4449d570511655c4c8891f485278293f4bd2784becee117134acfb419090eb4ec3c8ba4e2ae0675cdc7591d81a0a88cac8891175a1f1f0b7cb62231d2784bed1e7f))
(br 88
(k 6 9 0x5da6bed07226839074781fe8e6d20537250fe40a5a0ff13a2be423423c8fa5e8665a289708f4bd0c4b8da9b92c4450d368384193647d0d2f05)
(br 85
(k 7 11 0x12a47be4eb1057d87725e3e3eceb25d1e1f2c73ac2551f3ba5c7592e8fa18829f2912741ce1206b99a062244d1f7ca566a711133ec44cf63ed134bcd6124d60a4141467b4fcd69588a341d5054c9310fb4e932f93ad064d48121e7c85d82a447ca2282a651e7f0a3a230343cce20a9909d9aa0af943c44657033f893a0a89a1e88d9488ce52e9b)
(k 5 7 0xfe6b10244cfb939059a9dc206128292e47df29b04164efb7ca0e8f))))))
(br 135
(br 131
(k 7 11 0x20a8f25caf17a8e9da428ed4a84b3b51182a9c4156223d4a23a94bb4479e28dc154e8d04569292a3d621da9d12576a8495578a9a3d4a085869db3b46ca9a3a8889d2348594bad4f190f63ad0e2550d2752e3b4275d7114184cc54266370553aa43d9052252e264d62672b14a4c96c95a5c54d4aaf4189912b4b95e83133251054c9c51e1e24c91b4896c5291214a82c6d2225a3ccad1b4c9cd4eb7)
(br 91
(k 7 12 0x990f9296363b50d14a1ac7f4cbe4359114a51b31e663fc1656832364c4f9a182960a7ca0d251c6568f023b1deea7a56207470993e4a563bde264151911e2958eed8fa6c4151a4148d5493b4154a11b2912b7c98c7c88dbe4e250cb705489431ac9b23f1b2064fe0a4b4797ccad32a7)
(br 71
(k 7 10 0x20a8acac8f91512e9512aaf1d641506b1105419214aa947ca0a8c8712766aa795c443889ac35d629e6226b313ac4d93a4d4e2f99584d4e2f90e2eb8fc6c2960a27531295e2818ed2644d686ab295d725)
(k 7 10 0x7ba3ea5129758a19a434a0c6f389353b50546936a71292ac52c1506254a925682a94854d9192321ae6b2b0ab5292a4ad254ed0c47d2b9a87fcad1b29ea9bae3223717416868553c441ecab25e2646c548a9639113fcad0611b82aa488a1a4348ebc64a2948d9573f3e60b4353840e1a7898f2307c9fd56811568d9e21b46763a94252559fe568fc453699))))
(br 142
(br 131
(k 7 12 0xeb23e47a8caf0a30eb46cb284a3e8f5289fa76a30df1b2ab0308f52939444caeb53a344fd46578a723e062343788f8fa95d719045cae7e819d640ceb1d69708b81a36759dcaf1053d91aa72c93b117030e2579471b0e2eb22a46e0aa73783b8e253bae3ea92769590d1172b9f89788b9f9dc86a9c4ca3e06105529524c9dc5493257a0c5295e8f082975225293246a9e36b7)
(br 116
(k 6 10 0x13653cfc5b94f23424558bd2a846aaca12a4ca5544baac22d1b41aa4ea22c16e8b9b94f3311657c4c99a7e20e4f2b22653c6d4aff)
(br 91
(k 7 10 0x1f28188f12563c7e0a9b0f951a0640cff0ca2ebe423d0d2ec1636a711a434ea11b1311aa78183b91b539748690d47e7e7123f4d82aa481895bfe9a272a6bfd033a88f20ca0a2450c6b8992f8f974556563fcc78fd3422c674fc47c6d224dd132582a9429e468d889a3f157c90d47dfe4ad1381823d8f2b44c9f9f30d14e479364cd273ac7e0a99)
(br 81
(k 6 10 0x7c9d6711568d9d73714a75c943781beb7054963614b2581a6c1c5f21c52582c7c46d1f7c91f0f90df5b86c6e0a1d644c9488c6606a724a2948dc560612546ceea5293158287f0fe8fa6df313)
(br 76
(k 7 10 0x1d4544eb93c949393649e22f905299e4a2227f1155594a8f958c71114bcee7f0be444fe9b8992511f1b53c0c14a8f29e36888c789a1a8fbfc4da2631e3e4fe1a4cd0315152c9e4a11e430ee4191ec726e3705)
(k 7 11 0xab26c8ca1a3fe86a7232234235ff4346556a5053d0dfe86aa47c852a0a8d2e82960a8da68eb40cadc14aabe4e20e2911f2af1f2bd17aa7868a711a8c82bc7f9ba047fa068d46556a58890329c84a0682a8476a74bd11b49e0a0da9b0ca9d81a964a8f))))))
(br 149
(br 91
(k 7 12 0x27e8b1294367e972bc10653aa521768ed24e8da9632106a514b358893f12f2786bfc264be264a54786397c8f4d915434549654f0311b5392929c9b10a975894a1fe46e8a46e1a8525aa50f246e5a156ab154cbe425c991fe868af8da24be264d624281a6e9929425b3752a451e10d8fa5c528918fb1d361cc7f539274fc9f9119984494a4bd8e4eff0935893352abc31d1e31c677f89357c6d0705)
(br 71
(br 87
(k 6 7 0x55636f90f92ab158dc148c8f938911223153fbec14b197492114b2788889232a52aaf98dbfc88a0b07)
(br 82
(k 6 9 0x20cc72748a893c960a889fc8892546e0a1050da42c94cea181a6c41e4213a5920f172ae220ce96c451b82a3493a36083338e71b7d856ccf1b08da6a22eb7f8a0c949288da6c460719)
(k 7 11 0x1153e48a9f303339110957cc6d19459153e4454cf033f89920a8d1f286a22829c482c94954baac3fc1c62292c152e4448dbec3aa33038a9154343890711759154d48aa5a82873aac6df219d0521a88bac9720a8d83ac41ff1152d2e1f33522b198da0611b489a4328aa42ac49920e88a35d6a7)))
(br 116
(k 7 11 0x3ecff3da2a4541d6069b3f87da6d2eab10341cff435154c87fa0e224fc4b8ab3fc54454ff0341c4d632ff76aa483841c85fe4fc93bfc2ad37033fa942225e91152a0dfe12b112222566b157d852aa60eaf)
(br 131
(k 6 9 0x3fc8d094c450d9f8718f911435057faa43b51175882c452e1da88bac1ecb297468830ed414b27b54a9c29e1a88a0a44453c1552af)
(k 7 11 0x9b136a510d3fdd63fce6a712a20d4a26c9f93f31dfe835480e3354e90554a0d5e2bc469654e0ff4ba0c1460682906a511b10346a74b2a742c448d9527d9253fde259492d640be9b29d2581ca61a7c881bec2958e9b29c4d8af93c94419363ed5e53c6e0a10d14ac714aab3fa6c5483fbec3fd0d279f9057fa0e2299)))))
(br 72
(br 131
(k 7 11 0xed4140caed96a0aa325a29d297693346e0a8d09d3789747a463c49d23dda414ed04a50b3f76bad4e0a322c8eed14e23eeb46c8f4d2370552c6409520d4a7fc569a1ff159488fa7f1b29aff09dc6dd29cc549cca5da1173f117331fe3794f1b82aa43da7e818ff47c8314a8f40cada6641cfd164fc7ca0b1f3fc8323e9fa9c27a3e36b7)
(br 91
(k 7 11 0x11eed27f050e99bc54818a77f90314b1b82c64478f9237054d8f720b1b53c3422c8ac6dfe1364fc7718d4f1b7c84dbdc4948f99a2c56e6e3891e1b4714d93f53c6c14b1b478c71131b4dd8e0b1f2067b9f22528fbdc86a52ff1e232be67313)
(br 116
(k 6 10 0x4540ff157d9ff351fe53ca42ac5c58e46cc71063fcfd57157d8a7465fe1531581bb4818fb8a935535710ff3de6a3dd03a69a632a5)
(br 81
(k 7 10 0x226bd2328689b92c0c0df1b53a2626a711353886f4dc6e3ef924a0f92951f430f92951f378da2622c7c91223d4b1b08a94a8f1be37638fc1482a1a11914b058f9dc524575e8328ba38d260a6f12a38a3e364343e53589c5672fb)
(k 7 11 0x2271512726d564154f0d20686a0a1164ec0d1f250ff1bd062a4ee09963c7c6f4d8f94149b23282a34868f94163e995384366213733bee2a43539272717c9193e49a9da8abec9ac35d6ab1f6a50e23aca58ca9d1f1b)))))
(br 65
(br 156
(br 131
(k 7 9 0xed44552fb058a328f3fe668b08f5888d528ff548479fe8b5b94f1b088a351958911223195287127e8d538ed27f1154bac5b8b18c88cccc8ca475b162294b18c96f1b25852d6e222c47694252963192a5f6af)
(k 7 10 0x4d413a8f15f3715ea78d8af89be49a90a46d4a0f957c6e1a1fc2956e74abe26f70eb15e1eceb13a3aa96871b8ca1a1ee2bc7b99d6c63aac4d5d256d6e8b111529f28ac6e26ff0851566731e7e265fe2951e578455daa92360ff3f8a91b3dcaf2373f8ca95d210ab12a423d56a51625285554a6622fb))
(br 170
(br 131
(k 6 9 0x908ed54bec2a4529327fade668b05296e8f3fce62948d2a47fadd171b13f3786f9493f23c929c5da253197fbac2de662549d1d4712de3612b191daa92dcc24252d485052b7192a5f6af)
(k 7 11 0x1ff431ef0d1ef250a5435ee14f237f893a943b55249cf752c644fc54abddb157dba43dc9e14ae957886a3c82abc29d0a214a574bfe8607752a7f050893ae6a4fe0a214997cc366e04ca0aa9338a963cfc1cd56ff0ce3998e8f0bd74abdf71b))
(k 7 11 0xf707ba2e26b707bca499919d62ac4c96e8b8986309f98ea996a6475aadf7111137b9fe4b431d525594b1912752c2463c55f6e90e94355e3e4af0a58cbfe861f28f2127ca22af9b87ca2aff1128a9f2af898c713c6f3fc7c94a8f7dc6c9d9197d8264be7f96e47ccd162942dca5479cc5291a5496e8b8d85eccc2a4e22a4a55ba2c54a333b0e9534712dc9614345254c31b5788d21a8aaa5d707)))
(br 156
(br 58
(k 7 11 0x3e48c80e28b8d9dc75a3e3eff16e0e2f94787cc6d370d11914a55cd50d07d1ad6f157f93526b0d7b8ab2bc9b7cc4c2ac63a6c86a2aaf1624654a1c55e8f8d88ca2aed22a8ca95d2fb1160ff8ca3c714b858a3d4a0ed52a2c975b83acef2912e4cd1b45bb5522dc8923c7c9c55f07)
(k 7 11 0x3fc3e6871b07ccde369b0af0b18c8a546a3e3650c2b68d478e2b1232a575c1c0a545956c726a8ac6dfe2644cac4b722ea57b86510a8aa645593586a74a57cc4c509323b53528499578469331107d8abb552264a32acaf11a8ca3c445154651b9f87bc6d8e57d354662e5f1463e5321fcaf8bc4d4afb))
(k 7 11 0x89a071515594c343b8ab7d86397c6f4d915424f90ff40d4b1921218f378abec9a9f30d47c6c44e0626e122c61ab715646c40c7f25e26ab3b8ab4791922aa921223e2aab7d848e368494d8abec46e3284a1af718e22afb56d1333913434ff034dba452929434ed548b10eb949daa94b8549328b25d6e578458e71b40c81ac48da064badc8c838c66768dabd1f07))))))))
(br 118
(br 135
(br 131
(k 7 11 0x2c44292d4aa9c0e242ceceb9789d25c5093a8b14e7114e858989cbac276733b1c475a3686a15631911325496c154a1d69da0a8f588a52444aa0a970b19ca154e8d078c5626505118284ec452a292a8a5b05388831424aa1c82a9d0aa925629e76122af1429722e261cc971064951f1b08538a2c42a2a4548586ced620a71ae520b6831ae7f3b0839fc6c20e66898719da2c539524588fae50d4bcae0ab7)
(br 96
(k 7 10 0x8184ed2c8da1686a70f22ac17e42a53588aaaca58285094b054186b4843fd0a790ff42c154f2b14a1fcd355829573054784f272429fc3dd3a20a7f42cd446d2b42adc82b4d4f1f0fa234d3508a1116a5142af10e234ba4550344aacd620a8a9644e89d50cd44ea1506286892061ec979aa7447cfea51433f96e3da154f13)
(br 91
(k 6 9 0x44c3a8972a60a8f85c92305122448f68553cfc2a4a1152a7958a189c544d5294284d9f562f924a4fd25a189dac5210a790c165617253bdc5c98e29e37058f878c8626a5)
(k 7 12 0x89a0c23e89b3d523dd054954a9b13541489ab32526a928cf2960a59a189aa0aa934d4219ef913facc163e0bd9a9539eaa2691d667db49120a13d9f5986a9c494a7a181ed4b05115638fe67a6c54a861ad4342a9e5612a52a6ca1a9c4154a5497220b43539ee3f1111f909353c50d08529672295e32b47dd64d49aa56957c850e0b1f22a759f32b88858a42a545429656274852ae8681bae4a8f))))
(br 142
(br 131
(k 6 8 0x28c528a575c6440d4e5154644ca33a54a8d13b9fa3644ca381adc4543dc0ceb438a2c0d1b898a55182947537c6dd2a9)
(br 129
(k 6 9 0x2751e29547250ca1a64da764aa716e11ab73054e14e52cbc2862a1828897ca752c851f2b14a1bc3e64a52a6d462344d9d43aa956e07d5bc5446a958313)
(k 7 10 0x2ec6c3aa26b70a78d92589a8c8d96e60847d0e9d2962243448e1aa71254e94b1f51846cf14e8f152a8cb709d50a2a28636c189be45c94a4548a91b2925e45471899d56e484a725f1f0af25c77998a54d6361a6a12945b9f62b1360854899860d66373555a34468975088b46c8dc8d3f549d446d1e22c9b33899a36772364da57273a822d1b33077549371b55a95d2ff)))
(br 149
(br 91
(br 130
(k 7 13 0x11f6d51559174b10d35389fc3506a90c13992e1364133a84539369104d99c3390697509070ae3fa0d521071541d627d03b25a9b23d2e60883206a79f89783a346384d99c609cc3a4fa975090720d527524e63a0631da613647d245f11eb920ec60e7452e42e63ec7232ff1361fd061cd4f1ba6823e66539cc259fc47a2e6e47cb697d251fe8329e42a5)
(k 7 12 0x11f14e4d94b5f8dac446ebf13093508a6a2a49cbd361263d8ff3f11a91538851f48885190a949110d748a1909d51f0314e47875498e611ea52a51614ae9106b14bc1c234aa3a463143293290d2736511b48542630835491b4351911b1450653c85434d143294282893f46e334d52913237190e981c345489f8e94b89760d154208f93651a49074d52c84eaff))
(br 131
(k 6 8 0x1d6b129c12f0552875a068f20a9758903162eb53a347fa067590540d9e20c284cecf4590540ceb5388fa54829c41d61a7fba52ea9)
(br 116
(br 84
(k 6 9 0xab43499a36ff0cf8d8cf1fd56524954bbec6788299f138683f9d55612a7b149829d58e49c82c0cadc6dfe9b1158d9059f9330cf2720b3f23282c6dfe83)
(k 7 10 0x509054c491468975e867a2c4b662acb1c9711e4b8a1c159e914aaac98a462845087f4d9f47da562a046c0d1e6720a7fa0d2eb11a611ed38aa4e0ce3988f3fcde3610613b8a9fe6f270cf3388aa0c8aa54ff1b7d82f9fc8da6c1fc88b4e6e57e368f8189b49c55a348da4f0504199e4e8dc65fea5))
(br 96
(k 7 10 0x15652a2afb0a53f91e53bfc33d56294ab45479075558d32354b21478ab2454f0319e49d1b29c7d3f8cf29e06515357fc4c1d52211f3324e834688d5094305ca4a73478379cc971fd072712147b4d4a0ff1b40c8d94d0db2152b4d4f05)
(br 136
(k 7 8 0x254a712a82a4ab91435588b31e0aa505f22e0a4fd2aa911912f054189b33c3998f055288b26c4fe0a83548cf07352c148353a1412f055c89d23285254ab12f055890312aab206cf2868c9a693c154a8f)
(br 141
(k 7 10 0xa90a94997c3790510586aa4a53f882ac444aa4a57fa0c0f13fc544360acf5490552a6c4bccf2c91333df21427305d2c9fdfe0e6a1828af99e4f2c433eb30586a9c5094e8a87fa964228a42bfc4868a92c0d153c8938a539bfc4951548c0d2a1fe81a947fa1aeb1f71505098c714292d4e9550be2cd7c454fa52a0cfef95885c9634d1371a74d39a94819e22aca52864ecf4560a8f)
(k 5 9 0x2b2679d6515511635b3e43c963154d89d938ab295a703)))))))
(br 72
(br 131
(br 91
(k 5 8 0x10653cfc28caf3d8ff47c8f15e8345ccc23c9da52e98aa4a89c0c29d464dc7158e0b1b)
(br 84
(k 6 10 0xea1c52a3ac4ac6d0b29236758835288f90b1b2361c6532d4a8953a6ab190e93a8eb46d0b0d09529d468988b0eb1b1398dcedd31515e4cd3b3d93f4b5f6458419bcaf1d247c6f38d563705)
(k 7 11 0x29c194f1948f1968659ca8c29c3294ea39488d9d6a728e1a14a5194f1b82a344793b679151d33922a29e7363578a322c23abe6611629d4628ce957cecfb9f889a0a24dd247a94a70a574abc44d7a8299ea38d857cbc97a3e43a8dd719)))
(br 137
(k 6 11 0x19ea709abe63e5799e4352933e5e23e5799ef91e30d92a8c214c640c9b3aa52b7093a367bd16529a91b3de4a16f378ab04455f646cfb26c9499e777b91528a8aca606e9)
(br 125
(k 7 12 0x26c26b594a881cdc559c60a8f21a23271aa84790a4544798c9ba6a54b3ae443535759f2718d832ae672a323607194d551f829058ab0412aab28636252152cf9a935aac6e0a46cf71533f15e97236cf0839fa96322bc1dd5337137508c79da0c559191fd5e54a562ae9)
(br 143
(k 7 11 0xc12dc46d2a53a8c565273ac711d6a75187b16f4b1462e53653cec26ca79c8f629df31b1254e546eb7bc342854e13c8aa551e1e4f75b89aa9d156091b74bfc9987124e99c9546494715b88f2b293c941cd9e718d89985394e375929693d0d824ec8cccc5191663c6c5c98e5b871216361569574a6ec705)
(k 7 11 0x14f4314e0a76099f359bc1416f3781c542a69fd0c4fe4f3782882c6cab3ad391a65ba9ca7a729b81c9446e0a20a4a91e2dc8553c6c4d94e29636e97fc64748b70b997a8ca7ba53624a414e99bc0c829053a66f1b4786d3fd231465b86d74c0c7b86315f43519d282c6d4f0d)))))
(br 65
(br 156
(k 7 11 0x4782751e42ac4e98dc341f50a33d4a1364e9525395f1b86bdc16252d0e3617a52c8c296871b74bfc7b915294a6a1562454a50f75296285888ab29515608429523fc3f90b1b52c645491b4fd4b1574bec579529289d9f6af0af3fe668b09d2a4ce21446a951657c6c8a88d5291b4650aeb588465173322a276a58cabc4654a4fcaf54c6dd307)
(br 163
(k 7 11 0x57c6e6ef70578f947d0c3f91e2c4b73a55f378dc344291b74bfc1353dabc8b999113fda626c8b7b860a1a2549d295f27f14a60a1a254a1275f2af0fa509d2ff8dc4c454eb3dd3f889193dc8cc9c938a963c55d225242bfc42852ba5567f09d2c4a5398ab2c4a53f98e8f8dbec8a854bee7e4ec8994d4ecbd58a2e6611eb13a46708f4a8b723d628b1d22c56e2c4e954abe362c5d707)
(k 7 10 0x8687595e67c8e22f72862332374bfc549274fc829ef1910547c34e9a185291e60c144fcc1454a582ba66f1b20a589232873f26e8f8882963693c1582464f703aa5ca58cc9c2964f1507f55836912955787f5287527ea554c6dd2fb1521d68daa48f4a93f4cc224a1459521bd5f1b8293f4cc578af54c6dd248d154fc4651545ccc8abac8a8b73993f54c6d6307)))
(br 58
(br 156
(k 7 9 0x1d23a5523a54a2acd6ff09bbfd03909030ab46e06a574a3c8192543481972b77b8ff1530374a6c908a57b915608a2a328aaa42888daa62a4fe32a574bec4b886aa606578a975845c644588b8daa5d307)
(k 7 11 0x22e36ff21a12a5ca871b7f855ba6068f1197fa06434b77b8a93fc86c0dd29b0c15792e12eb7819030ff74a5c5b9528b0674b91b40d82ab3b852942f7434b705498c549ddee4351581ba537131197b8a547825e2729455822ac54c644a9274dd4a28aa4d8d3754c55d2fb12e5791675881a3caf4a83dabc8b8988f25dd307))
(k 7 11 0x14a55c0c295d258c6c2c41c562f98d9ff4309d2164a97892c0c58c6e6e4348dbfe869b26614623c469ad62465d33315303ad8932bc3fd1a8f05f52ba411e46d14e2a38d83891aa30a521632b175c1c23546558af23238a8d3a2348a9f421cbe85548cf3e423721af855cfcc78c97d4a13646d034e94b2f3dc3e89d3291952a8d72fb)))))))
(br 94
(br 77
(br 116
(k 7 12 0x2d94f032269294ef714a7b89c9eea5226cf8d87fa0b1b15682bce7e23652c1429636ff95852cae067f10d3fe72819093fd05226f108f92c0d4a8b21a4351d1169f8cf217f879a573f49e0a474f384889a1a751e2f37b856e570525679c960697052c163a0cf7bc4d0327e67c2484a068f24e89bc444d4a47c214c71367c6de6a3)
(br 121
(br 130
(k 7 10 0x24425d1325172559c47891e25ccf4fd72850cf23cf1518cf28c975c9bc4b85ca151211aa32159f351e23c4c223e8b23e7f25c898978fd84920a31e9a48911e6d9288f0f73fbc53234c671728da24564695cbdd0aa5)
(k 7 10 0xf13e43e64e5352e9503fa664e28c9749e1243d1b7c8a33dd1378a9440cd6518459a61e32b466066b20289a8d4b1d1ee8d85291e3dcdf1b818f723f2726e2951f03808429448f25b311ee23ca569d0e1325093d352521489842c4d3a19e859bbde1211f4aa5c3c5eea50f17bb3e0335))
(br 81
(k 7 11 0x8dc3492c0c3c52e1722ba5e3e25d1e1c420a717cc6c7ca2b39206829f325379092370567a440f933e1b1b24aa5829054648d91597c4c3890252c96071d09733d2a828692654a2662a0fb1529672116455a71f1724ea1b2308f52c0e4b01)
(k 7 10 0x21a7f12740cf7529170104060aff3c54a6724440cf74088586882b4d0f11540885416b213a959ad4b0347c9448a1a4483ec543a9164ec3413a517cce56220a4a8ff589fc914c83f8a74d61b05254414f97f8a53f8869dd9e53bdd0b1b))))
(br 83
(br 140
(k 7 11 0x10323660c142755e23cc13a52e414f1518c1102a381c744b89dc1cc114ae957823d0b053fe3683052a163646e0e3fd830f2068384692a40d3b3b51838a5583010f74e8304d63dbdd0a46c819ee87a14879ee9d3988525442cc48d9094753ac120a879ee81a94fe3dd033c49ca6681cec2073ba29e27b23e6090367c6d461e24ad3ba29ec87aad2ef3)
(br 154
(br 121
(k 6 9 0x43c3f94a4852e43d1b678ab10b1b60c141953a1ee879d7433f92f45d370739bc6dd22be7f1570f46c4ebde270904eb052e304cf51846a74f108f9953ac17b83f8f746c7dd701)
(k 7 10 0x10514674a12304e97fc741558290586a1636257056091b0aa42c14ff74a0c898cf829e21fc378f641a361a4951e2270923e08955d0e2695c15830f13a578236474b2468a99f3b23eeb518398fe31994a514b2d9d61c51e50d2b3adfe9525a18d5932a758301))
(br 161
(br 63
(k 7 10 0x10d4147f9d63e4ff41636831f22960a304e97f851c94c13a6131d08ea947ca147f94b058d82154b0592896c24478a5559ff0560c3c5190f3dd0923eeb92832c9444d1f52cb4529ff0560c0484909415257b87b1254c49eab8790943dd6f3)
(k 7 9 0x6b3ac7b9fe2161e5b1fe414ff8d9ee4949521a92a161e731f28282aa044be4a9d25602a31251fe7b9961a474951234b697258091d515e204ba5d6447912ff82abc878f72783ac9f0f1ff054284750587c1c8ea0af33a52e4250512a82c05468d))
(k 7 13 0x28c798858792c809d28e875a8c8586a04839058dbfc95a068d886a631b87886a0b1b4192526e8fc15e64147c9e678a0a4b0f186a041ae3a82a962e236831534adf30f22687855a371f82bce5a0f352a3a84c7c79c9428e4b0d758a6cbc44e5a82b044b54a47e0af308ea831f75881da51d3ae5725808519e7012365ade6405471d13a749015182c99f1b42c34748e9ac91b7fc151b51))))
(br 71
(br 105
(br 85
(k 6 10 0x29b093fc60c1493a427c90f82c947fc34879ff01101799fe14a571fe0737206609153c4f94163612b0107f52c15e72b1fe25cc14543ce42a58284ad3492a5d1526a7fb06031f)
(k 7 11 0x26a23f4d2075b92c048d881c94f7072564153720b2b8d9051ad1b25e82cac4563635d4e0eaf08ac063e1e2496735905d206668b8383e91a40c74f38da8c1ae127fa0a1acf94164a0f392c0e6e424116f390c163e1034e64a8ad4c7b0f945505a9a2c829471b8384abe4928d64cd1590c1656a5))
(br 154
(k 7 12 0xe9414579470147d0f07fb06023052543cff1164b8c151c063f3309991d93ba5fe15e49d4ae926649d0f4dd4a12738ccd5ec1828578af0fea5828d6c180cac4ad4a33e1a1e34347dfe23e33d1f3883fa94cf9ba450f1155794b2b82c6c519271fd4a0679ce3693cde1214a235569714a67a8e020fea547c3c4fe55cc61ef308ba4ee94b92b578f3404a5455462bc57a241ce32a50a52c4e6cf45636fb)
(br 140
(br 82
(k 6 9 0x1465790a48c148d8fb50d1b60937749cc51a4274ce457882cac609d2fb9392b87915416364720a1071b4290350e1243d1b8f91b4050f40d1d2068dc15e67f)
(k 7 11 0x7da5c6092f8aaac46e0e7dabc4049bc0e4a25c4ba161a16251ced2f8a881a1eb1137818c133e36a337df48d90f20f035891b40cfb519031470d4096519e83c94a09033fc5433d4657c14bb6b07b9792a4c4929d297206c11223c92b15559011d307578a1c250312efb0fb4ba07071f7155890113345a370722b03206fb51d1c4158230495abdf68184ac5636ff))
(br 147
(br 125
(k 5 7 0x1011f252c250d12e1bcff6091b3cdf25053d4dd2152c141ff212a8954de3715)
(br 149
(k 7 12 0x49486a0a8a892a2a82c6df2b120a74905454e6414305251760a7492a4b1fe81a0282a2a6b3fa9441480a0af31f28a90552c94fe4b852c1582ab1fe256022551b495f2236f91f225583593fc609d292a960aaf)
(k 7 10 0x212828af1213fa96028687f1397c9e64ee02a38f9acaca0a4161a20a476b68abe50d40e6e1f2828767328e3f1b05d2960a25c90a94f91fe52b06028682ba8caf1058d9e6819fe6e4051b3cc25cc18090579d4e3eab)))
(br 161
(k 7 10 0x3c50d41460c3c5590558a5c30602a31621397cac4ce1f2b1182ab87880b3c7d93947636f911d8dc1d462721fe6ba5c05053c55e7115e2128bbce963045c94a7b10560a4aab878518aaa8b0d2132558be486bc42acaf3c485258c17f93752c16367f)
(k 7 9 0xf3052c9557030a5829053e4cf86c6c8790d1e70520b2d8dc7c5660678852a1f2d7c87fba61a103529ac92a56032b162518c15593340c3a63a7520f0f258c12c48ea8d023a5330c195c0d0f46dfe10367879bed2eb129a74882ba52e1ff0560aac7d8cf23ac180a8ea28d))))))
(br 65
(k 7 11 0x7da1b073cc429073cd3a1fc86b3c8abfd320ff69c1c7dbcc3fba52eb1046dfe67ba4978c841636c109d89bcc3c636e93f8c13cd070c1898b93fe0e9769a940d6a520a71109929139aa0a5d3f8529fdd243c3ca0a46dd2405059590f286989d31b899fd82ab1454e84e9c6322949d13a71698f90ca29557011198abec3592733df70560846d27959fe33df683a54156321e293c15093fa95d2af)
(br 59
(br 81
(br 143
(k 7 12 0x1acab21252bac435059a8fb3ae4e8c84953575c3437c15a691032a9495758ab12a5284ca3a7f92bae86415338c8fb157331024892d4abae6a26b3911d75c964e1ec8b09192d2cab12a8a923928959abada7011357d8952951d14a69a4f2512e529824e56b2736375cd60214a92c9df21567f34c9712a8d8f97dc9e0af3)
(k 6 9 0x11d3cd191e6d33ec49de649e024660e20af31d6a590d93c05f72f1ee809e69781231b3ae7ed38389395c93bcd017d9bc2ac8b3e5e6484ab22e027f))
(k 7 10 0x3cc79a643ede69708e4b8eb46c1e64c93960c6d17133fa9444d163ed2e3e48283aa35ff1d0f91164bbfe3b133ec5290523f3546c05820e98d9fc4fd2efb082a34fe3acd34e5164147f20ad34bc7de6ab))
(br 125
(k 7 10 0x2022e49a8c18ca5482907869c44a89d212b935bcc9b9277994b49d0397c04dea312a44874cd4be2e4809e73b1d25c92b511827493f7997d1a97132488c14a82026f60a5632254868572ae0a9114660c04e2af)
(br 131
(k 7 11 0x4892a35abc1e26b5799ea3041572b14b886d1505255468d1034e895295164b80f71589a0a9122a4ba555e2451b14f19f574fcde20295579ad471904a8c1489ad4a27eeb12d515394feb66b5189d28d0e23f2b1fe2263eeb1e62c44a972a5959d65f4b8911e29925c4ba249517c23a614e51520248bc6b613248ce501475d6959ad5ed3)
(k 7 10 0xa52749113af321c3ccfe3cda6ab1d6415391731d3cc4eca5bacc645c04de22a4567613a6322dd7013ccfea311a25c40abc84a0247e0aab608a50894baacaf7483c4fea525cab7981fd564148abfc4d5ff0157b045595ee91e27c9053e5038e89aa2b3914a6099e0fe2f8acbe02a3182458f91827c9fccf51bccd713))))))))
(br 130
(br 82
(br 142
(br 46
(br 71
(k 7 11 0x95c9c5bccd030b995b4c79917a1a0e3a50795d8c93880a8d1a50c63c7c3cde22358e8dcacfe31caf5b849cb9a0a332b69d34404cf456561164ada72f83c842c696b1caf9588d2dc7f8d8af1fd5656c99c651737)
(k 7 12 0x932243f917371162bc8b7f8499be3624ca35cc1c31d463f95e2347f1e68b2d8ab1fc63a8c8b8fa0e6b0aca3556498a0a92a8a6f1b1571f3f8498ff1315644c7d462a4b7156f341c9787fa591f9994b9bc4d16771166982b27f8dba61224e2e5a72b0ff1b3787334c8b1fde6831222dce66995e1d31b3fc449221dd32ab2e4fea7))
(br 116
(k 7 11 0x424af22e3c656d3026e571546e9226d2b2f92b41d8c398591d556213337f94324a49cd341cade34d23e45c999a71f44d567f913788a4c4d070e6a78d96c4ad1b398774ac4794e549153bc6cfe23c8d956775187d06f448fa3b0835492b939b55e22a78add191063baa51737)
(br 96
(k 7 11 0xc73b88316e7714e92a6e732c86b236639dc29e3e7326a44358b71fcee49c3faacb926e1ad33959cd064853726e73479d44dd0648439cdd1e14f1f1ac46ce68f3f847d13459dca711b39a0c83a5649e6e929379ea3d6e29c9392b9ea3da66d14247cee1cd060da4ad3b3994461478b9226c717244d8e472562e63e839ccd68d)
(br 76
(k 7 11 0x674bc63bcc89c6cfa1aca716e4ada68f22a81a6cdb3d1e644e361f4559171f5486b11336a2c89a0f1b5b90322b1b4d9dc4d84dd0e023cd1b9b83ccce3995b36a3c9b15e6b9594d4949bbce3f2720e1fd364dcab31e3ea3)
(br 146
(k 6 11 0x2c922b728c0fe1fc672bd6e518f5123c45b91e3d3a8471367b095c9d0346d3669a3c40c738d9e2b736d340e71b2566395f2747847b1c7f22c3b84d1551249cca56cda335b8489dd4737)
(br 166
(k 7 12 0x1fc7315e2a63623da70706b4da0e19e830d69b95897c648da9e9fcad071565cc7c83836a6ca995a3f593d89b1127f12e23696cad8e8d12253d1f41d1930b4d1ef311e8088da6e6e4253334c939a69fbce3e4ed1b83a8c448413a883a564ae3e5720e958f34ae3e6f30845a37412c91f464359d44ce568392d8fd0492b7)
(k 5 7 0x8f87d89a8c56e564de2627f438fadc9b95b95951899518fbcc5495b5b9a68f89726e8b23de707)))))))
(br 166
(br 149
(br 46
(k 7 10 0x11b15f2708f8188f398930ce8da3d8e1ac67a0d168d2a478a0647e3623caf4fd039d90314e41c6dfe2546b1f6749e68311b3a95b92a3e4e7f0a715e8f9b97240d277f84595e8f63847ce63fa3c458ce578fe8329e36b70b9358b915ef1418b946d4e206852bc8f9cc670f140eb21b424a564e6b122564feab2b699a7a8fa2d1ed3)
(br 70
(k 7 11 0x31cd308f6392e39ccc88a330327e63a064452147da61cc418b25f8dd9c608e646cce2368f3058ea11e69f8e96988f20d833b0e619cd6215363fcf146d068b23e34d1e0e633944595c83f18233916517f82c9ad8e13e36b7)
(br 54
(k 6 9 0x34c53adc3fd5e26cb763841aa63623d1f6983fa6c60a0c58cfe69a3e4e4711f8d88f15e60a0e4e54857cdc8fc6c8da4288bfd6e4f48dc7da67312e45911639523fd6e23cc714e47bc5a74f)
(k 7 12 0x5f2dc34d1e95494112b734e0620e4e1cd0a8a83ce6a7f34c44ade5a4d15e455163ec749e68da0c8da3c8b3f897142671014784733a2d360de9b11b3f95e8354857c1c56de263a6c5ca36831364ec4b9d4761d48345a3da62b68fc9c2496349cd330c544587f39c6c5c89b7fa428a8578fe838ddec54cb56e7d))))
(br 121
(k 7 11 0x26697a372546449e334f078bdc7b86b69a9c69a3e5e1a68ca3e4f430479fc9b929031d3278892711f033de3226c7f1ef198dcdc444a92de669f85496f334593f11f3369c1c4fcc7908399fe365bc7f93bec7d88b49c24e6ba9916d34793f08553bdc4db4d721fc4b953331491b65a29e66d312269c9d5634c852a5273dc3d9a6538d3524a67d9ce371f)
(k 7 11 0x3fca1c9c4845b9a71599c1c93bec1fce67b8854687f0fe539ccf736c6c8da3e9288d91f2541d1f6988f20c50e36a75b841c651a1492563634d1f1f11547e663c48f9d847d529520e370712a1d247a54fe46beec69115e2be0e8f85b8db1f7b851c7d0710790a2e23ca311ec18fa343b91663847a2e3eb799846b044ed831518f2d1721fc9b63bddf701)))
(br 150
(br 121
(k 7 13 0x63c4c3f91663cac445219590f21ea921eb734e0e19f1b12e458fef116ec7899f44aca73981dc9b29e5e9733c7f78853c3c92a568989b20e4e29e1e7f55d0c4ad079091b0e6c749e6e8f0a949e3634c4f49c974789b15958eba7f25ca90c25492ed349d5646cafa6a698d68b0a75588f29e375323646cbf2b39c7c47e7e1cd2e2a6363e64e13b3fc9d8efb)
(br 128
(k 6 10 0x11143c444f707286548a2a2d6f1f28647a428fa0f2b1438790f83cec8f8fa3f8f1579461fc7d6385d15663a650718f111723fb04b60ee7f47c5794631c8b5b9f66f1318208f9a97e22fb)
(k 7 11 0x8f13747c7c8389dc9d82fb0971fd321fcd322292c9d1e2e53746d6e24e6f0ca2ecd582182951f68323d374888326c69a6693a426b20e2bf1b5b9f47cbec8d9f245a4a8f33cac46cb744c5cc1cfa26c60c4c8dc1c67a672ba18c72dcc10f707159539531b8f84acac12f438fc851f0f)))
(br 158
(br 155
(k 7 12 0x49c9fc6c4fe362a55e46d1649d3308f2dcc11755f1b398609cc6096e47a2cb228449bec938af8da0c9b22a81a4e8f33cac88a4a495ee939113062b0110349cee174fe0eea35c91b0fe95c9c26c8d338ff03478fb1f67723695a3d8e47ca72364ae4f7723ef92367db3ce6f3)
(k 7 12 0x1270e9938e93e488c55a618e39ccd0349d832b02ac7353cce3289a5634cf78f88f2e4c793bcc21f2f49d1b4d88091b41c9df650d1b087a3673a487b5cbce3e2369b1fe3fc7f2be36830ff87a5e15639c55d21feb743e222f95d8c93a3650ca1c4c93bee0224b43287130f62e56e2e68626e371f8791b24e8dbec24e778f936ab0d31ee3eb931de65b))
(br 70
(br 174
(k 7 10 0x7da1e107274cd0f89a3f3508fa1e95ccc4cd0f95a0e6b11041d8d2222217c8f60cce563dd2718e305562acb617c8fb1ccc81a667bcdde7191f6839073065641e1e157374ac0ff3763bec459a67b9831f41de721)
(k 7 9 0x43d1312b99a1ea2c444bdee20d515164e41d2b99c64978515072720f338c8e923687c4c8dbee6a5b0e98d9273dd458883de8a3a485a8bce33370c1798c18085650a8898333958c14ac60c044eedef37d8734049fbcd0f15999cae0f21))
(br 62
(br 174
(k 6 10 0x99c1c4463e4fd3b22e0f0f15e41d11698b711569c1c3fe32465498aba4266837f8b734d7311b1874c647496f159b888c545b9a70790cac9386993745ccca2a6ef78c8fb0d3398d35cc7c69c1e42f3)
(k 7 11 0x69c4c3395e3cda707286899f7270f780a1f2f16e4ccd3838f38c9078a899d06232b087a14f3839131e6fb939073cc5b9325c98f019796c8d82e9325050b1b41d112b644666b79584ccf7a2c65e73720211f334fc88c56564ad013cdf60af99aa42be564ce36b70f399b4e0f21))
(k 6 9 0x12b74c548f93793ac62770747e1e12a41c455b4de57411f68791f0fe29ce67bcdde629c952ad373fc69bc65721087a9c83698ab31d364acd326c79a56ab3c642156f34ac22de695adc7ba6e6f25)))))))
(br 70
(br 96
(br 85
(k 7 13 0x12b9ea5a1fe3e6b0fefb13349e02772268da1e3ee4e832568983bd463f1d08395a0214296c4d1f8792b18f1324e69a871f8e93f1f6959fc95a3ca1c3c35a02878d321f438ec7c975901de031f09747cac80a1f13999132275d0ff271cd073511623e5f799270be47cce0217c8b4192b47e1f1109999e5644e1e0db2743c485353b91f33808899ac1d5678f9dcb3a5681a3e3aff)
(k 6 7 0x918f9dc8323a80835c76568f08fada6e8984850f95b1d06a10c78fa0e4eca11e6c77d89dc051ea3))
(br 131
(br 135
(k 6 8 0x714fd3b0855388b29d525d09125c90a1a855389921a8554d645cc4420c549ec979f8549cc9795916b7)
(k 7 12 0x3ec8b4ec2f92a5885f5b92b5382fcad3b2dd72435462a495c34ff16ef145cfc7891e2de7629cb92dd3b1fe5bcad2e1261ce227faa44bc837887720dfeb745ccc21a47a8e5a7883fcea4ccbea9027d0d3f0bf3354adcf60a9788b17fccd1612645aa4479e2a724299854c344bae67e25ca9a2ade56d306f54849aa4a32dca74883794e33d165baa6560a8974e937aa63b1b))
(br 103
(k 7 8 0x14e89a4d3514626ca70bb2b14f0f42c6c29ce24291f49c549a69a0eea929cba25c7d94ea9152b99abcc475563cc958a78ed655225af34ac46e3a95d64de565090ee5594e919a829d220ee53ab31b8eaa526e9)
(br 75
(k 7 12 0x3ed3b0fb3b88f3ed1f559622454e990fb4ad1f5c847ccc47a9ca90e644ae66af310d899f611399a13351034fc47cce568ebfd565889abcd4ee913f339338091f7991326d1614e9fcae1f1112d95896cad1e21af7256848795cc7d36b7)
(br 159
(k 7 10 0x20c3a612b10fb7fa2247c93a131179aac7f91f15942c363643e2274a9c10353c7453c3e1a1d2a921a63a6c8d9fe34e1aa79591d1163f9944db1e3eb71d256c43d0ab9868ab2a44dade5610f88aac4dae454972b78f8f320c638feab1e6b97d83a4fe51c74888a6ae56f2b11b8f8b746e1b0f539ec5c83cd32ab3f84763e959747dbcc41a1e7996f111f69594e41a3ae954886a36a73cd4689)
(k 7 11 0x1033de5e8da6c1471b40e3a46511798f780a9c63a3681972fb09b5596e5c896b4d338e845ccc7fbde0251469ae51179c7c2aca92dd8e564a929cb7818ff2a43aae413d4254adc5c96ea78dcac445721e68ea9c1fef149d32ab3f9012372b3cc7996f111f6539068eba55214e5bc7c7d94e7f23d4611747e0223e56b90b953899559fc4ad1f7996e19cd374aa48f92f45d1f8088f2068da9cb78ea8e9a89))))))
(br 46
(br 121
(k 6 10 0x18267a0e172778f8609bc7f7d91ea307f7d8fb142a322ceea910920ed3478a31fc734641d91facb4c2869aa98da9c212459c4a91598fb4e9a49c8fb4c1a71f3baa67eab)
(br 128
(k 6 9 0x7d917111170712d3061e304ff7b9a6a724e6388aa1e8f459a6ab11518267cb6261be0e1ee998b931da74d13569a2693cb63e41d1e17263b05f6a3)
(k 7 11 0x11b57ba51f15f0715e2bcfe2bca3238af41bec8a99e83a3c1527b08363916cf1168f5583fce71b11ed3539272231524e8aba4c122a574fa7510796860a0e6b23e663a49aa3e2a9157cac2bcab23c22ad347a367fa9e5614ec18984c91eab04feb23d2b32d8da9e3e08f53b4c5caa60f0f)))
(br 62
(k 6 10 0x10728e021bc4bc45e6418833fd3220eff3aaa423c24d1e83348ff23cea20f011d532af08b34e0e0d3838933fdd21ccaf22e228395833e571111f0787845b3de6b1)
(k 7 13 0x264c110a3fd3260c3c4c98251c0453972558ab28cd258932f303ee22ab29caf14e57ba447cfb41e0225ccf41de6a3349623cd32304af1e6a31e6ab08f879e6b12869388326caf1fc93a3caa40526991ecb4748f74291e2148f69869a3d5e23d5623e80907111068511fa692d88bcd521a647952930ab479d260bfcea152ff43c4595e698aaacc04f34c9073a449a227fcac429330f11f93909a1bcd626d)))))
(br 82
(br 142
(br 116
(k 7 11 0x24f4527e69917372961fca7aac6c6992e5168649c4799e739bc244ad5e2a68a4fc8b4ac5791e45cdda603bb3cdea90735391ed38dc1c4fd2e4584193727958a91168d99857cac4ba6c95a668b2561fe36236674d83b91e592124d99d175f28825e9622e668d9dc8d93623c8326e57273a91b12747a2653d2d1f1169b4c89fcac3b88b46ccc2a6561fc3f9de261dc7353c6d56ff)
(br 81
(br 131
(k 5 7 0x7d2e41bcfaeb0df1b06fa29ac2e6b62a5d61be3677276819d64051a3cda68f)
(k 7 11 0xf924a45df20738cc251179cdc8ba4e1099dc5e87011114960625e67c8c4ca2223e4b0380a6c3b87709b994ef637993709d32c95f21273fa74b931c8c8fe46a3c22f5b2ae66a59270bb7d0e74526a8c95293cddd67718e9b80c7c52d158087f7c87f2360652c97b1c6f3cde2157010fef13e48dbccee2033b2068087f78a64f333d3713))
(br 137
(k 7 12 0x11b2bcd31bcb39168089b819f3110f9a190f8f846e86776388d98e777889720c639e2775493d445a63e45491635bfc16cfa35943033c5369920222c6b7887d2843bbfd010d69ba42f13a93746c4dbfc4db1c31ceef14cadc4ca2a11b4b15e4bccc59c4bd0cee464b73eb1e021a7377c853b4c50adc8d81b046782a33178a2e1e33c788f13e9fe361fc679dc3f96e43c8c96ef1459ad8ef3)
(br 144
(k 7 10 0x6b29ccf11e19f113c4be445723cd4f031551165ba3451264ab88bfca198e4d94d18e995b84f31d1725a23d6778cac9399e990cf95863b3c1dd2b3fbae865d799374ac5788b9fe9648d2e93d0d83010755b82ec0d11468d32dc699d4cf3784bd0c3aadc8ba0645b4e1234c4ad16cf08d4e9ade707)
(br 53
(br 151
(k 6 10 0xf33fc879e6f108f29de61369d78a0725088a344593a9b1e2d381cac84845b4c4c91eeb7fc7c3cd8e75846bc6562bd4e11eeb16ec78f847933034dc047596e23da63ac29b5b45b4dfe2068d34d3b07)
(k 7 13 0x24f0140c2a90140cda3e428c0d3a8f14d2069d55823269a2dfe81d344adfe4ae069d4789b34d33111f249e024ae06c11334ac8fa56997fadc3f9164787d234e610fa1a3e959fd565c90934d2b6388492780d5411f0349e028d24e81c653af3))
(k 7 10 0x265567f156798c780a062dc997f9e28b15e40cd33ad26132ff45c1c378ee2bcf640cf33fa9c958f612cab1ed2241c95bfcf1578eb12c699ed3a4ac5c8f140e2e3c501799ec81ac640503a6a6eab1099b878d9d034ae02eb3f8464fe5b9a74d23269a7484a0234e2a78cdd168f))))))
(br 166
(br 128
(k 6 10 0x8f18ec123e7da8c2068f9ba563ae3e304a37d9fc28e3e4849528e0ea908f81895638fb47d469b095b1c8188f4ad8e5d9791f9090747d46b7)
(k 7 12 0x69c7c1d292a6e9e0b734d1ee99b88d9d29b1365b88899da68f95c0c53a6e4848da54918fbfc57a361068b245d623e9511b4acce25cea7d2764ad3b78ba474a0d520b13a5068b0af28dd33b4ac47c0d1b5b88f11b2f9f44a8d67489554d1e751d283242979d32b69c1c6392b2568f2555e488915183b934909627497c48a542c6362558249dd2833f96d40cc746ce928d36fb))
(br 150
(k 6 9 0x3c45b9414451769c1c2a4b749e22146ab23c518ab60c7e6b0120223e6e1624d9f4789ac276b19ba3e5649e3ef91322a53588a0e3e5196087c98f012767ca4546fb)
(br 158
(k 7 11 0x7dbe4285f6132814dc9ba3c33aadf32b12345c8b917479572b44df27f81755ee94444ca2e1ccaf50c6df6832224da56898ab47d137c9137fc3c137414c982888a32dcc1446aa4ac8c946464b72ecdd1e305f701)
(k 6 11 0x7cadd2504a91e75265a70710787a57113a474889a0687cbc19e8b5496e44d5b3ada707a09f28892f3a4ff3ec579165b8a369c1c4dd2b44e3644e72f912b3ec7da5737b48fb26f2b26ecfaac46da7d)))))
(br 134
(br 131
(k 7 10 0x34c475d74512287a3b0311110394a151a083a2aa5324a481c74eb2114e4583ac64a957a1e24c2e8eaa98192b4442e4a781c75a72f1291a6f948846c0e3aa30fa478759a75b465064ac83a2a4a11a54cacb2c3cb29095151a5494d5963269a0d0a25cd31f4b90ff51ccfa2a328311a40e8e7fa3ceab1)
(br 81
(k 6 9 0xf926c7cc4c7cbec29d024c853cd4226a79ace41154f257ca447ca3e479360caf926a1fd2f92bc44648a92a5f0353c74444f932829cbb1120629c9b919d71d0d353936f9928f114e812366b01)
(br 136
(k 7 13 0xa726a2e5f64d99ca289b9285590f2d9ac049a8639a657ce4a92fa4a4d5f250d1b1459ac4c2aa9ca97ba0c515f6358ce50d4e31cb10caa91632741a648d92b2571d75a0624e99578eb4957219e7c9d66558a3c4d8b97d8b116246ae4a7958a71527fc848dc4c5c94ef712b759f267ac50685)
(k 7 9 0xb91ee1ef1733d02a73e441ac497840d9f2f5c935469f21099abaca2be46791b4adf32558a3c2bcd64a4b17d8b14790121f1d2454e1f2fb18e58a0c8f1f22ea9e3623cab0f941ac48e8a5c04f12b2f7a1a9e4a99))))
(k 0 0 0x0))))))))
(br 105
(br 131
(br 91
(br 82
(br 130
(k 6 8 0x5cc74a71ac3d9e76711b8e9630f74f5c8837fcfc1fd0b898837fa2c44e3612c8da284ba0c859cd732b)
(k 7 11 0x8b23e96f31f20d6ad1468378af4a69e62c478c4d5a11ef95ec9411f4d2f48485d1acb17f90b506267d3a8e916274d4c85a8c749ff11418b1222e92831314d44553358f62c51345bfd5b151fe4ac8f748b91ac479065cc8435c4c9fa568888b9bba4ea2171128d32173131aca35e937216b928c9bba5e71d))
(br 94
(k 7 9 0x172849157f83dae4ff97892a4626ad0419f626243552023ec5448c15fe992362051b898899bd2210537a44855ca8c979251e43dc4c9588fa586378c152223c3c55a6b4c8479ec3fcf122a9a909ad2e20d46af)
(br 90
(k 6 10 0x1d451c147c8f3a68a38e88e9e6a729a8ea84e70902827d82c044991647c75524754244d5aff00bf053a9f4ad49840ca45150988a3a7520295c151eaf)
(k 7 11 0x39c6ca18f1748fb132028e922ff10a4b8f152c4ae8a94a154e0ea39d2c434ea2c9ec498534bcf65d54ae42bcff888b93fd62162b944c4cabe4a035d2e224bc3ec4d321069925c9322d62ff22252c8994d446966b4cabe2a173034243ec541ac8b455ff2f03ea643ea862b1328a43d45488634a49957ba63aad))))
(br 87
(br 94
(br 71
(k 6 9 0x6b1ec8ec2c2e4f7671fe414b9102a38d8ff8595922a519055cd1cffa598c415732b272848ff8694b8283abfe2b53)
(k 7 11 0x910feb4a642463628e6375a8c264913e9054351224a4360a915c9ec3192e10578a448ea1a9d3d97c415225293a41478a74e212eb910b5ca555a3e475aaa98a1b2551a0c272f1489014753a1ff0110512b2d78a448692d80a3a514ff4767212b2d78a74e24e4914053218a52bc4991e27fa5c7f837cb5e295568255f223a9d92d64789224ac8c4e93978a9424a05466b))
(br 98
(k 7 10 0x4550d21a7504e9c4ad3a4971d21a8ebe41c4918d84892e3b0506b3a6b613c5f23a569ae963a490cfe161d286c76571115a8e92d27f1d438ad4443a95af123ae9a6892ce51d23ae91d2245e2ad8b8ff1fe47c760aa5)
(k 7 12 0x23a752c4496228eab452d2b47c143a92b40434ab4358eb54d2b479d62223c9d2572d435f229cb914ea30eaad075a595b2b0a1a966b51c5e3a12d3ec052b0fa2e51f1d8285d21c4e9ac4750f3ec14a320ae914d929534ae2a8ea0a8f528a129c35a7487a549328d62b5)))
(br 83
(br 92
(k 6 8 0x10115a588f311ead52c942624ad1e935a94b1d11d5a8850f243ad51a215630d21aa7a3a11242c7c95a3d4a21b2b43d1b05)
(br 98
(k 7 9 0x1d21ccd6990f2829d28d27e3cd1613b174fc389828ba5a1c4051d23a216028b20a9146c4c22de63a55a2370f116ad8988b93b4b4ac829454dde68b0fe39c6e3aa509f91f4b4863a4342e8259274b86c751a15392a27410ba39c7443d1352e3a44d5b154c88ec554aeb)
(k 7 10 0xad22a1ac871e6a5a36e910e611e64fc8b43c463a2371d82a94a58f3588809e7090f345c750e08f436971113f23e971d10f23e228691310d23cbf4b8ea348aa1ab17590510e82c3c8290e47c7411f4b969d60e645cdc35a748f8ebcd4ab5)))
(br 81
(br 92
(k 6 10 0x11115b2513f88c345ac744a91f0515ab10f392a3a49447bcc47c760aa528e15a9515aa57892380a3a12975a161a28e5291e498294b42c23e028744c24485a3a0286bae4abd)
(br 94
(k 7 12 0x3fc2d168abc44151b3791e1f485a368323d4a52d0b43c742586f2968fa790f0904ea5248de26b06badcbcde236455e27d10b4195aa53fc4c174ee29481106870870cd027727915434849e222e3a1e240d9c3ea2e2a92d1c78a3a20e1a21a6992d64968818a8f3455e2a53f84abc445c7480907152364ec9448a3a41c34deeb)
(k 6 11 0x2b50522a06f8d93a7d0f33f89d46cde838e883828874151ea510d4dc8f8e90a2c62a8991d4391d1e68f529254752921c86a2e4a8ee6f2228e91a52a3dd6b5)))
(br 92
(k 6 8 0x4945e94b1d11a5e9630d1621cd4b0511d4344ec957a10f1d11f2552841a960a7b15a2f64a2f49cac61aeb)
(k 7 11 0x4990f1d3fc3fd2d2b62a2266b1d244ce94589921cf335d149f9211312cc4d16ff8e91d82a943fceb4c8eb1d2899fe75a34455fe75a655a17c475fe6b12a92a3c899d2ad52b1484a2612d0d7590d52c8b23aeb7f820cad45bfc106ff8a8ad86bad6219cf32b4789fe4a94c8f1e2a9a0c7591da791d7f87995af13fe4627489bc4242a5d4e2aff9c9ad4abd))))))
(br 137
(br 91
(br 82
(k 7 11 0x2f6722863a95c2c8e8ff3c55a7b2568e9252071d489391d23fcad1214240dd27f56aac31e3a20ab92ae5643cad25a9cd9cc70ab7ccac8a17aff4ac76c3c31c8b7fc7642505351171d0459331d455ff394ae166b15f26505958994acd612273256426067f5583faac78c8496cdd16a708d9fe87cec7f9ee06454e943cf71415ebe50b217059590f3fd1683)
(br 86
(k 6 10 0x3b457bc43b94e4189155917371ff0b05ca34913d917231fe2acbe494ed0f6459570d06342888c34ed474ea6b38a5c1daa11da5ea5c3fcd6993e8972655f15)
(br 94
(k 6 12 0x830e64d41c5397c901609ccee405054c57241522ab1014ad561f495a02b90fa8ea032135906970b98082e50b01244ee2bd06a3101244ee26e8d9f44287d8abfd0699)
(k 7 11 0xfe53952b907d12f95ae4d6970993ebe4559222568e9ad72c10d22a4a10ea998e95e12e22c9720e2aa923286a8a4ec63236838a874983453aa844ac753591b3fd06993e855d04971034ac9942cc44287d4cbe440e3646c45ca4ca47ce6132777f8a755b0522ed0476627c9ccee20a559dc445fe8b54886a3b052bd462531516294c3486be51d508f94054eb5))))
(br 96
(br 83
(k 7 10 0x4151223af94ead41d71d409424eb14ad2068795aed1116290f0ee9176a642aeae4752b55c95c6c7ca0b6f3fa3e1728d9fc438913e5093faac81a566b0b24895a47503426b296a2e5e20ab920b1b0fe40d0e55d2f45aae1ea5)
(br 85
(br 59
(k 6 8 0x7ca0a50e027f20a475054d51180c7c2766a234bd26a9d135a1bb50e5cc3c2b44ead63a2f62a4d5da2669aa360aff)
(k 7 11 0x828873fe3a8d1015e88d8290f245da43d8a890b54547fce4fe4e52ead04e50ef9629150877cc754a0eb1d43c46ce68a9fddaa1172488234919ac06ce3e433c0656315054d5113b49ca948ea72ff4b8ed4e5010a550c750e2944894aad10f7ca022741ce3a8d7f8a7a1f0525e0cf2f9ca1ef90872363aff52b158e6b))
(k 7 12 0x8a8a10a14be2a7d7c92f43c87a560aa50c72e4ff2f55a07c9fe7d8ea7256a2c83256415724158e2568ebe53a12191c74264872f63a8ace5fe6b52a5c4158e2e4c71323b4808fa48af4f6778f89d14576a0a8d0aa438fabd15a4553941a94fea3)))
(br 86
(br 82
(k 7 10 0x4d9fd57030af25e22ff125a0bc48d8819fd567f84da172d10b3589726cc251c751578af43dc7f518819fd3653881c752eb91161fe7f5591742c174475e3393faacd617c8e9fcff3dc1fcff8ebc536c7)
(br 94
(k 7 11 0x9797c2f9d6910797592a459dc434b93c44366e8375923454de1225c9e323454788ab17478bb63eeb3ba8c435230f191bde3e3b61e50d1b7f90d23e62a5ef11e33112d97947153790d3c4809da7f92f78c544b66a769e2eb3fa6c315e2918f17592a4c878cad36af1594d61a26b0d7b9fe12c47cef353fe8640c26c8b869fe5597e5e97)
(k 7 12 0xb93fd6a9b0f162a9c9aa227f936c70e9444be518ff2e4c503ac75e2c74d8f11e2b953c8c2e5364451753bac23e7fa6e1a4ed720ea94a6c3fe3a889c58a9712288862bc486bfd1a7691d4d5113fcc521a46ae52e07fa6ac73a9da9b8a87f2d4c54051d08b5ac44ed75aac40cff4b8f1928919fe9b8a822a88bfcfa971d6a72223fe2a9b62a6448d153e8971d60d675a15254bc3572b1)))
(br 116
(k 6 10 0xa39f562558b112aab4bc144b9053c463a653623a82a34819e282a3aa553905578878a54691511aa58ec1556c521a82851d36252a49b47d82c556222b0555881a751523655c154ab5)
(br 81
(k 7 11 0x2467ca747cc14a504192582c754ab90af8689b4544d8ee53be63a4445c91157aae02b514a4560a26c777c8789f33925c9cabc9b10d928424ed759093b647258f9dd2210d7594a7c9fcaf212829f28ec944294a7cce5061f30d0af918912ac42ae5d73510d3ec5602bd)
(br 76
(k 6 9 0x8ea94528a546cfb05041a95361053c6569b57af418e4f4877f8dea94d8a51112032d4f4fe9b5591d2370511b41be50115f41c454ec5)
(k 7 12 0x2e4b518ea50f945539818eb958ff1f30f3baf4768c57ca0a2e54a1da82c3d62a704d92f034154a26c8d9fe82abc808275f339404d60d7034daad8a4045f04397257c347cc74ea05f57ccd2d47e02ab1011564bd0f1d81a6d6a08358a5c4157223480a1d6a9b16a62a9d0b11)))))))
(br 143
(br 77
(br 94
(br 121
(k 6 9 0x78a4e92848e4a5666aeb518acc94255d735908ac93f5cc941dc9d75cd5ef0112710a36bc67e4951d08593a7e90ae52e4b52712e42a4e25c732157258499215e3631274a9724c8f19fc854b05)
(k 7 10 0x23aff41482a022127694af74151f2503892aed09f38c55fe2161227f211121fe9da7e2a7182c6c48d721c5fe84a024242e64b012363c51b8abfd2a21a4bc459c62aff5887fc649289cbfe6b0142492a025c9394d5d63dc35eead0eb3c61a1d6ad4761225d1d8293516a8a93b9ace43acde2e49d3d89d91c9602a3))
(br 98
(k 7 10 0x3fd5a79c7486a028d15a474a72b6029920279a544694a4c85291aad1d4993ce22f711d23a93c45e614e92c45eee907f9f56a549113a4a7469253cc40622ff1d31d5591529c8e880bfe2aa94c9252643c6c687ba4f31d279c9c4fbfc929e674c754b05)
(br 90
(k 7 12 0x10d3a449dfe929e71d1d27b9e615b4b0759ee1af73a4eb112227fa3a3a5118ac149a9fe3cce98284495a6909f1d68aa3cf24360a749d622ab2023fc7b94674cd61a157273fc52cf251bae22213113cc809e66b28e3a444959e63dd34799d288cfe0a8d036c148793f09749e6b11467b9fe23b117994d2370f11e74cad1d1d20fa41526369f1455252547a365591d5cbce0aa5)
(br 92
(k 6 10 0x28c22309529095887523479946a58eab42147b1d622588889e41652f429ee515353ca343aac55b0d1621cc8512e3dc449f9123dd2149d3f4bbcd1a21451cb48d12551c744291a8ebcd4b05)
(k 7 11 0x105749464abb41ff1576a647f9ee237492560aa514a1feed11a4a86752c1532414ed74aac8e8e93dcea29a7b455da20222b4b7fc7480c443c92aed559374743dc957fbb51a444ff40474c55320be4552aff11192bdd4aad)))))
(br 83
(br 117
(k 6 11 0x8f28cab2c4215622154aad222215114741ce364451e9f2b61223a9ca228d222ab80ad47b88d07792a6602c515a13f117691d23aa584888aac9980b0411ac5476020694f94a8ead622f3)
(k 7 11 0xad414c11d282b14102c18295a40423ac182a7d6b0903a63b11798478e7117ba1256d4b0e71b21eab1560e6ab3c4b71d1824f84cade3a2d49913eb7304f39081b5168f13ea289f8d9cc2dd22aba6cee0aa510a12eab12e8ea344bac55a44488c04f31e6ab5a8f111d88bcd4a2247989dbcd2e8d08587a3a1ac7379a960ab9))
(br 71
(br 117
(k 7 11 0x7fc7492c442aeb2888a38ea94889fe4e49f04e94a9f92a8e16ed088aae1a4254ab90aa4a48688d80cd4929e642479c05471d29a1ecea798633cc7d519257bc453e26a8d21a4345f8ea041d64a296792f8792ba750eb0d5cc4556495094554ab51012655a5290d23a254d3010c18094d4be3aff2424aa9556c5)
(br 92
(k 7 12 0x1050569ae1a82a5c16c3c9ec1d69a6b0d6f756adc254609d55a1830129a3063aff5a844982b525aa68f34454d4b83cc9c2ba5c8e93d828d82aac037c04ff4e9ac7b4b9463c44ac0425e6aff12f0555af449de68ea124748ec2de23cc878ab79d4c56e1e2bb4d8eb1c58d2d46d1da6a1653d274850b3588e8c2b72d8811fc7555cae0aa5)
(br 82
(br 74
(k 6 9 0x85a12ad2167f87986d3aaae0ac51fe2349da4e6d82b048591b2429392d4d6370b7888dbfe2a4ec60c843f8e61ae4f0b828ff41612bd)
(br 146
(k 7 10 0x222f3424829e31d216216a9c161252d0b8e9cc15705849054850985d3c242ed85a122bab4ccd1b23b0909f1d91d84c2c4f8b579c860b3b1117986b828829d251c2c5b96a5b4f8f110b3995335c158f27)
(k 7 10 0xff42484a22f723a42d154758ae91562d495adcc714d4ecc29f2d92d2374124f3585c1426af111d74bb616848c52f460bb43b5825e95a50d4b8e9adfe3a4f323a7316e5a9e61cc614fcec5bbfc8d961798f32771ba688eb15d25f82d243ce2223ae985a1213b4f96c909ee8b13990aadff37)))
(br 127
(k 7 10 0x3ec16229f1013dab420aa988a3622a7956aac3ea6246c0f67d82c462a55ad40718ac6d3e4551b24556bd15a17b2122a953dc5ec153e27c99c044750182b148290580af4ad24556c10b54163a1e5050e22fbdd3e3dc7bbb449d452f4e3054895a13b86bdca194d9dc1602b7)
(k 7 9 0x4345653580af403aa7d82e985bb45b8975e8b728c5eaad830510156874ab56e628a34157a1470117b0560c746096e304b7568b709da371582a7c4153e735a92f534ada4b3b15623692a253f05051c569a13e7392c057b09)))))
(br 53
(br 91
(k 7 11 0x2851d2b50113225c33a65da115a4a64a18e882a3482a660220231cbe9756bfc828f74164e1171d18e45ab5fe1ec8e8ad7f9fc829fe972f876a3b0b4248ec145362a216677692f50d4b8e88b56bfe9247479a128e9cc31d0a4590944d3c44c9e4aa50735e8730e6c1829463dc8d2c41e27fa161a8492521602bd053d2755cac95bcd1b054b8bd2123cd1b1d13f79a3a1271d8b29795c154ab9)
(br 85
(k 7 10 0x8492e405053b58241428d0593bb58e9115a799e28ea12414c14b9273c50563a94244972864692a3b5225249552b1d5a0ef1d11597ab482c0582ff0ad20ac1468ad4a8b5414f11054694aff3f8f3254415e6bd21a11b019aa224d5fead1fe82a952eb9)
(br 81
(k 7 10 0xad4044158224ec125d7a9112a274f131e9e21682d452520ac793a9414b37d3c4250137c8c3ccdea5a5d7a41425e0af352ae4529da2956a15a79a957223a9a92576c2c9c8e25ca4b0d1724963b092fa496b23c51d435151732591842a74f12b290aceb99ac057aeb)
(k 7 11 0x182ff2c43fd05608ff56a942b71d435fe3fd4a21282891c7505255fea5608ff5883fd821cde6a508ec05e240480bae1a4bd437fab57a1fe2161aad10a3cc4be1a7f9147ba122161b4d56af4569e6b114d476124762223ac18291d11a428e70579a957297))))
(br 117
(br 81
(k 6 9 0x3b4b9084a7d1d40502b5079a733509192bb6164d4ed4749cbc61a246ad091a3c9492c76125054d4351d454254d21e295215724b5393c5233512a27522254855cc9602bd)
(k 7 11 0x2b4b907fa54f756af428e3c509adc6cf3101435ee2149d3c52a7b080c953242446c058250de6735e911084b057a9524a18c7b88bdd6a9f18246d4312588911a1d2d5a798809e6bd316420acc24f15e9daad09ac058a29a2e66a496b3015ebcd2aab))
(br 92
(k 6 8 0x2dc10579a72929ed7aa30ad4b90d1feb51fe25de65b85721f33475830546880846d345d82bcc809e27fab52aab)
(br 127
(k 7 10 0x95264b115a2f5822b4c13da5c3d87b2b43dcf6b58887b60882a2ab503892a738aaf44a8bd82b06369f0d22d4c5888972c495569154842f51dad94380c1582ab20227c50d7a27d6b1d15645a2aad404f213e56c54ed58901202a92641f6369f182a6a460ab7)
(k 6 10 0x2de0b1b20a749470b16e3b485af54642dd22f4c107360ade0b1d08d2acb72c55a2dc9f2ad6a28cf75e88d8f65e91b60a7c5e922a30734f922b70b73051a4aaae0b09))))))))
(br 149
(br 77
(br 116
(k 6 9 0x9326482abc829daab055bb6067bab449de67b894a22ad2ac8aa4aa5818a512aad95f2714b1d82b147b88d0deb12960606da389f23eb646c8f8ac9c43e9292a960ab5)
(br 121
(k 7 10 0x14a7cc946296a2b252af4c52d4d71d17a1d69fad5218ec048e8eb13f90c756a628b558c441ee9f1f252a3e4e093a4d1ef911ea58e81b4a54051f274758a4fcf91597cab71d042d6cf72da42a55e8204954697a2c97c6f11a5e9474f4f752a3d7305)
(br 86
(k 7 12 0x1d4ed12f91af476a22498b99191148c11eb58e91d5ca4e5e2471d444991254562276aacf245498bb52a45563031325e8476228d12362a64f24ac041d6ed8783acea9d89794a34ed2c42157275af61af7)
(br 76
(k 6 8 0x3b48a94b0523a889ee475f280846d53270a58dc760ac521e4760a1e2678a9454a48f9285ad2a3b562f90afb5c1636bd)
(k 7 13 0xbd40c4356a5ebe429aa55cc145c84353eb53c887ae60b111723e488a356a3e4b952880b147ca02b5558f924b034057a12555b1446ae43aa028884f897c74ea930934463aab2228d7cad4f22e4b52f4ada1ea5046d6d152956a234a55cc445e8b51595a97a52c944557a5a9c64e2d424d6af929a92a963a2f45aa95731b82841526b52943793e5c90552af5ee8f)))))
(br 83
(br 92
(k 7 10 0xb1088a3602b523690853d2f79a96061ac91982b580c7423d6a214b70f2ab11d819e2759ee8d025a0c9342a06b156c3423a93608b70f39da3c4ede6974687f1cc3063a102c1a79ac6090a5908525de62c85b9d85d39a3d4b05)
(k 7 13 0xc125ec518b051033e4f16290376844557038a9213e49f94f90a5f0311e62873091258e71b5b82f8e71b60c163a40d151e625b1745582f928a1ee81a2b4d18a5a9832121e5b478b70fe39b0557059da944154a56932af10d8d9114788d5688540447c45e61f31b1014694aad0a9c960299202f3629110ed428f79cbe423d264cc0582eb))
(br 71
(br 117
(k 5 6 0xa51f252abc7bb04b912f7c94a3e488bcc455f29513586bdd3eb5)
(br 87
(k 6 9 0x74c2c8ac040ea55b14b5a68c50ea558754056eb52f62a24d45475212668ac3c49dd257436ad32792c2d4b0516e888ab24c4568a4463b2f254a6871a38bda294b8ec1636f9)
(br 92
(k 7 11 0x242a58ebcc2963a85bc423ac15a83de4a4aa5d7b0115b4b9112f4b59891125e022f5e224cb71254baf5ef0d0f15347f2a4bd0eab55583cd1146aad2e24e8e8a39d48ea356aab6081fcbb1d28e42d478e9cc16d218184b64b57859ee2a4733061f3b28ead9ee564c116f4d4961616c859ac3aa4ebe56d3342e1f271197b9e64b51d6080e65d7bd364a152b7494c185d3d4b05)
(br 82
(br 147
(k 7 12 0x3e487a2a85a5425525639e218e31d82ed81892c45e7211e616eed818f3304b513776ade16e912517af124aed85bdc5857a4856a8da2242d6e3dd0b2166b24d82236889d25b42eb63a51b2f4c103ed86feb74189710b4fb04b52dcab0851b5822ad6a93073ac90b9686d49b1e4a09379b1cbd0e63587512d39b1e1649b052b05)
(k 7 11 0x42d1522a6098a4f57a3b4e9a48bd4a9cc40e2a40cf3888ed2f6165f12146c1ce973779890d7d2f06b24ebe730d62ad1b4f8185f3c4e98584967aa38f1859ccada163c51b4cd0b4694546e7a5f82c749092f31462bc497a6eb72ac56cb6c7818f94161e454ed4948aa5455d8292c143b61e4751ae9858ed24b0542c7c8c182c3def3b))
(k 6 7 0x314bd4bc5b88155c145698a6115a5587bbb56e52c2b61af75e8c12a4858b6b718225cf9216c15eaae0b27)))))
(k 7 12 0x2e4759530f73ce7f4517af15281eead86a0ab110d56af479a223ccc182a95729715a4450579882bcd7a236f9222f324a76bdc47527515028dc15821f31b202f32027bb05d69f1da435ee1d2469332782858894c35eead415724843e62a2173b76ac4819e6e93dc3defe9f8f3a7a3643c3e84bd3d2735dfd730552adc12abd8084b94b055b84565aa687d4748ea4d8a24ef146cb752c15d2af))))
(br 83
(br 155
(br 134
(k 6 10 0x1090b70f2ab1233c9ee75a343ad0ab156ae41ee5c9d68d568f980846d3951be63ab51d63ad1e09b469e4eb3dd5ac5)
(k 7 13 0xc52e51d1164d972f71e63acf38ba2a1e7178ebe46295a769190c53e5e72511e7495b1506d7984dc455a10a3fab62a1cc4ed1b41b05db3152888ab573031d24f879adcc13a63a23475ac44188b1e67ba3cda2c4f7156e93fa955a46cf7206ad06d4b5f21cc4590e3f88b40c4f21d1e6d52bcc7cc741627314d36a95e6e95ac241471d22a75a3d5a444f90f98bc756a246eb29690c758b01))
(br 161
(br 117
(k 6 9 0x5ac44868998090157901434474ed39b053f2311d848c52b4ab27cb186c6c5298a768ab316022944ea1c21d4a2b447ad62276aac62a664a1628513b4695658ab61b0f)
(br 92
(k 6 11 0x8f1ae0697a9444484ac55a40c26e1ef33c44bd2121de6476070952c9448e3a2048d5ac04405824690f21e79974a0c742772f79a3b1952c144b93a40d0f4056a2dcab0f74ba3481ac55b0d)
(br 87
(k 3 3 0x4048294ac5)
(br 132
(k 7 10 0x1ce760e7058d8279fc7307f97c0d56a510256816e7643d56536370522e45d0355a371d52b0422ef3474fe3cd0e4d83cd0f928f986a1c86a6d0a4048ea949b8191b23c8691d9193d4351d8da7c7cc3ce6b5)
(k 7 10 0x11140c87be42b61a21ef33de22434997cb1427256bb60624b0374892c0e322430345c4793f1b43e0a1ee79c442b64a236c176c0c445033e5568dc3e62a50f98290356855ab5823a460c158a3e47cbcc808f37cb145a90124b034eb050e203233e44b9f2c54d8559e7034bc7c836b060678a1c4387f1b4738d87378c1481860c0e0b190738790f46cf182ba54b1d)))))
(br 167
(br 134
(k 5 10 0x10f11d5aa8ce91da136c50f740d2397ae4eb46875a1562ad0b987878ae646b7)
(br 128
(k 5 7 0x10508f8eab4469f2182b982891bce3ab5075a3c999288f2aceb60891c75e6c5)
(br 140
(k 6 11 0x2e562ad06ba69567890f40d1e40e2a17287bcd038ea94529ee47606c53b413b529222963ac181899a95e705)
(k 7 12 0x18252b15e70f22b0321e2963b0522a2963a45c60c3e0b0909da52ad1622e54a0f942ad65ef31e68e8b95295b238485c878a94b997bce0a1d68ebe475bce2e1db390849e34d529daad172294ed55897aad5a3153208752ced1f1d0ab2754a145a693aa56290510e4ea9572f381852903559d68f2dc2ad4a474a5748a582bce1f25))))
(br 134
(k 6 11 0x2445b85bae51d9fc0c4f9094765f2318a2b5055c821663390b1988ed55ab49f15b1d4d8ad2c55e5349327cab2c5d71b20a479d2234ed2c55a2e56f0f)
(br 140
(k 6 12 0x819eeb92bceb888b958ab43ddd69d89dc0e2a25ef306b5c91f038ea94ed0f740d1b52c1429452c45e623a3a676a5818eb7b8f34760ac5)
(k 7 12 0x4551120b0f2bc878a582c7446d4a454ab46d6b09046d8af388a124761e4560731266968a52d612097a9573097b9114264611d2ac9f5a96252c242963b058d8b7cec98a762645ac14878ecfe060b5316228714a2960a1725aa1e071d1622ac42a1d4b0922276bae1f25))))))
(br 77
(br 155
(br 134
(k 7 10 0x21e22c511ab90939ff0143843be47cbdd3eb52f47fa062e446df227d0140e22b53c8b92224fad4bd7ba3c2d5623e4eb48d7aa3103889da3b53e17c97a0249ceb3c63a43468bd518b51d68d27cbd7b840e46759d43b4ff3fc5562ad)
(br 128
(k 6 9 0x11e22a91a658ead0878e8889e651c75f244428d5a88c751ab524a7990e3ad2351823d5b3511f257baf42ac99929111e688d650e4aa423ccad445eec5)
(k 7 11 0xc54a94658c6c5793e56c8c26293ab5ee13f2779c4427c96852a3cdaf30877cc756a1ee7518ea52c55a23ceb28ef70fe3dd3e214f747bcd7b0917a2f4ed9c8a5444126529b51ef931484af5e61daab2c4888ed4a962930b13fa955b0314a7684aaac9f1fe819ee478f763a94b1568f32b42b4a57bc458a1cc853fc4556243c0c206ad5284fab64613ea579bdd7b19)))
(br 161
(br 128
(k 7 10 0xeb1124647556475234cab4469232ac8ea355a2360ab91e62067fc75321ee49e0b115495e0ef2311a4cbdd5ac509189f9384fc9def11414ea0ef2341456c748e90587c451a24e96c4424c9f93c9423c1e6229f9391123e071d7cad43e51e4f843c748f81875ab61e475fe2bc3ddfe7727e46bd)
(br 146
(br 135
(k 6 11 0xe916a1e681ad5571113f5a9730515a99246b11d64c4963de46bd3b45c8989fc43a3c9d11e82ae6064148f4f8ed3dd8ea5)
(br 129
(k 7 11 0x16a56c44ed2942f4a53b67206b52af5e6264b1263113b43de9aa55682d5564c9e50521c5e95a1c4ad5acbe3a7f15a2e43e63a4244bdf31d3aad4ad499da5e8b514d2763a799ac7995af705e9722e56a6d8ea1d4a8f)
(k 6 12 0x2955ac723a2e612f30f343509414559725a8ed5e9dcc74795e3ccf708f5e98f094147bc353f271ee8688697a63a7caf84c8c28cb17c9da13e8ead48ea94ad28ebd8493f24f4724e9f16a52c760b1b)))
(br 116
(k 5 7 0x4c606ed22284a1a13f1b49d0f82ad44761e8184f95f270a58dc760ac5)
(br 134
(k 7 10 0x2d42229f5aa1449e728ea8c1ee754e95a1d691a8c91ace3fceead5e83ad1d8881ed0f1d0ce3bab5ff5b5a9c4889462c4f756a0c8e97a58a0a1ee91af5462d440c9cbfcf6479d6223dc1d4f2ab21e43c6b3c9ee8d2061d5fe519eebd07f3aac55ab9)
(k 6 9 0xa492aa5055ab5fe43d4aed07f9e72f28d4a23aa582ae482840d2752c15e620e2214af756b1482905519272150343c52c15e612a58c249e92a58bfc4a9630317225434d34717fbdd5abd)))))
(br 116
(k 6 8 0x1e72748c4760a435ee918ab23aa515b82a4ab579c3c558ed5688aa4aa54158a10f2754b2543492c156b03)
(br 146
(k 7 11 0x109434c72b42e45ea1612f310d7582a68f5e8a55cc24a9c15e72704cb1451c36022d43a94a58ab41e7675c91d86af613230f75e9da404ed918b52f452c15e70f17a294c513a37ad4bd798b113258c8c788a69ed8ea518eed0de93568bd17aed04343855c9d2f358f37ba9447505ad84c4f95ac7484a2a76a3aad97a4d1f03)
(k 7 9 0x3dc363b030b940e1ab112986a32f70f7868bd80a8c7b831e2aff3dd5a2e4f716a638bd2c4be3fd033dd72ad86cbc1f3278e8b513d35af4c5918a541440d2782b142f9095196282881c8cd624ea57baf632f3)))))
(br 71
(br 155
(br 117
(k 7 9 0x4747d7cad42370d1f31d5aa3416b1d84a2aa51f2474a58488e94a4cab5fe494494c74b14aa385abc1159aa3aad23ab58483fe3ab53143fe3a76ab61a23a5cab47c9253ce3ab529a9aa8aac843d2d218eb1602ab)
(br 133
(k 7 12 0x8da230d0af8897b251fe789831d13e56a3b15101888c52d4bd2964a2226297a8ec0582314b5156819daa513976a02c1aca1c495da4962a0b3d3559848c776c954a17b0160a545aa2a2f58210709464f152a8c3fd4a5e8a57687fc461a2f45697b092e49389dab4bd848c776a964af71da5a91d628c5448af8a8ed475820da207274ec944964e60bb449e9a56927305db15116314c14fc754ae9)
(k 7 12 0x1092024fbfc22aad2956f030bd848ad27e1af7027deebd848f740d4a2f4c1266294feb77fa2c2e4a58885e96b27849210b5888b5315831d1274e57a629db1929656a4e90c3417a871a603157f8ad21c5e9da9117a86ae43a62a0baad4e4f392a9606ab05aba54a2dc2b56eaf2e4bd868888ab5eae4a5818bd294b387916a5ea8e1aaf7c812a732bdf2b513e56a2a8ea9451c51c75f249c7379af6131b)))
(br 128
(k 7 10 0x909218ec0c41509609f30f055ad6222e60a2ad2e44488a3a82aad82122ab7cc9c0752ae222adf30d12e2ad83059383d9569730421d6af90ab609f3278ebfc1564cc947fc755a494968ab93c440c143a7cab7fc756a21e908ff8eaad8aeb)
(br 134
(k 7 11 0x2dd22236c52d63b4d0b74890e2f4b5122b77f95f5b11d3fd7af911d4456aeb10e578f62b45360a7bade76244af8d9d683049d5ab727625cf993af5220ea3dd3eb507b4f956bd4390543d5e15688ad5d7250b57f89143d122dcab2347fad4bd989054b88791156aadd6b9)
(br 146
(br 117
(k 5 6 0x27d5af71275abcc27d6a46d4b0914a13aad156b5889db0f)
(k 7 13 0x5e88731d4b0920a12e48af4a512e52c1452c4452be557271278884fad4a693b49d4aad1e64faf612f708e9cd6a5e95a2bc2953f3b182529f327091295f31d82c6c9894a7b9da15355c9c43a4ec113ea582c3c24e76aac3dd059d8ab93add2211d5aaad0e2d49d2b4bd5c81ac6086d5aa1d574f2361825aa1d57272b60f6f320a43c76de31c7b7bced4b03))
(k 7 10 0x2e4c13ac4192a25ef33fd035ca943fcf788b149a8ee296ce8185354af34744bc4bcf5fe7bcd612bd1ee2947b94ab77fbb42bd8a5e9722f52e3cd1b10abd13e27d0341adc40d1b41a3a40de6b95291d14a4faf58305)))))
(br 87
(k 5 7 0x2b4e91155bbfc56bac9a9da5ea1209d5ea8df31b0ed5b8495d6bd295463148ea9428bb5d30b)
(k 7 14 0x22c5290b43826a12df29da2e85c357aeb17ab90f98d87bcc5253a616a53fa8c296361da8e94ae98588a97b092e42c6162c6064fc456770374a94fe1e486ac5feb70c1858ad0b73ccc139af6122b490962b77f87c9ee7fcec1ce1228df31b1627b9461ee739288ea2a7349c8ea2a1ce4ec111d49de6c574c2d4a9f)))))))))
(br 85
(br 125
(br 102
(br 121
(br 124
(k 6 11 0xe262ccd270478be388ff2796c5c9ac4c1dc99a3c9720a5a9fc9ab1e4f0912d4d63e6381c5472726d1f1b12d3f93328b5f469360d2ad2668da3e950fec79a8c746d8b11)
(br 130
(k 7 10 0x4bd1125f1b25e8f8389734d93a5c47e660bd33c7c8f8da4e49c7f63a94176428887723e6731c88a1290a4e7f5288b31c939fcda23eb911f4da4e714b84458a85a2c939fc96a422664ec72224c8fe2e64e4d8b538a5cbf3f)
(k 7 9 0x6389525d7b3529438a5aa6893cb57a15a5ec9c1fe1693cb54a2f49f98e8d9ec1c66689a4e9705f23d7a1fd8ea59ac2418a5f23c8fa5e6626a4da3e3625a99cd4c512db79fd8e1468726a970974393c1dec64d9fc2e44b8feb59a91b1172d6297e7f11)))
(br 86
(br 124
(k 7 9 0x3fc529157fc9c479138fa6c529374fd398a9131e56a7f10e418eb31d362272f12a2458eff12b1f3193722a93a0c93c4cfe28c8b25c2a9fc1fa86c738cd40e339868498937fd349ca962a1fc6909d28aaa712268d9e66ac5)
(k 7 12 0x27218b1ba0c549a8750ea23cff75cd61a1fc38a5c7f91e8b09351d3538a8c505353fcee20d1f1b8aac40fe44d8f398aa12a516a2d4c59f8870a1c6c4a917337fd344d8a34398e3fcfcf640c7f91e8b0e2a31fec7137819467f8a87f10e44dfe44cfec75288fa26c71433898b3f1130b59abfce244c7162ccd2e27e96a3612a52cb65e8fa6d190e21fcea10e4b9c56a0ea7f5ccd5d711))
(br 116
(br 138
(k 6 8 0x5d0d21070b5786962a94478d26295e254a13144a833a8672af40cd44189322c8f15e8326220667a7a56571109b3a90626d324885f4a8aaa0d5eed)
(k 7 11 0x5ea5441a34990952658e7524446e6a2d62253caf7692b2568bb1c7fa23332324ae2303a683a9233328c88c0c819462128ca2333638ed4455e839f9ec5e83accdda0e25f23c99cae224ac759091384a5c8d8af40d1b95883236c509accd3941abe3242c99bfc2cce43f95f2b90857a0e12a5))
(br 136
(br 149
(k 6 9 0x234ea71081d3cff63a541d55e4bae42a4be7f885a669d57a0c8a94a628c74a850d8e57a6c8a95e953a898a2ac741a645492e1feb1a86b51527fa2e3626e0622a8324ca1a324c4afa9f1554ccd5e8f)
(k 7 12 0x1152674d5144dcc48da6228b03978899fe77039a558e5f999ec8aa9a45a664553181a3c22ceb28e7e7f83d97c9fa2aff63875cb4a33f91b40d1e831325289ba264da958e2043ad1a715a8811d68d5c91318e996285f44c2bd3650d3a5a88b469c4b906395e9ba084ccbf45236c546a642e5d622e3622f4357a3cea28ceb0658aac4c50ea0caa98a98ac713a3150223cea043548a38598a5952abd0739))
(k 7 13 0x1c523151fef92957a4549cbe56a6714799906295472c4a90b12fcd6c67fa2c488b59cbac99a72454f9295394987c9c48a9f32b1f252ce506af15527f218282be873f1232740e1a1d47c88b3a906c507cc4e3e10705273157fb1c499159c871115499da9b3aabe36990eb478812955e05d38a3d2220c388a54192319020d5e4b88375a066b0d21a898e244d06f910b408e24885094aaf41c5672a3)))))
(br 98
(br 82
(k 7 12 0x2364f666ff1164f6071307f8a93a1fc4149cc54ba679e88325f0196a64107152e831e271125641c5424f2f96c04d64ac4cc458ff15a68939ae5b0111549d5e8382b0425b019790e31c9726a96a2a1ae727f89ab420a7c9fe361cc5347382b1c4f52d5360a7f93bcc44d2e57a36818af27aa2c6d038c87fa0d3590895abc54c6d0382844cfe4ad5e5d2b62ae9)
(br 117
(k 5 7 0x4550d3047c88fc065e1fe2643445c89c7e72f94550ead)
(k 7 12 0x20af91f28aa6420df2978f9acab4456062b52e0fead638e93cc93899cbc7ca231f4ba2aad43c4c2b429b0539b064e15a60c9c4e9827490e2fccd2e12b9e8a69ee0a1073f9088095b338ac442360ac10972762290ba58e445053e456c548a95224c829d28344cfe2a456c558e690ee20e56454f920ac14f9ce36ff2662768a2249d8984e9152ec44454bb051124baf5d220482a2482a8582af)))
(br 94
(br 121
(k 5 8 0x22c5ca26a31354f9cc13599c6513849369714a17e127c89bd34ad4066a25cf912252b060b27)
(br 116
(k 6 9 0xc28b28caa885a7c85cacc2af13e2671946c9f2172b579cc8ba422bd338c896ab6261334ac651384a5c26ddb03)
(br 96
(k 6 9 0x3acaf21280ad485a94759134864e85bb490a2610689902a5226918c84f91ea385c544f846a5c46912737f81564e8f48820e4e85a3d4a1071911220d022c327489c45294148909a1c2d5f05)
(k 7 9 0x830f948c54415230314a7fa2c41abc4a91e38846a5d031353e4e327808af24e3891e910af8aa4e1c47720dd69f8da8c81886c9d157591340c4894b1b459353b4f9127769279abac48c54438358ef2747a9546465132949fa4e2366644e13352070d1358c889cd6121947586d0d2ead))))
(br 90
(br 130
(k 7 11 0xa6c44b6a1252972c110946ba488c34579fe9393340c23e66ff888af748a52bc46929b6ae5832b05ccccaf888ff2bc4cd1ab9608af748af12e60ae5469f14a25ab911aa560851cfc11aa59acce23010a98d93346d7227c9985f9fa5e122e4388ea1fcdb3f0ba9f08f1fd4a5ccae4ef3)
(br 134
(k 7 10 0x3e457ac45c95e758b94060626c81c049a9034d9d6262bceb17275c0d1f1117257857a04f915e75c4602272814453ea324e7594689844e4e24e06519a493a06b99484c5134dc0c9aa26eb888871d6a34043ad274387f4dc4df2ad)
(k 7 11 0x4d52e13e478bef393c247594a9c8b956909295e701079c9e2e15b2784be44ce9e136b912f0919f1309b80899a355a4fbac95a024fabe8628c57d1499c244f92f56a02eb0eb4ce027995b139a89b425132024fabe171114a14b3d0eb2bd3ea38d875a124da54908a59ea3c2bd3e80a8e22295824249b2bca57487113d3a5139a9a47ca6d5b15)))
(br 118
(br 96
(k 7 12 0x1214544851b050a39c95aaa9133a888a42898a39ca4f452abac85a7220e0a89abca29d2899138a90b04491f3744e832712794a360a9122649c2372794a360ab911b45e726391127321242c70a388841ce6435f468a344d210c73f88390c164e0e72d4852714182a262bdd21028351c54418b9116835191574ce616a5)
(k 7 11 0x15e20e4e20dfe2544aa949b92a41abe22122a51114aabd4623681a544c52aaf242112a98dbfdd24548a8f993a4493a068a9034aa6c439034a946a556b1c19c529fcaf8283fa949511321d52579d48294a25ceb40d2a3aa3e22444a551881b3c4abac19e52c0c88bac4d61b1b899fc1947158a22970f625c9abace24d4f21ed2a52a8d5ab9))
(br 130
(br 82
(k 7 10 0xce40cfe4bc44f310196a8c51899cac2a66696c062249c8ca4f4f1fde6c70da2e88f083968f3484da1dcba7f93824493a0e9a5d12740e9a6d8c88488390a2a2448323c7f93d3424e7f12baba86af4191f2d858a12e49124f010fe2f8a10da5f93bcc67a0623c7f93a0d1ac1)
(k 7 10 0xff4c92d46457aa4455329b88884c644d9532d7488ca170912f2779b1c4b897518a31465da6ae43fc84a7f112124252e46d0967ba4898f924f3f84bcd8e3cc9f0e94f99e830be575458995d53545939090be3fc9d0691113638738d893101369ce4e4044b92b39db463d7666ff608a92064bc4417c49cbf3f4bbcc1067f9384fc9d33399270bf334b890d6490d746785f4ee135581b05728d))
(k 7 11 0x4ca551325a9089b2a67b112024f52d9c9014e55ea33a490a2651820cbb4d8c8e928c51a0c47a272d85b042369b9fdd6227354449112a7488dcd6269b26689bfc4392a518969fd1b89a958e2829391385a9582ad07fa27111224455ea3638454feeb1224d90124e837f8cf89b1c0871ad1a979a889bad27163033aae55b0d)))))))
(br 137
(br 86
(br 134
(br 103
(k 5 6 0x1dd264d51d46ad43f92e758753e58e9b075468754d83aa4d6a1c52eb9)
(br 117
(k 7 10 0x10b11648cd4968b59ac449398a85a6b2510998a6a203359691d4d6364d6227f09e46cfe4e5352729ac5d2e3b5110f735459365452d46c4b8f71718a9aa2d4e565114d4ed11ab93bc7c8e9da4248b1dc53d433bc7c8d877a19fc45a4a25a4f1de868da9e6b0f)
(br 124
(k 7 12 0x1094bd2c84a2ac712624e5e26ac728e3e444a5c7c2fcbcff271224565e49466923394d63f1b04c5393bad686629da1fc9118a715b833a022d6b21a49120c9b33477a19fc14d22116b73dc7caca9e6b0f)
(k 7 11 0x50c2d27fa19ec9397e072f2523168e5b91d78c3c4583cd0e06ff088d2c9a8439d6232780927788a1ca488d3cb1a4e62893446d32f819292dd353b61e2748b1433a96a62c0dfe97048adcff5e8c50e2b713933916ff9483391697bfe6a1e48711b5ba45db15))))
(br 90
(br 124
(k 7 10 0xc525e8f8693fa6c3f86962a1c3489325c876296e126eb0d6889fe874683fc6c7fc3c498ff034dc745b98b150ea1ad1a2349b12e45b34b211a43bac4d90f27454cd3c88d24c3149e8711fb190e972c693a362de930ef43a59fcd335)
(k 7 11 0x4d52519a3a50e3a537151099aa344d89326dfe3ac42d263fd373109b21e6247dd68d788a1ccc4dc0c8fbae031d1365c9e67fa1224a9699a71212969a6d226c475372f236ff9893349c93bcd0323eb92ba8191b9abfd8240d9e19f3110b92a3a9ac7dd711))
(br 156
(br 124
(k 7 11 0x7f835b1c8f86b639fc9b0d6b752c742944db3c4991f529fe861c49124c60a964e23645c7d6f250a15bc5431d3a1c5822447f8d89307f60bacb20c14698f1d33686474235827b8f82aa444388da4ea597cfe650fe4e9d5433522e81883639161d73d26cc70714b8ce45cd65e116872dc4191643cd61e1ec8b98e8722e3e14e4122249a1c475353aa6c20c5f1ad424ca944c8f138b34fec5)
(k 7 11 0x3ad2519e62c742958a5bc549a8a588931116a507f4650b5288c9d48d0eae99ab063a31c8b4c4145419ac7c8c96e0fe879a8c785a862aff0c722e6275875c768a2dc5ba664a2f58a0c587a3f254b422d6e3f96740d362dd0b8f87f142309dc969ad8f1d52bc41ad1f9a89ac7e2a2228726aeb11a3f9164ca958b01))
(br 167
(br 98
(k 6 9 0x8722227c0c4d4f2eb0a524ef93c5154384ea66f930506c70f23d8873588e9f2794d897c04f145c1e56ec71253a8f3032fa5c6686d529063c5153e47c9153e66aeb1327cb349da94be8b)
(br 116
(k 5 8 0x21e81bb4235fe878a578c752d060bfe6684cd4769365ba1715)
(br 143
(k 6 12 0x1e32504ea548d3bbac49487a5b35a192f23b4346897a86774d96e972865b9013c4f945536c70f911b019aa1629d6e8b08d808809c50b3ba8c26af922e1e24a9a927889ddd6f3)
(br 80
(k 5 8 0x818a578c7442d3560bb43e53a304f943a1631d365bc949b9274d50e4d9258596f15)
(k 7 11 0x24c8712e7b22a8b1e64752d4d5159787142cb7929dc40cc7438b74b9153c50b458f940cf32dd265f12e639d696a6c79879274c1819114bcb74b89abccb7638c1454cf519ac12d4d612971773fcee35b1d4a23b0312576a6b0f26aff608a53b42354b1d2673524e99c95f204f9aa9c5e99a4b5254d61e7775893be48e876a227192c0d9f43)))))
(br 46
(br 138
(k 5 9 0x1da870fe50516a516e9187bc4a0a3e62c04948e92856e62c0c2dd35978671fc9a9c636ff)
(k 7 13 0x8b28c911fc3c64a629b43392740cfe334c54597c244776391f5188d1ff0b1d28fadc80a0678b151621278c944c4c78190355d4b5451b78c7423f4b49e0217c639ad1f78cb4fea503fd2d5d40e3a2348b0a787d2d279a93510fa5aba81c758ac111d49480cd4ee1dc989439aa9e1e4d52504f40d4e3bd0c969da0ea5978cc4fe203358f90162bac31e0214b1d818a1ae5dacf))
(br 24
(k 7 11 0x11162cf412eff8881e5d6c580879c3c4ec9c50e1ecd7ccd443e3233e22ed1113e5317f9d63fd2f7892f0b726e5f311317f8a54c4fe67d0c7fa2297b1606292e90c759c77a1be45b8458ff3152bc61f1d22250de217a52d0c52b16032d0ff8ca82809422f4ff40e6240dd315)
(k 7 14 0x4547998b271367ca2b030c579a22eb1111ee0624a98c0d272032d52850e4b030ef277ca2a2853114e1e4cd28cef4375dbc18b114760640e2a1dc9b17a7f09b80b15d72f22a404a1be66a1f28aa447cb356e3ad1576863a5a33a44475253cd352aa5a7f16e629d28b52c3c2dc529f2c79987f1e4912749aa2e1e47494a3af94c60640cc716e8b8abfc50e0249d157c8979e49d11a545633fcc476d0e06cf)))))))
(br 121
(br 135
(br 130
(k 6 10 0x18a5b1722dd1a25a9a9cd9a5e96a970b93b91d4d462cb53d438b931c96a7a9ab14b6a5292948cda085e91ab7132a59e88d0e2cd9abe4a084bd4e7a9685298a5d2964ba3448af66ac1)
(k 7 10 0x205093e4b5294294b77cb14294b584cb4758275d7296287496f4116f296694a4c49889d22d4ae95ec944c59a0eeeb183315e8389828d274274b52488d2449d9c89ca748d244e2cd7ccd46292e2d48d3154e4d49ab345c93960a94ee47ce91825ba943e54eb50a77cb15162dc3b82e9828d2dcd6a50a535b158f1d))
(br 143
(k 7 10 0x25c5a98a5e99a314cd2f5367f1823e59a30492be57a7727a2959a0fe278a7458eea515322e7a96b060a24abd26acd7cc6c3165a2344e516bd18a22d7b2d28b1d8086096a22d8b1d12762c9462cd5f22d4234953bb3622eb)
(br 63
(br 98
(k 6 10 0x2fa9452cb416f9693b1152896c45056089b1824717df3271313e6564b53d2df052def952c6c1e32d4e5160cd4e66e8b28a9cc5df2eb)
(k 7 12 0x7cb1ca2a867489ec9d42c123646445e7283286749dca124f05608771ac1ce0aa163a941f252c6d2795927a190512f2d74ad4244a5a58f9182a5939273ae864d484c9452d2796a3278a96622968da95d2bd14b49c63d0ce92854a24f111422854b099894b26b091062f8ee26b0923a725ac9df21dd31285d6cd))
(k 6 9 0xa131425ac1468399ad4a2846b3e59a24ec119af928e49d2d35a958ac724a5087ca2d8aeb0979382f89ea50c18297a3e59a778d88d85e1548d314d6a51f2cd63813c8b6297c66884d1c575e9ddd72f))))
(br 96
(br 98
(br 128
(k 6 9 0x47488a5a99043be66a8ea745150e10f3340ceb8e9454b4879d73534a3424e87cd51a25ec740e3a1ec7f1ce5a4b54e4e493a869ccd506a5)
(br 130
(k 6 9 0x20c3f95d7f86718e8357cac5787fa350e08753887359073d4b54b0f0c7266a1c0ce62047521e5d438c75791b4b50318440cbb3d52881a5b591334b6ce8b8ff81d440d641b1e6681d751b1d)
(k 7 11 0x20e7b1106397d4b1d11b95a1e8a87f43c44b1c49c0c579330e71b9589d0ea89266a58e68d63852a5e066b25681a9e3aff1354ea7a4f41954a9d0831ac41a1e6a8d9c93d878114f221ceaa113a35ad443887388874183fc6d0f40cc735a363af9)))
(br 118
(br 135
(k 6 8 0x285434542350e5c9414b53548c1440cd6274912dd4e13a712dc9692d82a6a8d3b8b0a6b4341d3c8a827d0e6a50446d660a89)
(k 7 10 0x5147ccd449d4219e3f9653541c1481aa7152429a893a0e4a2be2a0ef21455fe50c39cd4458ef330cf1503f965063bc9e0a4847f848d0d9f05456074712e8188da2af93f82864f0540d9e40c9ac6dff2b06b47d1a4cc9ac6d15508458ef334543994a8a8a12741dce68d9ac6dfe3a525106a54561614ab7236071d))
(br 94
(br 83
(k 6 10 0x7492e8111b43e0a494475093fc168641443ceba1c04a1a36ff9a820b1d7f9cd6e8923aa28f9928399d7019aa74818e64592e43d6e20a74c3c3ae870120cfea5)
(k 7 10 0x84cc480a0b1f26a21e8d82ba48191d2460a1fe5ba5d032be026b1f2455fe2945b94af90979989d2348b8dbfe3a414ff1f2eb1054e45d3a4fea58784e4b22249d1ae6b6722a82a6b1f0ff8ea0a25d0f11aeb9a84e9fd4b43809dc758593a61e20a9120b351d63aede87c24fe093d0e0a912c29a95384a955e83))
(br 90
(k 7 12 0x45446c14234a77cce47f9f24b43f99e579ace982cac8aa127c8a508752cb41ae7a8d82c3c23414b4b35c465a4f52d04bae6668d82c043f9fe1a9331d7013fe6a2ce8ba07053e499a0675c054e0eeff988545413ad9c43be45783f95f43a5c0443ccfa1c0cd60ef6d494576821460229df3434c4b225c2dcee4b8b745ccd0f3ae3f1d)
(br 82
(br 142
(k 7 11 0x18f032ba63a027f91c33d421d6cf2bd070b0771ad023a8ba1ac7f9766a0eea343ceb8f91b1ac7ca0a46dfe77639fc1fc8b3b890a2d4e40d0624481a0d42b720a7fa56818a58e7053e443c0c9598e31e066b508989436d1ec485514c4d228942ff149575fee93b9068d)
(k 6 10 0x3e429e3e35cb48191f2846b9392b8c92b9288120c3f9325d10f53942425066d9e8830e61ccda29c6b20cba7f0d6b79685152287a84809dc8491b43d279aa0d1b05))
(k 6 10 0x3fc872448eba493a06438a2a44e6a112243843c3c34c051d44899c049ec3c566ce81c75726b2ba5c874ccd1b40e3a49e0221cb9879dc55d8e508c7424fe25a99ba59e31d3587a0c9d))))))
(br 116
(br 103
(k 4 5 0x136c729443e122449b63a34ed)
(br 138
(k 5 8 0x5a98b054347894962c744d98a5bb3429681936911164193248b341d4913391657a956eed)
(br 82
(k 7 12 0x40c0b74595f330ef1b669195ecd46287766826cff2b2830f81c944888199e56878449fcaf4ac2dd43a0c3d7b0521e46d031d52b2330f5e895ccd0323292a430f5bbb457845c3c62c6e0a0c52dc8d99a372b11a8b06722d6e777f822c813b936bd0ceb392145adde31d)
(k 7 12 0x2456e8b28c415095e9055a8ff23b0f629fc3fd8ac70b3c758a4757a76abc2d4bd868a723a86b1c9a92a6293625486ad4bf2b7f88e923330c58e89548cb45245ed04f24589b2465b0f8288d2f612109468eab525ac51357fb345a92d4249146c1487bb6d29704695e234898dc758a47492c0d9a24b030972263aff5e84accc8dbfc7fc0ddb31))))
(br 91
(br 82
(br 156
(k 6 10 0x87c5420ca71ad9a184475161aca1339dc8ecf62aff0a0c7e5a2846b12e9b1363b89099d4235b1c63acf1f8ebc45ea7a0d72743e5b0118a8f87f23e6746caf9b93313566c6c9eabcd6f9)
(br 146
(k 4 6 0x57a072b2070f0ed87c8499a4e2bddb0b)
(br 136
(k 6 10 0x25e9eb350521681bb4236ff66931206c59e8cd4d53d829da4165b2b27a4ccc718a35c9e5b010c722d1b485fe2d45198e45a353746df2266ff4be071d)
(br 76
(k 6 9 0x12d2021ad017cc54077a1d059a43d2b4067a96c149090f9693d4b53148636ed0a78188199cee31e5e28c82cf6371d)
(k 7 12 0x20687a244d99c25cd67518a508cd9891254d03a1a0c3c63a1dd0346cb4cbe0a1132f8a89140c216c759d034863af10acc750f4687f116754490648c144484f1fc91a1c06ea5d19a17235c065a256bd2573d122cd0d72d8290f768ed414829f32b25a669db0f248f122b0118e4591b4b6ce1aca195c14bb61)))))
(br 124
(br 102
(k 6 9 0x475261dd02b5062c76220e68787322e3ac5388194ce2c8e2c59ca34106558a8a1c74506870f82843c7f63a0c8f9366762a6425f0545535389151967291)
(k 7 9 0x24535026e868fa45330508093987a261a20457a249b8e888a730d4749ca1e8ea6d1ab511221f0d0e63cc75320d6c711b889cd1a234970da4051d3c91ac74d89b1264e61a8ea240d6459ca855ec507312e9b0b241a02af449391c51a20a7125638c9522bd))
(br 138
(k 6 9 0x26caf15ea115ea91424da4457a524260a4e63ab526a8285d4e63a4f49b4cb1415e9b408731094ba6c98a1280abd124350148af44d8932056a22c8354817e5e87c0c3bbfc8f98b054c90d47d22cd)
(k 7 12 0x15ec54345ac0415f678ebc44aca98d92251917050929d55eed23e8690131d8a2bc66b14405114154b46ae44699a6296a7135882d2c8fd8d3612b35ae43abb44db3457a1223536b50895788d4d838c1446bc59ac5b4a5c336221373ac4448af61a2d63a1dc5aa9e1e1d481a368d21f0d10f4c88d88b149caf5fe234928ea990898ead4c50acce51a51522bd78889234911d4994448ec95db31))))
(br 81
(k 7 12 0x913c4f915e2d4a55c82e4b27f33e0627485a958f1d049d02b52f55e5c87f52896a96720f957ad4a588c043e56a5283fbe59a4d4668a952b1c759f22d66a2d4a554a171f115294f95a97a7f8e8a510223eeb889f22a47f52ad4528a522a5289522c9d9abae5ebd809dc66886a7292bad7a528ed2748a925759f2bd1397cb344764a166721659aa55784eb1d9e83)
(br 76
(br 98
(k 7 10 0x1112f91121f1b1acfe4054f4b25e8893d8d92f4452e53c7c25681c7480cb43a8aa498f940e22445ff0d1f20eb1181b34fe9b0ea414f933a364062220b153e43e622ff418969cc8da5a669fc3a91a670ff7c9e536c7)
(k 7 12 0x3e4a11113ad2c44421b1b49a22757ca6c434a14e450e0a92c3c8aa0c515058883bc55fe7566ac44a93a0a942cee4d87550c140bb2f1f27f9e34324b0b25e8daa4ee0e63f9551b0ea674dc754a143869d48889378cc40ef1d495e226ca182a9485c549ca1e2633946d0d21b433a9114181d65e93295114dbe59ac7))
(k 7 12 0x13a9b12a0fe579d5da3fd1f20684a5a46952970ea7f528829650d4c4eb66ae446c85bacee3591b3ad3613b253347ca0640e4b1d23633e067590323eeb2bd370d3a8af145b393928aa5cd61aeb13686c0c9989b57967435d72d80ad499a362573323a474cd4f6571b7f94b15f338089aa748b044cd53aaf0cd9aa1a4e5455663b1b7c84ba9453d2c8d8ce4ea6e06c5))))))))
(br 149
(br 121
(br 102
(br 124
(k 6 9 0x99adcc52671f49c26d3e09f4d99d2747c6c478af9fc831062dc9338a3e3b0311b0e32747c5c1fd0653d274782dc9d0313e8fc6d3711)
(k 7 12 0xfe63bc4295319088ecfc8ecc48ea95e30329e9aab229693a3d1f4b92f2368f05f8dc7d4a0bea78929b64e8310b8183c52981a366d075184fea53392e9b9fc148d8979393340c2946d9fc9c0bf3f4c58f4f4194f26a5292d4bc9d1e12f270fe18a1ec715a9fe7f0309f2631f33c6d3711))
(br 92
(k 6 10 0x405112b425e02bd1828d8b5295114b8304975694a26d6a5f23e071d206152a58da7e29441a358223e6091f9fa343caf48f8f260a7f1d06097e3e47c9d2f05)
(br 82
(k 7 15 0x3e4859f24f52d88b1429cfe8f91b4790b1032e919829d29ea227f11e6098e8d18e8192eb72f92147ce64ccf114f0331e9e404f109d2d4d7030ce445053fc6d371d20212ebd31d2a088a026b284fe47c764217c25cbf1f06291d068f9fca692e05f494b6b58da3e0b27)
(k 7 10 0x18e5bc744d5013e52a26a6b8eaf4608a75b8b75e8832548f91ebd93c14628bd2d42d5e254a231b0c52d6b2888b5314f22dcf918a5bcfe0b038e84fa3ef90f98ea033d2225ec8411f2d88ac42f4b53f85a97a7f4488f93e7323e6717a7f7c93f4bc164e9b))))
(br 129
(br 77
(br 71
(k 7 10 0x1314547f0cd3a8cd5284b9d46d6285899aac9fca92ad445486b334da4bd313fcff1b26252959295053a57a629621d43ac54f92959a671da514a69f3254555a3e5156691d4dc8ec9501628a39fe750a24696d6a79)
(br 91
(k 5 8 0x13f17a5299c989fee913f5c8ff768a75698a5a9e419e5e29e1ecd)
(br 116
(k 5 8 0x33bfd151474459a76cc4254a48b5389492fd1dfe971497f8ed98840a233f4c4889db152959a7f)
(k 7 12 0x10135a9498a548ea1a25662b91fe98a3ab507f8e833a55fec510f638b92d4fecd0339b4753f8338d6434f24459a7f6287698a7922a1ff3176a54879152228aa1b2f3f91b2fb358e990f23fc6697d8e13da1bfc3b51135a54b11da629e52e222315113b4a59ed0d010f90f9348eb1d7f8b588875769e492a2ab122a21a6d454f94985c9d62252b34fead))))
(br 71
(br 102
(k 6 10 0x12546492c4450c5a9fdfe29ec549c22cff4b152339654b4d29e434ed444da3c51b4454a4454f43493ad4bf311262dce946c2fa9f1154c5419d8a23b43569275b8b519c8b889272d636f9)
(k 7 10 0x43486af42daa6a358305182c50c1768a5a02b75684b12a3060aff0c182c9d7a911fe444bd18a46b06423fd2546cc18289ea0a88bfdd2116b71168dad42a9055bb04b2454b1a9f1d02ed360a2a460d24a78ebfe96a517a86892a960a2b452c745896b0d1278dc142372782bb59e29488ad43a8ad4456b0d12a58bb6622b45288d5ac74ed1da1e46746c1582b9))
(br 83
(k 7 13 0x20a0bead97adc6083f93a9913b3fab4c162839d2c458e6595ba944649dd0d5a6093f3042ca956eb9046d1141b153224c3fd0d5a1222c97c2fcfc39c3d6ecd18a106c54c8cd3143d81a4b986cbc869f25c85d52cf4b111d7c94acd3fd0d5a314ed0bd8c85962c158216a1cd8a7914a2448b1cd830508b9f8b5314597c839d0c5952b356eff)
(k 7 11 0x4154ac52e488b3419d4366ab4628bd529152959ae907ca2aad66972b10f26698245a1e20ab918a82bfc3fe0a3fdd2a50a5458a93fb34b2b7034b15050b746dda444e962cc5fe11d44666ff4c4a7a371566b1c528ad0a53b50533b0572cf))))
(br 133
(br 71
(k 7 11 0x294ff18258a0b270c182936494f13b45ea5476ba4749822c2c193c154a3c460c1460bb572444c13b5ff0f222222c5222b523aa51e2bd909624750d2f5d24cd270419272593a94475d3150755a849c9d4a5eb060aaf)
(k 7 11 0x939cc57866b1c8294a678f198c3e86075669d23356eaf49863bb44a98a43d9a21ecd3dc4463a1e2d4bd5788fc9d0f0da8aabe0a2bd0f66adc90a2a4561ee939a6c529fe6696e19ab799866ac466ab482b047f87fb35053fade4e19b1119aad20ac11fe66ba4295da3fdd22e60a2c66722a529cd9ab78780f6a150cbd15793b160ac109d4758a14af15e87b2959ae917a749272f4a582882aa4a566add5e83))
(br 127
(br 65
(k 7 10 0x909d2a51e2295d2bd1d28e854c44f19eb14749621ecf9a287cac4e99a8c74a8e94854aed08ed5545222c50ea4a98b4d3d94d4651d26a23519a6c454a51446d54c511e56cd5f2cd0cd2b6a6aa4f616ea944815ecda6d0c93242a6aa54b05)
(br 73
(k 6 9 0x1d31d14a17cdb0516eed27a3060a314a50fe1d4795cad63a0feb976857be59a8f19a19ab718a76b04e6a7)
(k 7 12 0x60bb4cd12ac518e414ce21e3355f590c57899d1e3c414516cd1825b959629cd4e2e476889829b4449c5533320a3b45ec14cd3892a5c85e8f97696a0b52f6d289829c4b90e65791f33a553614aed334529830514a09ac7d9a677ca5457912609f271478ed1830527a3c60a7f16e31532609cd4f43)))
(br 124
(k 7 12 0x5bc144a8bd82c9c05b47c9e0aa50792545ac1498ac4ce18a7918a5ec14b13f887adce69b0b7398b53149d498b52f4954cc1d61a36a3a4746d6294a4aa4d1e17a628c193c14b141abc4c8835683155a8b0c54f93273538498e69b1224592639a9c835b8b72348794324cce4b07133a6ca18ed4192727478731553aa4c554e218e661c55549a3c1c452b151e5ba0d5ecd)
(br 130
(br 102
(k 6 7 0xbe53a4c57a0c99899abe864bcafa69ec2a4915b8c5445274c8a9106672662d52641abd1f1514e2bd3229c57a0d6e4951ea5)
(k 7 11 0x14a7f1cc6794aa914ab708d47ce6c125a869155a94a29445506c15eabc5b8b75e8c116aa92dd721e254a0c16a5caa51f631cd4a50c4556a52a4c8357849cfc62c541fe7e97a94cf4dc745c8af12a628c71fd4a994d848972529fc60a7c14249b14bd60abd060b55cb3ca50a5498b9389fc5c9225296c52982232938aabd1f27))
(k 5 7 0x5ecd4ed262cd1314d8bd57856bb5722b4bd15ab58e824d371d4d59b0d)))))))
(br 143
(br 121
(br 117
(br 136
(k 6 9 0xa553c744fd3685a4e4cd3949d3f1364d54f3d28e3ab50ca5042052a136799293538a3d6a1024a91a7728a5a8f21e475a0a3d72cd)
(k 7 10 0x252c52f4336532518a29c955e87117a7723d9b3516a4947166c743358a33425642bd9a8b58ec2c0a72363aa5a893911e9eb358a4b443862a04a566c745a98a4a99b3587be414ea560896cd42349b979471d5a81fd4aa324e1e33f49e6a4be5a9504dd664a12b592e43fa966b215e8ad2744ea04408c2a508b23a9693d1e17af13bcbc49eb29688d29cbd9aa558b01))
(br 102
(br 124
(k 7 10 0x3142551a5ba6a62a3693c443b9362dcc59984d4ce7718a24537598d89f939514d44897b2d38c144fd314e63a14a9b136b79687717a48a6c2d90e8f2643c922ada48734748eb14a495996c15353889f18a734b448cd52b0f)
(br 130
(k 6 10 0x770875a88e9b0d62d5367f2b2a7a2c49cee4d91e26c731fc8b2f88f292c5329220fe8f26d7aa50be2a4ee4d93f3887908d35cfd7297)
(k 7 12 0x11b08dcd66252bc44745ecd6624a5250b79fc749fa63354b89fc754a3142f64a8ea5c5263aa574c3c9aa3626a4ac6ce649d3f3f91610b2a4c5b3c3d2746c5053616a9b3f8c545cfcda27ec52b49285fa299422c739993d87a36e95293511f63052a4a4adec36ad67e9b1725149fad52a92c9d2f11)))
(br 92
(k 7 11 0x27e93c4449e22ad21627e9ac9e02bd08d21c5e96a2dd4aa30b52954711999014464e2d4a513f5296b3d87c742dd4a234bd4752e25c8d60854a942d48d4b94b1d3061e8d8ae88d295e25499ca30b54da5e7e16b4d05f2dd1a5ea5c534ee8d84b97e7ea514a2666b46b064f05)
(br 142
(br 82
(k 7 11 0xd70520af11250733bcdc4b97c7492ea78889ba4a7712e5f18a8caa2a692ea78289fa9b0521c2360a43a5c5ba8e033318a60a7a5185ac972fcfe0b270a7314c14395110b2f94e92d649ea7e96d260a4e498d74629e33f27e60d25d30f)
(k 6 10 0x93ab44794e4fc53b04ba2a44794f0f49e22b50811f260c0453c466693905102e94461ec515a28c47c157a9120a4f44fd7b059387921c12f3f5bc145e88962ba61e9b))
(k 7 10 0xf185874c3d36bd26627b118d93d222e9879110a974c3d36c510127f11125acbe56a628496b3013e57a202bd4881944f92ad48092a9eb144952180af54a1127cb14222a69b682b512ebd08f0e26b5ea443fa7e314c13b8c1278c14b4ca4888f09792982775ea960b27)))))
(br 117
(br 81
(k 7 9 0xa5264528715a885a957b1d12a6696a2557a9f10b5290b768b92551d88ab421c2766a4963a815a8952057a464391395e9fca952c04172ed85838b34c111ab57c892ab45ac75158485cab4a5092c74ba5c854c748d52ad6028f)
(br 161
(k 7 12 0x13eb526427c588f29731ab46083c9823d94e7e1322d582734fa9c5a99a298ed2c42e92ac523a808812e52a58ad42228e9c486ae5fe1c5f2cd31a3c5a97218a5a8975cab4f22f456a22b54a8f93fc992227cab59a1f286c950119a9912ead2f44399a2e9fe528753362210e2559aff56ad4a5876ab24f43a42c1298f940476a121e5f221d2180b04e677)
(k 7 12 0x11b18a19b399aab62a0adcd672ad3063a27cad0a75ac741163ca3e6acd8892d1831d44447c9c2728ead51e19a4aad55a1e58335092a3c7fb063a4f5153fd5ac57c9198483ba5e990b997825e5d458f2c511a2350eb529ab4465274d4ee1dd8ac11824753512a630a511a879a94d6a05ac952a630ba5aa7222c43ad479929825362a3e0333)))
(br 133
(br 81
(k 7 10 0x1e2b5424b911d5a8ed5ca2424f252e63a56878c752780a94609225c878c1478c751b1253bc9d4a8f2126688291b788f14e5dab93349ca3a80a9676304a511d52b3ce6294244ad52bb4489258ec145c9254891d52c064e6b)
(k 7 10 0x2e4cd26c7f847cec52982870c69b8788d8a53bbfc4343cc76969092a66a6d8f43182878a6c0474c3d6e1224f9ac9b8d91b1358dba4a497229602b71da1ee223b4a6c14cd5b89aa631b74a6ec61dc60a7c67c3c96a122dc995299e60b1e8673))
(br 127
(k 6 10 0x1f260a7c9a98a48a9c17a2b59b3529853a449f398cd15a77638528bd48cd41dc8f5e98b490c65551a5498a951da82ae4cf3314d828ed41482a241ddd282a94399d2c19a8951622b48f66cd5f343)
(br 132
(k 6 9 0xad0735196f0d17a2dd5b151558ab344f92a528912544fad69a12a910e73d3689149c4f9cc399494fcf51a1cc47a44608ba9f5e84691f0f27d9b05)
(br 124
(k 7 10 0x24aa3255154142c43c92b59569054887398a6c1cd2a82847a441fe4ead51a94568d6478ad1221c51e2448b568e453867479b4c650d273149990fa1a3c3c9220e33545ab4a614ec521e21ea748adce62543b939479c546cd)
(k 7 10 0x3b492a9492a6b311414a5359887352b342f522146ed5c99b0d0e64f8c12349511ebd4885b97a63a450f49d4a18c5b9827328d7222c47936399462a53b49eaa27d191224f8cf49b1c544c91e518a739a959b05)))))))
(br 83
(br 129
(br 161
(br 146
(k 7 13 0x294cd1c46093a2959ac5030502b5162ad5c88ecc59a1ec831fd4a19a56a5eb716e475012b4fea584cec8d8cd4e8b74443da9612878c1679cc2958227eb515ac1388f309152ab4fe871114b8799ec8e99a990b5424d27694aad3f888acb1d4c61e9b242669229c866cfe3a1e48f30426d6b118091d212a53b423cf29e92a66c455a23d4f7984e982a53b476c741c56a60c461eeb)
(br 134
(k 6 9 0x13a16f1d5e99a0ab114755b450b744572474975e8889b59b051325690f12f1d2b5fe75827622ad1d69966b145356e23e1e808444f24390951cd31d10e34ca55ab5)
(k 7 11 0x444a50b527622ff12f8489143dff050529fe627fbb44455a8782cc452152b342dcbd056ae4fe6096ea51f27599e60888ab4b79fad49085d26e5ec58ec044ed4a16452ab5fe7588894a8324452ab59a1e61fd5a5b85560a94c5222cd8e8cd14ac127e529831d0a55b982913ce0b19)))
(br 155
(k 7 11 0xa59fa5e1a4fead1da82879972a51e6eb15a9b92892a3c9fc6e1b51090c04455d3315290d415724548aaf4b524a15b1574a94295d305848ad242e97f839a9486a2a9111192a1aad66adc404799d331528ad7f85692180a3cf3759253a48dc448aa527c85188ab59ac519a7f94a489820fea513666c451b569094fcff5b87f798eb1fe0fea575ab48299a910cd8a8bd6088b1fd4a314cd75a0d1f19)
(k 7 11 0xad3cc90ba412f2f8ea1a485d24ec404ad4bcbd0f92a6c88a2a90911988ad4461a534eb09b97c760244420d162b46d6093aa50f3a69f2eb21e295118eb364ac518a6697a23e222f4b1162629263154b251623ad9b11568c507962ab491748c523a484e962a94849fe52af4528a58e923056089ca66a518b3120ac13ade719)))
(br 121
(k 7 11 0x1090e984c5c11950e132f4bccc88826c4f9ce6f1d8286102ea949b9b9fc2f53e7384c6c04bd0e5b05060d0e6b192b7258484bd0d193e45289b21e4a8c9193a52f5b8e8b93043a43f9e28752a4aad04a9d3634854a4daf458cfe458994d91118245a950ec598c3c92a220fec54662e3140e21c623435a97a62c961eeb)
(br 117
(k 7 12 0x3e427e84a4d5b0d025cf13c99b438e89fb344d5394fd9b438c818a79a1c751960a22ff2a64051d23a3366b1916b110c58cb040f2ad17ac19aa2211f1d3b5e22b51d16b1184c96870f0ed47535a18ad7c895486124d50918a02753e831ce6b4366bfe3218b2116ab126a21e9b132c57cb361b1b)
(br 161
(k 7 11 0x2447cb34529223e59b3b12219af93c9129b27a7699a22479245d2ff06094b1d17252cec9b829f23a49b788f12c5050c131ba5fe7f1094760a474b17c905212c13e53e4159e33c4ccc4f98787b3045a898c3d1d528bd3b45298b1d60ba5fe73)
(k 6 10 0x20aa520ab920aa587f4662b091053e50d45b3484a323361b6310517a52ba4fe9b13545a62144938cbfc09f47aaa2f5d3093345b839a958b1d828679cc49b35f337)))))
(br 77
(br 121
(br 155
(k 6 10 0x27c629099ea425888f27ec52f60a4259a7f058af4fe162829fe7e444f94fc6c828334ce5f0ce8f06d2b6126297a1025ec244fcdb1121288a959a7f92c0c2f6122d4bd31602eb)
(br 167
(k 6 8 0x2c5051f29f212336223352585bac8c8a525f018e88597c334b53c8ce8f92c0c96a3a2232d16e6294b1d988bd1d674b16322944893a5b2627312a66bae4b0f)
(k 7 10 0x105425110818e8bd2d6124652585bac3c4fe23cb7a7e2217a7f23c9f84892af51108f4bc16323ac6297a7f14a7c9d68f1117c9d69f80c9c90a3a9284859ae916a62c041ece9629112956a19aa5212815ec94fe06294b2f8ec043f8ce3c8b584c951f0314a5e98a19a84a5c212892dd6c444f18ecfc2b4cd78cc45e8a578a22eb928bd111968a592b344b94b1d09596a3a334bd92cc5d30f)))
(br 129
(br 167
(k 7 12 0xc52a284922bd122cd0da8e91d3cad48683b61ecd31e4a99105434ed3357210b87c948ec056a2026b254cd62833b14334ce3cb1d320b933b3466b143aa4a4950d47602b547c44444359272f8e888c9c24d6a80c74456032f868cd14a66c753918a2959b118c89705ac247ca74d685c444e90f3cbb42d65e47a4e4aad0ad3362a0eb4d456421118a91576a56621db390ed13b1166c3e4ae9)
(br 155
(k 7 12 0x4bc404f2c512f2f92f494fecd16a2f5223b4c52d4f2086a44cf2f66adc66926127250938ac365e19dfe1da52d5d4321b2f10d889da790f992a2ab11294be1a8a9f24568e528869d4a588b34fead1012d88695ab116a76915494ed569e42b64acd3f8a52f4c503aca51186b34ce8f)
(br 71
(k 6 10 0x2f4b5869c40ad4456b313ae1ab914a5a82b63a7962c0420a4bae54a1da889e4b15690525c8095a8e9e58a2c49720a915e8eb2959a2b41b54a8095b090eb878859d63a809e56b25)
(br 63
(k 7 12 0x52ae41b64a1f31d80ad4c509fa62755ca4acd10124a80c358a0674fe3a4fe1f2566a646294a5899a0629e4b597c760216a475114a46696243cc4eb3aae44465f01868f90792c4ea1a56b111f275bb41b50e66a964aad10621ab5334e24e498c3e4ae9)
(k 7 10 0x47425d6a62c0448a64e914a3e4cd49622ad1724959a13b255a898b1d3223a25e4aa50cd8ea4b1124aed5687c8b5989e49292598b356e14acd0a52f64b3174c3c4a8c52dcad8ea0a0f2b72b43aa0a5a9c45b95ab98692f1db3118e4bca5d2ff)))))
(br 141
(br 161
(k 7 12 0x3c478b1478b342545793ecd858b1255feed0ed5489f66c14908b1484c2398af27d9a4d51d78a122b5f22f44f8a55a90f33ce71d3c49f99f270f652b360b2526a8e9da7c887be4a5bb42b64a62bc4f216af9588994fc47bac102419dc9f23eb6f96690f19a8784cd663b3f33e0b0d11d3b5fe20a3163aff9f8af0c23f8ff62a7c76b1d12069494ee7f5299ee9)
(k 6 9 0x2544fac4cd15b090611ce1a8a92a2f5155884f95e8327e4795e9366be40a98e93e9941852a2a67d1c9127e3e4cf86c752705))
(br 133
(k 7 12 0x1630cd5babc33622eb26216a8f2de2a9f88f75a4c1ee2243dd25b9cc2dce63348f4444fd9ab75784abb5051dacd2b4b763833525a9ab5d7371d23362267aa619b1117a66a42e94f9053346299b113a67e44466ab496c044fc6698b3133ca58eba418e9623b053b4c2668cf39c961e3b476c4429642b70ffa591d78ab42dc27e4287c95dacd6389903c9630d4956a66c443c4f219f254a96266ab5d743)
(k 7 10 0x88866a4c66d4d4356c341e56a5293221a62c952f56a222b45ac4687012220fe4e8798e8c52c632ad21b11a1bfca98ed26466847c956b1118a6681e66ac580821e3aff3b480cd61a29484c44ed92ab6870f)))))
(br 71
(br 161
(br 117
(br 134
(k 6 12 0x1daa32c572ad0f9879fe40c9ac3c5cbfcfecd040a8cb1335271f22063b0f3feb628cb16791121c4051d40a8cb185ad420685c96969090b43cad4390f3fd3521e7fd6d9ac5)
(br 128
(k 7 8 0x3fd2740c28d4a26a7506951a9421cea49d0352c7582ad0f92961e43d27888f915e5cc44a592842d46a5216939fe09e4381a1e3ab5087a965a2b45d0ba42cdaa5928a5565359083c9525aa1c3c9763ac5)
(k 7 11 0x4d481a941524d54658c2cff5cbb479a6ac504d4ba9c93e431fdfe81b34798b50b58e9da3366af187848672ed85825f4d0f3115cab48781dca38e95b358592eb58486294a76d44628628e285c756a79052c756a6283cc455a165dac115a2af1d5ac260725)))
(br 129
(br 102
(k 5 9 0x10949484a9e438c5075889330d1325e9db2536cc48e82de69849fd4f212b592a94f9)
(br 92
(k 6 10 0x49492c1442d0992a9423ab5222ad2f64a565da2964bd212c4fe7515a889113aad61b3120a768b52b61a3b47695b1b19e4acf093c455a202b50439446946a963a504752948d82882965dac1)
(k 7 11 0x10518b0d0496627cc7492a627cc256a49492af4154714063ab50758e91d3fd7a46c14ed60a1c4944bd6f1d568c1769452549387916f2f566132524a7c92560c157a91093a9af38282e8ce848c523446ad5831d808a792116f050c52f60af393d442ca4f1b076a3b0b0dac5a792141448672599da4ec1080a4e7f5e89120a489756e29af329b1d5ac264aa5)))
(br 121
(k 6 10 0x2f4b93362e9717a669094148295384c94416d2415f3015290522254e0a54e13251721175ea0b693e54b014bc9c988714c4a59393116a62a950e1733118a49d7a4bc878ea96330f)
(br 141
(k 7 12 0x244a58e99b0514a66be4528bd2b50d7c8f966c241e2b933e1b630a318254c144d4b59899ef15c887bc4f9414829f245de2a3528a53e59b3b21224438b35f216cf945d191f267c360b27131a99398b90f1130d7885aa2413cb592a942f5125ab060aaf09562895295da2a60a2959aff)
(k 6 11 0xbd48882b061215ac15c8f14248e93976c948494f29e99d9d178ea770152a8c4844265b014954a9885e88792a5b0110eed0b980c15830f18243ea623a869395ec04f10c19cbb62eaf)))))
(br 129
(br 65
(k 7 10 0xc52f45e98b0d0952c572ed22286a9e434ed11b1136b348885baf6121525f10d9b1521266be490a0a3fdd26686722cb21163fc95052428db35e61052eadc4594629a82974febd16ecd84a947699a19b253cd8aeb03b662939654a3b5055c8c53b5d6294bd41612c1)
(br 185
(k 7 9 0x21ab929ecd2227486760bfc8a9da938ed43573392165c9050ff255283fc94494fea53e59af31fe51e128588b1b47914a6699c8633436ae47fc548ca4a8a8a697612a53fab4569da4359a45505434938f384c957a21a4264abd3b57224a82af4ed60a441db2556885c34ed9c9e6eb)
(k 7 12 0x10909e424fef31e60fe8aaf6130106296a609d4608609a62aad7f8e94944955a80d2c339165918a1fd7af320a4151628c7f5e8e94956b090ea4948aba55a45602c152892ad445602c518b0d3b5d62951502df298a9d56e4a4f94458a2c632ad06d18a3fa94eb92bcd9a3b)))
(br 121
(k 7 11 0x9ac74468ff092130b1f24750b5299a295173310511654b143faf474ad54a474bd445055c91120a88a94f966c6c5ea22828cd4466228c7f2163fd4d4a16b0914a48c05f3272122168ead48c88b8eb1602eb)
(br 117
(k 6 10 0x2c460bfc4558af90a38e96a2172556c245a98a668205466299b1d928c52c4cd28e7208b588ff66a0c66a4c7ca8d5b0d21a474859278ea95824bc2b2a0c7447546a585c956a24f5324a8eccd8b01)
(k 7 11 0x8ea127fccc47539498eda9874a3b0525a8e97a82c04455621394566283475d2ed99abc8a99e4748d2f5821168bc754a2231d0c18eccc92c2467925529832780a8c5c86094a835799a24ebd19e60ae45196aa509f8ab343163a52848c662a1469120d82af828bd20a51a949c90528e3a28c9386abc49b35f31b)))))
(br 121
(br 79
(k 5 7 0xc11758ec515a26ac15ec2451ae484927889f2cd)
(k 7 12 0x21662d3c4157242d4a6698b270bd31602eb18256a0a6690b4458a8718a6690b93882c9c82c24cd638c5335d631431622cd0c18cc160618e31d9ab72223360ac510baa8eb62c041171d85a128190323b0b66ba67e5f0bd828147313a4e6bd8484866262a0a74c6c7498a82c0c5e8bd908bd284c582c9d4a039a964b031429890952c9d9a12180af4c5335d67f))
(br 129
(k 7 12 0x62a9460ae493a16aab34eb0cd7493342d4620a8ac2d828718e18e62cf431622cd56842d4b153b4a7c1452b15823350974885b356e5f2124c572162ad1255ea8dd64254a43486adc86c44132b73b484a96ab256684a51116eed8ab342f612a5749fc3144459a272eb455630d56862a42a57490518a4561acd12152ba56eff)
(br 117
(k 6 12 0xcd2c41fccf868bd8483fa16bd80a8c85a4a4263610b9ac05092c4cda19423e5013358a21c1fccf9aa8c67ac4a1a364e5fecd86ab410b92a94bd848a1c74a1c2c93b1602c1)
(k 7 14 0xc582852b356e17a66c25d2af0cd588cd568c5415823356f271092dc74bfd1618b0511d829dae919a445d2b757ccc3051a5e99a4948eba54a304cf27e4452593a9602a314a27d9a11252982e95785ca12c11d23a612a51550e931553592963a17d9a5564f3f0c15c99a9f084cfcda27eb717ae94485eba54a14274a9474af493a3ac560abe0a24482946a50bd2750d51abc18a9f2beb649b35f31b)))))))))))
(br 91
(br 121
(br 102
(br 77
(br 129
(k 4 6 0x24d1e1267ba3e87251273dd1f2b)
(k 7 11 0x11f23f0b4088fc2de24ac3c4b982c7d2e105a2c7d473f11195a26445055163e5151f51c9c8493f56c4f8679fc16568987ca222d436a260a6720b458fc6c14b4388891c450942e4a1491f34d8dc16561be263e4ad85f25c5a94ae92b741a2c449f8b927e96bc45666aa0c6eb61c4b92968b058fbdc3c68692a3e25e2644c4faa69fc7ca613d4fe3a98a4af120ab90da528917c96c47a5eb70f))
(br 65
(k 7 14 0x2769721e3de06a52128587f23d3f0fe10c7f47a9606277090a507f52c26770313e49e7f0b74cdc859f212d63a068da3c2627399a369f07f31cbf3f0a525d1e24a5f9f8974fc9c17d8f4f88849cf74b94a8f2668d9ee31d1b3de4e9f18e49cc7969ef4f18e4b8c53f84bd54bf3f82cac22d1e4f88b21278cee7e0e68b23b3b81882cee1f0712731c529f2f7a78a52a6639ac989f252c6e1f13)
(k 7 11 0x12740c81c6c56e0a46e224451b7ccac3fc4c56e1627f0b8391f46e260b99fc14a7a3f131e227e66425294ee7f0735a8c14b25818f9103afa9f050a525ce614ac7a7c46560739ba4b1127e0d73f3f813692a5a2c163e1294867e818ec47cdc408e615a62cb5e240d1e7115a408ca40ce622282ccc9dc0d1e1fc6b4a50578c960e5147f1f27bc7e268b)))
(br 77
(br 130
(br 75
(k 6 8 0x8184868af795a3c4a4b995cfc17ab992a270f17a5165622e1e3c4b99f878c9c8094b4511a5153f5eae5ef1f)
(br 82
(k 6 10 0x8f3c42c71f4fa36878e9819cc424268a23ec6ce617ab933893c652547c8d9194868b2b7ba148791923f454293746c8f91f9f9ef4530937819132e209b3fa2c7de28b0613a67e1025ccfe3ea3)
(k 7 10 0x49c95c0d371035ac6c5a9d28f8bd2d63af11722f6362e446cb9959cca3938b9475e223d0f2569bcfe068921e47cf743ce6237094289fc7c4a61f137881f66eb52144f85b1cd6a5320289d164e287272128ecfc57d3f8ecae06f9)))
(br 98
(k 6 8 0x43c43df2790f98d87322cf187c4c0f30b9388f13136ca4f18785297b2581ba488a020be52c4489be68a44c95a2692be63623f2711a40df33117a7cc4de2f7)
(br 94
(k 7 10 0x42d0921242643272131b11f8d9164b91b116f187c4c44c80a26975291b5a880bc66a4242048f84d151b1414652247ca1c252eb992bdc529019f82152e3dd3f52c0449626f98fa8c43d3f92a1222c974789712f0940e8a4750f40c96c4de2e9)
(k 7 11 0x1e28b12f13087a2de2e91d28fa8c7b8474ea6d2948540c898f92963af1458e92262e43aa3d63250a5788a55c92b47bdd2ead14a1e23ddf32744c3991f0936889a5c2164e89be55a2223de0224b1174c9c3a511294e71308f9392f0996878cfd0f46c39a067923680c84116f187c4c8fa8e3ab5))))
(br 82
(br 69
(br 137
(k 5 6 0xd6c73dc408a98d86b789fc3e4f10ff058dc7c96a6a3c6430f)
(br 157
(k 7 11 0x4148924a808406674525af1839ac83858c24e91039ec166e16f4ae06e920683c243f91b4ce3281c164a41d0314d8fbde028f1ee2c4e94160e11e495053fc0e6e831d247c8f91f7ba068f46e9a20282c7e420e7050a6dbe4a82c0e6ea7)
(k 7 12 0x832128ea368f13347c1c328e9415e31f0ca6388d98f1d47cac2028f8f8b14149bc760e2c4e94754f6313e1d24660a20a74dbd7b094751e53458cb5054760e4850b0a74f8c747c76563152520a87c763e7324a8790f8c92588a1629c9290b8ca3e124cc20c74a9c8f99d14c723e53bc63b4f)))
(br 81
(k 6 9 0x1058dc7c85c4c4748a908c7a79094b4f14cd3f8381de5a8e9943dd3f4091d78ba49f8a4c6e4e46cfa21572bd8f9ac8183fcc6361fc788e693a7e1642c9fcee0e1fe2683)
(k 7 13 0x246f743c87c4c425051053fcde4e44e1e415137b84796274a7e7bc951d24a9bc16073b266242316270125b11183059383fc9cb927f45818a29731928a5cc15ef2b09ba7c414be1d3374fb0424ae927f059b9fe4e27e1e2c4e947414d84c666f05818f14942e657057bc2c2c5059b858c4505959272a43bc3e271b)))
(br 92
(k 6 8 0xc112e60a0e93162245ee2c58e25684ac52e1ee8525d2631c89a5e3aad1054b88fa5c9288fccd3f82c1d46bd)
(br 72
(k 7 11 0x1ee46e26f920e46c78a2e2618e8322dd31d1ee46c56a2e2644c8351af47b8c717af18989ac4c858c131e1f1d74b142f883a268b3b88b53889be487c1c50b050641c29c834098e40d1b39b0426507270c141917136288f24e831278fa8d7b05)
(k 7 10 0x11b12e1f34551af4888a5a8d0f46e3ab510f31c930d67f4cb1463a1e8da0e46df305060cddd20faf9306265684ba3b0720e45a3c13f2d1471d8390141ce947835d2c40d1e41e1e8b46d4e735a88b25c9f102a301832741cdd3e20ac144d462048914344e8a52e6e44e3685539cd7b09))))))
(br 129
(br 77
(br 137
(k 7 12 0x10d46e8e538748f2972fcbc748479d8f131c414a14c50d219dc4c4e92e48ea5282c34ce3e48d22a75335052958e2fad9511f2989e494a768b53c3c49ab647539a893d4e44896b1d8d95b29d164151525c1d516b55892b2b70d12145bb5d22d482b144163674a1eed2b43894e1d505265271d3c895929446630d0e995bb5eeff)
(br 149
(br 102
(k 5 7 0x4cc3488a1ab9105435ee43498ae4cf2f18e2b85b1e5264150d465ee8f13f1e6161cd4f0f)
(br 123
(k 7 10 0x1054a4b905aca44b90a5aaf5052fc344149fc3572436632f10b76a0a2e47688d2e61b3197a3c2643a90b29485da12ebd262ed17242838cfd6b292b6264bd4298a1d4bd5ad361a4fd2127e8cd0c52c6c0db215a87d2458a52d360aff)
(k 7 10 0x2d47331c638e624d6b1b23a5c9fe6712f8e9fe8b08f21b3f9382b4b594c5497bb6621543152685ab6670ed85a2dfee908d769153fd5a51482bfd4a3b43b68a7fa94ad4b8434752dcfc3e8ea3fce71b10d9890d7fa2d6ab1143435724348ac2c7f9114761aa75690d1cc988758ea3c888a756e0a29e3aff5a892be4478a77fc149790b4051e42ca77fc758a1268f2b698b1c98ae44350a82bfdda79)))
(br 155
(k 7 13 0x2954722a7ca4411e4c65f0da384c61a8aa6431c8f92a2b1122aed3e55a1f2b53160279098ce54a23d250ff3a83ac662b0d568a3c356ab107caf480a94dea30750bec725e67a384bd330d0ac8ce6f36c952229423d3223d4b250979d65288c355acd)
(br 161
(br 71
(k 7 11 0x1ee52b34399ef050914769a31c5b16a97ad9051e482a5c42cc5730d0b525e3a87962294b56685b42c10c5bad8b549a171d13185c3cf2334bd4e41e47517a6d0da7ba6ab5ef250c5a69f2484a6c942f64a86cbdef01)
(k 7 10 0x5ca1a435622b72724b31748674fd9a48476a1a82c9d2512544a7e7cc749284cc761b313cc3c3dd1d828ad9b4970a7aa87525298a1672f710f5aac498a1e1729356d0b29e3a7986876a1a56e0b2720b190ed4896a4bca5d2ff))
(k 6 8 0x4351949492a2a8690d8ccc51d1ee8298a1e4f72733f8692374bfc3164a2c4cd9883364a5b868cd3fc4a4bd78cc5d30f)))))
(br 69
(br 137
(k 7 11 0xfa7498b291157498a52cdc8ac3416b293e9d24561a771373e83e9fce20a27f12249cdc713b91d414a514aad21a76a0a38831a0a653fa454f2f03f9f6522a48e9d262a96424347d38c3ca290d42a0a4347d8a92127737528474cd3b62aa91da66a6416a7d7c89b9f62aad26e1331d90a94ee10abd334a51054756a6694a592b482a454eff)
(br 131
(k 7 12 0x18a5694e7917aa323a2457a2768f17a9156c245e897cdce9264bd8a9631cdda25f158492128e3a4dcf128c1f62a76ac4535378aba676a5094cfc7f25252a3ec614e8f3985393c389bc2a63a4894e194f1435067f07fafa3e76cd)
(br 83
(k 7 13 0x18a9117a43ce625f2b1011d37f47a5f379da943990d115294699b8ed1ec89454a5ab8ad56ede8f2573f15a95cbe76cd082a9414b4d2c9d2cd8c883474cd2461a1da8290d4659a9111952ab66e222cd0852967a4a51aed0d2669230d054b34a52c88d48c1656ff)
(br 149
(k 7 10 0xf7a2a6ea533458825cfa98bb4266167bc350a22497828ed4148ca0ae94454aff25e8296310192a0a1f5018aa8b3b5284bcff630b13f9ef3b668ad0a53e4ff370f74b9f24454a83132334b5549c5fe8f)
(k 7 11 0x42485b348499a112cd236929d2a59d9fc5690552866a6466ab61a28aaab34ed41490a2276a0aa574bfc39841c5482915414bb1915b25243019d83ea03152f441c1417a58cee2a7c94aad84820b1952a2b631063a95224492a0d4a56ced9a29452a0c8aa3291232334b1163198aab5fe8f)))))
(br 81
(k 7 12 0xbd4154a7f093c154a22b3f66c2c22484a94ff3b0b90898e922cd9da9c3f88d9fce602a4516691b52a0ca79f9bc5c94e47602172bd33484a36a5419fe77072523d8ed436361663a14e7b0a58e92253c6e5f13)
(br 127
(br 149
(k 7 9 0xc18994eb522229e3ac5062cfe2246d11475f2cd0853150620ca73c8b129e7e27e4fd6b2916b4d7bc34668ad15b2907699a28516272918298c8457d1a3cc350a434a0d145361a7499b553abb40f31146eb622444a0ca7a68b10fa86a14a79f88e9728f17248a9d8305)
(k 7 11 0x85c3409fca59a8319b153b617372528eab647486a44b6335058da9c2669cc74ea828673047194894ab40eab5414c560c76964544a62aad4e46695a51541334ad8a95f62890ca56a252a0c54c182c763713))
(br 71
(k 6 10 0x101a19cc12529e3a80d0ce6b510a5aab4429da82ae43d839a4f438d8a58f9429057b97c41489a692f988738ad8c7cc9e56cd)
(k 7 10 0x15b1b3bc4c16d229fa9c3e97216b092e42d6628a91d23aed0fb15afc4cee2b5132264ad2744e0a912e49fa2a95b35067f105959058e8ad15b078487bbb49594f055c88ac6c56c24958852627f18a82a2a918dcbe2607b2467ea727e1ee854fd4f2b042cac8a88d2d6631b97c4d9a5f))))))
(br 133
(br 77
(br 118
(br 138
(k 5 10 0x879253a64f5319b3718e1627499b5387cac57a3687ac68323663866cdd5e9328c22d5f13)
(k 7 11 0x8d99caf22cc70c78fa8c1ee93c957a1fe733c4579223cc9cea4ad1f3fd0a415252427566882946b9242ff23292a56cd3dd343a51a5697a19b4d2b4e919a445ef553a88d9ee3dc99284e6752f42a91b31cdacd928c70993ca26639472724b1b0832653e20d137fbdd0b311ee87892c3c54ce71b0ff95bdd0a21e7fa0d134584adee8299a736388ec7d46a5))
(br 130
(k 7 11 0x19ca31e266a2c3dc66abd3e47d162c658d5f270cd5cbde563dc4869e95abc2bd9a8fb1cf74d1d21732b46526518f728caf17a8e9726121457bc48c91b339464ad1957b36873f0cd8c894cadd289c543a63e958c746e3213e87a144fa1e8b41839a7c4fbdc39c3e8689880c7d46a5)
(br 123
(k 7 11 0x3a42344291affa6c647fc4c4a6263c453de27514344ceb298cb3495866d0e323fe26bd256316272d111629294455a31cb918e74ced291d2996684fc257b251169f8939581d58eaf2629f4fc9c90a39bfe860af3acd4bd1397fcc6270d)
(br 120
(k 7 11 0x1153148098a5292350d7b2111d0752963aff638b5314bd57c4c47d4a5ea8c4c4a55e8ad8a8bd868899d4bd2963ae911d43e860bd968a38ed6e3e2946395f1d8993f06391691dc63a752644fcf62faf61a29ac523a15eb92466a7511b4fd0f42af49a937a6a9632cd)
(k 6 8 0x2bdd2bd2428988b18aaf74c746395e1e4b13a64f0d2422b50d5895717b5314ac789c544c96a22cc75288b2bd7a17a5a98aaf18a52b1e262147b2d4474bd8fa954701)))))
(br 81
(br 65
(k 7 9 0x8b8aa0ecd2946694a839fc5e8cd2960a065b1b34b914a29eb1dc59a6f83cfc66878b34ed5344dd17055285ccfc0c123cdd0740a2d7aaf0c12e57a4159a2f43e9d3055285297ab90812e67ecd17a52abe0e9f)
(k 7 10 0x19a4cd633e83ec1444a95729f17a5287d1c59a19b055ccfc898a52e45e96a5292566c1d3e21a295e25c9052958f1f0af8dc1e3a11a82ad48e8c782a945caf6026b23a668a52c6cd4f81227166cfe9e109288cd4489f529cc6696a1da80a64789254b5dabd0a6d6ec70552c9e3e1232720a5e8ed2f50552c7e2677))
(br 130
(k 6 11 0x10711b83a341827f41c9c3066f09095a3485a6a7e07347a35821fe0eb9256cd18245c4c9f8549721b562cd9585acad1e0c762b0626171a596b1d13f3aae60eaf)
(br 76
(k 6 7 0x911138abfc92a2aaf22646cc77fb143a64e8988520e89c55fe2b4899d55eed0f79588aabc8abfe26cd)
(k 7 11 0x7f95eb515ead0ff5a87331d8a8d2c458a56cd10a3fcaf56bb41ef118688dc1d1315ae98e898bdc7fba43ddfe57c4dda2bc579ef2b1157f91d3b42fcd51557c4d9a4945cc1c304af62c847fba42e61af71213a5fe5cbb42e55e2bcb995b369a7515e455622bdd2262832e42fc4c2be27257b874bfc7fc4c8992b47abd6a44c8d98eff0ad74abd8a3c5332bc4cd5e7bcac20cad22a7557c4d9b29)))))
(br 137
(br 77
(br 135
(br 144
(k 6 11 0x29ce6b50bd264e663b1463a95151159488b4a51a07963916c54c88b528959ccaf0c23ea5c7f9e28b5e94c7f91d788f13a5314557a22cc7529a41cc8b4ed4a4557b191fe78a2aed)
(br 56
(k 7 12 0x1170d1e31d0f192bb4959170523a234b11d61a4d59a4a56a12978c95da23ecd18e95d6e0a970f18699a40486bc57a23aff17a8ebc56b230cd2d4d68f929404f13b61a74c544a4bd86842ab4cd9a83cc35398a886cbe0af9)
(br 34
(k 7 10 0x15b454455321bc735ebe44d5f24750522a82af48abb5fe4d539296abcf49ca6b5363e1a6321a7f9055c8ff414f91f2ed399dc3e61a7f87cabc5c9fe3b4f9868b94360a67ad9313150d539354949aa4aed26b0d7bcac4e4e96294a9d90123a8abe5323e60ac7)
(k 7 13 0x9aa1a76a146286354d9a1da4ca0b0d1da82bc4b94291b22a1d24298eb7055a99c41475669151d57a4e4e96287f98c755aabc3de1a3e4ed2f6a6970f9133056691d234f94149962b1c7c8f962a5a3e66a10274bc62a214a5455da4a47cc6c63d6c4b53d19a42cd6364a5d31f82874ca420a3b66acd26a857cc6cb913d15a6290a5a99caf318eef109abe59a3c494932f9628e982b1c5f63))))
(br 87
(br 86
(k 6 9 0x1e2751e3630ff3c4ea76da4869fe445ee23a750ea62af5e3231fe7b8edb18f19bcc44a4ea3fd323c57a76c5428a5218e459296a236639f43cc349ba862a1f4289e58af9)
(k 7 12 0x4cc54117154c9315c9d4828894c50d3a9154153909c945f23e51582cac8a90d7b9d5623e5051d532cd23a889f23dcf13a88acae0a4a51d22b05488ff3dcf941542c5066a1a94be449df28ac16561fe789a63a3e6021f4829e2cd474a9929939013de230d3aad44062a7c92b404d618b054044364e24428a0a5a9f636f9a391d1e2f922a0ea6b9cbfc869ff01ad90d27292a5c9ca4b2320248be5eebd))
(br 127
(k 6 9 0x20a55c3a9328b8a8a590b1c95aae45452c85163b4ad1271d22b393390523a56c558f1b07ca2280a4335629354a5314052b26a3a97b39868a58a574caddaf7)
(br 143
(k 7 11 0x914760a9720a7c8455230519a56925454cd43672f933c6c0c6918280f2634bab446e6a828ad2f64a917c9054e51180c9c4d43aa6a3e57a434f162ce45ec04c64e50145bdc23446b14a519a9105f9194aad7b8c53351d2444d52548935496828aab5f212e52a2aad0ea4cb16024049111b23522f94544963a80a960ac7)
(k 7 10 0x1053b49cbe50122a435f32b25c3e5292d30d95bdc1330d3160221a62a65f2252f90ea9da95ee122c5234a582b1c4054651c95a5c52a8e4e1f25c8f99489786cac90a2dee6f08ac360217d530bd43602a3938a31e2257158284997df2678d98f2f)))))
(br 128
(k 7 12 0x8b0f145c7490830643578ecec474fa5786b52ad41168124f0d3e83ea2d1a0f13d9dcc70c73ea2d4b0507bbc50d1f4af14ab923f2121a579c4d6244850a5969ee57bc4909239692d8a9ef0d3d83ecdcf143516bd)
(br 142
(k 7 12 0x334bd2968d88957ad44dcb9a5a370715e18e6b2842d652639f62a06722d6acd06722cd6a514b35abde22f4a53347d106af0831f4fe20d5f5f8dbe41832d45438d2d3335866a9c668fa6b3194b2667b3b8529ad8e41c869e2711d283cdd1607d7ccbc83abe3705)
(k 6 9 0x3ea2d5f0a5459fc414b166878a2d4a2957aaf16a12957c1c9488a99d32f9668789f2af5ece411b97a3ef96687b1e28b1176376846e5e8f9dd7a31c8fa1a8b0f645d8e0a91))))
(br 131
(k 7 9 0x14a66cfc1da5062b31529fc19aa79f8a78fa443785eae4a53fc745299a5c8a53345299a6b9d84556a3b14a8301f677494954a6b39a7ca48e2929252475b8e90520aa520a5890552b34408f152af506af)
(k 7 10 0x22b092bd7a2bd9af91279f87d4353e2955f0520a335554e47ca0a911e2829f31d868bd29457c144fcde2247d334bd57be66e9b2125c8b51370d8e92210d829f33f66a9c7b8a5335f2335090bd294cd7c844b34a52e60b27082d252552892d559a5c9ad3e3e5090bd09a92a964f05212335f23e47b2260a9b1da2c6f966a9d231f))))))
(br 99
(br 125
(br 81
(br 82
(k 7 11 0x2bc57c4c4e4c12a65a911123e89a2168cb052a9f1830114d8c9132548f4d93722e9544e16ad08d6090b4460223457a4f1b4453e42d2723293d3c3e92735a7c4ee428d8afc84a7c66664ce4e8f79c145c92211942c8c9f3179cd249520a8cae53e44485c549fa2e21d7293a771956bb44491e579394887711154a3de621c9b22b0b2264ac655acd)
(k 7 10 0x93be493a264450943ac4578f958857a4ef913584a268d2264550e5cac55b0d18209a1846b2eb053e3e44ed0648b051b051124b95a455056093627c831069d2b4955784bab449cad9a91b4452a82a7d72ed1068c9da8288388841a731522a3ce0a4acfc48c7caf4c8650a2851f3051114e4e254c5424ef942838a5cf99a87d10e718aab424ef982bcd62cd))
(br 77
(br 86
(k 7 12 0x1150ea1067548ca21d2518ac4441bb43cbe4215152268a9d62211b89c55f24ac51647114644aa8b1b15f1576b3c28acd8887b99a831fe93c04579fe67c4e1a48ccf1d467a55da44495222cd0cf41ba42be467fc4e2a992227c8831eeb944e1a1ff23236f9236cf76a344a911465096688497280bdc9533646334669117691b8a9fe0618b3d23e679ff354b445a5a8dc5626a5)
(k 7 11 0x76a0ab9172a51da3b5055285299f055ca1448c957699a3350d14b0520a4a92366bb55299076a544a8eacd4c8ed11352c144154a629da8714a3b532950711d43fa0d32cd54847a34294974fd1b0514a40cea48d0b46d033dbb43d92b47b35731101d622cd4c91527ccf8290512796c549f33dda093a55da9f1da66a655ee9))
(br 69
(br 86
(k 7 11 0x10152abc4c9350d72d52c4c9187cce51b89c348c9195789a8a58cc6dfeed0ed0e228c450e748952bd3221cff588c542c4ac8d4a0ff85a64314b2a6b0b9ca36a589c5425ac58885d22688c2e2a12d88a373507f3feae8d91f15589131138a91388b148492344e2b0b24689c654acd)
(k 7 11 0x9092179c1448e9a12a809cd13266f382c643e92a899da23c8cbcc399e70944e0b0b1578aa0a7987f0679ca371f89b1444d194451b2225343ec2d83155288ca949520dda23c996681578aced134154ac13a58aaf12a19a83ab9093351e454898ed7fa1423c9941b363610646c147fbb5d211b09232a507f82b35e6b1))
(br 65
(br 87
(k 6 8 0x2a476a744eb14255da4450562ba48d9da20b3d4b58ac11151d6221d4c1768c57cab47c9118a825662ed1db1574ac44144abb5d23b5824e48cbb4254759ac555acf)
(br 86
(k 6 9 0xf3669327f1154cbfc12aed5ca12cf03aac458c56122c47b962ed5c91145486a32889277ca2ab166a3c8a933425150f9768b18ac6dfe2c4750f28ca4e8d8cf7bbb5729f)
(k 7 11 0x8d33460bb407b4ac4488b05da46cf30939752a1fd1ac182a7c1e682c459a46c76a0ae91da444f382ae53e44c8aa1a768e946e0aff115768f38283aa5e22cd4caa42e51b8688f07f23e12e90fa36c6c84bcc8d828993a44aae5da3cc889094452e4451b7c91b8aa3d9ab1)))
(k 5 8 0x4844ac254a29442d4a7d11e54a35730504b51b12da7cce2282aa51ecd)))))
(br 77
(br 137
(br 86
(br 82
(k 6 10 0xf9404f12c678a5c809e251284284ff3b0a11d5163e4f13dc92a3a8aa84fe992229aa5a7889dc0c1b4d63e85550bc63a55c78d064a25a591444e52f33a862a871eecf)
(k 7 10 0x4449aa2af9092bde222832528335455f27523a9aa22435fe0758ebc486a3a7bbfe463c48e83ca1e1aff4b84ed223dd1b7fcd40d72f46cf21e5fec57c8f967a348690d7f903216f78891d2547b9ff451112fb15259191121b01678c5495f225a57c8c28bfe2a99))
(k 6 9 0x2549d041a05d24eb3c3e90520a7c99c7ca0a889d59a99222829057499e222446461ff1b8ab148aa0acd4caa482946b91058d88ea2b1f33d4633478a032d2371504797a370508e6291b3ec7532a5))
(br 129
(br 86
(br 82
(k 6 8 0x51c7428b348ec04809154a8851fd9a3b5ef2b0ea4c9412648ca8259439094b833a1d424bd1b3dca325)
(k 7 11 0x111246424f77f8b988c348890e4bcada4745314f251c7486a562a2439470d3a6467c89e9ee74a3c5c92b2f216ff98bb43363a8a8e94bc4351574a5e92c3e462630d28a43c74859373fb343fc6c66bde22475152444ae3a0bf45256624348f10bbfcc64a790f112a929e6627f768ed474e90f27bc35fe99))
(k 7 10 0x19b053b46292a66c448287541466945dae90e94158a10a3ac34e97690520aed1313ac4488c3491a1a28275888518aba59a9911d21ecd88828c6c66c46561471d80a944e99a429313349d47898bb50504291ecd98c451a2344950e8f28c09d4393b7ba3ca392bb48da2292c154ab9))
(br 133
(br 86
(k 7 11 0xcd0cd889fe0f3113b4768793362299234f612588bdd9e214953354b4310d7f9e23b4f13fc78c7e961da789fe8fd2cf24543c662ed4a898bb484c95ee264a566c8c8aa3a1db1f33d1a0a243a3c34b3d4aa3)
(k 7 11 0x10566847a635348c7b92a66d0dda991055283abdc7ba95dab90ed3353241424e0a855c8ed415531b13a3dd8a1da9966895a86cd4a88ec049bbb4f71da951dacd5490d0f6ed0f6cd5cc4420b015281e282ae63a24b1d80a963e2959e2655ea3))
(k 4 6 0x23ef941457a642b63ea523a3dc8abe55acf))))
(br 121
(br 137
(k 7 12 0x1630f1274b55acf0c533552588cd2a50b11b979ad4a0469ae0aa567a4c50843d1a3fa166b21ea18287f17d0f62842a94294fecd588c52c47885f62a341e26b46a163f90f53c669e25f62a955a8b14a0a5829f31b20a20a8d49d4a6b9785894a569ad9ea3)
(br 149
(k 7 10 0xad2222360ab90a92c6428e83daa60a11aa925c5ccc622cd066d463a4761607f314d690c76022431d0a9969371ed1acd8892d3dc7ba5b4f237272367b9ec8b82a9456a0a24f112c51d0c146c15720a7a4d530508d4f8c50fe9f5687f2344bc9d620f68f034cccf69f54c459a83)
(k 7 12 0xb90cf51867c25d31d08eba51a589525cc14c509f848b145874a7e36cd08d5897224458ae47c81a64ea367c755a629090db11224f96690146493c6c49e0a4163b0b0476124244382c66768d884c651d08ccee0a4ee3b5b85a8c8da7680905476162b63262a2d4a1ac2a50f0b2023c519235727b11d1f3099d9112944d4752950f0114a444a543c94f6ad23a111439ed5a24a809ed4ac5162528a53db36868f)))
(br 81
(br 137
(k 7 10 0x15a8d35a5c9c95256c5435a944163219a52be5058d8b12b49d90182a94d72f152468f91157cab5622a482c2c4151a416166b52c7c4e91d20d9a5688e95b3b4154aaf21a2355a2542263aa511a42c8d52ab4d6cf)
(br 143
(k 7 10 0x1093345c99a5288a99a9f1f2ad35cec334a52646b0d691828a50d69111a52ab5f32716223af123a93bb505528235dac120acf1258287321d3b24b277681ce82b925a93c063aa54784760ac120b0933449dda82962b90c149c183398ecedda495274760a4744b60b2780a94d70b)
(k 7 11 0xb93353e3e50557c6c53c6694b2735856ac456a948e8f9304cf769250d71d52d0e7640c33e4ef919a16349d3f1952c140cf93bb606849f227c8d24ef933e1b438d86088ec059ead08d60c149ca0a8e856c0d05929274149287d60c7602a521a2e456b05da21c9d8874ee4aed0ed92839b3e031d52d0e168f)))
(br 129
(k 7 11 0xd2ff33476a0a66ac467982b995a0c33e56358a922a82ac4a533e3620c294cf8daa5324148aac5d220a62a95831311d11582cad9a256cd5881cc878ec9405162b063b01035a0b1d609054751149420ac52363ac125882c6c4a8c59084aa4a7382b064f2b5280972b256ed4eb3c49e4ac108d95888cadda33c8719e3060b2b8ea95728f)
(k 7 10 0x13218a82abd83131094743dc93c15832b2122570593a3b2518284893b063b01528ed4149d224469dac110e4747bcadda256c112d3990b2582a95723dd0514a629db394750107576a0214a62d65218ed0c909e27b893a9436a3ac182cad5e8f))))))
(br 103
(br 77
(br 94
(br 121
(br 130
(k 7 11 0x7ba8c2e61e7b8389251c6b21c4fb378d9cc848b987895ae5ee44d2b4dd3d1447d8da149fa1e44e127ba5c8d8912963af10b64acfe4ad2e13e7f3887ba049f02fbde561cd3ea54293711f4dcaa4de135326e8fcfd4727)
(br 154
(k 7 10 0x511ee4bc6408546baece3ae63132364bbec44d1f5192715542bdca39b8a33dd1e10942bac975cc0444dee23c49ea6818488b2269389530a8c899cc8991384a1636e9242519197b88ea2ca374838c7e1e10b2710aeb09fc7dd693a54a33de02f1)
(k 7 9 0x425273c4206027c90b78a5449d32265021ee51c9d1e2b4a3848a32651f1277b91f51c2de2a50749d6464051310f78ba480a26a352c7439a365653a3dd1b85889c6caca4e8ea761e2751b7c9271025cbacf78090f23228bdc7b8a2eb25b312364de4e8f11e4082c903194b53a8dba61325)))
(br 81
(k 7 11 0x92c2448d0648d5b0d09ac364e4dca1bc50d9193f10b0d116f18fc047ca0a23e92c152210a47e2af94255b1b2724152548886bdd5a4d478a963a0ba9566a2ea810c32d52ce4426a645c96030b1392b44e5024161b01a9807382be6369c94347c7bd9e4a9108d86ab449d2d45539409154148586c04c713)
(br 116
(k 7 12 0x13504690a4aa7e6a47d4a7324e22c7f2bde28308b9aa3a7bc8c3f9ee1073557d0c8ca0a8d88384bec4e882c3ce621e8dc14fe24e4361f0521f094b84487140840c3d2741c155e4d50d0505593bc6d2992a1b0f252869474d6372b23625c8586ab5ef13)
(k 7 13 0x1013c50d91894a1b0f3acaf899011ef0d44c7bc2e4a9928641482a945cbece6434768fb91a7c914c886ce52b25450cb986bdd05135468a1c3e0b1342c6c435ee2148ca1a8aa1248dee9724641abdf618d23091c7e0226b2384ae4a1a4625d0e588977bc35d61f676abca1bdc21e57cd414a978f9f72d80875cd525849437bae47b8fe1ee8d4b52e57c34578fe456722be1a21a777bc6e26ad))))
(br 92
(k 7 11 0xf71daeb14a0399d61af776839a948d8281d50f46c150b1b08d92b759ee75869138287503cbaceafb1ee1ee7575a3ddb11025d4a85474256f74290f4ba360af30eb9f8f344c4b90b674fdee1d67ba944bac61208575cfcaf286f71d67b9433f9531eef34ba96020a54bbce3a24e87c4c8dbec4b95925cf244e2258bac5887da3685d5e22f786892c450d12295c4c8883aa332b7b93525430952758dbeddaad)
(k 7 13 0x89c6dd2fb0ea929137491351c344691b0e684c2c1cd0d9395e8d8af95a1f13749135192712740a348d893a04735192747a95e7051462752e3cd134adee1e67f28c79a5e12425130ff1b7c83e6371311e971137ca8e2a3ac3eca1bad064947526b15899fc28735445237590f3acf789a5c38a4a8aa8e1aad)))
(br 117
(br 94
(br 81
(k 7 11 0x7cc7486c043e6a6b3bcc2361aad10d4064e15b0d4051a4951515b0d1e3013890143486a5a4abc6171f1177ca124d49fc9c14b1d496cf0b80885ce485c961a40d393cc80a7259de64e61b512864e4f39b8f393be4276ce2752d86c96268308144d1f8085150a78c348f8869027893c40cfe47012424064a8ec0e86226f942478c0456c351aa7)
(k 7 10 0x2348f8b927626f32028480f3433fa0e1aad21a789e650cf31326090b405e673202868ad3064612178c05e66b8f8a1b04215153183892a7739c6df69f13a1da99359157d8a192f0d089cd60284ae4c141abc80878c05e62bc3c61e81a0286a0c4750f7c843ddb2581a1a3060273a1886a14ad20284a3a4242a973019abcd1aa7))
(br 90
(br 81
(k 7 11 0x1f246ab4f312d4091186c043891b1d04098e4e4250d4051a23b0111a58a2240c34e223b294348ebc6171f11d888b144427ce2818693542c92a5b110ba52a1681c76024742363b0d2164364e8a9278ec066e4448ec047989aa04a580a3a651257c881296034124e54c563e8f202212f310d40c066a8e90d08722cd31d5490940456c349c8ad4390d34c751aa7)
(br 73
(k 6 10 0x40582569e7130f721ab9958c11f22e51b3aab4f38988f2b5f735182569f644e1244e0211f0311f0144e3a214ad86a348d9138e87bc461aa9)
(br 69
(k 5 7 0x11aa70a754a17110c64344fc455285a3c85b042a50b4788fa028d2a54ef3)
(br 61
(k 7 10 0x35c7c22271234d7130b99a85ccd622fb038a5c9d89abc12a5d0813c5e66b8f8f9237350631c687117da7c3e44966a85c46663dc1d45d889ce864048fa5711798954ba3c04ec0cbb2588a3a1093cd3a86a066a12a2ec45522124051340e3a7cab44ad138ebcd1aa7)
(k 6 11 0x10160895798c17da7c27e3660884cd4b14451d2a5e6a7084a1a9f404f3468475827992742d4388a7cf224f01434fb14a889831f29d0e4048d4a90913ef91434fc3450d3f113cd628f)))))
(br 96
(k 7 11 0x80c4c4050653cdc89c6c4194e9d13747e1228e028f0d68f90b479358492727427d0646526b98891b444899138dcd423d27277c913274217354250649869234a551a068f8eab42b4af28e2611e53cac51c7c4d53a4d55e20d4653c4df207b53d0c479721ed4f2b14e51c4e0615f4314a4fa35f6ed)
(br 92
(k 7 9 0x2127f13e4792e50c9512f1313ef7419130d647c652749c4444cb18d89327cb11134991e758888d92e53c4c44cf644c89bdd27110a19fcea42ac55b0d0958c8752555225efb0951e623032328694388bdd1e127134343f9134ec940ea4aaa6224cc49cbd138cbec21821c6454a271149bdd5aed)
(k 6 9 0x2641f71b4e4e641a3c89a8c40cfb42d1e46c8fa3d46ad11e4188f0654b68eaa87d95a0e2223c1a50b4329ca191134a5c4551e89840e8665455062068753a8d5b0d)))))
(br 81
(br 137
(br 53
(k 7 11 0x79af48ca948d3dc529623cd1d5a8f35e89146d2c93a5a1f496927849eebd8088aad48a9eebd9c8c108d8087d79ad44150979af68a8111a5888d7683ebcc46c756a4757a15f4b1c4939ef0b56ca4046d155a9caf480a728ead4fa202b52b55f0d16a5e8a52f4b58e8b103ec16a6b52a6bd798851fc52a343e51a5b15e489c55b1b)
(k 7 11 0x23b0342c40e3b1b20e235f23b5ee4545691b0d0f2496124353abd1da92a2ac18184692b29274212812766628aa8c144ec648d81af4f623aa545446c142054a8bac44144f999054352593af6168322e13a76a1b030b52f4e63b5034ed2cb610f4b45c404ad43c0c388c6af3d856abc49a4636a7))
(br 87
(k 6 9 0x17a56c347ca0a4895b3711d82d0d1921a76a3a5690d3b5050e31da1874af4ed41633071054754a3a4475d292c157a435154c48da1b1d105103153c54a274815ea0e0f0b)
(br 82
(br 131
(k 6 8 0x234d74b23b3b08d359164951517a5ad14f19dc0c92a2a76a122a63a0a98aa7c469531d0d6ad9dc6c2548378a4a52d1b8a88340525107159d9370d647c6e3b0b)
(k 7 11 0x24e49e133b20a13d574fc4152574c9d7a4e4999ee734549891541525475d32760c2c4964e8e83fa33254767641481c96364752524a96a3b0185884a228cbdc42677271278491d49e0b1b23296a2a3cd27828bd4e45a97af31eead92845c8b34af4c18e896c744951dabc245e9832780c2e6e8f1098d84aa024064b2785827e131b27e3cd0120b61939254163649cb578c2cd71f))
(br 132
(k 7 11 0x11f2747993ab10d27c88f46847c548188f85a1d62ad1274f8738584f9cc80c2c93bcd1f47811f1da591d81a360e3cc8d53ad44061607d81c660e1279bbcc39a4a23a799ccac87d4fc9e6f1b24a49439cd6030b4789ac9c4d5e655e4a74c2c13ba2c660707418206068dc6480a354ebd)
(k 7 10 0x46c14ed20a8311b76a3c829e64161641892c0c4163e4166e3e5034164b1b20b0b47af410647c151a11a236168f11f1b5688dc1d0b0ed48c0d3a41d23078a3e6b0b1e28390541d0326b0b4190346c49637470f185cd51e915e88181f60238a7d0385a3c9d91681a9d6b1d)))))
(br 121
(br 94
(k 6 10 0x10524f010f719105529055ccac5cc7c0c7351731984bec5c9071323a8288f26a4189accd1b7d9ce1248c3992f355c8789ac85a3c42d0599a1e217374ae4e8352a7c2049d8c88b5288c9cc3da5d72a7)
(br 90
(k 7 11 0x11f41c81a9c1f52f130fb4b94f091f6878819742a4bb1d0bb055382033546a271d15246c152eb910723c9a95252a9e3a202a711b0725a4bbee128b02dc165624f1106946d1a4ae4f055c83fa4f2b4050323681a9c46953078e83fc6c46a9d0701ce3705468971ce6afb8486b257270d6f70f93e87d95c6e2693)
(k 7 11 0x42ca7236930ee47aa497045d151b3982350b74a0ca74e844c6b49a3572c1049c6c49d06812364592a4194e7352840c244b8fb45a956227c970e64292e2362365d8eaa526a514e4b8398fb549d4398a7488a74297d268d5cc141fd4a127033dc1c622975c8a707540d3a9313a9720649449a34a54bae63aad)))
(br 125
(br 87
(k 7 11 0x42ca91c4530e91c53e809cc4c90b60c8c295820eab9568950ed60ae40eb0d3b4c28aab4fe388ed095226a29d5daad54a4c76882c2c718383f974714142049d8c8e2bd7484b9943a97a465dab95690b0e62f5031521620499a5a73528529cca2a12815ec1496a428abb58283)
(br 73
(k 7 10 0x22b1310546841a27058ca944d62a2353520e1ce369f2b5018489c8f780c4482a7280b04468a943ab626b5099cd42eaa6224d43dceb111352a622b52364a60610a464a93ac45eead868b50fea508586aa43a8214bf1b8388c97c2fd3d1360a360a274a91cc388fe294951d553111058d8a981c1c82b0425298c0d0e223032224ce32f7a7894c0c19c7fa1bdd1b89ab5dab9)
(k 6 11 0x76a95822b4c15cbdc568ad8494a3b4a56097a26b0d3b4c120a76c45729717a769194d50b8a9013b460c567642d0510607d8aa364eba53eb1047c448ac6d074fad441ce911f1b4faf6128b)))
(br 129
(br 73
(br 92
(br 118
(k 6 9 0xad274568fe4ec94a71824bc328a9a0c44a8c6d2556c4c4944e8f31da584c63a92c4e37070478be9d388ad3042fa751a13b0713a93a3cfe17ca711182a3d532b)
(k 7 10 0x2569d1192567f286aa9c622ad25e8994b44cea2743f9d64a2b52720e6095a8d1138daa56a11f4b15a60cac83a271b52c743a96a1d484ad55a11a8508d56ad652214257553aa749387554ad6230d1195391b11ac1898868a78da14529528f08f46b065705))
(k 5 8 0x11e3b51d4eab444dda82a9483a1202ec751a4ad0154a3d4a2368511ac111a43ab626b5))
(k 3 4 0x548bd30632a7))
(k 0 0 0x0)))))))
(br 125
(br 73
(br 98
(br 86
(k 6 8 0x2364d466d062a3fe02a50d23a91b454757f82966b3346e261d48983b4ad066925a4b4a27166c448b8a24d50d979274550e25335435158990d46c289c59af9)
(k 7 10 0x2966b4844cd0680c14274d74510d3aa2e80c4c4188d9fe8395b34075a2c44f921b0538c1c123298a88da7c4ce9a66cae2246c554cd28c8420d9b190e68dc554a20c93a7c3ea460ae91174a4fa3e48d8a3114a67a2264092b1122ea596819e6e8dc9c4ad0136bfe0ac1))
(br 102
(br 86
(k 6 11 0x45485a121fc478ca94389155fcd22e4a926a8a9c62e42c3291e6113a32aa4329c43296ab93a91522b4114a4a8e32d4c88c91c26a7541aa44668a9a8ff8a9c45ca6ca31113244c954d9154d4e2f9)
(k 7 10 0x14ae910e4caa60e2a32667e23c40ae4329c62e119455d28741826e2a86a64389174fd7227e9b4c91747c44eb390757c88cc560a435150eb054c87110554a0c2673f829333aae44560a454ea8f12a42cea99888994648dc449ac5452a0dd32b))
(br 90
(k 7 10 0x4449ca02a33a4c12b4183519595a80905304ea8f10123e22435154160e7495a4a41f6523ac55056091c4058244c82c05461f260a7d014a860c15721731740493aa220b277c915414eb2b4788a9d434be55a7f03abe5059585ccac9f2028f88894c550574828be48a9d55a9b)
(k 7 10 0x11955622569d483c143a8a29d622518828eb1b446aa07f5199413cf7479d6720fe6525475827a171930821e8b1115528ca43aeaa44ceb9ac65527556bb47ca8211e8d8957fd3632254959f6162168ba948b8a2f911e755685c9741753e80d2caac243a8939b436c051e0da8f41a960a455051138a921829d45c94a454fa22715569fddac1))))
(br 81
(br 79
(k 7 11 0x42c912048d903053b44b5020a1c2e5a811760a9512aad15a45c56cd483a22957690b49c839829582ae48d88ac8c56982558c837a550d0df0511b93c543d9d68acd4e222c869726b1724ea0e16bd20a7c87d21a5c9ae1614a7d20ab91152e902953f90d45486a2abd4148a9d63dc4493a0288a1a8a9072771582a04e2b5)
(br 128
(k 5 6 0x828859f49d5aa9452837cdd8252c868f947c9e5ebd)
(br 86
(k 5 9 0x23c8d91f15334254a58488dc9df213729465da06152c266a1da91d153586822e365723e2abd)
(k 7 10 0x41e0a2569a74b344ed278a91b0b234d348aa3285ba59aa507b3e483c151538882c9d196088da4e99c6493c2dd2bd1da0cb1510b8aa659a5a91722e47b34205da26a892168166a0d4b3912710b96a2f15216ed528f94649ac34185278b91705136478ae23e2e4650b1365745c548c91946d27829278682bcfc8ca168b8ad557a91))))
(br 65
(br 94
(k 7 12 0x466565d22a7c9c43348a99a5d858cd454e30710142493c36b24351b2328f9e9353b50912f0d22b1b89ab423647a4289c54218e3059384791340c545293340c163224ea53b515090a4ea5b0a130585b0424f19ad89ac65094848ccfc5bce64d59b1b0c5254a58ca122aaa582a27273581cd4b194d4711fe9a9194154ac59992112993c1455e42848892964e254a566cd616e9)
(br 88
(k 5 9 0x1d6aa102978a89782b34839da828528ea4ee2a4cd212872b82c1c3a875416571166a3ce9)
(br 82
(br 96
(k 6 9 0x5054d29b191d24091f0b11793874c5445dd27bce616ed14d4f6324852d10996c56161db4513f37137424ff1b93c140a3154b493a4296c143ed14e64b51525b054090525aa696636c5)
(k 7 10 0x29a82c6c5360a9ebfc3de2e43a747fa36ad1350a34d909274eca2cd63229a9d9cc818a87fccd2727b1b82ba456505548ff4ae228d9190eb1b1192ca6a1fe57114794d42d352169ac549a94d2cc6429a519090b8a94116451276698cd5488a323fc5923640cd4a32b7490912b479a55acd))
(k 6 8 0xed20b073a43dddaad12d40893ae5092e95a21690a0a7576b04a293a3e55a1cc81608a2c442e89a3ec15d2c5))))
(br 77
(k 7 11 0x31420a735aba43de46ad2a63365674ac4958953dc3fe025c92a7bc8c45c4d5a2164f9cd1374af49390139885cb52a829132275f42e2a0734149588cac88a1a44d238a923446567521a8a91388ab59a99)
(br 69
(br 137
(k 5 7 0x10d3342f53960a444c88598aa52f583011325ea5e1c63631454a64237158c92f62af4a6ad)
(k 7 12 0x1530ea3153e6b2221c636f72564f8e930425657072028fb1c2c4557a29456b347495a38af63220e11e36889d4ad5487b08115aff8aa0a4dcff7699b07115528a55a95a768735ea3e164449aaf4304e941ce61ce36a52227489f60a058b3306299a5ec1ce24c8bd22b0b09dc550152b158242cc52169521b0113271066c2c52b166e4be0242d2a4705e9c66a19aa52f6321c5016294d5b23))
(k 4 9 0x16b0d3b5150bd56cd47f464a915a2b57ac5))))))
(br 117
(br 98
(br 94
(k 6 8 0x115226f12025390d29d01a182ea72f1899ec2269786848c4de241c41de246e6b134587f9e33d41878c8cff21a1f47578c4c86bdd36ad)
(k 7 12 0x10d404c121a6090d1d60f290ad3060252c752049088745e964b83c743696a4a93a11595a563645c8aa2f2f0839ba1c8d93a78c4d5a45c4e4ae4e5031360be47891d7c841cd63214c7ba7a8321680a4e4a2025324c404ff3c50e7ba9c9ea0c10f4b78c4d5a44c4d54d4b51d47c05822867b15a3c4f713078cad1725915a9a4e0ea5))
(br 94
(br 77
(k 7 9 0x1014341ea1b251fe91a264951385c548a9154bd2af10ffa1850e032f9188da0c849e34317278c8d2a1fe5cc8dee3dc76ae48aa6b0d12a50d0b3a897c54989d5daf189ab4849f242cf98a9152d5e20f49ace4f14544e4fab58685ace49a96a8acbe02123394544a98484a1a80a064aa3)
(br 133
(k 6 9 0x1724e5e26b1728356883609254e445a4a8351c4c22e2618c529db1335878a948aa4aed518769e28ac4c309465cc848aac50707)
(k 7 14 0x21aa31e28324a436720b286ab49ca8de31320214a869da809acb98392b53880c4c869db07519250ff84ab4c114739419011470d1471321b0778841cdcff1478383296b075194520e7fce5070d202898a386a0ef138d0c1c51646cb912f0d89895a7aff43480a128690d89ae50614e18e27091ff016083fc34272f120cad8693750e02a721a84841d9c8b25e6380c4d4735)))
(br 90
(k 7 10 0x2c4498a313a38ab4d6538a3101408ea23a86a06560e23ac35626347cd4405466095a12988a8ca5a26931015190147626a522a86ac60e202811d4a5c1c8ea4a24aa380a94b147c2c3a844656754787d226755687d2227c8eaad4f9110eb0d28d629b)
(k 7 12 0x1472908f3ac4483a7cb125444cea10b839ee9da2e691d64a26c83937254fab444487c951e42d461d4958392521a83a26630ff1720e464a921af113e26755688328d620958c90b5364aad147074fbb44190b8d8a77f89c9ac8713785a8d1e23cf92362127bc648bc2d1ea507510e14546a5478937fc755a0c30721e89cd44e51e294a594725838b989c2ddac1))))
(br 133
(br 77
(k 7 12 0x3aad4cd13a4158a256755aa3c5a8ed416a641656e9226749ee7683c6628ac4cf7334eaad16a668475053eb14b5748f71ee3c59a750ea3c8f6ed56a7c455462571574ac41d61a255e282827c8ac3e4b5376a640b1415db539288aa4643c43ea65176c95322048b4949ca4b151019f9ed460f6a33dc869e2272f198a2b135688ea12832863fe574d03350283a1cfc7f91b76cc5d2bd)
(br 81
(br 71
(k 7 10 0x2b6b5304b108160af42f602a98bd17b5b459018ba94202b52b4ed20276af58211d9292580c5d4b4315a274b58e8ed25b0547480ad54a58896901a5892bb67278858a0e2b3b0c6528b176cc4194c64550222b1752c757b07)
(br 65
(k 7 12 0x20a951354955a7689582ae4828950fb0583b344141960b0766ac4455058d9151d3059b94d3b4aba9af120e87107aa89f206870566a943da2a274f15288160878a0a232ada046974a94328e982b066e49417525968ca4ed749282ca7474a054b3923aaaa1b151473b4a59d916f112a3b53a4a5394085952b360ebd)
(k 6 10 0x22a2e5da2d515295e31d1da2548b5e94aad1324e57a529830115a46c994154a2629f2b452c050521a80c756a3c44ec8b78a949c95a4abb441525809158ea057a2651d24a205114aa7c52ab59b07)))
(br 131
(k 6 10 0x22244ce98eab415aff8aa3aa514a928a9c4ce98abb44a94a8ec14404ad899058e91d47ad445d4d5288dba44b8e89510f4b44d2111d8aba622236478971d82b148696a255da14b8ead60ab9)
(br 71
(k 7 11 0x3aa0ab51d282b14749da82b04769833322a314b5414ed6098c80a3a5cc5c2951574982a38ed9c860bdc76a2ae956d4c415823dea6434ed1daad404828909d50520a60ad5731d8bd0c788628809d56a8ab0642588f17485ac35ee24ea50a593a2ae90da8eb060b2b)
(k 7 11 0x3dcf141656cd0f1629ee1a45122a869d4a51e32b66ab4135295fe789452922a1a54a2b4368caa528cdd9ae91da828ed409055cb045a98a9484f20c5f3a9114c83dcc4a54541d61a296861ed7245492c9d1162a0c98a1a6297d5a23ac523a9c99c9123a768f152a2aad122568ce5f23a769174154a98a2a4a59a837491d2d48ea4a8aab4475157fb14a19d249d152a72d62c145c8fa2e50656bb58313)))))
(br 137
(br 77
(br 76
(k 6 10 0x1013e456bc4809f2951f325414808a34890d5691b93c5486a224748e9da3b4eb310ea43cad92c8de2204732561cceb1b8293120b0d0f13e9278689894786d4d278da227522a86ab5f2cd)
(k 7 13 0x3ab34828eab512946ccd95b142d4cd88a3a949da1f51d2d60ae90b57c8ff3b4f9288ed0696296af9948b51f2f122a3c5f2631fe22ab5335f24a4f978caceaad2724c51574ac413580ce52591939245018a90124a8313978a45f213548e1b01246f711ba0be445632ff21a9887b0b69ba367d1c62a1ec379f58a1bd2a2470d24e8dc54eaf15687d2047b21a8ea127fa24224ad7fcc5d2bd))
(br 65
(k 6 10 0x9d2b49da0acd117416323f93b4159aa512745e46a98529831921d339da3614a6099481459172ce4e62ea19059a9c4f6bd)
(k 7 13 0x2f4b31d07d5ea445288b5ec04ad07ca0acd4c9621fd4a5e84e8f9414e2bd4889d2d49929422a52bc522bd8e8ed0e2f92942d8f93c4e2bd568b545d052644ea943e9021c4f622b194d6ce0e24e9eca53e5078b84ac8d3522a83a04c62b4f145af6026b09d2047b22d7a488b52744c92a45507408991029aa74f645af602444ed10d9abe49a8e24d4714587f26a8b4aaf55aa7)))
(br 131
(k 6 10 0xad29476b045290d7ca0a8ead4bd3348e9da828276b55157b0d19a5ac742d63a66c14e34314a162cd7689294aed45445676f113a5292acd5e895294bd16252b360b19)
(k 7 11 0x10520ac11f282b34b11f23a5193360aa501e27f74a9474b060a7caf4608b57c8f958882b0418e4ef95e884a0a7f20b19528c120aa5a1a3c414f9668f958884a0a7b106569223e86f48e1af95ea6c3e55a3e4ad5a9053e59a4c96215a2b6867b304f74248a9828ec1413b0d4dbe57aa7))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [104] [89, 107, 95, 119] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4) h3 h15
