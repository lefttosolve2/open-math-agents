import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1.H4.R1.H3`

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

def rootR115 : Nat := 0x81000000000000000000000000000
def rootB115 : Nat := 0x200000000000000000000000087e900820000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 108 ∨ x.val = 115 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 < x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([89, 107, 95, 119, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 98
(br 97
(br 131
(br 94
(br 87
(k 7 10 0x2edd23cc38aed161bc78a943ce8e99a74f65f1224383c4f7470f6bb4b94c4a840ce443bc53a1c418e764e53a409ed226b09521c8d205d22543a67278a3440a1ce205d548f258d2140a5c4e60279a742f8819da34f6a710280922404918a835a04710d72b2569da2b01246c227623656f12247fa444547fc06669d897454f195a04864cc27ce495c5495bc5e68f)
(br 83
(k 7 11 0x918de4da141373f46d0a43cf33c90f0d64f4ec0c829212c2aca6290c3487bc50a48487bc481c053aeb12d274a09e63a1029d121759e61e3ac4acac174953d9029d80a5c4a90e0be409ec8792a710ca8686524297409fe999686524238c34f11324692142bfc4b91a4861a7887dc8490a3a5174a067e0f6992146510e8d8d891ca48fa1f1b11d909212431d74a044b91af10992167e4bbfcf2bb)
(k 8 13 0x37b4c8f19c3388769a1495a06968853a47f99e7e11246c149521da69712e21d364ac3fe4278c6c0f64fa391b0f267acc0c909e21b602971363cd033db4d1e9d074c8c1c50132974489bcee08b34cdf0517637ba53620a5ca267b22682a023ba642e482c04ee2f974405e27f87d20572e94b90f1775905f99a3e3c57687c8c17d0f2d85f47c9b4ba04699161c5d66f43aa43a49d3389d699760c2809944fd332fbc41ad3a1dc6b789bd161e4699014c85ccfdd27d0f29507913f7491f90a05764597c47dd64fd2f3fc6f47e663c5767711f3d85ccfdd29b4b9032069d34ca993326e80891406a690c548cc0cf1378f1404ca8b069a1f2b1d28b3793334e3e1d2814da5d1ea5)))
(br 124
(br 87
(k 8 14 0x499c44ccf61176695b549ed122ed2e44c3887154c15260f34493356c51642bb509ec54945509c5165f05d9527128e7d4b8972364f5e2a94490d46c46d2b38aa5265310222d4a22c81508788879cd6c47450ce50140d153a6b063165453d8a9498a1031b24f69d4388709710ea1a29c4898f2799ed02a72de4ad1b4ee72416c26688b0973f482ce4f1ab8cd87cac87cec3f6e24f6b627a81a299b332190f20a56cada8b259e99b3379a3c4966619a754043e853a1c931bc755487966c3cf3129514e63f5fe86902bb3890f257010cd99bcd1e95)
(br 93
(k 8 12 0x953b9172314591bc494821d16813c64b331e303102474cd949234cd0378c84294358eea1928a1389290ef1b10f0d4a8811114ca1d4e4844863a66ca424d3d92bc50d1252e8952b30586850c15218e8a72959b1b2fcfc33642869590ba5bc1498bf4acc340ca5f4d92a2554ecd8dc7c27a669c4954b8549a44c63686a550e2649513f40d3b4767a8110d98a3a9091b66a144aa1d4f0f1424993648438b34954b8335332b242999e44a99b1b13d4091d3c866a3a2ec851b42cfd4eff)
(br 83
(k 7 10 0xff0cd7fc74255fec92363c8872553a21a9542864d4c2553a1e59b2b20a3c55366c6ce70f13f5493f46d0a43c1767af34742cb34f253c95c3c64a7e4753d8796c88a7a7d93d3b030e24c86692a593267e43c474a53d964c93c93310199d140bb2b998cd87a5490a269ec0d3a971362748526cde0d69d214c99f84a9c44d8f24ea6498a5689a161e4951d32490a724c61f2b10a64c6d1ed3)
(br 91
(k 6 10 0x593244ad01479370f1424d91d5a84793d3a898259e68f26cf223c9b66c0c40d36414cd28a81a749fa1e479367995a5c4160244e1e266879aca2c8513256cd414b249495ccc89c3c66c0de68b)
(k 8 14 0x43c47c0c97434b684dc0c953e90346e6251e8a40c3bc6c8d9a7374063b2112e40cd3378f325c799bd3a1f4799929d478d340ca12749306b69a3c9708f81a2e3b1313346d0f4751e34c1a5e28b27699a5cde2034f1a68f12b0f4752705033c6d1e19d1646c478df0343d362552ecd0b09eda61d50537837b4c24e0a1bd9a674d8671d417493338cd414ea774588e91f64c6cad93f4d8c98db4c4a8958d9162551f24d370f439032548b12a4590533501256567710f47e5653206fb095648ce9b4baa43cda6339052652640c8ecfc66a0b1b19a829e6f104e9e26b47de66f4592524a37a3e1ddfe7b20292a3e994b882a74959364e92b69a5c4951b829393cd039e93346d9a24a44bc5014e8a112b0590a2d1ea5)))))
(br 129
(br 71
(k 7 11 0xb50eab710d3cd1a21a91408fd435721e6991e6810cd869d56a26e813cc40889a65170f09e3c9d221a99669d56f2912f8684dae64216e994588b25c4dae490a02b5122a740c744e89d204994589526d722743a4da4abcc915387992a9d102d31024ca2d6b11067244da4a921474ea24a6d25487a2e76075668d68b4d8335168122a26ecd889b445a55e6a5)
(br 55
(k 8 13 0x23a9d24c971a64a5d29b07b5093a33536b719a3a813a7ba69e69533449916799762233424e1a4e9763a17486a5592a9035c45014e86b0a94d945e20f24aa5c35a2c669d235a6e7649478992fd474ea0f135a2de6a52021645ba469a21a9108d274b23a5234d8889d1030d8e846cbc46c744091b0f21a668b73a50244ccd3a51a91948d32743a51b2944497c75e64348ec4d210b1c36567d87b12e9b3ee5225e7679cbd92a7)
(br 135
(k 7 10 0x2ec3f3c99a9b12a218ce2ecf222c54972eb08b9092a3c4b93caecbe1767925536971264d87318d0219246d342063b3b0fdb0ca4e22051106b4689b24c731ad03294288892a475033d79839a1a95226908bb9ea0532a7)
(br 47
(k 8 12 0x6734c4c94a8b0cd33a6c132bb3cd4a888a90d69d9365da063a254d31e43da7592a714a888f14359244c4593b40a143ca6e3a9708e954675d8bb4584999c4087933aed362745d93a931d23ca6d6e102428e7511e4d30995d93d4e22c78864ca62aeb0eafb0ea294813254e9b2228e85aa065223a81295724a511788d386aed2f2f21a164f3528fd0e30d234869d44aa4c25cea1f4cd19b0d5d9e6811e619a815dade523cc3c4811767a2661a2d59abb889293c50d22a4c55986a55922522a49b2ed72274a922c42aec6b86cbc295112053626d6e53b363b3f)
(k 7 12 0x215769b052ae5769706b1dc7b5d8649ed2ea7172528995a8b529516102bb16a528795c9dd2e24c971e452880a2d32775b84c9cc6b11da893b4711148992fb0a8a04d6544eebb538a126493129475024aa5c5c849c75113256a1731d52879a942050d92a656e7705bca48699b114884a90246c44469032910286a65760ba5943442a063a0d72f64a9e7e4f)))))
(br 134
(br 130
(k 8 13 0x12915257cb51b0d33ae428d89158419eb31115266c842b24f2b26fadbc67f2b15d465423344caa6a2071698a922e7f2b14ea1a6eeb909518dc744992b1eeb613291538accad1615248a3a932dc45a3e36126b509948adc2dd22a705f498dea97584dae4a70eaad85d1bce2a969891095a4ce2a929d5f391515495153895bac22ce33b3784fd2b4abad265bc3c46e3e4adfe17ca75785caa45ca84a714288a567e13faca8414f3f3ba456e0f6a722c90a2253a5532bb)
(br 100
(k 7 11 0x2ecaf34c4fd2e698815787b25c3da9c9f9dd762bcbb15e53b4cd72f1f64767a34c7dabcbbac8ee4ed314745d9f72f0fb5785f26cb0d6d7669a375954a1c2ecaf9b92f92850aa4811768da654f210e287a362a5a646d3f27e4bbfd7695)
(k 8 15 0x7dc848b46c90bad0f0a74aaec6692a172811d4917d8cd256562dd161639589548a043592a2059a909d55e3f5394ada62544b52a66a42750875493f4aa64579596986697cafb1827d3caccfc38abdf625a90bed2b042a55f73f7fa0576132953344a99b2b10e4a99b3b878a121e29e725da0411a91102bbaca1c5d88187846aeeb29511a28423d427514e8d5c88d1d52b2105f2549d2a487976a14085aa3ca7284488ea774cb35d7290cd4884cb34959591610248beca6895336c72b57843a452b698ff23466a5e19b2b7fa643391a9686758c5a91a4c88d53cfcaf7dc844ae7e10ea911aa726e5e224812355ef15dc445d8b929caf13654aee5609d13aa742a042b6a29c48540845a343294281aca1c2568110a775385d95f3729d1b2115222c5b9fe8f9dd322a40e2970ee99a8ad492a6e25c8fad976a140b35d71d)))
(br 84
(br 144
(k 8 11 0xf122abb1d45d8bb535d280a6426e5cba682254b925a4cc069aa504599b2b33a1e3c495d34528b93fcf12ecf44c8b92554b2d5dc44215e229b0144480a665a1b43b8995392a5d8ab244ddd61772b8885d0ee710eb3ba66022bc53a6e5cb4c958ff91aecaa8a77f95f1b74c744487d5d8bb538bb4a8f1266ff808970be50974439d57221c8ea4c8e96d87a025d1261f695a5c937f9d4e24dca72548f9c44e92b7fc053305)
(br 159
(k 8 14 0x15e8799245bf422cbb2f94e64c549ec4429d3a3adfe5cc74505fa22a7ea04931fa78d66520da3c4bb150f19da36fd648813f63a13d5dccc45bcc3cc4c8e25caee5afb88a1c4c83dbfd922943aca5fa4f45d9f679cb6229514a22c7fa5d322951d0ea4c903297e84bbec7f92a538a7579ec9b1368b88b341194ad2e57916fd1e2a6c554a26f150875dcf42ee6695d3426576205e72d8882fd6ca74dcff12eb926229c9ba0c6e3ae912e4992a069cacde9721e69a36875c88da4c22eb68f91b49c7447d163ad1b49c3c3c50ebb2f82ebac23a7169a4c998b9958ff7da5c446528d8f378a2c528b93c4babb3b8871bc5c88fbcda67b2648da6e1ec893a4875c99d360de4ad0f47526711ec889fe991d695a1e1ec875d9754f05)
(k 8 13 0x43c8b0a6ba5a69b1a60ce75bfd262364a505b1c7c414f175cbd167725e7f8eb20b338f85387a5c2228ab252a5047eb2434e5f1d21f112e91d4459a1bc9319a7b10f889fe992365d82a9c20a714987d24439a5478a24448953aa4ca62043cd025d1112ea0a669ed4eaf08b34c0ba43bc4b92664f3b84f53aec14d0e474c92f9053c4eeeb978d33ac870ee8b1724e9a675a5e3e1266512688bc4203333d91b3ed265f10e17c2e98d021e23cd3b111d2813da9d5f17)))
(br 139
(br 74
(k 6 10 0xf30f347a942454e5299282bac2e50e13ceb46d4ed308f52875c7e560b58fcce0264a5c829924094a438810a529ae52e07925c9e8153aec2028138888a450147814a8b99a2a75a3de6af)
(k 8 12 0x2367893c23a8097d262745da6622b51013cd1a4985d3591eaf09793379bc4ee475013ccbe5791f1e68f9b52147a941d64f5a97640480c74cd1e280a7445915475d6a1438eb1773f14a5d94c4056a5292b242bb3ad72294a71f23e3251d4056a3ad725f4b91d23a4893c4bd1b23aeb27b4c25e9921c9ebb27e3acbe3252f1f675c84e98fa5d4e12c809ec8894a8b14a45c6c9c9e68e99252891538a578bad1e27325222649c5012026497c648f6245d2a7272404c98a99a4ad01324868f1164b9264f4fd222cd3584b9c47b539645d8a71228f8a846c56021933d7e92b2447ec05d3612664584e9ed4e4b496a8a8a99b331e2eb47bcd5e81))
(br 144
(k 8 14 0x829d489a028d0b280a0a9d1334aceb97a8a991322033323b2b9791b4068ab51015091e252812528d2c8eaaf1e29291f4ad2306b97cce022034d474ea1d5014c91b25f2523297cdc4ddd654c3c4c34d5651f99c060aa520a25f6d94882a8497a95e24064607778cbc9fa3e57d16562bd198daec294af7489711aaf8889782882a94af3a81c49975c161e095ccceb4b95e4cd3422e662bcff9589d2bc47a942751e4bae5d7058083a91e97031a527b4ba9c87899455a60f69b4ad2eb56489920446ca4469d67dbfc4c864932ffa6c0440866a9d3252ba43fe7a2359a04c8c4e64b8c3610614ca6e5a458a299a8d57c448d97229dfe07d398731e5fea74cc157695)
(k 8 13 0x82bacd326c8b1a6236a54591520b3f14a64a2282a531f5d9dc1cd114e88a888b361e8d9cc3f4e6d310f379151fb0150a2d4a22a82b4ceb20a266230f22ac95aa3c949fe445055c888a2b292227fc156a3fce90de34e3e8f52a5c648c9192739481febb4cd05297e8973acd328a7faee0213a96a5c7fa5abb888274ba972ec455d6999a68da1e7382a9c8a88d911404e6537481bc3798cf396c444bc14e241511222973351525a446662945d8abcd1eaf))))))))
(br 125
(br 121
(k 8 11 0x1054644ad57150878fbe42ae2e1414a60b3f25233557155486693aa929452a7a4e8712059aab7c9fc3363e5388729d5229d7a334a719a877c89117c5ecbcce22aab2948aa9c5394a95111528498a8b6c14fd9faa4888a7a69054ebe4ff1b10e538890cd40a94fe0fea522f1502e9de0a26c778acfd5222a9faac2c71f8aa9d7a27a334ab9fc7c3b8de20a8acfcff271424a9255e89b66c6df2bb11119afd9f8fd3a466c454a1fc8329e2a45445622890fea50fe4554f2b4a845e0245d2b88a948288388cfc4ae76509112059b15548fd44c93c645290629cf71b0893d8812ec557a2531712b2b1295092a4ec9c4e52512a4e99b354487f12aa795c6df2af)
(br 116
(br 94
(k 7 11 0x9723244abc7b8a78da0607ba7e5b58d03194bd1c3385ca96514b993c7d214b86b57cac1860a46d4512e19d4a818c8ff1ff3f0a7a2c8c17c6f3ca321dc678da9642bb2067b8a55d95e3dd2d14aab25aff121339ee26ca9d3d2b96ae52f01)
(br 84
(k 7 11 0x1154f445d2e36cb490b341772390a029922e13fa28fd40d06324ed174d49d91b66a462a8082bd1b668839ed0642a503ea0c2ae7e1125da8855cfd032faee7a45c958bb9fa665a28a9a91796a444dcfe4b95f2b66c44818b912b93bfd2e1ff2740caf1231b5289aa569bc443395e55c062a1567f973411762ee5b111727fa467f05)
(k 8 11 0x3dc8a9fc970fe58d2ea70fe08d505199ccfc7ea7af74ba949f89d99b398a8834488340480a72675293953c9ca0c7b48abc7b9565295e12e57d360225a66a0444a6446e828c8f2a55d8af0b94b9ee57c062e16a46d4a7f11b5288d8f2a53faec5a896aed5629a7952a5c4450546d122ed2e2345d8a8a0a2248a025352abe569511a7e89b1014d9fc975a8bb1bca284869e5f5ca5c4d572245014a9372431b3b9014448bcd5027f5284f19c19d4abb27e4453f5365e9728aac94a809354448088d8dc542366a94a233f409fd5648ca51ed1b14a4c9194088148cfc4092353602295595dcbd4f03)))
(br 126
(br 94
(k 7 9 0x156529dc538cf1b14f0309b488a548e02f7236338954be4619d4abb13a3089521d2f3dd021ee811cd0d0f74dae522254f71ef1f10d969532d2a6c35ee2053b2f80a5c408e23dc872560222a6b0d67b1c522af)
(br 129
(k 7 10 0x853baaca70753267e5f14a82894c14a5192a79f9bc52899324a53c840ca49ea7f114a895c459a27f1113f5494a91829fc4452e414339224ace32944422294a1a7f53b267e2931b0a764c369a1015494553a66472f)
(k 8 13 0x7f14abb20a88a524ea5caf1322ee0a25cbb2be222acb95285394af722a52aec538a797a3e19b3f3dc295ef012fa5c0cf3f455563dd1b2ecc95386b202f733495529fc91a2264841d3c9c99a5f3392f025e8aa580922f7334f6af40c5c8292d2752e5d8828ff158d89533452a2b055786685d3dccd3385f2beeea50fe4a4409ed5f232362ac8157c562e0cf392442ae2a334f78ca3741081285159c92b290b9488ab27683051195784da32878d84ec65eec90c9a282e99d4513a4392a415734f4b8712542ea9d5e2acb913a5cd3dee46c47d06ab66c467ea90972ed4215e9512e5da642e4fe25e874b92f5d8654ad2f19c7b57a06524bcf7132bb09d4b6962d32f7ba5c12f334f72340abc958a72bd233f8892f3dc50aec25f1b0ff3f438979edeea906d1ed0e19c7b40abd930d)))
(br 76
(br 136
(k 8 12 0x21a54a445392125648906cd408837c871244b0a0d533f0ee244c9538f92a452a548695291152c93f8ab0cd55a043fd9af90e217487256cdb0aa4cf1b053a450140a4210a3f8774baac978913267ea786880cb44fd0664cf41232f4bc3552f71922ac64a9e7e28ac924464a9c670ce48a5e5e08a9dd56335526715291136c93fc0c7f91f256ff6685acf45ac3443a2e90cb44f4a29687f12e715ab350222495936a72063fe7e27e95a6e5a4fd033e4a5226367f4a90d0bf2d10314e7fcfcbe7ccf552bb)
(k 8 12 0x2fc0c485560675d97d031513a55c144b8bd33a8e6497651cbb28e649dc50d4f2b27c34909214052a4b50140921404559013256a7713f64a061a21a40cfc80a75f27f101408809925da5642244bb13b015e94b20327202eb2edf31f22e8185593b4d9097a1765852ebd9685ea5c5dbac4a8eb54a4c4a9015497a2ac54a7642a501fc549ddd70117a4aaee42ff828548ee7f0a7918489927f29e7f03192f724296912bb2061dc5f9c850d14cd3a8bd5d8a74889d2c32d086a6bdca6d2e029786cbc4097a20466aa4bdb089e99aa9176bda08911215da549e87d3353648453b3656a914a29dfebd828a399cc92ec5d8ab3b9593ad4e4f07717ca7b092b2ec29eb2c990cbc5a92a12293828acc85927f868ff47c8f9cc82a427f14d434fe7520a4e5474ac9b66905484fe335fe6714e5e945868a766aedf31b))
(k 8 13 0x8d152c91415594ebd0ee10e4d94f5f0feab4092f5ec345085d538a74e91f3fd7a17687256b09fe1a29d9af910d45c7fcae5a4e86704f3fd3a831525ca467e29c334875499c1125d19287548c94a8c94adf27f8d89d13f4ad5644c959749ca2a246966b256cd8ba0427526324ba4fc44be50e46453cad9aa957866a429faa420ca74e89d5492228a9d80c5c8da2e29f5b978913267f0d7b89b25cab0ce649233f0674d956404c95386728af72752f2f25e56425593459f9fe062744896a5c86755cfc4f5f2549174fd2a2ac9fcbc4d9565499e42bb0cd7c92a5c93a13d8b9fc488515d992875484d9fc4a8f9669dd56254f933483244558a246aed4f1b11b2e5364e85d5489785166a443367e97aed4e08d3599a6706b334febb55c0c19b3f559522aca94182062ea72a52264bdd0b11)))))
(br 137
(br 124
(br 121
(k 8 13 0x1369ea575122e4493624a8f95a745bc674786322c294a92f5169b0f24549d24a52925454babd476bf2b3fc6c2a50e26cab3393d13c9e98cfe2529cc144ecd43f9571d0a53ecf5170f0ab0be8b8e88710a27a9c4750eab055a8b1d32a2e9e33421c8b1fd3a1fd562829d78c943fa6e4e53a55c751218c378f14dcfe1fc5fa2a2d3629445adc4ea9c4c4a5c5cfe45aae7af708f3d88f559160f1508144e34b4e9ec9ca2252c5eab22e7a1424ec6c93a528f04e9ee36a7958cd274ab19af11254e9118e95b66c6c8d88b7897c559024557a45a3d12af)
(br 136
(k 7 11 0x8e8f13267a9d12b4ea9c3fcf6a907b23e963c656af21a8090d6489b8e94e3249b23ea79ed522249d23d5e87083435525389d3c45494e57c34f6434a713a4588b64a94af47c5caa933a8a8a136f7868ff26c26dee45a371f418194b59cc34959173d12b7fa1454a6cce9908b2bc4d69e23c599e94f4d99e722bc2c9fe561a423e4f0d80885224a90f6a513a4288523cca23d6a811ee458f722d0633a663aab)
(k 8 14 0xab275033dc8b27a959367f1ef1f1334b8678192b11252d33959369740d3a17a2967b2114278a7499b2516033d3d173927b47474908a578cac5a94ec96995749c486662ad2b93cd464d2d5e8f1322bcab18c4e90abd0ea339928b478af0868ba7f42a9c9095e5396a2bf254153a4d51552c5594e858e91520a938688b2bc5295667668a7294af5ea3e5632486c3c87a9c4ae1a2063a5e9fc474bd3f83fc75fe9916a408334ea5594a673683e99aa5458755ea3d371b04c93b4b3f818cfe9d0c6997b8c925231ce55e2523267a4f2530309d448a11929d9e98cf62069d20a94abc25286c3cce0d70f4e9054a55f399593924a5449d9ca5c92c0c4e52531bdd36414990fe630fe294a15784e9fc948c6af47812d3a7f53cac434ff33a6e3625ca51390d30f35a74991ee1294e9a61e3de4a47d0f8da6d16b7)))
(br 129
(k 8 13 0x54ba43a511265367f09b7fadc2f5114ea3c11d416a28f16e82992f19285ecd505748b52742751f4f0f69aa5295bfe221164d88b9cadca88a1257518685bc14c978c943c60ae911a256ff28f2f13219d574f8687fa6438aae3b11b4a5c92848d45014c901078ce60a6d21e47a2d6e13b0523a66aacb709b8ea7a990ab19b37b4a3e22223250ce488ab88a424dcab116bd80cd44e5e248c15d2a51365388d89b97c353229c22d329b1522a5a626ca78d89b2ad172f1220daa7648a933bfe222246697a9b24a46cb911aab202bd9acbc5ebfdd229c7f92987a6c8b5b9254a4809d3350918d89169c44748918d90169a54348b53a9324854a8b2360e335405d2bd47cc4244674d9924a4c99289b24a649027921e47a2d6e0a519aab4099c47a4426e22d568d9ac05d226c8e9227f0913265e325fea713748a3e3715)
(br 94
(k 7 11 0x43c7124448d6c4d8f74394e14a8ac144154a8abc51f1b04dd1ba0a9452a460a80a642965623a95c852e5789723678a960a0ab26d2b96a5c47a668b26a9692b98abe022429b11ba09372e4ff91c7425e9e4dc05eee90af7b823ea30524e4d5ef011164e65af1528af9884795687a367f0f187a2c204f12eabe2af3)
(br 84
(k 8 13 0xff3c482a0241636990d37f84d9173148c43a2e5f7b89709786bdc9892eff09786c053232455a428688dd4453b3656ff21a22ccd95c142ae5a4e9163fe5628a9d8b92786c043fc872ae6a3c62e56ca5cc45f86bdcf71126a0af9d957354465a25c4da2caf0ab4b8f62fb4e3a4442065a66cd42949b559728dc75ee4ac95cb4408f746cea55cd41d49b2adee8da4246e571d7f87892b3ed744549795cb41fe9796a2a8dc760ae90fe57888cb48dc76623dc8b22e46e564ad367f2724151d7488d93b354ae22af5291b43c539d22eabe2af3)
(k 8 13 0xf144abc2bd4a3a52e8ec042ad01888ab2bc9aa3aa5748af06b3fa95e6f721e978d388826cc98a92e2664eb704dc9d2f11808af07b5792eb71a62acd34b855a5c8922e55cad5f11788af2648e992b709b5b8ab26c3d9375b88a5def0d09d4795678a72444f115e47ce54a444e91d288a3cf18085295657c4478956e97b8a5798a546c8a94ab70a55b89ca951d7484c9568926e22f70a526dd301908789ef2511278a0b1b0f733a023dd921131b34cf75588f57c444b91b1370f445e221e978284c99288a249b7bade1a8b057c85d225a9721a33656af888908832466ae9156aa92225ca529d93117b825e4a8d9d222caf25a9788cae0a22c4d5454b89796823cb92ad2e57c9c3dbde1b1107bcd62e4d88b11ed32bc579052ad2f2d95ba60214a8f11b529fc4494a8aabc9387f2bd3120251622a57bc5de695)))))
(br 143
(br 124
(br 71
(k 8 12 0x3f4325fa791fa9d1e61cc66c4439bcea20da4a86d2552e2f49539cad3b2712b4e90114e5b9567923a64a0258549406564aa752f331569587ed4d2b3c80d327334e625cac9b4ec3c3aa026487e9e50520a66d6c3354a69088c84c9528c95aa548e9fa2df050e2cd798cd8891d2f602ab9990516a950718292a7d4061e8b13d485164e8b527487a2a9513a5594b3d10222a815594acd79bac278a52d59a294a71425294c5292b4e9a45a8b5295423b8a12d65695398c924b2112b938308e2f3acc143256a953f8ac9923ba5521030bceb305156294ea41b35171b)
(br 91
(k 7 13 0x2662668332428aecf38aa021024ea6e1e454fd8d9e4274e60e6a1224995d84ecad2e2649d3f85dd6c419fd170514e265163cc79cfc6322d36f7045bcd4a11b5d98c8b116774c93a46cbb2754e1ee8111b434815dd6d36cd)
(br 121
(k 8 11 0x448fe46c44bad0ea9294414a9bdccd3faac1ee8522cbb4385dcf43092780c14959164e4b59fb342ae2245bdcfe9b07ec6c7ea5445b34949418dc1407f32a2e6e4d636f7548668bb371ee66a0b1b5288527a7917a9e8737ea549a89952c1442898a95114cb3445895284e2295114c9170a31142bdd567721e039aae6623a98cf61e795d89ea1e8a9e487a75d63f44d8ba4ace69505d142389ceb3058d8205335d1333909b329023f636a90814d5115589b8da149aa7a29f114f6724da75eea7)
(br 141
(k 7 12 0x4c92aa9222a51424e9114ca1c2ec99408bb888856482a4ea43576991ee2d52a853fa6c3890d20acd214fd3a817a7ecc50a66aac4a90e3f5ee8289966aa420acd4ca95062544a94a4c50550bf49885d2f6b266a157677099668fe428855d93f20cc92ec5d93a7b09d0eecd4190d33576990cd298f7335064844397b593357685b081e5769919a3361a7ba15361153f4e686a5505039a0cbb4c87942b3656a7)
(k 8 12 0x1162adee772662764e2adee484f775a0c1dd164e852902919ddef0111623a814367ebb13626d522a49b5d92b2ed4e1dc66cac4ed0d560f427656458f7266a1b35568327a8ea1a26ca766aed320fe21a955d9548b2669d21a26d3a29d56f73dc44274ca0cd549fc4ea5e561573f3dcbb1772b5388b2ec5d8428e2cd41656ab3b8cd1165da653625697256a71524acfe4b9ee9b12eab2a2bb2989d8a520a9d95a5c43c39cce56a714e264fe4b9ee9b0cd4e4fe4b8a70f27739aac4a8fe43aee861fc26cf226c834ea5c869568b0aa434ab45aec1567726e3a3fc3baad0613aa764bdcf6fd)))))
(br 94
(br 126
(k 8 12 0x5d8f64b94aaca54b0aa30508b5292ee90f74b8714588daec29b318da2d4a1315d88b3da544069a970f74b90145a95567722e9592e145011c4815587f1227322c28897809234d20a9d52a3c416564c50d4ae3621a9f9514c6571b3f8f30f655c05ee1844be56810ab4edee52d2b4ec052e11b4b4c36710238a1a77071206a31712b2b5da9c53d2222c244f642b4cbb0699ee1a91a5d2a46c8b246971fe40a36bb7487989d8ea049124645c05ee0c280c8c4b8652645391a050e9b)
(k 8 13 0x2451d14b0f24e055d3e5a972743ba2e6669c0414ebb7f8879225da94528ff5dcbe0a176a710d759dc9b2749693a4588b9989b7b9d61552d0fe9b5dcbe02991d67f8488bb90a948aa1e0e6a548a3e0b1b097959333de3a48429cb453c6d760734c8ab30aee0a2567f12b9989b2ac559635ccae5a97032a944b94aab99a2c2a933458ff12aab96aec298ee22d36f780ba48a8eb1a6458e65d8eb969259388f06145aae2a9514a9392d5dba4558ab22c9b52811aab9a9ddd6f7808bb0e22e89d37cfc0d22ec05571508f4892d4cc4ec9cf780a960af3))
(br 84
(br 121
(k 7 12 0x224828eb7b9d2669fc3691b3d91275a1c3d915414448da3dc467e094c167e7b3787e8e9336222951182cfcfe9b04a9d27bd3422dd22ad357bc743dca2cd888999d72f24e5d91569ba414aab156eb9abde020ab99a2d1b19b3f14d558ab9fbddfa29b1b34c294da668d322cbb350b9378fd336222e54a46c69aac50ae4bb3f829dc46cf73d840b4d1b8a9d6a7)
(br 126
(k 7 11 0x1eec921e5d87b1374b43d172309d4b883459230f641a2d76106ab20aaca228e9edef171165584cc8d364ec91a6cab29874a6caba185d1372312a82cec6494e7f22c4459286956f73dcfc5592e07b5a4978eba5059689b29c4460a974e838a5c4bcbc55942174e2649ed172b15964a22222829112969a7729a82a9e56444649767f1b)
(k 8 13 0x7bc343fd225dc1422a655d93622d333dc8ebacef011fe256ff1493ba960b1b0a72e927257331929aa571b4a92b669331333da1c86a56020ff2e57680ccc4850d00f4be89accfd771b12e45cac43ce24ae02998289b2ac558834590d4da64649018284eccd1b9a820d573f8e8a69374b46e1a7b7bc4446e6a2ad358e9354844f493a674d95c441761c52f2b969ef1d7f834cdb351563fd414ccb46995d7ba5a3de2e1167b29496a5e571d809270ab4b8ab458559733f5dccc474ee05d3b9367b5cb4c4b8975c84bcb5ff2b04467b3f5d87795c6e0ae9)))
(br 134
(k 8 13 0x2ac97939a62ad1b7b92734d01077938bb8dc145594ef73dc444464e8790105ca5e0287a2305698898d9d68f0ff3a8f76491548ceb80890a5d1108ebaceef73fc4b9d7015589b5d875c0475bdc8091b26d92236404aa7b3ac9b5da548d91b759dd4e990bb508a11fe91a6434cf634c873352e2ee468194828a6c25d224c88124632a7202ab1224a932bb888122bb438977ba9d92fd202132fd668bb46c9fa96879598da2e0a0c99fcec4da2deeb7)
(br 139
(k 8 12 0x244c92ac1494865e4aa953225c4755652a2c55b4dd222b2b2ee2305116699ee4e8771ee9523a4be2a814c8a70d33dae41dc979987b454976991d7baadd21171529a4462a4556a13d4a20a2752b1105296a8baca3ae94bccd1f01052a2cbb0775d81ddd2ab69c544c4a555bde020cd2df154fd568b34c3355653aec08d4299a7755bde22f3099445561928f52825d4e25d565dc441dd764b895a5cbb5c91ea54a8d323a972ec20e7e4762aab123193156984bcba749ef1d3252e1931548d76a703faac8b2ede62ec9729891a5cd32ec3bbdcf647a9502fd)
(k 8 12 0x49c23ca7398ff1b34ceb04b99b3314d3997666c6e22ff13349de629527748116a534d1e0ee47a2cd355d362a0995a956e996c04142a514a8f8d93314a8ab4d1b0e6295a7277990129a8aa5a4baac9692eb9295d246c47c3c5596a4e8ab23e2a8b88c1412eff48e5229cab888509745d92eff14e558f64bc460a46448d242ad05b1c44459761a68f176b9a7a4623c96a44a1a84a5a6687c0482c44e74d52bf446e222ec8da5664977112564b576e97f834c75a764ac903dd4a7f1febb4c81dd562754a9913223d4a4eadd174d1166989d7585ca34a57484dced6f358092b2ec69a2a4b91b52a3c5a87d5d87f1fe8d87353aed4a9911b44488a5e1de36a54c82ea22aca2a66aac43e4a888838da951e404529dc52a0c95a369b5ba2e0b21))))))
(br 149
(br 116
(br 71
(k 8 12 0x7f25ca51fa45602af04166a88902ab26a1762240abc4de0a78a962e8b069829053cc7fc051a222ab3d8fd15eff4b8cd236ff4048aa0245527575230520afd52a544b88b1fe97559511fa82c6c8b1fa789217fa5d4a14b05119a8bfc529030157af4116995b88d25c3aa02995a84592e44d34949199a90119d7a88cc4338812360315558f1242408a253488cdde6234ce3c48d809fc2e48133a5c908ad92de28094d336228b2ba415fa66a454b03)
(br 77
(k 7 10 0x2ec971762ecd380854b4de617a14b254069a90bc6066f12a3c4b946dfa3c45c97a4ac6e0a2f48d902951057e9215eae6060bd81cbe027f1725445c8fd2f52b1b3f92752d214b86714a4ba544bcfe4b8ce25636bd5d9211053f92e9522290ae606ff)
(k 8 13 0x46d0111b54c14549fa14abd1e637aa60b3f17a8b8f180852aacf10a59ac6e0a454406670511d534cd5492b1179abc4b8b1c651146c88b355e294af25d7a1fc9719c2959aaf07f19d4a1fd131b54bfc4a9fa14a95828a6a94ab8193f1271b05650155d1c202f1529729327c0c7e8fd8d8752a482a6a88aac828cd5366aa581aee5e1a7010a545bcc1e30554937116f152c0cde0acaad124b91b528832562b0511b5494afd097559522ac78a0b4911a66abb3752888a0aa92ace2102a54a89722282a957303081a966e25c798cea57890397c04fe29419e068daa4b704f19e06294feab27e1d65a404b9466a22031d15311b18336228eaa4ab3888e9d4cd90a5dfe77)))
(br 128
(br 71
(k 8 12 0x22c929fa8123a4764af91358a8c929535878fd15f154089ac548a9fa9ac445a68a515031d8184e88b274bb0326206b64a2e9b0f8688ac0c4560629c4eae61e5d5ecbc86852c0d0fa688b29b0f8a91d7587f2046494a8b29a8ebe56e3ad4d206f992c842ddd63acd307d5798c6d24e7990f31a75f24ccf32223e47f4356e48434a754b0f45852c94938af8abcd7b0522a7584e90d57c9c5352752c3c5e94a2966a7cc0c5354a6490d7c864c3e6a2750f82bae4a2964bc3d034545789781c344549787cb6222f443e8243e9aa50df117e93334d0314a7cc9c52992eb1a65783cc0c52bac55b4ca2abe9a1fc8b16ad364c55e695)
(k 8 14 0xab81cbcaf0b3cb52a82bfc5393626c8a8959194175a22a78792d415fe40c5ea1b0f0ab4745a8cf0d819453fdd67710d81a1e9891d13b0d9184a902798aa9e5e9921e1334d50457c452a1e445845a94a1256c6bb23a2a5923261a78c0c12a7f10d4c92abb2a864c0cf22074d23b234e87b57a9c19c8b2749523a798187f19e1e9b97bf434c998f64ea2d2a3ac53b4c99a2e0a14f4b0ba52c14fe14b45157150f152952eb978a29e2a757bcc22aa728a5ca1a778188a9d6c91331d2065d8a53f9dc43d4a3b9368b1fe3fe9a8e89b4ebe64222c4ebe60ab7))
(br 134
(br 71
(k 8 14 0x5aa54fe57c9c7892f82c6c508933a85b94523031e24bc938191b34c6d22e0a1118dc1420acd8dbc424e0a66c0eb68924e878c978929444bd7e85a88b19d56509c4979113697ab929c444da9581cc429e1e19affb18d306781d1c64a6243ed2a756e5e972524694d4c97a2f4c97e857b24bd78c548a95e12a9d20a668fd4452aaf939a64c5053349894e668a14abf61e12642a542d50acd8dbe45096a789f212a50a4e0a0b566be49a86d25527058d8948a18ec847c932cd14248c156eeb)
(br 91
(k 7 11 0x103264266364ea9c4ea1e579767584cc44c97e8c913a57a85f26b14e8884cbacee4bcff2649b0aa4ea9e072123a8892d2d5024b43fceeb54c851264b57cb34508539c47c903aca8453a44da4449120d1622c890ce3f916244b0a42aca85773f3e4489614c813d225dcfcff50bacef05)
(k 8 16 0x8e9e27c9dca697a789f2a70ab9f9599799a13f97aac97a6c3367e25c5197a9e067c89707725cf9335572708925ea266c0dfe152559dc3c42e55955953033bcbc2a606829bc415724152a7f08325a774b89b544cd81976ff20a1029d66abc2ae0640cd6828155930325a2aaed2a20aa92559aa73dc441f2cd41430a55364b82429392ad481aac55a22416367f23609733aaca981cbc8184b59a970cf0388bfcee2073f20b0f0cd2edfe81c4425298c3dfe1fd3f1929d81cbc13e5e82905335f31b53a642bd06192a11769953972116a92629928488a9c5c850ae4ee578992f436b254e6b9788ca5abd07b8c943290a69ee3296c44388af1bc699767729d42f94a87729c4b92a1c5522555e2654f110a9264e22a4a278be59afd)))
(k 8 14 0x29a9099a4097a8f14d9084a51f1b13652adc3d91f1166c0c5e85487b4ab3622ff3cc7f9022c6815e8450ab81d3622102bd0bb114b8b1d0479a5b110b946c5dbfcf640d1f4d528972948d94ea908dd1cff24aa54791b2ecee23c975c94ebd0ba17a88c6cf6505112367f91f4d52a565e2a51d12b1129a45d160ce835491b3fc8f4aa959afd0ffa688b2a59a0777fa5c929722f4a941a945082ec6ed646d4a22c5caa4958881dd724194ea912250a55fe7b7e8a71a629516759bc529d67f0bd53abde6091a6bfc48cfc48830a23375293a8b5b8ab26ea50eba7ae4559224e942275370c32152a2c4593a3f52e2e491285d645469d7430922fd52a544564226eada2aa548af51f05))))
(br 83
(br 134
(br 141
(k 8 12 0x99419fc758995d8f76487ba14429b4eb41cf420d0b190f13dcf94287f4ca6c21e851927b4399a27f110dac97e84fd768e9ee0a21e132a91b593317b81030f9abdc5bc15d61763dc956484acc432b361f610953f8992161e9b7cd0c1ee66be5059c8f71d68119b112650548905087335f282cfcaf1e282cbd7654442932a91ee81048c156e4c90a77028a14812f8fe9b8e8ac9f28712f3dbdc4c5ee7ca55935b)
(k 8 15 0xeb0bb3dd332f20675a3c24266cfe464fcff758649765d33606b71177e90f24a20440b25fb179d840c3c1035387c95d615e3c577111764fcd31a74b26ca6978af2ecf6fd08ccfd76b791864bdc214912ecc926c48992774cc943da022649b488996487b2657711192325325ebf6074f096c945d8bb64bf4f79d8b775866bc4579a62dc4c97b2f5dbf6462dc0a311428ff4c8cd3dd6e47a44205fa4fd324fcf65baec1ee222ddeec981d6c4bd2180911324872f5e229e9faddd60812f47b2665abb25ed32bcaccfdfa29711094a04c912af969bf62e202eb7f82652e75a4452e2e4bec24dc04c97b8eb097b0a7a4da644c4975e86d64898c8df2fd1d67cade1f43))
(br 116
(k 8 14 0x1011fe40431bfe3a46c2373f8ebfd32236f70ee8dbfcf3888ff1394767f1b82aa4405ee3c45cc06460978e92f5dc8dfe26ea50839fbf45dbfe36bd20a46cfd415222bcd346c53d1940bf4f78e8a7abca7bdde609b9fe96770f12adee4ed5e2044baada74f80c5c4fcff4d88dbfc8f8c88b96f8d9fde646c929054a67a8ccfc8d91b4fe32ff5d8ab46c48aec889773d0b723d2221577199b869cdd4d0f12e4ff2996c88a0a4ca6c7ea2a136792648da682ad2e8a8918ba366a22a8d88855936975ec040f67992925888549eca58c87915640b4e2af300db4d3ca5c952448ca428152932103195e89fd3455932cd88aee9f03)
(br 128
(k 8 12 0x26275bcc136992de1f212327b9fe918993f61ebd2467fa1ef92763d9561e735246fdb088f15e7b9ee33171fe3dd039787cc45194791722e1372581a947bbe4eb79897c0d6f37132548d33ddf22ac08d5daf5e72f1325497a7cc3c275325bc8c9e3fc7e96e34d323f57b230f31ee6697bdcee2bc879767b9a6994442e6760f74b91bf4559a64555e0f6af5dbce2e3dc55a9a9d1924097a1e49d3dbf48a9259aa3a1e4d32752a4641ed3b25475ee11a4093b1d4565ef30813c9ee4ea1e2ac9d1762ad2e4e97c275564f97a643aca64dc9d1029135a3e074f)
(k 7 11 0xf7888a50bb3d93b52a46817e87b9ec7b92a5da94eb79c5c3dc8d8f79fa2e7b8883dd927b0813dc5dfa3ac7ba2e7b79aa44148a85142bfe363c42ee5e7ba05fa4bc216630f414f779af48b881488bb32488a369c9ee851eeb79f91127efd1ee66a0a2147b5d9931b7f91b3cc335059fadc205d648a3e6e1565d91e324bb3dc445e91e324f6fd22a528f73d87893b3513b0575bce9f03))))
(br 77
(br 116
(k 7 10 0x45d3e47013fc2ecd33de5e4448dc167e47427e7f8ec6dfe3dc79c9c22d5380c8cffa7aa42043de3a5dbfd01919050feff8daf48aa222a6329085dbfd2a445215c882ce488bcc44572445e2bb9283c93246d34102f12366abd29a11e55a366b1511aa6c460303)
(br 134
(k 8 13 0x1033fc819317bcbc3e4f72f8f73e4bd3fc6c24b03338325633f8cd33c0c54912f7978458ce7b9765f1ee829fe3699111496061f2cd1167cc16368f0ff5d88e977058d84bd76cd81adc2dc4585ba2dfb0f9d89905eae5a6458995dbf43350f40516b7919112227b10a338bd7e8674ccbc408da19d7a4588ea235b8299a8f81d3c49c8ecfcfe2dd7621cfd6989720a7eb4dfe264648875e9f2fd1f2b78793f43c649768799af111e3f976878c94a8672ed9af90fe1fcbb16f1d9f8b787c16361f21ed7afd11b7ca225ea14992ddef43)
(k 8 12 0xf73fd05046e6af7889233ddfa41487bdde6a90f74163611548c15e648c5d8972a6d32ee872f1230509120686f77eaf4829ee3fc2052a669fd0a1ff0506f5db356e14af34842457b053351e1024a9527b0f61fe5cc14cd33bf437837c142a4def733bcc40848c157a8fa7c0c23a8acbde62469921e53e46b7908919fe9921e91bf41772f22b05938a57bbcd7a0f78883fc14f779c9c5bc8d0f7c8992dc908f93ca3c125474def722b2f798954bdfa1ee5f4c888a428b1e64749d929fa7947d3e0701)))
(br 71
(br 155
(k 8 12 0x14a8b052a2c5292aaf3ae2e1e646636a54557b051d2ff0ff7582964ef35e88ea9515222af8bc048b91649cca156d33bbe42ada6132773fc4151d3b9054762f2575947444bd32447491ad91d16e9175c142ad0533512f98dc345e9561f2ab2f4d62960a295d2414416730d1561cd4ae93a89d20aa12364451b668e912acd8ca95224c498aac4f636828951b48b88a9450956123057584092245ba44592a5ec154b1979836aac4ea9455af488a1a3a62a6514d528a54587f55915759dc90c660303)
(k 7 12 0x3ccff3f505052bf62e95121529fe24ef314b1b82855a5c97a0aa57eaf453482a6aeb87852c9cff43d7a20a8ec9d0f7c8879fca5a5c8c852a54bdb0abe2f0112e3995e4c4f9878fd09acc4f955c3da62f51132464a2224d0e66bc4474bd44c145a84e9435943d1d8292a2d59af98d9050a13bc744eadcff26a242815bc3c335f22dc789233582c6dd70d))
(k 7 9 0x549571104a9fe370d1ee7f8ab444ff80a642bcff20b1b8688b46df2b720a24ef945e02f30a92f441637173f8ab112a90f354956f70a52a637059f852cd51740448622f757857aac48512464b791aedfee9)))))))))
(br 105
(br 137
(br 83
(br 124
(k 6 10 0x21c4588b4395e8d10f4d88b4392b43c1665f1155a1441e024450610283529012955615e9d9078d98c31a772b22d928f27a4ea3a1f48129e831570f03ecae5e2ae1e5952b04235118086f26d0699)
(k 8 13 0x648ab0df296abc46ac04234a5479014c9823c4eb305ab051aa878f1648d580852ba4d53c4235d21f49d4748d6ac049494a6a91d29418ebe21ca587b54b30745c84959073189d82887c1d354390103798e57076490120243c6f4460b2b4caa43063a559726a8ab88852ab49188b52b55e2040ce5aaeb0818e89d3541fede819cb060a156ad3552313255b06021e26f1fc64abc9506aa344b4d68178cac4895212c9140bac8889ec7501245025147490b1d2021d6818e9643c4faad0fe91468911aa591e2ad52a2e0f170f73c622088bc67a45a56c94783c5224d5d68d3255a21e6d10f45c0523117152622063a4e62e2060aeb6ac347486d8892f4b874a6e2a4a46383846ab59220b3d44447502910818aa6d3245c4d4993044aa3cb626445b053b0523613ac18290f2b5d33b528ad26481182b9040916c12c88b56a955703))
(br 77
(k 8 13 0x14ae935499222749aa4ca6aa90c95ac34888c95aa4a4cbe46a9054c8b91f2869864abd1d2568750eabd6a820a8f52aa49c90a3c55a2bdaabd3e8529569512120e914795a6aaf64a32423d117caad6a2543e8f740929354dea90691cd52354de2b4febd4ccac549154755a13d37aa448891379053faf53215aa515aab14a55a549a921528de1bd92bd928ad2644c5014455654a3c2a5326f5ac0c5692322aad295aa10ebd1d22f55a225aa889f2ab0829b50e414f93a9aa56a964a404891028288148e0246c3395b2f7fc5419cad7f8ad8885ed051182a9425f1d3f93d11f1d5497af94cb1c1864a4c8e920e88a52991073dcded513264a3d52222c911d47a656a206789e4435e2759d44a5117892e12f0d37a341e33b81a942352231c97c34838c91be5ef130af483a0281a655a8b)
(br 85
(k 8 12 0x4e54a7fa5c5e8bd528bd3e43395aa58b96a4c9fc255d26aabc578872254a294af8b88088d182a18e8475834f87a1caf10e468f16a95aa530b1c40952459014744a91b1513b1922481916a5748bd255031d652c5c53d0e448f152b1c8ea1e4654f80a2daa3548ea031740c22e9e1171d43e7af911223af94069e11d7cd3d0f5291d234897fb1d8211a1e2a54baf452b1c5ea6a3c54a8b5697c878a595852cadf23e57a1ab0114b2b2029a8b929656a92ba4ae7a8ebe45295a1b4a57c87c94b2b4ac94c23ac54a95322a440a230d13587a028ebe47c931305732b07520583035a86ac3497be4ad0951d4d3350889b4819a8bd47488cb4ea26b0356a95168f)
(br 87
(k 8 13 0x1ee0e1ec6f9aaa50d10156a0ebd0929f4b54786b26632539978f1a79254e6967b83be4838a5749016a888b2437b544066735548b5868325128f11a479053dc1df21f325092be4f707246404f67587583b547888d80ab57b671076a9074cc41e66d52673554a1a13a46c444f5424e91b077c847c1c83b54ad048c15016a8f983ccc41e0a7cc957a630e9418f91f48a9d67cad51e2b45489296a637ca3d92276f922278c154a2a47594a4a50537a55aa1253ea3c436021bde2ad1354187d4790737b557b2b1f20912357af1568f17489521695bc413a7b80c8ca4a8224672235e2eb6a88d16c789aa5e88ea0248a051a7b07f9583fb55d612235602bd3d94c3c4d51933d5e87b29ed512288a7b4b409ae0f171f2294f93e81d5f22166182a964a748f112247af4a55688d48c21d431522a78a95aac7)
(k 8 14 0x264f148ab417c9cc3c4bd0f35c158224a88a5ef156a9421c3eaf481a027ca65521154c880c557a7d56899494828c17c87c8df3b24b0522299338c1444f73c55a5b17a2d6c12460a3e505308de6b1e23060b0b0bd789f242e0a8b52a3c5c88f0f63e52b478b90b93d9168f5ec1ce90de444ff4183e67a4ae227d25a8ea451e995483c57a1731d8b8f135c1c828bd37882aa4c722e22254c7122bd92a3c444a5be68a7f90b63a6425705789034ac8ec5d72e92562660620e2e1fef940d1728b2b4a823df34545882a2c22e0a6b63b054a1f43eb1c2455263a64054d15e31740cfac908b45de24043da1622f2d64bc4fa1e2eb11e7fc2d22bd10b47e5a3c6061221acc28abc57a63a955a97)))))
(br 131
(br 87
(br 94
(k 8 13 0x354b917c829f2256026b0be1aa954d8ad256d535825d2ad5256b90f67597c4e9224a89d246026b999bc479fe829214c5f248e022ec789aa5c921479ec6ba78a9a3cb917248482a2b534ad1e5d10178ab495902256972ea46d5a09f45d92e274f6122d51312549186895a45aa610714e9012032b6a9bcd61729712b2ee1a3cd72485016aa549fa564fd2b5ca44a63cc8ad4c7b192634ac8d9e6a5a56534787f1f4909d47b0b93552a354d66f4dc94274913d84ad2a7f14a125acae5227b11a4b87f4aaeca621c80a5c1c63a64a029d26e3564a80a444c65680a54d717)
(br 124
(k 7 11 0x529b45d9e652a5414f2b4787d11aa71e69578cf45a90f2ed1a18ca5a1d930d0bb4a94afd266869faff1e6548a5976789c420682789752a5a85da1c29d77173cd4a3cc8b838aed4e630a74cd1738a551b45117389925088da9d1a23c9311b53a1d520a135c5c52cd647ad48d9059591e79a9d031d)
(k 8 14 0x2e527050eb948bb3ad0e244bb82a9c3f90b0c27f3d85d23b0511b8eba526474c91c4648916aa8a4f63b370d5a2c04d60a18abcc35976712561fc875d895c744e9234535b554f170a72d50226c86bfc4ad1e435174ace2eb82874c850d22a789763c5e71724209395a3c49ab27175933435ff054683a69a3c5e682cac408bb3cde3175289b1d70f20a4d93f85c0417c5b14e7e21c75278c682aec3ae1e5dc34075909be824054e928aec850d3c5d621e6f266a098d293ce632b12b2565b5392b1e6eb2985b18c5294d763c5314ad0135c5daa95031a051e14d0e2e42fcfcf63ac7b1269b42c355724ac844492b2b0f61aa5c94e4295cccde1d4bb0f73f11f2b10e40642c93e8f33249592b3891d4345d40a4c648eb868712365d9d6d59fa1d4e1ec475729303a522d53d8b94394c1d65db550e49a9e2ea9)))
(br 77
(br 94
(k 7 12 0x3c541040d047ca64fe2949947cdc48d165f404193315692152c94354be80a4a27292a95d6265fe4e444b5410f4fd4b4e48a6f48c957305132132a92ecee2031d3ad2345a1c204242bb4cbfc30bc54a3541be3e164613fc957295)
(k 8 14 0x176d5264a50d55c81e51a64ab448b554e2431d444c9127055a882b55020f2ad15a5db55170d132264919e6a5458a5368a74845694a6a932295e68b09953a063a3545396a529921237ea42774ccc42d51a48532434991aaa5458a740c74f216a53a3453a94992525aae5d30314a2964a3fd321dc6d434ff1014c89921c4053321203053bc756a23a205014c4f28d21c5da654ef92025c8b94056a538b9528b922ca76a87d1ff014c8d506f4053331132958991d6431d7496f11d4c5330f10d97a468b0c94285da2c5d992a76a8a71ff014ccfd0ea91aa1e2a524280b564a5a8f3234438f179a9494a362a4a778a1ac90f3325e21be5690a1ad51f2176649fc6f398fd485aa999890525280894a662a3549982cac415aa2a5332121e82c35d62427cd040c32122a90a5b0154a64484f94cad5fe95))
(br 83
(br 117
(k 8 10 0x13246d1947527051254548aca52a0f149cfc8aa7e8b0a949c3e0b2b11a4c94a6a8592963567af3408a5355e20819ca442a6366ac760b1725224e0a126a922e3a4a499116d50a522ec22a4de304408952a526d52cc161e11630454a3d2612a40d4d330580c848792243c87cad2612c9e8a92069623642938e82f916879c49591d2f8a98791e938290f2b4910de096a18e86f48a1c2444b8ea041233f4ae52152712049182a4dab0d)
(k 8 13 0x37a2e23de7030f13562e2ed4b4388ab54f111e78c0c9ebe5e68b1763cdf2264514e6f3818f346c6aaee2e3546a92c505fa7c9e67395a54408811032f8195211a794161a22e4b3cc8b89d81d3c3f8d6bb25673074d2e2e8284ec0cf979a2d4a1ab4b46c3562a274d5a58d546d520969ea034b0ff1b40c5c8d97646d521826ad2d17210818dc3431a7e458f35d89fc1447a7e42d6636f943c74469aa2431d21a2ed0d88a3a8d1e6a58184992225c743990525cac868639083fd8c5f1ce3a40c259dc73a790ebb4091112b46cba74c742ea9f051e65d882cad2646cbb43b5552b9))
(br 93
(k 7 12 0x4597a7f12e40cf91e3214597a43c941f5525e878af4789aa874597c8b8613cd17789aa4ace617d1f23f170618bb552e3c4d543a545e90d509522f4205aa970d54b8d54dd165f5281ad165ea941173f2b70f3baa50f1d05ac748d509053a4875481e287414fb2140c8b8a7c5d2e5352ae4528a52f452be532434f95a8bd434f94b81c43890b3f549f4b51ad0eff)
(k 8 14 0x1d25eab4808be7488b42c5f43aa42f55a4fc4c8fa772423552b0b54bfc434869e280af55a193150d5324bf211aa29a1c16486a44e30511d9083fe67214ae0b0111764a5552eb0a623abd3590b15a3563a8b2f81e317aea428b3e42a74f47af64a1e2911aac911eeb0d6ff4aa941652614c9611e6f494e63549312c731274f3fc204bd35602868939f8938b97c8f11a5e94a538585ec7c22e86a42d524abd8f8df4f09590bfc8f0a92f4b22852245ca92f602533d880c844e60b1712b4e60a6ac343daf5d6b9)))))
(br 143
(br 77
(br 74
(k 7 12 0x6386393f3b90a363fc92a3631c7fcbd1b90a960a31ceb80a647b846cd6022e431d3252c9e0ae90fa868910fa4864b592046f0f6b9132ff82833a5c29d566d24e559727b80b542062a3c437ae44c8992f452cacde4d4812953f2782892af4469aa6d26a2d4b99f9ec17af79abae02f313229daa24698c957a1194169e812564ac63a64c3311053ce9e92bc54afd)
(br 116
(k 7 11 0x14a4185696a5115a5a9e26a9b602494a1bdc788b593c143da46a6c066a26b0190a7c2951d445ee0ab8ea048ea6602237413c4b909f296825a933270d59fc760aa91ee7e8d52469980882a029954898c052555972c7)
(br 60
(k 5 8 0x40853916ad468ad649ab0d0495faa52655a354a526556c7)
(br 123
(k 8 13 0x29dab0d03dc954a445014cb1ca096a20286d3521928b54783fc9988ad4a5a1852c1436c042b4a5929312954e5acd5e69f1fa80905405321e26f5245f2e44786f4d5e701a786ac1442932535272e5ab01a0890c3448a43050de3ae6a2d31d2e6470192af45e9014c863952992947889da472580af55a18e265255ec04379fe29d03050de3ad4f0d6a90d1564c94ac712380af5fa1e3050b59ac044d602264d582aa41aa789733f2960a0df3f09f1bc5f8ec8c37bae02bd79894568b58892b20a409e33579879c140d2b52253e63c448155856a7ca90671ee4ac7528a91f463c94415114fa9daa105406bac72a488a03214c8f11e63ad33012322f972475591fe37d353580d3c1330179837c05ab4121a82a82908ad9d7352d2759732380c957a41)
(k 6 10 0x5ec94b508b4954a5c96a8f1561f5255e97253b549098e2957a9914a5e8a52f5fa2d4ab1fa92af4a0a9e31cbd4864aa54794117b253d8a917a7d18e4fd7b2529daa204c72a480af4929fe52c853241)))))
(br 83
(k 7 13 0x13e8bba413b95a7d8305027ea2d595895a7cb645bdc7993b117117b84c519a6a54558f77993e3dce9408a2a6f2f1aa9f2541e4e929a0677177e89f055cad2a4f89506147a7cb60e69f4e89912a2ecda27d3ac190cee0aa51aa0bb60c150117655bf45dbcc7b91e7e89748dab0d4090554ae423499808ad0a1bdd5a8d10255b561aeb)
(br 71
(k 8 14 0x31c991ee265d21ec0de6da68fa9f0fa99828434f6f7132e98eaa41edee82886bdd0593af4434f64687e8f66f5e98e1528697486a0b352044155286ad556b90bd7e89dcac90a3a8b828e917afd12a749fa92c16162f43cd1d82932a92424169e3f4908eb059da2d563a43a616f117afd24a7e845cd622f710b18333256909f430643259388b24a9123674aa4454619a88b90b0677054f8ae94f4abf44edfa22e22f707b0f73342d2b8e87b4451b1213dc964e4944c8fa7b24a5b24a1cd828b9dc158ea507d294b990a1a14f6aa23218589921ab555888bdc489830548418305484f618321a09bc46d7a7d115306429912188a362228dc8582b54fbfc22a808f340557355491540480aae42135928815aaae1aeb)
(br 65
(k 8 12 0xd52043a552992f5220f754b54435eead758a922e812f57222e95bf5051329d9534ed1675a16671fa276fd1d26093305959d74320a0ca99548fd5e87bceceb8b9ed4a97099749722a490a65fe0d590bfc95a2e74bf4458ff12a549033b4c87e98274ced0b37837cfd173dc154abb1aa56a162b4f62b490cce361aaff0c17ea547e8f64451779bdc222813c4f62751b60c143c5e627693c16829286ac74549e33b8bba54a9f)
(k 8 13 0x2a48587ba1b273da5c445ee495d221a7b828869ec6ac1485ba63a3c4fd0f6f70d593c157a9f12a1aa9f09f6ac760a27dd2bb07d3d87ec2c7b9aa569115a9ec415215ac6d3e22260a424461ab52022870134a6556ff05e8ff6a9ed2e2ecc11fa970206027e881829ff434b8e917af329e98b552a6108bc461a3a52ab555ae42e44caa5aa2f486bdd5a2f44755a6ac344cc848d9aa08b9abc45666b0179a54929aa475414d6021173579bdd56eb)))))
(br 83
(br 134
(k 8 12 0x9f09f7ba1e21c43a7e36f909f43e368d1ee3dd1a64ab44bdeed52064ec469926ad6dee25e26d5b03918102d595bdc569aa9b4b91b2369b7cc746486486492682cadf31b4795a13b87a5448d2afd415aaaf06911d43c6d8da34404fd91888bdd2e81428469b497478872468121e48e43014143b93620656f76aae43e4879220f1ababe9395c1421df2858d83c4ee4d5ee8d5689c9231b12a5489348939485030f1272b242379439a91d4088d1bc818b86f1518ba768195bddaaeb)
(br 116
(k 8 12 0x26282c6c7984fe3b117b81733f91c760246e0aa901734f26e3b23808296770f21e4ee6f1d7bc848d881404528ab60952122c12953f438e8a5475012029189f6088152d0e76294b914b3b1026a881354f152a2c8a89d205825c84a9e43ce3a8152aae9f1711544497a9f35468514c8ab27a0f28b1e26d5697c9e9cc4ca6c22d1e3cd17789574f26290a4a26315569052631513960c9521a781bc609228fa6d4e3213f2113e45b0490a067b3b52882a4c9a94f82a041dc9b4ec35a434f9aa0a8d1e64452140a957303)
(k 8 13 0x4f53e8b840a631788bcc15ed51e6a54a835502af182b91024ee7a4ed2aa58bbf408f79d354a17679a3a810a1205e64ed8288a967a294c190c0c5c860a0440eb609fa6bf65731528a945d0313f2b043a058252aae3a75bdc6085c8f32e502d5304123034792b27e2053e05b9adbe9f0314d9ca571760a967623cd50912762e244a58191740d02c18e895bcc95a2ec12568bb55d705111468f75687b92b03484f94c9aa23cad10511a9595bcc82a8a4ac4ad1b174ab555e11f113f423646f33043f646d55c8f90c1a191579c5c10ec112b79c562e27f4323c409574f81d2c172c122ad58bc143b972102a5d3d4348dab211f21033b11655bce2e3049dbce06484a9136f99b860a7c810f979a6cb913ed595bde3a43d2b3e448df2992b48289ac3c95c75f2c110514d8aa344aa66561ef1d047c1657157cbcdd701)))
(br 77
(br 116
(k 8 14 0x46e0a87aa482a0246e6a90a7c43dee265fa1332343e02c7242485115a826662b51aab913ea592c0c3cd0552887854a7d064a89f22ca6c3e0315156890fd459524aa953243c4c94a14b3f8ebf4528992564e8e973052228e86d87c0682207154445cc143688d8ac056a15e8a9322231520a6a9b53f27474458f14a8f14fa964b2b04a97263c8dfa14a8acae0a475150a98ac9c2a49f31e3b238085caecf7282948932960b2b14a80c84264817ea024560ac7879214d4d54145a9234ccc498a42484f14a83693ef192a94828a592ae6074f)
(br 128
(br 167
(k 7 12 0x3542ade7150f9938f308b14c7b2657afd91a1c264bd928d54953b26b150de47c760622ad57f85c8952e57afd0ea4c92ad591d2c24e066497a2f5324549dbfc5d9725e933236ac842acee4c8998783ad1e2ad331522a7cc9de6455273fdab050d59a9022ac819ec5597a4596b351d681478f907755bae1e17aad3f4152f98ebcc22cbd8e972d5379fef7)
(k 8 14 0x54cc73e43e4c72f51e5793f3e53e17b1d564f79184fa552117af7818eb87c94758a97c83de22f94f921476063e5117f8eb878c718e4a9ee90a7c5693e4c61e7f9de46990f94851e254a915a5f9f84cc8c82c3c41622ff3b8f943498c3d230f741622ff4f84c993254851d81ad4928eb8e83e9165a9328791827c8f92c0c45532ffa589909991b564227cfd11d4f89f5e8fa27d164456a853544697a24b310d3234fab423af94f9fe9910388888a7dfe44455c95f22add68f7bcdc2ad5a6a9321d4992ad1e3f45ebcc1bcdad54a8f92648aa46d59087c9d69922a27292933277c88f265d6f33560a1326a9bc55a3c5a932569aa2b4d54c4da23af37ca7c2666275c3def2b))
(k 8 12 0x4ac8dfed51aa4f97af3246fd075bccd5828bd1aa957ecac485fe7b89531dfa1ec8f3560a1055e90581bcc6489552bf4485fe2f60a3c45e94b2181b569e7d0bd7ea423f52a828a52f5ee1aa79bf4f71e7039b881b54256063ae0a7bbcc414f75e86b0d54aaecf752bf69e8b111798c713b4765ebd7e9110fd4a93e63a942463abd7b88dced1d3ac295214f98e144915ec9e0a53c326433b14d528a582a23271ef1d81c942edaa234d5262c9568234d62f5eead11d7bb569e2b45d91156a7c3de6a2b4ad8ad7bcd4c288aac0ad48bdca212bacbde5a82af43c9421728d9d6918284fa45354442f6566f7bb545797a1e55ac992821c9f98be424c9f7ca0a1d43dd429f929928f08d326627f89f2628d7bab4438b9819fe828ad11d4c66e9f7bc456b0d)))
(br 71
(br 149
(k 8 16 0x2a4bd30420a9f265523dc4bc157b2712a4163a207210954969a5e8254def363956f724b05a790f2a521206495417ea54ada16a090392c167607d4192a254bd31e4b059388d1e64c8a98e9cc3e87b9be4a3dd1622ca955cec2561641429c94549f53f2774a942a512127828fa936092f06f5ebdca7c1482a5e3f505a7bcd4a234bd2061f46182a16a54b93b49c2567614a408eb05183014364e61222405119890147582b555ae417480b257a17a4abcd4a1e4895590511a354a920557013e4255562554b25308fd3cc5e9262552552c1440895498789029552ba424e2a1d4814bc0479be4fa11a9522240992498f380be56aaf0a58285aa4e0224e1aeb)
(k 8 14 0x20b212f446dfac70c752c0c415524f98e818ab27c4ecf352c0c3cd3b52b1e4a6118e31c2f505b59059dc0cf640cff1273fd3f058d905759f4475218189931c445ef0311d60c84f99385caae1e182b52f48ebe5fe15654c84f975c045695e5e93e26b0f559922b4af27c475355c95e43dd6ab308ff1fe80ae4af0ff55bad6b0d08da169d93379a958e09dc94b6a54f9035587faf485a7c85b1cfa14f7ba06a53ad16060c2d0e908f9305ef1d182b92bc6aa228a890a7d8207755c742d4f755c45f2ff11d7ca42eb808b514a8b484889ee8db1c5c89da2d4b03748af2b49f0778e95aab0f775a2c7c827aadfe5c88dbe55e27b1d404ad75ad61b37))
(k 8 13 0x1014384a9d30b40cbe1fb1b40cfe1f4997faec26552608fd354992b5fe3047bbcc12585bcd1642d1d4ee2ee952a7c4f62e45d0127a90875a54c3196a95a26b0b081295fa80c5dd2af14a3a4b920a2770f74a94de182b96387f4b84a95346e0a7bb047bb5479a0a3f505a093b928f14753b1e3278bba53e0a5406cef321a5649780b553d04bc2e03210f93ac529d71912a7c93e5e94b2579892a2e9745449badab0512e43c7d18f2505d98c5d2631c4c5122562b174693b43c8a8d53c66317113254f9172768bbf48d93b495e3052ce8b83492af192bcd4ae9578c120a434d57b9d29724a60880b54c17b9d29f1055d886d64f70d52ee4a60c1441576e94fc9c29e6f608935d86f4b824d1193c94b516a7f26a888fd3551260c3d56b93acef2b)))))))
(br 93
(br 125
(br 127
(br 141
(k 8 13 0xa518ed51022054b352f413f2d1d65241d3d3349eca5325281468b232957b21089aa93f9e8890ea66a94c195895a9417e7b3f54896a7b2b0a59ec849e8b94494b354f85ca24a513d44a0d8f1127a4f519439aa2642b66a87548b38992fa1c4ca5441b358e12221c7938d857b151128389f528875457a28288a9483c84255121f6429f12b96a7aa92a229642bd106c74c8a712b9697aa92a2282a8ccc44d4ca29f6a8a6a5a7324c9695e5392d2bd272b06da6895968529b4a6a5a7390a7d83050a74ca2213256a1c9514156b362a21c53869aad34cd0d2528ac9c5114389366ab66af9)
(br 131
(k 8 13 0x129031a169eaa295888d50c62553e9986cb4958a73186714f2b4dd3f2121a7c89501d4713fa56232d9580e32d3043aabe972b296182a8d2e560854ad345352a5cc367f7390a4c2c73d12d534cd4c94a5eba45e8bd3892d514cd4cc36432309e98e2210e632f62a075829520a59d49996a0b6d0c73d4ac465612e39873438829d48717d2629cc69514a3e83e9824c97cb0ada759681325fb685f2852a672bcc18a87d172236dac182a7e420634a863538cd90cf5f333)
(br 151
(k 6 10 0x11125b054c923295d2464399270560c84356324fe220fa991199fb560aa90ad9692d1ab238c818e7f21266e93560abd09ecce22f906aa425f9f93f13321a9896b541e4cd9090196a66470d)
(br 116
(k 7 10 0x4144f55229a8925d8f1117a354bd8c96b10649c660b2717a153338a6973060a204c18c93514f4bcac418ab99cfe232d27e2a4ab05396a7cea1832d335020fb4d3353213f4d0ce4fcf433b354a1073f28a3e94b4d0538fe8a52c8d7b21)
(k 8 12 0x58ccf1f18e0be898687518ecd9595b2d12d95a7e4deae4fcab4283e4a5b1cad3f298a99354f6c71f1123362a52cdc14a83b1a7f2b33c844f67e9082a95f3d7c9151332d4f58e25456be4a68a596c8495c1417d526385f7ccf4cf332222674d2232d2322db2d88a560a4140af298cf2b96c4414d5e4c8959cc535286749d34256a794e5a0eb054645ca24234e6126752354a4157253a6a7e4224c254a68d2b5f2c12322324fc67a0aa44cd0ec710248a3280af62a13543c544a88ca7b3f43cb62245491927270f24452a107631d69fd4d0f2d8689bc5433a3e446572d10d49c9c88915abcce0ad5)))))
(br 117
(k 8 12 0xf909b3cc345ea0217a66a060a22491cac4a97a4a50540a6e1b3f1015e9f31f0bd9292d8092b1036125a3e881668ab5d52d52c860b2f2821fcaf0fe57c86520939097c7f17b29828af2f49f8a9204fe9907f4fcaf94a0a9386c1c19b3512f80af41e62e47e2af9558cd1f29aa46870cd7c9fc48d7aaf86ab40afac849abd7252c8420c9340c5c5594e204df03828ad049aaca58bcf453a5255c15f2c10bd45d0e40cbd3c8939e44a8df4f10e254aca1ea212687255233f86886a04ab27ea70915067e08337c5c49c93a467f0da8aa60ad5)
(br 102
(br 124
(k 7 10 0xaf12a4d54e11fb191fa7c45568508d08d88a555e11b115288d2144f6229522a133a7a36227155bcc8884bc440ef2786a4ce2ad22a0c639a9e36294b1a9f1155888aac5a8b588d144cd277989b8dc542f90693c150223715055d3ce253d3d41c458e46d2708193cbe1a99)
(br 136
(k 7 14 0x2648da94a7aac4d556af11a5284b8e6712941c56a5f1029b4c8469c4995588d22aab2942acb52fa652b2115e0e2f3558b915eab4a853e2aab08d79a94af40c5c568a7a7e975585f14f0710653c5f45a5d330d0a525e9faacbe12a992e4814d84c956529fc409bec622a528beab1be9f0310d4c81cd322648da7c5414ec610253a7a5d562544a93f3ba9ef312d1453699087378fe92ab54ac7)
(k 8 14 0xa7c5556e9057a04ab31e92b0a3418f4d9091740cc77e895142c715663c8453d029089097c7326c4dd1437c9c79d3d8f418aa1a9911ba4a4240d17409414852a1035948491d051b6390326ac756855a844c9259ca0421d279f8a6a6a5fa7b1de614240c5c8cc0c4653950b1c0a6818b96348d1b63d05fa2054113540c0c4c9032174a94205422050331d4a2844951b49ec2a5798ab1572120f0d07f25e4e49cd61bd062066f1fd3641c83a5f0d40cbe8127e20e4e958a54db1d3305)))
(br 147
(br 87
(k 7 13 0xbd326b30d0a182cac20d23a7c5c2f8a5a7b150bf059a85ec54174be5c9525ec167e2562e0ba27ce31517b2522f3d24b057cbcc435f220d7aad08ba57050b982a3495a952a08d8ac8449921299e7054f841c5c2352b152569ec15f2c112b1e6a95293523329127051159abcd3e2953f27d7ae9)
(br 82
(k 8 13 0x12f05ca7e0b2b10649c5c82c0c7ea0a7c87ec5c9ea4af95092f1259fc160231c9f3e44e535b187d2f67f012ebcc9688340dfa08bd06367f4a9052373d236fd4b5524dd1b5e84065afd10e3fbcc3f90f1b63a644057a4051b7c8fd494f90f343c058ead10e27c79a064a45dfa27f2580b540ff0327ec620b4340c8ac8c27a5ea060a2062a80bce7e4153515a912569f93f418dba414c7705347cff2b0ff174a88297c6a9be064f49ec144f557217c83985f8d97305172e9126398755345947ca679a54a087591a0a799ad3ec1)
(k 8 14 0x121246bd15a6ac3446de64055af922a46df32b286264ad3548690d7c8d582d0d26264549f25eab4d51aa4057ae99186ac1482af48dbe5e73f046e5f0d3569a4167e46df246cad264d51325e9aae991c0c5e9016a932355020be993542fba646c71031f31b09586c8d32455237e901454f91f33d1f29a90305799150f34550305405aa254639aa4097c6ac05d29f11a0fd4350a4c90d455aa872020939f97dab0520a4552d6aba5522f431de618f25aca1c6aa1b2f3a55a46cd526a356b2f31fa799824048dc35aa95102097430bf1b11b2fa4cf36a83ccde49b544aa05830508ab1e529a86394d1b102c18288acb51b6aba53e9103a64660bf4799d335408f33051a204f33a417c799ac205fa4acba4694d3ec18290d103030974aaac2a30d9fa46a92024a487869014369650449a5c95b060a25d2374a7daab9)))
(br 92
(k 8 12 0x41c3e85d1d32322e27e0707305fa3a66a811363f45d4b9822a51740d0d24245c3ac865a21e1a9f83c444360e255828d13626d2a41cfd5489722307232c121c96ba53ed51aa255825348d1832d889d211796a228ca54877ea9452921536221b5d22228ca7c236228cc0daa09f2a49fa568ba55aa13f2113e15e7595a2e9560c4421c7d055cfcbe8118e41d3e7588ba65a12e8d09f21e23071074389741d23a892f81b561a45c839829f12a304874fc4421d5221d3ed50ce4658296a95fb4f)
(k 7 13 0x1028690d46c44919234685d23526f908691af4244a54f845d4b3d4bd0220e52a1d5226d2a12a715ebf4529024f88754888a952a0714ac557a2f441ce28d10280a2238a55f2f311b52a1a54887454aca470d5eab41e54a4f9025352914a46903174a8a694d80a9425a594a91b11908529033d0e24194b3cd2a8d7cb045493e243114d5024d455cac3ec854a2050b23290a9490c1d7ae9))))))
(br 131
(br 129
(br 102
(k 8 10 0x22c9b038be6463e4ba53c9b88a9c48d11868b54091b24688a554e990495e6f14584d91179cdc8ca42262f38b91192bc4fe46c4dbc54ea503bc948b5288b4c84a5d69da349922d4e13f92c3c5a9023c8b5264819f97d36b7088cfc674c8b51f28d11b210854ca8636465214944a91b2908d538674abe45291a19d2a48c45e22845093429a544ca4a9b08da6e99289424451d287295a97d023f4e90817ec74748f64947d33c45729f)
(k 8 14 0xd54342f44fa6646436226488d0b753a4af916a31b2445a64f2234bd3248d88d0d6b53247986a652a2369907d78af5d21330d3548132446cd591a2240cf42654f2123614e8d324538beb72661a6a925132a7409e63a9b0f198a420ee657493746cd52c8928e94e474a7e8a8125ef124a4953e8eb55e627ce91e48a8f1988d58ed747891d485ab4f09f50902789aa4a881276f1354f3254da947ea4a3f50d24274a7c5aa365216a29e7d0f35a9753e528a726c4b93e539374f46cf45396b0d888f30b529d027916a5388d2d53e4dc863a1e6a5222aca4274a7c3ca6daab90a74094a234d52944752992a2e5a92953a0453af4f205ec354e45519494ff3b0ff171259ea2a2d61b294a83c9fc60c3e420992d68ab0a043c8992d6c729242d5125475025cc04908d529aa50fac992bc65eeb))
(br 121
(k 8 12 0xe988cb43b8295e2954d91157c546aa025c9d705032c05d2949053a66e184776a9731d13607f4cbac74a02a524a4de3a9b2bd023acaf0af40a6daa1054dc7c4d89b45c55e2bd08727caf5c8a28a510e9f2be5a812e59a8089ea9d01282eb2bc23622cd10e75846a9d5e1029566ca42050e2a4a77582ea9d5e4054ad58a96321c952e43d8814392a2f45e9e42f48da2a5a9529abc9289286bad9fcad926779790e26294c546a993252c2b8ab25395f2d4abac24a81122929724ac453e1dc812543b92b1109588c954acd78c5c928815799a0a78ea6c40abc205322052acd948a749492a9448d4e8b82849529974ad92abc2d4be389294453d4ab35e2f9)
(br 145
(br 124
(k 8 13 0x125242a743492c6c7ea1a494a78d8bd1e56e22c438f2a75692912a2561f0d12a90c6d3229d4512543a431b8ea6c10e4ca9ce64c5257884fc9492c7636a512a4a4bd45850878c9512295024a9842f4f22948150a2cd6494ad4d90d4f53147412a715e87146d154eaf27a1362567b210fe388711850e1c67a304a14abf53226d6a09facbf545256a7c843f521b1a673d53bfc2653613eb50b514502992f87f88b5ba64e214a8b45cb50a2ad50e4fa652a12a9f294289fe8d87b0f73d7886338a3428b333c89f8da654ecd)
(br 134
(k 7 9 0x2f4d52642f4d5458bd28a8153abc6aae4144a14cb348b8711757227d9a2bd9229c8b838d154eaf5ebc41ab3da887990895969290954c93e2dc994dc856a1ab5114b9884ab56a32d13e15e5c99b6395c854eff)
(br 139
(k 6 9 0x14e4387ed8ca73f8950e260a1d3eb90f13f853bc53ecd1216a93d335fa4849514acd7882067afd1252295a2f4c288bc490a7a4ab54d6af)
(k 8 14 0x1aa16a9f5cba41334b80bfc5ca029dc3c809523552a334952f64a294bd4dc5799b2915ed5458731374a4fe3353e9b17a25a7f4abfd320ff5ecbc5054a5ea526a9fe9514a4cb354efd0f62f55a276a53345e9aa2f4d6af459293356a4ee4a2529514acd1febd53bc425b013e9164f496c053222c9f2f54e2dc9914e4cb55363c4a68955eb543886a9ac1e5aa9b4588d11ad51aa18ce2bd53d155e5344fcf45a94f2d5c8bd09f254fa4c8b72354f4d0e25385a9314c8fa951325ea9dd20e24caf4528fa4cd360229d732d0a72c6994f8a75e8d52f5e33d7f8a5053cb5d299096c44fa4456a2954e0a796ba5329f14a2d53294896a9a9ec452978a2d9a14a4f88b27d325c827d321f4815ecb4c122c3fd7a7953ba412d306969f0811c49996af5fe15ebd265aa3048b9bc063b21))))
(br 153
(br 124
(k 7 10 0x1fb3b1317ea4af113e8da224bc8792d14495318d82864a730d653a068aaf12a9489921c2662290a542be2290a9e7aff0874c85f4f87fabc8ba945aa7c3fd3e994a8a51058d9fe1ede28d0f2990f151d113fd1a0f2ff4c98c528794c9cd4ecd)
(br 144
(k 8 13 0xbf3f159535e29f47caf23e6a85650ed527a96c446aa5b4d4a69e0534ab550557888bc5054fae4126b95089324a4a9aa1dd732f47d4a54852cfd4e4a45494e4ab5441526b957bac4b911264a54a852bc44bce6133293c69e4f14a5f4584dd4a8b2555e4a496c4488a52b716e4c973054fb343394e1f45297c870c6a75e8a518c5a8c635a1c24ca6af0e62bc579ccc6a74a8712646729c6b16a538990c26335a543994ec10999e84ccf46694e5cd844cdb65a4f4334754a8755ccb5e210a46a5b4d808236da2352a672bcc18a9015b5550cf1f8294d3eff)
(k 8 13 0x454528c9318eb2bd26951729ea020f17fcf62a5154d28aaccb4545ff3d88a1c538af21daa52ba47587b7fa3f0514e2c905759150998a9ac8aa9dfe3c4329616aabc78bac4165203ea551a9f29e2aff29af42551f27ce61dca720a9f5c87325288a0a9f669d61d32912a66c441edd6356970557849882c7ca899b114ba54809fa4f6221fb2904ca565b116694128294a22951412ca22b90a1a6c060a9f13e4a84ccf4cd19a95889ac27cd610305254f6265294450539866bf5010b28fc144f52d4a99b1131a9dff2b1d60eeeb97875a9c3d8a77599af114ed52e63e20ab91025c9e2cd4f88132464891255aa6b0a92f4ca12a932225660a9f5c84692a5d20a9f6a94d5f17)))
(br 73
(k 8 15 0x12d47496a55050b52650e16ab92bcff4aa0b0d09520ab94f95f17117789aa1d29f4d85f27e6ac063a27e5f1829f5c85c9f482a2d5e2d4990b929cfdff2111d8291d23a1d31d2f92a5cd048e8957f9055cad5259081025f5aa4b1d869312647fad44753626d5f257c89f0a521cfe4fc7414cfe485054fae43888d4a9055cabe2f1b0ee4f873528b509f2d4e6775c854c74b9094a3686a66629524a3a56a9f4d8d51e2234f27123b2521a45de26a8f94a48d24ad5a2a5492a2e74a0a549174aae492a6d5e2e43aa544aa641a52a2542860a74a7d7215c5c92a7f27e4a99d36b57fcac0ef1d5a90510f1fcaf92a5656136579f499909052520b9509033f82ad44aa661a21a9520ab90f14a972af08e992713f9de2eeb)
(br 161
(br 49
(k 7 11 0x57a6c9f13eb915e9513f2121a4f90e2225f16e64a229f4c536669214044ac35d69919a8691d506429f90d26c4fae42ea22264f95bb34276d5408952357aaf95a9c6489f29d0e28446a9c88a7d72132a717288a7d9a2351108d53a047eb255f17)
(br 57
(k 7 12 0x19a82a9c2d5d229e0ab91325aa0b01052ba505266022d5721330553aa44f652808a525250a65fa43ceb8292d88a545290e26c75a9d32294b912d88b340f30553bac5291aaf4a87b5aca091d82c6c808b55cc2d3f21087548eb4a93e26c54a6464a545ca7d6a2dc9da0a8121c43e569920a96a369f53c345299a11b4ab356a28aa50f2cd090a7e3a0a29f66c6d4ef9)
(k 8 12 0x14e812f4a92366a8d574a7c216810bd2fade7e16a950fea79582652b0d12116dd2813553e9b22e2032b485176a92b29d17789172428ba9e36a5090b553e0f72b2f54e3c44692b1b8babc29cb714ea5265f216e7ca6517408f944488a648d9e2a54a87ca22445330d0be4445aca52a814fb344a8a740853c343f95f17469210ff1752905434879055396b2b45c2d5d214a5b55d40c755982c853eb913d4742667f0554882a9c9990890b55010b5c854ef15e8b723446af482a768116eb514e54882a42a74087f4aa661aeb)))
(k 8 12 0x14104fbfe829484fa663ae916a474b9a0c14578af4a8ee254b90e24b5313352a990cd33ad53e17c9f136af45c2c64a3a8289f2bc95033a553eb507125a954fa66170d16a4c898ad5414a92112a52932cd53be44f89b11d5e2bcb715e951724aa7c2844757a2e82101409011c5523348094196942ff1929b4a9fc668e225a7f19ccd26d2a9f4c811a957f9927f2dc4a8968ce957f84a5fe2662295668810ce96c45729f5a89913e458318feff4cc844f5f27913b5295e3f52d24296c3496c44948d5318c91e4a14ccf5fe951f22d4518896e1454a25a50a7c954cb354f2b)))))))
(br 143
(br 65
(br 130
(k 8 14 0x16e60c3c8e85bd36773f18231c80cb4c14cc9c2a495a6a7a7e8ab3562a294cd9091d3fccd968e912152b0452adc5b9225299a4b5fe99aea2f6310d5b8e915699354b7a68fd3a45eadd4a2baa0ba4d59f8909fa8ea4ea52e5830b1fe0a69fe5663aa7272a66391195a42ff1f263b35322945b8f918e5ed4d332704854b534c8995498eff1123e532cda0819ea6a53345ce7e1f299306a72792c6c2dd567893d17e363047ea6ea52acc7938c12a45baf42f474aa54aab17a54b545bb1e3a0a4a9a6752bf4e93544ab057231c3c4ab7c98eb7668223150c250d367ac70b75292f2b0fd3a4d5548fd5ea25ff33)
(br 116
(k 7 11 0x4a53b17a22d9aa2c2c528a54a88ea641963aa5548b72ac8e91d91a658e2165b8b791cc499a4e92a9493a5b1d5ec044754a475294c91d19a8ea658e2624752591a6c4c8658091d4093b78a957afd2a6b184451d5064e96a66561332d91896a6454d522658f418d8296a695aa444aa62de56bd156444aec749eaa72d4cb1e66ff)
(br 102
(k 7 11 0x21ab744431e362650d31e22ff13248c4cc461a11d1ff4d5092b88a658efd111559fa568a512946a9c46d335293346aad6e10d5365699a86b73f4a08c7918289548b99c44279154351133a66a0c6d32f9)
(k 8 12 0x63c563688bfc13291ab58e266675ec04a986154e3623699638b98bbf44c8ad4445cbf6462b4d5759258dc3419d1b7e8a719c53d0d1b5691b60be414d6397ad546dfe256b73fceb24a60a95f244499a2231e36ff17286898a2291a658efd1234ccf61e2ad3f511a18a560be50f3d0f9608f114a60c05aa2e44eca63da94ff7e852bf426662f922a96bfe361f31b1f2c113380b543fe9a46cf186c44265fe5c8994d8f945d4afdac8888a560be4182d55c9113e51752bf44c9aa0f933cce2218f3322a998dbfe7a950a55b885baca56a8a526c4d4559734d52b044ecbd52adc1e54a2574d43572d58082dcc1559e28da95f22c72b18f3325629667110b9256a5b18a7a1b63758a514a7909952a5666d50a5a0a667cc6dff21))))
(br 77
(br 121
(k 7 11 0x1115645396a95414203271aa8dcc4b936ba44fde287a2a82a22cd111ac8990998aa952a14a6a9333f8285c9b4d52948e92a809733f74aa4404f127e6ac748a8378be99494d59fc9e0a4150b1aa4c5e30174af49399a1e4a7254a0b34668817e89993c1652495313aca0b35e224a4960b271fa92cc44456aa0b3636f9)
(br 145
(k 7 10 0x33516fd0c74399aad21a638f23f52a4347ea22f966a643fc476027eb1d323c496bfd7ae90ad1f2994399a23b013f5d3430bd7e8c718e8712507f0163a94788ff25b0174af55a4b4fd404bd6a9150c78a953434c796c048abe4263535ea1a434ff7c88763bf5332f2028688ac95f24d53f24a26602c721620602bd74840932c743463a1af122a94be59ab7)
(k 8 14 0x671fa749aa29d014c94b2f1fa7490540480c35321bdab6b20a7ca02b71f210d4ad114cbf505098a54cd4cbe6d71b0fd3a4d520299202b7988e92dc2dd8e9952c2c7e9053f4f9978cd5b833a02e93f6161d26a99cb71128a889455e22660a335f31ba09310c97ea0a7cc6e4a3f44aa029919a2544fb35fa6a9d2534bc33622404fd52a4e6710d335f24bc52ba602b716e13e5319c90ac696ade6219c7499ab752c2c5ea0a1f2954c8953c4255330519af9a08fd414f992c6ce7530eb2de566394d405053e53e202828cd7ea94eb3e4e612b7ec742660a7eb3429c9966be44cbacc743)))
(br 83
(br 121
(k 7 13 0xe945c88982549153062e1030f222ab7ca1c4a9119e88dc45d2828808f274a0a8b0c280902a9a6443e62955e89523a195fa88a1e2e10eab10ef12631b7ca9474a0a46d52182878bae43c57a808a698295043c3cf260cf5f2eb)
(br 145
(k 6 9 0xb719b0d1aa9d8d54363a35454ba5721525eab4c175c04668cd8689514a4cb3656fd0f152878ab4c1758ad264b766be40feb71d8b74f8e90997c8992b57b2f122b7318f14b466bf656ff)
(k 8 15 0x1214fbfcf906aa22952948dbe4c17f86094a951fa7cb34ff2b0977f87fb04d54bc66a1eb7398cd0539dc1466be48a9f20ba4392a5e9f27f39bfe375324246e0a46df24adfa3f63a304828977e98d724144ad4afd0e61dc7321e36f96690d21af90f960c05d74304a97a90c04fd3e46ac74409aa829fa7cced4a15a60c05d63f44fc143c8b745838a2c79788a52349f26636f96683dcac9f7f86aa1cfd414f91aa829fab920a444b715a5bbc44a91a4cc6df2cd2368a82aa7cf621c797c92eff318ff0a54ac043fd83050eb3fd2a1fa99668cd2945b9323dd34c182cac0c12dc99a6a94d5808cd82c844142656f01256fd529d614d2b7faf41fb314754a7592b1e421c95a69fa8eb05fe2144ae369966be4e733)))
(br 121
(k 8 12 0xb941492ba45ca3a46e4a872664450592b3480a0a21cde0658ea951620288a54475721f54ae924f059faa482885bc43c5d24a89580d3c4a9fa8288b1569580ccc4c50155c954a0ab4ac05d6bd11d2922ae024f52b3315678a37255283c89530aadd6294a0a7c9514a2547155a2d9af909f35445aad0e1e478a546a8f9565e211630aacd58ea1d4a47511222f1095b1bf5720f152bf42e53e4555652c4422b634fd564e5e2f966814b7d5592578be5d717)
(k 8 14 0x1cd33565013a413ed52dcc139a6705080a7dd216e60d0d33829430e66395733152182734353f2343c743c8f1748d54393720ac73563a938ab31cd51d2809f22ae0b271014158e3f5011f29097c7e8c182c9d56505e33329874a7cb72a68d8e9858c117ab791a2c8292a20a23a7980a2dd23e4fd4144594d3c88b74c056e25690c05053e5833326a5ea4278830af5fa242a9c9e0a7cc94e6a510d3a6222465594ae913e8bb0491b560214ae93544ace6c18289f21c7314b25060a7e0b33044d8cc691c5dfab90ab25685a95163e56a414f921c256a57ea0a255f273a98ad2dc16aab4bc44a50b54fc148b95645d4afd04fadd6af9a19112228bbf44fc142dd3e156b7a492af999b342f61a25ebd7890d3e55604694d56f96094342daaeb)))))
(br 83
(br 116
(k 8 13 0xd50d5578f152af48e97a90bfc2f44fd7b1d828a57e93d4151d4d499af5ff1b0b72f69e355312e499a7e90972485ab1d809fa3344b44cc856e8da7c6a9214caa4b3a7e54d3f18e5e23a9926d6e8daf5ff23082c6d3e41498c3d7af31323c57a0d23c89a9e69eab29a3ccbd9abc49b88b5592153c7ec6426f15466e290cf5033b5288109e945029f1634ee7aa7936a55c8789729f12aab1569907955829f19348f34d78a959a2234f3f487a4617a4c9c6360bd3cc869f3d182445215bcdc4fa0a3f47d4084a93f4d4149ba9f35528429a479246815ec65ff03)
(br 134
(k 8 15 0x889aa3e5faff1aaeb1119899a335e27cc6c6695e1f2cd8789712f2d1aa7cc3dfe414578b72659af98d87faddd75315e1aab93342be6a26d927ccc61e2342aa3a43af4a39029908ec8502d5102488911029939addd60b9334af3dc14569314d8852549966be6374311b468515e897c3cbd569aa1927c9e56e3f4f94c88d897c6d0ef98e85ebf41e5f24043ca8af15eab49092a255fad5578f13f44be02d55c89b043d0d7aad242204993e4bd3cadcd57592b2567b0953db54408aa26e423cadc454a486398c3eb63f45c95f2195cbdfe3e47f8797ca659b2314f0993cbfe5e828bd17aad12f46e4610abd98a644ca544bd5a475315b84065f1d4c532794d92b26cad0552460a154911029b3caddd612e811028512140a0a9f2228d5c81fe7b4fa659b03)
(br 128
(br 149
(k 7 14 0x20537354789aa8e85e9334f0bd264d58ecbd0f398812ac879cc4f92ad59da94294bd5690f26f234c8790a69e54b214156e4bc956aa6c7e846a0a9f6a8a527d82b90957e8f15698224282a04204d6bd0c691a55aaaf1534095a25499608812f5055bbac4f8a5265054a8bd0f7055b860c14298f6956a8bd21f354142f6471d9789526696c1622ff)
(k 8 12 0x48582485aa88a7dff331fa6092a9087fa1d211fe953d85ec64c15b84cc84f91febd97c8c7c92a0af8aa3abd03b88d45d163af99784be2b1d2e4254a6af8bbcc75897bcde24843d9e62643c916ad3065ea55588e9e4c148573030bd17a4c8c12b54a5cc0e5e097c76432314a75c0d6e12d8e9d6bd40c6087ea1d4b1779cdc5e9f21726ac746a8b93563b21919214ec5497a7c8d590cc45e9f214a60cd6422de0aeb878871e656899bce3a43e76a510e21e874869eb1a7e0da9160ae448dfa7998248cbd05346a55aa56abe2e24aa53ac9a9724ed4f2e49b928b98893f2acb98ecbc528794d84d9e56e06d55a94b960c860743))
(k 8 14 0x2f56e286af6acc4255aaeb29e8b84acc57a46c182875c95f1788bcc1aa4ed4a9504fd0d4acd95852cecaf24623a40bcd4a1068160a1c52a549194acd8bbf42f49f8d9210e69507b4fb36563544fccd5b93d336369f15a6aaa411b3cbc55a255aa10b3f1e56ebd91bfc7e9820ab569834f15a7e88160cec205822050ab917a889021e55a5ba6c2dd1a528c140bac8d8a57e93725622ff9e84ecbd1ff4d52adcc1908ad21442a7cb7078d356e135a7ac66d2dc7b88a347f94f3fe222448b568ff27d6ea566c0c6a98240c81bcc33606b71173ccb93ad02d511b40d4a9e840c5dfac19d8d53045b983030c181bce3a46c7586d8d983532224dd3f5b88160c0dff05))))
(br 77
(br 116
(br 167
(k 8 12 0x1112dca514a406234322294a4c49bfc16f019f8b94f92b16e4c94a8b14a8aa7c22d4a3fc1f602b798af4e613f212024acad270b172878f112a5cc852d7f892af42652a5ccadfa204a5102b7121a6b5417c514f84f9445b97d8e9912d9789922c7e25a7d0aa4765a815baf603231021b572809271e25ccfe1640552494f124b0b24e8ec057af319a2d43fcc7a68f1204fa2059a9f888f120479125789fe7d03f24af378a2d4a13e534df252b4378514f9f5aa444ff22a90b542fb1d3225422e6290a6b014957b03)
(k 8 14 0x10b46d0f21f5348480b1c4f8fd638d50f29f866bc4c735512b727c4f8da408cd3c91b1e4faa5819214048128a63a36615ec942032324b033f91b112c7878c7354809453e216bd48427f2780b1c909050f47992c0cbe99152405054f85ca7c448f2b726606b50bd204a5858bd35442de2a58183fe42a8a62511fa829512ddfea51059f9274c61e21f23225fe8314a950bd246c707d96a7ca24154b014c90b057c9e1613ea58d92724731236a587bf4528959391b8e9730512a5c8672dd1b418a527c4aa26a61ab2f12a97a649fa5a475214cade46ff1274fe164fe462e45e933312961f01a082e53e5bc447f9154f8ff5bc14829fe80a656a24c42d0341444a8881a0bf4f1040af52e3691d2f54b01078a96764445ecd48dd646ad364e1e2a566c0e4b2b))
(br 128
(br 167
(k 7 11 0x31d3222cc756c8c7cbcc889037e92707992c0daa1fb27455e6952465e9aa31c9f4c885b54991e4a74b1154b422cc756a1c4adaa1166b5688b5baf4379154598e99918a508b9a915a9af48abe5e60de8b0df512541bca55683f1bdaa4c9e6072f21619c6f1e60648d0331e5e3ac75d0c2157a4cc8c92852a2cc7a68c74c9e56e0ee9f93f45c2c4592f2569a5e9332308ea951617c6f3cc0dab21)
(br 155
(k 7 11 0x4153e818955ebcc2f64a22c3cd4b2533b54324bd9289f4588d5aa14564ff438d52948d22a92af65ead18e5ea06494bd90892a945ebae0ab712a79892cbe062227ec34952072f16e9792f98a3b219192340e2a17af324297c8c4a8f30312191bfd4a16f0d1fe9525ea91e625f055acaa4fcff0e72f33af5d699)
(k 8 12 0xc71026497a90886adc9fb560a1925ea1457b552a214ad438ad21a4098eb7052cbe06d53cc94919233f90d07921e62c7878f94f84fc3485a46c70956392f86c442470d9f90d27ed54f89fa5a4a91d484f32363c9cbe9908d27de62355a3e5214141dc5f869e56e06327cbf0d4cad47c864933258192524b155e94d2f49296a633b83e8bd40c94d509f3390348d1696a66424bc63a9492856be45197adc928af45881d34ded510d3551625f0d4084b51d90a958e993c8fd09f2be4ad51d629a4465a7e9fd4a994a92f1fc9f43452b1c90a22ff0eb869feb727e7fb560b2b)))
(br 134
(br 76
(k 8 12 0x3341e4cd98d9c3c99a830f93acfe4fa54335127c90f75c9487a5e3e4eb4a90f4be4a11d4c50f0f0fd40d127c90348dd67f1fa43d1b7ca7ece48d2723691a1657482c96073f4bc3e63a7587cc8c93326630f2fd0c919234f9319792f829d609f8da5f311319f86b4c4cd4f93197d743367e4c65f258192f4444c4ce5b92340e5f5d1d6255064fe476b7fcdc4c61619b11087639254f85f4592b31918cd43c3c90e50d9a50d2a31e5f237c88725e10e2fc8d8e7925675a46957f83399a19240ced2335a7c978f2669be074f)
(k 7 12 0x3f44152340e6eb724681b543f6162b478adcd510e6692afd918fd2b4d581d3c5e992204bd428bd56878a24a112397a04475294089dbc5927c9e4cd2e643e8612e75a44a12225e9028981c156e324909e40da8140e7e2bdd7056ac94469f24ac4fc0cff888cd1313ca355a0c6f9087cacff44c14cd0c998a4a193032f9e56eb5))
(k 7 13 0x10516f0305ecc4cd4764681bf48ea62f316e569aa79823a75a4f379ca22b724e7f92b8e9d6d58290526e296922b4cd25646c720a66833a952b2b7ed042dc4ab56162dd1104acfd213eb55fe19aad1163c92a90b560631c918d54a99b2b12a2959b037e8bd0f24ac0de74f0a519b2b2f5fa1278dadc93b54eb8284aa0abd79879a94bd1e4429aa9548407940c9d1d3ad6e4448e9d6816ac1488b360725))))
(br 149
(br 59
(br 117
(k 5 6 0x40c529aa5bc14669aa2d56f0d25e20aa56085ecbc86c156f01)
(br 102
(k 7 10 0x7ba7c4413e558c752d3e230316f0504aa7e2213f054989f5b8c752bf40e2750e2f9568fd27e4bc450512a5abe5565b87cc44fd0a13c5022de0b2505ca04858896eb54fc344fd3e8789f295fa2ac4456a9f0ab45a9606e9)
(k 8 14 0x49a074f1ce032f09f6a9825bc14549254fba42027e9aa9f4a875355d243ca11d2205822a640cf649c95aa9f0609cc60c053eb782c9c7ea0a22f2f8091b4bc9f748809d292a7c82a0292cbc1f5d30f398d540c4abf42acc75b92f569824bdfa535aa1ab21126918ab81cbe3b0121e7e8ab818d514d45bc46a9571d80ba69e0f627c6f6096f050531ee964764218eb73060b011026a9052dd0f3e8bd2370592ba64ea51fa829d216a4fba6be41424dfb172d65e2372f1d249501415829f1aa3a54b0f3990d09f86bc49788ba948ba7cab6094d2429f2adab0122e9489397bf48884fd34ab808a57ea06e9a79111354758221eab6ac0450a229ebf4a68eae909f09f92a95d225daa0b5748b5889424fe4a9f3d90f14399a2e3f64a9f60c164eb9)))
(br 87
(k 7 12 0x3f47fc84cd0fd4a8fd4097a0ff3dbf4c1354862dc75b066a22c6aaa4bd37c146a866bf4d52de9e484cd0912856e245ab05928fd255058bc3460885ccc87a2e8694d505452c82ad730f9ad9daa234bd14a7cb045e8529652ad5908b726e5cb044597a4ab560b0114a25282a4cab19a7ea9a11735828fd33556a54a88120a7fb543c53b1ff0537a95522547fa5c11637a060a7f92780887a368b78a957ae9)
(k 8 15 0x808a515663b34b98190514ae98d9d6088c0cf915663c164a4cc9c92bae7e7f0494d516e609ab4f80a964214b271aaeb829272e493a95d26f1323060a1824c9ab210dee9090a0ab7559e22ddaa584d51fc6f74cec55c9d4a2947e837a95d260c9c609aa74cec6a8d590d3d722644ca5c55932c71324a44cc36067c89963add9a19a78ab45cb04414ded575c3c2add24b8e95b8295ab211fa6ac140f633aa4bd52ba4de31c74af4a9202829d2a53e8c73551104abf4b73992220a96c459b0d1fa6692a404a520ab75e84b4df235488e96f232368ea223999a8963ba532ff)))
(k 8 15 0x3ac868e9304998290b48e028721a0998699a31e3b1b2330b8282b519a1a670b1aa568ad4c96f2380886a643356f330ab5c9d6668a5132cd5bc96061fa31d6f2319b0b04c8b933622ab33c0e9e5f1fa294b7808d517a8b9330d405d612a74bf44c97252c163623266a2c3554a75c5c5c844a659a7591b2768b52c96067f1fa3ac5cba55227ee952886a168721681ba426606cd568eb21a54c2c3a54a2b49924aa566c0cce206e904fe4e9dba606a521a85892a949981b356e6f0e97e91b27ebd23a4d63675c660a1d23a57b0b17a304d590c8e022dc5bc2d1b15b25868fd1830527a6a95b0d09550daa6095b018babc7e8a96a8a92f55a246a9056a7b0337a95d220617aad91ba421cca56c353227ee93ac24244aa4bd74ccc8c89974c0cce0e94caf4485d22245999c0d6eff)))))))
(br 85
(br 125
(br 102
(br 121
(k 8 12 0x52bf415f1b9f846d252fcfc4e542a563c144a8956388ba56af15ec75282fa2c7f14f5494f4ad2aaf04ad655eb1933a7b1e7f110be4a843c7d5210ea93993358c8717c0eea943941444bf3f45854c9cfe204a0a2295149829619aa822564a8e34f88aa55e4b44a942469173f27e7f04d4e36129f11469114a85d4e49aa674f50abd8f1512709925e57ce50215f3912f2bd0249a6b5138c6e0a1442bd267104c9348f95e8323e93a665f0af469c6c2818a91f4ac47cee2f98e1c55f331355363e57c6e22f9)
(br 86
(k 6 8 0x819195058ea512e1639fc351629e4f0da7f8191526696932970fe92a26a563c444e5150f212713a8cd4e21fcc718e3aa6432897289c622f9)
(br 149
(k 8 12 0x1213f47fc141ff213f50d4c8a10ff4c9ee0b3f0679092186919485d2414817ea5c4e50206757ac2817494925433c84b0a43054cc540ce41a04458fe63c860a0b1d25391064ad34cea104192a6757d05fa24a19d358aa041fe57c6e832174a940e72d638c72be661fd4f8192d15e7fccd2e2668dc7d4f0a5638184cea54aabc2be668d84b4e69520d8effa69030999ed06af08357d8c4cd5f4f0854a98eff9f89b0ff6353c9288d388a7aa5064aabe2b1112f47c39bfca72be361cc8b29c8199c97019e6f63819fc998678dbfc41abe22f9)
(k 8 12 0x46c81ba486a32fd12e8694d6393529f4d819633fe7f1104dc163620647d3f63c1481a95fa4651540c8ca2ac77493f4343fc0c9f8ff53e2ac78892110290c148287fa65f31b13240bf49aa2a15e7fc854ae9aaa0c27e4daa450b1c2062e1254099d8ea57e9212944192e4851752819d1b358aa05d2107151fa8ac5c8b93f82844d02678ab1c3389b31e0b210754b89b75c353226a86a041c5260ee6720d02997c89b2bc8c8ee2e5376312e15e9b7cc4c638f925d0a25caf22cc73dd3c7b9163f87ca147ca647b6389f98e7b57a0c53e7e44c8aa062e1067b024cbf3f40a5e1a2951511f26ec6a7cfd5208ba7ac73d2bc4dc6df21c53723e831f3136399e2339))))
(br 82
(br 87
(k 7 13 0x2670144c2755283020a9e99d02838b98e19c27683254cf4118e4aa85119582f4c7ac99c5497a4a98e5380bf45e8a94564211733a06724dd25093338a695121444e68a86754a0e564ac651061033953e2e496566717a5380ba41073d7c9012429c8591762a8345880a2d8ec1081438bd74829c0485c452a0c745e2260cb515898fd414f9284c12563d9822548729c064ef3)
(br 127
(k 6 10 0x1113a4bd2422a62246d2174a0c0f94bcfe22485d260c044f5157cab4938ce27b272a4fe4cd2f2b09544c96c06224042674d80c15136088ac4d5ac7)
(k 8 13 0x2a48ca06405d629e268b1273ae32888514ee4dc860615af940e269715219dd63ad3344d2e21c67638731f2438cea90a799856c05d619c7cab6268b2c6998ad89a5c404e6116ad89b1c7f1f0f9484e612f80ccc80a37134588ba7f392c222e9e8f9054bd2145e4e145a194c939fc052e51c484e93389e96583391d20f24ea6e5e3a4a693ad5a7c06061fa60c151114f829053386a9834f89ce47e9aa41582356270120a2028a94782c9e9ef36397c2a656638c12a4c78085690154c9c80bad264543064ef91fa6a9d2a94188cbf48ca2ae9058e73057e8f956a8511063d3441cf53274c84908ad355ee74c06060a19cab456c0c81a044d9214450680aa48d95a10680b54ad9aa2c329368c8ea356023e5151ad5ac7898f931c415015495944d056392f18e56c4c8a9833d2b3057cc9de67f)))
(br 92
(k 8 14 0x5e93f1b1fcaf106798fe1525e854ba6c683153331fa82a22f357827dfa469fe06202d517a40bf4428afa7c44db3f1aa398fe3f55e1fa6a9fc7eabd3e0bd829057eabde68921a4b442c367e2569a1032d0a6a5b2b4aa0611796a42534fa349990292a422073549489cb602bd7489f09f40c142b28520602bd12a40c45fa4351f27f11282434e288a7c5e93e11f40d279aaf50a49c1e66b3340d2b016aa5c2f4284ff0d6abac8288d24c97969fa8191148446ba41751214c555478c8539dbf5021ff5d119aea5a81029caeb2889ff2146c153ec1)
(br 117
(k 7 11 0x264d51f2c10a98d925206d58a91b2a22533f1fd42d586d1c2350d7c9213e44b6c24dc14829ee90c353204590b3f1fe1aa16a813d2653a052140c2367a2360af960ce44fd1f3b90d4d829a96c86c25f041b0a3e7726e5e5650312182be583012062a280cd4564fed58690d085438873dcd3015e834cd424d353fc4c225398f88aaa27122697c066a21b1b4bd26435157fa1df2ad)
(br 127
(k 8 13 0x1213e50d27e90a1a7cc0449e1a5e927455f224f0d44d8ead07c959958532b49f9f30143ccd2e4fd2b4cd5e44d2b4fc50d134bcb441482cad21a693d12b9ea55019f9f3330ad12b0199c558f1127e4b91129b1f50d136392b2225497a972260e64bd34808bf3f88b1e6615f330c73989f404754bd3642e91338288895f33908ad7c9132271525a898809ed5799c158ec11359fa4260857cac4a96327b33908691ce6a9f12a9f982c727ea988827d32890734f98e4ad527b0734fb060a089aab1cbd1559989e89542cd6c69f18e5eab62a2a495821d1334a36aa8510e44cd293ab4525414a84697a83aa91356c55f31b)
(br 87
(k 8 13 0x20c40953432029a98e7cccc5493d26df31307b25d154088aa045093f40c9c4a95227c8340d660a4ac41a04112714f88180d657a2a44da5622fd17a54a6a4084d4d245eb2834482673580a3427d0139880cd45541a062a10280a5c2358e80c562612e8aa049a9024baf68ae908d4191320cacc851605d206b3054453e4f441827a4d1129a35f20833e6b2a1111398678984aeb30528b1141a358ec10c13e63657c9ad3e2a0819f98305102f917a1033f8284ea4df2552525e92b10249cfe0a24aa6a7a937c9251c54d45489be5019a9a48a8958810fe449766a9f1424ab1e0a2542665f8aa257a12b22b4fa68a19e9b444af5f35993874a0535153111024d44ac451a254715ec544451ac127a4d89d2264467a8d38901444714abe68af3)
(k 8 11 0x1dc8aa7e3cdf26740c9731c3992e25e7e264d58183ca029915980b558e5f13222b016a8829aa6d8184cc148aa7ed5549214158e2b280ab424aa69b49d82bcdf23f4991057cbcd027f21a504f38a8f37c8419e68710280a56b29083f8a133cd44fdfa4ca060a7ba7c3ccfe6388b31c7b98f011026394f80ba46397aad4b850c6c8fa027995a8b15a7991b8fb1e2a046cf6668dc448d98ef32364cd164458ead7c91507f8dbe41f32f4b86a903150853693a1146956be4ff030f93f874a37152222b636f98fb1d3713)))))))
(br 137
(br 83
(br 69
(k 8 14 0x294eb30452bdc528715b9821a4479950af9182485053c54a4850d4d5d6020a15d6b7305f30f0d58a9f2608e93040da539aa562dc8f32ccd19529d70103e50b1b3049ab55d60f25d194690d28f43c444cb1f52a0c809016084eb05f244488be59a1394961eb713d475f2c123a1430d87b55d6404305f24ac27c06072f0c12ddf22de031f2423e5826a84f5bc3d4a590bd256f917a8b96f3c5f2f743d4a0f125b01a790f454f19eaf44a5354969e21e710f241182652a6f19ebe5d6f3202869e20bf0d2f4f22f62a6084066a88927337c90d4d4d50f13c9013c4e2bd0e2f9759033e59a0fe3c41066b0140cda610c14c60678a0216d377c9e54aad)
(br 129
(k 7 12 0x21426d6e2149b929d279274c108526c9d9785ecd5d2889830105ea94fe4e89d6087cbdcc11d6bd4287f4da0c3fdf219a26c693350af9888215117fa1e3fbe43fbad6e29466c55d220a889f225e87a4c9752cf440a741ff2b13b1940c7582590b566866880a633534be44043fcdc5b9aa94da3aca526c4d9d68525d7aad)
(k 8 12 0x11b17297094a6b0fa9bac173054052e09abce228eb041fc974787f79a95ee4947b983393cdd7171d26a84a5d685264d5868a525c6aa22f73ae02798f743d1529488a5e569512b4e8a56095a0e6b70f1a1ab4f316e79a744389ece54ac18783fa6c9a8a518cfead10a10b0f23aff3989b14a2965e475ff593fcae364f4ad3345699a1e67315b1ba993c669366310d4d61e4d51d7fcac40a2266911494f352c5dee234799834f2b4799315689ebccad3f89ec85294d61f530c19c9255687927ac11399e9fde71775be43e4ff0ff8a92b5287f94b2b7c9fe36214968f31515311e56cacfea516e23cad52be61e1e24e6027f0404fea59c91d7994192be5ee15387a02e91ee3cab52e1074f080cd51aad12e2b4ff530f15687f79c5dd6bd)))
(br 69
(br 71
(br 102
(k 7 10 0x34902eb3e440a947c9d62568ccd606474a53e5117b99c4ca2a4d5d67c8408d33552a0c414f99c8a53e48cbae3674a22750f752a2a75888d3d377cbcc869e2889032854a445030f79894288c353216e88a65f2ad)
(k 8 12 0x56d31454c118311222f922a609f2183053e460c04eb351525ea2a1129edbdf2f303acd4822548934921968892734f86840984509aa4b0b7174ea0b4a4aa2a097496892069ac663a1747c96e4c4929a66b0f0ba9aa0c428d20b48540903484bb1d1f2f39e89921ad54d4f956bac1f3258f8f9415199a88ca56f1455e645c80c844466b19133a79ef2b1e6909353ce3218511959b65a40cf711f36ce43e6430f10540cba833ce7a10b3491132921305113ad3c859ef2b1524e4f79ac64aea06405112866a5050144552286425d8e8f94848288c92d03415d2810eaf127274c048aa628092d4ad1978bcd7a17b0144480cd4448da5b2027b95d4e5157c8aecd607371e25ec2d5aa5))
(br 47
(k 8 14 0x1350cd4f5f31f18e75a074f11760a067c8c708ac7ca632be503338749826aa24b31d1f2295d231d356a8a51f2c11e23c512d52c8c1354e91826acf51933c3c609aa8888190514546cd672c11824762a52ba463b5496a0711a78c114ad58cc048199a7590d3e53526aa58d8d50f960cd55e354c1132cd63a0c889e2758af3ad7a55c5762b4728f0f28f4f6391f23e49a7a411948e97a4ea25f2f30bd26a8d44602354bd445e246d334d51124df21ab0d1e6bd030a3603352728a8f34988d9abe5d6264f96691522e63c048b98ef114b445353fc0c284ca369124dcf19dbe54aad)
(k 7 10 0xc707ba3f2152c3c8d9251f31b8f8c19a834cdde63e479bad9a22f372221e602509833505d4491756c7d4a7f23a304a56a8a5889f2224f91f2c1638a52627594ad510b46b047c87ca4339203153354ab79a84d54a759f2f71fc3de9e7114a8a94f75c2de6af)))
(br 90
(br 124
(k 8 12 0x4c849e4a9d475e6891e660887a9eb7668958f24b93a16512b73055e6b11a86a3a3ccc123487c343de2f1d43888c044461a751031d0da20a3a43d1d448c124a88c351d95cd446a3af3579393cc978819ca222a2eb2bcf779d3c9c85b26a4299e362a278c6cf779a232b66a3c668970d24d4ea932f8cd1fe8884f09e519aa1d1e1fc47baccd31ab4568f72bde62bc9ba96f7888a9111939d70143c4693a2bc7f66bcc3fab6a619c2a5ee8f25c79a729289588abc3cd112b4da7f95866aa44291e5b87f569b6060678d91d92a3cad075cbd0f2bd268f91d495eeb72368195e7bc44c69b)
(k 8 13 0x3dd113c41eecd2b6af47a5c80c5478a024c91d4051eeb095a3e0a78a2223e023dcf179857c15823cc82a3a79a3dd71711e4ca4221b11809e60f344abc8284c5019aa35d219a4d99e229795a543fd014c8cd7491d3cce907bcc4fe4bc44994d8808ce971d279c3c8ea1e79898ae4cd95c6c25e22f720279bad1ea912e0ea9911d44adc4992ec1066cd622ad2f85f1ee970852b4da7f4d91126a15b116686d4dcc44dc543cbac4f51d5cb051f03))
(br 76
(br 99
(k 8 11 0x1d288a2488be47c9126914f94a824447988d88cf488ab5f2cd089398ad3f841be449511829e616e88a0df34f20620c7f445f2ad669114343a5113991141d3c3391b445073d0734344bcb4ea4b49d41a2446d2d3fab5fe5f202111969cd0d7f91107f7bc747fc351225aff0ce3fbdc4b4ea444cf050f78ea5b01528cd2032d1ff1b8a856a2a1f8a519b1133c7c294ae33c3c075a0b34798f97c2b6827f11133a36283117b91b3cbfdf29b)
(k 8 13 0x9b08342a3e4dc4456885087a0d0a8fcf48fab59a21e854dadc3f8e62b59a4dbfc20e0643450c75f24152d11e45d0344c7447cbe47c5547c35d625c4bc7452cf3359069d52881875869fd360f747a5c82936eb1ee4152e3cdd7171d61fd37031e645c5061e7bd4ca620c79a3e564d86b23c8fa0c7bbce7af966a043cdf2951039e92b4184ae367bc7482c3495cb495a067bb35363e5034aceb29e3ce562ee46cf779cae5a414f940cf79ea94338f9206a59e94b958eb2367bcade6cd11d33466a1a969ee4d3fa6d1ea9))
(br 139
(br 41
(k 7 11 0xc13ac3cd127c9826686a95a53d828752b1c404c114a1e57a1e5f2ad2fa5c306023e59a23a42e7280a054a3e4c11123a5114b982b90814b9117cb35ee3040db3d60be4a90f73050254c74ad0673ddf2f375a3c354c182874cd5117b852b0446c45f22f44c66a8d294d53051180898982759277ca4c47bdde6af)
(k 8 12 0x1f22b4f3668d51eead1ee7cbcd4a7f2bc339d63e58e3cc6a9e6a53f8a52249a94ad51d6f357a0c639054055e3ac81a02a56a9053e48c9131d13a46c05820674b9d6f90a53fc0c20c8d33b1d5a24af931c3e64eaf139475257cbade65f12e2245ca5cf91aa568f779a94fe0f70119d5e112e914ad5112c114a4692ead18e2255e3e5d6f32f8eb03e63e8d60b1c7f0f911ac16387bcc4eb3066a3ade6af419353043dcf35783ac44b94b9d63cd4a951356a93133622404f352aa45c896bcd12203111117bbcd4a2251d3cdd615d8ebdc8e93326b6f1730b9cc15828127a95a3a1ee57a36224f440c758224eaf3ac8e840d2e7af779be51e61))
(br 146
(br 48
(k 8 10 0x44a3c3aca57b86ac3e1a14aaf20a8894a9795a544555e2944dbae0a505eebd17a4f50d2f6724f457af5e61366313cbd8e83fc6cf70cea508323a5ebceb2af95be42f4a526c3c9825f4b8bd15a7ba5c7ca84429d256a6cfe204a53e47c8ff1b1e488a6a9889b7cbdc4085b36b051f0320a26a86a1daa2dc609e68ea1df222498abccd4a8c14b895224ad0c14b8f34385ebcd12569ad4a3e4475121e54a2bcf75eadc5eba47bab536c7)
(k 7 11 0x94a3a8547bac7ba5c445ee878829ab0f8687ba5c8a8f152abe56951ee43d2d3dd2e3ad0526238bcd5ebd043bdc15b533386927bad1e47c4f51d2b5d68f608569e495bdcc14b8f31273696ea11e6951393cd2b36a9452af55ef91f21e5122b52e1f31d2b58225d9a414f70bd4295af94d881444f11264396e60c1460899a4e789e55af95287c8f93a90ea114a9522278911294bd798f37ca255ec7))
(k 8 11 0xe944475b5474a226a8d512ee919a3dd01b3a3e6aa9082a02af06b809d21e4a556a5ecebd10a8896e60911a788d2f488c751231be48797a3e488bfd2e2246aa544062a6091d335f28357897294414d5446962e4a53366aa9222305118e99af947cac418b92943c9825f4b8971e4c10cd7c860a063a850a9528cd3c9ee23a8115a6d60cd51f03060a1e1e112e912b46a3ac12b5fe23a405aaa52543a4c18ea255e22252b548e91ac111d7488960a5c4688919a8ea35d2235aa23582732f88a8da44b5446b04278b77c8ad2fb340be8d222895b9d256bfc3562a449f20bb1d11d829f28d60abd06c7)))))))
(br 143
(br 121
(br 117
(k 8 12 0x4d52a4b59b0b0955ec541172f11e4596af79a88b14e0d335565169506114a8b3b8278ee3fac699cd54ef75ec044588b8e93311242ce62e21ca6a7a9513d4a99a43a2e2a2d47ba9c45a8278c542b48d12d0e2752a23c3091aa726cadac614c468e6d6777bc066a13a46c04282f74ec951522e8acf49e8a8cf42d6024e4892d62f594395143ca4c05ef1d1418ab35024d42b5160c2f753a3a4fc8b1e49d92c049ca4b170cda48a19ec554af9)
(br 102
(k 8 13 0x27f111fa88a947e8a12060a496224d4234c24cc4662415110815a917358aa7c828fd41445933115284dad4416369fa6423c7799a7e8b8aaa42942fc466611f11078c44eea57bc5c1528f7b8e610e1851ef78b91d252a4c1515504a8a833d10540a62a50e298a8245482d0502b723a8aa821ee8d5067b114c8f144446cbe811e25ba229b5a8a7bdc528bf3f2924a91513ce22b4bf330bea7a3c1cdee5644788f2792c5f9991122333222f7a7a0d16f9)
(br 92
(k 5 10 0x20c60a362f61e1dc8f1fa8eaa4549aa4094b17136bd7b984305eea713f3053e23d52b5)
(k 8 13 0x21f1145449e03593a456d6b80853d8c9cd6e22f702d6ac9748180ccd163048b205ef170a23b9113d8b545d12a922e45849e024f6a229c657bdf499a4e29c80995ef59408236666129c29deeb52668b88be415311b587c9fd4e928a92f482be42a4674a9d331878a91115abe45a8e69517a7e9f33d13226488ad53f05939112022a6233f22227d131d056e4b354f95331222203355a87f0ce444b69f9288dc966210288a64a7222b58ebe5ee9b092a2ef77c97a454f12f4ae9e28a90e202f97bd551623687a545eba48b9168725a22d337ebdd5245454a1c4789e1377c9dca7398bd20af92f8a914ef943ccc18516415f213f98ba5530f06140830a6f5d4e445dbdf2185015e84c9168f1164c9dc459328354bde3a1ee609dc4797b251055488f7ca664ea5))))
(br 117
(k 8 14 0x1ee434f90998697a7cab4474ad8688b7ca3e4a202f9609aa2724cc3421cf733672336aaf98d8bd3e43dc953361a23af7335f2991828da2c3e5ef17b1a0c16a5391e6acd61e2a4bd80823a794b99a531aa354bd56a9c26a8ea051e56ad44a8ee2063a7fa661a474ad079304a70114d2751d4f58213f3ccf4cd56a9c9799a4d501475fe23cc140ad45463a7f94a4359a997cd0c2b515475fe0cd8dc5421ccd8ace43fd831d0a58e878a2ca0cd4a58a8669ee777fab5f2294f90a57ca6423a8b08d9a8ff8e9ddf2c116a25e8b4383494a777b8f75eab60333)
(br 133
(k 7 13 0x12e9b19a31d1b7f863a64b54d8c718e4ba6c2a61e21d8e2031d4ba9463bfc1530f31d4a15a445214c97c8b9c49524288c952ecd29d0c2e43f5254cb352e19cb713f1b9886714c33a2c31c82c8495a54ce48602995295327c66901a9b1c4a9524c53e26292bf50507e9e6630163a644c53e5b92eb54d9cc152a54c9258d90549c98c3c82854a961e436369939847c3d1b16e1b4a58db351683)
(br 153
(k 8 12 0xfd444f90fd3e4a61cc6722a789528b41cec7b88382853af52b7eae426b117b8a507395c45fa18e4fd550f0a539cae0a10e834e439cac38ab41cd3e32a2a133053f5153b91510e2d49f458e71153d8c13e56a9ca641cec12c29a1dee2aaa945828a0d2b39cc5f2cd0677c80a705339ef3548490834cd5ee66be53e0cd88a0a7ca0d8e22ac70c73060b3548426af7568c741863a0cad18e7766be6aa3f4f92e4529f233bc44789941aa4304f9388f94a854a65063dd4e730e64187714e737cb3656ff)
(k 8 12 0x494829f2a72e4829f292a6c829f212a53cacc73e5fe19b050205112999d9af92567cbfd6a434fd09f66c1452be64b431053e59a2227ca7dfe3dd0519af93fe8216ef90f94fbfd6a4150f50e4a0cd4f97c3e53e951e227e0a2545bb35f2b521e7c9313e53f254d87cbfc335f23e6630f12a20a7ea0572132f9668609f3437fa7d4e7320a7c94a3e662222fd117050a2f96692b3e5fe3e50520a7ca942960a205117cb344151195905909f2ff4c8f722a214ad4559af90bd2a48b49d4a5c8b714a50a659b051f21f2cd95852cacc73e686ffa08f93dd051f3311277ca94869fa82ae47b9fa82b364a83)))))
(br 83
(br 117
(k 8 14 0x1ab0f040c760a79c5c798f34a8c11643050735908ad6691d102b714a8eb0423e6ea7bce0b032061fc8f8d9aa2c6a1c6cff1ff038e842c6c8299ab7354479aa8311e13c7754d6e3ddab4f029a54814787328e7f9dc814c94b4841dca12063a5cc144cb356e284976ad0e1e10f46e62790718db343bbdc25a9fcc686ff0bd989518e99b030cd7cbc55b0d11e1f25ea33437f939047c16a72512a17b25829350bd204e6b730643438791d2544651e0bd3fcdc9ac3d6e4d51d60c860701)
(br 129
(br 127
(k 7 10 0x98a9a6d95adc94bf44b85b99b3f9586d4185ae873f4fc444bd432867923af79885d3dc36b3622ad1fa25622608a6c44a2305263055d15ab79b9054469e0a54193e274789e55b3d22213b119f8ad1654acd16e27dfa8891d60c1687190832629f2b6224dc98cf6423054f1313053e4d4bd56d0e32e9)
(br 102
(k 7 10 0x4149929e27cad36c441dc9f0f2ad4ccc51523a29e8f2de0a2c627e852b69e6d1364fc9f4aec6a79ee222dcfd4445b96445ab54b192629aa2a4c4a6c85154c8a79ec53d1b158892144488c3c45ab54ae9)
(k 8 15 0x2f48d074af42da550a6913e3fa64495f2790f7429320b73bcc52129e97c04f22743cc54f925d031d07bade6a7ea22608f7569e6414f78e88f3f4c1164ad9d89a8b28eb04609eead13a47582f3a784f61f2113a45b044c89a97a7f1068b3485eab45ebccf331748bd3f474a224bd0fa69fa7722a174e91e4bead0fe39cac3a4fe7b8f29b09722c9a9b55a28b3515a6da688b5ed3c2326d6095a748ad304e98a8bd1826d2329d1163dcdaad9292b465fb3b2de9f89d3045d0ba39cae5e102f715a791e61855a8b1e604f799dd329d07945b069f1d80a9427d024696a1b50a4443c91136a342326d42af6621643f63a2148ea7e815ea23014b9113f4f307bc957a4463a7ec044da7aa7ba54a29e415d33d14a46502fd05d214ee214818cc7582b9)))
(k 8 12 0x2f45ebf4f74143f5055e8fd9da947b878cc61e3f440b053eb912a445054fb341ce561cc304e68299b434f8f11cc855ebfc2945288160c760a0e6a51726691d52c5dfa102c122ea57b860d0d21286bd7fba47b8ad7c89aa229f0937cc3c184731ee857cc75363dd053c4b52157227f11414ac89f8884d8e72ba9a861e298c3d26f966c343e5177b9178787f23695bdc7cc3d363dc43d828acd4464fe454c14588cb0502274879ee7f22d4b171ee3a453cd2328c27bc054abd10e4ad337bbe63a06d2062e5ebdd72f3)))
(br 149
(br 77
(k 8 13 0x21e7ba3c42a7c2253e87b1c87a5c348f23e5423cd12af0f97b8fe2dd5e43caf20a7cc6ea62b252c14f915e87c2e861fd1b0a53fbdc7c97a4aabde6111809ac1e5028894a7f14a3cc2c78a42294ceac8bd12f1d3e4a580bde06610ff639ee20a66a0c4fa548ec963611295242335595093f88c96060f3031528190346cf74f8cd0a97ea0731879037fa0c7e91121ea566a543dd118e911223152959b257487f0e70f0ce2dc7f3cc0c7fa2a4147952b1c7c90352bde02991fe4b95e7b888bc488c14929114abe63623cad26299262b724a4ac4606494b921681a0a88a2a9f11166aa40ceff3d92e95748af43c2be2af309d1e4f78ec0c8e91d79be602b5)
(br 71
(br 87
(k 7 12 0xa92e49514278a230d0a54a97b25080d65114d44092b25318b187cc963735418953fc5492b051524ac04f9999843a88299a754066642caca221954a431ee454c1296173541a2c3a893405024a8937cad40f34b3de021f22854a95202bd9291522252a544469a968e98e99aa93e4c24bd05262f722a495124150b4454ae9405163e56af3)
(k 8 11 0x1f260952990ce43d524b9331ef03152f30a999854bdde63dcc11ee60c960701308819027f10140a5c1070f7fa7619cf74b602a94c963484819e71d0e941480bdde612180c76074f07b93d74cd6073b45a9487854a2447502c17b87fccd2e24f1b3cc4094a4746d60c0c3f5058d959204a57b852bdde71712e205823dcc19384b982e97fcccc24444b9830513e20ac181a348892e23b0360c048da070d5aae4829eeb187baa54a7c8f93de4e7f9e63e4f714b2529a8a9f252a64575259d9153e4a54469e8b0e91731198a2a7cad606cd))
(br 65
(k 8 12 0x22d27132458b29aa4e5bc3c3a481d8d3b458a93cd327f206354e9214c12de1e3dc7b8f7184e6c14f8feb91e640e4e222772dd2516e63a661e0ce5b9e68b1e6993f91b44440a22102c73d9118ac943dcc71cd021fcc71ce22990f38a9f28b4fb34225d231cf91523a50a2258e691ee639f2cd1d2a54cbfc474cd828c12dc5c9ee4abce02474cd2f4957487c92b270958089588ccc8e92a1754252c6c1a4b95651d44905354f9508449f2f34a9864a414a53542060ac11f278a0a7bc6c4a89a90252c05eef308118452aa5158e90f1ee254bd79d9e62e98b8e9444c10a53348eb70fe414f9998891d2a53e5ef1b202414f7222e91053a666295ef01a6844ba4cd3887ba0a66d3c829ee7499a4785bcd16af)
(k 8 15 0x25e3549987a5427ef340cf73f47ec3d2ae912f43ce6454bd21f4d4b69f011d292822de681d3c738088d8a2c04737bbcc22dab0397892c0c264e6f33fc741e725264fe878992430f082a65e67f80c9c4b84494a60bdc971fe2e21f332667990d476074f082b047b89a9fd4a9f98325819e7271123a4d54b903609ccc21033dc44c11824152e23681cd54f46ba56ab9095496227b8b78289522dfa2548b8186321e931cc4a9264c84fa556af916a4c9161171136899988998ac0e1a23453e0679a65250889eef326a2e478c962303a79ec43ce6970f1818f340e6e5dc79a074f9291b40cf71e73f1330f4aa95d2cd1724a8e980903149536061c52e7cb34445058192d80a94294f94aa02734c8f715a336222753f5bc0d0126a254b98d8c120a889a4cd19a25e7ab981ba56aff))))
(br 77
(br 90
(k 8 11 0x495053dd213c4579fe7bc44222f9499110f70515a8e93e87be6871b049c6d0f3dc0f2ada1bfe6249d1b43de2eb15a334799487953e3a1fe772549f4c88f26eb713e99909057883dccd569314fcdc5c8ad369524a93f4f88c0c9a9357fa0a50ca9486162a5e64952144492cc44d64226295496234f81ba4579439f84a953434b84cc948e89982d0ca911d9790f3fe86f97584564e9f11593a3af9799211ed153a48abe48693a53def110773c89d1e4f7a7c760701)
(k 8 14 0x10b17a4fbcc1030d2f61e17b0f798868815ebf45793f053e6363ad0f27cc785d0c829f214afd1129f94b053e6862bc80d4c8d8bd8795e3f58f438582061a4057a46df3437591b3dcf90fe2055ebd7991d4151148488c2c27e810daa53599a204f27b09580a4282af45eba47c94a669050f756c46ae4462a19cf75ecdc8894a9f93529447a04f2444a515a809b4817bd3e06611fe639ee20a66a0c93127251f3438d83fcfc1de174f0ee16f05a1c3cff758eb534a8c743fe3b311d721242858f72519a3fe624a50592cdc90a6217c8f49902494953362223b2f12b117fd3e0646cf3484c729a1e68793ecd9288acc40eb4d66c8488c969f0374852c3c24a8e9e48ec8686c71f27bbcc1ef1d7c9251ff4386952eb12a494f2749259b87b8f30d0f31da7c0e0299))
(br 155
(br 65
(k 8 14 0xe979b1c54a061d3033fa94b90e98dabceb20a79a424158e3360631c7ba06b93fcaf11d79bae0223c85abcff7483a5e6c723630606b91d2112e98dabc60a1aeb8b827f033dcda4490360ae4416367991181b343060a7c88985abc869f2214af4a89ac64ad47bae4a611527e9ee8687eba5124c63211ae911d829d3191d2898590520ae9044abdd280c2c8093f74899ba4f7988f7a7bcca79218c8928c1aecd5d22027f1199aa3e770352886bf5053e4f311186c2c8a915222a5749352dd1129633036688e9aa2958279c144786110af740daa3dccd56c34608652b51e4647bc75e70175a2c22269242e9819030f74164ef3236798ad3ce06e95288a9f31b11156a2b03236859fe2949e97cff2b606e9668429dcad23af31123355a42c35d699)
(k 7 10 0x3a88bcce02af3dc578e93e6663342bdf2b549c6c45cc623b05459053dd1d2b43363a56881474ad5aa4e1a15af91337f9197b98c609524356a9380bac758c12647599ab519a435d68b3a85aae417e228a9f2cd4f899116a512586bac4c919529f2043369849988b355a2649da9e8b1823056ab921a928692962aeb80c0c7c9032d572669172a4819f254a6480931335d28b52822e321eef98ec05d6f3))
(k 8 12 0x3ae0b2140c24e548bd78abde681c5c4f83363675c164243caf15ef38b8eb18279a943060ab924a99b3606610b5578f92e456c937cb3430abc5c99a57c9466a0a544cd7cad6363342a4791ed9a99075989354747566ad6064750f19aad2165312e3c9523fd9a990ad3fc475030fad91d2b616b575c3422f335284b982b92423062ea587840c5cb557829e9512a612d62eaf798991823056ab981885d3cf94347ca061f242e1b4f2b64a611f229a96d3e422a46986a647c9354161a8ead5d701))))))))
(br 99
(br 125
(br 77
(k 8 14 0x44482bf488a0ae919a19d017ea9458d0644cff28288b362a2232d434fd0911d4be0a3113fb36464348fa22cd7c84b59b11141a4bf48899d0152a648a90522ae92564e232e911b41c14957f84c9fc4b50243c54a589b543ddaa48dd2354fd3a63e404a0a02fd528415fa48daa48dd220e37274f885354909214b602e97faf428acd039a472d5288197cff4699a7b8883dc45051238090140af48091133a95fa20a88d348288d88cfc4465a7e911469254848fc057b2374ae446905102bd7e9114144469a8aa3446d13448f6bd74abc22287222f710e294fecd918cd8183de4681ced271410db1152b364a21cf70d52f632234998a8ff88ba4cd41848d0e74c9c50e964b5d2ff8087f8fe57c8c285fe46843bfd323fcaf5ec542227f22aff4c9015ebe4a09f28889c8fe0222a877f8455257ca844cc45013fa9626ad)
(br 69
(k 8 12 0x29a3e3e8c11321ad1a5ec5522ad21a7cb345691945646232464bec139919182238c12fc55e608fc94a72307f88bcd9a0654649c94cfe1949c94d1b8fb04a7bcc445153f8f9405118fab626a51d260883568f63f4e91114684fa023a9cd4ac111a5e92352ab68a08aa450152b04444889f28d91721ca7390f92f49bdc6ae8dc554aad89850a22ad668609f28d29446446c46662945f859cc3f852c6488a0345999844a8e20bb331fd0611a52a54e92f85291a953a68a48c2bd3e2715029a851152b35e6af)
(br 65
(k 8 13 0x992b42f55a7d099568ad5ea442232d415d26a97a2328a8e9809f49156bfc1d6224550d3fd1156b3474ae421d058d9056a9d240490ba4416a290c6d7a22aa189ecce222a4889b6368725a8dba55a17a7b87b82bf480a325662282bcc414fa4085395ba43a6522434f8891111b590ba46903190baa794e0ac15ca7c45519748f32b4c13a6524cc2a67e99a2aff0f62558256d16223cc0d22ec5666ad1e73d183217c9153a47b12753e66f30ac9752a40b060a1121233b3362ae921a888899d29144489a862a7cab41ec89c6e2a7c88cd151388849e568ca72b92460ac1074a44b0b342b627298a913335f21f29d99b1544d198291322745266cd88bcd1a414ad8274ba38c1666f32323d912e911540430cf480ba53e4541be2b1348ab57aaf)
(k 6 9 0x23282af4ad12a829153e51940460c164ea5135809fa274fd88a32060c66674f2364e9828cc9e0ab914a3a5054889d099d3e0a74a4488a328d135445d266a24beaf))))
(br 77
(br 137
(br 76
(k 8 12 0x8887bc750d2232d7f92d404475d288bde463fccd2032d2831b8a86723a66c449ca620eacda0c6df2a91030e633bfc8f9013a4797f97e6243c3c9d2ff25a24f0d4b4bf019188dbfd05117018a8791ee3c8cd1e63e879fe8307d2092f46d253c887d059a677cadc868751e4b7809038883cc35fe2972d222f712786a5b01918a0c0443bfe2a1fd250f3434bcb7236ff20666c45f2ad0ce19cad7f8cd3dc56bfe2223a6699ca08ca3c87950ab5f24bd1b4e43ad44a14460a2b48aaf488c74978a988cb602a5)
(k 8 16 0x414f92143dd7a1155ec04f914a7cc1672b720a405055e84bc747baf5055bba4145f248c144b796a2b0111b8abe57a0f3013c48abe54aad2468a95a41480a0b155b94ad52028290a14b0520af99c821d7a52bc42a72d5ec055a2525ecb43dd124052f1d414126af2de0b157492310557c54a56ad3c11b156a8e9122d55e915123445e27ca343c50130af47c8798091103f2f66e43cbde2a5568f70ea5ec04f92027ccbc7b9f282a031f22a449f2af0f94e97a568f13e5059c90574c3c809f2234a52f5013e4f70bd80a0ae98f889454f9579013c4f94149497a82ba61e22b051f282a6ef197d743490512f013a820c8d82c5446be55f4f5ba2c4155e204ad6a88120678b55293e44e90b276b67cc156e1e27cab42b5e27ccec24e9cc2d6f055291b2745b94a91bdc2056e2dd4b0516e56be57b25))
(k 8 13 0x246f14150113778a0a80adc2dc82a94bd8fa02fd35478a0a416321231e54356d2d0580d044c4a157479254cd7ea0a20a49a4688aa41e4cd91ab47ba0ab712b7b8ad3c92aff8684a8f290d0c569ec4592a2dcf3231261e6461e4969fa9539a96029915e2f423d4b0523e49d4a2431f98c06a614a2f6632114afd13186a22f7a1887254cd23aacc04f791c94568bd6a8d52f60274829b317fa467919a7b9313cadc90a2ae9043cf27bade623de3b010950f6f7548795682233148cbea92b5d222ae923af71e6034f4c8793dc9f19a434f93ca22991ee6683f1ecf2a50754153e1ee82a3c3c9ed4ab92b60db51275d229482a659a2bf2b4043a9331d1272f23a95c3cf22169da7c80cbc47a5f2b7badc829312889aa46e946505a88829d28f2169ba7e364e921247012044063a40572517baf64b03))
(br 121
(br 137
(k 8 12 0x2a487a36234997bab42655256c540fb0f49cf71114cc6d5af911b488b95091b4cadc5b88d21cb6304f922a7cc9636af09396d5e1827c889454f992abe36304a107d878dea53586aaa41f55e54a242655211a7d57c542751b5488d9f55ef90f99c94f27a7cd2e221be4a3e5013c4fa40453e57114ca951e9308f2756e1f2b72345e91a2f48d78a2a9114f608565358ad3cbe871f2454f94cb355a08ab712abd22a7c9828d17a0d2bd2062a7ca3c2548aa457a217191e28aab51a5f5782b478be456c569e6f07c9e35d9b9fc4eeba1be9f0f0457ba8e2b616494a3d761e21e15a60c5676a59ac789457cbde9e5f13d2b47cd74c2668a291196cdc98a4a968f79596de251d4f8a92d15d96bc492abb1585a3d4a8b)
(br 149
(k 8 13 0x152668bb9594164e1be9f015287d04e9831d0c14ec445292760c1482bf69e6f5ca4c8aa02668454f180d3d4a8b0b78a8405aa5eab4a93d9150f7116688d91b548829f53a7b5c9152242362a7d0894557a2256e8b1252e60a495ee22b0517311748d52f48117ab9809ed5e2bc8dcbc49e4a999170512a928f145bdc2769e1725b9294f274af25a9513305498af45c054a8f0b7748b7828b71830516ee98e809d60c169e6f0a998a3c4452a7b91174827666c182a7d720b73f9274793f11668f728e7b94f8a8b9475830508ecfd1524e8eb060a454495129f9258ac9c8ac745352a46cc622e91824742763ad57b91525b111831d7493f454c182c055e83)
(k 7 11 0x1d2828ad43c7418319103416333b141496331b4fae446e22cd276858af2e4a514b25172578af3dd4a61206859ee7d3d8529ad0b0a7cbe3a2b4af2948c8f2b98b8b92be167b808b93a48ea224ee32222ad46636498cd45cc4f914f46465808194e71d0e63c6771945a966e8f)))
(k 7 11 0x1733f17266c3c7e9aa5b932ff0b9435e2828af15f3108e9d44ec157257b0499a86133211830595a96028f182224d520282b055e272c10faf108e9f49960c051f130b945e362644caa446460d3e02a522e294fab947841582a517241437a3d4b251055c8928eac1529f4669fe3fccd5487752a665617223d4b2508eb054a7d1831704eadcc120a30622a59588f8da662703))))
(br 91
(br 117
(br 134
(br 83
(k 8 13 0x24448c149e8cd499364c42ea865656be424d1d3e4f20ab2133481c743550a469270f19a91948a6a4481a471d23b210ff48b353204f95a444c87348d0c4fe5624e1e24d2b48c0e0a7713a499360e6b521491a0623b0539a74b23dc264f24ed2b7b9372760a732264fd2b2073782a4d228112b4c8731ee9b4291340c7fa3a1dd2b40e0212195bdc5d0ee959e61e734eaf410f329c62611a7f08d1690382c3cb207b5e99a71568cd22681c15228b)
(br 69
(k 7 10 0x19a82a748299a990f93de5613256cde068f1019099a20321336461e4cd81a6c4ca0a1c43ac84cda9921125132718eb360707069878972b55e4944c95f39a79394049ca2a78abc92a9f0f4d88ea6a8596a1e53275216911aa4cab51f13)
(k 8 11 0x6b95a0e3ba748188f39a84918a894290cac6389882b347981a6c4888f5687cd3489ca42e5020e649cacda4ad0350cef055087c8a194a0a6d0879e59a25c9fa460a810f72070548af536530918391e23b2133482c046707f40e0a41c8566a44ee21f1305f0f28f8989183a048090114213cf325959051e49d20a91839dd261027927e3ddfe204669de1e44c3b9e4f780a1481879899ee6692740e0a41d252b681c1482a06cd3b9050be89bdd7a914da641e5534d84dc3c1cd328f8988d4144d85156856c4de25344d91542f93687b24c4995e6b0cd8e89382c1c578be226af80a3d0208da684dc3d1d949327913980901c187326e864ae07050934cb34eeb5)))
(br 124
(br 137
(br 69
(k 7 11 0x79a949d13a57d2fa292f788aecf46495b15496a77f04c93cad978aeab4fe57cdc8288d4c89d414b26495a4a4a29bde74f0c9494a2bcc33a0264cbcde3c442a72472734f878409e264c944688d40ce4ad57a6c454f17991b253391398da52989e2f387a9c5293a53c3fcdde62655a15b5f29e7bbcd928f)
(k 8 13 0x23ca713a4794e7308dcd55a9b09d16a53a4c9b87892a74cd13a50cf466a3657291264d9038784ea36a1126c195c144789ea3c9d539530de57cad3615f2b49bcc538c93d936284498852754e495365994824cd6670939b87f8d9254e982598289b19d3229c5395e2be569310f399390c32557a6de6811324b895a754e29c53a74f646cf725c4864a9d09d92abd36bd01c4c13ea767a46cf15689d21e57a4cd627415e60ad479a663a26497c953a2d59b2b0f3325424ecf41ed6a3e932ad478cd1f4852b442a64af9395786126b538791d3349d13a78ab65eb5061103475789d97c953663))
(k 7 11 0x5e9331d17a4cc54a18af15a8b8a881a66638ea3c48e3a8a83fd331d0814c93731c54f29b14d508734c93a24a8ea9b2b0c64cd0d1e0fa4693a5111d39a644eaf54e54d2350c1ff4fa6a4a794dc844d83188f799ff2b8ebdc0fb21a192f43d2b49d3a11e4995b4dc9e6f05))
(br 94
(k 8 13 0x26d4546c53937032727989d4dc45bcc4c88b539c6a22649d25c274c69b13779a2c4e95e43caf4d87f53cae821323549d0c6b992937354de9b48c144d90f5383ccad87a9c57a5e4161e9b45bc48186aa4626538af15e6b4d8a529cad09b89a4489bcd16584136612526a9729795d05211339591644d369113a5784ed0516f38284b93b3326c242854da9c569e615b1597a0a908753cc9125aad89a2de30722a2949d90839a760a05357a5c9d266818531ae421e2f382a2e0e2649d15e2b4af7893a7b0529848d3c497d4cd68b8988d21491a2681881994879dc878ff2b39a743c61e234653fa2d4e15f4329f232472f085a0a3a22e6a53c4e9172f2bcd71315e45845a04919c88b4c89fbce4b051255c893a6b437fbdd3701)
(br 129
(k 8 13 0x116499ff051724166e484cd0a56086f4ec164a066a44f35295b3745a3c6684e85c902912767f053364a9b1e69082948d48d35296684ecfc60bfc4dd3f929829ca441168f9bbce0aa7286204929de564953607d26686476568f29a4ca9c13b4d92a6e43010c992a028a84f50325129354da4f503151031d3c84cd34929324eb248ab548aca428a998094f1d9086d1228123a246528b0f392892a6ca794bc59b070be19a99274fe2754e0b54e97c8f29cf609d2f91eb50be47a6482a9d2625282a9c3c9054ec95364d4928a129c48a6e2b290b5498752451e24d4e0f187c9537053691d324d52029aa3a7508f8ea646492226ca778ca43551e4f431a6e5e13a8f28ea787c151713)
(k 6 9 0x1254dca704e94b0f78c4c52a3a13a7129e0a26653c14b21273713644d4af13ac1c08fa6a0a7d52864a3c89a6f1d4c8a544c4154a4cc1c82a9c536464e6269b4688ea0b2b44c64c8d3b01)))))
(br 121
(br 124
(k 8 12 0x10f3dc4ad32569271b23e4e5457b9393061e2530f46d15568653253a8b2564c6364ac2f4ff1b899010f27bcc44c535515ee4c5110cac18d9394c46778c4d16a512b20a8b8392720c73127a08ad4ad6a2b456c95071b10647a2e26af1ee2663623c8aa0c9994c7f459332667183818e369921e11295ad55e93047a75ee23e368b89b3414f0f40cf246d030a680c9e0a0678fc6c0f24e98cce46cf145c3ca28ad8a953878a2cae4e22a92d1d5b51636af899054951d23678cc45e89fc753a2571da2c045693a8e8af2764a13b25788850c76322280a768b137b8f71ee8b099a089d19e1e2d44ed05ef5b21e4c51d81c1c18e1e515ee18c81578f745c4d9a9b)
(br 94
(k 8 13 0x17226e9152c1487a06e914a3fa1e14a7f8dc4c2c28dcae0a2172b7490b11592c6e26af107829ee1d3454dc82a448fd450127a194733c5d3312321231982881a05d241de240cf14148fbde033b528e922a8f1e3075788aa9c419074551e9111547abc82a2a80853ea72d78a96268b11b43c87a2c4962aaf8987319c53a749fa068b10144e2a83abe0a1e30f40c262f187a068b092c9d1283abdd2414116a548d0248d231904ec751940d02e917222d4b012265391345bc5ee9b)
(k 8 13 0x13346e3a5c9152945cb064e1728326d5f0513641c41903155788a94a609ccaf93ba4232a5236103195cc75fa30496a328ea960207360ae60af7052a2b610fe458db4182893a36832e622083495ee8ac2c93c45d24ccaf83b341414dc4420ca75295e4c53719093a9656144a54dc05ee136912bc22b014589d5391b3c64a93a9429d82b982895c45054548d9117ba6c8aa2d9a19b1f066bc63e9b07f9296b2709fa4f0b4dabc4da3a88a16f774cd474a0e53898a3d07236a75c847cad9a2945c84f9033b49d4b0514e49d0195bdc415325c93742ca2cad4ae908f27e56cd4190541c405191054f507259d880d153b958e983a948888f9591d45478c960ecd459191e32514e45c149294e17ca580bdc2628bae9015a8a520493a626d14a4fd029d92ba4445154760e1e2a520e8192b353703)))
(br 129
(br 77
(br 146
(k 8 14 0x9f4bd3f0b5275268589f99cb525c9dadc9c50891206a31d13a22ebe27551978456a645a9c36a4e1f130812f480a3c3e6029fa18146029f2025ccbe56898103019789117b012b42f6032f478bd43439a1a852d53f43080c75275fd3e16c6a9be7e4365f2b1f2afc4c82f716a3dd2e295167e8f12a2355ef274c49792987c4cda44c4497240a5d7a08180ceca6a0a5ec9c2530fadc4d3ae92028e94e4051d275ee23a9d20435656f7378f7192809017b97e5e05b36897409172b1163f5030110b4590b40c751e10d3c69a41e5331286535514f54b83c749494e49c4e1e79091369123c4891e279528479e4670de47a2c48d150fb0739a7d3243c94d548e9e4f12b69fc1502cd)
(br 174
(k 8 12 0x11322ae920286bdc748e6435ee44d0d33b34106e920e4fc93216ad90e630d404ee1230d202fd21a80c74839d282a1a8eb3502791224fdd24bd3f668e93353a474918c64c4db0f0a1a461a74bfc48992325fe48cf11be1e733c880a1a8515a80a75eea71d23a53a1d283a268ec84368ad474c93bcc43a4ef013c91d3a47cc4c9aa3b017bad4485d21930d41d013dc529324650b5e8a794ba6624350120253c1e3a25f0d3a4ad94f0766825e8e7ba3ca991d4a60e74c3c8aa629dcbe268b)
(k 8 12 0x24482a7488a6a4eba44651d4bc28a7d0a2050d47522f70a25288513e734cb344ed1d4094a535924850d1018ea0532829e41a4814fa2c4c68e7b8793de9219a7bcc6b60c9989e54e29d1d23a7cb360e4844a66315415d24c42663a66c8494929455f2272f1829b46490f909e28b8984ecd50d21b1d8088913a1a49945c4c4762680bdc474c94861a8284cc76027909ebfd13888f182ba427c89414a2475113a88522c3a90d4fcc44f917214cb36f2b5)))
(br 69
(k 8 12 0x829dc7ba3c60a9ca59014c94f070ee1cd1e4154e494a78391b2328f24274885ba507370795ea9c2991e53c1e625fcd503c9fc74a0a9f92cdc908ad9290595a3c3c9d247c1c3c9058c91549440c650720e8c95b37748594d602a79da94466c62449f2b67622420a918ca94294999dab48ca7d061cc20a814fa0c16a7fb18f79da3e5613e7320a4691952ced4e0ff6304ca451e1f53e730fe4f87f47cec9488d29676a783b341aaa5878a543d062b4c913b2f6027f25282935528648597c983293ec3d4e2743eb34224de3287d26b013a86f2429bcd506a526e668faad21a5e93a3e91122283a1b1d23a8aa0ebd4d60220e9d6aa451f13)
(k 7 13 0x86bfc9296a4cb34929323356a265073720a0fa4c9dc264eee99381deee11e3bc164f255c89f082c9e4a4c87f1cd6a771053e96a4ca3d9a081418ee991d2b57fcac2528ec95730720a060cace72941572091a1a56736688dd0c60cac9f93d74a321e4cd183059596dfea715a274fa0e68f5a8854c94e192b529c5396b2916a53c142d51e539b4f62b45095a47ad441d3d40a643249e9e95a7fa9e3713)))
(br 133
(k 8 15 0xcd0ea828809d60eaf2021013ea5cb911d3aa52af8399a2bc459d44596b29749272bc20e973eae4cd82a7c3343aa0aaf5a8ff1dd3244c3aa0aaf45c348c9d2929053346a99ae920b1f41823b4f46a5ca5808f70a5c1cea4550746abe2615e45c041cd6a4591957c143c69a82bdc1ccce494b57b84196a469cc98bc51608a9cd1b351731d0e69a8f146d34408b546ca445502789730557ba420d165c88143cf73991949446e3ef124b059a88d9730523e83bc642cd4f83c99a94a0a973dc95abc7715e50dee9f082c9ce6414cd3dd3eb50ee4f87727e3627dee992026690529ef7132cd418f1484cd918af11e57bde268b8689fa4f011164052522d5f1312e4aca5454e622caf4188b2be270512b27441cfd2e0614194554c9f399f55e2030f11d40a5ca298491a26f145ba44650d0739593f25a19259192b15e8b89bdd7a9b)
(br 94
(k 7 11 0x8ac14f93fc1ab4122b053e6572703a6829298e3e2154f0f12b528f143c428e6ff919f2f71457b8828a99f5d32d05974a743c43ed15d2f7a092d21e9d21af792a5c3e50195848b5444ba4749aaf7236a995a3ddaa54dd27da08448c23ebe4919f2f792abc7ca0a8d864be5010c940922f1578f9414f122a78a1b01878971e2a51aa78c8c7895a80be5ee8b)
(k 8 14 0x10f3dc8aabc3263ead8c9299ee97115879eea711587a367ba6457a1e1924694b0f7890f80891d14d50d59dbc5ee25ca5a0a25f1b43d92f110f4bc046aa22264d5445122051d4452ef786a2c9594e3264a24a970faaf9490f25caf828f74c8f715a87d4c93a1e1ce372b11b2bd0fa982d5270f24b1b95ca449d0f2bd1b95c14da4944e56a4e4afc9696af1325060e0d29d9c8949e3630f15a94e9d97c3c8ea1e6487d16a4ca4a7916a4cb34ce2d55f1b16a4764a33532f7318f743c978851e2ad8d91b3de220832b4c93e8cf1b3de4b5f10329202928af13b0f9cc1443cce434f780a6516f9))))))
(br 125
(br 121
(br 94
(k 6 10 0x41485a543e91240ba4748e24541762b454091944c7cd14828a574c9d3a414fd5c8a78da0c1c62a8d8fd3e41c4e640c568a8b14b9292b8ca2622e7cdbe4e44e36495053f57212222e27153a68a7b)
(br 124
(k 7 11 0x92c441f54a24ca54a8c11c48b27a9f46c54668a7038b36668326e2a2564dc548d22a2668d88cf41c62a4ce22cda2a04415139385d24c608e28d1821c5265711a818aca48884a8fe834148bc4e4e9d20a12b15a4827e0aa59fca5a4e4a4ac9ba289d26c24c8b9aab62626d61444a50415062fd850208b82d84e288a4d9b1b)
(k 8 13 0x44e228d3f46491a74c5488a2a2229366c6c514cd3f874ca48acd6164554e1e4e93354a3343268aa74592d3f474c9d151452e54f88b352622424e4f3d24f13060a4ca593ba506810a5418fd46c7ea3280c9c14e22cd25233503154992930501444a0a023362224e7eae54560a4c40481a295944636a595a544444194f39c566a2368ca9452c042b2c152a6a26c9aa4d031508aa4c8acd68b114a841d1540ca492a2aa54448da4e25a8c8a9ced1a818acd5d20c141ccd3b089106c15ca372722a07b5cccc40c569e2e42c29ecfd5f49c6c38a371593cd60a9f22225b117491b2530b0da3e8ba20d031541e0a4541d5fb2904ac5c2e92b3fa2a264ac2065a32cfd9b1120e1fa4459ab919b1b9fc1526444fd22715648931118d94c3348cba4274fd8cc15023a482a76021d345256cd88a0d4aa9)))
(br 73
(br 96
(k 8 13 0x252e92961031b9385ca24717fc140a6ff888399bd1522b4b948ff2ba93ae441cacc6d3e2e4eb4b82a5407fa9e2e6574b25e5b113a8e908b46c565222a938b9a5cac5c92f7fc048b0a62e82eae64e46c1746da5c1dfe9f82c849c9398d8a58b897e4f0514b49e56955c9153f4e924f0512d2273d8892d22a8d7493711ab929c176c28382ce474a0a53cad031701ce9b2b3e8959f48d8a91720f299e92b2364094b8986f939b48d8291b3fc4951b94c4d5af9)
(br 86
(k 7 11 0x40511123291458a99b1b1138899266c343fe224450174a7c4d422ce25d1d4438eaff247130e28b87128891a7e653ab36224348aa1b1364aa449ce241d112891b3ac80c9e5e46d0d203270e2456224351580bfd0e494869c486c05110594387194c6e261c45395238c459af9)
(br 116
(k 6 12 0xba870bb051058da7c40a7280883ca53f21090a669399aff2e69a4555241d1594899a36ff09592c9e0b2b09d2e64e3348d97327958911228d15248a94819c8fd4545cc9e0317)
(k 8 12 0x22e2a4eb210a999c144062e9793f27b1b29e9ec8c174754f9534390d149a952869f29089fa56a927e0aff0892791b484829930d549f245a2f131f29f9168b88b2044190538aa44b52354ae656cd117888913acc94461a7c89f3252525264a9c3a9020eb114fae642204ff09154899d3d3eb982846a04c925a4b6564562e11a9f90c4427f2b7592b4e62264c344093e254a97584a9532b0de43521a5a7dff0514b4fa1a2a4a5a7c46ce68af938c1c529390a29f4ae222952764891c444a94113711325534521a404c98bc9e5e1932922208b38a1d930d0b92a4a096132a04a59c832a0495296022047164c5eb24ac958a92067317122a096112b41958b905fb0a2a818bc9e0a038c45533908aa060a254b988cad9afd))))
(br 65
(br 96
(k 7 11 0x2221ef1782a04f902ec1572950e601d68b57909cc45cb31b4591b4a9053e48ca73170f73a87cc56761faf78b853d846f82cad02a5105254a2a3450e8a8da94e62248bcf452c6437c15024a490c4437c15729f)
(br 116
(k 8 12 0x9b46436cd496a364b67e8a8144fa4e8ba56cfe8b11236939fe224d214d73050cd9a888cad174869a12146d3eff26a2560b27222cd9f84a93b4f9cc8ba2627d172527d2467666a062a8d22e8d83fcac485fe894a89a9cc4ea253e0cd9aa7a82bfc828a27322282a748ba0a2899552484465533f13b82cac4e6771711927e0a49d1b8b9ed02a50a5329722e505308893892544c448f71b4649992585cad02465273fc85d144d50ba2a4e7fcfc1c53a5c9ff4d9092144c1ccca4d95b2714d90bfe02bd)
(k 8 12 0x2e656cd13ac929494a0a514a58ba042750e829ee6693d43428a7592a91ee8d890c2cf7b189ebfc82ae4a7a8a9d99a7c4084ba2a2a4f7458893f4541a519409115c9ee0a254cd0df0512a7b840d0454903116686f5860b2b13a28af7414226b28299d031752844c34204a186a2e54cf4a6a2e24e8986bdd9207b4088ad84e280d6495a4e14a652e44aae28ca067e2aa818ac157afd0a58da1a46c2493ac922df21d49abdc4ea1d52155352864d6373d1114e8c94461af74f9010e280c34809957aad)))
(k 8 15 0x236a5324812a4998f9080cd62691c355abd0a64d5112944edfac919256a02bd328c11832f2527b1225ec1d0229ccd14e334f912e5499b0d38c1c2f6523261a29438af4086710f6a754b268a66bf42989112a754054a4853ec12528687cc6d0d758a92f425e230da299aad9182958275182304748f948582a5a2c041ae0e1d30b0c15a9426b246f7a2a7c538bd17a7b2948aa1b3b7eb24e60f952b047498301182911f22261ac908ab24bd3e6523e63612253202bd2b24568ac986ab6268b222648735e8f91fa54b2448c205237bbf656bd23613990c6e462e4ff202859ce0a7ba7cf62029506d2247d7f8b98891a41481234e69f0f70cf0b398b93fc734f92144e02bd74854b243de469f091404f79183a8de8b89af55a9b))))
(br 121
(br 131
(br 124
(k 7 11 0x44411b4507b46b36233d414958294f2a715b2b2f5161e52920288a75310bd274f3453dc941f494c151d334a74d81c4a724ce654ca5170f16d4593615a9b2544ae96445133d9367d28e13e7d3f8468ba56c4d268b0a2a351695a9e7a25222d2b9cc4e0a1ec24ca68b1269b04f95d529f4f615b414f531095204bb4549d2e4af1)
(br 94
(k 7 12 0xd523c53a065ae90a5a732595c1445d1e1749f6ac5411f2ba094e1032d4562ef105151a7153882a03332a6a90714a838903538985d204f31547830d0438902e940429c71828ba244f3156a854e264a915389fc257131aa2ea56824549ea2a9cc4d19aed1d0b25a8293112b45468f2a778a2c8a8a77886aaa4205ab154e453a16f1828465236abc52a43c3792d40bc5d29b)
(br 139
(k 8 13 0x88bc474b5478ae45c88f529aaa90cd99866a948d3f88d85892d752d4f49cc74cd1f4b5478d52743c93974a354e81096c46960e9859d6819c88f2e55211a54a3c538255d72909546d14be818a82569652d1b2d13f4acc44448d4092b4508d409294abade2930be538cd454a7468e909396c4ccd09389d148aa8a8ea9d024b46514d42e2aa14784a94b8999b110ad8aa5a4943ca9e9a1fca788a9489a2a2568a4a44ac44a652d4f4544a91143d154e8d788e9454f10a53f94c4752d4f5021fd0b52a3c43a7a4554228b0114f52e5aa2bc51546a9daa8b)
(k 7 11 0x5c9ec4b5e26aa2c4a60a2e63a88926649aa9b12645a664d88b1e26a9025ca6dd249499ae59a4146a8baf140411f0145a7e75d046aa0a66ccc649aa454ba82a9d521aa78850a3cd5216f152a2c405153c511468f16aa6c8292d8092d889452224091b298a91150492a94eb78a4d2b2b))))
(br 137
(br 124
(br 77
(k 6 9 0xcd0f69d152ad0a0a765e46e8e631e2a294151d118d9453c64f2b0c26693d78a723362256a344793a48de2bd1453e97a1f55a49478ab4f2c9)
(br 69
(k 7 10 0x2f4a7252788649f4bd538c947d3c5391e514f164cf47ba528d89eb251e1155e91546d3c5bd5d53d1b3d7894c3251e33553185118d89e9f4cd78a2417ca78d8c94797121ea59fd2f08fa5c942e8715e94a46c55e2ad)
(k 8 13 0x9d5e91b2726a2948d2049da293d495e2f7958ad17a528bd4492756c9456a9e361295151a8129e8f2745e8c25151a4ae7af175a0c2b6527888a894ab6827d24eb51e317479274a4494b545e9623e4ef19592524aad1273c64a5a8791cd4f2b8d91b5144e92556da49595a449e28d11e4e8a74092f14f2b78cf5d693093a29454e875a4f2545d4f789671264ec96363c440a8445e7a22ef144a4c2f51256a74be27288d2c5ec9445d4a4f51a6115d529454e45ebc67a272814691b4e545888815be4e7d15a31902b54784f68a78c5c8a88ea7a812f48d2768a3dde251c3091b2f1424e91b5f8dcad4e7b)))
(br 94
(k 8 13 0x3c456b55221e3174e845e624ae2a7d4789d079958818ba354e7b2027890122ef1988f1918a9a04257273e94e8f216a992795bc4d546e2a3544e9726aa57054048bbc5d68308a9d6f1958e9354789ab2b54c4c5d2568f76a9be82237314555315a246f1455ab2b539233ad312a71592a6c4b5e240445e5a9ebc6622831b282d54044ac95ce60a4bd1714f4f96bc5d60e2810911c487a06a68f46c4194f388acd3c5d56bc41c5521c55a488f246b562a8b)
(k 8 12 0x3566280912404f17594f60844c6c29e3678cb6228d1118d888c6c88bc51229d8240515125829aaf175a4c40481a2a366a888c946ad3de222c16cfa934789353a945caa66a94f1ab1d3346aab5161aa64a6c2e95a8b1922b5167b1aaeb538d5324eb07b529f43adaa2b52d6488f52a2c5ca2222a475d6811edaa5152d45592a795aa4182812628f0bef12d9273c498a3e1675860c9c9a860a05aa6494af71e296a623548160c2ceb41901145468cdad98252c44968ad97ca791bc4eb066cb6224454a6aaa4f6060ca4be182815391f1109c8c3016abdceb0a797d31294eba294f4c447a94eb96bc51717)))
(br 149
(br 83
(k 6 9 0x4e9928dcbc2526ac56768e8a975c145297a64bdc409f2354f11e2eb828a93e46a9e2bd7b8eb07175bc452d14a2b552b01)
(br 77
(k 7 9 0x23693a2a75c142e5453c57af708abe4eb3552a1f3613c48ab5478bae0a1e28d07bb08919ede2bd07b8eb55ef010f73d840a8f3f8285aa4b27858f146c2059a78cfc2252a4fc9e220b553ccd46a54459015a8d592a7e2ae9)
(k 8 14 0x11d4c66693bf50b133a7a3a46c9d182b99389375c1423ac1829054689d20460c14f152992f71aa3548e3569e1d6b9354f1b38609d6b93c499a2ad5828c92943987b40d14b909f3d8ad52bc412a9acc5458ba3ad57bc04446a29d99a14a9527c80af64a458399aa3350333103410f144881354f152c948e22b0b415110cd88d049fa2a3c54a19af144c96fe4746ac544ce3b0513366c446aa3af7b3ba43ac2450649a952a4057a17a7b0e9548f93ad4f4aa4e2e0a2be51a3e4405eeeb40a0c7c9013a5527b3081aa812f62a414f77c874af4952a43dcb681528c975a0c415f23255214b053dc52ba57a7b1d26688dc44d51013c4b6a53ad2a7ca4cfa2548aa3aa2be56a1d6811191e5e280901989f2415018aaf47ea0a88869186024054244474a0a7bc64829ef012d90509688ba48c9e2f785a9480b25168f)))
(k 7 11 0x10542cf61ed013eaf429701858812f5013dc5c929523a47b88174a0b255e88b20a9f20a7baf4414f75e9f24153e454d511d85c167f0104566b0b4f8a39030f1170b5eba69e9b105354c98c87bb260208b98c3c8d9154d9053d8c920487a46f145c644565e25647015e9154bd237c8788f17bd6c4e5fa78a2ceb1721e69e12a7bb5446bc5170126249854cc48aa974f3d88d45ba62ea7))))
(br 117
(br 131
(k 8 12 0x20b3320a3c54a648f16ac4d0d05cd04a68b94e40505998d527ac92528294f2b20b1789aa48094e3544952305406661d4c90f13aa4b2b13978c5e26bd053aa50d6a9924948294f4324a3c55a123153c5ab135ea6c564816a8911c4ad5e8d50d55ea445eab46a94a23495952d51aabd48c145ec06662948e94a4a51d6a8a3b54eb2112278c5c136d578838bc48a94f5054778b552256af6268b1e245492a2b013c60a4741c652404d58ca3b051298aa3a22ca782cad5208d3aabb0511e40c54f11aa53aa420a713291d415021d4717891d1e27508d78965aa8b908712a48f11a29c718e99281033a06722063a20454ae5230515a2b6a65c8ad192812551af18b93d14f2115229d031d252256ba2564a25491091a9a1d4ed50a93888b11eb529d022d5171032578840c94d51167148c161a93)
(br 106
(k 8 11 0x8b2a49594e951370b09553bfc20d1d5482a4819ca0e2e24e570504a94151ca39933d45c848a916bd1214585e917398bc2de224b4b0de49bc44987b37aa43c541153393794b172a588337ce503170959bc9b418534ac45a4a9b48af60b131069184894339899374ad230a124531abc4eba1028310e5ec4c24e5624c814dc164a1ee832ae26a91102a19cc4e2e12b2b50c11a50cacf607b9cc5e262048713d4ad031741bdc2a44da3281418a113691898549c495a049149c154f0d)
(k 8 14 0x26a529269508352992a93e4789358288d11649a249b7cc4c4196a41440ad52620c8292b78a4e2f0d10d4050252c9b465014348b20225cf195a560a14278cac4a4671d6568ec4d017c901126952024150689a2c4766620e26f95290111789be5932507b93589878a2f598da361a40426af744e02c95487fc747fc5421d270d1424de5e2864a4953a21d174961a141a9a1c8aa363625e8743497c5445c8728e636494b2578c4df226c3894714343c8de2a709bc8e5e3fd0d7bc0426df24be0245d258691729c8329e97a2c319929b78c4d7aad093538a74ad1610649cad2a52c30848a069623c21d1e53906819cc5e2614a4ad1a9580895a668f0fa8e95d23b2b52823e729a94d1a5754b0a54788d40ce67a125a5831a1e6a8f56c4df2c1)))
(br 77
(br 137
(k 8 12 0x14e811d229c9583c14888495113a8c6b5478a918c7556be44d5051114a478c156b2b4a9210f2ad4589cc1d110633cab5f28d01d5e2ad4583eab5524e5254442d6728888b18e4a8f08d9e2754588aa374115f78c94c6ad7cb2453849e0278c8c24aa0c1696495e21e27590c1d2a0ea95c1cf7414499022052b3da9d521e32303ca360282c543c51a1d6430745b5464a022566b9ca4a19339091326728b1074550264c951e0a2f910796a2a7f88b86c0418cfa235167f8a79f253e5a7d64822d932f0c935c1cdef1568813fcf126b011ff310de2c95b07748ff1354853949e0227a7d20295a9c8b78c8c54856d4c506472b78c1c5491a20d0140941494a991a8b48c55aabd)
(k 7 14 0x749926aaa4469aa950e941cf656a7cbd29e12ed59595220e7b2b419a7b19c7395a0ea7ba53e41cad23248602d5286a7ba57a7d1053de564ad05107a992795b552a254e91723350540a6a90a1a7b2b53e1d35348c749857b2503c656e94699226a8d11a3a4faad1213e9ed3eb52468d891a34bd838414e9a9af51e1ee8f4dc9191f4f0953a89549473a992191c1daa8b))
(k 8 13 0x4850540456c34475058bba4354c1908fd668c18286a92782c95d32b0c14a9521e298ba42fb062e2b4445e2829ed17131011d289bc62e45c8aa1a8bc6443c75415832b4a95240456a4b0d080a0ac195a556a8f20a494752523ac4c5a8fd47516e923b05958535294153e7d2d4254d62e4953e96a7529a82c94948ea6aa0a51494b04d58e95323b1135a2e4241482a2c82ad61a4743c54a8299353234b90f152a3a64a0a17478c4c46e3b0513746e3ae92551a2051d2544e4a98eba42a63b055c97c74ac28a93311a64d5c863251d1728ad3e964a95223a80d2c955aa3e2f07)))))))))))
(br 116
(br 77
(br 99
(br 125
(br 94
(k 8 14 0x3fd3584c9c8294184c7c1c632112bb11214606ed1763a912ff90d3447e0a849050c338c6509a388323e6120a71177219a8750472263e8312e2faed02424418e319177217fcfc8fa068984a9032f89f38c6492c4cb2a8a6aa4b09a389f09f22613471191453ebb09f46e3289c7e6a27d1f40c10a894192a26a9f38c65da1125351317ca21532b2868da7c8daece3192564f89546d772124e6a8bb9ac25ff3108310661cae3251c818482eccd3889f5c98cc38d9472b626cf28e5d892c251b3dc84aed3e2324d612bb7f8a29fa92c263e55c90a5b130e656976abc243bc6d9f2323e898d544d1f4950244c9fc9e0a0952253f84c9c1521ed2f2d3dd8628e4e49e631f23e12b2d28f0928ef767c4e6a4b49ac9c44e6b217f83dcbb84a7c4d576ff16f969254d612cf24a969257e92d9ac7e4701)
(br 106
(k 8 12 0x234ed2269d1134fe8e3f8974563e4551b26b1312a4952b4b53548c459ecd0813b48dbfc8a8cd84a03234caec888cf8991511148dfe446624c49189cb4da205054453a7681c4a27b21c558ea678759c87b204991d68f1526a96867a0441aac20e5a75a387533e571166aa4918fe2626d4f836c5491c259e4c4a1445097f81b67e25c6d98a4648d9f114a9230a143c548aa46446ba21e6acf8988acac9ac4c9aa2b1f1fe21e6b2712a9ac8e02ad)
(br 118
(k 7 13 0xfe12b6325d158f92d465152c71f13548c6d9eab2bc19a3359e8340d569d0758f945555490ea4ca5646272cd4eca284fa0c959aa731b2232d2be2a5b48c91b82919669c42452b66a769567aa44ba461148da333598911679274c62a4544551b98b3d2aad01d53e4d51b311022b4bb9ab3e36254970c38db3e0a23681cc440e9e8f8754fc8c1d51b95b3e22b9)
(k 8 13 0x9486792a89a366a48c265163aa0c21ceb0188ab420d5a4545cc8c40c819c4a15ccd51a2024aab4a94c88a93a12b1b5cca45488f92b714042ee3680b3d733540bf4089b3d034110649484a2b4d5d89556c8d3222aa90958aaac246b984841a84958a8b92448389b3c19e3e244836795e46d13255035ca366a27e8aaac4b45ccd5222bc29ae5064d52d5db3c44cfe4ad472f82568396ae49687bd0e6aad08dc4e6a96aa59e7528e4d5158f823e8e8fcd57257a3425496aa68e49467a54af12aa99597644c91a2a96a555a9988b345497212288cb48aa644b626cf19e7eae52a2363395f1518689b3c9392d8f861c7e7e4b51b44d9eb94688192eab1094193989b3d3b05))))
(br 137
(br 103
(k 8 12 0x4ec444451d4cab44d51a4d5024a456c451d4cb34a091d515250fa32941464a24ba392d474a8c964621e3acb490a3325408848c2549d4ad9aaf45e91d2f4ad3e9212da919271d4c856b3612d50a7a127528a8ea2a995688ea6447532af21222b234cab5aa48d1d12a97850d2fb29d44ca56472d0952245c9d42a97281969ee0aa32a045195a7584cd57b0115e4b5724e8612057a204258af40af43a887af502a93e88d27487af6122e45ca3493a96348e29aaf58705)
(br 138
(k 6 9 0x1320cea3abd1b0504096eaf3e88d24c49e02af4c8914750d54b5451daa9ab344c88b1ab092650ead)
(br 145
(k 7 10 0x234a92745b84caa4a2a3a9a91d4961eb77bb343a88ebc5094694519a549e31d097a9f4578a130d4cab41f5423fd3a1ff2d1ff1d43552424849e293a655ad523e30cfe4761e52490c744bc979feca25d2b2d034cb5861fe13358088b07f96a64436a247c7f96b0dfe28a8ea4a4066b1f13526b1d61bfca192a8e8b792c3deebd)
(k 8 13 0x4d51d408ea47532cd08e9f478a2d6ed5125a0a3a9a8a0c95358190d475fe47484cd602bd11a2131120278c74ea186a915622c7d5ba760a0ff86ca44255a66cd42de0278c748689d929fe47445cd45b85c89534b0e6b2d8082587561cb45ba2de212f80cd612bd15616ec3468ab2dd3a1f48b4249d5ec16b6971e27b8f74c9091864d6128d125818b7475117ba659a49424dee12b96a3aa97fa644ed9a56c25aa24a23d2f9ac0c2de3a113099ac049c8c22dd122871d23b2d4c9352b21d63b2d61bfd7b31))))
(br 149
(br 97
(k 8 12 0x26446ae4a691b86a5a1232d434ea5c85bc54cf1273c69a4b93567ae51b050ea4c8714094d1f51d468671314ca55522541430d94a3a82a3572fd2763fc711025f428ab1227b4a941282fd23a96bfc14683053a90533c93a068d9ec7f93148e068299e8d0cf82a0611b51869d572ed123204ab2dc9f8813b636a97e888a628aaac3f94f2faa4b781b344beb633d722631b2b65cc8dfa829050b99696393cd42e4bba799e8fc8e0248c3f91e97d442248d23e9e9799d1b8188925c4193f132672f8a2a66a24fd2d46c673aaa4214672f91d46cda4bae5febd)
(br 118
(k 7 13 0x3fccf23b151ff3109997a364ee1e19eb98288dcc433a5f237faec13331262f75688a99f0554b4c2461a8287f1525e95a8f0f29f12a92a0b0fa690d0959489d828828f2915461a3549590d345692154c8dfe24a22642256234d17644553234559a2dc22a8897e9eab0be88a2aad0ab8daf6621ec36a233107f9d4a24f92f21e275fe7b29e7f99d1a5ec8d7303)
(k 8 12 0xfd1aa2dd235ec048e97a6abfc1d60215f016aa0ad315a8287fa470d4157b030569d4957e9010eafd8e90140d7a0d38ec044f9ff036a8b7284a9206bd82d046695a106ff1fe1a4811c5fa20603235e888a3a8d69a2c558889fa1a6cf82a55724e82756e55c0d9a3349d2ecaf19aab6a8bb48c408b99a89d5b897a9eb991c0d7b2511d4c4937e9fe48c4959b0f1aa35511938d51ab238ec048ac1443d6e22a87b351d91bf4226a61aa89498a8af4d5151ad92afd91bfd76354fd2bc1b60aa9033e3b019190188ab5a61265b8ad88d3448cb77ecc45b90f94a1a29b472de4212afd4847ed3e4688a2a246bb22aab0f27bade4acd2b64a929504505514ad35fa435aa82bfe0699)))
(br 143
(k 8 13 0x5ece45bc742e5db090613d96e3a93122aa18e88aa04b75dbf49fa2b051015e9aa2b47f9fa23a98cd602bd458fd35447602bd9288ec34ff0d5989158ec04456b6809314b52a4764afd4c8ad0be8a99a17d2a99075568cf28d32d505f19532408a6c05aa26481928612052abd84901132468995488d5cbf49c9fa9a8f754bb48484caedfacd083474bb7e91d2ee12109a9c9496cd602bd61c8c768bb929723fc26a817ec950919eeda185da24424d57f8ff4d5fa4e5db311db15419310d55da2411aad76c5476a0a112bb84b3d4617a76c347fce48284aaa4b976a4419ebd7e90d82aed871b1097691d234d55093a13261c1482b548e83aa7cc382bb552234235fa2360ac35c83ac0480a7c8d14148e02d52224751146a2c4551148e02992228a891c05ab091323d9154f99e4c446bf43c923092f884cc4914abb55ad3)
(br 161
(br 129
(k 7 11 0x849ff1b1db271aa5b9415ec947f8bd928d52b6bd84a5c6a886c9c444932259b214c9290752564f1121e44c85da135669da6a97b210ad2f52a144911c5ab27848ed16e5db545b976cd0bb43d9a40612bd92d3421e997e90904fcd6128d0a7c468a2ee4a99668990619ac2443d6f255e84faec848a0a7e36bd0494da9f8d88d25436a7e22b92368887fc6d112fab5db31)
(k 8 15 0x4455a23a40bf42b4a9a691d67bb61ed31da2134910f76a12951096a88eb5533015683f51b095c8bd28a4aa4a9912a3364b0f13109f97d3292c757a2f48ea65ab0124a19b0d4cbf4ed04aa659a5682b4be4aa65da0be996a851184811122f83eb54a3015ec25764044755223572fd1fe43493977095cbb4868bb7ea12cd1fe51d1d1e2bb869510758ecb4f7808409fca32ee12bd61c8c21acf61840866a059e9508167d25350ab33d022ed3248c67a057b2523a2a4549731d132408bd28aed9ec37e83a8b98e8fd2631d5eb0dfe3f48eab4bd3545eaec4fe6a43e46cd84884abd0f0752a66aff1098780ff399aae5ff2302ee6a9f7e84faee122b42b697357fcc48683898c3895c7705f14d3e5d85f5681dc5fa0b368f357eb3ddb1b))
(br 129
(k 8 14 0x4d49ac6525017d0f828c30f7099ad6e4e97a5c26a769352724fb54f73b90a5e3546a9a64e9765e9c4950ad2a4f65f938bb202bd92d342e487a643a93311668ff2329292f2333b84cd57a0bead2e5211771176cc44d4ed9d9a611a76a44bb26aad4be13152222b51a10f438ea28aa423451a4ab4469452e3351719ac35253a833aec9f43d0eb9768bb176751773b6a85f43c9f40456c86ad09f338672faed3213f4705f27d011eeb6430891945133aed7b23)
(k 7 12 0x5495aed86a9645440bf4a3c1456bb61ed305cc759e475fa17b1d7f8993f42f8a367af602404475fab91014c9014f8b90ef094059ead6993524a4aa644c8fa3a92abd43c51c245684ac35194d57a1730d21335465da4752d485096abfc56893a65aa25a848d3510d3350d54d4d240add7b010952e5da494224b623a55014c92509984c057a2525ba64788672dd32bd86880c744a97b099abf57723)))))))
(br 94
(br 103
(br 137
(br 123
(k 8 14 0x12d4a51d075588f340c9487a728e93994a5b0d09cc35453a8d5515e656cd4799434ec5c9ab233ac840a5d9e4b414a50249529476b24a5da2ce7996751d2646495210939d5db0da3842d0496a8658952751023088157952f30a34261a6ac066a63101a0a528e8973d9e647456ca6964943b4d590d0529a18a0943356432515b29a386aa8b49292f3918b118676aa442562ad9a9dc5166a5151b8e9aa464a29ab413e8a8a8b0d1ab2d4c8918af29d145acb64ec6cd51ab211125c94b51145574fe4e92eb19286149c94b34a0a1440a429721aa9275db2b)
(k 8 13 0x40490a0a80cb456a03091f6809050955caa701969352b50184a5c405027684d60279a04ed90880a125920284ab696af11e213011da84ab52e1070525b0120a9aa4b095183e902414def357861a1276a3c80925425e67312579a0249612a30de3ce4a355054d61276abcc613b0551423e0b0d1053b65a4ea5c829615143eb55e6af95c9c3a947798ad3cd0726a76d7c9a8df4721b27518ad28ef3578f3212619e67f3b8fb20ea3081318de4652516f9ac2492aa30539831a04939bd5ef31da1f55eada9876c1c2c64b05282272f392abe571b0ea242f3173014a921504f38e83bae44e840d04e7531414e6a71b9284bd0aa74261a12f39ca41cca93bc6c4b6d692c349284e4e2a74250225ca915e713794b53029a046f296832b8281f60b290e654d449483fc6e562bc972b482a4a85a9d0496c85db0f))
(br 121
(k 8 13 0xa1d8d0f028a2c32abe0f4524e90c24081a2abe0e243073ee3209998c85278092723323242466474584b54578f115e354815dc860e19b21878f147e022474523291a4ed584cb483a1e4ad0a4268a12b93a7f016a88fa87411726ac1c215e249dab014264646c2890932c844bc044585f4ca1e4853f80bc54b1d21620458902d5848274d57dc267e15f014264e4250b7b8a3bee36109a9a740ef4339ae43363f1b87c949692f84829e45a95e31d08b78c7e7e3c5098791f27a928a92ee924967efb14757a4a5151d45cae3649413a6fa0a8b1f13a1f55f4315e24abb8fcfc2f88d9aaaf92cae4f051458d8d50f76194e45bc4788fb28c78aec255e28b9f8bb184c393c7e0246c515ee46d3f8f9191ee9fbc69e8b27efb858388811c68b1b24a61c9e0a46c5da1628cbb91897c04d52e64f4f0b94b95e35576334bb8dbee1335)
(br 125
(k 8 14 0x9f20c2161214e8366c8c4b6028585cc064206330e5f01848425aa750cd90a0a205318ca12830d584ab46a92149484c8d73019fa5c8ca423993f4ad06af19a20325848832552d4244c9094292b212427111f42ce64264681a2882d6457d0d211872d9488fa5e4be4a4fe47096aaec5152b928406932384838d1632f70ee398b92bccd30e561da91a2caf28e734f95a484409629092198a544c6464648ccd4a251439a4731329c5771b)
(br 133
(k 8 13 0x19b394145257641d144eccd86883a2a646aa8a1fa47e8a8366a2ca9a5624e80d4efa3bc94a290192c244763e20b1f49501a992b4fd074180e63fc6ca7250fe46c90a3af15d8e699a1880cfc8e90680a2d46a52367b88fc6c8ebdca62031f13e1446529e535da035327eaba0c11e329e2469c63a4191f80a8d16202a384cd43368a4fe1a3c478d063a1fa43de33123678c745d86ac7602475017e90752d3f78d3d16514a291b22e62fd4346a88b7891b0d228bc6831d4c85da8a8ed5d0f2628ec6c8ebde4a0a651c042993f51c7e1323)
(k 8 14 0x42476c1c82a1286905a1838c854983c7476a12ad10d87876a4b278288ec34d514a87bc6020af1032d4c92d76d0e0e1fa82d04416a709086c1dda951da71032d4d437e8a382c963612f1f4e24a9330d23e8ca624c64a9a853e8a994961afd14f4761a2548ea95e2474a7c9dab0103fa8e5a0554a92ba29ab2d46d32243193f516435db071025249997946495452030d10ad58f890b560f0991aec24f014b909405464150110195c357621a1e35795aee0e4ac97a7ebb0f19f88325a11671a2aee1afd022e8af10a3211493292b2d5dc1c434f15d94643483bc51701125808bb8697309919ee3f47ec7c1c6721c517071051fe860e28b83c7483a0a0e3053fcac848631dc1be1b1f7e8958288b21c7783aee36c3)))))
(br 93
(br 131
(br 129
(k 6 11 0x46521232908988672b68ba2bf646f1246618612059a76ca427b6390b545164694a420a75b65e4667e5f61c34262b54fc6c21b2f9090d5164709)
(br 145
(k 8 11 0x252f123a7fcb5091454765a3561243e374342c515e217c7f4a4a6894a2cc3a2bc4ff7e8354954fbc476bfe5b2b2320c2329028b46e8a09f288cb1b0caff8e85196e812d4516861ff455b994789029596835232a797c8e99a7f13228a7c25a7aff12a4c94540c25ab21032a2e8a87830cce53d6f45d15e2187632929e8651468a8b9090f27e361325aa9ecd25e28afd2f9fec3968524ea1252ab1292a292196a06130d)
(k 8 14 0x1330b46cfb1da204993b6567d97c958ed8d9fc789aa236ed3191b4ed2b40abc1fe163ec17d6f0b9f84094a43dda7f2bc80ade56504b510990c348db553e23e879dc8da3e8795f2b11db58b73ee173f41843c9f2be374714e8489957a044cadc4261aed31d0c2d67e1db672133f8d82d67f0b4ec5ac6dfea32568d93b24296cac5648194881869e33f2f9214ad1b7fb0c90866a332d12f66c85e24b415e818ecfc98a1240c85aaf3)))
(br 145
(br 120
(k 8 12 0x40c4765f0d1458caa28dbfc98a3b0f0a52567e4361e2d4c3ab8ff2a33f3393d08b9ac055197cac4365e42c53c74c39f93b1fb314761f4313f8ea5a254d54d48ede54e23b0123b0ba081c6b30d5ac7c2b4ea264ca1950d5a94a28a672868ccfd2d3e80fcb721cfc8686580cb50243c42d1907e87d6c87d24a2711034350f28a9c1548e9b5aa1f56a4753552c042a86933840c354b40e5e7997d1608b7ea6aa50692047e434fd5149696a5d2b4f)
(br 127
(k 8 14 0x1451865394984cd498a031d0e2809030d14e2c4991c5da7d94f3ee7e3ee3608b46e62fd21e8dc74339ab210fb4294b0114d549894f29c87a37318e8a2d461a544b11aa9acc61221286a14d580876cac485515388b4fca8cbe034f3eeaa510fd619da30c54e8b098f921243031fa8b4fca4a035125e40cce40d3f51c269e0839ac844866b01425f6650fb3b4e22429fa37353554e29e3a4249fa9c55e6a27f096abed07190e246c950da7da9e42848a89c49529e1a4f436cd602b515153a922a3494a834cd6024d480d4c58a02a685f0aa6f1fce34b8f921425017d9451fcad254672de572d)
(k 8 13 0xfb13e17e9e8fc2c184b12f87d20c3ed24a3092028192d93903668fd4b437cd44b6032584845a7f0b23303092cfdf62dc2fcfe8624a6f17e9e505718fc268a8102f995192570f7e93f2b30f17c9fa0607292127e8fd8790943c4261e4fbf6861354967e6f0929f7dc6c0fa32ac4a1a06125bd0f12566cac929514cd3e0623ea79064cb0c495024cb340a2419d56258503097e8b516a4cd3c2665e8f82fa669ec30ca93c740cb252d63e16e890515196e8116a99a792d14465132b5a1c26030d1197d8fb0df4f818a7c745a8acc351da79f727808810de3296b01121404d25888f98c6516d02970b51960248501348654c8691d562464654097c56cbe47d06204851f54e475350fb4d8094612d5)))
(br 82
(k 8 12 0x242fb0bf0b090c3d164650120680c95059f9272324064b2f24a79c3c92a0b1f84885a2d3f0fb97a3f09a2a047ea3a40c43e5681d342dcfb418ed53cbf0b2888ea333f23e40e33094088fc2c4ac0d2b116848a79fbee4242c93beca99872b80bfc3f5061fc9f29ec6858ff40c43c9fa1c2e6220c8fc2d020a734ad44aa4a65135555061f6ff53944819f61949515528a9dff7712514e41cd5f73f90c6c46d0114f908c329c45d3e33032ba958f3a796b0b9a88b2571947c30e6b1b7e88da172b0b52a651d06771f82879cfd2b28c85a36959de3af1)
(br 75
(k 8 12 0x85a0721256a796a14eb526a96a564220a8525602ff1fe2d4f384a1642d0390881d3e02d5042e624b29e81a56ff4abc44c4b7858a1c9d318189a903acc061a1f49578845c7c8f9018588525a9590beca99872b09595c0dfe6121630d09818959f753256c30fd98a43037f9031f68fc243ce1285cc48186514613016aa243564e40d0ba28fd40cd598840cded58487da0dfe21a6ac9c85a07451ab310751a5ab0918681bfd2ab12128f90949d1f7d853e4f098185b958af26a92c2616127a99872b21303ad9013fcc321e849018fbcc1f63253cc3869459292749613031273fd458c844c651f4961249484cd642fb29e47d4f4589ad0e1212a42603357dc2e7e81)
(br 68
(k 8 12 0x40c57c3d090fb969014266a212f340cfb92a0b3f20a05ac3eb28ec06562033f8594f264b525ec326a9fb349a96997c26070d0a728849194961f7211317ea064c5f671378af20a4aa9d031b11b2173f408b704596b3f5bc2e0249c8dcc49888150c839fa6b097d893927849bc85a0247613352122d46f426033f7990d1f71949501232cd2324066a4064b0981b548da562dc6f12b5b8df3111f809015aa124254e06d8da9d017d98c53a1226a9fc8509028cd6631b7da0ea64fc4b4fe4b52133cac9091d3892153c6d8646c90d3ca8a4226afd98cae06ff)
(k 8 13 0x3eca747d391199aa5a80a4b4f162408c37d9054960729206495f60c341106b12060b1b10b8e96a40e6a1025bc760af10838d9e62d54f85850d4f79c9e02202f3335f62325f4052523292b3606d52368ea3230e5640e9e040a9e3290d4cc37dbfc2de162d60640c6f1fa7d93e5acd43993e27df68592f27e06ed8d94f2a4992d433cd5e213220cea29d1d42d5416f0b04fa15db1ba9a0661cd46194f8194e4b602b57f89aa7c4b5066f11ba9bfc3ce3f010fe57843d4dff0b6a8b1bec84bcca7a3e93c2c7d86750cb7858b52ca5a996072911f80a1e858b712b3581bc42650927f4385884d0df613f8fc049aa7e2164f0926a939359fc2de6d513f9594f0ed85a4230e332b81bfcbf31))))))
(br 97
(br 123
(k 7 11 0x1130ce973fc5492e24689a5ca5519bc7fa267f0a1c6dfe46e1a25f0d496062947fc8e2624b0350ccf390a55063e8d87fc7e462968dcd5413c45c9e24d5ff2389c7450d138492581bcc8f9fe0fb52e3f4d1437fc8cee226f1246ff458f11732506fa794d97c360701)
(br 129
(k 8 14 0x1214649dab725085388855cc1c8c951928769c4b98394f4bcff1fe262266d3c491c1eb62470d4648cbecada63130de1c52147c1e8e75125095a6d44a3963ad9d52e21b131c5252e4529f4334e289972a91259f8b12e486aa6a28d964fe1e3194341126f54956712365589758c9410d788e28f3fd0a3fae4cf2b236908a7cd6322372b53e4af3019c5522c8d2d445bc69f2104bcbc7f5c9e32308f4be1223d17139a92b53c2d5f7099294d11ea6cd4a6cbc978a325c8b0de67a7c8e1b01)
(br 141
(k 7 10 0x256ff98a7e4760e5712a38906107079c9e71f12d43486bb60e20eff14a839bc83a3e8e41c8f14a15e0e53bfe3a0df3f295e6a310514afd0e2a3bfe561fe9f95d477d88f0de4185aa3c6f3895e0e1526f3fc5c90e2250738a3eb66716a424ff91878d247fc854a2944e51d7f9e73147d1620a7f9059c8fd414f18ed0c79c7e7e3fc5660a475fa414b5225ff3f083255127ecc4b189590a96567f)
(br 147
(k 7 10 0x101145409bc3b8425e73f379ec2035123e7fc24ee2126f2e4ff9fa94ad8fb4ad5b27e9595cde3ed2b7f85ca02fb44ca690da8ac72b4792b40486cfc434b9959e628d5b256032d4263e9708690d84c8e8626b014b509898799dc829e71f9f896a6b0141545202f108f2e5018fa7f0d10da8bfe567f)
(k 8 13 0x22c545fe1d45aa2e0321090a26ff3a8535ff2b29b1f44c98a3a255732380cb48e92547d1348e0309121035a3c7f1be42a58984b52189a3cff8387f0feff9181fe80c854a4250125a45bfe631321a8e897296031f1fa476121171d7f87fa3e7729e8fa2e0323a5a8c475fe53d1947c409e31d7e8b951d1f8488c9194952325a929d46784d1df63ed0d20e869fe3fde34d20a78d8c5249514a4aae60e2e4957fc86564851d23f0520f097988ec7c0e32f19e56ff0de95c1cf34586f295050e2475025cc8c84bec9ca3a7dc1c47646ff12183bcd473f)))))
(br 87
(br 137
(k 8 14 0x81274469024d4edb195322e161bd3a650b1184a6950fa1f49d8792579a02b525616c6fa99531ff2b2c91b4b52726aff418475258dcac8dd4de60b586cae02890a3a6af3848ed7f8731ec769aa5aa4a6d0eda3c84a5a3693cd4788ed4d6122d5ff67318b7076a6aff3c4d59da0c9cab516494d525c7fa244b912f32b6a64743556e9a90f7fd7480d043fcd580ad657310811ec864a456cb51d3f94b102468811f4953091c82ce4c64ec5b9848d42d16282a1a8e839081f6629094498a52ed0a3ce52987c16a6081abc2e5707)
(br 121
(k 7 13 0x85a1e93d0c8e92785cac8491d237258592d4752587d6ca2a4e8085c9aa6f243350952d4d5a19f727848b71e292a4293cd61654cb50b7a9c961f4d12b80890cd51b1aa9ac9e124851b24a9ac9e162372587cc49aa4a195e249daa1fc929f71b828fb0fe495f616e9f2746e12878d524e95c147dcd455c76173f040d1496b563a2569fdaca1a9c8ec2ca28812a4cd6ad1e4307)
(k 8 12 0x28d431b41b5fa7fcc412a9294e861da849850689116336120a35376c1c9889f24b0f13f31a99015188f25c4964e8785acd45ca02b7b19cc112b74583ec9e4a83958610a2cacfa5aa5c48439c953e3dc7fc3e574d1092d66a2d5fe24a5aa7ddb311358496b3fa1881504ed16e1aa1868a811026ad4d162631b76a0c262ed8d9399493f22e3a20d1d16acd90a8e0f0b090984f74f9254d4ff95a023dc7fc2c98a7c909353fe1701399015189f93f8da9c4852bab905243359f89f93c2d06fb)))
(br 91
(br 129
(k 8 12 0x48d251fe5193b1913145c3c339257b87699c9f8ed5c9fef74b87fbdc879ff0b458989c5251aa86c056a1c46685f93c94b92829296b014ecac988f7978a74961e3b4534e62da9d3a4845b13a3cc9f40612735a946040984bf25131808beb50f724b0b2fc252f431fe24a4d5128b10fb18ed4953a97ad876a5c2d66a28cb57695497c249da5e7fa1e8b98c4c4667e2d4ed29d3a56c2d61e4fa9d164652312f6ac861307)
(br 121
(k 7 11 0xc242d9a41c82a031f78852c7c90c1d4623b1f23f052428ec1c90a3b0b20f094bcfc82a4a84901415095a88fa954617c95a3c82a4a5ac7d2f270b992a6a13f78a949fa56978e895c744793f258593f13f43848a524a9ac8e26f72765589d25d720adad5124bcb48499a1cd12529414bc96a627e4b94b1d04b9171f9fc15e30f)
(k 8 14 0x16a495237b8529130158d090b595a7424ab54f8ed19a84c96a616a9d95c3c21ecd9588d4fbdce60c27523c8ec7c49d018f9fe29e84c961f5321e1ff2324a5c9cdef2b1018496a213012e646425073f4b8a54c471494496a7011aa7893e47ea64a4ff3c61e831019f87120c1848ebc69f017f87fa8a6116a52bc53e404525fe78c74a9c961f234591d14b2709780cfc41cb920e7220ea1d263a4fe02ff51c2c7f93a2b61222c4b545839fe759083a9bc4bbfc7fd5d461d496c0480c2480a7420284a963ea30f14249ac06a627656979389d4ac1dd4f23257311534ad219690d4b525848929db534ad3a970f198882bc4ed8f84053a972a67f98486bc6b68b8787fcac518af91d8fd9c14e9e879ff2b4b88f1bd175b28a8ea4a3349722e6a2d5fe4752587c8def13)))
(k 8 12 0x569fc1ce26b52a41d4fe5a9530310a3f8fb5487f3887f40833c7cf7121a1c3c928711864284a6303769ec11e53a14a908f89bdc89a12214b598c0cb643c879ff0339818636830a78ea12f30b54c657130ed98c0cfe89073a1873a985b1ce261dde6226b524240bb6561dc8794e731da1ff217d96a670a240a7e226b5959fe362571312b1fd6a53bcdee2865b0b643ce6a705b5aa3c485f66724a80a26205da44d015a8811a54e7f81a943b65643c8fa9887a7e53101529017fad44961e9fc2686090a030ba1cfdf64ac1ccf784c3c82a1e5a885c85f684cfde61ff2d2030913a84c3c18c53ad87fa6ab53b656f78993f0852064b4f08cd0d4eff085539da4967e242fb3b4cf312622632f25f439081454a40cbc2065ef392c249292f98c4e0697))))))
(br 129
(br 97
(br 102
(k 7 10 0x672dc5b8ce295466f23c2d4a5899fc478b71e2a5126a93381d556a92d478a94ff2b057222949945ba04de434a72acfe2dd1e9114a9a92549e2216e4954a6713240a22529fe5613f5bca51183bcc4a91b7683fca49f8b588c340feb529b2536bc53217c6f24a908ee1e64cc94daf1528928e34f1fc4bc94cfeda4bd3f5b97d02bb)
(br 118
(k 8 14 0x514841c60eb12e44869e46e0ea9051909020ee931c56a49cfb21a8dc1d5248c86c1d7211384a2a9891390a948694944c91a62839c4eeb511e23d464c4feb92368a95186a42a9a39d43791e3fc5a94a8f4582947da4a0e431a6574b87120a950e249ad47f956a912ab93f86f16a8f08f1c56a54a2c204ff5296a5150d3fd5297098c4c715a87914572549fcea090d7e36414afc85fea50fe23516b114a14a7f36ae4869562b7057f972a933cac83a260da8f9284c4fa36c4d25255621026f256899fc4e61aff5481d5fe3fc8c4aa5c4a4759a9294c6aa479b5075ca4448c98abf1b172456372b3f881262b911540a1a0eb315ccac868871d5722050d0ceb92fc1e5e12325c6d37840a84bf0d1112fae69e53c2de1a2de428dcadfebb)
(br 126
(k 7 12 0x5d8a754883ca572811fe5c9530524a53a644147fa9d624a48dcd5055ca34405324a5055c84ad057f9b483a5d6295262256321525f4942e5f62e60e679c925254409728d845d35fe5911b0a250bfcf12fa4a415726795892a632311b959314560f2f11978d3c48d2b8ca36ff5d8f12c64792f55c5602a5)
(k 8 12 0x8b121535168f0f3aca231b246a7913272a794f45c051e11e2f94f3d8d9b44051e19cf38d89755a344a8f38896223c24341afa9a775281fd4ab926a88a9af125689ca44854d52a3cda16288c6c22d628f1594c56d9fa361d51e6d1562026d47a362ab511b8a8b25488b16259226a95291b256ff4a895bfc4f6363cd1e4ad1b44de24ad137fad492a268d91329b2b7f817e9b2b2731378a94da22c3c4ff899b47fa44a7bcc3791e7f88b3588f0b13699d272b46c145897214e6d25d222c4b9958809769911a82ae41fe568d92e2566f83ac52a4149292a514e2b104995335ada520e289ac529a38a28ffa6c14588e25ccd41c4d222cfa5cca656750950eab99796e2c499a7894a225f83aec5ca124bd4f88c056b0d))))
(br 93
(br 82
(br 127
(k 6 8 0x3b4fd43c6c29a958c848e7b217689d8a791c65fb4f13d90a22254ae92a7d8288d9f499282a694f59e168b7e90f46d0516557cbe0cf7f419274ac85db2b)
(br 106
(k 7 11 0x4944964e405214ad34494ee1e52a0ef2542484a42808f392d3cde0ce79c94298d61e4cf3b4f9f4a09f62932f12b23848459e44c9165f0be22e026fa7ab493a462c62a1b4819285f24e97a1e2213b254fe4fd0c1e4be4a89d9e64b4f90bb4495e21252ca1e229085b1946f2da5f20c88a429513250d4f438f179c9502cd)
(k 8 13 0x7d42484a4f0506f9da12ed23292a4efd11148686564438ee4fd0e4acd13e22cd37e89f13323769251f6a7a4b2366d145389090efb15a21d0b66cfcbe3ed054953d2b4448a791bf498a765a8819c90791bb4fe24afb29cde17c8394c9288297ca79e85f29d077e8a197d0729d9a494fc6c568a7236fb415fa4c44e6370513193a47090873c833a1d052fa1e515313ac4482a765189f29e8733c95dab90da4ad258292327d2f1165354198c3c9dc942a454d654d4d6468ca4b4f7e9194848cbf45a94e48519a7cd4328da0964593e3bd3432a1cf20a74340c959af1)))
(br 106
(k 8 13 0xb54248c87f27e4acd16a058a569b2f84a5c49d115a85ba2327222cd9290d2d466a26133f0b55b89722a2d56ecd9786d2b26342cde2647d27e6d1dab924a919258a88898c5f1442fad67ecd4f8ad08b1f62220c952e61a90d748890d38972b5242ed7fcac14d36c64aaa33239392f48c4fc94ad8488913237c8c2067f1566bec1dc4c902cd8aa462c4752052e0ea4092f43a5dfe2d4812645a92e46488c967e8aa1cbe12eb1116b522a17e1aa92022a48b2fab49fa5e91912cd24a43925a692149532799fe52525669b4de44488c9466c648692566a244ee4a66c54378be288549625c9d451264ce79c8d3f4f090c356a03cd465f1113f297687f1da9f4844555a525da17321868ad3b50d4acbe12111b6a1c2db2f438b55b97c76a224a52148d32409fc4c96a265093b52a3b4b55ca7d9b07)
(br 118
(k 8 13 0x46c46d6aff29e4a8754fae41956a25eb527e367f833a369f5c9b48d8b93391b0ca5099d2612a672a53221c3fd0f2f13f1b1166989f8da14869fe434ff97a369929e53dfe2c57267369453fc5cbec388ce5cd3c5686d3296ab10ca29d0a0de3fd245f5aa64a32312baf8953365e87897c369f1510d3fd2a3fd6e970b6ad49f0954c9024fb3652255238690927e361d4a0a54b510d3a96a4a9fcb12561e6529192a5aa7d7307)
(k 8 13 0x8d9fe6d212409321fe6d0a645a129758c3482883ae50248c813fd321f6811fe9907f27ca7bfcda53cff4bac52afd24a496221161fe3715588ff828b1264753c51b2e44d6ba1d4b1266371513d8d84acadff05368b9172929e23fcb9949252e6227524a3fd09388ff41c974252ab123653e7e56dfea2a129986ad43ed1121aa0a12b73a931216ff1234aca453e4683c35154c8ff2e49aa0e4ba54425065c9094ac34436131558ab45a878ab4b52544fae62217c7f0da3a92a41d0a9f08b4fe4ab74085f1bc9196a5ba0f292468aa0e29f230c691c1e230d0ea4f8436b6b51232de9b253689320f114abc4929123ed4f0bf259192983892a9f118aa0532cd))))
(br 91
(k 8 13 0x10916a0da9121b012b6132f15a4264e8cbfc76a121e4929b56a9f16a458ed5c83e8913689f9bd3b252be4fbb41b51e1dc5f9f8f74fad64e1ee21683aea2c38ad42869a2d4a129642ed7fcac2d48b9d821ab94895a456032f84c1c1cc7ba2d1e41c3394545c565e23290a95ff131071021b4ce5f9f8a728f1314d43686838ed495221b55a13aed2d44e95c5a93a3b4991b4ce933de565f978ad24424e435ee6d9596c8988ca1af7959ccb79ee8b478ed16a76a27151db072945a88ac85da494f29f8993b4ce6d2822964a8187848d4af124ab9125409251d5720f25b6a8a50ea5296a92cc4e7430295ee7341881264b529444b564a5ccac21852c8d2116b2953c1d3ecd)
(br 105
(k 8 15 0x4152311f3b262930e24153b1c4deb120a4ed1ea511eab24a4342f9b4959de4e1de12294d51ab4722a9aa3452a749aa230d1218a92152bb626750b192a421b5054964e48c8d254495aa6d84bcc212ed35484a65424d44c956ed988a929d1388ab402f8ab4f4261a1b51f35469254c92344c91a0e7711e4d6261e643cd6122267f9d9b5ab010448db5b48ca5939050b111a4bac929a3c544a62aed2962611146ca52598c3c8aa424864a56c869ab3f21b2324aa5938908869ab5b9383dc3480a4ad591d3c9291b3554b438488dcad4f11b23cdb250ab2fbb6629f1052c4d52952a294da41456d239a9238687f1dd5a23c43a767f36b56120a7cd51afd1624451a2366aad11b051237e8daa553836c450522282a344360e5483f9ec8736b541e72536a956ab9)
(k 7 11 0x7da12928b58681fd5afb2d6233f2125a95a495daa51259a9023eca7888424fb9aa347d94f110339d53eed98925484a1a4a1fe57110f19a8549fe233f0759a85693e991d6224aca1a7ddb311da4ca423889588c5454a956acd)))))
(br 134
(br 97
(br 74
(k 8 13 0x1fca3162970975c83dd3f4cc45521fc8b28633e8e48e7e9758a0c1d488cb5055c8d31fc31a7e9758a448283d9d5fe16a5c963058d8b52c42c4a98f8fe67c6d1620b2d20b2722241d6282cfd2e0fe4bac448963051525a8aca5d630769cac48dfe8f9114152e2e4b54145a97233e2282a5c8293267a8e4e12e67c45ee1728d1358f84bc7ccf93c15a701097a7a7e2665e13258bf59e20433e5ab10ca40a029925b058f8970ea17d33237f88aac4ed414cf8d9110b14bcbd3f11b4252d5892d4092da7915485094b49734e5e2c4814467e5f3fc8aa422c5a62c65a3b5058db3e0ebb)
(k 8 14 0x284b908150ca49917258858b4c1058399ed33dd728520a58a5cee23e9f83e9d515ad89182ac5168d0ee45883cbc95bfc22c778db3d764544252e8aa356225c7b8773f893c8d07205461dccf41d76755c89cc14508a2c4491a5751484a214519285028507bd254228b1b236f7b082e59f1b0fe4adfe2e59f27a88a1909d552ed0444cb2d4fcf75b95626a9499ebb509355491323aa93a85da84555155dc1cf70bb78c449f8a728636285ee214459545b9d5e31d4cb34514b976876c6c93a367bc4cee237053b48d907699dc8d9053fe268b226415078d99e722bf35444ed4144563644c768eab9549fcb19114a5059f896bfe96971fe5b935444ed4163644c7108f1fce275a5a2c4160ed39592f08782cfc17d624c9db2311b1d9731f0b991bfc9f84c97d161d438ac4ed3bc1d7613311097a59a60ce9793c1602b5))
(br 93
(br 145
(k 8 14 0xf1a4ab4cd2e4954950903b93eb988ad492a124a89522c445e3254259a8111622e12494a192e1d54d83c252a1074abfd095aac4053d15e31d0f18e88317e1280a2d5a20e8b0be9f1164f945a4d3d0910aa71e325668ff3c4849e2425fe5f525254056a2d46793f4f0b54b6b25368aff20e25b4f25b0788b345a4790e2b5a6c252a9909fa78a7264b56689f33e361321328b27e9ecd1331d90827d4f4cc9e020b95a9332116a245332d7f8ad24c9f2c42e5022e53f3b0ee2e53e408ff4ed4d589d41fc8b4b562cf14e45828d0d3e9909f204b1318812c4ea41c5f4ca5612d51218ea4e4f819d3f27a788ec3e0e2a30f485fe4bc9792a21ccf3b93f4f25f0714e3f8be1a63197d2a21e3a8b528a4c1f4a2b121cee4fd0e12ed)
(k 8 15 0x809db1517307162929073fccf4c9da831276a9321da5aadc939feb14b8b13c5013b62a49ced67d4c9284460e9f2dd6a0b727ed6494c73f11180b3c66888b352b074c887b3ddb431fe8a99e474ff254b53b60e9313211da1a1e0a13e7541482a6488b55122c4d53b62a212952d440b5424d6b054749ca0a8ea76ed83882c944ee0f09172284b9a193b83bb59f1b0d538a0241c9733d2a20a4ac7c6a8d58092b2b19a6a92b4f458d519a6a926252cda197c1e33f669524ed3f45a0c4ed3f49dab490d59f8d567c049fa2a2049344488b34ff8383cc459e954c8974546a9fa82b3e4a3fc58a5c518b9a1cfd150e22c52a24d73075a82be9f1504fc6e7295c1ddb0b1622d60a7689f212b11096aa063e424494b582cfc76c546a962849dacf8d82d62287212b11054a52a25f096aa041dd6a84a4e0ed3))
(br 105
(k 8 13 0x12a2564b2724a1dd2b82c4c6a95b09078b3d3a6a90512780b5478ac52a1223c92f051fa8513ba985f10a36cee7ed506d6aaa446822cd55a10fa1a0e475114d63633d0f91a350a52d1348d1b23b076a9dd4e101a9b5480901205aa41d2358a546aa3a9a9de12b9123879234f80c2a1c9d3e87a574d08d4ac444f69f93cfdee03dc7e4e9f1132b069389630f8285522691c249fae48989f93c44135564f71f9fc149391127e3e89847d3f3b91b560220a6aa22b94260eb5)
(k 8 11 0x18dda5ac2d1312eab0f72bc57c949f880a3ea3939dc4555e48dfe8b859231464588b57c5626b71076a89f890a529583c2d134c84cc745a51145bdc3c66a496526a889a2c22ce2b53a92720eaf3dc419473f4cc2d6e15f1b4545a88189a5d56cd12585a26496224266a47488c2d134c8a1a0f0b103136a89290784c6ca7a4a27c9513e994964f0b09d2567d9389cc96368784ac944aa126315aa3925a1a367712a4e8a94c947514fb2b7bc4d622548529d09152ed23609f29d0def0b12a4ea1e8d89d222951474ad2ad57b94e356120ea56a572746c4147550aa30f2761de8654656f776c4d72cf))))
(br 84
(br 97
(br 118
(k 7 10 0xfb3dc33dee8faacb924647e2a2868fbf49cc145dbed9f1b0f789a361d646ff067c4e362ec8daadf644d4d226a6c8dff2112e45867bec67c1d76698d355888aec82c9d7220a6f0958a9fc4584a97238c14fecf8d89749c3f85655f38c1d5b33c6dff2b)
(br 102
(k 6 10 0x29f3f13f4d62a88bec20e7efd11d4467f073dc445f647d137baac3f66a464fd20f2152895bf467c1e3a23e4fd2b67bce231b)
(k 8 15 0x809123cd01a7879c7c79c467e46c5d92eff95cb48d883a574d789192231b024cae9af13e853656f146c8d88aa9b2b789f60a11b89bdc55bfd012769191ba1bc47f8ff41e8241cff9887fa36832e6222e47fd0de33f1fe3fe3644c1126f19c5f8294d7fd6c339170178cac8988dc4dee0de67c6cb983a021ef13226517f9430dab92861f6570115f3f9fe3ec4de3218ea949fa3614d78a94839e2b13e895a4ef12560ed771b27a959fe0de3fcade27d82911257050959fd7680bfcb91f65ab51168d87f8ea3dd031d4167e236819a8912647f89ac8cf78dac52a1ee45c8c7bc7c0eaff33e868fc6c939161fe372b11bac8a2256ff46e8214465465610be41d05023fd1b589432b72b78cfd4afd)))
(br 93
(br 118
(k 7 12 0xfb0b97e8b97d9197fc8c236b97db3c0cf237f81f4a591bfdf72124e29434e9e97c550714a34e2a4159e83a068a0714fc54cf4763642c33e3b076a91b2366723b0712d839214b61f237f90f03a9fd2620a752d53f0720a4091b88a9482b3d732b)
(br 106
(k 7 12 0x3fc90898c864653c1c1e73f838b967bec829237f9164c47fa0f414849399e7119e3feb6654c883cfd2153c747f91d23b2b82890a3b070a296a3aff23a525414749595c1532414ff13e9fc1d4e07fa49730b41448d1198c1c95a9a96bfd6a4544564e48dfe2653f98cb5f66d16a7d84c5f629cb526288bee7e6d43848dff1d26278c55323fc8e9fe9fc447fbc4eaad)
(k 8 12 0xff2c43ee364adfe5cc444c9313c47d5887dc6c4cbc4a28fb8d92b53531789f54a12b78a655b1510712b91bfc888a791a56f14c851bfc9fc048b0ca9920e283078d895a0dfe4ade23fc14e7ef1809f54b1d127514ff588f13fd322569fc6cb920e95bfd6a46c8dc9c7dbfc3c63e7f8814064e103453fcf128a8d9ff3d1e34d959f434e8250501172f195c754b0511614a8b91a3614ab914a98c6df6126752047fac4a291d4c636255e2255057fa643c6c648c3793e87d4c85a1ef13fd16504998da9656fd)))
(k 8 12 0x3b6260ad6acc51388bdc44d458881e95b316ac1c262a2c45330123647c23e6d6acfca28751265f8d9ab2b9388d9566acae27051f6768a73b55e2942754b051117b88e9d60e82b54222f724307415aaa7107445aa82ad5a6b903acfe22768529db0b1f679c540cf1b7d9ee23f3f4ade7115a91326a8abcc9a935455e6fb0a24d53e55bb4445214a90b44cfb15a88bce2a99226838ed85890c2d07455e6d557b340e2f39a888a3b1b44c88a3a8abcd3221f137691342c1032183890a6626f36a87d236fb0959f64e4b47d27627050ca26489becea22cfb4e9272571336b547da469abf5623cc83b4c69a94445e6cd12a4ec1423b137b81d642d38383ab4e0ad51056aa9c4d622295fa2569fcb5aa4b4fd82bec0eb1b8291b43cf795bb572cf)))
(br 79
(br 144
(k 8 14 0x2062a49df68485f7f8514fa731113ebc420f453fe921e27d8090746cff3c54f1d06794d023ed098d8930cf237fbb54a48c3b59f0923691bfca19e647647070f322cfa0a67d369da24a809f4ed3ca95aabb03694d7608d1b5e6af07a3fd0736aedaab9073859e60a578a2c5c94a3c516f35b88a972928ed2652b0b222878958589544656254d583bcd5e1030b24625616f121e2e525858d58490f14a5c92b118fbcca8a36254b985895294d5a1894a226a92a99425e612a6aa64539aa5c92b4f42647075db3413255a4a5cc2c469325593f4543fc1d5ef366898bc4ff0f388ae4496224954a7d15348dfe1d5732d11110b3aca60e5c84aa65e2cd2024ac9ec8dfe334534e27d83b54256167d9aa2373112a53c8dfeed5d8a524f11222f709da467d6ac043564e3b63e3b6620fad591c25a6b5)
(br 149
(br 93
(br 74
(k 7 12 0x10593b545c90541c2650536bedab2d22a9197252bf4265e2cd0b93fc7fc1e5aed07d4b5aa42c88c1d9a4a51b35441cceb920eff769e422b351ff05368ffa68b93fe5a6690f2631b3fc29ae5dab5040927274eca5236ed82878a95fad3)
(k 8 13 0x8ea043f483c6c8d99f273fd424b441e369694c675cbb450d23838928be81829fe22a929f4939b6021fe988e2929b41b4e2929f562474ed14d4b5f63fd07769b572d502862afd081246d54c9db07a484cbf440c2e4a0eaed5cb34829163fdda1da751e466a3a50cd37e85376a042c86f298a13c505339f69235478bf487a4e7dcf411651284a67d80846dfafb236338f2ed5c9013f5051726a9e34d28a5cc2e4aa50acc15318d931789fe2953124b4d6a871404f1494939ff052ba4969a1454d38b54fa4c483d1498b5480bfe5a10798d2488a0ed524638bfdda2526ac1c92bc59a1da791073399a750a5299fd72b5))
(k 7 11 0x10779abcb711624af7398733dd7249c92bdde612a78a648aa4a4aa042061649492972b513240a5622f3578f321e1db0f3de167b088abde71555b342b4fe355161f676bdc769fd72172952b4d52161030b4551179b355ecf1aa49e0a3dc6a911222718a9112c54b0526255915a28368fb156ac056ad3))
(k 8 13 0x424af2dc3f50998a2a07bade3f11425e61297badc399e6424b5156eda1abe16cd1e63548d1f6ed21684a3ecd1fe362942366d7db5422d4afd1f6ad5891b15b0b15afb57b3c8282d65b053f63e334ed1db63075a6a52930b53f4cda9c7e164fc1fab9b1c7c19e2ab1c9c1b4c61b419d4afd3b6a64c4fd19eed49c6df609fa0452ae6130b20a4250b20acf768a17ec6e8623627e85bc51b8ea943ecdad506ac9cb936ad4294b52e4958f8b9496161ab2746e12cd798404ff5a8ff6a9b429dfe809ab1d12a0f4510a2a10ce8fbc54afd0a7495fa84b3446d2916a33ae4d510a56cceff2f9096785cbf45cc2c1c63633bfcdaed91aec1b5aa568ed20a84a548e8f147c8fc6dfaa53557648c21d438494382c6c3ce2212b278293180c7d6ad3)))
(br 74
(br 149
(br 97
(k 7 10 0x16ab914a5abfc33c58c55da7ec6c5a852bf5fe294b58da2c8a9014148296aff968ff7e896ae45abfe4e4451520ecd0b996c1491bf67e97058c6c67aacb98287f25ca52e5fad319a768a57e8ed415073f6523b482bf57219f05334414fe67bb4fd8d896c148dbb4fd105969da7ea5dfebb)
(br 93
(k 8 12 0x3b48395ecd16a1daad878669d45c92341dfeed414fe20ed54155e931e224d237f866ca51b3c43b526ff5a883b547e9e244488d0c6383b355e991fa1feb5768ad102499fe2e4ff91bf4989aa5c9feed2f846e625c9fc91bfc4ecff82abcda4146ad3482cb47dab43fe46fd1276a9727fbb52eb11016a9fe4947e9feed9d846df6cd29a19e82fd1727f902ed3a83c4ffae9f419d6234d02fd1feed8287ea0aff222f14ca947892782927216939f5aa24ed5a682e5f6d5968d52368abed5a42c20d33071115ca366abed9a4551b2368aa5b07415dacf)
(k 8 12 0x7d9da970b5879ee3ec8fa1eed0e276ad52ecd24a236309e3350b553de61e65722a937dc4485a0ed51aa811e622515498f34086d1e71541e229966abc2760a414d51faa5928ab20282a3480a4a41d018a901829da9921e8a9158291583ac56ad326a1c5aa1e6419f4fb4082f8aef34c84b91656c548987d93c140df274e9160faf15790b3ed2ed55885792ed50af25d059693a3559b2525a414cd57a367bbec7ba4e8d8f74bbb572cf)))
(k 8 12 0x42cfb0ed89a170f19e26a83c2488bed1a42d1341daa454cf2226ac1d32f31325594341cab20e55a65e62ac80a64ed69ad40be1ee1e5792eab12579857bcdf6cf6691341cf3226858cd79a03250f35788169c25aab9202799563fcab0fa9693246bcd6a3dcff768fb41c8d96a55bcd9ac31e21fec329a3fe5a995a879a16839fe47cffa6a94296168388b404a7c1c91bfe9a6d1fe33cb983cb5aa1aa4c94a22e6b0b123888af8584ba46d5848992950f16b118fbcc10291ca45a9e3114c94a1330b13284bcc4c99f236ac1c5281e8c31146d321fccf19488a6b2d40bed9a0d5a7c8c528d5a7c2c21f5391bfc8d8a57fbeddabb))
(k 8 14 0x1078590779b541ab07859f6899e68d1aa992029d8f7898f120f134e857c1c8f84ca0e7e57c2c9f852d163ef366adc8f9fe7b91d3cc475fe11b67c760f490ed7f91b3fe3e47ccf83a0c79a57250f3668f107d3a932ff8e8ff2972b76c4c29695889bde9ef18ec054ac30ff3b5aa06d2159e810f1929aa3c4ea3b50a99668f113f7994d2473d21dfed51f68089dd35e241ca9bfdaa6d1237fa023fd0195879a46d51de0f1d02890232bec408cb07a2883a846520f198d9076a82fc2d0778b346a887a0c9e97dfe4bc98c6c53a46ff7dbb54abb2023de264ac47e7e2655ef3669071ff2b23e83a26f34058641c3cd013b5323cd4a73222515e680c55a64c4535e2a5132ff107989fed507f9d6220f378c954a25691bfdaa7d0f1529291cc83bc532247076ab347dbb576b5))))))))
(br 83
(br 129
(br 97
(br 93
(k 7 11 0xd3414991354093229f35265fa1252ecfd2f3fe0a951723f4d350952102d30ee7e9a6a127a21b3ba7a0ea9428fd34c3daa52aed1353692a0ff36a443ba9e83a55da236fd4cb342764cc8c7fc643b8df1b7e89f912771fa815b84a93f4bd026b1bda63c45c9b49527a7e9da813fa942acf19e88526ea794c3fa266a484224df1b5494f237077e88521a92a8a829f440aa4869534f3fe32bd)
(k 8 15 0x11914a949db0729e334a58388ad8497cec7699b1b11a7e9529dd3c9dc1ca615cb92628dbfe26294cd232ff2e6b65b1a6409373ba322766f839ac4aaac8da7e2065e334ed44846e2a23652fd83894bf4cd8cbec53e2e8a823499549a74f0812669e83bf52a11e55a34b722a1e34f8bbf54a3f4305fb250812948d9e855cdc97bed1211a52bdc5195444b069f355ec048388d10255b4e9e046cda4a9fd4a60cdc8cd3e0a4dca7c649ba332522e92a32294c12266e15319a7cd57af3))
(br 93
(br 127
(k 7 10 0x21a7b15a16b3f9eadc7e84cc3452bf4f616b0d5bc8c7e85297a29482aa50f3514afd9ec6c669237697a0992f6470d5490d7ed3c111a8a127f97860af5464a448e7a4455a334bd222b541512529fd6f371fa66a0a13e36cf45b8762dca3350a12067afd0da9ca6f05528f113782836ade6b53042c8d3fb58a55b8813c6373d28d7b19)
(br 102
(k 7 9 0x4abc49aae4a7a2a2b4baab2dc7e85aa1d725b8878879f9dd4f55bb4495e2222f12ae861e26d5b85513f1b7ea647e8ad4654f23295142a79dd5649492add190d236bf444a324669f3578a9483843cfd2f8d82de0f2186895295562548ca95e2bd)
(k 8 12 0xfe4f4ed699fa8725e3f4d31fd0e2b5191dc7ea32fb1214657a3b4ef432f835b4e9eab2329283bd054d4d5faf11a64649eb4cfd41c4fd0c921fb4f41c54d7a7ec644d5433f9454dd6e20337515fa17c20d0e909bda73d4086b4bc69d3c9293d90842af6334355cec4156a568812b49516e7d15a20e715aa1dda12186a4ab721a4154f40c64978899f9073f886c8c60cd460a0632875e8569da5e9fc4fb4c26e43c167a24ab729f195e8a7b4dda810831ae7650c92add199f8bd0ee5ecf4ad978d3a7aad4b0909f5a84bad60a20a5aa7dda14320612ed4153534c48d354388126aa19d91b82bf54ab9)))
(br 105
(k 8 14 0x3b48aab44693a4555a55c4c4895a50d3e26e7313d464ad9bced134588ca0556a520a1ddda09ea7d0a56bb6123b5051fa92a325587eab6376921e9ca428aa0a53492a77058c8f38391556d4c13e878d9561cc7d2366d204458439b6369f8488d9e43ca2c41a0421f05496a64966e2869f8d9b6773d52b04459562360256846e0a0db3d589054d51af32b45891a4f4ad11a82d3d5b45887286738d860d0d569f8488b2ac8d82c64b4f41d16f30a613b3b2d84ea2c2d8e650e771b9ea7d4ab514a2344051ab541c2ae2294ab61a14f46cd44b856cd4dab121e2b66a40a95fa13ac12960ab9)
(k 8 14 0xff2053b0516a27cff42bb413e899fe857695b351027f95a2b48152c641fe772054afd1168a8ed119849fe89c153a3b51310f76bfd6a13e79a6225e4fcdc9bc65079da2620b197fa2c2063222ceeab52adc3d88093e7344c48e7a8c9124dd3e56bfc788e641c404bb379d80b735adc65fe89a95164d4ed30453de62247f0b544ade024f876ab50143c2489919a1860d0d3e0d2854185f304609a55aff085988851fead4bae44495a1073d10909d80ced132515b135b8ad7e8a7bcc4d58278ab4879fe3fa0e32a555af426252c3c4fe86216628aa7e7a04ccc4a5a1c3c16b31a1a7cee2549a9eca58c89aa2b112955a1e4912b4a34ec7f8ad949467b14a2349d8a2a5488ff4ec528e6112bd296773741d3e0a2a556a2c1dd4a29452c4e1e48915116a556aad6ecd))))
(br 94
(br 93
(br 125
(k 7 12 0x41c12a40c24ee56848636ff3347984f5ff339788730e3709448e33511b61891cb51b11283c85fea908184861b04a58da0e26e91c244c5131b9abf41c5aa1447123e9fb0c29636408e6afa281ccab38a549f8ab66a144cd3f55842c8636a50e2d59882953590c6c1450aab112d51234fd0e90a061212fa9cb497c84224e2608459c6625164248d31484989c66b1b1128d9062258620e4651cfdff19)
(br 145
(k 8 12 0x81215013f4f10b74660e16e8123af1809faa521a435211213c61ab724319838464e278c35facd1512a896a0496c34f180846e1b192a60e1453bc35fac30ad9a9fa8c88cc844c85ad0c8730d1301868a8a6a215fa0d2a55b9dc1fe6a4dc4cc35fa16a9acdd6e890c1528514292b19398a29447910e9b912a7cd44dcaa4d54552adc9ba9e514b0cb61afd14f9a961a2c65020c64fcec44d45351020a234ad512b712134903196ac242d51656896ad51225a8925b075484850120cf4968b786a26a24cd3f46c18e3a2d49694a835ba36890a318d8280ab66a46d2d2b440c35fa4249abc5211e24d61241e436f2a6186a29c66b1b1460d6b7a7cfe32ff)
(br 121
(k 7 11 0x78cd51d2370524278c1c8ea430f20a46cf13561e3c425e42d583abc9a89acb63e2671f46e0a484f183b0c87a3621f431ab079091d1132126f1b9a80d295216434729490828a15833529ea98c12266e90a0632125a9c3d6f09)
(k 8 13 0xfd21a21a40c667f071090735ba9454e4a528899ab0e024747e96f0930e0a3f424ab784d4d290b780b548e88ccfd9af1879094a4789ab1f20a1c4814f5ab192125b929668cd6ac860e16e1174f9ac74116b7a7c8414a20a511badd162249aa5cc71f20a355054e4c6354a990c1dff331438ea1a2429fd0c60cd452c66121866d0632a502892948c85292a44cd686c1061cfd1230c29c654a232af30c5784498e122128961cd5833782844a62a90e221cc39ecd4548899ac7c1aa9acc4c1a98c3187351823048938d4eb7197f89512ac10eea504ab049ba94ee5682ac639bac6834cc2bd074344cd50d7e89f23aa90bafd10e6695e61c3430ce231a3230cff54c84579863fcaf30d5219a832bd3b3fc418f2c38ccfe0f1b))))
(br 97
(br 121
(k 7 10 0x107212838af10790a5e861f6978ca544291952c7444d17156f746cfe3dd1b8cc948c896c4e9647d1999867983538dc1452cab25efb4b889b3c999ecfb51882a1289a2e7b07397a2efb578ad90946582813c44b913234893faadee2944652ac112a2bd1acf23e3eccf39830a34712a55e1dd173fa263735)
(k 8 13 0x1fb4b2461fb23a5840cfc46c2676a320e89abc45dfa829ff33085409fe4fe465bc225574110ac13c66a52bdc46887236863c4a91ff439e8ff4151283c6c5783d94b137b8a0a32f7102fd92838a141ee853889ecd5e28d236896692c153333ed2e41d131398b88f83cec9fbed5e30460c7cff1fe1fe82cf4da6094a3fd127f11a0fb19528829ff390e2732a4cd44abe36830fd2342ae3e7f89a90d7e94c908ff2dd0e464244acb49694a9ac862624a9ac84fd7dd2d2e4142048d9a954a5860d2cee83a55461378b853226274b0a507b46cd62f3b2428bbed5e1e24f6468d1024353218c869567f44c94448ff919823fcfb2ad2e951e28b8899a8777ea95ef01))
(br 121
(k 8 12 0x11b1464154545adc8c847a2d6e50ca1a24429122259f350aa4d4c1429334a89a9544494f40b559f191ee22cab87adce70913a4289a9eec13992e26af12044091d163dc146131b2870f05f848f743e3b1711d4147bcd4ef133f81ce1eab1137b9538788123a6978a2d6ea50a9879ee0c67b1aa82a6aab4b946b91198d99e83892a3a84a271b0425459ac6666496364962efb4184091b9aa349aa0aa9090c1d0208d8c95b139a98c2367f9294f20e816a840a3521112719ac5cf620e0e3076a90782aa4829211c5aa28b0507183b550228b21204f152c648ea328b91945d1b7d890a373189cd516af)
(br 125
(k 7 13 0x7ea329728c22683a32cf3fe664667e334ff8d88990519b358da250714a276999ccab1957d541ce36425ee9f0d523691cd6122944b946b92bdfa294ff182af8cab407384a2618dff335584cd239a9fb0944cff458318e70944dee51921135909fb170ad9ac4d5f01)
(k 8 11 0xf13dc77123305ef1922e90c1c3b867c14ff8c8b722c99cee0e831826791d25b0583c049a8958384acd5824046ac259ead10527f191dcf627305609052149ca2ccd8386090567cf49184b4599b078e8309e27b26a4ab04579fa84b3d5b1b0738497221f43669090c250cd239bfd1241440a6afd11d10a9f39c248f8e61fc5253e73a1bfd82113432b47fa0cada8656823c7f9dc149fbfd0719044d0e1e50d5a1127341bf54a0fe870f16688d2b5729711b3b84195a80a2d6e2367721f538ca9411d2b5171b7f9350b745cce0229495224ad4661f3103fa0e0a1dc42a2c22e6aad7f8429133516f33808294853bc8553879254744294a2960210e529fd5b357bb0626ab)))))
(br 134
(br 105
(k 8 14 0x4ed2341c245aa56aec22d234556e455230891f51a1f5ab012b56b13091568950ab4292a56bb42ad22d55d856d2d3b10a6a95acf588b1021e6b01448bb83b54919764f92327cbb43bb56b0909587907404ad5a976af11a21435976d5409051058da34d510a33daa819e91b0429aaaba18850aba1b563e89a5c53e028d977231aa4286ac7636cf3b8b125c78c8c8db3c3c51a6aaa55a1aa82905142d58ec6c8293f43aee0eb920a2c450a04a942845215152250710a5589ca3a85246367708ec6e0aa9468972250711a82c0425d0740aed2ac3)
(k 8 13 0x22a3dd12b70895bb34cf19a67c6c5c91533d9a0b987b3e26ab21210e4498d5b28c82d0e7e3b62a414a1906d520a8ea76ed838811fe84972ed04fc1d722325ba7d9a2d45116e4f9033b84895245192d4449524894454841a24915b8a8a5b074f9033b7fb54569aa25441e86d52b6121fa851fa952a2d57f8d550cb73f46a8388c707a19fa9566a6646bb0f746cbb5089cc15521762eceea11424c91b1dc8358bf49193b9f8ed4153f5d93513f9d99e1633982bb6367baa50a1018aa0a216134b13f508554fd52a311722b079dabc5895242bdc2a4fe20aa95783c60aa98e850c550748c6d1a1228e9ee8da64a966884a5c205473f2bc2ad2e44bdc4160f1b0fe4492e4ed5e7bc0444a324fe0e3b481266460f63b5058ca0ea18daed2ac3))
(br 139
(br 97
(k 7 12 0x284711144eec650c54388a7cd6c641c83a863a850fa2bd1a6983c4f6af13d3dbdc579ef192024f5197b9fc8c9ee83b4e3a5651d1ee6995e1dd193fd8dfaa51e25c91b8a8f746d0a46c8e8d35ca360a26a8ec6d9aa91072959a2ad192529aa049aa32a57e86988f2ae6705156fd8091b15e8d34de695)
(k 8 14 0x54bccab1da254ad8d8b11faa57d8a5798a1c24fb44c425132060a4251376a744d4ed84972b526a76ab4899e63ce324edfa44cf323b1923afd40a9556c115a152937d84fcf4ad44cfb55b34609521524ac1d22568952a62620b3520b4326e3351da1bf513558cd22c97046502839ca022e48356abdf6cf1096a9138288793f097e95a2ac4153a9f13a8108d85955887cf502857695a236b111b82a052b090ad55c4c13efd20a9d0fd8ca06761e64760e7ecdc3f6324ed1382a75163f41b4414fcf4ad22a82a3b078d887a3b053f4f323a3b4fd474a68155a95822769f20eaf2031313e1da568769ce7a9f8d9013cc8a9829f2b55620ef32b43b95a9f6ac256a23a19f019aa1467a0e46c14277397e825e9e5341e3aa514214d3d9d9078db5417d0a5a91b82882a0f1b6aaa572d3))
(br 144
(br 79
(k 7 12 0x16a6aae4c10ed60bec045ade3aa5608d55cbcc2626094b43848d57f8cd14b1d13d334a28ca86d5838a51feed7d8a196f1d2d42661252972d5143466124f5197fbb41ab19132b77f919849094644cade0ecd9190913b8a94326e78ade3aa51525297241e12d579aec6a84ecbb87bccf75280a74b60976a5176d51565d891a36ed39ad612d3)
(k 8 14 0x47c654afb19a44d076a889a7641e3a2ad3b87b4c8ebcd4ab72027993b20f134246ac041ab0784bcda6b508ec04fb0fe5ba3af30cf8e84de0f1d79b4d4a34c43e26ff3eddac1142668cd1f67fbb56a053647075b9f5aa3fcf30ed8d8ed7f9e6fb1f69d9194d6464748c88ea9a9e9460ed5799fc83844b351d1573d7f878d3c334a2ff27b3b9191d79adc474d579879c744f5e6d583b4d4abb2263b4c1698b535602304579a6c37987f8d3838d352b54133312963635499919197f9f6ed143558fb3fc3ece2ab7685351183d0d321fd4a247093fc91c1daacd5da5426a5ca356a186ff0af2e66a4cbed9a3ecd32367d89fc6c91c75fec313f48dfebb76811d8dc1d72d310f41d72f31e60baaf2e60e48c99a47077faedaaa9))
(br 84
(k 8 15 0x1aaaf46d72f311a07b469da6691b1ed5aaf67bec569aa416265785ac05055cb4c799fe8d8f1236b94691548d1f27a19e85254ef1b7e847696ff3dc5195e7bbec7fa463ee2a2460a67c6dda3dcfb11a1231533ddb1b29aff66b0c408b911b44bfe0a1865cc8c8abecff76899a3a2b498a3a898d898c6e32ff6aaec106cd7d8246f18e9fe992d441d197fc1457972465feed20a839432870541d0e41d055c90526707578518991b47121d071b23620ea7cb43d90ead10a44cf62253e3b3348dfed55d93b45505276d515a41c83a1daabb083b5576af042a363a0878ec1daa41d1b82ae5a608388a3aff11522a2163b1b8394546440c55f621495475feed2328a878c543fd467ba163a232ed4d48320f1d8dbf48f9e24651d7f8891db3902ea1ddabb11b1d8dc15873f)
(k 8 12 0x798849cc7f96a3fd5ac108d6a96a56ae439b35571b0fd26252bec2d4ed354cd31d4c4c4be609f62e4a5829fb438d88d972b5354354f18f884a767f47636a57983563b0119a474f152bf41e6d544a3250cb73ce9f092324f46ac6636294d52d56eff91aec176f313723dfb3b0f17ec8c8ea0a23a56b0443aedfb1b5294f16e5a95a5dcdc26ea5459375da045b976d5039b04b617743438589825a8f352cf4ad9bc6e12d3)))))))
(br 71
(br 97
(br 94
(br 82
(k 8 11 0x425054051311b3ba073720a9093d80bec20680a0ac1399014155f2b12b1e67da5763578fb2bca3939370cf33c863609cd8d464593957a043fcfb3991d938ff9c86781b04ab191e6486362031724ef311779879bc4c182c6c448f34067a3ce33039b90324e819038ccdc2034b46cee448f38cc862646d2709bc9d8278c143c5054752593c04908f34d63282a0303959fc7d8670d2af24ec19591b13b519168dc7c93a3249e02fb0c193916194ce578b9404ff2bb186923e8ea336d2569afd)
(br 85
(k 7 13 0xfd2bd031163f81e52aaf14f3c96b032fcc48191d40cfe57a249992b47c406567f0adc351d959098fa344ceb64ac66c623a8d10a4ac6434cd642101469fb33206fb086a0680cd4ed3fcea3f8b51e280cd4ff46cae9a970ed0a2cce5735828af46df64b5352273923699c744852f2b7f87f10507f89cd6960699aa5e668d8092b7e9130ce89ce498ab2464cf2b08d9ac0606c1)
(br 81
(k 7 12 0xfd4848fa4ef31fa46c042132740df646d1322703416722362727589bfd058e846a6a9dc7c1d48d9ac4c1dd2a7e91afb80b04415097993b404f38f8f32123ce0b378d89a880a73354658e4064e6b1398cc6e26cf2767d9394763640c2a681d14e265414851da8b90d2367dd1cffb29d4969e6958c822c389d67280ccc8ec6dfb07)
(k 8 13 0x46cf3404809e7270c14047dc851225a60cac60a42fb938969832b3f9213c49aaa296a130110595b051a971096388b83895a367f22695896a12fb3990ac725679a2d9e1078d8737dd1c459053f4fe0e6fd638829fe7393a072b608fd0c193a064144b4fe2e51a93c3498a8b19b18819fa952064d5fa75a6cac3aa4e1d65a3ce12262849d5fafb4bac48d93141e56116ff41e024c507798fd226405f60bc90a1ab5416568d4b9013ec1ad9b072027d899a4e7eac52195a5c7da0e1fe6320e7ea06562568398c8d80b052aaf))))
(br 99
(k 8 12 0x4f4db0933d42164971099ab3d6223b2b256af0b9958b99ccd58223423542b911a60abc9aa322572d4b98249d1b13595cb59eb14ac145b8a3284b19da3611aaf14d8a85ca3a8d60a845ca6225d0a25c9aa8ec14aac656182a12e4256952150612ba3a54814d4eab17dbf4828a49d5f6578753ed7240c8a9831b22a1460625cc182cac4b8a49f4958a91541582fb58bb48a8f34587ec543ee2a8d1f612146c55e69925626a88a344ad1b1579a555ecd)
(br 129
(br 82
(k 8 14 0x1513049512ba88fb849fc4092b36adc488f19592ad309397a3607f8bcd5191fa82c9df63f4339175b0a2965a633a4c5c92a809fe576324e92a0240480a34da1fd194a87ec5d154660e13580a4a8ca2c3f9a69524a465114583f9a71136bc425632ff95d34809e653656464b70fb2acce405828d22695b4e2a0b52cc4c4988d33cac83bcd9a4e457e3611b497f92b2b76c843ce7a6694d292ed33476a0435884d34e66d2564e12aa3135508fb2ad82668a1304da334ed4099d1a2b68c8889951948a5680857b7a2d6e5445469a58e2b2b27a7691b1b080d7e6afb26a4564218a02ab11595a7a454cd3b6429a8348fa32bcc268ca91aea2c3cd019e91141515406566d1397695d2362a8111a953f888bcc445e66d11133c54244da22b394092a4aca39d495cecab2cbb5a737)
(k 8 14 0xb92c425d625098236858a5cc14ac142548d8aa0e41d4f20495a028d60821b2b9aa35055c8b908b4b88b17238a060e850914ad829558bf451c83ce4ea2244ada6852568d5587526260aad7226e455f62de0e2e656750fb3a87522e1a2a2a6adcda4aa45420fe1f49545a0e0c63891a674b9832b21a408fa4aa4562ed0751169512b3108b4a9423f51948c5556cd05124dda468609f5625343062a8d2530d236ed1b469a6a8b26e3350d23655bb6264d4ed7d90710d3b535908d3839ec3b652fb36d1c9299a2e4ab28a972425ca62511a6937691b34c5ba6a8b86cacea0a7a4f11a69352dc3eb4e2b2b0b734e2b077988acd42e91a86c4602b5))
(br 134
(k 7 12 0x41c2659a5a90726b154acac33c895185c96a972bcf69d8a119e2552eb1096c54e612b634bad44559a25d2aaf95c9c8a8951627f0b14165a3f4b745a5c4aabe5622c4d51a8292d424ab22ce290a5c80c56274b080cd52a44dda09755a344062695a0e955c888c05075ab4c6696a12b7eac49bbb62a1da670cecd11a1fc6742942b911a4aac59e414ed28c6692aaf2d44ed2a255fa2550912b5946ac60f1b)
(br 139
(k 8 12 0xfd4cb341d4b19aad43c51b828f16690506546e6ef19a866c2466ccd218c91f10183cccb087d78cadfaa513d3f89cabc7dc853746828caf46c048cc1e3a2c438cd4589075ca1457a95fa19f35256fd20e41c8ea56fd0fe46bce2aaf0fb93913292476272123a9acdd1a7ea959a8113579a024ac52bcd01202295f72720e44484a3657a95e628caf80a362a2bd1b14a9141c29e57c44a5938972d495abc46a966af3669271f6a7cd493a671926a96935466668d8c146caf1c64f2b0af9a9359995d93c060a20433df73513ba493b8c8fb9aa942bd2615e58a44cd14f4bae66a07f2be6b630c1938998a193d855f4d52cac4949dd354aa084eec2a51023c91ab99ac05fa95)
(k 8 14 0x10520e3ce224d60a41d9aaf0276669fdf73509382c655f150e28c85a9623c9828d16a714b9071e683c544b54d4566a1f6330520ecd57ccc82a2a1cc589163fc55da2947314a83abd9b1b08dc556a60882b054a404b1036c1582a53f879ad4cd3b42c65a60c152e2767993b80c54445fe79b345354a60a2b0557c9c52a0212eab0e280982b529a48a960ad312e698975587f20e8b14d4d4ff24ce6c118296a5d6226a9d919a6a0ac1075609fca6a5c8aa2c3fc6c8ca0a83a36d35286094b19252828c12964e66c6c24d019a901a6c555efd1fe3fd4210779adc8ca859a0ed2891378adc3fc67669db191114760ed3528ed1a707052b4e0f2b2268894534e0ef34056a256fb3cd011323cc79c551ab529a7da0e4450729aff9592712e529dd2b41de6cd11b7f85a94aff95bb52b21))))))
(br 105
(br 99
(k 8 12 0x56c24b9127849aaf31730320622aad8491d7e8c133c912a4af76c6c4ed6e2655a1274ed5a7b6a8a908b4eade0a4ec54c15da276ed0d59dadc3d9278d848bb43b66248b5676ad848ad20a7d5cc7c5696e20a415e6b724c7e9aa4487315ab71aa938aa655e20a6f20ab720a9304ec961a12737a760acf5ccac33d3a078c551a67aa4c11822e47d67a760a4248a8eab70fa84a346785b8aa655a2a4b71524ec8d2655b3125650952424991f55b1507d4050956b3dab13)
(br 92
(k 8 14 0x226a789733cee42e0ed5092c2d0709724acfae88d0c2ab24c6fa6c05aa295fa12eaf12d3f4c21859eab0de3ea960a5acac13ba08fb2b52895c750f06f2171d95bdc8e80bb2ba09be43076a88d046a5ccf22225682a5378cf1e2a53ecae0a35480a57055aaa43b905202d52b41567792c2c55a0b131aa05d4aaae4b2b4b89cc2d2b042aae5644d2b3bc946a95b096790542d091294ad2688ad60f0d1aa0daa52990535612444a53543d92b52c14fa3056b03)
(br 90
(k 8 12 0x8793580aa43b62b0d0ea11b3580c0c6a87521aad20aa95b9f48a9823989f49c1db1f4f9ce42276d53b61a22a89a0e992b4ab1da4447321e2a3b5829f81c247688d2662a2644c62a8d95895a6495a360eaf20e41cf795913879e641c6acac44cb24ed133aa2e064143b6164ae0687a0e11a87bb6272112795a6e89c45521db490f39e8a7251ee85a0b3513d84a1603694e162dc952113b36cf607372067692792903142f38a8f38891124e49e4ac182cad3ea5)
(br 96
(k 7 11 0x7e8fd24e0aa5083a2d4b211da41495bb5220ad46ddb358490b22c22dfa4948b82c7c76c84495fa49d2522e0a24f0b1270576cad4a9f1fa828b71570916e55c4dda085a7e123e9171515622d2b9dbf5051569da4e23685a7e1223727958f789bb54b03)
(k 8 13 0x1d5169d1aa7691186ab43b62a4ad0d82aa450888c5493a76d54355b09044d5b3dc9e1a42513819055483b6270307b3e90744d1676c353a3b476c0c44ddb0d1038491640ca976cd55a1da44c8b56c349390789c0c4165644d160f70d4751376aa5aa9112b4343e9331522a8389d95c14d511589bb552af26e25679cee4a4dd2b27b3b418d58991f24b0b0f78fa2d210ed398a7a770b3dd172b4f826a268b1da9b885c760e474ed89c84889ee26488bce2a222f38ea0a44c504a249e230b415db2b54842e6e959cc42c859ce6f0922a92925426321318aa433d95cec858244a9a2bb439b565727078c14f65583e93a4bd2b7695b1145c4e06a5)))))
(br 85
(br 94
(br 82
(k 8 13 0x57ccc4064a22e3a8ba8c859fa3f5095188bbf50941c6c99a367bbcc9898224298bcc9ec04ad27a56a3283458809ac755ac0c1648e9d4ad518fd2a49c95aa307fce516838d89711d80a0a2fa2cb579c7c3f4ff8d87f95efd21e579fea908b2e5fe57c2e6610545ccd1b3dc8ea0a85abde63047b9254067a8b24a80ad6072b05bc252e03ac5d8284c2d46579050ca56913351ee26b6f2067bc5cff191019aa3a40d019ba42b71122048332aa48e9574cd063dd334951d3a95b0b45885899c04f740e6a751e6848af80a4a82a256a1444c60640d12b71ee84a430b2a454885289031976c4c0cf1b3dd0a335032a820cad19d0145ccc89bdc4ae424852599a5e1608b5693195a033322ea325692a628cc0dfa20a19e32814c44193579c848986590c0552fb)
(k 8 13 0x2e48188b7db347dabc40d1621289a06b543880c4cf322679ad55e8903185bc75e6af334255dab9959334ac5f15285d3ccd12199bfca79fe809e6af7d85328c5bccc5799a4d573630fe5491a5b15e24af7425730b89a5c4cd03458977d8a310b5ac0d0e25c4ba06ed07ea16951fa85a152e535c8a7c0c5a8fe45c4c54a1e2d4a98197c7da26976683cd172b11a3c9167688b44c4c1e68926aa9328974abec2252b85880cac46a2626b557cc41947521516415f628c4e5470b0b50ad3b5254762e857b83a96b3951c4c848b589c0d0e226891f68d1f65509aa3626405f665046cce5626a8d89ad55ec1))
(br 102
(k 8 12 0x1173dc86a2efd22a6794b1f1ee7e8cf294f73f6c67f84cc544088354a955f2b054c7e2284887c7e421fc8d2a62e08b14f9aa548aaa55f1195bcc19e367b84ce6b1114b1926a4d6231557879a5ca311995abc464799fd5e8b908f715e9312e52a8c23636f38b8a51fb1746425d1b2bde614aaf95c44998678d89aa0c9aa232b2568bbcd5f1554bec222b5af8ff3de6a8c8af2d44d62a1fcb752a2e4252c96bec79c249a92a4d52e5299ef78b813256a2d6e16af79aa5ccf8684d5f611b357b9ec7dc544a8ca4456a9733c8ea3246c9abde2220642a554c4c22c90a22b5958fb53c2d66a54c4c11a3acd56a5f988912b45f0f245cac76a1245c4c4ad371c48721865222ad2fad62a2a4464ba4ecff3de562aa95cccf789a2c54ad54b03)
(k 8 12 0x5295ea90f72bd521123295a911da90a9517132562961215a8b0fe2b516a589c0c8795e27c7b9f6a99890311a85a541dc7696a71959f6a94b8ed12e95222a952ae4354ad898998828952a5db3389a5c7695a2270d3f50a3ec89bb5524acfb44cff1b2561fa76aa5f611786c2c6a9daa989bdd72cf26a859720a38ec2d4a295fa4dcfb2124ac89257399d8b92bc14e72a3a7c2c496169ac4dda15eed2b48c8ad0ca3a902ed8591d0cb3b7e91d07dcae16ed90a95161fa7696af71071b08da1d1a4d55a2e56aa34f8a514a27c8182a3444e6a52ab47f8a5459f6fd102989313ed2b24b4f5c87745c40a6b1b48612484415355ccadfe48481116b70b55c9233589bb606c1)))
(br 99
(br 125
(br 81
(k 7 12 0x4d481102a91133cc83668875695e8d15a44cfa3b5222355eb1152234fd3b56226b132bd5a512260c6bd5c88d1e6bd668a3c9d1f53e12970cd4451a7684391b3508166a26a96aa242560a3f4ad5890546811a3ad1ce7092bd7a07d40a425ec9ddac1)
(k 8 13 0x1358491166ab46a84465b1566aa44459a213355689d82ae44459a19b154151a51525415355eabc465e613e735e8d545535568d5274bd2329aab6260fd4cab59a12ab12f55e8b1622e4cd2f66a938b12f5fa2f48535466c55520c182a2b132bc3f6621aacd8aaa4ca2f411a6ac5552cd13a1e69cc551a5eabe7a22a82ac44444cc5552cd26213eed6088d4d59eb90cd41515469313057aaf958354bd898bd66aa4768cf24445525a39f6263544a9ab471ab3584ac43052a334ed41476c551a4c4c15eabe322a49d8eb27222cd11f46d17ac8cda3bf4255fa8895e40d174664eed23213ba3c661233e26d513e0c3631725792266d34f62c4bd4b888a1289ae4465aacd67cd4898589333b488889226d2a50e57899152d566c555a83))
(br 121
(k 8 13 0x9aa231d1254d612bd12249e12d51525685bab4becd1162a5aa5e85bc259a89054b36224748dae60a2b4731355697a6ac9c6a8b92b66acd84b3c5496e1325bc755a2dcbd12e46c1f53b2767c157226a8eaf493b55114144c8fa24d2a116b72655a132549ec936ac555e22b030999892e11aaf116b722e4caa62a2a59f1166cac16c6b4b8991114d509468ad2a4b74cb348d946bd057a4e4e8c9099ab5662162934948d8a92da64669aa5b8a4a35624d55b098a8cd2368c9f420b274eae4a49272131941ac44ed358487d22a9ac2546ad19a414fa4caa59e2b48aac4bd2628aadd1713)
(k 7 11 0x2128b917a091719b099aa3afd162579824759f05212152ed449051db09608cd22a66c259f1f1aa234bd4b90108d5889d9f553058a8ad2f45e91946c15820755e95b354641f57a6aaa45ec04a5a368cc159f13276449052e493a3709109aa9225685ea0b09a3ced822128d2b4971aa8908d8297ac18984ad52cd1da41495bb582b90cd448b12a62a60c4d2703)))
(br 103
(br 81
(k 8 11 0x495faa542484a0f1713e56c344f8839199c95aa58ba1b0b3cc6a87d869053550d54c4c909078b8ad116a5484254814887522a8b0fa7ea044567693a554b1785882a5626c120a3360e49e1224afd3345264f090fd528fd668fd3362e33486a6a4fc9e1337212276a95290945ced66c1e364244253e4e5634762e0f18ec5cfa1956323e3c63283cec809e2195534f45a96160fa2b5db530de84866a4b1b42cfa7698c2b48ea6b01a59094048ea0256bde7620a4e5027d85c5e26bd)
(k 7 12 0xcd2e6563f46698d7a45c2327ea95825ca7dee3f48a89f7ea7684ac44d53e1ee99c2cfd2a54a66af51612aa509595a9527c4f8ed9595aa98d8ad27cfd1aa769faa97bae526fb1161cc49e569724e2172b7ba7c4152e20b1b3dd26a95c8217333de563983ecae4e257273de269709bc2c58c64e62a59a12b4b8ab0b1fc8ea0a9ba02a952a2d7af3))
(br 91
(br 121
(k 7 11 0x23f0f3dc15e4b94b1195aa42da0e1fc931ee7395c0c04b2be670790907223333de562952b2524ce230781a2c13284a94e62950f10784c0cfe25a7d24e994252e267072672b578a9a5c4b8e70920689a0ecd082a033312ef7958959fd0b28a82cce0eaf23a27698c3e3e4044b13b8ca4b039b84150157ccc9dc0cf79594b43cf789a9516bd)
(k 8 14 0x5aaa40e6757696ac113a090ad6574d7f97244d078489d0fa4e82e5fe898e72b3abb49592b898fab56083ac4c5696a2b49d2d4c63b4b53a9411e4b54ccad9a26e7510b9baf44f4ad8aa428c91983945162d595cec39860a2b3d0d580922894646aa2aad9d856a032f1aa8ccee0f0908aab7639b8294b53fd8e56454a5122890a58c9098aab48aa33070ed4d4fe7bcae76cd0cd232d5449212ba84c654a465824d44491152b34c11524895a56d121f52e4454ad595bfc529054e83296a82a74a5768f713a5495a2b4fa495054d54a4b5e8912742c62a20f2926e5148ab47695a14676a56a8a5065295524a5aa91296294b22f4a59acac3a90d455325290d4d5154a5aaad66c4d1703))
(br 94
(k 8 13 0x13d465554e51d2b49ca3a56b049c9e2669fb0708b3288b8c95a08b80995192b582475393c4b51179cbb4568b141a2e0f0b0ad406b623a76c2e0e11722e0a83a0c8288b9ac0422e6a49ddaad60c4c48509858a9998a91529ac4d5a30449d4b0151860c4d330fd1c4a99992114a8095a54cce168b2428d91b4ccff8c91946d21838513055b5312780c5c7ea4e28ab1bf52785892c9c54bfc83a32cd99cad06fb1463d91616c8ba6a529ec93a2f0b0fe52e168b988529f441481294fa295324d4a55a9ec99a027b94528aa9bde168b9590b11793d64496b68114f49e1644d1946d17adcd446501485522630928b2748616a57d8fb1053ea2e7d9ec99a2c45cf67d84094b3345c649088b4ae0a8ec2e0ef3)
(k 8 13 0x2d6430749c2c83846a172b41d2a45d52f311752845a2ea5898a521c22a9a92a8d11945a9507211114684192695106a952854a4d332b05291554902939582552699116a556c5df613246c55351073db543f91a51a94838fb8b84554d49c44528d529488c5527279588aa4ca53ec7d911455272b9aa54528a59aa2c116d5838265aa52c4d078e846c1cfb8a8a514f8bbec96c1c12a8d8a8951954b2b88aa5e6cd11a5295a5a8fd2d495c152a10147516a53b4475fa83840c1c4a91d40d6e163b482a544e54a8b89c5d4622a82a947ea2a82a4c22d4a76c8422b0b3f54a24cb112782a2a7ea952a11b0508d9cbb4518f74e506a540c5df6c1))))))))
(br 92
(br 131
(br 93
(br 84
(k 7 10 0xa692627e8712b499d65ab54742569325ac34a83fe56930fa9f5ac146189dc7cfa0fb4d4f65640d1f46dfa30e3aa504fd3e43cb5f62224854a87090cb50d3aa4d6ad5236888d58e8a2c4606254a518652a0c254752d4fe4759e9307596a0a415425aa7e562770313ba8c6e1aed)
(k 8 14 0x4142c65aed1db0b14d4b60ad3091cb5624b5da0fb58a86524a60afd0ff7682960a669da5a94c0f2d57696a71a1a16414a512d4a87d3fe0aed7ea7c27d6a12a4456a9f668a6840b4e5aaf03cce2b5a1a7dab210933556a4aca293e4252b237687512d4aac491b544f90927cea6aad413f3721e3648e12ed075768849da9f6a89f5a9c6862524aac5fa1634524694a42951054f9aab503aa7e8a2d672ed858b10a79d526ad07784b5449ad45a88da5ab161a129569c3427a86a5c424b5868b59ea7daa24c872529f7685ac3424c9f5a92148c8da46ad43612d52c616495a88b14ee1a2d4d513e59948952829dc6d2384bb4fe12ab129e2827f48d2f84894a4d6ad569895246a513191bb47d9861429576ca5fb03))
(br 105
(k 8 13 0xa11431d2c42bd1b0510b9ca3a475faa507b42d2ed5058b0c61ca494c5dfa2121e74542d2b90a5c1274d90a5aaf6a82c496c4c99a3ec34b85894c5f57cae0a952124b85289594b0dfb03093889452421272ba093f1272b61a2ea58e88d204b714579a5c5aa4c4ae5a4ae828b96b1112e25e2f1d6a87b0eaa30be23a7ba7adc8588d274f6af23a47636c325a9985f14e961271d8da171715e0e629a34a52dc46b0d2e5151d49cae0aa90d5414f620b39858d52730b4762e24d6a25e96b551d8489ca3b5b46c214954b8a2cbccf49cad870d)
(k 8 14 0xf301cd3e54c6df6931da2560a6a8ed3f49c89595c144857a3b42566f2c652fd4a895a54a92f60a837d824daa9f13ebd049c85aa2f60a8d1216a8bd828d58ec2c8e83d92b42d07216a91d4ae0aa979abc3b55e99876a12d5818bd212cd17b0579adc4f92a1fc7dbf41e33b1dacd41c2d7a1db03133424ed3ab344b93b42d06bd5ba8c2554220495499053b42159f1d095c151d0a595bb59e93548fd1da3b552214957ea1c245da52ade0645cbd11d79cfc769fb0312a5e88fd8c2360a2356a43548a9484829fb1f1da7e91f2560a5ebfe6616b2928b0d129a2bf6072b11a41552253037ebed2e1bc51c8d9be7e7f94c414ed10b1d5485290b1d7e9dd46c3)))
(br 125
(br 86
(k 7 12 0x42cfd4b8fd21c528a521e067f5d95e2c63fc445d99b0b12625a7ea0d2e57c5d9e9512e6095e354fd03ca0d4b4b88d57cd59e9f0d55d88b93388a4c3b5354b622bb67aa42167ea0d2e21c8511a4261621dfa97558a31fa24f011866a8357af4146bd9681ec975189749c8d10a27ceb0141af66a28a4a88d9ac6d1728b11768b10855e962a309558830ca48f99f235e93176898af442ac48d9aa0dfac7)
(br 149
(br 65
(k 7 12 0x46b047f07e9daa93f8a924eed3f4bd4bb0c3f90b47cff14a46d627f4a8fd24652bb552bb1423b4fd588769fab123e54af52e2072512a49e4a48d311ecc13abb49898229bf42a4f623583054fb1c4b91141466c2d763b505639eecf14d2e8a99693a304cf4684b91b3509560c15fa2342352b11668fd19a82ccc9284fc9ccd25cba205353dc2c66b3d7aaf)
(br 47
(k 8 12 0x19a5eabc1028d2560a2631166866c6c8bbdc2559aaf20a669daa967a4c414fd3b552818bd1530540d2114b8fbf52ec30911053f56295088a0aed3f52aa53f8b129476a0a7eb0c5898d2e1425aa0a6795e9520a7e8cf76aa5265346a8a982cb48887324ca919e60a62638da16ed12a4154afd4faec29986798fd09588b34bd57854cb4fd5d81e616971faaf085a048d4baf4578714b8af398f6a9998cd1da7e91a9f0cd469fa951aa4459a769faa98d931304bb242971da669fe06ab)
(k 7 12 0x9331cc312a528634b893b5493bb4fd4faec4a8ff1febd4b8cd294fe46c60c0d3eab0c1398cd49abc152936791b40c5e9da49e0a7ea5d862c4cf1054aa946099e9329e90a16971aa82a9a35505968c133c6d4450b769fa9f5d84450b9f89510238aa59e42dfe971ee5d9352a4fd236369f558cf0cf4f9528d2d446bf423622cd12a46af55e53)))
(br 167
(k 8 14 0x146498a31aa934fdb4485525e85ea8d8e35491bb4bd4853f5518e27c27d46bd85876b1c40dda40daa9f2f4e240cbd08551b1dfa6b05eccc90c0d561dac71fb035d8294857ea5d8619b1713a40dda9f246415018ba42a94997c4992e578fd5183f60279c5d2a234445da26b177eb0c90aee062eccf20aaf19e40c97619053349995f2d558fd5d97d521174bb0c0bf354b52eab08725caf80a8d7a284972ec7b1015e911769faa363994578a31770331c445da2edaa9f2f4e21052f52ec30975eaac798f35eabc33c93a4d5e9f468ab28c679769509755946bd146829da9f85833d116684693f215ecd497a66ed15e6399e8b8af0e299a2e989339faac9faec2edaacf88cb48b8af93888a029722280b3e5b0554882b1d0b48c26a9731caf33c51a96721866394657cd6024fc5dfa53)
(br 50
(k 8 12 0x3b48bbf44baf4ab206bb17a9f9057fb1c5db3c5498e5eabc3b44baf445cfefd618ff10f3f6393f5d8a92f4c1578f31fb012ed9f6705d9fe0633caf5e851cc4cf6383faaca32550314657af49a99a2349d828bb28dda7eb1efe1467997695079a5d5651af43f546c78f9ac5490e3f4ed2f546182549fd560fe951faa95d83f552ab24cbb67837a8d8e17acf3055e471aa76828c979ab0dfa3f4ed1aa769fa97306063349699ed513f46d1f23680b3d1a52bf5520834eabc4fd5e52a8c42cfd6795e15e67cd509415e61866795f3525e7f91349e6a91cb602975e9011014bcd45e94588b342f64e2bc9746c1423622ed14620ca14689d768a18293126b015ebf58f61)
(k 7 11 0x6189325d9f170971dac32ee5e12e5f1da295fac32ee7e334ed578d53b48bbf59ea920a176679d5da24e90aed4a0ea3eaed6a2069ac45176aa7c8299e0a94f9d5da66b1c5595e5294655490bcc4b6ce4852d2fc052e1d47d2353ebd)))))
(br 137
(br 59
(k 8 14 0x12e60a4c4b982a307b09d76b052642c8197a7b51adc6a9313d9823544355a6ac8cc15b8858f70509d82ac52ed325a7697a34c34e1ab512751952ed146bd918bd41438a4223aed41480af4f32dd2c549a6908e32b4b846c14a3a564b9352d42466b057fbb58210346c1446cf754c740ff2b81bb41fd0a1fd2ebd52b0c9a95234d6a2a476ad52a2f4ed3fd462f44257a8517a76a544687176ad42b4cd11b0d4288d5a8b1414ed4ada52e08d9eea961c748b9254c606ed0555dc76bfd46879ee3dca94b8c33faf54a3b48283a95b3543ddb0360aac8484ac344687b4ec15a61058daa4414bd1ee9634c7148656976190d1db512968dd0c638a52b637351e64150f3d91d23a2360ac33b636a94988d334335ee25ad382a546a99a12b2d82aa487884a3495698d52349512a5091a857bc344ccf78b8978691b43cf754bb556cf)
(br 65
(k 8 13 0x7d22e8d14a67b544b99ecd15e67af446d7a8ba06ed105354cd548d30cf57b546099f053b62e2ae0612eb7021a16f328e62af33d7a1099da373524acd19f056388d2550308d6099ec70af46a5ad53345195e2dd2e30c6196f055299ebd11b5e8b781bb6c26516e5591b618d32ae1e2ac8db0dfe334bd0956a8955ecc4c15786695e3dd2aab18ec321a21e4ea1a2bc9d96a560ad30cd2f64e7bbcd9f2b0c12acd322e869dacf4a879b54d31aa76add522dccf11d4d5e6af5e85897a9730479b3d8ead)
(k 8 13 0x33c9531cbd43c46cc79abcc7694a254bd31d9f3719a2bccf6a8cf1e6958b8ed1dac312ed38184052eb7146c31013f95e5285bc052eab1464bbcd7a2dcd330446b3cbd146cd639945195e3dcaf678a314ad32be2e18643d5614b2751d4c2bcd39a9e7174a8c30b74baac528b74ba8d7a25e0617aa334c46b043352669b3d8f4f14a4e95e12a2de0a52b4d2e2bc67a54235822359ec74987699acf2941da9aa3486b4d2e34d9e950af4baf5572b067aac2bdaa25e1ad34a8294fe21276c2cb74baac4ba8d7a28d8ead)))
(br 143
(br 59
(br 97
(k 8 14 0x54b1c5497a2f5464158f33052c7501a1850c14a52445296b013d882aa4a55b83a8ed488869fa82a54bd809ec8e8952f4a5809ad474b1014b85ec750151846c74415354692b01698a92f454c15e6ab06794aa9828c77e84152b4348e1abb1053b522415e64349a94afd5d8fd4145ecc482b045497aa541c6c5494a304609fc4351a33d2ad3558a508da5a5d1527b3052a14d2ea554b05050cd5294152a0a19aa0a9552bf5761da5abfc5e96b010d32863dcb52a5ac341525d1c5e6284f650c7b9687b93c143d8589747b182a5a688538bf52f2b)
(k 8 13 0x10f0e6972dc8d87b29616a30e6212734b884a5c2950f3f51882cccff21b090529fd06304e62f50d518a533d52ed14a60ad6361822a52e6179aac2760a40884c151a1fa82cad0b5887b202829e72b1e70b6a885909b190d939ec4bac546274ad414a7a1254b556e1358ba341e33567a54428809e656a5ccf4a9841ecc14687b4aad556d30fd0d3a7c352a66882a7d0d6a8fd0cf4ac16663544154a6aaa4669ab0d3790f1aa4ae3a92c2c2571d529216ac046a8b178c348e94d33d6252bf44b8d32a59e4ad4b053e882b1d0d8483c53f111434f8a1a7d2f0512ed510554a956abb))
(br 65
(k 8 13 0xa325c30cd38ba543545bc15a6559763f586a916e518a55589761af46998641576c71464b855987174a89abf496b555228c9f94aab12ec35e8d330c7ea0abb63d8420ab77985094a304a551ceda620a76a84a5618bd1daa91829f3cc3fb0d560fd4154aa931d773d26612ebd4156e2c47e8952060aa51aa52adda61843047f8dbb5562a482a540ba294fb053f52b335d85ebfc25d7b01042a858e5497a2f54a50c5d9ec9aa531b4abf4468d331d421ed1b4a92f0d17a0febb25d2a49d1b17a97304e625cd34b51b86c15872b15224e972dde61469f0fe29546bd558a52129716ea91625bb1da6424a931d76ad)
(k 8 13 0xab28c28d8628c9779af45d946c72462d49fa370579a7c16e0deb12952a9769869a5c9f5d8b761879a7c4baf461c347998669a55572b0bb5094a2954625c4ba8d7a30c4b982a36391b1236a94a5aaec1d4a52d6169ea8c53e4a8b96af34f9045184bb4c66aac3559abb0fd61935699e7171761e669a5d572b4a8a314a3cd2eab15651b0d7a1054bb4cc313a4b8ed60a8d8e6511b4cc5ebcd56163092d499b1d762949f10b4baf48db1d46212d53f4559094bc34589465bb1da6ad)))
(br 149
(br 65
(br 97
(k 6 9 0xfd14a295fb1b03fc6dfa16e54b1c4ab4c5dc6e0b3f0952f49389569c5e0a34e1acf1334b85bc142f52f636382a33f86a54a55d8fd0bb4a952ed2f45d9213fa9636ff)
(br 118
(k 6 10 0x9f2a460c0c4fa1e14475415fec733c7b8cd2a47f8d90b29488cc4c181aac416368184ed632724f050a1869524152b0b9f8549424a94b3b162608c152c9e1e678d515293284368f69525c54a95febb)
(br 139
(k 6 9 0x4144f842e6a92af48eb555ef313e3f99e152d5262bd57aac25a78c75276792e2c4931ab3120a4089abc5054ab3d5ed3)
(k 8 14 0x2f5056399e2f4d50bd93c155ef32ec4152ad30d516f05818a933c88a1646c67c9e0aaf17a66a0ab77990140d0505299e9582c9c24e9582c2ca95d881b544a92e52c15a67d0d32ec54aac82a0625e16b72f8bd3545ec161e40cc72ec5baadfe1e64ab544b52b0516e4aaf55e17b0b12a5ec159e43cff34c4161e7fb1c79a06879feb720a4149785b3c5e8fd4a8bd6a8c712a4097a3d885a54bd67bce0aaf3e82f4d517ab3c155ef30a95b8d53f50557b4c354a554aecdf3315642de6818295a65b9765597c5052981a169f0f785b3e8a2acbd31c42dee8da7e3a40c1a681a856f3f21a85b3c81a7e763cc8293f79b1c255e6cf1624a94ad3105678fd588fd07d82c0d4abb93842c88bcd02cd13ed50f334d2e42c86b4d9e60a5424f0b79af55f25))))
(br 97
(k 8 13 0x952943d882aa51a52adc295fa474ff1ff330fd9887699d4a60c0cd320a2a5a6cf0a5818a533cc18d9fd1a40c67b4c869fabb4aaac11ac123646c8d54b3e0a21a3062f351830525282a55fa1fa81c8c3ab0454b3dda34c988ed91aa56a2ec549fe7ec6c3aa0b0352a4c819054690d4155245d1d7e8fd415a61a71d799112f4514ff52c742c48d4a88d5ac3488a2e45ece50c16c64148bbf43f901445055483ec7493a67177ea9445e0a3c61ab5a69052142361a5dad4e223aa50ff88ad64297)
(br 93
(k 8 16 0x27c82b3c829fb331054fad48590542cc643e663f50b49905698414ed2967f4514a76cc6063f50b1fa20b3f858c73348c55850d5f769c4a93f53f0316255b4c9a9527e99e1317ec6ebe1ed1b87a4eee2064750d859fa27c932960a7d04bb54a581a0ab5b197c1fa60c1636404fd1fb1b9786a94b31879cc8786ab4e0233425d570d09f3a95644552ed81843d4b4d21f297e814b033a99e5316a768950ed3f61e932a8f21f4ed9fd0c869fa76a7e16a3b4a2932a9ee174f1aa7693e14a6ac048e9dafd2229a8976a94a305db03af827d9a8695514a60d7ddb033a8fda689fa7c21562354954f96a9713ec112e3b52a2a53e46c92a7d0f49a960b27)
(k 8 13 0x25cc7076cc6061db03608cd4143fe4660bb44b89d6099af36391118e8dc159e93182354a916353e0a9d21aad6785f1b44eb056e2168d2c422eb14ac3422f4f58bf445c37d3d1a12a531bd6212b2567c14859269f882d3cde20b4f67b552ed31262f52e21e9720acf4a8cf21a85d147b9a71d2163f63687a07772065b866c3d033de1619e9569d3e4a2947eb04cf052aa526294e70f19e52bdc499fc7b9e69712e608ad29e4ac144690a4bb559ed38b90f4fcf7152498fe398c12a5ff1b27e53c959890f60c0dda22276a6b032067b0f785a5c81a9423606c134d6aab))))
(br 86
(k 7 12 0x2a577233fd1146c9a97b0b40c445aa42d7a6387ebfe07331762ac21d52bb85860aac152879f9febb81bb449e168d82557723868a35e85163a9abcc9199ebb638ed2165dcd45585ea94fe4fc6c5da1a2de8a42cc72ee6b2381c2426af36395e26a6aabda60ff1b14a60c0d5717)
(k 8 14 0xd330ccf19f0b0fe7f9036099eab06d30490a06a53f836c3495206a59f90b67aec30cbb2acfe2edfe57885adcaf1aabb3690513aed6088da06ab2ec619766f0c3548bb2ae065e9fc558a91da7ec0d76ff528ab2ed0b3cd9e651863b5762a42a4ea3ea7c4f95e5593f3fd769510b2ad1a4289f42cab2ed2a7717a176ab22e85abd2a3f48bb54bd549966211176aa49f21630e36bd1463f87f619a71752852c5c424c38d896c6d0b8bc1463a2e11aab2dc9f81bb582177231a71717a3f4d38bc2d9f61142529a645de681842505939ee9f31c5094ac334c304a54fc0e76294c730c369829f2be363cc3f9831b0ed60c0d56153231624350376867a059aa1182a313348dfe3fc7f81a95773d)))))))
(br 86
(br 125
(br 99
(br 102
(k 6 8 0x23e7fcd42466a7f17626b1355848cd506cf1237e89588a2a992629a8489433514641aa62a20c41a267f106a98889520c4a9353fd1141a1c4aaae32d5)
(k 8 15 0x15283106b1264a1202d50955191541bb423693d04255625ec8dfa06d23295a6ac5118a88b1199da0d010839d91a93a442e893d04de88a1daa2c433e6e8d0f3379274ecfe20d9ed51225094f2988d28451976891b4cf9b8b10fe914a81e5ab27808368d67ba7c46b3d06879ac2447ccf43854c7ccf9a821e6a891172326acf6a8a322c91157352522c48d33c45d3e6a878ac4c5898280898c248712d43c066a25441944c108b4891b4a87d1a4aaa452741c65da20243cd443c644592e43aec235238992780a8c18c75152878882ee47358485d92e692869fa1e32836abfc8c88393883549094066a1461bd06bd054a4e67af507357e88c92aa31318b89112b3133e32516228376846a2c46a8c27dda2a44c676155433546a0e2aaf))
(k 8 11 0x2949f40c6a88b25622cd01de17334b88f9017f9333b52d89a5d0e42460c6425e3efd52af45289522aa53b62e14b3709a8fea588a544caa59a0a6799191532d0c254cd6268b10e4694a0dec14a8791ee6aa31279aa023f454cd45d32a0d7aaf19a5486aa953e1aa975e8548cd4aa4c2752a5ea0d5ecf07f49d4a2b2a519ed51ab116686319a7f7f88326441a4d5e1daff13f8891548b5552236559fc3b6366ac9c2ac9ba36879a897a1c18c879a9bc9aa4643a4e7f6ac243291555888a1c93a326f2227f6ab36063046088b10f1b2ae62fd404515aa4054a26a1bd356aac46ac050f092521e68b20e36af18242d358488312eb1306324d52d80bfd7abb))
(br 137
(br 99
(k 8 13 0xcf236234b6af1064b86b20d5ed30f74263e7f846bdd9e3fe363b84890d3eac4578fabd0cf488ff3ea34d6a307fac4bd8c9153051a17a6aa2b1917a262f712f0929f1546cd48795e66a2ab77988aac48a88d9196ed51624c87b985aa2650d355e29169a2c5b8c19a8974c84ca2e849fc44535849ac1339ac745bb551260a2a3dd0967a0d2222b3526a17d16455114d6128d0be459fd0e454848b74ca5c3fb3d9aab)
(k 8 13 0x112931aa22e86c2d3252a2c1e6936a932a912ac11153f90b4b884bb41165f9a9294553576c0d82ab099578a525cab60b4c2bccd3b496c5d0d4a952cf132799aa27457b546acd5a622caf0cd45aac3d906274913b9112c49145b4e1a4342f8eeed07d245262530f3fc9d3d956252772744dd063ba44228ab4ce6ea545b5498a2a4a4f627498a2a995589b9fe832522528a9fe5e7f9dd16cd81adc28a6a8ff3c54a8b5b825af12fa2c475e2175aa83578ed29442cc278c1c7688b20e6ac10a512e7d3589399484c34d541b3d46216970be4490922ced4b91d0971fe1245cd4ed60a1c305014587f0f73c4f244a2e3a76a9556bd))
(br 131
(br 93
(k 8 12 0x7e9aa993b53b1326a94a3c4d588b3449932af1aa76a22127293b5faff0834c89921e3617c8321daa264ed106d557841a6420e3a8cbb441b55fea924610f1b2325bb5612474fd07721d831b3c54a26679906653c4999e642506d55784397c54a1625e572327ea323623e8b998ed9188cc6d0b9f8b742c30bf656837faf48a9da1faed8d9e2465aa09550ddb1b1192f93b50430c65233f8ae92b114565ed58485bca41fcb7a2c4446511424fe5bb559b0308d96eed0ca9921ed548826441a2d62fd7f8931aa8b1113c5269909320e36ed5787508b21cb748b542065f20d1628685c452a996685b8d3545aa20d32910933b9161068b29a77488a1a326543ac6130d)
(k 7 13 0x4e5823091778af48b99a3b47f9da613c57b0b0419114ac2ca966813354a173140496bc506d55ebcc2f5e63c4d5041a768b6ac244a5112c69db5516cd81adc22a6a97aaf7988dc342be36bd51b3c434d55b824697addab030915b8b758c36122dc8b0acc5582955281066f6aaa55ed3))
(br 65
(br 143
(k 8 12 0x1aabd1158489c952877fb1c5e96ef30c7438c72f50b8489510a9c9e2bd52898b1dfe31d9aab21a1db5b46c6aa2b3b6384c9da4261a2a5aab703dd6d2b4ee3a276d584b1d22254425aa9f52b4c6a90d4c90e528c74359a05ba46c74c8c72a50f1d0ab3c57aa580863c744cb343c57aa57e852aacd51ab0d0d55ba369d88791b1e120996aaa449d3284c348da5a42eba46d230976ad4e124d4a93f478ade66bd096a66c68d88b4b6664252991b1dfebb)
(br 149
(k 8 13 0x869aab7132768d554aeccf111798992ac80a22f39f8d33dcf367b1c4356e22a9923686bb57619e4c9dabb3cd8f2707f4587f5e89f698ab045a7e06d55b8ab1aa36cec8dc9c2662a7e8b176a542ae02788f187af5762ac5db559ea504fcd6060ff0327de642c4ac3cfd16e3fc0d762827509f45c44819525bb548aa22939524350f4556e48dfa9963b342957a2ac117356688c90b88a2dab035b8264ed3d86944aad8e2f43eac4245aab723a8ca22a50cd3a8d21f5626a88b2554b412162f5fa2f5520451aa3ad358f1d14a9a9ab115bccc4a97a31c8eaf56e47616474d55488948dfa28b0b28a4ac9cfd86a645e952162953489f9168d98463c9d2225485af54aed5dbfc668a503dbfd52d510d356021bca5789337faf5760a28b99ec76986a8d51aac78e8c73562b0113a789ab0b08d19f1d6389f1a4a566c45e6af)
(br 93
(k 8 12 0x33410f3f8ea4f01066b1d0d67bf49390e2f99e14a2f99e653557a0bf3f1facf63c240af76cd50d7e843cfc21e7e57c3460af6131b1aa49d321aa76cfd0e57849e7e67a642464e57bb61a29423a93a95099f97c84b3c3b52a52abd7b0b0c77689ac545ebb4a09da37cec3b4cb2752848c6a94b19446827f16e4c9562664e1bd0f3f6683551224688dfc559dc952f54a7f05e9945eb54a0a6a88aacbe3b4d51aabd0ce9543cfe1303266354ed9182561323868a9cfc8eccc939fa998a5768a584c8d7a14b192233322248dfa0c3196ad04ed0952f4ce294bd5bc2606ff)
(k 8 13 0x236799fd4a4f821c9f76c2606c10819fd4a4cd037faf452881a4f093b53ed30c15e852a7cc1182bd859a6af08b2be1624ebd7982bd5286c2da60916ac245e8465094fcedaaa51564fd3b36952424d54f88aa52d50a50c2d53fced16cd1562224454acd0891f4a58cb5516ff81adc69884af5e645d0d13349c6ac2546bd85b3c0de21ccd4f8bd57bf47ea1266aae3627ccf19e9108a9fa8d8dabda615643a231d16e548a9a2a6acd276ae867cd64e2dcd54d59b0979805bcee2aab3f88a9f53f09156237411ab094fb3606c7))))
(br 143
(k 8 12 0x19ab71fea305f848fd668c725460d25fe3fca53345299aa38584757aa5335e6ab1aa246998d579a86878e88e9fa809e2bd528a50ea6a94af13cd9a19452aacd526691b1d0d84aec4dc91ac501868c131c6aaec868ed9a8ed425aab748b4c5b852af4951fec75194343c5299a7fa8c8499a304bd21276b1dff1b19af35586a933011fa848872665f7f93514184b543c5fa9aa9602bd05b9352fbfc5b89121daa4d57b0199b1c2569abf54a21af1132fd6687ed64a54442661b238487eccc265fb237fa55760d5809630d16ec70bb458b14a87b8ab80c746ac243549584bb58e910bb4aa95a66b)
(k 7 10 0xcf08d132d345b1c69adc768d5808b13544996e1ed2aed93aec3556e1e2bd206c155893a54f112afd17b011e242ced558d593c0d76a505a85145ade06116b77988ac0cfd14a67cdc78a547983fad45ba16998197d5643c354a54ac2c4994afd163145268888aa4daa0a25f1e26ad3d4b035db340cd339234e886a3288b3517035b8992f4c117aa50994a92e52b3556ff))))))
(br 80
(br 125
(br 99
(k 8 14 0x1dd5d1598a99ea922a67abb193e8af1b47fa567f05d8f8c3a78c395c9c84867aacbb19a689730489a12cf4e81f49189879aae1253c3ccbf3f47d863cc8357c542ae122565d1e68da13354e586cf06d4898620c41d655e7fb051b051464d51945482c9c40d15061068d20a48e9a9527e8a92b6d05da7305b5838ca54da384aca42ed2b4d919f454a6a4ac959d5012ed2b456194d1234ad04a3977050974085dd0ca794d6246cd612fd1230fb1533e262a5fed518655895aac848af8ab3d062bc3faac54b3de60a7a54beab2b2a7a12cf5d8a308aa242899f1941abc19e569c94f7988999c8aa328367aad1a2ac8324af314d9094d92a2abb4c91511928ea911b358aaadaacd)
(br 93
(k 8 13 0x9f2366d3fcd44a8939e6734fc2c7f8952a58640c496163fe6a9f52ad415f379394549cffa690912614a6d9ac9c49bfc849077f98d3e1f44893746d4b2705f4ab0e0654c144f95e84882aa4a6a521760a4266a4b93557a558649c2be6a8fd1424ca694e4e0ee2f90529c6e6a9f04fc6e4f0352bf4196064f93f46c46cff0326e416369f528516172119e55aa55e19f1b484939290df213892f53dfb030ab9f9053799e57aa5864ad351358dca495a6a4ae4f190c11634f9525fa28464bf2323297304fa46429c2d4b217fbb433d5649433e6b15409252b31523f19528acc553219e5312e67a544a87fa569a991023b9453fc57935b19fe8b3fa943b867a04993395e8d83f99f63232ff45bb64222a930de3fa941fe6a31a041fd029914f9a87f52aae06cd)
(k 8 15 0x27e0a245da1fa3fa2d4ac1105468fd1072152895c147992b41d06a54a8950733fe0a8d1fe3f48d39a9423642ed4f92b04548d9ff3f22e328d2066a0ab8aa34a595a0c4c88bc55254854a0958a94aab15642d06819abcd9aaf09322c45e2aab52827cd545a95622ad053b42050622de6cd57b3c2bd1a1ee8728c972bca57e9350af9abcd9a26b052944d62a7ec0415f358abcc3b894c54cd79c8424e363f52e1ac66b3d5f2b4a897156234a2bf4a3bb4ea48a027716a51d562d5014392e5f1053b44b946fd3a8ed29522296026f81845479c8423657a0cf38aa059b3513d2e91b3fcfa2ac95c6dfa28caf15eab3fc466da27359272839ec6d1b0511914617ec69bc568e0e71b0cf8d8cf5599c409fe9795bb552c3)))
(br 131
(br 93
(k 8 17 0x1dcbac347446d86ed10b52839cf42a50b4aabc15e9b9e28d97552c313d54bfe0a276a5047e0b454a52ac315226661ca52aff7e854a520eea933e2ac304abf652ff76876c542f8ff4a93330d0213efd76ca59a2167346ca4a02fd075215daa98ecac116f152833d3769a2c22e16778e8a183fe9a9585a6450d233ccfe25616a566c846194d5294d11b295292fb0dfa1fa3f4be94b0c9187f8dc25da252992945862a27c7f94bb59b0321261a522c4991624cbfc26475949590ee679f56282b0c56491d3563094a848d630916e4ca5282b0d6a10b4598729129a19fa22b2985a659a3fc4ee36af0b7818af0f6499163bb3e36c303b93f230ee48d3e71a192316140cee325bc25db0d)
(br 97
(k 8 13 0x1828d3f4b734c5290d204957e84aa95a6971153f52aaf13f4092a24280a56955787ea548e959476570d6986f0fd37a8c87819ac7f8ee2041073376aa4959e6959f9462570d115668ff829daa95790d698a53c50d4a42de1a122b794bb6067b0a34088fa1c829dacf2bd5215e914a8952a46724c8eabcbe12233cce9316a8992aa33b82163a8286776aa42962e548fd334ed1da82c352aaf41c6c46d4a4ac9308dc36b62a4d395b3cce3f602335057991d14a913cc82a3a7ec044a4cd3b606698ed99c4c76a1aaf88d3b5521c5fa3f51d69cacee23aa533481905436a23b4cd296327e8a56999c468952068c9a73752a44d620476a2a8299e8d1da45dfa2573f23f1b34e1ab10857691aa91191a715474fd8b91d90a95068b)
(k 6 12 0x254f310208d29e8ba0617292531d22a1527b2168b90b55e6cd14612aa36088121a76a541ec8b6688b6a88ea2e56f357b3c819036aadc295825a8d547486c256e3550d152b72d55ed3)))
(br 137
(br 99
(k 8 14 0x2131533d1a4c8d345469a5c55b3d6233c5591b1d19eb14ec342dd3a0af93a327d05597cca3cc910f34595e5f20e322369322cab0b797a3ec33ba362a16e9d22e15ea7cd6121e619523354588cd747f95e2469f354e51d61a358224c234d6a32568d8519ad1ac31094653a244c346aad9f0506b5b90d21d5624ca321a8b918869358eaac45a44698d35b9f4464ab828699f6024649a97de6af8a8a31a61ad46af1013f935465064150148aad9ed508d9a8c38e8cf28daa45479b3d5e4d4a8a322c6679ab3d56cd)
(br 97
(k 8 13 0xf1046cd6022948d81c5422e6e40cfa106af0f18ba2c22d1b2be2a67aa44e4ce48c0d1b05057c54cf5487887734e428b52c741e62ae3af78b8ff9087bc75522949181b3446c55a371d7b91b7f88d956770f63dd568da0c679ff1d90867c6c24297998678dbfe5625c8d8c145556770de4a5fe910de4d5fe2369497c82bfeb61bc698a7cd45b9575f3397e2b2b81bb4272a943822cee476567112b38d6d2e242849dc90a5d2725e8fb4e464a421cde2f88d80cd44243bc6cafa386f17e56ed8a895abc3bc6c20d014a8475527520ddaf712b76b4d9f0d)
(k 7 12 0x2bc22aab11555a0c3564a8e91d4d6b64aca98abcd5ecd0ed2955e414a514aed02466b0546832cd505095a347790c754a425034848e923354adda8b55b041470d5886b22e8315622f190cd559e72b41a54a957b3c1ee7d518a33b87d1223e9dda634cab14a6aa0c3b4d38a8a513b051357fa1eed609de062b61f62aed15e22aed48b5552b7)))
(br 143
(br 97
(k 8 15 0xf734cbb19e4767e8ba8c43a5448866c34fd33d768b1626682369a43c5446b05fa16e8d404bb4ae0ac71762952e13f8c91b0d3f4f314b1b458972ec669da8b8972ee1b19086b4d2f2b4a87bb348ebf48d9fe475eeed12f055492b11b1916e30637051565d8bb2993b4ad6e454c18dbf47e8bba188945636cd63a0c76a022352715649dff4d1168dbb60a22c9711b9a94582a52bb28b017e9151fecd256ed9091d4052b1463ccf7528a57e99aab8b8cd0851d63afd07baac9ac6dfa46dfeed1565d879c5429abb3ccba7691b334585daae7e1db5933c5dcfe370554848c994aa5229280cae3a11a3acad1b4066afd0bb979465b849d3f4a974534bcb79585d8dc158e1fabb23a76d2c3f501a58a6a52fd5dc8ca2a4e19abb22cd34189720abb0fda5a7e8b34d2a11a8b23a5bb4e032b0a2bf66a51dda2eccf82c6e1a77)
(k 8 12 0xb12dc255825b8cf10546b058ea30849fe8d3b4a51094691b76a7d823fd8e66aac20286b5486bb56e04aac58e5bbf4b516e27d6aed848c12acb71253b5095b876845d2529cedfa7360a7d4ad31fe8484fc1482c244ce9a4ac99cd5fa246991330986bfd2a5a87f8e649ebb0520a4ed164cbf416e73829013fcf18e8d322dfa24f053c4ff1ff1d24afd9aa7c3ba2b21529251fb1d1fe22dfb351fe7e8ff90a1a23b0d19e951237e9fec741a648583bc2c7f0fd4ccad2a1cca194cf34fa959abb))
(br 149
(br 65
(k 8 13 0x177050735dbb45b97620a8d16ed563c741e7156983b4e6d32ad821a69f5b8808ae9dacf4a8fd3b53d81cec4a8829db3f43ccf40c9d76a50ab6390d15225d2afd27a8e8811b4957ea944889f9bcb72c4fa2428b2554aed5dbfc33d561e686b3d021a65d9454359e7d58882b3d3a23af319e7e91d8ab4d1a304f31e27eb4c8e9053f52abb52880b4c8aa3af36aabc3cccf55881354a508aa4a81294d585bcd5e33c7eb1c67cd47f95667bb42550a40cff1fefd63a647e89a9fe06a55db3423663bf422c4a952bb8d98f059f91d43426b1d4683ea556245d4afd05d4a91b2369552c155e12a49c8d63c149f9a693c359e4642a494a9a958cbf49fa4e12b3f29636ed046cd475215522144c91acd63c74254c72be4e4667e0e33f296370508b2ee7e25caf1da1ed2abb93c35fec3)
(k 8 14 0x126c7206798ed475a6b704356f2776aec5596e1498dbf492a6e78c2d010afc6dfa80846ca69582876c6e07275da943b4c1818953058e1dac155bfc14f7997ccf5593f33c7d1fa4d4ab81a94296361cc8127eab8591527ca529eab81bb576cd0414f7033cc8290d80933126d331cb1aedfa0b73362ac7798459ec8299c19aab8abce065fa7886bf4808f17eaec5151d7eb1c28b051fa958ac6c4347e95315a78f116e99a282d69b0d26a5496f15acc0e5e1594a62a8cb348abb4a6a52788b776c348da4a3b52921b4d4a855d1ce2fd116358a931c970a98d9e68b2de662dca513754bb4955dc167e46c52c043c52e5d98e4351d176a2bb63705678ed3f48d9163358f1d41440cce19d1737076b0497a3921476663b4cd499c446dda18329465fa46e0a86a5486c05fec3))
(br 68
(k 6 9 0x5595ec1084b4dda529033fdaab708dc75fa6a90366b1c4c89e9fb0352903204869023f58e9966aec1166995f175287faa5da31ca966842bb44cb361ac3)
(k 8 14 0x212cd12184bb419f0b938c18d8c38bc14528579769560bf481a166190b9390366840bb6131518e5b8ff10360a94cd558ab6189130c49e06a514a67b35760ab608a55b8ed5dc24ff08d8291b76b0c9099e177038ab36c2771822de0614ab779909236af2368b91b2de06a5698cd21252b0466bcc414ed6094a66c0d5645d1b10a84a0a869058dbb42bd1b8688d63952cd0d38ba958609199f0d6190d40cfaed1fe3f58e4d4998688aa6606cd1a60deb71fcff1fefd81a95773d1562961611743616af67823612ab11aaf04263645a7da65788b55a958240c40d4ad314a57b556e20a22efd69abc79c741e695589354551a82c243560655b358e20a14a8b2adef3f133829eeaf3fc578cd639173cd16cf618ff2122bcff7e8cf82a542464e8e90d849fe67bb47fb341ff4d1ff3981a957719)))))))
(br 131
(br 97
(br 87
(k 7 11 0xff1da82c6c20e367e86512e813cc38aee32bd20a7e902809e7170f32ed7a8a84bdf6f3232bb66c845e88d1027fc459a1453fe668daa494a36d382a2a162458de415271b252813fc82846b04b1949cdfb2b27646c6b48894ac42e9da589033b0813b67682c6d76176715445656288a0aa908d94bf425ab1acb4e570d)
(br 75
(k 7 10 0xa52d43fe7e69aa4798d32c4a941a2c16b291478ca42ff9fa06fb1fe7e9056987fa356a1c47fbf411f39d15fa47d5986b4d622c48fc144168a2c6b30d20a4867eff54cac4adfa5e91f1fab12d6521fa0bf2f48da6b186895bf5febb)
(k 8 12 0x294b10ea43aa42d49e15275378f32d486a36a943c0c414de21aa96788dc14b11e6b543b4c304911e68090560a3440e02fd1fa3062ad352886c0c86c5481c644353f4188d29a389be56fd08fc565610533e8b2b86b4d622230511acf20b0107d2965679922772664aca0a0b1b8f8de8354a2c958d390a1a25b2b4356246c8b435523b4bd10681bf47e92369c344ac91a0aa0c6dfaa526e414ed8d9053b45153fa6ab2b186aa4ee434d327e3f60613d3f0d39f97c69b3e1ab10fd414ed8d8b14148dbb496a071186aa50ebb25a909fa99a365d8389153f58254c6c9fbec3b60686a4440cd335bcc8aa0a5e9fb01379190c12dbf4d31daa927e81bec414ed8d8a97da45013cc54866c8440af50d8faeceea3)))
(br 93
(br 102
(k 7 12 0x10d88a163b4ff3c47990d4fd2ba1a07113fa647fa1a8193b12f1f212769fc4bbfd7a264bd3b59ea31da444ed435aa20c3ce4248616d54087ea172b243331212232b3991131d0cf34c86310b40a0c90bcd7aaf2163c4af4b445616794c87faf491a32d5446120e71117a88c2d6a07939cac7ec0dda9f078c0e223c64222a78c444c8ca78c86163c5fa24632a5)
(k 8 14 0x79aa4d342de27d2f4a6b549b9418d895d05e2fd236ed08caf52b8288c9e27d8a92b40dfa4c515465db3b256252b17e8f110632bf57a7692b4844ca8ea0a232d3b5aa3543f52d8d88394a32bd10f82a5a7ea2b2b29e76c36761e27d03ec2e570512d9587d90b545294158bf4106fd8d90b908fb8caf44ca9f0da2abc5352d6a869a324669ad50d52831b3fbb606204ed15ed508128aa6ac5ab19236fd5e8ed15ed52464ecaf40af429a43b4e5e2328317e7624443a5c488e6439dc8c86321da634d19308833b97e46b186c2426656264b15493348ca35e921232bd12312c54986434d030a0cfb54cb5aa1064b656a98288ccfd2b7682c64bac49f30cadfa2a4fd1098c8d53b5522c5fb2316216a7d90c2e1aff))
(k 8 13 0x1153f54a932768999a2427ea363f5e2a52168d9e6cd5ea8c212b12b2829faa56096ad31fa28b2b8289da02bd1824a4ed668cd1e23b50966a0d7b1b0bd26244642cd4fa02414cd133486ba515e22059abd41c2d46216bd24c910e620a7eb05272b22a2528bbf4a2c158212f1942c58902fd5e85ec84814459a837d9050b14a62a82b04d523210645bc65a42c85a2daabd242889aa424fba19111119490315145354be514d541c8616cd7988aa1b2b1314151a48449cad321272b58ad5a6af)))
(br 125
(br 93
(br 140
(k 8 13 0x58bfc2127f94d627d084b060a13149abc4bb0d0324684b1d62fd0af11b2fb0c48e3620c539fbfd62ed25a25ab17fb54a68409f62a535aa24e7fcad21256b1769452ad037ea9425d6225c5f4098219e8325ca30712faad8615c40962837f8fd10e5507727e3623e5f33c9fa29fec1528690fab12048d92d7f87320d02c128a7f9319a9c55ebd0ed0e2bd57831dda1da715e89f9c5ab311861a4a31aa4cdda71a7a5c53dda53daacf559032454acd)
(br 149
(k 8 13 0x46dda6aa0ab11aa82a7c3561642cab46dfa24c8aa0a7f27c4158345354414ed3f93e27d271b93a94a69352a43ec2c8591b49c9e0a24e2968a41c2d7a194ab1825154a7320c94a0b151319a94b1b7eabc9682d69a96cd496aa62a24f4d26a54a4f2d82893c157a4142accfa89531116293953150b13f858c55312f94a67c6dda2944163f2d14ac11821fd4b1b09aa52738dabdfac314d2a3114c92d5e9aa19c17e6252c6dda27ea90c18dc9e0aff1323f48597cff1aacf1fe7f5287ea164d476a2331389353f58e5f0a1c44e27e85385a5c0f271889114552185b3d5626afd1fa90c2c9ac54679320e33555c455ecd)
(br 68
(k 7 10 0xd516a829ab4d07faa60a425ab2d1357f8d5938ab3fcd58484fc249684fc066aff318ab25aff2bce2bd11b4c54a22a8dcd55e0afa9af4c784bf440cc7135a0c6dfa10331e82991c428cafa0a06128a81c55ebd18e409fe9929642cd)
(br 59
(k 8 12 0x10b3f4859fa46d233f92d21642daa7d216bd9f848d7b0b17a82bf63f090c14c6be05dafc6d9e46c4098e8d9fc8daa67e17b3525aa92922c58e46e6afd8fb0c46d9e1fc206430b9f935355112941339aa9442d56cf39a063ecd0d5528d55895224c813544258e6aac46aa94fe28cf316a18eb136982c32366aa963e46ca4a0482a12d54fc9c909218589f1211aa3ca7e4aa5938588fd529fe12253271524a4ff3f0fd84cbd1f33d8615640a5ca522a88b3d9b731aa07976c845364f1528233d1547ccafd52888cb42a622ed4548abf586454d513148c2fcd616bd1235ebf61242420617210715594a4d5031512e4d59e85c459b4f)
(k 7 13 0x444669db2145412e67b362219b2d2d62b352063561227cc78ac9c4b62231caf8aaa484a2a294529febd1feed0cf55b36430b23e8a91533c96a5d0242e524258efd0669fccf0cd90abcffb384b90ebd0fefd3363e0c63fa1d210875e99a7ec7cd62bc4855e3fa94c10fd9899acf23893af52d4845e99b0902bcbe679214054b355e99a17ca576c2c4a6162f4c78fbf4669354a5fa40c49e5ac776c569e65)))))
(br 97
(br 149
(k 7 11 0x46c3789f032063b498ac4b51daa58d9fc7fa3e8182a63e7b19a3f51547ce647d525f1da091238ef1b66b3d8eab20a819fa203052d48faac0fe53639feb1969053f5821daa918296ad4b1388cd2527fad4a907f3c982a590a5c9688c9accf5e8a949d1b8291925b11669294651b7e85d2c7193f4939fb250a6418e73b2224cb362aaf)
(br 140
(k 7 11 0x2bf0314a25d521bcff31d4619ac725d5631d1757a4419ecd6389712e4298247c7f33ca6c75887fa5d4a0ff1b3dc46962c75485e84d6376717a34b1d3f29d555e8326a23693b1e0a28c9711b67abd7af3)
(k 8 15 0x28c9731caf20a45476cb505548972bdfa910ab639274555ef30af31d278a92d49c96a4ec7828a1cb457cd57a2045195ec77ec041bc970e27f21caf47ca623888b341bd4657bf52211740d4afd1464b91749d5ebd808cd4150911a66c55e618f151055486092ea32bdfa91067c465a31e2af325a15f3512e98cb57a51457b1dfb01a79944555240d1b2a5560e27ea12bd2947eb054631d4314a54c6c9f9ee31cff938a98dd5506414b10fea514a7687582aa5221457ea5c31e0a7eaa4b518e294cf7baac26b1f7e84de4f1f24eff5ea8e0227e8d867aa58f0503063f275192ebd15231d561fd1f51b35e6771465485e982af11176a0aa94184b55305063cb552ed48855d3415e3fc456a54cb42be36cd0399c55ebd081578af5eb1de623446ad48bc146392e22e7157af60289)))
(br 99
(k 8 15 0x831fe84a867988dbfe560bf091fe21cf384a5e32232914acf345ac441aa46691a335320ee8cb3466a5d7a20a8d23e4f877415197f9193eaf582a322a1229726a898f99e1ab2d2742f8ee44a342c4815ec6439bf6120e68925c4492f3512f0523626222522838cbb5fe2228cbfc4ac29a463e445197fa5c4468e8f91147c53622ff959151434cd0388a2b2b0a988a4488a2af3a7830a22831da918c97c3ba9e1da88a0e3229f4308d8ca0e56cf66aac2f60226abd0bd2366acd798769cc26a76c6667150e6cf038af4a60e6bd79a2556232bd1da4093246a2546105589b5151598297ac122a66b3c1e65358931454be205822565317a8abcd9f191212059a335da103190ce8d5ea2506af)
(br 103
(k 6 8 0x4baac127153f5820fda2a5d7aa53348091b252336365f7992b22240b35564144d6364442366b1b79b35263f4bd33442d7a11a658a91166cac4ceaa4c54533656454bd79c6506af)
(k 8 13 0x1dca517c1ff3395a5c3de022065f0e6890ee4063e4f829c050e53d3f40cbe9784846d168910110980a3480c2e66977f88117c40a5d9a0ce5192e8112e40c977ec054abd0ca4190b3988cd7556256733cc798424c335559017e94c858818ca0d2e08395a04196162adfb015281fa5380aac266859cd56f3121425278586119d1a834481272b588516574d24f1752c5452a5229449906b18bbf44992241a0214579a9424f3746d4aa2a0c46d2d7f8f31bc833f68a9395c144650b7987999519518810ba52937358a5516166541af582103212f45ec644cc4851585881444b2735588ac442951b45557354988114aab216bd41cac529325ea82455024ac4d63689909352372b88bcd9aaf)))))
(br 137
(br 97
(br 121
(k 7 11 0x16225cc1969358aad48d84b95f2d95854a5ccf15ec163c147ba4e4c4c1146cf1621fe82aca5e5a31d2d46c8d98f2782852982678cf638c13ba8cab1ee2ae9646d2741abe6abd242949095e94a0af4098e89212f79a8af15e971453fa9457b3e22cd)
(k 8 14 0x10d10d5894a23645c15527708d3b430636bd0c15799ec72370d828ed19f0d7b933156f717a66c6dfe831524b9561467b1471b0a4bdcd350d2e434ed54aacee21a668a52527b76a8d220bd8dabcab236ff1217691b86bdd074710d4b8a52f4de25c6b24e5e12eb108b869daa9236a53f811b9ba2d631512d2d4b138a5c8da94244935894ac1162608ab8d8b1294ab69b3c6091523663b0506af8294b0f7330f22947b459830317a0ee8b1fdda2959b1b7fcac2ae224c82ad1b358a8ff31d2715663c542ae5653c29cacc163cb60a0cf9693246c444b99e93c1482a22456b241532b586921545272964ba832d24e1bcff96c148494a22c975593133c7f98ec11ee236965357831d824dd9e6519e52d3c528ff31d827751cd57b01))
(br 99
(k 7 11 0x20a8aa2c8a90f79843c15829324686a2a455e23060a43448c152ed3067a1c8b93279b3526a911a18267cac44a2a60c6c8b41880cc421e41ac60b1506b82b3da6af0cf57879a02cf5e84991b050fa57af582a3053116929c57a4d59a0af4251b0523e404f3a7cd62a10e48b543891abd448549a64693b050d223ed348a130d2f484b352e35501106275230507714e6a8cb359eab)
(k 8 14 0xa514aa32d45e845c52cae0a86ac5a649890a3280866c9d1941af546cf1aa76a1a0be4490580a1c8aa1e3b48d4bb356a0879cd122250e40c419e68b2fcc41e2774588151a947f99a47c80bfe1633496cc51a975eaac20a20b2b12b46c6d6ac121646d0b226422232716b35242a2a2b0b95b35e61625291a2959a4d4a55ebcd1608d4b916f3135808859cc8b79cc42ca1e22e90a353542c85cade6cd33d564ac58956b569869a1b0f06099ea35ec0426252af4859022066acd5590d2d5a72b35845d57053cc294cf519092333526b2b5582988150513210cf6a91a529032b79b343c54a3cd12184a5055d1e4285bcca311a46de689988f367af482840a36f35eb0506af)))
(br 143
(br 97
(br 59
(k 8 13 0x7f9fb1b07ea1aa38d9d48291b5894a1fe7b22c5292d76a0b1b54a44638b528ca999845aa445a942d53252a0a1ed7aa3a5882a349aaf4fd296a1b4d57011ee19b1113f54c163623469a7f052f43de22cd55bcc3a87582869ac5fa2960279869aa4b198269ac4961fa7fa1a7694a753d8868fd978fd4563679ac40f7337f8ff414fd8da940f7337f93f868ff434fd0e3058daa5164c4a50f6414bd335e619e9894a4f8da7e8b27e3fd0120a5e99af399a5c98a0a3344bd15317e8fd80b1c565e65153156602d355cac29486a5a49c52cce6abd80840ca46093155af48693595a32b114d9591b9aa95fa202489820c18da874558cd412e615a901549825d05b6665d54a1b1127e8d97a2ad1b95a960abb)
(k 8 13 0x43c14fd0b13f90f0d0fd558fd58b1c2470d5d832a2d4a31d560ca6f117b09fc5eb1d47011765888b52882a32bd51956f31625287fac44cdfea5458678989ccbb5e99ac755cac798fd18e86c157620a86aecca51cf31053fd7a19e5386aee321a68dc343e93b488c125cffa2c142c6bb34d1b3f98e1a74d4bbf65606579a2c41440bf57abb46c41450ce682bf68a49dfe1fa7f8dcad4a31d3b1e68b1fa434c782aec8287b7f83a96297868991ed8f2b0ca1227b296323fcfd25b0520b0d9590d3b448c15131b548bb176cf2362a4f63f59e1daa944b1d5683))
(br 93
(k 8 14 0x1e6b10b13561a224c12027eccd235ec24354bd162fd998bd2130d3f6462f45eb0546ff040cd61a28c51c8dfe26a812645589778af5fa79b344148b17b098c905424a319a5ec8c45bccfe4cc133439958278d4c45cd44ccadfa3f5a6a5162232b10a4c154140865226b2a3a46bd84832a6425d237ea1ab111b58952d512e44af5fe33c2229ac2cfd67aad9a1aa1fd9b2126a829fa3f4a29547f3287f448c12122aa0632bd29a8a97a3fd9a102789fe7d1ff4d2ba3068abd82933133277ecad4a830fd24b05588829e7256a88ca6a88bcc5ec0429e8b789aa92c2c3e92b0cb0b48d1699bf47990520af33ec9d4a1fac71630d1824154a10258983050c182bf6662c439963472042830540a961642c1966641bf646bd848810e240af4a51562589733e2225c7ea16cf4094af114a3c445c86161e32188bcd9a77)
(k 7 12 0xb111666af446c79a030b5299a2028291b7ea9582122a91227fb058ea31820ed95a1a85a5d6213e3b50f27c9763ac41da734fad6123f49f09f8289723295a7dfac152b4c46ca3859e669a76294a389892e737689752c2cc709f7698ed384889146a525c98b1dfe31ca533c19ca3528a34b96b0b0974961611a975abcd9aab)))
(br 149
(br 65
(br 97
(k 7 11 0x15257b3449d7a86c0469a662be2a0cf2beae2a4d39fc55e64fccf2be4e29454cfc52a2a60abe37052362a5239f82c62a9894a20a949279ad8d831b57bf41fe7e99919445762ee4e25c22556c72be8614a66abc8c905939fabb29854b1c54aecf64c45e99a891fa828ed90a9636ff)
(k 8 13 0xb10fd4142a2acc347e25da68dbb562bb0fd3b53e55882a2ad3304bd6793b1db2727646e4e7f1aa535417ea7693c3c7690b2f45ec04ed9d8ed93b3d76a50ce295161da3d912ab6388907b769aa4caa44c5232f8694bac47e9daa55dbfc1e6a96388b19c444ed989fe3b476bfcf667b1d560558797cff216cf216819fa7fa9576cd0f131c448f152af429b35562f4186167e9743ea04335023f54a42daa4957a5919a49e4a236a50c18daf5173517a26b25868a50fb450fb278293b49dfa295feb15d90d414414fd5290d3f43ec1562bb1fa454cf82b1da64151511533e0ac701768b3328a8b82b0449e0a4ec45a4b4520a92c9e16bd092a42d58585388b35e6af))
(br 97
(k 8 13 0xa52c4639a68daa418f1b34d52752021d6062c4a5799fe405053fc529626d3f852c0463c150d6787fd0c54bcc9498e7f9ee66971525290d46c8dbfc829fa5161a8d91b7fac4465fe32a94ea2c52223666aa44dccaa579a2c08d8ab1cd3798f3818a88d70346e5e40c286cd888d382bce7e31d0346c6b063aa637337f91b4059eab14a5e852a5f1b7e888922a92943b67e5299eb13060a0549ed574f14a46d623b5533f03aa0a6d9a9fa434fd3b50554cbe06bb)
(k 7 10 0x1624fb4c26afd4156212eb120a9f76aec3f556354bd23655bf485bb48288dc14fa35482c6ddb275da94988d23e98258916033cc51b9994abd55bfc6389fa1e7fc2cf310f85a067fad41db4d7f92e1324c5db03222f32f99ec7558d52ac9aa1e5153585bc42f4b1a04ed5584094d4afd222408636a879768693b4812226a9024fcb51e5da5f558ab52c0d76cd)))
(br 140
(k 7 10 0x5f63aac579fec3182818bd858b1305a631ccf2168199ecd55a7c305a646d8e46c5ec2d5e40c57b348aa06c733d563dcff61d1c1ab096389f2957a61bcc84884ac461aa4a52f83061246d86b121242606a53f884cfc90915869059fc6d5e3f4a2a770b678a52bc549624fd2340d4a6728dfebb)
(k 8 14 0x156c7156bd082abe3646d56c30bd579fe2be2abb0ab5e882c6d8615e9fc6cff5da9441586518bb1865dcfd4a2953e1fa4d51782c6d5ec12468b8bd1e65db3616cf0ff5d9862373f16266c555e024613273faecc31568290b5ea2eaf528a32ecc323685abd821871748c5dc2cf3678ab16254b0c7fa4ebb0fd8da2e2f61619b1b19b0b8aabc618af30cbb0fea3187275ea945187ea957661849d2d2360a2f4bb7ec6d0b57b042ee468b92745e16cfb0994638f30cd3b50552c6d8630cc723661a94cf558c30bd8da06a5212668ed424849db275290561cfc85b3d767717a15709152cd638cd2ac28d9a5ec2cd3579434ec3060b1b0fe69916455058da942bd1aab19a869da82aa58614a5f0619754a7f33c92916849052f636af099424ce51bfd7689)))))))))))))
(br 92
(br 125
(br 99
(br 126
(br 65
(br 130
(k 6 9 0x2745793e810853367f1123e2c511968a7ac5114ea121e65f1fc95a7e7e971119b81ee734f8b832937638fb3c27c814a91ac1)
(k 8 13 0xcf19e33ece66cd4142857b92a194b39429511b9591f33d36cd9aa344e82a4caf74688d428c30f78ba3446bcc35976535314fe3e225ee8727e4a53122a6e0bb96d3cb3903a7c64ba59c874dd02cf4a83190e9b136cf66c443d95a32935495461864ad0325123232cf4d946657b8578af98a6c4db3d9a19e8119e43cc44f9864c53f4393127f5567c452aed1354260215b31404652621960295ac89f11748d19a7923b3a3e7b05198a0240a5d460af33e471913584a044d84acd52540d4446eb21da9a87ba3a6ca328cc59abd09d2355a13b3689da4f475ec641e73b4a67e1c6472b13a212972329f36ab64a4a5250cfa6c649592e4b440e771967a3c1bd3536ab52a13a5f12753d3a971ee4eb3d0ab1))
(br 77
(k 8 14 0x3da54428731ed2acf28a564f74285f21ccf4ab0c47d3f8893e4459f0512a10ead6781ee22954fbb4919ee4a93e20285246525358db359e8110a4a89198681a1c9523e5db366a2728cb3466a32cf019eb2654392a0ce654adee4d419eaa9a9459b31768f710a32a1c3d87b9490e952565db36221eccf82a349f99e33646214cda8856d649528c4689aa34a2cd9892340851881215ef230815192d4acd602bd08fc153ba48a33dc51c16c211f33c15422ec28e168dd2c95828cae9af70519947b85a375998847ccf5687b4fd9c5d9059597e2247d3f13585a234b05f91a3e1e64b593de02a5)
(k 8 12 0x27c194858891152a1c296026090211e4959c5f88a545e857a3622cd1354e93e1528f2bc9f40895c644aca58211e4fcae23050ad2851a255622b45341481a4639a554a1632d0b14164f094b885254a919ead2a6819e629f03232a7bccbea5439052342570533a942252b33a553ebb12a1014aaa479a029d2850e404bb3cc67895bce7e404bba794d2e29414b17798a580d3c82c644e94d4454a304a123ea5828a558cad1ec30de8f91e1129d12576ab45692e2058244a553e08556a5d6206b8c8ca25437a155a7b095216021e55a975e89d99c61a766b035bcd0132a325692323349a79bc8c86baf88118319226929f15a494a4cee3224b01202815ea3d4aa3)))
(br 118
(br 96
(k 5 8 0x8891a515114953e61bdc4e89f46820e4e9d61c144f8ad495059383a91256a7e16a3)
(br 86
(k 7 11 0x5299e91c6ca5c0c8ca165764629606f70444fe955299e266975889723288a948db3d0ebb24a3290d46493c945051298c6cacc452a24a97588af2244aa4a2634386a3240e22cf7ba0c9a92a20cea49e4a4c52524b11449254b824651a885146e630d4642164dd14f64fc794bc957a106929bc8724a975889b42d111174a97a49d33aec654aa3)
(k 8 13 0x234cd2a420d52c314f33e562a4cd8d851cf29f81a6c27cb198881bdd05335360cf9cc15861033dd9f2b4645250d7b99aa9a069b0a5ac91b49c52ce60ac39284a89558cc44653acf20a294aed0dee66a069b0cf95a3681b0e228f0929952224a5ec650611f92af536139186474886b4f83364abd41c64419944e5fe57a6cf61f465444329278c937254b8911d44452a2b3279282a69f113aa7d124645491b4d8ae914a9276818cce442c9b3a97642d194fc948593629e7554c454aa3)))
(br 130
(br 96
(k 6 7 0x61cac618834fc6461a172d03fc652a13f0b96a94146a511e41b0e4e0dec314641a7ca58ca744853924327418ca30c25622a3a0e328d)
(k 8 12 0x12b0814b82768f1367c644652e6792b4654ac3113678bd2754a9b13e21c9aa328f618bd33443552854d8bb26c61a3d4a15252b0c33d869b3dc6c30d1e11abb26c40e5661a3d4a2a486a029b13a276324d89d61a3d9e099b3e329d232cd23420265237194eb0c335062948da3e9fa748d61a069b3dc444893e19a9127cd6405393291f2f53633485a324daf52e2a44fc2c8595265202495764949cced3f192229c9764e52580a6d4aa30514e8af468a628c54a1646abc29a7e7e2330909d8cc9c9f05f9390b95cfd2e24e5311c2671951d3c4b97c27e93c2cf69f29e2372742e562df0946ca3c9c15461274f7338ca3d4a08d21e36236426553c859524188d2a5872b21251e3659c4e97c4d51a4e97b0917a4e8bd274f74f99c659ef3))
(br 134
(br 136
(k 7 10 0x8c8ff44a8ca59ee1ecff5187fa8cf73aab44da161467bc64ba26cea950719584ba16323dc9756820d2a4bab5762b546b125a288b13de322a49b2367b87ba0cbb9fc652ac32321d5364ac8ca0d8623261a3c12e39cb5367b4a92b464bb0419ee5a9b668a7a5c871ee898cd3dd133aa6c2a85d4a913136cd3a81d707437b91381a0d5acf2321ed1223c7921c954d881a269b2a244cf73aa0d5a8d)
(k 8 12 0x30d9eb10751ee514daf4428cf1195d99e855884ea3cada8e8326d7b1b0f64656248c80c957aa307b946621ff432273509591a06bb10a44cf7989228346897206953dc4b92546d9f1320224b2746eb225ca1b3e26831060d69f136af24e6f3d88f3fc4dc952ea35e849e3648cffa19b440e8626b034b5252573947b3c1fd279285d13e7f99e7111e63a1a5c4fd233fccf4190320725212a7d0d2ebb10e1fe71418851fe714ba8d62ad))
(br 102
(k 7 12 0x5ec943a9765ea8c50e6aad17a2366af326a4e91e5183fa33251194b69a8bcd52e0a99887b3cd5e832ec8185fa2848e7f472bcf647a6d1a15a29cd5250ad3f92b113a1a5aad9a810f439aab49d256328309aa5c4892a8756aec5b68a20e6a9291b4841e687350fe4191e20cf72d3aa6d9f11)
(k 8 11 0x3dd061d4af519361037ba26832ec26e9626dee26e267567c448887f21d7626b0b0874f91f195187bab30125a40def114da947b896b3ca38989f33c4aa5c5752ea312abb84ac4519190c627c4ba4632a303aa3d469b928912c4184b159d13a1cd49aa524d4a35884bac4a32267ba6e8f2556851c2c1cd232869758a431907325c1cc978ca8ece23caf33e262251990cd5e612e9529428e321d496a6c99a5a67a0e273504bc26322b327267195192789842a246546642f312a09d9098d06618531952742c9fa4f195192740d59484f714a2563e48d5ea34dc9602bd))))))
(br 94
(br 87
(br 121
(k 7 10 0x119217270354fec24669b2109b93c9427e9b928aba4e9fc2c33495a695a8d14666a6e6b0902559b1b9884ac8d2f8c8b122f599285d2029524ea322e85b366afd1338ca4e256a7ccc9a87b0f65f90c2e7e464acc860e0cd95a7e19a7199a0c92a42486b253c9142d019a9ed9f05)
(k 8 13 0x53232830f682caca9a0295c94257234d83a92b0d3b52525a908ba928a2a92acb34e30541c1c217078b88cd9c485258283da6e1a43466c8e333faa91941d3e4649b1372580a8c14f5159b23a893f42e6216291d9c2c667058c90510541947171628294628d0d46c82c649f554883d94c299367310538962830f683a8d3e26a531ee1ed9b23135988f7919cc49d624fd07828812172320a85cd59a83959170e72f3dc45eb245d1e95102194f6a380bf49784b91b35898953dc4ac8d134d88bc9c651fa496021357ec06ce9509b4261a4ce6a4d50d8da4b13418fd21b4b13645e169a9849a8711549b3dc9d46ad))
(br 97
(br 126
(k 7 11 0x33c6c4fd62416aa9711e414ce2747913a9541420d3a42ac52f2b0da8389b27e1373f83a8cde3dc3dcde3de3e9b20d2e4c481c1ca6a5d1e3dd0311981a3c970857ba6d9e910a54785466b1708f93c248fc652e49d1f46517518a329c98a3ccf8dbcc4792f26a9384acae1a4ae3e2762f4b4b88f4bc988659aa1e06495ee49448d02650f74ba5447a954701)
(k 8 12 0x10126c4ad3a528b148495a029d26d2f2713a95897276030313613d2b53844a329888ca459e529cc2751252921414a56799d1f1b13647886a0b4f1052147ba8f254ba6c1bcf64fcf74952f194884dcb4819d73515240d377526a4be3211f034dc9602a3119768236b2858693b8289728c8cc944fd4675a3681bb44a87551896a5d630da38eb2427691f3ae0a9795c1c5184ec964e0a39fa6c25cc626e7f270a733ce625e6349d3f4b89fa6d1951cd61228c51c2423e9790cfc25d1f9fc9c4491f5292567c6e0af3))
(br 103
(k 8 13 0x27c8c90546642102638493f47d197ea5c234a9568d5226ad538848a91ce0ad54fbac7e88cc1c2767655c8f39bf54e355d62b482a12f3212d522643484c955a44de6415192463366b096a98c2b6460b156a322b9d943a784a6776753d051e6a3c248299a51d6319999174650581bf52e8308f4887ea0b4919b3524a9ad4de620a914f8fd4244be1301212ad4ac8084ac3486a46fd163095690b43480bf4408cd418cd91c25aa2422c54991c25e73f4b844e0225e1a44cb184ab4216369684893f1b829054bc8525e12d575905256cd13e25e57252568da142167e8093efd11b8289f8492b27e1a80b544ba262569791ab5ee9b)
(br 75
(k 8 15 0x46454c044f885996020d69f8c881bdc3dcc7472072b0425127b98e6681a4e40d370147c9485a2644e5a4d61259c94a5b7586844e5b350639ac2481c365e11922a166321a7ba6e4aad16211f54a165d488a7a5f2d1473f02f8d65d4895a4fc9c94aa30386897cd4469034dd1e1226c7ba3481a3e4364f5923e93a064be1259c874bca39fcd602d51519389ac867e49c17c9b90cfe0a0bf3f84bcc12b489e7271ef17a6917858f32130124e18e135b20731127868a58cd365e4ad3b4cc99a4e6b2069997d3e3ccf70ad0bef3406b698895c069b338f8233339dd9cb38a33ce3e6b23e9b202a72161e46799a0629a859e4817997e7efd)
(k 8 13 0x12111ecd09b2a53e7b08754a940d5accc53e47ca71351fb593b6629f8d9cc1c66a7690a1368f92833cbd5a19c9f0ce1b6372f7e94a23224a9aa25aa56a44852324f99e7f030438ce857e8876a880b54ad29c8da7c8195242825a149e8f448671528f52bdc5363e2b40cb554187156bb67e174ed06b9a9db190878188393ab53e404ad20281a3d4aa3136808856a95a106ad13551879589ee4d61246d2724a8da4f4782b553eeb)))))
(br 79
(br 93
(br 106
(br 130
(k 7 11 0x49c549fa25a5d43486bfc96d064e8912786a6ca2a669fa9a5351a4cd277e92786c64938ff49c6b11144a6c205265f338444c6eb49e8649c4db3c7e91ac18dcac8ba5609fa5b438898c8ca4dd6465ff07)
(k 8 13 0x46426a40d465a8dc350123645d2960839b069efd25226c8d94ca0c666b0913526e367e9333f4f38089692981a6e220ce8d92d29cd446831914f29b868fd26701207111354493640e0f0d43d642571106395c3517a184461a445fa49a2433ce61e49f9b4889dacf31a6e363f50922f111112634d49c360e2227523684a1b4d12e60ca517299093f5e74b07ec5c86a2f4f2994d2232d2863fe4e84a6b0d3f5121123ca54869d47d1123fd2a3ed9e32a3079ae82e8db35969358490722f11769434ac0e32d1e687070a228683a46751b65a2066d3ca6e1a46d09117a790d4da5683cb5fa3f51729e46d2d1e4bf2b25a308f21e4db0d266256a21e4be1ff0d3add44ae5a26b2d75a127fd9e32b1))
(k 8 12 0x3cc92a6b0920e4da562a23aa4b2129e83a8e5b1114b8892920f110814460eb551c34464a990826edb35107b6c451a49c8908d90c1cba292a504752c6493a1a9694d4b4ff52a2419dd67f96a4ac1d461073fcb442c7f9592b2170796a543aa0e20e99bfd121fe75127ae95990a844ace63aa54a640cf312795a333335a35830524a439621f48ba9486a234f12a1f4957594b190fa52d2b07518889258dcad070d652a8c49d0b4089cc9cea1ad1b0560bb445d2b92a0a22450c151a19c1432b3388160c14b107db6a8d4a4a517465070cf4c4c18c911449038393c28cc18c9362c4c183db441c895188160a44889075091108da5ca50560cad2afd))
(br 103
(br 130
(k 8 14 0x11711b2111a7e9479ac6c3384bddc20d1aaf23f0b608a96a9e72b2362760646e3e0af49c6e6a46de71914b3cd5f07095354fe7b81cd268d57a6c999824cdaa7e93307b90c1c4a9da1272b4851ac122efd26644656f357846c8519232d525690a6a5483da7633113f6074f0938da22235e624afd12ef309b39c6e6a46d251ab1981c242a4ea4649b4a96a207352a481a67194e830952931cc1ea064cce654c44275198bc951e25743109469034ec658224a96a24469532b0a98da6c40e7e8da5699c65aaeb)
(k 8 13 0x2161ecad9a8f754c449a907849074ae2210940cfe1fd2ea51d63aeb23ad03a594b0e23fc0def112c55b252361630383847ac425d033da54b5888f71d6ac9ef110831371b123a1a36eb15675c0cfe286834bac55b0d056cd696445ee4d425c7f9aab56241c9b4648d05352d6740cd4a591926ce653d2e81c442bcf740d0655ac52a0938ba076d206a752bf44b91175892a0e88a367ea0695ac87ec5c4dc6c92c1c286eb31875cad2620e9316a3c9ee0711a595115e304ad41d0c47c64fd297450ad868ad8888323e32eb11b4ae1a9b7bbb444666434a69831912f117590d4cceb1357ea1b1b40eb2103888738da4c26a7988bac9ba58fd107819d67f25a4b61a8493f26679c252d8c89994dfa975883f507170fd8ba2286a12891011070d46843686833f952ad20250ca986cac256a986a6deed5))
(br 85
(k 8 14 0x44488ad4fd057cad020ba1d4891ac8b5d039ccc8395a3229a04224a1ada53aca227fc851b050ea5a91125656c95ee092ce6167523e8d82bb4223334b911759331317ec6c81c44939d68d93f3ae070dac854d3c5352b190ea25ceb3cab449cd68886b24e63154549d5da23f3b51d5923f11232406ce88ab3350559a91976a5b412ea25460e640d1b3f9b43f8e22b4f2971358884b4fead26e1a0e27f21a9a9e4206713f9b632eb5891b3ac8da330323e8dd644b9d660a8247d0dac9740ff03112a30e2979f98221b1b45c8cccdd7118290d21a7ec5d4108f9760a2c49b86d64849270ce9b86d1c2572949493cc62e26c8dbad2786bb442512434a9759034dc45eed5)
(k 7 13 0x444234358fe85cb622b5095a05114abf44864e85837a128328cf324e3249d0b96888cadfa1024acb56a03f9bcf395a0c555121d52a4ac4f41879c45170f327907b6c85092f95d255170693a92f2129a4d1b050234a69315a837b8b5519394960aed))))
(br 84
(br 106
(br 103
(k 8 14 0x1d6232f34b9ec8da262631b7e895b34eb44e0a05f95c6c19b1b95bad0310ea78ad75cfe324fd034e4334f73ae7e51606ad0751c59b2b41e22545310eb392067b9d72b22298ab61a9322286a32224b199e7222e1125f8dbf4aa88953e93050be3f52d44c4522105435ee3b50d8199c9795aac968ad3ce7e46495c45052270d19a256cd868cd82cfdd63b482c342db34869cc9f9fe3622291cfc3360a5453186cadee9b088a1a932f839cb4671fd2a21aeb26e0a25f114650d236799373f2328dc0d0ebb)
(k 8 13 0xad9ef2f0898bc7c9c9e6818a52254647c4493def3f038c351159d22799353cc9b978633ce3e4cd03103869338892d829114365e20a5d1b67e4ce3e912fa5c222cd4166651a062448888386d45d645c1b52241c3482841cc61b2b7ba3c20dfa82882a1a5d23683449031ee8291166cfd364fc870cd28e7e750fd3b54666a0e327f222869273ac7ea1a5f3f94e11b0d0c31910714d1b114a89fcb427f11465d6ed22e296cefd0893acfe3acdf0d5191715b3f40c41c9997e7f2d1195292922f2d83bb44b622465115291b9891783bf4979fe15936c448ca2e50e53519f959151aca24a59fe979445f989594a52f83c350e21aff1fa468a0cb5ff070464df3f86bae0abb))
(br 130
(br 103
(k 7 13 0x464ab0710cecd5593675cac2728c9759a9107d95895c861a8510d8998623e0612b8da7e7ba6cbbaf8a799b2b04fd22cd274f65dc66661d495a748c93395b355f11075244334c695a6c21ccec38d846a5693578a2c35770723288842c45760ba9521446e065f2224fe32cd48bf426e7e4fd7629f19444cd3f4468959ec9b66c855e234fd090a26894ad260f6af4db3636f3)
(k 8 12 0x4ad26998837ecfc90a23072222368887b226433f49bcc51885bcd5e40ca33f89111948bf41967f1113f95bcd2e28c8f75aac799fa7f88186f9fa8c37bcc17e22fd5293f07f1be7ea3758af0c67f12b19a94215fe7585d57a4c52a1a28e2e4445d21a859f886a15fe8783aec294eb958aca844add721868529d6bb40450c6c3fe1a4b54a0fa9176ce5461773f12295bac1ee7e4353545d3f4add6838891b1768fcfde61daa4a32a14448fa321591554ed3e7e8388a5c4fd06a57e8ad99c8fcac913cc1d4508ea913ce7ea303aa45462daff33c6c489264b81eddb2b53bac10b3f43aee0ec3))
(br 118
(k 8 13 0x3dccd95922cf09b1bc916188cbaca55d84d9d4b50ea5ac342833f2469f9d7353a8bb20d1752c6672a3075518bb28d6a4a8a58c843946750bb51ad49492217775246a29586c1c7591a23286c1d0e46cf72060e3038dc4c3a96b0d2767592a09b3ac6e2626def1967ab42b50e5199a2e319252a14a85192b7bce47bc654afd08ccfc9cbad5624c8396a52a1c439d69520e7591729f3f52a8d764bc3fa5f030971fd2b2b10e294b55189120d2b3f6191b25f451ef390f73367224d5a5dc5c464f6254bb12a53d453aa4d5b3f1450ad97db682515390ada2d856a14cadaac0c23675d55192d52d4a8b566cad9f11)
(br 126
(k 7 12 0x244f333cbb4393f519ee8525466867c048d95f3119e4495a870cf19c8baceaf80a546795ecd46cd44288917d2a234519945186d7ba144b8be9561840d0a8715542bdc9684521e3219479c64ba9567832bcc9586579a4c4b95e9f92aab09fd14cacf66c448092a3cd0151819e73177b8873dcf327e819ef01679354c5114b4ac99d76a5)
(k 8 15 0x28e024cc9709595a3cad678498cf43ab49991783a8d7711056a4cea45c3aa2ead0f62633f49bce8a0eb194ac3a92e4653128ab4266586b65346bce6a4c4952d440e6213157bce7e75d14147199f8ad8b58fc6e621fc8f75cd55624c4ad5a9b0ea952d415aaf8b84cd26ad15e4dbce7e24c912b607450754d8a39d6322068d94f99c6499cb4952d656478532369b79857a6c1c4514ccea9356cd59ecd13966867b345090a8d8d820d0ebb568b519ead12a21ccf1024687fcfd0ebb5ac1e520833d9d42bc75568755a89507556a1d1abb028e32298af4d9d495ad59aab0f641c83428831748d4a84d90e6d0bb43c1d6ac30ba2267ba4d5a2059a42856a325d4a840e0e930669ee6f1ee7e15ecd95a6cea404bb4ad0715a694d4755ab3e230d)))))
(br 74
(br 93
(br 87
(k 6 10 0x2049ac5c4a5054988155cac41cba13711669faf30810ba7ea4c498e61fc73299068ba568d82b0413641c44ea444444ea8bbb526107171d72b1d445d679aa1b013051aad)
(br 103
(k 8 11 0x25aad35475a062b52d5a92b15a43c0d2d6a8ab26c136793aab4439564b536d566c4446d0a609073cc4db542e92b4651ac1a288cb5446a32c175c1488a668da0622f354649b6abb45088dcac9b41d025888d42d1912b53e5ab109594e5a8da6daa1aa26d353acc46ac0419d2640d0e136793ac448d87f21e5ab156c346a91a2b51b588a29cc60b0c4b4674192d4bd3c14a5891cfe4d47f19d07638b94f107631194469e8da1e06fd)
(br 63
(k 8 12 0x20a20b3581a2ea50eb41d022364260f0d25683bf562850ed7f9053b447758869fa811d4ed61892cb45d40c969da7ec5d4aa308b861c7e572d52890d9c90a851a20aa514b177eb04768eb0893ae6b013051a1d5031fb1752849531819199fa36ed11791bf446c9fa6291cb4da4b60e41dd70d58ab491a36938899b863839270be83c265e12f8cc2498a4683cb5fe11a3a90ead26c96a0a0632997c419d632b19f85290f4514b294b14fe5a41d8c91c9cb1a6eeb8b9354a42c4ea49527828b19496c84a224244dc44ea8b883ac65282cdc4b909529294be0e11c9b9fa1e06d5)
(k 7 12 0x11ac318658907409fa53c3f468d63cd050f34d10b214dcbc46861bf48398d063347e9ab2b4dc7c4191a23529415362b4436a266c44c13544091b0731bfc609e608348e5681b553618655cad037e858a14c1162d53197c41e0a7e82367f053344da3e2fbf4ce25c435625f4284dcbc31919419373f3fc5892e4494b1710797866c6480a342fa6e7f036a820e5b174fd031123693c1b53148d0796bfd5a87))))
(br 103
(br 129
(k 7 12 0x8693a66c442d53a8f10d95a02d512e4790ead1053b53a434ed8d84ea144ea3e22839aa20c21e2293569fc3060a16307354ad86a028d126438ad3552e49420c8f4ec44ad19ad59a895c34d52b563190b14e90161843ab526244ad4042f8ad33d8d56fd)
(k 8 14 0x4ec1426d9a136972324dabe0af304b95ec13ce0b010a7a46eb3dc3dcfe222c491c45fa136f76a88c936f73ac26d9b1ba38fd0f62bdfa6aa243d9aa9b808446ce9b22258a0c46888cb50633526af1363b49f89f1141926f710a09e57c459b1b2024b466c6d234fe2225d62eb56c346a9da4d60a2bdfa11a3aca511196ac458bf52e830837b90d445197585318d2eab1d6445193f55e935686089357c1420439a355efd20a6a94d7ebde031719a3355626c7690ac33f9192ac3b55a9b7b94b214ed434222cd8c91a296a146cc11daad0cd4ec44fe930fe1da889fd5a6a8d50ff0542a6dd610d41a349b060c15274b0933ce22cd5784344ec4686633cc998c6ab2962228f75b0c275d60ad86a22b13f8f74cc2c55a889aaeb8c84094af729e88cce168312d3ae1a429e61daf70b186841ac6232d5692d21af76aa6d2f2b))
(br 97
(k 8 14 0xf305d4b623012228d9824443f91947c0d221d68f09d8ba8c938a78bb2746642c18088391ea313f8fa5de623e3064e8189693a6b11a9375a3c4b5278fa5c968a52163613aeb88841a949d609fe570512e1fc4fd36978887f14213aeb0ff1b136f78891b41d628312e3f93691429032331b03fa76568ca5c466362a21fd3b2b88bac75a064bc1d1e4a44d8a6a231926cde41d1e911124dc05470d2361fc9795848c46064441d70d95c9c83873262759fe571b088bae5683c0d1e1fc9b40c4792e81a4546ed0fe49cf74ba0e12e83a04838aabdd2eb14889b8088f1fc8889728e6b011194bbce2e1fc83a3c4be221367f23e6b01818294b118283a751e7314a2c53a7f1823053f21a26e3f4ba68ed0ba60a230510a52d1eb14ea5e56fd)
(k 8 12 0xcd07b2249e7327e4494af70be2b4679fc0c958ed3694a444ed295ee2b4a5819463549092280c6466a2e24e06ad75a3c15a79c2cfd26c810ce4fde68d888fd445da53c359372f1371f0734cc84c0d224fd3325f03809e65f29a256912b4f385a3daa970fd469da12623d572b1264d5314ad1af388845e22fd0858939be332b2e92b7ec144984a54541c5cf37e88b94549de60ea53075a597e569325a13eba93a2e5748cc9c49bce568382a3582af))))
(br 64
(br 134
(br 106
(k 7 12 0x8ba0a3fd0628697a1d052fa5c7592e25e3213c7f0fe31bfd12a325e40d3f12b4dd4b75a7e6f3a81fc9741e5aff0c63f8be28cdf3f8290e9b11751907438eb82a9c1fd424ad01256bb26a0db19045a8a332b58a0d2e25c20e56eb53855c7b398fe95b3495a144fcf741a5c9f91b4fe567eaed36cf)
(k 8 13 0x3f4415124d90583ce44b91e4d91149cac2bd2b7e89b8894627e9b4ad2e44488a6dd6ab09fa5e6a09b46a32914ad07428519552504d67292bad07519d5da25c4452e75a3c4d672888ff44a8c51c1d6ac328a6696a0a19ab35fa41c4d9d6839d43a9078889b2266a41e0acd11283ad546084bf65282a5c4ad3f88bac33a7e1573f8d9b4b2a2242451ad65246c3194649cfe0b0742aec25d6a08395a6d9a26c49c0c6688d1051ed9a9b24e72af0a16696abb8383ad033dceaed25c25e6a2232b4db34446023ac53c6e72838cd237033acf795ad51e1633509b9ab35fa24c973f440ceb88847986ab29c53a4e372b079889112565dc16367ea6c818a120a9b5dc1d0acf))
(br 129
(k 8 13 0x20a92bb4fd24a889d6cd0aaa033508b8cf399f88b9fc879192983a1480a95fa41c8dbf441e8a3f45faac4449d079c8b195c95dac30876a9057699a355050e24dbb4fd136a713646dfa879781372f43a0ad505a9c50e4da0aed136cd0c197bf4be41446b543ad0726e221aa8941e12cd13626c4dc95aa1ab6d515294960eed26a92923a285260aa541d23b190748e36fd3faec9a817d828d82892a5c88a327d2128ca0a8d6a892a22ab66846e72c11052d58283ca42aca53fc44143513fc9482a4a6acd5da494d508561a0241a9c8da324299aab272a49390cb3580a3292a95facf)
(k 8 15 0x3f92b2ee5b1115651885a8d764acbb5a8bb3e81225f49906af09cb051b3dceb2f942cf142bb46c147584b5ee834b828e9f2d14e51bad010eb538eb51c1576d51aa2bd07a2875cae6a2ee4a143a4aac51a0e95abc679d644a0ebb82b34889826a841a5c2350620ac149abc3351e2168324af760aac4799a42ccd57a8e7225c8d9ee305d6930f767892bdd82ab9589729c20d2e53b5424f3982b0429935758eb8c852dd67f8384f0d58c9be9ea35dbb47994a25d2b66858d56f72761ee83a7a0297678f72c44bcd458d3f19cf79c8979589779a143dd2e518f728ec6a56187ba6a1229320e0a8d0ca26a9395892cd5e6cd57830546d505194b2d2be9e29c43a5ca514a60a8e8b67053c1ccf428a723210e65a7a8dab512523b68a9aa0a19d4aa110733d0a28c8752c9441e724d6921435192b3576fd)))
(br 103
(k 7 12 0x143889fc5899a6a94b191132c55a14e1193a9d6ab47c459a22220e129712225c8f568cd1c62244e02ab6acd49a88508ccd52ead58856a3c9296a97106227353d9869d8883891aab1ee46562976ac3415646b04d5aaa2216b11156d586913284559774392925156d59abb49a84bd3e5e4d492bb511354a543888a9c76a6a88aad9a21b3b41d4f4945d8ab9dc6562fd)
(k 8 12 0xf747bb42b66a07f9fac5fa3f5da29c9b17c958ad4d9fc4895a5aa3c2b4fe47bac0ea7f4d92548cfe22cd08d25c9e2449fa1cbe294435099ba5eeb1128c95a2c48cc044396266c45373f3f84dbdca51fa8cb04496264451966bad1ed514a0716a94a3b4d53f51b2f1aa9fac52e3544959a2c511869da22286d6486a3224a9126e22cd6acfc334d5888ad3561a41c9b7689b46dfb2f4385690b113b4215fa8d15a768877ea943ac9b9799ad521a769fa25c9fa3629a6daab13faec8890711b352c45ac461a1fd073048990d495132c89cc3511227254d9259aa3dda2942749b7688b89d80cd51a2752b2ec9ac054b2f09b9a93f1374f8885d8ce6576a1c4b90e3fac5fac3))))))))
(br 131
(br 134
(br 105
(br 130
(k 8 14 0x1454a4619118bcb43ad0b908eb8887522eb111b6194e8ba3426d4b3ae22b53b82fc5c2146749ad5022b3251d61bc8f33e36c32b3175ece48b8a74085496b0b90c7488943618c34a9115a959428a5a87216aaec409629082f448a5587598d92d4944a90a58ca52175c3c4a97a53429cbb45908575ab21053c5e8b394090f1d7390ee4a9d6f11864e96a4a89d389ab21498932bd2510f469216aa9c54837a6d7a4ab0eb24fc5398657d3f49bae22126eb04bbb8afa4dd6a711154b0d6f2b)
(br 106
(k 7 9 0x136878a7163175dd3c4da1e24640ac48ba5253646955dc242c5215d85dd3e4a242a7a4c8891143a6d6a136a1ca45d894a4d372f84c0c9084d977215a88ea6c31a96bb84bfc958ad2bc40a6c973c84bc5c4d840cb52ebd5890b12b49ca49588357c5d2aeb)
(br 94
(k 7 9 0x2067b3ac9c9e290c2c20e8a4a8eb2552e42cacbad471709b28cea28c9b2e258ab50f4a8a31029b2c50b0914627443aa478a72a33a88d8814da1c4e5e2a312eb14291f4ad0f4ab0c216972bc85a8c4392a9b98a4225ca326d6325)
(k 8 12 0x1e4874692b40a15250ff518909dd260ee43cc52146838aec7921c75a8d02b5061286122448f28d861435dc242850ac32d50220484a851a95051d45212b4ea0f243c0d0a2a44c428d2d1a4394614e711d4499a642770af30d1e4988590a9343946815ac7410e789d6a730d0a4764a45cea3ac758b7a2a9c75c955a29c9b10e51aa449881a6cbb24cf21d4bb438ad1d5467705f2148f4994e51a056b110a7bc55a146770774dab4ea25ca712b0bebbb2a048b89729cc3958acc5d25858259869729aa15d9dd0a26c45eb212691c2517a6aec9592643d8625231a2e971fe832cb195da144251722e849d6634b917425763c5094dab52ab1))))
(br 97
(br 93
(k 7 11 0x21c1dd42b10831dd622b288a1449ab27fa224450aa982a342a43ba360a26c54c14a33abb44b9461dd1a28c40e2217c7176a1d5221c774dad43f542414ed0bea8c4552445051fab1428812124f0c64da5d4695)
(br 117
(k 7 11 0x2a56a888479473b9d5da2a57aa30bd42ac410b2944552234854b84b91937a454643c2c52e8d47a542f54e0eea7468958c89c91a912156e0519be533f023543294867e8dce416eafa4c27a9e7f2b2569489390c3d5305)
(k 8 13 0x852d4872c448a550510a908bd1e2855892a17a4aa342157a4aa6c78a42174e2a92de0b2b14e4da8c2c4954d8b507b4b8b695136284f15492b059d811abd42ac44ba542352e4a819ec64e92b5954c16570f085439462149153892bb5111213a97a2a50f1d16a338ea21c48a54a73b0889233f28c95948a38ed6cf6222851424696b2112e9516e2149d11e7325c4799d1ab19583392a5f0bd33a3c4296a5892b0f4dc0c2b24aecafd4288ca152a16c479524d99c478dea35e8bd10e8d2d63a2d478ac45491e9523a494954891f0ee4d9bc8f3aa8dda1e21bcb79ca34a32d48513647d2219e674e89151af442a5423495a68e25150a43ca72e891475264e5da43d6e23e788e70f16f87a3e910de24d0a67acaa60b1b)))
(br 93
(br 106
(k 8 15 0x27ca6539373b3b42d4ed5495e4dc2c539db2b2169284652aeb84818ea2b176882885aa32d3f5631710e66a9c1fe952c5d70916284898abe36edb1a0c8ea0a136b53b6561d54d41458ca4243113a92ba69212c6535121276c65d64943fad49fbb61693009f29d4502fd8b890c154e2c7214456a4ee122bc9f19a4452182a9c889024fad427d6294c25d64ad2943d0911d4eea25889598c6ddb431fa9089b0eda8a7cf20917e9369f6692545c4889f102637fc244c55184bb52a45c489ff0921e2a31984bb563232427ea320f29b9289527ca91294ed0e4ad444389f2232f3ca6ca493ba8ac5da24521119a4ac4334b19f84aa86a3ca44a5633f3f99e335214fd46124444f529a1c856b03)
(br 118
(k 7 11 0xa3126ad0f28d0af2c48da7e172509b43854a4c9b9783f9dc9f519d427e16548a922294a7cea284a71e288aa4774691b28ab10ee4f9d5470514326d1a1c53e4990b1264fd0e0a111469dc1e4eead2067143877102424e29f51ad44c636a8a1654888cfd1b24a9ed44b22a285a4d0f13ef146e96286121fc85a129f518f12d44c55181b3c26de28d2c55a95)
(k 8 13 0x1e4a11465099a8522e3f6124fc859e485a864a95071a18a3548a319a4a9465385ad484925137094a87714690aa56a4948ba12cd1033899a1d6771c546b54f9d41d59a27c518ee54a4ca88e25455285a056b1d24a28cea07d3aa7d9a1e30b2a47593685c9475c5d2a09f38d0ca8aa433ca70b02faa5262174b4f89f4d9d56b11040c2440d0ea742911223170fd40943094a826e073120481a1c38c84408873890390ca48b90e1e491a06873a8ff12aeba8c456a8d11a2169f5a88894e8d418b546496a729289f5ac2d264e44a99af113b46a9c3c51a4f90258d2688ad686103432a49b16a1dc7953a342d55293428ff216b512240a22929254a840c2d6a9f51c144292a0a13ba14419261193395e96a4dd6565fa954162e26d0b1e259542fd928750be40d233ba14a8919b2923a6a5612b1)))
(br 117
(k 8 10 0x4894cf21474894e0a7b15229d093b68648517494ed85a0c9c9e2424eda188b9da92a0e16a30f61da9b319432b290c2ca1d7485a5c82a42a9419190ea24b0b4660a8110ba58c29520a76aa526d507539946539299289b10b39a7c4fa9c1bd254893ea3828a742482bb414e7994c0c66a6c1366fa393e42484ca429c9522a35e8591d496a569126c76aa66312976a123b537032369689b3aa561fc334a282a9d3e0eea12a40fb473ba7c82a9e1e7312b8787d4f87d424ea495093b4f21f47698d624852513f4b522a782a4daab7)
(k 7 13 0xed12676c6c27ce6cf24a5a87521dda334a9c14b50b141636ed4dabc2f64a769054949b1e292a2e76af55e5951d0a75bc147ea1684a4a4e4f17693129d09082ce522ed5baf636a30792c5da484b184858a3a1070929d7a76ced460f2d52f48e9625e890d1c1cc790de8ecd2c5ab090a35ea9c1e5aaed4d91110a849db2f10994d6c4863b1b0b59083fad4f24acad9f03)))))
(br 94
(br 105
(br 77
(k 8 11 0x3545292a47ceaf11aa1236743d1e124d58fc14566c2246a32728ea52879893158898947472068fc8c4fe3e43946909be02272a79bc37a3ca7c7e0b25103928cf78840a14952ce92a8c4a90392ac5fa4fd5b1e24895242b3c548894b90b1f82b0c12356cb5253092e0c27543cf39089292a612469712f213b84a9633124687ca43f8328ce37c7d2e21d0ad52621d4852548780a422626158c96a617c43a3c9290e589fe0709)
(br 71
(k 7 13 0x4b9ed1b40c4ad5e4e50f3cd034ad4b250f68da062551d15ed51465796f258089510bb3a56a578842e72811c43d8c691272f123620e17210834ce168dd4c18cb757cae0a7d04bc4cf63fe3625c5b44e566f20278895ac8f15284e60a78a748ea72a38d903294f6c3)
(k 8 13 0xa9274549ec9786aa4a83899453544890705548835283dc7d3ab70c61d6630c278a5487298355054967e4962e91092cbca1c15224e97cf64142a5aa2c64a2567d82a4492a869d051e5aeb15a6ac0435687053084c4bb1778a5506af13147d33494c624a7f2bc2fc7c9647d8614a0bb672dc2e96f2530a0c96a3a7ea4a494b253242214b7829f616212ad23e90b54a39e690a032524a484c3a1892a42833ec15d616eb3a4a59125799222bd3f809f457a3e2bd6e831053e86fb389d929054963e773da5c56c24b3fad9bcad92561c7cf61bc7f47c99a12ff8d83fa3e7f98443a9e899fe7d85842e0278a544fd1f80c9492a87057583c4ea49491b3c6c0eaa54392545cfe23a7d7fc2ca38917889182882c852580baca613185bf447e165051778a128e9d4505098d9311f616b723e8d91f262af8590175c9506a3)))
(br 97
(k 8 12 0x20aa926c4154a2c482ce4f14ea3c19e5b548a9c6d2b2951e2a44168698a154e27e8519d370f016cbf455482c9ed4e21c674d84763246dfa9d1366747c0c4681ee870554bac2069fd1ced9d847eb27fc151a08fcb4f6a501654a76ce487974f70554887ccc9891f0322e879319fa06203434c4b73b0f24a8f182845535624044793341ac53b2b7e847d4c255058fcac98a3e23f059590579cfc216622c51f034da5c37a3e9f94e202a723e7623a9c9dca71fa549bc7e8769d4ee53bfd1f078d94914e6327ea3e3609182aa5d64fd1b2622733f8f9bcada768d87581a3d36a3)
(br 81
(k 8 11 0x12515392bac76c6c26cc63b5053d83c4feed19b058d90929c53c144b5294e4feed75d0c3d85398d36137393c5e6494a724a82bb4f1212929dacd8dc6466bf440505494c23c496a4a494a289fa3ce60a45d057890566a0cfa11920b39a1875494cd98a0c24b5345e728f76c2c4e5fa8091d4b61258509206859d7019283b9070523a80a9c9683cc0e3b090a541922eda1842d1b41936a514b46d0ba2885a82450ee7592a443791b2033f5389140612859889b1db0b0a93c50648a724fc6e3e24b031e74b23b1b096d1e4aeb2062965a42d0325aa0bae4b01129494714f94549522ed08d9853e47d2213f0b13f1b13eeb9082da0cf3053a0921a7c2c4f922eb9fc14fab7)
(k 8 13 0x40c8793f4252eb727e4950527a1f60b1999899c14f19588ba4b210a29f60b3385abc24224266a3612d54945388ea42a946425c92a468f0b3e8909f52b47c155e7b0f3828f3858a711ad508151cfa53c14a2a0aeda18798e3052421f5e28293176c2c849e2485aa10b588fe219f438a9e0a414ad76d0d064852b1524692b4b9254894c84a029889125697122af3ec4c7689d4050992c0c12ea58092f57497242d58489127c4893e4b95e7d29e0a20a8916182a45db435bbac424ed29e0624aa1c149289176b35d64149f9da84b352e495093b450e0a2b4717690979c3d9e22666c2449626ed0b14a52175861334fe20418ce30516266b554e15b1309556d4ddb430976a8f3668fd33c899fd0b4acc40eb1376a3d5e9b))))
(br 129
(br 118
(br 103
(k 7 10 0x14916481262950f28992a8d23609d3f9ee22297491142d4ba1d9663b4313d8d9434c6964abf42573d889139485a9645aa3ca18eaa41663a848a5255fa16a8754b0c2a526294a127cf211a9f6682843c9425f20e523f663634a884a628d0c13c4fa25662fd0b5256524be228ed0c8daa50ebb)
(br 93
(k 8 13 0x23691c245a87110eada284da1dab291d6295fa21c8db54714dc9421cee4f8a5255520d543b0458a3492bc5fa7d22e25e9ec5e1219b2b12a3ba2e12a6a96b3d5150f2f8888728a21daa5acbc3a8874692a24d6a12a43aa49b6a9fc29345668cd9ea7e5214e8d1093f8be9326c9ea7c8793e368b5548a4b05413ea1e3b4303fd162e4f411a5dba9637ea5438ad6523f4a52d426d6b3d8e8eb26c53e2e9da52fd92a844bd2a4f8b12345891a55146669d48b90ea514a6d24a528ea9f12956a4a95a8858954750cd4bd1ab510ea516a529b45688788a543a88752843cf56a4aa7e860874fc941826d1650ea524a8da55fb31)
(k 7 11 0x18d3b0cb2911d4f95275294144754a49fa4887a6cdb25256174798e92f44cea1e454c4e5213d95c44508cd4fca43693f257588f27d36d50a92c898a5c8729c95a368ebf44b84bcea913badc9e4ec7512e4bd36790a90ea33a6e3a87254be24a4aa5c92a9c3da1c50a6e1e1467514a26d6a5924a3a8a35296a812629e843c87255b9fa4d9b42450f7ea551ec3)))
(br 126
(k 8 13 0x2ee2f3949448d762ecc39d93b46c42aed9f310c3918852962e1b4959882ecfa47cee324ed5992ac46785899cc15d88d2c4589028553869c6c12a669636313e58a1e8abb8b8cf09f3e942bb1a612ad34d89da8576b1928a113650a5423ca14288f4aac44290e11e85588bb4aa35872904da1ccd468cd4087d0fa4e9644f96e6d2064a1765393161a3421d4e6188f2864a81428cf0a7205a62844999e59619764dcbc2ee2ea313114e8169a1d4b1d0cf34c948b18caecfa11958858c654a19a534faee2ed5)
(br 142
(k 8 13 0xd51a6a51467999e35433e82a5698a513ed55d9f45ad19a28592ba6d928cf668cf13669bcd4aa719ec3021cf39e8f2bba18619b49f4d93154821d76498bb539f44d88179a4a8f06d2a50f3169ad42350a0bb3e9149f0a33eaa68a52c2ecd3679b64a126cf1520a71729ca9798a14daec5496e4bccf23de64db0d4a10abb186121a19e5768d2a4518f261a6c5488f24c9b3a9210bf31468a124c5da9c95a3d02d35a83f936bb0ea4dadc242409ed422d536d36ac0428cea0bb43d151a24a9f33c47875a1add9a12138a7c23d861024fd0d768d0da4fa6c5391e484814988d21d36d35a85093e40aec2841ee5e8f61850e427d285768d10e51a6c28cea79adc23ccf21e7a1ec9b97847cf52f40b4d4a296b71264792ed312e34d4a1f53ebb12fa191e34d0e66a6dab09)
(k 8 14 0x4442745391e4d9b622d3095499a65b89b2dc4ab4d4a1f43eb4d09588cf2dc4d82c9fccf23e26d388ab42ec90d1423d365dc956221253adc2ed4e8d19e950438f7434699eb52524f87b13eeb9999e4645192a4f89527cfa5384f9363d9e56b4308d4acc5774519e26cf35bc9622cd0cd5d96a1d6b70b69e6868caec4852f5db4cfa256932dc97a3245e42bb11790b4e0210ebb2dc4b96e12a3bcbd774316e4bda68f090a7d6e25da6294b127d767d246948a1aee5e2c53e223432529791ed34aab61229ebb17623da6b50eb5b84393e389413fd0d195d8bb699f44acb54989b5b84d964445174868627e327d5d849936b545da7019e89309525ca52529f3eaec44cfa5690975936b714225cfa44d5a24cad26d094a8b725c9b1368f36b4e4ad5))))
(br 84
(br 130
(br 139
(k 7 13 0x2ca3e5184999c49b3e36c328a8e851c7c519f6164cd2d27a4f4fb3928290c749085ad1b4599c04f6d310617d8625c959f5a6eb0fe4f92b4ccd33acee41833d0a2543ba343f99e8524888a34ed3ad151d4ee860834399e1da88a355e4f9ec3f93ea3214fa1464ace76334cc329c888c352a0e3e3f4469fa930933b93e5395e3ad1b2be7a5d3b542bb)
(br 149
(k 8 13 0x19e9b05b59b3357bcc999da398a74985d57bac7e8a513f333e84cc632ea34242814443197686d55389f1363f99e4f8a709f2e94cf74307b4fccc4285f4768650a4d6a0f1444b220cfa4f5427b76aec26e3e2949d17495478679651f13d2e92a174c28f99824cbad50ba87a34484ba3ad1a18c734eadd4e26c214b29311d49a3d6a29caf2427885d808eb88a3c5391ecf2944f62618dd62be8ab73eb4c4e93f46cd3b6871214275d669c467a12a8d3f4ed11b011112f8d329cbb978a7878eb46dfe679668620c7691a1228d2ea9c2dc71379d616f3f4bcff43cf6973e88d274b71743e92b4d4740ba7faed1a4abf4ed0bb3aca6c3cbb010932dced14e299761e4e471174b73f42ea16373d50853c3c2e96e4db4c214babb13a4b61e1767e69a5e3ec3)
(br 144
(k 8 12 0x15e51c2c4d829e867b42c9b57bcc13f3313ea76693a57bac1428d539490ba46a3b4311f50cbb6d5a93315ef30878d8f333a94518af79a7cfabb14a4e887c7cd54a8a53546a94d4a974aea3e47a3447a76662746a91e5ba354e12a479751d14b5390f47a356a2eceb236859d68f2664b9767b1d68588f1bd3347d0b51976a5266a59338d94f8590f28af3405d6b73eb4c9982949da1b4d364fc69ccc0ee8d19c1dd2a5d69d0d762cea1a3f4d0389f45d87db4b6c76360ee950974a9f44069a4dc53d0eda8d0974aa75d6c3)
(k 8 14 0x775a9dabb09b3796ad323a3c636c31e6223332144fa8c5790ef35d878a024f6227b14642d2ea514e4451b4666646616b769812e5397682a48a0ae26f8ca44f11d68cc45867d0c3a48ff2dced8c843da65dcf4539da799374946502788d313eeb28a75aec2ed3975c6622444eb47496a3ad380d0c5d861cf5d68590b8e8bb1458eb0c5d91d2ec19eb33961cf6361dabb23675976c38ca8451844541439f49d9336aa9c519e6b55d85b92e5397c858971012fadcf74f14a9b69841a44a18914ecf34b946699ed1b16a52a229b22221ca0a22772eaed871f))))
(k 8 13 0x176a5095936676194322e43947315d8ff0bb43a568bcc5a711099a2eaf7993f75b344068a6684393f519e6bb34d17226406424853f46d46c3528d317669cc469843b4e7e0babb12647b4e43015ac7451895143175d885255862163a12d46e2ebb21e45d764a946c352bf446ceb5b99e43c4392a51cec51c6c4a91f4649151bac879d625b0f89850ca475a1f114acad8624c8d28428526b513f27e675296a8716a5844b686a507188942b59fa8c51a2e9592db389fc644b6564b4a7cf4b59fc46861178d8339ee7f613f49fc6542955dbb45d93327b212d5a62b4cd48469977170bb5a8a71a6b5958d329e4220cd32ee2f3d7585384b63e818baedfa26c95a322348f2853f949191432957bac23687948930599fa1c8ca5a95a1aeddad5))
(br 79
(br 93
(br 144
(k 7 12 0x8bc2c8d4249b10946bcc286539690b28a7fc64fa0a33e8a70b4649b52829c5ca746c1411b114a8f34464a1d47d2360acd05395a462c705a180fa2ec25e71d38871468a31c43aa0a7994e1623a82d0c714dad446ceb4989b79879c7ea20c67d0e20e34d46846d352d75c245a93d14f4d46c043e85329d1b05a1899cb46d33453a34499d699a464f54579905a1899ac6f3299f632d5)
(br 139
(k 8 14 0xb128d4a256a14abf40a1acc6e863f460a3666142952342ea22285fa7db1c14146fd40879c95052e8f388b3495a86162fd9188d335e6d50e24ad1a41616b514653e4642457ce643c6d3fa193f99bb476905266ed859051dacd8cbac528710fe38cf56a2228d2673d6a943828b52841da8898d1ad566a9c051518a158a95fa294a314295768b1a34233434cdfab16a8234a140bf5110fd4aa4aed099c451a8c9337eb559a12bb18a199bf41f4669fa608e6a1b1c2c2855e4cd39b18af9fd0e0a53)
(k 7 11 0x12ab528680b54494b535622cd13630460cce161f46aa9c6aa22b5a1c14a689594842cfa8fd143ebfe0a143294164a304235aacd53bf47f9d61e44a50b29a34fa12a8ea4b5142c94894bfc94d8e0afd5090b08d6ab34b121624663143297ea566219b2941453d7d0f04ac1482a85fa3897c31bae86284710952c40d4c679a18b198b5536ed)))
(k 8 14 0x16b053f4ed1facd1094943ea4b0566adc11a5a92b055782d52166abd36050cb1a9eb73ec159b2151c2c4860a24a4ae67056689b678060cae428d42c9b5ac744d9257889b24b0b88b34336660f7432665bcac9b142494fb0b90c1403d9f52721426864863219b214db555ef316a50cb52360a7688ca4c8caba8326daa13d2c5aa29d2566c44a59621e44451a51ca73c9cd9aed266798a48cd30ccc1e59a4ea9ce629c2cbb45792e7d49c1453840c9439a4a11b43538466667328cfb05668319f50914e928931ccfb056ac856eeb))
(br 74
(br 149
(k 8 15 0x1aa66c2ceb1256aa6c1e74382892a6d0b6a9fa93125262ed24aaf4db3c19f115a99a4947d04f55d5155e7d46937016a890a6647e5b0b22e0fe5319e830be931cc498c6af3e8299ec935ad0e0a4c492a84294a656d0c968a194a2219f6398a349fc2c6a9293568698a6dda414578a17fca424d4282c942c4a53f89da0e3e204b124d5f170589fe76285fe46c7fc8e62ed7eaec24d4522f3d495aa788b135448c938ba4a98ca5fa26c37a5c5ad0c5d8a54b85d1063987337926d5579f417c52a82734b9371f0929cd4a102809e230a4d5e1d6935aa3e0ad30732ec47cbb9092d8896247cbb60a5c8f9769b06f215261647d0bb1f4b821e7313d269d04b5831f39a951ed3828972ec9b76876a0a87a3c47b4c162d3a69054ea5c4a5058f882b4cc14baedfac3)
(br 139
(br 93
(k 8 13 0x2d4cd35499bb48ca163cca3b690ba08b1699f499a4679986518b169c7cb38f3247678c9fa48cf328c7eb0e3e1d6669db190c649986fd50d6c1e669a9b096a8678758f861cfd1b34cfa23543458291b08d278ff09768cf19e47146618b169c7c94a0aa17ed0c3e8769fa4f508469fa354a530da72f4b8ed3f59e262ed3f41f4769faa14c6c70b11b67d0c354fd588fd52b4c14298bb6c6eb3f8174feb10fe3b53350cd33cce68d1fa935794c34e3e2951115e5361248caf90c05aa33caf0fe6787d57d0c428ba46a84469a6859863c6771f828a54ec9db3c2e891b54b2af0b1678b1246d54155f4314a414b157a846a8b19756258cb1355054092350c43987334ed4b1f7e8cf1aaaf0fe6795e5912d3f896b555eb110e48d3b50cfe57c25da83)
(k 6 10 0x10b3cc11a3f8ed85b550649baccf08d28d1b3ae0a28d017eb0c5893323f2d82896c14fd6a8f111f52962fd569e62429993385c1457b5602d3))
(k 8 11 0x5dc441e7115d8bb67b3412585bcc7990b46526eb0eb84a0279a6d5e0e63ad5e7543c498579374708d57a4e9af3092c2d5e4dc05a634c80c940c73da1857a36025154f8c9f44699a0612c4fb190a63ba369a4cd230f631d0c1d476d396c2576d510185846a0c93759e6678969432514d8593646ad43ae320f31f16a75cfcaf85a867d5d84e9e6eb2ec1e6eb39879bad2e1dc50ca697305768d26d8630cbb1d6971256aa6c25c2eaed8652cbb5ad0c4b84bb0cb55d8b51865ad3525296d54dc7c4ba66a590f8d94f8592f30c275e73375a3c3d9d621f1b42c574c623d26eb578529242e89351e9e7518675c95461249d0c399bac41c2d2e1ab451aaff5d9f5a705)))
(br 93
(k 8 12 0x1467f2bc5894a3f546770ed57a0c6688d4ec51b360a29482a9dda214a5355057e8a7414294fe3555e53c746a94620d624ee0afd0af4194eed1ad0c5287751866cfcd34b850e7669cbd4e678584f70524248b54484318e70521daaa7579f45190b1467f23451bf54a0bad51aa8290521dfaa5418a523a92ad5050c639827a36424ee0a3f4f343b554f1f0852d63a6690b0a6cd0cd9c90a8d828a3334216ca92ac4a52c657c15fa42c8287f51d840a3b0c268a7120a52bf48d8af7ec95daa1)
(k 7 11 0x414a38588591b3975bb450d0b49ad451b34858a2c24f63cc3ccba8375b54cf2365184ba356a214b1294a3047c750b1b7eb0c2031d5a828cfa9312e3ad0b51a94499060faaf29c2592d4e61675a5cbe8d829050c35185465f2b20b1f539428511b1470b8e89795a95fa106a1151286562567347ca175a9c809fa8e8a13d91d4b61620a9e9f4a175a5daad3))))))))
(br 137
(br 99
(br 77
(k 7 12 0x2f4a52224459e33d7a52bdc2b54af117a059204f18e92d43d7a535291b0ea30a3d9f0519a4957a4154a1015ea954641448cea82b3449646bd092c3d7aa55b8cf26a8d12e67af4494c2a556c245ba4a808b7496766789299e752541ad6e88a361a16e9d2344791d3c50149511a793d11a4053b5b9ca948d80b29d9ca1b1b47b3e0a20a0e30592a3c2052e4043fcee4051e7552a8d7ac3)
(br 97
(k 8 13 0x10160b3cf3046b3d825b879adcd3519ac359e62566d484d378879ade028f0b14794633e221ac4484d4972b67a3d3b0d25a6991a04b95a3d3a12aa31255188d5b9dc9aa4e2726b698f34e51b9b84951195c9d35101adc653a8f5291b13a4bbcca59a62749693b3549cd3958a129493a329d8da3d9e1465d119498fe1fcb73b92d4751ea50d6478772668e9ac8350a341a54f9a8718c91b11ed346495a37354187f08f95b4c9e8ca95c9c1a67a53c2ecf48223e8723e832727f32cd44ce6a4ac64d69d60c147984d60acf11246c3ce6a46e324b67a74829e641636a547856e326991b3b8d347a9546bd)
(br 81
(k 7 12 0xcd21aad106bd22242cb78ea2425a849a685c955a3fc7f8911f60b2d4259a47c8f16c909a6484855b9ac928ad8f9ff0b5ea5c0ee4796e9d82b0469a1606b9791ef307d42d5af108f8589d424d62dc3ec2e5b015e93b2768daa44ecbd3ccd6b708f78b4c1e2ad22f19479ff0b8e88fc6d0b23210b792756e6982def24ed6e5e2ddfe34d0b4063e6b24e23b3b8c9490f130673251d48cceda61dd1985a3e0aa5)
(br 105
(k 8 11 0x11d5297a6b029a960ac108906f98a0d7a678831255894a5e9ad2ead0236624bab44baf5061829d1015e83ea760a970f15e81bcb29782a94d6b711a4459e444752340df113ab3d5a2dcc111a14192a226f4eb3e0a495092169ac0435a169716e37a1292cc42d7059290156b3d7a49456c244ac5eab63a4ee4af1060c96161f50910a378fa30c94b62b7831254ce56135b7c969e4e51d9edac3064a496730b35c154a8f)
(k 8 12 0xb147458a224948d2de12cd21260c1425e1e4c51e4c484d6d5ebd057c9e0a11e56af456e6acd84b3c33d1742d1e60847c5c85c95e633c852de1a035c3d3af313ab7084a9e6f26b0f7981664b0b24e4963285d6d1ea504ed042949d92cad1e095a3d3b2713a49e4b1b11b0979b3c49c8ec650b529094688da17094eb060a08ed0492a232b67a3c4492eb711d4482966b82a130f4b9251259a9414964f0526b0967bcd9a93)))))
(br 94
(br 103
(k 8 12 0x1d6a721218c48d4d2b4360a9b2121d4917684653b0341586415a62370540c2760a18e0697095c9c48c6e0a42495bb5ee9b06f4d94a8189182b4e4a8f2123b484a0d5e1da7b538a1c0492c2c4d54380abda626a286eb43d4f010af9a93575a3692c2446c3f923437bbb536ad0834a9221ac35a460220dd64254e4b48d8eb2bd4e1fcd32bc34e4a9137c14579ee53c044950d3a95a48a03094db549382aa9dd64d4d55791d7b830d3a9714e2729d4dc3c24a734d94f1b1254d892c6d4eeb01c61e93c950646ceb5384ae4e833eabe0a15e75a9c4d51a4c46b0779abacc69704298d2e8f09aa15d641425dd73513575c96ce3348549424af749cde7324e97478939cc971aaaf10aeb98a6e12f3)
(br 117
(br 91
(k 7 13 0x28c809e69721225c9d80cbc8095a7f1014e83ec04ad4babc2787d5544953948c35462449693b0109127856d74ff099789d1524e9ecab879dc1ee73212769de1e29e97078a7495a460a809ef554c44e92e4884893b2587c34de4141860b250ad0c7253092f0912244bb55e9b1e6809014aebe04b449fc414e24250d9093a7303ca349d819ec4953a42a6e1ea7)
(k 8 13 0x1013c4614ac5055a6ac24141496469aab4d5849dc84a1a959bc8092f8492585a5c9ca5e9290128e91c24ee4148bbc5011253aa0225aae9855b093f9173c41363ba464b051254bd23092830137a8c56845d5b093b48492576a6cfe2b443e0b2515a79c5ca19319a8a335430ab4fe24aa30c2ad28ed58f89aa14282619aab4d587c2425c389e27f56bb4ee0834693c21536414d51e66a90156cd51b0f1354951b12d496821630906596c066b4356843cada1c25aa7f53aac48a022448310648d564a136919c9091372526a9589b42e4b057989281d682619ac240a74329ca194e6b9ac04a3a4611b099ac34a2a6a29678cc51b8684dc2e4aed5689b09b798612a446ce5064352b1ac92a6d2305165515350fe9ad75064891a4dc25aaaf))
(br 145
(k 8 12 0x8d849e2a73dabc47c95a9e1e495094b90f3fc4263e6f7b9094ac4d61292adc3c50d49656494ed2030931ab429e021e66384b555e9b0a7cb527809e24f49b7b8a77f8808c66b0c69b2ce4d89ac054e2026b07f80a9e2e7b57a8c7f84dce5e223f257b89ace602c30973555e3c4404ad789fc84a4a4062eaf1179ca4a975191d12ead4052b5b892a5c9c9aa92a8c809e2b73b81dd8680ce525212ad20223e7784b5536d3)
(br 152
(k 8 14 0x11b43c97081c3d9a24b2d24a42c252e9b085788d54be02818809e27726d4a47c424fa3c90942919b39ac42a6d2ea315a8d8775ba029285194af1405038b85b90a0553cd0d5b031651ec974292d52bc45bc054e12740cfead26681a5b2508f818ad7fc6dda2445192ead13556887cd65e16e51a1f356ac045194e4b91e4d61ef30b70d653ab65e15aa747c0e12ab03a92a529fc40ca5435e2858d887a1297799090ff8ec6c84bcc4763640452bfe5b391e72551b0c768ed425255b8b76a8f10a7569ab014249295aed4d841a32911229b5191d26a49dab011aa52d5b42ca79ac25e6af07f2b4849868f212b78188b9099aa72ad14142adc2de1221335b3a562bca38bb5602294b3852ce62ea31591bca58bab4a0adde2d3)
(br 173
(br 82
(k 7 12 0x1095594e619093b4c334d1e25de61e7611ee798f3a8c9539518b1ce5615ba04568ad1ee81c95da1a70f12569a3c9ca4aa321e51835cada681ade0b411465690f1e65196e69ce60a1e697a73198e89ca8cb714185ab65af10a312e3fcd61202dcb49d97a72a3618879ee81d0451ccd6f01)
(k 8 14 0x20a42ddaab09b2c53ac310b48b4c415220859ac260220b2d23af726a406ced39c88ca164d9a6914764aa30de849da928769e476c245387f42e4af7559014350942da6ad086a15e22141849d99cd60206b699366f1f60a7690b207511418593a48bb425741969a64ec164ab71054961e4942bcbb3584842c75257bbcc4251b1ed5e1da20b4b3dd0392a5c9292510f92bb56e425e6af4d87729c5490a8f21e41636202d5849fc829e61dab7968f384a5c3b6367983b5222d876c2d2e8f1fe4a23c809fdaaf70ed92892bb56e79abd560ab489fc8189182a024ba3cf3619595c49a987511aa23e07090b7418ab21e92a3c4db542a4f655add2305084d0e6a505335b87f11e3faac9b6ac05a689))
(k 7 11 0x6129d093c44e5253b8fea314626d2e42496a87013c4fead11f4b94ef31ee8da129287ba367f53878c6ca89ef2576a3c3b9431f4fe46d1e13647c054679b0c8b91778843c14f128c8f8d88b88f8ebc55ad31e63cc34e67390d395d842ac41a8cee25c7f34e5681d060a2c256d0481aa3257684195b2d23296bb5e20fe4ba127baac0ef339aaa6a340e02b7))))))
(br 129
(br 103
(br 71
(k 8 14 0xc6830ad334568eab58889d829aa25c914ac92ab5da7b11a8c8cd354ad11aa5274ce13a90d04929da4d56b2b3f8cd3543fad4a74088d850c94ed9599c808b53b6562755a7f4a86108556a9c284f78e95ab52be6aa228e94128aa8c455aed54a4c3563a8684d6568ec9486a128cb559a49c848b7354655a25d4e11ac14248ea0244656569fc80905404ad9391d0d53c9830111aad9a96d6a25625711a8a862b64e15a584ad33c6cd59ad8c3a9aa5a9c424f052ca3a0dad54895a5b76aac7693a468829db2b244e2414304ea235565293aed338b51115ac843d8ed123114aa74fec30ad8892507588ad461952a58e85a880ab51a40cd45696b11868751024ab044e8eb1112b4ac960a15b0906d808ea56ad5aad3)
(br 83
(k 7 12 0x3349d0aba195225e6b2ada647466a4636850a58e90f2951d2760a415254d5dac121a1630d13aed21b11a19254763214b92a3624e5f3109d768cd88d0c1c5da5885546c366a1ec86a3218e86ab368b12942366a889dda63b4434eda8a369334d52ad)
(k 8 13 0x4751113ac11a607d41a74b53d852c74ed20ad360888c34494f6ed21a444b12964ad356a5c21a669da4699c43ab52a04ec94ed338d53fa550616a1d5da66aa42d63a2845ac74286329d09150a360a25298a3a84a340b22ad553b3576b040e3119285ac451b8e9512a5352363dd0dda444ed1448d20288ad61aad1354888d1fd4a0ff4303899c7f76cd51950911434504a18dbb552d53ba4c33412eb5429b495889821da91255aa22252a5c9556819daa6115a50c338ff356a982ed41854a542c505868a58e83aad62285084a360a23b3534c8d5a87126a8d76b044464a28688ad63a08d9ac244066a88ad61a2349aa867176ab452a6a295350fe69983253088d8489a92150686932424d6028d5a92b46d431821c5433576b54eeab)))
(br 97
(k 8 12 0x2230d2225bc14416223b4445395493b055bbfc28d6a7693a8f16a7696e11d86bfe223b4711da2d4e24453b5b47a5c8da224a4d324b3547434e3b115a81372f3a92aa324a46d259a86d256a28f125368a31b4eab776cc44955682854c143ba231d428988ed1371d7f9dc768a92a2909de3a7f51833a6c829dd6e25488bb4a89a69093b1d0eda8a1223a6d69a42136f14ec951ea503b88d47cd42ac9d47b4c1a66d478b73ba963a47447a3a8d08f9588f87a560a43c9aa9c3a94a4d56a4c52516509125a796a33cd4da8f10e82a3695828c9328637357f90529e55946752941d66ab5479dddac1)
(br 105
(k 7 12 0x21a274a782adc23a88a356a2c43fcee2d51e2226d53aac53a3a92add5b311112de0a44492adc29e3a8d25e5387f92ac55a970ad8884794eb58e846aac4ea9e0ac108f568972dc9b2ba2987b3e96a8f15678902a78e84d95285304b7182a713d608b5548c14aa3e0aa50409fc408da8f4d87f23a3fa6cb72128f5288f2843b82035d474dab547aad82d5)
(br 91
(k 8 11 0x4788f3b91a29d3b0503a9cd1e559062ac8ea5646d46415d72f2aa5560a8e8ab33bfc4a5054e92920a937588955c3ceeed23a495da28c9b828ab4942acdaed1464d8a755cbc92c3e6220a4a5da3b6be8f1258887d13b258285193a7726ddb2f0a7103258283bd05291564a53b2576c3dd6cd14623d3626c84941445daab5283aa52ed28c1db0f3b8ed47aad8207d889da2b6132f0fa4a5db0f0cd308793e87926a36b05da84a3dd6d5)
(k 8 12 0x43c7f0b13fab44d4ea2b4ba8892576a3c474ba2366a2d4a78885aa3dda7b02066a76c3e4a5682b54e7f14e2d55a8f88bac4d95243cee42480ad450bb4fe505094051e4245a9db0f0b1ca5da1de127f21a5a86724a9490f9a9e5da1db434652584a3dd6d51290c7115685398c8d2941c6862027729c80a3e6ab58e887ad51d21221f3d5aa360a21e6b109468b5879dc3688d26a6d5aa3daa1aca70712264a4d686770829de8609e43c4491a499d4ada19de6aff11d5a91a113554f4ad938409d46d2343a91a8921e3a95ab59aa3ddac1)))))
(br 84
(br 106
(k 7 11 0xd314a758b3a6c8f2d59e2ae2ef709b69855c44699362ad6a8bcc424cb79496a157398bbac444b555936cf7bc341fd5645d4669850a1f3d236cd25234caf9c93988c35d629c538ce57a848f15669c5c93a1e8d8b529e230d67c14295460c69b5788f43ca55588cabc256b794bddd621a9311147aac95a6d9eed)
(br 118
(k 6 11 0x4a51d55bde5686b3c61a8c4d50d3a88fa8e0a4b94a415d6b7136ad01fc975bb0caab3c8f958a8c9d1b3dc7bb3e1b11)
(k 8 12 0xff15a2ac34e56cf88c0495a2e4ad6e1ef0167880a8cf32027b9e71111180b4c3de02cf5a8b73cd2b45c5b895bdde7011fe798479e6cf908f333cd395c454b1d0ab7b87596b3522f3179b342b6021a6b513951b0c5bbde5233c51a2e619d4568f733e36b58e8759571719e42a9c9199e2a32728d1b3dd2ac3078c9d1b23af7618ab28c43a6ca71d68f698f767ad6230d28225aa311186c6d8627a86c6c4ea5625ec329e1b110f6404f14451ab7698cd19a4e656b713a66bcc9683da0cb74e99a4ac3d96e95a75a7114b8b746cf109d4ad6e4b5470107b46c9b4ec442dc13b1b95a3e827891711f2b88b4d4a46c5061e4ad1e43d4eb70af8894659d0f4789d4ad0d5bb4dd64342754266cac95a1a8513a4f5018b87d23e561a675d9c4d9d61a23c759370d66c4430ca74e955668eb19b1b95bcd9f05)))
(br 74
(br 134
(k 8 13 0x4688d9193523456c2c9b75b543ae6a4c4eb8890f2bc7b21e89056c2d1e26d5eeb6aaac1ec96895a764e973de221ee362363b505938974da4488c0546c31058d878c14b192878a34759564952eb1568ab21237a6c559094d9ec98a02559094da241fc6f4d84d6128f5589ac255eeb6ab4c759056989abacd395905256ed8d8f71d626def0123c4da36405d67b0932ac82a6c25a974d9ec8f93a3612e7b24e3fa3c9b75cae2208375abc8b9daab1ee57a5676a6c80b4daa35469ac4499564dc445aa226ac044dbb55acf)
(k 8 14 0x3cc33c494b567bce22cd1d6558932ac1b64a9b679fe0a39d5d69b0da5288f75aac919821a646d75d6af84860abc91982d333e02d522216a9302356a8f49c158224a9b3041068d26e0aeb6a92520b1120a6aabc2764e7b9d63ad2757bcc809253544ec4449c8d5ab060a24a5abacf72bde69324a25cad355da9b678d5096c159f2512d4c6222230567ad425d1e24a56bdd9e11e67bddaaed5585599ed504b4f152c951e1362ba6b57b3daa60c15a640423e3660888cb4c111e9d4b88f11ec169c1447bb5872b0c1829da34c8488f829daab6a83dd56ed3c43049724e8ca3dd622297266c1619563541d526c1579a705958579462355622292956cf76bdc758355ee75a3d5614657b55a7093c55a0974e99f1127a2be66c10cf28cf72bd5633c37a8c4859eaf69b56023dd090f73ae2225e12cd30c668eb6aabde717))
(br 134
(br 59
(br 103
(k 7 11 0x46cd49b3b43f9093b51ad51350fe42b0c6690a9b82c6c274ea5a8ab26d0a0ed236a244616ab222768ed95a6d5a216ab2569b6abdc143058d9012a2ed569352ac2d49d3da5ca71da9b8884e6169aaaca710a9b6abac829058d83ac141d55653ad6223dc4d6870112eb14455a2141d56b392849aa34809432870f42a9c84a6daad3)
(k 8 13 0x93a1e9b03ad2d1b4487fb54f6a3037c144b60a4a612d5a785393b0587bac23dee49429d0a5ac4458ab52e0b787c145a94f1175901036c24ed93a368788923d0f7bcc42b51e29d111daa18f9434d61eeb6aaac3dc7f089236789eceaa30f788a5dda14b88a5cf746c3ddfe1d51d404f6a35ab0c3ae2214eeb5b88da9cb120a1d7059290553add3a20b1b2528287b8ea8c3d94e28d861d53123eeb55c456a14e5ac443aa22b71174ba529a82d50945e0335a1a361564bc5cb588a3491878a1478c952eb15690129cab1568511e23cb7afa1e56447c45ee7fcc48b9ff230489bd362931710b4092305518b745c87c154e1434f222ad26b0f55badaad3))
(k 7 13 0x9e7588b4d1e2730151ad4cd0ab1ee4ac9b82add9a44495b0d6a970ed5196f232228796e1014ae228f5a88b96a8f22282add9aeb1da1db2b7b8ed2a29acadd64ac26e0a858d80ead34ac974794eb512b5a92e4ad264db3622cf0418ea80b4d4628c51936af14e4db4e4622f3926c829398ba9c4960a84895c154eb727a4e6564ad394dabdd634c4ad0169a9c9aa4c578f6539a6808af95a6d9ed5))
(k 7 14 0x8f475e680ad4445ee3acaf79b343dc67c05a6142cf0f6f33ad5e23af73cd0151b5449c2d4cd67c4499a4e16a8f57b0556112cd08f9c9198eb05461fc66a3c1275aa3c7d336226a982cf1aa46abdd614aa314ec11463ad4ed569c142229729caf7591d51911092bde3a1ee8f95b0556ed)))))))
(br 134
(br 83
(br 106
(br 105
(k 8 14 0xbb12f959058f87bcae2e9712b82a2e3de3a2241b49741977190a38fa6c545ee90cae773f0a34f62e28c4b9372180c8c8792b829234ed2b80b3c4ec95c5dee57d1743c88a3290cae0aeb1239092121e1e19eb128c55a570f2231b14ba7c5c5894636c8dfa22e95a1f4f828a59374312e36a628ecadee093948812ae2ef70932de562452187c15d67722221eeb90898cbc9b2a225e4224c9da5eb798cac8fa568bbadeea9)
(k 8 11 0x24d0a12244d0c833f88310a897b848a241365bbde573133ce61ec8951c6c87a5a20a81578fd1fecdb184c4ba27d9afd27f05a1844846d651198bf4a191144c16361024f9accd14f1fe524fe8cced02a391aec5e8bb408469dc91a6c2ec5da7e471990848cda9b2b44fc656207b918814182ee328151cec5899a519449190651af5fe27f2b2572126e95a872d27e96c5c2de5657cafa985b081298ef21a1c3c27d2b10a54a57534994613725a1c6e0a22e55a0c95a4c40a8c8789395adc5e92b40887a56735bd0deeeb))
(br 117
(br 86
(k 6 13 0x14ba1a364f9e42e99e34c932dd1722e8d8cd34e3eab33cee2dc8d45ccf54820cd2cd4fc445599e5493eed26a4fac43c9ee1e5e29aa4a1ef013c4b142946bd)
(k 8 14 0x1da810cd9a8b5768d31a649aa49f8286785d618f149834de241a34ee27224e56d340c1412b39d7e1e1370f789212c44dbc506bd42c6c4e8795a94316a27d3a46cae0a2a4416324da7d9a27c58d064fc5c233434fc7c3364a1531b4e4548f22fa349d3360a5acad1e0c3091d0d2b9f8ab8fb4d1a77105678ba3dc2fc151aa912b698bb5aa050b1118630d522d50224b015ea8c3c4d6216524049f0f32b8890f4adda2870f11b4693b2b11a77129484812b6a19de1e1dc37aa4175529d95b4e0a1269f2c43b8b1244494a22ea4c4ae224ae4b034fc159a4854d4952356c20a734489d215374320626ce678a7c10539c3e8681a470107b818669ee828f30f57c9f39cad7ab7))
(br 105
(k 8 14 0x81a56224819b56f350a7a76a95bc144158620a8f46835cd495c4436c75055ba74888888cf8d9dd1a15953cd643a342ac9acee56b10809e48da465661e87222f74692b50c0df1936a442599e83589dc48a0245c870d624562439b6461c52e4059e817e8b71029710f8db3e0a850cf8ea0a0da40c04bb8888d2051e51ad424cb77ba021747badc819ee2eaae221039a95923b013c511429035a9e494a22f71294edeea9468851e25192e19e7b9e24b429dd62ad)
(br 129
(k 8 12 0x10b294147fa8c24a6d5884490acd28d7a9b22210ab116a2329142c44da21442ac6620ada19fc468f33120a890f14067e0bb0144a147e8f156a5d7aab06d4893a1fa8d3b4bd2a8789429d13abd928b712e8d146bd2760a3f45ea0a222a926c46d7a82d6e3a4a4ab2f5059596436a0a9142b0c15a42aacf2334a32160a28cad76842946b5409052a31126a4291b9791b2150efd1da2e3011466a94a222134310f352a65ead46aec5a99a4e880cbd1b4ad1e157432348daa50a17a58c946693aad883a7cd41dcd63d95680906857e854cbc87222cd1435a90a4465e10b116688558aad5acf)
(k 8 12 0x448894284d4855897b31668429cd9e41409b57a0cad3daf5471b1514690a2355a097976868d7e846bf42a4814294705105a195a51bb6363f42d48588884a1f0116af10b543aa55a26a20d0a6b10a877ea3646bb21e7b844553058d91b02e90ebb9abf43dd6e16ea98dc151a0895bc153a3c4f721e7b8509748933e363bc148d9ee46cf7888425768d9ee8d236b13b9192529ac3d2b2127ba5c8b90f2333d02fd42882c3c4649b09758cae1e7bbf41fd1e19f053dcf142c6c8d8f19192380a8d7ac3)))))
(br 77
(br 97
(br 126
(k 7 11 0x2c441a5617695d9467a33114d50285097959114d50258a540cec72ec6792e19cdab121e6a2051106769cbd593c4871a648bdd0a4aa347b9462749128e6a0a29d92848a5c4652d4b84b63e9780a8d2a5448c95c8310f91bc50abd)
(k 8 13 0x25cc71214060ad310595c3c0b13c53b05ad8bd98c0c4e96a58831d3acf8285ebc40eecf5ebdcadab249a3e0bd90d6493448931775967c150b1b20a31c8714f47d8f054e840e02875a85acacc712d95a5c48c0d2a18e9d0dab54789534c4392b0308746bc48d99ef70c79591b0542c4418f4d49539488989e2c744881a36772728daa440d1b3ba84f622447cff289ed3a2143d9d41edda348891fe4e5da7b3aaa56a12e812ec82c04754a850eea1dc7fa69d52523e47c7f288de7b12a9c86f0811a60295928ff3dd1f2127bd0d0a975ea8c63822546751b5da2c49587b519ee2064692e7b82b1d3ab7))
(br 118
(k 8 15 0xf2751e2954144f90527e9f030286a39d6370575b3c24af7638af31ccf8d89f1d5d611149662c781a3c23e4b8910a27549646c75ea8c50cea098d0ceaf74141131f3aa8e1625c1e4eb318188192575850e4aeb7b815672eb82a457ab71e228e1624e7bc2c518bb2fc6c1447fa9e979e58e07fd0cf2c72ecbf0398851c2c92858aecab2de57034b84f90e40c3abc52a1e2611d546c712a4bc954689558aee4612a8d2c42889578af5d611175bdd9ead07f8a34896309918b72ec2aa8c5d9e4af26295bde1628c3dd3e8faac244da3dabc589221b662bb1ee5db3e3623ea32c453c5dbfea32715f1b14703f95e4fa4686bb33e468da3f0926e8f88d98cb733e8612ecf95bddd625c51d2b3cbac147512c6461d52975aec50d47254b175aae06d5)
(br 90
(k 8 11 0x1112068d9d68288d87b4c60623d1f759d622ab03ad9aad27cea1ff112b51abb0ea8281ecea778883b9521dd5b1d2030527e1d6753b8f70ea8754c45560ff46cf27b92aad08f1ed5d1ee24f5b7fdacef1146b4c809ee8d9112229f758aba563d83f1ee033f19a27cf2eb81824e5691bad5e0ff27f0343aa449893959dc3360698879918889e5d69f5d88f27e870f63790ea90f7036c050eff989291d64623eadbfd033d905272ff759dda6d5)
(br 132
(br 106
(k 8 12 0x468a220463146029113e27cdeff0af669354f858aad225dc6c25d5a5d9230df1f0cf91c044b90e47cdeffa991b09749e8637bfca799e7f8a32c63f233bb4c8f85e902a30228bb3aca52240a542dccf50e8e4f977210bb3a99e5e83aa56aab19188548d1f29abb7fbac242ab3f93f3ad3e123699793f3ac69c8e6e4d5234be9e48c246d32ae9e0a3699797c4b96e9791947686ff1435b9435da7c8a1029727c488eba1adc4be6a4752f7f92f91b4ca703)
(k 8 12 0x334ad05696f43819d72926a091b4dfb354a91b16f0366a043dc91948ff48d039a8245019a9018ec0e5e5b92f474eb8d8bb12a10e4ac8c879771b9ab4dfa8d0d37e86d2355a2b64a206cd1fe69ab4ea34c4b9d61b4759d5a6ad4aac423424546518d828a4e2552ea307b4a91a3aab44491a4087318430a02974abf40eeff488c240a02856985ba148d898bfcb723335a1ab45b91d28c96060a2a32068d9fe5c4a32c646ad123809467baddd6bd))
(br 55
(k 7 10 0x1ec4b9465787b9dd9f0b10566895abccf2162466e2be57056a8af2dc80a8d7aeb146568790eb3ac15aabb0cf28cea33e0a588cf2c55a256f7415aa2c4829219592b80b552a47d0f1632b12fa59219d96b95bdc28e46254918b2a38fa570112a4ec157ad3)
(k 8 13 0x10a51a5413f42c850258b34404f13a8bb33c4ab4d62ad0cf90a6246d0348c21f3133eb240646d37e91b3dceb1eed340c4a963235680ff0191b4caf51af407981929207117b923206919d711789d44fac55a0dab119e55875aaccf42882adcab0eb2ec8382b3caa8166840cf73ad032912d859d633ceb7ba06256759d5e31119e3d947050d33c55ab14a85da4f0b34c678cf4fdd68d93e4450b2431b4ac146789175840b3e1633caf959a6f70913a87ba453e334f71e4da1029727d761ec3dc8c23cf66d69c0daa103ac92c7ea03230e23aadc4b9d63ad9e811ee5889ac0ea2206f780848902a33341230b5b902f7b494428f313accf8590191cb41c5222032d4a875c850142c157a53))))))
(br 71
(br 117
(br 149
(k 7 13 0x2a5ee8316a54a4c49905206d592849bdddab716a768acb551116b350f24460aed8186ac5d250814bbb50624a7695a7f214888f176a748889d24e66a06255e2559a95f3c51ab516a444952a2f776aa526cf20a2dc4a5054aa4e4a20a935ab4c415424453a5892113a2a8ed3f90569c94588a8c9c47c82970a8a0d627f4ec452ac3)
(k 8 13 0x58a0ac348c6c1de0a3c5da80c9407fa0546b59485bb34b530e0a1eeab2bcb176ce458ab42b52242c57bfcad4988babd064e485d5c2a556913fd462125a8b176aae061564a52640bdc8496aff69b54575397688496a0ea48ce5dad551827b63889aa56a0d9e2368123415a9eaad6b111469296a4ee12d5698813b51b4942552280c45871f03dc459e5b8af34ca36a8810ee66c141dda65795ad50b782867ab62234caf6a9f45696e42d5640d0f6a94e4a2348123e2dd3587851c651f7fb561225219aab27e6a2ac55a7e227508fc055a88a344066a0a369ce50182866aaca34049f88a0428d027f8ab87842cea55c455a222ab4fb556a3dc3ca12ab2164961eaf12746e0a414f74fb3dda146b524e8790f9e9112450f8ca54828cf8d876a0b277f9118f9dd8743))
(br 97
(k 8 13 0xbd28d12a691767c9c9a8a6c14fd8fb1c4158e2628517a58a62957ec3c358939ac938feaba18639ec2f69aab8784abf5050809ee9b4b11220295414f75b111829fa49488a2602ab8fb4c495113586b0fe33aae63031194e98e4988ca74953fa3e12b3d466621058ecf412a9d3ac659e20abd20a415a6ab20a245daa344c6c8d9a631d3a0953da743f93a5892b0f0f12c57a2d47f4ac6cd31054eb1e9a06b9aa1442aacb12d41fe3669a56620852f60a2c44e962f13fc6c82962254b14e88520a58a74cf03088c0d055a84ac153ad31422731b223272a2508b12864a88c0d3ac76790f2225eb4c9d17a5ac8421e8199c5ea750ab10bd969a648488b1d3b052227e8b118c93a0711162fd4e847e6afd69a552f2b)
(br 105
(k 8 13 0x1d42d8f62de16bd08925685a5d6f050f6404489033948495cc616d50809e2ad8e86f256cf07badcab33e4ead888771272574f3b9bc4b893cad9e9582825d572721633e4e87a5443d014ad2b0515a33e5633c4b861a7aaceef712e2b4a167c0daa4c50112eb7276224cf9b903a790112eab2be56532022429733e566f5ec9440887a02fd26aad468ff46ca30971ed2252cb8cee02ad2ad7a15a3d93781d6c4dc7fd355a47cf74b1462dc7b56cec8f91f4edee81aadab09101829016a8ab3fe220ff559d488a34d5a6828ab455c443b8f795b56624742ae226ac047bab457d1d819ee9391d0d580cd482a051155cad9eb5)
(k 8 13 0x3c4fd41433e0a2f5fa531ee414f7678b13f4f1414c31710233d625ec2449a22235e228693b3e0ab51e2448f1988b525478c140f149c9e56f767bb40eaed63a8c298d514e2e50d6a46c41bddda3dc3dabc415da3b512c749876af4a7aac5a9da548ed63a25470b0ed988448ed49d6c928b12f61228ddb31638ed2d4589da4456b315589093a7b1db1b10a4e89d3e87f15a6a92aa9078a230593a75da23a5f50d350ff5f0b74f078a631b494d5444b7275acac95a9e8481d525355ee4aa0b2b7686695b6325c6a87f3c9278d925355ef2b5aaad9f03))))
(br 143
(br 65
(br 97
(k 6 10 0x44c144e9a6759271773f34e0a7b9058d85d8a8aa5d68da5482a74f7111763699e4b8bd2c43ba7a7b9232569733d634346d0a4f4509025e91b88a54f6fd18e415522152eb7)
(k 8 13 0x1093b476a244fddb0b1173b54622478ab5091e2449396abb636ab09588889246cd51833d2a811174252a8d0674264667ac5fa1d44aa346786742646789feb1568a325490a0b2545c102a31feb191c25aabb15a58858a54a96a83f5aa4055a95678810a6a548ba12857e93b2134356ac44268692925425fabd0b120a7b92858a76fd102f78b840cee12d54b858902a6cec5891740c2c8924a9d83f6174f27f3b3fdaa7b5189709756c940bd2c58f3ba6c256ed3076878a753ecf2ecab8884268692af4668ed4bb3c46962bb22e3c4b1308f1245daab5688ba12d327c2556254aec51e12244a976aadaa040c6612d522e2b4cd24abd354c2272f127254b55daab07b1bc8ba05aa425255eb4d46eb))
(br 59
(br 97
(k 7 10 0x2a45aa5c7b9058da141551a25c9114240a22bb4a82c52e910d336aed0afd142b71394750112eab10548a3a536027ba58ed414898d9011db0912a809765ebf6462d43aca4808bb5ac449c9254893580af4445394953548bb5d6a3)
(br 105
(k 8 13 0x2c44153a2c50a23480af44acce5dac5fa12a8d0f6bd256a1ac55a22f2b3ac358965dd0c4f5394852545d422555a7b6aa5c4d49aab4d58b84955a4d5aa970564bad526a7fab686565098da54c22b4d52b69f9d7112556aab20a928ab84adc212d53d85e9ab2329648c80d6daa7b1fa2f4d59cc2e9e56492c154d092c1511a592555882c96169720a6aa264e29685d3484c8dfe16b354448ba1226a91c064abd0ea204ad9bd2256b55d6a3)
(k 8 12 0x25c2d4ed8d8d52125a9daad758424ed67c6c6abace6ab06ac6d2233d27958fd354ad1e3170f188ad5092226abae862ac42636cf1aaeb398f10f146962ad14f4251a19d0958bf454612425fa255d6d591aecb194d93905102b5424ed448ed2867ed3cb1a9e7fa4f4d2c6a789fbb64e7fa5c40490c164a8b84fd76813fd6a13988c9cf176a261631c6a8fd354f6bb9185ac4420632d51aa354814464a2f4d58489aa22815a9113c5730eb4376aadd6a3)))
(k 8 14 0x27c22448a1c33daa9f8d82d50916b2b3adaa9f11a439094bab6860b17e8b1568976aa5419dfa3f52d15144a33096aa7e46bb1091aa56ad4ed8d829b115aaec6a95a3c56a849db1ba1aac4fe3218e9756876b1d120f176c6476ab45b98e424ed4fa26361aa1fa9f489febb9192916b112c446612d575a8c2b4b115ad54a89d5b91716e67c244aad55614f4251a255622574529f254257afd17ab720245e562c57ad511a42562202d5212b14a8809e275c5ca29ab0916280c957aad4b91918f4f17aad202789ff2309c8f18ea034f5e8d52c4a890192af55a970816aa24205aa4f44bab57aeb51b4c34d5613a50a1c3d99eab7e83da756e4f49dc652327a8c8feeb0b54096e444ed63a2546c3)))
(br 149
(br 65
(br 97
(k 6 9 0x1265d87f449d705046c155242833e0ac74e8eb24e3ae7e8dc14638a95d92e7b4ac4412e3fd767b4a84297c255766d1a64ea5d62fd0fd588a925e0ab7)
(k 8 14 0x7175b3c4aaec7b962ad25212abb58bf419c97758cd3ad5e255760deaf1029720a9369b543dd0569adc2545d9a613acf75c162234cf13dd5a0a7ac52ed308126a8d4a94f2bc57a5d62bb7e89aa5caf0f74bb4c7baac33c7eabd2a25d624460abb6ac5c7b905578cd41482b1c9a9114164ecf8188920a81cfccf5591115640b3466bf43aab48295a45d29253237eac425ccf81b55762dc4996e8920a6a878a0a8527e56529a7ab40ba951b69ed5589014152120ab15e8c7242bd5ba5c2c4f756858a5caf6ab3da60f14166a9d27c2766a9715a6aaec6aabc2bd7a3546aa5526d375c9463893c0c4ebad9e13e4bbacc72ac5451b31d2a31c33a369558aed5a2ac46d2a2329758aedaa2367baac829ee58c0d6eed))
(br 97
(k 6 9 0x2c5e2828acc159eab1054692a12aa925d6a11a58a5c46aad0b1102acbe6a5e81b49797aad0a12e8d15619c69aed2e855885d9ed2afd08d41552206415d6ed21542b7)
(br 85
(k 8 13 0x2b4954b9129f1aa7320a356b233e6b030cf6a8f156a4c2c4f126a49b569ed310a3990b20b273f5764b83567e67a5c43ccfac90f33e6a956994c6792e1fa9f43ccf5d8cf1fc970444d582b3ec6bb31844a144bb54e63343c576ad49878d3c4a90f428f76acc4970f7568f76ab3da7170f133d1a408829e2bb19a67a7f03236819a685888819a649c742068d34e03353fc789fe33e0669c455a2228d206970ad4492e0ced34d59e936aad4234955da060955dd0c9316267c0d5a5b8f716267c0daaed)
(k 8 12 0x33607253b413b0392844adddac716a49446bb4b5568a91da1c48da7a5cb1a42b56ab3c40daa40c5910c81cd53e16aa926aad16a3b5522a482d54989317a6689382c94ed5bbac1634f7e833e2e4064abd14f92ac55a204b14fca79bc8b8b1a79d6cf6a8254f767962ad058c169e2a47b95a54a06b567b55261d649c956ed320a0757696a4aaa44bac48292a4159a334955aa7e2212a9f12f2562e8d12e25d0a4a5174aac5fa25c93a9e444ed75a34788b53b476bc52a16a7566a4c3b44abc52e25526b156867a34b512a66ab4b122e819da2343367e9798d6a45ced58a5c75903a791916588a42a8c9c821cd2319a9096303368a78cd4167e33e6b038ea7daabb))))
(br 117
(k 7 11 0x4248297ac319a589174243bc957aa30a1a54cf76867a55621fc4aabc92a12a35eab43fd4615527cfc849da7f22ecf558ab156519233f16245ced425227f105549466f162abb3c76a12ff5d856c949fa36ed11b27977092369cc5d5ed5)
(k 8 13 0x5d9dc2ed2b1907fac57685216334ed8da06b70ab8d91b5d83fd2abb69b54769ee858ab81866a4c6a91b76a54b15d8932dcf716e5dac5a6ad156162bb2adfa3356e0ed8cc6c8daec4655ed36a90311b6a962bb34d5a0ed5d86ac24ed55c0c45d093b5565d869cf5871b0d58b89ca06254b15db55db0b9f9b48195e6387fa7cd5212bd092af53ec7519863f4a30b148ab4d516228cd5289fc4293f2a5aa2ae93162915697c8b93d465aa56abc849096abfd77230c72dc84b554635457af4579471717a6ac25a645ced1058ba1276c6c849db03558811568bc45051fa828fd84a3456505819058b8a3849fed55d882c6cb761a241da6a95a2b6af235d80d5204b17ea5577176992534c508b1354ad4aaee16cf)))))))
(br 94
(br 83
(k 8 13 0x4285ba62650ba5686d929faa51254d55a7ea5ca7931878879f8b74945bcbe12495ee85559470310f257033f895a5c45d0f0f13b033ddfa0fa971fa2766a2764b2351b0c52e4252d3a4be1209e67c844b93a6b8187b25d4645d2b578449032504dd64b75589b0e6b79286f6ad3425d564da9447d37237bbcc5196e0858f9311ac1746587d0d6f21081216468fa8e6a07da1cac21f435b9e72182851a6c41509266f7428851fd034eade4aeb)
(br 77
(br 97
(k 7 10 0xd309d52c0c2431f20a90cada60ce8f819eef3090cbc9ac8c96a6b1fa688f50c3ac849ac8c31e6b1f9c88ec9ca9c8c52a9f03123a992363c7e4aa324e54cc791a1e2548121e06051d4cfe67c8c63c3e862565618f354ac8f123a9897295239aa8e3efd)
(br 132
(k 8 12 0x25f1d2472d0fda5a423cd0397cd4699e681a3c859d6355a63acd3255e649c57c8d0b5192581cc48ea5a48475a072f9a85ba0451929032dc42bccfd4942467fd4da6d5092c0d4aa3988d31eef324b0347cdc4295a5b9fa2dc7b9464a34caf6a8eb28caf27c879d75310b4b90b3f216c7125638f75bc0ca634c57bcc96a82294d67bab47f8eb57a8c8588535881c95eeb730d0c2955a8e84fd470b34dfa2430b3ac90b4e4a1214b9470b0a3a9b4dab1f)
(k 8 16 0x20ab735447dd63544fd6f0593905355eef326a8289faa72720b2b26a82c7de61ef2b1ef1f6ab4c3dcd379a4685a0648c9f9eef30f779946d31a703a7a563ccd340ceb4ac3dde65b9474f2c90b48c28e7ef334c69c0c7998e6795e6996f2b1e691a1634e074f3590b40c87a1631c9090ed381d3e6216f030a38586b28cb775cb4819e651a0b3f0b775a06f71d64ad21858f779abc3de563dc90ab27f81a1e43e46d3a192d0eb28de73f13f79bdc9f98e27e90bcca31c8950f6a391b4e3e3cc75c3c43e9e18f0f9aaa653c35a3a75d0e7f23075cb6a628d0f31ceb53e430b1ee3ccf734ceb15e699d73719e5784bb3cafa7d0cd643cf30ead347cac48cce7b8f75b93110f350d643c8da7032984fc9d33e4e7594f47c95b3dee4ad5ef327ea9a4623e1e0ea8f959210953d8ad51cfc25c674a947538fb4cdf25)))
(br 71
(k 8 12 0xd6a50fa47d2f0b08ba954619d098795e7baac8b8b7848cf819ee45c85c258e45c7bcad5e0a584906c72bc2be16a33e8cf0829ef4f13b2795b1cdef30ab87a064752140e6e13555c3d0b40ca7a7625d5657cae4a224cf2068f9ec519254863e48503a7c2c4a9022b4ba3dc4bc156f2b3e92113aa59ac63a6223aad6792547c939ad2f2b37b4c7ea4a9e869a07258c8c7255059581752b3b1194aa0b5b125828698ff253f52b2b4b831cbd0544893927639545452d0a29d959fc35a561fd2afd52882b4c92a0a1e293cad03529fc3f54a1e6d3828d34aa5d5612aab0fd288fd9d8fd55a9546c3)
(br 143
(k 8 13 0x42c92bade613a953d96ed3127135a79054d64f5b698ff58c7d12f0912d3e97584d6e160de9aa472575a8c1fa973d892d2c154d399d6c9692d9abad46c31e67592e25da61cc52a8c7bbcc9abac415e66aa4a1d68551849d2e75bcc7f9d6a34ab4cc23cc3ad024cd4a3f4574cd2aa361aac25dd625d0b22e92a12c751856a8c5ba4e28e7e0852256e617bbcd561273acdef326a50e4a474d52b291c946aa4b4d7bab422a164ad3ab70acbcd2e2156e14f2b64a7f882a4a892156e9722aac14b3798f4f27e9ac9cf6494308de95216850b7859f52e26a2b6472575a8da61a6ab274f31253b98e24ea53ad2a31c75a327f4ea8d866b1861d6ab34d5a6a89398697242eb20ad3798d313f799a7055b855bcc9fc2c48676206162dc9fa4f5b09e37cecf6d326a0724ecded392bad4683)
(k 7 11 0x3cc51c0c33d3e27d46618ff45da6146b781cec22e6727a92c2606ab20a1095ba95470b20a90892abd5a42469c9546eb12763882addd619ef30d6ad1eed52dda61a6f36183599cf709598b4d561a6f335469adc69c5c7985292eb7928976ac849a8d3928c37e89d4fcd3119999fa92abde613379abc25d5ed36aa546989d34c699d62ae873f0faaf79879abcd36ac15072b)))))
(br 106
(br 129
(k 8 11 0x52956bb11945d095588ba4a8715a5597d773f0a38b8ab28e127f27c2859e2dc56b3c5ba7cc2102d32dc9f12acf3e8a527c558ab699ac8ea8449867a5da65b88eb3d767d06333d764d4608933cd0ca1a355633cab69ad4ef2b1822547b9b44ad1936b043688d60ad5560ab95a9e9711d135959b56ac1698d323a42d5a612167d079559a6b512e15ad3308d33e8f707ba426d55b4d6b2b67a3c6995a34cda15640c952323290a3447925a1ab44394627d2f3591e4fe871d8489791e8d0a5428f23ac74474f29f1ee4bd439f8a1a5e875d88f699b56a9b)
(br 79
(k 7 12 0x2329e87e91a894653d9a88d90882a7b1706d46c854e26ca713653d34cf2ba255fa53c5c4693721918a1c9c29a7931ccc2434f87943939dc7e91aa72622568619e3e9b95aec24f1f4b8939372b7b88d5644b92b47e4f35559191ee90a34fd24293867a632795a6d5e0c143c5d2106d90a6c466668ba7e4649b90c7d76f3)
(k 8 11 0x6d1f4fd23506af28c47d2e27691c7d4627e9199f3b20a48def2b53b4c474fd5191f29442e3aa33b8469fa9ea943f63ea3418d32c684a949ec8ca78a38f94f2bc87a1cfd4ebb19e578cf2be1649d0f6985299eab246bb34e6e10b30aac999094cd063baeca697651823cda6155b4e3e23ed30bb29a91b4d1b094d85195e28d4a12e30a3c7bc7de6ab0a53f99e48d5e545090da771fa9094553612838faec5d8812b4bb106a326690aae3ed38b849d2ef326c4d8aea0c9b79abc3cd334b8fd7b86d234fd57aac4b8fd33d0624f171f4ee18c3ea34fd57936bb1764b861125369dc12f3330a3d5623e6f4d8558de6d22e85a4697106cf57b4e5695)))
(br 130
(br 99
(k 7 11 0x2671949cd65dbcc495469699e24d830b2169b09b28e162dda64444eb0429a9d3d88f5292d11ea5069d2e9e8c9193da75833361c7c67a220fa6188f2bda6cf7984fbccd330d82182931265bbcc1ac8f608c15bb4c0ba8f0bab74b8348ea8f0ba3aa0d82c34e96324ac10e69b2ec1534f498938fa9d47bcc799825b93619c8eb045bcb493a729d47b0d4b2b)
(br 84
(k 8 10 0x2250b3aca50f74b63ec3286d314d8f8973ae564ac95bad4e4ec90bac9c9d6a693a52cad86b72864fca52263e23eff9591f10fa690f4e96f2b61816b3f9393f536671f4ada64bd2708d2768614e7b2dcfa0bad347cadd7111338ca4e0d3468d34eccd278f88ea6c5b94f3b8b54dc7e7e30c5aa3ca719f3719e4ee9b1f90847d3a973ac7595e7bb3c53e9a14e8d0ba9d4b8a71645395e5b9f449a3dd629c9b1268f67b4e56f3)
(k 8 14 0x51aec51b4c50dd65d8eb6189733ceb69852c7c8fb4c1a74d8fb0d4625ceb33cd31869b19f371a60419369769d358634d9f1f79821f4361a3c699764ed4b0babb0d3a588d175767761c7d8223f113045184ba751e23f3b23ebb60b0c2ed830b08d60b4e2e0c649bac25c5664eeb4eb0c17556564937599ed316a2acae8eb3fe5a7b5d8878bb7fcb49d09749e5a0ba970fe93bad3a8f61c4411e4da752e275d61264dbdd9e1f55e47c5591f61a5c1f55e47bac1f55ecf69bcc7588d579a622e9323499a95762667707f468754ea0c34d3a5289724e8fa667346a3d86c195a5416aab23ea36082e8fb3304a94b253ba8c8ba6653847e665d4a88fccd1ac15d823d6b4314387a9c29e87210fa478a7254b52748d6084ea9d6f2b7592727e2ee6693c7c9b94e14ec10fa46aee3f2114e1f453a341747d3191ab567cade69f)))
(br 126
(br 82
(k 8 14 0x1471f6184259e4b946f30ee4d843c8cf353aed3f350a92557612e041c7e9ac15d95679a55872b0f3558a6a54a703dd2d2e7b88f51c7c548c125c7f4acad86255091425664a4bc286c62858295959dc21e7a1531f518329e250cd50926aacc7d2a8310e21d02a75dc5c84a2e4253645e56136cf08fa1d4709159499471785892a4c92a128590b1ee2e495173de568f7989b47c4d847c3e7a1dc9b06da6ac61453a8f9791f43c47c5cf34acad86c7106678c15d847aac27d82bb998f32ac830ada168723a85bcd8e20d0b679568f18e55a6e4a0f6679568f8b88f0a2c765e43c50a632f4d8b19832f0da9d2551f2b618c32acbb1b49f86d6093a6b1563cc9d43c79d3d8616d43679e423c9ad0cda678c15da1d4f03)
(br 136
(k 7 11 0x5398667c0c182bb46c5c548679f4c319eaaa9e06246c36399434e2e34d4e0d64d9e4650ca5d61881a9d5a296f3206a708729e6b5d9a71715226247d2c53e632f81b0d1b352066385d9e64fd561a63cd2cab67c0d4e4accf19ed30a746aec67a4eab8ba142ecfa3ccab11f46aee2e18e21e069b07b63899d162f1f09b2ad4d29a9d3d82ea751e60cad8695)
(k 8 13 0x10e9711769cfc539872310f4d91740d4e8fb3c84a2e6188f18669c7d2e47e7e0ca50aecd330e4630c47c5c61c7d9e9512f8f89f2570347d4e48e122064bd4b2a45d89755a56570f0698fe5d92e60a5f2b4ac7d862851f20c69976a723c1ecab53867a4cab30d1e7916717743538bb8f91e87081d3d095d98606d53d3c81699ac19ebb2bda61422bd06bb182d330e562acc310620ec660986bb156097359067bb3b4e3e33c4bb0d1e958ba34699865684d90353d2c5489b29e072f4686d27cc713e9d9289d22ec72a48112e7b8f7548a721e068d32829e7ed31eea914f09b43d2da613b46a9d9f0316e11e938b89b40b1d0b1d)))
(br 142
(br 90
(k 7 11 0x2ed2514e47bcc28e164f52b28d761ee8f176a70c646cac9b79a7c9194a618bb34d5a1470b19ed3051c7d7629c9b69cfd2b888d31a67ba9c9b79aa433c34e86ab5698206d4849e8d182cf12167b4c234c1152f7678c1619113043cd1a3ab3da72b47850aec4e9832b2a42366214656a1e7e60856a359f4311146a462b67e6088d67b4d4e08d2950af313e3694b2510e3c8d63aab4a18c34ec453703)
(k 8 13 0xcf494851d421c78bdc8d428c133e8a52c4c5a64dbdeba450b7348a33a853a1c42cbd1b350d23a8929a475559b4958cf8181365bcade6f728c4dc0cea29657bcc29c3cb3e970328e6a9f16e16e8522e5bcd4d234ca32069b3ab1c428519ee8516e67994d2042a9d76873dd1a126d328c9b3aaa451853a15e612741893c249767bcc43935518908d72b29d82242a726de6bb4f848e7e95a66519e6bb1365b85d79a22c354855b3c4959e2b4c15d8f32dcc10fe4e9828f61cac21e4a1b49d11f1161a6c4288556a22444ad3f8f32b5365ba9e060a979a4cbb1825bb0c28d762dc35a8d871f12129a8ba8e162870b08e549ed2b7986b0f197a424856f2b61a3c40d5a48d0392881c951161a6d8ea5))
(k 8 13 0x1d433cab2ddee439145596e67cd453936559b495a06116ba21c7928e6a9f176699561d66991f2b40d9e9523e34d1e4d90e12b41bcc9b4f96e20ca334c67a6ceac7131146439374347d761564db3c43aecda1d681b3c1fc9767947354f83cd2e4add609729a3e06cf1434d89b95a3ebb4a88f0f347e6a5054347e16a323ebb21612a9acc49ac7e4681a6d8ea50858bb4f84e99e8f1fd0b26e07255287595d939b4810cf2ea54939a71710b34cba4f867a3c9b4a8a70c15598669a3c9b368a723d03031361d6cf2acbb2a4619561d65d67a56572d8893925ead10b47e560a347c2c46bad3ec10eb1674ad4328dd69f358cf30cd3146978ab33d2aeb47c4426cda19f4b4f82b607310cf34d1e97c9c478ab33d2a4fbacba13633d1e6d12b26d1e9d0bb3693a9f528a71d68f14e40c81b0d1e6d40c966ab5))))))))))
(br 125
(br 86
(br 99
(br 77
(br 137
(k 8 14 0xff111929113fe1a991358f91e435fed515e7faf415e7fc35325e8ff2bca3230ff4690d424ff4957a9724a1929ac95421fc2acfe479fe6d24a998885ecd602a51234c8af5e8a15054a23caf648a7c0c64c353521a9aa2c4694a9acb41d592af9c91f2bc6497a21e6aff8d8a528ea794a5055751c8cd3ca243532145412450136a3ca0a4646e6b1f2622f4993886722d920719dd5d4f26aa515245944aba02a09b50eff6ac5452a6a2732746e1a47d4753c64932325fe3251e3fa2caf0a3ce63e578b6ce5357fc6e2a51c4c9fcaf093a64fe55c7e4af91358090d3344c97b52d0e6693519a553ad3e221ab3526a5457b0d07f1dc8715cca294691d499478991d492a8a96994a7117b83de8f250e2d5849352bd252624886d24612d58a9390ca7c8cd3e509454aac366b370751dc7f18e6a495f24e5510ea3191b3586d1e36cf)
(br 128
(k 8 12 0x1431aa5ea224254b031924953224f2309f92c0d4a6a89924e6340e967926e40d35939273fe461aa7eac71f2ae7f9354951584c8c4187f91c9eb21ff0b22a85a3e939fe6340e968722252911294ff96a1293875354971ec98b3d0649c8a8fd1774323f258488393d66461ac48d327f81a54455277f9233fcf623e91c5493be448e3e871157f95e7b6487f9d48f9237fcd4f95291542d27212a790991c7c8a9353da46af0a21f32da1bfd7aa31094668681881cc62235481c2646f7)
(br 146
(k 8 14 0x27619276c551b1e488a2a47e37599887913e8712e95849112acc9264a566d4c6794a4d66214b313b6164ed278c8ed19e7c8cd64a855128e768cd648cd3dd0731869310f798cd4f9324a58493110d4cb341ec839899af719a7bc2623430f63e4ed5e8f91ed92505115287cb24bd0a230a951e061769ec7c8f6c957a8c2559e4667621a8d90d294bd7ed64446baf798825e222949927caf0f71faca541ed2a57a8c5297af784819471678f6c90c236a3e67a942bc36b3c3699ed5868611c52a9966c8c4c94a48d3b3d884c54f910988942a5af87b2f488a649ca945bcf6f747931262794f491a6252bdd3f03)
(br 74
(k 8 12 0x2067b1aa76a5ccf0cd8690d0f6d584c8c19f1b7e89ea961229452d562a07f33e86a58cd0467807f233dc243dc35aa33d7a910af3fc9f8aa1a565da2af0d6793d192cd19e8cbb47f8993692e3dc91c6d9f0da184193e2872d7f92d46d9f0d1ee2467166c25aa2f45e91b351325ec8c132acc8cfe287350cfa1d055930a943f93e5792367bb5fb311061323d99f1b4b4439328b1ee75988a52ec9712ed52b248c91cb6cf15848419472d07551c55fe061528a1cb498c8d327f2bc8da5a50d06106991d48791b3d9b11)
(br 65
(k 7 12 0x1573515667bb4c9264d5091aedfe0db151ed1b1317ea22445aa8ad663e4546aa230967a1c4697a9d91591828a1c8a915869f224f0d455926a9153e4a1cc57a577f95ea3222445038487ecd41fe1ad507b3a9ab113b662445099184d4eda1c3491c459ef70d5ae8649d4993f95e22af912386b5484a328ab24958619184c8eb233dd2da1c459ecd)
(k 8 12 0x1415299e19b4128646fd3e4142a57e8a5669ab09103848a340d2366c4481a462c27521c3a94a4c9fc3fc0d9a4e484c8c9a88d8899252a3caf51c541da194bd9acc5fa7c8fd26acd3561224640e62871f29a96191b34509294d66257a8e2a2ed034547c86340c79a59464d5037bcc433cea5590e455454cb36224d2228485fdfe878a8cf19e9f09f8ac2421e2a21df2ff8d91b47d9a1aa6d2127ca1aff0871e636cf334354993c8f91f2ff236cf4389acc43b53598b3dee3547cb2457c459a53a1849e1a194bd7ea128aa1c88a12f70199fd921aa8a9fd323250ecd918793dc873341ecf93c8f99e9ee9f8191526a7ca2a8d2f42b91564896a2af95ebfc46857324bd3dabd4671))))))
(br 65
(br 102
(br 124
(k 6 10 0xa1a4e246889ff4396c3486a14968869d5521ff1b07f7fc8e87551923ce4f150ff18c47b245791e871feab8d889c46ba48c0e2ab7fc6c3fd5667c4e8735)
(br 136
(k 7 10 0x87aec7caf11e5888f4393f559b41e74f3792b4cdfe5351e154712a55e7b08707114662c926553150f32c68998d621fa54c7d0e2a27ec343aaa532972264b4af09eb56e24961a71a191322663266898e37715e1c50e174630aa7589d0e6a47c1d52b237e89549489913a1cd42589d8993343b5632cf)
(k 8 12 0x91bf454c550d14d9287fd0e6a25c8cb3c93a32ff03fd968633e4b2327e4790367a362267f3fc9c90ecfa1cd61a435194d62a564456766f0a0c948a3a915b2c8c48d1ba1cd5fab10a1146620ea9ed0437a6b31548919ff431622469738cd61219f430fe67c8cff0bb3190e5599e1567f3fc43b3e87358680e27b6790d55d1c4789faae4b6787b2ac8733e873519f231155894343bfe32d51aa9288f0e27b33e6a4d48ccfc3f87ba1c7557c8c4651ecf7e89a8a39dcfc3f95f231fa8ca4650e6acf19e11e57d0e7623ccf0ea23cf7439acc61a2545195f273f447a7e4c47557aa4578d58c95914447b566a26a3cc99218eb310ea3cc874154dde2ac9)))
(br 87
(br 138
(k 8 12 0x7e9e63f55f8da4f5b33c1f25593955468aa95553331195e8891c4a9234468baa143cf43057a15999b051a1a4912628cccd9e9516b1f33b276c924e3f5199d8fdc1af4d627e9ebe5191e7351da4e4b0c8cf39a89ec9df28d1fa49eb249dda9a9e63f51949e46bd1fa468e21d4f960935309194c480a630d4d4f92ab26b62aa9ebe47cc9c5ec6459e320c2f39ea033599a8c49c9ac657a0eb351f23a943272a59232493ca493be479cd51b13)
(k 8 12 0x24a1930986d0c76c64769925e9113b4c90ea64c24fe0c30913388bb433e870d4684317a649ac46992f726e4ab3dfb5d1fa469751fa8088733e1b5919ef744e6a3e46088a89b264a3e50d23491bf47ea024047ecc62251488cc61af707ca34cf86c4ceb391827c90d4683dc950d649454d5255e9011f2ed2b6fd055196b70d0e2649f276c950e1828d2f52a304f90c2509827ca34868f33f66a92b241b4de306767c87c9c64abd9e8c91f2bd89c9c869da0f98d9566a3a9119988d1d47caf6264a846cd498c44c93b5eea9))
(br 127
(k 8 13 0xf94051904fa8e870d1192aaf98dbb44657a555f22367217a46a8e9b152862f632d512e4d4d53ca261763b5158dcc449ca9a1c04456ce3ac452a13e6d454a1a5d622ed15203271155e9f250e1a2b233a5b2950e6a711924057aa91157c9094550d23ef998a228d519a44066a135aabe4256371976889cd45892a1f28d2f54625e134312a58c9e1a1568d17a2f6267110d4651a4ad362a113469094057b352221472d86d0daa911319a8954d6022ab437c85108d2a5439abe41225d953358dc65da2a5392eca1c9e1a2bb352341d66286aa42a6369fc65aa4cc94891246a346cd49c8abcce5a223330a2bb9faa49da469fc65271f29a89528c91286321239a9f2a31f2914685123e9f54c6e2a87)
(br 132
(k 8 12 0x14391992753f48697b450cf589924657a2c51328e64c9df32517a1f28d0c193a32bd51899234bd899591e6506d691871ac90d2869b2729b1958c5446d2544c4fc8e8644c67ac632d508f33e6a17b4517a950b12f68735868ab0f989a64bd24e25a45276653fa32b19280df195e84f46a8c49d359bac438c4e2a4ec3fd0c86a34b187f23e762369e89847c4d9f356aa444948cc54d512efd1f2246fdae93e3e454891b48a8895dcfcde26aae9113de067b24ef911a4889136c551e2749a8ea40daa7904f454ba1ab03456228923e53e063255926a92ac64e2033349d198a9b46a9fa26a8ccce7e93891a22fd8fa5d3e26691a264dd3344daa0cf254a499a2a8989f07b5594b54e22451b35192163356ac6417aabc8d2e5dbf59e87)
(k 8 11 0x1150f9495da808519bc50cf9589fc589f28f86823c7f79cb45089fc35f31b14f175235e9624ab062b590348ab2d8a849e6a92be4466ae939354b69f154790112792be446cd5548d546e6b158f81c66a8ca5d15678d5060a3e4ef90f94792d40d9f0d0a0be6366084799ebd8c875234bd54c54fa35449e470d3e4969171522a6a9fc4cc91b5622495f23e4a9237358ac7c3e61a8a9154c821e6b156a90d3e43e64e9aa33155ea3c96896d0d016a87ba07433e64a25b358ab3d2313)))))
(br 81
(br 87
(k 8 14 0x8a944c107545925455124ac4444982ed22a203350e31518276c964ef9060ce51522a9f1ece21830b14cea087153e50e1d44062a1ed3b929ac8a87b335159a9c492a2a47448455fa7547b247e90d3e50ba5823c2cc206b378f69121c8f9388f23211e167d254aa9f28ca169110e4592a718aaf44d62a22b13123257c8f9496022548acd43cd2a5e8794066a478c9174d44e62a8ca023923c5e9154a9372228ca5484a2325ae915445019a91e164c49ac44c12b2a0983251829522a93c05faa50ce1349522a7c9c4de14a769f4529137c8a18aa1d1e8d)
(br 127
(k 7 13 0x1194251525a47e6a5562af92764b68693c348a90944446c566a25b5511f66cd49e846ce63f157cdb44c485b062a2166491b15354cd8484694a3057a578c834cc61a59c869d49111aa51333d94acd88a54528a56684cd57357c81c6de2f4d585cc61a0a5cb67252d478dcd486a5a08ba5cc5aa60c2e2b13048aac872966a5492744493b261a29b2d07d21e5b435e843cd5270879a98ca1a6291a4e99c2dab01)
(br 102
(k 7 12 0x43a4e2469dc664a2148726886a5c43c54f910a43b24e23242446123a952a4fca94d46aa6b0943454c44888956ac642554a64bf69e6f10e4b888a1daa454424fdaea6a975888710e4ac548aa25922130b12b19111aea6a4abf54a2a455c4c717cc7c1fa97226f9588890a989be59226b093e49dc649dbf54a8f)
(br 82
(k 8 11 0x14c7b24a7c9dc43a4e9dc649d884a2b3b44cd68d1254050e93a76fd1134ecd649c4295cee14d0e2f10e2544664a1852a479d853216479391507584a03272762f62680818666f34ac64808614abf69e6f04ac64fda790e1198ad3c878487ec947e9312c62a479d8809ec426665311a848951828daf9ae4e9f1357e892d7535859038486f9d8fd404f90f98d87760a135f07cc558245613339384ee2a8d115ae911405159ac2e268f)
(k 8 13 0x1152369f98206343cd4bd8086f869150f660c95f24348fc95db4b13580a2a3e423e3623d8315436bf5923e28e91a2a9aaf4304de3d8d68da786ac7c5e94f8aa4a6f23e761258f8bd478df599388a857ce3157ca3424ef98a8c13e64ab1127235018a8306b32792af4938b19290b49e02d53e93f2ba495f31f13542e2a4493f1fb4f47c8fb552e531f2244a13248d2262a8f43c2488a4626a91b54f38a8c122a7cac41630b8a9f260af43787cc9515355353185d18c6f5ea444cdaa564c929f354ccac94b9ac2e2a495154d5f287478f922a3e5159aac48a9f2bd22a8d091af616469153e4c67d1aa3560288893c95f232523237358aa1e3f13)))))
(br 93
(k 8 13 0x92879c95f2870c63e51579d2c25e4a7cac41353f66eb11163b8fd3fa56c64544ac64fda792340c679193f69ef34383cd0e6f101798809f2f3299fe4ea517a26e929358094f799ad4a2f449cfea54a8255254b92567a44678f34589549cfea5588a1d7c8923ea5092bcd22cf28619f5f81a6633d4f799ad0f0904aa2e461ac8da1cc6071255019aa173329bfc53cde42d197f87e8993894c6798c42d9ef34b89bac44dca64b5e6a512e3cd4a4cc9cff3f91f09714a88a54eecf3fc81927799fd5606f33cc71b19f4311526e4ac459ef3236a18ff998cf8189ac550929f11799ad0ecd)
(br 85
(k 8 15 0x71135a1c04b12869512d4ba1a4b4c146e2b13282127454f99994cf3ac84cca69f9a88fa5d1540e2209729c7e2604a95449df256488cf5019a9c4a73308b46e2b137fa1c4a892d7497087999e715ac892c0dee23e3fd664e2368cbb515143299c450ca701167a1a55fe3e51142c4bcd44561646e6aff1fe818ff999ae26910fe405372324ed2792a021fe6e6b2224954280a1e7a3fccf4a8494ff037b92742c42e2aff10b3bb3c3c888d75352e8f92366d359fe26a509297533097889f3138f88dbe5110b1869454d499a5622236717cd0c4b6228a850ce3357cc4dfe14c2e8951f2911c66a889ec2560640e9eb18f910a464714ac443e511428714acd626776792517f9aa4e3e484c566e2c4d5264a592c0c454f993bcc9a9358a9353561a25ca52869bb3e2224f0d117397cc4cfecd)
(br 69
(br 137
(k 7 12 0x464969198abcc455222227ca659a33466cb4576169bc554a7f14a66a2a25b0b27288cd4a68dc7c1359cc344b99b119688742c85846cd4cf3912d85d5e2a454bd054d1a878a9f3358dbfc2f4c98c8a5456168d8cd17a4dd4b3522a22b5352c64a6af032942a50c96698e6a2f42d992a58c8bd244af10992a5a5de6aa51622f522578504ea4c9e6952f479d753552c56168f)
(br 121
(k 7 9 0x2230b4644062285bf4a790f1504b52b318a85bd2b158ccec4882391ea525885a944fa1d2e0e2b116242d4a95099c669e878ac244244c94a959293508cc2d4a46a562aaf22284864c444a8ff094566a15f2d24b090fe2955f15859111233fac48883fc466e07f58d664aa507f9b87f92b25facd)
(k 8 13 0x1153eac44ba1c438873891f80bfc3fe363fca60c99dc951ecd22210e9511f3b8c89da3e1649413f0b5284f94d0e970a54a93b53d620a69f43c561242d1913d8ca1715579094443892b150f94249ec5488a2b6d3892a2f46380cd45552a80c2dfe24b094546ac449298c4c525888ff8ac2c9a828cd511529256488f6ac659b330f7858958c843c7d4f7e8fd12b199d8bd0fe8fa943fa36b1276f723e47e2a878480e3159ca1c8dac44650f0122a298a523253ab9198da55fe119445019cbdd1b1399a8f78c9157e94d5e1fe7b46c378fe46c9957cdc23efd4667657c946491147d4a4ca544dc873f935464957f91132452cd42554b19132fd5794d9b23)))
(k 7 12 0x1516ac04f92027cd64989f21174fd0f314464a2b315465114a90b26a929f32780a945289f182972452a12548ece9713d42e7ea7c549a88facc9d0f09122495321277cc5493c950e4548ac047c8ff2547abc849358a9f222acf2227ca6aaf38864a83150e3094452a354c950452992fd08f6a9930910e57c464acd)))))))
(br 93
(br 127
(br 124
(k 7 11 0x8f84050e6399c5418e628a8a58b5a9cc418d4646ea72d1394fe3715b6a6c10eb596a1a0692451a5ea8c38a0288a36878aaa425b1b436563b447d1b4a9015acb50d454c727054947018aa1a2a649d2629d01439570d978318ab38b344cd572f888ab21cb0a62710b0a63594396266a0c58a629515343931262913194a20c6355a9e3735)
(br 94
(k 7 11 0xc1b093f2975311ba9a6a85a2e631520e0a3a5c2d2798c3493a1624f1b41e2a20d316a91b0d5989629b1ab0ba9883868b1237319ac249794612345cf491cbcb38519fa8ce225a950e24b52b2f4898228c9193f838974fdaa8358c648a89522a93a668726a9fa8daa43426d4b2d2a647e6629c57a666b91cd65f01)
(k 8 12 0x237191aa25b1966c4449dab0122241c3ac44438ea28e528d20e11731289074aa6428d1a2028d11b1b11680a7b1143cd62a454237153ad3f43c65da08b98820ca328cc67e87083262510a33f43c64458ea4c4eb22c42e628c90722e7b3f43c45aaa906d38a0253843c551a3353242c19a53a99c5014991922a4559b0b41858d5c354b1266132f41e461014696244c252725a1d4cd9392746612d5262234d510eb18cc1c438ea668a5c2e621070b8384c8eb2b75c452a147111225790746ca44c5114aa6441e52245da41ceb88828cc441e5b116aa1d530d)))
(br 134
(br 87
(k 7 11 0x223534aa344aa644baf4254ea21d1a2a44bccd9292f80a2c3f6124da55321c5010a7256623889925487809957b2312a0c29546876a6a871bc10f23ac9957a8324a388a915283438f96688d3e446932768717ccc44c9f30111a7ea5a66a8a75c452a93)
(br 102
(k 8 12 0xeb1d45129e232879f92e0ff3f75aac489272867f3892f0e27f55be45aa7a92aa221c9b4592a1093fd0c3192b277ca644d5194389b21c1b507929de5e117151b48a9f249d234bd2e7125f2508b8a8da7ca0cde22a9aa4a791f3092ae7ca5e83a2cfeb10ee2ae6a2ae320e3350e28cc450e26a8ca1c43a6d279785727e8313581a3297a2c21e6a85a4e8c9b4de0da99206871354467e839358b89991d8c36c9c3c93514f119fbacfed5135a894f266220e2931361c526d51064b8a1a0d36b13b94328693075d0d3526e56837c838be49a91b98b5424c876a92d1e4ea4cc452acf)
(br 117
(k 8 12 0x93146ab17a20d564ca9c0e21c68a4ac8e8648d521c46d071519dc9192520323a1a0c9192548e861c546a79a89892aed355112c632871aa7c89546932514b124e993c858c8e1228c488a71f491a6a344894e871113e546ab10926d2a9907d368298c74322f074aac67e7f2ae234bd1c483a182bd5c298c743092a475912548eb35111a4ccc686889552a28737080cfe8617a2a62359abc8d0e4dc952229aa468312a9b90e3ed0d62cf)
(k 8 12 0x8b1b481c04819039aa1629e333f07525a955888b40d3221ca1a16999f9fc32a6a2547ca9e361164aa349292ab112a990debd7ecbc3ba7a97832a5b2520d624553f286446ae18d2b83cb43baa71b4ab3c58901a7836ac49924a808b1419be7e4946a97a7cc065e2c4a30bd1f265aca0c20df27f1017c9031de4b2f48c9c6a93220e775886f5e8b124ef9143ac89541d623e64f3f17a4b893b54df4f1031de4f2f489254047c97a4ca9c4a48a9d5621f2954c9fc4057a0bd1965f257c9bd3620cd52329a8834b89944a0e50c13d071b41df33f09909ef938899354f948895136f941d6235444a66032f438918f24948358a6c838712c6361c50197a1d9f09))))
(br 106
(k 8 12 0x33c162833cd1717029e7e871169f94715548a38de9ac557a9b24a8c892af62a10e528fe95136438a32069fa1cdebd80c9c9a82c4719ac660629d231561fd1b8b84dcad9e9525e1b483cbd0e46436a6cde247633f89325e92a1c43a559f0388b341350e33f43aa63233ca92824d59ebd8a92f19a83021e7f256681de6a4dc965e6d0ab38a5a29e7e4388725a1e68b173f83366a8c99c95cb47967a543b8fe23e97d44368e24f4a2c66a23acfd0ea988bac4d632505356689b4d65e4fd5f24ab124e92b352f202224cf66a5f353b8772028712e495197592f4393c25d36758a0a654a4bd0e4459a7f4a84b3ac8709298c777593548d3643cbcac82ea5ea612a58a6e471f24e4046326d2e24487449bc24a41cd51942d2e42d354392321cb14db3d7b09)
(br 85
(k 8 13 0x1fc254a3b185e92b1942e9e1f31f1fd0e2f5033e4404ee1ddf27f93a949390e237194d62a49497a944494a875e893c9449cfea522246eb24b525979118f8fe877cc2476a220fea54d497c451512a8a89588bb60625f111318bbb4254a39f8774265e8f92f4268693c948fa4f157c884cbc18e5f1f5ebac52a224d48a94a67bf4a7ac67994f3acb1b3d2b118b8a533c3f68233e6b1507f5299f0906d438389ddd621ceb9786d0daeb3f8770ee9567c4606236cf4bc75c7d271268891110f1b096d3e232f2231f12249b3e6a7122e4b43ace33588a2a20c71939fdf2cd)
(br 141
(k 8 15 0x234fd4d47ea3288a5483a2a0fe9521d9ea9020e469521dfa8caf43784aa067f33ec61fc3fa5e2559f032f43fbe50e24c76b3c0959fc54fd4caa44d62a2644aac4a53f84a94e32bf65f030cfb28cf91af42be7f12acf4bdda4fd5f92be5364d4419263b62e951faa91e63f4cabd046a55da92a6af957cc4529521bd7a0debd4ad170a53fa5f037e841af42554a7f768a912341af55e0fe57bb51509b378b1244a53f8799bd1f4395f257cc9c57e2a4f52f33e6a14a7f4a927133afd541bc7f9395e254b14d89348c71244b143c95f226caf14a8711a3e64e8cc54938fd579363e50f2514a67913355ec242bdfa15e99222a523288b3d2a21c2ca6a262fd46465369bc2550ecf8189cdb52713693cb421c9e20c499c4a73795e67cd5f2cd)
(k 8 13 0x1171d70326a4c57a81a2efd15e758952a4fd4c90345d4a3f52d15f2712f9abad7b0122e1fb032a68240c95768af9ac548aa4a9a92519f355ec242c695958a795d7a20f2b17a5acfe2a1627f4be062f51740cc122eed454f9939073cc234937e88d264938a92320c93a6260a4ca794ef38ba548aaa4f909ea5f19454a63b50612afd91af55e10f25093bce2a162a1a1c918ca9b92be48a8af26e4a33e6a58460bf4a1cd52532af61329))))))
(br 103
(br 117
(br 134
(k 8 11 0x22666aae2276850e62ed48c93468669dc81895899ec4395e8d07b4389723c936698e6a44cd52a2ed15f98a5711227351f29a9316a8878893721c23d9a5b8da4d52b51521c44b974eda1844d52a725caf9a935032cc50b43418ed089cc5014292e21d1354cd44c5014295255d434bc8d36bd11e3f81a4ff5119b3522291c6413e7f3487f3e84b98d9b43418950c64184b98e273514e4aa3689c44254fe25a954bc8d36b1)
(k 8 13 0x2751b354888d58cc5c84a222ae021ee8f46d920f2832370945563350d546e228a935404a2a366ac64668976ac46561139ac446a99b198ba548aa22444b19a9da24a9ac4466c653a4d4ed4549ac95560fe156b13366b1126a58c241b49541c65ab030b54d48d93b4522649b56221358dc65da0758988ba6a9366c6e2aa9092a6e0226e1226c9ac2454d354dc563626c26b2525d37096aaf4469254d92609ccd62688b344d62688bb4193099a9372526eb0c551e22688cd52d26a4dc953a2028d24ac12c44d6268ba2a2d4b0cd622cd5584c454cd626ed14789c94499622f7414d6271509b8a844cc69b0b531aac3894e939ab3636f9))
(br 87
(k 7 12 0x2a4bd236f91ee9a92a548a926acd7c888b3427e9587f9bc459aa9328a9135549f2cd4e91512a6123426ef74f91b3dd1354b2407538cc5922a29a9c5f214532aa48da5622cd86a4c8d81bc7b6493246d2b09395cdd133ab355212b889d4994a8794f923246f7255135ea6c9b8acbf430c257a3344d5ee8aa7c1a6229507ea5ccabd8689f3353a83)
(br 77
(k 7 8 0x4c4a92544553e4552a1aa9f849150613b9358ac3626b10a1a0c958691321a8aa133f7c84065b1308386cfc3590e434d558c257a9713e0cda1a0c46ccb1386835613232128c8d5809012a49786c4d7af7)
(k 8 13 0x970853553ef71ab030f74f92a932ac8d906438f78687f26a977c8356167ea0d7a11f1513b5889d23dee2750f254344944bc6562d508d1ef19a7886b250e9311952aae070909309323c9d2adf3334b88a84f769223261a1fdf2932ae362ac911daa9054a4d0f0d2f5ee0ca4e93c4e8c638a5c1fca9439153b5820da5494f1b1530d275929322a7696252aae07131f21ef0d10d4bbe427c0d06027c45ee3fa543dd1b6aa2a21af710e89c6d9213589bdc89c6c7bcce22a90712869ac4e36f91f21fc43aa62221c2a4ce53c4c0fe54d1535888a998c3488a4a1de269d64c0d2658c42d3589bdc89c6c42c9988a5438a363fbe422677278ce4c52b4eca191192a5e28e979de6b133fc0d56cd))))
(br 87
(br 94
(br 81
(k 7 11 0x246ff4d6028d0c132bf4949f2848759ff3521725808911f24edd63d9c50b86d2c08599663358493526aff8089abac4d51a4d9ee1a6113e3f5190cb5b42e7e20215d828f8b8754961a2372d43486937257cc9c308c938a0214e80cfc9f2168b0874d4e2468edfe464fd12280cd44690e4a86a29c9f3f26214d224391b1706b4890b308f28b2b83c9d4505318590146c5d1f15)
(k 8 13 0x1152a491a270d14e22680c5d1ef320e7f9152a51e1531b1522a66b19135479ff152990b28a9ec6438a03351ee3594e213193f4f7299243f52e54996462172d4544b437ccd532f21b251358a8f945429cf73554c6e262a4fd12a42e271508ca6b152b94f1b79a2c80849d153e91545cf64614e85c8cf34a88ca1b2b0cb237b89190d759f246cf38aa2e269b10911ba9c54f998935809011c49aa2b3d2364bc4c30a561a1ac4951b26b15a996322a93c062e870c18c91a54cf48a87991b9ac54aa4691554c4d1e18446cb0c5dfa3f6021279aa4b0184a1b591368c91780a121849720295bad1b41e1b3d0c28091b49dda13684a4e9726aeb86c4cca83))
(br 102
(k 8 14 0x5054a46c8f64bf48d8c92651f110ea2274549485ad5322464e62aa121621c759acc49a875264f71164c34349174343cc499372b1370d36c453245d411fa23cfe1fcf320c8d9fe9395c454a9508b9e6719aa2a1e64bcd432c54d2097516329d0714de7e653a9373fc107358ca74a21074aa8a8ac453207b9fd1535141444cafd135888389d6630d0999881fcea9b0f610689cc49bd04ea8b22245e8293329fe1266d47c5592a922a1931345c4d9521466b1b0954c8419d5930d9892d434899e6348b3350954ca6c9a9618aaa6221fe8b26caa8889315563679cb52a49e2a1d4513ce6a932aa1d453c6e6a8ab24e2f9)
(k 8 13 0x769fa8aa34456168c9faa523288849c448ac5d1a20c8aa4cf32027e91b1068f8ac5d4a951fa769fe9f0ed10647c551a13f1513e1d51749c964ef90b524e4e46d0d49e2a24a8c9359cbb4a2a72fd26226b37328fd14f358d91f1509ac6e4a1368f136ff8abe47e91b424c210b89a8b1122692a8aa123285cc6720ca2aa8c85c4c284715195f42e2731145565fb018ac35163f47ecd449e4af909ec9e2aff07b7e9019a89320c49d099a9277ca8e4a9d0a61ad3d1279abdd06262f74987fc44448f67112593a2b0151c353e20f29464195eefd0931067543824cdb357b87524c459ec46d393abe6270d12620dfe4788dcd50d053c6d0649d4c8687b479358d9e68b89c5552c9)))
(br 94
(k 8 16 0x8b1daa323e9710b9a8a30539aa5c898083689f93e534bcd563092068f88da4e81a6649e3e7bcd447d0689bb49e4bc7bc7d131134ce3e6b4b87bc64631598aa2c8cc0c4d4ed8c8f722e1713084d3480cd54122e31d664a4ad1740c6376c9d1e9113e48a067b91328679cfc47c0c89bdd2e9b125849278684b66b010ee2e9131372507789c066b099791524af922aed1318aa03358f9154945898245a0c8d89a9f31b8f98c1568e0aa38c9dda43441c55094066aa34fbac1dd0393a2628cf725d278c88719c7ea2c404c1184eea31133dd36978f8a31473113340cf74b94644c047b893a8cf78ba0644d0345a448983b8eb27518a6c65eec147a947c92222b33089c566a8cc6d164251311512243c051a12b01244c7334b84066b3350dd642519454217318493144e2a50e033512d93a2af912e75a2a93c3546ff)
(br 96
(k 6 8 0x4550b464fd52c5c92a2a769d622a769fa8f52c0c11aa38a893c544e64f254888fbb44e4fe0939cc4e4f257588aa341e4a33bc9d4af9)
(k 8 14 0x454973ad6b110a1a2735589fa13c8f1d67f12e7591e9588c5c3ad625281fe6a92ac49a8f6d52961229ab13547e8fe47d042c51e232d53fcd62a136b521ca705acd519a7853cfdd64f06d9894a26e2a26d1975a3c758a53ad163acb24fc3f4bc9e84cd0e62b5369fe230304b8fe716a91b40c4a9320a79ac0cdb3f25c4d8e2eb88821c9f0322c93a067f11640c8b43903538ac9aa8324d432866ac0cff3f26a1ab033f94610bac8a79acfcff45c5444e4e24ca39f91345a5c50d113f83fcd48887f23ca79ac6516eb58c349a8a21d69b097b08fe690671fd369988875a3693c348892746e1a3fe5b6521a8dd543f8ffaf94d93c5444cae358ff2668fa5ca71fce21c52d10a510aa793b85550eeb22c89a5c7f36853cbc4bc7c3aa3c44e1a7f31cd562f9)))))))
(br 80
(br 99
(br 106
(k 8 13 0x9108da4a0a80bfc42e2a4f48ac4e32465317ea946783ea2e2a0fb151170d7f87d23212af398bf54a247192467e87714e2a1ff1b2668f8cb248a9faf3192a311b18c7f86a2a45423c9695b3c7f18e322470d465317ea0d9ab122a86905435fe4559a23f150899bcc986a4446a0a86bfc91a364ec871be7e86a0a2343790f1b1073f8ab354621c8d90ecd19b050a3a4a6266bf43250e44cff1ef313ac3536a911f8a90511b151052fa270d489151019e88da031f899ef311ee46e26cf4d879bf49a9161529ace495a731b8f8674e49aa4ef33f87720c7997c799fe7f1528e46656176722072b27295a0e1a22c7f0fe910ba19e6a838ab3d9a0cf9587f79cf49c9e7130ee47ce6292f33fb3424e7f9ec0449e020fecd79bf54aab)
(br 126
(br 82
(k 8 12 0x9f24ac94041628f19d018fd8c19b25648ce80c8c4551945cc135861454cd3f9254c616f326c15f0529839a072b05f39a073933893a0645e873d2a6f7809050d6cd29a828849ccb1ce59a7f10e42cbeaf79aac4aa0a0be9f8d84ca54b198845891d8cce7f0df4f08299ec691c7d9a4d4938e70524e91d0612bb1ee20b49469254051e26a7717caf2468fa029b2368ca2e80a3e8fb189ccf436db43592b47c95a3e0a23495a3d9b4912e57835cad1e9511e3c8af47c95a3e8f4ac069a08566a6c8ba3e4956222e8fa374910b2566a3d92c3)
(br 102
(k 8 12 0x4549192e8ab0c4a92b15ef323ebb9ea345262a4a9062557612395925255e6af22a5be4a4aaee829915e618833cd56176c34b85592b4d54f4ed1a4c879abcbb40d262b0518610d46e6a852628ca561473f2be7315047d1e33054195f1319ac7c9aa2b4f5d90528e40a47252631579ac43cd162b73504fcab3b92abd124d48f8551955f25918a32324669e8b08ba7aec0a346dc69219682a916553535a48468bb3b8c85d1b42a4ba65a0abe2ac9)
(k 8 14 0x4693264cf423d92a3153051321ee28d773546cc44699220439a4f3541556232731f44185f25d2379a556222448cbe955dc24588589ee8328d920c148dee51d149e9317bcd479931588f3325471508328cf38ac151a20c9abcd2310620d56455e65f11a4cb052aaf27ea78f7146478e295a392b4566a07726e4aa33de4625c928bb4ac8d1508ac068a84cd502087a085dc8e9a954c85192b2328e3dca3918772472b4a949254878aca42ee92a2a121773d52cf798cd51a2633508f4bc9515115b68fa1ef0d4d662851063ccee2632b22a98bccbb2f85dc252e955892715f2b2571f0f32ee4e2bcbb959bca2a133582828e3e21cbe57c8c2a85542c5451b0592c3)))
(br 102
(br 121
(k 7 12 0xc90fe93a941fccf6483fab2b10e23fb24cb252622ae7a326daa0cd44ae9a4854922f316482e93f57e62c9548bb0975d97c7f0ab2ee7e47c6c558fe254ab1fe7f09146558c9418feaf938b104aa66b2a511657b243f99e22d5f25858bf85d57d8457b243fa94ad8fe558c91a8774a9611c66211e38c5caba7e679ea366b150a50a6cf8d895aa4528ba46cd62a19e959fe4227e3fa5c858fea52163fb3e4b05)
(k 8 12 0x4d43248d3389a9924d50b464de431326499e7e1324d51a6711ac957c54525199f9354662b050c35288ca8e95a0c8ab25621154167227e975dac44486f232b123285936af8ab254620aab26c4da1a82ce451d2b58a0a830fe42d432f9861065f1fc6f9390d42452c1536bb067c344dc257610d299c47f2468487f8aa6d5ec94cc949a8995d867c9447cd5920839185d99e859aac44c91e26c8f67b261a2ed390671bd76466728d176b12be08346abd1226ca6c64a2c90c3529621ad928f0bb939414da662a2ad19136991864d91e4c93923e331511a4da941dd564d8c347b3e0b1b))
(br 130
(k 8 14 0x13d46457be493a744b99e0ab93936a34e83faec559095dc2c3e8da9b2264d9868f52c94232ff4289b215861f48c9525d1326d2127f85d27eda1749f4e5099e8ff30e328d8a8c326c868ee4da35f213623caca6d86856782e93f271fc47a34899867b93e9b52c6c4f8af4c9014658611e41a32c34e841abc9cb0d194684e4da8f0feab4648c8a636c2c44cc38ca354ac12121765799e6095433d5e127ac95586566134d2e875216a6abc1c64e54b0c4c96309368972029ea3315226cf3e86099f1310655abc175564bc241826f93a3233e6ac34e88ab0d132428ac2446d86454c13e64e898fa46d2724f1584cf42bc89b3e6aa3c651a53436a322acbb9ec9c84a4e57927368af3ec2c84a4e425132771949cda2ecfa7f23690a564cd132131b1139cc9e7a4ed138ca354af3)
(k 8 13 0x27aab30d191565dc2c7f23489a6c4d89b235868f27a8c8fe30d1a44d362acbb2269b4c89b13646b0d1f1b0fe5589092b4d8c8ab858ab11ec327264c4c4ee6681a266187cce5566b19261a551ac11494069a2ecab9e884a7693d36322b27d21210f5924f210a6b1a4a334d85860a725f23c92a32a68c924f4d9e9b425582589767d3f84d5279e9ac242c12c4ab242c3b697c9388f17449e7ac13590e23d6349119648679a9090ef4911e33c669a1928b60a544d5566191f1346bcc4d8b13e5862c442562c347889092abcab93be546264c90995788f61cac48d322c4c9264da11ec367c6d2b0d)))))
(br 93
(br 126
(br 102
(k 7 11 0x23440956ed11f55a944551ba691b76a641ccafa9a464de9e19252d26c62928ca34990e68ca82a54a9392a32512e52a4ea795e0fe77b1d2503171313b94f2f8812631b378b1a0440c8cff030c38b9562bc855881566b17265930d)
(k 8 12 0xc10eea325460c1458a0a43491c0c829629f8d83793e8d264a32c6629b23613757e6b1b4f817e5f1b2ae0646cb187f4ac5c559822467f8dc0c82905608b1414a0a3295526369f93a9445d4a234a59789f4c4a55884d66e9f26a20d0214b494d53e54d160a2345062ea52562472b98ac4328b1262ab294a7350a68bbcd2aaf25e2c55e156525318d891d151b40cbe062c410b318dcbcaf8691b2bc1be36a323e57a0f05548c1182a725cb1a364a58230495c6d4e4bc7cb19824ac57d45979de365f08313214d07469ce9a12f3538abd2ac31622960a25c29a952a27c9aa250712f28e5258a149192358a6a24d2341e52204b14ba561b09))
(br 102
(k 8 13 0x21641d33150ff768ff559198299e1feb14160e46c82c1c2bc73858acd4d37254c83264a651571513692c15e633d070ed324c655a8c6494a15eab8abcc42c85c1c55bce2a41e12994ac840e33d8da32232eb49c33ce31b928a341d19095a65071d6a340c960a2c64fe4a8da8c51a170707f55a36f38ac5c84a0a0eb3f936819290520a3ae4a8107775aad46454ed22a92a060e10a4c97c8ba0a519274c9bc4250542932cf8dc0c26d9e187172ad4619e83a0440a8e0a287650de1dd9e33d652a30583a14415174b91741d153ba8d6206f24e7f8ba8d9210785a2c42d279290710b49ec245c94aa33d074ab24938579ff2125636c9d0b0da9b9f92745c204ff25758909fd0b83c15330d)
(br 118
(br 96
(k 6 9 0x1154144555e939d7171314684fc164f030ab7598621646abc1cd2332a56ff4591b3acaf11a8d9fea54fc84a18abc553d22e558a38dc964ef9)
(k 8 14 0x2351919e4fa6c5593e20a9f4d91740cf952c9c26cbe1530520cde2625d4349b67b0c27c9b909271864dcd5f24d452c14368be52c867a2427348c29cda48cbe9f8cbfc3ae2e10239bacaf3fc206069b908af24e9b8690b49caf0ca149485613e9c42c30d9f895a89fe56eb24e27e427c93126eeb13f278686f27e069b9282567a46abc17e42515f24867aff13181898bfe4225f318682fcc5f29b8da64378c93b9031dc3bcc53621a31cfc81849d194bcfe1b2f0df1b6190d12f213e47cc6dfe45c1f6924ac844ac643e49528a819783ea04ab0ff0d9fc95d6a3216434869f31b2a24fc0d364548d26d0b578a92562bccf869317cc6c2f99f0361825505959f31b1468c9311199fca61b157f8a2ca44ad31afc544f92b2520a8bc644a68612a8b9ff2b20b29496a208594a9b3f8cc35d707))
(br 134
(k 8 13 0x9b14d2adf267c24539052f8de26d9ec319250d0b58a8a455fe25caf618c93e4589934d0be30c6197e87298490915eb175884a049895153612b15a8f91fe465d62329761ac41fe8d27dd6564ff61c150b0710757986759fe20e979fc83bfc41d3eeb30c7f9162c5233fd3e9b5a8618ac9fdd72b123578cf61c6c578f984a4f2f15e2bd861cc8328e499fe7f75857b0c1fcbf0924230c6394bae861cc2fbfe17074aa6461883cfdd6243077f83f9cc4ca6ceb30c53bfd6a3fcc325c20e8124cfe415297fbad2aa3)
(br 130
(k 8 13 0x811cc759fe9f1feb50ff4f879a7e4e1e68118279a7c79a54fe27d36a513e3e52b4a8733fc84935619d67fa54c61829f15e9507752aae1614a79a7c2f92b9ba5483a1220c771cd86758eb5a98c30d0aa99e9744d95230c1748cd352af326461b043f8f327ac19b84fa733d46636a59389926e1fd4ac17589ec6c4da6427c958cb05fe6d1d67f8a58d8938a584c85e62043ad269551875a4e85a55327d186136f925e9922a33e42f38494d28d077f875a8cf30a590917455219b9210af5589f2bce72ba2b04518b694b2160bfe02214a31454a4ff4ab06323e4c11f24f87c92a4fb054a3cd5f271826787357907548cf1be06c31178393760bac12ac146e06264c124ef37cc244c94683bfe7a8d)
(k 7 12 0x12779a943ac9ba6be451cee538a50cf9a9767a4a5213ec249e879cf4f9849d62a5863e4992c5360a9519d44f91b3ce4e3fe16b13e8813fc465624d5179ec6c908819f29b9e883c2d2a9909f3e67a1fc1cd3e3b84fbfcd68d90891cdcff27b1b4650b11f8b91b67a352ac111f49c3fc5c8fa7e93c8457a5556095938bb3d13d93c5cf98dbcd4b15))))))
(br 97
(br 84
(br 126
(k 7 12 0xcd2be928088f9eeab0ce579ef0d46e6228ccd40cd42749aa46874689aa468f9268710e38a8c4d662f73aca441e52256cd8a866cae32ed20ea0a7227e57c549f9ef1f22a58e0f1ba489d4550727215687276833f8cc14a299a4d451d14ea28cf74285167e8da8c3389ad25418d8a757b362ac9)
(k 8 12 0x12b20e7b0508733df221c6f256a7256cf82c342a30d26a9fc668e33c2790539a9e5627a8764bb48c8ed0ba9c4eb298691907ba54f70d648c9416024348290d76a4429dda10f1566b26360ca3793f7fa9c3ea0a204ff86ad44366a0ee1954f1564833d260acd9ca8c10e5192a7528af93261a13114f3966b262a2373d0ff4a51b4ac649595151606516370d13f5199b15769192370d15e10aa775842cf6372b19a0ba1bd1b0dac851a349d4984ea4c2349d2c90aa77fce60b070949f440992cd8a890a7ea349c53abcb685d33d9a8cc6e0af3))
(br 74
(br 126
(k 7 13 0xa724e5630603031e624c295268f11e4c65e1b93127a9e561bc8723e4e26b017b85389347cac9114b01819cc3cd4e8390360a8c478a5a28811d4b1949013cc8ca12b14e83aa56b186a5c24f358082966b013ce2e0e66b102378d6294812645d39a9e56af)
(k 8 14 0x79c5441482b065628caf79cf47990560c043cca33795e3cd01478c93ccee093274e675a3c35abe57250f9478c9518af4cc34579463ce7a3e860c044789d60cac9394657bce0a668c986c6447d2e1cc9710d809e664a8cee12e819f24961b0924a9d1d71b3051e4252740c29ce619f2b42c6c4794e2d52ef30ed434ee1ff013267aa39a8f708da9cf629d03839cc47bac839e69720a76992a320ac18c98c809191494669a28aa6c653a9ecac4b95e13b21759ee3e4c193c049386f519094b93f4aca733d5ef38299a1923ad0395c943ac539ce571b098cae3681c1dda1ccaf0754ba8c3799e578be49cc9479013b9033acaf95c943ad2228d19648479cc5391eeb2be571b12e3ac9fa5c678d6af958ed2bd2240d9307869c47988ba3c20ce7056088c8f383a9c839828f51882b0467cac82bcd5e8d))
(br 124
(k 8 13 0xeb46c47a8d050a2a1636ed11b8690346dda1014ec0c4256af310a0b1479cc674e84e4ce8f5ac6c4e5018688099481a253a325daa331cd4518af23e0a46c92b05da3044c982af0ee2751e57ad43055e4ad010af52cf51e2d46d1f4ef0504ae368f0eea35ac34aa23d050a38d982ed1da7f90e47d2e23e5d3fca3c34ed1e7092727994792a747f9dac147ad4c72710d5a93a1e48776a0640d0713af34b87fa030d28a416069d3b5469b)
(br 129
(k 8 12 0x23480ad4958fa46c1413282a6d355ac34828cf294ce489070e72543592cd22a46d07868af90b1b41cc19590730592ed1358088d8a9156685aca48d90151cd4c986907075a3e4a26e0f2b2368387126e4ac976a043350d24b054785a9da82a3c41424636ed47cd4c625c8f08147cd4e20c13baac8da0ea70a54d5da8aa1a2b31b30452ce60a80a3d1a41c991bc4ba3d366d12e19325192b78aba39c5013b84894564a032f5391b2ac335923250197a9cbe4bc15d231b12942c34839013254e52a0418d05539b4de28cb10a5288c127526334c124aa533cac26285a8836a14a53393b391da52a4405536974c152c051efd)
(k 8 14 0xf719a3cca51e63264acd938cd46c544953a648733dc29d9247a8c92a6a8aabcaa24a8aabcfa2bd2b5053515ec9a289ace446e6af324a26b494955ec966857b3480bdd4afd1159495b4fd159a8203094e6b69193914ec99fa8e5e0eb328eb959c4578ed20264c244ad9a76abd1f271469b9288519e57829e2b39519394ac4accecf42cd495bb433515518712355ec98d8cd564579d7293b44554657b260e1d52b1254e89728cf74250b29101a29018488312e57cad9b35115274cd519254d44be47454548ab355ec97e85887592e33ce49182992cd1620cda38716799e362c52e33c13d1a1059fc1e32a77581be0a4fccf9ace433d57477ba14488c97684bd17328892ab259aa31d61d54624e759353b6368f0ff9ca02a331819e3675a3c83a5c7f9353fe7280a8ce2414ed25c7fa72a33dd014dad4ef0d)))))
(br 103
(br 87
(k 7 10 0x2d4cd19a9b2667b03250586b35023353a8302062ac9668c976866aac8b19a9b86a6414a46a2c5291a41a562a25445a945591641a360a13e8d76b044251646c818a8f9136408b5234f94593f098284dc6c26d3540c5454c159af3)
(k 8 15 0x7987f22d1e46cf311b4f88b79c244e90aeb8284ea6c2751e42bae1a29422c9786a6c20c9f3e881c662a12345c644f9fc4ba6e1aeb6a86a9923dceb41c341aa8355c0c415354790d20699c65aa23d07095cd50b0fb1926e1ad541992455e68b66ac427e126684c9da27dab0d043c34ed335aaa97586ab34a510b92891b35aa671ab0113d8da0e529d69f1350ff158492511e6ac550966bcd161ab01212f3236799aacd0878499a2029923681b54f3899fc79876a1ad57588db5444e0af366aa526b522604e91b0389c14d5206ed48903206d508d1fd1e465aa931051dd1aab20a414958a905909058c890c550585a2d4a13d4f8a53f92114b3d468611ab39273032722ae06a58cc1490892c153e7c88d81bb5d6c1))
(br 87
(br 102
(k 8 13 0x83a6a4d50541c344694a55a0a4161a8b0fd46a0aa91623f54a4c8993f5562c4a5204ab0ab58c3414495469621573552bf423552514ab40c15072b06b8a8fd41c871fa83895a2a554ca6c48d0b92a6a21c998a9158ba8e1a14b2526a8a8859945592a8c57d0b8a90b92a6492885a8e2b1708745d4624b0b4cc344fe763e88f58c8dc8c454ba434aa32a8e2efd4590701b465176768bd2432d062afd54b2428c2faae2a29aac993254d44790b55c5426d0b20e7f92c14859fb17458a52644c9274d50b55c544c94afd4a823d1a2374964c5426b1555c1552f3)
(k 8 14 0x419e7153b6421db21859faa51da0ab419e7218a9011072182a34829fa202799070546885cac95a2e8327a8cbcc404f34586d1748d41c147994107f29ce66f3ce56fd52a544f54a768950830ab36c9e7b053b51af914a7c85d27aa509539a362a1ccff2544186d3fa944195645454e66859ef2b12b9ed64e67fa360a4144265282a5427a7ba0b2b39a95fa14c7e8fe469cc5591a2427352a0dda9f05d2351623c3a89b92a8e1a2c48328a4ea8c8aa8a4554551c5c1ce8a8a89d9ee7352a2c1ee7352a7c979eea97e8a2a8c51c5c4dbe490a1a7ea6a928c13f62a8b27c7eaa5dac9))
(k 7 12 0x8b1b40aa8f45947153ac8a9aa1fc75a3e0621505354429ab311aa36c546abae1a8320a8b87f11e90a2e2af30910feeb3fc13f217f883404a39fe9f7589f48a360a20a9f425fa1fa82a7c27e06eb6a84cd3f213e40ea42c85054fbac4fa064acf992a45da20a7ea3c7e9dc27a6d3b4fe1dd1af9090c163285847a63037ea2d4ac1))))))
(br 93
(br 102
(br 106
(k 7 10 0x7348d63031c6dfa262b19fe638c8ab8891925b312328d9d7113f62e9507125e9113f649fe88a550e2549155864cc5330d07ea3289a086311a8c94491a2a869fa991358488da250d7e9866213548e62fd131979ff0d1231be624d5231bec67fc64e2bd)
(k 8 13 0x3e43fd2aed0f94352245c4fe1a7fa1d2ac90ed12af98d831a54f97fa343e5198d91915e97d0e1a7faf47690304f8d95657a551a40d0d6493123298a3441c92a631b436b2895ebf452852c6c8caae067c9052ae1a1fa8c9a47caad2a48519434ff1361a46f0e644946323e50d464e31b086cc4c238bf57a8521a0639fc35f20c70d10d3fcc6896491a46cff08898dfe8d4a9192348c9f4348c27fa54263153e6361be1a0519fc65fe715ea8c389127c87e9366d8681cebea1cc41ce4a7107e9ce367fa24979fa2bc98cbcff38c357a20f210a39ec444951b435119591246c444c6ff4360f510f91f283a5711424e61cd5632431c1e1b4322e95a3655a1afd222848aea2aa63185f1cc570be638d83cc44c986a6d2a99))
(br 127
(br 81
(k 7 12 0x246d52d41ac7f9f864ad4c120f0d31a5446d0d4a88d112635abe48d9aa22b671aa7690748e1b5116af93184396c3e9bc5a907465da11940a25aa639faa4549233063245507304f90f240a5cc60919a4c332a0e8d0dea92368a91580897dae1a406469b040b55078688121e023048a983673e98c868953548391c667ebd)
(k 8 14 0xc912a25552ed24248e1ab51da8aa1a27f218caf42a60a868f912a54822cfb21186a98cc1461a6212aa98cbb4a88ed454f9988872049ea569aa7e7129a918c39fc8632bd8d87ca32ed1528cc14415530d21a1530d90a620c39fc8632bd83a147c84bd1b293074aaa60a123839214c63695769094141cd36a8a7a3e6631b1f20c695908afbe663075e82467cd15051369554cbc21d050c69554895a8c1e1a991050969cc638da4254e5e82af632c126a43a0a10539882a331b31cad2a10e0839fa1e7a2352b11095a4c144f4839f92a82c655246c26b2f98c2454d3598c5484a2b0111b9ea0a0e691c6d2d2473f97c657a27e84cbc4b5094ac8e1ad5))
(br 117
(k 8 13 0x8cbb505156a52be4fe86b521a26e4a1234dc24ed09fa6e4b0520a4a92b27e9b5ec368699038c456a2660a2333f1034aa647176876cc484a5290a6285494769c57a12943bb5052d42534338af4222954860620aa961a661b070ed4168612aa58cb044c88ccfd1a06f46cfe1a03887d37c35533f7696a21a4d49b92cfc2469b92c7d7aa31024f97a13f8caa484af51727f0d4385ec951912d4fe870d828734a85ec7c0df515484ab04fe8cc5c08798a4b1143519b59090fe37c351991cfd46d5)
(br 132
(br 94
(k 8 12 0x25497a7e891254092aa312a4bd12d506541d864050a2244346591b0c37abd3221daa8d23e4f9254360e27de646d1f10a4adbc9286524a81a1886b0c92c8d0b3f2bd3210d2052f2f0c71f192435259190d4950226b0d21b1b494df3f51848e5f3124a86a04919234fe5f016aa6c98827cee39984504eec120e39a06920870ca31a2c609ce3749449238092341c98a462060e44cbe1afd2368692a3f49fc950248c61a0a519450124681428a32028525497a0a89095b192f4fd0e816a8124e695214254c68918657a058319)
(k 7 13 0x119232838f97982069b4aa64c11f249642f31831982a9464a0613f4d26a296073d2350a4f422446c1d2a41d3f2124af97984d9027ca3546b50f352bf444879a94894ab5426d1917c4da644893250c4fe865f38c1d2a234810714688d21d9307097a1d92a35a90709991a0e9528c4390221d076488727e9b136954ccbdab0d))
(br 152
(k 8 14 0x1a62276ad44f9fa79845c349f429468d2369f84fc356a2d4957684a8f946c344abb546c92225b5924ac8dc0dfa255da991031cd2a1238fa548dcbdfa7990325efd3cc4fc6d0a1cd0d19432a1c2f8e6954c88d9dd031f224a6f86cfd46bd0994f95246d2f5e8b52641b6227eaa48aa02bd1294467e97c350e09986aa49faf54621a88cb45e93e469931b4ab548d9e62a679a54bd4c89946c8d22af3af84dc943e5218d8954c982eda1846e2af39a8ed2f45eb063227c3051946e5ebd13e46e5f037e843a7c8891b4b4c18c92b7ea55aaa511b6488894364cfd322648da34c17e89528cc17693546497bf4f90fd4c982955282ae428a94b7e8f98dc7c3f6a23f5828dcbc1c64a76a2a8c8652368524aa32661b3f5eb0c768869da994a879a54f93f54a1e64bdfa7121a3f461c34ca22aa926cfd39a647eb057aaf)
(k 8 14 0x435529913279a3441cf9305231faf34ca548c8c14087e9cc3291939bcd2aa5039a542a281486470d4c9153e4fd41c1ce2a7cbcce2116415023cd2b1960af47e9da23660c148d983153f57a222ed22260899214c18dc1494a37150c194897c0e36fd05d2660a46cc18a91f08160ca460c6dfb494a8ed0fd60a5440846d367ea64c14aa944d9022548960850e36f914983bf4e2bd928c1414fd1e660a068a9fabd8088da7e9511a4fd0a20e994aaa4388714860e4b51b1324b60e5597881065839c55ebd86820b0d54a1445486c1d528d0c11e52140a94182fd3e4e2102a31c4c18c92112f3290a2424f4bd46810991f2a30be90c1e7e579c61abd0992f9f2648971154641765afd408e25f5e87f1fa3fa654a1c483a655e0999ec14bd20a2bd1f5ec6441d191023f9962e0e6a520656fd60a568ac3))))))
(br 97
(br 128
(k 8 12 0x86a06fd0f7328eb434ff82aa45195e759ee08c9ce8a7f975822067b95e4cc445192f225eec9868578af88c35fa951ee819d6444c93e51e1f2a6c9532535353e54625c952a491a5f037e9212a457be44b98254d2ca2982f71374a952222952a656eb82a740c190abc90bac4c92160bdc45d5e75c552a20aeb7c8c181839abc0e6955794513a4ca05ef1724a9199e4789d97c0dfaa512e26aa59c55e26c48dee81cbd324b446c2490a129d22e2570513ec2af7989d2544ec0c4aa5eaf23e45e46f77e8f71ee81c64495ee4abf58224a7e9949d0a6bdd4b868c14ecbc45cca8cabc2367a306328f12197bfd46bd)
(br 134
(br 100
(k 7 13 0x23c4c84ccfd520aa8a91232c6cfe0f6fd7b88ba2afd10e4caa55e41c2bdfb150caa951a342a6224091e204a94c8839128151a740db1b3dc8f0eea34893241d150f6245466554b349f9320e28ccfe0e119479cc4651e4c9fe360ff3f265ee1fe979119fa6c97871535119fc648dbe4243594c4fe7fa248d8549bc4f9fc1d4695)
(br 72
(k 7 10 0x1468d11a7ea148c86326e0e4650747a540631bccaa3469070dea34a8eb40c41dd613c6f51cfc7cc6c4491b75bdd0aa920e20b074c8953e51e232811129551a744d56249485107a28ba6523283a562228c88bac47c6df252ca340c1079f9c4ee20f3f54bac1b51e0e2eb0dea39fc6c4cbde0acd)
(k 8 12 0x9d054a146695271838bd7ecfc4e8b1222cd274da2c4cd2a2a912e328a246a760f0313a33447a762213a8d1da82aa60eeb08576a0a1fceb13d3a5e875a74829da88aa52a11e7f58828a1427a3d9b1b0d62e9622c59a0cb0723d2a1fab14691b102fd5eabc5e8bd2760a5887fc1cfd133116683355311162464669c57a334829c5530717a23d62fd578991055492b4e84ccad9b110af5ea322751a22a872c4cd27e0ab3f2be7295c1553077583f552852647b7b8af0ee850af40a7413d0a4555ebd0814153a5e8f64c87f27e4f42aa41c4a99f84f478a9112bd57b363683)))
(br 74
(br 100
(k 6 11 0x28c4662238932090c651e3e4e2445094c9ce36445ee13d88c85151ff091f24fcf644c6d46cd2323f84a4e303838ff24a83ca47c9199090398c6d46ed)
(k 8 13 0x40ceb15e3b51581894bb50575c1c4555e819053fc76ca5d7110cd8884c5da82c1ce2414ed454769f288b351e17a730e63f994ab42c6c4660ac112f4fe065790727e5060f030bd38982afa282e9fcaf05ea0ac1a2a62738dbf48c88da074d08f589f4479829d11b4651e42a4a60cae0a25a1c452cc636f912b92907296331166866c6d072871127e26e3628c8f8190319f1b0e2565575451eeb95c949f875c6e57197692946c52a33170793044dc6e6229692237314a60e8cc0c5792e609052968a494cd8dcadfa9125eb791a82a2a4ac27b456093b177e82329d90c149aa32bd1254f62efd518839bd1712197888a2b4b959153f62e4b1214ae0a45ca2a972b8a92b7e9cd5e0e657cd457c94f926a1f63254c1498936549314f66a4ae3315119398a99a84beb33d8b8a53053195bf636f3))
(br 140
(k 7 11 0xa2a6a9d2147ba947ea0a66858a0afd27ecd489930301c50679a760a20a7b9466520a9d09d9f93f8d9ee857e838a7446ceb95a2a7d0f74193f48a15da193454d42367fce60f0511110557c6c41622ff418ff0fa32c6d927b0658d9fe0cb1b64a8d9aa91052c438b36364b95e14a8f24282b0460a5c22b2b92871838717e88920b2b60abd0622a1c53a48471a2ac6af1528a88f33d2f3987d2a51557c6de6bd)
(k 8 12 0x5488da15f2cd19210ab1295f226d7aed17a0af889118db35531513f9492b8d8cd04c99f1b66a4606fd115064cd636f96686694af9768336368326a8abcd7a3e4a90a57c953051922368554bb4153077cb348aa366082a5d707212a88af66c6d0642438c149720a8aabde6bd9ea24325fa29426d3576a0a7ea7433536112cd9a8829b49486d76a0a7d7ea444bd3f668409f5fac981885304c920690a261233582a7475a362051246d034da95f23ac3f53f8d9d63f55f55038a3e3626cfd4b8cf7590519afd57cac7e8a31faaf8dbcd7b25)))))
(br 103
(br 87
(k 7 11 0x1cc9319a13acd4557a8319a434a908b24d52cd6488b1cc39c042062a1959a835ebf441a0217a54cfc5e90d66cac2a59a2a486b35fa8b649ec4360222a0fb0d66af48aaa592990bd82882a542aa64a0506bd8c880a949519241af5fac116a1264dc544648d45937214a9522d5f24544dc24466129d24a22a9b4a882cad2312a389cc82cce3345090c648cc24a58fd54a2b3145c6d7af3)
(br 117
(k 7 12 0x33420d9b0d2321cc8582a1a2459b1b12d4152a4aca908b4193e9b86891a2c830e21cd529f8cb5424e36434ed6a82873d2a4e71b0a1c0c50e7a7338c441cce20fb3d4ae1ad54f881cd42061a435531180ad4808854d84d8e29f8d8424a1c1491a870d39a7c8489727e84a161a836aaf44057a6a9137692b243010f639907258288089395a5495a7495b5632c1)
(br 129
(k 7 10 0x183190c992a028c8ab98bf45e89964848bb41029d8297a52c65831320a434894066a20ebd0a55e94782b06330921a5582771945a3c45c34466aa4660e08f39c64a3c35fabd419194891b435070b58d93a869ec86a6592cd)
(k 8 14 0xfd0853ccc95ea6c2a4f920a8c9f2bd799153e4ed2f50d64c4c2d66a7c8c98689b5ec2413c5493238d4d1726d92cd08f354c18c88ccfdfa3542f51e609ab190f34057afd1fa3f50d6a8851233ce36d55ea6e621aa1068523241b561ab130479a0e3cd019aad4466ae3567e26d19136894f89a936890e6092c84ca738dc65e60e7192327d648d580af61248d3310d465aab10d59f87141cfd22a8c915435234667ed55ea0c8c9aa911528c85ec6d0d7e83d8c68caa6730e2445527e8734ee333347b259a8b095435aa3cc80b557a0f34057afd26d4a3cd33898225e6b516af943426e02234fd4649b79af612444868d53f57a832459a97))))
(br 87
(br 94
(br 121
(k 7 13 0x1c62a89a0e4ee3297a2c8acad171212432b8c921898b7c650184a741f260c851382860cce324649b848812320e31940a2c9b26a174c1262899c632738ad4c3048b22a9b4aa4a20c99a2c205163d936972a4a9a56908e217445c8d03150a329a7e9743e9214ab041f4958a9c6ae4d666738cd143e5154d9094567a26e4a152f9152fd0fd4d51715988951f4496136f20aa9109516ce5349a9c4c945c56331b)
(k 8 15 0x26c335fa73091a6e1a8c91e1f291a6b0d22a66c64e21622a54390c351922a246a9091c859b438689dc14cd8c9c60e28c51a6c83a3271928cd15938c946693b82c64ac923669630d7e81550252c65822a5151f2565353d94acd11538c9466936548a1b34e30728a4650d4c56214a91c642c66b0d66bf47e93b2c4a2c1632c195a0c86915296324664a45582304868a98c9c466a25fa1fa7121a1123eb364a2262a994d90d22a52c652519a4791538c1c4351966bf445632c1419151074087e9ecca26c8ac1ce30d065455020e2cd4551b1951b2420ce226d322466526d190ca8c8426473f4dc95464658211625f0d3dc8c425ee979cc831828aa8dfb01))
(k 8 14 0x294b5041a02455e72123280bf54a8b3e414b0182879ac44549379a9632126f3145799291e682d15272b7ea5423cf38a83e64ab526a8a8c1a2bf44662eed041926fd1151fb3f9d9158ba8d1a112a34e84ed1238a8d6b0d409390a386c547e91aed11a8c9faa508d26e2a136a386ad5160f74522aa2bf4ed54b243f54a11e735888f0fd464ba82c34a521af911a0d232a3d62232fd2331141d0e23c589c458c360aa9418712324d51947889518a52248ac35fa8b0651fa38c563224c439268f0ca16471439ec9986aa592cd))
(k 8 17 0x46495434819f20859f91f038c9123ad1b20675899354ff3f23cff86a0c26d19194898692a9127cf3404869114aad421a8c9cdfe40d1b479fa6a8eb0eb26e1a8c91222473112eb1124f8f8897f88b47c6c5287166bf46691647dd6d5419031fa6a86a9cd2a44c24464e6ff13609e713987110d389cdaaeb4f852bdceb1033dd4a25c29666f784bf47bb560213f091158ca363f54a8b131529369779af47f882b55d625d030a3cf53eeb1fe849032f5d6892061f3052f5d701a183dd7a81a95fa04fa06911d68182a7475b546a9fa268d53f4ca3ae2e81a944fdfe3cd0152af632c1)))))))
(br 128
(br 83
(br 94
(br 117
(br 91
(k 8 14 0x1374ac7fd0c117157fccc95bcc3c4a6bfd164dcfe3c50d9f982286f14ec8c22c9d4d50d3283faee5a21a788c1329fc3faac1953212da1c3d127320e8b2789d23446a14399e67d0f341cfe7f994d7211fe3f83ec3ce63c49ca86ff9988b2872126f2b79c144961e4966610a9b1fe21f214b6a626d3e73a1839d4c29905474e6ff0e70d95bdc45432c0e6e83923a781966e4ea1b2323a92c1e7e48c4e4ee234653fcdc9f909a9a770721a4b53f8ed0dfea309ac852da98454a2892b465458398d6f3958371cc609564f13a428faaaa1a6fa7850e5a0e7439ad4cf10fe4b521274e651c8b9cc361f13)
(br 161
(br 146
(k 7 13 0xab27411d40a8e6e30ea64e99443d032d9867ba2487cf44e5515661b2b12d1961a55ab44aa0a7b87b95f3710291c35323dc7bc344aaad5a40c4fe6e8693b2351a6c878acc7d039b92d3dc28d599189595abe1a1cc8540d3a48427d6460a0b0f08760c0d5671)
(k 8 13 0x3e4194fe408973c68e3c64615e26d2ead0e6c128dfe950717987151982b5030a5d5a4ec7b2767cbcc32b0478956ad3fa944296a15e84c8c34a132d0aa7ba128556c3451932155909239fcdc9fa130d3c4ff428f328c7fb056a264ad132608653c55a7f52c7447d033291348c7fc7ce247481c842bce2b38ab2fc4c12f2d89855276427bc7de62d47fa5455a143990a81a74274a22565a3fc8fcdc9d329fd8244c9fc8d1f0d2214554251a4265b0d08d21e46ff23a8f897424c189aad5b350ff60838a04a99a47d1323fa96263c4c14365621ec102fbc656f3042bc61e3c4bf07908f14dc7fc1c388717fb063b05))
(k 8 15 0x157134347f9571504cdeeab8f82a8d2b5c4e1b3522a81a462469aabe2616b0d4541867f2a8d3358fa8c47d4610d2563e774ac95d4c48e1a55ab41eccb3508381923a89358fa8cfe01ea561a12b0d56c8d0327e4d4a8cde4626b238fa8d37250a596a0a48e4a26f3116a4293a4852d9bc7c47d567b26f571fe4ea8c8f8ab3d895275467f9ab048a878cd64648c9aabe67c851d9b91527467cdc8aa6a26a6b1167d829354abc6562627f0a3a2c4acade2af25a1524f9bb3e264cc3dd4a2551a2d4899eea5255372d4942435f78c5490a5a4ad3a133278fe469372108d1fd17130fe26c7f3091a5ad633bbdd561c434a8c42967564e29578cd63ef312b6189d20af10fa8fa04ff4d8a0a0451bfc7fc7420490bc4ff3ec155307)))
(br 97
(br 96
(k 8 14 0x3dc8cc0ca1a6b4b1198195f2b0f73fa3252c4951f52d2a44bdc44c0e6a6525a2b305a18a58c891a566a46425479a261281cd4cabb11740c4d626819ae960de44cd47e8fea59d87f2bc578fe4bd842552f5395a3ca1a6a1324492aaf12d4a90f82a5e560fe9510595a2576ff10f0739abdce21ef353186521c82974fe0fe8f52aac2ba196de9ca8d0f14a2964a7e88922e87a3e659abdc54cfe31a5e7612f0f0438fe650738fa266af755871117a19fa48d170f63fc4e6a651139a863a1a26961353fcc6254fe979581a47ba7a27550cafd466069d)
(br 81
(k 8 12 0x15483a742bd098aa0a8d12341d3a2648d20e9d82840b3c9d99f052a9c453d0744e5a2772d2be323e44da3283cee0a4664a7d19e83a467ca1a48d071eef940e3a47d0748dfa277071ee2a666f98289d4c440a5c1fb3b40b3e6a40c3fa0e67a048387f91a764a652063f4f925c8aa06cf206869ee760cf79a4b3512e67d0c8693afda588f92e67d2cf70fe25e5f034d82a937436132f25a0cb5926e86c8e131f3fd7695)
(k 8 14 0x12b1fc21e9d95a5c95abc8486b4ad194ec0c8191527a44a967640d0d1314369e436865ba5855274af9587ba067f4d8a54c42353da88af4b486c26872315246c55762bc9d2069585793b4b3dd09a19fc3fa6e4a9920610554cac9b4b8479158bcec829532b57838abc8aa0af11051c656ff5dc1c4e95e23576274ba2049d11a4ed2c7120e2ecaf27646679942a93b034389748ca57b895abc8fa12424f74baac256819ee464ba0e9d23e1962e2be46818af1553195c352afd0479e24ecacab028f2d90cad1e44c82a268ecad3a45d1309d2ecac8d3f5574b4b86b0fe5502acbb253fc244787f35a76060559ce3e9d26e8f85d2654a09b4e9571f7c9fc8ea6a1ec9ba18ab8fa5dee14b899ee7b039a968f4a9e32b579150296134397a3eab22e2665ef107f968224ba7f84cdd76f3)))
(br 93
(br 127
(k 8 13 0xa31ae2a4c642b714d5bcdc15a639787c92e635186b0bf2f28d055bc7c085358fb3f8a88b18c6b0c67d90905455530718215a425aa9b25a9e9824f5aa23446a6cc111aad9a93f354c18c9ae5e11f4da726084aa6dab51139304ca1ac8321d5a4fd37350d5849821ac7d9fc65461f52f25a99a7e196422333f9e9ac194d23eaa631a7ea35b91d4b490c660f2310d5b9aa4d65e4bd072473f16f33359190a6d50a9c3e6b2f41d2a2dc9fb55073060b2b)
(br 132
(k 8 13 0x47c0d7359188cc563f2f13f9292591d0c8aa86f322e838ad3047ec1c2d53590adc4d4fdb1a7ea39182bcbc97c549aab24d441cfe4da875932c96062d45ac95230dea50be3785f26cfe650fe99ac6159535352ea944292a9ab06de7379cdc45d1f7e91f5b92f2dc2dd4b4381826b2598cdc2f86b174fe39d0de6ab1469792f5b8a5a9f2f2b2a695e957e8579464c9942bdfa5ba24255325b9469b0af0c69b30932ada1853d372f23a92936438bf4381c344091a11283c5dfa50e6a1467d5b935081be94d456b2455319acbc90c1de61ccaf26c4c91a4d8a6d0d193ec840fe9fd0cb1c64fa53c146c71f10d47d43408654ccfd36a302dcd4fda089b328810afa69a63212e9b46a5646d5)
(k 8 13 0xf32dc8aa0640cfd4585bc54fd1fa6560890bce5b3714347dfa2671f40d6eab24615a7ec8e1a20e79a0450e2e79cd419519236421e66920e634ac8daaaf1354b4ca4856e4d5037e8c126ef325e19642b721e4ae3efd558ad132b70953489530bf5e24852340c4c95a8191f798ad2549592afd09538cd646f10438194f25a87d0d2f2dc40e9ea391c3479851bf52191b55360fd9192f48d1779bc42b432bf6470d06f9992145de65453526446c849591b555f31035bcd4a23f3310e4565e41cb73064251c8c485162ad8228c2b516a596bce6e50c568a57e91597c7c7e95b2b043cfe8621c9b97c0c06b97995fa50c52cbd5a242a55b89aa868fcb5472315a4c85522d3650d5ef3788f3040a2e466b28c8fa1c999e650c9094b959ae46af6a84d65e28c852dcd590c8c569464bc2aa7f4343c0e1b1d)))
(br 121
(k 8 12 0x28cf71463d91911347add161fb4b40c429193e9121133dd128f45adce61fcb716f310b781d0d57090f63f49d93b90a0a4ac9bcee0611f28ced13195eeb7459132b48bbf49796f330fe174fd97a9f0329e4dc5bd3e3a27b1d4d626f755a9422c45cc49b9376ac259e4249528e060d595a6f1d425132263c46ad463b1f7ba6c27a8ac4cf62330722b13458f79587b91744d1e7b26c3dc8347cad3a44d172269b12345e9e4c48cc5498871569934b89a2c4a91d7bcade220c4d450def233187f2362e7b09cc8d3b89a6c4c51a1a52a48cfa2327d40a2c8991d1f5ee1353f6628b4acadaaaf)
(br 129
(k 7 11 0xc167c4c9a8869f48cb3e77090fd1379dadd4a435354be2615a44cfab784a2c2333560a3a2b48cb041ef2f44ade122267b91230ab44264a8a88f55465909ee09f350ad4f49f2f89adcb49431acc2fd52aac98a3a061849ef3506b30a955a22a45cbc86a263c50da1bdc8a88aa047d97a8d6e9b)
(k 8 15 0x4e5153c446b555e3b86796c969070f72333e864e4ad3046ab3e6a4919e1233295aaf9cd46963fc456ae849ee609f46ab3c19f7b46a32464d60e23e51a3e919b396c32a1a6a9ecc62129cc35053549ccd62eaf9d87f9067d272608c10fa204ab158c86aa73233041c55b159aabd16256af19e84a2a4d531454f922ccf9ca8c455fe7887ca551512f50e1ecf86ab407d4aa0b7b22c98cad5f0725e10420a2e1e48c86be5eeb70f11e30725645cc4cf11715578b7a3f357bb55360a54d6134311d15a31cd686c112f609aa5b91e3052f3308b429f222e2a0b2850654593b39529312949726b090b752a2d5a213316a9350fe8727213d5a5ba95830f0696089aab4b75281fd0f356abdd5713))))))
(br 97
(br 74
(br 126
(k 7 14 0x274528b1a967647c8fccc40d0c14b093dcd669d2c408af3dc58ce7070735d9ef1f52cee8a0ca5d2053a34cf717669884a952f4355c5c4651126b1734e8a14b3d937114e8a583c0c276222bcab52857bcc57a3cab0bb8fa642ecd38fa2f3510715f1752d068b2b10e8a99e28ca94692b4c8bb40c81cae230d)
(br 134
(k 6 9 0x33d050f79da2ec915e5d8f741552454519764dc24a6bdd929920a34df21d669c165634d923e5053254652caf212bb1fc51a6d332529629f235d91f4add64c4eb7b8f72744de4695d460711)
(k 8 16 0x1769923cc12342ad1a2bc7f4782bd1a8f25a5d799833511e23c5d799831915e1ad1f969ee2772d20eaf3dc83bac2e8969747134e0e1ee47da65d79917888a934d33453992b264969ee69bcd5622a991437593343ceb95c442a6662bceb95c1dfe26687883c85d751075cacff2d1d629475a3656af34d1e1fe6d05d9ef3b56490bac8f933177438b92f26669c7e57453984b9761fdd687cadfe5d6082cb042787325e0e16c45d2b889cc26c96973d87c9194add67325c7584b9d7259592b83b4d1e45c4f519a41ee879a6c13cc87c1c83a8e763cd562868925c90b06960e68f1fc548edd61fea2ccc1c52e3f9530f2323f91154bac47de623e0ed3959753b05)))
(br 82
(k 7 12 0x2347b9331d0d62c64e9edeefd0fe4d817556f31093fa3d1a0fa815b8b714f7993260aac5bbc44d87f26d56495e26d14f1fde65b91e11eb74ca063a122324fe608592053a6b1e2558ab256a78f6f13685928502797ec0c8b925479254c9824dd1f44c415d681cade640c994d85da067bc74759dc8fa568988f4de3a4ebcc75c156ef9)
(k 8 13 0x2bca3050a8e2ac9246a689ac8c97a468fa571564c3436922518f11a695c35930310d276a33295e7baa41d67b974a31d64ca223ad6f0d1465b932f112b889323dd6e3ad46ff54c142333b4ae4a1ee465160e065476473554892b04204d62a4813d8a34dc8c9ea4aa2cac8ea8a92c1e0623a21e23033ac445d63ddf3451d60873dc8dfa1f2635b8eb51cd488851c8c51a229a96eeb408f77cc961a1139ea567f21e9b1e6838959cd82d3043e56d326c9592c3f9a695976b214643e565d1e660946699a84e5a72b5b98c7583d9760e2227b175e61ec69cac1fe56eb5b9071ec3dcaceb4caa60a9d)))
(br 93
(br 106
(br 134
(k 6 8 0x47490a0a4fd2aff12aaf1464847fa12a33f88d32499978ff2bc648fd15f430be9b4cc252b2321210f095a95a23e2262e2348191c252ad3)
(br 74
(k 7 11 0xa53fc91c2479933182fd9d8919ad4310779873a1d149a9a646cc55e3243cd4356cd448e8248e32294b3c8d1a232839f5934d0a6bcd4a1e74f50e6a50646fd84c5c23f3b4695e848518a529a0e8d7f84d9fe2355f3d2321367d6489b46d3646294c10c9a690746c2446abde62bc60a4683834b248da6c25a72122234e3e2349b21e60bf54a1ccd30e72310263578532327315e6098dff2b)
(k 8 12 0x23ab52944241b4b3316493329b2320ef352a343fd6e828c699860ced199185ac1da614b07799f44d4c94392119287848f32766b13b46c841fde6875287ea9443a355e0f33ea8689244041e8ad33ecf532af20e8f8c94fe86325fa468a3484476867ecbcfb0913b469092bcd61e6fd43a95031711a3e87d5293d1439e913351438bb4c2d5022354a9abcd0e1f460bfe0a474852948e89b529b44d93348cf352a344d8a58c93348e7e2332320ef38488ead499699f6429f)))
(br 82
(br 129
(k 7 10 0x5bcf44aa2a4be6aad06d282aca5676fd0a11f442a228d8a87d8e8a8cddfa8109bbce7a0bb2f8e94311d426872f5687b23af323aad468a18bf3f43c87c841763b2f5b8194a14581dcbaa160cbdfaab036a6a87255fa16f211325696e4dcbe3af1)
(k 8 13 0x23a7ed1487aac4abc4559027f8f920f1d908af3fe0a832221ff0f41d0a2044da5532255196087fc3d6e1114c956957e9cc2430f828c13990730450e4295add3e25b43256ff2871f7cbac4291d60895568ff4145592b7f9ec3fe0a1ff0542c1c4a91d3fdf2ad468559e31f23a5355582bfc399fe3fe4228a733c4a8aaaff82a7c8e92d2b48fc755682be56e12b2b08b424af35859194834393b2bc1ee12734ac5dfb331321fb07242b79b8ad26a8cb044863b071f24f54d4faddfe3f4b72b44aa65e32326e1d71f4091f788af47c57c148e882a3b373c60e1033b8fa2c5096e4d8b71b482a351d409e29f90896a3b070b79694546a3a8108d8e899c763eab7c8424af46c543290209e8d23ea19fd56494992b5e31d040c24d63c4814385366f094abf62ef3))
(br 86
(k 8 13 0x1d622c637fbe49796e40cff21a50d1f4abae2213579a868711f2de66ff08fd0d0e4abadf2ab1224395e1d64265f3525e78c76061ff354a8eb3c48aa5625f1f9a89fa1e3aff54840e22873ac25f338e83192f45c7e2aff7c8446072f0a27cc3c0df4f10e1174f4dcbe071d09b25ea1a1e46247432472f8ec24418a6cbe46ff1a625ea1a5646af1433c88fa1f4343887549234452aeb86a3475a3a4347fc55f221a8704190731bfd0f15548eb1e23acaf11b0986c8c5790347dd655c4486bfd2a99)
(br 90
(k 8 12 0x12340c91a062073f48cf9a1a8c78a2a449f2f307f6994340cd3a2c1c21aa30fab76485ba230d468434e28d0a940d46c924679a06b78ea6c968b78688190397a86b726ef3071a196f078e840a6af341d1a4744f9213e9074a9cc48d035b9157988d2de0e812865bc35930927221f2b1f282ce56e47c7d0892547d2dcc655a0b2b889212468ebe49da3a82cae0eff086d0d0e82881c7505838817982ec455609f359468121a9f90d23a95a850243512434fb055b9032064ce0ab710595a070720a43a8c8fbcd1aeb)
(k 7 11 0x84a644361221b0926cd651886abc8e8ca86b250e21c4453279abc958a29e33f83bac0c70799875d453f51bfc839e6266b728d077f95e4cca32562be43073cdd6a182a340c1a1c3c9fa564f8f327ea346c1dd64ac95c4454c1c4cb0446a8dfe15f2f1235784dc8e1275d0c4c89da467fa3e9b64a8c4c9fe2660675c461a132af21a9ac25fa95)))))
(br 96
(br 129
(k 6 9 0xeb2942dcfa56855add4b151d621da61a68cab4b5095cbcb2a555c744e825e73988a1459114749295a8ca573b36aad4afd)
(k 8 12 0x1131fa14a5087ea94c93eabdaaf320a2759244c0fa5d14b3eb263a89a1daad307987d69ad5921e71d1d69d828799fc799d6b75288787d51c4c6787d57bcc4e907424259924ed6f133eb4dab211aa2bc4ad5ed57982965705758eb047bae0a9911784b249e833eba9ecd50e2775d01bcfb4d64c5e12d569a54414d513aa506acac9ba1d0955bdde62747bb542ad6a4e817542a1c5daa870b52b676399561cc8ba1d21255ab09698a52d41a6699a96a274ff52c74465fe25b4387839a546d10fa1a0e9d9091d0da8f0baff0593991d11e7369a76570575a7c45a2a2760a0af5a94a73275e612b3f96ef723a4756a3dc87c153a3dc5ac555b135582ae872513b050ab56913829fc4b51d2269d828828f395c747d5aaddd625683a7421cab5a9054ec4c43d134e9254b47d2571d5abada6f9))
(br 100
(k 8 13 0x8b57ab44388b57ad48a88aa35165bb5416ab722a22e1aad878b508b86ab48a91545b555e9b08ea1a875195a0b52b67709092a74b53c9469b5bc0c899468190926d6e1164b43ed15f2b5054bc55b153f422a0fa4f95a345095a3f54a2468ad3d134c51b1745b555ef312550d4645daa83883867d150388ad45161aad1158692a48d1545b562606aa2e1aad0f38a8f33551515b039d881c9467bcc8ba07072421f62e4561ad5a5ad61221aa31154593ed51168993e44d52206f30de34a5ccf4a84a93f2313e510458f28d25d2a51cec4f9524ab3e1aad4d879ad428e2efd24628d434ac91a0e6b8bb544aca35abe456aa55ed3)
(br 91
(k 8 13 0x7cbdc4ae0f050ab86a0a0635aa1a2a486a8af982cac888b57c89cbe60a8b3ec4c56855a056b0920e898a2c365644495d344ae22512ac0e654d0e1e2a60e22e2643440a1a53e8a7328aa995c153a1138e91388c347baa55a3dd0511d416574523a0e32b82aa440a3a8888e8faa2cae0b0d22623af7799564cd1328b2b2562732ba29f60af95abac3dc41d3a2ad4a43e1a8b8981ef3b86a43090fa4e87722a8b86c4da6d5)
(br 105
(br 106
(k 7 9 0x10e3ec4d0910241cfb1d088a630720ea14387d44c8aa0f1d4249599e1ac44cfa8b83d15031721208955c4d0e4c5234d891c2443957134583ec4c9fc74226770940c344c5158b8f71028784923455369f)
(k 8 12 0x55c0ca944c54bac8690d23d260514bb2b4784793b2b79bad3e3ad5705146478ba3ce7610a5191f1d11e5193779bad261ef1d3ac75a3c4d89d75bcd3e4351d23c29e9ba163af355be44ed5e47dd647467c4ca188f4fbae22257134245792b47c74eb83853d2b8a92b7c8af83c7491a3e48df212d3893a3ec141f62b450aba7e8b1d95bade68115e75886c4e0a0fa57c4df215647c4c9199e5786b1ddd7430eb4f9531d56842840c5d033895b1d12b75a3a23c579d681a2c160e2568bd1447e6a7cbad090fa1032b45c4dc0ce22ad5b1d79823cfb130f927d5647d0386a6caf13a47c53869131e71fa291f55bae228d))
(k 7 10 0x4b5534b51c4c84913425461ab2b57bcc41d16444ad28cab899253cc8d8494b032064354656881cf4ad79a3a11e5590335436221e72b82821b3547686ad11d4149aa5656819f2f34691f23a475f2ad08b8ebcc47e8a86c4552eb))))))))
(br 137
(br 99
(br 77
(k 8 11 0xeacf16e8abe425cf92861d65acfa7b244352da790d4b6ca5062abd0bd9691d4b496d0e9ea522a529274559e29443c548ab3e82d522aae83ca94c922ad53a88aa84c91e22862ad543887c3496a1e1445b21cc98ad055d5ea2c4b99e26a758a86d5284ba9491c348689118687350b664c557a26b0d40c98a6a488e21d593156ac241fd4a3e4cf51481a963a3dc3ca3a9ea949ec8c9c83ccf64ecf6a847a3e50cbc21e83398a8ff4447fa226d12a2bb276ac8cf925f150c94468a4452a4e5aa8ab3e1a99)
(br 85
(k 7 12 0xd686a5c9521a8aa647f8bd3549a9150922ce24248b3fa1c2f52a3e4bd9aa2a109699fc8b6a82dc7f33e871d0bd26686889f30d13279c544c61e3f99e4c4cfa19314556ed54185ea3a6a9f31f11d355a66112f9aa2a5654122a67cd5ab0935a446a90923a8aa5a2071d4552d22a8ba092f25a8ac7ca126b43849dc22a126b3f87f10a7712e429ac8fa2d6ea5)
(k 8 13 0x33caf07d6786f57cac17a6ac9c67aa4fa15ec919231837a447d38af41be4ea53591d15ec92668ba944494a4259ed50fa3fcee0ea7d47af616a31aa11ed53e87d0cf4191eaf64845497359d56e55d4306acc4cf3596e9110b35a5c57842e6a6b488b59ad0b3ea8c858de16c6ac2cfa8f5e90b15e5b4cb4c182bd23cc6294608718aaf632182bd08f8b9395ea96164d44d5ab09085d2d452635d8ebc44c5e32d10e648c98c96f157985bb548a9aabd1321e2d55ea45a68b)))
(br 94
(br 85
(k 7 12 0x1224badc254d22dd4a7703dd1f356087bc34d51ee60cd5221fd4b170a9a965a206913cd2f8a8f34bc3ae9e2448525e1e16e294fe14a7787a254f30d0c2252e53d46699ee8f9a84bd2e429a41fc97a5d36612b29186c243f82dd0b30a94ee4bcf32f8a514b2d266879ee0fe5ba96733516e488be2350f158f81fcbe91868890a23f95336a451e8b)
(br 105
(k 7 10 0xa1c744dcd49686b11a8b20e9b8a88b9abfc2bc914a9038e9414c47d8abc44aa3a0fa45c7445bfca0ce62a0d2504cf489bc8b9aa3c8a8919aa2e12d3244d92e1ed5e619ac244b95f17a1c3442c3ba067b22d221a43b91e67a454621a95a0691132819fc869154e6628b4d89a9ec4e5064dcc4519367d12a1ed3206fa0cd5226b1328f22e84c355ed5)
(k 8 12 0x434425d67b884a5c9abdd1e6a87588525def4f12e429ab0986a6c4d612027d4d4b2d454fa49cf740c48c5c8aa6b091278a9f51e3dd0345d09869173dc48c25aaa325a50e6a1ac45535aea2c4e543aea6dfe12398a545191650656a5098bcd4352c743e8f345a5715788ff256a50f352c74305464d8c145cd43d9464d82d8f34d4a3190eac945c551e50c912348f22a832463c6628aa2c08b289ae4667846cd62aa313145893cc6564266a0a238a2e2a9b6a8a31153ea6c565359ca5e8b09b3ac4d9866a26a8aa6e5e6ac2467c5e1aaf1ee579d624484a5c1ae4e309373fc8ab550d95abd363ad033fc23e35a965a1ae2af109ac0ea67888ca6b039ba164d485455928f2069cc3423d224db5516b7)))
(br 91
(k 7 10 0x3d956d30f64d956d50c987a0675909156445d6b569c341d679ad4c6f9087b54fa115476ba2966ad5479f22beaec448195e43d034db249ca062bc87857a6eae713262ad586a2c264b54991622c2663a8f758888b56498c47e3a9a8b522e1a7523a22ceb8aa65a6a9)
(k 8 13 0x2544551ef91110508be35cd65e47c76062948b273150358fe878ead5f2ab1265193643428d1e4dad4c6123a59e2d53e425c97c553685c35161368bc3447936839e71554b242229b2be1a2a51e23b032bd3221b1121a446069b5584d9570d137036a881aad824351722e8a87d86a5c958d58182d49ac24ea772228b86a6c86a2eaf64b4c28d6a8b9527c8953e47c91554b24369f2548234f954a8c51c0d0e0d34de3aa93e5d6b5478a5424f923a7cad5562bc6d6a8af1d650e071d156154af1574375be4519566990e34d5e18ca92baa8a8a752b2a8a8a9975c44d5212519a634c57a65094db261acf))))
(br 77
(br 99
(br 129
(k 7 12 0x1151ab274746a97a9199243c793dd4b4f23a53e4653e5e24664a2269cc52a4c4d5097b251198c341fe56a794f9ea5f1d3c91d7ba647ca5e03cd7e86a7d2c95a8691cf495bdca1a9f2f8e8698a527d0f2aca9a64f34b0f247a6e55d513f8bd265772f246f798c9426abd2967a48dee21c6d246a553c9a96e23a7b6483dc951d52d0e5f09)
(k 8 13 0x12a3ca94418f2991aa1449528c28cfa84b3d4a0faa35e91f4350914a14a92d0d7a7d439253546a91f8aa4a86d6453e873d11f53ca32f25ea1a1a434f9929aa790f241a5533231aa4750914b25a185d9e2992922866aa591931425250694399e262fd43484c9533234a91f03cc752d4c931325352230d92d0c7f84ccc52a19e3ba64f2295251aa5750d929e43f4d549662958fc8e9623abd2948f94a8b14a23a93af63e5792d49d9f250a5356470951c2c5597a3549909933e46434fd07564933251e2d58fd2cf2324356b264a6b1f099a1bfc678cf6a9092131f5e93147d33234a8213233ab246a9923aa46cf0cf1ec3263a7fd2e3e0f6af33c3e9093a8f71f91af5461fe1ab3188c7c889ff430bd2ac9933e3b2b0ea6787533daa23f1d4257a2134301ee3aacd764b1f4cc8deed3))
(br 94
(br 123
(k 7 12 0x28c33e4a286b77fc8c9a8ab3c4d5085bc9e26a9f43c6569ba3e3a07d23d9f3750e1227eab8fbcc4788f53e123550d213435bc0c24675cdcd58e823ef18eb553225aff4d49a9030def16ac769e40d0d23ad521e3ae6e48e8735848349fc1fcd64fcfacf19e8f1358faac266ba84a868fb541be3a9ac364ad3)
(br 81
(k 8 12 0x8aa3af135493a0e81a473123c3c4d569c7cb292d528d340d23246f18a8a9a7f2340daa12386b4c938d38a897c54a596d4c7f9156acfd03a79f48394f8a9078590d26f157590720eff0ff8ac7c7fa3eeb69a2c1854a698eb57893d4c8fa473f6790b2a6d340d1e22a819a5aa0c2349952d1d60df23699440eb2349da681b261b2514a4fd9e1a75340d1e34c8aa6b237f89bbcc4b99f0b2a69fc8d036a8154eed340e1a434454aa42a3c454cf318d233caad5488a533c85907699154d646ff0af33d15468acc8ceb40cca077919d50364c34c309)
(br 74
(k 8 12 0x799a7273ac69bfc2bcd230c243fe5a2acd5928af13569bfc488c2ab24e928d32ee46d584d0c2ecd340e4a9190b48c3f49991aec26646d3788a194391bacbb2124560ed37f834cbb91c25276a8d312225cc30955cc425d563c4d53fc308f13fd161fd33235d8f13548abfc0c2f12ae2a9a867d4e4b5969c7c263235d85d9a68ba78cf246ac932bb06591abc34893996b2d313169b264a03bdc55930d0c329925f1ec7f8bb91baca39770308fc8c8fa5c7fbacc21ac96c7cd264b4e130d)
(k 8 13 0x7f91d4d525a1bac425fe869e26a845bc5270ca615799e2128d2646f2561bd163322a6a8d59283e91ad58498d77230f1759564b4f1212d55dbcc4d4c98484266e22e9e6f5dc0c4343fe1292d0dd619e57d3c5ba2d2528653e1abb9192722ceb1e26aaede608b8aa4b070ef270774c8839bd172310d1e31d3ad162ae4b2b6983494a7f21a6f07137b4c84aae073d1d6818970496872386bad9e47c83ab28350c45a129f915117357f8a9a65e222d252a492a661b232628692383a863c4d52470d97c0d7687))))
(br 93
(k 8 13 0xa906d2553552c0c2655222c9911f43ad5f2ff11d22aa92553224a8ec0d4af11164c88fa664e2132f06d979f49e9114744ac265f4381b544bcc64994343819f354be12149979e56a7726e40e5e4449acbcf201e5ff3597c8d0343a2c50ceb84a551a2068708d84a54498a3468a2910c647d23454af33d1a0de88c0d0e796a826eb74be4681a2c97837c0cda40cabc8d0b0aa32add16792862d5524bcc625f234591148ca1cbe06870d591a22369437c94d27ea5c45d624c3ca632367a55330d)
(k 8 16 0x40ca912aab1373cdee9f0955588f2ac8f9d6f74fc443dd038e88f23e9f2566a2960f29f1ddee47eb3434bc758ee97c741d75f0eb4faacf31186a348e84a9ff111531d95898c451d81a1a993e40db4b8a9ee055d662a793de1a2462863791e6d27c778e89f9e9e48ea46f781b544352f11d45bde06b708abe5d681a5e125455f2eb0fa86c0cf222c9f1e63cd161d74348d3e79116a3578a31f254bac518a93e5d68f4359e33cf32644ca2c3786f33e1a4c447cde3ac3516524a59ab350510c22f90e9667c353e79091c24ea458869bc869d552a32122d50921e40e1325a18cf22af13fcd59894b8f90908fa4697849d41ecfe1ed4b8fceccf86a55a6c9))))
(br 131
(br 93
(k 8 10 0x2bc8d1153f62e3f606a506b468f3529531d21296a3a1467d13251cc64a1fa6b2167ecc54352af4206eb4c8f340c4ca0623efd8ba554a48d153ac8f861988a32662a23e611e69996a957af108d23a8aa655216b2d7c883246699ac8486b20e3e952131d022cd6b79994b69c557aff12243835bcd4a5786d10e50e5f1d1433b8a521c8d35c260645c35c0c1a66b8babcff1e6919a63ccd3a28a521d4381c252a1234553335abc2dca6a34d65742be474d4a90f0922a8493d99bfd7ad5)
(k 7 10 0x3ce229511f173e43c5d6799f254b24479fe455e26a8a3494ff3c5d627a8328c42d06d579af42f5e609db55172f819032a424b330f345cf4d6bd75adc35606212bd0bd8591d17b0921252cee068f51b3c488479ab09818c9548c94a84bbfc7fbac3553247abc22c45c25fe1aa7fa0c6a9fe6b23d5e9521223cf1579253c5d611684c741166ba59d7157fa8d7ad3))
(br 71
(br 105
(k 8 13 0x1b48e8f76ac0ca58c99dc3442cc992a2a6a8a6a7725355eebd11d639562a48b5b892b1d3223a125a59ee4ec76a89a9357bc64929ab1f06f8f92d4d53b4dc67cadef1d1030b72b7bc9d7a911825a885a761d4d53eb24649316aad61a2449922c519f425666a5a2a4d67228ca59adab1f09a9a557435ebfc1ad0b5e90f42d8e1e42356a9595abc60992458469e4c917d6a324324beb5a18b55489ab243ce3af72a49a9251a59295958f7286254be5794b1ff438e8a587d17d1b1f88ad61aeb)
(br 117
(k 7 10 0x4693f3540c8ea4af916a08d5ac760622c2363ab57caac47525455f21eea9126319e6f95bb2413f3540c4de4e0da4ac9ca6f9928992569f2a4938faf964896a3e95a7c2366a88c3445479a871d468951469f1826393be488a6a0f31d18311a1c0c499467baa56acf)
(k 8 14 0x4fb041fc8ba5af457a4c0a59a93e4ac5d8224f1714a8489ac249aa964e9f2a59e12234a947f88b5288b45d5ec10fa84b3d7a47c4d50e99c9499c5c52852bc50f1d12f092624259e6094a212cf0d2889925eb046797aa59bc9c6497a52a86af63a8c3f54a26a8d2448e97b090fd3697a45a95821165ecbcf75b828d0f1d22e2564a5ea952b6792724f0b63c0c4252722d2222cf752893af42768b5ebdd6e12e0fa84af547271f25ea56f716b036784ea867b0f7354f64551603926a55a59527b1470b43c744ccaa7b885c951710f1d22e5464b27a18969eefd28655a7843a4f0b518853c44cec71d4ad4f45a9445893a8e1620643a167ba1c258e11945cf6bd11d45d4b117a5c2c8ca228bbdcf6c70c94587b638c74a8bd32463c745e993197bcad5ef3)))
(br 143
(br 65
(k 8 13 0x17aab31c3557a6388d294d51fa3551abd266c7b58f914a559aabd1273f63a35612c7a1aec7587faf4c91d69f6988b5587fb4d8e24aeb3fc6aa9443a7631cd5849fe495d76b1096a9097e8eb18f2734e4a1327f1ab0b3f43490e8db58a521a5048d6ac242ae4a0aa9986bae87595da545592a2ad3e7c826a9f75b4d923ac75c34d5122494acc34f1758eb7f8ff1a485a76916ab4c7f94a7993f1850922dd6ab5e81a5566a91a52a548baa47e935ac9093fcebba8eb2964a3fca5558916aaf57621cff48c5657a489fed363a8c27d561aa9f276ff3ad920d54f952d35b8326121aa3a9327b7fb4d8ef7)
(br 53
(br 105
(k 7 10 0x16e6a9930d21a28daabd146c708b956955d888aac49d464252755b558e494d51564bbdc4aa4a505ab09125ac8f79ac9d7a911aa5b8a325c8b6488ea12ab09722e8a8ab244b83e9d546d56389722cb714b4b957432869992214d8a9ab4b3e8c145a8d7aff0f14357a0fa246acc364a45af546eb)
(k 8 15 0x3ac85a962f4f39384257b0d7589129484bfd8ea314ba18912954616ac112724ef752af5e6ab06310d476b32718e4aa942652a3c57a109266b30d31bae8615652b1cbd18e1feb75ecbc758ab2f52231c5ea5d4a950ff438eb1f28ea127584c96a554250f59a196e21c5ec24ff17aeb9798e6610e4d5d6bd0bd848bd2349975c345288ea94eb5ebc422cb77c92a13345cd4b75ebfc12eff5e8ff4252ad59183c5168729421e3a93be43c54a75899a94eb97af5e61567fbe41a556469aa1e31752a543fd5652b1c8698e235aa53c639aa91c253b49d2218463d3493cdd4a26b337f90d3fcf175af546bb))
(k 8 13 0x1fe648913fd7a4250e1097fd348712222d2530af54aa318e5290e07fa12615ea95460f9609273dd7aa579aac6a8a35e85ea5418c6a9bd7aa3489633cc26653638ab7c9e431cab999e695093aad8e18e78d3d275e9f2a35293310d25ef131e3a1fb0d31e13230529f4b58e92329613432121f4b58e9092961629666a31e26abcd0ebb21a6387b22dee18ed524a6a982bd518d517a9512ef717aa34889528c4f89f4a85361b43519ec469924c95b4e57a8b17a86aadfed310d0f14aaf4275ee3fd2a9f13564935434a1bfcf15ea8da621ad31257cb041850922d2a0e2a34390912a61348a3092985467f52af55617a50d0e51c345ebc4888a52d5f212a51c95095eaad76eb)))
(br 149
(k 8 14 0x33c45b1cb7049a074f97a4ebb16e0d67b8b71fd0b98a2d8e1034ccf233d174ad8c24d2311b03978fd1ab0b4ad3c639ab275d89342c63bcc4c94235c0c2369ef726643e2e40c6397695206793dec62dc5dc2e9f310c77991743e7a0f2c72ed2a1e6c17bc9d56a50c755bfc3ccf116b0d4f84b8935ac359e5344753af32f44c97b2f5b8bd14a5ebc45b91a2359e5ec3576eb0649aaf3578495929f758ab33cb7116bb5288e97c33d0f5dcec5e98f2706397ab75dbfc7c8a55e98e69abc699766790d3fd7aeb3582ed8e55af455843ccf559ab355da945dbfc27de66785e90d67c94995dbac1fe4961a78af5d61259a8df0d3c443cc2d56988d1fe22e8d868488d30f6acd5762d6bd638d51315eb1de6af4a8ab15ec9081a2daab7079d3d6e678679aa5bc755e7fb1dee83)
(k 8 16 0x17aeb12779b1c4d49399c84d0d7a63aec5d867aee760bebb8484c446c2646bb578d32edfe17a4966a7faecaf10d92b3dd62ed2745c5db54858bb918d32ee2efd10b998af34cbb31e12939d7251276992708d91c257624abb75c36b2950af17aff0ff868ff2bd6f235d8af17aff698d52dc5bc260621abb33cbd758a542452a845b98e7d3ade73d10b34e2e27e0649ceb7c8eb33c85878c2d16af648a50eb67a548baa576276579fe75cd52515e7f9d66114a759ff090ff2bd16214d592827ccf85a94af8b8939febb378af2443fece6984cc449d4a759097f8653555e6b22e2bc9abae4a12234bae130d21a3adfe25b651a72532885b3daa7d5e8cf0de5599e246bb43c7410335af5829f93e67c24af63a8c819a6759035581aa9f84b4ceb6488b2ad8ef7))))))))
(br 105
(br 134
(k 8 15 0x29e97adcbd08b33c952d51a6a92533d6224a5a9dc9499e9564891993255e8bd0b546992798ea6c5e94229ca324c49aec12e462fa2d623542fac46a962b707b4b9761aa795baf5220955da34cf35448e5267ac44a5622c52ac90959199228c9548840e5e6f0ea4694540cdf2358af5370914e3552a42406ba292b598bbc57aaf1aa64962136b14c57a2228d354b12225c56248adc42e6247c96c8d0b58af5161113a8e2a32556a23498b544ab2417c95a588535445a5522bd0a98ee9b22ee226cbb22e5222ca5aec4b5aaa2a6e9b5eac612ff01dcd2a3255266a852d1a790ea22d1aa3889113542d4a7a69374ad167914eb15b825c78abe2f5911f45896ac53184bfc45add7aeb)
(br 94
(br 120
(k 8 13 0x2328a9f44567a9914b1bcd7171339481bd4a4bd453e90b1670df6b35c8d17499693d11f4587d99d262a2ec9b28a85a2e32ff045a8c53e92978f8a38b8458fb2f4ac458fb3d09b5287f9ad1f458fb498abac5793626e321bca09f43e91e8b0b3d055f2b12e1ad5f1796845a6749257551164ca3c56541a49f62b1313626e92294af26d2a898a526c6306152857a55134c8cc8988bc6d46296959ad5e2554f23e89a47414d9bece0feaf09b3d89726d4a6122a859764b9f4579366f2f8899bc3590689a656e3547d1aaaca2644c9535522ff23e2de2aeb0a3968791862a89a94389235184b1bc96c8d2a89a6d1731)
(br 132
(k 7 12 0x12a52d244a4ca7f82bc9b92d4d03478952ec976a826e526522aff12ad530cc4928a2d25fe25c8ca4b5340d1e1364596e92d2ca9a2e970ff25479a4aed036aa447f864bfcd614a6b11b52a5435bfd7623d1b159a4bfc184fe475feeb51b04759157f84c5aaeb4b817d22d53fd7646c2b89637a46d526eaca462472d6aa2aff097a29aa25e4a4de2b530d537c0d36b1)
(k 8 12 0x989828f045a2651cc4c147a945188f899622269b9928f356629b12b45c85d4e624c5aaaf2921367f2be82324b79882ea6258a5c9b2ddaaeb129aaa322667d10b358fa47a3e99a2e921465d9f428cbba483cd251952a2d8226e388b128e167d09b9ac9ba9a1699119a984dd4d33388a30d74b44cb185a2e62ff11e23c8d8a347cc54a08fa0a8c264615291b378a31164ca5647314d837cc55e292989ac989842ecb798962991458c8bb11f52b069247c38c55234cd0b98a2dfefd)))
(k 8 12 0x1133ac52a4a0af9493331495aa44ceb64bc45794afd1326a962898329e21fdaabb4886a9e2bb528b57584b95e5db5475c5457bf41ac9611a52933315791549425e4aeb64bc52b170af15e26d929515e8b96f1312d45e27116a8a34ae3a2564aabc136c9519314abfc6aa225b857c5d92eb193138aaa425e6d255e22831b23e2a2eccf7e88d12aa525e4aa64b108f88ad4255e216b2946e2ac94d86ac45494c4222b54dcf42f94ea786d0da794dcbe3a12a5f26c88a520c94dca64a16b3d4be3a6512f254be445368f12a525251bd4f33c92a4637a6d622ec4aa6e5ed5848f104a86f2ca6ca0a5e7d78b24a59e21f53a33cb747c4414a8fa08b1152c994c5429c9b8d8cf4e8b51293dadd1f1d0de478fe153115a8831ec2451e8b5bb562703)))
(br 93
(br 134
(br 129
(k 8 13 0xb529cb709587a3497a6453d199196ebd0ca4aa4ab14443f96397bb49782a2ed3892288a150e0c69917a6b12621e7176a228728c32922928ed444b753cbd371d0bd354a8bb4b19d895a4b3f8884dcfd0f8ebac8c8999e854636ed474a8ca67e48d2923a94cf476a3a546533f3f99e1272912aed2f4d50a1244be4dade5e21c94a464a67e7f4bccf58c245ba5233e22544b7212285fa18c87c8d365bca45b9512a32318d37114c88aa64a8c9488a4a849dc2dc9e0ecfe8b589114641fd1648d335116291a229b1164daddaacd)
(br 145
(br 132
(k 7 12 0xed3e45e8fd45894da52a9915e4d91a8c831af5fa6103bd0dda7c87c9aa518af46a542bd1a8b12a5184f439dea271076a4a8b087469dc952b8771463f54343be47ca3499329516aa44235160ea9b3ba84aa848a0c5f24a17c63a2a1c33cc69b5e87f11a8726d2a4646aa44ff2aa3fe8a8d4585f0c232a448c91a32a1c4897a32a6ceeb1)
(k 8 14 0x19e8fa1c0fe16b3d76d450f0f19e1db518784acb4771628b1624c92d5e8933b84aa64b121d167f029e8a92af5fb2f13276b3c4c94e5a843af64a22ca72d4418c6994ac3e629b0634c8b75a81fb633f9064450e1072b18d36994a87f46cb702fc2cb726d3258bc44c94f58bf516cd14287871285fa264bd2a287bb4ca43daa4c4cd1162a53221c2667aa590e8b7689b1333d14f4b22f595ed144c8cd889f3251da29ced468ed5e82f8d74b13131a6d329578abc858d5989620877c97a1d4952e34558a2ca292a991325ea9dfaff))
(br 81
(k 6 8 0x870a79dc7c4d9fccf11d439363f99eed0cd3f99e7fc2c889da276a722295469621fd5924aed3fd7aeb)
(k 8 14 0x12aaf33488baca711157c5c28a8d284ebac96f091221fdd617d5e10b1d424eb438af33c8799e7110a43cf25f4d848994d55389111b57cc5093ad2aed21675a123ac75c252a27685a44873fc29b098ca16eb588d5116b1216991164cadd9a1fe3ae222a5da8722e2229b4c8eb24408d57c6d373176861246129508b25532cd19a7f83b6127f8d91f131245db197588bbaccd13245bfc7fbb616b1b182c5367599a2624c622eb3352a990eb2be7a66a9d1716216248a54ba5bc24579363549b4250e26d094a887a7f09256eb58bb6868306796a76a553609945e6295579fe33c8babc535257cc242896a33cca0e2488a2eda1c76361fd1d2bc4abfe163b517111122ed9f9dcb12228b876963178c88bcb47f95f3185a55d693))))
(br 124
(br 127
(k 7 10 0x4cc8d8b7998b791843cc56b2d0a742646304a116b318dc741475f2dc10f5546947318da46ed14906346947550c73d99899cb54119a2352a51d2421d13318d89922ca7046a2eb295038963755652a2c4a152cf4a08c62f4957693d1c48311a954c848a543288d4aa1c258aca1d1a58d4b9e9c51625428d22389826553d5646fd)
(br 120
(k 7 11 0x3b5250a392a942474b7688fa54a32462263622e9620e3e877e91f2467f08d2954e4cbf491a0651c940be3fd464624c878dbb53649491bb44942ca5646fd57cc43cc7994e9b529114c8a55b888a667a26498a95facd)
(k 8 13 0x25646fd3b5254743b52a5aa7a48eaa4cd2392c249196ecd0be22ac6388a1a4c428b2ed4383896250c0c878fd494ed2d607314d87ea7aaad8caa9c47e88ed0cfd4993d555da870b54985aa4ced818fd5552591a6e1216ab7669949685199e9b928a513665146b510357d3725162439232953228d4efd14b2c4fe1266550c51d7c31b3d3657bb662136b52629490f2bd43918a15ad541233291a9598843c8d41aabf424d6a9196e284657ec961250c24c328aaedaa95510b4313b4feaa556866548876a13556083cc949911aa72d41267718e96ed98a1c5389b3f89b67a8e3a14a67a6c3badcaa86598bf59b1b)))
(br 129
(br 106
(k 7 10 0xa0c5420d63190714453612588a6e5f1d2a2544b778941524a98e8afd062a2c63213621cb25492b3d0873b95135895495372f88bac2de928c8a526ca6a76b708b5bca44dc65e22448b2543e96a9b88b343f8c21fd2246682445511431ad23499788b255116685e92b190919fccf35877a1d256309)
(k 8 14 0x304b143c24cd084cf5325299a5f1da2c5315288526e3a2c494a8276a54bd849fc5291d27a98bb5094399acf026e5ea5a092f1623f47f26cb752d062a14b15494bd848849fc84cf47589b98917456132f76876a1c3363a7697c26e3a1265290f1d3b4bd848ed589fc21e3a8499acf8d82a30f91bf4ed0a34d8ed43c7450aaa256a217a4abb6861fc5e97d370916ecd94994468fd4c9235e85464b2f7688c84da1e8dd0662fd0fa0ee9b98c954a4ad2f1da4c8799fc97a6d4a4bd6f25758b70da9b46426cda9914d92ac4589251d4995bca41f64a0fa25686999ec459af1))
(br 94
(k 8 17 0xeb4751927f310a35295e2bd8298bf4a188cd0d8245d19495623b66309256526b25ba460c260abc98c25db29084a1c9b2bd472dcc6418a551a46958af8b89fabd0904da0cfe6787f33caf32cc5db1b0758b198d1c2c5375979808318d2b432dcc3311362762fd26865ba44a4a3227ef348d36b184b543b50951884c6c76827c24ed43a8d23b38b11633311984c8d16212d51da53ae691a67311fa455da56612c13184c56d8dc2451a6628e171516251c667e26294a54b115594bb656ff115a4a320c6a2d0c9e9458cc8c4651796bcd5e2c51b28c22ca796c8c1f4c61fb1f45ccc99cfc27b234ce5a3b6532b7f87d264a74ac294fa53d25170a71f69315758a712aed08729dff3309b4a8a1cae7a830991330b4a9da25e4aa96af12a9b6a8a0a55fb230fa48d4e4588b8a885c567e2be2ef30fa539da0fea58ba8e62f1)
(br 84
(k 7 11 0x256ff13212679bc55e15ef175853a3498a641070b98c45ff1501652b2957846ca5fefd03894ef394a361152d6628728d2b7fc741552d67e872be3648c2be2a8cbade24551912b2b7fbb44887746931459260994d9191333157bc47f898abceb9fa2f114a898bfc2d5267fbc4465292cbb4768b575a67111da88c5d0ed5)
(k 8 14 0x5891a334af26d32f12627f9d6ed1da94bf42347fac466a629978866a64b129494bfdfa50ceb3fc679ff3176a0c253237e86689957c8de23c4d58884ce16d544446bf5fe46cf135498bfc6a9154953178badda630be1e2769fccf4d894932f104da65e33157878bb4448e22c9ab11758ed3f5fe931233ccf1469324bdaa5888aa34992c497962d54883f646799ab09438d53c458a0c7886b6abcd4a262928d58c91f7ec8cf3668529ab233cc831193f6466b579093b43addb311233cd0e6686b57ca46795e0fe6795f3176c6c4653179883889313ac98c25dad51061471f3ce6235442de6a5669191fd310a56aa231f7594320c6b57bc52b17))))))
(br 103
(k 8 13 0x7c93a86848af4868f9899fe36109456a646df31357a6c13626e52f98789d09b4257ad557bcc3063a8499a334f606ad2ca49da292fd92a7b1b43c74464d64650f09236548ed4953a275821fca95ac4d270308f8d8af44ccd4a95245ca59370921729054d2c9b425e685a3c425253193e4950927657854a3e2607531cc536eda99434c62f1b5e85eabc33562424af26ddb1b8685499b2d23a92c249292599c4c424ed4949e24b1326e721fb0924b13086c2498bb4c69b428539da9b44d5206faaac43a90a4ab24b566c6df2043ca50da893acd25286c243591e4ec4c4385496e264ed2c324ed4392a54894d1c7ea12a5152ed478954e9511195ec2442592cd86cec848956689109564b344a91ea59d8ed24a325095e952a74382a62b414950912a5e952ed89c6e06a3)
(br 91
(br 117
(k 8 12 0x454ed24c0f34b2c6228a9112c526d5162798ff35622cd23a8a8ed0c68aa22d58988b1171166aa44953a263257888ea6258a3c4cd16133254ec444464af166899a4acd11f131622125f13a8f89a4c1b463978cd1e64a9b0cda6936079979fc5063288a273347a2dab030c64594309ba5c0cf22068b5881c4b529c98a663a29d2588c0d9b0d1fe6a84d91335b56823fc89b56621ff311168dc95da524d51136aa44899fe6acc61240e1a0459ae6679c5422e5a1da9b2168b98c4de2bd)
(k 8 12 0x113045ac445b361a5e91b43c8da1ecd0f18790f4b9094543abc478a366b57af6269b057c95f21294588b88aa4958af4d87f45be59a1165793343c4d916af98845c4d228f15e15e87a2d2d89bc57af31aa9781851648af41228b978911228b58b56121e21e33b4790911f3b6aa2d4a2751b244495298d89d2449ed511e29c4c5199ba3cfa10f1fcee7d2225894a2bf4948a3daa8b898bd22c425134c4ee4f897a268490daa791096aac5360f19d96c87ade0df0f10a9f53a6c94848ca5f21fe222c4f90ca4cd258cc453a22294929aa9293e662517884d9c4994a478a52b10b5494a74dc461a222465627d2a4889376f4787f16252612466227d09dc952978d54489622269dca5e226d1388a3c10d36546770d6aa2d9b03))
(br 94
(k 8 13 0xca6acc4c1106f1131091306a7198a9257c95318447a44c110b8acc5da24745464a2a628cbb4319234590b95cb43b6171578c4c137316a84dc95da44c7fa8a28f316ad0e1250c0d530c268685a0e1a42d4327a8305d9890b96c4de2eb08cd1612131459375315389c2e2a4c444e63191368cc25aa2269ed144aa2e8c86322d2b2631789cb497913505599892f8cc55e2f307ea16651e68da168f989224650b3f58250d0ba58ed3f446e334110b869fa7124a3b5252951e91306723fc8dbb475c350b3088d9d6ff236245e68f11efd1414c5da8b9163b5171223ca2d1f0b8a88bcb50d4543b4eb86d0c53a2e768a7c55173b626244a58dc643c92245a2e1e5da53bf4a0896a83491318a91352e5b5d4351646454e273176876a3c436966b8bc2de2a3)
(k 7 14 0x3f4ed47a4c9f12a0fe8594e52a2cca10b5292aa31d69347c5c7e9e6f904d98c9320d13759e65183b5153f6364e915495317891ea38b8fd12551c2e1a27278c6c495e2fd2269b3cdf207b6a9d6870f13b5176aa2b1354b240c641a4a4abc6568b891a64d53261a7c8f98989f2221070b64c343c5faf95184da16f10d57894388a5422cfe3c6171704da17316aa22a91114788bcb49b78be5e6cd)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [] [89, 107, 95, 119, 104] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5) h3 h15
