import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1`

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

def rootR113 : Nat := 0x21002000000000000000000000000
def rootB113 : Nat := 0x200000000000000000000000001e410400000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 108 ∨ x.val = 113 ∨ x.val ∈ ([97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 < x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([106, 94, 100] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 130
(br 91
(br 99
(br 82
(br 80
(k 7 11 0x1351657285202910773cd1a4e522af101978bb8fa6c085976026f26e48d37299cd2246c9baec9b9cc4dce6369ad1a1ee4d0acc6cc639cdd0a9f10b3990a4b4fa3ca5c2568dd269a0de47d2f39d25198589cd2c428daf58984ad17a6ccd2d46e028f)
(br 92
(k 6 7 0x1114049b1e23c8de8507b2c89f3963e25672c04d13ea5c13cf6164f13463a7986f1cc889e2689ad3e8d)
(k 7 12 0x39ac48b8e53ec6444de246c96a372b3cd62f5117ad8e795a168dc0444ce5494fa3ddea0fa7980a6c588589f4918c8f17a8911e602b308da175547d22468850b28d4d84b64a3fa45661845116473acc468df0b1ce788da45e3a10b32a465b2513346e3a39cbb014788d1bc72a5c46e323ce0e9589593f1b39448e7a8cbdeb65f11b7391b799cb371e7131324bc04fad1)))
(br 78
(br 92
(k 6 9 0x1392a42d8512c6aa8f97c39cfa8ba462a63e7b12617d363dc1c15d3ccbd261626f3d85d144feb32168babe4ad013969e4ac0fb212dbcc58b967e4f89f3963e97)
(k 7 13 0x11b5f0719fa0e41d0a6f0929eb1b44d1f7cd2c47c86c6df2e7101728e5257013da5c25e0212f011ee8fb94e223c4693d229b08ea727d5892239491a48914ace5388489949b9f4489e6729c6320a21f27b1ce8f589f4959c42787b73a464a12eb17a93325e37ce4a92569780acc3a84f49842be51e227392567992b9cac44792e5d9e84dc8c79c1d1aa1))
(br 70
(br 92
(k 6 14 0xa93c47342c9b244e90ca488837e9d355474398bf2b11f4d873896ba6472b549ec47d2f508e927f553cd521fa525d2514fc5426c39a863a798792a448c5f859cd3f0703dba49b489e60e62fc2d3e97)
(br 80
(k 7 11 0x3d474c740ecde47d6c38a272f1197e92d425d24744f891a78f78ed6c488bb89a3b2f36c8c475fa2bdd211774cb44793f1b1062d93716dd33fad91b27e8fbf68a1d3372565dc4e5e1f48d95e9fa45098cc5442ce637873ad89f2bc269be6e136913cce22bd3f2ec6b1be262ec258b75b23b1922a48d150707)
(k 6 12 0x389ed2eb11364783bc7c959ca8e92ba297c398e92fa7e4620c7311ebb8392e23c47a4c975891f5151312e1fa4b5d32b2fa267d1559f8fe4fa0d52d1)))
(k 7 13 0xb110659885cb49fa5aa2a731b7c89fa7b2d4ba845884bac44ad664f52b3ea65a24652b12fb688da3e3ba289799e3b4925641c8aa471f4ae8a146328327e9790f13508972324ba844bac57212eb125e4b85d599f2a17aa144057626c809f6462147ba3e735983e97c7491b3ec55060fb1f4b825ceae91064991f4bb456208a944fa9f26c85a6e8ba3e27f0b45d1f3ea5d72e5))))
(br 114
(br 92
(br 75
(k 6 8 0x5d3f474cdc598b11763e851ee20323485fe1662e27ea6d04b14863e9d0b38f8cb7b8ff45dd63f4e9294b091947e82909767e7d)
(k 7 12 0x8a9524bcbf4286f2fd3a2468a89f59a44918808df2f47d669d294e62a420ca23aa7c9188097480945669d1014e90141a94ff1b0809453a4d89d2453e1cc9193f4be328fd2c85598809fc8510a8352bdc174b088bd865a8ca52176827d488319237ba2e1665d1c65e732a490a153aeb))
(br 104
(br 82
(k 6 9 0x1dc8f1f51a419fc4887d4688dcf51941bdc4acf741abc4d89b1f6464fe5626ccb8fa2e48d1f20c44646969f5ee97)
(k 7 10 0x11f599cc8d841c8cb37ba151508f8e8fa1b441c747fa02419f62a17c17cf29b0517fa0e46bb07d48d7652d3f959ee2ee2e16cbb28acb8fa5c3de1a3a8fa2961ee7e7d4b8ff47c41cfc3fd760f67d7bc8c9746aa421a8fa35527b95e2648f13f36a6d761239f85867e8395bfc7491f170718e89fa6c75a2c7d2eb1))
(br 116
(k 7 11 0x25d010eb5fa448aa7e5f9d64fd2e7d15e998919f826f1753cfdd68d09b2657611e9908ba3e619f9f44fcfa3fd1fa285d45d2323612714b84bc5c0e3234dd2ebf0e2858978ba3dd6b521625e2e2ec65a5e3e0799992f4deda7d236222672345e022169714eeb48a9411f4da345991f4d9d447ce27b14a328ea56cda839f90b5788fa0c8f5d92f0714bc5cb329c0e32b4dd2e2569bbfd2f48afdd6b1)
(br 128
(k 7 12 0x4b4978b30d14d2ca3425cb27d08f26cf24353246875a7c9b1237ba2e973ead4998144fb2308f1f62ef917e5165eb38d88dbe4971372324697acdee1671b17e478fa59cbc90bfc4f966f71ee970faa975a7425d1e4d8834889708d975233d12e9d111a6a34b20979ea5a5d4e44d8de9585b23c6f9786f26e5b11264faa5)
(br 134
(k 7 9 0x1f4758eb8e8eb3788fbdd2e7107bbace691027bdceb1fe1ff4332dee9738ad425dee48d177591b3ad222cc469f420d33469647188aa411e38a5e7e1bcbf25c539063d9373f0cab37b85912f172cca4afc27f1d3fd1742a9dd6b1)
(k 6 10 0x398f6296f759853c45d6910f7598f74b8b0a149792f3dd7e7322e97759c43acc21ec47bac50dee9738ad444471a288d488910bb41444faa91fa23c9b25cc24ed2f45cd73ac97bde22a5))))))
(br 104
(br 82
(br 87
(k 6 8 0xc23b88f0ee8925c741dd121bcfb011961ac8da164052b309bd129f031cde9a0766f4490b4782dc6c96a3b0b3ba443dd3731899c1cee20e9ba247d4f91b42e7e1531b3fe5683)
(br 123
(k 7 10 0x99a366323292cfc59883a69252328da2e83b1a444b83090b4d4689b0de419671bb883f8e68d1bc46cfe8325ec69f1071fe4a4ce3214f428ff3d8d865a5c7f8fbcc398f6419660f68d20d524bd3b1671b3f88d4b4969f52f01)
(k 7 12 0x2451d11f0110a4888d27a7c4dc9ba34834fc5ce7119515e71f1ae9b8b6166893784b16d1f35c27e5e16dae4f2160be3e8ee4b9b8772d9751a3144fa2ea785b26ef19fb5d0635c7d09e730ee890ee4183ba564b9b8a720c772d975ce7f0852366622e8f27d1f23f4b96895c7cff23e7f92b32e2f33848419ec9b11d20d2b3d9374d4dc107496763148e3a7996e7e97)))
(br 98
(br 72
(k 6 9 0x4d93ebb2921e29b92bdc1de7e448612ecdaaf1338e9338683b16dfa24a8ccccf7b48849fb1d30a5c8da9a3dc3789f3f4d93e1c474a6d2e8d17610e2a5986316c3ec54fd3dd2e99)
(k 7 11 0x2368311f3fcc61be7e4faec0974b456564747d12b7fa0d3eaf0759f91d4d83e944755da5c9f827e618383ccff33cdd12bb4f91d1d25da7d2e8d09f1152ec75125c5194194d3f52e1e48f21a369130ef372ea247fa0c8ea128d5da841ce3639c838a92e1e4106479e67a7e95422a799e92f4cd3f46d1b1d2364185f3c81e67a5f9f91f4b9f57699))
(br 70
(br 75
(k 6 8 0xfa99121425fe8fd2c7f87b9585dbfc8f8b93f33080d3d36b3a2e4fbdc7fa3e1e6b92d82cae48f3d87d23d7623ef323f1d1432c8f38fae5373f)
(br 93
(k 7 11 0x11747c45e6695bfc23c9f8b87d4765e4442c73733c85fe4bc9ba3a80c5d1f26684bfe9a890f14f84fc751397a3e5448ca5f213f4a6c25ff231ae4de2e8984754f21091418671ec6d5387f19e6f4d7f93744c9bc7de73f09b9cd3e3fc8f25e77b792f4cd1b2785396d3720e7f07)
(k 7 13 0x4fc9f788739af3f1af234290127c73cfc05d3d912e795a02535234fcbd521ae48a84992028faa46b8af93e0e9f3983c53254a243c53223e73cacf354cfcff1b048c1c9e1321134d48d53018b8a686f1fec6913ce7e2368f9fc1ad5248c8c141af9ce369dc1d3ef7)))
(k 6 11 0xde3fa0e0bb2b27e5e13525e672e8a2a1265af1b095bfd0625691bfc89c7c48ea32f50aec9f8aac8d2b7f8992c53f13f098fa5c8da4647d2226c50c6d3e4945993b4bc7de6f7))))
(br 89
(br 123
(br 78
(br 92
(k 6 10 0x25f3d41c78a83250912c48a54c651f0ea488d64dc8c1cc7f8d9d7170ea2c63a11d97a364f1fd223c4974fd24498eb2e8a139ceb21)
(k 7 12 0x10d464758f6a72728e93948d24799390b74b4883ea6c7b5887b1fde32509b99a5f0115b2d823b2f2793f25404f21214063b2f47dce5f92c798e2237593d438c75e20bb1d3cd421fc5fce45f9cc99a3691bc5222372317f331423ccbe033d18a56c9f2668fa5e9186875a7cf3928bf4be0311))
(k 7 11 0x2a45f91925ef5588fd1eaa4c743891b48d2f2689f53cf5421e29097572850791258ebc44749ea106350a7d0a52c1429f7c9cc2033d509ed22224913fa943ac891d6994b84f3c44da5c4bc5c0e64bcb49a2971f46dfa27d1f4bcdb4923a17e759cc3522c5))
(br 117
(k 7 12 0x1767a9d0494daa52753e4fd2d9c890a7602172852a41b4a995a6a1fc429be92a53149aa429589ecad0a54a76372f2724963a2147f244b610b2b11e3fc749ea4a52a7cf25082458a4e9fc4753a62a3c49488cad3a9f4bc5c4f84781e6335f27a443ca169209f50a14919f8916284ba3c4ba026f1214ba7d3b07)
(br 141
(br 63
(k 6 10 0xa931478a02388713147ad250126ef1288c54350188890a926f06516c516bbc5729d11224511203153c91d4042e489a4b5de2a5)
(k 7 13 0x5497213e95897d25356bcf46bae5421aeb109f97972a17aa144be9286b143a829e7aa14fa0245c809e34914280be522a52563c53e2c4a7bc4996b8f148848afc4ccbe02406224bd1f1bc9f5ca744fd174dc2e49e972a17acbc4bd32508a4a85fabf42897afd8a0f2524b96bd3c789733f1ea26602888a49bd732f27a97afd3a67))
(k 6 11 0x1018ba3e0c548c7d361722c431a4536244b71fa58a4a848fbd404f2d9d522c507ad25254e8928e2892648fa458b690912c53695cf44884d9e4196167f4e86712278a425d428fd3cc5d3eae67e97))))
(br 84
(br 70
(br 149
(k 7 13 0x12d4fcfa0f73f4cd724cc19e433f44a5c9785c9132f738284b9404f72f25e9f88943506e75f880afc4dd4280c54a517e893987a8e75cd6441a1a7a941485733f24280a22893fc6c3d8ff48c8fc541074d7fcfd422025d28290a034d12d7fc4512bb0a54e92f1fc3fafc3fcde361432950499c6453a6e5cc867eeb08374875ac4fa266968a539d134de2280ba5120a67711f39d378aa467320d42af)
(br 159
(k 7 13 0x58afc3d642a09fc918fef72bca4875c8cf78c8af0f64f2367b99d4211b48ccefd3acf75c91948dd20cea112e45ce947cfeb9b1a440b9a5bdcd62e441abe161425cbf413e9af51420cea17ad56361dc449d25c8fa5f0e95c9add69f141748f72bd4225d72f314d3c521869ea20c5d28278d35120671ad3f3744c174ee3da9c428ffa6a0d42bb)
(br 139
(k 6 8 0x3fa2488ae4e94f8f780a94434b23e888c34a6bd4a693346e230144848e6a8f97475a1433a0241d3542bb)
(br 79
(k 7 9 0x3dcf51d6e90d63f911aa8ff2373747d768923675933809e2b91762ee462bcbb8aa8423e83c6c3ad4e48bdeaa29d015dc34579078d891c6dee1ea809425ccbdd62367590aa12e6524047acdc8091541e6ea11fe3ea9d7721)
(k 7 12 0x3dcf30a4bfd42bb14d90850bfc91bde6b011fe3385f9cc4065e678d92f46d2175901203233fc4bc7dee1e621d7633a248da0d5e4045d8969ee8d9eceb80a8475a9cb927d9c1375fa3e48d548fbcd018d92341c79a0240636891074be02cb5782a32f3fc44abe6b0175886c1c889431f1455087d9091386cbd7677)))))
(br 78
(k 7 11 0x7b1fc9f27a485013ea5c2027f73a9c5292b1fc7b739114ba24438fe4fc754b822496759fc97958710e2eb0eb358c6892227d4f8eb21c8980afc12642cadd648d1746d2b4067aa112f47cbf27c4fdce5f99c7397e7f8d89194b174fdee07f5fcac9f759011ec892563ccba711f52eb9)
(br 82
(k 5 6 0x2029715e7ba0c3e93f4bae42d4fa1066b2027d0fe739765a89)
(br 90
(k 6 10 0x1ee7f1d67ba4c47ce29720241875a153e1b436a5a3d67a714bafc3a89f2da869d526418f512b3acbb3bc347a8bb3d42a849692b2ecac9d61a891064f8f70762dcfc9f9752e7d)
(k 7 11 0x1431f05d9ee57a24eb25a97509d41de42991d690ac4508a113f50cf47d23e07550ce52b97c363609f5089f5fcfc27d4227d7f1b758a117e9f2464ed4b9fa0dee2ed3f08cac5113e97225ea6cacf94fd431b0fa5c91950bddfa85)))))
(br 79
(br 82
(br 124
(k 7 10 0x4bb148fbd462bc437a442bc7f2ed121ae6f4889d4dcf3010fa11e419b47d9c91d1d67bcf50a41cb1c5c5dc7c7595e4bc2c48d455792f370bb25e5a8dbd44b95e7b9ea196979bcf4ba47cf719641d8c4bc2dfaa1)
(br 154
(k 7 11 0x7f25c234fe1ee759bd3a8924a5c91b4b66e7904ec951201766ed78d9fc975cbc40de9d1d65d9fd1225abb25b0b0b29d3cc045048d25dea1fc13635cdd768d25d8a5c86bcb4af1124dbde026123e978859b87aa15ee0ba36a0c26e4d398da1bcc28d578a491753884cf66e8509bc7cde0ee29cdce64dd4d3f4d68d5d8791729ea0d2ea1)
(br 139
(k 6 9 0x35cc5418b91eaa139c6c41bdc1e4c6274d61fc509ce46eb0c6358509cc525126b918792020fe6b46a24c50c6398f59fa866ebb0733e906216759cc1e5767598d4297)
(k 7 11 0xeee91ea74d049787325cbb8fa8425d7274c4484a367ea0211a7325c8d9d6851fa79508629848906f629d2911fe479d3010832355e1dc8d5d92e42d3739a8463490a1a68f5123019784f13a7309d39bfdd627a7ea849e9e435a35761070907950906ff4b96430865a6ec53a6224888332cad8af4b53fb8bfc57a3632dd72f35d426d))))
(br 78
(br 117
(k 7 9 0x5f9ce028f0b2a70e625d9625c4891a735f87f9cd1e7124a2226f24abf399114292e7d0de494d617e37c450a4452e21a92c5d0778a249092352c9aa428d0fa6f25ebf3988b9ad5578890a2e591f52eb9)
(k 7 11 0x919f229d1248c42859315e337112bf3389129c37c1c4794e2457ef939c6c3e8469c58a2226b27f3920ef144abc173232fc23b25449734b3588d2e4258768907d434dea70913e4e6bf8dbdc2e63e0f1629128d03e97e7eb9858a594d9697))
(br 90
(br 80
(br 158
(k 6 9 0x8636c6c4baeca48e2eb1764fcbb4b91710b2f75cac424da4bcd447880c34fa424b8c5c425d67bd248d9ef0d4294441c97a48979aa1a1c4da99)
(k 7 10 0x972ec49a5eeb1d61f52d5dc5c75976f907d20e855d83c8e28f1f4857592c429067a841bd4da176404f575a3c2ea0e5a1d49923e3ae563d501908973dceba492b7c9763a3ac6d0db1705da5cba28c849ba02f93e9848a89bd15f20da3ecdcce0ea8357897c05d610b374057677))
(k 7 11 0x23b211217a87acfdd2242f52431d62a344b9d61b4469662e5b4f57c93711b2eeb6f512e2fc664245d213e6027d2424864a3add21ee5da6c8f22e1464242d377c9f602792368aa1a1064797446e024d7a8bb11eeb748476929a9f2610ba46c858a990fe26dee2355e1ee6b1ee9b9184dbdcaf83890d8c3c58b0b4b84692f95afdd671))
(br 98
(br 75
(k 6 11 0x58cff4fc20d638f8f9a583a8e23b0748f1489c51a0ba61234b93e94c2647d30972839fc2c509123e92d749fa83a2ecb03b17d1245cfabb)
(k 7 11 0x10d17e6709b2247186bdc11b4b358cb11a109a0be47cc553255512838d9fc3690642c174c27fa0e7e4886d13720e7e8924542197232430725690c548aa3620e173f46abc1863e47d220c22a974911341848e99cba36923375091541c44a2a474f524647490f337846c7689338771f4509ccba4fd234550735cdd1abb))
(br 92
(k 6 8 0x115339ee4643391739cadd61e28926b15112f72424d459af9174fde2eb3f817e7f0b32c2f85f39bad2e8d)
(br 70
(k 7 12 0x45441e92869ccf70ce398aec662e1ce1aeb04d8aa0e45523339ee2422333f839bc7375a1422b37339153ad1f266b1c1c65a96533786d2468aa0e1be7e614188f92b9bc5486c1ce6af0677fa0e1fe890abd7d4b8fc541ac737fc8d07a48671bd4e454909218ec8c29a6b1ce46ff2471707390c1e021bc46e2a9199c368de2b71746c4333880c54e65d2468a923456ae1bc9199c6d9f9ae6ebb)
(k 6 13 0x41cfd0b46ceb13f8fa1675a5c9fa468fa2ebb0da5d92e25e6a236f735df21f20fa8e8da9ecdca733c6c48e36f72362371753aec53badea85)))))))
(br 124
(br 59
(k 7 9 0x11f7eb5d42850bb4d91d23af54053240467202eb2bc45d1e3d442c367e8faed42b513620c0bb1f41aec41ce29b91d3f506af50875c744863a45dd67f4cb142448f75828489b8850bf5af1f5d8f12448dc04fe2247ea848d8919990b9fc1d5ea5)
(br 49
(br 139
(k 6 9 0x214a10bb0f284cad2e4e52b25c20cfebb4cb14448831fc80a3d3212ebf1d68f50ad42671f0fa7f2d87f9b9094b43fc6deaa507f8d92509747cadd69d)
(br 143
(k 6 12 0xa544aec4e942284a5275ee0790fa7a98506a15781eed6a5c74f34ad2e2952222429512c523a52d334fd2d46d06a15ddc4448f51e68e921958895db15324ad3a52852a25227f256d7)
(k 7 12 0x18aaf26713050ad43fa74578fec5afc6c2be268dcdc2461a80a4a24ac5578808ff5f142af8dbdc284c54dd5f0710a3d49ba26a15a94a3d448c3423c3e9fe4a7a81febf1d4ae1a4b25616278964839ee7129a42a72a18ecf53a176a113238da44c88f20d433d097448bb4ad1d2248f20d425287f4c9858b3f)))
(br 107
(k 4 5 0x23c47cfd42c513f509eaa5)
(br 63
(k 5 9 0x12b44a641c40b33f86bc63a18b3f799210967195a74a5)
(br 173
(k 6 9 0x21a7a9222fe3b170e79f8912757e6708f8bbac4191b7984fe4a919bcbf489394fcf14f44cd3f4ec3427f399ea863af70c58b847a84c53d67ebb)
(k 7 11 0xf514ac522691a6e216973acbb9f8eb2ee2e9594c0718e853a27391c5229d868833cc1d73d4ea4486aaa9e8b5215624353d2ec748e9fa3f6daaa8eb17675cfcf71067eabe7aa55088903da5ce29d2941073f256af2ed1b8f8eb2ed1b8ba85ea2562ea24799211c6569d27219cf32ec839fa8423c835085da5c8f30a958b71))))))
(k 7 14 0x39a3448d3f7a92f3fc5f8f553cfcce8527e7aaec46abc3fc389e33f7583c67e8390175a355e23e0da2da427a97453a934d9f82da425d1018ed365e8d5d92f0e72fe5e6708bcfdeabb20e7f848e8a8c97ea79fbad0aa10759c483106bb50895a72eb4c89c9e31b136bb20eaf1fe2bc6f83bad22c501f67ebb4d8af0ea80bac44c839fa5ebb5081ce571b2563c63a80abc4e5017f8f19fbad32b5))))))))
(br 82
(br 71
(br 99
(br 133
(k 7 13 0xf51e62373b4fe0ed1058d25ea08ecb60e4fd2f27e9792f39cb5e68dd25424d10727ef33f49fce49cd2d431312d83a36073509a32d79883a2e971bca19c89c8ea1cd26a17ea54589220e6b11a24aa44de12a9110faea2e2565ab14bc944961e2360e749968daa11e2399499c9be5f01)
(br 126
(k 5 7 0x2c428872984b13ec644ca324ad1b4ecc225d62951f64a8fb46c96a569aa1)
(br 140
(k 6 10 0x689018887d92ccc849078a880c450725e83bce665d0fb2670737a7c45c97c04b33d666731229f9174bd3f458fb578e71bd3a45c6f72ce43e8de13a6f39e731b)
(k 7 12 0x1ce7ac4c9dc5c72c7d1b0c2184b17a85d24acd6892f1171312f45cff1129a6112e99809013d54335162164618887d88a9acfb4ade68dd35422664bd2b7992d83a374d6891343c5250b1b7aa34689ea92897c4c96a4a2749c9b65f0f46e029b))))
(br 75
(br 114
(k 6 7 0xff1f6658950fae9858d13a5ff1f12b42dfa6884dc444d62285cae030f2028c90b659354ad0b4fdd317)
(k 7 12 0xe71fb1f222a691a629fb0f0e69c8fe3a51af51fa6b8fd87c2c8093f8c90143e1620d8a3ac464c5889d363075a44fe43d1a196a12458b4d24a74bd44b67280a1f0b4ac5c4d9076291f41dfa0d22cc053a45dea1294b67f0735e16f911741e661e6889d295095c3d1788a0f0121e83a2f2532ec622f3320e8b9cc3fd079991722f2541e7f4f32e9ad1))
(br 87
(k 7 11 0x2ac8eb44859eaf92cca59f65ab944750168830912749a280aadcaff1a2394d11d6b387a9c3ee923148da7f0b7c8fb3147d9070b68c1c8793352c999253f61e73a6848a2280ab34d8a92b275f241d3343d2b0fe4ad1b62d35a221e8b0fd87cac7ebed66e7)
(br 117
(k 6 10 0x3947f01fd2aa79581067f23623013a5caff25627319888911cc850fe256333974892c2c41c644ea353e274599ca4a9fc1cd3e4a9cb1953c5c4a86f0df19a489f475253ec23616164958ca0e2f07)
(br 69
(k 7 11 0x55cfc50878b14a141855cfdfe274f51fd0b3161f170f9ad859d24d13e6363e47cc6c8c9fa1a32d6291d1a32d85cfcde4fcfd1397ca7f0b41a1f070629fe3a4f18bd355644d17418a79bcab8e5a7a7e838d88a9bc7ea843d5019a8f16290185c5c9e92d4bd1580b94d187b5c3cc9120d8a0a162cae1e40488c64445e2c527a62a02f94e9014749292afd122c52027e9252551d62c3d66e7)
(k 7 10 0x46a17172be7da2e3ec80c2da22030b1f69d7cc1ce71667a9fa838d10fd95acdce2d480a3665a350b8bc3c25a96469f6418e5345176b9ce222d72c6e7212236c68da171708d4a895c451b80b94b312b73a1659b461e7f))))))
(br 101
(br 87
(br 104
(k 5 7 0x285ee8328625ca145880c1c50bdd071926e20e0f0b07d4b87b9ac7d3a506a9)
(k 7 12 0x18a8313741ba4890f53a506b122691a1e20c897bc0431454a24e99ba021e4751b50f19a74cdd429f106468f231462a843e9430f4b8859f4e90c2c50ff62c444e5fea19b8eb21ea71fa2861e971d262cdd2a48cab20c749d63a6221d28358cdc4061e9754cac62a4a4063625b0b142fd3160e13ec52c40839e9758a8593d25dfaa18fbe44452a448289cd152a43ea5dd221e8cbde02e5))
(br 75
(br 135
(k 7 11 0x1252e41a51701036a1683809429f1013e8fd5c98a14d422e427573110b23ec05523f4379faa14452b2b12a2551a09d809ea591f5521063eaa48b1d688a558b171fa8889b42d7225659137431f602e51163347d5484aec7112151ad1)
(k 6 8 0x152468836283eaa48d75a7c7c9a21f4a11fa83142eb4fc1c1f268ccd16314d1394de1643eaa49cb162ef7068bcc3e94241a7e6620d1709550be44589b27b448c9725454528b2d68b95ef1f))
(k 7 11 0x1feeb08ca15a2215caf71017288568c3c314a91a44d572629a24d5432f8785498a8ca0c87a341d3378da1ea18b880be45491ad111a689f31b11b0f8392314f2b43c10a4ec643e9d2a94185ccf4e91d3193d51a46543170fa445061171950c1dd69f)))
(br 76
(br 63
(br 104
(k 7 11 0x216af03baace7578394fb2f63c54292e774863c74f335de207d1b5d29772cfc7388b6bad29f92b50d352c68acf537888a739e5e18c9ea2d3f79c3c4dd2f8892f8b8978f90f31479c7cd792bdc8e8fa3cc45b5c3e8f39e8399de3a5b7388eba48e85d1ce7ae70faf710a78b5d071b)
(k 7 11 0x1d33529220d0135e6a891ae73b146b8f7449ea628d70ee8ba36f780be42ec9d1f60227e27a2dc6e2ea7236d774b94749ee43c4ae1e17d1320e36e724a41bdd8aa90f11527c9cb013eb1c3cc4257717888f78085da2b011ca456027d222fd3c845d76d722ef7072c3d1b6b9253cd1b7bc050695))
(br 87
(k 7 11 0x2028b0ee405ee950fb689664bdca4b91b3b897b44950809de5ea1638639a32f83c2c599d213d1dd1749508538eef32ec79a7243c879cf2b39976a14abf439dd232925404fa1cc8b1dc404e647d2b4b9f5a20e645b9c25ee5404f33baad2aa9)
(br 75
(k 6 8 0x74a9c66b447fa1ea121e43d430b1d243c8fd24f950bf43cd9a41879cfc79bdc2f8b6e53eaa4878a17c88343d524cc748fa16c5f3acfc45c3c6bbdda2c5)
(k 7 11 0xd15498a3e52b4be363f474aa4c59fa2c7c9a27e9173e4d1628d140552f709b3b8ff222808c5308d1429e25f458f939462a2d76d709d7b9013fc50c3ce63fd0f5d8729a2f72ed363e4e50a187acdfaa71e21b53d3f43c95243d1f35dfb114a89b1521f5372f1365989b6b872a6cfb0f80849aa4499170b11d43dce9b68844e92fd0d745897c74d73bc7c3f5264d8fd53c3d42c7))))
(br 66
(br 104
(br 123
(br 146
(k 5 9 0x8c8fe4d8eecd0fe4dc7c0ee7f2d81646387a6d2f431ceb309b368a725c8da0e7ad7)
(k 7 10 0x4bd4309b9ec3cb6a9ae535c9e8ff8ca6e4f5193da0c27e86087cdeaa8d9484fd14d78cc1c4dd3d948b98f8a1a6eb687fcdd2fa6a34998b929e873d25e998ff9b9f632f325226ad72848ca6b374692915b9bcd44fc659a07f14e9f9ba868fc44b19af19a689f1fc48cdc4d9665f2e4469363fa9c27ca795dae284d7538fb3fa0e7b1b))
(br 141
(k 7 10 0x1fd1a234749f67f41c5ca699a46917070419fe2e16cb387a9c1dc89458a73985d224fee712f1374d0c64dcf427c9a8d458b30fa8907dcdc7d0bb3d4188346a7cfed707d459262354e14e8d2a49ba7a4629c6f0c60eca737a853ec7)
(k 7 9 0x20e41d2b27e37bcdce6ba2c222ff47d364ace535c6ba6e463347f2353e9711a6690721646666f3458f372b1c5b4cd9a897a18739436ba2d099ea0e4d425eb2548fb2910b26d9b2511a3f89f4dcf5e70f)))
(br 80
(br 124
(k 5 8 0x46c3dc8fa3b438389f8da6c63a0f0b13e639ae1ef2344c6395620d136bc7e7afd)
(br 99
(k 6 9 0x22d51113a8a929b2930b4648a91d44ea21171544e6a0e69c9bc9b83ba4a7e168cbcc113a8cf429c9f3cd26de3ebf45c94e1dc1366a6f459351f53626a3e9bca49171f5599b98d3f1b)
(k 7 10 0x8d236d725c379ae1ee1ec6f87bf54eb311b3f6561d7198b8539af2b13d46c5cda1fa974dca7236d721e75acc41d1b3183bc6d1b17a486bcf4a1bcc7b9ae1cc77a1a2f1b031a5dfe7bca435de6077468c7173dcd78dd666a9f)))
(br 92
(k 7 9 0x25c7e8e735e6ab31171066ac70f71067f7388d63aa429cd7598d721e4e6362edfb356390b1437b90f3dd4e24d8efd72ac411b46b5c3f5ce43c2d90f37c6daeb31257988b6bb1e6a12b3fb9c7bb1d52f1)
(k 7 11 0x7ebc458d7458be41eef14f98ea9053acc6ba2e9f889521ee25ef76bc45cb190e548853acc3deba9f0fe4faa46b9eee58883b922f9222a91667cb9c1fd66a710f0aba766af7888b378a7e4a890a7588b327ca72922248d9ab5de214eb179bd40bf1b6b88dc5d352449abc53e1fceb41ca70fd9fb9c1227f8db5d6613f4597646cfee75491725c99a7e3ae6e1d68d1227f8ba9c4fd1b4889758b5dcae9))))
(br 61
(br 99
(br 126
(k 6 8 0x25e932a458a4a7d05b368f254a322ed0f1771906d9c8e543ce66f21e8fa5d629529e9793d8790f35cbb8f84a8fa6f1768d0b2975887d1e687acc97a0e87b5de2b9)
(k 7 10 0x2e435e9ad109780a6c1670f6897280aa435dee4be0319080acc953f8f52e42d91ba6b451a0653facc87a5d524cc4749d8086f3ecbe32f31ae274b32a6a7a5e9b8087f1668b14e9726c53a35a20ba368b2971528d107468fe3ed525b13654acd2a136950a9499192a52e5d0799af4f4bcb61766b92459a6a342724b9a8f354a757311))
(br 75
(br 131
(k 7 9 0x11547d191e7252328fa4b6318a5ca74588b22ec9996446952b17f92d4744aaee3f1713f1aefd1aec53792531416dae5dbf63ef908b87892aa45498b4f23a548c5a7d367e47d190c537c449fc9491a7e1ae958fd35eed1)
(br 126
(k 6 8 0x969419fd348f93f7f8f37b8b987aa4739257b8953146ba863ef90ff2464ae930f2931f4a9d243d72e5)
(br 116
(k 6 11 0x39484cac958e59cc5dfeeb068b14a98f94d0b1404914698b1707d45aa44269a0eec6d17fccc1a2e78fa2e475177f82a656e706b94ed191bfc345cf1f23a72c5e9a2a5eb3f)
(k 7 10 0x44c23b2b4967ee727ef70a6cfe56ff05d9f8d19989da547c9a3257bc7c929727288fd8d2568c3c8fa1e1ef1f20227656ff17726e024b49d5cc3d5205941972a921e3de3e2eca69642ca458a958b84adfe50e1f01728ff1fe35c6bc963ef708fcd4469532b22f43b1c3da311))))
(br 83
(k 6 8 0x1ca59a74235ca4447921e46d1a4adfaa14aaec2246d728d73a5a2404b91ae25f117b8b6a9f1187a25662232d2928d2225d9e52a7f)
(br 107
(br 93
(k 5 10 0x1110ab22a87a5ae7888ab244a17e8b1c451b0f27f8ba5412d50c7dfaf912f8087f749fae5)
(k 7 13 0x1222ccb6394d12cc9ef71ca688fd3dd1b4a90f29e9fa2e404919c891444b978c6d667f0618f872aae5e41d1325e7f8c53a62f5b08d748f17e8d11e6f12faac34495a4af12f8fee79f9171bc8893f1fe2e3147f1e28d68b9e3604a8b9405133550d3d1b4fe12b8a9e2b946c4428450ce5154a8a6a2a9cc44f15cbf61e8b))
(br 115
(br 63
(k 6 8 0x749f28b087c4c2e9d3014490f4fc3a88d5dc6d72a9172448f34d895d34cd45b4495854bcda23de024885b40495c457695)
(k 7 12 0x1fa62a2c116f3628c5284957ebe44884aa349fb1516d12023167e87acc3ce5e244611d2889497ec54525e6a98f8a9345fe12b8a9531f2c6254d1a6cbe360fd494b31d1432b24a9115962952f39f857d2f4fde68b22e689f29122279a02a97b84ae362344896c4462e2e5534d998a112a74a4511b1c7c2c6c58b89554cbc469171d363628e954cfd7677))
(k 6 9 0x2027295268a6c23688c05255485f0a988c9411e870145a24629e26884dad8f1244d19283351d44cbe02b32ba16711246722355295))))))
(br 116
(br 46
(br 87
(k 7 12 0xe51354f952535cb110734fa84d11768a9522448da7da22548a97654a25cb3712252495143354f95272a5c4891f12f2b4dd3e47d13267115488ea45117284de3e8ea570912241ccda2ff22a3f5424884fe36bb11248cac4aa26f354845bcd662368acac9ec75a2e71e6244f314248c75664648aa369f475a307)
(br 75
(k 6 10 0xe729a7ebfc8f8eb26f0995a7e22c45cfdae83a7c0ff80a55163c4919faa44588b1354fc25d63c447616a107f4aa467f17048cfe2e4d4fd1fb4b2468ebad3f7f91f3f448d2c48cfdaee5)
(br 107
(k 6 12 0xb6e522ad10a626b374fd0648c469e33715b9aa0c969f296254b6b30b32783fb462a2569aa35e24bd3f1199ece47e91a4ad17524e53467a13ea13466b151fa2366af18da2c7e8fe2867f3f5cabb)
(k 7 13 0x2eceb0892d43ba344f66a831223f9524687f419cc4490650a2e3611c831f72f0ee2cc36a848e3d50b41c6dd7170a98b9a246c41cfdd65d91b3444653d2366e41cfd170708d75827aa4a6b154e637173f8e55da9c2a5760a95dc7d07266f30d18ea02799772f25697c6c95a5e8388ecde361a2c5292a979cfc9fa367e8f3598f311b1b689bd1646c5da0248a548fa7e2ec918daa4798f32b31d8db44fee7))))
(br 87
(k 7 12 0xfd0fd95a7cd123ae52c6a5a7e344a98d89a9a252dca95d34f5ab8a91224fb441229f8aa7ee59b81229595a7c418faa93443eb952f1f08d8a9fa44c41a7f1b0e6368fb2b5489127b2b475a259b9c4691d46c26e77489133f5989dc551b475a307)
(k 7 11 0x8d8ba7c468da26e8d538d1122b311d449229f6b8d1739fc7f9173fbac27e7f5483fb5dca41d3ebb0f20959591f4752326f2b68bfd178494f45c6bc7c3acfe29c954694b55dfaff729170917d97623b1785a7c468da3eaa4418fa3ecfe13f0946b4411b237f87d44d2323aff6b90b8bb967e97)))
(br 99
(br 63
(k 6 8 0x254256024753d1532d689f4405114a93f68bec3e8914a94b3dd1b4fcf168b5c404794592a26e8c99522b3)
(k 7 12 0x27c6f1522855e770a11ad3e29cde29ce69101dd2477508509193e98c4452a25e9b8ed42464fa731490e719508d14452a1cd726b4f87d2222932f223375d9bc7753a348384a9420a996cacfb374f8b91fa85a867e216a187a5c9788cb44fa3f4358c28c9a28d4a9151a2cd3c5663f43f55937a544ac85cdcded72a244c8aa276f4066a7e9394041be274985cbc9b907579014dd3e22b0197c65428b))
(br 75
(k 6 10 0x11199bfc4cc914463eaf4fc2ec7bc052a47d721af15508ff27e45b5e569f125888ff8089f9f4775caa447d194452a5cb944952a41cd723af7808d711f2dbf48fc2d42f9)
(br 87
(k 7 11 0x1dc83628a73dce74a8f70eea92cd1214eff12ae7959cb1115259859cac59a0e7bc958af10a9448419ef1f0fefb2cd2a911ce27e83254f741d3e29c955983dd06c5083629fa5311f62a163dce77ea55f2a1)
(br 83
(k 5 7 0x830ab37a443f522731ee3ec4f9a2d72ce367f039a861e7c9cabb)
(br 79
(k 7 10 0x9aaec8da16285162e4a15dc3c77042e7e87b45165dc1c525124a9061422866a52cf168c6d16d71664184193c284e6911d91d2664d4245a34d97c6448c94b687f48cecd6405251ca4f519495a24ea0c464fa62919508f98dcdd16f7)
(k 7 13 0xe520292aa488a02951567cb1496a6a9ea4aa687d3166ed10d64751f1e268c3d163c6364950155acc3444abf51912fb7895acb15162ec22268ccc7c9a31b1f2f78f8a92ccd19785658af128423b5962952d19fa2cee3148098aa909fc7e9280a229509ea26958f79bb1487a7f1f45b44fee704d4b71b3f86f1fc3fa6aa4acc78b4450d1b52da27cbdc78846b44be25462bc4a491b44de2d13fcfd16d7))))))))))))
(br 136
(br 98
(br 89
(k 7 11 0x47c739174e57e11f1747c4893f074bccc4bc244ff174dd7f1b1ce8387dc1d3e41ce7799370d2e720e73c3522af0b9a79321c47b265221c44887d244ab4ba653e47de6f708f4e9222448923c909178da5671043917357989127495479a422d5211ecd2e53a1cf6d2e51223c45a56e73f52a5d09d348973e92299a7866bcc8f0ab4ba66130f)
(br 84
(br 75
(k 6 8 0x24af7669b4878cb1ee569d0e73fc7f99e563f53e3f4cb879744ad0f3892227cf721e95c7c95d2cfa99)
(k 7 13 0x3dc257338fa9e7fb9c39e36245eebf1ce17f1b3dcbb868b94e83f976e72fc4fbdc3fd0f13e79bdd565f92b43cbb3cdcf4d2ea2432d5e46d0f5f84fd65ef2301e6952e996af8f8a7a1e1e19dfe1d2af2fc65bfe6e344bb8b90f13d4acce2ecf64ca0c958afa7a544ccddcf150499955e43c8ba1abb17645abdcf07))
(br 87
(k 7 11 0x12315224970e2658cb4ba6e6d22a979fe22acb9b9157383e9847127aa6912389752e95065cdce78a9094b869274aba6e308e28d1095da253f351764684e8ff46b2d3e1157f8c2cb20e41d3e714ac847f92e1ee9765865a7cbb050d3b96d8d334e4e29183c348aa0e13e4191f153489587d4f9075dba45da3d12d1)
(br 85
(k 7 11 0x3d93ef70cb2e51a4c91268844a7dee7f0f3739ee45ce73dc8b9ce53d597ba1f4d4489f2130f3de462fc79b9c23d2a469330f8aa2c3688ba7cba117479b48aaa2848d7459752a1128f1fe7b468e7116d711744a7d32bb10d4486bd64b926a43e564f62f094a838b3495895bfda24f85dd6d158bc241ed2a4fae51a35c6ba1e8b07b974ee2430938a7c66b453297)
(k 7 11 0x10d2ea24991124a8339f532971218391741c4bc252a0cf351618a92e19b218388a99d0944a666e8d0974e873a74974a822d970f35d214d4458894ea0c3fa4683843d967f1968b8a9768d09d958e9468fb2ecba1fb0f65a5d3eb9)))))
(br 70
(br 92
(br 131
(k 6 10 0x4b91643c8faed523ecbb4fdb422d7639cbb2542552e8b87875a5cf34fd0c4f9d6254a710e53aa49f5dc5c27d2e29ca91169f7b845d0e1e29c50e429f5db447487dc847d976a9b6a32c7)
(br 120
(k 5 7 0x8bbdcd71ce7b873cad3d87aa4759ae45d359b87ec3cd795a7c48ece4d5ae25697aa479cd5d2c7)
(br 153
(k 7 13 0x8a93abf1767990f404bb8ba5c5d8f30f3404bb7f92b879ec87b2d2e950893dd0e4ad670f675d0ce95384add2ff1e71f0ce658f70f4b94d454eb1fe972b2b6c3c6593574c057ea9152738a1a14bb5384ae86ff0f3a6c7d2ed122a3452b1fe7b99d2e19cbb1fe8fa5d157990f1178aa2ceb22e1be3e9765a7c26c971ee3e12f2b3cdd2c7)
(k 7 12 0x25c798a75d8e71d6a71fe9795aa429c87a5cd7958339af151fe8fa1e973ae6a9f1ae7b9374ac7bc7d2ed125687a3e4ad0f47cf64645da1e4be56fd918e947d2f35e2ac715227a8fa56a98785493b1f63895bfd1f5d88fa1e7baa4bb448bf31cf743d1910f7b95547d0f63bf6461af3545cbb1524f9170f14f43cce47cf6c78a90f3dc5dc5dd683))))
(br 84
(br 104
(k 7 11 0x39cf747c99bfc5d83a62e9f39e36878868cb9bdb465d65ee890f743d4e23ebb43d8e1771743c41b1c41a6e538a79dbdd3f230fa19cda3dca71ee879f53207d879ec8f93e4b61ecb21e29c891f5fe6799a5c3fc8b5da5a1febb1015d9969f998f34047d92d9da7dee26e97db4a1cb61f07)
(br 116
(k 6 11 0x14d395015f8acafe3629cbf7588f9cf153ad07578f329d8e551333ad0622b1b9b8672367726675a365953a44579fe838ff41dd629caf25a978992d4adce7d)
(br 128
(k 7 10 0x99a2aff3dc999cf2b17e5152a54472a574b3ccfa9908725cfa266e7a2887a1d121fc48d767bcbc7b8bb3dc9799bfd0f5385910d99a1d7e7b1d68389741e2643d0717e3dd4f2faa92f4d4a6ccc8ba0f45334b220e8bd151245c8b96c8bd34facb)
(k 7 11 0xbb0a739cc73d9d72b0c75d98187a565903daed2a1ee5d9ec7ba2eeb3e8eb0bb839d6a70c7a28fa53d2f3fd4e20d335f9ec3fdd6395eecb2c873c6c7fbacf71ce7faed130d07b5387fbacf765875a0eaf15e7fa9cca3cc4cd7e7b3e84bb2c7f91f2fe664ccf7839ed2a1ee73a3f1b23e5f99679ccc8ba3e7fd151319))))
(br 88
(br 104
(k 6 9 0xf71af1f21e2870f538955152f4658e214bb6bc8c7b98e8790f6689523d77071ca5d84ca0ef76b87e8ff43e866d1e65da1f33848592ec7fbcc32c3d9a97)
(k 7 11 0xeb25c43d2e23d77172123f64683b1c22ebb4a8a723ca2a558f1915e4b87592f2b35e2e35c9112a6bc258e18f2312347e12971feeb72ba4255761ee639767b246973adca31c4aa0ebb2768fa46976b8758d73daecfa3fd1320e758bf3dcc73da0c3dd334ba0e75a9d230d))
(k 7 11 0x12a9b9171fe674487d4ba6455e428792d4ac1c838fe394d74b90735c8f5d92341c448fd91a0ebb0f734a5d32a711623c7b10f539ae995d887c247491e8f8e923e13330ff3f47fccd0f34a652eab18e8090f21ea71368990653aeda2cd0539129f08b9c54ec71124b8895791728af775b963222e9aa7c278e611eaf4bb960222e8f9fe973ac44bdc4c8cb38912af25631cf73ad3e72a9c53a461a9d))))
(br 78
(br 140
(k 7 13 0x23ef723ec70bf39e365784f9cb457ba242a49f3955e3f47b63917395ef2311f7e88fa2eff22e2468fbecab4f92372d15ee21af70cb4fc5c79c7e66971ee31caf26e8fc6d339d84fccd3708f99c5c4793e729e71fa2acc8093e2a44dd758e86847ebb45435ef070e5439fe27c99c3491a661f4b397b95ee12e8f083a288599a7e2e2669f4360eeb)
(br 126
(k 6 10 0x2cca6a46c7123879ce21e97c8d8e47d0f3fd2f2b12e29ce71fe3fd1f21f555490f4cd2a9795841cac1ed071f07b4191f95c8d8e43c87b9cf731d66b9)
(br 84
(br 128
(k 6 10 0x59a0ef31d6838f743d174bb2c43d33739563fd0f4b9ec3acca25cb33891246cda166972fc8921c2cdce4b9ee66839745ed513e8551d65987dafc5facef7812362ccbf348fa20cbf2ad44e299)
(k 7 13 0x95bc41ee56510b21d6bf25c871ce7b27c43ce795bc507256835ccf4485357b8b9173554f9179590711f90855c7e6af77988b9434dcc779d644d63e22478ae6ab4f143318b9aabae1f250c7838a77587fbac20dd6f722e8f9ee9765907106f715e97b9c2be0e4bbfc3fd2e638b373cac7f94e9f11f4bb94e20e5a2975130d))
(br 154
(br 117
(k 6 10 0x21c12f778489f11eb313ea792a0229c27cfe975cc3c808b94b899a7c4acad4eff08b2cc9f9288da7e1a2cc990e64b9a602f713e4ad0f12eb99e83351f0f92899a5c53a7e1b17)
(br 89
(k 6 10 0x3dd0f1ee4fc24a5a667ba1e29f0f1eef3668f73cc39ce30f84c947391b8b8717b8f74fc344bc99c5e8b010978b8978784dc3dce10a9c99d013cd8eb9)
(k 7 10 0x5596295095538a7639c420d8eb910d8b9ce878ff1ec809f686d6dee1ee9f4048d89f7bc354e2569527d5e27d72890ab2129531c38a7e4a4cc6719a8322e7b9fe9f8687f89b31d4e5787fccc8bbdeb669809173fc0f331c7e669511f65a7c53d177da3ec71fe8bd6d7297)))
(br 161
(k 7 13 0x75a9c2e4e29721e759ce1017f9ce714ba543ae1e43cf72bc97798eb0eb87afcf7458971eeeb4f8970714ba2c5f92e9f5cc844950112eb94f87ba9c7f0589c61e80a5d2b1722e39c7ba1f2115958e1f179288fa1e9721e7f0e24ba7d7239c4f91e4b8ff1780acc53956137234bb943dde229d323dce747d5e1fe9716225d66f74d8a711eaf2ac8389f8f92b4b5fe9715e4b8af59b9ce30d)
(k 6 8 0x10f8b8f343c8bbae43252366392372c043ac4ed4f1b8b9fe8fc348791f3fe1a43dca20287c1ce75987b21a43d2f80acd8e9b))))))
(br 102
(br 84
(k 7 11 0x879ee5925645ceb87863a1e7bacde6710993e8834ac911164f92ecb2c857a5e1b5ff3918e3fd2e73cace30d08395e5f8eb25dff390e74592f2b388830f6914ac9f3ec64658e21eccb3288325cfa0713d99659a5c25ce2bf2ec04498e74590643d451e68790fbda872d4b83fc3c93050e4aa0c3dee19ccb57a5cda26c9f23e79a5cfa25c41cac3e8f783bcc928973ec3d32d1)
(br 76
(k 6 11 0x9b0e72fe5629d8e7113612f3fcc75395f3912ea1cace30d21e23e2bdf71525e6a27c999eef304f9e54e48d07579561c52f0f2ee8612f1f0836392e53cadfad1)
(k 7 11 0x80a328f0a78ca029f047c654ec71433891b3ac4e5638bbde3220e1073c91f4387d746d80acc25cf73ad5626c4ba0e75c64715389b4643f84bb1c4bc1d1e7159c341e6b3388b34d8b316647b1e321226311e4b90625e56711ee9b86859a3c5798e93071a1a327e87118d0a9717650c7d87a6da2b1)))
(br 74
(br 88
(br 126
(k 6 8 0xc714e4ad8f0f23ef70e55fa1e20ce57b83da0d8f2317e738e7879ee21e6f63acc18c729c43963e4261e7f9ec7621e7b1f647cb4de97)
(br 77
(k 5 9 0x7b43aac8354bdc8b2ec6b9ca87896bdc7bc7c99bfc548e54268696c3cf697)
(k 7 12 0x29a9ec3c59bdceb22c689e672abc3d8729af0936a1a97032d25849b61e25dae21e7bacc4e5065d9ae8790f0f6d77ba5c7b8cb87bacc7351d62ed1b3ac3ae56af3dcfa2364e5ee41dd66386c64388d118ee93d8ab0979e89720da26918e4b8af46c3dcb5d2913687b2ec419ca6910a20cc71fe970b2bf3da461a14f7b8cb57a0c9196643cf775afcfaa9)))
(br 76
(k 6 9 0xbb0ab29caf8acd427d761b55e2bcbb55d0c578af35d56fd14d809a236841b45fa86841ba4838db3d1ce5597e41c34aa2bc832fcfaa9)
(br 46
(br 84
(k 7 10 0x2bc2be0e3dc8b2bd662bc3daec99c0457bcca1a3e59c3cb6e711f5d8bb43c8fa1ef7438455e6871e67757aac2ce367b859bddd6434759172b0f73d9670f16686c048c94d21e1ae59990f3955ebf07b41e024943ec047bae61e15ee918f0723e969ee7b488ff43c83a2c7fbdc8c9d2af7990f47c74abdca97)
(k 6 7 0x1fcdea722a8ca86455faaf0fd6b8455aefd5d87ec8d1557aac4b8f78c88325cb33f87b25c7bacdfab9))
(k 7 11 0x5dcd42bcfb190d74b86d559769b06baec7fa1e975589723c8a92ed7539151ee50e1e9757bf41f6324d85d98e7b116969ee977eae42ac9712e7b32e7a2ac97808ab1e69720da246c8b2bcbf15e8325a729253d8e565a5cfa14e6397e8510e5398e4b97e7b0bf25dcacb868e731caf15e7b98f2314e739ee639ec344e5aca5dfaa9))))
(k 7 10 0x18e59aa439e36459ee39cd726a58d1b2ec3cf7598539524d9ec78acc45a5d8eb91364b87f9ee835487ba4ca71fe878f343dee97588971ee6ba0c43c9f7b9aeb329d32d10ab055b6d0cda2ec4bd0cfa2cc9587d8fa5dfa1b45992e1764ba6c6394e47d2efd36b44429370d588fd1fe3ad7e1d6837bc344c8f67590d3a57e1ec9bb2c5d2964ade63a63e994b9f552e5))))))
(br 127
(br 126
(br 104
(br 75
(k 7 11 0x54d762eca6a7ce5132d7a594354d4b7b8bb3de6b1f055a7cf32eeb212a7519a990672dd062a31444e7e8d8eccc3da0e27cbb43c4f932f7095a8b967a1cae99a91313e879cb3d0a7aac667f232664667e4cd4b43d3f12b094648a4246ba2d332930f046c76928ccfce32b)
(k 6 10 0xd714f2b0cd53c74256d729d767b822d56d70fea73de7e7b1165d8ab99677578b92bdee4f48cbdcaf0f6bb53c8c32d5e2ec65abcce43cbb2bd3f5385ca2c97aedaf1509532d5e4cd7707))
(br 114
(k 6 11 0x2c4548e2589ec95a268fa5c58c8c022e268fa574b2573f38a5d62e906b9ec50d3d91a3e4fd4b95a5d2212374a3e4a9394ea5d62b9)
(br 84
(k 7 11 0x754ba8450cf491ba429d7629e1e1428ca9e461ed1f52c3d9721ed4262c3d2f2b07b4a895a4825cf6951f63212e6712e7b6289ec8d19749392561f67319272e95884a8fb1929227d2b8cb14e9a0887a56514e43d8ce38ca4579494652e20eaf27aa492b8ca5cba1169f2bc6693a9728dc4079a34ce91336927486712e7b8cd05433f)
(k 6 9 0xbb1ae53c3c39cd74595f3f0bb53c8c535221ec75508af2743d8eaa1389430f69d1193a67e7158a5c74835d16975c923424cd17697508284bb53c8c4e862ae4798a695489422846293ab938a5e569f))))
(br 131
(br 117
(k 7 12 0x12b513a427c959cc644bb146684accd378089d0fb978cd9fa7c27c8a9f6af97a6e2ee7e958c98b210b5252a12c44289f5da34c59f897273291632da182eea28d316670d0854f8998719fca61a13f338b8bb40441abc469069f13a58a5e42a9)
(br 93
(k 7 11 0x50c849b10d1f4b94b95e8d14e4b5334784d98b338685387b4b83ecfd1e8d0fa4ca6c4cb16429516a1338689512a42a864351468284cd4288f2151b218c9334349bcfc2661f66e671f64bcfd332162a7c4292a4bc55d3e4bcdc4a8fb4f94e4347d23d2f3f1064f88699d4e2152f334688f2bca09219b8972367e0ce8d99a7d8ad10674687b2367e05d3ead44de9a534ba1f53242a353e264c527e4ca355ea9)
(br 87
(k 6 9 0x4ab443ccb510138b36431911950a1a8d0809c59a4044bbcd2aa90f38a89f9c61a688951a24fd3e4e52b1927279aa4c590bec6893748c0ee8d1bc9f9788d2a41bd3ec59bd8e42cb)
(br 75
(k 7 10 0x9c9e6a90b528438ac61a24489a6cb112a74bcd532d0c52a6b6046b36b7191422b739869e6a94584587d4a9535307d4a8b1868f354d6d3612a9b16a6892a4fc645c87d2e5aec50adc667219b4979aa5f7210d12551a6293940490bcd5245d0d12a405728d02345d3ba55e6a94585c98a2a49580c849cc353733)
(k 6 10 0x23407d42c66429b09b10a66c6642710e2235aeb9106485ceb1272234a120d3ea909f468b9435364044694241a7d5333)))))
(br 116
(br 117
(k 7 12 0x15e770a12c6329712e14238ad6322348cad66a9f135a6a7a9f92b14f3f8caa42355250c5c99d3e16a589c48d27aa94b829e6e8d8eb94809424055291841a024a83aa02b52a447ac4e32b03bad4e246953334b88d2a45489f404bb1772d1773f4ac8d4f0d16a549425c8673944a9cb09c08f213f46952e55385c96a6732d3e2d4c50a15ad341cb514e56a254e5589c51f17)
(br 75
(br 114
(k 7 9 0x5491b577dc7c23d1a54cac13f374acfe4daec234589c4a99591d4b62635c5a97254d363e2a48d16c458a92e4b14d9c6474b0f654917122234a968c8e9a11a54a87231621ec53d0d53172d85a8ab689fc2ada229c9558a348b93d91aa66e2460fb2354d4457952d127a2e65a293234a52b8689b0f7438eac4e33f)
(br 153
(k 7 10 0xb99aad4405728d08b5891a0e339177510fb015ac341c48d3169a2c48098cc516280a362e13fa19c49b2361a952462028b202ab8b838cb41d542a0d351707b96c4d0d95aa44acaf0998eaad8a4ac8eac41ee3aa721279922565098eaad1ad1)
(k 7 10 0x13546850cd56a2c6fb2acbb62a7c588b10ea4f9ae714056b0d14b2ee568b90d4acbb918a10d746936b19fa54a589cac5419faa43141c51a58a5a959595b8b82463ac511f48ca1cac8ea473f5592b48d3f58a35a309)))
(k 7 11 0x50952bf152e729c99aec3447d937a5b963e4e65642495cb57622e86ad44357ea914ebb18a1de3e4de56af99a243951a4d8e53455219c689cad71521fc7b4aa9d772301eda28d13eb92c46b8e735d0ab511973aa5162549f394d107729ede614e4465132e91aa92564ace58988d8e913549b55e24615262a7e6e6712a54b9c4a9a226dcad70b92a5ca1fc8f1427b4aa9d773f)))
(br 101
(br 117
(k 7 11 0x2d457a645796223cbf4e84e87ba6ebf66c6457a35428b26e4367243517878a12c4af2863f91a274b2a795a54ab8cd2754e2e62e9f1194353d918f797a6e2429d2be5625e20e6f21b589ba56bf24295abc8ba7cc64ac7bc3652a9)
(br 123
(k 5 10 0xb529cd1143879178092f47e4268aa48f879c7c47539459522a65f5b9094356ca78b92147da289)
(k 7 11 0x3448ca3e29e572112a46895629395494e1429f4e501272aa88d80c8466b46af232724dd3e236020aaa360291a3f5714262cde422a48ea649568c5423e2e28695aa54e40521033d0552254a953cac4590926b6954687174482866a346869f2868b1579aa865488b4fc5c3f83c99a7f4f88568952a79189f0a746c0415e9f22e6f2109f9b8cd53b446288ba1c5e2b0f)))
(br 121
(br 75
(br 84
(k 6 10 0xa196cdd1514d1f73f9580e22edb67efb9bc844fd4313137909ef190952e921388953d4b934666464b9345ef1f)
(k 7 12 0x35c46bd50126a4d51ab92569bc649f87d26e8f93780cd43ec6642952669fa32404a12569bc66420fb465014ea241c5565da542e8714e9011c51ab913f2ecea27efb2ecba66a866a9f03ea3e9b11f5a963434a85d274476867127e8fa869b5cb94368fa2866d13f4cc747d729350714caacb16692b0b97bc7c9592b909ee1331d99d6c8ea3e95a674d08ed0d564846bc757258cfd1ad1))
(br 138
(k 5 10 0x22d0f2ec2ac2a495629215097450a64eeaf15e2bd1a43cbb2a43ed5e95908b972a9cd7)
(k 7 12 0x13353aec2a54f0f09d53901464d154bdc266a723a0fe3344ca34ce9f90cdd7625e9bc85ee4dc19e6e484e54dd3353aec52c2accd8fd5cee2ed331532b53abc2a632728ab4cd1f9091f68bdc90c3e9a8917643caf18a2ed42242a911a8eaed13373382a52a2a542628cd0fba4a26a944abcee2a48e91da5a7a9f7b9211a28992b90a2daf3f)))
(br 117
(k 4 5 0xa11ca9a8bf54c041dd52c5)
(br 138
(k 5 8 0xa11522ee42c51ca33852ceeaf9b9ce43cbb26acd286e553b44909ca29ce52d43394e34a366b01)
(br 145
(k 6 10 0x8b5f81b4cd50cd53e6709ca0335242688d172d44a9579dc26ca95da662acbb26ca8a542a28d4299ad12a2a987a9c688e631576d72a2508a180901316423d4c5405524f46bc05ca214a9335a2f7)
(k 7 11 0x1ce5fa2c6b8ab539cebb156f70a7394952a6570f0f78f9013463a4ae1e2033515e9590d406962349b5ddb47b976c5908e71ca29cd790aec202ab90bdeb68908b2ec396866d94858c34e52a2d18e85da9cab89827cbef70fe2a4d12fb9c2ecbe344ced721a7a867509434a90d72866d0da21f50d54a9e1e31462cac548e70fad729d76fb2965d82fb9c7729d521fcbb62c36433f)))))))))
(br 145
(br 101
(br 135
(br 83
(k 6 10 0x7f23486bd4fd132448fd4292a25d1ad120268a1a4d5ea2c8ce3ae568baa45489d13a54a868d338432033509d06a3ea36027ac8446c34fe9f)
(br 75
(k 7 12 0x1728d1215c9a41c48d4e8892ad8a3154212b3885d3fa742eb144b60278935155338f34390a35729f12b544e23d64231442656fd50a54404f5969150fd3e9072b578899fb3d13578a0290ae53a1f4691742e9ea7ea5516a90b94688d212957eb4486a42689354b45cd345c89bacd0e02e5)
(k 6 10 0x50a864695317116af1ea808d11f55915646bd5521f49d2928d5c828b344066a336928d508850b933a34c508d68aa62e55e0e9f)))
(br 87
(k 6 9 0x1d454c04e512b548549f4a17c9cb3712dab8f93444554268a7c284d1958d14fd5dfa72c7caaa728087722c9f8d939117010c57c8fd1facd68a7eaf07)
(k 7 10 0x2366b0122c2e4a9468a945c6c4648d5c88328552eb4fc5c1fb71404b8d66ae5c854a7d2e067548a12794e9f8dc1c728e54062e08b27603174b874901396ae8b1ca548a94f8fe3e4e545cdc46953178d85348d80a42a921c4ad2a7c9394ad52274a972cddd6bf)))
(br 116
(br 99
(br 70
(k 7 11 0x23684d548db5d1d0852126ba3a6d8d88dc74d72d93f4bc9f33a840ba9f4889a9cc855082cbf53578ae44f63627e8da46aa4fc535a32d95aa446d223f53f0f633cb6567283dcb4a7c6dae25b1f8484b6935f4663ab1)
(k 7 11 0x2ec256b39a828d15a2a1142b91a28f8458cea19789723aa79fac44fe36a911b4bd665c836a5c0f73f4bbf562e511fa884dc5441aa67e728b114e5d9761229cb11fc9b0bb509a253e0251562a9969192c44065a40636a98685393f54b442e5094f87d424ea27d32a10e51a47520e7e9784192f2b09796b963e1ec36cbd0737ac5fa95))
(br 107
(k 6 10 0x46aada225ab172c7c1ecab3887b2ad1a2d4b14dcfc3944f54ed12cd0a1ca59a6d6a1ca2d5672f2fc5a8b90f2b546a7ce612a46a7c4fd364041f67ef14fad4ff1b10d4a9a226dcabb)
(br 95
(k 7 11 0x84c2c172e529bec16271729ec54909338a90ce9f4ba2e8b080aaf1745ccc398fe3b8b32849f2a4ce27ce5ab89f09f7aaa54e2cc2b33513f3f9eaa454b966e13934a2c549fe2f1b08d5a91b5444f9233f21d522d4b107d43aa5ca4052b0fa9e91b3f11a559621f48d54b966eeb)
(k 7 12 0xeb1fe7e8088314c565092eaac284b9b8a2c1cc8b5a85c966b53f850cf4d15498a4b4509a280cf51b1b0fe2d4e22849aae51a07da6a7b3f54bad3f1708ba1a2a5a23451617254a34b533a7e3627c4fc357707))))
(br 126
(br 104
(br 123
(k 6 10 0x4d9f6671ec5894e6f2bc1bd4e598f614e6f33a4412c9b538b929cce254f95648c8b92568612e917dc26e29f02c52b2584c3c12e95579622be32e5)
(br 99
(k 7 9 0xb10fa991264b89fa0d524bc41cfd42055aad4532cd27e4f91f4bd761172f4fe562b33d0accf54f51878b1465ca851135092f44c87a0d624655217687aa443cf69b0ce9f5c9194f48ca0f5512f4b53d36a854e8d15e4f87d8787dac5ca1a4aca8a3ea647b5d93f2aa3da0e8fcec72a3e83d163216212eb13dc7e1295)
(k 7 10 0x21ca1a5c2553e5d9ca25d2357072d5ea29924a5793550d3d4949eabd0e494accf42c4ab898b11c4589ed2b5125a89a56254b9a18b12e49592c252e24a53e7a8523444d0a46d4459d6492a562148da1c254f0f17625abb25b0f4b82791650ccf1b2370f1254c90abb4f8a928499122c524a8ca555f07)))
(br 99
(br 80
(k 7 11 0x8517483a349511a44d079c939515f210b9f9354e61f1341cce42489ab66d3e49ca12954cd542c8da24d2a43d3b1065c5393e4ce5dc4cfa4e57214e9f20ebb20e97ce52b09f83be68b3d13e47d2f958952a50a4bc54cfccf19)
(k 7 11 0xa909ca56b34e9527119a56d2f3eac47295207b27e672154e7d58c64166579bc972a4e20de552720f70f4ae9e4e4bb0f72b9d9f48da5e8391f3d87b2ed2b8cd1495a1e5da330958a549593a4ac53c3d1a037acd263952e852aa538594ba3417d0a55c7b4ba741be5617c419ca879bcf695588a916487acc27d2b0f70f9ea35e2b9))
(br 123
(k 6 11 0x9289962a440b31d92ac41747b53a845885d42ae41329f84a54acaa413a84c3d664f8b14a943351224748e9f56210684ac41527baaa452a214a2cf542071acce51d62be40e654a463228b192c572e5)
(br 131
(k 4 8 0x46c9d15527d2e579769513e57a844f95ec5)
(k 7 13 0x5553d27e8ec64599cb510e59985322c729ed331f6958b972d5d2e254213552ed2aa10e54ad2e12a62cace5ab9c55f1f0bf5494224a78a7d7210958a54a11574fae44f572e543884878a766ab924a0bb43156675cacc44d8a3c64a1e29d5caa44ace23daa207195d5c509ed51898a92ceb214258cae12950b15cb952e4241430995a7c788a13c6263c6b2a90abaca4a1330995acd4f0f)))))
(br 131
(br 61
(k 7 10 0x8fa5c6bc6cbb2d68f91d908b5274c51af1f7c8cd40446966d768bdc34495588bb539722ccb94d858bdd2f47e324bc7b9771f54b1c4a9a225453b445cb1d1a25c202676bacc59972c74d8a72026892a972a2acb1d530f)
(br 76
(k 7 10 0x99a36c73dc25da25989b63c3c468955491b85abc09b54b1cbe3461e314234cd68aa4909526290146aed3e10190a344aaa431e02273595153f0b57d5c2a4b3878b311ad13153e57a4443d6218e4fc6cfb03e99d3ebb4688793f1b3ec4a8fabb5490f0ce5da7c1f50d66b1d36a7)
(br 66
(k 7 11 0x1e2c71392ec2a5163e4c74d9769fa8a333308691aa737850ab2a711a911a2f113a54be53f1b1166891a24a86a7b1b548c7484488d2acc35370f1f24f9a231cb914ed14689f1425cb1d2113ef94d91f166909a29f028a6d8f1d8c84fd6552f7)
(k 7 12 0xd721ec721e80abc809ae12e9512e8b12ed1878f931d0f12a7c895688a163c055e2349d314a928ab508d31642275e2b918a25c8b46b453f5709d639a225c875489712d3dd2e7523e875986743cf725c11b1b8b84b9e28d6389768ae4a94f83a98e7ca1a25da221d529518e7ca743c61ac557a44999ee28654a54cd0d1668d127de28d8d9397d8f743c9f0d24f90f46b1d36a7))))
(br 76
(br 151
(br 99
(k 5 8 0x4f51d21a29ccd1f4d7689454747d33542f11153949d89a3b01)
(k 7 12 0x3e942f51228707d284ce22c9f2cd0e3babc19e362af0f4e43390fabc85ea5450b0af7acd499a368984ecd5eaa9809013148090e951019aa7c545213b89d80aa5d6bf09f1397aa02a98d8d12a4545a31d0508fe39a7cb39a91354bd61ea71a23d4855989f26ab3398d12cc7387821c674698ad139576d709f92a023468a5249ace423459a766b0110135e87217a8c518b213963af7))
(br 141
(br 107
(k 5 11 0x2ec29da229d2a6389c8246869b7899c7359c3c5a9fc59afc5a9221fc9b2354e9f)
(k 7 12 0x62aa454a42f523af940454880aa4a73f901578469f468bec53a853e0fe11ad115295aaa7272bee7ec70bb404fe1fd8e4046888d80c5462a443f91aa74f8809fd7f170a14f8912fe2e27c3da550e29e956389b234a907d3d5527f27aac854c35d6434a17aa554f0f202404e55a95218f015787f12a7aaa4c51f31d153015f866a3b494f4acd0e1e404809a262a441cc437587d3ec9610c4b4da9d3ef7))
(k 7 13 0xc57c89140552eb0f984c7c1fc53aee7e1fca8a7dd71707d3ed9a4ab1c18b3f2ecc784b5c2cc952a56213e54a9c5498a917584f6a257a548b966869aeb516635d8e3d5529d8093526c4f92e53aac1f5527f09b599a2d778c3c22cc72ccaba7d3a66845be45aa54b313a9fa183354e9f2024593e5abe4c7254fe2d43ed8ecd4d8cd2c49115138891759eb0f1d61669d45deb015486b9ec54a458a335a2f7)))
(br 107
(k 6 9 0x911c4b110e1dd3d5991aa11622c5ca2e58e1ed669d25e1a4871bce21e263a74953f8d146a9c0a2c72cd3a2cd420a13c4f6b35aa6c1f6788513891aa74e85118e39a35424556a9f)
(br 99
(k 6 8 0xa92e454a327d21eb311a27e7a8ca8450a1af91729c97654850ce46895355af8a12a45c89f6893950d7eb213ea93969efb)
(br 123
(k 7 10 0x952e4a914287acc23ab3978ac9eaa9344b387a9c5c96a2ab4d4f5520b97abc4b5599fc2354245d2a2c4a1245662ab4d1233d548a92c5cabf0d1548d12d4a1ab8a94883891a9d1eaa90e25491aa104346b454e9f)
(k 7 10 0x24b5711a2929e976a134553170fe548f5469254f4a91fe721fd7627ab32a4d1068a369e344a9acc34469434a952eb13e3c5663c48d28552f587a9c8e8a93d9222451d1524fbd4ee396ae254a927d4e1c4952e47ad5c3d5523ad3ea7878a927c54bac58b966e3941fca987bd62ebf)))))))))
(br 73
(br 131
(br 99
(k 7 11 0x68aa48791b41ac446cd158ae44f91b80857a0d524d92d8586bc2d1b16c46d3e2cdae6f2b68985b9da36831428dc3dfa9517222701548f78c8b985854972710de4baa67cac489a328da3aa17ea741c51d9d83450aa98d8a1152d121e6bae5e24642a68aa134485a365251b8788ccbd296bae446453d25422c5a31d7e91d11657c548e847c5ec72d22a54c6dd28d)
(br 87
(k 6 10 0x95232b5044a7de208d75c3c46a7ce21c497c3522c52167e89162b440ca712553a5a84dee243de22467271629bc549393a48d9d70f4a9a2b1)
(br 135
(k 5 7 0x27ca1a5427d72c509527d6a22d630d0869fa852e636b31166582167ea727e3646d2f4fdd6a9)
(br 117
(k 6 8 0xa903898ab337a5c54a9c162834052a2d4c559a3c4e9010baa15a84eae44790ab58591912ab52e51a27441a15529f)
(k 7 11 0x16b1a25487eacca92dcec4856668952fb1421c58a1229f5cc2c858fd8e9ce2e53e1fab96ba2c9ca3a37846cfd4e166b51621dc955a9cd1e10b5f1bcfb0f2388de8b05490ad14689d2d4de3148d7d99d3f1b1665494e6ba6e35df64e49dc747dcbc9e1f66bcfcbe1ae95048a35625ac347ebe47e8b146b44de0d146ae47d8739d95f8d9c47d8d18da153ef7)))))
(br 126
(br 135
(br 89
(k 6 10 0x50d4b46c1234b1ce6bd0d2fa484aac4a5a86a79c66a39cd7a989535c4bd8e12a534bdce2e5af4b46e7f25095284b9a783c4bab96ba132b)
(k 7 12 0x508c735d732b14b639ca2c42c8fa395aeb93140734e91672ae4c5a7d365697152109aaac52a2a58a27c0e32b53b1c44ccea9508e51625cb1c50aa4f635c8e8a9396863e9aeb9152c523a898a9299aea14bcfc2858e0c735de2b90675492a39cd74588b19a6763a865715))
(k 7 13 0x27ce529c2c4b93e91e172589bd664ad42254b98584a9735523629ccea123e264642ce96344a123850c54df2b16692c2c2d8f1344a18ac4e5ec70e52ce160a145c4e7e44d8ed70af95854cac18e4aa8657150b92858e54cfc5098a92be636e711d9f828525a5c756614ed111da7842a449fafa5e2866a2335f4bdcab307f27d0a4abe636f7))
(br 116
(k 7 10 0x22a59a6f1b0a92bd2f8a89c9524350b2f1429b91b158db1c39616d7052e5715578a5a5c22d5e63c562622c4ad52638c568c5636e716a548a9234bf29c53952e78a87f598a925c54c5447a36b3638a92842d48d4f9e41f478a356a53a3dd717)
(br 101
(k 7 11 0x1f33713e23d7e08d5c883285529f75c5c5f8a95391729e2a1a4274c52528d5ca7c86a2644e024e525535eaa9172e54b85cb944e9caa90e554a9c2748ba35724a5529f75c3c54a2e1725895355066aa6022e5cad1a689545c87c345ab9487955434fea9758e545df2f7)
(br 141
(br 76
(k 7 11 0x1ca68aa44a9530f12a2a566af0b3578771015aa54fe21c2d4cd19ac53bcdc6290f21a5098b1d9fc5d16bf101395a21fca97587f2bcbf7c84e9cb3526c68aa566f71a24a8b53f8f910d87a54d14d826e3a4592ab56284861a953444db1552e70a93da2a7c966c7)
(br 66
(k 7 12 0x16a54c5c435521eaa9a696623486aa5d62c4731626896c418fb9ea1a68aa45c9a28d8ba9c4383facc22e7e59ac62e3954ebf13e2fd6629c9f688a72a4438feb31229f7592534468c35f2f70b11ea86aa4f68a88691eb12a5f223d0f1bd66c70c7345722556a588236329e964fb04a9a3599f9127cc3552e7)
(k 6 11 0xa74f9670f1421e2b34e8338e68a98a46a7d6a58c5c4552a2c44aabda218a3153b2b18b177cb9c59872acd3a5084ebe562c7)))
(br 76
(br 151
(k 7 12 0x9aa16638e71cad17b88ea2c549ee1f4d0a98790f1cafb7b8a96388b2bd1239cd72bc26dce152a735deb0f1e2c70ee3f8b52f85b53bdcdb3f15e42d8e47485bd61e52c9b1ca7aaa5eeb3068aa487b15ce43e03151662cc7f2a5eeeb)
(k 7 12 0x85b1c9fb5c89b9c7d91d1228eafcd74598e75c5c549662c47d92a80aa425df6bf16a7f8bbdc5487131462a2c38b1c4acf695a68c531c5a962950958698aa99f9430f55498a057a54b6e7a191f4b13a2555262cac5a92eb4c2d6621662acc5998aa915380a55d70f))
(k 5 7 0x256e7085acd3a42d62c716a588c79f8c552d0b59c3c334a72d62eeb)))))))
(br 154
(br 46
(br 76
(br 107
(k 6 10 0xc722e1222deaa10215a31b3f83cce99faad162369fb4576891013c64a8f8a73ce42970fb53976f908ba3e8b9f91f6391f7b90b50c2151639cbe1e2843bad478afe36b3)
(br 123
(k 7 14 0xd13143acfb928b33ae3741053c3427d4ef58d89d0bf20c963b9f6669c466bc64b3914e25e8b24aab9f868d2cab4bd1b598611ea92a1a7175c3c1522852e4fc7e7e4951b1531f7c91b1568dc7d66f31a2e50eb2ce5e14e7d844a9d669d2d64a344972ce2f01)
(br 99
(k 6 10 0x14e7119aa11d26887da6e879cc66a126d50c54435013a54e335429714e68942f91a20e6a14a9014e9cab3)
(br 139
(k 7 14 0x2cd3d152cb12e8d892bc6720ea8b808a922a8b2ce1ebf1013952e19d39396364ac8ab2cf58790f395d6284d15da9c388bb5088d9567f22c1a31b4686d1ac7d99d42bb4487498a509f71b0a134636730d18d9fc80a2c80aee2a1f71b21e735993f28272ba41c4f2cb4b87dc94f511b78c3478ba5d69f)
(br 135
(k 7 11 0x2246898a80c5462bac449d6598a925eb35f83cd1ba0cfcb34553f370bb2a46892aaf8a862aa5d62373d395668715619671224c52853e1967131552728809a4f559a5c809429f8a134472c062a1568dd64f55988f2cd0d1254ec05d6a7)
(k 6 13 0x1425993f1b10d3d4ce4542a4b333c6ceb958143453d4cf1b24aeb4fa032f1424b92f11555d5d1b21c3462b37196974f844b347da1c484e250a5de625466b44a15d8d1728972364bcad7f1f))))))
(br 80
(br 124
(k 6 9 0x47c7bb2c15f2b44dce7b9334fcab9eaaf2daf78f92b44d1f6bbcc2d48520a127a89bb1cf7085276b284b9eb613ef739e8a0af3b90f1f15e22caf79976e709fa2bdd2b1b)
(br 89
(k 7 11 0xc72fca717e63cad0f1599e9597da7c18e7ad712a47e8a0f16bc6c42a9f0f5c87ba3e1361f4966bf415ee731e2a8585fccc4fcfe2e4e421d8e750738ba7c5ca7ad78dba42db412a90f10ec723e87a5d7225c80a7a9d13f47d2e638c725e1e57a56b221e43d8e8521e977a88fbdc9b93743b1d9af3)
(br 138
(k 6 12 0x32c21ca78798e73bcd2a3153d13e4598ef33a5af5909f31d3d4688d1fb4114e32ce98b8e963d652a551ce659d279c247399647c63c3cd17e8af23e9f152e731de6cd)
(br 75
(k 6 10 0x3dc4a9099e9730f21e25a9527ca98f8c723c9fad9131414a9531f9fbcc47c9fc5d6a47c5663e8bcb48bc248992d8f89f8bcfd2ae904aae6564fe2613a66d263efd)
(br 68
(k 6 10 0x54afc54c3c46d7e739ae87a2c8b9ce6b91743d4ebb0e729de627dd247d0f65abc5493e5f91b458e75d89f0ab4fbcccb7bd6c4f94e29d1e4dca919ad13d5e6235d33f)
(k 7 10 0xa723cfd3a429c8f3cc8da2ee97adc431dea2ed09176f574d04799175f86bc7d7625e8f91facb9c738fb97a3ed708b19e5622daebf8d82154e7314ebb1175f9ae8b0fd5f879d654ea9878689530f3dc39de62fdae8b13d4351f73aee7e7b))))))
(br 84
(br 116
(k 5 8 0xf127e5d93f411ce8bc04809e3452821cf1b13f17788e7224b368d642548d8089fc5c4fc6de2b9)
(br 101
(k 6 9 0x1f2b5234ab0aca25ee1ee8bc0516bf12a458ab3451246abc809013451aa70b922433b451a1128b3ad7e9f1ee8b8894049296478c34c51213fa8662ae61e0e25cc863e97)
(k 7 10 0x5cbc446b440e78d8b387ae5e21ee21e8d639ecb368bf415687448954b846a2444966af29c4fd72978786292ab512a689128d092d65122027f59aac8c8958fa5dee1728d0d19fbec4bacd8e16701344449664fd2eb91199088fd34896887f80a540e2472cc7745b15cef3)))
(br 78
(br 56
(br 101
(k 5 8 0x539edef4d116404b97285cc5d0f4fa5c0b995a5ca7878e57b8a727e2eeb)
(k 7 12 0xd739cc71d67cd5c808f11774ba2eeb87cf457a1275bec63a722cc9e2cca71f2e735ce631cb3668d778c6c599f61664bc3c9f9e8971e2f92b2b392972fd2562554e116e73dcc73d8f714384ab30f24a8cab25cc7d2e12ed713ef712ec7ad8e735c92972970975cb1e7e19b712a2808f735ce79c99a495194052e605e26923e879729ed65661ee73abc4dd8e999ee8da9df2f3))
(k 7 14 0xe52543cc7987394ef33ae1f533ed132511e43d962cde6f531427d962ccc721e8fa5de6b92667587aacc5392eeb878d712f59972c714e44966f77991704f9fc8d13eb94bc3c225caf765c0422c9f628f22c91b1ee73a02f31ea809e5664352516701166cd166f5448c535c8b9ce0ff1b6bacd72f1))
(br 74
(k 7 11 0x971e6185763a4cb4baac25ce2b30f33a4c21d6cb3a4f338abc8c87c9d68f22a39cf77c91f3dc9fb5d2ef312e80ba4c21ec23d3eeb0e73dde639d1eb31ae849d265896c7d0f166f74fde69738ad427cd73cd2e13ecb0b3739ae6392ef39092d80ae43cc8ab5c749aebb5587ea14479d24251b6b9fcbb538cb1d31508365be55ed1)
(k 7 10 0xcb1d2b315e35d165d8e932d2eab0acbcd164b8d1578f33a5769f035de6d155857ba46ba3e2ed123c4d78abcc57b2d3e8d035d0a3cd7663a354e1d68d4f82cde28508fa7ef332c758f19fa3ee94fa352eb91ca394b347859ba47891ab91e63a5ca714b822eeb38a3c3886bc558a5cbcc8da3e4fd1b6b87122c8a9671b0e2eb8bba53eb5))))))
(br 76
(br 37
(br 107
(k 7 11 0xb13c4553d47a9c4e913e272bf45a845d9ee2fe363d4639167116a952861e09d9c96b1b17e8b2ee7e7b1ea7b84aa1ab58d8b52fc9796b0d1565fa751618c86a2c869a33f0958dc5d768922663845aadee47d76f923e5f8a1639ee1cc97a2e1eb3)
(br 99
(k 6 11 0x21a713a48490d66a843449d2a50625466b44e9468334e3251f6d13a45488d589770d9f9ec335a2345d23344aa12669b543151ca435014ebe43a447d2f7eb44a142839a852a4053ab3)
(br 123
(k 7 11 0x8698a80ad41b4e28098a4051744aac549434587f18a46e1a8b9ca02bf095226a620286bacee47c87a030d45abc8790f9f866b462e25e8bc04e57d91712a9f91775c3c8bc061aa713a4289d202953f4f316b2f5790122f395facc33aae2d4bfa18d17e8f511740556890f2b31ea92a02eb97886bae369f)
(br 139
(k 6 10 0x27272c6c256b2848b37a99b0f21e72bac2850d4a99abb08b2ed422367f2ac6686746d1abb44880ad46d18a74a028d3362a598599f6f509d7dc9446de30d11ae975a7c4e49c9fe361fc7aa2e1ebf)
(k 7 12 0x1152a444b342028f224c5202a14fc3c0ce9f8da3e18aa91129f87afc9f9668a86691546a7ce51d6254d122c46a7d124bd670f5783a4c58dcad0108a9d6629fd52459670f1169f5fcdc1532f08933a7e36143434fe5da7c959ec4786d50a1b3f0955099b1519a47a1aeb2ce1ea7)))))
(br 19
(br 102
(k 6 8 0x20c20d7e7ba2c43ce21c58aa923e20df68686d50b1c7892f21f213c5ea6286725d152b62fd0f979b5429f0891f7152a9173dc1545f9fc3d1ad1)
(br 70
(k 7 12 0x23ef722a5392e0d297bbc3c35e264cd158fba4212a13461e3a45da844bb463efd086cfd8e2fcc78f8e57b8954fc5daee8921aeb87845984589cc45bc444aedaf1b0fe3acfb4788921b3f3ae1e5f9011a2e514e4792f0f65853b9463b5dd3172923c61a17e878733c5ae5d9ec5395e4f9135da2427d427490f45e03151d2eb2a85a95e40576891d280c543de02eb348bf2bca9404d711275a7deb2f)
(br 78
(k 6 9 0xfb09f2a5f6f53141528335deab111213e897abc43c6563dcc77984bd44ac9ea59bc61e4e4f335c9f7d9ca7125e25e729f7217b92b1ed4d14e47a5e72bae1e152394c753d3447a5c9eace2f01)
(k 7 11 0xbb203150694b92a4553e22e7ba1e7159ad43f8555d9011e91f0d30f10143d7f1702a9ee1e4952f80bdc348f144887a5ce2d75a951284d162c3420d6210f59a2a554254222ac722b0f35cf768bf435d621ccbb5093745cf70bb9f878db69ad75a90172835cbf44ad435d6a404a95fa54d22247993e6ba548b8d758ba44f9ae43cd727d2aa18485f95e5da85ea6d))))
(br 89
(k 6 9 0x79a1e809aeb512a24a713a6127a9b497a56344ea3de024bc4ad64f58792f17f1b6bc343dca735dea6290938a74389d21ae95509a2fd)
(br 117
(k 6 8 0x4052b0ce80cbc869d29c9cb170a97aa022a58a86843a3446d0e53c352b0f0b1868c5162a8c361e72a02f7)
(k 7 12 0x43c7721f17272729763d50d87a9c2561e43ce553866c95395fbdc4e8d1338fe0fd478beab16abf4590d5db5c3364a1f68fa34cd6894f7488d274cd86b1c7a8f521a879e6cd38884b1cbf35dd26d045ad61a7e93a1d268bf50da28c50e58bba612434c52843885f56cead166a5c17687a029507566b455e3a4a111b015f8809a2405d2a911a66a858f15)))))
(br 70
(br 116
(k 7 12 0x11717245c39c7d6254b1c13ea98d8e72671f57a2489a3e22e2e868d75a85095278bd450a2f094f8e70a145b5c4356254b1cf62a4549fc5493e72abd133f09f35d165798e45cd70f35cb1de21ceaf80c547d8d78582e501a7b9d3f8987293f3f13f4cd6a711ae5cac4d18f82c4dae517284a024fdca398ba5c4f88daa66e0b978a7e2eeb)
(br 126
(k 6 9 0x11327f0f66aa4f627cc711b73a3f453362aa118e31c45949549ed4221e4bb1d6235d1b2570f78ae447d8e1cc84a84b96b91f7b813f0995c3c588b9a4c7d2ed1)
(br 101
(k 7 11 0x46c4fbac75cdc4bc7c4b89f75c5c4f8bf0b9758c54de2a9f33875a7e2e3d42a4f7591e2809431507f5492aeb53862ae4f50549a4b9a6c044fbc44a86f14d3e713452f0f0e540487a3ef34b8b11ca7116b017590d2332115286bc44588b9177a965530121eb112e5888525c7f53b469af7)
(br 121
(br 55
(k 7 10 0x10f47c12ed1738d127dee63d6c43d2e7b8d1738b92858f3f0c75c8e735c5c833d3d42c7b08a142c546691b1771fb78c52e4a111b5cb44ce3d4a1968f7808464c538ad427d1231d424ac8fa5ce2af2127aa9c638d127cc73393380ae6e225e8f9732117262bc45c94ed11766b95e232a77bc04d34d)
(k 7 11 0x2e47bd6c31ec22bce231c84972284d12e712afb9cf616ab94bcfc254a12a5ce6b8a163c545089fb5cf71425c8cd2e453972255538957e9ae73d87f35cf71ae345cf3f14e29dee6b94f425cf4d448d70a140552e70a75c94f50b1e2a4b))
(k 7 11 0xc727c5fa2e7390d19a7aa7c7899a899f82eccd4fa862a43d1775d84314c214e9f789a21ccbb0dac71123d92d4212a7312aeb58d34668f629caf4489f45c4ac3dd671053a7d4210d53ac4b914ed10bf869eea13d8739ae4fa862a152bf27c4fa9dd685)))))
(br 88
(br 126
(k 7 11 0xc7749d45986d50821e1eb31664b9d5a2cd1ce7b98e226c721e63cf54211f72a5cc75ca7423e8dacc975f91b273132272f0a139c7d8e0e71f46dce2cca118e59ae45392ed1878d116668c95ee8507ca5639a5e3e4e437cbc25ce71f638959771f1f31b7391f10941c95ee07b9f92e6912f130c73dae423cf74b92b50cf759c261e95)
(br 116
(k 6 9 0x25e565d88fa5dae9508f22c973a8b325ceb428d74a9341d52e0bb35deb3f3ad0a25a971aeb32725d8bb25daf3f3ad2b0d12d3ad2a2ec9f8958db5ce5b692b3944bb5e126d)
(br 101
(k 5 7 0x43c9c8a194e9587bdc8f9eef925e8b9ee116a915e4786f53a561eeb)
(k 7 12 0x758c72fcd7368e731c1cf3f3ad06bf166d786a543d9f213743ccec72fcd759a842fdd63d837b1cd759a746688335c75c3c6f2a61aa710a2cceb29a38cb52a3d4739ae951ce6b9c53a2cd9a1428ca74cd9c8a11d6955a8b525463a745facc2fcc78f9cef921eeb868a7a14b512b0d139638fb1ea8b31d2e31c84b9d6635df29d0854b90f59b364a8f))))
(br 58
(br 55
(k 7 12 0x12e5da7d0d1e26d13e65b34b90b321e8f3a419e3687b5c448e265bdd363cce94f8395e6659d28921a669c52eb5065a5cb32bce225caf689729517218e7592f8315e758d7202c739d664bcace29d16a5d98e1670d2750a35cc711e429b418ef57c9669d7989babc973dd9643473aec6ba5cc774844df24b91f59d1495c25faa1)
(br 37
(k 7 12 0x1ae224f92cdceb517207722cfe47b9c389ca86966d75aa6c1fdce344cd638688e2cd45aa4479765981e9c55e5c9011c55231cf768a542088f4a8739ed723e4eb2cc639eef332e021530d3d4b9788d731c5f91eeb17e639ae2bcbf7b90973be4458f6212e747acce29d1762751e46d7e1fb0f1fabb6b87ccdc7eb9d5e07759a147ca3d8ea1)
(k 7 12 0xb37387c966e735d364352eb510d479763a4cb4b966484e732c71579a25ca543a65a3a5013461a3459a11f2b30f4bb45faa918e23c7b2cccb16628b3f4bba61a1662cd8e25d2b457ea8420847bed2a5c8b9788c7242b339439d66b93887da5c31de646df6f90af25de67eacd429d)))
(br 52
(br 78
(br 120
(k 7 11 0x13d0e33743de643d96c51ee23dce6b8e227a713ad4e65c3427d4e598f70a775c3d96f50b37b89604b75c3d97010eb87a2e1e70fa987ba7cd708f59c3e7a2cc7b8712ce1f4f11e6b966f50a787a2eeb25c94879d639d1743d2e2fcd74586bbcc87b2d3e35c87bcd66b9)
(br 128
(k 5 7 0x45c7591739d670f2666b9211ce97ce58e534f92cdeef322e3ac978788bb95eecb)
(br 56
(k 7 11 0x31de6f50d77d9970d236728cb3f61e1ecb325de73d0b30f6759664b879e62cdae3ac974fc945a8f92cd7e1bcbf4ac8db5d0f428b3668fd32c7ba1ef34b8c71164fa247da5c3dce78dbe48d9e6b39cd84798e532c9995ef38c89c9e7337a88f11e9f15f0f35c998a757bce4b21)
(k 6 10 0x10a9f35ce53cc7b9ca75b2c1ae57c7de62261e0f739de68925847a7cd71ce6b95ef37dc94658cb18ef3a98f37dbd439cc71259fa1e8fa6697798bf21e8ba5d96b9))))
(k 7 12 0x6d1665da6c479d265a7c12ec73450ab910a18a3151659bcce9738e921a856b8669c52519acb0f13686727ed786ba486a152e1d238a153eb516a668f50f765b14da0f70834f97e53c6de268c34fd42aa46891e658973145791f1ed76d1405d216ae90f321ecb54c850136901868152c735ca73d8f7176d77c8f71ae5dc7c13f3faca130f4bb45fa95))
(k 6 9 0xa10f739d430d27420268a565a2a4a136884a84739ef014ebcc1565db5da2fd14216a3cd2aaf8f8b52a486a368fa85eecb)))))))
(br 55
(br 172
(br 126
(k 6 9 0x9c9c5f213f3d10747df2914aa7441d2a47c47ce29d7cb1441de225af16389772ae410f4b8a783a3487a0e959684ee0e910af83a564a15e9109757a5406596a7e9746ae63ed1)
(br 98
(k 7 10 0x99b9c3463e345cee909527df24345a942f97bb2c7c857accd12665d89fcad5ef9739ae039a849d8fbe5eef30f74fd3e254389724aa5c4fccc9093a4abad661d4475f268a8459a7434474cfd124851a9f2764b5a2910e94f92279a555f07)
(br 133
(k 7 10 0x3cc27d2ecb074accf99bafc1e69f1e6b39b85c8e59bbcc72b2d2f0f1e6878b54545a92a4e9d2274a4a850ab38db5c254a15991e0714053a2924acfc6690b3750acc394b39b83ea5e7e1214bcfd3ab979b1c9ba0225c854a8c72924acfd3a27f0d31ca2b349d096cfd21798d16589fd7496a429721a4ece4e295578d11214fbac458b327d2f3f2924f8a12cc9f9fb1d7307)
(br 77
(k 7 12 0x87b5c45b9c8d9ae27cb387c9416b3f739ae2749f2545cb949fb4473a6eb38789d344e51255abe5eef316a4fdce46cd18fba412a689ca97878869ca1f5f2b57bb2c09538c353a0d78791d43d334ba75662557307)
(k 7 10 0x2545993e4aad47c96618ed713787a3eb379a742ee1a6898e31ebe29cb934422cd13d9d6a14291f14f0f3dd9618f1318e6b9cf1b21a4f9a31f7488d90a4ec343a55f50b1c9f8f79d8afa1636d12022a69fa76718690d74abc9da361c4a768ae60e8d)))))
(br 190
(br 126
(br 104
(k 6 7 0x4fa1457895639257b8a4a32a128cec246a22543da4451a48a122a9114950a14cf2f0a16287b41c8fbe452e3e87a5d2b2d)
(k 7 14 0x2927125441c92a15e2b92360cd838ba8b0da850ea959fa8441e7287ac4215621494390647cec9ca533f232a4cbc4e5294bcda85508929c4b9139aaa324e44ba0f1da4a853a2533f1633b24a44e932f113509632d4ab1c39cc735d3a4751f2364fe3a4e6268fa154225296c7c24563254a847d0750ccd8af909f91f4b9c63244c4bc7d6208fcfd2e910978fac572e5))
(br 98
(k 7 10 0xe93cd0720e335e70f1258388391f2587bc4488b327caf0e29511d38a860e20e7ba85970d0af8390f2ccbb798bb25a8e92a48abdd2d109f3dd960bb99b9c1ec5d8fbdde6272f72728e95f3f1e64fcce0ef9)
(br 133
(br 131
(k 7 10 0xe2a12744e4e29512a4e91e0ceb54f8a2a849d1d280a555f1b13e4b92a4ea424ee1aeb08b215422cc58a3ca12e53a4ec90a5af326f014ab1c458b34e874a2ceb5a8509729d0b379a558e2329d0a179a54869d2b519a8eac479ae52e1d266a849d1e63cce29557857a549d071868869c5d2b5097274e274ae53f3f)
(k 6 9 0x729e67112ecb11b3ae5e9f8e93e66ebf03cdca9f9b8e54bc3c4349ba52e5749e622ab52c4255d23950ab38d88f87b5c2c51e07159a7459a6e0bab39fa842e93f3e93f4eae5e6c7))
(br 140
(br 78
(k 6 8 0x4f93f638fb5993f215cb1b11b598b33942ce5ec728bcc759164f91b0714fa3b3f23a80bad6612138a026911b808fb909447bac58f07)
(k 7 11 0x74a84435624844ed3f8dc3542850f779b949290a2e4912fc8d9ee2ce0f010b383bacba23683bae1a23c4b9c4538a1598e93cc9157974690c73de72b13ea542c58e31dce0ef0d344c72cc599a2a71d69f4291f1a2f7658673ad01032a2ce227e6720c9f4294442a3a21a85166639945998e7d9cac60ecd))
(br 77
(k 7 13 0x1ceb312af71f22c5014aa5c66a1e4593f1014ac3d2e710cd8d889908a19ca4a1fc973dc5a9a259944f60b32556a9739d331af1b12a6693a5a8fa12e66db5670f38bcc1f2b5839ce27cb6ace1e39c87b5c2c59b074590f16b250cd58880ccd6b074b8d75da3c22c5a92a978390729c5a92a978794f16a4a9edeecb0978f825517079f89513e395ae73ad636e9)
(k 5 8 0x3a55e950b3225e625d9609772c7d1b74ad47c9660c738bd412ea72cd8e237377cc05e69d))))))
(br 126
(br 104
(k 7 10 0x48a1c970a0cad2d4bc3c8792e2549157c1c43d2e22aaf4a89fa1f2d08d2167f2b0ce41cb32ecbd42c7046a9c975c887a9d2a1671b059c6e9e97b1d0f23ebb50b5c35e3243e5a09553b5e4a2c448abe3ef7)
(br 124
(k 7 10 0xf725e3e599ae20eb335cfa9d1ce839ae47dee35d2212f0739cf758a5427e8db9e568991b4760e25c4b90b712ac22dce578f37b8f32452e95176d78fa8425c4baacaf38839cf79c92e713c53a3dd0707520d5e35d765fc7d42c5)
(br 114
(k 5 7 0x3da4429d2e1af19599c4638c774ac431e7e31d6608fbde7e9121e8fac52eb9)
(br 99
(k 7 10 0x29ce91e2116854bae4588b15ca745997224b0f12e5990f3dcad629510f4754e4fc95c3d2e2144fe570b10a66c6d662374f43c9ecbc0b3a4976569e83edc48da54b3a7cfe2a1af291af2d1d20a285a4c760ea1)
(k 7 11 0x21ea7039a84f6142af8ab9c2862a2e4a11431587b5c739ae244b91295c8eaa11093dac61e9715e4b84592b4b92a1cf2b474d7a49c53a23673a0ef15c88fb9d07236d711d2fd1639d07339e61162148ba4c6dae5d01ce931f41d2e7550873cad62b3)))))
(br 98
(k 7 11 0x35c99a1ee71ae578ab68857b9d6615e5da66e735c13a8b26cab8fbddf2f304bbe55e234951430d23ef97bb2c245a25f8af2cc57b45cee923a3dceb1170f35e1a22d1d7c88ea2d723c4cd474eb25d662544aa3b2112a48b44999218ebe55f07)
(br 133
(k 7 11 0x2e495172e51d225d96af0eb97a7e3e66ebf0475625aa2e7e4fdd60b52e5e68ecfd2e27495484f93442849512ad1389d33f57c1c17258b95d241cb1162d139450871162854a93ab38d8e587b5c13ab313f4eae49b84b9c53915e599767ea179823ab99fa5c5093a1e680d152ab313a122715092aaf83897a744fe1a9cac51ec7)
(br 140
(k 7 12 0x1d27722a59a1c799d297115798e5749f42ce663a67e254e513a668e99bace3616672cddd6bf23e5d85093ab38db5c13f3da84cd275164cc8ac6c74cfd2a0af74cfda24cd3f59b9c395d647ce5345e61d72f1cb1f65bdc4693a669013ad2a23a48b349d254758f76bad44b897a7e8b66ac61a4cd1b4fc9ba5e3367e11ecd80bad664fc4689166c6c9f91a66bdda307)
(br 77
(br 123
(k 6 11 0x1214ba544e96af90878c227a5c35d2e771628b8689d7c9c42d5f2729a212eb5254d13944ebe4e2f30fe1f2869cab51cab92852e3948d23e86ad4b128516cb)
(k 7 12 0x74825e3ef39f97625f0d344f91165d8cf3f8db9c8f845a24d139474ace36d71ca2d5162d49539423e979fb45e61169765c3c166243453e4955abcc515667cc750f21a599f3334b8cd19ab12e45167e0e33f8e96d1e30d87878c35ae484f980ad51707))
(br 70
(br 175
(k 6 9 0xc717e395d68512b3ac978790d16ae57bb2c72887a9da225c5c93f35d431563bcc5792e539ae4551b4358ee916a25c8ea2d621164bac4a76888ea363a65ab121e8e8cd8da9d8f07)
(k 7 9 0x344c70459ed421eca768a1447cd14b8b52bca19fbcc47dee1a29787b2c4fe3635caf16a58a5e3ee9042d55424052a11d4bad43ea3a48ac61a0fb53a844a87d2451d869d2b1638e9214cd23a971ee1ed8e878c74ed3f8da9da307))
(k 4 5 0x57a543a487b2d2eb516618f25405e69d)))))))))
(br 46
(br 172
(br 126
(k 7 13 0xe94b4879e71b1d225d731f1d212ef1245724b51b0e31f4a8e90f62450ab93144b84ce4b0f46c2fdae7392d2bd2f1f48a5692b315213ef15c88fa4a714ab1c2ce36748f743d72e513a39c2464b0712e2bd2254c7d2a097579c427ce29d23692a3ea962be44fd5621f3f539f235c4c8fb4fbdc2164b0f09f3c9ae55c7d6609da3ebb4acb441c960ed1)
(br 98
(br 121
(k 6 11 0x9f2a4950a92567e4fd337ca844cdf28708aa7d7657c1c46c3b8fe95c55525983891b78a74a915ea17c93346da2e708aaae56254d18db5c928d105096a9f9bbe636152b315250be454b463ef7)
(br 131
(k 6 9 0x35cbb2bc4692e9f10e4fd2e2cd1e2ec9bc755e243372be9ba8490a5d3e4307dabc39916a12427ba663ec8b9fa5d3e6b87cc6c5c92b3f1a33324a39d2a5cc85771f)
(k 7 10 0x39c909a21c52134566f717eeb1ae4cdce75a3c739ae22ca92cd7e2cd154f89f2ec5d850a2d7f1717ed7116254f95a95ee747c6c9fa3613ea923ad18f88b25ca91161667f22ca98da7e2e2cc9511b47d76a91665495ed173ba412e9f7c8978b857a2c50be5eecb)))
(br 84
(br 121
(k 7 11 0x21e8f89f25e7f21090a3687a3ecd5088fc8431c87a3e979f857a869b2d4ad2446d9a336420e74496621c9f83b34a6a0e9596b448aa364551b73857cb60e04bcfd431512b2d8fba427d2e8f85c9a2b3879493e521345ee1214aa5e0f25)
(br 116
(k 7 10 0x11b097728e55f91b4fd3e0e59fafc75a7d0b1712e4690b0727246d762354b0fe8595b9c8987b8b8974b60e1fc7b8d89f0f72b46b1c44c8392eb90fe6395e454a8a572d4ba55221971520f1b4f92d07f73cfc50c5473c1d771f)
(k 7 13 0x122717b9a2b310f38bac3956639d2a688b90a4afd2a44972913c4a491329c87a561a39cbf16675c3c9f9ea847391259b450b1b18e4952e578892e4a1338438954bc7c3ece74aabd2208773c7caf5d846a1c970bb4a92ee712a234a153a14c7878b914e42b44a14fc1c46d428ba3e41cf110aeb87875a1e633453e4f50d345cacb)))
(br 133
(br 131
(k 6 8 0x13f63a5c75873639394b5210e946cfd2e9f1d623d8e10aeb1733f4bacc8698e4fd3e284d166846c353a21c4ba7d390a19693f90bcd2aaf)
(k 7 13 0x486869716a59c6c7488592bac5ca2a4dd1b3cd66495d60f35aa54b30b379ae4e54bc3c2569ba853e4852a598f3729a23443bcfc68b3479acc21de6f91d227d963e44aa4b2179a5e3eaf2368788d9d2b33e66e22c65c3c23c50a15171b8bafc3b8b5458e93cd3e3cd668787488b21e734c8a13450ab38db5c285f23950f0fb3f5c84c9431b0fb25c5092b499f84a9fc4b90f0f9bbcd66c7))
(br 70
(br 131
(k 7 11 0xbb10d57a2c11ea15d8bb57a54758975c87da6ea12e4955d9012e6424fc42a9c9da86bb86a7c2554227e9da861a7490f474bb23e8dae6bec711e1cc9ba1e25b3f7d91f4752dafaed3e21e851d2c72ed4ed1)
(k 7 12 0x29c4797e29cd724268b9e7ea10539fcafa58af3459a19c7f23d768905d9164ac5cc75083949547c5e031521a3949516b17478a12e50aeb04f99c3aebe4fa9c2d4954593e97878e5345ee0a723e1e7bd35150b94fa5c4793eeb8ba3ecb13f1a2e731e2631c68b5c869a2e78d8254b58ac6c3f8bf35c9f45cfc99a5c4fbac5cb1e2e1a32d0979598e68ccc35d166395e2869f2452f3f08b2bcc750c563ee9))
(br 63
(k 7 12 0x3451f3ecf30d166a643e55e9518e3ae2e3950d12579ace1e4f49ec348bace3646ccb166f38fa743cdea2ce4a2ce0245dd2b524239e563ac759668f42427cb3909a28525627c90a544fae5d68ab2c68a4a3449590bce1e43cf73a62e25445cd739d2ab50b9a59e29d1e22cd722556a68a163627c7bacc4f9f24f5669d0b33e5ea74ad4b90711856a2752e951664ab463f43)
(k 7 11 0x458af68879a2cb350841d4ed117e47d0747acd22cd11b11f4b0e74792f1f1f290bcd662bc4f1073acf273196486ae32e56974f8bf17e27d2f3d45a744fdae4b8979083a67e90a5d3e24a8f3a47b88b25e1ef359ad45385ac3d0775853c6c5fa7459ad4e616ad7272bf45873acc4952187bac8fc1d5e21f2b2132520e4fd0f79c844855e848e9242f35a8f34ec7d2e95)))))))
(br 84
(br 95
(k 7 11 0x4bd2b44c3de4a4cd3f25eeb3de32898fd87ddc8993f3de324ad9608b9fcadd23952b14e9b9cee98d9648d833c6e568790f3dc21d671b0a715c878dbad2214992c3d2b78a14a887eacd3fa49f2236e71d27ea5e563f5515061e1d3491d351505cb1f)
(br 115
(k 7 11 0x2cc629a280c544ae9a8c8bb43ea29c85da5445b44c54cc6c57a0212e7b22e1e13f90d15770708da56c5a0895c6c50c3c48c7e9227f39142a0cae32fd15e3f91544d1b9c89fc6c1fe7f1f5da0231c8fa5c45a369f9fc48abe56e90a4c84ee08ba4a1c9fa5e3e34455917498792b256e911221c8b629414852b4911595c655e25425d2a44871292959f94c9f9dc90a3695a9cfef3)
(br 99
(k 6 8 0x14e991013fa743b8b33f8f6951013cd0f25e8facd0ea114e1fb0f3d8e98a83da9e0e8d0e92173f9c88fbf48fba6568793f43de697)
(br 123
(k 7 14 0x47c689dc8d9498f89192acc92868c94ff3f27e3e42acfe4bcfe4a20f0f9088d22c20f3d43cf3509568713f879ca799fc1ee7e3f52227acb72a5e3e29c7da1c508f643496ae53d438feb310787a2e374f1423cce557846c04e53cd4e27e449fd561e71f4852f3b25e83897c064224455c064a07f48a163643411acb2c8a142c84a08965cc961eeb)
(k 7 10 0x1e6899dc5091555a1c3a9221225cba5ca12266d252579a5c9f87ea84d11e6c58a9d6454292fd3da848da4aeb5385c92575b2c62a4a2e4c512aa1a4bf42e64af34bc3c5d90d1d6a1878fb08d7daec9da7ef314246c3d5e1669fc7c3ae428fc3c6595e8788b9fbcd2f07)))))
(br 98
(br 89
(k 5 7 0x39c48532f70713c57e25caf73cac3dd074b93a2fce717ef725d331d15e1571f46deef3)
(k 7 12 0x12f0f156f711d4cb9c5dc1c5f95e3f52e39cd71ceaf1fa97a08bf35ce71ce7b454425fa9750887bdc83b9c12f072661eeb90a5441ce7132bf508891764b8f775a64cb55c3408b7397e990774ca5d6a35c2ee3e9711d739ae8f1168dafd42256318eea129a7ea5420d2a6957be423dae1fc8ea1e4fde68b0f39f8fd5db5d561069511d83a855ed1))
(br 126
(br 104
(k 6 8 0xc70f2d71ae23e97acd8ea122a5990f4588ac7d76ab11b6ba0e7b850c1c95a831587a9c5081f6c7a08a12ae92cd4c85da1ea12ac83a0d2aaf)
(br 80
(br 124
(k 5 7 0x2bcbf10a215ae25caf2fd2b1f2260af5da545fdc45db5e3f3d)
(k 7 11 0x39cbf176a722aaf1ce4fe3e245092e61e970d78d95e232f72bc8b25c4592e959f8e7236d71ee23af746daf2f08ea1dee1cc8b6b91d116d74bc7c8f86bc7dee10ad78dafc668f34aabe92b32c29c8898af95a3e957489fcad1b1cf2f1ae25d771f9e88e841cfe56af09719b1595c3c598af21cb317697b792b288b32ec9796c7c1cf1d59cbe92c7))
(k 6 9 0x12e3dd4e1497bc957eb308e92349599617c838a5c3949738ace322fcab11f729f697166418af5597e914aa7435ca723e3dd0f47d2297728f16385388fa1dee156f73f91f4ba444bbc566b9)))
(br 133
(k 7 10 0x10d12ef9079b1ce54bae47c8f95f8e56b883c84f93952eb505ca3b3f4b91b1d297bad7e0fe3966e5fc6dae0f29d2645ca5c8f8993d65ea163acc2cce59792b4fc39532f943eae3e52123274b944852a72c3d2e2ccf9394d11f2cb1cae99b8f534446a544c8a4cfde6a1638c73451d0e99fbce0eaf)
(br 140
(k 7 11 0x1ee41dd6851fc83a5c5a879abc5fc35428b09723e83abde62861a1d2971968dafc4595e4fd2ee795a54122f710abf35e3635c6bad5d247c8fbdde64ccf71d72f1af3f1d68f23a79abc8e9f675a5e0eb314e4b87ba547b93f8fa5d6a12ef72cd3f2367bbad3ae5059a7e8db9cd73dd4211b1b3dd4e24483a555ed1)
(br 70
(br 175
(k 6 9 0x13f0f3a0a5c29caf50c547b94f0d083c34e95388f1dc798af74c544791b0ef1d53c1d4211b53c1d72c72022bcf735c74a5d6ae508723e0e07f8dd348dcfc46d8e1e71d5dc1d4ed1)
(k 7 14 0x11343c3dd0fa69d60a72ee1ae79fc6c2bd0e7b9ce638cb4b8e73a43952ef39fc7c5d91d4f67e395d72f1424a847aee1a1f63ed5e43d76a163866976a768c1c87a2a2845d84bc3d962ed018384fd76e73dca725caf79a564221e7b853aee0ea1868a740480ad5ca10f6baac839ee87a9da343))
(br 63
(k 7 10 0x9fc85ce6bbec90bdc1a3152cd5e254d71f2e75d8bf25c68b5ce79f8997bc7c5a845532b52e52a404b9728a72aca4a6453c55a30f1a25988688fcfda2cd4c92a1cb0f086c6df2e711b59b1d3a4049512ee53e47bacd6b51)
(k 7 10 0x10710e1cd4ef70872fdee838e587bac20f0f6b90f3dd7e8b1a223e7729ce79f9661cb0f758d183abc7d9217b879c860e25690a5486972e58786bd24285f284dc441e5b611667c8cb3a5cb510f52e5e672c863e97)))))))))
(br 70
(br 131
(k 7 11 0x35c43d36c70e9399218a8d1485e29f09b3b8a1638c72551e12a8f29248602112d118b219b87924299a6e734aa64854faec688671dc714f93a344509a29f42847b443450a9f5d96b11d2dd6c4fbed3322a66c6c4793e86aed8ea718a2248099638a84c54f83b954c54a93f50d1f8691b3ec4dd424ac2d8eaf)
(br 126
(k 4 5 0xa963c7c3454e43d1f54cfc7398f15)
(br 116
(k 6 9 0x23f331525388b6b8b52a5ce2a58f3f0a93f84fc7d5e8913e6b895aa5ce27a96c6c5595253cce2e09550d7c95aa58f15096a7e2eeb)
(k 7 12 0xc727ca10e74fd1242e2a45dd76127e45dd6711a22bd2a35c4e96a5dc5d3e63d3447d375784f953375f84fc3d4e4fc896b875a2c9f7b9156384aa9c8aa7cbf1217ac248ab1e2e9917250a7e3c4a18a8548a14fa9dd68523e4ac95a6e9f2564fa9e1e2fc2551e8ac3c4353eeb8b8a9394d108553c5deecb))))
(br 76
(br 131
(k 5 7 0x136c723c9f18e27495478eb4facc4d8d17ea9c2847ea16d16692aaf)
(br 139
(k 6 10 0xbf29c66a24b31d22748692ab58d9d62ec224ee4352ab52ae867f047a2492bad6a43ceb31d670b07f1223a5e268a154e1d2eb4f91f5f91b3a58ea909f22abf8d9767589f15659ce5eec5)
(k 7 13 0x909531b216eb0a98d859cdd5f1f13e729523acb315259afc9f9b8d1042bae1a454faa90fa7ea548a9d69f12a549fab353c3c242fb47c4ac3d52254a18a895bec85cdc7ec3c345fb1f59b1c8fa560955a9fc5aa6cfd9f8bb43c728e53e93a0bba8cfe1b1b448c7286345fb0f59b5c458c75391f484c74fd5222c9fa7ce5345122a48dc3490b15d621ea913ec524268d0c8fbcc68bf566f7)))
(br 58
(k 7 10 0x12ab31562e53a122712e4d154bdc8f8f99b8b33f4cb7b859a749583abc629fa152e932cfd2187e996af43c9bc6c65bde3ebf0869ca59ad5361faab2ccbb4a8bb5087c9674342cfd4eb5c215724a847c2cfd4e83890a2551f0b5090d2843d966f30f659ba468bf552c7)
(br 52
(br 78
(k 7 11 0x43d66e70c75785c952e7172f142c6c18af9485ee3e4b36b98e256b331ca9057d0d672124a8091f46d8af973bcc395122570f3dd1775b2c7ca424345ca17217884aa9c87accaf73c1c9f9ca31448c95f2fd)
(k 7 11 0x23683c341fb075395659b441a29b42ae40bb68a6c68a7d1210757b4441d5f0d48b1472a1a43dce24b213948dc35ae1f27d434e94fad43cc91668cb0e23d8f765a6c738e779a2cfa27c713c4d118e539970d1a2fd42aa41cd1e6586174a1a0a97397e8b20ebb152c73e854cfcf918e6b89f83b45fa95))
(k 7 11 0x629c44ab2c539ae63a3e2f8fe850a93f67e8f863aa4c58b8a9284d7152c729ebe16a7f2a43fb1454bf5ce12afd5f9ec344b331d36315420fe7ea2c7ba1eb317243525a89fac74e8bf2d4448e774a1442bf473a2e26c892461ecd18e3f462bcdce9d5484890744b1474ad41aeb54791b1773f41cc7749967d0d792871839073ad962e47c9c5fa9d0714e89d3f55222e7b9af253a56a0f98d9f4cd50a153e51))))))))))))))
(br 124
(br 90
(br 91
(br 95
(br 76
(k 6 9 0xf524a20d8a0ee3f9071b7ad344acfe4f9313d6029d0ce19d023b81a64e973dd064ac8dc04ff0d196a5892d2d2b9392532dee19c4ad153b9fe3623c9f1ddd71d)
(br 166
(k 6 9 0x13e4b8eb46dea2369f62a042058a9d1262053a1845124e814b88b8cf1b3ad3e7d0814e90b12733cad2e8925685a9612f1d216679385927c678d88f1f465a05d6a1)
(k 7 9 0x22a86ce43952e3dd3f2524e13b257b92b49dd623b4321b6123e3adff39b898c4347d4983298a81272929f52e1e48110d46ec2929f53e12e75a373950ca4395962173913a56d63259384bb2dee24c9f11d5093a434a12c2929f53e73101272e54e9fe3717)))
(br 123
(k 7 12 0x11d3944a63a26de64744dbcc9f838978bc9418c995363a1e31d22684bcc79a3a630ff1792a242753647431cb5124b44f9e68bc94fb012022bc9f1274cc9f80bcd078ea8444de626422f413c53a0d2f14dbcc429e24c9029f9284c93e4bc5dca2749f10aa113e9922683a4a818eb143795e08a63536aa142b1264448851f56220d326313a4c92520e4e818ea023ad1b24a8d881a6d2d3f0d)
(br 88
(k 7 11 0x8b9d657c748b8678d885a3d5f250ce5d8bb0674cc6d062c89d26cfb0d14b5789b4b9763ac8f8b9211772d7fbd43cd312e88bd245d907319c91f44d1741c7fa2e45cc641cbb46cef311ff558e91b44c75a3657cddea4ac6308399a961b55e23cff7594d5dd4c5d939898852654d41c9c8d86d578855d9de1aa1)
(br 137
(k 7 11 0x13f0a5a764a4367243602315e61f4a92649d8d9fc26d069589b132cb8e9e61a4c118666a591521260862cacf34ec949cc364e9707d0c150a0c93c04c6434c51267d286520eea1405320fa630fa8ea0de6af24a7a8449029726c52c40cfde6a114240a663a0ce35a661abb)
(br 144
(br 128
(k 5 8 0x794cc7449c91aed1b4b5425d063449429d23648e2e39de67d)
(k 7 13 0x4cc748e9ca7d0ba29a4cbfd178e87d4b47fc76aaa10da4ac4ae4ef34e893c2d071ca26e4ef312f173ec945d883284ba2bcbb32dfe14247c6c41aee2ef52564f879729253e9172e88ba0c57a7c8baeeba20409772a4e4140db53112b3964a9d125409f492907789ce16d8ac7cffa59769a4a414b2ecc5fe83d348dc5c8ba0e52d077fa663ac5))
(k 5 7 0x5d9e7150af9ba931d26a8a8f38eb144ca1285a37311029898325))))))
(br 95
(br 101
(k 6 9 0x4dd424aabc4abac4abdc898a8a7e72a5e3e25c997b9fc143375781ccfd2f0b0f7588f74c8752025d117418ea729f44fe2e7bc35164c43ec94f5099205064c4a13ac350105d8bb952ea9)
(br 76
(k 7 10 0x1fcc52a41fca92427db167e97216af12e314ee3150b9bbac2a4c5a3a3a2a602f714180a3a4051d4992b21b0123a80d7e6a212770d2972bc435e27da8267a3c9c1fc95929154c58a7a847907271fc9cb14f54e88f1ec8322e93c2c758b6458cec50f64f867419171eb4739d2345aa495a027f868a14047a9fc4dce79ca2a93b163b1b)
(k 7 10 0x9f51c1ca95588e540a5c89b9c62c5c2cd3a4a89d8089315e75448394fe9720222f4d72a550215e7d10b4b8e65351772a5563272ae0e6c5a388e90d3ab15ce1e2c51fe2e57c4b50d9ca030b2cc959661622e9ce2e9d24a62942204b14ad364f1b)))
(br 123
(br 98
(k 7 9 0x72a5c729fc9f10d4f89f4cc6ca295e246978e90d474a0a46994fc1c44d1743492a1aafa39177288552c3785d3093250902978eb2c44e6a1fc9f1274e89f3ea041bd3622e7f4e93ef19284fa044fa863af3)
(br 134
(k 6 9 0x4046523a80b9cf10fe4f9e27388e9fc9f42c6c27d524dc1c2769a9fe0246d06c1075379522555e3043ec748d95f9dc04fecb)
(br 146
(k 7 9 0x954044a8729e717a1a027f23a4e8c13ccfa2c4c18483e9bc7727e0e30460a5e029b1013e8ee0ba7d7281f5e71722f013f87d4faa41f41ecc14d9bc79c7d2e11b59b0459bcd5e39442517448814a966f314b598b3609414cc04ff27)
(k 6 10 0xb179cb4292f330479a0f2713260a6e3aa109b1327f8e9ca4760e51c1f4ff1d39597311961521e67f2ec6e5a41ccb07f2e89f1fd32f3020d5ea11f64e3f87d4db063b01))))
(br 115
(br 121
(k 7 11 0x1621027f60cb4899138ea8449cfa9689b2967f243278ec044792a2cc4b95e9528a558589cc31abd2a8f93848603270a693b279092789a2415e9d40a54fe1e31324e2547d9fc84b14dc9414dacc552a26a9d09d47c6c509254eabe26c5)
(k 7 11 0x254899664ac9c939769b22690b14899f618b13578c599889cad011632d23b0912195a26af93a3c5498a4d89b254fe4351d11362840c352a7f1424aabd3248486a3a22d3b1309b9294d26a9d26e1ab128a9547c6c19e365d90d548276728ec4ca397644d378ec858b070b10eb132ce4e29b254a8a4a271d509132424a9fc23b2144d1e4ac9e02c1))
(br 131
(br 98
(k 5 8 0x10291aec4c89f25cbb8b87da7c7daee9a15f378ec845d8752ed2e1d4f357a3b13)
(k 7 12 0xfb46c5d8339f53e14d37c84b12552e9b07d9f93ea909e379628986f4a89d3cd012ed1e4ed011f6f357c9c137494b95e4f9762a5278083a9e64c6baaf25c494c14b88f5da6c7993ea9909274c498a4eaf17679a1209b4b95ef32ee929505d4c64e17447ce616a158cb41769f0c190962974dc741a4814b95e25c9b4f8815d88dc2c54875254c14da5c3aabd630d))
(br 127
(k 6 10 0x10b89bd49a875266423cc04898977a92725e029b13710babc064213685a5caf89a8425e1a22f2d7291726602951d62541de022651252d375092b351399b901abc2c535422574d4ab155ecb)
(br 87
(br 147
(k 7 13 0x44c9506386ac44043aa568e83bc2cb3809e6960c75f2ae261061cd2f0b3c43aa56535ca80d2c534a23a94d40bec40aae4212b859f67d25a394aa9558c9444d124052a2c4958da6418e164b90b44d262c61a0529f4599e6968f8088dc052144d42534525ca80cb47da962034b3ed1e8dc352ac112d58a2608f2ecb52a23c8910258a564a44c3ea558a26459a3c7dc851325602f3)
(k 6 9 0x508acc552a86cd48d82c68f2547890a5a97798954dc868fa97608909ca9765c2c1ca81929e6284950ea1ca5d908814aa5d96c5))
(k 5 7 0x4353231440a470d42c6c5d92e07fa6a5b5940bcc47899216364045664a80a05e721))))))))
(br 98
(br 95
(br 91
(k 7 12 0x11b3ad2b25625649d378ea724b8d88ec9dd67718c859d63ac84a8b2b1d685a566727d424ac5987d4fc2c95bad329711f42e9608772d2c40c2c12cfe24a4369a5139cae4e0817293f4b7b8338164a250d34e72b4743c4ce0a34d39a7c9883f8e651a687f8b90ee58d8ff14d7fa4f2b07184b95d69d)
(br 126
(br 80
(k 6 9 0x7b216898ff9599c1171f4b9ee8da7c1ee45cc62625c2ea2e3e24e4ed70af858af02db5e6297899318d9d495a361172b268f72572746ce222e271d)
(k 7 11 0x1843a8d73c9c424f4123ca244c59c9c43c6de246c6312e2ce4e49cf7a59e2511e21fe4eab38a7448cfe4451649c47d2788a46f759a648d87d5842971f9ca569e9c6222968335c20e4622c3dd1b41a6696651ee858672662626637559888b3dd1b2367b2161177789a3667a091b10e4bc9de2a9))
(k 7 11 0xab1061f5caa912a1e28b5592747c39ce240a555e1e541242a0837c9dd6513c53a25c9d23a49ce54a8694eabe2210d21ae74aabc2cc9f288e534a748693a22e3aa18da3c93a4647502458814e88b075a2a5d664c42e821cfcf73e8514ed05521169f15220c5999d3b2711326a27556839c88b2ce3a15645aa5ae25c8b4fbde2221a8e90d22b1d50a2c9d1415569a27c9aa0d3a144459066586aa63699)))
(br 120
(br 123
(br 134
(k 5 8 0xbea91963aabc5595e2dcaf5088b8fe9fadd3b3910754b5c4ee0e2de2e20e369f)
(k 7 12 0xa9294b6a744453e548ab0fe41dae1fcd74b91141d3ea920e8ba94da27caf1ae44506a90973da94fa20e8bce488a0e9f35c2dc5bcfe8216e5796c26d6e579be0e27c7f2ae2e29eab09e4fccc2dc872795e53cfe4fd2e22f34ec94141348fa2be629d79814134c9536b7284a92bc91a7e0e35c38a7c419e61573b4fa76233d))
(br 137
(k 7 11 0x52a5c47aec798f35483fbcd4ae7079a74fe4fc5289b9fa0d2e22ea129576b70afc94fd3cd3a2ad2e04ea951f334588f5d8b708b5494a29556fd0a545bce7ed704ece56e1d450965fa2ddce2849d1d47eaee0e14a9e8a5c953ae70a17e93d157254ec9de6af)
(k 7 11 0xaf14a3ce2ae71e6d704e64eaf86841ce78dc3483a4efd5491b41d3523620e4f0d4e8af11b79b9cd7a5a1c798f3738b73cdae39c5bc9e1a39e221ae971af2709dc95234f9e6af142bb83cf4659175ba0e35c54c1c4b942b71074f9075791b32d07549425da689f2bc579ae4faa4fa2dd110d729a2ea7d53079e91b0af73c448b93e6badc4f53e16f256bc1d3b21)))
(br 115
(br 123
(br 121
(k 6 11 0x57c945b94a57cc45b95255916938fe46d2757832a944c5faa908b3b8feab8fc44459525b8de2ac344faa52a4fe1395053a8313a4a96cab14238a2d5f1304f559164389d2a49ea94ff17)
(k 7 9 0x11b0af86bf45b857c9dfa266228d91b10a54c448f8a98dbf6aa83117a08af8d85595e83888632656e1949da851f445fb390f68d84e87b40aaca507f99d5659a66221669907b98a94a17e82053a46d42630c659a656f1d))
(br 87
(k 7 10 0x50ce51d1424f52abb0e22566741e7a4ac50aed2afd11d9589092b2b8892b14aab22d1189933838790ea952424a92c50a2e368f0a6cacbb28a5223683236144a11e6569d31adc2862a49d1b41d0e4950709e839d6656a12ec541fb4f95a4f114a8a11114ec6c55850cf49d95c9e26f3)
(br 93
(k 6 9 0x7f2048b13245a9422ab741e7ea10b70a18abcc92c1e7a790389fc418e31f54a1c5485d27e3f9ff1d4c81b56f6d50c8441d1b50845c44f3243079e91b236a1868ab2848fa2c50c6dfa95)
(br 141
(k 6 8 0x951064d4fd79a1c43a26959060e35925513799fc4a87522699226f33f91ea513a44c7ea3a790f29d294feb7)
(br 147
(k 6 9 0xa12cc43aa4242b7959669d11315667095959569d8888e9e5fa4ad6e97222798814c8fd107113cd3a2747913b1112afd2263cbcd4a19cd73f489bcd5206b35ca244de69d0288f32b35a656e7f)
(k 7 10 0x115444b70ea1d4d78f9fefd1fa4a883ade420ab2a63efd09ea0437a862af312954a430745cfc4388fbf50715252bcc9e4448fbf46b94b0712a52bccbe050975e6a53789522e89aac89a951e08aa22d77ea55491ae888d783c944794a8396e1aea92948ea742763aab88c4d2f33))))))
(br 125
(k 7 9 0x79aec12abb50c6c4ad215dbfc12a9f5d93f1d49f27a92850a7b094aaed2f070a53f92144493c1d2e27a90c4443c1d76d709521ca19c94510243cf5762541431546cba8741c5093a2850e27a40d0422b59a68529767aa14ac9de6af)
(br 85
(br 123
(br 160
(k 6 9 0x1ca7f1029f44c1ca7f27d3a1b49d3dc444d49fc96268b86d24e8b8af89a3e9d88bcc0f38fc451312f1736b2c9184e94a20d3331889390fe57bcc7fb5e26fd)
(k 7 10 0x8e8274e2429bca99167f89bcc4f6263fe3acb0cb19ca926251294da27c7f0a24c8fc4f9fe670653f93ef34e89913a71116274858f84e944fe6510a264ce65bfe3b110d71fcf6394328d73dcf42a31f3dc7622142851c49ca4a20ce527e635715e4b93d4c5254f94c5087f98845c4d254c5ca419edfb23))
(k 7 11 0x65c8c4b977412ae799254451e09f1d52a3ca5c54d2a296714fa1d96282fd11ef393abc25cbb9e93a12a972be6e27b5714d509124acdd96091a555e7749c5052a89a5dfaff222223337989d226fda091323c215fe91a8244e4f111fe89bf52e5051112b7fbf576d7))
(br 80
(br 155
(k 6 10 0x27c990f74bb2c6b9fe32d0746cf74faa43fcee9589f8d9d61ea27e7a09b9f98c9f8edc405d8e98dfe4fd152eb713e8e8715842750f395356e4554d14a8488fa7d2b2ecf4439072ea9a9cc7596af)
(k 7 10 0x2bc3ddae27caf5d89f1454aaee1a1ef131c63b0713e226977f87fa0d1d21c9f7b8a2aa49e9455efd1074b838a5c9c9fa873fc4f4fd4fa3b0757b2c7595e47cff2be3a3fcf725c3f4a2af4183ccf52122f135d89eaedae27b2124238bdd3eb7))
(k 7 12 0x21289b5c758f6f70a56b8bb8b89913d4754a7b7bc449384c4ea2ed33130ea957f85350c41883549edeefd07bd14957ea1a2ccaf8e87ba2d3e274f71eea56b8992941c5fa955dc1c8394a4a4511d4871e41c5fa952af0757b2c22b1d2ed0e8b92b27c1e50e1e62ee54e87b8f317528793dcd107968aec7f8fe59b947ba7d32b7)))))))
(br 114
(br 95
(k 7 12 0x1d67dc9d1711f49e971115f93c6c1d424b1b7bd2ce2fd2be8e95f45cafa2e71928eb22f1b7a92b3dceb2924e6bf1b80adc35d2e0f7398b323cfb93d6c5bd14d74e91746c8daddea4444465b273f52ab125a554fa117af9fc8726212f4b46e3e7d5b898a032d2962453d8fa548d8f78984346cf78b888c95318f9f596262b0c6c43a368991332e3e1d4870eb1b929f42c63688a55faa9)
(br 125
(br 96
(k 7 10 0x2c43c94e579f423e8631cff4d831caf96ac616f527a166579f5321ae1e64e8bcf54b0112d216b14b83d449e7f3d3892d14b3d3fc5d4e29c529fc2e94349d4a4b4a585a5c50e2ebb6b853437cb62b2703ce3f2d4bc2d5e95)
(k 7 11 0x57e4f0942d170afb5c951964e12b2724ed71434eb1e1631c254bb278bac4a68af3693d3e8484b138c242c58f0b24e90963174ea641c47f162a953890a744e9eab163c6c3e93a909622172d4a84852b0b8f8a929412ab12964e27aa53fa9e2e22f3d14e57c84a510b7aac58ef3))
(br 85
(k 6 8 0x4b51e9511e0f2a53f8952a53f1711e11f272ee227eb5c58895276024b425d3647bd58244d237ebfc294a9799962229d92893953113f52a24a990dac132e02f7)
(br 150
(k 7 10 0x4048f91f2e8ff1e7175390b07547bfc85c7d5e950fd3e8cb4048b91721cf3889f5ee32c80c452aa90fd444c13e8fd197110cb9dc05ee45d0b3ccfd0d785a2e26e3ec14452aa521601c51e7560c2dea1e6174b3292d76082ed252547c2c47c452ab1)
(k 6 12 0x18e7bacc5d9522c616d70f722e4cac50b2a64a276031112a1fef58e90b3d50123e7baccaf3eb04495014ea5224a809524c9f4405329d59adc1f6264a9159ea2ecb196898609631f3de4a4952afd)))))
(br 122
(br 95
(k 6 11 0x26e89adc57ac48d94b3ac4fc6d6e12e7520c859d68da7d96a911e264579c47f2a6362bc2c65a86aa5969506ba2c89d2d0b22efb4b91f42dd644c6bc2d174781166554a66363ac27d01b4c6d6e9d)
(br 125
(k 7 10 0x10b28e8f1d65dc5c42d62c713f2ee1222e31e16b147b5c14254a7e2e2944ea148691eb163c6c55e1629454c6cbb8b93f6b8a546c5290e4b5630b1214e840c855223d6208f96ac54b1763bcc6b8d73fd1e1e42aca7428ff4ec847f9ae953f848e7e5db5c52b1d3635c1e72d8fa6eaf00e68bb5d1f2d58b1e16c1)
(br 85
(k 5 8 0x9523cc10abc2e5af31821e665d65234fc5c4b9762a49779b5c21a774b95e5d84b647574dd96ff)
(br 80
(br 91
(k 7 11 0x47d1722f2123e872c48d8f38f8f346e2e9d10658a947fa7e1f4898fa4ea3f395786d12144e7e47cff45d8284a157675a3723216106ffa58b119e367588346cc10878d9bc90a7d8e1746d0b17f92b8994d858872c6367d0879ca755f37)
(k 6 10 0x2a53f1713a2166f27d0ac70d747c2bcea44cc6ff9a8d73fd3623e9babc21d5e96b1c9691f63b5e16c1038ac41c44b976b2958598e2550b8b8a94fc8fa169731dae27c42d2ed721646d0b4fb1e6ef3))
(k 7 12 0xd71ae3fe8650c7b2ecfe35e1627ed73fd36c132c588609f4c24fceb9eadc2c6168b8b1216d7015e772eac6171f15252c5de66587990e9d2943cd3ab15b85891f45e7a9d23e6b8fa45d0b58a948b85d8614d8e31f42dae216750ea31b5cbb7fa55832d)))))
(br 126
(br 74
(br 115
(br 134
(k 6 9 0x712041cc5595f2796a444889988aa43dc84aee3e9188f2be5620c6f2648f8d8af25c15e7fa5d767196ac44b95e3dd2715f1b4192748d291752228a9722caf46e5625cff2bd76a1)
(br 146
(k 6 10 0x212f3166a51c441e8252a442ee0e1aeb32ec99c1cacc6ce62ccacabc57a3ebb91857c6deec120e16c6f8d83ad1d2b236f320e8faee5ab1)
(k 7 11 0x10929a8fc5429450afe368381cc973dd66c107322cbb2a91548a12a10a19a8399e6c196a963f491ae4cd762ee4635c528a12eaec5d9ae0af2cd833511ea579c9e120b1a96737fcaca59771f13323888a50f24598257a0c45982d714260aec55d5e9f8bb8f857a84578af1fd4ac193bce2b3d)))
(br 95
(br 123
(k 6 9 0x26511434ab1ed231fe35c6ba6516559230ea55d54f6223391223ad55971f03f4586b9c556153553d8929d597132524c891d548687192d1ceb1b)
(k 7 10 0xa12a4ee4d43987354d1d0f1b11b3b8456c6cb46d0eaf2566586316216d42759f9474443aa3c58909509741d542cba5a5c588ea47c32e3f5757bfc2e87b143139fb5c5890b51cea12ea110d2c4eb2d07550d065621c752ac2925792cea55a3c439567b488a90ba39a85af27))
(br 85
(k 7 9 0x42d1348d0d0876590949e5b1f2264b50d93868d647b8fb5c27357578af9392d5389ec8c38a7c8f12796c352e4b50d10d96a5c96aedaeff24a89838c94508913d95355919251af1f2764f9ae47cff35cf665c365af7)
(br 80
(k 7 11 0x95abc95bfcf742c379e71b04b9d5fe1fe579d49f7bc3449cba12e832ed6249e1246c489af2737c1c4086f149a7a4e5d48ada4a463091a49d5fe29a43974aa9d6122164f8732ed27578bb6b88598d2f4952c7c9e85310ecb8f837a5c86aaa9eabc579769f8393d15e1ed2e7515e997f83ad153513f3d10e3ad55ef23)
(k 7 12 0x47a9286c2c888296932785b5c8887b32c9d8b13dc9e1af7216888c11835f4a4589d61aff14aa892b2ed0b2aa79bdcff5892b2ecf342c1bc751756652b5c6b90d5d8eaff6094d68c7c5891635d3616252c7d764a4a6c255917186d1c86bfe6643435e7b259d93f2921bca56bc9e170709f8395527dee4f4609630d9491f0f6f70f6489762ccbb2ec1d0e0fa59c1c1eceef71630d24a9aaaa3eb44eb23)))))
(br 82
(br 80
(k 7 10 0x35cff32c798da3a8c73e857b2e4673ac42e831add2346cb648c9d9571d0995793f1b53854cb72d65bdc2bde23c4931e67d9889f91635cf3638a29f55f3185c4c2ad4e4b5060b68332e4605b17655d8e5a8332e3e0838f87d79b9c55c8e2a48e273d)
(k 6 9 0xf70f37bcb45991d3cd4e3dc3cac506e708e9e6c789bc47ba5a3dd0223f133dd821e48e9e6f71e6b173873a0eb120e6387f25c5b2749fabe8b6bc4de325))
(br 78
(br 146
(k 7 11 0xd10c13e9a2872c43e93b389a2f709b344658f9132c53d8381f5064fcf5ef2324e6b80a725c7646717baac46cf749d2227c85b5c7516f311329124e22deeb13e885b5c22cab8988b08b9caae4651e36f70ea55a5a44c85a3d1bafc9ce2bf1072047ba44c120e1e7598dac4fa1eec111b9585651f1b79ac4e2e70e7095d7d472ce4ebf8d8af2dc57d1c1573f4b916d78986922658d6c89b5e0ef1)
(br 104
(k 6 12 0x93a3e6b9ef350f232a5c20d8e5794e1e43fcf744ca7a2a147b90e651073dd13a29d52f2303aa5dfe6b8d722619d06af93aac9aa0e44daef1)
(br 80
(k 7 12 0x23af731c95a2691ce4730833198f2711b7b92346d7e2fd2389a3a2451d1226bd7d3b24689a4e8e9ae5fa1cba6523e898834ae1a9e8f3474cb351ae2574524e8fcf5ce1fe3790f452ae46851ee5f8c7246f7418af31c57bdc4b95e639ee838688f8a0cd64ef71278dafe9204f43bdc6ba5c919e2af11e4bafc86b1e2675)
(k 6 10 0x3ac8c49e168da26bf083a28f77397e2ac88922bf39cca0d7439ee5f99438cd42c4fa2ac55ac4e2759692d1ae8514e1657e46dce6bcd5e30d))))
(br 80
(k 7 11 0xc747cff23e638977fd2c7fa0e63cf45ba0e22dfe4fd8f130ab0c7a2956a7378ab8f8a71c5fe29d3ef72368990b11d9fc4d8e51491cf49cc4e0e27f136bbc43891f46c48e1256ca78dcc420c9e0df6395845d8dfe53c356218e3fec70d10653c5493a3f099e8712b6539bc86a3aff0ab41c7deee7)
(k 6 8 0x3dc55ac42ccf2899ee14c59d1562d10aac35ee11b4794f2511baa91b8691b929f562e716e5387f29e2622c45a363ea1c639af135488f23692b9c92b1d62f1)))))
(br 82
(br 142
(br 80
(br 91
(k 7 12 0xf123641e7e8f93957cdc83d4c7b8973ae6eff272609e22368516339226c19bd7c4e489b066f290979c9ee788eb31c75a5e6f1728649d4317641d5e6b9e8c725c5dabe26405ee99182166405274266f3d3c89723caf588971e2af4de261ce96a97710de398b75b305eef3)
(k 6 9 0x47cff3dc31cf77989f3de3737236799ae63880bcd5e47879974c13c44c8429bde63dcaf3fd833731c9c25d9623cbb31d3220f3d1ce63c4c4f9fef74289bb5c9ba26c70ff9bbdd829b))
(k 7 12 0x304791d43e96e991ee20e5b9964dc5d79bde0241c9cbcc79c45a32d04c98279c04f24de263cccb2232524e4c9e660997017baac63a9699a4e3e8f36884ec04ca4445bcc492a24998f350e4e304f3a5c04f23cd330fe2bf313e9a31b898c14c41fe367996e4464a892226096e26cb749de7017bb9c26ce70f74dbccb789927136b10fa8bbdc738a28fe7d7b96f139281fdce6b98ef312e57adda2f1))
(br 158
(br 80
(k 6 8 0x1370c623e861826f23c6093b2eabde72707d6399679a6c8f9fe4e66e15f012ed3248d378b8c11743c8d631cb32eb9de6b7)
(k 7 12 0x1ae9b2dcf31106b1e5aec11826b9563ccc173879b5c8f2bc63b0457aac3f89923d1657982e73587f95e991276b83e9fc93a6dcef322e739aec132c6b8fab73cc042ddce6b8c72bcc11325bb9c57aacd6d111e6589593631b5d17608d745c60c9de635c8f15e991ae2be4ec11ae174c193bcdf635c57a648f3cccb5585da029926c3f91e4cc445d95e3fb042be026091f174fe4dbcdce95))
(k 7 12 0x6596f2d0aab065a1ff372dd96a11ae658d760c040639badd06658b739cd7928ff35ce7809f4608c1284939aed17d9ce02ebcc6b98c9b60d2445c3cd1f278892745cd739d83251016b90173879967271af0b478ff658284c72704798d42555014bbfc1dd273ecf33fb5c9d893d25e6e760d2e5a950e7799a235c5793632cf3858972bd6ea10d779bc460a361373b79b9cfb13)))
(br 78
(br 120
(br 146
(k 7 10 0x55b9cd709b839ce4756e6bac493927739276b939474d75bc4c0faa92567f9fa362a4631fe4e16727478eb11d3fc6d6ebf26a26d434d6d251c4dd7d4323735258d75246ba4c18d333551e4e15f4724f1d8891728e9127c539124d91b56d4b3fc756ef7)
(k 6 10 0x17e8f41c9587b9a63641cf79887bc6c7b9aeb78e88f2dc9f35c6928e6bcc47b9173dd135b8b71eea78dc76ca850bf9383dc9dee27c4cdef1d35d6e132bf10ee70ea4195b8e8bf4fbde3735))
(br 150
(k 7 13 0x55bdc3de9ee7156ff0c725d36142755484bbdc49cfb6bac44f8976ba5415efb12f27589d4e3070af438755890b49d2a142951f651475255ceb10952ce4e8bafe3619443cd425ce2958888087548afc0c7273992e4e58e6b891216d74a8534acd71f631e4f473aac64a8f0e246d072ea221ef012026ba1e6a40458b9c8bafe4ab70654384b9956224e50a9cd70876ba5d2ac1)
(br 80
(k 6 10 0x8763c8c4a8a74285f9622bd2a8f93b9c6394e2c51e5fbec5398e3fcc77db048da4e49e3a46dce12b1b49df707139898a2c5c31e3a80a1e4609ad7e722c69b2717e93c6dceb7)
(k 7 11 0x49e376510b2dc968888ed756516f5993c948d8958391f4fe4a35d562dd7f2320e495ee444889625594b5bc964e475391632744636e70d120c5ba6d0e0e3073052a305115588709f23e2e6b8a6a472783a55f64e43ac6c2de4e6b236871325bbdc83871246369502de4b2714f1b8992746d0e46cb71325bc95ee5173888c9493a22652228f24a4d4b210248c94fa2450132add7f69))))
(br 80
(k 7 12 0x2bca1a169395e49d76ff3dc0e254bed2353848d3260c9d5e15e459330b2a57e7b8990859a98c712a5cf1b0af4390b2a52e0a975a9dfe42c5faa62e4d4a97bb2c7b92d3ed2e28e9da129713e47bece713f235d84b9ee579d5522bc4795e91c6e1648c3fe72fb1fe3fdf691aee4f07)
(br 150
(k 7 11 0x9b3dc44cb1ce26c8b4e485936d728aac943b69febb4b83fcd72ece2971ae5d838aadfe2a57f113d82fce6579114bc9c45dd6458bf2ad5e4452f0b15e2ad7641cbb22283b5d2e71478f71ee859173dd52bf65ac4838bb6b8ff1373f1fe3fc9c939bd4e0df27578d710793917b3a9c41ce241cc6af10b8390b26d220a3db4e3073fd760f69b10e7110b57e4e4d67e636bac52ec1)
(k 7 11 0x196ab3ec65afc8392b8db9c49ce206f93a9c93abdf6c118232d5612ec108f5d982d741df615e7b98c3dd96a95f82229954c6dcf551ae2a4cb24e26e13072669f8bb9396650d1758b052e46c95bfc88b5c8d92e2a577071ae5993f46c3fbac9ec9d4ec17d88898c20cf72028b4c87bac49165aa57e49cf71277bc45070875d8b15451154c6dce65))))))))))
(br 136
(br 114
(br 95
(br 98
(k 7 12 0x44a15570f08f2ad12af0ba5496e958f6971164e8549c44eade4623693aa4f62ccab274a09138caa4bafd1224b8929ac4f97ca5a5d3a3a55e4c425a7145a37171062253e4bcec3491b28d343885da69ed521ec2549d3483fa748528d356611246ba4328ee13b574497d1374953a869a566850852a52a469ed56f7)
(br 88
(k 6 9 0x3c9669d12d3da5496893aadd618c8d554236aa7b0eb32addee2468d093d569a21cab91a55fb0d24e31a1a12e75bfc22e622ab4d3d92e56d2914eadd35d655bdd1ae9)
(br 78
(br 128
(k 7 10 0x1572325cb329a7106375831c3d2759a3c9a9fa3891715f279191b45c2a6630f13598bdc47a4698c9d122764662ef72630f4b831c3c99bdd2775b2c56d3b48dee48cb38d8f712f39c6d27759232cc3191e43bae66b7)
(k 7 10 0x13550c38cc44952f1f112388eb5b89392e5bd2c9396eeb86bfc599565548d9892715246d2e1a4c517246599337588998aae3245c23662890e24c6764662e972762bcc6eb65831a2e5352338c9431aab0d22f195bbdc32d0e1664bd2c4ce3e93c8e1a4c49190f49d2e872ae32fd))
(br 126
(k 5 8 0x11925208a2ecc42ec650e7d15625d4d34a54988954350108b2667b3ecc50e48c25c9b012569a8d)
(k 7 11 0x968ae536665d26e93a1e448f67589897c32ce6890c6899ec2dd0e93bae6629acb57a344692d25a5d234fa12e758f68d8085bd2e1a235272bc973add2ff03da44869a52a434748eb45e328125a1c62e5d3e88987d31cc44c59625b3b246ab74cdc0b2989134b869334c426adc989ee0218c20e4f551234dd1f41959246664d74d351af7)))))
(br 85
(br 123
(br 98
(k 7 10 0x27662a92268791d1466e09fa2aa31d8ca242cd2a1752d4351210a65a24494feb30fe7b4e9a432d5e3f8e932c7ba6887c752e3a47b91a0421e91c94918858e93b374f90f50492c8cfe1dc654ba641063babc7f4494515942cdd13919190ee3387765cdc7fc4d2e0ee6d0974d8659b47b41984578fe4ba26628d)
(br 74
(k 6 8 0x26cfd16675c6412e7b4d8d72cd0d939fab110f4392e3ac2ea255ea911a24e54cb4fd8087eabe32a5)
(k 7 12 0x35a3459aa43d92e759669d15216660cbe330d04db051a4c45926c43e624bb2cb34e825c9a7b127534b2cb52c0420499369192e835c64579273f92e25cef314351a2628d5488d03d34a0223663352a46590191c9c3d854a2f316587f13e6942c653a1fd2f12d2ebcc96a1e7b32c0ff2d3d89d2bd9701085274de29e1e25e7b214fe32d5f1952a2425d2f2bd1a1064c5128d548978fe57a3491a6e8cc754ae9)))
(br 127
(br 155
(k 7 11 0x152850af46b04a68449b48d60c0458931534ba0fe44a2a4bd0c5d92ed74c8a523582d103f9769f12a974283faec5dc5489a5d32c50c5234a9152a557862a24a55d890a341123bd2d1a62c7462cb52ee9)
(k 7 11 0xa53049092a970954bb142765e11e53a356262cc495895a963a14b95a5ceb46ba436847cbc93a54e94687b4ec04898b114e1748d44b061a11347a945291a12e3ba3512c1808972a5d2454eb4a889a243a5135797644d2e8d15e4ba558b2d12e1fc976288309d3c962a7988a723c2754e6bcbca68973d88d47a56030f))
(br 135
(k 7 13 0x12b434c44b9822a47f5998a50c3f9522a52b4d45458952b33164a476322a46891262883225534b2c662f324625d8a0a72ea748d3166225c53cbc958cbf4538a51969d4b89d438991ae7ea946091e4c54e225ae8d14e9d978af04bd0dae7b24e7e89746a3d2b01)
(k 6 10 0x3444eb1491a542349d1826591ea58988f4ac04227194492a13a44d1b3112b1562bcc234bb25a8c8bb689d27f0c55da7de614a46aec9f80c5c44e4e234a55d897c4dfad7))))
(br 135
(br 70
(br 128
(k 6 8 0x3891e4ba74990f7658f61ae954caa435e5e1edee2667b1ae47a569a2b295196f78ba94609326588f4389923d2aaf)
(k 7 12 0x3cc32d4a1eccb54bdc3f4f30f665bdd4a1fa870f345d96f7549f4538a79790e4a854895529834b79825c79d2e62a712ac10a5a9c8932e6275aa445cf6304539ecfa4aa95ef190974a84c5ee75a1c32e62449d69f25d5222eff12af307b9891950d2a29719418853066e65bdd4a1968ca569710e7f9e615242c6d4b22ecb7bcc454d4b50e323dc8798bad4ed11e632deec5))
(br 75
(br 88
(k 4 7 0xd71aed125a7e8939524d85d85bce4a95)
(br 123
(k 7 10 0x9ba8698a743eb0492a648c8c62651650dd61c4fd31596af125315324d8c109d2dbcc80a4a62a6696465432869975acc1fa969a52a2024a9a5314e87ea5a69174993eaa465a3222ecb80898a329d1f4a19972d6892d4dd2aa5)
(k 7 10 0x991e60fb014cacc202fd4649b3ea942629bbccfa2760213254bf41f4b34c98301152f3a5a1c2cde62643fa75a262c847e8cb3f4f357832d3a7eabc969faa9348f331452cc65995301464ba3fc96a32f325b0129a8cbf54a95)))
(br 60
(k 7 11 0xf6fd438cb8b94b79871215d69d0d18e8993e82dd2dfac10809e67ea9c95608a5bcd3a1f44d5ee7123a939357b9fad107349d3b014cacc6b897a75a2b10cb45dee4d49b1fde60fe65bdc7b8f37ea9cfa29c9514ef322e475e64a88514ef33ebde322746b92afd45c35d357ea6602a5)
(k 7 11 0x98842cd527465d69d1fa215eec10f7629270f7659e74b4e83f5828110e465e65d4aabc7e8af2652a48c7e8fb313adeea92028ba6e405ae0899a8cb549fb310a9a6a6a7e8cb96c049baa64a4f3a5c65eea512a294eb24e4d9527ecc5a2b1))))
(br 75
(br 140
(k 6 11 0x1e72745c3a62e9f20232c9544ce979abc939d20fa54d2dfb1f1d62dc52a26f322ceb28e1dd5393b2d5e0a18a2af2a4a5a9b2c32e86eb0eb2a50e2a457a34a594d2e3ef7)
(br 150
(k 7 11 0x10b1ae21d5f13057c3501065abd0f1393bf44f8e923c928cb2c5d2af9388f4c4e98bbcc16eeb32c43997131973b1525896e2a4c565c5e9e294eb4f889ba4f318ab71526294a18b374ed3189b2d5ef714a7ba265885892b290eb58c5e1a3041ed4af744e0211a4abcd1729aa9748e944c95089a3d5e256e95ba358aff)
(k 6 7 0x31e2e1327f2be4f01065c4d5e254bb2275712a32d6f4b8fbf42a4c51525bbad3e50cb71254ca2ca1bad5e0f73b09557686eb1fa2e345a189b5bd2e3ef7)))
(br 140
(br 70
(k 7 11 0x27d2f24eaf0a52be4e31caf978578c752a563efd0c7529174f893ade3e2bae914b51e26748aeba54a0fa9560c9d5ef307f2dcb6a1d522bb290b7175284cd1db8a2ea553863a6c4d96e8e8b741a945b89543906a98f841aa420d53231528910a94a2e1f51b45d1f23b3779a942154a106855496eeb4f862a2c74bac7594acb0cb5289560ca432d1222c4492acb528cb60bcd5ef7)
(k 6 9 0x9f0fd18252bce4eaf0eb5488da148badc276368ba6ef3528cb49c4a54a60d4c5bc8c998cb93bcd5ef716e14ae95789d2a4c1295fa2bc9d1d6a92a63f65254de68ba95ef1f))
(k 6 9 0x47c21d272dc4ab1e1a4bc4ab1da2fd09b3a52f5b88daa4bb6b83ba555f010999784db4474a94a92de3e23ae9028cc58ab713747d3168841d35d2a94f84c92b013155ef7))))))
(br 98
(br 139
(br 123
(br 79
(k 6 11 0x879f6175e34d157312cc918ab598ab43d1914392a6afb4b9344197e7d956214a93c6b621e832fcab9884cd0aab59833aaca2bed2e6312ed10fb22c8325dd225d6ea5)
(k 7 10 0x8b25c2fd3a1235b32cd14badc7388923e87a1d061323da2d7e264fb106489ec87b2d2ea917e0f6919667221cff112469fde61969748c58d533187aac0e25cd3df65587f2fd222ade61634bbec4b9633faae1eb30835b89143c73a1e53de2f33f8b732c254f665a444c54365c3d2ea5))
(br 93
(k 7 11 0x14b1923455c674f94d4550f4644092b2d47aac12a8fa0a1e8c87122666a0447a565a97052a2a66a7e1e22a8125458d0f29f2d8aa7d5612a54a1c9e99a4a9fdcef308a91299132a53f89520e8aa5aa9438674b52e4b4971218a8f3968871de368d4fbec4487f43c8f4692f0eecd5292f35c87549374344351b2f0ba3e8b946c8447b353ef1)
(br 135
(k 7 10 0xa92fca525c5497e25c6699c8fa6a2aab13ecb0275572590823d168dd34a6a757e274a51568dacd9af109f2cc3fa9452836a16621fc8b8aaae7a1314391e26e92d8cfeab66bcc2a4a56b97e4f93d3345596652d34336c7153f89d1664ea146699d2efb)
(k 7 10 0x9f558ab23dcef31ae294ab478ab4f97ef112b25a4b53eab7f8bf78a5c2cd3a2fd2e2ade609795cb43352f197fc9c5291e35c9f1525283a54a8d4f8a9295ae2cd7e7f7d85faa4a50a79fdf69f0bf548bf59c35e31b))))
(br 134
(br 123
(k 7 11 0x9712e27a448e9229d06373a648c93b5f9e29f11a25d0625c8d4f8fb3c48d2dc788814bb2d22af1ae7d848a052e5f8f14f8830f69743883232bf0a2e71ae4cd22f1a68fb10648b9d32a913a4687f2fd2f3fc7fa7c994491f0ff6b93e5313e4cd137f99ccb4b84beb68cc742a57e831e247d2e4bd16d73daac39cab9797e2fc4e932e78e83ed0a3ed32bf25eab4f88fb9c8724a511ce5fa6522b3)
(br 120
(k 6 11 0x5dadc4e9222aca92cd7e0cd4091e2ae26972cd5f2713e25c46aed275592746d52d70a95da262ae4e17f4d8db9c3352e35c8f9389f12532d0e915784ba044fa357707)
(k 7 12 0x25c93c8c25e3f191132331f4badcd713a4882acf6694a9271164bd2d32bf0995d854854916714c92abb8f84ba044399a5faa448acc57a5a95938d72ec5f92a17ea928d349192f2fe62998db9c5789d2bd2e244af2ec5792b559764182ed321c556cdad92b27738970cd419962bcbb2ad2b278c8af2ec12a89a452f2919a23662ab96bfc7f84ee5b0757895d3cd73fd2f41d762645495ee709954b5e36fb)))
(br 104
(br 123
(k 7 11 0x264b72bc5b8f67989987a945995e6b93e2bc3da9506fb12a4e841d3487548b752892c3c5296e834c817d16a521eb379b9c66a0e5996e06da6a768312d6b9ed4a20c23e909f5457da7c7db5c5991619b354f5f70f4ca5c3353e14b45cd5e612ed73ccf610a4ba7d6e8d)
(br 125
(k 6 9 0x14a2a5af1b0b3295074f8a56b884a1c9514a5585599d32cd4bc3c4b8ab6b88abfc84a1e9741d3ebb11f4bc96c1ce245441e5a8919a96a544f91595a95d2af)
(br 121
(k 6 9 0xd73fc49d4a5da3447883a353f0f087336627f9aeab0cd8f95223d4a089a255654c44d3b2b529fe4e2a4479353fa9636116a52ce1ee7)
(k 7 10 0x12eaf27cbb0af35c4aa331f4b83892b1f12ed755854a1c99067438cd4ca5c4e8974c92aab87bf44b866a5e4e2bc6725c4694b291765292e99878a50cea912743d4a9d11da581464e99d3656af73873a4e7f0ce11f2b6baec408e9334b1c851a26a95a361227c4acad3a9712e4a84ce3a897489547abd56ff))))
(br 144
(br 120
(k 7 11 0x2ac19cf74b95e25c44aae1eb30879ee2ee0f4d44a7c7b8b93dd074f89f1730f59a744e84fc1c35cab92c3e9a35c7ba0e9f43e7aa909f2acda968b325a32e9aaf3e841a1e4f9ae5525a1c67a41d0f35e9a7d54827e0e871664fcec27dee838cb87d347b92332e1eab4ea04879763dd56177075785cc3c2e67af70c6659762bc38aee8a2ed9a2ec635cc1d3e8d)
(br 70
(k 7 11 0x7ba1eab1febb11e658fb95915424cd878318ef075dabc21e9712eaf2adee8b10f0b94248fa6f635dc1df62fc5dbed0f0cb579765120e2125d9c438ae52f2909741d0f5da640b99b99e2a55c670ce4dd1fab97d2eab7f8fb4dd4d11d42c8d07172276b97d833cdd1f55a5dee9f)
(br 150
(k 5 6 0xe743c1729795bfc4f90f5489f43c89c752ef70bb7389f2ed2f07)
(br 170
(k 5 8 0x971f68729a9d0fb13e8ebdd3a5112e2edfe10f21e97599767d06759a75f699)
(k 7 11 0x1663ed3e8927a2ccafa6a54598fb39c4fa5d729d1ee7d8bb3a42567b7fd35cea90ff152f70a97bd352a4e88aa9aff29a8ebdd12ab09715ebf7f89dcf48789d255255fd344ec75ee2ec7b7d94d454fb23af755a044b8ab43c7389527d56bb1d24acab0fabb4fa5dfe27d1b12e549670f07d5493ebb7d86ba1f4d0fb3d10f598894fa744f8bf59c75ee99)))))
(br 149
(br 74
(k 7 11 0x9d156739194bb34264cb87cf45564e15ea511e9787d34658832ac49d5ecb52855aecf623cb19ed2f2d1ae2cd7e878294fee735d7622ae7578848ff96ba47b4bbec26696bfd27579ae22a8b14a7f0a5d3e5a294b3938aac9d4f8aabdcef304654aff2bd0627c2e92752abd561dd275f829576ab6b85d1567b0deb31324b5e622caf55a95ce4b49d196af2128c974a0a3296a952efd)
(br 84
(k 7 13 0x19b0f1f63a41194b5fecb52b3506334811069d22c74a2556af08b55b5c79822d56fd44cba1ff4d4b5d222c79a1e7f0e229506af66b9c7e9fe2828cabc87bec4b4e23392d3dbfd9a25afb27aa6a4e96bfdd297087d34ba3d90f49d2d7f93d4b487c95f6097898e25d13138a65fabf)
(k 6 9 0x26f0f0b97e9f678cbc3ee3e23a971565d8ab4bcb5fee919612ef1878830ee41a5dfecd21e4bafc1d279bc4fb578f125c4bb361e4bc57ba5ce11e38c3c9aa5a92bec38bf57eb3)))
(br 89
(k 7 9 0xb99e96d24e1a6da9d5f89723ca566c3c2fd3e21233afc2ea5c9987bec1569f878255170f24eaf73bcc348e2b699a10ee7132bf17e97aae3a25c6321c5497e1a4ceab12e5fa661e07da169a4cafc3a5120ce85349024caad3e43c87a3ee714a13154a1c9b9fe1e0fea98faade6f7)
(br 79
(br 123
(k 6 10 0x15e87a34266968da76bf08d559b42bca9418439e6af4689d8c64ca757e23f6d3a4ff11999a6e5b51d97d6c34854d04ba46cc556891f61dc969c4204714ee3e5319d569713b789193c5e625d6ea5)
(k 7 12 0x35c454d25c94a66c3c2a533419566b88908d2943693ab99e92a66d5c13254b366252cde1ef32365f9ae4b4a54550987bec12f3a42ed2d128aaad5e234224679baad762fc9799a5f99c2fd32454a933596335e62accd2fccf37878448e2bb11b29176992122659a11b2d74aad2eff))
(k 7 11 0x10f11b2edce6ba1efb0cd43a1e44c52ba4cd3f9ae2acfb19b0f1e2295572711252b9d5ef3087cf4cd3384bc3d3a32c33506f3578cd1a4a596bfc23ef343cd75597e4184189987a5d9a1cef335c52d563488b25d330f9881fd56f335c4b91925d964ca0d4af7))))))))
(br 102
(br 74
(br 70
(br 128
(k 5 7 0x87a0e2a5ee7b0878784b9772d83a3c578af4b887a3d4f2b1ee8d88ca3e6641e8a2367b23e2b17)
(br 104
(k 6 10 0x2a4ab0cb23d4a25d5653c3c4b89755825c7f409eccb0fe348c28f52bcc52a0e32c99758cb4ba7c9184fbcc47bfcfb4b853bfdd627e0ebb)
(br 116
(k 5 6 0x31c529564555f2b1d68a8f741e5a9f0fb0fee7528c714f9ab9e2a25ca912e83abe5af3)
(br 140
(k 5 7 0xeb3dc47883c3cf6c71764fa0f1712314eeb7d8a5a829ddd457d35fb2b)
(k 7 12 0xc7047d8f2339dfa14eeb23ec70b2af7d9ff2b1fe838f79191e3fceb65a7c22f1522eff22ef73ac63c1e861568f32c2bd1e52bec3d94af705594e8f7d8717bbae6a12e9f12f2b15e43932c77ec3c4d5fe21e73cac87b1dfa2bc439561b4a78ba3c45e0e997daec4ac4b93e47c5c7da1e25a8db9cfb43d1ec75284faecf722e975587dcd46392e31e2a43c39becc783d0d5ef3)))))
(br 82
(br 140
(k 6 11 0x11b1ce7b89cbad27106f77f8b31cc9991731cb245df6a1966f7879ec4592e2c9174890745d0f22e37acce64fa3c7b824eff74a0da243d1f3fe5621eff3de2ecb)
(br 150
(k 5 9 0x7907f739ac0f2c74d8fe54bec538fb63acc3c8d6cb0ab2ccc620cfe8f)
(br 160
(k 6 11 0x12b45c54a870f059c3cf665bdc738c72ce1e43c55932e795bf43dcfe5787f6390f3d91efb087c5def250af8790f7b8f71330f7db447b8ab9a8ff9593e24f2b5dba44ac7d92f170fb8bb1cf62ad1f01)
(k 7 11 0x32c7b1eeab125849015781ee4b357bc3c2a50f31d5e26a929edeefb2127e8928619ac24af798929edeee70fb39de61e7250f354d15a22bd232027ec3c57bece79587d9fc3daa62e6513545dee22f0f39de621e7b7d89598efb07f738f731c7f7d9430feb3879ec87b2e7a43e0239c544ff170af3ddf60fef373cd5d279))))
(br 76
(k 6 9 0xe72fc5daac869565fabc2a5065f8af22d57411d61fa4ae2a83abe1e2bde629c7394f2b14f1731c75cd5761d70f1369acdc9ba4675a0e63c2d3e79)
(br 64
(k 7 12 0x970438a8718388f06395a1a43cf39a8f332831c04bb3ce5a714babc918bb2be2a39cff26af723e3f51f0f1fe7b8652872d38936435fb330bba19e66586347abd2e2fc26a8f96bfcf775aac31a2e26b2579883b1c968ca478c741de6af7d90143c7b93e50e1e851ee8794c4290f38c1c8f15e26c85937258787196bcd2e1013f53387a5c4fbdd563dc15e8f93c057eb3)
(br 140
(br 154
(k 5 7 0x3dc11f0f7f89f7ba5c7bacc25ca7878a72ac837f855a7deeeb)
(k 7 10 0xf75143dd7e7b0f748a1e3fd7629c47e6641aa48a9709f17745688a72bc9f8684fa5cbb8bc1c2fd524ac83c343c92f17538ff27c9ea8b171064fc3556eb1ee809454b5f63ec92a8b0124aa2bde2e1f7259591f23cbf0972adee9f86acc3787b4191f43d2e1ff0123e7faec5592e9f68857a0c57aac7d9fa42dfe979587bafc5da1e809fe7b8eb83a5c58e1e3fdd67baae2f4d))
(br 150
(k 6 9 0x4b98c4b8eb2ce4e8f05dcd4c63447998f01549ec5589725668aae0211783a9c4b97eb31664b91775aad2212eaf2ac5791eb3798972ad7671)
(br 60
(k 5 9 0x1a25998d450f395a2f2510f456570b25668bf4318879e6af2ec87a7e2a43cfb7589f3cd6735)
(k 7 13 0x1f687c5d2b4347590d18d2f2742c4bbf48aa0e404f34347491e65a529d9e72b4babc579ee22cf68a9012030d080c3cffb2cac87a4f174b893c35d6ab17e4b9a23ac7992297388bf39c41bed0f3daa45597e7da1e43de6b31015987b98d2e25c59c9c4bbf51e0af55c547e95297658559669a98c95956fd1a225cbf80aa4f741))))))))
(br 82
(br 104
(br 70
(k 6 9 0x3fd011fef3236759ee4ba7c7390f3cc9f7b98e9b0ff43c7f739073dd3e8310127e8625c3dd0f4bb2c7f9ee852c85974a9c25cc7969074251ba683ce4e879fc9731ec63ad3a8f)
(br 140
(k 6 8 0x20c419ec41cfb9da2e8f07b4b87b32d1632c3dd5e49dfee9418fb15eff15e318c73f90745cab01479a48793e1d2f71d70f12b758e97bbfd0685)
(br 150
(k 6 11 0x20c1ce4bbcc3fbec839a8c739c9720d5218e738977ba05367b0af25d02cb1ce2061e39e869a8f312e55c064e8f)
(k 7 10 0xaf0d34515620c8f8783f936f373c941d67ba0e1e31caf3dc837d8878837b9ec8f73cd44c9962168a1070f09b79b9e4a511f623e1e3dd0f79874a0c7f07fb193a73a3e4e24c73a2c971d27da0d528599421e9924e2be56ab41874a0c20d330f7b86591e971962bd1eab8087b23c2051f0121e7ba0df741))))
(k 7 10 0x23c47acc2c91747b1c65aa487a9a798fb47847bfc29c8f4f9670f31e5621e4f956b312ecb21e7da328f8bc04234e7799663dc92a6ef14f92711eff39e562024facc1d68d4fa9c7d9ce788918ca3e2ee9))
(br 138
(k 7 11 0x29d0107ea9cab1fabf4f85fba50159cac29e4e2aca746c5c2630f2fd3e14ec717e9f7489712e4ddf673abc286ff3f450dfe7e9e61e73a9c878af7d8351164d11e53955feab68a647d8977984cc3cfb39c265f679c5e6221efb031a9cbf32853c3cbf46cac268bf3291b178083ce5a9715eab14f47d8e4ac8357bec45e02bf1e6e774843cf623e97659a414e3e99caf8793e41a65a2a9)
(br 146
(br 84
(k 7 13 0x809357b93179c3c41d17808af7988bcb5197b83190e8bc042bc9d4b4e23e8d132bcc32e2ef787a5c8790f799174341225d3f87f32acdeeab11f6392d5794722f017b841a2e559ecf30fa9987bec75a1e4353522f0f7b82e9347109122d568b99602bf)
(br 88
(k 6 8 0x176879ef170f79690720e9b78c3441e32464f13ed4ec718e20f198781f6330f7890f31de61571d3cc8ca6b0f7bacc4d51926e1e39cab21e2ae4e4da5de6d1)
(br 76
(k 6 10 0x5d8af2ede30d1ee3dc9b78a7c2ae1e7b8e73ee1a2bca76385794ec73c8ab1565395f0d17e57a2c4bc5553b1de2711ee3c54e57825d2378a9d8e136f7136f14fba414353bde1e73898c3d56d1)
(br 78
(k 7 11 0x3dc8cbac535077db1c8789f7b88bc3dd6d113e63820596f768abc3ae1a459014f8eb3cda2ab0fa3dcfb2fc839ee87bc4e2688bf17eeb15efb24e83bc6763dd0713e23e1ef18b88ba1ef121a1c66af7558af2ac57bec388ab68c3c1c61e9383f95f357bbc5e6b3)
(k 7 9 0x26c2fe2e49cf74b4f1869073ed8ea706d0eb47a062e3c5333ad2724e4dbde1aab1f63ecf125e8cc3eba53d2f1d693afc3c5570f958eb3dc43cf778d0c759ee58e1f190f778c9e2e1eebf3ec23d2e3dd561fd7f2d0f7a188f93bc61ab3)))))
(br 154
(br 104
(k 7 10 0x53954a90ab3ecaa9909b2cd0225c0ff0f53bacb33c8ab2aa742ed2e759667d84bac5ce1067f90f20deeb18ca1463a1e29dee3fc53b9cf70f753c3cf63ccbb1a4590ee4d8f7539152e0ab478e223d0665bfc1f687aa506f721e8c898a870f7ba9dd68d)
(k 6 11 0x2c4c7058bdd3ab325625e1e41aa446475bc53a4b4598ba54823aa720dee8558c643ad32f138c343ac75a7d7e7d8973ade213ebf05fa0dd6551ee738831aa3552e9))
(br 66
(k 7 11 0x1172cc4f82ca9d8e1c43de6e21c9f2ad4e4e96567191174855645c465ee265e2515f6c75386746cf759ba47e8a77d9ce20cb329d7e1f6b30ce759eeab2747dac4ca2cc3acce8d8eb41cb37ba9c9d0ab0e29718e83478c753ac6323acb114f2fcce4f87148acc388f73f93a5887f31c9f4ca9de30d0972168cbed6628a8d28643e4e28b43469fa995394528a79025de6e7a2a3443cff9ea9a22effa2c6562d1)
(k 7 9 0x2c4b32a4538e95993a589013cd52c71172ac830972ec055241c58a0c58c742a57e7dc053a18e31d521f6c753c1c5885d5488f63a5c1fc8f3887f23d4eb348c344792e4e91d0972add6ff106f714349d2ef3588839e69d25c25de6a923a80a9c3cd2e11eff75aad1ad1)))))))
(br 126
(br 74
(br 134
(k 7 11 0x3dcff3ec54b9c8d9eebf15e8fa4e20c8d6387b4a43da1c5da65cf2305595f0127cd22ad022448d202419226b9a5521ce7f87b919274669a831ce7faec9695e25aaa9edee9158a5c5f9ce39cbf9393e6b839cf749e5a47d278c974738439cd7eb148acc9398e18e2bdee838c8d73fc578c78fc8c7b9ff194b897b5c244d797bddf6c1)
(br 104
(k 7 11 0x1feab1eefb1ee6384191af7a685da34834387db1c5393ef72bd3223e93abd572310e4c8d77d86ba2c93abd57151365d94e10e4cc3c31cbb4cbed5ec10d75391f27d7211e635791f23e6bccca191e65abd560af4fc7cff14f48e5a4b4af4266b0f13e47de6f70f78789f1ec8f96b5cd223e7faec48d570f1fe8fbcd623dc95c3c6b93f1f17235e126d09f7b9fe87847cb50f6bccd1a97)
(br 149
(br 140
(k 7 10 0xaf2c4e2122b12e48a4ed554ea5c39cc7122975885d5383ea355ec124e1bcbab3031d824ba0cbf0c1b3abe4e1ce53c3cbb304a5a5dff4d1e6558e72aec63fd5d277752287395657c9d6610657c9c39e1e57897a5bfe9aa5)
(br 128
(k 5 7 0x3cd5e558b35fc9c2e4a5b38c74c8ab2664f0f11a4c9e611f352fe4ee7)
(k 7 11 0x31df65fc7c5292d4bbfc7f92e2658f0f0734b90f2ec732ac9952b9c43c87acd824b43f92e5db9cfb0c629a7b558651e5330f52b5c21e9731ce735e7a11473a1ea53c820e9a55c3c73c8c9186b92eab87cf51a1ce6b8bf25e4f4d1ce7f98c5d92eab9685f92e25ce72fd6232cc146d347d97e2cdce633cc3fc46c3d2e35c9f5daaeaab9)))
(br 99
(br 140
(k 6 9 0x2c4a910f5895221e8fbed729710f5cacc20cf35cb049491f9d90f49de6a50979ecc15c9293cd4b5d)
(k 7 13 0x3047baa8791ec3d8ca2867b46a1e1e20cbb73c7c96a3e23643cf6873ceaafb046aec8fa0e461524f88aa35771f7d84cc8c9783da363ebb3cdce1e4a5a3450d5346d342e8478f74d0ca96976a6424b99a8a93042a4f6b946a1c96bcc599821e54a2ce461f66520c8d8aa661f3d21e3047b2169187b50e1e9725e938b391b9c87a3691bed0e1cf2779897a4ee73ed3301))
(k 7 10 0xe72ce4f966968f30f12e599835515512e9f35d7e13ef735df646c3dc7cbb3ccd77384392e6bae46ba948a84ba347952a7c5ca12b387cf42fc4b9772d3edae738e72fe4e25cb3304969ce7da95ee07b96915439334f49e1f01)))))
(br 82
(br 92
(k 7 11 0x43c89cb4f11ae738d787acc97a7a9f08b6b96e4b88b5984badc91a1f3d4bd3f2b032c7c5d92f958658ea36462bb2f102ae9531f8c91f3ddf647cf3738511ee9ea343c90a1ae2c9e4f7292321e66250e7af387887ac52f44de2c7)
(k 7 9 0xfb2dce725c7f8a787887a9e5e9f1ce39d0f53acc25ea7598b11ae53cbd133e82751f1315d79a9d8f190f37383c98e1e43ce7116d71aef732853c3c59b9e5611ee725c7921e7d90f3ecd723d32799958f01))
(br 66
(br 104
(k 7 10 0x3da0c8f9fe1072747d337ba5c4bd6e1328d20d8e10653a7def2307ba0d5211aa71354b91ab943831c975c8b11ee4fa347bcd54f3179825e56b3262830f798966a74cc3c2a443ae44c61eb16388daa4b96b841ac427d32b30da5991f4bae5eefb)
(br 92
(k 7 12 0x1f610e6bcf61e8d5549ebc46b8ab97a261069d07b339ae8b5fcac25cf22e8b721ee7588e70f208db5e7af11e4ba58c3e6ab31ee4bc7dbdd4e43c7f1e246cbd36087bdd1a58cc453a57232f89184eb9e3e46ca727434a6e1f3d21e91cbc789f687ac4f63ec4d93ae73c56652c4663e87a2c418839aa752ec7)
(k 7 11 0xb117ea91661c5622c58e20c1ed4e22c9d5fcacb354c64978d739cbf459233c4fb0d743b9c29e9a4c532bf8d873a32834c4489aeb37b8a72fc5591e31d4e5f873cbcbf3dd66670e23fcf753a7c2fd32834e8e72fc5f90659c64f10b38c9c5630d)))
(br 78
(br 154
(k 7 11 0xa94d94e1e5660f2b35fc047b85383992ea73ccc61e12e837db4427d2e598973ece71e62fe9a60c3d1a2cde2b90d1609541a61a23f133dda23dc63bec264ab538b96385d3dd530f0ab26552bf9888789755b445390f39d72c7609311e6b91ee5f887cbcf768a656665)
(k 7 11 0x18f2330455a46d105bae4bf548808c10835cc9c2e50e97aadc4404f33f8f641aa58e1e6c71e653bdc918f77da64978c70b94b84bae4a7b3c3d0e12eb929def55688af244832473b1a2872ac7d9ce5fa3e18c8b2ce9620d8e991224c849cc791a0c9146d561a65))
(br 138
(k 6 8 0x17ea90871af2f13195afd530110f4390f5f92f29687afc87cf53e1ae8790f2ae5e9f15649d52bf958fb43c47e463061e7da1d8eb9)
(k 7 10 0x4342ad82d11723597e58d0135c91d545595ec186853aa48ea1e5387bcc552b96389704cbdd2ea712eab22658deea9689944b8fb9898206bbdc85afccb31306023ec2a54f0f054a9e1e7b2261f6997b8fb43d62970ff55b05a221ea92c4bf0c77d854b1dce31ca91527b0a76392f4f9b61f311e27d97e21c4f94cd7878bf32a5c55b057335))))))
(br 82
(br 142
(br 104
(k 7 10 0x12721e43c5792e74a5f1983bac0ff2739cab978e71cf4b25e270124e87899b9c11b3315f2773ba69a24e4db9d322bc4e8fe1dd5e4dcd745cbc9ac4c22caf999d6e955bfc25e5a12e74c9e3244c9392e4cd1b45ba5ce31c5398e4bac61ef3)
(k 7 11 0x25cc6ff3c4a59e22e4e94bbcc87a5e1d25b9e5fe224e97b83a5e2f79d8b943c87cf4e90f14ddd252d3743d12f779cd4558af73853bcc879197b8d73ddd2f111f7b95ee71d63ae1e25e7f7baae6ab32767b8a721e8f7992f44c29ee789bcc9a8b74d64a122632dc7b296f38cbdd1224c9b1ce8ca14b70c63d96ef10f14f88925c8b26e9ea6222c6b1ee868d87bcd7225b1303fa248f29f2b79b9e02c7))
(br 116
(k 6 10 0x46d1b1f79b9c73beca1a6ef124e5b9ae0afa6c042be9e1664aabe4ef373cac41ce77db4424f0191845aa51b0ff277393527c2353e4f4ff1b7d8a7bccd727de317)
(br 74
(br 158
(k 6 9 0x132c72027f9f6a90fb6b846bcd8e10f7db1ea643e561e70f1828dbee2f431fe9b8b311a8f0f660b5c4788b6bbfc63a2ef3879173fc45d0f47d4f46bcdce264790c2578c743cf647a35f735)
(k 7 12 0x3fcf31e4e715285a2e688f2fb1563fcf3878f3738479e74b7dd7431c42df72baa842df673cad1707dcdd275792b4d52e23efb6389b73d2c7b4d1fe79897182c77d93580a347f8d131d171ec8f7d81aeab3d93b18cab47cd6020af23e972724f530af93cad1729e7f86b2cc8f93c05e72d))
(k 7 12 0x2e47d4ac8fa1e7396eb3073b45fe574b97888ba342362ee718e1666baae6b2d80cbc1f66b80873bcc738a987c065643ce73ed2d5ec809f66b246b72461e61e7dd0e2e3cc3c9e70f1561ae2e1166b4693727cb33cc066a1aeff39c2bd561365bc05ce18e57c04837d9ada33d))))
(br 78
(br 120
(k 7 12 0x912c4990939ef4f2fd6639c59a9a75afe562a5064bcbf166e71274cd66f78e85fc5d07133b694ef74fa145f9ee17e14e3da0c9f7ba24eb2a8bf17e7b99c8b9ee9f3485f966102bf75c9ce70319564ca26b659bde3b3512339d0757a667585b9bc539fcaf2fc2fe56a917eb393855d1c4583fc9d669114d56cc6459671d26a5ba7def25)
(br 125
(k 7 11 0x83abc8b93b8390790b1c27c58a3e2e4b52183bac4d532439ce1532d14e25e58cd51e3f994439628d0993fafe2f1b13e9d86321c42a6a998d896aa4689fc42a7cbf8b8b326aa712a59a449ac045588946a7e5ef7)
(br 123
(br 115
(k 5 8 0x11b2728ba3649495938b749ca9216b689055c9d178090656c8b8ea5c8b8ab144991175b97a3eb3)
(br 140
(k 7 10 0x974f9071f1a327053afc83429444e63e8d897196bf20e4e13e41cc49124e99c76e2631125391f27d2e47d0687075a7d2e5f8eb1eccb41c5c4fa8e4ce2e12a9c9974b1d7338f8a9a8f55938893048eace5eab)
(k 7 10 0x13658a6a830af3fee22be770116e9f26a939962ce5eab0c623b25288631456e495352253226531101474c6eb23ab332832a5c404c64fbac5ba251a0b131bac1f481224c6b7968b323e8da4eeb05898dd6cb2968d92e27dd659adeaabf)))
(k 7 10 0x13e872c44fa544b90e20d6213e57a0d2b1908744cab9391712b279185bc6c8dc5c919d6265524a88f2249559c9d7e48c4392a5785791f134b96691c9dcf0112a2c62e12a973ad561562ad6212e834ac9c589172ad2aeb8c89395e8905bd342a5064fa6696970a2102b7318a75584052e6325693d5532eb5f8af0b1ad8ab4ac9dceff))))
(br 96
(k 6 8 0x10745c6b8b1488635dbfc23603230af418af0a3ca55e837b852cf748976977fc64639ae3dc7bb5cfa26d2231cf759881264979fe9b07bc1d225dc654e2047b9fc83c2c7ba025da355efb)
(br 88
(k 7 10 0x24f1910635cbb4bcb418eaa18d2218d175d857a0c57a5e32eb39c8c919176e78388b87155cb455a2f1975bfc41dd631c83aec8b8bb83bae5a3ac96a730757846c5c91b5e36fb0a9aa8536aa7b4b8a398c4ecc755758fb4660e166e715f190bfaa9398ca5aa90f69b4891b1ec4bd5683cb49792f83bedaef7)
(k 7 12 0x2323fe5a970c73dcf6fb12746cf73d8832ecd74050ee707ba4448c04f6bf1fe3fd764b9d639d2732d5e17e57a45eeab1ce46cf72bdf620c972acbf0e73fcbf809ee5a23e5797e7fa445f9fe838c9a41feeb46c6b906f72bdf62ec8db5d01739015fa643adfe7ba0e3dc7f8658f643d55eeeb0f74398e32d5f07418fb0a73dbfd7608b83a65ae1f54528a91a643dce73fcfa2fce7a29ee028d)))))))))
(br 142
(br 82
(br 114
(br 116
(br 140
(k 6 9 0x579d622e60a5e7f0b07592f174092268c246084095d5158248a0ccb8fbf44892632ca220453936c13e832e7e812444b8fe57b0626f7)
(k 7 12 0xb735c89bdc2dd063d536102ff3e87d26c790d7a199651af8b12043a903412167e944659368da68810ff3ed04d14ca5c3f9ae1d70b28622477759fc428774ba346bc8c23d161dd5e5d88d11e750a72e47a4689a8127e53936794bd05fe4dd4111a2727f91c4c89bf5eeab))
(br 122
(br 88
(k 6 8 0x2dcc13f47e96f231823fd134783b906ff5bad46b94e2351e11ac71369729de611f0b0f29b6084ba0cb929dfb0f)
(k 7 12 0x7e91b133dc31e263f5ef192323f4cb8789fa1ef321efd8987b2dc87a32cb7bd447e87b23e7eadccb7bd041fa23c52cc2a714ecb87a3487ad65e09731ca787bcc6b94efd3c88c906538613dbf453adc7eb2def3118e16eb59794126d0f1fa87936c710f98a9c43c977ea5ed73c89cad4af0ab47a9cc7139464fa4e48bc651e26d518fa5e2626cab036bfd36b50fe20c98a5dfa2ac634dc3c25cab7ec65eec1))
(br 104
(k 4 7 0x9ba1e8d44d82ff25a8c89f29cc725e1ef3)
(br 92
(k 7 10 0x31cc52f4344d2f162b723231c3c9629787bcc7f83ec4e5a4c4d7559491ae5592e2ac4bbccf331878a196f1f0f398c3c55cbc638609f5af138cbf498a328d93105198c65e64f47ecc497c6479a5c43d1979a6d8243d192628cbf59647c96cc43ec656ef7)
(k 7 10 0x8d14e7921e1e52f5b879c4d2f60bfc7988d6592f5b84dc3d82f70f79184bc4c539964b89760bdc898f3539e61efd08b8795398f0f7989688587bcc87b2dee89029cc7428a1a97313e9830f7986ba0ca703cbcd4f2f12e23cf3638c16bc4dfa25ec132ca894bb8931304faf312f6096e3d861204c179bf5ef19)))))
(br 104
(br 116
(br 127
(k 7 9 0xe72469b92311655cde969713f8c9ce0ef3755abc738ab39d5e1d446b9c5bc8c5bcdd2f3309729c334ee4bcdd5625e4632c41a3c41a0e20d373babc488e6a71395788329c32cde12978cbac6084791a73b04e629c83106e73f85b26c9593709136c14b8912b695997190990d74d95b9d5f27)
(k 6 9 0x49c8d96e4ad5ef10a14663e13e731fc9712f198b83fc6c2249b3fc9dcf091ce23e4e123197588ca848d0c59fb9d1642c37c9c4bd397595b93c64e75793f49c2bd098cbad2f07))
(br 120
(k 6 9 0x63bccb71d657a64739ae5b8a89fc8b6397413a8f9283ad1f252ec3c8b88ba4f258789887f49c63a6e4b0f4c8c710b49d8f0126e1ce7f26d2792c3de6cd18e4da161165392f0f31de62bd6f13)
(br 128
(k 6 10 0x1271aeab115638479fe4ee724e41d4d20e5b9aec1468af55857a5f331e697c9c49d321fc8d60847c9c7f79d2dce6b0c760a2a39e668dc4c4b9e63aca72bc8ba4e9765893aac7fa2e3ad2783c651ecd)
(k 7 12 0x878c54bb3412f0714e4dd0757b2d63092722dd961fc2dd312eabc6b9ce8b978971968b16e65abe260af93b2d9a39c57916a10751f47750c4d8241c5890f119a68aba1abd9acb30612ff18e31e1e49d3f7388b14287b1ca6a4a975893709792c3c26c7f3d92547b9d9af3))))
(br 99
(br 120
(br 121
(k 7 11 0x43c27e6f0b44c3c99a7ba2621ecd448793dc859fb133ecc47e854e5e93c3d13250fd97a2652dee3de6a0a77ecbc87ac487c4cf740c6425e7e262fd42cf244c589ed161168d2ddeeb91125b8892e87f4c8f717493a5e8f0f27ba64da3f49919a7bd350211e4c847d6cbb2f07f4cbde6b01)
(k 7 10 0x335130a5a06324bd370f0f79882ed124dc3e4a26af70fe2843f9367d3c89b263357bcbe029922e2325cac6161733f27ef54952f89825e893d937017badc809723d4b9406161ea50e32a7099328b13ec9428ae61e4fd2f02867e8f7a9d43d51f3b25e478793e93150a6626fd))
(br 115
(k 7 11 0x14266c245c919798c192bdc184512047d8c81e662409827d928cd5092f3dc9592e5112ef35cbf43dc93cbd325347ba656e24c9709322e5ea123d824bcf77e88f266a5859d2e4e7904ed2d1e60927116fd1fcf20a17ea2c9aa3c479fcbb2f44ca5bdde701)
(br 80
(br 126
(k 7 10 0x2273111347c047b84bcfe26f50adc4dea23e02810a7a5e2625e7bd6e03352168fa5e1d4a7bce27490933c87942897a570127695a9c4fdeb132c92f3dc7ac4d03191ee89899538a78c8205353aadc57a660323286526365d85110b2907d9885b1ae86f35c875262993cca9a7e3a94b4fd4f79bd6270f)
(k 7 10 0x136c110b8986b3342dc4e1e3054927b0f14e3785d4f98337848b13de32f30de4f89b29e1e44d1e17253c3c46a168cc4de646cf708f3690a4b52f135b85383ca6d730f136f725e24c8f9da2e3a88b25de71360bd44dd193790b4653e2168c9751e0914f92e4b51e5d5b841ce648e4e7babc8da2a91cbd321e6793dc48916af0d68f13649e921ef4b133239acbd8301))
(br 75
(k 7 9 0x2c47d0b13061eb922621f13988612044fcf3899f63242c319e71321e1de3e2cac572fd09b87853c3de61370f7e8a4a3cfd14e3ccfd4951f0f588b708b47bf423cb23ab0487bce26f524a7e85dcdde6838f33f6263cc40a3d9b01)
(k 7 10 0x1125cbcc798b1304459371913653cc4fa4a4f30f69b5cbf44d9fa14f31798b929c538be9b60bd460860ae4609ee58c65e611f1329c5391e408ae9771329cfb190c10f660cc61e3043e8ca818cae5fa12f7b94b89bf426ca723d0a29cb97e95111e53cc44794eb179c3dea8d)))))
(br 89
(br 123
(k 7 13 0x1090e73dba484bcc509564c41ce509f50b19979311cf25798e71572529cf6fd14f070f678842a6c7b73adc5393e3c45d3a4853f8f15bc5c789422bca74c919798a116250ba458c96120a12ad4f31157257e85acbcfd14278ba452e5e93bcc3fade0335)
(br 116
(k 6 9 0x8d9d6a71d6b70ded71079babcab10b13580bcd5e1013fc6dae27c8d9fe2ef107ecfd164ec93bcd5ee7)
(br 102
(k 5 7 0x4961ef14048b892a032757bcc9390f53bf4285fa75a0307)
(br 88
(k 4 5 0xd72dc3ad4e6bc3c35e1ef1)
(k 7 11 0x14f0f2bc202af35d331b0ab5390f265ae0be2aca70f73bf427c55a9e1e4fc7f6b8af2630f73bcc849fab704dd6ea18388c94273c2439ca73cc3de629cd77a91741d1b1253f8508d69957c9e033d1e607f8d956a735dea35c8da9c7a97222daeab08b2be624fd498c81be7e8b2bd8a214735cb9c2dc8b5c90f2bd4ea17e85b96b1b3acaf26a4d5fa1ceaf4c8e73ac7f2ec9e032f)))))
(br 79
(br 139
(k 7 12 0x809eab71e65b9331095baec5bc6d4337101999d71919646cbb32de70f11b8091b7884c4ba2850a75996f511b98a3292bc61f2f0f1508eb43d1e21e890bb0bb0b9ba02a1315e62849765b34539254655b1e31b799193c4975bbdc56d0b2351610a6326a859ce360859f88325e12eb2b6f78c820c3fcde171b3dde2e9)
(br 154
(k 7 12 0xf1748f15bbdd0f21e236b77bd04789ea7b8ff3dd6e40596404f57e87ba84f174dc45b8ff3f4f14065e66898a4a80addee07740a5c4fd2e5d9eea11ae7bbc5d275092c6cb77bcec14f0f308d73de022e5e210680abc9729c87cdcd7202f7508614047b909202f79b8f729e1ea126e8085d7490f5cbc6b235c29d425b9e4cd23278ba492a32429373c5d280bdd02f3)
(k 6 9 0x8dc0484874996a10a157976b708ca04a174a5dfb1f0789428b1d2977eb5c4ba9a978af3ad962bd3325de62dca5a472f0cb29c978c98acd7e88325c9fc8c4bae279c245b8b78cbadd2ff)))
(br 64
(br 71
(k 6 10 0x80b9d1b19b0f12d27f193c5064fd567393d2c61e8b16a7895613930632b108b8c9e2e941a1eeb1ea9994910f859d7191e692982f558901668e73c49f8cb84c65d297)
(br 63
(k 6 9 0x35c8093f89880a4a6b7b99a8916e3dd82b91ea7b96e79b147b88915675a9e32156adbdc7ba36a7789012769f8a7adbddcee9)
(k 7 10 0x10af724a42982bb1015d8e93c53346d0f45b5c1d2eb2ecf77f839b9c46aac83278b127a92a32f787a9c5d9ee2ed423d50123280bdd6a405e24dd4e0bef72ed06b720250d4e4fd333dcfa494c144c79ac446596f75c89fc645899af31eecb0f78f9133ddfeb7508f7629192328b2accb42c42c8cb2e7e5f1d639d197bc7c9b8f74fd278cbfdd297)))
(k 7 11 0x97bdc83cfc41d0a609333dc7bcfdd28d20ec520243cc5798f13148c9ce4d5e2e918af37b9fc43de6608e93cd078c89fc1e1623218d0af33043da6e78ba57221e8d659071eecb3a58a970f53c50a43d013c5322668dc0497bd5822033346de605f79ccc78c6dd2d72027a8e955885a84c53d65a3d53313f74a0eeb8c9e23151b7388c98a4e935315eb3d0f18c90b12f197aac61e8f)))))))
(br 88
(br 114
(br 135
(br 126
(k 6 8 0xbf29cc10970e64ba743c9568598ae48fa4a1d49d23662d10972cd0a0e22ca5d1a15725a08ab18e8308d9564f42a9e62f5)
(k 7 10 0x3447594e59bd41ed1e25d562cc4ba3dae35c38acc9b7bc944d49b7b838a7475a342cdae991665f8759951e04f98a354e23cb329dae857ac6c11a9b0a4d0ce2ff868a182cd06169711e4dad411e9729ce2857ab046090b4b84bacc9b136b913a4bb46b22e53f1435c9a255a5cc1408a1a5c4693731305fef3))
(br 95
(k 7 9 0x7b84350a8d7ac6c13a42c6dea24a657b8f725ceb7fadc5b849eb2eb48d1a07325e6e8d848f70a5bdd57231ee2de960b75b93a5c0ea97388915b95f4a49baad1aeb7fba47b91f4ba46244a5a5c4ba46852464ad2e12e7998a75722969d1318d8b37ba14977a84592e751164b89726a347b92e25cab91a15d2fd)
(br 90
(k 6 9 0x4dbdc09eb77b8419433ace2b7305fe91c345b860bfc85b5c5797627f0b4b9d6b7478d716ef709779bfd36f5)
(br 85
(k 6 9 0x3ac68abcd721a7ebdc7a9a208d4bb44688f74dcc5e66088f50c53cc44bae41e48d98b45fa1768f10b47936971fa8508f759165793f23c9b1eea58919367e774ba35d2ff)
(k 7 10 0xe91ea3dc8b74a6c7e8b7265fed103aa1ab735dea3a5ee1a25cc7c7a97274bddfa11ae93049c982345fa16e830be9b749d41dda2997f94d4e4ff0ffa1b042e96e7f9a2f3262688a723c7b9c48f9ee23dfe757abf446879abe9b7b857cda3abddfa14e5335c3ad4e4d9ae8d1454d9ae757fba65a97)))))
(br 122
(br 99
(k 7 10 0x12587a3c2151aa71fa3dde227429d0a79a3453bf61e7b0a742885a15e22332513af30f38ca168509d5c94efd87acc4293a296932748587b043061e3061a7e96e08f87c94f32dc2e61efd4e8b908187bcc96ba453bf51a97)
(br 89
(k 6 10 0x2765e789d6b71e2d71d6276363ae167eafc3ad0d3f63e27eb78ba5c789363a6322fc42bc56e25d357ebdc6090a2ad1945cf70ab304b2464ca9713a4650b42b5e4a5c8157357ea154f0f)
(br 69
(k 7 9 0x8d9e63ac7b978a1a5d830f1354c9821369779bfc25e1e3c51b32c919d64bba57e2fccb3a4c11d2977f91b13f8cba45f9e24be32cb7bc348790f4fcc14787fbcc7f9d2b916a9a925859253fe328f4b89d3a4992148c9e23a9ec74a5d7f17)
(k 7 12 0x46d1a3c532b5097adcd7067468d75bafe364643c4f68d7ba141f56ac110a0d73191b3f74a5c8782dd2642d35ee1af1b2be463a474afca7196465d2f72ddd61ee252859fba52e43cab1564bc64479434bad58246c42c3c2fdee87cfc7b855a3e1ec1087a154e2848f5bbac10ba6a4b3f3ad6e10f5aa3d824648d4b53f74885cfc2e6170f79a5e2e81))))
(br 90
(br 134
(k 7 11 0xbf2dc5791e49d394b8970e28f8788f45c1c32d5e18c32cc73f196eb5f84b9372546dae1948b875b2e4ea109991850c6cf6775bbc4304cb1ed3a1ed4232c5f2bca6afd26143074b865afd1612e632327112e7889e8d18283a5e9b3bbdc48cee4bc75ce4579dd6e26c899f422cab4788b4d9c5822728312e3b9167124f238384eadcaf16e931d68f11eab15e7b9dc4693643caf38a2d96ff)
(k 5 9 0x1fe7ba0ea109723d0223c97329073cceb08f2dde675d245b89779a0f19508478f75bc65e317))
(br 102
(k 7 13 0x1562ae1eb31073f567191fe46d073ccf18b8f33f4839e6215faf720e26a857ea9d6610af316625612d4f554650afd63a843286f8c88d996a126c1c4750cb22ceb5088b4ba160f197b8919d6cb025d0a8b8cc1dfe14f1b137251eecb78c348c8918a775b2c4e633077f892c3cff79941564469422bd56551234b89a41c879fe2648f83a0ccbaa9d5fad1)
(br 126
(br 104
(k 6 7 0xc720e87a5c5586394f23177074695443d1e41c91c9d5e638ab20e939ff194b9072dc44c8391b1c246ffad8ff43c7789a5d1a75)
(k 7 10 0xeb192e4839ee5b92e95a6b2521e2e5563a57e2dd4278887ae44aeaaa13a47bc650226253972b712774afc2acbf7493150bdc5cc3e6a8512e29d253a42cce99aa84aa3a44ad41aa93574a84ea10eb9262a1142e901b662a75085093553cbd730f14210f339b57215536cfdd2f112e25d7229c6750c650ac7))
(k 7 10 0xbf2dc23d0a195274b89749e1f071962cd6e08598a3446cd61e2cc25cbf59adc45b2c9fa7293c1e32f7142558cb2dcea12757b2c4655e4bc1da241d0f196bf20e9745bfc2fcf735e362842735b32acd6e12775afcb73dd9649c9b2de4af1))))))
(br 76
(br 90
(br 114
(k 7 9 0xb77984b897879c5ef251fe1252dccba8d2def0d0eb484f32a290cbdfe0ff2710f48e4232e826121e47d6e92a5deec50d67b8d73dd0f2267fce5821e6ff2970f24af7a086bc3c5bbfcf321e7fa6e42f5)
(br 134
(br 95
(k 7 12 0x2725089796e6520ccb988a5c6d0f48e42f50eb0f65bcc64a17d1339e3628596f72967b9d643d1397931142eb65bfc8d87f91966758f74b91b3ae4f0125e2de2625c8b24e7b96e6d6587f42c2a92f31cd4b7448f71970f27e51dd72742c75adccaf1)
(k 7 13 0x8784ba6260c3e72ff022c6797b5e1e1ce93c8e0275859c9d1712797b9c4d52797b5c32adde26b13eae84d99c7f1fe9f4290732d2e2d68d9594065e4b0fe930e28d901978e4578ee2be362bc779796e650774065effa59314044c6b6a5a032f46cb773865a376d0ee46d66650710fe7b1964a1ee5e6b78bdc13f0f2bc5094b26ce2e7788710893f9ce879edee1c5210e738c1c23c83abce250b2dfecd))
(br 89
(k 7 10 0x1255fc24508e762857a852531612f320ea4907629350c193d264af713d4c61e4c5ee1ee5f8bf3de6a7192bc435c9092fa4b161e24abf85bd446d276b8e7478673ac974f90724e79578798b6d2e5e1e697d2d1b93abc9f7b86ba2e56def352ba9ac9d2f14993c6d7f01)
(br 79
(k 7 12 0x8387ba37313ade29183ddff3148ceba5c04478975f879ade4221e7fa6ce2f50f3a49153acf721e7f9ef31b6887bc48abcd073feaa41d15256176b7908f34be6aff3dc4d61ef19e83dd6f171363fd6f217a88abcc8b97e7bc6c4ae468a9d72f41e02a11071429889bcbd0790c55fe2fc87c85ea41deec5)
(br 139
(k 7 11 0x19a5f9ee44c94879d67b89721e8f12e87976ff3de7aa11077f94979b14759212fd2e3acf73ce823dde2142853ce1ef51ee2667bbcd2e1772f0bb5bd0c9797f1b8a825d6ebb83c049a89abc47bc95121ee988f33de7b3517f0b508971fc8f1e73317f1b262f78084b9af0f2fc5fc2dea3cc79a0f09090a14f387bd58a8b)
(k 6 11 0xf717eff2161aef33dcffb68739ae83bcc4da16ffaa86bbcc78bdcff9ea8422aff798a397ed78d8bf39c306663fe968db5cf79790b0ff5da6e0f011fe17e4b9af0fa1bd435e1e25deec5))))))
(br 114
(br 135
(k 7 10 0x32ca592f3f1fa38d34a19ea92bac2966325c793eb0425dfa8a9d6d104f9c5966887d60890bd51aaf075c94fd3cd0e3cc8b3adee3049094960bd43f52ec529249c9779b44f2b307bb0525449414842252ec17a8eb23c339ee9f35c65a5d8a2972f24689bf44bbcda2ab)
(k 7 10 0x3fc7bacc7a9fe7e8fd7babc7a8c5344e97e87913e2ed4b68ba5fe7badc7f9ea1d63dcbb4fb1425ebb7fb456e3d55e8d068915629d29f1d3418b8fd6b8f53a50d1233f93ec57b829e829088960bd4196a21dc5d9d737908f73ce82c52429e89735e461e4d73166ed11233acfe4dd7648452cbf414b862aec2885b08da597cea48c9fcdcca9768ba5feab))
(br 98
(br 89
(k 7 9 0x23c47dfa839ee1eeeb87a5c1fa978787ec3c25dd2a0a7deeab02fa5e74cfc52e1f497e85b828d2e5f0d7bb9c25e8e5b8eb46c19e5f0f7a84ba1e93d744ba3687a4f497e89122c48a420cb0d3a502851164250f75a5deebf)
(br 79
(k 7 10 0x1ee41c455e683c3d768d1d27b9071fb0f5da5c7b8f74b88b89738c3c7a93f425ff375da8442484d062e13733aec0cf3f425d2977f8f53f48bc54ff878ff3a43a4a3230e9494ee38a5deeab21e3f51619c8b7b87a93f749fb0b22d2ebf)
(k 7 12 0x17e739d6b712e758e77baac3dd6e0979f9d612f417bba439de715558758ce5d92f155087baac4292e55976650eb5f8e65d8ff2fcf74ba861a8112f35dea35dee7e87eb5d763d4f3066a727fa0a1e5fbdc7bc347b8f797c85568b0fd4b9ae1aefd08f5d88a9d2e73f81dec61de7ee94bbfd56177230e97f9fa970977fb9d6ed1)))
(br 102
(br 104
(k 7 10 0x10f3a4e73cc4d61e25f55559ce5080eeeb559d43ad5691cd5d239c93aaa2bd96ab26a8590b15f272aa862aff1fe08a31caaa72be464c44185553d5455c961efd11b73853cd62e0da2aa9c91abe4e27ec77e893abe1626275d5475931a08f621b233ad3153cd45783fbad235393114e47bad2355c961ef1)
(br 80
(k 7 12 0x1e2869372fdd23c6623dc4593eff919b43c5e6972623cc46bfe7a41cff20e42c9ba7b357fa7c15f3579b1c6b1513e63a7a869377f8bf7494e3a50d1e22fdff5b4488b1fa4ddfe4f5ee9f15e3f65ec7918bf10790a2c9089abfe7a3fd073f6929f039cdb497e8af79b1e2a551fe2fcff8b8a724e85afe1a0ce4bbf41b5faa763884a167ecac558f742cfd5fba4839faa712325e6a859497ebfd3e85)
(k 7 11 0x1e692827c53b1e1f2578a2418ea71fe38a5e1e3dcff558f73fd7e2bca720eff7381967f7b9ceab2bc978fe57a6aa715e0966d2144f9554e8978c3418e8910d42d12f12fd5e39c75bc43ad7e78a7c468f778b1d4e1d6f11fe739ee39cf7788f73ae2e810e745cf75fa2c8b8977f84866aff759357ba7d56e9)))
(br 78
(br 122
(k 7 13 0x25c4baac8bafc6b97e5794e5b8a727eb78bbc46b9233ad7e8b075a9e1e484a0ce556504485d6855f8ab1eeb72fd2e17f1b43c850f746d0f17e6229e464b92f7592f11b298ab2a95b2ac96f744cd5e29f1ee0fd8fa5cf755898a42790c131a5e1e0cb31484859fb414057e29c5bc5c8d91b5bbdc5bb5de2b3)
(br 134
(k 7 12 0x8db5cc749c8fbac1a28d2e8d6ff10e0d75506b94eab97cd5fe12fa592f313049aa35ef0f08b25ceb7f89acc5ee49c46a4f4b80afc55686554655b85565e92c064e3451ae71472dd2f9291b4bcb716e75091b9cd73dcfe5464e2fd6f25a589f29c5fa16b309f44add0a2dc6b96e6b15e1a32322e93bad4e87196539710b733da512296adc945793f1b59bdc4bd0f50ca744afe6af1)
(k 6 9 0xbf0f75facc4bb1c3898e1e2793dcbf1275f89aafde27159c944bcf717f27598e763c047fa4e18f27226979187310e89a5e1e032a9e630f08744d4e59b5de2d1)))
(br 122
(k 7 10 0x42cfd1ee16e7eb71fa4dd6ebb12343d014dd3e59abc484ce21ef39fa360da809359ba7d5e27cd70ee7b90eaf2fd168d14e5b85b99d7e2dc89afca7408bf4590f5989093643e6a0cf1b8591b5bcdc4adfa2fcf75ba9d3e8503eaccf22cd2e29c59bdd562dc6ba2c53acd42c1)
(k 7 10 0x6d538f70da4ad2ebfa4a147487bcd48d9eeb70bf9ac3e924bcf743d4eb3032cd55552436ba43c8a7979ee48e2648dd28550b1c0f2a78782694ec725e4641c10ebb31d6e2ecc753c8caa1272ec977faac3a646b73a88b31c2dca791aec74a5ccad1)))))))
(br 70
(br 96
(br 114
(k 7 10 0x10d3cc448faf710d7f90d7b88cbf4869a2ff0ff3098ee921a8cbdd6e9b1fa7f9ee3dd1243cfd1123ebde32196f7868ff1fa32def1974abc1dd0d7f87fcc50d7b8a58af03d1367e9744bfc52cee1fc9ba5d12f7748485130891367ee94bbfda2ab)
(k 6 10 0x4bdfe7baac7494926274aab355085261f155c8ab10f5c9235b9415084bbfd573511321c63ba54212eff559d5a2fd17239e022243dd2eb91f62e3ac43d1338bfc44871055cbdff4b3bbde1ab5))
(br 126
(br 104
(k 7 9 0x2ac87a0ea70713fd2e6b90f20f273c41650735e269753a74638748a766d54da176b7176ff176d714f0f3d88798ea719a89aee0ea1039cc61e31e4621e8727e1e46787c4d2e31c9721e6b92363a1c35e262ed0ea71ae4baaccab9)
(br 114
(k 3 5 0x4899417e9729ce2f5)
(br 99
(k 7 12 0x7b9d224683bdcaab348390736ba506262f7334e919a74c1c19caf669d315a4843d5f150ea2ee770722a22a48e6a65989d222a66abcb7aa8a0cfdea6d89848d0f9799c454852ed0307042b3662246cdaa955749ea6d53a844ea2a09e48d4e8512ef50ca5550a25deb51409071b4f54541aca736a154211321e2a1e66b31226e922687bd5e2b9)
(k 6 9 0x19cb70bb25d6f1f0853d6622ae464bbfc50972d710229cd73dc9738891bde020e9aa8e97a9b54208787cc4399772316e6bc5435ce240a5d7335))))
(br 116
(br 98
(k 7 11 0x3fc9fb452eb702de16ff41d4b4ba36244b97ba7c838ff41c849ef194f8f71d6ff2127bc643adfebf72abc2be1645e121ca68bac4dc8972abc90a5a9f92d2d7214f86120428cc4b5a6f217294b0f333247090cd90937849234ddcb3f68a5dfe09f9fca6a5d03170e219d024fe2e1ff6b4be429f2821852f98a6e2bc909029789b95eeab)
(k 7 11 0x17f0d0675fa7c45e1aeb05fcfceb8693ef708acdd7e8b07fcfd154f8893ae1aaf08329c2965b57c4d128ab1c8a93f4b8bf1fe973dd163c5151fe7ba5d3e22aa1226f163ae45f93e688f720ec718f155382fca78b8f714eeb4f98e8508b31caf9f8f731e47350af2fd1623675c5d074f8a4a6f0763c5542cd))
(br 121
(br 114
(k 6 8 0xa24bc3c4c61ef510f3fc9755b444b8a5c3e63190f74b9172dc8785d89a5deab50bb5587fcbd3e112875796e2ac894c5eec5)
(br 104
(k 3 4 0x1ce25dfeab20ec5)
(br 99
(k 5 7 0x29b1550b345b94e05d29d030f5c88522a871218a97542f5)
(k 7 11 0x8f13744a743388f5d88922ac53f87f7baac455eaa727e8793a6685f2025353f7aa3c890beb91ee7d5aa5c3dd722e53a26a7fae55621d420f5388fab50f743cff4bae441cf557a86428b0971165791543c87c8576a11764852e25d2187ae5ea10225ce225d1590bd50129a3dcd71ee9741ce21769741cbab95a88ac3c43e2a83cf48acbcf76288920e9aa2aa11178ab159a9f))))
(br 131
(k 7 9 0x10a3ac848721eeb232f71155084fa845d9d6a78b98e68b3457842bdd3e3ae2e0af87bace73de1a27cb768b1462a02314b93dd014f8eb176809d697176809d69f8b86b04fa689b102c5428a993e4dca44b93f0f38bde1ab5)
(br 101
(br 123
(k 6 10 0xa6ad4c5087a14977ac5c3c4f521453d348b4e8409234d43d8a2141f4ff40d344b9c56b0d1ea8c8910af879c61a1c47d12ef509738c356a2dcaf2ac2acaf87d358ae5)
(k 7 11 0x4342e96a3459b0f1d61c47292eb52e57e3ac439335fa5e2e0ce2e53e45d2e53974a592e1ca9745d6a0714ba7d72bf87bd41fe367591b3ad6e3355e3464e13e5fa5c9797f2717f1b8bc0487a4e49d5613e9d5b8908a13161a68d3475a1f170a734433a7e1e22a9f57aacba13e285170f2bc2850a9396aeb5f8a124229dd693a2f013459aff))
(br 91
(br 166
(k 7 11 0x434a108509eb586bc41425fc6c5abc61af513a2eceb509a2434e53465e0972973162b942843a9c481919cf0d90845d0272a5c315caeb5fbfc45deb010ff5a8f52d4c58b88923eb91ea86ad4c54f98e0715ac3498a1a9fb15caf7)
(br 141
(k 7 10 0xf10f186bdc8b9ca63bd46388acdcf74f9014b480cdc7bafc2853a2d50d3d53ef18b8e5439746281cdd69f5a8f113a5dc5c278e65da7dea16a5fbd4f7729c47b862a7cb512945d02bf07ba7e465fa85ea27c408eb1ed425ac35e285)
(k 7 9 0x12745e1af10c72fe168bbd4738d19384e96a974c5158bc044a5173c8eb5fbfc389174e889b1ceb7a9213c43c4be53cfc29c4a53e71a5cc5ee2d4a12628a9d69f16ae5345fe1158ba047b9d69f346032f)))
(k 7 12 0x5a89f2857e14ee516a5d94e9f142c787bd435caf275ea3d50d5abc46b89f5f8d745d6b011421ce3ad425ac35ee262f721cb5284b97884f9029d03cc5c9ba2ebf35cf74fad47b94e63ae405d21e1f17539ae29c9f7b90f6392114f0d117175fa85ea85))))))))
(br 64
(br 90
(br 79
(k 7 13 0x2847b9c45f9eec522e3c61e42c8ba1e8abd5018d892c5dd68f216484f7388bb3dd8b0710f3dd6683825dae83c047d284b9859013f8a1c84ff0bb9ec5cd725c35acd07116279fef7388669af1541d8af306b20ec55790b2fd2e202790cebf8d8839adee20ef307162942ff10750c05762032f1ee1ace280a8439afdd6b7)
(br 75
(br 121
(k 6 11 0xa1c3d0120e7f94387ae49395e8790f3fe7a43cff5c865b04ab1fcff7a8ff809744fe2e3fd0f72c4c47c7d2862e22c3faad6615b3ec945cc65caf72aa1c67a92847c5c93ace02cd)
(br 131
(k 5 7 0xb73150b22f0144c4364e435018598acd08c96f294ee1af7)
(k 7 11 0x10f8bbd48b97e8991787bc493a2f0121a4362650c879fe8bc4dea4f4f54348bc64558f7257bb047fa263fd33203274fc4064eeb5f87b0837fd35ee0eb7fafc62a1a92bddca3fcf54051324af724a3d50114192bde7695880c9e16bf8badc80a3e3943c44ebae4f0d5f855bd41fcab86bc61e27e8793f5fbd5018b83ec9c7711989b94adc5c729193162e86d35eecb)))
(br 78
(k 7 11 0xc5202b310d59b0421b3f38912cb0c52cde660b9c4fcf745890a0e3c67e8b0be3d5013facde61e6f51ea7bacd82d70405eeb3799071d6f71eee565abc9ba4e465277b849def3f8bafc3ae4e1fc7b3183e96c5097e931122257e7f8b84fdea7bb2c7f9ee75afc75b15cab7)
(br 80
(k 7 10 0x59b5cbf089c35e245dea45e028f08ba2cb36b95e1d7170eb41c348bc051f0711675823e4e7bc34809ef175f8f741c75a0f0d57b2c59837a2dae27ed741c46d0f4fd165dc5d1e2cd5ef30bf8d92f404ff5d86b5783fd9680afdd610a7b7b8bf46c3fd06bb3dc979fe47bae2eb7)
(k 6 10 0x14749c3068e1970d4064e3d519404cb1eac18bbfc4fd1640576d724a62a1a80b9c92901939ce839273c4eb52c4f3dce55b8b31f47ba258293)))))
(br 78
(br 114
(k 7 10 0x7a9facb1ea6598ab7097798a0a5d9609b798511fd9697196eb53c3c628ff43cd7688f51fe8792ed1315e614e3152f0f0c5a0bdd96ab10d3dca0bd5963fc86bad6ebf075afdea25cbf12e44aadee3acf75b87ba5de62ac55c8c43e267ba5dfb19)
(br 122
(br 158
(k 6 9 0xf12848bafc50d355f92355b2c4b81c49b1fd2f0f9fbcc3dc79cfceb46c9ba47395090d44de2b7097878164714bc3c9abdd56c1)
(k 7 11 0x1193c45ba842cde67e9e45b98f131fa31d42305062cd0d4b8978b91932c59bf556f72725b90d45d96bf1662bd062bc798b37ea9d4229cf735d1778829d6660c3caf3ac5998265bdd563ad7e4b17e919823f487956c1a5829e1e7baac7ea84bf42865abc878fd7baac598c77996ea12fe723dc4e5eeb73f5e353))
(br 98
(k 6 8 0x25ea699646d397ba0ea1139535ee3de0e24eff156f765c6425c4baada21e6b7093d25cf2f0e725caba4bdd66fd)
(br 126
(k 7 10 0x4650123239c978087521542c707915349e4b1924f0126a42a865e10b1912e55c947392e1fe4f017bacc3c94235d5624b134b8a114e6baac2273f6bbc49615e599aef10af89a5ea612e60a0e872aa9a8ab92cbe4ed1)
(br 134
(br 120
(k 6 9 0xb306f38942a70af2ac972464b8635fa9e1e12e29dd6bf2be4e29c7b1272bf3f53a5deecb0f6538ea22ea74284bc4c49eb6f71362dcbc44afe4ab7)
(k 7 11 0x44c870ff65aac8389714e7baad9626af760c3c3ad01659394956ebf0809d56ee70bf5b8ab60893afc5fade0241c5f956cb26ac12ddef5508a24e7fc8d96127578eb25d7ecb080afce793adcea16e93bdc7594e838975bbfd0aa110a15727978cb5f85fadc5fb2d07758851d50717e4b95641d42cb0854b833b2c38a9d3555b05ef19))
(k 5 10 0x10732e12859e86396685aaa840af25e1ecb78b4501196345564047b83dcfef387bc56725))))))
(br 98
(br 80
(k 6 10 0x12f22f4d1730708522c87aee2ef30cb878851d657b2c93a43077f825ceb42adc4b9d6cb19687c1def0d10a3dc9bbac75abc8b9ee975b8af79bd49199a17657cbca4b345b95e4bc4da2fd)
(br 85
(k 7 11 0x2ec969ca977f89ba266125deee915e43cf74bb2c0bb0f3dcfe3dc8cb955e22eff5dbcc879fe10f72a5dee033cb45067ee52d7214bbfc3945053733bfd2ef7749e604fe32f73fc50ea30f72a5c459763a52e2cc977ba7dfab9)
(k 7 11 0x1eeb73a475a330723e839ce3361e22deefd1074b8f33f4f7738bb0e9328ff3f4e53de32975b839d0a5bacc5b8ff1eccb1fe8cadd2ee55ca6c3fc66bf47e90b52c96aedfe2ee0ee93dd2e16ef75fa7c7fa0e4f8b73a47bb2c65872dc48774c652e1d6ff21e227194b9cefd1cef31fe21f1f7e8e779a3c226fd3dc7b9137ec652eb71d63dce94bb2d22af)))
(br 102
(br 80
(k 7 12 0x176579a2639672717e49d5f0b19619c8f6387b19d66fd15e4b93d798799b46390b579eeb37487fb2cf33f4e948c659e615f5b74a247e9d2b32acd426d0b8389ccf49393749405e626c34537838bf2be032717f0b749551ce55d2501149578aac4d494058e525a2657ec5427d96749373f57621e7ed2485cdd662fc3f5febbad8525fab320e525fabb978f719c7b13e7bc8c3a5eeb33ad5685)
(k 6 8 0x9b22e45dd22163dd36e912e26deecb86880a2a7ea3da2ab1ee788f33f5a21eeab1eef11ee85afdd211e972ac74afe02b3))
(br 114
(br 92
(k 7 11 0x29c9f2363f4cb4f831e3ea18a721d0ac14dc3c748cb2dd3ebf2462869b8791f35e323f5212fc3dd96505e63dcbf1fd6f1f35c426464b642136ff42e82e9368e93dc3de32f321e3a65a3de32fd3ea5c879437f9ee43cf765825e1e7ba6de642c5d92eff3ddd2297433a4a1c3cf735dfaab)
(k 6 10 0x122af08ca44a59b47987a9c428f53451925a8c9f55e46432ce22be79a2ef78ca154e9709b29d193dc4d91ef52c87f89b7ba15d23ccff6890b1437a9d32d46512ab))
(br 122
(br 92
(k 6 7 0x63a6cbf2ac486465f9171fa79ace1e47c2ddeeb38ca5c5f85bc547996e978b8b73dc4654f0f5993f25d191fa4dc3d8ea1)
(k 7 10 0xc729c3ae3285abc2168c9755ef3166096a763bf41ac893ad5e45c89cfc578f324e7e45def3d4badc6b92e4f91b5f96e2fd2325c5bbace218eb7236bf898971d679c647b96663bf43ddd6b753a144d883538749ee30adc8c89b22f19538f70b30f46566854b899bfc13638cf52e1c51953c3c659664dbdd56c1))
(k 7 10 0x2932f3dce91d28984b53b1ca4a3229d494665e14f197b86b9ee71524a71497ba7dd2b320e4be321566bcbc97a6a8787874a5c2ae7f0f73897c3c43d194b9197394247c7f55cfdee1eee7296a8916970e748d0f33a858eb9)))))))
(br 78
(br 114
(k 7 12 0x977ecc52105fcc5fa3cd250106b2f725e62fd59bd479a4298ae43f4b7598fd3e9729105996ef74852e3fc98bdd6a262cb2dc5bbd44b9d6ff059bdcd725e62fd5f9c4262f32bc31de635dfab387889bf52e25cd732c4bbcd56d1)
(br 104
(k 6 9 0x3fc92bc5071fe25ca11d7193c55ecb20e25c93bc5961015792e7fb2d5621ef359b340d7a59e61e4b9271969710e4ba4ef15788709b1c61e7fa5c8792ed71ae4bc9d56fd)
(br 89
(k 7 10 0x7bae5250b716a739c44e51b1c56ea17bc3479941929422857212f0f12ef760bd48b92e49d7e738939c4cd838668b5939bc8d9ee939747bcd5e625cbf5b88f39c73a961fe4f2f16e3fbdd830116e35dea50a022ac52d2780b9c4d60235c8dadcc72be92a1978b8cfc7a927808e225c4ba4c8fadd43490e21e60223f4940543357b87acc492a4485a36a1125a49c414b91cd5ee4ad3593c057efd)
(k 6 12 0x78a421ef0725e1a04bbfce7479af0160ad4305ae5fae41d68f2c8fa3c4ab16e7eafce232cb741c43d965bbc5729f0e75b847a4efd12f0c1a5a464bc4dfa25d377a8c125e02b750842cb750b0572c7))))
(br 90
(br 114
(k 5 7 0x791c66212e7d2e582ff182f313e4b9965b892a5d82f7)
(br 79
(k 6 10 0x86bc4f710d495e210b8b9af1b809fe8f1d66690b40642252717bc1c6287180880cbc1769b4d6a72110af75092f1ae83c8462936f75cbcc404c23ac97388419b42eea65f9ee970e280bad42b7)
(k 7 10 0x930717ba6c3de0e3dd96971ee2157e484f7838bb2bceb5ba8478a027b9fe232ff1c4c14b87d3dcf109760c04c52e6422028f0d739cf71ef074d9073fd2e7186a2c12e4dc1c4652549b05ee26c97285e612ef323c83907479c40fef74d92e1ce792fd1f2515e2bd2641ce7478f74bb0602b3)))
(br 80
(br 98
(k 6 9 0x7fc8d4b2fdd6b741c7e842bdc3de72af1e67faed12484f7838ff3dd073f4cb4ba7c15f2f15e4bc4dfad1)
(k 7 13 0xaadc4aa9b45fd24aacd4388e72fcb79593f2fcf7ae88d9ef319a8878b78d9eebfa4acc26b2f3dd13989d2a4b1c2ec977488faecaf5b82256eaf1fa3dd6e970bb3ad0fb182fd6e973ac74aee7e2fc9797eb78d91b3f4b77ba153e45c609faf72e56621485bcc4dba42e51385b04fd112598da40513609134b9e244ce9226c19badd8ef5))
(br 92
(k 5 8 0x1e29b27c2ace75993ec50f731e1e09b3c9970f2fd3e3cc60bfc3a52260bdd56e5)
(br 96
(k 6 9 0x1ee2170f42bd4296f53a61642cfd11685bce1e7bb942326892d465129772abc232ff4796621eb323c1fe8f68a447b88f286977fa25caab)
(br 98
(k 7 11 0x22c959fe74a7c20e5bbde1a74acc1e70f5995e21ef31e665bdc74bfd56e511e2ec74a5d3e3a5674113e5784bacc5fa7d6e838b31fe8397e9f1ee7faadd32116e16eff41dd23fcf3879ce0977fba4f355b4472897688689ca7badcbf4f87397f0d1fad10fd899ee12efd5fb955e0cd3de0e3ddfa748a5bf483ba4f75ba5c24b5d16f497e9d2435eee716e1232de7f5d16f490719196ee57eafd6691)
(k 6 8 0xe93f440483ba4f31eefd4b880bf57eb311e3a53e32e1a3f4435eee95987989fa5dfb0f39c47bfda2ab))))))))))))
(br 148
(br 82
(br 139
(br 122
(k 7 12 0x284b53ecf197850c5472a5c9fbc5d2504fb3c5ee4cc4a96222c859f69774cfd1b3dcfb4d0a148c428fe62952fb9f83f98a1fc9f54bee373d07dbcc3591b58adccbb0858bcc2471b589eeb732e9a16e639ac6594e790fb7997672ac48d996f7428f70eb5389f7ba144f858b967e99a5c13e4ba7efb40943150f7102348f31b4fbc5d28d16218e53d1e216b14b925e61766b3dc4bac56e25d972d)
(br 138
(k 6 9 0xf30f3266929288d49582fb13e43de62143ec95e32f1fe3150f79b343ae0e23645a3412ef35b88318a8d1f53f0b7881cb3f3fa9c0fe7d2367e9716329a3675a7df6e9)
(k 7 14 0x1e761968999eb143dc87a6ef39eb34939073dd9a3ec7dbde4ae90a93e92544c27e6ae962829e1e4d53e43d1ea120e13e4bbcd1b12f2542887a9d3247b4447b144de6ae966bc44f5724f48d6884a897a558249dd2fb25a3a4c12dcfa3a44fdd35db1bde32e5)))
(br 127
(br 114
(k 6 10 0x16e12e7d60ae489b443ec8d60a542e4d179c2425b13798f75bbd408d4bcfe16e90f53a61612ef5968e91d29510b4bae646047d2d2b9ea541ee7a98ae61efd)
(k 7 12 0x9533491a1e19620cab7bd8e32fd0cb3f632f505bcb5ea2e5fa3d47badc9691a3c94266b2c4a9721ee9ec3d42fd0cd3ae32e94fcd4748f33a59a7a80e985a5e7f231ae1dd5e2dc97a58d72bc7aa5e7f1914e11e3da55af0f7ecac9e89749dd232c65bdc3dd3f4fa56eb10f7990f65c259a20e285193ea543ec4c4c87322caf65b362ad1))
(br 133
(br 99
(k 7 9 0x11550cb419b318ac3c87a5e4bd0f72c644b48d6088ca543044fb452af372bec4acf3898993459af123646c4acfc509e32f4785094978cbc78a5ab15bbd41e64a162fb3c5ea5088fd5d2f1ca5bac5722c496a5ca4a347d9eaa110f50a645088fbece691b052afd)
(k 7 12 0xc13cd2a3cd9a256957e87e8fd60a55ca970e57a9fa2d5324d47ecac254e947b946688f3052b0f4b8c10cd879ca999b8991323cdd2b31e2d10c17e9a211efb74b964eaf25a7e8a91d29f9f874c543a516335d69f0fb749e2af68c1c979d23d4b95487abac93a7ef159857bc5a234519162f504bcfceb49d1a49dfae972adc6092b798c17288dc54e574872c6dea22c9712b5265e2648f4ac3dfad7))
(br 135
(k 7 10 0x1355093568b3468b1431cc526e92b459af10af25d5215f0729d6644c3051a95142cd63c544f48d688b94c62a23460cb43d89f4f50a4f582214c1379f632e50f71724aa5d5232ca714e25e7a8ca544f5312c52e53ae5ca13ef7236a5a9d660b11e662a7494a108b6088d3dae459896d25f65886b3ed8253d2d50a558efd)
(k 7 10 0x2371f0c72bdcb270c712b3f6b860a54e993c54345e272850b1deb130cd19b25788f10fb57acc2dd424be3244de27db1e2b0718e839ee14262c9d5e1ef37093cf48d63bec315a32d9fc2431e362929524f1f27e8db5c254b993a2a49c8513e9515e47ac636c77d9274bc6bc6de21ca59ce557c9c2bdcaf709f25d2a152af588837bc7c5389f6b9ee524a4a84f163cbe32fd)))))
(br 70
(br 126
(br 114
(k 6 9 0x46425d23488bf98c34439ee5fbd49510b7491b42dea31c96a1e12e9591bfe1ab10af2de323dcb18685b8fb57c2dd210b9dabd2ac1)
(br 134
(k 7 12 0xbf0c7b1a7c63cac93a9660b5c658f57b9150b2858d77acc57e4a88b2bcf72ec7b94f0f16e7497e7b944459ee1964aafca7879767b508e91769560841eca752468c87187a148390784a54958b725d76f558bfc438915f92a106bb3a4bf07b84a543d88aabc917497e424849ed2b631094292a7112387a1d4216e7f87191a6a750e21ff092450643d4e8520e25d0784a5562e7)
(br 99
(k 7 11 0x8a9f458ba443d0936935608e9334878aa843d9823a87346d1515f2395a1e1ed769511b9584bac4955d9352561eb9098b9c588c14abee362e4953d62a093a5582af22a255832f8c84ad24284b99acf51922a2e66b3187bcc10f49509454a8b1285ea35c7993efb48c45662a4c3d730b)
(br 84
(k 7 14 0x10b2173f2571519a4fcfb1910e10f455ff4929c8795ecb0b7a4c2d7e0cf3f21dee10619d4e41d971566a846584fe8b19588879e6cd50a547b88517f1548887a36456c685cac5f9ef3f508d72dc871164d63616f0b9fafcf798ae48f85bc7cd78592304bcacd79fc65fef5)
(k 7 10 0x15eff29c5d982d70732ecf615ea18a90f2ecaf9185dac4a2abcb960b9c32cb15ca5c4a8a48bb53885b35094a87ba0c5da54a77a9b5421cc6ba1f152ec8fa1e3fc98a7b0f38a5d723a4f512e9521e8592a7a8ff43e4635e2aa1296399768a8bf454f5196954bae6569f)))))
(br 122
(br 121
(k 7 10 0x13f21689a5c1b4a725e6a1f7150fea727e9740c5c2062a5492ed71174fc1be2aa1969158c8af53c22aaf5095258cfdf6c71099f9178a89fc7c65c5d2eb72621f6bb9f8998fb9fc5ca5a2e3ee7f214b897a26e51f7210ab25ca166c5e2aff)
(br 127
(k 6 9 0x1f73f0a1909cb150b12fdca2c55e5d8e57badc66915579317bb2c9995e2973f4c46b9cb237b886a432b09fac61ad727e077432adee9f062c869648d4b7b8fb0e24b52358c345a9630b9fb952ee9)
(br 139
(br 91
(k 6 10 0x1725f9969f2162fd96e512b50b1c2fd5272bdc27cd73964678c6c54a562d46291e9714ea9728659acf712e5aba53eeb1239090e8984ba3d62bb)
(k 7 12 0x3dceb1e22d45d98eb10bb2a4b1a3875a7e6a990e55f94e1b515142eb4fa15f62fc5da9c5398a29d429f1ae5397e45425a9d3e9991c6c284b163a561574fc934bad44292d4fd2eb1729ae1f6c706d172977dbdc789351273110249c55f60ce4d4e6fb91c6c5087124c955a972eb4fba45fa5612eb514e3dc975faa5ca3ac49a5d3ecb))
(k 5 8 0x26446d3e72ba41d2974fafc2be563a475afd3e4bce92c5cab702572f36a84b15bb1c31e36d7))))
(br 114
(br 121
(k 6 10 0xa29fe9507faacaf2de2ac507d8faff43d2e608fb43e12d112e4fc3ea5d6a1f5823ee2ae90f743d2e43e2a2acb71ee7487d4aabd8319)
(k 7 12 0x868d18d9191630d3446b98e31d5e956089fc9c589563ad3e53c5dd2fb16e306320972acb14a94efb748e93045595253b2cb786bdc6898a8a8fb43e1a2421d6975fb14d11623dd434bce2968c5344b191862d357f0d5b847d5e9516ed10f74d8fa2ada23dc5ba6caf2c4e215e7d4ac35821a47d0717587d6097e09158bac2bcfac1968eb09b5bc9c50cb7a5a4e5267e9791c35d2ff))
(br 134
(br 127
(br 74
(k 7 11 0xf743c509622a4bb90cfc879431512e578af418af25d3e162976b8535f68f11e579ce91a6413cfa39d230979fbee12715dc1c29e1e7b8a18a891abe0e0ee834ac53c3c9f75b2c578af25d623dc971c4b15aba44b91711647abc83a5d762ec972aa83ad5aec1)
(k 7 10 0x58a3c4d9ee5f962b717e58b2c58921176812c56e6590f35d827d10f35d82304cb7b92f1af0725687b2d6271242418974cceb95845ccc60bddae27ea5c847b9d6714fba41967f1aeb712f5ba0ebb35875add7ec5))
(k 7 13 0x2bc51cd79fa6693ad42ec4a9d258a5c27d2a58c2c2ec915889fa7dd31943e0eeb023c38a7d6a6b21c4792e57ac47586bcfd2e63a1e284b1478c72ecaf4c884a5caf04f3e93f84aece295838972bc58b5c5d849ce65da12b16ba5582fb0b717c65afe8e4f8cb8789fba5cef7))
(br 102
(br 116
(k 6 10 0xc578a2a5f93557c2c237214f895314c75791553c1c4aa6a68825516314954b9d6ab29c4592eb512e83abe42ff)
(k 7 12 0x4860e242953142bd52458674fa8596ff0ff4a883dac4c61f353fd4227c21e9f409ff1762bcc09f12abb5082557721629a2ff8389913e4acc7aa8813fe2a13eab9a91541c7b4aa843fd42c514258956d179c240f332e6aa113ec50f346e6ad1878991a2f31a2cb858989f427cc7a2a84c514553b460ef1))
(br 98
(k 7 11 0x11b12e4f85da54d104ba5577217fc1c27b3f41d3e4dc5dcb498c3e2e1feab2dda2f3023d77178391741df641c838cb4ac5c0fb5d95f0790a7dfe39c9f45de7150af83889902ab2de2e42c4393121de665c3c90c1d3e2acb768bc47389aa369f8b822c974f95ef18589f34413e975cc85fe484578972bd3f2d8387dcacf304bbc4fb0677dc6e2e42c8b2bd1b83a7e2ae9)
(k 7 10 0x3fd76712dc45ce2f322ec11432ee4260ae425c7fa2de625e2e1fe1729783c853ee90f395a624858222690c1ccb107909214b9aef31e66bb05722043fe0e0de7fc1ce779c843ee1e22e7fa5ce7799aec14a8799af070f3578f335d829511b8b9213c6162dd2183a7dd315)))))))
(br 58
(br 126
(br 74
(br 96
(k 6 8 0x95b9dd28cac48792b73850c3ce712631eb2fba4839a46e739632af1073dcc77d8c750883d3d0f3cd234b8934d487c8dceb3)
(br 80
(k 6 10 0x2fc8698f0702edfe8f48a1235cf731dea6d1525d9ec399ee1cc7157838a1c9363acc8ca3e4261e23c7b7384365a6f4d61610c5b1eccb9188f1edfe97)
(k 7 11 0x1ce8f2f8c523d2e41c974883fce596a5ce2af0969c52e0e72f92e810e73de1a9166aac93a0e1c52e20443e46917399ab30ab2fc41d197fa5ce225d0712c0f6e72fec21ee332308ca0e97388bf232973dbfd22a924643d0b2a7072a695a7f233d49fa1683ba6821ecb323e973a47386d1fe979f89718e5332c7b9189783c365a097a3b9c38c8c25e969588b2bc3d91e979fbfe32b1)))
(br 80
(k 7 13 0x12ea9434c70f7548f78698e830e73fd0f339ee3a4f74f90f26af759847d1b749ef6d514f563884a5cf727c4d5ceb31f673a46c7a192f1eaf75488792e3ddfe9f27e8d9eea91ea37a465bacd7e8517e21c91afd5243cbb2bc5792e8727e98afe1ac5)
(br 84
(k 7 14 0x12321ee51ca1ca872c4f77da465f9e23ec943dce21cb31131729c4a2968e748c6697f3132c342cd0e58898a0dee5f8b37285f9072324c19596ff66c647b87b9632d4652e1ee58bfd5635cf77d8d74fc72bfd7e2fde2f50af55887aac93a1e52d0f38a5cf112691b9d0e43c579feab2468788ca1e677fa5cb1a5605133d8e7ee76691b12c38c8c8795e216671ec714bbfd7ec5)
(k 7 11 0x2fccb55c34b30e725cbf17e4bb955e334972fd3e07157bec72a5c5792e9396ebf2322fe1a87b9d66c5216879195787fba556c10f54359a17f0d1564bb9425cf225d7eb362a6474a4a7a87aa5d8e3fcb293f7ac652d86896c34216977f97ee91565f88fc2c96a16ff4bbd5cab1))))
(br 102
(br 116
(k 6 9 0x3fc8397eb321623c957597e738bb0ef3f13f3ba5c4a8436aa993bbadfe45c48c35eeab0839ff2121683bc5163dd6642cf70de91c1c90bfd3eb5)
(k 7 13 0x22a62b9cbf2d5ff0d3c47f95e7b8af3ad7e78bd478854afdeb1b10d465d67391910b4655e21a9754a54176972be1ac515210b194b9ced17f919344c578c1c465ee345e20a94b8a95fc5dea2a4c54647bbd47592258c34435521fcaf55b45fecb0d1628559ce87a562a156d1315e21feb12a4578c57faadeaf3))
(br 134
(br 90
(k 7 12 0x25c8f5bc1cbf21e2ce4e2fcb19284f89f2111e4b95eb183bec42ca931441a849fa4e710973889744d42b79083952e75adc57942cb5f9274fc4fceb9ca5eb708f26eb64e44d9533f4184baa49f95e770bb25a2ce3070ee45b2d62ff0e2284b397a0e1424dd1c75a7ce55b843ce2970ee3d9d6ff65bdc758eb25d663ad3e246712c51604f9852e7d07d4b9c472916b1285fe09b4bac4759664fa85eee9)
(br 98
(k 6 8 0x50c1c5b97ef50af15e874841ed2e5790950a560efb0bb559425f897a847592ebf5b8bb14321047a857612e7157a560e2bc57c3d96ff)
(br 74
(k 7 11 0x73a4212eff48c1c3fd22cb1321ee7fa5c25deee7748eb65854c645495e7f8ca37bec5db9c389d23d8a91c5fe9783ac43fd0b5784cc2ca915e3fd2e1d67fdd52271838eb3dd9631c7aa5c7fcb44bbddd2a1)
(k 7 10 0x3dd7eb71ee4c57ecb09f9eee90f75fb2c4badd0a3a65ab107fa5cf731dd215e639ee831eea5c4d6ea11d2878e9559f63dc3dd2e5fadc5f9eecb5485fadc25dd212ebf5b9941ea714b81c5fe9774cb562e5))))
(br 150
(br 114
(k 6 10 0x21e15efb859fec12e4c51ee7984abcd8319055963177d8b97fba43fccb2dd7232c2dccb4b85ba5ce36154825dfef310b4badc137134bba562f5)
(k 7 11 0x65982b946490826c5dade0f214f849e2e8cbed0759ba445c255ff21838a120e9512ab37988ba8427ef31c60ea97884f92f1722e90c1c4a8bb4fbfdd2c5065a55721d6598ff5da541e67fc5dd2975884f95e35c90bfc465ff174b98ef30bb1ee5fa5d3e5989763adc7f8ff2325bc5d2e45d8ee95088b98e59a8490a5c7fa2ecb15621c95508b712aff4bbcd52f5))
(k 7 12 0x2e4e90c15cc9492844d232508f3ce1e8593f83d35e274b147b8f709b5c98b0f79855ae4c57f8e92543a53e4dae474b15f62e4c55ab9425499a082fe16a9788bf3a47f9529550bd412e4fc5ca9789073cd1324a7d9febf1832124216f214fba62a0e927e2e54bc58a12ea111942d42950bf1e25fa05231425fade1625cbf285fea97a8f33ec0b54bc3ca3982af3dcb779c65ca7d)))))
(br 88
(br 102
(k 6 11 0x409fef324a1ee7fa850f39d0ad123243c63c2c8b8a75998f0750bc421ecb39dee2a5ff0d2320a787accc7928850b39ecd5420ff0cf3550a161afd0a92bcc70977ebfe565d8c73fde6f5)
(br 114
(br 126
(k 6 10 0x25cbf4347d97ee90a72fcb74890f4d85b9ff0b2629e8f633c3d2eb904c4f2ff2ad7231cf77d89748d7e05f07a714bae61e850878697fa5cc7858698693d246f550418f0b7acb69a95)
(k 7 11 0xf508f9abec51e4e5bbcc2d56e74bfc4b9d242c8591342dea7fbccc1136e94acb44d5f643cb7798b93a6167f91b1feb721e5796e49dfef3849b46092d2fdd24b44bafd6e21e7d9c5554280e2ff4b9832d4a84d848dd2973ece2ff15e1d2ff4bc2c9697eb73289930426c717f89b2464b9c5eae9032a5d0223c834cadd6b0d))
(br 90
(k 7 13 0x2a478c5c45d42255d32d1fe6b8ff2de4227eff548bf35c79a5c25d52b78bbd41d7074b8f547ab243ca9498a991887bde6a3dc47bad6e35caf4fc579ae74c9c83bae163dc26cb75da1f077388142c3badc3b86d45a6c4c96e43d96a90974d8cb0ce7bd9c5b92f3f548d73b89c9764ba6c65aa50b45df44c9962548b10983a5ce212e7712e8b4d9141c6726086950d396589574cd5ff0d)
(br 122
(k 7 10 0x20cff3cc5f96663bf43acf732c4b98e7bbf463add063fd770d1523a474b5c74aec549663fd2ef396820cbb8ca5ae91d6cb8684bcacbb097639fef37ea542bdf631de22569fbfc32cb754c5cc7418c76b8a115e63bede616f1710d7ebfd767d)
(br 126
(br 74
(k 7 11 0x10f464858b3489194961e79cfc43cd30d18e25e5631cb33a44b9770d96887cfd0d51d233cc839824bbfe324521e799521764661ee70acc3e7a8cbcd8e42d0f0abc8dcf1995a1b4d2123a45867e1ee461b4971ecc1418ff5dc365a39caf25c638f642d2e831febb0cb4361232c7b5cc3d4335)
(k 6 11 0x1e27d17e3de7f19122959191ce55a33251425ccd61e2048cadde6b309723ca71e27d929231f6327483ca5d722053550b1c286a5bfe3216e7d424458eeff1762ae1e3fd0f84cd5430d))
(k 6 9 0x5db9c25d1943e0eeb0cb9aa3232e1e73bdc7b95e1964a15e5db9c4793f4b98e57c2e0e1af0b60bec12ec1878976b90749d761d6cb15e4187b4bc1d523a4cb41cc10f61c60e1ed4360a5d36ff))))))
(br 76
(br 102
(br 127
(br 104
(k 5 7 0xab39c1d6ab2166a41d8b0d0a71dccb55907738579174b4d54315)
(k 7 11 0x13f41d15141a4bf417e73d862a39cbf2ad2a0fe8125e83c856b0d28290bd4435020339145586a056a25d5222b0f16abb20e974fb147389f5f87bc8d3f26a8598b2121aeb558610da419274a93f3bc856ae921e21efd369d61cceb2ecaf2168b9093d0c7350ce3b92ec58b829dd64ba0c57a5e16dfb0f0959398a22c7d7eaee1a25d153d50d1764bb1486bf448dfa26e672b6634bcd53ea1))
(br 121
(k 6 8 0x5092aaf1e245542c70af848c77e8f13f61e314a983d1c5aa4a7a8fd2132515e4bbd67e31525838b514262b9c50c3e2a810c7212f7142979b90b45de207b509a33f18a68cc40daa198c561f35)
(k 7 11 0x9ac361ef70a3d0462c8d3e5dbd49294274935689eaf10a1878a13acf1247071fb0f4f98e2845a8f5919e29f43d5e4c4e9434a122e12e9f9fbd425d4213f35749eaf126aeb5fc2c4357614326e4a5ac35ee21e83a84e921ed17892313162aa44a8bb50b1c28833a048750c35fae7)))
(br 126
(br 98
(k 6 9 0xe912ebf2545f8bf9faa427c958789573845994288a922ccb315f8bb21c952fd430d1f627cb7918ff43d2ee512e12f3f46d275f89348e1e23e5fa44f312691c3dceb3)
(k 7 12 0xb32a450c343eb9448832bdc32afe6221cbf788b71065db9c749eeff10f0f0a787acc29e1ec71ea598a7439d27ba7c879663fd3ebf50a14079a4bec928b3a4b9d823d45792643dce2fc9f2bc9e9d2c79190f2ed2b7fd346386d2cd5e2eca1a7e46878f55fcd54295))
(br 134
(br 90
(k 7 13 0xe70773adfe3d44fbfe4635cbb73ba441d5e15efb939d63a50f05dcfe5e7bbee2e43cd72edce6b1ae1d6939eefb07f7bc3e2e054c84db3f22f1548c5787174bac6b93e57c1c35e12c17f893b5c3fd093faedce950f54084bd2aff3d47f9eae99088524a43e5e659892f25f0f27d42bf)
(k 7 11 0x988cabf1764bcb742a847487f9ace955854bdc97bfe1e1b4419f45790e7b995f6e510739caba8a420cafb608af2ec1b4c17fcd4305077d9d64187fa9c3eabc7fa3d772718f0b50a547397e10e9712f7fc3c5497643bec93a1ee71254bd0abf288e721e7d9ce6b16e8708b97afcca43c5fbac8b17e970b739cd64aaed42c5))
(k 7 13 0x166f112a329e211b5496f173fd6af51ee5fa123ed0b748e98a89f9ee176254bf54bee371727e7bbfc2fc7492a16f3f5fa7cd785848cff2dd6a9f15278b5c4aaee2f4d7a8e92ac1eb0b748f542c7abfd2ab5093c5df67f8ff2ddea1c493a56133d729b45b8f312e7397eff102909a22ce9afb8a8455e70f22e7fbedca3fc3ecbb9f8a98d9ef1709f4ae168bd35ea7d))))
(br 102
(br 116
(k 6 9 0x215151e2c525a42de25facc7ea162173f3dd0aab1275995e738e73fcbb3ac85a2aaf1faf755a542cdee25dfe41d0d21a2edff354564e4d88a90ee77e8af12e579dc26a6757c9e16a1)
(br 126
(k 6 11 0x7f9ee73aac62acc578af2ce1e7384352f0f39c282977f90d73d0d56950ca7a8ab06533c3c20ccee762aa4739152ce1e4d49a12741c43b9e1b1525686b1448dfe7b98ef5418739ed2a1ec9741d96a1)
(br 121
(k 7 12 0x2ada250e4a59a5418f4daa8b329b550ff1570f42cf66aa11a2019e7a9f59c3d0762804faad0b3d9ac3c4bc2c49cc59ec1d42f10b52cc8f217254a89f2ac45d1f0f39d8a24295d547fa9b4950c54578af152977f885a858ef5)
(k 7 12 0x5991350bc422f234f885a7d7ef5125789ea7fa3c1494dd425abfc54b9e2a0af4a952970bb48dfea1062a16957fad4e7868d12842ed42579254fb15e3071ee2fc4a92242a46ab1d6a10af4a8931d683a56c22bd42b57f841d2a50bfe12789173fdeacb))))
(br 90
(br 134
(k 7 12 0x20e952fc8ba5e5f87115e4253e6b08f218aa57a12958389715e9560bec25d4b3ad6ef50b73e88f628c141ce24192743d9632cc1898a5a5ceb14d8795e75b2d7e2ec84a5caf15ecb1ae3955ec14abfc5b8bf1ca87a5d9673825d2ac115e41b2dfef7)
(k 7 12 0x848388d65fbc58a27b0950897052ce2f34f8f34bc2425c9f8389f79c55722fc6ba2e7fa3c9e88bafcf7a6adc5792e5ba7aa6bcdea6d0a94ac4b93e27de647c5e4a18b21254928fb12e57bfd2a8f117485feb712e4ab040c14b93eb9909218986b98b4d4abce2a3147fcf4929822ddee79c65ca16e5792ef31fe27e978bcf427e167985792e95958952fcf78bd35ea7d))
(br 98
(br 126
(k 7 11 0x41caf35c4b8974f857a45ce3c4b739de624473ae49587acc5984fcfd152ce5e2e4f23fce7748af156d739c6ba1e739197fa5d2b2b1f65594273857c9c2cd2250b9d0e2ccab284af4ac34579563d8b71275596eff91847d6f27296d712b0f12a74bfd2ee5)
(br 134
(k 5 7 0x176a17fadc3adfecb2328784aa5dfe2a42853ebb142af7d8af43c549424aaedcf07)
(k 7 12 0x20e3fd6e2ccaf2dde7151a2548b32bd22f104bb2d52f5072a5d563cc7f96e91578af1fe974fba443cfb29a4851383bfc2e4a197a26f38a9073fc57bec41cff4b93eb97485b9e76d0d727e0e27de6a905fa144fbcd52598d142d6e27dd2917884bba450adc2bd427dbcdea6d0bf22cbb16e10b9fc1cff74a5d3e17e9120e9759872c94464f1688fb72ba425e3295578973c47a9e2cb22643bcd527d)))
(br 114
(br 96
(k 6 11 0x7f8fa971ee7d8977fae47fa320fd3c9a286bfc3ebce1e1f43f4f27bae41b62e7fba4afa55f6a703ee16d110b7dba479c64fa119799fe48d0f465fa970c78591979bed2aaf1d26887b9b572ab)
(k 7 14 0xa72bcab075aac799d297428f71fee9968b72328596e9f1d2465e63fd0b5ba5cfa09aa9aff42d2e28693d34ff27c9b7dba47d8e943d2e21e7bd3556f313e25aff25b0b4badcda3ecab21e7b1fe4f8f755c8c47c792547f9f6e985a3221cf712da6a561e977eae432cb95590d5f86587b90f237e9e6830af3fd0f798f3438f37ba5c7f8f565afcfaa9))
(br 74
(br 126
(k 7 11 0x6b9ce4647921f094bcacc70f731c879e6e742887b5cc73dacc7a8a727d0f16642b1c9598ebb2bc3e8f5968f557891b1d0d84a5e9a1ce5d98e4b52eb93d46b9ee25e7a25e1b099aa841e69739d4e31c73cac1f632465497dbcd5e24473b5ca78977bbcd66c1)
(k 7 11 0x1d32d07d748c72bc2bc6342e5a9779a84879077b843d4ecb21f07758424555393e47c1d76176713a4cb5785d9c4630bb3ea1231a1707216cb4b87b89135caf25a1f632bb7fa5c4b87132845cfe4652e915984be322ece2ff57bed830d))
(br 122
(k 7 11 0x50c57c650b10653bf420d5e27e95a2f3d4badc2cc53c558e29d2e2dc7157bcc4f56e16ea74f8a72dcc73ede63dcb78687b8cea77ea147d9563fd425f88f9f686afc7ea853e3ede61194193f4b942f70f73ad7e27c835085fa0c5fa7d2eb722e7889f5fb2c31caf509134b8c725caf7dbccfaa90a11fa97958c725de6b9)
(k 6 7 0x7baac6527e59a2a14eb32a8439ef0d84a847b895b9c739eef31357383fcfdef0f5991921e791e687a858eb9))))))))))))
(br 88
(br 126
(br 121
(br 114
(k 6 8 0x23e7ac2c7faac12b0947d5e1414ac9d0b27f1b63bec1414acf64e12ef52b2d1968b327f419288329c428ead114a25d0ab914e5cd3425e4a538a768d06630f)
(br 104
(k 6 8 0x3dd1f03dc3d8f3f1563fcb73a90f42cc427efb639ee24a539575987acc23e4e89a328f89d25447d2d496b2818790f465fe97)
(br 99
(k 7 14 0x28215e41a7efbaccf5254ac9c98a4b0b12e284b978c4c0835795947cfdf64953173c6c214a6a54a593849d2ac10fa4ad27a6a955e182811165794e11ce747a965f1924a538a7a388312eb927a9ca32950a55c84b907194a9ec98a9e9a49498a5af513a25c7b52ae44fe5a95ac92512540bd48c9ea92a56830f)
(k 6 9 0x1593dc5661ee72364951f4badc39cf59884b96f4192aa43988cb9d1639d1f3fd2e0a525ce749e32304939fe97a0a555f2b))))
(br 115
(br 134
(br 74
(k 7 9 0x2cc92a370748c48d7643d6624438aec91c3d2f2d20e2ed2e8d24e8da5625e3249d1b4acde4665e5543a4ea17caf5d8af95d16474d25a34ab212b4ba0d0f2eea22464ba0c7faec2168629e3647c3e1335)
(k 7 11 0x2744194e8d0f14ec943796e0974728e6f106b7106adc8e8a2ccff48c9287fa467196c248396649e4719b2850cc49ca632b0a1adbfce99a9d449d1b17723a2a4a17c831ee8da9ca39064894e3c65627f2b29e4745a692b0b323e4e95ced2f24a212a138891424752653b4190f53c8eca29c9192e4ad66e9212426b653931424874b895d6ca759a866a85))
(br 99
(k 7 10 0x8f12a832ec27e83aa977230ea246955dc7c4ed234191f5d823d2fb2cec2a50a5292b4d95c6449491d55063a4748e9143313698283142bb9a8529424ad043acd6571b0835087d929355c884cf5254652b0ea4393d46525479254cd052b0f)
(k 7 9 0x1762964f410a555493c96830f093abcbb529272ec2be4e2bd774d609414bc64295419f92a052d065611b312966b1b74923246852944ba542952a21491a54a5a6cfe32a924a8c92341d1f0855c92b194888fa5d2795892d0492c8c2568291cac53a4a504a515692d65094a8ab5ccd61eb3)))
(br 127
(br 85
(k 7 10 0xaf29c9aa5c215d221f314adea2468c9dc74a5d2aa910a48dea4fcc124e4b88553c8eca12ee94b4458daa11237aa621c6128d9a82bcee53c8c1ec752ee6a974ac3412a6d5794e0ce8d1769521a1ed2a4e48cd54ee479d52ed104bcad0d14e5ccc61e04bba67f2d27e23d163ba6b3189820d163ddd25c92abf21a899361b5724aa5e46e5)
(br 76
(k 6 10 0x5db44af29c459762555ea11421764acbb9aa14aa9d4e568a5c9592386afc2567a7a93512f3d6885464660cd61a2a453b46630f)
(br 58
(k 7 12 0x1a225695346823452b09d17c7b68d0507191064a8e53449547c3c464bb23c20ca236abda2a12324c427e8f96ba5ca0d30f2e32d4661a4e4a2d645b9133dcd43b95526aa2c35065153538dc495a624c4d30f0cda0c65a21137293f41e1b2d1a272a574110f48e864b51e44cf7354aa5c44d0f988e92565611731868e91d220dea38cc5cabf)
(k 6 9 0x11a4bba4f52fc5f8973dc91a328b4188f878777ac3425c958975dc644bc3d0ad1077272714b97221a68a630f4789ea73234c57ee5))))
(br 99
(k 7 12 0x50895262a19189aa4a98a3df6435e212b2d1a24792afb3c49aa86720af23d43131f6954968275097c8cfb3c4ea49c9748c47bec5cbc69a3d4d125ea11234681cd1e75378479d52e95a0cac4a892a82952e438886cfd1f4a97221a92d7d1f2d4b8f51c4d111f4bae44391f4ba549a9a28695992a3df6e52727a8d1095a8697968574eb2ba0bd52a1e24992b50d2f4d0e2875c8608974ad064b0f)
(br 135
(k 6 10 0x344e5257270929ea6754966bf262599a272a1c728b32832b0479d68238b964a0e2e55c89aae49a82e8e75750e5a4d54195bd453d273952ba0c952a97)
(br 87
(k 7 9 0x3d493a5414b2741ba47a84ace5d33f1253a57e49c9a88f3a64e974acac5b92d12b238f92516e369d46092d123594ba564e0cb78942751f69583c344a891c9d5649d077db444b44bbee3e3a436b449ca4625e5a0eee9a0a564ee5)
(k 6 8 0x7d88578c3425552095ac89d25a959cc9e1a971427890d284f13963649ca923e93acc2e52d8fb952eb7086a0d52598488e93a8e93d50d33cfd1604aa3e8e5bcfc929522761a4ac9d2ebf)))))))
(br 134
(br 127
(br 154
(k 7 12 0x43c49e9622e1f310bb6ba4f2314b4b9d62ec5fa46999789f9d6b59cadc5789f9b5239392d465317b845d0aa716a3451b3108553c8e1e11eb52342d48d87a644689923c959c9d5d6cb12773a324b48bc6445d2e45e32f51164e5614b9321ed5622c978bad67e1ce8b2566ba5c84956bb9188ba5c45d1eab2346587547893a2e8f4aad5d6e913a4a84ba5487a3d6a4688d1ae4aad53243c47ad49d23556c1)
(br 178
(k 7 11 0xe521ecb1cac108d72ba475a4f0712d728af2ee5e43d231ee75c648cac238cb4b0c9d963ed234b51949e0e28b2346491a0e759614b9cb2d749d4538a724e60abc97bdd961d61d69572cb5191ae11a9512a4db952f2374aac23d823dceb24e468a723c47a36870f6585492e72cb5d24cceb16e8caee0f17)
(br 131
(k 5 7 0x45c68a748508d969f67524e27f210af4cc9df62edce136548af4688d49d0b4b9d65a95)
(k 7 11 0x1ea22c775acc41de4f2303bad44197ee5988e52bcbb91891b945a8d172ce52e2d45397ee575adc152a78790f21ef514b458a987ad6622bc2554f0f918235274a8835aa651724693a727575b2caf88d5581d48da5cac73c9c45d2a2ad1a2a4b705f4aa34eb2d4b89692b35c4d8b625616e59fa5c4b96ebb0ea5d89772c9e4612e5b9555fcac2a4955ac9c4592a255cb2316e3949546cb5d6e9))))
(br 115
(k 7 11 0x849354eaccaf31c12b594d64e8ba5c26e7e13a8f2be4e2be5e9913512647ad66229d1727e5f95e9991c6c4c9d25b89b2dce94b90f598a70a78da4a99136e91225aade46f121e51d1b26259cbd324d48ba5cb3748972ccb55bbdc45df6244e94593b27efb5789b1365bad457891a7621eb2e9968af4fe12955d8d7136cd08d399769508d428a9244d72ed2b5912a5ad36364be1f07)
(br 133
(k 7 10 0x2d4488959c8cd2347512e9596bac918cb3065a75842952bf20ce510609e8d9196a2cd7ed78dbd412dacc1d1e24ebf3043789112b599fc1d2e49c9ca7e4884192295acc1d5e12ec115f070e55992e1226f60896d660e8f63bec2cc93a5c419d2eb5f875c5c598a6a0c3bce56b275b98e12209f27ac99a750ea48906851962bce941ad60ef1)
(br 154
(br 120
(k 6 9 0x53b5cbf14e4bd42990b513f87b349d3191a8f1ae5f91e27e630be9f89747a35eae927e4fd5b3d8f58d9d69c9ae3d576b7)
(k 7 12 0x2328f43c748cd9c8e932cbf1d7398c8255822d636612361ef716e4fc5dc6d1a46c11e9d11e1edae1ed4e858d873215968d8788f43d33183452daa6ac33f8c84188f4bba4c119a4b976772362a59625dd28d96bd46b97e4fe5e21f254785fad46394e6b88d5fa14759425a8eb46a3e36fb))
(br 172
(br 91
(k 6 9 0x3acbb9f8e52ee36f50b513f41b95ee11e73074cfd1aa91ca972edeb2d1ae25ad72edea3ad1b35cbb4e56af1)
(k 7 13 0x3d4f71767bbec7b8977dc3c2d4e57b8854942863696a54e512e47ad5f62d5e3271ea3d61e3d4cb0957dc1e5a35c4bafd6a0d742c6d073a5e2a910f09342bec10af5878912d44394e857d9e27b10f5391eeb087a154e10af55fc8e3646ceb43c87bdd9627f230c722c9125e7e27ef59189723dd72d74875cb4fb3c60e8d))
(br 166
(br 91
(k 5 8 0x8d9499fbd4758b32fcb57b89d9ae5dcfdeb190bf23d3935cbb5a93f4bdeaf1)
(k 7 10 0x3d432dea8d08f3893146bec7d9ee214977ac64f11ea3d4f75a8f546825d1eb52a28d7d8a9235e22147d9d67ba544251eb51ee4ae1e9fbd6328111b468a92361e11e8d7881c58265cfc8788343dd68f8ca4c254f51aeb5464e21ae8cbd43a5ae53bc5523a4a71d67ac7c3a58e75a3635e7e5f0cb7ac3c1ae4f7a99674afd1b23))
(k 7 11 0xa123423cbba4bec3a48fa4bc49fa9ea8cb44be9243cbba1c641cc977d89fc3cfb3c5523a46bbecf12370f4683c53a42a3e329320e545d246ccb11a98bd4eb87866c9c83a4b5120f317d8a9235e23dc5d91ec13a5078cd1c6b91b1ca46daf3f2f85491af524af1878e95fc8c758a4cfdea5f8e5968f58c8d72ede2b7)))))))
(br 122
(br 133
(br 99
(k 7 11 0xca955994afb21e35ca6b965a9792a3c4b9e272adc09547beca159847cb40e72d46d354a45d2d0479765b3f2629287127e5d96c3d2ef300f2b3073afa928f72cb52e0819692a970204c6971ca7396a3df6c1)
(br 114
(k 7 9 0x1d2af23e8db5c35d1a5054d5aadc5a823d6aa0c3d2e35cb721eb30f323e1e974ec942b30f35d174b84dcbb592bde611eaf35c23dfe5245994947d661e26f5952dae97608af23e1c5255251e59a5d6f2d)
(k 7 11 0xaf35c304f3968c187a5c87874afcb709787cc46596f2d9f8ff106b715e51e362dce94b9d6bf0974c9970f09d10f91a34bf8db5e6aa91e24b8a4c6d7e19ca6895968a4cb5e64b447a752b4d64a978791b1314d44ec953260c3daeb301d65ab73a42ce5af34b8d72fe36758b316652982d7051e5a4ebed1e4d44ad345988147cb58229b314949b9425991f2d79a5e1f17)))
(br 127
(k 7 10 0x14e79996a921e9a91a2dc8d728e93cccb54c5c4b8cb3cc4bba5523046088d4d52ee972838aa429c9772bcc12e9b72b061e21ecb152f304aaa49fa352ee9176b78bcb42a66213511aa99891791c3d962ac9b2dd8221f313048ba82595365b8b54b48d54a5de7210cb7b92d4b8f3196749e7174590f3dca53a4f322e79b052a13187b2cf326a96ba55319)
(br 139
(br 91
(k 5 10 0xf731cbb0852be9d5087b8e575a14c72ed1a23ce55a8a12cc2ee322ee5a8f4b8d73957f09)
(br 154
(br 135
(k 7 12 0x7b2cceb0e52e8bf2cd3a6685d1e23c65625c599cdf69d1193c956cd47c94598b3639311ecb35f83c9433d3344c65e8d53841a7453a35ae2cc66a9cbf07b4693ad74c842994a10f6759c43d94a758e68d47c6c166970f2a79e8bb11e979685987b47a5d3ac10952a4429528d5389d08d3da144e91a3daa57ecb)
(k 6 9 0x3dc63cac74b94bb1ae3a52e1d32d13a6589774c651e1d2e55fc240e54b9773f3de4a18f2d106f727e11e9796b95d235c53cfc6b89d2a5cabf176394b339a3e36fb))
(br 140
(k 6 9 0x2fd9628f3f35d8274d7465b34878e94685298265c3c87afc4b9e28f4ed940e68f639762ee7e35cf32ee123ec65afdee32c8f1826591e810853351e93182658972154747a961f4d)
(br 84
(k 6 10 0x749e73f0a735e7b1b14d8d9e629d970f065d961e32e472110f29487c8cf14e85392f0f6688dbec3e93a66c3eb21aeb53c69b2514a2fd964fc7b98e2352f13748a70f653b2e9b2d)
(k 7 10 0x25cbf0bb6b8e55fc8c23e367ba6290bec98a4a204959e848c974e99b2527a24d8e72cc6ca24a93262a10814789524a814bad69b0f17e46c529e70f6388d842a9e1f4d72879bed0f48e422fc6bc8c9e872cc69b0f13120498a961ef329a1cc409ca97a0a46e9848eb534cb3cc3952ee914708f40a5ca5799d265d7e5a8d)))))
(k 7 11 0x35cc711963c4c08d2dd2f2d11afb9f84bcfc8c91ac76bc242748d11b414b846682974a8a6a5d521419287dd1e5a2ea5d6624298a4a26e5a0bb250bb2da688da0a5c5494d4c51aa7728c125c23d2e4a9ec4b6be12f2d4aa5e8d24a1ee5aa90972369a3054d29a731825769a5da382ed74428e6234f74d52c658f0f))))
(br 114
(br 132
(k 7 11 0x2bcc715e535ae2748d63a3c5bbac68bfc14147bec2951f27579ae8b82d64e2d62f3d025e2f5da08991572345e6a8d7fba411747ba56e11a9510b4b8389748d47cfd8e05352e955a959295f7275787da5d31283170b52ae7a98c9dfe09790a4f4d155a6ae4d11a250c2d69b274acf5310b5a6c961ef3)
(k 7 11 0x17e29cbf7b98e27f3514e5f8a69751f274bbec5a8b536c2c4961e9685acd424d5992a5424c8f8db44b97d8d10aca3d2f2518e96a4ac18582556a254d196c2c4a98e25b598bbec27a1a69b2725b594a8b318e4b9a4a3cc559688c729ca6a5d730f798d12dcc109b234b713a46a5da227a975cbcdff21))
(br 102
(k 6 10 0x43d66f3929c43fd963fe0e5548ba1e5798e7fcf5e6a111b41dce0ea55cd5077f90f3fc73a952d14a5588f738ab87c95e6d10c7859073ce2e24f0718f0b90887a2f4d9290742c5391f174d632f1)
(k 7 10 0x1077f9e67111e11e9738c5c41cf38ba842ee2e3dceb43d9635d821172ed2783a3c7f89f9fed79588ca168f8ba5de695212464f37f8ff5489520e4baa44b89720cd74ac262ee921608f84a5d0715e4b8af21635e129795a54a9798479f42fc977d8f37bba62f25))))))
(br 82
(br 154
(br 121
(br 128
(k 7 12 0x93bdc59cf4978b37ba272d09d8c863cbd1396bd415eb393831e5e4ac9e1631cf735e26fd07493352ebe2bcc7a7cac4b98f137386bcb5137f8d70e94cc7f2bd5259b9c9685d7888928445acc1ae96b7a3dcec7978e911ae73ee2e0952e9822bd66e71322ebec152af749828d03fa55823c4fb57bf460cb64f15)
(br 120
(k 6 8 0x7499b1718a66c2c4bc62bde4a27c812245a50234b459b0f18e87a3646c31e5f0f5cbf47385ccc5199792745c8bbedd315)
(br 140
(k 7 15 0xd121e8da84691094cc396630f26260c5686085305cb0f4ce2f3d0b727cc73dd121ee9f31d4e5789f628852127bd34849eee915299a1e8ad85023d45798f155082e9ee4ccf774b95a221ec7395828d069879ee3dc89bd4c54088b98e7bb95a260a7415e953fe5e4e6267b863bd4f70d631d1f13b082bdeb2f11563c4cf7508e568831deb2f0d631d426bc4d832d)
(br 132
(k 7 12 0x11a73a6f1708d2659a43ce77e889bf57225b0f45c87c4dea3ec66b9dd23d47e8d643e26b9a8a0463a1e31cf2899d213f1731eb62ec8b2bd5613e65d34629745791e9924e95bf52aa1172509d22e4a163850cb422c97a48a17ac3c7eb9d2ac12267491a21e7b9fd8a24eff11396bdc7db1c3dcfe6382c8d3254bc3c3f88ba268d1fcf622c9722e7f74b9d9ad1)
(br 138
(k 7 13 0x7e9e48ba34599f625c7f47cb52b49073a2f0fa4b1418e8bc3ce74a8fb5c87919a8d62d8449ce70a73f93f4bc5df6e906ba55131cecd62863b9c5d92e6382ec9d5efb15e5393e6393d3362f0f031a165d52d2a49d170bac7668a7b1e272da48738978bbedd2a121e738950e743e92c750863c3d7274b044f5173c8c7669d22cd172a5ce3348bb1422cc760ae429d661826b3358e22ccd8ba861f31)
(k 7 11 0x1313440e998c6df618e6ba9697c2c97c5c8b89ca858f139682732f44e5a8125e89a8463b045384fc5cc735853a7b173ccc61ef50e70f30f21e8fa272da491347d0f39d8244c63a36fb0c18992a2cd315383ca9c9563c3dea46c63b9c2a2794098213e639e6630f5c8af25f2d18e7d94996c6c53cf563c4c9e84fa9c89b1dea29cb311353b1e9298c3d42fd))))))
(br 139
(br 116
(k 7 12 0x39c9f89f7bbec4f93f7d9eef10c15a88b22a975095112f3f22c4fbdde2304b5284406a29f916404837bbc4db4d1fe46d2b0979fa7c408815391968b95f64ac9f396120fe1fcb659c9c4792f3380cf439cb721268a5e561e2f50e64292f0911b7d8c578c553e3d5ae2127b9f64d5854130484b45ca1f691c9d3313b3c5231cafb3fa671580a340f2a0a04233094bb44f13a909246f73c53ecd)
(br 102
(k 5 7 0x9ca84d13ec1a30f286f765c24166628a727d123448947c3e4af1)
(br 123
(k 6 9 0x65b1443e4af1167010cb4b96e2dd062dd3e20ca70f13fa6453b04cb878c12dc8ca1ecb80bd46084192ed165846df6a732dea30441adc87b2e02e5)
(br 137
(k 3 4 0x65c044b8c797a4af5)
(br 151
(k 7 10 0x13e7d82751f2587bc4394d73065a27de27d8853043c4ca50a3c2351ec70e646cfb3fa9c508a1428429e5969f87bd48a82ebc58e182e73ee4e2dd191165dbc4ab39e660792754e9911a53b2c3f94e47b061f01)
(k 7 9 0x132fb19660c25010998d9961b418d4220d1e6bcb582f5087b2e2a27d257d8cb1a260bae1226f093ec5451e1e636205961e47f60c3dea49c8aa4e99adc47a4e1154f9e61ecb22a93a661ea7987b06033d))))))
(br 115
(br 126
(k 7 12 0xb91164058ea108da1e22cb230dc54225b2b6092b4bd23212a791a50c3e02950950af54ba62a31e362a4b380cec0b387cbc6396e50966f7808652cdd2282c11024251b50846e972b60d2450982e91234be2a4ac5b2cd4d87c052a75095a02958aa3e11eb3045c04ba7ba561eab)
(k 7 11 0xead102c9527568b35ef191822145988d95e815491b2bda2e97dc540cd47c961ef1066b46365b9820d255b3455423cd319669d4bb74c2459889ce54d030d351a22d2d6888f2858ec111a2bd5259ba62b01))
(br 127
(br 126
(k 7 9 0x1d31318244d4247c2adaf135c9137acb4254a0c4dea2ad72053aae82810b972b05d21969f50c8c40982235ae157419e91320ccb29c25e86478c16ba55ea1aeab5c8af0e65da9c97116d70cb3aa7d430f)
(br 116
(k 6 8 0x66beda2404b57282052f4d09768b36470927a3dd0946825cb22bc973488b13e41cfdd620c32d06757bb459b19)
(k 7 12 0xd129e1e72c5411e53d04792d5ca1dca78ac04406324f54b8a85d9015acbc80bdcea202f7a685cc547bbd5520a19ec55a23d411b4d266470172adc28491a1e164698cb459a28408b2e90b0f9e8af15f0f66b462a226af232f70a73dd030f7a889a1ef50b7549165349957c548ca1e68bde02cb04b9ae63968a168844e5a46c044bd1396bd5cac1)))
(br 76
(k 6 12 0x285fa12afd394978a1255fb019383d4fd0f30123cbc7a9fa9512acd87abc789fa49e023a5cab7087a85fa7884a92f43d42fd80b1c43dea49c97c3e0212b4121e6509587a85fad7)
(br 85
(k 5 9 0x196951823a474a5f5751c7ec9d1e24e878e972bf50165abc12b0f7e9d2d7)
(br 157
(k 6 9 0x7e982658833950174c9c72a2616a78c9dd2b7142285827e9f6788f13f53e305cac71ea808fb7e9d2d7)
(k 7 11 0x19a32cc14aa5c12a80c9dfa3f50165887bf582af0f54051e609d27eb5c1432d4058206547c049514944c87c051ea17eb1c404f14e81ac5d97bd50109ba7e5ef19684058ea1202f17eadc32cc1878c16b865abc78b1c404fd45b5e5e31ccb669d22d431dea7e8c711eaf80a845798e404809756ef11fa6890f809961fa9760a54cd12e6bba4eb4d))))))))
(br 166
(br 139
(br 102
(k 7 10 0x9f49cf7494315e68c81fd028934427c8f79b164af1087b2dfe18a68a648f7d8235029531462a92a179822dcf073edd3151967b89ea849b88d1fe5ad17984ba7c3fa6ef374c244652e3c5e611a1fd567d9e2f774887a5d9643c8d4651f01)
(br 116
(k 7 11 0x1524bbdc3ee4e2d5ef251e29989716e9f7b8232832d4a14f9cc9b94391a329784bd41fcfb48d33808ab2d449e469784b946ba46739e232cfb42d2e11ad723c78a022028d84a5e660e53ccfefb938b725c7f1375bc8c72bec25e9f45bc5d715)
(br 123
(k 6 8 0x879e7253142de4632c65cc61e7db942366229d25788a931532545196080fa4ad0e1e97659012d4f10fa9710191881969e28ca0d6ef5)
(br 74
(k 7 11 0x27a2374123602e52022a4c51f7274be823fcf33ec5592f0b2a4c59683067afb08f7d9fe23de65510f3eeb30b1164bb15423ec4091f0732c42502f327a43cff3ee92c10e77991e185830146c5445a323ccc14b8c11e646582973f9520974091980bcc4bb2d1af5)
(br 151
(k 7 11 0x285e71516e79a2a2ec4fbec47c3e4af10a13c58e35c47b1e1ef5065a2e1e11a8b8a9cb010f38a84dda3151d616d767d836a3e1f25788345e2b72345583bb5c7d788cb2dcd746aa48791ae5808b713eeb0789f71b4f853bedca7f26e6ba2c23462a3d1611a7f538cb284539fcb52153f0f0809b54278b1dea5d)
(k 6 9 0x16e68a02e507f2edfe284d17d8f33fc7394246c05162adca16f371e6e784c54a88478ff0f79845a7d964256ef5))))))
(br 121
(br 114
(k 6 10 0x15197a630f063a3695968aca553187bf425423c234a2971fcaf7dba64f091724bdea43c60bed2a08d57c9dd315)
(br 104
(k 5 8 0x92bc519045b150b78a021cf250cb4b8fb3dc74b9cff3fc9e12cd)
(br 99
(br 102
(k 5 7 0x1e280a2411b498a88d4b6123ee02952128087ea4f494062aa1)
(k 7 11 0x101142404f13ec648785ccbe326b07d8cbdc4f6124b6364f61e4ad2f284c125e57caf93a063295096a54fb8d8968957e829e96fd46cbe32284469ac9695246a561ef510173925405e24054239c5ca344091949ee2a10f15c8739e32b80cbcd63f52724f2d24f191824ae02e727e939ce87a5a8ca5c3d9191f74960a343e902204aa464c10e68f46a852b15))
(k 7 13 0x1ea78cb43dd0f78c9433692748e9b0820e0ee978c544b5fa2ace72d457a862a15f274b448c9612454669ef257883ecf193a1e7f05a9e31b6b90f73a2c478e72d449e2a7ea84f12eabe92b313f1e274c9e16334e73c52d4063646c57a362be4e953a63225c081565f630632953a55f272dc7d9e20439fa5a954b916d708f22d5e40552464aca84acb044655f014ab9e2b2b))))
(br 127
(br 114
(k 7 12 0x85c0442e5a25c96c3e022e5012344b91a958ab044b96ab708329e1e4f53143d2d5c92d48c5265b0f4abf425e023ec5d8bb5b8a4d5ca5aaf311d7372873f4bc8c4b94102e98d2e3f91e5112e144fe8d7d8b95ac9e12e9)
(br 104
(k 6 10 0x2121d67bb2c2e8b220d273dc4f93f4ad06eb3488b3dceae98cb34509018c919658af15e93b2e7a22c8cabc53a72809aeab15e4051945b9e5e1f62bc8b8cc1c10719578af93b2d9b15)
(k 7 11 0x12d87bf433692526831512e4287b92e7b7e86b9066b106f75b87e99a55ce487d0c3dd06c5658832347ea4420dfa8174c6428887b2e024640de4bb052b0f7a84bc8d2d0d729e5e6692d4ac3c509d22859a2e4cd106e9548bb2bc770e657c9c2bd4255a9c578cd2a5165d90f49ce6e70cd3d982974ac65fb2b)))
(br 115
(br 126
(k 7 11 0x283011d22846095e55a768d80c54938a11a4611d4e64fcaf15f3b91c6462855c652a464e9a09e22e4cd23ee90ab8ca8280a5656a904acfd16245014ad5e7b8b925497d2415f31978af4acae1eb312f50887cbe0223687cbcf75c843d32a11199587b22c991d61ec125e9594f91c052ac7)
(k 7 11 0x19ad141c0af8cb35a287bc47481d5d2d166c2501078ba4b3116276af22dd2d18382bd42e905dd251a8cb043a55eb319a46cc14ab1c3052a6687f232af74b45f643c97b1c91a5ed11196096e74cae0315))
(br 116
(k 6 10 0x3452b212e50f1688479e3151e2fd95847c547dc25cb2708aaa67e1faaf49e5668841936972d5cab722a2bda20fb3c55e45c548ac667f0724ed7)
(br 102
(k 4 7 0xc5464284954b8a126280b2d5f2b34428532c7)
(br 74
(k 7 11 0x1320978783fcadae25caf1fc46a3d8f1560bec4c9830113260860996af23c4ad829787850a36991424b89772b05ae0754b942c163bd49694993872a569787a0e0c196b952b6b8c11829728247a8480a658efd)
(k 7 11 0xf53f42ddea525fa8a84fade333f0b757a1f2b34435cb77aa02e520217280bd487a9280bf5420ea80bd4fd78b1c43dea7e9153d5199f8af43e56455a23f457542f51497abc58e1ae63a1f010b923e8280bd5ca5d))))))))
(br 160
(br 139
(br 116
(k 6 10 0x27cd74248d9ee93c0449ceb3e85b7ba1226693c0427c8f5a95649d2f099eb94aea6625c27ce57bd763239472cf45589f4bd7612f506d7b927202f79e83fbdc7ba7d9b25)
(br 122
(k 6 9 0x40c3d3d1e313085cb52e952161fe5e992261e2c797901395eeb71d611622cf29f29e1e106b77b89544c809ca50e1ef74bb2c12b0f1caf7a18979ef5d8c8d725e1fc974a89547b1e16177133dd6ec1)
(br 138
(k 7 10 0x1ae5da3583494950113e18a6897499495e258e032f08f7d88f2de0210159a3c7fa02cb0e57f8b34de02b72e8e53fc31d521ad6e2555f584b393c053210fa1a4e9560cf4808914064a09587a36fb3fd3221eff40596cd)
(k 7 10 0xcb879764f9749913227c4e68b0165b3442cc5658c58383dec2b778cb446c59c9e7a2a5ee27c8da1e25d8e8f66875a4e23e1e9d44cf71a243c7db1d1ecd78c9497a7a57475a4f3d2dccb7ba12196f71327d9572f05d5b82d9759621ecb266878ab3ee4f2f1f71b4ccf602e5))))
(br 115
(br 126
(k 7 10 0x39d8c4c9570f46c8c841b34f76291946c8db5c16632837492a3348dba48ca369595aa447840c94fa23e0210fb1c05422ec43e4a809d446d768790f48e02994ab1c466726b893d26024bce99587511eab24a1f60218f2b4aa661eb3)
(k 6 9 0x1523ecf768a12cd089c1de22de032d10704cb35a259c3de280c948c98a4a99a133072dd6612a2659afb16f0163822dff2f08b89c1c4065e406272d1f62de033d0997db35a315))
(br 127
(br 114
(k 6 8 0x93cf50b45484a2ab712f96846a5455cbe2ac110f0ab87cf52a08329e630f7abf48593d48c2d4999ec9e12e9)
(k 7 11 0x16e2bd96315331526225c25e266baad8a35d237486292a4da5c3a4f765a0c4b8833b9aeab8cbf49684f612cb3a59a06360cb5ea27f1943c8c89720cab748ab25d8aa90f58ca1e49c7735c85a5cea4c8d72ec3babc9755a55fb2b0a28de831ee75668ab808879af2f44c196af22d333d085abd2765b362ad1))
(br 114
(k 6 12 0x638f56bb04b70c712e63c6425c3ab1c87b5e5af560897659011f64cb1cd7018cab4bcb5237a89980c3dfa950b74545bcb5ea0eab7266023d447c05fb2f1278495d2dcd78c9fae9)
(br 99
(k 7 10 0xfb3d425a78a7c4bd42789d5eab721e0957d84acb5427509596b5c2e65e4ac3deac124a095bc51f137a8a4a3e02293010eb135086f25c1ce5aa10d74ad427d92b4954987b052afd0a4c0480a84405f650a55fa99)
(k 6 11 0x83a543d55e6ba64b73a46ba1efd0993f4e9578fd8396e16f1512a41d0f6290774bf5533f07eadd5e494e90e95796efd9392512e6bbd40cb23cea55a552e6bbf61f2b1e292827e0e5b9af5d3362ad1))))))
(br 139
(br 150
(k 7 11 0x4ad84c112542d1e08f85a5582fb1494a881928816290b2dcc550854b366260bcc4a84ba064a13e42ca987d85962852511a4b90250d856e1036115140c94286165b975e62ed0f1ae1428f25d8f0b226b760bd4628b9639611a2c74793918a35cbb7a8b9548f768d84c75b8d12c244e727bb15e6f11ea3d4c5b0a0e3d48596ea1344c5798f52558309)
(br 138
(br 102
(k 5 8 0x262315cef309528532204954789723de623e9112ef374bec3a4c77da1f01)
(k 7 12 0x16e60bd45bc04a107f4c982950a9738539fdf6e9202405ce16cb31fca919660bd4f3878b327c60a54e51ca46cc14a9fca9315f65d101738a942d010a198bce1e1ca6b1428087f60a54404c13f93f4bba5f611654ba5e27d2622542548f739f7072dc4061ecbb0878ae4f542887a5423f494abed8239c4f9cafb1f635d01b6d248d9017389f7dcf5d28d))
(k 7 12 0x3cd0f46cfe11e433ccc79396f3d04b8f25a90cc710f46d324dd8249dd27f246b79eb942dcc539c4c9cb0f9ec242dc8d5088d8793346d231830f808e90a987a747b8f3152cb87d7446df63948d2a61f3d98bd40fe4fc6df60fe4fbedee46c2053a274c1204fe3dd3154c3dea4f4879ee68a741ee7f23df687b360325)))
(br 133
(br 114
(k 5 7 0x9d0e991bf5090e946c542e582304b97e8b75444b96e3ec47a5d8e18f5f6bb05eb2d)
(br 99
(k 7 10 0x3ccf14043052a2542e98349509498783cc8da4b04cd7d83ce26a12e5e31507dc951e1e2755b8254eb2d6090f1022558211e9550cb5e6f51f67891e35d0f3cc4bd1f013289887992d74fa43cf31ae878f179d25725446ba1e4b5e6c14052afd)
(k 7 13 0x1ea5b8a13c4f579974809e29d1f6788d787bf43c65a23e87cc52d7a8af3cc4b4f1197315792d3c56ea92467d90778a7c4bc3dfa3f4e904b97552f343c3ccf154adc15e4baa49f788af7dc1e2b3f24e07f96bcce96b84b5eb1f0668c14abcc7dba62a4050992c9d5e18278c543052e305aef587cac2dde22ae4ad1)))
(br 121
(br 126
(k 6 10 0x73c5489cb4f11065ca368786bbc627310f77387dabd0993a3e3c63687acc7d84065f151731b7383e97313788a723c989f460a5492a6227c8b97ae61ec72261eb2d0fa5ccc61ee5)
(k 7 13 0x49496812ec196b94c787bd43ee7a46dea92c044ac638856898a345cb279e8cd4acc70e766b464a2dcc5166638c568c9e5b0924e6ba0e4f9667285d638b331dce0e59398efb1ae63bc44c5525998ee73e8fb35ce718f0724b27969271f7070957d942c70af548a163b9d9a1ae73aa52b1e2c73965f15))
(k 7 9 0x6f9db460ef1074a5a92ceda30940454880a54cd639015982ed330713255a570197815ee97daa47db1c80ace771510f405325590f2ed01918a4c5441cc67635d0129691c3d66254b912abb0998789591c058efd)))))))
(br 76
(br 154
(br 127
(br 126
(k 7 9 0x44c68c542a6622bc8b1ec4fa5d42bf17e334e24c5ea29dd213e5dba4c14a8a714eab085748a7668bb39626976883aa5d394ac458cd688a74aaec4a92e9f50c8c6088d334e213e54cc4c17a9513052a0975fa2c3d9829522a4a94e4ba7d424544ab04899154a923a89a443647592460f2a78a8869c52ecd14e152830ca428f2a74e84bc4c7b8f2a746cc5a30f)
(br 134
(br 90
(k 7 11 0x305af0f3dc15e7735cf78085791747c3d9611e3fc3c87b5d82952967b9d64c41dd5e43d1701978a11ee759170165afc3acc524623e1e710daa165b343ac75977271ae5dc8ce21124bd2c4f977235089724eeb14b0e29749cbb84c8e02e9)
(k 7 13 0x44cc53a413ed155b344093a62afc5b8cd4b849cd69d2541d5a2cd55880a757f5515e4b89d255431ae5388b33cbe1e2bdf64c5015f994658fb43d0197887cc4d14043dd56cb304809a2b7359013052a25f015f9d28d1d22fe722ec976284e5ea84abcbb1165d9ecc14a893c8c43cdacb21e0f6a75d9233ed0f33cbd9aa1))
(br 138
(k 7 10 0x46c04d108f11779c85091e61b53ea19e84aa3498a133d80ad41fc559970f25c4de5ebb534ba0ce3f92e5da7ce546b1427ccb22ef3283494a8f310f25de71726e21e639ea7d4221ef30ce4b9769f6283b94eab13733a841e4af87b2da2cd)
(br 122
(k 7 11 0x7bc4c2ad237bc5c11aa9274cb919823dcbf0da4692f4ea7c9791aa998c3c4e99a3349d2fc66982ab07da74cd799d297a0827e5e25de69d3c856d3f799b448d16578af1e6bb9fb35422af0f13e72ba44c61f2f044aec979b93f7d93187bcd1b21)
(br 128
(k 5 8 0x5a91b231f65a90fa6847c3dd61564696a8991cbc55455b44359951ac1036a3c8948c91bad6ae9)
(k 7 11 0x98a0c42d2e9f2ecaa9e64f9763aec63ccbb458a10f675aacb52267da5e7e2249757b3426f2f628539569d2aa176fbb6a35a214b15675cdc4b9d6fbb6a35d2e513d5a9760ab234fe891433f8e7232ec0e28d74a5d3e224c503da561e4fa846285793f3f25d42f304b9ee5da7e4612eab2d47993ea18b8f32ec9f3ec27eaf3790ba59a1e6c50972dd1a4dc4de42715aba5cb09))))))
(br 121
(br 135
(br 138
(k 6 9 0x9f2cc27e6227d6a2629ea2e9f15ec766a84565fa31d9a15e8729d170cd5091ac79ea541566766846c5e62c5)
(br 126
(k 6 10 0x3d493a26d12847a92a25da250cfc29d4224a53d65a24a9eab3050c4ca7689594252a25deac114e5999a27cb37a8c72cd422cc608f620c5f4b9667521444d8e7b9943291a42a9da331)
(k 7 10 0x166d10509a218e713464b3f04baada33166bc4225ca0ab4fcc44f90eb3628a118a0f69550cfc314a14fcc59b09079234a10b3284ceaf1428988d908a966a5e7e1426d0b34ba758214e851b44f9528d0a74f96654a742ac55942394fb3662f5)))
(br 120
(k 5 7 0xf78b85ba2ee98aad42ce024062a262a134636fd0c785a2ecd)
(br 125
(k 7 11 0xc5334224e918ed190b941215dcfc1fd4e4fc6e2ef54045999a72857b358e0974fad5af0907f1424a966af9384b96727858b30cd2567ec735e36254a18fbf45092a1664494253a024aabe4e2d4c505d92f3f4fa34cd8b8fd0af50b358f15)
(k 7 10 0xcd11b4fbd44552a72a3e1fc4b8f55da7e2e3f47aa5dae425013f5ee404177174fc2427e1280bde6eab08904bb3616e990a2a12a59abc92bdc598974fb5c74859a7e7a1fc9f9bc5e1235cf71eeb324e8bc5602b5))))
(br 133
(br 126
(br 135
(k 7 11 0x131978b35fd24454c10ca438f2b3a499ad110e6b85faa4972ccc1a4bd4989824c4971314eacce23044c4f2b368c9454a463692e28582275660ca12e654eaa493acd7f0107aa850136a2a10ea15998295)
(k 7 10 0x143570e5abbec305a250836bed234a8e5255672709f2bd42262d13a50178adc468af27d015090d26266b45017888fa1c579669515ecd7db1cd70ce1d29f51c59b5e3614136d1d5e4953f4b81c5524a9b454a5c57ace4ebf))
(br 102
(k 6 9 0x9743d7e06793cad0f5798efb050c3d3e1422852b0f5782a49f74cc43ad3f4121e4ba857ef513e638459a24f90d63a255e3d44fba465c357ef1)
(br 134
(k 6 10 0x12f57c9c556360b527567271254be4f4b80afc6ba0323098a02bf10157cbe4efb15e13aaf31cba4bd0e15f2724e9f93f4fc5dd249c95a24979947489765874a5f2780ad48bbd57ef1)
(br 122
(k 6 10 0x11b43cf1095508bf3acf143eba6d10f46ceb25d7e578e55b8953a5528d1ae35d567d880a344f839cbd667921e1e45d2f7880ce8b25ccaa92364b8b775a7c409e252d0f80acd7e9d)
(k 7 11 0xbf35c19d670f455f678813ebf4b89f57becf1749270977d8578975face4e9d80ad425d15425f6c50113214ec942355ee97d86b8d75592f7d913225232cceb5a92132c919d61e5672f87a74579d63a52f2dcaf938449d72f0cac187a3602e5)))))
(br 120
(br 102
(k 6 9 0x31cd12ec2369f7a84798e7116a6393e8914e55b464b0f09fad8893464a2acbb3892f46d390711d655215a30f12f36aec3fa7d4f0d)
(br 122
(k 6 8 0x50cbcbf3dc7ba3629e5e74c3421e36978a17b853aa5d28d07dc3d2109f7dbde4a3dc87cc53f3ae5e29c7bacc27e6259afe369d)
(k 7 10 0x2dd2116e53cbc4489f5985553bdc194d2116b32a90f05b1fe1efb49c32c6e62bf0fb21f2f12e49cfb87afc3ee1ef7928b74bc49d3abf262f78084fbec3dc55b6c05d223d3f13e5baec1fd2f80a1e4fbdc8d91b41a4a2dd2f80afc6b90113346ed2d72a88d98c8f1af3facba61ab5)))
(br 125
(k 7 12 0x3dcbb3ac878897bc047b8a7334a99fbd44e828731b4a761e2630f2ee7e43d39405ef0d2a298898a74ca09fc3def3119a1edef515a862912b572898a74cd2833f0f3217a84eb944c61e25deeb580c945a88d4f4628c54aa7a9f2fccd8a89513a651a28d13e5fad42fd6a5d898c3cbb66a861a13f310a92ed1b21176a17ac6c5f8f78089fa37154f87ba369f6288d1014551b6d728e525ca97a99ae9)
(br 122
(k 7 11 0x40462a7ce5334bb13f17666c6d433706b94e2a56e8d1ca972f8e52ecab1e43964280a34fe27eb72ecab1e4748bb38a423dcbb80a342ed6e2ee36a14fc8c1969f4b89799a362829f1254ba47017bafc628974e99a2a447aac50dee9712e40552bf328c51b4398eb2accb4ba7498b34f24bd3d434389b4cd50827ca798caceb0a998898a9e422ed431b0e54b952262cd2a49753b2d1b0f)
(k 7 11 0xc517687c343949f5aba405ad0cc587c95ca13ee9091ba53e87b16124cc29d9743262287313188d68c6e1af71428793a5047b9d25591b2318225cc165952246d723d570f7285b8cb1ef5b5f96c9d1eeb34dc35cf73f8bb4f89749cf75fc8c25c2ccced723d5625ebf959762fc9091e9765c3d6b01)))))))
(br 166
(br 127
(br 134
(br 90
(k 7 11 0x2249b20ccb0e724e65c8ea22470916f331072750865c8c4b8bead996499534b90ba497a56484409eeb74188328596bf018e4e49ce309b09094e54248c87b2c91c1ea20ff0f35d821dc9f2bc739ae65d647b9ce2bc8f87a4c3f9076baa44595e65afe4295)
(br 95
(k 5 8 0x16f21406aa9d0959092280a34a490627c9d25c9146b1429cce7592e3d4955788d25516a1)
(k 7 13 0x394c51ca395010e253aec93bec62b9c739ae4794f0f97a34429ea2dc9f13ebb25d8aa11275585bb1462aace72883964e7f1a2879aea90fe4787dc1d3ebb0e5939d61c5015d9ceb7468f509f5db15426b121728ab6292146854b15cef71ea235ca73ba417654c85013051a29cc122c8382ac9c93c3d1e3f484982478f72753aec90a7293a3e455278492729c776087775abd4295)))
(br 138
(k 7 10 0xc50bb628a127ab54a97e254f5314a166c5c2825d6288d4ab94508e718b3d35845aaca14a92f2aa47d43490ab7e9533966b444a84f6daa15a82ee4ea4a542be1e2557685a8454b459a27c20e974fa1e41d773f07daee0e673958b21)
(k 7 12 0x4ba7cbb10ba2aaa2acbb6292b2ec9f5a8e9093aee0e9584b344a85d95efb688b5246b7628ab15e5d92e46bec9392e3ee2eb5748468af7dc8446c5c60c3e0208ba4f3d38852e664ac7d3d90ba612e512b87a2e43c87941234b543def1798bd484a3e2842563ed11a331426461ea6292b2b3961efd)))
(br 115
(br 126
(k 7 10 0x3c5d246c78c5656a912b8a82565693878b78f90f4ad0191acc87887335421e31574a0248c48c9350c5443e5653d0991c052ac724e8d85da863e3dd6e28442bc4289e250a4c989e22ed4280ade5e4547497e7515b4bca72fd428508b50b144254280a56470d)
(k 7 12 0x2ce1ef112184ba4c50bb83907788c784b342a4c518a932de0e0bb50b1c5da54d1176599a2c57da0315093c95e221259a852a2acb32ecf7628a93c49531487ad449d665492a628458ee958c52f9d50f5acbd2649c84c04a590a93bc42bc57a352750a545f92a49c3faedd2b52365db1646236f14046390197bdd6f0d))
(br 133
(br 91
(k 7 12 0xc718ae54846291f315cae91ea7e8d61dce5344c743a4234468b95d28d0e97e917435eaa109f395ea2a475a7ce574ad4345fa1ac8707727d6ae98690d25e74c5deaf10f5404f1868fd3d56621a7aa044ad3f7e9eaa93f87e9eb3f1fb274b8f5435d6bf)
(br 145
(k 7 13 0x3964266c3c7e88acfc6692f2b7a901282f5728fd83a7c46e1a0b387c05ca1ca95c3c72c6dead721a7287896b0d1a2fd256f511268b965e3964210e3ba341ddfa4adea49e2aa11d61ddeab54a93f4ac78b459aaf1fa3950e1faa14a868bf4f166b1c8a9018688acfdea4ac80c35fabf)
(br 73
(k 6 9 0x72a4266a5c2cd5efb0cd57bc487a843f5162555e1ea35dfa8b59afc3361e4788f21a7499a891ea49dca955790f21af122e41bd57eb5)
(br 64
(k 7 11 0x1ca9099a971d23355efb10d455f643dfa35d0faaa82ab19a3ee1a8a9417aafc7d90f7e8fb3f62a4351721f2b7aa847e99a4ad177abc42547d99ac58a84862a48612fb92857becf11e2bf092afdf75986886abcd71ca2553e6bcbc8aa1abf2568bb35eab5)
(br 46
(k 7 12 0x202bf15efb22a7ac3c3ee1a12e5798efb8a827c9587cac4561f17435eaa1109454e57d887cac4c61f17395eab516a8a8b345d0d7abc44357e7da1e1f70d1f687bf48ba1a95bd542424f521290ba56a3f42fd0b0d21af578d1c3952e1ca8a9eaaf46890a56af22b371eb0f5088ac1cc7789094543a5cb250973c61e83c856a4940c54bc3dfb2b4357f6b)
(k 7 11 0x1af0f087a555e8d1071dd5e629ea3d59aa10af7499af126e3ae2e334951ca84c9d5e434f53a5aeb515e2bd2a20c759dd5235d164f87f1e28b8b84a8eeaf3ac7ea2d66bf1424856a27c484d178abd9a3ac5aabdd20913bbac4a8fd3d478c34eeaf202788f17a898c352b7ea2d7f47))))))
(br 91
(k 6 10 0x3d43dd8a404f7728bb1d33f7a8f5509013dcc5202e50f79f854a1d76f546c8c46cf77aafc09f395d6e9848e91d25fc25ea7bad48a87b97e74ad61a2ec4397f1b3ddeaf1)
(br 145
(k 7 12 0x84b345dbd4e50e984ad527095869ea668cd558e5254cd5d87d9ef254347b8d75fbd43062a8691b7a9097ba5435e7ee95a9fc5a8e94052a1018aa4e958689f255ea45472a12f512a5f8f174c367e435a21014ac3486a02e53d47ab35768d12578a1a396025842361e5dcc43dd3f74bc446cf746c05eaa913f3ac9708ad653ebb7d8e97b91b3dd3f2edeac5)
(br 73
(k 6 7 0x2a462a5c53bec3d58abf109669097a98aa1125669eaf110f62887a54fe1d23ed2a7f3157e12a7f3151eb5)
(br 64
(k 7 11 0x7bc3cbf21a3a62afb20218af740462bd61e13ae53d48ab15f65110966895729ea1f7153d58b411764559a7a8fb0977dc34f562a84315f619a3358afb8a8979155457e546b2fb86a120f70d455410ff097aad44290d5a88797671668852a5eaf1)
(br 163
(k 6 11 0x334e90c786a02669ee49dd2fb08d53898bd59a7bc3c7a84f91eb57492566bc42d45490dee3d48699a7abc516bf072a36123dd013d61e2d4f540417e47c9cc55092746c35f617f0d24acd3d5e25d)
(k 7 11 0x10105ac35ee11ae5808a119ab50b598aa4808a998a35eb0f1ca2ad9a27cbb62853a14f5334c5509151ee5fc34cd5a8f54049098e729013052b150bb3592a5fc351afb0e95a99a3a62a50c7497ea97abc440480aad1a3d5425a872bdc235cb0116a4c51546bd61e394cd31486a2a3d50d4555653a344288f639156690d455ea1154faec9762a847a9d22562ab57d91522a86bd5e25d)))))))))
(br 126
(br 133
(k 7 12 0x2fce925422c675f9274c52ec514b92a3618a4a9af2587857a564e3d4459274bb1483a567eb30af25cb79f83052ad787874acc599829593cac83a3616e7f9cc5b9fe4e2468a9669f166d7878cd57b44254c157860c9d562cc24d6725878973fcaf20292ade46e5113495013e8b33c466bec8d689133354211b0f107304815796695a4a20eaf27e46fb22a91a852ac7)
(br 115
(k 6 8 0xc146c3161e8d89529217662c58aaa44fe4a848913cc79a562a12724e92c524e92a4695a561eb32021498aa859a23687b0480c8c2edf6809431502ebce2a4952b87acd2ac7)
(k 7 12 0x9518e728b34abec688b3054a54cd9fb1cd77dc6c2bd521fda263c4c13f93a558f151823466239453acc508fa44d3d4952ac7259313044958f151ea3e92ab32e859c9ca4c54a98b3a4a7f2540c3c72909918d1394335a272897628d748cc14a9eb2b8787492a2fc9762aa44a8bb25d8ad1898c50a5a5e2615f2719a9729e1e17495226cd55b462aff)))
(br 102
(br 138
(k 7 11 0x43e2ef50638832bda31b7389114e5498f0f2ec5397663c6e2efb12a39d8a0b54a943271434fc3c54b9e4227c950e762aa44a94221ee762a062e15e8925493a16a163bcc25d8a04fcdd8a7acbc2564ef3908eb43c469565088d2867a2ac9f6288d102c57abce2e15e5081d64e7f0eeaf55b2da2ff)
(k 7 10 0x42c0eaa927ec511f4f8eb0ba2bfc798a91ee5595e817d893cac4fc5e172510b749a218e39d2368c3c0b5409fd1211e53c3da31792bc44a98b0910f2124aabe1690943242c513e5dc7c1237ba7dd3090bb43d3e3fc814bbce2ef5))
(br 122
(k 7 12 0x8fadca196625d1572c3c27a97c55ca2dc4553ec590bfc9fa1e4948fa1f5d59887c948d23e32c87c06468ad75cb0b04551e449154ac3d6a5d84b9d6878fb5d21e7892e5fa76162d411665c3e7b150e527d96972ed8a196f31d2e509f3967639596f71ca84bac1f6422d5cabb5b8b51ccf113e728e5658ff79a5c3968612a45c3e7b1513e7faec7b9d64857625cbb72add1b17)
(br 114
(k 7 12 0x7d42c156d10fe4b976c57d849da30f798c53445b8b37ddb6162dac513ab6b44236dae91e73d7fc84254c587815654b44c52e9e73d7d8d112f2dd1ac505bb44559764bb14bb3d7fc5416eeb3fc5bbcd8a1b409097dfec529d2e16a5bb15d60a2c591a35d30912f8a892bae16054becfa46c562e0f752e4a9d5744d96e4bd1b93cf64701)
(k 7 11 0x41cf31ef1742d3d254e90f39e8952a440a762f0120e41dfe0a925e7afb42e4a20f212ccf312e2ee0e59c5e12c5095468f34840fe957991b4c446c2603179e88789f5b92f5dbfc5496673bcc22ebb738bb0974f9765d7f82367f13e4aaec8b2ec5de73d1fe1fe90a7c2edfe958ba358b15)))))))
(br 70
(br 154
(br 121
(br 138
(br 102
(k 6 10 0xa09612be420e731c5ac5d1e81a4a544a89540ba4102e75595e43ca0a1f174fb1443d3e0ba7721e675781dd52af9385da1e9f8b8bb152af739134bc899075b17630a558ea1)
(k 7 11 0x97aa460a02952264bd13639414052a27c89b1e62a12627d89ea5ec778ae474857a24e960b94449d245c74a5c899d2d75c87dbfc7fc7c584c18f9d32721260a4274c5c809d260b9c4250222d0980982d74aad47385ca0445a862e2acaf728ff25e4f61e6713187a1cb72622ecfb2630f9ec5ca59f63f85d45b5c8bba53ec5))
(br 96
(k 6 9 0x404e90d784a545788990f84a62a123625e1eb9638638ab196b94bc3da2fd1a24488cadd36232891217fb447fba556e5)
(br 75
(k 7 11 0x3dc8f484e29540444e422427184ba40af38953318c90968844c853124e8bc25d2e51135492a3ed1f095848a998c3c47e5a4c61f136884c61f1f44d72fd053c5e7a204c7898b729c4fabe4247c84c5d0127f2110290c3d72203132544ac844b47fa7f2140ba552f50e274854bd5121fa1d32d11e74c5e12810717a8af74c852a09f8490f7eaac7eaa5a2cd)
(br 68
(k 7 11 0x9540457952e926245d0b43de207fa59769f176d10a5abd3e68ba612c50af5a8f713a54cc6322628ca9671534e984b9431ca5abcbb388c743c2858e579532f2569a11363a84a8a6290844d5e3ee7f2140aa5d2f5093c2d135790b43de2226485f6af0af899f6c743dea26e9f2d47a93e242714aabe12cd)
(br 61
(k 7 13 0x18efb1fa80a12e717250a3280a126f17250c3c7d8a987bfc2d6362e58e19a5cb9cfb3c5fa8088f848cd18eb912a63bd61f7107f2ed4e46dae2a58e425ee12b09334b915266bd61e810c7669ca789ea1a27aaa4b97e85da84739ae334c57baac35ce2b584cfc0fd3d4f2c753887b45561fa66b9cd711b3dc53c3dfad15090f14ec7315721eee50f78da2629c43a84b987bf487bd55331)
(k 7 11 0xf10f54f9ca639e231d5e7114ed111663ae42adca3dc1761eab68909464f126e22e2e7bc3d3ec50af39d9a728c5788a11e2b97e8c518a66a84b913e5096ae9848a90ee63abc548b963c3c378a9334ce15f211f6e9b88bb19cb712d89b1e82a17a844d8ea118eb91721751321ef750aa4cd3945486b18ecd508a12a61ef51178790f84b16626d))))))
(br 139
(br 116
(br 79
(k 7 13 0x1a24090938b14f11196289bb14b978c2c40b2c338c62e4a6fb0977a90b78a2c788cd25e124b454cfce57db1c9b97e4fe464dd0d7889fa63151123c4a99fbd5f71b1065f8f52d5f61eaa92d442916c5336463c479116152f57dcfcda0fb7aaa4cd4487abed2ef71ea1f66d5c99a212715a8cd6893f0e2b52e5e2eb)
(k 7 12 0x27ef55b8f73ad0ea90bf7baac19b214a9a23d5525aa5c2a56a62822542c71ee758f1232819faa5ea83078942fb8a84b982b5849273c4559430986863a84a97acac1e2a95a8c7067999232fe3646c8b9faa5ead70f773835cbf45cccf709584972975ac04073091a4e257c9a4258a11e6125c7b881212d14bb14405eec15594e345013d552e5))
(br 96
(k 4 5 0x12b15202e50957f93343e0243def0d)
(br 101
(k 7 11 0x256eb17e116a18ac3c29c978783150a4b8d154c65caf710f4b8759334bcac5fb947592e9f11e19a674f94e315430f22e57e4ad8447d352f0f4087b89f29e1e29d0f75a147293e3143c97eb987a5c8794ecd38bd42fdca1155fa2c1e5ea4797e979984c5168aa7c3ca9c2a51545afc3d4b93c88f5854d5fa5e1e25c54d35ef01)
(br 91
(k 7 10 0x13ef7404f105fbfcf71eef186a02b504bcaceb2edfe27dee4344fbdde2c51ee688ff3dd8a2474d80b947b9723dc3dd1336b1d422fcf73ac7589f2368191a14f14e88f2fc4fd3ec52e52e17f1b3ac75bdd130d648c837b8975f9e33f54890a26a12263c48390aa576f5)
(k 7 11 0xb52862a2d61afb04aaed421764853166c3c66bed4ef501c53af53354e3356af104c4eb87c35ee10e29dee0a7a8a04a15fc3498943157d853b3443887cc5ef0d7888127c5c97ea90bb35e4643454cc61e0da71205f621c793dccd78a9c5c9065389629d0229cbf3da85ea85)))))
(br 115
(br 126
(k 7 12 0x1ed42409d2a8b34b914557972c117222b4950835d0e07b8da1e1eb90b98dba5e2043985066bc6c3dee21170f43a842fc878dae6622bc21cf7988675cc3e02a904269274b04a94a93143d091453369221e63152624c63684a1ec1508285771b1313050f0f5cb1c408f111534c0421d4e5fcc55251443cc42fe6249d1b849b48d9165d9ee17e7baa4bb22e6222cbb849ed430d)
(k 7 11 0x5a88742c345090b15262f70cd878f721e1af118a3dc7bc6c8997e284d1404717b9d43c501359015f841bc4d1405ef4d86adc256028ab042e50945602344fb0ab68bfd8a11f44da2ab2a47b8a92bdf62a4ab7fa0c156812862a7fcad9a1093892b236d77890980ad61ae9))
(br 127
(br 85
(br 96
(k 5 6 0x3a5134bb4425e262029774889405ef0d1d23a434c051244d01485a2e5)
(br 116
(k 7 11 0x1edae8b10d2a4eeaf226396461dc7f0eeb515e404fea944bdc1cb215a884b958a18a9f4c43153f213884fcb491bf4e513e72d04629cb214087ba1257a66b58084ae46fd1093ab342269b99e4227d2384b1491a26e568a5c3458a3452166a1a2d60215301485caeb)
(k 6 10 0x66854c342fd52f53351533c3c2a5ea49e1a285018aabc86854d3602f71ea2052a274e211f35ea2815c9091234553f410a97b9165d9ed421af0f066a9cd7879ec226669ec7191a5da2fd)))
(br 58
(k 7 12 0xbf3dc316325fcbc509a280b2c9894268bf454931404a1368acbdd1210998a4280ad468add2e404d175ba47e9cac117e7b849ec30d65880b958230454b4445513a0a85fa21ab52848090d68aa5d35f1a2434a13447bc0596404d1285d2284e50bb388c5309429f142a91093de46d15b8953958217e32dee74cc4728b574c842a56f0107bb2d5248c975bb4468b04d34d)
(br 49
(k 7 11 0xf729e1f0d40435e1a72b044b90d60872cc5155f868a9c9d284658f6a9142c187bf46889772a3e40626202b58692b35e32e9142172712857e1c4950f6a18791f0fb4fa020e24bad5cb2116b0d0c54b95e31531345ee27dd7197487bc642bd4268d5475a7c7590d93cad0116a454eb57845afc9f2bd521fa7aaa450b354f0f658a110d4aabc3a61a22ad74aad5834d)
(k 7 10 0x4aa8501484426468cb4450a4268a02e925687a02cb1425c88ab5d2ac11422e4a145880ba4cb3052a136c5224c172853886b156f23688e521ecb3a4fd54d6421f0d1d2e5a890f2a484b966243c74b96421ca9d2a60229c72aa5a2434d13958269))))
(br 91
(k 7 10 0x1010d11faa93964ee912e75afc40642898a913e72abceb7490113eeb5fcec7e862bc501908fd13eeb31cd63c4fd3c88d9d6f5142fd5f872aa46293e54a5c5493eeb749d40b98d95e4bbf4ab9d2f5548c1274a97287aa1af13958e87)
(br 96
(k 5 8 0x65479d2e5578b56bc0410f0f6b956434e928487a555efd)
(br 116
(k 6 8 0x12b1d67ea7c3152e54b944052a335522d5cb2721a236f510650bf47ec055259d3726e8b3ac9fa6e974fafc4c50d344fd548a90e544ad64e2e52ed7)
(k 7 13 0x17ef53c42a49f5f9e275a148d86719a978784f8c54b84ba7d9b0f78927262a692f0f80b2c8784fa1ea12e58e08ba3afcaf17243d52d7172c72f83899aaf1965f92aa901d64f133355e1d4579dc57c9d7e44c952fdae3349544d8ea117e6b98eb93685f92aaf1015f92aa909faaf1f08738c3d3e6bae52efd))))))))
(br 121
(br 91
(k 6 8 0x24254ba427e2e465a2c509f2a56b151155488aa858e1831968bf40979fba46592e5dc853e22690a2aa163bd47a9a274842dd32118a74c256a25d1511f4db0632e5)
(br 127
(k 7 13 0x12a972a642e940445e12c516a45e02284c529a4ba5612cd0bb12ab51429e8ab1565da7d8a80b362e183192e45252a50b36431506bccc27ca78a92a66c3c2556a3a572970a8974cd4f92abb8b85d27e3352ee990bd4989134665644c2ecf64b9831968bf4879317e85aba6123a4a6b44c19084bd5657b162ae5)
(br 163
(k 7 10 0x11e6ba550121254ba4c51e2808f72bcc784b34988af608c1908e984b946ba2e45ce58789d2e49685d3a512a163bd48ca4e87855552c725e85a2632e1ed121ee5988d110f4baa47a8cb98abe7e3dcd731c425194aabd82fd)
(br 181
(k 7 13 0x3f4f5395151ca491fa8a8f772b04728f519b1563a3c84a025a98a7e9ca47c90c3dea4f463b34669eb218aa7c62a2a7a99a41c90c3c90a32f71764b98e8f242668c57b99c8a98a7a99a35a68cd10f63bd4e5248c539463bd5d243cf77e90735d1518e7bbf43dd5ee5609bc8099a62887a7e957e897484d743c89a1ec77a84bb3483c84242a17ab1e2a183214543ed0e4bc7c14f31a5a430f3ddca5d)
(br 55
(k 7 13 0x25a60c9c60a7f0b4bad4a70e93f5962e982af1ee6b850974c157a2c8a9ea3d5d245487bd4ba7ea7c3dd0f7eb4474a1224ea18a8b905d44a85ea182a125a957eb1c84a3229cf60d190c3c90c7d194ba2a2bd82e5)
(k 7 10 0x454f51eb211fad10957e8cd8a842cfb2e82ea862aaf7ab1c306328a9ea84b94809094056a629097291f0bb0f10b8f85d87a5dea7e92f3347ac8463a3cfd0f5639ca909762a9f2025a919629097293d13ec53343358a80974c18a866d353f13e5594e42cab29cbb1521e9f8cd16a23d565d99a5deb17))))))
(br 139
(br 122
(k 7 10 0x2ec2858f2f0a1639d65dd84729d60b975a7dee3dc8aa858e0daa15dd348a8b23dd0f39459ba8b5116cd1022fcf72ca5e9a43ceb454254bf8793380a5ec2cb16a284e625a9f7892b0bf48cab7b98e75a7d9a4ac206123ae421e65a3ed0b2dccb9fa7c309214fd2d62b952ee9)
(k 7 13 0x60ae484ba412b4d809962024fad5d2cd20e27d6e1d65dc1cb7848ab0d17b883bc4f70c30996a7dd2c51f62fcb58089f0954b89f4049547ad60e286ff14d66c05962130105dbfd3ec55b983150b5808f72c209abfa6c056e115b08bf3de9b0165919608a396f5f20cc549d33262f70a77d84bc7dff2140425d565ac25d2e5))
(br 127
(br 85
(k 6 10 0x90bd42bd0f90c5425dcac124212f2b3444ac859a25cd115e4b99b216293312f217a84bc2442d2f2172ba435d427492a284a2994f51765792e95958e9728651d2e50d725cea49cbb25cca4ac65a2fd)
(k 7 11 0xa39ae87a32fd1d23a5ea12e2bd82957ecac668879762ee4e35cb729c9795c65fad11824244ac3dfa47dd2e51197e8953362a1d232d2af50a12a4ea7a85392f194abf6560b94fb1474b3432d8a304b75d93d8785395ecdaac56423a4c50cd3dc5da5632fd688d10eb5f9ee7a9a24558ab73042d61684ba5cb4d))
(k 7 14 0x41c68adde274b143460274b3413f3ad3f079098f1516e7488acbc5cd358ef50f56584565ef525f015b84652aaf6083ad1f0929a60c9c31612b735dd2e50b75f866a26af0eebf41c98add424a82dceb55255d221e19d7e6b8bf5b8bf25cd72dccaa910f4b9ae959590711b83982d72dda225cd724eaf246b7728d1143491a22bc8f4acd750c4c60a558efd)))))
(br 121
(br 102
(br 138
(k 6 9 0x16a7e8ab117599e48b9ceb5a48e774a547d857a555649d175a9cec515e2be1e43caf7388f14c4595eab56c9a49c43d52e71f687b1d0621ec78984ba3c4b9ed2aa1)
(br 89
(k 6 10 0x3c4f51ea31de30b24e2858e28636fd0b55789525ca1639177bc244e4a0bdd2a52493a55422843dcaf9e89f54e929516b25848a13147ba4e25c38bdd57257892518e4ba5457a85eb0f)
(k 7 13 0xc53d4e927c9b136a909f2bdd27e8ab848af7aa845a8ab7b8fd16a50c25ce639ec12af557831dea25612af7d909739e256cf142444d5e226afadbd5424256a891a22ac8f3ed2a27a49c17e7b17479f6955a93f21e93a2f4d22f5b508424f75595e9508fd0d2aa17e8508b592c3de256ca90af9087baacaf84a55d243c4b55e549427715e22f3f54bedea97)))
(br 126
(k 7 13 0x4b8f27dae43ece72ac47e2632cf2975c8b321eb921ef50f74b93e3dd670950a140a5c264eb38089735c60825b4384c3d134ba9c558f74b90f78acda21f64b9672d097599e5ea12e59c249f966f550a745597618eb98a84fe1e43d56d1202689a48fa1ef52021ef2d6891349d430927e84ae52e2ac84b9c43dea84a5c2730f7aa12a112eb95991f1ea5cc3ca4a125cb9d8295)
(br 78
(k 7 11 0x45c59c3c1f6978c88910f4fd2e9515eb392c240e73de4a38c252e3dd2759c0485843db61ec50b54485aa2425d56d18490f3dd092135b8cb945095631d1b52df635d170e53ee42ff4b8af2ac8ba5c63bec9294b5392b0f598c715efb166153217d8fb96a5c1f69757a867e27a9709787aad82f5)
(br 90
(k 7 14 0x2134d47845ce2318d73dd173fc2484cb47892584cfc4264a5087fa1ee55c92d45d2b4d4b85b61f251ef01598956090122684a840be41a7e7a89b14578434252e46caf629172928091b9ed644f62f093fa562a5d10f4791221e975c887c95e228489b14b98a9152e6021c501112809729724a1c5729f0f74fab66ba86126d)
(k 7 9 0x8ca5ca912ec110f21f0936a842bc57a5d422329760857acc2d83d319f69704bba55e25d66c196a543d65a2ac97174559b5720f52161ea714eab2322be5a9760b94224b38c84fc5d0b0a9369670f7885784f95e6d549672d7a857a55133a4a09e22bd425d0e9789426d10f36ae62ac5)))))
(br 139
(br 102
(k 7 9 0x2cc5fbc4b517e4fa8443cf50e2fb508f50bb3ec58d570f5abc64a8f21e43dee13f0f3de121ee27d0f4baadeacb047a5d2a08f3aa5d564b44b97f415493f23cff5084baac4fd564fd7ea91e254a853ee9)
(br 78
(k 7 13 0x1e43d57ef10bf7aa844b5191eeb51397fa847bafc978977b97ef1868f70d793bc58a2fc5f93f46d433d7a880afdcab716a2728c95987c348cb95ee14e4f97f0d7f85ac348790f91b96022ac91afc9e943315ca977ab2c16a107098cbde1a2ac9ea5deac1)
(br 90
(k 7 11 0x3ed1516ef1628979f67bbc64a143092e519968759827dc647dc5465983091155b997019e9747d912629723ecb98a8486dac50bf7d9ef257893d848972cccb809b4739ee2849539d7e43c97ab2fb17ef112b1b478eb12f1327e8dafc4fbdd6e21eff14d5fbdceb10f44dee97658ff09787bdd830d)
(br 98
(k 7 10 0x4b5191f7151191fe7bcb552090cb52efb5cba443d1e5b87baa5d216e8da421f69f74db4da96bc41175d21443d96972e87ba36a13684badc4b890a269754b2c0e54b845a0c7da5d3f3f54ba65af50b732e5a8c8bf23cb77884592f593d5430d)
(k 7 9 0xf72ec9712ec117e435e21e487a5d7221e970a723e1eab608f713e6bcfc7badc21f3d36a1b1b508851969708dacd0a4ba84c14abd411ef55589714e1e53e4652e5d05b9e53e2dc9f94ee94b9b5724648c97474cb552e5)))))
(br 115
(br 126
(k 7 10 0x1e284ba443612a12a23a5423c8a18da12b91090ea5590ef186853c8c1570f84ace021566bc25429d1d218c871498aaad42cd04ec352e8a98215e7bc04d72130f598c121e47acccd3a8bb17257a5cc112e57a3eb34390f3dc5d95e1eccd4bc355695)
(k 7 10 0x9784ba44ac93c04b6a12755ba74284958a84ec96122ccb780844d2e25566456368f080a7497319093aade1ab50454b347c3de24ec21e367fa3c8d9fe7bade1a0bb8abecff74b145a9e222afb07b86bc63612e8aa5431884a2a635da843a9f61d5fea9086a552e2bcbb8aaadd2cd))
(br 127
(br 85
(k 7 11 0x10d18a66d344ec8ccf0f1ea868c544abc3d8f544bdc25c957a8b97292d6287b9eceb0fb4aa5d9ae90539ee9d2d61a0b996bd5cac1172344952e4f2254b9306aa1ae7b4554225425caf4a9946897212e95749e44f94e3da86462e4868c17aa744ba565a1eaa11a250a7491a2a3a48f4ba5682fd)
(br 58
(k 7 11 0xb91ea25cbf66aa4a109d2a52e25d42fd0b505fc9cf786a84da2d4cd4491908f5ac35d6cb12e4b4fd4a93a5ab04274c54b84b5caa91ea9d5f893a130d3d4891ea314f58ca5d42465012727b8f75fc356ab7)
(br 166
(k 6 9 0x2542fe1a9d1726693a628bf182974acb44a85bc253a3d4b962c647e8b73f53a1fa974a98a3f487b2d9aa10f786832d7f0d5b886a5582b5)
(k 7 11 0x50b14809ca9d2122fe1ab50f59f8c521ab575b2c868a166ba42a466a861efd10d2744acb52e4356ac107aaa4b94b8971766b9ed422a4a123e8cd0c50a3c538bf46552334f5509edd20fd1ea57c352a4ea5c86ad5823ac3ae32834043acc1578c153c3d9639486b14809ca9d1ca50d3986ad56f5f))))
(br 85
(k 6 12 0xa133bf43956a6293a669821cb21335963d4cd2e4a199666972957ea5c1dcfb7e84bad4cb3044a99afd8790132c508974abf4c193abc3d596314cd74afc7482ce5e11e974ac3dfad7)
(br 67
(k 7 10 0xaf1525c90f608b92bcc14abd42dc3ca7c5ba5d7254b944bc4355f2743de22bceb43d1b0af5bcb5eac50bf658e55b9829d1963c42cccefb15250afdd2cd0af59880c9de223ec709559abdf612d3eeaf1f072d3d1f5b8952cd5f274b89530441942a90cd50860a5c57a852ab30a142ae61efd)
(br 58
(k 7 14 0x534cd16a8f32cfd0c190884bf52a66a5c62880cbd6a274a102dc3d2723d2e957e9131e27acbc78b35960e54bbd4fd60abc27cb37a880ad4c53d51e19af10da4bbd59614154b35d2bf1821f69511f43cfb4aacc7aaa4255137aa12a17eb1c5f8b547982748fb166a17eb5c097939d6b50e94bb960218a12f2786d65e2212a17e85ca8463c4ce92362a49d75afdeab7)
(br 49
(k 7 11 0x3d5094abf43a5ea32cc119afd87866bc44e90f4abf64eaf09d284b97e8fd66b1c7eb5c7a9d6314cd74afc28460ad4f19398e3a4cb5f8c13f51b6bcec669fa3d5823f49099a25d2b0f21e78c9d5e3f49d39450b358e2a4255fa62a84b56b884ad4809eacb0a962ba57f4d)
(k 6 11 0x13e72a5c78862996cd338b58089772c9c405427896ab712e5b8b52a49d3385ac9e0222b3725ceb4fafc3f4cd4f8b972b1c5a9f646d7ed7))))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [97] [106, 94, 100] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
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
