import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1`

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

def rootR116 : Nat := 0x101080000000000000000000000000
def rootB116 : Nat := 0x20000000000000000000000000fe000000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 108 ∨ x.val = 116 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 < x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 130
(br 94
(br 117
(br 95
(k 8 13 0x1094693446916b908b42a0c2f8e26b88b41842c9c43d2b8488545a5d724241cdae8b5ba6c4692343d0921f1b2ce26e4a28691a6e1f3f429230b123646831ff1d2362349f9a647011365b89b2c485a1c3d16a70fa468891c48d45891a2d1b27e94a365712761bc4389cd0a9f1361550f0fa9fa8830d5380a1ea7155a9a569b0e661a7e361025bcbc9ba1e4b12397a7d161728d27c18e8e4d51110f2321a6c47523258f12e53e8b0b91c53ec39faa4388b795884c8c63878716b8a195278c3d1d35c17d6243d1d78d9516071a8c8caca8a8ed0c53a4a29d25a1a670d071a886bc6c4594f0fa184fa9e4f5339833c8c91d44103654590f48d4f4324b0b49d069d083406462de5654c9f24a84c8c3ea4a84cae8e28e7116f2323b0b9f9091e238c744751a22d0b0124685a0e6e20238a348514e92a0453a764ea3)
(br 77
(k 9 15 0x13e79c6c9290d495064fc9c1cc8d94ea6495e70f0fa4587d13e8b236939274fe4648d3f87a9d1a14f2307745a46ff123538a3c364b0f27e5453f3e8609464ea4b3f53c9d061845d9f4a721e85abc1654e9d0f3979254b52f87a2d2f4308d93878a36462a69fc9c4591a2d8df1b12d938a4c6cee25d162353e49c46a9cb79fc8e0249c1f48b9fc8c9fa4e91a345253f8da464053f939bde74f20229c46e6b097988da5246d0a4ea9d098790d1633524a424af9aaa35309d94a368694729ea70f0bb96953406364ec9c5b87f274298f6a98787b28cb7808929c49d7990d16ed55dcfcde2224096e54e8e4361eaf0409455ccbde62e61f090b1879e69d4b85461b2525229e1b0f14e494a786c9c514d5a092384a662230d3564b3f41c4c1ff4b16d2320c506870f24b4710991a1f573b87987db386f87a4aaf10679a2c7f9aa5c9452e4ff9ac2445892d0ca69d4b8878be999bc8d9f496a364e84e9bd83259383d08bada52610c21e6af28c38a747a274c19386aa25766f0633cd5e458d52e6122053a975bcac3b89d4252e4ad3f2263564a54647474192346d3e27eb9246ff10a195531b809451832922691b54948876acfc25e46ff10e4252f2f5dbec4264693a4a2929fa1229e7353c8d274ae8a48d272132b0df254e90f48c858a791d0d2b09d918544cb5348e1f259492716f2304bd4e4e0a76b2de46a71532764e4fe47258687996ca1c3c53c8ca494f9c89d939be36d7)
(k 9 15 0x1867923497061cdd45578459e54b3510b99860a9448ca6b1618a8c2e4a2c432a8e2e187431862a94b3508a9b93b2795a0c4b95e15e83216bb998a3a4e83222979285791154546838bc4c30d5e4f8b113e719a841abc8da7d1afb13e2752e1869722caf08d4ba7e6a25cc313a931e68b5489d116a95b89d21248d168ba7a9712585a2eaf05799c4f9dc97a1846abc8ba7c9b8fe979a89d93cad06274af16e2a4ee931e6809432a492a030b3ba5c13a7745d5e1ec7d26a45e16534ba0e2612b4bcd4579014b93e8d13e25e02a97dae41e4418f33cd9d3f09d60c5e7a22c8928a7752489a1e3fe3a9284e9dc8991cfc27e4694a3a790f64f8733c47991b4fa14823cc832a8833cc8da7e8a22c855ccd41e53e183171063ca7e7a1e44ea0d13273888dcf47721e531121dc45cf689898c328e7e6f22e29e7b899160827b4ea5d522477110e20cf39b8e3350f348d37788e3510f6419233fd8743106204f649a248e891a26832470111b9bbce6a46cff0be45a7f23a191b48c833cc0d2f191a3701a89232269bd447fa47438794d1a274518814e873449bc3d913a09e68e9e4b89121e31d43c4fd1d91c04f329a356ea7079a2c92a2e83086a34c24ad76935790b0debb24c5b90a8b5288324e9324e2e4e6b74e90b22f271165462e7110d2e5268d22e834f88b1130949c3c93a247354ae127f21e2bcfa4dd132e61243d168d0a6106af3e848ec3378489ad0d170b4b8932743c851507274d5127112646d232473550ca68d1020e679448734e91745add4ed7)))
(br 125
(k 9 15 0x12b404ff0892c5865c88093ec32e51a30c95a02b95492b40413b13798b980cfd369717244cc32e51a4ac9f12b014d8c326d52c7172405fe8b8b93ce2625697c4479c7c639e7134d831e26f32270154abc22586246ff1679f98f134d86394c31e268f54aec125a384ec967f134b8c311f136395e17297060c7d2361b1c47e8a45ca9b1abd3e081a9c7c4d63e214608c295a2b0c978893466e51d374798f135dbf4222675c8c724c8b7f88fa0e85abc0c64dd1d2e63c4c48d1145aa2ff4190b20e8ca9c9fa6ca7ae4234a911b354593591a22ff7984091f4a912fd42ca920e9b08325d6225d5e1830b5295211f3f28f29354c74dc4c5485f10e8b18e43d4536ff5dccc2145caa4ce26ab315239a4a1e48d45ae4578c7308389e48d39853ea2710e2bf2350a2fd52c34f84f8c324d5e8d0b35791630549399133fd0a9b11745a5a554a5618a9a7e26d8f518992d7faa6022e4a52bc2bca2a6aa739c64579865ca3429d0a9b0c75c8af4d89b30c8d53aa5e610e83a5454cdc21c794a91e1253bd8c871bd36c30af1e52a2cd4a21d524fc37d1cc74dc4c2bd2a21d4a5482c4ca874dbfd771b2321aa58c646aa6e4a4649d29c9b6383b8ceaf31c20d3624a4ea0e3213657a4a8385a5e5648c5c8448fb232e45ca0cc39fa5c9ba56af153137638fa5691b1c22cc6184d12fdfa4d8c30732be6e9346c6d3e13e538a74d9cc26cee42e6e4648d3fc46cdd4e8b2ae4bd4eaf26e4f93a29d1ac714a46892ccc26b63898d592cfd3612fa589b9996c4da76324652585a5de6162971123ea7c4f9374447ea168152acc4fa3c205aa4386ad9d2e1f46aa148725e8e63a6d7709)
(br 121
(br 77
(k 9 16 0x22c6191c2de3a93c3c41cb745c8c9596e53d2b9383ec9d0f8396c2668dce48394ea32bdfe22d6e1025ba8c93a3653889c9e12af2393f16e83ccc6bc6c10313518611f55f272d92726a95a7ea323629ea7172b741e663c4b91e25cade7e8b91884a0445ae42de3af12271b08b3468689bfe1e8d0a32ee5a28e564d46a9e32b2ee4655c2bc9d53d1c5254f9cb5e3615557d3c5d8af2954e5bc7c9195e45c1e66152789139c89c9c495a476745976771e25dade7e3fc282f18fa0f1d2a6544d19f83997753a09410e3519cc4e1e59c53d1a16c44ace8229e7f2ed8735022c069e8f8546e71b1aabb89cfc0c238a341c672812268935d5e53c5462692ce5464951f24a80b5c57c4ce64043e90244c4d775324a495395194f0fb3924a89a255f2b939bc8f90995883c8d1f4ad4641c8f8ff83a2c8f93983abe6617261116851aa4ece448d165bbc67e2128ea744e849686999cd3957916b923e2bc8ba1bc44752da1a26ff8787893a7f08a388929c53a2741857339998b6af1434f8c1346ce0ed426fac1a99cc54525a9a7e24b3995a8e4e8306f1ac921aca254c93cacd22667754c2e5458fa2c93cacc21394b6a654caf93a7f1327e4264f2b2d893b5c6a8f196a8a1ab2530e021848b5cc7c344eda9a8a5c94554cb984c4ec62dc5b9f4c11ae8b0b99593f0fb2789c261647c476868fa270f0592263f3323ea1a2692c9c1734347d1644e123564b3f0b912a8b495099f9093b525938b999cad3a97)
(br 107
(k 7 12 0x12b47c475134682e65689a351942e121fc45a367e972264e81ee971342c4e90b2dc8d5ccae12af09f1cc970fe27c8d0e29d5792e7b15e4b84f92f379f839a7c976896e9612e812943089761cd44fb461623c27d27371669d0f64993a0b6931ec499bd72af07d23c9d8987b4a87b30d7223c9d2e64a9795c9c4f89d2355e0f246a9c234892da7d8614a57a2457a549d12533a15664650b26a6f13e53a35171b)
(br 92
(k 8 11 0x24cb308f29cb38d99c274651ec479070b9389b95393a3ca78d9cc4f89f10641cf69d9389d27c8da9d1a5b89f226838469de569311a46c9d3da3d52c70a71bd1a59883d2d1b037c9d672b49850e4e1de260b72783d2c2364e9296f2b24e8396f0b41abc89889c249ec9cd644d1f3d893d86161ac8493542e26939876707b20c6b93c942167d41ade569721e4bd2313d7fc3e8614f334bd2346e9e2dc8dd3c91a3761109928b742e3a91854d25358d9de6e29f3f2f65ba9f3316e388d30f14f1b8f90f247338394b0ff4687754a173f11d418beb2a72222789de9f3311a8596f0926a54c6e568b)
(k 9 16 0x8d93731d76a90be41a0e5452742ca9c6493cac96c1d1e5145bcb51b68a8c3d9498da9c20e6e0be41a8e2621627e4ea313e89aec89a569747851917375389f08351c4c20d6227d1113ed123288ac66e8f1274e88cd2c8b26b1b9ba9ce709046a2d6222c45a0c5d9161a4c19597d4625da21cc5ba5c8d9093b449cbe7d95a8ca985ba4e8e92734cde7ebb1464b9525ba2d1e18f4b13a87c6c50c544d28d25c839991d4de1e1e48ca3468a3283a6e83a588d8da2d4eff2564ac959a2a3051a0da2b32ee4e25c4bb463222c972ecd112e23d4619c68a8d662cd7727a984794e9717713177279784dce68dcd420da3191da538f11e32b46da3274f91b3049596653bc4224fe20d462325bd2d1610647cac8b4bb463a1e27d1e28b28a60c244dc788e71d44c19e6b2741b4616a525a25e8a5da5612ebb898bb06fa2a2e0e24f2511fa2a2c1f52593c2d06234469c4a9a7424cde4683d9e2389bd3b1b013343d02831e686632a47fa36f211b0f23e8338a2d4e11b889e41fca78da246aa36710839bca71e976811120e29d254893788946d4f2723a29e4ef159abc13741a5d4a46c83bc53e1e30751815d472702fcdd465798e4bc4c4f8711fe8d1bd5e0ff95ccd2e7718e4b546579191bd2d45c1c9b8b125683abd0b9990b4964e834a88325c1f4851e66e85895bc46f3881dbfd1aa301ce6f1b49ce24191a9f24e0d2a325c958f19fa367f22e6e25e16a547849d37a5a8c9b8a7c9c8ccde96c729628caf31ce27b1534d52537863cd66f1b538af0a52548b9bc6c354852544dcca479e2a53f8950de8957c9d66c3))))
(br 133
(br 97
(k 8 14 0x972a449d3e20c9b28caa28c71041b06869509720d3e89042aecd743ac4a91122a4a338afe8a13689234b123611ec1344bf9ba7e12136254792353e7f13e6ba2c428f2975ccd4116835881dd0ab92552e49c4051a43a0e8b0695ca5cbb4d819c8dc057e872369b91b809015ca355209734a544390146a6c1c49ba4f0146afd462cc6ba3445afc4291d469355454593c3449dae4dda2732e48ea8a234795c89b514faf14fc8c9588f9ba3625d7223d1b808418bb4acd73ca549b139458e6214959a52e8f6093309b9cd1f276890110ab913e4189f5c9e44189ccde7e4e62e4e545959a5e2a5)
(k 9 17 0x49d0944c1f64f011723ba130f1161294cd170757a268487b41e4e8324e1ce1e458971cc50e4a93a0d5ed71013464e6b88ba286129e8b5c8892fe133510f13f2713ed739827e7ef11af25424fe212525398ea34a2a128ea1c8ec1d16475251f45263a8b0a66a973094bc8c475162148794d060832e5174311701116c1256899ae80a3c8ea268496753e6635e1e534ba9443ce61847d0c11b46195c252e2026ba04809ae8d10243d5749ca2986563447d1867e835790135ca5a66ab8f1878f128a619fa0d16b708da4e9d6b8533454a21e5310f4e93e41c2427e4e879aed1398879ae43d4b1714a0ca9d588d72930f40c2408993a0d4ad13f840c2420d4ad15784fcaf41d145b823d0734a0c789e54b1d1374fd064de1f090bf8d8812961ed745acc2cc2960e5ba0d160ce2960e5ba0cfa1a283a6c54936b7039b04f14da963a16e9b057a0e0e478834d9f49b883a0d2a4db464e2dc5055193c945166a09fa0d029b5b94b3315e4db46260ce8da94b71534d8810a6b118240a952f2509587840c7d3743d062952e8b1354196249d36d16b8b3294409aa5b94a831025252544c91a56d54d91e9784aec4dc99c1d062cc92a6c418d2d10bb27f0116f2b4d9f49ca024954595895a0da2a593899907459a292a6c609e20d28368a941e2714d88d68ade3a16e9b24f2508f52c5c5454a5b8bb2830124aa2aa283939f42363a5d89bccd3f2a32741b4626176296568f0d19bacc49c979591347d769b0c240afc93a265163e0d59fadd1755d27959194ac3eb44bf9ba0e12a3))
(br 127
(k 9 14 0x5ba0c974fc20d4ec723a29e031b0c72de3a0711855eb741ccc4ce3a52499d465a0d1469624ad6e8dd245bd2c3ea3747948c74ac6096b2988d8d96ea79cc3c608b7538a7808c72dd0617c2fa3e5612b4065b4b4fc8e907334d92b10145c1c95895c5e028f0718e8c718e8b80a6c0693e9bc8d8085b47448d1b0145a9c4ad1d3889b11a6980afe36a318e2bc80a8c6b9065196e9614b96b1d3f13f4b93f24f015188d20c34c058f2309731e3b334d9072fc9b19c19d6252a0c96c045891e5f89b19e3a2c4a520e9b41ccd162b64494353ce2a714ebf17e478c74d84dc1cbf45c7450e5a2a67a28ca99c9394593d17f398b88d1365faa6930114e4d8a545b5e3612b1731c26d8e57d9c20d5e23cbf5186bcd519528639146b98e714d867405528b95b0c4185ba262de6e834b876986a56b88393741d46529e46ba5c619a230cd191861c9e563f45298e66834a93744c466273f4ac22d0a3e8974aac408b9ba573337aa51e0c236adc6f112588893791483a6621f4916e834065611e9731d078996c3464641e661273389a1d36bb)
(k 9 15 0x2744293a9b12a52a8650481345fa54c1cea66f4dc6c2549d26c7a26d0a5042549d5c9ee4f2b136a190d205265992916f0d918b32549b8daec4994e16d1b528b14ad3f0b74b4b838a7406f3dc9c464df1b4e9cc9584e9ee4e2549d8d9fc95889256361c4930e29d3dabd6616e8920476986688f2951fa10a4a9fd62970fe5b91b378c1928817693746d86a55dc4c8d95e638af28260b1c8d8fe51c94a7353578b14e9be1e3049d21e7f06149e5624e94a730fa9abc43d4e4e666c741876c9c2949b8ea2c49d4a2dcfa26c5ba9cd18e94146c4acc748cfb2d8089b1ed2325663add0713518b90ed3fb5c76a6c8b1361da68c3cfe5188ca4f4b26d5f132661fc27485769a245b5e1e43cf1579410b93f9472d08122682af15ed193cac688a50ed3fae47890137abc2749b379da68b5c921ae225374129c54e82ed14ad18791d10ad745c6d661f4d12260a2a3ad159a4c4668a24cb393a555e44c59a55ae23a6ba2c4abb54a790b12dd5e475363448694aed9386bb46464acc70ae4789b40bb42c52ad1898b726c6094a0be32d15294355f2714a2c5fa2bca55b8c74dc4e66835d886aa7274cc91a029b4ac9c9063d92d49ca9959331532d08541b0536c7256af14a26cfa49cf207e994d54aabc9b0ca78a9506bb27a9c8fd17642a6c5faa6923f4a98b88f24c47936c713e37abc3caec2ed0135e92a28a4901a99bcbf9cdf4931b28a2ecaca34a99682ed3654cb412b3963bf6462fcb94ac5894a4e536830a526d06bb9989b1365b1766b9e491a34338a9809ae6f14610a714f8d74d89f40552bf8da2d8707))))))
(br 104
(br 82
(br 87
(k 8 12 0x41c465274192783823b3793c1d672b21e3fe3a2cdae2cc7fb0d1d958d712244c7557130a741d8655837c744592744b5d671b1272a61e22ea98c60933d95c9d06cb2364ad358a841d54a6cae321869127d52fb12b7883c5072b35d5630cb332c658cb408e68336851996418f1a6cac418e70f35cfa564b32dc41a8ccb11222469419cc439220ceb332d42174cb1cd07291ae1673737c6c147375992b07d51cdd06f108ba6e5ba0d221965b8bb590df4144aae3b0b)
(br 96
(k 8 12 0x2167d9e74b2567d91d79a5c8991d9b93747616a30977d894c76171520e7f92a23a799dca72de960be831071526e83907a991d8b9cd461371d106538ff1cd3665bcc46bed2f3311a4d895c1c4dbfd86253130e6a712a12e4fa05072b0694b87f7f883474e69b7984748d4bbcd961e67313741d3495a6e1472b35e821e66bd76528d09ba0ce628ca09670da46d766e7347c76172708d22cee3ecab3f88b1f6559fc41d3e1dde622dae8d9b8f329d0745c619464db5cb635c0e68facc76171b2524f51644d251e689ca435d0b1b286ff4d84ba35965051d42d570f)
(br 97
(k 8 13 0x455090d745de223b1709aa33377988bcdd2b7fa5e134b1e63c43ccee47cde160a926e46ff3cc23cea84bed2e3ccd751cfc9b91d518ab4ac9b11faba6e8b7f84192a8b8382da96419e2774dc41c1c83a8c45a564d88f47d3765a5de73312e5192b8389b4accb7f878acc73226a316612e4fcdd065b1e284cac84a6c226b199c9bc252ecb7987332c39a0c1f48f51884a0c8f3fcdc1cc36d76a233a7f291069bbc617271377984596c45cddae1f649d3783a7c9bbcc4a5352d87d1fc8b9bb5d1a122fb05b42b5c23d0a9393739bce7a58c83a7c93bccd71377988d1fdaf3f0ce3f9661ae7f9bcadda1cca723ca31469b14635d168d24e7f8896b9fc4f5964dde61666f83aa49b87f24a9bd662e35d15a4c2e3b1b)
(k 9 15 0x29649e569712efb07d4f8a707346a5de68b12e1e61b5fe979983fde67f1e673938a98d8733ec4bbcd1e9b23627e1e2368f54846bccff1ff0f45b2c11b1b838aecac9392795a3441d374188f3e87323d1b1d85826a0ca5a66939f493a1235e368d79a8c46825c4194e8bb8bfe3a4ac9b07f25ca987aae261170f658a91cc7f10f1064dc74d7a5a2c4888d2ae5607d2c9232923e8bbc442512ab8ea8e164cd6319623e57090fe1652e4d9473f0de4b8ff2530f4cc9bbc6968b06ba4f3f4193f358a395936658cb12b20ced465fe6bd2d168d1273f895a7e8d5189fa568326d2e0a29cd0646d2d16b107328c6ba2e6e0e70f27f279489b8a1a0e7f1d78c2de6b71f685a662167f938fb42d3312979929858e7271297988b9599649cd785c3c859e29984dde6859fe4f4d369232ad1b08587a361b45893e8307f36c6e4ef32668dbee7a0811ccab8988b136812adaf0f0fe22552428856bc6dda42c4494b3c4730e70b2ad230f047cad4b79909858f31099bc2c73216f12ae1e7f073268de58c7989bade173f21709329e2a30ab87878bcc478651bc2eaad6e2ddaf0b41e968b1e63994628d3641c93bccfe4dc89a93075493f055a462e4de7f590bf410d7459234985c6e3ab3))))
(br 74
(br 93
(k 9 15 0x10b3d454bfc42d072709baadaf15142588949197fabcd231cd73d4478f363c9c504c31a64effa69b441d867f91b31cff42e2635c7925e5e106871ae41c2e52217294645252989c54899ae3cc6e6e2171341c6592e4fd063ccde4e0b13692b32d073ce8b271f69390b6bc569a3cd0b1f64de164dd2989c547d8a9838a926e262a5fe44e1733094c2dae206267fc3c40840abcb142d0631c81508cb27cf327ae9f4043c7c9acdcbb596189727ec721c17553378984dc7dea4dc9ac7c4dbd49b98f1313e18e9bc952e2054327798f51631306561aa4285e610723b396b44461d654195c9e0e17523163070ff136bcb41357dcde36839371374f95e26e47b0d422bd0707938fb41c79a4e4dc3dea15e3d543290f250c6c204fe24d5e54cdc4dd3f9aaae262871b0aba1a470f1464dcff136b9132530f26b1b20f271e665895d053f4d637197fbb41271b42c9b881a2bed5e41d0b0c32e89b34887d4c93c2d02af107939530ce8131e2648dfeb141847d8689becff4b84bdf6c323e978739b93785c4c89a6eff2860f634d1d2f25e96d9c9aa5e2be3e9bd4e2624b592b33585b5d56fd)
(k 9 14 0x9379bfc46c4c20d134cdea09b99bb419e6687a368d3f5feab1961b44dcb5e63d4d702ac4c83c6dae8d51b0441dae27c8db5c93846a4ea311a9731e5a26f2d18e8d8dbcd4e1f6c722d1b0de0fb63cfc8b1371b3a8a72ea44235169f8aca233705d89a22c796831d3729dda6f14e8d8dbcd520ea9713e4b5224b5374fd06c71fb0b23614e47a466631d06ff07e91b3f51848bf636d755b0c25de63cccb2ac1e72d4ba6e260c79f9168da5b2b1064bbcd8623693a3432cf3b688313665c3eba7d11332d0687bf5fe1361fd972743c27df68787f22c26d0291a5de72d7a8c311b619fc24ef396a5daeb10de5586935c4a61e9b1aeab898834ac8d92795c1d861174ae4e8312ba0a530f6589992d95a0c5590610e4197586911458a88326e5a31c731571b58dfa9f7d88a93793a0c8aaac256c3379b4418a32ba8340878cacde7d24e5653e1748148a1e6bbf616af))
(br 70
(br 88
(k 8 13 0x518f34dc4cc310f24ef39e893b2c8dbcedaff11b618fe44c89c9c91a0f1b51b5c7998616ea92564b5e6a38987f22c79996a97f841e4e26f4748e36a36b9f48d936559960c7968d78dd264626ccb1524d9161cd470b12d518e66591627ea325c8b948899ad2b22d8ef35b8ab2664cd8649d96283335599c25d864d8972a5573f2668b19654ce694a931b7fc7419d073cd4630cfb3cd2e0e655c2cf31e655bfd1610620ccf0b26c48cb751936f315151b2e4e26c39aaccb216799968b87845b0cd73ec25c5193665c9c7340a4622c4d9173f4ac95b1d6ef396bd423c22e739ba0d4648c9ba6a735587348c9193d4de3a25e56c37f863a0df61fec32ac9ba36a36b87348c4de9a53c739e87326e5a811164ad8eb71375263a53c739ebfde709)
(k 9 15 0x488f133bfc236d74584b696f312242c6c1e2677faad8e41c83a4476bccd751b0c619ae1fc246668d848ccdfe8791b6ba2c489aea33090f0ff618a36bc6d0a32c6ba8e4ebf136558cb196f33f913093cad0635bcd8e1091573f49daf131063c5230b25a8486bcde7e78893cac35c4d8ef351adc858a7798518a35bc2c5bbcccb8e8a332cab4342a691a44f351956c78981dca7458a763bcc44e1e8e844cd6c723a87a36bf48aac23a738d88b87b2dfe14645d6448ced8392e41d167d2b29f216839fe2167fafc779ba2653a4493a5a1172d2e96d9a8c77688dd05197fbcc8d92731c9b98f1b1168d878cfd1b37c2eb228c8b46c96a37079182ae666714f3f2668b196538a76392b44ca732e82a4c6dff1d61aa47d99612794a1a21e93bfde621ec789a6d6e48c4dadc3987320df709123131374fd0626b1719e16c321e26b130cf2b43c57652919993f42489c3c23d860ef5957627332824aeb31b8ebfd564cc24667131379ac24107354fa57272464a50d5bc7446e3a2462646d3349d8707127838a5a6e6397e262569bc9c9bc244ae4e9f98f1341893ca44b64f1b4dbcc24693ca4959173779886cfc399034b8991d297078db5d46c1))
(k 9 14 0x216bf09f93a161073cd264fc9c22ca63f9af0b9b87f1fe126c783c9c6ba6f0b41893a4c7b1d626bb0af28e1628c93b1c97798f342c4b60e6bcdc7f8ff91a1683282a2a5b135dadc1fd0642d1644c3f8ce3d8ff31d6e835d8fb24e85a05234f8ff1e67fc9c998cb87a2c419f63fd9620e26af14719689c9cff2991ebb4d85ba67070834256ef342c8391d5355d8585ba0de72751ac4245560915b9370f0b32ae26798245aeb38da4e7f1869713346dfe5654561891d15ae24b515144d5199b9454d6277106bc6e4b594884dccc4d93ea0c9deabb5084dbcc1569159855a45771326626ea61f679a26871265f26e82ff089338979fa3620e8b2a9255c492d6522c35489f32c7d996bf19679adc318f68da4630c8db5c4fc9e0e136c37d865c9de64a43a9fc299469b28a96a5286ade262dc7b2561372b8d89b99dd45ba3648ccb93d15febb1f63ce4e0bf99a46bb282f37f8bb0df2b08b25e56ff23663bec38bcd860ea3d89b21cdebb25679b0e26a93ebb421e619470b3ed7e13e85a049e9166397449e170d5990d1d49390d35e165d5d85d987330bb6b9871b196106c327d772710f46d661af1b5d9fc46c9f286815d90f5fa6dda1ea93bb49e8ba868ff1772730c245767f0a29b76a846588dbb48db0c3b5e6cb3890d07343d1b79bb536a76085dbcc59c2c564ea79a6c4dc1bddb1b4357663c4c23646d1376d047b5dbfc3fe7e5663605d8dafd3e1bd762ed2b2831b18efb08b95976ff06f9392529e36f376b0d524cd0f50c79c9c379fe21e7fd0c7f9e665c9e7a7d0ffa8951858cb2ec658635d99e4e87c344192e27cfb84820e46bb61841b2c8d92ebb7fbf56285))))
(br 99
(br 125
(br 92
(k 8 12 0x809749b1863aaa48081d4a74f58b4e5a9504bcad076192d4cc58cac58c1da67d12a5652d2553613f619bc3d9867d1d552ed0284ea9b133889ed521398b9bc3d889ce4ea58d1c2a68b1169a74838456664ce369bb68619e694861c1c9b9cc6c9f89b849233cc60b0e9f15af8a7a2b2b22a8dca45ae5626e8f2d14f8ba2739698d313ec320c2a4a13388b489e6419944e65af512a20471245da9b9aa3420c4daeca9a4641a7d022544689bd652a9f6094f41d62fd)
(k 9 15 0x102f51334e632911ea4e5227ea5442a726aa6c3f556698911c47ea050624420d03394dabc3cc9b2a69189a120f6ed1a65d1398ca05eab30834e8834688344c4f883408831075946a555e34c34dea2ae267f9369d1866989b34d029553b043d53a07fa2ce23d9fa44da67d1ea8515e3d52248c8cbfde68d538232834ec4c4e88346c244692b4ce329abd51e1d4f312d69a44799351232d3291b4d4b5b4c41bf4ee2447d08f488fb3f45e331313a3e87d4696d2365aff23245d131e68d96bd52ab10a74e92a2542053b4108f3e93ab11a64b522d514e47a34408969fa4e94cea1232d275aa9b8985787799aac5590ebb236a708a4ccf60eb2d275aa9b7f87d1aa9113e850c2589228d2cc0e2757686d6aa6c6985d0fab14467e2348889f9bd22ed8d9fa2ecb1404154f641cba9196a5586a9089a6c99c64fa067599064f974a7a331329a2eca996bfc8c8b127e5af52322365d095a0e6f1dc1ae9e872ecb552c34a8618c33ec649b043cb586a96a8d51e6b112e15713156ff9cc643a9aa9b0f3899fea94e86348c8a9ea4e523465fef31ea42479a27151eb3957a0c20d5e4aca9152ff48aac41d064cd2320d1355a6c46c8dcd484c8d3e11e33ab3154251b95896974ff15335799133fc7f9f454a6a8dd64f59cb0d1aa1))
(br 121
(br 149
(k 8 14 0x8c83ea064e5bac43eaa46187d096c9cfa8334c8b222c35891308f3d9469112d34d2ec354837b0c8b0eed325a49e9a24eb17a9254ea0d5e95127588a35b88d2a446add22465272a44694625a84bd506b73e88d07fa6a7746a2c1752a4e9aa44cf54748cc251a835782aa55194d4254973baa420cba0d6a322c837f883283093d66a8d61a844a884c9c912bc1d66ac350884adc28438abcde84c9d3a09537abc1bd2ac354acc254ed10612a833da74769c64e2731b29f151ff1d1094998653d164f88357cd41ed1e2849f3589d0deaf41c9d1a0f657d343d8d661a34444f61bd669d09fa5cee09d3dc9d1e59bb55212645a741ae12768af418af3b5168d5b816315a6a5430d5220d5e8d0be162835788fa788393a75a6b9)
(k 9 14 0x424618b1284a95dc9c525624d5722e5531b0849eaa15b90930d27589275ca0c1f5621067d08d41b0d421868d5c92f43c5b9533f17292851ac4a92e4fa2c44a8ff4d51aa361d2cd623a46aa493935469528ca8c1528d28c54a6a875092a47b0e3624aa92e45895295077464fa6189395d5b9f5eaa15dc4c589135483e986a91527b08d5895e8b2ed2a1067d0a92dcfa6b0fabb1337f9ea57a2c45976c35087d04ec9d06ed2661f437a7441bb64e7b152bb22a2349d5b89d69a2d73070d397a26879372e4c33fc30535a78aea460f270a9968a96a92d46c4c898c193a1ef5a592f1eb2717215e8d548408e35d4ec1c84919496662a61f5b3d852da72f48c474ff468f511ab969c1c53d1b37458379a74f44ca7a6e12a3ed3d420e34f6994f44ca7a2661cdd1b4908d7fa2611ab930e6f358da9c548ed4288e8459755e7a986a111d3795e61aa5aa25ec327e57c9c7a92746d866d0c30feb1938af0dec354cb45c9eaed4a889d748dc64b723646d72a91ea5c8a73d90929c6f8dc9d3ab3))
(br 131
(k 9 14 0x1db2726c4688d4a8a7588fd54bfc29d1a29d3a235422046f2352aaf0b116ea13e85764ea129d3a152751a52a106a12724e48bcb6966b2a71b12691cad1a08360a34409421075d2756e549f44191aa74dc4c3b48b5c8ed4d850a9c1e50a4a91d4e9bc9b8984e8d550abc0eaa12c53a43d014a9dab922e76a4636037ae53ab71722749557c9ced95acc0b749d42939583a9025ba844755d50a4e261fab928516136b92a493858927277aa8666041a553654ae5dabb041a6d0a3f424d0a9b5c87ea15622322bc37d7446d0b0d93b55422443a8899d54228522d52a24acce2444fa863685548474dc4d977231264acd62ee3228c175769354a84768389531b9c91b8082be72711da9695ea9959bc50a322e5367ea0d2a162831068b26c9c9371311d589395c878a72b930537231421e26096254cb515af857a0c6f0b1969827504acb4c135a864f2b14e4d93d525378a94111f379389515b8e895aca84b1095436beb99c895091a8a9c4749f2da85531b46b0c48d362054e07d4890a5ad2346a9d620d69123c488ea9b1228ea1e47a35520fa48adca9041a055e48acc24e918d916a7102548b345854e1e8153a6d3a29c3e8de1bd4e91166588b1538b13e8814dc4c99901a590f40445e5a918d82edac9395abc1ed224ad0260bd42829c9d5460bb010ba9154845c8d62c34a846c8b539524348124c40bf5368512b256915787b1dc8f5490f22d4e22c3a9221dc5f91b0d368d08f499621272b578959bd6620248b0d36234b312b53cdeb145a544e41eebb274888d927959bca722d824ae222cc832224356e7b29e53d0a8b58a7572d3)
(k 9 14 0x39c2527081298305271d8da6c4dbd4275ea4750913ab912a4e9da9b3d6b6b30a68d9ea4a88b5c87b46d371f0a94da1215e5996f41305ea22c4692aaf24c4a93a46a6d732b13a598b3058ccd4137aad2a09cd1cef1b1eaab5389d2341d469b584e8fb39a392c9791b2309db291a29c7d9784eaac549836ba0a0537130a49731d406462e4ab0ed55aa63609b8ed3c1a48d4d8fd19d572313a8c8a1245196191d1538cce501a7c6d4e08d419371d1422e536bb13640425b494690b1d558951aa9b5dc8c29c9b30c9aaad22809771b8f84b9569529693b0c4a8b112d4fcf68daa454ae4298ab3388d2a636a1619dc8c96e2e428e4e8c96ea15d92d2e48c91aa161a0c6095213b0915260bb556266752e4953543a952ed5d88d2ac46a844a8ed3a82f9827b2971b46ae45d8ab8d8389d67ea961a6e56236b12a412b359d48d54a8c41952bb11a7e8fd4e8912bc5f0c38d9dd52ab1ea9592b54a66464468faa98d896a5458a329d0918ba35561f5335d91925a8daa41dd562a65a0f55599c35a8e72156778da3586a111a549fa3f576b90951fa8523636272f52331b5187ea549d0ce8da3556a712a2acc1468267395b976a1146a93e887a0446d3aab23651a354e4cc3a94c2a4ea46a8c2e4a1a5895a728ed2d1a235571b61a6e26ff))))
(br 134
(br 117
(br 78
(k 8 13 0x26cf12a42a4f620d1a136a93a869cfc91d0d3d0de53c9b3ad2449d231a54e8bd65e21067b0ee51d274d9d4a1a4e9f88ae44acd249d3e1bc4749f54a2c42d164953314d52751a643d1634d3e69788ab13345a4e8d24a2ae6675508658859ba2d3313627e4e85c9446d274f92734e1ea740afc879ae06f3aaa5421ee222fc91c3c91b5c45e4e48c91d667e116cb99c75e20b249d372b1ea1ecfa234899ed4f0f24e48d2778b5d02b72469689bb5e364b62e42c2dd171d9992b0ee4592523a8b29e7e87ca50a1966b91e4f907171bc35c83408d34fa9e4ec108f26e564f8a348dae4dc49d3649d0747474479365b89712e9b2dcdf2b998872dc8ea56ff2570f16e5943eadd7e2671d43d9625d0737458a6951899519ba0c8c8b78e93e8f0b94751a49d06cb09ec9d025bb5e2eb1)
(br 74
(k 9 14 0x4ad192a488891a4e8da9e0225c95a4f012464b95e9f15e8350b0c49d0b4ad422ac42d0aa19981de6e23e4ea161aec6190f5393330d762bc379a6a714e81a2830d0635d2b37abc35cde69a9c45d5e53a05eac10af8983062ea3c4c3c51a54b2c85b5c9a8a2c06164055337202284754062642daf4f3b8c313e4b89f9a98c4f9867f13e4b86f182809e33557a3478b4c234c38095978a22a995842d279ca84c11168bbc5ea0f275184608dea38d30fe609be4e4bc9460a2d36b922e49c65c5d065d823626ab34c75a78ca12e459a66926a3f91a69ae446927419a67d0d38ba4e4bb0e562ed2b1173fd0629da73911620cda69137419761868325e57458c86b9bcd322c4b88b25cea49c974188325d773321e6ba9d3629d3325b1724e6ba566f22e1763f91350d2f5193d1c9b9ae89a4e4b46bd462f3509fcd50a214673048ba296196c8deab1)
(k 9 15 0x53afc5792eb72264faec4d9460cf234f878c8cb745ac44593643d4e45c9b29c91a2e8b7890b252bb21693a4610b33ca666bf1454e5170835864694cfe16c35084199634d3553c8c27d4f2713e509560de698d34fc9d4f396089ac5ca714e4d62e9f06345e6a13f8eafc9ba2e8385a2d6285099a14a31334293e8b5f829cce2ad064fa1455a2d860ff61a0c9f5793f2bd2d1066b9467d0b73fe7243dea2529cbfe3a8b5884586ba6d5e20c7722d5622cc34f9a422e661ae6591f398b89ca4ecb61c758225619e733305592e539cc5c26d5e19d0f4b91b44d1711b9bc04baa529ec3cd742a9c29d179c850d0aa78783392941a15420ab2be2e61ce58220c53abe022b29ac6c6187953c8c61cac34cb79c9374acd79ac5de27722e53897305869f0973c4859589fa1ef1106a1a16468d89fa36f19a93f43e52404973c65a2fca735c29d066babc6994f4ae6a35e17179ca2d724648b987391868ca729f1864fd440b3393eac443d4e46d2727b0f6588f2e461b2e56f1226478cb2fd161352db4ca323a535391b1272761c05528d05d9bd964d85588899d2449c7ab4d4e49d373913e53893a5c93a7cfa0e33d1d5524293321537115c88ca04a927c53a4aa489f948972a48b2ac8b9fe7246d33085a193685ce527b8ae49c83fce4ea3b8651544fcde2a9d552b71064b91b4286726e8ba0d1648d1749d3e1d43a90a9f54b0d4227c4b8bb4d89b10a8f54ccc4189f6589727ca947c5c9b8851f52b4787d1b536107371531765a2c4f95d4584f907191069b3693d2a44767ad342a9d62d5)))
(br 133
(br 153
(k 8 13 0x44c4a66e83bd41bd3a19d2b2713632cb324e83a0d5e25c755c8a1305ea3051717e9bc9c2857e2856630d135888b5c9d6d649c22ceab9182f59a85989d3b9361dcfb131161dc8b468d322d3ab95bce4548c3458c328ab94b9130b3509624e582f51162c4eb453789b1064e8fa1067da2abc5995d4a5624e582f503ba5454a3da6458834bae502182f52d2117713051a25c22ed2a6c5d2ab99a89b0faa2abc4b91625c8b468754eae56f2b2320b322d724da7457a84c10ea2a454a343b9669d2fac56f1d1511f4a89d5422cc83a2c7d5883a89b368b9428fab16a81ed727a9864d4eaa130461a4e4ad7249dea26e5c55583d1646b112751572113589368325ca13ea052abb)
(k 9 15 0x57895a549c9dd72d30bb2e5ea8e8b115e95a28f511a4e96f1d256202b99195948cb78ed3e7e8b0a79673f00695fa2cb34e92b4f9cb4d727ac5c9f8fa08342cfd622ec418419628b42cfd42172d324623e3a1735995cfd1ac309cac42ceb226e468b495178e84ec5c3c6b2117231e3594f93749545808730ba37acc2ce2e83b4e734f5c89b162ab1728b1625d88bac55611753d626f59a542ace60de811519b8408e26f9cc5c9bc95669d6b85490a0ce859ca8441d3e9c93522e2fe6e83ce6b20a1accde3a2c5ae8d1a637a2e13e80d3d599b8286b33983837ac5ae9561c6c4a8b1398af89847aa457a545fa7da64052b254a927d462a4a8ac4205461fcaf59a841627d2e672a88599a64dc0457a86b295059d666e2042149bac94c519362c5666f9ca764a4fc5b8d320c2749537acccb57820da72b1674f5c81bd3ab36bce46592a6b85450a50acdea06f20d2ab3041cad2ad35ccd62e284b90d64057e544af65aa45083ace55154b5429eb951602514b960883a7c830eaa31063aa5cbb50823cde7d58a558727))
(br 127
(k 9 13 0x4ba346bac42dc952a5464ad5f1309b8f54dd2e54cac23562d79fb0c44d2b57b2c4a8a927e91a569561aec2a6a130656404bb17e3b54508dc0d35432b1762ec751464dc9715e2aa0d76a195a558630caf4dc54946bf0af768b130d2a83186202a9255175189b5dc8c418bf518c1768a32bc3395ea961cad9727060d45432a51a8e9435888d2dc94bb42c4c196a520c1a3ca5da9b89824ea126ca9918a995bb57625a8ed0c498459533d9184692aaf1528ba1c5c94a6e16c8b918bf11aaf1cc54a2e86a765c3c418c12a4b79584a91a97146578952752eb121e4bb04578e64badd362a442b044aae45c885609a42dd3a54c74116b9152af5081dd724797e6760a344e9434a93643d294e5514689b54ac556136a12bc4d8af95a545084a9dc8f14283388839062ac839ca8483b0419d065fa0eb1468b1273074da2c1568999d42588b112b1195a3aa96189a8854dae422c459f536b113626d16a1142116a8a3cada6daaa90a118241d426393888cad075488725c2c507074da557733)
(k 9 14 0x589fcb72749fa344e855a566a30d1b1b1725888b94e61b0425e56b14a8812c42dd0258b2c58acd3b27058a56562fc49cad72127430b12e50259ccc5c9825888512ac1a993ea7182ed4d92313a2354eb71724db063a1669d15e2ecee2ed0e950f62d6814950e4e44096743938c176a6c2acee448b14da9e260a75996e812e457d535450a4e956768951139ca154ec17a88d046b2c934a9361369553b04226b7558812e453b047891340add9624e812564f53f91bc5669d23689865c9c55a3453a6e461669d5bac5af0f0c10deb18e95e2c5ae10f99a6c7a89b35e1e2e4a957a4f2b0d51e243d1d37a744a9aa76a855e24e6f2c49c885ac9daa106f4abc5721c48b0de953b5af1b5989b2a4b70284fa959385154d4ac9d72136b17accc6081e53f272a43aa6d723d49782166f1b48d3f2750bb5762543061ea7029e469b58c744689b20ca74e887c6c58cacbb4aabc43d024e52b78845a749513999a9d82f511b9c92d12a4dcad4f45a2e4e4609630f5394543c4693623d294989d5bce4445aa3c4b14aaee66b9698a91375492d91aec12abb172589455492b2b96b4c2ed2a2549f1469b2ee462a4579a695146699d47692a5d89557a8657270b14588b26ced9c85fae4a915f2717258952d3958b12a4588b169a54939ea26ddaa15dccc54842a7c0631dd0b599baed4211d565525650aa16a8a12bc509395c9ae8b0af508b960a7c2b676d65422b32b78962a946846b046b8d737ac448d76a14ac6d8707))))
(br 139
(br 74
(br 97
(k 9 15 0x22caf0fe22aa545850bfd5e831333ad160c68357aac8592b998af75895c2e2a971075cb4c9a9378585791654bfc6ac2e6635495bfe4e28457a5c8589ba966a83759a64cc60bac1fca125d4a8f15e1fd2752952ff3569a6d11b49d154f9ae25733257270a52c4af418a54b8d569ce422c975c91e69c569a3541feb1458d557a0c2a49f2e8d252a5c529e4839aad3ae9f446c12b47c2e4e8da9493bfe82073418735c9ff271ff3346e6a26a83ae45ca6f591075c8eb9ba9450a0260bfc9a88f2acb9ac82cac4c1529011066bac4c17fd767211b6ba2caf08335d72918579168335d4ab12721734dacb0483c062a8d1357d9d6698eb1112c66a2bd5269bed074889bbac26a8fa7bec15e51d4696939a71323669c1e720b117275162917f825d1eb175cd47fc9c89b4e5611651a347f49daf2d05cc8c41a944650741bfd622363ed075cb053e4953511e7723634caf32bec32a32ff14657a3669c1d2252c832adaefd)
(br 92
(k 9 15 0xf6a909699d164b8af8992b8da3489bf422d1a7eb5c46e4e7e93503f9ecdf279591b2a48dbf60eb3236458879439c9fa93a96835790f49c49e26af6bb2c29e8b3d67e23446aa55e0a9a7abc8a88d9c96d54c1e362924e55f4f273077ebec15ecba0a2a0cb879af414d51a3d53316727041cad075794f2ace4378af5888b2bec25658315a6893c942e850accdf394e9494946bcd413a9722ca683ce5fb0b21e489139ca561af252664b526275072b27296c4e4e16131ac425cab9783fa0d3e5d2c24ac41d85624dd820f32b1073778a366a35d1385bac2be2624a96c4cca10157c4c4055efb075589e248ace9e3f48595e55c4cee127392723e8ba4e4499f492a6a5db19664ed7457885a0e4e2c4932bc49a0dd74d24e162971e258abdd689cb65614a7ece50105f14c839c92d95abca0858902fd9c83aa0445a26b196ace0ed3)
(k 9 13 0x55a0452a8455cac205ea49dfe235d68321618dd69f09ca82ffa1c3c4e52740855906814e88b15d49cc651cad42d702e93a40a4480a56a58592728c29d3ad324e69a94408832453a6aabe264cc5053b2713b0f21e9391921f0b49d3a9124ea10a54d616f17a845aac20e817ec6cf110b8aa4e3b6364b5e2a111b3c686236917e87a90650b2c37cae4e43cacc6c37c9e169d6bacc7a9161ea7fa0d5e122af26687bd44e8f5122a99692344d197ebfc8589d8d90b57b5d56295130f13f90f49d3af513a4ad0b8789d8db5d663fc6bc6c93a1e50c4ec9d1b6b9cc43dfe8b1563d61e4f8ff12d468c6f54191b44c378f5469cc836babd9629c4894b2b15e5581f6bb391232d6ac4da60d79adb44ae928c8834ac24502529ff199c841cdc9b9b4338f6913d66b5d1ea10669ce63227441abcd395d34488a649e5651ca8ac25456178cd435d2b78907277a9134ada72d75ac432d4629dd66b881216759f614d968d57851b5ceb1967d9d632dfe35dfaaf2a85787353bac53b4c479ae4b60e41d02a34883accb578af36d3449e823ae4a9d1d63acfe32ceb93cb5ea42c9ba16eb34c32ca3859a626a8ca1737758cb7fd342566ba7353859fe1aeeb9b8cb35c2328335e6eeb1d665bfe9a8d1a626ed7659f634c8343cd785bf54ac1)))
(br 84
(k 9 17 0x5f8369a64895f255989729eaf65c2c29452ace36354af2fc52acda608d519a6bf2ccb716616e8d65abc5590134cab2923c6b217e8265598af40447ac596a585c74476362b25b94b1d11e4e880a355ecb1fa116852963a1bca14eace1624c14d1659cfcb694996c6c17c8094d1aaf7d92b11b83a7e52c749384f672b8a4446bc4a6c06d62ccfb9f8f152d3da6b90565224fafe3655907788489733548c32832cca61284918d87da84cb558a121683a45721730729de359469aa3c448916ab2364b9562031b7db2c78a027d88b34e0eb952b0c9584694b415663a24a9d93858a947d2e4479564e95e58c7459a45fa26696a8c37a96af8392d17261cfc48a02af7d89d35496ae5a71314b2f94e12295c4c8ca9d622357e23c47a4689ae499a1e5889d2025ca3636bf55845ae4af17e2e5564b5271b7d842c7428caf2266755a342ac8d3f8559dd07458959dd2eb911946a9c45845ccd2746d1abf6188ea347d0eafd2bc5195f270bfa1a9e19d019e8af14aa31e846a3a930e68f22eb62744ad01a495e8d2564e6869ec75571b15e3995627a8b918b9295270f65bfc27cd57d89d23ad589869a7aa6a344f5a69d1164ea944693b131354e69e95bed724ac9127c4e9334ac4fdab138e895a26d548adc2349d95ae51e13746c7446cb723a899ba9e476262048f2e430cba2451ad51a6399f629a767b7113e878c34f63b5b0d54f8d52763b19538479b48144413e7d47ac436857a84b18eb54509629b90f4ac95ccd1d4591d4f63627d5e8d1255b92e0b2979593e284b18e92387a7596eb)
(br 89
(k 9 15 0x4d5569117228c7f6ba84559e28e93d0ab919134250291246c37e8ab3c443c9ac6daeed5091d0912170f12642d16d740834e72814d562fd5ca1414675215ea24e8f27d72214214fe42d16b930caf50b54938cb11693cae1e163511e2fd8d8519163c55f4b23aa889f35d1d7ec6e0e46d192362049ca455efd7d87f2bc8a9e28b15e458e64cd274788b788af22c998d787cdc8f3c6ba6d27e5792520e4e8788d9fcaf21e216368b6bbf44586516248a3cab15e4dd16f1ae8af14345c3c5c9573f10a48c6e92116650a11951648c6c8f11b3fbc4db1d8592702fa7ca74291223b4949483a9d231b1134082cc7522ab29e8e8b17eae48ebc5a6a50f51fb13256afa594b4acf5998fd476363d51927289bf5f646c5b837a2d722c4f152c744750b0927e4766617e1ef51334e5471323a9ca660df1d8d925424f5879cc3c54a20d0247440ce478cacdeaf858969d43a8f69108d9cc9edc52217239adc8da16a5589e31d0859989123a739681ecde52ac429d4a8124a919cc4da622617229491aece46597341958a7ce440d064b0b9392b2322de5a0f691205fa7887b50d1957d2c15f4b3d9573f0b18e943918b795c3c768de528b123a71a181573d39a04f17ec6c1ee5620c73658379eccb4bc1bc83aea5ab1506272703f88145a14408f2738793714926ce4c297f258d892ce4ae91320d034193c2dae9d)
(br 64
(br 92
(k 8 14 0xfa76896c8c8346cfcfd458ed13e8d3f4469fa938d8498f541a355efb13e1228790b6bbf50a1ae9ca5efd1af0b5287f831a2daf1b1ae85a4695c3c1f73f45a0c898972728b7fccc899f63ed13419130c72b6babd1aab11b4cc8f11a9342887aac46a4ce614aff35d1607320e4e3f6670b4b8d522631927418773d4e68d57b2c27ca709a25cbab742daa22d272dd4a12e57adc5792f0b3e847a5ca727c35d264d626af1221973595ccc489355792b45a0d1aeb1562450f5387d116a7216976a88315620d4e531f685afc5794f0713949e022fe1e41de427283579572b468a720c22c9795c2d4ad3)
(k 9 14 0x3eb548d272938c616c8343cd727dfa4cca1a670f147390837fc9d1a3f46ba3480a726b9f616a50a33b67225c738793e156469cdae1ae7d3b5069d12e1d6155aea30eb51906af468cb3adaa3ac6990f75a9c3e95e39839c3dfe12f2b43dd6cb0ab8990f0e7276588ca4e733c5d61d6659ce16d74e8759a6ab0d71a6a77584592f236591334c6ba2653bad568d11e20dae0deaf26689a5d970b52adc459462170f7a885a2ca36b851c2420ca385bd446d567d90f1072765bfc8d88385b5d3abf1564f869bb4a18eb939a6a7428899d63fceb246663ad06ab13e4889bbad0641c75a0daea31463ad062829c9a46b93f5965abd1a28c831fe7a87120d46cb21242dea28ccb7f9aebf10f7f9ae46527759273ada6a74e84fbac9992e5793e43d0921ed711aeb12e4f9db2741b2c998eb4195625c8b65846c647ac9c898d765bf50b51a3c35d0f659192ddd628244e729ea75a6a752b04838a125b0789883106af091849ea3f43ece6268f8588d2751313af5087a9dfa25687bd4914688dafd3aff558f50738dbfc3d506af7d88342489a9da609d93a32830419aa42cf49a4ac8346878906a33ea3c2dcd3528d31ab193689cc64d33e857923193d51aa77587321ef544c4f90620d472707d9ca1e49cf5418834fabc8da4e2bd1b147279594349c41abc528faa39c8ae9fa2bc8b9ed0e1eff04f9b49d8c84ea0e4e5b86743c3e9ea8346bad9623657a348da748d89d878b7a34399069d57b2c3e865a36a12dd1a23693a8493a0d3aa30852bca327a835285ba8cfa1f49b9374652baed0428d4e3d5073514649d357a92354e3228e574d0da579073d4687d284834ebadaeb1))
(br 79
(k 8 14 0x8d0f535d16bf1d66a855bac8b15f590f157cd49346b0c444e234d2742485bd4d75fa7450912404a14693a0fd42c8d658d353836a35431b0eb508a128d1a8f1065389ba3e1611a7ec6e0e6bbc586a51ea21eab2127abb50a065cf4db1b2ac93212ed4d51a34d274243ee7e87a4ef512324a2eb4d4eeb35d3a0cb50d2742d355089bbf4d353c6c1b4759ae59418939d6d353a7411ac3106a3859f620c8d75a3d4ac113a274e229da6425fa42495a329ebac848cb75a762242cfb0a14794e23d06eb08d98d0a49c6b9d61f64e9d41b2cd352ac43f5866588d46c5293f0e641926af46d1b3513952535a7bf5f627461cd4458cb4b865a5c8ba4845a366aa585841cf46184ba752641cac9189d41bd50b0f51966bcf4789072b46cd5d6b9)
(br 82
(k 8 16 0x13375adc659f6fd1e21d7392824dde31d478c36bc2c16e7d275063ad0f53b4c7e83c4ba65b5c9104e65e6b9f4474d71c9746ba3616a1619013c4915b88a91a4e616a11865b86bb0dfa6992b4e616f15c8a196e14616699f48d58d244b901859fa1faff65846c6dae2742751f0b19642ccb6bbf44eb4d8225cfd09d4bc2c34dd6a71fa46b2d6234d0b1564b8cb39bad6e2c475adc618c358bf4a089d1f48d9c8b1a4c2c7d94111b398393952541858eb4eb4d72590d353869a9d6229cd35b8a1bfc8dc1c78a370b0a18db5c28439a72832b69785a3d864e48098230d6246cff50a346089cbfd62fd2dd966d1f63ed1e1fecb3ee7211e5cbac18d86ff2163fc7f9e34d61974618c3478b13fd966d1861d67d99c835c8b93fd968d9590b3fe0211b1b25e304f146bad0b08d8db0daf35)
(k 9 15 0x9121435d7e4195e55a343f50a1a6a73e88335c26ad77582f8e3397da44245019e8911c672a084192b6bbc47f96e91a487fc04910ff959aef12c895bc419cb7419715fa447fc0461865488e2d79aaac50dfe406467d9357594f3ada6a746ae43fcfa216bf2ac419aec32e8af2e442bfc65b5dda1febf216b910b5c8baab30daa20c8db5c6b95e28c7da0e6bc6cff2ad22c10ab354ff4891b6bafc919f635d96858cb0ff9cbeca7c2cd79aae449907918a1aaca1b5c6d7f9011e34f4e43c65680a72ff2369fb5e6ac346a845b92d7f9e242d35186246ab30ccb7fbf50a4b48524634ceb5b91d16f5d7f9f43acd3539b5aa3d4eb0c334d7284865cadea32ca775cd4849ea2e58626ab929c5cb2dd7230eb78853bad72b712d958e64ac9ea930f918bf156a70fe2ca9ed0d56b99c87ec743e9733943d96ff46ac42c451afcb7858a769a121624cd0f5f96f0b7a87ebed0b2568383a86f2cce4f1a7b4d72091a4afc215392c4a0a7a3f6931b5f94311b2353aac1634929cb98dbec2c6723f48ea363648c5096260d0e1ecb7f8a72144190b47996b104bcada6b90f125d1e474f15382ca5d96b775943050de2752357ea308d6096ecb42c5bbadae9d)))))))
(br 89
(br 78
(br 159
(k 8 13 0x7b0f7190969183dc9d021ecab5bc241fc969ee964950aed0913d5135b94e5042de122dc7b7693c09eb795d74a0869204b1929db39256424ed8da468512392bc5af0f2263b48ba18898f1929dd3622692a9487916b91254acdeaf548294ed8d8ed91a867f05b92a469b6b837a2d6e26cb9081a7abc2bcb644459d5e5c914df2512d8987f9b87b2567f205421b51d378d74186f0de8157c264ef31372de3a15f37044c7454c4d4a5cadc2e6562be6e19e2727a08aecdc47656b93d43c56e9b078a966e2ddea2846f5cd3d1622c23a85a78a38995f370919591da5adc898af9b90615e3fcde3b2784c2c4e4a98981668f133f842c2453bd51612d488817a9dca7698538539ee1296d2c204a5899eb392a55efb)
(k 9 15 0x1fa579a613e3f52337213478dbec272d35b93314f8e8a5244378ca7384c6c2061237abe6e0558de5fa2e6f1b6bc2c76a3a3b6463ed0b57923475a61eb230de76c4e661163aae44e4df1314e294911cc9b45c741bd16d78dc1c42d62538b192826cdeb1a08d325e99a4a4956f0b7a8b71593b8ca5fcde121eced2dca715f52e825387b76c1e2625e83c4c116848defd0de9ba9c6c1fc58adc9b92a1276c8ca089b0eabf0def59293784c2daf0f035e5ab77988b3b60e41d253ed09578528b94251657c2c89c1e66078bd51d459f61631399c1da6464a93ec54cdc57a3a50450552ed89c1c272ed8cb5e36162a0b4ca4a8269bb4699413b60e494ed2df415bbd415f372debb090ac9c516768710f1afc95365043da825893d6e5652506fac9175d42616d78785796d0b1e30f216d3057ce6164460e2c43dc3c8ca7278a22f32730b9281eede4dd132bc5c9ec1eede49a567244c9544c1c6b8817a9722055ef306757c2e826f06f2c541899471973d798acc744197f4185c264f2b))
(br 82
(br 159
(k 8 16 0x3fb0c97a569191b44bb45b913538852baa0a368b29c7e92f5bbb5af0f09b2dca93c63a4ad2f1e31dae927214af2ec49cda1b4a98ebc446d2f6b835c9b2dcda54bc63a8b1be4a49c22e6e479278d9b4479725bc761225e8b1533711b9b91b33c9c46c95a3aae86592bc4fed7618a150ca92dddaf30f553d160fe57cdd276188f256f149c26e419fde2c326f090d347a5215f0930c8b9b8c378d74da2c4f115e19ece938792a56f412baa0878cdc78ade9e1473757a2c1fcaf9ba4ec326e2c88f36a93098e878c74c327261c4c5063a8783c63b4f45a13377ec2c89a4a47a522570b2a66e1a68f0c38a9769a3d457b0d099e913186a911b4394ed37688f19c69a7c89ce5fafb)
(k 9 15 0x14e61bf48d90929e4e29c57a368b9783f91b57c9d86f32663c64e4bd371ea52c8311e6f08faab4c479091e4a737aec9cda06584cdd3923657916d77ec2c578a2ccd1b438d327239abd4e4cd1ba39092bc4267b1b9bbec48c1fe972f18635cc33f9368ec6de64ccd346c22e66578fd8487ea7313698fd8dcbc58e362373d5485d93f1b7ecddf610946cda35dfb2f2122131da594f9994153c6bbf63737858919da455f6bb23b4b0fd94a465063ad310b30e2a2a269cf4ed9192f3f4ed89ccc4d8c3549a629c54b0d418e8c3474d71ae48d3c8ecdd337ec6e0e1431d216a1b5c5887aac66642cd323a35dfb1ba09bc42e4a1fb1b24b0b6b8b114258d74858fd8dd063a8b1137e88b0a0a163b1b23aab69a9c4cc8e8db2f6992f4de160659966f0b1032f7ec2434e5e4fbb61f4915e45815d42af34d3343e521a709212fb0fe4d9bc6ba2d0249c44e0e42e4ed34790f21e85a2cd3788d70df2724e8f21e43d1641da6f121e7d883ccc35d570f4592557883bc5a65da691b0b18491b2bd8727162a08d33d4d72bd162bd87071372a6364dca9579a6fb141378d32dca0b5d1684c3e7a0a322caf99847b4caf93c2c8d8af0a39b91e5cc264ef312246e8246d87078e86ba2684aec22e0f331f6186a99b889c65ae1bca183c6c23633d06262ddaf0f34ddb2b))
(k 9 15 0x26c8b2ec408fb9aa4435cfe5193543caaa8aaca7e9aa1e7f122a38a88ca6a912e49b23283a1e8db5d76a114228c699ed5320f454d89fd4559236d32ad22244f341d862ed1b43c43bec50c1d72a90aec7435d0241d0b789b5424756244c78c749111b489e2c3107539f67890f41cfb20e87d4c87a0e7b10f4d9530b40ae41a637d3e16424c32e5f644c69d3c84cdc2457f273ee6ab17e89fb5c83ccd09122849ea4d9af0f2864d8439371330c18e26d79ac6c15691928959e683c6d86a976a14a49018e81f69b1ecb4539750228c518b94d91326e921bc8b8e9d493a3a851094f9091e67dcfc93aec2de3a8b4d9b56210b490b78e8b92bd0247442d16b910b45b0c85abe924d1862055d93885a0ec3216f54590b52485a0c859e68b14e8157975421074d9d422d5e285721172b142f3619744b4d3083cb4de9b898935792b3cd866d1073ccde0de9b58879d0421c83b0cce1e643cfd161e687579754226f0b26e928af95bcde31d54b5435d1657976156c354857c2d0743c2bcdf271f6d35c88f3543c5a63c542349aa1a7270d59f8ce69c4cd758d74da22437cac9394e2c5af0f0a730c78a36d73d42a9227a86f30e5727508a113657937619bd52f317651c5ccdcfe2ec5dd1d361228926cc311199ae488abd522053f29c5269e7ad1da6fb0589bd361592ea845c9bd522041bd72b1698d326c2e56f939a7411ea6ba2cfb30e570796855a4434c37a6c9189986b120e42d077892526e83bed0241d62b97e8889866f2ac20f2b2ad5206f20caaaf1fd0219c8da1eab1f689a1e83a0d22b907f21c456371941d2261895c4d0720e95c3ca1a6a2465683c6dae12b43dae43d1546e0e7f2a57220ebb4cd0f7aa85da95)))
(br 84
(br 149
(br 118
(k 7 13 0x4dd1b5dc1cf314134d77130f35097e17e7d1364aa444d8571ecfaa112a18ca344cfb415dbfc34d363ec4dcae5168307509561564ba544a97f412265065a938a0c1e36a17fb0c4fd1b186559d49ea36b21febb43c0f65d4a8bb30cfa4688daacbb1869353c2ee0e79a7ceb595092746c87a373d22687d248da1f39b8899c4c79c9d0f0ab49cce27e0f1ba089712ef312d93c1e22b9)
(br 78
(k 8 12 0x474a5093a5cd379abc1d54225de61dc7569ae41d44b9ed72282f35bbac5b97e52895578d31d63ae669189741e26205a6b14d8f30ea9b1251e31d505e6505d693141282eb2830b41de2d35c9bc226b7758eb24e83ac53623c31abca10c6bf2264090b4454a9765840afcb7136b1699f465879a0eb14d9071e30b0ee1de9e29536f35c85cbcccb7f878a828892f2357e770b1a28a587a5c479962c57eb775a2c24626c8f25de6b17f8a2afdd64e433d0496c4572fb)
(br 70
(k 8 13 0x4cd1b156bf16246d96a517e32d4b270cb528a32dcfb130a35f8cb5288b16e5fa8c3f91651b2cfaff0a51545185f939f51e11f4134c8b5b91b3fc51917375fbac5592a21f133cc79ccc3fd1d79a2c4f8f1859fe23a93bc4ff799f596af0b7758b8a44f1698f1499131d657a84f165857bcc75a4c2992ad323657b2e822bc5bbac4f8af25c6740879abc9723de2cb12e47b4cfa3cd07266698579dde74f0ee79996ff1419b97e4cc4e61f5d504eeeb45880c544b91b48dff2d7dae47d88b474fb3ac78c2c5c9aa3adfe156ff42de3673b8f111f42c9140485bc6ceb93fd2e284bf146578473f92e3fccecb938a31fc3f8cb5791c75878bad0b23af34585332d5e7717e44e5a32d5e1e6cb45a5e6e27c7f9e225636a309549b4c2992aaf08da5aff4aa2e0ec3)
(k 9 14 0x15e69a4434cde7d0af34d7225c8b2bcd36197430d5615630cab9f95e69975722ec65976559742668b222af4fcbac37fd3434cab8983ea84ab7f95e2aca0aecd30fb3d975721277fa0f5924e69a270112e93a0f4104bc9eb244cff11707808459bc972ae225d61834cfb2726f1312383d14488faff58cb426cb94085d9869b2e4ea28c971115c911619dc619ed2a176eb196af11137ae4659071fe2be0f7150b0c5d8955787dc457256432eb2f10914ac45872d2e847d3437a6caf1364ab0c4958634c69add1e2ec4bb0d2a913689b15ea111e65a2c3b86f24cff4d848abd132bb3f50b0cb119632d169287fa6c7faaacb61bc43d833b0d120ff65b0c55916b912e9b3a86f24e0df1b34e0e9bb0d0a08937a6c8f36d063ad518632cce2555e23da613e49d1315ecb85a0426f3f2bcde69ac422caf798af758ff42d763fd3741d0b6190b41da6f13e9013c4859bc4aa2c4fcaf4a92e559115c9e2c31a626c9523cff3784abfd866d1762bcde1e6b915e5cb2c5c9e2c34b8f111eb9699f69a0b969c1c504b137916ff116504b1379a6eb3ec7f8ff6587d5cb0e7a404f10b978879c04f192869a369b23ccb23657a26826f12e449721e33f46cd34db0c8b0c38d95e3fc8f2e52e26c8f5888f24a9b789f63aa5))))
(br 159
(br 125
(k 8 11 0x57aacd313a8d9aa9b09b8989b91891a5a9b79bfc8c91327d3644d1e34d4eeb2364eafc1752a21d377f9334652375887136a50b1b69f44389b6acb4ed89aec578ab22c11a975591b4b47ec8d16531014bb4e9e354fd0ea9d4d821ceaed2749992329d3ceb10146b4d7eb906a9c4236f3579769515e2bd2b373b8fd234ed1a64d97eb91422352d3786d88b550e2ac9bbfc96b544d97eb94b86710a46ae43fceb27b599c8acb4ceb4fb554ec3)
(k 9 15 0x5c9dc4a85bb4d7261869ae48db0cef0b12a6194f5c83b68a22c57b4e9eb908d1a6ed8d8956a972c33bbcc618bb768ab0fa76aec2bcbb28e6ec34a9372dc4b96f4f5c876ae42757276abc24ad55bbac25c4693ab75cb4c5794a2548d3b572ab14a5092d4a8953e89576aec4897625de62ec975c8af25cbb50b0cef130a334ca7c74b9859273fc45d3c45adc8e9febb0d3a7ae5e617733176a30bb8ebcdd614a46a4a3ea8c48aac698ed4954f55ae4354ab7590110b6aa45a6b705bccc6986f43c95aa3e86f465dabb89a3c99a3ea793323a7591d7f9e74f3887fccd1f216759a634de74f4a893bce4a4b4fd0fd37a9408736c74ded5092c74de9d11e29946699f6264cc75c9424ad58e86ac950b93c7c294fa08736a66929bdab135d8a094b1d14afd07123e92a9ef124aa13aa75722ac37956951e2a506f1e3238eb548987725e3a5dbfc69897528379ff1d12e699b5aaf361a6c2c6364d91b8984ea5ca325a19e468d821542d511950a363ac37f869ac41bd862267b03da863ac310f38a3ad32e837b0c92a1e2de3ad336b5445a1e4f9a69d05c9873d8d9350b929cf64630c61a243c4b130cb2538e89127e328d75a9c8d89b9f4405a645853cca8b48936162713ec7414d16a091d9994153da6b901963b37142b946b0e1643d1b2468da3b012729ea02b909ec8c9aa731b147194892380a1e24485add238ecdc878a3a47253a925558789631d458712e487a9c1c4eb2569a75d6bf))
(k 9 15 0xc33fcfb172538bf619f630dff1b22c405863fd6230c3acff48ac4da24a4590b7daec54e9e3bae444c4bbeca74888b15e45a842bc8b3792f11799273acd380855a24514b98f8a19b9dd76c32e8c309b1dd870b186fb5047fbc448ac5fa951e242cde32d16405f6404f12e479a02cb6190b44c4d91eeb0bb4d8ff659bc9b8b17fa36fb0a63b8976591b4db0cda22693d045dbc45063648d1b4589b32d86ff186a091358bedfaa51375d95e4dcab0e2489431b6185f9d572226bb2bc26ca726ea18db0c4d9410eea14aae5e63ed1b123131f6232959cb0c5c91944d86f32324d97ebb7fbb41d475a2701078b2d5e28465a6ef161bccaa23c22d0258891bad2780b2d4a3ec15e651dd87132322268dbacff3ba9c9393746dd67fafd223ec1dd22eb47c328eb3bc4c47d136995f27116508899dc759f63edfabf48c6c4b62642cf3939393cc9f8dd048589f7594f79bc42bdf6859fe2bcd389897a6f15758d329cc393c05728d)))
(br 79
(br 154
(k 9 14 0x5c927acb0c32e1223d16284c1404f117278d6586a518211b2eb0d2a1825d9a72722c304af65c2419e5234d1e8d8a178b0d4a6d212172c34a8d724b091724d9ae8b1061e536489e2c352bf46b972147372fcb98488b0ee65abc48a12c1236938bab920278a521e249ac8b946cf12ea95868d0cb2355e3b4acb0d0913747bd57612792a12bb14e49cd347937236360c6a10928d26e46dae5d78b0d4a20469986950a73991b26f0936a946191b4de128d2468f8a70af40b2e4e47d3729e36ed60830ca73c830506c34a9748a91b22c4daeceaed23e6b8d74252e2571547d5e116d78d8730c365a5c76abe4e8d5cbcc8d9762349712e46e6ebb6189ba355e25af558828612bb0a63cc835091b65abc578a723d116988f9f90911f3f9b9378db0d4a22abb28e9bc6c3d67e4b49b3d5763f55e8da547ea9430c25e468aa2e7e4555e426368d5cbec9396230c46da6a71a63d5f6b104b9758625df6b94a88334c2bd162e5f65383c9dc5ca5ca719695c9d865d1962bd162c5f61a68f6189b13f8d92593b4d4e6d52878b0c6b8cb618959af1b84b0497a1614f80c549588ba7bc64635caf3c63617ec393ae51aeb)
(k 9 16 0x87a16a513abf04da4f0724f0b34d4abb176759e65197e20eaf0fe51c9ceb4184ac9da6b11e6758eb3f8eb3cc799d6631267f93a16b9196578bf519a615e519a6b12e5e62844eafc9197e69ac449ae5d74f1d642e6e1e69b42e0e2745c94a46d028d6b89735c9b8a53044551ab96bbcc2e4a58ac2e9e08d5cbcceb43cd320e758b9799a63049d85d644e973110d77990735ccb57a96ba8b24e14b2714a7a91b6b8a593ac493ae5e62ecc107141ae4bf1825293b1917e0fe7d1069d5c9832734dd657469a74408d31a67d5288328cd34ec9e17251625f848d7e48d728d09d91c6458b4dd61029d294235024eb04698d52764688865c9c9b34d4ab111525c45b5d1a5053d93ae5e61728d0f328d0291a742ecfa28cd347858982cb4e972a585c2442cd34a8af57457a351b097a7cb572182d37a87d15e8d0af9bc2c4ec6452b4e1248c49cbc69a5c2366320e862c5a74775bec24d1a23d2a11b3ad1a35457a564e22caf12abb8597475a4c5d9d7235084d8751e47d93b5407f2ea2327a691126c7f96a544b8fe2169712eeb9190712e93bad268d5c820dd6b91075da369b0ce579d61e34d0ff3779c9caea3b190a3478eb25d275c88dc1d2778a341221b448d35d72747b4c24ed3478bb25d7227e49da66d26e41d75e30b52b0c1a68f14269a6f1b5290f2757e030e831b93c1c46df649e0ea55d8c320e9b21ed30bb28a41a6ec3838cb79c9d821eb070f2a525441e3687a34187078da1e41d774309318c5db0e0e09d3891a9779c9d72ed))
(br 118
(k 7 10 0x1464592e6994249cd31a6a348a943c9223fc20c97a0aa72734d0211b6b9fe7f1ff1907f9ecc3ac81f6364732e832750aec35d16236ff5d92d4b8d725d1a10235c8dcd542bb30cfe46c8b20ebb25a974d84d9867f1e6970cb4d94150aee4eb9)
(br 150
(k 9 15 0x6ba8c9734c1af594687d408ff49c3ccee4dd2741d068d61abc408fb30e6a5643ed042e85d7fb0e4ebb0f6618c3186910d741e823d986f55183fb0c812355ec1083578af25c8b658839ae8b25d861ecc31163fd564b8eb28e7fb2cfb57a36862bcab1741fc972eb0c3fceb35d164b8eb3ed5e8d9a84ea4c4e92e57b2c92aec4bb0e4e116759dc59d1f53df63d49d7fa5c92987270fb30e7291c1d361e2a0d1c6aa830f15751d5e6713a57c9c11f1f7da5c918498de40d055e4ec1da6b9196459231164bbfd8618641d164b9243f92e7b4d89f9fc7a986759fe30e0e8b28e21e7741cd7b587735e7e3acf5514c6af08b799d63acf53fdf63fd86972c6a2aee861165d8af2ecb1a5d86ff11661bac5c9eafb9a889a6c1f51e20d5ecb0ff41a4abb07f25ceb9a88325e220fe4bd8dfec39382bcc383d14eb16b48e0f1317611d364bc9da6b1)
(br 166
(k 9 13 0xaf2e511222f30c34b97626c9730cbb88bfc69c1c83c2c798509f6167d9566b8fb41c588a1306b30b34c286b22bdf6ab61861b5c6995e22cd32be1615e677dd3c798972bdf62ec972be1640433ac5a67d5cc542e4ab2ee162e4d5698cb2ecab6b8cb2edff0f097618d7878b988822caf46ae62a2ec5792530d06b951c45b5c8aa5e862bcc33044b95e2031546ae4b19a89112ea12ec22e6e4bac49ba8ac11fea2a2aaf8c852b045790f3b92eb91154bac5a6eb159859d67f8799d6859bd4a1823ad3a9306f4ea6c495e61f46165a5c4b936d35c8eb0833fa6c75a5c3ad2ed3588d528c1bd2625c6f4d89d3fc3e8ba92ae506f313a1bdaa43d0b41d72d30fa25c8392b2d5e34c5d0d517617250af5c90b58885d8caf4b8f20ce5520e1fe16b93fd4224ca50ceb1699f5762846089169a94b10fe1fc85a5e7e3c90b3ad8241da6b915ed5182578a325caf50bfd8727)
(k 9 14 0x699d6b11264d89369ae41d5723ac8cbfd628b04d996698df2735d6251c699bc509e2935cc942c4935c9d6fb0d5578789423fdf620ef1216d70ceff45aec7fa4e9788f85b0411ed3488eb49c47c2d423fc85cdceb0af1fe6f2760b0d4a3acff0c322cc64d9a69b878cd616911a632ceb34cde4dcff618eb3fd16a558842c85b4de234d023c48150aec6a9020d2f10cb2ba8485a054aaf0a15d95e3f89310778a95a6b90ce3f82b8ce50cfd761fe8345842cce83136619966f578671dda6b13e8a50d730cfa1bc65a84f152abc4588151cff5789734c61996af1fe8b52ac41ff632266ba4f0b24e899e622dae75cdd4ac110f9c899c4c305af15187279a8699e47f1fe43dae83a2c87a5ec6126619fc3c982971f665abc8b9bae51a1f437b04222a0a4e4e4d9a6b9044d2e9b1f689c650b998cb42e1e0fa830de3ea6c3eb2e4e08325dff197591349d4769ac53b5d))))))))))))
(br 106
(br 125
(br 99
(br 127
(k 8 12 0x1ea0879892244dea7f96ac461976a911b2745dc643c4ea489772d54a6c1f4f54b51654a8422e88a13353bc5890e5ec65062448d9fc418419a4874ac64a95d891c25190e699c444ce2295222ef0a94382a636875087526687889eb13237014dab443d1b808693c499d148dcd62223535848ad244245868d3bc4455a9b09161aa65a11ac343cad21e9da6a8d91b6188d28516f32724ed431035396856a272da58206a72d878cd1ec2aa6a2f48d1ed9b439fa0e32a7)
(br 97
(k 8 13 0xf29b4d5192224452d0ee4da331b4aaac4d49b1358aa3522a70794d866cd4955588db4c8d115a3ca434d031706d4d89546c8c424da1e26d969154251a66cd54e26d669911a8c9194a91146d09215361031145c4f9e72d11b1b13646c247892f1953af41172e98e6a46d2d2e3154691b11b2945da63ce3218c9b05d7892b66c65661348d12b232331719a428338df594a5233555a848b83b8779fbcc3c51295c5e4a48d3519aed1032d12d5150246bc6320852353e4890779a9c989e2b309f21487244ba2451a244f366a862a2544aaec1b4812154e9f11b3c4e219b1b0bb2d4a836cb4f153a4622a9)
(k 9 15 0x4651511b8c895bc60f2315a5da328abb44393e3a8a91524cebaab4e93f0969952a41cec75568751068946c3293f3a8e3335ec444e515569a62a454ab5762545091154cb48c929445de224991e4a19aab566464ad1a6a715abb3e8ad222a712d45499a969ca2b3556a0c2232d54888aa55abb26a58dde284895491a4e8576228acd55aab4885e95b351ee8ad1c5ea022b62a96c8c368246baab4e8835e839aac5d952872661533f969d55b114dc4c8c9662f45d8e735568b32ec9d2b44b89920576bd4d829da72d0974da742ec814daf444ca74d89588329e775d69873136399e48988334e6e919aab622232b106d2327d698735ea9cb311a2c632454911cc2465a95d75a613b419a65da466aad79c24378f112b3316256cd6321561433556bdc509632d8982b66b1325a2b6671911a69853d1c58a06330f7982056656c645995b0f76848cd44b4fe4b63212239cb66a83078a865a4642e9db4387aac4b92d3992d0e696c6411a737bcd506ad1e243cf18c8ad9aace2ef51094051910b1141915075918910eb2b88a6d521df152468884894315464488f3119aa0c404ea1e48321c96a8a7588a6d5a48c43c4488933355d919226a1a842a64a235ea51e32952b44d82ca6e9223480a6ca68e3194a87f2549b54c8c4893643c4cce3194abb4165360b29b4e859568915489b12d3aaa44cc4da7689cfe4a26d19a29c52b110f5488914d88ba269123283508f544c38c644acbb38c452a2647922a18e229156cd5564453526c889111032d3f91b12d4d4f3114d9de21e7126a91bc44b51ba38a79ee5687c4632951193884acf29b12b19888ef40a74918428ff179a91b4383ce2aef22b3540a848b95f8787b21e32204a18a84aab447cac4a90f0f88aa566cd)))
(br 94
(br 93
(k 7 13 0x424969fe75a5412b1961a7c8c90b84888c2c1a50641cf31966acc439d6848515354bc261612a4b53f43d06ff44e32ad10e1e24465a8cbfd1ea9012b194467ef12622049588a272d22637c6c97a8f093b94750c47ccc8fd5ca18429945b47cfc4fd2d424cb2f2529a8ff4d4cb1b4392d4241b65a84d260e263331e33f0958ccb492c252e9b)
(k 9 18 0x92aa57229d9a9317210e952329d66acc4f94e232a754b0c59895495013b854cbcff4384f6a29299a9b2a466c654e4bcff203571524053747a48a72b484a3e4268e9f9a84dd5c40572898f3405fe4f59aa777854a7c66ace2e7311927d0612a107194eb356607929e32cd1255caa52627cb32127f9dc599726690b849fe871523fccd8ca9c232cd59c5ce70f08d8484ae4aa95c8a96684d62254a7d8649489a4b091de26a854f95b1140536f7088aa4ad498852a53e0a31127af115a44c4493b1141bbc84a344f95a92aa54e107132564d50b0909f4289fa0d3a26b714bc4f95b4554c4536eb16221e43c2c85ae48c89585b35661179ea0e8308941cd4799fe3fd9b1910979a028d5388d3ac444e24051ab94f8eb33488ae5523cc4067f23202872222468dcbd3e44478c8c9193f7fc6e0246de6a71067989f8dc1c8493e48e02f74da2c4465a42d119990b40427e9b419ee2b667111530f5c887c94879e31913643d53114059a0a7222809e69b20e7ef109b1de4da0e223cc3499a9fa0e332d25a0a72c5072d8cc3dfe1531114f1904faa6221073f8ccb488a02f761841bbc54c3c568b954845a0c96cad361729f28a96ab4a2a0ddf11758b11129f0f2ad0ad9aa3491851a292f27ef39287fc7c809e72fb684bcca44c948095b239aa6c112a728899bcd0f408871cc538f392a6d63190654091a3cd62465451373556c2e1297))
(br 119
(k 9 15 0x2663c5a6445ee25c4b87d8aa2c53b4c8d9ee22e2a4653a9b98849536f71ee9ca2a2b54ed389919232974cc45c6dfe10648869906915692315ad313a4590a8313e14f2334d221f49d41bc67b1109ea2e724e50e22d4e2749cb4d2f1911e2469b368911fcd322e91a2cfa46c9b92ed356c55d6b108d9653a2448da756215a1cd4f1b7f824d2224e031b12512345927154892324e02a1236ad66afc4393322e8ab4c4593a76c6d4a25a1db15a3a7256b4e260f350c553312f809013cd1610179d5c115379db39a7c5ccf1b66acc7b826d22f78994f4c479c6e021ef5d04a9e4972a68aad1160da912b4e615b455484da4426e8a9f28aad7bbb44ad2a27c4d93c4893e569cc7b88769aa44f95a9736cb62208785a467992b11a76ce453bce668b10b3992b79845aa64e6c663196459372319626265458cd4c536f39f850ce426dda91162ad019503616688b98bce66970ce4dd0e19abf2b54e1b4a799b498bc6c29f179ca568087d235e64455ad31564f89314c91a6e720ce9327c9ba3a562c51156bae2ab9)
(br 89
(br 105
(k 8 14 0x51d070bb2a65a2c30f17687a6487a85da06d274ad88cfc5691510250cd5db474dc4c8b8a6bc6323c6220e69ec4454c661e10e5322278a3c8ba8e678a895c45190852fa4b1b0a79e8839593d5362e496bb0f0cb153c6622745da1eed0fe33a2ead89a941b53e1b5364b53226b5d5283c9364bce73556c249284d9962a45509a68445368110e3a91140aa42ea848ba565ab912b15a76cfc4394f2f8c88712943cfe164d49ccbc96cfe2683877036d7485978a176a1c76a0e3bcae1ef5)
(br 93
(k 8 12 0xa512acd1721dc8b52853d16a566c2c5caa4a38952e60e9b12a4248d8cd84d1c8d9094b647074d91525b135487a9b6174914a15c8ca166719a22ca94654a772587f19a8f14a778986695a774d88a8ad336361b52f8995188a6c8a8a0c4dda88aa48499a425021954a948cd888952a5db190f5a69314455a232a52559b0b43cfc2949288189a6e7e2330b226334ed8dddc19b19446668d8ad84cbd0e29432ae4f515a4a851112f11e54acdab896bd452b344b5724cd9b1112b5c99b1519b1b040a959a56c2419d4a7a85ca0499769112c55a2943ba059b13a392d236ad4248da12a52564b4cab915a204f152b366f35)
(k 9 16 0x20e9c90b04ea6ccd85c1e5613b1913b0b1e253d3b8a892cac1fc6d9dce6323c4455e74f22f3b858771e26754a94216a529cda455dab913922af39a85094a4acac5292a50ce6324644062f3b1e74f858754ac8abcd52cd11142e024550b79a1c91a72455e6336024e479b350e9b9fa2c3b572618808ad3367f571554953d13b493fd1c94c1d36334227473f89ca95162548b66cfe324bcf310e2e4cd1db39338a126c43b355a0cd3b90f1579cfc838cd2e4668a176b0ccf2b12d5c93d6184499c8b66c5d520aa99d52c32e498cf4898a899ca1618a95cbb426f133f90944ce6ad14a798955687329c8710f3f0adb1c5c21c8122552224958cd1ccecd9ac6c5c887263177a9091424b52a7695a4e4f11cc49531788e7174ebd42773940841cede2204e64c53b3b51644d3b05f9dc5cfea50895287f50838dc53a2764710e8b9fc969cd2acd8c8aea744590e534ce45cff3b2e509232928ee4392514b318bbd410f3f508792769c9319f99d2a4c5254453acd858ad11950bb48ca2a283254662632c9d98a94495da5852b41e5ab91634ecce2826d8b88921c4be269d90e7f9fb35530f)))
(br 139
(k 9 17 0x3dd0623687d05194589f116a769841a2c5688b1cd4ed39d855bde26465350834bcb5fe052a7d173f0be4952d4650622c4ea544593b2513b194b4e70f097a1929858245064b4e6ad9abddea48c7aa0c12b0fef596a552248d3e4c4458fe9113d1fd16a508b1fe5af541820d3e7f56cd420d2e2ac4b52a9724641a7d3a48c8345c6429e7aa9048cb52a5688ca54ad4f81fc64ad53b4dd6b10a1c3d160712353e56bdc14258a2cc6495310814ec64e70f7a83a8ab29d22286028b66afc478eb538cb1ea834b842c9aa16ad216a895194a6a96bd506971d6468733de16ab4a87598c1e4e2469cc3ad1a4fc41bae6a971d62869aab50725af5419fd3e1b4cd07fcb5ea1bcff80a34ae89f2962a27cda27dda669290b127cdb252923699a76c54e23d4525394093176c551b43029cfd1ba19394049cc6c95bae464fc46bac96bd507350fa157154699b0b4592d12e2ad3b3ae572508d334ed41d162474f5852b55c555211654a9e244830c652a9a96cacad75a5c45a0e56a9da6b90d322a96ae52e1233f1399f9357b9a697528eb27e96a5c9ca0248b4d4e08369a5c1eaf74ba9466891758777b89abdd2d4baac4b9a6a74a92d071298a54d6624b5eb3f12d45535468ff1b0fe1ea8d1e23c91aa525a46ae66a8cbac5c87aae4fe2a2f54687aa845091aa59abdc25e4aa454e29c3c88533a854ad34f823542671fc4b5229cbdceb0eb25ad348a9c284b9232a7226724b4cd3a83dd9b2527f150b19de7f2d48a5c9288d9a7154688db2ca19e8448ef3f96a7d52c3)
(br 84
(k 9 16 0x1d651d233b44e8c3669db4189c942b50e2e4cb23c619dcad19a96a6e8e58461a85da3346695b31858a533425c32a2ec2b90a14b94e3c4a13bb0c6695a9b91c541ff31295622269b294569da875d8a728e751da9f2ed8719053bac9b0d34fa9444cd396a45620a7cb52e6506d9689166a6c1b4754d9a6ad5c8899fc8f19c3b52d899d6772668989b2e5a6875d8a74b4ed3348a848b4d51928a1a465a6d0919e8368ee32a465af161c448a8d3368699ef13968a51368aa32eb4f88a8818ca9c4691b66a8429c4ba862a095969b412e891dd9653bc6229122a455a626c19d124d8a123632a78dbcc788338eed3508244baf11b62246cd319653cfca5236329f61836a6c468a10f340a3479996c31513f115c9312663acd336c455a2268f226968c38d9fc5694a618652b5726712d898389b495618f154444e228ccfdd6771124b489cfc36a6cb922248ab4de4c42791b23cef132e5a6875dcd44b8ff3ad1e4944acb498a753615a9b12d83bfc2b4eeeb5d8cd3ac969da4aaec498ed41d36d323242d378a8751b4714d92a976190b156524284ce4bd85db150d3968cd3b42dcb4d333896ccc619a66d4bc45732b)
(k 9 16 0x852ac83b4c97080a2d1a3de16216f74d887a0e9326da64444069a3dd9b0b4bae42164f2169d4d9d66983c61637bdc87972ab4582329b7aa74465eaad0eb8cd341fe9abd6332d4bac488866aace23acff1d67fab4a6a945294f5594f38b363222220c8b78a948c8f34d1fead06720e33a95060d240a952e25c4d5e27719d56cd858889e24465a8d9dc3c652888f53b5234465b070f51c63219af185a5d36294b910f76878a9616f514ac369aec5f9767591b61907116f7222975c813d265752d3b5154594f3ad2eb9147a89d64bb0d1a2e4eb09583aec8da12f74d8529474aaec529d661a5e3214abb0454db3b529117592d2b612b11da5d93725c6752b0da6056ae4c39bc5430e6e15a7330e5f091ea32d4a06d84a2a531ea1b55a835c852c6450c545cc25860ba36ac488898a362ab945cfc4b6228c84b47936ae62a84aec16252bc63288856a9426885508a152b0e2a4dc5895b2f84b4c12f2f9194b4e4f12ecad25a424dab18c833c7e2a27ac30e6419a6b109736ae45cab622eb0ad91896ac44d9a6ad88bdc568ad52898c557217676d1446cc58611aa714eb12e4ad758ad84c6e6a9f)))))))
(br 105
(br 119
(k 9 14 0x2851321a11b4cc76029b11b2863a4750714f1148907435113b44288f4986d438f64c8ed3ac7536a92224063a222751ec3a8f70d40480a2276848bb55641d014c9332233b3dc75365049114e1238ec85329b89ab42ac9b1422b5460f6a94dc741f6261f49dc764a56c45ee1228e843c763647516a71e694a221b4ad8a91506f22e9e1d682a98ea6e0e042cd48da9e3a871464b8da3e9398987d2666d8ea6c2088ba0cad3489f445233e8a126caa9421b49fa727d8ca9e3aeb86ac4588ed50a0283853eaab123a76a848ec1e264742a4a18eb1c4764b2708eb1e4623a9993c0449c91a655a22c91a663b074d84dab445842a86371d52acc9da0e2749aa863615a4fc4c94f271324ed4f1b8ec048888b8ec1d222c44ad1b14f232863b011da8e83e8db1d58c34445220b29d988b12863b074dafc4742269dc76828bc45ee26c549172b1264d94ead1364594ef30a756a7a2b51722ca796c444d89326ca2a2e564455a26ca715953d4b97a2de71507d49885538a74d9431417bcac96c8d171d8388d266a10fa4ed4e458eb2f04aacca725d021d5431722258879246852b2499f48b9d5431d0474de9329e4288962ad8692346c2553656c9c4ad2e7d1111571d9584b84baae2b4f91a2c9093b26e3e1574f11b2191836a6d3b9384753d91cfc918da9c2967b4b8955994e276572371d55c5e02b9)
(br 131
(br 134
(k 7 11 0x612044acbb4aabc1f48523516a725e91a228e840c8d2d5da6c25e91bd4a725e91c264288ab44d94e29f21445721115c911acaed8650c439366186545c863aa9042c8e122e52a0fb2724f1d096aee5f094dac43e972127456b32b6188b2432b15a95ca44293610b0f45c8c99c2dea46d2145c2a4858d8c793b0c4987d5bd763aa1)
(br 99
(k 8 12 0x14f1d0995883d8e68f56c244791146d4e898b116ead848a107b5bab48d916a78ea448e942474a15987b23ca72528e9bca0a12b756bd42451d8d84acad1d23a1271d8da9d52c315a2b652244938e817e6613329adab4f61431d23b1711d45d11569ee9645c56532489271d8d89123494ad6992541bd3a2425d205424a5174aa0c9395abc8e84cca51d4455e20248e3a9959875222911264c8eb1d54894a640e64251d36d24952a43fc8533234455a9b)
(k 9 15 0x1774d0a548d76f51e3290b92ecc391cb4579236190b09b61cbe2a294af2269b25ab9136c38888b1ef41136c38eaa426ca0abcde29479a16af618ad1ea96891bd4a556a642969a96b0d7623a8f2b4a708f28297a468ea6d32bb12d11e25526204754dd04de46c9b53ae4439262565da4d723cd4e23a7529a96aaa8e9b53617679cb52ac35491d23aa1053bd53a29d4ab714abb09b2555209a8f2845da554ac31425288129c32a9a8ea94da4254b1cca7c54a946ae517210ad8482655b15858bb0dead9487888196bd498c0456c26460eb1b25a8d89b3a88da46529e48550a64a722c246998089926c8b58c263a2e493a26a53d45c84cc8e134d1322ed4a116a1294bb3d12a2bc8b5093243d52116a91169510997a46995dcb452dea294f541a1e9d08f2548889591a6cde0f29b8492f2d6859bc41a95234cab45293a2965da96122849d5385d2849d0f2508baa54588d873a59374721e50916a548d331d908af1124aa6c47889a944aae4af0b988a6cdf33123909e223a835295e45456ca496c8d1d4da641e24b21e78a42f54754a1b572475368b25a2963a23c8956c2656b313d90a5a0f68d22e2a25480a9c8b6182349156abca71334b55e950995788da2aad4ad4ab3052c565680a2e622565c9234b898a714d4b532b32024c94a8b848af27439a642368550a9442922a90915b850c54176972152a2e3b17)))
(br 123
(k 9 13 0xad21ab109786ae45596253ceb2128ea4c8ba1245d0b4769eab5c8f50c3090a5849092770d75ac45094ab70eb4b89da2d6eb941cac8495244488a1321152475015595b0d5c876c349aa770902963aa985a122a61ab71250b754c761684845a844b90aab23aa986ae6568f11d11a58cac56b1e1230d35173211867695ac78882b58f3b0c7568b18eccc6195a49d6211661c45734315a54849c7440cbd721bc8b4b5632b86a6c4b56e2dcad1565091120536b9136b186849433c5cee1bc92c2d1e4dae45289155946c34a81ee3a9b096a548d3b842c751e2232d4341b4a71d4dae44890e5c95a244ad0ad9fa571d1225689195bb51eb70488ce8ea85464389ca3aab3b8ed036cfca59dcf71d4db0d5206b5191d47aa41f4830fa6b50adc09691419230fb3b07d9da0c6b106359bd465ac2dced1ead0c3508732455a1cc50b0ceeab13a24699569110654cc75529b63c4c4e8c326d4228572142c316309142b9212619728b8b8c34441cdeb0f058d6e76918ad908ad95c244ae1261c5d3e27685bd42668b2f876a7d361d51d4049f61a844ad36b115a2048b5092b4dae61abf)
(br 121
(k 7 12 0x4ad372ec25e979590f9bae430cb9908c324e5c8971dd5e10690a5c47c9d872b858af2eca787a54479274d829c9b9388d2863f356194f4dc26d4a58cae1287a7c4952e2bc4767ec3119475871f3b88aa3a92ae51e095929daaf0da4695aa787aa41432b5795a0ad8e849c6d5e7aa9e1e29c464da1dc45c64fab123646c41cee6e06149cb68f15e4ee6e8395ab612c7)
(k 9 15 0x2fc39acc1031910b2b59a9444d2baea1a2344ad13aea9a9990ab489890a1aad8489514f0d12ab35c8b988856c242ce76102a125656af0a740966234a12ad162bcb34aae62f0101dddabb4a829d16b92762649d45afc14750626ed4aaee4212b211164a842a2d4eb90bf9988ea4685538215162148b9dafddaa18689929c99a2c5baac9390e2154e1166d5bced2b14a308a527499988add74854354222c37a66431d1762de568682749537d044cc2643230c24352b4085387340a9430a5440a7450d2b44eba5da66424ed2b15e6121a8550bb566116b30671cd379da26a70915695924cb750c745396612a46c849156bb58ef5090c3c5391d48d865692b12e50c8d730d7a8a52e458935535192328b528af122a725c95a2d7256c5c2057214e4da2d630d11f5384bcac8ca9c95a6d629f84bac579865196e3d61a2ec5c880a85870d4780ee975c95a45cc309f9f55e619dd430d186202c386a2e952a63e2a43b986186a17ac3428455ae440ade031789849d86a12b4419162bcab3b9274788b5b861a0c91945849dc84a3cb74bae44cd424dd0f11e5dc9d2af512a14a955d8aea555e284a961bc65623aa127416ef1488a161972424c32e5031708b61845a85727ac357e25457a1221c7348e3a9917257a849a91e57ab49c9765349d9595e26e870879ba2c0caa59ba6429aabcac41cdd4b178ebc443a124745da568ebc67e24a3b96f2b8784d50ea110e9515a2054a2053a3c52a6f1432542456a3a9993bd5670b)))))
(br 120
(br 133
(br 97
(k 8 13 0xbf2942951a8e83bcacbf28b0766a844c91d1068d335422bc3366aa14083de868341c809068126a20c26a5e9a5349aa9b1d45a3d4b17026e439767f1d20e8d9171e7379fb351620c9a89bc74ba8719a8157880a2c22caf9a89ba2e471d4c845d34398fe2bb3727e8d883a5c5d16106792655f1d26e3393779921809070cf3f41b354ab31968a89ab2d1a4844ad968da687b8973deb69b1568bab69bacc2693749eaa908af958579dc4c9367f0ca368ea979fb2e3aa91021e66e1d4992057e24f0126212f5b8eaa53622c4764604da2a2caf9aa6566bd)
(br 139
(k 8 11 0x4791f13b3741ac441abc1cddeb71354a9623bd6e1352ea2c4ebd49ab357eab12a3accd255de204b72f50622a7d3d49ac74bd4791d3d49a8b74d5165e902cd5fa8c43c95a0287cec95c9e9a46c4ea36732ba93a367f29ea315b2590f398ae974ab9d91ba7a2e3a132bd06f9ca74175424e9320ba8b1428352c755e28487a569d202a50af95cd44d5424e8852ba194f250a2c8952c759a09598c3c43d332f88b14b3b17c7314aaf41c75eab3)
(k 9 15 0xaf2ec205460b2a358bbc4d848e8b2b12ba2a3aef51af4838f3478b119abb13ab74d8a347447646b77790723c474ca91834a55014ba6d7a0bd5b88eaf5eea35f92b15e66bcc2559abb02857f3f4385f8bf2acce2a4b33f5b89aa942a67e87152af9bc75660974dcf758817506955d97f2b1363cc838384193a9b5b8955d866a757f2108ea949d4d92b0ba3ec7562274a35fbbc334af958838391e5f832c8441ca4328fb1d4daf49b90711d6691d57cde9615e5292b66ca4438a521e6e3348726c41a956f1d9f9312869bc74f587aceba8b09b5d8ff106cd5f8bb041a47295db3420ebb66c852a1e68f22a56e3a9b0af908911ee9b2be3acb54828e9f1d10651afdde33420c41d16422fc2fa6e3aff1315151d4dc8c3accd5195e4797e29e77101a7c9cf74dcd57a1375da1f5d49cf521e579ea9d2469395ebd0af9fa1e21caf9b821d3745cfc9f92c4dd1632d3757cd44fdeb230be9b9dea5a7c75669909b5b87fa744ec748396ecd5f8486ba26d0766aed2a2564de3a8f1769b037cae3a0df1d4db2d52119418974dbac5187bcad19478a3658f74dc7425cf74d848c74cd51afc276724889c9229b668cb28c36a6c8c8915f9314da2e3ab7778bb28c0fb2b256bb7fa3c1de31c74fa20d9abf1e65da3a475ee3dd4d2471d3e84aa5cb723af717648d070745a6d7a2eca688343d3aa508b264da4ad0f4ebd421c9b295764de3626e5b9bd3a1c487d9cef1deb72ba1950f3745c7447483518a50f2955d877adc95859a796e43cdc5da570745b356733)))
(br 127
(k 9 15 0x53853c75deb106745dde21ca7bdd361df014754ebd17a2652723a9ac5c8e8fa6693a1f57aa777afc1072b4a829e3aa958857c1c41e4229ea98ea32a763818e568ca8c83a2c1f546465168f0fa23af7243074592d0a7bdd163dcbf1d23e83c85329b2362368d21e20e968dc65160a31cc9731c9c579171b4da9d7af303f91d8cc5c9ea568c845a3c36a9e3aa912b5190628c838c851a3c8ca9c9ca469b8ebbd6211a11946a2e2e27b0f0db1d54a9c4e62e27aa745c5394244937338ebbd6e26b1706351c7c44517579472b11751bbc79a2210e4b96f338ea6c419e68791f50c24c8b388d33d0839fa6e3aa75ebac475194e8f32855e1238e937879656e13a45a6c879067995d95abd2a0cea32dc1f5468c8eb28ca1a468b8eac5de11f1d2bc8da5679a1e3dcb78ea2c11e579963a991e648d21879210af31cfe3aa754b2c528cd2324dcad2a26d8e4650723299a568f0b12551623691d3d333e91f31d074ca6d7a23a8f12183a6c9bb2c12b0796a3a8b266959364dd966f54aec9a93626d4a2349bcd44fd0679c654229c26e41cd5d64d5163ad4ea511a8c8156e2969745fb348d9a94d4b466cd502a18b845d1d4ca9c1dc839594ea16392b2fc80a6ca58c74fd361c48d758810e24da144b53d5794666a3636a75e91d27a96c1c83921465e617c719584b9ee718ea6c465e618c3dcfc379124d8ea9c4b52b8889abcd2b8c89b98c9ec8457cac3dd163dd362154f3f8eb2d52c3)
(k 9 16 0x23ac723a49d364fd1766ace461164cc7596474cd23abd12511317668992963ab38d893a369f0a79789b32d3e4aabc8ea3e14a4aa6e42bb14ec723a4749b336468d85094b1d24a61b364eb324e49d3630d4e14eaf8f849e6a5789f95f274da663abd79c040994daf5e63bd962469b6189532cc32fc51bbc5f9231331d4daf63619aab0a12f66ac38b826ccd5fc6c5e922a184dd3ebd5fb0c27e9124a26e661c4448ef374853f61c75522c48dc75decb88bdc5f857c84a96591f1314757a11a45abd8ea711d24e266628ec855ecb15d50932175524742549d0caa9aecc493cf5190cb93a3b25579314954a4959ab3798256bb92a5495a2e5ea0c58848cb29d45c4e9378b9239faa56e50c798d22a4b71e691d0ca73d5ea9c9182bcef2579845ac491aa6561190ee8eaa5e6af0a70aa8b54ade42cb75c3c4f8a53362e15e5299b1145e5627b01087c9e9aa504ec861ef52661cc27d0b1b5390145b36462cd2113254820d4b2919b114dcac5b94a548668fa5eca44b59b114dccc20d2d669ea0a545b35660b748666cd1f4a282ba8295968f533642994dc8d7608b3dd7a116bd5da6c49d66a513626d7648566cd1154b5193351649d191bc8317645cb52a133214d84657a66a9e4a4ba8b12790a65661458caf493b1ca289b52e4f2153abde646d270bb49d3e11aaf1e691a2d4215ea11368b52c848d8a157c5c14acd8d91b45919264a557acc26d1719a46c844854e59c8d3222f2b0838aa333b24e20632f313d80c8d42c7079a4e995784797f274f8af46d4e10ac72ec888514e29f2ee468b4daf4a2a321362a257599692b16c5ea5af34449ea5a95832cb577234d94525af359849cdef322f1b53aa58707)))
(br 95
(br 119
(k 8 12 0x4345cbdc5ba0e9389b22d07142519170166acc7b93622ca745c45ca745c34435168bbdd722849911d83a6c5091783845a8602cd5988ec042f4998094e405117ba6c2862e8e92729c244de2154f1d08d244de40c5e02cd3024d59a2664e2643e95a489bc80a6a1a65a5063a378b8469023715a4d14211a5966d554eff51c6c5897213ea12c44d88522d6250c7422c978b850c9dda26ca199ae61a23aa31238ea8445a2e13f4ba2e46b9808274a18bc6c24493a36990be9d8b8cea37fb2c1328ab354628c66a645763a5c8b328cb766a2e7e26c4d88b66acc3362ea38d84da5c2859a123070ea8e9725551958922b74da2c13a50adc918e89745c4e88eda55548add9a23ab74ddfea39988328c469334953a16e37ccc92c8e3a9b136b9020491aaade6691b35ef0b)
(br 133
(k 8 12 0x912749730c7a99aa317609750b0dee25c4fcf74bb0c4b9ee9b2ec3e9ea3fc80b0cf5508a166a8d030d11a8e861c7542474618ab25e9a8d5c88d2ac9920283a859a4750914650bfccd4e8f511ab9266cd1227a99aa31324051a51880a3b3550b0e2e3dc7a99aab10a46956b9272216aa3d632b109fa7295b0cce46e02a186a2c2670745933213014b91d08b99d544ae3a92c8dee1557ba1440a5d8617c2de668310993cdc92892a6cc3aaa6ef7045d09419a51a24acd26a92c250226e93c8c93d55330151af422c4750d4caed3628445a759a22d8628cad136618838a393a6cc3aaa644d9861fca32369fa2d9aa18088e947332ec508ad518995dc9c409424cc3deab3)
(k 9 14 0x4e9cc5093a45b34a4a029b08b66cac23a9d38884c750e274a1669292131d23a71405371b0b94d94293850acc9491a8ca7c4f9cc4f88d46542474435214059b234da2e36c30459729b8685cc8c4cc84939233b5372b4f89b126ad06d0da710db014da6566bb14e2e423b330852691b1b33a858605ca34cea121e9d6597611a810468914066a8ca2d4246448a028151b0c21e9d3991955d1b49d4613b19234a1d5c46c6c4744ec66870f45b2e2e1472b0a3959362e4a145ccc48d43458a151b2c4d899ac516bb8684dc044d91aa70814b91b538459373314f1b26f2b1274091b0151b0d7aff08b202bd7f880af53619a1725259ab74d45cc86468b1212430926c8e856b36133591a7d560595ba74a10ff47542b911187a6a142ff468244e69d5b81cd6e9d2843d49193a8d031714626d6226d4222e23516a122276841d0c1d6768eccd169b5cc3596080a3536b923a80a844053555848e6b0150c5c4095610242a6d724047726a80a2d430d222839351c62e2e4a126a83a128d08590a6e464d486a3486a6e369f12e4750a07d86ce44cc74939234c91b015188d22271212808e24dc8c90a0222285389371b4faf586f7)))
(br 135
(br 89
(k 8 13 0x66a631713309132558cd50c9422e958c8b19282dd1741d748b9069d26495988aec745793b2550bd4464e6579193b422d0990c8e9616f5d436762647f465762de560f52e64689a57410bb2de528ca23330436c2aac8d2b93895a756e8cc24f24ac49d5e5290d5c99b291418dc7449e4212d2daa47f22d7266c8c33656ed50c1c5785794b213f89d22caf13a3b48b52c863213b092648b8587aa2c26e5c92a6f938f58cd044de4e85893a74a58cc24f20b645abc2064acd1ea66d7422e3aa087f1378eaa5da07b66a3aa992cfc5794a5c9191fdea4959a19b419183f90aa50fef5152cd76c8542f3)
(br 101
(k 8 12 0x44c4762615ea731bfc98a3a1de4af321211a42e4a8c857bfe5af54a8ff54cac2548b2a54a106234b23fd1d32a9429dfea95b89522c45a0c2768b7b9eb43096bfd2b1311d5095d4654a2953e2627724b19099a3a82f54a8a711653c6452a628e9dd52f35787f9e6a91523cd0b4ac9509052adcda3dcf5282ff27af346a2d73211621ff191ea4e5030b5782bdea9d9fe815b92b11d54cf44b5194a902f59984bc9ca90a97fade4613d11b3157bdc2749722d6e18c1e48d4a9cc254e61c52e254c28357bd41068b5b88ea8480a328d1014651a731164a8953ba0d5effa1c5c5393245d622c612116932acb1117a1899ca4a1c5d1aaf142b7226759722863aa97b8b10939cc8d57a64a113250d2345aa444d5e50a9dff0d)
(k 9 13 0xb1c8c935c8334f54a98d5eab15ebb17218d5e425760a945ae4a15b8b92a5192dd26eb0a95590b21b23425d62ec0d69727d7225577210f615e955daf5e71f090a84ee5e8a91093baddd615e2a4775c95a8d0f35498ea14985eab438829642ed3fa55762648d28446a3295256172ed3baa4c755c4c1264f9ec14d4346a2d7211a5cabc930a95ca2d7a0beaf142930af50a2d8e07d256ed38a7c31d32ad0e289891c85ea10d57ccc908e299256ed93a55770722618e89c6484a264ad2215957657095eadc132bd13bae932c7569214652b075d822d1ab9143465420fa4ac65624844a8ed90c655ac70fe22d09468af8caf5e608b45d723cd095ea343cc9922e42474ff868f35ed0c90a1a8bc65d619aaf1ea25dfe4cd2557aec928b945c845596f170ee9587fac4bb256af4a8848ff4caed5abd85a0c22c50aa41ed5250d168d06f11984a04f64248cbfd1625c8304f6728d579ec8c84250319418ff46a2e42bd07aa135b3d87fc65164843e95a1fe8b5e93b194187fa328b5086b0712b721579ea7b2127f9ea8b46b1de603d5168d08d2b5e6a95c8424f546a2d6f2123291907170710ee569237aa34a95c841c64a95882a51a8b5bc347990610656c841a67af315b0946af5d6a7)))
(br 85
(k 9 16 0x132539865b9164fc8425b354652a4fc5c4766e1dc234794fcb5198f8b1162509173314e22e6f21919191632d8bc3448d721855a1625bc748322ea74591753c4d9238cc7d3f090c35d9d61deae30d1f1529b152cb4b8b322d6e21a0cd9acce2ef58c899895ccd2a86bd4598b38dc066f0b12d89888a3ac78d84ddda22d1d8b94f1b5c8a12b48da2e45e3214f1b91ac448d2d8bae5d628c0b38ea94869238eae5173f05cd3e6e4762f1b22e5c8a124450c74ad5bbae1612191ae44d9234554a48c4f410a53a7c3442c76468b5ccfc91b1c6382163ac74d845e3a56acd4a29e8b45ca75cc6e02ef12a5493321b1b6389ac25114342c5d6266f5579870b05cc744cd730d85a3e6e2bc9b1362dc7718e9b84c8c9d899946835789b91c2e56214cd0cd9acb42236d4d891122c33366a48e169510d8d848936a10732465aad5b82350611a6720d861ea83668f51ad22a1091669329b11a1fc22add2266936ad9ab1c26ca0b364a50511485da4e52b8693917248a6b2b968911223ba843b4f631d2b2432d8da6c19485a0a3e3aa989896a6442ac42466a888f58687ac36169509196a1622eb930e1a25a918881be66b92bc429123f8973bb0c9889990a232d0891d666112af9949d0a161a144d9d627418eaa59642d230a0a4e36859253b4264b12a49d929db1d91a6c24a8bc8d6ea522e5051711d54a1aed8da1640442c7517152ed91ae44de3a9282e67a2c63b4145d258893786bac14654a84488b74d89b50a764a768165369d1da9111ea9132c7054a45dab99693912ab92345cbb4588992c4a94d94a12647aa48da15731da0c4ddef7)
(br 80
(br 145
(k 9 15 0x3f91665ae415a4fc6c8b59b344193e2648d9f4ed56a3a9b04b916b9658cd2b493a6d670112759823b1b49d4a4959ab309b49d2e4fd1b45ae602f308ca3453aa44d98ea5952b718e4f52d43502b15188ea429723a8b1deb104aa32ef5191653b1de622c49cfe45ae4b76584ba049512d434ea1bc939d63a4b851b2d2b33aa450d194188c99d176591b25d368b11d4d88ea031b53b1d86ff19a61922485e62ce4e10a9f2a4429361363bc75528b0ed8e8ad3b490c754a40429d0a45c75722148b6184fa1480a2d9ab38d88b11680acc4c90159a6c246362152720237b356611b4f96c3aa6d52c363c1c1de93ae52e1dcef2a43be66971076691d58a2d361deb124a3e952b75187a92566a8c0cf1da7a2d660ee4fd1b1de6e43490a1b1b83a2c33a8c90881869529761c2c106ff24263c1d13798ff3bc1f5de5887d63953135191d23b0115290c1c92c2c5896e2b58e3b553134d91318f0724263a6c26e2641d1390a3aa961bdc4a92526cb12424b52540952b77b84756223aa35bbbe163bc61a5456aa40a79fb0d531d09726ca75c88eb2d2b6191729d6f217f8b922f2b08b61c74ad1464d89b45822d0649d3f294857225ca76196ef513e20c8da7d1d5891d5b8b756bbe1aeb)
(br 140
(k 8 13 0x2c4c32de2f0d23a3363616f1775bbc49d664e4a3d2d2763bcc30d2a0c39ba0d162726745d6619a998b79cc35d607d51c4d1d0c228cde47516cd09d22d2e28d6eeb77822ddeb1242af116b3242c379c2c6388b85889a6ca2abc3b51557a4ea51175693ecd475662bcc77988da2c3ce424761aaf1e68eb1d870714e2c4ad77a160b77792a54a8c29cb6474ad11a3ece4de4841f6969dce5064db1e2628c8b2dc8e91741abd9628cb72bc5196e57cac28e1a54c745489377ab445d5e4351758a0dd622ca92c44592746c7d22e824852746d4ec779820dd6af041ce55e4ba044b88357a5421695cfd4b3ad0626f2179a2c4594b41879d2c3e9e71b53b1c32d1325a869d6723365625a55798a722496a4c96a7e8b8eaa586ff)
(br 155
(k 9 16 0xb18ebbc2a58e0d6b7254a97fc4c5c99a22ead80854a4eaf15f2b09f669da10a216923be4254d051721a54bb63b1b83acc2a63643437c848d917431154851b4faa416c6b4fc9d5e4a420d9b212428aa348ec9c4893e24e3aa963854cac54a8c20ca59dca995abc4ce1a8e89aa0e428b7f89dc3422e1a6391d54c1c2bca38698e47553137bb0c5985c95e61c35ee0a322caf95c3450d162bc1d54657916c354c75fecb08b778cb12e45b0d5228c908c354bdc2a63a30deac7898126c793845aa5ef1d0cd30d8e3fd1d45c860e49c4b91b45ae44b9464851663b0c22e3a22d9a3be3614a669fe4eb380bcc45d2a2a5ee053adc658ee53b0d531d7f8b588b61bd4ef0832b5df171522dcad77c74618a313349ae4b730cea4acaf2c4c3418b156bfe1aeb12a434af758b92bd1611d49572f72dc3dd729723a4188395abd9612a40502af10215aeb77ac441952b7519334fca322caf23625c8ea028b5290140c5c7b8f74b90120d161ea83a0d5f0d21a1bcaf0ee9722c9aa1e3aa96182b54b1b11b8e837a059aa31864059a46e3a8b21a06f22e93451fe3a41cad80abd670b)
(k 9 13 0x93acc30c6f9c8811bd9a938939bca730e96c71174abac938b78b889a6c2b51b59b3465936b90b78bbaddf0d0b9659331de5bc5dd6106cb6181eab74e62e81033a4c835c876a6a833cd5e9513624476a6ca35bbbc45c6f5188d6185bc7536c71967684d9d5218e81ad8e659bced10e90b0de6a989bdc3b5de63856abc4db1c8b9db2b0b98b890a4c909526f8e8ef76c6d662568b12b66a86af1153351663a6c868914758e95c9c86a428b92b76a3aa961913474a5c9c23b4920489aa49557cac2a4408decd57c84ef15e6682d8dea9618c324277b3516c779c1c6392b8b82be569512a26ccd1074b9ab1e26196ef14b26e2679986c71130fef330d8e2e4b777d24799861943f9d596a98e8f53349b16e1d4835c99aeb32c25ca612e834ab0e1a3bc79a2c5b91332d5e2268d26d8622c7f5cd2c20cf3469133f9decd0ef758ef95a5c26e26475960a325ceb2b61883a26cd79aa642ff))))
(br 140
(br 75
(k 8 12 0x15a22d622b4968ad99ac5ea09d2b64286c8c4e96256c5e12eb13642506146ed4a88312a9b9188e9769b0a98ea9c26d7a20495529532b61815e834a952c311e4a94e3bca1a2d06b1057b0d2abb12a548b177ab5d6ff13714f275ea6a1865ec7c5d8bd45cde4215e52952c3958ad2f4b17789d27c53841ab656c725e2ec8b1f4c39b83e9868f1fe579868324a9b95af612f32124a847de6c3176eb2b4ee2f45d881578f53ad6210230abd869541909176f50bd84bfc4351758bac52b0d1e2a45ea0c99a5495c95362a5964ad1d1d6476669d2a4bd14a7f93611739475d6b10eb8b8b199ab5df0b)
(k 9 16 0xa32162f47594626d16b711e15f1b236c33ad4e2a454b0c3b92aaf6599dff390815191613640bfd7a32c45a94639169b22677a8d6e1470b19661bfd521fe9b0a6d04c37fb2d5f2b109758c7247271525ea1a90c6e0e9f0af4d8638c79088714f218dbfd0b518a975ab41daa5909de14eff54895a0432d1623ccb29c9540c842bd964854ea961822d02a71fe61aa42bdda5392146c9ac2453abcc2ad6384dc9c61c2d13040a8c8b538a929caf61bfc9a893a6c96a6aa740c257af30b32dcf316e58bbc0da76a94cd599862c4bd79c1c276a516e9b30e16162cb27266b0dff3f45881116a5ac42f458c744fd6e8bc4c5e96ecd85bbc848ef589095ebcc22cef5893f29717297095ebfd464842b4389029d25696b317a4cd2ac30cd45d7a25586242a52749565bfc4366e4267e8b9fe2ab3383c2c3b88494e812b66a4f441e974d1feed1da389029d0c2ad9091f3fc9988b90c1d7af357852c1029d5395a9b898af222bd61c1c45ca79d91713aa7a585693aa74d92b29d86ff28e44c8acac58cde120e70926690abcc3838968a784dbc13b3b53ce43b55a13b2153d2dfef363895076a5476ab44dd16a5908c709b40962bd84bfc848af12acd4266626c61a5484ab433516a590c1d761154599aa51176593a186811852aaf0ff4aaec30ab426f091fea7868a32748b116a77784fc244a93f4b09ba8dff398bac5d683))
(br 75
(k 9 16 0x111435362dc246228eaa43be2286a2e95ae596f708fa0d6e12b214351f4d84a9733510956adc2c6925c92a9b95847483a5a9c2e642a1a3e9b041abd2a5c9522a44aae5372b61bfc0ad99c851715aef8888fc847bac40fe5bbd5631726677c461a1372f4ac2f5371f0fe1625ccacc65bc5e121318ea22bd11d9ba3e2de57211722b51a20cfe5bc5c20ca75e83aa6d622868329c775688d106815c86119a812c52b0d2222b56e222ad5cbbdfeeb0a9479064d8c722d4e2f5de8a89a8cb93cdc468bd4dcae12f31524ad724194e1523a94b1d2422f613014d847e6a5ba0c4350916f21a792d4263e9b5d89b7b8548a95c8bd4d94eff24a31d4f0125622d4e2e5960516a33f95af537097981169b08b54a9e3aff05ccb562a889b29e4209b29e5ab11765b86f5c95b217ac3453858c34bd4d84ad36bd0e258c36a2176bd4342ed7b2b22e86b2d6e2e49ba0c4ad7a9b1165ea9c43572cb9ac25d614f3ad762a495ae586770e6425fe43484c7dd6255868304049d5b91d335728b09d5b88d5cc243352ac390895c948eb0d524cd2527ec30bb4057258a2e1a4cc95c851d12b92bdc61a4f0123a103494fe3e4bd354fe02196564051b095ea6c5c92a54b2e1616c6b1728b24e9b1730115a2b499cbc3dd7aa30f792939244ad47666b74dc2c4d886ccced13f80d3c11a36c0516999da9b203275cb2caaa3a56822d6226d6f1d7f84dac448adcb9132ad85822d729f1631d22e444f2ad86baddf23)
(k 9 17 0x53a8c1ef1312309236ff51890c4c914dab433453c044994f097981a64280bfc80b3410b44cd321405fe1066184ab4404ad7fa9d4629e95c849f21249890c5d0951ab456a1a3ccad84a9dd60a789bfd0b26266c1c7f9d628e4f0d26a3cd0309116264f71e646ddea751c0536bd077a8c5ebdc3de12c7098bbe6684884a2a66a0c91405170b4d8ef2261d4ad4550d77a6c4895aa775adc2a48a91576a129f29c3dd074f8a94554e8b7990749ca0a123bddaf72569c92241e0226690c1d1579a2d361528b21a84a564262615b0d77a4c84a7c48886adcf74585317a95cbe129b042c861a21612a775ae44d93e152ff45d162027fa2c86bad6ecb2024053612166a4f074f90708b90bdc849ee83a7d721013b9ee83842c1ccb8ba2c4d60295090c6d2783a7d4a4347bae495a1acb2430754880a8c4db1c6695212d42536246375563c1c869ea84bad4ec3))))))))))
(br 118
(br 125
(br 97
(br 141
(k 9 14 0x26c8cbcc8ca7c1dd36bb06d2ec7e8da67a38712560e2a450accaf1453892a9f7bb444785ea7cab2a4e2122cd53865454755c88cce52912268cb4378f7314a891304ac9b44fc7e4ac719a7e90a578fe27cbb5e8889fc45475528ab285762555e7714a5099da21729f2728a90a0458c91a9166a9c66912454fda7a322acaf68a558e112b304e69e6f4a89559b1c3cd4224aa159a1c51555899159b9114652a0f350d064a77115465254886316d3ea754cfc528ea2953114b454f88f26c1de6ea10773466e63a557624aa2aa466a843ba6e464d353a94b295296a55e721063a44bb5589baec9157846a9c8cacc449362ec59a4632956682154e4dbcc9f13e4daed7a11f3fd8e9b5c951344584d17ed545e8da204d14292a2247b98e9b1fad13ad043a8d14acb44a875488752459b1914e5ca35522a43b86758d6619cf768a4423f598aa7c14ea9334ce0ef5757bcc27cce4dceebb50cd44a8b9338284a9388a95999e8e2a47f34e6e26ca919e0e1bc0be8d5ca6c5ca7c668cd4aaac2149555855a54de46aa58f2b)
(k 9 14 0x5393654b1c57854abde6698d12a57713095a86c74a841d2ac74d85d98e551721746f638bb55a555269c447f89515c839f8bd3447f8959ccfd5e2a4bd11e955d8a9698a9256408cd488a92ec57cc53b68a558f1905dd4da2254bd294a99f89fa3e95639471a33f122af34c68aee2647cbb23e26c9f27296a5646c783bf4294b32a66e2a5fe11240aa67e4fc54bfd5e1424a91f3f0f54a8549dd42285e647cdd7626c668c742aa4548bb66a545797626cf269a96221e6af12a52b4cbb1a65da3c08f1dd2abb9faac284a541a7e12af357976ff04fc7c4193e5dcfd2ac78cc84578d12f652254a519af5918a516654a44909a25164697a7e222845298e8d26ca91a2fd1531109ca558f19838912f433aa4495520fecb19d674789bdc958d12a4b98f8b92a66e294a117250a7c7eb445094e55972a99f8102a979d4c9f1a3071a254966143354fcdc284a74095613e8d102a99bcfd5e0f29aae49a936a1083a6e9120656909429510a26eab4a89b50b445c8955594715f3741d42a95d93711e53b0423e3e514f59ba849092b28f291eb3750a5451ca74dd02a96989aa9c8c94e55a5a57896aac41922af68a549a9fa1d5360ce9146ae457826ed13a92b550914ac667e444d19689569848a9c40ae51aa90a74289b136b946b058f15))
(br 122
(br 140
(k 8 13 0xab3fc46d4c8b1e68127e428babc97a1e8b8a1c3d3f34d3e07fa76938bc3c4b9a69f5095abf14a3fc27eff50d04a3d4d2a2ac8f2953ebb01ee1e7baad222bc8a9ee5dca41fd9aab509334547baac459ee698f748a3c338da1e8f743d17398d32bc27e7e678aa054a106912547b8955d88348a3c3dd22ab5681ec7997e69904d3210732e8478f6d334a443a894d2ccd3da8426dee9f8579ec4d95e26cafa9ce47a272f72770f21f1739a053ab3071559665d829c9ba9aac558f6b348846902831027b1214e50fa189520666ab0913484ed063d40acd3a08bd9506691350f3214181cd123cc854e51046c8506286af26c698e69f4a9840e645a9887a669512a9a8f722a0cf646a455ac7)
(k 9 16 0xf29f0d144d763441ce2f218783ca558eab1ee253174589f5d8bb90a845c89f5d82ae1f414bc87a7e422acbf2268aa1eaf15641d1394aeda227c4fae4bf242ab12187850c553eaf8b815e834fc541e53e55c5d8e1a21414aaecad90c4c25696978c74f8ad90850accb90f6ab252ad2c69f7bc5c4f89d5992a2ada21664f92ab9928a12b41a5669d90c3ea27f21e8a889855d7e1eaf14387afe424c457c541cd3e5695f2109f5f848cb5724850f57d462e43da211566a0c22f51968b0a462ab922a43d1745430c8506ad24220e5a19a39d0c68cb61e254ad8aaad8e8d0f75c9762ee2a3fcbb1ee4b4f74fae61e4547bc4c408b995c3d661ef1315e538bf1eeb34e9434ed567fc3e42177470bf4e9562ae2a96c3ca392f4b9ee25b0f3dd663fd7713688306768f856b068f1507b2562a27ba9d064a4acb30a3534ee421727b3065a13a4a95e5d895689411cc535c9832d055a7440ae4c1a0c944e98256a7721a1c3d8e9b0af5689719a5c966c72be5a2bc6686350acc1068d63ab5ee0f34a9a2af11757833a84a9a442887f50ab5eeb326e51d662844de4296a55a2bb89cd40f69d495663053708d9ca76420f6b33044689b1ce82ad6385253a2765a4b4f7948ad2ee42b3898a1304254bf2b653211024a542b308d56b1e2ad3))
(br 127
(k 9 16 0x18e46d0f95a6c2b4f32ee36ef12a344c74d863c6d17a191b9a899c4c3cd8f1b779ec4d88da6d7643c87a369b6885395a8503dc3d1b4da558e09563c6ddf410b99a9de2558e44e6629452bbcc714ad12544e573358d91731c5597ed187a345e879a555e29c9563850d4d762a6a3a0e43aec2bd363cd165daf4568ad3366a1565dc8c5dbcd2ac78d8ad17a7507319a578d12455a83152f3638813457a50496d4d76950d15ea961f19141051569545389b569a41ed52505de4d887a9c31e82a91527798e31ca2ad2a8ad988a7176a16685ea9c2f4c74d9174eddead34d950a594136ad2a58e26c205e719234a9579547984db1d5a21e9cd4c23bcc8d26d5e08e77ab49b5d9a4235195597a20cf34655e3bd195db352a2bc7783ad0552bb0c715aa74d8bb0d249ab5de15aa7055b1d0a31ceb411ed531ba28a917af30671e48726d8e1555ead0ad2f44d95aa989a62bb152578af7982ae329508a2ba8576cd9a82892e54829de68b27e978caf425ca74d88b1cc9777b046690f2b466a0d13196f38c952af1134b891d5e32549652274177aed4b21)
(br 137
(br 93
(k 8 11 0x599a33f3bc7789ba65e7350b33467f23119599374a5239089b0991faad2566f65689290cf47779a44fc94a5a34bbd2e2a42465afd9b84199c488ef5291b4d9dc9284abbc68bf662948a511eb38c9a68f5327e485de08f54cfd0e2ad0f069689de294409a6429721ece16c4a88da6c52956953b914478466a69ac6cceb31365694a5e8956894526b1b54a1e8e15a4a94b2134c23c9aab57a68bf48da2229642a99bd041c52a598a92cd1e12d3face6e17a9b2543a926ad16677a944a95a3bd4a7908a3347d408ea3bd4aa13b93f1363ca7ebd1fa2e51b9a9199f9a6b30b32b4cad1438ad2a69b0fda292d9ab4438bbd2f2f)
(k 9 14 0x28220c9ba99e656a2e484484f64fd2ef3549a2af24a242ad1ee8aa421e69715af752a6c4093f52a3612156a95a6a71228d8ad0e6a524a917baadde0f64d926558ad57d1420dee3de8a24c9b25e42a51264d95e43c2b6a6691ed2f1568b047e856a55ee4548793f7994cad0ad4ba6d5209aab54f1b1e64544a65f3356a5c245564d84aca55af777ae426d5a29de61fa8ca0c438ee0f27353a4c46e8297897a9c77a98a739a6e1e2b43da1e0cb2156a6dee26c548329dd36ad09b53bcc0f69d3b90f4fd4e505359ba2e8357843d3f8c852d4dfa3cdde23cef1724b66e51d1efd34a0cb59e625b0fa9879bbc79c8451e964b61f5334a5e9b06698e3228e8343cad7e8ad7787554896a434b0eb331214a52da9c3c56a8ef74d9ed2ebd09faa479a9ca08a93ce420e6ad9acdc8c9154948a8a52a29192c667e1fca0a323faa4509195499a679ad1e361ed3713745ea64d65e9125e0e68abf4a99b8fd8bab49fbcd5e09d0a99ac6d153ad1c4feaa135bbcfc4e9358dd1d173d8465535597a441de8e1de6e4862ead698504549ed372515266c646893514a4ec651e3d8950cea50ce3da76aa8313faa8464ef92d1d1710b2910a668a9336ef353d855663194b48cca45491966cd6a6910ce3b8753989d1cc509fc488e7532b9454a44294532c844cd3faac64d2484a88eb3110aaaa8b292aa2a4918c92950cd4f6ad7b833cb5292524ee422a71b276f38c9a42a50e4944995321428948cd92a15e64b48dc844a94a42ca44fe332533d048ca4a486764b466c845093a549196697325a084e9231934c9289b2452a26cd342bde527b0d39482767f558c91992cbe1eb3))
(br 102
(br 93
(k 7 13 0x28450a562b351371126a7e9372304a8af50cd4fd26c25a574ad1b4dbbe2a87815d2a2558f4f8cd4c9095e12b19599a4528ab4a84ac849b888c71a48d98e5598453d478da94a18c89b3f61f41095908af23c9b5e919778fd12b192fc8ca85672f)
(br 89
(k 8 13 0x778a8cacb1a45ee90881245fb171214e9222452a18f2b4d890a7ef34ad53111070ef3289d90ef350cfd160fd32a542065aa90ab196a69163869294a9204a157c540df399da66095a7d4dee22e53cecaf15f33048d569ef74e93312a0f695a7bdd561ec92a741a4ce41a541444197556114953da458f190811ed362148b559410a92569e2055f5329e8caac17d528ccacce51c4dd4c2569e12b4f8c8f74daac0e3554e994ea19c3895d190fd8ba6a8c9ec5148cd565e3f519a99948aa321ee7b9aa85222a4ef26c6526aa179c6c9292f3892518f21b692f27e95895156a5908a9a56b199e4b4122a2be4a7b549552ac3db1e322767b4bc2064a8dd05fb0f)
(k 9 14 0x22e7baae568b3bc8a9ee2749b2667baae561369d0ef999ee732667baacea274b1a6639aae1ea91ee4b95625cf74d84b91b491fa46a540fd7ba1f4940a4c0a18dcd6568b8b895887a862ea8a832529212240a36c31507b96a83115491b0a129d160cf1b4981ec8d4bccd1b4dc55deb912a45d2611926c934ac844a8812552717879192a70f4184da549293646d2a45572a979abc465ee8d85faa44ba367ba4c465ee4ba6e5641c972bd061522bd1b4dc45e61fa3f55e4654e831fa888a93f5199da4c8d97207392d044b94f21a9a6e1ebd10716392c3d061071111aa71021d481a990fa0846ce3154680f32b99c451528f1b22a96a4b0f3da6d724550f20e8f11199a1e9b5484c9253dc3c43902232953484952187a6cf64651546a0c20d2af35788d264910fd554ea4552244521879c4222a0a04858795348c9411999d1c9985fb1c3cf64451513b0fa1a0c464e243d324648aa3522a70ee0e6752469e22b550f6a91068d9591514195c44a991199911484228eb41a1c3d3653d410c21c491a995c2c922999067b0e28d8ca5556c7)))
(br 92
(k 9 15 0x3dd1b2942956663830a6d7b4525a52a6b1708d2569b4ac3c4ac7ba1ebf8bc9463a46176c72633f0ad2ee522ee62ef0bb98cd63616652ca52d8792d49456cd448a5a4e54a2be6b4f8bbf46389f5e94f096d3d764bcac53d2a5754ba1c5c3a89f4a89d1069fa1b1cfe1e52d07b9699441d760eabb6392f2b4d8495234be7e95d542fc91d3e7e53e57410aa20e7b4a92f27c7b3acb55225c4ad2a2a4eac71374bcea0ab29d3c9b4aaeca084398f514c6aa1d45d9b65a1cc31d02bb063a6ebea9a2c6c549222629b4f8a29cc9356bdddf1109f9d4f60ce811d5662669b1949ba66bb0f219d032b03da5e567d2eea99d49a8ea54ab5de2a4ad11b4d9d58e0ef509f45092b3ca9419c83c6d423c9d53e0952355e4d4fd26a43e929ca351717136b32a426e222b49b6084db051ac79d89588d5089b88a548b88122e7b122126673cd028db0a22a922e438ce3f865c8c50ccd2e15c975dbbc1fcbb4452a19cbb2bea6b3096cdd234ad3f5d93511b17578515de949e419d2260a3441d1794a86369f152488b34a8c14b8970ea2b4f69b32860a6d1ac7a79352342be2e9512d0f6654a94ab307b3e87b4a89b3a841ab438a6d1ac70c7468bb2452a1369513679a56a50ce26d2279a35160aeab26ceaef0ea444ef96877914a51de753c8ef4fc8b51c8d98e57ac677c5c459233546a7e6315)
(br 87
(k 9 16 0x275a25ec651123621c6f25f210ada99e6c72f44f89f9a6829786f174aa9a6a6d18c88c91af78b8c72664cd6679c649b88a5445d1a22eb3698b32f45593b2106939a72d18c9faa51ee2b4f78b81dc874dd2abb8dcd48889cb4e2f250a5598a9a549b97c5286954d2a8b688d38b8992344f906952b58f15119528f34a8ab08323596810838c91a958b9521fa4dc544dcf745d06cb688a70e69526c498e6ad13a45ce6253074d88b9cdfa8309526e3226d3af35e9071fb1712a1cd4b1906752c543f51548832c8432c555a34ca93f51587cdc6993f8c84a94a7387a2a1cd1583ca488a321a48ca052a3f439907195289fc649cc5e4a9d59856c641e6bd2b633351534888ca767279c944188cd4d220d141d0c23507070e62355267878732ccd311a83568909218cc3c8cc1de695152106d14a8c1468731068714e7b1363049141a355b1563cec5489bcd5761367eca60e31c5d99641b44909a210655106655ea6c4fd66242ad63b4c494a79f8f32b642a9888419764fb441a469995662a5a2a5137689375993e20d371233b63ab62b45)
(k 9 14 0x3ab1c39a2a42acc63aec88a2a5da5488a863457e0ea244714ac64639ef110751bd2b0759a744f9768382867163a362ac1119454f747d07638a89159db1d4e34cf7236bb2328a91546eb24548cbdcb2a2b07a1b1d2aad12e465075d81a4714ac6499a5b07638f327c7331c3bccabb8daf41179f9ee486364541e54f1769a7c27ce646e2e23ca726e2aef22e1962ad1608732327ea2c8c9fa975e8779fa41c8acfe328b026ea7154583d454fe429193bce71b0a5a447f1e820e22ef3f4296836891754d23193994142bdc576220f48d9ce3226e698a915122732162ed3599112669fc6412b3777953599374fc55211de438d31226559a431b5d829e1e3f453b4e2e57c3fd0da277b048c9fa26dee1cc7e952931169b87af445c33c65528a8ef41e66242a925ea0bf48a9522426739c661e153212723989c99d53191612b6431710a27537549194a52139c3c19ea71569ace76a5))))))))
(br 105
(br 123
(k 9 15 0xa63da6c3bd36a91de1de7384890a122ae1f2b7a890c3499a46186570912290c3c48ddf114dab46390d4784854a8f43626b7017e1af54255a04fb1e123d61b2b4184fcac26ef595c351e0ab84cac9592b87b1c12599b1e3a27e8627c8120d2543e570d4d846a3aab10f4da06264344ac81518915588d435294855b132664364e959174ad562ac24f3795a3c2ae569b5282973555c5d270d32156c25dec108e8a9a1c353604dc755626e1aa989b0c256476770d50839bbc9f5688121e27e1aa123a0eb1d86aa536039a2d3b0f09b998a19dc35ea43423b3b86aa586bf22229645ebb1152842a8455863a22a94d6b6a5a56911253bc1ed430d998c7274fd1faef918a195a6c216b655936a5a56a58e81eeb64da749093ac707b99aac4eaa62758f2b0814e89b266216565f50c35ea1234b10e8513626c8f224993990a4ac558f74b2153548ab417c839593377822e576f9ba9612284952943494a4da740fe9b0f691569845694a102558fcb70ad25556409ed22048adcfeab26c7a9227b4ed2c8ba422248ba6a915682caaca3a869b16e51d4925b173dd2d3a730ab1ed5a1ed1d32848ca44e9571d5084795651256812742aeb2a18cea1a0a14529214952d15b3526a92a5a913d8a54de82275371370d8eaa626b3)
(br 121
(k 7 12 0x27d4b2123e2966e23e7e23cc395aa42bd5ac723a5689b2949b89b9ce4ead5dbbc14ea5137272869bc744e8bb9bbd64223a5788b4edeaa763c3c284a59b8a70a7608855dcdc9b9832b4f88d883237592927d9b8185ea48a3c182488c36f9b89193a0e56ad6387d24493840c9d1b14b375091b0fe478774989339cdd5abb15a4da2a204c79593714ec7938a327c21e6aa10571b64e9b10aa78db05df09)
(k 9 15 0x232814bc40d054ab309ba45663058f1d14a21522276931315a136ad638915990d31c4ed373990d2ed42b33a826cbb5088726d4960c342050d50acd0a2ec53c5c95a7c539134ad5644ca78d95923646ce7179bacd4b091562ad765b8a72fc5f8955dcdc5393e4aaac9396e2ba39a2d7e9d9087729c909022154248aac89a564bd4e11248ce444e42735ba75660d2b31362ce76bf1c49d9668104e8f26914642ad0ee2150e4ec8553937276a75f96e49c2b8f73b2b31d5da84145422aca8a8497a9d0a2ab394e89b1361e4d29f56b061a10a298f657a6ca7102b314ec11564d8a094190891599ec4849139aac3098247522434f290a6e86122b329c48686aa8f29b9d848aac83122b30f29b95ab58ef50a15f95527d82444a10f6c15692f15c9f5d8b32fc4d8b326e3690aa4152288f3458da42ad2365f85dc6d274da863a26cad11a1a47d56b0450840cbd36bb8985dc6c2b6368b9825da944e52211948acd4a46c9da455b1d23a123174e88ca455a2ac48a6c1152252a9c11a919aab58218246522ad29577137e91b26c8da448ea1495afc46c93a5f0d4d8572450a2ee8127697c34fabb28e979372ae2e2aa50a7c9ec76362051b26eb308197a3633a8576a521a4ece61cc4b94248c9c498731f469479114b935489644ae8e1411a5271b9b9dd762366710a3f8e73710a4d52317598734444d5366128a4ed519aa458ead02466a27e2a8d1d54612242a6d5613e8553848cd443c548a9f4a4a82852364795675508731d469142b483ac9eaa7b27c4de2a0aba5a369d9ccaca6e6a8d26a0d27342825e268d9cceb41568ab13e9b0e73b1369bc9c516825165f130ad55c5c4851e45d562ac22c9732a8423a3e6f2b22e27e6e27cbb9090f1b52b0612ef)))
(br 135
(br 121
(k 9 14 0x5092e1dd771309f255362b4a704ed0d169b6081e48d53a2d6e12d4b85f14a7750a549383b92e9589a6d772120e2e4ff177133b852972216127fa2d4e0f71307fc6516a71214b525334b98f84b525a9d06269b4b82954e9d27642517370296336590bfc92ae45c889c85fe103194b449d13a0c94968c6528a09cd2d89c86a69b41af429626294f54f927539293d44e902a54d845a944654eff13a7f8ff4ba6d7a16c9714b290a5a99cc475ea16d4aff23246820ccaa58e8469cdea474a529dfe8b14a44d437fa6d6e474f512e4947d3d5431316754c949de269b5db445b88d27d722971d242f511d485eb274ed5a06b93a7c4aabc45926b70af3d88aae5168d01ee4e9f5c873297274ed5a15b1524ef52555e838381eb193dd6c465fe9390a1ed197a9e47f8f507ab04d74b20e7a9ee4e1eaad2f632831224a93b8a87b22dea8d53b1c31caf16eb617d130c78cabe9622c4e9fc529225c98eb715e4894a274a590c667612313474cd13b52a1246448ade3a66cdc4bc97ced4a8489b7a83f953371375366a04848d1899134d92554a331b1ea578a1a4a9b428af5487b4859a9d08b4d96e495522a4b79fae542b3)
(br 93
(k 9 14 0x68adc12679638791c56e12d4ac9c4252d9389525e32530ad63895939ec5694248aca264ad285ea52add072b04bb4451e327ea54a93da3626ca93456f1305ca6e1a0754da85a221d52bf121345424353611d68a64ad284a55b88dc755225675226a58c8b925a28240a0ea6bd11d9b9fe2b4955589925c4aaae2625636d17e8750a15997a858487f95648e42952cc508a17f89555b449189556c35ead725214ab95994119a546272912d4a895a0ae65623a4ac8594ab44895e950b796a65a22333b1192dd22ad19a84a3a9913b1c4a0bd6664251d91a6d8e1327b1331d8686694b2915149c5ca6d2a2e53f2b0952ba91568a4ab4b9254f54db1c23a7aa6d830d1515692a1fcaf21a63add3248d1d3d53ed13c84fae468a64ad21a5caa57e1372922ab917213eb98a89f206122149b2de532b12946d5e4a41f653158984aca5ae4dd1b8e91d7ab444283a90b092471d4d9152555e5c91d7ac354307)
(br 89
(k 9 14 0x10915292c744dbd4504a194a32294b919a52c6452adc9b848284bf192824894241adc5c9569b7acac4654226d3721a1d48554a863b1b2865b89104fa590a66a74f64a44ad1b3396f4116e4d89b8dc744364a4b457d4c578754d90a66c6e8254d1b4363a33485949ed4219a9d23aa9282851218e9fc8ca5a948858e8cd1fa8510a4aaa682670774d8952859a4fd227b23a1d4a50ea9da0add571315e50468c747ec8e964752923b492528cd4c3f9fb239d89d9fc22d4a48ade5629309292cd3d42759b2b5f88ed2d3b252868a55ca6c1ee2a2dc9b948af14ab90ea42a763a4743fcec949eda3132129493a45529528949294ec4d362049d4a59a2944d87f5bbd49793f155ccac9591d86c6d43072965052952cf61fcb74649689d8ebf6764ed43918852b4494ca42a6440a1aa91251c5365552595a757e424a8c952903a9066748cb45493a226389066748c641faa5458892053a102a51fa75255523f50b4113a94a7612afd50d1913d7ea86998d8912269d2e44ed2499959ec4589b4289b136d10734e5a2714e8a5116752221257b946828554c75561525b0a995a36770e292a6c52a2c26e52237414648c937297b842aadea2325bd0612452765585493753918a98dc741fc9d5b89da534b8c881116ab09e4950a66a745bae65649492a154324a9b125a599b198d9ed42d7)
(k 8 13 0x7bae445572a908d1522a4ee7550877256a25b846abc4cea2a4a867760c347a94a2945054b257b8a5434242975292b7abfd6ed12a615e4ed4e82464b296f214b5fe0f72912d1f6534125aff4baf446445d4f4318e25494a5ab93bcadfe2544591a4a88d1cd52b96b89b0cd54afc2a57e53943638c721b4317220d8f2b24284972669eabf468bf21a688a763d0e3aff0d14d90d1ead14688eae552d7918b913a4291ac10f646a04136a8c35729512a4d96e4544a91a7ba1a7726c92a2b2b5caa47a875256f5046c85292969fc75fea55bb4626ab))))
(br 95
(br 123
(k 8 11 0x2e51b1717266838a15116b888a15369f3bc5c9116683a90aff14142c463aa913a7a88ea2cab668992a48c952ab6b9450fe42925a0b5c9f085558aaa8aef5253b1d4d81c53a42c2427485848a94de1ad709d84b3656b3081918869d5464f90d5c8d10b36b93f091a30704da5c853aa770d508ab155869d486a224d842c351155b5c485377fa1b1d0b9939fe2e445936ff222ab8ec8c21622494754de1b3b54b0c2e62e14327868c11ea42499a4f0daaa7426693d561ab94181a4345ea8d86a2e9d11a8bae6722749997250a2c484a12e666ef8e88ec64509414ec242dd3a50884a328151bfc0eb5586ae656cb)
(k 9 13 0x1f5731545c45d72cb24e45572668cb8ec8c5c84e9424d45093b555cc9d962e427c975cc9e470d1760a18690224c815caee6628aaaa7427666b90204faa12b66e55893a4d72bb95c24a48811dea4a7696106a4b3438b5e5629277a6cd709b959ae8b9984faa43a972232d75088a90a67102869727510286972d754a2c1ea8d68899c35522048521a755ea8d861527ab448483da859a127155cbbcaaa330d21235c93bd5a223a4fc9c42c261b23050a05de21286a84a94d8455a2a12b4a96b884840bbe2aa16686521a751361ec93435421ed5224d3f155ccad7707139468674de3a0bf171094688d54b5d4625c93a66d11338e890ccdae8b0a145ae409b999d438cad46bd090b5d469589b4ae4e22c4293722ceb0d12b33a5a0ce3ad5c1c50a3ab5d3745c7666a96189d030696758b893c35174083ad2c0dceb270819399ddea36586ba845084da85030d0d72469b1234dc9c4dccd42d1090c7451c2507107498509828151c9e565044295b21075aac34569431d99bbc0fb2d518282851d51696c76661f420e8b8e9d486883a2e3a8591aa576ff))
(br 85
(br 123
(k 9 15 0x45c8ba54ef30c18e7b4d8465223f11950919475527b0a58c99d66254214ceb34349b93788a1a1d632a96b88122e9523222efd048914e61cdaf194e90ab365ccc2824dd418ebbc0cd3ad056e214ad3366ab3848a935e1a14a4d891196928e29d2a5ae2959ab38ccac152d79aa42254a99587ea9eb335c59b2d2b9694f19695bfc92996d78c852aa459bf46b91d9c8c311a5988d2149561b5d530d9b89bacc31cb38ea6c9595a282b38ea9488911436be1413aaa63ab908e9cd7227485122458711d5525759b5ddf1b0418489728346a3aff26e564d4a914a5c99afd0cd3d4ce19e12464fd8e93e2a66e732822b4cd2153e14d1b8ea6c23aa9888674de12c359884a32b3137524b98e84aa247727b2188aa5ae236b91365cc745c8a96b84aae53e48492a7a1d6aaa98ec45df2326a186854d51a1fa8cc5d022bc9591a7eae46bb0d2a136a1296a514b26d42ad12a0ad254f64f26a529170bb35569fe964b53539a444d85087b4889126ce24fa588bbf492c6448a9eb739a748e98619e465087e902a50fe4d8cea1a0a144a8a13f8504cea1428b70e3194e92923b192a296c5c5ba333f1ea1d6aa19d425865a254758ccd522cd5987b1cc15b4b3d94f39a448f12207ba5a451d4e89aa6c915691d529fc2b52e2b4e626b4b488a0a5c2cd2d4ab714a46841a9682c10ae46a3a35c7512f1da089596ae5de0f633682b319aa4b0c92ae4103194854a11aa0c659a283255ccac2a32b9692524688d55358ca441dc20485a099d664b4a0c9572464891dd86d709fa6b718c925172619367518685509234b642294aa9d4858888d2944d8449367b59849add72751422858685a0c755313)
(br 127
(k 9 15 0x13799c847798f2b10612aaf65c645c99651cee173336b8953bd8f1b2422ed1b778af25c3a92abb688952142e4ce7554c4c6b9968f8b70d751bbcc7958c791852a0ccb0ad254cd63c8e3216e7795f21054906b75d95f4b0af296427ecfc688b735d5333898cb28e7729c4292a22c952e666d712a7794ec78d9142e43abbc2ee66958d8ef2a43bd769589819ac7a195e136c799c6c4a4fd6892d4fd1b7793512e9b0eab712a56bbca990c4e8212d48aec15ac741a36a350c4852d2be96244cd2be7e8dc4e327b22e273175784d94a48b044e5164352eb91552aa124650948848a9d9ac79184a9527789ac5c4b5de8b8d72b66a977e84d9d460ab456a8caf90d2c529224d52d5c8cd242a5245464849157cfc3448ba6a86ae4b74b9172455f33898cb14324313a39dca712b96c5c4cd72d71de2454e26a914ac854e536c78da347798e908549d65a4dc54a3c284ad6887521552d799868abd9612e5dbbc8c92d5092d4cd3fa0896aecaf90aa45d8af2ee824fc5dd2dfa15eb7097448e74199b4626286c73bca94841dc42972d7548295967735c45a9da229ca1b5dde2869b3bc21686a763d063614e8b172ef172a9053a2c528ea9760850952d75db4450d067785693a5f12da1a36299d5363348da154ec791c744654a509ae4b51b464b7a32256cd96c852a48c235822ed424acfc50e6f338689c842a863a4fd3346e56770969d52e9b0752565a55c4aa8e420851d6822147590c750d998774643bcfca0a332b1364294a4ac8636d75485292a972ec57977130951d52e5dc8c4fe2625646fd12e3b9236b89750ca99bccc6591e1d43a94b1d3b94e4d44755275294956bc6da21068d12d3a9829b19aa70335072b8c89b0ef2b8da558ec3)
(k 8 14 0x8109d8cacc22682113419f9662be2e28c972bc2566ebb68bf491a26152c70a79d495234444eb1d9bae45c9662e4a991a32d78d85ca3b230ad2ed4a2349f2b4bb5c9374c454d04d18e839ae49aa828ea6e4b62e4fc574754145acca0a3a1ce6ebb6bc6c489ae2de9625c44add468d88dd0409168cd5414acb577137e82b4a08b750a94b90935c8a324d5ad75dcac2cd3e2e45c8775d98e93091144a142ace3a2ed358c80e6939aab42ed7228cbb6b8ad35ce67509bc74e65da94569764d8bb2b4c1399ae85a0c6c2dd22529722e456ade9645c50add468d8ad2952d1725690a4854b415dc4e12ef)))
(br 80
(br 123
(k 9 16 0x54c6d1705cbbd966183aa6b2b59c2479859bbe37071e626d7212e9b344a95b8d1242a9618d73cc6b9e61d63b5f25666a0c3f8ba1ec5d2053a1fc7a9227b4a87b26cb7274a90f67f3ad2d671313e24b272a57211d7787586ae468a1aaf658429df1d15e5cc340c7357993595c244d4a9a983f95285a08cb2a63b13598a1a144f91b32da327089a37352b2a1a148b599c42be426884fabc8b2161a8d24227e1a3590d10b1d45aa587370a91a29b25622614a8395bfda2f35b90904d529a5a45fed10d15292aaf658f50cb20d3795881a5c24578f526d3a4752946cc20931ee6b1b0f7290f6af23a4d636296527f22ea9a52a09718ea76960ea91475531326e29420c1b5ae48d2e527b8984d4f7138db356641ccb1065192e54c4c2ccb64251d458d12cd9737052c4da32902a52266cd6271b097106af688254759ac4cd754bfc476668dc35871913e226d1518d13bd362a49b5c889a3244d36d103aa6e2683aa58610b453d426d4ba4c7419b3519b192a6561e65b2828e9fe961d499214ad0a29d6828ea8d37130cd5c89d2063216f4299a819ac256723)
(br 127
(k 9 13 0x54ae496a66972bc48e42091a5982ef25452ceaa99684853577b0636a30a54252114b5192f2d77852c8426d2f1d6882a63a84a5c8da128b5c83a94a26cda9712ed103aa8e6aa95b8a957bcc519a23cd162971b0ef254ff275c94b3cd6e117419e74b14a0c71d20da220d2a79c9d5ecb25a8c92b4dcd715e3ce32959084bcfc9bccc5792b27869192148b23297065a9632af6889fa3675236852470d10a3aa566ba6f210ea4ac6435e2625c236d789a8cea4acb552c307a98727868a91a254bcc2dda2215de54cce3a23aef848b73bc11cb735c8a1de8b8e9869315ea99089b8cd3d52b2126a4da4f0d1226b8cb938d74852746d36d1186908839d63aa99184ab344a8674092332d16a528235d16f507532da23347577841b2d4a41d2332cf34a9eb2714a1d4a5408595032b102f377c242a6a0bbcd1aa877a9495a56ca0913ab5e6b1b8c826ceaa903da049091b44d5559502cd3288cd4c83a3689d0465a9ec8a431d3abbc3d4a90caef89a0e12e41a0e7b256c38ca565abb)
(br 131
(k 9 14 0x59c8d1512b48d6622d2b6186896e2048e8c6899d5669da5cb42331514b68a2f2d899e6af1235c852a452b35d664550d26e86aa519618ef2dc94accc31a259a1a549df2301ee531359987195191743468a1b1957ccc9185cbbd362dd372e451982d111551972ef7984292ad14342553786abd87270779a2c1518950dea94dc93a3a8aa32d1042a7e470d61894c8c8b8af2e61a7f26c1d4858eaa486a2a15a4fd165227e5a2a45490b234de3aef21a27691294cd77c65671b22a84840b349b12a3aae65a5142549f3f93654ae4239021d5524ac6c8489f9396e0ea42c7553370a926d7220613239581f53f271453d66e8dc741f69227e4e1f4af5b95315256899612c3298a9134dc9b95dea1027d07b94a449b91ef54acb44aa6e8dc65a22c2a796366a4e84c5449a4e1e75d84842dc6371d0812e4fa52559514978f6cd3288da6c409525862ab93a81ee2691097a06c227e52cd12659a26b94acb412252c9d1319a52cce523ce6e213414ee3719779274743ac2499933578951d57211d49c6d338489390d0924e54a1587371864d83b936c32e63626c4da7e4e106752a28584c8e1abb)
(k 8 14 0x91846cff2b246ad9a96e1353ac6c9d22a5da0632b30b332d1343893c8d362ec658754dc8d720c14bd414b8c151c4c5193306b9941952f2b9ba4d725bb2c28e2626ad70816b8a2a6b4b1ae85454ff378dacc1947d153408635cac2759581959a3ea06261d449ea626b536b8fa52a050d276a09414d5af1b8c832cc61948f2dd2f49cac1fc9f598908cd9a91d271b9baee12ef0a36195e54d375d92d0fe5bcfd664fc27e7f9baec5b97727688d74ac5dcdc2ee3293a5611993aed1e4ad724652b8d89726a2e65665c9c22e6b1b0853d66abb9ba7c4e89d8c8b9919350b99aaee6e4849b2431914729e321fe6f358dacc5d83aaed1e5553a1358dacc295028daee322cc24e56358c165a5c59a2caa8b93366abb9bbbe12f3))))
(br 140
(br 75
(k 8 13 0x4342a25b994951d55a52cac5e92a1d55a28c486ca9ca0c93528a7a6c56b5e46ff13609b3aaa4a56b88335c54a6c4da9c5493f52cadfec32124254a295761ea3455e9d0ef3456e61a95eecb0ea176d17e8a5a6c84af4bb77856af413a52ca4d15b92b252ad5ea6c4a9a25bb2c295a25e952c37b84192b2baf4568bd3456e256bd7ba6c908bd2a65a26dee2f4a99fb0c2b4a52564296aedff130638d131e3a6bcccf726e958bb7784ec949563c9e221de4b66f4b13b27052b0cb768840d4c9d4dd7af78984dadcad242205dea51023a94abd8484856ead18634af426c6930d7a3455a7518ef50c31ac9b5e92b639373bd764ad3745a544dd023de5649dde16e5d9a454b0e4249c5b986f768a95fef3)
(k 9 17 0x28e9d779a2f72bc1fea920e77935485fead638b789a8c28dde3fd5222cf709b7bbfda22bc7faa4839097783be42ff26b0945453bd4f6ad63bcc458d17b83fde648a2c7bb454a22e810f7122ff8ba955ecb041d8ea76683fc4595e8179c8422dfe22e0ed15289ba26771e69523646e269bb5c7988db1e0e255fea754b0c3456e2bc4e8818492713b4b839314b4b2c853f7fa8d7a244a52961ee129d00f69da5a8e26ef09d9ae1227b206269d14a96a2aaf31e9621aa995e63cec579ec8b99c1c212a5458d7a589d05ba455a5287b4a848902689ed3b4b898a53347a94a6697c0fe5ba455a5294b4e89d66c4e56f7598ff18f0712acd0af12ac7839febd08b116d1839277f8b3116d17ba95864dc61bfc6b9093d449b5dee3453b0d1a19432048d8bbdd5e9d1095988b116c31029092752da2af7f868d4c6199c59a4c8e96e57c5c688d193a2e15e4dd86d17fd0d2b7ba95962266bbbc2f53b070a75ebfc2764283890af5feaf20e0e6ef3456e56883a9484a8d7a2f55f3315e4f9de06752b0cb768830d4aff212255fea324a54dfeaf057904a9956aa9289f52a757b27061c854a56891294a5a756619c4adfeb7262898a5c4cd74eacc595358992b7fab5a2f70f524e83abd3a20ec30814abfd095e88ebdd27077ced2b90a4eff0919ac24186567fbd51556b1de62945e95a212cb52830922ad102a59588f14b0989bbc1d57a244c729663b4484c355a4cc86ced270b377c4cc34a94b0703aa8d7a2f419e26af4a8bd31c3489330a544fcea2969f9a52ad118e68a455a06740af432e9684a7e32e4eef1de4a8b735d164fd27338cb116513c8d719d032152bfd7683))
(k 9 15 0x1725dc244d8a96b8d12dcb965bdc4d877c7576ff16e0ca4accc935c899254b95d9ee4745c952c37fcac1eaa3a58bd2e4b730e5616f2b4d84d8d15b88ea6d732b7b848a56c10691f656bd11e3d87bcad7a2452b608ff1fe4ed2c4ebdd6e9b7785e895bfd52c332dae1a2fd0fd2dc9b5ebfc4c92a26c957f972ef5dc4c5398e548b72edde8a8b71969f31cbd07d1dc8917a9b3a8bb32bbe121a2b72a42f4d12a66e2eddf2719a6b9864d8c3186c7548cd49c9b5bcae222ec25576ef1825d8f52356ed12569a8fe344a7275de5b94554c54e4a54cea812545164e9d4daf4669153e8c31469b3a92aa989bcc9a8bd3464e5489b137419356b8a794f86d5c5e92aa34daec5294e4aca7256d754828d2a2149534d448b21268a56116511e642a515231d46754db0dfe2f45e8bd51a6c6b8ff44d36c37b94b4ad1d15ac125a5c9414bd822b64e23aa37ba6c27d1d12b0d5cb2dde0a726d825db44a908b29572ef4542429aa5a8eb45822a4ef5c9410a0a6cd3215e8d15dc4c6b8d12f5364de4e334a527cb931d5213ebd31cb977c44568cb938bd2e44fab66a05cbde56bd4dc25e60ad60a5c568968a6ef5cbdc5384dab60e087244aaa7aa7a6e3aad77868c1c4d5a3131fe0b6ad26e26ef60a8c29dfe839073fc185070956883a26a51a277883bbd469b2123fdde1214dbfda220d8ead60829d8e54c75131de63c1c4b8839a9654d58f0945572f3115529e62368ea2c77a2e93a8dfe27c4f9fc8b115475fa86a5d72cb068953137b84e4e2c728c68866c6c9b63a9c4764212e45c75a2a5045a36d18ea564351b6baa5fe29c63ae449c8dce51d68a945048db463a5461aa983b0d1b23))))))))
(br 94
(br 125
(br 154
(br 93
(k 9 16 0x10e214712bc4c4665a2331b26e26d8f2d8991f4cc5692b2d10f1b7f878c45d609526d871b44eb25525a4c926569524fc3a8574bccb2d46ca398e554d90b7f89793f117591925f1342c8ca162052e3ca549789b22688a32952b89b14378a5616555789f23c2a8f131cca9b0fd4643c9c55e9561d143fe222ae8f3fd37186c79090b11e6395f137e8712168f04b90e6585a648c84cabe16957883ba6eaf0731dd2a47b0c9192363a6c618a9588ad3c92f30cb132a1e37312025162220425d47a29ff11998a0a6280c2d137e9132ae44c41c2d03454a537083859194a936ff9083ba8eb30ef2122240a1c0c67988cde362644090b3cacc418494b8654c911167190cf0b3ca55e2a5081464f1338674b89bc4450c6785bc4f24451908333c2d5e12e63c4d1918697c441450250de30b4d9574dc2949588cbc1e52a571e30b59b3421d66464534bd3647840d9c9709f88d1e8a16643d1e3621c42d5a4d91e977f89f13e4989f4287319532b30874c8533cd2e4bd26ad0f2428992aa7e4ba3e6e11e4393658ab58f09)
(br 75
(k 9 14 0x7324c8c8a911ea58bb0c4fcf7426269b090bfc7ecdc7fa473f8989fcc4999439fa943c536cd13f4dae61613f4254a5cb0c96a6226d7246612b1a3a0c788f78585ccce220ff41abe322bc419864d9a2a5246758eb978ce26d0b41ae6132b11221475418c35f8344e678bac3986163b0d2a0a63ca94955ca7c0f2a5398849a22364293046c4e428c88d216129b24842e8aaf106578a94dc4c88bac2c62610a41908851e622b91724dd0b0b15cc8ccb09a88c712139bfc4b5fe31c2a68b3f28b2d3de269b222eb2944194a4648344d361e424ac43cb4441984e7093aab4428f1ac89b9577f89b30d8f2118efd15e26e7ef1988246735691f3731c23646ff848c342c8f27e90a133710b30e4284bfc9088326e7ef152827e7ec9429a2cca810924589357a34424478fd29a2cdaa52125448baa91a13641a473f78a14578ca9595a07b329241ee5a545259f96455e16614da5573010ff88888bfc8cb0c578af9f98e30e6f133365a42c15e4dc7e8a7fc441d495a2c65e226c4a9730b23e85a33452324fe17310c3234c79b883152c326e7f13063b29362e4cd469374fd86ff9084c91a51d374bceaad334c31feaf1865691e4088168a942948d9588d11b0156ae4205452e4ff998ff202b99fa6e12f3)
(br 87
(k 8 12 0x78c2c29cdc8c911464a642cceff1363c52624d2a22e933390922f4b1fecd22ef141cac20cf1528730b230a0c3391146696790b33c906f14aa7c234ca25e8591c9b234e62128d3089312a9b1363d91741c2c908c28da587b234469266554ab42b4ca1fb312950939832a049515245ce68d5c8831067b0554ab0d8e1070b30c4192661a26424e68d7f841d5c859071f1024c829ae51a3294a24cb320d2b1778c0490a12465094868a485fe27f1f7889b23488a363fccd9088378a5449846a16954196667ab8c314b8ca344d91a5487b2347178c7c8c91a78cbd4e12ac322622e328d12a41cfd8ef3)
(k 9 15 0x29449966b93fc53b0c7f8bf24aa761aa4294a7498a7618a525566cd13624c9b144d12c55a0d12fce2c326ea3c253e26c9f0713ca9de626c5c936ad13630d4ef308d5c8bf61a7d522cc9b136f3669cc093569234f9ce121e2b352880c4d094d88d8d10e2bf398b326caca8abf78a7d8611b4dc4c1e29f5fb0d522a49b222b30f14d87959cad9af71365385c87b2355a932aa173214455a25602a72ae4445c9fe78c067e1d4ad8d90151e127ba6c8b87922ea2bdd093989330c738d8b1a7e9099c5f9365392b1b78a7d0a0ff514b988a6c4dcac4d87b46d4e29cb988ab43c4b98883994a5cc46369f0b9a8878a6e7e7bc0552eb2169b88cd5ca77f84d94a54857669075708dae55246cf15299c75859bc59a84bde561fe9b15229de2a51525292aa7853a3453bc429aa646b93dc5295253bae0214a2a53646d665cd5d37137849fe3fd0646a9de629c8d8f739c24514e61c49b2a636404a745de2eb09fcdc29c5ceab908d9b5724fd063ca953e8b0a727d726685cab458a12215724659aa70f284a7d061628497266a9c235729f4589523ca910944a32466aa2374725a8da13377989580a9c45c8da9d0a2228c9e52a9f6194707b2a90a50ca1a149fa8e531ed728322284a7c1cc855c888d0cc2ad10a1163990ab9328ff78c041ecc332aa536c7))))
(br 146
(br 140
(k 7 10 0x44425c91aee7e12e9f7bb0c889e6af12b3cd5e20cf3152c33358f3b0e6275454b93f27e63d1d061635d8784ec3c53abc9715ec77988148d2913f8d9824fd1b43d1c47a5c58b1d77131029188111e5393a6389d4bac5e709)
(br 50
(k 8 13 0x6749a749489320e2e88abc80a8218e8340459aeea60e70f948a0a950f12e57c062efd1ee5d9094b866a2cf71165da65662e4bf11166acd3a1c45152a814455e2cc8b0f30e66759abc809e66190620cc395a5c459823386759aed4b0b02126942d0697216bb52852aed66ef040b0c809e6516567b4b8974590f54c87a03171ee57a8b2b498a2b0c8099a445235ca2d7e29480a224fd3346cc779b351ea908b23685a52bb43887ca449a2243d113ce8e73236758c1425454a51b5dc8cee4242e6a30f0b1304fd87ca44fe26546132307b2c53a21e9d97a8a16297a7529516a24a54577c44809e6404f34ae5e29523425de4253187c2d2e30c8dd049f9de90a1e3d90961c458e44485cac978a0ae61644e530f09fae52f88c05ee9b)
(k 9 13 0x23cb9089d047b30d135b141798c388d1444e2e404bb91866a271744bf43cd4e202f73ad2659976ef1722752a2ee8a2aa3ac7b0f2cea3aee522a47bcac4fe3701084d1e36bb91857a9c5dd1de69b21e9e97245d290a55d98e2be2e897e884b1c538aaa9c9f4ebadde1cc812740cf45528a52bd024ea24878c3102a55d95f2b858eb2ec8b11657a0479a163bd5751e8a51d0f949cc57923445d644453bcd2987a742154eb921e44c29c26461d4448e24289f1eceb4510a1d4a63da5622c74da0c5799a75986479724a489c5c8ba25fa22ecd1374bc7379c244245951e4ecfc8979c4c405114abadde15e8114a61a3c5791e89172a28b984cae160e68995175c3c4fd2189852cbe12262a0a74b987bcca9a7e3dc77cb43cd63a0cfe2617680bf613231132c4c30b9248f72c9ed2a0ea7b106c3a289d28a3ad44ef48494cae5f11153808f340484cae5e295230a528c25de275292e61e4254543def0b4da5c598c354842d2ec313654ae44ebacea2e44253f61a5c0fb115c90b48e12f7147918c38bc6c15273274b988bad3e30ccd3ac27e7ba15363dceb54ae47789b9f8c38bc6e024a438a7485c248d93acd0e6498692225315339cbd36b915394bae1ebf)))
(br 126
(k 8 15 0xbb47c1771343d4b3114a0d23c6b2619729596c5c9b860dd6a627c20c1d4e7534bab48990644ccabba28409e2a514b6522666d5420e15a932ec9b20e8f41a9856907419fd163215af7136c718ebb18e32a8a28a972ed2ac312e5dc24568f1404ca4aae65a20f1b26e55d3741819c9721ee3453289578aec3358651c8fdc68a46eaac723663bbe63230bb61856a1e43c379277598abc3c90258ae42bcc725d3e25d76c34a80c761d1c4658e8325d2a9f1862049557aec30982ada288525c32aec87825d2ac35da04083348f2ad398ad43d2e0ca830c34aa0576c1057a0c794f819d0759cee1e28a955dbc54b29)
(br 150
(k 9 15 0x11328f31126a3b35230833be32ff5645cca4979de08941c64ef9883dbbc4bcf6a95cc44173234f897568b6bfc80a272f4d9333c5520bb7fc6d1345dde1eec321261a2625ddef30ef0b156a0d2e0b141ab576ff8c91944c2ed36c312f4db35231de1164ba3c78976534d84d91eb11764bab632ff1527f9d64c489cbd3612f1ed3aef0f697aa57311aa9d430e8e176819480b2d4cd29741ab454de656a9dfe0c327d073f888af0fa4ca0c57ab48989941aec12ead2ce63aee265c87fc4c9fc44408ff44513194199412e5dab5062ec1855a97899115c9d53644d2314e3ccbb61bfc2b4ea328bb1d4458f6619967f1154825cbb7fc24137477985692e5da0dff190a925de65d95a51cf33da5e3dc972ec4b976eb4fc45df45226126f18b8973348ba36f19188089320e56af2c5fe44c78a272920e89c8c2be02ffa18ad43cbb08b2ee0e4bbcc2ee0f2309e308ad43cf33990f4b8975dbfc083949e6af1fe79a468b132bb83bc414e7b89f1a58e7322c31e2697918a9c3c2bc579134b94cd3657fc041cd5e4587b4e858abc909cc8b378bb2bc730aadbd2983a2c3d91614ce62647b2ab1d061646127e43ecea7a5e618b94c562530872c887db4927b4bc45362bc63b0ccd0c3a3863b0c9da62a2abe9af31862ee263c457976d1a2ca4588972ee260f29f0b22eac55e296af1cc970f2bb6188da8ab366c443ccc34b8e64597622cbb8385d9a511205067882aa832ecf334bc42ecce813055e2bcbb10e34a5c8b05d14c8fa99cd62ff8c85dc4ccd3fc3dc9713eeb8bbc4758972edfe48cff8dc047b89f20cf17598e1d6795d83dbac3da6c1ed36b94bc45de95)
(k 7 12 0x1231ff2146425e9b5991124288c3c46e460734dc6e5f0153a1480921444478658dc05360691963701778a72ec0d3217fa0e32a5176136c72ee0e12e9b09b5d95f07798c37f8f304dcfd06295e697040994a5798a541abc294654d8af2467f99d2abb8584acacbb06720e47418c84bd363d92318f1941cfc11ea912f0b1234ba6e7e12f0b2a44ba0e9b90bcc03c69e779fc2d194a96612b211073f4daee2345)))))
(br 120
(br 121
(br 154
(k 9 13 0x6894f192376508b538a7346328d09b29e32c314a30c548a68b5c89bb0ca918668a943286552a651e2e54f4842bcee2656e7b9c53626c4dceeeb46c4687952a2d4f1d256264c322c969ef2b4793f4ac1c45b93d3d362156649d2f5385d95e4783995f274da645792e12a4da5d37758b92545c56e9b9fa2c4d8a575a9e3f011ee2e49b9992753d4e2bc53bac598834d8b312e9b4ab3449d1f4dce626c8ba7ae6822e49924ea74f82a4a5479664d9bc4192b09b99d3d1f5c94f9ba2c4dd2b529662d27120d36991321cceb26d0a214a79e54aa78e91b16646d4f1950c419732b11e5994e54cdd87111360ba574a2a523eb727e27e9b136eb8fa5c59936f70ae92a59a94b9a79d7374588312e8f27693a9e57acc2d93f41a6d3227c9724e195019ba3c29e7f9393f4b9ee9b1ee3f95e458f74dcf249d06b36188313e51b0c49d36eb10640a95a30b)
(k 9 14 0x12104dd960e1374180a228523e958b7a868b14a4c86f4aabe0e24e23c8b2168326e3f3f09b4c93741d1f459872188d1426dfe838c388907162ff0a383b0c1fe98c854983883d96029b3a8a70a1a0e7f1107d1069b3a85894654a3c579864cacc95906a4a6ccb07a28eb3348fa469b49c4ae36236a78cbfc519165d88d49d9a4ac8b2ed5e4ad2114723246bb4dc1c7599a0fb2b938af8c9074aca1cfd37114acb44d84dade1616254a3c9b116a77f89724c275a28318608b4caddfe8f08b3453a4cacc24ce253c4b9ee2e56e8b4e92715e43d16b74ca6c4b926479664fd3620c4596254a3c264e29b7f8479367d26e9909b4cade174532854a2c9f24cd1186a79a244451bfe568f16e7b84ea7eb73deb6554d116f3f4185b9ee8b5c8c380a6cea116858f795a5c9312b53cc38892b53cc37fa3c13e7bc4586b315575a225549ebae1e22dfea71fe8791b2764e22d2e5554e2032b7b90f14f80c8c419731129eff9fa6d0a099add16619dd4f10b4592f2b23e8c8c3a793725c61c9c93a3285bde568f05ba2d19878b73dd372629ba56998589b85f4dd330ba7893a644dc83859e586b310f5c89fadcf71f69e0a1a5cf72dd16b99984b9eeb961943404b7236773dd329b03ca2d6e22e32274144da3fd0f34a2d36a709fa5c5b94e9ba2cd229cb32767594345a0c8f883a19329b8785f08b3bcdc9889ba2c3fcfcd28385b454b1d))
(br 117
(br 134
(k 9 14 0x13a1a29d24e7796e995f9371d0a93798668936888b785849bbcd1216bf21650e469bb29d426c53cf44fd4e61d664611b77cf62227e9ca7aa78ea2e0a950cef5393d14f3f4dc8c50cef9e97e4cd371db286f26c4de1e9394799a9d0b236958a793c46aa850d18fa4e498bf24ea7a396e23a0aaa74193ebf13e99a6c99c7e221338884f90727b596ebf23e938b799a6e1625c9f13ed11065c9de9b0a18ee4dc749f42a9e474512b459264b8c34f8652474f1524285ca2c613a9064b4555dccd3614620ed6990ea2153622d524cccc9393e5191b548654cb0d7e17e11a42a8e6e832b69b6890110699106811e4808ce41a349f9331e4d15ae3e2671d8d833a369f27f019189f94c20caad18ba154f3504fcd63e93933959330ee28ddf4f24e4049f2ee9e99a6c4688d3b93f43c9f4da9e464cc3b9df4f133888bb91a6e160af28c9f9ac7ca726a146539cbbc9acae2e95)
(k 9 16 0x1174851104b9471f9c939418a3958754ae3629c832e44b94e5fb0e233517e4d9065d88330c9b3f88329cefa28a709c94d46ef26c0a7373be2e832ec88cad2b2d14a077388299d5de13b572f96f3314ad14d88b13626ab745cccd114654b0d7e22ca1cd4779464f636a1a1424683a1a954f1d106779722229f5f83f9773f23e8b4d89727c5d9dcb91234fb44265765c9a2ef05da653345ca620461264ee5c852cdda2830ef47d0648c8fa0d3e264d15da6c28e72344c312761a153ebf9a84ebfc4ccd47793741a942f8344993ba0e7e2ddde295413463e9b0a37f8a928c8fa7e6a0ca995bafe3b0b1294454e14a830a550452b46869b0b74593268afc555524d9532473fa18a1a6d4aa78ec3c0ef4fe46a74284d94f652544ac8e5a14f2312349cb74d8555f8b920c53e468fa6c8fafd1624ebf61c2e6a4fc379264fe465b93f49d4b41045b0d5227d32bf08dd5491cfd0a52a9e3b01))
(br 133
(br 154
(k 9 14 0xb31665fa8c2871d2ee7e8d82552f2b7ba6c4ad9a4797e27c66a54a559c5c5d8519e4b141972294b947841a542050626e2dd1741c74bb3ca95661d4bb0b6871234ccea20d014090146adc4bec62868323ea7c067e524952e666972564fa3af74d84b96e15d38c75ee9b0e29b8a340b34286854396eb95fa2c8090648c83958a533495a0d760e6ff4797e26e6507753e3a8097649cf795a94958caaf598ef0f73297c7b9de4aa7c3bd6ebb2ae1956e1cc4a8caaf93c042dd76998a31de95aeeae16e8b0cabb9f87393a0d369914620dfe1545b8a3939773147536166992555e0caa32cc958ff49d028352b4445d2712e27ca568cdd0617683099528a55ca5c51865155764fd1b8ba03374793f083458715d9dc40547271162e67e97097a1bdd3608b4cc742be5626e854f9e43f850d4b3f4595e835983ac9cf707558a5c1c44592e3a22c9741a02990f74d92e0cb1d4047545aa422c971454766ef742a7c40838a7d0a2628eaa4813aa8d7ec3)
(k 9 15 0x166671462cccf2b14699883d2c25291a6e0f334fd164ac9fa6d3226d868312a13723444fa9f0751de654d81860e91a2c4093248d1130a0c97252889e52abb1077fa8a3464e2e4d18f8cd2544a972a58b834932a524e878b35b95391d06623fc195774505d995664d859a3e6541c619329b41a942ed3220ca1aec6745a2e9594bf40832aa64d1aa888a555e137331111334fceb23459674f5c939041a6d164c96f5566881081b29d49c911aaa15861cc4fc8c91a8c57aec5ba2291a2c2553e49d065da642fd46599721728b27e2470745a0cbb4dccc0eb4d08f20d7765b589f2ee4627cbb88b0e8b0d1664dd8610a57acc2bc8332a6c20c43ace7e7b94f9ba2c4dd324ac52d7f3742b0eaa23c22caf4c90ab30f761946bf1061328332850d073f3dd0a3aa6e8a25c61acc21c973de829b1a2599311d53765099598a1cfc8b256f74dd16461528f1065f91ec325622c7d264619d49ca9e7ba157ea30c322cca30d0a3dcbe9b7f85993633a74598af2868b4da644797e26c59845a0d36654cd1422d4613fa1a028b4d9d56e2140d2a341b4445895d8cfa6894b215868f041886993284313227eb745d1610da2833486745c4c9dd0a1de22c994190caaa14f2b3015d16b74191f16e1dd334328650d86b92569fc044bbbec62ec9d22cf72fa6d4b1d))
(br 97
(k 8 12 0x4364f11152518272fd519769b919d491a224e4339173349d1b86899c5c9cc8d1b7ea144cd1b8b8a322cbb91a949da565d82bd065dc35338884da8c4f94e1fa754db1c25a45994714daee474517226a80a640e31b42a7c8ea9566152752369f26b0101e66aa313545aa676116a94d6371d5f88692383a7c42a322e55b2b73b29f1b86c748d93591c0536f711714a8317f1d459110c7a7ab6a1c753641d762ed07296a714a4b60e25b075da022ae63d3c45d0e3a9b918b923c405ee83a6ca88a52159aa710a0e2a32a49b3a845c7451936759aafe36294bf2325c919a2cb44d89b16247aa883a2846cfeb926d4b1d106136c72be861c426c71a7a72bf519631071146425d4a51c5d1e2e44d97e718dcd656ff)
(k 9 15 0x12312aaf22ea513e27c9b29e468bb34405365289b2fe3af722291a6a203239894a14f43a6e3a0a0a545954142a9e03231fa4e61a80c5c265362157e1352ca154f1d66bbc809de5f8ef538779d429c90a2f074ad1a1a5de4da565a7e89b2fc4797f1729e6a3bc9b1168ba0245ddebf09ebbca7a2d0aa78ebfca093e8e9363f8a5b349b51894a2e45e1a9f0fe528b2ae2854359b1d14e4b53da089da163a474952962f018d8cd14a4aa8aaf09588a6d2713e1fa955794a19c9f66866c3452a02fd8bc6ca287f22d2a0fd33a147f09cac5fa8b5c90f22c80d049f528a52554510e274a31fc8b34d9453a7d9b238389ac9c4d62ecd1358bcac20e9f4064e203412329f66c8c2029b4c9014651615b8bb348b8d919214a509b4293252cd6571d7bacc236fd5299a4352b0de9bc6e3a1323f52b232bca504ac8d1625e9b146445233ca54a599841a2291a5532cd83858cac1963a5191d5488ebbd633303ec8e9e46c8ec8d324b451475969a441d0eb116e638c72dddf1d99a6c9692310646d37532c5164d496a6b1b163234c883bf4ef20e4ba6e669526a246b78eb45febb)))))
(br 95
(br 117
(br 127
(k 9 13 0x2163c92948d0f2990b34c342c51a30e521447131877cc4f31d099a6f214b61a2c451b0cd18e9011094ce9295a5259d0f4de430d0a21e6424dd09808ef58c750b65236216421365bc8461c465a48466cb433653330833396e30d472724293a6649d211a33342dc61a08368a7461a5c8b28c28d8622c97689d453916116b1998a329d86858ed5429cce5b89b8d845c2c848a768da4539e4688854d885538834cd544b9525547953b0ee216e9b162344a78e9cca18ce830654b95253b0eb611a8b1168508342916990ea42a6c4756e4dc459ee84c8d0a972988da9c8e88180b0c30d4f426464266e2768dd5490a3b37c394cb48990e285aa90b47442c2438b0cf37151cd4538815192b1169d2666898697077c366668a6c8892161a8cea1c44ba6c7788b2aa9cb2a16a34189720c42a8d5a246a710b2dcf309152c30a1a9d8699c444d92e5552d45ac4538654eb463b45)
(k 9 15 0x26e46d3268c7433a3626c834ec94aaa3a1334313f2d889118d93349451cde1620424b454f89fc963b11029a74216666741ac6470d04585cd4537239286b9944fa1e8549458c761a26f1d1a25b91d26a8b28e6f0d09721e8e89ad0dae8b5493a16e17367919d491b5d3630d234f89f47547258586bd14948ef1c637351862e4ef918ad99cf4569ae30eab0d0f6434919469d8e8a1a6e1e2a5ae09d4cd0c77c8d3f2588bdc918a31ae205069da586ba6d0b11d4b91d51bbcca0a4a17239090b3be2242cef58c750a13e97a3a91a6c8ea46b73bc4290226ca31729f288cb0b928418d7458e626ea3a595424695ac4ad4b895d151b12f3751994434b94de564de362e451cde16494a71aeb90a3419ae56cde46859ac2426d161531d42d8629d11123506371d22229eb58a79fa136591c350a0b728ccb1d08ea9ce625a9921546195871b10ab905cc8d4e23a654c91148d0b0a33ac9d870daa845aa68121648d0ab911b42a7c49c91bbd0aa72468590b40a8c8694e5b88524685995469911b2e6aa4dc91c6c36ae6820d7a0c8c5cc448dc74caa99281cd5a0e71d5494e42c96c75473702151b099185393261c9eaa96c346188b20cc38584ba0414cda8d0974d94e8591ae66b01))
(br 97
(k 9 14 0xa305519e1a28e4a11e9711e40a8e6b2706ba6f0daa9211471792c6c4b832ca51b10146ae497a7e2e64e49e37551258dd066a0fe4fd2eb91732791bf429d0a10a9f54842cfd2c6aa13dae990ea6ba6c515553a959445aea913223a7535d36334854f827c679186f8ed1442d0232d55531b4589390b8dc042a63693c746690221a40c8d1daa9d47e9375561a49d1b8ea141bc48cca99204ce1c53e21a22cca4b503233ad15470715229ca98d8b10ce26a3acb5ae101ab9dc7e99c0e3317ea3296b5e36a94585b08b54cdc19cb1a2a6b0b1164d822d06b185a1445a5a33893c351d3f52d589d52e29685a3688a420f245d2d0b46ce31d0388be85233352c94933cac46c40d169249c95c852d9b895c848ccd42364223d558dc7449e62fd389d4116812366a24ea5cd52d3ac0546ff032cd5ae42c50616d74288b35c9188e9d61623b0b32a5d62204405027f10d3a886a37256ba1408a32b5c7592875459254bac43a88e9d50ab94d83a8b992c2c465fe464ea194428659a99c758e91d1358ec8c1be4a0e26faaa6b3b8091d26b114ec92a3b0b071aaa4a42889194719ac6dae8b12585841e3a755c9fe0de8b8da6d523fc2fc5c38a4a21a7e964929f47e9c4eb391178d875908858893713f22d5242c44e31d23a8b8ff26a81918aa995258dc05461321531b44847697113ec948da2e49535859251cc8ea4ab9919d486a464444466f0d85890834a6da3251257e82bd5622718da153ef7)
(br 133
(k 9 13 0x4243fd6e6b8ef3fd2f3317216e8b7fc3c22daf1b24295a6a11653928889fe759985c93b251943f916750ea4fa1646f71728d9fe5b8ff48dfa286f73fc4b8993f84fbdd1723a286bc6c84a5c4cd1e2dd7235cca8b232a1a46f79a88b172f70ea348715ba7491c6e4a292222471b3dc7789741cce1a116b70974194180c8dfa1a3274cd1b07599bdc80a362dc7535e667ba2e6b6113524a84933233f8ff07599c1c46e6a7fb5c6b85cb34ea4067e87add160fa652023fcc28511649e4a3bc90bfe66754b8329af2528a92ae421475889fe5bccc3bcafc96367f87523aa2a14b3c9573237b90c848fe4751623a444868524e475ee689273de127f1ee3dcea41e028b4d84f9254dbdc86902206367f10210a8110f16f4b7e888d149bcd5ee654ca2c2ddfa1dc689fc689028b7ba75ae1fc40a2c42a7c21292a05ee4cc40bdd169d66acc4741ee8545a13650854590d47533551de117334250745098a163a4768a7d7f8869fa929d4848ff4fd6e262fd8390d2049d93a0c425fe99a362a4857b8651524c9a25f1117bc94a0a2268bbc5b9ee7121c7446e0e15532a664f014d840682852344c91a4dd114295c9ba0e93a2222c8d5b99408b5ba231d494e29d21223a7128a65458fa515554cbfc86a5641d0daa8436aa84a0cefb092580a059aa3)
(k 8 12 0x8e89ac5d1d39bbc80a3a4754e2032303ac8e831d838ef116495df1d7ba6c475fa4761229c5050b1711a48d0b1d8091783b34aaa6a19b550ad7ea43454d6a626c9a9fa7115aa720e5388d33bbc77a5b01b29330d317101429528b2022355538b363aff125919327e88b28a215098ec6c3a923474e280a6c26c9d3f9164244d8fe9d13a4da2c858db5c4593e194752aa85519174241a54625e349d4d745ccd3acd838cd11d51a6c13e7384880c9c94a3b074d90747484a7c40839d050b0166c6dde10188901919238487f22c9d2144953b23080c8e4b1b8ea6c929274d63a4949ac744d90b118d89f2649d0e6237253fa6e46d723a5050a40826e5645e36854f9114eb35eeb3))))
(br 135
(br 146
(k 8 14 0x2ee26f31135c8f3a195285bac5491675a9c1fa955d897a3aa942dd6d72669185cc8c14ece1ecb795ca6262e51d4a5531ee16e691732fa8c8dd61cc5307d95ca490a56b9060a0253528d721277409415bd4e1604f68d9c5b8b720962295a24b4eb33509163a0c4d035327e458eeb979a6c8988cca5235d884a6d3725621245d4c52cad36b90d16b8b9274d72242de62849944eb45661af2906b94d4a29294a72a0b5d025bd4d36fd85891a6c4d89b13f0d91c045ca6f0b7582d93713424cd24233682af12d2d8e61cc2dce709458a775cdc4599a578e23f8af1a2a5859d659ca724e848b122d4d369d13a4f87785852a2d6e0af12a8ba1d5445a953f2a6a0c4d36b915b3896e8cb1de683)
(br 82
(k 8 12 0xa721275a3679a6c53a1279909444f2b32265c9ae13b193ad4e3cc7fc4c859e6b94d88387789aec49ae4266ff5db5c459d6a7049a2f37328b74ed1b42d3a116b75caccf204ea6e265dc1c53a12459a24248b12e45b44ca0f3213043391219532d14e839a2d0b2129b5cbcc22c9b79976858eb42d13908eb143aec2e2213650d16f342c9ba86eb68bfd071d141474ff0a223f538086ba2e864c5014252f0b4d9070a9c1cb73b22c5693132c2c8d92346d0b9890b409e56644c949fe830ff474a1c2d06599946b9094d9010cac12328141d4d76fd)
(br 74
(k 7 15 0xf71ee80c8c13255578fe2787babcc2404b148553398534bbfc889ee80acc2272931c939e60e35c4ba6cb17faec6ba264d841caca726dfe24e5da6446a9e02eb053baccd4691b3fd3626e2216553c8493a2629dff5334632f31437f891ccd17598418b11e66707266ff5d9293fc26dfea70d720ea31775c344c51926296d65fe4a523262ff8590b282988815c9315059a79598ff2527fc2c458ff68a5d76fd)
(k 9 14 0x27c499761a31375ab44f879c4c5dbfc86bad5a8310d4b90d4981a2ff56a5d76d70cd1cd3e11947696d70decd4eacc80844d6ec7849537992b4cdfe42c89bfdfa28698cccd18e92b1015256f2344c52562a8cccd186a6c4453612e651fe7914e1fea775a34419ae59c2c41e82304514b91313245a12833289fa27230c753a4c98a8689bfd1a9b8e8eb1e44f96625cca7f1fe8e929474ca9b1fe34468a6c68a9dd68d86879a529b09ba391b31e46378f32a48d0a746a6d2624cbb35c2868d75a9c0e2a746a6dff1d1432a57635c830a1cf52946a9dd61437f92e511949ea863fe268d4dc345d90b23a345ff134d8d72828ea527959bf6ca8514e1ae59a0e4da2c599362cc5ca6de635c9b83d0485a266b966182ff4dccc3adfe152b9079399fe1c53aeb11a4ba6de6a78e8999a2b308383aeceb26626c50d4ed175976ff8689348c98bfc49a46b31fe45a36bb1362e48159c2dfa2e45ca6c2cc9b79a0e6f16648c6f4dbf45c84baedae275661317fc7441ea68d9fefd0b17fc3537330e6097a1a6dfe2cd3a35cb31316b91d3fe869b7e82b28ea6dfebb0a1a6dfeeb86b44ea3cc4da0e2cc4ea6de71d23691bf44986ba5d76275660ff898d798c750d0ff7e8ff8691335e3a6f4dccc4184b952eb2edae20f1d3fc6bbac5ba867ec2c2de3a83bcd362749b59a2c10b3f5fe835d91d435d606157ab442896bfd075d88e98516834d8bb2bc9b3cc5063afd598ff23626c5baedff1d2527fa3b0d05b927418ebf5ae990274799fd06977587f9fa830ff419ae975d885abc419fad71ae9d59b44cb55))))
(br 140
(br 75
(k 9 12 0x3a94b0911d86a13330b2c254620d264b47d24ed114a4768a9ac26a659435c9b6093768c7420cea4aac646ff14e6b92114c6741890a0c47cdc90a56564741f49b92b5deec311d13a2763a9b2ecd77e91d23a7d29c539a29b13f2d87590b0c3f5a228c90a3d86bb7f895a543494a3ea3c4b4d2528fa8eab46bb0c3fcea14a6f30e3a4247d1fed156a6def1326a618cd35c9b14a519367d7781968a52c7455d06294ad0756b94abb0adb7a6ddf350816bc96122b49524a8e9f4426568e829a66ef6b8a29f55a9b03ecdd256bb0def0b1fe30e2210689b0c3becb093a82ed86304b145bfc578fa4ad87114a88b2221e49d68d147f933424c395909688d1133a2c25de750f74ce221cc9d609331de9bc25a2a58e88ea8b333dc4d9ae1ef454dd870b09b13652b4440b0def130a59b92a52d4e68860a2240cb44dbdd86ff15e568833bd1330c304d156b5c9b3a8d12168152c266a3dc1ec9bb39de2753795c9c11e3ebddaf0b04da764e2be42c9bb3a57457bc4c136514489b9a49d6887bd754d09b7bb450209b4e9942751e4b5367558c264af3)
(k 9 16 0x716ba2c6b8d18ea4c4e4737b9169b152c311d89913424ff77861a4c9c8c342696ff4787bc4cef2c49c9c536a314628d36459a21ee2a60f0d20e8f146ff6182bca31cd37133cc79a2c51b44518a34d952c332d549491330e0e102c344de61824dc4cc33cdfe49cff30e1a44c4fb0dfa66a5423a848d14dc4c1d6262a5aec37b853a36a32369c91b959ae3445388b4dac63a57b0dfe1ee732bc6ba2c899fe98a3a8489b66a8c26cd77bb0e1630cd108da6da24dd870b13652d1b5389b29c53abca9618a73dda2ff26e30cafa588f1a2ad1de89a6ce70979cd45d8a58b863853a74c74751742547131137e92b84aedde42433676a322c4ec9b578cd22251647272468888ba763b4b5193b33488a3a9b63c4c9c99a1164e67681052aab3b9399a65578335169563b0c5291309da4c3c916b7296ca2561b339485161b3388884909589870d91aee0e31c9f84acb51d4d69608d9dcd54ea30a53f98e2549c99aa54595ec318e4d4a5d943995a5290258c8e1224c2dcea9b0339a5fa956884b52ab129586bb7f84d5a261bfc5787352ccd5188914647adc51a0440a945be6aff5dc24294be294ce4388ea8a849cd6e6686bcd420536b7135408c139a957613b336aaa2c360f338589bbfc39c244b62626e73848a77fd2c41d0b52e8a26b4b84852a9d2514a92c253a398a1a2d3b14f4b7fabc1366ba749e20e9d21683a950951885d1483a755e26f091259bc2ce7330c383a261254d626738484d696a730d097fb1c7fa1213ed130e22282688ef889ff451823049d68a963a23c730e6a331caf14a9d0b113739b469b0992c9de683))
(br 145
(br 70
(br 154
(k 8 14 0x5388b68c75fe35cb98086b84b98f1339ab4a784bcc8da1645d5a3dcc720e1242c42da2ad11b7fa9d0e3fc95c2c474957fa9d9aa31013444bae4d785884b5dee35c4a8b9172d74bac41ae0295a8c19cd78da9dfec308dc761626ea71214c4d153c75fe2b4d135c689551d2e61a0f739a1a7fa64c32628e8811dcad2aa9c6189fa154eb98084bae42b4a341cdc28c974347356973130b94bb5c2b4d142a9e12eb21644c22c9f8f789a8d6253c7bc4e42609a31d7f8d14c4c11df1b23e0b93ba2ca325cf7a1c2c4752e3fd4620cad638ff7bc4dfa2566bbfcef0aaeb0814292eb91831d868b722c75c349f89fa8c8b5387ba8d86ff0f33ad1622ca730d2eb9808809d679d3c86b5c2e5d67b98f2b0569e6975ca1a63c4e129b)
(k 9 15 0x11319b072262e513afc243aca34191b1fea383c0442e7e26e3642e6605ba2c9728e029b84854ae451a6d86275a31d051bfd5a40463c1c4e98f134dbf43fd4612ed76187310b8093f4b509899de974d8d1137214b5d70d0b9808d130c83a26969073be629b7e8d10a37f98e9b1330a6b14d89b68a7442d163dd0b3fd86b98e82c4614d9d73334428d3626ca95cb0e1a0999a29322e3af30ad3463a35e1aeb0d156a8c5c88ea1aa96bb0c80866c1d0196822e0e77cc5fa1a435ce61469930e4e5586858a8c8b1626d26658a743dc8bad8c7979ae618ea6ccb550a726e0e26c75a9e020b161ae41deeb42e6684ab4518d605966a8cc38d85cbcd1615aff75a9c809de424c613a5cc2d01182404c1b2bfe7e12eff31ceb186f78990b2364858f07173010c161a66ffaaa6e3a10761ae461a9c3fd46ad23a83841ce51d89a029b07fa9d4641d861871318e7bc1c8391b77cc42891b98a031d4dd55fa0ff4255a3bcff53a8c5c91b539aec32663be36848b92375920e93a3699c76aa1fe83c84859de345ff3f42485ccc29cb9839df1bb2a6cac880a3699cf52908dd7d4f21b29215651d202b9aabae1a8517244dfe22c7fa8d4b16551b360e14e61bfc61ae48393241cefa0c6e022624e4ad3490b2370766a8c3dc97282a38993185a6c7f93f8588b24e31e724c53966a8e0ec37e84cd2e9b10b8990b2b295a029b7fa8c8589722ca37f92783b0c35e6693893956422669796bae1a95))
(br 133
(k 8 13 0x334959f4899fe3baec999114064aeb112298ca1a4a51eeb13bb0c22e021099b94d061952b0f2294a62c50a7761ae43fc899df45434fa3fc18e8a6584852a647d424ff5d8516825161a7d0e62dcca99097c4e6b0975ab43c9453e8ef4c89d9293549612495094187d265095d82a2659ac9cff4249aa4af761b5c849110c23ba064a101a7a2c3f65e7788e9ae537bc943491635deec3aa8779d42af018490144dfa3de4a254ef107131ef25a2a048e9fa0a6f792a740db019a8a1a163a3de4ab9a09093f43e8779d4e745101848758e9137ebfc8eae46198245877cccc314f5156e8b3ac343bcea1aec1425454086bcce1a29573252888ebbc4ce1a51541282f78e9f4418fd5da3a13590d3c4769efd80a2c7b91d405fac31317e8fda29492e4979d7132af019ac24476664bdfa2572f84949252a2cacd77bc94ca9b)
(k 9 15 0x5694e47458a3aa7345362264acb4fd1a2345066b8c129ea3075308d260add371d1066b8a34dac5764ac77176d712b6baa453bf44091d5291d4250a3a869294809d69a0da3ac04528ea514b6429b61bfc4755a618949fed71a24ae4a28a754068234509495624058612ba2c94c38ec4d36f71068e95a3de560692c64af70ad96c34275554194156bf44ea5a7bc7536ef282504b19289d2e49b8e829cd73bc8f9de9b9989b2744ea945b9de6568c75fe1171d0cd639275cd05258089d31cb924e2e5ae9f28a6b972b126e28a9b4e93310b211df455c845ae58f1d888d749c3fe56b70b99592f898a5539af3523a1d65a10ab92742e65f5192895bfcb94bc5cd066a9b84bcc25458a6ca74e9255c8504d32d0d7514b9a0c944da4b1d1256b8b14762613f25475df117b9510fa30a7ca2c744eac61a121568ad20eca618aad152d58c347794e26c4ebbda31d7f892a4eef24a26e428b1365c98692bdc1a61a30dfe24a61a55732d808651af251494ae3a96897c96a29b113295254dadc5c831ae45c8c737418568ad5ccbcb189858dac5895a636b94e1af1d2c444d02215732f4dcd612eb)))
(k 9 15 0x32a02868d788cac349622de3a23a7d26e4191d595df093a88b4a8b716e8f35ca491f524ea9b23aef1de4da229599bfc137116b845b5cbb12a3aa6c35e6e26eb108f9bb5c9b3a8588b19bc35211064d87931c452b2b7fb0c809174455a8e9113365622e88ab488cac68a571d778234faad19a3a87d568cd1a52b2b7f8d70952c5ae7b0a8a54519d5ff2b618989a31d25e8ea1b1112a30cad888b7444c31d63af711d99986484b5a66530d2a34a91112156a3b3308ea8e42c33abfd363f421a9b35e22ef16e0fa3aa6c15cfa29ade660d2b74c89fa3cfd12a484ea9b61bfd771309f49d178891715a173434cdae25f4377c442b62e2c415a3ed0cf6d7888ef4d4b74449b9d63b137b84dc569af139a868c751177994899de4d4ef6b899a27114d9d6122b45699493a56899434ad1386c46022e4831762b57241a029b16e5c95aef1067790914556ccd36751862a6a72433308b4aca6b112b29b0e1a14cef8b8c388a55feeb1ae4d921419de538b1242833bcca4fceb2ec669868f1d73726aff18631d3711635d86ff32c760226f3526f2724e66bbc0d756cd66e11f0116e938c19aa0e562570125727779d497a564ad6e4ae4e77c96121524db5ca189b77c9c1f5fe669ae4d58737092a6cc332823a6cea26c4d9868f4deb64ddae3347d4acae22274c724e46952779114d84491b0915ad1136c39a8d14044c8fa61c46a2424c36691126e47c743dcefa2d04d15b9410efa298f1192994569ae15b454d9453e888a6e4a1ac7b2ecd70ef39ab454e4e2c4812767e97a6e121945da3c7fa6d86752823366a4d4a998f4180a4a1cc7d30c578e66199a6324e3fc9d9fa6cef88a5626f3)))))))
(br 82
(br 142
(br 104
(br 120
(k 8 12 0xa7458236868b4dbcc22c7f8d8ad99ca92367f065a18a94666e8b1193b8fe33a75e6b30a74589b2f64de968b7988b0d78d97ca189722caf95a0c23c57a0dd61aef31d68f45cdc8d92e57a9d86ff13622caf15e50d3b3fcaf45cdd0648c834cc44a8dde0af95a0c0ae79a2c23aaeaf418518ff1b0fe8b47cdd861574f21e1173f5b817cfe4d4e74b1126f8b817cfe448deaf93d6c275465789999cb750e1e9388c93b5ba2c939fc33abe7e8323651916578a30a9ae93a36a2ca1946af8c859479d748f2dd226516ea10afa19e64fd1e5b946833fcdd670b)
(br 135
(k 8 13 0x2744b9fe39adc85b04538a725d82232469cc41d06655ba2c6b94e3fc79cdd061274ea0d82eb12e116ff5b91b0da469134bbfc4ba75829b057c2c8d7a89703291a8cadd167308b4b88b39ca44ba75e622c4e8e6538a945a341cca1a2d6e05931d0ca1c2d5e837fb2c22de62bc859fc79a1654a2e6e8d90b39907232f332c8c93233c2d3ab308d11754d064d8675989126c8d65c2c1675d16639c5c39a735385addea0ef1313f29277a18a7918a91533f89adc4e883488831dd5e2dd1350ce62247754b2dfeab)
(k 9 14 0x109859078dacc30dfe0d78ab0cb385a2c18245bfc32c25e63bd969712730e0e196658592742c41b2dfeaf058bbe128590b4e4659861fd832725dfeeb1095191642ceb39816546b14e861c1e3630c9b1964d94f1b18660bac29986296695b89b32d828b7f8b30ff61853bfd82eb1078d94b7fa2d420a29949d88bcc9b93a75c2426c3bca68b1164dadc29d164db05e61068b0fa3a8da9b6187799c4e94cc375bfd2f2312e9388ba28b34e84e55d45cdc3990645bbc183379cbae163ce0e3cc9bc2ceb0a37989d11e11e474188365cddd74b051a3c9d79c9c11ef311eeb9b9de1870742c83a6e4de6693bcc56d575766eeb419cc4bca59973725665c9de62748fd14122731958630d973775a5e1208365abc1072b4dde69704b8e6c14d92b26d86106af65c9c7791e4d88b5388b1750626ca129d821dc4ba3c22cba1748f48a0c25d1aa76188b18652d3957a0c6095ea165badff190fe4d91a5b91f0632366a1ce33373be1211e23ca341cdc18257cde660b7458a157cde2af5115112a35bbbe1648c29cef2dc5396f0991a2697256898892968365abc398ea1167714e730ce479d58625c7345ca90835791639d05235bccc1de3e2728f9b94e0fe39a0c1fc979ba3ca761bac50e7244c55ceecb29cef39844ccb3bb0d521dc39a9cd791c6dfeab)))
(br 119
(br 105
(k 8 12 0x10a4dd1b518eb4bab42a6363f5e21648394d3a9b20e8d84da366d78a9c849fa4a51b8384cc1c5890746e82fd12e58923095689bc6c45a528dc1d42bb13b5381f51f137b94f14e5d9161b536b11164d88ba7bc5fa142a0c6ca70a9a0a6cbb2468b8384b9648b12e6d4844ed373c92b4ec47a091b4aeab1112b4b89b3686d45ac42ee0e24c8f25e562151625c8b26cdaa184ae4898652ba79073214bb28d043295a8ca44b4a828cac453c9b8d91b2333b8bbc5fa2ec2ae2f3b27a909378888558885508730e6ad48c6e1226c89aec849413a89b12242a1c7f50c6e0eb3)
(br 120
(k 8 12 0x5388f29d1642d36eb0fa08b3de570b478549f47ba2d36a304fd3345a6e1623ca1873b99dc85c64216a1aad1642cde892469b75adc16f2345a66077256a794e468b256f70731fe2e5394f45c6d56b90516328b99a4e5052726e0226c8b7b8379362d335505120de6726e37b5ccafd406361191950e1135d15637d3d6f3f11945ccc1beae53e6e53c9aa262f1b09fa67194dc55d3d161379aa254f26d32f785acc496561f49b2a6599be3658c37a6e26ea7a2c9b225af1b7e851cad1b1165089722cfa41822dae6f44937337f8ae9f429e97a196e8b1664da644b88b5895746cde4dcce16bb)
(k 9 14 0xf33accb1224291b3facc798a79d73f858f37f9274849983837933018d88dcd424e3679c848387f79d7612bb10a2ccfe4b853ceb859ff3f0ff1b5d8f32e4838cab311b859337f92183aed1765196458930feb38d8b775c5c85851c2c5c9671ba788ac2d1b0eb7f931286175d4c91b236f7236fd928489427e83face031b8b822636b30b38dab446eaa5be6b110911e5765c967011d62342b4e65dd563646e2f2110a2ccfe46d763ae2ea184828e1689cfc849fabb0794b95248509399095dbac75a560e654adc45d0a548e6b3858b728e26f70459ee39ae48b94e6b9eeb34287ba2c22deeb35488915a7706f44b5d771ba0aac1522a5ff3f266915b854a2a8b153410a78d9ee2369fa1465a371545c05721523ea8c8aa2c75a9d620ff274909a490a664853a594d996b708b0b24cca69d4d94eb11414cd36505274cd96b94b89322cb308b588911fc8b195671b2362ddd625d16ff0b33f92e2367ba668545516b95088aa9cb728c809417e88b504a790a5c3994525ca9a0a4aeb0b3809417e9ae05942a2c7353c6c5994625ca95b854ace4af755c8c4cca29ef1127e32dee22d0b09739b2e664cd0975a444ba856e2130b0f739a4ecb1ee9f87ecc45555739a46668b08b116489cca97baac4248b7ba8566166f72173314642d3341bac599967588f275472707ba3d4665aa4274a2bdd36425e6146f715b33858f7425d697588791ff3f20e7fc9c89bf404b91cdb291ce17331965889bdc4ab488ab1575d50c257719)))
(br 89
(br 120
(k 9 15 0x24b2324226e66113438ba4b1b11b9b861cdd259fa4e11b2249b4ae7e93c960250c9b46456d6e4d95b54c961ef3236918f32de1e26d1b4ae021529ac944dc3c2249b91a362a52595c053223267233233cd1b0449373591a37016191b047d2e6b2b8bbdca7a56574a99b95b1357ad3d2b26a95cde8210e87d9c4044dd6d439f86f2e69eb7232576b61075d9586724228c8f9a97cb9a7bdca786f29e95995521458cd3e6a23c47cad191425305328a2479848a8cf328ab2244bb54935a1996bb374584fe8649e568329e14f459a73f5ba4e4d49fa82a7cc4418bf2b7bd6d0115d0caa9a7a6a1765191caf95cdd320b94588333d9c515190ba7f9fa36574449333557cdc4ad5f2726e8d91926b377989a9575b20ccef76192b50c328bb370bb5b15b4de9620c8937914a1a9e34e56107431ee69cac41c670a1163fd2d0f1166f08ba1a0dea6d29aad8b920c89a1a9f210de2149122556089259233732aa46994b34c52e86832969fa37373f91b0cb4b237371bc579ee83ad85086f4c8a2850e645a244fe62a09e444a567aa455627f370da838ccd62f0b)
(br 105
(k 8 13 0x13729ca08ad48d2446d22588b1a1c5c90845d05212dca755823d04a0c8572f515a2de9e16253262652b66e5062e17247cfd5712250adca0c9deb0b10a4acab48885508ab48447956485734f15a90cdc244855591e215732b848859368725628535486168324e399528f4c8979cc33ae48f17c9ea33372668b8428b29acc4b12852185d3c2e48f2ad0a54cad16f723611691216a5a86ba52d1b2968dcc445ac4a1a7a1252c3fc6e821427ba2c8d9ef4113720cca2451e285415cc265629ea5c4c2a51e142a0d2d0699296a9a16a79434dd4f2ea2c22e96a7176a5832972bba3c26420a18aaaf0b07f4887f0fe8b3293a22d734b46e2f07)
(k 9 14 0x13a162738bc2c93bcc2be970707348a2e2742e8594e93c838ce5b91ecd06723cb7859cd1619a6526a7361bdc3787996e91459322bd1719709264858cb7e96e8b9b8a4c2c0918ca430b7bca4e620e7996c8ca2c459327991933c2cad9ae19d178cb2d3a0ee7ac2cfd0589b516b75c88b117414cd09237171412461642c84a46922dd0b909cca4a2e4cd0945d22888b726d0b90a743f66250e221363dd6e85d05092171790ae4f30f1278388c937130db0b7b82b66f0b08b1fe9222e7f9bc1cf78d889996f720e7bc3c133134954342e1f1b21e22c3baeca4aba909fe121fc459360e49c45a4e1fc79a2e175d48444d0baecd5ef373290b2364597707216f711b424fe42d095d84dc1d0b45885a15ef2307726d0a458369bd5d0db25425173fc3d72a11371173f1018b8a0cd42447f56d266f1b858505318bc2c54a922a5ae574a90a3499891742522fd8789ba2665c648086548bf4899099594b8badca78918ca1621586458a0c26562830b19a33523198b9647ea32858619370b0fe42c4d2ba0a220ca7f10baba5e5b9e419e168550d7422d6e0fe4cc4d2b85c8430eaa30e822831730cfe1452111e5bd05114051620273282854c88b9452123644cce5bd0430e271124695a97013c81e99a7f1e49b90b44d170f58999e8226e02855091340461a9e1fd0a668e7370e619d1166c652335112429013f8850b27511273088a83252e4a27729e56447946624de4219c8fa091b88995160ee515041368993cee3999532112731164299c328ea44890a23550a341429dc8d8ce4dd555050a7f61aa5eeab)))
(br 84
(k 9 15 0xc32c41eea358a3c2c461917377b8619174118645ac5fecb1623fd1b6191b14645bfd9609fc0507798ff65a2c3dc8b80b0d732308b5c899a8290a2c399271765c3c1d645ac51e22cc34d8798731f4c37bcdd9607d65c2c61bfc99bcc95936f71e64d94145d2165c3d7297046e6e1967f0b98844c4c32c9b32c2e82236772828927e9082eacba0c5e370b11e4dbae022e45c842c6caf65d042dc50666b96b93347a2c4da6447844abd0f46d9650573172360ee8d21572112af03ad04ef1b6591b4db0dfe214959dc5188d21572d72265ca3c11ba0a15869b073449334dc88923190734490b41379322968090a7712154c21651a0c5ce68961b2deeab1ee24c8b8391314195c1c48a424ac99cde22f322222d13242a0cadee83ae51e4445cbdc6191695c1d36d30f33b89722c618ab7f8bb22e167b9de5642c9bbac22e56f31d609f9945d9ba2de6222f342da6b7216798859ef2b69ae51e0405128b5b8f713f3dcee4fe9e446568b5cbcc87a02eb1121171b1ef2b5caac4592b3e88dbfd0f40512bb27e8d93745a0207d99a2c9b88b5ccfc2565f405131b7f8771167d1192fa6e80a25eec36b86baec2372780a167f925405eec310b43cea14cda1eec342ae536f1)
(br 79
(k 8 15 0x49c93aecf704b977275ca0e49c5cab33584bcc6589ac25e60972bd0995d2446eb249cf746e833561c2c32d3a3cc4acd71dd43618771f5970b5c8c32820a78aa2c619969780828a170920ec360ae51a187071163dcd741d870b0c37bcd49aa424ac9b84a0e26dee10136cd52185ae54323047bce127b8cb42ceb8b820d1eeb11ef79ac64ae8cb8485cbcd4e058a0c8d4e972cb8bc3c495e624af3106518aebdd170b217170a775cd562085cac9b45bcd722172b26d7613580cac9ba564dc57c9e6a1064b9194d66f2b88bcc4d5aef707988b47cd66e11f3712eb90f34b91657a0e570b61bc47b83ce56c37890926f175690f24ef30c379bc4f74d84dd170b1ef09088cdde625727050d666b3785b0d1e212eb18290bcd4ed3)
(k 9 15 0xff32ceb4d42128da3c47b04d761c2c2ddd6405092929aa86163f46b94f1b3dceb10625c2ca151e4cd1b6bc2e82ab14e42ceb6b933266fd50d970f0c119aa1558b714eb10a720eba39b05d6424f70ceff41c3fe96d71064ba3d8612f093f4a5aba25ea6f7043e8683ae9439c858a0ca1a5bfd97190b94d55626a5ba3c41ae61610b4794eb11ae53addd642c9a9351b42e696ffa1a0c26f357f832a0c4b8f54188332cd4ad9b6168f0ae8db43a591b9ab5d86f10c378a0e1e29ea5683297075c82de6f093f4a5c1d4ed323646d4b2ede62ecfe182f3186834687acdc6ba6e2568329d1a4cd6eff0c39bbdc3de570b559091570105bcad3784bcc2dd724dbdc619725383bb059629c3051acb9a85092ec130cbb4d8ab11a9b29ccb5bbfc2dcf75c8a1a5c80adcf716e774dc2c5394342d7b5c8b930c4da16bb50c1e463cc2dd725dc1c50e16d729c425825d9435ca6c50972609233cd434d88d1e6a19956ecb878a7075b0d1e5388db0cf36bcd479a1f430bb1415ca5cf795c2c478f36b87a912eb3cd4eb70ae94f0fa1a0220d015d89735cf76190b3dd0127e1de1687d0d729b788f722f3726e859ee8f21e7ba6c798f33d61ea705393673609865d85d9948d28572182a7176a12ec1da721))))))
(br 126
(br 139
(br 120
(k 8 14 0xb110f539de17244b5e36ab1358f939255470b10f7a93b4184050f58ce64985341a555e494a794f45ce42024193e8b9fa37355cbec7d8fb20d72d30a0c064e4e4a5a2d3b83a1e4d50720e9f4050f14994a4a9a845ca6a619492d3c89a092916d3ed78d84fceda6276a79eb4125234c33abe724ee025713b48a1eb110f7a829b4e769f7d92724f29093a046a5c9274dd1241c894ace449e6b0185acc2728b8391e46d0720e7abec7da7d4e4044650657a370713e80827d019a9e49aa0c6557bed660a597cb910a9aa0d173326a83c6daec3)
(br 105
(k 8 11 0x89a0441d02c31029489127e36b111948a1e13b41902534653ec12328986546513609130ca4a632fb2730761a545390620d821cc20c539ce6e4d626c14a91b0a327e3655b05dead236226792268939889a255623242a2b3b23212b4189ce42c2534f49cc66769f40839a7294ab42e2739aa52792e242ce66527694c652246d3726a4ec4c4953d2b495a085be72879ce333b58acc839f60954685340ce5064ec40a9cfb162b38789724c60a555ab9)
(br 125
(k 8 14 0x4e596af13e47b0c3c866abd5a9c8f587acc2770f1614650689ce5963dc3d4e70f11639a7c4d6c27a9134ba0d722333b3dc33abc57a7c4bdea9dc3d662548f1ee830ce07765a5c837b93b14e4699d5f3927e579ee8da7d868111357892a6a94994949e44bee294c656612a1951947cfc0ce812ae7249492ca6c6af26a9ca524a855ce52965bdc9aa531b61a445791643d662bcc321e8b4683ab0d2e13a97141b1a768b15a4a5ea44e32f712a4e596af41ac461894bdd06107252bc94d2c56a4b1b3989509561d3c92bd4a3a4b1343d2e535492922e465408619952b5909f61ca62ac10819c8c32ce7a2e46188db0ca2811129509557895619964a53d3b4dc408c32bd1b394f69a236af1259f95e2b48966a26b31ee2a4cd49636c3a08b32bc3dd56c308b9fae66b01)
(k 9 15 0x12aad1725388b27a5392b1b83b0c9d8a3938a37fb2c2032765a5c15a6bd2c4a9533ba08812c4204b189ce4d75988f4a4ff0a5a2d06d761816283938af7f92912961a5c61a0def47083938409be262bc59562837fce45195e244c120506d765c6450ca0d6d1b12735e720a232d664a2049da0a522029bd05293cc2d663fd011fec111a50e32810975c90b3289bce51546d6459885ccd232cd0227b2760ca4939522762ca0451398f549cc6204a99984f53740ccd6e24e9d8de4e9168110a4dcf54ece6939e56620c9322d2725d83411257aa7a4ee324f49dc64f546ac5970f0af7f9ae404d78d82051b35898ad23620d5ed709592a6b018583ca0444d6677952570efb1a27530f74198229cad48889bde028d08125672202b37bb0e462bc46a9c2728140616d71ae978494ce2b4f5424be9140616b309534839a8699d6529859292a49546b2e1e2cccb12a690c34aca4c10af658f761a72878cb30ca96ba063210644b5cef15a1975d5261e21466a2daeb30b33a8cb8788b23c3395e459dc57a25aea9079a4859c2d139a8891a4794a86554c048790625d5ac11962bcf741857c942772565bdca1bfc9995e255ef139c94b19659a273f1971b3bc599964d626f78083d4ceb393b3d616b31ea9d9437fb2e1e05b99b2c2cccf1b032c2d6661a2ca31131bd96af6ba0682ab))))
(br 119
(k 8 12 0x2ecad69a66fb099aeda7070ce609161af336593b6993351cbb1a73b7dc642cdf629da62ac59b4cfb5690749c41de241da6b35d82ee82ab03c8de4159bc5af1b022576d78d81af355dc6de2212bb1771b44e32ff107264fb29eb21567d91b78acc339a6a79a82c50669a6cfb232cb1a6283137baae8e2cc9392ecb0a70da9b60966d31373de36fb4f853b4c34c975883eb4d829b0a769c6c3054ea0aac2273f4b9ee33636fb56865a5c22ccba7a773f3dd2726e329562cde246878956b3a0c6e0323)
(k 9 15 0xc3658659275cb0d1a4248b196c3419a64dcc378c2c25cf72ee120b93c67f238a8f14042e4f19fd9c69cdc2b48f58bde160e6b90b92d922c32ecb1186f18dbec32c26d3eb91ee4bb0df646c186aba0c4c44ccba08d761c65fe43c7d89b32e1f3121e55986455657dce4559f6479134d997418585dd046bc6c585ae809012ec50e3692b5e830b09b808cb468912ec9fc05564e4bb7f89b7bc8c30dae136bb24e8fc0616f10ab99d763c513117019f877177378d9ee25c671015ca2c78a021dd96af0af3b89533aec2ae72f785bee6aa90c38c837c6c8db4e0e0f19b85dbc60f154640be793c53e569075dc6df619a78c6c9db4c8a9e29dbeca0a665043ca8278b5e3627c9bceda64bc9b94e338851ce0e41de33b7dd261e08b419a64251355bdc808852268099dee46cfe455390f2a09e30145bec9f9575d9570a9b1cde3619afb10655a4a9bc2428a677d8b719c2652257504c355c4c0aea09871355c05ef35918568ad35e373704a66e9799576fb0929f72928892a667dcc47dca4ca1f7293c8939ae5ba6cad1022764ef5a0c3c8a8568cb37283075da721ea872ae672de1ed31338790143e361f70f94880b0e4ef1262948fba0828913a0bec4a5f644e82d326e4aa4693bc67222af54247dabaa086530aae944418f14a99e53318794180cfc8d9ee4fc89bde7222c45d05ae808f70659baed3927f017d92346c9b9ef312c48d86789d040a640d0451102289966ebb14f44e83396984c94629a366529e93ce430e4f0178cd616b3)))
(br 102
(br 89
(k 9 13 0x4ce5288c1c4593561bdc339336ba0e257254d5ef0b2124e93788a52425e6426162230907346e2f01454f30f24aa08f71097bd4c929254da170f24e779099a9258590724e9abcc849095d9170b29cdd022ecf306f8a88b919338ca1f072264953595a160d72e8cf0b4591961bde5242477c54799de21f1785c944961641e324961f2921645dee4052577d04779194de16187197bcd636a111b8592545c4dc2e1e282858918cc948ccd48884ae4b4f0ced785a2c204a19ac248488388a328090b27a9ac8c48889a473541c64cec37baac4acef8b91b22c26e4a26f1b9ab0c24e959a64a26b2b24b2761bce222832b257294452324e4dbce1e22291a2ca7136c3839393ccbb404809292ed01779299593f90a2c958af90b0c2dcef106798cef70535d9e737458671072711941bdc1fde737619194ae2f3585bc4839ee43d59798979e56d889151871124a45e020cb3d5162341548bb3dc48942909e31727e8d9ee43e2f410952a68b118c8f71ee33c6c19e36f31019e9ef17778f7122a0a7419e1f530ca418f7424ee424ff3710f29a6e22c8799d5715095a02798f133cfd162ae83a2c4aeae670ae204ee43843bc4cf3f5d89fa57574dc90c1c243579f99d5e06792cadef458586745c8f11746672ab22285ccc9b8ce42c53121a999d02bb090cdca245d02af0812861214248851244a133aac8f8c83ca448ca0c42d2f3cab622f70ae84aaa1d4891762ac6333a068212a53937113c86307729cc667508a728f118cc6c339ee46d2b13746cf27ba4c6788895d0422672c32462e3dcaf2ec533cc22cbb9f9394adee6785bc66afb)
(br 97
(k 8 13 0x42cf303ca8632ff41c3c8fe1de7e4fd2e579117583baec464eeaf8dbec455094d6163dd0791a32445072530b12b2b33785cd5e29f12b26e1609795a6ef1798772331f4dc8ca3dfe28a9ba85193c60e3cc78c2c8da32508af78c1d3e10b235561b5428cbfc8cc1c1fc29a5e7e11a738d91957bed2b210a0cd5fe3fd078c89bbfd077888d7d8f148c2bcf746e6afb12e47c049592280a2c3c61646e0e9f5094e1fe83a17371ee83c8c7fa0f192168c90b8a92b2466afb4ac5c405562ac80abc977d8fb2ad36a9)
(k 9 14 0x3c422f134acf74a844e2f013ddaeab22641889c5d2b2652a6b8952ac4ae6af151c2c20e4211f35e6a8b2566bc95e2f310741a0242de65392f0f39aa3450c6456945839160ee6755c2c3c4ff236864466a8c855cce8385cad2a21646a548b03c9fc8d4aa4e2e44429c0552fb11927ef1404d7858ff405d62228594b83bc5e60a77f8a735de2eb14e26b1340aae2e0f755a3d52115486167ba029b2025688ac051aeb05185946245d7191160a28b9aa024050b75bc5deb71fe2328385820d01288cafb20e85bc53626c97bcc3f9418cbfc48e5f070f12acee1dc8326d2e4060e505af0b5089bbcc5090b26de2991fe35e162860e8b11b4da3219d1909740bc48c8eea19a8972bc509328b09ac7d07b1823bfcab0899abc67e6785bec808a1252f18388c9e2a0cd5fe2ac559e22acf133a2c559294d5e299858a0c6446cf14de23350c641d064c806279409dc4fd0234a5ca63fcf133c2df72b4a8495e685a0e41c83a6ef384a853e11b85c95151e709045ca4244e6830cea1859091074111684a85ff191194d5fe25290a2c2652a4488b2646750cd616f112f40892c266e8d82863290d045063290cd5fe484f12423c66a83039c868a4d5e27724aa28abc85357f80814a94ec72178a5c92a2b3785beddebb)))
(br 122
(br 139
(k 9 16 0x27441baca310f24df628c9327dd655b041069f4e84f9b69a1069d58b2c759eec321e1e26d0e6ad7b946256f71f61cd970f4eacc3c50f5999635cf143dd621230dd61d6ada0aac3ad5b2313f75855a0c6d7bbec3ac30dd645cfc61bddf6f19a878ac4788c11067d9e2c3ae9f45047d9d74d608af1ccf1599b4588fb59a7443df62add659ab632630b92b51355850c8c89aad0f13a3dc7bd34aea7656f1598f1226f735d8624cc317278a6e830f195a3cd70ad509562b633137590f48515126559164fae46893e57916b127e7ba96c31297b8ad908619b5e33514b7ba422ce1e27cc313ab178c65f67f10f466824dcf19a8579474123c6ba1f3728261bc4fa048a0e3250a3c6ba1eab10f59bc4488f24a52b43c61cdd4230cd1256b378c548c857c55f6304cb87895b0de27d186455f68c8c10a6b3106658a159ae61e22c95b0c20dee87acde26da686b8b31066596725879e3590b132c78ace562adae2e4689625ca0c39906cb1311af2542883938592c4e678ace1f411f68c9e3294e822a87bed2e22afb4fa0ca32ac7da1e0e63fc3c39bdd56b356c2c5c8b1505960dacb10f39c2e3212334a16cb4b94243d191d67b9234ae1f531d68c8b387cbc878a735cb34e95b4121e1dcb34e8f756c2d5621e7bacc43d669d027662b387c2c22d4e6bbade2b71155790f458ad15e8314e8b758ad35cd15183c6167b9214561eab2964a5359089722e2afb08327e5290a2a1064f9b4f19abad72121424f743c4acd785c55024850943da2ab226539ae29cd745bad6e15e759f67bd1c93a2b2b35c938d139858d054d8c943908b18ac3d963dc559d665abc4de127890b8acac3ee423ae127b8fb8a82862b0b4d5e29f22a19c8b99b5d868d)
(br 104
(k 8 13 0x1fc9b2dc7dc1c558af272f77dc4c3accb1ee4eace4e4a4f129a6d1418790f5991343d629d4d8eb32ca30e640a1441d064da743de0e10b3584b0d1a41c89bdd6f232264d527849070b12353b09919097d8b716f3712558a761ef3246619f618665bdc4e8972dd1b21898cb046d0d97410b7235972187bfc15ec316e59c3e4aa09150cb57895a0d6f0f07398a2afb3c4fa0db29129369cc4a5ee4a55e3d1164dd5f150af948fb117378a88b2e845516c3116b32bcdaa12669c857a862aab07d18620d666d9488b2cc41adc3eabe2af1a689886592d6454e4b4128215e59bde52fb2528492524b418792950672ab09120e52f14e84ea56a30f1518da133339ef290b33542b0c1fc7ba8c7a36add1b0b)
(br 89
(k 8 14 0x699154cc569e25dcfe32fb1867dc4c958bb3ddf60f12b62b2b13a10639a64fb56c85a7071f60f78cbec94c1c928d3285730f1f687a0ef136824e2eca769ca469ae6430708b5b9a650572282d355c3e7a1a7073dc9f9eefb02de82d34261e425eeab5688cbed131e24ada70724a22c9ec9c78adcd3a0c3d3b2323221335465f64954d29a5bae492a429d87bcc558b12862a43d2b10f8c86720e8395d75e2119a0d4c116f78cbc42e61e20c33a45f623294a45a62bc99a7e93ca49396eb950893cfc459a72b13e489761f6619fd072911641c65e34d368fb282d3039a65a64cd3f0f250bddf72906729309878b76984ccd5eeab5689f95624481699393ddf7292920b2835892743c87cfc8ccad03412928c94994bc53b0b)
(k 9 15 0x993ed294648c9f735058ca5f715133252bb1433949e160285764bae4ab85c94ff879392ed0f252fb1ee93bfe321767592efb1f6698d35cbcc12e45ae5624dd830b057bed195891917657c2cd350ca62b4d1f6455a68c858c3c58a4e7b9e3197f8af23c5466aa0836a86b20d34ba04fb370b112e41bde32ff15aab025cd3349f515505355dbc6175d0cb2ecc37f8789f661bfe6a0959e687a5df6b910646457becd379b0d1a1ff4107dbfe82c1568a09fc9498643e82d31745c9e217661a6d19196b77f879c24ff9a8d3949b434c87a0e197197fb0483865c8e1eb7a0a743ec61c1c61bfcce3ecf741c61bfd060cb5bc8e1e41d3579a3517210f10419873f2b4d395c55f61e2c31ee3de42fb838b9256f70972ee6a4fe2a242eb102535e24ecfc56bde32fb176659a70f2122ee43079182e67f151f707232102d3aca4249c60977371f6b99ac250f79909494478fb5cab4698879a7414083e98632c8f84d040daa192d666e11941ac53a0833ec5461d05e35d127455020a32bd027d9b85889515e8150c565221e93c95155c89b051a0cfab12e44db0de34d0f74589bbdd862e47998630cf34188f698a1accde124fc61bddf61b414c8334e7efb0dac378cd6169f))))
(br 138
(br 86
(k 9 15 0x34c60bcc559a6991a6a745c233097590921ea7798959d70969a7c58a2234e168b90f3cd0b142d34c8a12acd384acc4652e5082be171912946d66a183b445990b5d9d6046cd63675c244461268c2d5646c1833584bcc338fa848eb156a368c2e3224e29dd7010c13e93228da30b9185ca2e304b12865288c1c45c8bd3446cd58223735588514f32f27cb188c25a6ef12e48c949a491a535342d76608d34641071148d765713b60a345d92eb103acfd0f4b9a61dd07564675d95f0b95858cd460a3457c2c6085329d62d38b91b2361ce6ed310f2be5239a36243292771769b04234793f885c3d2eb94f824cfe39c6c84959535296084dcfc306b249ccd72971622c436c4445c933491b215cb4c888bbc4e5217244e52972133785aec909622c5218b89a9d622eb778d31a67922e94a8445da677a32691a68c8489432945caf531173c91b50a7c1a657a6642194798883fced0f4881955f2950c2c5d9193bd3528636698d38bac56642c7790b8c89b42c9f50ca48d90b3f91912950c2d5eb31374a459c6cfe44d094bac5a2fb)
(br 70
(k 9 15 0x43d0714d5c833a1e83ae652fb13641d065cc2c53a52788fb43d1f41ca1a3e95a0f2f0b79db0572f31e63cc29ed35cc1d165384da0eb927653e52c17d90740441df6f361847972f341c3392e2bc976190f2bcd39d825d632975bec186d3838589643fa0c34d82677d893b4c19da64592e3c55efb79850b0c4b9a657916b11a69b88319df6c185d76569510721679c245092afb608539e284bac84c2c9a92b8489aa2de287bcc8390794875d3656236530a67f9abed720f195c04f31474de524fd471a657cde6afb253070fb4dcf134e524a4b94dc40bc69a49d07908fb4dcf19ac2d869f01dccb75b0e020c395bc6162e4cb1e232d627d1961dccb41cd75ca2c41c5cb5de2c37988f1965cc8cacc2c46caf65880845cfde6535ccd5f6a908b1172b698910fe8311b4fae498a26c17d8cb3ac9fa365b88514ca6a6a670ceb775a2c14cb775a9c4ce9a8982985333d3441ac5d6fb9189b22c2c51e2c637091732314f5c8b1172c184b4c698d322d2e26c94a5d8234c53d166999c2566aa6a5d72fb7985b982a33ac5b9623ccd7609f43cd7226f557588cb05ae8b14d8cc24136f322d2efb85bbc29da69b85cb4dde2362e64ecb808eb197018786bbbc106c31865cd3656f1858c321622caf46d86f10ce2e4732bc45b0d06d38388daac29a2c7324c49b4c8d850e6e2dc6c609736345841d8c2a57273878c121eb969820d6295286cb57cc41272b87883a0ccb57853ae5a73b0531e32b5c85334c8358bac19d4e25d1e272af5084b90157b2d5223c47934409f43f982b91a62055ea14f857a0c5087f1cd829f15f014ab0df717)
(br 62
(k 9 15 0x11ed3216fb46423c61a6c61b5de6858c348d0b445f6f1246888fb0a934de31123234caf445e2f3232879a62853708b25ca6254ce811828f7d937136445594aaec9b93741b0de30bae8508a92dd732310b509a7070b969a32f30c3509621a6a112e33c650218319478458fe3052f0b34d72fb0fb8ca4e2ecc32e42eabe1642ca3beda615eeb42c9f91657bcc83b4d52f1a6cac85a46878eb20ec30a6cad870b7883c516b112ac3186a919611eb94588332d5e0ceaf61c2df614d95bc44f94e60829a7ca725586067a6cad72fb1721734d17359508c378c1da71711911961a860e236579172904595f4d95c2de20e70b23221f294d8af26e16c10fe0fe83578a145ac47591145c95c2d5e4fc9b2a494c652ec37db449483ae52bb85853602b93047585cbae16a191929116285764a5821168358bcc2ec28576588bb3ccd760d76522c46bb44c1a6c2e322147f22c1164b94e9e25c9395ae414ef3459234a4f3095205e70b4bb04a68b946d3788875d3432e9e75cde5226295ae453d134bca53785aedf613e60849cad73171425c8691734d6082869a812e562f31731169822e521068ba6bacd70a7a568b7d8339174d759a6b920e41e220ceeb037aa6b33185aede2ef)
(br 158
(k 8 11 0x29da71722e0b7458a74f8a961c8dd70104fc45a63ac3ad723ad572380bbc0efaa8c395c45a70709f2c5d62ec549a2eb27e9ac6d861a7530d3598ef34d829f0b38d9a61fc4193ed350ac4548651e4a146e6a1069c8814fa85a6c38b89f13e59b0c4d836b2d522cca769859a7cb177d5622fb2323ad35a99196192529d0f26afb4648d9364789ab054ed34f847a37191730f135466a6479358dbed6646429d624bc4290e45ac572d308da7d8246d6658beddef3)
(br 166
(br 54
(k 9 15 0x3ac5cbcc6b9730b1a30922e4092529d1722d724bc3c5c90b598b9778c3688971861fd733f12f09166688feaf1ebec2427314e4da04599868f1214adf6425deb9aab4c30df616e9b186a71f6b340841da687833aed3b3adf7210ef41da607f4f98667097858976194df71121e2566713630d2e537dc05727921623d222a6f31a64d9070b0fb49536bb1f6b34090742475bed621d70b16657beda3190c334e0e7d8d721ef31a2878c369c1c61bec459a65b87da0ed35990b34cf33ed5e49d7641c45da6fb61868a32a7176ef75d4c4bd66618eb0d359987172990b3ad6f37408d32162164da5df6256f341da6c34785dc1ca1c2c3be16eb045cbde63adde3ae172320e79a170f13642d172985d92f2b41d2a45c27f3545ca69f09741d1729c2cfefb1f63ccfb3bd361f6eb48e5622efb0fe4b91f0ba7861a560ed35ca844d89b5c966136976186bbbd763ed17176ef7584d92b59c3c345865b89b54bac5b9723acfb42d86972167d9214ae0e77aeec61f629f55859e63cdaf331e685a0e35dde25c83b19372dd0735e96bb1724d8b745d666bc3c2dd2b878b72c5de1deb930c77adefe216b92de2eeb458b714f45ae40a68b5cbec419365b86ba2d72f31ae3f85ba2f3b35d16b321679a7643daebb04b9072b0a647cde167db0e7e26c5ccac4788f9592b59c2c2ec9b94ec34f9de4ed6614c599732b8bbec22d863cd2b93c1da6f1)
(k 7 11 0x464d317669c1c1dd423c8bb1e5d6fb12a688fb3c8a93bca72cc60a5441b4632730c345830e168b758f3212eb8c88b232eb2cc3f92ec37d8a169a3c405d68590908b6bc2dde1de7908b2ec3babe16a10af509831907f5787f75b45f6ab22e4f9de1d622de669adc42d0745b0d1e30c69c5c61a7c5dbbd42105251066186722e1623c7f22cd24ac42d5f0748935663ac6b98675a2c7d92b0d28385abda2f1))
(k 8 12 0x5dc1c2eceb94c2c4248b858bb08b6b8ef759a30b94c644ac5cc456622d7613b44d672927e4588b5b952b979c3c29ca18b91177877ca44ad868f1368fa9e77a56b979853cf2288b345d0222ec342d43294460ed31724952b8ba1630c205e75308ba8465b093b286573713e485e6b99a8aaae6223ac9528441e162bd0b89acc29ea1a984da853eb912b6988bb4ca61a72b3bde6b10fe4d8af4fe161429508f50a7da6c394bec7d89a96e8b798fb16ef32164dc45d0d0787acc4d89b26eb385826e568b83aee7612f4592f83aec2dd16f36b90727efb0be4d66e41c2d8630cb71725b986971debb04194d2a1e7355c98643cef45d6e8b7589abcc13e41c5df623e1683b0c8586199cf312a9f7dcec8f829ac48bb0df685bada6f1))))))
(k 0 0 0x0))))))
(br 102
(br 136
(br 74
(k 9 15 0xfb24aa2bc42cc968f2bb87879abca2a4ab378c9c2ce1e35d2b22d2530d562cdf643cfb4ad0d3c855c052124f2ba08b3435e30b1f644cc33ed8e51d0f8b8ff3ee5621f170b32bcab7dcae4a4ae1a1073ed76c70b37ba0e31df747a28a2bec1872d7db1c43df717186186c77dcae9b191363cd5e5d91720c839bd660a69b2bc4d879cb4a6bb15ec34b8973dc4bcfc4bcac504a620cf6c70f2bb0e24ae6a1072b858654dabc3dd3714f9fd16162567920e6ab37d90b12b26e4af31064d5e6fb09b4185326d2ebb1255164e4ae6a1bd3651495cd616b3788fb3c4c3096a82c37f9ee1dd2b7dcd47b83c53320d8e7b7d9869b2664cca6266a0b5cde4845dcd45d95f2b7d895cdc57a5c4fbdd870b55a0459a2e0f759c654141845aed2e1169b08b4daede242c87a165050b7f90d4d5ef331434dd2b505fe7b8b385a2c232b37b9e317558515353ca6c25d36a926a1ed520a67b4daac2a52642d564d4439ef3f4ac21e53a08793db1d36b918e039cd65a6125c959e55a4ac2ba173531d56bb13341d522dac74d91b8c89b26f0b8a93741c5690ba79310af4f4da333fa289baec4db1c19d761e54163d3c18e8d9855a46e32730f241bde6ab37d9d45792b20d762bcad0c23fe5626d8e831373fcc75d8879e661b1c22de6619272b579e5f613e51c2c4d4f2f321a3ec9b9a90b41aede23c4619dc23699cd5f678cac6b8c318efb95aa4121a08f661b1df644d4d186717ba6c9592b3c9211766bcd499a1f2ba089f4acbb78c2d5699)
(br 84
(k 9 14 0x17263a2a2b66a5514e5993f4d95a451362b50b599d4458c7478b32bd2624c45922b32563de7e30c7b63a6c8f40863a6c4fe668a86387745cfe8ab33a9943ed192e8f317296a1661bee2a3ec9330c1edf64790b3dcfb43cf34d9ae813289b3aa5c2ccba8a88b0d740a6c4c9ee7da3caa1f69112221661a45f6b323c808b3618b312e7b9ae9b85a04ca264404f6fb2828b8a0b5d1624c8b26df6b909ac5c6ba2dee117354fc31e8a9ad7c63ccdf6b33aaac8092321a9f89fa44f7337584cdae8b27423a85a2c7b1ce669155895a026ba2c46cf63ed569124a9d5991d4049727c92a561ee4d9aa7e916183de4a9a8f73ee7e4510135e4a35e6a55099a2dae1d67ba6c8b319012030b519373ecf75992b0ae83c0586654087bc2ceb3ec35d161f5360e2d755ccc46d0d4d9572328c2a9154d49a256fb9fb0d3227e86c8c5cccc4cdfe7baac7f90185a8c83848c5c4766a8b7bacc28d23a7935a090d4ac9abde66eb05ccfe2a0b3a3a033fa28992cd339abeceabf)
(br 76
(k 8 12 0x2dc35d46bf08f26d5616ed715e6b90b5da6de230c42d4675cac42d5651b5c4fe16bb5f896aac30e1675afc6189b858bf2ddd6f13bc341e6f12170d5b8552ec4add679add1e042cf39a954869d56ef14d8b735c928ea41d0b8e8eb42dae5dc847593f858559e485bc63a3ad0b6b9770d5fa2c21a3dd3710255d066a78afe160eabf1257baac2fd0a2eceaf14da7c1e2f35b8c32ac41a6afb5388aa6a8312e41aec5d8a1c853541bec5066a16e9ac4dee485f6ab5682b47547626ab1eef10834d490a14755581d64250e6a8328a5066b1356bed36c7)
(k 9 14 0x16e40afca71154d5865389a974755f8b72fd02ab1761870b26d7e9f055bdcfb4d8ab186fb53b1c29e1e11661a2f0711b9abdd7e42d0f116928339948561a2e214759abdd5610ba2a1424f2b79861d8c4545def252367982eb0e173578807b639764a3ac647bc2c3aa6c42897a161c51b3dd86ab2e96d216ab3acd5f6b304b4eafb4d87d9e72529d5e18ef310f3ccf1928c72270d3aa6ca75b885c751704663a8b349030d1d624aa385a7d7e47478c343c61a194999ef0d3ad945f90d7b9e62ba40cfd217dd147d9191f679bc4e23ccfb12b485e6f1348f33ec1bde67dbc5032559a748690b4f82cdf63ac5b93ef30cab378c953a29c86aac55c2cc70f742d562ac7f49d0b78acd0a3c4ab1254e97628a9a9edf6c70a748892bc4fb4eacc49de29aa7cba514a2c8478c3423c9159916ab1e27d841e5690a6afb598a2a6afb638969e28b86a6c458fa9f3a8b34ac32bec7da5c7f9f63fc4bbee6a1fe7b994755b88b0ca9785aac4bc86a4b0b91a1e4bc7b968f73ce82194b30ca26a53a08653db1df69b1252fc8a216ab3aa7d02b912e14eeb5f81866675558ab42ceb12ef34f8f71178ac3c1bd174260e4245bc5c3acd5eebf04dc3517089984eb357baac8593611442cd321a2a2a106910f74d89b9ee419851e759abed661665d9370f10979a5c53aca9a848937137baac454d248545454ea8c91504198643454d8910f24b8790f696a86830f228ae536759abed8ead))))
(br 142
(br 76
(k 9 13 0x152b70b74db1c7b85b95256c85fe1e675976ad91a5c4f952106bb05bbde269b63c3c26cad7e88f18ead13e549250755bc4d8e9b7b84849a9551e8b2a426b2b41921898fd53b1dfeab1ee8590742d3e1d4839ee7fdc552146ff778ef1354f952ab1522eddeffa08216f79aa7c2ae1646e0e3ac48e4aab30deea91d65d851c2d3aef98846d465d92361c1c157351d6b72ab0b4593554bfc99a4642d3a868eb2aaa32edfeef90afc42855c2c2fcc34866aff1fe7ba16579075d89b42d7f0d4582ae4661bdc2469b61c1c86a6a434ab91c2c9abcd3e24ca320e8d91e10b37868857faedde565231564dbdc286ab2ed0a25683156a70ada0a43139abfc41d13578839fd76f31360f2451543c8de86a0f375dbbd8ea1041add7e4ad377f86babcb715b9a9ee4d616bf8b8107355fc2d3e04d686ab53bfd8e3ac4d5470b0a31334fcea9b85adc2668dcd5fe0fe29cd616bb77826d86f717626d7e1dd6eeb15e5d8af2ecb74d8bb30ca326a5ba0d7f0b21628dd626c26e7eeb5b90b4cd1b5dbbe1af1)
(br 70
(k 9 13 0xc329c9a8ff5187fa6aa16189d26aab85afc7f878cd616b909b2e5e61235c8a7bc56e9b0ab80afe162bc95ae45ba3675a9c2aaabafa169aafdfe3fc85afcaac8e0f211ee28e36116ab28e1675879cd55e156bf1d6a722a41d0aa16182124594e6b0b1099abcd729f0973dcf14d88589b91a2d4612385a0278a6c7fa9dd62449f1fe592664ea360ca9151c2c5084ec2d01142ff458ff53bad7e2822de664fc8dd0533918973de269b099a2e46f35cbbc20f135184d506af212424ff41d16b97987720c91878d6d197fa9d8626aa71358988548446d4e89cd5fea155b1c2e5e62e626478554843ae03159e822cc35f9727514e808ab31c41d8ec350956aa22687bcceb1470b11e17eeb28cdf3317e2ad0b3ae2b17091bcd722467faac91abaaca8248eab0b0ef27f37859fe80bad7e8b1fe3ce6e556025560e19e2641d0b3fc9fcdd015fb0ccaa9)
(k 9 14 0x3bd1b78a9c9f21659aac2cc7fb1c42cff5fbbd0a10f2fe4e858499fe91afdde859088510b3bcb342afc8a90b42aae02ad0425de45bcc77bacab1667f9d61945988399517558592d23675a175577afe423bc3bcf31df0b5ba2c43d0b37acc13f0b1d6ef5f94342c99a2f0d59a145756686c95e29d085afe2e25cf123278aec29dd65d865114aa96546bf77877a2ead29d8e2fc8bc3c839ef1904cd6f0b4551653dc50121e85bc5669109f55851485bc56e3dd8f3330d361ee712dc5ba8c61a7c4f832a2d46ef5f8458f761afc9a93316e8ca6b1726ac37baad660f14584352e8b75884bbcc7232435e28b4dadc10b77a8cab8b838c848b9d6ef41c3c5df0d122133aac84e30b45afc1debf9084cd09aac84e217e8b48acd3a3ccb317e9f041c86bdcb785a2d7e21686ccc21cf727eb785a2de29b0f75993e3fc9a96f0b45aad7221631cef7fc8418eabaa8ab80c244b877a8c80acd7e4d5214055717037a6b0b3cd662ec27626ab0b787bcd8e1849723637afddf41568c30f74987bb5d1622d011170cac3489261fb314054145bdd661ef3330d36ab14621c55946919988da44b313f858918da8e2e46cf73fcaa8ca4fd5598a4280c2c52e161cd4b4b6371721a7e9ee195217fccc77832cdcef2e616145fe19603414591b237012aaa0bac9392d08b37d5637071494dd2246d373890d80bdc13522505014852e245210ca7140516ff61afd5275)))
(br 148
(br 70
(k 8 13 0x142f30f56bc5c2862a0ab20d430b7aa7c7b9fe5187ba6c7baae26132ab22e4dcf195a8e162172b79a54538a78b935022e469b85923798d775c55deb708b50915217354f8eb3cca714e4ae1648e0e8b908a11e6455d626a8aadc4f9e6534dc8dde22a27deaeb26a8a875a7deaab8bae495a1683840c1c46dfe7baac459ee245470b8b9072368bbdceb1ea106f79ac2d3e10a8ac1ceb1333ac40a8e2b0b77afc22b07142f51ea9b899130f589830933134a9132473d464f553bfd561164ad06a12dc455079190787ae5e6c72564d97e7f833906a18390713550cac5f94e918b87b88ccd441bd5fe20e0ea1048c6e7a1de6a8c9ea48e0ea7638a73f41ee40afe173508183c5442de29085798f0713f40a6b0b50bd53e27c8329c20dfeab10b0c741bfcf755a0479a852ac3)
(br 76
(k 9 14 0xad1eb2d1360f342d2a9b5783dd36c75b89f136c712742cf2955dc3c26d1f90a261024a98f137b88ba267aa3cb77f9413dc5692b0f7e8f526cad10f409fe30e461af21aa923256ffa0a5616ab1863fd075d85dc1cf36387faac79abc899e64344a98f137f88b21e91cac9f25a91b1e0ebb3f843d2383a7c246bb8390f7bc3487a4610656c4deec74d87ba7c7f9352b4d79ba1eaf26e48d37458f50579bcacd71214ae47074a89bc1d3ebb8589b09795495869158390d22b0b22b079baeddea10b783a161470b216c38b85ba1721284858b7759dc41d7615c7b7598635c50aec8385a061a41c87a1af710a9a90d2ae46fd0ba26f0d495153d50227f0d48646285559ac2d3e27c4d51551c2c496162469f8689f42e2aeb21a8584ceab0d4290b9290b1022bcce2abb77afc26cb783a1621649586bf10b9acad0f0f5559d6d78b892a6c48c854dc1cfd0c320dea3d442cd5363d44dd8641cd57f0b4f90f41d8e27ceb42cb70ff6ba0e85aedde13628e1641c9ac2de6af0ef4ae1626cc74acef83aed2af1)
(k 9 14 0x26c44d0b43c32bc536b713e22f0b133839354552585bbd46bf05bc5d1e22f0b5f936ab03be6646e2e61c1c11633a8ccb0b5f8fd0ca7ac2c879258590b30e26f75591723645a2e61c1c92c3c45cc3428ca27e8b45deb0b78acc0f192abc789eab74d842deeab1eaf159885bd57e9d0c35d89b2ec4cd173cace1e11751c2c8383d48f171be16b313585a0ebb7887f9eec31137ba6c91a368b986fd1661dc6f99a4a5043d566f18b93722f4161c2d56951fa85832a56935787ea0d3e18e95a1b33283254d8f33ac5d9170b21a1be268794185a6d2e1eaeb42c7ba0e1ea53216169b5f9173f445887a5a7b8b8b7a0bfc435175b8d74ddfaf7165514959e49ad56669290f8b8f5a0c2d56b9226839074587bacd138b8f3226f722eff9a87b5041eaf32ed8e7d04fbdd6675c5e4e44d0f0b387bcc878c72ce26f71234592350e67074d84fbacf31d6bf09f8691722e0eb32264b537868b28f7331e27d83aedde2ac3f90f33acca317e5d83f8cef7598999e2ab13e879aeb38b94c5590d45d5e35d7e2bc7a8aa79a8c87a8246d0f9299d6626f0d495766f0a35f895a8d5e4950d1159fbbd767d0a6419e614dae20cd7579254ac838ce833ccd759842933454a73735c9bc1d763bd2527c5760ebb0c6998f759b5d7e8b8585fbfc89bdc7b8bf7f8f327cbb83c9c7b88383a6c4f89b5d89726ebb298f351841bc43dd672324abf33c2d86a1)))
(br 76
(br 154
(k 9 14 0x3ac21b2b44d7675986ff22a31e26f31e61fe89bcd5e42cff3cd860ef9b8778ff3763c24425df0b21230e422267f12aef96bfd76a11fe5b89b638a71de5d9092ed8ead4b89b30c79841a2c44c837aa54c735dfebb50c8c758959af0945ca084d95ac791c4dee3dc952b49b176d72565d9423d483285ae56cdc3dd3e4acbb4a87ba7d365687ea544accd1315245adc4aaedaf418591318e2268390a342564690c2ca890d4794e4ac63aed4220c63aee42c306bc6c31d5b137e8d74ac95b1e1242d1b15e2b58e8dc4e43417faac424759770d77855c24434928e2ab61c5dee27cef0f73bd430d21ab08f258521aa83dd3ec328cbb509250a34fbd6828113f5b88b3acbb6b9418b93f46ceb9b92524b414dc4dd254fc8deeab85861a16075a0aa4ef8dbf4236bb77c2422d063ad5a46d0b6b90b216ef5dc84204ef5d9d6266a1546162aa81285870d7fafc4aca11ee95558ab29c9b5487b916ab2661eeab918f71177baad1b3fd86a91dead5f8952b42550225636255fef35789b9fe7f26c3fd430b22a2ac339eaa190a54569217f937242ff85bbd7618641a9c20eaa45656ab1424daec8988314341a6ea6236fd26f09a0ab42ac7b568ad5d861aeca707b90ab612ff28607761a855e54890c251556bcc48a5656c5d8efb05da545dbbdfe2fc4adfeab3ac4adfec309112b2b5595efb8b82a69527d7661a2eeb8689b09b146954f9e6af106869deb71de21ab73bd3620c87107374aaec485069588322cef5d89bb0c834fafe16f1)
(k 9 14 0xab909de26c61936a72ecad63bec14e5d95afb63c242a5565d98f0f0909fa9b6383c5472131d863c4509e321083909214ab1d77070ef5146188b2ee467da1e9590bfc6b83dd162569563aacad055a54c73f61e56abdf63d4f17585faac539155fa447f9e32b091b1e0e9f61c5c21eab45cef3c6624acef5545797655a864a1524aaac4a8ef5f8bf254f226c4ad8517176ef50a062a274ab3fc8d17612abb918d7559fea13c6430b11a7782bdf6958b831e269ebcc51456b1e2627ec791a2efb04abed13b58fb44e465bc2c30cf38fa56898efaa83aaa4b71068985dbec3b9aeab4ac2e8aff90877a1612246c73bc42c5dfa2551312b0b08185c2487a264dc57c4d0f799272ddff212163ec40c2d7e4ac85a7d862fcd70eb6ba2d6f177a87789fbecf763c4c2fd5263c3c46d42549de1defb6384dabcb72a4c787bcc559f64f849beceb87844dfaab6bc5c1065fa064e17e81102ab7b8c3087a54d740aac40afc6bade2e46dde2ec3ed5e5d9565fa04b790c2e4b41))
(br 70
(k 9 15 0x4845f8bf809faa921222eb9809fa8521280887bcc799062e4a7639deff908657ed543cdf647c79c4d4f18657cadfe2bc57956ff788236af798c30a6af7fcacef8088bb0c28e46c77ea5457879c25722e47fabd2a3ec87a265b88144d0f5cbcc618ab0cefb57916ff9082555e5b9732b1d61f6b92fc9555c3c61a1675a7c859d6d78b82acea0be8187bec28c53aae2619d190833d889986af2aca733c85f6ff1f63ee1e2bcb789bcd8ef50ef7e8b918ea730e2615663bde120a7759ee8daa48d956bf0ab2fcf53388a936ef4890695ae45488ca448ca0d4e2849526ca18ce8355b1df63bc11f1355bdceb0389e2ab18e538a12555629c49a555e5c99e7218e5caa430e362e5e2ab0c34a972af95855afc7aae463986a748bee2e2551914eb714eaf12a5395e464d75fc6c6397e2fcc753863c655213f8c8c789a0d5efb0bf908bf8cbac489ae17f394acd71725f94e41c85162fc5fc842868319548eb25c8b25644d06af4a831bec849f68304b53933bedeb13113226fb339069510648a9d8eab095906a145889a32832264891944d06ab0ab1199cbed1b33922a763889c8519548185567515e834ab0dfe0834593ea12564f9069512aa9136b7186255f63ec9b1f6788ce95958c326d3e0fb33a5506212458c2ab6babc518a97f86bc25213d502152570e33320d56bf1361e2ab8b84faae1235c41cdc4e49f3690653d2b99afc7589f4392e26c835bc8c489064fa56f14588ba2c26d2297106af7dae6163ec8aa2646df6c313654adc8487f861a0d8ea18990b78889aa48d9217f9e29511341841c4d154ab1df6af246789154584f937238491b26c9712a54abcc77dae5e735)
(k 9 16 0x30d529b254255065050b42536b90c34acb430dfe8589f26627e130b12ac39190b07ea55872304ab0dff2db0896bfe421341064fbd616484f57fae4227177b8fd7f8f524a8bbf61695a0aac7b8f5425614844244fbd57341858a31ae96a1aa97fafc5f84bcc38ba16ab226858ab8ad856645d0b0f3151ee639774112e6394f5dc848d8fd3c8f718e7b87bbd4cf1345d1ba08ab20e42b31151fb41484ceaf4a84b92f42d37090b38aa5b61177210f24195e25d1742d561e70927eabc2d37415c90b45426d8446cf392d042690baa84497341554ce26c9779c8552fb08baccbb425de2562cdeb091135593f177b851916b32fc379099baec20d371af1b928ab4de12f704dd3e959af09a0bd6162bcbf08335cf6ab1ae518d745a130b0bf9990b44d4f1ae778a65fcce4217e77a145584aec3d626424f59590d485064349bc8576c37f9531df4130c4b5ea928f561c4d1542c27cc39b88509baccbb1f9541b4555cbd683097990b44c5998646cab6d254a9a166192b150b1c5e3725216f518e425ee8dcac59943639863d5097f819eae7ba56af85a0c2428aa12975c9370cf1b59844d674111554b0d8e2128ad9c42e42848c38ad5ca0986c757bcc15cc30efb0a6f0b8a833c6c8584867136c708a44d0a4a95c4db0c14d0a4a8af3b857d5ccf0b90aedf6a1061aacbf026b0df6b38b87aace164341de9f598af2cdf60c6fb27d87170af2fcbb08baccadb0e725dc348b0b5083dbec7f9e6147178584999c833cdf6af2162ac1633b8aba799e430b7daec868f729e48a56fb8b92b1bc339eefb2571785acd2af1))))))
(br 122
(br 88
(br 104
(br 70
(k 8 16 0x49c7d93355c5c86c8c32ceb7b9f67f87310a1ea661fe96f709d5fc9e161d6215f70927e0e6850b21c87a9d7b89d93c2c4594707918fb24e3eceb8ba267f13644d231d7173988bb2c8bbae4e9d08bbdd967d9d685a3a0c918f794a121465597c4bb0d2386816e832acc33f9474b1d72725c20f6f5192f2396cac96a969393f2474b0c722d8622d573349dfe28c4dd173312351c9e1617e0e69d9bc2c9f9415649796c4dd71d091bdd861234dbde164dd234b41cc4d907234ec2c4b62e4b53591c25d6d711d9988ec8e4e84863cac93c242052351851c9c73638b74bc4e5af30eb32d0b0831cdf62149d22c7365bfc6584db2d3a25c50cce7355c8cb2bce6224e39b2c91bae1a3cd271e691a5c39855c8d2f599681cd567f136970c73092e39a2c0e6bf7592325c41949389cd564d92765a763b0f)
(k 9 15 0x3cc93bfc84a2afb43c75851986832ee1626aeb216a1918eb1fc1372faee525466b0b5fa1f0d17629c9f25e1e48d0b19622d76ff5f93150445d3f357dbf4216a13ee2a4d52304b9772345df62ed1312e57c5d564961f417e9291235d89779c4c5d9f7071f62ac3edfa83579353f52e1943995e5d05d41bac2e9aec33fc5c246fdacc3e5a9525a11d96aed3226e63bcccb4f88ec344ae628ebfd3607f96a0c4b4fe578fd4b5769910b48d163f50b398c74a4fe9f0e63fd069b7d8419867f0fe27aec3f50b4592342d769f176398f743d0b3fd0611d7fa2c91a167faed969b5f894c2d272dc1e67f5d88ec2d1635d473722a49e5a952163ac2dd770b9b91d2edfe1f67f22c919febb2b88b28c3d4087faec4264ef33ed8e8322a14683252bb48d0f868bb9682dd36af18ea30c7a1aee3b13509f47f9f61370f799312667ba1f2507187c7616247314b420e2685ca43aca32bc8f8590f4d92d1564d96665c3cff1d08ebfd9645df624b0f12959b5c9987b87c76161aeb322c9b28e461ae837993e961ae27cfe411fb4101ef256bace16a13ec21f0b216d7598f743d961070b75afd0a13ea4c74659e67f196fd1419293735e3b0b26c48d1798a5a4ccf794bec859fa9693751c7fc7485b5e6622e8326c85b5dd62461dc9b292718ed0c1ddfe8bbf448e625f5419284d90675194718ec2e1eab1564d88bbdc8ba3b0f6590f7d91d75afce61af0f3ccfb23aeb117475d644d0f799fc1313a907237dbf4124ea2c8fb23b0f212b4c8ce29b4b826c5fb2dfa7517e1072d2eca408318e930f758f317ecb7f8cb21626dff4991c764e9d))
(br 99
(k 9 15 0xb71567889d256325bbdc4cd428e82327da0a0d337faec95a3a5da5a235e220c50c75ee23a8d08d9685ca35e32b7fb0c13b4194eff8c8ad13556c5c96bfc9a8f78cc7542464a5a1ea15983fa5423ca3a5a34464fa4690aa125d862842849596bfd7611a25a29c5d2a731fa23b419aa14429334b47e9bd5a5043395f190ce29cb52a53bfd5713212455270bb89a542045d89d744dd2b8488d2de26979695d0fa46a043e91a96a122ee4f1324eff8c81f57646516a10509f49d389132b49d2547fa8ea59175d8c96e831064587b22d4e8d87bcc998ad234fd8a88d1ef43898811421ee834695a52d3a1074d0c31cc2ea0efea6883a1d452b478c896a349693e4952d4a506fd094c5487bf43f9fb2d4ad6407396a0d1a8c81ce5296ab5fa6f047a0e5a1f5e23dd310479cd072d468255e2ab1ee78a2a83a18575ee96a0c20d1af18c83c4e69530c27c8a274b21a43f97c92a5223c53969cd2a837ed1c9288aa34f128652574f129aaec3ca6cb63213a830e625b6341a7c399251ed0659c3dfa818b892c3c116a14ac54566268484a974818a9fc2571522b2d22b292e895a5a94c55028d276a091543d334b4185154792f2b25a23e5699d768f1979846c3c99ca450e2611c5d15a7346cb450d3187a5b197f8ad4b47b8ad2ee5b130952b65a2872d89bfc20d1a1068d7b81d51e3d9fc3c5068d9682c67317d2a8310642a7dfa091418e72d09da0ce6f756c5e6afb)
(br 89
(k 9 13 0x21e8bc9d3503c67f0b14b44d5678bde6b1d1ee8788bc3d233f92724e99bdc4ca665091723033c9c95bde6a45c8b8ebc6170d22e08344e6b237b8ab43507246f75f90d8787ba2f357d93f3ed0721b0f78bf450855c3cf78c855c3c41a2e26d357dbdc8b21e4d5f6bb22e7d8de78883bc49491778becba7f9687f22c26af1858339170b41e46bb08b8c88326b1778bdc8bc3e1a1eeab20e7ba0cbb1598b855d354191c3dfa950bf285ee41d761fcbb7d8f745d0f122bf1eefb399173dc22f614ac4c127a4aee16bf10b4a5355d842cd5eefb4784792b190fe5d90aa121642d76bf8688b9234886bc8c6f42c3c3992345cfb3f9231f73542bdd56ad00b26f20e3af1858a120ef15183c647072566b91735e3b0b9988488ec1d0b37a2ea10a0c7616f108349616bf9390d44c4665689c742dd27969138c9e317035e82815593f4cc45d2c40c9d7e4a48696f1d78c2c928508ab29a06124c92b2931d45c8dee15650a047ea165ba642de4619d2324a9891da49ce166f1ee8396e2deba429231070b399230379656f1d78a2e1e20e8ba2c32c732327ed962f0f21e95840c662e1fb419191920f2329696a925d0e67891944e5a8194bddf69d)
(br 134
(br 69
(k 8 13 0x2473317e2fca191aec2b24bcae5a4ad1d9989aa8b232463ecb47e937335dbfc8e88323abf3c596f727e7b929476664ccaaafc4197e8d11d7b91d999335da866e2ec4dd862fe9f15083aaa3b339188323a57506f71769a95d8ecce3227e9f13f3dd233e8f71873faca6b2b29e9b89ba0e5dac8832b3370cf233eaec30c2158683ac95d99c75e30b1378584e91b379188cc2c78a33170635f9366594e8bc8d3e25a78a331722a232675085bc551a788b920c9b4bc8e5617e91a1442d0a4ea32f1247338ebac4cdfe2351d08ba0e86ff6588d464b71435bc75d64b5170f14e8eb46adc4b57665bf6470f)
(k 9 16 0xab1177bb2c4e92e4dbac1d6a15794644ceb1fe85d54a34692942465c5d3a8325220ca31eeab23296b2e2e4d52d46425c9b75c8e1227478a6c658834dabc252839b841c564626c8f24e8aa0e3242de2a33e883a8c20d42af0a321542eb11a3aa5d872b11a3dd3385825e670b3ad7e2744ce1675a5c3ae2a4e89abae128d9184a5d6a30eb8aa3494a763213f53bac23ca3275d71778b5c48d562dca714f177589b275970f04bc64f19989748c8ec3e262870f1338788d4b473215ef1313a7b84747335dee8523a9d2be670b5584ac35d1b337f86706746cfe169711aaf1135588335e164dbdd860ab3c53a46abc26e96a32734e8a89cc61d644ce3abf4290b216c323a4eccde2f713642853a151a45c99c75234ec3d960a191c1c2850a284fb0b5d9dc29d29135969274d5e24d633177585083e8832ed653578a640eb28e769fa6f594d5e31785824ea13ec1c4fc9d4cc2c196852753220c41b5ccb8b9194d61253bae469f1e24ad2325b0f89826b5195c2c85b5c45d3385abc5252d91c3c2532d899138bbdd561fc99917968ff8c9e2af1338c9e2f725a20c4cd06af266738ba470f65899a56859ae9711920f2d95abc968cb8c92d6bbdd8623e9393e25daf2d257191ae8c9e30b142545590af1ccc34bcd65a8795105f418e64fd5f357884bdac95cd633170ab1e335338c33f9821aeab26d3a50c56a56530a69d22e5399d2f2375883a8430dd683cb519159545424ce322673578c2c87a3244c95b0c5592e4dcce5aff20e3f89726aa6a0c428ce509f666284f11073f107ac841d06614d8ff2d4c92d4fd0761c8d7695))
(br 139
(br 74
(k 8 13 0x4b9650f2443f891a6af7398911fa6907bcd61644d234d5fa734b915078d0cba7f1594d4bafd25a8aa1e8d57a0c23296c4d2e48d1613ef12347d8a8c652d89a5ce64dc8d454accb418d233fa164b4f746ca427ed653647192322266bca447cde5a0972bec72d78cd506eb0af32887c2c5061efd1223983ecbafd18d5f194186b87320e1eaf46b2c22aaf50857c3e3243c87a4a94c2c959ee998fb20ccb87c653a1d625c73878737bc655a15a87972971066ba1e3ecacc2e2aaf468acc3c4bd1c41a6689bfc48d2e318af06356a569789cd40e657beceba9a6689c665a226970fbb18cba3abc15e8324a969cdf62bd970f23254d3365896d4449469428eb4189bddfaab0ff2aceb3ed2e196af0fb969fa974188591b150fe578fb3fd2f2d959aec3)
(k 9 15 0x1f72d2165ba6af116e7f8fd91878c2ceb3ee6a8d0535e2a13e89aa0c9ea6a8a93596ae4cb468f126696bfceb4ecac7e8bf0faf1858eb5b87eaac75cdc2fc8f20e1675bc4789fa8d9a83f66a8d17ecb7fc7441943918a7758a1bfdf617248dfe8d10a3fcb73991a41a75970f0737b996758f10559e363318f726278a3296c3ce61722f8e70f14339ab2f72bd06fb0af41b2c7d8e64acfb4b4f146506eb2e9373ecf10b92add6ad9a90f4551949c2e5167b95665bf47e88556cd6469f0a73c5fa0b775a44658b74193e1d6832168cb0d42af05bcb4759f7193c50643cf1455428b094a0cd750841c2cd778a8cfa2ac8c8f1859f6bf0fb44c5f958fb878af10b5597d06106eb1d6a36ba841cd7e4b4a0acb1941b2d3a106ab3ecbf1d6a70a7558eb3dcaf6589d1d665abd07470be8988b28c8aabd0642491c552d5c897186464faa3479274b5972b17e5387320df629dd6465970f0a36192743d96465152821ce9b0975b5d1a81))
(k 8 15 0x3dcf125e32fb10fb2c944b9768790f3dd564d494c55f621e7b9d65dd95358cab47f8fb1252ec3cf121e55d061651c879ee2ecf7b2bfe324666b5d026e5d50aec970fb48d2ef749e161762352f2312915e4bc2d4225c859e6af46bee2a48e1e3dc7b87da0cf330d5e4ba047b9d68f1eeab8cd3421f41a190f44c5dc1d369a8479fc8b1427dabc977992349c49d770f1513f9764bc4c32d5e4b8fe44cbb4dd642bcbb25e27357fcb48c878d361609d41abc96a32977988abec83c74f30fa4e8519f5e21373debafb2bb0f0419f6baf12e8a13c48aa4b0f4ac2eb23ac9f9eefba388abec1163c546833e93b0b1427da32f34091543c2ecf13e95a9b1094555a3dc22d43153c69a454f18ec2c5d8fb9f9d626cf17bc66463ac96a12fb1f62ac579eefb0af7dbc5fa1567d97e78bf50a1cc2ac973a8ab42c241cdeefb56c2e6a9f))))))
(br 76
(br 104
(k 9 14 0x10b0fb8ba2685a4485a7c858f11f63b0f1e67587fa352e474858fb4aa7d5e15efd13e3fe3a42dae1fed728c33bacaa8d55b0c11aa314245bfc4a61a8bbdd866590f7d8939278e8474d793a349b91c342ae8649e470f7589b1fc8b035d1733286919e30f4eaac48e0e2764e11b294d52213b274f8f12349d8ea8e16bf1368592926c2fcf19ac2e1a3ed0f3c5fa2471d10f91a3afd29693832c3c93c8e3a204878bf939bc8786f8ec8e820bf290be91c75e30b4eacc949fe42d23216bf24e9b8ff3ad0b91cd61a2167fa2dfa43cff25286850c76263c43ce5a789fe0e1e31d87d0c2865243cff8ec9c13f07919fefd24e9b9379f8f1348f13fcfe6bc2cfa1f655c4c286530743c93a6aff03fd2336a869b0b1f6418ff057cdcd79ac2d56fd4aaec4b5e6216a312ef323a8aa5abb5087bb2d7e23a96bcc96a82cb14254e5a3fe82bb8790f13655c4c4a5ee4755652cf14594b09f273c5470b23a9385f9fe161fc971cc8b878f143deecb0919564e9688b0cb22e3aff87bcd1ab7)
(k 9 14 0x17e56865c3ceb5bc84858b7758972bd86a108ba46b7758af2de16f109d5b891bad0b5f8856186594620ca385afc85b0c32d3a1e29d85ade2e811066b97e13785c357620cd721a6bafd1a1a68f0f34b9e2cb0b734e1e41c65adcd38e885bc61a0915bb2cfb11aa082596f1d78c2e2ebf4ea2c2bc57a274b1e715468af8588abcda6107949154d529859ff4d093d05ff2d083b4e5b21061c1e524a64e30e6a2533707d30d072385c35762167f9233fe82791353c95643d0769c855a951e610b42bdc46a16eb1f64689bcfd0d4d616af2121e33585b4d8622c4a5ef0b10d4d957232162469b2349fc2dee75b0c42e6ad31d6197279188148c78a4ea3859a69d5f883ca48ec2c3692a3c60f2323a91c8475893c1e463c461cdd2385c3449e17355d8d356a7c6989b3c52936885bc469aae3a26c919e30b8685dc3457976368bb1772386c2c36b4d2a23c7d9cca49131cdeeab2268791326a737dabc48e0e7991d879f626a48d35989e483a1e23d7f4128616bb03c82de4e73a0c2d1e43c98a42f7245561225d95e938e70b2925f52b07282a48a14b66a3dd272ecaf2765b9ce431394b4d5a24622e814a5f6fd0737b97eb723a2471d4890224e2ac3cc3ce681a0c2c4ae0e49e1e85839c8440c2c95a4313948a5a4483a27218eb4c948a0bf4b78b80e6cb5bc3e3a257291964194b4ccbe918cb1ee9397d6f1d85bc53ab3))
(br 70
(br 92
(k 9 17 0x2bd022bc2fcceeb50c3469b1c272d3246f38389199c9f3dcff41c95c2cf3a7a2c83a2634d8e34c89a664193eeb86a9c8690744d8e4ac44da6c7408698f73fd566720cf31ee83a7e4219cf734c3fcf78690d858f734e0e8b1fe83b1d42c321612aa18a80fe8357a842a6833ce0e8b22a9f90842a73211517b8d350e42484a196c4c4092a204ff1563bec61a1630ccb2670b122eb9b8cb44c4893eeb9684bb0cf716eeb9182bc8b419154fa0496a567ba443de969689f8aa8456c841269f3887ba0c9f508934ac49bdd23517dc5c85a1221e83a5432d5e4592eff968fb34c9cc3c1f661bfe5b1324f0963899cac9f1ee99a4ea104adee8327d43512464996e508eb13f0b40c247d927a489f3689516f2b49d420b220c934abede220c559cc971972740cb62e1a655abc919fe4e4ce79a2c699f60933979b1c9f25a4acce20e8b9fe36a2d0641d3e4b4659a73d1f665c5c65a26ff8793d1f634e0e116399546d2161f6d79a044584db4e0e30c659f70f7f8c33acfb8bbc643410c334e7229cc3908f70f761c2de245c7bb0d3e1962de17170d39c84cda6f72730b78c343fd07618b71e2ff658ff43de63dc8ac3c50c1da721458458a787bcc1ee7f9b48550895bfde2c312220e89a9c89a0ec3509e2d363c7453d374ae12204958989f2445693f23041cde1224626ab8b8485a627e470979825e6623f3345aac45b2c45bcc1234e4cea14584da052e63b0dfe061b4ea30d1fa848bf93a7c3ae6e13f09a0c5e161429509fc252e9f12d13941bfcf389b1c638a8bf427d02545232d4852e24457a0cada5c5df61069593f1715e45857a0c53b0d8e25aeb1fb6310661cfd3efb1866598e11663bec63b0e2eff1864a91d4ad16116fd4fc2de335)
(br 86
(k 7 11 0xd30d34295ea125434e16435d634c737da7c8e9199a8a113548677197f8b74d40e661a094eff4d8a125a91424a7558538df0720e89907a084d9571343e6652c90c3d4f1d6991345441cf73321e1be0e89d047f9139a8613da9c4ad6e34d2d9ac25e60def312a2ac1855e8326e42ff13744cb226d2a2846f09b50bfe43291331cc8325af38c87ba442be969ca8496a42ff2969fbce2606157922838bcd5f6c7)
(br 80
(k 9 14 0xff4ac9b34c28ca093584a0e5641c41cad16f31a62d729113a1ad64e4cf354189aa2c9f9073fe529aa0de6fb21e28c854244d522a709133b46261e3350679c93944e6aff09cc4d15a19331e3174544d6731333ca5f6ab22e3450d53844e1a7726e9f7b87b891bad4f0d6989ca3b3b3fc899fe909139abcc96a429489f3cc8b99e6afb117107137b87ba0c99a564ce26677faad8e0be3fcce83135859eed74584ed2383a26670677fcac41cff6390768c746893763bcc204958b9a2d751890a2e811e6c711396a42ff1a6958fb63831dff394188ab1de62053f290459b58e51e423c463ce478d1c789be1a2730d485ff1d12b4dd0631c50e2e3ed1363a0e96041b1e56ff0ef0b0d3868675585b2ad8f131567f833c4d8efb9c84dd070b22e4fbede33557b0c2bd5635dd61d6d75191329d0f15e8315e75909699de1a14b9d91d3e9ac84a6c96a12ab212d322643d070d713a09352832b84bcd8e252f713743de67f15612d83a2687a0de6c711d272f7899274b407b2d63c1d097991320cab4dcf185a8da2b7045986f734e1621f23186ff1867d9d62ad169f9090f3dc999470b09145bec5189fb5d16c38b887b4c4ce3aeb1ee93a670b069c2ceb3a869a168b4fcdc69842a7d1d75a9e1a3fc86bac998c328e9f0b22efb11755861c1e522428ea2dff5b08b6186b9398ea2c2fa8e161af0b43c459471d75cdc13e8ec350f75a9da2bf)
(k 7 12 0x4592e0e633bec4e4cf1343d8eab1f63ecff53941252fb6887da7c8ba04242f334c94bed4ec7579291ff1d1d67da7c4594f0d21e7b8a3859417d91d21e81245971710f4090f216a32c8f724e40bac7dc5d07037a45470b94835e870f32c8793949d470b21e85bae3ad15f840a9c32ca70eb32daf4140c5c435965390232ca7488489af17073908cb8bc74e28b31d6e9d))))
(br 142
(br 58
(k 9 15 0xc728c43d3e63aac5990b34d161163c9a7410f74598ef14dae45da2e2fc3387d69aee662ec758bb3ae7e2730b26c4de72ab7b9330f79ace5a6856190f1f475c5c908f19a89b9d6d33de1ac34f93f2b2f715999b4c45cc344dee69aad6626683aec3fd36c3055bde6a1f496b0d364356f133cc44e4a44d076190d3eb4d8e0ce159a1c4c298f6839faec1395dc4c63a0e7eb718ec168a8499a2e22ebf216b94f8d32ac85a1a3acd390afc5590b43469c857e3cc75a16bf26ccb4b8eb42c8f26ccb78adc5f9e20f778c35a6b94582dd429b2ac5bbcc5b92244d825088b5cb4d8e10a92a8421483a1727509bc2acd348a2d663ac31dfe26d1332e1e078d0e1ebf7583fd235f9970f1fe22eb33385aac9998e9386b93c50ce43f93665c9c7387acda29d0a120e89942d363841da64e956b30a11370f2ae2641cff43de60df0769b1e8211926e89b4d76a113a558859eea186acc43de6598a15d9563fd3643c60a8290c4da6c799863aac8797e242f75588698e5f44d42b33ae2ead)
(k 8 15 0xc71a621e9f31c41d0f63b4d4e4351722cc755a144d90b34d5626cf114ed36389b2acd3216f159ae45b9822e4759a6b7788b70b765afc1657eab0eb5bbc434c42eb2bf069d667e42e72b778c34798ab246bfa185f94eab1e63cd96970a1c3d962b6a1c3d1775bc56e17ef714f0f0931bd7223ca75b94b5fc1da721458d32ac65ae443da66590d7591785afd3e14ef32ac41d135b93620e8b10745b057253b4d8e17e6994e910f75597e14387a0e8b69c842dc46432add1653b2e1e1565ba2c9fa4e8b9172f9726f85bc5669d09cb4d8210d759a6a745d3e43cd310743c879a713a09bc5fa1e43cf755c5d663fcf31e6970b74d9762dde70f2262425c55d48683137faac57582a084d94f0fa390744cde5bb4d8ead))
(k 9 17 0x10d216bf34c4e53386aac89a2e85a7a7ea1a3ccf2b92123ccd321669afc7ba16898f718e2ec322e858d389accda216b3216bf266699eec386a843de320f361bfc6592b618b92bcf17dc5c1f661bfe72186c1346562bca714ed1285e71396855bfc35cf7559e23c5f7171ae3c8af3068278c2dfa30cb90c34b8a327ca769b061a951867990742d3e3449f13ebf0eb3dd3e69b0e1a04f8f641d368ca0df68591942de62567993f192564de1b0b61abc6b885a7c85b5d1635d46bf14628e16758c742de6b73e84597e435a67da6c5f90d69a9c86aac3acd3869e6a15c889a167892d7dabc2731396aac51896beda64b5562bc8c9a72d435860fb96abd0d59a848b8919a6a1868f748cd30f2fb7e9411d71730c34e82fb96ae52a44c99a72fb1a62727b7d8f10f34ba9c898f185b4596af0d38387bb2cd30d34fbae1a32cfb8b851c5c6b956418f15f546d185afc63a1a4ac3ae96939e2d78badc41d1315f0b508419a6a7142d1938d33ec79a850a11668bdc69c1c7b8d7282f7559a70b117579a645cd342d197bbece609fa96fd7dc5c4e51652536698d37da5707106959655f5a30b78acd3b29)))))
(br 126
(br 70
(br 154
(br 125
(k 7 13 0x15ac715aaf30c246ad2c53618eb118e7ba36a961856aa55f3116257846d7e53aa42ae2e0eea98db45862a4d12b626910d131d5b0922e5f83392e58e2e46c8b5faa422e8b5f936ef4886531c50e469b41891a2caf3bc44d4f4b9a632cabaa2178a9b0a6e24ca926e95a794d5f1780822a8b94d173f0b1c5ca6af31c4d8735fc6d3e2bcb1037b4d6234e02ef2029f2a49188358b1d5ab9)
(br 133
(k 8 13 0x39b463acb034586a98da2ed70af549a31315a45913474d78b8d727cad8490947441a44d768cdc20d13688d156868bfc68c4d56425724c44fae489b4586202b91729f0ad608a358851c4d6ed14d85caa412eb94f82467e8d9dd52c312751b45972312232d5232c9b588cb5789b08ea633f54b2d8645c53d368b116548cb4fb0d72f10b94f8d72e44cd22cb0ca939fea31fe1dd564048da44ca5cb0d52136f70ab619fc24f37488ab61a8da243454b0c40480b5c91549947f848c5cf76181463a48aa5aeab18635e3630e7e99ae516bf12a2bd5a404ad226404913b88fa6eaf4195b175c8c32e57ed3)
(k 9 15 0xcb344113410731dd5f17548b768aac4257e4d893936bf11668956d78d8d715686848a62a92c636bf6190926f1d6989bc742ad2d48c5d9632cc32ac4d986c71a622448ab55717068b1d5a5583455ac74dc8e26f723a45d72304489234dac449d2247536bf1824897215a7384868a449b22e459e2b98e9aeab8d8b726c304608d156b1cb94dc8c15a41b1cf72365889768c75366b89b2b44b96ed148972ab89849cab489aec111d4d91748ac446c58d018aa67234584fa2c93a5e2eb96589b24489848ab612c123a2fcad489092371d4dac44b91d4d91d45a122268d880a16771d085569022152214e0253de323538972b49da9c19522183494755aab8bae5a6ef0d1848b99c86097317424d15685f9a256c5d2208b5faa4c70e61cc9b4b98ed18e8304ad77c8c54afc17e539a3433be3a26c45a9c8b94e45d52bf17ed148851860c5ce6ef31c918e6d156898922a914939b44b96baae3648c08158982a315af723a184c13455ac791a6c254a931d3231d4e182ad35c31d5a60c744b95eb915a918b84d9ae48a5d1b2622a9238eb1da2ab898f10a9ad93647454972d745afc50c51b5e2e2a4d18ea3eab23e18f0daa91f9c8bf136c712e5493631d5653b463b23051d2c7b98e9b918952a4c70c13b9374b09731e96d155c4c29e868f8d18985594ed1053a44b9b1855d0e3aa95f822d56d10689dd561728b5faa5af1b6191d2fcaf23a61aac9891748845bbe3ab10af8b8853c516b927217e8b2c432bc63a03bb0e36f16b8651dc29c8b8dafd22a90ce41a6217ea92ad2207354c6c195528b8eb4596ff)))
(br 138
(k 8 13 0x42c83b0c2445cb1df649d1377857b2c951965f9f4172d39cc36161f63ed4e65abc32cfb34e9a15a87b4c41d024abed0bacae434cfba38d33ed239cb0e2eb1232698d3878ad2bcb9246c335e16049916fb15ad3a7ae4172812544fd3df6c326e879e2d78b83c58669c1c254ad5798643c9f14f91a6cad5cbed8e27c2c5972724613e56d3df63ecad69ae4d777ca42ae2615e29ef13e8f161b2c2ad2261afe1630ccb0de5bc2c2dd72d38b89b0b1305a707638ab0bf519571b2661fe36458bf48c45a66f15493346d2358b2c26d6226cab2468b5cb4ddf1d)
(br 74
(k 8 12 0x32da30f10f68c2c11b3ad4eaa30cfb6388377c8c8ba1644d0b18e68c8eab391f64360e31d0d7f865bfcc38bcb418e86c8cff618cb3ecb930c5ca630b063a0d8618e8343d732358d34226af14fa3b0c37b5e2e183131ae51cd78991322665b461f310cb87c65fe0ab63c4c25c4db04c756bfc8ba268393ec3918d111b4c48d956ef0c198b1d3621683a36d108d93645d4e0ec761c8c48d1346d6248c98c4d1b638b1236ab68bfeab4121e34cc383887abc8d92383ae48d93983b0df615665bfcd7162c321e3ed8241d62b98b8ad15aff23683ae4d7778ef3dc7d8639ccf19dabc99883a1ec17dae42be0e42cfb41d3ec3039a2ecb879412c51b42d5aff19661b5eeb29)
(k 9 13 0x569fec70ad2a646ef025e468daadfed119632d72579ae32cbf35d86156bf0cb99adc458d384ae48d95624596a97794130c1fe9b569858e1aebf1de18f237faac5193728d6f0b16e7fb2c5590754b0da31d18644c9b6382ad1b58a6dde0ef98a6d0911b7da0ec368884ac61a30c5897e6196e42455b0e46d14361628258bbd0d0cb2ae461572346e62a68c332c59d3f91a36aba0b45fe09185afccb35c5fb0c899864db1c266bf4895a26c659b562156bf2666bb2d52ef11b778ef1df237f85fc6c4b92355bfd8646ca58b193bfd962c4c3196b7152bf1377f90f4fc458e7375baae16d18e83456e244b7588d184889996b76b987170cb54907465a28690d2a42ac26cfac79cb4626346132306117e659f55215b23688bf055ce6468cb4444ccb96c3562ff16e16323226919e2b77798e2b4c1a483296280afc17e911fec3329011feb13eb2d523bc5b98e296b731d57130a95f89ba2d6f0b20e2a499ac5fec31fe0ab9ba72ff87b2da31db29d47f98e0c791b0c65bfda248e1a3446391b68bfc26d8e30d52237312b4ff20ec368c8e822e4ab1726bb2c9197ec309b3fc915f923558b92ac2471b3fd16bf65858a02b969bbc30962c78e887840ae4c33fe7230d09a0c5c44c41d175ca04a91fe61b467209b32da2ff30d09a0c8c32d6231d5a6188111746dde915cca42e51609169ab43c57256965de638b13c50154c76ca85))))
(br 88
(br 74
(k 9 15 0x7fb2cb30a94e8e60e70f578ad5c92345c48cd6264d4af3dcc761bec1a29b91a2e24e4de62d1858bb22e4c5a2cb7f8cb20ec315e899871724e618c72ee2723077a2cd145d961967322d8628261b1cef34576ff8c85dc1cff0ee4353683c2de242d17129579294b58f07107638c726d075c9350f19c9a2536331757cec839478c8f785883bdcc791cc47b89abdca1b1e4631c9ca6aaf8bc4df6830ef344ea4b477d05fe1ef239a90f3c616057b4626ff08b3c61b0b5d9172328589b91cc448eaa9684d9d463a2e69a08f72bc9ba4496ae66b137d88cbfd0b11963a52858b914f96a33478bbed869710b4b9237b820e2efb02acd5364c5a30b578ef42c56bed175c9234645dc6c8cc5c8b92345e32f70bb25cf7aa8752ee830b6192327e4fe47554b47ba2e91d04578f718e7bc8eaa31cf72ec4ba6cafa08f796cd62618e77cc50d3c448c399771386a2f2d21a8b91750de250d2330e332928a988bb12d89b1cef45cd22273f236ef45ceb410a734533918a1c6c3391b3dcaf98833aecab13a09434dc99a371f15a48977139683b94f1b45c2a91b3b9371f78cd5feab0fb2e4c3638b9868b977830eb278c361618689b1c838a2c1d864b6270d0494eb551574189972ef9183c646b93dcfb1f71b09956977131865c85cbc4ee56c2e6a0fb20f4f9693578ae4156912e66b1307728f1928f07418409571948b0e2ed3)
(br 66
(k 9 16 0xd122f1522e4e50991d94838ef5fc74619561768dbfd7e30d097dcd42acee152fb47843922d318687913699357d9dd075992721c54b0c2ac87859f67fcd45590e7fbbc7f9870d5f89726a106519ce47091314e646c312346d7e4bbfda24d4d156935146d113e479de638fb109b2c8da27d10b5f9097d863acda6871238b98e3eda2c315687865976d13bc87a3a9aa2d7effb49443ecbf30d522e45fb0e1a30da2047bde26fb055c4d665cb4c2ae1261972bf9a85c986c743420d86d10c36389712ec36890930e1a7521a3dd07618a94362684d942b440956918991b0e61dd570b3dd861ee345f63dd7e73848b33ecef5ccd64629cd11970f0a7459093b98e77aac22e4648d1b778bb32c5dc8d1b68afdfe1a6ef31c638c33fc84ab55626e31cab7bacc43972ef6989f12261bdcff0cb7f8ab29e36ef5fcd429c6f216871eec35faa63b5509ac2cef5f8b329c5fcd5a62ec970a359b4c7d853b1da67d89840c5cef1f65f8ad056cdcf744d6653b4cbf17efb39cd6122164d636bf07dcfc41bdd56b320ec70754086997f1d20e6b1710b5f92346df6d16185d9869718e18ea73bccb9e865b0cee226c756aac858752ee362a441b0ccb8b8bb7790f20c3a906c3236bb68afdff410ef6591723685cd56609bacccb54a2e196879ac2c698b31358db4ccb43bbe3a1f6475a64b9b441a1f0d14e8ba162cc837dcd5720ce4592f3f26b1712741c345998e24a9aa44838bbec8b88386c1d8646c18e45cd4bf47e2e46ddeab11b2fe8683b0c236c322e6a2831b77b2dfef1)
(k 9 13 0xc7232ef0ff2ae3ad125a1a6659f50d9189cc649ccb44365a8cc8e262a4d18e8346269b10d4d92368aac8b9a2117235f92d22e68c650678b2dfe2a4c73bc15665bfe32d12330da287d9971308332da3091523edde4261a0837b94ccb68a6c425a286c2c0de9b5498e26c8c86f4dccd0977891bbc37883136ab91c2da31d091a6c84b2dde26cbf32e1a0e6ab2325597ecb68bfeaa751598689b09b3ad05521570b10e4dc8c2ae17416893f3450d0cb5797289c5e5a04889141d96271718e8b9de549a31d8c832ca98ebbde3250d3779a21df290d189d94346ab1d8a9312ec419367f1b4598ab34d8e551377b89ba26f7558f745c3995713699137d8fb23a34cab898f729693c8e375577a466a1a28334c688d11070daa869a17370c74bc4c4790696bee6b091665d8b3346160c72ec84a5da32309784cd5f6870d30ab89cd56686855c2c89beda226ad314607d8c9fda64bc8dde9b07f1cda23452e51891a269731cef5d90d09aa6626c70e64d91e4e92ed155bfceaad)))
(br 76
(br 86
(k 8 13 0x246d10d18da16346462a491b1c3ee3648e26d1a2aca6511726cd7599de3fd8e35c9b549131770b1363fe8b23689d418f13919fe2cc4d8ab7fb1e629508a63a2a4aca42ecd3778650bb6b85ba466548afc3dd22ab136579230e6b748b4d662ccbb1364c5feab0919d4b780b4d8e18e1ae6f598835dc3c8d839976b785839aedae2ec99a6e730efaac8dfeab68c7431c48bbd761de6b91b35deeb30d7599debb5f90b236ef077c8d8e9b0476963994b1ce26f759a440a19ce460e64589d058e1ec39a471d42da2ff0735992e02ac4d0b39b4576d7558c70737b8915d94326d8f1317663c245d855398d112a89a6eb33298eaf7d8c7226778b331e62610c78b8b391c043dd664c489a470163a6c1dc558f798984bb0b7229cd66910b385abda735)
(k 9 15 0x17663a6cc30505ef1d6188da7b416b81ae80cd4a0c74caf74daac35ca761885a44d71de4fe164dc4dbbc9a8ded78dc7566f11565c5358d88b35c4fcef32c6c6b93f7b9deab06b996173598893c2c8dc7446cab8ec8e0203de6ad732c6c06f20c6d0b6baae8223b1b3ec4de3a30e6b0b78842d1b9888b3dc53c6e8222d1b78cd5febf091a9d861af1b3fd7e27d0f216d75992317f1b5d8c31872342e4a18630d66f118e236c344d6644d76fb0f185936236fb42d8626e8dc2dae29d1b42cbb7fafe6ad118e4c4af30cca1bc578bb858bb7f9af35788ff35c5798642dae3b83ab1d3731558fb22610f9193143e27417faac57839a2ec722691bfc4fc2c42d1646d0b39b5d56c31357f8af7d90630c1cc559ab5c85a9a0cf1308b6bc6e6aff55aeda29515614eab34d6e21ad727c8eb44504779a31d7f8853c50d2a4d16baac7f87fb45ae27cd151c2cfb1ded35f8f73ec408e30f0ea3ed09328a497116e69d24ca68c76964944955585afe4e1a31d78a446987dc95e2af1561cc852523463aab25237afc948779be3af18d94146cf70ca49432c75a30f159505ee282a921516bf85b5d669d))
(k 9 16 0x136505ae1256b99689d0586ab0bb4d92261becd31866b9fef11363fc5d9af0b558912ec3cc05f612f0b69ae41f6af1f642d06bb18e42d5e6b833a6f0b5daada242d2334c3ed86216f1186fb578fb2168325d762ec3ee2ec315e5dc2d56d1488bb32cc342c2be2e25cbb61aac30d1785b4c19485a6e02fb5ca545da1e42d0f3ed5e1970f7f8911f669a7cbb618796b8ab0f748976fb1225db4c1f69b59c3c7908bcdd56699632edf615659c5e1e13e61c8c8ba8ed30be9dbec59a2e7dc3cf230d071864fc5d0f1f63ee1ec196a55722dc106a748acc63a4a3dc69c1d0b28afb4aabc29c9555a1610b1765bfc45e1ea0822e8325e4acb8c80b2954b71b92acde2d74eca427c78c953a568699e29b274a0aba53946424975d8ff559152028569ab58e2ac55647011a64d956f102135532a4abf48885495e29d1095d8bb5b8559a6850ab34c8b45a09232469db4e02ad7784da163bcff1fe4dc3d76830655da5c25cca8a9232ab37041cdeab0b176ef48aada2187551869107730c9b9894444937412aa30d2224a61cc4a213661c6cab3fe82bf0559361af1751c6c8b1fec35fbc432d6e27cab1470b34c46522cb5f8913c4ab0bf489e2b7778c16387108b996e20e6bf34d169159826e4abf196f15483fd96bf065a470f13626ce71b5f98eab0abac84da2e4648c46d7e918384cd2785afc398aaaa6b30f6bacda29d05dafd520debb77885a366b9366f59889a5cab34d8e26cd7049accc78daacd32a477825e26ef4d84faadaf353084fe16b31fec7152639674f1533398842cef84aac2ccef9a8c73e90731d36d3809171561f5a6c7608bb063a0d370f077a47091fec15da5c2ec5da3c9708dbbd26737f891b1d3611349aedaeab68ab4eb1d))))
(br 86
(br 138
(br 88
(k 9 15 0x1192329a94f2310653b4c4b88f26c4da5d562474d50b4489a2e28c6baac4b8a71f5461f5a69b07f22ea38d829c5ca71f5a6eb918bb1178daac518ab2de3a9abac4ad1b5d9d6bf464a691b1d64de57478e88d2e49b9a86555622d38485db5c5c85f849aeab3ac2456626f095d9334ddd6bf0eb28e9e3ac305369728e6668c8c25c3eaedae46dd615632cd6131985bbc87868c3c1aed142437c6cfe63a8435e6684afd661098691b68a854617eef1425fc245097e9911d96a121295bc4cd750b4576039a648d6395986c24b906f869de445669b69c1c5c897172d34a9664252315d88a1225d72d37792346444d3253c3c4b94ed311a4ad135ba3211b49919a70963bcc5392946d2a2cc36b1c95a1688bbc3be22d118e31d4e77a6f35849232b296cd49a8d394bbc4a4fe48c43cd57648d2ed10ef34e5227eef13f43d0e461669105dd0e46879ab1e2634cbb29e9745c4ba7c4b88f1fc975d89b08d9aa5da6ef10646847aedde4b48d2ee6a69b1d7226a69a7c41b44ef13e25da246ddf231615c8aa8d91b7785ca5c9f69c5dd6fb)
(br 136
(k 8 12 0x16e91bac2dddf0b16e4ad8e2e4c791bcc2e446e5aeb03acb6560738ea4e3709778424d79bbbe16ab176859d646c8dc9cb9237092124cbaddebf13731c68aee0e14ec779c3c4991e7588494e9f3c8a927cfa2ccc7212758a5a6f092fbbcd218eb93ad1718e26f2d5549aa6e7977c24ea03ac1d8e9b1666394e27e02af13eeb075849d6ef4cb4c398ca1958e132c7848ef31d722ac77ae5d626e638c74dd9445e6e5d172eb878639742cca6b1d3631da6690af20e734dd670b1362be16698732acc74c89b98eaf2ea7e76106c70859a737598bb6889b63885aec96b1ddf091de55a36eb1a6499361e52a24c5142d5207369a3c28a6d8e144794fae4eafb)
(k 9 13 0xf2b975c046b9d65cc2c5c8b953bcc3acf34f92d6390113727e167987326da6c177c243bdd62549f2a49109f989457215e6115e84a844253b44ee29163bec425a618ed37d8fb758484d1558793bd0986bae463ad090ab4354359213231deb78584a93f0122675a12ef18e758bb11ac713f093ae46fb0c780884b1e463acaf31c7798f09698404e62362657b1df6f32461a2eb9b9377d87dcc454a451a26caf50c2e6a990a142cd38986397657cdcbf12b5b97644d370f07b639211dea14db4e0e48c57b4c4860e31e270f7985392aaf0a1689de42cef34d6648443da32d0faa163c4df626629ec15cb4c559a7131232adaf0b063c650f4d87d45c6f31cbf5182858eaf2e5a70712b6093e35d13778d343d8ef3172183137784b89b24d5e48d72c14a8ac8912866aaf182b91474de6a4d52390c4d8efb46ca468846d565f2dc46932a10eb46d56d11225b8d117675ade6e28d33264d191c2dde256c748c84b4c598a763c3de61e689b1c68c6c59857a6577371662dd8e12931d76b768c3c46d465d89959afc5b92631d17424ea25ea90a15bb1d1a136c716f3116663937214cb4e0e1671b16ec709959afc0e699598a1264b763b4c256b76391b31e4614e4caa483857a6656c769bcc53932039cdda69954bac286361261a4c636c25d62645d98ef31099bbaca4c6e5a18f2b46c498ea46cab46ae4132c795a369b132eb698d346c3ca6c63aac1e556a791bbe031d)))
(br 142
(br 66
(k 9 14 0x2ac84a2e53b4c28d238584ae1253bada6bf24e425ee4449140616216f7559172170987880c25a6b307b9fe9b8782468da9d36ff55837c1c4451399a2ef769b1c45d232c63ae7e3fe3684d055622f65121a2c8c7fa223ad1b808b1c8e434107fbad4e4449184d557e4250128a4dd4584c4413f01426774169bbc698d759855bfd8e55d271733f34c5f9a635d571b778c72622acbf908f250bdc54850a429b63bfc5f85fbfe821ae6f3fd42ef9983fcf79a86f859deab051bfe3635e16bf43cd38b8d327c3c87926a80a3da6282ef40556b30aab4dde4f86baad6634c9f2ccf2613044f9de2ad66a1849d48b8eb1e6c70f75face4e48cbf3fc558ab2fd66f79a85f94255a7c8b85f9433784ace1611b42cc6a32cc7fa12bb3ac3ae121ff1b1178589f8d9d709a0aac59859c2576434ff27c6375afc998eb2ad4f23778c72129f1094b94e639663ad3e6d09f77a162135544def350eb328a70ef75c26aa2467d50c35a6b10848a199bfd56305d63ac3de6b0929c609bda61fe859d620275a9da6bf5490b2aceb049936611a612c14f8918a769a44918eb6991b425233fd56b106f23709698919267fc6d562470d3fc2466a1cdff0975afdde0de34e2ef709b9186f69c1c122a937bcc29d3608e8345ca755bfd8e8d)
(br 58
(br 104
(k 8 13 0x4ba36932cc2a8ffa2909126ff6baec49909434ff5dbac073a2bce4e1fe99a12f34b88f21693bcd0729a515e6ff1de3bcf39a9073ce8b095d8bb3cca28bb25e6b091264dcef4b89ba569faed06ff75c643989b638c1758ff2129328a0ce36bfd260aaff41a857604dd5c4fd094dadd76ff212eb13fa293a4844193626e7e4e983457f92b4de12f34bc8c8ca3e5144792f359b8eb2ec3992e25c935dc25de0fe39c6c4e982eb2723988311a7391b1c26d373bc9d9185bc86269706bc2cb73bd324b884b5cef4993347aedfeab09bbcd6e23441a269712e3f8f29b7f8a111355a3407f89cfdfe9b2a8eb1aeab2cc9b4e8b335d071ae8397c21d6737176838ff26c6393a737993775a0eab0f)
(br 139
(k 6 9 0x1ae31d1b7fa8c7f896c6ddeab2cc63972d31522c5deeb0d37788d98eab7f8d35c877a8dae14177a5cab34c4dd464b93eb1305d735)
(br 132
(k 8 13 0x970eb50aec869825c84bc2d1934e8a34c1cc975594669c2c5cbcceb9aa7c8387307ba026191a6d5621e14290986469b05255b4dc8d43075d84d676832ec93977071069387d4bcade60e6f7242a4a6a95bcc4dc1da6c70c708d9fdaf4b1366ba6b272ed4213526f0b39bdd5610d31d366113a63c9c8690b909ccbb878991ee85a3c91a66958f247a0e41e029b69acc49d6231c79967275091b31c75a3673558b111e5191b49aac4d4aa10649cdc3ae4341a293525699c865aa15d92d163454853326a99946558635dc2c5165e958b70c6b19b87fc84a12c666eb063cacbb96a32f34b8c71378d8b99598f551e44d8a331cb9aac9c46d662233b639cc26d2b63a5c5c93b4ce1a46ce62e4739a9112c4a1a2aeda6ef)
(k 9 14 0xeb3cd071a6758d335cbb2e5e628cbb136d3838eb2e4499134daec5dafdfea90e603fc6cd34d9ae34c93a1669c6ce66f838bb13b0f79acc40489c3de621e91a6c444aa8fb234db4e0e48d0f25ca314641bcc83a268faec8fa564d626ab7fb1c379073fe4e5d4238e66f8d88dc2c63bfc35cc22ecd3238d346ce66f9087fc9c972ec404ff969cc42eae236735d91b9391b42e726f9a863976a134c519765f92e69aa449d1b236739a834e0f5b1764bc2e422ec5dcb4519373f17f1b34d526fa2bbc519e617eff5d90769907599073fd8e44c5dc2cd318e698ff5dcb52707f977211a6a9a2c6dde1a6c714625ca969cfc508bb5f94969c6c445532d17625c86aedde4f8519073fd76a1226d3638f334c509a7132ed53453e89f12eef2a43dc39bfd56c72cc41c4dbfd8e17f211ff2d77aec858c73bd2183848d354db1e02d34cd3c26d2e146bf26d5226c99598ab226d3222222d389a6d8e4dc69ae4c7798759564da5c508bb5f89b095a4d42bb6baa45188fa0d7620c1cd6f135588faec30aac87957134db1dfe272d346434ceb1a6bb8c82ed3675c65421265b830a6e461a6bb37d56430d1ae2ed7e26ca325e4616e61272a293aa11764bac6330b14628a6106135e5b21136b14b85dc84b15f89b18ea33acbb176d750bfddf33))))
(br 154
(k 9 15 0x910b348afc31ca748b4c26eb35789b638ff31c639b5762cc7f12239b1c1cddebb558435d67f2a47f9debb5f8ab08348b1c7369a640ab7fa26c73090b3fd52688d32e47b884bacd33dddeab14654bfc559ee213197991369b1eba0ef5598f0915701060bcc9b122ab63bfe5a8d0ef18e6f4881bc69c25de9b1093454687166465de3fd0b8b869acc5f93b69bbe1291588518e634c559a6b14b9170e709488c2ef0d3848ab34c8bc4dee26c30aadfe3fd0979b1c3fd0b1217bc4e6634ceb8baa485848aadfe31de61cdd6d1468bb18e5d8ef0ef31cd15bbcceb4bcb45b96626d8e5d85d9d6b74bc8c1aef7599d63bd76bf05dbfda23dd6620c7326c20d2239bbc48d13399214dbfd8eab2164ec39ade0226c735990940444ce64dbdd8e2ac639769b0bb9d9cdded34c9943bca95f863a45a6344c71768918e915587b9fe7f21c3f98e424f75997e276ef1eec769a456214b4db1c57acc7f9debb16611339bdca58aba865bc8ce6ff6381ce26c725aef5daac2ed661febb3ad52bf15242c4d8e6f759839bcc39936f763b4d322129cb043990b4342c546ff9c875afe4eef041a963bd3739c25d62dde62ac4dd82eb7fb44435a634c53bad7ea9039b4e12136ab34c2ae2f137b81ec73b7c25e60d63dbcc89a469b0e689a96ab7fb1d1a55)
(br 162
(k 8 14 0x91404a1053a26ff559112dca169b1c34d2250bbc3bca7073778ef5f9a709348af0e6d324e59889bfd5616e7369b1d3321176638699e453c64d2284142ff91b1d330d17e1febb3ac83a02d34caa43bc246995dc1c5dbfd420d2ef091348b74cbfd56d11234d8f725d5675976425a642412f413e8d31cc9712290aee12690759a64faea4e4252e177331d65d9a70986ac5de2643bd62a320e285febb12ef312344d3624689c64242834cadc485329b7f90977aac446661227325e1220f214cb4d8e4cc49c89adc9ba470b34dee2ecaf2fcd383a64588f769888cde162ec4dee2912c5df095983ad7e16f072761cd6f0169a65520b74bbcc5d889accbb50c1c2dd2e7585bc8c41963195d875c64918771a666b755bfc5d8ff558b74b8a32ecab2123fdd69758bbda265)
(k 9 12 0x3fc57c1c5d95f0b1e685c9c3cd8e54c3c54854a34a177c6c638c77990b77826cbbad92155b1dfe31c859feef1ff0d58851aa4559a6c718ef318eff10b4891b142ff4345492f0b468ff1764bc2d0d58bbcdf330bb34d62244464d33692734e1ab15989b1569134c8c9a6b1095c1da641e461572b7fa358e24e13b3b3992f1113bb8a442369d868bf34c9736ac450971488c28d77c24859d634c69a1ef3548bf1af0f0d297b4c2be1ef359869c2459c3d130b759976107234d8af26da707041add76226b7558a492141c8c43c4d36ff63873246868e654bac75a5c25b234d966236ff42556c707b509563fd7ebb0a18387384b4dde9910f838ff2cc2edfe79b5c2168da468d518a15dc1cbe11e5990b6bbcc1fcb755976ff0a15d8a159c1e6e1378489787bcc18e5f1565dade562aebb1565dade6eff23216e7379a16265770741820d8e4bbcc8da16a312eeb23646dfe1ce16ab0ab85a12465377faedded1)))))
(k 9 16 0x34d5e6b9d7170eb7fb448b9fe34c91bad2d45e02b90d33ae02247131ded30c242bad822269bbada30913743d76284aaafd0f45dd60a1a2cde160953bd0b93acc4260e7f94585aec344a1a292aeb918a11d6bf07a368bb2a875a165593a37230bb779ff2d0a148e1617675a1701345ff4512380c266a99133345fe13655ccc4cebe68c3c9389b2ae5aef1376390f4d917559a2f78983fd463b92b3334616226c12bc53c859571760ae5a612763c8d0f42c7faac5792317f0b93acc579ae4a90b7f9debb4cca412b595164629d176984ab4d726b8266ab2ce16d715610b2945da6b90b75989543d3612a9b558b9698b32acd385a2f137b9371336bc6426b3345d72d31a66b8ab35e3628c1f68a4aa6e4f23778953444d50689c5c9ba3212ed328c834662e5144d83ea750651c9c9aa66a2a5ca48a7a2a1646ef758559a64b51975cd420d66166852aa9b6986994546506752157651442cd44b90a9aa7dd723848973dc3a9a24ac3d0b28c8787f254c79684b5093aa5c99a12859193385aac9ba468c823e2e4b54e971174b8ef42aad2a4dca72469aa328368bac4fd0f2264acb53231cef16f2d9984787d0fb3741a273f68841cd4c784aedfeb124e7f83e8a7a2ac5d60eab10a71852a5b895588ea91a6c7f9debb2330b0b15b8692c52a4cc991f4ea0ea8fa17454ce322c4b71d646eb4b896a36ef3dc46dde254857bae4266361dcb3265eed726612e63cb4d24b56285bfc10aa7265de16e2c52a3aa5c77aee5a1a468d1632eb558bb0b342deed71335dbfc48dde0ee77a0d234c84b5df430ef42c8d4e2a666eb5f85c8fb451d65cbdc5c8ef75c5c0f22c50ab97786927cb175a9da711)))
(br 134
(br 74
(br 88
(k 9 15 0x1292aca8a6a1571332c29bac99a269b948c33acab88cb42767587d89a6e530f095cb62e1063b9372d1943b9365ae56b994a6ad30d393842e8a836187d42c65c5d351871175c646b94f758a7ae455b5c2accaeb11a35d2e9b918a7976b92aa32bacac9d691a6da61f49993e45d359c976eb8cbbc7ba4609f399f6163dc2ecd3a7a2f0b57888bdc34cbba7936ef2564d62e136599a72b27c34eb291a222eaee9f0b5c91b3bc77967170ef559361fd0f65977236b8a2c7c41c9c8c93626d73350bb35e8a28a9b53ca7ac94f2e66b23075298d24ae2a4b519b2847cae6b1717632a322ecd74d9515553595c45d6f11279193378845c91a2d424cd1778ae42672345de2d75989993348d72a11ae15e6b9f478a5ab999a0d7613385a2eaf08588b91aee9e8bae5a62167322c93a8abb11b49e468d15e42d161455666f0b07145c8d76a1093d66164a485d66722474511657d665629a556b30b0b28ba32d15593bc8d76d361c1c65895a5c83a2d8624ec3253335d84a4a6eb4cd2b5592b2ec50d1433a0e6b9773318641d772791889a46bb0eb4ad8697061cad56a9196758cb3acfa30c8b25d728d12e2bc97275569b96841c2c20d16cb11741bac3a88b2724ae8aaabad06c31271064bbad86bb8c8690a989923659dc1965dcb6b21968d94cac75a564b68632e4629e2699a6c20dd665c661eff)
(k 9 14 0xaf859d67fa8422d862ad520c383a8577231ae759ff0f0af1fec3419ae788c3608539013c62eaf202c3ac87fabc2bc2aaedfe7bb0ca2b0502202ab0ff57896a4e5dbfcf761a8422f0b579ae246bb75bc5323fcc121648dd669a2e25c9b0eeeb216d361c04a79d64ce16216759dc07957915d72b8bbc48b9234b5fe0eb96b0cd380a05733521e8c89b35d6608cbaca7bfcfabb0bb2a883aecfaaf05512d49caa69c1d76c3508c343c53b4c0ff5dc652e7d60896aac4dc3c1ee9b9da1e43e2e61b4c7789f2ee9e2670b3dcd3958b330cd32ee0ea15c8af25649e1e186ff41d7655186187075d9f5320ff65abc0decb41d5e4fb0c6b9230de8335cfa20e834b465a1675c650f57b044ada6878c342ceb0ef6993f4f21e43cd37bcac22da707508c332c4195e4fa1eeb1a64f9af4f1a67fcac69c1c87a6d82b946ca42bcbb30c2eceb30c1bc80bacc34d9a48196ae52e1d64adfe6915e48d2d6b9173a87bc4c77a46d73ac12d8dbbcf76bcbc6ba470b4c9234647bcb480a6586a90f746e9e42cef3c845bbe461ff2b12e9b96ae55609985abc91a5ed7176eb0aba789f42e568389f2a4ab1169b3a82ce9eef42c379169b34ae5e311))
(br 142
(br 146
(k 8 12 0x11106997f111a6b17b869a6c34afcb177d5469849eaaeb5f885afc4ed7ed37b9a219659c3c42d66bf12b227114db4c26d7e13346d2737a469b69bbd62651391a6931a6b726e879a7597b875adc9b136bf7781d66f0b2dcd310e48d36ef58a843dcef659a68d9d6918cb48ca9a4648e7e99bad6e3ad231334fdd6b74c826d97331276589b91bbc5b8d350d3313f275fbae2224c14cef2dd623bc931eeb734b2c5bb4e72f1)
(k 9 15 0x1a65fa326917e990cb3ae322de46284a95f9a60b32fd17113485fc447fb4468c8d321a650cdd230c709b3acdeef99897848ff1feeb68c65622fcb316e59bc45f8699cc975b8aeafc978886bacc858cb87a66b778a2c3bd565fc243ac8b425421d665afda28d0b3918b38797e2acbf88855bfda23ac77a1610651afdd66f78a64638f73acef8c9231d6bf1670f3c53246cb30837592765bfda22372720e8d9d7473fc93c8e12b1aa994a39fe2ac99236462e4b38781d6ef919267fa657e34c4cafe222acd311627c8b38a35821d7174244d8bf75d1c3ad1387bfc3be6684c8d422cc91bbcd317222dd66b9a61d6bf32e1e426468d10945ceb1f4a7a668492e6e22cb334e1e22d3342646a121e222f743ceb21eff45845bfe663ad271feef84d5562264699661671b16723778bf116b92ce174f13258a223ac4ca4eab330d335cebacc5de2850bf34eaa2ccbf4c92304bbbd36558b926da63fc859d64dbbd7f55998b72ac49e1eb3848ab1debf0f234c328f2bf17e59c668b3388824f0f84d5446d2745eb29c875c8e128d109a280beef37ccc99c26ab195884d8b72fdd60c689ce4fb331967583dc9d67090972e4ebb2c5d421370b08b5c8b92fcb77b9ded30ee778bf11e4dadd1617eeb0ef5fa4c6597e58877bacde22d36b7aaccc6b96e5f973177882accb7f8a2c8d0f213550ffaaa8b1975ac4858558e7371e283758acbac93bfd96bf2cda275))
(k 9 15 0x1fe2cdaf0b1fe166d7858aac2dd6bf0ff658ff75c3c599217790b7f92784846b2ca7344909a2bf75c8c48dae2472575bc4848d7a2887a84f15541068b5c9ae8d42a4a13268a13550eb84d1525155a79a20ca4dd42f792c2c3ad2b49e6e197278795521232ceb26da345918eb212cb44e5aff12d92c5cea23249eab0b21e939d684875c668b231275092378c969a1e24b59669ae48cc2496c4c87a5a8c83f9deb378b5c789338ca5a3c50aeb1a677a262ce123bc59936ac8cb5cbc5ae136418ca972144b94542bbc4193622d72f175c8c879371070f958eb28b2b8c8cb1964b9527596875a5ca908b4d89b5485ba6d2e750d75599620dd68591bfecab10d14c96219659c3c4c96645b5cd20837f85ca0dd68d2264cdfe75d948992b5c89f75b4c9991a2e5333aecb230bf7f8b175817e6f99ac573551723462622ed37581a28d4dc4c5897eeb2ca589173451acb7fc3d0a06bac4ca1d70f50bde4b2905fbfceb2e50a0d2eb928eb0f1579663c5727b075a66aa579665cc2c3c50a3c64a0d342d137bc96aab1418b91566992d5f8bf7883c92578afd0aeb4f85fb4485c94698d377c4c42d2e26d562670b5fbfc34eaa8ca5a3bc9b32de21e2cb26d6e25a495e34724b2b0ef4c8991a64a68d557eeb0a949ceb96aaa555a64cccb34c51c4fd364a17f47b2aaaeb78ae4eb11)))
(k 0 0 0x0)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [103] [] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
