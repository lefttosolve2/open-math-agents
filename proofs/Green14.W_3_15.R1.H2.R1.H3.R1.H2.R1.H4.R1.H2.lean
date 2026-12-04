import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H4.R1.H2`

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

def rootR116 : Nat := 0x2101000000000000000000000000000
def rootB116 : Nat := 0x20000000000000000000000000fe080000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 108 ∨ x.val = 116 ∨ x.val ∈ ([121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 < x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 99
(br 106
(br 89
(br 102
(k 9 15 0x24f0924f07256a7aac90c3c98a024c66afb22e4b64e9abc484a0e0817aa26838a0a061280c9df60fb40c5d07789fc28e49c9419642ed879f6ef080bbc809fdf649de243cf124e3f9defb43956ad1278392784849e42711daef8781e64f011c40e3473792528309404fe77a05f6405211c5569d10e4090f4992f2268abec53cdf039a8fb0be5786b46cb892afb37a049ba1e7da1c24b1b37a4e4e24f1320e8b22681c944586b22d021bd234d5571725a44e6a4d5154391549d02fb3f9134048b20644c942264a22632a9e818abeddea118606f81c943f90f1711b37b0d4207f9087f92c0d560892b6b71d087a1a6e2ae6317141ac8a9d66b61566126290889a09be8e605394c52129f4149c94b08a1cb6421131d49682ed8786f2041bc7f8b94787cc41ea8723c7f8b898a834787c9427f4798902968832b68121c7f50c55f6a9)
(k 9 16 0x127464878ed8cc841be4e1be32811f61fd56ad26240b147da269384b906810ff4709587bb632b110f2ad5a157214e81f727379061fd2e9d4091712e96a1f190814bc9d6249cab23257cfb939192ea05425f21e7d83c5428b053e830f549426f14f87a64778ef0baa9b08a92c42b8fea11522558af1a79358cbee5a3c50f13f7889fbc65a263474ee2a0fea14066afb56844cdc93bc453cc59f91997a4f051763b4ad2863212eed22cad12699126a1778816289da4c9694fb1d6c53eb71b2ed530f8e837a8496aac8cc0c458c52a67e93c14548a98b8a90fe629533f8d85492a50d3c549135d8a13fcfe4efb056a5b4749d42126a13189fc746d23717176fb12e41bb5522a58b0f7a897156cb097829f649e1e991968e92a44b147690144ab612871098b876d2e0e13940a749508992d7aa068e274474f59ca054e276ed49aa43d5090ad4c92a61a3926798788106f938e207137c9d029d06d254de99151504dea98284aaa48784ac1e5a43e3a99132ad7881fcde51e1e8713a10f65cb453974495521be4e9d2a89d23293975ea5bd5b1fc46ccb538de9d11622d4e5d8ea0542af25a11e57bc447bec97938ab3ec8ba0281bc66a49c49eb27acb44653549caa46c57c9eb27a893d641e92ef59697480a4e205358cc75424554d06f29e959760a2553f22e204f59f9fdf62047d9be0f2d20e0a721cbaa182c74839157dbb552c3))
(br 131
(br 93
(k 7 10 0x22c93a328f0ff568c3548ff132cd30cb6f123220b274652a1da7b0fb3f91e99569e48ca4e49c4264e465fe955890912d465fe61af54e25a9197d190632e891768a4a43514b490a930991c9c7da5a8cbfd5a97)
(br 83
(k 8 14 0x43d232f4a10ff8c92d77a0c4692e44cff4188d2324752d548f546a858612637c3c4991a488e70921e90bd4408dec36988d25c7a90f3be261432d7fa0c485ead3a5854c3c4f9df190a5c65fe7a82e92676c3d223b5868d12620586a19d9ac96897a195120c9799a4611b093d61e25a90d4482a1ef509d419273d53146abe962a47f8af77c643fc2be96ef8ca1e91a36767b1095885690a2148cc547fbc4fa3fcef15e6327cdab11e21fef18caf50614b8c9deff4b8f523a8a9f44b4ba2325d40abd424c42465a53d2f8ac4d0925a89a1e90bd4849230fa34d2e420911a62f2d4652178bfd1a8b1192771549d238493b06f3da93270e7177a91749c8bc65fe45c69a12a4c9d86fb)
(k 9 15 0x8324e9318aff12146b349395b0e2ff8cb0c82a428e8839692d45cfb3b5ea23445ced3588f3d88f7dcb49f91396c54419431d4888f2664551d769f6836688ca42950accb5f623496934d69f61aa43eca93bc1ce124b5ff1941822e3222e5aff3d493a33094b8a68269ce5b096987abec458ed39a5c849ea46626834788b1199ea5a8ebfc94a3a9687d93bd542b102f9746f3587d8b6359bd1e17c7d89576890b35fe3b8ac9db2712d66bfcd69729e9392d3ec8ea4ed33c6b22a5193edda8f3d89f096768849cd3f770ba768cd1f5234fcec37c4c0f7217792d5494b8c8a9297194fbfd0634c9720246497b4cc225ed358890c6428b4b90bbdfe314d37a9cc266236df413096234ced7a850ac48d89846c25213ed19232f17f9f44b46b3dda634ca130a2a25aff78878a2a5946a445252150929485e248490a85decd45ab43d91624ceda585b1274b2661bd2622a9145b144988b96a329582822677ced1a8f0ef9da54ad8a0922ed569ec254f22551a1e48ca434b18b5d3088d8aa2e1e122569174ed59479ec2765b1bc8aa3290d2cfe4b50f485ee8b08b4a89947a4de22424cc90bdc409fe863fc8143dde1fe7f4ce328b508c31bc3fa2c27c6f3b51a7793323aed54c3c4cd5305040a849524e8645d52f12664ceb612d8bbfceda5854bb677194181beb223d272b2b2498ad2668fad9eda6af)))
(br 138
(k 9 17 0x3e91af109395b4d32af12d425f621257a063243c89beddeb12264b498a35f63c489cb41765a76bed221263dc3d5e2270f0995865afb66aa44d5274c834ccb090714c91acd55803bd1e428d87a0a49d3578843cda771c451cee479949da1e7d69a655e2329387d57bc477a0c2bce28c9deab09327e120879dcda3ea655ed35887dcfc19eba9fa2e1c5f72d11e4cd221b5324c51aaf11728e236673f11aaf8793f29e1c67eab11a8f7db3552cb03ed86d3229090cb69abce22bcd39091b21e2ecb48d1177db0c32c7b8791aaf5486d29a910da1b5a6af0ef8c909699f562a704b523277d8f101f67e6f48bed461f48d0899b65a8490646a454e2344251a87559133ec44cda915493932c95c1432c93204faf11311966d87aa40f645a9ccba7845a062624422ccb989b489a061e1c49184a355ec513f468ab19643dde878e8558fb549548d0a9a7c749a8fb778ab235529110224e7f3be92ae9f62608354cac54c4c4fc9f23552fb1a68d9f6a761844ccb3beb32d11e4d6261bd9677c7410fac8a740cf4aa21d2249c20487a78a79ec3e3a5d27a1029ac64a7a2677b69228d08ca2d4e2562dc9d198990f465de09faca8e37c3d967d57855c8c4fd9611acb579570f0ef24e61cfd2e4795b27ea794d0e3f89faa53555bed9aa1058c242bde269c06560ed2427b87abc469a696a33095384853d87c740ed909ee1eaf21ecd77887048cb48d9fc249a8a941a0224e9682ea866a8777b35f62650913f4787d45bec45c8422de222e1e4ec94a63471de0ae3fa867f357da1e26ad)
(br 145
(k 9 15 0x29d7b050629dea329d7a56d148c98a77c74939f6315463eccb5d8d309f69b2d6220c7dd347d89741a27455685263a32cfba6c9c26a5c49d2ebb538bb1564faf4899f6b10255f74f518bd23556c508d0beab899f6ad12a4c8ee4bcb125e958c9350ab3faf5122ae9e133492022d331504c3350d2185332156a9ce7091ee285260e2b11094698aad2a5061eea32ec5088d56a2e2628b1941482cb45e9622033556c25f62328eaa40f7214b93323aa2c8516ad778136b64b9ec143138c87120ca1a19de8b2ec829278ca5a232bd2cead84bed4e1de1dc8362a8c498971db193bd2ab10f644cfb3bd465dab4274f665878a257611944af44cab506117430719abecef4b9091099acc4f115b2146a9cd23ec3ed8a77a8c4189f24d962931d50ac4419017da264650111622d2f2177ab425427d8b497d8c52c596bb11da4a423bc82d252126893bec8312130a34a11f665916f131945898975da9cfaff19643dde13acb8487f235353be2609f7db1462b2d761dc8312e328cb699de955880fe5dbedfe3eca78ee77c96272d3b441899c3d971d54901424235fe16f2fa77099ba0c4d60212e5dcd612fb0a9968a98e8ab9ac4c24e99c063aef56893c75050ad938ad5dc2449e9f1323a15a51a692d4f4e2ff11d7f856aee12156ad236273519684856a7a637f92529f2d89c5c808a7a7b1d8789cc752d89bbd4e91176235355584fa3484a26ab2a5062ec2134f9a89fc251aab2a5f612690aa5de24c92a0cfb2028785f8989a97c7f7daad422242f9099a89ec8438943353f90f44d1aab22e81889878994cd1790a3aa96588b2ac84a26283134266a4dd1354a0c8093584bec4584bc85013dbbd5acd)
(br 75
(k 9 16 0x4b4768ed58c940fea7938a74c5e2c308f548a9938ad78b345246d4793e3c93a32e7e0ed589c456a34a48da29e4e2b66a7f13e478ed4d67ea996bd427e4e5344e89f169a3a3e5b177ac647d98649d9a1e27f49cef15649d3756b4e3b0108f618cb0cb9bc5c45d0647997197ac0c26e65c0dea0d3ada9ccb0c3549a72b25653997278ec143c8cb2ee5a46448aa42b66e0de76ab50eef8e8ab23465c9c32e5a282fb24acb4eaa4274659f676cb55256bbd9a2c4569275398c2056271053c855a8d081658cb9f8fb32c874eaa5eb0f08ea0d521da5e88b56952838c84e9171d13a45d17192422f5218c93b5b538a714f010be2d6f553cb456952254a996c3c4d52d17c274c6a78b8aaa5657197d8242ad95c74938b12844e916ad95c65deff16243c8b568b122c2264e8caed1e2ac8c9a6b11fe469a6ad08d34d5a465628f95840a6b3f0e30f12d87c644f97650439d342f8e74758c9c2f54629a1ce8f27465628f095bfe3214d589229527f0193ab5f65554312724f354488ccbd0fa1aec073a3a3c9aa9aff9392d49d1987bec2ac56a32bb9785e91f198b88d1fe2b4bd39c661f5b538195324e8d34aaad9709)
(br 68
(k 9 16 0xf52828bc3c4bd0fa091778c4c779358ba27012027d81528f7db347dbd62e2a409f1bd9641d0552cd8784be82ab3ec21cab1bd530f152f189c94878fa4b50361855cbc54bec56997031424097d3b6830f7a846e6aa2aa4ad1f6bb08d2849aa0e3678a9dff19077d0501559392047fa03351ee7faa54226b0114e54bfde22f4a1156c511e4194e0836690f4130aa424d4255bbe1f1d14e1ed5a4d5560bd7d9a6a71a67dab44d626959355052d8ba5e4b61eab398d38199a14e44e6aab26692a5a3fe6afb5dc2412b54bc5fe28223d87031865385194f277d90624efb29c61aa5423eca778bfe3223c55b2c2058666c042b59a52ccd7a861a9e4efb1e2658a7cb445bc54e49c20d5a53cb5f6ff8b854d454145c2a43ea85eb190cb549767a8a966c944182edff192a54e2a59620454956a177c761e20c5688d53c3c8ba4ed3119818732ed4e65aac43e4a1770f8c848ab64efb84d347da1e1022a5fef1898cd3d42a59b0f066aa4aba08a978c4e4a2b4a910f48aac5588332c89aacc354a8456889a1cc354bc63a1a61071d78ab47daec7793589aae0224efb1277dab425a9f2b5f6bb26a7da824b5135daae133f11b425f6212ad69889c6d095591d335e20bb55c242ae5e77c4c549570f4982a5ea2a59b171de1df1b7d9a645de3010ad1a67da9e4e6685e8ad9abed77091528e8bb438ab15654bec33552cb0852f8a934ce693a9e2e21ca72addf0f0bb568ef5390f1419699afb548c54649fcd496bbd571337824ead6995709768a924e658a98d89da5a9c848a929e368319653c3c4b57617610b194191aa75e9354648ca0c8d5692d0a24e91a5665af554bec5387da1d5a4743792d7d9862354e5154bc5ff31)
(br 152
(br 47
(k 8 12 0x93c2449d4eff0b17fa0c2455e4655a3bd6219619acb37abc379fead1ea45996a746c3c2b62e29c7bab45695e8327e579be26232a714e41ab5fe232bb09965abc4c88b46a9c5ac469235b37ab61ef112a8c93e27c9526a995d85e9da8f1de8ca0d624643b8c38c9ea8d53bec6187b2548d0de2566f80a755e1063ea7c4d4ed84a341851a6910f46a455a09125612ed58b4c234f54a94e8c82b5e31713a5699b1b8093512ba3a6b3f065dad3fae99b1784811acd9acfcef8984c8cd314ef4a9223341cd7a4a8cb29e423946d1c4c92234cef4a9be1eab)
(k 9 15 0x12745d1b08f29e2ef109922e9d5795ad310645d3f55893b2da70914e388ad2a4a209d2a54f1b418ad32c2a35b8ba9de2ff0235eaa71357aab5fe334ff28e19aad9ac9e121624ec8b56828a349d54bfe322c5290cd329eb3f32c27e4e08e7f9fab45892756896bd4cd54a3c46dfe49deaa78bbec1a6b12a446562334a3bd5528f1271ccde7fab5f649c379fe276431915ea9119579ea8d5382359aab07d4c8d34e91aaf0d34aac4475222355e4749d0ff28a35ea28e7712611b3f23e8ef566aa5961569133432ca7a389da3d26af77c3c23ccb578458ff65abd4e236ff4183d55e3d54e56b1413e1ecdf5b5687792828c94a71fea3c5deaa92b62c5971914eb0a32ef1523bc23e2e7ab2d5e030d347157c64a6bd54e8d87847af423c48b2e1e186f789aa48ba2644d197f88b1ff5d87a9c1be1e1bcf789846516837fab5e2232bb23265ac465843a8f1333451e2e87bd51ea92020de8f0de875d87f4587341841a02ff4fab4424ff5898613b393d88cbfd3e2a439ab44ec6427d5a54bd4c3378f546a9df645c6191b57878c755b0111a4c893a4495a345399699578a7196931275391949d96ed58847c9d5b091ea32c8ca9d620e6539bd5a0ad8ea44438659bcad94e65a4ebaf5548a709646526ef09fd6c54cccde1dd193d68ecb57c3da66d))
(k 9 14 0x40d09206ef0a93c63a29c9d2a478ab43c55b2b8cbfc30dfe84865c0de211f2b11acb8285495ecb698ad14e56c25f7271fe4794b42484a0cab1fef1538b12a47aaac57b4d961fe6694b7acb4274f55395b277dc5c464f5589de2a43b632af162fb4781c4814eabc4aaac849093b9eab10af3364a8c917495eaa965919234ff09d2768eaa5062131946abc23552f55383c5218c9521851aa709196a52fb23a66bbd5b0f109152f124e548f510642525a3abcff62c165634cff0a9152ad8e8af2b59b0f778af34cab3fd17424184f133532204388f246b353a11acd558ef34cf558976474f51ea51d9b2554c3d963d47f99a7aa54ad15a619017f832a548f202ad668ad25aa97ac5c24aa97ac3c2b59a2b64f097d861a3c659f6bb10669869c750965ac421d2a6589f418cd3d50519a4ccbb7ac3c28ef57d9961e2875dc4d1ea918a4790620c8b8988b14789a0c96a3a51e4acb8788340465892b2d530f69abc7788eaa5061071d25b137887888b2ed232d21280cd5f615280c74f569ab4db3f))))))))
(br 94
(br 130
(k 9 15 0x10941a7c5493e57838a7d868f15e0a6834fb5c2e64e2e55209f88ae4494ee41abd8a222c530cb9388a9314c30a7aa636b94245793f277d92b46c4fc9dae7b1373fc8ca4f09959197d896a3519898b7046ac4e70927e25ab19bb0d1e1098cd6d132743991961cdd4e4dcad917133ec93832a755242489cfc9d5bcad721fc89a568d0f64fe5727257196ba5c13f37418b17d83f97c80962fb7f87d078a8d1a5897e263fc830a32349f7fbec4747d1a5062ac8ca8cbf1362845cbd0f24e8ca9e4e88ca04b12547d9bc24264950f28b234be2293a2ac8b3ece2ff5390905f1269f9ba0c425264590922d2f1309397d464b93efb1521ed8a938ff27c44d172f9aa9d721ec58a4c2547d4991941a7c3fd068d92f0713c91b4f3da9c9aa32ab6bc8c44e120dea31f69f6186f20c6191641c4c8c8a31cc8393bed5e0ff91861cdc619c6273526e2bc42b0e7a2bcc30f679a7c9c4a9277f8710f2955789561c654e1fc932bc48e7a8ca7c61857c4e12950719a93d9388125c4e8e2832068d9e632a76bb045ca1e1f4d72e6468e91307b53906af30c23a7b87a66b95488eabc127418ea66959230c31d4cd16b95b845ce52d0bb1f65aff21e0f196a2e26af1e243d33a09239cae41170fa088b80c758a272831f6378b741d1451622c38c89520ca71014ae5a09527cd6a3226bb9f9f45393b4ad262028f276a9a9cf63b4fb1da999f6952721eea6a741abc1bd461ad3e20d5e5d84ed466b2ed1e4ed4ec312e418ed4053e0b637a4c76a0d5ed70c30f24ea7695a4cb67d93f08d9994e49abc889da91a7a9d3dae64f07)
(br 125
(k 9 18 0x851fe2be4e41d233fd5225447aa623452b2888833bc2babd5a146ef21249ca93bdfead3a8ff08329dff192332723248e2629dfe4fe22a9097848af88bbe8a19b233fc2a99aaac4489a227129a41de280c9ca38bb41c3cb05fe51c40a8ec3102af04badf21204c13c976ffa68af30e23190bbb2a820e7092bd8280825edf09112af88bbd2b2d0ff54a4e186669455caa45cbbe220c347cc4276a790986852425886925ab198907163315792720e1c66249e772d61a5632ed1172e53e45d5e0af3db361e51c9522eed93858c24478894fb0c93abe321592b2a0d1d113db344fb0c1ed1e29d12af12e25e56b9548572c4588a3aaca739c24448448f2a73dabc3d9411ed2acd77c941ec8d9387b2acad23e9e49d3e2ac4cc574bab4a77784bab498a9c988ad84a34538974aa7c4692e232f1558892ed3e073215121d52f215684a90b2311790a5c42a254e697f80caa9219ec56d0129aef3dab4ada5493952891324a88322d1a4491749cf6a75783dabc3daa427e7b3b846bfc425112fd3d5657a559a1c51927e7b0bb4f95b57a2446a5c9f9174fd2e1b45da253e45d5e8f08ca547fa3285988ff4b9174b47fa631b12598c9c93c2512a761846eb69f146459864682995a6d4fcc4538a74fc8c8da4e46ca6c9c93c862e08532a8c47aa49f0a9888852a642ad9f9ec89a2227e7fab6421949523612975ccd428ca791a4a49c4f9849193ebb13527e467384846a0ea7109464be465094688d83a8c13a5f2128934aac889099a85d9f48996a7dfe0f6a329c46a7d255c88b24e45d094467e7b109b79090a99fc4666424a0c96b68914e1bc8d102889ec8b96c1d5ec5)
(br 120
(k 8 14 0x11d15b010af3352a25c955cc4445d3e5785c98b119f91d4d44d4c54f9b48bc8c3f952977f888cfc8ec3c8189f88a1ecd30e6e83061cd60687822cbb30e7f1d31461cd4da22cbb4b830cb98ba3b010c34b862ae4cd30e7f1195a3c7fa224451730c98a46ff9687b22e88ae48ba22c30459e62e4b81e4d2ab2ee46ff9a891cd47b9fe2ae1e286ff45a163aa7222988c51657fcc422cfa4a8ff08d5697d8a254c553c8c568ea1fc8d4aa5e5a23c466aa808adb2cc422c5ba655a53c8c22d5a3a91942a5e3b130a7579722dcb92559a1165babc17c834cab420d16a708b579196199a11a4c916af569946195a7508d51828cbb0e246a2eca697f841cec88834d96328b57846a8d9a951165054628c5193e7d7f9174ac9322e7b0d2408f28b57b165b07)
(br 85
(k 9 12 0x9fb0caf1870112a1cd8b092026288925d234652aff1861ce1223a61c45099f91918a254bf232123b5098c8a996a25fe27c44c3ccd30e6e8324a186889c65a1864697e6a2bc98a465f25e3207f2dc84a34e72d0692362e4bc8d84cd55a424424e643c84d6c92a133f57a24274a32348b9688d8497d8b1311346c49c3ced578752248d131468af1cd12c504090f4de227926313398b7a255e9584bbc2a98a246c52264c61eef4a89a98a3163b2326a89935a1923629df2d18a22481182858ec645548d9a8c52628d8e84ba63352631d8c8953165a697f81e66a894b442925215127f23a22438cc66a8d0aa1ec7325d2a1ee8925c89a3ac142c6586a70ae99b2d889010c34b5131327f119a898bfc8e91b4fe6a574973365b1112a13fa0a46619ac251a2263b442c7430ccb2d8892d10b1d80a255208d399523b4a74bc448892580c6c3d8899cd124bc9f91189cb48ea4b374bc25de1fea2a6a42cc44d51a515254e8928f6a742c8ca2a6a20cef1c5132371142a2432a664b5fe84a5e32d7)
(br 135
(k 8 14 0x2e444a0e8f1091f58a4a8af4493d47462a2457973074791953cec668c511dada354e224c1898475732307957a25df1b08e9daaf334952e60e1e446a545c92f2553825d275ca128cbb44a95e66cb44b911478ada3d2653c7457c95de7b17212a98c646123285262c51fe97246968b9246c58ea354e3149712a1858aaf11d62ae60e2467312a9715a5ba324c58b1d15e5392f2589a2c23d5a23d3e4743bd2a62c244a93162bfd4e0858ca9c7f96e475de7d3352ebb2121fead8e866bb415b312c6b6608a77782351953bfecb1d428a72bc538a74cd5222d6e76ae4a093290b36aa0af8388b89a3484a27193bc3fd098c8cd25a8cc25deed4a8579731142498877abe225051184cb42d916918af44c758a1849749c730b127e6e53ae477b3407b4251d44d6d4e14d539eddeaf16229c953b81bcb7a0a3aaf4491d8cc4e4a83)
(k 9 15 0x29d3520e53bfcb922683b345c89566c444a851628a31dc5193e56a0cd70c2a79ac2422dfe24c8b5c8ff4245cc458a2123ea4dae445092b5071071b1726b9ec3fd0a8b53c742273529c3d97646a56124848b226bb21276a54a77f8ef6684191a5bcac53927839ec53935468ff5ba2c405113dbbd723bc76a4a8496c3b60e88a0612a7f236127b6b90930c4c8fad72223bc928fb2b848cd30e0e30c6b22cbb89884a2280a24a92c5ae4fd2f3bd171de44e2eff0fa25f133bce709116d7569d49591d83a2241d8649cef8489f9df5b16c6b22c5baee2640425f353bce7090b741c9ac4e42ff56883116ad12b61aa5ae6516235cf65d9172871144c445632b6186088b58c248499b114680b6a39597709445de9596a5c8493b83a9a888595ff312043da0eb13042bcc398c452a30c478d70f6c353a163a12d3ea120d63dc754e5107d1163dc754e816288b29c183134593153abc4588b1ed4ed711246d0398982c309f4794e206a74091360c266a14f2724e316673115e4fb0c29caf938a72a4af999162a49f8db5c4ed4e13a4fc8e4b0325a2a49f6b8a927d86267111da8ea8a6527649dda9557c1c9b8ed494c5938d7818c114e9189560dbc25582ef39c2427d8a27c9d2c4be14ec324e1a696ed22e426764746930ced95d3490a127698653d6d1245c29e6b091462553e13b5558bb64625a539da45d2c1632776cee0eff4182c4a2ab4ca30476ac4a293e7d07b4098220ce75b2ed2b090d61f57644d1622cbb5381a5da3ea0c968fabb1628b4abfc5d8855894e2ec8b14340963093044089f8887944d824945d1a5632d4ab0c44cef4942c58676a4b4b22cca1ec49a748eb048b42b5d2f19))))))
(br 118
(br 85
(br 107
(k 8 15 0x19a09596cc52312e4299a286cd4acfc95923a1c551a8c88a90ab10859bab5a620c27c9fd54ea4fd0b37123419672525aa095e9fa55524b446a5b1528a8ea5a4fe2b2308a9ad531b77c442f92e7a8ef53d494fe2a34cef1df3f4a9194ac8c9de974e84bcdd2314e45cbf19112488f22469e11a732569b9d44a9e53ed309745656ef5684552324695cfd2a8d66c244263212b156994f4fe4622a59d3c17d1a69cfe3705041913333bca98e8ef2a6362628d3bc48512a996a0a50c3366a524d14d63a19a954d6124260a8d25a2b49ca763aef23aa99192325ca9214236f52166229e469d2428dab632ff)
(br 102
(k 7 12 0x2631b43c9f9237f92387a0c27e4697c4ba46ff95890cb40f30f4ccf7431113465aa0aa425cd12ca9acfe424fc9fcc62243c57a9f3f8aa35f6951a2484d123a774c84548857096c5d23a784c9fc5f9f83fc8dfe7b388915b92340c7f92b174443ee7f1546b2c5b8a795ce21952a43c87adc81a2a4465a7f48830e6e7f12a445153fd3c8a89588cfc3b848c95a24b5ea1224acb52524b1da7c3d52b3)
(k 9 16 0x9d6593f598812a66e26e29e9f1b77c4477860a1515538b727aa7bbc6890b1959c3c32c56a5a8a8ad8dbbe222a4c10654e8ea25c854555aef1de2b56e27ea79a27554ace1e8713f195964686514591a0b034e9371a6a1c8c7788d1945d914bf3523315568ef21f4f2321ecb17797d2a12b5d40c9f891569194aacc4653acb096a561e8dbbd0e23417e9e12f1987a544dd0f4191743c4acdd4e1198acaddead39c248191d1f69f4b890c0d1240d1b475820f29f2345b89f1e66e1e6330912e23519b78b35482fa7c7f908a98d9432a62afb8b8d11a2a93044a8ad8c839a25154689512d68a2552fb096a5489454aa0974e6b65f4551a1cd4d454c169a9c2456e123390ea4acb552b387bd40b146a325f4a84696ead25484a3a4251a89112911215693a254ad275ea3b9238197d06264a91528ca7421e732a9224c5ea8d23620e529088da0e32ad094e05213d48dcc51a46d2d485521478da0e32957d84e91b2146c465290bb28cd63684891dbca2a3a5190ab48da12296838ca55de2548ca7446e624e6b68d01450b193bc84d0d5a50d2a7323246562214f58e92325d1a915384b63a0be9d226332b0c14688d7d8b114b3d9129d8cc5c2c526224fe4250348c8d96ff20a88a2a4548abd62e4fc8ca2444c5d3a3bc3d5f677c542a5f643dde894aabc3ed521fe832428dbed1a236c12354e09bc14fe852c44167e42aa5662228ad0c8da2ad31ff1912e98a7e46d197fb442ce9e579054467e485197faa52ac3)))
(br 105
(k 9 14 0x11b10f8eadc7a848c74f565865911279b4909ae445967b22e8792788a255e9d14610997a1ef51ea8510f1072723687a15ea9f11542b0d4ec121e88a3213efb29b2b8291521e4ba9c87b463a22aa712a88a2aef0959f88d8abed5e26e8323695a3c8793ea714efb7a89fa6e8322a9f93f68bec445214be2aa76181b5a244844cde362248f95c45aea910f7789761892a0a11a774662a7d24a8ea62619a2855384467f2527e8ac7424c9f8ac248ba2284a0a2648d8aabd960978ecfc4bcc44f9de1df316889da0e7e8515525ccb0912b4251a17cfb1522a4ec419eccb9393f8d93f5264613e7d95c15ae1870343c2be6287c643ed2b9393f619af0514d10f3b4c43f8ef3f7d92f4ac21e7efb619af1512748d1b3b846e62af27c8713e7ba7843bbe323bc9f958972ab194c49b094aac44de2243e3a25d1513e25c894784aac54e22e93a6e9f22a8f95915779cc2de6a4aa461222aef0f64862a255154fbed5e23684a1f3723c8da9c8aa1efb10f9b90945656b77a83c87a92a79908adbd48da55153087b4dd214c91525563091de5166e3bca7256975889bd148da15154fc45aead)
(br 125
(k 9 14 0x2a4ad0d110e9508d9aa8b21568d148552ff1151a222a83a9e55479ed52cd12a9092144515778fe1fc59bbcae2b4cb29c569fc32bbca93d83349590a2282cfc25623071179a9114acc429327908909ec8b32e631546abc4b8f2344a75498220a7d12e953043088d6898222f35908879a47d8cab48c883a9e0aa97f81072753b041e64e25c8912e799087946c7d1ccc22832160ab43d86d488e6468ad4b883a7eff1cc4fd37ada1d06a97a8cb11a54a0c4aa4e570f54555a20d2a7f5786090748c9c3c83ec9e0a7120a8aaa49aa22829077a92753c45cc493a9ec18aa35729f29a4646522e979288325a875362a20ca7054cfea2a6a3e0a1198aa0a7d24e14e47cc49d9f62a8d22a3d88ac9d966522a8391941e62454ca11798c650741a555e26277a5493c941f54193c144c51b2be4e12e2bd0e657794f29f4915e3bd173146c557221441e72968b2cb662951514e4fa5498207d46953394b64609768c9e33057f8469178dcc4a98a4c9c3d92ea927e8d8788d08da8aa432c4c6d683a8a9b278bcb424e65097938b354cb62e12f2712ea987c944f92a0fb2d5491712d4ad264e0b24acc421d474ee7e4592757d251b1522e4a88f2542be4e87d34f620d1b2bc96c3e2a25a9dc3d6623d4112b4d3fc99c3d174bc65eab123693893a5d3e34493a548a92ab324e3fabd9a22a4551b22a82c9d0aa76088d11b1b11b11ac18ac9d724551b4648288f8a8a74284bc6447a36106329fe7e57c552b2723220b3f8d93f49c49d5e23e7f3b8aa35620a1a55219fc45191fe25489234a38fe839f87f0753f8df3f59c6c06f4ac465b0711b12153abe4e2e49517241d2a970fe4fa0c889728d9fc5552c3)
(br 130
(k 9 14 0x16657a749b9251af2326f1b41ac459813ef530d4e85609733519683841cf24ba554e35ccb107074e87a8cb4f98620d3aa7608d741ca72bc3892e838839bc8360a7495a0e53b0c3e8b89f47aa564ac7b83a74e29f5c8d70f65dc1c4a90938cac1f67a658a5cfcc19b89f9ac389ee0e122951f4534fa7195a0d63270a77f8a7618b34e93741c8d8958488f4e90757c9c91bfc6b9ea84a5d631913222a83ae44552783ac4fa25693c1c4ba3c5cacc4bb2d3ab70935c87a9ed1e4545cc8d4e2e45c96c6b0f5478f55392a275727b068cb4af4ab0e0e12ab92bcc35988c90f21ea77ad6c619eb370d67a9fe1ed7261c1c4a9ea7f89fa54b36187d275732b4b8ff096bd61eb31625c91b6188ca5deb3709cac67e23d3f09d93a7d727a84fcfd8648d3f236d17fcac358f649d722772d7a9fe2323e9ed5e49c4acb457ccd870741aa4173231a2c1418f513f20e127aac4939ea7fb4418639ac61249dea8f0ff4596e3fd264551e454c141ae65621f5b24f150a4ac4d17f93d5cc8d4e25a8491b0f635907279fa2a244a48be17cf67d2930991ac44b893a4c939ee468aae5ae16249d73231275cc559605b4aabc8a8a793b0c12b2758b5c579a422ac3246ff22ad7588a921f754b5a27d05bca52d6893b22d4e91054d265af52224a61e2933b0f74f8a852d2b4996ca0a7a7b93ae60e8d)
(br 135
(k 9 14 0x1262ed191c53f071728c8b93d4bb93893aed3210ac149a9c579762bcb949bbc305de1d60eb70669eab75d8bb1ea2c6335b5384ac247aaa45c81ce6f1d7aadc274f612b2d1ea4ac25772783875334f5095848b17ac642e4cda58f508735c76b6b7598bb16221cf62b4b94593f2e5771d12b090935496e59976cd77a5c938871decd04abbd9b3b59877b355e1ec715c8f53347aa4e7f907464f59d9ec7f9255c92566d04428eb1d549150d18ebbcb30839ed9a7f8d18eaa53229c5c9c421257a55213455b192862e4cd9b8af8392d1ed1b7aaa53e3fcf526e29c7114b7a9ac7b83c9c7f883a163a4752512a41cfb2d7aaa42464e7f859c94858e89da56124ed434dc96a76b37ac648c92524a8aabe4e13a5799515236858e8a0a329584bbd622b4b911d54b344b93ef53fc4993e15ea92b4992dd2c2e4b13e8f54555a8b09923aa93a896aa5ea0ad8e963431822927d1b563078aced6e831ea2dd12424b96091e49c578451b4a95bcec549624a89491f3b5ca4c4f8ad1eaa95b8b1255266b10911ef55895a22a935c9093351505fadbd55e7b23a16295848ad7a8f5293155ca2e0e2c441c8930676b722aaf15a425624555e7b0429438aab63a16295849155ca2c13b83a555e0a79de475529f155ca4dde24457a545c9192427b0ad9da2d5f150549eeb61633b0b13dd3e2a4b40d63d916b1a49a31d83bd54e8d)
(br 140
(k 8 14 0x2bd664fa742451d889417f8c3288f51f502a926a123097aa2a12b90a4e8dbfc1852b094540bf3730bd53ead0d71ef1d1de4a91b42cc492857a7495aac9e2224e9d0f659bd477c543beaa2762922a598e51e95848af30d5b095578856bd2c4551e5790977cee0e46c953d44746bcc4f54e87f4ad54428aecc52ad17fac4619ae25a4b586959382c52b2712d4ab0c27cb1a5b5e0e274ad2142de42539aef520e61962957f82c5ea9d0faad0bb58a56129712777853a44c30a98db5d0a3bccb12d98b0d2a12a7a922ad1de7a84ba3c9392e91d552ab18489a9eaa913a20d5a0da106870e6714ad544292ad158cc4212a7ad842bbc9595a5c5486592b5558c8dfe106426b677ac468ab43dd2223ca92b5ae344a961a1422c5b578b11a2a96184793baaac612958383beaa51d3b47ac422e5e23caf9dc1e2a8d)
(k 9 14 0xad2e422b2f53cff5ca4c6689f5c89f22b3f848a92b433612b97f89f19a5cc4412b554d55b099ba0c212955895204a9ceab0956973070cd0cd49b455258848516ff5688ea0683a228aa4d72ef15a1fe778ef8aac48aaa5263bc47509456924a9dead20ea951b5c223034553e4451558b2c548b981a12212d74a91b32c48bfc88b5d0a116b94262aa71fe2b4b1162658484a95b091aeff9a9071ecbb14e4fb2e4e2e5093fc569724ac1c4ae12d729c45572cb468d723b0723a6b84ac85ff2b5490715a65922254a2a2a935c8936bc449087b22e3aff77858b5c2de4e2cc9f8955d997279b8255521973f5b84aaa64ecd12ac3958588751869554cadae244d777c445894e2cc5991ac19a92b2eccb93859cac4eb2d6e256b777c24599623345888d68c756e186b31116baa4ea304b11112c5aea98a84f963270d158a345888d68adc144b1358a73daa5ea3342ee4e54b0c549313d64eb14ac1e5a97)))))))
(br 130
(br 70
(br 131
(k 8 13 0x28c7b0fa48aa437a2229dfeaf1fe538f5244345fe7d54893578931f4a73ec8b5ca7c29d3b358a74cd16455f622c3ed5e73b589135c34d4e45ae6462444aae62223a899ae48cf63d51d44d1654677490fa458d768cad264cc1ceda8ea7b2708322e7e1ec9929cfb12a8ba4cb5feb115e2a49993b5464ea7266af2e9270df3324499ae6224ac2a4d653cb453c9c4accdfec30fa1f5ea6183065645106619b43e9865b054c75863e9ad420d66f2645786b519f47aa268b6287d30c8b5c80549aeb72d8eb0c9395b1ac7f969f4419332932d9588345a44938418a7a7f4b35d6c95a967f96bd5a2b7)
(br 96
(k 8 13 0x11d2e44d646399194fc2427e6ac305bcdd862acaf62857c252a24c8b30d722e5270de1733745c744d44fade4ec30fe1c55e4d53e2dc6f26a4aa7e6e13f279fc25072b093a08b716ec52565a08317d8aab9a857b14b9255161fe6b2e42be6a4b5fe9561c4c22ab945895a542e49595a7e124d428e268cbfd86d715e3784ad5f1d2e516cb2262ac9f849864548ac25132d7275789f5c855b14cb06b95ae493a529c9098ca5a957fbec4266e30df68989f6b9091278e89f84cac21e831fe879ad43135b816f37419971d04fa1f37419f70911b4cdf665bfc4fe128787325d4b96c4d56d1)
(k 9 15 0xaf3ecd71624cd093456e83226628d1255625ba2c89942578a1255395887720d52c324e7d91d688ff49c51d62549970f7a92f0b16b9967dc9e32232d71522a4d155bfc32cb957c9e561562aceeff122256125cc443fd1158956d71623d53516255952ff8d9092e622fb9f9ec2ac8e9fe3fe1f5b538588d1559ad5b6b8b921e68bd4d7659191625ca33277d84abfcf511e2dd971d09fa54618e68f58c24938ff49cf18e92747612b99590f197270b9499532f0d197a572d09acb49ac265e87d6c30d1e2a52a22d722ada33f89a5c162957fa124248493f68bfc689333463a2c4ab84cdd0609522c96aacbf4f12d58957090830beb12dc4fcbeab96b46262264b612255feb113f84895314d17faadf60697fa3a87103688899fd62549f5964651326a3b91b22cab68a4457ca93b9038c84baac55a45a2ff538a74243392625e5ad10933d8ff53d324654e29c7d25b1d688a4c754d4b612b16b92b29e95c740decb9988b1ed4f3d5cc8c314b113544666af30cb9a7861894a55634f93893a6b5d0b7bda4e9ad3c93a6b6116257939549474fd6e0b9b0a866a77898559862bcb930c5f4f0ab284b1848b12c2b8a9e4efb1724bd2757b2c619565c8c32370958b5e7a116b927689935a7abcc34243ed1d5793b53d72444b7618af29eb915e6296f0938cfc629426585496250a0c1f55ecb3f8b90b184cb42bd734d4ac9c186459269f5c90930d62d79591330c4d54d53c2414e47ac61244ca6cacfb32d5f2718629cc327b0958b5e3315)))
(br 78
(k 9 15 0x1071ec11e53c9c53b4e0eaf15d319063281bcf6716b8319e4409bd5e20c8162acc4b8f6439070cab357aa4629ae4183887ac0c34c9d8a6f1ae83045b5d82d3538cb35c315f66bcfc6292a41c1d5e182cb3ed0710649aba710229ee4e41b157210665bfc87196af0f64bae5529f1663fcf58184be4b0908b13ae8931ea57ccc6092f09091a9dff038c95244d032127a880a5481a049faa5fe7b2cc21e1fe26f514e7dbfcd2206ff0a727a06f540b058a02069ec17aa9c7ab2c29e46d769aac4b91110a4bc4eba4dcf53fc91b5e0620c7b04fcac41a7acb849321067f2d2951fea3cac3fcaf388ff3fd75f72d07b9f87fa0e0e28e467d0da318d72bc839f4e241cb350884932d74ba4e4e474f51ea7fa2c49deafb25624641a4e4e23e064bc2428441b5e46839f63207d994cb3da0eaf07b48d07419f55215ecb1967da0eb913f41c1ee9f233e89f92b2392b5da6b10da23ab9608ab1b4c125e26146a10fa45ae60e25c405a645c1d1e24e811328491621f1d55a4493a1237916b95987d1097f97cb313e0fa9f9387d87a5d96b7)
(br 98
(k 8 13 0x1f4a30fa4aca32ce3a9108eacd2607b7fa132d4aaac269064744395e5c974579ea6d5491d0bb539b47d87d9b54ed3488af2e41a669538fb32d5e6d1a63ed0757883bedfe84cb52a196a90cb91a9c97a4e9f8cb13f49e5afb9183dd3d2b033886b9a7b2cfb8a829cf6a92e4af839bc11e9fa05521f6532468acad72833ea7c29e2a8396641dfe0b348c4c538655d89159c2429d01918b729cbb83bfc838b343883a9cbb1a211d4fa98f697acd224d9687dcfd2b1a33d2271513e979fe129506babb89c1c29dfe7b3e8b31a7071661f60f4103bd26462b2a4d3d2b8a92b5993f25b4183c0420d1329d49918b72ec69a9e0e2b68321e8759b463a99)
(k 9 16 0x60a7c50826aa74f9271b609633d182304b193827d5d53b05a620459a84b154c7441d766183fa0c9f90995835cfe269727e24c2a9acbb176531fe4e1fc8e93e619775b96c1d6e27d071969713e8154887a8e2a67e83041adca9968b787896a849fa0e4f07589f42bcfe304af93a326991919657aa4d3559114545095e4ad8215477274649fa5e1f6a793a0ed327e53895cfd661bc9f9a67b83aa58630413753c264e698af34d5234b0c84a646984e67ea934d2220c7fa8f19126d384ac460814257cceb24dcfb41c53b46df2734c2573f256af34cbaa9618d330cd70d348927270936987dd1c938cc25634d368af17638a7c838a6a862ac322a4548ad742ecab4d50895c54aecfd0741ac4578ff61889c55070ff8495e41cfe8358c6468a8246caf236107aca862b3f61857a0d62a914d4fd074558613f2324683b4491cfd62d33e8ab1eb2f27cc311361b0453897a7e7b25d56d1115578bb2567dabd3e1132eb05867f1a22860e41d5e10e55599072bc32cfba78d19ba56c14f81f695dbd5e5383facceac129e566568388f1ccff22a839665d2aa85861ea651f46d12e7128e446262869e9bd4c2d8d653cf60f6418d76f2467f51df641c91c4d375dcfc3f84bc2491889fe20ca14985992f7912f69a3cad63270fb7f8912ce267a9a221caf07b41de2689f5320daaf123444ff7d94e9122629e1ef5246419f5621ff2b4dd4f1f69baec959370912ecac7d9674f88cfc4062a53cf55985d4bc4c3d92ed11fe44cd13786f88c1d86a91ea41d32618a925648daeab68837d3d3f29c9f6089fa4668b5cfb0d70daafa38559264fb5e472b15e49a470758b4e5a95))))
(br 102
(br 76
(br 138
(k 7 11 0x50c1d3108323e568389faad971122627e46adca90e2ab2859677c8c1ec4695523552cb226ab12e3bd42bb9f856aa42ac8da4d848399711968ab1294691d5089ea3622cb57c3c236c24c461a86764c4a22a661a841dc8957a364218a569449a8ab6289f91e7b30d532d0ab2bd96479074aa3622fb)
(br 142
(k 8 14 0x8f1dc5ba2488ab41769f956127fa84889ae65822665a767e7ba6f119887f9dd2eab0ab2de7e4191e568b2ab4225eeb7898831565bc4c2dd12cb7fbc44b9352dcc5559ae77877996ff11b134481fcbb7fb2c3dd219ac4cef5093f2563155a24b3f27ec568c449f98a5b93756c249e83ad54a927ab7688b78c3133bd5a25656d04d162bfd072315647865add120a965865adcbb77d55a250d133bd5a4285b9dc8f2845d96e89020c89adb2d6e5588f3bd76d1928bb2ac34507232258b0f15a5484b4f754a0e462a4b715a7b11ebb8794243d8b07)
(k 9 13 0x2544ac4c4b4ea12b2d5151243c4ac4c2a4b789d167e44c954f44de067da274591c8424e2b5de953165b0915e48c44d1c3c55e5b956f7899233c4ab81877abc65add3d2363d8b73bd7655857bbcb72a5974f0cb5b889a0c775588f32cef5db461f250cb8ba463c42acb7659ae77c8e0616ef11e29712d7f9df238981a23bb2e4ab70831dd56c50bb2be4aef8785bcb496942bb24e57875255760d1a2aaa755bbc60f2902ada28d628a913e50e4607154cac5687155d0cf64cd6583a543d9064687f9962fcfc6589fc4cbf2355b165a50ca1bec6ba6e7dcc465913568d71565f4a95f27c9b89fa1cfd072312a2a4c57dc1c41c54ab493b44ea97a28fb12a68aac5d883658af038d94f6a97d8af2dde212a35ce27b55cfc4a87b27cb71a2a941c8c418a93b91e9792c4490a1245de226f2144c46c6c08db1c855f177d82ee6f092ac32e22f11122bcf630c8b9ee86156770cb8ba22d12251afb9f888a2ecb0cb84a0627e6e5f196f108d9086191b218ba222bcab286ad84bee6215afb08b4b53f90c4c4187527c3acfd9647889cb55b11186285f61dc89222556424b4fb39ab4eb094b8fb09525a90aac3fab5f7171de2dc7fa9e2faacbb65c0c1ff4123643131f65b8a11c46592a235434f558d720c7fbec6b906509f74356c264735)))
(br 70
(k 9 16 0x8f1119bb5c831173466a8a9eacb20e3c5ae2428ea2a1035b7ac3d96af0c54559608b88bc445d97239590f7aa0eb9256135ada26264a60e7880bf179ad6c45e6a88881444fe957d9074744189789a0f2d0adc6c3f87f95e89adc85159a896a2a9588bed52c309bb4507419093448f21268bbc41c1cb60c55184fc24548c54fb450723958839a2548d2504d1adc3c20ea362bc4d626e8322b133bc252f162c1c419fd1622289bc49aa3a4d60631623230d1aa81863a8962868cb5217ac3c2a6462be1f1565adc8485f899f644c15b2fd3e7e89bee2a1214a5fe3d6128a8c3456224c54f424ff9acac7a8ff4fe6a4bc4c408817a8a1cfca7c56222bc91bfc7f86b9f9dc89bd66afb4a911247091153fc3fc7fcfca30941cac4d5062fc4c8889ec46464fd614462afb6291509aa56228aa2c445153d52b171155091110248cc3354ac25ae47462c4457c54508e245656474ca455eb172427a9139a889a9f3f8a9354f42663fcfe9f1588bed9622632e2f3526a62c448badc44dae6595531506554951f689b1410d337f8c5266b7a5613352fc8c254ff43c4267e247097fcd44fd8a2873f4d43cd352b117d9113fdae4448e9eb0f1359093588a3aff659ec13f89a1ecb3b889a1e1ac5788cb47d8ff8893f898811a4919c613354aa5da2ab)
(br 136
(k 8 15 0x2a468b141fd5a196d154a5c838951064aab4fe2b441cac4952acb41d8af11254ed0624aa92449d65856c54459963448b32cd2651662a5962ec8b569452a5a2754b85d8b3459969114545ab5e2b70fb59859bed522cca915e54bed2ac30c32e8ea0b3a7974759a8d14e8a991668cb4299a27b266c30f21674f4acd19693f78cd52a30c7518685194cb05d28a7568a74488854d515349213444fcd4eaad3f824b1d408eab31251d5669d26a8a84dda289a5ceaad5b8750ee408531dcea4547b25ccacb0958ef252e8fb3a8c30dd131233f32acc878f644c14d0f3fa0a5424627e6e99d144ce7e8dcd4ead15489f2146883d94d29e8ecfd672d40a741069f24cea282b31ec9f40aa4598d13d83fc0aa21cfe5a428e74f29895a9f2d689ed0226af108994cd12f8f622d672d34a558aab)
(k 9 14 0x3c422aa9509e29f2128a8952ee2607a9fd2ab32bca97d9e213744c2bc8fadbecaa8925c818f5898f784acc23cadabc957dc5542c31f648e0624268b2c508c31ed474abec29e7f7d8fb7aace2e25c7aace26154b324690891da43da472d68a56121214a8c350bee2aab20e618ad5b8b78789f2dc6289f5bab5e222e68ab456adcc555878b1420e8ac9d42c31074f93a32c9d2e52e78adc44d66455423d49d5b8298ee68a558aab40ca43c4a1659ae2ee0e15b56942d732e6a10aa10f16b906ad3f843d4325087b450675548892b4d1628b32a4898b32ee4e19480a0f3754a858632d2515a205728b0eb090ead112134454a04ca2a448953071528908b80ab4eb2d1521866222f5b909221069f25c4b9413cd6da22ec44b2c5485d9962a62dc45989f274d65d88925d9668d6d0213b2109d62a049113e1d52ed134c3c43d965997243c87a3c3452f1356bc56e13ab3284ad1a25095b09142568eeff11332c85508489a26956cd4688f71a30f598404d21ee87c9502b34e8344ca96a441a2b34b9d55ab70ee1356612b1de4ab34554212ecb2ccca32c61acc5561ed13aaa4288b344d5221ea9988b315d34ab4a9808a9275a21dc3fcf69d096c04a092d68c3d3ab340b15571d))))
(br 122
(br 88
(br 70
(k 9 14 0x45c93c24524d165c3cb70aba492d4a865c3da2ff11b7f847c0c4abfe3212b274645351b4fc54cb68f171298d92d8cbfdf6152a68a9ada9c8c87327eb2bfe6296bec549a2259fe49881d363296830a7e8114ea93463acb879ec7da268e93340e3229cfb1171914f1d87840d054d11f178491324cb71f66b94eff095619ae5d12a6b91e689ce5a9724e1034184a3a29b097d8a6cc42a54e459a31d8791d16f170d6958f67dc9c29cd18eaa4619166887b22c4ab0cba972963d9165acff7d8b73fe560feadade2e7396c1ca485bd248bd869a103612de52213471296bd3c57986536132f8c85bb2c2c34d8388f2bd3f65ccc0835791f4724cb765c5c8b15e8989646496a4f492e84b6587b15e9322e9ea78782564f4d15f2925223e9284854cfd965c44fe9a9511e5392d4ad24bb4708f17d4224eaf15f432a695cb43fcfc538be2bc8b23e9f17a6a05f715)
(k 9 16 0xae9f49d127a693a8111e9511e57c4c274932dd3e13a7b2cd1f0315d254beff1224293a274e2063ada26479f4ad10238a7424d1e89a563241cc112245ab56e0839972d3d9f4838b368a75530f15a4c4a0c953a2dca98e884b5cb322cd128e3f90922d6ead1fe3fc7193952959688b05f599ae9d2baad05492c3d9768e22dfe958ca5c83a5a4942754d92c3c94cb444d073fe5a7fa19090d18ec1c2ee9a8ec3c4087d6890941c5992b83d048bca52b2d9388ec1c3463a92c3c3e8b09f6ba68cb56e15e2f90a5d09db5d2ba69f4ad05d4aa5c45d2757c4e9265b9034f3f84bc4e5e2548ea061eb38ca843461e4a65a10940da29d22e4b6267fab4fe10f4acb5521530f12996a5444d2e6088bc4d669d05f4a8a73f896c5c4aa9dfead8caac41cfa4b55209d0833fa1e959684fcfe833ec9cb892b4a87d1072daec648a9194ea5aa902a5067d2b51e0fead21e4795220cff2d4a94f32c54d953a39a38a12742869a92a5296a54496128a84bab31750e5a7f0fa4a859956821f495948a721e971294e8fa1552a8f12a2cc4b53a4acfd062748529a1076f96a552e7fa3c9c4a8950c68325e1e2755d254fe574aea5aa6a551f192e9154b496a2b29107969fc0ff615089d5743ec2412f3f41cfe60cb68207b4b9072d1427da6c9c96aa45768225247cb449d0f419f69b1940854c3c54c6d2723645d0793ca48d95d93c6412f133fa4e8c84b8f69554cb5fefb))
(br 70
(br 154
(k 7 12 0xd145d2127e29d2f2d19646d4f1906594f1755855a9cc31e51b8c8c31872169c0c8b8af29cabada7e0b756956891ec30d4e6d8189bcfc98b4e4e0c2ad2e52f090a98da124be5a3fcaf46d0925f2d55836b0e7e15b2d0d196a12ab4bc4c153318d854a24978b854c6c4292e10e6b54c5e7e2b64e67ea112eb923698841c5d139faa5865353125d56fb)
(k 9 16 0x4bc5c8bc648b9a61571730e330312f96c4c969a71518630cd15b8c301aeb6c3509a2b79686f0a1619a2b769c1c2b441abe2a8384bc5c2be4f1541cde1731515f07408539726d25d077f8a106d5091741c9cbfd4eb96184ba2b172624bbfd56fb24e818b98790f8392112f2d464ad9f70912e65c0cad92e2bd130f2b649df707be82568335c6b0d64abee4f092430713f41e4229e5b0fb587da0f210b965c3c112cb5795b197f884a06899fe44e7e2553915f34cd6485f6a783a8414253c1e42b96191343c87d1c29e9290bfc96a1e84b143fe42a109d90a1244e5a29d2ea6a041970320690bfe2e25e2625d2d25a7fcc61ed15588188f87cdc8ca064fe132b0579b4b92761ecb25a2db2149c35cb67e2752d4bc4c56e4215a1fc6b5093b216985793a4584e9aeb7218786b1a269142226a1689fc5686b27f3922e909cd420734194b2fa85a35b96c1d6f411399792e8a8a10feadade7e3444586b22d860fe552756f2115b50854a858634450517344fe16c40a424e5a25f1aeb6a15bcb4548815088b1434117256d42c30fe17eb656d52d15bb4e0e2b4d123c45c1cad8d645a9c578974557224c35a055268b2c6591624c8aabe815384ba05a2ab12250a6232c8f20f6f0613586165d6e821b48f14f49898d3cafadb2e2e41d6f06d419975b68ade1e29c44e7e4ad1329e0ea14644594e2e448428cc6b6a929c54b45970f23696a266b99628516619492b7215386b94f3313d90a724ba630f68aadff1d))
(k 9 14 0x22e61adcad15a5da0e26b2d6184860f2d5ba84455075d83fc9c4c64f1b41d155689aa8586fb0a18aa0ed325a24268a5c486265bacd3a2cd31144a156aac5597212ec30d34f96e5d1b422b196191315b96c1d6e7d5082e5f669a7cab629192dc5bcfc40d8a5bacc2856f074e842519a69742bb19629b4599132ada21fe8993e9734d823ed1362cb66a8115b1fd5a32cd15482ee4e4dd530750a326985d204932e4a90d6499768f15262c1c629a62a460b4cc540a9c54881628a769b2e1e183190969d5523fe32a115228502d3619270c1122609a2691968196a5c4fc673591341d3a15b5556590c1c2430744cfa41d136193712e1ae0f5b4ae2f2d3aa840fb414e8a1275022e4ad186a1344ead3176284a620ca160865a5c25d5a54982830839674190a8450b46b62cc20d135093a6b18a4ea2ccb1662849d3589765d6d021728325c4186b4b9225dab4658b31728b2b6cb4ba74d30f5b8578c52a4b318ac1a7cb41fd8337062b443f87562b065a8acbc5ba668c8b72a45bab460b165aff1022b6a788b89acc34ab56e2148113acb6989d19645d66689d552152574d33108ba497134b04d11a28a939598854e5828162c3d571d)))
(br 98
(br 76
(k 8 14 0xfb1a627df73525a4b5a646c441f64a43cfb2362a02fcfd7644a2a2b643d768759becab09188a365b1310f438e649c8730a92107ae9cc144b3a492b271f63bd56bb9682ec1c556469ce5a958882cc939772345602456232d2464c5239b89113e737d891a2a7369ab40bf432dc7d9de22626ab398b729d228d9ac247d9561970f20efb8889fc241cd5a46c8c88a12fb9a887d75272ed3524644d2355884c8e6b01176549272a455aee7e2a4bb83c465aff1154585b22c4464e8ab2d6e1f45199691538b70f6a7688b729c47868c8d4e29e0ebb1968d11256d5d2a55a48c8968a0c569a2126bb3c8d146c8b29e68aed0eb38790f48c91cdc3d888a63353451214e418ef2319677a24e646d330c25dcfc4ecc498a02b89a24252d399135dc8cbeff558ef32c5690fa79a2a7111425de7b0ef43c544595253c1da71d)
(br 85
(k 9 14 0x4e95b2913a1674f3bc5d9533f96c4488a6a8aa349f8c1a791b3dc658bb2a4d189cfc8dbbe2213a3bd3c3cab60216e89344c10be449823048968c4c2a526b3044a4e4a24d162748968bbe1f1d12a25a1ce6a895693a106439d43be2a5d8bb688ef39a249d8e9133bc6083dd83139aa3b5d0a7c4d828ea23150c18e8899de892626112f1f74f91889899c4419de3bd6f89b066a2562217d6f3bd1121e77c75a27346c249688113a699489d09aa2e9fcb50e4f92d0bb96cfc4ea5b4d34a2422485568ad2767a254812a65a7b888a70e6d11314fe2227e89688a7968539a3319a9a4608c2889231835d247031de87246739ac251a2148121268a2484933425a28d1128b88d689096590977a1c3451a1a28d2ba40a74be21440a74f6344cb1dc42a9d8243d331964b627171df091ded1449a63aff077a27413051226b1d13f44e6a5d25644aa49512a24b3f54a762204abee9a5d13f88a7420ccb3bc4ec4d131d408fb22b131154451632e2f311960ff3db2c4092b44cc2838b8ef44d171d0713991d2633530877a27356088cb051d1f7118ac251aaf)
(k 9 14 0x2bcb94244b5fe579732905d9a45da465a22a7f579722ed1584c448c9723fe52344a70d2fb0611f61b65a6956c2498a1e45c34cfdf6af0da9e93ab9888693048115e890c2888d260ab453b44224d22a4af40c663a830bb29dfe3ed5e1f65395aff2be5214e244ad15b3f7d8a783bfc1f64199689254ba56abc4a92b4f4dab988bc48095e2be524248493f7d85bd126d27596af88857cac8f07d54b2c48cc148a9e3ad30d17f8c184883abcb90af78bfe5229d090be4c50665abc32ca791a0eb988822cfb83abc53bfd09091539073eccb57c465a1f6af1f6b90cb0fefb5782567efb8487dcad075cc462a19607f8ac9df6af15e349962454e245f6ff0fb888fb8aae43995e5c8b99b8732e51e24c831ac8b539157dc266a1a2ad2e46888957972425832b1728f08b3455a579730715a688d64550745a9c8a92d7f8ada261ecb8ea344484d2b52213e6d22e912668b9a2ad8889f40865a744f95a83048bbccb368894f95b1115a4e9662249f1a2ad41c761e3fcaf2e45d9163a95e4fa44ad7888a982369a2831a2778ef5191723256c242473784b45065b246519133fc8ea2b0912227e121a2f7425fe57c65072b04ace7092e53e3053a0d18ea6b09232ff519ac84a2644cef8a878ae4399e32d253150c222a466ba774890213e7368c760e0e68ac248ac3d828b1721f5fe4748b4e8f11114d663190b8c461f1557b2d1ab7)))
(br 86
(br 138
(k 9 14 0xd71a64ad2d7789191b2bbbdaf111093a8d769875122a711196c25df1d1ae1821a6032d2846bbc48491e539aed38e85c9f6a91aed310e3c44abed5e6b9fc28a9e229f09f15e1074192b77cb612698884590f4b52e558b9699e22b63f95687509d4329094045d95691969a63ab721e3ec6bb4e5221f1d2e8fb29cd791860c2457972fb9a8418957dabc34cfb30c24d7116b9172a78883bc7dcfe6a1f695a5aef88c247da3a5bd3f3ee6b13030a54a711653bbe22d755857c5d0920e45d4f5c91184b4c25aef84aac8997248a2d6e8d1f625f2d5984bcb454bc443d6643dde878e89ac045965b2313f8ebc447576558b745c3c485de122ef1a48d9abee262aa2568392b77c465a919357d9cc91a5ab32229185091a4fcd5f6878483d8ef45c3c8394e09588d0c89add162a566f11de0f6a9234ef888651168d0fe59a866afb0fe3988f41c9abec50bbcb6445354c5451f653cec284b7958f71d90b4d5e9908f3bdf62dd231a67dd6420c7da229593a5e738488b42488a52fb5c82f92b1711a4ac25ae24688a3441adc3050653860a7e837dc9c464d3539190f645b4e0e7793f49c93bbdf70921e7d9e24244aa2d1a2349569ae40faa329d1a509094b877c2556255a6d7a688b25a879e243c7f7dc9c84a47191f68cbbc41916b70fe25e12d75991148c43d2359a27272471908b59845c3e26b716e1f48b8789922e46ef1133fa324fcb920c20c53a6a564e29b274a5112272377bed0eb1)
(br 154
(k 8 12 0x919829b94e1cc6b6ba3429dfe235116ba1449cb65c9fe2e41836f39c266e47856e1297284ad93f88b4dae750aea969113748b4c4b62e3fda29734859c2444d2b8888b80cb42cd0ea1172d33a88ba12154c289212d322d1ab7095c46d250d139fab60d788da53f226bb07380d6cca2ed3f1ae9715eb35084dd06599ae53c243bd163bca73d976ff0ef3282a9767350c064648d5b08a25e6e910f6af1214b93f88b5da699106539de1fc5f3bc8991422d4e425de3de2646c22c24bf37109778693facd2212eb325a8d8971a2bb9f9ef1308b4465a8da12ef4385bcc23989fa42610ead14bc244b8972167f116b9231dc28323222a0a5cc19684492f5b0ee7f2828d90c4c1fc8a4848b2a89146a9c184d146b5c9590946eb65067e4851b91bbdfeab)
(k 9 17 0x2ce021073f888bb22c837fbc488b4c29c8b69ac41e60e202b378adc5b82fc8cb72ee122273f246ef88919226b724639976ef7faac698bb25dde5b87325c68c8c484c235c4bbbda2ff0c245845bfda2b746836c2412f23445ae247092465b9df0f4389d7fb45621672734cef25a69c1d0f0b3939a6779133be1e56c45b4e0e6f2df1115b25cb387a0eb7106778b73bd0e2adaf231068988b2ae869391312191a0d6e266972ecab2de99c8ddeff4c8f11664baa44ba0ed31e23452e25da6b11fe346326989d244849a245a5ddeab0d1489321df0127e77c4c56e262ed3377bfd2e3dd663442ee42122d196a5c4c9a2d383ade8a650d348c4b5326f2de0e344b91bc458b36888b5cade1e1721a655cfc45cb5af6f8880ab2f90620d1b6f91d0c20cfe6ba672704cc1ce62576f2b64de56976bb4c37a220df5b398d3445621cd56ef0ab998bb1fc77aaedeb78490744c25cf1458d11fd57430832ee0f2717641d2b418adc4d56b70994b88b25e4655bbdfe2ac9734c89bc469d2477888b5da620e89c5d6f210b35b932a90b7156ef919a63fe6644de225cb71564592eff1522cd6e25dde8787b46ca17709345270d74caa4ef16641a26778b7a671125645c04b196adc7f9133fd6e1214bd044bd2b4bc244252ed177aac4064e1a3135b90144d52f126e808c109196f3795a5e1215b6ba645cade0ed3a29d41170710646a9dfe1e2ff14f116b8d30ffa0bbc43e3269891a9dde6906ba2ca7888875243bcf66091477c85fe8d559231424b956ff0aaabaf78c9de21f2314f11699b56285)))
(k 0 0 0x0)))))))))
(br 91
(br 94
(br 130
(br 142
(k 8 14 0x28c9fa6e4f45ccde1e8b29c9b8ff2be5733085976779b83bcde920e655cdd492e657090b3879099b93320e59c9cb7a6eeb9595b47d0b23e839726b8b935d676f0fa75851bac8f379f8b91d73712e173278393775cac558d79b826d0241cfa975ccfcc3411d61d73720e4b9d6ffa484ea5c759594bbfe661bc3fcb4af938b335c41916b91726baac49d4a22d7222dae41c559dcd72cc8975cdc3ad165ad594c84ba6c8399bfe7f0104ea2dae0aa8114f99bfd3612eb30454493a20c9740d1422daf372ac12f334dbfe56c114f5281e54a8b5c89922d6623e9d184992261c440dc5458fa2d36f109ec3d4a6b8bb14a4da5d0735c136971fc734194f27a2841d464b9f493b5c3f9165190f3992e1cca325e4ea59b8bb0be41a5c9fa930f182acc9c565126092e2928152c25fe16625e7e9b11622c7f9f93f40a95e2d1)
(k 9 18 0x3c4d11a27d89cfc81c652503ebae0240c9768cac2764e47c4ec9de213a4fcc12750227513271124ec7e8a47d0704b8895aa3e4f6112783bc48989b304898fa0f4557878a8b3f4ac1bd661e46f538814dc9c788a71566f0f7588fc0d2713249d024e95441cc12ce4e464459371f8189fc4dd7456b889a6f2b43c5993a9bc9e1241d1f49c758eb9393f4ae0e8fd1408f5dc4cd79f8a775cdcfa24e8fa564d92b22e0e49d0f1365b12e44d0f45cddd643c1bd2f2759a045191622dd647d0723f2b4b9f43ca75734115e20ef1081a7f3d91982ff4d89bc9c8fa47036b893a6dd625c48d3f6b8d775cdc26d2e2232d4e60e75896c055134646ff3e90f25693a46d722293a464d6324fd4995bfc6b8d760935918a735dd7378491f13925e5645c1c9f89b22c9c9aeaf95bac29c7fa2e7240c45a767a22e6b235ca3491826646a728695a0e4e48c978f83ca94d79b8a50bb93c248190345b5d1e3043ca94af24a53bac22582564e2d74e829dd64dc9c1e54b1f789112065665a2973d84cac4d94e1e53f41d06136b525c83a0eb21a2a54ae6b2712b0a760c0e7622cc112e60c266b1914a5665a20e4e1833581c7c4591a22ceb0fabb3c89e8a59aa9c308e23ea6d6a43ceb14e4dbc69e8490f25c528fa8b1453eaeda3237f9091d681875d061f250e24251a3acfa41c9da566b3acf3271454587d1e2a2a2e9e27f0f92a13230d64d94543d0345c7d729f04de06d78c82ae9e9bbac26dd70f9289b294b915e2953f4d9734543ca08836bc0e3e2562e4c339494578b308f469036d2a89b27eafa2839cde1252c8325cb69073aebb3727f453e84b8a325d073f5cd049b8af78844982ed2d444dd699a2a1213644ad4d113778a645853268a054a184ed5ccd64f0b))
(br 120
(br 142
(k 9 15 0x26426e1e23c5d91345a6e7e6d08b5690b13787a2d0611737478814da5c4dbac858991728b879eeb30be4b972116b922eeb568cd25da229eb2ccc7b953878699fa2c5d91644d2ed14d9d42cdee25e3e09959bde2626c9f994eb132b3858a7344990992268b344ca973adff4527e859fe1322ed4e68bfe462e4a7085cfd16246ff5da6cda22c832169ba3c8091a9b4b88b9fea77590b405173dd67350692053621e9f93f7bc4c0fe5d995fe85cdc1dc32a6cad9fc7c87a6e107454c63f33054ab33f89826cd33f808a29d46d2667ba1e16c6f1967e6927e879e5734f45853d16651ee4de1e43e9eb30bb32a6c4588b27e7f368a1a0c75c4cf2ad4c8898ee8b0ca830f222c834cab4579371734f27f134588c88ba79a5568f15b4c8859ee8b0f7329fcd22173953cf7409354c4f2b38b899a2c990ab3f9191ee4c61e99d3d161fe1561e8b419a44d9764188f9ef351164eccd5681099bfd2728675c3eaa2648b569e54e0838599c20cff3f13f4cdfe2269b9a467081538ef4387a2da2a5)
(k 8 14 0x26626e9e4c96b2712e528652e432a6e7f1f14a1a2a532c842824693a6f23e88a2cca13f41e4244483c851a9b07146a3d6a2049d04e9a54eff2bc5cc458b3d08b479663ac9bbfd4e3dd3626f27859434dc85c9e221365a8f7688a553bfe323fc4b90b45a3c07f46aac8b3488b5c88b27d4a75a9c4fa1622d726686942c9f75ace2e26c15e8d808cd2e49b81cc4344bb4f99a5c846c0537230cd479722065ca028d4da5c8188b80841a06809a4794fa9411668a34419369998845994b926d2e23ca7aba8b2d432936993454b0b8fcd4243658384cd9626888cd1168b91375ab499913465169b3a822c994d94eff9a853c9c4d8995694eff27e25ea612e59bdc2c89b3295b3fa0c4c539a2a0a920ca9915e4dd044da7e7f07a287b88b9fc4c45c1c2ac9b2ed4e2ae2eff08b1171783abc20f4189822cd21a51b078bbad8b2d))
(br 90
(br 71
(k 8 14 0x2bc66a2cbb24a2ee5a9b19a6b911898f749d0f4d91349c66a65765590108b9692587a6c84aac1af218189b3361e49e12156d726caf88d34ae15e4d937a6c244db351a2bd271f4a0a322bcd749e42296af88d14a6a4b0985a248091a578aca8a9b25a7d8983aa6c7d235fe12b4d93d44d2b4de8226c7385a244d89b96a344d97692896bbe9a7d8483ec2487c850144443d094051244533411a28d66a5c08d38cf438d364213e46cf622044cf61266a8b117690127b2108b2ecfa9f1261c5368d0fa6684f4d85d9f53f1104d9768984927344fa1773f4acefa2d065b070e654832a249388992b4501135514ca24b0f4dca23ac4616a5)
(k 9 13 0x107495114bb344190b45a948984bcb48977813f4b84bbc4252e183094f86927c92c2d4b37419cc25aef44884a254a66aac4b82f9de9710934aad122473d13d534d32127b1108b4b89fa66939a54b3541bfc25aff14b374587f9134046f4e847c7f9fc4c1a53a54cb66e8b0e64b5d61c51340516ab44885a944c93e7305b818892670729516ff099a9516ab41b5c27c89294eb888ef84884a7cc121e464d14fa9445bac5d91725b0f75a266e14a6ba2c39a4aeb4e877a24424d2a535c91a4a2262e06915d132587bad562329e9452b73d44c842acbb2328b3489186952a2ceb4f855916693ad1b351123bd1a235562a44498273458484d2895d83997683a871175cb5fea72169189f2be4e183192272d48dde2250318252a0ca0a169748e3e21e4111ac111a71232516222274143e4221f214051128a49d1334d064a15388d150912e54e4e6996a253a0d28312d848759c59a8d20624aeb22687abcc21df0906bb19d7134b881bbc57a071f1133be130f39a25560e3191214253e468690d289236333506926471459061a509468446a745073b2877a5d272eea70913f2562fa269720ebb909a512404ae92e5dc844693f113ecb5fe9b))
(br 85
(br 142
(k 9 14 0x99abc5d95eef0514beaf4489728a4ea9632224974fe6e1373f91c7c45e4247c4fe3f2309e995555298b3799845cfc5da7e62c7cef96c04999d615f178c85f35ceb9bc2c579d612bb79d475b152d1a260c649f9d61e54a3ad8b378b89f94aaf0ea9713744aeddf090899f84bae63e15e89a5ca54788fa4699d9c5298247d2f2b141608809bd2f3f4d889a2c7f0cd3c866d3d1345a3d6629f1707fa5a9f1314b1f53bdc2b53d8b8936894e29d761e48d848329768914ec107547a5c34480d54909e4d24acd145d02a5998792343c9fdd627e45ccc7588b7b976a71023c91b090f21369746b4646344c122e95bde3214f4dcfc4495b2b2026086a12e7544830c450156c2489a6260c5c9f8d24786b9855a8b0aaa71d64ce2229c4498662c596bfc44a6623cb3459a256d6f29e8b1373319ad12668b9379098223c7326ccd68d94ea11347936758b926c1274f3c9eecd59a0425d36205669d111344ca3c857d4c7a4c5114ea264a102a726c4593ab315e4d8af8b8af13673a99de89628344de344ca89133425258898216489689d43bc37acca7889e4196426095926e33921a1d5519689a4929330ced1aa91722d2512e45b44ca2cc9ea9cf20a799a6f5d8ca054b0f)
(br 146
(k 8 12 0x40d1309b758af26ceb44c3c4b93a10f4ea6ceb11f8890987abd1214a8b10343d4a4d9d657a248b5321e40c4ebbe464248cc0c9bc3e9a4243363e77c0c295a20e644c869b0fa98d10f4790eb44c77c265a891174dc89a6f0f90a76ca69075a2d721164dbac22d6644d2e26dd6694081a67e43e62a2abc4fe26314af8b8a726e1eeb448a7a1ea7334af087a3e73449029b35d3b410af7b9de6b88fc0c57a9ef711735e9eeba08b929ecd1765192e39c24d73ae6e2e4af07377c24cd0ee478ef42512335674f0814b8814ea6c5269e4dbae1f0b)
(k 9 14 0xcb410918978f99683110ff43d01444ca242809a54a21f311318b9a2ff28246c443ad1a3ae82166a74de3295c258b3d0f246444e8213a35caf44d0623453282671f8891f27f1390d048cd54ea1e44650f196428909756945449214644669b113ac2d4aed222226122bcd7426320d145e6eff247014248b853bfe0644dee1d4a584c64d211e552125d0ba8923e8b8eb88a329089b84a044b9d6548f23ad0115e2bdae75c44515ee75c4c25ceb094495c3ad198182255e6bc5c7bc4e020ef3aa244bab61269a09313ac40969448f3090eb212972a4ea4248fc85021a53123e22e234508b25ceb0944d0422d5e2bdae1de75848579336ba268b18309266d152c66164dc7bc4c98a6f1748c3fe067b91775c44759179887595f173de2614b8b9a228c4c4594e68cddff2110398c64958f74fe2612f31304eb4fe2e12e732244fc7f89bae6e8c81fca2c591c251b350ad16634a044dc56c4dd68d0812b61250623452a875c4d5921e54e233133489913506234532889a5c2233398823ecb1734bfc45d664dbac80a7e3496675b5c256974791145d0f5991343d36cd1664787325d3612e9b1a87312b80a6e43e2615dde972ed1254c3cc450112e6156c24ea077a2f1144abc45c91c04d2ff3ac3c93a1364ace723226eb468834dcef0e6758ef57d2cbb44c258b2d)))
(br 135
(k 9 15 0x424cd089a2d06ff3ac485fea9a6c8b9fe1d7379098227c7f8e666a5c9b68c7466a662435b1376f0a1cfcef4dccc758bb25d362cd728b10625d9a4db463a09da99ff197683fe6266ab288cb4579728cbb44d9d65d89b13626d2eef99847abc59bac9b4c93723cb3097859762edfe526de9b12e59ae51620ccd68c74cb5510941826d2e3fd3b45c641cd0649c5dcdd3e85c442769bd96264dc8f09dcdd13b29950721768ad2e489a3c4e953899729b182304349035d183331027f8e6d1aa8d11a28f2063226288ccd172668b83fc851108681aea2c2d87f85839c2d6f45b44ca83116399fe27445a05660e68b1fe40aed4e14eb7aba8b5c9e63aa52823fd031cc578e62bc81ae5161cd034da36221163ca9c0d139ced094595e838c8d115e7fc44276821cc8b26cbb889a30996838902688c28b2244d94eeb0398cad1529fe578b9112731726145a0c75853bacb3a08a53ac47aec73176ff2e6622cda2798eb14335661e4a775936116a5152578af44d162268b2bd36811764494a335662cc4e89d39916a7759e43356656d1f3bc445123bd029d4d88ec7c5d91d42536ef14151d5b4d9771347a5ea625c4492e730971cd0659b34598938d139a0e160d35d1949d068c2d061e54e73458a75da944087f4e8654b881941546a67353bae6e20c4bacc15e974189759c2c14e7949bac539522625152a264b8eb14a7728229ca514b5d29d3cf2226832164e92eb332a2c40d4a0d29d206814ba6d7325)
(br 140
(k 9 14 0x849cc45bfc849fea310752a127f823c8185bbc89a3a84c5c32c1c41cfe49bfd5f4b0d754946294d742d09398a90a554a3c45cef848ef859cd5f330a54783ea7c289a2a57f94626c9f0f2a50c15291e182a5b7c24aa98a1e48ec254aff399253148e93ea557c9c073aecdc77a6f3b07992c9d4a102a526252983356b89aa943454a8f24a818481a273a8a94d70e628d0309a282baa5459654848184cd5ff0320e608d18e877c1cff0f749ea6345ff1daa857a3c35e07371ee578d72269b4594e848c168bfe6a0af989373fe12511361170757a040e7099b9fed162a341de9b40840a6d3a4b477d144788324a89a6e8f0d1a5bbce709256779160a260cb5453e834cd5da47441cd5a2ff12544cf741d1e5163e4b509778ef089946a6ed26ad17fa6cea1df4522624f251ef1347841d163e13b3147499d15de9b07d8993598a3a47c44d36f741c3ebbe8aaf0f789a6e262694d51d8b86976935515a2ff32826eef3990222dfe8314517645bfca222da2ad10b578d12061247d2b2c685a3a475ff371ef1345a3c426a64d68a4e9357f91f08199bbe168ea6d4a97)
(k 9 14 0x2229ba9a04409369d13a4788f839121165dc4c23cef849cc20e2e4268a4aceb212bb34bfd5a3bc89a12889111df0927f13a9a3c9d0ef848ef88890a57412831d266ef83d14a2877d161254ddaff4d9d43acff1d741838668faa298276d4c27ef7a2d06262bccd19b2b26c7fbae2222680a23313351a2825164222f654d5ff1326e8b9fe516830726a44e83013489fa8b2126e15b959df41a2c1c20d07069186cb371ef1390bfc838a1bfd07418f789a6e56ddf1126e22cbb47899bfc99d4d37011655160ed18e9944e9723fd014244268a15b657fcb45c8d1425fe194b9a0cd48f9de9b93a47d7325349091d684ab49d2428489ac25a2ff24ab94f9251de9b0ef4d91f3bce64e8d11e54a27e8f9df1128268c1ccb454dc4cd0952880a273f47cef32ae43be6626e12294791169f995a2ff8e880a12ff26e3dd721df33424c134499a1245897689a5ff1d11113329ecaff96875cdc99a4e7bae47789b459325392168bfe3b551035c83f90184bfe5a26251bfca589b9f9de9d8eb14758cd818629ce121170112b819af095c8a58694593713173011ae5393629c9b688c5b2c244da124594e4244da2ca7349314c9a2424a7346cb1d7fcd51b23)))))))
(br 104
(br 102
(br 120
(k 7 11 0x20e9aa443153548a0490862ca61e1470796898c2e6a8d08985b20e0f29a2844c2e6a03b91e22c7e8303045a0c3e4a99045c1d13948a1a6e8fc2e6a0d230e53030ee419664fc3e4aa512747d125988b2ee7e47d270ff3f528bb1b4116834ca248fa2697113359562973744d16a57f809765cfeaa752ba4c53f4cc941dcb320c979f855acc9b27e8333a961f1d)
(k 9 15 0x7313f42656a332c81a2c41d1644507519ee81ca440cf741996264a51333dd4a6940d16ff2228491141e52056aec32b2e7f111de49d3e8ec1e8a141227354c94a46c850924e46927234ca0ca8352c75fe1da44c94c1d1af51da3b42b4d24091b1d83a226596a5c1d491569521eb070e6894c823e3aad1553163a4de4a993c87fa24511dc7f9147f85139a7caa9eaa9054c76aa7ab2c18a7a9b51e316529b46856cbb32cca1967f0ff9fd6eaa769d41a4a932c94479964b5daf54b91d26c8484fca5da1961ce17370cf299283496f1e9cc7f0ff3f19c1fc8599e7e658ea0c8892976909216678e8734d91127e204732b7373fccf1d65a354b0f12e11247865a25ff211fe23c4bbfe13350a32069b918f725a7ba2c96a8e0e136659652f2946820e0e9f0cb29b3722641a9aff3ea5c5689b27c2a5163dd3f07106658cb2b93e97a29d46594b4b465c3c41cdce67f89747a362249440c514d321425de879cc94a224d44f4ff2128a43d379ec44d2ff21e9b10b087a670b928a69a50b849ce6e22c65c25fe89084a525946a3d4ab51099f8468a53ba8c26e8fb192d0ff3f898b52948d84a5c2354a6590b50567038b8a0845a9465a5d4106b17e7f2399c450b08da09259187323ccb48d4b038f941474a0a3e1ea8d1944262e759ba3c09fcf62245d3584cdd1a0ff3f0a945cce3aa50529a441a3642848978ec8dfe10665a342d51f478754d87513f3ac748d65a5c1763a25cea5483c8eb1d48acc4451a4fd634850934846c8529768409230b0679483bd8eb2699283b99c4b8773fcfc598b31de8623cb30fe779b8b31dd975507f9fa2e2a4ee8d8ea961eab))
(br 118
(br 85
(k 8 13 0x1a6d744d0343c3d54254d04899336b91f0b392c3deb0b14242cffa09a64442a682ff99848accc187c745060643d6610f514eb1d4bab4879ae7f8ff60889b052243c43cea973063a42cff40e6228cd32073125dea8d0734890f448699947fccc2869fa6e4fddf554e4ea20d4b25c5991e3bce4097774588b1fe7f5d32c3e3a1af3323e07f92a233798c0c0f64a1149fa726f2a6196b2758ec3e161ff4b34c35e22829ff3305966e559888bca5ff03252485ea4a6262245492e2533faea72598ec3d1aa5)
(br 127
(k 7 13 0x1034742ee6a1773f176c17a89752c844b94a25c4199632ccea59386d2562ab2b44cea9712b57c659b51a44d2e49c5555d5364f4344caaa9b2b41a95ef19119474ea22489a5cc111244d2e285831d7a91313f4ee6e5b08ea32839b88d4649fc752989a2c4ba6d4b0f08b4b8973060606752c664e0a54f845a94c146ca61f05)
(k 9 14 0x41c8f852c7e22d324e14a27cfa970fa52b4e3f051765690f0f587a068b20abb21ed34c87aa4b0334c599967f122bb50848c74459655d997130bb2f90665bd43f8cb9fa3ec34b88320b0310f41b0423a93a770f41b4c5992727703419a67f18649d2b418ef4fd96970ef99a0624b0b10f1d4ed1387a2d4a41ca52661830b1eb07938f514b2581a8413f072945293ec19386094b1f81c1427d06475de14b1f3bd969713e8f94a14a9f8587ac7e06d312e47422e3a96bd60e106d316c2335122e4fb4d070b10b2173b41a2627719b4a0e8b52c3ce73720a20ef507d4bc3c20d2ed3097938fb054c8c323a609751eb51839cc3f82ee4e81cdc5d9370f4895c35cc39f84fcbb96c1dea7d50931073829053d4fe0764fc1546415170719697089a460ac14691943cd356845c3c43d06d308e44dee65a5c10677c3eaa22c7ba0ccbaea34698d312e9ca2e1f1d1a649e0ac30c38192710744ccb4b906f78c88fb0c9f8291720b1f6993b26c89883236768b879cd4b290ad6984bac4a123a6bab4ca25c83aec4958703266939ef190972ec8b8ec3c4492ed33a85dcfc9fc0c5dcb411298c9e16d30da4b9662ec8b4b60f0f7a899c1c34e3e2173f8192d87bd4d729e448732ee0e1a72b32d2f2782865c0c45a4e25d277bc648193f58e4f050398b67ba0e7613f9ba0e164d91d0a941ced170f0972a6667b835b2e4e8292b19727131469871f8186b22e1e4441ad52262f743d2739d4c1529cc761e2d33181898a464f3785b4d4a8f)))
(br 98
(k 9 17 0x102912064248eb064e23c2455b457ba941fd4a29606122a57bbfc948ff22e2211622c45a7e533d52885a941ff3f529fc2327352a2cc18e823d6610291539362cd331d3cc3c22303399461eb0345903948c13dd037f89b1357ba949f23c93a072926627d3b4ae4e4ee073713e4dce620c9b048a0e97357b89b81bfe3226e7aa3aa514a9111d52b04528b794a60c766e296528b129459291ff1d60a6e1e8d10f40e3e0f2a720e4e23a26c8b2ce270f0bf271074ccb49f9821171387a0c93a1e9190349e7e1fc9fa8c9f8e68b83889906a526d828d9489f21e939029117627e95c1cfe5754b2eeb681a646084fc9d033f92661860a7ce620ea745893a066509f419cd468d24e1ccc381894c2c39c743f9864f8c185c9d061fd0330c609cc288caa30ca39a068b46a966e2564d9061368d6093729ca1a56833fc9c5283fd2e7e305370f041a94a724660a6d1b0313653aedff050969f429aff4da262227c4fca4225ea8f07d4d8bb4fbfe0a4a44a64e87c4c9a91f0911e27f0394bd444903498f71cc94c0d36ff46ad48492d1164b50951896c7d1325aef5dc75121eb2d0bb968969ccb387c753223a7523a995683d509518f58197c40dfe40dea3c8819fc779ce128904dc3e3a1fe77cd44dc7612c146846a8c51ccc27e8ba3445e969c93faec74fe2343bca739a721a465236bb1d45c3c9e95a425053d51b0352aac096a6cda9aa450213f7f93187ca434827d4645b0e0f2d1273de627fcd51a2248d04b53645c8c45a5b0746a460a22e7f10647d4645c2c1b69b250c33691f1232946c154af1)
(br 122
(br 70
(k 9 13 0x8925e272d22f0908b7f84a6464bc5c9591647c1e5a204ab11e9784d2c329027f8419af3713983ca54618645997371968f3fd2f3f2462ae3e85a122568f0adc863b3725a186732983b4c83851cfe163fe460ce9fca56a26ccb154a692e32ecf512527f9361af2951cfe0a05b42e6f4d04acff3d9bc16122c33f253131022c2a69fc9747c244754d95c1e5a1972914d4089747c245bd1f95c1c09f39d3452c766e1270735ccb9492923aa947c2da72712323ed3085cde4e91c269a20e8f89748dff21a09071b445dfe4de3eab0ff47d161365723e7eb51169fc8c56ca78fb4e5208f84c9c9f89f9173d7fc8c29e7b1f82c0c41c8b15b7f9074788955ad44593765a5c36cc432d1e25d572da088f8ab91cf427c8b4ba7f2d8287322c2d93f85852c2da627e7f0a99fc2d5b658972df0745cdcad9361535b1fd961fd16ff1525288b4baae3b0f)
(k 9 15 0x116b13042063a43c8ecb53297087896cde0f1d4cb4c34e0e7f9293fd060bb87bfc96ca62629a96ca4b127e519a63fe4e20e1e30441c3e161831341d771d9ba842ecd34c828cbb50cdd124254516294cb6464742eca39faa269c9c3f94634ce65d9525083f8e645a0d632d838812a46991d9f92b1022ecae47cfc65a7e5a994bc1430e964247fc7439c2e4e2530b30e0627b03559094f449dff1d918949fe4fd294f63f03023ebe1fd073d4a53e29b374a61619e3b278280a185c96b282d741cc36a3cabac891bfc8f1ccb182cf422cca5089f9830b0653392ecb085d260a42cca8b9b8adcfc9b0ca8b32dfe54c107374f5395253126a2c9cb05571d87830e0630e0a1969f87cf44269a829f493885c953d21211f2549e174d9b925047c2e4e8fd36a640d0b949b49ca6e94a0a08323e17278390b0cacb01ce17374194e42d1f532a6ab87c75a6a51293fc47c2cda25a5742c9394196a7cfa41c818e65da84ba0e32d0ff4d91628cbe4241cd4611f3f5d9172d839f56220693a0c2067fa1e8334cf42134d4a6a629a83127a6a3d29859b427c93c267a9093752c45c0c82a073d949f54ab5))
(br 90
(k 9 13 0x6936c442e92936ac423e1621293a0cd22663bd2743d0642556699e88326ca6bc420ce694ac43bd0f49d4d41a52206445a6d749c93d351f0b36a9449dae1aea311697328878a326c9777a24ad398d75591104b9a5571311623c7388b5c41c9788888c9c7325d1e21e779cc8991177a5d570946843ce71320ed712e8387d47c25632d19613e7da294f27d3f30652235e215658cb48795678a3493a1e7d8994f0c141a7c9f92e8f27f0f84822e6e6d08fcfd0949d1e7d041a6f273ea7c939293c48f369293ec2c2888327a899b9031a7274251e5588978a354a2ac919cc3988da58ab1867e1cc8f2ada72d1362248d26c2348360a0e9f39842d4ad347c9c26e7e28b1f39885a9492cfd1f030da27f6d2951af16b94112952893db6826d0ba368439b54b3d0ba1d483974ae41d2313645976136572ee7b3f58841d764dc9d3e7d27e4fd0349eda252a6a7a6d29a28912735290f4cd3f09745c0cfa2334d05993a573d84a35ff05)
(br 86
(k 8 14 0x83b4cf1091699765992f3512d4ba1627e977f90b08b59c3c4592e5dc1c69a1683b5c0ef55cfd2e41cef5d93323516ffaa8b323e77a5c0d33f4bbfc49c4c9632d4b834a45a707a29945d9a634d0f8390f598998ab9fbfd0908b3e90e399431573f4dc3d2e2ecd31a62acf15d97c87accaa1a687a3c137b79de97849272df096993720c4bbbe1e731064dcef56d2eff13f7fbc4da176ab3c423e0ed323e778878393f286794649ba26f17f877c653384a5e8a750106f12196cab878b3464598e60e65527f5d55c3ca1a2659956f13f89b07f18aac9593655c252e46426e53a3e7399aac3fcef99a5c23483898c2ebb193992e1d432d643a92e39d0d570f089cfdfe4dc89cfcac9214c5334387bc51623cab22c47c9c479569702aa7f95c1e1247d0b93842e6e831178ca9e1e7311e8fbc5a6a5)
(br 82
(br 142
(k 9 16 0x1deab13777c243fd2e2ad0b1179e9174dd07b7a5e134b0ff3f87f42e125081ad1a4bbfe4625e0b3f10b7793726e539deff4691f0a746bfd5614e41bfe0a4248d4146b9058faad4632c91a3228a5f82c7cef2568f88b2ae6e77bfd2f3321632d2e42485b04e61fe849fc598c139c2e963fe4632c7fb041fdfe23e664acb326edf098c842e7e1070b60d64599964792b2df5d39c2460d144ac9b32e12ff0a726c4fa0d82217372ba839fca60b271379f891127949fd66089cfe6e976584f1969709e4b87f54cdd1620ccb3047f11a27a2c459964da5d021376599c27b3b42ccb9bc248593d8283bcdd53329532175d8c9372a51a8b3983f9522c6cb26d2f3f0fe4bc2407d9b9cd064ba2d1e44c4feb65b0549fd434181fd1b658994e8b12e9b152538a9adb2dfe2044788329cce9108d2a90910659a273f1e827cfeba0f47722e278ee4fd1740a36727f14f5994e8988f2cca7ae919236728b0ce4cd3d848831dca7459cc468754da5c234ee398ce2cc772324d235160ff5d0ee1de930555419cd63fa367ea955c3c3f90f4187f35c43b2c2a61e839b8a11079c93e87a0c43d2247d2ecb10f65916a74089bc2453c9c55656a7c1d1f013f5d525532a75b85cdd065388b4a5970f3987322e1ce1ea75590b23254a0b1f13f8891b0703ecdd53399530f0cb42d221ad532747b4c548e643c9b07787aac20e1f0b338b32b685a0c42d6619d06a91fe20d1f858772cc9d9437fa2683879fc55936979f90b08329e660ef3744e7eff14b2b2bbcdc98d0eba20ca95667e2da5d6b21a6ba4d139af943aeab2aa9b4ee23f771598fcfea626c8329c41aa51b0f4591f13e9f91e8fc2da6f1)
(k 8 13 0x8325e86810739292724e73a689721e739e89721e8b9489712e8b1034592f3d7f9b45188f3fd16699f4958733fe1e212609a681938d343c41c9cba4ac94a6f0f07f41997273ea7c225fe47d27081c7d27479ff3d2e92520699a4f291fe22c733c64b4d1378f91f49d1e25dff3d3691f1fe8fccc5753d32ec7273eb0c8f88f3c64e21e399093f91725106458fe4cd3f3b8c113f419fe4f290419fcd393d34da40d4d13f4194645ca4fb0b15640c959573f22e6e49d337f840e9a20693d36bb3715d9389ba775126e418db4d81bfe3212b47dff333c40e627cfe839b91f78c9e6a2ac878834ed2b32e4f370ee4194e24e95d2cfe26d2e1573340d16ff9e89d9167fccc9da270f1ff032c64de7f272064fe4e40cdb3d20634e4e10689b04d311f9d88329ccb7fa268b2888334c7f94e8bb78593e85921e4733d76528d))
(k 8 13 0x35c4bc9d0929296a1e43e268493f6baac6b9224b440dae9191856e3e65c75134b84bcfd332270f1463f8d385c9e0e35c9b23e41c8326e4e23f036b90f89a4499a4e87c75832924e9f8c15b58640dae24f0727eaea5b131034fd4645b5cfa13f83a1f130c181b5c9da5641cc14d54d85c9d224fc8392f491173325a20c6ba8e7e5bcaec2d832701f4fe8b8388b2ae7e60c3e3a4fc3991655c8c27ce655b06133706ba273f41eda20c9b13d4da2617daf2325c5265b07488970972a6833f8ebc426c9591d78a2e7e1373f0c18ea132b12e8395660a2e6641c4da5c41907a5883959967f0d625d36c1939492262450650c304978ed6d134dcfe1e23e84a249707d132919ec8c6b8714db0606ff))))))))
(br 119
(br 90
(k 8 14 0x17681a1e85c8442d7681c944b61e4e8589db0b4468aaf22a28b21769116292526b150a590bb4a28fa34cb57713156968894dc26e429d112ab7692d1cc60cd48192d8388f2ae2b116288b11eaf21e4cdda21f0b529cc242ed448b142ced52c0c9aa9a88911968891a47122e859b4908e25976a5c8894b479571565844d2c4860e4d5133711644aac1d5da20eed398fa8f5dc249f94a80a228a8445da8929452d1e55c555e48c4788b4ea9447c560645582d72120db038884db0480a1341176426829920e9f92e20e4d9d4549f426e7e1b60e695dc465a0bb84c648f9414de069f89713d45a9576296a7113a0a6d832176bfc2972176852bb424683977214c9da529ce6e10f90bb487a7c76d042bc7190a028d479414042268208b81b2d1a32c8f11a895285292e8f14b52a7e830a332cd24688b32e828976c85fecd)
(br 98
(k 8 12 0x1731512d45452b3603332264059a52dfea340c528294e7092be224ed13336522944c94a4b5029107352a2c52abe3a49466d04264ae1b496a04d22bb4f14a26481a7c5617290a5274b99897114b491662ccd22754b5d4894122a42d9a5ddc5031d3c84e86d29ea54595e84a5b1105ccc62215e459b46586d204c145d3d1394c54228b214a91274af658b8c1ca54588b2bc5bd1545c1c57a2465916a540c751b0f040a94e62127fa76064542ce3b0f0c146c241944266a8ab051ab922a2350b81846c452522298c5488c761ea545834c749d12d475fe9913a4563aa508984a354623a89112ff056c2c87c7516a55d845d2b60a7e8d13112946a2e2a2964a29440a263b0f09d408c123a98c5c1c62a609130946cb55eab)
(k 9 15 0x1729e91140cd744d1a5345390b4584d84cd43691a3eca6324448d2ac42cfa1b51b29253131821b47d2228d45ae61e080c8d2e5792312e1029784c6666cb109509338caec22e2a42d1111a8111a91284e60e645a34b904ecdce6ab5489092240cf49fa669b26f194b9371cc812ad770f8ea94558a526a464ea52a847f9454589b16265294da97090a2d4aab2524a4b18c888c75298784754a42d228b55c5576ad13a22a9b60852c2484a4292c0c3fd078e8a548612bb09b7f84b9d5158488ac259611d3ac1d772d50829612971febb172486127fc0c4d484b051a182305464b9770921230573033ad045d884a26574753a25c45612c146cb55614a2963a27416666a584a5c4e885a77212173352abc3fd0922a7d509074555a244474ff9ba5c85aad4abb8c845522475094d84762b293ea849492e243298aab42452126ea13990b12250c7556a511a2e4ea13f2913a55c854a11b29094d3d1ab98ab061eed0b926e3a8a8a580854ae49b9989b5182e5164dcd515819414541964dc76027fccc8a89091622d1a40c74ca11b0708b80c74176ad7fd0452e0f170bb5693a40c24ea0b290a74a92527fa45db2d4b840c74ed2521941e48d36966265094bd563a505da7510245d7220532204ad1368ba9e911368d0da9090299948909228f2e5db151294085066e94b2c9b4c891275db2526e9490b09d8eb2cbb4889989b94c54266cb2eee31d1965dc9502424949448b9da651368d90a961ecd)))
(br 89
(br 135
(k 9 17 0x24244922ab2e40b7ab721a08978bc7490bb5ea47529282769733925c93c0e0a9d069242992048eaadea3d50512245d3455a2a45cf44960a9d1561eeab5493a45c754acb093c5e3224493bc62a4c49395d5269e2446975bc64a3d5251032d2768224481a04f14b42ba8b1e5e20539166d788cb5d48885d3d024cc541e23aa4478a94da1e452bc53b2594878956a50f15286d5ca2c9da4e22f4d4953d78a4424f2578a76221ea5ca74275724da7d0b11648d2492c0e0a4e541424a090b8484ea2e728adc430a2a810ad558fe1365ccc53a275021335b2527f48d745c93a0ca9122a79b884ca2c529727927442cf291ae88b22a30aac42ceb93a2a7940c5c458ad294b93c82adc47f408ada0447972409e52225a3ca0583498eb148b91712e3c5224ec95022b4a911740a5ac51562e4f31501b4a6329a4454895229e629a4574f2454ec962227e909d43c93ac503dde255a44ae88a9d3482aceb789fd5b141ad93f53ca7bdd574940c94242ab3a9212ad2540c24195222449d7894327b5b2e40cb5b0a932aae823ad5b2ade325156c5408244819b97279091a792156aaceb178e8409231d3c4204910fef11e63b370f2cb04ea0491559294c453ea65a66f113c8791473b914b78a793681226b63acfe5378c94205561571124a813cc254a244245721c489c853a970969d5524e8328eb1d48aaddacd)
(br 102
(k 8 12 0x4452513fa089d2053f1713b091224a4ed444ca15a6915a7547845ceb1d0eb112263d62e83bb53a11132b0c8ea8226e7f61aa49d40cb44fd0b7595f0755687f42d173f26e858a927683032168ea5a1ea750859964a629ea81a0bae2e29e872ce4acad89a9e8b22644d2bbf9110814ed069e7f21289a2e314752a6828f7baac80a164962e24e9f9ef2531461a4a8b99429f174864a9d8889292545e3a65027a6f9fc448a9d129858c383837a76222b711495358bb150244c9fc2d1d2228ed3c4f937859272961fcca558a7a048937c2c22e26f78ec5c0f3119391313f458f30794a4213793c2d110fe458f3179a8eb26e80c9c89bde3ac303fcfc4fe2eeb14fa38ff278895b0c327cee449fe0630c88a2c9aa249b7bc954af1)
(k 9 14 0x9fa07051829709160aac9b94681881b0cab2e5eea11da408f74794222b3d3b51d55852d873f08ea569fb0e0eeb0c30f29f9b83fb0e7f0308f11d5766e479fd872782820e6d459270f245c1dd6c3092cfc23c831fcdb2761c143ae2e9384594345d13286a7a6f0b3fb0e7e2273f29e7f7bc75e2a51031ee81aac97768752046f1da7f13294a3a3b4b98391332c4097cb98ba5c3ad038baadea35c6bbaca583fa845b13e9784932304df2704bc264e13eeb1fc78a2daf3f07f1be6e4967e2e4cb494a708f25d32538df7f93c0e0a9d2b4244a528d039388f7b89ca2aeb05cc5516282aec75d73f1322649f1bc7f40861a4499948eb1fd1e245721333f40c7587f3ae56819bd3b278287f42c98a165c9eb030a0c2c85a3d162066f4e941474feeb0eb53c96c4d1622eeb25b13478eb23aa53fbdd561b436a444967e8ba74186912764f050eb0eb3dd1e49cf74f9b52222e5b26c4967e8bbad3a8112761889186a79d6839ee694590b11eeb3dc7f2061fd0b9f9ee8b3695a1530b69f4084fc5ebb254ea95e2c5)))
(br 84
(br 102
(k 8 15 0x7d20c4e91d3d5fecb26a22c45cfe2a7aae4444b93591d23f411ee93a7c8ebfd064fd1f1eb1765841c443fd0699102469ea8f04fccb1d8088b8c32367e6588b2e5a971ee23d264ec76abd031331da3fd2cd62e6173f4187aa4a8126492a943d4a54f87acde7e3d62e971552963a222b98a9ea8d65c3c295fe57891bfcaf9f813fa7a2c99c2c75d04eb1112f1d3b48a9ea22a831dd1676a357223415f17468af43d33152567a846a3b1732a5c95887a648d3ba959608d32a5c1963a194f546bacaa888a2d0f328ed46a951eab0ff9086b1fe4ca0e2226491c443ace73710341852c851145bfcab6b838a6490a94879563fc7d1164b9c65622c97294cb116589089f888eba0a641b4899087188bb4a522280a351eb5)
(br 118
(k 7 11 0x2256a25ca541d039b84593341ad4a713f3593f25e56a17f85292e22b1f41d161dc4ba0c20d2e45c1e7f055cb0c53843e27154784b5ea8f11ea183aec1864ddea89454ee13e8794b37418c33d51553846aac9094a2ae2b0b6b8a7c7482abcd721e85bd4579116b9217aa249391f42dea97055abe3e25693a9f0b6bc548ea32112512364247c8c9133722b2b88a951ed3)
(br 86
(k 7 13 0xff08f88b5c759ae5c875b4d3234c69a3c759aef11a61a6d746ae62315085b4d32f508b7881d447a667ef15d856d4535e5a20c83a6290a23371d7013288fabceb35de29911f4dd2e25cebad8f16ba3441dd65c9373c4b96b9d5a71d)
(br 122
(k 8 15 0xdb050cb23ce2b1043e6e7fa0d9629b0b1258f93553616d34797210b9b887d6dfe55b2c90ae49b8811b498a426547972d38ea94081b4e3281528a69d69289fa3e2a96ad5624650f053c3d0740b4c2b685b2d2e43c8cc2da62269fa0543372324b942ff8e8539972741c5098665cdc65bfe0a7d262204a1828cb13f69a8420e87a65a7310ab6590769c863a58a7400fb1d85a1f374788ec1d156b9734f2d483a6a81a9da620ed346489a4235e7e29dd635ca781cdc9fa4229e06ff20a4851f69ae5863fc27eff8bc84909841dc7da794e25b351fe5c9571d8ba4493a1e26a81c8c9abad4e4658623296d342bd3f90cd62e81098c0c2b71d8bc3d4a4ad1747487cc5d68aac5968d)
(k 9 15 0x14ef10ca41de240ca77fb0c47d03788c33ae6e25681a248188b95badfecb089c544fe8689a6eeb3b9153ac75cfe9e11e35a5ca6bae56043619173f83ae44952b5792b7594e4ac45a57075c857a249728a7fbac7f92b4645061f2575c0d969d11234d1e32c13292c2da68f21e7888323da6b93695f43c20d0258c64fa41c7d1561944d78b5c69887cc54f55b2ca684fd16d778a1e4ad0769ae51a42c8d0f146812b35d36228d61ae4202c31fe8b4684f844cdd87110ee1f51eb18187fd349d1feb195b2e0a5252513f78d3d1908b4fe16a7a333709922c6b9fc1c48a629091588cac20de222f1f1e247d3c9891f419214451f2b11629e5323e170769ae48c88b5593f22c2669f99516b97891f46447cac9b9065c94f47c2c4194f479730769b5c2acff91898a430b099cde5711698ab2ca4951256d3342e9f373fc4cc843291b1787893c060a267111119988b3fdef2b022dc5022348358c5e32cb8ea941aeb1a6842cda8f5284447bac51ea53e835cc39f9a66d23444888b4d1ea50b16988b34d1e7d8a8cb29c8f0c3788cb2336d7f9b44fd031131fb6820dfecb52a349592b9b91327e95bad1e4ad3f7f9f60a2ac8f11a589f48394e1127d65bfc12e9fcdcff65b0c7f88f27f4508d449f622504ff2234583b5e5ab5)))))
(br 129
(br 64
(k 9 15 0x35c838d78fc6430e3e30e0e42c5b22daed30fa9ea86839d70f0de4249393d9ba9cda3e88b29c425064d8d3539b4699f5621f6161ae22dd6b11d67f9aec10d353a944b8d35389fb5ca1a4695bfd1f45ae47f81fe931169f95ae5af094689b29c22c9b378a769b5c8491f13f236b88d2123ec8dfe2c445a7d4a4dd2711aa0a7aff1419ea4b0f0b69f75b2d3b0521e55884a7cc3698b182865c3c41c6485c1427ccb4797253b4ca1368b127ea1041d3632c114ad33e82c68222e2ecb0d741e1228682d32322831f69b0d1a1362ad4f0509fd05ae2ad4ed328248d5624f055052e14e8bd051acb4ebd422ca727c992e9250759e54e495372944449cff2baf541c64495363d4834fc147f9863fd073ad4e2173310f75c94c34d8aec65072ba5364a9b52bc4da3046514a4a583191224586714a8b4fc14fa494495d614eeb8caac1964dd35d63ae7af124e1bd3f054e8ae9868bc65151d621eeb538eb8b8eb3c58621eeb8a88ba2c9d7aca49ec443ae2e1eea71eb17918eb3d4aebfe323ac5393675a4422e6e8fa95e33504da748b5384ec9ceb222ff99c151ac510144517528d78a84dd05ea212d722e52b2c9b9a8c504cd1b1165a94f520e47885a65064dc5423c8313d5354175b2c88a829b3cc961e0bf4123446b2c46a6c8fc544dbac4191e4aca9cf59643d36a55588909f6293307094c1d1699986a50c34458b3d137758c59e91247d373509b918d713acb26dd64488f2249b52c95e2cd)
(br 54
(br 130
(k 9 13 0x1a6a70eb1236147cac4981830b4fb15062ed4e16ca69870b0a12d67ebb21661bad1f3709d4f85a93a30d434d294eb47b2c9b8609773714acb93892c2c8d26c3c6862c48d9ba9c4f64e9b89d92b2dd6050d664b377ac3c6090b6997612941c2cbb32d4a0b59f9832927e4ebc53632c9fd645d99613f47ad465a94c1accdc4794e4d84d96b3f306b3296188322cbb18a50ca442c8b142bb26e7e8f14e4da75eb1f14a27c4d95d6a29cc30ca52d751a073196ba84a3427ce6b52966e26ea513788ad51e48d1f1169fad4a57892326f194948fa522d49bd749bc26324fe4b7f4eb5c425365389b4f8d70e645a9c4693347eda11ab53b6b653a6d82284488fa8fa7c9b21e918b527e6ea75d82ee6e0f35b4de571127a2848da894a4b93511246d05831f618a5052d76232b05d5091a275d61633d52c9c4194b1f04ccf4b54693d58c8d96ff)
(br 118
(k 7 11 0x658bb30e5290a944897232e133524261976f51872525232d1f7f8cd3d4c229c485fecba59092127aa0c7f976a70b64588b619215da3c909271ff1784b2e6eb510629d1690883668a71428f5d88aa43430cd94c1d1f495370f186849377a90923ef54188fbd4bb538989ea9d6585ac245d8a15ab0c29a98cde16275968790b8fbd465a56445219b91f1eb3798a951ed3)
(k 9 16 0x8bc6430453bc51a61ca47884ce9aff5a9195290f4ecff1ff174251b1107326d3b42448bfc26f5d26e6275a124243dd22a77fa3632136c1213115a84d92311116658eb538ff3dd1f4da3447885c5c9da2d0622d4e47d36a578cd409b88a358a1ae41a7c3c5364459647a649087ba7e8326e5220c8f24687a6e228d5a84191e90ad44193765a430f5290935ccb26c3fcd750d1f0cb91cde4235d434ac4191f3788ad4459068f8b522dae22cc36588fa6e8f0ee44b2d3220d4a3dd3f1331f4dbc66acd029c8f69996a59389ba3ccb8488f27e5061ecb758a13c49b132284f14dd4a8f61854d3b4d08f5293f94a842966e47c444eac445a7e4e94af16b8244b97896b1111e137314461e176759dc8313e61a6de2a5628f12d423d6a0eb659dc891273dd1f9aa6de29908f5a8759767726de2a566c941a73546a2220f1918641d4ad31d666c3ea61a70716a29445ab5a6d70c5758eb106cd83c3e5235d1f04594e8d888a56588d66c3c2c5961871f95845d660e42cb156b4d73150288c2ad6991730d4208f5da846588f94ad423ead4793a21690a3e8f9a853a74ad94b4d322e422d098ca44c1085cdd9661a5c11e9f15998a1292c2c47b0e6e29c831168592149d968fa988f23e9393e61a9e525cb4cb6982b51063fcb94a5174f8496b29acdcb91a7298588f61a854a244a116a4dc8fb4d8646445c8e2f2923211665c5d099190969cd45c8c250d051af5)))
(br 79
(br 154
(k 8 13 0xbb053c4479095088f2646908f35d325d9ead44194e314837f90522cb5478d77888916a6913753883284b57f9721a682a2cb5479767aa50f51ea4d9cc8f182ff182b9508ff30c60a6d6aed0ff84909182ff769ea23c222c382bfcf152875a3ca71829b5a8f50779b9cc8f2624dd4af1109418b53053665bfd8a3b4f50eb4fe229195d938c122e3f05039b5e47155ca3422cb56288b1319b94a13230c7dea6b9cda6ad08b419363fd964248b5c82f94a8326c75a3d6a49c52a7e45d16d714a44cdc46846a6e464488924a9b52c7de2cd)
(br 144
(k 7 10 0x23cf1a6a946b8b9568a105d16a7d45a3cb952c543e95a4e8ff23cb92751a2ec4693b232d4d394bd413acb13b0f46844a95e23fc8f0a54193647a2d6acd053b068249c7a9871f6984dc7d43878f5225310bb7ab044597665a966eed)
(k 9 15 0x3fe2f110a50b58bc467acd0992c45aa966e16b197f972f51a7150795a8c53e8b93c51a3ac7717c7d196894ec14848d32d62213a60c9d1f82a2aed252236222c4a592894a945aac42d652a0a35ea4048792578c459a2d4529625c8b15a9f45aa344794e50452c95ae65a760a494479254c53ad325694ad44a64e4a5418fc15da4a511222cd09d2d4cd948ff23d295288cad562f5095c452923ef56996aed14a1e56a24e8fa95da2d4a28bb9ba9475ac4fa2e4b54688f1d6a71434ae12d712776b2d3b05b89645684ec956a09d34e62f50f16685a9e2eb4ec95154c82747d8cbd42d4fb155893145426e52b5768a723cd73141c58224a5d75a748a89fc95431af2b759f60a28420c8f6996a789a42f90f414f13b8ed33492975067924a3c9a65a9422232b829f54a2d4c516af504793a20c47d366f197a87934c5391e912c51192a9410647b4d4a5abb42c4fa16a37bac4bac53a468a72328fb0434c833eac492a4e95c454b052c841ad456b4c46a0e608c529c8352cdc8c9115a846b060aff115223258788fa360ab90cb76a4a196eb82a7482832dd69d2964af122d740fa29cd726ce6479e2b5928698a587a3cb9046b5da69186296a46a6cad41e1f298a8cb1624c52552c3c2655a52b4c568e22c4fab528227f2334e528d7a8b516a991015a8617a9298aa344a426cf32578a959a0bb94a94454fa5298266c3c938c17a98623d4ad308f9392b8a838bd4c33349b94ad5da197231234954a4551a1d6572e4fb3f03eb2dd70f14a42646ff01a6733ead5ae7f87d1364b9168d5c87fcac9b52c7e0b49)))
(br 69
(k 9 16 0x4d9ef0714a334ad295e24153ad70eb9b82b48d415d615a44911486be419944495af152cddae1af291a69d1294859af1839fc828b5415d60fec320b0b5284654b2b7b8c314a4ec64264a55a9e2d729a4b96335c4b94d5ab0d4a0cd92a6a9924219b3578a945aac5d7378b8889e28cccc455a72b0c35ac8416b15958cd90d7e0e8f02d492bc5d68f9ba560f192c446184ead5d717658f50f1669db111a715839154153522b2949478ccc132b5274ae22a88ad6668f2828889d24a8a92588a95a682925789fdaf3f17212176a966e11b114a4ed149949731583865a0e4a55b150991828d4d8a6d7488a350b52b166224a29d079490b4de0ac512962a2a50c58e533782b2dd60a52c63290cdc2748d90c1c264b1162a52e8a52c4fa468b1505314853acb7ac3c48e120cb2b66e95a962214a75cdc5596b2b9093743c196b5958c19bc85da48d3143c43d4a256ed60935133410a565a364721097588a732c835291b197a8cb1d71109d2354e08d1f5633d65c8c0fab52949d1968d9bc642c59632e321968d276232b82bfc929ea1eb413147aa74a0ab491a82cd4c8c545490a9a2e461a0bd51a4542b52e4688ad7449536595abd562247254545264a23e2a5c41f66f5d8c8ff90d34485ea2c466bc64b290d716b5992a2a465217ac5c7a95d5264a48c8ac3c8ab4cf1ac8aebd4cd24a669e48d01f5075d7ac669b315282ead4988d3464f14c462c2c34d1ec32ea9452852c6616a0ab49194aa09415a889295e2cd17226cc3629151e2a5668cd7aa366a112c316a5d172589f4305fe7aa343e860bfcf5469860a30490ad430ccd3d56b4143c12c4c61646a82737a986d3172588b9608c130c15db1f)
(k 9 15 0x5c9564fd1f4691f8c8cb2acb93ae1e21ebb1aed356c543c45c9f6164fc95bfc1fcba1e4fb370fb1f6185094a7f14a75887a3f153ad7269a444dcff84986c146885bac448cb7598245109469122c54a29d821bca727ed711acb759653b05156304ba0609775d4866ea134cfa156bb0914cb4d5a284b109fc5d9669a451a2c4495d7051174251a1d66f829646991a2acd394c853af515a14eff52898a74ff20c42d4a49cff3ad33294461e1095693b1109d8594e2248aa50795693a995589aa95e224aeb3fc3ad3b0b14a4ae7e0a58c9e5fe0893ea463ec382830557151e24552260878b0cf52cca48ac44424b929478bad3a42d2b22a9b21e9ba56eb489830507952932539013c58615675cde124dc3c5973f24e4d9871f119ae8eb48e12ff4887fc25833546b14469327583cc5c6f22290a654a2748d1258fa64eba084ec444cd364ea3475a0e454eb65a6441d3732e229093732e4aa58789289d30e0f111869aa3427ecb9aa4a990f24a5214c9864dd1f9a835dd65d9a4c392a95e2cd2165d8306831f1823043d58321a0bfd561962ecb2a530495996ff27e172832ac234e69b60c7e0a22432e4f5f1967a9873f10b0e6ab7a9871f6989b0bb838bb60c9c8fa2a9284eb0642f53fe1eed)))))
(br 79
(br 144
(k 9 14 0x1d642dae756983c63e21ea7758a76bb4e2aad08a9f4d722b1d4243abfd421296bc555a12e6bc953aed15a7f9074b4e65789d0fa40ae425a3fe8284a0ceaad4b9552473521f15468b91074d9ae35d07aa91723e83d155a752232578b3415ecb20ecd469272e45c9414eb2d2e2bceb094c1c8f8ed9b93748d4183bfcfabb50876c9da62b425d06cd1a665a746589b2b6cb66a342ee6e838609724ed6d4e12e9d65c745d89dad982ed87bd43f8cb4b883c74ed5d865976a10cb7a99b171427a8ad66c264623e9b8bb7fcd49b94b26ea17fbb63222eb91ea8a9daa726e474ed2854ebb09bc2506cd08b5c9ea8e8aaa04891128d66b2e1e35c8fa1ea71ae6594f1d3d48fa6e47d3756876c64f52b54e731961d70f53a748c93a8f698539b5552b46b8772b66f1d22e61b34444da26c8966c95e2a507aa6494a94848737a9feed418ff264a6a7aa58387ac540e630a0cea07387a4e22dfe834cb355a07352b4c3e8ff52aed4e2b47d107a58f13fe7685a0c788f18a93f839823c4a71f54a8b6b90b1165dc1d0f0bb8f923938cd879cc2358220f2d3b576ff0da46883a659af14d884b0cd725276bd4cd1165d8cd8784ad0b93b5da71524e0949767a96a65115d8bb1165da659b072951eb5)
(br 154
(br 127
(k 8 13 0x29c60c24578c17592eb93d425cbb50832e7ea123e49d36c146bb4212b99188eb2c9ea228bcdc91c7de2cd11166ab44887f132a32bd0614e8fa5629cc3659fcc110941a8c4193665abc23283959234dbdd1ac502863aa745c519018e99b099186194b53bdc6098b098c81773793a9c4ac6347e4ec316f3691a9ec260a47d371734f29cc319a26f4b62c5de2a50a5202eb478bb538304e28096c4591b234d9172123499b2325c66a9506b5)
(k 9 16 0x848b98aabc1728d8288f5abac88a128ab4c6696a3c484a34b5759153c5a7232964662a234b57582699715698f52d4ad9bc2c53841c6616202a53350926c295a68f95bdc3f905445d634cb55d84b4e642d114251eb511a88a16f121705203234d852c94b52134b08d2960a335e23056a6b0b557a6c78a0a2b5a65abac4694a5a8a52d4ad69c2dae23478b34828c32bde2c50af828a769a959615a52a0c52a0429488bad6a2b485a94809117594ab569a3c529da2bcc146ae6562945a97665c142358a30c5d9a6a752865bc59a2956a2d4d356c442b5069d8a50b59eb046095a16a52b067b4b358a50fe20a8d314b5294d6c19585cb34a5658cd102a511eb55dc241e2c3424b5528f52b47a98a5699a890d36196a44612a5a6a622d45aaec668d3568977aa0c529eacb9f8a52d4529da5a98a172ed295ea8360c2e6f270f5509ae538c114a25ca556b4d2d9b87aa6ea511ac5196cd4086ba4e7b9d6b54782028d2b62a66c8d722171d2d43adaecd315e3170c1619ae15ec53047325cbb7a8b52b6021da305ea5acdc7694a5a852a0d5ad30a55ac44568a55ac046285d93641b14b99f8b94b8812164dca446ae58229c2e8dac311eb5102af52c164e4645a95ad315a5ac05ee3b51948c5290156b4c5298a66a04295a68f0609ae8d11aed82ae62a1aeb92d424e6d4895e5c87ba6c8aa62af2e51ac518a5c826d16c5468d32ed0b8ea9441ac69b92e22ec50f29b528cb2e452912c585b35e31f))
(br 139
(k 9 16 0x334085c9d966bb4d3a43d7232c65a5c6bbc59b25088b2e1e1970f3c64a14e6593d848a77b8eb32e4f191276b99627a29ce73784b4c4794e20494ab648a344896256d03191224ba85970f10b4fe3e2033f6b93f43c87d2c699870b9bbc63a24f1943c9b94e32ca74eb4ddaa5083a954214e42daed35690f1ae50d3d53b4ccd4090f4789727a8d2b446b3411acd65c3d7235c85cc46bab5e3150eb83878b0cff41835b355a3fceb538732bc35906a30849fc9d95a16d30c1969e23c62a8b0fa4e9e2eb6b8eb0ed264a54589ea5a92c45d6cd47ad48a8af9684b88f5aa2c9bc2ccb9f85cd04ff42c4bb2e4e25c5ca8447ad5d629c4b8813348eae4a09029d46b2e1ef50a57f95e1468922260a94818c8359fea33dc52dfe32d5e23c41bfdee29ccb93c641fcaf419162e4ff16c93889668b69d22c85abd970f468f53fc45a3d6a20e2e483b34ff30eb66b42c41d5e61a2de2c5)
(k 9 15 0xa514acd21217309212ff7bb1483a12f5253150cb3b54a7aa2a32d8a10962bfc28caf6287f1e4af5298327060c758af741c644ca124465a454f5212cd5c91505324d3a5cc9d96970c326f0924e7bc95155288c8978494a92a2b273ddda0a560c9caf3adeaa11d652c83baca0a1680885b0484a5a62c1e6f2739849caf83b14d74e8eb2b438b14d712d80a469b19a62a0dfe45452e2a52c9cf72128a86d888a58b71166bad1eb5076a12b951845572a36b8af17222ab957b5c5be3a888c125e12ffa588f27435911618af1067f62bfc358fe4b86b1fdaf0910242cc54783eb1430435b5d168d1164bbb573159f8b518a5ca2a4b9f44ba742c439a84fa3ca94628c5225fe1e4af0af46c55724e86b26c4dd8a732744e8a686bae9cd1ab9609141e49d838399e54a13a6f2d439a0d8207d4eb2d2e5916f29b0b6091e12ecb4e8970c149cdc8332dfe6d035ae44d88d5c90709608a56586f12557a0d8a819388f07d4eb2cb91865cc1c2d536285865c845a349d65bfc2949d6587922c57a1245a3492a4e9d5cb5dd70507a96a5296c80bad1e275962b48313acb088bad6a8f498830a50da5296c934eb2c3d55a262f54e96a2749152a3e1625ab53d4224b52943b54acb93c14408f52951f158f8ad2d476a4a84a94212eb5a92523b0952a3dee3d52515a529275ac447688d3b5ea23d6b090a540a523aca54786d224c10e6eb09365c9d3b05196304b12068a0ff3f94c55aed3))))
(br 139
(br 64
(k 9 16 0x21e53c9fa67077883fc1c21285abe568323e83ae420d6261a16d723ea788d8388d2c4c39ea9da64fd333ac32d2ea114e2bd065092e29d822acaf08d459ad97190ab5393d15e4b9944ba84a181aee2459e857d6e928d0e61cc8d274d71965c3c42d2b419561153fa84836b86ba2c95c2c47e16431aeab5c93d1167595719273075388d2849ea16651539ca1253e1f1965b4c44d1e3ad4e1128b6b88329da6f18ea9429d824b89fa5caf508ab085c75970f0eb61a8443d27a69278ec654a0a587b2c0be7da0a5ca14e8528a775839a2aaf508b94bb0c9fa4e1d6b196852d2452d344ed061ecb46bd45287ab2d2e12e7a88ea354acb879351321d645b0d4a8f7889708d42e1ea51158e832c7522468329e31d2354a8f0eba089711a23e82eb9a90f11eeb7aa2ab955b342955e116475d6a70cda0b2c3063a939fe32d5e838788b0f722665bae7293c6422ccd65c3c24ca5ab67f7583fbad16a712d899fe7a8cb939d60a535a2d9a9d15b6588f44ca6ab6830c2cb8cabd1a24441a3430c48a35d6a70cd4592575a741d68b9a8af22a8ba9889abc8b8588b26e8aa34cd61a95e22268b03069ea51195291260a1e3a25b157a8cb66866ca511183411831d7fc3c224c17f9721fe9aa340d739576331d52847a959af72969c89d0c28d969e243cf152841c7446cb5822348323e2aaf0c26692d2744ed048a8a58c9ea8d2329bc754e4949cc74a091b2d89bad56c5)
(k 9 18 0xcb878cb0f283a9c5891f29d82b969834cd33925c3dd0f34d969108d34d96b10d32ad4ec18c846ae44748d1d6a7ae5970f15610b6b9b48fa1e7d21e29d1f35e22589828d5cb4e2aa50eb12e75cd435e4248962a5698529d611b296b846aac46b5d72d38aab4295829683dce63fd1a4ba963222aa7878a732c539971d14e39c2429e2a4e8225571552b5da6ed0c1294ada582c54acb8793f3ac7352c3aca539c3d1546852b055614a8f2e49b91e43d3a23572cb4bbd411d2651e2957279879234b50f45499a7e8786175cdc20e2954f4f25b1327a748a911474f53051587ae51a23a89b045c9d63ac8ca951e0f2a55393c29d13759843ca5a2e48321e75a9d1b1555b1420238a74d65c89d3fd962e43293a5cb2c444d2568754ca3d2e3ac758a53ad5ad714a758991d69196875113494f575a66828f55b3411aa3264899d69d628f544cc33fd0645473183130a50e73787bd4948b19bbac76bfd4e41c893044e95a4494e4f20e609d6579cc2255715089294ca2b489295fe55b35ae43c66c44879d6732327a899294cb291ae3b4d78f8f53ae1e9d1ea2953f768a566bfd961ae66a644cc2c52899915a5cf52d26e3fb3532c31250faf53b6921d47d8aac51eb506d2346189aae51ad71139fa96a794e1dd4f5c8aea9a539e49fae4896bc754a29a8f5a834d4b1d172759af155693522648448626a58eab41d66534892ad5322271d4d4ea494a5a4ac32271d52a3c448449a48d13544c754a8390775b5d9a2b41b49d334d3111133360e4a4619734f8a8a0a2b0744dd68d0a6d74d21b58629a6942c83b0c94a362a1d6a7a34c323f0b9aa958af1))
(k 9 16 0x1fe83a34878ff46bb44b84ddd68f5591f42c65a26ff0eb0778832aacf11568d5cb34608cb4b90708f7f9555160e972ac19689bfd07aaa4af1669071a623cb932d2f412267fa1eed23434e0e25dfe1967325e1f1d7aa7420e89984b942c558b96ba13111723fd9b412aaa292b558ab9993744c95a26ff1a707a08eb1fef127e2e60ed36bc74ea22b0f1ea6bb4dda47c558ed7f91d3b61f1312e78c1c146263fd5626e899d5e2cd11f7a88ec1dd642d076bb4d323d4b920e9f93787bad1aad1fe26d86455ae41d9a334ad136659b44e95a3fd9a890cb878cb7fc8c899062b5eb0721691834aec5d95af53360e19b078aca432a7a36909568ff66a468acd53219a9b29c7a9237fa2acb1fec146839889bfd768914e65a272322665a5c6b89b23c7d6187d1a577070ea1f49d9fc946bc5415a974563e6b84d91e56a64479c60ecd8888fa1e1971f4adfe8911e32d2e1869713744dfecd44cfc8fa1f151fe1eb1f8787ac3cff53b05dab511927ef189a164642e51e65b4c47626f17b811ed74194e5cb4d192662b67ef108f5a8c327f0b78b3446986f50fe20cb929c53975a71d8390117666c4435cc38ab4c8a9db1908d8a81a68b114d59af18f92326ea5ad519246296d723c4dd86895a90120e8344de2cd033ad66e09e5d9a420d866594632ed0bb809d64cc5d9e4334d24089b60a36464dc4fe031378c75fe53483842e76b927711a199689c54f520ea1972576264dc8ad0c8d3c54e5748d65c7428673305064ed3709d9da3b435387d50cc189bb61ea5)))))))))
(br 107
(br 94
(br 130
(br 129
(k 8 14 0x990659b9fe5c91ea512b3f87d2e63e47e169724e9b91e24a8cd2d3748c1fcf6495d66fa789ac8c4ecd64dd17197f8ad9ac4e9ec8b8fa9c60a468f8b91fc8fa4a9185cbac8b889c491a369e08b8da473747d1248d1f16a41c6c8d9d660c9c9288b9b9122754e275067f2369192388a367a47c45983350fa237114a9fc529830b095608951f4b988a34889c656294538fa514ff275272308b538a541b06329f0e21c4be2049d14eafc648d93a71378792e44e972714f82c64e9d1199e8eb42e4e296233713a1a53e3454b1b3facc9ea36058d45fe4ea9e465148d9117fa56561bca2c8c3792e3fe46a713e48dfe838c89513a389075127e52a2e3e20c6f25c91c6e4a9b)
(br 117
(k 8 12 0x22c97aac41956af29c91a7c9f92ba2a6e48c9fc6ea27f23a8da224449f222ab9f88b24c9f95a3457ca0abd3f12e25cb95788955cbe2627e464bc5594e2355e4fdbe373525e4965627eab092a8d164625e9aa1453c80a4a38cfea3398da6c558b912e77a2a124de3a29f394de3625e9b09b208b60e2af55d3e4b0b0b5a29250deb58d86f4e82f9e4972d446e5e4765613a9b25ea66f5989520c1be9e4f52b5a86f20e4b1b16a1c64a9d2e53e2cc4969f53106399724ea7d4f27)
(br 147
(k 8 12 0x839fa469b29c29ea737acc5894a18d4e4d492cac4e89d41cfd3648c24cfc379da918c152a753e294811354f837a7d8253c6c5a8609be569d599fc4bd4e1a3354f837a6c418dea70939b84aa6cde34646216d141a7d82730813d885a05061bca705753c6c37a022d4a738a743794eb909b4092b1bd322756a2967b24a9ac6d4f695986f04dd4d4e8116a1124aaccde29cb5425071b6084e9bcb90de42d07538383fad42748d2d9ec8d89d46d6a9b24a1c50227d721c51e162b53b53a839fabc13e599fc4e9ec274b94f9ae961664ec4c17cd649cdc4ec9430e7e8495e30d1ab995827e4a4963f532a6890c39ad845c884986b9b4937255832b272172eda0c1e162bcc110b47d2a53d148f06f4a94e9295380a753697)
(k 9 15 0x9f2cd2b0a71f6264de3a8d1025593e50d2b4ddfe4dc9bc651309f49cac4f92b7fc8d1a4dd2b3f92f85c2427566404b7c448f11a9d4f91f235562569f1069b2ae1204acd19b9a5663fd2b618f67f08f3fd86475564592b1ec8b2ae128d1564e92584a6d2f3f11360844e6a4dcfd1e4ad3f4e84691138cfd5605fa3cac22e570b2cc97a5689b041ec8b2ae265156f95cfe12af046abc46a7e7e0959aa7ca76084694f3514f1913f0b28e0b6c11c66a18259d1c4bd66a78c9491833585abc9f94e2949aa56c11ec9fa0d3e13ec126a95a945894a20c714d53f3f6192b28f3526b3f599fe962cca7a7e9b29c2cca5979fe47a7e30ad4102b3a4a6a1664d8a51f53f519f9fc4d50b4092f5994f13653bfd8214452b04469c5359fa2c42d024047114e815992f53d82564a51f492cd67eaf9c85253f41a7c14c5b4f94e4fd06c31494fd069b0de4f86fa3a9e9facc5386514a5b20c345fe9fc8d364fc80a955653c9d8ab1bea32f136274ff3f5999c3450bbb837cbd662cc9b26aa713641a7d8213e8d1069b9fa2d0a1069b1379aa9c37aac9a93553858d25354d87f345194d53f2315e1a2834f9191069bcd54e48c834db04e71b))))
(br 90
(br 146
(k 8 14 0x15eb314193a748f2ac4668e4649ba689b2666a09b9fd1c4b87b26e4f4d137235888d9eceb48c1ed2e919d6a713ab32ac59a5a216469b68c245289b9aa9a56523589592952313ab32469b6884b92c8d93a47cef219bc7588f2752e0694e9fcef59974549de4dc8e83031a21de3face822ac274feb33aca0a5e8e48426d9b41166d19a91915619d1ed152c2c4f95e3aca5538a5478759c55646c7d25c9b9de3f90646d66999e91b2162ce374113f8dc8d37012464cd274b893a7dd6206a529c9f25622ce6971324bace6e1873720693a7e7b0c39ba9499a4e8592b1372742ea6216c39ba5d1e1363d8ea4595f3f0a94bccc858e2548309ec9fa46854dbdc3895248d1f0f73f4dbad5711)
(br 150
(k 8 13 0x6125ca946413697908d127b2147c1c5884d94e7325d820fa46d069f1074f9524ad2ec30712a512ab13383a6e42ff14e5991b4d822dff132a677c6c8dd04fa157130b3a99df1b0a9558b38dd059b011162cc8b3f891c04b130455b451a778c1242a6982af3ace6135a5a567f0d23aa469b0c13466a91a34609a2ef113349826892b58c652e1372113701156d1668c1344589824ad664acf6345369d09b80895a5c536a67b589a28f93c244ad365493f4ad379384515c9f778ef0f73f41c7312a224ef3aa5c8392e54cc344aa4759664492a3291b16d1e12f533bce727a288912b4688da1a6a4adde9712b47c9e1213e4d984919d6730759cd3e4d87b1014dcfd0747c9c538634fd364f90747aa43bce64adfe30c7b47a5cfa1ec254959c51aab0714aacc8d93f5591e9b11a3c883405373e8614aa7d9b11)
(k 9 15 0x41c52c2cff26693a3e2b69f918a79a29f9bc448d88f9389b2ac55cdda241c4dc0cff9083ea7c8da6c46d3689808ab1572311b3788cf48f88fc6d3723e0614e26c9f91cf46191655cddfe1ff4b11e55cfd238989b927898ab52d378b8ff2ae475909fcdd1e1d6579ee89559333ddfea5808b3224eb47c899062649a4ab34559865992e12ab3668c352cde220652352e16c6f2569744a3c898b3958b30dea706559a0e7b1b13f23c89a569744aac2ad122ad6650c3fd133d908ff08d559fe898093f44d8229c4a91a9f1121ed1aab68d2c8d89b7f95723045a65664bd0b0ca9ea56c34b847cf52b1664ab453e46c8b3ad4e4f49523446a255737848a9052d16ff2ad3b53a242ad1254c8c2d34544c44918b3889c49196646c4d91ef75287fbdc7f9a52ed10834f94e4d8a725d124684dbfd4ac18ccd426c9d34883db5621e49189b136ef8d89b93a24419324a9190cb454f50ab18489d23c54aac328795589f2648f29c9b132b313689208a723c53861cdcfe8926ca30914344889ad91b59889a595d0e34d8cc2c9ba4630cfe186895493648ca525e32ff9092748c27ec34b8e73725641e4e29b274ce3222c99a4ec39ba3c9f88cc7d237b88927b3748d1999aac598ef44a462266e11252aa420ca752c9eaa2151910aef9ec6e22ed)))
(br 85
(br 150
(k 8 12 0x13f1175a6c3d9ee345d68d0a9a6cef8089fa6d197b87111b4b335d69d13f7fa22222959a8b30e288a26323fd111ec4066a4fc9f88bad1a8b038a0d3a1d73546888a3430bbc40511389094dbad2a1114188d89845c44e24d4849173f8090977994444e29544abc44cea2247503dcfe124ad3f88a553614e29d631d0d18ec4c89868c8d2a3466b0927e476aa48d2a22709116194c31d9ac04328619a879184cd13f30c252b1146844e822548e995a30923b0103ac747b2367f1177a5c4191a4b88990199a2e25d8627f1d4c516652621ee538e9d512a9)
(br 140
(k 8 11 0x10b0851d66a08523d7cef9292529c49cde3b091da8881c88154a3c23d531152852a8b1f25f0b26a92c252f3314a928a5768a2cc41528385a966612e6584abc288a510a29e6a5990b29d4a5145885a955e48cb3102a50f65988352a14ce30c76a4b2308192a95531b22252913959230ab5514e89a2244d02a5768892cc972944ba3c2966f91c4c5292e48d0aa70a991966719a84d93f2311e4ad369724288a940e2854face4af7)
(k 9 14 0x42c475528911d80a2285a9411e6526a8ea255246cfc9a8a91da9ac2d165990b52c6c42e3a22c8eaa66a2248f11f0b5290b59bdc84935889092573327f4313f84cd63a24a6523c8ea25520eb1d495de4748ea4af72573385a5c8e935125474dea923a9aa360209e2fcd6122133547422da32585bac9f9d613544c7525548225524dc7424a9acfe3e23e9fcd626eb1358f844aa49b27f358ebdc5253f4d9255492577c6e02474b19124fdd63accd8d844c74cd7bcd41d71b23ef7428f74b9252555e9b08b8d95e475ee0b9514cb3324af74b88fa7f1d0af1bca73529e4dc95d6a904aa255eef8891d09bcad134b9137584bcde7f3525e95875a6a7313575a1459b36369b15e2564fe6b134752eef8482149545c44428a2994750ef8d9d67ba16231d0b38d895a5cb37b94f34468a6dd72506157854c6e6259892a26f725e1032f47c252e13ea7a5e8b25ea79842255f1308d45b45d735266848f72bc8fd364209b4b966f792833c6e62ed85d043b44dc96a23fe6a23b1124b01778235ff3513646aa4ce09fa6c8d8093f2a48d88ccc27f3546c252e4fd2525c4fc9f4d91acd23a92aa44da3a92a6a4967f0113f9284fa5e6b0975866c052512e4450142d444263a8d2827689b92aa444d09405410a780a128d429012128d4b94127c8d54cd5ef23)))
(br 140
(k 9 15 0x4ccf716260cb430ca77f9318890726629def533fe3b550849170313e22d4e5494b57c6e621ee8da9e462068da7caf60cd48f91e5491f4d94e2cc8f2744253673938479fea51352963e14b0b77923295fe9b0a547a3e275de59c7f14a8b7fa9c29484a75deb3085295da928a5109b7a14504c39894aa99aa7e362a44f94ac10854fc244dcc19da9c53845d3747d0b3130454a953e59a2c4f89f9189d13aa71115493a9f5289f102a509652a75672581824d0254883a068a551da46e6a22e8a5998222ced5160e6502a6173349d1e216814e8ed44636a557a0c13aed3fe6244cef8e933153849de3bc7bb0dff2d2669687f93b3176d54ea2748f083a89167bbfc9b9111ee81a99ff1d428289028b17d2b3bc7fa22204b113345c44d18e99499858bfd8622753266d13be3a75a28d14453314e22e2260bdc2727ba3cff2887ba3c9d06d7bbfda249d334e43d936f740bb54a0f742912b3098a2d5228aad3a9cc116a7428ea3dcd1529528f0579df0b998a708bafc4dee5b445d16062272f3bca7116af84a04688ea30e56294754d895d350314a5494f4b45bfe6a1a258acca087d889627312d18685589522a5111eed152a3c2ce568591626d3340d09139425df0ba98f75bc81a167bd7c84bbc89a5651e16afa2a040834d348a72ccb1a5e9b4087bc2d0311e59937095884f90226d63091df0368a764a97)
(k 8 15 0x26b031fe5cbdc84884cd6067b9cc96a3a9ac6c406365cbac46ceb236ef8e880a12899a28523a5caa66aa712d475358d9090852d8ea7bc75fe9b1d63d829def11287094d90313e77c45093990319484a072b3ae6e3b426ca93be8b1d256548afc0d3677c953a030a7e133513ea923488bbd7216ca89de2129f2366a6b046cd6122123be66758ea6dfe256a907f23aef848ef88acc25e9b25eef848a9c9cef889010954f9df09257119b9cc26d3549cef12b589d46892758a56121d4958387795258d6458bb497a7f358987b1528b2663aa6c9b8ea4acae228f1a2484752560e255258093f4ac92a57272344a83aac64a9b202609a2ef84a7477889b0cb630e562b48e8a788a343e95a20ccaa9458ef24288a547b8ef2c490ab666754dbfe5a97)))))
(br 102
(br 85
(k 9 15 0x1da22a3dad6233f2224a96668a5c34622eb09588abc7895e28478ae495ad51615f2b3d52a4fd6668cd40814bbb6123b62a45457cb62215f11a188b12e3dad42962284a2aaf9a891c2425d2b1104ac46bf150973ae222bd3f1725125e13354f87aa541ac739a91545ae426a9eae622eb12b3d52a4d47aa04f62232d8a94aaf8b8ff11346e7e9192f0927a13f5f96c45a28d27e57909444af9588aabcf7222eb4f847dd71168884a22f722280c6d669b01debf1d89852c851d7f941065408ea2054b1d80832a5668a5cb31a29fa3a46841ad53f2312b45c57cfe2a2bd2e4fd672d27e2d475254654b8830ee32ae5d64fd674188aa42b6426893326a529671b2564f895a7d66f70a152a3a7a8b39a852c951d68bae6e3dc4d6367b89557cc43dd3e15e97bde5612aaf102b990a5c19e3627deeb3081929ea102b92b6422348fc4e6a2a49d11ab568bae830b)
(br 90
(k 9 15 0x85a0e7fc84f1216d10de7f8f74b509918613c496a46859fed19484abc44ba12d19aa3415b454b4b990937688b99a8969f448d729bab5523dd1f4d4418f27f172236b39bc2c45aa4ba494568d14ad2b351355c94d9bc2c41cd1419fcd212b3512a68cb44186b5c830a0da33d46c442364b52783ca4368bb091293c8da4a4bb155090b0fe77952ff9089fa0c479673714195a869ba548591a54ae622ed0af27e128884fa8e467590309b81881a6d3f23136eb12a255364fc1e5211b13675c0e832520e3ac4fa86072913e2bd238dc245195e42d2e83884a7e472112e25e5a1064aa7e4625e6f11398779522823dc8d074aa8c3d8ef4d5424a92126a90cf4f52430741a7dfe10750ca450607252821964d8f64fd6d3f9a8a8cd4e3092064b876c24ff9fa0f2113e2549713e54bae8225e6f11479172870324ea19039ec445793e4588b27e7b210eb48e0622c9527c9b88c944f826dd69588845a8c29a7c7582ba549f91a6e073578a6468a222cc9b3bc5195f4b11612742cfea1598b368ca45191125288c2d67373287f22290a0ccb0ef2a64244a8dfe345010fe779532111a2a53f374788913e0fe695982ccd303689372509f0fe44acc92a6e0688cd5e2a5)
(k 8 15 0xe675a7c1963b4ef4ea7d663bc92a122a5da9f5c82a49d4f883bd532af13a344ef4face5a972468a84bd3584a16f75988e8d19286d0da7f9acdc9aae4af26a8a95e8d236849099aa4a8a885bdd6657bb53e21283abd322067ba36b30ef23a7f0534ac338fed19291b8ec2d673752a8424b11037a562335029a2e6a8d5c89ac5c1be0e9504cc9483a56229f1112232112b354592714b3fc941bd2b358ba955e10a4a8954da04929252b50a137354ac444451d3f83f89f88cd62e49c14e967f0fe2caaeaa26514c3da4e14ea27988d3c27e93aa27f88cac27e061e6229b9283fc1c252b29fe4b0368a9566f1)))
(br 90
(br 118
(k 9 14 0x59c5422dde54c448a885c452a599151154ac45de2571154aac8a907424e246d0726a4ae4f0504bcad27a0c241172baca531550822d1b3f3dd1b0a09ee572723693a56a988a7c485119f83fe33215293f48c2672b88891a6d0b90aac24e8aa3c4d9fe56b14a8296428ac2c9f9214b8975591558c2411a979f8af25e4f1177885a5caf22688a16f715e243197ba94ab59b2c08f97c250b232ffa6a2a1c47f9f888a2c57cbea31154fe22589fc8aa7e8493549e5a972124492d4d9eb214a84a9275cc448392e711154590b4ba848490b425194ba2b3512e8a94b214f919163152365c883112ab2e67f110e6113130dea54fd562269fa2428d1241a95ff2154897c25132430b152458653fcfc88a3244e5290bdc2f94f22cde4f89515cff1b59b0c47d5652a7e8a8a511253aae2e1630542458c542c6131721623d8611f0955c852a10b8fa5e42e4f2122284c5c88cfc0e3458888bc6cab84c8c23e2290a949096238911948286932b4792b8d8612c48ba7e7155c553e24255847c854a27c8f2ae2b0b11eac88915a44cfe8a2248326e8f52c455249c6922b590895496248d3f4524e4849e9b49da8aa98da944792b5591b2acb18ac25ded3)
(br 130
(br 104
(k 8 12 0x819ec8191b445a62373f27aff3684f206ff91a6c11b1b9fa0e13c15e7e5f91a8c4b63e4793f4ad037fa5c519a629a3ec650b13d4a536ff8185251e8d1361bc1f4bea326c922346d47cf63626c4d9127b13626eba4969a6908bae91b22e6a8d78a9448ce625dfe08d45cfde211ad31a68f20e2344197582733c64e1355254a8d0f234cb12950a24e631fc41b4cba2951a1a63fa9449ce669c8cfb3d8d869a4e8f2966990748e4e731a648ce620cb348e4f1b96a7c46cd32e845cfc9f92f090a533c6d1a04fc6d3f2f9164ba34234f62228d44b4e5aab)
(k 9 14 0x34c759a72d22227e8d789a6ab27e698d33064e44447c9e9a11651a4e4ba84398de7fb051196b0c3f9fe5788f3ac8aa22af6587f25a97618af2ada6b124e49cba7f8a1528369f425e4e958889b10b49ce6919fe956088f8aec44e32742c919fe88a3572222712364e9f40e33f88a3c608c191a55a622c4a8f134845a365d50c544a88b4ad0b50a5c22d42a508d46449cda46a6eda174a52367a4a49b4ab0452852a7f1b0c260ca5062954e1851e4ab4c25caf3ad3d2e835a5c8495e609cc3891b4fca68b46ae66a9f0eb2e93d8d87f4e84b9749d5c8eb1e2af15f274c820e4e85ae54a46ceb4fd560ff3f0f13fc9c968ff1b61acc4688b2ce7a1b53a1b48f6990b14e598d336c44f10ba4e91a0f6a736b054a25cf507d2767e7fa6c8f9294f5fe0a594b4cfe4b8ff539b562464d32cc5087f5988fbd52a5d1724d88f9ecc14aa34255164386f4d93734d1e1424d91147d345091147cf4a24549bc2c50c7c7892747d344788f3f83b23d3669cf6b26d1365091f4b94a4fc9711195c552a27e9b25c4b9a4b112e47a94da7d6188d04923cda184a19ed64939369e91a511fe8888dbc54a7d15d93a164e87d9e891bc49587946c8b9ec451ab91fe232ff4a47fd34da0c65d0a7318a74d9b67a287394a53a12b4f66ab92551ac107d9e860a0c9b2469f9f4ae45523252c1222516467d3993f2944f67f1147820d4ab11594192ac14eb4d3f03))
(br 150
(k 9 15 0x242c3186b31fe4552783a7c54d522544591ea92e84492a4592ed13489dab48d9f45747349cd28488b3ac759ccfa5d0d25493723c549a31b3eb4d3e25cb327c27e4e9507d4f94320f274a89722c951f5525d61c4480a220ff9ac25820de91ca5091d6478e684c45a221341405111491cc28a5e1213e779169788b455620260a22950de45dfe8883fd83099aa7c88aa5868d0738392e1cc7f0a5c85fe8891193cfc39a4f074a91125c7fc1d3e1ff075483289f55bdc1c556975989fcd44784fbad2339a4f0912a5491794c1c3988bd747349d3e11e6d7790754c45a612390c4c3bc4baa4b39ac045992a25c759cd279ac244a8d349c977789712f27598b325d531165a642bcf593907698849fe88d0ca3937ac8c388c9c3fb4e5620d233fc12a91cae120e66d88b4d3e1fc7fa5c8f0fa91a0f1720e2ac8f889117fcfd5228c69a328ba463ad23399239389fa5654e4f4748d2f091454a52351893c8d3f0720e34cf6ae89b27e4e1b5521b48d4bc45a2b1)
(br 122
(k 7 11 0x4f9c448cff4f869a7cc3411073fcab94b4449d23849233fc83b4e4209569c1d0b04ec85961b445c1c4fc8da70394a644660613e5652936c0da630c81b4e42485821a63489d85c948da0e49cd38194b85ca5a2a510a4e88d28f272474553449e9a5351a536471522a1ec9781a472505d819fe91ca52a14b2529b1954848d370314b0b05d276072509b2ac97a38ba2354d91c25a2b1)
(br 138
(k 8 13 0x30c3e94941cd32e55a9f0ef568f6254d28592b4fd274d49e8ef2a55b2329a9e91b3e87d23e515de751a55ad34f89722c3ea7c25cfaa934d871104653ec184848ca7013c57212a4fb04f19484f92af11f44d5a709095a54a95593d27b234fae6228d1165994b13e27e22d308d7788d4fb06363bca911945b0c5489e9b54224aa988b4d1e16654c4446c0556484c1202a912e2427d2b290a026d45bbc29d164d49f60a3426b3d4f9de5491113ec146c8c478a7459de14f033bd8221c8f129368fa8b9088f13dafa2c46bbc46aa622d35c89f0faa913545a3405b3eaa47f9f87f27cb38d84d8fe6d1524fcfe7d0fa8d45b0de2a5159444096af2ada74d9582ae7a29a951f656d34f91b07d789973f23655b4d5212b0930491a331b0369fd365389ec6d294fb4e062134b2465651169c6c69aaddeb1)
(k 9 16 0x68aac5c9e2688f181a7c2cc47b4447aa468a54ba1275c9f43e9d4478eb3e8938a99fcad7224e6926f09689753e4f427cfa4ad344a95234d3e1ee9f598f1464a94b975871126e7889b3492127e91cd427cef4b9744266a889b477855a3678cd586b39e8d34ea648b91113ed3818f713a47c0da242484d1c6884dbc4db119f836c0c81859d3fa6d1e1288b452e0a707d9e93a9f81b4c84a0640e7a1370940d3ad191ac42cca99595d4d49ca4e47a36949726d256549deb10d31528f2acb9a6c86164d4187372e51b34eb213d4fb4e526d11e5c84f8d2d323e9b2108f6588729c20d3a9f69ac41f4368a93ed3586f18180dab99acf6023c45c84db0de26d26a908b9548f148478aa4fa26c8f24e548549a68f95ae4db4d1194de6a3dd333686193f379091948c908db3781cf6222ac478d33d1668d94d7891142d1e6d03793e8323e1603fa8e0685a0c9b58a75a2a5))))))
(br 97
(br 118
(k 9 13 0x10b6987bd7c4091f2f12e46d4b41bfe32a509152962216b92c52e14a8b28c93a169750885a2c9aa8c96a169755882a9442d094bac5a634c7a91569a86429507521469c555625c8aaac28c489d66a46a0e2352f055c88d852cfaff90c6493a37051378888f85847c2e42d352a7c0ff052ac4150b42916a18d8ab14b9a9164653742a85ee3dd3f1ee84a0497a7eb12e52eb312746e0a69898a7e8b22289a8c4c616d325a975591b11234e7eab11b42acd42284829fc41d1a55a8c42a1682b4c4b63a829ea4e4f742893cb52a9758889a228d49c55c2c26e8b25e6693820dff39106858d9132bb294dc41c6c4590a4b91b41bfdef190493f86f20d0a2c685a3c41c6e4f0526626f334b89bc6d0a1bc8f27e4e25635a3c215eb1b82840a7cab10a236724de4e8f85b4d4ad111d1ef13254f57f84fdeaff04b8979fc75fe476173750899a2c973dc5994a3d4a54bcdc4194a8ac6c8387ba0d4a3dd2eff8c91f4fc2963623a53e3335485ef0b1414b52a4cd37529374b67f1129e8fa7f1527e13f8ea32752552e2571952bfd56242514812ad2e25c559bc40a7d4a4852f1429f8ac2c958a59b91513ea58f8831dc20d3e899fc45a6a9)
(br 122
(k 8 12 0x14195ac4589530711d54bfc1464ba5446aa5fe22c9a91b0905d5295246c0c4ad17999174d636252a5236070b9ba8425e5a8493654899a371d8592d2671742d094542266a52a5b1b46aac0fa815095240d6240c81ac4448ff4baa51a1533311b1b14d3e8a12c48146c0d4b191096884acacd151935294ff9f8529829f03fcfd0ab310b26a4d54a7f9fe96304e60de3fc571fe7f41cf50ad18d88d966a12c446cdac123247a5227a9ac7dfe0ff3d16268a3636a581c14829055588fc0cab4c91529d4211b6892b0510353a05824d44b9a283c755211ed111d68c6c1fc9ea15a30541c95a431512910b4bcdcca485194a5021b44fd175324251c7f8dcf48aa368d47c0d4ad3)
(br 130
(k 9 13 0x304975ccd423eff6086d12e47c53ca4daff5888b25ca71fe9f5cc0c25cc19a88daac3ea12b18893f1831b13753c0dfed127e2cca1818b9938b9698d1236b31feb1368d32c442cd35c96303344fa2ac6f11b68a071111f81bfc344c1b69438487b25cc15ccd51a0ff60847d2eff58cac1573f4ba361fe4eb312746cd325d4e27e97588236de8b28cd325d56d196a549f89bb064e698459a625cd35c95715a683fd2d3f0f260c9d1b1490fb2578b4c699722e64e22a428da3fcf63624b3f22cd346de3354f8175e27f1e32714e859224591d3fc6d6642c42d3d234a23e9fc13f374688f34e7a8508e9fcca29c3f89b1ada74d4dc69c2d1f272262363646c3fcfc1fe7f2734e3af16884b98c7f13ed31164b8fe699fe7888f22c8f94e63222689fc5cb4e7a5d27e858f142e5626aff8fa6e256f13fe9a2cccb4dc8f23e8dbfe7a6d23225c8f96d362544acdcb13449bbc4fe22c9f2c4d185892cfcb134492bc5a67d23695a324a6164a45c94d16dff498f8a4dbc3c9f485a2c329b45898288a54524bad19ba3606a5)
(k 9 13 0x1211168dcd494c0c27e7f1363fa2c15333459769a0fe8b1194593f46cfe9f133b689f91721496224fc99a7e8ba6aa4fa1fc8da7ea92369f2baa694f52d3f3593f3fa2d1af12422e45ca2cab0a14aa3e5622c7f8b917257272568d4f8f14a4b9256951721174d78aa478c5e0e22e8b27ea92aa78a7e222327d11b290a6539371b27a46a228f14e4b898d3d1eb981b4c0b69f7b88d10b0b458d142d2e344599a30b0ff3391b3dcdea9558d111e4bc2c409832716620552f78c9271168dd3c2a4ff3f0929fd2b9fa369f11b49e4226a99a2d1b8bc041e54608d6889b54a5e7e4d41fe62a98d87f46c0ba8d358b2c4d37286833fcfc4693650d3754ccd16ff0ff0ee44c4d524dc8c8892da6e9f2ce6a4c51324e3f93154a245393b80a6e42f77890b1730705f1fd17170b91f4834b84b86b45ae48326cdea9095bc421a06220973ea0445a3e169f24e17c7f23c9f9ba0e27c8f85b45a71d))))
(br 96
(k 9 15 0x739b8733ddfe5ca3446c8d9eeff46a144dc51916ff2e66a688ff11b918ff4a4d1a5a6e73508ff12bb7ab685c247f95b84b452e48517344504d12fcd48d885ab6b79ce6f09699d446da61d6524d469a4717091c266b1b2e51b151a61a71b2044bbfc4b9a69d8ebd427b035392d0da96c24a74a82054e84c0c1fd274650b84a5c38972819bc47d2753b4d3a4d45ca0622a81ae5027f846c6aaf2448fa368aae66a8b26e9e9372829eae4959593746cff0af95ae66b094692746c951268d68c14698952529713e778a74ab4e2a2748113f03166232ff81a5dea0af3fe5a950974eacc4d89d4f9ff0329e0ab113e25dde26c8d2529994eef81853c6c22d06538fa818c846a2c4a89ec5d3f1b08b45d1a3ea04779033bcfa8b89347d0742d1653ae5a614d143357fc8c1b40fa8381a069a1030314eff9ac643461614f1914e4fcdd1b27606d37a8d32168c9a6464d353a7c4f8834cd278c853a0456a7da71708b7f84bbfe4625c27d064ba04ff8c84ec2da6d18e85cc555d12a8a834d7315aecac94a3627e32858b92563f03040cf41be326989b2bb197f9b469a7606a714613ed328c36a6d0226e7fc65298189f0da27d073d2b31d8db460aa5)
(br 92
(k 9 15 0x12e2a5e26988d34c9f9a611b094bbbd5625c216168b11a22f1b77890a232b27e2930b8d9ef4f54aac49c99a5dde1ef2512e7f9df3354c8c28d664588ba6a8b4694f2cc9728c3ebdca5a7e28cca9591b157331573fa7832cfc37cadee8b54bc44ade211e37cad5229dde26290aa42a5571785890a2d1783b4d4b1d16255884a5d1a1529f09ea7e228d22eb17884688d45c445192eb1698eb2cd033bc19d1aa928c32dde92855bbd4e971162cc4ba7e4e22e53e6a4fa2d1a0428cb4f1f5171d06745a34368fa9f54bc408d47656a93bcde4ac90a2278aa5033bcfa10a54aac8e8f13ea8e2e32c3c6661bd270723e9f8a1a5765af93faac444ae2e4ae9f0b4588d916ef16222d5a1ac8ba7c0d4ed352c54078aad16162973ad5e8d14a58b4eba05b579a67d050a362a8ba6824e4e710a52764f0b1274b89d75a3624d5e126af25ceb84849a231523e88a2b5f42d168d14a0eb84abc46d1f9f9d6212a7cac78a7e4fe9e538aa2d1b354f87594645a945888494e589c64e2be169d59825e169f14e459a642c4aeba9eb4cfaa513e48c932949f9389f859a69d12e12e48dd70927a454a68b4f84f9173d53a36070509725725858971164bace12216a52133f09f9a9178591114b1d779531b152f70ef888f78589584a5c459354b88b12a972ce164752b13f2cd1657c6dde12b88a54b354d0556152ab13e3bd567311a5596627c88aad52f71527788abbc3b92a52aa556a312a5984fc266a4442367f1554911455de979189728c46a1628c83a5e4e23657c54459d415e934ba366a9f26a85ace0aed)
(k 9 14 0x27e370524655a748d93a55927116a110b458eb46d52ab3c63a4fc204f13fc9c26d0a938379b4fe28c939fe3b1b08d9ec8dac4fe46d2985c0e0aa51279493a8d826e7f589952e22c97559e2ad12d51854aad059f89f027e4a9acde16a1152ab14627ea53f93f1627f1326f27d0b058d85293a9f22227e32970fe839692362966f1985a85eeed075cad2a22a8ca35ea3bc954149f12aab7689903ea053f0521642d3e34e2e42ddeed4e893a8b1111653a04a13d51510293a422670b77bb44a52747515959274562e232ed90876a048f1f4a70ef76a2622d312744493a865705528eb40c4cabc4cc9cf50814b95e2ac3fa331326e55c2deeed1561fd193ac2bc974cc9c2168148c25c794090938c9d3f03828af23277a16970972ae32284ab85bddda9d0f72bc8b4093a768ed1038cca43de3b375084ebad0324eaf828ed55a9566234a115285a2ed31a71515e295a6454a513284bac84884c45d652abc369097594ad34a84ebad661a67d15153a3423cfa9e91a8528e91923758849fd661f54a9d81c1457a061234953b03828a945c4651f034691522b1755bd48b8a1212ef3f855a32b37b852c64295158cbbd5e22a7f1564ea7c5292a2ac9d4fc5c40a2a45612ef69bb562cb)))))))
(br 105
(br 119
(br 106
(k 9 15 0x4641de3a24f1952c3c4954a4dc0c49c8752c543ea2e4d51726693c749aa8f154c9174e84ce4e7b2ba49eb213aa91321de4a8c9b68f3108d5494208d1f4ee36d1d331504ccce7d9393123a3dcce2ea587abc465218192380843d1d354062a14d504da872d66f8390f40c939030a74286d43c9d631909f3e86d1f50e27d431527a8188f11ecb26c83a9e4f2152893a94acc541f5458ac044989393c1d5eb515a48d07538ab24501117078e90f40c44cc41533187c745390721e6315528a39273124aa508d29597152828e9318ba362628d8ac04959173dc1d5ec514e126cb93a621567b2967a2949781849a66538a724c9b5ac9c93cf42068229c8715a3ea4d6b458393d15a1f65a94e8d246ad9a89b29c97a6c7c4f64f17093164819ec6c2628d246ad9a81ea067a4cc5395717a6c860214e8104b14e6f439624854a25c9b1164dd3e9a6d15e204fb5188b2d54e0a37d0db01484814b8a4d3c97d65427d14290a029784095229d16a10a721e6a1b481a6c069e1a4aeafa7126a21d4a5198a344b86d0a749d1b35808a6a532790ab62a46d331571749c93a2f1522a36a9c2e8fa0f2ad1766a284459f64221cda32d2b26d0297087204935788b45d561431511e439166d2954f0f07b4b92624293459362146d25ea1a468b53c1e3ab9)
(br 118
(k 9 14 0x11120687a22bb3044453a0574c8a14f963155d8a2c8c8da8b155a92943c5253f15608bb2428ab06629b0ca8a8974544dc6c8ac3d771d09d88a2a8193e24e49d631921e81a4f2111e4851b5389b23c8c88dd54daa728a9f93c456a24f0324f0f21e14f3b49e072109f43e4f1560894c9c93c648aa430313e26e4e25290cec90c754f0f1274d88dcec399032753c4576a514a9d84a94b299385ad149a8ad28653278a91b262cb8b8ad2948c94a56c9c9384864b274e890a5d1709d0868f226332752b2c27e3e0db1b9d9431b4a52264eb58882052993c5423a7353a944494a26e4eb587abc93847ccd4a08752a04ab5887724e8ca6e971619784fa064e8dc5424cab4b84ca862aad0ca4292f49e2a0ef1525cab4dc98c6d2ab121e998a2a065e4f6365351b93865a5c5092a9f9ba957621caf23c9b8878d94d47a4c21e82ab12f26493a369f50a2258c543684399562525420a24fcf5451574d90a956a12ea50bb2b66e4bc18d2e4fcdd4a7322aa28854f8a728a9b52a0421d4621d362c54e14b3d26aa108339ab49394e4093d2ba6d3f1b09728e7795a1e8d85095a3714ea58baad8309)
(br 98
(k 9 15 0x1111291297da2e818a91b4b48dd14a297694c9c92a2f31252a28b5234e640c5622af08f262689831b9a8870bb9ba3c9e91b310af4495a27b1b46c56230924649d11424f614e57a3445d5e818ac7487895aa4b5153178891122229d4f8aa357245429e3645e2b0104697cee2054e127175784e97c4690a53d525113a91b450f0f8e896a24ad47496a3a0798bc048b87728cc44f8ee46d1743b048b8e6d19a9152248a964d188a3612ab1113da0e10ea929cab4547b14e5dc1e3a0879aa244391114e7316a874783bd1d571541e1299053cec4fc9d5a49d1a1b4811a240e768d9e848a224ad8268a348d93793a2ead08727e369ba622358268827cdac10a2d1ac86d262369a28d88cf61225e81cf49d29a4e91331444539095593ad19288729a49d1a8101e65e8b538732044086793a353e0a28d43b0422eaf49c873d9274f91726b0914f2746c462a10e6508b53977070bb9b83295b498789bc260e9127a1f5524560f3110e08d40a6b1549d4e9290f4ad072ab271773784c4484a1e4dc83a6f0914e55c3ce65488da7ca793b463aa5)
(k 9 15 0x11311284e621d4747917559622367d09f4d8814454f3d07dc9d090a6a724ea29f50255d35762ac1e48153cf4a6828d6481a2a367d10e25c9f9391b142ab84a358225e3da04a692765858a6d0e2c53345c3d94d58bed094b9554f426d4faa9a44291643ac54e6d12b8890719443a86b222279256a1a69f44249b266cb43841e2f6321c7dc9c2051139c252e1174f53a357249c84a1c22f29878a2cce12af0ca41c974d92711993c250750888942489ccab2054ebb2565384da1c53d179e93d4c536a7878bb1365da2a9393d4c61ea78384b90ca72ec458daa108b28d0e1752eb120e959079bc441e49e939760c4a12052f2184ae63aa50b18488b94f355344f87353c9d4a1219491184a64b1083cbe1212f539ce4ea55d9112341b48b4b88d539352134d29d8229c3ed2e4bc8d53c9e42a5146235160da8b538770ee36d352eb15c88f1ec32a5c25c8f32c1c486528dc54ab0658389126cee26d2eb1094abe0e424ab4b8ab0ab3cc844650f39a454ea5046a9e2a42488a43154b84dc9cbb2144d92715036a2e2aa706d8488b8aa5d62212971174252e53c8422d2e22c368f33b53c454ab98eab42bcb9055c5602688ad26caa9a2ab60c266a11a8ac24236515372712b4f62e93c262a9f888acc54969118ac6c9aa224d51144a0e8aabc5da0e15701046a3cdb118ac25322bd2322226c88a9c9ea1e124455e55c5562444d10508ab68d36132f047d354229b0968841b448f276229f23640c1b49b3450f274eac45891b41e2216288cf4479574d848c14444450f1b29a04dd34da9f5089f88a3e4e11e4450e6d0d27d2228d5cc554ab5))))
(br 79
(br 139
(k 9 15 0x47d15212ed0959ab0c42d5e27e8aaad8618291156c32628aabe56c518a216a5068c3d4ac58e8ed27a76a9415aed60ad46094ac58485a91d52c2d8615e61c2c2b63aeb8f8b50b53b5827323a3542353d609ce122171d454b513a78b164ea5131454a562abc8ea122d6b2888409e30b52b0c474d58489493ab588bae56830e68a82562aa50949aaa152ad4253154094d305224645262a92bc54ac593825b119f8f12062ac51e23c64a204f11823c51f29a84958aa949a87f52b5586fb0d51cd197d89ec6c8aaae121568da2b1d23655c24205193c5167da958a0b576c249e93a5698b1d2124551d26f3d8d876a2b277da9582156205f7153549b86a98c737da9586354c11aa8a84ea964a4f6128fad5d6a709ba330b29c87a754a2450914e4ea9493a122754ab111f52a525589524f254eabdda2751d42443e3a24f194ea942249523556444a54e91d40abd8a14f0914ea523a48c8cbb6120bf19233237584750aa110a534db1952ac41dc769f4ae8fabdaacb)
(br 123
(k 8 13 0x28a55cad5b0910952a9c2964287a1643e3a29c9b0e614273419372b84bb45393647ca71029b04dc0e3eab7691f137090a54dc0daac3095bad3a295093adaa26a88a56eb0ed0db3d5089d68a951e29447e6aeb5392330488bac80a22849294d5117594a8f12b8493575aac48e0211b2b49e12d54dad46894e26aa6c050f46415b452ae63114d90b4642ae7f11618479371372b55cd415b379a8919133768c449a89b91a56d58486aa6c918c326e3e464ad3066f351361370960cae3a1e32518309216d11871f1a2928124759aa3ac1356132b12b92a1268a3c0e711a29aa78a6c6893d4649b81a9d4ac5)
(br 135
(k 9 13 0x489364455e75c7ccb065b555e4daec26d76870a58e823d76ed7acdc9b894c15155385389ba964ac522252c566220a2d64b0b105629da6a94abb11f4a60a4a5da9b24a09d53a960a295aacb938ab26d2714b3712382a9c938ab53a6eb51053b51e26e8f6aaec14eab2760a15640a9d1576b044093a5582964ebb6ab2deb0314a1dc52c9daa4741b5ea4750926ef5508f54abb41f596538f532c7aa9d523d52ad51366588ea04299ccd553a957645453bd47d88ea049d53a942b4a726d4a204ab14e9d7abb5820a76aa944a5361f68f1aaa726d4b270a5929434ddda29dab0909b23c60cdc8aa8291a9ddaf55ac84424286a788bac14e4ec45d7255a898ca42b47d236621133d84c458a12291853a449b60b163a1768923b2327a93a3ac182891aec5aa34810de40855974811032d6089ea9c29e7aab91c1491898a467d5d9831d7a83ac7429e46f523a21453a75eac1768cb1f6870ed475252563e65c9c3f89d1cd27858b5478f53b5f6475973710a2d51e1da8eb04c54093a20a8ea22c539a9d4ad1)
(k 9 15 0x8d9aa2bad46aaec4d8a50da9b2d526186f125c7785cac5293f12646d292bc54a55a88ac153f115498f185cd42569ac2de2a562876a5450a94294819ab1576fb09d3b4c5296223c4529da3eb562a0ed5298a8120212b3584b557620a629da7aa0462bc4929ea76a7616cb1aa529da62888bad6a414ed65846bd48abb4d51aa8aa544a9aabb10245482cfeb2454a09f692cfe2230c9fa2b679ab14ee254d51aa35542c31da2754a405aacb4b915414106c582d6441996a518a92c44ed11d80a2a3149fa560a14d8a89582beccb5290529b1588cac7a9aa3ed4a88894bed0b13a6ab2ddb211aa3552a1026aa5576254835a931077408814492abb236789aa0f6fb40cfc3c5f6a56286294afb264ed65cd64e49c629aac3222988fb93a94eb1821832762860ca4bb4d931304629ab15619d61aa98c54f122a2b64e8d9e311529146291b46489305860ad939e31152cdc24ec50a52ee4e1752d3b636c182bd4768a961915305ea29aed145a6a6b15528d5808ad2d45d96aa588c8446d863c6462544f5ea76c6c42876a1495398f5254c540c9d822772752898a34c30738d88593a945696aeb88b446597620a76b0476cc53631462b2cbb2328aa4a76cc54a0818ab14a515629536ed618c33048b14a628ed608ae40a6c618712058a414ed60aac4c956bb7ac0d4f1f))))
(br 87
(br 84
(k 9 17 0xed296229fd0c0c33bc566a22abb1ea829db0b9fbec2548d8a9620774cc2c46c55aa11e991f4fb52b2c4ba2a0ee0ee4ba65970b17265c55aa35515588f1102c509585b558608e99d0647b144c9053eb2d4b2b11a4c805d92b14c276aac994789530c993557618a8323c88953235f682a32cb528f511a4abb4658c33b4eed5196a59086f11eab2c4829056aa644a98a6ab0c414c323cfb6291124ea2c1596a59586aa6c318de2bc9c5c8a535596971256a882b5572494d562882a54c505d82b5586779fc7c8e9ea7694a0daa76a83ad4ed55c8a51279288ac9d3223481539430999889575d1ceed5658b90ed3d5f68713a5888eb1556768254de4c9db1f24251e6292b2daa779fc3c56962529722558a18a8118af16186f4aca70874c856a3a9929e42bb20a8a9418e8a70e6a2a3b4190ae4175424b5190de528bb214a8bb53b0dab0710725442e0e8329daa2564ad06539154760ed55c88125647d06538811ee0ed508e994f129a8ec6506a56288aa3aa514d29ca39de6207b98a3a8a9de864944690211b3137a9e9e204a58c92522b4f099234ef310eea7a331d85b559717)
(k 9 14 0x8e883dc519475063acfb4754e14e85c651114d8ca7b0911985a3e53c7596a52568090620e0e14aeb538284ee2fcac2f92250c1ca75c88c89ecfe0327099284779f9194052e4650f52c742e52e4ad1952c2484bad96d50a53d9260f6a524df63ac7b23a80b549d22261a563ad3aab3b915256eb294894650614afb09383bad4e4fceb2ac8ca3aa565b14356123550b6584a62a992941de92ed7d8c311961a94494c36a9311dd2725ddb0b0c39a86d17261a5dab018f87aa2a99196a522a454a55dbb429d760ee29e72eb14ea565b561e3d4810ad8a8fb2ec815147d9865dca5ea991f61d6a1619eaa528a51d4114a9883ea4c8184d344c8617a82f986132d21253933455d9452baeb282a6a5abb61b560e13335294968a5ae8b58ad1c283016aa0a8a98a3550545586771aa6587aa85869702ea3e0a2d50520b154c8a3927055890b2161870542e7e6d19661a5daa20440d348aa0a6a88aa3cd5a6b0c42e1282925425aacb52c9c414498df4d504aec25aa204f13558a4a4a12124a526b15a8a13d505252828a52c440a862b4d4b4828be5093348490c9e9a96b55870795880a128d1e2a5107588f12058b2d14b25065aacb919661ca51a4c849ca4ab58814e9e44bc45890241ca750b0c46956cb52c544b6124c50942cee2ac3c6630b08cce506eb8f94e4248cbac51c974ad872d83892c9c8ccc45292575c3ca6a5b0965b542c5f624b0b11985cc4559ab0965bb62e95))
(br 83
(br 139
(k 9 15 0xc5196d5087bb5821a243e2a60a0e8762c7416ab1458816584f5dab5316361dab531462b455621c96916c516a588b531b2dab090f743daa11679455821e29511a8d9e2d12722ae068a8791a5e28b6288d08d55cf42555640c549e858cf5824bd96ed02326da6ac56a06da6c6596d58485ad3c92c6c6088cb1502fb08cb15024953a6ab2e4e3048391987b14464e6465aa27a8caad3713a39c1c55a728ac3d823044090746ce51562a2c3f90f4e88143d1b6088143d96d18ea9443daa26e8fa1ea560868a343992a235a28aac48a9a2a511a559374f61e10f1954b556a23a8121e26ad184a345491d4089d475a299116464f134840c551a20e87a0487b463aa5040c661e23478a5443aa48394d8ca049a43e5222c78a328152b558aeb026a88a9f153ad168d23a46a058a0798aa2d5a11b15588a7c6c2366a53e4a29a46a5f071624451b3d25e46ab45ed4b978289f562349294d51b4f8a82c4c1a7c24a19152c4a12728ab069f0f12f4c62a90a724be97078ea2c41c979633d29e8d8a94f25e9ea7262c1e3a815288d07356aad35212425073ee5e10b3d87a948391aa911a9a9093ac84a2a75d3e9a53d078e9072952714a8aa034f10f90bae7a816aae42348395f52e7aa797c44a7a7f408971fd2a4f51941cd18e94f1a24aaaca7a3605f3c8fe8125556205f71541c4c91a0bf0740bac4092211aab2068aa0468bc4fea5628759fc7da53351f629e5f1fdd6811221f65f1f67f40a95aac3)
(br 129
(k 9 14 0xb14bc48d2518630e6b19528b7a9622c51825a92f528b58892710255b0455ad61253c9b2ad86ed12f529116185885cd2d4b2f8a929094a3d769922a90a4694a95eb070c17688d2b57218a345825d18262a041a2570bf4160bb42fa35ea31462a6c50576f54c82060a15cd176a6c82ae56206b1966358c9c26cbe25e5f558ab2ec68a6cde2d48b2ecc6f51da828c17aa54a69da3c45358b191965588322c7e136c537916a62ecc52e45c9e476da4f197868b151a454ed58cc54a0db595351908d9a8489a3250fb1952b149a86d4d53212a5d1f48d97653535b49b54a1533513655d051af509e976b23066a2ac4f5a2f552c144091a205361cc29485208ae0c182935b4bd4da3b0ae9b8d8a1234a525556ed61c7c629da8289493b05182ed057222ab62cc53618a9d2eccb22248d2126f29769274a49d82a2b3b24a4a62b3152852c945889dc4436d654b1514b055c84f6470512345490b0556ed036d04ab5da642ac6f27269a98b914765a3d1a26ecb97a95eb0f)
(k 9 14 0x4441ea75b147aaed322048d22436912bb61c7c5ca4e1ab09446be3553b26cab32c5c96a8b978f530c6085dcbd867a85ccbcf517b979765cc7516a51d625ea96196a23c14b2f318ee955d80ba5197a94a5ad428412e968d97ae516d5838eb3d412af55da644d52a469dac32022e454b0cbb83b5483a225348d4bc9d9ea3b663538a8a9c547a8bb6ac1d2aa58f839c2447bd4c10ed7a8f55a884bb52aab0f51da955da641db2f54d76608b51ea8eae43d56a47572731da8ece45a9824752f5cc5422b3ba98ed978b92ae3abb45a944256a06d43aa443a642ac877aa5445a95762048d1d614a532b6862848aa360e8b5cb561f21093a958a61822e5eb507352b16122d446b14eb10a62b0c11a6d2151d6191b49d8a2c56aa50c58e927528969cc8f11a234a599aac304e31b61823636a516a225762d5824ba360bebb99aac226a612eab998c129636c37ac163e11ac32d449c37d4c75b0d4a2945f1d75322d8b1d1768e8f12ed87051764a44e9538eb048e88ba9b154a23ebb23eeb61bd60e23a54c857aaec2ee0e4b44ec952915d3baa71d75b1418a5dbd462c764615d8eb16623b44ec75822ba9691ab525a46a522a6734e44689d40d763ac575aac5a81cd16b575ac48889d27a4ead64a2d5ea2c48d08d9ebd60a4e5277684e8c61cea611b5d45b14c18ea961ed1)))
(br 123
(k 9 15 0x1a2458b52e6060be62c467e2e61e23b0f0b594a12d10d592a3303a7a6c3456a187111871d3458a0a95ac84818a6a5f2105094c8326e7f1d54b0dab0723a1034d94ad55c8ed3550311952b456245c84a5484a4a2754ad11216ac0d6a0a7c754a4ac5c6a93f76c0d56cb1da0f1688f135606a51aaa3136ab628d1083c85252ae07095a88184ebb5a2b12ad960d1519571f23e6888fb548fbb6069b619fc6193645c4daa57222c4da56a965852c84a95684d94a98a13033448584a537038fb0c849093454acb7688f814a9590a3aa98389291d83aa536c309b8390325681840a9612cb10b3ac8ea8a8b26e430797826ccb93a8b21494838818b92b41d531d9f8a0c850145c6192392c0e3eb96aa5c12d4d9d68e84d9d72520f1d6aaa4444979aa87881cc61688c944888cd4ca39893f88c75524452568a9423aa94d88eaa54a475d6ab62840e4a13683a56a98ea9484898a1e83c75520da774acad41c9292587a0ea906d4094a8b9092142452c9606d55c890b54485076aaa4d114d1ab07819a3091aab90d5549a2eb276232949b5110db218193b1db115490f40c36cbc3693b0b68a956a8f)
(k 9 17 0x4742fab49b1ea95528294bead1093ed4a956a8f51217a92709556cbe12d5819a22b4951034851f399214e85f408acd15293d5054a84093b1d68a958212aa925278b444a48150952f51027888b204f51031d5090523f1d6888125f29252f50d194c152aa50a12320a126d3642955288e97496a321746f296429523a36a6d52d56180bebb24e5e8fa2e48552a5152378be24c6f4591730c8b0b12852107da6bc4a72f116499bc61a2e12b4d7dc7c3ecc323e52e5eaf9268b908bda735f25f4b204958b8acd7e065f52c544690323b2152bd45356214a2ed358623488a95530513349e9a574af95f61d35450c35067e24d7b50c5294c9b97a2e421bc22b0b52cbc8a94d8491f42e3a81212958b915136243155dcbca09871f8180e691d069b2111a56c548b85d619171d54b55721b4d1115415114754a6aaa4459114155206d84c0c38aa5aa222a908d82b454ab50f51ea8ea2e420789f69a46c5488c1445c7552454f5819090f67588129517211318aa3a504b590aa4459094dc0daab920a7a843b14f58e8b5043d052af59091d12af568825682f58188ea1c8ea045696a51c870e29b2e55321024d6b155c8a0c85ea49c56cbe13036aaec2648d5a90514d50c554a1aa88ad4758fa7a93d1adaa42e3aa5096a656a3d54a6aa564208d7a881285aab911a4a5321b5aa88ad44663e2046d254d6a58182365205daea9b3349e0a47d0b24e9c9ae3aa568b0d1f07))))))
(br 97
(br 123
(br 120
(k 9 15 0x2329f13f8b953132260f635d2caba7a3246d3ea72269a89fc4e429b10b22f1926d3e28a7729e8c9ec1ee9e8c9755e4dd212273f13fada9f173facc2a62629aa5206899b5362a42a4fe4452f036584467a9929566b50d196848aa4a7122b30af29e628d9a91706d29e2e20c1fea799d4e8d8ccd54a49448cb455a5aa929a10254c4e5b170811b69a27c46a9e7b031224689b32d122a67e1126925a40a45660833b9366d26e8d52cd622c50a18b88895652a6c26e2255b2e0641d3744d256881fc9ba7d231109aa1488a3a653f925475355089f62a048088920e6226e4a9b844cd55e1359b92792c449ba4f1d11d9fc4ca589ad2cb655c5cfea559b348399641c3fa95360fe3ba94899355354aa78b93741d3e495071364b92155b2e0619629e0f4d2272507fcc4564ff3f89a0f2d07fcfd364dd4e4fc98bfd9609b3fcfe271d54b545292e2e44b53ec5839032860b655cb4379571d89cfc80a26a509da2cde9f27e205592965e4851917311a191d4b48ea5b3f89a5d3623a8d11d465179a9aa9713610b1912f434de6aa50514df216a8469bc9796c1d4e0f24d5022271d42a5c3d9161e44d616814babc2d4854b8a1a024752d89a05360f31d26f35529fc10b4666f3526f1d42a7d66bd)
(br 140
(k 9 14 0x11f4dc40956b32221fe9bdc502a925229c65abc7f559130a5cf53940a9c205063b94ecb7fc5c1565d88962484a927c50acd4a196ff48488cd65ab528a488af2a4b309534ad4534baab8887f9574d22e3fda255cf54a14a7faa454853bfe2e810b345d024447596616652d762e8154aae3a184892941419a9851113952a05560eb30a547594aa6a05ff171378891111b4dd4f319ac0c4dc3d94a505d621442d2e6aff53b451ac50a59ed4e8d89f29e6e29caf305fe3050713e294c17fa6c2b95e4dd3eb35a8b329c29c2fa6c85acc5385d25566af47d03450952cd1685cdc22e265389ad0d5b44d36ff4b89518b1307f4494a6092e9b1122228552840a9419d17ada152e16742cd582a712e44d2f11742a074f3f860cd5114facd56bd12d4b89753897598b512ebd0ff15f134492ea90a92ad1b8591b2ad4f2528dabe26b39a82ccbd8494d52a041fca92be271b1334de120a5599fcaf89aac224975497a1ec54a5d2a136975a8a6c7d134dccb52bfe42113539bc9f20e22ccb4b96642c8b32d4b3712a598970a233d754b290a70fe4fa0d4a13e8359c6c3d95f10aa122632e6e835291f297134bbfda2ed)
(br 90
(k 9 14 0xd52e4ab20227c32912951daa988a0c439821da952f4a9448ff2acb94bc4c4b8a125d1622258c94ed4a86aa5d52cb088cfd5224b4f1da2ae6b1f8188b0d554889b557b3f055c969e56e3f033f86aa2c769aaa927e8f9aabd0d53b65e9fa3f034b8d51dac14fa6c4a5da24f094a41bd37216ac1c8893d9288dc459a1fc494feab5e855c8489ca5dab31352f55e173254d52e44492c0c535164f52f176590944488a373507f9e91376ca45e929389292e54226b3d8083f9943f93eab13eb988c95674b09fbb52a182cb41e061aa76a228941d524d5112529092a54bb566117070ff54a0c7691624a485aa6d26a8b8192519b1154b2c9a9da2facd2e2544469a8b0ff1952a222a965cfc25c9092588a259703094bb454c44ca3b454c45561954ab33f88da0cb3084cd4c5418ab2231b59cf488a5290c1d3f37088aa49f2031f4189512a54a1c5e952890bd2a4ca55a5e2608725e2e950d54baa5962f454c849f1aa7fa123fcab88cfc9094388a3e3fd3f89a5d364fc12e9b6ac860e1019aa644b889aacfebd0972bc7f89bb40d29526652132af27e3626e9f55c45672d)
(br 85
(k 9 14 0xa72cc32888d9d0a1fc9f1bcea9b226224973053625ceb30521538226267f59cd429cfe5489fa8a970caa91119fa153725206538952a5964d4bd40e3e05d8eaa4bd1525ea2626d52662ce360b3a7c961648490c4454937038f84daf42247529e853facc1d56690a4aa989bb412f134a846a0485a5424a899dd2ea965844d525e9fc19552974d889a4a850854fa844da54978fea959b3419b4d4084dc755211f88d357a13f88c7ccb17b134490129dd64bc9293f88a7c24b1340889cfe227f59b145989f88d909dd522549f0909dd970303b8779fc2e3aa96a86094a4ac845386f12e951dc7f65c0c21616214b1294feb314a4851229566a97682a52e95088a5d52cb13f5253527eaea6aa50778ea22a93facd9a08d42d2e4a9dc42d3e214a5194212eb4066a893facc4483ad0a52cd41e66a893f8973ad1aa75e822688aa67e29e067f11d3b97aeb03fc748e91a9f9a8cb8197a8912547433c453e2132511284a031d26a9fc44feb362cdc4f9664a8224972ccea4ac4d5226a4da549f912a96a8cb26c47d139a9369513f89844ceecb2269b4baa49a94226d2a0ff1344552b3669131354492ea709aa24feb31664495244d2e9b5e812a40a26271722644aa48093653a26bd2128b87f898a988acd8b2d)
(k 8 12 0x68ac47faa432d2a197373fd5212a5499422e8394c714aa0566cd1134dcca44c93c1d2a2544abad4e0eb3fa0566243072b69fc4c8fa26ff4daf432ca726e1214e4d89b90af447642a983b5423418e7b3542d3e4d49ac7485a6a4facc23a8d4fa959a0971d665cfd078eaa413ea592c0c529d623aeb83c85aa1973f41cc121622cbeb31a259860cd6062cd0754a9c459964752585a5c54a06839354852784a3626b1d0b368c96169f7692525459cd42a4974fc57ace264849bace123460eed13f8992183b565aa1)))))
(br 127
(br 75
(br 77
(k 8 12 0x2232d163270ed5360a2c4b54465b330f152896ccd2b44d1f5a88d0fa96bd496bb4d54ac84999161336a895c9ca4ccdda6344e5a4146a8b53560f2d4767ea913f7893f07195a3f3314e3892b278284fe3b057a860c9d3376b4496883c767e9985dc1e4e3c4475013a8fa47c30c452b2d0a72564f19a69274fc17c751023e8ea319f92b44cbb4cd16f12262564f19107999139f9aa20d0127f135a8348eabb22683cfc83ccd2b2d90af420b11095769e32117b199586ac64234bd60c163f03)
(br 83
(k 8 12 0x23446542ed0bb3ae32d52428288d1f7217a91920e75c85aaa91097588d829217a89bd2d2776b444cca584993bec9091d4266eeb3b888cb5194844a912356a32712a3c89cc6502465211094b66f3544aecc6bd119559d6096938fb8ccb410b19a58466434b49df614a68cddd7355e856e334b11d78a5a294952a632eb119938a5c665afb6a82a6a25798216d4a952fb96d2c23557337ac5c78a327682ae228ccdc5d8a89eeb71f829171565dc7c5dc65eb03)
(br 71
(k 9 15 0x26ea516252b445a9054b4f15591f44d76bd1da669ea3460a21290a556a414cd12ab53d90345d1d1da12b2d3d62e8ecad1325a81c7d5619a6aa0f2145c3fcad1f758f54149692d415564851f7daf4769ea82b46a28d12189895917333ad038f8cd1c51f44c88a12fba38f14b4f50d57896a7113f96c4c7a8eb96c7c486961a3213d47118c5a9fe7efb8b89690135455c5c11aab8bd6c5a9fcbb84d2c346b611768aacfe2f4d11a2715dcfc16a46c7c5e9fd56355770314a5abae6f350bd345035d8bb25aeb8f8eb2ee0e1625a9d7370d57896b211aa8296a2d5d6719583562e2c4a1212cd9592183a544254a76a0ad11355363e47cc6bd7dc9c7a9aa47c5a94b2145822e6ef516ad5818b141481bd4d512790bb52a1d737207050fb2ee4eed68816a5fa5c245896b512bc29b2d4869693bec4b48ec5e9681aac8fa2c40eb641d2a8986ac0c8b9baed7b19)
(k 9 15 0xa9182a517a66a247a8c17699a711aa828bd329eab908d7a9da8491941c8fabe5a45d2b2128915f1934507938589772d4244acd1a4889344da4860f273a888a0f2d4248495f2166a541f5a23b482c9c5e9632d4a8bd346a208f8af8bc866a242a593a559a2ec4f9c44d6423449f4ae4f1f509510fb232bb4fa84448e246542d125a1aa76a5aa125acd939273ad2d1da96a8632958394c4a84b52b3322c829a21632d4152aeb468255ab211d6d18c890a2c3d66a8c816cff4b0ff3f26a3d67ebb96a542555678b462625af53549a94b8c935235729f1212366abd12b9692b25af59a92b45d078ca5414a3891b3f9a8ed8cb45f65f2260a9969d440454c8457c465acd1e2b9121389528ca86560cd88a32466124246d93a5424f09669da7ab45f62a43d505549a25ed0c388ed5489bb34f53b42acb146a6a54cb488c152a2f4ed23af511a54c15732b9992b17a66bac8ba1290909485273a99a2c4dafb1273d4ed212cd7db44fe152d14b52140c234a94a88d1c4a98292d4164e416072b25a23296c86ae57c5c91d415a343999053b606ab09511915f354ac86ae2a4d12d66095e355054d6c69593bec474d59b857b56322f65aeb8f9dc16a5ec25f616b2b99875af63e21296cac2d6228bbec5a95c7accc938f556e662d5d71f9a8959053b4bd7dc9c3ed2a6897a2d4bd2bd2c12ad58fbae320575aa7c27daa5aae476b44e242458cac1233f528ed4b562fb162eb1095890952b44fe3ec95ccca591147499c165641511485f73f06aa863eaf03d67f379090541c90a228ecde663ae3e8b1214fd13a58959587f24f1f7dcb55283))))
(br 83
(br 80
(k 7 13 0x232672bc7589bcd5769f0f149cce39b44295762355246cbb6894d13793a32a511933a36070503ee96af15f3346e2e232a51468d908bb68883a6aa6a045187b57a35524a446cd41b48da893d8dc1419cfa46c6606f515232cbb13582a331b688af12b4d3048ca4ea59084d63e93c14296433781bb42367599c75a8c96a324aabe2e12aaf24e5349527e32eb9088941ca68558ebad52d5)
(k 9 14 0x296af1a25e91d528d1629170cb57a0f216ac9c17a6ac86621dad152c6c14aa6a6f3d0cf3562c0c6888126b031224d50ad16289513f354849aaa5aaeb0afa58a92963634423552d5152235a2c575a0c52d823063626ea514a795d9d61da893ac83235520f2bb46c2ee6ea541c428bb4488ca6ebb46cf2c10b3cde3a8d93793bad7a4cc3057632c3caeea32726a4194a1bd831b689270c54d6368cd2c2eca6c454a6091975cdc46e9632ceb9ba3456e368c987544c18fa4e17abb176a530425632eb9b9be070514a0e633a964e236a514a795d83d51b315489926aa51462a55e8d1769398219c9aa8aaf54bb64249c83cb429b1993a36d508d578af9692d2628d8dbd62e25a25b17a5abc232799687990aec90a7a105a89c454c866a1199ac854a216624c52d60c6c2bc4d53d909e54a4849f838829e5822422d33184cd46ac5d13275ebec819a240c8db443ad1b4f82abad1b68c754a4143ae6a8111746e6aa52361d61fd3f358b9371d71941475cf60620b0346c4651b9abada28d628a6a5a8d0a89fceb93a369f0eb8e92d46d513692d4851946aa5aa44d1b2065f15e5dc1c4d90326d1b3f95e1e576a51374c86f429274188ba3b371dc90c1cd146bad7af10c514a6718a4f8c5295a227d175e9fe361da4a8852257a62a7d762ced1414a59e24293d22e8d11b1d68b1423419ce3353150a27c234f19aa5b173faf5d6344951d68d119528813443454a6746bd48fbb44dd1f8291f4de6a8caf4234bd9888ca048ba3e2f4d12066e7f5291f03fcdd1b1975b1606ab))
(br 87
(k 9 15 0xab52427d1b0124e334e2334d529602a120a1d72d33542295569511b294c11aaeb4a8a522449d829582876b04a53ad4229444b145488da73195292d75a55571f27e4fe0a2955628f3f50c4c243473b94b3c52d8b8a927ccd1d6a691666a541ea6aaa68e14a75b54f58b8a593a86560bd296428b4cc2a4958c8a94154b1b0b53166696c5c2f636254a53342560a52a865727117968d5315178cbae3e830a12ad4a758a59383ba3293a56422327888c9a48955d1c5d88395c9d7a44c4645e916f152850b54c52d5d68316a14b4b7a88ca957a2959a25af1334951e2bd62aae2e8f0895ea42314306371f18a484fe2f43d4ed3352b218fd5cee2d4a5041a033552b14a91122951ebd105534a1336568c8cd2623b4cd908cd9591d1213f829217699a7f1120a13ed354a415831f3ba564e2544a847a9493952899aaf4224b524e4866aa5479214b52acd24e22478a966a96b14988992945095266a364223c8fa565af58bbec46478a5a314d529632a9a384767e3053f909fc788a914b218cd1cee414a13346ac8408d2d906c54484753546c158247d4a9f1f62058a465aa8290552aa64e111234f54aad414b3d14a75a35aa7a8a58ec6415b9ac859a2948d7abec15677a38eb8fcb62ecb1d623d76254759dcb614a6ac84a91522257ac512b96a0a8ca54de4fc54ccc54d6c334a1544a999882cce4f2b2868c952eb41893af42d48d4f952a109f2a4bd38b1448495c9e3e5da55f707)
(br 79
(k 9 15 0x46ccb07f206cb07f28c51b05564b51975c7eae771063c5964fc8f47c8fbed460898c92d4253f62a3c08962cb6222a49fcd642fb5d8cd41495b1450952528f53b6624d583210a58282960a285eb513c916235831f0c52f5124accb196675286760c66073719652c529832b18226abd354c511af59fbed460c53d4fefb8d8ab0c155c7c6a8f5558d506746b1632cb8184ae6a20e7ab516b2d2a22e4839abc452d964196a2548f296ada0c54b2dab1975c5c2d85c942eb23c5096a3fa6c1bc798287114b012e5e21cd426b0fe1055e99a4b56a571fdd6839586a99a82a325b0f1465aa2a60aeb18a465aa50e0a7f6585acb45aa3a628a53ad071911b29a795283faec6f60c163e14a7f14284a0a8c9ac224848f219a8d284cea5142c135cac8f8fecb11ebb9b842af484b543f9773f1aa768c55d89b92a80aed7a891da829053b65246c9ec243f9773f9a85d8fe79232671763fc269aa50955e86d8290576b05f7270fb5185096a20a6b51cac12a62a8cd658e3efb938418a96ac6449d9a48454c65aaf125ab512795c15d649c4665e12150d8e4e284b518af19f96ca485ab1450c9e7e0e254ad48ea86433712d153219f8bd12a76b452193bed7707)
(k 9 15 0x15646505819d71f1465d8fe9f852c6c76aeda21124854b1b09fbed4aa327ebb5e8b512b8893590bc4338a55358a284b1295ea284a56ac6607470a53f82ad7a68a257617a68b166611aa10ab286334d0c555cc42acfe157110d64599655c64cea5818a32220fecd15622d6abb90d443ed462d440d567d9aaa53f86d22577350ab81895156bd518b52ad76c59f84d54a19a5dcfd8b1d046aac4d51aa5668a16ac84142d514a40b16064a87f09e9fd4ac568c65d7371ea6a97a5292d3d496af56a3d50319a4b56aeb0b5969aa2f63a7aa8c588893d56a0d2425034d1e31d529fc5aa5a2f5aa1b42067f55b45eb51468a590a8187f26e4abad9a2257aab065818eb40d1a5084297a66c6df620c8d1fcfb20622e7f3778a949b87527e66a64a514a7f458992352a156892957ab59a8475567da94528a56a85ad34a57ac0c9ea969c96a0811fe9a9ea95aaeb8c89a8fef11e2a32d48181a54abd518d12068108152912bd3f87f47dd6ab62c5c9985e92a2f58b2b13f5ea6c5ebed4609b5a8fb3167ebd34576335052d4953446a96a909a3191a2c575c1c10575a549c9f6bd5182ee0e95176bd0d1839d705588951a24abb468c1475b5542284a6cac82c7c75cdc5d92b534f64ad1f758399472b83a5444a0ebd5a83ad062d5971929aa494d83bc432e065e9a23469b050bd2540ab015ed2cd61cd96232828cd68d45d7370d123ea3af4e620e9516abd5186a99a950837699ad13fbed4b27)))))
(br 131
(br 87
(k 9 16 0x25a7d88fc9d0b82a545296b2114a9098a3b485a4e90a94c54f8566170522a96c5c3365b2120a6692d8b9952a0a582a3a66c2d67291274a9426291d3b4c512a62a8abd8c8b7a544468acd3b48c850ca616548a7469da2559b15050ca616f5111968539ed110f7298ab15f681038ad566284b5909055e893a16b51275285dd2795a7f0b4a9275ec144e5275ec65062565dc9c2cc93af60b0b22e54d7b194b88bc6412910256d1b7d4acfe2b0b052d34cd908cd599052425ad5938d157b277da3c93859a64bd0e240a4e9514ea92d490866c868622c2e9ed524ae4ea1968bd0a1598975497a14ea91664a92d54a86b25d1d62a4c59589fa9241aa42867eb3859be0a49c99840aa65b1715b5e94a59854a5c8d53859952a749d1350849d7b454b52b218cb545485493408347c2d164f9527d08b27d4253a34599530552820e2b0b27cb35a919217154b4858536430b50a2c9f0ba4c96a52acc469471365a5994ea96a896c5c216a16ac84216a16a90b52acd9a1c44894a33502b322a968817dc5c445053e837b565aa96284b906295170b14590a0a56e321ab0b93a3c25c8da1a3293a9c5152d4594d4e48ccf53114f2d46b157af1)
(br 75
(br 159
(k 9 13 0x5e92a5c9aafb0534a9055caec828a12d4b36a83ed7259b55023343352ab58886a9dafb1da5a8b56aaee4e7126e409e24dc813552a20a5a9ec2d51fa191f3ba2d7242531475275444b5622f4955a9ed1e26e409e247b4493a544f96221ae5f68d14a234d5295115a8f533458a22b519a94cb45cc14d54aa0619a5a8949ab2d4a95d6622290bec5a86511295a2889205ab2d0de52a23050a5908b588bc57a9b08e92ad50a182ae435542f10f1355424a8f141572414f11e26acb5075b3d8f12e51f0813e92a1f5da830ba76acd162e41be5ad516a6a97af14d84443c4d5bdd665a334f590d6c4b6221ab2d1726acc62b470a2a63152db2d6ac7df6a90b9769294451d9b9211da6692a2cc95478b50a54aa36522cca96a87691b7d28573157d8b928a52ab223cb976a54ac8ba8e9dab302ea85415c9aaa9076d064e8eaf60a2cca2866ace52d5252888b32a5aa2ba6d1f54a2e51b151525ec15e30b)
(k 9 15 0x10b1372b08ccdd6695bac26ed590a33030eb599360bd356429b3ad4e12a9b1aab385c9c17b334d8b32f44a9664cd7a7915d534bd3b6668b85884a5b2b1367da164b656bd344b3938908812962e95bac23642177378cc0c40d36334d52d5d6538d140d76354952f61727afa3c5ea427d88a9ab218591929c456b23c51952a2c8ca422e57b0b0d51aa811e2a590a6e660ea4b5029b12d6a84db557a28abd172d5408952e45c9aa631e29b52c8466a0a25b1976b45762944090b4654b1721214ad58ca0a96a5452b441632d4a972bd2a43d505354cd2f616b375849e12b5242f181cbc769ea4548ac9df6116a5474bd1a2ed0f2d58c8a2ccd2724ebd0a52f4eda292b93b460a48446b445aaf5171da5e826d2a5aaf6425654795d14414f524e95688f52d62f290a74a8b55e9174ad52d596c7c45505355f60d538acc465aa8375896baeb60d54a6c6fb2323565aeb8f92b2525c9e2eb0ed416a21727720cb33c85cbb45cc158327858356330314a204d54a878a94d55cc84939e240b45769f))
(br 79
(k 9 13 0xb5414f10b596a0b1f0b98284697241c550578c2c18296cae0a42cc52e56a04b6232b629ac5654595a6f0b788b909bc2d1eb508d2a5022351e31572fb9fa8c284f16895f14b2f2233723e2d4a19bd5e422164dbec949055c9219ba84354a59089ba3cb988ad48a8bd334d5172a5908a52d4c588bc67ebb08d6a823d1b2d5a91d4ac4a6166f2568ea52a525711828b914a6b29c8aaa44be2b0b788829458ea9429642d58cbac3d6422229b172a91524458b375a9114049b09fca622c508d2a642d5788a71162768d33cdc9da531527a9d8296b65b22cbb9bb5633032327896a1ab193c5362d862a0ad10d616a6b9bcac5a8d182c2c3460a6a860c7d0b29d4a345dafb3983460a23d6a789ac2d63e11eb522252bc4d72b222768d14ae0a335e30b20a2e57a4085cc5468c154a42d292e5dafb5186ac644a4d54465ab510120d9a1c4a76abc42554241885cfc4a9832b3789529e223050b29d4b05758d53b50519a3ecb94dd4a4a44fe0b3776a846a94a26c94a548f2e496cde2223c9576ad57727)
(k 9 16 0x11740c2362e81cdc3c4fb285772f1760d58cbad060bd90aedf71f08d34478af5462a46ac84bd23278b45d6464f1819bc96a4229c7da95a23c4b50b5668f15e9bc378b9295e24456ac509520e0a5a90514ad52f5e30b06aad4a59097a2d4295e23d4ed509115ac2d199b8b120aa52d4bd3b51941ccd162945288ea3446bd4cd40c5c40a22829277693749d3f468fb2354a951427893f21727828ed08d9fa95f6d11e262a3242e6e4e457d3685ad44299afb9f8296169dc143ca5af10f252ad44169e2956afb93af546232a5090841d35498abc5195288542c4699a6a98af118a6ac6503171ea9696a2d4d5486324460a9508ac2c911e485a160a454d5314cd788992956ab3045ce5458c8f1629ea66b45d628445ad44fdf61f73f29cf249c4d9274cc84486163b51193cfd6abd0bd315e23b440af4969dab17d8f53348cbb542d15d8f54ec6b1ea6abac6ac9c9095f4d86f3b64e1d63b57727222c59bad49b9298a8a5285ab191375ea22484294de2966f1166893c845094b196abc6068f))))
(br 87
(br 139
(br 125
(k 8 14 0x25a8a9e254b347aac446e4abd1592a64a66a2a1e3250895e8f194cb4468f71562896d34236434111942d424552a4551a62ca5ea8108daa51a252b312a8d5a8ab3c4152f59685f8a88d78a058a12b212644fe4253e2a8108dadc6c4498a59bc59a24327242ab14f1b09959810eb64c616654794ef15ecd45988ccb52a46495153254d57a2a4b30fe4d51a8f25a1fe2a8da559a26af1044d6e272d0cd0ff6f9695b4d52578cfca184d52b4f5667e0be4aa36531562c449398a09f46bc42ae428d82046985a3cc529de2bd24256de2cd9a866bc51b1e3279288d26a7f2a446953217a84acd455a521f5e30b0f54aa34408a7cd5e2c512a6295256529368559e27f3169a1fcc59ec945388f0ce3985823c2899d034d4a423c6740cd51aa11526285091e810e64850b3ba55568db362aa5)
(k 9 14 0x2342a846cd52abd0992351e50834902974ab34548952866ad50812a4f67590929654c4512c511b92846e4e84acd2511af5a388d9ab099a84ba3c6292aab88825d2aab1aa88a127a8d589a0c848eb88a9a7a8a544490cd4f589a3c9a8698889aa4b114ab2c5e93d8894a4f452b3652264a54788f1fc4c943352163fa95aab3a5ad4234d59a89ab346aaa4ab11a97408c517a629aaa718acb1566a82051a62dbcd518b6147cac3566a254cd11af535503138489512a89aac958cb25556cd08d65a26c51513156632e9e32cb317a5bd2a8f958ada3c5e92aab89ad6232d04bcd57a2232d62881102b1296a57a87aa043d429d031d84a94928c52d65b11a98b11528d222b504c66a614690288b1420511629ea2a4818ea94445094a909419578982d51a9747af5561024b5273ad1ac5075a54b388ad48ea4ea59492d29e32e66536430b11a4a897408a6a054b096ac6429602202ab6282960285b150629496b16262951142c8e99a49d0b6a875d3452b358a8111d4d60285af4354c509cc2e3aa540852c757b13479252961fe86194464ba8385c744d63a4c9522163fc754ad52d45288388a5ac5085b55421e44496d4acd080cd5321e42d8f21e5073552af5664744694b52b5446b144d4d5a5a3675af54ef1))
(br 147
(k 9 15 0x8f2244a4eefb1da6ac64929114eca18a88a90b52a3e0a24b0b4447dc54588a11b4972951f05a68992c51111ac523e1bc8325c8fb7c165a10288a5cb514a8dbed9a20a85a5dab2b11b8291f42e5642c304a582c6c31502445058d852b15e32b41882a6ab53b446a948294a8d88a9dd1994a54235292048d9e2899a88126af152b15f62546099a5298a8119a10b9aa258af120ad565a7c889aa8c85288989844a0c76c4e7e14a8395c6c5092e2849537a26284cb95b560a29ca504bc2d9653b543d8cb4494ac5788a51159ab34ed28211b3f82822683257691533444bb66b1b3c5f6a922624b2b44e320d54b98295829e24150b13347e32812323052b1b3c50642d2d4644192f05176464f198c4c2956a295e22950620a8092c829e30b4bcad1e14a629aa25e231911b60c14124f6f1538464e64192142cee95232a714a40498a024c4e28925ac14a93553c6c53bc44c54d12f35216a53b94d0aa49616a5958829c482c2e7e8f7daf429c8f2e8508ca9aa5223e9afb28628695c063af110b1227f32848a0d1e475e3055284a9060ca919485d20d1f050919494a4d52940bec268a92e88952bc58a1744acb48d8897891f0505d23694cd484d1e7a2234796a644191223cfea55a82572d4ac444ad2a508a1789151e30b7da044791b23df62048f26a8978a959a12b4bc6485bec8c94b4ad0b8292b52d0b5a8a52d4409548ca17457da3c10b52a249526420c6f4ab04418dea7828418fe37a543da6441a3d6a4f54126aa77dc6c25d021053ecd28f528859dc651c4a74cbc57a14a1e4bd19532f107121c7b4cad42559a21c9582882a1e16a1101958829c4a965866a0b2b85a5daab3)
(k 9 13 0xfb4154d4b4cd2ba18305969193ec536b2a2c147aa862a236fb669dc45545828fb415ea3ae9a1eaacc165a42d9a97105ab8eb4b8ab11b4498275a0cfb20a7592d4645da2b05ab9dc949aa2acfb2027dcb496bad2a334a535596979aa7c12eb588844ad61625d0196a322d44ba94334ee514a5334669dcf59a8891de161eaa5236ed8ca55f72119a6a9116288ea6b01968d512b6aa0ccb1db118c92b25c295566accd1b276508a125e57150ab4492e174c52948d3b476c6c284bad53bcfe0a12ea51da11b357a94a96a7e29e2a810ed449358a8469da899f866a949ad8c336c73f3b8969da66877b18779fa552eab11a7a98a529352959a4d53f768828f59aa34cd27eed1ea27eed44a54c54381ee6aed53c6df6a9066aad1e484eb404aba7e75c2c62cb441a363551b85c64608ab106a92ee7f0518a4d63219a959089aa54a933636fb3b8969f682a34a29ab0b07dc868b1925a8292d444fb4151a8c93f85a3d2e4142c719a982a5133528b199087746454a6a898dbed4ebd)))
(br 83
(br 139
(k 9 15 0x3acd50a58d8a975bd42f475b14819d68d3385e9aa25484a05ea8d4b86890246e3aa514ad507952b145293d4283d448a53caf45e9aa1a2a540ceb628eb46c40c0dea8d3f8d51aa44d0abd0eb25e6a26b096a89726b037aa34598fe75b1682ab14b4b93710225e6a8d1130eb9acdd2abd07aa3d2ed5316122ac46b16232d13d558eb9b93340cb0a6f4b042c252e29f3581aad7a28c9b9379ac0c830d12051aeb1d614a2951b033faad8a52d331024694aeb0fa4089752852a6aab2829aa9a8146c0dea0eb46840af52f096ac643f94f4687f29e3fc6e3a1d62328f3450a2363c9fd4b355e852a367f0d146a8c1375293798a366b0309ba366aeb6287f2ac52c6daaf104a91a4d48f6acb5ea11a813144b48d9a902d52f5460fec511947af44f88d3f87f12f4bcd6a21fca113d4651e9796b564e11b154bc4b5aa5ea245e9aa1fd8b3d0c59e8d54d65a27ca928c8aa627f46bd636fb)
(k 9 13 0x6aa0b511464b97644d156acb435506509da1d6f546c6c354a51cdf614b0522a52bec454a57da0a7f8d8a118a22b2d6a94afb18246d4b055d9d69f0eb3053e8c94112e5dcb411aa99abedea14a54982fb152a314a609531b769016ac8490846e6abb9ba02254254c55daae5a49d1b8c89ac841e66a4665abb12d306028cc9c1dc8926b1939892a6a7918252935449bd771b7d8bb12e60ccc4dd832714a1cc38cd5831b82af45da361379aaf4a5314999d68dc66220ba9a97a62aec9b865a3d2e14a46a5d573314a4b8379cd83270de55873528399bcab60c6e0ad11da235ea11af514a469da0fe895ecd4398a53fb149aa4e2365dcd5eaa19b84a4973e8814cd1af507f4a53546b14a6a6abd8c88d1126f2ac5ea5c4b897398bd55a945286f296322e4ab3d5459a94d938c52f4a5a89e49b89ea6aa18a93752c6ca0a52a88a58c855d3c5e943599a8ed0e6bd0de6d93b060b03))
(br 136
(k 8 12 0x1e445a3492bc4464fb10a54aae4a10346d5731424b91e2a59aaf44a8a91531521451a2a7592e95558a51253facde2cd11e3aca6ae493a3c8da4e758feb3958215567f1099aa3c3891ab99e847bac96ace32b510608d3fc6df620c45a3cfb29646df7150feb35a89ea9a98cdd190b34c67b1b11a2cd4b4de7b09089519163fcb4959f6204a7a365b155582d9163f8830ce969aeb68dcdc49e6aa6a5a8acac25a7f8dbede2c5)
(k 9 17 0x3d413d8dd055678b149e9eab50509a30b559e22adea62c749682ce06ab2d48dbee4abd0b518b1d334ea314ac93d84ad423d6a4dd1525ceb559e2cd4c88f2e42acf1989013c62ac51426891e65b34818da1a2ab75bd51a2d52d4744a942cd1e23ac66accb95a9b41465f989634862a2e52e32dd68d6a84ba54851e480a128d1012373759ad52d14b848b381c644dd061b51e1e566f116617278cfd2efb5e81eb036aa8447884c0dab191666589bc267e2ce363352d4647aa331f7589f8cd1ac8fa0a331f0bd3366e8cacc6a9313d51acb81aac7584b8eb25e57094183cc0d1b19ad52e566454b33ad1eb50bd2d48b81a562f4d531566f10599fdaa1e44c5aa7acfd2e112599fe36fb2ecd4213354691b143039ba5a40e32235594d460a8c9ac6df6152a10cb549418584aa5ceb2ce6aab166f16688d88d46606ab3ec6695259bc58a285193c41fe7e3d636fb1428c8b3788a12448aae4f57dcd5aa8107f5992b4791b1eb031353d6068d26a29a4d6bb0346dea0733bc6e3b0b023e6b034267a23deab59b88e91e9b8816ac2447e52196f53166e204a16ac0e3219a62cd5252cca5a3652d1b598a5d348da4f1d95c042ccd24dd9a20d8a4ae2a1fd2b0d18dcde3b0b788c122a788b9355ea07d5a8f246c55473f0d53c4fe1ac7f3386a9ac6a9fcf21fd832707d8a9ea9294f9ec6df6a5)))))))
(br 101
(br 119
(br 106
(k 9 15 0x2322d603330448da52c656a0feb58085a9531509d529728f16246449c556a599fdf72724e14228566cd131196c2b98aa320fb5ccce161f6cd133919270db157dae458d2111745ccc91cfd9a3349f93a6d93ad6029724a908b11da4fae4b3172979195649c21d9b2508766c5458d9a7f92325e4f215a852ad414a8f21d6aff8cc0c475624f42d4cf1909d24253632b54793b4f92f2707746506469564bcc43b8b3509564bc754a27c1bd262853e6713749e4a495f67f1f637a5c285214989ea4eb1c851e4952d13db1c852eb5668771165acf493a9e9e89ea5ca3a528d98c5453cce58d3f4b8408d29745c75730f02964f1711a2368e52c556a2d43d8b53b52752c65fe0a18eccc52ad48a9314549799bb6164c49712f1d25212ea92448ba3663150959296a16b2725c6d4c8a1282971425ac542853f252ed645591a2628ca3492a64da598ab0b2369528d0fe3984851a3692cee998a9190a6a349193891236631714248c947d0ae455313ba64f7471179e87728419a4c93b3356e7a978e8774fc334cab325e4a25c8b8ca043ba7a4852753d3116245e6245e433d8a94f286772673d8e8b48cf4f49d3d15612a55d0e16779292522cb58ca961eaf)
(br 118
(k 9 14 0x1093fc8a8a12d613331722748d212a122afb5888a94a8f21224c58c25fe7f5ac9c4551918327528b5668468cb155c852ad4234879fa4eb9888a52e45ccce162cc528cab90a58b90b9faac4dd0e2aa6d39890cbd0b52836a84b949d2645c43c2d56b584a5c9b909213378589bc9c2966f1d465fe1374f49b96a32294b993c24296330b4b9190a593c449385ca4d2f093fd6a1338aae42950b8ab342e53e8cc9cff7daec0894d53d8b8a52c64f0914b93c456a09d4b96b1724e9f296ab0b58bc4455bfe5a23425d2a47c92c5d569d22ab12d44f5fe84a2a1064bc2e6654c4ea5311077a5827487aaabaa6d1d06ff93a9632145abc85112ae9da671927e15c879982b93e97172a2a1e3f1517227e521feb129a57652a58cc9c908ab8a896bfe9693c5df6af04fcd612908cd928ff2cc7fac4438ce4f843c5542222a54bae64648ca518225e228aae46087790bfc95a6f09558cd19a2aca52469ba1dff2110e2964f111214788f93890a9495aad2e2433743c256b03)
(k 9 16 0x11a2355e2129721694bec1e5f6bb1272ee43a17457d8a187abce63ec93c6445ac44a61e4fd1f45c52cf646963277dabd1e22c99a5c94a9a998c14c53d8b90b1168d08d338f245a7e9f0f0a6a5c93a36c249c87a7bed720ef0325c225f684a7a47d1746abd56212971fe84aec9992f232165d8af1764bc266612f0993c646891659976265170ee93a2e8f5789f083575528b2cc1952ebb9b88b99c8b2844c6662762e4dc88cf612975c8a18eeaf22e849a29755c3e3aa520612b094b84b9755e3fd1a4545593a5651196a2aaf10e91bfc5593a22f118a88a9cc8a87f93abc8aa1c1b6221ce6a9796c25322229d48c0fa8f8488d1f4ab57c556225c4b911a29cc8194d848af43d038594d2067d58a3c4b95eab21e81a4e40d0e1a443ac55e3452e9d2222bd8215f2716309478af5592721c468da975cc554ab508115e5dc45f609d22e3a8ac3d0310245622455f6af4691d2ec4751e43acc49d0e4b5feb54c8274ee8aa7a29b0b3c85c91f154683ba74af15e8d8ec3c22a8d4f8e617315458329dd760f32510e94c549493e4552946c9d5efb52892a5b0908494a7739c745c9fe2233784c0c8ea222d446bee2a474a584877879154b4236622063b0f0a584d2e2eaf55b145d96609740c24ff96822a8d5cc0e4609d598a15d8c55cc745997224a8157ca61e4544fc93a53155088f2052ebb12e7f84a9212562b29878a99ff357dabc4252e4849ac24b0a43154793527a11a899ac85feb54c892a3a84aed2306520442490c2d02975d81ee4f0911747c5426aff46a172157bec8aa424951d4e9210bbacc941dd771d9b83caec4c8792862eaf94c3c92868a1290cdce626b09485fe4851540499927091a28d47ad54acd)))
(br 123
(br 106
(k 8 12 0xf12acaf1e30b10b55c24879e2759425292d3c44c50b14b433bc3d2a1170f5c8975356b211294947f91b350cd9ad056a19ab52ac7592eaf96898a3498847502b94b9254c55f0b14e234a514175a3a8157b161f1712e588cd0ef095590948426d358494d908a525ca0a6e4a6d5ac0c2467e0ff96cc45356aa521eb9908972e45047f5ab3423c7f5a93f788cd13a89295571317266c2c529d666972294b90b93bbae4219a52d3c4fee6a7bae2f0f9284494a85aac26e7e25d5ef104b184772e51e4b877909312634f8bc3e3aa9)
(br 118
(k 8 13 0x13a4cacc2956214ad16084391d669fd66254b126a2bc589fe26b396a843fc4892950a541ed0b2b71d4192e226a79ff5d1ff3d46a062e0a5c5d5e50a956623c4292a272a8bfca10812551e7fa0d4b172cc24e8f5284594241a95fed158c6488a42252af3fd2d08f849ff1914a4292f2108726e12485ff034584d99a7b224974a913222cd2e48990b57a6448632a559ad4a79fe14b19217034088ba2688a3447e069b0de4795f0b02362eaf4492e45d4b194a843c2c44c871734185891296328f22681a7e4749ac4d2224a95c2ca4a562466b13669fd66ab)
(k 9 14 0x2cca90ff4c50b8b966234ab25c11b4f98c5c89a6f2154c3c958af45850a2ca75995708b4b574b32ba81182459064b88150d4c11c8d40952ab142589354f50229aaf54bfe2f19015e4dd34d2952a6220da2bd673d1669d4c81b6229b1e23461257d356226d372e44d9118ca2c15e694be4e8c888a3caf85acc1b51e42c40d2747ac53ad11721f42c5113e8db4d47aa54a2cca912e26caf3ad2a5488f2264a64e47a1c25e6a4251193abd669921226c4dc9cd12a67e0a5c65274ac5c5391949d1ed175ac65ab51d65496623ceb088cdd0eb35a88e90922e6a3fc9d8babc4592249448c755222d028f08b8b8205357fa9e068d1524951d8bc3d4a11b35444a51117f93521cb904754f194ea94278de30abe2e811fe84a2226aaf4494a9505797311a6a5a26c4d91757a263a13b25033a3cde43d331d52aa48e8a75291129442c750eb355b143c55e2122a6228f1254448f81bc56a0af8b9a30f222346527f92520735405112a484a22d147ad54a42c5794ac540c8888bcd52e52a542664a0caaf5f462bfe3a44d314962244432c74409332509b88ad52e21e88a6f2526f1d52aa423b2f438a90c25ab151e23aa910309222b53facd56cd)))
(br 127
(br 87
(k 8 13 0x446baeb78866c465b470c1589314c94b27105265099391f1093b6328fd5c41612415da47df7279aa7c6696a4c4eb29daa14e8d14f195284c94af5135448fb52b347d9124654aed21e5288fc65d6d54a89b1f73511f559e287852b5452bb6335721e355e23d5f7274fc84156c541451c909dcded5a088ebc47ac3c4add7054c8a51dc52c9df63d4b1262465d6d553aa47a98a23453d2c469da7aa556a3b4d5093ac52ab50334ee8d314a9a3a3eab968c129414aed356431f077528a73cd2c234a16a876d1d4a52d4f2718a2a495ce54b6abae322949fcd452d3f46bb411aa5a5a7ef50c58f8c1a5a7f2d0b12954f277d8a924e46a9cb5046cf54acd25256d3e2365a102a52b69f8eb142366220493ab7219e94729b4311a9ed6e32d515b1533f909479687349c4c96256daa5951d5351aa998bd61f17)
(br 79
(k 9 13 0x22e509e2b11427d9e2b91e27d92353850cfd621daa160c9c54942829176a91709d22e2e4b5519fa0dea1ea2a5ab2119a4753d6a91d7ac5d7222e68a35050a59c90a93bd5822831d4b4558853351a19aab23a8ca5aa92dc5d8b0f13d8c8a582891c15192adea285057684264735212d50909168d8bbd455845cd646ed1164e88b2a54b055c855a64468a9276331711a4e93111aa533a9c4455682c258a09d55bd414e1be12a53693a22d1b0526a295094841d573355089b26a90a35560a799e6b2326b1f82bb583032325083464ea160822de335668233178ea848cbc484ae5aa46493cf44ecac14f1949d4a46853a4f1981a56c1246424ee93ae60aeb0a94d496b166e25b1f1526294aa718a40e46608c52a44f51984cd54b378289aa3254b549ab34449192071f33923969119fb15e2334d520a6a9da9b1aa528cd788952e4a582cd47a93d6a8d53b5f6294304899b8a59ec0c60b460b270fb3b54b193c88494f351094d54b051358e93790852cf64e8cbb49a8954d4a593b3542bb)
(br 83
(k 8 13 0x3c5aabb11aeb1da1aa8b5a85091945a94294a95ab5577210a95a8b53145894af51525ab542a56a730b1235ea232b56aa2e1e35446b1496854c65aab575c5c93a1e14b270b15a91a52c3e0a16b2708d98a0a1168d8ec3dea11a305432776b4410f88a354a2344692340cf556274bb2328fa4660aac27a6d5a8eb46ac45a98226c36c65273d893a84d10dac1978a1588c10f29d628b124f1146a960a30443cc13154a7924e8c962b518a48d628d18a2d4c59e8c54e8d129e9ba466746aadea08d52a848f8a5284c12c647050da42562b5060c163e1a35191aaddb03)
(k 9 13 0xf12ac549270f1119f92d16b211ead187833c14416571116b210f5356423165298c3c6896b1981d1c5a81fcbb9fb55522aca9448909a30f11a558cf03528a92d45a91947552d51055c96aa50d18e8b522c22e0b0334632b175cdc588a508d62aac9c8a59a84c94b35279359fad411aa52c5ea2d4b129a9ea95ab19818f51eab12d47a845c754a2956b190a58e9196a9194753f4b5317aaa4559524748d52b161e1aab9068cf632469aab126a2c65a29454b5632b575c5c142d55c882b147db555213a24c7b54b543f9764ad0126a96c7dd6995a8811ea952a42a454a35ea6acc4818a945daa5a9a2eb588769f6b92063ed522744293a9368ac429a55126675486747c9368ad54b270ed5a9d645897a4e8ca94137234c91952891a7e994aad57622c5888ca556aeb8b85a8829da8ea947f58c9c5896aeb162bb68848c46c154ab923e9ea8622e6a20b1f5291f4648ca6c8b6aad48c846c65ea425da49d1f4648cbacc128a9ec8e0ab107b2c54a3348cb55e20cd4c94b35099294da4dd2b2714b195aaec52868c7d824f49d236463448c93a46c5dea48ca5669170c1a08c182c7c2366b2376aae0687))))
(br 87
(br 139
(br 106
(k 8 13 0x4244d4e2b30999a91a2a557410c584cb475933858950b17689740a7420d6240a96131927e25d15a18388eeab1ea53e2a8d98896d3c4a8515493246cc42449923495ad87aa354e53e177d37885a6498a4a1c490a35ea8ca548a92d25a1dd1b159883dd3e4a25b318c92119a46cc4a897d98cb5eaa9a390915b32c749095b96bd4316b685c9424f21b88a125c90a34c5adcf44689d11ea95987ad1ca6d0c2763b5b4b8a0a7b5b75c65024551d23a2167728850ceea7c551b3124e314a9a78c52a4a728e1451da1a9f0b3bc942a48d90854944538a28d98bd492881037c2d473b9b4a7a628d14f27a68b1284ada66818ec64229191428d90893c851940cf54b0f)
(k 9 13 0x6f60b14a1182889da9512a16695668a97a8fb43d8a8122a2358a23a8d7a88d3b44551af57dae43d51a314f5408952329691ac588846bec7a92b1976a74668a97a94222a4ab34f58788591aed0a0a0490bb53af522a3d53acd7d87699a8f0f526a3d51a85c54eb47a5493a5a769090f64b4af2742d1e1ec974eacd6a990952744ec644a902fb12a43e8e232eb40a35ea4642a91546bedda4a5113b48ca4a232eb7a90b4a62a24f15889da955aac43191a2131d21293a669cbb45348d7a9da3d484c74eda9a3c76a3a93ca47a94b7696a44440c250614e814ba76323b53111a85b3454bd41430b47c547a890c9427e72ed4e86291aa71eb0b94c9df61219393185c5497962466164693af511d9393153d1d29f25858650ca479028d1e58a1225895d40c76332987a943d53a454f546888a244566a88a358a2268ea349ab3442d9a534cd25d1af50fb43e16474f5266ed46a9444c85c76721831d308a566b150242cc50b939a627aa3440919768cd102f546a5c6291a235da890a13348cbb61662898c54f50a18cbb51aa54a82053a535352051af511d40b144788f22a774c8444ca7a9ec774693f25d02cd11d8c8f52171d87a9552ab))
(br 135
(k 8 13 0x9518a811295aa649791d33652a513a6698a2d53252840b150b25c52932776a88ea2a2964aab046a94b919a52aae2b613c499a4a49492bd52e08d98c545da8f2d4745cd13a3c94eed554cfc45525669ea4a466c452a24acd23af54f82ad298ab3459ad48ebd53211a8f3351108ec2ceeab11593ca54a116572ac46a4e504ee9f08d25485a64ee23e8d42c8faa52e1528d539bc3ad3219a3693a7b07a9dd4e8d0ca4fdea454eb06d25cc4ee995485aa743784b3b9313d4f69959d1c1dc8ea5e7e42c4b94f5b1524a8de4c8f553d1d6629c9688d2a5eb474f5d615285c943fa4b3d4669a8127a4688d2a52e2870b1524cd1cee13e7d21709264b5938a14648d53a95ab21)
(k 9 14 0x1154bb3427e54e2afb9a9da88ad48ca948892d0a155c5497828234814bb3498bb4859f699232a5232d590a5440505a09057690518a4a91af114a3c58afb1e27da3321438d52223ee2a82a34769e282c2c4a94a6ac652e9f22a6a94a2960a26aa57d92d4646abc48ac168e3554e0fb55932cd078c751b0520a8ca94d54baa412585a12814b80fa8f2e69b1520a5ab056235489111968a1829e3154c82c54d3ec154a19a76cfc788ed7dc54858769dcf5948ed8ca94d59088abecf112b829057a8f566a5c3edea4560ab111582b5425c7d2660a4d5f6a554816c1e4ae9782a742e9014266a222571ec82a1c97a3a16b5087264a78289d5a85a98a7b1761ed4f2f19a4853b0b7da944c88e85b4ea65e2264a7508a50e23da644c85d5094a875a8651c47913238a1c2661642e12814bb55661ab0913b110d5849db190976a88325c84933551e50212e9d8889d52812a5d5cc24991422e582ed9ac1485a2a8292b53e224146299a174694e8973ec464a3551509d88a6b054cbc47a929529da204f5294eda4894bd4a510b4ebb6423b45288d62ca4629da46ae4f19abed3f27)))
(br 135
(br 79
(k 9 14 0x14e691f53aeb08b469274eae60668c1413af1489034d877111338ef3f12382a230313d88a3a22b1122d1b175cb144c9194e976588b1242bb3e8a78ef1d24f030a762c5d220daa94f46288bd3d5225c33a364e5311a4b867548795d9dd72d5162245822eca92c5374788d2a43c92eb32c53a25442b1491a7440a3445c9d2363a91103344e26291a5f23a46a6d5613b0522e25d3b1d1419084bc762e8d5c862aecb111a818b18ba445d962157176297c9098a5491ab96abd48b9523549b9096a86ac2440a22d1939fc2763a24b1d4089d256230b11d4088ba7622c55984961662cdc509273165a3cca43c98af10f293b55761eb3f08d8a9f48e93f136f11e6224fdab250c5889ab091526291a25ceb3b846b167a7ac5d72cd11a6289b314771832711760a363a66919234a90cec50f2848d160c9e6e2a44f50aa111d24632b3116c5478f547468905609195891729cf2630eea920a8d22e1ea8ec5d1ac54e879115495533f105454f5459271529792c0c3b9363ee4e7a84dc263b2108d9e88b25ca11e4a6a228d8a854a5ca12363a2a454a5c7923a8d7ac5d7224aa903cc9e4b0318a4688d3144eaa4d62848d53c5c13ab38c91a54c85aaa5)
(k 9 14 0xf54eacc7a91659952b5046b460a2cc68c256a20668c1468c7468a35ea2348591b171114767ea921654acc4d9522233f46b459aab24a26c8ea35162d51d1823d460c75030b0c18a9ea07d40b063a8d8b9050fa2d53a9b172758eb829ea8d8189b2344dcab2763ac16888bd453f22c4462a7aa0a2673f2428b45e3ab954a944248d5c8b94588111d2134d40c2c7aa34b58b875ad42ac81388f546ae60617c40a4299093a752650d1940bac40884a0616b924e2044097c40c9e16cd598498dc4ea7e4b13f4859ab524a7aac6235164741ec8b8ed8e7eb954b5441626416123163a40cd113a2058b1d20668a35ea414f51d68e88d8b9313acf581b15321034d9d68d1664a840c0c75b451af51d61d69525aa97a88abac51e32f581822c8f2365aeb68ad56223ac51662ae2a7aa3b2108d6292911a6f7584bd3b0593849d2531cdc6291aab7ac0c4bcf24451a3164a2362a06da6c64c5235ea0732052950957193148d8ec5c4e89b235ea1168d8291923460ca44d91aab8eb454a14a54ad4498a9379ea2844ec654ab308d47527528a525cb5848ab25c8d7a82963254a8454ad425a8122d8a8d75c5daaa7))
(k 8 15 0xb9212a11727abec232a53d582234d53d4cd558f552d722350b43a5c9493a424fb6a8a56093d3d46a9eafb5cc9c8499a3b47698b091115069ecd0ed608cd23682f5558f5334b909ea6a8ad3d727aa34669eaa908aae4a8cc4f546b142354d7a8a513af53144eb567b27918a527a29612d514a294d53691a4ebd6330306689ea35eab991860962f514a424a158b5632eb1d66a8629aa52aeceb4f86aa6c49df63b632a51aaeb90875a4eb511d968a599897304a593c15a23b5270c58c89d464415a28ccde4ea516a2948d62bae0623a7aa346a9eab50529ab1984873233337a88f89a5c2c4a55a854a3df6182a53552f27232314b5938c5137509564d5275abb612047c658a8d11952ad48c84097d8a46aadeb030a5355423d481b151a11e4ec648d2522964666ef512b2d47ac4d55abae2ea7))))))
(br 93
(br 119
(br 90
(k 9 15 0x29c25cd2ff2e4968954f42ecb44de0e7d84826c29f732e9f44a9a65b077f89a87d93c55729f26e2365cc9e2a212ff28288a3e0e3fcb94b8b9558b9172b317226cb993c5497873142cd3fe5a2844652d425434d5041e5731193c1d3eed12d3b64e25a7dc9e3623c9b22a22a7325e6aad11541ce72d1668390739bb6124f48892e48434c460f2d3b5fe41d1b26a25d0790bfc9a9353894125e4a4d4718a91525c4fd159793f351373fd5b4492f4190a3d9a9909f15d1e2ce362cc9741c4fe8268c948d92d3ec462629c7d24e8da6c3c9350e75306792c2d131113544c044f92e0d32d21629cab34cd512d18481a52e4246944cd48089f88cb5fe089a5e6a96b44a088925da3251364a91e1bc9344c059abd10f25d3625e4a24e8f2369b8aac449e363edfe5986692176cdc9abfd4221493a0e9b0cd3b5358d9fea120e9391176ae53e26a4d5fea1111484fab94b822e967d93d8d9561334d52f36a2c851f5731523655c9442a5e1568590bb54ea5)
(br 85
(k 8 12 0xa129c43d2f53cf44b90926ea13b890c3d4f1d21e8a8ff2bcb926ea59e8992bc2262253bfe5a1097fa24a515e5c90f529dc8a97252a9e3ac513f4b62225b118493552894a6afb13526b217dc4c8ca5e96c262a29452a9c26f114854a970914bb4425d722133710990c3d4a778eab4224c13b887a548ea254e1131d29c969374b63a977f84ba3c8912528f2d25a893b887c9430cb52e955784b8c54766f0903c9dc974ac9446d1d8c91d87a9d4abd060c6d4e284954dc3051943d0a455314aa9e1211547c4c60cdc60a9c4dd5a4b52a974883b8774ba555e4d45066a790c19b894c3d373b9d49887b2269794a2a955c856cfc3d89ea870f8e9254c61677094c3cf68ea9c4661622290ab4a1142778ecdd4aed)
(br 125
(k 9 14 0x13d44c42ca79995e2164f9f50345049d3f359ec6c509273691924e5350b4ba6c54d474da32a709f93a84fb2914e2c50b27d2e3eae41bd4e3b92e2e44bca61626b5326b1b24293ca5324a4a694d94c9d62ad1fe9391544c39c249ea5aff4c91524a9bc248493f27115809019a91542e52791019a9099e9954ac52429686d2264a4c450a266a46c8f8a89aa3c9abfd2e213372bc3c88132942671421a50b328691254869a9ac2d027711549502425217fa5d4acd12a5c84d6365cd5d278a850c6cb94dd6619aa114557ab42b62ab94b8af4c48589b2b453d42cd2bc5457acc2b47d8995e669fe974c88aae4ff232232a12e52e60850ca44d522b98ac9d3e11b49e623fd2f1904dcc4b33292f2514746e625c94d46e4f155890b43d1b2361a49f87ca41dca2a5e665364e988a71dc329a493a7e531521e4dc798dc4497a6229dfe4bc57d364f190ee398cab2a16119539ce5e49c3b92753936791495364ea14fc854aed2364954546e4e49c93c6d4a23d3f26a92c6c53cb6264059a0814d8e6a71358dc9c10a89478a51cd3f378491123614a4f9133593c25192626084f9d4c544cb5fe29c92a3c4d52a4c64a88abc2063288a9423d66cd04fcdd2a4dd1e2bc9f29d122bd662371114e8152c241a335938a6cb42253153cd63227e22ff3c8a2c6426c93a0c9c3fe322ce123fc44c266e282979633122484a32b393a3c2549b9889b60860a029524d4a773284a913091090d258c9476cb6ee424de24a96cfd2f4dd272ba3c8c92d89925669114668a254a726a42d2fa2a2612810959684fcd61213f2d8888fa5f2d29b278cbfd2ebd)
(br 80
(k 9 15 0x1074d95e25d377fd549bcd48d90f94c544d9fe1f62ab110f9294f8a8858e90910968cde6a1099bcd47fa1e23e6f3f24a9741c24e4fd4783ca61f154cb3446d291721f458c4ca695a3ec9e530f8a92524b292121024fa254f0ce564732e9de4b37669331ff270775783bcfe528d83ba144260e7b5cc3c92a361175d87877576669088cab75d4d5218491b43d21b2cde3aa5097329366894f226977f9294541ff493a9a31d839211093351f4719b2913b90a36456a61f490b36525722a92c2c5791e8d91541d3f94c761e12e83b366e0cd9bacc25b2787c541ccea0e68c919a0c252a4b50f8ac1c668477f97224a3a91c669ff659ba5d260ee83a551d15e534fb1913657c943e95e47a365cc556249cff127949ff0703ed4d1b849077f94d253072a694c564f1911b96892d34c125b1522ab94a64f0f232688b9598ff424b9609194750983cdd3e14da9c9c2e6931d237254843b83b97c653d93b4fe3a4fca419eaa4ed27a685954f3b8d92713b3da3a4fc3e524bd1b484a6c9dff192328e8b19391d23a90d952e49d090e657549486cb1d3b87718c90b04425278c90949e0e674fcdd4aed)
(k 9 14 0x8aae440a3a14166a54c122ab976a7c4462a1662cd4f1d628a0a3a8f2628a95c8ec1d9a4548ac1dda9923a29c9f13e8f14e73848448ee46e623b5a29f668409da88a3c4a94f1b57af45c85ca7e6e1cc7b252769fc484813fc744ddda3b5729f8385cd3422d4c929da9f081929db0b11139902445210fa45cc5731d3b849dda4f5662069b531298a8908c1a6c9dda9f05563721399024c5215cc754ea51621118aa3c6899421612b18e81f4659495d4cd731513640840ccc90903095cc754a44d094dcaca221e4af408a59bc757a102a50a5928499bc993463a7917a5288f4cabc52a4a2948f204b98ec259a47468937272669f857c957a4752758a3c848992c4ad2963a93cdc334af4c93e0f68e9949f52ca42669327e2a27d2a49d294754ab9768ff084cdc93bfd5a12a810af4aa3c4abfd62ed15a2cb3776a3a3b5021375364e90bb5fea514a2148910b09222769f44aabd1e44c99a4e1f68aaf1613068b094092724ed12a62969aed0faa5a4e1f66f097faf63212a0ed7f8d114d029566a7c1118aa3c405213463a650caff568479fead66a646689a8de8910157a6484a22750f234a551e224a2c4c8491147459c4d09a98c1a2a6c474ca107a2d0484d4d2aaf0af26ca0accca4252acd4088126cad133569d44098280a22957faf65a97)))))
(br 131
(br 129
(k 8 13 0x22a7a8f576a64bd1ea2e54a5ea9c5c99a7a92976a7c3b55a14a5cc85194fb542e54a27d9a23c4fca5ea14a478f515587c9d3f2917294c55daa114a3ac76bd462b3494862cf6222a5dab919a528e248d362469b1c572d54f819b2794a64bd1297aac490952485099390951e32d509ba7d9b1122a9491117a4ac264eed47ad4444bd099222b54d8b562a7d9a13e4ccb58ca42eb25290b35aaf11d61d7298c85ca948aa46b10b117493a0a47297a9290b991a6c2d49f16ab98485acdcb98890f12a5ca7e5327769092e4505d6849fc78897c26469b0ed948992d6422d613271d62b4bd84c65aa97)
(br 104
(k 8 13 0x1428f0ad938ad7fa5c7d8c54147a99afb3c4255ea49d9aa1478f5414c52854e28b2723acd026e658e98e4eed24f0524ef54ba645a82565af50957aa844a5ea17493cfe5ab54787f8cb1d4149fa8a4fdfeed04ac9ddaf54bac4789fe5a8fb2d48ca4eff16acd4787d3347f99a24cee598ff31c9c3c62618c8b1f5ff194baf4668cd514ff7691d21eed7a84ac9c93bd4534ed4abfe0a1f466896c9dda951da66a043b4cd12af54164e25632ff4b84b52a25439cdcff3ebd44a64e25a8ecdd297a919475feed0f594a3a0f593cb5dacd5092d4144dd9b1125a5ea0a336228f1113e87d175ea12b1166ca47a817eba17ea27d82bfd6a41462b35e29f)
(br 144
(k 9 15 0x1f6a14745c9e250b3426dfe2e59a10f1d64eb94b44d92a5cb3622b51e294859a5c59a863a44c84847aa44593e9b7fcb56a4dc8f0a14f84f916b528536ff0b327d4223cb322c2ea7d6a49d432868b2cc50cba9f7dca44b84fcdcff50c75ea23c50abc26c47c456a50a2c09ba2a55e20852f92b6b26f1d5089523c88a6d6a9f66a64535f643ca6bed7249c9f82555f0b079284fa9f93bee521363ad1385ca429d5e75d35e213efb7a809b255e30b45a5c78abc8496a9f6689ba9cb9032a2d72970a75c89f9ba863aa50979524d93eff335f647415eb329c4be461949596a6e8a8123a5799a28a814da3c0694a88b3acb5360c645d949f8cbfd2e22c1029727d36751fe759195785b28234902974da545291e15f0b4a8992949f4db35e228a9b0a734897a2d3f27d36ff0b326de27f89b4f87147b356abd15a4c89329459a6438a4e506329557893a54b94f85793e7d1364a8795695214b50d5e3bd754a8b0a94794342d5e26d3e9929de221281031902af4a893c256625491a0536136429a42bcc60c7234da054ebd14e1fe8b3c8931095e9667f1fe5798cc2ad212464951e291a6d1622c91a054ea502f98c8b5694e48c38a1c38abd66991024f884c9c9b9189ba0ae52e26ca52e44b5094fd36bd11e0e2a70bd91a6e126689ea3c54a9c9994d5153d91a6dfe1c5728b19a5c88727aa553838b349eae51eb30a929c9b7f83ca949b94e4d9f4cd4264e1fe715ca7d6ad5)
(k 9 15 0x7dc14cd09b82ad47a8af21e8f5689f09b94a3d6a9904aa5dea212973c55ab104cc3cb53ee5233450c7457a1f0540829cf25aa7d724a50505d2b6531578a948ea464a62a19426d9a811528f9688f2a32912948d3654ae61eed0af4c9150cd4793f277d8389372d1094dc8c53a12335f691c9d2e424710a593c056a4b45699a52ca466c8de2d524e0796ac9df612b2d0d5969234d92327cd593c24b294a0b326e4681a286326dfe264b12044dc8dab1d4b8355363564f095a8af3aca942c12e81a2840cb5aa16dfe9b8288f8a526e47051f626d2e13e7fa6ccd918a722e272d78af4204f1578fb3c449d0e44536b50ba4750210e5d4456ac5478f52b4ed11d568951725d7a88776a5d624a50f09594bec94bc54a2644ac3c5292d4cbc426c2e84ab3503277d8992272d1324aca5e213676a1c995aa3c524589325a9b493a54960b97d96a872e9da19b2d15e4dc747d8af4cc9d02976a8f5136d5314529aa3552e19a8150c24788a19482e54b27829297a98a2e48aa52a56a84db54c596bec49d29528b928acd1d65289e9b5722559b290cd47cb622b5087388b585bb53e2c4d507d82856a64b10ee7db54574faa6a962a2b4c50ff7db565af10ff22ab976a842229b4c8889113d9f56244488bb4ff2940fb2d11138bb51eb122a96b550e414529db150fa1db275cc447a9ff2d4fad5520d53fd2b051fefb23e2649b0ee889f69596bc4137275a9aa25b1178a7c2be0a49c3564f09445f62272d0a93165b1178888c9c849fe0fb2d88a6c88b356a8f088cb612446262bd13476163b5451da95354fb15e529412268f3ec14598cd47ad64e2d505262588758888992b2d0fb0540d144451396a3aff11f828ff12b1122289a065af10b593a3ad54da5d7b3f))))
(br 127
(br 83
(k 9 15 0xad25a8c91d789195ab543051b255ea1eac1246957682e8fb36c14bc9e31d5291b42452bc5aa3c5091832d05f4c92a46d0aab6291f0d3190698c8ed4dc8c8fbac444da78a956a9f04fa9675cdd2726d4a5a89f1424f952991361f6512866a8c92a4dd0f3ed3ea57a85a92aab24e8c94246516a513d91a1e1b6322d5274c4c12966e16a6d29426d0ac17da7dda15aa90c645a5c4588c9f4428fb232953eb56ac843b55a4156a62836a3af50aaad246ed23a82956c54c882ad42d67a2ae3ac50f2509274abb53ed116a4c8f15284093f3d55891ca4559433524231646879533141bea66d8ca95ea12a62b048da462a260d063f5b246254c560cdc2558aab27a9926e5249bd448cd74fa2a31f07b24e9ba7cdb19a68a8cbc409ec9ba7e7aa582890c3c9a953232474f13252a6a549230d2a51425a94a2d4a1305ea9f93cdddb032329691e54cd54084fcf490a6b194288cb544264e57cd5121aa99294629aa52890b55327d23c52a05e20fe991f4818c1b3aa6811277da264b4c122a2410303919d66093518275d4c849830344cde0a2949e89f9bc147d91f4f4449a33782c9c3ae6e1a32312aeb295e22b4897dcd484847cf4d182868c3e3ac50893781f58295224c62544a917233491d18c338c69513db78c68b5288ea1478a543c4cea54fc64f20c5464d303052c743c4e2699a8a514b1d0a578a3a698ca2c1a66a2163262a7d5627c952329a8fa4d4899f71934a2c1c47d318a8a42851f4d21443e9b53e9b08fa7a969f536eb119459214da942ac6f28aa8921969092966a63979211a3050631c6673534863203356aa256a11f0d235503214da2c34882c7d363c4578cc0c464b523a40a969a2550112b2d908892d4952966e22426cadc6642816a98d2ebd)
(br 125
(k 9 14 0x13f13676c6c8fa5c4465a84cdc5345c92a449014d92d62c8e0a14b3d3d436a62ed8d93d84c9c988f52b456bb476a7e462bd4a25a93a7c1f60a7a89f3565a3d5da671aa769ea1b4f52260a226888f55b61e6d18a4f8f143daa8996a1e7ea9094a468725d324f82b66a15b414a9524fa6421ea64fa95ea4d43d52308744a566a991354aa959a2644ba84ad26c26e4652aa45786d4394a2952e9507d29493a6ef550893c652a49d369f76c844a8c5448c12253626e4e088a167a44b144a93f4d913274f898d4d3f27e4495337089a6880c167f27478894d490a6aad15347834abc9abc45152d7898d2b19266a3895405139faa62048923288a546ac069a2044095c80a2626b4525b4d4a9a6429b4baf4a98719f844834c867f352a66e20abd2c64e0be44cd484b145e8f531482af44ca92ed1da5ecc4be20abd448bd3b583274f8ed334ad095315564c8c53b53e3b5625f132589b449e0a66a250e1ea485da4260b511ea8493f27e0b27156334ad4c8849a489a6d7a3b4bd4fcd409578cd57a13e571626d76c652ed1)
(k 9 15 0x233232e4d114a7a99aa12ac4b66a285639086a99b4181cdc4c9a2334993454327066a5454ab4d1788d155a1c28495a093211952a2c9f13ed5908a5264b11724ac145692ad5819194b48b2557a232bd3d42f52b0568a5c0d53b632951e2458f12ae7ea91562d476a6aad314bed1438b52a6ed22c3b55a22e32bd1359f85acd4e20bd2fa2e32d14bc4c2ad7a689318191923262a7c2b4d51626aad6330306f78956534eb5aaa45aa3278a0ad1439050d54b5d6b59389534434af4356067f1aa819a2714b899354ed22c989053d4ed1e25aa1e7ea9262bd13f4657a97898d127c4faf42b49f6a97af112a4655a5e8bd23ad162aac4f8d57893519aa12a488a42b515a5aaf4789522a56ad516a7a8f55484f622b562a7e7e6d11d5491d688d14c8a93343e932848ab3c5a2c54f8848ad8cc0c4fcde4fd6aa96a89f18a54c14ab2d57a890ed26476ac484a428cb560623a3fa32ab23a4751976ac5a216a7d0d13491d3e8d14246a9f6067f5ea5c6a90526a82a648cac4908b12b4b58cb560623305232d50ad9fc75523343a8ab2a8ab668ab62c75a2eb9ba3c4c4c1898a92f4414a12d63e4b488a3af1464789012e60a5ac7cde5245e9da5a984b991a7c1a313828d12f56b47338a52065e9a2264609bcd14fc145e8829b4eb4fad64e40c9f3445293e1f606688d5294ed34627050486271d528d15698a40c2da648b1526f6abc4465239aa0668890a06a525aeb207238f88b2462b52d9faa4d189ad50e20a5ac0c68ac41f4b581b548ca5a26af12665acb642bd08b6882d65a8e9234b5db215ec4d2e9b)))
(br 135
(br 83
(k 9 15 0xed1da7a86f2058a9903ca3b273150278a9449d095a8ad558953d532254b30a18e84dad6124ddea9f23a849eaab76893d3478a3293927446860feaf75c54f523213e79284e609f3ca6c4fc650255bb4788a11e64e1434f9e4f14dc754a1195784cacdd62ce4e972ac22e2693876c64ad84ad45aaa5ab210c5888c51f460c9ceb3d60a3d45a95a62bad562b4f54c8c10795a956b913255bd5da54ceb3149e9d693c14ed2863ae3253ceb62aac27d3662ae482bc54b0312a629233ad6a3d4957684b5d6b523a76ab48e8959898275b155625a42bd47a8f54abb4ad096bad56247051d691c74f2c54cb440ab193161225d5e167051394655e12b4d1822565b214da5c2a8a58c88ebad8a794082d69a989824942335337a24e70922223262cbd1d40a945a87925cae15262a04deeb9b8a526d05076c4caf296322958a790b38492152ad6363148e9254c54f44d1d3f840a2d8aa503cd4c9f92a3a474fe1dd8aeb55875c144d83cc649b52c75e22824649740c24103194babc5464a96bac8482063297578569fca975c85aabd)
(br 75
(k 9 15 0x47c849eafb2331314a3d5f63d4fb5ca7c336222adda4252507d8a99a7abeced5280a6af92c7daa9522a828ab0e2b97a8b94fc939d6796a9273ad1f0313149df63c46ac9c848d5579d70b3b9091ab271f6af44e324b51d1d6ab3c4d5568cd216af47af44b5d68e91d49d9a2adea3ac849d71916327478b53b4cd16276bd5f63b42c4ab3b91d3c4ab9f9fc589da7189b442b32d424cd5e8cd2170976890a4ccd3b437af63a16a2b616992c6520912be3a84bb4849252555ebd0954f90b4dd7acd4088c99abd1da7a9d6b14788eab4b52f4cd7891d3348ea4aed16a715c8991daad1da8e893c855b09132588b14abd4494f217a56c8612eb121969274861212c879fb34908874a902212769dc2d6433d38ae449532232bd2e5021e4814a9252549938abdaab324a848fa768813c48eae5164a492bc476ae60621276ab4569db0315ad1588b11da3b64258c4c4752d49492d045064a82a2457a3339898c1424848a72d4aa041d4af22e3a4a8a51170589bc57a9b)
(br 79
(k 9 15 0x3cbb455b44508f2524b959d3c508f22e43ca56824147aa55a31f076b44bd1253c973434d8790c5a48c55c92b4115e4d921788af55921254cd295423cc943163a7a8c566b463e3546abd5f63c4d50cd3b5431b18a769aa7119a478cd3150278d241e50294876a8636788af294796ac94669aa285da3c58ab959d9c116ab11e7911147ad47a98a222eb5a855a5ac566b463e099669da529e43c67a5c8b919a5cd5e227694ab54d8d5294a898a8c890b568648ca53b47897311a78cd1aa611eab914b3d0c2edb3ad5662627aaa47aa12c50d5848a57a890bd5db677da1c0f25aae447923306523b5734f4d8b90b97a99a52a846aad42949540895479aa1c49b5c9e63e284790bd254f2126889e56a8f052c94f24956ad506a94a799291d336121494f48e795aae5662d4628d176ca48a9ea76ae4d57dc9c5a9aa6694a174a57a8b93343c982f50da474f5335122847952c94334c53d6623d582d13b893a946a9dab90d15e9aa3458b091a290bd5f6314ed3551d33485bd4669196a88e9630b2a5ea0da6f4458b310e23d55240cbd222d162a251e05cc946694b1d8589329496c458a296334f10b3159a52871315733b23262892b3485a32a535478b169e770d55292d1ab09669092d43b9e573270fb529094b521464d15aa1d6737)
(k 8 12 0x2c4d52949b3ec47a1c96a3a4758a769623c4ab52837c7c244de459db136a9dc078c5552ad0ab669ea954c808f50c553255a55da12a93bec42ca97da2649454bec93a26ed4a9dd4a2e493881294ab3ba541b4eb4a82eaad528f6ac84479363564e1e2a52b455a243d88955a3c37982306a678a6ca98c118353354f2788d5294890c592bad56953baf4949722054a5e84a933216a8408fb28f25788796aa9452af4ee1943c55a991022168cc6c7dca4ca2425d414cd4748ec95e2a50614c8a93789924aa53c8a5264951324954a7990b550eb3))))
(br 87
(k 9 15 0xad6aacc84af42cd7b1311144d7b190b34c96252a8414a09b6a9bc50bb67f13548a707712e44a3c9b9fc4d7a264c5099328a71129940a945492a20532d513225d4e0979ca04b3a24debd59c142533f4c90b0ad85ca54a0ad9fa64b129552056ca4ca0c597cf4a6a6acd40a95662e4f5162828a125dda951660ff2950a9420b3f4d502c54f9350899fc14486821e46509b90c96168c885cfe0b452825056649459c167e2ce6b1b5ebec6292a3c42e64f05928954d8f5142a50812e64ec57d88e9aa96aac52a3a6abc4528b6294d51aa9b3788e8a5254ba7755c1458a221b60a4154afb20a7889f295f623c1758a529aa7755cd552088a559aab1414d5f622afb3c55a3c410f354abed9a990ad0eecd7882559b0b19a3365e4f9fca97da942329555866a54ad29de2d59082551e42e8a6ac6440462a5a8ca54ee12e8b47aac2ac4d9bcee1bd4e26a9526b0123a9ac2d2ef10529e48e3784a93f449dd560691bd129b24f0b4bc14254ee9387711f273c90b4b84783c4d240a42a54a81c52b45449dc9755860a6c972424865e1c41168aa7a9a24de25c254e7274fbed7b1f)
(k 8 12 0x62a543d60b030f55a91d568ad2558ad10b99aa3a15678cd45c834cd5d6b5888c553462b051d2e4918c52e862976061b448b166af582a7c4d8a909582b45037a8ab2a4d140d5a48cfb1a275aad8a991115a87ac6c36c9e0a49df6475e23d51912588a6af1252a691926ea6978f5183274fbee423d456b143d66a1fd8b2326a409571904fa064e182b97ac144dd8a3166a8295af181a941ea56a5a6f7d8a52acb525a8da4efb4fa42d5090a25231e3313791b22460a0498b5444c14f11aa1be46b51134765aa2895205e2405056aa5d3641493921a2bec9b890cd5f682c6c7d92782a048ea32204792558aab069206799aa3af1528b52822549f96a2248d4181aac1de6a4d6220f23d93f3581bc5d6bd))))))
(br 89
(br 119
(br 102
(k 9 14 0x10efb11b7dabc9b9215ac0c4dcce16aaf8b847572509035527650ca48f43c3c1f685cde1e9710b2849089d2e4eb0f8e884a4a79109496169720e20e853789aa1612a14088741c8394b87a16970578af26e1f53409155c9378da8423e42b576a7c46c939fc8b9b840c24339254a53d48a42ed2520ff1d495224f52524a8ec25027926e4de52206122043f9949b928af092a53534099ddaa187890a031b20e4fa028f5a843e168121e8f22e4de128aa4e27485cde1e7f090c3d0e8b87b93abc26aaf25e6749c6df6a52124966213e4952a79a089b24b0f282a30931125793844c952d8babdf6057a4d0b8dd050924a8b92d06f1c51f3d8dc056a11d4793a5ccc44d9f64b53a48d730121243d094da1645d0f42d01425f6814baf48b91645ced83a1622e7919c41e06939fc970b928e16485258192183cdc21c81458970653d902af76cb54246c2434b42d2e50c5c51d5e4b84f50e938d82bd434f226172513d3393d43a0e4f54b42d2e1fc3f92e21c7b579948e8a996a4a890871fe530750bb61e21f4108781a8421f5950c54194ad4f67621e3622c43c6e068596b51c9f0fe578694f516a583c840e32145c439271b9e83697a8992893a9493897acc8e2b015a85bd2e3fa272746c98889a0c3c9ea370122e28e4e1422861f4729f1725a328f25a943273f896a630f1463fc9d0e1533127e93a84878579f85cd264e814bc55f6d5)
(k 9 14 0x3ec98c3c5a9157d883c861f4d0ba40d5628321878529032ec84a08f3015acf44b84bc3d0350845a1e5792e652d497a6a1947594a862aed11641d235081961653c6d5629c24ccea91e450abc559da8b0ed858769946d45a5e1f1d0fb2ad620b58aae450a1e46d6b092c45c887115489367f1294c62a90a5a97898a0a6f1b2429bc0c96c3c2164244e5a8ba5e12ab76b044c840abdaa224ad098d763a6552822d0f1d115a9a16a688acc4818ea9492a3ad53c8af056a1e2646c9d84a649aa4a54901938409e4889962aa51154054a5cb55f61274eabcb908f849098da656a14e8b0a923b0f8b91129f3d539fc45ae42e95a14a54c74ad1118e9fe364c456c4c88c242967a888a5205114f4ad45c761e8755b1419ca39395619d0711e2751b354ff275a91d40d2f0fb2232598a3a24afb43c92ad4449032d84cfc37884cb4fb2d4ae2d4fb6ac9d2e2d4fb22e45c8ca9cfe0de3fc5ca716a7d99d0b1b098a3c81428ab23a8121647637113fc3c88902878a37d892c056b2724a1032513b41a9e3253d19559015ac0d4a10949d46fb21214e798ec3c8491d3c90912387c750a975c8848810aa9d3554f4b46c4754b270a5a049d53a1629c616a917112a78d8611ab273cc3c8ba4a43c30cec83d2e5a06320d4f4b22f398d815e828f22280c6c80b564eb52364952d125a5c3c4990652cf71b5391b4b62e1094669a9a9ec2ba7c2e8a79a8891e52629c494ca5740d064efb0d541892c3c92a6afb3c88ccd51d1367dcb4212577da172521ed540a5d5ebd))
(br 123
(k 8 12 0x2962e4c93745d56ad111097c2d1e27434a0d3ea568ad42b6a2a04a49e63a4d49aa3d6a23c813444e4818ec3d4a2942b6122963335047d0447dacba15a6911e999a82150f0f22629e6e7f1528f4094b1d55b1410288c961e17224aa1b44c64dc456a217292168993f4d64a24b0b11ec54d62f1d16a9284596b139a89aa4a7f8bc4556284d104452941c95a30f13e4051147ad54acd0c58ea5a0b94fc2cc59287f15e3f9369d0be4d95e26b37514fe8113796a3a1a3370ee4dae64b0f4b847516c524a4bd36971369f10914a66c5e7a4f48926e4a45d110cda0a2325a78a7cd52529e9fcb62626b2114f1d11287a172526a4d4aa4754b099b9fd564449ba0246e233511b808af0e29f88cb44e9568794e578ab4fc956abd)
(br 131
(k 8 13 0x4a4935ac14b109d27c515068f152274fe28a8f2763250a963a0a527cb14ec3cb57ab441524aa3e0a4b56a2ba4c94f050a794a2af152b1443cf1689115a8f152b34334fe2053614f2d0c5409375bd3b1d8792d5a8af25d2b28a26d2f2d0a71bc974e885a5c62a9d031d12e4c96a1826f53c9e0a27d3d13e8885aa7ca793c14538cd29cfe50cc518a695793f2d78af4848a09bca7829131264394a8b14b1725aa77884fa9a4867b0f0bb055c87f26c8e92790c3c4c92d49d4e43d1d49e8305117968a39a485abc4da7ca790bc57a4b490a16f11424b5e31766927424509e3150e32d04fbc59b294656ad5)
(k 9 15 0x2f56a464408f22f4d545b15562648c98aa51e2bd212d525a88d7cde3d4b53544c94a8e8ab3c5aac547840b14b108ec64f162a94d509ac2488d052d559e2bd3f885902495e2a51317896ad510b5a88ec2de2bd5791117a66cd4929eb0b22a173119e90b44427616d192892c2e82b50b52f4ad8fecd88cb49293526acd0951dcff258889aaf616f11565a8817a8a514ab568c653f1702559b11172934da3229268c76164650b50c8c9050c22ad0b253341069d3364ad185d9cee16acd15a529115a892c2d9ad14389d334bd2e43552d2759a3549d5ec94991825e8f14a692b511d5296a7a88123a9d3c64ad1938931c46ad3c294cda79fc07755cc5ea204a514abd19a5053ad192c2c5a9ea24aa568c662e41492a2e45d020d32578b142a50b409262045494a8713953d0224af152c5d8ad5085c94ee1bcb59c842e4ab926242e42d5309314848bc75e2bd578495026d0bb3d25a7a91d4449f9290b27e2e4456a494549374c617176ab34334b58889d0eaad8e9114f9323d562d11260b12060a1026992d1d3613a6ac951711d4eb44a8a862a2699b9ab093f905044a066f1d0d52acb9288c226e5cdcd2653429d050254e232585af52e13a58bd493c144753a5a8f508b2763249cff1d52b4440a4e54b5492962083a3c85aa2ae3a4f834d1d112949f13a828896a878a7d4b513f9532a64fa3a9d20ab91479ea3af105544cde3fb564ebd1024b5324f54d5297a2644ea7a3c69aa525a3c60abd3484ea04495a296a6424c81a78859e9a2bda08a51ea305a28ca04499e44093a6f2fa52aae3a1bc4953a14b3d3d5194189d27a8529557176ab154f0f))))
(br 94
(k 9 14 0xd5254a70ff4a88fa2ea76aa343dd3a404a72424ae22957f84adef09103076aa6c85901628c518b019682362e7bcd5250898b9eec522e7b98b2d89884a228fa26f71119fa2647d2544def414daac23e8ba0d0796896a3438cd54e4051112e515ef250c283a2688a7244d114bcb536b508f853aa60e0c2832e425c6146a9e7b216a82d53662aacff15a538832429529e8662b553912a54d36979687fa6ca52367fb14498936289753b563a0fe8598a14d52ab04ace68e5492e8312e1fca0aa4ef13106354fe20d8a1aa8354a9c5597251c932067229c7baad52102b9103534ba6e4b0f23a4754e11c9720c7795854e8f252164b525a390b4bd0c1375392a9c3f92e2a7394b54e4bc54ea325a3c4e1e3149ca6c6a92e4468662cb4254b988cac49a1613a6ad058a3fcd50ff9cd4d4f1d83c141dcb59591d25e8ec4e1e088a6a8d1f53667045c2cb54186ad049aad5369713650c9ad9d1644535a7935354c5a09de3e444830959aa22476164752d41c7d138b822e164a9414db5462936446570511624ca0c7d3644c5191649c5d8b2d83890c1c50e3a0831ee86d590c3c356424866b1f23a2548386f89b165a9ac5d4ef1)
(k 8 13 0xf54551a859531711726d074fad427c952b50b11f41d434ba2a8d90836c9440a825751a569072b48da6c85530f257050a7528b15a84aac455a95ea4ae0ac114d4696a1dcaec1e0a41de241483bc5aa2748989abc52a8d11a8e89d2350611a8e9851e4e42350647d052d3c626811066094b15641ce5028792b49485cd5e2a512a4e48340a1e2555626a8d20ea512b9aa5a9524a2f91e538a7459068178b562e1ee8bc6483c149a88f9de4af11418ea4a8b92b103178c8839bd2b828a7494455253d9071778b548f83bc95174e88f1418f9dcf7227178eaad52c5))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [121] [103] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
