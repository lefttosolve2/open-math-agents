import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1.H4.R1.H1`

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

def rootR112 : Nat := 0x811000000000000000000000000000
def rootB112 : Nat := 0x200000000000000000000000002e820000000000000000000000000

lemma r_bits112 : ∀ x : Fin 218, Bit rootR112 x.val → x.val = 108 ∨ x.val = 112 ∨ x.val ∈ ([119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits112 : ∀ x : Fin 218, Bit rootB112 x.val → (108 < x.val ∧ x.val < 112) ∨ x.val = 217 ∨ x.val ∈ ([101, 113, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed112 : ClosedState 218 (rootR112, rootB112) :=
(br 89
(br 121
(br 129
(br 140
(br 106
(k 6 9 0x63a84a68c19e9e49c87927451b067ae71828b03caf52a5694212e3caf42554b50b1c519364bb04fa1f436ae517410a511e4ed3e799e8b1a4e25c9f9dcf64225d275191d1473eb050eb5)
(br 94
(k 7 11 0x8d8a0c8ca0cddca8ea8ca29238aac45ca72988a711e7d2aa574fa797284b96e2bc244bad49da9e6b4b23616ea7c6cfa106a52544dd2747a3655ab420e6ac1848ab53c475572713a4468b3b5392713e9d11e49d144fcdc93c6d6b3d)
(k 7 12 0xb51239e8e731e9a2e83eb056b15156478ba49d3b1758e608c15686d27443ab516324c1127509926093ba7b1cfa4a48f2951d18e7d2754e1166093a8dce490cec90c9d6af50fa1f5922b48f12351cfab9275460979496e7d1293eb26962d4ad2943d9ce2e87d5b93e2d4ad1ce5d55b067ae5)))
(br 100
(k 6 8 0x2b41569580af4cd15d3e98a2ac4594f314a84ab1612e50a10e598a5497ab6521953190bb431d1b9885352a56d045052a97bb652f5)
(br 115
(k 7 11 0x976ac8c18256cf45db964f090639174f9e93116ac572c4521026d7b2f808c51f4bd988be9e4a298e6acbc26c976a98f239ec545c9aa2e4c729ed591a4e909551773514f23978ad1463ca8abd0b922479a09164cb544c8546766b4e84cced1613aa7264f2c52de126c52b68a1e5720f2b96aad67b1d)
(br 90
(k 7 14 0xa1a9280d14a394e43d8480b549ca6a9ec6c4bdea21d722b59a6ac8480821e86809e52747ec24f49ec749ec04878d9560fa9f242875c85cc545089aa1c935cc743c93b49e3a8fa37016ad041728729d2126a9ec065e2acb9a08c53363a41c9ea428a93f80a5dab2327a3b462d142b58b350ae4ecfe535352543c91d3e43cf49a89da7e7b278484fb142f53f353b40f25ea7e373d888cd3b64337)
(k 7 12 0x94972e53d4554f54e95a2885ca1cfaed05b76b1c4e8a73b572bd1321d4990793e9169317a6fa0b540cae5849297688ea2ac70d58ea2a10f29455dacd91a8420246e7abd0894e8fe2753d2f4f2c58484ac4529485da10ead28ef553c4756e355151aa1e58b1d63a647a89d13b1d629114544ec757aa718e8e8c758bb6461da951ca7aab4368f5608a123a9963b54609224a889475093caf682ab)))))
(br 141
(br 125
(br 67
(k 6 9 0x6d8cd342a55a122458ff3d7294b24aa976b24278ca578d5194fe5352d16b3d1f2659c8808ad7c9fe4ec5056cb5f24d43e66aa0a4e122bca68a11bcc9a0c7c7c9aaa0a4e02cd)
(br 147
(k 7 12 0xaf66cc4ad3145e84ad055b2526a176e50f612a574bcfe4fb1415c694989547b367a5949f07b668895ed364b0919a28a24e82cd928cd4be5a2f4d51265051ecd9ec045e94d92923060a567b411772f7284f92a4e9fdab19)
(k 7 11 0x4b4a918a7297a4c4529134bd431976aec4992d80b3415c9f5d828d77631774f093669769b338c1314bb0bb728c588d3c2749ea55825f1da394ed5d9829b3fcdc304c53f8a32c5764b42f4c596c4416a5292b3d4c4feeda78d50fec53b4cd2f92525a9eb1430976bd1464abb417a8f2b8f64950125af949b355f17)))
(br 100
(br 133
(k 5 7 0x12d1763944abb4ff370ed3d4fe57c5c8bb347a844c94f51529576844c959ac7)
(br 128
(k 6 9 0x4aab4bd16a4389390eb597cb45e8a5a4e5dd044aaf56b3d12d12b3dab887254f6f50a0ad65a13657af42258e7b15223cc74ad064a11eb50f6a51160f34163a567acd)
(k 7 11 0x8cbb44396e1227d4958f2d119728955e92d5689544d8a2d44a97a21d17a5976c59ec44a298a13c873343f8638fee59386726ec766a542bc7f938af22e2b90e7fa5976c59e8568fe872dd37928b7ab4939272ee7abd0a53e97ae509ea1e965dbb63309)))
(br 90
(br 67
(k 7 11 0x4b48c9f33714f4be32464f99bce4a91161855e304ff4b15a9ea5a4f4a39bb343f885b9445ae6721fcaf30a4e26f09669949e93d2ef4b4e42b6122b60327629253e450c2428d3656a7b0166856be509465834114f12d48e233d1232e932f56292513701071256033d66896bd5190ba3ecf58315)
(br 139
(k 7 9 0x1063749ca4a7a7a99c3e893a047d9e9eabb1762f8932ee4e8f04ac94ca48493a7d5a29ea4cb5ea314bd4245f246a5c9e7a7f24224e822f51591892c2c5293e5e9fc3c95e962b59a11e5714b4f94a5e9fc1e68291a4e7aaf)
(br 147
(k 6 9 0x6695c9328c4bd3233526bb0bd3c8bd4a94120337669155189305ec64f28f14b8aa05769f05ea3cae2b29ea544f602cd49abc4f9134989d27a89a4c9f628ab22a9f6090112a6525e89a7a4ac657a7f)
(k 7 10 0x9ad250112a80cf44f62a549013d53d5d90166cb425e9eaf62a136499e4a35dc644091e0f2334792ba3d7618a2557b392a43e9021367928d1ebb146255019eb34ce0ca608a32557b390bd316227c84daf602612a4379264f8792baecff37))))
(br 80
(k 7 11 0x22e45c7424af94049ca4f196a9097292d10b96c95ea48c3d69f2d092a94da29f39535413ec662ac71179682958e8bcb5ea4dcc744c4dcfb097287f1bc57569312271945c1fd633776aec8a9da2549bbb64a28e1229aa0c55253549ba6c92ab602cd)
(k 7 11 0x3b53ac71163d5153ea12c103fd2e6e1ca8a9f5250c18a849d364b099396ebd137768568dc9b13d19458ab6120b156a44a592c9d7a0ad2966f09628c1282c513a21d1362add162647aa543d55242d014a9014cb545053d4a8969e532c51127a84a9b6324667a12685c965aa51014ca129d13a4843da1d4a24ca94abb58eab)))))
(br 147
(br 125
(br 140
(k 7 10 0x2ec10e4ad34af64847aee5ab529651d4689a5e2c5134bd470573c93d57d143caae4abd15e1414bcba975e89f2e42b4feab6085297a795db943687d25aa6a7a8160860902952c49e9e57a25c891f49512a9d3f8bd0ba5e8c13ed2546d5)
(br 132
(k 7 11 0xbb26a14a60a24ad2567abd0959e8bb56b942567a02ba567b4d0f93790e555352bab66e2944bd4b0159452cf6c2cd0529fd474bc97cb5354e8c12b556194c112d4f52228d3b611461f27f43ab652c515a1772f5e85e9a47b4bd9a17a89192ad1966e0c9569fd5725)
(k 6 8 0x66cc4356632d1456689d628629fdab3d18a15f4b5e8a31e5ab251299e8bb5686ab344a58a305ab3d0796ac95f3132c62b52a5052d5145052ea2b559a4d42b51e335ab2519a4793a6acf62f01)))
(br 93
(br 115
(k 5 8 0x62a049287962c549294690c443158e2f4475159ead5030118e14a4c9f5ca5a8815e95b09)
(br 100
(k 5 8 0x9282f51ec5848c53d602791128c8c59e97a18e1ed4147cb5eb1313d22602cd)
(k 7 11 0x3d492b34494584de12e4a8f44892c24cabd19a1d46f2651e32ab456888a3c3c87d51a057b1919a4255a0af137a8cd408996387295a24a6566c266e162534f6a52b632a112e4997227cb0a7a972033712e40496c553d4fd2c28d2e47451cb53f19408a59e4cd13292994132475024180cf44cab44cbd44453e1e5262f51d40c651eb5)))
(br 85
(br 99
(k 6 9 0xba274c125a5d53bd429c9904caa54b2596c547aa7a96a3a29d3b01119728a7628c525aa592c44264da5292d12a6d628e527a96b153b09)
(k 7 9 0x2b4a115a22458ab57a226ad62c944e9922257a2758aa70c1275258c8c9174c17a89d56ad41c56a6088f27a1e64a60a257a13a6525a89629210aab1626410a5629928724ab156c243c8b51ea9d2b58212ae521280a3244deab52267a91144c4ac264aad649150799293e8ec44224d64ac044a84ac94ca608412c49556c257a97))
(br 157
(br 132
(k 7 11 0x4a96a72b244f632464e74a8359254f52ab507b4ab24fe2545be4a0de8f9e9625b13a6b4baf464b1424d6a6482dcdc2051e1025b9bad4478f6c93f84a8e26b28212a8f5e8933296d2ecd0b11922da64649ce7b7298a2843db259ac7)
(k 7 10 0x14ea0cf6460b635cf43fb356b1d0954f4cd5a993250c924dca6a89eb944bb554e1ab3d5a8c72bc3555eb1cf64b19047b24fe16abd3544e844af5aa97358c5354f216a64c945ec7c2bd7a2bdab194a82052e41d93250bd2d9074088f24c2d9fc40a5daab566c04729014656a928809cab504f95ebd5a993254aa4311))
(br 165
(br 53
(k 7 11 0xc12f463972728f54e9196a89f2c48aa02d566860a74b9232d55ea5c464394a596c544eb558e4050966a844f8cd2f49d2e43eb552e13e8117a9d23280b54feb50bd4f89d354328d544af52e0fb154458ee7)
(k 7 10 0x2658e830bd5a9928f080cb50908184a859a0fa89194ad0fa37c657a22a80b5423c4eb560ebd5a85ec045ec4494c25927f12a4e911325321e4a13255e28c508c52f592af53909222314bd5048c88183c960223d2984b24fe7b))
(k 0 0 0x0))))))
(br 99
(br 133
(br 140
(k 6 10 0x64cbc72a2b470fa121649f5cb4119214b3ea85ca27296a96a16a86d1ca7d4a8a597651e2b2d52c94528529f44ba75cb091625589ca5592ed)
(k 7 13 0x99929943364a8924a76bd484866c244bd616a9ca66c9435454b34e592a242ea824be4af596a8412aa5c94ca7a892a3b095044454a2958a495cb2d12a7abb50e1254488b7acb626ab0c596872c94ca45490a131d2132d22a96c9512e70891f64a22625ea52267d92cb5ea1124ac85da3b43291283c959ac9))
(br 137
(k 7 11 0x64895192499f455a76333927a19ac983a3228e51d3b4ec65eb211ea1428b9182246545b15ce1166d14f459761aac1396967d8cc543359224a2567ae5738294fa4eb96330908972892aacbb628ab39cc50812246550b36120ba9ca84a597654b241425d5da2a24515aea2c2ae5e0ba52daaa10bac918252cbaaba7a9c55897648ad9f5434128297c95eb2d)
(k 7 11 0x15673845a84adb9c45aad0f150cd4dd42314a550462cb55627aa527a2ee4ae573866c9592192e5192ed0559b62aa58cc24a795e2ae4a5093d6a99a22cab628438832855f158080ca8b73a94a58e78ab1462a32244992564ae50954752e47556ed88c8c1aa8b9091d425155092f0a5729236a9db4b4ee3208ca4b094e67607d4ac6525a5a42e53359307)))
(br 93
(br 92
(k 5 7 0x44d1903ebedca474f55ac84294fa7688b09389a5f634fd6b15)
(br 71
(br 100
(k 6 10 0x40440511968e5314bd849e43e9ca5ac848c9095e896c9490a5b19768a39479e9f489465ca4f58a4641f54e8bcb5eb1302bad612cd)
(br 90
(k 6 9 0x264c53d519109455199795c80a3244d2f4ca5c3c93e2332f44d02a712d1334b89825f2d4cab4f508ea05463cc66c71711117b0114719969119084959a812825e9e61337)
(k 7 10 0x44cb109b3e83cc5c8ba266f448751bd5a1d444ceb2d25f1522697b9632bd12d48532588b126ead7681e4cb250811d5461023aa5e260cb2525ea3c64f32d5e9130ad8984bd7a6592c24448ca56c5d9a28f2517a2429756c4c56c245ec65cafb)))
(br 64
(k 7 11 0xa711353a2f2d25a9eb9c7d9928c90b12f1322651c251550bb4496127d84bcba1f5472524a4be33154b892c048c8a392c2425e031573af4978a612e5d388ca3e50b44c32c25155084565e8bcf6021e51326e4b54f8ba26a38cad429e2627d4b13d3cb9e2ac514733a2e4266e13d8ba6e9f5a850c248bc0592495212428499c12650cb55f177d8a123a8ac040fa38cf56a42cfb32c952ecd)
(k 7 10 0x4841e44bb365b0b092b34729da990f2bd2c52e1267119a58ab458b04ff091ea324cd394f53e8c962889bb4cd508fb3344bc4c4bac55a2843ec9789ab47c942cd1da66b24395f61caad3352eb108b974ad969922b4ed7da94cb29))))
(br 87
(br 165
(br 133
(k 7 9 0x5a9923ec3cad57a12abd212cd4088cc55ab251f6354c52b5ce6499b291da6a86aad59a2b593211163ec2d68a465ab47438d52b4bd3244495acd4b8c50c54ea2443ab5ce14a64ab4f511e6ac94648795ec662f2d)
(k 7 11 0x508ca528f917ae7409724f466c05ab152525c8f618a56ca49d2e5cf1122a918b539c66b241ece75e89f54d9a8122ad5928cd274b91ce2e4a396d6ad590c1c7699a5e9aa5081e67ac52f5ce404f54f53519a479ab255a8cd15a8cd1529848ed2325ab5476b247d8ad3556a64b36420a55698b3d17b190d556a4a9e9eaf917a5698a928bd8cc44232795e98a494f966bee5b17))
(br 159
(k 6 9 0x1211dacd85a5c4ba0e484968b990a5e16b52024860e4a52185b242b972648574b8b9356032324a809294742f5026ac946ac860e4544c65a4c62b591732185b9c48622848409472d33466c8616fb)
(k 7 9 0x8ea333b146668629aae745c5c4d8c945c7c2328bcb54615a62a032d668ad16ab91ab1990c2c908cd4862e08166cb44e973218fbec48e0e13b1147d179685cc4448daa4dc1e4248c6ab9c1ced591a6e2a0878f8a38b91766cb48ca3e3b4cd8bc85f763)))
(br 81
(br 159
(k 7 11 0x19a24a812b57a6acb4455026aa8425c878a89752e12354314b98ec464625c6aa1e2610f4b83856c84569eb2d0a7a04878ecde16b50d58aa222f61252e0e2e44da9ed585b9c2f4c526ecd84843b16220c588cb52948616fb)
(br 165
(k 7 11 0x1151097d9075ab348b92d56a0e42e32bd232768b57a880c542d62b070a72de2a0c70b4bc657a4b42265afb084c960eb52859a811193d56a0b59692b195e84fad58a66a7420e7d8c8b51f4f5908bd28460ad62ab90fa9e97a2b4f544d0b2167dc665a42c5a9cf1390889cf4509ce8910b44cfa5ec662ad5)
(k 7 9 0x1191aa978bd2e4d589b9c97896ad46ac646ab9e268b109978971aae789a6c888d58c84e9ab2d8b862ce4b935626fb2424646abec6aa5e5e25c6ab9e524266e17b39142cd1195e99a811f6378814bb565b0b)))
(br 75
(br 165
(br 137
(k 7 13 0x7695b290b12dd2d7aa7410b40bd56a1c55aab1da42c53a1696ad4e53d51e3d4ed12584a5aad9492d3944a912ed25af521296ab556c901fe4a890638588a974ae5bc665a4b5314948aa5519117928ad2265b61109b78fe5b4787286f2dc8996c653a25b191318a909968e592a241bc929fe5aad55af49690b9290911256cb496d851e4252d4e8ad94b3472a2a7697ab9)
(br 133
(k 6 11 0xed17292b942232d3957b191da889caad092b9592f50b51aa5a8d5205eb2d1f472ab45ca62ed608650fb92a048ab559a8724a4642228f2057b25848c91aa494205f7195e9e42064acd96925466433b)
(k 7 12 0x572c59b254442f65a6a8bd8085e99a3255b251353b57a39593198485f21e2b2f06acf46ac062a39e23231aa1ad7a0956495c5b17afb1726b2f85ec64ad0f53343caf51e2f4cd4097224b151eb2d6ad8c9633466994609ea768fb4f59a812e49693d8ab550f170bd354d623c5a9da5e99a812e41946b29e4245d2f8ab54962e4d51ad0e23292c267707)))
(br 125
(k 5 8 0x304cd3942b99a5cc843b4cd90c2c66c04485da42d7b111134957a48449c959b09)
(k 7 13 0xb53559b1f1aa3363e2acd591c545e8e5648b57384db9d1d91c443365a64c24738b513a3546aa1cff6b4d91d496770725a17b2d0ad3b4b6458ad4d9eac94785e8ad849eb2d4e8ed2d5722d42830944af48ea4a5052d84ab5571311d848ed2f494b368247515485ce0ea3ebb4d5222ad102f5226bd1aa98a0224d5acd96856ad4cd3b4e525a94bd5930b)))
(k 7 10 0x192f51da7ac2c28b4721cb766c04226ad649391568744d8b111da7a9aa24aad3b592324fb66c84226ad27aed648c92ac43bed8a11356b2421d56c5308b5252c93ed9b091723142558a872dd5626c6a972670d5a5c1c27ac55593d6a8472ad4b48d72875a841d0ba7888a7aab43b1485a0e9eb55cf15)))))))))
(br 141
(br 100
(br 61
(br 118
(br 131
(k 6 9 0x734e44f54d4ab34272bd226a9928a17293d11354c952b4112a0e6959883991354b3d0b92d2c7b8e513639cf52a3dccd5789d936956381cd2b3d073a5b950f23)
(k 7 11 0x10b25efb21a7d93d14b86b9447c9e338fefb9794b09efb67a1c0fb2d548a12b61252ca986844cc472c34f581adc464a5c34f5488874c8f55499a1530d24a72c2d034ab1c1566a394959e899284959889aab50b26b138c89aadd0323296c2deaf7))
(br 102
(k 7 12 0x86a5481a1686a2c15a9ac651d81a161d4a5256034119e85845adcc78685b98f458091914b234360f3314a27697cf52a19e89ab66b0928a86a5e0f78ca1aad9abec86a02838c741e7612b013ec26cce578af31e670791848c644895333212935b8a1202a915741ce6ad20283a559e33c9d89b2769127695638a59bce657c1e1725)
(br 114
(k 7 10 0x1f692a543ed8a7a9b407d92b1c8c9eaf785cb47b817583197d87d265250a58ccee0e1f4992941ccc79da5e9584cf41bd32508bb2444788f378bf4daa4c73e8912658b1d107998c17da1242c42ce69192af41cc7f27aa5a2d0e277253ec2667b099384dc8d0b2b29ea973b83839a44a95b89ea5e5d87da5a649292593a558f0d)
(br 98
(k 6 11 0x3ecbf07318602405f68488fa2caf1feee870bf4f8952fe76266462ee5f270fa0919ec45f6475324451d223232432f42d16f713252c42e96af27629493256467f92a130709356839afd22b7)
(br 122
(k 6 8 0x5dc9cf725e6715b3de468712a56932304bb1766f25ec73ed3c97923438a944d0b7b89ec8e0e63ccc5ba3a91856a4c7f2760ff3d91a560e15ab78986395abf2561725)
(br 94
(k 6 11 0x244bb09580d0483a022de1b332024d61a4f52f10e5bcd633091195787586bec8396e2950e091a1775839fe9641e722de87266b73985fcee4e49d7725)
(k 7 11 0x54cbd0b29e7dc44548e63f91f33d16871f64d61292c9c4ce4a1cc494ff652133d9d839c96170724a4254f2133b8187d2763aa6525549094964ec729440c36cf66a4b49797e9396e1947543d1449d7e2bc7f22c551d50f3509ea9a993ed52424fe45a561a1cccf19ea93c43f8af1fea648df667a1c45adc1fcbf9d9012a59f270734a861578cf12b3b42d233fc1e4aad)))))))
(br 91
(br 94
(k 5 8 0x24a8927c4d93ec10ed86a4a4951239483a127299b253e839afd8a91)
(br 102
(k 5 7 0x4648e9024fc9492c348090192aa492a8224a7d4d93e5491d203414f516ad)
(br 86
(k 6 9 0x11121a88a7b2f0ca8892144cf7308378ba559cc49c0eaf1d10130a7b4110da287d33d074064a4ed2f54c45d5deaa9)
(k 7 12 0x734cb044c8f7479234b516a90ba26d7e475ee911528684cb042e9ee91276a9aa5ea125a0a5ecf0f748953533abb4206399f4979961a1cc8b7a9424750911d4345fc26de7b9cc8c9da8893d84a1b4b12f86c0d2243427b1d83a2223e1a7d54b944f48486581c7439a070d4c897c343de071d0735fa7d22c5))))
(br 86
(br 160
(br 67
(k 7 13 0x19f1908b39a4e66cf44759f0313d768a4ad63a1cc57952930a92d6a67f1211e96a54b3e4b0713d124abbb91657a06124ab2d4af9388b6692515c8f54849697232124c96b5339c044f58a4d53d66919768af22ca94dd2745e4afb)
(k 7 11 0x11333423ecd80a069f0737db3c4a92d30b2566c2c3ed0390854bb4859f7254a9014257e1bc930739ea7ccf66cdc476064f6120e6bf13e27c5749b3603271f612a66cf6120a90d2734ac951d1264591d4951ecd80c5c3f84acf5da226b58e85d13e49afc26cfe42c5496acf39a564b07))
(br 94
(k 6 10 0x12a9f0ed494e68714a25487848bf0c54f94a872562e3dc87255da0e69f42cbf24642507a9a1e4a7f0ae27c388ea937b843525a9a3b172d6424788e6fba9a7d0eaf)
(br 171
(k 7 13 0x5493366a2c3f98c4595324aa53f88ea4a96aa4f14783fa54cd3187f22c95334df0b113334bf8e83355f5319a4a57f1d8b90d4948ea5af7116cd85a4c5a8e645897c8497afc76bdcfeab15222442d6a1a59a8f39827c8424ddaf72fc7d90d465da54d0b92a54fecf0830f1479f56a578af3f8e65f8eb19c7324e788e67f4a8af1cd9a9f)
(k 7 12 0x1071eb1d0d224a769fea61ee8b8eaac3fabe349093b525a9a3acf07f5583d49247dad53116ab43cbc24c959e93b48d17a29179289321c959a89ab3c67ceeca11e3faac3dccd478953dcfecf15e3f8af1da7f2ba4c45e4a3ed099aa1ea607f6790eed0fe45d1e4d54543c365e29245e8b0d0cf4a97e22d9b25859451364c8f70e2cd49cf49caa32517e7b90e21d3645c83a173737d263a65))))
(br 96
(k 7 11 0x8710b478de43a642664a265ea21c97a16993ebb45593e1daab27d224f421d130d25af50573dcc78592f439f532e523221cfa12d4c9564fd5deab508723286a4aab4884bc7d3fa1d3624a9124a894faf410e4fcf5ca22e9793f3d7a9194244f87385c957a0de2bc5c22e5e8724aa2c2c42cbf26a9ea8b1739a7e1a95)
(br 76
(br 118
(k 6 9 0xe513e1ce129516a40d2b311392a4e52560e22423d529585c9442e4242c33e5f353a9590bb3ecf52172897a168b09e90aa52b0d22e859ee42d5e4f90ef5)
(br 134
(k 6 12 0x15c8709ba4a442fd4b8baec97937137a4a7a6517645d5d9e2453e1571d13ba5c2c459223ecbd8e48c45cbd0ee510e27d762fc97a1d22c522e21e5e19e1642c8745d164bc92c2d8e95)
(k 7 12 0xe513e97bd41752a0ae4394b8bd4c9f4bdea4bcbf21c9f62827e761f65f0972cf44bc43d06024f50b729016289f2032f0918b9497bc2deb2d0874d885aa4de18e7d19483cf52506f1f692f57284c437d24caf55a8ab0e69f1ee81cd44f90e5fc258b1d)))
(br 71
(br 133
(k 6 7 0x10d3b44656a62c842ad8a4756a435255e9e44665a3163a2d5ea272f576bdc3988cce4488e654c95da4c5451614c4ca83c961a95)
(br 79
(k 7 10 0x1e219c734a90126c8ec1cf53c91941c8e91d92c059ab50794a94a2543de0e7d202839e56b4112f939e2399277b8791cd9a224795daf4629ea314f52683eb94f53c8c53d5ee3ec7d2f4ed43441e7a86a4a4d4a9254359a91)
(br 85
(k 5 7 0x405090fb2d65e7f1093ecfe5ac9c425ca6296a871192f5f654d4124e54cbd1d5a9daf7)
(k 7 11 0x95334ed1da1e56a66c746293d336023b53d2560f412a631e3e152b53b4669dafb7bcbc25a8e9eb537b8de2945a99a1a522a0a54c6254cd25a2561a768bb5e9010cb0d4259b5316a5e99b1d13d5a93d629254f4f75e93d2259b4149c5c12532b34e55484767a839f56a0fb3d39424a658c94180b354a20ee513d0e7197d93783bb41e33d1ef197da0e1f73d49492d0602cd08b34aa62be8b0e6fbabc352acf))))
(k 7 9 0x394fe5aa6c4f5ca628cf21c5ea4e4a910cf7687f2448772a84929239ea9a4eeca0fe9319a8687f1cddacf2468b96a87a983f99a9c8e72585a544f52a23a795a88eb9486a3ac50734abb52213d48b14869da952d4939299cc957a9f)))))))
(br 90
(br 67
(br 94
(k 6 10 0x394519ca4d53e474519cb0b27e4a710ce1852524685c654618488a46a38e90344519495ca0f23094d4f633114f9f43388f4fa546a84f65e85a8c954089f0de91a6c8e93d9789b85a8c92a54e301)
(br 138
(k 7 11 0x125464a110b76ae454cc13994623c6d12a6157a0c464de4d9ea314f57c90b8399c8b8b9255da888c5465039a87d315f23b4951f43892a3ec653d3d6e23d4819eb6b0e63acda33a3e729f0ca3ea7a4f57213d4ccd58a7ac748e84f51d91aa6995f897cb51d24697aa73d6791d06f52d033d6a867aa68f1174bd5348d5245d2f2c32340a8c1466f8ba5e7cb559b01)
(br 160
(k 7 12 0x4b4cd0f96aa94ed0a1928cd3b633391aa2658a1d4a335572355431d23a3064a8c93d247211725098b1d182ed83a0626612e509a3e98a26d9a1f42eb144953d3eb354612326cb51d4c850b345fc753d6ac043e67226b093e64e81913254e621361217196688ed256105db592615c734fe4701548af22ca199c629cd322467333419ccacf509391cc4d5f284c9c76c0d82ad)
(br 182
(br 50
(k 6 7 0x7cc5c3e4cf2f1da5cc2c285aa33cf14cc74a99aa8e903143353b65e564933b616e51353998252cf11cd323ece533d42ad)
(br 28
(k 7 10 0x20f1722ef90f533cbc4664a7a9db0b1ea9299a465da232ed3366a9f2a6232c19785cc852546616e513d07fa5c962e0a3a599b258584ccf65f0107cc962e1ea729db190fe9c99b25858f54f509464ed97834be5199aab42a55a5098a5c9e31d)
(k 7 10 0x1470b0ed978937c8ed859d43e62e3e4f59792d464f53b6166709eb562e33466cb6162048f2649eb565f010ab14335294ed979251f452cb4ed85b943e8bf3d4ba2e451932c59b8a11f5e31d11d549323e8a93a8a928467a64ba19a671fc6aa8c54e6a769ccd2ad)))
(k 5 10 0x19b2d22e85c9433d5339a073526a1424c9354bd0b569da73a5a06e504d9e281a6662336931d)))))
(br 79
(br 94
(k 6 8 0x13d464fe478888f79ac64f27114614633dac796a89e8934463279479f45ac399e54626a399e58220e24e32791c51e95)
(br 138
(k 7 12 0x3ec64f54f43e8bb40a8c9515f4651e6ab34446a6bf04c8ce7306333a6e5e3347319aaf17e669729b85cdc9e85fc74cda98f54f44f5031997c9c52cbf336170718a9889524e57c067a52c52ad73d3360e7a91142c932ed7f17)
(br 160
(k 7 9 0x1da95099308c1368ad34a0c508ad3052a7f2022fe3a7699a2fc4991ecd569d4b591e5d87ba3cbb498a33554a7d1ca2ec848d5809367a133019694d49492a7ad53e89920e81b563a40449a6b1906780b559a79)
(br 171
(br 28
(k 7 11 0x809cc254bf9dc9c90a0303202bb21292a3a4f52547602cd222909499aa7a3964a15ab0c949da233d80d2c4f6769a9011db07135929daf7a593d4bd11939114ed358183d69a7d3b5765353566c6445d3b929119e862a74cd9a9254f63af1)
(k 6 10 0x2bca315a6a9fca5a323c87f33d4628c6724d7f271354751e354fe51c0c45d3b929034467a1b66a4953d8ebc42054611e813384d63267354f2cd13d3d5193c8794c88f0ce93a0546bb))
(k 6 10 0x40c19e5f090ed8c8e592a3b0b23a404fb9e8951f4993557e7a8952fccd56c5c578fe3386699d1e334f23354b0712f8c9033c64219b0b45e4a8e86095b034666af7)))))
(br 103
(br 86
(k 6 8 0x3a94225b194f4d24a9fc1ee572770b3a8bb12a42cba734ca3c0df175d913334ce44c8f7b8bb3dcfa255073dc4a9075f82fe8307898f97b964fe93)
(k 7 11 0x72a74950a13f8bf202cd1428ea031713a4f490b954b074582fd133fc1c66a4e44e0e6749b54508fa41d1d39501459014aa8c4587b97633a4c7292f2fd768b508ed24ae54a8bf474254df3d80a645c92f276cd80892b94ca132bb276174a597899296830110197901a0b94266824066f1d9e8769d45067a3e59b011da49c743b682e583854e0e670f7968a51767a66c04bb12aa98a597a16a0b96328f))
(br 85
(k 5 8 0xb9404c109d939eead0951e5d61e4fe0e5474f2979fe4e2a52742c22dca56cbdee8f)
(br 73
(k 7 10 0x8088b2be3a45d76bf1135d8309d59a1fc1be0e2bcfd1324e0fe4715e2ebb5fab44f4f2898ad405213355e1e5270fe57c1d7ed51e25e9131f2795d91d424f924e1842bcf66f01668eb484f785880a544052ac52ec2ee7a56b362e8f)
(k 7 11 0x274a11364a91ebd1d6409da4d95e26d7e991caa50cd418952b44a94656abc2f52a2f5468f9b84db95ee0cd80a04831fc8f8b98c5e85ecc5257c8998e95a2fccd11ebd8082b5f24760225af97aa65762f49391641cce9914a4049b1f280a557a7f9189d176a50795d8569763712d4766e675fa66166f))))))
(br 120
(br 93
(k 6 10 0x31525086ac4cd2fe769f0f54c8a5162f537c2ccf0994f99e316173714614632c357a4345f9f7256688f28cbf628c54750d0f62c4de16251be54a2bd2725568b1314a51593ea6424d7e58ab5eb17)
(br 86
(br 98
(k 6 11 0x888f71fe46529ec3f87d9c55e898af6688b1fd7e93122299233fa1c3ed178894a9f02fcf6913090345adc7d87f4e8b721d16ab)
(k 7 13 0x274309039ea228b13b9e87baac6f117458fe57a4c8c956b792827a92c1d273b2dc1be4b171165195f0b6a88b9ecab2168707f8b8a3859bca9a161fd279d9298ba4c4c9294751748addeabf27a2454a505172bca36aaf449a4624e1a3e50b3ed4a06f859f7192932d4745b8b791cf5aa45c7bc8c91c6445d4a4988791a564acd))
(br 142
(k 5 7 0x11721a5caf42a30d92b3428d32f516e2f4cd2fe629287d22ca126481addead5)
(br 79
(k 7 12 0xbf0f227b110f3354aa74a51114a9113eaf49ab343ebd426afb8c888a547d9e9ead51316a98aa092513a991aa5ebee6a0c52f5f7351aa62cf6223541ab1983ccd4119a3360f259d8bd33462cb45ec5414d4a294fa66c944a9256693526a955e8a362c344c9aaf58bd8c1f47aa75aa17e910915f9f48b9357da758a31442cde8ba54929aa7d66896a7ac52928ccd57b39)
(k 7 12 0xcd0995fa4cab1114958a5e8f728c92c5d9a8712566b3c4645848ba774983c959a7a92d4951162adc27a951ea9914d3ea848ca7a5ba75aa2544996e9d6286a8ca62a746a91992a846786f439264950295668d513ac526a955e85bb549e93ac513a3554221c9324a814ab346292abd4189a88bbec9196f0792b34f5083c5d0b4392645c2297aa35bb152339)))))
(br 95
(br 86
(br 73
(k 7 12 0x29e93ca4444f9474a98cdafcd49f1310744cf522e83ca672247071099e9255067e426533b939fc7b96e232b70b745e9e9d90f2944e721ee4396e6516ed566a2c2c9ea0a68710b9b95e7e45c458498b9f739212cd26a8498652af282a989289184cecae0ea3f8495f3419391c2647f25a715795e2ebb)
(br 91
(k 6 10 0x1cd0e4caa4405094cc53cae91956f741844cc28499cf64cc404c325253172df0939a443e501ad8809843293254cf4e5998ab23a651572d465ee8b)
(br 55
(k 6 11 0x4ab3ca0a1c21d424ed232475b0f654b3d2a7312aa30b1185391948727620f41919cd2a21d427f19a8b92342e0e22e85db54143a2c4d5253d532bb)
(br 145
(k 7 11 0x272d52c4fe1fc4a9ccaf8383d5014362e7f9388b9cd27132af7b9ec2c4fe39b3c1f6737baac7da4e669521f73949c50829c94fb4892539682a93f841ccb394582a64b4121a85994575791724efb2827cca4e687)
(br 136
(k 6 9 0xe5354849f7350d54d50d8b88b21df6510fb3d9224587322c85a450e4c99410f35355f7191ee4bdf64a467aee2f2d)
(k 7 12 0x22e6a90d589ec4352d494911f6953db3c94aaca095342c862ad5342e96870ca6a832a327f089becce7b678f75590b504729ea8e9644310d3fd2d0f6b24e1fc7343893a8c734f87322c849f6509fc929197dbdd56046523137ba4e7b1f6849fc731093f8e6876783f99e4f8af21a7f43dad290ae8687367aee2f35))))))
(br 106
(br 128
(k 7 9 0x494fb4d87f44af412691b36320dacd06f24d9a61a08a8ab30d13e4993d494f6a0b34f29506f1165d8e89ba97252971722e93bee1a10e5d0cf4592345df68124c408a0a1cba4a9bd9aa123a47682434f256463d04da99)
(k 7 10 0xcd4a94273111a789539886a664e54c93daec6a323258865504859277dc652a0faf925af54c87aa2a7d0ba42c993eceb2d1f6cd50ce45189b2257a1e41f5267f22d6219b0b24a1fe830724e66c354249d154cc745892a475422ac9f24e4f90e9512ab11162b36f92a66a1868bd435f6e5))
(br 94
(k 7 11 0x48c1fd0b438af4993f2512a57c5c5791d22a3ac04e54d93e092c66027f4a88ca4d2327266a4a811f684a2f11489ec8093e125444e7092221ee731c64a629414b602610e5073b19cb254d9f522b712797a2e1cd3e1171f5ee735b8a9a7d2a48c8ca3a809ec8e92580add02a3)
(br 102
(k 6 11 0x2447b09528a92a84f648c8c4a8675092230c2c1ed420f23dc052a1ed22cf0e69f1224a901244953a880a85022448ca553ea313e03ec9633073e48ec3445a2e92c0522113154950d04da0c0552b7)
(br 98
(k 7 12 0x1cc5da4c5187b222675da7c608714983ec44c10fa42d3b849357dda49ad047d8a3222c15dcb53e03e9ee66730ce495412132939a7d6e911354445d439264f8f231c919cca313ec1a0a542a7155b92628d3e4d40ce5d1f27d8ab1c4458e44e6b2d9c8a5c343ccb602455090911ea5a9386519e2ac78e91124e49e2e4ed8e7b0810c233cd65a9f24d7699)
(k 7 12 0x276c12ac4d51908ba6b33399e5829f098a6543010998091720e80c8e7a27e1a28c5196225b3954adc44e5a25b4948844d6f2d5182bc5d76991320ae7badd22133175db04faf510d475260fa7b9194642428325489f56e41c4461a4452a4344ccfb86a54ba22c88b3cfa7b10d458a0c1d0d3eadd524ec7aa1a1c4a0a564b2321ab75890d0fb5593e8912d7a9f686a445b9f41bd0d91886c8d0e4fa5582e5))))))
(br 125
(br 139
(br 86
(k 7 10 0x8718c5dcd4b127a9a8cf2eca233cbb17633daa4f59b01a08cf2ec1ee1acd969bc4e4cd43ac20c59cc467a272a0a54b121ca590e4abb64a4f4162bbac9c443963618699424a86ac57628b2526a10e65a2c359aa1)
(k 7 12 0x25b111db2510f0d0a2a7ac14a9da4b44d4f70d2233d6a98a1db6f3dd7a9f25a32a7a10e656299a254b9195db3913d28458995da4f48927c935e89f628588f232a3d9abb21a1aacd0498df4166c946697a52ccd6ac35120a528af4a08f2cd067b34de10ecd3cb567b01))
(br 103
(k 7 10 0x254142995dbb49eb54a78e6ad0ca6a94f1cd5acd09127c4caedda6689f405aa23c6f1367f0ba2ac654a99a7356cdc809da669016a8334ca73142329fd5a8709aab501669254e49f0fe144e6495193292550ab5daf7)
(br 145
(k 6 9 0x4042adee3e64ec51567b90d93b04232ad18b017b8ad31432b3526af092c0481b9546206ed5685065b014e58a284296033321a8c9623790d5090d32ab59a87)
(k 7 11 0xc51113caf40e7195e89ec458af71d63990d314bd4382f4ed39a7dee18b392a41cd7a2731162bdea6ab05e99a8f7b8bd0b96a8e52b58a7f1caf7558bb0f20f2bd5dc9c232795e98af74f919395011cb0d1331ca7951af456899404f22b4cac512a089a08f213d4150b56024d53d5352d06adde3e99d046525aa29199aa1aa156b350f2f))))
(br 85
(br 99
(k 7 8 0xd5132c53b476bd42561a7a8a9283034e5da911327a87ba658a49541265ab1d0c55b8a531532132529234ac9436d05ab01119768a52756e50442d43256a8ed1da93a458226c6f2728aa2c830ca40682969ec8682fa6e021099ec3501939e532e5)
(br 91
(k 7 10 0x869e58ae51aaa915a72862ab4e584889395da9d1ee3dd7a23a72a7446512bd2b6123d4494e6ad4c8679cc87072cf535505398cbddda910a53d5221524eb5496a82c58e8d53149d80862cf4f514a4ec643b606296992a61a7b995ca22286a4b2d203410c2a08891c49e43b555a8b)
(br 123
(k 6 9 0x282c518a2329692d3fab59e2f4ad60c94729411e439a7d8a24aad2224f5418091392b959e990e58c93d495192451e1fd5a2169199421d5a51113416091d27c4cb94244f63f91939ab59eed)
(br 67
(k 6 10 0x395411da0a0c7d0b39ab64a3b42264ad51daad3faf4848ad45b143b53e4952221676a2476a45ca4949ac2457ce6ed10372a2d5ac1)
(k 7 10 0x15a1e5cac10c5304e69f101528911e5ca3b49156b3c3e5016a95a11d67b54ad0896a982569864a31458af4184cf58ab4c1848ad1cac1769fc72a3a7c856b56021fc56b14569224fb04294a96a87f56b3e4a304a08e6cf4c8a0a328f0b13fab4294ad3fb1427d7a6293556b04509325293a56b3e1327)))))
(br 80
(br 145
(k 7 12 0x1f43dabc969bc809ca548275026f09b80a1a3e50d8aa067d51adc4e94a455191471d28228e2b016a91d42c2649b96c0485a4f0d092d661b1572b1c569ca1414894154c950376815b253b5ef0728298c0e3a25a2b64ae5079a6a3ad5808d5394565ca569961a40c496b30d4062acf0af0fa56a1ea61f480c5e4e1bc2670d9a90b9290d4062a875189123a49602a323a80b543eab59ecd)
(br 140
(k 7 11 0x15d62ad21651b1c97aa606f85a6a8751b344399a1ca9363872a94669ec3958e931ca97a1d16434a0c04728e56399b0b37b5428c8720493202728bb56a94fa274a51463db34e5202295cad5459012ec51b9485a0225b0b72b5481976518a321e9641e26ad15a4b5454ee025db34decf15a4bdca28c9d379153d451a26d509197b94fab71ee4bc3d93a4590751d2dca669134dd76ed)
(br 150
(k 7 12 0x7b0ad52a168710e63a4c6690d6ab3c21d0233c66976932955a7d10d18f335065e43501678cd4bd410cf4394666c96166f0528a572c2d8e2eca3146395ee639775b678a531c5298ebb97a6425e51b5451ab59e2b57624b0b17621c931bd5b0d66c5c6390d454fa1aaa921a8090197c566615b01a0a4a15a2b5aaf9434f58badc859eaed)
(k 7 11 0x8bc3451a5f1d1ca5188bac55abb25e47480a3ad508aa1cdee585b1c0569be168751b344ed1d4bdca2e4438fae51364491540cfaa36aadc7299a768e55b8e51ca76aed32474e54044351d3788ec050d3e5153e9fdaa10e37b348e8454fa9b80b541f56e10f0b37b9546244933dca306f51a1c3e8a584886ac487378f7769fd5acf))))
(br 91
(k 6 7 0x45304769aa27c6aa8d9ab12f4458a35e83dccb63048cf6770166a94439ee5891626a61246a99cc122459ea2d9aad)
(br 133
(k 6 9 0x1be4aad1eef513ad50ad4386f4fb948a8e5849da3944f90e7d13e578a343bb696bd24251962bb09327d5a27c3552652a1ea614a9f1aa52a1d46cd)
(k 7 11 0x12741cf726a88a12c10f79a9dacd0ad2c4d53f95e2b447ac57629aa98c2aba4e8f668ed3943eb546aac4cd638f535458ab44ab9452d2a1ce7a58af4126952951e2bd5a41daacd4fcec579412c4d5378af28d0e1bc3ea1cd56085295a51a1d9a07b76a744e92ab112a4e8cd49b558f23))))))))))
(br 125
(br 106
(br 128
(br 147
(k 7 10 0xad3344e895112bd0fead2766a2b4bf282a8b347992889264790a25a8f29d9ec5ca293a4957a2b44b8815193abd9e9494954566c64569024a8cd0814a932bfaa8812b45fad266a24a215acd262a4afd4217f5917f354f4f30d)
(k 7 11 0x28c8ca169191947c1f57b234bcfc4ed7e66a5e28eb3a1c7396743a2c4bd163ca5e1639ca71ce53a8c1bd4697a5e4648ce70ad2f4ce4e8f32f8f821d5abf10ecd2ae97a5c979474d5ce51e1619a6f91a8e3333043af6aa86a7a4f59e07f978f65710d4f59e6719ee70bd51a5e979182ee9721e5f358f8a697a95246a31234ed7b3d3363303))
(br 114
(k 7 10 0x13328f2f08f55e2651893d1c53a4ea597cb4175124a89528cfac113e448499f56a50843a2ca325d2756afc47a5e2174b5184f9e48728e0639d3b42d231239fa4f2f4baf44384f298979bc7906f97cb5120f32948d3652c52cb2c9cdf2f8c8972166f09912f93a2556254794fd1c939274bc8d824fca3ccc0f643a54933f8934bc9d7f0d)
(br 86
(br 140
(k 7 12 0x873387344c9da26e74ec0c4bca3968a325e7e21c26a7b73a8c49a5e6622e4abc44b9b64ebf29a28f2725f3d147294b32db89170939bcc2a524c5554d93c8c184de6788199c8b4988b43d1d2a51c99a4f55126a3cb61a1d71733c55cce4ba4c7b1177593f8185192e45cbc7b99a1e6acd12a5f8751f436a267e17e97a265a28a969d546bd)
(br 134
(k 7 10 0x39a1751928979188722c9794ccc0a3a8b9e461944ecce45d54a194c0c518fe2473d4d4ce4d450ca67e0fb550fa478cd44944266c2650fe66a86a32707f8987f22c97a5d0e22c97aae975f88f4bc439266509722d275724e7b6682991e21ce7419d44f9353da25472d)
(k 7 11 0x217554f491821e7eaba5ca38585197f618bcb49d956919470e345116951d67f8bc9425ca34965a3ac19c8b43ccd278989ca4f252ae92cb62ef911742e5a22e7388785812e5f5b17b0b4bcb69618aa318a10e895ea5c438bf216874bbc67e25a977593d13a33c4c9ec8c3f88767cbe0711)))
(br 79
(br 134
(k 6 10 0xa3146eb12f330284ce608672f4f347948a11e4c197c0c2c66f21ca32fcce28e5a132998da7b266bd3c8955ad2f27a9da5e810f24486d47d1d8327)
(k 7 11 0x4c52d1612fe8f2514a9c8a31e68f3d9393d7584ecd43ec945197f2d78c5c51896c5d2f7584d52f2f13573a8ea3998e72969ed1ca38f225d633b818671e4b19826d4b44aa74b5a5e19d261cc6712a3ea8e8ebd93c640f7173f92e0fab929c9ea3e1129797af5d62329e9e49ecdc3e93a9e8f25ecbe0711))
(br 156
(k 7 14 0x13d0999298a4f491a2f254a88592589b34bf5099c496662fccd274a387d0ca9533cf6260975fcb49689932cf62ef90329e33d4a89d6283acb5731109545895668a74e89d06f51a04379023da5582146b914e5190e5c9f445d3b2af0b4bd472e94d3e89324e7b66a84409429d0f64982065e9e8f4fa36867a053a1643d88b499a59a953380dec14aa7491b3455c7b4bca350cb4eb19)
(br 65
(k 7 11 0x2172d226868cd10ea38cccc4b4a2a4a96bc62e8682567b454b622eb04aa473d888254cb298689da3c12acd2f68a672269dd5e330313d8989293b96c4d0b78851cb49dbac0594ac8e7b03888951354f52a66c8c19a65b0a7b330992a4cb2d86851cb4eb23e13a5e9e46088f19d7a95336762f4cd91c0c9d9263d92339d460c14eb9c3351619d3acfabcce3355)
(k 7 10 0xa35ec9485cb42e4c55188775a071109520648c47b9c8751af44ab368a17f5710e93cbccd0cd2f50e225cea396c640654588cc2d46879984385fd45267f2461326f738bd43a8e4e1432f4a51981854a1c2a5172f2fc22552cd1024c91e284bd4388973a8e5b0d)))))))
(br 96
(br 134
(br 114
(k 6 10 0x24eab24e4953f471d681a4e5392e0fe2fccf4712ac94fcec558f624e7f25d6323226a5a6e4b521ab93f06f90d5d2f0b1472b89927cce254649f54e48ced4b87b2ac37a7c3e87b4ab264f2f)
(k 7 11 0x51a5ebd097c9d564f992ad08f25d2f5e8bf4bd5a24eab04baac93ac55a25d7b2faa994589920fa9b09727cf28908f25cf2589957a24e4baac4fa8c4fafc3e8cab156c945e91958aaa1ed2222e6f17e75a2eb1569330f60e6339ee5f2740d9248440992a3ccc4962eeb1294468e51e5f030672fe8e2fe4a1931712e39afe5f274fa544890b5d84bd2ead5585f94488891204895fcb53ec5))
(br 118
(k 6 9 0x12f13ee544d170e51f66245d5b210adaa84f5317bd145f8ab7bd54ca5ac4428cf74896227cbd3243de16e5449131767bc5c9bc2cfa0657baf44f95721051d1ea30caf785b955b25)
(br 114
(k 6 9 0x48c94b9c2ad8a25a9f5ca4a27cab56c2c0fa7b4892f25e734a87d478a34a444cf785a5e8f5e89532447d1c2b6525ccbd3e4bc911034bc91a5ef75ea247b97e2e94748d2f44ab55719)
(br 98
(k 6 9 0x44c2ad5b2504b97693cb42b4bf39c953e27c4bab5570915a4dc56aac5aa7e7a44c55afc2174b4fa8e5b11)
(br 146
(k 7 11 0x324ab14e23c814aa7c26cfa49d2a2bca309f44aec4fbac25d224fbde2212a3dc9544d1c4ab26122229f08148e667bd5427cf24a839a7dee20439cea8f27d474732428dce4faee32bd0f63788895c631bd2e0dea324e953dd1e1bc970fe4b994a38bb49cde8f5888f0fe1fcae4786f1ece695648f70591c52a730a3939472d5ee8f4f8e711e5fbac0db2f3fc9c58a5c1fc734668e25e4688bdd56ad)
(k 5 8 0x2ecad05565e972228f569474452f8c9d44657a2b5564453eb5))))))
(br 136
(br 98
(br 81
(k 6 8 0x48c91a1c898de1ee7308996ae50f2f272788f7918bf979ec3c57e1bd2e52c96ae50f0b25a25b4b85818e5b633de2e4244bcb5033de5e9f)
(br 61
(k 6 8 0x21e5b3914ef1043bc67e39d17a5abc4f93a116ab276722a71f48ca9cbce62a71f42ca5a6a9cc5d2378bdc25f3d53853a2c97a269d739234bdef03)
(br 86
(k 7 10 0x78abc27cfef713f5f94b2463c5164bcfd0e1e28710eab0f18b89ad4e3e9f7b94c9097621c4b8f143c2ce79fa0608796c2c8fa6e9f7b99c348ae1a5263dc69559213de1617f2d73d5c7390e17743cb42ad0f3f4b88b25c735d84f9fe061fc25d568704bd150e4f88b559cdef2f)
(k 6 9 0x14d0bb6487a3dc7b99d6b3d12e8189f7b86727e7a9d13f2265fd5c9b9619fcbd2e4849f7b8bf4dd772d1ce4392e4bc8982465e755fcb57627b2f486070d))))
(br 94
(br 61
(k 6 8 0x10b29cf11e242cf19f90b45e96af033ced2f53c0c569234beaa5541d6aaad4065a45c40d225195339cbe6a1cc57d2e4af7)
(k 7 10 0x3c50eaf15719cae970875792d4b833a5c92887969cdef0b1ee3c4388ea36a1c39bdd5e9f10e5d8ab4952f2f05797815e5b4b85896c2d5e12d89c2c9f0b51bc9f96cbd7651d3713e43cbe061031cd0f2f1e29f052ceb192b65a51e4b0b7ba3c405472ecde2b4971e4b5438f72fc973c47b93f52e5a87858f71ef170975d92d0f35115b457bcbc51e5a9292da5c2d3ea3))
(br 118
(k 6 9 0x21c1954e0f73f4386533843ab456ad65f0313e1ed06264aaa7497a444eab4ca20c9f26e21e5ead5abdc3a96a15e652d424c9f94956f756afc2b4ea28d4a09f51ae56abb)
(br 134
(k 7 12 0x3ac1e4a981b3c1ede21ce8b0f24ed2f458ab116579f9ee06c91212551312fa39d497a7e069d085abe96099228ea2a49732cb419616f19f9d63c43f8e745c0c42e42af648e72ae5499c979214beae44dce9d67889a5f2524c39d2f9692609f2d679d576ad)
(br 90
(k 7 10 0x47899184a956bdc21c9f5690140afc4c87d40885a4c9f4784fa8d72bb04fa3c52d06657b840c049f3c57e3c4af11747bad921214c85d2fd027109327d1e7d5d8f142467bdc678e7479e23acf75593c42ce74c99e3aca92ecf1498cf55d5c789d65797e679955b25)
(k 6 10 0x4fbdc4f9cc39aac15e8e8bbc4ae95278897a2e789fca97588bd2c78afc85c855ec91560da4a9969610e652ad2242d2f48ca2a96913989b99552cf0abb3ce624ccf479e2bb))))))
(br 146
(br 86
(br 134
(br 50
(k 7 11 0x42e434515e75875d1ee64b6ff5912f9089ba5ebb28eeb2dea3c9eb212e43cce53551374bc4bd772d3aca3c9eb2334338f77319e126438fc8599c7b5f99b7fa8a844b97693849aecc933c648bb6793e2629693b24cf4387287f4be7ebb5889712624c7b458f152c9749d0ea11161ceaf3d90e99156438871fd26915f893a4c99c8d0b4bd9b61)
(br 100
(k 4 6 0x12f9f9fc978f673a668b0895f99a42e42af)
(br 120
(k 5 9 0x24c244a624e7b44d857e5959b3b0bf1768a24d47176a31703dd859b23)
(k 7 11 0x13349c67c8419a910cd348bd30a545899e5e9d46799a7d1489fa8c43926af1ce49aeccf0aacd38d549baae85a5e45c66d1d23a888ba4d23b092322e21e174b0ebaba4f3b4bc5d8bd17a71aacdc4c9221772f3e8a3418912f51e17637dfd73448cd28cbb38d1eb32d0ed4987f58889962bb67951093ab893488f7610573f9da97884ca493d643f9db51bf9f57e0ae85a5e8710e3fac43f9ed9aa1))))
(br 120
(k 6 10 0xf94ec4b8fe7bc8c75a4e4b9eeab17611657a4c58b36761ee471912652d0e14a7f519ee24c27def475f9535954124c3dcfeb1089a0a959a0dea52c451e2658a4d7610e504fe2553eeb2824fabd9317)
(br 85
(k 7 8 0x1139ca1ce70933687162a5ca38979b44bd0ec54b92f3fc9c8c84a97f3b849478983995c39a4e872ba44e4e7f25e5eeb12f3991e10e6d25e734b88b1fc919cd7e1fc2aa711ce5e97628b1a267f246979cd9ef7)
(br 71
(k 7 12 0x12720e8e7ba16a31ee45e4eaf1275bc1b6971f73a1697132588992c61645c4668e8bc4c9ba2e93ac526bb232212af3ae761d67ba1e5e28b198bb346696245d0b28f132323999a5499430952b57bb3c05d8bc855e22e7f22eaf9384fced2f45dd6c9)
(br 148
(k 6 9 0x4640cef98984b9cea399ccf8cccc6797625ebb5088b2bd9222c43abc9716297aeccb090e58c89312643a5cca126af0f649c4d7e464a107ba59943d8ca1ece6912a59ef7)
(k 7 10 0xaf3ac3352e5d95e7bc2c5792e33cfe1ef0b4390b39ccfab90b39cce25c759fc7592e8797c244f94a2965e28e7bc8e3208752cbe1215c2bd926699ea52ee2e25c64a5452b3459e668724659e66a3123aa8a152bde161ef2f1d65dc5c968a3999ef0b19e334f728e162967598cbb294c997c266e73))))))
(br 81
(k 7 10 0x39c9f3b4053409f53eb507d2253e73a944f8bb27dda72840a7d6abf03dc265e918898584497f17788992fc4393e8986b141e2b1378f621b011e22c61b2328e48a0317089399030b43b34a290210f2f266e745c438734891e4cd036129880a1d2310e21d6b0b10d968bb84b9d365143c9230d202815f93328e1ee9591d141ce85a568a8113e49dce4b4f78b94785a3e32bd)
(br 76
(k 7 10 0x4046526c2ee121351780cf44be5a78afc23e164de5e1d64bd767d64b9475a5a9b82ea5d56c51921928b2bd7e4bc3e8bb9792ac97287921c8914b4592e14c3c97796cbd76bf62c342bcab4357e0aa86cfcaf648cf0c9285365f88f4dccb0b0bf96c5c2c4bf9992f90c3576ed)
(br 102
(k 6 9 0x226f72ec809924055e75cec51e325d87b95375a1e0249c8cbad932f28e29e762c576464a3c4deecf0294ed488eb64dccca3c4ed294bb40452b25122f4950f6a5162f154e3317)
(k 7 11 0x9b4661697893c653eb51da152f7528bb0f18c8caf75ab3c0489f632957284f9e495097d36325d12f9e92f4da327d5a8e5255dac9095a393b8f94e449478c84b6335525a4652b010f207984d2dce85b952e32442d17a5a4e872555e58c9f1565ad1c4be321cd4b85b9497a2f017b927127131264f9e472ac576bd)))))
(br 151
(br 86
(br 134
(k 7 12 0x2f47390e21d5b25b0b4bd2c55e4226c0e68937af44d6ae9996aec5d8bb51cce22cbb738bf176990bb1766f15ceabd2ad2e1d4cd18aa318a8b43cfc13f4733866a2d0e3b46f27c5c561554ca874bccc9ea025564228443b2467843a2d935594c0c9986d3f89715d335e8876683f91eb1265761946689f21c973acb58a07b9f9fd9327)
(k 7 12 0xc933c67992870c9438196aa8725e671345c9a91796be4aac849a9359692910f3747e8a5143a97a1cd272eccd52cb6c218a4fd1ca08ca5ab9466b267b091ca96a6a91893cd62e10e72d142add610f03bb9034cca110343ad4e7350a9db4e6bb8a5a2cb63f010ab968eb19e5e99af74ce6a2edca3dc5288f9ab34ed16a2ec43b366a52cb45e976e5a9867873648a512e7bd5666ed1464b93f49d7e5db965319))
(br 76
(k 7 10 0x7b9765fc0427d3a193099e84ba4e9f2ec2ef1f4097f0196b1418a4dcfb3d8489d2ee02e53b4484ea40d3a33c121678652bc0d16c94a8894f44394f0322c448893a89739cca48464cf4fabb728672fc729769a9e4651165db24564655d839aed93211460f27393856523859d52e0de8b13e755dcb58b0d)
(k 7 11 0x9f0b54f94a5fb94253190811f632b95dbb47ca1222e4dcdc96d86024d4ed274276aa7112daa9cb2926a28e759689772ae632bd0aaa763242d0914b01202879b901a2b344268a2965224e5aa7d3a40572c50e55d84b9d43aa1d9a24440923351274fa5412e81dd6aa1f44ccbb379c65a755e8910de9f21d8b0d)))
(k 7 11 0x1ce1747d85a46e52168b8b98cbb42c6322c62e1e28ca1e16cd09d21e4612d4fbc62e53cbf85b1418b2d788abd54c545c93a6b137c8ed3943a9924dd32c59083dd8a11e8766c7e0224d3511e0e2328e6f755bb44f88b55976e51e2aa96a08f3a8694ad049186f8b9ec2bd2a27449abe427bc2e8a21d531ec58a748fa2e8f9ab3632ad))))))
(br 133
(br 106
(br 114
(br 90
(k 6 10 0x2e5110fa1f6aa56c8475a66a587d2b6432522292c049fa6692a724e88756843a8e3a2949309e51cca8725e5a40caf10ea325d7b19)
(br 115
(k 7 11 0x90921a5a5c8ea4221c759486f52e72a30ad94a5aa7a2c48e1a8aa3a90a5a9908f25c6f1334b5195e0de3ea849c8712265a90a64b12558f250de4382967d2e94a870b94969e1f49527632569bd46254254a19289da8aa58cb3d161174b57892a245094a4ec658f33)
(k 7 10 0x12524caa8f28a90d32a64bd15a26471088d2d7a892b64b2d23a31cac9f441d8e6f928cf21a8ab1e461d4ad08b67897c351563ccc0fe5665e6563c965aa107963896a24ad4584ba2e9e0f2bd12e9bbac5092a2272d44b1e4aab1d629687518bd4b92f28e4392f3945852b3c52a1c519826f0c721d1608751b3c438e6c737a86664446f1f43ea84ad0448fb4b4baf64b19)))
(br 128
(k 7 11 0x11d4db1caf24a8ead4578519e48b102af92851b34978eafc0f3072b457afc51af64a8eb9c6392e25cc7398a312a4bd42c725d364946924a132a198a555f2309d7a8cd8e8ad25431cf6cda2c6448d1d4c88ec8c4754666c666619b1926666c756b03)
(br 86
(br 150
(k 7 10 0x2bc30aae21ce73da2c195f288a9221c938cad423c96888bd1ec25cea44d5d464dc9714a88a1ce714666d5d5e33449a229775c94a588fa38eb52c5c5a8872fd1621cbf0f6cd57837a0c891ce7b06f3a91287518cd126652f52f33)
(br 120
(k 6 9 0x9f8619c81ee7f4599c6428b3f575165162e13aa32aa97107aaa2e67291193da8a1f445a7e999ec65aac845894612e45cfd7e4e54512138d559b1d)
(k 7 11 0x12e45aac25c4cabcca25c24d2e1855e45d5666bf17e5191147606e70bf3e4eb92897ccc94c0e1a247032fc48d1637b363aa104ba6721207498e88b2be4ab515e678b525c7b518a527eaba4dd64e44bcfc8b10eb58184b95ecd0b121c934bd4c2555e4b984438f63787b91a8c3390e254890f643cfc254de9d51b3e6719)))
(br 142
(br 153
(k 7 12 0xb112639d465088725d6225c5d66e789cea337d3ca88c719a6f98a249189ba1d6a4c5e228d2e9b24631de2f509d6383da849d668c72741bd0e63a2caba5d622ae6f4343798e810fabd51c645087919d3233d162d443902a12655e19d2e1ec992327a8af63936811714c9bd46bf)
(k 7 13 0x5aae4205428cb347889b2251973a6e3d48cc5e5aa31624e84b4f25d508bf17f472f72326290a736b4ca4ac70e75191948ce71424b9cef10fa7a91262825975435d459231ce7897f6b4c8bf25ca30aab34a3a7a0e1166728d7ea111639c739bd46b90cd4b8bf3351651c656b3f19a284c596931788872ae9f9bc938cbac7892e27ea3738f12731914262b9d161eaf148d32334b94656b03))
(br 156
(br 51
(k 7 12 0x1ce9b22abf09b5ac9478a547389d78878a5496a657ec50bf7c87d17e92cb43e902cd8aa845e96255c9726c5192ebd08351ac45f96d2f56a4d92ec10f69d3e8cd17e40cdf4d19b254a88bcb49f93a55e5b130b24ab35431925a1424cd65137884cd1c4ab1d7ef5)
(k 7 11 0x3c4952845e99a9699451896a658a4aafc0812f546c13e94222c5eb052a2547d4ec645f8af438a355d2ef51555f9ce22b3f275420bd98c54304fb255a85aa2cc11ea9d0fa28d6abd162cd8c8f50978cad4ac8f51eb5951899284c75f8c789c945f8a18cc5e5a75))
(br 163
(br 58
(k 7 10 0xaf0bd43a8c96899c35150a337cb58ea1020eafa5cc62a9289d1215791551cb451af4cd8cad452e1a6684351945984a39988b0ceaf31ca39684d9328b13250b1c4c942af142a38aafc40e328684a8fa4c86545c36421469b11651afd1996925116578bd51c642649b5f95e2c4a1638bd51cc62ae7)
(k 6 8 0x12d8ca1d5724296830c94b5a5abc5a9317888996bac2d45351f3b8cc0c6094620eeb0c2671120fac18ca8d0e5f846642590b51860e51d2d5f33))
(k 7 10 0x287211472d2322be6294843a5c6693a5aabe4221c9796d2c4b4ca495218393b8cbac4ed37869ea8cc0c8389d90a5a1945e99b077c897247071325893741d2abf8690d4b5ea28c9717a33d3ae706767d5c5e88b14aaf6686f4ec1e3333)))))))
(br 96
(br 100
(br 122
(k 6 8 0x1231eeed037b1cfa11ef756c64204254973eb1e6725072cbe922647b2069598c342bd7e55cce2ee2e23c434ab89d5d2f4b8911d44bc6f4b9f58f2d)
(k 7 11 0x1574bc8f8cad42a6973e89989f75a555a02b9f52f131e49989f75a557b25025d8e7d2f64a17a890571bd2e7d07323cc7aea5632e5031d132112e639ac4c8c73e95abf92bb431c97908a4ac20f29799c957a5689111296a644b86392f494c9f5ca06f2658f2107b1bd8e27cab9bd2f330c79896590c0d2b0d))
(br 114
(br 90
(k 6 8 0x2ac9912f89a1d1115a5583cd352d5cc841d51e2b475a3d3e4dd325e957252ba1c55a4465a4b53e5584b9f57b19)
(br 115
(k 5 7 0x4b41f5721f463a658b214442265a18e993e87d5e88756c941d65a206875689728cc73e97b19)
(k 7 12 0x1466f1467d0de9f2f476892995415691524b413e8ad0cb0d588ed1f43e95132c35320cb255e8ad27292abaa09f49f0873eaf6321eb4115a5198e4f97b250893e9234458a1f465869ea990a4ac2ac9d5123e972ed96a5c1b443ab51624452cda3dd7a891d67bab64a434f521a96b153240d212e492a5a892b5daab)))
(br 93
(k 6 9 0x16251af42057a3d440a22c527c49502bd96a5c10d4c9f5da56896cdc4ba6e51d1196c3440a7d8abf1154957a12d4cafd8ae7)
(br 156
(k 7 11 0x11922e888752f48ba0632b53144b4479f56a2fcb50e63dc6f47c64ab5688f0654b9572312e8991323c5aa2681519ef195ec942fe5a4b4409727d5a8b515620e4dd2d6b2508311340a5cfb195ec5424b415f84e95b4b5a85693a970b943ad47baae461b447ab47d15a4ea7cab29a818c85fd1c871729192540a5c55b1e5af50f7929ea49451bd65a2b556494f52b57e2b42af2d40bd56aed)
(br 163
(br 90
(k 6 9 0x2b462830d255a4bc57947578ccb453632102af96bd43a8329cd5a4c826dee8f15a734f8f7558a327c9b0eba593e955ec944088ca62bd4a9325585ec943ec64b9264ea119a5abd3f15)
(k 7 11 0x2744396227cb192ab447a267bbd428cfabd12d6292d122c77a8329ea8131dda4cd2d09e48d741952a5693e18b2d48d2e1a18a811464893f0d122c78aafc8692d7a83c9ef255e88f27d8a24aeb40c92bdd5aab14662855ab451af64a27c23caf92af62ae7))
(k 6 8 0xc55fc34ed1eab50ed5e96a2d5ea21caf28cbf62cb45aa22909ea4cd038685d1466f0ab2f52f234465a3dca0afce71ea92ad45f95673cb6fead))))))
(br 86
(br 146
(br 123
(k 7 10 0xcf2944bd7a972842f52e5095533449afc21ca53f8e6cf32cdc3999a0e58caf52e152cf5089f1ec930953d89733461499957f2912e33d6a8f0e52aa96984fe23d2e2d497628615f822252986967f296919cd9eab)
(br 117
(k 6 11 0xcd19a21c9f24d1196a5c5193725b0d66a8424c879b91eb512e254cd9b9214bc41a969b92e9547b244cc8390f4b4dd2d86afc478fe5f8e54450e444c53252eab)
(br 153
(k 7 9 0x2fc8b1426497eaf17e54d9a5e8cd255929717e1cecf2fd7617e66c1d5e1845892643d4d2e651468394227c32a1d6a334bd4b89712ecd25592730af5ea5a33c2be46cd5094715f3715f075f8972bd930d)
(br 93
(k 6 8 0x28cb116a5f8a39961b21232126cd2c4bf9b8b173c24334a3147373985d39c5ea5cbf86849932b525d1f2d)
(k 7 12 0xe64ba1ac92542d5265286514a449cd92cd06f96844e72e725cb5479090cf5a92f2d39a8c39cb5478cf395092844f90eb539817b119b95532489aaabd86911558c947cb4378bf88a023349512abd64c241cd0e55843a24439f57ae54b8b521221d2e4246173af4918b52e8b54f8a152b3443a52132654b61abf12e8689722c7b5f87b66b255f4b)))))
(br 136
(k 7 12 0x9d2a224690d567f0d1ce4e632e51e27383a8cb0d5f8868bfa2994f1628256bb0d64a2c39c90aaeaa17e7899321868c58e85fc34a5176e596a64177297395528b378e955146579760c2754dc5ed8421d573ad55134bb165b090a28f79bd559e23e90d354562a32545450997891e43cfc7ba428c994466267ba43578e8aec646797e8c9965ab528a1ef2355a325d9094fc55bdd7eed)
(br 131
(k 7 14 0x1cb23043d1c6f99a465292308b999bc32906a54a853e6ef7768831da972661f4b57bb3dcb1916a28ab572c844ceaa0df338c8bf12a7bb244cd7e25592f17aca43267e2d4bf26ec97589cc644ec8c4c9da5256b377bc7448de22fd19758f10cabf3264212f23145329211beaabf24690bc457b2419275b29ca15e398af22d9a2f52e75aa86697e6122c6fa2c66670d)
(br 156
(br 118
(k 4 5 0x3dc5f8ab64c84728ab2fc47b25ef19)
(k 7 11 0x8bc047b88b2bcf74a8af90c643a94117b174058a52491c04ab8cb195acb444cf72fe321ef19a28cd11f13246274ab89d256a24664c8455c4c96992f762c743c6b244d923249517713119475e2bfa3864ca4f104c9271378984a34b8ab3c478afccf43855b3c558992664c9ede2bf132185161fc8bab8f6c97bbd44a4ab968874bc5190e6797b23808ab1561768ab590828c8737b3c4baf632e5))
(br 151
(k 7 8 0x1da2edcb1913a3dc9755cb43963245d0996cdc8ba023b44b9771f849551da2d5cb4990d14968bf7a852aadca3d5932917648d9e55833ccc43cfd7e19e670ce7f22e8b6492340d2d2322f67e96a8c968b15db952f0d)
(br 150
(k 6 10 0x498f73d8f14388755a2c44ccd28eae3243252f13a58ab08752bc5d7411453269623b45113498a343bc4b3330ca2ae82b511e17e970eacd17ebb498cd528bf252f73359309)
(k 7 12 0x28b1f0ed8f93f91c34192b575843ad4c93c67e818f117e78ac666554669473784c7478845b247abc5ee1ea72c0e8251428ac97abde2e126bf1eaf112ac99991d504a11cb5532613290f64383a94721c9732d545dd57aaad491992c58e8c9768a2ad5ca09732afc24c87264caf115e4bb261b21)))))))
(br 131
(br 76
(k 7 11 0x6728c8b2bc8693178bd44766e3d5e2b524a8a832abc92bde6e55457c561aed21a2047abc44a9cb0d0f578a75463d492b951d7bb3ca590d072d2d2186a5dce1164ba049f9d70d5f91d12172a3a9d5ab149083dde3317a8e592a3a47457c95da4fc97a42e51caaf86b244749d629ca24a5652386a3ae550886a3ac53b57e7890d24aed12186890a263c9f44e4e69592b9592c7)
(br 81
(br 90
(k 7 10 0x20223e4abd11e4e8e54054a22b3319b2529a6693b3940502cf066abce5a58c50e2bd47892a2a7d24a80b3438a3280af50219a7aa0de21f572871e25c8af3aca519a812c83ea9f333acde242e53b51519a10157b350247c96969f)
(k 7 11 0x4cdca9d2668aaf4399333b53acd05892b19669235ea5c4342be2a87668f53347aa1a9ca3a9d0de8693ae567a844f98e24acd21a8aa2e7687928af72be4abd40afc52892d2c3e9194eccdca11e40c542be2a72c957ae71398b8a545899af41c6669f13ec58683ea94c526257af62a13b332669f0fa4ece5eaf1))
(br 56
(br 118
(k 6 9 0xc94bcfc27ccd2e486b252f3317e24a95092ce52ae564b1c4c63a17abf2864a4dcaacc46497e4b90f3f0e5b28c7aa8c7aeccc255925fce632f7)
(br 90
(k 6 10 0x679928f13f4d24a495214f84ebdd9e46592e523280a4acd0973267e10f3f19b457593f4ddef1d0754767e52d5e6793f152023f8f7478e54e8439253fd2d3e1ee871fd36bd)
(k 7 11 0x2769799b249d1153241e64abf759257b878a449522a9292a6157af48e9221948131d7e27e99a5c2449530916af739e23acaf4351d64b141bd3a4b8c743457a1c7bb3d42494809552864a8131d7e2849510e5ea4448c35e2263334752564b342c443b152e3dc3792349b1d422bc8b1724e97b3373899c349cc9592e5)))
(br 71
(k 7 10 0x7d1ee4bdcaed5ea5c1cb255e95ee721a4a5ea27d8a45d7af11d64993e4dd4b6788a9cb4b24af75ead444c72a56723951d25e8ca3ab53b67e4750d21ae5908576329093792b951d758f54747aa3ab51398cbb5eec9)
(k 7 11 0x789ce314cd3b57e1cacf3c4275ca62b9c334ed9ca02bf99a2c11678992c590864c8d9a3b41857a2859a2a4a176ccd7e2e50d2029cc5c6299a8b272334bda28c986c945097e64bb696af0ed6683b632cd508bd33452e4a76a057e1eb293b5922728b0c994bd5e2f718a5888699a91788ed3d47699a23af5395253ea4472a4a66a9472894cee1a21a66ccc3eb964a0e59cc642a539339cb2576a5592c7)))))
(br 136
(br 76
(k 7 10 0x1765ac545fbb48e8e748cb54b5cb010e57b8e75d97e05dcdcfae56484d97f2d1365fa3a96cdd6a12ae53b58f250554cac74e880afc4853f639214fd0345b252a40cbb242c7044cbd1396a42c972c34729ee4e85fad69a3dc5f9ef3717ec78e832993038689d872d851225cf70972eceac75fc945fac290c265ac5)
(br 81
(k 7 10 0x13696af453ce54e884cb496c954ae721a62bc41ce7507d67b94ed4e8ed52925106ed5ec6412a52e4a815eafc9289d628ed475721f421ce2bd4d852ce280a057e0fa8719e4393c67d5c1f5022bc9f1ee819e24b6968738af632b5)
(br 71
(k 7 11 0x86a548c89564b948ca945596164c247587da59523252a52864a258a25c6495e0f24a94c7d4bd2c4bbdd7b252267b9564e42552f3f12ef78cbb43acf792840d7b314042ecf22f696759ef254d92507d255924f25a76a4a3b57244cf73e92b571942ee7e2aaaecb6968192d297257baf632b5)
(k 6 11 0x435ca6292ac90bf578f181a1c4e94a2fd8a08b4ac34e5116c58189d116c557851642a55db9c325ca2fdda13ebd17abf928c93c448916bf62bdc4e90d4aa12294558955fb164a14a4aa44e52fddac7))))
(br 81
(br 146
(br 99
(k 5 10 0xb121c8c86f08cd2d0e7d728f54a91966a841f4b17294ae712d0df13629dabf)
(k 7 10 0x19aa139c668996297abf0bd738e7448b525c5eb9d367a873a945ab3c5a92a2554acd109488e220c973e8af424f74aaf632730ed2941f6964baf63213625a849f632bd738a38ba528795ec656a8f17e142bf7689cafd2a39cbb5287aa327d1eb2d04b66e7d8caec96a3a4b5373eafd6a2fc9b97eb5668a7b9c0fb2d4ba6c23caf7387d2552e25c7babca594b38a1d6b190e218c674aafd7a81))
(br 156
(k 7 12 0x3b45e98b2d39cf111d2748ea2ab95a89d2e5ce475e34f0e57384a8fabd4b8cd13a22a8ea46c73eb9542202bd5aa6c4756a628a14050225ac563afc1027d1031d4b56a25a8a9f40b27540ad57a2d44abc4254de9d12ac7668c72e4b506f67a743eaf5ca2f49d2d4639f44098e9512a5aae5db191422056a788b54385d157789f4ed4b8c525c40a8440afdee024a66a13e93a6f3b58ef5)
(k 7 10 0x3b4e51193a92acd0c74353221a9991b14396461caed8caf433c95868aac559a2edda7a84eb3c8cb1dcaa112e4391517680a6c4fbd68a0bb8aa6c51e5b199bad4315325e88091c335d66725d02226c53b58ebf)))
(br 76
(br 146
(br 99
(k 7 10 0xbf404c90bb50a943c8f7968bb4751222a7bd0443666909093deba790e2378ce3aaa72d5fb1473992292286b30d12d86d84ca1ee43a849687d90b25120793e890c352ac94db94395564b57e1132125a19cfabf0aa72a5592ed)
(k 7 12 0xe576b241d6bf25ca64a819d764bafdda3b4b515ee712ac947d4c1945da6c25f2d47502bf5a8bf62828465578655dafcc976864a249b0c944a3c8e9da6572cdc628c5192e525dd62fc7294acf7baac5f92164857afcc94a89b92d4b9cebb0a6978fa4be662ec9790b25ca0bba5afc4b89799b245d92e448eb25ebb5fcb58b0d))
(k 7 10 0x139274e53b45f9db15072b248b9eecf7a8973248ba04e562cb4629da7282d4ed98aec4b97672b162b3717e25aa13162a55490d250122b6172898afcc976b1c3958e13772aec10e8972b1d423148a8c791a5ae54b93f1da62a5c242794b58a76b1c1e569102378eb2d62aed7e19e8b25cc71ea62a63030c74a98b210bb25d8b2d0572066727e9731e9231c9790b95930d))
(k 7 11 0x899eeed1bc1cabd315eeab1013957a578a52558ee714a424bb2bca5b9472bdd7b1913752ca96790139412a3cd1ce58cabc72bdd7a1538c936795dad4464f52e8848aba5e5b1348576242ed1133ab94a52328493972a558e12f0912e2558ee50fa2d4f216a52bd4bb2d1124a889255cb0d0ba3c8bb12a978483e8f29772af6961192e8f2b5314950fa474f24644ba24ba4ab95d6c9))))))))
(br 117
(br 91
(br 139
(k 7 10 0x1254348ea72bd3549ca3ac510d89ab44ea1a7b91d2b45892d56c35ab1923a15b2d7c94b4b61aa118a06992b3483b15222f449512cd4fa3a1630d116439c4356667356bc4929255e84f92f07669093c58ac9)
(br 137
(k 7 12 0x84a1a8e99a4752f6290d56a5c3dd9a2071d6ac644957a14144b145493ad58e89d07162a5c92947849cc968731c5aa8b56aac628c54892d4955a2f4a0a66d58ebc44b838c947d488a921a434f792a459a23a9721a9925278a1a9162854a1c9704f1cd568b56afc22d56788ab3c64a4d5255e91d15b3512f2566884d4d293c58ac9)
(br 131
(k 7 11 0x72c5415b25979339d8b123a9d116ad13a56b95aa275431928a1ce4a2448b86884a5c915e886a322449f8accc3c8799b832a46aa8cc959a22b2f4a4849464248b4890d4cc758a2b415d2e48cdc8e88b9da670d72afc5e99a4e91513b66c952222d210e23993b45c955af10a9928103094bc957a474548328fb3f488f3256684ed2f4bc9425f094bc758a12319484484e71d0f7978a98ea3dcac9)
(k 7 11 0x92c2466a528ec642b59215362a5c4057a5698aab326124252524aab15ac988892b36332f10909eb563b41558aa955628ad9799b1d64862827b3b45ab5ab2113d5e90d2b59a08999cf5ab1d788cd35537072ca425c6fb5c75ab330b11e43c8b14bccdaa66cee3303))))
(br 85
(br 151
(k 7 9 0x1271ab150b588872b562a8ec0c4b51d5a98a24f25062a1ce2b5568bf18a56a5d330118a11d62a5d322f4c56085714b27913398c981a1c4d58a0e31f1fd929756c241c5255693218a9918ac10c52594a0da871cc2863a7f64ab61208b5ab2492af622f7)
(br 106
(k 5 7 0x56c4c9294e29e261829f2b426582e593c3444942465164351d4c91547447c656b03)
(k 7 11 0x20249cf788ad48f8e544b1447489c956a7297e43444c7d133dcbf62a6448443c76063e62625a50443ad63b1321a8e96b272123252e424b543c7e863dd130f75ac74bd11693afe2225a445cb0117f0d3dc439ee6290964c7c2ae49c252e3f87b9cc8b0f150516871fe8f1392ab49289ab15257c8e5496222f492a3ead09da395ac5848c50ad8cb96061f34b14ea3c4d03089c957a6295a29c9972c9e1ac1)))
(br 139
(br 100
(k 6 8 0xe73d5ec446087323a8f56c242b48f628cd4841fc955689f66bc64a3349b91eb515d479094bb163b07)
(br 120
(k 6 9 0x2b424d5a22452a8c4990ead628a3126ad66c94439462f6722253e4955ad51454d57b11086a4443ab58a04fa5663154357a1311e5aa9f242ad043ccd5b0d1532ca6ad1d0e529474fc959b07)
(k 7 11 0x3345caf42c32f4c8871bd46c518a5e886a4d76ad0ad86b54515254355a09f86ab40cb1d2a71543c1d9a22a3365b0d6aa842c55a1620c3354fab5820de52c1d9a14acd2b51d182284ad25a50a7d9b0d6ac641024c91ebb2b5110e6c1848479826a994978d524e5a27c8724e4aad7c89e94566c648cc94a08876a8cd2be722f4cd4fc544246f24e6e8cc760eb5)))
(br 79
(br 151
(k 7 13 0x264d52b46aa84335aa19ad550c644a95a40a52bf1ca92a1240492c4472c26a6334bd2b68a42466c1e52c911924e7bb24bb0f220f1549502cd4792d4648ea6a96ab4888cd8c8c98e8a5a064a5ea2b070bd888cd8cbdea641c3895a87274297014954660a047ba7a8395a8fa287bc45155c9030798a86b0f31519b338cc1daab5)
(br 157
(k 7 9 0x670d58ca9c33a5c23e02335193c425582bf23e1b27192609aa4855a3043e96ad58cc0c92a3a668814a4568956084ab06ab0d5f847c951d19b296484ac342b57e19d9b25788b1266793242c55a2129586b0421ac1728815a95abf12514aa7479336ab363307)
(k 7 10 0x252326670711d809193c456982bf868bf3242d5931d838ad464f11eec90ad0d707a5ad44c8813c56abf88c9c84890ab6060952e56ac116a40de2d516a6491178ab63e4343c5aa60cf4355e289111789924456aad22a3c6222f4992b44a95ac186afe4e21a33652bf252c93c60f47)))
(br 73
(k 6 9 0x88a3ac916a64913445e2ad033bc62681b544756a454c5355e207ba4337329031d64c1c9282b59af112d4bb561a4862223b1111d5a89ec851d788978cb56062d4f1324789923c5aa952c60f3b)
(br 106
(k 4 6 0x4660ea108cc74e52b60eb5)
(k 7 12 0x1466093756af4cd202264ad84a0ec54644660ea108ac050341d9a5e8a5a3281a99073048e94b84a22ada2884d1d1919a5ec7451cce84c550327a2f45ec250372c7c47e028ea322b49784bde6eb50952458a194815a8652059a2d57a475014dc9bb1532212c5395824dd5abf0cd0dab580a068491d48496c050327a265cb099b90115b0916a5e95b11a2884a3cc19488ea4b07404a58e5264ad4bc26a6c9)))))))
(br 129
(br 115
(br 106
(br 69
(k 7 10 0x72cf4728da4e4e53e93b1911d8395a4344cc744351189ab4ca485e2404f2c50a56283ccf4fa475122c4166528ec4d5a47458c643cc040db195889e93530c6430c7626ada089093d2c6333b27a2763a56c4e66b7292485114545493b1d9e8838b59ec8c5ac760223b3f087b5cbc5492a5895d50cee1a12b4f10f3f27a4ea3b3314a51d013952a19d3958cee32cf)
(br 90
(k 5 10 0x22212e2ad0f4f41c55a773d0f29b8eae488ab49384d9023ccf64627a798a89b13a3ccf63b01)
(br 76
(k 6 8 0x1e64251c40b3e5e13c4dad66518e7b91c340f2396827d9e90139435cbe1b150de274796283169e4ee7a7b2ac3ca6d8f1d)
(br 62
(k 7 10 0x475390e597a474b23a19e4613b1d63a6c9ca4628c63a763a7b2320f69d25e3a1ec9f25e433b2468e9294849ea0315a58b5a432753d291464ec74f62544a52131d3a7b27c979dccc16391a6c63cecce2e49522a8ea8e7e4544fc645cc745c92b013c88eae48a8b98ea8dca07b518e54ac658341)
(k 6 8 0x95224474f26b27e4764ea5913ad9ec5ea6c898c123a7912aa323a8ca74d64851515a4a53b1924f0129e89c74f623b5513b8ecf48aa3a474f30127628e3a56c64c333)))))
(br 114
(br 136
(k 6 8 0xda951f4a29565dc043e88b4ec648e93a1925ad352a89b142327b678930f6cf4783db3cca16acf55ab45d854cc46495a51e9f2f45826e7f2349d2f4c8954a43e8e643cbd4f0d)
(k 7 13 0x4551d28e53959584653585d48d9e1743e9bd760faa3d25930d2025c92908745c359e5d9151731d0cf4ec6672a305dca6120871ed9f2f8684eb3cbb8cab442497c8e1a1f4c58a83ccf63a8cadc17b2f4dc22d9f0d8a96b19e89a7b3b8c89eae42e6baa28bd9ec6424ccf458c5525330d9182f63262d1413a4cb167a1bd0997c349d936b98ec1c9885d4a85d629414a4fa4f4bd156ad2765c86f949f632c1))
(br 134
(br 86
(k 5 7 0xa49d444d8a2759e5da6489a5e4bd8a5da2c8e8a119445b26522eccf3265f09)
(k 7 11 0x755bc2425e65aaa644d49dc1d064f8979ec83a5e8b3ab3c51d32888a3202a712f3d9569da6441a028b679654841e5322967b45c444ed4e4c92984c1d9295098dd5462dca5a770753894a7707146b784af44bd1283a221224ec444447148c1d4e4f491a3a32643070ca19c7a4ec4451d013c8aea2d920dec919463ac2795dcbd32c5))
(br 138
(k 7 9 0x22cab222bb1365d84f6032f44612c711e20f01459565d982b52c216aa7a2e2252c94a2e0e17445c4c83ac2795b85d9744c9f582c526226e024fe721363da043d9368f83840a8c559e56e0e6479573117655c6582bd)
(k 7 13 0x6556a030913b53a9a89c6483a0213b3d41e4214e5aa742d626ad22644d4e144264ab4b8831ed3a45994f1a78bb22d6b3d88b143a89d1e56e2028c972755193521ca893a45a663aa6b131e2a35684f602991730709d809425ca8c325164790ead5a93f27707059839e40f33b4cd6e22e0f210972448f22e8a9498f2f0458f24ecf56e22c9d8889d22e0e2ac9a8de9d56c4d8b1d)))))
(br 145
(br 106
(br 90
(k 5 8 0x9795c4d92149c1c2764f24c4e9fc465ca8e9414f6028b83b3c4860e2ae5e3054697)
(br 69
(k 7 11 0x2859e671263d82c49941919435433b27a8e99472a028ed059f0718a5590749a5c668f21629727a56bc6762c4ad3c536174a4a7aab14666d549ea1a809e4629491373d56bc6ba202a52e48ea244b9f47287330ab682b7)
(k 7 10 0x6396e830f25ba5c404d63d88913a569825ea5d3625c4bd2c509ec2265e3d8895baac4ba0e2256e9ba09bc6396ea58f64ed392b463c75e224c1fe0ecf19e49b1c3c89b51add422544d9012b4e5a5af49329623b334dadd2e7d1551945463a809e58a5581563da0eab0d13d3cc0458946284c5137013cc758e474a33c463aad9e99)))
(br 151
(k 7 11 0x145434c70ad3fb3c2b456c34f539adc28e8a5c872a5c87869ac8682650e5b8671cd4f0d19a76b1d927b0b588a0233cb72b4c9a28a12d5721ca7919ea10c1264ad43872a1d6ec986a2c2b5820adaaa1d7a2b44ceaabd5b8a51464355acd508875a88e8cd22c769961a88a1c669eab764a6c2f61a435920b74cc35ca1ea995482754eb70f5a6a7a8ea1a992825aab602ab)
(br 131
(k 7 13 0x262e51ca64c344dd6a26d935510e116a75b927450da3e929649824a4f15684394264ca5da0aec6537370c14396eb972d042b68a768ad28a958681f5e28693a8b244ad305ea1430d72ac4274de264f2284912759a51562314b916266ced16284c9172b54dc744e8a72759a6391d43476a3b455086698aad788ed3c429c993c9cb0d21a6689576b1d927b)
(br 136
(k 6 10 0xa32dced10e326424856f0d22a324ad192750c95398e9514ec5868c9265ca769ec5697a76a2a6296a2aa9d2b4b51554eb16421ec7696462b1c9b7b875394c50de4dad5471d)
(br 156
(k 7 11 0x25c3f92e2ad0f6b1926799c3250e7b0639bc9e8975c98e55a1ed617287338ab192a731cf6c12828e9624649b5e83c4b55ea6d0e2c51d678a118af13da8c7a9ca3d4c518b3329cf605c9f632e515af5a096218eae8f553d25311622f4ad1f5ef1915678cf63ab7)
(k 6 11 0x21c44aac3d55a2adcab113a4a95a728e5649ec538c5396663d4ad395622b49d0c78aa649e90d3c49d2ae7e3d676a727a3155a4dcce3a2031515a3ebd41b5ea56b9682b7))))))
(br 85
(br 106
(k 7 10 0x1ec4ba3c8a91f80cbc4650147512404f2b70ad90a3a1ee3245472a025d1b42262690ab42b56f1da0a2c8684fcbe2a33cc70411346d7aa7cad908c718ef18ea64728798e827d3a33c9f3cd5c276bd24f1d3ca3e3223a93cf52f8095ab5)
(br 96
(k 7 13 0x4ec652950409f6295b210e54588f5ac666a16b198894115aed94d7c16a8f9b9928c83b55a7298b2918a21c8f56c844fc442c53a13e58cd57a7a9cb192892121a569eac9115449ea1ea8756d068747058c364e394c52b652314a0bd6422449f2b429e6abd2d45abd43db96333b17a628f55a8f564915435ca2d42d50e8fd0d5b2f)
(br 91
(k 7 12 0x1928cc4d2118a4c89d5388caf4ad316126909fa87354a61244d2976884c6464c86767b29a465ca1eb134855a2457b4116b7ba261419cc4e8e3c56b10e0f25b21ec64f519b5bdd139f876c4c569eaf1045c4d5b41a189d212bd31433d5a275ea62c4c78a83219dc74394ad84844b14bd08945ab59239480af490ab6832f)
(k 7 12 0x22af54750d072a5e6ec531c7aa3a22cc528ee586b249ea1a62a86314d23153e3163a116c50c53961ac99788cad41e54e7691d5aaf44756ac54788b29453af486b94c518af114a5e9cb193dc4472a3a4bd414661247dda07f4bcbc4762297bdd8a2228755c7b08b4392f430b54390922c80bdd2e425413fcbd9250497ad44762297bdd9ead))))
(br 120
(br 157
(k 7 11 0x435190f7210ce3d4b54bc749f033a7e3209f336ab3319e33c9f2b6671986c1c6283252b0d314f6314b54f89ead63b112324845ac65062d47f19c97568992d47f19c970fa4cb1e3a23a8caf4b51332d632cd4f8275eb2113e275071918e4653d33867132c741c759ed51ea2f44eb3490b148e986663d5322b4a524258bd489a42c505d418b18e890974b156b5483a9a4851d5688ca3a4f642ad6ab3516b7)
(k 7 11 0xbb0b14755a6a889c4576931121ab194a4355371d9993226acd22294b142672956b5432943668ad6ac7516444a0a3a475aa33494a32d5a5a2e8e22c7ac846ac641eb133d8ad3d44f626c50368e31356b5517290f5898650ca56a9acd4587a93d44d5a8b6ac76d6b70b720f297aa1a0f645a56221169d334b58e8f508b99c643e9172944431cf645c75aacf))
(br 100
(br 91
(br 157
(k 6 10 0x45a671d1ea1edda15af53163a63888d5c4452f3f0c199d7d4b86c4c44876ca53721245c355a4354b4dd8b2104cc35ca25f0d1124cc758a7908933e1a8c81965286a2d5acd)
(k 7 10 0x9712e4c9224b15f4bce663863dac63853cbe1a246534bbb8910f52b6aaa5c36267b19a569193142267d54bd432ab65252d2115acd0ad948ad9aa3a88c4c132652b6aa09672a22731ca87a5cbe1a8b21a44d7a4844be1b13768949f4877a8651e5ca24445ab59a9b))
(br 151
(k 7 10 0xc139472a1b1101952b0d60886c455a8b0658e8658690d88a6c4466e276ad9493b314e50f23157699136ad1125e95a0cf3b4ab061a9f045c353256b3c2228ed555a1db071daf51da4ed4b39ab65214e5b1424c95a4ed2a6f20f5f08b1cd4f4b86884867d7d559dc348692aed14a4352acd23a60bd58e7b)
(k 7 11 0x9b19abb063c753247445c355a9321a8ea2621a639ec63c7622484cd25d5a22240894c1cc14461a950ad86c841cd5acd4fcec4a5ca2561a18e3361b3b27612b3b4759a12b29769297a9ca7b8393b09f9d91d1fc733dca49092a66913212cd3dc355acf)))
(br 90
(br 103
(k 6 8 0x15a47c5dc56c28f2e423a66cee0e1731d88c640e58ccee0e0e5989a49da7e221463d51e56d142648f8a8ed2b6236197d2c4ee3a2771d47e022031515b11486961ac8b08b0f29d27ae583cee32d5)
(k 7 10 0x405aa354ad4066e9b1153b5722f4cd809117295a3552117280c54974b26e4ed411079dc751e465414755a2328b0978ea420f28f25e333b6aa4c23c3cb55365d8d516c4b11e5c8839e5aa9b13247aee5e1079e8ad66cdc4f65f1119b1d0b93568219aad3566f211113351e5698205ecf60e790f2cd6ac66769f))
(br 140
(br 157
(k 7 11 0x3d9bd3acf14f1109515a4ab3e1a274975e844c3d9e53acf7284a9bca5106284953794acf66c1c2561a7a9cac10c74993e27d2e27c671ec33c7f838b13384ea4d8e8317a49a5cfa25c33a0e294295626741b3d16d51ea20daa47460bd422d06d5898ad294f526620d16d5588a2af42f696e512152ce53e85ea0c4fc9645a5e66d53c81e46da6a9445b559ab7)
(k 7 10 0x9b2ec11ebb56866a2daa9326e25eb622c999163ea8e4b2667ba589984d51d99b56267b1ca1959a4fc29627336aa2ed6b70ad5d9113549aa227ba5845add07444a08e51e49d99916d5b588ea74ad1133dadc1ee66a3a3b0711d3d8cda083da97293e91d23b3345b5542cf))
(k 5 6 0x354ed1cb0920e5b9296a9094a65f0d1aa3556e1324b1aa9b2ee5f15))))))))
(br 137
(br 93
(br 103
(k 6 10 0x4c90d6488f5a8995fcbc4b61a63866afc4b61a0fb1963a84b55187a99ac91eab547c943e56a25a84a8448926bf949171324992f93a5abf86ab42b57e264a56496b11)
(k 7 11 0x3c418b2f969253d5e29928c13b97c357a1ea7cd856a1eab18c90d3d5922332578a3c86a3229c2254f0d648589154c89996c35275f8a52b4f51eb192522af2d86afc9c8a592a22f18b9ec639da1eaf10849f5631947893a8496a5c729f228e8bd0e12bf11d3e56a8f11796c344b9394943e64a67a39390fe8cc962ef1568ad22f2d062c5e5b0d3c62293))
(br 123
(br 85
(br 146
(k 7 14 0x2942657ec52d4ed0c17688f08939add7a9117a0f2bf62c744b5322c51d47815311afcfc2f4bf9aa234b17f233db944587ba587b08894b2d9ed22458e6bf25c52ce64b94b45adebe1ec47876d2d2d3d96cb50b7a59cc9f929a59fd9e07f2d4d258d2c4896a23cb63f916116bf2dc8f1fcc22dce71923af1a387f061398f945adc96a7e1cc8b11639afcb70c27fa59ee46ad)
(k 7 11 0x1cb2918a7a89d5b89186498b1db5ab5163948eb1454e5a2dc7b91a3af54cce44258a265ca15aa525498b95da0c916aad96b145a932e534909039d4cf19e88b4265ac513d56bb4449327685fd2d16e53d8ad3b48cb944cb144f5194793556ad63b11))
(br 91
(k 7 11 0x334a52b45e936459394748b26e5a24acd2f6329709d5683d936adcb418e7d9cc65ea52ddaa10972a448af448952cd116ad0b12a4fa56bd652bf17a28652638282849db4b39d4c76ca4f6232cd31494bd4ed45b245e99a2b54a2228b27288cb58a25b234a44593b1d7a848b1426d2252b341848e97e8b8cab64af1)
(br 103
(k 6 9 0x7289d7689d31d321fd5a3244cad51f4b14b2828ec8e0e5fa6c3b5114e8233179ca744655a2b5db295087299a3b52a12b4b56ca57e3b4ad445927b)
(k 7 12 0x2fc2643e51d78ab57e8b0c931d321e28b568990bd3b52e3b5925ab04639468395a8b20e51a6d0e192a7222ed14222c2b697253b57e19aa715a83bb5932914e9d08b29d2d628c97a8cd92bc4f723192304ad18a6696264a3e9609d23af156a4d162842b59a25a92ab58af10ad9487a93952e4aad78afcf717))))
(br 99
(br 85
(k 6 11 0x25ec925e9d2943ca5a25b1141b144745964e9fa5b110ca48d1296cbe1ae5097a252d4c9553d53a2744cb958ac114a13a4cc758ab71392752dab8a15b8908a1274a996bd63a2845252d36a65cad5)
(br 69
(k 7 11 0x22a72cbc4565ed51478aa8d07062a652e254993557e0c14a92f72c364687123728bf3c478cec88a0f234c8335393c6d69dafc83c8daa9318a8a8f596a3214acd31452b55e233592b713d5292f13ac16282664a88b961228c25e5a3962b2f13a4ac444aa5a142e58ab561ae7)
(br 77
(k 7 11 0xa5182e524acd2723d5395b864b3c64ade0e19273a3c3950e52a8c1159a52ade4a608e51cb233c428526bf39daa7d12e5f8e573c2439d2f6494a0e7869d4508f25f9cf1d6a92329641e46c913b86b9dca99)
(k 7 11 0x1aa324e54cb9c324a37a9ca20ea16ab3c6a852d4652daaa13259e4648ebc466b256e3144bdaa1469592c3460c25ce6b1ca24daa608cf24d320cd64b3c92a12e7478c939c931aa6299a8307d6692d62a5d6e394c119ea59ced50a14183ea1292b348eb143ebd52eb735833632495e2738434cd49a55928f3044a9260f19fa4cfa53b543c4c94a8bf39d8a3c5aa25f2d424475930772a64b73b))))
(br 81
(br 61
(k 7 11 0x2f44459e9d35414f2d4cd6e246d566883a729d3542b61a49c6ad2deb2d67a847a84a95acf0cd2f4c599ade5219f2745c1d51d99ade1a26717266b76aafc939334e51d8b82f49d53d5c9ca3b335bbc42761a29d335e9aa9c8bd3563a1ab3309d869aacf56897a5309435cae7)
(br 77
(k 6 8 0x1072468720ecf19a1f57a2743eb55421d4cd2f43a9154ccfad55f87a94a6ad6c8eccde2b71154268e0bd8498eb6354bd1aa5ec345ea44ad12984b9696e7)
(k 7 12 0x11716acf23ab724ee714e1229729c569be2e15a72b04569cad51258387d23d5abd73847c951111e4ec1c8b8a77ab559e2049d35483ce4e506f9cc5c53a0e9ca52395aacf12e1ea839cadc4890772b9cd74b1e24386aafc294c535666f15b872c348ab55ce0f1438f15b90d73d2e468b)))
(br 75
(br 91
(k 7 11 0x1724b61a788751f5ea21a78c7478b24d73b2829290d84a6c5c896ab44467691b261a2b4c578a2c193095e90956844b24ad62aac314f5648e73d6b64548abe42f64a2ac89628c54955b09055b2682f58fd2c3b48ca4acd2f441cea3e64aad1f2c59497249515315e24ed2f0459372d97ab4495e31d23a4f46292d6997b261b33)
(br 96
(k 6 10 0x2c4769ea86b244d90d21a56a2e86838a0b14c92b62e0ad326668b26e5e8722a2f4c52b5f209564af42f66a0eb1f4a64aad84b9c224b5648f5728aba5e7325e4be5a7f212769c55aab)
(br 86
(k 7 12 0x2f4838f12585897a0ae8f64c2458a7696266c945c5c9990d97862c7e464bcbd4da1c3e50d4c892cb4e514b929ca50e6b095e825a9a9d51f093c418b572df2596a130d64b9c3c60e32478c1e664ec92a8683ccd16931ca4652d84839a64849e250c88d5d2f96909a0a24a5a4e84a5eab9c58a0897acb497c2592ab)
(k 7 11 0x2d445926c533422ecd78b245e886a0e4b5eb4b6484944ac25ca6296ac92964d9254560ebd738e50ed489cabd21a7ab25568f1da5a8113114be1ae52d497956f56484b61353123324adcb439696e78893b97c34224979e5ca21a5d64aad8a99))))
(br 69
(br 153
(k 7 10 0xc91aa9316a355e245d2f64a1c839aa438769930d41c9c8d556c5cf635478872cedab0749afc3c55a1e2ad39478b160e394ad27582097474f48cab4e56ab9c2b4d50ad9ec357e20ec5355ce15aa58ad5489ead32f66c359212256a4acd29434b1441a3a56b55e2b7)
(k 7 9 0x5397e3c60f3b1726a8c93dcbc608a76a86a926670c9608f156a1c30592a786c8c315921e287568c910ead84aac498ad6a856c25563d42b5524bd9b0d648f515ad5494325eb2318a6ac442fdea6ac75e2b7))
(br 147
(br 85
(k 7 10 0x3d491394274c58688698a7b72c4414e897289d48b04d512f7a92d4d52f3d4f99296a49496c452f84ab4849ca6a8e524453a75820e560992a727a44a1a246a0d0d2f7ab3d322829925a729832510eb5282a999e97c255a73)
(k 7 9 0x7387399e8f41ea60d59ec1e4623c91c1c33e0ead3fd2c21acd5691748daa14b8bab5e210d84b94556125554b868919bd176a9e2ad5f8cf22e84afc53c8c738cf5692311184b9dca39c41d11729eacf64d2ce67b))
(k 0 0 0x0))))))))
(br 145
(br 131
(br 165
(br 123
(k 7 11 0x10e3dc441ee022dca512a529ec29d6e569393dd1632cd18e16b318888708726cfa45adc2758e7b8cb945689d14ac73d85ca1c5f9ee22ed0f6284f116e3da7662f518a1ed9a5287b5692f3e47b40872adc80906729ed8e33466a443dab5e325)
(br 114
(k 7 12 0x5050eaf0485cf6f4b88b1bc2bb1940682929da7b6395c9e9da2f53a1929913327868af16e5ea5daa6b039936b7172869bc87518d52fc8c854afe1ab721a874583da1a5ca1c6a89d90b9d5e1166f2de4eece7b63ccc5296a7695a28c8ca2d3a22daa2844db258ecf)
(br 120
(k 6 10 0x28c8b2bca2a4a7ace4254c59e9ea27ac586852b143d8f2cd92a442dd165788723286a7a929ec52b14bd3fab43f892b358e3d47390e2b4cd3dc955ec9)
(br 144
(k 6 9 0x3246394714e3da0cada2b345c93a56bd42bc335161cd3a57d550622c3dabd5ad50992c44b92a4cb55061942bd7e7b5684cab495315930d)
(k 7 11 0xa2b34d50cf4e857a0daa64bd4768579ed5a3b4f940857a0cad6a8ed4e4c963c946393915f47a288131e4a0f6af0cfaaa75da0bd41d54ad6ac640f6c79289d7a8378f29709b378f68b06b22dce3dabdab0109e5789d90e578f9a7d550618e578cd2f50e2f56f554882feaa8b25c43abd5a0f6af64c3435632888c97a8b115e7b13243a442fd32274c137ab42bcf6c98687a8b50f2976acf60327)))))
(br 77
(br 123
(k 6 9 0xed2b456b349c8ada2af44959a5157ab70fa2c5ca2c5da668815eafc465257284cb963a19f256692949492d443364a56d15daa11224955af10f12e50eb5)
(br 153
(k 7 12 0x494955f96aed07b92af4578cd1558ca4aed3d672750a2c6525668a1768bd1945f99a752561a33dea9106aa2de25a8b709560a1d2e57ab45296a31e4a7a85acf45f9cc5ba5c3797a3db35ab010f22f5824956e1254abb4cd638769ea669ed5ec907b5783dafc79638b717e7b398b51e41d5225eafc31d9231d7e7b0ad8cd041430d5fb56ba07daad04b115e4e98e7b9c8c92fd52e5)
(k 5 8 0x1e5e22d6429301dac94a97ee59c8cd474d52824cb9642c7)))
(br 157
(br 147
(k 6 9 0x31c3558f3317715c5ab5453932c79e96c8e87f6a87f58b3c6098e162c14b89d394c113239582973587295a4c8bd4acf4cd2d9bc31d2a3984ab1d3219aa13254e31c729be667b)
(k 7 12 0x934e4162ed33672c719e9e86a93ca95f8cf2dd9a39c8695d6aafcb3cf4cd5785739c6aadd2e25c948aea2daabf172574a96a9e33d15e7c83dabdaacd2c89525286afccd19a973786aa1aa914e6a942cd1ea6a99af119a3367212d5a3c50d48a5d623b4d5232e5155325da729ec4a9626699272d3d8f33))
(br 69
(k 7 13 0xd52cc853906ac744bb96423343db9672c70f1578a2a84f11e2b1438ad404e547472a3b2106125dca8e8b156d16d6f70d5678d57389eb9c80adccf19e13d6e590f6c70f939cd5328f66f398629ca6ab9d5e244314ed2b4cda2972789643350d279bc668e5869722b5e2b1438b70b17899a4b92c394ada09bc5c9aa6698eaf1e286a024346515b41378f158a1ed733)
(k 6 9 0x19272c841aa5e99aaf538c71fca72dc9c24343143455793d2664e10263b2464bc4b6f70f1438cd3550d274e5638bf1ab01324cd31d5f33)))))
(br 128
(br 106
(br 147
(k 7 11 0x2d4730cea1a5c0bd4bb9c799e8509fc97668a71427f15597a5c7399e274811e4dea3a596c2045aa4d5e33c6f3f8e70799aa4c6f4b82055e5fb9c4cb3c455413c93a6f519ac2d49d3f863d0d6b2d48ed04f2ab099274f24a8952654629d5615ecd508a122e9512a6395b57a657e7b)
(br 153
(k 7 12 0x2fd8e7b06f1ec935fa2c1cea3a58e731cf612e63cbce71ec9799a3c97eb7459cc2256e16e794b85fb9c4b99a4e4cda08bf8a9bc5199a3c97e8cadd1763040a8c20546e724cd623a56a8c93458a72fca127a568992857e8cb9cf6af08ba5ca617e4ba54ce13d8b9ceaf3d8cd17e66a5d6f3b0ce9b8bd4b87b638574faa317abf17a5693aaea5d6e9b)
(k 7 12 0x2f52f4b31c3d87b638678fe9b1ed464ec9b0f2ab4bcfc6385fa2c45d2ce611651c972dce751cfc50b1d36264a11373f1cf4b57866a9ce72dc559361e43c9cf2fa5a5c1127f39ca70de73a5e9606ee72dd162dc5e94a5a932e74da8c3c97e668e751abec715)))
(br 91
(k 7 11 0x92a6c569ca62aac21a753945c93a6b33d36a321a314a55589b8aa2c409122f4c52752e2e49d3d935494c59d86697abf08a434ea114756695a4ea5d363345f99a3265f0d2e5173314a6285293b3d097285464ccf29b7284e94a8b26d9ac70975c93a31cf63248745872b1cb94d8f53944c87345b141cd5a5ec9556f7)
(br 81
(k 7 11 0x12e939bc93b3c2f64ee710d2e4de6784357ebd73873b1c25cde1033d2b5cebd33cb74b14114b1563852b1dce31d9e31d0e8b0814b8bd17b0d2e46694ac7438c76793917b2d0a5679255e98f1573a6c5f8a7314cd4e85eb9c29e5e88c9e1a24e9cb9d722fcf729d8e7b)
(br 86
(k 6 9 0x5f92e10e4bd2f3f39e5a297434bc7b9382f52f2f99c342f65e28697a5e7e4bc9726443ad64e08b97ad40d2871fed61fc97978873dc95eeab)
(k 7 11 0x27439d173f08aa94953154f2712a17ec52964a2554ec70ab5e8bf7284aafd8af70bf86862a5cf75585fb14e522a434f6956384351d93b24c508b6296abf18a3163af71161ca73475561a48ab9d1db58a5394c521a953db1e2216af725c4dcdc9392e2d4f512ec516acf7baac3d52e9d11573a4e17ec54bc34629ca2750d0fa22d2b3d26c9998abfaab1e5e99)))))
(br 134
(br 81
(br 77
(k 7 11 0x39c2f5ce508f26a8a192c546a93a31cf612f335ec742f5ce0cd92a2b470a1aaa4b335ba44679e24b9cead22a17e7b2844ca2a79a68a7a8f4b1333f8884b9cf2d12a790991ecfa22a452b24d3aa864ae5)
(k 7 10 0x49c913949f8b731e66132912226ac748b86f99ab64e7b22e19a6aac54e15acd3c50e21d6e1ab3f73850b346292af128e72c558e8b17e7392751d061ec871eaa7a8eb717ae74891725c8739d5a31c998d62c4d5a7adc3d8bf35b9dcb4b))
(br 91
(br 99
(k 6 8 0x33450b54509d466a44998ea6a8832459b5508b2d73f9089b1ee671d24a54b242c4a1928fa52c52cf2ab4c89925c2c69f1545850a1c908d5a59e536e5)
(k 7 11 0x5ea4415cbd96ab418a912f65ac913239cd53e925329221cf4f8aa3ee5136444d5a58cd474c92b5111564d91fa5b964a1922b26b72d2cab4c8f123a750cd3167a88a4426ca69ab4f9ea22ad13b21c9b5689727af16284dcbd2566b25173f15a4e9822c67617b1d324d60bd6ac74ad0755eb253624acd12f9eab49e972c50b12a63a56b542a5922b4a95fb951733))
(br 106
(k 7 11 0x7f24c9b19e73a2ca5896d54671ed8e0cf4599c7b99a0c22c979f8972a43e8b7dacca99638a72bc5f942c72d6378ce97a5e661ec9306f99a5c33a9c4beba25c2fd5e7b2ae4250d6ba8a664f1d12e39caf25e5a2bc97a5e662bc7f25cab099579ee4ead0fe2fd162647b5794b49c565624cc552e254ab0ca4b8929952ab108b97a84458795586f19c5593ed62ac8b97879254ab3da658ee5)
(br 96
(k 7 10 0x693e4b118eab095639ec1da874b83db157e2f55691099a4e7b5f858a5ebd4b88725d2755ab425c69b584dafcf625e5e4c863916950ca97588971624483ca658ac755b949094ba985692a72a2cab9785e92aa7099729334ab1c53c9cf6c9)
(br 86
(k 6 10 0xa191f97cb413ccd18af1438c52fdce24cab25abd4bcfc45866cfd4b928a5c95ce1cf4ba194b45c15e96e73dabc578bd4b872a1c4d89b31a5e5f330b1a189529658d0d2f2d9562fc7f22e4cabcf727)
(k 7 12 0x314c914e32696af0c953c9c4a93a274c58e88b648911da95275cac71621163d9d5155f857afc4547b41b1c99b252a25cc712e63afd8a29751565ca0909958e9d026c7b73b1c8b64a5409773d2d92474a5b9c7b63b94638485cf4b4fd2e15b73a5c9d93b162239ccf3240919fafcc9438c573a2c3958a18aab39d92971363163a3b522484ed6484ce968aa2c7b25a92942ab72b1e5e99))))))
(br 136
(k 7 12 0x4c946568a3459368724c464ad28b2572adc3956e27a43b14ed39472adcd61ca991ca56ad4ed14eb755d4c7298a2dd7a2b56a14e7331c8b648e54b47295b2555cbc17e559e2ad928649e33d15a78c958a14556afdda28b19264559315fbb452d3f0e74531d7e2a47326d5725729ec15b550ad5f9d5da465ca1e25ca2cab26d6a0f655dad8a3c462b1c568975e96a9b17a6295d56aae4b1d)
(k 7 11 0x9393d7b856b34c59c8b727a96ab44c65a15f4b9ece5aa14678d2c5e95af7928c71023158e314f59ca8c669ea22d8ab70639f58a25a812adeac10af16e51d8d8ad518a529aa27ad53046a9834b182c73e8ac946a5272d5968a30e75196e9b354ab5ec962af9)))))
(br 96
(k 5 8 0x39c49497c657a17ae75698b0917e0892057ec50c944af53e4bd193242c5ea5689f62afe2f0d)
(k 7 11 0x314b54044f8b12fd9e2d4e573c2462c34ed18a2d4c5848c50e78ead6021ca7698b094058e2fc52c6f7289f096399bd8ac986cbc23a8ccbc5297ae78088ccbe1a2f4cd3152918a66b1d0d1192d53e2d59e2d4bd73c96124f45e99b1927af90e7465025cc044d6330d08caf603398ba8c8088bcdca1a4b298482c4cd5087b5fb3c5a57e78c5c4b8cf5fcbe1aad))))))))))
(br 93
(br 86
(br 95
(br 73
(br 141
(k 7 9 0x3e5fe3950d67c9c57d127c93f858fb43484a1b37679dc96a6a4b5ca1b63a1b4505ca8696458c96434fb399dd9e3150d3d5250a4bd4b32d7cc5c8e9ca4266a424a1c34425caff0e57f927869ee9a23b0b1cb0929a9ba170d9f90924e45ec70d6793510950e6b0d495f2e7)
(br 161
(k 7 12 0x242fb1570921286a164348ea830942cee73885a4ee73dd343ba164348686d8ec2dcf3f0b91ea8ebc47a87b2361b698b85c9e27b504908849dc8b1b63a2e4849965b3f85a5c3b9f625b133ee1acf049e1afb264b5a889aa6492a1afb2d67e42e5a42c87d1c879e31745925314ab1ce8bc3612f9)
(k 7 10 0x43c87a027ccac67a1e33c96be62efb2827f8f61b4a31ee7e4b5f30b10b3b99e16a7d9dd177c88b394aa9f6b90c522e768bbc41edea969caff4bc4c426562a70d8994739df64352b0e793bec55a1b0ba6895c2513434fb67884a8484b1484a5b0b10d315e20ea77aac4c5795789a4efb7cc94929ca33eaa1e28962854e1b3f8588ba7ea31538ba5ccf7d84850b3bcfc3bb3c7f93f7889da173f86a5e2711)))
(br 85
(br 137
(k 6 8 0x1fc3951aeb30437897cd4db2721a7d8eb1ed0a1cb093ec49e86ed469594d484917473b5427707da1a893b87b2441cdca892c90d3e47ca5ec10551f9ed16a7)
(br 81
(k 5 9 0xfb4491d434fb4250a3d484b14b3272367db9c1ca84bad0a434888a08dcbb092229abed1277)
(k 7 9 0x86d5d2b2132f282ac9093ee6a164477fc6c8587cb9e360f70b0f72b1331b62a0c1550a29cfb3f9273d8266370d418ed2564465e8dbece75310b73a4e3b8a74588d0ee891273acee8522cc623693c2429e764268f0f1ce3bc2c4691222d3248c350624a7dc34939272e9379a8eba3c24ed11248884b14e546c44e743)))
(br 103
(br 81
(k 6 8 0x1426f12799a2650e367311b445ca3951b50837c5c394f54699c394f6972cbfc42850cdd552668dc644490699cb4ea1cc8d9bced3fd1b0d)
(k 7 13 0xeb49c8d9227317225a9944493a5b2f8690d8dc4c88a163ea1a8321621688d0c84ccc3b51a164e51da653dc4e5250c21296c4d339784ba1994318637da675712da18ed9991126a88cb6267b86896bec8587b86a23432164d61b3311a25b0d3d4f7135c899906532669399ca9939899090fb0d999edfe97))
(br 88
(k 6 9 0x86a643dc4c0368cb1760c352283147859fe494f53062e3950d73a2c4362643486c4c638b84a4f6f54947aa4a4b25e2e4f6ed85886ccc44dcb394bdfe97)
(br 76
(k 7 12 0x75a0c378f60def973c6c556263d437be62e12f4b0cb3726690d5497a8e1eceb888df2d858632368373c341f7257c87f20caa9eaa1a5e25e2263858485eb1324b113d90b43486c45ce21b3314729e7e495f31337bc43d896a367b1353387b4ba2e2649c88cb49ca4e42d2b969ec4365f333188684bcb58b1146d06ff)
(br 127
(k 6 9 0x15324284a1b3310d6288893384d35ca8910946d8a7abe44b61a445caeb088a2e86b14889174dd3386b954645b04459332b88ba123d64286ccc30642969cb133d884bacfb2123164286cccc697)
(k 7 11 0x46d8b010591c58a72a36a2c2499a270d1ca1f6634b92d444ed232e510f769333193337c358223612c6f86b141be36f57cc5c628ca5c8973ae3a25c94be5ea2e4c1768eb25c418c137a444cced4ba2e7b86c2c8d9725361a21ae54498246df2e7)))))))
(br 102
(br 82
(br 120
(k 5 8 0x464a19132112f10637c6dfe11b31bfd177d8a1a5ca1a2c909f27785cb48b890c5df725)
(k 7 10 0x651222cbfc42d1b9683bcd4164cb2d84a8492832bce123cd25948b71093ba86370f0929b432c266e0653bbcd17126cf8d88d8f996c044b65e8dc2479a5f217fbec4b6361644b65eff27a92c6e12e70837fa061ce59216a1216fb929291f622d420ea591b52eff97828c8b2cb9c515ce24d9ea119e26aa2a9a5973bee3719))
(br 91
(br 120
(k 7 9 0x2435514344e7e1ddd72508dcf6422d6320f713534eb96bfc87a265a98af92761d5458ea2e3163612f1311b489164b52f339792f07b8ba3aeb92c346296a0e2a6a2c913d945315124843288f5ac75d703)
(k 7 9 0x21a133538dbe481892cb50967c64849298991f44dfe45c9dd0c3aa672f868ff21b331ff138c88ec34f32325790d23e5a84d4e1e97119819f21f31b8488dc241274d81c65fe4fcf90511967f0386b9c4792e46d198188d91ecf8484b9c6023cc8db3c38c04499134bc65fe10647a65f2b5))
(br 103
(br 90
(k 5 6 0x9723a8f11d47a6439877478f97f8fb39c739b447542349de3693)
(k 7 12 0x11f251339f875496121226512f869fe7596a5c4366a4364a28689a5c933285189924e86978938dc35099b9091f44d5fe7b24c42e4a4d6366f8ca8448897c351b4d9094b8899dd1e2367726e9c859329068f2128c92d4d499cbe1a973a9354353219c8b9a48ba36f949bec40cf9424ca26c8c9f6849f2938d89789996bec948a12665f030de4d9254d48549c6e1ae7))
(br 73
(br 59
(k 7 11 0x3cc7891b86b9c739e24d442de2c544d3444e1e7d88ecdcfb7990d3ecf12d61640d0b1f71942487a16f12127da4a42e370d73cfc21e7dbcd0b90850e270b788e742e1a970b58ea2e2d44b61b2585bac1be1e45de250cc5435ce21a7531439e37357d96af9)
(k 7 11 0x1067dbac5a8f37dbe48690f45d1b1358dc35f2e721e84a1624b17075a1c2de2284a9becf37f8eb2174386a5c789f61e2894348ba1a8dbe5ce2870d1438b94385bc44662679bfd2e8b11b4795e2d4879217d9fc9296a3ee6a758a13ecb5a6c64ae11eb524af111b7fa2e859357cbecce47487ca480a428cbfc2be1e92c3492bc52e3e5251431d1427dc6443d2740e868dc35ce6d))
(br 88
(k 6 8 0x3fc75837cd5f2fb0f33f87fc64f64750d75a841bc45d16168b9457fbc426e3222e1a21a8dcd5f2e70f19290d496b242d3344cde21286c5ce79a8f11139ac6445a132f3cdfe97)
(k 7 9 0xf979a3c475425a9ce39c47ad5f31b10b7d92d25b0b06396cbd2e3ad0b1ed4212fa3cb48da5ac5495cf0d06f8684bc2ce7aa91d5a91727e75d1e4af10630c70d4b92d628f920c4cd133ce5a9721aa19a879c243cd2f212c296be56aff))))))
(br 88
(br 134
(br 120
(k 6 8 0x8bd1473a36116f92aa4ce8b3f978970f68b5b9d416f3b42d174bbd44bc7b25e6d9f891194752c63ee7e2acb78d9b5f325)
(br 140
(k 6 10 0x40c9da168b955156f55168e7f9339a8eb33d0ba6b043044692ecf99cbc7a8f5515359f935609454d59f1b)
(br 115
(k 6 9 0x4d89ac6d254999481926a1041c9df64bc7da132981a5c93832c9448cd636f921293a062649b23636cf)
(k 7 12 0x1830314384bac50d8267c6c5b9fe206b74bd1727e72c2cff4b851ccc51c6d9e0fa84d0dd6a128e3ad1b1ea3288b42a3ca1a5c775591b24a46b04eb8b8a9a5c1b4fa3ba856f0f14245df27588d608751943fcca4dd2745cdec122eeb478a121697a2ef908d8bb04ee0ca89c9490c2cff45c42a6a929331ff21aa8929424b72cbd2e13394a43432aa9acbc5084b07d99a6ccb25042cd4ee8bc6d9efb))))
(br 146
(br 120
(k 5 9 0xb7294136939f92e39d1752a270f15697a2efb1265592f5b897d8c3fc6e2ef9)
(br 85
(k 6 10 0x22c99244e5109679f25518267d0484889a5df621689a5c4250ba1a3d824259e08f25a4e49d26fb7c994679134b860a151e3049733df64fd27191f242c93c4c42c259ea1)
(k 7 10 0x43c84a26fb4644661e0fef984a8445ccf465f61f7194183dcfc45cfea4a943fb3c8b9cef950c6c4b8f933c22e6f6099f417d88313f3aa5e321ca970b2cf3e5428f21224cc126acf1212959f0b8c879a37091093959e60c2dce0ed79cfc859cec1878931ce97a5c36a42a52124787f8dbe41bd2e8b9cec12120fa9b8db3df665)))
(br 122
(k 7 10 0x1da44c50d2e6798303a0aac5584795749172a89169723655be63a17222d574317255bcc45d1b1b90c3c89a2e8d91345d1b2c8972de3a2953f14b1b90bc43c606206ff14745aad8212e8b156c1798774cc2ac83a6bb45093576ade3719)
(br 114
(k 6 9 0x286978587fa2f3d1e625e167fd55f7210ee428e250cf332893d55432843ad1e50a873755894d0d1f236a523e28636cf7386f1dca1a5e973adf709)
(k 7 12 0x23cff45c4bbec43d43a4842a3e330928a50e6a50e121bd47858a199e7593550c266e1567996e23cab2dc5c8ea9745c0c2ae5e79c263250c9f9165bbcc8b96f1b4d42deea1173f3ae6b190932acb7a18972dde7558781f2932dd2faa9945b9d5e31d14a143aac9d5624f554d61e21e978e8651828514b0f14afb909554d442d347f8ca3ec5e85145a3d0a9707d3ed7249c308b3217f8591f7218da9632ed)))))
(br 81
(br 85
(br 59
(k 6 10 0x10928f250aaf94986917d2e710d2154ba25a593154a42d0d2288892f86b143e5352a85552c9495b95f63146911417d2596a825d23296a9612891d6288e55c87b0def921297a8e88bacaa4954a85)
(k 7 12 0x3ed09294849f6c124aeba39fc6f212436362225985b3c224be20686a134916a84c748e17cfe425114343d91e4247cad4fe4b4df49222499d62365ac52c88d1c4428d28f5ec9c434a1848f95a872a5a8dbfd277db9c2c8fb4492517cc23d8de49428709227252cd7c2d509a191f1d34903109496870b0eb92c34c51fe93bec5a92d928852d4c584964e297))
(br 103
(k 7 12 0x469134cceb0d0ea8f0fe1eaff3e8ff3a8549bd1e2128d04f3fe1a752164050d8d9be6ea11fe3d48e46c8d91dca3fcb21be1a4790625f0d0ceff0de8f5084da34979d422685bd4b2ff12d1bcea8f4bc64338de26e8da343e8f92ca4ce62148d1527a91b445ca7d106a17f88590b969d48d23a4852d2031d46aa51eb50a1849f240c4251a3d8de4dc6e1ae7)
(br 94
(k 7 12 0x3e9134cceaff07579a168f037a3d82305060de8f10a3abfd2f19039a36939e623c8d7fb0445e527f92f869258dbe4de4bd0b23c429f2515354b5193abfd2efb22e7588b9fe85cb52e1338ba5f0d0ff42d2e45dd72d6289152bc44291a21697236f986886be4a57887cc3460c647dc6dfee7)
(br 82
(k 6 10 0x20c18489468eefb12d4686f3bbc43ecc61f4753949fc652d2c84652172a5a7d5c92512230cb5e29708cae5cae7)
(br 70
(br 75
(k 6 9 0x3fc48936076299334dc3429b15fe26c489372d7898c1ca7c9d71739e1a1ea9b07588cb5e24649ba674d1ea869249688f3d41f65f0d9f9d4868b596be5fe59)
(k 7 13 0x8ea1af91e2978609f2fb7f8f11f641bfe8e4bcf318a41bfe4e1ea629caff3cc629cac1216242c5395feeb9b8f51e2c53948698a72bac4850d62b048ea1a9692d7abe62e3950d3c472bfdce7f1fe798eb8b8f53943962eeb12d5abe5523d4e51feeb1eaf92ca3c7a8e73fdca3c4f63fdd618af10c597bfdf2a7))
(k 7 11 0x24e770def10fa16475478fb1eceb1f6f93ba8442cee0ee751a5f2b51273b91221b273fdf2e712d8b9ce25290a6e998fb1f65b0b25b1778896ad48505f2434385a268bb95720a6630927c8764cd132f965fe97))))))
(br 137
(br 46
(br 120
(k 7 9 0xb50ce4bcff4b88b116715b933267170de4b8979ecbe1ac50ce8b8930aba1a94ee42c96bfc55a1624e2f434b88ba83212b72d4a41be7e4bc756ef50f61d71722ef90f98b8eb3e68e7f498eb1d6529dc45a5d5615697cfceb0e297be56f25)
(br 125
(k 7 11 0xe509733d6a72cb416b113e6c33506094a4bbce12314499564bd9eb5888b52528ba35419087fb15f33d12f4b88d5390b2162265eab216930893aeb28d7294346cf9132679572f9ac34478f34b90b0a77c92ef34c8f342d4a25ca53ad0b22ef94988324c971222a4ca8f6786d2a697a5c85a42a525eeb33d5725)
(br 135
(k 7 10 0x51c7721a971da26b438e9294d61a28f3f212a3bae4a24aa525c76b05eaab2867ca5a768b53163a4a64a4d525868f915b47e5aab23a96c3456e3a7cc6deab7055ad65a12f3576825d6b498e8909db3f928a0c842d4a15b92f1d050a3e7f2514150ca15589747cb5eaf3)
(br 150
(br 85
(k 6 10 0x88ad447b9425e172514a47e4a0e2975ac2455c7b4b96e1dca08f6972de8624acf478b724acf5092516e104594ba9693d063ef52a6978a77a89908d88a5ea7729534ed2f42e4b0d)
(k 7 11 0x26a5b99f0d27ead8ff23d9ef50b7478b77587fa4c7a91785a3d9eb510b729433cdea12f9296b0924b0b19e5bbd51e272a1bd57208f47e7279bd5fe53cff1833b22292ddc8b8e59da3484849c45ca19e7f92d4c1fe4b0b19e54c7b9a825a3437a3e9972cbe1a97))
(k 6 9 0xb725c25d8b353b4a198b1d494225034588960bd4425d6237253d5f2212ab2e490bfd2e22e8f072c5d1ecf29c5c879c85fe4248b55a5c22c97849217a8837cade96b5)))))
(br 32
(br 75
(br 94
(k 5 7 0xab44488cbc3ce4aa09e245d2f3cc3abfe5b631257d9e214a499f4609d4889ee5b0b)
(br 114
(k 5 8 0x436b2889114e5214b5fe992162246dac8348f72d485fe4b622ab08b9f66d12f7f9f65aa5)
(k 7 11 0x78a242d5263a94b2d11e16e88a14a5558b778c942147d4987d3d897cb4932dceb0d0b77887fcfc67a08930fa3d8eaff2965af5125528d23a8f624c2e4a63da965a14b2d10d49bec4992f5bbc4ce6d1ea42c96cbe1a434f57f8f1494789fef552896bfc3da3b5b10d7fa3b034990f11238bc56e1e66f194298be6d21a2f9c5568b)))
(br 91
(k 7 8 0x24a4524a3fd8b213d492a3a11ecf909ea494ed242f524af9a5ad47692954c449f31b8e845aac2863b1b7a892d4e1b0f1422d52624a7a9b4759d51e4351d0de97957254486d21a92a3a890c544925314e2f906192a9516f1)
(br 83
(k 6 8 0xdefb3c4394ff7da6425e799bdf678a944c83946196af4928a596965121ec0f6a5968e6891f23d9c516ab)
(k 7 13 0x1430d16a7dbfc12985a2e6f15df61eb29508f522f2578a947d9e22d49296a1f325a3bc43e6160f17cc968efb3387c9d6fb8ba4c529d624c6d93aac4c8ab608b53ec789f6759f2933382d5f2933cc4297a4446f36aae4e3ac499d6b51d65e890be4eb49bec9ca5a5ebc62e8f1ea97897a3e2e28327558164ce9324e4752142497cb43ad2e2e8f5a84991f2524296c5df6cf))))
(br 122
(k 7 11 0x1e27b11eff0a0c8452cb51af30ce11f0f3b92d8ba4c50d425ab3c4491b1366f0f74b23a23cf646df30f508f11f28f5aadc78a1a3c64aa192d3c62e434a1ae59e4a50d092cfd699dbc56e23247e5b397f85ca332111d4d5730f11f2d79a5c4489728287be5163b5190d236d05820a79a8692368f1972876ade36294a089922d4a67adca7282a7a861b47128246966760da388d377a5a5e5aab)
(br 144
(br 85
(k 6 10 0x8f0fb304f924aa5af8a51ca8da39dc7c982395120b2890c28d52a9c478a5928a5a193f52de62772526b432969fbcece2d423a715aa2c3162252cb462a4ac11e63edfee5aba5c4791611d96b1512b7)
(k 7 11 0xa52e4f11ec8b8769f63962e8d478e52947b4e43951a3dc452eff16a4b94a2231d14aed0eda4b951af323278947338fb1e24361f473b87c9d6fb8b8b928692bc50d1f65c9e31713f88bfc7da5a729fe5cbcd2e9316a24df63fcb94347d97286d0d2ecf09947916434c53787cbc56a18aff24a8ea5af11259dc352eb7))
(br 56
(k 7 9 0x29a5c78be4394994bbfc29d1a4b47fb94994bbcc284ee2e52e7b0971fea18c9350eb0d133257db3c3b888bac9692d9aa2462a4a4be6a76b054e0f7350452fa2c929dac11da1a66b0926a2d5fe88cb52eab0f93796a1ed420f69124a628f67ca2d5621a78cfd090ff3e8f72d22d2eb7)
(k 6 10 0x1254452f3cc8892d798cf928ed4d44458b2d0ca2294ea3c955651d174be1b0911a3153514ea3c94ed55b048c9f61e667d2d03a99724652d55a1ae5))))))
(br 144
(br 39
(br 121
(k 7 12 0xaf3943fcc2a5534c11da1373f4b5eb0f13643c24c4da361337328ed2644b4e53e8eab7478235eb0f5c847aaa8fcb5fe9704ca3c46ae43e87d499320a66f4fd1aff4b9f2b508fa5e970ee8195550e13772f91f07787d0ce623c23e6e8fa5cb77faac4b8e5448772243fcd29722ef94987f2247fa5cf94c897182ed3951afb)
(br 129
(k 6 11 0x10d50d2e294eba3a4c2328b424c14bbfc3b6862d417d168db14a5a681dc97a187797c25d61dca725e1ee869760aac4351a425565a9f650d193ed2ecf2322831b4248b5588b5a84d94a8b46de2b7)
(k 7 11 0x11721a92c3c9285acdd0f3c6232b26e4f5258bbec7f9068792526ea4c5de233c77112b7558f91413291acf7dc6c5a90d7888dc345392e14aa714ab7958399dcb78dc255622e9da4c538a7af877a3aac498e69d81cd12ab2129775ade1e15e7ca4c3990d4465eab1065dd26cf7dd0c9e894a5cb58492f868f12d5fe12eff0ff4b884d7cff49b3df733)))
(br 120
(k 7 12 0x3acb521ac53d4928ff7aa642871792a942945291245d1cee43c7b40d2eab15e50c86a7a9fa868b4b88b46cee2bc6716a50d16972192508b1f52ec52828bbd4b52c892cb48b11e3fdf64199c929ea52c6cde9307aa3b43878f57f91d4be1a2831b29a52a2e06b7)
(br 90
(k 6 10 0x1e68f1567fa4c5b91e0da38bcc9ec0d562ac935c93747cf528222d1b3d7fa5c4c9174996e236f57fbe446d2b479338fa86257093fe6e2868f20e9611b3d11e49c95f6cf)
(br 125
(k 6 9 0x869948ba5e8592f868a29570b14a3ad572f92cb431a16799fe1730b106ff52875b94c52168bc952612e99225574121a5292f7288b9ff3d2167fc358a8d)
(k 7 10 0x45d0d10d99bfc514b9a1a1a19f0d92c2ca1a3e328b74793d47dfef314a1dd26294f95b886a169350c5bc0c9491e5cbcd2e21ac522e505e6f546c3c25c99328ed0e6528a51cd8a72c251a0f342e4a651ea8d87879bd486d3d0921a889e6978529dc79a869785c965a1eaf31437291b11275d0d8b090c58d9e6ff0a53acee3cd434bc2c12ec17ac0e82ab)))))
(br 121
(k 7 10 0x9ba3c3e51e46ad4528ed3f8f94787fcb4304f993c5d0953bec296365384c91a5714a653fb9c17c4b848a5948e5101b1a4f351f6ed479724b49ec25fe971ca92925a1925969098e9354752526a52cb602ab)
(br 129
(k 7 11 0x286e555c2455c04222975a8809bc8f1fc849dd573703ea86e58489ab16222d4c5143358e8b0abaa123450d3446932cf0a79a88b628892342fa648b72da61ae711b80855b953584a2224e8925c93aac9a8ca3ab3e1afb23a4fc5ba2c45b161af1)
(br 153
(k 6 9 0x122f1284738b55ba2c405090f6ff73822dff09435f6a710142cff26b0d9685bc34ff4583fdf74521a7fcb4b58490b202b93c48492d8fbfc7f925515e24d4ff96c34c697)
(br 161
(k 7 10 0x234559e24891a7b0b755a2c2d8b75a9f61127727e939b5568f0f139452cb61644492c2c88b943d87755c25d69716e2dccf5a8b7789f62dca70ef27559cc1ec8b5b8ab234ee39c93bed4e13f729e22c71196c2d2705ccb63e858f1888224eeab84bad2e63)
(k 6 9 0x85a3d9eb53c43b98267aac244315f28d3f842556a5234ee53911424a591175bed2e23c92a1a4b612ab0774687cadccf47ad48b8ee5bbc4234fe538cf47bece753)))))))))))
(br 98
(br 81
(br 95
(br 85
(k 6 8 0x10a3ed12468849f6892353f27085508869412ec242ebed12770504bb09449153e51a2247f9ec8d97d32c7)
(br 79
(k 6 11 0x3ead488a3425a289dc75489690eb2d4491b0d1223393544484a1b4754e4e73112272a6c2d113ebc41f28d21a84a2a89339153ed0b4b92b12efb8884499e3621a9121a891124550938a3582ff)
(k 7 14 0x10b45c8881761242a5e5eff24e17c2f9bc7b8592d0c64acf72f46dfec721a4251163825c362e07cc4cdec78587b19c358f6c714590896a631b4adcb1114e2127b4b87b33890a627ca2a485d66719a973194d1cb3123689c548dbe58f2f26e8b899d5c388fb3725c3ec5cc6c17fa348d8f10c73111b2cc548da8278be62e45c1f62ef1216ff4b90d3e493c5c5a9e30b3b892be48dbfc1f46f89c2d8e93)))
(br 120
(br 141
(k 5 7 0xfb7f8b54f99c858fb2d55677046a7ec627e9e17a8f1ea959fdff171120ba893096ab7)
(br 150
(k 6 8 0x12f4cd0d092a95f64e45b94b2575c5c4e62e7f87197c4c29626234558ff4fa24184894fa95f711029c5ec225ceb9c8a1a5e230b)
(k 7 12 0x348fa434cd44c5c3e9131322e2348985897b1e2616f132260fb254e6a7171130b7583e91b211f7291122233d46cbe061f492a2289a891312b88bfc495f214b2575c5c1ea8d9cc2c17a4fa5cfa257154348aa1a88cf51a29495a169f2dd132fb199c8990d8b85e96f3d2261dcbd858ab14e8d0debd17ab7b1c543d95624439a34de2456f0d9787ca2e97c364a79)))
(br 125
(br 79
(k 6 9 0x35a342661a4f51af91221fe7146b042461a5c853d3d848851d61b2f08d1f53d9094b96c45fe9715686888a3446c35fe89)
(k 7 13 0x2e4164bd84a1a6088d88bfc298ef0b0ee234eb8b88ba641f4a6435214451744a3460a9c449219788923622977f98c304f924484a228d9e8a521288a3512294eef31d67c85cc2c9691aff4b886be439c2cee93111a382e90d7fa264e05e9e4852365e6b10a469c4894b892a942ea847ca149685d2174786a24eeab))
(br 90
(k 7 11 0x97c6d1144d0316e46d3eff11a2145b879559dc9f9a93f0ff5b9e64227c23741217373ea4c29dfe8d2cc54558851114f9f5722262348522a9e9f4a72f25a9ec45fe97097c76022ae12494499de1625f157fbac7f82cbd51a1dd9a2dc959ea8d0b795b3696f9)
(br 85
(br 160
(k 7 10 0x12746c49de68e84f98e5ba663701099798b70bec78dbfc46d8e7c8c77ac4c05d2f9e4894b89691d92a258e2844494b253bc2c1dcb75e88926f1b13244d444291b4851d44adca12e89bc6c6393d93be463a851b09)
(k 7 11 0x4f49090b12eff8a8e588a3480a171d25e456168d9d70d0bd8091b868e546c3bbae172512f3c85a6223ca24a18e88ebac97c6e1a10a795e83cd1b44df463a851b090f38aa1a31e2625c2fb1e16111448be9f0e23483cc6d132fb1e9e04d4c94b1112b4c87752911295130b928435125529450a36132d))
(k 7 13 0x11b0d046c550d608468eb0d089228e31597bfc8b8a7a132f7fbac3d9265b87b0e32f08d0f645a7c45ff130e22e4f2294ee1324fbfc934483a94ac17ac2c8e80ff3ccfe4b1cd13091bd1a43475c742443ae2e89869156e2dc8a9174551a1ce3a2dd0b45d2f3fc8dbd61a630f32dd12c74c91d1d48592f8691b1132f7f87fa258e99202849096387a915fe3fc7b1132f86adc498f5378897fa365aa1))))))
(br 95
(br 96
(k 7 12 0x1ce7f94c832164cdfe9711786843666637fa9c8688b096758a7a198c45c4c9ea5a1561a834c88890b73a2c7c94786a22fb0a3d0cef0946aac42d0f3684251139a44892065a1cc4cd4e8521e938738d87f944990e691224a4a06676908936cb61a12c246224451543438c2497431027fccc8aa2286877849cd1a9f)
(br 76
(br 141
(k 5 9 0x8b20c7b1ce4098e9308324dce11713112930f67c8d23e4e723a96d7cff2fa0d8eab0e73d9f29f)
(k 7 11 0x8a9f3532267f13e1cea7298fb44cff0d1ce85b1c93a563adf61ce63d0c7b858a71f2c789aac3fcf6859260fb2d19c33a243fe5a859eea642cb531d0d1274490b49cf6aba1805596b1d123daae2711088d855663a1a31c9087b8abfc4553f0d9993731c85a2a9fac70d54c17e1a12f157fccc7f956eb31896a2aff0979687b2ad170d1fe55b1e272f))
(k 6 9 0x1ec22d421f6849cd1aab131454a61ff3126a7fc54e61f41f6e72fa25269f05346c72a375310224e36454e62261b434f88ea1a89558a1a7c868811cd3e9110945d5e2bc409171353a34f711)))
(br 102
(br 91
(k 7 11 0x1170ca84a1a0e253535ff331fe86c4c4b48dbe53250484d4cf9528a72947594f29b2b7ca64f21124b23a96ab6264a529a8929d4d2f0f11b4491b4c8449331514a53932f98789904ccf667157f8890794cc56061330386b9c21e7fccd034f8a74889aa5b7521f6120687d3444c954af101ddf2851fe80ac24ac777ca053e27aff11d47bac4ad060e72b47be53245d0f10f4087d20dff3312d7fc4d2eb5)
(br 121
(k 7 12 0x8f11ef90ff2991e3ecadb9d12af08b23499988652127739cf626a40c7512504b098f0f29ee72121fcde131554eea7b9d168d112998aa843b912204849294dcde771028aa12455fe89508409fe670da8f11ef95a931102890e6265031514543d15408898dbe5ce9f22e424ce4c9099b88d0fe998787ca127f0ca2ea4a777d8175168b881928c74cc55cea5)
(k 7 11 0x256a127c22c8f24d42528a10818a8817cad4508f95aa153f1b025a9785a06a69b90b6384fcb415512a18690d0a689bfc7fa1a1ce6ea109f25dfe3fd1eb51217f8a786bec819fe2861ae797824df2b5031a2542c71035096a284ff73a7e3699)))
(br 137
(br 91
(br 122
(k 6 8 0xc1117151433928290a3ab53243e935868a112e8b8ec3c90a528da72f114a509322ac974e49908955b049f2d)
(br 158
(k 6 11 0x12931c88bfd0d11624309494c14493224a2f6128912f86a644bcff446c690a965aab081a989326636264977fad411145a4a890bab55589153bc40dab524a8955892a24205feb54b932c9)
(k 7 14 0x7cc743252d4cc343c54a3fcc7435321534be2a8ea1b79071969e3114b881116a521a96a65560e278cb47cc743ac34ca16a7d2f43e8ab5ec947cc744c9430d20d3c456ba294ab3257a8e9113fe5b2b10d648f15292d4b896a1a450994961ac95091549450515848793264abd06f11497a228b789353e61f0d14f4961ea0c74435323cd2f8492f9288b4950988cb55689)))
(br 85
(br 99
(k 6 8 0x504458a7143414288b1f252a9d1a4952d1252ed0512f323a24e36475e622a8d1e68dc768225c388d22aa244492e52904529e65a99)
(br 75
(k 6 9 0x84cf51d2127fcb50d10212d121f68e9743cc353325132428e21029923a85208a523c990b54b532469c67a324f14b48d44c4497a8225efb86935204a596838a2d1ac1)
(k 7 11 0x97a64c13cc505094962a1eb41494da235828f1825052d8d92d8884c90486a265e11a6527a4465a8916af57987cc942864a444f53e56a6d24a84af51f2727a8ea1a2965a4f43e50299928992348b132a58882352d3287fa348b9e9eb151164f4f54b51aa521e84916f97988b1330d13252cb582a7)))
(br 83
(k 6 9 0x96a052527a52c4492a227884bc3488bc47889786b265e7b097969f63ed824344c91a528f13dcf4608593dcb622ff1f25062a3fca52d42b8f937c3cc9a787cbec52b267a29487a5a8d325eaf3)
(k 7 10 0xff1fe759f28f2223c4ff37926971092d52509392cacf5478811130d1927f8973ee1b2f1ff1b0ff25f0b96b1d324b51d0413fd3c4792d63a2463899234fef579a843fcf11177f9732d4b8ff46c85a1ec74c8236224f5f2fb31de61e6fb25a3d8298f61edeb2d7fa5d82a5))))
(br 144
(br 76
(br 134
(k 6 9 0xeb0eb9dc3c97bec4b865609d72d09f2dd12c91ce40c2e87b431ceb73c8278f2b79685b93f43113036497c5b8c939cfb9e9ea31c64add1273)
(k 7 11 0x1eb4328e4756e92c25110a1a4d2f0b11d5b93d60c0c12b5b98c9f84860b9ca1c5d2f7d82768d88cf60737126859561fe2e3047cc5d3e3e50327dce183093e473c0d6f1b1153d51a0bae5a68739f681c447d93b5354152dcf1b9e8810a7cbe666b0b79993e5aff095a06b787849bfd0325aa5738832369312d84a17432123cc0d56c7))
(br 91
(k 7 10 0x14ee729a86aac9988dd147f9e253498738ff649e3334f84443bc6d1684a4c84c0d568911d818811e5265387d4f89ebfd034bad41dc833c4739f6ba11236bc69a23741206e79e90f24b0903d44c465aa5)
(br 96
(k 7 10 0x739ff3310b46dce1ce7f9f47d9fe85cb52e3ec329333594546d063e4eee746a944b88125a8973839bec87cec7dbfc99b9d1a9f10927a3bbed1a1f684a365a2942bdf68d41896bec3ee9a86a144088a504ba8914e216794ba943b9474de1225c7721688abdf68da19550e7539f6792127da3606ab)
(k 7 11 0x9327c2165d24d12ab0771264266e8f5588d2d53e52c6c5581b51eab24c9f21681a9e9ea5d6a08b81c541f653a190981a5c45ce7a190955903539ed1a1167da4c81a7c2e91aab44845a344f4b22ad12c926a9294f4969af110ba1cb54b11))))
(br 151
(br 46
(br 85
(k 7 12 0x14416f1595c041ce121cdf611a4c9ce0275d4c8aa1a2dd41848a09e29731e16222977d8f121715297093acc62dc4554e8507da12c13ba345398e938a78aa64e743044c756e40488a9c4550ab514e358be997386b5745762ab506b2248f1dcc3099b8b57889ea1a9922217c8b86b05f703099224bd23a2367a5114e27e93a24c1294ee63d0e1226aac8a731dff4139e2a4740ee8b73c5602f3)
(br 83
(k 6 10 0x3cc479fea5adc508f3468f35292ec90266c6738a9fe3fe661f30110239c55e64a4b929e7fc44a793d7fc550d81b9c0c6ff43532435823e452c25e6fb)
(k 7 9 0x23c3fe6614e06b72068692e425031130d6482f9fc7fa5c27af3409168f5aa643048abcc3ede689264fe3cc638f98db9cc916ef1458b718c3c49929ccc8aa7b034ba943cd8e1f6f33b81f70d4498d2e1ec9bc0c64bcd1e4cc42513030de849ec95a068f1dd6ea1)))
(br 60
(br 121
(k 6 9 0x8aa3aa118e2132d32480b9c84becfea516a25b0140c408e715738f9425f624b0964a9c09952cb60214a8d10a2964abd8487717a3fe5aa708d80b9e2a494852663aab)
(br 129
(k 5 8 0x1568f0b5558b55088ad354a53adc1f4a773a1ac109eb9e2a39e3a0d74f4f4584bee73ee1a99)
(k 7 12 0x80a1a84cec0fa993f92e53bfc4c8ee4b917157095bbac55814f15b0aacc71570d4c915424eb5b855c349b8a75598e0be9729e1a992dcc74314a30414a5ec251245add56455093ed4e29c8d1f47dc35327308aa95820637f98e86a5c425157f839cb4fb86a9d323fc80b9c992847fa9c9e8be1fe80a12a529a5d6f33)))
(br 121
(k 7 12 0x1fc9f45c2346552c248a853c8aa6c554ae722a4551a14b0914e6387b1c499a58df15969358ea842969f2662ab52028e8992143b98e8923446a96120a731dff4114e4cb9c44899508a592cb62aab0928999ea9612c9)
(br 129
(k 6 8 0x88a9c5550d88a5c29c9ea1a9788bc484a222644f91ac186bec22497558b547884aad824451527a8ac3533370ab29c9ea962211b1560846c551d13db4c3532e7)
(k 7 11 0x2569f2dc3b96e4244cc0656ab27614e2252efb7f897759153ad1b16a649570903fb9e36fb39d4c141324b731e12ab39e5624f0d21ac10634ba7f117dd0c45c739f6a746c13d31b9e2aff1927d92d4bc35323ece76087fb9c7890d7fa5d6f33)))))
(br 158
(br 53
(br 121
(k 7 9 0x73adc3e48ac0dce7da9c84a22204f94548d91b11739275aa7c45d1b88846c5d378488da4f0925a8dc45f61277cc5496a068dc45cea50264ff96c451d9b87da242d56e9ba3cb3a345ba66361f31511d1fe9a9a51246c264eab)
(k 7 10 0x26557091092d5563fc64a7c9baac40e2a27e1ae74cc6c5a937559fe7d87da6e9f2ace78d85591b4fbc537132e781c447d846c2488bec93a6f1b2128d9f70355881c45cec1111143449326496b099589f21273a947390943556998d83998f094342247d3c62a8dbfe66b7))
(k 7 12 0xfb1354ecf917a8f55c24424ff558739eca54cc6c1f70d40d561338abe5cec12568b83e5572b16a3ad921f252cad57430a555c6e1219278ccc558c14cc6e1a09322667151264783e96a4cc55071b7f88aa1a1333b8eb9e06b70a58b85bd044cad62a13246e2ae781893a2ee77c854d4ac9052cde36264a52248d3e64eab84854d4a157277cc25f6f3))
(br 121
(k 7 10 0x22f2514d92852c6e5b0102dcab44c957a2ac891325ba965b0914aa68a59697a2bc8f24e7fa9d1a14b613288b9fce72dc93a1e7fa9e9e294ab44c548da2e4c61e2ac2b94e8d8a89394f1545c47c2e5af5)
(k 7 11 0x21a7b10b6390b2172d558e7216ab8694c2252b55a168f0a12ad1e45ce71568f21ac74cc6c8aa1a4353242cf921ef55290f42c23e168d90ba1c549aa8e4b94f0d55b04286eb8aa4a267157f91b047e9b61998bd95c54566568bc95f24b42148925b61a188f112ab92af61250d3311b4c86b24a834484eec29124a891d69929d4e1ab7)))))))))
(br 92
(br 121
(br 118
(k 7 11 0x11d08ec2d1313958a27154691d14b119baac44d2e4de220a7a1d2ca0c4e2ab525249dea4556212ec11354bc74388a725d832989c3c304a58ba1e304a58989bc6e22fb1350da3eb96620d647bd47d116b5272e54b88d20499a62494440f66d2063693d354a0ea8f20498a345291a511629389797898a34978999c9396289a4c4b94d4e502729f62b19)
(br 114
(k 6 10 0x1b4a087d7384b94b3d5356a1134d7dc8436c54294da20451c8accd46932165750a25d82a53ec641f52e2150b55a6e1564b9470344e3228c2d47d9e87d51c0dcf1d)
(br 122
(k 6 8 0x25c5091d4bac436877286974594eab232a6a7aa506d4792e1e53e1211750a974988552ad48c8b59e88ca2d6245449c762629ca0a2f1908b8a94a4fd2eb512e53a2e2bc56d273fa0c3e428d)
(k 7 11 0x97459b41243c96285306668d10a608c146860a23215752e7d24288879a68aaa628d0f27d4288d60c3c4785d26c51a27190e240849cfcfb3d4b84b8814792f44d1b610f2518469e489a2d4f4f23a44d2146a6c33890c7c4b9ac36a3d1a25f5d534fb190fa23d1a09723cda4591c47c6e3227c45a5c1b50246d1a8fa5cf62ab5))))
(br 96
(br 118
(k 7 9 0x2ac1f685afd3e751f40ef135588b0a73ca6c45937117d88592f819574be66792167da8c3da1697a23134ba944d90d9e84450d4dbee5e21e7f0d632a5c7712e4561667a6c52a2aab89855c4d0f4450d2268592986c557e8d)
(k 7 11 0x2172d0cf3fc8cc2d2e7d06b99903ae88cc2d034cd0f90a3485a065f889465f63ec465f609694e668186afcda0fb0b21627d0b3c87d4b92f09796c2e32fb21628d0b40e32e752823e830b40c2965a1b632fb090a5efb464bf42c3556e502fd1653aad0a06d4b516ab0ff44d0b96a5d4af5))
(br 81
(br 82
(k 6 12 0xf51ce5acf43d62e7d96a22a25e17332d43fd3e73a3285bee9a42cf52ea232d29a2175f8884fa16b523688bc62a39c4b8e742cbdca7d232206c20818cbed0ba684bbee22ed)
(br 90
(k 7 11 0x5f428fb1525a7a84bc0d0b1eb158e9da4048ba16e5226396071d454fb39075988eb478be3ac85c544bc74fb110eb3b8792051e42888cb4ed474854baac80a06889fe42c88a1699cb43a8a93e821d9d031b8a872a5a8e88abfd0ba692d396724b6227d4b88a9f48a8fb8b8409f62285cb5d69f)
(k 7 9 0xab10d8c90d42c935f8773ec10288a4e2abf3abb48b9da3fd0d5f875a7d177d8fb4750d7387dc6c45e171d21673a2e97c350a2fc7f912e71f65f88cc2d174b88ba5dcf390fb5f92e112e71f67fafe3639c7fafc8b9f681a16979ca7cfae5)))
(br 136
(k 7 11 0x3cc3c1e61e554979f5e27b12f52cf224d7e0bf8a9134b89367d563a42c3ad3e679cc9306d46a171312d97a4213e6d2367b15206909039e89733e271d47ad423485a06b597867ad626226974650f2fcf6ed)
(k 7 11 0x9f21a3ea4df63ed56e51623c8899d542558436331522af546bb43b53d27b1d5583ca7c44ceeab24e6227cab13e4995679157138a854a072f4847fa073d44d9eb507d509561572f44c67926bf5a82fe02405f74d72824c6f5fc2cff45c4cd622ac935fd35ea0935f956f51364987aa3d562265fa4d9eb58e867a847daac559ce3ee26588ab5fa4e1a85)))))
(br 80
(br 121
(br 102
(br 138
(k 6 10 0x23d4b1012ca6a212769c44da6454c4dc2eb29cc94536d29cc05032d03fa72819284c96a76a3ec20fb31103259489963c3c2071b0e24cb1e621b44beb294a064ae7)
(k 7 12 0x11744c52aab0f2c28ba3617740cb43bc6e161ec0ee7ba6a94328b11ecef3f87c94206aa9282d692132c798b9e061ec1273f3f9db251da3b52d2bd2e265121da654b5290ef1b3dd24194de2666b3187c742946596a3a10a779a83fd0a24cca9710a329ec7f85d32a969209799d4a651021fe1e1dd9246dce7b92c245a83b9754a214b58e89332463a944be7e5b47ba6a064b01))
(br 118
(br 137
(k 7 12 0x40c552507922d32a48a0aa33f252a0c564a2654922b25a788d9cb254241ad2f2d0b2408da72c56c2650e247529a4a6246c206a68dcfe4a4b5294c49fc9487c54a5b09dc928a4a4b2d4ba2a46e629b1294d50a4b496a5eb652d2726a72c6e622a73510b96a529ad2c0fa770ce6da986d5bd04204fb478ac6423cff969291332d5291b11ea0c947fcb67e06d42eb32d24e92d0454ca62af5)
(br 88
(k 6 9 0xaac9d3121e0ca9fd25319bc7449eaa98c5446df6156329b61e8a8fb72c943fd4a46e9a49d1b9888dcc449683274ccaecbe2b19)
(br 81
(k 5 7 0x8112e9b10b969f677055c2e5af510a3a89aa92ff3188d4bd0b10a7b25d0319)
(k 7 11 0x9785c948aa6226f0b92d3c1fe974f8528be9f25d0a29c93cb5173d94127c7fa5d6f190ff3d9254d5314c956f5099328994f9293fd4e4a53746cee425154d90912596c56c246d370de7b292a6a6ea525c93a36fb12e93a368aa5aff8c9353951522b554945a93133a2e2aae53e95d5354b193c88522a24ab0c554e4b994929dcbb2f))))
(br 122
(k 7 11 0x1531748b94e7b07f9fe5a990daab0992dc752d63a4dcb52e863a4c81a2e8d91b8eadcfa24c3d9f26f2628c8f6ff46a8c8796a1f2b58e88ca2d1a22b5d3eac49390f929358c8fa283394a51a4646395346d6e1766b0f8e89922e565326d16e49ad46388eade2a23ac7ad9f4a0a2e8d07b9295b5c4ab2e8ab4ca965b13)
(br 114
(k 6 9 0x125131495ce2167928d1396c544b5371e66a4bc85c95315196289c74468fa324a57d8ab25aa525b4b3c84098e7d0c7999123da354625a9cd6ca991b310fa46c562719)
(br 90
(k 7 9 0x3fa5f3f3e44d86d8cd3446c9cbfcfa24a9b1022c4db19a6c5444ca33f87ca065e44c4b8a752cbcca28d134d8b71fe1ad4b2f16f1328e332d0932de261266d58824ca35bc6d37a78b71cf1b4dd364de331d)
(k 7 10 0xc72ad250c745c6440a160929169e0ce4542e32c7ae9f44c49996355428ba8d25e42e2642c329361544d12e4535cbc22a17134c85a559584ca929150b2ecb41b47d2dd278c86d1f4929017388d1f46d8c9ac5d9784bd278cb1d634d))))))
(br 91
(br 118
(k 7 11 0x8a9cc22ab187c3486bfc465fe2944fe332f84cac107197f953869331cc39bfc8cc365e3fc42cd420e326d09ba1e7742c341b61ae5589350e598a32ff435471b23646c4c62b3743d6226cc909b8acde5f031252c88cbfcda4951b09ac6e32ff4348a26c852d48cb3c8792d456326d115879dce2067c6e6a929d4856492907d94cb496a2a2a46d9fc94a1a764767e11e499b4859ac6deb13)
(br 114
(k 7 10 0x4248b9178d9531ee670d2564ae864248691584c6ceb39886c643b90d8c9ce6643486a3b7323b2b81cbc49519157038e83dc5d1d39d2f1198b8774665e8586884a1b172668b92d8dbfc8d91b81c74868ee47656436332f3ea8c25f3740e3a2a2a4a646d132379332fa148db9e1ab1)
(br 90
(k 7 10 0x8dce49bc942072f8a90f1e31392d748da1e1f24ae5f2510336c662a40c52c6d7cc6deb4d115465fe2574d46d257c840be43d5f31746c8da32ff519198988dbe41f5370923e8dc048091328dff1997cb43e47cbd6363c47cc6c8dc0d6226e147378dc049ba370940e5e40d193d4812627ca1e3e5eb1b24a98a321266d7abc6271d)
(k 7 10 0x49431eba7d2369296350d33978979fe4589cb47f87d58853901424e75350c7fa033340e5f4d08ea1b1b1330342886c6ca0c0cfa46c4fd37818a9436367d51850e061535387a371d4343c64a12e5d13b929326d96a9421ec78ea1a5047fce52596887a5b1d233258d9f626f5))))
(br 81
(br 102
(br 146
(k 6 9 0x46cf105f9372f86833e1b2f42d8e9909731e1610a97738f64244dc359eb110d3e8ed2e8eb434aa930eb8b87b25c2a9db153ae16455ce4dd0917e7b39c19d7e4dc2d9e81)
(k 7 11 0x464eb8bbec4cd138a87b22a8d8cbfca2a2a16b1540c2c2161a08986c54856381bd1e711f4434ee8558863c551a0597fa1b150ff43612853d91347433d6a42c248ed548ec044b83da159f0d1372661a0ab330ce2aa64ed2d6ab1540cbc0c74ccd5121ce853d8591264ccd4811330d8a94b19c6f23286b9c8aa6a5a88d379644c8fa11b1937b1c4dce784a020cebf4dce786a059f1b))
(br 90
(k 7 10 0x1ea5f98c4bc2c7a92f969daff0bf26e3ae708ebc48f859ce7fac49288bbe50b968790f9929d42fd194962e818e9da24b493943b92e813ea4c3e842ceb2d2a51e0e23ac747d7883a8fb2d0bf464cf1b7f885c948a90b929f47c8bf466172d3b502cf)
(br 118
(k 6 9 0x86c542331586c2c4bbfc20485c34ff8c90b0ce4bbfc45616266270d5f9ec0fb1940a060fa3ac661acf13f45467cce1a7d93125c968ab72c5617251fe7aa327d88f4bc7aa32ff93a2e2acee4659f1b)
(br 114
(br 62
(k 7 10 0xe742c4051985a3a810a5c6616c719e738810ff0d8b83fc348ca0467b1e17250931bd8e24e2e1ec9cab2a0c55ce25a5fc5c86b9c85b1d9f1b0de1be3623444a644c9be1a42ccf6389cc649bc9480cb51d067c96b30d40cbc1fc7ac0e2a3d42658f2d8d9150894cc365eff)
(br 70
(k 7 8 0x2164cdff1506f85c6439e0685c7433ceb8cc5c33cce33d0b212ff63919474ff7384ca24358e633cdebf25af58bc6c318eb379091bce639ca722e809133ae12bf266859d6a3c64964250d06b4c8555fc55ff2f)
(k 6 8 0xff1330b27242e4a4cc748ba5e39c9bb3c44cbd3222a4ddd7171377593767c2c39d3767cbe4b0d1372ad1b848e781892a366f85873a168b9bc85a2e39caba3c94a7919408e70be6f33e8e7fcbe1a85)))
(k 6 9 0x10b46c6788d9bd571d22f0d0ee4b98e0934492d3dc6e2e7f8ff434c7679f440d13679370dec785889be5fe0ce63c2c3e4ce63bfc2fcf64481be8b2d7cc5e368d)))))
(br 141
(br 76
(br 122
(k 5 8 0xbf072aac9f9d8e52c4bf85cdc17e6d5593e1db2d7fc9c2947b768f13e5621b57f17)
(k 7 11 0xe72db2f44c17e7f92913126bf4be5a39c8997e6d12f2fe2e73be489a6a49b3e3ab529a968368f7595361a40453606224e70d97836c94ac9270d5891d4344365ac789b943da2a4dd9e4fca533c8a94a67d664a3ec7fa067d9b433c36c5df69bc3662ed0cf8490326b318e89b9cf038a8e706d49b3c39a7c7dbb64a06f448f68513742b3c1165a9b93173c561acd))
(br 71
(k 7 11 0x9f2266f45c234c908da09f7039788d0df373ed621fefb89b9423b039792644d9e126773d42e9271d58ad426f151b53e3d8fb09f98cde064541662ab5215620aba0c543ee624667e7124ec927ef5232cf89bb42351523246a25fe204769b47745cf64542d64e424b53b66f034f85d194551b4fb115494daed137534dab5498fb0daed2d49aa1a63c4c4263249d6a7dc0d9ecd)
(br 102
(k 7 12 0x39ceeb11da8d20698912135435cf31419bc22d8e212e708192c2ceea517e3b9ec3fd0940493d2d1943c869fee7318649db31136424eea53992726a76cdc8ea1ae781a7c1258089b84d2c86b9c4dbecc689876a3a9ad04fb39e06cf)
(k 7 14 0x16d09b98e3bc065e58d347d09f9c8a9928b12fc4d4f95897f25a6ad45291a0f25fc045fc269ae5028ac79da2d1746831e16b1156859febfa6bd426a7cac4bf4f9356790b17e2c4bfa4c25ca44c9aafc27cab1ed7ec97ac742fe9a26641cc49da1667d24588735fd34de1f42c4bf859bd177ac341f75340c7dc351926e435f6779790322e630be9f12f49cc6217378190677588ff2ac54d567714120b3e26ed))))
(br 146
(br 71
(k 7 12 0x464ab85b94b506d4f88ca7cc972858e171576cbc2e92676ac455810b7d9d65f0d47485a3242df66d728b09ea8cb3c42cf53688ea166d8ca4d6a2166d1567acfc2835785c543d64e728a0bd65acf76c4c3ad3e465061da649ec3253584b3e264249ba1a87a2eeb06d8c9db1322e76bed26cd)
(br 151
(k 7 9 0x2252b0c7669dabf0fb869e3331125f9f6455099587cc547dc5d09759375318e538859f6cd4487c9cb1519b09958fb10973d4d36730c92fcf655822a95e222a988f625c7b26d9ecd08ad665a7db961a1365f99ecd0c996b958f13)
(br 118
(k 6 8 0x1130a5558ab33e2633e2efb0732acda0cea525d154091572c2c4fa163d865588679949b8991327e98ccc44cf727266cf14b2975985c557f0d)
(k 7 11 0x18e2b30b86b94638f631d9f130f131d26bf08586784d4d0242d8e788e727c41b3c7b86b340da3ea4d6224d7e0f667c24a3a761cc938bc343c62efb02a8c639d4d024561b0b66842df672c34f121642d9ec71e21c526456175721a295e27b899fc8987da166d21a31cdb137292b42c96c4d4aab))))
(br 134
(k 7 10 0x1365f81ed7f3f206cfaa9d44c5f69ba144d90b44d7f151364ccfb2fcaa3ed370cf7da6f494c50a4dd2d25a9f5562acd03ec4d2e1d47d6784b91367d2439a272d3280da2ab24672d0e725cc6399ad12e5)
(k 7 10 0x9ba6cdb5d0e6318da2ed34329362249b3195589cb447a9a0c7530e7370e689bfe5a2fd373c63ab522624e31e2735848639e3038e817ec785a07558ab341ff2d4de12032c0e6f318abb4899038e87d4ac76996aa4554d1338a8898fcb602e5)))))))
(br 95
(br 96
(br 122
(k 6 9 0x21689bfdda751fe2ad0b2328dbfe9a1174fbfc4566292c2d1376848ac48d91b85aac43c9ad549ac66669f86a145890d67a160ce51a6445ac5fe7d)
(k 7 10 0x39a7cab7da1492897aaf157f9f44cd3e2acca5544d95745468631337fa5e9b132a722a46a8cfb0d1310894fc962e26c73a349f11aab8c92d1b47da34235467d7f88b9fe9f10244ca33d9f45593e851363b556136ff15f171274cc3392f2f7fbed124bc99bfd173ea361ae5))
(br 81
(br 90
(k 7 11 0x164817592eff1277592e9f11acf13e3accf40c941c51a1f28d24c46a7ccf8d8990b2164e538a35fe19acf3ec46d2f9687dc5d2f66965030109f24e3621444d332ca34236631b7fbd42a42ca4c2a62a9f33e3627d0b3ac46e12cf1d642d9f194092519c8a99f1b78813ea98dc544b622e511a25d154f84fa16eb33c96a128dc5503192168985f8dbd5fe7d)
(br 102
(k 7 10 0x1ff194050d08bc5603390818589f86c947d8e79f9f24650149492a2f0d8a9431f59f1b22a0faf131e621f642cfb96a040f67d22616c73c64a14785cb4f126a4d517b889a9d5e31b04093e550aa759689a9d5e207b63cb4679599fd54f13ecbe1a99)
(k 7 11 0x11342e7f0d21b1521acf0ea3fc4b4688b9114bd1712f53bfcb28d808868677fa9c92bed1212d6792f4451b0d12f4466286bfcfae50769fe7b4290b11b3dbfc7fa7cfa45ced1397f899bfcb27b3e51af5)))
(br 76
(k 7 13 0xff10b4dc3db1cfb250793264a18c456ab139790b25c99a1e6d1ed3f454cf4bccb0d07f9317898c98c6d120ea8a8fb71053954f131853c54fb2f8687dbc4638978af8bbede289236639e27d1063f87898e5e42c7f28653cbcfb0d92b348d845ccf45bede219e75bed023ec4c64a97cdc9691597bfc4186d49c6e02b521644d5644de2262ff2761f4499b617371ff2708d25a7d3d85aa0c937cc5e36f5)
(k 7 10 0xb12020df490df4d86aa40ff3ea7c63a4d6227c8d3fc0fb318e83ebfe9ac954bd486b347a8f54d9353fc4326a4c5fe734f88a9f493a2ef549ad47fa1a0e5869128d10d729f48091b44e1a19f0d76a155212e8d2869f23b011f56b11))))
(br 83
(br 102
(k 7 12 0x1157f9e2890fa0ab2d3c4c944c34809ce2671507d98c4522a7d1d68a9651b197f8ff1fe1c48abfd1a39c7b42af4639e23c61a9997a8c2d53e1ce3d9d6850c93d93e895e94a31c2261ef102abc427caac944c35332521e435ce43ce73e478bad224c8ff1d68f08ec05d6851f56a2327fc054a3fd0d0929e61b0f10d22a296334d7fb9c7f84753f99c961ac90aa4c52552bc512b7)
(br 81
(br 94
(k 7 12 0x1f63d9ce8122a8d1ce851f65a9ce0f7191fe3fe66e74288143488a5e22b33a6bfd1b0104652597becf139cb540901464fb21a4cdfe7cb9d0a1e28cbfc8cbcce704b7fbac7b22af9469c444e327888cc34f11e27b8b83c5199c9a48c91588a34609338a91531cbdfe1feb53ec25d0210aa6a5d8e7fc65e618319207293c442c344ce2a8cbfdce1fee72d56e11718ef34bc64fb2d486b9e4a7d)
(k 6 9 0x869fee7729ea991ce85073a25ca7aa343d5e625e8b9c425de719408f57891112e75c6425f1599c047c9e6f57f87d1fe852056eb5))
(br 137
(br 121
(k 7 11 0x8ec3c295da72bec235cac90975e8813e56a25cb54a4c752c9487892c3c92c2487c548aa623ec970f2ab3264b2d5e8bd24aab222c93edca891ca6085591a40a5d6a1f63065e3dcb4ed2348a86f9791a4a4ff3d9f54a4253922238cb4969cb310afcb4e231c9cbfcfb1512f1ed02c15ec643059243cc91925588fa2cf72d528b72aca55a8b53249caa4af91e54cb51af5)
(br 91
(k 6 9 0x2ac21ac1649f464892b244361e8560bb4448ff3e9192adda1e3257aa94408c93e90a3251e07986c3c8c919848733c8529e65aab24ac944af43aca58c88abfcfa3e5eab5)
(k 7 10 0x72a5d923d5e2991ca7a8f511ae56496a25cf95ea3c7aa327885e94b1914af11da4957a72896af4264de4bb961ac9979ec3ee1a232bd17a72bec5290d729eac960896af45a992e502251ac972c3622ff0851e472a5a3ca257a25ea54c875ad4bd0855ec342948ca1498b957a89888a18fb929eaa0bb4195577aa94232929951e5290d4650a1a52f44af582ab)))
(br 144
(k 7 11 0xf3454448649f70d60b9478982f50f51f70d10d7dbb58285222394f579a347998215673cf49e8af46bcc464fb79b95121fe78cbd111fec10e77fadc324fb1db197f83dc650f63bccfa40d250ff8c956276c787bcdeaa50ab4787fa06f514a7d5b8ab1fe4b94b191275587925ca57fbd5e6b5)
(br 151
(br 121
(k 7 11 0x11507db96128e852aaca9b9c73cc62a890bd2d62a4b47d8fb96a94b507d5a8c752b2613251322e865165562347d175ce01963e5d96a9496be4195023c8fa234e3155a88514a7f9147112d92b244252d928ab2d62a5d5ec04608ed32460a2a810c1408f361202c73fd7a11a40d4cff25d6a214609943ee9a9498e455fe7d1554c5792c9f63fcfa3fc8a1fe7da247f98e7da69e54b19)
(br 129
(k 6 10 0x95bfc7fb9dcb11474136ff73c547388ab9cfb23b315e8ff3edca8905bc756a11155a947d9f5ca2dd7b0111a3e92e1f582264bd739e2305f70d)
(k 7 11 0x55c24454e5559cf01156738815a9e26300faa52f5ce0b73cd4d6b018a8a594a7cad42654ac9849cc112bd294e5608991095e9cac13984961286c9e86fb0e7848e5455fe7d8bd2d4739f6295925ac264a304c70735ebee323ecc91157f9f6e50ff5297a648813e47f902a55aade02182fb3247d889648c95baf61b33)))
(br 158
(br 60
(k 7 12 0xb51f6bd2642568ba067b5e8eb5a8449ed4b11045492ccce6895e8a6c0c95a06ab22a405093fe6645606e75287f89b3fe06a511eeb5aadc7396e09f86a257a1f4f552b047291a1f47f95e39c72bece6895e88faac224f64f9115351b1911a4cea67cbec1968a55b9c80b243e63e64bd54a1f44591e7326c8ca2e8f87fc5c8ac7ebe39c8d99a956af3)
(k 7 10 0xb50ab52a6422a8d5e96a39c466067b52c44558bd295cec1040af4a514a75ad6562f43fdcea5202b599adc648f54681c62a8d5e87d11752d03155a8c1073c56663262e93c04738e72648a1ff2d4cd927d11796bd54af3))
(k 7 11 0x75ad47daf43b54a990469ec3da247d5288123d6a50c44a3c869ed7b1105297b099287d3b4b51febd8c844af61ab70e588a2a92827df6bd8c8ff7a85ea7c398fa267190e6895ed4e1ac10898890f8a91529444455c3cfb5ea264a2ace72d60224a4695d534fa195daa507d52ad43ee662248d38af6321da46a5b1716a72c5492a629ac3deaf3)))))))
(br 122
(br 121
(k 6 10 0xeea514a11eb146c3c58896a95150f258d1cce1fea59b836a3c51a143fd1b8a8b1529f56eb5236182b789b243fcfa1fe7d02bc85fe8d5a8949ff13648534c2ff528ed1197fa356297)
(k 7 11 0x3c52e8d09746bfccf11595a1e07cad68e8f23264b3e261e443d1eb116aa385c9414658bfd0b378ee2c49f049a3d62295470b9b828d1aa514ac963c6c8782261bc6399cb42b9f5fea54b91364b042d60611b5ad4cd6063c952e78a94264c13e90ac911d789fe3e636b589889a5cf111b428fab5518b51828d8c18787fa3b1b5a9f562b7))
(br 134
(br 102
(k 7 10 0x33c7db9c3e97a6f212818f1112c999adc27e6731cb778898a2b03738679d592991f6648cf39d46244649ce8b0eb091f56e3ece7428e720c5b99e41bc48a9e433ceac94cc6c5b829853a9ade1e42df62dca999e9904cc2e5aa373867ac4991518e8cab77889f07d4b95344adc9933d9325)
(k 7 12 0x10f8a91ab10339e50a3288d0f22c4fab787b044c8915b982c90cf4c867b244c8eae7548216659286d1948d8db9d6225c0ce96a64b1858b17fbec85b2444d9e1f6671469785844df66714689a5dfe8d60b944cd6e30425cc999ade5e1f68f153879e225a89304910ea9764ade264943e8ff46b05623ec97a5c42431bec7d4bbfc1f52e78adc22b090ea7cbee5e3ee362172d92b9d46bd))
(br 128
(br 102
(k 6 9 0x16a64a7ccf31c2d6064ec5ac6d268f040c954a67a8c648294ef1b7d87da052e2d42064aa59bbcc4bcf38f8452f4a58ca1e1132524a856483e6364be4a8ea148ea5e7c9e4236bd979f56ab7)
(br 81
(k 6 10 0x1113eb9c3e91a738811ce7d235ca2dc4bbec4265ee742af4929258591142cfa42c4d216bd23442e4a7d8c9f622b370998acbc7da172573a94294e64789779846a5dfe14b2f3fdce2147f9f56eb5)
(k 7 9 0x7996ebd26e4c96ea51ce12e52cdde65bad44c96e12e73a146492e73bcc326a632666b75e8819e73739c0e67da9a66b75acbc0fa85264978fab75291b3cc479f72f13e798633ce5f3711d23e5e7723a4c86579b9c4ce5a1f63a4c47d9eadd6a79)))
(br 140
(br 62
(br 96
(k 5 7 0x12eff09797a047fc8412f15799157f8a344d2f5baf4234577986725c2052ea38596ee5)
(br 91
(k 6 10 0xcd1dab110a3cd1b73915394da3251240c96a13134baf41e4e53b50a1fe819e71521eeda68a5b94ed8890992a944b8f31cb039b84f8ae58a96363cd1b243132263aca527cf251cb5feb5)
(k 7 10 0x4bd130c739d4a454ed3353f1b103668ff27c75a4d6a495628f1e2638b12222064aa53784bad444c3ac2d2f4baf5fe1258586f8d92ebd088b96362370b92a95ce11ba6a2292a959ea3073c547fa5d7a3fc3266e4b5fe975a81bd46e708151a5c46dca494498a84f9ce379cc49a699d4af3)))
(br 50
(k 6 10 0x2d4bd7f99e0dab5498cf0eb5a9629392a3c4556212eb15e8b125d6a5852552bcc5a97a7699a25ab50a596931324838dbb5fe2f4cd0f25e8798e99ab581adc4688d729132c57ac1)
(k 7 11 0xf34ed0b28efb46b0423d62ed16e0dea34683aa3d62cd037c54c192842cc5da10b310cec17daf411e8d27cda14647c2cff0cef38a88f27cff7588f11af30f346bfd2e19a5ea146d1fe9a8ff3388f96c5489a06789fe97103479feeb5bad42358211573bcc639cea32dd4a2dc5b91b73bcc7f9333ce127dcbc4256f135e8498de24e4a8f0c739d4aa324a818a6a4abd84add9a89)))
(br 146
(br 62
(br 125
(k 6 10 0x4bd0b3cc2654a60d1c5e912528c129616224a53ad3e6713e24ceb33d1e2c442a95e621637a9546609dc102a57999e97028d7aa533e12e7)
(k 7 10 0x2d489b24e70cd1e4b52245b9cea50cd5e94a9779c3c25ebd5b9e627c66adcf38789746c529d7375a8a6bcca512f5bbac66b3cc16488933ca50814b91b52bcdcf0917a3042c8c263a8d4a0c7529e4b13361e2c479b34668975e94aa373875982e53b4a53359228c8a8b10eea352c6c4de2a758c94ba3d6b0b))
(k 7 11 0x1f6b11f644d92ed16e498f14c962cd0969bc657d885c54f9738eb30592bd02b9ce9927cb73686d0dab10f336a7c36adc4791185af62a4b88f27c87addd6b51923c496b9d4a3ccc921279b9c73bec43cc95bc4d7a2dcf311b73c2414659739930b21673bed9a89))
(br 152
(br 62
(k 7 10 0x11b444898e72dd46b533428d0a46c8dc44b75ac747fa1621592214889378da95f6ed111859e62dcf3878997890346cf310b7fa37113348d9e6bd7390b4bc9cbfc8588573c6c9ba3640d130e31b17b397fadc1268f2dcf251c456b151137f89bc0c89bfe72146e719273bfcfb8d8c9236e7226fb7985a9cea31925ac4e22e5)
(k 6 8 0x51b9cc72dc738b7899f6bd060bfdf6e511d8190b1e273c0cfb9791d455e631cb739c788e77ca2a993ee36cd))
(k 6 9 0x2127dcd43ccd673c541e640cf346d32e78ab342370944440d6e7991f1ad3315738236e784bcd117da943ec3ed094cb9e363ec84b9de6e5)))))))))))))
(br 95
(br 117
(br 81
(br 133
(br 146
(k 6 10 0x6f33c6695a9f2f44b53751d326295a1f4855ec3425496a3aa113e7d5a9234dca3a032d668792964066eb54b57a810a3885255ee836284f9dcf75e8429dc9bbdd5aab)
(k 7 13 0x50d47789028b2023fe32b5056bc541668f15042b55709628aa9379c919668ee07d308eb554bbfcb904bd9e02815acb4509164c97a1568b4255a4c54911b9bbc48ca02815a88d8999caad8b1d102283473fc53d3eb95e81f5e21f5ff3108d27dfe4e5031925ab95a848bfcf1106ab62c5450d2ea3a6e25b4727ea1c1d1641c51d07989159ba544566e96b15330d))
(br 127
(br 83
(k 5 8 0x4a43363212ae588cac2348b256728682bd1aa0ce62b23222436a217a5ac465a3158327)
(br 103
(k 6 9 0x2b426f0d257113e915a08ad84b945048b8ca1a4d5270fab78db3420327202b78da224f4a9a3731237018a8459d48123632b5)
(k 7 10 0x21a27e2a435f6848236333941c8c8fb80c6d9a2e50d2145c9422e53e7d1414260e8d1f684af5ca2147d06942af44b90983a348088aa1b0131a658a6b0a1cbe2a132c14de1a27af116a5689f1cb2f5ed545e96b2d8880c560bee4f0d0aaa65631e2629554cd0e5f151ca1f56a23478a7c4a89578cbd7b113385562a90a535d08d8ad04869298ac260f47)))
(br 103
(k 7 10 0x50c951111a50c05090e25088b27cfa4243888d9bc04e624af90fb0911b01409e2b52121fc851ce3655ab42051b8988124e9b96f1b80b3429d21a383c52a56c96a60a75692b111475692b251ca56cb62626acd49d372de364951511a8ea9e470d)
(br 91
(br 98
(k 6 12 0x264854240a2a37412cc760e2448da160214f2b3951d11242d1d2f849cc7b8f73961221602ab09183bc448dca29e3a0911d64b2308b0eb254490a90c4e8f0d)
(k 7 11 0x1430d084a863a51d1b1172386a144760e4be128688dc1d0d549074358241d727d12255507428aaa4455a36852060210b0911348d0aa7869010e542a9d72109979032522ab9069a3c34fabd078c960e4dc812831b808919ac89a46a706989a0f4786b3442847602852127c9ee7d8d81ae3a1ae4a809c48da6e27e327d25a4649bc963aa1409e2b5))
(br 85
(k 7 10 0x34a3b011ca4255b1318a5e878c95115690d44dcafba39dc08725202fb5e886d1cfb568ad3ed0d25f0114d86a034762c9c44c3dc8e4a3ec256467dc957a46c91c442864b1323646646fb72891c6c2833928f258ec4c92c258af7)
(br 79
(k 7 10 0x4c8e24949986c9c88bdc0d6b588c1c80a128886117d2e938a92e478902405115cad49a8712e622bd35cbc8891544509212f795880a4b151025c9e311222244f14b479928993ecad60c364e4c52547492a132921aa09e2673de0f47)
(k 7 13 0x125408b988af4808993ed094b856c460e7f079133510ff2d3952e3ec9993856c448abe50113f4b48d5694d80a3b0d538e52f44457a731255ea05ee43438c04928334c5469255e9fe0286cdc8088099d7a3ed025c84757b110f95ec961b472022f5025c84ac452586a9c40931465017298a23b115ebdcdf23)))))))
(br 86
(br 57
(br 137
(k 7 12 0xae973dca71924bcbc25afb788a73eca3c964687097286a726653c9c53d1e1acf10da386784894c8ba3c364a49c86a23477d897d1e1223b474252524a88a6afb7b8a3a235723a57c84a43479aa464351d494e588d0d4eab25a8e8f94266a928f10ea971e291aa848c6cfa46cf162855c95424b509121a3c948ecce1ab7)
(br 170
(br 145
(k 6 10 0x1827b9ca7fc648e9f292c3c2acb7538ab929f71111a156438f6a73ee222ac871ee4a087a3c942ac87a3beca7a188b29d6f0d)
(k 7 12 0x9f92a3b070a1d1e4e83c3415747a1c242ac55cee12c927614514f0d9da7c4951da3a4eab33c788f17dcbe8621c4d50a9f10eb520f250ab27c48a1e8796beea71111d839254753b8792586892d35351562ae8e53c761241c29e5b0f3dea64650943666b701c56a7dcb4958978e35da1b96224b632286a724efb86823657438490918290c3666ff))
(br 49
(k 7 9 0x3ec943fd3e4391143d6eb521e95825e5b1197bec22d078e925868b549478bee2216f0f4dd0d3fe13430fa33c875a91649c4bdbd477dc8c4b99e2132f4383dc36464250764872a4b0742491c356e424a1c35ff33)
(br 38
(k 7 11 0x29c9aa3b33424b50e54951621d6aa10b580a0e2dc87849232844396e9192b143d93e24b2f25f1926a43c6ea628b1991bec3fe8a44541729111ff194266a1cb214451d09f72c24559e325a1884b945bc9542424c90919288b8eadc90bfd8a4f4466467fb943d90e465564fcd4888539eeab91c95f781)
(k 7 12 0x119436a6a1cd416a7dd4d3e678fb12a08b3964a514291b4355c447d87ba131d1f7354f99e424fb55b248c91b3167a46d114666a445217287dc9d3386bfc3ea1a44427c6972c250d14e45a131d25f25a192146497c951d2768ec3666b7)))))
(br 65
(br 134
(br 137
(k 5 8 0x29c53a1c24b234454e22e8eab26a5568e4d48524697a192d88b3c51eaa0cf4799a5b0b)
(k 7 12 0x4449aa22ab2230b2428cbfc8493248c55cdc99c64ee245092650e0ab2a9842a982429a43b982459954e2ad0b10b4ce428cbfc6f6b26a85a4a42c90bfe0e3c45733d0ba1825c9932a5b259183c473474d52312183bfe66631332864b4c193a0f474f94728f275593350d9e28699d1c9d94b96c46162672146499c9dfe29c1954f110cf21cab29887338f7252ba15e9e10b479286553d0e4755))
(k 6 9 0x3c4ff1092455623a96c2de2445ff551f229cb588a136109f8d8aaa5b0b7884645ac4509aacb484a22e57f9f42031b9191d0ae43c6cf18584c9fc851ee44d4e8b5584cc6dfec5))
(br 85
(br 137
(k 7 10 0x3ed257b96e43a4447535495ee538a7216a394d0e3951d28e9ac3450c94ee851ee4c94e3dca7928a7889114d5278d94749e5e7f15f7b8c55b886c85254768e1eefb3150d3093514e1434743c947bc7485c350a5050d3141dc711b485a3c95e28b)
(k 7 11 0x8525e7f11d12b2524a7b488a723a42d478689592a1c469dd0a51c4951d3c61ea710f0b4588890d4450b9286984a148b31d0c25492d2d2716e938fb1f7257b9ed2210e7b94c3b90efb0691ee7b21a9d0a264a710d2c8da31becfe23a929c4770ee474c538d745396e217257b9845387b7b8a394d0e31a151723))
(br 69
(k 7 11 0xb7236ff0973d90f0b21a2dde225b117f890a4a96c34b923a96bc6166320284a0e3c50e3253e1e25d1e2c9858b93c50d5b9014b4555cb212ab0d7fccc1950e232f75b87b2dd72217197f82353f539ec3fd2e630a93367e28a852488da86cd32a1c214969d465a29338cade1b230b93c65e25af128f0d8584fe16194a9a3c348ea5a889254765ef14387d314b923a62bc4a3c356f13)
(br 137
(k 6 11 0x62942b7125438972a51125b255385392f3514e4b52f116792525e1633d3329d6f0d2663f92d4b91d12f4bcb6164cca75bbc4728a72de1ab9)
(br 49
(k 6 10 0x4b61a9910b29886c44c92dde325072a232f4bbec5c8973ec4b96f2586c8c4b897b790d6784cabc84a5e174310742de225c93cd52312eb78692142490c35ff33)
(k 7 12 0xff0a92149786b3cf71254bc2c5c89527e1a4bd0b2e99211d86a14869e2915b90142472895aac850d7f90d10d6789797a165d324b705792f559092786bfca73303f99a429950e9384d7b96e3e42bce526c05197f9721277d932872dc6095ea707f1f4fb2650e5b8af1fccd11a4c9844aaa4218ce8553cfe1b23)))))))
(br 91
(br 98
(k 7 11 0x13339a04378f905d43c756a091999bcf6a125a454858e99a1de1a990164e58ea144550d1e3252292d10a60a4b0d34842a7292d4e3a913990d24678ad42063a3c50d34a4516a72261ca6f1138ea9d4221426a4563b132591d64a2d32ab)
(br 102
(k 7 11 0x4747fa0f1512f5151544cc43c61e2649123a78a247d83c942c88aa4a733e897a3a9b1fe7d5ac642a4409fe8b1029b998a929c98a6e461364bad45396a29ca992c8c2144756a4768a59b3a62244a9aaccce7011254d89fa8a855393308e94e4a9b0ba4287322e4aa74887d29caac94aaa2d5222d330d)
(br 94
(k 7 11 0x48d1386a141ee46ab222929cc3e8e650c1ce4a8955a442e50d9987124a7d0a786892a9ce23ea14e69f10912f92a127d0fab539a5c4251244cfa094cbe4a7d07d92c352222b0110132c95091152031d436664362623af70f68699e46a70654be4a869f50a0e22cc047ca367f9f56a9b)
(br 114
(br 57
(k 7 10 0x1334264a7d0ff26cfa4cc9f29c29c9f99a461ac1086a6c86a7e66428fab920226e999961a324faa90818c8792052d808494ae8ea6c7fa5c9f3ead4424da424fa10b33247258682d4a7a9c1c99c343594e99c263aa1)
(k 7 9 0x1f4b503ea850a4892e1fe7d43441e2a86ae51743021a1542285221f45ca9c80a1aa9458508fb094048abfc608b93050b0d4dccc5c8ff3ea1a2ad2221ab12d52e4347fa1a7d21aab508b110ab92847fad48d9fe7d0b145822b04fa214a192c353723))
(k 7 10 0x50a1c928f18ea14319238d9fe7d1e23fcf18c88122b2d4748ec8e0212e8abfcfa8b08ea6c9725a8ea662064a9f388792052d0f24088138c76020b23aa3a7ca6c970ff38a7cfa1f54d101979f32525e3fd3e25c87205f32d1551e4d621c8621c8153c754273)))))
(br 96
(br 114
(k 7 10 0x46aac55c3d0720eff24625e9f8392312f54ce69f097a24da46aadf71912a468a73ec441337fa355e24646a6c9d8fb22e461ec8b7fa556226650d62ff2262324a9ee4ecf53885085a3a44a39477da344ed2715789a872942a9d5651ca5a5aff234850c641947286a739a553f0d)
(k 7 12 0x1ccaf2aab110b4385749e428c32312349e8e48eaa6558a0c15d4e0f6a743c3c7f8f61ff3350cc6419473ec0f3471077fd56661e555a1a9ce69f07f90e9b1fe9f8c87fa229f5c83ea1c990812127338a7e4ab50910ff8489186a355e0912870f86a1cff53846c248591b0d02168f0d4b53228f0d46c3d56c5))
(br 76
(br 98
(k 6 9 0x3fc91a3b0d24643a1a8b03c879474f723869fea7085c6cff41ad447592155091358ebdd1b418c91071b0c689cbcfe247472024b5068e88ecd4858dbdd16ab)
(k 7 11 0x41c4ce0e8b1560f72591c3c14e7b91829cfe2248e370127c2160e4054744c9da4685a220af0b83d5552830837f85565f2d1238dc75421fe8d1fe136ff9789b20e372d26e48c838dc76021231024ac2c4ab3d0737083858834ac6c4f99ef192ad42d4f19882d63678c75155085661643d378ea84206164ac6c8784ad432f83bc64a246a7067c4d238ea849f46c554a1859217fc1e1acd))
(br 131
(br 61
(k 7 10 0xbd33464a227d1117297a66a9c5e8a70e64099333668b920c2554e7321292a322061b3372cec50909a187f89840af44fb3440b943c59a72b26672f28246440c550d99844d42cd314aa93346d92bd92c2c84a32aa899abca76284550d50ccca190d45666a766943127a9886c9e86a7242318a7284f2425210c5284f315a08b121aa1aaccdcaff)
(br 66
(k 7 11 0x17a4456a9b18c728e5509cc4cc64c957a4456a284b11bc2ea8e40a2287458b10deb541c2c53839ad4b12aa62a3446d0b18d0141af62a2445e93342562838688722c86886a1d42539cc23541549628310d5098dcaff0e5649fe3fd161f47f8e564ccc66a2cc646c5e99af117a4659a1f5caff1270bd2c6ab337f90fa3c350615321aff50b9492a662a7473fd4ecd088c951d9d91b23a2064a79a9ad4e69f)
(k 7 10 0x12e4dad4394c61cb092d4e6a117a668cd45a4a29aa3aab150de89a6c7892e835ac2c458e62350615f3314e835e8a129d8a08b46a9d9a284c91534daf4a2931ae901284c5a6853c5511486aa8d11641ac5caff0830a75097273728f13fc4968e54e222ab4d54ce57f9478e9cd6a9f)))
(br 136
(br 66
(k 7 10 0x12746e02ab27c1927d495012468da4f0d54b940ce8724a9fa691a494651f4a2a37018ead40c64950143ad5363947ba6c875488706723b3f3de467b5391b1f6788f712ab524a7d0f2a739d4c418b51f4f70f2a739d0d3e1e4e53dd0908651cae13f257bbeca988327d1d396863962621b1d91a9d56bd)
(k 6 10 0x2470113f80aa44a95621aa721a3ec9552e5152394f727c85a46af2167baae4a157258487715e54a1c9724af77d93b25a21b1da2a2a25ca9156a2a264a4ac8d4ebd))
(br 85
(k 6 10 0x33d0b0952e480a4a84a869a22684a863a4eca4c8e1ae51f684a1a4754214d72bed1a21c4691357e3af745b142830142cf79290d26ec5848573ddf6bd)
(k 7 12 0x3944585741c34868fa4a90d1ef0b3fd0633c869ca870cf72bdd16a90cfab8e50de48d9f1d7b92307d1ca86bee46899ec42592534fb436467f9cd0ea1091bdcf61caf7678a0b9448dcaa110f406467fad50e9b0c922c7f9927bab9ee3fd27192f7418ff0ff425254057a3fd016693586d5c67c9c6499a5ebdce69f)))))))))
(br 125
(br 81
(br 106
(br 133
(k 6 8 0x58cee26d2e26dce25c50912910f6ada5cb44bcff4b93924b0173ccc928ad51e5a18b2d9c93111256cb5e2f7)
(br 166
(k 7 11 0x98be42def7918777fc04a3a5e29327738634ac969821bc9f0ad4498263b1c9cc18f6499cf1b7f92791c6448cff998771cae78d8468f242af4999632a8993c982ff2a21fe91cccce151499fe892aab64f0d)
(br 177
(k 7 10 0x464a3aac19b358cb9c8c893c3582525474d51346df2ff043304de21ac10def919931102394ad9aa5cc124e9ca5af931c5c232679993213d80d85253195621a4f6367b9cc4067a2649186a5b27122cd37856cd53124e8dbe4b4aab01267193489ec4d1727a8bc0425c9556a7a66c667323)
(k 7 10 0x44473c647b88cbfdcf1b133a3a7272c4c8690d998e52b6361025ec45ef23098cb62e4b51b7c8f727b1b18a56cb62252c8b9cf1b0f63fd2f3386878a272507566899a5c7f8e68956c643dd7a46d5b110ad3963628f233fe670dbc91449dfe7391b3fc7c95a86c9d3e266e71ef17266ff318a1bdc93b9c49d4e43666ff3d893a2689226f9266266898988993b9c939ce4bbfd265b))))
(br 85
(k 7 10 0x24f4724eed0952153e0f9929c47ca55221ee4964e9524a8580af473848e22ed7b89fa36e71258587391bdeea26a92a36e70737687392bdebe224f978ab45690d25f114fe8e3e50912d38c044491aa3a7c4687b428849dd12ad9390b2271107b80c8deec51132273fa3913135899fe39c6dce273230852be7391c6c9aa8e1a53991c4deee5)
(br 79
(br 147
(k 7 9 0x8d8f192a56304937fad48c87cbfe1215af98d91b92af48d9e25349ebe4c17fb149289cae632ed042a4abd988ad1124c91ac57c8c526a769ce3e68ebd15a1558affa683fd12ad1fea3a54244952248d7fb15830d)
(k 7 10 0xff85b9c3fcd68b8813fe169708ca1b312123963286b068e4250d21aed1db0b21a18b4d30642ff4b91949472b05cf330938b8266e52f4f6731caff73c6c8ca22222ed58e160ed988e53b582731da92d8e2ef7))
(br 73
(br 114
(k 6 8 0x119435130e68692e4e51b44def23094abdee8dc5c9ca364bbfc2bc73928ff22691ae6724d44849eff29a919ce36e7)
(br 86
(k 7 11 0x2e48dbfc46e4f0d2367b9cc39e36254597b89c9c4a1c864e3dd2742c53bfc49e1ae7a68b99f9ec938ff213273187789849e8f0d21a9aae67e2369fa4f0d73a245ca1a858f78b8b5425fe971fe49e1a45c92b9e3645c57a5b2746de2f9)
(k 7 9 0x4d6227caf41ce22789f2c51271f31b8b8bd3b5ee2f493c349f9ef11a3885cb47cb14988c57ca32cd085bdd72ed9c9d492885c35255e846c44f143478c2d8a9118a42d9a5c899a46cd445fe1f273c9d11868f70f3173fe3701)))
(br 94
(br 61
(k 7 12 0x14d9999c5c9e252cd61daad40666971335691b2e603272124b50944d27569272e60244dcaa714e99a3621aad4064e28b194451b7bc8c15e93a9cf795a023dd1b72c5c2e55a43525808812e51b72b9c445e24b57240480c95030b)
(k 7 11 0x1472670139458e3655d2746dfef904890b1ba08409733f0912b61a80c9e5e469274951b7cc8c40972999ee93878d1cf71724095a978592724f232ae889ca56a5c9395af97f98c72a0286a4a23292ab4e58d83a8a74ac3448c9456c6df2e7))
(br 76
(k 6 8 0xcd2032318a66c5c66b9c45d0b66bc442e024f59a3e4752441ec9796c058a76bfc97a16918ff39d1249df2315223fc2fa4e7fb16030d)
(br 127
(k 7 11 0x2020f6af1822aa7b28a63a6ccd5b0d272435822bcc156bb48489ca55f246c4a94795d3632554f953602cd1097c9825548b94f2b11b4b69a4ac04f64ad09182abcb53331b1412f2f868e78d90d46e624ce462b499c844bc3582e5)
(k 7 10 0x750f673a54c522e305cee50638b8cd182e5738f91cb1918b1191d14669da465ca81111629ca314e51be46334c53962e272cd09b29a733da46e573c6c549333164e4cd2e1cb1326d4e24e9129c5386295ead939ee4611b5691b729162e45c978590129a2a646e507b57ab5cf0d))))))))
(br 73
(br 141
(k 7 11 0x15ebd0e757b146498a43d015a8325124aabd9a9929a13f4d628255625cd35ca16a73246f75e99a1628713158c5ce786a141cce21fd0e395013fe4e2631114d91c05ee0a18cce433ce69f21ae573b54a0a7a10d3fc8e4e1fd0e57891a1d279f86d0fe39be47c9e3170af9199ef71fe919f327948ff3e4cf8982c82cd34da495f3272e493a26851192473d7fa268b0f616512424da7cabdcead)
(br 106
(k 7 15 0xad96c2c3a92242d1321d5a42ca3c4de28b03dc344fd133dc654e2af1973901053b3aaf0d027cb12b4e29fced4f3d856b3eaf194bccc7c87b0f67324672a5e3212e39a1c4b8f61fe97a1897b596e1b2726214256ca61617a569c45a92325d5b0b88bdc458da15679277134487926a732268b7c8b51ee6d25a93be45dcad858ad9da5ca61cc3c92d14256c652e1ca971cc8b53911405ef3b12e7bc2cf70f)
(br 86
(br 161
(br 61
(k 7 10 0x45c215e2f721a5c9e27f90f12578bdc84a1a8bc9cb6212ff99a5c1c4b912e93c34f15e90d36857242b921288bfc42e5af11ce194f1a8c34b2af1ee8ba1a25d175c917789337fa2c486ae87911425ee48e4e21a8bc9c908592562284bde521162c8aea70b2314e538a5e2673)
(k 6 11 0x1f327122458e6435f30f0739199ef724e44abc33dee5783c4ee6d3e51607162a4a650aee524eff1cab910a4a52162a5a92bc4484ee36865214e534c352e53))
(br 61
(k 7 12 0x3dc49e531704eeab2976c3c4fde2254ff769cb1909fbc65a1172172c4c277293c5ee4b4a9cd61e214739fc4ede262a5c18a3aca42ccb5234b9ceaf21a78a2e7f110f79193b43c9dcfd3313f32abc2727191a1e999ce5215e89cfc57ccc9dc9e1a27e939ef3b45de325)
(k 6 12 0x368b6f72bc679f35715e40519078ac47715ce79fc94da1fc78a1eaba2c3c64aaf7c844d0af7678ed39472ae445d13628c596bc446513abbfcab93b22e7e4d61f112664fd3355e1a1f33b78c952e53)))
(k 7 10 0x43caf2ac43d9af11334592e334955794745e1f0d12e15392af4c53b61e24abd3b5ee12ec527a969dab54c887bb43990127dee4049f4b8399e2a724a91bdc32a5d5ebd12b45ce70914b9e33f57b14f711))))
(br 85
(br 57
(br 106
(k 6 7 0x247190c1a3c344392393867cd448c45cf1b29a9ea2615b1315d38c8e22f71f21123da9c88bde764453122298d0e8f0f)
(br 86
(k 7 9 0x15348ca9a464d2472919f57135449f23e6764968f0f084d0d1344862d6497cd4ff7c90d07f9a87f729b45565e4350ac59186d14746b15832726a496768d846b04cf899194449ac6ea62448d1258c8c5496227b2028cc6e46f7)
(k 6 10 0xed1237baf411b237bb1476891af4ed7b880d3449ce73de9ae504fd6cf79a87bc8e4abd0e5a69019199f0d8da1442846a322148d86c9c8cbdc2148d939ce7bc6dca10d46b94868e749cf746a7d8ac1)))
(br 137
(k 7 10 0x3944e43dcd50aad3541eea688a6b1b0f755d5a3049aa46d54bdcab1848b543567a869413e64a215279aab4978ad9ab96367f1aa18b0d182ed64878a1ca38f6a75694787872b9e36222ed3944e4da449233dab4568ad78b55ee8b)
(k 6 10 0x88856a1e168d90b263478789918ac157d0c314ad4387b5395e0fead0fe858d886cbc4be1ad50a1729aa62c6caf939254647698a26dab1113617a8508572a4a215ab01b186aa5b0193c6def23)))
(br 77
(br 106
(k 6 9 0x3952f19e8591121672a5e4689cfc43891c643fe5f0d53891903190f70d1358ca47014bccc8584697a3dc8e22f710e445237b8cf1ca9cc8c3d99e919cdcf1b)
(k 7 10 0x21c9f33c4c5caff0cfa98c933e26e71ca869ee435cf2310f2a5da246af1e21960287a5cf75e90d21e8d9eebd21e7bbb50b111238d9233c64a1cf1b226f1668ff7690f15e87a5487b351113345cbc438c973c6e1a990ce4b84f9933343d4e3fc7f97239a7d6a12f332268593ef743dda2670f46c7bc8c90a362af3386bfdcac1))
(br 106
(br 145
(k 6 9 0x25ce721a888f6a71ce2b456b9c9729e3225c3da9e1b33080a72a12b62e1caa12b5cf1b0629ed5a4ee02f7)
(k 7 12 0x10f46c0e656bde2e3fe368791b26b0f7c867c6d0f86821e1ea71ee62a7c42d2f1fe43bc52ead88d0c8590f46e0213e73a1625e5e811ce4f90e4ed9f4713e2b5ce19c36a7d9f358c867cd429d9e33d0f473fe1b330f143562394879ca7b21e72a249ca1ef9508ff39c871173fdca7b5384b6173f21e8dbe55b13))
(br 86
(br 145
(k 5 10 0x1431ed330f6f71ee73c6c7b81ccf6f79488d2c5727f83d935291ca8d2c5173dc8cb9e3739)
(br 137
(k 6 9 0x4b9827cbfc9f9ee4bc2c4f636e710b4b90d4951b7ca1c6490e45ce61f2e78d90b3244f86886d649fc4497b25e226b0d21e4be66ed5c91b10d60ccdfe7b)
(k 7 11 0x13b45d1b25e3c62e7fa8e27dee3b4f1435293fe161f2871ee9f087a5d17ad94b2770f539ee7b3990b43c85cfcc74310e39c9f4490b0c6ff4b8848f11ce3286cbc96a1a435daa6c2ce7121ad8aac850da6bfcf62e50d1cca3a7c4bc2ce724286bfd8333)))
(br 96
(k 6 9 0xc909f8c888a7d7213f1b92ad45794e4353ec504b9ece75787b5396246c2e63229e1b334fb9418c5c9627b33d2e2c47290a7b53886ccd3eed)
(k 7 10 0x3fce727c8921acf2661cea12a4e6395fe39e267b0c9404e54354254c8c648894348795eb9768ed5a89f044d0286a354e7b62c4473a26918e748d8a66901334ed7f89f33c4a94292b35e242c8db3c5898c8599e8d86397ccc1ed2f99864c5ce78dc8c3250f4a96250c4e1a99))))))))
(br 85
(br 141
(br 132
(br 98
(k 6 9 0xe72f4d497b949392639c74215264be262268549d473f10f86a3a16e7349d5af910a4c90d4687328c86a355ac126a2f4898e72f959418095f4bc42d05ca282214799ad7e3b15)
(k 7 10 0x4f52a21492a557a27f371414590ab749ce756d0c235465351d428851351b67e678737cc9467a8a56e6a1cd43a6b955aa11460d6678de5ba850a22aa3093449358aa157a1ca4c8b139d0a934a9130f941a261f28344dce7f23a739f2930e642b3d5b0d))
(br 146
(br 134
(k 7 12 0x325232ceab9ce2b4859b9cc30473a14e61cf1d51857947372de466b10e305130de739d8852b4c72b2a8cde46264ad395ce7f0f273878ced1d23ae7988e711d7395387a144a91d56bc67e0ca404f2859191d2b4254e7017c880c8e2a93132508c94a8a1455ca24e89a14899cd5acf15f297013258e24651c04c99b9cf0b)
(br 98
(k 6 10 0xb73dc4f89527d7a8e88b56be44fe762f436ab5f228451a5451916991e44a932c70953d8da5697a8ea164701040a466498516579016393b1ef4f2468742856c8d470b)
(k 7 10 0x11d21e80b945885793759e466d4cb54b19ca28d23474c985848a8c64a1602bd1825453f30523878d516e63946bd2b5f22544892ad522a245f291992bd2b617430a98e88972843c9f404da996a8c94a91d0f24764664c2c2dd124a89196f413250b015ecc43693148e3a1b52a1ef1d7289a9cb1d6a86d2033f33c879ef2344c1bce68587b8fe6d1ce8b89be55aa1)))
(br 76
(br 98
(k 6 8 0x1f28aa2c968ff4fa8c3dd1613f272dd474b24e7b8f9454ffa0cd47ca2a24e1e4351d4b602405271f33945506c71354842069e938f7899ee3a27689c3c9f40442d064fd3e1a85)
(k 7 10 0x4050f18ec921aad1fe91a9620c91588a14c449c352a1ee8b1fd5a43498c74419934d428932460db2380942f7b5bd44754227c96c3c36c766228698c3d137a86f14136a4c4dd673692731e6250c8e0224ecf1bc8aa4c9b8ad9398f2318ea595193dae1ad5))
(br 160
(k 6 10 0x3544a885255aa5ecc480880c75aa3955aa11724aa8623a85508235722e5124acc47ca024063aa16a87f9f2b70f973a855a1264695af910a5bc048e9cf0b16f918f989bdd8a8b)
(k 7 13 0x1528d1232470f27cc920e9a16e4324d238ea146087b8f5a18c92366250d347ac750ae512691885bd686224951728d9888aa352d1135acba4552691c7542d52461ea7ca4c7ac2e8621cf750ab46790b48c8aa4d0e6396f0d08aa4d0e24d8e112935b87cc4deec5)))))
(br 137
(br 81
(k 7 13 0x4243dd16d50f74591184b1446845a84996a97a12644b1c44bdd8b1d11a234996a8ed19e3568f0d4a885a557a109abadc17e6244a2a60a12c70def762a0c235ea0dea16a8f725492c357a911253b509ab92514309739153045092a449272522b09638d54e45091d62c9498942ed7bb9450a1a50d0d112a1ab860c9486bb4a392f67c264e435250929fe964352593c25ce3e50907792a8445b15eead)
(br 69
(br 123
(k 6 9 0x222ed3945bd394fcf67c8f539472c9542ad091ab4f61f2ad928e51caad23a8988b1448d5d56a625091d23a3f2dd12474e511ac53691d394314a139ab450a44f6d5)
(k 7 11 0x51daa59324aa94286ab46a886a1485a8ef156a1c629826a8c50f70d56a9c648916a95514f0d5688932453ab58ab70ad10dbcb54c1a38c11151b5aa60d1d0e089a3b543b50da3b054e43486ab48697256b5424d12c55bc3c324222832fb153208d86b9451ce7419ca3951ac560846b044f5124a9eb430953691b3109112ce58ea84419435ae1ec5072b0642968a1d1e1e0b7478ac35aac7))
(br 99
(k 7 11 0x628f75e94e8906d6482f9e47f1f28362a64475427c83c9ca951caa10831ce8622495869429192872a848d244f91ca1cc9139542895386d25b150db1d0daf910f2aa5a3e4f30d4cb54434a772836a4421f0d44839c3522a708328f0f86a65aa2344856341a658ac1)
(br 123
(k 7 11 0x33c4957a2f4ed4a9ec1ecf95eadc1eccf42922ad07b3e54e92b545691ac11256087691ac17284492a46a9d250fe8ea65ab3115a3b4e512239ab64a2b472cb456c941dc6f428fe224e60de733dc75aaa11124184c6229296cf629d09494e626472888a4b3b48d5a7b3f89923582c5)
(k 7 10 0xe542c34c52467c886a9d9ead24a53b546789153b04568e56aa222446aa22e518a868ed50ab4f6354bd212e5078c961a628f92650950ab65e7f12a51c7f7698a2247b10e3da4476a4a48cf9539cc24650c94f67f568731fc51cfe99129728729cd2225a729ecfea76a83bd1c2529ac34ed42a9c14f0d3d9fd820f285247250a92862aed4256f0f)))))
(br 145
(br 123
(br 136
(k 6 11 0x576aa5908caaa858eaf456b940e225536308e73d4c54ed50214d71d5e8bd255ab2527a8c8a92f64a11aad256aa98bb48e852e773db588b214732be4ac5)
(k 7 11 0xbd3147288d2b5eb392ba18a52542a8a1527b5b545e95a2764da14ad354c515a1cdab518ec9423ac53d672474ad22daa14739768a33b44ab5457b146a97a912b64b0b0f6398ed608732f4e513145bd4458e6c55b856e767a8a15566b0112d476820e67b2debb316a8609aa354d62658a530992855e1dae54d9ec58ce64dade4b0f))
(br 135
(k 7 14 0x11687182c713214e8b568f52b446b1454e4b0d6087731ca76a94c3051121aed07322ecf25439011ca265ab314358e0ad2f50e4310ac715a88a2c569aa73539ec768c1272ad458d5264730d52b451306aa354c1444f22b50e8ba38c12664e5382be1a22d8a99053a148d8688d62b049898a928428e63cd1e1ad563d0c282551e50a1536310d48942e592854972e5172d52b4569ca2e5ab0d15a44b1516b7)
(br 147
(k 7 10 0xff15a255ab0108ea157a62886d452d1fd5a1013e65e7f12dae9cdaa3541ce1aad31582a7079629aa122f512d97c062a88856cbc4048362901245aac71aaaf0d58090648a8e1a990a31622c48da1b061a2b4578f6e515a3290a72c7622ed)
(br 99
(k 7 10 0xed23a80b14769ca3b48589586c957a42c72a7f1505f23aaf85ce486a172562a8c769ca1ed0d42d7a1ca96c9442a9c9fa5a9962c4485a1a10a3b51b0d72886a0c2361ae562b044749125a50c961651d631332d454a5ac68aa451d22a28430cfd1592b961a224a118a4c93f0baa350c5602d5)
(k 6 9 0x1da6298218b0b4055a8720245456a161aa70c52b61ab71012b4e504ab160286d1cee222d5314bd4342f4c580a1b3f5ba8c112c52f537518954c81da8d86b94c56084c8ef474ddaaaf)))))
(br 81
(k 7 9 0x928629649c90aad9f9dc5697a8a8af13f45d3daa2f4ad92b9c47682316128084a93292b54bd48b1c8ea4a3b6560f18eb548ec447aa3a76ce44a98a19f55568ad2f52325a79253c4265aa5e98a76ce55ef7)
(k 7 11 0x10f18222daa92bdc6a88560b1c136ed1da62a658e15eed7b8f7419ed2f0910ed90a72969e2ad438429dc3c982849da871aa56ac630449b543b64296a4aad43a2e1e26462b0425491928934cb555e2f454bb4c50c97698a9911a7a98ac112688922122934c89922a9192b558f43)))))
(br 81
(br 133
(br 99
(br 94
(k 7 11 0x24e63152030d0c58e94727e938a848c34489313a823662ff33c544c5199c931465ab1d999f42458a21491388308f2931ed2a454630814d9ec46626933ec94123253e9254a81ed231512548a5d8b0909c9ed2a2ab1507d8acc44a9154b4fb25434eaed)
(br 106
(k 7 11 0x1154b626890fa4a9ec455424351562a341eaff318671ac3e982634087f9f52626c9ca5680bfcf612345522c525444e2aa110d489394ab04df330ea44c7c92e8aa054224c7b4a87d1f29318a4a8fa7b48c949687d3162a4e5153344498b2d928ff25b152461a1e4f12842726f2fb14898e81bcff99c360299)
(br 70
(k 6 9 0x11543582ed1098a899c551d12aed98915272958cb348e86f9c9399985f1eced54bd4888f5061a0c5672444f51132c92faec550d48857c56562648b29a44e727d27e889315255b58d139c9be3ac5)
(k 7 11 0x3fc4fe73132e480a1a9504ace4eaed24a155424052acd12219a95244de2150d2827897444922cd459132549ca4a913eb148aa02067929f49512596aaa75768254789f4eb311228ec34224ce48c959a0f35d45480d342462acd2030d03dd754943522809113acb425889899471ec9099a8a92d4fe726f2fc758a99))))
(br 106
(br 123
(k 7 10 0x5ad545095b2d1634b856d552d0898f4faa19cc945a8b59685697a9751e4b112aa2aaad948ad92892ce49796bd42f47a9680f6467b5085096b4916b3116b3719e284f7554285a9025ea6d2f1d0fa22e22cbaa13165a264893d498a863a2868ba9e999ed5a3157af1)
(br 115
(k 7 12 0x1431526215f159287d286724550d495221132d56a034b21a0ee2c97b3105e9f6631d2b56a4353121a98abe2e23a9b92c6c56a2a1193e91d4e54315a782263a48c35014c81f59f1d11d3ec55015acfc102671194759e60a2a6f106358ba1ad02378de9e1eccf304465253e94315899010fb157f8404b27b30435c555f33)
(k 7 11 0x4548ab048acfcde15e2667d4d98c9f84dc549cb06666f9b99c44c6f9f88a9bd1b9b9dc3c8c69c84aa0cad9083a95b2515ab59689333c90a3a9915a508fa4dad67e33c5f0f640a6c80a428abfe669729612e7b33e661ee36a39154cc10d4890d8a8dec71b3788dd3c224f930486b3c6e12d2f6325b130c12c8593dabd0317)))
(br 92
(br 94
(k 6 11 0x10a3ac344e4ea4fc5412ead12e9f9984ccc60be59498f6858ea5a2727527c3a8974fd3c41d27418a9f43dd1b4288586a5a10b1d15b0da283ca4e2b1708cce52a45cf741cea45ca0c1c3ca7e2aed)
(k 7 10 0x40422e3a4ce1a4352af514d8aa5a0fb07243150fa978ead420f15095838957bce4eaed04bad49091617d132ca163a0f18ea5a597a84ace5da4fd333fe1aad017cc199c352a1ff0d12e1c516f55692d20e4bccc4a91d466c6f77691511640b043ea5d6a9f))
(br 64
(br 134
(k 6 9 0x25e7d284c108d284c199a2aed025e969f60a543e9422e8a14291d22e25e893acb5321f457a5444cb4a192b342ca0241cb1c562e2564a7689729a9529b15494fabd)
(br 122
(k 6 10 0x4b5f227d2e2352d3c4f67d0fa4b60225c4690a7b8ea844fd139c897a4a9cc549ba2f2d7c8ff4b925115a6ce49ccb59eb50ed9c87d8c89c9f65ac1)
(k 7 13 0x139534fb1912e25e022270725d431d07fa5cfa25d4225e032d23a4a857a272d4754253c44e97531cf1b3ec9412eb525a2264dccc8dd3d098a9f6322d52d808712869520e2c71b424678a8934b9f64abd08499e2a8e88dc7425d6b2d808711f4950fb2d06b3891b3ead48ea02a192b341e52d12d3e92b55928358ff3eaf63210792a2a7547542ed)))
(br 120
(br 94
(k 6 10 0x10d454a385f44c62a447921a6149c5ca59ee26299a370d4292a62888cb497d8c506631b8a9f4319153e92ab5)
(k 7 12 0x10a3e8eaf512acd1118ead4316662733346e9e1f2839bc2727d6284c69a9c9f56a12e7d2255a4bb188d9eab523696b14314f996ab48c98acd7fa7c4352a2559a20f3346d8a1eaf7117a1c6c7a85f428fa4360f3356898bd5151431d5aa4c4c59a25e4c6368513e95869314b498a5b0d475ea99))
(br 36
(br 134
(k 7 10 0x284a923a99142ed099a7eed549828d07d4f94213e1132f3acb4a14cb344f88acdd4b284224973acb5321bc8e93e891158ba0d1ac525e9693725c90a530799ab4568f21ed17468a88ed9f8f33306e4dc6d0a494aaa32a4aa33324b2d1634fc54fabd)
(br 127
(k 7 10 0x18267841a67554bad43e4aac05195a88cad68acd0e78d8574fab50fabd8c9431522a455313b92e2631583bb4109aa8c19ba7e2a1dc5aa1299a5e5ac5046964a10ba9f4a146aa6724b48da36021298392e8d0ee4ba4d5af5)
(k 7 12 0x26454a347c9ea968a48b2858e833cfb1d54846aa4591eb1d0fa9f8aad41cea927e2a8e8b527e3292846aa602cd054c74f5468494fa4b4f850d0a66d0526ad25a53c8babd1a22a5926e774992d4fb142164a8095a4644dc94fa1ec8524d8abd)))
(k 7 10 0x95c8473cb44049f9890d90896c345ea1b15738bd07527e2ac11da5acb426e9f62aaa4852956c252f4b2628a8c118b153388ace427e2ac19b88a87560a7c84ab47a983394b91573850a622b652f517a2a43ea7dea304cd2458b1524690a52334a126490ab6ab0d83ccc3d60e455cf1b)))))))
(br 141
(br 103
(br 134
(k 6 9 0x205354cb34398f6950855083da859b1d1421159ba65aa45c4ccdd2b01091a562a16e566468bc554241cb729eb1c5c39b9d52e522e7391a45ce74983a92c6f24c58cfe37b9eae25b2744c89b9cf6ad)
(br 86
(k 5 6 0xb5494e51f2d507d498933987bb54a0bfcf743126354f6354dea1)
(br 102
(k 6 10 0x21325464929073c5254ad0c455099ea4a247073fc958c9f48b873a564f9f4892469583cc419e324552583a128ea849f8852049a1c4a9256621c46b24c839ec248956a9bca2a5a83a054301)
(k 7 11 0xfaf95047cc543e8ceff24a9ea5b2b12a45473c94fa9f27a96c04494e222a399e259226a93e8a93c5431d11a3fd2a41cff24a7314183c54fa1168911a9511d4960e4f5fe7d548ff52c27cfa4a9cc3e92aa95a8ff1ff2d22a1bd17808854561245d077fa34899ee84c7542e50b223a80a65124c52a0670595aade32ff0b53c64af93e89887d92be44e4e59883eade32ff132a68598ec0542d5))))
(br 73
(br 115
(k 7 9 0x4346a88a9f56a2247ca1a9566a7c5c94222a7c9f56a66ce421289434a1669073e4b90b2a15ac743e87d7fa1a1413ec55420fa509ff395ab943da4639442a261221489c94e58393514378c95f249442c261aad)
(br 145
(k 6 9 0x669319e863b35278ec044299a93c349398e394595bcfc9a8e63e62a4552d2348ac36021cd271f21de025bc563a4545a9ee73729e4929ea3e492c1d5a16e63bfdcb29)
(k 7 11 0x252a0c54fa5ac9c94c1c84a1a8990d888bd0f59c9ca7d94884ca4788e6790fa17d6b138e8bd2825050a7d2648aa7e89ad6a633466c250d263132725059a2d5e2f9b5adc988cd13786bc5f20bd314ad57c1c4a99a7a98a494f556be6523e4448f57cc9c7a8af9b8af15f37a0c547a98a1ecf921b1d5ebc4f3171337a87cb36563e5075693112b15729152627aa02f90df073c89ca2a7cadcc71ea8ac1e26ff)))
(br 91
(br 123
(k 6 10 0x1f45c94254850c750a282b92a4504e6c13eb94224851f5724747d50b544d85f4284d23b135491d78ad42867248d0a1412c9f4e678b145c878a4491a14e22158a48d073e442c64fabd)
(br 153
(k 7 11 0x454c5136bd1e28cb341cdcee518a4c4c5788c52637117250ce44090a5098a3eb962aff18a2d4c518abd8a9193159b0910a2472d0bf1d5a842964a12d5aa2a440ad59a125429ac42cc57a4b4e514142af58b0117a48e020f250c8cf18e91d14f97c544590a3eaa5cb0d)
(br 53
(k 7 12 0x474509827d15250886ae437886914f6a1428a590aa92e4c13eb9445c891418e94f86a144761a7d5c91d1bc7c9f542d504f4fa96cac39c75123fc9692532c52568e8f91f32d11286bc5324350154b3449509408c52e4a0aa7071ed0abd20e41dca3e6d62027cdbc7c87d4fa3a80c54f21f4a173880a3a852067eb5)
(k 6 9 0x404a10b9729f27da082f9c4a11167d5a8a145c2e5ca6a99a2258a8b11d23af514148e3b0142ad4875b))))
(br 79
(k 7 11 0x45501436675706735cdc8489ae0cd7272c64b4f193856cef27359071828aa1a83d8e6624a8ea5af97bc5c8b87d305ee45cf741ec6a795b0cd2d5028890d9a9ac182f52d5024653188a6af793d4c869f225883ccce624a98be435c364ee70a0a132745d072325e83ed05aa72b9cd6304a198b151e296cc44f62a4b6631713d8a9e3071094567aa18e598b9e66ff)
(br 115
(k 7 12 0x7d5ec650d115469152648111550bfcf96686b4cdaa1318aa4b0724af95ece424640a250d285321528d5a889264358fe7b6a87c885929f4b902ca161292c357b1d21a474d50ff0d46845e1a92c1c92be48487f869ed7aad22a3d88accdfe263173fc50a2b091638bc351a2e51528319494ff24a56c257ae5)
(br 127
(k 7 12 0x8b97a31c629cb0919a6a901285ca7a8809ca4f62c5d1a354cd4c8234d5919f31719a5e94950480a65ab2741c609f233706c737880b148c98a80b348b98ed522e84b94f66b19a3d51a454a4bd4fa455075087a90731dca8d3566220272a623962a671ea80982394a9aaf3d8a8f5354e598c5c20295629ea72c1c6a9ea6290166b1cf733)
(br 61
(k 7 10 0x504de3d50d1eb014cc9c99b1c26cde396822be4b071ca2351d7a95f92a22184215aa26c857aa646f80bdc5062a788f120315999133b8f55048e98b092029993901424a0a126b0f54dccd8f2f131284fe1f32b50dee1ea6b21a80891c05ea7f3de9e47462c04668e2405ea6b15a38899247012b5ea7f17a6a9eaf7938489326b1aa2358a5697a7f1aa6295a5ebdd5f17)
(k 7 12 0x1830839f3633584326286b04f908d2f683073f846cc5ee4b266608359ef637cdac7c84d3360245435a461a101729016a8a2be5077a854cce1a911636a8b1b960e29ad580d040d535d9c99a8602107172033386c551a334278f98a83ebe502f522a48c34868f943602d54c898c048ec1c12ad59889b92be44d880c5d253589b99c357b23))))))))
(br 61
(br 122
(k 7 11 0x9ac53543fe66839aa8d18233c7fcce5e6a9f4629824ccf76aa0c62899284c59683de46d5142ff469293c491b544b94eaba66ff3ece4b586a9e2b7ad90d2e4d59f8cf19e6ac5e664a4f118a50b55ef1d1337f9274fcf749899bfd0d679274cd3f0aa9659e1f45928646f76aab43e8549f4a1538ad316524bd178697214f4b1825652f83ccdfee5)
(br 144
(k 7 13 0x554a1893a96cfaaab4c5139668999f5ca1cb55568a74cc569cb5762bfc4a95a1d4ad2dd8af10fa56ae433d5a55ce772a3b0d0f72ba9ea1ac13e8304f7418ff959cb3d27ecd1cb0d4a8f716f2b0fa46ce47bc758a1f48ec357213f539ef231ee53b3d5ad5)
(br 56
(k 6 10 0x1eebd2b484b14495eee519a5e81ef5592af44752583a85ca811823b4c5968c5305398a91114262c55caff0ea5e95a22b0772ae49292a4b44abdd7a4b4954955a4b45bbdd8af1)
(br 45
(k 7 11 0x29c53c5c569cae719a1fe7d285ca568e76ab3c3559f3f14e434f13562e2b5ce0a140b34ad3559f270f1978f18b8a1314ad848b5cbc52dab1786872c5472c35ff330c57892d6a850b94ad15a50b559ef7)
(br 34
(k 7 11 0x56b04e521b2d424434ad60931494869e5e229d0d968e74361229dcb4b25278955848e54c483d54f11cb157f8ff33c97a9d171318eade1b330e54091d2df2d6a9e2f70f74cdaa4ce1a3b50d314d5418f7334ff2e4f11e28a9eed595933078a85aaf78e860c3499bfcb913f4ce1a7bb55cb79)
(k 7 12 0x3c4b93b4789fecd22a78b1499c347bb5478895409333ddaa831fe789722e57a3c4ff668f76a87bb54f162cac78972232ff6688b3053f3ddaa62ce499862b55ef1d10d8886abde4673829e97154cdfee5))))))
(br 77
(br 134
(k 6 9 0x4554e998c14546ac868e266c126653b55caff121919f228ed5099a3c962ae733caba7e6792f99a3a10a1a46f6a9153ad2e8eb7)
(br 80
(k 5 6 0x6abdc18e66ff0de3fb9c729077f8f76ab3c1f5ea1ea7b9f5aa3fddab7)
(k 7 13 0x7fad47f9ce3dd6ebd19a3551a1aaf75ea545b97ab916a46bd4394f5679ce639e23d488b95fe1f33d464789237bc9460bd5aa1eed50d54568e2f43491a305ab4b5386399bfc8aa0e7cb9c2f6527f8c16aadc3d47299a7aca5023d5fe3ddaacfaa9f45a8b72357a235122f5723dc72b9ccf17a76bfd2a2d4cd0634292abd0e76a9fe8d2c8f731c5ebc45b9237bb542f62a305da6a833ca7a5a668d72bfcfb31)))
(br 69
(br 73
(k 6 10 0x858eae4c73c46aa3b1511d788f76a97c4548ebc56a5c88ec5446b95421e3075694462885728ad7390d8e90d3ddaa8916a3c58a1e27d6a84a98b393559a354a3bc55af9)
(k 7 11 0x7c982ff1254e5f235582e708d5387f932409aa1d46986d2dce4fc8390da3b1c15b9cb158e254b92b4852d6adce5aaf737c8c50912434999f582282c71ab1718e6a8d543696e728e22b4b5391530666ff46867112754c98c5c8cd2d4c53884cdaac13e8d51aa78b15121e2c53545a90d66889628faf9212a5a663d672c1b590d28ed54fc2e4c56abde46b7))
(br 149
(br 37
(br 98
(k 5 7 0x932dcc7126f10ce2dd173c98248cb77bb54444d590a5aff)
(br 80
(k 4 7 0x63c243c64a2362a8ec1c8e95af91f2d5)
(k 7 14 0x126bd2d48d19e9511a5c83aa4c7fa355a454d51aaf93352a590b5396923dcb78c87ca2b3d464769caff22ac722af11265bae6f22e4c70f131e0e930e583bfc7fb3cb7aa8849ef29126c70f949bc64a0f19e8f192be448e428e867d55233c64af76a9f45c85ebb446c5446b9446ad420d1a31d32d53e83aae4cd3944c8fad54491511ae5172ed33466be43a9f266b552b31)))
(k 7 10 0x6aa84c510799bfc19aa1408a16ab3c214bd2d4c5355eeb70ad15ab52c85aae66262875154591c542930d50d599bfcc61533e942811ee206a631b559e19f25125628ff729db0719e2e4c783c74aa85abdde2f914e63878be4568facf7bb55265b))
(k 6 11 0x1da72c1cc1349477c9071a4f95e81bd32c729daaff0f95e93224292a630712a56be4dee70669da7a9d4e57f810772c96a67d28502125409ca7d1ea72a85aacf)))))))
(br 133
(br 73
(br 86
(br 75
(k 7 10 0x1394dc9bbdd33078c75214350f3f246495393c6264ee1e536662e4f118a86c4445a66d59f9ec998b9354968f98495f37879250d59087cb564b5544ca69257cca5ee0653ba644752db883b994d27d2ee244bd1950e530651655e899ee7f4302e683219f8bd1da5927e312bc3fd0d468ed435728b9986d0fabd27c5a9ea76965ef07)
(br 87
(k 6 10 0x1aa7c8d5a69ce7b0c24a521788f12d499a42612cc1c33488bc516c52364ce0e669e30d1da45a7e3b60e20e8b7887ba2d9a094a43072393f4ce1a431ea3687aa1b073a8e73d96492c24c343)
(br 69
(k 7 10 0x3dd3f236a1a244b5e2f92528ca42429453d5e3070a1bde9a46cd59f9191fe6ad560e3fc62a871b23ab94291b1f2d5668f74fd334449694d8cc6c17dee43896be53f3bd0c1b4957ac1de36d1ce51c8db9c50e26f79188d97236a1ca1bdc8d9e26ab9e7e43d1b12d5564a555aaf77c873c6c5c9ea76cfc3c6aa89bde0f39)
(k 7 10 0x4dd1721c21e7e7ca4478907308f53545e9f32533483bc5224fc5f07b2caaa49687134293f164bd19278d0c4960f550853c60e7cad47a9aa3d525839f2912dbdc7c8f60fa6d24af924a789aa7b1aa494ed429252aaed9c9e3077b8e70929ea6d50ce4369493d4b24fce786a149dbc6367f))))
(br 106
(br 90
(k 6 11 0xa11150f71cf1558cc48da1f193e91b809b4808f746d42f90a12ca024cd3f458b957931143250b942c75ef0702063ab923aa1a182867f1d4060e97)
(br 87
(k 6 8 0xb128641eaa95095638bd435633306d2358a5884ba35722350d3346d4aa2c4b4cd12d989b4e22aa1b6631d434ca33480c352a99)
(k 7 11 0x1222458e3f8c71fc8798e971ee8d90d4958e913e8c7115075a1cb51d1ea5c8a8f68d9fd3223455236878976392c2a95d1f3452ea4486915574ba3dc7cd75154696516a104c90739e4b1b3f8f5494379322448da0e7f3ec75ee03d369431d4340fa792c9233313936a2a48c958e17a869841961a36a652e1f43e9b43c5153ec744a9393c55d2bb153e84569b19434da5910d3ea4516b1)))
(br 76
(k 7 12 0x3f92f0f3dc4bcdc4bc341b47f6692ac72667b98f0722a1fdea6288a9b49566c6c1f4957a8ff43492b1ddab121a4a90d22a44c948da559aaf13736862d0d2e1db3326e78bde0e4b51d33456e3a4052a22c7f509b636b5)
(br 131
(k 7 11 0xed1628b11676cfc495ea162c776bdc22f398a857d4e4b1b18e11546a848a9ea4aac5162852e21abd3149c992ed57ccc50a9a46cf7454b13e8974551a11a8b23a7891546abd8a1fcc715592abd7a27e8b1629731c2e432ac6724bbddda711257b90d5c87d0fb150878dc944abd463a668d9170d1eeed5890122c2e5173f09b3fc6c3e91b3c53607f25cb31d5cbdd6a85)
(k 6 11 0x4347ba7c4fce736a2ab51153e92a4c5151ee6390f255e8957a88739cc786ac443cf710a974f8c71d428a87b1cf7928f731ddabd3155e22b1b3dc314b9a1a5d6b11)))))
(br 106
(br 153
(k 7 13 0x1f48b1d4b126422a6725c6d5a9320fc8a87d5e99c80c1d2f3188ebdc97678af25c9ca3af731cf723031cc62a4b5ea11a5ecc60215e45d1d0186bfc4b9160b23aa1d7210731a655e8111a5096a21a4699b074591d3c48eb3c46ad44a52d78a3aa12e5ee6f)
(k 7 10 0x46cf70e791a2641c22b2346a843e91586ac6ba8b1159891d7aa1a18e7bc4c454ff23509154740f4cd9887f50a1b2357a648d87d7b8b110d91a655e1ef13099639ee335398dc8d432520221d0739d23246979f811b6333c8c98a0d5e2e42266f83cc43189688c95ee39d1d4043e88798a0e36b5))
(br 96
(k 6 9 0x46d1b310fa46e62235732d0fa43c9f8dc949285ad3662968ff2c4faf504e4ff98ad47d7a88aa3572ed1224f9930d)
(br 76
(k 7 11 0x474959891d4b542929b422ac722b1b988a10fa509024ac6c919923e87f4bd42c792b347b95e15392a85022bdfe12b3163bb47b8679b9339788a9e28b1153c4c6af3de0e1ec6d1f531098d4c3e90a27d263a43c50c0467a6c8c838dbd44bd0704699e5e30e9f2460f33459134cca16387b4449186498e6707578c923a4a91d325eb230793260e73a0e370d)
(br 66
(k 7 13 0x1933f24a459dac7064bd4bd434ed338f217a67638cf0b93a8f533602871027f9da9f45ccc11acd2f446bd6464950227ddaf71da0cf0f4fd0924af75e90108b4697b3f12f0f17a4fbdd6b11107456ce98a1a219fe13192af4cd64829a8b438a192bd4cd0fa92af43351d0b28d2f486b59190d07d4960e73af44fad5071b)
(br 61
(k 7 10 0x1ee8d9f43de961f42559a5157b238dc947bbb46488aa728d12e18f55549f5ea15e810c725caf92b257a192c725caf6690d2e486a4b511e449433d5552c73dc2e6724652564abddb33087ae5da21a973dd0909725ac70eaafa5bb40ca9731cf721aafa5c957b11)
(k 6 13 0x7fac4b928450d355d99a34aea66589f431caf8a8af92af4929150c940c9542cd1318dac63dc92a3a66c6e464fcf7899011ff15131a691af549666b507931c45519469728b9988131c98ae5eeed)))))))
(br 134
(k 7 11 0x8b2470f0e74ab1ccf116334c963cbc3d98e07b64a54e59fc44879ea728871ed0a21c64a1e7b4a97225d0f11ae558b0429c879988d24c4bd1a1f5caa163b54354853368e3246acf46aae6661223aa3a1d593334b8ed28e2f4eda9c961eb71924998e214d523a9973833d9ac943d6f1b)
(br 80
(k 7 13 0x21ce73fccf08d7a95d728216f32511b92b94b58e88aa342064ac9668f5454e5266a99cb2512546555999ee08daaca61e710f743e527fa15db0725a8e91b0e792a2ac723af1669da23af146dea990f746cfa4b4166371d5a83fd93331730f172f776adc19a24d6a593963621ce7458872348ea647f9ea7c8ff729f58e0faf507f2d662918b55b87f1328567c75eed5)
(br 152
(br 62
(k 7 11 0x1ec32636852dc2f4c92a60e31d325bb34305ee22ac17fbb43fe0e608679cf1b3fd52e51ce1cd6e24de20cf1b30460cb4e57fad439c872c499add160f51509373ad48eade361caff6394723a5896b2333c5aaddeed5)
(k 7 14 0x17a3b4bd58842906b73fd6a7119a6a8d55e8d53344baf56e54a245a91546863c1cd546d7a192639e30746cd5668ff76a546a9ca2d65a08549ad63a43ce55e9331825bbdddab916a064a554ecd394ed0bd8a9ca19aa73b52a11a5ebfd6a710935a8bd8a88e9fea7729da85838a70c772af47bbb62212e42af47fad56e2d45cbb58208aa357258a2c2f50a4a91aa7073a2d1a7bad5aa59))
(br 62
(br 170
(k 6 11 0x5ba5c7b85ec3c669eaf7839823d47baf56f2916e4b5820b160bd666ff2222f4f583bc417a9383982c70c15b8b71fec1998f93fd8e16af90733dc8ccf19a5a9827aaddeed5)
(k 7 11 0x8a96a72888a3b072228ebdcf96acf4394b5388b58890a22b1b3fd6e608729ff3d6ac645496a46d6e46d0a25ef123a4567b1b4c95d2373d608aed1d194e51d6abd42dd2e998b7879ee33ce719ab78d8c12a58e4bce7789331ce474f95bc6cc7041a094b2bb399199e1234b183415bbddab25))
(k 6 13 0x2142f4b12d4e3070855e96ab73042f48d539624ccf75ab543b4f62f41ed4e5aa128ab344a4e2ed839821ca4697a3e59aa76aa54429625b9826a893304b75abd42f56e19ef76a92d3b582b9))))))))))
(br 99
(br 121
(br 80
(br 69
(br 102
(k 4 5 0x14a4cc544ae121332b8a9fc1b52f5c62ab1)
(br 138
(k 7 10 0xb9246b109194a6d1f5627f08d518a69ac7d10e8d5c88d1f4a69b563190851c51a1b562235464650111a3ba944be9ea1a5689b14a3a5a87913a088514e8d29696f52eaac2c4be20e2a9dd4a04b85a941dd5612b739754a12d634d368a53e8a1d85411c499107464f52e8e34d05d218af2264b36ce51a95)
(k 7 12 0x2ac55a0e7c8dac512a40519919f2d51fe91a0ee51191572d052c2c8d4ac3dea11b094752d629074751911d5594b8cc3c42d1355a332d6a90f47497a2625ad5a5c644660f09729cc7c90110b14f0fa6c65aa2aca542d077291b11242d3352c64988ab9294d8cc3dea246b11019194e85aae3a8510f7a9ca8e88cbd472c757297)))
(br 85
(k 7 12 0xa312a6d11562923455aa5d1156a84ac548acbcd522b0b2e84565e85974da46cc535485b963b2512547493cb58a7286d23473a32629762b090a0aaa98a362a08597d46294f2c522ad53965a48c58a274925e0e68989b14d58ea647aa2a4241ae2ae5468791aa1e47352c4e5a21489b14e5226d58e8893e53aa7)
(br 81
(k 7 13 0xe53ec644c919a3c5481a0e29ee78a92f8c84bcb509898728b796c54274e55bc66966b03ebd4e53364a8990141ca893b038e8d539632336122352311a6acb62b2b16e4664619b4129e7aa33338a8d53d5f2354e526692a9e8cc5444854cb62a928a999bd4fa404999131518af94c915336131b0d53d4b9378f511572ae43e5ea39e2ab13e91d25a6a88966abd330b)
(k 7 11 0xf5334d519aaf19a728cd4c8fab107cd2c2b95335c4cb13e88ea2b7140d8a21cb172adc11a6b89887a2ad539562a70c5354ba4e8fa3d4e53546d29473a17154a84b51d6aaa41f2f55b9f49923a72a12969239596335a9e263543ca9c475aa7a8711b62a7d5891d23699a9f15494496128aac59a93))))
(br 98
(br 85
(br 132
(k 7 9 0x455125d0ff46b0460a2a3fd1a8ea642266a92c3c4689526a9d2f6b23e4c124aa597852a248d24a9512a4c8f95289523a88a36de619ecdc9ea2611ac10f23688d2ca96ba234929468926444932a51325286d4e91ac1938348b244ce28d25e2950e519415653589a262b2d)
(br 83
(k 5 7 0x40d1125e4ac544ac3c282f993a2a4551d3d61e2944eb065b13)
(br 76
(k 6 9 0x20288cd444d4f4c47fd062a8d1411f28d8a88d88cf442d123887f4962211134a2471518f32d27a3b8ca3d881cf4be11aa0a5aa31cea0872a4e1e96c4d131d)
(k 7 12 0xa3224224e58aa548d92d889394b626226658784399452cb4086714392a518a3a0c7189a362a43c4ac7746c56ba0a38aa248aa543d62617513184a1a7a899662a8da0a2c3c8811e52625a812027952885a1e7921687a2b4117a8acb5120c2af113411e52b25))))
(k 7 11 0x11145516a50f64444ac5516af22a8d841c55164544b69f11959114491d83a8c25911454f61464aa271545a9c1aaa523aa714e8d898af668f544c227078aa545394a26292d751d3090a7945844c4ccd0934a89366abc19460bd626a741c3c44c66a268b0f23e59a44d26334c145a656e24c8088d4b62210e652628d8aa2d4a254809ec14d225284994d12454934ac943c88d40446c552a2570b66a2d5ee7))
(br 92
(br 115
(k 5 6 0x20210a3ea8e3abd11d1f52607d51c745191d49cce16e5)
(br 135
(k 7 11 0x10a8d9631d217151418c8a78e83ed052ee514137835a354ef512a2951d45562ed0bd4b89537852c54e53e91d4549091d3cb948e93a4851af5539494644a91d2829cc55628d23a7a89712e6b23e3279769ec1828d8a853c744e93b16f438ea5dca2329d02ab3b89a869742c7490a3a2562a8d7a87aa341f632792868ca542362a22b398cac5da8b)
(k 7 10 0x194f71d454a0b9441e3a8a85292a329ee22ed14e4587d29c8b8a907474aaa7a4387b4ac441ed2a58c55da8d07d499153d440dea8a9ed4e14af504952c55162bc49d394aa4c8b15e2c46b45c55da4bc7a89d5ed2c499825ed0446a623e849bd4bd35ccc4ed2f0d7337aa2c4590ba0b949993a297154594b4ec23e730b72bb52f19)))
(br 83
(br 85
(br 152
(k 7 11 0x2349d09939a94528a5468609947a9a48ca1e714e9ac2f4e2274bd0e52f4e6a593d131311a4e842a24929c57a43c49d13a98f52f65e7c90499529e43b4d58c885235eab111145686809aa92921455162748aaf44eb561e95)
(br 161
(k 6 10 0x52c84729e496a971322284a2a950996a888a134d454ed4a884a543ca26895e8771ec731e41927b84a554b2509d5e9094b496c554b01)
(k 7 13 0x4564e454d591cf48894f878bd89c945e889983153b54a728c1295ab1917b0110f92a0249d1311d9aa4a1825293a4193c3dea24e89a5d1524e97a944eb063240449460c9e1ef504e9cb4b4ba2a1aa9d6094b19bc9ac5e8394794baf4c11826aa9460a746a97a4e9c63225ebd808a50e252a345291960a75ea43c87a2284c9d2312349dda43daa9713d72a4a4c9aaa51ca45c552b55)))
(br 100
(k 6 10 0x9292a4b24a6b13d888958086b25632424849ac22696849e449cf21cc399e61295929ec8c90792884a1e7b4abb4304939584bc64c13591643d094442973b3592b193db94256320f69587896b0626f5)
(br 135
(k 7 11 0xd53949512e1aac11aab141c64468c141bd44e8f5468d505d9dbd49dbb5622148d2541db192423e4978ea62f59dac5266b04eb94ed8c838af64a7a844a32505eb4b2327acee420f32514d529db190eda58aec851d242ed9dbd56213b270e513a72b56327acec54a34769ea794a9ec07d8ca04a56087d2544eddb190ed9d88da3bd5628b)
(br 140
(k 7 11 0x5ec8ca525ceca314a6b15e9594b2f49229681af452dda40deab19d9ec3d495a2715588852560b27b1f46ba5c554a8b2660fabda581f57a494946a97b5b3d8b11aa425622547d5e9ee760faa512ab145a5c2058245445a14459821ed1a454c13ebd422a8b304fad55884b92744d8248c80c9cf62bc7992d2c4b4f613a609ae7a35485588c14252d89ced7a83)
(k 6 10 0x45cbc92a23272233b12535916295eb131011467d0419ea0e9da4a953d8b14586aa2a7b23a769ab31276445153d91545a551b23)))))
(br 85
(br 118
(k 7 11 0x8b1ec496468aa7e52a4c92aa41e4f6388892952627e8599325549ac88835c3c8ac2e4a1c47b24e3355212889157a8a98f619562455231ec79a0c3c1962b0b92d0c4dd3f8588d2c49fc2d2640c8ac2e8731)
(k 7 10 0x394d52028aaf485a022ba42c8f1972843e9a594c5ea2342362250cbaa58aa2c14b3d8aa6405da1cf5ca505552ab198ac247aa32324549ac549ea52993432326da690121245646a0993431ca6a94a8a9ae7a4544661e792631b1418a90f454a6af07912ec9a1c257b25))
(br 87
(k 7 10 0xed41d15115459db1113b49823e76937684adaa474586142449bb48b41c646aa163b51a1ca769ea4c62a8d4586aa2c6a917331318da4d070f19a4788ab353246ccd2990b519012568dc950941898a57114251910b8ca02d511b1512584b3516e7)
(br 88
(k 7 10 0x1da3b64687a4c7690f7a81c6aa1654a89c662a8b1ca29498c3e2a92846a12e511b1545b9c465da1db41234479da4cdab1945a5c769255562a4545e847d048d995db25242928479f662f587909455ce0fabd12611715534c13ebd4a7a669289195ca392cff45b54aa93b22d1b47bb63283)
(br 84
(k 6 8 0x335ce43d1b15088a1e7b4b88d9ed93251064e54d469311f52564bd4a083dd552e1eca322a8f4683da1627e7b83c9592ed)
(k 7 12 0x7d394d53d49e86b0c2672167d8c82176d4f667196a8aec65ea27a3eb9c8d8aa2c0471ad1a184973ea96321173d4c49ea327d738235160a5aec2cfb19729ea116a082368b0b99c65aaa31253b492a33094b81e64a85b25261ec41a6698a0e88a3419e6653cfa9ea4a42e020cd35cf52584b9cb382f9ae662371517cfa2169ad9e122667942452c6e4a1ec9776c6546bd)))))))))
(br 85
(br 98
(br 114
(br 145
(k 7 10 0x50adcc111b42885113155196e11b0d60a2c3d8774287b4a83ba56a32dd42216a31ed132505d2362a44492c4dee11b5d0772251b2d14689c7496a3b258592f494a3a174311b2d06944a4e1a4bc329ec5197e0299)
(k 7 10 0x305155047bc9428e2b090934b4694490d3dd822b74328cbe9908ac950a1cc7b25e97053a18694992f4952d39a253224a8960896a6444c2495913250ee4a9434151c2c4494e22ae7929460ca972424be2a87897d3d2596a253222ca725a9910645a358313))
(br 65
(br 141
(k 6 9 0x1f28a89521603411f286842c8e032523a468d54b58221a96c3c7c9ef1d2a87c9e4a325496bdcd23e50f12d3fc75012fa64404afcde2b09)
(br 145
(k 7 11 0x264c113a5789d2e8f24ab548992a2265d1e49290f8694f80a55aa3e58229639c4c4351d8997490aba93901a59e486a55334324a538953dc86a06794c9ec508f71824b5032f9e532b708e8bd227156ac348ec068e50489c95eea3)
(k 6 10 0x10d445325f4ac434f16aa2292a245b946112d52dca345a131527a49946495393dd6e43cf76abe45188689b2d4c8d539d3a46b046087b14d88a3a8945451e1a39e22c14c8a33061303)))
(br 128
(k 7 12 0x2551107992b5484cbc928a596a8c21c95a18a0a552625e8ec24994b44c92a2f50b4151c6c2de1221a8ecc54d213154cc0c2156e284956a83cb541b69a96a3b412223ca5e4a91551d3d162043ca94979467b8a395a848d851984a11e4ee958388f4869e4a6959289510a4e92a2149d7bb554e2948d94d24f1d4352d979e40be7986a5429a564b44ea5a3d3ba8c2591d39bdd3323)
(br 135
(k 7 14 0x2068992699226c11134b53244d822a72514a496a613a60a14a09e48928e8bb5c4c1e526458ee1ee852247921a9537c8daa53095a5489a9daa29d82434424e6950ee4987395c85134c84a9125383c92b2344d16d514a4b512c12cd0c095286728b6a8774c88b1329342c6c1e4a6358264ef2340e42113237b89d264a121224d2b929ac8d8610d75392a2626b7)
(k 7 10 0x3d50b0c17a9214b616889138aa2c4b622a72464547ba2651cb617250b73066e304a396c242829194ca742923214a34683de46d52dc91a8d422145052d89a06b721291a5a44d2546e82a3282d5448539ee8523481a463d626a122646d0325e8dbe4f791a64971d)))))
(br 80
(br 106
(br 83
(k 5 9 0x1634311d8091d2447386cbc1ea86cec1cd131d3e6ae3e444c36864744b5ea913965f13)
(br 76
(k 6 9 0x11521f2d077206899bd9e1ef35394cb1d22648cb1079879cb1328cbe28d125752722651c5441c0d9f0d)
(k 7 10 0x8328c51c2c28e1a12a48906a32ec8c8588328f0f3961a1763b132465188589891c74bb410834290d8a8454eea307897d472b22a8ed0c4ace6a1947258584352a58d0c4290d8ac6ca7896455014750d39cbc80a1a1de2aa3919154b50f1e29111586b94436468a8f77ca0c51a2a2f8a322a5d44c76268b)))
(br 91
(k 5 6 0x3dd1b2069d1ea3d69a48c9586f48c4e5aa52728a90120299428f723a86a6646e5)
(k 7 11 0x7ba0c54c4c8ed048991f3dd068b27667a4685839c065e4049320e360399765f015288e8792c61b2310b86a3b1304a963439195750e266d11539896c050d9191d22b0d4b6272f11d1ee6d9292d80879226919266d86c6dca9919e207094e88990113a46a46168b7a91522b394948a99e9c91d92c4c214de4c877466724750d92c8c9c835a362a144cf42c6dcaa3)))
(br 74
(br 106
(br 134
(k 6 11 0x1211277286d2261f130e543d3233c3969a7992c6c67c0c8d92551d5548845a4a65206939e6024940a76b1ed32226779294f6112651d51a18a73da374f87925127496b2196a290a65cb23)
(k 7 10 0x3964b231ea0f778c96470f072cc42626d78c95ee21ea533deb1306d2f64b0b1ea8c9330303da870f92925506364651b29a9ea66060a75ecd4a08f35d0f20f26da0a334d0ca23683b38be46d173d21e8daba9e95d5ec964701))
(br 81
(k 6 9 0x536024257b15116f511684932465094eb944cc348c91b28686c8d0650486c8d0b72bb4a0a461eebd39e26434ed12280af61725)
(br 76
(k 6 10 0xda45d0637010a6c948091b84cf686e5085d0dca50e1e4253113991c9592ed23648c499531b8789323691d0dca46e0240d1b2467b11b92c2c48d03276cf3c93b3691633d552131339cbd930d)
(k 7 11 0x10172a1b23086b2606a742443d013950d0f27baf64725143021966aaa991bb44047bc957a246a722e1a1ec1ecf3030f30b7687aa1a8b1924d4589ce85a4c58c8e1a50c3de47015ec94649411e48321643b2686504b1216c949bb63685))))
(br 83
(br 106
(k 6 9 0x24a4c45297b2588bdc294398655550abd275ef01132304ba2149158c348c847e4a39662f7448cf12d48a9496b05ea4748aa444492251d323e4c1226870f0e544932222c148cb61b13)
(k 7 12 0x434e509d80a9448dee2471d898e54065ebd13a1e4f75e8328b30152842a2a41a0264af4434aa64a7464a02a5819ec72864a964a8083e65e9d1234bd3b0312d25b114ec4e1a990f7768894657a2f497a761a1eaa52aa1f3434be6a4bdea9d12f8c887a161a43cc939512bd89888a2a20e32bd262a1bb421464a257a43cb2a5e9112f32b253b0d19248876a0d0f429194ebd606c1))
(br 76
(k 6 8 0x14a42d136ac943dc7bc75ab011da23b1311d57647016acc43c8790da46ccb13728aac8d1d3948da5a195cb13126ae820c9b23a587b819e5ab0d)
(br 118
(k 7 13 0x4e9949197ae521e72a9440cf24364248d194c5ee43cc949464bd48e993314341646494b253d6ce4866286a4c7aa1aa98da14418bd2752627487a9606b710940c47e172521681cc5122a70b2368a94190c0dea42c879930348e1ac1)
(k 7 14 0x64a46538daa4c1085a1a6d60b9423a435cb1336889c347b91f436266d4882831b8990b445ee6d54b54968f54b61e6492d48d1b80a941271b23e214f9404b22161b2343814d270b101aa9552988ec3c5b8a7018fc8dee1ee2371d394c91ef793591b304e59888ebdd2d43cc98fa248d8f960923304f97b9c49690f3252d60c3626bd24a02324589c9512bd112a55b84963ebd2062748d89c358309)))))))
(br 81
(br 133
(br 80
(k 7 12 0x41ccd354428f917d1af510eb91ea3d52b6a89cc751572ac42e872bd51a66d044a99a214cd58c9410f25668877a9152568c94183b95724948ca56d53d5627d19a43871468e507d256721f62a935c9153547aa2b2b13935632256d591c744288d8ab95628b0e78a887668e558c24494ea17daa2259a4a91549495b544ae2a8e90786b956299)
(br 115
(k 6 8 0x10d304bd21a5e9dc86a4a8919a92a020fac172c6486a3a4651d2327d0c14e6333372ae4272bda086acc50d4c8bd84851d024054a1848da5a7d91af64a9b)
(br 120
(k 6 9 0x992a421496c54a5354fabd1aa7a99a0de4caa61a21b335ea54474951d5ea5291d4cd7ab92569c92d2f6661d49c9234888d95abd16c5)
(br 75
(k 7 10 0x17a60ce50139429286bb5cab90a6474f2609072652572b148ea1a2f64a1cb0d7693949472af4c13ea6c4e4529db253e8494fae560860a721ee4a7d5e84cb943baf58a2667d3b5732d1ca06b3d9f57a0fae507d3da02bd4a91d11d3eb942f6033313972bb57319)
(k 6 9 0x83c342547d17e0e44b140fad53b51d9881c47d1164d72b04525553eaf61a9b1da5299a1ca3559a7d5e8d50fae560876916668cd9c99c1bc8b60b952b19)))))
(br 141
(br 115
(k 6 7 0x11943492972354f91fe66c5543390fa928cd2a61a206890d667a6d422f5731d2664cd3d8aa1a2349528612e5)
(br 80
(k 7 12 0x10cf92248484c8fb017c83ec550d979392a499c552f8e8893e429ef53e93397c565a2149d07aa265e7d8cadc8a893a0a6611558b34d519a6aa4e32ff22a396128084ccbce586897adc37aa63a4e5152a65a394d512b6687d6aac632cf21a464928ff8cc567245454b34c510d3e95ed580857a245499a24e1a81a2b4f19a8aa6c62c1e3a33c7fce456e3a7fa0233e1a852020751f46fa7a4b5986c55cb23)
(k 6 8 0x3ecc472c343b67a72a1a9523a3fd0622ae5448e54760ec50e5919fe678919febd4ac67b952a21c37a543357aff0911f4855eadd0719)))
(br 129
(br 115
(k 5 7 0x894044057a609726b232809727b0a53c93a295322f6129b)
(br 120
(k 6 8 0x893d499a469b222334d53d63b2b21a4bc7b5e8bd31444b568e3d4d59581ed0ab919ef50b750b563a7918a445aa4bdea2e467bd450b563af7)
(k 7 12 0x25f0d213150c58ea024d8ed354c518a3ad5582262890f73050695a629507b5389d266a3b05370d0f629e56c54682646f6293a6a9371d14e265370d50c8c60846b54cd508b911a6ab043559e919426f99891a3b071eb3908d20e2a7ab045345bdd4f24e88360b54fa07b26d7a66c8c60b3c2767260bfd4e256c141e1319)))
(br 115
(k 6 10 0x51cb9172e523a9ca82999f239612173391337fb96966b1398a9ca11b154aa2c5289d8683962ad51aa729f3393e8669aa8acc4a1435321cabd928cd2f6129b)
(br 145
(k 7 11 0x14733ca710e67a0c67b94988d5494fa24a7d25872a2a8d22a92bc52a295721e2931154b525789bd8a4751511d7bc95432b0c546828b54b92544350748a56c5788b91ca4362ab150a2c4ca4a2f4971aaf1234b222a72ce472c1c48515469e2d512e78c94fa29cf1088b95828d8686aadd429b)
(k 7 11 0x894549721a7a8f550b3c678234a57aa6d2f2f06b628cd2f48d5383d6727d4d825ccf7ace47aa2ad54bd42ff1365092620c6aa856e1ab1d3944d5eb4b1534193525e4e9aab750cac468419f56e9b6785389b136972862a914ac8aaa6837fc641f25b4988edad2f14a20d8a8b12e41a6d6e354c514a2572183bd42448345c54256d59892f8acb5fef1))))))
(br 77
(br 129
(br 91
(k 7 10 0x534c12f48ab34808c18c942d5083325827bbd43dd015e8796691d13a60c34106bd60c548c9150f30d50b54fb33142475154359a991ce648c95e8c90998ab9d9a39d4b0924266911434f210e1d4f30d3d592ed)
(k 7 12 0x7ab260e7d07a99ac93da9c8392e10d3dc1d92ed08db9cc96687391141d92951931b86a64d50295cf15a0a1276848cf6a78888e94b86b24868ed13aa7669ef2321a4a89591a4e0e6aaf45ea1a0f27b14a86c1d4e1e4256793dc1c0f67988c3ddab90b976a1a29e324348a9da86a1c4c54a7a9db0b87919242ed0f64ac343d88dbfd2f42d1952bd592c1))
(br 137
(br 91
(br 106
(k 4 5 0xbd14a45bc491a843e8bd2861ae7)
(k 7 12 0x84b9c4292f0f12ec925687a94294214aece5426489720d827da08a50973eb248e90f466ba7ca864af51927891939c99a1e8c90f60a5a9710a86b264a464e721e973261210e83182849098cac64950e9724a4750ac93eaf45288b2647d989354548510987a9632324739932f0979d59299868594347d11d39d224c94a5325a475e27390964cbc22864926891927d5e90f52c664acd))
(k 7 10 0x928fa24d4e85085b9cc992892b9c92b24fa8f10678b548a9ea86849bc48e97ac9928a51e224c52b3d93254789329daa1cecd19a9512d46dce7889564c3532a921e7390d21aa78890f3d442c7491b960eb90e507d72a1b2346885a46294a796b952e878f539472af44a90a4b4fa1f5ca023e1697a5cfb2d7aa9592c1))
(br 92
(k 5 7 0x11a8ea14c10f53950d8390d39583330970f30f3d8974788ac3d82ed)
(br 84
(k 6 9 0x41c3c4a121ac9839ab3303e9ec8f96942266bd25499b35932511e042cce4b0764bb421a95335ce13f46e1a9507586b359299)
(k 7 11 0xfb4106721cfb338c8ed1f52ee522a08f1ecfa979283dccc4b531999e5eb0f12a4cc3ccb5eac91ce4448523c4a9cac14b892ccc4b87360a542368592b3592bd099768996a88c8c186a349d908396327aa34f10996aa85ee3544c50d46b0439cf186a652a0ed496467b1154a9423261a1234ab9ca13264a9911a434a14cb559aaf)))))
(br 129
(br 83
(k 6 10 0x12b1da12b0d314f72323a868b11929510a5e98b1d1624ac36460f558c742548558c361e12b0d8ccec18af14652343e563b44692b0d3150f17b1901552a7b5eb267711)
(k 7 14 0x11119a6a887bd49dc3486b566633485901324f66aa0e8dc353243c2367b86b25daa91e21516abc4e795891b5507418f543409d3d8970d9dc1e1eb110912e46dce995bb14838a541c83a82a96a84360ed511b575336aadcfa354b74ca844360e46c8aa3b073e87923a95c1c2c4798389588c3ddab9))
(k 7 13 0x3241ce6b1cf2522daa3b51e3350d19ae721af14cabc86a4a808ed3d5258790d738f5435e21330d49441e4aed64aa44e63287872c94d57390d355e2b107b12ad557b14495aa3948f1156686d72a64728972951623a974c90f3eb5562a122a7a9ca1caa542846bd44852e50c7490942e583887234e7256809cb079988cc1c22b1187a3ddab9))))))
(br 103
(br 81
(br 90
(br 86
(br 85
(k 5 9 0x24e95c0c88c2c4450611c973990342ce34307f46884c9440d1346d2691c750a5910a8f)
(br 141
(k 7 9 0xe50e230d249bad6525ce9f0ff469265910e9f9cea92222f873a34ce4d5110f93e98c39cfaa943d0c206591132faa47d4987f9c4851aa1daa50ea10fa18cea2154248485d243e8ea9f19a92a54c22168e9bc40e3a931373acd48ca7aff2c87d10a9305d3ea1c4b6028e91d7ca34739f21f63a49616164f9469bd528f)
(br 117
(k 6 10 0x42d4320285a13371094469a2a50e075a5c952d8582a63b014250b9ba3c8ca2296a3a9d20284a220b32d4d4838cbfc4688ea32a113747964ea46431ddc88d2c8e964fad5)
(k 7 10 0x2471111e6ac64479ab2108d479213e5ab1309cbd4fa5093a1f28d20c7d6a82da34751aa6f4783ad143aa74ff356072b26e27c3e942874e8751525d27e4a9522a66e6f0c254c451e1f4a10c28f2a44851946965aa4846ac640593ad0d2e43cb5ff0b))))
(br 80
(br 122
(k 6 9 0x45c541769b1905978c7439696274ff95c4c1f49d959ca8e93219c7d2748a92e25e732d4088f2749289d9c93996a050f0b)
(br 131
(k 6 9 0x232e53b440c544ec748e9153b4e5a5893204ff2765713092cace5a692b4059a465da11ea91663b1b22a8ea4a3c49d9194d202cd408e5455ff0b)
(br 140
(k 7 9 0x81274ff296d511d9c893a5777165ab0309d91896ce5fe3c481979232de3a48c4188195bfdaaeb0813a92d334b216eff9ca0240dcb1b13a669aa3dc6725cba2754d40840a0d0e3dc9721e464b41652d41b55ff0b)
(k 7 11 0x44d0b11575d1c40c40c2e2b39394818a95263635492c8e171d1352172d7c91b848ed216813c5318a88f26a5bc6c85a06d523640daa7d15f8d9aa78cc43c65e42d036ad563a454cd2172d07bc8d376ac760225a8bbe50125e8ec248e92d4747d7cc6c2dc4c9b8d57bc2e4b2b))))
(br 74
(br 128
(k 5 7 0x839ea41d1b8aa34468732ae0620dd626491c1e373d0eb399fe11b078d91549502cd)
(br 114
(k 6 11 0x20e0f5a5aaa8d39e2685c843c8ba41cd3111ce8891b838972ac7323c7d85c941a53a4bd0b2e855d751a41ddb19)
(br 79
(k 6 9 0x444959565f334769073362a455119e8cd8c90729af992c6c8a9197a881102cd92c2c46e2a9290342d114d632eb)
(k 7 12 0x7f9414560f1b0cd8c9f2eb22a92a3248c4666691a266f7ac2c789d63fc9d3c481af885bc4de19a81274f19187c90746a3c4f54d42e4a083d364b4b7c92566a04469259e99af12be78aacb32b1168590b3ac3d5e27f9a67260826aaaf14c83e8972b0f992bac534cd92c2d0213b273dd5683))))
(k 7 10 0x7fc648c91972d2c92cac396323589d3fc929f2d5959f423e5652dca4ad02f523a728e50ff8aa3a729f63223ae57a846a0603031154947f9e292cac78a12445ff3d3e88d11b3919b2b3944e9e31d1e24e52b7f9f6322568f0fa7c91aff20602eb))))
(br 96
(br 86
(k 7 10 0x7d0ea216614aa3c85c341f5550733e86f47c65ca2166f3fc26dff2386a344b51e7fa1a0e53ec660623c23e32f5232e51fe1d43a9651f2d0ff96c3616972160c28f8d91b72b9c1d696cd6121067110b37a44504d250d0d22a264a40d1328246c8ddaab)
(k 7 12 0x274529ea729aa7d1ca1ea6aa44348f649616e53ea5c6aa1a04b9f6162467d83c6491c35ca8d1ea464e77287d6a8e74ea9c1ff417a83ebd6166aa1a09b72c351a0fb0b0fa8f27a3d4a6c2cfa812169d4342af3985a06d5081b548188f3548185b94fa86a5c4189f8688d9bc8f205ca21681a0c51617336aa363240d1b42c51e3285b54455258d88dcf5110e319818504fb1985b95ce95))
(br 88
(br 86
(k 7 10 0x1aa6f21a72a1263212eb2123e925434df1b0eb84881a366f42682ab0b28b8ab2343ea84559aa598e894a84ab7a841e668bbfca786c8c9282ad43258d91b236e515646d43258490b40c3789f1b86b9c7a8e71eaa14e9255587ad247ac8481cd40c2833e8833aa7c8e9ea156f742c83c6e4a594790b3ac9ac6e1a3ac23cea216e73ecfc3e9431b10b8ba75ab19)
(br 80
(k 7 13 0x136751072472b3384e632839353fcf113b239599c539ce42d2383a0d163fd0d45525234b2cd216898a6a34575e27d1169d959074d4b714d50de24e957238ebd4292789f6564348509b869d4a71365b881d250d919f63a0f54acfa670fa3d4ba8345845e1a752cb543fe1246d233fe2a2ab094e845ceb42cdf371566a8ab4c9033dd0745c8e3a2666f3ac8ac6c8592f81a36e713641dfe8ac8e1ae5)
(k 7 10 0x9d8cb34e5232739e239d3a39daa234e772c346a8d59190d165e2f50f53350d356322730b46c7a8a592c1c7abdde2237154348aa1ad5739f47390d2562aa3e321f5e2435ca4650d6a8869ab233c5eaa7)))
(br 80
(br 106
(k 6 11 0x8c9eb2d47475c3440c3de567aa163a3d4959038c9eb1d2e91310b1b40e1a44d034e9bc4e8f59688cbfd0d75a9c8a92f3e50d8d9013d44dc3475c0e4621aeb46c99c0c81b96327d)
(k 7 9 0x55c750d12d40881819f42332b7f8a98d854c4d1b4ad56ed1fe46c4cc8e1a48c959eaab3b49791d7591d4be470d4290d22e95a0691bfc97a468c9190c69b96c6cfae508589a061d63209b3ac761a25a9cc4c97a3b037a91746c83a131d23b23107a591d819039cc65ca9d))
(k 5 8 0xa0a5e6aa949d2260fb0144d4a9708ecc50d8dbc4275e2a7)))))
(br 117
(br 86
(br 85
(br 90
(k 6 9 0x7723c5392e3ec266224f3b91f131264792d48c933b906f7222184598c89fa36fb08f7bc44308e3013e447cee47c2e4a95)
(k 7 12 0xe50c99a9ab1d1630d0429ab2386923476064a91d4650d588a1c74f925b0d89a9c979ee4d56244cb18692f236b172c2411b21428aaa14a3c4d8248d1b5883dd2f11435196abec91839c8dee3dc851ee97899211014aa1485a2610b1384a5d9224e3b84f53c4c27c91aa91e44d237dbdd8325))
(br 65
(k 7 10 0x91c74e51f70d1238e8978687da7632d526e4651e26e47c65ca1635716251d177da7c58a9e1ac10f7a291e4e84acdc1d52e4293e4aa3e4a4051d08f80c959ac912e3353e4a8336ae40686979b9111ee89c753a554e52548cb35fe40d0b12e33c7c40e3a8cb343e54f132268e89f88bddaa2de5d1453085d36bdca5a6e52e4e8723240e3acd11a4ca551eb5)
(br 73
(k 7 12 0x10d2998c8c91999a6e14e475544d6e97226a11133ddaafb09ac6df68090122ef72427ba37098e8cd2549089789c243993745d1e45e36fb92b2480a228483e9f6692a67a07323d1b7dc952a284494eefb2226acfc49cb9356235506d2d9099b925355f68f7b83b8b639c048191b80c7492a366aa6a3fcfb3487d1b54319668f91f2fb274b902cbdcb67dc6c2aaf92da460db113e5357db5626b5)
(br 77
(k 7 12 0x3fc8ca028ea1b230a52de6624af74262614b33173139692f0fab791a5c2c61209d84a1ab79984bade2618c9991a8404bcd65f1946ea607b21a8c98d2f35232a53fe662944bd2f3521a5c9ab118988cb552528a9fa370d91bec486122122128da14a97da1c858445827346df69512e8dc4e4a274a2a3a92c2c91892a14738dc059ac9)
(br 57
(br 75
(k 7 12 0xfb21680a2289ad4c92462dccd8c91d465135a8ff64dd4809f61f68f296423ed1f1650e3ed0d47c7da167fa1a596690b2e488a6b0d89cb46a8c98e86ac646ac469623ab58f8a7264fb232889138ead4c99aa7444e6644c8f8b92d4664a7dbdc92a2e091cbe3f0110f1144d6ae5097a3cba438f70a73396a2623e97a1d135a91347489c959309)
(k 6 10 0x1254d52a7b23440c97a1c3e636cd44d1e23c4392a479f7354453e19a9f16e47d133ed23a191e8753ad43ea8642543479f62647fa1245dee89a3d6ec9))
(k 6 11 0x44c48c656ea113a729ee8490d3dd0999909396062229d2e6262ab4318c4d61a5cc4e5a9708d26a88c0c9aa23135390d2e52efb0cd4e88f2129d5b884c4cff2752ec9))))))
(br 92
(k 7 9 0x21624c734fc444f89f88b0495a02888f146d0a25f015b88092f42ca5a7e228f5ac545b93e2023ed3f113052b0d1425a9f629c45a84468fa96a5e3225a3eca186a4c459f69b3a91922aa10f749ad4fb9585a93d8cc0ca6a5a4b622fb10329d170f24bcce32236b17dc353ed5)
(br 91
(k 7 10 0x1cb0348c5293b131aa4353a3fd034359af11fe7c87d928669272b4744f606e58c89591d91cf47fa46cd80ad43349d898ff0fa66c0458c364610b0d35480a949d558ff435e23fccd64a6c1d5138e9012ad4a1b496be51d5a91914191a3a8706384a072f232f723a86ac5ca4e4a922e89be496a2a8cbfc2d63a2d6330323a72c35aaa1)
(br 96
(k 6 10 0xfb039bee4a1ce32b5013b3d7bbee2220c9f8c90b444438ab7bc65ca2c49f089c9556e586a6c1f495928495f713044c4c957dc442552b12b397dc65aa0ba3ec65ca12afb0fb4652d6aa0c8cb961aa7)
(br 90
(br 80
(k 6 8 0x3351d4984a90b8ca0c6686d7c889c663a9392a3c3c60641892be48dc75269912f91a0640e324547b91353cac7b91d669dc16562899491659b194191547466c6526d5)
(k 7 10 0x7124e873351311d23213a711f67a9f47c447c8889f27d9292b05966a0c23d06296999c53e44ccd33bee32d5119042a4d9a1f6cd9ec044f92380c56364f4aea9ae588855d344fc6c2ae9a66a64325562ac832b94b2968cc0439bed3e535f22a6aea9b1985a3e4a95))
(k 7 12 0x92942265254ab9450872aac55a8489848dcb0d4ca6e360837f93925df7191477d9234cd2f0d020cfa8b8c8833ed1986a9c9e83952f2325232bee1a40de220c971068b0f125d0341a763295083aaa2a26d47137238e891a074d08b958794193ecd2569d2071d8c8970a71fd566512e9b27e27cf21e52e4fc8eccd171986a85aab1))))))
(br 85
(br 129
(br 86
(br 123
(k 5 8 0xaac2455d2f106b7aa9114651eb508ed559291bb49084f5355ac45aafb)
(br 88
(k 5 8 0xf54344b88ea454e215f6512376f2824d5f74312e0da91c750d4c89d25ca89514bc35f6d5)
(br 74
(k 5 6 0xa73b53ac9111465ca11c729dca739ad43ee1a7287b6a8fb2d68697)
(br 137
(k 7 9 0x16a8f16a770835b8ee4bd43539cc3b8b51f6d5739fc7285aa3e223ee5e324b53ee869705aa3dce5384eadca1a9ce611d5ab9cfe2dd2f23a729ea8f0c7434b90450cbe5087dd0cee16b434b88ead5ce1cf114bc86a3a72d0d4e2863d5266a9644ca1276a844ec356e4f)
(k 6 10 0xee39a9d0911d4691eb52223561afb0f5356961ab0d918d58c8a725df62dd2f08daa9646ac7c8c92748d2faa9ab0d11b1dac1a0d0c91a5e9da8676bec9f21)))))
(br 92
(k 7 10 0x202a510a6094ef52025551b8e89aa231d47846a7d82b50da3dc919651a12b01868478b2328db418e92b2028d0f24051b3d1264592b4f51947c756a4049792f80c35f6d516e60a228e8f7444222795ab053eed)
(br 74
(k 6 10 0x192f53947282ba2d930d0e7435ca3b50d6489ea9ef7455194056b1b0f653932135a7a2c9986873cf447b944fbb56b112427aa1a22e32d5)
(k 7 11 0x13ac914a7296b110ed5288111d809e56a3d41cc6586b248cb953ab714a72885395da23e4be468c9748aa2690bb491a329d7a864a761ac10f78e9da294535ea76a3a854c850d0a4cb941494cc747dc350a4e8f505d3b9ce4b45b55622650913a50519729da6a9e43550a3253b130e5355092663a76bdd6ea1))))
(br 123
(br 137
(k 7 12 0x25a8f28532f515a15ab57292d1edda172ed2d63b11142282c1285da305ca0e6b75292a5a87324c3dcb4969275502da174b8ca5a8f0fea127eb18e6fb56c942ddea8e8c14c87f0e654adcc19281851ead5a8ad7db542326d7692212aed6485aae4a18e8a172876a849abed5b1b)
(k 7 10 0x23d3115a2b5ca282b96a84757256a4d6b0103252d9dab460a6d06324b924aad39c2c49963398ad09356c956a2b439c6d1176896a36b9ac7116abec15a730f5475322b64a9b858992b48e96ad50a16a96a56ade0215d56c94e512572c2c56c74609f64a91d5c8fb56b562323))
(br 141
(k 7 10 0x39c3b57256c9c2c5424d95a1da4c962a193c8c23ab92b642931ca5c8a14355a2845aae4509f686ab5cf1323a7296e73a2c72992244c93950113b0d5b89ed0ce527b011ca76a1a3b50d93b252a16a6a92a9f16a6a96f015c85d254869f62e9013ec27c352b3710d899254352b27042c364224b5f47d0d89add5a73)
(br 147
(k 7 11 0x1113546a92a5685cb54c110d4aab4e743039a9e1a2b439a645395ab580cbc5c83b25a6aa3493284978f70d16a2e9628f56860bd46092ae51ea4ab2423d1f929434bca0c95ea495f24bcf919296c961aad4b872b0486b2443592952e492a224b65e8f8a09da413e68621292cb484a4ac986ab4e713)
(br 75
(br 165
(k 6 9 0x2b4ff26c5c943569cc26cad44456c065e5bc8c305ea112f5648c11198886d92a3dca304e54245bcb47aa4a96c7c4e5ca4465a194e50ba36cb50992a3c7aa5a2d52572d0d5b13)
(k 7 10 0xd512f5ac044a96250e42ad1622d4d523ab92427fab6870b0e521a4a8ff58ab4a621a7d8d52b64a9b978b92b56f2316a25522434956484dc3460a249572884d5490a4afb24a72c6492a12c921a849f692cb497892bec3bcb4a6125672127dc951e5bd8c4b4f6979554792d4963e2132f25b258696d5b13))
(k 4 6 0xa788d0d0b086b0480a1ad55390d2e56f23))))))
(br 77
(br 141
(k 7 11 0x4960e73b34465ca568ad64b0456923458d54746aa850d99ae4116a13c66645491132285ab1d1425244cd661ae50fead91ac47b9070cd394ed8cbdd4209288598d2dda66a1ab76487295a869727f73c4c7b93e648cd23286b5562404305eeed2328090186b55720b1326473710d3252a898d558b9c254cd9b9cc999114d626498d591bdd5afb)
(br 123
(br 125
(k 6 10 0x52e3225ccb2923d5b253548c891a5ead88896c45aab92221cca21cc8f8c84b92f39a947b32827c595697311769aac1)
(k 7 10 0x15a47c6441dea3d521475aaf113a788f14c8972755a09798bd51d143256ac8c929ea3d43eb9632c10c14cdea23b336aae42e492ab56e394d52b4929aab11dab92de4611aad07d569074e82b6972547ac44e83e87d56d2e52b72e63219b071293fc9476ae48e894c95ea495dab73554313))
(br 75
(br 137
(k 7 11 0x294cd44472a22929254785c9ec8f1f664c4447c94425924e97286cbe7e1929d1f68484b4f6c986c945c884b265213a8488d1d65ac986cbe66ad10d6494114b25246969930d56925728ed24aad0fae51ca0c23ec955a8fa593924a8ca5aad1ea07b56cbe1ac999b047fa1a2b4cd3d68292a1207d7ace42b4cd848ad334edb0a5325a59293e4ff12f5692564c3666b7)
(k 7 11 0x1ec5399b544cdaab90e5929252c612086c959ac925a3e8c98694c0f70d64cbe66ad12d649ca4ccb12555ac109cc650d6a9723b45894a836087320c434d510c9694e473f0d58c939232d5252aca6a76c94f62430d1da9a9356ac66ae1ab194249a9db0d97ccd5afb))
(k 6 12 0x7889d434cd464e2142f16a8f53550d5c91960c1e6609e95766cce3255e1ad51336aae43b8d553b05f68b))))
(br 125
(br 73
(br 92
(k 6 9 0x10d0f795a72ed0958689f76c440618da548dc4c4aa228cbddda2430312f3310e39e271b86ab4436060a956a1e3615b1b899eed5)
(br 90
(k 7 11 0x236950f7929354e4c94063650a647b8ed4d47cc94969da66a86368f2664051313b4d59b1950b5466a263fe422ae6ac666642490a744d63288b56060969a6229d0b646a3c125369a4a988b55ee21c8f1ee4396c44e72549211d59a33525428cd214a94399c3fd132c9fc4391e899ce36ad)
(k 6 9 0x4ea422772944d218699b0304b08e734aa2606976d04e743867282870e71721286b9d9b1b2128c91346c44ce632c844ec65daf7)))
(br 69
(k 7 11 0x1924a90d06588a4286c0dda0958cccdaaa709f868a12c72509da9e6681c644fc35aab12021db1b13220d1f251f292a0227e32d5509174251927e81c444ce3276a4ac1033677338cb554eb522e50e226089f2561a1034fc4429c8da6681a7cf2c17692d0792c5034fc6425e06535ef011034fc35aab9)
(k 7 12 0x7ba3c46666436067bb540952c67a8ca3d2e13e85a3dee25ca7888973dd03464a76aad44b88ca5daa868d53b486ccc2161b0353b04274c108f5a99b2d19a1ec36a3e4b09242848d58ca2643484c94d55885d21ab125583334b888a42ed25288858a144ba55830d08cac52ed581813ab588d0c8f1ec92ac4d508f9291944517769116aa7deead)))
(br 129
(br 73
(br 92
(k 7 10 0x46c46e3a852428dab48aa4241c439ef5f25e3ad504fb5516354a722d4226b1d2362dab445a4241c872db556a2b48ec4422e42d54bc6446d11868f511eb58ebc48d8f521a858389d5b83b6368d2d55a1f450a2c9091d7bad5ab2311b89888cac9ec6d6a868429f42373d88a4227b1b8ead5aae7)
(br 90
(br 86
(k 7 11 0x282ff23c90b54285554e9132848cd55aa44d214651e5b0e73f8cd3dcb61218ed5434c652339d3a1dca7246b77f88c93a9093c909ee5b6acac44c479426f0a1438b749d9a5ba088f26aa18c8a19191d3342ca2284cf5cf1b)
(k 7 9 0x405071112da3c66a027a872bfcfab7256405199d91610a9f39e2240480a644fa3c668e59eb9e36950ed9d8f78e866d0483c74e78d8e72371d4c876c6c8da271d5b9152364ee0e44cf795c748e93566c65aaa1))
(k 7 11 0x1133dccd2863fbb466a26848953dccd44c4bd0e76731132ab3b226669ef2b8e92323a89d55da9d2264a99a27729277211ce4ba2313334f70d2267b8a11f59a3ddda26b5f48c4d612e786c6c3259a03ea133b8ca5caa93b868434f6978983e909aac74aabb5ee23b4346d0d66b255a0998e9aa76bdc8ea2a769ea6ac4d42b7)))
(br 92
(k 7 10 0xc13546aa84609aa3563211e3b582465aa9f2d90111e3b5821adaa9fa5ad42229f86823d6b1105b4eade3af1086a160e6090d13b1d5bc8c7a9da465aa06b5ab048cb553e16b11246d58e8a52d4b7232234b791b560297)
(br 83
(k 7 9 0x8f23291c34ff1ea86bc497a3a48519b58a2c6676202719189f2144193e8f88ad42c54a2959a13af523286b35e20b23ec642c506f514566c056a21ae53d48e9da3ead448e1a9d23286b3592b70ff5a87d455197288ca740fb1964bfdea2424fad4c9768419cb1913a4ab261ac1)
(k 6 12 0x3d5013550d39cc93c43950d3ea026ac64a91e235632b10f56491972a02b522a8ea027888f232f739e36465154760e4551d19b196a91b19a8ea1a52c1c8e891c75ea39e1a0fa9f8cb5562a1))))
(k 0 0 0x0)))))))
(br 91
(br 117
(br 98
(br 85
(br 86
(k 7 12 0x1014243b9094b878c3c78c0d164240e30fa1a4650e068b1163094e8527c841cb2187a360e28b202b511634a9e468721221c539cd2524b0191bdc1cd3a4b5093dd2e264891ec28264a267a309b44768e3dca79e9c51629d0914f1d43453a8e7bc950b13)
(br 100
(k 5 7 0x12587a26f1042ce6260ef2144e071d1237bc041c4a69e9034bcef09)
(br 114
(k 6 9 0x22b6197879484f787a46531024ecf44756a54d2fa783c97b01a099424e8287a0646d217f88ed1c8ea4e4642491c0e5e77)
(k 7 12 0x3dd1325e774f484a5a44e8289226102b59e9254246aa1341449644951250c9494d253c85042ec7686890a3a468b24ca624c29c8cef4f9089314e8b22a968a3d0d1b9a9418e89392a262609d9abe44fe4b1d7bc3c1847791813242d04ef1b0712989c8a6933bc8d4617b154b48da2a91d3e5e43d1b11d32c8def01))))
(br 100
(br 142
(k 6 9 0x25c274973989749c1c26686132938383ba7607210e61ccad808a99ce0e81cbc2649d3984f4e5264b8b54a6071309d999232bf134584cd042b60333424e6f7)
(k 7 12 0xff12f83a7441d5e4b5255684860f3d4b53af12362a72d46c8dc8dee97c0452d221fead4b92d509134e8992b481a751626496a84486569e8ee8da0e41c2ecf47797a743de76a08f721d2511f1b9a88f44e5ead39892c8492c4c39917253134bcf52709))
(br 120
(k 7 11 0x1071470d20683ce48aa061c46f29c1c57b150a728d9b258392586a448b86129c8393b3552f81a2e4224d2f1334bc4ca2a5f07928227333dc5ca7032cfd134ed173d866a27337ca2e1aad1253c9294c498c348695b25898a6a943547745ab429daa9d909250f24ea9c5a87953a4d9b0f)
(br 90
(br 142
(k 6 9 0x2748f25c4e8814bcf42b51e4bb344792e5393a43e37130ada5e992763627aa72749713d81c8e8a8b20e8d8ad1323c9dc81668729e4819ea4c3352648d0a4ad3d1cb073990941c95c0d3aa3)
(k 7 12 0x43c15a9d9ccff0ad9a9ca9d3488d95b354944391e4ae6f3d0e64ba2b2da98899cc9ea2b1ba089e93b2b27ae512544ce6ad97c2412ecd19a45a98f728c3cb368219a96c6c96c548ac8e5f012368994d22acd95915808cd29a4e83ba4c8f66cd61e0e63bc3c24d9b1b44c46d1339c955af9))
(br 80
(k 7 11 0x117424a73dc436968a92f332124495b1322a868e53dcde3dc9d53c8c9694722697ccc405094ea3af7378f925e7bc75324ad1311d435aa4adf30f0f72c92323539cc29d0989a4c8a93a1ab473961a4be3a2744c94f1d040e7ea7264ef0d9190142486a127721a84a265aa3)
(br 75
(k 7 11 0x8195e86a441f5224e93332892c350344c74455fe8186586b949787922b4f2992f32c044860680829a4c59ca7338690d89ab41432985372c55fe4cc8bc4ce58680b2cd3dca72329e56cbe021ee9792f80a3a5322443a2623c7344deead84cb414d237ba26818cd44c5320e449ac84a8292bdce62b6e52e429b3449509a9c4d270f)
(k 6 10 0x11e91aa7254249d2643e51da191d3e68e246469d89acad615348ec1c4359b25a9a9c5294e7b91589a068b10a8a8a3c1e3a7c9aa81886a649d898869357ca659a93)))))))
(br 80
(br 106
(br 134
(k 6 8 0x11311d9ba8ea32b62ad03a38e52c513999bc26cf2394d65890f898a3a3a1adcb37519f443ea6a18e5999620ee918991948d46a7)
(k 7 12 0xa38bcb44bd5a87c944944ae964ace651cb62e1ef2d87a26f9095be65a25f251cb313ec54a6828d4eff9690343d3a1f48994943ad55a4bd0372c648c84e53149ad49ca628ca9e262324c61f13838b128e6f1138cccca0849cfd23a4851cfc49d9d13227338cad6064b5232ac49c1c2ae4a98c3def1d))
(k 5 6 0x84a15130ab1ed0af70b25487397a272511d83a124251d43883c75eee5))
(br 92
(k 7 13 0x4d842c3556e514e21aa7399262b4e528299c04899ef0f1398a92f88a26a09159990d8bcb52e40489a9d562747922e53a4c8a8a786a15e2bd07d4593e4987d099a427d8ca7caaa5a8685d2c632ad22a1ac931e52d86849c1d038cb9415c6b0fa93908ad0ad45c3562445ef0f4b91140d0f15a2248553c3556d5)
(br 86
(br 100
(br 102
(k 6 9 0x13d5552d07b1ce5e87c944d91612345bfeaa2d47fd55253e88bbdd1f19119495438787b24a5a9ce0e22c9d3c6071d10a475163e8b54951f01)
(k 7 11 0x4245552e0fa47a1d1312e1f48f4988f55bdd6b2d0a95a873246425574721250e0333979034f4274ab3c6064de0f559093522e99a147891e5587d23d26b5898499171b2ac24d6a7d13a425575516a4ad0a3991789a3def1d12e47846e133350e42554849647d1268f438f12ac49a3e2725))
(br 85
(k 7 11 0x92a244d51da0a5a28686aaa872aaf792a4429d098988e90f44e4b557ba1450ca191f218791d11627278a2e7a22e4af98989ec751948451d3d8ead6064942c85992c8c4891f0f0739296a2232d0e3554591f137b89710e39a9c8da461ce2681a2e1ad5)
(br 90
(k 7 10 0x8f1164788f1f49d49c4c48cfa2a5161d47d49bdc494e6318691c6aa47892a329b3ea1c4b8a74792f464f90c71d1373a9328f13d6aa027c9f53611f1d3c48e8a76ac649ec8d1608d9ef193691d5485261e2dc75328f2027c9f526cd)
(br 120
(k 7 12 0x4bc4c89cb50d10e21d3d459330a7a9a9699a1cb110e21d222065b45966aa29c47666539ec484ba4396221c29d0e5896cb28ba190f44d170ba58a2c39a9d1ed51214960e8791d11721818a714e7b0aac76068ba183da4453a6c99a5c48890c0cb64ba2cb245c87c94475194961e476065b25d1e08b3d9d44594e8525c4e8f64994e474914599447489a2c961acd)
(k 7 10 0x42445c96c24e73708796bfc9692d89c347c9fe808aac75258788bbe5019689294caaa4a7d13a479fe8b8c84651696ccc4ce5b2586b34818496aaf788829ccc8b8683ec84a0c7490c3525878246f788a1f5510f45dee8f126556670d9689195c868fa931368188986cce32d5)))))
(br 83
(br 90
(k 7 10 0x8f2ac5ea14399468113a205aa668b127c9e96289b5447916cd38c644943958319a9915465fe14b72c4483c75151f252d0f348f943d832521e729ff196a9f4428fa12550e471d408711f21c63a8f23291bfd9b01)
(k 7 10 0x2530386b944493a928891cc9386af48a9358ca0292894c1c3baa72586b3440e1e435ca08ec95231313b0f1134881de1f1342c35aa43c27489a161f0d04dd56464ec0491a024c4428f30d87a257aab14a27d0f2253a274898792273f2c8ca855e90f13a2451d32c649293e8e82cc961e890992a844c749132890c3d1d48d074289192c359af1))
(br 134
(k 6 9 0x52e4626556e51ca58b549991396a1e12e4292284c4d56245e2bd1329291324b232468ea03334b88e90a8b2648ec95e2cd)
(br 62
(k 7 11 0x22a92b349188aa4a6aa459a3dc7bc8c9b9fe94a272d5ea5c9784b65f0125e51a27318d897c05fe19d0f21e7cc9415e22e5609310eb190bd97c04f966883c751113e33c54071aec8e224dd4b83833c4df3250da247031464e67aff2c89ec0dcb196aad44291307384cbc84b064a113a4c744bd138d9febd5a846d4d918bd92c059a4940e64bd4e0e7fcf47fc85cac9)
(br 128
(k 6 9 0x8ecbd3d05596b2f3dd0a28e6213b2313a4250ac910ab535af492897aa733263234b88510b256492311d48e363e4f33109bc750a5925e15c2cc74f9a9a3d6acd)
(k 7 10 0x8385387b347b88564af44760e8488ec1cf7988216a673354d654d1347ad44e899a75aa23cb109745a759a1fe9e9346a9b472a748391d48e0623deecd5a84eb947289d64ad458881c756ad514a589226488ea44b24bd1d5ab34cb1911d11d92a5cc95e925668f143c9290766b24d611692b54789928c89732449aa70f92b351e192cd11d5591164af66289)))))))))
(br 121
(br 98
(br 81
(k 7 12 0x1132d115969144ebe44de3689c74838f541e9620e7c983379594127b1525a3eb048e885668319cd13304f53ebe63627b1b20e60cadfe236871ca7c9f4388711f5828b4ead44b61222284cdc4567a5ec8c4e9132d349091ca264534ba892297b15a0884af5f2236f5224b783ca64b549cf496c4e3aab)
(br 69
(k 7 11 0x55be453992558b92ae827c82d60f410da968fae7424a6be4f34b14583a2a2748ac6d821b5096491d4442968a8dc55ce0db09246958879fc54506131b55a073d03495660ca48eae61e16a275cec11418f91f96926ab8dc4c13f15369f241c9489981c54264a58abe5cecd)
(br 85
(k 6 8 0x992821e66f0913a49ad48aa4a1b4ad2750e1f2ad13a96bd6270f12b4f62a4f6128ec0c4788f24d0143e4a23c9346c47d2e124548ac7d1b43c4093ab54250eaf)
(k 7 10 0xf266ad45c8b54ed9b0f08aad59b0307373872a7592226e73e5320e681a2b3d1f28ac4c43df23686d2067acd5ac6c304fa849322849f5a8a5338730e660c6c438f5358f21e4b74b0e62d9090d2f98db361e4553d1154ca124556acd818a29831b11b9e9093e6967921e848f95ab355e83))))
(br 102
(br 86
(k 7 9 0x20287a12971925a8e72d55f2b1923e48f5ac6c9694b84a1e0e709819073fd0f27695c255e48c3995ef98da0c3e429ab67387846d6b1d19309818368ea8f57889cb53343d094ba6c949097f823d1f96c068a48523474c908f8eb9e068b)
(k 7 9 0x45452884c6e2ae732443e3a39d0f7c8e78a8265cf153ecc49fa662367314e120e67d25247ea6530734494a838528af534bbb61f2524aa08476669d9191f24a8ea3f3715e81a3c9194a7cc6d6a41d232071f1412f94144c6d9301))
(br 100
(k 7 12 0xc14956a729eb0f1ca7ac0c4ba024f50725c4b9f64a25ab510f46d0e46e267d7a89d1214f5824f52e7d7293d0c13e90344c849898241cc18792f13768c10fa97092cc6361f52f135ea6c898398738789b4bc4dda72a8441e4a26c8dc9443dda46e4a8f24b552791b0ed9fa2c4d91f4589295c9347d5697898971b4892362748525d361b497559a50ead)
(br 94
(k 7 11 0x1569d2d43e8ff2747d999335ca5c2330355876aad72791365294155909739195a91b2324249d448895c89156aac8d9194ea6e1e4252d1da8aae423e35d8c9d9fa6d2f131ce5a89726235b9c42ad6021fe4b66e97236e72367fad4fa24a808fab51024053ae75386b26c76aac8eb9d72a3)
(k 7 11 0xfa72881aaddb310813e87d23e3ecb56a16b3d4b42b9f5cb191562327dae88513f7f9f682226ab0a0c7e430f7688a88b8788aa2c858d9ac429621b50f1f21e8caa62430343e6e162577f94d4f48abe48aac4578d9f56af50e53b6621fe7d0fa43ca396ad440e7a3eb96320fab504d9167d5a9570308b55c3deaa70ab7a86d14b3d1f5ca2264a4f28b2addab9)))))
(br 129
(br 77
(br 102
(br 134
(k 6 8 0x46cd5042a9c993cc3c4592f538854cbc48e91d2b65e2643ca1444b56ba07baa95542c1ca3aab1584b9c328918ef2f26684c1ceac9)
(br 128
(k 5 8 0x5351b3550f15346d0aa2b248ca468e9379793d4553b4744f663238d91548c2c9e5aab5)
(k 7 12 0x11d3c4455ce6494d475e21ce5ac54fb310d52c94d55491cf6421aa32a82e727af12aac906d9e89335692b58e95526ac923683ad612ad11699856a94b50b345918a52d5459d8a7424b58e9153e86f32464994ad1f49ac24918ad9aad636214b50831450a1654a8914a39c5120d0a164715aab44f8da2f4b58a9f69a1e422cb23eccc3e91b0868b3893526a593cad5ab19)))
(br 106
(br 90
(k 7 11 0x7947c3689ac394d4753d4ce3e7117a8e9644f9ca47458d34da121a6964e5528b11622ba0c2ba7ae56092e7d04ba1e3213b3d1ef559084f6224f6428c9f47b90f1f38ab44f5ee2747d3cc0415b350e23c8b34d8ca2a25e3aa1)
(k 7 11 0x1623cb9c1655af11621b50148825e7abd4488fa455a5086d2b43687556a3d162c451d62c11ea8091f8ca5c28d01476921ef1d456ba4551d72a8451d463c91558b9cfb4113d8e8ae9f6022431d86829546e51e421a6d58a2c4ee1a4ecfac111d8691d3ea5e322471d14672c348e8e58ca744063a8a872c8e1a2db4b44e327d5091924622cb2ad13a8ea85e333))
(br 94
(br 81
(k 6 10 0x11923a5ac042d4a742cc480860c5454d0253b94978c8a77391b3fd6a7d0a3a3b3329e3210aa7739e30d)
(br 123
(k 5 8 0x11d40422682848fb1923a11f42c06822448929c9ac2632ab08529d1912eb98ebc4388fa1c602b5)
(k 7 11 0x7696b1b4293b311065ac544d592c12222e62a8ea1a324fa9721a1f6321c49d559e25a8851f4448fa3b50b31088a766b0d6493c1f592394ed4255621aab32582404e53c498a1ac94e871404304b67d5a90d1f447602196624bd0186867424c13eccc448fa568ed173419c93d1930d2b4b92825aa130197c7d2e87)))
(br 100
(k 7 10 0x99a5e1aad1354ebb48ead44296a1f49aa844296b31768ed142ad11b8e9f5ea3d4ad22232a761a04e9f6aaad262ed436424f08b4287d5a83aa761a2843bcc432c35da3048b23a76a148e8fab57a89d0f67d565ca8707d769ca808b0a9a41cee88a74acb961a79)
(k 7 10 0x25c838c9f487c34868852755621a3ec8d19ae8559b44b9f682f50891217aa16821e423e42f507944e524a53b2774d90c361eed1193690f768792c4858690f0aea0c64fae50e5162729f63210e6d058966421629f14658a0e62ed2747b87bcc42bc84d25754d20d0f589f5eab5)))))
(br 85
(br 98
(k 7 11 0xad0a5418ee0bb1d449e44186a8f73dc855af112f5690d1ef1d44b2417e029093d8a84bc7c9386864a2ca325c3253a3c9465f8e92f47489a420be773c95c86a2a909138ea4c48e3af7aea644e87925ee522e2a3dc1c55a8b1fe5352339a269d3d89d528e54f487c349d60a9c979238083ba747bab53d8892f39e424f46d8a93d13a4789927a814997c38902978ead4569530ad4bcbe6e07b9ed5a3bcfd9309)
(br 86
(k 7 12 0xf5214224aa4e90a7b08b2d50e23e8b8981d9b4459edee475da44c53a1c97a2e1b3f14e554f525f0d4591d5ac8c4362621c5f8f8597ba5c4994e8991d424ed7b87293d52c243dbb52223f093b52ebd23a89a3e4b891d1cf707bc8ce355121a191e2533f48cb2f108744d2244d13414592325d6ad5)
(k 7 12 0x44d11515130d394f52d45a9ca7689e885989743266290bb49d7a889c3ce521e195929d86b043287ba149d808b51e423b112c9ca851ca9d8c813d0e9d2268509ac7e329e89d3066221c8799279869cd12bd07ba65ea1ee857691d1ec851494c63a8cbddca0f72ec75aaa114a435ca1b45050a36c750d6a82ca02465cabd5384790e4acf2a50f244af5dab9)))
(br 69
(br 98
(br 90
(k 5 8 0xd29d11d9d90191a9d150cd4f93d1cd134e9b41ce73a2921445e29713d28c9f8d93ac1)
(k 7 11 0xe2d512f3551d99994790d523a6a99626474d53cc3c274d58999a24c9da26a724266852b5627333289120d0121a9918252a9cf2e725e3d94a4344f95b2113d90cec86c4e6625f0d21e15a6d89ca438844d3b3d9c55a1ed122247952c86baf10651ef3b44d3a5dc445237bced135687b9ea86ab4da3d43c496436263dce6ad4b9112371d13b908f212d1189c3512c9))
(br 92
(k 6 9 0x52bb441c894f8ae9f54ad5113768ad1f458c7494a770d6a886b54ad9189d3943e87d43666d58ca5cf1)
(br 86
(br 100
(k 7 11 0xa496a5d2ab211293ea3e1e24e8ca7baabdc8d8f14492f13135949293fe92aa92144d1f4b92144bb40b31d4d442d34f6243454d51226aaa98646cd1411e28dc762646c8ebc5ee14f3f48e5ef522666849a9a7b0ea972763366a97a249633427e8791cbcee24297d76230d)
(br 102
(k 7 10 0x14d28b0711ea50c299b5483a46b50d50da44cf51e3542c9eeaa23c94d5436ad6120ca591f48f07d3084799b56320a232cfc0cb3d9dc1c7fc8e1ae7292354b23546acf54d8c94516a246716acf64214daaa867b8e89ecec83cbca2c8e1af1)
(k 7 11 0xb10a558c6458c8c908f743452cba7d918b110f338ca5c20f1d436261f50d58b9c8e93b90887486aa2c5134f49ec752129aa291d48c559eccc475235d2c9294bcadc841d46d9dbdd1ef112e88897908176770748c3ea5ce2b5)))
(k 7 10 0xf53b4e51ca769ea3961b0f1cae71ca8c883395eab5083a1562529015a81c69b1913a42c35e21e3311459d859a6c6483c35cecd1ea1ca7a9f417489d8511868e53ea74f60889953a72c343ebd58244486bb4cd3d512c9))))
(br 81
(k 7 11 0x1193d4913945ab043fd6b2b17a2f4e5739e27b0bd354e53e9da7888e91d4cdaa47533729f472a9dceb907b8e88693b19999194543dc7452e32e511352e3295cccfa4544bc656aa112f8487b0f6475321ed4ea19189d3fc41e12729824e9ff2b1271b5a88994e7b46de2c5)
(br 141
(k 6 10 0x1ce64ab4a1021acd9aab59239d8a9914222666ab59309113226ad64bb4439237b8434d46d1f4899ee596a99a23b07455424dd2330ee723a4443ccf6424ac9bcf4ad6696d8ab5)
(br 149
(k 7 12 0x18a669ca3c93ae70ed4ea846295a6687d226a13153ac90d589872a126d7f8cd0b2d5284be1cead28496b50b9314f27394267053b14cd739423d4ed1da9d2aa7698b213dca294d56b35921091e58b212c26ac4c84b356a7308eb156a5882d5aaad2e43c992424795ab16420fb4d3fcad1095ab159a15a50b251914e2b56a50c8dee5b)
(br 157
(k 7 11 0x1098ca43370b18391d355213347944c3c830f7485921f5aa508ed1f572213211e58a9718a1412d55ad51aa3cb16421214755af10aac755ac90a12e63a2b4a16ac8dee58862c8d9a5b0bd2c95a19241a14b117a668a16a9ea72d04fa46466c8c17a7966c3d4e33462886c4ccd56b261244d2121a66a52434f590c3dda7b)
(k 6 8 0x12323a90d0c76d6c4b26629e46732329993939646ff12e324e725cfa539da1424f0ed9899c84a5c98a2a6acced713))))))))
(br 85
(br 141
(br 98
(br 69
(k 6 8 0x202649c44b63a1271364a2450646ad0c92b6268f052c8686919461e489499dc456aeb7a3e1350d2136f21a7ca031f3c9463e478a95ee83)
(k 7 11 0x10121e891ee56a3c8e9ee80a8c284569ca64a7493398a12742961e891421e53d52a0c93578892149351c24609ee474891929d10d72b04e622442c04e51ca7751a64204404f2772b4e607739a1d3a3dc41abd1e1ce262773ca267313d409153cabd262145920c26479499dd46b5))
(br 86
(k 6 9 0x9d24ca590852c24ed2d50e24c87c7e26730da3d92f44d1222743435aa8b122499163b51320e3e5091ef7)
(k 7 13 0x32c35da9d0b2b51255a9ca495da0899b65a9913a42ad489aa6ed7aa1ac114a4e847cf22cc056ad521a80a46225263b4b53990e16a64cc476c362608976c64304f989a4725405eebd1532267ba15da1ccf77287bc7451c95aaa10d5395ee21428d0abd808504e54048e86b551644cf743d1d0f236b95dab9)))
(br 137
(br 123
(br 106
(k 7 11 0x3d45c9424b51d449cc50a8c4890a4f51d0c523a5942d744750a475234139a9c4495217a9b2b4a14884b539919f29106d48b04e6224a151c9423d5ab51121b436c75720b241a944b61e5763a896289cabb232232d3c41c5f252d548f0e244b155a8b)
(k 7 11 0x3d47a85ac7622ad1257a8f5283252e5dac10852c8730b28ea154e304a525d1e23b1144842c757223a76a14975689b23c10a48a6ce6519c44b91f39a2447ce6247634bab64abd09ebe491bd4a0c767224648ea678cf51d8890f15b5915af19289d1b4a0a5c91c9412f4f8e8992259214a44a2c494b29756c465ac5))
(br 135
(k 7 12 0x1390a52f63f251ea86a4a4257aad2e4204b5426863d6720da6b224ad92b142f61a509726284b56ac57a92113b1d4252d568f54b425d8a9d9c8ad212bd25648d5ac59291d4945a9e52d1225aa75aa7309d3b50d6089d10b0d6a91f23d0d1f2aa8912251e1ce1ad55681b4ad86b557215b390da92a4c9ccb44366a3d52d2b682274ad26b0d7c8b90c25ca263b4313a3d54a4c5414486156b558a8b)
(k 6 9 0x52a4486b54c92e41e30d64b1484a1a4343091238bc58a435aaad18a48844b159218b0918a31516932131f5684e9095e96a3d50962b244252d8fab6969711d3b5720899692d8e96421357a3a0d8aa3)))
(br 123
(br 136
(k 6 9 0x1ec62c74d51ca13aa72b5ab5d136568874bd1d62ad46a9014757a0635163a122896aaf5361646aa3abd5693d17a892b58b25)
(k 7 10 0x39462c74628a7a9972f50e55c95a7a81b52da0bd444c758b4d0ad8e8f9958b922c47e6a90a9dea17250913412d42ca9e62d518a5e95a355ea8e89b314ad309cb2516a0e654d1d42a9cb510a5686b47d37255e82b6a31d4b48e885a0d349595b2524a4b8f739628592a29caf49294e5a8b92b516244895e8309733b12e9b9fc749c8a72f4ad9a8a7a68ad92c3dab01))
(br 135
(k 6 10 0x2d5251255ed0423ead928bd539ec5ebe48a8ad929257a88326cb924b53869f21aa7cb146ac942f4e59285ca2dab0d3cd2c172d57a95a50d2d53478ab51d286f914a5693ad56291d50c53b561b21)
(k 7 12 0x1011926ac34b919280b1429f0d909010c578c350ead05e9ad1f80a1a404e55c886b2486b9432c058a126435018fa1c86c855a1eae5434b9035c35cac521aada5a5c40445b9572434728454f2534ac499de033f62a8c4057a4c8795a9425c84fe1a88a2480a9441a3a868a580c947fa2280ad58aaf)))))
(br 81
(br 141
(br 80
(k 7 10 0x10d20f1d1238ebe49592d72a3a3e491c75322728a90b1d5ad6c2724ebe51d5ad148a9f28488ea156a1ea5f23a894ccbc2568ea24f596a1a20248def1d22a3d8f9969747c92380a74466670d378ff40480c5427656f95a87aa1b23454959eaf911d7aa02474e5869014362b5b23a7a93386891c04f94362b2f1fe809ca86c64fad5)
(br 98
(k 7 11 0x85224448ee910d2830918390739115305161238ea14d6164e527c2c93e5f05929a51959392974d7abe472b04fa4541ad9a7abe427e567ab05060c63e5013c9cca6a3a8520e7ca56a0ce47f91d1f5f31522a839f2cd3c4eeb5)
(k 7 10 0x14a6697a6acccf711d394d69888e9ca6b3ea1ae723a2f4b2334bd988992f61af12023352d494f5404b22f44ebd45e99b0198880a951522af910a398f730af47cb34266599c87372b04fab50e583a66454a510d8ea15e2b9)))
(br 98
(k 6 9 0x23a3d4f72d01d459adbd43d5ab2b96a84b52724953320c33a5a4e8592f5ef393d89108934a0d16f1)
(br 80
(k 6 9 0x2b72d2c696c544362a29c4654f151eb5b96d2c3d6b64362b3f22a869f3330ada2491cac91a6e3a4fcadc8deaf7)
(k 7 11 0x2f4d510d2759a5e88324296c35aae713a21a856690d5ebc495916256ff1f2d53e9eab524a449ea1e2cd2f4669aa89988bd3347899a7ab54b2334e725c9d0bd4b9cf2914e99bfc3e4f75a9ced53e85ecb4ad915a386ad1e96e7266929335ebc61a9b08a9f63a0f6136854bc75e223abd355ceb9))))
(br 123
(k 7 10 0x972525c8b93c92eed236b504e9963a0fa56ca4f123ab94b91b3c56abd24a26a8f8ca523b4a08839ac647ca3ab58d89c95b2d0ea4296b1d246232718ec95e2cd0fa2b456c444299b1d5a87aa4a914e4449ea508a198c744cd254896a45ab5e2d5)
(br 75
(k 7 12 0xcd0f166ab47ab242f4f59d8f18e85a8891f57b3b649ac4b4c9192b521d6ca0a4a84c7c274f54359241c64a5b111ff39ad866a4496ab47c9eb3916a4364a7ab263f4b1e2869725052907d8ea530722a3c5eb39ad85c96b3919a5e9da17b0d60c963f0f1f219a5e9f4ad284424c15e95ac99497225acd25abd788476bf251e264cbe1a25abd1da86b25ff33)
(br 69
(k 7 11 0x86bb47a9da2161a830ed8793a20c9cc3e367fad48d82b5f31b5a91f4647ca1b5b73897c35e2cd115589336683fce2474ff2cc64999157f9f27d2b56a1ad0d73931056c1cf92ca63332b62d43a8daad2ccfde2d51ea868ed3d4cd4480cb354ec34274b5a58f542bb582c9)
(br 135
(k 7 12 0x5a93a9dbc45a93b39125434f95694a7a96a76c6c9293a4c525789318d91b86b341eb394e97286b0483a4a23b075a88ca3a92c1dda48c8ec1dea2761a274988ed86c6c86c957a1f41f60f1925aaa8f98fab455d5f8d9237888ad557947ea72505392c359a73)
(k 7 10 0x4c47d4cca11414ccde4cbc4418b220e723d63a19af956ad41227d4943aa3ab56a95766b9c868a09da92af4b598866c94f53b51d838bd3b4f517ab560b245a9e2263193c48cb35066485ab54266622832f7cb35ce67))))))))))
(br 87
(br 117
(br 98
(br 81
(br 85
(k 6 9 0x7111d92a2428e8311a719e91d39512870b54261624a80c8c5a8909656192a130ba39dc8ea0242e72f7)
(k 7 11 0x9ccf5f23562a86c5c9c87f1edaaa70a79189bc5c8abfc8b94f23469171158ba12ff1061d91584cdd2343a848691b21b254e62e3051b7fbec4f431cb5157f9264548b87785a3c9d43ad41473cc364645420cff2526a9c8ad92bec4dcbd8ac1c24d07a386356c362e077a395a95c5d0713d7dc6dfe2b5391aa9ca0c919068b2d616f1))
(br 73
(k 7 10 0x1e31712a9ead4559927893d5ac9492a3645d1b9e89707b1c51622e5329c8dbecb2f190ab49e93d4859287846a1a92a5494a4b3d22e85c85e30721e838971e3074588a89586c8c236430f20e87bc54ed5)
(br 85
(k 6 7 0x29b24439ee8327a2990725087a59ca1e484a1c84bdd06c11438784b9e4953de4643ca105387a564ad5)
(br 61
(k 7 10 0x2168722e85bdc35696ff10b3fd5a42cff6aa5c15a83c848ebde1612156a0f097fb248ba862431741bc47f8ff60bec5392e25c9c9949d24a86bc50e12e9d7b848a5c790f15393947430ab52f21216f76a98323)
(k 7 12 0x83a5d0f15b2315a41cad31c2c569826aa8611b328389225378ab646870ee56846ab49e8c21dd3d528953dd1ad58b846a7b172b4435154842b642f18b94ed57f92507fa17434b885d0e964048f9c886c8d1716b0b78ab4918b585b04a3a6623e969e88acb4b58b5d1e2ef17f84a8ca6185b550e83)))))
(br 96
(br 156
(k 6 9 0x2f41ee8d729ab191aa5a8d546ae42f492a32d54192314d3fcc31910b3ee32e5468f9217194956a9503fd0b5aa8e5a11b197288f2d4fb3264aad)
(br 165
(k 7 10 0x29cb912b25055c951216b254aaf424b0f4a8b55c820d2a612d4a78cb5485a0e157252562220f3d4b47b95d4aa3632e5043ad65a1063dc65ca1928f92ab43d8d53c8873ec4a8f64f919439845e9aaa741841a549193c20e8b90e834a8a3569851a395570d)
(k 7 9 0x26c955e89f3dca356c948cb5420f3d10691bde32e5106354515068d918a313e837dc3442d6a7d9562d4c93ecaba98fb2ae863fcab354558d5162e546c364624b0912a3fd5b111255a891a66f772c645588ca469546c34c35d)))
(br 100
(k 6 8 0x52cf2b510790b9441cf772a8445c0c28347c2e4a08f5acb4329355ac7449a364789341c8bbede32543824d1f2d23648cf646c8f4184ed548f49c75eead)
(br 94
(br 86
(k 6 10 0xd54346aa544392a21a954988dc75114040c2a353a2f0d91a347b885c952a425173de5a24c6321c7b91a5c48cf619443bfd0619430a548dbdd260937fa3546fb23e8694e4b5f62470d4a9173ed46f1)
(k 7 12 0x246f710d8b832c95012aa4768b0d91a9c1e64643e2e7dae429d265a90d789533c4f707046c354e0ab92a222ac9786c8c8689ca96832ac419575d92c3c43d268bbc52a23472a1e972ad72d511a5a87886aa0c6aa36470d08d7f89d2364701539173ec4052540ad47b880cdc80c8ceeab08bc1e2a20f154467a45e1af14a88a92b17095a7e22fb2ad72a3))
(k 7 10 0x10743d2d2ac4982b52e8b146b585896c5c56a9c51ad5ff19123549234b88d25e2e2467ba354e15a9ea5af7102a35ac44284b52ac9a162972d4ab3691b150531dd07266394ad91a5d162b4a124687a354e146a5a842b4f6972362f0d)))))
(br 121
(br 102
(br 132
(k 6 10 0x9f8bd44c948b816d1f6193a52126fb8d840927291f71b107a39268f92a54948c90f652a4afb8d91725a92a530f1f652cf7271271b47ab48aa6a26ca3a762067e7f20e32a564aa1)
(k 7 10 0x8928624d1ead15b8d9aaa11123db14205422058b0b0d587c1c15c8f26628a718bcf52a21e8f4a4a4c6d5a0f24f5454691611b495147da673d49c5d8af9132204899289290294d542964a46ce24ccc48da56256a545a3d2a264b54949b08b264d59887f1029592c2c4ad1e0fe8b9484c916117473fcc5ab075091b42c8d895a3d6a93142298c27b23623c719582968b2b8588f83a2d8b15))
(br 98
(br 74
(k 6 8 0x107279ec5c28b176aa4a20e4f0105acf6362349296aaba58b593c444091e8593d8d91b29c4793d8dad526294298e68d4588916a45cac808714994d5715)
(k 7 12 0x49492a5b010bd4785e91b1714a40c94a73d8a52351715023c9d93c5df224cab1068b10247956f98acf483a1649456c9e0227ee527ea7cb62241c44a9f2d20e449b62a13b171358bc04234a653c542b66a729f65388f92c441c4d5839154b4ca2948d2987156a2c4961e49616aba5852e2ef914b458ab7cc547da2e52e2a2b717093b3a7efb8dc467a87))
(br 94
(k 7 10 0x929ecb9091c65365cac47d891c053623d722e4d523d5aa324629d17988a78c8fb4048da028cc266a20d0b1f71949d0f1f31b236a18529ccab205f620e5b42d1f099284d8f9959318d9ccaaa048da568f12b5a895d1d0b92aae2a95)
(k 7 12 0x13d13d3090f53c640ca4d96b0b09ead52707909471d1462848d3d9174764f0116a6a8959168dcf439cc48888d8c9024c4fb94b949e8a708e8b8cb552a2548d13d90b95722ce7da22e556b042c91e8d9012b56a1f71743c8ca8444c85cac9))))
(br 125
(br 96
(k 6 8 0x464b51195eab44acc9256955e83aa0ca356c9420e2e2543992d235072188b1420ca39e8b907346b16162549fa6691a8e32e5)
(k 7 10 0x10d3942c87b86ab4938838d8952e448c814d8a54ac95462668d92a831f2528b93da8d5abd09c9931b48e7a27e27495a34b7a269b43059b7c8e4246c99a4e8da4c4364e8da0d5ac5232205394ac86884a951ec9928286333921a8c936c98d84f5fe8d88f46e4b0926a5364a21c7b2944aa6a938dc6424e4e15149c9e4648e4a48c56646938dc355acd))
(br 133
(br 81
(k 6 10 0xb50a5c960e5c840c9492ad53624a6156af48a9ca394d58ca4a5c88f56b0420e0e1330d4951211235c74835086aa1b470b53566286a4b2321a2564a814d8a1114951aa5922e92c355acd)
(k 7 10 0x20d1ec508b629725ab5452c4196b2162b04242b55c8d52b46ac848aa0e56ad58a21f2523286b54c512a426866292d46e1aad66a4c48592354479aab15e83dc9439ad412b1b98840d4c959291b1932586a64495422372586ab4468931428695b234c9250a191927315ab559a9b))
(k 7 12 0x1153552a56b04868839099ea3292a1a9f4a88ec1d72117869fc50e733356af4474d68685320c44a326b4a90721a83c754221c7b1f284ccc86a4d5acd086c9423d2b095e89321a24e1f2510f60ad58aab)))))
(br 98
(br 129
(br 83
(k 6 11 0xe50e64b94a13e959caff12e4fd3a45d3d133dc448e839cbc4588b39cae2af323a89ab444e6a2067a90845cf62ac1)
(br 90
(k 6 8 0x3ce7b1113d474e547cc45692f13172a3e2297056cd43b9033d88b044c84b47847c749f8d92b11e2fcf5e623c979dd8315)
(k 7 14 0x1dd2b0a5418b204b97c75124ac1763b2f3bb544f439cae2a8ebcc47626ad11d4ad210af2f3bd3c1e73d88825ead3949e3292f7fa248092f729ec93a4297a5e1a404a7aba8d25f0d1ca4f96353de73d8a913222485124ba1497bce3a9907287f56cbd1b86a423047322c9f13f97a42899fc97a5e22fb)))
(br 141
(br 69
(k 6 10 0xb2729dc9f0892953d3c92a83095c853d214b27295a931153c85f4a9111159fa96533ed0ef30e59e95a21a4355b594b51e4f47d9947994196a246094a7cab4ff13)
(k 7 11 0x48447c4c89a648e93e264c1929393cce51e672a1c9f7d8f330414d2a4ad3d35a7ca19153e53239582775a9cc44cf3565125694a24c28285419ca56c4c88bcd323e47c9cc7c95b132228a88f7cbcc44d1e56a4d6a214c10ad9aa5a58cf34e67b111cb0d1e63ccad49be5f67f))
(br 135
(k 6 9 0x1292872522a92d2c6a926264d5306872107f25644a2daa12f0d23a50e6af956c4c8a8893992911a5e8a26ac54a78bd4495b25a582fa2c92a24117357cab626f3)
(k 7 10 0xad08785a221dc5f1594f63e2234f85a1e2af3222394ad090ad525a1d2e1621b2d50d3921b2514f96c444465aad89a5c264b53f844c94992b52e24a494fead7c8793051324b014444495a1e54a45497c05114c856b050145456be56a7f798f303fbcc3fab5f3131aa2b489b54fe27c4fb54ad4bc35f727))))
(br 96
(k 7 11 0x354e544c4d3f2322f4729aa4e97b1979c3c27b155e9ca26a4ee7abd3963303039a34a34f8fb1f7116a90b21ea725afb052cb5f71972ae481919237438491328cf93ec52c2444c4d6274b1133fc9e121b622b59690b14f032260ee5d51bec8994e40c8196a2145945c4eab117288590f5312f431f685a8c23c52cb4fe14b1b4584a686aa8717ca234b4b87f11e23e970b51c4e4aad)
(br 94
(br 81
(k 5 8 0xa521684a5c8dbe485a4e84a372521a27ce58cae485850d2e7c9a461848970c2a53e5f6ad)
(br 121
(k 7 11 0x2e4951724aa7c232fb2d492c252b270ee478b9092a628989a9c988794264a9539c3c5a88e92b8a9cd4f032365aa124956256846444cc6270f539fc4746acc519878955a9197d913113254f30f12d3955b271373f9288f0a5a9e5f0110a44cba8926a22685d2d274fe4a951f644d27a1ab61297)
(k 7 10 0x5b89c3c858e589a5c4347f8990e49486a4b434a97212ab547c6c8591b14f0f8989546c7290d4664e977d84bc344bc64b581b54a1a2629c918191b2130314a7cc4cfe096bfe134328693bec8e9f684c0c729252b252a6b4384c4d2ead)))
(k 7 11 0x29626475e70f46d0320642d038ea220db3f39447e7e7980ad48fa268d90305d2b5ca44d03369fc9f9ca96a5c56a8e322b456c6c4b879225472d8887288751cfc4f873728a31fd5b270569fe7f031ca4fc6e1afb)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 112 (by decide) [119] [101, 113, 107] (by decide) OMA.W315FirstRed.r_bits112 OMA.W315FirstRed.b_bits112
      OMA.W315FirstRed.closed112 r h108 hp hmid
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
