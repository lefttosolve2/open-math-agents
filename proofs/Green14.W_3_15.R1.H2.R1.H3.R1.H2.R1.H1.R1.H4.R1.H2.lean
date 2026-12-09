import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2`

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

def rootR113 : Nat := 0xa1000000000000000000000000000
def rootB113 : Nat := 0x200000000000000000000000001e412400000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 108 ∨ x.val = 113 ∨ x.val ∈ ([115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 < x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([106, 94, 100, 97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 82
(br 102
(br 99
(br 86
(br 126
(k 7 11 0xf32654278c744590e4cc441843d9b68207b98a644c64e91c243f95efb262589e22653ba0c94776f03289f26cf331292575499dd04c21e5625251f1333178d643d90e2bd1b445f621c7b1940fd363d9e43d9493a90f412861221c0ff412d8be9b0958891118682789ed33431414389aa1c8b1165f98851a24850d68706d4c86baf93179a2e4a51)
(br 120
(k 6 10 0x3cd168b88b68c2c0fe62c5e0610f410d63d9374d87c943cd433689b22651c2e621370f0db039289b07b4dc0c5187f79887a1c2da31d23e9698a0bb0c23c9ee7ba19fc1e47b4ca6c3fb164b11)
(br 132
(k 7 11 0x8f11e44a8c3c92e4394613e68c94f6255170b0f224e45e6b1126e98bcc4f8955d85f3dd0cc25651d4d5435088f22c69285a27f24a3a8794c8651e43c83f3f8f7433087568843d0d429b28622d6215932a2c19686969eda222d42ef)
(k 7 10 0x10b98bcca0c0c42cc51fd3568a620de8b21c7f49485a3695a0bec21d5e4b4fe4b64a26d2a1a29b1ec288cb5146c4f8fe3ed3679819170f296a2ca19ec438f622e6545b14214a23ec993ca6dee23c22c4796c2c439253d94506f48cb516c51ee329434dc92c9cf212a79244d1969fde711))))
(br 98
(k 7 12 0x8e93752513829498aa84d124af10ef1102a6826120a813c5fa49422d7695889ec1ad25309056884960a8aa22f345888c5c88b45528f22a1f67bd04518888f26e0a282fb11ba08731bd42fd12b110e64dc157699)
(br 104
(k 6 9 0xef3ba2282bcc77a8c49de620b19928f377a3c454953a827e1689518fb43c8da1eef47abc4e5463ee3623c47c6c47bce0a3cc1d5323da6c8f1f68788f79a5622a9)
(br 80
(k 6 9 0x46411d77d361282a3c1fc1ce2aef5da647786b22d5e1059ba2c155093f93d37a6576fd1fa8292b3ec95c2c82a127e877d662a8b579054249bbf48aa127f22a84bbd76f3)
(br 74
(k 7 10 0xa0a4afb0917dbcc26496a7a9abcc79c9503092321330f92bc42127dd24358fb42577594089f43c309f6bba0925465e2fd0998793e234fd146fb5d87f0f61f68f57a35e643ca19263fbcc13279819f61fde6bb92845e86bb13ea323e3311)
(k 6 10 0xa30595891154a3c3ce12272a33cc998a87da8c99032d06929aaec79aa5fa5345dcd4849f6a31e28ea82fd8c8102fd519649f10278bcc409e284879cdca09e2877eaee4a89))))))
(br 93
(br 119
(br 126
(k 7 11 0x264f311f568a8c75416291447d5a1e64cd2542141a4c758a3cc99316628cd8c2b516849314245698b413a9099d9092bc5098a6f4c89acc48ec25e73701dca3859881b50a3d933314644c51936db5424a87b2658b4d)
(k 6 9 0x11b2b4314a1aca64ff23aaca2f0711750a62f315a8c8999288eab61e0c5a6c960ef103ce9b31103254484ca4a814a83dcd49923b0707b0f7498e8a4ccd354c62af3508b123a9aa855b09))
(br 129
(br 116
(k 7 9 0x11513e45c650911b2064a2044dcbe2b592123f47f26e4a27e33410819386f18a4da7c78a1e36314a14c62a28458cee45bc44248b29ca29f8ccd45694e49d354a89aa2c9f3f89127c9922d8a25e49d2f28a867906fa9a653711)
(k 7 11 0x22a43c53a7ca6a2dfa215070b2fd8c840a1c3c66a409fc28d029b92a244f90923a85838939bc839fd320a78cd4429cde4fc6ca794e455199ba2dfaa12124d5fa35c8ca1343889191e3252371122309518f1454495371124e3fc25329524a4948b7e92520c9512a8b8884d9fc6f4cb1426cde1e288a6c476a28dbf50e3f9093c41ed4e438ff114a86f0dec508728bf49a9358b9fd16ad))
(br 139
(k 7 10 0x4d612789051029abc64a27c83a12a38ca248293229c849fc42c660e127a4c55e6a11e284ab4282814ca227892506b2250299829494c492bc407f43a2c9f3587b3bc45e6c50fe13281285e61fc4b4fe4698af38888c98b11789112861295)
(k 7 9 0x53a8462c444aa8c14f3d5091f494a14abf40a250c6dfa7fba41d30949512223094a892c1492c458a3f50545474c2542f3222748a108dd0d42a77e81fd19748ad26622fb12d88bfc5593246511222af0f71ba1bf52b2b))))
(br 87
(br 119
(br 126
(k 6 10 0x263091cc539332b14e4c8f32c450c24a7418651d546424a7264e71b1326b09ac55194766613247c76562b456d045694262c76369192326250c6de68b)
(k 7 11 0x8f26420da2569331b2168ec1c22d2526662f30872b499928d12648eab61615a2b5a32d4960ef123a52c8723b3b92868d350f1a31d8d898a4a892548d828c6d0b4190b46e3ad15189528532051a6cc495116454e6a17988b116a1276438a1c75353ab455b09))
(br 104
(br 116
(k 7 12 0x359f6872768314d2ad164ecab27624cd247418369650f1908ca6b374bd16455192328ebfc8ec1d0f9f88ec1c4760f3b4f8ab2b2a190c9d8a255cd6567f041917117b89ecac4d507190b64ad3f3588155c75fe4644d50656c55f629b154760ec529a9a8950da83888fb8aaa45093b21d124d51b22b074188322c87568952b44d53f28a0d464949fc75330b)
(k 7 11 0x10720b1b1f655d4c7da4a9783ad3505838831d5058da2c24cab1192a5065352afb8888314e205071129b2582cac5587dc544ac45053a89520ef1217056ba648c89f35c83a36838292746488a32d77d89f25423692d560a4fdf68385a8c8590b4d48dd05f61064b51643c2c535064389aa4ceac525a3a875349414c9fe220ea349427f84892c1d0f1438ec2de2ad))
(br 84
(k 5 9 0x23288cadf622319119829fa88cad168f2648d9318a9353ec224a3418c8fb1e612b157dcae22e9)
(k 7 11 0x3cc8aba44961e85bc428474a4af19a89ad0e82fd0ea3ed5607929aadd21d55a42c789fcfd4c89379c4422d125090b465250a0bf63685a55460839d90e495e651c2c42e4a23495286131b749110c250c248d937494a222d42fd137458e92b73184a4b0b56882c44f122439a84289117996a3fcf329ba43c511929113f417de70b45ab6569f))))
(br 85
(br 98
(br 104
(k 6 9 0x74a1c8f0ee9d1d247c0c889f625b11799054fc9d4e61e4551d4943690e067f1117d9117f92582a5c4460a455117d84967f0511f11798993a4ad23e068b)
(k 7 10 0x11e8b25c544266631579915748a0bdc9891943e833f7e83ce667ba2c3ed2e45cae22a91117d88f8283c4bf3f111939fde62647495af115a264ee478fef38784aba488ab43b8f1444fef3102548c244d168f7bc5c22dd24c8992b47491156bdcfe24af7264a58831d4ad9aa2d1f03))
(k 5 9 0x77989e3032a482a0635d4613343d258292584a3de6117151e63ac25d2d1))
(br 83
(k 7 10 0x7784fcd4ef8d88b4788da33033bc8b7ea844ad1b3991609f77c6c46c446b88da7cd78cc150ad11033c892c25de022c5b2c9b606877eab44588f778458738dbbd4253509137051de0b25b3be368f08d3dc1da248d1546c92892a7e770308b6b83d9fd3f1726a43e4a8ab45d2b5)
(k 7 9 0x889e678a0ad112547c0c494fe4b8889e23f542ad45a7c4d8d14b8a92b43ee5a3ce3646e0ad151ac442d1620a8b68850c55d224a78ba440de23ee2a2269ba4a7f82b45461318d9d292c0c78a2a26f1b10b2582b4536b5))))))
(br 98
(br 130
(br 91
(br 104
(k 7 13 0x1190e7033dc398de35c97a7f1d2181767a430e6f30ba1ad3f3b26f131124193f35b5e3647d3b7b9fc8da3e22b4d8c8479b52d9287f2a2969ce3a89b1c8e874a4a18c767e44e5a2332b4edee9711d4acea1f53e1f51d112d72169f358895593b44d0b13d9ac6c9692e4445d8acad06af)
(br 99
(k 6 10 0xfb1f29a5664a465253783cd24814c847d3e5daba3de57413ecec3f61626f390f65ca6e619983f503413e85f28337077494c83ea049192c74273418589725a276726f11a611f4d61f53713)
(k 7 10 0xb930ccc35cda4ec945791f12e591ee6fa094128288bfc4bae6661fc41abc971ccbb92caca493d2a31d409193fc2c93940c744ec4e663c42453b1312213b5140c74b7879afa7e4fb5e4b0323e9284ca041dd32a18e892d647d89be44881e64a918e9eeb3)))
(br 76
(k 7 11 0x20e3e971e627626c71f21fc9712e81a75024a8f31e71321ed745887d0495a27115481de3a8b1038e87fa270f2e9fc9768aac11e91699254e4913cd8e2043a5025a4819de929118e6991643d0339b463ab31418a87f25e6f8b87f31e3631ca91f53d2a2fd8f87ed24f91037ea042fa55ae27b11254a97f88bd2450be4b32927cb1c9ea063abb)
(br 71
(br 89
(k 5 8 0x910d148b4c3e92568abc92b1c1fa4f5d292a2d02494a4a4a8b48845e1e2448b81c95a31d)
(k 7 10 0xd11a2ff44c3e9a245c799f626c71031ef170f792a5c79aa4c243c8ea1e7f25c8e9aed3689173e4d122279a17131a610b92c5e1ed745aac2367d495f22544452a25a959298420d5242c6b9e65b4a9f6561ac564c3252568985b2064a7d638998f98d8f989883244d723a4b9596c3f55743e570b4591d31c4b51b6b9113a6569510f9592b889358da0c9590f46c36cb5ae8ec95a2af))
(br 61
(br 93
(k 6 10 0x7ec65070b9308fb1f13f3a63e31e37412068da5a0daf1204fb2512e204953f93f171070fae913e504fafd0fb2540c747c89fc96063e481254978de254ff118bb5c4b6563a495c4666ff)
(k 7 11 0x25c92a230308ba0474a22a94b8d11a2e94fb4c23efd7c9118b88ba57113cd52444889860627ea7bcc79c4c3ce7ed74590312e69916e90d79f8fef368aac13e813c44ae5a4ec4572c71116383f53ed331e761a64f98e730de8b11631d0392a4448b463ab3))
(br 116
(k 7 11 0x8da7c99a1eb3095ccd037fa271113e0e69f13e3cd666f9d8952a457a2e26f108b21e799523cd127f55887a2d66113abcad1b22a8da7d0f22a20e7b1d57b4489a3a1f53e152d304fceed18ea2c474b29755840cfe4953f3b13eff5d891092a249195a7ca91224fa567fa268eb455e0d34f8d14652557cec398bb22d0245d2548887a2caf68c756653)
(k 6 9 0x13e1cd2a5d8f94589f21c9322d8ea127246c9cc4d162ecc79986ba7cb3226c72266bbe64af11139a8c7226af95c4421e8b113879fd565998ed1))))))
(br 116
(br 142
(k 7 11 0x3048109ca061e09d9c92e817baac7f8814642eca3417e9417b8ff3de6a8ba7c15f278894926245d749fc9517878b945e0e08937abc579163ccc44585f21f494ca449fa92256732ee82817e888a2d177bacc6993b21d115789f9832714b3f90f4fd2eab06b2ae661ac5e57149cad0b93abdfe49d1b15d4e4fe4588b59c3de6d1)
(br 126
(k 6 9 0xfb22c3a93187aac48915568d34fa1e085c9e830fa4acc8c9332168b7888129292944a1acc93a76176c18ca5414632878af8daa6832b05d98248cee2a928f14669b03)
(br 138
(k 7 11 0x4ad173cc5492a8bc1c4692260bec34e762a662488bb60c0c4f857a2de61179d9b48d4c445a2ec18185d95e6d234d17dcd42ee7e4590712b29bed5e0bb4abed0360857cec27693c641b5065157bec609a7036893b15e4492245acc4acfaa945c2be4e4ee0ed178d346889aa2de60ad6888d45aae063ce4e3ccfb092c9de72b0ad7db455f11)
(br 146
(k 7 10 0x22e9d0479166d59d348d9310459b566f187868a748b2ec1694ac9e56af88bcc44e6a2270f9584ec4d116884593aab14f78a4eb38bbdc445669d91712257ace4efb2aa2893b45d3d9a89d8885b8b74193e304a26d1665b88cb4447b04f19dcac598699b6630f2ee9b03)
(k 7 10 0x79a4e9dc5c9b8fb40c4ed5e55bfd06d10d178a3681a8a34427e2f033ee76345037f822d17345ee3060679d7627351174f8af22de63c48d08b998d38b9f66da690325cb31453f92ed122ca09b55a4ac95aecf346c345ff0f13726691a3683688b98bbdc22e9f43eb643d06344ab2edfe5cc0e7b11)))))
(br 126
(br 123
(k 7 12 0x10f21e2442fa2e3ab325a3ee322544a881254ea7d2a449ca957c6c2adff0fa09514c54124a5cace3b2b28205fa0cc61e3cd318c88b3ee224e445984496972b2621845107bada1c45bce335d8eb1c989310af3c92ba0c963653c98a7a6511b419314fd0622f9)
(br 74
(br 136
(k 6 10 0x2ec5db5df2157277783d964b69d499296ab95d042576da088b4ce8af128b191f649c3a956ff1e74f9592b2ac5d8f679d3ddf2d)
(k 7 10 0x9924ca8863d25832d09395e3cd8ec17dc648a879a049118ec19690723ea4c55e35912f95933a483cd5ec11e66b926a19e84ad5e6b976c1073b091ba4bc64af913e31cab95893964c75d9ae16655d2c6f2364fa1ec74792b10f778590a6979be56af10f0fe5677aec1d65687b1d820c793c3cd70f9438fe63aed3341))
(br 67
(br 119
(k 6 11 0x8e94b87a2c8ea1ed3115445e623e939ec8b46c8dcbe3a1826b2628b87b1c1f6364f516af21e2968ec3e4aab)
(br 124
(k 7 11 0x11699c7d1b0813062a4bd234c62222c639774f4ce3e4760e2ed338d97c3ccd7608af31c839e28aa368b568f335d333713d93a462ee3e8da0c4ec69976a5c1d1ba093123a6bb04f23cd0746c83cbde325)
(k 7 11 0x3c54d5051923e2be4f1d047c75a70b12f4f497cc6824be3b0f15a445e62b28192925305722ecf34649c8ad27cf3988c192c2c506630f2161e62e4a731a58c126260c94b997c76ba0bb8d8c14bca5a5f2787d042b4f385861204c18dd643cc53458d392877194530bb2897c3b4c8c10ca81ac81da652597c7692c7)))
(br 151
(br 46
(k 7 11 0x8ea2cb7116bb0f33f9165b88b5dbbc2bc8b988bb43e82b31518eab2a0b1c4756e5d84c916bb778aca2c499165da6487d058e4c487d056749051aca222ec88a3287aacc7a088b78aa45d9415988f9d845accd72ed3246de6f9)
(br 60
(k 6 8 0x22e3aab2dcef10fa0860c9422c9ba4a663ac711da484cc76a23cc5b8c70be774cc766222aad4ac559314cc3e82b306bd067a54453c734cd263a1e68b18e59a66624c4559e6f109322cab9bb064af9)
(k 7 9 0x2e422cdebb0daab09d29e8b3796e22d5eb326e5c8959453b2b2f392b1c638b7116c78e8c77984c9cc92aba23696c7692895dbbc509168d88b2ccbe13a45c7459bcc4c916bb778609f4609e68b0fe45a666e50479bc64af9)))
(br 60
(k 7 12 0xd722af310f6388dab52b0b34c9570f77d0435e0e4ac55b5c4588b57bce2af922a929256b8d32acb78e887a6441d32799bc81add663cc56a364c61f4105b88b60d25313a9310a68d96f494c931495e71d638ad3cc55967417791f46c6b94979c549b879cdc5ac762fa669298c745994115a6bcc5325591579c95f34b)
(k 6 9 0x46c811df23020df6459b5434d16646d0f6388aa36bb4ad0f77d049b8ff9591981896d3d4177c4492941276a0b042ad3b9ba862a24695d0622f9))))))
(br 124
(br 142
(br 123
(k 6 11 0xf31e628a8d8898261055a855a5bde629e7b14b4e545a7bce228b03da1ca2bce22226c7609f4899113ea64574c231d0360843a8b5588c944c8f23ccc2408f34e5422ad8317)
(br 137
(k 7 10 0x8723c23e729799822d5a7f1168f81aac818fe2ad2eb70f64582cb0423d8325267110fe47ce556d32221f502688164fa4555a872ac3062af345abc40c68c555a5b84796c8b0ea23e766b608304fb3b2663608b60c55e6c7)
(br 67
(k 6 11 0x1433cd2f0f6195e71125eff1829783cab5253cc699565db062e234699952f24b4b88c9c26e77a2cd118e5da644597631cab9bb065e182579174f4ce2218e57a8499c44a7a2e8fb05e71524a2ee2f1b)
(k 7 12 0x9988b4cc441168d889848111146b4441a6ea10993ce2a838992ae06c108b916a15690722af3079a0e8dcdd4250d0746e634b4c9039283b9174912655917374948391540cb641e6f3d609e4698b4c945dbbc8a132d32bd6646e6e344c14e9110fe45b445d8bb8b8a4b05e68d1765791745a84ba49422d42ad0ef4dd4298a64a4a4a9bb04f32f))))
(br 138
(br 86
(k 6 8 0x2bc5598e45b0458d373f9172f0b622e6e599e42ee3645878a24a1578650fa596088b24af1304f28713221d374591b25cc725ea0a6e8b788c707955a2d822362ea727f07d639568b2bda313)
(k 7 11 0x24af3060abcb74188f2dd3e2dc9296d57a2e43b05ae44444d8e44c7957b0415d2ea2697abe4af1799f45b96114b4bec25d79945889131f68baec9790e8bb5c5868a24d17a4bcd828d116699411176bc451e4c96e2bc5596e10e7d57a0c43a2ebb15e5da2e43b5d820bb116af2ea8511176578af0d6c712a8b24d174684991643b1c4cd2b2d916af3eb05e73d))
(br 146
(br 120
(k 6 8 0x5d9ef171e65bc4c2cc8747888845c4ebaaf799f42ddae22ef744de69d0af22e5e2bc8b7b855a2e260b33ec1c504fb1317649d8e59c5cf2ad)
(k 7 12 0x2566b98f1309327626d115e4e9ef11087838c189881a263ccc3310f37bc449d82c98f7916e2635d0ec13e860a3687222f72222ad831356d549595a4e8c12762e25cab15aaf0ab959ae9d13a3eb4e2613e5d95a870ea4195b138d84acfb13166558ab2ce57177bd04264b72b68211744de67d103a98c793ab6622ec93a06d725649d036b9f446d2743ab58279))
(br 154
(k 6 10 0x35cbb23c36ab49ea5e344fbaf9ed0e3ec9d2b481cf4f755893d2d3d1a2f779c4409d559ee225b8d713955a2c468ab4eb458210e4cd568b0759ca36d156898bdc5b88b63b45e713)
(k 7 10 0x77c1c5688b798f341879932bb77c5c5b9322dc6ba6672207071326894339568c72bc5b98e57bdde7131064a8b72bcc72ae262ec89cacd7a08d712af30af79d2c2ae26970c221d06bb468419947f88305945ab626ab1ae35d1b178185796e55a0c34932ad07d19672a5bcdef11)))))
(br 136
(br 123
(br 139
(k 5 6 0x7b27c45b1c7d916b311e4c61e1b48b56845a1c8f226939fde6ab)
(k 7 11 0x3ec89a2c4a93346d234188326e236af26d073144e5a1e69544c6996e8310649c57c4d5a1ad6f2da9b444aa2615a6d928b71ecf30b73ccd63db1cde2a454a3c2ce3a899ec96ab5167d841adcad16e4f95a23cad16e8328d347515a478612a4f6871661fd6ef368cd423c9722d5a4193e12ead1a292a3c92adca22b47d92792d351d3a84f5031d4c89723c89a2c9915b253ed5703))
(br 137
(k 7 13 0x25a5492b68bfc16e55b44fe8d845a4b2b57895a3c479ac5789947a4c9c9e28b63bcc2bcab9385bb46362b67b24a458911d4836088b56abcc715e638754badc68916ab16e10e8b0aba5c955e52c8b116d163bce5aef0d106b198f6976991723a99638d15b8c12641ed2e3fb443f93547a2d5703)
(br 74
(k 7 11 0xef40d823cd5f251823cd5f451821f6bb22caf3066a8d0479e66d93a2a3bcffa0a322ec8b26a9591eaf0f3639762ecc2c146d34609030ef57bce8a0f71513e57c6c8d895abe2af313245d1b036b8ab2ecaf7fcf46b8fb3cd8e3bcf33fd7641c8da0ef302ae4a68d2de727095abde6d7156ff4781cdff2b1a23991641bbc77bcc8b9de79aec79b1d832d)
(br 67
(k 7 10 0x49e4af33ec928f67f89eccc87a4f25799152b47b7dcd43055627da6578d77d8ab49c4f5570f26687860d2e4ec779b443c4639772d116639773d7991b7dc5c25b0b6383dcb515698ab9388b2ae1e4b49f116559324c51f0f156ad22a2be5a1a2ab93bce96132c72be36ef)
(k 7 11 0x46d3e2368368b5c398fe24ab34588b45d764dd2511ab963bcc26f3395841ccda2ff21e5d887a36c725a53d1abb799feef0838c8611651a23cc12894f35e2e18460b455620441b4533030bb7795645c9b8c15cc0c95a3a45c995dbbee23ec459d4819f6ab15b179a903494ef688478d74ccf411540d56ff9e8af2ae3ad12067d83c5161827f1ed1abb8b847b4cc12bc7d9a27f274819e28b55cd4bb2f)))))
(br 120
(br 146
(k 6 10 0x27463d349a935a6a3c10f4934682ad40c2bcd7688efa0c1c77845abda22acd131c4795b2787822e9a8f2dc45ab6072f0ad87c4c8b93121f5d15ad1a681570f27659c5cda4ed3a8f2de6af7)
(k 7 11 0x4bcf70d15b8c7345e623679b455a0c72beb289bcc3cda2b711622cacb1cd14388b31c57b4626ad8585ba368988b2266f56bbc3cd2a1ecad438ad89b4459889ab5a60d2954bcad5dc5e0f2d0bb1766b961a097477a5f4d83907534d15b85d98e7d12b35116576b25d0c797d35e625e89d0489d2444e826d08712713a0b455b15))
(br 121
(k 7 10 0x12f2329522e5258e778c724d174aa84779496389db1c63c652ac113115e4c54f63c4d164c62e13e6392aa17dcd49ea261828bcf422d8f13a494918e52d2f44d16ad29263b042ed162ec3cc3d6621d8e9998c748b8bb7789fa2c9885d2b4c1458ef92abc9292a116c189b1e1624412aaf2e95aa102eabd2a63b05f759)
(br 125
(k 6 8 0x11b3fd769926a68857a7cb324ac734682ad0a0abda2638f2232accacac8959ae3fa6abc8baed2ac1)
(br 127
(k 6 8 0x57b446886995ed1568ab15ad32ed332f0579a62657741778af15ad368c1c8ca620fabb778b70ad474d6af07f56aada2c1)
(k 7 11 0x56456d051d2373114192c4c8793e5da3a2962be270f27c22e26ad2269ec741ee2e4caee830725e4652a255ae11798ab46b9162633d8bb066a13f3b45c459a68da4a8f0f292adc989225da645b8c7489764ed176bb06b20d18d883525823ccf448982409a277cbc9d8c74c93955c4e3b03))))))))))
(br 126
(br 99
(br 146
(br 130
(k 6 9 0x2044093b588bb4d83ca76f108f9dac49da05667d0bb409620e659976813c4b19da54a7a76ac8973e94f425621670f47de2b9)
(br 121
(k 6 11 0xb34a8fa224a1ae6a2811723c93227ef7288b91466a1847917244cd41ecf243d1b32d26b2296ac9ef1b7ccc4939de1eea5cac7ba973f8e94b9ac0443e960892e66a2e6bb1d3e65ef123246656b1)
(br 157
(k 7 11 0x1f4f71124ad1d2b1620d6a34492a147accc4b13c5729f0b350c3086114547313c5120a2a1bc41bca3315c95d26260d2d2f3dcfb1d0ef3e8b18491b96aec51a5e46d0b28695308872b681a8cf74be6240de225c8f0f651a1d8227c9723c7c8bb1aeaea0a1d62ad)
(br 76
(k 6 10 0x1028f15d988a33a826d0e51a06025d9f480a9697946405ee28ca0bdcea141aca5e8728d76890a9a0679808878af8097727a0a54ae931506927c8f97b90f40493c75413e50e2a7015052aad)
(br 175
(br 67
(k 6 10 0xa4d6421e56d74608c156d26b30b206a9a93410bb8d9274c61e46cfb84cd45d90946d5af9065598a32863f9ed121e260a2d5a0f63c5a6615c9031e260d743dbe4fb1d)
(k 7 10 0x504f9262a0c7443e6a7c8611f27d93941194798ed2c80880accc2504f93ecbc4c5099a9f2f711e4592a1f2a096cfab1127a0887c9e6a23685a8e3a2e46091f0f1125ca7d0108da2cf24d4d6adac9357b88f21e8e9ad2b01dd664b8ea2e5e51))
(k 6 8 0x43c8590f97c0c20295ac83052b27a0d4c8093e5d9014a8793c5725047906da09455b3523e5d8c13c55af9))))))
(br 132
(br 128
(k 5 9 0x10b085a5cbb96c3c9a9414b43a8652850e79cd52a26c737bc8c0cb4956d438e8951966a4d67b27)
(br 74
(k 6 9 0x20a88896c4493d055b370ad2ee8a15ac196c7c4de363ee4e1835925a5dc163f490bb8789f8d94d44487977058f9355050f282bb29a9abce4f3d162a0a1e1ed76304b8ac5e61625dc7e0b19)
(br 92
(k 6 9 0x42d1b23b1f49c3e8da2ec3e90236bce32b123a3991921e79cc51daebdc5d88fa37114392747e76035b066b2779cf48e9498d8a313f409ee3f05)
(k 7 13 0x21e1ef1d9fc647b9279eab4598519831d3ccbb2827ccc4fa23b19448f70f3aec6446d2779cf542574f908b0da87589ef311113e63e8d843cd64f3d56cdc5d9e62ee0a1e65da32a344893a3e3b11d46d1f1dc15421418d8f98fcf449d1f30a8d5b491412c4a09f3313e8799195da8d121e71950893a1c51d248f8b193cf55aef))))
(br 125
(br 128
(k 5 6 0x43cb495d140f32b888a321e2b3113d9a8af4fca4c2eb327)
(k 7 11 0x23ea398a249e879cee0aa113e79a9aa094727cbb3cd125048a91f46e0b492829acc54250511115ae89f1fc879acc55b371274ec2c567313e87bcc5125f082a85412562b31579b06923cc5d9e72713e15ec1415e73b8ca548f882c7d1ba4827d46439e70b29a27e6b1b98828e769f13ef309f9dc16324dc328f71f23e27e574f14627ebe27de653d1f43cc622b9))
(br 76
(br 128
(k 6 9 0x5354187887d062a09b369526588cc48a88f8884e95e871421f56679216a327e57a56832709b282b315a26cfb2f3c9232932f49d0e136651f5464adef1d)
(k 7 10 0x2ec46e22ad23646de61fd764aa844a88ed055a0738fcec9793d8ac9c47c760ed0e126459765d9781d9de0b1d50d243ccbb9b88728cbb778af15ef3292bb176578bb77a8c2fbdd1223a7b8859171d799773710eef509371f249e928727a2229ebe50e7b97d5b31))
(br 69
(k 7 12 0x1e6952848aab485c0443a5e82830cbca314697bcc50a1d5a56d231ee82cac3de5691d063210f0b48c9187d23ca179d3e031d2368588712c3e9d49f2ec3a90b43ab4a7bce6e3dcb10ad589443e92342d0f46d5a87137568faa7bccbe0b1879f4a10b12890f43964574f93e9d4bb0fa21cb1508a344bcdde3cc95c7495c4443c8c43c3c43d5a359ee51891a1ead43d060331)
(br 160
(k 7 11 0x27623c5dade62890932dc7677a84a485f98897a248f9d9492929da168dcdc8dbbd0ead056a1ca49d64e2b6769525e5b90b4790b51895a68534bca323d0f011159b8870bb8acee7a21e21d77270f64dc954f9773b1ee82c76322248f20640e1e8728e5d93f8ecdc8e9761e4b10f68787bbe624747b94651081c7493c2d462bd2a7b9d41ec3cd2dde81a1e027d)
(k 6 9 0x47e72b920a455f33d0ef8a8ef3cc5c8872c5df4d878ae9f2874dc43946ef1e640d0eb98ecc48a8873cc3ceb281206a58f25183dc0d2328b2743dc63b01)))))))
(br 93
(br 119
(br 74
(k 7 11 0x1094651f0f6b311f41884cf460c6453a130146895c05434d028cfb41146458a384d3632504b3929d450e4a8f90f06ba19432747e12ab24a8092788a324652507d469431b07f1cd5f2784bcc42682167419e8f95064a99)
(br 88
(k 6 8 0x42479a2c8d9bc1856f1908520612b911637ab41e7095067a4ec88d154d18229947418c837d3c42a7e625064a7d)
(k 7 13 0x3cc3eadc99132b30f35366644612b904c9fcb73988b1dc4c9fc4ed3396a36b7448a6a76592cc2ce62549f415637a2e6e5991d49e024dcb392a2453ae422d431f66246d1da4a02a12ecbc425252c85129aa0964fa534f32642a4a0c6e627d135475279bc942793e49cee24a80d2c32d8cff094487ca824b6926f5684b91979ccc328a24b432cd53d40c257210a4c899939bd66a3)))
(br 124
(br 146
(k 6 9 0xa341445ab41371f848609fcaf939ae9524e46d09a19098f91f41dae18478c7c4fcc44fa074344884d4c8dc0cac90746e5a8b56a1c29caf2d8af13e57b4c979bd121bd5a5048123ef123e2fa44cab3)
(k 7 10 0x2cca32124c94e870b32364263f05a48a720c4242ea0e3f6312353ace7aa113d4c50e21d324f54e2c454e926b92346e628fa1d161bc5897d66ad093a131b25a3fd164c8c184c7e9225a6bbfd1514e0b307439e64cc8c2a9823053210eff45c7c2843f90eff1022a8fe7b8f8b393c267a95))
(br 129
(br 141
(k 6 10 0x748870879aa54e91259dc151229254a2482ae478a54ba7f1d21425ccf5494c4ba1f74929254cc5132f20a439258e843d5c43a9b3798898a7aa4d0437c96769f)
(br 96
(k 7 9 0x266876b88793c3cff1271d2d7878b997949464e97fd944690e2e4a13690122ae91fe8ea85164d54108746c45154a9741023f12a7b4b841cec749ed4e1428b378a72223788d45ab4494dab924a469f488a2a21f4192a550f4f)
(br 105
(k 7 10 0x4c4d72560a7458db2f98c44282a19e93b285d226ae91415654f2f98c5450853cbe6225ea75cc7451e569b9054ed4e4f4950b15b8f67da0c644eeb29a859cbe3a12b5915a4492b431f6824bc59cec87b5e0b25)
(br 69
(k 6 9 0x870b121e234f16643c3ca79070f72b87b5c889318a89ba14959ee32ff1194960b1d0ab928992ac2b4a232a1e2a2ac2fa02512362213729e631114298c55fe29d49494524ba1f46543c063b2f)
(k 7 11 0x97c044bd0e7491982a9c88a3a9923a21ed782a5f251ae7fa22504829d2a78c8a4a24a12b42665f018e941474ab26a9792f8ea1c226866bc164a21ce91315590f2f102a492a99111438871d25f1bd334f1194494213287808b1569d24551949d2b4109f1fe5693beec655)))))
(br 149
(k 7 12 0xb113b4951229d4215573051f692a024dc9dc054246d72e9116202af4c8af0ded350c39ac69d95f019789f5894314149e1e57c05d20855cc7c3dc3e0ab32025c9622e60a35c1cd1241abc7f8af599ae8b74aa40baa1505192228ca021845996b043fd4e7ba687dc6474cd4938d749e1e35e3741444ea24f0f23288bfc459f71f55941445321528b585411fe530889fe3e99053c6c7d23f2d6b92d7f9ee0a95)
(br 154
(br 89
(k 6 9 0x11d49457a6697bec3ee5a848195e68757c9c4062a2be13231161548b3d89f1726f69c7c5393327b095c8a09e240963439292f21e0224e404a1849ed2b0f)
(k 7 10 0x11b04a9d2778d88dba55efb2024a9230fe99c7c6bc6dd28b1364052506f40a9dd221d011e29ba02e920b254491b1d31f1d2a711b829d21fe7b371d301508e928ca8a5a1d2fb8d8d491a3684cf482c95723a47d92384a5c809093ed468d0ee2871b47ca63da852a9f))
(k 7 10 0xf392c3d1f4b434d098fcec4263e49c969171f7991997d34849194960e4b527133252b6a19ee1f411723295a2131f51824f09a1c3dd243c508ca9929c4652240c965f1d20e12579c765e2241ec6513ed31ba04449094aa443da863e4b52525ea0a4b1d286799433dc261f05))))))
(br 96
(br 119
(k 7 11 0x98a772b0ff4a97208b7fa9e7556a8c1731b398a59ad2e51adc1f656424589f6365191b4ace62465664f0127b2b3592b48c919e67313343a5c445319eab31545abc21e3611981cf67648d190f24acac4aa562327d2843e96743cc5e71b398790e69523681a1e873d8832122c662f30ad21e569e67d3c856a027d20279cc4ca2970150a1d16a7087538871fc8b1172f50887a1c43d0e51c257223e7fa2d5aab)
(br 129
(k 7 10 0x4c5171d27e4784a9d315a7cac4fdae4ecd74ac943e916465fe2772549d1b07d1d52a45d3d1ea3106495725083e8d74ee4ae947adc74941163193e92a0fa791ae954c89311d97c6c87a361b495164aa7b10f69a2d0e12a7d23c8e94f6ba1c8c9022325b4a9ec21cda831229592f8e88725602739da9c519d22b4b91197fba6ca22c98a3a3a4a19a9dcbaab)
(br 124
(k 7 13 0xb3abce71b47c7991f6bc549588887d8aabde612f1105195e45ccd4f79c55af3d236116aba58f34765e23f090af79857bcc8b6bc567aa1049e128ea2b3b2931b1e63ecad5e5594e48c55d2c91a5c3fc43b5cab9bc5516ad0ea8ea5615e754ec8acad2a25a43a76af1eeab56810e974584aa5c43a8e969dc1daf25)
(k 6 9 0x13b115445ae45676a7037a0c939ac968fa809ce9a465354444b93b398f793d04ea445014c90124f19445e6af))))
(br 92
(br 105
(k 7 12 0x20a970f135c4ecab95a1e6b8ab21e3a6d9291d35c8ca3b3b2ac4667655a054f0303e94e37a1452503a784c64b0397a1e3a29c4949ea4b3542a1e1e0f1929ec87a1c4152b429bdaeb304395653cbc2ca8e3a2668710e21cab9ea161e2ad5aef)
(k 7 11 0x82878c94fb9a92b0f335ccc3ccd63d9f73f4b92546cfb51a7c1199fa36a39984667ea37daa4103052ad0a274f64cc3b93f3d90f2551acc748fb518832cc4b8533ecfe9f1d2a72361fc9f8ea8e7609d9ac943c93b1d0a34fc6d0e2321113c93a7b95a36a723288beca4c960b03))
(k 7 11 0x9d94e26b256bba474ab4a10ff47682989f429c7d8c8d774a04163254c4fa2ad42f911e53931256e91313a67725448e91319dac47b568a4a6e7cc24236739da9d424dc58c94f9105539053dc39ac5072b3ea7c0fa739b848ab4e912b1633b8c885989f4be2073b2ac448fb2b5395f14b8ea567307d8ea574f0e92c4a39ca3a504428fab195cec48b5e4ab3)))))
(br 130
(br 99
(br 92
(br 91
(k 7 11 0x1026b1ec408899e66b46c7b999bc4d91f4b90a1653b250a18e8977988ca4b0b46c3dc7d3f0911d12e1ad3f2d40879a033d42873164398f71f10b4f897799ad1ad1023e97a09665624b3f79913809012849ca044bb463a109859cc46da26b11f4b9ed3e7d)
(k 7 11 0x2362a6664ad1a13f352a53b7723623656236674d26669a563d9333ecd12be59a6854ce49b24cd18da142cc7d26d192263463ad3978bb2025d91d0b117a7a2622e1ae274f8eb4cde1f4789a31d07d54936bb8f84708e9c85992c2ca94fa8c399261cd3e24c9f239091398da56929f49d1a31d8580df337dc444fb4485222789a27b4681ed1ad13ec8c9f552f3))
(br 104
(br 91
(k 7 11 0x2564de361fd2f8f8911378da7cf38c80d66da6a5a8f27e96ace4b3b048d363e2343b9669126e6e11e9f3cc59a464b091494de361f4ac9748da65e623295d6c2347696d244ac84a5b0b399373712d85c069a26c2ea028f132408699cd22b392c744dd0b398d647d3713)
(k 7 13 0x1134051d11d4d913548a4c751369a6421e4b50f85abd1e40d2d0819b51f092064d9a621e4ee070b26cd34790b1512ac0d471d59c944288aa648f5784d91e23d3f3b10a51c4d531b09b34e12406271111e44d0a0fa9f23e324b6161374fe3a4fe770b5983ec4d52f3))
(br 80
(k 7 12 0x1769b26e8984daed3247c6c8e9092931d44d1a0af8acaca4a031d858fb11e8eccc4ed3347c2632f30a8c751b9ea320fe994244c90b46d1f468ee9222a506373b07f4c8af2831b3ec749d87f15d8e9ce16466067986b26e37099b8991e7590ea7d8983ec4c95a5e1acbb99c7602b7)
(br 74
(k 7 11 0x1fca92128d889091fc4b6762c6130b122d392a3c45d1f46676137018989f2442353ebb8d89f1a691404bb9289b2a48d88a8c34e4a15313878a92767f5da029911e7d91311b7da6745426324048dc6509213252127d8b19291380cb61625b09232b13c4426be8cc451a1f4fb26552f3)
(k 7 11 0x2dc5196e4bde6b311189939275224ed0921313798adce448903258ea3c899135183097d135b96102fd6e3a23e2739408f32762fa268f5890b1f2d32dc9da122073b426165bac487a122c56e3c4b169acc2c9f2146bb1764fadd0278a6e4a7d216899f61167dccd2b42c859331ef2b42d6f1d216264859f55253d335bc4d1e1179785bbdd0b9292579c756701)))))
(br 93
(br 142
(k 7 14 0x11246d42b72365cba4428d34c885172a34f844a8c26484a8d125c899509fc2e50a8d34d031713d2644be9220446e82a8a726d9eadd4228d7229a9cade320fe5c9366b35c789027d92c0c4fdd2428815181d292a026f4ccfd362865260ee969acc598851329b29253d0c4e6924cd099eadd42136f341e02f9)
(br 127
(k 6 9 0x8fa32b71125196e3dc44e90b74463e7d91f7481f4fb80c547dc667ea902365a549ee220458fb4d87aa5d24b496aa56f2b02dd433d8a8e916e548fb11958b726f110a73695d4252b3eba63303)
(br 132
(k 7 9 0x3cce924b0f1111767a2e442a851b1b069c961e1469b34e3eb311b16f258fbe45b84fd342049f3eba6322328d14946cdc9f93f3d8d8b144448a225d1f64b0311a1427f34e7a1a61eca1a3e7f4acf62317)
(br 107
(k 7 14 0x1fc3eba49911a3f889888509bd0a4c84e67a7f27a3eb4c4f6225190a8d4089ea863fc44184fea303f69a652b170088cd52a5d9bc6c1f56a1e31b2ec941ee224462e1b48b8c8d35464b5f3f8e945c52450cf69b1b1d216f639cc65259f834dd32b16da18993a47da6c961f03069cbe2e4b63e40c5bcb64af920647c80a4a4cc3d361730f41d252227b07d92a649fa0e4952b87ba5a6b3)
(br 157
(br 139
(k 6 9 0x53cbc509fc8c9529f119b19199fc7c548f22e63685080aa4fe4053e4648123e21cfaa95c88d9fc8dd0c78c7d2a59a8c284da4a9521f48fa55a699)
(k 7 12 0x2cc27ab75083ea85d279854cfe0f1502ccfb3f838448a7508fab70de4f54e27f413eba607191199f85c8e90da2ea854e4666692cd53e495f24948d24b4d0fe5496a1d3374fcf6071b13229b331375088d5cad5251f53e254b927e7d54841a8495495f226ca934d671f))
(k 6 8 0x3a51113634d0eb30fe4d91a9f22e2232d2353e154444ff1b34cba9514674a027889f3ec7d88aa42a4f32dc9a87d54ba62a2de322929f2a44f8e92ea5636af))))))
(br 104
(br 91
(br 142
(br 129
(k 5 8 0x4ac4c8ff23c7f2ed0c2ea7a34e574d05da8a932f1ae4251e9784dd0cd72ce7f25)
(br 141
(k 7 10 0x8f2446b82ecf49fbc50650cf622444cd73b9746ba769f359fc35906af1ae1ae7f4bcee0c235d253e16c84ab2a49844dcfb159fa8c479491245d4953e535371334557892a575f2576704f509093ecdcfe73)
(k 7 12 0x84a5a4ac35a7e663a4ab20c929d25b172509563581ecb23ac7d3641d367e9722a5b5499694f1d31f8484fc7e662770705b3089b4ba2b1f14d9687d8ac2e7ea30d622a9fc1e7627eff55855d2e5622a84a7d2b089358e941cfe16af11a11574a4b0b4f84fa043d91f42ce6915983dc1c5587d9dc7c74c2e7e47d2d45656d3)))
(br 150
(k 7 10 0x44495c7c2a63641c7d88d1492855a463e07348c7d2585c248d851ace4b3b07d59e021f51f798971fc3eabe571305db786b4f88911a4f84f449fc565412ea45a609e4f9f44f9ec8327e1ac614f9fc47e7e8d9dd4620c8586b27a255ed7)
(br 158
(k 7 11 0x11f44c8fcfc8f9544fa56d3106af0ff9f88344d2b5789f11e4452f4091f3eb5da715133163a4a671f4f9e70913b4ac5d418d32d5af0312f8c881a3c1e70942ace4a9592b3ce3ef702ecfcaf4193726e1ccafa38a31067fb1c2459d1fb18831f47f9bced3e09ba7ede8f9cc8fa8c8fa7e7f798832bc7f0d63b85a9f45d3f8b50b22fa7c5d4287f2bcdb4d04f9fcaf41cdc9f95e234855a88f2e96daf1b)
(br 70
(k 7 8 0x4bc7bc7c3ce6697a57112124bd2b7bc641ae5d8d8d340cf7137a2c6e2240c4293e4d5512ec6c7fbde336d04fa56f78f903256f78c826e6f091224fde6515194fcec6986b5186b0d6511b45d3fb5e374d)
(br 62
(k 7 10 0x13b27e7ba6627d13206d78dd044fe66455133de5e1ae5b1362bd063993f378d8852e657450d7979093de3e9592f1ef1f1a67bcae824cc89cacaf42425eff95bde335d1334dd018a9032bd2f8c93f1ee25e7eb98f95b20c2167eb913f2bd0628c734f93f7988328daf378d86bc6c8d9ef190858dc448d9a657c56574d)
(k 7 11 0x1093dc147416bc6c4791b1fe9dc0d094890b191224cd069587728dae80c541a6579ef5d2069faae859d90315942c6dae2448511e489cc4893350d0af384c949da264ccd74ad418a86995e5d266959ccf78c92b888b4cec85a76798b3a3c2481b5e4a24a81a0ca0a448cbcc819ef2b23241a56ff07f20c919b83ba06832448da7ef392c2469925819251dd118db5e9a6d))))))
(br 89
(br 105
(k 7 11 0x2ec746ba3a992120adcf50b0f455036bc448b86b9b6325365612b4f8856bc5d0f9e90f4ad3d28e3ae903dcb5ae8ec1c429034b67623f470f64790b0f84851a2c4c922518da871e253d3f819ec8393f8183795b3dcf61e856b8911227b2649ea3c78a8e3b25)
(k 7 10 0x11d0d783cfc8e93e1749f9fa8c7491583abc74c0c84bdc25a47517258788f25692ba60640d3f4249dcb4a4a0627c6f9fc75460ba8eba487a3c8ea8d5f0b0f7479d243cf7428f323d163ccd720637c75469b10e23d039d880c1d113a55ea9))
(br 92
(k 7 10 0x40d5240d1b3f884bcc43c9f35e5b114b8418bda7f2d445ae97699ec25da621e79d0c3dd1b469a65913d1a74d8db5d4e8527e8f896c051d3f87d0f125e2e1367f25e7f1d6991b083a3f439693526ea6d0e367f03dc7c8ba3e7f968851a45d8db4daea3)
(br 116
(k 6 8 0x12b125848af256d38a857cf48d8da7c8dbcc0d33ec4e829ea170f149494da1a74d2164d91369d04fa1b4539a49b0fad39e91b21e4dc5b8dcf51ad7)
(k 7 10 0x34c27d0f8d8545594dc6dae26ca19aea769a1423442cf54e34d011a6a7838579a71d2068db5c4d9a74d1a64ad5e45d0f40d2d6bc2e4a8f10744c4493647c963a44d1d4960213b1ed1b2d0ef2f226236929bc6c4b51b40d37256ba8c4749b3f90f4794b24a8ecfc0c27f5189b4bcb426e92bc536524f151c6dae11b42cdc8e87f8dd354ef3)))))
(br 105
(br 92
(k 7 10 0x15642c7b4bba44e63a2ae7a850fa10ee98e9aea31114287d5b853cf47d74c0c25697749469510f8b9110fae94b8959f56ea908bce4de95851a1c7486f42a04f18e8850853792f49442c750ee9878439e49d28c43e224750278a15aeb3)
(k 7 12 0x588b344c944593e49566548a758ba4164a09b606444b15986bac5f229ca909153acc2c481102b32a65618495c444fac488a7281819f6320fa9f2cca91413c6763c50959c951223e92c2d2b1061072b89aa44ad2585acc53913979139584887924412cb29d4f8db3b2571307dafa7ed792c0dd2b7))
(k 6 10 0x11b51a54358f124a6b5b89ace4f13d93f4b8fb45c184f19ac6d469f21eb30b34288d11726a3d8d71b4f9fdd227e8d93a7f5183da9c1e53e4ec956f03)))))
(br 142
(br 104
(br 116
(k 7 12 0x131524ee4ba361eab21ea713f8c95e235462128aa72236e28b0eb3f2371769c1c1ae4e1dd4e1dc8792e8d55bfc1060ec8d3fcfda6578af34c85a773f8382ad3d9fa5c3593220d56af0ada5e4626617277f816c6b848c14fe167f13f84a5c60a1242e7ea379adc698af22e7e9391949c9b8784da741de1642d1987a2c1be4ea3798a32bd0f216a5b4e0eb3)
(br 81
(br 121
(k 7 14 0x10b26cef11349cfe4051e24f016bad43f91949cee1dc8d9114064e7f6bb044951213f84cec899df1b3e8830aa348ba7713f3491a135026b0ba35a2452d4f27cef96a364067e7db684493c770738dbbc49e033f32877a0c2d9dd22b70849a61616e85c267e2167721c16e028f0ca6f93accaa93b8c9094451346859cd63bc6d6e26e9f2028f2033f8592727f0b46ddec7)
(br 128
(k 7 12 0x2de7e978c128c0c52e5b0b25e216b32de9a213034fe4a5690360cec26c93c2d8e25b0b1bd661f48d60a1c6093b24f0b5b885abc85a4e6f59a643bd191ae59d6cf61fcb50fec108f93ace762073f49e171708f2be1623d1a16349e873f0651864ab5115348c2c13f93f0b3035b897c0c24ab5a1c9ddeab)
(br 124
(k 6 12 0x9921cab1a71708d3588d2e88d308ad32832c442dcfb1541d1b1a7179b8f11568bad46996e3f9964a3b107969074696e8316e31c3eb051a11f55adde245cab5ac4c5a9132d556ef)
(k 7 11 0x21d8e8d91b1333f8ac2c8d95b938a6a4ab52e4a247d0b20e85a4eb943a2e2c71f49d570926e7785cd2e8644cd3226c74d42cda644d8f179c8b93be36f10b78488d11346b1cb726e5e2342692f25e9fc9536b3132b73785526c83478496be4db5c6ba12b713684ae4fe13255adc4ce124e8998db1ddf03))))
(br 137
(k 7 13 0xd321ef32367991b10796a5d5a10388a5c4bab5a6b90a14c8970ef5091a809391a72f78a163c5e68b03c4da871427f97a369b56b1c87a064b8fe2367f5389e9434b15a50cd51942d5e11af94050b21ef363845a5c4bd4e3fd2f0308d87d9c9fd42f969b048084b89b819f481a67013a81de36859cc9b15e4b9ad32106af34c3fc0d560d677c6de6b7)
(br 67
(br 96
(k 7 11 0x3dc0c7f23e234979988b9fe4e50c29cfe4451af38788ca4e8f4bc53d0c3da869791e8d81aac23e4eb391942d16af07b478d65090124ef33f8799f492a3280a3c79a86160fa3591ef946b1c41c83a2cc745df250d4b29ea193b2ad1f3d17253cbe06d3)
(k 7 12 0x25e230f40c81a0ed312ef324e426062ad2ead084956062b4f39389941da625e4cb4c8394b79c3d16464d32330b57acc819664046988cc2d5f25478914c8ef2347b21e26478974aab3798809e281c2c45a3481a6c85a06799fc2a878c7d273f927235235902ac0e825091b3d0d63f91a22dde43d034dcbd5ac7))
(br 151
(k 7 11 0x1a679ad4568f35a90334c809e67f60aac26d163e5a6b30f35991e22c9b568f940582c704c9fcd37c863a967f49e02af15e1fd322bd56b70fe5c87b29a8b116f35a8b18f99d9ec40c3fc058293202405e68b63869be445bfd5e1ac7fa02819ec1fcd6995b849de7192dc1ec4ca2df2d3598f318249cd32dcef8abfc469de0f33b94b3591f273fc046996e34cb716e7fa5c0d565d)
(k 7 9 0x2ac81a0263a3c9910934d2e22d6628481a358ead1f24fd5f264c708f469a6ab81b048d9f24cd2780825ed69912e20d5eab7fadc1fc6096a9755884a367f18284a5d6e22d6616eef464a1236939f243d1b88a358ef3))))))
(br 99
(br 128
(br 121
(k 7 11 0x15a1126b59c940f32559cac1de5ebb11e4cd421ef17425664bc8b4acbb23c649293f49e2e27ea384c2c52d2f5d91e22e84b054223c78a2c43a4e97aec9593fb5927a1a966b569fc93856966799e9275182c66fa7a66bb97bbc4fe164953344cf7958a128d76b7)
(br 151
(k 6 9 0x3bc5b8ad779f43bca21de7b3a8194f622d5aef43ccc778651ee6a95a9b2508b1ec50aecfe0febb5b88b1ec3daedde4fd031423c8bb32be5494da6459976142c113349d828f8c8458f760a3cff17)
(br 146
(k 6 11 0x47c5c1f8f65b8f926c2dcfab34c8ad2ce2e7915b9383f9de4dd0cad9de4da3e06047c5eb7271323d98247c0eb240e968710b11f278ba8c5191e1ac7b23cfe4d8752656ef7)
(k 7 10 0x11908ba3d470b10b519230de4ccadeeb722e22ead3045d9664d89b1ed5a993c881cf4918f7270fe85b050e1ec3e94f49e124cc0c4cc2c47c5d47431dea692344d153dd160eab799851adcbb1161e4f73dab49b1deb32267ba3d3311))))
(br 92
(k 6 9 0x1ee2dc46ccde66f0f6574439366d5695d217355187bc94929d56e28d134fc4696e790934696ef779bc45b9038898216ec1177117988cbcc28661a09021033d88bbd461a6a313d49676b73cdef09)
(br 86
(br 124
(k 7 11 0x79789832542422cfe444f1285363c511779d444cef9792f1de7da7889a34ef998a4c6c9ed0e12444910fec13c64a871374592792850cf62a14749123254f6121e28aa2e26f30f2899131433d25f271763d93711b78a10794dbc4fa27a26c7b196228707f21d761fc5f4d8f679a1a649293d27a89d449ed0cfe4f5131465d95145cbd1b50d1b17)
(br 120
(k 6 10 0x1df0316e779a7131469b8a33cc69cbe261a677cbc3fbceaa2dcef122d392d7443d03928ef20688c965e09db4cb725e9b92c0c40e4b117b8859a65b9ac69a168b24a4ca6e266d)
(k 7 9 0x8744d4222d8214689c2e62f325e45e361ec46a3ca360c0c1bd2551a263bc43c4c89a641e6be4cc96061ac7b2ba8b264a587f26eba81c95ee4f4f74dca7c4c89a7aef10b3be8a1e4f73fc95e7112920f6a4a44a17793752479c94888f348bbd46304a1494509834911b88bbc60942f39e88893579cdc9a861306ba81c95ef09)))
(br 80
(k 6 9 0x1168f1f28d83bdf32f5da6484889c0cf7424ea44cf72ed32b709323c87a4a267b843d24359173708f69c4df2c103050f15426924266e4bdde42c3fa4c6b29e60a2e26f3)
(br 68
(k 7 11 0x4cc0c77a16f31329abc43bd465b9e68b8a34cbe47b899be66e1e6b78989977c448ba124256e1e27ba2d338893326ea69377bc25e71910e49a76858f74c94b4ad0b1de174aa930f12ea2de61550b216ef5184ad5b7bc64789544c9463dd1e9b10351a5eef598990fef311179d2c7c89988cbc2393677a8d761e2752648886b51a267bbcd6f25)
(k 6 9 0xef5191145d25425e6b303dd02f192a2244d2511711425e68f05b9a6f9608519eeb378892a0424a81518b379bc4c18c8c13bc77bcc5190b79bc43cd6e1a70359be6627d))))))
(br 93
(br 116
(k 6 9 0x8da1227f23809ff3506f2be023cd07426324241be132743c495e628612838991466f80cfd3641da6b3)
(br 81
(k 7 12 0x1093fa24b909e378d73fc044053624a7f4487f5c8ff26c6f3e8870fed726cef031010fe774495af92023e9094052523e15725a19fd120df115c9011f4266f3399011572593a2480a1240509a690a88ae4eeef08bcdd494943cc04fe5b87f08a6b1e5de29a3ce226b21d1a10140cff9a9fc8d9e62269a1f50988bbd729f2024047d8c91f206809bd361cc40901429014c880cfc808cb27799bddeb3)
(br 151
(br 124
(k 7 11 0xb73cc990654ca6c42932b30873b96621c93ace4a22e4c9acd70f33b96c87136b380a244f44cc06c6598993044cbbc4c9830135845cf39ea9ca4a7a8b0ef8b9e6771a6b32ea842dcf61e250a64fe4d88b9fc81a6d0e1ae5088d359141ad1a4da1d163bc93a6d66ad)
(br 119
(k 6 10 0x2e4ad0da7d15a4ca8537142264fa452222660253acc1fd12040ad67e99c050a1127f4c8ab5b9ac509e21d453aac99888ad2cc8b88b559271433379cd454545818b393d26025d)
(k 7 10 0x13123292bc435e7e4d62a10e6ba366614285265030108bc9c2667e9b80acc22d1222d5a1433d10e284439f4db3153a9222cb32863ca244c8d3439f45b95a3e936f1928c11a646a149b5c83d9273b8de3048543a342b66a429fcb714f5696e1b4814ca6e0303)))
(br 67
(k 7 12 0x1727b1125cbcc8392746493a1f3579acc15a7f4f5e63cc7f10a9f80c5c4c9433e8991f64a1028511ac15c8939ed0703ea7d0a4c983438084c9823da8626e0f010992160e3d9f488836c448142982b91662867f2369b36ab67b032864b60e26de61fc469ec59a651210714f433ccf4488d747cf241e9620e799ea2c4dacd5af9)
(br 158
(br 53
(k 7 11 0x1728b91926d66f307b304993e8c120d421a64dacc3f9b55a444c15cc0c444813e9113cd72ef0f33f8f34f93b1e6b97794310a4dc1c3bc7f2e93f4d818ef1ec4cd0c77c1c9fa4ef359c044c832a65365983cc443cc04c15694341c60a1280bcd42f9)
(k 7 10 0x46e124260e166ad0b34c9f622ef23615ab3286a1848ad1327d88c0c265663bd038883f93f0327e5c95aef132b3a18ef1de59c24429370383c0426d322dc84c1d4241c4b8fe4dd0c8b2cd5af903ea347f49e2e26c88ae4ad0da7d7784b9274d916ad1278094ea17c83bc9c45bbc8aa6d66f3))
(k 5 7 0xb7142f3286839e6b3079a8459ab6922b64a41c5694259bce02f9))))))
(br 96
(br 124
(k 7 10 0x2dc458872cb4c5195e4588d2dcfa3dc9d21d1e53c042ac969153ca2cfe1496babcab46ab449e921e655adca72bec61178da0c930fe579ac5790945cfeab9b8398d61ac8f9cde6b70f73faacee1b4439568d06b1767a83a5e41d2f43b4d16a1)
(k 7 11 0x6bd251a85ab43f94ea146446a3283a1669ba4539ae23667012325c842d7247a8c4b8fe47aac3f88b6991934deea774a045691a4fca15383ba840eeb55c87710e8b50a35562364ecb623d56a714e25d72810875392f15713568ff29c8723d428b698146813ecec3e972509d480942990831dd7250aad6f03))
(br 105
(br 92
(k 6 10 0x51a0ee90ab8882ad4f1142878a5d5a27e97cecab5b888a1455add0303109888136872ad4f114284bc44f1568426225951bbc4d884adca71e26f42878ba43be2240d0f83a14789ee77a8d0eb3)
(k 7 10 0x45df3311f223c9f226ef0f298be6364bd134f60ea108f25f43569092ac9950911264fa1f44c956a1408a113d9ca86ab7c8819097bcec465257b9d2754f9251f33d1f32f28c3d87d2f94e2227d92bdc4253f83ba566b7))
(k 5 7 0xa31334b8ff45d469f13f1e6b751acc1fe2246cb34289f5684ecd47720546079519d56f03))))))
(br 138
(br 99
(br 137
(k 7 12 0x1f2752167ca444c89360c3c4bd32136995b8f94d583011f29a9414267634d32405351364d516f99ba1621268cd50b11a77a16a311b4bdde3be168b12f458a1688479b5329b43ab44c51242c96a3d2a5082635d57c2cef2ba40adca93e8ef12a5192b4c5170b568a153c285824c4a156c266a40446a24304d645a84358b645ab5f2f3)
(br 74
(br 132
(k 7 10 0x88cb49f13213677cf48d88aec3bd226888d4b5351de7dd047dd658211a9aa16fb25aef88ab41433560c0429e8d3be664667623280cd6ce1251f7493fc9c92c2cefac8c1284ef1434d183352668dc467af3)
(k 7 10 0x1325064a5690b6088d88bed01256888a94d5197d92585bcc495112b5e217656d045d95b1b282acb05f62b41ad5aaf06f346232d111359427db06020b392c2c5695e60a5b012022be4b1129a60a328083fb0501acbede7270ad15b1b12b4651ec181856d0442e828cb05f60af8c81cd5f1960bede73b))
(br 81
(br 86
(k 6 10 0x13126afb085bce628fd2427c6f81849cded112d57cd5f64ed277ccdc7c936524d1859a72525e2248723c9b93c0421c6f1f27b938a6a167b29e6f0d12c86f1952244a1e12ef)
(k 7 13 0x1f6bb166f3109223310ef3e5224f8f95d91925eef2dde72596898bcc7daed1a891314953e125a0bed095d854cc5191f325262ef799f43ecf93be5a1ac8f1f53ed112715eb322e3064e8f25e9b9e8929a27d8fb79c9e5a40d2f45c8495e60c9cfb01))
(br 67
(br 86
(k 7 11 0x4b460c049a9f33d26a7cd64495f21ecbb80cbc1e68b50896a12bb939fc9b8a0c94fb9d9415264e4453598949acc2c3ed31ad9114d4f99b879a2e928d212969091f71b508979b5329b2168d87b26e4e49d3322c93a6d0b0a1acc6e12ef)
(k 7 9 0x46a24d10a18da143be1e1deaf8087d5da648d91b4449a43dde2450934c9c8ef87abe4a0efa59f6af80a3c54877995662bc57d34578fe1f65b54cb498a35123bc4c8ef2eabd42f30ef3ea021de809f5a23cc22c7d79bbc45c0542c1))
(k 7 10 0x40480b44a149c5b88dc0cf9568ad60cec276939427f2228d34d5b17202599013055a49c9a93384a4f0150bcc5b982569f215af93ce4a24af3778778ad9acc45d879ab4c1a5c9e0207b2edf2495e624c8f2ec96ace03270599a7257ccecbb2f)))))
(br 93
(br 116
(k 7 11 0x3ed0120227b092b2fb25691c066a9f06f4d9a6284ad4d40f26f56a6e02b30699b4c13ea02174809424a9027dac9014c44dadc256b2d39784fa5eb725e9bb4e222775f0a13fcdd2f0813043f8baa19ed641024fadc9b9e8a156c066b031663c432acc952e8fb1f71116b4d3684dd014ae9af1444faa9)
(br 74
(br 86
(k 6 11 0xf11ae9389b1fe3ef9127578fefb3bc849f64f4fb2cd2b8888d34d827888b1ec84c7cb377cb478982938f16988fa5dde3c4fb47cb0a6a8fb5cff1708b9a8999396624eaf26a939fdf701)
(br 96
(k 7 11 0x7721d2b45e7b271f28b849e7b174052d2e9173e9fc1330123f179e8ff49c7f953849e66b2127fc7e5a4051925a3cc448b9014f5e7591279ea33413ebbc464fa12f7fd4d279688bc24bd9412ec0c1fc8797be67ad32127d9099d8fb057c9e12ef7987d4391f3eca135c4f4fe3cc043f9f66b8d38fd262e8d)
(k 7 10 0x34daf171533b0ee34cef9ed043bc448b28d808ef1a71750d345360211740a34ef2a67b1111a2867a212a14069a49cef9293d888a13c49ec4454a6a45d337785f3bc7f93c04baf324e77859c9c3fb5e2e49c91405117d91b1e245e22793e845ec33d4943be7b1124b0105d77a4612a3125404fa15e49cfea1a68549551e5df111524bcf3938b377c043ccfe0e67f69a867a99)))
(br 81
(k 7 12 0x3bca92cc7da2e27ea92622cbbd3610f2d27e54a6a938409bdde4d59c049284fa23311f688a9b014681f65d549de3be233109f7dc0449d667c888c243bc9ddf2596a244d88ca4b5d4f96609dc956e8cc0d1740898a071b1033f14d9fc05523c4c1233712825752d4f62260964799e280aa492a7a81779f430491378779bd66ad)
(br 67
(k 7 12 0x46426b3d428ca8d53883a5f033e481a65361ec8524e9959c045484f8d359cb48d2a4f64ca2469901549112a469952991527b08169b06067d1e280a929a9492361b45997a6c1e46d9ecd60640446880cbd368b7c8f34041bc5f3ca6d66ad)
(br 151
(k 7 12 0xb33e444531264c12b6073709b818ad7cc948184ca6d662cc9b1825bcb460a3426d66ad7cc045b87d4c9662344c9827d5088d1027d44bbc1329b2ce021672523512508b31325bc0c8b9e64cbbcfa26c4dc0c2cbbc819de4066a8b1a677936b3569e43bcb3989521533144834d3598c0c53be441ebaef5087f3bcb31319a8ff699de8b5683688914ea1779311fea135d1659cd429cb7509ae59be459aa6025d)
(br 158
(k 7 12 0x88a3498bbcb2265363e5176b8f359c042de821a65bc0c4c9e622a6e0def359bbe227d2362073b45e0e24ef979a845b9114da6a405f222259223377788b9df1122f354588b26d66ad051444c11e64ca04fa214c12dc4090a3bd329b10a4fd27798af4cace022649ba2c699014dacd5a1038da0e1672779d643ccad469a693c5c819f2832068bcdc6096e45e0e13f5f79c05426b)
(k 5 6 0xf95bc9479c04598a0a64f3779f4808594ddde3cd66ad)))))))
(br 96
(br 104
(br 86
(k 6 9 0xff089c04cb2d2843ed063f9013ed4625e518ba7f55c9c3f94628d133a55f0b0874591b10e8b57887519130ca4bcea8728d56ef1161fd5640c74d352e11784bbd46d3)
(br 62
(k 6 11 0x1f67c9fc6ba02a98f9958fb0477d9ff4d8c887d4d3f4ae164ac8da168322ca5a7a85a9a6b11687202a377abc959033e507418ff3e5ae3bcf91f2d751b4c74a2644ce928d0644c9da8e0228daeb7)
(k 7 10 0x4e52b16e519fe7db5d011fe808917488351934808d36ba54958d3878b73ecf96b8d720c958083e5432b43c5b9f624d17285f2d71f628cb76bc04bb3d0819e82adde97898d71de8f1a68590b77a0d4622c8314653a44ba1dc6ba2c89946830a355a449a2167791e7dabc22e9d974fed721e6bb4d2b2d)))
(br 74
(br 105
(k 5 7 0x3e53b1f32b29a3a62ead1f2d713d7ca1e1e55a5044be7af96ba9c7c83dd0517569aea3)
(k 7 12 0x658b9fc7da068ba344ace608b6b879b5ce956cd4fe46c4b8fe7b29a438a179a2ddea705554e4e15a6ba033b1ae3e91649df6f34691924e85d651112d9391af913b93a321f73b46c0453d1639911498749ae8d9a84688aa69ce4e28a93d36321263eba616f395846e1242cfa831e62b28092e56859cc9691e508751194f47ef33ea2c9e91b43d2b9690f3e8a6d2c25cad23809addeaf))
(br 119
(k 7 12 0x29c2aca32c8a6a7a5953c048590e405461e72b256831eca694d799013cd0e8b539f479a024065e08b79d74f93e8ab2264bd0e21d5e8b46a8410e9755842cfa8f149554ea875185050f0748c43bccacc2c23e7f1bec6a795e2aa591f499a6aa147d0f0926e4450743a5e23d1f51bfc7ca6a0ea3ed050e5053585c4d16ad)
(k 7 13 0x35c508d729d5a35cad1426ba3603350ad749af0b1aed30699f48d74a0435d1a09ab5e7a46ba421f3d2e91aa112b35eba7d2824f5412ca924bc98ba5139aab5a61433508b50a3474873508fab73b846ba43a5a63a56e7d40c0c5b9a609a3e9fc8d156b7808b734c26aaf45a341cd6e1aed345cf5421943f8439955657a355af9))))
(br 104
(br 91
(br 116
(k 5 8 0x93d34ad25e28c419523eabe7655623072928c8ad20da66b93784869b5e2303)
(k 7 12 0x156f92725355a2bd3e6bbfc91a669392b57c046992557895abe024aca6a5a910fead1fe7cb5d012ecbc35d019e83f92e6b245010fe48b5e5a35d013e4fa1327f25c35abc4f56c4c808418ef03405ae206d720c59c067a0b39d93e8113e6b86b40a0c9109faceaf3bd0658d4f4ed3e3e5ae226ab4ee0289968ef11b88a167ca769f27e7cb5c2074d9dc04faa3))
(br 89
(k 7 11 0x8f15269c4469c1c57ab448d1669881d04939a6f99290f2a48ba06d388cf4698559324395a264ad9db4e0640c96c9c8b15aaf80cbc2164d4965a34d3e4ecf940dae26c4391737c2cd35692f2a49fa5e27e5d25e7d9dc6497c9e02a31523ee7a10b458378e70b57845b5da65d2124595e698af34dae6da689b11657c2c45a6a8bb4d5ae9)
(k 6 9 0x14d77cf54e35ca727d0769a148094d928af24a77b4c5595e43cd7699765e8f0d33bcfa24aab809014d446e074d6ba8c34d2b1a69f0d3838d381b5e9ae9)))
(k 6 9 0x7cc9427cfb3108f3e4ef27e364f60ea10d727d35819032cc0a73536a7d42e906b9f483ba5523c5661425689f1b4fa790fa2847d409531313d9d92f4d5424d52f9892f4acd788ba60607b55a85f2b7)))))
(br 146
(br 86
(br 124
(br 91
(k 4 8 0xd131cb30694292e3f98e5dbccab)
(br 99
(k 7 11 0x4f2bc6f23c9d92f5d9538092d79a1c306b245e5e7b1373c9117b8889f743438f7286878488709184a2e6b212bb9d88b89843cecf31ec47d0ebb939fc23e7f4bc46e4e84d7c44de33b3c9411943f87e3d9e5329b0f388850d1b439fc4ed1b43b061210e8b26e26ef)
(k 7 9 0x28caf10a9b10e51887579091ef1335c578d155c9cfe46c43abc28e4eab77b048b85f818871bcaf599091ae84d0c2252b2720645d03a18609b64e873f88b10946d1653d2f81a1c4387937acd3622ef146d2d49c2cc241632737acddebb)))
(br 120
(k 7 12 0x18f1311e1a74950e77031432ccd769c5c3bcd183a1e5250f40d6206d5dc0cef09b87b1cd197887b1cd17bd345d98e1773b49c68b5c31cfe69c5e061769b2dc2e4d781966d3030ced76ef0b3a5b460e0c734537311a2d71a263c9e1e11f35cfe6996ed121ec789d046b86bc0d72206d75d84ad14a5c9c21d1e8fc4d8f11)
(br 128
(k 7 11 0x22c57a545795625546ef04d64e21e5f030faef36843c9c3ccd56648c9b10345cfe4dd0c84a4efb2cd2abb10b4bcf798a120fe42e834b4be4e22e85d14216efacc24598b323ea7274a8611e49893f2be4f419ab1c15e8777a4e859092172763881bdd6e1ee519fc60a1c1b5565b89b63a3c24e7f6092b579270a29b42d8e1327f2156e6ba18aca6b0914657cec28d0a43c9d66d1)
(br 132
(br 154
(k 6 10 0xc134460c4c31e221a5a22ad82f756434ceab10bb11344b1e2210a3fbdda23dcef608f48887521d6223c87287033bd8255459bcc31cfef7689942ee2258831def112c68679)
(k 7 13 0x9518e68bdc4a9a2345621a3037bd54688c73456231c5ba4ed17bcb43cc59a8658d2458982245e75d6389103ca2d8e5dac4184654ab05de0f63f90e85bbc428fe2458e21566f368d6442d2724e7f798f71273fbceba1a6f71841fccb53688651e44a9277b8b731c9589d5606255132864dc55d0d2a10b52c8e2ccdd4368d541658e689942ecfa10e7d598c726e59aee8679286a5a1689cb5df11))
(k 7 11 0x10b26d8f2d1175d81fd6f2d688bb1ec8792744e5b0b12d35adc8983c9ae4e7f63bcc85885b04c789a1e0de3daee4eef09f5b8d359835adc4ca6c89b4d8e11349ed2d112769acc52e26c79a8639fc89a4ed38bbdc7b93e2aa9ba78c134c9a86d97bde621a66f21c8f156304795dcbc1b51e3f869a6c7b2aeaaf79387d4c4699823ed547793663a1e263047934ca08f33d44daf03)))))
(br 124
(k 6 9 0x24e53c04bb09f1827545cfad30b32ad1726e93966f39687b9623dcb19da2e8f28c5396651bcd3ad1)
(br 116
(k 7 11 0x42cd7256d310f2ec60b5da62dc5b936d729abb3b8d32ec6988f26dae5dcd4699761a7316bd34db032164dc84d35761175366229c9b58c0da69f1762074169acc24ef343c879176bc0e7a0da9988f1fe4ef340c35e070ba6840e1612647c0e825910b47ac479a253ad1)
(k 7 10 0x2c4c10f7a68b128c9abdd3e2175f2ae1e29c7bd0c8593a52d273de9a8f146b379b44518779f5760f6478d751a743ccd71e66bcbe0e7bd35a2f11ee9e88f3684c96e51ab2bb40937172b30a735d829d9a8b3057a3cc14e9031fc8b2ecbc9d936579275996ef725a2168bd65414ea8da301))))
(k 6 9 0x17640ae4146ef5cb041ef4d41d3e14e519cc539358991377a5c1fd5659c9de6d108ba7c8ba12f368be468976478bb2e825eab68c4d4605d4e626d15b842e4e89b45e628c5183f99626d13e58301))))))))
(br 102
(br 88
(br 131
(br 93
(k 7 11 0x119232a11369f0a14093f170a121e9b3b9114950f43899133251faa12e53f0312e43a3222ca17e892d64811033b1164fc8c92ca45b4eb11415370d24a20525849094a519495fa4ed1724b5921290ca61aef)
(br 87
(k 7 11 0x8c9c60a07182c64ea1254d9f4a179892ae5191329b4f953211520ca9b9296a20c45a3c38a5288a6cea1029b10653aa41aefb4950228e75459c60b0d2328488c9d5fa129849d4b586840a3c5961a2e9027d92bbc51525889190eaa942e1a43c46d1e35ce3190fb4187545aa4908a396c2e0ad1)
(k 7 12 0x851ac2150b2a636732169710519d0f1f65a87143cde9786911496069b28e888fb26e1a4093e25a8dc1482a228d11b82a23196883a96b0d54a8c4b887905242852a486bf53f1b15281bece61df1b1111ff0554bed4621a7795a971dea34d891bbc479fe77a147fc144161a910b53e8f23f4ef42a7c495092470d7792340d0d7eab516a7)))
(br 75
(br 126
(k 7 10 0x92ab4157099aae482aa49288550888a127521e8490badcd436a6b2556885a56790f29fbec9aa0b095cb1c9aa4a0815dc9d1f496120a7a6a14758cbbc538a71c4ad9284588b63956ad0ee45a9d0a1c49392748eae9588b7fab4eb0d)
(br 136
(k 7 11 0x45cc718e31c82aa4e31910b4f9053cca7bed8eb91354f87142d3563ab42a51e20aa95383aa8d364b4ff14ef7414e23fcf72164dbc55b0d1164d88f29c95b5c3a88f9aaadfe1ae4cd57357d849d1e8fd1493937257988546435c6b956759a87faacd72be86711e6878c729e566ba34478b2388caa923e87a6e0ad1)
(br 121
(k 6 10 0x92c3d0b0b5688850d768ad67a2e4c7055a3cd738936d13be4b0906bc85425c91f2572149496a4a8124da305)
(k 7 10 0xfb3beb614f353bc53bfe7f0d17244d3f8687fcfe3305063871689df358487fc9d0b3bc345fe779f7350be3894e2eddf4386ab42ae4e5792726d359f89aa3c2b5567126dee23cad778c72ecd718ead15a6893ef717656bbe120ef56c3c4da6b0d788710d738936a3135107471032b43cd7388d14da3e0b25))))
(br 145
(k 7 12 0x222c70d78d8ef3e8ef50a7c4589f3be36a714268885a7cc73bcd19283be4a8da0c97a843aa6c9295e8da9e1a990ef1a2f708dc266a77a2d4e4d57621c9f0f1859de8b63ab487863ab44fae44dc94d1888d11372584bcc508874589aa84b94f90d0811f53eb92855e2a421d170d21a56857916ef9288b429b54e20c7d27c4185f4591b1459ba2d3ead0a7a2c87ad90d1166d42a858efd)
(br 152
(br 47
(k 7 12 0xe3351de49868a3e6b1b2b43bcd1a38ef34526f30ef4f94e26b1b3bc9786bc6e6afb47829d0a3a9e4b54c89b56c34459761332b5788ca3d8e2150d1f645c5d352bc479194d4ad45b1dee28ac718e22d56d179c442b4b92a65611650488a175d4ad3ead23d8e1f4b9778851d61a1c44fae42ad3e63ab66afd)
(k 7 11 0x9313e6bcd54e4cc6c9290331c1e4f7a1a369f9aab43bd260ca94a9a9392bcc49838a9e6a2d5250e250d953209393d9431d4253cd55b0d1192068d14e8cc350a0c72bd264d9947b90f81917799e64a29c08781a7cf2ad9ac443bcc71d6aa5064a13e45a844fab44d93e45aec3889f5c942af1ee8690d4395e2b4b94953eab15e4adee1430d8189f2b63608d3898c8da1cab87a9e6afd))
(k 7 11 0x1429f29c2568db460a4145094e4a5214d90538cbe1a0d7829c46bb464a990499af039284fa87354961224ea88ef94d944f9364991653cd61aad0b50d7498ab35d37258492b484409274949422d5663b460af32063fd164643fe6ea12e53e24a8c9524a53586bdc56a4a3fe324d52986a2d4e13eb94644fc943ac355e20aa11724ad069f2561bd3556a2c82a4d8efd)))))
(br 76
(br 93
(br 119
(br 127
(k 6 8 0x474286aa47d2a4758afd20e9793f41e530d12a26749508c526697a8642284c58e8ad31499a86522b454d1faa85da4a843386397b168315)
(br 64
(k 6 10 0x4949ea4b0912e2851d83bf4314f620e953144bd0790a86530d1555085acf58a0aa33a4ea19491f23e95051a4e892be4a7d1fa49eaaa10a17eb168315)
(k 7 11 0x494628c59892583bf498a4b0926249cf64a60f0d044a630341e4a4961249441c9750b15fa28219c83d65434916b62943218a8a705b3c94329869741f64a496061b5210a13696390c0e2a4549ea2af326238a43258481d5125694262d2424f15509b5fa4c521058e07314fe5e2b33f8dc761a6f)))
(br 74
(k 7 14 0x1fa84a1a7b24307212868fb1d3033f5121e4b50fe7b8383ee4e629fb418aa047883ccaf9098afb8aa1a4361246ca0c252b435fb2320e84890b15078a897c9c83b161a0849ed4329505faff12b7f9410d753e7a8d818484f33c6867ecf47d8f14268725314e91fa1fb4f0f2388f74578c364611b3d08d9ea4a6b1e67ec7c46a4afb3a4c58a8a198a8d11a62c5c878fe1e4be4fc0c4be0628b4378c360f11)
(br 99
(br 98
(k 6 9 0x11121a88bec0df318687b8888d46e2b0326221a518895d5268222a4b9748a9bc8aa049bc8d42fd2424d87325d4305)
(k 7 9 0x938f14c5fa7d1c4247253ea1a4552374a6c505317ea1a4c5418a8a6d547d915819fb4123af192a24434fd0f2a2c44889117ea1af13a898c45491e288c343f44b8f743789164a43448d543f4db418aab44344766efd428398e35f23679c9c8fa461366d8d88ed25310819bd04aafd8a89709ba4c560aa1))
(br 79
(br 98
(k 7 10 0x40c5495c144dc3446e0a7e8893a5fe4743d92f0526d247f9fa46c7ea06445fe678a881bf479a3690c151209a1fc732e9053096b33c860f37141435fa16b5981a2226c40a43594460b2511594925525318ea0a8892941481a3711868b513f74a22ff40c41cff308ab88c16425f)
(k 7 10 0x1153f44d9fb2523683892c4505a19fb0d0fa424fd539071b46122a51242446065f4dba48a91574826e43058689b3f64a8913d84a1a8290740d0d247094168645483c151a22a47d0782d2483a07374d91b0db2b4342e92b82915534ab4922a0df1581cddfaa1))
(br 69
(k 7 11 0x2fc8920686ab64a4243fe3b0d5a87f9b50724292a1a898289ba0f0546d444151227e83c151550891a22fb41dd2415250ff5f81882a231b41c78c8c88db61a9b06f3fd1156905097d3cde4ddff1550838c461afd20e88844a0437d260a475050b553d03154460644448dd250c1c0deb58aa2303106928be8a89b1f65f9fa0f05909074bc4be07294449ca5e0bf219fc161ac5)
(k 7 12 0x2227fa9c2b6227fa1c389125090a7f1422864e454a8a36a7285fa6f0e949458dfaa8cbca3c6cde1bc630df5388a6c3c505449154148acf5420fe505f71514244c158a1f48aba45aa0a8aa848a87f8283fafcb592a249fa0e1fe2ac581826a849288fc14b5a1a24418af3e8b54484d20d43273f442a4a8a9070b6bee433f82a6c8a8ea50d275a9c48a92e22454482c867e8197c715a84d20c7150b161a81))))))
(br 87
(br 138
(br 119
(k 7 11 0xd11a29348c3449ba853e22d5aff12a5684da12672369f2b54241cff68ca4929a2878ff48c1f49592c2c4492a50c6d3e1fe91a2c9b246145271b56d045684da37495090b46d0768c7405b4aa3c2064a7da08505267d2266248d42f3)
(br 104
(k 6 8 0x48d5afb028c45f67f90f27e0aa92462ad117fc9c8ea528892b48d411539ca57117d9134dd11253077fa0b0b)
(k 7 12 0x141127310f385911224a4a85fa1e7114a911415532b12a748957984fc1cfb27ef34d84452af39384fba42253f2520e4fd0717de69585c84254ad5491b111a5a769596e4e2b47d4c495a861682895ba4a4d05110da49a23312464085da492aa17e89b1cd2b1d44492a28495458a1254e6f32164dab5f6c712a988b5908ff3f5430d)))
(br 130
(k 7 11 0x4fd070ff8387ecaca193707a4a7ca4b1c42dae26c894f98f2507dcbd2546e7e3ed3b1f63893f4314ea911b4a6ae928879c6da53a6c28e6bc851d38a4b0b83c349290b26e3626695aa52e4ac90bed251f651c6e7e35c2d8d63887129cc743116a92426bc2e0ed1)
(br 146
(k 7 11 0x4abbc3be62fd2630d3a43e9024abc478b4431cef848ef18f0f78d348687eba66231cef12e29e470d7890724e91a1ef168c743ce1e85826d8e4a9236888148c4aa4ddf0f788ad52427cef44a04957ed0474923a98f7689079084fbdc50e4683bc61a50d0f1e63ccf138a5e5711)
(k 7 13 0x18e7791d4491118e77bc55a47441e8b1168883d54d10e2688f1959ff1d12e7887d344f12f83198f453c4e311869d4868fd1fa799f66b9a3112230d27a84895a433d346227e911256f18697e4643512484849e27e8a186ca49e9a225ef186c460e9523a13ea120e9509514783a6d3ee990856c245095b1d779313fc85c1c91a0e46e5628477a2483a86717fc761ab5))))
(br 95
(br 138
(br 99
(k 6 9 0x9f2468884e58b418da0c20b1321c7ea7d16a11f60fba09ec7ea2e4688ab4254549de85a0493aa8ef3f6722863aa3)
(br 81
(k 6 9 0x829de813fc22e428690d3fdde54ce44590277c742a4fa2a5d222e1a91081bf4ef13faca230ba7898c2e76435fe9f)
(k 7 10 0x10d0de20e12ef0832b4f22b6122b4b52a63627c10d52830a9316c2444ff21a12ab33c0c282fd425de20c5692fb19e429a5f3f1566711156c26067f27e3a9225688db160a0a0c8d533f435fa43428646fd0ad8dc25de2164a51d62a045a922475410db2956a4c2ad062ad22314a12253f5929e548c54f95b1181850bbc4cdfa97c0dfe8b)))
(br 145
(k 6 11 0xef1de7f0c53f53e0f6fd54bdc4250d152fd8d92618afd43446dfa86a122552588ab4f6c71fe236ad152f78891b868ad42e12514314be43b1cef2aa9510f0d12aa918e77a1a4aa85fa8b)
(br 152
(k 7 12 0x3152742c93a16d792c0c6386d50d270898ebbe060ee51c7616f10ef5a8ef2d52992c24848891272918a228da54d06360ab27cbe494db0315a4fb1c62aa6160ad3ad5428e07250eec58ebf47e8ea40d8a5a94792892c2c9791b7bb144be0628e36ef8ec34628c53dd3e2ac8b27e062baad638117033de4aad3161a09f2f9d48da0622c7b7bb155311)
(br 159
(k 7 10 0x338feab1d2568e9b187ea176ba78a3bf5ae8b0e250845c255a930f1424819fb4192a1a09f339ac931de7ea168b1d286a8e3a106671fc4f90b40a8c19e9e2f8c56ba2e0a89022e3ae985863c9cd725293c2dfa4f51d2528ec96120b57bd8d2142c285de49d0b142ef78c761a35c4852b4598ec511b90a170d1fa4858a388716bc960a7b)
(k 7 11 0xf746c49d5311084a549f51933458fb14262c1637211117d92582a123a44a953117bc5c49612ef1277492a1d311548f14249292b1156b1c3f64a4ad1713f25828a30a28b1253a5166d2062068dc1543490e951a063a11713f1ba4c14789d224e1ac8b819058da86931d0a8c0cef849e32520a929d228cc722d267fc869a89)))))
(br 99
(br 86
(br 136
(k 7 9 0x1453149ea569518a7dc94434f213e5fa287ba6c7da167b929412827b0f65162cc43c6167e98a106870f6315165f4f96f125254f29f24a514dc8c2f8859e4f1a287b116711fe4a3ed8a9709b8487db447da568315)
(br 145
(k 7 10 0x12b1527ec6cfb21ea7915435de212f73f485bc53e7b0717e886b14ef42c33ab228bf4be42486b150b0e2fd3bd0e3150b3be268b13f1df1b43dfa27efb8a915848ef24af10e94c4a2255e250bf65245509a686118a791e2750f14364a8a9b63a9b)
(k 7 11 0x10d2122fcc49292e23e62a62fd434be8b042e6268c74f223a4c61ac5494a2087a17312fbf509a091d43525789ec929298690927f0d45842cfb45d062a5d22a7d8929b48598a9f254f642c4ac24629de85c34858958dbf468a9a42e82acc55166f)))
(k 7 11 0x1ee9b030799f7456889ec8d2a0f6f33ec7bcf58b1112a0a33112e8587b14637410a09d6631162bf4628a20f64bb1495146230d083a091a14468841bf4f362d048d9f8338c5255e6344799dec541d04505064d9448d8dc5417c7120c90a231525d8a1ec90bcc2e9271b12b8ac45a305))
(br 90
(br 107
(k 7 10 0x20e81d1c4fc8c5355285bfc81c944860e26e06f11362853e5352a4f62e42c494fea30de9b81c243f93e4d89b9288b40c22e7e81a369f62c1441e0612b217f89fc6c4dc1c2469b38bc438bfe3a26c38aa225d0790b160b0d)
(k 6 9 0x82a2a8123b0d26c4555240d36e913e4269a43c9f3ce2a951022430d3a5fe98840c1429aff90ba52e1fe6727c4fd0245bce2ac510b78a2a1e71526292bc5098b9093c449cc4499ff158187fc761aad))
(br 85
(br 75
(k 6 9 0x3fda26b07492b88bfc9a20ad7929dc909118988192a3c3fe3a8893927f21829c43444fa7f217489f43622445f621e40a230d7e8389a24fcfb40c9447e428bc460a5f)
(k 7 12 0x88a1a7f22c88a1afd1fa22e2223529445d3032067ea1a8291d3f481a3b0d1163ccff054090d21a5263a47474c869b030818ea1af77f88b29e4f8a922e630305186bde227b0f226c8b97ca920a17c9b3cc0cce25e9da6f031a2869e43fc5d548888bb030bb0f6885f3cd024fd8c689263cd024bdff3f3f81ed3f4f44c90a2e27e0620cad27cf39f97d1715))
(k 5 5 0x222d1116222fd4ba7c7ea0e1cc9b28845bf52ea9)))))))
(br 70
(br 136
(br 92
(br 131
(k 5 5 0x21e51606a712a4fabc3d93e28a9f8b8a727e06bb)
(br 145
(k 5 7 0x3ecf327c7e9f653cac4f977170f628af38ba121e7457db1c13ef36394ed1)
(k 7 11 0x2ac5f94ea93444db1c8ba664cc45d8ae9a192724f178c827e6b094cd179e9351a3430d1559766722e68bce3e2147d94e688af3ec14c50ce57a565627c3d94f2b0f343c9f5594f5dc5c3ccfb5587b6bb46b6971458b88dbee6a3f48b829c266af34f9091bc57852e8f354dbed8e122a72ac33aa41e66a2acce9f1364f9560c655cd54e6d15643c7f539ee062ac6390f7986bd16067b0f753a15a331)))
(br 98
(k 7 12 0x21e2ef325425cf70bb22b033387b7b9862e2ecf740df608ac5de67daec899f627de73322ef722a3dc0d16137034c4275fe7da5da2ab26627e564cc2ee661c5170711574bee4220a798f345ccc79bed8eaf)
(br 104
(k 4 6 0x1eca320a8f12b43cf33da5453cf683)
(br 74
(k 7 11 0x91bec4f87fcacd73dafc31d2b79895bf495bec6b9f64acbef38a879c852b4b8f33ee0eaf0af3888b15efb1435395e71369214ad1723e7f92b579c483a3e8ba8d2e22e3ea8c57d4338a9cf6bb17e4ad5e127959469720707146539ed77191f64d452d4750de64fc1c838458e64fd3c39a9efb95c555ee9)
(k 6 9 0xbb1472072b5faa44ccf75f8bb8193e2bd8e31c7d54c64455f611e3ed0653c555e4f4918f7652067b8833dcd417e9e53e56266a7aa5ae7dc557ee9)))))
(br 130
(br 131
(k 6 10 0x50abc27c3cc715098a8b5785cccca707fa9d428b5dc840c54fd64815dc5c8d97211f475188dc750f23a87ad54ed1)
(br 126
(k 6 9 0x4fc63c24a6847496bf2be7e0bf99a2ca713b32bee2b490a7508ff16b3fd42bf81857a855222aa163c6429c5f94ea931cf64aca91f684b1d2eb9)
(k 7 11 0x1175353f4545498f1909fb5d6ad117e2fc9f518a71a2a30b9639762ecb9538a95f9ee9a284d11026898eb90bf35e3234512a39f8c5206548bb26755638bf152c72bd1ea18ac6c08b95d267e1529ad262a5257629315638af256908b54266a9f0fb4bb1d7245457a4c44840d262b351764555ec76293f27ca3226972e4277494845d54b1c9f88f92b47e7eb94baada2f3)))
(br 142
(br 116
(k 6 9 0x1723dd8aab1ee5f91541cc557a2c51a36285ee4555e2bc755c855c5d8a9f1fa2861222c8ac255e45c50c2572c710f13f4bbfd8ad1)
(br 126
(k 7 12 0x2fcaf778c72aaef84818f372883cec68dcdccebb0da554a2af09acdc9abbe6215d98a12efaa83d99692bf458bb26a5fc0c5187b1b5164d57618c6d57bbd4ea10c7848329312626d42c0c3293142bbd4eb9)
(k 7 10 0x98a2b030b581840d4eb90a35ab45e2149509a2ef84c6c45cef2bd422bd8a242243557788abbd5ea110a2433d5aae61203d9475553ad5a30708aabc3be2a5554984aed420b52167a3beab095c85ad2531628c709b84ad40f6b584aada2f3)))
(br 154
(br 126
(k 7 12 0x833eca798ba4455164dd497d9155391b43d0929c7b17653c8c5d95e2634f458af2edf62bd4f159e9493bc8fa368b246639df0929eaaa102bc9b8db1c6390e5fc0df63c455cc42d8ef578989b5771b5383fb1c9f84ae42a246d09a4aecaf38825c7b84aec379f6af1f6ab4088da937127a74ca4425767b5088b29de295)
(br 116
(br 132
(k 6 8 0xbf1510a1bce7f214aabc35e064f8d738844d2ef312e91a7c4b9127fb5da2b513129cbf35e0620cf3639210678dcc53eb9)
(k 7 11 0x1565c9af1742c818fb15eff0bf98c0d063fc1849b94e5198c0d3e44cc71f698a26af79c8499a067b9033ed8e08b9f73128aa4a70819eea74f9aea15f8f73fc95bed5f1915e5a84596aab22e314955a88b53a7c45d422ae9f917315ab5e06142bf08b19e06ab142389064aabc4a9562a41c48350b1c9557bcdf715))
(br 121
(k 7 12 0x4aad4d10ab68cc468a630b1211565d95e2be7ea49c52a12a779ed42136519134b93f1ed56b5689311ae2bc8b93e9755d5c35d120a2d1287214b8d72ae636d18e6b887b45567b5cc245245ad845a8fb5d95f214a8848957daec8481458e54a0c71255f6af50871252a10ef5a9f7614c58b15)
(k 6 10 0x11515e2d47b5d8d72e4bb43d4e2d42549f3be9aa314e5f97629d72851725f81cd42ef5d9ee120a15dc24988bf22ebb5098b030af6b8d751bee2b1b))))
(br 126
(k 6 8 0x14e5d88acc5527d3a441d4e2ec36afd0a0fb338aa849994e29d0ab90bb2bc9e9df0945502246bb2bde226684a2a6d1095d9ed4295)
(br 116
(k 6 8 0x1728510fa78ab8b90f40da2c520640d079088193f87aac87a9da2b521e7f85aa9c45abe0f2d1335796a2be0e266a122eab29c30ad60715)
(k 7 10 0x7b3bc4a87b509721ae2ae7ab568bcc50895578953456a4f5730704a98a68ad63622e95314d17984a98a29da2b5142233174a88ba54ef62aec629deaf83bc42048ba8606237033fd46142285deaf12a22f5f14f3fcf6ef50aec5d95ec5838951761755ea12662ae2e5ab15e715)))))))
(br 85
(br 136
(br 138
(k 7 12 0x3a429e8b8181945d95abdf611eaf1e71712b57bec2e8959af6d1076320679d3d028b6288f0a22e9c43ed1eaf68aa44f862853a9e9b9e66a8b18a6d819a2ad1762a490a570b07b96b141ee5a42cf335a78794f83caec29efb95abc27e7a3169e7b0fb9a9fa5798a97408e9344ea95)
(br 152
(k 6 10 0x31516434d140d45081a2cab353cab41b6061948586a443288f1c58aa910d48830a7c629033de6a8b206d1568d12fc8b83dc0da245b144ccf740df668ae55275)
(br 75
(k 7 11 0x344ad25668a1a11e38abe6a21a533450213f351f70d344ea95038aa48b3a88b4084d539389d48168b141af337d892c2d3e09f62a2ca7958a19254d5d27dae44cd0f829f643deec58b845c4c3fd1653cac789ef170af92c9e1a1337da0ab924e409f682b15a35b11f568b94f83ab15521f695a4b2d1ef191f63ee32754a8232ff3cd2a691d5a34d)
(k 6 9 0x125274c52e46287bcd52b4f8c549606ad17245c38a2d8aa918a5693ad10c550c85a4e8bc943fd165dcae5a1febb43d033dd278c92d4cc96d0c22e5b2b08b7bc64ea95))))
(br 130
(k 7 11 0x4595e40a8454b14292af508a96288b1fda2f31522ed19508912a572174f36898a0d1489764a152c50912053e54ae46297222da2f30a95f9a25089f1f6a934492a0572a39f9ec1c4c5409223444f9a227efb54ae54608fbed52b9038a056ad1798b907162972a97ea5c48854a2f3913e17552f30fb23e7fa2e92524fb40bf5421f681116a08af256677daa440899a1e9fd244e5f6a129289d0552f3629a315)
(br 64
(br 138
(k 7 11 0x21a4d60626aa10674fc99a7eaf50bee7292a8c0e2292715acd52a13f351f6af5092b22f1d1161c5615a96127e57ce5f73562bcc4a98a504fb50bf4629e67ea3a4b4578fb969032bcbb3ca54424fb5d8358cefb57a866ae9)
(k 7 11 0x1425ca171d1430918a24a9f5cbf4868c5749fa929093f43ee423cc9ea7cd78bba49c9fa74c343f53e5a90319ca321abb4a93b259a849612f317262ba462bf63a7b01ff1d38ad61a16af726a8ec243dd1d868b587bc64a2d45aa54d105acd52a26a7168838cd573097990b31414d7262c743ed095c909176533452b3574909474424f74a97335093c249fbed2a1770994c35fa97))
(br 142
(k 7 11 0x13150d5a7ec0c5698a315723a414661a0ab4569e674ae66a1d2b9484917fa7c17e917498a4c4f118426a51989c55a8b2168793124d438192f12f437f9d2425e6d102455a6d818912d4c5459151725698a5d0b97e891485d2ff4f88487f25dfe4fd1581ab5a269)
(k 6 11 0x3f50d062c650d7ea2c78a1ab51e67ec245692a8b8e915b0d5a8b984a4c3cce98ba123a56a9089578cd422b035692a3f5523a6423a522ff2068aa127883f9164bad5d2425e6d1)))))
(br 79
(br 130
(br 131
(k 7 11 0x42c9b869421fda2345212849ca4a8162845aa49b53ad41fc8db5cf6464fd1fb1b51ae41123ea6cce04a52168c2cfab922546af09b5a912205114857248486d64ff1745ca05424944cd732124a24240d65115cc5d8abb)
(br 138
(k 6 9 0x3ed049994e911192e82a4bb49798a49745797681176a77ea845aa22d1141345065f96a2a6222bd4117657ccdfa083578815acade6c5)
(br 75
(k 6 8 0x3143149d1f656b90af2ed422a58a13f3e9ed72fd16a2ee3e2264a6888fa56fd16a8f9354864b0b2a572f316a5481fd771f07d8fc2d72a3)
(br 68
(k 7 11 0x8c936bb42c6c8ca6a1443dcbb2bcc57fd06562e43d91b2168b33afc95abe7efd0498a145cad5e24b355dbcc7ea361199fc6c929070b5788cae576484928a2244ba4721a425722430992c2cfd1fa8daa57ea3)
(k 7 11 0x2d485a324da842fcaf29d42fd0af2ed4950893204549752562bcc538b568831d5283628c70fafd13a488bb3ec45723447d142bf2eca71175d917519090fad18dae632236d71f49d2441ae5d4895d0d3213eae64a16b0d1771907d20e1a68854a4572a316a35d8a31d72f31426289994f2b5cbf4429221f4812e64226ab94ec967e7b)))))
(br 136
(br 58
(k 7 10 0x6b26ca34aabc7e93617d37628869d2790ce3162e84a5d2abb041cc57e17e7d45e1a106bf74841b1da22164d8f65f4dc31cf68362aa481a36216a31e31b22b033dd7e4344ddeed15792b4c4d12468f96b46e6234656832163f936952d679a1628a8b26e463f62b3763ab48c8ff18af1958315e6345ef459194522ef7117a2c0c8da0684cd42a47979b46623447b26c8baee0eb9)
(br 64
(k 6 8 0xbb11574aa425d5e25d769522e455e63fc5dc1c57976f3968972bde223696a6ebb28b1485917628fd24a62bce464b5253160eb9)
(br 46
(k 6 10 0x216e914e91c357e91074c557ea910b928989e66a041cd4d13cc2c98a5aa98aab425d319a840e565d8f67f0f71910f79a070b92ae45687d5c88b1ec9714552c5)
(k 7 10 0xf6b94e92d25d5b3513a1149d5c87f2070b56c945d87956a14106a906b3ccd55b150f63cdfa15ef385883ae4319e6af20e9aaecf21097eb1c8c9fa434a385abd061767b919a69ed7e42c85ae4af1fabb4ba544ce6a4ce061bc5da4a27572518b85120e561ec86bf42fe2ef714f35cbb8b9a2f39181ecd141aa420d5ead8a8af2ee0ec5))))
(br 142
(br 64
(k 7 11 0x224a1146e91a27491250abc3a43fd079ba14fd22a42bbd42bb0e95787e9e66f25c7494445e0e799faa15db14272f33bd4242cef68877a4b073cd8ab50d1929fa1fb35216839d4298ff3da0e4bb15d2b9)
(k 7 13 0x13a315120fd3a4a33556d045a9125c9d32104ec95725abc474892c347eba57e62a445c96a20e7f3bd0b56b442327e9de892fd22484af3447e9d291628c55a87eba420cef4deaa4d5153f692749849a8c53f4a25184997c8330cc428c20e6274986164ddfa435def10a23c90b78878b1ca1a0eaf30b455a112ef41c55616484d184bcc1ed07688989a30b78ab44d62e84ba57275))
(br 64
(br 154
(k 7 11 0x5496b038a8b5212bb42c6c8581ed725ac96122545da5c8da4a8986868ce62aa3176858b503dcf542bb2e45d8d75c8b95ac96122549ea845d96ac58abcc14695578a15d84967e91c2572fd15e1e68b4257609784aed2a0a3031fe85abd8a3147517e62c5d524951712a46d2145cda4b88391c2572e9)
(k 7 10 0xb52e45a8a142cf43c89b42d725ac947982d67ac58389b12aef0af83b164af11462bc4a936778a12d58abb83c34929074d8af8592d62ba42555e0ce84a54a15d8b4c957225caf172510a945a858afd1de5d87e946af125779fabb4a877974bf1377e8f377aed421fa79a85523a45120e7e9e6a1628a124b0b2364943dd860e79b156b15))
(k 7 12 0x78aec1fb19434e91fa86b143f6467fa5576911461fa83c345fc64fa3f58a68aa4868f1628f36887f08b3c57f0b26cc574ad41df15292fd3a4c24348689acddfa51145a19099a883859377e986621070d0ff5ac55a220eef12691c2c98a92fd78ab4569d2b9)))))
(br 130
(k 7 10 0xff3f409164fda2a3090a261a509a20f651aa43fe866bb4572a71426291127ef323da24bc4dc944ecac4dcfc85a56899e6226f387a5d72c707ea454e0da63bf54231c25850c5daf3f143151ae8690b40875244d745a2546bf03cd522571b68a269a18a5cbcca39f8a304ade6fb54b144ae3651b462aaf)
(br 136
(k 7 11 0x95344f64bae4215a24d552a714626c78d35313d92e43cf721ef30ca62ae479a543da3c7b93123de6d154b1c2454e0e25c8d74a9ed461d486a6a510693da555abf06d1f67554862aa486a56951725487ecad2af318a4aa1a286f768ab6461d4116959c4a2fb18e35da2296a7bce569514e6884d55a513cc55d4b28cadf6a98a856c342563a9c4c556b441d43aab5161d5f6172fb79aa52eaf)
(br 142
(k 7 11 0x244890ef86a9c6893aaf14677874c5d8e68ae42254679ad45f8af236a7434579b5de2bda2ad15e15e51bbc51a1274b1cd15c879abca35a878bbc1454115e7e9def1448513c4e28b109212ff05f85bc55ed1569d4748a11431522e895189726c928754492ea35c88a93949512a35a83a5a2c5089519e6b51fa74ae55e81)
(k 7 10 0x5184ae4749fa3f47e9d23bca179c2572c708b5088ac5c7551afc8a8869d5155187da55fa25d1574885ba4fd1724ac244a8388bafb62c55e6af0d12e58e2d4b92545c92a3f9ec3f6367b8fd458fd42de2ad5f8953450928c4a972f33f4425de989e21ff154247bc35a2ad5783a47b212975cb1c2164e5df1551afc212f39181f572f33a52e12a6716a68a3ca38aabd0329)))))))))
(br 98
(br 76
(br 107
(br 130
(k 7 10 0x8d8f981a2c23b2140d360738dc1d3e20f214bad41850f45921224f9698879fa414baac27307398734f9a2136f981adc3791d5b90712e4767f032724ba0e4867f0d2da4863af94088917c8ec845faacb6ab22fc6f8ea85161fa810f6a14443ec852abb)
(br 126
(k 7 10 0x98c3d1b2225f9522ec893052b2b085902b73c92a27ca91318ea2289116c15fc0c2465220612b075d92f29a88358bb438bb22d7e3cca6621767b1165da249788c345b88b2ee3e16e7906322d772f12b2ec8b81afe3a1767fa4f318691f25454d2b22d772f17681afe22f9)
(br 134
(k 6 8 0x2556abb1770f10748d761a34d9389f2ecbf13e5fc4636fb11355835cac735b8a925576f915220e952b24aa7d6a17d212557644c839e56e4fc45d5c46e3a88a257f03)
(br 124
(k 7 11 0x11316e558955dc442ee2f270b6aecba3ec8498845afc3fade262de424ac2dcfb214c623031134455612b89c9c4dc0cbb5b8bb22d2717e344f30356c944584d97e4ec0c970bf81a2d5a0e64dc0d6e44c89a228b222485fed35585fc0cb6aab210ca20749484f22fd2150a042fe06839214bcbf88a2d771d)
(k 6 7 0xbf2a49513e79c5c43cfb236f39eb444b9768e81f5773d7dc8444c45982bf8e85da5c8992b073067b03)))))
(br 127
(br 93
(br 79
(k 7 13 0x2e8ef3ec848aa430513f8a86708aa0b3333d8c0c68d414fb3f90c1c9990326e4f52b23a46a0f37b1c8441412b4db1c86db333393d5151d26f0343c5b63a1ac8d9eccea207d9ea6f2169c4490a0a4863ae91318687ccce228a8a4c7450ca495a0e4f62b4110e4ac46c61c5531058fa473d1124cd2b7cc46a222a7ca55a6fd)
(k 7 12 0x11d4449797e22c552107948c341e67a1c46797a4226667438875fbe421c7d9e88ac149e90ef92222ebbdfa13f9ea572f41d0320e2ae5eef8e9153e44dcfcfd2769ea7f074461a810f618c699835921a9b1f4fe43a548aa0a3a5053386712b7ea1a7b5f9152221412ecf62a7ebe428c3486c150ea9))
(br 105
(k 6 8 0x9f09f88a2a2429b82aa40bb15548971371568ab42a495818fd455de12f8e95b156884c5ee89c75f22b4909f268c447cbf536ab)
(br 95
(k 6 8 0x152832442b44561686aa506305566708327cd610d41656a923a90834aa4869f3d90540c8ebe498c3556f7)
(br 91
(k 7 11 0x8e95d8690d4082ec5455c743cc34858c1959cda327020e571d0ce419f486a45024749991d93cac2b51d3591d416567d245a242ca893a13b4b3e9ad3e970fa304e61271d23a4560a74a443c9d2832d91d23a793a6161dc3cb455644c5aba450e3a794dc0c1f506136678e9054344d9571d40895c341229795c15a22467325c909238ea6d3ef7)
(k 7 9 0x68915869f220aa9214c18199c3e50d3b89d2153e3f51154bdc778b5cc47bc461a1e433bddf243c5d54886a3b0323a1e61b270f22ec55a27f23a45498c842d8cf0d1433f897c54cf3f87843d1d3c9fc3a64298a9e6899e0629b0d48481c7427cfe8907f25e678ebe5ee9b)))))
(br 137
(br 91
(k 6 10 0x6725c8d8f74dbe425cfa13a26e3b031370d48a0439860a363b1ee6b3f86b4b90542d221f31b40c889f2f74db443e4ef1f277a4e361de93859154bc3a63a88bdc33c141e63e2e31f4bcce56be536c7)
(k 7 10 0x3ecf444488b44faad1f25688a9f282a3d529b20a3e44bc167a3e43e53648c9748c450586844636f91f2971f23e62a4351548a2c91a2a445f29b56b1c31d068e893a36f9568c72223daa4fa31c8287b86aa522bf152222d1204feab))
(br 142
(br 77
(br 89
(k 7 11 0x8a9bc37a22b7a7ebb0793a5fa42e0ac71fa8293f4860ed3033d44979e4d37c9e72708125e74cfc4bd0249d25fa524a49a32f2929fba5e61bc5587397a0448a4e0b0f0f25647e86f17e5e79a48b5123051a27992c0c435232dc8120711929374352516e40e233111643d03488cf492688512242923399443d95b40e225b99cbef7)
(k 7 12 0xd10f7918f740c7bbe622c71218189f7cad443488b461e69886a429f085869f2817b8929dcd124a810ff1181aac86a0620b0313783c853e40d05639212d679a5e6f2428112543c45f2bb1f2434d13e63625e4bc90cfcc6f907cc6c488c33f829d290a7d763e4869f29f7b89149448bdc4be2a7c881344be7981890adaf93a48d9037cc14195f22fbdd8eb7))
(br 67
(k 7 11 0x5d19517151117ea5c8d91b4587cc54a163afc5152e43d824bdee698f718e7b8ef69c44f631d0f1fa82b4e164dc7ba1f5b105b5ccc444ca9121e7b90fa5bcc47e8a444d18aab516b31232468b117117c893bf4f91257cc458e2370541cf31fa4860f6b1fa90a1a7cc8c11b839e73d28a042675b495f3114f887bcc49e92fd063979e6127a8cbcc1408d330646f90819ec1456d257cc4566bb)
(br 89
(k 7 11 0x79873206a497c25e93277e9691dc86c9e5e791fa24e9313b2dadc31c8599e9e24c60c2e4f1181afc40a56a4a22204b74461af7131247498790f8384f96f3f27e69a4e87d25fa205497bba4a084bcfcd368892c0ea243443eb681a5f49b48931cc40cf64fe164597cef05)
(k 6 10 0x21a81afc418e9114f63dd1545b1c2fd163a58e3a4358bebf4faec7797e3460a20b0325c9320646cc740e0a749ce1620a1dd7f033bc748a6a0e8dc560ad12d9053a576b7))))
(br 77
(br 152
(k 7 11 0xf768a0711045976b3798e94bd1181c548896e4455a41d119ebe49292f494f24bc2ee5f1b7c86f16a7cadc53cbe46d0692c45ef0d1763c9d2444bb0f2b76390f17c3aa82a68932dc8b5d1261e56f49598b32ec599115da1cf716e43d6679868512cc8db1c8da46e93dd521fc8b34c2ce5ebb17646d2634c28aee2287103569e42de362cc1544d4f9534188bddf2fd)
(k 7 10 0x1251ef110ad88be42ed660a95dcfc79acc8db1df62ec8d8f29ea5ead7cc5481881444b72edf22365696f4128511638948e91e4f7a4a442ee2a87d051159bf4888599e490a229581859cbc3b98e5992b4d7d85baed3d0b33395a5b5772f7c8b70b7a689188acdef0d))
(k 7 11 0x4442ec74b1c1e4fab37985faa45facdf7150c15f9d2409de1763bcf6bf5493114421cbf3a4ca3cd1f42d0f3cca4a49de52cbf858919274b87d045f9ef1159bf45496e2a5762ecfb3bc3eea212efd3cd2c358fb3ccbc1ac7b88bdd662a4778f788acc3b9525252559d357f0d))))))
(br 70
(br 142
(br 104
(k 7 10 0x4db5c4d899a1e8744d2e137031134bc44e969888bccf91370363ab47f9ae488a6982732454246d3e1d2828791ae96899f4914b8971e46392ee94dadc3f881add6a43d27227033a582222d31e68b25dae40c74b4c889d2974d8f3222f922260b4c3a44ec4512444ff60c3c7c8f93fd83271827487793eff88a5d0eab)
(br 90
(k 6 9 0x12f3cd0711b0e307868af7cd448da0e50d2f41c4dc6e1a17e7bd348d93e57ab5f33115e2bc8509f2ad5e7109f389df4d5b8971765ca7c9b0ba22ce2af83c842ae0622c89d25f2c1)
(br 139
(k 6 9 0x22cd77cb04305d24b8e94fae45fa0a5c8bf4152210e42c1c3e50ef34faec0f960b1cbb4389f1165dbe5ae2b2bb116bf1e6acb1d22ad0f774915798f320a7bba47cb04963cdae10a4bba572ab)
(br 153
(k 7 12 0x15ef709595721889217ba0a257113dd0579a7c2bdd2888af445ee29ab70b757ba60ac71e6ef08acbc90a634d5b9822745c8b931a7cab88c0c11545a1d8e1aea110e79a7d760d65db5c4b9f56e30489b5c3cd167f8d322e22875585d956b72272f0c18ac6c8abcc4548a9c4839ea622ae6e08faf98cab89c455ef9)
(br 69
(k 7 12 0x103087919ee81be43e55b07050d25318a889a8457bddf2f30f341c83c855e40922e915e8391f44d077c92f25ebf81b04819031364395f157c815e55cbe2a81be5823dd03206bb1157c9eeaf0f943aae2215f15156f77487cb5c4393e77aec968ef8a95a6092921dd2af8383eb1c7c9aeab1ee444c1968ad0e2e94c5111f2c18aabc77a227caede74f)
(k 6 8 0x88abc41c5dc4488bcd5eef1d23cce91f2c1578f956b1c2450f748e9988af2ed038884b9774d15e5dc1c5dc44136af83ba6429f))))))
(br 130
(br 92
(k 6 10 0x9f2dc699175da0627e9b639ec96a6625af121e69c5d0331c43e568fa2e45c88bee5a9f74899a7d6e970b72ed3e2ee2f07)
(br 107
(k 6 8 0x688fab515f110459c53e2557614b969c4f957c1c4551b4f8f1455564541c4958acac1f62af957bcc2049f40d6a1f44fa444dc0da2b7)
(k 7 11 0xc741c1f62a4f915639157cbcc4f98eb71e23ec3c62b2b4f98ee90bf5a8799a5563a479878922c774c550720e1f5e6f9578689f41d315639a2915bc4c5797613eaf2ee0e12e2d60625da2ab10f4fabdd227c91102b5111097959769dc853e7d12e256973e8f748b456eff)))
(br 124
(br 62
(k 7 11 0xc144606bf226c718e44da24f8794dadc798f11f72183845a663cdf74588abc7989f5b8b714d959f7110c618e9a9d90622cfb6bb04a58a6a565628ac189849b046ba4f61267119ebcd5e05fcad37a6a7aaf1134f55e22daef112e4593325e99cf55f1111622d5e63b055b15)
(br 52
(k 7 11 0x5b97657c1c2ada3131032edaf170d17b8ff35e063fc5db5c558f335d164ae9625576af99c442bc4f55f331ae57bec3dd6e49d56d188822d5e4455733182b516e55b462735068c9cf75588f5787ba7c6bb456e09b68bdc2acc768c9d5b0d2260fb5d9a711305fe116ab22260ab5ae07149bcc58479c44c19eccc60ad421e2260bed5f15)
(br 152
(k 6 10 0x1ee9f95adcbb11155917156d117e8b56a1c5b899c45561771734486a6681a2d5ad720e8d9e640d1b1e55a2268d8f37b8f2b71163cab5a22ecad5aa6c44e0e888f313338ab5162b56aaf)
(k 7 11 0x9f2ec0e28b344ff56818c9f38bed768708b56a6c999139aa1a2dcad15ac1056a1e6622c4ab05f6718aabc99a6a1a227c9e1a2dc2bce22567b1104abed5ec18ab5c5f895b456e3044860e9f5d879aac4faed0e1a279aac56d0abb11144da2b74d88aa0ebb22a2ecd32668b88aac44c7968addae4445092ac117e4447992b15999073cc8722abf7d9c55f45))))
(br 136
(br 104
(k 6 9 0x14512eff2067ba6c07b7bcc536c71134bb5c4b8f77f91b40dae1ac6393e3a9e6f74dadc6998213187bfc4cd0f7fa5c7f9e7274387fa0687a5d362667da5daeab)
(br 125
(k 6 10 0xf330486a2c48e1a90a7c60b1c097306569520e8aa7d5e1829510d83a7d76ff12e459562ad7611595a1a9557a06d7055a5d3e5d857a56568b8c16394d09f74a5e6ab9)
(br 139
(k 5 7 0xbb12222d7e6387ba2cf355c4c22d3e3cd56d718e35c4386d79aed3e3cc4292e4fbdd56b9)
(k 7 12 0x85976af4ac3ce5a1febb2be429f40c5b879a7d761cca59e65b1e6bb57bbc5d84b982c72ae2640dae42c74bc4f728a869132546095a8777c1c899de44e6a12b2d95bcd5e8b1ae2ecab7f9720609271f62a9557bcc5f860abd2aff9583fd5e7d15e41d3eb990857bdc20c3dce998a2d5e4f572f36386b9729f05fb5d16ad1825caae0733))))
(br 154
(br 92
(k 4 5 0x3cc8184ba7df640de2e9)
(br 52
(k 6 8 0xaf1ae579514c47fb455a5447bcc426deed15bc342bde61f6af748e9b091715a74ad6622ac22ddeaf60c543a56a2dda22ddae1e674ad55ef1)
(k 7 11 0x115115569769b1a2568c18a9d2ff0ff8a856ad61a3a5f6af2360fb38d84c18a9e2d71e62ecb52bcd10fba88d768ab4788ff3dda2b78684d9ae57adc50c6c78bcc6395e2bdde176ef7fb062b4515a3cdae22aad4d87bba478a2af35787fa7c7f8d726e071517687874c2d0f579aef11365786b95e715b8579c47b97d1356c356a0ad5f9e678b5e2e09f7badc8735c2dcad7b87badde242c7b9e71374a6da331)))
(br 134
(k 6 7 0x1feb53ecd11423ed229890368cbc408e21ae4d9e60649c2ec0da2b705aaedfe344b52dcbb6b81773f38bed5f07)
(br 138
(k 7 13 0x13179a0eaf1235695657c4c81b5c25cbb21679a0eaf4f8838c179abdde3cd8e42c57a26f30ada26ef57c1d174f1e63be0e2b4ab2dc5696ed7819070ef5793e7d7fccc41c2ee0eff90913182ff0b73890260b5e06b517640cf313f076bc5c639077f8f3305ae46c4abcce91d283c84306361829524ee979b1d5efb)
(k 6 8 0x3ed071a25cc0c818ab68bfc2be0e27dff2d16e3455a35caf838f315f0707d798af3be0f4f20e26cd781ad44d8ad2ddae262ab87b467af1))))))))
(br 91
(br 124
(br 107
(k 6 9 0x1024493aaf142bb15e2acbb508af4f93b330795690740cf3207054ec944d892c9c82c0d3a27441d3e6b0f34993e4ecac4960e8aa0a9b579f4226a13f844cf6a126e0626d0729650c4d5ed1)
(br 87
(br 62
(k 6 9 0x415114ebccad09f274e644c82bcd262229d414b72b0834f9214a4f3415271b12b4b828ab53a27b154450546c2d69a9ea2282d2d3e6b1064166e20483a0b414564a44479a2b2524e8aab6269b)
(k 7 12 0x8aa0e89a84a6a2489a0a9d0a2a62176b28ea85061850220c1469a829ac82aecab44ccc828499b5561b45da69118e89724c3de9a79a24795692b414f34ec9420a5da690586899a37058e91d139989b423b2b46d065d5084b926710a27956b443f88f0d13063a79a4cf2474511e64d93a694492724a82a749593f0d126414d655c7502b5))
(br 77
(k 7 10 0x49c972ec7e9118e9134c4da569053cd3b251ee273136389d226ada0913141798f328bdd0515a799e64a7d0fa3cd053686d508f721b1b40d134544fbfd0a25c7b9131fef734a143198e81935289e55ad11769385d8638ecbe3623b032ecf21e60a49d1b40e2620655cd468c94f329a92c7442a7deeb5)
(k 7 10 0x24c359053dcc13da5c4cd2510346d33afc74c63dc92c6de682a744f863535422b486a3a9d27c40d2795976735a849ab4106857ba7c29b2b5093e736884f6228ea741ee067b87b4bab44b921818b523e517ba7cfaff))))
(br 130
(br 92
(k 7 11 0x2764b3f24a3ea5c819032742e93b929fc0de6b0c28395abd122be0e2040d6892764a13a7b99974574a24448a47cf742d0281861176427d4ba7c2447d4f93940d3a1e52d2748fa427d4bb1c4b809b2d40a5cde2829092b2430ba788ccfd030bb219da5cfab3)
(br 72
(k 7 10 0xaf2ccc707b25c9a5991363d04388fd445fe475138191363967330978e9ae25d3f1dc6ba7e1a12e8144c26e7ed7818976385359c9412e59934899ae6d9289fa6caf1f48ac748ea272d748af232a0d347d2530d04dcfe06505498dc74ead1)
(br 62
(k 6 8 0x494b30ff5d92e49492c855e9f0af2f888a5e26d10711ae81a049b8d7928e3214f857a7c40e269b12b7fa3a89a5da2b516663881b5e42227038892b3fcd72cc8992ec722624b3f6bc0d029d)
(br 107
(k 6 9 0x4942369d4088f1ec5353f3da749b8184ec0c3d9fc22b1b3591b3da053eb514226c3fa7c3d937035a88f0419762a83a84ac90746d4d8ea255ed1)
(k 7 10 0x2ed3e27d1d81ad44f94d50b44688d116a68c0cc7898b52844bb44929a2818ea6c4756a2843085f24c41e766b5aa0437925ac8176566f1212e9863a894f820d1d8aa858e11e4bcac9f0ea4f906a105daca244091525d42184752ba24e965062a5d44c75a2af)))))
(br 136
(br 104
(k 6 11 0x1fe15eab89849c8ed2c8eccd5eff3ccd64752d20eaf7487fa7c1461a3ce5a9b7ba243fd07136f75783cd36f7428578c72bd362bd2f132064bba47f91e4b840e4a9aa8a514dbdceaad)
(br 146
(k 6 11 0x1ee3bc9f40cf742889c0caf3dd5a4ecd43c55e2fe067bc34779ee2bcf79a881c4cbf3de1a15e892e4a69f642752266b8959de911eeb9969132bcd7869033de3a3bd033e893bcd3a81)
(k 7 10 0x7fc84b30d63a86b57976ef1ee959de908ef3f4f73a92713a3dd22c73bc2b5123dd3b351364d53a81799273f4f309f3ac841d52e48490d2cf357bbcfb411561ecab4e92b2e56644cb91e6af6389d2045cc84bf06b579fe5cbdd3f33)))
(br 142
(br 64
(k 6 9 0x3fc898d18d8ab97c0c35e067791352da3070b1abcc789bcc0f303688d71eeaf5ac347b921839fe15f073fda2e929231d03928558f3259789731c92972b37b971504971ee2e52eb31365cb1dd2fd)
(k 7 11 0xe93dcb30c17eb1c6096b03122ef166639de8196427c89a08b598983351224c56b0d03f92f57bfe2a24c304f244aac494f29b81893bfdd2d11221dc579eea10ef215a8899213cc0da218e59cbc77a06bf122638a4a4566f77e8f712e7baccc7093a7e977fb45d275))
(k 7 12 0xf321aaf3fc15f0b78a2a26c6896aaf09f2756ad786d643fe2a968d113eb5869030ff35d6b0d4e9a481ae47fa0621683d340f2d781ab442d232d78859a444d9423a4bf489bc7d7e81367981ad44851381b461a09727dfab91225ca7a2e65a40e1a206d718e99ae5fa6f20e7fa06206e98a92f206e97e9f48aa1a12315436264b5d2d107fa7cfa13ed7788898e2ff86ad50329)))))
(br 85
(br 124
(br 127
(k 6 8 0x4c48abec4752f938978f31d81b448e8bb0ad9eccdf62544bab49d68c444555a2d424ead2750ed18eb040d343a7cd78aa222863afd)
(br 107
(k 6 8 0x45d0d22625d762671345ab4828818a840cf434903159984ac551357bcc4551649413f0540a2e3efd0d18fa260ce7da55763ec89a247da555e44da622e8faec89b4c9ea3a7e91356ccd1711)
(br 87
(k 6 10 0x21a44d033921b2b4743dd2744cda8ec444488ebdd16fd142c12561de224f24a96b2708b509025ac762a49e222549d1823052627502b522e26f3)
(k 7 11 0x9d8889aa7583391338b84e66a88a5da23dc9aa233345ab47bbcc4fa668b9a23049d22868ab4f33066a34c8b89d68c9d261767bbccfd3050252c4b8c3274cc276668b15a4eb46231d13e8e8fb13ad1888d3205fa445131135abdde640cf724e7ba07133ec1e64e81b455a9b))))
(br 136
(br 104
(k 7 11 0xce8f15a449fc54b4cc11e60fe45933183274ebce3a1524e9830f09f5491d1ed3ad315a254ad2753e77a5dfe8704ac0cce224ad3f87495a752552d4b87b07b3aaa481ab5a64ea6c1c5a643d1634cfb4152ed70957f8957791d14d44a2a5d11d4ba75d23ed82af)
(br 69
(k 7 10 0x131304f312e60ab41d55a4e9031d1354366211e6521a691d486a42779763a535151a4754a84ba2a3f4f39897552af11e79895a5efb5d8fd415a62b4fd1520bb154abce6612b3d2b4174894abf444c161ed7)
(br 125
(k 6 9 0x2a4950bb45eb6609fa25c9f12e53d7695a6ae49582e656979989f29a60c850d12e60cad76ff24225d7620438a255ed7)
(k 7 11 0x4850d7b9a68525c1030f4b8974a8974fae44bb5c3693e534974552aaf1824b8f734cbb0895da7c82a5d722edaf1711d4492a15af74850d12a56c0d3625cd36b9354848ebbd0d12e1762a955789ea7d2b183032268e8ff47642870fd54890bfd2ed704adfe7ba3cf3548f7414f34aabe6617669b5e2e61))))
(br 130
(k 7 12 0x6896a9b05d2052eaf087a052ed71f613e4a85340c945089740bed7228459a06818e88b25c47d167da54459f6816b88fae5417fbf48c959958d18a8a9204d12762627c99a7e87aa50320687b45fe16625e2e810754b95957b463a13e4acfc4a8338ba610ff53e564767e8b94d02971a61e429a052eb35cba40ba8b5788aa0445accd18e857a7ca92cd72102564baf1257151a31d27e12b2b8aabdaef3)
(br 142
(k 7 11 0x7b9feb52848b91635d6a5084bbfda2ad1166889b2e5ee7fba4609473fcc235d16fd0ef40d267f8b2262f31fee99a81e64a27d6aad8687bacd036087998215eff74a2449d157f83ca6e06ad689a4819ee6093d11657bbd13798292c12e62e3049b68c3c90a26274b325c4eb044bae62ef706092f0f68bfdd213eb91822ccef29c94779ae43a2dfa81)
(k 7 10 0x89bcc6bab45c92d7fba43fca134426e073156c343ed5e2a47dc35ae7fbf40b9749767a226f33a65a86854a2c3f90b45493c355e49d0b40d7221b3f6bbedfa3cce912d8aa1b590d708b89c55e674982692e66a81)))))
(br 79
(br 142
(br 116
(k 7 10 0x4442792e31cc34134421ed33dc7b9a71734522b3090cdcfa45a4a2048b1fa82c9522bb1221a24552188a24ba1ff712e32b4d4449fe2968983b44d20bb339f49120e688de4ba7502af18e5797615e5dd04c222e4d4b9174893a1034148412f4182a42bb1e67e89782b1cfab9)
(br 130
(k 7 10 0x40a45672512e1173f46d6a25d664ec9d9bc5aa4a5455968d2d5e2d49f9ff5b242b949577070e217630d05125c4b32ed02292bb12614d02b34885d867579bc2ea2d422561ee67715cbf4256af35d42688d13e431d2b228a17c9a35937863ae438922af4991b2e4456567cabc7b90b4ad5eb316a3e5fa92aed02f3)
(br 95
(k 6 8 0x3dc284b5869f31b0b52861a1428b7cab44595a3fcf74290321d3a3bc28c0cf748c442829d2887ca74bb22ce235c8b508ae8bba49d522fd)
(br 123
(k 6 9 0x1f2a10ad2896a7cc945a8af2d5f31b3cc639f25c8ae92f2b3e55e174919444ac978ca0566fd0144f73310d488854dc95660a2ad1f2f35797311)
(k 7 11 0x9d05a9fc28abd5a4453a69142f913a3cd6a8120e8688da050d34622524a4a05fa2bcbb1165dccc1e8af2eca250c6df22370711b2eca28abcc87a665dbfc142ad2ee66f99e868c4434622f318efd07a4cd25344a21e6af50be696871f21765c9425aa04429422bd6af98383eaecaf2e62321)))))
(br 130
(br 127
(k 6 9 0x9eccd767b05dcce060bba0a24578ce971725d9ee56fd0298f6bb96a7e8192d4ae1ee9052df70d266d11374fdf721579194345cc857707)
(br 107
(k 7 10 0x11b04f4ba40c563603e9ed173f0458e76d40c6e0e256f10e31513f6882ed644a9a66a22cac8fb1540c6de6b50b53d8b52b240c1ce609d9f9ee0627e4fe06fd41d2eb92367d868a1b290931bd1168cb44fec2a7a864fedb2127e8d873a5c960e1f212639bee2b2b23612b1524c509128b95975e6af)
(br 92
(k 7 10 0x811bc59a7f251663dbec638bb4488faee7e2ed66f327e5d966e90bb2e9020952e902bb8bc1c4d90b3989d2d60619c1cdf7070fb40ba52e3ec878299be232b12b4fe164952b87ba442e4a2ce56f325292a43075789f96347e5a799fa4ccfd4b49d889ed8f4f)
(k 6 10 0x4543e907379f64cc7ca56638df253ece2fd0b32333f0cf15858d14fe3625ad183ba44fcb340838c54598831cce28122a8da5641e4a5dac82ea547da4a2048a9752b5916a929a66af3))))
(br 124
(br 107
(k 5 7 0xd31a683c844e916bf0fe21d2e2668723e3c62e44606bf45ab41c511798494e2954860eaf)
(k 7 12 0x10346c69a36870ad8d94115a5188bdc3de563ee2a88814623318d822d0e4a887254a7233dc2892a7bc6dfa030a7a285f65d4ac542547da764649666236f798c45e648d252361e65192d645664a9507d283339183ebc45192cf43ed432183abc2bcbb17e691d42ee668723e9594d4f666518883ed77218384cd5e5d97e6f115a09f5faff))
(br 136
(br 107
(k 6 8 0x11b34c1bc95bcd5e95069568d31f71b5487b5ccf46990e46c8b34cba5787b5cc847da0607b7d9fb1b22a44c0d16bf)
(br 127
(k 7 10 0x1331364ccf6d11a2ad25a9aa423a52152e5615b2b9990720f2145483ccdf63a40a2878aab5a2af0999edeebf0ea2892b9689594c90a56672567ba083dd04a69fa9e94441ce24d4f72d99896a668a99c1d65a86c1df6bb)
(br 92
(k 7 11 0x2541ecde9d29a7d0f62bcbb838b33e9d44e83cd5e6f1f68ba5d2a0a2bb2bcfa5d13d3dd2d8b8f73786d2a4fb3115e1e67db1cbb0f12e8faafa6879974a5a429abc4514e8bb40c3e9033dbc45798e1f576f39e891a56f120643945fa256fd1175dc1c484ce31cf631c3ea9abb74bee5b4f)
(k 7 11 0x15a34552870bb79a06e9056cd50d928a90a2ad68bdc3e93a5687d0de9d1eeada6a6a10738a54909f50d1eefd0b325deead3a90d27425cfaa90f33792e952e94b10efd3ccf70d13e868aa4bae91e6106f3748d17bab662af))))
(k 7 13 0x43425b157dba4ff1173ec8bbc45ac363679b5cb910b41d5e3ccad41dae17ead243078683ed5e951167fafdfa24b033f4ff2e5d24353d0711762af30fb4a91b9ebf47da0ee9063a7e81a9674bec14ca250d3dfab9057cf60e1215a95f073ce2a0955ac1e1a2a49fae5fad715e485762ee1a748145767d7ebfd0329)))))
(br 87
(br 130
(k 7 13 0x2cc12ad72469685a2c23b4b86a4252d1b7cc944fdaefb1224847dcfca3a7ea1a972d6ba3ad12364acde7d86391637cac4ad66639f3253ece2fd1128a95229f1563892c3c958812e9494ace31d598256571513d2e8e313475f2f315263895c3c48c75664548aa0c8aa363ea448ac75a2e90b322695a36f93e83cacc3e6264963a815a9074ac8aa3b0b46da28f)
(br 124
(br 121
(k 7 10 0x10724e8d91b49d2b1104d9f48b9e93f46ca5c9d2f9283c52b2512ab59582ed143e95a9ea97277dc542e93a4555a52d1b9284ae973d2831546c8d94f506564dc9cfa204c13c43c64a15b2b60c9d6a27a5d0f25a9f45aa2a4553d78ab51713)
(br 86
(k 7 10 0x49c95a5f1546c91a56898ff44e968d98c41d1b24e4d9394951ba5c4cfa2966b2fc7d9a25122644da2f138ca42d4fb93a364c5277885ac9c93c6cf15f89aa4b271275a935a0c6e26751167d888944a092f28c5483a26f1a58f1116c1117413ee3687)
(k 6 9 0xd18ec6c495aef125646e4a07591a0e8b0f29892b46de32538bf4448fa49c52e232b12b1b6891b0a240c7452e2653636755aa3c1d4d7a59458d91b93a2a4ad1b7e83a9f43ec756ac1)))
(br 136
(br 104
(k 5 8 0x90c7413b1d2b60eef2a6959de14b8ec1cc19082eab62aff0ad1d68a484951d5aefb)
(br 125
(k 5 7 0x2cc3a9e6a9242868753ce5673097514ea79a2c2cd0d56860bfe5679d2c90a1b1b)
(k 7 11 0x4ac4b5e6b30b279bbc4bc657e8ef8389a8e9256572d22677995e68b29a3a9e624ef39587524e95bcd663f424e9595bcd8e1663cd82951832115a4e52721c409749579bbcfa174c11dead12a89a56175def345d044ac8ac2dde4d444cd783c852b08ba39ae95c35e20a7a56963a4535121723e96d669593cac52e1e1674b93cd5e725)))
(k 7 11 0x2d4c13a47882ebee2af31e64f60e1fe4b5f6c141dd223c711743891e2e9f62a8694121695d3c8b13f7993f6bbedfa3ccad1a3070d1569213ee0f0d10f95a3646df642c63c6d7efd3aca44ad358aa0e182fd638912b4b517efd77a1a1d2ff09707688d141c68ab4a498e3bd7efd3a8c10b50e31577c1c14b25b460ee925e74916fd0574bab96385d3a656779161de5d5abcd031d))))
(br 89
(k 7 11 0x12f56ca4344ce752230f31c479113e4ce6390d1f6fd3bc3edfa7524a17f2b8bc452327083b045250760c2d2e21ead4592520a38c3c74a0a5f18e1c4608a72581afc5fbbd2216a671a211e7992c0cc74dc741054768292d2de656d2b339172d6063ec43e9e3a63afd0fb40e9e778339761f111d205d87ba507a7c152e23a81ba48b88512779a74df11067a7a3a88bf49084acfd33c3c4961ef3a7c158eb9)
(k 7 15 0x10f0f647c0cad1fe6b95a20454c1572222828e956b44688e93a88e9d5f23fd1d3460ab54db4c1d2834dc953be227ca0a3a4fd229368984dc448ac15a23a4969363cc305e66f4ec44fd06fa787b4bc1572c711d6087d916fd2063fc2368b43c748b8e68190345b5df2c150889a3b1b11b439176bbe460a3a888ff0fb3fb5df30320635cea21c3c62e0eb3f55e06d77ca2d5abf))))))))
(br 90
(br 92
(br 130
(br 70
(k 6 9 0xd112e5486bcd53e29c47e7e539ae9768bcc26a96aa6027892b40d2ee9040aee2e51c813fcd39083da9da307)
(br 79
(k 7 11 0x1212750b272710faa90951c66a859534d0d71c50b92a5c85acc4989d9a854a8cbb9f8f743cbb598174fa409c4a94bbcc13af19f9662167d26a690789fc719aa16549752ee90f6499fe204e24d83e8e2af0909cd5e8db5e1613b40aed5307)
(k 6 9 0x1dc9b10b34cba174d1a6a5469936b30d18e9e6890952a4ba474f340a5c5193f46cf641c2e90b8ea8c5392ef36889f9fe44a8ce922e50c7b909010fb1d68c1da693)))
(br 142
(br 70
(k 6 10 0x79a0e8114e3bc9f7984093ebb83c8429c35a5de652e0ed11213dd565fb0412ed1a18ab1572f1031fe3fd0d56d1608d1183210933c8bb038384bbbc1ad2ed127de701097a36d15692114e4bb45e6f1)
(k 7 10 0x1a2a33cc2fdde10160abda215ec1599d442a4a28c42b4e0e41c28cbf81d0d822bcef79917206a59a7073ce02811463bc3455a9b0b360a4cea25f0115e3fa249709738884a5ddef312128e86c140aac798519fc5797e933a90124a972cc388ef1c547071462ed3977897242bb38bcd029f))
(k 6 9 0x27c609a296a4ce90f39a85dc1c25e1ec19692d0daf380a040f794a5da224eab15a6ba5d822ee0e22691cbc4b95e34556c180880cd5d28d)))
(br 107
(br 130
(br 104
(br 91
(k 7 9 0x16f429e31b23692a570313628cff07f78c6c519424dc0cf73f12b4790211b84cf50a1378da7ca310328caf28a6cfb1515e50896a428d83d9c5019f9f5470714e4d87b29c9b81896a348da9da626d5e1dd3f40d4689)
(br 70
(k 6 10 0x3cc96ba4a30e969a0623ca727c8191f3da8e374d1e61fe671163da9c9f0f13daadd20ce3fd348fa36819ed473f0818f8878ff9fca52b23e89a1f2d74a5c4b847d1d4707)
(k 7 10 0x69a2ea31a634e2e7f89ac5616e90814d67ef30fe1c617070952153fb783fcfde21fc42c2e0e13d69a04424bb358ac6c2247b4944492f4322a44b4d4628c9f93697798891d44787b4a975d2ab13623c39a7c69a8e0e25a7126d2eb1)))
(br 105
(k 7 11 0x28c99133070b387a2a22a812c63683cf4a493f41e422c4b736890a65664844fadcb13e8692ac2ccba9920eb14ac941033f4f91e4d4ff204892cd462041dd36b18388d1213ecfc274ef071514e5021c4a790a256f0d22e217215b90f928475332183c041f53e254c20df1713e4688d3796f0d389252272d8089b1dc4ac1d62e9)
(k 7 12 0x9aba474abc2cd322cc508e28593246a2dd3030e92551a0f61ee168b4c91511a85a2d3f1b0f63f83dcd53e2068912a74a031546a8c4f93f0f68da7d4646ca381adc74836a8489254fe08986966994d82069246de246d3283a54095a89ec898d87fa560f0d13283c051a12140a242862a3a50d4484d9f4890a49b4fea19fc0d6ebb)))
(br 142
(br 128
(k 7 11 0x9779b44799469f09b8193e27c9b68adc4fd33798d14944cd3f49ce2f3558478ab3cd46d127c839e73f24a4ee0f035ba045191713f51b465e40cd1839131e4a3175e640c4bd170faf351b45828d12f9389b49cd39f8bb34d271a6939bc49d7669a062e2472f0af59bcc4594348cb75d94750d4b4fda70790927216bf05baee7e93cbe1a182b717f2513d44d2169c1e0699)
(br 120
(k 6 9 0x484ad156d109fc94995f8a36893d225312fd3f5bc0c4953246d4623446ab4408ad8f71b46a8da25f8990ce890674491a22546d11322f91213f1b3dafd6f0d)
(k 7 10 0x13969a7c5596ed1236839a61358dab451b051a4fc50b4cc12fc479464db456f033cc2fd21508ada4852532a19e9039288d2dcab14ef309f798b783c842de0625c55c9de73d14e8396e52c9726e92c9de6a368c244fe421a7132fca39c90f156d3978972ec4e936d328e0e2429908151adc484815bb4c4088d146b726662bf0a726ca35bb46070d)))
(br 88
(k 7 10 0x950e211a9779b4411a9768ba44f89d1b49aa54306527d818a324e4da5c47c0da213e4d84aa3d8226d0b4bc0dd20979a9365bc0de325135176ff748a72069b5b8b714e8523e6227c99136e92de463fd250ab2469b7f976e94b89716ea3136d30951dd36bb15e4b8b7518b75d89b69d360f0d)
(br 76
(k 7 10 0x41d0338a555af113181ba413b0374a03410909c4958192117ead7885d9a6262d33786d5bc0dd34d0ca599315689794731424e24252a1a50924b315f9232dca316644923788b322c93c24e2e9246213517f82f84133bfe429511242cfb3fc8215a20d25259889396f2578afe9b0d)
(br 70
(br 154
(k 7 11 0x14b44de649dd2d116e799d228d83010b09e31b3cc1e73d84b052a17e7da5f312063fd034252ac1568f31164252ac180822ca7a7ed39889560c0c4aadb0104f9c602255830974c5440d465f8a324efb17645547011151ed46f19785fcc468856cc57efb09b388891ed464abc6360aa84c04f112712e45cfc5194f1b78b45d30d)
(k 7 9 0xb728e4e27ef34bb443c5073cc40eb2c14a85fa7c7884b2bd82951e2a956883c5c2de624c5a660c0dd3152064c4d3344fb9789fa1f2f1026890338a8c2ed022ece2958384b897838d32b33f81b45d30d))
(k 7 10 0x11647b4456a1a3450d909464357e236d134dd29f01f62ad117e344fa26e4b030989e6070d47adc818b77885b9f62a28d0713eb7868346122de0246cb73ccc18acf42de022dcab3ce129d12a478714943dc6c8aa7292aad4613a6b13abf0e21c62a1c512a35bc366a81))))))
(br 87
(br 104
(br 88
(k 6 11 0x4fa1f250d38388f92be40ea53a4af921707479461f44792f2b0f917cfa9f1d56f0d14627c4bcad6e0e25ba7d0f83c144a8e24590d10f83c14fae9)
(br 91
(br 130
(k 6 9 0x4fc2e88da173f408613ac744750210b9fc341d67f1d4489b3ec04a68d64551e2967d23a894987d24a55a04754bcac12e8acac9dc1c2c2a0c566f1b14b83c2cfa9f)
(k 7 11 0x4b9093a89f28e7622651a25570d2122b47d8a84bbde1a4544fc250d40ca444c9726cef3e8779aca31fe77aad1213e7313e6b0d64fa8d2912e631013bcd647aad0213649c847fcbc44dfe839e280984536423fd0197c9ceb1d15a46e5a2b64a1e4810b69b9f4c60f72fa6e15a9326e267d9488911b236ef5190d7b9f69a1e48094d8ea2556f9))
(br 85
(k 5 8 0x1de85a0487c148ea56f91022128121677c7512495391131d7ca8c7c9012027ca3e3ac1112e9)
(br 79
(k 6 11 0x7f1ad1d4088b7fc143be361df1d04dcdf0b3ec160e0d71b04dd31a6c6dde7d7c9073ec9ca4b0b59a8c86a3a12a1e4958da6c3cbbc3a8d27f7cab40bb153c84dd27150e242e6e51174fae9)
(k 7 11 0x11528cc121a848c1085c550d89ab4eb290fa46c404fac131a52213250fac13a8227295364e779f47b89ac36267556be41e4ba0c72f409074848dcbcea1f4779a430a4e899d55a1137c8758098c80c2d8234c42636ef14d77c2c3eca5471d2028e91d8d91d928478fa44c7546225d305)))))
(br 105
(br 124
(k 6 11 0x4ac6d0120e95892964958da4c24ceaab24a0a140c347d9c87d2863a47455ce455c960246d3ea304fc952a2ab1d5090723b2580a644cd134ae021570144901434a694d3186b4cc7542b7)
(k 7 10 0x112a327282882a2602b711d82c1c41d150e98acae0a11574a34455d22360f0520a9980a544c44cc8e023a60a14739405053a62a9f20a74892a3b011d29291d80c1532b32021fe255011134da36ada0a662a0892cceaa32b4b1868469568f1078094299059a6d3289ab48d8932660e59a8e3aef))
(br 96
(k 7 10 0x1d279a033511598a4a74883c76030b2124243a66b1546901257154c842de70958a54454e99490942c52d2185c063a4051510b80c7532b311a2c64a2b49580856a0298a342569a998abbc779265b91311b1511a2128d96bcd2a1498eadd4212a2dc4aa34fb1501252a8d2dcfb2d0b7508b73ec76020eb351253e86b2ccfb3ac9c8491b22e3a0809f4a28b8aa355af9)
(k 7 11 0x12742d667cc944341d63aef4490149cef7ca8ce9080acc78bbcea4d43a913273bdf2ad07ca1b1d117015190d3bcf95690174a34458754ae4a74ac47c9de2544abe48ebbd4642d664147c9de50c74598f977c943e493c7502458fb42d6628e7fce531475df0d3a885accef25e4be2a92be42433f85c147790d2ccf99392797c760212631be48dbbc1de85c35e242c8dbbe2a8b093939de4552785acd5a99))))
(br 77
(br 105
(br 76
(k 7 13 0x40ca681c53e87d34da40d5b090db0117680be49484a95b41778e92555981a02405f240477ab52624a74c06460daa1255010f24aab5ff1512f47cb39e8849b64a74a030513e598da27cb340c49a12ef20e499fef9509030da97a26ef569031f32527e919f21b5217796681c1e031d)
(br 88
(k 5 6 0x2467fc350520a0eeff8683ece5f2a321a81a0a4360ee9)
(br 70
(k 7 11 0x1a31d10a8ea1243498c760613f317c90d828f921e8ec15a31b0f94152a0ef22c7738c761a07738c35293e66247490c16030722a5448391b3dd3f3186883c760220240e530d20229a479ae071d68ab486a0e13f43e631581868c3490c0c89a07019a8d14260ae9)
(k 7 12 0x43477ab4d11a23461a40dd215a9290780c0cef3463a7504790b1d404a221477a021a31d92a3ceaf911d8190f21a68c76364043bc760e43dd30523a475ee7c90f40e0a3e41c64a8688ac75a3058d8f71ef1d5683e8e268c15d29f12780a1e1e63a44c68c251d3a90934450e024bd13688b307f98c0cef206d134c755a415d2ab))))
(br 104
(br 91
(br 142
(k 6 11 0xf91053e53e3e5de0f92fcfd2f25eef25f0533c6c829fe9389ebbc4963f059fa5c3a8712863e65ead494f303077a243cdde7d34879cfc1c60677d351aa3)
(k 7 12 0x12e81ba489a125a52786bdc3dc4bbce128089487156e9af71ee81ab47ba7c7bc061a8d09392ef38493927e1ab11278486d1033cab64a12f3ec049f2263cab62a0cf1b0f7809143dd5a0c6f78096c2c4a38d9ef4d86be48193f23e92d361246d3f79a020fb152367cbdd3f05))
(k 7 10 0xe93ccad0e923b1b8284350af715a4a90d42c6df29f21e7983cc351d568ef0f9978f98d9bd4610f7fc343fe1a84cd487c15d28d1238784bc25e651ac4569d21f282a3dee4141f282a1612f74facc2067924282c24ea58844e6a226f93fc9c828978493f2ce3b0f7983a83fc9d033cc744d51d4ba340f27f9388ebfe06f9569133fc8488d4b509829057fc3ca38ff8792956c0dd2ab))
(br 91
(k 7 10 0x414b111a234839f64248c3195b338beff05f9fc1e1a9f07d2351d9f879162748f26f3fcda4551d4850521a92ac490a4ae94fc0c8094d4ee1a1470d4c884a1b1b13246d0790890c3501979e4a38e83ec3562ef0ad0ef50c3449c4ccfc31cbe3b0142886905a69019098c829b5121e258c34ad20a97c051af9)
(br 88
(k 5 7 0x10512a3ec94919fe3fc8d88b979bd321dd470d13540cda40cfa22c389f61ae9)
(br 76
(k 7 10 0x2130d41486a0b1d1523a4a914d84a561a24e8ecbd21255f221274c3450a031d4fc8c868f251880c35d215d0512f41e428087ccbd072bc352a43480c14951234a61ae94fbfc82a3a404e94fa0624236c548a91236a031d7791521281a031d4156620b253a4a320b1b0ff40516598448da59c75df2f868ad4c48d817e636d3be5f0d15b251fe24b2193846a2cb397c05f26f)
(k 6 9 0x4abe450a3a7fc148e8957c890bfe0b0720a2853d8ebcc3fe0ae910122a3fe1a4050d8e9c60e07184a547ca3a82c05e61bc95518404f2ef3e44ba555a8d))))))
(br 127
(br 62
(br 130
(k 6 8 0x74afc24286c1c58ba552bb21a435012ee0ed32062730d21a90c05a640ce925627e430112d52c40cfd4f0d5d89da667b0f71d13b4f9214bc044b838a5c1c6434d7b90117c8ea427b9fcada2b7)
(br 142
(k 7 10 0x90c1d76a729a98a0240cf960a8c3bc7c90b819dead3057e404ef69a4c34c85976ef50d4683a7c28e1640d0d3e4c12ec898932eb46523dc4793ad31ee5364e204609a2f981cac3445b7cd2cbb31890cc5010f65d8f75fc341c4efa6a5e89b44eab7)
(k 7 10 0x90ba50104fb4e6280be44842fd5a2b5315b8b760c0c27cba89b46522b46991ac115f80addf3150e2899d21c5137b844ca75ba043a64298a357e102b716e83a35760a93bc8d51afc8093ed313a4e5012d9313452ba6addf20d39c976b7246e941d630d)))
(br 52
(br 104
(k 6 11 0x23a6095a415d2a708d3f92e07729e5ea1c758240c9743c1c48d4bc35d2ab09f12e49893a064baad1aad8680ee9394d819fd568d27c568ad6988929cad81a4c89a5e3ab7)
(k 7 10 0x5bbe430606778a5a8c51aedf31d2544a8226064ac7b7badc1df1d4488ea26624e5f2a35fc342557641453c357ee91f247606434f93d8f95185568227e631509f98c35a61319f931819df1547447662f95d81de9723a7f55be582ad))
(br 93
(k 7 10 0x21a952849089f869017c9dea30994152a4f895475f2038cb53e9529e1a77c1c2061a1f3311055394628d330d44895a433d1de405f31d23a82932264e22669b0d50adc5892b828752c4449274aa661ae9)
(k 7 10 0x509d211d95be602b7296609d24f44064e81c3495c148194d95a164dca725c9fa5c756ed108d4488d7c89f3d8869ecf91f2868a6c36572711d50a624ed2b86c0d6e2631d1f3016090d415d2bf07122486886c2e3aa121a44e3a4fb444fa0a2a4d127e764749985c056ed3))))
(br 132
(br 57
(br 93
(k 7 11 0x7ca0e38a545092ab11f2534f377820512ef538f93bd42b70e24150a1c50d20a7d409d2494e95f877c1ce9599053bcf91df0720a8ea7af3242869f2b726ae95088148c4d5e6829ecb321a799212c64af90fe7791b074aa7c7c9de468a33a61a09f8ec84f93bc3a4fe27d6e77c3542435660ef389fc83cf48d1294083e6867f91c352a99)
(br 95
(k 6 9 0x434ef2863660a4c1431b7c9de3e4c112e06b716e3a51b010ef5188e9c60640d6e11b037492322a98cd43890574a344dd158190d495f2b722a29ab77cbbe369f)
(br 105
(k 6 9 0x40480c7423cef43e3658a9c11ed12863a26602b72461ee06346163e43890b68c14b12664a455313bc8ac14989254a87d475a24754210ab186be6362c4990e245d1f68a2a4952d59c15d29f)
(k 7 10 0x2024061677acc4754223a8f818f3405deb7040aaf0b519d2236ef14b878f9071a6c16369f23641e1e79ac54e284971de4b90346d4e40cef51c7428e3b0114646cc6b388dbe51d77bcc3e43ea5e960e2929ac7b999071ec2347da6a6ef907d51a7a1423ecde0b158da7d6ed1))))
(br 91
(k 7 12 0x434a11f2ad14b7b886c54f951a069f040c95018e9de7cb048687f23c4de2a3da7e0628417e369f7cb4c44cf75693e1e66b44d2e3cd46146f30be9f5894d2968da7cf37c88d9151ee3e46e6e9f23689bce0a28469a7c3d94b35a5c8a90512ef33884bbce0277a8e3ad1086a8417e7e8181858c348ea0a48d0753c853e1022249790c75debb)
(br 88
(k 5 7 0x23642dd2bf13b27a5f28c91ba53ed312a3a5074f946bb)
(k 7 11 0x1d5052aa1677accd11251033e64ac125818e4e77be55abf20e6088aa4eef51850d372871749d471d7c92582b4c7b9468590320a4c4e9496070b1f2ef5f91d41486a3a810a340bbd764951b22aa31a29288ab45d3051463453142a4af969a7c4044863b073a4ad1073e63a202ef3e62a93a8c263158d9d29f698519d29f2b57e4c490a022565307202f310186ab5768d))))
(k 7 11 0x8b845e0f018291d7c8ad41c45c04e9414f95384161ea758b4c858ef8e8a3304ad15aef7ca0a23a829f31b1f2ad1f2c146892a3cc158afc0c18190368c550d9492f2fc80d7cef20669c348d9033cd4240d293cd463cd2ed18e8ad20256c3456c944ec749595a284c13463b2915a928d18ebcdf21258dbe486a0616325405f2d311b4987740d462572d4bb460ab7)))))))
(br 86
(br 142
(br 70
(br 104
(k 7 10 0x2443da0e7f1563590e109438f3430f2f39aa5c41e8a41cea09f454887b2361e45d81c1c3ce6af93f896a6681c4c424eae94badc78a061e29b1e28b9186128af140cf628cf10b98890f89bcc88c0d2e2128d93d030971e697c9d0f357cb1c5590151843a8c1c50e97093a1d5649c79b5d46559a8e91d225d0343b1ca297249c7fa5d0343aaceac1)
(br 99
(br 138
(k 7 11 0x8490b98a4627aef889645090974879a2e63350c2116af11687508af6085bc0c3bd46899d2f348d244d9114392f0bf8da5e913048da97119b89ba84c1898f130421de62ec9b22e5ea19e822c998d9e69111f45b0692f9)
(br 154
(k 5 11 0x3e5111421fa8da5f313c8fd748e95793128435b050e8b1825cc5c5093d0aa22ba58309)
(br 66
(k 5 8 0x444749724391450922f921a7c942608fd4444be235d23697c34f94da2c7b9f21230d3e4df17)
(k 7 11 0x11181cc488a5c5f9d27b8e9798bb25d0f230a322c9b21d4212c631233e8df3b2648748be43f4e95098212f50ebb3111398c35e22e460a2c99888f91163a4c2fd0fd3a5099184f7ca847c8e984b04309323dce984c46aa750a1306122074f26f092475d889094467a12260c269210ef11de9111325ea1a9e8778c8c489e288a5e1b45))))
(br 79
(k 5 6 0x9aa2ae92e43e60619d1b8a87d206d70716bc5546116870714597d0abf)
(br 69
(br 96
(k 6 8 0x4c54935c42a2a9aba4454fa43c0453e6244eaa21d010ea42cc6ba21cb59ff15a4838afc5f17e9792fa7a1e6b03085508296878ad263e0a33f4f38ad25ae0873ad2442a86aaf9)
(br 95
(k 7 12 0x9ac0c851df230ef4357626687429ec35c9125eff13d2cc446bcd6060b27ed2446e92a14043e8b31177c54888a5bf51b25e8daec43c0d2246d421d46327e1c69681b5c81a1e6a29e91d5445c40cce57d3c55978878da842445550c048d91fa5c462af9)
(k 6 10 0x4cb5c1c5f29b0917f9366b83be1a8aa44af1f2d72ecbc5783cd2e9b42877c1e6e7906f4d6022024d66283cbe0644545203358690746c79a0f3d20f4b29253a0226613e9f3538cbdf287)))
(k 7 10 0xfe29c429c4f222a991af1729e5e2447145c8d917979bc4450147e2a9913d8aa9d0ebb15e1fe0635caf0a797a86875dafc3c6261227f29c3e88e44945869e57640c8090988aec3d9f246d498a86f10f092bd42156a346d03889657eef)))))
(br 76
(br 99
(br 138
(k 6 10 0xaf0af698b74da17130b716e50bf501136f1369a2e9045abc91918f92be22bf0d12eab21168dcf48dc9e461746d2067c9a25512f369962287)
(br 146
(k 7 10 0xa3310aa9106f4397ef12067c87968877a1c9b3e45993643b45e33d116899ee22cb35790d44c91bdc3cadd366104b9667cd2c7c9672f3c8598b337d650e404f12035912257d1d7f270795d8bf3dd2f44d163dcf61de8b081bbed67b11f3faec81c2d0e1de8b5794b296f710d7bd14938f7ae9277ccbc4be86a5c0d3711)
(k 7 12 0x1e2af26280927918793a56e1e6223a5e29b0f174857bc57e3e4879e6849fae924e49e4688afc459275da1ccb551d2344de8892b21684cdd131fa88d7484d24d102fba6b689c36463a469a17130c6874b8d10e978c34439a337142489a3491278692721da22bc9b3ac056745)))
(br 95
(br 138
(k 5 8 0x3f49f20657acc45a12ef0fd3be46176ef7f8915b9b4236ef49e4649dfe2456e4f480d2e22f9)
(k 7 10 0x446062ed0322de2d71e2af057c25de3e4849fe88bbd763bd0d236f97886bbc4368b7445662631145996075521a9187ea2d3e256fd3dd0340481a4f490b749e030d59d14818f940dfa40d09778d75b857c048185bc0df2f19e8f71debb2ba449437c89d59c0e222222bde2f9103498933be8e5b9b41263dbdd222227b5d90b57ace4f25))
(br 93
(br 89
(k 6 10 0x91a6c4d9f47b057be4de2ecbc2f8d33bd2e1e65d1e697a87230f98ac455e494455454964ef3145495154dcbcde790d33f5ae2248b5785f1bd36e90de12f7ca6e7a3cd5948e4e4562287)
(k 7 12 0x5262a869e41fc929e67a1fc5d1695764a7997897c8cff22b1143be48aa4a2571149e5e1fc889e226e2a799e8a1a4f2322aff4450e21c4450e9b10e1fe874dcf60626c8fc54868ba4dcbdde6d15e6b8a11f26f1a64347fa3e97a46f94dcf4d62bcd75148881fa6e7b154dcf274845091be5373d2a2979f286c450e8b))
(k 7 10 0x1d2af21e81a6c979d2d315e454af1e30f40d3615f010df0369cf440e1643d3626d0b579011af0369c444e878a028f698799e4873a52e43d0b22af925f0157c9c3e9ae2ea260fb257b92b4f85251e9135d66103979d3271ae1d32748b4c3e64e17479819e20f27d2462a7f0f23586b44cfa3a5229706b4b9013e64e25cf978893113789ac52cd64452f4d9e41ae0ee98aabda2b7))))
(br 58
(br 91
(k 7 11 0xb926d2f1a7133dc50afc7483e9edee5fa7c40d7eef0d769acc2749722602309421ac3c5ee835787b9d278a7d724bd133dc3a4c21860244cf73a5427d080c8dd3094db1c25e862bc8f26e5e26c8d95e931e241c99c4539b1a5e261e224e4e7f31c3e884c9d3f4da5dd2d1)
(br 79
(k 7 11 0xaf3a4185d2405464d49aa8c22cfe14c68d2e1711438859ac7ebdc85a8d5e3dce91a2308617b91b74cd421280985ee74c8c3e5233c9237b8f174c4536c7296819e2444859034dc0485bc58e68ae4819ee216b963877ae4d75181c62287103858a49f2717eb5d16bf)
(k 7 13 0x10e8b25caf0839e2af68ae4819a62aa8b3455e1162930f74b5c43d16872162027e9465e495eeaf59b04439ae0af31c95177c83e9727f1553ea8c8dabdde3dc4069685abd662bcd71f242a06789c4859fa4955550606c145afc10940c9e14cce4bacc3f88ba6a7ccb4e28b438d721d761766bc5c3e50b27efd6ba2d7e3bd7240d0f49c74a5c4bb5c4ba1c478e94b840e5f2743b043c4fe49ae5a2ab)))
(br 52
(br 79
(k 7 12 0x8aba47fbdc1faa325d039aae48093113643c04438973dca33a512459a896cc421e629ed05018a9111370142b1c4d5ee63892ce546055aa844cd49ac96829d112a30aa7981824a517ecc47fc047f88dc0dae31d0e40d571142afc2ccf20b32a9e6964b8a313b5b9e62ad1)
(br 91
(k 7 11 0x2ae22f717f4105fa464a8a9e429d253c97e29c81afcc6f917eef0ab84855a4e0623c2f90d47a45a6b311112e47c043da46661d3454553509123c97a2a2a9abce823dc8aba612c7115a089710141e2674c565a0f3499fc86ac674a5c8992774a44ca40ca2c9d1524e51606598ab8aa3c818af8aa6c59a5cf2d1)
(br 85
(k 7 11 0x3fc8e34d4e1a6a747b04bb10a30460a9e6abf1ee494fe554ff319113fd7610353cd4498c7255fbe42449728d7642484a8c48aec84c0d7eef24a478f940c819ee4bcd50e213035facc4452e10e910f29759843914488ff479547fc5582d1)
(k 7 10 0x2aa2885564aaf29df2c1135a08fd4d431a14a20aa5115e27606637c8af28c1664e2449e42c6c505130377afc1f34b1ef2b939033dcaf21e6a8587789f0314b4ad0b93abd7eb31454b48a1f44b95eb38a8a3103a2a5a972cccad1))))
(br 124
(br 91
(k 6 10 0x284c73443f95e4b98f133dc49522bf14223c91284fa538af245a21a27889135caf0fd4315a684bd22d10f248c96522443fb44bb35de65d)
(br 85
(k 6 9 0x933fd0a2aa1c22a92bf44fdaf3545afc5389aafc47d2f9aa1d16bb0f260b4425d0e12f1fd261b4857fa1d824d425e8b43bfd7603ddfb4b49d272510343cd57e45)
(k 7 10 0x49caf085aa942284ba0fd45a1ca714b81a4e51b5c7ea6aaf28b04778af3190322c779171b439271df158b891043d2de3254d48a26b0310392a74929fa77a443ea8c24f4b46e4aaf22a9291b7791b9aa2ca2bf14621c22cf27f10e21dfa206359f4d14d9458e4544598e1548b81a1c40d1624a7151b5d7e9f)))
(k 7 10 0x78a2abf115608c1225155fc0c46d034557eef0f740d7eb32069aa2ad1069bc64a31cd18a88b1ac22d7f0b17240dae511035c95e40dae63af831cbf81c947798e1e5a31518e2757e2fcf3354389aae49aa2ac779a7c4560649515778a58ef40d772586881a2cbb3045db5cb99a8c12e5a2ab))))))
(br 138
(br 70
(br 99
(br 132
(k 7 10 0x9521b291e65086b1d28b1e674916af60cd4a4a9a5b9e615e4d891d550f1b0fef3508a48bf4dc87aac6cf34888da1c3d9558dafc35a763bde64d48ea311b5fa2643a2d82f9137519374a93123e988f9aacdd7e2544acddd204ca563e8da6c3ee3e55e3699a1e7b11)
(k 7 9 0x21686ca460c444c91b86be41071bacbec7c935445164c9355644de6b3126f117da6c69916998f3a7879a2e6a1f49912f77a6a8b7cc4c1d311309f216c9b4cc4dbe4fa12a9b4c84deab1143486a167c8a13a66b1326b31458519820e35993be4b09d260ca44de6b3126e4cd37a2c45f6af))
(br 95
(br 87
(k 6 9 0xfd42d3507dcd60215622950fd406467f87dcc47d917019a90b3ec85cae22a9060a028b4266a2aac146e520b35527a7d88bbc122bb46d4e2ed1b8492746ca324df62272b2af231fe89cbc84c6d16f9)
(br 107
(k 7 10 0x2aa848b916c11f62af5f22f4945cc48d94222d83091173ed096093e548fd2af031fb5921aff11b17cc2425833545ca44f9334588b4cc4abee568b822e13374ac45cce07110ce45cfb3f9173ed463ec88c257629a4ad37aba5e40e235f1fe9a91f7ed2516f9)
(k 7 11 0x2621dea186953291de153037fc443fd164dc4dd2f45bfe2228c7fa2d420f27f2267fa2d82f90ff426061de4ac24fe2129522280aa57640c8dbe53512f7c89aa23314be062033599bfc4d47c8439aa863623e91be41954274cd58240c994ce230945a1c7f8849ff55525f28892926ef914f819de7cc4486a067cc4c94a924c5498192f8692f7cbfd160a3859768da0c7fa2c2ee465ba228988b7f9ed5291)))
(br 93
(br 74
(k 6 8 0x88901869117dabc538fb6084cc34fb8084cc7cfb88bfc3e4ff538aca2d82564a77882aa2c978699ea9e22d72b2919fe1f7358094b1de47ce33d88838a2c872bd8309)
(br 84
(k 6 7 0xaf0a77f95e7f1ec0fa78a227f6ba8c222896b87dbe4262517dcd55e2069acc47c93181c449ac05fe87)
(k 7 11 0x26cd7109244e2790af3fd3253cbc47cfb9392f6b84f6231f848913049ec447dc05fe87053a4488a527d7f89b2bc4061a3ebfc245fe88964f210788c2448a22ff51bbc6b8ff0634b8de9b35c7cabc4f6229acdcf21de9a901869f2ff2bc09e71868a71c5f2d79784be23034349795f849334bdfef913d8894542457cc4e21e60235c6b60cd50e8b)))
(k 7 12 0x84ba41f5d2a915e212af7c83e4a7cd4445f23a66b0926a5551f7cbfd0eab0a39a84f26e7f7cb5c889099a8a5cdd091377da5ed706350aaa6bc4df2af45811b8bc245551b5c3bcc2458f97d845b5cef84abd2ac1))))
(br 76
(br 95
(k 7 10 0x1de8198c77aecc715263c4c0daef2a576ff18e1de7ccf51642c8dbbc40d2a7c95577c46120637ca0650552bb1524bd112e8a93be9a8b7fa1c126b781976091c9cf6bb5988da0c7b0f67faed522cc831de282aac8c84c464e7b63888bbc77a17131fa435deff45a44499113192b4a98e48d6622291acc7fbe491b1dfa254c72ce163c485c443f91723116ff548bb24c3feae8b10949c6ddeaf)
(br 99
(k 7 10 0xb645abc979a68da120cb0988845c8c22c6f59d6423c8b59c455e9529a8d89128511848a6c8c80a4e84c45362dd4d12b3fc455ee92163be1293885bec236efa0c248dc9cba49c3a64f099188bc9c98966af12a254efa086d1f255aa85d32c26228710b10b459768243416d0ba0976b224a74a5e9b27a859a68b918830711b6ca3aa6d6f13)
(br 93
(k 7 11 0x2cc2cd0f4b16677cbce916e888549664bdf3231df112de4e9b10d77888a469b21d160e937a232734cef5992313677c452b092221fb232de1a1272ed64698f34064f23445663c495222e921d5224f412dc5992b117788da470916e9e8a197c9df2af12f2e94d202877c8674049ec0c504baef3690d1faf91de839e4405f28685d77cbc7e880cbdf286a1d1614d504a287549010efaac452aff)
(k 7 10 0x4444b9a72721649d0b499279189b34ca5c2c80c9e22af0f94065e748e94d86b1f2889e5fe46c4a5418d9fcb1a5e2644ce91d23ca6c495e27f94b49df242e26506026b57835b44599521ac81c4da27d15244c85ba4789137fa026b68abda6b7))))
(br 124
(br 91
(k 7 9 0x15ed12fc2bda2ff15e5db5c4b8d18d98e0f23eb455f13109638972bda247cd727a11eaf2ae6ad13c89ab46266925e5f91b1ec8d9f626284d11a2319e691848d12edfe142bb12247926d15787f2bc48aedae5d)
(br 85
(k 6 9 0x4d52726a1de7584888c9d221f66312e4892743b4448a2dfec11353be12444888e250cd5ae3f453a449e9f6539a47d94e3f516877faec22dfe93a122ec7fa6a8b6b8fd3bd22bf)
(k 7 13 0x2bc4bd5f270a36b95e26e97a56d77e8b31f646cfba0abe4ec1050636488fb130c1142609d64ed71f68dc24fe244d751850cd509206ff075818559ab5d1610e94c9c8dbbc9aa4e779442a8fa7557afc5787da1ca31424dc258e3bcff1351fa9ac0d1624a7151b5d7e9f)))
(br 136
(br 58
(k 7 11 0x22c74c24af0a3255ae57b0440dae2cc8dbbd5ebf0f23a474c244aa96af6384cd164cd1b51b5d7e9f0ef609760c12fe6f0317eef10ed17f8809e5362543c53345afcd16baac2bc9b6888f1a29b97881b5d7e10368b5c8198e68c25d2b7)
(k 7 11 0xa911e4b8794d879558a0b5caf498b331caf43b445d98e28dde3695221ca33a5a22ed2b4d1820ff35d2abb1fec155857a12c74f8779666894b4f9e4e95bcd44d4b33441fdae57a55824d457acc7fa1246d5eef0b3459036b92b57a557e0f2af028bed5ec70ef21cf27f89aa2ca36bafd3e2fcb3182ef1033bd765fc2421669cc45fcde0647dde68bfc2557668b5d565d))
(k 7 10 0x50bed2357a12c71462668b28dfebf142116d75f982305a22844584be4e8768b047d93145afdfeab1036ba125788726ad72bc6b95eb3254a08d350b45823bd030a0c0d16ff0c13f9034587f51b5c868fb5991b77abd7e9313611eaf35e6613e63a1aaf0bf4fb5e4a284a93e825ca163c4e123fc8d851578af4d90d1f5634b83e9373750c4c40d366bba5a2b7)))))
(br 146
(br 124
(br 107
(k 7 10 0xa340c84cd484a069b055a5cf242c9c3f87957adc8192340e6a40dfa1447545e4e25ca31472758b042ac3c4e29f5195e24c45d264c9fc1c556a39388b2c445a7c4e92227d46424fe45a4c3fade06bf0fe93881bf43da8f2737a464241ed7f278893526693c455612d1e64e38a5c91a229aa1c37a6d620df2f2c43ca6c3fa656ebb)
(br 87
(k 7 11 0x1272721114dc4de293b1c7791193afc3f4a3c9cde2fe4649e22bb1361d64e3f48d9df130991a6ab09296959f68dc9d7e46d09236fd11b4391b2891329a44e82a3c6cfb3ac9d82930279e27563a7c174999389b228489327f132796892f1e576b7)
(br 77
(k 7 10 0x81bdc55a069723627dee109aabdc7923e06852127b83c90b111230d157099389dc2606b3091a227f1fa81a7f2f0ea4a96632c24a5a5e888795bc9d321e4870ea3c92b6d262256126516e4bcde9158aec44509818f720693cbd131156e0fe819e484cf52f3dc5bc4d32c7)
(br 132
(br 67
(k 6 10 0x13549c42a061fa77d54359956649d033dd56c107f938889fe06bf07b16ca39d9f628cfb4b95b3ce4e81b1c8da3e91a222c46f48dfa9a953163594d43da8679c464ebb)
(k 7 10 0x89a643dd327124e81ac43884fd7c9988893d6d0358afc5194e18c7549b045f893a06bf08f3188b77b1c18d063c8fd3bcdebb58845c4cf724e81afc5883dacd7ebb4c8a79eec112788aec44d034992788afd560f2d146c7b17eab2ed6e91))
(k 7 12 0x24cab2224983fa4c7bc4556c10ef18d624c8fe4450e4bc3ca5ab137aec2ee5e22f591771158b1c3785dd4d594450e445324455609f032cd26bf1565da5e2ed627b84cc6d032ac499563dacd7eb711b779273bc77a455640c1f636ef1325590e12b4e98cfb275f83c516ef08b77a4449cfa990ca46e4e52d1b22dde87638938ef49c6c7b1a2ab2368186b639f56f13)))))
(br 88
(br 132
(br 50
(k 7 10 0x86acc599824b8b33049743b1c21d66d108759982ef06d81849c0d0d5981bd66bb305de2cc59a8c9768ca423cbf81863accc1778a340cc725c42d0eb368c448188523dae4d8639de971dec10d78190f7bacd0f35)
(k 7 10 0x31d226f12a689a4778b39aa1a2ccd368a142ce1a7d12e5d845acc97699d45ba9241d238684191e43c9cbb10e3aa5d8e20c93a1c8b14d4aa5da32d079acda225d0343652206639b4839664b89b3ceba778b335e06d18886d25cb30b94b93b59c0c3692e59aae6a79))
(br 120
(k 6 9 0x22e499561ef1159afc444d6c717e0fa8b21c43a5d8f13088a1e37acd7640d6e0df0327c888aa428fab369b5c8b93e0d66ba5d078184fc8c7e96e69a5d8eb9)
(br 126
(k 5 8 0x50425e9dc35033bd769b13e4d60626a4aa0c8725a3ca5d8eb9)
(k 7 12 0x1e5eed140c639ee3045590eb325e379b6062ccc1779033bc3dda2b34dc9c25da249d8e31df6838c745dee26c9f25c69c1e06b908f639de116c77b93181c4c68a4e7d825da221c9727d51369e44fb4c4a8a724cdac181b5c2fcb736877aec85b1d2e1035bd942fdf677d64819df1159849d6681b440de65819debb4d8c740d2318e978984d49f9a729444ca4a5113cc0daf0d))))
(br 76
(br 136
(br 104
(k 4 5 0x2062ce4e9b206d70fe3dd2e2ce4eaf)
(k 7 11 0x2266bc0c229de10e455990335c97c9cda40c819df2786877c2441cb33cb5c93927959deaf4aaec4f88b226064252777848c9cd724e77abd663dd0309d2ec85abd672786881c2481b5c448ef59abd2abf1ee4bcbf93886a628b898bb11685c4c3bca1c2cfb4b97681c250e4bc7ba270306543a5e899317bd7444def0d2460f30959a553609bae9f686c8c22c9bae92786cc4979ee516967889b93acd5ec7))
(br 160
(k 6 10 0x18e2bd7e4a83c90eb368c9c4c57631e4e18e59aecaf17e7796663c9c2fd3e59b5e922bcd74abf48198e31cbf938c78989b166af35d2a21e9b20eaf0f29e96ed744da2f1)
(br 166
(k 6 10 0x7babc262bf81b5c2fea2989a3274044053d6392a7b84a9c459a4498d557f0902ecaf86adcc79784be1abb12786b1d0e15ed115ec77b86bc0c6b859a44af51cb793c357ef1)
(k 7 10 0x8189159b5c5d8b72fe06144819e4af63cc431e2640c566a27eaedae688638655dbf47d8c2f72964996f0398c340c30d3bc36967035f93125d036384397f0d07191a55770918e18f1316e16f035fb5cda10759abc9197ed74a8af16ed744da2f1))))
(br 136
(br 58
(k 7 11 0x1092bcf70af68ae469b04939ee304b935e067890d24eb33bd5ebf12d0a298abd8e262c75c89b15e0f681cc536c72e5ee40cf735d7e9f18240cef2ec81b4612206794d8bf6b89f206d15caac40d363c4ef40e5e15e4d92ed1136c7899035f812f514f2b34db4448d2f4db1c25c794dc0deeb7)
(br 46
(k 6 10 0x2bc1fcaf68ae4424f740cf1458894a87b9e2af59afc4ba065f891b1d5e12a7f2964c607352070b5c881ae4bf6ba7c25a954257624e951164a966875f8bb2cdae27ca692e9534572ab)
(k 7 11 0xf72bc40cf768ae4688b334e06c11ee1099aa4eaf59927778952ce06bf08723d825d8bf0591b612c177877a1c86afd66166bf12e42512bb4a8b3305a2ab0f27b8d72fd667787f10d89a5c69a1440d364b9e45983ca6e06f768adc3dd0a4cc4d95f4b136f75b8f740d7235c9abdc6bc0d7e9f)))
(k 6 9 0x7b85bb5e073122626caf7bb44519ee5d85dcc4c15785baec40c9f98afcc16bbf42cd76206f72dd8e388ef25582206871662dd2e81bdc1eeb349995a30918e2de2644c68c1d5e09f81addaef1)))))
(br 126
(br 154
(br 88
(k 7 10 0x3bc3a8e2b31234b84b8dae993b1c46d0a0dac793afc87a82255d2bb0ab40d7e608955d88b1de25d0345b042b73145aed0eff098bec98a2c779f259c25769b0c741a623bc9523e84b1c9f4b89f08784b1e46b9)
(br 70
(br 132
(k 6 10 0x4fae44591b48d3e7791b0e250c9df2bf05790f2380916225de22222cbf989c45fa85f2bb0b9988bb26286a5ce230942c727aa494f7786121691a5c1ee7a17f1b74c9d8ec1)
(k 7 11 0x8b98aeca79f6c70f728c8b5f88b28511117315d898a2d82ff1825d84c552bf3042a90da2a62bb4591146c38a62bb5384597e4aaec44b1df6af097028a1d173107186a22f95d898bec1c45f98a2d7e2548b60b5c4b9de4f91b0f3115390107b5faa49f0e92fe6288b1df6b9))
(k 7 11 0x939fe84bbc5da542e4ff426969e9ee97152638b91f684b1c8dafd3f3110e7798ec126213145afc45b05fe2628b1765fbed5e2842cd7f11304459f7316b8f73a4b331cbb156c1849d446e82182ff2228fb5d161fe5d9826953891a3613134aae4ebf0e250aec93a3627b2755b0612f9)))
(br 124
(br 74
(k 6 9 0x2bc8691f88b5c22e3e25b3d25b55888a72661aff22221aff2231f558755883390f1f48c3fd0eb146c2410352eab117f90d20693c45ae47d2349c8d84afc47d117f9ae2aa7524647d23aaa3612c1)
(k 7 11 0x11f4451b132c715640ca31eea588781a2d7e4344cc7d76ff10388a3ed708faad1a12e8d6391f46d235f877a351b10f235dc248d85dbfcd7888969f61a4445893237aec177318da22af10388b5c26e8b117035f845116875dbfc8fa369191f48d2e25d8e28cb15dc26aa7514e35d16163238498e85))
(br 136
(br 74
(k 6 11 0x11abb12baaafc40d2b11657c35764258e972121fd7224ea2a128d2655e5d84cabcb9075aac258f2312215593a655e265ae2ecc718e7584acc093bbeaa87588fb1df092e51ac1)
(br 162
(k 7 11 0x2ec9188398a029b106af098a35f6b9098a02752653620275579735d0bf31c4388b5faa45c97e9f9892f49cd759c0c15e755992f49c8091459608b927a22d7eaf91bbc5d8a75f98e2fc9f10b46d7e8b31cbe47d274b85d88763a6c6397eaf918ada646b92f579d5670d)
(k 7 10 0x31d273fcd713625a5fc34fa435fe2fd0d6b9d4548c70c798afd32206bf1825fbbc207315faa45c9371f6b998b1d1a17f033bcc70c736a1ab108b27d0331e628d42857a645f966779f45d97e60bfc5fb5d09054abd7e106bf8195d25e7ba6c2a506af63cc4eb55)))
(br 88
(k 7 10 0x63aca27cef2ccc794965368fb2530917e14543a2d76ff86a142630d5d8556e2aeb1cef4361240cef17e5dc35fe752469e91a212c79685988d83a47090875dbfe1a23631e4e18ee991c268217e911664688d86c244ba0e31c3ed2e8d91ae45f886c8d7660bfe5295)
(br 148
(k 7 10 0x91acaa91662a4b35f98e45176a08d778a5477909638bf3bcca17f03182ef31c8a246bf5484fc0c4257eef1f6c713129dfe5caa448c350a10963886c1c86c8d767118ef11ae5c96184b052a8d051d770d84854a922861aaf0c1499075bb5c285765f8ef60bfeca2cc9196e57a12c70c7518ff5faa418ef13052ae90789828b8585fc2e9e99d268a75)
(k 6 8 0x4bce921c9190ec70b3849318da46bf0aec8d66236919158e54d142ecc797859a12bb212c7749230a96bc6d7e7512748e1295))))))
(br 99
(br 132
(k 6 9 0x247452469512a5993149c95a6a46b105d48d2b29236f9089adc877c8e92bc8da86711f2a112ed146881d5c919942f8db1b3a56335)
(br 87
(k 5 7 0x91c448dbe41d4f968adca7911236f97da343c52798aaa167594a92324688ace8a99)
(k 7 11 0x42a8a8d1452562e7dac423c872ec7d8fb8da0c3a69a7ba2a643ec5bbde62203318888db44fb1a3277c8789f2d13ec979161ee5f689f731468f140c88bdc88d14329453c9457492328b114ac9d329b07c8794a5353aa6da222e68cd49892e25de2688f18bc448dbe51a0d6858f93bc4be46f1459275153568a1c22e462ddf27d588914ac7cc6ca294548a2c91888a5e657ca6d3313)))
(br 95
(br 124
(k 6 9 0x3ebdd1b1767bbfcd723709113549133fdde1f62bd3331162549f64e7514e24e57c05f62846bac613351ee8d91793927809622bc93b5de224eab4885dac61295)
(k 7 11 0x81cc48492215f274264610e40cbe859890328c459238088b98a1c40d1398b5c22e9e7d88984abe6a8d084bbd663a92a29d011ae3bd5e752569a99057cadfe254ef93877c9cf613542d17130afa18f7428af9aa9c22d222068b4388b57c06621f677abd1b1df27918991de1df274cabc81b5d67112ca9aa126b829d0a21e6a6d26a85a2e622ee4625484bbd66b1))
(br 93
(br 88
(k 7 10 0x3e45f1f6950973e4deef1f20da7d779f62067d9d6629b1de4a891a0ed33bd163ed2743bfc4d90e10e2fcd51626a8710e7117d66286f95352728683ca5357788d18c7f9d491046d0e469a9fe874ac247da1221c911f4da17c4ca1271599092129723e237099aa1d2ad7)
(br 76
(k 6 9 0x24ee91e287093cc65e749d40f1a6ba4919fe1fe7188a1d5247d23246e94bd2744567451ae7f95593901234978b393c468a28a714061295)
(k 7 12 0x2dc12a3abfc7d91f78b5d5711135848849c5276b9093bd277f831c256ef909b35d1628a2be6aef22cf214e3bca73ebfc4d54ed70f93ca6caf9787ca0f093fc6baa5461fefb29d091063e88553aa44c545a892f29d1115e7112d97c066a8b438809e23fe22550ff1e24ba0ed720eaf88d1420e9b20e872bce215f2380c252a8d)))
(br 91
(br 104
(br 154
(k 6 10 0x10914b499063dbdc2f9094fcf6d31a652d3b1edee2ae129708da7cb37b9132127b85f9fbfd2e9b35c1c4797c87ba5ceaaf)
(k 7 11 0xf7132af14ed70f99cbfc1fe6b9fc971667909722a9a1e532af8889758d14749ee25d621ef274e47bcc446cf73f84dbdd2e578f34588820c717f9ae89c0c57a26f7426527524e69a0609ba6a35ee1fe6bb4d1b1fe40c9f24eb34dbde2244d272271b051a689b44e52f77c913216ff08f81b5d6285))
(k 4 4 0x15640daea709f2cd6309))
(k 6 10 0x264f92c449e23451f258a14579036b9310f788d554593a12752126b95f350b1428b115f11a28d710eaf9a935514914243aabc5196288a5ed7ad9c40752be8b27889092be6b01)))))))))
(br 126
(br 74
(br 92
(br 88
(k 7 11 0x34c95aec2ed0e20de6c713649d5e31d3e495093ed56256bb09f7985d99d0ec7919b43bd77071034d64a7d847d2733bbe124644165725425a634cfb039bccbb0963a5c4f9763ccba0bb43cf32e8c6970bb2130f69a1c6f42895977332b29a869d3e0b2511148e9a8290f9ac24ceb3)
(br 70
(k 7 10 0x284f11762ed5e1ed4231cbb12b87a16af60ca43d92e60c445d92e12ebb4f860bcd5e0f330656af37ccc5d92e46c60ca460c45de1114d5e682a04a121e0e6af79b058f090979a891ca45dc1c7b50a022562075b0bb95d35124b99c26d8e7b888bb1e63ce223cc8363abd82fb)
(br 130
(k 7 11 0x4fc8941cb31594b8de12e839672950959788bb0e65d9ec972ce229f12e3c64a848a1445f6ab12b31c8913e977d92b4cc4fa9e6b893b4c95e26913e44933424fb10e426169f4ba0e24a88d3c859294d61e8fc256681)
(k 7 10 0xa117655ccc4f58e175df0925663bec13ed781897638d719519598d760c94599ae1668715e3c942f3849f61424bbec5092f0921c14d42f34f9253ec4fc2557350b33be12167037d9330f64b92b91bec338bb42646811764b9663ed0953e463ee3248de25d4f877974a6935408b32ebed5711))))
(br 96
(br 107
(k 7 10 0x2bc2be9eb3166849099aa042be5628e07112968889b8a195c0c95bce2a49e12f925284929213355d893a3f0940d464a51122a83a12f957a34506128f86f9294994a2217639ca45dc46564951124a52ca485d9eaee3e93c25f249453855599be0699)
(br 87
(br 76
(k 6 9 0x5252521688cac85a2252612f3404446564ac6b879494f5e680c9c4a5113e6568090f4058e4f4a49749ebe5e71509ebbc9ebe5e624e92bbc50be612bb)
(k 7 11 0x494fb42463a124266a811096392795c445563628292c9d159592b79be4959164454514579a22c77d84667677bcc9db1c77c4495891a233d79be4fa48c91a167349c45976ef1e65dbe6128d1272ee3688a1e49c93a374743c8da4ef30811f47177aee1210746df32d216878bb779274ee5741928a2a1e506172b7483eebaf30d625d165dbbc94879d054d938bb9d8f34a44595d3794f4da2cae32b1))
(br 127
(k 6 9 0xea1cd1a4c91622d62bf1193e922a31222661ea7077c7e123e9091f5421f30923f494c89721d62bb)
(k 7 14 0x232fb12ebb10ebf1624c83cd468d146990833ceba20e4eb163851c9c50aec5994e2325d4588b5dac45f976445468d7789ebcdf23a424eefa0c6522142088c7cea79a8d1a2cd323cd62c71071665fc8d1f17f1baa91b798b79fcbf155589331f5dbe412c7b236f35192540532ef3985f91b12f0f3cd8eb108dbcdf2a713d8faec58a227c8749238cac48097699a69414a4f9444ea22cb19aacd0f09))))
(br 95
(br 107
(k 6 9 0x2844cd1711112598752369f9ec8facd43050898887b455428d206459034468292828e965dc7d2784be43d91242d1f445661165dc7df299)
(br 127
(k 7 10 0x245098ca1a444910fa435322ed162ed2784a84f74d21a3de5611a4c9630d5dc8c4891a2ec2be827523542142bb4cc542072b2ee2228caf22c50a3ebb8a8a5c7d2349c91a3ebb848265527b2aca5a468b0a97ba4f2b1235393284aee1af9)
(k 7 10 0x1110b34386755ac42ed622ed322662a10d5dc8c86a4b1b7c842d118097699598f92ac50a3450519369257cac4869119597680a664eaf055a45f2176f9091aedf28d1667ca46995089f2446391b13248a2c8caee1b23073489274453548d76b32462464e5549f246362452721b1b06786a4b235dbe56309)))
(br 99
(k 7 11 0x2369900e6fb2fc8d6246c1ce1b231e7154c88d0531f4dab110baa8ea2b315445e680a664e2469910645ac41d4f328285a23014cace8aaf11a4c89917e464487524e91a65665d87d93e7310679a2cbb09393892d1c92c3c339335524af3919b44790e3992721de65dacc4fa1e50de621e799767143a5d6309)
(br 88
(br 132
(k 7 11 0x25a8cc3421e5a46a9a948a0a771949486ca5df072469288f99c93a4b437792949d0f10f94c1c3aa7650c67949072de9399d0f232528f88d9385790f4319e474d86a5c47d2313539a853e20441e1a8706342a452eb30279ff1f9e89393b8d93551646af21c48d5ea123e91d54308e32d8683a8e22ecb48fc164af9)
(k 6 11 0x3e47c966871f69712b29e7d9164cc34be3ed2e4954524a51652ef8390d21a992aa5661b257cabc95a3286919087459330d9191f1330d7c88fcf4ef2524cc360eff))
(k 7 14 0x1949128245a5aff23e86a3688b5c436463e50d88a6a32906af0fa4d48fbe501445ae28a3ebc49ac055e8d1fe1f28b6b8fb1128b57aac2ac3ea8a8d1664f5f2995782aa7c95a1a0ce4104fc7e92a0955f29914e4cabc9120a94a827d7f9153e41f6529a88b29df28d11f598557ca65ae4a494bbc6b92f35105409414a5234cacc13e732be364a446881175af3d8fa4e91be612a1))))))
(br 78
(br 92
(k 7 11 0x29cef31c929e29f0a7bbcc7216e229cfb549090b27993ea73ee6b110c784878bbc3190f035381ed4eef1f6c71f6a9888bf27c5fa7a236bf7798f090c727d7efb0f24397ea79aa342cd0a232acb1d039292518e599714fc246393efb9aac453878a5c539f703222788f13d92f354f9521357dc442c64a47e121ecf37da5d8e174538449bc4cee27d28adc88a4a849f69324a23f4f426e21e4859aac56705)
(br 99
(k 7 13 0xa11f5250fa45afc548206031d5ba6c43879a024d6c6872a89e265664f4e95b8875f8f320c749d5622648287540536b72c52f091d28ca023e51d233053e8f9204b192895acd32247457d880c74409627c8a32dcdf4126a3ac242cd027c8f958c9458bec224b3809013aa664e4140eb4559a6448d0659bed52af)
(br 95
(br 107
(k 6 9 0x3a957350b781c1481880cd51a4c88cc0e0a891258e91d22e6ac111624b038291d1171f24f0b4cacc2068b8e9058fa1a0fa38d2c38c0e4af9)
(br 132
(k 6 8 0x2250113282905a4a6ab3050cd63652d1b2ae4eef091c066a2cc41c8d630d1228e88fa4692d2c86a4b1b39823699a3c964ef9)
(k 7 13 0x111608b1504db03222ef0869d486c956249488c3532b30752661a46cab92be4788e6127052aca49d45264e99598a49d459a6493aadde11653d244ce0b1928b010932dcdb25818a713282957257c8f9125609f30343c741331d446568d89991899515522850d1278da1b257c8fb23a42d11938de9959abc21b1142a6a12b8cc0e0a4d4a93bd0d9188ea33036091d4f44c91653c35f2ff)))
(br 96
(k 7 11 0xff08755839a4f3551963090f74f61214f094745b90751b5e4af924a3987badcb1264fb23a589f325938811467ba6492ac4f91f258847bdc5ba8e4e910e9408f73a4ea40532589ce1210b398813e46f93adc28e4a996bacc446aa3e64a5552514e878e8e9465fe4747cc9453cd5af03)
(k 6 9 0x97a0b033e4808771cd4e3e44960b033eacc4f8a17cabc464f9434faff21a20a7d264a74960607d40c7453a4b0524a8fa65660fa81c95f2d7)))))
(br 70
(br 92
(br 130
(k 6 10 0xbb3c507053498d699822a4481445f6424fb9aa5c9f94e7daa44492e222891a6975388ccfdf70313613b4fe3f09212204b19fbed2ec7)
(br 154
(k 7 11 0x1769f1765f90f1771b9e9d22c44b97649d562ad833d09f8dafdde43cbb554bf24f3d236e963c245597e8d8af17657a1ce90fe438f6bf5494b091aeccebf3a53e13e7109f8dd2c5d8674fafcb10af419034fba58efb176096893c421da68525c9891b5faedde43c1ed0e7497f1b5483c9a73110f0f0f22ad7e0f697cc50f1d0f6438877dc6e06a7)
(k 7 13 0xa710e2bcbb2ad7eef212c710e2bd7e1565fbeca7818fb6383dafd531103d92ea73ee0617e4d9565794e6506b21cbf32964998af1cc972ee121ec9753915de1764bc24fb639074448587b88afd53452367ba7e0ab98c442fd5643c74b2ca42fe520db3188bee060ab9e9622ad7f090889667a10e592a68a2c6aaa77784d94254ca44dc458e85)))
(br 96
(br 124
(k 5 7 0x8dcd51d0d79b8a32fe92116d79ec548ea6a9e84397f1b47c43c8eab09)
(k 7 12 0x5541464cafe02448fa2fc8750c741b5128c935748914746d4d542ff01b48b8eafd355093517e2fe6a8b51b5c1465d9f5192524ce6aa17f82eeba409f4989153e9428b57949143552328fa9222d14405122aa8724ebf50cd612ef1421d2b109aa24e63cd1d3ea8c23b4939893a16739aa8612424fb27695a1642d19445f67313227a74cd61220df727132285164acf37dc555ec7))
(br 95
(br 88
(k 6 9 0x48c247790d23286d155e4ac86aedfe436132312b3bc3ea1a5fa289594286abe6a236af1f49b906c70faefaacc48da5646eaa4254215e7f9d61af9)
(br 80
(br 124
(k 6 9 0x9bc740debb5790347dae991ee6395e5d886a2aff11f8ab5c9ba9240e631d45d3c45a367b90e3ddfe454bb57a9c6b90e46d23a28d72474523e21e3691d54ca2ec524e65dc6e0b09)
(br 142
(k 7 9 0x17645a44369ccd70d721d1735262a486b90e8b8091214e91116d736c0c22d5e438aea2c9926b099b887116afa4b1c4c8de45516848a710a2bc878aa2cb25355d554da405099a8552ba539328499692ef)
(k 7 10 0x2bc8488b4391557c3477877a32a4d14ea24e425fe9121d0a35c54a063fdde29e1a918aca44590e0bb45cc55e1318d8558abec98a2a8b6b8c73bca695e6b90f1b13e8095e43c8c2bd766bca6133511b0fb8ac0dae455fe31e1305)))
(k 7 11 0x7d5141f4a786a32ff07d44b5c1ee521d4851961a415d2911de7d94e1f653cd5d221695976ff2bcd73285790388beca7448f927c7c877abe2355095abe23153ecc41315150b3291311263355783ee2b3520644c45af01)))
(br 99
(k 7 10 0x990226227b9d33141bec4c9f61f27d3a612b111d2628ea649a96e45546bb4d891a6c4150b39915475234da6448e8a7884fd14749471d8aa2c939293e923a29151ef3598bed5e21c7c9cc3a5362633b48d0b39adc8590b1ef2339a4eaf1233990532aee12a1)
(br 93
(br 88
(k 6 8 0xf90faef041cfa34cff389d6b6109389293e9d5df0d1de7c87d7f898bbcf94d89887184be445bbd5ea1)
(k 7 10 0x404871ae57a9c2be2a829ae7d0d72bc8798915414fa891293e86f0dea74885251653be5ae3e438c355e1bc7d8de5ba6c3e916ff0f984929213353e5ff3d35903212f90fb1f51b6b87d7faa44d84c99dfe26a8184bbd4623a7fc55071fea9099c55fe22495a769bc55af0314ea291f6b86b95ea71165392b57d263a2931f84be60aa1))
(k 5 7 0x1d24261a35e062bc8a8998ebfcd72468dc25f2a1))))))
(br 92
(k 7 11 0x31ca92cc29dde548a759aac9f92e1a697639111e335598a13c51154c1417e69a9cfb558a7778fb6388746cf7415526918e4256625c4b9ded3538c72cc51ccc508a3599bd0907b6b966a75b8979ee6d25c34cf78f90929e1e77acd568110234d2e29c69a5cda0489b54e4ad2ed312ebb7786d1f669a5d8e21e4b947253ec15643cd61e18c77a1caa9b48148b4c378a7b4d094b881213352126f50aed66b1)
(br 88
(k 7 11 0x77869de1f5522dc465ee9324649ba566bf1f259842ce69f5086984fc1ce70d3bcf910e27da62470d3e94248d3574acd7628491ba424d225dacc9aa4eef23613f1b22cbb91c357f091f24f89f22c779f30913e22cda7d5d8ef4d50d08b4266a6d11613f095dc8d7eff)
(br 84
(k 6 9 0x20274a6411198a6536265af1b0e921dfe21dae8b1f6236749ef314cb1c2dc7b2230d3a5014c84ce224ca2c82932f77f88b20288a65aebf)
(k 7 10 0x21e8ea6c94a3a7c87cc2484bfe0a204f935d5621a3bdf27321a28df21b4faff07f408f97fa6c8191f7cb5d32bb0ff2ac879490909ac6d034fb5c45606ff829271de5361aff1fe8711d81b5d32bf0bf8ea0a7c84f9de23682c558e994d8f91f4819de869f29929dfe415350bf8ea0b0313225f1d69acc14f2f25f1d69be5ae4049b35cb34349a97eef2468d90529cef5dbe612b7)))))))
(br 130
(br 78
(br 99
(br 92
(k 7 11 0x10116e910fa511553a4de484b73e9f739214a92aa3e9d27d90a3ed533f11f3ecf61edd22669f23a92cfc42e4b0f7984502fc2e7ea79bc8fa4a7d5ba5c53d09798e9232f30ee338dea35891f1eea7a5e53e3e7d1bd6eb3)
(k 7 11 0x4d8d34cacc2969ca0725265661d4814dadc4c96226d6e1a6b10faa90fa4daddf31308c8fab12dd6624af91d24764ab3818992c4898754dadd2f090fa3ec3ee1a929c48da022de4a7d23646d6ea17c87d4248589354a6566af))
(br 95
(br 124
(k 6 9 0x10935d630315e84a1a2c64b1b084c96061530d8da646b90935e861f689a36af126d73f91aa3206435258d8928fb1b8991b84892c0daeb7)
(br 89
(k 6 10 0x2648ca16a32167ba06b7085518b739943464b77b911494e924b1d2324650b27e9dade4a9181c242dd460771c64a8cba4a323a9086f266560e2484fb374fe4ab781b5c42d32af)
(br 68
(k 7 14 0xff81ba486a061ae8b1ff0334a8c7b80e3197fba51181a362447da369d9441230384c2c7d86bc0e127151a7c399521d30981a34429e23fcd781a6499886ced2b7b89f4750935e363fcd781adc3c62e45c7fa2e6645dee45d0944c45b5e363a446d1d6ba8c7f9ae4ca2e075b0af27cab748af0818cb5c8d1038487dcd5721748d2127d9c5ae9f518a8a86d74c881c243c4d6b923681b5d6f3f)
(k 5 7 0x1092bc81b5c42d1640e126b8a957ba40fb03849aeb7))))
(br 92
(k 7 13 0x84a4a7b9fadc9516e1ac35bed462733f2429aa7e399e31b028c65359fc0cf646c2de360de732be167dc860e0e2f33a52e9f07d49a6a40e3220f21242af43d038590747c8495f9291d0b613cf7259fc0d6eb303dba4b79f8809e27b2c52a29cb75487d10a519bc8ea3e95a069094e0f19da571f29f0b37add66d3)
(k 7 10 0x3e4839012370d7ca9c74a02404fa0e6f740d4e0e6f740e4ab304e54f0d23df212f0d40c868b10f69192a02f93ec4c243013ebfc1f5f21f4a92449f44abc7c9122b32559880a4ab34c892acc808b192c34f920241cf92ce4b2127a3e47cd7d3f92c0cfa0b70346d4ed7))))
(br 70
(br 92
(br 131
(k 6 8 0x2ecfb1d2a70a93e94e10aa710afb5dc84698a92048fd644394f1108754a15771723a6b91b4f81cd3f1b08093d52d325d6e16c43cfe4b9ed4ed1)
(br 75
(k 7 12 0x45c99b444ad3368d3445e5a9590f14eff9991747c3fe5b2b23e4adff33a69ec1f489826d224fd363f09638a6cad032428e87ba434d44656ff2671306b4fa7e8889f2c69b1f68adc7da5654890c249fbed3e1f48ca27093ed8e0f795a7d1f23b0f0b79089b2de3a136b78f9af3f68bcc818a925a53e7f17257036990f44c1ed22789f58ee9)
(k 7 12 0x2ec69b4414e8bafe362367fa9c47e23175d91769aa4749213c4fa4bc8bd3d1f6888fb448dbed36c7152344d75393611f7885d1e60642b4468b1c47e9a4851fa794e2367fa3e5d68aa56e2ecc77990331c5b94ea974cfc2a4bb9a8bb2a65a266a9a684266a53642bb798a727c53842d3b35a7cab3fb4480a428894e485490bb4d29b1168aa56e89)))
(br 93
(br 80
(k 7 13 0x8bb5c8aa7eff15e3e5ae545fe99053c350a4d89f434953e55e2935f465352069f9328923ef9095399ee120da3d9130306d2a27b9ec5daf1b2068d9364cd5e27f036b89fa9c202a923e9fa6ccdfe40cc70898198f3f1334641de9b378189dc7d8f150d78fbe612b70c729253a02f98e89fc548dbe612f310d53a2e4d8f94343189f5bd1429cbb1d57847502acc5dae434539f699c85ff07)
(k 6 9 0xa7264839f421b074a9073ed14404fa29c4ca547d2265e11f3da5440d2b3d9f43ea26224043ed2a3ec8429c7d90c360eff09b10748a0c5b9327d868889077fa652ab1))
(br 95
(br 84
(k 5 8 0x991018aba47c89126b018a9153e6361f623130a71f44ad019987d445ee7ba684bd1657c062aff)
(k 7 11 0x103045bfcaf999092bc45ce6d78d8d728e074d08516f0318e81c25223a51b5791b11644c0daf3f11d819035b88990e48c0c19c9f24612738dbe4489ae5793213b84c0d6e2168b31c21c734f93726e99d2523092bc4249aa2e06d7749130e648c242564bac926859095bc749a9f614645cd62ed78dc54578af6b91b2ddf2b1))
(br 99
(k 7 10 0x1cc830fb131f29b09b8a897a369b7c83ec6c8dbe626236f91223cd0b3991f475371584a848b932688e925cf93eaa421b1b7c8799a2f904ed1ef3399229784ac47491d424a9508951f63eba4266365ac89a13357990b28c832269b5b90f2131b1168ca6b133edd2a18a91b25e79899133135250d8da85f2af)
(k 7 12 0x1f2d753c34579125390d3a4958b3013eaa44769a4ce0e25c4ddf2a18487c93720e7ea325c3f87b5492b4052eff081a64fe40d4625b075492f133e8f7081c767ea31e6974d8f92668da5b0709741e523de32ff07b9f9f30913f5185d8d82ed36064fc7c92f33136788e71b1364b9f3034cc752203d913491c63f3f21278b4c788e62794d4489f83851d2cf10f6859fc6c449f229b1d136448f71b9fc0daed1)))))
(br 92
(br 46
(k 7 11 0x1e66ba8caf10135d4657d342fcd751a240fb2145cd135da6484d157c1c54895a167dbcd5eb30b339a062ccaf061748af425e697464c62bc799072cd46558594d1ec1f6d75187f9af2d26b0974a5c6bc1cfe9f0d7518888d374cb52e494f307b69ba67e22ed3598972bd191464b95f0b1113a62e68aa4404af74b4e9aab)
(k 7 11 0xb313e59a8c2129f889ec2cd62850bb4f89b2a62220f0135c698f64baac25e866b8ea41d2585a7d4645c1fc9b34d0212b298ded358a5c7b15245da6b374cb43a55e35d4628c8caed3e4b8699268528d6628cd327cf67d))
(br 93
(k 7 12 0x4945d162e9115838f929b3f24b0d8da6420eb17490d030c860e8d9e65d059cbe1b114cd144c8ba3e8993cc59ba5630910909ac5d0969a149958b5c2a4d34c8203157da1aa988886cd519136b11199faa5d24345880637dcfe1aa90fad34cc860eff)
(k 7 11 0x99598f308f44448a1ee93cd6625ae93cd2f09588e92643a5a213b68ba53e0de49a226d4cc541e688aa532b357b1c4c8499326d091849ae7b8d8f9122889aeb3588f92651b4444cabc455322251588bfd52bf)))))
(br 134
(br 78
(br 95
(br 124
(k 7 11 0x959f4fb22c4f87d58c948ea26578b184c6c1f4549968a0af78bbc24cb32bcb0bc68e404914acab88c9e4a9922e195323ed255586bc5c992acfe24c404919393f4b1224c93f1b1398989193aadde2225928484a233546a8c1332b7b880a664e266361af099a89122693cac789231b24eab14655b5e4ab7)
(br 89
(k 7 10 0x3a4b70b73ec4492925b294521725888aa9d43ec969a9910b4591e5196e40c809de4ed0b2ae4b274cc74534809032520240ba63a2dc91a4ee95889dc0cef023e772548c9d33090a923a4952f8083ac04ef88c9c92bc532af0b1748a92070b4c81f64a4cc0d6ed7)
(k 7 10 0x809e32524ab724a9392b49d357fc443edfe6b91b84a3481a4e12790a02ff202d7429e2991568495e4045bbc5ae212579ae992dd6208d5196ed79a846956e92164690949556a312f809e2404f144a642ad226bade3b3f109162d78d91b49d112c5d24251b5b8c72bd091af1b15e2bd2641c9d3323)))
(br 99
(k 7 11 0x133131f2849113a63a0e928e4e914cacc202489427523af93e859a453210348e02508e948c7448be612b70ea20e4a264fb1325b9463ed1f255992a1251473ace4fa48be62649c77a1c77a4423c874192281c6c46d22b73a612b11f61d509494d18e83ab44fb889623ec7d9a3350d18d8fb519d46888a3a963257c88f0ce890ea9286faa877c44ca3cacd32af)
(k 7 11 0x91424489371d1d2d71f2409073aabc51851be535848755789aa8dae9f2ac9288f3a84dba439c1e123a43a8d392c1daeb121e819464bc4990f47eb3250ba8f939215543c63a93a17251117b952222f73ec6f93d155e0d655c9c81c2dae991214e54d3a8809d63a535f23e47ca24af1f22c566d706980849d6675888631ae517c87cb5d627d9282463655be40bb1b4ecab48c744093f2ae3a7cb5d4eb7)))
(br 93
(br 88
(k 7 11 0xff0da10f097cc6c24e849fe7897e461e2d7425662362be4e7fd14919ff097ca641f4996b887b5e0648dfe24eff2cd2384ba43be4a26525a2857bec990ee0be9941aa4a29328d12f43a4a8bb4dae21d231f491a6497a7efb0d322ce221df72d7f843a5c748e248e9b190e94b8ca9b056676659293f94bbc8b825d0e524b646d315e438af21d2e4ca361307)
(k 7 12 0x1fe84c1ce915e1c4ab84a6a8110983a341de46c1e1257be43fc7cb5caf8887cb5c7fc1c0fa7b41dfe6bc451aa91f253e2241d1b48c918fb948fbaca227cc9c3e68e0f154be64646c78c8d2788d155e1e25d2b2a2c8c41d2390a369392f16727a2c45ae4543bd434d3e42869ae924307445fe4a4a69cc91acc47d23a1a4e57be61299))
(k 7 11 0x8d24651509a6a644cacc46859c4444647130b388abd32a921257857a12993a48995e849b6463a52e444e911e74c2566b11277c8a110e54be4424d79188b90ea97cac6360a1a6a345591a1feab54be5463e4535fe7b1663dd277caac8d8f722c929f6af7c8d759ac62240446c7f28df27d0c728d3e80c247b92f458f951bfc2235d4943c4c654cac7cd14ea24f2f44602af15e28c8b08b59c451b54b5d32bf)))
(k 0 0 0x0)))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [115] [106, 94, 100, 97] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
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
