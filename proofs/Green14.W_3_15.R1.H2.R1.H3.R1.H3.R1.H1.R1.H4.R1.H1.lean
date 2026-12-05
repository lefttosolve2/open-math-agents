import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H1.R1.H4.R1.H1`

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

def rootR117 : Nat := 0x201000800000000000000000000000
def rootB117 : Nat := 0x20000000000000000000000001fe880080000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 108 ∨ x.val = 117 ∨ x.val ∈ ([95] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 < x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([91, 103, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 97
(br 131
(br 118
(br 84
(br 66
(br 78
(k 6 8 0x1cd4f2b119496831d14e2550f0f2562267e688d1444a4a9aacbc61a832224950d78911494388b32968a7c20e322864ac9)
(k 7 11 0x2331f0ea284d14fc344fbc4869e21e315494a2ab30d68841622223395155968c344650d4953ef19f954235a22861a42c95ccde23c51d1a2449d45242fca52550a7c68a1a39a0ed20e687078cf4de831d5668b2327a8b39b8508af3f2cc9ca1e494f54f8aed19492913794d1c88a4f1d0a1346530f16268ce61af7))
(br 81
(k 6 10 0x5e9c4788f15e8b923278c94f594861829f44fe0a89071a8892a244552544ae6823dd4222de2751022851a4a52ac9)
(br 61
(k 7 12 0x45ae44692a474754584a964789d411aaf3de762a3553c68e833185861f3b2734351c4692b530ea8b94c3421b554a6a23c50d0fa4aca4789d5172b08d454f52c878a1b3b50d334ad0604745ddc3890622a8b5c9645cc7cead11e2448948d19cbd424a1c7aa04b94691932420e2258c34b94a895a54f12e4869e2439d5173f)
(k 7 10 0x4a84d554d14f95410d0e418f12e4810ea449025b4fcfc4f92e27eb91434fca506f711d4ac754b92949492c6444c153e0a77f41a743c67e4748c96a82a7c5c9d6ae465fe20aaac45294957a4451d14278c94928b988c16568b))))
(br 70
(br 104
(k 6 8 0x32ca71428b0e21ed4e514953d562971063d57228b11658751038ea52f538a7431a523381852b294fa8c8689d888f5276524e63285)
(br 134
(k 7 10 0x44494a0418427652812c912205114aad44e50227cfb41622b92868c903a889f29c8293ecbb090543c9f474ba2bea389a4c4b28b1198e93ecb07aca5024fa9d0aa114e28e974090f15e834a88290e952068aa72cb21516b1)
(k 7 11 0x7342a844550565875414e2b90b98f9318aa223a8b14460a285370a350b24425425a9c6529519a8a8718e8712561221e84a3a4250aa10a194a567a14e6d27c959889cc540e31f4f88fa8d932904ea848fa06bf1d7a9154444b94f3943c8887194a7d7303)))
(br 133
(k 7 12 0xa11064651138a744e63288a54408408e230ad4b14783ec65e24ed245185cc466225492a74173313c4eaa3172389e29fa4af411695589421d4a110e950ea40a7d6a49c78a7d1d4e840c742e4a1319d49fa869f518a32d48ea744e44e92a6341ac48ea84829277883949d429f42c344e55e50849eaa8324f1d4e84ec75460755c97a8b24e9d12d2e52a5ea8c4e9fe3fe3249d1578a153ed1)
(br 140
(br 104
(k 6 8 0x27d727d1427519638838a7c49cea4313e8e9be4a9d252998a78789743d624cd0f50a1428447abcea2bcb14192f0c74d0c75324e9cbfc3891f5187142ca53e95)
(br 134
(k 7 11 0x2c4a127c58c54a688b2054623f4d509d482a743a8b34485f32cb91464795502b5102204b11964a509879492a6cb8ea84c6851022388709d21562634184f50b635556115ca70f642ca61e085b5cfc42a4f5314618d0b4319642ccd3e95)
(k 6 10 0x42a04e2a110a4944289f7ddb4e29d13a16acd47821a1c649bc4f42a544e8fa12e812c52a1f69d284204b131a550a1053e8ea1cd0aa1102204754b9294fad43266e3dea6326529509f7da74e349)))
(br 147
(br 56
(k 7 9 0x4148ea224460a9f146539422e4b54f8aaca52a15594c3d1d24aaaa7d3b03085538834e892a626f19d46495113c53ebd23a9692a25427e521bc9f88a7412b54cc7114eac6aa28c78a7c8f89faaa764ad1)
(k 7 10 0x2149690a950f74b843cfcf742a844a8f127e7ba850a9f1a2102755c97a2843e8eab9131284ea95a689564a8c8291d868d143486a5505a695541428eaa958889f13f1f14225481519be4a0a14a97b2516243d2b50c3488a4a87b450a9d146103254e81e2a740a761a5e8266a4bc53b0d1125a93ab94f886d44b109f13b5586c452a086af50a9f155888a727e4a9d09f1031d4ea8da255))
(k 6 11 0x10aa12e42ab1f318ea88a0a4e652950458c3495091f25b294452ab325a98a52255312e622bd25212a4ed56222c63ad1))))))
(br 130
(br 94
(br 127
(k 6 9 0x5499b2b0d342a5c48a022a70138833cac913e90aa32669488527a719388522271a1a7c34d43a48cd9592b4ce1a830b90df014355224486ccda6254b908599c36868b)
(br 136
(k 6 9 0x12e42a730d2e44e9e25c9c4928a2a24959661a2146f28671122459ed7280aa438a021ec7d50d722575906f4ad4c4e9ef5586c9c92883869538089d25c3e90a48a8d72d3)
(k 7 12 0x14e7b0b3316722764e7108b3888d34c45b14f6431063d89fa448b18b25389334ac3d90f270718da4f3f21863122a934d0a494a4c3c6292759c06d65d202868b329c4350a9f10a4892a5cafaa30892e50a38a764e123250917dae4aac042156213e85789295255948c35522bc488b943516a906b4590a9d125389724a901bea8da62a41251a4aa8c8ea743c55e4e87151a458a6f)))
(br 134
(br 136
(k 7 9 0x2a49d1ee9511a3dd2b3b13b939259fa44598b92669da0d521527bced33152914ace446527a98a79d8bbd443791942d4e6612a5909d1cd4e85a1a7c5a93a2a7331728b469776982c9a5522a499c9d2b2b)
(br 127
(k 6 8 0x12b294b41d4914592153cdca1853c74a8ce6a60cea7095a8d4d3f270509628d162a99c94529e432b2a24e44aa6454a144cd364250c8b27e5333)
(br 55
(k 7 9 0x49d629d0f642a4ea913f478a142849eaa855489523d16911524894d0ca59916855888b29d431d042ac52a0eaa12a4588a33aa56720858ca863a25485a32a110aa94fdf409f34bc53a28c9f4889f13e8d3145993f0b508531a695d142e64278a0c50a7c508ca314f642a45521525389c90b3f85c844fa842a4ae2154e4ed3724e96a533f85a452b59)
(k 7 12 0xc5274952648d04fc9d3a23c9ba2d8a4690b4a90c488b1cdc4749127ebf274ac8ea4a9595193d4c1431d9fc2c86254166f79392585a84f14288b2cc92aa43dd42539530f1515488722ca71167b50c76d65d))))
(br 89
(k 7 12 0x13a42d2a7113a22c9d62a644e98a4a893a74c50e647a548642ca9429252669fc64508e22c90a216931d23301b59742c48598a4ae4f014e8b14a8a11424ac6450c2c27a9d41aa50a12b4912b6d12aa499449d3a62cace26f0954053a8c92b33490a744ad3a9538815d2a929f4cd10680a75531115212e46cf7399c44650b48a3d2a10e9125c9906d255228f628a12a59a19c7891f3f2171b09f39bdd0ac9)
(br 84
(br 159
(k 7 10 0x9d0f6b911d3d964488875654278a142e6323ee4a0ca4ea8438b163a22c4aa8c4e9e2830fa1e28550a7efa3d45cbec4a9723a9552e53ea123ac5ac9bc788714e827ce29d9284fa76321ec831f66f27d731110a418951f4c53365208336a544393e85106cd8d842a7cc57884fa153ac9)
(k 7 11 0x3351d127aaa0c6693a46c0493a7d110319f495a489f8c9376287527450a349531602ff12a3fd1b314fa1f59a264854eb24275064446f20250974c545857cf46d1f4cd116c5142628c57f99288a74c62349d4447895e334958d8992153ac9aa87da544ea84274e2c51725098aff09d3889d5cc446695e264854eb26532b))
(br 79
(k 7 11 0xc944450a025c9fe88a346691b2e52a2553a5344525a71275fe12a9d8889527593271124e92a284b90a1ad94e85d851a19a23cb91cd1aa137812f6d46ae62215b97c644ec9dfe10b42a8451a5444a759321)
(k 7 11 0x18aa32e47aac40e75b4681592699ce64052b5ca34de06735a35fea10d318b2b37a2234c80c65fe9d1a628cde7f81f6aab141911879274dc2354649d3a6f2b653a66ff8083ea5cb12744ea8d923145087323d8a4312257c855088f13ac5809747d9274e89693b27508489428f2758a6f1014851a4858a4864eff1462c4a32764e25c8d95b9693aa362b2429caf3893a5c89d93c465695))))))
(br 136
(br 94
(br 105
(k 6 8 0x15b4750d15586a148e8d1435074521a80ad4448a368a0225ca35cc54264a9328a92461a10b4128d7220c6b28c419c441a153b25)
(br 133
(k 6 8 0x1452e48095b2196245495406c32d05cd161af113a2552590a7e2152525a9f8653090a830593ea561b55)
(k 7 10 0x8914e20ca7a2b445550625b4553c344589722cf627d469510a14e678aae4255315a91da2895346aa7124a2761e435e212a539e33f13b8084f9c64a29c9586a740c7254e89586bdeaa2d52528a4abdc4ad2aa70d63e9462d52525278d54e35b96c9c4289d9897217315556023ec27d4e4fd4541d561a49c48bec42c3c448fa13e459069d3890127e8332d564aa9)))
(br 102
(k 7 12 0x495193ea7c8cc0c409224cc34409454683e8e32d4cb4446838a648d68a9c494858838ca141a481929c53ab3116598409f53e86ad43267a6889d1a27b94f2d9393140421a8ca746868a1aa38592910d54d575998c5989186a1c489a281d3453a3423d66c98ca54929ee4e84391a5921a91325f613b250fa38ad4419224693f64a5632a9)
(br 90
(k 7 10 0x272939279289d8e9c4a6a1e4f9254663aa92025c925388812656614d8aa3496c9d2a4f41f4b992d347fc75532b09d13a80c764e2045d0439c6a71d8cc0c34d0b172812ccce11aa911911b554a95259a1c4695554a65060d243932952e53f0d)
(k 7 13 0x23a20c95becf129aa1aa69dc650a3eca3bc52d9289129c8c952cb1960c68342ac45149dc0cca2777f42a344ed434189dc9d3f429272be8a4fc19d4f2781a66aa49c9cc2c54bec21c639cc644889154883469321ec3d93250c8f8ae7bced0b25b6b31a0c4fd2d49d0e9158d552b0d))))
(br 142
(br 94
(br 127
(k 6 10 0x1230d315010344cb0da290134446a262a4c5015a98a9911262927484909634508b9bc261a8516a71)
(k 7 11 0x99244892c4275a2404d12c4ca8d0d62c4cad31c4275161c63e84b14489324352e1c44bb16b6484b1109629a6d11c68a4044ecbc734718a34c808fa498d8a910aa332849c4f64f5938c053a2a491122a30d3988a929d625552285869bc0a751c55a226e599bc389651f8089128b47868a7059a166e53c34a986f9bc058a81))
(br 98
(br 104
(k 6 10 0x122af2a447a844e49d25d5e5094e8109c9c457e128f87937d641c613475190d174a69c53953a349395b9b9372e9fe4c4869ee3e99)
(k 7 12 0x2747526409d2134738a8c378634a496274b2a14684ed1d332112221542285330d0854dc9bc05424048091f47880c7d2ea129e0625c22c4b9350a4de4aa12bc2d246a14b212933a15422a6858ca9e1a81102214c90f742a052e4e842a13371c42764240c0532b305d3fcf622d0a51c19516489bcff518489ec29d2285408911ee5ac053225c870f742a8d92a9))
(br 122
(k 7 12 0xb1162d11424e89d4f8a126eafa061a3244ecba38a74204c9359013263f5f818a325c53ce44e91fafc0da28d2e210ab1868a32748d68c2c16a29d42818688d23e99275a2d310a1f52f4c8a30854eac468881a429f92485aa9214fe6e8d37890aa64051b474084c8a1142a3428812c51b3f04394c0d92a9)
(br 90
(k 6 9 0x101284712a41c6021c454c05324644ace24cc0502b30718c894aa527464de49454a4f011532ec6503031524693217ccb51c65bfc85a654228e8b0fa3290a22d964caa5621945f20ccb51d030d)
(k 7 12 0x99099aa8a9299d525132989025894285099aa8653fcc62c4813fe1632ca724268cdd1a21499548d12c48169d145491a11a6faac0c408658bb6b3fcea0de7fa84811feb142c642a662485272aa64902a942d422a5a210e478714950b40a84166713aa74455420b3214f95528ca72754581838d55a28d29a19428c7137d54ea4091549592a98086588b2249151aa42150b50952812165488550a661acd)))))
(br 127
(br 134
(br 94
(k 7 9 0x95909d411b5511b29909f429cb9256725149595a043592a9108b8587d4698a4887d4f9092532d0918f9635541a64346724a527242a2cadf619c630a733a132b08d42cce8b9b92708b9489590c2c48b4eaa85)
(k 7 10 0xb511a54a54688ea48b145a842a345493946d64ea2a420c8b4aa3532b126ea18950af3a98e8e51c348cd45632264911d52b430b5348992352b334585a9a42c4a1aa84cd466e9516a4aaa4234991d66ec5958991524c93a7515246a32851065c942b52168c90946a553f29))
(k 7 11 0x40480a1212e25d3d51b24a9909a2c50a13164268831a7aa6a54a980b34648a92329f1328b66831445ca532cd68c543165a34cc58492707149e3e6282174d8fa54c53194d09944dc6ab2d8090b149a3895a1a8c4e5015198c5ca0228eaa2e49514351b4ca9a49a28b14d29242d6e4e34686254b90f242b46169f10a234c55387d1bc6308d809ad46099216ab274f869a86951f468a026b45d4e2abd))
(br 134
(br 94
(k 6 9 0xa494578a7c57d4d9ca041f481244834c8f14850a4c4d1554f1a684f9f45896a830c6174ea40a8c19e36485e2aaa16e347)
(k 7 11 0xc52543e9074722a489e25d22a489e28108327d1a50d3f08f488b9184a12452b1f3a8b52749528450895aca8c5c92250a144885ca84959c89fa3c854fa34de4fc28c9996a7c4298a21457942c5ac8a3215594ace5032904ca0c91aa848d56d64089508f4ace49111fb692222e2b47a683a90b5522a2148d41bd44290e4c88b23cea48a56b2b1))
(k 7 13 0x648c912d4cb4602c504c99321345e2cd0c933642335a31512d4c94758895648b111b54b244ccb411a6f2053e64ca67e22a10a8a976361751578842bc50228f15a0a641762ab107523672274850de335033f4fca5a2f50b9a386296b1f408815742e68eaac864a1a228d7262cb5e2146d109968bc41d546b924a6884aa444a96747a4a062abd)))))))
(br 101
(br 84
(br 130
(br 123
(k 6 10 0x951ea7d2327aa025c9017fa344454e7fa74f924a13a83326322c5217a893a7603351423fc58a2355418592c43aa863a4ec90d0e1e08d34ccc4ec9e030d)
(br 147
(k 6 9 0x48492cd42354f0d26a81899a34958690d4f90c8899257c9f868b14448d3366a94c6c0ba88964aaa4a7da1b354b90f4052b5386b0711b98d3e9d)
(k 7 12 0x789d5013249f202649fcaf1ea958f14066a64d5c246406229d2c8b90b27daaa9d9aa5c23602406ae4052b53bfc50c94cad3a4acfe256af46c9593e9d53c3c4ea8629d4207d64c8464bc4a1928329fc831f2972728e9927721ea77a91d43c81a3687994564ae99cacff0fa3fd6b8788d2ca9e1b37)))
(br 122
(k 6 11 0x13723607f4ea5e0614f1b9b87f4dc409324693ea71370f14cc36d23c4812c67a0fea746d1e1e2370f2425356243d37465030d7bc748da064752313245cdc27cae53c6e1ef9)
(br 102
(k 7 12 0x4643ed32d10d1a6c046885aa66530d1fe1eea1262489a2752661a0f731a041031f49e8a8d92b7fa1a7580c745390d9389a88b8fb450d14f197f887a65f6344275a33b13a63809314640ca834ec9492b450d0464d30f4a834a0da20c71938cd5ef110958f92946e620c63abfc8dbde020955392f1f2370f0998d89726295b1bdc9c9314ccde1af9)
(br 90
(k 7 11 0x1ef4d202f90ee4acf9418ff3e51715132a6a522650645840533354a487d35ee099419174710645cdc97058d55064c6024a53129a9525c8b87bddf20ff3de9a8388c34435323fc3fcee9fd1d3727e8dc9d462029b901435fe774582ca1b3547d2e4452546449dfe8dc044b8a325ca68cc35ef1d)
(k 7 12 0x5894d4c8a722c9b932af08b9ba1ef79492128f3b1fe555ef4d266221d420d6248994588f71630fb0d540def73aa85f20fef123e974dc4b93f270d6408654ca9ca98c6458653fa32f712e538ca939550cb010cb1d7bc4422d593a8d19aa3a9488ed153226a998893749c45bdca7a6bfd3b0d)))))
(br 70
(br 134
(br 136
(k 6 9 0xb509d53a3eff041c1491588971dc955a85929a4c90e9db4452e6a82a7d3b2720a2aab14a8995551d4056a16419506d122d3af7)
(k 7 11 0x35a9e3e48d3593c0c45bdc2c4b2b50a72d50268845a150358bd4272a132a562c436a854e2569516a7714253a7e4e2852725c9f286a893ea787850d6458cd5ef051ee8a9273dcba0ceb11eea142ac212ab52e415e5926e6753ac672ed0af3b84ec9d373585193a4b49d4fc9e3e14267244a32bc35a754e48482cdc544d19ba3e54e4f4d10648a1e20b379cd0deeff))
(br 104
(k 6 8 0x53c7493880a6a9d13aff53c4427d117d92b27d3913b1d7f89cc85111fe10e4bd7e3f1d81bb443e3af5)
(br 129
(k 6 10 0x4ec049384ac650188b3444911222959897280a33150474e3312e49cc9c2850e4bd7e3eed09d4dc24f1d3594eff8cc1490a2a8ea6e4dc9729e1ef5)
(k 7 10 0x464274b9455dafb0ff8cc1482a1ef517225d3b01053c65da2e493a8429d6250a560a22acd17223d3b0580cac232ff4059a07ba5632ff1462329d4fbedda1061ee834a87fc9d3f190ff7b84ec9c53bfd3f018288092e4f8959bc142560af709d2549f82c3deb21))))
(br 140
(br 74
(k 7 9 0x21a5899229a5348131c3652ff25649cf78689490ea73dd9b112064acba12781b24888e29f26e18e4f2b4e899bdc959062225599c9c3fe733786c14589a21ef0d3fc689d67221286c7c53bfc18c837fa1b274f89b9057b9ff216486324f0508fd364e53bfe56ed)
(br 78
(k 7 11 0x3d48e9fe48a564fd29539ea3b431c75430d1fe47d0e43c4363a76a231f4b90532464c0c40922829da7fc366e3fc76a228e9227fc35ee8b0ed416ae3b5054b90d21aed07520d7238c164e10542902671ac7aa0a7153a7c535023a99a2047fa4e758e855336223ec49cea49c9f42bfddad1)
(k 6 8 0x24e9f1a2a10869a218d3ea176a145193e1eeff21a959743fd0a9f1a23fd3eed50b341278ea05464443ac752e2144766e7b92e8111d40a861ab5)))
(br 147
(br 134
(br 49
(k 6 9 0x3dd2ab10f742a8427cfa205421dd323dd2aa314220a80a1d320cf47518991fea37bad49aad6a3a224754727dda24b1d24aed10e41c44ca41441c444fbb65620c8f0fa42a7dfe9d)
(k 7 11 0x11d68a649528c29aed3aae427287a57054aac44c9024aa0a444afc7505818495e2ed4450595a744e44ed353228450853b45323c443a85029d0a110e9d40932b58e89513e4089f4c9013c50e9d132b5888a11dc10a3ea9d3a9f0999089f88942958281d546b92d4688a7409553c5054fa75da55))
(k 7 12 0x44488bb492a5705090a22ff223016682763eff768a12e49284497325106478c638c066a18e569d82a7c24a23c8780a763a102276031d203116684ac94254538c69f92a760a1932111d09f326434d4ec7c50831b24829e231a7d3b2576c0c29d01454819fe80c7428d32106408f3254ec459a3fc535259589d8ec0c7bc45dad1))
(br 154
(br 49
(k 7 11 0xb1162ed0eecd26e26e897c87ba6e81868cd4948791d7fa070113726e7721c42bdccb0d4cad484a2a88a0a9b8a3a6f0d7f87aa1a5a87aa1a7f5795e1e3e488b34889630d26e86a06ed8f8222b186c7c3d50d588f54355f0f7ba548788ea22ff1eb0f0b4bc61e214677fc368e424ff41433c0c8fa1e8ea560ce81345ff0d9b880c7d0e25488a022228322d6225aff40c3476b45ee9d)
(k 7 11 0xd12e4b13b487896aaa88ac61a2c440962c9768272f71730f86ac60a951321a29978946cd10f4fde24152b4a843c345cc3ccd45886a029944495bb5a229c4950d82cde069d0c94a88ec0d6a13e90bec2d4c92e6071f76843c3fe3ea37c92b1330f88a547c88fa65fe88946d16687bc145ca6f2309f82c6d1d132255621e2994153a5cc3dea71))
(br 63
(k 7 11 0x7a99a9d0c94adda3252b82a54264814a8414ed64a55461da9510f4abd562f910f5890f668cd063264b187bd63a8887bc45dad112a0953454ecd4c8755c84cb44813c47bc448fa56ed1ee87c153a3b43990a78a0a9d28e9b9ee889da43e0a9558c34132a766820b0f788f540c34538ed4166f031e2329013a9ea76b453a21ef51394b4a3d5562132f788c34326062c61aed13764887bd49ba1f0d58c152b51)
(k 5 9 0x8e8953462210f47d2aa77cb3428a9d688f7888b51929584bb5051923e60a26505162d13e61ef5)))))))
(br 136
(br 134
(br 123
(br 76
(k 7 10 0x4949524a2a50a51202153015e8a1a0d3a6514e41935808af1fd2a8d03dd1d1d419350ee3dc9e02b50aa5a88128d2a24a4aa7c9a9625aa0e8e194959c9331fc8d0f63b8fe274c668c9e032d19a5392a26b3346c3b88d1fc9a31c9e03051a2fb)
(br 81
(k 6 9 0x82aaab95e8aac2c9ca4e5520aaaaa52a910bda3a4a2f4b55c8bd2767da86632352a9f12a23e95a693b0116a404594697a8c89f2a4918f89dd56e71d)
(k 7 12 0x54a34cd04491b4b0a944d563a22c892360248af44052eb51522acb52a6020feb12aaa948a545c9335392508d465552ca9e3a11d54a34b523b194143483797f50cc69d07b50cc695588b9344a711bbda8ea92ad1b554183fa54a919aa717a4a9f6ab0a99291966acd22464fb20a8cae67d99c928735387318d2a2d4336e3195547fc1507430955e8ab8ca0a7dc6d3e85)))
(br 147
(br 76
(k 7 12 0x96aaa1fe8a82af455952cd105318ca344b333a74319522a86344ad45a432d452d5e821cce895a8911123e88735a7c18d3e454ec9413e27c671fc8b4520aa2903329031fda2555e8338aaf13459a204a915533b442247d33a7d3aa711b1556a548fe0c2b528d3e9512a54419495a895415546488ff2d5e8631ec6b0ab2d11f30c6c154ca2699d6a3446348ca3a775510e3fc14328d625c8731d2d3b01)
(br 66
(k 6 10 0x14f05156674745493e21d4ef114e29de31b0f153878a9cce2544650533a9c53bc53e554f109aaca812c8674fa9e3a25c4fa9c51d726741a742a485a7d0625cf113a835c89f21c4fc154ed3)
(k 7 11 0xcd0915588d53af421d7a6692121d1aa910e4b52eb512225ca941a544699a0feb32e425d0610f055552d48ac52a4b42e51a40a7c5893330a556a11a43a0b010b9288d29f4ea3c6689114e8d5e84097aa74e9015a8cd2f422572b51024fa75e2a3)))
(br 127
(k 7 12 0xaf11657dbc96c2ca5c7c4b616274d32032d089a1c166650c46945a1d551913e95d2e3e97296b4aaa1469d2e65a0b52bcab3d8cf3347d1a28cfb549552862866312f554ccb6174709d95833a5caf28c8508e9ac9f20c6742a751a2bc9d3ed1941552a7)
(k 7 10 0x50c4e4954953ea327e9ca3c5ea6a2f49d2a64a0814794b4ca0d6a1393296b4b1625a9520c2b5478452f546154a94cd552af907ba888d0ca5a92a46ce40654caa6771baa80fe652352a5ad445191f0ba584b946bd2d5a701))))
(br 128
(br 94
(br 81
(k 6 11 0xb27f0eea9a0671236a94d492a6b0b25a4c4fb8d82c8d67dcd65e18e56ff0aad44358b3673ee46153553ee36f722a173394566b1f1158f8ff1023fa74d61ac8a9645a9c4979963b27)
(k 7 13 0x26afb24eb325a24f1d5a87f3dd1f21654cbc40eae166aad84ce54e5f2792a0a1ee8f89899e4f6b0978fa4e81d5c1950e4bcbe6a9d262aa93125485a5e93d565a0ced38a835cbd2b8281ad3a20c8b38d5c31aaa4f92e19d5545cbe6aff1152d4ee3f915b0a3f1b14e0fea72a63611a49cc6aaaa5720a8cd63e2a53597d9c5491f25afb9ad1c4d6aa8f9f6f720aaaa5a41c9d567b))
(br 102
(k 6 8 0x5abe4d112b319a2a915224e634a927818652d493a55f223492a745363e9568a8c819fe8f9052d5033444b90e958c84156691102b50fe99a5482a764e8f)
(br 90
(k 7 13 0x28a4ad732d09d479464ad0338c742e84f92a5d2065a3e4810479c4792e903354e819d733546842d468913e40a743e63e3e4b327e4e8f8ecec7c84a871469029f40c2764ef947a1c699522349d9385ca54711728d9ac149a90b49c7d91e5990b09b277cd165a0e21c5673503cc964ef926a93c0d3a24e8192795d2c7cc7c1ff553887ba5e6b2ab1f2068f32cd63a99)
(k 6 10 0x49c43d2f49d567f9721745ccb51f3513e1ff4d21d2b54a3425e5e13356d1e9f2ce4e26a47a5ca949e569d))))
(br 104
(br 102
(k 7 12 0x11aa71fe9f11a42a8c46449e576513f4542895a1495a3b5b256832323ca9c7da56719a88ea1f033de4a9d1564188f24e49e16a34fa5429c9522dfe11a837b91d51aa449e2a12a53bfe6a27c4d53ea721e958f847c3ca192987bde4a12b3519df699)
(br 94
(k 7 10 0x7129c4d54e5cc3c8aa6a4a8711f4b9216918f7aaa554626a9529d0a9f0ff34d27aa84bb4d278a853c3c4b8954f94e1553229caf38bfe6b2b0f7514e219c970f74a8954c95b28e7ba550a9f1324288538842a7d2a5cc3e6a25d0f1324288538a7da6fb2aa282850993c8e242d553e958ab24e9d8e89513a94a649894e5c95359a161f25)
(k 6 9 0x2a49f28d721f7454685590efb0fb4aeaa651278e93e40d2747c953a43c8329c3de52a916d24f03959658790f92a750a2ac3d91e831273dc7bca4ab51a7d2aed)))
(br 140
(br 74
(k 7 13 0x93cac859ef0f07bcd53e95cb44d5ee1ef359c818cab1edef3511f03879033fe5643c7fcad1a3fc51c0c55bdd92cd1ee29c87878f74f9534a656ed23646dfe55d337b87f3dc9127c93851aac9d7bb267e818af3fc8d8a34ec9e5705)
(k 7 11 0x539061ed72a912724f031ef354f9273dd6627d2b325529d20a4157221425cf742a756628c9d4ac95c141f53e8782caacf18e8f195a1552ed14e24aa32153e0fb0527e8d9ee8524a828e29d599254fca30ab928ff3de6a20c7fcac8d9fe7bb260a7154b34518409c49d5985cc3c7b8f73da0d5211a8f12551aa4810a9318d343a0a3fe061da8e98d059591d4966a710fa40846cd48147ae53eb5))
(br 92
(k 6 12 0x2347698d2e7ba547b9223b5e2a909d2360a1eea9768a94d56a9f10a02bcd525a39ee7148887a154e18c2a656879ed2e29c69a5c6712e49535a39ee915187d2553ebd)
(br 146
(k 7 11 0x1669d2d438af42543c4e2b31eea96683dc96d1d56715ea445a97a358b51a65493f19ce24caf68e2f427532a916a5eb4e3e4d4a92d45492338af4997ba7c2cc55a54a966b242cd9a2649f10338a056a157430631c49966cd52a3b49d2bc3dc9d66a655213ea9a64892a4d3019d3e43d1c19edaa7a982a68e873dca7948910ae85559c57b0f)
(k 7 11 0x1da4e8a91c57aa717a54a6a1525edb4fa3348aa6a54af54e087a9e6abd3344f8d35e9529aad4e331135a38fe1649127e3e27c66b250e4a49127c3dc3d4e27cc97b8cd4154311b4ae0a1469f1ee915e8b5156c966cd4ae43c48a8d5e33443d7a7c9471fea795d0c14ea3a7ca38429c54f0f5e92b2370f1eec966cd66295)))))))
(br 81
(br 146
(br 100
(k 7 10 0x13749c3c4a18188ecdd5225c4c92f1f1324c4af374abd47c8389428554905207292171f49d2aed26e40c4492a4fc164e9d09f14232aa60a3d5218588fd5c408ae8286b26617370953f9122867e18c674ec9e06cd10940493c152a25455c7420a574aa7606405054f41c6031d54826f1b4ad351d0694a93731a75f2c5)
(br 118
(k 7 11 0xa912755a743354210343503270d12064f1d4e886a16815e99c40cf1474ee4b91d1a6978f90da390328f0d13a1a70d50c747c9722053a34d52f19390b1022a4d350c35ee750f1829478590d25a9f90d699dc69a5e3e3e5034350b13b1d17240d0d4153af193891c150d2b6a1c2dee9f)
(br 142
(br 94
(k 5 8 0xa21f52240c348693719612d10ca24e9d54d1b13245923373890d504b526e979950301)
(br 98
(k 6 9 0x127037a84ea1012e9dd330d0ea20651489424346f828a09d42ace22ea6602a920647d4711e6f50879142752749aa46a3a6602f913a1430d2462ec0532d1)
(k 7 11 0x409f268a84788813eaa4818a14064e4dcf74589ba4e509e30d409473dc86c9d3e55d470e678cdc286b32768a7449c93bc61a42d278081bd533715286c9e0acd0999a92781822c893a8634086b4cc05521521bd47509d4a3a64a3a061a23e7ba4e69a8440e6a6989d93c05f2b5)))
(br 130
(k 7 11 0x3eb14b5334bd0a196a1a750f1ab862943199b93593cac3c6ae938511a65e9c5ee9f0bd3392e09f95c6f54c3419c773483aa54bd2b903434dec59b8f10952a4bd434dec59381c57b353e45e98a2f5533f0ba14e6a4fcdf0d7ba442a5237b885942952a44c922bd26a284951529137c349aa1a959355e84a9a6b2668a943426af522c59b8952f49f07f4c89562974244ac8d295629bc6297a18c9f4ecd64f01)
(br 124
(br 94
(k 6 10 0x859d68e4fcc462c84859c418a86d1d32216954fb440c5349fd3a0e2174713fd1c13ac53fc8d32262711a52b011a63e92a24f1f40c2bc2ce291)
(k 7 9 0x1473aa8425b1f8091f27cfaf50d32070b47e021ccf10a13c68f2786a744dda69393785851d430d3a87d2553e27442d0226a811d55f3b1a68593542d278693a9980ad4938691f45d9c88927486a668e0dea39f41bc4aa8b4750c34ea46c8dbdc8d943370d22d4a3a84eb0d12a47cc645a7602c5))
(k 7 11 0x9d3350d086ce66e2869bc35ef291371ee9f7a8b53142060693a760251d272033725af786a640d6918482466a25b3940bdc4b55529d1e1a59c6725c4d44a92347204ee4bc7d2709913b033f90d3b91f316b64d48135cde02bd))))))
(br 156
(br 134
(br 155
(br 127
(k 7 11 0xa13e450953290c62d6a18c694bdd530512a4a552cd0d247502404674c88122c8598ca9252d33aad416a592865229c284c645bde0a8d2525342469b5511a2e5023e901202614a98ef247ca2bdc85a3e7b9d45729c2a91a69a56d6bd)
(k 7 11 0x245150ea37848a5503292bea39295c43ba3e9494ed6bd11a5a8a13458a077509d481699223d4c55387892259314d15ec745e98a06554b34b50992e8d33ab16ba10124552cd2f45e9a6b51321ee69a84eac50d350893af4d38092295b5be4122852025e88b48dacba1014aa9c23495a9ad6bd206152a73dea612aa92347b8ef27b58770a6aca5414d2b6b85a44df05))
(br 123
(k 7 11 0xbd17ca71272ab1f4a98af903b916489742452a6fa782e5234d09537c864f0512a254755c8a7254b98fbb44aa8626a949dd438fbfc1426f4a8214eab90aaa52533aa54ee45832b14a12f44f922950bd42ae6870b)
(k 7 11 0x142489da957c8f980d1c76a9c4066a464a934e3e11b5515246c7d4e18c31c2e8eff17a102a78e95134dda12a75112429449982862b4482a843154e31482a548620aa720a952ad4429c957c8a782c6c4a97212a6f53b4e9a14f050ea8298a4ab4e420d3a7ae4b58f1414d3a794e1727)))
(br 128
(k 7 11 0x8fbe50531413596c7df223c939eefb82935137ad92af90574ac156a4144de362863ef9629749a9ea40c9bb458a24e314a99bcac62c860a8d093a6e7faa60a2368faa49bc2c4a96b271164ab15f2cd1378d92d8f8255a71512734d2a2562a0631dc8bb1d566b1f7f818c77a3c7c255f33715597a8e56e4e3fc3b92ab98fcd6162347fa5e5450b9b89993d5446dee236950d28d93837d666e48b160abd)
(br 122
(k 7 13 0xd140c40e0a859dc85a5c818ed2ae9f12342cae4ca52c94a8ed5c8f934d2e53c7c0fa992344c91b1d688a714f2182891c142565a25c4099cfa116992548166c2df24fc3e8d14699c46b2607371da11d50aa48e9db21829291524acd48d88d94b4616f7)
(br 140
(k 7 11 0x11a66cd466b251d127559e21d5728583252aab2e5ee2d43a8759aae4699ee538b5389723eaa42b9ee648f7558909dc9742c8595cf73aa55feed19a3b48d7b82366e8b8183fce2b52e53e1eeab08d7bc6ca49ee2354eff19a3348d508fa1d4692458a315933707576ae5522467f9a450cfb388fb0af3f23d224acc950974909428d02b9a5925cbb52b05)
(k 6 9 0x42dda22acd2f4334ed85a2a9511d819373262ac57cc7c335f27683459a62be46883acd572ed064a55f290bfe2a29c4f52a5c8ab1f31b62c9c2e67e4fa3627c3e9da9590bde0afb)))))
(br 141
(br 128
(br 94
(k 6 9 0x62a3440862d35221a7152d42eb15327711a1dd326507326f156289bc55a63361642c96b149993a54aa87cc9e5a164aaad4c58e9494dc4ae7afb27a9bd560a71)
(k 7 11 0x22a86a64254c590b24938c554854b16420772a4ea409333786893a74cd24e4cb15a31d127649fe3dc23553379089daa4b0933270ba2548d095a6aa4df3786c1449e5a2aaa98689bb4c4cc9c8eaa56a4544cc740bb3751d2a51c93c8d330d6282661a8ea0b274e93747c9bc2c4ab14688753147147c9d9af9))
(br 134
(k 7 12 0x48cdc950f10a6ab408813c4ea0671dd2337255333513733878974a3a04eebd15129c3bc2d2213ef19382689b9bc42cd6aa917bc142ab474a94e256204912868e95062d349995a9e4e0b59a953557b848a574d0ee95922999bbe44144c90af1539ee1bc810733c53a6299a524f14c4d1549743a8de1bd0940d341dcea5e857134a740a14334f13392b29cfe2f4a90bac53ba666f1d)
(k 7 12 0x10925664be417b15848c52aacd0cd3163f157cb443de6a19a3353f354adfe6484dcff32656951553166a958cd64aa49393550dee9f82c644542458a84812a774893f498aaf5fe2d4455a22628ac9d2abd04ecd65664b144d4e2989a24553562b35f215ca713e3e5922835f95c9c5e89ad7d3ef782bec7caae415ee152f713f549f21330b68cde3a12af708d7baa49bbe592f5)))
(br 128
(br 94
(k 7 10 0x3152718a25e6b1f24e9a8912358b151358a8950ff34a64939c6430513a5482aaa448b169a24e6b0ee40a4e654c8774dc4d52dadc9ce31d03b92f1f23e7f86b91d54264eec59684852d30952789dc5c8ca40a5c3189d35c9e6b0b)
(k 7 11 0x4e8359749d1d56a0ab4a9a2c546cd413b355a84ecd5ea53468cb49d152ff62a64235037a8a6a5a952a58a40c2569b212430b66b249b93a1a2651d5192b727668714d5031273a86b4caa56a091264ef0315625cea2ac4b99532a90e248e9a17493c8d32d162c74115aba4e9f2a66a04b9d552cd1528d2744ea564305))
(br 122
(k 6 9 0x1da1e30b4c9dc2e63e2e6169711f81c744a93f5484288ed253247d2a7712985a3e9718a468264a133c2d1f66cde06c9)
(k 7 12 0x5e9dd0323a4850364826eff3ba457b0911f8ea1618b1d84b441e297325da0f196876ae62a9f193214adfe314c94742d4952e53eed8487715b42d23354ac255924fc860b1905c98abd8492104ba54ea0b52569a948f13ad553e2529564c65da46490a5c464b92653e19a713149564c9e0afb))))))
(br 76
(br 146
(br 133
(br 147
(k 6 10 0x1471f2d105d4b58a5151b5a85a98d030ceb30c982a7d3a05998b61339612065e9d46d7b0123a2028727cba23a80a1c82a969fac83f9a9554b68f0d)
(br 59
(k 7 13 0xa083aaae8e33592f51219697b010f94352248d2d809924d48e896a3d0d46e025d23a16a7980a048499a7ab26ce0a70d19a96a831ba3c7c2f602534cd8182e8a1a3bd45a98a46d7b017c92d1b48525a8eb1459af4cd68828cc462872a134462a445a92225c8daa57b0186cdc9ba364098a4d44299ad17a89b85d0e6975920482a6f3514268a9696d1e1af7)
(k 7 12 0x1f2d11a240c3440e3e1353e447b25ea86c7d2f4b9031ea86cd48696b7c9033461e4363a5d1a286a04c99b82461a6897426b394761a8109d9a9a286a7def6929e2bc7ab263e4065e27c6720286a5e8e11547acc459668199c819f286a5e6e2044f9673518a22c9f2cdead12964e69e9b92da3c35ee4b)))
(br 130
(k 7 12 0x9729cf70c581aa7372a623cab2749ba870dbbc9c49c869fc13b2780b149a2029d2ad0d3183f9a70f21b274782449586ce42161b1d0a186c3c939374bc438bd3fc9c8701b59744894214e9bc36a221a5eb14d325ea980c8ca18b3629372155213b212a64ec913a23ce2789212372712946d229cbddf605533512f18689bbdc53d574e87f29ea70f17a4ec9e0335)
(br 124
(k 7 13 0x629536b05e96ad32a4c53bd1d3506762a6b0326a43552455a62630d4058b23062c6e022a61af70bd274fe3ec5aa0486a367dd1d43548506069d1f63ee02b59a90d424752071d282918a0a46f71e51b3b89d7dc058b1f0b58e8c52f447ad44fa760208f956028ead480a3ac54084753ac5202b59a91b2369d237152c21fe5a78961a5c368f27)
(br 142
(br 134
(k 7 9 0x2ad030f7a88bd8089ad55a24dc29e1f47335e27f065a89a22d53780937788b54c5017baa4a5ad2213470bb233b9038788dc066e296775a4b5285eec52a268857545b5aa73717a5a9ee1fd594ed2e022d2156a2cd07f10ea21fd519a951a3a75e327)
(k 7 10 0xa9a4f3516646c25a74ab26af15487f23ea90fe98bc5a2f509d3c5eb032065ec2469a6a49ca992f93cd43ba4f035a87ba4f350f7558f74ea56a925e93c0c1e537504ba2ae46d1628f74bd2754c9aa4f3746d7b01))
(k 4 5 0x42440c4eaa58b0126a33552f5)))))
(br 141
(br 134
(br 133
(k 7 11 0x21c9aa5a77078953352150624448a02612028d4383fac498a728526a2f50b691a227285455168d3382469aacc7c3c6aa8e923352626887f78a14ef3711e438ee27c774189f4e50146c9c22c9fb588310a9acdda2f7)
(br 130
(k 6 8 0x4dd2724e549013c4fe09f46a843fbc50a5d14e152b107790a166e163514064f230f7545224dc9cbdd27588a74dde335)
(k 7 11 0x7f0fe134d1a1d1c3c66a628f1a1a9c789695498a1425ea14a94687f26aa919a42b14ef370839a86295246a2c5ad8a9a9de6ef71458089aa9c9a9fde32713a47d6a053cd5e29d22abd08f06d9a915a3d5562953f880934789f47b8bd3d4ee5154e6505acfc5390f555895580a55522a4a72848785ad363e8121e21c7722c7f8f8a184d1c27ea932887cc56b350874e952458513fc8d8af9)))
(br 122
(br 124
(k 6 9 0xa986191a6aaba1c2a50650cfb438cd33d1c54866bee6aa725a9c92d4e5024a5390e285cb68e29c53a7e6b1f041aa4cd9f9162d51523aa911585b34ef37)
(k 7 12 0x2a44b68e4b5ee19aa99f92912d4568e19c2a5a68a9de6e7bd35a227c7725a78d1d3726259bdc555373b952cd9ac2c3dd664dcf713a66c8e4221e275ee334a99bc842ce1eb126ef19ac14599a224625aa5624c4a4acc87c850a0369dd53372869bc3e6b1d))
(k 7 11 0x13a0ef410eeb56689caab418abe47f91f3149a8778fb35f224e3163ef90d33b94eff8ab449aa1249c93af4c51353895214f3562b35f218a0fed13164ef913e524d1314953b89127d4eff8a853864a55ef4910e538a93fb160afb07fcc5274a8bd3e45e9f3275a86897b276281dc8b5ebfc5ebe62a2d49b8bd2ce4ec54263a25521246f924eb3166bd2a60b01)))
(br 128
(br 142
(k 7 10 0x13e1957a54c789dd6b351ea1957a1956aa922a9084bbfd7a688aad7e0654854a06f513a27dfebd2d66a8d15240c91206b509b99516a91fcee33823c9d599744ec8c59ad52ec5019cd6b50bac59a859af4c52d46296a5ecb49aa76b727)
(k 7 10 0x8fcb459c2e6ab50b59a88d4569a24f0b10e4bc8d3a24e4bace5ac518a96a6a25ad129b0325a2ad1a0ca971524fa353b3585bd4788c540856edf270b5194ef373c66a554c50c6468653152e0aa1ac9a8d4f917350ee8f9273598b157faf43fd7a2f49d908939e27faf52b11a15eff5e9274ec8486314628939556b2d1528d0579adfe78af454859bd52e93a766b05))
(k 7 12 0x26ec90bd4bbfc097498ec248599a26e4a8c53bbfe2ad104aaf4c584832643490fe8484eb2642c582bec4fa1e5249bce521918f14dc3196681896a2a78d1cee7526e4a566454234a12be6f396899c4093a788ee4b89d3c68e9f859210f1a1953a48a92dea3b466f0f293038e8989e23c67ea90969de16b312a4a51da490b2a4ab9bc0d92f5))))
(br 141
(br 66
(br 130
(br 134
(k 7 11 0x1fc50ad650e462c4f19aa9c50922538572de772563c4ee57c4890e7ea75484891950ccc2d6aca84eea74696b4acb31dcfe0ee4e4cea10eef110e2ccfe338c088dacaa4a13ba46173714e29d06095589fc6696227c3393e6f50a9ca7c2e725648595f5ad4e6f26e95cd5e3270d246820cd2951c8650f620cae9558895134a4845d7e7257eb24fa84ba1068b0b14183bc653948d3c4f44ace5224fbecdef7)
(k 7 11 0xce64a849d3dc3fe5664a5438a4e668715a9923246691b2150a7c244b24849127e48ac44fd62c93e89f4ad230a79f974ff24e7bb2542a912b938b5a84ba9a8f7142cd64acc3b8c9338953f895a9dfe09eaa6726d152c924b352bf2b9384d5669112a59b242a69248cc99092757e6a9f7bbec588a137992324f759854bc4b19a83943d3729c1ee46474722a4509f69f37bde42f5))
(br 127
(k 5 8 0x2f6128ab445e84f94ebd9a84f94ebd8482553ebd8abec2aca76299b19)
(br 133
(k 7 10 0x24a8ab443262a66c6429a8eaa67e3dc235eea90814c4f1b388d7ba7e6a235291297bac5a2f50d1106b11621dd431d0778e9622757af19b8bd4749f09f5ea0e4e4e450c745091a91292bd1379ac649088d344b19a88d37d55ef0d)
(k 7 12 0x3dd3d54bd40fe2b88d27d4e7baa4a39eeb38787f0fe11b55a1d1c2f66a6288113f09a1a9c408bd31556538f1314d39e8a9284ab2f4ee4c4812c453a842c87750c251b370b2a74fe2f54f27121aa93d49c488ab509dc458ee8d9bbde1b1d))))
(br 147
(k 7 10 0x455a2ff0cd2cd9213ab33463b0116216af18ec3421c6f508951749292b594d53a2549d66834c950969f85c344963e2bf0d0df2d85c056a2ac8fa849d62be47f93e162953253559842d6a6684f974c911d1b6a6859bd3b017c8599fc9a84f92ab5bec2e1b05)
(br 155
(k 7 11 0x1093d40bad162c04629a69d87f236bf0d078cd58a26ac523a58bd5a21e28aac61b0b13a6685996295274fe274b56986695c9d2842bcec4e9435f22a66aad8a3d480c347a8ab6290d28269d356b393c425491869ea64c5616f907786842d42777c8378bb0d1cc2170d48ce5154a87726a16248a549d3263262cf56705)
(k 7 12 0x7acd4c93c48090d87c7485864b14778fbe49789c99ab3254468ba9f13ef543e6a464c564c148e98a2ad9a82bfc7a8d180878ad4cd08eabc9d6299ad17f8454cd13af59aa7e0a334d3095274ae7fb14668cd62c7df357))))
(br 118
(k 7 10 0x43c9f1f687a164650b1c566c921e25285c3d5ed11e220687d5c87a173759a744a93e21f0308b24e6378c3406386bc50593a7c858939d61ed14eae48790f3249f09d81a1ed10a4c753b0d9389521f213463223f0d13e43c3da60754bc7d0f21a81cdc2a31d86c9e16a1)
(br 100
(k 5 8 0x4f8915989fa5a4ec9d2b0526a3149d90c2c47d2742d2a49d3a156579424ec7d8af9)
(br 130
(k 7 11 0x62a173718a5a92a4ec9c42aaebb90d40cc521a81c2e6e2744e90c859381b49593c0c315564e8c542d430d09d93be6d65d2ae31481c2e6e314b921a0ba434a90a66a844a84a9f2869547c99d42b51033692b4052a474a0c056640480d653e9d939bc26f0d4896a5c8f524493ae53a13e9d224202b54a9274e9c49b881cdc59c9d3a1c59a912e843d5ec509f48b34959574fa029b8af2e61e27d0193a74d335)
(br 124
(k 7 8 0x21a9513580a747da0285ad4a0aaa2863a2849d80b144352a40d3a34d6a4044263a2bc9d80c7d8a2d462ce48698a5a9034ec06173707f969a62853a1a6a121a3463a1bc8780a758a43469c2d2b1a678c748fa162169f6985d0379b542754ec056b27)
(k 7 10 0x912866f0d206868b931480ad50d9aa0434535127819279aad602206d11a2a17a855a449d2d442e6e544d32764ea18682861a80b3485a124d60242d1925d278193786ad421b1f1572715f3780b15031d)))))))))))
(br 85
(br 136
(br 86
(br 119
(br 146
(k 6 7 0x7da749925e85a8f21078d1df69512fab94e48dee434b393be42554629c20c24f721d0a1f6871094b68e573dd22bd)
(br 134
(k 6 8 0x226f7077aa8773dc1fc9e6a9910ea39eefb1fe4b49d51445922274912cd54ca49c48e8a8eaf50a5147f954429a443a452aa7)
(k 7 12 0x1455549e855636855383990e9127e3de36857dcd49e88da0691cf54e4249a90aa7a188522c99599473dc48eba1fe853c68e3b9ee8b166991f25e869116712384893a650f75ea14b2a7aac74489661f34328691cb47cc6d4e15da1a1ca1a46a74591b4be120917c9fe4e6bf1b14ea3c8df715)))
(br 134
(br 147
(k 7 11 0x2f460bfc43a5a788c32512a4d45da544fc95f24d555404957fa640856093b434fa067c827caa43a157aa7046c8c85bc4bd14b47caa5c8789554e9fa28832166309f5c9d465aa9472ab0b2f44c9e2aa98c28699c7c51d2caa42a7e4a1e2aa905312e4a88f19291faa9552aed)
(k 7 11 0xb908785a55e28b2024aa644d5f285c948592a9283bc2d72ed1f246a32a717650c998f833a661610e8d42e664654353bfc244ca264ea9282457b139a91b15fb9c7c9a8a722c9520ebf3309520d13afc851a4ccff8c859a64ed19a8b0d24899a9526676ae451caed3eaa20c532ce972527e96877a58993b48bafc4e16f7))
(br 125
(br 154
(k 7 10 0x5543caba8f252063dd6605738cbd473dd2acd22a1c4956689525e3363e7123f25ab91f53be451831a7e66ff039cbcb10e69f428ff51d2f28f3312f4394e236899cdef5f458afa66871ee7b085978f7a995d224bc39a148b3191f10e89d1ca708b898e6f7226488e651cf75195c1ce5ea389180ccd1abd)
(k 6 9 0x53c84496a65548b58a5ebd24a43e2af912f819253b4a73de424552529df27f08fbe43de8b217687fa3ef921e7fc862a8d28a928f7122874aa0719))
(br 140
(k 5 7 0x3fc154cd99bdc1563aa7045bde6a929dab324a3fd57458a1c754f03)
(k 7 12 0x10313584af4f908b858ed42d664257a11657ddb55494afa9df31f0ed5e96633497c94ed81878c95f3272164a8951db554d5257c91d3b44d6bf1f5e8769175f24a769fc244cf0b59bdc4aa0645429e4e85c957a24f150a72a659a664f257c89988f47d929f1ee1224ec9cf74c91647d1353be45390f4fd165063ebd1418fa1e4b48b13245b268e266612664e3252d7bace6b01)))))
(br 94
(br 81
(br 123
(k 6 9 0x244ef23eb9494234ca4a90a2c9358fc0428f0b9289576c343892a1df01a08494574890a712553e4051afb)
(br 147
(k 5 7 0x37a3b252aa216952e61aed0810aa834e9355548ea6a406aa654690b47d2ad1)
(k 7 11 0x85c04fb21aff0ff9a9521da68954b985c7c325f67f9de1f67121a68a349a8b9549de3f571258593542e028684f9c48d7d864c4c54a6b010f19a952fb3fca184aa7e6a2e5531f0fb38868c753aef17292a02494ed8689299a9d23e9568c2cee404496ab13078922429c66a46bec494fb808855c88d68825e4f9c5f7351f68d27278a270b4ac7caf47)))
(br 66
(br 134
(k 7 11 0x47d0b3dc938b9548f7459271ff4744c51616137054fa5446a0b0130ccc9f95728e7928f3f778619390b27c32c75ef251273dd2a1ecb10f30ba38954fbb499a06a182a9728d2c5060f68dd4c5ca36021e489079103bcd5676669663a136611e48909b99a46154739d89b669653ea71137b93f3de020f71322691d151b15246cce8efb)
(br 128
(k 7 10 0x4d51b0679a9de2764e6f10e9393f3389f94d3b2509ac7cb3998ef4ccb392bdc8590b438859339acbe8e7ba2c7ba7e474496d246cc493aa691a068dd572e22c77c6e2aa726a77a7e3b8496a70f4cc9ec6c778b99acfe8e26c87a669fcd48dbbd4e49448cd5eefb)
(br 92
(k 5 8 0x21245d1d2729cf710f8494eef0570ef398ae9129a4bd533899e8e4954340e1efb)
(br 146
(k 6 9 0x97c0d05424f70f229d0b4e8c92870f848b37bbbc4bc328cf473dd36325de13a8494e7ba6c24473a390f324aeef4490f0ce14533b266619c732bcbc47d3f43d4e266b3a38917ba7ce2fb)
(k 7 11 0x3dd2f28e8793e13e5919215d223dc554f9c66a0f62bb241923295ea70f14e7ba7d36fb02b9ee917d8c984bbc7b9364889b0737ba45f621f090730f34353c747ba45de8921229c3350f4d95525e2bb24538af0f9aa55f610fa3bec87c244f839c0d2387a9ddf31)))))
(br 74
(k 6 9 0x1f70f071325f6f72268690f325f67909aa3f473a8733c61e2e4cd8081ee63208ab3542d928b23e8690b3bcf71de7b9be4a574ef8487bc2d1628f3547ca895cf71ee9b22a96992439537bbbdf691)
(br 72
(k 6 10 0x82c4c9ebbc829de55419e6a82a2b477dae4aa87bcd5f646c8b8a9551537bbee0b010f7416663ddf70d136136755c90b2a489bbd2721c91a26f7448ef49c29a264723e4cc57a3bec7dbdce325)
(k 7 10 0x38a2c2027f4da04459ee27df63b4fb116658688b116751ee45996021d49f22d72a9057a38ed9390d4048ec95ee4043bccb1d5395e4589fbb4fb22c8ebdd52890a7989f614eef21efb5c90522ca73ee1a11f338ab451df3523a8699a756891d061969945ccd43350f052365794745c56028d)))))
(br 102
(br 104
(k 6 8 0xb392a3e28e4f0b28e133152561efb1013284564e552ae47d0d939d5324e5012025da1efb123878a39cc7d2af915217253d0d1a3ed2a23446aa47da3295478a7254fb10653c3532ff)
(br 134
(k 6 10 0x1947d89f24ebb4ca54a3891276662449d539322cc55d474fccc23c31a16664cd4def0510b20ca728d3a28c8f5490510b459d48c88b85a157242ca711e1e52d3dcccfb4a8f914396c2d32ff)
(br 128
(k 6 9 0x10a45a5432865928518f6fb1ee8b4a8b311a32a3cfb82aa44595249d2b030fb3a89d22cfb29cca11a93a9d2af9)
(k 7 13 0x25e43df70311d4eacc828fb64aa45d853cf5f24cd3d4959211f33be54713526de240caf0f0f93891abb1360f6595492f3e4219ee2bcd4e2c900e36d9acbc9ad1d932508faed0f7c8f94bc9a95c9ad1cf764cc5f69520640ca97dae4116b981885275662347508b7f90e3fc8715eae939ee71548fb21e55cf759bb4539f655c4583dd4df6f764cd422cfb64c0d2b19))))
(br 118
(br 74
(k 7 11 0x55424b92129fd542bd0e33857be6ae53ce4548f15893e4688d554793c6174710b518f60f289a170d3ee8e2328fa170d3ee722170d4653ef7081cc576aaa322628fc2da22c4a32a428c7b54976551628513e155469d86c9c47a3e54cb38c90351c4d89b20925484aa5cd4df70f)
(br 104
(k 6 9 0x869f68f85cc7eaa6511f14f0d93893c748f841c364f553285561a504658e90b4fc9ca194381c3e4a9d24a5c85cd7eae42e8e172fb2861674785c961e0f29924a17eaa9d10b92b064e75)
(br 134
(k 7 10 0x7b8f7449ec3053e1ecb21127b28cea1560a47455506c132a3489854c764a538a90ee4fb064e4749f2c44663aa97ba144edee20c2fa7e4e24a9fab82ac749f539051062771d53a14b249c7ba1693d1c1de967b87793c74ca9d0f61ef0b13e49cf785a8c1523ca169f939eceab9)
(k 6 10 0x484819f3550ca42c7475085548f998bec1d64221e4fc84f94e8439eefb21e9f9ee8527443d1d4287da8cea8954c9424a4948742c75531923e7d94644d1f46a06b9))))
(br 78
(br 130
(k 6 9 0x40c9f32512fb127599473ddf7251525992729e07190a72c9f61647f935a39eefb5489ad1ca9bdc379332759c044295240519998a728e80ccdfe13f2502ab053ea70772268e4f89f80a664f0d)
(k 7 11 0x8b264d11ee8f899938a7099a5bdc1966a3454626aa299533278089947c224654cbdc3294e195a292c9e3af91a240d4e404ca28aaac9c670ee93953331525564f432ab034c849e86a7206a1a64808eb333ed0a206404ef5564e993ed46ff))
(br 74
(br 134
(k 7 11 0x202ff1337fa1c78a664cc9c99932267053edff471328c9f61a60aaaa8e20a599a60242cfb48bdc4ccde0809a50b333edee1434ccd21d6164cd1a8b3edfeb926647eae2449993877a154e20a6f10aa710a9923282a2cfb7b88749d760ff8fd5d272ba7dbdc48a9eaa08748bec41672549e28b15e45a6420a6333a367b9f645a168eb1)
(k 6 10 0x29d3540cb349c8193340c9f2cc37a06c92e8a746c644685924e7ba3e6a2a48b26567011922a4ba26b392ee5a1528746899a1d217f935236b3485eefb))
(k 6 8 0x206b91473dd72fb172548a73fe071907da1d530109f609722c54e10a7727d3246c2c97290ccc99bedee206a71434cc9c2650653a025cccdff0d)))))))
(br 96
(br 118
(br 134
(br 70
(k 7 10 0x4cc9f4750f1a287a3a415354fc9c8291f43a1647c43c9e868328e5164e4c54510b1dabc4ca2845ccd037f8688ca672624489a955a28305568aec284d14c4ce56bfe8627226ad18e99c3b916ad23a5468a1de62bbabcdc939379aa0a2ed0513e5697735ab91f08393c1672b9)
(br 66
(k 7 10 0x4dc4de867f1424953f271132064fc9e1687276425398793192815e1f534749fa189bcec4e66e2cc9f7bc9616194479643d93950d258e9dc82891a874920e1e92a7e4e5510649459a863a11d2ca04a9ace1e4149189a50d060f25953c3d251459390f3dca3a3b2792a853e9b)
(k 6 10 0x20c811dc29c3bc7cf73fe3a4f9cc0cf0f4da17032aa3d61e154285eb430db258e88122555113054fc9c3f88324e7f4e8554487f26e5164e630f93b90b143a4aa24c473274f954f2ad)))
(br 104
(k 7 10 0x50d3540cff11d2a725a18f59ac3c2aa554c87f50c9ca192726f434e5ea0ce43c3c106a9d051f2711e21d433792c2c7fa1e859371eb473fce61eb1309f92c2c13ef5a1a4b0f9382870b92c3c24f437a8a1c3d2792c76069d0475fe8199c399d66e5c91f43df64d6268d)
(br 122
(br 129
(k 7 11 0xab94f3526d0b2aea19234da171f15723ca9d0ce211f5348d3621c26c6a672728f85cdc23c871f2a4a6a90a7cf210b3390b51d7415b3927d1e23d32553a8993688e93f2550d3a2845957492d2485cc52108f26ca7a9ce50b27)
(k 7 10 0x10523f394964f0b2a659cb92731f9192520c9c976712e6870f2268fa1e48d1f287272a6918bba1c3d3f2122685885aa73928e9a9dc42a1e1e087a7c87c750a9b15387a273522692c2deeb3226859130ad9cc2e6e1dc872ec56ce61e54c92c4c3249f928ad9cc2e4ef9))
(k 7 10 0x28e929cc8542c556869a9258289ac95ee4c4ad49616b324e50d4e2e436c94ae4252926f35476bf032aa287553a92326f1d14e9bcd55a24ea124ead92be4878a727292bdd27909257c89b25292c3caaa0a92c9e06fb))))
(br 130
(br 98
(br 129
(k 6 10 0x44e5e7f87fcccbb3bd5c1cc4699d1d20e6614d41c35258586724a77142469b577272728783ba248d26577370bb47502a7)
(k 7 12 0x4dc5bc67979cc23a809a53a1a5124691d24e9c9a53211a39c753913246c3d1611aa986785ce49294f0f09d938a739853966bb1d2ed030d2267da1a3dc37c9d3a10d33ce44d50d26a83204cf274cacc4590e3a8692725507591c753225f012028ec9d3a22680cd48e91649df684c8d1a1f68d1eb0f14f1d2ed02f9))
(br 78
(br 129
(k 6 9 0x8990f92a6e5722644dea4d64a7f8ff3266e10c8686f7aa32474c99299e4f331277a92786c2ca190d1025553ef593a32a7)
(br 147
(k 7 10 0xb3013d453bec9291d14e9f7a853a84fb80be48088344d014c90151df651c3891281203352028e9be4ab3013f33379a4819283b934890ee65092d1ccb654c89f1fe48c05f6099a871d2a9dc54c7dc8d432aa7d4f0d)
(k 7 11 0x1927a87fa2e027dc849aa6e4d5eeb31ea4dcf780be44666653880ccca77f91b4949bc65ef0d2027a853a7c3bc043bbd4a1bee4210b4d64a4d5ea80d1c8ca03372168cbdd6611953c7501216f743c8c929a1bfe1a85)))
(br 70
(k 6 9 0xb928491be45c9fe7ba423fe071914248c99bfd354f9f30107fcce4e7b88c9732781848e4f017cbec4053e48c6d1069f26a429dd322164e68f373fd162032329b47202f70b9406665dbfdf70d)
(k 7 12 0x3b94e7ba1e29e4e6d0871dd0f236f7226a0a032736acc7d8408de53a7e4e49e3b2121650c9297289cd50b979330db0b4f66e2425554d5a4218c926d7673330fb284debb2730b0da2ea9e4f0328e9aa162644fa9cfb9394349e42217370a7a9bde330d))))
(br 124
(br 98
(br 70
(k 7 11 0x17680b453d08b3bc45c4d0122687a02d19a868cd5233fe1a691132170d9c9132470d5d889cd4ff80d149aa464f477a27358793d11338cd55a5dc24919fe1378fd75161c50d8493523e9ba048fc8c86a3e9bbfda31d)
(k 7 12 0x13953440cde91c953d2528fa4e49d297f843c3cbb91c34228d13ac742aa4e516022fa52e6a659c840c9d7649cf740c81206ff08b34c8c9aa46247017f9d459a06408939ee83919fe558ea64439354251e0e6711b47545ab4458849950e21cd226b270f59ac0e1e0e234c94979259394b49ccb3580834481a9d02512863a9d))
(br 122
(k 7 10 0x1bcd123a47d37809cc8593d505358f91d4d61e47ca19bc0cbe8a791853d5796c8c68cd61e48d358092525ad129e3b270fe9789cc4dde47c2ce4f0b2ae9bc2447eae9ba2c434f22271f38a9e6a47d093ec21e6e8b0e2939dea79188f424fb0739ba2d92ad)
(k 7 12 0x1dcf72167bc944d60247cf73fe3a7323a29c8eb466a4764b2704594f23868a74241271ccb5995de9153a130d9a897bbd2708f21ca629c4e8ee319a4ca22cb4a8240c539ef13aaa448a23c8b3acd48fa1222681c7c9bc366a4dcf78593729cf777c8c47e6a8590942dde20d1d93b264aad)))
(br 127
(k 7 11 0x215172140c8e848d2f46c04468992ce8d80c75a226b0177b1439a06518a12a88e964a142842ca4b10bf3512740caa4dd3342c74efab87790b290e6818a74fa1f351333466a4289b0693ba065553c768616180ccc4691653c744f90b2351648ddeb15683bc043daec2ed321a3373bd0146cd41de8d5dca4688d1206a74ccee5243bcdeae04d3ba64398eed10eea7a1c758b0d)
(k 7 11 0x8b56c3486877a76d24dcf7a988ec0c96a3a9aacd0d93bd44266a4253749e1608b2510a909019aa07098e893927a6c0ca6a7aef42c10f3dc92c9c9b49599571dc135332781c74858858488b42d662168b8188b77ab5eac9)))))
(br 86
(br 118
(br 146
(br 133
(k 6 11 0x1dcb921ca1a6aa38a143c3c1c486a84ee22cc25ccdc3e4bd2549f989374861a508144f250c36a218ca8a429527d3b27119909f228c51242618689ca426159972f7)
(k 7 12 0x5997b130f10caa1a3a470d26f0310f90887137a9c86063c61a5e8509e31f7c87ac3cfb40cf938d0c4de061f7474dcc643d3751ca243c9bc0cf73090f167132062435387bece3352429a8275e35315378c761a3c4a98c9909e27b4a9415e9031413c4aa4ed4df23ec788c70d21e86d4d3f270fb0a2f5909373dd6719))
(br 161
(br 134
(k 7 12 0x7f97cb911d7f878a5458ae63f570fe11b132563e55dfe87113254b978898c55fe23a2c51d41a265c9fc8d87d1c1e48d11a519088d0b2329fc851e5624751f78a9c288c22e41cea63097257176773195327e45984b909f98479989427785921284b12f458a9cfe16230a5442a4242542771317f9214c62a2c43ccc54e8b46cdc4a8ee4f94731a7e0ee4aaec234b2589fea21431d3e42f98c58a7c58a553b27)
(br 140
(k 5 7 0x212610ff438792154eb109acde1243c22e2b3749deb21121849538788726a8acde16b3)
(br 122
(k 6 10 0x283030aa4e4e243be4a3c84919033e63a1c455cb93390eb19a92308b254ee46d1e430f2828a88d4a939212731423b90b48517157c8a0a6315276a0aa72181cdc4f91d81823495a9d448ea75f327)
(k 7 10 0x28f2124213152517159bc2c46846cdd162c54142d7a4d48aa6ab142d67091214c51a43d624542e446c266f5fa0a3b0308729e4648ca708aa2e46878f94b40ca8935849cc8ea13159ba4ef902ac3e421f2ff49e2afb))))
(k 7 12 0xb09733543d212420e24a94e552e66b1521610b45c0cf92888b9092124e3ee1e8fbe45564e2366e7d8a322e3f0338bd43f8459441745945ac43fe6e61469473dc8ea2b37859552aa7f214a30aa264fe51d443f8e651bde4f0d0fb3fcf730962215151634fcf728d3e3fd373dd16553d64210b5191d42cb94594422d72610614a90ab18695710f0f06147cdc1c63a0c28f85bdd6719)))
(br 124
(br 127
(k 7 9 0x20c9e9c43ba64a719a8e88b49e2a29d2f9a98b0124e22e162169912a9bc24a7a1c34869378a9324de1218b1b2363c63a2462a2747993d0d4eef04ac7c77176255018fc9d4609ace6031f0953390ebb29e460cd8d8abcd5278ad6c5548a9c4c539a9e86fb)
(br 100
(k 7 11 0x47c85cdd272167790b93a748f8959b9ee3f93b0911e23e3fc8c7798a494ff2f3b8369667f4388f21c23c8951c7c7aa4a8a9fe4efb0fb44e5e31513227438f935314ef09ac0c43c54cd3891521d8b1fab87f22a4967266c7c92a2a66c2c8f8cd859dc3f9de62a1e6e18a73335ee8b)
(br 145
(br 146
(k 7 11 0xa1157819011164aa467f351470b08b43b148f942a19f662903456ce3ec43b16af2f07f4392d4e448c5448cfd4eef109212731231586915424ef42d420ee9922c388f2a762cdc80a1677898a02690a1459cd8af7)
(br 125
(k 6 7 0x29ec335202c525a7aa6a4058b2f26a8da1a21c5514353a462aef11326b013f9010ee33a557609f57cc539c6d4f27)
(k 7 12 0x12f50c77d042268d10ec58fd5c8199a2731f19a9cc2eba3d6828acdcf705da16f511a474f54566f1f26e93c34ce22a7f23e4b3b9013349ab15ee990f5436864348ac4c44d1a62c7eae23f0d135b7a16f54566e7bc248a93589915555de4c446c7dea22d8a18a2462aef13549e6222d8af51de4de2a6688727e4f0d8d84fe6a8a84c4e28b62c4c4895d4552758c345bc4f194c58ea1a474556f2918abbe86a7)))
(br 154
(br 37
(k 7 11 0x7b9159bc7c4350192c9c9287320d4e84c6cfb1039b9ee21a89a9c92a664f530fb9384a99c992ae7ba2ca78f8439322268b53c7c8693227f1353a1337a1889a64778328da838694189a9c8a9df091de93bee375f0a0c4c81d5c29f13819018acdd1623f0311293c4d3244d378491340d5707f89c9df72f)
(br 19
(k 7 10 0x7d9050113146df650d4e22ca7929442355f9ba4e10451668479fc458fe41144aa9914e7d8a7cdd2729cbe2648b2a8a1a1e9fa6e8b439c49391322d093ecaa29d092befb43ac421a89bdd1653844eca4261b3715389a9e861ee9942454e2641a9e3647ca5a07373dc288b34cc9e4a91)
(k 7 11 0x792747b893a1d669123e3348fc0d0e23e92c0d15051a0b366e226cd7ba2c9790fab94f4366e7bc2422c919288fa2ce22030f19b2f3b90f139afc7c5d84381cbd0e2272f2035f93bec87a3e46d2741a064951b57e26a7)))
(k 7 11 0x125048a9eaf1b24a89bdc628a7868ef84853bd4c589cdca188b629ee50d4e2aefb26e7b92a55e2a273372ae873dd8a8b226454c5a1a9ebf1f2a63155350c62abf135390d57df72711d3c62644d578a88ab151349e4a7d88e9ccbb22658c56132f)))))
(br 127
(br 134
(k 7 10 0x11d42cfb1193bd4e2331f42d16234fb51d8c3392211a675393711b1f42d1703061164990c71d45a4e554fb9a89b99cf711d9ba2e173303ca2ca74884c4cf0b4c93329d0b1de47d3346a16915e9332629942448a9e3a1095e82f8cebd565168d08b33c2c4263a93bbd6343)
(k 7 12 0x1312c429d068e94358c642651d97c0410b45c744ce5f353160229c58897a6f1564a2e3224ec94d491c54c57dc84849430f231c2497c85f649d0b099bee5f3508551b1602bd2122824d485b24b1a1c551d23a2c51da1a9c2c4c98a8a72c66a8ec2633032124258a25e57686f118a99236a1a9c9788710b3729e87098e9352f4b124efb0506870b469628b2640e76722e36504b12448ba1a9e2aef))
(br 100
(br 133
(k 7 11 0x4048a83bbbc5066f037a87acbc808777ad1c8acdcbe2032f20347207373dd9a8b2368ea2a40c78a068b7a822b4381bd59a991de1de5d9b9353d5151158184c8d2779acde5e404f54de37091357a8a4d06062063499b0109922d66f5879033d63e424405099aacc1164f986132110a84af431489a84eeefa384a8f5404a1424ef030a13bbbcbd9b84fa0612a795997b01206264a159bd64f25)
(k 7 12 0x465133ec3ee6a8a98a669158d89512aef0e643a6f351de62af64b0124e7ba1e8089ac94952649ba6a62a2e060ee7ba2ddef50c55e925819570bd3fcdcf79ac245e9de1def523e23e67ab91944c89c7cef43c0c4d65e8f935a385eb15353be6f013dd16166f51670111f93c0c4066aef4c81a602854d462c8421e3f03050d0ce61cc9f3dd0a81bbe131d))
(k 7 12 0x50ddf091359ba262128777c54938678192f2832377899a068b42493cbc84a4f1b9abd44d5ee24e673dd3251c81a2b373dd170d0f71749186a0223a21e96a829bcbe6b011ee454f14d523a7c351648c458a2308338fef748c3418546489470c73745c064a494495df1512531602496272312246d25308ada6f2f808871dc5998b2526f4389cd612bd)))))
(br 81
(br 118
(br 146
(k 7 12 0x20735064a3b034e66a155527707f2a61b4714b8e8d12729690da59dc4a99a67a3c2c9c9033e5928e90d8f9764e4285eac9474819f286a3a43532bba9890c143c64227e9a4749f4ec368e34498a54bd2e4a11325092a1e57219d9a26486a54ab5123a64903418834fa7468cb6172707527df68c88e91d50c9e1a24e9a94154d1c54c76264e49390d54954b9147ada7e16f7)
(k 7 14 0x1192170d21a21a85d1c858d1434bd23264a54aa5ccfc8ca172d17a4aabcee2824fae499234789023085f5033fe86f938891a7e323451a346169533c7c41632344b9868bd21aa9264436169510b7aa1b3511a4650d4a90ea215b85bd4f92f447e16d196c9c5c90b7a81c4aa7a972a90fb919fe4fe16958c8750aa832544aaf449d3e85ae61af7))
(br 130
(br 123
(k 7 10 0x6962c8c49e42f5095314629748d45c642174f1ff374cc341229f91bec938855498a29f217a88b8c81ded6998684d50da3a2c9f7dc6c554a113efb15293a170d4a8fb24e246170d4e8309430d3e434a02950d28eaa58a48c3091d409230d202488912469f38bec4a834c051d38b157b25)
(br 147
(k 7 11 0x11913b0113af5284c5090b14a17a84a952c5808f542ca395d85cfc4899a5acab5113f1b86a643e5217a87ca760213f472ed018683d97a1fd533f40c4bcfe5d9dd8afb042e065d4b44850ba3c352a284992165d94742e1a8127c21aa59a264348a1484aa950a0aa26f2aaa58a21a833157a050b25f24097a7f21a6291d50c2c8697b4721a7da7d3b25)
(br 155
(k 7 12 0x66a3c54a844eb144368e23a192a162cbc4697b393f880942c54348697b39858c5192202a92e9fc5ea1a4e6ba404a1a0c2cee8b0f94047ca06f550866cd4509392ee42f50f934c058a3fc3159a1dd531b86a645e9038c9eb0919a5e90321695152cd4790313af95085097a7f08d984aea90538086f2a36d50c2e1a1c481a4286a848ea825ec058b25)
(k 6 11 0x15b4645dc4c466722f5030e2776488119a629dd76fb3fc3b83c4912ba54b93157a047459332f49454a8433516335524957ac5808cd2922358abd0aac6c5ec4e5f357da1b47))))
(br 124
(br 146
(k 7 10 0x68c2c8582aa65530d0a13c4ea49d760de919d6020de1dcf791a6468a244dcc948c6f2aa863ac51e24dc41c9c9b9ee93c34c580880c9c204e61be4f370c5ab9ef233c63a1e46964a744dcf745822cd301314d10acc8e021bd238e9c53a0579ba4e7b9c5224dd271ee7792d4064e6f18a77a16315ef232160e72f4dd8a93b252abd)
(br 156
(k 7 11 0x2a9f70d093d0493bec9b93548e4ed17aa340ca44c7b6b4c89b995a21f6750b5cdcde998692748cf71373dd175d11630d04fb123939239bb451ac50f50e2c5898f54de1a18b3708d62a66ba0cb011524cb16824bc8aa263143c4ff33a563f5721a7a98a2be7fc7cbb4ac9df60ce47d02950339c64e44d0b9ba35a2cd1134049ba358a316820e2c526e91226858488c2678fa55a2bd)
(br 151
(k 7 10 0x8a891d1515688d124f0112368c552abd09ea6ac92edf63ee02404256029f069204994a89aa2aaa99ce32368b34264472124c9a26715d1a212730d180a3b031a24049f4cc9d3a23e8599c57132455a29f08d68c041c5167db259af50952659a4d47fd151504cc9e6a9d2f44a8d146b36022f59242491b447f87791a663ac5)
(k 7 10 0xff0c92aa64a2c9f3fe3f5710d5499a22ac518acda086291d2451a5ec561212a2557a629cc6297b15057469236292385b35a33703d49566b25f6454f51155e98b01475a20aaf54347aa5a86c0462c75332712a5497a5058af7))))
(br 127
(k 7 14 0x22a135474c92563e324ee8b3ee323ee02cd11a649014c84cc6cf754a062167777b14859ee1dcf78f8a690a4563f0112a7b8ee77a02c584813f3538a543bb1462c24524b94fc54a386723e7797c05f6bd08d1de3e29f37858bd42dee27c8d24e7bc2c4fa3a85b353249df70d)
(br 100
(k 7 10 0x27c8b3de3a42d2a24f1d81bd44e90942d2a09fc96031d5491521292a74928809de5e93c7606c509b89993c2dea7d87dcbd2525e4fe4aa98087dc042530b45bd43b8778f85495c48d070b9ba4f2581b344264a12b157d8fb3c444d25429214ac258a49cc54750b07f3153a4093749c7742862c252b2f26a4dd8a47c62cdd278e8a3c7c41c9c29a133785c9602bd)
(br 146
(k 7 10 0x80a13374b4122d180d042144590ac520e022147924612390a230895489a224f3724e22c73555060220248cde13351091070123e84a1a67a3884a0c8699e6e7bc8c8483186768c063e4dcf71162e4a668d1e1a81)
(k 6 9 0xf144c3de730d096a833926b2fa390d475359bc04989724758a10b35236c580c2426af1a3a6e20e4e26af145448c814a98a12af118b279ac065e2024de2a950f6454e2911019aa2a86a0672d1)))))))
(br 76
(br 146
(br 118
(br 133
(k 6 10 0x26a66c3c17c3450da1abcee2ccd1434cf4711e508bb3e6624c4544cea186847d4c670ce57867669dda33705508f68a1a79a8a5a4e84da8481aa6d10654ec34cf270f9509662861af7)
(k 7 12 0x22af90d1a99f30321a40e3a40d3e1039a93654c8df31f09543438aa4a1b44ae1fc9b5387a9dc4f9a2a79189f1844da1a59d4c1fc9ba9a9c1c4f5549a23c4d18695c216861e290d0cb39a89d2bd52770b34f8a93dbee8f0f0cd9a8cd4d84852a3ece30554bdc54a1a8e886a0df2476062a50d4748293350c68a761a9fa38f9242f521e8191d2edf2d10aa4ec36a727))
(br 130
(br 102
(k 6 10 0x49e0649e428f20690bec40d1e325f67107729ca8a166781a841768181952c508597761408819083d86f48e3a13663a3889d1e166712742cdabb24e4da7d430d)
(k 7 10 0x2cca11f6808f5127508f580d34da42c85abcbb96806f4fa164e5506f51e4278a02a986a541eea9809e2488f140491939032a448a024f993277d8893c454c0471083938e29159a743b91d7c8a7818774dcf7041bde1a6126eabc0d160aa8102ac34ce955d81e9212ac3438a824746980975520d2772ae53c0c4d4ee4191d37c9d3ac5))
(k 7 11 0x1033bcba0ee9f24f03262ef06726acca18ebd4274276632380923276120ef40cba1de47018eb1443ca092798c2c33927286771426785c0deacd077a3e5dc8e5a3bd0b48c5d9e21ee6f48e02a98689f15278c34918a949c54c8e1b01101939434d4f720327a59e2202a991c753a0eaa10f291c04bb06fa99011ef4b26e939ee6fb58548fe3d1e66a1dca7202f791c7468891a9d4180a758af9)))
(br 141
(br 130
(br 134
(k 7 11 0x770832cc27d06571de9e89d1c1dca61dd0651e26a711a42e72234809dd52184859dd9b37116669520cf39474a8a450129859d4f54c2d062a566f7139474de246a74f826d0c8306720d0a48acc4296313a38852760327)
(k 7 10 0x9d3366ac505793654d252a33490966673258afb085a468e2c4917b8fb2cc24567611664fac4f19a9372a4cd19a8ec9df229c3358aa1d1c2a48b469233bcdc47552f790bd423c7bbecc59084e9bc7d89d4758b237c895152c52756701))
(br 124
(k 7 10 0x2469a880995524d5e2246af21e37a46a94ac349b94e13746c8e2a1068d216775481fe468d1234fa764ef515f41a461ef39455160a9286728113180c8e1a4d491c053a26268cd445953233fe3ac51559a9f613e9b2a61a1022466b1323eafa16831f61c48d53c8dea3fc86a0c37a3e86a6b132162b94f236891321e44d0baaa82830f2a0a047dbfc3d85493d0645c8d8acd)
(k 6 9 0x7bc344f84fc34d12ccce435eef5049e032d20277c758a25a3163a42d9b3525a10a578ebbdeac908a8a0c55f6d1668a923a80b4441bbd8aff)))
(br 130
(k 7 12 0x19aa113a458fe2b88b18c40c0cb333b1440d9a0ee33d252a19277226324bb336426762bec2cc4a9394855281cdcae4251d089bc5164e95e7513a9f15e669e2c93b8a1a6691c849391348d9af914313ac59993750e170324e26d2742d0ab333bd41eb2d4a8f92a51a2a5274e84593af923a1dd3aa96284299c93a756701)
(br 122
(k 7 13 0x4ea7c4e91a6710323ecd339393b8899fe4e40d130cd4e62681cdc96c9cde13a42d1f6699c5799a5053a7740813a46c7d0b81850a362a47d9a6718a47c7f468a94e9dc404fe42c7f4ec9e46f91de36a5a0cf5349c771de81b163a0504ef3785c0d9ac9)
(k 7 10 0x4c555176fb7c942254fb45422a95338ee7d88e977454553589be5a2cd24648e5a4b6128a82e87791c063a133809dc68a06677f9233fc9ba468b0cebb01de632380a7443cbb135206726789b342751240d133787722667409fe23e7791c75f2c5)))))
(br 141
(br 66
(br 130
(br 134
(k 7 13 0x10b3dc2a44e5168da39394061651c1d491404772990b419bc51d01298b141985ef3326e1722f48127cc29b0b990a02a9a38a97b9013dd479390149c41966f785c94246325e5334695310248a03234d88092258c8d064ed230f1484b1aad1e8649c205369aa4e469634789a9c233330952e503394d5ee24f612c493c068efb)
(br 89
(k 7 10 0x11749a19412c66b4749c9ba4e7b93a66c644be320ef378589bc2c9ba4e6fa08a3cfca3a4f5392c0442e5e2a4b1212914845890948cd68e9382c54985a2deef50fe404ee4d51933a4e10264c653516da489f504b19ad1deefb)
(br 94
(k 5 8 0x49d352a743064c9d2344c49d4e59aac049f8a4a55254f83de9271649473dca949e02fb)
(k 7 11 0xf750c489629294f6724a8494ef50c92c4e6fb0c93366629dfe9b88d7b84dd9b19155266a1a3c2c285168d808772e411d4345a35ea27c40c04c913353bfc46a46f77dc8480a26478f540513508531e250a025d4749f9429d9288e8ba469dc3885b67f012c880a273f50a1c485ea80bdd164fc4fa027749ca096290bddf6a9))))
(k 7 11 0x43433a1a1173705386966f799a12f5123506020b9aabdc5254d5561b019983c961486ab0d0a3a6f23aac064a40612bd08a8ef92af45eb36023ed3d33492bbdea24a1a602bd125809eacd8581e32522e6a4c4a177bd49b9ee9385ec95df011df098eb2423b013ec3bb16424241a4b127e6a8489f5262afb27a7d98a476922671d526ab015e87d8f14748e91d4eeab0153af4849011431d53b15deff))
(br 102
(k 6 8 0x1530108368bfc508459f6b34889bccc9390c9b95c86883494719abdd530511f4dc5498af745893c4cb37d895245a2f9)
(k 7 12 0xd11a2f91353ed5305083689922172d235f21ef332163ec6f54be61a24a7dbe49393724f2585c34929f6b3099a34a641abcab92f9b8ff7b90d85a2c1932f9f9629a925a691a2aa49e7287cd47b9be1aa982a54869664bd164d55220c8d474878d19c8d18ecd47b859c051d9288368a05f23e4a92028eb45fe22cb30da9e88b8eaa592c5)))
(br 118
(k 7 11 0x7c8bb81cdc82a1a8e90d7ca07270b92a61af7038a54a92b82a4ae5dc0e6e152bb0bb81a7cf91a250c764f531ee3dcaf10a87508a8c3493a6f0326e93b45720e48102eaee6e93b445d952870639babc0968f2d12baee6e5464e7bae52b0b)
(br 100
(k 5 8 0x4748ecd44b5f22444893f5497448cb60a950a98291d859f2c520228424e4332aa60acd)
(br 124
(k 6 11 0x42ca92164b63e9ba4ef521647d273dd530d0418eb3914344d038f90593aec81c04da49d1f26f0b276f724ebb4061a206d1202a90de2bc6f3aa841e49a344aa7ba063ac5)
(br 102
(k 6 9 0x911eea915248cd41170343438cd522435422026f0e3355497443a6e0aa62aee4e4d45dc0cb3979274d5ee81)
(k 7 11 0x1b5212e4a90f78ca6a0867ba441750d4d4aabb93849e065d15e7b8552464f0d859191225dc9c968f786c2d721bd0d20642e6e939ee15e1e206434d5762e46980975529515e5d959308f121b012bc9aaecd208b2ec3c75206bb4481dd76819754242c85c3d012071d206bb408554741bcda6906f5d8599a6028e97552c5)))))))))))
(br 100
(br 127
(br 98
(k 7 12 0x78af484c0c849f6f9212ef11e17a77c250e2a44bbbcf62a4bd3bd034c8f9252829f6455014ca547d91d4caa48489bc0c77378851dd09809057daf5472f146132f713287548a310941899808a37dd9c7dd4d7a146fb7c880a8d27132f795893a0c4255a4ca1ddf1b09998c7da127350909518415f64f612a39589ec144cc74318fb0f73339c85521217d87921612a35e82b65af11333d8ad39c25df07)
(br 130
(br 140
(k 7 11 0x49d469d1dacd1f6769113eaa43ee9a304cb1f684a8eba49c3dd0250a8dda952569ba76274cd1f44e60efb3b42549d6598263a98cb13ac1918a11f69524e3dd0a9d152cd51c84304a332d3a668fa29a9532e1303)
(k 7 11 0x4daf44f4ed54a842573d5266676a541c57a08554c85422222671141d2795cf42f546588a341c5ec6d3610e0c63dccc9d83c8553494abec1f69593822d3a9b908fb28c10a4ccceaa4bd277da6d7a20ea10cd37a3c88946658cd47a2c5e91e99066c865e21e3688bed5301))
(br 118
(k 7 11 0x51c844a80aa6721d17438abe40ea9499c56a62874682150e18ccea14da4f03054a86ad32e2afb12d0c7094a851d256109f948a32b62af1085a7d0624e85a5547315ec1c196631eea94284a4637bb2c4ba4e0d34d7b927272f731a8d2a4bd4d153398c641d9422c6297a9a950ab150754555a534634aa8c14663246874ab2e4319)
(br 102
(k 7 13 0x4540a99ea56228accc04acc6a310ea94acf6221f290a54a12b425692a98abec4f91b1f613e7d3ec81a2c99aac8413e59aa9331d568aaa2cfb7cbbc81825546fb030d355a8b40e2b1914610a47a7c8390777a843d86f47aa4ad999234cc85a8c859de2b50e2a5ef1b11e51a67114584790ea111ea90a93bd0e1de8745ab48c95217b1b93a8df701)
(br 94
(k 7 10 0x8ea65071078aa244c84ca0e0e42427c57a1a4efb51a548a932849462627114345a55f623af10aa9f5071177ab410b45ab442d3284a8d2a28c992ce47c42d1731b58c622eaa858e89722caf26c3ed47271234c91698aa62b01)
(k 7 13 0x6393a168ca14438c6a940cf90f23189d25eaa21c789426342bbc7782c962efa28ef202779ec48602630434cdde8742a2c909f24660618c318399950f550cb1cd0e4cd43284c68577c2477854c068a99057aa53228c51a7c57aa5f61f6a942c7da9e97a9b1945854a2c8fc044593d54a8693bedf20974f94143931504c611a631628784c660715))))))
(br 133
(br 131
(br 119
(k 7 9 0x1427b2b4991e2bd1e2c50c54cc7419a4ccc6362b4992b31b9688126e8da663a1673f0da1433942850a665b410afb6a5a2559b3394bd45691b668834ea2246d290fa18d424b566817a89d2ab1b4457b25)
(br 94
(k 7 11 0x4149f2b43c4f6c51e2829f47898a08942c04c58e84dcb38ec049ca5228e42c58288d9e33124298b162a99252122b382851d466327ca3c6e422bc28cce57a0451a747b13626c6b14d460ff1b1e566572364ea7ea72522a273535064a276622b415ead8acc5e2ed)
(br 89
(k 7 11 0x1131ee4fd24faf509110b6d3e92d1bd8a4b47d7a83e98c8aa7d5a27c2850a6f66ccc9682551e609f5ea568cd1f643250aa3c56d3e826e5a9515d4a88dcb6927d7a894cb51d23b21628af56a642663a8aa4a23b4923a214958ca4b534084ac652d13b3ec948a8c33725a8e851a56333f09fa149fa72958c8f52163a8a9512bcc192d4d1e12b2d455e2ed)
(k 6 9 0x9998a521fe3af5062a031d4cc1411f550f7058c847bd63aed056abe2a3160a4164a415ee4a46319b154145762a1f60a9909d82c952a132cd49466c544a8fa2747d336663349d2a67d92c153f21))))
(br 146
(br 155
(k 7 11 0x8f2029d09d3392e2a4b34789d51a04608b3478c527419c8127606cd519bc06f66a8e0677ca46693a306067cc14918ed598ed2b44b8ce51a747699a2a53a6f19a28d3a5781856c0418d425688d95d52f577a644260256884c05461de81867a99062443ea5d66992b42a68e86321662532070980a8caebd)
(br 147
(k 6 11 0xa114533acc3d4cd2f6a64b542a308e8fab37a9dac11ea7695a96856be42147d0fa6f7a95ab315a9f60a3c4f856be49f2f54619a6f59c6c5181f55a47a0c7c97aa33193e9d)
(br 163
(k 6 8 0x76a64a32f425af5778631ee0a5ed4c5699a27d7a1524f9669910659946bd2bc6c44d16264bd0995ebbd062a4f92f44299a5ebbcc63349f3e418e022146362af5469d)
(k 7 11 0x28c4ca0a8f27418cb347c3c40e8a5149d4c851a757b1f097accef3e99a47c88bbd7a17a206f594c7cef0cd315763d8ed2f5672f19a4057a33480af63ea34087cb14ad3b450cc65dd670f15a5189959cbd1e23e7798c9f1032b93e2661e97d044caf53a97))))
(br 141
(k 7 12 0x10911d788519668b66851b3505146bd2ccaf0104fa656626c832ccaef51662f40ea5eab47a91d77a6552831325e8cd2f4c2b31097c8995997aa32bcdc28cb312d4757a99808b30568fa671bd66997ac9c888b34163219a991329f132334a4a653eb32520de4fa0c4299a7b9986f27cad458cd4752d4cbbdeaf7)
(br 136
(k 5 8 0x2f478a3a5eab44e84fa2c22c998ebc55aef04fa2d3a2759b190993340cb354caf53b01)
(br 151
(br 81
(k 7 9 0x25af1424414ed598771e27b5e8cd2f45ec241ed7aed7cc4c76c649683a917456682b93e9942484cb57a4842aa660b011321672d3348991eed11e25653094b859c4c78a6489bb64e116f90cd2bc0e6ef5)
(k 7 10 0x2261df331157c9de254975ec4de27b2027693713e4d86f59c9deac103c4f6bd18a5e92d2f60a26335525dab3898b0a6e9ab14f1778ad27491cb427497628f19aaf45ec1602113578774592344e7ea911394bbc4dc0c938970df274792d94acdea99))
(br 156
(k 7 12 0x96bc40ae995e8f13e4bd62c4c7b84abdddb191da3b4479024c9db3f149409e32d9388eaa48eacc5492a2cd02ed7b903282f99bbd42a6b3166f70951f5672707d5983eacdee8f1de50947377ab048ea2a1f3130f74dddb1909f1edee44c9f28aa9a267b93831be66ef54788ec4c8ebbc22d274f8f640cef4cbd5e2ad)
(k 7 10 0x9ac251d133151169688c9df1d848a9465da9d1f2254ed3dc9aa2b378c876a2a7ccdc76bde2625c4fbdc7ccddea8f03e4ea4c89715d7b37898b340dea4b43d9331d77bc43de0a1f3373ddda15c27d1ef715e5191e328a32bcddeac1)))))))
(br 79
(br 122
(br 120
(k 6 9 0xad125a9899495670f12f32cfa4bcef0a921c9d5b03066cd66651a0619a3ec961e4cd258387d1841527d9290e4f05)
(br 71
(k 6 10 0x21e7bc64978fa9b16641d0fa995343c20292aa6a7078e84da14910ed428833eaa60b3f21e099a9c3dda1578da1e939012373b7ba148da1e46dee93a560b3528621e20e3e8749e76f9)
(br 64
(k 7 11 0x11549c84881cbe2aed24f05182425056591f3dd4723099af91a3e83699b3516651cfe0a24ea37c82a5f29ad5c54d1d2709977bde471b0c132d0e455034c88b2648d14183903659f63a41d0f45459d25da10a30485599273dd464d20281885598cd255473f82d4c778fb398ef59881aa4ef4c87da34819f693a3e7ba54cd519093ec97a4f03658b310a469f626433bb50947ebf0328292bbe0f29)
(k 7 12 0x809829928ef919a1f55220ca3428b328d230513641947230ef418549df1b4bd3211a4a9532f3dd463bd961360e35f46c0c768faa93be0f2911597a4e3dc849eead12a56b06463dc1e438abe6742606495df079489b24a234ad84893a8e1c5ee85234ad7dcd47b95a929273de46ef07dab68e494fb93be63673))))
(br 130
(br 140
(k 7 14 0x38a4a2ad4c08559d4e0e7d13393a0e7b91b3de122ed270244aeb30c12b9cea68dc1c24485598a9934e651bddf61ee8f0b349cf742c6c2153b2a69da4567073e832ca393a0e7bd4dda950f7398508faa928c26cb31cd42858d83eccc92a672724a76883266913ec1c54bdd1ecd10a28c91bde6a8187328c28ea699c9cf79584aa8d229d)
(br 128
(k 6 10 0x60ccc36a648dbec4ce0e2143ed0a9b04590671216aaa98daf423645a15360da8f54b3487899146fb9388b11e65bed529d)
(k 7 12 0xa943c4a93a2eca9274fb2705195d2a1cd1b5e810a912b8675da5439af53613a7d285521822f6222f636712a5ee12a609968dcf44ec964efb1533c5da0e27d2a6ed2528dbec8d846df6912a68da1537494a899c9c4bd5349e66cd07394bb5422cd1b1672f0914a90a2859a5ed4c254bd9d933a9c9c5e84ebc51b1361e243318e7533e8cd50aa64b07)))
(br 118
(br 131
(k 7 10 0x27f191192a4bd97c948a8ad0e6319f454cbe4af123211a42a862a2f519061274faa992839a3459a569b0b39f88d26e562ec8d26e072f4aca44a8994a63a1ee4ea1442ca6322661369594a065e99c32c4da5471989e62a07d54a64215361f553292f64b53)
(k 6 9 0x10924e1e24ea1c46a5d278fc0c97a4a485259392925e954d459a4ea98f11ccb3a3c961e43c92d1c65a4b278abec13a8797842a5287253277d9ef19))
(br 102
(k 7 10 0x11112af715a7cbbc13d464de4c5329509547919949e22a48f2324da548c8bd4d9527da9c96230722246d07099bbe36853e44690a4ac44de3bc3bd0af71464750a2151556cbd11459274644295aef102a911242af4478bd4ec448c91b77c8e4b01)
(br 94
(k 7 12 0xad9cd5a1e31f13a399e3470e6f74ac442b48fa562249e371509d8884ec46ce1453993b11a3a4f2520640d5a7ca1210b310ae4e8fb4267a951552127dd14e678ab4a394710fa395e522253b2588bbc8aa4a15277c944aa762227a9578c1c92911474549df2542897cd44aa4b27519e226459859aaa1422d0a1cd1a4c5523ee4f15093a163a91c963701)
(br 86
(br 142
(k 7 11 0x10128292a0215e12ef0a921602406a68f21247e02155091de25e5580a666a3bc338c7011df094284c5529ac0c60c24f9232939de54c064a9d2024260e4252520284a15df1b11f8092593881a028510f40cfa59c95def1)
(k 7 12 0x11f319572acd4a946c9ac24939de246a94d491907a9d348f92799a0f3b2421566a77952994e893a0e41ea6630d2a9479210e20c75340cfaa90b3a3bbde311084bbd3a8d9273bde2f91f6838fb48e8a44421d2f45be6362a47dbe5e315))
(k 0 0 0x0)))))))
(br 145
(br 67
(br 119
(k 6 8 0x1253ec7daf4316827d888ab64af924a7d87dab59a2b422d5a2a5331b6284ec95111f61ad331b5ec0422ca18099629a4aac4968faa16084ce367b5055a4dd29152214a980c6d32f5)
(br 129
(k 6 9 0x119404809ea1032f5093a99076a85eac126a24efb2133739901202fb11f3ee6a1a6321f72f1f68fd5d53254eab42347d255ea24a28afb49502ed5095a4d48fc747da33051294c5f692bb53acb)
(br 124
(k 6 8 0x334928a1768768e6a17ab043b6268a88b1ea929ce1222b09494fb8d8809f735153252124d5f692b153aad07dac5ea11550cddda1171546d5acb)
(k 7 11 0xad8cc2425e8da8432a2aad45c04808ed334bb4a8cb2b64efb1ea22e027d81ecfb194950119afb8882559a76bec25e8dc758b0127e2033f474cd8dbd53224e49d3f8d9114ebec4d53a13245cfe370156aa488a1225e99445f63ec3ed524ec442a44d8d72f9b93a3ec8eb1636998091324e8dbec3ecc58dc055abd))))
(br 141
(k 6 10 0xad334bd1f2334f92f4a9316027dd1c7793f2f46697af93bdf72720a7a8a92f499809211492560a80af5f64ccafa2c5e99afb265def7)
(k 7 11 0x3d47aa034d1829298c44cef7aa0299202bd0a92b943a39823143eaa46726a42946771424a8fa62a5e5e1db194064e3ed01305ef05113a38a3c4d2e3e4f53ee4e142f911356af4888bd849f6957b83dd5b1315b11779153e426626f517b090a4aa5ea3ed193d64f051f68ca2625582f740d143dd2124e7ba8c7aac52a13f93c144167ef5222f75491123e18b09ab9511f6a93168f255e9df29)))
(br 151
(br 61
(br 81
(k 7 12 0x3ec66c047d8fb6687da432915183bc5da424849f64258a5d48478bb60a950fb66878a2c998e87d88b629742c925509f6cd8284a9ea50c14fb2530712a56bc5daa91093ed2a3347d99b054090906715d9afb8d8569da82c4de2f920a7d929838ed494f912f0924a848f176c1c4250749e528d87ca233d4d5e2fb4a8fb46c839f6f15688dbe44c91b48c14899f6f16284258a3348ab14ce3ee4f1b3c602bd)
(br 137
(br 94
(k 6 8 0xf141c992028d12e9b31422e52398a2c94fa20afb10e939e35580810e0a9941d8aa9222848809f684a1e3615e990ee21d5262a2c62a5de2ad)
(k 7 10 0x9ec14426524ca0aed043bd51a62845bd4ed5884dc14ed3154222c47925789d44591e315e28756be446c439324cd2ef156bbc21d292663a1394cc758a3c43a8fb4950ef913f1e3254388f3c5331d568754a4996688b3ecc51b445a563c47890e7e4ad3fb69f43e93f54d8b1d0434792e25d16cd8289fa3c750f540a6411f53a8c14265054a8752655af14a5daa9))
(br 57
(k 7 11 0x424ed4ac1ca3a2c08b25de2ad88bbc5497a414f514254c04548cefb4590977ccc0fa41df70520eed4a9050da3e8fb76917210fb769ea62be47abbd424047d9da9524a116877dbe48ea22ef2027daf55a3b4fb41c4a5f64ba2c778cd3d5057dc6d5353)
(k 7 13 0x15a7690782a543ecee3ed16a9105445f683af4888f156be4848ad88bbc808ad8c901629253b446e321f543054a888bec8c91b7a9da66c1465c0446e320fa23dda66c15f612a3e99b05838cd4760321066c443291f057d810f6d92ca492bc60f3f5482a60a4f52588bec494c5949e30715e54c057a0f156c05df33))))
(br 89
(br 118
(k 6 12 0x3ec494f54c8a956c4c136c18991940e0f3705452da48bb2167e714a86545497215425489b2a53228583290fb4aa322153620f3f2bd528f)
(br 130
(k 6 9 0x7d252fb0a1329093ee36850432ed2a1b47d4555218b2519afb48a3c22d2ac10ca8a842a6ca97a9151166509a9162a644892512b01429251224bb148dc0532bd)
(k 7 10 0x10718a5e95a2f64a236bd0bac54cc042b6661f4ad9290346c5098298a03534cbd4464ef399015e847ab49962c2492a127d8a947a362a48d91ead20e5151b7da559a12a20e7192ca4335f67788580c6d7b11046d2afb6690915e84c958a60941425251f71b10962a3d5af9)))
(br 129
(br 86
(k 7 9 0x1da8b0778e877768fb24a8083ec7626a9222ef45a74778fe1ea47511a89fc92a3a7aaa41963aef45bc45497a1ea929ac80a264052588ccd16227454de1224b117d89bbd454c1c3895250c4ca292578bedda73)
(k 7 11 0x41413b3165bb52a2049532cc17aac476876cfc4057a8b24a3b52a80a750a2f4204f12764a7d404829da78a542548d45bd532a90a9254e612a549cdda11a8b4c839bb5820fb4ec144e91a2752a4752540bb596a1))
(br 57
(k 7 11 0x769dc849f63ecef3324a13b057dd4c1f680a34c5508fb56a2c3b476bec3b52af55888b24a7dd4c46c4cc550953226a99dc628c589a2d5af920222c1173588d4df6bd2367d8769f6ad056c4dda222852b5f69d3b90717a569074047ca0a8f2b53b251ea6689d8295a2b57afba98f53ec4ac44809557d862be626ad45aa442844d16216131d5088b2270922688bed5aef)
(br 137
(k 7 11 0x24b53062a663a829db3f2a61e33f628479e33f76aec7aa0a76a6a315322029d3c55a8b132a984a98a990a9315e2ad45af4608ed5d82a6364e892aa4c578ab51613695234ed2b596f91525e878ab516ef)
(k 7 13 0x4eaa4bd1dcef1f6778f522290becef4c87ca74445f6f156a2c7797a1073ed0a1f51e4cd4d52202a93bc77a0224b1124b05405523ed9a9d11154932404ef56bc5163ed0540422b5354882c649298a4c95afb405164648aa5597211f683a02bd3bca733))))))
(br 89
(k 7 12 0x2f4c52b483bb48d982838fb1528cc1dda1272a51ead12acd889a446cfb27e3e9f70708583982f5828c122a4de330776ac482a063c64e47893a6e732028f20281bc55a3d58223c56bc62215a4cbbe36292334c54097a23c7354c945e98b090f581a6494bb60f1d24e8f9f63292524b1f07f4abede2495098d8ad24a95608bb15222b2562c7d1ef9)
(br 129
(k 6 10 0x474548fb404ef4ec444e88e93b053b542c11da1098ebbc90a12929db373988091177c74ed4e91128650ddf1d78ab44a97a54a2a153250a97aca63a1a450c748aac44a52a8d22a8e94192aa5db07)
(br 119
(k 6 9 0x15a4cbd450839a14998dc0439a37090c6418509bd0939c1c0c639d0cc1879250ad39c2636f912551de254c92bc4c64188b0b3093ece61e34320c569cd7b11)
(k 7 11 0x274c50fb76a0aa10cb1ce12808ed7dab40ed93c660a80876b2c49d96b12b5f6950ed7a92123e9fc95f646e0213b2726692c6e0a13a8d8e7013ee224151d20b531da414ed9ca0e0ea912724e1527362a0b1b23711808ad0a9274c639c45f60ad2a49531bc44e5528383af4182569cd1646c284c592c064e304ad4061e49df60f156b143c55a2843b5e2ad6598c569826591119709b09e2495098da0e3ef9)))))))))
(br 94
(br 127
(br 81
(br 128
(br 49
(k 7 12 0x8fbdc42cd68fc1c24e958f8858ea0a11a958698a22b070ca1a52b1f23a349acc5aea643292a47c4de1a85885b363e959c9152571f23e578aa4da565997ad44091d4291f2d4850b3a14b2214d7352623594b77c544693542b165f091358f95749e4605746a5697cb622fb)
(br 170
(k 7 11 0x26cd342c8d23e47e2234d0b83d74214d2254779c43de366946a9c4293151c917c8574693e1477cc6c698af46cee221de6f26a77a4e9f48e5efb10b4690a10a572a66f25e15d2a9f02fe1d2f8ea34e2b507ca6aef418314d39da168308324616772b8770ef5314eef0ce4bd5334e8e9ba0e8b37834a0c7712f8296a2a9c4428ee2166941a553e99)
(br 181
(k 6 11 0xb5abcc469a165398a6695393cb49889f7dcf49e927988d349d0b24e85a565b1110b9884cc9e1a216f913646c363f391f65948fad4c58e84091ab50775ac7cfb3165a3160b2f)
(k 7 11 0x2749912f48d52858751a5a68b1f6939de6998a951f6938f7549de4bc4d4d33b6290985a1453921a784ac9e22424fb8d87d95c6b42e5e8d21a47eba11a78cd462c1497c5482a3e62d7532264c526a6526a8aa36124d51f2730d5a88d2369f121829239acbdf64d))))
(br 134
(br 136
(k 7 10 0x23e196168327293bbc42d0624f554fa544f9471329715cf746890d56174f1a68592706596c2dde0de31be441a3441c2c52c20d54f249cef42cc29f4aad4555f21e5558e8952d74525693c0d1aa704aa7e762e4a71214692131a5656fb)
(br 131
(k 6 11 0x15347476c2c85d8422a7922b2984a44a9a3a45652212c504b95a348ad4d1d1de9f3c89595a4fbeced3184f8ae833b617310de7d862d1c216c62b49fa598e1321)
(k 7 12 0x2125724e42cf225485ae4c7310af34cc220c85bbc8590b2ba55020fa4692b40d4d1d5388541426f214c68a651023dcc29526e34cc24dcef10b2ba5502b51379891d4091d2a645a068d90a9ed6534a8a63371a7211719ba5634e43532a2549de69a429f1299b9217bc2e9e1a7312046989f82c84419ee93c2ddb39)))
(br 131
(br 98
(k 4 6 0x14790c147dbc40f34723a639092309)
(br 92
(k 5 8 0x222fb13f094acb456a724fc54a194e4854927df70521684a5282898ce47887198a7e2aed)
(k 7 14 0x2bb1542445ad4ed13b959dea99bc76a3a6324e1c6864b4b53b616425de9f0319f51fb0878c7ce212f38bb6721a45747d062570542494bc5112c90948871243273bd3e17476ce48a9db0b24e85a7e922230b212594a1a7df7152869391585bb6629522227e2a15588a344451a57538f10c7217d88d1de9f1153c90a6384885cc5daad)))
(br 125
(k 7 12 0x1353e5151731103092e6784a36096cc4ae25ab399c9731a54b988cac938c52e47ca568e25e7cc8cee111415153898a952ba4493911a39112231f11b9a911a195d2a15c48c9c454f2975ca7c4550998a428892734cef789152228acd45cb4cc512184a2a5549acac9f1ce228d2b9312430912a5cc44c6ad)
(k 7 11 0x14f14ef114ef912156a3a4552d47523090969a54e4a6162d4ad8e91b16a5698b1d7c819e8e1729f3589898a9985d3c42e62b5236a78a92d29c53ae45a86f53cf43ca5a2553228e28e6725e167d5a896be54f31889152e4c50c631496c4498a6f1533d1ca709796a9251e629bc2e12ef)))))
(br 86
(br 69
(br 131
(k 6 9 0x14342ca19554354327e16832a647478d1478c55524b44de3a90d4c42cce1610b15424aaa5b1111f96a2af1a198c85a3e12f4ce2a8ea144c65f091e28aa1a8ec7cc6d3)
(br 134
(k 7 10 0x8d4d49bc2c28962d313599a06858b169d54146428098c8195721e8a549572668718e6a20755859a71103acc51a3288da2a5a21c469a6b110e85c46aa1ef372070b27c2f94e873c8872133712a5cc44c743)
(k 7 10 0x10f1b22aa92124ce233512d7ca121c47923696d56222222e6c298a3455531a99f2718ad0c90833a7e22d31e284898c56861c4952e6226310b34c634288f91f31a565a06715343c6ebe8d08d33b4e2a3ec8d0532551b5707332a5a48c7dccd1a4ccfb31cbe6b01)))
(br 65
(br 131
(k 6 10 0x77c54778c70d0f29f10d7792d12a46c34c6554790f30d4b53e612aa8e9555161a2bb3b8aa6445477c3676a721a23b0d7792d4750d59c6369c2415f0b989e2ed)
(k 7 12 0x424f11e2f910947cc64d49aa6509abad60a742a133147e3629c9962c048494e456c212e9929eaa3e458c248a9398ebc41c68a53c8da9eab113e88ec24f11e280a131b62bbc579a615e610ceed3190b1a6b1246aa030c7cc6859df634b4999dad3b58633bcaac2caf26685cb4d38890934d2d26676a12631a688885ccd23552161d66618b6b163334c87ca4469ac6121a73176888bbcc5539e6870d))
(br 57
(br 83
(k 5 8 0x18a4ae867795c49cef0792235577c6c88a121c4f34342a7c1e68649d35314a92aa3cbbe3687)
(k 7 11 0x222fb3b47798a1df4346c24a19526291d44488c25de5720286943968969144b65f217d9da1e49a98aa1a228911a455353165e618498c88915444f938888a872d26b1b4a91b4b6024351b25b1177880a3413522c507948bbe122550d76a1c78a0250e1a23688bbcfa14388bbe12768ef34c445014266a26b09445a72f03ca56624b6220c258a56134325aa3a4e9ac6df69f))
(k 6 11 0x3b52a4c98ca18fb83a463b90d40480c1ea64c48aa1ab921a692644860e88c24ed12f9d8d2fb31a5c8f8ed868991f50977888cbdf69f))))
(br 76
(br 65
(br 131
(k 7 13 0x2c455672214974f8236ab15475122c477a16b54acc44756a2d49f8aa0a1164ea7cb5aac0476a3a2c43c9169f8ab444f85a93a5f0c2429224ecec68a868b469365ad5249ca931915262b51625aa55de0f3150ca468f3452d44a9295acb427e764b6ce6689dd8d3345d56170d)
(k 7 10 0x254d323aaac0c47515a1a56d109ad563e25b6b18c2aeb569d56630111fb5833a367649d2d19e1618d0b998a742e062aa82d44989455551268a74a2866ad5334aa172da1c3426a8a9153e8b54acc4c57791518b2b23a8acc5a216a8ac7c5a8b58ea2b313147793a2153e5ad56031b))
(br 105
(k 7 10 0x13efb1153889f4aa0e13e954d515475df31122c522a87877a5c8b8e878a23351df1d21f155791d45446e2afb0718a92b1f4fb4420a1ae3b5bab88abec6b3384590eb52984b5f69f2a64f9532ba6c8a9559698a35a1e360d68726c5aa2e0f01)
(br 77
(k 7 10 0x8b045c1e1a2aa4d8088568a7c8ea0286916a193131433c345ac049ca1ad1a994c08fd5e5f014385a9168729c8c6289122caa99e1a22c9168c0c868f710f530575a95f2f8092f4f826afb80ad47d9a28092740c8586c44ce0ceaf07d4290145a7e0e63)
(k 6 8 0x632548aa6a8593547438c556241c631c53ed112a194952a4254a70b0894f98e0f0d09f4686554a1615285cbe464c52b0a633ccc3eccf2f21641515a9c1cc701))))
(br 66
(br 131
(br 105
(k 5 7 0x27431a0c34562972ce77888a02b5a9a6c344b98a854e67398690d8e91f476028b)
(k 7 11 0x13b0d3a898a1b29237554fccc3a84fa6d432aa86a024fc2e668b20226701548fb3b44adf676d4c434ea80ccd094d8710717d9da1c5014594384a6d3e632862135f50d3b95885c551d26684c35de49c9888b86aa41633329d092761aef3790921a9d0b92250d45aa4c6237272628690d22cb5346ab0b1573463625288c2cef3ca12570aa424ed21ad12fa753e83))
(br 141
(br 104
(k 7 10 0x77a0c41a7485901a9a6c418b121e4ad0139d4caea70e63bd01418d320c99857a9a6c5392a73153399063eda6f121e919f7099a819e469b05115ce22aa7dd4d23779cc2e3551f5de830e6418fba384dbc48393b4e2a9f)
(k 7 11 0x9996a13f235382556a1cc8353d562207d4fccc98ad44e51d2629f39906a778a12ef048ac52a458ef21d36222828de111a995e1e735382db4c14915eab152930527af14a9cd3efb0ef3148d538165de73262830ef39bed3e3bcfb0b529e6262c74538699373d7dc16d620c9b11a62a464769248d3b778438de73a9a9c4d92714e5a9f6ef3992712a34bbd063ecb569a7eab01))
(br 105
(k 6 9 0x2627112eb9015cfa9f98972ef1064b9363bc4bddf354fb444f841a7da27d91d27caba0cb999c347dad61169d25c9f3189b27da301)
(br 65
(k 6 7 0x212556073124e18d4395b444e90b33c043bd0b5893350d0b4586327cf214582ccc9d89fb5a9c4fa1649d0baab453b0d)
(k 7 11 0x274951de0faef8684ce86fb1f6aa9e2ef4a87dcce023bd271f7330794a8e34368a7c77a861bcce21a80c9c9dbbc3bd2a869a3434fa9c7b9f6434869ced63bc7bc36524047b9d481c3c5aa1c3dce69f688d12e53326668a7498899a7da25cc24a1bdcc69b0b93a93e8785c9d4a1a7df62063ee666727e1a23b2f04fb444fa5e637dcce028b)))))
(k 7 13 0x44898d4d2b4056a4fccc88a0a78a2a489531da8ab46728e8769d50127d4342e668b15e0ce80a6c9d26280aa450e5a7890b1a24b573438a94382a7d16630a70ef41666539a2af20aa99c829e2276d545494f15415124149d15545616416868b4f905475111da77cc498971aac048a9153eb456a831524183ad4cfb20245498c451d406a6b54d8b52748aac482a3a4c51f80aa516d3)))))
(br 133
(br 131
(br 118
(br 86
(k 6 7 0x22e6245682b92aa45527a494524b55888652967998c3413f3faa94510651c9e1a11693d2428cf22cd535788545cc62af1)
(br 79
(k 7 12 0x4acc438927335a3251054588aa4b2d4150608b1e62a92d0450d164bcb4a4c14f61073122b4347d46b924e2d48522e72215a208328eab274962205a954f6519e6630d12a20c4c506a4aa67b0f2a35c83e9314590b156888b1e53147c524b9254c62750651c9e1af1)
(br 156
(k 7 11 0x1250fa54e4a2bcb328da281059947314a851a55a2f113626c9fa0cf627e7551ae44d8a92a69b3d8f15184a98c1f450cc69558a2c31a6cb31023c4814c52aa33389b254a30cf6313651abc8b09978aaa93cfd070d)
(k 7 8 0x8521a496a631a6c4ea1ab326225a9b5c897255e27b25a17341928953c44aae6624953186a8c8a84ab465a3c45cc56622e44b57349928f114578c7c688f33103ccc69682c961a4943462292a7468bc449d3249de24952788c36aa83))))
(br 136
(br 134
(k 7 11 0x12d5144b6aa9508312d3dae68a52c4f95b454accc10aa30a33292949d0a83aab440d1b8ce696a6a8a5c545aa9de272830c23c8611e6629f07d4192d49c8933d552ab5014767a2a634b8e8832b4b50b328cfe5868a7909925c7f419472da393b0b328c97a38b328e772d146599a610e89a9d16ab25)
(k 7 13 0x2e440531ae9314066614327cfb29146b968828cfa4fae498ab68a3c478a640ca7d94b46aa4056b2d04c96b01127aab453aa2c7445a6228c9f1464aa05a24c4b09f44fb45731506319ab30e29f09f6690f674e88328c9f5c85ccd31f4b9ac2b3a29415cd1c4393f5590855566978b3a3d1428ca2922b34ed2dde23a698b30753190e4fcc53a51d1d3cd2c90a4e0fb47a2d04515274ed56a725))
(br 64
(br 128
(k 6 8 0x1a295166c519ab526646d27a084dcfe5a266430510a4c9a25252d5ac7454cc6344505a31f518a998c4debaa9b456725)
(br 142
(k 4 6 0x1164ca4ac516a92c344e8a5c553245546d1)
(k 7 12 0x62895a4c14a4c5420b4999a5a0c24c91733346530d14982a83250a3688a0ae448b143be8262966506a72512a4c8675f546d18a8b3266b931419ea725828438f62148b264c65865333033c16a7251325f546d186ce4314d196941173491321074151b44628cd244b0d1567258a8ae9f421692a0ae448b146295359c960a4852d106b503394d0e3d899418791e2638aa43330a39cb44b090590c961b47)))
(br 163
(br 46
(k 7 10 0x46c59a969689cd4e8325099a54d196bc42443c9f692525416884a92d4ccfb490a99f4ada0cc413f493e845a8cb34889598b45e315282628f10fab9a48a0c6d2d808a9ace4b052622c44abc4116f13183e985453cc5666415319292d02bdc50692cc422a83b8ce5a30d)
(br 28
(k 7 10 0x4048e8f1969214c61a992428084ccb5e35d1e24e480c860a524f12e62a0b2165065ca14ad1621e66290a561b3323a10659a7e2a43478c55320b93c53f1551b4468ac25c896aab1b25ab980831a6c909a25cc96d8cc25ca0c9889990ace1a2e4246736140420e1a4e8635cc860b25)
(k 7 12 0x22aad272173398292d788b98a862a8af113158c555a2749092d8fbc6ba8b25a3160a8a882c048acc5e21072111666cc61a99262476023c53186ad48d8c5254997891b8e829a8c51932838689f1224aa8c78a1a998ab443bd21282a5d4e020fa6296761828b1a0c243454cacc68a4220a69b0a8e1b25)))
(k 6 9 0x4a93e5255b2d29292c14418a9459310c641ae32d3c53e2652522c969e34956c3449d664c51f0957893ab3968b4a5b4d1df4126259d4e4b01)))))
(br 86
(br 134
(br 118
(k 6 10 0x98a1422d321ee3193969dad2e286695199449e42a89213dc2648b98aa337a1825e2627c975cd16227912750d621132e68b1f28a20c952a87b5cc9e2355131a185cce42e672a1d163e173454e64ef1)
(br 146
(k 7 12 0xa325c8b24481a143bd5e698309edee5466e51646651519a9273dd1d8881fc975994c25ca67b28e8e9b8a8bbca2aa337919e47ba4e91893921a5d968e09993d4493d86232d04a88a5748a422144b9ee93cb415e61778519ec9f7bd162355)
(k 7 12 0x4dc1fc9c969de4066e5712af10ae5152d4b9943be8689a464d495516227b0ee07931994c54bacc969373dcaaa2a2c59891cfcf6146b93bd3e25c9ba22a1a36570777889aa63433caccaa94344de215149cab555162225e467b4c8a3a22f13dc5ca7d174f0c60c6f1a1a3625c2ba45664587ba925cd0d1b9a877a1e463c49694778d0c7bc6cba28af107ba2d44d30f65c87b4abde2333)))
(k 7 12 0x1351139acbd253e4a1bb428d2d978a310e319ae4b011254549ac25117788524f2d0ae43a46314b3a3c96031b1154949ba8735848505113ec5445496a5cf7097781ae1225d3745cd48f86e28296d9d274dca0a5b1f31c9602262a322a7ba2ca4a2292a5ddab912aa291f8094116662a3f013bc4cd2f77c549ca0277c768e5549912f49c97a4f5596c4e224dc989dc266628715593c4498cbddaf1))
(br 81
(br 79
(br 134
(k 7 10 0x345253b43b8f133d1c4c96a76a4a9703ca5b1125b254b8b54949ca4a67a3bbc4c8f14056a20da22d469d3cd13b4689dab99c88508568a745ac045993a951a2b988a4b2709588a4a222b5344ed49686495def7)
(k 7 10 0x1e2712361e53a174ed4d5e29526ab91722e63e0ce9d23eb9a3a4e46c9d2e5ef250444e3251eed14e89a83e99e8f3111da3b45e245488a2ad125b095cbbc9691fa388d9381dd0b4723a829359784ab44b588a4b274e86892b470689a4912565f357883ba447521268a557301))
(br 43
(br 128
(k 7 10 0x1551ad03282788b992868bc65b6720a96c4c788ba4b53525aa0c9502888b549496cd5114b88d92d8689578a644e65aaa92d46d3978b448dad4279a22c69b3190d59c968f1f10944e5a47d2d9c88ea0496a3ad38d83907353083689744ea133511d59aa681903434b3688b52cd0384a064b37)
(k 7 11 0x51cf1125a3c248493120dda3b5724e58a2525cc7c4e973470c53a922f792c4c40aaa26a918f9252365c91d78c7e8e123257b8849e32d45484aab251f292a2b394766ed123a272aaa3b25272ed4b878a5488ad4d149490a8a92a72eda392515528ea1d452d92a451d24a769a2898911db55a7ce5ee131b5ce44084aa0672b51555c5068e8819cb440f291a893947662554914753968c966f0d))
(br 61
(br 123
(k 6 10 0x4e65ad10d140c4ca1a361de9147503250418884a9f4991032520aaabb4d19c9258e9133bc95495230d)
(k 7 12 0x24a81444ed2032f2020eab91f2a4bc6262e4418eaf10c2810eaed8f848ae4f124a494c2817792519b011de92a028122a66c34091a1a54838f91d54d4377bc4cf47089bc6022028116a51e4a4e5db0d09cc352d3e96a1f5daf121276ae63e4b49ca5e9925f252030977a5c20462bc488a4a76ae62620b390ee9c89588a6478a629ca22b5494888d39cbb61a21a78905255254bd029912a97ad60327))
(br 128
(k 7 10 0x3c4b98fd1c689332725a82cdc8f85aa730d4b68e21ab521a9993c4425e3e26c4a90a4e8b340bbe8e9386524e42a74b9212819bc94496de33899939254b492885194a5a066b099b8344ee4bdd4af5c86893240cb45a8b968cd5e32f)
(k 7 11 0x3e4ed18af102548298972ed86c444c5214461a10a714e8869047d408f75cc94495025c849e5b133bde23c4526d6811032524e7bbb61a23e92b442052a629def109b869a3bc52a3e83b525a3a55030d33ce46289909bbbd6a8186878bbd274dda21274eb44898b577c362205554ba39962268c34389a29d0ee779237ba4e9b87d14b416a30da393768a064b1d)))))
(br 76
(br 136
(br 134
(k 7 14 0x48cb34fa5513061256aa114a19e6965148ea8a6528e9578a0c9fa96246730112514b2a4f1419254c607674394b4e52d4b9254b41e31d48e7e1fcaf9ca5a92a1c419dc7899e8eef12d14540cca9d13e5a9e506254b310e838d84a96a870c64fa6cb33384fa026348c4b962548455a8953ca0c48a03133dc9c8e92225412b2da198c92acd3ef7)
(k 7 10 0x8ea742ccaa996364ebbc2cd3aaa9228e89121f2909f59a75df25226928832630f94841bbe3622cb324b1d26aaaa4a834e91b093cc51d3364a9d4fb4447cb30b53b92e4394c5999c40e6a969672f4e92715593c763701))
(br 141
(k 7 10 0x424788a3a46f992b444da4626a43cdd0620cf71153c66a8759bbc2d6a2a1d6648cb312e3a22c9b10eb34881acbab34f891a6aef1e3470d1a39023c5313466a26c989e335266b5ac50f372e26887cc8cd146c9d070d1a621d061dc42a4e875993749c8698a49d668740847cee99a0c9298ad308315e489dcae17441a050eb3a39271dc3b86b4364e9f125b393749eaa6292786a1e4701)
(br 151
(k 6 9 0x3c478bbd0f04095c7192882a058a48c40c54f168a44949e212576a74f168a7c49c409dd664246344d0305ac2502b39b881cd5e301)
(br 79
(k 5 7 0xf714749c678095b3b5a29d1da1ca46247670b333d1dde18c8340e4e24268d0ca1acdef0d)
(br 43
(k 7 9 0x1019ba0cb3a3e20c8fca61e16729435ee43c84c75019bcd42a506598a2acd3a1de830914ba86454ceb386d1c21e8f98d5e404914d886a02b5419054dcf712233d1c19e8a81c750159a045553741a1eed)
(br 67
(k 6 9 0x10f203371de3e8ed4063e629012035351566810654190135891c058a9d11d989a25ae021849c99c68c749116a96c063e23b514c496a445a89c99c9daa94796c05de19c769eca2ace4f0d)
(k 7 11 0x8ed0c8112e1dc97878970793bcdd274190f25d2712e424ef37808fc2869d314989271854341c35014b8424f287a02b31028693a833bd1c137371d8b3408b34e8b31063493657849205670d1669da399c7b9273dc299df47067a3c8ced868af16a6718a3ea5ca291d86bdd027b)))))))
(br 136
(br 61
(k 7 11 0x12524a1524bbb6aab90fa22aaf25d095c8579ef552064aef1ee0855cd1c92bdd362e53ed11558d896b4468c9573011a6549431171348e8e55476ce45a95f4b1daa910689bc50e50d2314545c4cd34b9250a927e8a4a9f44a936549553c45c9e53eed09b55626808894aad64e25c51d5e96c95de4cd4307d106ab131133bd365492b391134b9371d095998af92a442e2959989518e8669a7def0d)
(br 79
(k 5 7 0x27525236167254eb4468a370124a808674a84e99c41c6e4e4943ead5de18caaacc92b4def0d)
(k 7 15 0x21e80906b32a468a022f85f3b9161253b4d1167a5a8e346ab0db58d1a19dc6741a743bd252870d404be47d015ca5c20292cbd3a1729d4252e274ce4950d7ba6c3468e1a6a1a3747548b54b9091538093f8995321b1377d1ca1943869de5554389bdd36570b577a4a275a244d251229516aef8685ac6c255555ac360287)))
(k 7 11 0x5a8faa9090c34d14068e40a6c779ee1dcf754868c950d405273dd367b091a6c26af14aacdde0faa9244953bc4aad448c961a08d91a2c21b234d92ab528e4aace028721a125345663c5070d10620da61dc5a9a26759c068e2cc254ef309319284192af15ac348491f3bde2d19a8ef1164d907010d193c36469f))))))
(br 79
(br 136
(br 92
(br 81
(k 6 8 0x3dc8a87d82c1c3ee3f350fa435da0f29568c9c7691620ef13e91549483d35223ece2a90fa0df351f684c5522127aa92741e5a3ede34712396bdd2aef)
(k 7 10 0x1ee99905a1a068b20a4e93150d16830f277851469061079f8a78da0d5241c41e8a57d078aa34979ee1ac7118e3e18c7183aa44ce5f3545ab43b5524bc8fd7c831154168f07a18a724e22e0e63a9848a6c979f682aa52728e4b94eef918fb135a08f278c7c0e2634fd53071073cc9e667b))
(br 134
(br 145
(k 6 9 0x404ed255450e64e85a9db4713b334a89927503256022a4b52142a90a9d15a46d0a7353c9c2d5031474535a8e2746702c9e451429cd4eef)
(br 169
(k 7 9 0x11d4cca387b99a54265334ac04818549ec8da14e6a7054a14e68088d0633d89951c9d2af7042a6e0692899c9c4cd259fa6d2b071252d44968e7bd144b5328394778a564e2544aa9c5a9f6f78d93b49e06ef)
(br 157
(k 7 14 0x41cf720e8315269c944054634c69a36344a793d550a404a747c519a6f73be6a0795190ad11de7d5adc451933345060f719e4e4160f331ef433182b48583a0c1a30741a8d1a28d3347d075491f3dda6494fb77d147d8cda188d2e624603271ef433992741c46a871f09d93a0f334183c4cf1f41cef5982d4ab2720e8f9ee8d51a54339460ad39a9c67778a74ce0f03)
(k 7 10 0x77c9c93cac4ae4e2153677acc9383cc9c2ac7cf63be0e3bd662d68d20e7ba42a913aef51dcc4b64e3bc951da1052a733d8fb34482a4a93bb493876a4b2782925969f69531d0c15a7326dee2a49b8387b9e44883e9856a39a6c3dc448fb053c48639aa4f64147d83e99a95a1bdc51495b6c1cc733))))
(br 120
(k 6 10 0x1c43d9549b13fa9c1c5a9f653bbc538a2d1da63b4a727ea98391512f8a9477d87353cf425697a5b473e92d7d88dd4d0353d55dead)
(br 78
(br 104
(k 6 12 0x9a8ef34e4a990e2404ef2aaa1c1d061ef4303ca561e7bcd480c9ca9a4a48e8aef3992519a84cd4a29c566203351ef2569a1439935106b54964e6687bcd47da02779ef3d1ef554950a3bc2a9c52aa3)
(k 7 11 0x7d9668502bbed0a7307a81a44428839de85988699de991f68592a245994726af75192783892a145a848d1e4aa377a544488b255462343ba4459a06894c8552361476f9daa75b0e6950496b635c9d46598b539cbcaa9075ac0ce301))
(br 141
(br 128
(k 6 11 0x9b11daaa0a155a6a913238ad4a3166476aa34c28cb33bd4eb648ca32ce5e8510a599469510a122b311aa3978832cca34a95c4287dc14b50fb0e2b5a9d565e26c96a0b2716a68bbd2a73)
(k 7 9 0x854c451851e6a7126a42952a739ab4599460f23dd4738cf53139a544288315d2a2544292aa714e57988b31f6424fb9e8a71eefbaa9cd5aef12734e3e7d84a90aa377841a14214e24aa8cae16a710e28d1f63ddde850f77793b8f8f77da54e6d1))
(br 148
(k 7 12 0x29cf7136245465705a94671a1937070aeef09ad1d2a53829cf269bed09778a725e33946950b5214a926d4e10aa9a6d2b070f227687a561269bbcaf310c24d9550fb398f7599e5de184912a4214573cbbcfa43c87a674714eef1def7073a39ee6994610a79778a93be0e5738c945a8f720c54d2f4db4d0a2354625aef12a42c242147a46bdce6d1)
(k 7 10 0x24a7128e538c229ce29512a388a91c535a394ead0959ac7c4a93d494e2f70a73dd0a4bd2328e214e3253e92f07b539ef234a9090e259c9410af791a5efb56bbc48d257b8f71f6215ef237789511a69c242554691bde3ed1)))))))
(br 118
(br 131
(k 7 10 0xb922b290714284cad485869729b1418aa4a2e65286831c550d4a5e2a912a28d254c4e2688929c53a49c19e2b4340c38a8d722a52778cbc8a88690d4552978a145ca2d364343ea1a504f15cc552949552146b927ef12764f53)
(k 6 9 0x49d1f24b0f17215b214144a4f1688f156c3e5e34ca30e240d5a7311238a743887151ae64afb28e988c249c9b688f11a2f71a2788d192c9d46554247212c64e699e469bc55b0d))
(br 130
(br 131
(k 7 10 0x54c90a4a4967697a52a92669d95520325a9c9c518c6469253890a23486aa4de2248d2c2939c44391242889548a322ce25d0632e47154a4e6fa9d64518b34d90d21a8306f5c8f1184fa38a8c1c57292a1a2e98d5246c9d4343d86338ae68747)
(k 7 11 0x1329524eb90e234ca3122714e9270e3475cc94085a394748c9b7bd252a2a438c8d2792854bdd275cc6c91893a8cb9928f11f649cb991a8e5e0d326d32b3246a393d97bec919271bd6651d237dcfca3836d4cf707da8cb3a3cbcde544d32434f4947ba4efb91d563701080a764e549234d8a3a0cb348c9f8f7378f79d86f4fe8e1f72791a16363eca7ce52508d2a5f62554792bdd470d))
(br 86
(k 5 8 0x24f2d49491a0277c542c6b212a92c04b1a38fb45525256470d21a2370d455def1)
(k 7 10 0x81a750d16669c6ca2a2a92881c9cdf2f0b334c9d92838936b31f692a02d38d89389b0c28d2a6368324e77a36b386d1c456023be4a4953a2d5452552586c8c1158dbed2a1a693878d1ddf1568855448b462a0993464f2d4ac6e023bc425df291de3bcfa388d33bd2b1b10338848c9da29d928346b32712af712a2d4959388311a958d8a93be4b4724e92c8e1aa3)))))
(br 145
(br 61
(br 136
(br 134
(k 6 8 0x8705accea30111d5a81554f552460a264a72d45396a8780c9c5168e2553221d477d89721c5192d5155e54d1e4a11d9fa1442a5b252029508a56855215258ed154eef)
(br 92
(k 6 9 0x87b45050336a3474d94e15597d452efb1710974da5419c974d9532f2288b29d1fa6c044b94e344a2bee2aef)
(k 7 11 0x3dd1d1eead3445495afb07d5494e29df6344a71f6ad7bbbc7b9f63edde544a91c4ef928f750cd33bda21acaf9defb80a047b9f6778fb3be620489c5eeef928fb2863eeaa92bdc21f257bbbda32915a49c7da9cf77793f3444153f2554e689649e9defb1df310ee3edee2be73538f73be9a01963a8553bbc29ddefb43d56031b)))
(br 118
(k 5 8 0x87c950d2261ef13929a2415095ca1aa31257b9157d915425720b1a6a42104b143d0e1aad)
(k 7 11 0x1134e47bc94898ef3dd154264b29109438c509fc054e4552d5168e202ad43bbe4b0d0539a31577a4a3442658a68c7468aab150a73dc9fa1ddf25809631de84a4a8786c6c5ca022928131448bec51c047da02b9978952e4538a72661f0d0a79389910aa7b38f79995134c549dca749e9e1dc8725a9ebdc9ea7f277dc063625e7ba44314fb408a986d4434d514d61a7b8b997c064b05)))
(br 67
(br 86
(k 6 8 0xf918b0940480c6c42522264ed29cf22223bd629732858a5c50df31540ca945c3421343869093ee3625efb43453bbe223ec445f258c35da73)
(br 76
(k 7 10 0x1f6475df1132cc43ee22d120ac51f61df0f20677c76223ee0a136779a6651a262a75f32525e474628d72f408a93bcc534c7d92735c452f4e892cfc939df553ec54b16370115180aa65463a2a4ef7c8aabe4778efaaac4911de469f3012a2a185aa0e4e49ddf1d888652450143c87830ad4a980a6c8a99a54a4e77a0e370d)
(k 6 9 0x242489630d1523ed362d4fb939a7010b14a90f4764a1d50f68829ddf1d8691d54d1b4bc5553a0d7558d9315561b2709b2821663aa78d91d4ebbc3fb4e0311)))
(br 81
(br 136
(k 7 11 0x97a3a7c901469a63bc7c25f01a8901698f934cee1f63e61b3f08d7da1a275f26777d1c7c9012351d3e6a250486a349f93af928f1d77a9c989311724753b55808910efaaa028d12aa2be51d86c9c2e6aa4767a3e477c764a234f947602f7)
(k 7 12 0x9147486927a7c04fb17262862cdc629a603390fa153012035186901628aa9f662c051d7bc942747d2e4c5488254c54e972917d92726a93d54a3a4efb316032f28e7ba721f66797bb40ce659b89134449e0b01093c7602c54e83bd37aa9277dc0449dde3466f0d8d8d11a28d83debaa0b1482c04d19b99446c68bde6e739c9373dc39834c053ac534c4e87320248c349da39ee4fd1b274f79bbbe4af9))
(k 7 12 0x49d07112363dd1b45aa48095f34c77858c364e8388a743bc57d1d7799e2249c4ebbc809278690d77c6d06a7018b019bc14d24de3a34ca926e629df0d08b20d529d7c868a02810d33be4a47483688245f32541492aab1d80a7429dde16a6725a3393a8393c36221164d99e5e3bcfb26e9393749e622a47b94e9b7dc04474b13e48d9b82751a839387c8ee9389d9f9de8353c363699))))
(br 151
(br 61
(br 118
(k 7 12 0x41c9709b7d84aa8d2712a929e25ca6e0e6704abe45ca62f189854d2b4d9a65489b2a572fb88931344548af4b536b90b94d952f1839d4495f652492a7b1183868d545489569bee52223432870744cd1788a1bed07287135cc3c7d8971530715288bed7215269c449385cc568707073aaa2a98c4de2ad)
(br 136
(br 128
(k 6 8 0x1acfb1f626d6a27ea926e664752d41449ea62d67f558992d414a796a39d55471b1f62bc7daa49b9987dcd52d41445d56264b546b9)
(br 92
(k 7 10 0x4895a11692a460b1328e56bbc1230934d2d3992b4fd464ccf12bc3368e9b14766a8cce24267073959de9143c9aab52efb24a7d9472b453a19432b53999845c15258983aa6c8295392a448a8fb92ab5a60aeac33f82a2b2b24aad15d4592d68ce54707)
(k 7 11 0x2a41643c5de915886705741cfb38a4546950e226afb4a8a3a133547626254a928ddf310ef8e8a309b5b5f70f24502152fb2443e9f72b43c34d5583873488d3879c6532508b4a93612a3aa6d2e25c8da6d6a19c33a6c69a5d5e1c441cfb4aa4a7799d46d104bd4c21c6799a2cef7d808b439ce6afb3be361df151a67da26264fb77d55e2ad)))
(k 7 11 0x911e29508abc62697125898ad246124f525122d14062aa30ce80892a462623e4955577c54495231322aaac05466f0a3a8cb20df552d6409494968e7d07124a5751ae41e34751b152251c8d9025ca45f60a4c3cbb6b0719298a122c5788d321f435cd1c8792543c62c76d60b954db41c5215cd0c4a90f5cb4cc5a3a060e0a92d5e25cc1c7886344d029911322735aa98a46d217da8e0305)))
(br 86
(k 6 10 0x44de284c55252363ed137891b59909494e7470ef8494711a31ccc972a5f61deb32124d5f6738d9152267d9df3d1f689877bece75578c44898f90ff093ece650c485314abecaaa2a9893139c4de2ed)
(br 76
(k 7 10 0x24ad3088d4e4ab33145a90524b1d998fb318d181862a230713149622ef3eda646c810fb496a7471117791183ce488c7566671156898a91082b155209d88cd56a20b3907dd4e3678ad5362d424e67a9c145a91510b55888853152782c6d6701)
(k 7 11 0x9b13654ca454936f103facd2a4da0454833ad619ea6b54d8b316a9b3282d4ceb326c54a2d0278c4419d6622c81ad53654bb47da0e2a4b334e4a2d454bec1029b8dace024e4929a30f76826ce32507dc3d6a2450f59a5428e9caccb54b8b54d93ad116a22d660fb556a6a90b5a99554aace364ec062285))))
(br 136
(br 131
(k 7 10 0x515094b5de0e23ab450d45d0c3bc56c368643d1d40478ab6a66321a1e2ad5489cca51da1c0c688ef23468ac652344894e8aaa3ead788ef2a48e840d1a671e56299162ad86a0c264953882d4e2991629512e488ff2d93892a444cad4951326b16257d1c2b64a849fddeb3)
(k 7 13 0x2cc5991b0ce8dd9c58d0cb34c9252aaed1324aad42caa4a73d9333b525206a756c342751bb391baa91b59859a6496ab44c8955a94e7b86c044c4d19493d7895346e030f056aa61a1014cad491274a99f8f14e478c749aa3686c066609578c347c831bc61a8ba18950ce2be869915a7f16246df27159c7c78a5213b0115a4c8990d6b533841a64a73dc364e434b321343125b399e0642441a9e36ef))
(br 118
(k 6 8 0x20c4851578893c8447e8693ac447e8650e4ef186ab4539625995a3885895a4ea0e4e1630d2b55307)
(k 7 10 0xb386c9ca1c7d0321a80906699671b109928fb78893bec8fa4f25869151de93a3f2542636494f112792887c24fba1c351ba3ab423a8134c9d2422ce030d9393349469a5439a9c99899cfd0659a64699661ccd32cd0b018d8c50c523a94c351743099c35628098c165522a67e29c8d2a61a8324e3f8a9a549962ace0f05))))))))
(br 88
(br 127
(br 130
(br 134
(br 101
(k 7 11 0xb513e8513e9d24e9d93e9587321d769508b2ed3250d2340d4e4e84ec9c9ccac93977237688b28649e8e20e56878875da556a9b246a985dbb4a7959391b441984bb1cd2a15c9c99c8729e06247212728ea1c419728e9bd168d28a3ed3a22c8d274b211e2bd774540cfa1cc8314e50dee7b1063dd6a5395c959bd2aa909b5492a286f74593ed3)
(k 7 12 0x9ca6c96a3a236728b16a4a8952488b429cc5491a25a93a648bb592776a0c3d951a984cd45161ecb5a6536485492723d89f20d335154ccc2448b21666d3034d3e45a5619e067d418b52154e2157240c54a0c8b0cebb152851ee4186f459768f15295aa6a189ca5654a2e667b4ac449b94e4ad230e63dd0c5da3417733438f61ec9c99c9f2ee8a2aeb5a0e6f1ed229b1ee244aba869f99b4d2ac1))
(br 140
(k 7 10 0x22d068f2ec1968da54da7691b4ea7c469da41c8b41860a55764ec4e9822760f5318249d9723196d34fc841ec674a99623c5d87b9f51ea90a14298223ce29f24e4787bd0d96576222ba6d60a54e623d111eecb41cac4e88b2751e5b51d11e42686956081368622d1e9d24ea1a5429d1a4ea859703)
(k 6 9 0x49ca91494466695266698999cd424cc45b4d7321090bb53e27d7224ecb07334d3f1b44427cbba4c841d4f691893a3c47955839c453a0e93a14c139cad2afb)))
(br 118
(br 76
(k 7 10 0x12a8315b0313ed322afb09541c1ca188b11683838cb0875da544aa2d1a176652d4458a8a63075a8875da553620d530d10334e424d5551963a34e2a2aa32c7442c34939a71565846d141568b1d10b2988b41c560ed1)
(br 67
(k 7 11 0x1071972321a0e242848e3e959c99d9660891c6499bec7dbe48587346c355a8b22a908739a94386897aaf2350e32609272335720c8ca1ad365842c5442e6642d5993c360e9f019c8b4a9a3391a31d08b1e4aaad6584aa3446b044e51d46b2e1b03)
(k 7 11 0x6723c7c8d32361b4308b86b0440d1a429064e4856888545b2c2590d5489cd4c8aa0da3071764188aa0da243486a0e5623269a543dc7ba3c4aa9ce72b07b4aaec836586991b0d6084652e699ec868718a9158c91520d074690b10b86a43191f68ccd47da1ad33da2d5b3b)))
(br 134
(br 86
(br 105
(k 5 7 0x25c19cf70957b9ee76172859ee4b3aa2c4292a398cb459064454332cea9f)
(k 7 11 0x398f64250e9527c3d8aaa9e7632c81a46b93a94348c7943a2c439064a84ca0d3e41caaa54b90874292a2b29ad0d078a8e5170b10e1f67521287399194d475137a1a64254e63c8ea267213dd7c41d399b92a5cc2c8a8cb9181d49343298cb254e6165a1cdccb81a1d168d08ea433348cf626f0323b3348d160ca46dacbb22a4466aa29e427cf24e916476135521208b3b53c6506ef))
(br 90
(br 101
(k 7 10 0x2353511f1d08d4d91e45ce429ce619d165d88b275073b1a61cc83959631a66f458a781ca440d36428a1206a9a6e721a29b276227508f22e060de34a5506991a61a7393a869a04d13bc8b40e3a51d034195340d7687)
(k 7 11 0x8b09f4d88d45ccc9c90a731521328b46a0cd311a5468a14e419ecd39c88b1df0934d0a4cc745488b1d4873e881cec3dcd33d9d44fa06876888513e42a1d4e265de1ccbb1164c47d478f72909b4f8b3aaa8f418675da1c458693d976818549a506994ac443bd0e4794e24e674d85392d160e68d06143a6c43b4c3d9a70f4a89ca2c69a6b3b2c821d360f7290da30a1da639a553ec1))
(br 74
(br 76
(k 6 10 0xa90f62bcea1d5232ee5a32a6c4386d2a4f6458875da3454d363a87b5d94c08d33b0536234874586721d770311a428875d8f71167ba355283)
(br 101
(k 6 9 0x1ec8b14c5491a7334c3788d2a481d754e26c839eed38487334df72926ea39ee49df67528691a065d9de22cbb4d89ca2cbb469a687)
(br 96
(k 6 10 0x459768d34c47916398a1c64f62043e95c339bc909ed361cc8b4686f22c3de86426ae9f69ca4286999ec732ec8e0da30a7d0f12791830a7e67552ed3613e9caab336990f2ed1a87)
(k 7 10 0xe641917291168726646555459f68f07dd7ea62168b29cfba1845bec45a565dcb6667b0f6399110f6fb3a8fb424bb4e47da128f2661167b7dc445d9162a4e669a150e11b0909d39bec07ba8a35f62349b968849229b236ab331de45b4e5307))))
(k 6 10 0x1524590e3aa0c4593e22c3ab450685145555069915222cea28a834c84c9a28322c9f42c1c4590a32b04223271cda210341b4441a6481a1cca40c5150368c4446952993a88328e8727d0acb))))
(br 138
(br 86
(k 7 12 0x264fb34c41d1a8582391a21ca72ad4d238c8fb1333a9330769a2c29e321ccd37d885c1cfb2a691c647db4e429f08d4585392a8d116717dbe443823d3b1d6868b0ea9f08ba0a12878cc0c34c299a6793d827cf27d4197626614e86872069b90e790f64c897d0d234ccea0cf2343d5516ef)
(k 7 9 0x46cd398bec4ac64f907521e3303088a2d0e1d43e94287838a112a876581768d4acc532ef2622233b21e7a10e77c44a3a4e9b8ef43b2c54d1e4593f073e81c536479161f46d43b2c24e87b3931a9c1e3ad1))
(k 7 11 0x4650f03206469039a9a634e0e05395686878ca2c4590a9aa4e69a0e022eb6a19965581a1e329f07d418a72aa993d8f140c28488d0d0e851395163225ca1a66f1aa9d516ef0872652a0994ac451995865cc5f23bc44596f915577a844fa561a70732dde08b439c4c132e07190469c60e0ea9490343dd48fa6f39658106627d28e83a4e4bd5449d9632e3e54d03478831c4cb3bcfa8788b463ab5)))))
(br 133
(br 131
(br 118
(br 134
(br 65
(k 7 11 0xa4d2c2ce9618ca978d143c52a1a56a0634a99caf22eab3916a307392a2aaccd2a568478de4f9f46942825677394c4525515844ad5677333dc644688d4296a2ab3f54459d153932c744c93e27e672711a26263b1893a7cf25784c8c7334c51715)
(k 6 10 0x23a7b15a5d882c641e533154fccc11657c566227e4e215378e8116959cc7c4dd0a32c7515a189f16d42c644a89f3c95e2b517159998c474fa475159b93b4c4308bb6d03299c8b9cc7c45c552ab3))
(k 7 11 0x11e0f755414fa8ec64f50858c8855095a4c42786321edb194a91d7a87acb48284793a95216db1928a54deb1d08f3c51623cf196c5692b309d8c841c641ec8f418b95dcb52a2ec832748e996aa49c5dcb44dd1e4ec75ea176419424fa044f8b320cfa2ec834aa3c4fae62ad1))
(br 134
(br 104
(k 5 8 0x17c444ca83083aaa149b972535554c44ed4442a5b5941bd421c9d07d1d4f642a7d06b5)
(br 90
(k 7 12 0x3d90227cde27cbb88ccc455059989627c46a0a51e9a7b305022d74d2d65491a93d44a4a7294d545ad47a683e8d34daaccc22c961334d414c24c45946d8cde1ec338c234aaa952a2aa996228310e2550644516d3)
(br 153
(k 7 11 0xc6554f6951823189ca54f705252a382ed2b2951cf63c5294f9742ec33c54614a9ea2347abc69a2a2a6a446089c9f4613dd1e0a812c6466a6a888f0ea990fa48a16aa2145551a2535542bd4459421f469246aa95a6842d249f4e42169290d1c28a8b4684c9b52a4e9474292355829bc172ada28459767b1398cdd52b11)
(k 6 9 0x939229d21459994568b332d1420cdf0527ea5a62788b396927a2bd44b496c7cc627c6f0ca8722d661f531127aaa1498a4f450fe458615dcb50695))))
(br 104
(k 6 9 0x9d23ea71d0f6438814593e14c8347c544ea9a2349d27c2eaee521f62a2645aa4e9f05d949324787b23572bb9689f2344191eb52763af5)
(k 7 10 0x484aca8244642292991728b1592eccddf1507d1be3252519081085a49be66955985da049d13aa1037d541bd3f6d99a54215394593eb990c1494a3a25a952533322623b1340d04948bb9694d0c32d22aad9991d1f48ea744e9e2ada0d2566534a688d2b6831509d4f85d5dca49f842a06831d77bd411147c663a2271d7a81f499bd69b1522626ef541c75deb5))))
(br 86
(br 67
(k 7 12 0x44606479e319222445e2ef084be49cace2614191a231b09688bc5df150f1598f17787cc6c4bd1d77bc68e4249d9a840d169d91bd491a2212a3a8a6cde2a4b0ef99a340eaf1899df114587a92a3d4959188d1966a391455751b7a92a5ac4d5664a9df4346cca4b0b332c45330d1554d5157c9662748a92af18c9271664fa3dea2231311a9508b8a91b3703ca0d3e4ac9e1aed)
(br 79
(k 6 9 0x2747abc50d1de7a8ef78a1a115a198c3d686831ed72970f12e44eace5e8d876a0d151727b08376b4e1b270ed8c82e6868da0c8dacc7b7a8b326a76a0c419ec458fa76b4e1af7)
(k 7 9 0x1da4ca548992e44dee12aa19a689bde1a8b11622c86a65e21170d7b90d1154351684ae52eef1393d48abbde21f5158689cbc50d26a40d35a08ed8aa3e6e3b426a8f59bd419d063d8993b51f0d938f91e3191e27cbd4ef22269937a1c34779ea23295768778f69926eed869a43bcf5435163be120f70d76ae52e63)))
(br 96
(br 122
(k 7 9 0x9d4345d88f23a5dc34c7370b58e8813e88f27dda40d3a2ec3091b32d1e1a8707b4a91d3183e9314ea1a837786311e4ea1a834f91d2369f59bdc4793a26d020c70d25b0f2ed2a4bc3ea1a871028693a5da3a6f5991d3b441a0420d6a4ac34504de41a753f27)
(k 7 12 0x1db3123a12b3712af782c640b3a39948526e93c153a214a29379c9375d99490a73057682cc745acc64e431c9cce18dee0c677a726543a0c939ee9f5a92d4149c85d861236736d34cc73709f1459699d320cf3927d6a13e5d83797e73452460b270ca319274860a2647d1ec6f9c8829bd222d53ef725a82854672672ecca416ba4152711aef99877dbd270da194c234ccf391a69f5aa1d2b0d))
(br 136
(br 134
(br 123
(k 6 10 0x5ac75551bc4aa7c418754744655547868d56868331823cfa830c6953bd3e8511a1434198cca27d2a5a8b52565a9910a3444f9f4aac4d6a4b431c6450e5b470b53b68616a45ca47589d552a7b)
(k 7 11 0x632cc8b4cc4c5da460f66378a541956a0f6b5898914e54721476acc8d8b5272ed339167b4aa1c4a9320f6955a869ce5da9711622d0a12e651e251d5543a553221c995abbc2cd326885993e99a2899aa883554857687b15265344549a2554c7135a818de2aa99d1b2362d5552ecce9929ea8a5a44cb3aa92d5da3c789da1a5315a8edaa9ed2b27))
(k 5 8 0x81903389df1d8c92946c9d0f78ca3da2b512a554bb7c972254b944da207b4aa1c7bb4632ed))
(br 141
(br 122
(k 7 12 0x4cacc26485419669f1161f268cdd273bd0610b47599273d92716a9b09d4c83949d0ab34f99c2151613242c34ef418851529393242a0c4ccd142acd3e1329515222ca9254a641c348688342b4420d0aef3dbdc3bd6a27c45c349a88694e3aef9989f09f2461aa91524a916859189f12a12b0d54a650612786a156687)
(k 7 11 0x2566a455a210f1577ad442a6e1bc9f106598b34fa15ef0508d26659a1e6e344b51a2b3938459bc5aa7dee0de4f99c418f61a2832cd3ef708d7789f254ef34d6a8742822d1a2368e12a8327cb39399c22cef4696a08d9f9de54a0c1ca7d2a8704d23e0a20cde4fbdd330d))
(k 6 8 0xaebe54305131599f2ed3bc4dddad10b34e9e22466313731c0c4eace1e22cb3489273c425d6693a753ef5))))))
(br 118
(br 79
(br 151
(br 130
(k 5 6 0x284b9153a497307149918399ee42f519632d3a58483a4f534797319)
(br 76
(k 5 7 0xf51ea7da1c7ac9c689524ac1c939a65555a3ed0f41da21e4712a5277aa745692af1)
(k 7 10 0x1f288c7c56a5c7dc9c1c62a1f5ea233492a4d14287d232854ac1c2b4f58a9193d61e466123d6064643d61f470b93c632971ea8cc9cc640cb320646692731ec8cd4c96a12216323444ac0e2a6383d347a8b37d9494fe0e22b07818d13d4ad10a9526a93a06cb34d3a40c81bd42cda2a4a0707a2899a0669a5469b2de287)))
(br 145
(k 6 10 0x10d2e48557c870b98c88586c146892786a641273de33434e9275c89398cd386ab420a81275ea26c1ee4e8329e1ac113a4c89d26a8cc350e2327ac147d91982a7482ae43189d2160a4cc364ecb)
(br 169
(k 7 10 0x435191058cc4486a0b2b1354342e55b193d69a3d60a26afb3d50d4cc3c3dc65c163220a87b043049d2160acb7a8319320c6952e60b113041f485319a6cb86c9c88a2a8c87b9ce4e1371549c59c753212b1125698c547a90b1d22a7a92a2547132d0b2712a4c51d42c64c610b190c122d3654cac1f485318a8a730d39c9e0b07)
(k 6 9 0x11f49c5cc3cfb04ec9e870d0a1a4e9d7a89398e1ac11313c4a1ae5f64151f10e20d323193350e0b2786c44699054364ecb1a20c7154157207b106995ac35363443e84cc867d4c8a720a8342c355307))))
(br 67
(br 145
(k 7 10 0x3d481c7c4a8d14c893bd58234503659031577abe43ecca9556a745d87cbd5824250322a7abe55a41445bd45db4484a2af91eb0365cdc10a5dcfd2a45516194952142ed2a7b2b62209bab9a7370ad318ad45c4c1953618d1a830fa2c95aa760822a8b46ab4bb12a8aa062163a2555b1f14d4467e81c9d970d)
(br 151
(br 86
(k 6 9 0x3c4fb1ea789f68b0399e28b1ea8a9e263a1878a2c658e67898e26f913732a2a7a88d274f145937234f14ac0c8c89ac4e8a3e5074666eb3)
(k 7 11 0x119119a4a062cda3070b30ca8a96b137c89bc4dea085a4acc89966d1838d14c4f53c6071d0e689873819662547312b0334c4293260c4d3a41d19132d11153187c98e2645606f59b84abec4cc4c5492b1978c3c3e481c1c89cdc8191140df640e26f14a8a9088a551eb38c87d98c4e50ab328a9bc0da2bb))
(br 131
(k 7 11 0x1ea8328a465e228a78953154742b66e215e319a4acc8f92d88859c566e0fb150b32a9672cccb1da2b4441854a0e7e152254ad469cd1622a8d46443e3e9391f49de343152939112144aab63333318952a45690a214ad4ac65670d10f20cbb86a2a14b32b443290653c363b03)
(k 7 11 0x21aad0d3868f53ec1e49d3068669c34c6182f51830d81c9c3c55a3e48b40cb320659b05ea08f59ab63222c3196645d0ca19a634e4293b061b0f27256856c34f1a18a71c49532cc10f13e446c3686ad3984a9533f41886d0c86a723450da1c447c88d86927272445e215af18abe509a1b2cc621486a548c90d3c686ad305671f))))
(br 145
(k 7 10 0x9d254a704ec9e1a2ec9d97a6413af922dea1064dd365399c4dd3653d5e1ac110da394e264272b94590695103a89f221b0533a6c9ca9e6ecb1f67a8f58284ca0b133d43de22d1a288299c97222d15c8cb44456a226311a88a6456d344a94e29d830f0ad2654d6585dc16220c69b60c9e1a7b)
(k 7 10 0x9512b052643e5ea688998999c548a9bd5137cc9c45952688fb1f7530694abc468ae4c625682a547a9f254d2aad398fb69a269720a3988d555053c4c6105789769523af55493b12a630e24aa3c4aae5a307))))
(br 130
(br 79
(br 122
(br 145
(k 6 8 0x1f5524e8a71ec7d9cc7b90d93a0d0b1b0e62750621a85538a1a36fb24e8cc352ac10674d4a7878c12144ca764ecb)
(k 7 10 0x46c868954793a8dc9c4853b54890d4e4f0720e40cb393cbc428b31ec851c60e6590326d190a7269333ece32760a046590d6091b24e8dc350a49ccb46c388fb2664e31cbd3b3513a3c43eaa49d152858d84c90a3ece2a983893a0c6365893a0421506598e71b12718d2b0d06393a758347))
(br 134
(k 7 10 0xc11a68392b18cd3889f449cd33eb2c8892765ae4598f665923609338381be0f3314783becc6264cb147378a720461a28a9a466f48b053629c1be667b8939cd4ec10a793b2da6951526986911e1a453984f67b9f6221a68126aa384d9a631c9e8a9560888a6ca3aa60eb5)
(k 7 11 0x46c65a220f68725d2734e5e26c4dbdd2734e36951964eae41027139849cde88ccc445494844dd4ce6444c6fb4a893a757307182888fb97a0e0de7db043de6a426471b368851030717646cf742c44fa12b3ec45070734a88ecfc9540b042567d88a6a8f5a893a150724ecb1ee48e4e41d27245094ab0434d529a92795c453b19)))
(br 145
(br 101
(k 6 12 0x3d453c345ccbc464f59085dd4e1b2707ca84959f43ebd450c6419c7f22caf469524ccb54d91d53c366e6f0bb22dea3d5f223af54660640cbb0c681c9e1a87)
(br 96
(k 7 9 0x2d4a712748bec8185dc243693a914ac644de067c9431225dbed2a3e443c0d3af509d264b5938f50ca878986510e9d11a910591953a5aa6e6e5389b21c9598d272ec4861ef51f6438576ab2737a452b0d)
(k 7 9 0xa710648aa44a87b21c41a9d52f53ec5494e458a73d83eaa487a548b43c342e6567d83d9f49d4ad038c8bb1768718c5a85aaed2a7b86c447d84a841a7490a931d54c6dea22c4193687a544750f5389143d0ea9095a8c9c51cbb4ac461a99)))
(br 151
(br 61
(k 7 11 0x20eb909746bd42362644c8b099a398deaf9040c1d113e8b519689a34b58cb10b13a39f5eaa91225d88dd1c54cb93c6870f7a88d13d889f49ebe62611ba49ea5cd1c917d9218384bbed0708d1f6221c535a3c4e5695)
(k 7 11 0x1668f32c5a8b384b042cd0a658b31f533490b3a4890d26670711e6588548949223535dbec40825a65f2598a0a2cb3839f6a117612a851225da3d522727d59c644596620659b053587899a26a90652d6a6f940cb30cb9996a818e8609cc459973344c54899214c145996214c139d4c548c132df2632ce8ef5))
(k 7 12 0xc11828116681c464f190b38d84eaa669b2c51ca3d14914ab04549664cca755459d1cb9aed2b11938b334c53b061f0d12a1cc83549165992765821b433196681c3c4352a59c9d82f51338c9ea2667da55662a48b111a198c54acc5dad4a9a9c2cd22fb13a4451a222955489c9bd11222918ccce1b07))))
(br 122
(br 151
(k 7 10 0x753044888b49e3a99166474916588e92c9123a4ec8d322d487c25828722644e3642446c4d2234422a99132b5aac4e3a18d1316a4cd4d1b879ec25e5a264fa25a8eb04995a88192759a6481a4ec14ea7c45923236122cc971cd037d8939f69d24f1b4f91322a93c6cf6ad)
(k 7 11 0x8b42486beca3a3e287092d61e47606c132c41856a2ce659c6c87a067d84ed1e4e14ea3c3cb0a1b1f20628f4386c9d821074740d963bca949c1cd154d943548b393d1e369f1de8a83fc750d5491d27e4e1327d84698e1245c34849f62553e9d0ef8a89f93c6d5a21c6323a86c9c21e4f1b09b2668e9386749d3e0654e8b51961b5d4250f436094346c5491a9a8a196a56d750f370b516b5d869378abbd9723))
(br 134
(br 145
(k 7 10 0xb51de8aa4e21d52950ef1f695438a2ad4a2a5533110ce9b94e23a992ed0e51c2a6524ca9c4ccdc426968a9095da1d2acb0ca26433a4e9b29c9f1273ea1d6a29cbb27c3ea13290fa992d63e9378498c84a1d2ac124e1d5de4d6c63bd3e0ea22e2b5d11577bec9a89546c250ead)
(k 7 10 0x3790659a643be362363ecb08fa37094a8633bcd35ab048fa4e46cfb49cef11b849277d8e68e42493bee6aad0d12b4950c634ddeb59395510660ad4958fc445683d945a19a7110f769863a3b056a2641cd6ac132c2ce4e8dbbc87a3e445ee3ee4e304cb16a849f743a398c939ee65b4d2a9f))
(k 7 11 0x48c874b596246cb043c3cbb2369f7dcb52a26c9692334c8dbbe3a990a791877c750ecb508950fa9b234d309f8894340e5e8f09b1366723b3711aa79183ec5489a0688c750ecb68ad42ba91d541ed234c94f358991b27421c9faabc5de46c4fbc44c8f125d168490943a47131238d92f78bbc46d3e91bee2aad)))))))
(br 118
(br 79
(br 131
(br 133
(br 134
(k 7 12 0x214b54645a8b528caa254ce106599473f19cea107635cd171f1062e4954fe328acc4429654394b5445c8b921967533a8a18286728e870f1569437102f87941dfcb978d340fa83255e2998accc4d8214c1b8d2d55173533195f52d53518a5899a2a7373079306e2275e282899aaccd07271ee4e9822b4a330451a64f22cd424444eb4499966a1aa8c114260cce0b25)
(k 7 11 0xb95aaaa82c651d13a7892a0b2274f14a90319b68a098438ad4c1125476a6a2a0446438c94729d12a4555a50bc692b304acfd272221f450a562a92d851e4751949449d46465663910b414e828499254c649d07157f88ca5a7a89592822c727d8a98c495153192545506755c87b266418a34a93942c642e4950ce4c9f485998a393c55e2d1))
(br 169
(br 140
(k 7 11 0x4145c9ec0fb2992972630e25ca8c4a453cc6864a44a972639f828d72f720aa79382e56a1cc9b4a8951f4a142ca440a221748550c16670d085948850718a92a42ca4429d4e645495215460faa90faa123423e4a9d296950d23e9428531b443450a40912102b52664fd33b6a74e22745b53b33928274ea828710a121ae28594ccc82a6225c50a1e73214cd94bdd2ab3)
(br 147
(k 7 14 0x2c9ac4a5829b26625cd67b98c23c829f4de344a49a232e1a92d2c7a9a2928f534525389bcd60e24a9726f215eea3038b049d9987924a38a7482b04d61e442a74c14154e435ee731a210ad122439ab4609424da48445513c61aad13639a84c127ea92764a28c9d4a971222750fb4d4a45193a60c157230442885829cd4e43)
(br 84
(k 7 11 0x53c342d5551730595c4499a561e2d114f2b20a3446378ccd1715102509a2388a134549142713187111ad14cc747a9a207342a849a0fa2850a7353878b4439a84e2102348fa8b1cc1ce0a710752d516219ec3ea8d73291a23c4a39f9410879545d78a2c9d03ea526378a833fb68519f4409ec68d045c95a3ece22dab198cfaf10c60c6174867d948eaa10fa9fc16a325)
(br 77
(k 7 12 0xb0ca5494c4e3154943388699a141c51ab90cb495421e22360a670631d622795c911474509e287ca60659b342e4a11c4e6255664451d21e284b91c517298191123c3c54e851514c52a9986ad48289910d43d73295a8a13d5252da53c350ac1)
(k 6 13 0x44495a63150632c90b1d22a4e6ab2922a4565705032cf5284711f421ae65303458416228aae445b2cc62b4f50fa7125494a3ad112b0d518d10d147ae4455ea9523a8a91521652829c4e68d)))))
(br 127
(k 7 11 0x12d09e4bd553309155a1ca4509321ecea1c454ab4a131c742645098e3a82c9c5568626450d1a939d63a1e2504f145aa62a0a98a92a5c53942d0e32d103a8c7519589d544a893a60a8e4e2132b2b28ece5310d1306724256355e2b290d14e90560c9e860c69908d438c64cc54a8830ad4a14d952344a131d3421495318a1306ab2924e284c194c16670d)
(br 151
(br 129
(k 7 11 0x4549b49ca9172155509727ad7e5213f58d532578e0c2cc733888b252734688b2827354dac5055a5054252427f6154c94954787124b614e8549c454bd446a549292a52525254e6a19492544492ca51524a8aa523d515afd05724449394b5ad6354c95e263)
(br 104
(k 6 9 0x3c43daa47897249c78c66ba25319a489d115458955dae6866313a455192331f5c895215e224e9d152f14c93f4ac1f48554a33631274552a42d0e52a3232b3)
(k 7 11 0x4944ec65451828ca8646667290f63c51108594972a0c645cd0cc64954613a2d4a11769594c65673f149252829c494a543aa525160ab915251450ca6924a52a455055c98e862d55541419b294aa344168a94925788f141572a9518a1143252545aa0a4168a2d450ce6a1949c5672b)))
(br 84
(br 134
(k 6 10 0x1329b1727b17210ad120b110faf1b68b9a198c43a0a4e9ee05f3a8fa7ba884a505a89ee7ba19cc789a23c55a444f10be378d231b4532344f150c2e4da344eb513da0c3eaa28888d689e2a3)
(k 7 10 0x13a5c87b58de3254a4495720fab994a8c92ccc24b51a2925455055c8518e6fb20a7d20a5189fc14f6b91252e666a194839e0c998839f84c8eb25a89ec10a444b93edb6666378cac266f18aa3a28451bc64a1c43e88350cea7b28c7d942a1a1652d1))
(k 7 11 0x2728aca41431594896c55055ccac5c92d94b44215425a982204266a8ad52a21475205432922a608e219a7b3047199ae6560c288ad4928929cd0aa10f20c657125319cd0ac186a6c2841cd4271949054a4630e6319c5724e8a2c451d08fa5546b1a66a1ca5a211f4c442ca515b1a0c456c64eaa2a318210639ca463a8ccc459462151541883262b9254e6254b931d0e1a8d))))))
(br 101
(br 127
(br 147
(k 7 9 0x1431a2d38abec18c6751878aaa9d30606484d169c7c318214c753a6a0a54cd39084a9e48529a9d34da3192a61e4a6c8d0328ea2284ad699211468129a4cb453a23499069a1c99b3cd44c8a131a1436c15830d)
(k 7 12 0x11928629e6a287771159ad9ca19a620435b04d1182bb9ad5e1a262204a18687568d5c82a9e33230aaa0b0da390540d4f2b146698ad26ab926a9d23269a6b4d1124a92da18a169d1c2145099a1e2634ea56af29115a19a6284a321a8c8ad2e66b231a286b4c254ad0e278ae66b03ab9d4ce2654e284d10d1436ae8c96755e6b2320c26d350ad435828dabc0d0f1f))
(br 147
(k 7 11 0x69a4648e2afb0c6a09ea274b93c64a14ef12ab4d23af5a989d13af591c0c1f5e27a903509253d582495194e9034d573050b626a8d35936154671ad4606d5c982bb3185b0eea769850a9c5c8f2218ad2e4ab5115ad310e4690ac10d66984353a76460c6f124651cfc509724b94b4d547511054690ac110620a55519052a6f131a768f0d)
(k 7 11 0x1770511984a0a9d20ab90bb0c651a34d38885c8ad69a5e32fb1f64aeae1055ca352f0315781846c0cd34b9091f6304a181a132921281a7445612207354bae4689426093a4a44da654e34d2e344c123231a850f0d918b91a71122a78c368f1f)))
(br 96
(br 134
(br 70
(k 6 8 0x4d5291474710a82c2c938a30d143a0b43a38a29059cc9c9ca86f785a0c2d49ccd64e2c64ead65255d114e60ab9)
(br 90
(k 6 10 0x2e47f826a66923dd06538949e5729b23e7b90f48d4ed328e7bc2c28e8e2045089a99a487a8554ed1ca8a229c8d37cc2d0603f414aa83106d353883083a3a057327)
(br 66
(k 7 12 0x23f35495234a61e9b42c10cf610d36399061a4c7270f63990624b2731843d2753c8c9287353d1d3624e7bc96164454929da679147a1a92928b6a8693d24a39ee93c9536525258592724e3998c5264e8714e92ca5a6a124294906928832a691889a1a6c87a4e91b4d4f05)
(k 6 10 0x1ef0b0aa929eb270539732734cd355020cb2a79397305041954f23fc7fd5c9ad1c449072731893aaa6905383929d072740c29e4e732a9e50ead))))
(br 122
(k 7 11 0x8fa468524305105429051c56a8114387a069392711d4947193c0c49e925bcbb0855dc9e4b0fa98f7262418a090e75a4856863428db5392c9e168f14391923828a1a926387a16155414e35729e065554143c28e4b0b2430593a7426a758782047ba488315a36d364b273de16848a0c9c4ecd60ab9)
(k 6 10 0x48e4af71ee8f89d92c3c8ea3eff17221493a764b0b1292e64e10b2116a6897329129274c6275a7258792512569ab43dda610fa39ee85b6b443dd1ab98887ba4f2520693ae60afb)))
(br 136
(br 134
(br 123
(k 6 8 0x828f7432d650c85319053dccc8c97229cb993d4c4e95a1ed6a428b510a3dd0cc61736d1ec11f3341a4ad33a9431ed330b)
(k 7 16 0x48c2e67e69c2c2c859568555a90b5c84caec0c253a4aad12329c8741506552e552254b95a9ec9292941572a39f8a710a2ab0b9284c9552a53ab43aae40c74d5552a53972b53c878a0b25256a18aa952e4a714e10b23a191e830aa47c11ee6a1d1eae1e282d1e56a34e92514f0523475214a191e20d469d2d492ab5a727))
(br 104
(k 7 11 0x8f25449e4a9d038d0c42a1f6d07538b4d325b4d328caaa8a714e95328d2a51d72fb0a9255274784ac7c43c67a390e93c953a1474710651c9d730b10a23c4292a92a74a9946b9318a991a8512751a5652494a90e685ae4ea47ca3c9532f7)
(k 7 12 0xd34ecc47c9a6414f12249988f275321a72f0c66994747789f5532511a3c53627e7bca66228d3a951ee478a92aa53a4ad34e853a4a7d1034394e5525ed378ab4518a39cc54a8c2b91f4b98e5681ae45c8fb428789a51d2b41ecea49cc6b95a843bee4a48c3894f5309390ea61ee46b98292510eb510e92ab4aba556654c7892f4b94efb1722549d2e67e93c165719)))
(br 86
(br 134
(k 7 10 0x34cf713251c3ee8f253c8835ac9c92855a6a1669c841ff1934c1d68692c2dee217254fc42e4af729a92b4e4e57c85a8e8d106af933431a68cd352590984938ff49c923983aaa42cdef0b21642cead392a84153318e60852a8f27b4194727a3869c9e16f1)
(br 140
(k 7 11 0x53487149a690e7bc2c524a187a4e1d5ef530d255d2725e43cf749ea6751a643d3f49c734d38a7485a6a3ed0927e4bc2e8225f2b0fb43ec33538ae43892795834d36421ef434e450d3428cae418e335083a6c84ea4bd5750d2143bfc7fa16146698e65ef1)
(k 7 10 0xf1494978f12764f21242275532e451d2f54bc64b0f11e1f3477894748d720aa5ccd4d32627cd0dff1524214991cbe1249e0649c8792781984a1092c9e063de1f530d3938f728327309430b4790b24f031a61a6832112720687d5cd3a1884a1f5734e5e714e84be069a9c4938759ad0572f5)))
(br 146
(br 76
(br 134
(k 6 11 0x87b44789a2a926c3c4fb2744293b4331868aa4a1a75062a45527547270789a3353194729d360fa631e2a8a6c689549d93d4c4d9053455323242689423443ed449d938792844868650c15ef0b)
(k 7 10 0x91a4f1504d9f4554091e1c53b050d34e8b318cd35096d25f032cde30f10b4ea421f30b9688109d9794711f0f49ea7218290b26c1b536859a68f50bd49388f27459a46f714241966f18788f0b31c88769a7616d1))
(br 81
(k 7 11 0x434f11021ee93c2d03389e29d21a49e067b9273de162072f49de2b91a2868f140c3c64e69c34335a30b4e8f73d4d11a30d0d393bc5523c5151e30d0818689568c2d734d0b92a50d8f93f435ef29085a4e811a6ab9c53a204713c55220493a1642d03413c57305)
(k 7 11 0x1291525c9430529a94871204a182d5c69a1aa694d50606484a11b60b271a67d835bd4f1878a91f72781887bd4fb0408cd50d4ea2a08d3909e32782cbc50952585a25c843d152d8f869aa4a12e4d1878b92a52d1a29d28243a0a68942d3938a12e4a910a28263415534326669c9def0b)))
(br 81
(br 151
(k 7 13 0x17305121204f15487513b05449550eb35414428ff3c4ea82aa43c4ea94a0ab538849cd29d2424d52134bfcf1078b35fe751f72913b054a8fb41484a0b2b10255c66a5cc62060a1dd313c4eb355cc6409a8120a715484d1c56a19a8f4a52a17c952ae939c53a1524e9193a9c482885d04ea815cbd478972948958a8991e34749e16d1)
(k 7 12 0x3ad9d579196795c645ca170d1a234d4725d521ea715a853632ff42c859fed34a90351c4aa522323899ceaff42d731f105408d1948d18690d42d055c8b912a5c99c7a9fe5c8d120a81869547a8b91561b351a2255e21e30d5c90ea23fd050b98fc2e5a46420616f53442d6170d69c9c0fa414e3530ea82bfe324861a2470542d0d7a886c2da221b050818ca164c61a7506898e3285a5572f7))
(k 6 9 0x34e1e82a85311237f859a5e1e0c669bfd0b8f92d4d5432cc2bb4df6d11666985ad25032cc2d4e22d52ad3408b540c93b4c5ad2424eb569a551e1c4b334d3af5))))))))
(br 127
(br 134
(br 101
(k 6 10 0x87102275a31d1ecb092a568ad989820a1d4c773aabda20ad34d4c5193a2856b1d9398c5a83455e5728695bdcea257511a236c7491be5769b161908950f257916ad988bb6086d22d420da3caeda28d)
(k 7 11 0x3192a40d1545cc45791642ca91764554545a36421028310242e62952a222cf790aa5473908d2069b139579375a98e1e41418d36852bc22d3626cc6b528c34536a7338a310b490d146cdc4da9d76c111617645c2c689168d2a69b2989b22c55616952a2a95188b0b5414f622e168111554b45064144192a8d0ad938689d4ad8ad4c25555938d14c62b0b26e25cd1aac74c707))
(k 7 12 0xf91f2a11069515e14e792bd2a21d16ad15225e954c4ad909392ecad15a26aad319a70f7cbec519364c51a93953070a923527a2a6aaa9554d61e51453cd453d0e3a09b2a4858c6af1558ab4e5e659d42bd3534e5e0eeaf29e7265c763e4d5157d86308d418c650c3190727aac7442ca642ca913985abcc641c560ed1))
(br 133
(br 134
(br 131
(br 65
(k 6 10 0x204d14fc4f18ca48c19c834a2d4578c7c564ca2a44f1525698cb3a583ab46aa13b513060b2506f4582d662a89834b598551d479194a5ad5020f34b555a31d0d13c4c6204d13c91715)
(k 7 12 0x47c45c744d91622c549a245850aa325a39ecea5687b5dccc34468a8eaf284ea55426e97254dca5a6f438e8f123e8b568a3a6c4de3b435d98c5563a9388ea2cbe47c752ed2a3064aa314b1e2959c8318753786543d2c3a90a5a8cb378e9392ed550aa3a9774b0caad928a10df312ab2522e2ab3))
(br 123
(k 6 9 0x17c328631ed425460b2522252d0592a0c59a6e48459b060b390a5cc459b04a1928832ce231d0899dcf6ad)
(br 147
(k 6 11 0x15109b1ed422854613c7b28c8e976a12b6a22a4d128d3b2504a84e98ccaad0cab5418635d86892a19cca6f518898aa99d2ab51522d4ee1552aad3dc443382a93931ad50618d76c1)
(k 7 10 0x50a5e9725095518af3d9473b9254e52e7528a8189fc46aa789559c99c9ca427889516a7988859a1d828310e12e631e27722cca5542350f4b25c25e2691a2c4e6aa2d4afa59dcf13dab4273318a8a4c742cc6322d6b3911db68cabb608d1284a2897a88a9d45762ce736d1313068a2eea29c9949c96598c564b37))))
(br 104
(k 7 11 0x4442ce734950d130ee93c948ec1c9291d4560e12587d9cf7115419154957707b0a3ca5a5aaa925878b324a93d550fb6841e3aa323a87accca4bc1de8e7ba4e43c95a69d20e23e4a2731d11e18d422156725b68af08592acc1bd1e43aecca0b39ccbc3b93a478b32b8b343c95a61673917647cc49c857aee632f0c64191622caf59c1e2b3712a1d45dc4e5e13f5da543e8bb98c560ef1)
(br 122
(k 6 10 0x9688787d25824c53a23a25b6154e1f492c220f25456a73940acc1766525f154391f4bd2e292c14c64e49498943159bc0c8790f18327479354b5254c53a4c487a844590687a72c12b66ef9)
(k 7 11 0x28459cc44c5f2262b35dcbc554bb7cc447c8bba98f74781c5a6a9105a39477bacd3b251e23c5162aa8f222b0bc5521169d22b3724298bc5f22874b11e97d548a8a98ee309966297cdc9091f98a22f159ab43c55a0da4acc4196aa8eab415a32a749cd4d459292516a50cdd5351454d37509963a2b44791d40abc50ac32d8ad256707))))
(br 145
(br 134
(br 61
(k 5 8 0x54c74ad43d0c60cd490a4a214a4ad4bb29d830f19688843c467e14e8110a469dd8327)
(k 7 11 0x19c8d2a43b84aa349b33d5c7c91a8e906a71065d8bbab85dd464a1152a2bba98c29b1768d65cdc14ebbab8a31464ea0cbb29e232714e4d49b1a2a99282b4ca0f2832b4bb53c9e223044695219d371d2b44d91a544d1445524dcc6bbab8f94744e860995155a89d54a0c54890c5516ad0d14688d474ab8caf931aee8640c8fa4e4ba0c8e91a2d48d93aec3f91a93ab59687))
(br 78
(k 6 10 0x2d4319f62622c6388be5030d37c8539ee7d9c553251f254ab4474ad4250f7c85395b352425258298c9e065852154bd441a563d63a26345494fb3de2249ca981869bd61ed1)
(br 64
(k 7 9 0x2ed96f950c4c4bcea4bd76fb1423ed51286067c80df51829f5532521e071a19ee2247d25818a10fa50c4d2526b1f7c8711d443aedf6d125e20df24dc82bec7cc7e721273ed25378e887cbc87be51d43850e271d2868fa0c53c3cf6f5)
(k 7 8 0x3d49524a2edeb03089cc56a26c458ce875088b56be4474bb898bb81b443eca14a87aa3606196a13d44d9a7257c851be481a228d0bb469f28713550dee3dd0f699eda21f254c9440e629511f819f220cbb54bd444d038f92524b117b92587b44af29))))
(br 151
(br 61
(br 120
(k 6 9 0x24f07226f90b0c4d529091f44df2ad12a5545dd15f33112b28cbb2b52a24f132b5f23ed4f0aa9512ba79f48e8fa41caaad54c941d4bb3ee2650c496a2a1c4e1e44c89d0c92aa60ed1)
(k 7 11 0x486a6b0bd4d10953f8c6899a6670a10faa99285496b497a896bec549f43fa86270f2263460ebb15a2a4d10a9928bb4ad0ca63445a9d4839f6ad318aba4ef90bb3e92a7a95aa989875152ad69a3c3d47d8b583cad2a3ecf509749d0f2ed42284f55ac4df220a7d11183a54f554889bed0f15e51a8654c1da329))
(br 86
(k 6 9 0xfb0bb454c622c6389be4a90d65d91e18ca94ec0c54acc4a8fb40e421314ac0c45c4ca1a26637c92545552f1)
(k 7 12 0x1a6b520e688d37aacc44df2819a2445661428b0b57c95313226d31422aab565c0c548f55aacc971d0f1458f5344c6344a91e250a2e26286063e47c92554bec2d4a122b61275f254bd412dea7db45a644cd107db4e9268a4b290d1ada3d670f206599f640cb389881a54839f6b39887da262ca7d25606a912a32ace4a143839f66344c4aa4a8ac0c32acda2bb)))
(br 129
(k 6 7 0x242ad054d95772521a50df70f068982f50d146c357727092aa52734898c551a2ae234ca53c363b07)
(k 7 12 0x21b078e87ca84f51e2d115246c361e47d5b4321a13f0c28d86ad52a6890d24a8f9272221ede31f8685aa1b1d83cfd5283099c360e21b2721b0f1762628d4952786c1eca2a483b4483a663c446c3c42c1d27a1c363a0b0bd50d8783c5169521a789ee3f437c98c415ea4de1e7db4c3d50d87888c74a1952f98f88eaa60eb3)))))))
(br 86
(br 127
(k 7 11 0x43a068b3ec50cc61a480d6d0681a64555de1df1d1de80cd5161de80cd5327d8ef49c405f669869d4318577d94e4ca549a82a90e8b4695286923264a7808a30f2319f45554397a2c8da8691a9c22c9741a65de18ca19cc77a4e4aa8df71512a5384a98e2a0439e6871525a4be2a51d438ed55de47d1b12a4753542e5e60c8c3ca8e0258c3a8d21de6951c444a94e1ee698894343069518ef0ae8d39b061ab5)
(br 134
(br 145
(k 6 9 0x264a73d43be22b5196858fb13a99202b529e4e1ea7b454a777dc42d499808a719a9988a5421c43a356a4594ec1)
(k 7 11 0x24f1f146f729c8f8d2404a1468fb22ca72ed645388d7b851a560211a93ad4a760cd429e4e5cd437b8cb2d493c944ca54a78fc44599463e93228c835a86d28c419a5524fc8b20260a8c809cd1a4b42cc7da8c39d0cf3277784ecacfb1de3ec4ead44ac94c193acc60a3f6314249e2249d834331d1c167275a9160f24b8fa1a56a8328cf63c62b0b))
(br 120
(k 5 7 0x4552525e4bd479292593bec25697d1e2a858494faa30998a96a92ace22ef)
(br 141
(k 7 11 0x1de93975111ea77cd40aef5a1d1c9399a929277aa2b0b1273bcba88a6a3ec9391177cee86730e249e82494b522afb28925202b508a99c57a3beceaa304cc9cefb59273be764954145616b322a45692aa915809157d8ef928731535751c9a9dea70348a2a739c9deb23)
(k 7 10 0x9980a17150f754899132fb939273de172514340e5e4d64e85bd424e77ad63a42c265670121693d0488a8efb206518a93bce723929474d45265e4c535a1c3c8f9359392785d0497a86504e651c8dea05a95602388952d4d22d5332507d933358790b49e821c453946692829991bd6c29d)))))
(br 90
(br 96
(br 134
(br 147
(k 7 10 0xff10e4ed1c4168e7323e7b94e20b43a38871a6168306f1dd322544d3c8833489540acc3bd024c92a42d1a26481234d6144592553aa309d9d89520d4e29255164a1254438d28385b4c20e1611a6721cd626d4f23)
(k 7 11 0x812343bcff48cee0da9543885a0cb327695b4dee20c599254a52b69bdc9f4b12a1546894469468a334ca7344779a65940ce45092a1fe9b1fe7bc2cef4c8830b2ef14e7bb4d0210e41b44a2a551a6110110e954685bd0ea394f237789d23e7712a5712a8729dfe73))
(k 7 12 0x2047791b9693b251dea109d93a468d89d929273fc234599741747559c4443a4b0b93d165a3fc9d0b39391b3fda6a18ec048492785846c9d290790d3859847393c6e5a49d1f0ba3a87fa1d1b0124f258eb4421727a289189b102d3a3ce40ba731a66d96a3b278d91b47cef40c23e73968318e641d1e4a106598ec9d3af5))
(br 81
(br 104
(k 7 9 0x8d9750d0a6c6c85bc5de7d12946e9a4b4cd34a5428a743d49d9d88fa550121aa6a532585843617273dda61f49587728e7d1ae5e496174d77a0485a3a216cd49e3619a4764f1ba690d11f4364f0b9c896a1b0b1de4ad36228d)
(br 74
(k 6 12 0x1013c486a4aa48d3b0931309e32907d234c24c426b473dd0b1664e8831f86c4426b1f13b2786bc4d26321a434c27885d9544698603051022065a4c5014699a3bc9395430a361a99)
(k 7 10 0x3348e99a812348ea369d077a048db0881234efa68ef42c85a36730d08247cef49c6b11f4192f47d05809de5940bd47a87bcec788f1a39034d23ea38837fce43a8d311868475fe3fd1d88cc451e7248d4351c93d2e230d7793b51c4c63aa928e7bb4c41c2c51e9aef24e77bc64a7d)))
(br 76
(br 80
(k 5 10 0x3c51b43566550ff46cf549459c34ab0b2467fa6c23697a0566ef1ee408ef405fed3)
(k 7 11 0x599a71b24a2ce3697a065510d93a4a97a3681847a37274bd6649d2546da74528e91897a3cc248d2f0b397a3c599a71b80893a16202b334e5e8f43423ca3a0da71b20bd43d6022366120511a69112367fcc448cb328ed38d92334dff0196898bd59a444222cd3c91f2868dd1c93c2c7fa16f730a0c88a363d9114d9772324e7b90e444f22565540ace1a95))
(br 71
(k 7 12 0x11a954047f87fc7c7aa030b93885a05013449d91acd2a5ee8308ac7e761ea86a032785acc7f901858a9ab829f39868adce6030b93b4c8690d688d111b0d4a90b24f0313a4683cd149ad380c44549ee47c2563e405ee8327e4ec0c404d13c4aa5dacc9aa22d39383abdc59a061bd3569c9e162226349c4fc9d93c0c85aae93acc93b4e5f25)
(k 6 8 0x2044d8a7a190d4187bc35a640b4447ca1bdd0b246a786869a170d3c64a7d0a1a4650cc70d3490295)))))
(br 102
(br 76
(k 7 10 0x26d4e950fa46d2aef051cd62249e2a22a3fd2b231154aa8e3e42d1b1fe28e371577b442a506136a73444a9a2cb12b1191850e4e553bc8fa4e85915779f4107272ab449394385a55470d23e86814f2386c3d9648c4093aa3978a71311e49d53a0c24e5568a8e36f5)
(k 6 10 0xa92544196620701889a28f1ea13af5a085d2348abbc97a2225e5d7aa743be2a2868fd1c8fc9e161a49d88a55a2a307fbbe2a46dea21e2471f88b452a4048b21a15dea7d29d52cb))
(br 78
(br 122
(k 7 11 0x12725e4ee4e85c948f9524150b9390b217278182aacc598b6d310616da6a98d8478fad310b1de4e1f52eb397a6421357978a0c7e060e2fb10b388a8a5b3b4bcbad10712e8d12aa648ea0a20b3547e7685c964ea32463ee5e8f8a7819055049da46a3bec3ba64288592365d9690ba0b444188dad70d69a9e4ec1)
(k 7 11 0x752544ac45251255150615793c94ef068c964e28f257895566990fb939a21df4b111265a327a283ee4e889e27d3a8ef3dc730fa68c9ca3bc64a1cd273c52aa309391ad12a92d4ab0424ec19e8a934c5868f279288f1e29912251de32507dc9d2ac186893a3697a64598e6c109993a8e0305))
(br 122
(k 7 10 0x24a4954615c8128e40c1596a90a98d91e23669aa4a340a645182b9f4fb29d964bc20ca354c6c1554568c345d9a68f4ca341b64a4c92748c49d2f8aa172923e87869c9e168f1a655c91c9d471b6881ce46246fb42e4f4510536839a9ca3a3e858d353c9e5b1b10b51e361ccbb91a3e1a6a709a3690548caa9993c358295)
(k 7 17 0x3ed82478c128cd348e37011464c996246a160c3449453c6e0217694cbd1b11ba394e2ec40a9e4ec17d8d321669c9459a6469b2c7ba4e154c20c64d9e408db5ce5358fa562969cd1ca5a730b928a30de338f2b3939547b9230f233acc2aa8e4f454c893aec48d762ce4f477d851d2c8f843a368e2772b7b9cc28c87d0e8e91aee121372308139a46d353b061a95))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [95] [91, 103, 107] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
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
