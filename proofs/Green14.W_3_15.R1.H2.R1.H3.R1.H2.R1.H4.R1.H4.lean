import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4`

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

def rootR116 : Nat := 0x101000000000000000000000000000
def rootB116 : Nat := 0x20000000000000000000000020fe082000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 108 ∨ x.val = 116 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 < x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([103, 121, 97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 106
(br 105
(br 91
(br 129
(k 9 16 0x85a3e4444ba9b0b95a3c446bea6b2c4f8dabf13d2172565c5c9585dcdc92a232b4788892f5f1b596ed036ab456a7c58c3e6e4790f49427a56dfc5f3f8569fece43c9f09f9e95a7f9bc5c3691144bb5660ed95890bb45365725859073da3c4ed0b92a2eb31253e96a1129f7690f27e2ecb93a9490a2282841e82ad11e435665fced16142b321ea917e25e4f0d0ee7d1229d9b64a24a25c919eb2c4f5665fcee2eb90879563b5768f5484fcf68f202894e8b545c4187787bb5422bf114bd3b22223c88a4acb0ad36a2c8095a7b9f92f83a74658f6a13e88d0da3ea3c5487f3dd5a8b5c888c9457e22ed25e1f46d2229d9284ec9456cd62e0ada2c45db3f41d224ad292528acbc22d5a24293a5f113e845ab66b41222b52529585dcbcfa23c87acd3b251128c88b56a4b171424ae822c62a244a1948a2906894ac59ab62211f2b2b642ed52c4c44e5e41e42224ad2944695ab90894e8898bb2f9855a6f20e91a32829f6820f136aa43c447a44daa52422171f31cfaa121e32cbf2ceb64a478923059f8f1286469d9294108356a4a2b6529117e2a56632cb352c840f73f3b9215487f21c92c3d66a176bd411f8a8711f57e9f5a8bf0bf41a5c5fa445992217e95b2cfa9f5885f23e8311747d060edafcacfa17741534ed44b2c7693eb322276883c44814193e534ed48a3d4a1cca52e42acbb4b91e49a26419a459a565554514b359b8b389891a5f4583c4446941449455353522f413c8d301121a6913405119a85fc8c49e6f4d0979d4e6b329b0729b1fa09844b84651f36a0d4a27c83a4cfab111f20f2f48e8a26e95a276917f239a92317e8388f9bc9d1fa6a455b09)
(br 117
(br 89
(k 8 12 0xa90e69d081458a130bd456c244e8524f30956c2c4350b7a84bac4439124ad1ea923a4f86f95a760b271378e88e9fd5a12f1d27c4f92e7509fa2e3aa912b4f63a9d116b98284ad2e7527c95ae44fa3aa507f17d2e4fab6131713d548829bd174e845aa4a11160e7131c4de9d3a8a49d44787545aa41cd161bc7f8ba744389f9651642d1ea52845494a2053a50a9e3a25c1e29d2962e7f2128f22e1cd092c4ea45d4a8b56c1c22d6223c8ea2d5210445e7b1d4e840a7427443aa4db2509d2a437a04a18ea9c568ad308818ea2dea28e9d2a68b07aa3929a9a9e0e13eb112f4ad25aea3aa510b47ab6130f)
(k 9 16 0x47487b2c1661ea720e1661e4b9e29d12b7ba0e1f435a34a72ae1eb91153c62643d072be55c4c144faa73087b85983c448398572ad1395762683878c4c9786b3fc1d5a2b49ca3a464f12355a7f11536a6f0f5389d2c44754a53c248e92b87bdd960f78ec4c1fc971ce3b0715d4b6262460eb912e4754a21e9d8291d23b2b4f5eecb0a52849d13a509fe3a4250541c83a0b3d20e9e9fd224f51987a9d031709153853c5c5791f2b11753c3d7229c95a3a87c5d4225683884a9e1eb919620e8cc3d4eb110f227175389120f1147ab51644495840a9e1e0f4af21ea748ae45391d45e0ea111d8789bc2e0e0fe53a462ead3bc3421aa77a8a70a748a3c2454f3f1962451f2b829250ad89c2c47845926cb23e57059784688d9591d538b94ac45c7597058b82b6228ba9c8e89fabf1d45e1acb0be32ca73789fc751f137b891a3a82c4c4591d416263d5112830595a3c929214444fd1e195171d23a3dc5dee141478b149cad1782b2c53e2e4f63a7a9512c5170df3f82a9e1e2d44bcde44541133506225060b2b2831d2c9112570d475228f20a43c75244de4348d45ae44451d4bd160bf115aab456922828a1a970d05d439173f8ea9c5ca568e886ae4a7488458f73f0af35d2d5b1783aa41270512f92c3c86a12f7479092223d61a1dcadc360b2723a3692990882d6c8ea0b4386c3c84a32105209fc78c64e71753852c243ec148687d4360b270b13ea1a2941be4a53aa5ea296130f0632c4fa84c5d969f))
(br 131
(k 9 15 0xa6c243e91ab91ea9d0732c8246515d9f4595388ac3c574cb1d5ca9418612898978c3093990953caf95f35c4d4a2c639853d7e26631d5295cab495933858b917309589422ed4e15b0b2ec2455a14d2ed22ad91c24b50915da9cee2c4398b18e8b116248ab65f0912948bd44754e4bc979cc3aa5228d3d5ab945c342b4b94feb62b6962e6561ed0b2ec95a269129aa520a5086f56abc414f6858a6c2d0595ae66623a89a440a2ad1752244448c754a8f09a4ac418ef0f46828a447556ae51642c859773f222a55a87a9ac4388d5c90d475228b11d4392720a88a3b3f48aed4ea90754b9474452f25697568972a445a74a129dea10b8ea5ca111d45a16a94389704bcdb334794e2667545aa49794ea15c88ed2d0b11148d298792910b2ca1e3a2229094458ca55a8b1414251e1632929a5145cad4ab30f6284ad578ad2bc4a5053da44de475050d69184acbe4bd063aa10d689a4611e4bd063aad3e84bd297a91d44d22ad458750732451625e9795ab612c7097ab50122a7f4591585857972ad4049115a80a2c909e28ac2c2be2a96cae62048a2d4b56a572d899010ea4052b5ca5c868a796a442469aa512b2cd2e5352d4889984f53cbcaea968a9fd16ad8490945496c4c5392d89a2c58caf4b9425061296cac5a56250a430b0b14854a2bca915ead2945892da0a42b94b89ec853a12e4b1ac7b05d57a0d4225b0948d2e3b17)
(br 123
(k 9 15 0x12eb112ea129c4252e14e5fc753a4754248c85996975c94d29e95c7453911475973d52c5c44c87bd53a3d43ec4d5a25d721728f21253e1ea702ccee1ecb21e43cad2787d1948d2b67278c4d4a276848ad224a5a7a9c25e125c9094744f61f3b23b4f52b2c15a738486d29e975cafc5291252d5aa788914ead9fc4e2e15a7b11356a243d55a0f23e8b136ab5729786a2c52c45d4b3b0912d509212a59da3e3e50c45e134b21a8ba3a22612435ea06da1c5d4b3b5390d0f64ee3b1712345e8645e9615a73246770921e86bd57e2fcf50fa5a8972465f56c2445d06a595a7c42ca721a8885f8bb2c9da562ad2b4786d538878ca8bcf442e7e8bd3c98cad971d4893b43c9292585cac45e1643e42089196773d8892b1168b9963acb528479b436c9432d4b1d01568f37cae3a1b52b92c2ca1a3e1973d2b67e32e2f111061bd174754f4bc357223ca723acb14e65c84919db2b13b5389da9c23e771f1072b76c34494ed11a28d3438aad1e65c2dea49485a230d11148cd49591f8bcc42b4be22d4f2311d5c9351171d242ed47a94418a743887278b929cb8956cb378318ad3d911476e2244a576cec4754a48aad1e4ac3b5070b1223d48e9da915088ba455a7b047c76e2cb2fcfe26a91420f54255b3b2524c62e426772b4194b0535db0f7aa133b0a6a766d435ea84cad1e276a92844593b2ae6291ab44595689898226267aa74a106d1ee3a7aaa596c7)
(br 133
(k 8 13 0x15a58942928918b8a12bd6a2b48e95ea123e959962b67e9176c9c12280d3c51a4eb1284fa25ca68972fe3a9d0538e8faa1142518bf20d2eb922641a962e811724fc4ad4b0f4183c55b3f4be262e50f4789727478a4445d5b093d4518614555a2b52eb95fa2c5792b48917658915c88b23a56c5de22570f21f257a8af10689a443d6561233f8f8484bf3f45626a105d9226d1c67643a3e12252cad690bb43cde4e11d9bcfc7a8ab4ed4b2b87a3ddaa908f5683ac74434eaa31da20a135e34f4663aa90a7aba58c5e3a4bc5fa7e4fe1f1d76a850e49d0f051989e2ad1e29d21e76a85ea01bc7b4f43502a325c82aa47aa857224b0f4248e95a0fead07f9b85fa7c762ef108b1fe7643887087589bc2863a9c9fe2e21c83285111072187bb54ab3)
(k 9 13 0xad22429e424fa94568459a48952acc2cd624349f1264fac49d3e88ba1aa70b154acc3b91263a1a2a567134391f434c74ac4ce2e50d3b86846aa62acb5789d8a989cfd0d1520daa944cac3690645d3abf06d2261a1133b8ba9d2229c8b0b13dc3445c5063f3f3daa454acd7305212579092e6422e42b61249d2214e559dc8aa2d7323868246cb93a269d246ad6382843ba7596af29b090f61ed022aca745ae62e142b959c04899968f91f92847e766d5388ec4c89a3f3b7683694a8f20c52b2c82a4a76aa6562eca9152ed0ed549b53108b658ada2ca78e88b2a5daa52265f8a9658512ad4f23908bb20a9788f76aa445a0a1533b769ec3b5428915a509728489d9b54f238693132c65aa498ab429aed478a9659ec4ad1e6583b90739505da8963845912ad2ba4c4da22c6d9081b6831d40a942ae5e91a7663a8451d2f4ec8cce5279094222c8283d9da9d029d11dae9212864a0ea36c85da2766d53aa566f5))))))
(br 139
(br 92
(br 95
(k 7 10 0x1166f127b88fe7b03dcfd0277a0eaf10e4086b2767d98d1a2b48113b80a343690f8aa0e8745a9c11640c051d31880cd48111707438ef2044051d85a2c23516409fcf6a122a20440bec3fbbcf6a30af26a88ab4c626a5698d6222d0e15a4ce02ef15a8b3d893a129110b1ee9e84c044ae0e7b94d29e9ba3f3985c750297)
(k 9 14 0x1164a94a40ce485a147d8cb3ed4a87196146eb3baac1ed4243501203074a84d23aa510796a3a41e1aa120295438eb2468a9d66f2027b0869d6725698a22d1b8e9fc2cd1586899b2c476628ac6e02454a3cb5f68751898a345f29e899ec4b50f2b5eeeb0b34c515809ee870573148dc76024f4759dc3ad2246ab61a7f55bbc97837bac548eeab8f92525656cb5f627e25481a7a1c4a8eeab20295a1247e3a7591d4069e6f6592120256c547da572d202569164b657090de3d9164c52185c74122533d9f64745095b1585d3c2c4a51fd060c72d488632c47b2955aeb838205d70d3ec88cac58e5a4f455d3cb1bae1a9112b83c747595124f112c61a4ac29aadee7dab4284f64694f29e939ec7da1cf24acfb3188d2427bd3c90c75570177a5c4687748a2a1032b4b897255664d51112b44cde950d61ecee25d968112e5092ab380818e569714d0ff2d40a440df2d58902950956588d11a83246262348195c15d628475a441eceb3ba0511196266cb46d0e11b1525d5625c91131534a68d3d93b18c59a9a7b40c05de444958eb88a3444d099594d4f602244a18ea0415a59c2d2e204a94890121b2b4b52a6f28e23ab31428385a1c20c8094d2e27b0125b1d50854dc47f4b5227b83abc5296677859a02ef41e3641c235ee82ce4a7c3c11b0d2724fe7b05b8a45d62b5f644c4f4ad8689da3602ef0a94692242484c8c2b65e8ed2c8ec4d1707054a34a556becc614af72445ac82cfca5a1c3c4690a36c0436a3a80c1c295ee778b32942951a5345cec5994a22a9ec05de0819ec0450c760f1b3ed0e2149710a23af72687bce4a1c3ca1a9e89c051a0eb3ba355a8b086c3d0ab3086a161e14f8a92e8d8093d25c86bad222344b9d69156bbd56a7))
(br 95
(k 9 13 0x2246d246a327e0b6359966d588c750a1c4b95a5c54242cfb3bc8129277dc5467b1f63bca6416e24350527e446532f538a30977d94c8690db89edee9f0da6593b42c3b6174f5993e41d3a14e76c3d0713a4bc2d624cd0f2370141c574ba10ab325d074094f29f5d9a88ad255d76c2d421bc811ee42de229f0b3dcf73f07b7b90b78cc42049f7b88185a5c1ce370748c744e832ec2814c92221c489ec2ca4e34922818089d8cb43856a3aa1244f70d1314690246d0e2628d122ad2844cd96993dc05de46d2b0408f6a1a58738dc760e4d4ed080a3a875093a404ad474ed4cacc5190e3d9064064e4d50d4881bd664ba0e9d2baa4a6a3e9daa11969927e4ba0e918ea0616af12218ea329d1a1168d28d6a2169710b1ed2e91588f70c6438f659859d74970f276408b543a0c5a88d57c042626f6595e25d463ca45320c71228b468b322d326f11a2bd32631324b949404c6404913c9ed5a1379da374729c8fc0c4284b9e55a50d3b4c52b3e87948bdd3f09)
(br 99
(k 8 13 0x2fa5c5084b9ec874aaa44bab458b2c3b4ad225f6a712b29c5395643b2dee46e0f1d06f5193f1f66f538952b448cdea329e5691227e8b83a9c2f90d0de3fcb512ab4887b95255cc42450155a247dacd0f1320e4891d3b4a73155614f378a1a567387a656612e8344c4a9165190f4893ecb29c0e69587acc5392a48c1d6222a4ba0c4bc1ca744c2569f4194e5988b4ae0e2ae26730974194e48e2622e0e9156c2421c7b5994f13249d3b016593b32c599966f5391d11d40c6c14f1d8d85f546566f13a4c9220d7511225f569ee0eaf)
(br 98
(k 9 16 0x1fc43aac438f7758f121d4a22a112ad78a941474741d0f758a98e90f4754a875984851d7bbac56a1ea555bbc16641d531d438fb32cef20f1d212549dead48883c748ea444750eb32ac245dead7592b20c911de83c7445841e42eb475dead52a5c8a8f7167094387d9de659b482c752209d59997031def72328894d788a48fef18a8a6c641de5317de31593bed4a9f115318ad41e2625a59a2a83c248a96683c750e44c4d496c45ee78cc4659f69721289c8ca8884a3517074887bc742a4b3a7c3c879228d106415223dd078e91987a0477882a0e8caa483a063a125205f62060a83cfcef20e7f4891927b1b14e1e870d2468998e88d2549d2161e22d5aab75915204972129112a41d1120f1d40d048890248a3424efb40c644188327d0249522f152a9c255660df3115a4eacc46c5602254ad1ac46a32549194aa0c4263e25d15959dc2449780b2c23a8ca053a4aace1629b392b42268c9a52b4a86f488cb44d2b40c1420b5d256a3cb52b097582362a5993b4cd4b3d89112b98a366a4562247503017785d12e95a3a48a94244978ea044a8eb06ba7c75024052b469bc8e90b80a1c4b93a3bd5a27602489ee0eaf)
(k 9 13 0x1d6ef1deab10f52828d07a3a1eeb1f64c61ea543acc455062b4712643c8e2875987ba1a7d1067d886a227d77ab49aa8e20c859887184acdd63acef13d428fafb13d8190350acd4a9f075a1ca5778ef4f875bbc758eb77a7d5a2029d106a52123fa7c809094f94a175353b4a550a1c7693d3b61e8090f41c9ec04f69959abc86962379074e5014389da1c4550777a355e2ac2ad12b320287a2c3ea7e12071b8a34779523be72464869129ec6e1e8715a848fa213575ae329f1662153e234893b89f2ce3613e85234ceab75875c1cfb3bc285673913d4288ccec44cc5f68484490efb59898a251922258cf5df0f021562fb9e89c86d93bee329f52a9c8085f58895558759152947bbad624755649c2861b391431d4056687778fb23aeb4b8eb2949106d294777bc750109d98e12122b12d5d613d456763acdefb52c3d4e23a5093aeb1da2148acec214799ea32eb1023c8db277d92781a94439094b522232456761f48c9b64efb14f93c0d4a07d8290597cf482a124888898cfa52cac2a4da27ea94e90953d0a4450e4f46d4254b1975ac53e13a812a4950814e8b0a05324aacc46c54599474f90949d03012a2455621664bce5020774c93ab307d5091d4ea06021dd19081262958c8952469f3914a4c92250a32274ef1d76c2c4a9474ad06274990de958784ae8e7d4f84f51940a7499102b18e81f53eb12448ea1e1dc7d4fa6495a9a4ad198ea944b65687a5612eb1028793e488a113eb39d90f0319f503397588ca863a2cc4cc5459ceca093a50c744684acef354c93b3180bbd5ecb)))))
(br 133
(br 95
(k 8 12 0x4247b8ad83ae441d421ee7722c494ef274889389136cfc50c543e8b1285da9741d5e05145a44459391da7722e6ea17a8973dc5785f4b87551943331ee4dcf715f4bc9e4a27f013dc3dc9d6a7712e9b9ee4ce0e8b5cc3424e1a1b5329284992e48ac4a28612c69a53522ad8484593524cda4bab421c814ba85ea10f8aa8445526ad15a975cc0c4753a26b2724e81508f14c841e3ab11ea12f4714525d3e3a26ebb43d1d76a64928991352ea2c4566eed8ea850e080ad4ed43a8476a7440a023896a2ed0f406ba56437d1c36d3e3a1bc814e9351bc7710193a0e7b569250da408ef3776a655eb3)
(k 9 14 0x10d568459ec5ca4c9929a8ea1a3ec992d67e87548f13ac5350d5da3a4a9328721a8e90d4aae45365656a3aa55983a92256a3aa910eb314a12aa5908ad8688ea1d66bb11d599274561a48c56ca4879096d25690d34438bb2b65e2b4df0d99905455f6b94bc1c21c86bac48552a547890a2c92925529d67a92b41e3aa9044cbe47c7552a30873ac2b51654a951eab6294d23a56c8414a8f8eaa447c343acee12256c3495a3a56a951eab23a818838693f4bc296522046fa69568f959214741bd5a2b6670d83837d34a97da5d72294b124a90ae44952e5896b0d1724b8f555c0c48899222b55291d0de9296b4d5c8f5090d3cde9fc747d925474deb94baa596f714a758ab264ed8f893bb5961774d2660e0bb87a4e6d26e196631bc9993a945587732cde97121a6a5282933079583bcfceb25c25733495721ed6a1f4b50eeed65c9c4148710237ccd725ac1e1a4ac6f1273d8decb29a2e4df07172659512c60b252568392725c879dd969910689bb5520de9526442503371327723a53d37ae92176a1c4389727495378a5254ad848a521d6a43cbb4041de029d0ca194f51dd971d16aad4cc9c50880a74a129450a1d6a4a4a2c84a14cc1d66af))
(br 145
(br 79
(k 8 15 0xb12b41f56256c24568ad84a6c5a8fa769222eccb49ca4a4f05176488e64dc7e121371f09b132bbad997271165d997377aafc4357e435968e845a9c82afccb242bb25686a442ee5643521538a6c35215f8a7599ce121970352804c9f46fadc854ec5099255762ed4eb32429294ebf14e2ee56496068689d1767d29642cb7ac3c8496a3d490c24b507384b1d4e0ad8ec0456c441e55b0911d808a71d4ab888ab2b4a584b14929032872188a02243431564ccac81c7e12b54d84ae4b1d206f51034acfa20656cece64ae3f0923a888368f299849091eaed81a6d7ef724e21e47602a76289ec050d08b3aa7643d331d5f8538ed2c49993903445eebf2b23e90198ad5360f73b2d45ac3c3dd6a2d64f0352bbc8492b879de2229b23e7ba9c888536327d86bbd6aeb)
(br 119
(k 9 16 0x58a4443546b92028992d435728ea6c4dbac5492e5194e43c4b99659c754a08b1ae1a80d3d720d6a789889a3ab115a8ea9489a3a754d886a1ea775d7c2b58a599961168ec1c22e9e1ae4f0d097a7c0572095c1d0d5c9d443572ad12d49e0e86c7423573014d90f75d342454e56888a1a83a6ca75c886ae456899a4f558693a915889143cad52ca448a1e2d4b38085397e912029b938ad41d0f166a520283a6e3a28ca726cb38990f75a64405722e536494ed08b5cc1d6623a3ad5ac51078e94f1d68b568a7d3602b94b822c78cee3aad2024c89921aed13276c755226486bb49d888cedda405331d56a6d8e0a13aa7649d331d107435620b32863b014ca6c49e664cc8b8089726e0eb95f9ec2529da9d8a4357e43596162cb314284a79d9274cafe3a1da47532c709d2456253afc83a0241d0198ad53612e1230753b14b552888a1ab57588ec1c4856b0f435010f75f94f3b0ce7ba0e3dd075f841e9b4128aa6a1aaaad4ee7512e23b072069392f01a090d24f015a9274ed4e63049d5b07434de43441e9ead45887c354f295ca4c53ca720286ab49292a53d5a448ad21a8953c4d8e10198ad42b54e115486031d4c91d76b1d3611d2b4a762bdd4a4750f087c354eb575877202971114052e3dcee4744ac04df41136569ee404eb11a513bad42b622244858e88aa34858084ba34b19d63992e9113f80a1e8586a9d72ab)
(k 9 14 0x22c9b4247b017d172156891549660eaa925459c05366f08692a2fbd55a2554a4d966bb0fa5361215b2f4587f3d87723a80a2c9b04a69e8b569294dc8480acc90a132b37ae4559725a84056a5ca6e0607b84c0c818f52431d83aa42a536ab1090df079090754a06b94bbdc2ae1a116548ad2a5724a56a2d4b92ccdf212124bc22cc6ad0c71d5c9770d838ab2e4b511337aa5ee2e465976f50bb7a89514dd6a918a5c952295095a82ca128b1769555899132a91d665a54df211621d6b9468b5105ada0eb9498b54542cd728512abb55c361ea71ea8491d1730f405097b8b52b499132f50ad498deb926e0e24c65a9c28484a6d7226cbb18d4e142f509b2d4ad0c6b1a6c2517078689912112737d242663b014dc1d6608b2cd3309045a455af514d839ee7a9010dabb93a6c4169e1da6d4d841d76b120e5566ea4a02ad84883a8446e6e28307adab5ea41c4ba0f3d12e83c344bd0745ab5729381afc11aab10f538a755895cbc369db0f59a645f94e15637cac3ba0f0f4a8a322c933eac429cb322d322fc43d32b33d84a94f0f44d56ad8485fa8ca717e2b60e2b6268b32c41c86c3d4e434f721307213035fa4c12aa92b60e6587ba0eb1107a4a02ad5f9ec8799629c892725497e26ab4891f080c7d5a5fbdc809521213fa655b0704c8a78ec1d522857e932562b63e44c978f71f7baad36c7)))
(br 85
(k 9 16 0x10916b0d40c4c966282b323eed7a82459659bb51f12e26cad8a812a6f3cab5672f84b1c50876a9486bad2a2651d3b42e67e8a87775c15522bceb1eb2b10e489d68f0ee7a9d62d50eb311557b2d3e2e50108b14a4a9ccbb848a53ac34acdeb211095aa2a2be2863b593b5664151d75c354e2022ce0b1308ac1596af12a2243b52ab33987b12b76a243b52ab3aec2429ced4491d98889cbd5912b4728ea13b566f563c3c2262627ca94d813b90c3d134451ea952888aa50d759210a5908a595c3c5292b4aa064fc245293e29447c4d531d13e44e0644d531162895c348192522e1b2f07722e1b1d1531112a47511548ad81a948890f153119088b1dc89a3f1186bad7227f0322684a1a87a544754a4451d4baa5962127ab2c2233b8fa6c434539db0f7a865a567340e124fe268963bdc5c8eb878b91668ac4e0644ceb15a878ad2770f53ae61a05a95b155c91589c0c2458e2b5730d978eb4b4ad0a5628f710e4b8ee7ba350d0f7afab5728b09d4d8af295962958b251226289dcf446c04910eb48ab572a713b5283aab443d673b08d80cc572166ad8990127d5e25b0f26aad11f56c35d6b588825c4cc565631ca78dc0431e1e9285ca154f0d12e29c53c3c3995215a8b5cc4d4a14c8f44dd6f78e90f14b13226142b38ec342948789c0ddaef)
(br 79
(br 151
(k 8 15 0x21b270915fc745397e658bf2b4a1c356695c249591b016cdb5b9db1d4e27e6d5f89fcec368a72faa4af295964ac9db2c56e76a759bd4938cb7a858b2c9b6385dacc435960dabb92a44959961f5760fabba689b2ed6617665a5cc711192a9a43cde2b09166f55fc0c49490a22b50574d99727528bf2ccb51f49109b46d671d86bbc3d5091eb3b53886931889b4ad4d822e22ef14a42516a72124949da9e229b628a5286445095292b0e31198a6d6af7077c647894d4d4da0daf788cc5361ee18af79dc4493c641f46d43a569da4f0f52814f1987b1453acc143194b91943d66bf7a84d57e5a9b45d95a890ae9327d2c4ad5fa5c316baa695aa514743cda56ace12fb119778ef5895e2cd09166fb12b4792544536f71478883aa6c3a8faad7bbbd6aeb)
(br 157
(k 8 15 0x2966a629964fc6729c8c881067a39272b82a6b275f87b09a9033f7ac651522b090ad84c458efb043aec88a2426c875dace4e63c0c52859baca57d85d9314fd7e295965990d47d4e1f4a763bd63a1662ed5b5fa1c4ad764ad6a4359640d7e2128159c9d4719632d5b5fb1c1418fbd67e3d4eb86a9e0a0add74fb2b12b57c050925663bec52c0e230f14a87a063ae1a0579372759c063a23687cc40f2b557acc81815c67a3c0caec3df6a51f6105190faad5abae22ef2628884c95a8f26cada9e3a1eca509b9f89a8daa72a66240d3547454a073d52c458a2947594a3ad4e23e3ebad5a0fa9ea944f4e3314dc456a47436892c75227a95ba69ec8923a3bd3588cc57ef7)
(k 9 16 0x29dea4266e3b476a22c72945f854c158ef5223098fbec6385358ef58f89b32c4891224a915d888a459622536bf93c0c81a1a14b031d70d9489589b2be3e21e373114e95bac76a532788829d7e26d671b4363aef14a56cf63b459c15764b44ad4a26ebb59bb42ce5705848ad29cbf2ccbb11e538a76297e2fca75d967057a8ef10e94a0aa775882a9cad98e7b17e598912954ebb17e2954e2eca759c6ceb8ec3c86a1217ef5296520b52fcf72715b0988829656c50a748afe3a445d6f707a9d7350ce849ea1db2b4d64ebf23e153050a938c540e25897e7b82a464e0a156ca40f73f54c15ea1630584b1df623c88b2c9b04dca55af503da3c8326d5b098192b49c9391595c742d421d6aa58a8295db19058a95db1593895c45d6fb043c454b0377826d7f1d0a1afe4e266564ae3b09098bee6e484ef136bf93c45ee15a4c96abf17ec73bcbb1217aa0acb0b35d8a565865a3f057ac0c8484164a76cfc538b376c85eb1b0ef4c54a3bd09888a50a55d87b63966f576bec8291b599de3d44cc84ef65bae1f47)))
(br 73
(k 9 16 0xaf5da5682c1c15f052571d838eb4761ea91091eb29838b97bc0c88a1281858afd1b1eacb87b1c2d525939d62e449d2b4b56aeb3a8568af2b4da3dc050f0a775c1e3a14a5cc0c2c66252972fb1365798a1bca75cc1c87810a46c3d4f076287d90753c3d72eb94bbc22a21e4f035f8bf638ed2a48f4344251f2b10e86a06bf08b84865bad1586a9c5895e3d4af479960f6b12857e2254ec78790d14e12152bb5521fc80a3e06b5022ca987c85035290d75ae42a4a787b1c84a3a21ec798afdee24eaf1ee87c7429d228916a2a4f78885cc76022ba54a52b917f1d87cc416a5c95af788a0614f113b51d87a944761e1195896acb868a70832b54eb50875896acb88baddf3b042577075787ac3c29456a5ceb5c96af712b57895abd7228a998c695abd7615ab92ec474ad5ca9c2b5ea2b61221e8d2b572bf45c1e4214f0f0cb88bdca99164d8ad475d647422c9b378eaad5c856a6d6a5d8b91763ed725aa3caf95c1d5245432d2ef70a153856bd45254d58c25164256a07556a3a9b0bf20a5fa18912b50f25eb62fc97a5a2c5f96a84cad721f45f9728b2d42bcb14a8a690ebf45c257707868528975cbdc5696a23d761368f176426567da5d730721a8481b55b092e52e2ecad12eb98a8f507d435761162fcdd4956c243e9154248d4343aab516b983afe06222890b15fc0c7a895abe2a0cb7aaa5130f1622a4a77a8a129e3a142bf1274251dad90d47696a7488911234b5790929c53c7536136a9212b121243d32af95c1d8e12f0d41c5f96a8aa0e22ab12d6629b0cb8688aa5a8b4ae0f1d045a57076296aa5056c1d8a455074456aeb1313ac4b52e2b5d6fb88856a95158184887d8e95a97868ad4745aa6c5697ea096b2b15aeb83ae5df2f)
(br 67
(br 151
(k 9 15 0x8aae57f0322a1671313359ae61aef3dc465de2cd7efb1663d4b9819152cced6388ac0c8984dacd730d779ee09b5485ca6ccb81bdcbf08aac454ad436ae536ef076aa536c7206759f6292fb3bc5c9f625dd70796877beddab3a39d441c4450753bbd8a40d0d14e86bbd075c9075790911636c0c83a2210753ae61aef5f9030a986bbc44c4d8e910a90a94354e4dae42c61acb31dee09b53aa4242a75c97e8b02ca9d6b459d6b38385ca6c589522c45a666b94b89b136b127a445368caa4538814d66676a85670d13656ca744d162cdd70777c74478eb8387d916c5116b91ea17284a2e0f211ea5660e22d6b0d538f54245390720ea145c345cc0d7e23c8a839a1a6d58942bf63876c35530fe53886c24f599a262a7092a6f5ada2c3d54e28447542bf2127aa9d173b13d828ed29deb1b0a5061aead55eeb0a15f9133d54e81bed670f1199397209b4984836ac4b31622d49959c241b52eb9818b31137da422261aa721a81884a0484bb566bf8782da241c622b51132d4fb219165d18c2d572ae93d1732d476d60c711999277d888cb51d0e24b89840c2445a271da4acc12cb94fd2a16a5292d110a726c96b94583f5ac5292d4a96a475324b5982649584cb667210a7ae516222b95396a12d5ca06122124b57281446670d0b98a8529f53d888951031512b4d8485aae50986c0e0ebb)
(k 9 14 0x9c922808b304d9b44cacd772781afc5f909264ed5993f27e4451547aa43d67e4fe8e9caccbf7db1c9b90d47876a1b095981dabb47d843d63a76a148ca0a131474da857aaa422c76ace13212b24150276c354e3d509142454ed29d170d0db0311d4085dc85da1eaed50acd7e1da222fb54a3c2756250afcac9093ee8e888485eaa92129976acd8f0f11d3b67e43c9f826e267dcfe2287aa58a43c20d0136c0c88a1ea95a91107acfd4e2066591f3f4d9b411345c750f90a06a55c88f23a9b2c58ef71197da06081a4ea159ce61a2bca72cc5794e599761e43d4a2e50f08ca056256d5d14e814d5430d0cb57853c9d7e2849b29d721332759c063a15226c4eafeba8b09b2cd6231c9b5494b2513a2cd4a1664dd1cf754bec5f9125490f21f3d5294724f014dad43dd062fd221131b8087bcf61ea78884fe1ab10cb5888f2249b54b1c3a8894c48da3240e42a541852912a787ad487a06bf1398d85392e1e44d0f7d8a581acddaef))
(k 0 0 0x0)))))))))
(br 117
(br 91
(br 119
(br 135
(k 9 16 0x29456e3aa89237baa43ca5a7ba5c48d133d93148d111424eca4e611a50ca42f67aa68b27949849ca424d5e3c8812f52f3d476827d0f14b6763151313ab3948b91dc7d2b529465158590d0a5a6bc44f5e2690b92b64286aae4640d2307d908b327703948c53c6473d4b43c54a07978d6c595696254c768225b434ac0e649b2cad468ad55cec122c50711651a3eae478ac527290892b5e2276892b5571d056d0e4294859cdc788ca55d0e3b0baea2c23c895288ed3552445234a4a39bd3a24465966a50e6669218192344429ca5e29d3c8a5274bd09d919ee314b385d2c359ee2ce166f4b87722424d528f1522253ab355857c352315f0b06f55a331d50c94929472f63a2f646126919493b24c0e29149ca44e894a452645c8d1a09d43c74869264eca542234a511d44ab4164e61a48ea4694965e29d06f1c4732ca4556a7098d36322864a0c6399272b17b2517a11238cc4569a6bb2d88896c44a69531506da69565ec94b084b9a47da8c3646b50d64ad3d7b8892049109d286524121a92a326d13d4891950c74f13993d0c5468f74b9e2530f74b89ea2d4e6925a92a7a29e1aab9184391ea913e479e43c5121bc7947a74948f222479359514e53185a5c4c48ecde16b18f19da2d6717)
(br 120
(k 8 12 0x5aa4c978732ce2e9f13d8a89994f2914f1145e5a910973996a19b192e3152672145899c54488b32d8b84b9cc8b24ca2c8422caa45d232d88ab449830d366627cad15b2d8b92f45c96a44a2a4296ab6221123aad44ed235a94e4e453cd52d8ba7c29ce64983cd1646ad8c94348ca72b7170a79e912116b15684ecf537338ebfcad8b32268e1129f06190ab44be222b6435d45856c8519998a2ab52313e56c656a26ccd09b88a74276236327c5a9433992c0c3a92223c8913a9fa6e3a2845997aad30888a2a911334795d44891cfd371d29e919458c83cd16425154d29b334de2a5555953455d763aad45850ce42362a912424de2aad142465664e5124e55b1d8b82869a66ce48c88b8aab56b0b)
(k 9 15 0xff09b3a95b0b15b1525a8ac4426c54a9d2256c342b6421724d95b21a0c0c338a933466a67039583e94e8bbfd0714a1859b034f8a9295414446156c64528754753a869154e43ea2e9f2668ba4572628a513a634a43eaf47521a928fa914d9210f25e9f43a921444a28b1ef175691d27c810475667545aa43a88b4d93345c8b59ac481a3a4fa74a0849cbd2b48c2c4eb0b4590743430c2e6621b330e6475670b8bab6322b52343409bb1a2c1852156cce5f071364344dc7666ff09d3591d21aad999ef1796a5c4a50b45e2a4e499c0e4a1dcb328cff167078e88ea8c51d1d51a067d11d8b90b819be1a45d1d24294a3a474918bc1c4cca790bfc2454e7fa2f0d969254748e93a56d144ce3aff133a694d8aa528e929534a2c764b0b091a3a3b0d29a99a2a8689d92c0e4613a56d14a50ff4e43bab49f9086727d024e61a7d04b4e70713f2be730b4084313a6f5493386c7632a10a992844bde2e2e5161524ec945091a44c5e8e242a922e53a841424d8a944c4e822249b44646f71112864a4662f0b8e88ea5b1308926e3b0b40c45837a843aae62e53c352248c48e1a81818643234661648c91a075f476228b116a3839a454e85848c4d237bc5d5aab1264550d50891c351512d869035ec453625aff24a286330b2168b9630d162508b1286160faa18699e725050303ad152d498a09d607194544b4eb11958534ea5ce7697c644aca5a073b479034dc4425a8f399471723243542455110f30343537234f94110b8a91748e1aa10b1a8f034644d8e74b97a5651423453a1c973995d18d13499a65a08b9fa5b0d0e6a991c455ab5)))
(br 89
(br 135
(k 9 14 0x13a414ff1320a7ad6c89ab7210b93ca5f2b1479bab70315b8ed4c4e8a514a9d3c8892a4b90de9d4b81de8e3fcfe3a25c81a758a0ab3bcfc2962294d4de3250891129f15a8f3c84fd429ba1c3793f85a3d52224558f28f0b929479a7a7c1351d9e8b986a9e4351d3c66ea13f8810f1294f2509fc8f1e23b8734492512578cdcfe4511e4f5024b51d4c5124ac4c5e34f388c511254e9ef19290310b478fe1a512f19b9bd3a2c46f142378f52e5632d06d1d4711a51e9d069334b9a58bd28466a74b9379e52f1714a274ad558a92949d0c23cab6c2206a515240d5a40d3aab2c98313a52cac3fc0c4bdea2a454ae60b5b54c8e8da4fd374ec2cde2743897297588988a594cfc5e93a4455b210a5948adcfe3a0594e85d56c74a590d044ec949da162b50e0bd2ae3a166529d3492552d7456e62294a7a7e9d928569546910b2595aa59bc5de28b13a44844a75561029d5088724a476267f13d94d7c548ab2053a284a51569dafc849284eaacbd8e88b2765353044d6cfe548bd459192822046f1a67f25069226b7312a7374ec5de2a70734e8a50c23f8e68907139a755615a4853a2b4c36f15a5287f102909cd3b4b3c836ac41b64a26af438865c84813c892c44d29d0d2ad08136ae52f09)
(k 9 14 0x94c0d2f11d9bc1c548869d45d0be6d5889f2131d4e8694243ca125f56c5c2c62e162449d45c9129f1113c85f308d2ad8481c53a5257a4348ba5f49589d45ca7c2c692ad83cb44be268591d27490cb62e4bc9c93e56c5e062b49693e0973744e3a6f1124392e4f89f13f1d11d4852d89ab4ff1729e0ea109cd052d8991d2b6124e44593784ab6060f553cde971427f4e51d0794b88b1e51e444a126e44e12613fab62eab055a74978489d13b130a989cfc44e724fc0c849094ecacde204b10b17a89d2f6125ccad1d4593f12dafcac4ba57331ea44e8a5c9412c63a8b23aa7838b92a49d28425c815e89727d7225a869d5622055d435421418e8893acfd5227c92c744fc0c99a8f2b4e9bc4fd024493a27542a79384b4de49cfea12127aa5c143257aa74204459d57339112458794b89d47cac2f4a912e37a75020a99f8734e9bd422745191e4593a6f15b22cea9758c740de1bd2e1bce6814e86d27497588731754225c795ca7e2f050a19f8a7274a0854c164b3f8e95a494a74f888a2c2754e9f838458fea5284892722266e2a49d9289d13a8f139898a927433a266f3f858a088b1fe7f137ac740f3330da3cc2d1e56c3cd24819164b48a30cdc4fd4b8ea5b133fab413af582919496061c4a783a7e2ef1))
(br 129
(br 101
(k 8 13 0x1849189f13e9d829f44e8bb9fad4274ea1d51a495422a53309ec45224fa2c4f84da44a95dc95e22567506d4d92ebb5a8a92741b536509524ad3a7513654aec9289d84a7e0b2f20a19b192462a49d2c657053c51627612434222752bcac4791948d36bb5abfc1ec9e96b3fa382845ba3cf422c9d9ec140daa5336b7194fc5c5343ccf54a6684b99c909e48285990a74fa2e4489124ba9423caaa925278a841e4ee50879284fa9d928970a9274ee9bd1c1033d4893a438b88d0ee9d1524ea3c975a90d1b49ea7445d4a2353a432869b92b28295a7b2fc195c2448d4e9fd170f)
(k 9 15 0x4145cc3c5a9052e5165d892a8450ad5272f1721e4b511a5ac2526ff07f8b8a11bc56aae5e4145750d27543298785096b5f14655891509354dcab56c5c3c55a2be4ea4d422b5572f2fc4c13b252d61e42484ad55a2d487aa5562c478917434cd55a449d8792acfe232ff1e25acec4895252c5eb606da6c5d251294e8fa36d76170f1621e2ff8c8631e33b2ae423c42d6b63f98e2ead45899ab4b110537aa5092a6368711b45554ad5761763c8934ec14a087922c9b8e2b59dc3c495090f24ea12b549842526b55dcbc5da664595906dadc6458c34549165555d36a6a38c456a13b0584bfe560f24e9766f084a4cbb9b8bb37845ab5572f04cd573556c5c13b41828a09e4a0a744ea2e530f89a3c4144ec4cdea0a4a0ea56a742ba265d8b685a473f5a84baec92c2c92bc425d4b38a4ab50ad5aaac2864a234bd8485ec245d92725828710ae9b4bd88c956b2b16a1d4bb17a31c145dbc4de274b52f557139792721319099c151625c4e97b05849111c56b2b7fa6c998ad43d1643cb58a915849330b9a0c3c458ad99bc44ed1e57cbe13e9b388a92f626b5888589365c89f50d042c438922c52e61e8b07314a8b24e1e5d85f1c53e2ec9f4d90f27d42b594891047ca5e28ca7c3c51939890bc51945ab62f07))
(br 94
(k 9 13 0x45a34b51264696b0913a518a324d73051464ad0f3c53a15693105549568d5c887a342361245aacf156c4c4989743cf14e88b24c971269f5c80c2932fc250f116f156c1c88a1a89897c4e1244509090cbe670717645bfc888a1a572f848b97fc8d2e44c274af89bdd5642492a267fa0f310ea41d7711222445fe0bba5c460e715a9132272711627c5a8dabb44c442566f4e9091bd768107349e560e691ad53e718290b0e25abfc5ac1c5d9165ac4de29b1028b9171773f89a662049fa264615b0921286bfc48e6e4fc1448c7fa1929416260c3094586694d1356d270f469134148e87f56bdc1fd1a1c53a4951d23b050e65dc25130f558ff0ff439073fd12bb22e8383ed16469f05341cab4691649925213414c4a1ab71144c3d6a23b1713f07034c753a4083fab51aff0459c552156459c454d239e9a53a408a7a0f29414498cd1a6473d46c3de2a7)
(br 84
(k 9 14 0x43c2e5165abfc57a7e1168d5cc1422d5643c45d41829dd1a3d49fc15170de0df2587a747b9224161f0d0f743e4a3dcde2bc3a9226f8bc754224687a2c7ac5c8ba8487a2ef12d55b1310f4592e227210e689c5de246531227115a856915435233328ab511d898e7175088891145c3c2e9175051a2828d45c15730720e2d5ee43cff242f723287c1ce642d0f4ac2a26d9b9053de56b54988bc144762f0b1175a91d45bfc1e28b22eb556977071ee2d5fe2346d2742e6825d0e645a460b2b9990f0af9846f8ea8447516f121a56a1eafad45096a475e3171765791a43d3a4fc4fc96a122e42e7e6f8e845e17395261b0523a20a4166685c762e1171d8791d7baae268f07315491459239f91314d92c3c8ca1f177a887a3af124650c5c9f8cd4593d8889322e1ab57f92b21a1be4224b2f95a2f0f7b8b522c5a93a4cd5e164b145cac5c9478992b15e47c76671782b2c08d91c35ea48dee242f12d49fc760e11b210f722639a75431d13f434a2434ff238782b5e21e33d87c8487a470d14b50c741cd3a23516334a39fc65fe43c48a1e3dc39a763aa121a1ce328390f7bad44884e9ce1e1ac899ec99a6273569138ebc62e2469f21e5522c43d1643ea24751e89c5c99a8643e26235160de5d123219b57651cfe0aa7)
(br 79
(k 9 12 0x39926a12461423ca4e1e0fa7312737a8c1f4f29382ae421af75a8ff3dc8497625eb97bc3ce6495090a192ad5268f0a1414b5a1882d0ca1ad64e4647b8717fad44248b2d5ff059581f5fe1728b82d3c2e51b094941b5354364a43692b591a6c2d4f19392921b5b878f116a78c662ea185ac645ac9c94a4225282c36b70f49890c3c868b58bc2486850d34a28bbfc8787326b198bbc4458e68c88d2843ead61b052324d9422330d5a8b582d0e46a720a788484fa772861e4142e6567890546942ff08d5c942495738687d426570f498505214361ef525e86c147891d435053e88ca1a514154eff17621b0f3c8b943d2f090d628486336331791b2c4b942464f1a98a12d487ae48494e4a56b0d1725094f210b9878972b70f3588f7b893ad4f112194c3d4f533982e4a787ca49dcb45ac9c29d4243d732104b8f2b9a0a125acad2707)
(k 9 16 0xf741c7b9fe3fc65c8e562acf18ea946687f9c52e3fde29d0ff338ea3fd2e55ae4538a714eab5c91323ca68793e91ab932c4551a78a9d4a2ac9708f10e55a9cb20e75511e539974d574e2f14ec3c1d55623d1329c9707d53a34538f789aacc24247f88f87a0eb922a43de3133cab420a55ce4f1898972460e294829571312f075c83a83dcc72b5a9563dd3787d4c1631d14978a466e13a58c142cad657331395a8584daa7939a4a45e2474cd55c4d1e122424f74e56a87a948799a9d10999a5d962acf10b53c5fe2269182ce427489a45571d16a454469215588d78d3e470f5392314925ab94b96a4249998e6e8f1193c4e646447ac66707139454b52ac4894af1918e6a71115a83b9fc328c29c99a8f558592c5e313568a314224431cae668f05ca466639c1c5193a28c5c99c91468a52748f78896ce437c74519d5431313a274e62754644d0f22651a451a1fc7323aa350a9c959ee245ea4252e3fd422848ea760a184cd87b2d0317057a6ca725a8488ca5b3347a5d624ac4ae469724e28c978b8a324e9b9f837a6ca32bc97958af1bc979cc144b94f0f5c88bb2ca714692a6625ca38b9d492a2e53c3d420790fa91828af07fa1e9348a9d1a55ae44891729d1a55ab49b9fe919234ae0a41d0f9487f15f0f92857cad070a3a8e7e51d3952cfe57c4e2e0aa9153a842354e4d9472ecff41e220e70f14eff1270750ad4ee23c25e562730511eab488a72ac9787ae44d8978787325ccd88ad425624e1e7d5a89b0ea8f4bac4246b988828c3c2171347aad2258ab5170d)))))))
(br 93
(br 127
(k 9 14 0x57ae482ac4990a34787d173094da5c49e0a8ca9c3c493c15624c89b232cb4384d9e44dc252e13f93ad44dd5a4d8a52648fa32b565a1c4c8993ca5cdb0321e789f62c60a216f13ed3241495ccc87a655e20e8fccc4646326e22833ed0e538871078498c29e0a438c70d146919093d852bec86c24c72b0fa41613034ba548ca0e26f053ec536561c61ab510f86a66a23ec388f6b529a4de0a6f0839ba0e999f837bc49f905999328310326f0d4fd1e4fc81c7d0643536b511114641c667efb438232871ec869bea3530265966f1ee461bd4648d514ec5541cfd4e4ac4c94ef112b9988ccfd4e8357aa45694615a264a340d06f18f9363c4b5839091534fd37117d89b21e99a0d5e1f495a0f093ec849f69390785ab47d84cc84485332d24230c255a41c8357b144a9622d6a257888becb59691f2a6fb2432b41e129b4b88348c4385337d4c4189da0e0e08191becb551cfd4ebd1f64f48965923538478996594ef114eb50bd88bee6a132cb20e9741453ad4fb938a719653bc4fb1114351e53ad5522a40daa9ad8e2b521210f2d7da54cb10591a9e322566f10348d3253bc45e919a9a46fb12b23286c9ea649e062e4a791ad5369f)
(k 9 15 0x1092d45e8b54661a4344d4a2cfdf684af4df230c54652a222fb18b095eaac84833bec4dc250d91a7c42e324342557b095590b78abc3157a3ed2f5992b4347daf44c919a09f62f432e9a264fb569b6a3031f64bd2649616b33c90b48d2b2470d2162b58abd0a98bd49b165e2872185ace1224cab42d2b10b21c37c141dcbaab928ad32d32a92762a60b0d126216953b8446122434385a5506bd0de4c86f132974992521a99079a19192b65e86c250eb3579231234bd1f92a1215186a07231532b5c9dc51e864ad192e65efb24e1f7272a5260f32781a3c2d63216a4ecf327478994240e34784932792d686424fb0e2b50fb9695e46612970715a9727797acc51cde1c448dea819253ec8f271432870397a46773c896a1293132b30e3034bb2d3e2329fa0c4256ab30a9a987f16b1959a7c4661a224710774ab157aab07b4268650c3c4f53daa67e3c413f433f98b0990890aac9f1c5272a4488e35186c8d4f0f16640d8a267054ac62aa2b35792b10d4ca125aacc879e22a56b0318a42632af2065988191186c65062a42a54eb38284cacd037888c8e2b3222107119faa56a879d8972a425cc6bd0994b9497d9495aacc485117884ac45097d8a95ac0c578a92bc81becca132b31665eabcf25244dc0ca8aa56a2b4c518abd09938972b34ba4e5e2545490397beca7129878b9a09432ce12136f143d324b44dca4a1966446072f7d9e42f46184884cbe0612981bed722e4388bd97c249959a5c81a5216681927114d85cc455204251f032ce22712a67624cb911e5caa44260627aae97b11599c65eb54f82bc97869f44788cc355e2f493c3533050bd3e857c8532f104467eb32230d47ad61707))
(br 101
(br 79
(k 8 14 0x969ea4b4a58cc5c958a9878a32a47d8bc143bcfaa392353853c8c93c0cb6f112d4752b828a9879de2744653aff439050fb40e8296a0b3d152f510a4e9099190e2149d1b54b198ba0c46e4e4750d7791729d1d4363212781a1a7d3f8868878cbfcef2331745a8449d0d426467d83bd0ca949e0a43422e0686c8cfb77854cac84c8484c34ef08b46952424f5909254261a77a4c48491a5dea495093ba0c7d9170387854c14fb1528311a5492e31906334974ac8c7da0aa30ee2a4712367a3348d7ac0e2eb914e18e4e2429714f3b8c92529c49a76b93f9053ed35111829312e5f67110a508814e8a16688ec244ebed4b198b85099b1940c9d9198bc3c4e8791fe5a275120f240a74222893ca967a2848ba744ea9632fb77acc213194142547d51906f17f92f1473ba0c3be8eb3878ef43c54c14ad94656ca3a989d59c662eaf)
(br 127
(k 9 16 0x1fc78a0a27e7b9be1e8f086a845090d3a906a326cfe434fb24e49e570512b548a94993d81c3d1eb908ea848ebc4fb7791947c779523bca9b9946466062a4ef49cdc7dc9c2a61ef715251a0612b193bc86a3a4eaa50717478a3147192330d1e28cc0c20e324644d93245c75e2465f6ef43ac451d361553ac650d445260938cbbd0d06d8186d7789b869d44651f81889232969146d25b0d77a0d0e46406d49bbc36c0c8baa632126a1116b186ce40ae319271924f117788fc9e061ee835495b1531f106f724e1b2b04c5ee831ee86a4d5249ca6c66070f47ad443d1d8c92d232a18690513f8ebc55245c8eaa58a43c87c34434e6a95aa9c788a1244d67b91d244958b54261b0fa192b08d9586f5ad745a9234b033a048c9bd424651a4356b3908723b3777bc5463dc5494450e6e3b8b57b98d0508fad5de8711a8c830a3482b151928eef11a3d8dea9b9c5d06af)
(k 9 13 0x86abcf7059a32a12d61a7dbbc2ce1a10d53ace8e3eca121a43622b92d5ee4a45ac35110998e8b12ce530f1192d61a7d8993ecb51662844353d3e995627f87cedde93102548b3909212c4b512b87aa5ee232fb7787d8fb5996aef43cbc81838c356a5490d0f53784c9be420eeb586c3d4e0a37dae481a1a49d477dac47d90d43d721474728e87a1a935a9dc12a45ca5724350f21e86a4d6a9777c8c5a8fb43c52e6a87ad51e1f650ae446506b117121a52c6506b50a15893921d6a2d5ee0b1a3a1df6a316a7d8a58788ca840eb27a3bed0eb37787dbdc488a93be1e2a4ef3dae440cf73b9164e50f778f754ad443dde4750eb34b8379f719234205f682b142342352d37bed8a9112e50c74628a5236a910ac559c3d4e234c521a88bbc8e9eea1256848a3c35deb51028e933475ea2749712f1d84c644551a3148d9c8c5102a98e89c9ac40a2237ccc4092a629534741c143be8e314a9378c520aa914a56d026359c3d5f17)))
(br 89
(br 119
(k 9 15 0xb540c14f1d509e25ac1c162448c3474c8a15396b0f3ec4cd2e2b56a2d6064e488ab5f72f2062b51d839f621a9929cfb13253c745ac461e40c49652112a7abc3c4b45e99e22fb142445e25ac1e8e2d42b52e5ac1c9c91156bee5e93111969192d63625eb58189746433652f109792fa39c4790e3310f2b988ad60e10a3c8ff4f464142a79d87f26541a3c1c1e68e49444942a766c749294e2f56b118791b2768dc4410333d1c9788a332f7da7c8d8a9a76a3a9c9292e13a44af54f1d4461e13b9ba8f2902f4f3414f95b2f8185d2748daf52f12a10a8710a46ce6a725d7b117daac51e3a8c83790e47513479888903ca268ecd928ab222b543c3a89ecb53e4f61eb9044a3256a1c96a329f50b361a1fc78a0c51ca54450ead131789110a13fd1e5a9f0a38df3750c760e22a96a1c8aa5a831e24b5025c8a10509e32d3fa059b3911e204a6a7aa53f8971fc8f55846c8f9ea32a72367f3793d1129eaf48ca7aa3b350f0f2224f4899887f5ca7c26a878ca2a88ab5f71722e92a8e17a61418898e95a23a56a1c419078e9bcb95091b454a3a73254456a24c94a5c185065a8ad22f3947542878c88b96acd2f45e843ad59a8322a294cd26642ad22e15a8712f33137438de2b52f1766c75e214a43d748ea64b514d2a7398ea3251e63170cd32847cc511448938cc961f0b)
(br 131
(k 8 12 0x8315a8ea3c9b906af0fe4268e284b553c3c2d59a3157a12e994263a212972d488bed5a2127d9fc2129762d1e1f2f13654890c3cf121f1d257056290d16a8f16a78abe761bc81a427924238a5cbd25a25d7ab997a4c568959bc263157db35524763223c971e27d9474ba1c25e5625e3a6f62c5c5a92f4844362e5aabe8e4644789957bc4b556899233178ec2c1fca787a0a5a8b5938f13ecb54d8f1464b51e24ed42a76684b96a7116a9b1421bc9da9e1e8284a69a6d22f2d7d9fd729f)
(k 9 15 0x152628bd14244aacfe07f314d2205730508529481628ab66bee721e23160a6f0fe8c90562aae3a10ec5464b53d4628819c825d8a812863a102549bc8741c144ad3a2955a256c523b0b5ebc55e414fb2563d5565a9e27dcd48282166b317d92d41495bed727121228e66bd65a24b03788b98282ecb42374796bd5f67f21a81c653f171f684911426428187f27b111524258b4728e54947628fe6f040b14fe638b824281cdcde889fc213433f9523c50345c7ac848b88ed0e430962d1d5626e3157238d4c24a98a646f4258aabd1c7d85f5e88497d8a0bac55ccbd264c48bcdc92d444de2e929e456e5e2e66e2f6868b242485294c6ba5a88ecdd318b9514c521444629be4a9d1254c57a4bcaaa234390c26161e2a5232548950ce811e2a5629bc22e811e2a50958ba134762a1c54892bc50962a4c4aa8e498f15289ba3317495025c83b95a8726256a9e935ec2d5e2a4a12d48c9425a8672a4428f190b168e9328e51e0a4853f888a1d1d5f3f9118c84294b294753b23b5f10a23a859fa434762aac4648c8812958b5b3384f48923b19ad9f78347a3623ca90674093d4291ec511f19a9823e32cd106c54384a895478592554b1913a42878a743d68278a168e3c54ac555c5d4e51c82a9c4a8cdad89d10ab5126790f2b938c9c819f618e2e9d93b51d178d83d64a84d9c36bee5e28f0929e867f24a4456a254a527b118b8f153c653f0f)))
(br 94
(k 9 13 0x45c3be22f725e8fa2f0909397a2f07116318a74990929c8b41bfc51c3bd2c6145d064d89b7b89b254435071777aac3bc9dc1c83c5c308e2ff4192f04fd2ce31124a88c2c083a59c622ff4dad44754e898810baab1bc8e90b9cc4d2b4188d8b18ea0c4e50629e3b370974d93b41cadfe282539371d1269f08e92b88bfe8629d414cca4a83175491d4a6168383c147f8f6558951dead3184aaae2618b071394a97256bbca991d4a5dea74987fa167741d171fea70955883d40ce4568ab28e9f14effa1853bfd8a27c93778772b616610ff628a19dcad85a5ca0a4a4ae2e4ed173fd4ea941c3c539364ad43418c50951de2e8323a475de9b22ead85825537519dc4c62e6283cc5d5aef16a9b15a8ea9c4750b9b88fa3739539115a8b594656cdc9dc7c8e898a54ad9dbbd2b8ba0dfe24c0fa934da7c90a22297118991149ab49d8a72d5fe2d6162d49f8ba0e0e41c49b1444cf644c1f63aef49ab47fa1624c56d1e825a9374ae2e830837f841e52ef49a9e1ef1)
(k 9 17 0x50dee7792983a7d0b2762670d424c6ff1133d94611f3d507b198d071703d50d455068d2a4ef8b90d21a8ba0e1612d8bc35fe3fc41c5d3ea10a114b88a34938690b3fc8aa22937793545c9590d4dbdc41936ff1270714b88bbd3eb52261533b4a495bfd0b06f9ba57174184593e4a61a95a350b11aa921625e52ef49c3c4688d11a9b4f92b2568d5494727c94c2c2a5270f1438888d2d488cce56ff8689b9ea8313344cba44c9ca0d1aa911348886d253941c2e2f0508d90889a430f22289bdd52424b51063b9364b62285bdd0f86854935468772ea0c2a452dea5d235071f26a5493946c4e2e43d0b0f2b522251a271777aac5591d2b50b8390b14aab053a34ad78a4e1e1fe830c618483438f14992955c3c41de209731c25057fcad2a41cff10b3fd064ad270f10749a1629dfef10de41837a4e570523a23b2187aad521ef2b20a78c1c7b854ab5398c92b2460a475573301be929ca460a244a912256a2de255c4c4695a488ad78882a568d2ad2aa30e2234c2235e2414f14a87ac648ca2695c144ebc50242c256899bd224ac9546503059c8559032d06395c3dee838b8ff22e12543a0e162349747445a4b0b49c3c8592516141c5e1eab126116ab07d234b2938782ea0d078b8438ee8395a8b2629c9318a8839ac5e1629d177fbc5dec5))))))
(br 101
(br 127
(br 82
(k 9 16 0x5391740d6f2114e5bc0445d5e206b71da53abcce40cc52bd3e2ecaf10f1b40c2bcbb9b85dcfd6e8b19a33656336423341b56f4d81c2419b472ec5dade42ed1462568ec2539578b1272b781c5d0719057a7cef8e88b2dc41a7eaf9089f22cb712a45d0611b5350d3eaf8ca844593257418e82445533d11a2de0216e8b8cd36561235ba2c8e9419e98c1423c94e9f0aa8b9ecec22d5e5b85ba2d094189f29d2649c45adca791d3457a664222c9929a9f176121aecf54d45ade061629f23254abc54adc2a4f62548d284359ee832324a9dcc62354e4f48d31422e32a90775798d3e27a7915e0d68b3dd528315b3594d3d5ee539cd6f430c59ea9a122c55381e48322e433d0f20b70142502548a945d356f232422c6324653e3d445881484873d5bc0e2f0f24e0f2635d89f54880a8c538f54fc6c16245a0d3e53c3e2e10e4653e80c6ddefb1ee9c91987a021773d0b228a3495a9689a469b1071907d5d83e8cabb3495329a66c8cae99a76c4cb2b79092120d0f232485195da1c57c3bd364222e1e42495c45214189093788a2d76b78191b49c3b493d36425920640e2220695904a190a0c33457a433d8d8499cca32be4f01778b11265344f4a2671ee8327b0f4788f20d6f21047c3cbb112839ec4552b5)
(br 145
(br 99
(k 8 16 0x21e8d12280a1ef1066c250d2631d24f01484808cd4750f404da428770e26f48a9d322045f1322451a4f81f47b27334c6a74e8630c6a711a37a8c1e5329b19a53a2c8ea329350afc489094d9174248d4e828c848ea434109141c5d42b717e7889d9c93d878bf132a78e8a323a4261a99419451279ec1443e7b0d13d9389977c74fa1debf23af148ac429e1a142a78e8990a14f947173ec4489f47632a76691d29d36a914e4652a09137a7ca329d8a548af9d44197f3b415622433d1f67886548890afc44bc4789c59b3500f27d4f98c538aa389ed7f270caa91053eb1420690a129698c93a5a6d06d9897d7e4b51d78a6d32bb)
(k 9 14 0xb1202b53fc9c2c480ad64e9b14d338b91e2b1126b53ba8c4c9f68b9093ec818833c4ee994ec4dc142a5063e92317588774dc9aa6e3ed0993cec9b9461de1e1e4ed3ed0993d346295281a4f0512740d2240d5211acd1de33503469b51651c5d720629f4cd78cdc828a0a42f526d33275da7c49c3aa0b1b4f833a6c4e922414ce9f8195715b4fc5c56e2f0f1625089d284c64dd174fc0d1640c27eae2460667232859de464ef1330b819dc8d88d466ae46607170ee099274ef0b408ef4996f1f6849da934fc9d461370322c9aa321023eae4b107d0fa4731a664e9f5dafc86952404c620ac54f88eaa48288d62a7c4153e8b91d5499e361015ac85171420f7015acfd1645ca90bf86a44869531d16a8b8b586c054615f2a56a1325b62c8411ac52d88d2a5171708b5a97f0d878952645a9330d04498d5329a4ccfcde5aaa44ca0a314a94149aa65e224e9aa657e9f5da9c244b554850a0aa74253e0f14f8b9549fc6696a4e501475e2a74591d0fa4b612669532b04eb347d4f89d2a51721162244cd2a54e22d6b0d09d2183ea7453a44b6274a72a517178784853a232869d4834dad410e429cc5caa8cd4f8bf2452b123554ec260614e911164fac4a914e0db034353654ad576b7))
(br 68
(k 8 15 0x1ce2e11a9d06d4fa658e031bbc8d4f8c73bd032828ca031740a747889b155029a8ef4d662995180ab278ea32c73bd030a31ce2e19b011de8bc751963a068110327e32808738ecd542bf1271e2c519a2657e315f7354f887093c153262a7e0629c7d946c511d26b094b57e26b094b5f644d2d475e29963aec538c71069f62881c3c1cd038ba347b8813bce646445c148ba128cd3606bf4e8ef22e76c0c8e8838bb1d42b71014c8a75b85ba2ca69b5090cdb8a6a26cdb1913b1181839906498b721c7581833a4c8751c64498ea4fd071104c90e7326aa324e4e8dc05deb51763358e0cd41add161e33f113878afa9b1d5091378b1d4e27c40c39a9e1e29c2859a9f8cb1c399423dc36c0d06b78b89fa7c4f8a79faec3d5454f49a8f6cd8c89d2366228c8345c4fcc65ac77d8535266d22278a628d10f4fd4da0b356aa9)
(br 61
(k 9 17 0xb53c4859771918efb23229de24ad6a31df60eeaf2dc96a9e1f4313e5b93b21c2a632a1c5d5e2a43c5625490d8e2a454adc33552b57b88ca54a9265768316e2a54e2c4b711d78aa44c952b57b82661f0d046c3d4e8baa55e1fc5496ef723a4761e2d602a745829d52f1152b55dc4c938b716f0f3c65624eb516a136b5afadc5aa1c20c9f9ac5e330305aa3c4cc861e638b55d854aec5485b2a62f0f1da3aa2e4c8995d88cd2c4caee76c7418c72bc2a58e2a5768315e3dc5db1d6231caf22c22e42bb4cafc959328b8f72ed52b50c74ca1631e76f10a963beea62d4fb18e8bc3c7b9171524cb1e1e8314e4a8af4193415e8d2d4bf939ee15e5ac5c54b1e1e631010c757c3d1a2a56a10e8babcc73dd073fa188b9dd2b464589769515e2d5767ba1ea989cc445e9616e254a941c850b16f2b5d813a54a0e322ec832fe433b0bf909e32b6382bca98b91963cec5796e63a165dcac9da1a4658e2d6569387890845abca931c54ad6330f0b727e428698ebf10d4f64231d058f8c78ca0c869530b3ec7b887bdd5e638a92856e2857e16e5ac3c5d9ee63afd262dc5a952f713276b1d072bb185396e5a97f270b65f91fa582fe4f2b3990b47d1741abc21b2b5a845a657ef71e25f8f15b92b5791954b1c828b924e995f853aa5e2172a95aaeea6054c665a78abc7d97e969e2c710d5a85ac357ef713e469e22bd425a9173bcc716a4cc357e7dc9c2121e55f274c62e2bc98a32b795927868b71194e932af232a963c3e8631c3c522465053c53a23282c5d5245ced50adc4c952bb0ee4853a33552508834dad6074d)
(k 9 18 0x859ee539761328ca6ebb29de223267404bb5a8c7232a70a78caedf611aaf1e2b7066c651aa714e4dad6866313219aaf29ca915e5b86353c3d1a2ec4b58ea714e47aa5f62c4b714ec725a0c6a7136998eaa5e22649b256808872dd768b136a95ac4c27cb7878bb2dde207d45adc871094ca3c434ea465769b5ac0c8ea429692b40e82216af216b12de1250e2e47458953417881852a4eabc8e8af8baa48b9178e89f2069b84ac63227c8cac44d63296aa5f62a43a8755b90e9b5aa0c466567b84fced2b8785da7cef2a63613ab10eaa923495a76f11522a636126ef95ad45a93a4851a1f49318d32858c79d84658f3b1ef2b22f1bc1afc93a2e858c79d91722e9db1c5d9531bc1bed462d443cc6bf11b5a893a8d7eef0b97d82664ea35f88b87a7c5b919588589336b132635fb1c18efb43d1a43d6a46d0f16a7d90f4662f3f41aa6862be8b932b51e246b1c23a997896a46aa6262c42de2e5aaa414754c3d5e9f0ea8b9354b4ed8d88cc5c58c24ed9db1c3ed52588b12a45498ebb41887adca94688cac57e256a93bd6a9317618ea715229c8731d32bb2dde22e44fabd1a2169b29c47cad012ed6a2e449cf138a74639ee48576995f85d96ef1176fb0ea80976b50f73bd3a31d62bf3985dbc454a344597646d8ebf0ef8d976b5498a5abc2dd52bb11945d1f96a12c716a54bdc18f5576a3a2a476d5463aee5b1b41d4c46c5b93f0f418b53c4bf779192fc87a3487a3af16382de1f1717ec705bb1c5b93f1787a0ed62dc0e30f5791953a344655e5c952831de95ad47793e21e9963afcc62dc43d5e4050f53a344dad46387731d3e2a56e31d0e23b193de2e839fd0c6395229cb70998eaa5e218eb72bc4ae5aa9469014acbb10f6f25aa95ac4cdb31)))))
(br 119
(br 142
(k 9 15 0x2fc27e46b118eab2462475b458aa9d53b27666b709d5996ecd0b7a18a19ecb39dabc184ed5597e1daab8d91710617f31295273b13b4984e952509ec4193a50a249710632942a55bcce1ef712e2366695eb3508b32ac8ba6697166a18789dc3d274cc50d33589433f09116ea199a5d7e2a4579daa105ba5c57acd43338c8ed066b1d33632430f46c908a176c9c90cce470d0929331b04ba85262756f330ab4292746ca6a7e576b733508870daaf4cd057e18e2657e5b9564bcfc136ab63c6c2858e2856e2652f331332791899adc5b93318e43a768b5f9661f55ea10d2408fa2cc26e46b745a74439463dd1b559661673b57a65e301236294877b8651dc52a0d5e10ea7cfd1b3dc3e906454b332abd424cc55c6c3b4ab2667e979185193228ddb3f1725195f3309928caf9ba2f1b0a25789119a6f12eedaabdd7e10a971dc12288902534b89714aab3b8f4085529dd562ac2069eb927eb32bd2e511625487352891578a5244af5593f1029093f1be234f0fa50e2e55932af4b994589554e8af4cafc5b96618cb35787324c57ace9e2dd1218d7ea187828566871524ea5c50897408c2af1422a47325d4a1064baa4a157c3e322bc51ac421d66136912a49d5b8bf2dc5ba6c51a1d633309b3b86d4387f27e98bdc971eea35f9664d459a04454972ccca4b57a65e30b)
(br 102
(k 9 15 0x2670d0f15bc0c4ed662cd3e2949d266915bc3c16a59ced157d8bf17eb781bb42cdf613f2117f158182dd7e911664ba7e1a3ec4f9155096ebf16622b034d92e52903294975b87bc6d26b580cbc878a15193621e935a83dc0c37c3c3aa2a8096b27598a3c0d0f20687c94ed13d22ced286065061eb94f833c3ca313e27e07370869da674fc9d7e15275454266c70d0b53ac043e94f29eb33793224d6b0f4b848a026f20240526a11034350f20687a029d3d892c3d0149acc4949941883378931bc998688aa326f7daa58e09b25e6663c04534754a69e9dc3c4f85aa0ec65645cd044ec9441a023aad537035bc8c48c5a92e5fa4727868a30a15f88751967397d8af2dc5b95e634cd23021ced33478a14f95e4bace1e28c97294b314b4b0af25e6620546bf04698d5e14a8f25c4f54d40abe662745aa3c971424ba25670f16a5286f21d1b49d464953110f46d2752cf566fb07927429c6d3e17e9f4cd1653d27519274bc8e03171424d8fb519154050f4b87726c7b88aa9a98c3cf73ba4c8d9ee203033dd3626a8951a1c338a321e7e7ba5d6a0eb03037d3d3b33c3c142678d880a86063ec50c64f151a1c4cc1d50f3f9ca0224e1e9759841947262f74d89321d2eb51263dcc6a11158d8779f92631a8d7e16aa51e29d17e8c96a78a6c9f889131a6a5283529254ec3c92a1e78bdc20d6a2cdda152751e29111740c0666495293c5ee4a517494398289ce9e0dab51f6c74d87a5d6e13543ad4ed26417e8741cdc11ab5958b710e5b94ab50c250bb5071916a4cbc42562e204b73e890a956a0593e96a8ba362a2dca5077a6a064a14b2b1dc634cc3d5f0b)
(br 92
(k 9 14 0xf71472723691c0c91a1612e2ac6f24d6b0b27b1787c8453e6e948a3a9f3776855825e92aba7bb6465344bbb49894d3b69e57a8e95cde1616aa78af24c97a6c2c1cd3157c5e1e45c2348b9b66232d8440cfe51d0b45e722ac970da1b5da874890b45e1e4b47925a2451a534fd3c22e9f2ad2245d3528f495087f22d6212f0b1471798afdf7151da25b3112e917b84f6468d17e7d04ba7d7e48d2b55bb4b5819034552d12e32851a1c97a797e911174ee5a2a5152fe3625e9ad3e069f7d85b662aca355d14faf8b5558a59da2f3d09f13139aac25e9f17152399673b7dcb61f1125e918935a84993ebf1224fc8dda48c48cb33dc3c4f90ebf8b843d6e4fc8c5aacc19cb791a6c879339f8769fe46bf9dc348b82aebb1110e59c5c45d0d0ee4b95e8d55d2d6a46c8ac0c21d2f3316b112670b12e25e6651c5d7e0b39dcf44ba670b12e5593d12e57d366610242cf567178788745493898c5d358aa3424f358bd743de2f4d7d893c0d1513b45d0222e8190cf45191716f154588d1f48b9b52f4d0fe93c364701)
(k 9 15 0x4ec435332312f170994fa2e21b2921c91a069f50afc24e2a087a4c9f9ec8de240c81a7c88a2a48e1a935fac421b23246f15884350197a4676a8481a46b112381a7d7e24d235a91b09d5f89d5589323753236a58e31148d6b012325b8f71eeb11da9d5f8a30a94bccd1b1e2f75ac2e629b12e1db19256b525648a5e662463612f0b13f19e8e4b91715087488b34fc6df608b9ebec10e8b9ce36ab2668d88ba2c9d1b532b580901202b513d2262248a02fb7b8b70e6ab4a439a3616e73a187399c5c133214bc8c5b883234b53382768eab0b5a3a3c4491a48adce627450cef5d0b53486d28d352f0b87899c0480c6c8ca7a4653d8b8fb22d3e0fb214653d5bc3c7d95643d110aba5c056a2d4fb4050e296b5111484812a67b0f5bbde763ec51942b109f7dacc3dd1e277014987325c36a6a28e2efb43ad64ea5099ade1e26659cee1a0bf1ecb39dc35da54c87a56b704e91b315a9daab0b741887bde620e65abdd0f529673b8885fc04a1a670f020e7b218782d67a55d2e02a513e9ca02205112961eb30912329f86887294bf808630f6b30912c2a6a061b3387c9c1ec39a94634ce1e2642cc3e03318b85a9da8321e466667b21e266ed8ca9478a1e2d4284a541bb632b305992e9d5a831c54f13e88acdddb450912548aa34c23c446c3d3225c3ba3458afc4cbc4fa1b4388b1339062dcb29d0713691511526cd4ee454b28d10e0ef0f5b8a5319f56a15541afc4a830a349d255071976cc616af))))
(br 123
(br 82
(k 8 11 0x81c2c15e831432b2452a131263138ea226f095c962e1126f8e91d88d0552ab09dc45528b90981844e9620d6f170b7a0a430310b90aa656046d2e6b171358b96f0380ad48589da3c55cfe221730118a54aae061bc8f11f1bc8f92ce4939039a94d62c062efb13d888b72ae3a4bc9499aa692554c2e563145355f0b28689adc8992f4ed164c93b44d6aa99082de16730964e47ad2cc651e16af11e22c9ea3aa95bcec80a568e8812768eaa67a15246cc5eb330e65385091a7311a1ea83549ec236628488d7a98d5e20c44883235ea735bd0e2f0f)
(br 75
(k 8 12 0x24eb52a42e4b586884c043ee02b9818b9172a949cbc3d4b98190d21a84cac3b573034a8998e70f13f98887ccd9b110b38afa9a7f1199c7552ab21280a1e1730923b3325a8796a8b8691d12b39a3b0f0cd3a88f053668ab5ccfe67115485a9226d2a4b93d41b56b0981adc78895c256a5c8ab0cd5ac34ee1ea5cafc534995fc350243c5361e3ed0eb905d335221ce1eab4a89106f2655e4dcc4a6a1ab912b92b347da1a43e4af5078cccde4cc75530b1424b50f578875c88340d6a5582e4af40c3e162bc88a02cd10f4055e55ae49588187bd51a3d4912e44188187abc06196ae52aab628a795e8b08ecce5a53e1e815b8b710f98abc4886d5b91a939251472da7ae49990f39b342629ecce1f1d0b72626f87bd55317)
(k 9 14 0x24c5acbc378b52fcc717018d1abf8b96ec710b7886f08d57c2c938786f24df6a910f5b8af4a8b51e27d96b0b1e25aadd521e24451a5fa4c78add8e2dc3d51e8d1525894efb11eb510647afe2e07a98d525aa3c274c6bf21e898bf31a9c2e44dad51e2069b5fc2c5c96220c42d37035aa1c4696a3c4bf488f122ebf17f034e85ac34c71e224a755ac0d3611a7f21e8f17243d9a7aa0d52b79f9b48b83ed9a3edeac754885c3c1528f85bc42462684887907177abed621068710f8b91753b349b5a84896a3d4cd538cd50c5d7e2129531c84a26912662760647454c46269b2064a9521524dccd8ecd558b50c6286762762e8117e4ea2c266915596243d3ac712d89896aacf12863a256b5125b184f99c3d9a22e833c5eaa95b87d885256cd5a8b124476a657f170fb12285936ab58a5455a122fcfb8888d13ab78788d08d99aacfb13246afe2ec709b558b7266ab8793f2d4fb13344d9a4ccfb489334daae224748e9eb0f1eafb8592d2d47a8f5a1c3c669eafb8baa66219b0f08faae06296b586bb45b8b716f0f788b75f82456ec72a5571d16a0af90a3aa9789f612595a42a987c2c5b9da5a8b1264915f9f62d43d51a25a46bd5524ad6f0f16a469222bccd49d32bf9992b3ec12146a055e3d56f0f0cd2bd322bd22bfa18b581c5e9a7b0b509913a81848a766afc2d49d45ade2e1430b19a4d89ac050eb51ea274ed84aac4599a5f96a2d48bafd3a50956b78185082354ecd8bafc44481bb53612b116288726c7aa128323a919aaac4e889a069d55852cab89a1f1d50add8e0ab89cb485a229b21e858b78bb344ad3f87a16028ade630f8bbd445d6e2dd421424193344cdeb77884ac7891196cfe6644437c4d8e8ba449b55c755289)))
(br 125
(k 9 14 0x29466aa420e1619a2a4cd4baac2ad9b0b598b93d43154a31572b34f87aaac49529939277aa7e070f1722324c616b3669032ce4e2acb37a893a9428942cd1279692744cf562a4466a3613d66ace4f0108b9da4e4ed2723293b349893b8cbd5670f538878a98d8a343e7609d3cace4ea5262246979390328c4b92d5494d4550506d2052f2d6284d606672468b4694e9eb90b328e4e51e361db294653511b5469e2345b25e4f47819032ce1ef54fc5c25d1b7a86d2357228c235225cc8e4e1cc274e64fa5c9c898a34cd80a1e8b127408f52e53ea38b8972ac4bc8c7a99a212894390921246a7d2f2f11a27e6a6689743deb171460814d6031743831aec35c5c1f4b920284a44d6244b95dc8d3f2781afc3985fa44835883f90695264a15985d9622fe77092328da1ef54f91f4fc88a6a9126a2e9114ec24f50958c84c4b21766a9111a27e8d418329c522a906fa3a1e9588b3556315012ed1313f2ee864b66a2ed8a2ae2620246e2a84a7e4e911521525da667e1274eacc4667ea93d8a926a7f2a22c68354a324e66b1f119aa888aa519a384a907199c87f80cfd56cd9192321ca32c4a90a131a9c2cc7d9c92d48a03131564b5521c446aac3d86f17d56a948846aac558ab8aa32a99c83da9cab2be938ab8cace1e10e53946285672780b34102a39389d81881aacb30e2b112d4f92db49139f8399072d98aa68e53458953254b4418df310a9152b1a38b0cb502b387bd62ec7)
(br 91
(k 9 16 0x4948b12350a0a25d7e7d17eed09d13f32a455609fa6cca912757e445154689b2a480a2d6a123297884893aab0449e555488894eafcf127e14b2f45ad68a0f12ac91c865e2761f41083878137232da75e212948a7c9d5f854a45572517eed06d47d3647d0f5292f13d39c3d52b5b1b3421e6e43492a1b4d4fd239789189d82d043e8b93690b27f2f2592f2870b39c961e51d8b8bbd4176b52ae5e8f845ca61e11f1714255cbc4493a275170f5991f08b82cbc2448b94c3e2a0bbaf9257885064a7513a638783b9127f55cbc80c5e7f131422b6b911278b353e25d234d891c05191da9f2aaaea7a46521a6c3d4a1e45fabe1b47d828529e4a10da414fa972fe9b2513652826d76a53cad45fbb6c6137050aa348f2488ea36d344f97f1718e23e97284bf136224c6794f891a5cbf414da7d06d5fbb6a24445f8bf97c94509194b97f1709f5fbb426cea80843a949b25d76b59f843e174d414495215092325c7b27e0a7d14a414dab517eed13927e3227e0a919015f923133a1d3447d6e1f174ec9c52823e5f4f94d80a7427d3b194b95d2e41f53eb109f4ba760a244809229d5582468b9b53e22e6d4bae41f41467e6d48ac44fa022828ca248b9b67e12280a6caac9e469d5f84fd36282ed5292e4ecac1f646448894b8890872265e7752aec45e8215f3ea6c9d91c056b09)
(k 9 16 0x18a55a9452882a4b0b27a1b69f173d88d434b555ae4121629be462a62e1bd19496162a49d21a90a6556f509791905a383b8cf6328e91d3d9a24aa68a8c96ef2f29e4858b237a83da46588529e5767d25e4899a4353d91a664e11f9e9da3b66a9706d4baa49195682b144b89729891a6a5345a34559234551acd0cd599620f29ec3c92a7b055cc9c31556828a5336330904e97c40962a5336322060a12193c8c918549633d93c144e99b19a382064e91cf52508d5c9672119a2c54b1987bd62e9f22a2856621e9120a979daf51e254b34264b182c253e2851509f28f050de4ec3dea08950a7d0f66aa4848274f70f7a8a166ace2e0bb3d89945ced4fa441273e936995d88358c241328322ea14f8878834e9ed661e29f26576cd9189d2cc43486d34de76bd41372386848cddda12f4dc8d3b0914f8b83dd3c469354887f5091f4197c3b5098fa6e461231b4262a21c87a0c7f21e9527566cd55b1c8a8b94b8b1116a1488cd2841b52eb9808991729b5d8454d65d9ea485111db1566cdc66c7c264ed1dab94b91327092b350944846ae52e11acd26b098acbd3e10d848469224ccbd9b155582a29fa7d2e8d22a87a02cd0b910a3698e6a8c86d80c2427d2ef52b6519334050e1120d636ae52f5b4fc9e2e24451ae44cb3427499848a366a249713a143256684ec24b94ba0433484a5c43a4e9b5a93a2749121c9b589b6161330b10d55a6a85a442ac9d63a6c468c65589b0db354fae42ee6a8589b2ac9aa7d722ad3a27c9b58bd42349b4f88d5585d9bcab2c676a9e9f9ba2e28c2263253d6346a7c53c3fd8ca22faac8f8544a31f55a6d8ecd081265463b5360c6ed4244d8ed338c6430975c89d6689945d09489aca0a127685f18d32bb4fc9e46bf))))))
(br 99
(br 125
(br 127
(br 93
(k 8 12 0x237332329aa5b1311b10f199ca0c8fa3626e6609b9ca1d0654d3589843aa44dc4c2557a2147d31a8cbf31099ab4c6418a62d6c523e6351a5c28c83438835e88311b43a8d13c1843a8ed608daf632a72a420d8a2324f63696a0d528727ea60a384c9c809094b662426b71f096c7ea651c645153d5566620d010bd8ca9ea656ca79ac6cc68925a9594d5064e0a99698d061115ea6c4b17a544cd4c95a20d526399c1c2a2955260e29a9ea649aaf6022f52d24e1f4ad2f5374d07920c98a034d518bd8dcd6122c54d09b27ce240a7a224713c481a690946e6abd8c82565a5267a9925aa910280af44aac60b23)
(br 81
(k 8 12 0x1350cd95c45190a718e5b1715a0c63dc0493c263e49c2551a3184aa458b2d8b8631024f90e12aad29e7631a24569ee334d23244519969114246291a7792d10f1954a2454911465013bd5a7ba38549131b1131199896d9415a7b8cce44c8ad46a254f3f13e4391a17c54a249a46446c6eaa2245e90e9b10eef0b25692a4257a8d037ab50e21cb8c5deaa9b591144c5e89544a3496aa42f51a4fcad4393f199d8a7202bf202ad319012c42452a46aa4548914a88b2228cced4e4d602ad3dcc44a94e8984a95ca2c7c20e722c4f156a9e32255495552b153398284ba4e66d245555aa7848bf09f9aab41a67a1549521481212699aaf60323)
(k 9 15 0x96a330748c48a1e80ccc3eaf443e328ba369989127d019194348c9190f8ca84c64643c66b0127d7aa725a918ef46439cc47b48d07378754b94e4c5394b48c9cd331de8cc8d7e27d42b112d3c94229d132f495468cd45c99c4466c6c80c4e6a26a730b1234e643a541e27d318bd1446339a9c5e90f138c92346c91c6418c879fc45dead12d0fb1b0c244c258a4252d4fcef2327aa0e7f07d2763296a85624fc889194c61e9d087a3287a1a0e334f72d11b7aa7d520ef1fd626d17a890c6468bd8cc1c3c94346cda2f4536326d3e884c8c2a65b0739a7c8b8446872d54911424439232d629114266a445de0fa34c5c6321ebd286878ca5d5a0c66d13219b195ea2421f318b9134465a9183ea7c1b4fa2f59a638cd0c2f4a9336325683e99b192b49ca62f53689117acd44c6c7a8631633f8c899348224a24cc6c84c8c2889f9455319669eca88a4a7f2da190504898ec72d5483c4c65eab55545c5365b3f8cc1d4e8312e83919406460c69910291839c1d23489074fc36c8d3e5352380b154e12d88a328dd5493a468dc04418672334346e622234320e0e14e8098c42a0d1229cf1406469f5e882c8c889194164613982c6c98a571113e4389f5ec65073f23641453c667263262262879cc4d5220c27d0699cfc29d01319091e319a688350c88cce7e7b039c9e123c4a18ca2297153223334a91b4b50905ed0e5b1127f1941c1c3c6320da2ca9c958493580c8c9c89921e6291c4d5a9b)))
(br 85
(br 102
(k 9 15 0x92c3c43c614ac6448c541c4a987829d4c26e6621d6326e8e4ac29ec725af92b496767b9f88d2545753a1ec39abe5f4a9c4a184d91b3318cf7afa6a9102fcfe8e95a1e4ac9fd1d36a9988106539766a9126a8d27ea98a89d2324da540eb3fa384ecce1ea959c444891a13248d0d7e28c398eb4344d2a1bc8cc3c8ccfc3fab48c9ea1cd5aa70ad4c922bf3d838bc4a1c3c39a9c9aab52e2fc9aab4525529aa862a274ad13937a1e9515b3513950935569fc4e50f439393faa567171175485991953935569367f27a95a2e5faf9192a423495aa5354652a405424d97c4d95a7fa794f0838cc4c2448d538a95081c6132b0ce5d907194a87b1c475095a39e5365f15a26e9226c9128489ab66a2cc328ea9b549fe7e142569fc5692a539cc464ad28a0c31876d8cbe4c43cd347128a6c1cc41aa42ba6ca76b1424a828aa506a38f848a9d0122a4550910b014d901a8917a1d2446af49c9765692548cd57f23)
(k 9 13 0x51d152363be332322aed13a8a88ad4e364b42f50a54c6dde574aea744eaa5ee2f44ba7451d335e93aa99fc448c846a84ad8a92d4d42a4bb9fc4512254a918a77ab5662cc8aa0b4716698cd413b474051259c447b877bdce64d4ef3c52db1c8d3611a9b2b4455420f12a4bb96a569e2349d4d97c4b6464b6224b496c45de0fe77ab66a8948c4c23491ac85da56c5b5892d445ec64c5a3825d8a95234989662565a4de2a2273f12e4ee2b379aab48189fa6d2a9d26227ec5438a39cd36bd88846afc106bd2563228a96d8c7162c7c4d65a4e89aafd1a1514067f3556a44245352551a40d3a4d49fa555a14739a257a9b91c2406295a4a9ee074d4c63e47e0a4a52d13156a5640e1e6f2c68192d5351250d034b91b18a1bd532d598a1c3c54cb6634713e2b6c6234ad818b34c6361415695278a249715ab396cd62e29b1923681859aa65b1711a2cd5212eb18cc3ddaf5))
(br 139
(k 9 14 0x16317e56d34872749695a2b50e14ebf2b69a1ed3a6f14e5fa045492a5686f53bb45691225aa926aad12d98c651e232b126aad4583e95a1f4ad37c8c25aa943a25460ff2d07f96ab5671309127d4e232ed0854fcd562232ed0f739cd55a27c9713e7b096bb4fe25b4725aed8c87b06396a5e6ab11da87883a628f3787ba3cf623d0f4389d262f71cc4fd0276a1d3ea90489e26d9486d2329513f44cdea996878c6476d0c968dea99887b27d1346c368f6f740e6aad4189f12e3dab41536b958ad4b92b24e2569ead3d9bc44818ec72d4ba0427c8358896a5d3f5488c91b3156bb5464b48d94f96cac314a996c3c3a92795854a3e1e56ac411953a061e63047aa4106812fa768e11ea913a8c952a7878571fd5a7b07f5091b14f3acb5522a4571426292d4c5534711ba3a6a769fd5a2a454d1e1e8759bd45388f29d1310f190b19ee46899fd5a40410e40ce4ce3a8f521c7b12a539ea6f48aa43d8539ecdead2028c82c97d1a2b48091a8ccfcf62b50131afd4624a9ec04494518fe50cf602634d424a96c3ca7a273937aa4478f114e7128e3ca5a7f4a8404f3270f238c653a1fc49e1ea7549ec8c840ce5013f8b19fca3c3c93c054251d3518c809e2509fd5a2b50f4e456a1e9721ea154a1d66cd)
(br 145
(k 9 15 0x4146353c6d0709512b3f829014b480c6e2aa315a459763bc8d274ad518bb115315199f93977a8cfb130c54acad404a6a032751862a4ea35d90311556a2c4691525d8a13abf2b64ea315abb488518bd568a6a54992b5674f17abf39c2441946405665d88346893accbb2369a28cb32b4a93a9472b49a884a9e4ebb4c828e8e8340493a32bb5eb345697e1c4f12443c5dead15a5ec043f84cd2d5e93aa92b63e12780af57e236bd2371117b0177cc536244a712a49c6d4c93ab310648ac44193628c9b958c54d49b80af4a689b4b453a034d5e8910979fa6d2a49ca74066aad8489b202525019f9debf2220ff3f232ef4daa413b8cbbd062f602a724e3f97e1e288a548894d4ee32a709ba6c067e14d289e3194550177ab43f94e4064e1d4ad2fc4055b4d1e28a9454f5258889580d7e7e4e430a2a78ab50177acd9a7b1494057e4157645483cb453a031b15a5d9e483a4e29307969278d8a97bcc53625d151621857a29abd56a0c8f91a1858a93a8c5157abb0bf8a84693abf5192d5da446294e5f8a2932c55e883569cc469765686d0da895ea6e129f)
(k 8 12 0x4545097e46506b113f336324e48cbb5317a8999ee8887bc45de8fa0d36a926226c9aa2e2a0a319455da44c1edee44a0c1ee8f41cc42a5071588ab407baa507113b67e113113b63e2f419d398aaa51e22a4563e9fc448ca2aed56a8c778952a4a11de83a394d4b4cd3b672465153b444e7e77c455a1531119aed87acca1a0618a5fc14ed51876d0d031199aa8e2b5da2145ea3446d7a54a0e23314d8832627326c87a5698a2b4340c2b456a6d0620f433991551a073b0712348a976c5438ad2f4e6206bd4dd4c418c55191923c5db149b8190328e764649f94e5db142ee7e9ba9c16120a12ec81a3683a3c645894226ed7070e641a0643c9fa1f1925307a9bb44fd07408a92ec5663e7b41ea62368316346d062a6067ba3c15ea9f)))))
(br 129
(br 132
(k 9 14 0x39af58a2b4bd5bcac3b90659aec0f2753d96e18cbb5ea6c13595a8d065b8ff47d5a23e95aaab703dd3522ad4da345d837d7c9f41c5e9771f419662ecad0a22ed02bd4d89f0612c66aad15ab38b8bb12e9b048e8a9aaf656837fc6423d625b88f12b4897ac551899254c511f4ad2ebd5d89708aa451a4eadc5d92591af5362c4990de4bd369d59c14448e6184fa27d2b58844a7c9b92e4dd1225c895693580c5c4bbfc235068da022f43de429ba3420c735eb1657235189924c56a1d664bc80c8c91bfc9f4d84ed054fa443fc4dc8dda668318e32f3fd233ea6443922277071264fc8cfab1041bfd323fd1943ab576bf13645c8c95a504ed44c7c4163e9b25e3b5358bafe9a088a6a4696ead48cde2a40456cac1fc3092acd9b84897c3c9ce3e831122aa831c51a2744188338a64aaa359a15b352928d48afc808bf4be5612a79a784052a798fa6e4613a4ab341fcc518a3fab69e2757f1719a136794e913099a0a467956cbd66ab)
(br 102
(k 9 14 0x224b711e1fe9b9df23419254552350aa44051212380a2542bf1193c4465018b9febf449191178dafe2a27cff16e7fc7c202789ed7a5095aef2568dafe46a313e5b8b77881b64a4c9da9f5f8b716f292f45e8a7a7d5a2828d5b9f44f9523c55a29e1b64a9f5fa64ed91a6c247335689f0a6a3d6ead8781fd3e9526c48cff3d9335bab4a1a6a24292c8d36997889f127919fe06d92a6d3e991233fd32ad5faec8793615a2334558cbf371333b525a28edb1c7c4963e76a6c3fa4a8089938936494ed13790a650611a3fcdcbebf91917046afd2245d431b8aaac2ad2a21d4243c0c295286522ee769325e872dc43d2f50891c3c3ccbd2aab9292913ab71772f0bbbbd0f13b2753cf68d9772328e53e462a4b7878a8a8489a749597aacde2a49d2fc4e8a987aadda0f69d254254b721d5af12fc4ec80c6d0ea10baa790a2027f4e9194aaae2eb3)
(k 9 15 0x1e3073bca10f25893a8dafc8297e2fe4648d3a48e36a30f212b5d1b44f95a798788f82893080a8cdf2311b62a7d7ebb20a4940fb252dd44569e5e20fa76add2e06d4cacc870ed83a7d7e15aef2025f9df410f25dd3c27cad2ec1569f639089f82827d1b4f8682aa363ccf45fc36029915a5d91a5fbb6469b0a111a3ec148c8998289955c6e2a0a13e9764dadd17838ab13214f37c149dc3e1a4bc43e5e9945d5a8759c4c5d91962820e8319232f15683ebc5194d82857f0d07d536828bc651212f5fa568faec5e95a2b4f62dc24cfaa3958b721ced4d85b9372b20aa6c7c1f50d4cafd76792428c9369d4b81529551cac3e8c54150d4c8a976876cac3e932bb8fa0c95a36434c5464234c590d25460c53ea7c314fb49232711624ca0d76bf23286890cad46ef282415413c94f5d8bb0f25dcac9597705151aa8f25dc35321772176a6e46ff1fe55856c3d0616f0f4793622e8343c4349f41c1476aae3e142549770f2acf12822b4ab8bc651245c959bc569767d21e5fbb45592f282ff242ed45d5a792752e17f0d26ced45c142935f8932dd1778ca60e1bcbf0df4149424f4737c14504de1570f92cbc48490a4ab787bb41fc8f41855d041bcf21e652f116e4394f3d8792749555c655a13b3d1daa1a7b2106f3c93aa6c641eeb72587c5d66f5)))
(br 127
(br 93
(k 9 14 0xf12669720a2a45496ead15a51b15e313054a544c916ad78862ccc13321568b127d2b234bc1c17aad8c86f264ed548ad2465ea8c82a1e996284888b1d434af52ead5b8950b778a0b3315b0929a5360a7885498a7b91a663e162568ad54d044a8ad316622dc5bbc5133324644a662621319132a91233c56e485093b632ad83a0c102bd8490776829b019989584c8d07828a354c3b48b96ccc2b56e22d095ec8d2e0bda7c8d134cc48d0221d5a8b23e8382dc7521958adc749f916a8c064626241e5b6d89a65e29b09199a46898991ec4cb143d89b918992a2a983c14224f648c895ec650623e8941c449ec6f1075e883aa533130a92b507a6836aa60a0db5119b354c837cbc9aa326728c90c1d7b2378845bc462c142f5362058b2d0f610931cbc569eeb62129698c1b4719687184a64811ee3e5441b53240c9c711514cc3424e695e83e90b514cc860f234ba9c0cd53c8c8d9c41f4719182f9554648c6f1c44b4da3e98d4f2723a84a368693324236c6e62838a0a631d42436c050d0fa4285f51c86469b4c886a6488a24485332314d5392e4880f3214b98d3243c9c29d1243c655a12e4990719222848999689348e32715887d113091493e912a324640a9c405462433141e364b43dd3c8999817e3b3521217e3b4914d4f4fb2191a642674d4ed2212333438418c73310642501a4a43234cab58abf)
(k 8 11 0x2724188d44a9c4d94f051de53854a1cbd4191917c4d98a7791b6b1361d4bd2658a3d52146d557f3120228456a344694343539434643148ea729ba2d2459e3a26e424e4ad8ca9c62c057e2a5392b47697b191431d405df2312b4ede20b645c8741c6421d062dbc51229c8903ece4be53cec4989945def2b1262ddee1e31915a8d53a2e460ad4cc1ca08ad2f5162f49ca354f190835396e5494b2a52d16d41cce0f0515a272635396e116bd0b699988a9448968bd95a022f4993d55b4b2662f6422f4a72665a8383bc44855a5e8ad2f51641490af44051d5ebc490a728d53850dbca93dc96a3af11522355b214cc8d3713))
(k 9 16 0x45e62bf48c45cb74485ba25e247e46088cfd0e22d6ef111f5bc8d371323e538af5f93623e87122988a987bd488a6d122826f44437c5c9b2628b8ad1524dcfe22c5061878ad3147f47d0f2a5064d93f889394c498a7f2d10f418badc43936141adc7d3f4195a48cd626135449dc9a98aa711246afc5497e538a726abf8484495b3589a4487a6e8fa265385ed45355fb344953a6684ccad1f8e92548453c7e2216e9ac7e264852b17f3525628b36129b91aac80876a65019390d40536242bf2845ec059a4049891221f392a522435014da2b1d2628aabc929324350f21a456034f508809e34f3b55a1cd1b4d44543446cfe39d8c9d538ed1254ec042a5da53911284a915250933218684ea9c216369980c7537235589b3341e61e5097e8710e6682849943afe032f0615095223b014daac3b63a15215699909431d8684953b3103ca4cab4cc76022a4ad106a10817683dccd5a3b63b070f646d270f14112b252d89baf879504eb0166c8d662cd193c48693245c3c8c9077882648b4399b3b87a4c20e320b356a2de24ec8b87adc2f5252643ea2dee22d66132a90a778af4869ee458a192add3723246284b32b454aba898e8ad26c25a912b6224c448a630f22249523231325497a1850f4115256bc63a897b90f25f1515a87acc90894a5b0f12d87c55232386aae26ef))))
(br 119
(br 89
(br 102
(br 133
(k 9 15 0x19d168124c6f11b8e93f46d1225280ccc80c6e0e1bd5a8720627256a3a1ce03334bc8c2a56e28c7321cde21cc20c3219285ba2d1b14a4e92aaf16e43a8dda0831531d99cc451c852e2b445abca524c3b50622d5a8ea1d431922e3088e9c48ba4b014848ea4292a053a0f301126615688dc749988121e4a8bc0424c874594f21cdead50afc9889321e421334551943a8c49abe8e48443a86722728a8878ca8449c855a46d21243450794d8a52069344c9602b508b1352a34751c650e46426e4b014b8a3045c8745995024fd43392b62afb15e22e7e8d8a31466f1295ba2ca2a6a21c8da4eaa21e42b510efb419454844cc4ad14f230ca55a11331485458084396e15a8715ab7aecfc4e6371709d51856a1c4eadd164bcce3af115e0a11e43d8def14e9fc408f6af8b88bcec3b525a39ec6f15e933387f14a791374e5294c6ea4c490ad490bb67e670952b2a13096a232a176abc5664a285db1b438548f28724c494f29d5b83b4af43cdd3f0af9ca7f570af5ad0c3ca4a274de76add2f0f)
(k 9 15 0x45c2b65a90a5ca396e5392e2dd173f0835396e106a72dd164752f3316a8e95a19c794fc9c5689f90852adc3c56ead15a979985aa7e4f0722e4b84da8c3aa2e7e136b70935393b26d6e8b0b745a964da5e6612f33276a710d5ead49ec5e4f0112745e86338735b899cb450a7499a82793d835a74970de4f878a74f67f16e3c96349d3a5ba581e27b8b9fc0cea13d926a70798ba7c2dade770f22e45ca79196a117378f6a12d416ead94bc60e096c1ca0a24f6a70a79da4c294ad479523c8794eade1f132529d93d918a54962e28421d335089327d6a2854f2f13e2d4a153c8c2b41753f510ba3793340ce5431786933106a716a20d42ed0f194a769f08ea84399bd4e1cd3f2306f21d5a4fc5e0e126bf276f117e0ce930ce875acbc136bd3792649449ad53e0b55050a44af54f2305f9ec4aa7e4613abf086a1408919cc51a1c3c547273791d4942256b3d52c5e031b0de2fc7894287a1e764f856afd0f0795293af15b89f2d4bf04ec86770f7684e9424993e24c185268b56afc56a024551b4f85fa6c8b46d0eb5978ed24e5fa4c26e8e27b4f83880af529939bc46e4e46e4a2fca1768839e56a9f1361ed3b26e660f69d24c9b928a528278ab41649b9dc0516b791c0c9d851cea1428756c644c45694a294f25acf50f019784e54e93c4c538975683ac9c939ee7249c819ec4e8bd9f93f37a8e8f190ad18d431504490b3d5384ba6d6349e2b01918a34b5150a129e4e4385b525939fd023ace41b64e8a92d78ab492a2a4953d8d844c94408f33d93c04478fe25a7f40896c9c8dcc4de1daa394a67098d1ce68f46d0e11f472629e89d4b632a70f14ea5a7f3dc3e2efb))
(br 92
(k 9 16 0x13e4850742e3a42c9b22c952147980c8c0ed22e7e8dd3d238e8754a60622e8522e1fcde769d476a6e1a808ed4b493a068da7d0115e2be163b51722f2d8da471d83a8427a8b80a2623a76a2e1608776a2f1d12d4393f0d0a0a167b018d90d0874a5233abb606ab236498ed11e43c0d0712646d2d43a0e40d4b4dc34ea04d9e64f0d1113c83aa4e0f1b088c34f3034f891c344ed172ae3624cab918ab0ab81a365d3ccf602b525a768969fc53a144993e7913e43526b50817687f27649ad491a161aa11562de169722e29b219193b8183c96a87116b722e5ba5e1653a785b97199a2f1d1264552d475424a52d4a92eed3283ca4c8b296459565ba5c2950e498794fc6c918b59dc0e7a073a6c8c1e42d69a8b91d2c27e471b11d25296bb54221a76a4d6b3b83c3c8d8a7a861e0f276c0c8b92e14e738d8671e6069f09dd845492f4f96c3e2216a53cf29f222a389f91813e87d85021029f88d3d318bcb4b189f28cab07143ad4972869e0cf474d939033a7ea3d850e4bc3ccaed8a8bd29a5ea6e02fb)
(k 9 15 0x88c0d7afb103558f17dce423217b199fc2d46832064590b378a341903558225e2c57dab4568851e57a5b8ab4ec8b76c3c096538b7309db3b0a139aac8b8781e56e972fc78a325fa2c0f2b74b8975e95a4c911111a1b1454add170f1523f92e465461e28caa4ad21ec52fd173f8587915a42aac9d91124e1ef1056a2d0155b14315324948ba84fe2b456c4516bf8dc7420283c8c997888725e91c9df61464049f8dcc4a39019791b4f89327e47275a84065efb202406622666f8ec8c8ec2d2e27d47044a8e8f0b41c4c91b5e883c8d114ec0481a1a07b33a2afba3846d6abd2743ecb55ecbc4e88689daa9bd7b238084286d3cad53f271464ba0e2664e49c93c35078d8971173f1e283c6e171d5f899c7480a8c4e95a8b056c6498a753f8e89d27f1d51878a741e5e2ad45c2c7889d2b517131e255c0d6e9b21645c873c90146c1e50e53c3d0355856c441e55b017d90f29e83d341e6429488992a7445c90a52873cab5e22768ec2cab0439571d85851616ad28b1d2468ec0666f1045e171d78a8c224ce1e4ab4e91d4a42c5e276cec4f5113488ebc6b655c8c4dd4378a224466214d555e254c755d2428cbb6770b45c3c4e899ab5162530f7681b4ab222f1568ab809335761e8b21eed9dc0d6ea520e21e7897e594d48796a5f9252d5e2932024c96a9f9d93d2b4a59e4a115a4d57af110eb513243afe2e1db0f1e24ee1e9316a78c5e2623a652b42b62ef104b984998793547446d0f8ea65e220c98c050f5aaf45686324d3a26aa2a3a76a1d42474ed145475da9d2f5024d55b12669242ed4c499a368aa1e51de31d4cafe16af)))
(br 95
(br 129
(k 9 14 0x13f2312e4a60e445292370d91a4c8390e05ac060e939789116a76c1d3e2445ac04488bd809bc4896a9f91a6c4d8b713645cbc90929a2c2d2e2429aab4bd099a2cb5808ad27cb72ae433d08188bb44b92751936558972dd170d918949f49dad4445295692995bb4979299192913e5755b111230d9da2c869115a92b4352976a6e0e13e51929499f43e8ab21c45adcf2126b53aab49f92f48d61b1bb428d3e27c933a845cbd0b438978779183cab6168b3b5574f8aae43b507948b5a7c939d9210486577709183ced1622a914dca56e2b44ed5ab720e8a9fc4093e203335ba6c8aa4e5e2649b05bc064a4d451916b78ca2424ca39b849ab50e26d6f158582b4de8b24a404de9b10193a8c46e4e24b017ba4c28cce838ed236a393901137257ba7c3994615a4ed156311240428c855a4eced1624501122206032550536b791b344f656868519f45696e8b051d36564188b56ad6320ad45a4e95c445b9361f43395a43ae5162047916a569a442cf27da6c84a089b5a8691f52b45c652e1464d99c45adc15a8b5ba5c22d6f3b0a326e4e22d6f4d0d24f4fa66a644ad46242ad458569f450b368249c4d916b70b745a5d6b1903ca5e16091a8c2d46544674d82653e568ea97266b745c3646ff)
(br 125
(k 9 14 0x48c918de3dc5c48e2a93049cbc9f0ea4fc8e3213e80c8e2a1275ec8c2c88727d6a25d6228c3392f2b0738da7d7b192531527e116a78d9237bc445184cd0eb52c4bd4b81b5627b0c6a37bc2e629b0a37b89387891d3443c8bbde9b314d60212651cc4514857bc8c87a5a978890b0ce4b86d3f9db23063b189721e165347f516468b0738792d2b636ab03dca61e93856ca636930fa569da49d26558911e4a49f53e1f44fbb502a38aae49787b9cc638b89fc5443cce161eca745c80bde464bc24e8d87f9f9ee2a1ecbd8cc8c0f697999ef0b4d89fa4f4d11b4fd4e939bc98a4e3d963081b193b2731c5c9983bcfc9fa062b0b5192312e7bc2c5de4a76c3c3a899a373556c6443d013cc5526cd11722f2d51a662c64ec044e9262f42f44ea069af151c664e24c5e8bd80c8c13e5ea8c6e13243a343990a49946bd0da9daacc636ff)
(br 133
(k 9 16 0x11516e8316f2345a44235da53ced0b7a7c8d16b9076a34993d925263173b506af13f4b94b10712eb75acfc83c6c242b53b498c96c6f74189fa5d1b1315a89cc74aa95f31cc5da3b49d2726d2731d1025eb364af79190703790f69234b9838cd0a243da410c48a02989459a8d19ab95ba2c1ed153386383abc59cc615c4697287298ff2e65e3b4f63b486bfe0e10f5d20248a34474a62e5172911a4497240af56e970ed2de621ecb766814499204a29dab1418b748c940c63dac4b7989e31db490d48476cc51a15c9c99a6f0ea48add72f799a6c8a92e16b214560e16f7fc1c9d8757fadc870b72359a5c91d2e50e2b445d5490a3a797fa5c464f617a8c9ed2e9b9152435515b1983abe664547f1155c99a4555f370ad5ca3a2d4fe454f157c1e3620445497a7dc44ecab264f245d743f8a1c551650d2e8729a2163a1e62a21cbd4bae42b96e2150e0da3d9e49d3f89d4bb344dc879887b8a92eaf878a12144ca5cf10912d6624293178a6caa9e25152e2c4b52666244529474459da4856b553c60eaf0c242885838bd4bae42464a2663a2b51d4969a143259187518c5cca662cd7ba4c22f1b2aaf742828cc5239c92e22f1b58c5ba473f8a89ac5c2de9f3312e98bdde225c4292e1bde2f717ab712e265ee2743eaf56f314d9333c47745c78bdc76917789223b4614695d0faf14c8911ee993dcc42ac993ba6e4762f155788511d9c8ed4e4852fc8c1f44dccd6e8b9ec1574f9b87d4cced5b840abd638bc5445d02475335ea5d720ed9f8768df3f3bd1c27f1537cdc3b6be33a7e9715e4d481b1c5c7884da2c44a766610290a3a466667511b292f67eb7669314dca5a367712308d1e44e99b5590a3b4d10191af666b7086a3abd26e6399a5dfea3)
(k 8 11 0x49cf726e58d3766853a14cd8e8bd2664e49c4da6466af60249d1d23a26d325ec05ef2324e475278a86697b0198880c9c4c53d93d6c98bdd3e19b4f262af49cf71711d3a88d8b878c75214c933265172253a5e85ea9c4cc9d1791bfc1cdee2f6022e48090178c767e3dc4e97a3c488926858ec066226e53c75174362a22c4354f1b43c5387392bdc1cd7a8685050b1d17b117ba6c08553a2e7e29e361173f22e22c8553c6e020bd53a147694e7f22e1e4451d7bae646ab))))
(br 129
(k 9 13 0x7d3b43689e43c91a1e79274e6b50734183c8e72949439c85daab09b788f12d66e13e236029b12146ab6461215aa3e1e23cad5590b4cc928b18c85d90d9494955928ad908998bb3d534ad8cd2d068b1429d90f25c91a8cfa121a0a3488a529092146a1b0f15d46a1a5053b56aad162528aaac45a1a14a8b94c3ddab91e25a848676a0bb61e5189d09d92bc456a56a589fc453b41ad5362b4768a5a6cea419210fb1156ad4978a59492956bc4a089da96530f4582d68e7bc4448c9492bb44581e683254a52176a94459db1555c4c1e49d24b0b3b61e919e21eead5a94606156c64909215688942d2380ad44e94a274a5949211221853d9da272956bc5164052150424679a0c6456a0248682226859232928323458a548e4af1123808f115991c04e2404f2b54db345a9552d64626d3d2b45693d95ad622052a6c52ab516f10694588352ad426cfa2e453682ad458ad13a554a6cacf29b5ac8e4219c4d9e43e94a66a2c498a0c8c9ca569d27256a573f4d8cd1f4a5246536569b222335e2ad45ad632ff)
(br 133
(k 9 15 0x2532319ab50913355af108ebc519438cd2e6522e57a9702a507332d48892130ab6322d5e2af17a9296a2b444e668b11256ad5e2f72529d97a1b43ca249ba5d0e4543e96b310fac50949869a8aab55e4742f63a97079a7c548abb5721215aab59b0f08accd139c91126689c855a495154854d2627b92e752f5062d48999a8315a41a7e971da5a8ad24c83a68a2a0c56ca62aaf08d3e86d5aa522d57a1d4839298a87166a0c5299a98a35164c51d1b48121c8691d36ca4bd4bcce3222a66a34a6ad42f5259ca7e970ea2e539948814057a28acd1212c5315a8ff585012033146d344c51b2945ccc989253aa5225cb55ebde462748123a6d0538e902970456534b8988e95b3f9189fa0ca5c4eba14b4d11958c748087548b340d63a9d20e8a88ec66fead19a8a9012b69a8d99a2c36898a5caf9c9238095ab578a6c1e2ad488ad48c9da0d4a48d7211a5694a48c8c52c642455af18991d06556a2e76ae52e15a7b15a9722456a4448543129486ba8345a6215273246a1a2e3aa512156a3a4762e2731d76ae61e29492a628ec3c8e89fa2c225171d89bc417a9b92c8dee127010f6529649122e768ed2d4912a6622d432aa62a22cb53b54a8357aac243394d83a97a9b2250623aa1050c767e28a8ea855f159b8cd1228e8cd5acfc4d91a23aa13e8668751669a9b5ac842249b92bdc62942449062f4b929840898ad4b34d19b290b534902bd4dcce463349d2d452a621f56240c541d459589022057b330ff44cfa2a63aa18c8308df1d14f4593a5eb143de3a6693a274b219a4eccd160b34d266989d4bd5aa6de2a3)
(k 9 14 0x53a2d733f0788a78aa2c975288b5cc040ad4592f212a54a25c24238d3e1a8b5cc3c4467629ce6152832b47314129ce71d15215b1729ce73b528a708b9dc5d7224a53c745ec4536f708a99a833fe325090d41d6a475077890d464a119a8aad491a3a475fef19f84855a1f54224c39ccd071929622a632f506b53c55e4e494d2ccd2969c9214699b2324648c56c46965059ab510656892a44ad8885e95b454964620c5ec8cb5a466f8ebc5ee3c452e629f898bc666832428fc8cad9155aa470d117448a95a9114a41bd371d78878a7495cb51d136bd91bdd4615ab9244a5876a84899fa8caf25a253254e8b53b55e17321112912522b6ad8ebc5170f122274a92bc9113a9b09145ab4f61cca30e69b096c750d9c90da5876cb5524b42c9531d78a451225656a2c4495a20cad909cc485170f0ad88d2c22e3a90bc492a3aa952bdd5713)))))
(br 95
(br 125
(br 94
(k 9 15 0xa742d1112f0712383c6c4be37010b348d259f892c2e560fab128e919c453891c650538a153e4bc28e6b0b27e9aa072380c9c288b34096292891a2c49e46a3236939275992581a1c48d2f9391a629cc3e8f7458a742a6d3e5144bce7351461ce6aa756925156599272f42e1e48c62840c0c3de07234da17251039788725e81a256a40c9712e818e6f79190b2cc599cc42d2e8793cd60309080c250f0719a9131b398752b50f13a4d613014b87129c4d6470113e5389ec8e031b25649d0980a5d3620309043ab62333053d566213701919193c60f1b2329692d46509a6a630f4588093f2714e26a6980c8c3a95a4f9310a8c8cc66926b0980a5d46ff101539560ce7bcac9ac05362170f28699a073f2367fa1e43e2f310ff4fd4e8b909405ee4d60723038a7e8627d3685c1d161368590193c8c4da2e202852064e7b51884bfc91c9c4d62e27e464cdfe49a34216024a5355155b0b1fe1b44ce1691a349aa16029b4bae4144f11c6321c49b1372d88919444206134926a88ae485c96564c49d29c4652624a9785acc4e839cc498c451aab8788fa2e87cc429cf791a2e246f740ebe1ef111ef234d8933fd1748e4f3d09728caaa76161534fd0397a241e8ca814dc9602cd)
(br 89
(k 9 15 0x1daaa89db692d3b49da4c1c5264620499085aeedab109f5a9c497858d461725217013690110137c2c9590380a4d3b27176525354c98a5a84993eb50974fac485936993689398a9f2ac8295680a6d3a10f3526a0691e64f3543c055b0910f62a1621c81247039393d15b291032d8b83cab66a0b12849f9fc651b09fa397685a0642e6b271024c91950c3c4b61e24e8dd1d3f1727e4bd0b8789f13136a64a113e9d9389d03992e8196a630f27e2f5b2f883a369389f8ba0440d1b28f274f836c9d769912d9393e5dac69242cf13b45d9b45d8eab109f8b96228317135029d2724f88187a864af5127859018b880a47274d89aa24222bb3891180a6d0e1130149880c9c404fe0ff0137c5c9ca4b0b2022470193a1e931013b903338771fe1e2168b1fe2eab4e83d9572b22e8c92585c3c48c3fc5e4e1032585c05421562850f3521622f5d93c055acd)
(br 129
(k 8 13 0x10191a7c3153e27e46bb20a406469304f9c50191a6c41e7626c92901a6a244d4815d83eaed3e2b54d49a5ca6c1e5e1c4469625ad342aa932ad223dd0749d3e80a740ab39cd602ad91c2427c9326a2b4c627d47174b8292369c45f4fca60e46426a8b37907498b11627d27a9a9c43dd8a4e9425f4fd6c9a8db251324e84ba8cab4889f2ed634991bd428e02569762b480a8e2e2229aab49b2ed0e10184cbd150ad0db017bc8d263dc4d62f1555b344b9353dd5626aa4cbd0e3b5231db4915b358b8768ad88a1c455297691a56a4e0e12e3b536870f79192e4560e9340846bdc206aa4168a9aa9327045a362f15135127a49f4e25251a97145888f50e246936ed94846ca62b074f88b935569014da1c4551a0d7179a9275d8814d4ed1db234da7cdab9)
(k 9 14 0x669727519b0112e3da443e9da4d4a726aa4aad1a41c6d4d55a2171541c4d55a6d9d88d2b44d50b8ad246da78ab1ee9c9d4558f7398a4a6aab9190b51a444662244436ae4a79aab4246f716391c551a85c059a1e33f2ac76a461b66aad0a78c836c95db0f7a92d15b46c6c29e320c731a1c3dfe8b0c50c649526495467d20a919ce1224c31aec8d98a93d24535456284ed164f017f8bb0938d86d3b431926919da715dc1c76c9c91bdd361261cd770725a9724676bdc3b5ee24d2e8d17646cbb1b4ed839233b5ee9b28e7f9db275c87aa367b9cc8791b4690f8c88a9b4ed22a25d15a48a78391536a357229c4698b1b14f0f28662bddea8b06f628a4a34c57f8c529240a5c3b5ee5f7a972a38b9090978cbfc5cc5c3d5158f91f48dfebb117246a74584265e63173235d9473f1462629b978f58b88745dff1b1760b52154e7312d8daee462447906397c251b4990918a234bef5244b951c9c1ce120be234e617d47177a911213234dbde6a9f))))
(br 129
(k 9 15 0x2530b066cd62e9f1252b59a2e49d2b5ea45e12b716e4a6169b13e499114ec92c2d36136b727d0d16f016694144495a4b0b101a69019ac5e1226c8fd344fc4448c35fe89084cac7aa2c272ed31a6d6e09ac06127aa2e2e22286a4a930a348c249284895a9393bd445c5f41ae495892a04ae4a52b4fd275ba6e1649d1f4ac4da3e2e5370919bd36570d44427cad9aa165b8a0abe632aabd4d89320c3ea9e95a2c958b531a6e9b217fa5c15af52e6528883d51b2949c469364992988ced3e4344da43111ea5ca5616b555044ed6a76d7d3627ef52ab3b45ca56f0724a3360242c202cda08bd92c6e6e27a76ae480aab0923636a1290bd60e17a76ae4cd1324d57b099584ec0441a6e29a7d3b656ff24e5b95a76881215454957ab9048c2c40ceeaa274bd29a5e9ae0226aed18a92a6abd95c242061606291a4cc86b69f2fbd54642cb702fa4c9fa886d5bcec92a2257cb709fa896f3b80b341454d15a234c54f9075bceeaa27cb719a9926abd9588d2dc2de772515a39cd6030915a15b21628ad9aa16f5091aa9454d65626a5bcf5372d68596f2b90bfd162569294d4d6027327a22c8d7688d5eae4a0a42f5101459419a88d5eb355627aaa85e97c832e68227d2b5ac85112724865648511223074fbb43691f4f8812445b8b54fc1eaa1da5ed153595c243356e3353e3b49d16ecd40866adcb11dab936833cac5a8b136a7d7b2504c96b3d938998bd5acf4408db256685ecd44e8895e91b4d84c053723)
(k 9 14 0x1173fc235fe8b91726a8bb153f311367f8ff49d353153e3d49ea6a3d503278b8ff5ec8c26a9f26b179884d4e7093d4a4a6acd15a289ea5cc84909214d98a23a9b1362148d2b4e666c266a9f0858088d5c84ad0142a6c496a210b019a9ce1226c80a344d9014251a5166af646ab23a929312573350c831353b6624c53f8ea8c56923133317f91d2870f20c49ab55e2748d2569c8998ec8c3e93a2663af14d88d2b5071b42b526975cc851617292d2d3716a58d353f2ac48a9a9fa8c5c8c633476a5d064945cbb499498b951a042863a225391845c96297a68cd1471d9f894bd495cec4dd3b49c760e8b869232564748e9725364b550be1fe5bc9e92f19991d13584cac8ea6a95c96469b23a3a893c3529475252ab212428ebc69a1375ad151d257091365c99b25918a2abca2ae44cc760e931e226eff26c56ae52e3fc56856a5e570911d84a4ab991a8d7b0b)))
(k 0 0 0x0)))))))
(br 118
(br 105
(br 91
(br 129
(br 122
(k 9 15 0x9f419964eccb478cb15b3b13e5693292c2d7f3727e928bf9093b42cb7a7f4195892a535f4fe26f712b41929274538286177f418f70d9f89ba0ca707b20a7d4eb2d3e276bb0c19a86d84a630b1771313e4c6824149ab054d4c6172b13a244d152b2d1e13acb0c18686d479314ec2d7f271158593722b25125526f6bfaf33b9593b5388aaa485a7c8aab57e12343524a74944ee4b2b5987f122569ec56a2c22cb33fcae262629d252a514a4e9d49892152a7caf8d14ca45972f2561ed2b2932f8693744c3798f2b8a93716623ca752aac60942a0a742cd524eb1e4a44c55cdc95cbc9b98e4ad134797e1bd4e1427b1a5673b055dde6e1669d63d06430f08395821e5055b5b39d4d161074b1075b3d88f15a48a9ca097d5612550932d109d45afc534a50da7b9380da752664b694c44f9a25493236d34e627ca912ba089f1d69a6d2fa3c29aa539852964a69b4a9478569434d86a0e171f)
(k 9 15 0x8d42cb18698e24b0f9b90b8fa0c165358583464a82c2e3e0ca289323aa0b0b95a3c43576a70479b41b4eb0d4a542195620f698d553acb156285964197625f0d4549b88d9da83210774ec941432f236b3298791512f8acdc9d85d95b4997c3415b1fa09624ac45ab468952bb97d14fa4bc4453b4be1b2520a2b2b0a366e5a49fd461b352221ee4e8f927444435a256967694c65f4526a3d90f46856ace5f2948c4c2fd828289f26f2b8a847d374f9762c4a195c54fa22a89a3e4d6568f25e44c4793f3747d1247cee4d497acd1595a84ea20cbb0284c195a3cea2fca9c7d060ee9ec7c85cdc454c147cac95afd3e735a81ee8649e6e1e4b58fd34468ab26e8f11ec71564cd14aa1056b31122244aa45d2f3aacc868bf0799bc5d2f131a58ab9bc7ce71556c244ae164ac45976a70329cd322450e94acc4393234652cb978b332c2ce1665cde2e0ca914ac5390b41ab4196419e69a8b85994a7c9ea566d0735389147b463e45c32d1f2f25e55cac539960998599753479571f12b2428915642d0659ab4e632d2b42d1f378482c5a24a4b187cdc43cf71ef0995a3c48a1e43e7a2ad5a0e7374a4da43d4321f3768a9c4a456d0c2c64b2b9792b4a61e1fd6521e4acad979cc8791e15c693fa244bd0f398929fccab19bace761769d8d185cdc2b492b4616414569a30b8f853505264e64c4b70b95a3c5da9c4ad1e117415129d4f847a6e5947c23e1694a45a2cb93890ab487a3ed126290a5623e4e1a3478f895acd492a4d197d1425f458494108387d964251d2f8a8a2cbe2337059cbe563dc48acd5a2344895b1f0f70f1972f68ca626a5))
(br 133
(br 134
(k 8 13 0x47c95cfc95a3e831521dcca1699a8aca86aa6d3aa0a8f1a2cb182598b35593f8b84ba3ccb12b4fd4f7baccea23ccb1829fafc51542b343c742a57653d3f8e84bc7450aec4fe8a8aab4fa4bd3f047aa4b3a78972aaa99fbdc8ba0a688ef2748c4c3464e2c44e4fad18aa3e2b48ba0a8a9dcd1898489dcd165abc1825092c8d9789fc752f2a29c8ab0a948d353f8ccadee2a456a449a92ba6a84c13464ef516a27456a4438905589229f9385a9c468cdc54a0c889a290d6d12245212b448a429d598ad2a41f55ad10773e93e46ac62ad7)
(br 104
(k 8 12 0x1251ae7515e304a54fc9c599194748ea328352c3c4c8f55084fa0c45b5d5a292a10b16ba4c9f264fa0da3aa0c891f498c5d4b15115588b31af155692547443c5542224b31ea57c5532106aec3c8bce4438af41c9c32cd72cd0e2bd06444fe45c554a650ea57898c9c8fa9292c3c4ae1f157a9316b8d70de1bc6d1cca33b24a35ed207727aaa644e5224551643d2747ce67552888a944451552cc48a91598b5cf5b08ad2645691d49d32651828e9ae750a92b55e08b3aab5af15182142c14c64e2a4a12662af515249499152aecee1e1d55327698c462a06d21a0c5b2567393a966e8f23a44d2226e8fa570f7a85493248acc9aa4289455ae196913d4d74683d8e6b31671305f989660f28f8ab5d5a0feb332c3a95b1f054c951e4aca7c948ecdd670f08ba588f242895488d9c898a22898ab5d4aab)
(k 9 17 0x8493b52cdc9fc4cbf115528ad295564c53ad70ad2d4a98289ce3ea54797e23e8f89844d12ab226ad0713d91344a744495647a95af2122a1315694b1f093d666a455310a556c262f37418ad15b311621d54214256c5e6f156b8f52fc07a3cc94a53d50593b2c24b17938892627929642d74e8f52d42969214c7336893a948ab5e42017cc2a160bd42862ad71094749bc9eb260a466a750d7142f536a64489093d5822454a2466b0547a7c4be26284a58f8ad4ac7a94b0f11d3d543159b9212562c52b45e6f156b8285ea52c7c11daaa8b3f3a85f0eb3f56c4c7aafc52b5d3a47c1d67e8ac4c44488c552144b5d564844855e6bd34aacfc485aeb52270512ba69199fbd489937578a17a9614d5216bc544652b4889ba2489c644ccae2216436b5c7d051a0a332590a951ea9028a73a0cadea4746d0cb35488d72443f93548aac8b91d45509a4a4204ad19b7c25159b9fc35d099ba7c84913a2cbe6a735092f4dc9b922899ea2ab0f6baad52224992828c942750989446147956f50484ca9945b5c558ab2a8ab23b4514b89a3a8ccd4ca2328f2adea91568a4cbcae952a487f2d2589430f8b95d43c87a2ca49158b9fccb3715248887944a9246a645487d743686f44aa6228f121448893f88724243e22895482faa522ab5290f2bb1324b1711323a89c652b7ba1e90822cb232ac5314862e22c8f22552a523a98a4a87bd445892a85fa4ac8ed249c953258786544c8b952a590b5d3ab3)))
(br 123
(k 9 13 0x6d53883959970d15a9593b21b2b4794e6590d29f170559d4549ee9f330ea0eb550eb1986cad662cc63966cb43c742ce5653d2b4ee2e4849f276a925e8bacc3994b32e4e23e8f9db4622156b30d12a5063454f3b87a94a5a4e32c5387524566245974b978ada9ccb49c9cc7e7623cb31829da0ccb958b343459b1c52890a261a17f210a590c7d5247c47d5253c35a263cec224a53051e21a63ced064bd672b87bd45593b478ad25e1a23f0d0c186d0c3a97e8691f2b4f8a1a56730e69991721b2fa5891106659ce5675023ea6659ccab95a95663044ecbe24566ad63c243d9414485691f21528a523c45cfa52ab52e12239a8490a5216475a08598e80cb113fd2d229d14f9a850cd5297a9454a494c341fe973548ab498a4251d1795a5207f55cfe96a55991f1424695a21e7b10faea3439d054b2921e2cd5b0d6892d4851110f59aac9da6aa0a228f046cfe760ea46bd456a466a234509d4f58ec355313)
(k 9 16 0x4fd3a8aacc94956d116a8a9670904ecfc4893b2f598399768acdc22c9156844cfd1aab68bf50d1a229c4652258acd4a31c48acc478b35588329cb39db463a2444ed421ccab4893ab3272448ab5989da3c8ea862ad16b852d7458c541f62a45556d189883094a9da22527b2c566a518e244c1868a595c9c2a4893061a15291162a55988d282a50a72cd4b29435a31313a244b186824556a51629d598449669912b47956a568b5e0a15a750ab908a11ae712261ab521a63b041cceab304466e7308955c854e4792b4f89ba42959cd66a58483997e6ba2c5daa44c8995db44458458f73f5492559a746096682a5f0d0288f68356966c71a254c54d12d16b85493a4cd24a48a5a9c9566ab2824fd52242ab598bb26e5292d46aada22932f86c4c5284194f539c8a55da2a14e891129d2b49113ac18691f2251511f1be2a20d4b2111f12136d851e0ae6d1ec8fa361b3f5488b23e0ea468daa986cfc509331507d50b0439915459561166d26e8347a95a24b52154c908a49d63aab15b0d1212a6261126f53a75660ad8a98230441ab43daa63e8f0915693ab363cec4bd5a6894212f548a98aa3c4788f4cb4484a84da2a447d524fa84574a931e772115b469424c956d113e689566393b4144841d4c9f11ea91534788f55b454a106d125e3493e8f60831e76a9a2c830d7a99ac7f59cadeb0f))))
(br 85
(br 107
(br 133
(k 8 12 0xa514a8903a8f637a961e8b13987a44379254f82a682226726f24a7787a748695248d150919188f8aab5a20d198a2a8f1023c8eeaf2570f4aaec1ed164f92115315152a54787112155e3e8792147a2c898e256d131c51ea94481dd6245e62909ec98a42894a82649a389554ad3c8894990c3c1cce24c4c29f59ad414b174084569eb523d1f24224298a262eaf4a89522ab14f8529fa8525c2656a52d3c0c6a1428fd4ea7d66cb)
(k 9 14 0x22e68c7c3457622c950e2b35acfc4a9766884e89d65cfd66fd095116b590923868256463d94b44ad62e59c241ed4a548670d67b4893923a3dbd53a2a448b4458a548e9631515a4aa1a2b495689ec4a952a55d858c3438962952cc4a90d45d120e24352b58a564621567090448e23c8f73b12a1dcf72390bd56a2870913968895a0a1248429d05ea89067488916889d0c295a08991029d8e81ce12950631ad228558acc8e91a58c543a9621537ace4854e93b56c9da474956891aa71f4a9ed8f0f24248d8e11f3dcec8e891acc6c8e9232312e474f246d22bb5691d234bb5484a90a7b09d2a48559a471b455621673b22b170b1162a9a2c8d6a236102a58bb2c8e95a8aa3e0d18ed0c4491f3dcee1e2748ea15158db1c23b15509411ed2a23b15568a9a443da84952568152aedfa2ecb308da2f314ad2a2ed0ab123e8d858c565625d155dab44a845d4b98a340e68d17128916635311b4aede50d1b47ca3c4e97414482662e73215662348b9c51111a42ac62ab584bbc869de5981ee433b43438c4c2ce6643444bbe77112463be262c61b4b09f3d8446a643e82ef4483dc3c9f599848c9312cc5993f2384a222ce1a8513b1132390a2686855112a588aa56a13687cec84a1a4ce2287a242c55387acc11291475522a41ee4a9109b3dc761e84c8d8ef7))
(br 119
(k 9 14 0x254854fbf49d885255224fc0c2a4c1908cb888c14945a9771108f5a8f729d825dc8606102c111b4654ebb7e881a4440d4ebb98a941771b7e8952d4a587abc4443a90e23d4af724288a624854a8d21eb15a84a68ea0c3c3b8ae1dcf61dd1aad24a7e929818552535987a1c242ad4690f242ada0a947b92e519354956225d1a91608912953b07b4894b475dc4c63854b1e46197234b89b152276c79c8751aca787a456608759a8421d0ab1102a50a752aec5889a9855ac718e2766209d4db1e4615a65196754ba2ad17e8ad0aaab67b91a6c43936b325652b2def1d0ad2ee2627cbb2b63631c4b98e9b958bb4acb516a8d27cb188843d6a8925c46d0f43b044dd1b5d8609969795a968245453996a58e8bb0bb98c6c2d53e2873756a3b1f0af9b87396c3c608c732c65942c139860b1d361969752caea650c2d4a590a5b0f22a2249b2bca55a87326d831f0bb98c4c26e2a5287723c3ba849b60cae8e04dab58e7b1432458e0e72b14314e9b0f2b56a890915688715d6ab32423a88f29cb23dd964dc2ca9d76a51224789b23e8e26ccb14a48a3dee2941c63e8da154e2349b2458e43d0ec19d8b129454c8d4489921c9f598ad1972b8a8891654ab50ea12e7b26aa4a355a29ca12b53e43c2d475216869f4384688d56cd52229c1fd1aad52b062f09)
(br 123
(k 9 12 0xa70a0a261f13141242f54261e4facc3d83dc3d2a44d524f81d6268f2569f023cc34189c3d669b044e42a94790f1fc89a3d6653a942455a1129153856d4f87a44244959cd2b0912b87bd5660a68921eb310fa787ecee3e7b4db1c6391f0a195c248710f133b8872270310e9f4788f93987bd487d0448ac4207237aa7c488814e87745c8ba7cc74294b1d538750ea48d2b7aa7c2161e7a827b3f50a163a26a42c7442c3e268721e92875848ad15350a14959d63a23e26915991f4ac4ac8fb1e770d09f23e5613ea14963f0308d2158e9081ed8f3b869094ee570f0ee23e0619c4754142c3ca08858ea3d67134db047a88152860bd44b88d60a6c1bc33a051ea59588188f59a1c60c2460bd44092aa53a82351740b0426d82c708f2c413d0aa143acc59a963a08f45e3ac12548589fc2d2b8e8a9c74bec2d1eb31823f91d8fb1d22cb)
(k 9 14 0x17cc17a9369f0a222c891e582ad07a9093d4af5360a4412295122d11124aa7d96af14e658b13f93e51ca732c608be305969f7a94724b5315a3ac242b453a443aa4a9ba985f22a60a6ebef58fb1c2354a568572c48d48853a3ead6389288543acc142851d50ecb16a50d4e4dd66658b332e17094f892a624c53e1194acc6722748aa863acb57c5c47885245664d84dad44db042156ab384826e4638ad40eb374ad1e21536c121649495a39253b8b52550eb37a84553e163154aad55e45c9ba870334421682b314a206c110ab329682564915891b130b3455a31d10d448b14a90d4291727b0d608a54357709115051919c446aa623e828990923295764ec9f2729dc3426ea6a093f0313952b45822361748591a7c4a90b4113a42c7566f55391503aa2ad1305371d091246959cd5a2242c4e72312225a959cd62b34ac245683da6c17cf73b07b4e95b41535122b44ab462a13a42a9c4e53a42a6d822449512b4110a275025fd231d15399a8e7b59bd58f0f))))
(br 79
(br 133
(k 9 16 0x212951eafb0f59f868942f58aa3c9b91e2848aa3dea20c49d428f52ad47a92721d06424a395924c6717e6ef51494aca6cdd4a4753948c9c8747b0443868a1e6e4ac5acde1253c0d192a734f478b53999c8da1deab304c5ea8f4388f528488a5a683a9cc87123279ba3c4854a7abed82212752125341f771959d4997a9cc2d68a869193448ed666e8759bdc9b9065288492b0ad3463a84cdd4a83608b508aa84854394b1d0464ad1047739ad66f095989d4244093aa512221c95c9ca152b042863a26a8184882a049d93ac5971728a47892a7448c65cfc2850ac193c34304a11525911550983353a816c9a8114260a3d0d42cdc11e8526ab59bc250e3dc408ee4b8759bd3c15ac1479024353b2712e43d4725c368ce2052f37a78d1142812764e7d25e2864e0a6a13066e03ac66c2a91353aa85023dd372621c6e23450d3aa0b274e97c3064e1b43ab066e143374086894260cdc5098240c9e1a4ea1deabf22e142838f8b57d91b4dc26f315ac5d6651d3725c508a5688a534468a85023461a12a829dc893d43e8f2d14ec9c14a4acc69e9b895272a540a1a2552547492a0b274ec5d96af1372b4a53f94b295225648aa72814344bd5982937495318b9331b4289924a7e93750636909d5174e9354542062ea51394c62e5051990a74428858d840a154a22efd4853ab322e214a5409158691722e2960b274eac59605f42ac4455161d52e49d094550aa123a4be8a7aaa4978a6215622c4794dd5b0d10a21e2a215155685091b1554a3c91a623464a7e90d3d5254164e908534bd669d5f87b2cc45d66263178acdc8ca4e1e4a590a749086d9892b4de2a4854a8f23e5b632266622a6424c62f1b04192ab18a83b9c422b394aac4f6242610ee7159c356ad7)
(br 139
(k 8 13 0x16b1b5396615c9d65c0c9288f8da2fb1d2a15ac78a8ad2cd6a40d150a7609cc818b3306429d22a4696a3445aa4ca72fa4b1b52bec5381b5f6a724a81a1acb588cb1059290542a9d8222a5a926fb5782d636a73bc4a542252a12b456a9d82fb04f60a50ac6062364eb048dac5f6cb52c9c2959659a1a17e8b1671b8792b7bc7411aad15ab522a5aafd16454bf2ccc1959152144694ac1408b510a5aafcb3182598c10919adc5df4b1672b8681d515a1a2c569155fcad8e20c8a8399e4a55a8b529582a709ec0d6ab322a528ad4f56625656cd41cd6b3d60bbe3625495a7aa54342b9271b14b0365c242849d13a52abc8da1ab16588a9671b1230e2b38dc356ad7)
(br 145
(k 8 12 0x8b1829b212cb0b1658a94db1c4c50d93839c7c9394932e3f0d196c71165d997378489bd6cbb23e9b08b10d3acb7aafc31d0d4da3a14ebb2cd1b12ac708716a75a189b075a1aee930d8483dafcb311f538a75f9669d1664a93d538bf2ccc1182bba4c34495764f45dd3d4e2ec4f69ea759c6deb0f1ae275ea1037a8851d612b329c94a6d821037a9ae9d5a8429cc29a3ad6ce617c733dbd44de12d70ea284b594a6d7e2b415a75153254dc743a92b0935d8ef7060c6dfa2d46096aa58188d9294d8b165c0c9a8fa1d68a10ac148c364e21c93c3443a1ab310d4dafe3a038953455ac35aeef)
(br 151
(k 9 13 0x2ec344c7a1c7486a6e5992131c2cd6b0da1859a6463c1657090c73d96643456982c74d8c1182a72b653ace36304b30c14db1e56f51ae8a88acae3a14abb0a1345771d35e362b4a12c4c1182914742cd6ad78688108793c344089398c5d8d75a9d61b4b11e4566e4dd332b0ea438b54cc6e12ef14e21af55986396a7b6b860b1c599830d4d8ef23a84acc8487b2ccb586b5c638b3304599d61a9ba5863c3c2ccb56bc3435d6a2d5672926656f7079908ad94865a36ef4388711e9916a294b5478a52d4af2931d360c177c6c295de5faec52886a1582182ef8da6c5887d252a55d97ecb9388b304cb13282a6c599369596af716222aa1102a55d88515aa522a569d58222c7350c4da4d6aef09b56b1c568ad1368d8a89942873176875a863cae0abf8489b14e4dab445a369593646c9b53ad49594e21c53c1536c109b4adeeb312531ca74dafc5fb2deb0312521c8189939a36a718223d6af7088c0d2110f1b7785ac445ac65eea52be62465055143be3230468a961f2926a77c6e4e242b5242c123ebf0c18fc141297b9b56a1b57e57c64908991b57e236873dc42a9d6626d2760c3deafb)
(br 169
(k 9 14 0x474af35c57c54579831f052aee3a0eebb579af1b0659765ad351512948b064e35c6b9d6370d1822c4c16581d4ef435d8c1182cb8f82549b2854abb0738a94ab50733ab065649cd70c19a9d4589765a93559a6637091ea848bf2d44357e5a9edae0d75a8a5c357e7b938d70b37a8b36bc345a982599330995bdc13acb31e3e14e2b58f1f11546dde465eea5063c566e2663eaf98857a6ec73dc1ed8e18e6d1ecc1828c78d8c78ac7deafb25247dee53c897789498f1f4d88acdc2b58e4158214e3b9cc2ba6d6b1f848c14542a62a65b1c90bdc20cea5488d9cc9b5a84d9b57e49505073419d5831f7a847c7c52bbc5298e15aef20aa760c6c3b97ebb0f64494a14a50ca492c15829b14a1eca558925294f526d823d57ecb93c0c18e8945494892a14ac9b60ac14d87b0a782b05222d4bb24a94a6c4d9a223e570552842accc1454a58e8c722447976a510a29c5a9dd76b30bb3a90a4ad4a41536c18483692a8f204c70c77da564554d2cce69395e6308326d5a1e449d06a56089b115509828f5d8c104daa58e7b5f8f7599d45391e4556a11f151ed7e4952b4b5669924a17f5b2ee4e282b531c4db063e136c11a260c9460cb45994e63ce6362ecb30bb478ee31d06c195c15eb0f)
(k 8 13 0x182528d78acac0399eceac18f8508eb151425da943ab0657092968491d35c608c62d4b34cc2656f707a94a599cd763d93a1eb153041eaa92b53642449d5af55f9ed8e177091254d91f9f8a92d4bb30421cf631ace42f58dc3c296320449a33752bbcc78a8a58f8639ec5acc48d8f63458f152521df298a8c782b0429e0a5d8254a763c650558982910306531577868ca61ea5938939ee2a58f19012c879faa4c163c6c142d11a31f5f81d6e268aa4ad3058f1511b9f8b3455a20d15c51221c9f9d4f6a92b4c163c3deafb12122a90bbc318c12d6531f5291114f0511210a5aca505608c72d4f69b0cba2a3616a8f32c60976a70691b5829b2b652a59389b30495bdc9bbbc22a7d1153aa6d5ac7848a130426ec190bdc3062a90c3c49e0a1044187b4d9840e6833ab055a4851554b1deb03))))))
(br 73
(br 139
(k 8 12 0xef1961a3254154ec110f53996c71157798e11550c2d7e0b1285eecb0cb7ba9c85afd831d0a760846e1ea70ad39bbd6a2c48ea1ea7638b12d460c745ac3c182b5454e626e8b3bc7798e1aad5fc242528dc3d4e25c831392b50f4590568a9d822c51d25ca7162ef65a948494e1631515b317d90f2b5de6387b2171d0b58ac3cad5fabc9894a8a849e468ac35de15a588f723454408b18693b0b5f8a916b3dac58ed7)
(br 133
(k 7 11 0x1768f869a27dabc3458212552b4468ac4b565bdc4de0626f031171d43841ad4a12b42d4ad6084795a5dcdd430d0bb5093ad17a8d157afc3f91586858c54a512b2122a4091ea91314551e24e952b52325e4ad1f159bb445344a857cbcfb1558858c554d56c357615a48c2f8f71558c3423c23e2b375088acdc8ac356213327215234eb457ed7)
(br 151
(k 8 12 0x12a304bf7ac84284b11eac15389597c43a2c9da9d7e2c4bb6bc343d49b112d7548af424328e2415153e92ad75891548c7a90ac153b1c176d15f829d4a938c17ac861efb21a43d0d11f2b5a852deaa734582214123096593148daeb110d48daea963bdc26cb57b83ee4e7ac3c4d95ab55387a8a29b21e0da6b26d22a76384152536c3cbb1773107d284b55d95b090c18789956bd57f0318e4357640c5d9230d45410e9d5887bcad6a206b55dcc5362067bad426cae232cb4baed4a0a525d76fd058b1c93afe470d8e80c7152963a48ac40b28f52a2ab51155aab42b4955285696a8f9383ea8486ab52ebb8488ac3426d3b86824ea2b2e469dc350958b1c52a2a2c4ad848b186aedaeef)
(k 9 13 0x2fc479625392b0a15d95af507ac34569770960c9d7f0321a11f094450d5a8a7212cb35ca9638a714f4d996538f54dd1f0d14e0ad90a4b4f47c0d822b4d721220cad81cc424e8ebd61a40cc784b057ef71215791b23c90a2a58c350353895a1ad75d83da2b0d40d7e0875f88522d4f0d1277a92114a4dca54f03608242f5448a72aa9b242d70f546a3e2aa90d78aac423a7aa154ec163c3c2c4af2ecbf2b64e2ec12ab186c9dae0af244d754b1c56afc08fa6c3d5e4ac3391e19c8fa6c3e12b5448bb13a2570940d8e212cb2ee36b120620cbb888bb84ad66246cd72228ca5646c8dc4458c64194411651f2187ad49386715a6595e6e43daebb52bbc2b4bb3d40ec9b5dc9d7e18e9b29cd723a7a937164ad84858b45aebf7b81eab58690d8da9c2b4b186b5c848f5818a19ae3f1ae7b494a786afc5f9431edae26c4db5d521829b46d4ec7878cb1625a85ac0d0f15a48c364e9b16aa5043c9e1a1fa689f40b2754daa58e2c4a124e50b2c5093a9b5fc741dc579380ef2765c3488a3a26e1aa963b5ddf23))))
(br 88
(br 133
(k 8 13 0x34596434fe4b844c7b4894a7f10f20489a128eab2659b8a7a7f1d86a1d66f71152ed2a49ca6a2a7720a4e54a455394a93f4c5153bc5d9626e9522a22e8752893a0cbb4a89cc5caaa4a52c9d3acb68abc23ab334425ca19ba050d21a8b89fc351765a750e25c4eaa44093ad10cb1ee7e4b88d8ac355ebf08aa548a88ca95024561acb3455e2a42631b4c931237154ab4425e3ec552a2552f0d5d84b93aa910210f254eb442be9798c874bc357e17e9722e7f097bdd159a8614562e870a134495438a12b68a7305f2fd2e11784cd45fd15421bc8ba1c7f5292a8104c4ca8ca1e5e53e2e10a9968c6c57d05428ad489052b2654ac34aba5e8d897bdd0f3da7566d7)
(br 139
(k 8 14 0x4348131d4e518bf15a9715a4aa9ce70911b53886a9d963eccb63a441399db2c2d9671b53a9414a4ea0d0f7dabc32d5e46ccb5393b20b1b10acb59b5c29cbf31c8795a73848c12cc4355a9724a8292aa7092a9df649d96c7488970cb0ce739b898a4a9ecec7349e36a75285397e41ced1b14a20e2acb578599470d1472b2628a94a5194e59c6c51a0a29e12cb6b98c599de3bd2e5f8bf22aad2547d99659a458e34487906bf122494fb2453acb5791b2749eb1c63c242755e2556651c35ae7b0ef2fc7b0f79db2cfb46c52857bee6229677394188da9c59b1c8694a578afa3b2d2211565cdc529fb1b43431d96f78e87da54c7042b0636a709529676b310d3da3a43612bf878c710f4fd151ee1b3b0ee5494e63c6c8491b1470d77b2dae87)
(k 9 15 0x9b2bc869f677afc77a5c20745435364bbdc879ee3dda20b57bd3426cb387c161a435ded712a568b348925578ef11143d32f76bb1c4357e1670f6384dafc425665fb1dee1964a8c759a442fe764ca6c4ba95de4fcd14344d9a26386b1fc86aed670f132515a2264a363bdc12e6312e5186bbdae1274dafc48b1c25e9b8690d8d8a763c3c28c9729d2252886a6ca510363a44a226c914cbbc5f853c258ef70973190d16663c3e1231dee344b318e2748559c3e0ad737c8c86882c6566688d11092135b5f9aec72126ba270d87812ac7434f6b30b386a6c346222869135e1acb7b90943484891474d786ccc86c4c9ca3a6bc6dde1df1b7d83dcc75994e9121a43612bb17e89c3e0634497a7eb31666886322c6b94e5fcfc4aace1a2fcd712ab363c3c9b89fc6451c549143d8efb09baed0f5fc0c8193f14e4db061a32cd763bdc5f90359852c4452c751940860a6cbf4e8bf32c7b2cc26e4ec1868a714a9b14acb27242acc5390f4db06361324eb2c4c93abf2cc849a24e5272a6329563bbe763450943426ebb5fc0c424492869e9a285212bf176d7868d763c3c8190f35da20f6d763bdc09b86c4ca5878cb4884e83ba158efd0a39392e5250b0d8e888b1c1f62a2d5530d6bbbe4687)))
(br 82
(br 139
(k 8 13 0x68c2c85a4448891858b0cec466770b408571ec2c92240c2da339102509a224440a86124dd1926ed185c744a93940a0a24e466728185b5c6b90f35d5e3bc879ae8b53ad42b5de1f64a596d125656bbd2e1a22429ec3d31424af651093edde20ad137d4c346728786322d5b2f4754ec111d9492f4750e11b8ea1dde277390e6438ae910690e6438df2f9dc3c68c754e23b090a98dc3c438ae4e47f3dbec1a29d2f91b2743453a19633ce5026f21e9e32c4099c3f95c4c9f6879bc2d5e10aa110a8113a495398dc1421e728a83f90f150df534087f242879ec24b0f4e5a26f4e91d45525115216d3318dc2daeb3)
(k 9 15 0x1a2af09b12956a5d8259894a5d76ef1de5a9032d5965147dca49c9f6819528f59bdc1770f3dd660d70f3dda2236bb77b5c165819a2c1094c0d4ebb06794a36478f63463ab3878fd1215d8810cb1d1ed670f6b93f40c5488381ad5ee424b30659088f46e8246ad48988da6e0649d1b849410f794a6e1ec1778b3344fb0c12ee42689290a254c6c40d24a1a367dc847db45670f1a243c888a97dcfc50e227dc8566f71824f57624288acdef03068c4d094889b35d6a2451d35d66ef97a1c568c12ec205825dc0c43b442ec265771b37ace1e17627481236871024e91b5d9ed670f6b8a709726ca768b046b86ba2681a1ed143acdee089ab52e1bc9da4e874d8ad2370f53b0421d3635d4eb510f35c6ba3a4f43acddf230d1152b50f54ad1e093cde4a8f6896acb28a9b921344b4a648998c574792124345196818aecc5a33743acdee24ecb2a421e6eb310e0ce879b89f857a9c9d96d1578b515312b1b90aec1fc876887f07b578df531124c90e21d53218d93911568d2521033cde2a0fe5334693690aea15a295c442727b5792b37d4d021fc908af17da27b04cc952146da26f4eacdaf0b))
(br 133
(k 8 14 0x8f5a88ea1e8716a8f59bdc5a83da54a9246d15d89d13a8dd3c8d94526a90c6d0e4b868bf45ac24484e74546c9d2792109d9890290a23451214d4d198c6cdf2f25692837a76921a2879bc3d66d724225468a3c68b5d761225db459626ead474929099bc3c39931494ee4bd31494f6d759abc4395e9a8da21d1635c26b095aa1d660da872ccaf6882a4b368bd459952872424dd6668abc5a9524c5a2d747854bd44766e87176af1215095226690a8a4150b4922284cdd66d7408989a2f50ca2cd5a87abc599021fab39893116725688b590b5d3abf)
(k 9 16 0x11346d0f21f151ae425deb30fb40d0f5f8d75a84fda30f40d763bcd722268a430f599a47b9ae40cbb2fc184bb949218dace1e2cdde244d71530f639ec1370f35d6a27e8ac3d7e2a58e8d17e2fdde194a943cf76388dbbd0f59c741de6b936a96388e9ae7a90331d1240cd115ec78ac3d7e20654afc425ded75a84561e7db442a4b55fc0d761346b8d740a84639ae31e1ed12541f68f8790f44c879df1b6bad566136579aeb510e77887ca484a3a87a3dee109b095a10b0568c4c4e8d70f3ddaeb321e344205662cda30f6b847c4d090b38d859c6e12d777aec6b88735d66548d7688ad24f0f7d9debf099c3d0314b6bbdd663dc5fc3d5255515254f7121255370323a6ba12ef56b1cf72f0ef1ded75a8d1053c3da2d75d868bd4ef068aa4bb87b5d660bb81bd47791d7ba6cd75f85994f09166d76389b1ee779ae31e1eb31662a5aeb509d09b54b1e1ebf25e345ae15259c6e1ebb438f716a345764fc97bdc3dce625a6f5dc3d66d73bc166d7408d70d16ba05ee77afc10f7bb5d662fc4dbbd1d54884d246ba548e9aeef56b1cf72323a6b877a448ea1c56abc3990a84821636d182b5d6621e8711b42566d70ef10e3da12b38784c637096babd6a23a870fb5689b8fe3dcec8abee1eaf085458f6d75f87da9c2cdef1d17e5389159c248d88aa4a7b5f94e2b50f7dabc5796653b5d8f17))))))))
(br 107
(br 133
(br 89
(br 135
(k 9 14 0xad34443925475a299106335094baf4132d141942b71762559a2ed62475323354a5b8a54257a23a7f2dc9102b3f95d45516a5085aca3a9968994978a6194a12959a46466a12975e84caed7e23a9915e2726f45a95a21dcaf25c25e926717619d422657e7b08525d7a0caaf25d9a0f6af5da4c4c94a264a56899a6fa9a043788ca3a929bd4a4c892a9642465414851766821506494833d8a0c14dea524292a65a22249906740a948ca7229682446aab55ec6c1d59a0750ea71a4afd6e4657a2dcbd7e841c84cd529251179c84f2be869da0c4948bc75624c9bda29d04f0875099d0a2424121c3aaa4216ba2869290ab51604f154e3493f53a2148ca436d06742a9490a9a485190c7374ae8220a4aa0461a4c257a4652514392a724953939c5c4dc8299cac4a8958d93a24b1b52c859a2843a8898daa48d91910226eb20e675a8c9452ce4ce911524dd416689107a819c9193d43a88aa48be2a683204de3bc94e69d105446569089ca96323d44deaaa49d444a7254a963a1224e959549742a4ea1bd3a7314a4ece64a2b49da962a8b68aac53e4a15f1514b1d1392bd51a7c962e4541d45093a65aa94152c75de2844992e4e915508a192915b094c8e9565096a143431564b9434f929de9224a8a9dc7f0ca970913992e1023a94d16ab1494989322e5e6f0734e8ab2d46f459ec4e92214aab45ade56b9)
(br 141
(k 8 13 0x15e77a944e94a9f15577833bbd4a2748526e734faf4578712bc45d627f07342b453e254a52ec2c52a5293ab92a2a08bb26a854c9152154ad137c144d4ef438fe1bc7f5c87f6893b4157623a8cbbd214145466f1752857b44918ef246578ad39cd66ebb4c89a9a28507a925aca15a245d9a73137689355c9fc1a3354962e82abd3ea1098a4286cbc98bbd7626288bbc659df215284a93a529fc52d2a224639b906af15e3f8a59fc832b90eef5e8991c490a62612622bc7fa793183ae49895e284e6cd4fad48b952668955c9a2344ce21b5926e214d10ad3466f351a321a189aa73058b9cd3e2449d214a910a5a93a1c4875e8915c9cc32a2ddeab)
(k 9 15 0x9397a2c9791390a742e69e5f9de13a5c8eb3123a8ccdd3e53d4928a55973351568ccdeae2e490a654997c242057a24a84a2b3750852c55215a91724c99232bd172688d12fd054994b151a25e94a2657e2744cc356b21a5abc2c61a41477a9516414a5578a52a29926e514b997c1434532bf7e891a644595e8117e52d6a8cc36424648ccc43797f2b0a2a929782a332f1425c9055892b1431d4c97b3713248d025c8930bf4994e6e2c4bd2665f4b84aec7784dd33095084aaf441a644bea284a1d6a13784a4c28b518690940a657e06f5acbc177372e54221d6aef20e030995333743856c342fa4a4655538a753749838a756e50d1904fa184f5b8cf3755afd16093a8b2c668b55ca0e127511322e5270965d3ca49214ea1a2f5732f17221ab532d3232c40b349d2e52648d2521258903195ebbc8690213b2f499494dc45aa30d43afd2e19c92a645693a19683528835ec642754a5ead456832a4a815e9254dc9ba4a814cafd5f330a54f83aa759a0ea9d043ccddea56592f3bc9f0309d4779968abd0bd3292ab909d668892c43be12815ec652e2745159b230126658ea4a8cda59626b19135b4c95a337145257378e92b92ae542222bd2429d2a2909215ec344ad3eb95a9314951912f230a64acf639dbd5924a5c84bcdd96ef55868abe5ea4c24c8b9a9a2990cd27d425888b2153242490a4b455ea04928b12644b90a9399a562c45e8d147533699bc34589263349727cea494652d5320d19bc65210d166a8b255ea7422cf615540a7495a6e8b28291a6e8533aad7ef7)))
(br 93
(br 119
(k 8 12 0x50c6495825686ab92c3c9ba5e4dd25878630a29316a992f66610f3aa4c5acce9a9716221417e8690a36955588da6c9908f5e93255a5d6b310818c8ab2d420e63198d8ff282ab13141a3655c664214d3ccac5366e20667192d211b41927699da671d041d0d028d94355c948dc861ea50c624d7228418d2e1f506b129421a75a7937a6a4e3246c31ac486a6e4dd1647add6a0a12c69a88cdc9993349ae61e11ba5a6e832971326e9306534488ab66e22caf87d0d5715)
(k 9 15 0x88a9497081529630524e2475187845c3e0a21e83a4c87a95fa58e124dc58ae62aa1222988ff18d62b51314551e425fe1eca5213232231587aac4c4974555a49515508ad08344dfe87a64ab5a82a6a5a9a838cbfc16f3b41a870f5284c8652367f9e54b0f246257234c91b3fd4aa12623fe46b5033bfe462132b2468a94b4387aad2b21057add425f88f2c56a23cbf43ca7a1e5f9d450a545cad5562fc509624c94355d44a78a14084cc85fe284955599c5a8b54c84192b2155c6e462fe0e1ff1911925642ab08d9fe8390ad54aa90b1132b52fe4e0a9ac49393858afc45ad6674d4b89ca0c5fa0b2717e2b4b516ab18ccce0e2d49314f3b972ab1555f96a29e778cac62a2b4a91fe5faac58d2710e55cccce2d5052ae36b107d4a8486c6a8afcb554a66470d152215621254cc8e1e2644991e46ca4c54fa49d1546d2ab18281fe9b2c6839195e9923a8288f8a832a6482a4d0ab15f87fc848cc1c49e6e133217f8998dc8c08114516932de6e8dc55424844c89b9942f9d55a11b9b97d2b310a12649590848d461e0ff41a6491256372310f45922508a1668792455a21e770f3114ac5556d11275794a2552315a485114aa961e1fe9b2a48d891c85fea51278394b05246242650a654cf68152c3d060ff83a648788cc85fea50a543c9086798bfd0641c7fc8ce29b21a434ff83a54418838389998a3d6a125a1c3c4788f0f2952fcc419dfe8781e5fe5f4ac8c0ee8dcc43bc8448e1f113c89540a955618457a12b1095848635293626e6357a049795e3ec348f07d25709918ad43cb590852944812c632ff1fe4261e1ec99a46674a91347aad2ebd))
(br 101
(k 8 11 0xa109f434ff059391529448dde9b22a414a191a7c8aaae36085295df192adeeb10ef5590d20a9f1050db234fc6cfe7b899aac82a7c82c3455852a1e66ef4bae49192e1ec8dc54435629b1127baac23e66974a88714a48d36225571b11210655c6442c854a4bbdddeb50a5559192d44cd56974561a2948920410339528b18ac15198b8a111aab23e3d66e45e3245486c9e0a834f8a51062d4e6ab099a9420d5715328559cc55c55133714a16aab399374ec8dd4ca38a59dd8d06106a599c65deaf)
(br 85
(k 9 16 0x52a2a5c8bd14a8aae66e8f1378b8888d198cdd122e468cde2abf17a262bd286bf44868c752152bfc2a441a7c8aa559a3bc8348c7f83acc5de13f431cd1689131a99217f8852a51e77a957a43517152989358aa7c2462a8ebbc8b9de45ca1bbe2a26f173bd4a8b5cc6c4e44ab349ca2c959cea619b2b19b2519a5ac868622c11f5b22e90a9b4345afc53612bd44867106a92661bc3a8dea941a2c245a25ab3453e4a5a5531dd0220c4d907251259ca2da2106671de42045c7e7699d743c9174d88af4103394583ba568b54ae54a266a91727312a779a2791174859a4cc48d0da2670a1a254a2148d286a12b57e2c3433bcac832d66c32b5ca2e2a242cd172a922a8ebbc2757ed10cda68cd292a59094953612828a5153a0b364abd91c3c0cd33afd522143fcce935e8494ef27e46bd1062f42197a8591afcf611191d15091064588510aa947afd121deb9077a063223c42bbe4a15242bbe2224b0f1528f90af54af71025a8d14e925668d12f44191b3ba7477a341dd7a669a29508da089d2448d8c8bd3445ebbe967b98820d3abf02d6b721a29374d612484ae913a5c241ce36ef98af51224499a428912a52cf220c7b26654e72445214951954a3d02283194c454c445b9532144af440a2e2849512a7790892a728168b354a26f111dc50a1a20d52bf11e2968d3d97e3bccab9102284959085ca048d05d2048da1a84958bb362aaf0af4a8ff26e95c3c3dc91c3e92579ec90abe242a509591c269224d13578ff99d5c87a260cb092942f8f33110ab11214654a8114a98c46668f5e89516a711de654ac2448d84916445413cab49292b48e928ea665310d3be96246ef115b1a472b879ec3de260f2bd434504794a8815296b2b99a3d7297)
(br 77
(k 9 15 0x22caf4147fc3c3d9325b8ef13e21ea590819e42a577c6d6acd107b1a663fc3feab310a9aac1c4f8677f86777a96360fe8395e8fc6c41cfe57c9e0a2247fc8c242a0a72578d9217f892b448c8cb214ea961e4cc7b8814c666ef2a72505793b3911e63a99217fc3c43cc29391f15f2743c2be4e8798ea70508120c7bc947bbbe8a49c33d161a4e863295ff234b92746c972829ca930f24293a1e3892a43dde10f77a243da5c49d2e254efa5cc6a6731ee1ff4d2961e4c555296374321e1174b43ce212e634a84ba373177ccc908ff999213fe1e0f69d4364e272a2a83072824d696318ff3beab3122290a9636831de1ed3a43c3b9fc3892a9f15233a62ef8d8713dd09485fe49d330efa2c6e1b235aaf4938978790f10af72a6af4983aaf53121b07456661eeff0ce9d2670d918f7043999268f1a24cd2324d7a9d08b9991929621c8dee0b590d3490c8e1eff3895305ea5ea68f2a64ba742c52e8a93391c364a1535eabc4b95e45d844861e2a5eeff13343d2722c2b8cf535ea743d915a59077b8579ecb713e5b90e4e2dcb39170799c3506bf)
(k 8 13 0x22a21b270ea77bde4620e8484bcad0d4ec9e0ab91061724ed04791112c5ef19163054baf427cef45d061f42950799a0d7a45c2066eef22a455deb9097222a59b92108352c6420e3325a9af61e41c4652e2832783af60aaf22a0bd41abe3220e9f2f4d117a49d1568abe0a2f477a245cc561eb713a5e83da7c4ae0e9d1075e8bd4fa15ee23c8b90950a045eae42b442ac6a30d17a9192b83a745ec3c4c4a16892341d7af73f8990612fa1a225159bab421e818aa8483a74988f783a2ab9458a1075509fe4e935415729f26e2757210593a74f758c347f93a26e65568654c48293732c25622744ec145893a655caf52e18c2e62a4dcb966c5c4355a45d728b08197a628392526b37434b945898a0e5506d98a0e63a9865465254162ebd22a4c832cc4cd5e9074eb455ebf))))))
(br 101
(k 9 14 0x11959a84b516a102995d9624fd672315e5894b49c2bd2ab15ac5c23ca5a750d5aadc4d519409354a966ab0932dd660af528af59a862e15e950a9a5e7eb355bf4978af49e2e163238685b95f589fd2f2bd67050b38d8b11673d1574b5a8ab2cc2ccca2cd0a8aac458ad63225cab1564bae44893a46d5610b1b49c5594958ccf1546ac45149755ad64622eb113e9715e2cc4c92749aee5e5b88acdc54d67198ba842bca32cc57946b18b8bb0e61cd3ab5889a9ccd6eb50a08b55798e898f88b897a9a8cc79580a2735ad04b322aa5c5e36ab84846d3e5b8af2dcb323a468b38d95f378ba845b8b74e8b75085b9445ba8e236768ba448da848b9665da054b1918e286af31e3e8b8b32953b26e2cca5a5c5e36ab7ebbc285625a8b55985ad0c9b84f5a92eb3041bbd0d5aced0e2cc59a8413a9759c6526425131fb2b08fa35194bc343f512c7266b310995953294b38dbbd56f709da86850a363a35621dea31434eb1d5614346d46ef5a89fac45b9195da850508b226bb98854e42bb5b83f90e41cfd62b5368a1132b521a227214356af710558895d8c2c49fa76334355b1c286322d4a19585aa333f89aecf646446a32a311998a83432dc137531ee425b8ab45d214a884a42a346ddeb54491928c022d2d6341c65debb3dc8c956273058b85dc65df1b089adc8d946ef5a844d6a8b3dca311b4188345aee332152855936953bc4f8b1779fc3fa6a7789f588955aa8c4e4cd4153e26a8cc144167214ea38da356217c7b24c85233391394692a42ac43891d46a32cd55b1c16a9b16a2132b50cd52a232b163aee46ff)
(br 93
(br 127
(k 9 16 0x4f50710f284b11fa77a64f621ebd4b84ac3d4b531428c9312c51d968ef1c50d4c50784850a5ca5908a1254b925c2f92a5ca961e930b96395225b1d09fa84f62acb14b92152c65de157214aa8c5a8ef1deb54b854afc58ad61a2dc588bd7ea5c94a961e284688db31172508e24d9fa4b5de97090972ab549dea58eccc549de16a838c82c52a778a75ead43444aa8cf6ab988959a2a12d42a5199fa0e0e1528caa6bd0fd2a5732b1522a4aba089b15341aa61e153b2a0e33210838c82ae83215abbd4b1b20a2dd4221c90942b72c56a284b54145a942b726a77a645b9de8caacf617ab11a25e8b14a8d1254f6ab03da64b14a8ab265de4bcb15ead6622d52d344969fc2acb16897b1917afd16a8c85aa64ab2f65aef4b8fd0fd46662bd232a916a46e32ef0ef5581f516b72a61e2dcef2a56a15345d9633215285aaa42c65a8caf43f60ad183c4c86884a84a5266565898e2c57a2422c65a2c612bd3445eb1c2c5a210a419a441a5e99106b116a715e886d4ca34ad45362128d83dad4a12ac84ac4ce256b512b3da843daacb19683d4ce84a85269505f9c5722fc48aad5a1c562c708ecccce9f84c9224aaae36d112e2369b5a89714e4dad65e42562bd9a858b1c55962d112e1c48324c20cce97a989b978215070958af6322a25115158ad49c821506b1b4a8210aab50c74a096a1574111d55a84b53385596a50cf63721083528b2bd441a94ce29cb3aa69fa0e37190758e8934743e92ab17acb55323)
(br 131
(k 8 12 0x2130f17efd0fd1c61e4bc4c5151b31d3231cfe18e9914959a1a25499639fea28c84c8bf1dd630d0bf588712fd32c793c8c4d854c3d6a2e48cc352e4346891986ac57e152b589886c3c9f93f1530d87a0ca4858cfd524a51b5e8b186ad421ab154afe764a484af4a2b44878878b95fac6a2426330d91a1c8692b31c8f2be0a0b9959fc2e52a8f5085ccad0d31e1e162d14342c572c75f91944c5fa262fd8f5d1298789789d2426d7e1c6330d0b95f894d450987cae5e25212d3fa5572b317ed11459797e152b987cac84a3217258c3cbfa8c342935f3fa1e2c43aae57ec791a4c22626656b5479050a989ad44189b5aca57a252832564791394a85a2058a0e1e5acce1ab7)
(k 9 14 0x27e8314b330a8a330d8dacc829fa4a4b95285ccad0d31e2a14c389727b59a4c2d61a4250d999193f417f2b7eacc5ca13433d894972b331d0d1faa8882ace132b49cbc7e87ea5c54a943f441aa54b1ba9871454a523a52aa45e9a2fd9994d4ad3b4547e952a5a1aac2b4a13da2a11753116ab5291529666b70c7435364364e286a94342ad5268825552ab90c6dea18e2f4992c61a9b12f86c9c0ef535584cc6cb95991b5e84c9d455a558f4384c8c2d42cd264c9c65e1429521eb310d43ac44352a59a64498939787f3daf6462be0ae3d962779fcd44fd235ec65560ad2ac995aa2c132b598af56e0d19dc3c97a5c43d320feb34541ed670f084a04b9599a32f498d15ba845e897455a2958a5a988f17a2547768abe8e2832b22ad187aadfa4ac9fa46bd3444fd1b528b168884c8c439573f5ec645e9a2599262646921e7b17a43d6686ac6467f15643c529432f59859a057a21c9312eab68bf42957a434ab097cdd293e9631568ade0b132124b80ef134de12a111525d0995a2614aa14367719119194a1599292854b0f49823d6b0914223d0d5ac4c5a891284f64a62a2854b0f5b8a54642bac68ec5451d4623aa321f534b82ba566251d1d8ac249894a212450913a92a71296a71b14a25ea64ed473d92d8e840a96824d4b10b528d2f411631c52f530bd2d49598d1e1286c4d56ef)))
(br 89
(br 137
(k 8 13 0x7ba747b93ab122a8d9eea543c4392f49a5c236a58c854c8dee2147ba4dfaa1097bf53243d1b5891b52c140fe77bde4626efd2d62e4644ec24f72770f49b348a897c3c40c15fa778b55486f43c43d0591a2e7f3bd623bc77bdd0508acee0e11597bf4a995c3c4ea5d26b905065efd8792f8d83dabc4587b57c641cc7f91c3d0625e6f0979c5168da1c3dce2444fe2949d8c9ed6a1073fa3277c8c21e99a13193bc4e9025cbf5272f4baf4508419173f8288b1629d052953534590d20eb99da0c0fe7b4ad72a187adc54c5b9fa1527e95cb7a99414747ea2e7b2fa2c475fa970ce232cd3dbde7e1731b10a4b972f77787e9de408853bcc34108b1cea6309ec4650a4bac42a4ee3f656b911d549417e953474508a130d0632cd022cf73b24b410ea5693b1d7eb444885e984a923b15458a739ade1eab)
(br 141
(k 9 14 0xb1294991a29b1415e89968bf4214c74a89f5cc1c778c719a63aa61e28618e8754c3c4c99a5ebbe4634468a94549deb11de7e90e214f6bd14a1fd7a0c67f58c162e29441da24eb34a9a0ebd0d18c9233fc153e830953f9157794a1d4f72bc41515919158b9fd3e3dc8c93654c8c4294a0f5399fd63171ee9f6892320f3b45c838f741e528ba7d9aa103d9de54ae54a1ee712468b9fc48d0eef1ee10b0977b353e18c8714e3f9ec8c8e30708cc3caf21e5e1366110a714fbdc86833cbe1227e22ef5ead42e5fa17268c144890a2758e346462675338899d4d2a9b106538a79dc640e62f50a770d13990a24495252834759a6713dad85c99a45999bea64953d0d192866a04d19e9ec68c762efd12546483338de3dd33a0842bd5623442b27568bd431ea6f78eaa61e1cc39a74399117ba1413e3d9d5224588b8eae43dcb142896d4d3a56c4190ef754b1ddeab)
(k 9 15 0x9712e63c145e93eb50e64098e4b50512fa2aa69498f5538afc27d6a950fe4b8b73f60a5aae4284bf7e8d605ea2e5e6f129274b91adfa27450ae4fe7b8b8971024e9092752ecd1fa40a1a554fd4eafc13a58afd053892ac711757cfe5484ed427b05d50cbdfab949824dfa670388ee8b49d0c24ca4cec1ea81214ce3d4b93bd7e87412ae15267214731de86b11174edfa46433bf4d67b5583f9166517e509cc2c4a192925414e29d0e645889a0891524f6ab13a245561ec931627f50ae56f0f0bd31e1e43d6a3f51919a5ca852624b1912966972a121ab521286a323f471a9afd3e4d4fd1255fc35191fb0f55bdc4e8a95ca122969f038ad53e5fc25461fc4b95284a4d8e0bd31d372f0a8d2536bf9985aae44b87b55b1dde21abd0f6b9109224d15592608ad84b53dae4ff430fe1fd2a19c84d4419d5663d0eb699819d0aab2fc84b34c749a6c5c89d8e84ad54b58690d1269d03a99e5a3463a21562ab7aaa419c9d3dbbe1e16aef0bf669ec77a6c1ed2b16b49978418a1a4b34d1256b94f88323a94d257f070bd2e4c6508bd5a8669ee7e1024eb345a8ea2d686b94f89f24c4da649baf57f0912931e9631cb99590e0c784d0cef3dc3c4653e2a57e24c7325c8eaa5de33496a7c6691942afe1223b5f0f5589258eaa4ef87aadef23)))
(br 85
(br 137
(k 9 14 0x8d15a7b25a9f91657a1e8288b3aa2422d5b15146065a591d54bfd1657a944d45bbfc4fcf652c5d1616a774ad2a4fc40abc5abfcf75493f43c5092aaf14aff68b344d55f2be974687b7e816a8b9f8fd579ec7ea962e21e7b4542d515544a8cd51a97868a33dd1512b26a7746a5c5050288a9552152f708d988af58c5445486cfd16255465787325515879ec1ef414592350546a526ab18e21c48f162a3af85acb5fe4fd0f23af791a5ddeb90b1578ef2a4b119a54bde46485310824848485720cfc7ecc5164c4ef3dd0f398a58c254cfc7ecc55f531de4261e47d0f2327e96e54cfd162bafd2b698bbc426baa5adca95791908f2167efd15eef2daa97bd05123bc15ea68ba5a54dfa4642bd4e133f109a0842a13539f8ef91c3c4b5de9a8852744d519a9a2ccd9fa46f7119409122253aaf3d89d214a913121e9fd05fa8b098a25faaf15215321a986690a2148154a3e823bc9fc64f6f7528318ef3f6ae1d4fd47d7c9f9ee21632548f726b0977ac48c89d27f477e923779ed2ebd)
(k 9 16 0x66bf4ff3bc5c99a57861274914e477a14cd63a0c1a3054761e8b8639723459aa77fd0c1c4fd5c919669dea30bd28a2e214b9073a9af5fa2a6c77b8b904ea7e9651842a9e86c70b5255724e58e5f7fcc43fc464fd1ff433bd3a8328c232346869d7fce48c8a18a2ffa08832434387a14505fa465fe11a8ec3c7fd06b6a9638a0bf4a90afa9bbc286549df111df41ac8fd3fcefa289b3f4a0bbe135b22e15e39d4dfa7fcc57a890f73fd9a1167ec5cef077a56ffa0a22a95c8a99df41414909412227ea335399bdcff5ea9463c545c92a5e8bd2c5a2594488e7532c58e287212fc2757ed114a0c6a89ec4bac612bd0cd0f69584b1d360e6b919a9517f0d3445244ad0c9712acd84b1d1a2fd5212acd2f4669526897a671a258a3a2f53612b66a550d19ad1468a894958c345cc75530f19a212b15e90d2a266cd4a95ca5c4a84ea04aba7c99aa57e081668814b89f38cd48eaa572a321a50d268f8389d50907546ccc5496246a4e92224ad0992c4c27115a1ed3a9b21a46e3aa905461b5719e66344a94d63625ccd84a36b650c9b2a49491b988aad0c9784849c24d166a352a0cd2a90b69089244795699a1071b26d0b3d10a3459a8d53b1dfe1730d172a328a5448ea8d727fc6c25d730f09d3d91a5889d2c5221453c93b218e926454a30af1b5487b1532d1528e88553c6dfec777887b344b59a10a9b2431910a66cd57e9f067af89bc266a42632bd15a44909a88bf43cff57d36474cd4266a1fe854943fcbf3db3632c705fcdc63a7e838c844afcc72e63a14a7ac84a08f558c945c98f1d878468449733d8793f631215f97263c7622a909d2a63a5e97212eb91454292ebd0911131d63972a988bbdef23))
(k 7 12 0xa108aa1d6227c21d6254bfc152a77f853d0f0d3fddf2346820d2326aff46ac60ac70ef918a51620fe38a0d3f0782ae40eaa0984839c53e13f0720e3bc9f918549df2152bfd9ab5014b217fad59a2048a92eef1de45e0a2a56aa524e1ff071fe77c8d423fcef4ba4d7228468c14b515268846b460a0cad15096b4b03fe42cd4584ee7eff5490d68a0d6f13))))))
(br 101
(br 127
(br 82
(k 9 17 0x20ab1084aed1b49d422ee320a18caec2ee8f1b1472782a7c8c90b465063ec06731c654ea15d8af12b5aa6c4acce4195f190675a83367f1941adc142a721e322a689ad56ebb458bb49c42d275dc8c2ed4243c6449d5e46576fb4fc8494a427e905938f719aaf8c91b49cb795815e60bed234696f21246fd121348a22bd2215e9558847906a31f6af40c64579822369199c5796e8358c1672142af122589422728b28c89abd03198e891a327d860a36368b0838c939829f6af020672fd828b18c8c146a8d3f172328e845e971916a4ae3309183215191d4642ae3b0913e52d072157837c64fb23a7723a7da1c8ec5e362c4b51f624d6a7308d91921465f64856aa316a0e76328c9ea9a0b251aaa36838c8aa841ceec7197dabe4e12795c75212d41cc935093749c84a9690a7eb741c648c89f90bed76ef043c65052dc12685a3df6c19391913f0520ac18d821ca13388741850a4448a0d6f197b92124f1d1231941446672fb12246e3aab23a5592742df6828f749c7bc6c8da4e145177bd4c9da369b89f18e4f630b718e4e0c75345def438ca0d5ed114e2528bb053e18cb748c4f9de4696e45cc61829f29cbb91ca44dd77215089089120c7a9a26794a344394f2316e10a771a2b73a9063f4b733d05562ec24e591dc2ae82b7958595dc243b9412cca44dd1e5356e2dd174184da9cb75dc856a0de5599c4ad294e4ce8d12b4e5624ad82fd0ea18cce2c5072714123eb1a38c12c6723f458a6d76871230a19ebf49bc9d76a71165089b12b7e936a15d92326d623f4a1a6c36a35829f06d5089c96495a729e9b56268ade0b03)
(br 96
(k 9 13 0x2ec9ca3b17296256b50b251afe4e0b2bf2d5ee5dc343a8737b94e11d939d576d108951851cae0a2751d093c7546755fb1c8b91d439f613649cac2358f1d126bb5f88bcad6a45d2310349d1e24d8f2b2ee0ab1085a053a4283bc34d131c9aa0b034683bc0cf708d8199c4291ac795842d46ef34410efd0ee43bbe8221e160679a9dcd146c0c2268246b1cea40caf14621e0657bbc46b445889b2aad14351ac74888d11b3ddea4e51a428ea813447a9391cd234690a3f448da28d3ab1e3aab087938c746d035587ea061b64ebf8285cc8c2fe068720691c5c9ca06ab0579a93549d398689b2255e4e457c9c4e433917352bc0d73054691b28c5253551891cd58e414a7a86ab8dce40eeb98d8829dc9ac5d462449aa0ab963d2c8285cc151a509054d44d63aa4a8d7f2720a5f849a47350533464e9150aec1095ccd5421465c923353d55611b350d2fd3d57e49cfd234234d22350e5d5733582c0cea20691a843d49126e06ab09b9198e0c60c73591aee4e1a42866b2942434a9684c3491a82f581afc46e5290bec26d434d63631c91aee4e21a6913938bd4869ea9b81c150a9f)
(br 145
(k 9 15 0x4583ca7c10255a153e671054fa2d420ee42cceab24e779fa859129f4ec0c459024f855c0cef4344cc84388f590a7c82a053a24f1d50a8c11d8dbbcfe4590d1273aafc6683acd51d93bbd4623aef102475de6692aa310e21c9551895488288f675234ff03558753d419d9a21dde1b62f1b10b3bd353aa8c3d5053f90551c9c468672fc46943353a836a852a4d5ea82c0d3eb9049c9dde819211558dbbc28dde81aae720838ba8c2acef0395ad48b94e10b0d22eef0fa42a7d4610e8511d43bbc53b449ea6a9cc5e3629c9f0ee26b054f887265de7f0777787d2153ea3938bf2ac06d53cf4cf050fe2acef2b10e55a4450836bf60a9f81ac420d1d5193e20c930ea82a7d3a25491206236564c6722253e194752163a4b53911b0348a744087b3888d27c90c753247519488a74ab355611a519444695111b353a92a82a7d722e43ba445f9561dd1a55055d553a26a9124f1d469944fd228689911a872ae3a2ac28956837ea144688d26487419569511928a9cbf48d09ca4dfa599592d296a2bf4a589d93d54349723ece50624e711fc4292a1bca2a729ea0cfa36bf53f0558b1c2d50e136b963868c9c22c3da556a8712a10abf68a9c41442afd4ec74c9031264db4433a2c4fda21b6068712727afd82848a0cbf4288ca0d2ac75891907e9f5625cc143460a791054088513d42c15622141d53638cd50b25a214753cc9d32bf13d4664e1fb05132828c6851192aaa4b464e752f866a645c9d50536a853ebb)
(br 68
(k 8 13 0x9566942254f57d8d182a7c8284250581a7d4240c4fc252115e98c7532bf11b4758e3f55e50898c0c688957791d4e62eaf12210a9cc6c3d4bf2b11a466833b41898c6d09081419231926268c768681b1d3aab20a2fd9a206ab2fd054e857a7c7b95ed124282c0d42b71174851b498ef3a9390d284bbc84a6303206559261dc8baae8f2141877c9cf721252cbf9883b916bf90a643baac227052630929b2181ade56b5)
(k 9 14 0x639a22744fcd18ba1506b109f5c868a1431e328b8d18dbd562fb10a5d895a969f2e493a1699518ef0f52e5469f1724c962c7a185553e9d10baaa6606bf14663a0631d037a881ae4ea18e819d48d94363a06f54eaac4189995976274ab29699818bb117958bb8da8c93d0c4c88390c0ddeb513a25424cc74aa0d622ecb9043a0d2ab17d91d40c10efd2ed6335176344c72ab034ebd57e26416ebb45c8424cb7a991a58c5c93849d56362649085899e36935dbbc20cbb5bc0d6a254bb13ab708510e9541ac44755e29c41abd624aca1c752145ca1cb457c653e1067524e5da07355ba845d8bb2e53e44c8b90e8358bec0f585a1d76106af17641a1d6211e45cac4853250aec835bad67e6d0af4e88724f171762558e8358858b1c7aabdf61177a8f54690ab115e5da657e3dc42686c712a4e90703558bb0b1264837b97695106106b7a5c0d6a2dcbf2d42649fa988ba7c4fc9e863448f8f593a7ec6af095558499332b20d6af701849d41ae60a2e5f62657e0ea9911966a542332da1a7556c70bf8685fad642284938c88296b0d1431995893afc5bc6616bb16e2549d5589b274a120cab2656b03a692b50c5b9771313a45c89a1d625791307548adcbb176af50815f438b8652550eb141c642856e579321769516f0341ad419a4363885abc8cb1ec645cc7a18912be262534181aaca1a161622d45518e8d57a0e3289bee7e7b)))))
(br 119
(br 85
(k 9 13 0x31c63c6c8895f8dbdc24aaa92a31d8def0b147a58b5214951d6821d45a944bf91c0c8587ecad2e21c859ce3624685a445bcac1642cadc7739d1e0620c2c92a910838ccadee42c278e6f79da9450e2e236367d91928e160ef151399892e9d11585a553e2d4952173f10d5ab04a5a948596a46c8ac2d4b4508bc6dee31cf722b3707ba3673177d8a9ac6f70e71b11a5a92b3916e8dac71585cc506af03f92e25e9e8d2560612e3f95f150794b52e57a553e2bc8da067b90b4b95e954887da470b21686c6c4d491d262a2cc94cfc5fc8d15a284dea685a8f150f26095e63032062ce2286bdceab909fc661631c85cde3631c8fadc7b2768cac48a89fa77558cc2d2245d0b0ea4aa2a42c6c8da3e2e485a1e6f034f8c12328528aaaa069d18e4ba543f9175196a25d2ab90b7818c17b98e4ba6c5b98e264574b8c79d91b182f725e2e465410b52552f55859cc5041ce6f0b81841a064f0ee737b9415188125440e828b926594ba96570908a94ab9918296570942c918a525c28a868785cfd4614a8ad0d1722a25d3a0e7374851552c2d5e50c84cac7ec8d8e11a1a3374ea1b390fd91850a1d6652a1410e284e657c2e6e919a3158d8515254ea24164e65ca5c25c8543885274e610a878dacc0b35d3990a4dd2b4ba95ef1d)
(br 125
(k 8 13 0xaf11742d5e9111566aec246a34388324a8ac2c1ed07175788bc54bb5cac4275621554b91945dee8dacc9cad445616bb66845666650912c62b392ed7293232455031829718258c9e46232f74561614585a1c21c9791859c665e232f715f1585d552230442d17465062e4e6f740c45d1911939a1deeb321693929514b93787ba670b2d4b1102b943a8e8e1378aa430b5da945898213760c0c518cf1b236bb041a5c8ba8d825dc9d4a46d0b0a393c5d5e22a8da947515e8d0ea4a54a067508f2758a88892d8aa2e9723657a068d29d3c45d0349cea45c3a8db278aafd729f)
(br 90
(k 8 13 0x21c3050e1828784c9c21ca588bdc81adc86c8c45519529196689fc66124648c8874dc6e630b24e262b7818af2761cd1540e62a526ecd8585babe1a49c465ee8ac2c6086d88c0d0d3ad1c5c91b66915106b757a060c12dc43c2d1758abcb986ce409d4d92166ade0616f033dc4e9195551e9da949bb344551e4b91549ae61642c9b89ba3c2ca5e16a51368bac43385924e77528f749e621d45c8e70b45d2e4bd178aa4c7b92e26e0640c974e885c0c50a224ca2e9739ade132b03ba4e4bcbe121155c99b3725cb119a99109484cd172753ba961642c41a06a513785b344c94a25d1e86c256ebb)
(br 95
(k 8 12 0x63ac49f90d93a8449c97918aac8dfa85a746391140c7ba070b4e850a4c8693ab127e4e21648e1aa12c45ba4685a763a9b0bb58886a845da1a63ac62a13ea111724c9f8690eb1429454745ba175527d3b0922e22a8d2749985abc42d0240d8e1271d10b49aec84a1681a7d4240c9189f448814852f0b4eb344e90b28486a1681a366a21288cac9da16bb16e2dd0b4ba471d328588bb49911252a12c53e7d2469591748d0b8e894c0d3e8d8a85d91d7bc2c88a2a1823cc553f031234553e48d1550c34eab9)
(br 80
(k 9 16 0x13e256b94762efd17625cb32ed261732b4f81cd2b4b976755bc24499034f8a5214752ec42c744568e1fe3a4d59885897a16b3499035ba44454974996245c31c2d5e25d6e10d43c6cf71ee57c2c7b839bdd3346e174f59c7442457c9484a369fc744cc561640d6ebb32827d9a27e12237173f49fa370b3de3ab3206b71fa27cb7849254549a94a8ac7616af4489f126244cd4f94abb14ab10bb42d03528a584adc81a163048ea2ea58488bd25614a62ab995845d5e66a3afd23a4762b0b40da33705da944fa2ecd1764fd6e166b799c745896e2dc1b506af2ed4b3b7e9270b710ab399c761a15e5da949f93a2955e14ab310f3f7bc745293e20c9f5791b5db361647452a7c439224754a4facc49d264faec528a520c9f43ac40b339a5cbb3a854cda8f52ade131914a10a872948d89f7ea06cd59845a948a90d93c75624748da4e9f0978ac2c49ceb0d1294fc0d7323)
(k 9 14 0x4f84e9d56f090b712ab995c5c22afd40d4a46c33c9c4564e912067ea2aa52369390e63c756227c2c64e21b274f9fc8b31c1f46749d3f035c84a52781a16a519ab322a1f443a3481a4e954f9032072b4754ab94bc8c27caf0c242d2e2453eb312e7ba16b7668cd25c9f12aaf0389d52eb74e90b45c51c48a1e16f713b45e664de1242c84a161652268ccd2e12273216244d1a98b1a466697068a5ea6488d194a0deeb705b840d1dfa839d9474762e1cc970b1a1cce4dca28ba0e16af0a249d1b48902244818489dcdc40a5e16bb5289d0d210f231fb3b45d2327057a3cc74a857936439650b2153b3124e928f731d0b1d27623d0a24e6390f3b45d2b092362ee3a2ee7623c9d2771b938bb4551b8585da4f3b26f0b29693c5e1210b0b29693c5deea51235184ecc51d4d84acc485c555e1949da15154889522b0b13142a4ef752a356319))))))
(br 123
(br 85
(k 9 14 0x2bc579729710a26b1d46b0485843535478fe75a38a510d46ae67219b3542e570312e2768d0bf46d7d0b6087aabc609623d4914699b3512e14b3944df6fd24a53e730b1ea5789ec753952c662e14a669ea8d1093d58266cd49594f9b97f0b81a044d92b849ea669224494a1d442d732b2452e1398ba948ba455e9515e2552215f5315f3340d3a12b1713f88a2e246333340d9a4750311a2fd361fa4f11b1757a0c466a68ea0691448196829b136852127517e578fd8ea3582c701ed22b7a783350b1d12e5ba46264e489c744c5334e6320eb3710a52c663b0b43842b04b516ab902063b1942d0aa50e23f502cd14f21e1642df63365a0b2851255450ab123acd8ca451e29f131722459b2b236336060ea48d44509233511d9fc66274707a99b254860621e3624443535489725253566c76275f13744ebe2e48ca1e7e144930a16699c508e6669727513f8ea6a91a7c2cfeb3)
(k 9 15 0x10d95ad43455e599631923224606fb1664b51999886a4686232b37d82c5f6918190d2d431e22fb9da1c7d91d5f82fa0d2b5a837894bf51e1828d9cbec1ec3da0c54d07391031d5791d21c2863aaf109475068f59c654a2d40be9d41afc47a7212798a4a8f7a8633f48d48bec2cd3a5288708f529bcce0bef52663d68687262af1392755e4e53f0c74754d1ea5418631bc528f650d0e2bcc6832a6868f563a35231958c5c688a55c8d1608b94b95e24a1d4858ea1d6626eaaa0c23d4a4366f2b5a80a266a0da247441ce62eaf16a22e8f2428babd06b321a13941abc2054a41a3e2e11e2748f41cc5a210e8359ac6320b94784788357ac673172423d56222ea52455ed12222963223e4a334b1aa8485174792145d5ea59cacdf60da60a7468a069b10695a3a995fc2c4e97230412e919790d1d44399b0b3facd4218e8b907311a21068f8ba9452843cbc7f4899a57d061093aa8466a752eb38c83356658b448c852962d104ba1e66b38582354ac1122b129e32ae62f397d897884a1b2f3f89526a8c8b985acd1f2b5a91116a164235625aa0d830d0b94b9823d4cd68c2c5c896ae6564c47ab063b175fa4c4243ac4d6644d2b2128e917958284eb1d89acc89b452e0a99539f9943aa3d2eb331cb112948966a109b44d2e6387a8a13aa5d669d0af41a269084ac48cfd1747a0d6610689ca5a2a58c89d1eb0d086a6d1395a2d6a4ac4364e92d544ad174e9034ad3645d0d9da2c66b457eb7))
(br 125
(k 9 15 0x16255a449f24e2ccab6692f3048c95646ac52240d1b11a296972167ea8c7e8674d51b03a7ae48d87126a8d81bd47a8509069728d4a2947a9431b5889726a3ca8c234ce519510b246d25354bbd573274fc5c558ab8590b15685a45a242c4bd4ca34f93b42c22641cde16d104e972a385a7e4e3f48aa342167923547270d12054a4e8834a84e92ad120493a7c93922a515649d06b17e9533f5271a24ed2740c2c51ac44882967666c2d0212241c2d2aab2a84fc142049527d473f29f1509f5292a8acc51b398babc08b5cce4d140cea25f031274c962d15d93f12e2762f031821a260a8c55647034ec9c28e2a11146a5c4bc7e063d49728c4e91b038b84987d275471706b8ba470393ae53ebf11545d5e0d293aed9a46457c5424f3f8c88ccfe2a9122a1945dd3cbf5cc8c2549d2355e7a81964e7a98c7aa4f1922a7aa3523175889d23498a2b3722a910ca4a93146ce48a84e91a5f2fe2ef51159f89925496a228aa3411a5f9f8fe4663e83a3854ce29522e8aa3672115267199f9ec4d6327a9358aa3522cd5588d12a4dc8cc7ea61068d8babc1f5fa12782882c8cfe45c3052f057e94e9e1057ea6b1f26a4551a3f48da7c5c1ad478b8bb91c9d7eb9090c0d159b94340e4e24f0524f1906d93a068aa348aa36939351832723607478bbd53ec7)
(br 95
(k 9 13 0x858995b8f511ab922acd55cdc12eb52656f2725e2de4e26238a74ab7a84eadc6092320433b051aab5cce44d84ea6ecd1724dac6161d5090c146ae44566ecd5585a93b2f49c4153a5ac244ea2a274da4bae44d9554dd322253acd5bcac0d2879ba4e3349b21e5e043c34da40c9c6690f378587aa649b06d979231b5328758aec15631e5e8560818e86c150ac19381b563050fa9d24e182631430b4393685849274fc93a2e85cc493a17232c453d270e28717c9b4288bc2c4e54182c9d3ac17a88b9b43c92950c54459498a8712dd2f050f230493c8dea0e2c182a744588b6088ba4ec18283c91731123338f2c18a9ea8d1273391749cf24e89d988a8c8c50c9531368a18a9351358aa342ed0e8bc2c92a0a9ac9d82755c83ca648d15663927091c9d0b3ccc53a0c27d234815c97c638815c9b44ea241b64a15723428b89e46d8aa859a9f)
(k 9 14 0xab24655a4448cc150a0a26ccd55a7c2ad2208760bd41ea9746ae459b34b894f66a12a11562e4f2172fd4242c54a5cc9d421354569e7aae51b2313d6093584852ac49e81c51e31a166ac17a83051b3512e0f234902fd528c146cf42369f395cc153f17049e528bae53e07ea6b3149d4f26d3eb9468849eab10c1848b124e49ce24db05ea4544e91a9709b0d74f46b05729f8292309b4ec244e96227d820f246a0a9f8bbd4234b39b88d27d171639a9fb1f91b3556c72c63990e344890fd9a9726d216a59393f2cca525f1589844a56751179ea56a58484e99a122d152d4c47d0f0b0a56898e8d0a58fd05563d4cd25cab25e8fa6c848ab4de424851f94a949fa3e33488a1a9b9790911255b3488a966e0b31344493c2682750cd4263e424f58ba0c948cd12e872966ebb5a84fae49c93f1722a0de4b9d425cfa52aee262949714a5ad35ea14a8acac3e98ebb84cbc1f52e52852b46264f4a2a2b2b84c7c5093a2d49b93e9d4489f0794f9645889f42e6e6d3454a2124453a6d0fa5c94a9f1324691f4bd4ad14bc9e0ab7))))))
(br 99
(br 125
(br 79
(br 127
(k 8 13 0x2b40f2ad26e3646d0faa92d15a1b498a0d731b9a9d4838d11063cd15358da1e85106345071e4e241c96a37234d8d146a545364e15f3128c254e616363418939536351cb62e05dcc6a6631724aa8c2e4d183a5a54c569634398a0e361cc8306360d0e1ef50c14d8569ecc139844c6c548a9a99ed064d45d8bb152a79ac6e462b49551c842c453a449f88329c5f8dcd491a1e2f637654285dc8c57a0e730b12f4d22f4fa8328d2a1ec1ecc7530b12a4f6a9a0cad92a17d074315a4aa8deb1926a41ea225d073063e2a5079182e506919ec2e50691c1c4a8a69831f5ca8e4e3044a8bb5c8913054f2312aa32a656ca7918b12f493ae4a0a7e505a2a983a0e3705)
(k 9 15 0x15b23103a390391845a3696af43cab492b06a71f05163e835e91b4554e2b49514e5daf647071826892a1b4791a2970be538d14ac8d76233311a28dc548aa0ac120a8388329e362b4f220aa760c8d372704ac7d461cc46a8c2f8ad254569828d98a0e2e1364a9cc2b63e8392511247cf783a545691b1598a0ea6af1828d84aca52587881cc62226a7ea4e7b11ac18290325a60a8c0eb058d931969828318241a362a50c22b0722aad98a0c388a887d254befd07582a5aa9a792525b152565fc164ea38b84d4fd3d982305371f2562a43aa6e3f0711f4566a41c2bd065dc6d157e9354544560e8346892c0d1508d8ac1d373123e878819e4ea1d5774fa990326b1b0ea4acb4929074abf42fd15045d850254c14fa5688f9ed055e87f4d483aa48fa0e9b3ad142047d0c2957e9524b4bd4d89525a8a9d5774f20eaa92d5552a46e6a3062a28c7b3050782c9e46b910f40d128a9824650f02fa3e320a93dcb447c661e8da0c9392d15689136c18792d46c1d506c18ad0c4e8f260a368788d8ac0e8e47d3f1b48929e9a9c45595e4fd0f4556220c8956c645c8af2ad121cd1515e8383a341ccea5588323e7b41e0aa912d8a982225153061e2730511f5cca60e9ba98632348cd4c2e51b430ad2a4f64b98218273a98449830f46d15a18893045497e06ab152304e615aa9578970ad4b8b142cd483a342c4f60beb147c64478b913a42ac4f660c9c4ba0e4843dc652d9faa6c630460c145c93d609e44c63683a36061633115a5c9827917256a343d8bf19a1a0c1ca0a0af279689ad8ca48af2731849e869fa74588c2ad8c93d4fc526c72d214ad1059fa5a75548d125c89292688d1185525f46a8e2ef5))
(br 85
(br 102
(k 8 13 0x2741a2832a90a9910f4da544e820da2fd10a9b4c8b31667126a68a1e9b488fd4649b0a6972cd2a10640a544194e4da4454887a6d22510918a8fd8b8952463225492a329187acc8b5304d906d12053a06a75549191e4a79ff2325c9f88187acd2b4123288911a38a1a0651a562e20ca7068a0ca79a94f3fd2a5f9191145d2343ca34b848d1751cbe38afc48a9c4e63e1469197e7e5794387a562a8d1478892b24499d1d238c8872bc4ee56a1c443a87520d521952a2fd1a3452315095338a917caf418b325523199f89519c4a8995f9d453cfe4652a918b895c844893f14f2341c65fe484a9a8ea0c9490a4a9b0834e883469111c4d14a89b13ab325523192569dbf44c9156894712da3c553659d4f1066b1ff334a8952429953d0e1e7b)
(k 9 13 0x4651b182bf2421ee461d43dcf7194543dc0e560af532b35f8dbbc4aa2a4cd159d8919288dc0d153a9034ac8dab6831f1318ca362362a11a9b0b18aa55222629d058a462a98a56722b248a542c6861cd1b1587abc4e84dc6d5a4a82469b42c6d0f3d89cc6d0f4696d1526095b45087a6d0a26cea4a9353bd5a7b26a43caa8d908555122b454a0cf65509d2b4f62b51a1771b58cc420d0a4a8854d51a20ca710691a5562918c868952912c4970d1338d13a9330ab234189b09b99a55227b1222db334db060aff0f22334724a8ca63174e8713452a2b44d92aa913a123195689554a240ea4aaa4d187acc10b0f4db06a623e87a329d23e1463287ab48f892a161ec1a0887a6c1fe2261e9b42b0446d0f45ea21370fa1840a0c918ca747f8fe2430f4d8449442e88328a4632ad1222053a2442ab452a2452122ad13aaa4f607387c841ce1ed126687a5c4891b40c9aa455a12a41c5da331081245531546860c0c988912b606166911528396c5c95859a4459a0cbb968972ce671912da7982176ff10b1798c6ca1a4a1528dace330f1192a50a4652a29296c5c39a374746c5562f5))
(br 127
(k 8 12 0x68ab412ed1569ec26c8368a344d84dab487aecd226aad43d1a0559aa8aad3dc8454891a0caf2eda3051065193614e8320e60a8c95a1e9b19832a6c7320e832592b2b44daee461314197620cbb8da1f1921e18c692555a232ad136574189748d7721b28b0aa283246bb05dc6e624b50f40c645683363254a2497418975d84b9828798c4baed3721a9af48b8bb20e3621c5189741d3f41c5e5a21e7348c25646bb0553bd5aa30ad488912744eb44ca46cbb26b3f3450a41c7b23683af43da1d2a1ec977aa0e322e4950b951a442fcb925646bb09cc6e7e49d2d22e8ca4f39838256727d1554aa4493a6ab991a0e0ab1)
(k 9 14 0x833daa4b322281820cab5519448a362aad1413689b44844a0c88ab4595070f3daf428715568652e4ad5186d12a328f77a9ec878a39f895146d157c55064648cc3d66b11465d8f617695056d553f51a9d622ecad15a2b64e7b0ad7791f3be8247c40e8eef1df273daf53624f4d20e2b4fe7797f3b1fa93c1441d271473b318a353d27829bc28cbb328bba797e4555a87095568ad459274189b27e8fa0cad43854cfc4c5fb1f15b2723646c3acb54588bbcf6bd5c81eceaa30d141875244455de833daa429cd2bb0ef47d065d85195553a0cbb3791914eef4ac14e77a0e33473daf59b2315a166ad43d5e0bf3a922a366848d062b546b93348795a8724e54a1e13a713f49aa4aa95c85fcad0f669ed7a24a8f15aa71192b54e18c4ec651e831468788aa1c4e4fa4e89d5491a7b41abc468fd598b38781f5466f0fe519948d4893511715568651fa47cac7ea0a4ee2b0708b8aab506b91662ce1e14e5ca8c26a631fccab348846cc446cd4254f659c655a4ac9395f8316f51d1f3b0b354a335324e9d87ba3c5f9f85f3de3e07d54cb447c661e2748d579ec45495275524551a8713b17cba7b8175227f1524b97c9383d3dcbe8fb19354655a49454cb429cf647c661e6341bd56317))))
(br 129
(br 85
(k 9 15 0x8d27d532368fd043f63e10695dbc5114f49c6ddf23095b051a5e92a26b2350455d1a1327f1828aa36865bcdc2366e4ad1fa0bbd5a47c4e91abf2aa2368fd055aef43891a9c5893e46cdc5bc7c5891aef4892b48c4ae82ef13a5692a91a0b1f4dc248f88903bcab214255a4ad04958569d495a084dcad1f829ee9a26b215544aa6a21e374198842a7c9aa628d55494a570f17e8f846afc242654690a9ba4884ab5de2154f4112b26aa0c7d365f91f53c15824ac1ec8d48848a563e830f68f8b39ee9246c8f9ed2a9b11a518b11359895584a3692bf03da6e9e0f74f9a9fa1549aa451aa712195aaa2aa750938da0e62112ad04edbd5a7b2c68a2343dc3522ef91bfc4263e2568f9ec1ee0aa0a5448962ada688d50446d1a19d1b2c66a27cbfa1848a0d6f37988588b14251b46cdc5692a46c3e2a20b17090d1cf624a670859993a7b548ad2449d5bc3d6613a4fafc5f85690abf31cd44eadc7fa3e1ee1e1ed414e87956a6d82f5095a6e1e47c4fcdcbf988fd1463dcac7fa6ed126a9e8fd68a9c4c851a0d52468992749aa34bebf0518f90f47cce8d94f3da6e4620cbf0ea9b14e5f936992443f49b1ecca9512b8fa1e43d365397e8d8a89129e254912761e7b10f4a8242d19b9d49524b0f54d0566cd)
(br 95
(k 9 13 0x11708d95895c8c975ebfc8ba4e3348fbfe9615238ae4cd10a3aa0aff95a7c43acc9c9373fc8291b1720b274f927173173fe1e2c42889d4b88d60ae41e49d878894fb3486a4250e1effa589927460859bd53a41c9d0ea4e91ac15cce459972588f22c58220a23572c10ef66acd3b0f9d8a0a468aa0a7d162246713bc38b0546ff13ecd0efa08829c41ad828d4f8829f48aa0a8d5883ac1c49cfd82b053ab995a4c87957918751730f9792b1530f06991a0a9590587834a5f234c6aabd7f94341c609234ece4919054965e20e97c8c8f305732b1722cd3a10aa70714eae5830f4986d19a48ea27baa4408369c51a3dc671e4eab92aa1f47b8b9339d47ba168282af48aa0a4a50ac14fa6c2827d51884868a424194e6966c8c21e1266cbc90891cc4d214f2325e5eff4c9551254d9e47f9eaa91053e88aa46671e4eab94f88aa4c9f0939dbd410e5519e46ff10e27c93c8d153ec2562bb)
(br 130
(k 8 14 0xf50f560a3c53e2a1069d60ae42de122a4b7305ea3042dda2837f87f887d3cff3bc8c23e9e20e7715083468434ee8d20d3ac15ccac43eb61f48d11b0922e8dbd69e43e7620c9f24442b064e0f72346c4e50f3d8f58dd6dfea7049a469e7f841b0430572ff95893a127fa0c849233057220dea9f0b97f841ae56f2b8fa8c849ea12eb127d7242454962f5162246a968bfc3d8a94993eb9959093fc7faf4939fe7aa7d4ebb05bc3cff47d064262a1fe990a89ec9f7faa47fa3ebd25e274f61ed7a4f8879ec6746ae64627495c245e93ab74b83fe5608b2b2730d87a34a72f443c49bfc84ab31f46adc42847c8ab946a7d829b10f45d2f4996e4bc2ed627f26c95ade121532f13d54a6b1725e53e2e9312f4eaddeab3)
(k 9 16 0xc13fc0ca77a4d720a98fa8dff2b0ef29dfe29e121fb1f41cef5c9ec27d7229dfe2cc5ea9c93c1e12bb0d2494779d4f69b083669624254f3fc3fe568309ca54fe4fc1c9c8911d91595bbd7220c9f10a915383ddfe27e0e8fa0c66bbc669fea7518909fe4393ead0554eb2b27ca7a7295bfc1e49d3d85533bbd26b94da341ea66a3552588a920e9591546ac454b351e2527e92aff276468f2cd0832158211a5554bd54e0a93f5fe7729ea70f6ef1114a51a3c83ccedeb074547a8f2494f54ea5c4e91ac15c83f676932dc15341282671fa779ee765bb34978a25887b1272b4ed6ef5598552e4498ad5bbd495bfc7f9ea970f54f87b29c9f939de2b5253fccd5b9e57649c43cecff19a2873b439febd24e1155c9826714e779ec2e49f079d82f4ce3dcad437fa4c83907a88ce60adc3687aa15829f0f65c9fe3043aa4a7aa756e971fe7a86715438a74cd242f54556e4441ec6791d54f5455722e4526771560a347f87b538852ec929113d60e60ae5261eaad20eb910a7ab053e0ef41e52889d44e99b255b9e5370f))))
(br 127
(br 93
(k 8 14 0x27cab8ca62a7156ef0b12f49fc15070709b8282f5370512b2d172934b8ad5591d0b74b8a9152993dc3c1455a4996225c4bd4cb15ec6454854cf6d14c97a5b85496f3f41d63050cd0a6c652db9a44f6ab418a92c45593283172558cd4ca8c105839f5621fa7d1d572935fcac43ce24b49fc155243d055b84b57a974d91d7785b9362e4b14b8a0962a92dd0705838ad2a48692e98a0e9926283ac57f331564645895a5cbf448972a93d84a972fd0bea9518952e45c838a7cb14aa5c151549ed1d4c84a9730558a0e0e2b44fae483a0c34a5d3615283c1420ed182a6427a7920e3618c6f25e5ea7a0ebd26a8c91b3f519adaad4e09f3c8ab27105a8a6c416a2fd26a7e909484e2cd1464cab407da49d4854f90d4851d07da8c1490cb532a904f53249c14fa2a6921f4852a5062328538ac426a754f90558ae57f23)
(k 9 20 0x9b3bc56a9c246915395a1524d50eb115583af5071914e9192b60811ab19ca9c3a87540ae41c49b41af494a5aa8a829ca544a91a41aa60f0505959a95419de233435384d94f434cc8c9199c92d50e96830ad25686256725f98891264af47429e3a5328c9311d988a1a7536489214c4d17aa0c4649147d4341891538a1a7536475df3913685119475de4851d4f477895215074114141c66b6a94487712d9ca864cce29b3bc24d0aa760943344212ad4e63e95286518711fca91a28d48849b459a5049aa8a7eac49aa44988535fa738492266a563e8314b9592d4254b43cd14368615a830908ce2f9855a4345f4e84266b693a9ec42886a6b693aa7c3450d4861eaa88dcd66220ad14349ca3735489214d6128d03c8c2ad12156952751029d2fc76b61d4a1a74ad0bd2b4a93a90a9f2aa98a128d09d3290a2aea1ab49d2a4eb1da487b27c68a352a9b08d2a50e1ed3621e5513b1d2df09a1846cad9a465211219acc495d142c4ad0839aa34e7092569088b1574697c56952609d66b1d23a20d1a2649d26a8d2f838aa4f6cdad8ad0854f962712724251d2b4c139a34468c14293a9b03dc168a1d63aa9065468a93db3692bf13a56a3a2b49d9c88d488914b89ea3b0f051338e291428fd19c10aad9e9ec5690a4ad0ce627a85254389a20e2d14aa359aa7121504b106190d955aaa8a5a0c20e731b9887b13a56ac68a09cd551a2a6331b48891242242ad39952551215693a650a0962ad45a144d8531ed1b688d14855a758ebbe46ab))
(k 9 13 0x7aaa47ac643356e2864b5ea126f595c5c7a99ab7878cd1073f63a84c3e4609d23a994d89b66c8d7eb311943d222fd0f4d90943d9a29c9b152438a95788324c8eaa536890f54194e23a215eb0f4db0421c9b08754936f512a26d2221d52cd87ace361195391f2cd0e155496930f4dc742cd224ad352553626abf1d4bd2327ea6aad21e8fa54e70910f47d361454e2a4992344c91a548e6425114d89b389ed7e1fc19d530f152bf59b3646ab0cd5e9271a25690e4dc74cd4691915266891336329308726e3a10a872e5622764b8fd439371d2e4236834748dc3dfacd49c8d662fc11584ac57e4c466acc245630709b2e60e335670f10958afe7693066a64bd95866a132b8c90909b34532cd87add7622323015ea6837ec6ca2a62435222561eaf059c344489da15670f2bc5491556a1c988ad0eaa959a2a9b8d88517e689d4b11fa68a74589117b8b1345faad1115995a1531b86a449089d7e9ee2745255b5561ef73d89d0eaa98da6e471d15a39856a33158dc2556ef))))
(br 119
(br 93
(br 85
(k 9 14 0x9507729d2b3110b4ae8e46e6f151425048dcdd0ac10959888114e8560bfc898d12b56e0ae53a56622dd031119bc6c23e6e5bc2c4de171d14e284d12b56f138a93523c89b445094e8526e53ab58215356cac4ac2c56a171d206ff10a539a24a5355692d4ac4d2e91032a051e46d1342c3c8fb42d099b8ef1508189a5d2aaf16a216774a843d2d3a92b4729cf61d4652b4568a647895075256268fa395c5691b0f70342d133a90342c7b4a9dca78a88f26e9123640d132b91b22b0344cee756084462a792d440e52899599592b0ae3dc4e5a954bae4216be2132b26290c0c92a6290c4e8e2330943d039d84464a25662948bc4a53b87a574d2127d8b781cdc95a2a8ca4a2267794916a62132b236ff24254c4ca691314f3b90c3cf61fa87890a6e770f651a5c50ade132b050903257e85bcae122dd4714efb3fe431310926e5bc46569494f9281e56ead286a7a9c424ee9590c0c44e422b4832bc779b853e4a450833c88350d0a4ac854f1ba08fd0f2489721dcb750c244c4abd05fa90c4c2054e0ef099bc6d0f8e8ad12aaf1f65c943569432555f371021165e87b2ccad21568792047b4aa5c1162cc45213c92250adc90888a627914384a052a22a1448184caca0c743c92b315c8791ec3cadc85509de16a5)
(br 91
(k 9 13 0x3fc838992f5ff331325ec4c42e2a1fe75549155893f1093ac1c94a1315568ff109485ff6515342ca2489cd4a1a2752c444cca3fd133aab494889c85fea54bc6489907216978e99a2444cb344c90d3c8ad4ba6cea44c489ec66a5c94b064a4dd3321a2b6531308f68894b4522cd8a82f5067326e90ca54b0f087ca494a44838af879fb1d514ca1e48e91d44d0b579962a47489a0f2d0af9b90343e522270f86c944266e425138691d44e53153e93f4b4acc3c58e0e9b1222ba424790b3993f86c4c45460cd5213990f86c24a99098c91d4cd1396bfcea24329242ff13e398ee3fc6d1dd073752a84121455370b2962852629507418992866f093984d53b4cd2f4dc261a27685aa6791c483a648390b8a875849332131340d0b98a6c48532cd4783c8e21a65b1909b136999884d9d434a0d2e29ca10691a8999e8ca8352c85feb5)
(br 79
(k 9 16 0x31ac294a842859a5cafc52a3a2859a49e2a98c650f02e5279bc5542142cd0fa143153aae57e4456a87c1c2fe8a17a939b8bf2d45096a755c89ba4e18d4a60a8452ad44a97297a9c2425c5f8a541d6b2784819d4a49e0e96a8442883cb483c9ceabf8e93714a2969b2717e1f52651a5e32ff09926e52a4c86a32b31278ca1a294b3848a52ce1f5320eff508b9098a6a9bd7e2a142854bd5f529670941c4854a83bfd6b1b13222ab99590922ab93342ba94ee43497c5529838a541c97173111ff2114a59a0f1b1154859a4c51521a8aa22755ccdd6a42440b349484c66f153aae44292786860cde42ff5f843442ca54214b533c828652a560c9e1f03081d1c8ca072f166579a33726f1b9890f0a59492d46cc653c87a5b473ac444b833d3e6e53d2b43e8f155c85cb05190634a5731523646e072f9392f0be28d2e2bd4b270a74a521529831b7fbec1668aa1ea1242598b98aad6ae047973153cbec0ff206434d529822c6b8932738a91959a8421a9b0f2b98a94a42566b510933502305fe5cafe8e2fcb50b55c94d50a94508f217f0308e33a4c99a784ca855f15172212755097ec11424251b5a9090cea18c97eb39b91d03ad151d9bc54669372e6622e33926eafcc636b52fe0e294cd26457c34819214a8b51d57eff11595ae52f0b)
(br 73
(br 75
(k 7 11 0x41c5ec24fb11584c0c849223ed0966a043895a2b5226694b291230d15a2071544c8aca4ca222fb528a15aae48e8bd669352f44b8495f264bd57884a84910849956619542cd0caaf408912be1a0fb1514a5a895d24818ad7c2d6c65798d730b094a859a18c3e9328b568ad5e8bf116ad42848a8434ab4ea24e90c64b9252368fb90a854a12134a14752b43694aa12e56aff)
(k 9 16 0x11d334a51ff2d0a533616243317fad42d662669115c94a44ccd294a2c5616485fefb16646d4a46e167f90f3ed5e2d48495f1515eb347857bec58afc4797e5cad42b4b5132a18484ca859a0a34d4a57211efb2fd5f1503fad5722d4a1668bf57acc849fe4250f85a067d8992f45a9433b8d95ea52b8a11f64250b5a91550b340cb3b256b0c5542445155aae4818fb97a16a5216455f6af1195a9192854aff33cdc8c8958797e212a143cb5529090de8491586c64869724551eb508ca3d6a5c94afb2fe5e464bf1f65f8979625f5acc48c9195a9f6a57fc9c49d2d8a94a21a8494b1b14b039b8a6c9c454a5848cd29607375a93319a5cc0d7e46c8dac494867399218da95f61730f28a89bec43e365ca94668b5286122e66210f5cd34bd52cde1677113999fe10a5295c3ea3c204692c52a52abe7646c6510a4a8aeaeb375295c215628f0692c52a1954aaf15e2bd4a7987858c3c4a61e2e4951965b772ca25b094a90f4654a5722b0b07d969039bcbc425279d9099b84d906239d495a565aff216770ca21ab93a89dc242ea1e1d66eb94aa3d422c48788cc6d4a5721273109a0ae446d0f143090eab9a09628f10d2128f0feb92d83fc244ec755cc0e6f2f236529155cc2c89841cec5cee3418d89bcbd0b0a3412c51eff5a8b92130321a5cc9c5a842ac439ab4b58495e2b4969d450ad5733b0af2e6670b023c9e564352999bfd7f07))
(k 9 17 0x11383a64a52668185ecb626972fc5092e5f8a12fe76236868851f4b54787725d72513784252e9116a86a6c4d942284974aabc7d97eb93182427f2ba84b50ce6f0853b889ae52e26c90a3a8ca84b92be7626c3ba0c97a689ba8a81146b946c5ca3620e6f3b13751502147155cd34de51067379112e4a143cb526e5cd34ae3eca7a84b53b828e9e814b9d44dc4ee3640c64fb2768d97219d02a111d515025ca5eca1dc3bbec1dc67a387719e6e83a84e626c4bae56a635287d96a8f0af5fc34869212a7157d99c8d91d5fc1c475094ad425f90f2d51e86a5c8e8738488ea12a12fc9757898a94cd17e2d4814787359c24de23a98a945fb34455425f9314456b091095097e1438aa84e6284bf59abcaf374c88126c5791e7b1365295c4ad4a2963266815d0647cde130f088902a53b91347bec4a90d46d3621a4c6369b3b91eb508f9890d8999a43c5896540c6612975ec2c85a3a40d2e8391d0ca7b109474ea2267b4ac1c979684750d42d2e3dcd43290d3ad557e12d9aa5f2112f0b7d9094b45f92b310bf4bd0b98842d7e694bc856a17f1d09ca3c9742c649f8852560e509195f96b3b08340d7e7d84acc56a9958858cc45884292b3bb2c1c29d82899318cbec83889c1d364c54e4c4b147ad4849f6096a9c4e5a34485a040ce84aa28534ac632975e899c752112b4dd0926f2114f1bb285ea9c6f398486769ba0c7ea43130b1a06128da4229d37a9a4e735096554ca310651a430b243134bc6429c18ce7278c8538ccb595c20c992ae6f4bc2c0ce9729eca6390bec538bd938a70da19cc6a18c8570c69712e20c6333a84288579d8c6a790ad54aff)))))
(br 95
(br 129
(k 9 14 0x10d83a1d2f088d553a556520c134d561a2c68b230b5286a62d646609029f16e1d53e5e88d4ac9f9483aadcfb17a49563230932de222dd1185d553a09d95add573116a4e842d6a8acbd274f88b1172f2425988398d5549cec4ec2c60aad5a4ecbd0c620e5bced0baaa7441c39c5527370c139aae5709083a4c9aa7e4e2d495c1caa8871d53f318888799498a0e609d65228c43c754da1c3a96a0eb454587551a7c568444caada28ad9a96a25e7f22c88bdc7ba8c22c9ba2c1cea9311651aae461360eb0b45adc4694624697a1c989d52945a7c8787d2528d4f88d5688b262793aa4c304a32dcea304a1a2cb746aae2ab904ea64939184ec9515858454ea930894e9265050b5188ad55414dade564ed0b22a909293c93a931264a536b78792927439972610e64ec84919155c89b2cc5ca2c8594a8413b232ce42848b39286722c798aa053ecd0b50b54fd56124a427e52c11022ee9bd452714633d153e156c156c8e1a2349d304859464d9314dd064ed0b56d26b51265584ed14b589331945534f2b55bcac25c994595b1169711723498c155ab422d5a50433a849bcd4ea10e4ca2c60a6cab42853a2d372169726ec1147235aa7e42ff)
(k 9 17 0xfd2e41d572a308b43875455730f0549ee3a44545146755cbdc99a1e07599c1c4fbdc434ab2761e274ab7bc75362f499c1d0f09b498509cd3ef766acca79394d8668aa94314e4659c74568ea21e46b955a2e7e15ab91728711d426aa1d4f2ff0932dc8766acc438f6468875a87b131aa99d7a172872f47f93a755ba6c8489d669070754eadd364747522aad5c90d484918b198c75fe8b998792cc9d0b648c1ecb342a2b4345aac19cb74e9569b16a2d4854e88555c24498930ceb34089323292a42b34eb3448e228e93308b91aac458f2938aae61e06897d3a24a8123292a629d59b3423b2341c2596a9749ae4838752228ec1c5e99c5e8b33aadd3a8689891d919ecb755899c749883a94e3b235ca6dee0ce17b4b3da0c25cf73d85e9324551b473391583ccc21e7ba34f626a8aa3446d0d06ab07b5690d2649d24a815eacc688f6aa8f74cd1522e7b2663a19b254548a9155c9ee1e48483a5c90984aac555a935784093a9b23a2f5024e4934e88d55abc5862a2f68a4242664a2de8b214eb341d64688a1216e559947b9d63a2b43ca7c2de96758aae49091d0cf4741c90a3ab799bfd470b14651e662ad111570b7b89f22b292764e0b59d9570f22e859454a526ad57887a2a810aa9d5254861624e1e9d668147279ac5c94c3c5195e4b931097a2c8dee25e1f110971d4102af163498bc3cad49839c3c8794675116ad5584ba8c399270f0a3a3c9d3f155c851c9c24d5a4f849a5e17210ea579234b54606d2bd26b593c65fefb))
(br 89
(br 102
(k 9 14 0x2dc2954e0f6a54393749890a956f3b17a14b3d03da967b3b4392654d3f1b2428ea2a475159ba4a19c872dccb0b1295b9073de46276872aa18682a9a4ca98c29f8d852adc5297a4393f1b2761719048c652f4991d2830f2456e3dd0f10743d02bd107a5a7e463dc9f2f44fd224ec6417b37ab9255bc3e16970451ee81a16654889706533c6c2289199ccaf78e89b1ec4acec43c6c8daab0b879232ab0b24a94a32912169995e4dd237ba371d09b4ee3a19ea60de49d4e3610267858579ef29117a9c6cf70f52883c3c839294dbdc4dd5e465257bc2c33a53030c21ee83ca517369250e642d5f152e88ba535342c6d3ea109b26f0ba38a123685c861e48c43c6c146718cc2d7a0c31b4e491a76505218d9154652185c3d2640c425425cc2c50485308a2a829aa15431b4fad48c9190fe518cf15a3832c9485c549fa667ba371948890c5c92a430b8788f2168310ba0c3d7a237190ea2368ccbd0b32a442bc97998216a7177b8a7c5e37390afa9a364dd33859194b419d3b219dc3d26fb)
(k 9 13 0x236a310b44d3b8da9442d468dc243da362969ccec44cc440c2616af0d220485c454a21cb78990b84c3c81a1e7b8ad518f721c4fcc53646432c4531262408a285262a35286528d7242c43c3c1ee7685a2e8357bec4d88152843c0c52a130f10e84bdd0a11b2b9477ba6c204ea26c8742c2456a1e2930f40a945289326ceab93faac20667918678591941c1ef23a29194a4d2ad0d30f899172630b5783ed2320f2d4f8a0ca491a272d87a557221f1313387c2e129721681883a7e3610f44c454a22e4fc6c8891b98c2d5e40c2ad0ef72324460e40e8e8343e2621d4b2ad032828ca230b2068da7c88c3e12b50ad899098791526df625c21e1e9b043c2d6a4b61f0921e7d8875a84bc3c85bed02af5e83aa840f6a125e261d5730f5b85aabc20683a84ea23c875aae4117a5a6eb543e162843a8855e90b4393510b3d8bad637094f91b2064184490b412c61e5685a90b414b41fd0aad4d89a90f92a5b691ee4b52f5324a98a5296bed231328296a1e22e90bdd0f85915283218183ad0442e6e4c53d8ba0e37090489944f8814d5234f3aae556c1))
(k 9 15 0x252d125668a846893a7fc64b50c1a5a2a45495929669944e9d4276563aaf52e4a42f53a7fa8c32a2aaf29699a5c52d0729652f78c84bd5c4b93aa2a1a7fccc4ea1a7fd2c86bdd6a1c48a93b96a43612764b6a69d25a8aae48aa3a9dc342745ea5c4bc9582242f75292111b0d8aca61e9b115245fa1228ea8eae15230a0c911528aa2c6891d35a3ea317256a5e7e2e42950648a8c4d9724895a97109a3922afa58972244b9132b2b44ae82c17b81cd121cd4a4bd048ab4494a5a92891234929855e4585c94b414b9298ab061eab025e129091f44457c868a7f93b144752f49d3fc44d830da5a6d6a17aaf17a41a26f70a268886a5d7b3322a10d23d06af25e66335ee9309d1c57a68a8e3220c8ac4c48a565ea5c22aa568a8c29509089195a31541abc1365c94a1cd13419595a24292d0582f755933125609095e99b530a59d8c199a748ea2ab90d14894a5c847d2b52c452514a44c248a919484a184dceec71d52b44e6256344a98c8a990a9460c241cd4b1d41aac8499a9387c2c84972304d1216ff039a858211a85a2c568ee419cda2a50ea568973051595ae441884a257a5689b262d11fe84b0460ae4ea227294c4928a326273a3a0cad11a3c8419ccf73a89ea2ca344cad4b4155826c8327c226972b98c244184fa6e5e2129b95c440eaa529d164ad56242a508955c25064244261a8321a7fa7d36c108f989378a88326f091374793623e568b90b356a156073958c19eaad379088b1a27394a9490852aae4a12e5048d45b445583e91546c3536c194c4c8a84ec844e8f3294db361f03))))
(br 95
(br 125
(br 92
(k 9 14 0x732bc9583c98257c561e9318249a8c7b8f709aa3672ab3a8730859fb5322b43a4a4e1e3d4859624c51b1522b3556a2c2b4bb4384b90f60cbc8795b170b13f8f5469457ec1c8a9161d5ee23582814987521e4555a6091f33a348a9828155c0c4090b4549f9ecea45c444cf23081b0a231546aa48295621d6349cc620a7d1d5462ec8a8fd82a5c8289728cbb8aa1f07216f710b92851d1e2a41e0b27958494b5a5a5c3d5ee0bb49939cc50e2a2d5ee43dfe125a1c3c4b496d8cc73f7aa2c4552722860a747da4875548c125a7d40a8e2e22f4b08b98d234597651cfc25d262d46d5d87551c9e6a06d3065ea71292a6a7c165e9709b94a4a88bdc4a475a29298a854d434dca5eb072729a8a8c94a8ca436cd5ea22a8d4d66317097304a38b9554d50591c9e069f10b45d461ee9b1074ea4c7b854c1cf733a2c8b9ee8383dc8ccea30ca1f49d82a5e5606d8187b25c6d93c9441d46939ee1b507819d45189781a4f054f822cc32907bc2e8b11569291361ec9393c961ebd)
(br 127
(k 8 13 0x4f97b1945c524ea465174fa8caf1524ae32bb0a95da0e4163e85ccc2c55213258aeda24ac93216a35e84d54e4e91760a92839cc4d646bb09941c8bb04e23d692a34fc9c6088d2bd3355885a5c5ac9e560aaa29ea8b0a3a5a4ea75689322ea30974985f2654951c9d3e25c4f8a92d4e227d4f2312e16a60a7e4f0b5dc845689f13e49c856a3341cc935ac85121a2752428ca148c9533349390ad490bd52e22e68ca42d4f549c85830f)
(k 9 16 0xb526642bb10e8889d2fa4a53c0c8193e2f49f92897a7d4f1f027d6a4ed25664b4274eb335e829dfb2306096a71a9a7e07071621d5263444eace161d55630447ad4ab4fbdc4a49d6890f14585cad7a0c15d85aca61f2f0815dc8e0618303083a15ee60a0460a928384297cbd123a494eb530652734fc9c252a99ec5e92943acc5a8818b89d59853d4d7a9322aab879212cca2af42f526a75689342cab5dabc42c85bdd6609da1c5c92c2c68a069b0f64d92585ace1e5690b5d88ab450325b171254eaccad2ed622063dd0759a74ad0c142da207191b460ebb13b4bc92d4d6648492cbe0625f214b48f24a538b1274c138d4e2f0f4982fa8cbb05f518b54dbdc2f85f26d43031274be068290349e0e2b445d07819079384d6c6b0c8d077ba86527309720687a7e8b509621473f20f0320e4dd4d5260a04234e62c4c12688b07b9cea66d10a3ab04e22a6a9136549b4b309b42b064a8f22e85aa629e4642d177b90b4bca1c5e1e1254a62f438191740c8bc3c928b12f8e32749845cd2c10d191868ca62e5f5190b59a753e0a9346733322a60c0c17cad81c5c27321919335989ac96162c6a3a7c9aab62e22eb330606f708b40c9db4492a5b178a890a2f4342c42a6d8207f9dc848b8eb2d22e204a9a3c95670f55bd45188f2749b1ec4ea8e562a68187897a16815d8465eeb3216a3092a6cb328e162a4b328cf72b029d367ba9c3d7a2d425d173dd669d038af4b315e81a984094238acd3b0f092a84b597aed261158ba8c23d66f7166216f745d5339119525257bcacbb17a12557cce7e204d103dd25a2992161d4f65251aa98a892a143a91ea90fe3390aa10ce9d59c3d56cd)))
(br 129
(k 9 14 0x13a54cec2e64b0b16a434ea4245cc4460c351a92860a0e8d94adc5c8a96693a212889472346aac4e9569d8ab91886c9e162c4a317a58a6c60aac2468d549628313a2f54643552224c1559d5fe194869d45b956a09622dcb12ac609d617255c860a4659a7448ceab9075549414e8b9344a946adc5989d2168560aadeb3911a5885cc3446c26aa1830941e8255886a135521249573415b8b9334588a35e9722148d5593717a4693666aae6b099194521292931aa851c26469b156264932dc33aae4acd21a3064ab98592110b26e135b2822f61242d41090adcd2b5a6a5caacc45b9462d47549956c10b11629b182ab338b3d4547237fcac5b9454d5620e68b2ad1a5161624cb713798a428d2c43051a5e9a498a430b7f848d16b10fe2528b4693745c9bc8e1693129555164a566b711aab7a83aadc3f96e48caacc61642c58a228b46a4c3d582ab5cab442c919cd0a5a8b742c36cc485c9c49e4aa29d44588ba628b469524c61642c3c8e23aa8e4eb55c91749c98a4683a345aadc23498c2d0a5ac244c64693c44939524c5414456e49e172566927081274b951c8d1728241ea68b85f2d61b6ae7391a2cab2462e4ab48e4a172a393c2dea11a4368650486d556f2b18298a46a69213a9215ec2c91a16a323e8ba4219c8fa56b74b85aa6b1f45d0b988850bd39cd498a6f0b91a2c23446ae582ab7f91f49c938893063eff0b992955959313064f0b1254c815e4b29428813fd292e4a64a4abbfcab2e4ce2e41ccbdb1abf2983c8d369f)
(br 133
(k 9 15 0x434d10c141e1a630ea1d5a2b71fe246ff5487abfda220e1a9924292907959194942aaff2e6574d0b986a228cc1e6624ea2a7419cc6ff0a6b991af44953126373a390d5ce4e21a3057363958a2a044c632ff2e6860a63385345886ff17ab991a7c3fe66418a94cd3620d5e2a52520caf448b91369f6081527b1069bcd5fecd07b19d0a47495b34a5bd55219a7b19d7a9b91aac4adfe2e42c69a3d58249572818b8af2e42d5062d4b93a89722d5b4d1ea5c88ebd43aae503070b241b061a48c9bad466c94849099592b5c96448c7d7f8714dd9a495075c9d45cab57a1d43d56257a0da22464d5318b9432f88122e9d26f0d93bd491a862b4b5a697aff10d5a8bd42a6c41a4a9bb343a9270c69724e92b061a5e8c14c62eb94fa4c0752d69a4ca7d0d2f490952869235e9f5fe1fe990ea5052395af5362b48357840c349aa1a3e9fe274be23c9d2064e9f23291aa44192305f4ec9d3ed17a8a91392a4608c121c9cea2132b4c484c9d6a9f1114264692af572a309941a4a4969e2324769f0d16e49899a7a74be07149a742f4a14089f2f4b74e97c4e96e4989d55d3d9a3d52110a2a4a13ac744e91d8697c558524cb2325755a29c43a97d559210ca50d268a52e1b254d8b51029d2b456af408132943378e92587a655eb3)
(k 8 13 0xa2a3a11aad90a2c7e8428eb1d9aa7cbd0a09219ea92851d63aa909d2b5161fa9aa153e3f44fcd57b091218c91727e6a4847b43d52f5084cd44467b2142884a15824e83f511429113ac7490bd55213a42c257a9b07aa362e5e88e9d47aa3552b904ca0c4d9d44d66e7aa35525057a1429f136bd10638871929eaa93db344d5193f63a4d44d96e13a429cd574711942c5e12232285fa9f232ab24a5493ab70a17ea531766842a7c4faf43f4ca3f50a9aaac2329d2f89f39956f508312d263f53e13aa909a99c9f39a8556cd17a41d021d53a26466a4c5a90a9f9492b213492232555a6e46b3))))
(k 0 0 0x0)))))))
(br 94
(br 107
(br 130
(br 117
(br 91
(k 9 16 0x1367d224a0a4637a6449d4e40d2311657a5f133797e81112112459666f2fc17e61459945992d22f5142512734c88722c45a2445acd4a10348e7a792349e923a791d449cd4f3713e0ae714d94a0fa38a7c5aa6ca7468389845aa9f11061459943892f889cd32294388bf92a6c2ccde5fa644fd033c91aa740ca411657c944fd1238ad53622c8d103459113c9f43ead53e0f2812064da3449d23a2839917133e9018ea254e42c91a1646d4448d3f111761fcb593c05330d126126af468424bf3ea7c8ba0646a9ca545ae453837c8d361026f59820a9c9b14e5a8df1324c4097e1c4a0a248137ace4e44c8793e792fc2e4fe4fa5e5fd9c2d54f91889a1681848992d4409bcbf93e04e629c3d95f49e826f234a0a4abf1124692b11253cf537494dec1089d7652929c6069d12f5991d2932fa1818517290e222cb340c961612f4fd16651727708b4265e8989873112b513f44aee461c42ce7e9c93a57a04a893744e825bcaf88a262eab)
(br 133
(k 9 13 0x4a9123b91b24648d2f494d843ad484a5d664251729e204ee495094dd25572f1255289305352927499e484a5d6657d367f0ee10ea523a9494f92a5e9359939524a0d0ca0a2492a5291d3d5611b9cc0414aa898339506a72501848184c8d5621481295398d88194d25370f08b135979dd5612eb91dc9aa24f628e7722c11a7b19d57174183bad5664a51b25e7712f0712f9a897d254328e97c95029b3189922d0912e3e9172920e9bc744dc948490722489986731749abc598fa24d233891b2e4499849aa46499c429f2329637013b91b48d012468bc351224c087513056a544c192855c9613230b58da9536182a52521732945a2e9383a7c578832cd324e909139419671b49c429094c93b25a392927242c6c19533279a8ab125579164a525a198c50d2e2ad1683097848974c916b324b0340827e4a4c8b184a142e6129714512f5186ad48495192a7646bf)
(br 77
(k 8 12 0x4944b4c1274df272529285aca50d07b86b064e24f0d8383798c1cd7e14e7337d4e369f10a2169e15f3924a85a388714a671bc528e6a724e1eab038d7455ad4a4c2455c942ad022ae220bc92a029d2ecde73a990f093afe8e7b27caba1842afc971112956a9f101494bba99bc5a88192aad6649d25055c96a70f49cbc4b551a4a0212b379fc2a34937aed32151a4a543793f011490c70124838d26a34710137aed6a2869516240d261213a40cdf4f08555cfc3094313238d44e655a7c4f44f50a5dd0d0e434a9d24a9a073d37c3d4e4244e49d13ea72eea70113ec12033513a4c8a52069d6087f2d437a069d38d464b23)
(k 9 13 0x48d7622d573f1568dabc91afc92a468da7c2e52e20485225562ee468dcbc8b92624e5e5f82c62e935786927e7b22e1be474f5388b0b191d3cbf2bc5796a45cbd56247574bc92c6d3e13abf2bc27e7b91a9c5ca0e17f478d8a791a7c27d0a4e82168e772256a10d162473f43ca9a1e91d3d4eaba19c42fe06236a72956653d0f41c81a0f47498a1cad2529e20e8f1b41d3e212b11324eafc40cde13da8c0cf6a723620c73a1a7e465847b5049f2c458a0c2750649814ce66f0e64e9ed4e0b14a93d4e94a6f28258a4d6643439c6d3f518b9fc15d6a48d2e28eb148d3a50c2bc4c3d907175788bc4d0320c879030f7138b89fa1e7b9194d4e41ca9c6d1722e8d94339d1c8dcd445d1b418a9c6d174bce71113a22ea79fce7234f857c4d432022d4e35128645d1350e8e107170711855f139a91744c4be13438895c11648cbf3f24654e870f29a9d560fa5cc1c959398babca70af8b9032a8a722c8babd7245d2b4dc57a5f1384cd4979472132f8990991857c4c4f9ce2e81d45268d0995d90354d4e1cc388a0a74a53f93b56d5333a5eb38b8bb1034488911a4ecf62ea73d9370fab11325045cc5d5341cde2641c53a5c9be5eb321a5c917a791787a9d261ec2e4893da3683cec2253a5c8838dc5c53c9ea0e36a1c8c2e4c14e85c9e49d304e622ec149a340de795c93227a95c6c8d8f70d5a8599071b2e4bf9298c4a4868e6b59682262e8321415d0639ad63629f452e492a1b513c81bd6641c6c48cfe428835ac3491906736085aca5012865654586d44acaa3254e9c53f27))))
(br 129
(br 89
(k 8 14 0x2ec9d939bc6887b849fc344fe8786709d33d042aac493a1e1561a4e9ecde22d7e4dc5cc94878b1888795cca43f8de2657f1b43cec12ca8d94de2fc9314f514ce13a4cafe366f58815492a6c7137d3d0f0daaf9fcf72313b3391629458a4cfe46437a82495410be3fd84f7270f68c8ff3d4e87922c419fd7227a7b24e4f4fe6f2fe371711709d388f23fcee861e47e8fe38a74b922e919ccf612416c7f4953d3dc5c93a324664a24a9b1c4a79fea32313a428f224a172795396a712d8b1173113fcee369f1294967e2249b10268a941c4de9d3d9371168117e37a64409724c889529e44492740a76822748c8893d8a52e67626656794fadc4e94f868b54245ace4a8a13251a329bf92329f0d13e53d7f1bb483d96f0f2125a893689fc4e8e620d6e20e369f16ebf9391713ea7c24a7a2d730b)
(br 93
(k 7 10 0x22427f3742d1291a6447912225234d8ff4bad44667e1bc7b91860d044fd1e7b5b84e535309199e9a491a3e9a88927e919b4c18cd4dfea71fe212831069912533a6c959189b2558242cff23c9b0ff849a2954bac41bc5a95cff8887fd4d0b0ce496161ed6f41408859fe8b1bc918ae7fa9d82a5)
(br 77
(k 9 14 0x28a7113e5b8ce8493b2726b1f0814d6162fc83272457fc6c20c7f2228b4f88894e38ad484a32837f89d5b84192910e31c654eff071446364451e20dfe9f16a848ff4fadcda26a43e22b52dcf73f14e46962212b1206169723650441c2d022d45a9ec45a7e22224b51194a4d2ff16b0b68a944a494a3f595a9272872947c93943948acadb298fd7d2a27c94adc9aa52ff25c46d0d08936c66766f5388f15f4fd6442cdaa52dc4a54a972a62b222d3d5f9d93b499be4a4fc9493f51e363998e9f2165065292c3c6390d5b929424a585c7d06c128a2535b5a85aca545688c12748592686860aa28dd6c939eb448cc250612ed12d4830fe4296a994a93509f5468a5466b0d0b127e4e1bca7c6c3998e4e9eea33d2760a6338f7550ce3dcf4db191824eadd4e4244b8dec11824b96b291519fc345467a9fc6c4fb1c564931266f6090958a764b23)
(k 9 15 0x9d2169729e9fa1e234a530423c7fa58fd879ee2e54c4d46d11e833498c7e9538c8d1529196095c3892e8d7fa9c4fd1e23d4a295721ccb917335308e20890834495c8fb794323d4e5ccfc2e4fea50f647a36af83d91e8d944bf9a8711ccb9a18448e31b1ccb923e2f5b88844889b6a133508d20c41d4e363f63e2362f59037cd51247bfca560a7c27c9d514823e89d27e565063e282890da4dd12a727420d12388711b482184713e9729f9f89d1254ec2582224792e420d4b9f85cca61e8b9372e63f411728891729c831e5829f24a9b9065cc2d4ab725624ab98587fc44d1528b10f69f0fa253435fc2c539114348f4fa240fe9f889a2a5ad81b54e8d038b1c9d1fe9e5461e7b11753d25388358f65b9e50988a7c849352d751298a73386393a6f1fc9f3dac42fd32928bf849a30b9185511f092dc9d86d13b8ca4e55478894f61e54cb17fa9c4944690717ac84492a6311a8f84a7c479fe46420e32634fa958293))))
(br 133
(br 93
(k 8 12 0x2644c8ab20e8fa0d16811844090692b04d116623f535292f28a529fc8f5a852c7c4a94aaf23d0615ea555c6c60849a5d0748cfa2569741d2309757acd3216f1f15186a567f23d6a2549b093a0c1d2313649acda3271669191b4d92512540acc92b044960260a9523a9852d04b1306562cd2368c3c0c6afa991e113435589716268cd49313757a5e5261e815989aa6c928af9aa545142246557d4d0247a5d824dd1b077978972649b8fd1444892c7d0f4aaae4709)
(k 9 14 0x59a6447d564f9268b116c11234bd662469ad0d5624a9f123a4cbd270920e608e609e398a1926813052e8b346ae4949aa4b4325e95a4a9324a4969623526c126e928d12065eb384abc0953cb053e18268a0e9f13abf3f90927430951424fa9f4b892a569708930886a0da2c12ba4a495d0532505a307579072125aa5c0c30757a4c24a83abea630492a5c929a2af86a0c1ed2e344b52029713e83609cc809351325ad161b234d89ca829d26f0913652b442b87b4ead48490952c49902bf4c889205a243480a756aaf0635a92f4ca5c3d891ad65e5b9cd672726a418838382bc9f9a9cd010af9ad0c28a84cd53e54ca1cd55e83608c1292d1404835285a99c7f0febf106234949a2b539a7e4613e5fc8c23c834588b2be022bda2a5558991568b0a5559092d4d19199ca29fc3454a344a2cd4849455a9a32339a7c9b88b0e2991ec9fa593726a304d12e94b4b5a86326a9f41abc5a9162649f9384e9326899c8b42afd671b018d5f534b9825b818e024052f53292a0a72949254a5414e6a6835284ed25392731b2932991820d5e17f534ad729729425ea694c8c94a2e25692abea6c14991d0a62e516506120ef532132b22526971432985a917538088b2bda2a513980aa252612163495a9a3235590946c344e64252e45aac2e51668a137d26e94ada54d294de3a10a8b5c92512b4bd03490b995879195279bd06129307f2bc8b40941496022ada2a528610a409a309a4a7323027a2d4a4c87f22c734eadd670f))
(br 137
(k 9 17 0x24c3d92f3f20e22f4b41d262733f12684d2cf6af25e22e919fc4bd3a4c883d2d26af3dc9c458539ee5e1a2a70f67f91897cac45c1d270f0fe21cad9be5f1b0276827f9381c4655ca2e1eb71fe97966234fd112852863f4b74496673878ff4bd0f101979fe2163e3461ea5068bf4b787acc9a8e20e2a70d1226b61c48db7cd456d6f44c249e2347e838a9e6a5ba24c20e28f202571128ca9d0a294389fa892de3f3f4598e1c42d4e230a349d23e47eba44430add6a1115b91a538b9a2234b752c6184a2447d165a9a2a5578538c226b3f688b529cd187888a472d27f3584a3457c644bc9347d162548924e122cd3f5390f5844bd47a0cfcc2225a2fd4baac41c4cc8cf6425260819f982a72949315e2ae7e7f91e324245394a599273b09524c99588a73dc8c5a84aad4d158bfcfe25c182615388152a1c20566930d153bfc688d14494aab7e9070d14248b4fd12ab0f222c43cfd0211d4beb68b26e1850f3f44a9c9591d4596721287cae4624f6152e0e23cb519488a4e3fcc2839fa644585724681195321e48b44a956ebb)
(k 9 15 0x13a8350c4e4ffa19062728b23a731fe3f44d5fe7145a0eb6890ff41843a735323affa1a9429d0a398a726a8c93fa8c252e12f091514ba9d8e274449cc404d29709ea9cd238a1447d6a539a284a3426c7153a962956a2d4e623e4f14a671124fe7aa7428a50d3594251d14e68a128d4bd0c545014eade1f2312a5c8972e5fa2de4e49e4617e850ff23095294fe215fb170a3a4652ad4d13fa7e361fc434fe7b109295faab1294dcab0feb9a085c9bc5ca1b1754cf62e47ec265e2e50958a4c45926079a0a94feb70b53f8855386f3f65e29c8894a37911295513d9fc294f615ba0aa2851ccdefd8b80e642d4d3606fa0a04d17ed6c7ea9d571b10950d1b4d96e1568510a5b25d261725b1cc4bcb6112733dc9cb7538b116a92ca4544f63063a545630d084ac6a31b3fc8e1eb30fd418652d5663f65e225560b314b412c4c19da4c52aacb79591b434a987b4be1b2712f4a4c70b58dd0c63a37514390d46c40b04de9b14a9489b23a9986ade4616a27f412d506872924aa4cb724e4b56e1630d5a8b768c8e0e2ac6094a4bd4c88982589a23061293052ad50e2aec60b18394b632a684a1d071b16229cd1424849a22254f2f2c66a1a2830cea78c833982a720258ad48db4495a32a4c253626ca726427e8127e89539a2345331d5bc8dfebb)))))
(br 133
(br 90
(br 134
(k 8 15 0x1070728ac12728fa4eeb19aa2a4eb312741a668197649dd65152b48438c65664b0eb25e6630606599331361547b87b578e64b9a696b30d13063290c0c974d1014482069b7bac5014b8d140566404106afab8af3dd2c5fcddd613e59cdc25e9b2bcf61a53f4b60cd43dd3621c995d8f75590107d1a69b214b8555165dcce0e047c0e969b60bfc41e96938ef41ca5b066634447d1689094d2d36c1819011369bb05d6b716641899a0c4b966ef8c9452069717e27d9ab39bc4411b334d860ca4a6c85513489f2ec4ce9a46d334a6929b3e93524e25e6751668eb1515898290d34335d6909515889b3ad83710a977839a7cbf818ef75c468b23)
(br 146
(k 9 17 0x444831820a2c152852cde228f087a3e65528a527cfa14a60cdd0f47adc2dd3a50d1123d2ebf296099208e29494339d2c1c53a424e7234f96e03bc8ce69fa7895274a5a4641a7da21529727c1170332a648187141a757eeb12a20d322028b0ef32a0d4a20c634a52e1327b25d1ebb1ee47e3609747bbd1fa990329687c6c23d1f0c181a7ca5bbe376923e46dde2029ca837d87d4d4a1c4614a413b1fa5847a961f535b87bca43f90f3bd0e0949cefb4f4fc6c77a060d287a9a764625d0f26648ce74510f81ca62223731252973ac3d88f1ed2e75c4443dd6b72362968f296ef2030f9982646777c6c9d41a949483d9c4694e8a7a7d0f29eef8dc8cee25c39d1453666918eba9a7452d827585fd4d4991c6e8e9b28291903136ef8889f1034fc652b3444a93226a8b21d4a659b8889e4c12063b8c2a2879668d152bde522fd49282344e651d233ca7c48d3695264a0a42808af27da2a58d94b404d11273f9060f2731a53e20c963dd1c81931515094fc8c68a953ab31ee3dc4d8b11a4ee3dcc3351363a92b114b877c6c0ce514dc3c13c512a536f72023bd36979189b0cd3894130a22f71238d9ee4bbbd6621e80a825d2928f93e77c8cb721f110c238a22405114ad3c5066a1a4512a29aa5271186465b87b95e611c6229b14148d3a52d3548d114ab45d611e51445013454aab)
(k 9 16 0x46ddf414a4712362dc4f97f1b81830aedff2115b15f13256a62cc9b2fc1c63283136951673781c4425513978a7c248fa2e06183191128cc45de22c80a12bb103888872549984acc8184cacc44d2e8925612739b8a52cc60a7d1f132bf116465234d845cdc5299566f79487f3bc444529fc4c94a8777acc3fa3e52d110e252982b7866c8ccf1977a6c609d64648cd2c31cdd66af08352d234d8b33ada2123389de9b2ce329f136599d6bf8d91945d4f4dc05fa974f98c0ce24444bc65de49c9752e029b12e12e9bc0e62bb47826288a949741c64888651c48998afc40e628084186181c8501a5a3246c989064ac8509406469b09947936262a926e994489b20288a0d4a22d2f266670ea8f4b9134043f92e9512a80a6c8d95333880a94995ba0e46bb7f891833a95071b4cc578bb46636ef113909372331388bdc2be96758a599c044788f4b847ac50a3451a1a43ac75c8c9234ac52a3448f10147a5c688ef2be274b11e7f9debb44c255735)))
(br 85
(br 104
(k 7 11 0x1173308d27495668955dc8c22e6a2763a8921e2aa8cc7516a511d879311099aa248da955e4c48ea2576ef03cd050f0c216f333c97c26a8b46946624249ac744a8a0aec4dd76af9acc51217e8b43d66fd13913b1b8e84aabc39a764a0794a87907a814ec94196961848d4584a913375dcd612eb)
(br 69
(k 8 14 0x511c511484429450eba08f7aa8eba2a16225b850d5a47a5caaa8a5550a897f91122290bfc8da66196970152c74405123dd26759668b842c444bbfe670d1669887fcceaa2945797eb7262ff2528e8859888152d744054b174266e1ff5140495a1225485296bb31878970f2b310f98a128ea2417d6619512810989951259adc3b91e578ad4ae1ea5a0bf44b9d617cbf59847509598855cc3caf04097c7159afd2621eb33ad6e0b37b90f21eaaafdd685426220f228c3c498a659d3c2828f42cac44d1f1952c944293132931b491a2bd332674f3fc99966f7aa88ba24ad2fd5708f2b52e5986544c24528bf59c6c5295d4251259bdc5797e80a12eb9b8bb4cc5f8aba255e25e8117e61b492f98bf495ab6898bf59bdc2232f4291d4691f4be2652bae822a699a2659bde3335)
(k 9 14 0x4adff1d166758ff91c3443d472dcff98bf4758b33ae82406473524613e852756629e8f52852aa424d6619d4a852629189b52901205669d878a55d834a144099c409369d1417e9e52e294a914f2fcce850ee2fea69d0f2246a1a96774e825e469d4dbbdd61114d97f2317e10b114dbac0ce9327d0a204b14eacc408ee1e44da162225e855ca5dee12e91aec4a9555050a4c5fb0f12a42bac5d8ef4b9d67915250441c8d0a29eeb4a89aa1475a044295286901504a977c8d371b12a4b84da049575abc4d89f24c88a54bf1269b7594113397a5c17f558884d9271da0a15662e49f3bc43d454b93f2b21e2a53e515de9b14542afe46f730c94448675988f52898839a75661069d0ee8552c94448851cd6612529d044e90b0152bf61e26b3126a89077418fd44a955e43d1b43487a832575c5c0b30939bbaca9c8e82852828887f96e889e55a3fc9bc4417d2e5dc8ccb458e82254997a6e0c29556e574112a1265bd068b317e88d0c2951317e91e44c9b913a0a32b348dee12f77c4dd685296668c2af1fa89913a899a5444497cca1fb5726644dd72f2668f1b86525e7e97c4be267e9d4c2970752163232865478b11855a2466106198a47414a8971314bd4fa0a329b8dcb4a826144aee6a246889845d875aed2a4787726c8f4b89bd4e028109740825c82772fc9b0977e91f69429444e8b323cbf11e59cae6e204a9c461e4ac53d7735919943ac61145265b90253cbf54d2b9194d2675317e95cdc95c8e227909d1668558c664b09)))
(br 95
(br 89
(k 8 12 0x12542892a153e4cc6c459623c901448550aa794c89f24c338d17b8fc4dda2516224942c3457846da2849fc92abc8b4d90326a92abc3381ca1d16854c845a12850538ea124bc5326c952e810a8c0d0924af73f91649c26e86b4512cd24a615784089342c953656c474fd1fb35459454d613370c25886711d515ee8494d03254b8555173523a7e845d561a831ee84a3a237317ed6c8e898bf6aa434fda288721297126af0be40d0e5ba2e6b370b74d662253311165bd160622223685a0c7488a8291d15ee4de13254c99424e3a1e4d11944088310b3768c34475a2fdb28710cab70ca868652ddfa99081669fa52c658eb46aa204328b1868932ddfa9910309a2838a0c810994185f1a50a38a7c2e8ea0bab18c8f2464e2212d115e25936712c4ca930e240ade4a9d)
(k 9 14 0x1727faa49d0714ea7caaa4a2b45ca7e6a6d1524f8fd5548fa6f455b95b405372b466a62a927e6a891373a90a23d6b4468a12998bfdfa2045c95311928328ad21573430ad9ba3e6a970c62990d20440d0c56c8d322470d2e53e13ab726e88a6a4d49ad55375bccc2b49aaa4ca1379aa8aa940892aa5114d5726321a28643aa49f929379a9375bc0d1618c84ac432a6488a3a1176b46e6a9288b214186d6156aa544b5d14a2d54ca9986aa43461a59d0321e4a9d09d8ea1a9a85490a57152b928e38a764a9f41bac68a6629333869294cd417e91b0c6ff3f480a930d4284fc6caf1fe3fc868b3440658396f3341899112474cb3380c345b838907317fbf6aa4cd230f73acc681919998994ce46710813e8999c489aa858a2230cce1a50d2308b83d4d0316efd434ca83a293321268c8c7b9d63ae662648b81933346467123e40c13c6744a2c977fa0c40caf4ca121fe6523517019a84d4b7368a7a3c4eade07311624e902972aa236a9236851966a43622505022069d5bbac949038688513ea98d8b74ec8e4a9b0b14288522f254e823cad2c4b998a143892536a760610d282b983a149d7b84ae62fd0b7988b79189d83c9c4245c93b2591a0ef713a15a8f4a49d3684e932b791c0cfe13e56a2440c0c25f9bab4ca5c817e06714ecc42e5ef0745849dfa651259385c9ed9b4d1359b8274654c9a327172cd7ecc48e88b1868b075781ef559aa3a475faff0b199c349d2aa1ef1da0ae41fa869855a4e9d41163fe13351171d3f6b6213354351d1324c50930bf66e8082875545c7430bf430917355c9941534c9955e1953a2128110329a748494314dee655887d15558a145885894d3a655cc952e93))
(br 135
(k 9 14 0x932a49d1524eadc4b85b9e4d14eacca488b346629b1de3fcef5d89d24c888ef4dd024e972972468884ed4c594cb372e5267959a143bd2e24cb75988da6e622ec24d624d8a7acc9b42bbd321764b9434dbfd16132bb2cc275069b68d541f4ef5d840a22ef2e5661febb0fa2f9de5ca4c9b4b931262994cc3bb4410c9b408999888da662268bbd06a50af4985b9ff313053609557a4cf2152b712a68abc44982112ff98a6d06176425368101945198a2d094dbfc554ca42a4d2e12a79212970613a906263550ce953c8994255111d4266f412eaaacc4ca931554c4cab7598bb11d4c4ca54e828b04e97331599e432aba46e82195324062e8352bf42a5264a8812e54a4e8c10bb81a944eace322ec4c93ab3132b768845adcaf1dc75881133b2aa6575287f176429527721e471b1de0cea514ab7818c1296a6295233acef29126918344ce592054a9d4d8831dc7588b20c45ae54a4eadc20dd652c3096475c2526af21220414d26459942988545ae54a1ec3497284cad2a2535f0f643c44b72132b2225bb453220471344338671fca6932dd3ab33c854cfa0cb2b5ca4c529262c65220c54d5e774091ebb25254d2b23a84c65022fa50e2265223194391942429a12590f2426329d131b2a828893a184b1948cd426a6650794288b14ccab949acc4089d11e14d0e0fa30d7d773d8848c27b3ba06a61843ec4448cf67794a6d2f25)
(k 9 16 0x7bb449ac242b4d18da1a42439b466aeb13593a0643484cd5d6b70ff848eb3fc3b9de1cd3f1b8e868a149d86a6c2e488d161a136ff0ceef8e92126e5c9fe2ec4f9e4f71fec1a2c74a890a4a879a2877a6e670d3e8ff23a9d15159c34569fea50b32f92f3bcff4050da8995321372e5494285f0be6526ea49d68b1d0655d9722e53e4dcb9979ff358487bd7d1f3bc25eb37b859a7cef81cac759760ce24c7929c0d674f1031eebe07e184ce3dc0e3e9786728b2f1edde9b92a5c4755510922e06424d17b95f354990d5547b95e305173513130460b466aef4d808552b45fe0671cda33524725778ef59c6c3e8a568845d14a583abc8495e4344d612ff262204b760bbd3622d523bcff52aec294b72629f4584db461a0ff4d8730e6854fc241ff315485bc7c8f14398a22ff5283fd174dc8f42cc423d0ac11fe8ba6e47982a54fa2e6a22268a949d14a8f13a294b33066e9f152236a2c8cc14d8734f9110ce813444fb054a14a4fd4d3aef92c0d0621a85294838ef26dee8189399d14889fe11340a22f78e903223338693726e89bdc9ba2641bfe6a8b28a1deb323c5dbfc45902479fe751665da2625ebb2cc93779966b09028a147d11e4e926b11828184881088d8e8a1de529b09793352d4577a049d29acdee3bca289f3be12b304394dde9b1528f1de5493e7d81c952f19)))))
(br 127
(br 93
(k 9 14 0x48d629b2a41bd0aa726e899214441b4795b8ce8153a944493254d1d15d4e17c89548a90de36a6d19588a9bf499c754a1658ca9c266aab703eade3aa53cc3c10977c65263f4242ad31cb66611960a5afd899334251926a96a6e463f4405099ac8c7e890a9cd14266b191333a92b2d34896a4c7e9373bc6596ccc0caad968a734633130ea306aa32875968a726c68d5e6a8cc8e3a12a9b1094dc8c4dcb420d0a40c833a8852067568c65629711d11e4a91309232d14988ea0ca58d89725e2dd118ea24a515a448899693f29632a711d4492ed189845c74fd23a2ab1d448459131d52adc8e94a2956e555fb0f1623f52e22c3498cfd0c217c8f45aa4959354588b1867eb744cb66611d2c66a610d28c96f0923a5b91d8ca9c4251d49a3220d1d2c66ad191aac26e4248d131124d91b4a9866a2c71b1369accc4da6b239e84d92b2318426e4226cc32d119688972324cd6ea714e9b90cf48389ec85015295eca29c9b1373108d8f283888548f28390a9414eb79091b1a31917f46d124bc266a10e8920c44a9c4fd4d1b64291a6c8c89b90a5e5a6909b918a7132b714e1c50e10f3353453a03235bcb51222280a328352916a621e25a9a9b6375308b86a1e121405119fa244053677a5d0796ccc9a855c450796c4c26a991329543880cd4954b93f0da635392d1329521a36a9c9ac0537239784bc6425647091194289b20cea8389526e470d1134ad539889fa0e0e44d2e20c950e29b91cb562b5)
(br 85
(k 9 15 0x8b96b2d16a6891984cd48788ba34a996ccc4b4aac3e663450f4b555a1c747e88ccd4d22a5438ea94548932548d3996a475354588d22d8e4fc4051196ccc4c5fa274b2a2c9fad65a31c5aa324cd6e8b9a9a486a5a16af79a8d14d50f31e628d0d1878a77b91729d8e554aad6c6392d4666a1dd1142cfd171d449353f52f2345691e4650b1d15247481185fa14c56a2d1b33061205fa7789bab4894691d8ca9c9fa1e515358cb442361a2673f3de6a08d99cfe5ab54b82328b2329734cd498bf47b8a73452e1e5552969f9ef1945c754b132b225ea2aa885242b59e877a5e5a1cc425ee63a1418e1299a5e6a26c4eadc968851124aad66b1b0b59abdc84a664f54ec71a2848a7213014d8a78c9de26e6697b292d073a898e2d5093452f0d0ce7b98e4ccd14252f350b58092d8493329d8e1ccc7449313443dd0a5ac04a22d5331518693f9ac244d612d14bd951a12e8496b0d08925d6b2d0d14252f3521a9a9a25153584d24969655154d86921a88852d4404c69710980a366b3397885212971352561223290a154ec71014656a4d612f74f83452f0912f2d2a24d9524cd0963854c3c54ccc233654d51b094bc35621841366730d7cb7242808acc04c3350aa33440a5d4a46cf7334a1c3d0aa716e3993566935121569d52e2928d4649fcd50b090734693a464ef09f99cea8d4bb463b23)
(k 9 15 0x4a66668a130d46921121a792999a570d262fd8785bc348ba133521e8bbf57e29c2f8e253917425069f2ca9aa34b1109ab88d479ac4d62e0da8d08d2a90a1e54a83538a5305a33b14a849a32b8c82ba9735020a0c215528f256719aa7c848a5304899a84f69a2266b210539a5830da5adc948b53056e4ac46cc5297ec3c528a55a91a4d4218699a833d4e3ea54182dcd20d25350caeb5068a633db2834ad485112a51122bb3134cd6a683131429319aa354e23c23d6b3706d3056aa706d5a9c4a6834952411fa5198842a262238a0d3f190b5274d24653e3f494a3288a6a8d4b85aa642d4be5c8e28d0e2479729f1354691ba98389731f4fbf662bf458194694251b9ec8447da29092e4852960c3447dfa46eaa16b311318dbf4e2bf12a2d49714d5ab0642949297ec3c5a93f848692c48d0add453541884a34b54ad5c1a2609cd6ab786c8c4356a26b091a284a5c608a59aad5de4d48d09fa128d9a9b54e25c53c8c2354e68bf44fcaea95162c6133541c653703)))
(br 139
(br 85
(k 8 13 0x43c30273918a72227359c6c127518789bd6e3616b514465aeb1355784d4e6890e6b38d8852d49ea629b8839f92f2be2668cd44a8734e96a15ba0cd49a9d4989119ec3d0aef26a16f4cce6895aaddd7090a55485050a5aacca57793d4944e952468b510a8d868b72a4a724e4b0f152c79191d0b3a0cd42c3419acfcc705b9314fd1b4111ab59aabe2701126528935b856e829aa2414c83a0a94408de5054a2b240a6a206827377ace362cca525a8c88914a44ccca7a0cfc2268208d9aa24a0a967eaf1359fb1e26fd)
(k 9 14 0x1350c19a89a87d92b1c479256393a9f41c64465fa16f412c48c838a9cb73c9ee4b0f094c1dfa13e790da9d92858955099aafc9a823d4ab714a0a94793aa59287314a8f9aa7d0610a41c6446529504f246bf49b841a9632107191946f92ade1e4d49aa327b11e27aa922319928831c438a3e6a9f1374051e0caa52b2c11831992889038c653ea0a3e6ab75a847ad44e50afd2862749f36c941bd1e8d8d21b51a234a91c444a3c234dab94fcd57e8b14a0f6af77a0e29c3fa52a527c9d819272dc7f21aef2326887b7ec0c3f8a51325299452a25de23aa09bc429edfb1b07b172932949294ab715124b413794b1b7e850d17253f43f6ca22e4ab724a9e97252e527b819e61e126fd10b07162505321cd3e3f4399163f96e8dc953b035f89d2270d07b3fc6d0703d93e7109f1a27b94868a963627c9e9ed3a7f9284f88b304f7290fe5f93f1b9ac0c4e92f27e1a0ae99a549d264a51114a8734c94a870889e4419ea7e36ef5aacc2148da7cb78690d14e4fcd6121fc93206939de495061a30d2551aa7126938931324a9122950e499e5deb3103929255291ab7878b31ec2764ab741c2bca72dc39c6e6b091a2106897788d11a7b579272a643c6743bbd660a983a0c4f5deb31df234f88b09d2648d7793e735bc356aeb))
(br 129
(k 9 13 0x26c1de795388f54a0c29c8f20e324348faf847aecb39bad45296b0f0b5448a975858a6d66bf05d8f683a2a6a0fe29ca547867545de839d83ca961e1e456a2d7e9309b47841cd6360e3350719ad4d5f2ce6e26c9ba0e8da2c93bac46cf75a90a20e932ccf21128f2e5173b5f8a29f44d88529506a70a91c536b51361663d9e677250e292a869b8838d9450853c9125708353a3e768b8ca7c2243dc3445a7e760f70d224a55d833517354683d8a514a79a9c961e1e4b326c4f936eb24a1cc89a0935469354953e8b5f8849cc1d5531123e8da7b47aec23d0d9fa129b041cfe325f8a59ba1e24a9a8bf8ccfc4494b3714b0fa984c8e32923c839d63dc36be8b5aadc4693e5287313f1b5a85d9665b936b513353c99a0d36bf232a789b5fd0425439a6d6a7b07d136855f8735aa7e8a2fc4fca8d152e7b04992f19a2ac4a7a36264a73ca7c428a710a9b2aa341bcb75385bcfd360aa9b4691b5888da6c8d9cd3e49d4f57d3f3dad61a2ec21a1243cce5b97e9b23227e83548c7778c74d8932649b5bd044d89326ca626cbf1764da5cceb12321ccb9599d61cc5fb1d365ba7c4b8f75a98e5b945779458c85c8ef63a0c31dde3f93697a89ee4b23)
(br 117
(k 9 14 0x7794e41a7e6b1b1de08956cbca3a3a92bbe268f845c7c89cfc9f9df1b8088129c80a26890a744e6a8d11344aa44fe0292a6c2ce5e8d93b8e91392bbdeeab13f49d1b808b9838a99ccb926a92aadee46d072360f72746ea6a1956f7aaafc5d9de2bcb326e5e24ea7266a9a6d6e10d83a36cd1662865741c9c4064e734f866c1c59cbcb72021ccb55ba6c33516083308f2cd49d6a3dce69f5f859c9d0710d959292e50d54e4e9f20e778a9bdcef3988d255732f4b83c95f474bcef0bbafa5e57d2f77c4c255252d6664fe2644c54e02929df2f4b8952268d66bdd572d1065f9763bd6625b292e526125a998c4f525a99cc24a5a977534dacc92a4e5e4a449ae56e29446ad44bd5350d2a25eb350c66a13535acb4a183bea73d7bc7458d439784090a411434a9434295c1ed2a5b8854dc26a72555c3c9e97224aa919ab555843ad49f854aacbf8dc742552e5d866aad6b2d17654a862a4b9a8c96a62542154f5507b27ea3251271373f3d91a0873f4b53eb5868ab2e455aeca1c742ad36156bb5bc961254d3f2fc5c892d0ce69f13f5385ad0d2a8092992a6c2d67a4f5254d92554aadee46cb911d2167e8da5aab1554696a4a4b923b454b85150aa72d4475372555bdc539522ea9fcf50a24b4527b3f2a55607b53d152e26c96a344d91b55ac425a735ba369f5ac35df23)
(k 9 13 0x46d0d5a896c6e1e256972bc5ac9c19b2d4ae5216f2b5cc3c4364e8c9365bcce0e25c25c86ad64e87c8c4348715b93a7d6b1b77813766a7d6a2157f1b09f10a9b5f89b19b1b5a8ef26d2f237bacc11f2d0f70d5a85a9239289519ab596d4e1e4b4931095aa1eb77784cd0d8ca468309998e5e5148cc34c791a5c16f330b796c4d1e4cc5b8f72386ad60ebb1552d67e8685dd049fa6e8b2be6a436362472f14e1125ccd5163356b3f968a9cb496c6c4965e4685ccb43dc96a723878ad8bb25e7f130a963c8c2266e2241e4f6959689715bb1aec57d2f4b95f4bd772d89c241ee4a4b6470f0855396a2a6b596891a1459ad61a476131b778a096b531522a6a73308ea6aa999a944d5331df1d4285fcd59ab309aa242bd5f276ef44cb6b611a852a48cabe8b23a531de3be5a22e327b08b25ca99a92d77a328f9fc4c29d0927ab5468cda88a70672fd0b25125514a2c754e38b36322d44dc955211b42c745150aa72d44f8975889728a858e8a2a5ca8a14f72577c8deeab)))))))
(br 117
(br 95
(br 130
(br 79
(k 9 15 0x6122495a4684a144250b2f1e24488728cfa3c50a0d30116a7dd6c34c94b94ec9c106611b4919fe7d5a92311615c53aae7e51ca78d92f48c91d1e131110931bfd0a9b2362e6222e4870a393a7602212451238090988a1cc28d03e90aa31069d938a383840d16ff0e67fa1c0ce733c56a4ec9c7f9e3073582166b2f286ff16b072b87346c4c8571851a42a8c28dfe7888719ce643d250e71b2bad4216862d4fb10b2593a768e20e8d8ab27445bfe8691a0c253437fa4e7324a2764e1f66791c0d4e7109d93923978a3c3c88a072f0834ec9c93a0e978389cca3a3c6c2e5273584ed154f23aa92705cd6e0e8b2464451d2e65e3ee4e49e4a9d318819473b11d8387b28e4f5326a88a072f1f692925418b91f5474714f239faa41b45c9c51626c730e6b9146399c51a116ff2751214639a4681c44610b99194622e06399c4fab723a9790d939099282d5e25cc9e6a24b2f51d27918892748b42446ae4519f56f0b)
(br 128
(k 9 15 0x919fe859a49da467fa168524e3fd239b93d546668d08328dfe0fe9d0e28b5bcac8ed245586f4589b2649d2a50e0a334ce51d46d4c22d0e1cd6e59c4cace8e22c7325aa3a7aa21732f146a8c9e6a09b409331b48c96c76921563da9c41d2f3d95c22ca37f8a33d8a9559dc27483a4ea921966274e63c4a942c9b45a1ea61fc538b74e9cc439568310e42ca4bfd064dd2f25e9bccd56519dc7fa5e8593723b49b2a2c9990b9b8b793acc4695210f2f4d86f21e4e11659a1e17531bdac4588b2bd2e1378d95393a354610655266b710e4592eb305593a8c7f93585abd3254492a3ac511d99adc8ea4b0b10e28cb35b92b1475337c9d3a4d24e28e361a6460ce854cc5b897264a7919ec53843c8d524e9cc549562764a3fc3dc8d4e48d3283b387fa168324ea325e859fe2756f3314e4b9462e44695552434ff46d324cd494ec8cee1ff1b4bc41d2f3791d5b9ff3311a8e85ccd65e4d66e87c8d160de1a556851563789d5ba2486a656621725055a14ce1bd3a4bd17230a726e8b91ce43150b92a470f14e518f14e8839fe9b2470b4288710f2f41d531b14e0e68754885518929bd3b27a9d541a4b591812f5388a3aff12f23968136671729791d4c2dd3a549561171d85cdd0712b88a462de3aff9992516a42d32b30ff21eb64b44dc968e85d4c5ac8e1e26ca32a47886986a642d52e1fd32234194aa9951cb45b8992d61a494992d6a69d9398c54cc64196612543916a91e24e88ea1d524dccc40ace5e08b438f6a71f6a79029ba8c4cd258eaa42bf1d54a4e9d1461ed524eae6461473c6db414e45ac9c22d73231171d858a30fe4093228d530d1524cbc41672748e3a9d0a946899a353ab95b8a3116890c28d2742357248e3aa912fb6a6a10e8b85a15573f)
(br 65
(k 8 14 0xa727427f27a2aa429e1f0313a86830a351d11b4254e29cceb19b81851ab523aa9109b389d9f93781ac50e2a254a9c4cca786c9cf7230ae539094968e8191d2128d54499a12b1918274851868f2510aa4a6f0911681a8e23a4288558d0e46a787aac8ea4650d47928aa96ba8a64b54964e5454122c0c3092be86184ce9712e3b88133878ad4a9438612ba642c63a49572206129d1162128d30aac4a51d494aea39b88ed1c3e932475168183c2c87916389e2a8826ca92ba048dbc6ca5444ce1a81a5711469354b52714f23133949078d855d0e468b1374f6464dd4394c0c4b93b338a92bcad622cea722d0925650d16b13c63aff)
(k 9 14 0x1633320e9bc2c4d90b5194f2726e1fe85956712e5362354151838bfd4f1b0ff0ab58cdd4e1573799c8c42e832522219c51cde4626c4290246a8c2c5160e221572634d846d1d46677f9091092f97361504928ffad8a325c9d5cc44276665a89b28cfa27511849656f2b0ab12d1621655cde1224eb72a6ff127a1a6e4267ea4c8d4e24e5593785a041470749cb2b7a090b14e378976b166398b383a4e1367d85d1c8492753c8c4cd234d8a73995f039a9c974345bfd6249c28e6f0b0a74fe4eb726e29e8645a56ff78c743d92d4d91622c9a54c7722eaa2dc55952475e32f23b0b9f85bc3497a3af1116ff08592aac92854a06b616a92d1cf62d48b7f842c955649617533194913a7722c1fe775388ebfd2f45d54186b61f4b5a398c4d92e2d4a94388b09a26ce2b57f84dc955644462936ab1438ea5aff53d4ce62d4a88849fd0b58d24274a92ac38a6ea32507b2ae2258ae445817485a19cca894d0e5b93d525112c439d44f622c892349d21556a79185aa744396ea71fe42d0e5ba2c7fa1642d6e9b1164a54eab8189d3c44ca04a9a1610b112050b4d95b1e293d1c78c2d328708584916ab1094b9164488b103094e8974cadd670f))))
(br 127
(br 142
(k 9 14 0x9b92b4de8a2a651cde6a18d55a19942a46315a8d9b92b4dd43aaa14419464c44dd4626d3e4dd430694fd1d07554295b52451cf751cdc889e343a2887a0c2f96e7ba8d8a1374588ba198c4fa0c4ddeea3aea64a1a4e3c4795b8a93c51648c9cd0e6a4a44dea6a1d5422ebe1dc9f13f459388b24e79a192748ddf6b429231cc52ce64c6864d449ed721919dc518989e4e75312791bbd8aa70992a49d4195518d3655841a749706354a6cab3a877a9cab66840912a72ac9b5b93713658d5485a8625653a6d6f45046aae6e595e226d0b50eaa8515e3c4f23c501aacd51733079a586342cef32845a5c4dd11329e66a0e641a244b9e44c91b01628ef202c510b4d6968d044aaca3288592ad02630a728ca228d024d6227942c242ab433c51620c971deaf1de2751aab32839a749707333a7c1de9d2868b2990b26c8d33aacea1e43aa5c5388d9baaa265e28b13641841bc516af9a85585f0c70f39a744490f4babd8ad1)
(br 154
(k 9 13 0x22ca320c1d48d90a22ad1464850991a7c2ac9727ce641899a472f0e6b74591f49c7d96a84c8d47011374ccfb9087da5b4788842a7c8893790ab61227c9194c3c4abc8d2d99cbc91adc9b89194d6a48e124ed2349df6a38098c0a3388ab309d51a588a34cc4d91a42d1642d474f9c8b52b65c8e29ba36563ec3891b78a142693138ad53f291461de6942d062124dcd246a8e5642c28e12235167d9321a45753c849792121d1a85c455a2dc51bec788a390839947117d91148490bed2384a1416e73538e24447141ad53e7914649e022d44d94e3ed3e851064fa66362668b0a316e8b2be0299266a794e264a79bc0c7dc6e424043a8835a90ab1868fb1167ba368529e28c737d954574834596a53a4e578833eca78dcc4575034591b42ae6235521a1ccb10b5a3a6cab3a839a5c3a87321b5348ca498cce9b958692c42acaa8d44495c250b1565794f1b4183999c212794188d338e2b5143213234d84d92734c6d0619cf74251b39a153ed1)
(k 9 14 0x2162dca93a8ab28c8332c84519063c53f110a913a46aac90a2280a8cca22c9390177888a0d1aa710680a8c46aac9390177a7d0a08d2a4a327e370116e5490114e30a0d1a1f4834fc456a46d2b13653c3c418a7818539370f2b6a615a7d46c8428c83958d1878d1acc258b3d202959de18499adc4ba6e423bc34c844590759243292a65595397c4412e4d9466b15654ce651d1df626cab2c66675aa829e23530ad5bc842b451df69f88bbc90a132ba28b10c63994e95820d4f5507397d1ddf112a654e5f015a820ce72140441bc44d906af25611b0931aa6a29214065e972a634854c63534c255c84848d30146a8d8b2d24294a5a1525b9372125ab1998834dda2334404d28b103aca640ce8d5584ec2d06d10de4d9621368b18445ac6661362997c83689d6aa52c99c8d3d12b68ce5212962366668ca468a664ce92346562c4d19489b23499c2e436524220e4e16329485324a45593685c869e2345cc2c85c0445956b19993710b4fa0c938694da9da355428812a28894424e854fb44889a265146418b742c2668385c455a28cb7959271a3234f9e44c9535396205541c9da224ed1ac842d066884fa154f2788d54909624ce232da28818a2a7c4fcb5de0ef3c8c29f28aaac2d071112e4f94e42d1613ea74d89b27c448c229cd28d2529cc2d06d1065438fa1f5164dca7398ef42d27093d568b112468f86793d644dca506b10a6b8c056b0d)))
(br 133
(br 146
(k 9 15 0x10a612049196e9b102a324e28e6e166972465ba6c5050a40a8dee1a259a741a2695994556d433189d1453fbdc4e99dde9b088a16aa216829188577a8e8e750a39b8a8cd527246889359bbbeaa1a33721a28d0228d5633531515094453aefa3a0c9b893a049bcd42cd5586c45ee46c55c8c2ad0b3728b112aa28e6ed127228e9ba2d05df1d10a504b70831668530ca45794b2150959a04b94b841d1cb71662b8b35bca4419671b11641966814c85ac24852a44396e5cc0c0ce7722c63a18850a63d19e462de06ab09b9dd53318961a279505022ae225bacc40a8e9b90a4452e28f3128ed1204a1c45de10f310cecd2e606834e8ab2e5532524e97208530a1cf755c8c18c874e87b5c9473dd5711083a098a424f755a043bd034e9035c8a0a76a63bcb325f0394add370f16a2a4b5087ad6a6872dd364dd1b0ae32ad532141a3a6e8329aa0a1cb74e854e462d44ea0cb39b89b276828716791a6eab25ea089d54e1eb71b88690297102a31355aa829926e88aa2a6a829d2684b916b929aa0a7413a57d1c973bd27a5c344ea4e2761f5312e2d532204652d5414e89d21484a0547373181de57a3a4e46d0e9b22c4b93655a24559478d888c3c9acdd16851165791d1a61a8da64599372ac8791840e6297c3d27888690e234a6d6e9daac044b888ae4fa116b95485598cd1428610c238a641c53b110891c53ad1111404d1869565447d5c946d225e972dcf7474599074728e7bc8c40cb320d3a2ad2942c3cf2112f707141a74791ee49d473dd529b132368eb35094a367b95c779eeab9a89d404d13de4615cab10e9d3de2285aa82cca37bc6c3bd0a2168e7baac418da184fab90b749e0668a7682246107472bc6c6683cc468a348fb0d0994187134a756a9f)
(br 154
(k 8 14 0x4042032786a52990a1cfc569064f9e5565cc2427deed1252b511d7788b425721320d25c96f4f45a128d2d603231de4248fc7501408b396f0123e7b9de793455612f4b96e25c5690651a168f09080c7d2e5ba2d734104fdbc7bbbe36292f70554c96b010872dc99a7e8da14654c96aef868809ee8b345560852de028b5cd549396e1e52e13e972028713380cbd16214a325e939de9f6889710677a6c80aa4389de26cce15d0621e0227f1f4a4a3c6d274fa156a21aef1de9f2620aa66d1e3e23b1177a0c978a38f95193c0532f1202689238488094346c9fade3a8b5495151441a02b5202116658ec252e24681c041850332ab416e9722c22c965b9de3ab30813c68625ca91e232ad50e23a84d0c7895266c6cae834c85723747212ad24693a13011563dc2dcca770cac54c87ba06122648d68c754737)
(k 9 14 0x833bc812dc5b89922de283c844197213e4d9467d264adad68f1105553f2942937a29453dc91cdc4a6aa52537a2a649090a27c7923e93bc68a7da79472223c529b2a14a39472de4e2e441d1e2251e474524225c6712e7b16287162ab91880a2d6f55998851473a9239b9372230741d55a25244d9465bce4a29de9f162689e29194d28f4528b5588a0d015ac3425dde9b8cd3c5a23c445a0498c443bd37a0c8c98a0278931406462930940d950a27c8948c8da1a78c448695b2590d88a4625c9b28d6e650ab429ee43c2ad0b3f8893f101329e29b5ba2c558cd3c53a274a329693c452332b46aa27ca49de9b1028fa6ea31413c6b69b87b99441eb69bd1d0256e22918f109759946655ba6483a6e8b1de204b19bc268a283092369b9ee46c9d25a644eb44518a928e363dc9721d3a0d2a0a2cd155c8c5487bd04428f74bacd3247c80a151668a04102b34b848cf732a65462ac9745add8b1d)))
(br 91
(k 8 11 0x1721e35b25f018ea2c97a1a8ea643c63a868f14352d53d16751162053a4c899569073bc4cab4ca41d4f10da3a3b333ad1417277a0295cbe062570317301938a74045690d8e92d80ccdef3509d4ae1240606554aaa5a4b44c9953b019390923a80c8c2049d8093f037791d23b332024fa3a475df237b87913a4daac81ae44be07290ae4c89915e075387c9426dee28e0e20f2943656184790e6710e6869f53e21325207293c61e1122635338c9444c3602b5)
(br 85
(k 8 12 0x92a6b1f1257d9254d6032f0854953580892a6b018f8a9c961e12dadbec81b45de872aa9291d8f92f778a9c961f571124e91d3bd0f2a90127a496870f0e641a1e13f25819255149fc7646ef42a9c282aaa14194854d90f54c9535809454d52584842953450854d95325046b350a5488d51cd5f63c44250a968aca3b5392c3c4767e96a8a5150a2a49d2164b2377d1c7da82868af9df1d19a9f9e822c855188559c6c14eef8ec8eaa09f91a6c91bbe8a3ed1f066a9e3a80cce6a23b3311d77c8e4af7)
(br 79
(k 8 14 0x23a1e25cbee5a1f6571f6689ccf11f6b99a9033bc8387d77d041c5ee77b4424697778f751e6afba29d43c8ea94877d1477c0e1a0e27d5c877a0c891d47107340dde794ec9428d2354cef2a75513d7789dbbd2f3deab1b3c63a48cef23b5540e1a1c438d4c3dddf292070d928f710651a065723a29d9af12367ba12424f7ad92781a5e739a8ad9ef2713a26af7399e2711168d93a22de2a91ee2488dd4cae47d27246f73993f78a6c8da4694923b7ab613b270ce3ed3b23a39532cd237bbbe8a8509d9284d1271ce5a711073dce2215361c479215de1c454d2342a6c9787391bbe8e41a28809df1b0c23c8779e4823ec8dbbd03389cc3c8779cd0349ce29d988790e71b07977a76120ce516367ba6c8d1e29904d8daa47966877a070d083d15034195c3be1af11273be9a389ccfab5)
(k 9 13 0x21e4360e8b26a928ba44856bc42ce4e81d561a3c483a075543d015aa6456a0287a06154b541850e1e8b40cef39a9c80a1e224e649c2c68aef40d069d2029990f2b68640606125a9a064722440d2587a02b54d877a748ea1e4d4b580aa477ab4e61fcef10a5aa64495553a88ed1555494ca46d0a2031b5aa6d66494892d42e52e6b1a27da4a5ad1c19d274d8fb494b54b9cc51d0738909929de12eef7883a8ce9b21e56a5d734326a92a3a2e55a4d603333dcbc5489b3389d2a4a319a9ba388ecfd4e474556a7017b8476ab019390d4745ac04338b54d88d475474723a49492c7546f70b186846d552580854a8b258ea9dde10a66a6c549dc544a992972546029727e8695187a9c436ab2707f515465452d4b88ea8a8510aa2c954eef27a5aaaa9291d2b48e95aefa2bdcf6494fb21f030cda888ea1b5593c048680b31b53c750daa85690aa73ee8a4fc9d10aa79289d1cc469630d5abbd0f23)))))))
(br 91
(br 130
(br 89
(k 8 13 0x42d4b170791725292e7f12e515372e64e274b98b9be820734e8ce6f0818483791684a05729797cac1732d37a4e25c25c9d899be5f010968f502809e21132745d822966f25c9594f27079b786f2ad82165e3173f92709d20e811ea4e6f182ab22ef19f8c14065f1d1725383cae62e1e499212892288b2644c95425c7340913282a8cdd13091124586f4e88122556a50933c8970de4da2d02b99788495b2b6a1dbd37a0a04408895593ac12821feba4de2ef18e89bc75291024b9030eea7d24f32585c3c45ca7424a5264f2435129f)
(k 9 16 0x3194649cdc811c50107d80976449270fe1848d97cdc9fa2ef135c4cb082bd174fccb372049da093f3fc9d809e30711624c49a7cf20e69d27ea94688d25c4e89722c9d97c044e84593b2f80880a2c45a744ea4e1e7789857a5a972029d27c8b83c9f53e9312d4a53e0fa9f4ae8227e2ea32024fa2e0eb91019184f92e475e23c577231255dc0e8649480871a288b0e29d5cc8e561824e92f2b2c25c85acfde3010e6328811de52205e2bb899011832b1011e22b93a5d97d6b3f12e5d8bb1e3015acbc9f93a4fd7618c5ca1b5f9592b09d89a4701a79bc608610fa713056a9f938b915f96a4ef10973e92b5a92b13b134ccde5915e265e20fb3f5aaec9f8384696a53cb591a7cbb2925c9232b6b538cac4ce564bc9fcac97cce2227f4f91c04609e24cce22573380c75fe1e25dcbd2548c78c4c409fe2268116a71949722e489ca45ac8de3492462d456cbb8098325a1845d3c559827789c3448d761823061a7fad5272b1724a5418990b92c0e1e9b27e7f88d8b93f04ec4cde6088d3f83dc8ca39fc9c26a15454ae47d9fc8d1aff80907137408813c60f3f3fd763c46f1e4c121b0726e5598278c5c91886ccc78c4e2e50d1383cfc4349e8792ad13379988d2925942646234789e433a7eaba1bfe3a16a3ca3a8bdcc1662f5b0f25da4e929413049f8f2f18ed0c7893f469091f4609e31da1c8c78972459374a48ed1d233b88b11a1547db2a3a778692557c8e91b239fc4c4de82469254449bd05123fd234dc0e1e41c6087983d2c83a2e30479938b91ce1f5b50c87a4e8ba1a2e64aa1c0c3e8a97f8a95c9274e887d251749d353988b14a7f515e221b270b5305361e4e6ffa1c8d3ea7))
(br 120
(k 8 13 0x44c2cc5aa9e1a21aad89c9c538b59ec3c21f1d295354c90f48d4e5abbc2b4a72a94a07953aec3288b3a8993cab43aa7e8a25e7129d6b07086c1d16628994755a11d43d2e9922d664fc4d65e87a2ca294a43477c74ca99101246ef9a92786ad5370b2665c98a23aad7788d2b4319d420277cb502bb0404cb1da1a662030b48d2da7a2c4066a528a1c74ca9922249e02b54d810e40d4c8d62a6b2113f112524a58b0f1563c9439a869204569e54b1d53bfc24ca383a1a52a6a2d486a3a4fcd54e07986c749f10f44e3aa55993920f2d6291331496c3452c755b17)
(br 90
(k 8 12 0x87c9513404ef10740e525598443d014e897a4696c043bca7d4e4b0f559134acbb404ef86a24a98bba295f9795651d532072f0e681a7cbba582ae5f013dc4693eef91881ca481aac40c7d3364b53879c444c1de47010ab88a46ef9a881cbc8190920260a234fa9c3ca090f4e87110f39a24888ee309d556ef9289f3bc27d0177c8e1b0b096a1e710bb96bbe2227cef15e564891f69671869230328c29985cd491a232d80bfc4353e2072509360c361e2470d2ac2b90e3bd12bb24e83883d2e063bc9d436469f20640d079488d0e244cb43c8c238c95570f888bb43c8793e2730f27d830d01e5274b4fa1f1126a0e70f15711968acc353591c05fea7)
(br 85
(k 9 13 0x8ec5cb904466b090c24252f172fab43365a44e1281909496164cd0b0de57c4dee06142e861824ea1353093a9c469f258784351d4d51a96896c069f097fa6c5051d8992d15b0915b0314a80a4af79791d4961e49407956c2480a2e6a92cbc8489b53e4b0f8586f0ee7f1ee8591252ce450484cb4fead0449fe131d1254266e49462c269f0f8bacc568afc4e3a2871d09da9c961e0a584c743c85048d84c4d033fab4113039292526f0940d8b0f8b8aaa5b333145690162a3419b23266b99ccaa8f2939b8771163c984cd0f273a1c75fea71364491d53888cbc1d6232d11296856913019b82b44ba26862b66f0ba0c76124748ea744ea9c578388ea3d10143ea697a3a654ea6c1e49d3b8970ca9d5983992e0f53a474bb43cf2530f2516826144909304af07a87a75370b929254d5094b5390b322444bdc9ec26831d0a553884a4d8a0e69d0969950252cc53c8731bd129759c3c88ab62eef)
(k 9 15 0x47486ab4405fe9b1163bd5a10da7c0499bbc8ebfd3653d548093e12f859ef133bd5a44cef11684bfd362b48e87f2a60222d5aff53cd456935848ff8e851bfc137278ea7602c520218a52c25015c90917cb94750d568f704ae1281c9513a292524b014e92542d732f046cae1242445a1301a7bfd364cc88bdc92a74b91335163a86ab4514ff8e89d80b15de474ad434224ad5998b091133bd662049d4a4b962c1c808b91ef455681d68af72267b892d4e032f4d91723a4fbdc9291384a032f5984bd5b4528a75838ad2e4475538995395a2f5b24a5ccbc4495a32d15df111265c9334ac8ec5d8a45c88ab44063ac57785c87580a2c1d4c65dc242057254cbb18e022631d77ccd36ff96a5c434b92162063ac577886a248ea166511d42d024444093b0b448694451d252459ee4ec2ccb251721031d85b156625aa090d849d43be3aa512d84a168eb1491a5e8185712d40aeea62a74f3be17254d842c4252639c758aef14a126ef629dc12f2d26f1d62849cdca5bdca5bbe4a29425c9f24d72a9c962250c94bbd37112408a5264ca09329d3c775c84452e534ec9616b313a5ca2220648c91c0d5388c942b7538893750dff1d5284eacc9340c1cc938ebfd8aa73c90d26c1dcef5689d2e50b29e4cbfd3653d5429dfe136ff968ef29c9b8eb151b0f)))))
(br 87
(br 130
(k 9 15 0x2268e172ab3bc4c2e70b9ba568312b49893859254a4aa97646d0d31d0c3192e102ab3bc4e8e9b126a725e05362d4ca3c745dcbd2628f434f892d3ca595d84cde16b30633b92e5ad2912f5aa1263a3831956779988dc049493b8da0c1e65b0f025a0e1e12d171d539291471d1629490f22e3a839b9014cc24e025dcbc8090154c6df6143259467705ad9e8e4ba6c4b849c261e19e768395bfc08d314a949cadf628c930789e4a70f1471d53a261e29f04dea26f1e84de769599c9f789fc9c833a052e4ade2c527223b37788674bc2d664f4fb2a20f65191aab2e66a928f18e87b0ef0b216f108962a16ab2ce42cee11b3529ae673132c2195822c5352984e67a44b14559268d33824cc2234de2349358ce43bbc42c4a6a98d8b12351d0711858b3942d473717211a952e66a548930c3612829cbc58b2b41c5c5d91b54d3e2e65e46d53117337f88ba0c5da033321a7fc745ccbc45d077b548b91294a90d538b397a1c51d292d61a1f6954e9475ca7c25f118093e2347da7c22e524e676b14184ba9e3affa190f4742823c6530f476a6931763d8bb49cbcff09316c971be722063b17628308eebb09f20e7317083a493720e820b349cdc9d8a545a0e731b0fa5a8b316c974f84da647d5d87d2d48b41ca44ca2e1068145c761707)
(br 127
(k 9 16 0xc54d5014740e23bb463aef22e4d642425173461a27ad122e3a8312b20e229b88320e539a241ce43b8714da021467726d3e23ea314683ced074b86ad423b434d88da4d4e48495a870d018d5a2249733b166e2aad129e871d41c3c146571128d9081e430a355a28d3e5dc8425c4ba54b995844a355a50c9328d3e4bd77112424ce3f019abec8da1e21f659092b26ca723e8308093ea316a45a0e3e47d2b88d741469f4ae2213e838dbec8f90620e36d10b92565627c2349f4acad461a3474e52b41c5e6a47c833bc4ca6c4d850e8a9c98c0fb37a2a3693778ef0ee4b93a52d0d06d11439a94aa78ebc44d93220e9b3be6624c897d87da0cbb14ef10f12ec7120d364cc24d5afb779968a234a71f69b2b4405167d87126650e127dc047d932ef4d897a4c9caac46bc42b516975c9966a3bd4323f012aa47d1180bec56a56aa91f4460227c8fc05561564190931d0e1e61035a7d4655479499431849b3bd062030945d574b10629c83a191755ce43bd563bdf6bb286559534d834c05de4192b2234347d0710145ccc40880a2d0f30c24c69720e0ef51a7d32137468dea324d4e12b9aa871b28695c45f6146544b1419fc545068d14641bbe2ef14a824cc24bbec31863519dc0ce299851a8307751861499010c31141bbc0f2ef49880ce54641a9c4046188a1e27c83a59019c86320d2e9b5a8a1a0c90a02fb0898e92143c46c04449371d30aac8081de1301475574b11f808532ad2f878811f50f8ea5c408a9a548e4251d44aec8d82b52b8d91b4191df68bbc58b2d)
(br 133
(k 8 13 0xee45d071f1257ba6c4d912309a28e8519dc891029b272d192bbc2028ec4ca33b868a4c1860268a8dde42484bbc8ec5c495ded141cdc46dde137a5d1e1247d3780855bbc7ba6c8f888a0c4f8f24491741aaddf4b126126ef808b9bbc4e5ded141cde4a25c41927394041ddde8391141d0680d2e1ab508da0c4eacc68a041c47d77a4d8a20cb31a2ef528a182ae86772869568926ef2a654d023bd269b11b2e6869b83090295252889949ba368926c446aea3a6ed177a0c5049d448ca6885c8c63d2ecf20c2652756a274b924c94aa7110ce97a052eb392c3c9ca42515118fa2e2b49b0b3a18d19b8d177a8a651173285163e79569134dcef0ef1f68a963a26eb316a6893751851a2cb541c7c5992a16cb326d321dc3b936835a89328c832731d68bbe6af1)
(k 9 13 0x404f11e2538a5778ef418bb3c5670f11a7795278bec899f683889a3695bc4fb778949e2ef0f177d1c4f5557784bbbcb52565a92d4e1e930a5c7c8fa36ef0ef86c1d6a47c77c1de241c83d4df63bc4b9769512eb52a72587a7c598958384da0e59d544d967258790f11b4d87159a7d015a8972ecaaa34a292a5aa6c5487b9ec9f4dc95357d83dd0c9344de32f0a3c9492ad68625cbb137257d84d56b0116af10bb9abee3e44c4abec99892c76269b7b88ec4ca9c3c0a69509ba9c961f090534aa7627cbb9a887d4e4afb10e3c887d1cee41ad42edf654c612ec9787b45deab12a23a931ed25166957783453a4ad73091662e527076284d51a5052d6289bb163b091354b612146954fa7225ad18ebbd5652c8394e41d068d11b2ae224ae122974709f3898258ce61aef5a8a911a62a0c92a1a25a8ec258ab326e29e1a475254352646c43ad47915b49a5d66ef87829695778ad62cb446cab2e53e95cd4a591b2adde5489752c49b142825949aa61e3bc25c93a0b14a995c95f6234958831669f28e4fa4e0eef0b949a5624d5a7db144a8832cc94a4e5735474b2889cb51a4e5de4e4ef5a89529cd124cb98f2205a2830d24fa3ab39ac35e317))))
(br 93
(br 127
(k 9 15 0x11d4b53268bc44c89ab4509569273146896b0b338ad5184052d4dad42655a689034cd36f18f93326668bc442d064cd36b5838136a39fc852302d5055499a63999091014dc16472f042693234d89b96898c45099aac4569524858a42497c452125b0f4dd4df6871f677893bec49c44cb5f64d52d78bbc789f624d6b074a8670cf0520e3ed2333bc44b481a468797a0e12f25f2d88877cb64f530f14a95780c8cceb54da7c3350641e16435111a31d779214758a1070b11d47de24351d9bbbc3e8be3aa6c85b16ea0898fc047dc85111a25ac34445f705a88d126e23ac59984d63b3768a0d0702fc466a4850562bec4451d78bbcf23ed350b51119abecc69509792134becc648ca3958fb0ea87d3ea69b0fb4cd2354e5e4ac41cbe998eb1497a1a4be224ce3aef9690512f7dcd50b087242577d92d4760ec514f9192d40e3e4be5640c969054b52b53a389698e0e9b11f7d91d9b84cc6292b632fc051196bbe12970ef94851cfd03908838b5415473f12384851cd5e24f60b0312d8fbbcd249c4dc8c88a429199c8890f102f19094c93a421bc6991a8ea611f6294cef41c78a46a38e92740c9aa4e2d5372341d3ea7)
(k 9 13 0x86c8c0f7455467ef12ac21b2378a7c3ed0d2acf1344ee41481a1682ad437c349fbc5361e50d3c56618a4bd67051e2132b3828b362892ace16790ab4de0a2ad3785c252e03dd0e46f10a5214a992d4fa3a71a1aac8193e5588e9e32327c9e91262aae86298449fca93dc154f0f04aa7e5a14597a5d0227c1372d4fad61a4bc9f788106819fcec4d98b2f12a53a1a78a7e0a13f0d13f0523e434f226c95242b34fbc617070977882287925e5efb2d40b54a9de8e3ecb597bc5261f6794b412fa2d1df67303ea0f2d5ac3425f45338953ca5af14f88e92d87895978951f6879e487cb44ac268e770ad2965e971094292d3c52a0f3254754a1ecaaa75582b8f33727c948a527cf2770819293784a5c061a0853879dcf260851cdca084ad0c8ea8e6e772824951d9ba5e1224c9f079928938e9dda2ab1112ad379a8a09dc1a2933bcdc4b9093baae4a4951186ad42d48fc444c9a3299a83bad61a132ad2669fa6c3b93ed18ebc616ef))
(br 139
(k 9 14 0xfb1254f50dad8ab62c3c0ce97c74ad2728e95b2d18a869513164b0f559fc9793741417cb9498f740c961e15a4a9293acb5071250f30597c3cfe1fc4dd5b2f17c4bc6f95ae496a7a98868cb505848adaac85cde3a24c1e5272f42d730f62a5c6293b162ab3f9050f10cf0593905629bc414de4145299d567f9c8f149c82956c50f13785299d567f8e88720a19d4aab0fb4ed53162a9a4ccf270544f3254b5053c4d212655d3c4294b3d346822acd18eb161ea70b97d9e24950d5a90d12644c949cab32b2a2accf60a2d42d6528d972fb1568d9730516a4a868a9c9342bc66a25440e4a4252d9aaac4965e8dc3c4352a5292b9abc4428e2438ab3c495a0e4ecab9e9bcd2059378ba955c8b913d8dc44f152c14fe24b0f24a86ad49a93929f3586bc41c4c19283497252ce60f0585a7c102953161286a22474ad89a5247415a7f8dc344d55a8ec248e92523629c75ee0792955b350a642c76134108327d3a4bcfe23a534bcb55610aab24b4112e650972ae4a4d25a21c42cce9732ca44968288a941cc5f4f84b9bca647421616a9c950d3389ea4b414463679878a393f35112438215574114e54d0e559a61e14a894fc95f626f474b49ec44215566089ca1e873293921634c3d1325069306723061e4b43c90b3d41d3f0d5a841d064f95b2d1332d6929684f962952167220c9f9ac34868a556c75e2ef)
(br 133
(k 8 12 0xd12d50516a2ad12222ab1e4426a6b53b947445a32509d22c40a23098e8792029d1213cc24849564e972930a6338534e89b45a1281252a9c464a9725e4142731b4a60a49d2986ad53f070870ee68a7c888b990a5e4a15a8ea1e8b23b090fe5261e1dc894fc955625d0f26a868888e2773464a9f5abdc25e8dd066a06143a149712e4495b378e9531842991b13ef714d0b4192843a6f09156156894f8ab194449e50e205114bc961e25c25e3a997882acf188a373526a8893f0d10f7b941405114b8c1444a39019ba1e8921e9b43c956aef)
(k 9 14 0x12d97a1c7d90d1c56a78a7c3f84aa1e5e12b2712b2f25e7f4f83464e2153649d4b38a7d6a09b43cbc8d89b97a7df621c9b2367f1357da7c2d60292a9e27c4293e9b7dcbd56f70b596a3a09b92d4ca9bde5e4bc4dd4d2623aa70d114aa7a19fc9791da392f7ba6d56294952d4335094a84aa6c715acb478c74948b997855a6ea7254fc3c294f27d899295e243c53d056a4a484d4cb520256bee5e10e7906742becf110143d0eb5125a98857d96a49d2d475e34715a5c856a5df65acbd262550724a849332f2362129596a4b0f06725c4493d3cbde5e21636fb25e1e53a01e68b2d20c9e1a49e36b50256a69d99e4e4f63683bc53e4b51d0b14195a3c52d8ec4c254b54f953929434963b0f0a0c750a27aa778c6c13f46d2d8093eb54392d4b84392efb2d5257ba3b2f55bbc314cea18c550c0d3252d68747558a3d4c2d5094d88162aac2f972939789ec6c54cce8d98a931538d8b2a3a589134716271a18a0a3b470f23885319d035362aad4e2b681a76496a72707f24c5ad1d371b06f2d53626ece95cbca393210d6a2227153d0d3e43cc525c18b3f0de7f21b0f9d88ea05114065e8714e5a83f9bc52926b54d87d8a73f8b529ce33b1014c8715a94f5393a7e0f05)))))))
(br 99
(br 127
(br 125
(br 130
(k 7 10 0x2ec832a64fa6c26c4daec83ab91931434a6ca62c49f0c62d9014393f3f51a5c9991b539624b4b195884a8c20d4f1b4f84da04b15d92d1369aa5a6912d8da7e032313648d461368ca4f5541854ac52d107274f89f25ab15dc1c27d465390127d36c1)
(br 154
(k 8 13 0x9b089c043ac452156a5c539014da2453838a554629c9b448a7242ad0c6a34bd944a8a728d0a286f12ec85b2846d3fa9a6cda2ac9b28c4850a2155a21602a712a5693626ca30e31b53aee46106af26c214bb338bb8da9c56a0246d0a46d76ab44848490a127556d5c4260225b014255b432ca5589b918bb2b47531a8d2e69089558bf26d4617291a6c48cceab09b0be9598a46a395889a86a99cc485273354e95c8c57a128d8a9334ce894184252e4c52328c84399131156a342fd565193109643a5d234188490943a5d5a25c8725576b10891cc42577233388ca4709a184a84aaee465f0952e4f21d49584a5d4629cbb0c6918216a73148d066d0a73188710a6941a26369f)
(k 9 17 0x464a9958a75dc851110151888a154e3c45189741c848c97648444c24449031941d4c8c8a3789a448d4648d06425568d111469118c86711a42c1de29f62cf4a18b94d91312e83a0e3277ab215b192ae2212eef304469deab25255a6c54889d456d4d91346dde2b4549e24ba6d5660d94ea29c25e56195769b1dead083a38b2a6e5629d76484c1569a45393615253aed120ef569d52e60d4c44552222a94da7e8a3bcb2a6c3997626cb129c4c162733c6ca576234307897669558730ef26cd238bc42baeeca22343287194fa8c80a563c53626d77232620e65d83491d071914daa9769b909653bc848a18ce83b2a6e0209eaf09e9b05793653d4e62732ee22891360694d8e6ada18b150c788aeef102485013c4d29b2984095c9f235469728615c8d0d68fa7d46078a7cb1b1aab190695693eaaa35062cb2b1434ccaf5527d3614719090d2eca99a469b5dc1c2334339856a3446a7d462349f4db052a2a69b27c2ee222ac4faee9a890bb29946212a3468448faa194c3a9213ea8d3e972665d96523434894bc5213ea7d470712b2b49f9089f78853d9602132519a48d9469f5dc8d8b2d)))
(br 93
(k 9 13 0x8990aa3044cbe83d15e2990f2848759691928ab71e2ef3e8831fa5bc4d0e9711d2272d4b8ab24683a8c97998419de898483e9132fcb434898c76270f095c8d0683c1532c51465583397d6248c55a2427cfa4592d4152384a5e3e2acb128c891163ea5e262ac55a242672d848fa97778fd13e58cb445a131909f28c8b26533969faf1069aea670583a5454d1d20f054c84f15c5f24683c16662dc448a340c65058488720e91a0c91a0e7d26691a2c47d0f44c32c76624cd138382425f8e99453ccb350fa32c144fa564699788f111348d339f8484d2a9c4c5196f230d236cce5a7d24621e2625a82ade668b14620521a9a0625e4a87b2d41666184812024a9a647094ba6c9193b2160e4484db144492a25f31629e61e25497b1454e271918a20497b16272d081628d297c8d2e1194292b2325c4ce5e4b51934a255647c1f52f2f25e1a52f83c4cb2a3a368c54b8953160f3325e8392f9a8a36289f20e694ac8de20f1206b68c8834dc8c89a5c4189da0c79bc8ae9a5232dc1e0aa7)
(br 85
(k 9 13 0x14efd0f24593b1d0953162e22ca908b469ce662548d53cb44a884a0c954f9170c54d4cea74251b031de4d83cab54e2669526c1e3173c86f96916ad10a4bc69808858792156a9e26971522fd094cd5e0c3334253645d090c245d0a834ccd221b0f4b48c88b077b2cc65a6902de632d8b94e8d222316624463214f3187c76264350f1fb1723287a9c4fc26068911722e267784050a46c15094d82271d4da328509b999012331d8989b81c154ec10f13b91356935525015f90f4051d15a2b5624d6023149b20e3b1f11d4d6b60c28d1529aac6921a49ac7602bf9983c51a4d562ad25a2b4aa47d3e588448bf2b1631f34a0c20c5f46882d6d3e17d621a602bf8b8c518b011012c63e952065bce666957474255fab18fa0c9793e204978e91a53ca2a432b26b010c5196031d30a6c26a8d3999aa488d135b7985033350680afe123149a99c4288525562224812163b430c5408c14292a475132f2022155a2548921481878890a2854f87119d1a18243ca2852249093a42a063a9b12f4066a828898e93513b0531478a54ee2049d07794d0a97232899e90f2b4c510a832724f61ef11e31d469a4232514292a1067146b354f23)
(br 129
(k 8 12 0x4cc82c2656831e2ef13d2261e8284199cc18c943a5860c64d64f51941636a70a1a36835388da572325697588cd14e389f4b94fafc418959e5e22aa4fa6b3b4ad7e3bca723e8317c418bf2b919214ac82c252e29d1914f0560a8c21a8d10daaafc86c3cf113a9198305998aa89f78833a9efd87cc4aaa1e11b98aa2fda7c8d322468d11abf2468ca0a8311aad0da6088d3394d4c4c12b923234fd24660c14c70f1358c819e323f61f5146e622a32f46e4660a7d4e26b19416129b)
(k 9 14 0x6524698d5498bf4b2aa64acb4919239092d15b51dfb5598c742dcd22063a0dac52154f190a7918991399fa9d3383c1420d162b48ea154e4e5073060a224ac9fa0da618ecc40c30d41666c1878b71f44186156a6422cf7484c242a9e468d18282886c3d1941420298982875696f2d3e92d43c80c1441a0a4b4eab70491446190ab51610a692344152d18b1d4088543d0134a744b63a43c62cb6d72153a5c255011d4ad4584ac04ad538ad405321a48795b595943491a97a9c98a65fa4e49712d809394cd0707132272a8c050f53c8e0a0b7550ea10e8b42cc428a0a29eca2645391651a2c8c3e94e2b50516e7510e90a1516978ebc44b49dd944da971d788596971d2768314e7e8a5a57594ec18c93a5a776596bc48e92d1be024ad331165bce53b41c160e4742dc15822dd1909329e5a6096c1272d304b625ac5466432b01831db5aa72d3e8692345ae5b2153a6d2e09b8ec7c26e3af711d8f901475274f04ad1a950a4a35eead2f9071713580a3a46446ab67615af120c8c90656a351612e419a44b9071d121568638ea3536a79182369ea713346bbc7ba6619d1a24339b293e485318ea02bf0a73492a19b098c91d3f4c542496ccd7e1168108b9c972b11170182c1c4d89b82b0636a3)))))
(br 130
(k 8 11 0x16f130b745eb64d93ab90ab13650572b79585fd6c4197f2b4f84f96e7d26d770907b27d4e27e9e4ad1f13e5da9c55a56bf13e5da6e1224c3da7c9593e27d46bf2568f92b46d7e8310f27d4e84a6d732304fa3ca70b78f93e83848831062de1f1321e564954fa9c0cf2f9593f094db042e46095e41d72830a31ee4f018b90120c95c2484a5c47d474db055627f010a39f92d8093f27e58a8d77130b18c93628cab23e9b958409a4b15dc242f97e378889275897ca3a0e959bd0624f2d0f73580ae64641c28e6141b04808a760c8c2a71f41895608c523e8383abc20d529383ca8d2e565118391b1532d51483c9e46b90613d9462eea60fa4aa8c8fd4d2e0e64da558226c589f45c92a629371f136a7136bb91c253efb)
(br 139
(k 9 12 0x5697e27233c4bf091b354e13549480a567b91b357e0b74395e8930626ab1e217f358492314e971fb0724a25e6abf5c887a3c87a9c11a6d2253ebf66846a9c8304fcd61266c64668cd9abc49a825d3f254d5722159abf5182fc56983139ac244f44fc654e203235fb35570324a7e95649444a32fd4182a683358084863e4786d9f83163e979688fa5dfa8756888c652718234ab2fd24228e4e222a344e5a1066f20480d65fac515b1533187a562a52780c944a8891ed5a959278087b08c97d2a9f4ac78c06633557893a544fa262472b4189187d4ba7d46c50831ec9f6289531652fd2563f43a8712a53ea35fc94809235692b0da4bab5062032306556a1d4648c9192ea30959595a834f85fa7c9892b2b13fa0885255e212aa32a4cb0111a485522c5faad3dcd5720ca3f57e2fe561bc570ca5f9ee02a308b234be1113aa34f6538969fa6512d3f4bf2b21f194aaad9afb)
(k 9 16 0x7888d1458e91a9b91c4c4749b8990923b1317ecd2024764a14d9294f1d8f91d89a6e46ab12e41de214f2d28b1d49646136b746c4953646c42a9d73235187bc951b12d10f46d0a085308f6f792c76469b2bc1418ea46f79291d53c4c89c255607b4a912ab0424ea973c56e9b5dbbc535de4c66e112ab5fa460839b9de9197f09438879457889f5fa649788d4f85513f45869319aa9c4ba4643c9d98c948997e91c253626d0913ea72fc78a1b0713e4683bcf68586862a9c87a6c27d36bf92c8d7223ca712587a6c539564961e5fcc457c9f9b83da5f251774f4d89f2ecab0ab26d3e4649b5dd3d4e29f4513687a57255fc8c4f92a10a9b2ee8b0766c0c8188323281a6cda18a6726d120af44a0c7b85ccd63e77ab42565b0f3d9030838fc6ca3cb418b1f41d43418c5518a2b149512d9890747e8a83a9abc14781cd51a1d4224c2954d9531064b9773f41d8b0928a0a73f41d8a26d2a2a454afc3a8da4aa6e4a4c51f036aa5061d49551cfe6ab94f82eea6890574292e9b18a44a8a04fcb58b5913f459fabc3be5a21e9b9284abbd351de0ea9f4dc969a0c557937252ec7793625a8762a5e7f0911a235de3bc3bd13134388b274a9a248d1624f9129557899d7c4b4ea92d1c42a762fc39bbd2d3a93f27f0121296d1e4b530ea42a7d373111a1e52a4b84a95392c3c80a4a495015f88d2154e2674f3dd2b3f3db355602fc5f9cd3f2562c2498a1227e5fa3e4c5de87a092d46896bbd093d8224951d46d92c253e9b07ba7d8a1de7b27e8a1bc9f3bd2a1bcb114554a3e7b15281a7e4ab90a913f92a6c4da56822551a03093a9b2f94f3f202bf3db3646fb))))
(br 119
(br 93
(br 127
(k 9 16 0x88c749916e51901444a309534d8cc6498c51d495306a709222609113049929cb71313540513348c129b01978c50eb318eccc28852add0241d622148908ec45124fd3b40a954e12b310b14ac1da244d0303acb6ca8e8c19a858983358184096260cd617090ae54e26a7058ce442d95061f52689a06d14bc640d2a342d034b88f1111863a85a06895b88ea2447512b725da246c4b9a48ea952d53aac80825e9ad18c91b28d372c4d11094491b4253652c444bc8984c0446d1223731389a225d63199a899cbd0b2669ba329741e1a2ca84cc441e37011124ba5e46d3f1196ad42d45acf51e4d4b54d935314b509927c8f2b84fc0d333384791d41a656e5f9889522285a0c476a6264b58894737135475329996a6709941adc8f83ecbe268d9351371d99a9d4a1472923699cf4899314a636fd04fa553225f1353853d96672d8384d56b1925b111324fda31d2564dd3f8c9358fc0c9aa5a4b47915a4d9d4a58eccc8ea5a12f96c1cb71304dad66a2641374fa29f63b0b4bbc42d4a5112a7034a5d6a4bd4b0925f190f188842c4612c59e88f13e19d274d94e24e8f2fcc4419264f878a226724f0153a9421301938ad2169315785abc93a7cce4448dc650153a249381e53f52c44408f29fc65e214624e5f2725e9fc6612979a88f0d20934d86d54d1eb52553f310ab3491e49d3e24c6927cce254318d2b553a245951e15a4f9568f3a8af27d2ac12228caca29b0914da9c642dc4cd22253e335330c53ea4d1397a5e5afb)
(br 133
(k 9 15 0x5b932f106525df646d6b250b79d94b4fdf6445013c56a16ec12acb52660e6559e4c187a373192a94879561a335788688b34cbc44dc772dcf24b9f646d572598825cf649a225ba0cab3c4254a578bee8aaf16e4b87dca64a869e31312e2b452a256e2a31b9b88f2ad1b047ade268dd2c39cdd6a4dc4bc4df61024796a2048f4186095caf55d1c418ab57cdc26d0a2bd1258902214979947560a5c3c8ab3051234502b78c8953048918224d12af112a516e294b7558814b87725cca08f9b85b9cca555c44f30f0e615e4da5d02113312045292e598ab44c44f223c772ca9732bec688b116e4ba0583190ce3b8695b92e445662250152ad64b09126528895b92e6882649524d5e4f8ee5b9e440a5e1e4dc2054a7712540a5df6167252334520e263353bc6d0d5a9290974a9670d081294974d8b5599194dc3d94a5999c529dc974acd5e2cd0ee27e9b5b87d4b93723c3ba0429502b716240a5e1223c5295c529dc84865344932255e4d8811cd4ab70935793e27cee2256e444572dc77529e4528fa1f536294f211f370c32957862cde1297878a510f44b444b88952c255616e9b13626e6a990931d52e7d27e9ab442b49b4ca95e31d)
(k 8 14 0x2944b94af116a4c49741c589f64b96b093e84b68efb3c446e62938989668f4368e83ad5361cc879f65ac6cf1528424f30f1419ba0ef121e44de34757a4c0befb20eb5478b5163a384ad4d66fb3991b424f11668484b6a68f1671b98ad5362549712efb166f1578fb0a9c25f6731f65ac6cf152a7c2be1e25a92c3cb58484356a58d2f2d3c626262879e24c5095aa6c78a9606b712a254f623a97a9ca6add1209bc2512c52825891250d134ba555e04aa6e579a853c0d0992d4c87a3612b5bd8c46e13379a84ed4f0392d048485bc24a7b19310ef1b18b099bcbc37a122368953c754aab)))
(br 89
(br 133
(k 9 16 0x1f7191063ed4f4f8f11137bbec13f1b98ad62227e57856c4ccd7bbec0f7a3c44f152847bde261e33b5787112a38bc59ab58c881cc60246c89a2e8dd0420cab52d37a3a02b5236bf12e89bec214b14f8af28cc13ecbf08123ccd57a06194815195739a0c304e681aae8f1984cd43357e7891313578ae478b362e3c5134c84d6333346c9aa3688d151323291834869428e2f19ab356b0d1f61f6697b897156515f65abdc5f96e4b8bf2ae062acbf8d91b28e6725c4eade1f314d89c8b52fe8f4528e8d830a4d1187cc55e2d48ca0c445ef470ab28c3c46d562668da060cf1b9da256b0152826e96b509b7bbecbf05119d831904bd36977d89a9ccaf21ca3a6d6a46ca6cdd7f0115da98a7a8f31b28611e49716a4ba3c4455e26c9e4ba74ab15628a32274f20a3115a9ce9b0f848bf267471412fcc29f17e46d6b39079309021cc254f3291271b276630f1f626d2e1c48da82895a88da24812757f0166c9428e122644987919cf74389b5bccc8ba662c49f925516668184c652e0a54389b26f090a5a0c5cff1b09d4453653c216829b3088dd062e0e73784bdd564dc205464955e66bdc2153626d2e24c9d264815789d205473304cc450a20e7ba15365787926c9d15e9328d9b1b5f87f0a5578fe4ea243fab42c48184c646687f5288c9cd6e11e853344f93273258535c89327cc224b5d04ccfd695750e85889e44c9022044d95e932dd114eafc22e49a2230a1d0a4244d984fe14b17102496230939aac1725349a4620426e82615b92510a62a4a1ce133788a5e1e26ca309b21d0a971ee21d0217243c3c43c6cf7498a325c8f1ee85266799a873232434cc2aca71b52c5c5187b9966a3dd0a4d55e528af10abf4da65e31d)
(br 139
(k 9 14 0x1fb2704292a7328c879eea59fde24b89ea5b0f3dd56b90fd9c878c9cf74f9270972d67af78086716e4f96c504f2435e27b87b344d55624678c3506464b53c47baae721572d1ef1914a29632f18e8a32bc9714a2963af11394d52d7baad5b1316a21a9ea161e0aba0bf415a4aa7d5735398494e63fc0480ad47ea4b0f26af15292d4353d21a27e5a9abc4398feab5c94b424a59e44053949afc80a724e5261e4a54fad415a9596a6af1578b53c442883cc56a10a4ac35e29f0a0a15255f9254f56b0116a4a94a09ea4b4134a9cde0ce57d05261125f8852967b4121af14f892d04bf3c4f70f6683990a669bc2150e5799a930cda0a9443893a4d5e28c57a4d9abf05cce4fe1ee872950a2833520287a82a539aac1568740887498bf9a8432ad4af18ec6c568ad7b8f14042032733c6c789294950a494e70f0f14064ef70f61e3274fa8d4a25a2264a14a4abc66a9f1297e9112629396a4b0f092d0478cd64e4d663015781952a27c9762cb44fa03355c84648d91e40c96830f04bd04b52fe4a14a5125eb59ec059afb)
(k 9 15 0x2b51d4bc969ef19106b52122d4ad24a96c75eeab23af1029d734b4b91d788194c52949b8ea642157252a9c13e9b86ad64e23a9b1e2a50f2968a52154eb9878ad28a9b294b91363c442aad4e26c39936ab92c75ef2305fced3e3d8b4cbd563c456aac4ee6e55c250e2644065e4fad487c9455c253643c9793ea2ad44fbc49287b94e851fe8229cb597aad4a1e21e48555a9d730315baaa3a87a022b71d08ea153657afc499ef0f4c8a510a202855c91d52aac8ebc4968f18ec3d4e29d1d23b3709f9aa3abf054d0b3d8ec3e12404a2a621e55e8494a9f5ac6c51e068d9ee3de5a46c49bdd2d569254b4ad10343e8f314d840ccf4725ef7147558a721f4707997bdd3e730428e72f7b92f496064f636147a9c961e8784891a5ea710153c6d0f24a3c63648c328f32f1473ca7e066713f27e46a313d4965e2b626f752849c0d1b4049f0f74f94627d2f2d5c84b61e871ec87a369da7d5efb)))
(br 95
(br 133
(k 9 16 0x84c0d0e0fe8d5c846d12424f68357aaca2a367f90f2127f1299989d4ce3a4949bc3c7dcce129743883bdc8ea749a9453e91d849fc1f63a1ee84ab50a975c89f274438792756f031fc0bf234fbdc5a89d24b098783c56a4b7ba5d9a4dd4514599cc4ad9373de8a24b0f98856d152f431338b862ccd2e0ada2d35ee7b044a1c4d63b1798c6c8ea8b0757a4c186521e291cfc9887b438ce4b96e19e470f246f72627b94183c6c0f6af1fe67a396e2dd193c5ee2dd2f338e9230f742a64788854c92930ccc83a36978cd91ad61a2d5032067f0f633abc3d91d46d1291bdc808f7405f6848531ee18e669f99cb75aa5e6a4cc438ce2756f0f16f030ce3dbdc24e368190f4ce8e5bcc48d96e13b0f16f0323a98c6cce0cf1b5148dc75ef2321e13a63338f69789d2056e9792a6c78a121e3315784cc0d2307934a12977f83da049722e2b484c052e855c845d2948e9eb9080c8e66ff8689d2bc9892e4093780c264a4a41f5418c87d94d14215e23c5721ec9740cd40cf233293a25d0325668888a2a6e820fa9778bdc7b9173d8d183c6c17c7b96e9b9194f2bc5ba6cf60fab93fc9b4bccc20442ae4ff4bc263aa3)
(k 9 13 0x8e91d50573231fa8099a4c4f62be0f1726a4c5fa8ea02042d9545379a43f6624b6028d27d1d83bfc539ee2bca38b89a9ccaf073849093455f111261358bd6ce71d042a9cd139bfd1214e879257ba6c7b8855391b43cf78bae48b89351bfe46ab0ab569354965613e53cd5722034f13e978b54492f3513e8489d43d0198c95362ab1b4647ea6c16b2b26eaaa7e228c97c868792b52b88853cd4b58ca2428cd64d45a8fb194265625f550b58ca132b4da5c106a72d45593609daabf506d18c8b186c8dff031462b492a630f1fb01498fd080a4d5e4b88525d47355c846e6278c3c7ec043f4ea24c7b80a8d9a0894ec0d0f46c50ca35592b46d0f49abc3d92e1ecea27c579ec97a2839926af13ea310a979aae49590f257039d90f28e8e40c9797c26222b49f0ad84cbc84a6c203232028939c6c24d12af02030997c9c97ccd269713346884c9d3e1a44264e9f4b88da5b0191a8dfefb))
(br 133
(k 9 13 0xff424cd314474cab921a80a121a2b58c94578abc334b525e322b4b9788b991bdc8ca1a345198497266c0caa829a5d8a2bccd4264b0f1ee4d4688a56095e838c89d099aa994a51823065325878d12649d1a2af78846902a29453ac748689991d89c668a7d0ad9aa3a87c246085340881304fa2947ba0433a029d918814a488a761f254b81d52e2943aa3c65a293323288c0dfe14b192470178cd4878754b8a523c81d0511a2931305010e3114ec948195e1829f12e60a0e970d5aa6c929253e9320ca996286529427e8a7d5c899c753523ad13151a2049723446903091064b9f44091ad18c852c943fe6a1d49d9292386a6d6a14a99202b51358bae452b1498891994a58eb45e2a315e4d44b91278c75ee12ec5086a5878af1063aa2240e029b09720d014dc356a2bc14b0f57c75a2344609314ea6c529414491e1d418682276471d4dbdc3c93a1076350d5e0ea9d4d8a514ad112e4ea6e3b0f929370ea809039595b4101a9cd0656c644489ba32a09cd4a4dc2054a3ad052f1d0a325680abc979b8d18c8499e46125c4195350d1254d367387c9612ab)
(k 8 13 0xff0689d4ad20dff4b1fe45d72a314a0c58ba5d728ec3c56a2245d7226c4dc94a78ebdc2d5ee3c4789fe8308d41a22b55782d65a872741ad5b96891c75ef114b8b189da5a1e972123fc1867f1141a1e11252b463aaf25a25e6a8e8b92b6462828f608ad0a99cc9796a7e496471d88bdd56314b944499bfc559e25c85abfd367529655a56424f1888a716a26de3337fa0c444814d9a23de4626e323dca0ae4d155875266a578c75471321225d722267b226849732b5193114120e5656c2492a125a9a21e54ea52e556234f124a9d1a2849013de4a970834ae260ea55cfc80a766284ad5363c484c65230b58ccac95a8c8684c4c19ac24d18c868a5c9d78919305091830d5aa6c4d9064ae120978fbf5a253aadff03)))))
(br 95
(br 125
(br 127
(k 9 15 0x2d4539cc53a02af0c618e6629cafa98af9acc4a995f0710b1ce562670125b0fa98b91d4968b51d667010a796c3cc69712713ea739831c052f2310a29d122261e2670157aac4d4634b88909a53a0287a5c96a1e63a9895c2453cb444a0f1b43e8617c808414ce6353a2485882a6a85aaf0112f4d6027526a43972ad31a5c56c1e6617335054cd6af0115a4b50580c6e468b09f232b113e4d50580cbc4c65b0f0719a8a7448ad406471b3984d54ead4042b466c064644c6c44c3c56c1d1615a80cd453a028915b075781d484ab65e4fcd45894f19056a0333203279ac2c5c8af4252d5690f1730129a34578be5390980b152e9312795a021099ac9d3e2b4524b993a7c236a262a6a8584167a9a9a64f019181a68aa4834c15732b2b4486969394b49d493e885927272f9729f8388ccad170751239ac04c66922293a5a84a42335091a6028d1492e45c89198cd3019ac2c849492e5019689342d49404b993a7d2ea3)
(br 130
(k 7 10 0x3390b4ba4b0912785956af05199e4645d2308184a4f0b4b88b24ca383ae424d238d853c8ce625ca312e53c0c1cca7978a31ce8f1b0b348e364ec9e1222ca30a98da0693c8c8da4f0711a42d273ea5d729f0b348c48e7f1b10b59abe4e2473346c9190b51cfc24d2e91c9d7301)
(k 9 13 0x879c48da1ea74049fa0687c94878f183862c3d0e2667b18a98a8ab328a3155a9397862a4b0f40556af0a75a95b29c8794f2d6282acbe1cc9f53cbe6a27c55c3e4b0913ba192f4d92f5487b3a8ad27e8a43c7ba7c5595f4f9332473f43cf6a909d3290f4050a43d03206f73aa6e4a11b978a39f9ec126652165e979aae411c712a499aa62e67e9ba291b156f79a925958ab0a73d926b52a7258781ece296ad43d881a1481a9843ea67b54c9602cd14655931498ab2cc62a4e988b2938786529cc55684c6372524e58d3f5580e25559a6459a05e335808fd13e939fa28cab0ea7b2464b8da9f54c9449ce62b53f06d5693f034584692701126ad5789f9ec3dab49f1fa934b9010e2549d44bab49f51cd5722aca3166558f151cb4fd24e8d9ee4991b0f659bdd572b0fd4948555927464fd49c3c11a54c6d6a282a9aa64a10a46d13417ec059b171463f52513a78c052e1474e9572587849a752925227de2146f180cd4408b34ec964e31545157350f755895bde8b258485252b3164ea2a4c8b9ee514f193832acd5a22eab2969f82aa4e4ef180cd42a6b324e1e2ae032557812691c9eab3112b49a8e28c8b25e47451470a34fc9c93c5e623de4624c9f10a84a4f014bc949fa2e5195e24c9193ea39393349c4087b468aa9e2a342c049f1174bd161274f21d2742ab52f355c88c8ab9abdc9a9faa326a51493cd572123a2bdd2792cac2acb99889354e4b0f262274ab21f5392c059b0b)))
(br 133
(k 9 15 0x13711d27d2623d3751c94a695b4de4622c45a255611d4266f235185163a93246a33ebfc44832a9a22e0f1d0b5a6a0e5926a83ab52610278c74ad24ea288b8ec1d462b41e29956d148795b092122b5161c45f26ea09e335223254cc7566af1277e83acce1a18481a2a1222e3a068db61b272da4e5297e84851944db66aff0ea959164cd1413eff9ac24a29fe43495bc53212c9f45c74be46493895c8dfefd1e24d454994f14c923246a913e853c5171d3885b94d21aa2ddcea4fc9c4f8692ae1f09146598ab5151b9183a8cab32372358823c7b14ed214eab0d88c764a9b15628a9d59899a4681a6c9309f789023c4813453ab32f93547511111a2878a6cab9ac64e22ac3f92e558448ee2fa153eb32862989a9c453598b09d535a684750a9a9d42fa7e46939b8932cc599564ad370f06340c4ec8d3613723558811a29d26d66670b32ac8d9569ba08792147d888b368a7e4acd23a15b2920f0d08b9c923a49e2a0c750a09748e3a8baa8a322c4d909519165f0752b6664cd460ea854d917070519f45ba2e3a26c49ab50a97a2842a8c49c3c9f075498755195627d0316f2b2ac50656a3b18631169f40c5196f2b4dc8e4ab9)
(k 8 13 0x8e9012b51d5799a3353e5bacc578cd59aac4948491b8ea6c24ab74e94147536136854fb356615239ae4424a7495218ea6c9e89fa289b92b355723125849255c99a504b9091cf56a92b36024950912392ae4504b59ea4a10a9b83966cd4fc0c1cc9a9724f53513f2513e496767b66c8d562024fae42d52580b36064d424e3a2048923c939fa49cf19aa648e95a8ca4e56af0b74b84663a752dd3a4d4852755623255a14b74fb35671723a474e613f351552349f9aa6c22e6a5a98b4d2561f4b9518a2a124acd3354592b4da5e06464569094fcd4931099aa6c848ad26e9f4ae4280a3aa30a34283f62e84a153e314fd24280cd51a0714590afd58842a9c5250b0907158935808a92ab3590a2e3a27c4593d4d50a692024d6431d44aae46ff)))
(k 0 0 0x0))))))
(br 91
(br 130
(br 117
(br 134
(br 90
(k 8 15 0x116ac843afc53aecd72a9517aa24791426d05da84ee459f426cbe34d1e2857e8788f35c7fb2c54942bfbb9d4306721591f59711306563c4c187843d964d97e8b0aa3e9de0226ca704cc8cd644e8e771a689a068b6ba342ed360513ba0e9faed1e3c4284eb3907793c057e24e45c04c16bc2c21e6ba74fa17f3f21ed35488b9f52b11340cfb0f45ac418269a3e4e2642fceaa11c6b226ca735c8f12349d3647932790d34793617d7e48dae75a2899234699c5ea067509d43c88ba4685b5da6510ce1170348d7e2fcd769ac4fa9f)
(br 78
(k 9 15 0x94ccc9920f470bf488bf32d032b1e26086590353cf5021a6913c4c13bc3c5990f3983bc96066089dc949fc8de234c733c50340b5c488b9116cb29e1e0de7722e021dc819e237a2dae45c8b21e1de2e3ed2c9b3a81f61ecb1a6399e281a4ed7409ec2fd221114a64e775c8a91dd32202879af3f2a417234cab278091348e1e771af035381bca95c85965cac699970f17289902d78b84d94e911e2b924d168d24a49c496062ce4ebf489250772ce4b278090311e1dcb33797f276bc2c29dfe52d3750e1e99869a9e4e27e87a4eb320e87a4ea70730eea32ce4ebf48859a9d1724e53a66bf508b8ccd0b35c1de66ff17e08a775385fa9cb214e5f9aed337877204f72780893acca708b29e7ed708f9383ba64a72769ea2e1ecb26650e1e29c599be4ebf7889288a770ee599bc40a9c1fe81538bf3fe667322e2cc81538b3204df2760c744a6762e4cb116564ad2724e95946a192b49e06bf4c848e92bf0eab926469840c8cb95f9f69e167072530f40c2762e88a731ee062766f0f34b598388f22d8e73b69c9c3c839a0499268cb112d7228d30de3c9324a4792e9ce9f235383043bd469678c8d030b64b9a64acd7378859599d9bd7f271965f8bf0fa772e6470f92896a46f11661cd0223cb946b045987925e46cb0fa1fd0b599964747348c8eced4ed38ba7c548bf4f90341c6592e48d035fbfc5f891d3e7a469730f4588d103658a48be7559afd32172bf08b5fa44a39ff2b1275fa331d9988e889b4d225cacc4cd498e93e5261ecb0d33e84fcfad34f83fb4c6f59b5e2eb1)
(k 8 13 0x1a68114e206a75fa8445d9624627ce681a44a922d7eb107799a0640cfe5189f2bd962fd3f10f7a9232d2bc9c9965f89153b4c8b94e29d226d0ff43d9629d7e8b5884dea280a64a71519b839cce0227ea340d4e5522c7a87740d172a9164cd5ecb0fa4cd015f9176592743c8ea1e5309f93a1f5b53b4d521cc57a4c2a4b19cb4c9ca022be564fc69cad522bc20ed35495e6f3bccc3f8f25493f21ea912280a0e879dda6a715e3c4af6b92b2566bc1ca91228891335de27769c5c2c67240c8ba0339272f12a86b8e6819272b4a6ba25cf196a2d7213681136771133b9ae2271d4787727d7317071475361cd034e49b5ca2d828d)))
(br 129
(br 78
(k 9 14 0xf597b2c899179e829dff558c92f929252044c8b326ca7409e49ba266f12989a358a46497c94929234c894a225946d557e912321fe465045f996b111e314de7b938234b90df29aec4d252825964a0febfaec44a29452df11496ba197119ec265e0cb458589656b1908b18e665042cd75971123288c25ff2b11e56d255992753884cad232220e76f9292585cbc10d0b9288153c9d7e48c1f6222869ec46123c64b2f0fa48c7b53c9c52e7a4f68f1765a7c9585cc4c53a6e2e627270b7a94b9c68296decb2e6bb2ba09614449b97265cbc9381f5975d95d0423e6e22c735f8389dc631b596b50f691a9c5987117246a845293e810f63191eb165c5e7a0e3494f453947524ef6b2569ed042352226ca74092f0fa5ccac2b91a5887d85cdd7e27cb9102a5059589027d65d76521dcf1305110813c5967b0bf78949576521975d8885f9967f24c5997e1fc5965dbea32f0f10fa398b36f6597e2a573410f16597e9f09b5fc2e4b0f07fb79269da16172b0d7c5a89e8ef6f2e6830f07f24e6f199593f0819ba7f1917232d3e5a89fa7d4f3d9183d93ea711a0db612053e58c5c1b4812769f53a2f1913e1bd024f5138bd064e0db7d4f4a197d554da4654340885afe92234812c67b6b0b24f5034114e93a6e0df5f8992b4f56b4ee1e17f3785d76520ee2cbc4c1204172f12c8bf40d049fade1bd1621e37dbcda409ec938b516cf11be2e9f24e5c9275fc2e4ad7)
(k 9 14 0x9f2c432c9f0cb7fa6f41449091ae8b30502a516627d4e4788b1e4993b850d04c19e83fd3ea707745b2cbf0e23d8f52fcd78593e8f13e2ecd727cf33d5a8992944092b3d8812965f3d629745f8bf4fc8b788bf32ca726dfe2168ca564d21678c944f93785bd51e27cbb1835910b9b9e2f5ae8ff0c1879774110f5f9965dcbc5f88b539364245d47a7cb19e856e568990b9ba3c899fe9b26e4dcaac65fea70ee3c4ff4d87b53aec4f65e22d62444770f2329433d7fb2d4a136890146bb2924af13fd3653a444dcff2cc85a3ca74889b23d821227778a958a6d08126c732ed4232c35e469388b9ba52bf5887fa6c7fa9c40972d71fe1fe7ba08458f2572ee5e534f54f962cb5287922c3a88b879095f9cc1dc1e6c6136bb9f986820da549ec9f888a925687a2d628f0ae22d624f84de1e22e5657658cb1972b163375dbfd6a0794fd0926e3fca736d44a257532910bb9f8973391681629f4256b93b8879b49f4790b43c949337f9732b21f134d849cdcb923c5ca6c3c4da19c9140c4c3fd2226c94a2e1ea762845ae49489b1cc8b5cd0c19cc19497327246a18488cea78cbfc53a870f2527f933424e25ccac509522a54609153a6681266a9558771f4ae99499964ae848d74e22a4fa43d4e6145cdd7e2a43f87b5455255172173413f99c369024f9e43fcce4bcaebfe564bd174f96d5853d50caea832b4de1e8b658b53042d4b229d023688b226c1aeca46094a2127324cda2fd1737116f122e2569f8494e4ad3545ae5ae8d))
(br 139
(k 9 16 0x22c24d5e1e4734f889bc5168d1664b4e61bcb3938a4889d04b32d06fa4a832578a744693a0e636a949d47846ae5ae2754e41ca714e9d08d49a3c0e72b41d1ab94f8a30e69d1131ae9346a3c44cd70e70746ae444e3a28cab4ea9d021026f055474b937c9c475562e48492b939b53308fb7c74de7359b04788811dc7313f273c53a42d1d23af127a4ad1d1628e9941cc9f4086553c9f1cd633da48959276bd052d4762651d0b1236f0894fbc64a9d598a52348988d4749f52bc42048d6ba1e41d1915239cf4f18e8d73c41ccfe2058249c736bcf42cd1d93c653e9d5386b90b2c4fa8b1ae1940ff39579de262be5629e53e7259139489ae8127295aa60e8d2568789fbc5ae0d737a2c8384b4cab11d692789fd6643d2b54a7572d316a4682863a22d62a5133a088f58ad4878ca23caf548d743caf40a366e232b50b15a8a94651b237f827d2e1f516a512b9993357a35721feb09338488d0ff40d04b2266732a447c9d632b15e7fc74408b154895a7a8d2c6464ad4b56d2f474b15992b69c3c23c69c3ce624c4f6c28193b5c4b92725d6627b2727a8ca349791817c633ed85a69f4eb2c264a53b9962451e4e91314a46a9d561d420e89ce4a748a35721dc8f06d4893744d1b3943de229d070f72b32c4ac9146c8c1225f2e60e6588e9e54e9309715661139339228d9b8339235d4b5724e49178c4d0212e8121eab09740ae49d21ef1132528a527b5b4e55625d721024ca5d2224e4bc3c914ecbc4b8913693b0b0f24b8ca25d021bc37c9c974e88a92e81112c155c7566c5)
(br 89
(k 9 17 0x22ccb282588a4a5645c3d0249c7348b4c22c47a665e24ad385893a9c50a023790145cbc5261f419e9749b92f49c48839cbe2293839c3d279eca493bc5a66d11644ca71414261e83d24899972b12729e529104d408ca22ca794ac493bc5a71d12b83895c1c95c9c4ad49574ba968a536c3e8224448a6445922292a5a45324d172529325d1025290922d226d97880a641175d489b616404c114e5253257652910918793749e56264a79fa063ac524a4bee21c4771fc8e9beba25ed34089bc2c80c4d4b23a4091d37c941150b1b4812c57e1dc8f698813789f35e96990796b8d31126f8e93ea7939132172913e53a832724e42ca0c9d7f1d0a08bfb4a064e87c95e240447916505255fc750f548a5a654129c6b854cfd098e8d792c2c8e86f4fdae34c5c9bca906f259729797c4c5c858a175d25c4594ef1949472125ca5e5a026a2d635d2de2c4a71befea5d044b8b7d0ce7098e85ca5ca93c4ad95b50edf2f42e4b0fa481a6991be8a84cbc0bb018e9119796140497c453212f2d5145ca274ba0a67070fe08b5d2961febb2f399090bab94b888c9434d4a5cd04b154c3c47a820819d8b94fc94204be0aa7f228b9a5d04de1bd4b11eb14cc9e569d)
(k 9 13 0x4258222d09116aea12731ae45a12935ca34928cb2e61223cff0f23eae4c61e50913647b04e6518ada3da6a5142174e2247493e89b2847d17e710e35d9481e4ba369829310f4bd26d34789311ebb2fdfeb50c6518d7698919a6bf1618489387b2d2e1a68f246d707124681a296f51ca4bfe1257497dbd5b87afce62fc5f98c5c8929724516a595fa8c932b6a386b9f526d393a744d9273fd9610b225a66f6b82d9ea29f273fe9b235387fa9c4cafc69a3d6a2e42e4e669b5c7890935d732310b69a5278973271098c8bf2e4cb29e46ff46cd432d4a177370bb5abfcda172a744c5ca264dc9f34e4e48dfecb17293a6e7fafd1a0b589a3c1b47d5aa9c4e8489172f8390f47485a5e8ec1d1e24649d2378a3483a1e9d53b4c11648c8e6e3c56a24e53c99cf646b92328591d999192171d518329728b2ae47374684594f1d49533111405324764a2c50f27d0145c8c99a4a496024051e4750f5393e43c3bc7516d34eafe7e32cb511e49d965f9f42d51e11a8b2bd961234cd168d5fcdc5f85aa4caf16a46a2d96ff0af22a87a665fa2d1ab909f5050108b65ac4fa1f4aea66a0a3572d320225f11505724054105f3e9332707d1a6a5a0a4a9bc3cff6582e54545a666328a166667308f1173fb791948e8ad35fa7656a9)))))
(br 105
(br 82
(br 129
(k 8 14 0x1253d5090fa3aae4a4884dbd299288b5cacc9d822557094ee86a712b4f6121a3237ab2c658be47845accd13f895a3c47b2e8e539771325e8593a495e28497213f3b539963c54789c5c94a863455d2e4832168f958cb08332c8f9e9732b1565cc95ea24ab911b2989c3c418f11733d1b41bcf69d5990f1024ea7d960af2b147898b5ad9ecad8b5a39a2cb0b9516570b4789f13e91172b13444a61e2753ecb2ed4f27084927a0a0441ac444b45961cc9597c57d479ec249791b1306092278c2cf727478ab44d2725ef55393d3d4848fd45cad731f065cf63e29c8f10232d19369ee4e13e91166b19289d23e4c94e4652ba0a04d1a284e9bc85a7e8b2647e8b15067a830f64f881a0a168f1ea27d412c67aa70f69e88f46b46522743e94e8126a32e7a95a3e8b5c89cc5c89a3e891255063ef50f646b45e2d7)
(k 9 15 0x1613d64e6d234fd22a244584dac193cac978589032b93b2c116813e9274788106d93a3e6ad70a4ab665cec60a4f0b47c3c658a29732b9393f2832b26a8e972f18f839956cb222a092f44447d0656b98791352c4191b0b127a2cac504f64bd168591150656b983aa449e5e13c78a6444a9e7e1cc7aa136f1fa672a495ae44965e8ab5c53c9f35cda2667e1228f0de9d95c9e164cc99dac978b98ed2c9ca3a41939475730b25e42e524ce46244b18ed2449d0650447a647ea2e261fa8b5ccae0e2c44888b40ce488963151415caa42c3151237aa0e732a50225e918a742676859cca94893d116b90a945a75634911145a4a081b0cf6121b42c9529d3f6824f9092c284a444e9fb4185844d3a5ca2d632b87acc1f62a2829fa351d78847c2489c5439c7cd723e1f656554d747653272264763ef185850617271276ba5649e3b452ba4762a27f0b93ca4369ae35d1af18391547d270fa0facb9ecac539124ac54cbc659ecba2cc1345959cf63a44c732a51aab14e4782ce775d398d74762a2ce4f2987b4443c85ce513408814493d474d712758c951359893a049f08127e4ed70d758845b5c4093f27b0c3d9635c35d028d474127b0cf6769f538204d187b2c2728ac2d0268b5c43d6f4ce5e4f4910fed18e86ba57610fe424be9123ad185acc50e76205ae1ae813451a14120a04d18ea9d5615da09e49d11a28695c3cd7888831944e965821642c9f44e9d5628b11a23622a916119453d5653c53d173b598ab22dae65cf45891b2b8788e9ae8b1ae7b8391d47c8aa6658673071418e8299bc4197e9b2b85a05722722ccd18ec4c506262067307246224b313f8fa2cd189b5de317))
(br 90
(k 8 12 0x479564ec0ca921e23556d1112809761a28d2c61f0d0b1234a329e1a2a51e2c53a7d05fa7e0621ed1068c7e9a60c0d1e11ad155c245893e4ad0f27da2af15213e46c3cc186803ecfcda8f30913410a74eb060610f86a2447a1a7d20621b2b838ac93f56e7aa8c3444aae1e8d68bd45587d275294f83ea7c4687aa353e4cca41448d1f53e4d46d4ca3c0fa6d588f560a760627c29c7346ca48788d81a168f11e44891c249f9130f46aada2224a320642cfa9f03b9c53a5193e7518268a0e0e22b94ed11829f9390130455b461e304d181a344f8774e91a0ee9d2169f3eac61ad7)
(br 78
(br 129
(k 8 12 0xeeb345c306163d84f95158a166d5f87b56d0b59c9436966a703dcfcfa14e1fe2eb348c4c5388988fcfcee75244f64b88b22e539748b8a0c3d17459d56645ca722c929167560ae497a3e30481a08f1164246ba6d1e2609d64a44c4893e4ba46bf32c43d2748acd321032f23497a8246c3c459969f53bd4495174f9021f4a732c45cfcda13f92a3c5ae7e45ae438a824fc9f27e6d5884fe3f3d13fa0c9d027d3d90b1328bb2c409ec8593d8fa2c22d1f0f72740d05121b45cc5c929bca713d23522495ea47d728b608a72de6f1414594e2828b1ec3fac64b3f14ea090b2c64b0f1599e8910feb992c5c42cee29d174f892c2cde494505026f3dc9d66d7)
(k 9 15 0x24e225e2810a4a731722f3f3b8c108978cfd170d07f78a4e29c9922e7e13d2797acc47e0247d722e57e35c4ca823064b270f52bcb993aa6563d4b91322e49195c9c95a4ed75988ecfc5ccbc5c8b348ccc5f94d959664cc6ba043dac4fa0894f9669112e59c04c12c64b278681632548c9c3ea3a2c327a6b2ca783b97c7f8987724a5f93acc4fcee4fd5240435afd2b22d2e6083f974939d566b9296206720ee44c34c10794f91d264deb393b5e2f0b0ea44d1d23b0b8092744d0b075458a985ae47a897a462622691a2d0b2834b8ed25664cd13116b3080cccf622691ce516b963853c9c116b952e5e4cc2e55b3ec9e17394761a22c9cd2c9cc2c217395ca020f685ce52d48c4c206725251396c762e07f599cc59c9c3ec4caf282f5166548589824b1530b998978ff138b886ce44b9536323e7e9ccafa5f1345ae65617289cb539226f114b39a2678a044082e696f18b8acd2c8fa5ef145c340f61ed632d25685ce4f13f88b881a4d2ca0cacde4c8f144d2b0de97d2ca4c2d16b36bc1c44cfa205ea18e7b2cd722773f2569dc3458acdae2bc4f4f660b5c448fa4754e1ec5c5831d3bc347a95e9f1823057265b1c8ea261ec6f0de776b87f1dc6f0fe479d572b314e18e7d898224fa53a05ea18e7b21a4ad8ec10ba10d9da2ceab35c88e87b3ea041828b9dc34b36b93e721ae44a47170cb23cf622ca78388144c342c62642cb121759286a09631d6b8990ee817a8911d4194de1bd16b15cacce641ccb2cc638a0c2d672b07b5c8b1928890b1639ecfa204b353c3450d9635d1235ccb9198224567179381627d86c4c6387d22596af0cb2cca740bd45c55b80a221c48f59ae5530f))
(k 9 15 0x20f450d183a0628ad114e81868d163aa48389718f078e863c747d087ca60e9189881ca4ab27e81a0ef17a8ab20f2913f89a0ef16b829e2684c0c85a3a65883a454f0d15ec710d3e8c727e83a1a63a1e3a84b440659b54ef18187714642c7748c5ca78691d1470d68b5d6220e8308385afc81a0e78a9c658cb3d82457e56da30d858831a30d83c74406568792b42e0e43486c2d96af19620f0f689012451d78868a1c3e91e68c2e1b1310da794e32ca77890f11f4b55187c348792d4ad2f83b1c8fa0683bc5a2f55488344c11d55c4da287107418d1041c2e4f0d5fa4421ad1519090d194a1b0b4fb5d823045599695c3c3dc1c454246728ac1d5e30515558cb2fd2f0b12e43d079994e1830f41c41c979cc2e2e1174ce16af182ab29cef0d12e425564554f03216838589ee1e41c83a9c4551f6b982ab25e2e2ac5fa5c91a9e068b1964b88b8391509395c1d5ec72269594d8b899a2e912ab015064e23ea7cfd1778a2a27a88c8c6388997f3350435d3e7e53cbf8b9ee1e5049ec5e064ac639339f880dad138b9ec536665362ea0c2ca78872174f9f90f1be268b83aa5728d))))
(br 107
(br 129
(br 78
(k 8 13 0x3d93e24a84c2d7f230bf8b8a12fe12c11125292b0ea38a7c81608ff16b1f16a9f204f6a30469b5093894e0bf1bd3b589b43057e8192a6c93a3e4f62e2348591a8110f958369033d8f82d47d2dd7c36841408fb0f939ee9a0b636ad446a054a2647f8feb124af107f588a545d1a286aa6d0fe49509aaa042da7e46cb0911c51a11b3f3d92b29a9f8cb9ea831f4494a174750ee56e7a6f1721c4b94fa16bf136389728d60a2c8ba4a1eb2545cb629445d3f09053d2453ca52278a82b93c84249e7b24a848ea42517589fc5be164954142cb18b87b53c3d4221e566bf3d49c8922cde26491c243792622f4122eb13fcec0e28192a6c4f66e92a2c3b9094949993c2d7eb3)
(k 9 15 0x14142c51891b446d5da8484847aecf6b113e5051227c894c88b27c2127b4789f41a84992e88f26c47a850b13242536b118245a7cda0a28b0a29b28ca11060e2514d946d11169f1234d83db447f9b6123fc8f9fac4fa3441f4f68b0a36893e1ec6d58cfcc186ad42c9a232cb5a089158837a2d3e2ecc10fed10777f9e23449f2527fd067a8b2e8d123c2d5174fbfc929a2f116a5beee78865c45fe2ec2d6527fa6ccb5889c8c15aca61632c88a2d3f5d1a260850a9cb5345fe13745d16c14f8bb304659073714e6893f5abfd633d368a0962bb0b1216a0a0576670b98593e792968890b4089bc2da28b3e82e56636a8492a04c109b92bc4205766093f232ff27a928ff4de570f45d1741122518f226d824952b22b3747c8fc5d169f036a84a0a0576489372e51626c8b60c2dfaa507f42e1245d090798b83f97e8127e13155c8b16884353d918f6d1094d24791ff0968ad5360a5588dab519c529e59614a849235f8154f7514263e0ff2b0f691ca426d123dc367ed1519372e44f9374f4db0911e425fed112968a123450d41a6c4189bc250215c9bafc2bc7da2a36084d94ed11ec29d73151364de125cb0432cca1968134652444813048f96ad17f9e2282889643b8778bcd51f5ca95168d))
(k 9 14 0x8d4985ac566a0b65fa4c304e616a52a0c9357cd64f0b0a304e91ac1a588d2e49d14aab9fa2e26116608730e64fabc8b5ca34878c193a7414b431124e94a8187aae1611357c9c4694a273231cd3a14b7314e5c93a1731552d0d170f65c5c2570f658c113a60a4e160992d6172713a5a8939e29d65c3c1629b5aaee46116b9116c11274fcc13b8c145a7442d12608bb4fcc13bad6270d08d11ab5878ff43c879ff231365187fa847fa6c29e1e4f5fe8991ad57611ab50f14551657a943c50d3d96215652de31d5290d3c445c7c49e1b3f46a8c25f0d44886a247d5187d50aee2607752c5448e5206722d1aa555c3c86826e7360a3527271060fa86a6c9491ea15aaee16d108ebc6260fd9fc4d4642c85b4468a8e4e2ad0b29240840c2cf1689fc689022171d55972475e28b87913055a2e273f13f142b14bc6f89917424a11726f22ebf09297317434de7385c9ca4a1a14f4b3c4a59e3490f158c5c2e6970d919250deb90b649509278e72f1825cd045756f8493237ac6560b63f8f43f9164f22e7327648e92f16587f49c928f273116264b939cac1fc3a8e25ca2c9e1e437ae4e74985c3d3ab3))
(br 101
(br 129
(k 9 15 0x68aa44588f22c45a7cf6b11561f53e3c4ff4d89722c7d5c8f50fe3c92e7d4cb141ea4dc8e7a3c449de2f525e3dbfe9a44c225a2368faff3c90d176879f49783c6473d87bd41f5120da9b1f646ff4583e9270fb2fa684bda34d7faee12b50ce1a2b52a84f9f4f24341527d87c562615447d2b459f42d487a56d12a87919cfa890b5344aa5253d16b393ec8dfe45c8b5c8b12a4d11122d4d191954153518b89eaa5a26721e43d2f4b887c5cd191a2dea8d1621023ec3cf6496165c92b0fb0f27dfe1332745c93a4b0f13e4f48d87a25ea12c5a8fb0b0811f61e7b2561027d8793e2575921b451f4f6ff12f09a682d5362849f2c4faff0794fc2424e7524a8499d0f09716cbe9f4090f27de227d62f509f4e62e848b13e916b991817cb197a1e1024ca5e4ef51273f88a45ae5669d2724f899a2c4593af509da389d3a9771309db7a16172972753e4f577099788b1a25dc4c3468a4f5761033d2e49d4fc263e26e6708d5ca2c0b2b558a742828b5ca6e4dc409a28d0ee58a765313878992d49eb44504fa6899c468655d87d264d14bd444f89e9f5730905ca7c6d5086d27e2242517264a7409e4878a74f895c7c88a830f27d020dab558a764e56c5399c3c9412c53a4585aa7456d1faea9a7ea2cb2424d122ccf2b2462a41a323469628bad88b8fa0c458689ec3ba2ede2d4d11a28d29222e7ab108b95d06b61029d0adcdcb28b53c3c4e89591279235169f0fa4391622e824243e9e53e21c548da8322d6253440cf45399ca91127d3daedfea5)
(k 8 13 0x16abb43c4e91ac71768317613ac749c5ac3d272b0b5688c72a44ea2c1f64e87ad4d195d8c96a12a590d45e4e1278ba1a9d2d431aa61f4313e27411a7344cfa43c8b4b56aa9958add0c50c8ed6ce70f2be2e0fe87a34939760ab95cf61eb568a2454820e12af083938992d61ea90a956e1e8b08b4193ebb9584fa3b094e456e87270a72ad5ba1c3e2e23b432c620d5f270e64a55b05741cf65649d2f08b8ed6e8689c3da2a508093ea72d61a68a2e14a8b13a2e4a545a126893d07f3ecb5532b14e2a51622da21167d5ac34272a52185889d9ca94b62e4a545c5e1e10952a7c96a125acac5ac3426c9e9f56ad15d8991492a4fa1f4589e31d4c90f4e62e2568795445c747e9f5a28d1322e62e84a758f23))
(k 9 13 0xbe4265668a0c41b14264a4c248f90fad926d146a6c25a68a0d424cc99a6c830979585f26e0e9962aec107075084fe5aa14b8a32e44587d4ba6d3a1326089723ac168aac3e89712eb94593227f1d2464bc3da25751d14b43d228ea2c8e96d4351d87b45829b4689720c3051a6b1323045f46aac1a2834caec1831d4688d13a973e88e95b87a35a22032d41d329b62c4c5092e27c9b1f425e9b27cda26c7b27cfa911fe3f62684a658a314a12ac4265625709559dc42656306268f1fe7a97222e68c8ec6a89231192ae6e8f8934f51f95c561244cb923e47e5668c2582830ff44d823e87fc7d134c8791fec11eb1f12950583136888acbcff44c959473993e91c7e129b468ab0b93d9092e5832b0932ad831323c97895a3ec148e123ea6c4253649d170f2558919e4ab97c2423e5e55a652217497a4e7512f3a8f2455cacd3b03)))))
(br 127
(br 117
(br 98
(k 7 12 0x1e2935388d65c3d2b26614e8d2ac9749c74102a7040cf54e4cc869a0ae8da48a3448976815396b3d9485f8a79bc845a858d228d1265da054f190b5568da4dd2b46c266b0310191a2e11b358481773d559e2a5109a08ad3366a990ab24c732132ba083e965012b69a9aa3642334998991263a96499a065a97085c24518e6999b8506170929e8691aac4c923538539ce6625c7384afe3aef)
(br 102
(k 9 14 0x2ca74ad2ac4752145a3477a2e2fcb92b6421965fa4455ae42fcab96c461a11654cdc5fbbc9b9de6595b178e82fe1a8e8b90f15f95a55c74b28b0ef8e8ef116bf908972ac85a42bf86a66aa750ab4451656952222a084345afc41cbf88ab42665063a8b5faa4ea25cab09ba8e4286afd334520e484f1778ab474991e28b4788ba359640c48a028885990891bbd178ea343c917246ef8ebc490890c651d2c9213baad4ea50a929602506320cb29cbf81bc65209f539971709fa18539966d9ec0c9fa7a95aa6220ea2027727e5a2b4bb27e971186ad425c0ea56c5d26176ab81cdd1e21a529724855a9714a5cbc5de15238c6424e33172644cbc59612227c9152c644891d1dc9f4c91727f1927d3927b1d468ef11748a2c91a7d4af11194751a445194754a24288ab4a1c74eeab538a92b44695a2b4aa2b685ab4445533990d46478c2d464850b91d3c5491156cccea8b1228891d46a9c4ae2250d4b8e8750f28114f1186a657e4341debb27e32f10f23a91a3889f4ad7e2ecad5388f25a8b24cbb65c456b35)
(k 9 13 0x212752654218d2e55bbc4ccea4c88b4d53e08b3a933450752b69998d1735548a74ccab1457884cc84b191899404913c4b199a2c539351a475999cddebf136508a10eeab5389b29c509334b956ef5d839a468b29d1708498d3e77a8596a511114b4093250c757e196991015fc44b122e508406668b296995fc74ca0912c62e8d28488a5245903206b107751d2d3220277c748ed9440cb145d5666bf3a8a91624c92e55bbc8893222c993287326480a224b54540d3358a2cea20258c244b4e63ca9c96a8a4b509a192d42646819112c50199a2e6abf56c344450145c8094353cd53e46453893658891e4751f43987d499b577117784fb04ac89784c045da46958bb26e9387791c066a990776583bc2c9f508bf1370f27d832913e4b5de49d2b4ce020ea5724c96c059652c4d92d77996755dc4413f294d94e246ef0ea3ea2c27d4e7b07d539cd7e19c19c75459272b10345c3d9632c9b109388ea8f2527d5dac61ab5)))
(br 101
(br 82
(k 9 17 0xa93344ad9a19c9d26a8ba2dea23f177ec0c579ee8188893a09a9dd8a5b48c0d4e15229d9b3f3dc539177a8657ec0d1640cf7475a247454bf436a6a0ca51548398ca5190b345d9ee9fa86534fd282889114d6e2a6a52cd81d74152fd4589ca56fd57823e8b4092258bf6062048eaa48ea2def170819b67a2ec36ac4918e87bcac40aedfa5344f9174166c2442d5e93821a170309fcec8685abc54e4e2467e95bdd9ad141c643bc52e2e9f29642e4ed15792315384bbd7623248d769f176ef22e2ed4f037ea843f62e4747ea3aef8491d106cd6887ea3b13132a97b8235224ebd453bf41dd325389168b3606ab13e11a4fc5e0620c9f0e648647171320db114854f030e623c9155844abc95bdca190d0941b459a117a688b1b68283141819032a62e68a349594d29e065044191b4d8bc6439a268189d91c85ea22cbb116832824ad1348d16a929a94816d02549173d91c5c2ecb19483eca54e46429d03290839eac62e56c5d9f431956a727a4f6b629cf246a2e83037e8990a922e4689c849fa462ad3da1848aad4e18cab48eb62649f8a93baae16d114e24e0d6af54a0c73adc5e3b0f0ee27a8b23c8992b819dc4c952830bb779524dc6b9774b20d2345a264248420c3ba649aa28831066d1de7b031164784d19506a988854cf6022bc425132b1130f23288844abd273de6a1a4899ea0da243c08b879ef4d98aa421e8ca2c4e964a929a6d989312db2958c0c4ad0f2c9066b93d5d89d09920e965b4b28b81953210f7a69274e4ce4a5214187d2349f91240e634187b45eab5)
(br 90
(k 9 13 0x10d34449881a6c933e93a2070d344a93ac44549a20f26d22c95a72d11a2a981a3468a1a2748b19ad12a6221532d206578a941c35622068b10f78906d11ea788f741aa51a1a281bd4334719c9af3525a90a82242bb9aa6493a7a49d174266a44e5ab108ba18d725abb8985d9af0d1176bcd6061770d4b4a941c44db3f2422a65a484818679fb45ea3c5211eea9345039a92d11681a7f2108b27b0390d34242cd458cd42607354c8419773d176ef1763a84caedde1f5532d88a2495a1e2ed353684cc0dde2a487b4421ed1a0c0c8b86d81a6445d0f5490f68a06b17a9211112655e26576ef08d8886b9765f4c8834ac6bc5d62a996cc486880bc5270f5435a2548a945c3c419ae27422cb268ca5ea3461a4e52b35e6b034681de1b0f10d3a9060da18ca2549fdaf031068089b87a2c4d92d08390b342bc351654aed3240c9eaa49eb444ad1754cb426b4b5141fe7ea2b5e064a61e2a43ea2c6d5dc356323)
(br 98
(k 7 14 0x8b90221e918eb0940d360fe45d5e894fa0c40bc42063d9a43d94e814e87798f1d44aac578672bd3e27c9d3dc8e9234f86155b1c23b0f4b53f1ef2729a9fd2d0689abc21c0e2e08bc8e1e9f2460b5d34db1948d2287c0d4e8d025a738ea258e27d0314d2431d39b1e1e12120d3f0f1353c84fc85093fc0c1a450506cd558cd4688d8eb1c63aee4699)
(k 9 15 0xa10849d63255875879ec45d8e1d61e54853a1355938aaa6607230ca7888ea8502588849b4788a9509ec81916849032a458c36ca14309aac8cea34454886ac4a94590d12358a3aa98b89cc8c22c7f9fc748ed55a27511d78a4648d1340d4e31c9344d030b963c8e2e45d1d2168ea2e83112476627344d2368cd51afd078a048b94e68a366a17e91122ab2742fcfa68aa4ea2444ebc454a0c424a74e8d148aac5595268aaa4648b29c55b466a8d13211653a3453932f19a9b67e1d4990116d14ca0cea45c54b44cb1d08e8731550699788f740d7f3544854d143445ca7c9d9489d2a509152d18e91d43484a1a435a3554c9d455917156d129d2222c75548512a490c5ca702197ca963b451a22c3f8e24490703112475213450941b1c9eaed333591b344c83a896a462e7b58881916b112d22cf78e962a95f855a442fcf14f95255a044b68240d565f90308b91c85e2996689911635c9f4cc849494e484a0cc5330322e2660622c206830391afc6392340881a054e4caad3a2e4d11a2a91165491329cd1788a0ced4d28681c5e1e22f35242265e268c740f14e932f742e2681d04db3f242103174e889a06a745d523c50f68a244f887ac58e23a87d3c2c61e43e561630fa1c5d5245c3c58f1d11da1c3da221e9950454a4287b445361f1781cc486a3a4fa8245cd10aaa922e9d0b13362e6888bac55267058c354ea09fe1e14f3f27ea91fc8b9a267141539329d8184f9526b23aa09fc4f93514522a70b1309e21625154c3c246524c89d266824a4fd68a2f0345c8d1af5))))
(br 93
(br 119
(k 9 14 0x8eaac5888390b4ba663a6501cd12995089923a69226819ed5625a994bcd4446963469a9f89fb45091264fd073723a8990799cb5422671d7888b12b8ea5b4d4fd5644d3343484bf48991d4bc6999cb52e75141344ea089b44eaad2652e1d4459a244d338eab44ba0e40d0b9aa65e2cd0a74250648529252a711953cd5e20899abc42ae831312e4191684941898a6a828b29e07197e84cc2484c64404a184aac84a524c90955c2c485561333f78c4c3984da64244c626d336928de3338ea9484a264766623b334089f4753324240c4d32484fd47488a3b0925288a3ad11fa26451a96124761627f1d102fd89d048895a1a51d4c89989cb55614aa709194b45e2c5034ab4348db3d1f62214ba68ad25e85a266b210f24044cc85064d49ec8512a5669032222134d90a643a8fab18688392f2f50490caca0c4c559ae1536554c9f3a8909f44bab41cd366d348229d46989c465ab5)
(k 9 16 0x68ac4247292471d68a844b4ea3d4a940c264798eb45e22a4213232273f8eb454244c4c889a471d3f4ead155ab4688819568b1e21267555b455a2062424f63a8368bc41cc7920da2ab4cb34898f519b19418a5906cd4cde23355620c47d169abc4465063c453a84daf52622828b8c9195054229c54d068b78bf6062ac7d1321333f22e3a2329aa2dfa8354a944c94a5890d3c89eca53521a9ac44b19f89b15a4d90326cd311112569133d4da1131320d9a225318191125e85a250786a6429c99a7a83668a727a8ca0c98a42f581a9516262a52c444907107234c88323d630d089a3c834c88f2a69fa0d632d5490d19b11136b168ad45096220c8390f44d0741a659a25c07596a5e6628450a643aa5e470708ec8c9197cea3c50f29280c8d329b282436664354991891a5b339a9ea109939d443521a2a6478a1a96cce0e2c425a90c754d11d3f64645a292d25a84c8e6a991099a88b425fa284b1157114865a750752ae82f595a0c25cd220c7aa84975888b0f55092e25cab45d04509064b95733083508fd4852ed13a8309fb414a533107225e24b52e17d5647d2991d144852e045a097d563f52191cd533135689992b418972ae271d1135586d41c4444d2e3c4974d9093448141a440ea834d83e8838490348c8344da2754bab489889a3f1d4192b2430711d2fc4e5a089a092da6a2683879412c69fa422228996c7406944cac188fd22c4e82225231a20ab2d44c4c39cae3a8355a658ac7))
(br 129
(k 9 16 0xd198c44959560a7426aa8d4dcd408d9ac6646cd022ca788922ad2224ada2b5a69830d08b8b868a6e4e22e3e42c41d6c8fd2c4c94145cd14697c5691a4c9b66260841aac11b554e682235a29b13a2428daa929568a09a28d9ca2e46f504cab55623449a8431532ab9584ba8c344c598982ab899091326895afd112212689354ccae46cd0ad8b9a2f5095a354622e68a128d55895c8d32c54183a932ad13268a342b5321d5a2fd22668bd488848d1b35849116887ec8d32c54db1c29642346521a32b3c49da56b525656aae2215699156a7222b517e4ad6a4de43099a955116ad08b9a8bf2d69a31426516b55145a91735918d10832b516f116f42c9f4ad16b552c846894d9097f0902454f3546820da252e8213d504a2789a283a689da16830a341244f19aa2d4b19668888ea2fd335509aa2d7ecd0992c646111a68a5a8ab191a2d7ead111a68b19199a60ad61a12956aab231e313156314a74ccd191845ca53578c7c2368233458b44ea14166a2ca752c65faef0995f95a1a2754d51a48c2349fc4416e7eb14db44519369a8a34d562c15a832a6a990c194a6a75068d54ea2fc1728b5fb066a8d2322348326e1e45de2a57e886929aa9d4116ad265e248d7f4508b48d1a16c7b22e234f644a2de228c20cea8b5fcd43d87b9f9294d43894e7b135536428945ad40348db4d9ed2d3727a9589ecd66f1114d4442cb456a5049b9418fd3468ca490a22a0cd50719094c66968f88fa2441913199abc516a5668a0a2e55132235a2671329d3044494a2d4f62d582a30b560929252b5305a29b04e95af12fcb5948bf29ab5090b3506894c898a52b545c42e52d11ed1a242f1090a2e94d2d4e2526d1f66eb52428352a2dead7)
(br 133
(k 8 12 0xa09d5fa3163a908f52b4c5334b59aa7c7e8cd3d556a905ca2c992d69a60c345a92748dea20d8a3d4b5132cd49b44869fa66868952a53f420d4acda08aac3454bf4cd5f90d5a8a91166688b529fa08b469073108d54d171d7ab461ed716a4c9092b55611ab511aab57921425463c5190973c5239accc2fe522d4f12fd199aa8d9a050d4aab848d178abc528788899dd5ea512ec55582830955b15473f0a325e464249926c66a2c1658aa35f945334a578cce3a28c91a2c990cd918992524ca8c234ea9a8972b43a932cdaaa2d7f3313599ad61aef)
(k 9 15 0xc50e63db343d521568f515b3566a2c9a935669eaa90cd868b52955219a5ac351d688cd13a5a99b0d0cd3d50d468992963aa951b5c505fa5a98a3f4ad3152e1a26b29e7eef0a934506345de4e868ca477bf41cc694c8833bd1b35202275490eb014d830cac9ac7d0610e75242992421a68ad177c755a23aa0a64d16684cc04475121cccd468611cccd4ca0c3f421290d0532ad235060813452139a0e3a266029b12d48490b463aef62b1c334b519a5a9cda23344d4b553cfc89272a59e254921689fa4d420c8e2793f23b213bccd9aa5458788a97ea9458a1ab514a116a58b82772152a2d064d49aa04a94684cc8c90a955611aa913552a2d6acd51891a347ebc4b52bc0f190a94fd6896a9715a5a94a34456a3ac54b8a52d44b6568eb155eab21a14a9ab05fa5a829e468d14e8325cb5668ab2672b11f4cd2e55c758aa37789708ea35fa11746a0c977aa844b92b1124b9ad1ac50974687526a872643a88d25e829d7e8971239aa344766648e8a48e6a9914b0f739a36464761e475e22828b25b331fa47642d14b9d55a041a849d408a13c45693a973a90725c8392e8b46d0446b45ea12e25a4bbd51d469f44750f418879d52e7891d46b4487a658a9b11d5089fa4620d1da5cd5a212ed17a8f54e99a2643de6a8d0d14692d282fd275214c941122469334c8994ec76625f2221851a12139d144b4e7354ca24349324685f1a29b1acea7aa5d5a0c14689aa874144c74445122029d2b6823041a54630a263a121309831d46c5c43c39a23418e87925d5a27e26c6b60c751ad119a25a7312156a0256d1f8ec8cbe28c7f1fa3de3a2b51d5765a734488e97d2e9962aad8f13))))))
(br 133
(br 105
(br 122
(br 76
(k 8 17 0x11e4ecc5292ba32cda40d04a0a3a94c7c4bc240fd49e6e419cd5b3526215af149531a682467f710659fcc45f95a899962fccb20eb6f18e849e628d2b4f19aaa48792f43d564bd3f94893a454147841cfde20ee39903290cb311034125256e3af14e82132f43ce63092923c9d93d0489906f156acc94a4a0db29212a0cd55a0b323cdb3103993b2715a419af1f98d044793756cd6ba14147cdc92a1eb30879bafc9aa4b1f14192a52d77e8599ae6d10f16187cdd065990f6592926e9f43dae2b44a55a83252d78f9cc3e937568a52ce922366a4955225293a566b9345091fa08ad27c9135e13371222ecd750c9448b2c6b9227136a3c2b4ee65966ab06bcdc8350a0432e4e9bbc69b031e28a9255045089135d1f4d36953454a0a532708f8fbc63a1431d3e8551561ce6e41de2fd03991f373c63a4fd4b949b51ad1)
(k 9 16 0x9fa4e1bc9fa2d6627ef186a742a50d509822b4a9788a19284eace82285a20db031bc59a06389e28b1664f881984f145ab4d1949d4465524ad0d345422cca79f52920635c8e85f3a9bd67414ea042861a20531548bf0c2489e2ad03b97e913c61a9aae5160db034356a284b98488127456943294d45593a184f1569095c94303a08ab13f2913744c833c66a5042b71f3da0f398e8911cc91a0e5f154a8a96244839f9b652a112b86a4e7889bd2436c3cf18eaa5a28d23e84a828e9491b4814de9a11a8f2b4a194865a046ba6e468751464e8f3c492ca66a0fb314944c6574d4741726d92cd5524a487cdc2890294c7c4ed163e85921e6d5aa1242445a12b929b27959412acb193e42502548269cd272827536d35298fa3c2a46d989094890940b2ca0841c651f496a62d422ca6ab26d4786d418fb2513a458fd40d066e2d45ac9c41c7e52d7818812e449d02a31b440a742e5fa36929489351b5432515654ca24d529489614089ca06811fa43cda51a084a50656cfde28b1561732f43dfa54c43e9ab936c256649492a1d41282439f4a0a6a40cd72c641ccb9c9af6d94a342691f35cd227cd720ca20d75a64a93a3cab3c4b50ea4ddae224a235d3733c54ba3c4a112b57a7e8324e959273a9294891526294c9dae8f3688aa3c8484fa3ccb24e8335e2b373ed34a99e223cd74dcf14391516d9f891a4c9e52026acea70f55c75a2a5))
(br 126
(k 9 16 0x40ca1059c75326522e22e735990d2ce2629253d2b8eacc838c18ec5d0d40dae750a4acc59c5e3a40cb34c90d58c9423cab68915173355886b8e6b306bacc839aed18e9943455f1516655522578458e6b36bcd5323448e84d566689ce470925211da0accd1ad92983a2ad73aab48e8b286913424558c19b9e31d6890d12235d0710e6b90739cdda31daa8d71824bae40ad9f9831314f3bae460b5e2f0d117265af03025e2695c5c25e2f1f5c84bae57e2b4c16ba2c8495e6ba7c8f8c19b90e0e7378491f4bca5c34a5cde264c4c16bb466a44c1dc4766e8332e2eaf20653d1615b4f1032b8bae456937608476962e66b1750b5e2a8d13b9ba2644de226a8d106c1106f15c84f173156b85f41c8ea729ac4c831352c9074ad06b923a4dcb4c7d4f9ca1e1567320ca7a5e56cb0fe9c8449734b08b3ece49e2343fae62ad74081b6630f4ac24b29266631f10f928ad1b5258fa568f32c28259878832e4ad2263e2b494cacda22f1f2832b40b5e0622445de2ad0fa1e31756cdc5055a40a532b23ea7a568f1252767d9592b2762ecb11692a0622d251f6564ac892762ed74f9250999fc4c2ac99b4a832b226a7a9226f7f568812534912cb995cbc526722833144e5611337d04998ec1c4f93732d250feb9a7892d24505173597b5c0caa0c0e6206a5cd3ca9ab4a7996920cb2e6534f29b3150509958d7524a79af2b92c3c328399e43f995225889ca566b8738eda43cae49950840ce46bc0c5a69e9590f4495a839ce8222739053194ad3fa271d78c5d66a5)
(br 90
(k 8 13 0x13b81a945654b3704cb5e62758830d781a3d4b29073588819528f529f414a8f7b84797e9f0d19ba3e1f48920d96344549f4959b51ea5106508993b89f264e6142752644c952688fa4acdaa547b5e074d0d74f92732c4c8aca526d5894ad781a743acd7294b11ae528a535e22a916229b3752841a9652d18381fd3168cdc95a3c4191ecb07d21c4193e569ce6f0901066d52c3e52344a92fc871fc52a2c2b4e69f0ad8891a8f9bb5e07151ae75901344609a32946821cef273dc2b54583abc11ea927e0683b5c56a0e5f9aeeb88820da2af3ac2fc774e8834fb5d630d)
(br 82
(k 9 16 0x4191e458a12c4f1599523c50913778c9cd7688991ae8727c257358b93226652a126e789070e6d194a0c21c93ca5064f9296ba3c41cf13450629e83a571720e9909da0cd73fb4542485111064fbc4a110640ca96bb451e1af4f4ad075cd34da40cd12b288d741a33723ccb35e0622ca93460f4d3e89f20d1332cd74ac45a2f07468d71e243c88a3cd78190735d1390a2c9b91e6ba7c4c83cc44b122ef145acc0ed1e4a4f109f266ab113f878a6516d156c5417278a3e266b8a7ae4949328f838f73c5294f8b911e6b93f83a1c41ca7bc51e991e20df2b3c51eab5488b1bd094eca793f8ca0e87047a1e592c4f14594f3c4df2913f44d2b26a2cd3dee53d0f84aac41cf137883d55412968399456bc51e87a65662bc8f0eb3711e9ba642be4f2926a1ac93a3e3ef168829eb98992b0b93f8b92fd3d660812a5574f1521bd031965bdc2cc50a067252e425b45266f4b8ac1c5c9192b44f8695793f52cfed110e4f9394fd4b3face6e3442cd5a235a33f14222d5a1627f27e6f59d3e26344245a2ad2e48c95a838fbc62f1d)
(k 9 13 0x888b31f4439226ba2d178e8439f51758994405d64a5726b852e43070b35cbdcf18e83dc75653e8b935d1117f1d17eb1119889627d17e599016b88d5a5553c5726f9991d3c62e750b3284c107593c063a1e480a3a650b332a5649ceb5f9d6221ae35d6665285632508b1aed14696216645cccb1a2875a2c58c5cd19a82c5168bbac4de06d7152405112c4a2962f145ae4ea22cd113f4860e99116549662a4b322cca3ac9f0f141ceb32aa43c9e25252132acd33450912e67e4ddd61a4b15990d2e62e08ba4566691a28d558972cc89a6eeb4ccd45156613e54d14fa20e78a2ca95c94f52ca5a8b276b8bf35c22e7e8bc1c2a4549e28b9fc4c22ef14587f23c58a2d66116bf54cddd6758e84bd56478b19bacc13258a22739b89bc5d722e5172525cc3c1b6122228f6891123517376bc0c588d72656645d111119ba65522e48d2645cc445cac51603bcdd32af0a194b5da3070b1459328b844d52990779ba26d1578a945c41d17469628b5cbc62aad)))))
(br 119
(br 102
(br 76
(k 8 14 0x6bc0ca0c3cd10793461f1d135989a3150208e3355ac249fa2a49515a98aa8c5554f31d282079919d64bd06a72587887a0675c94759469ac551d0a0c0e4a5a4798ad4d7e8121e554795f92115a659270f1964992151afe3a9d1216295a18a4dc551a1cc52a6c9320c36941409a325242409a3158789a9d44594675b14338f218a7940c557f2915a4743ae6a8e9e44a51d998757593b3ae0690d557e5ac341d6ad12e1b4973acde4fd3755022caa831e536a58e8579dc8e97689206979038f92386a6c0eba5a6755948aaa2d3f90841cfe3abf1232f8399d51252b466af1)
(br 82
(k 8 14 0x2033323a90d0420537251d67ba6690a572910e25721949a28d1294184ad174d057c84a941d044268337083aea83292884cec3350ae9619aa2d072948840e9a0ca3720673266af3dc7ba7e6794a0da31914d10f41928b320c4049192a82576127323a5654192a04d19b83cd351d4e8b3103250ad20d22909026f0af19d06d194c3c90a020d744cc50108b28d1221d06d19bad440858ca2349028b908556528b045c6506b316a206aa225769b0692336351b466a13f4d9d4599468713659ccc2b50e2b49b94a2c4d4879bd671711651b463af1)
(k 9 15 0x24ac51d44948b9a3154889728d72bf13345d22f105f899a6de33507bc5c22eab335fc343c536d14885f92f210bf90984f11e2d15685557f0d4e8a309b8ac3c598614d93f3ad46bf3c49d13e8788b26c759419fa8d7eb940ca425d5a145554cb190a39f93322dd64a5eebf0b3346530f0a332bc52224297117518aaccceb8095590afc45bc53a24a12e7962892a6c8ba5ccb0f2124249b8790945d532e45cd05ee45925505d62754122e6551afc345453293af1408d11eea9282458918ca5c569522444da04d13c826cb3a99bd2f0f21e24dee51827566eb0812467ea337843522549948123223333aaa741e5411375599ae51622da2bf17e6883690245cccaab453628c8b5c8cb1d6bf10d99a6c12e759be67554e81b4594dccd1713f4d926d10b2759124cd3faa8772e461a2a2d5af13ac74314879f5022a487c5c9b9e28b3444d8f74ccde13687459a20bf90a2c518a337894c8537331730909b87b44eb5508b426aa9191787c542754622c2e2594ecccd19188925c933ae1ec58e83ca0684a7e68cdc4197e13f8ca47334d9a23458b2908b4d8972663ad034fa2d7eb90975a97227eb54d9a22bd3f3452962bc66a8d)))
(br 98
(k 9 15 0xbf0ab52d7412e5596a5fa65d603b9e5d70f2ad4b4d1322cc972020f61eab52a229d08b15aab0af98c5de24ac3b9d70f1312baeb879f452ab429f0f5c8879e28b57a261170f75a36522b422c55abe9e84a36223c45291a2353eb908b5293208d40c3cbf3c4ce265763c55aeba6c54758b93ae465f96a1a2af2e41dc3b9e489459a2a5788b51723acbb27675a9e8b78a94da3ac22a73849d737172405d7230a375afc14675a57093a845a944c6424de2aaf0e645c2506213030b591bae02ab1169d84fa9e8b5c8932d48b578519d491405d6f146846bac75afc5790175ad422d4a22a731164ba96120ee46c85d6ab56cd47b8a39c88b8a93a1ee75d142b4a5a285692252d14ca165720f34540888a42592053a8726e4ea652e22c45abc5195ed127e4d48d888a568c24213013b91256bac455164b8a3689ee75c8c4b88d519762355e2948d2cc579465d92f3f848a511252a8c16512af112730b2977b839932469dc4b8972c97689061458bb25e12ad75d0556132408b34eccc97094ccc9ca7522a33dc455562cd224e84094c40acd2e2649d11a4caad46eb5f89d08941abc91906204e64a4a697112244af4b83bca54abb0652347944829a04594252e9312345891212992129d2b4e613a790819ba3526eb0652b4bf4888123c732e4f210939a6491122812e52e1025ca5d3ab308dae84cd24a19675d98a2211a52965094a642282892fc9ca2a2cc534b9774f408449ccaf15ea568aae1f1d)
(br 90
(k 8 14 0x87a946b9d640ceb52cdc182731828f52a227d0eb5d909659ae206a568860a968a1b4b10d736a649ba1e1b50634475b04e61a25d1a213753609b606a54783ba42a5345574d24243d214044db054a25d5d103659366d21e6b92e26c4db5e074d58875a1f5d486229d0c1a6a2214a609a217731304d19a8d714d68c2622739b84d9d61f511265774b43c57856cd46d0871ccafa6b461218284c0dae75cdd1e176a544c5f916eb11a56abde21aed10af6ba341a622425a2ad55c54608eb35c899ae3c5d7351ae48dd7594c852eb23eaec20d96af046917235f976eb03eb06065d89b75b5d621e31335c6b8d21774b9293f91bae230d)
(k 9 16 0x11d0d72451a8b0bf489ae1d6bf8ea640815f8bf43cce3a17e8758d140f125e3b336585992f4f1462cdee2cc9799c749fa42a5888c845492f234a69e4a425eab1d99bad7e752460974dcccf740c80a520993ad54a59e6228ebad7f2525214268ca6324a61e132bb789192acb13045da8455b44f117235d0632cb94b8af132bb509e26da6883212949cd230509ccc13469a346531914d9b95d3ac3c916d7116d19488b5cc3cfa08b1f6329188b87b0499839c3e2ecb468398d199abceb0af424e6bb1a225d33231094b92909799c5dee2a4730af28ce7096890906d99ca577190b320caf25c8b8a14c9cc3992eb90592066659ca59610639d4c4195339a644d84dcccef295d8af22c4ca524d9cda30f26626e5245889a6d3223426e66a368bc42134358c3987354bdc54844c249939abc204e691a5d9622c45a243ba85761558a87720de2276730ef2317d3bd0e1e8b22a789153c5064541de8620ea70f39abc15e3d8aa122a41ec567ea368aae3aa50750fa45ac4995d89da9e8b119133aaa8b232068ccd516eb5f90f1523c4a97b8a91661669fd15225cbc51622c4cd0eb31d52e12e43acc13a75195522667578a2dd6bf15626d3f27ea5788ab48c45855a2ce6a58795ed11096b877a28b1294758d1849d6321d675252a5879091116b9224454a8b345565144b9d6752661e5324641e643452ad16a578aee3a1170f0a1c3d16ab12e122ab122f145824e9e8b5c844516ab8487d0f255a65090a79e6468c933aaa6e4dd3378a2dd6bf0775089b86d949f439952991116ba2e1e29a55a52a521236916b18c83ba94948b14a6264a4ab8ea2c44d1d3691d45a65e2bb26e295298c8286531d878bb1324894a8b558a5a2caf0bb2868b2be531d78b462aad))))
(br 107
(br 90
(k 8 14 0x60bac8a99b211295787375a7c27dd61eb370f54ca3d762b4eb4588d33556a9047cdc0e641cc51aab08393ca5ead123e1324f9cc4f8735691a22456995323354a8b9b820e2e93cc4a597e294c15361f2522a93d141b612608125a6a6ac136a943695a9945cdd1e334d123e879b4574da1b49f8a86d27d9a790cd3a90f469112353e3455a15aaecdd0f3ad3233451115879258fb454a8b04d9f48d45820c87a3d4a4d9b64ac1948c11d665a641b596b111623d962530f4da9411e4db054a589491b652f54ec0c5d8839834b44c41ea257982831364fc8e4e30423d7645907079994b4dc3b91145ccd1313f2375875a64235112666e8b1629d13e26c9f58b06070d)
(br 135
(k 9 13 0x88a44a91029d079369d69904093a9b8189d59826502204d194c0d0655a964acd1a254911079369a20f27523517292e55a53468c44524ee369251f50220c8d45866a0da3292e54b1508d989312ce3a14959ca4609a31d12b133033466213759b463b553a8c108e9d4994eace4a26ed115a50903291375262e1426d81a362a1726582255e8aa04a941c5c32d025593a0a15cc5cfe1e46545acc4097222f3949531329151173146895cde9a15b37a088b143252e4ada624c4ee20536830ee50502cb94c0d4afd0a555866aac4c899282aba4a75662748d264a514a2349d589318eaa4528e62fca129a8ea828d498c11528aa9506810a55591d1418ebf4a54eace2e081a6c9420e6e20c9d98c5c9884dcfb4d2764ab1045a3c9d98a644585952459a653a1fc8b30446a750341818af14a8b1068f0b126577370a1aa68b2bd4a5051d46aada2f5)
(k 9 15 0x5cc253e688c14cc993461b2713e53e1aeb212212f58fc0c58952818a9668bb137a6a521827d081a6a526d7a868ca59b03529154cc86bac849374588b3461a213378a917425eb0346c6449ceb1766095ea58e8d126f0322694a469bab62a27c3fb4460c0c8ea6a8a94a29606cb2ec294fe29606b37e81b606a5052ca49936952bb1760e649906bb9bb45eaa119a7e8459a2ad08fc7444a82fd54a95761128aaa4f51529d08d266628ab348b87ec4c1fa669bd168ba0d5268a955e0b397b35d6ab0b9839822e62a41c2cc9e54bf53a22b3720eb95688911b151564093ab32ab07668504ba9ca46f5434305ea66b4445d291418ba4a754eace4e3349d09bc94f54eb048485893b2513309369156889d19a425eb231324953a6d938f5163158b9fc7a8996686d4e860bd44cb3492a763e9b26e86888a4481669251bc92ac4494f593a653ab30c19493208a9fa8d5ccd47ea4a296b37aa2b298b85c836c94f54e9414cd5b2915b111822bb354262a8d0ad598cd44a666e8b8183b917332669ba4a93acc9bc0c40cb34242366e8b8aa1aad08b54a1a09993a75664a4991414e89d4dc9e06f508c8558754e97333aaa2e4226e8b24a4cc8e1a24a910ca2455640a2ca091692a529d5984ea6c4e929265173781b35d6bf)))
(br 117
(br 95
(k 9 14 0x275024c90146b145cab48095583b343357226acd51a7c5591d26e7bcd5163d4559331d9f84de3aad1194767ecd998408f54e8cd0ea46d35728b07bcd480cfd9aab9188d474b5135444994767ecd51aa45a894ae427e32d763b374588b9287ba7e910ea92a029d1ee9f89d55aa4559dc252b9aa8b9838b1123291e25959a56c766e8b99880ad42d6029b24a334a94c9454546691d99c051737918273294766e8b19b2507752c3d64ef14e8f166a643c4ea4fa02b551c347aa4a0b13aae55a496024a4b91114953a1d5735515af1a19153d52519a1728b56d0d562d4c50fa4a53a46bd43884c5553aa2d7292a02cd4d886a646296b3919a5aa7d0124a13b5521b014ca8e4e234435254ea0254a64811021ea8ac251a404ad4caac33432c3532425294550d468b52c486a367209d4cc96021358aa647aa2ab156a2e6e2d45898a5aa2c4c51613aa6cc5324dc9bc6682f50994e9562646293a66ca5372587c0c1378e9953249d3753c2fa03333a84a4328f311a5bdc8ea53379292911643c78cfd274cc748ec95ea2120eb1545ac43aa131d24e7a8f10f245a135507922e9a9aa13378a87943c2fd544e956a2d04454f232cdc9b9459fbc63a99568911164eca480887c953a4d5154855a990a34495d4893a22cea25d0243c93a429d424938911ecfc24aa4a4531a587920682f74cc758a1232513a8b13b1113a2449d25e6623a71404a0a5337459d480901a091d0f15063b374051622280da5292027913b4192a059ab3)
(k 9 15 0x8eccc62926810b15aaa449a670d11a408da86836c3dea2ad350911d4ad399b48115a495194254a2447a9d6529aa2d8a2124c962b522a9a962ad5dc0c8c8cd7881e24c91b4d47686c58791d2b4f524a4695ab52328796a78b353e13ecd09f94ad42e50166bc48a8a6956a52664b0f8184cbc48cbde1a9b1562b4cd5484fd33233c43bad4f78689ab149ab344a522f54348c9194d5ea86ab408162a3d560ab24c6b40b1462a3c55cfe3278c762f1301324054a56a2d9af19082b5e3150a527240b16331d8b8bb19b190994cd9af1162888bb27e9f94ad61b071564749ca024e91546497d055a304bfbdc5051945cfe3aab24a13a55c9423c813c925485561dd3a99a681e53b259489909b4145d2507755d0caecde3b0f1224e82b4ab45a3c4e92945c3c4e9bd4af162911116751298b894c948ec5cf30f01c517199f9290fea54762e223190f53aa0256d065e23b171524893a2049152c961eab22209bcd62e45a449d4088b07f1be6e4de6b1752bc59ab3))
(br 101
(br 123
(k 8 15 0x212668a57ac6462899669eaf116a66917265eabf0b96287349439c4d4a7a99a3357e09d25e3ac53d63223aa523ac524acd15e39bd61e17e7888d27632f51e2cd818cd1eb1908eb3532f186a048c97e172bf43dfa26a92925aaafc92c3c4d4eb196688ec3c234b18bc648ebc5ea434cd5a8929538eaac9587ac5d2b41c3c1ea8ea3c838b8cd475571952aa412254afc54bc5ea3c4468f13aca4a910287894bd427cd5e29966826d9b293c42fc57a0cf70d5a92919b1943d4ad10e6528f54e94f6688e9224eb143693a8ea944452e2749991d44535a7a44a555b3632335e2424b92561cd4f8ea9484a3ac50ea3c5322ac97a7899156a50f14ca74e6f51a24acd13984951748aac97a7b361eb3)
(k 9 14 0x1f423f259197e9d03cc3cfa4687721f634fc9fa3c43cee9d0da4ea6d6a2749183c93b2587a32a507d2761e4f8929d4da9b6285c9a28d14d0ef295061ea57ecc43c89b87787a953a2d4a696b256285fa64b58683c522c524a8ba749183eca61ea57ec9c9b89d5a89d62c24505322fd62204996289b09faecda995a89ba5c97aac06d41a3e7eb524e544e65c8fd55c3d4a45c54b444c8a98b87f6896b3f1295aa2e4a5a2550a96899d1a2fd0921f17081a0858d057e7d14a58ad42acbf3c52223494bc53e24f5d4961e994ebd44f82cc9b55b45224e87926c919663c67e910fa9d093a7c9b5f9e33540887a043cad4788f254a7c9f8ab3c8bf43e4a9110f92a76224a420455b4652f513e54c5427e2e2a56b354688bc6421e6e94ad41cc39a0e6e1064d9e43ba452124a37a04d194c3c4390f4190f3b837a0536245a2ab5289d0ee4d8d126d2241aac3bad41dc8326e562753e1227f10f370551d5021c4894ec9eaabf1ea1a3312f89fbd4da48512f11290a5408da689e49d928ab0f2738ac3d32cd))
(k 9 14 0xfd13a94a1ab516655b14554ca17cea4ec59d3e4a84955494a324ab39388314f42517265671d569292344f96654c744e9a2518a2a649d59c9dfa444409e3350750a2d269699205671d62a443a828e3b292ac25e3a939d499928d11669d7e836ca49d4356a13a55c9428a9959c758a9b11620e7516260c961a2c48d7eae4172752ae461a28bcc50d93a4a48c3f50645cab3c69b31206a2c9532083a6c35231526896622c3aacd3b310b34ec95622045551947956ad119869568d9a8752644c956a91324fd170d0f152c60c9d2649cf151c5c29e9f9d5164fc25d2c5f1e2a0c9e2e285413c532b38e89fc5c25e1a8b1174989d2d5469f12e9184da5d161369740856cc5230ada6d0c5c95a9da2c9296a9b36c0c489460f46d4689f5ab444c83c5228b266929282fd3d5ab394bd45552b22676264929728b1254ca044189d92881435729f16a204f14cb45264a4b910220de3351722e5024cc349482e4db33173413a90d17329495022050d3c5330303aa44b594b45361527b5588ba44f10ca569254ec444a62e26d16689d441ab645c4daad2992a0566cd))))))
(br 117
(br 102
(k 9 15 0x49d2322a5aa4b0f24e0cacb156d724abf9192587aa49188b5f96a15315494b587cac2d64e2d6470d0d79e8d74d63215b131435989aab6272f5589f2b4478cb26ca723e7f271134d855c4d1e2ed972f10d22d3e27c8087b2fd7c86c8e7e1bd4114a46a835f47b5d6a283454d445ad4409332514127e8a9aa4b270b9569412d525809252d4929327f95cbd7e07965c5c3ca9c0e28f369523cad44f62e13d479b56b1516a4893a2ac9d40827536539e4ab5288f16a771569b156bf4cc961f0307590a1a8b853a963229e1e11a514e6b287586ccd7e11e6d22c4784539a7ca90ad29d3e4c8713ac356b0716a2ae4a49415345cccea92afc22cea29d4a92aad66464ab266bf27c44ca52b5565face6a43c9f12256c4c87b2c0db25878ad24b0f55ace2e404ad27c2b62659aac45ceb190632ce4e103012b44cc7454916599d666bf1434fad61af704cc94295ae1d55a8b9084893b0f14e14ea3c961ea5598a79026b89fa442048a9d232a559c962e1333aab427e97a2e261e54ea50d745ad45acf427eb6659176ba7a4be873525e4f9760bf26ea75b50e1e13e32a444d8551157e9912327d4e478ee43d234da95af258193f0992c2ab9fc4c4fc8c4c8a72666a23a4fa664a5ac9c2768b1322e6cb333a96b0714e5995a08124499a7c95356b8b51666bc95354fc5e1af1)
(br 90
(k 8 14 0x1def127480865c3cad35c9f8b894c3c1170f27d3b2581845cbd2b10127d3b251572d77d7413ea735ccb8b9532742964af17788f1ae23c52bc57725819b46b8731a68f3c53e1b4ad11a3c4bb36b2c4fa7eafb5cbf8186b8991d46d5da3cab3c5df35103479567891711f07698789b47d92aa42285797e45a2851b5ccb3bc45afc5f9de9b2026590348dde573a88b2245f0e28f08754afcf6246ef2fc5fcac77ab43bca74493240cef4d87322699bc50345b5cd22fd2b10769ab43ec0426e7e26e663e9234b52740eb2d7468ef2fc65cac479debb04dc8dde17e8723c7d34d52d75887124e929d4478f235d0711e5f937271df233ad142b54e3dc91bbc46a9d7e690d21d4e252cd32887524e95a474d589f53f0d)
(k 9 15 0x43cab3c4d312740d32bf04cc057e2fcb12650132d1489a0e779073bd1e555664d887a34973c499a2ed3658aac9d0f0732a49777c8d4117265a022e4cbb2ccd7e75081264329368c9d52e558a3a2e51dde97a449f4750f7892723a4fbdc8bbc49911e3c596599d5a629a559dcb322c9f116552667888b27e76439141e4f18e83d3c4aa48c3785b3b21c8a8111d5947a78881a7cf21523d3c4aa4050f1df1d32805ba99dd2216c794fd2c8a9924e4cdee0e65492f23778ef4bd0f8188ea8f2743de2755fc9440cef6595622ccb4683c9b440d963c9f432d1653a2e8d8788d49422e2e7791b077884ae2f090d743d7253c1da60efa9bdc4259677c8d0f054b2c29c53c66a6b37b84be268f2cca783b4c3dd6677aac50ddef18ea944d57e294265137bcd5a6554d34e835d3e194849e56654b4c8394e80afe8a17ef710144deeb355921788973c414b4384aac212735590748e8a1d5e2bf7792b1764c85cbc5172d091a2d2d5cccc52e5b170b93bd1653d540b35fc9c1d5df23a78f10ead308b5c94ebf99d1499893a06bf34d4e34e2f3586822ceabf12f83b4c879015f9010a7a9c1da68f08b2361e29d0911a3aa2d7e45c46aa5a6b922e25ebf8190f45d2377aac2648b1a6a783a2e4bd2377bc62aad)))
(br 129
(br 102
(k 9 15 0xf624673458ada2c839d85aa0ca72e5254dac69f51c6294a2967a22c45cccd1a29134666aad2470113618a8d8c915079275364cc961e177231454cc1cb37888a9dc265155048d9b93787a0c8a91587a6c3dd224eacd56c718a45e2a1eea518a14ef745e6a8d8c850603172020df478cbdc50602153197bcfc6888aa6656495418091524b2348cbd561fc36bdc4650d9f8d11b5ee7503ad051e11a4593647cd65f2b0a5235530114a4c89947aed6a04392cfd2f16a4e8c5539334716a4caec9398a3a84c93b6392a7de24bc92945494bf232968ba6f155f8a50795a94a9b07311a4c90d6a2d4a70e633b454b6306d48855acd3a0f691a6d0226c789b5320f29d1a32916355cdd4b250689e4e64fd36494b514a4cb46c71587b2cafa7e4262a2a423d964fa940e68b9aa363222a912a4992a6a522a8d19626426d02a5928ad2944da362a79878a32cc4893246909499672b0a92b5668b24a495329b5f827f333ad142367e59cd427c654886d4cc944cd37b2a464f9199a91910227cf29b92a95e226c7f27aa68a99aa3c9590d3d8991fc4790d961c486a8d360e29b23c995dcfc23cda23d760da8f435367909947c248c88691f1924a1a4719abc67e4544f94e47a941948f52d4e6e17e1b51e32cdcf18b93703dd14ea1bd4a650774c8e2f10e24c94a8fafa2d6ad7)
(k 9 16 0x43cbb779a665a9423cf12e54ad70a526c4d94abb7790914e2772b47a94b96998e424a54dcf1658699e2b127c8c88f6892343d375310fad9534267e13f6391cf454ce640937119345a7534791927e9b78d35ae6d1de2fc52a3cb9699211b4a96593b137531deafa1e0da8f2e4819f9ec549032311e40972a56b9f4638a52e5136986d485969d02e4da3e8f245d1b0f6589b97232c9b1727d3c91b0f6b91743c4ed3e5d89f8b8cb87cf42e65e9d8b984cac4f43ecc61ed114b41a56879770708b23c9ea7cda515373e89bc5d1ad76990f0da46bbc6899626e7d11e6d1573d11e3454f3b69a942fd064f95606d46cdd074799607568cdc5da3cab77c2426c4fcdc8f3688f4a4349624fcdcfa22c36ca44eda68f46b5d6a2564ac8b1a2ab156bb9bc2446a46c71669b9a28b84f9a33722eb323c39956a79d8ab31c8388d1e45a9b4d19b9ce122349dc5c46c2446a9d72d31294dcb987846a2d7e1a29322c9588b9b9cc4debe2349ba7e768f12646916b969b5d5b150ca3a8bf928bf4d878c943c64a755c895a023a94e2b72b92b4e262674518e345a727031e6745788a2b45a71302ec8b99d15e25f8a70eaa2b45a6d756807d3a9773f659de57c3ecfd2f69c4c2fcd2234fa27e8a1339dc1d1611a44cac1d46921a6a8b17e9b1324695936b2c15cea58aec348fa49d257889b27e467b9f88d15b46aa40da8d116699fa9c918f69f69b5d6b0d13b22cab8489d235361568d106599099589d424f6425769111ab921e495e24255a4e8d14251a9b63845956d11a23c64b3b2e5130689cd1a1064f8695693d2b696735a8ab15a4e91b3b5fc25de1368494a21e3c4b593a6c466a6a5a69b41b5278796a7d132559e25aa741b52744e6649d138ba3596c5))
(br 119
(k 8 13 0x18a5acb462c3c5694a5ac540691d557155688eaad4a14c9e8979691b0f2fc4c94a0d22ca955aab6288aa6aad11e55cb56b090c735d5a5294b172973c58a09ebdd8aa50811168d62ae4d70f7132c73455a1124bbdcb96288b43c4bbdd4b1d55c8c8ba122fcf115e95a5d23929093dca1a470f046aa61f155290f3dc50deea52028792d95abc1ccab2752d9592d8792d5dc244ad5e4ad761574311b2387b5d6a18e5d95e2be572d1e28aa5a988a54b6768ec3c8796a788295074b21e7315ef19dbdc4893252896cad2e15e4bc749d5589d5ac258acb05dcb4f113657556f7568972acf10b3639764b852d56c79185da2e75515e2ad8687b89356cf70ad3a932bb96a5c1cd5a2ee5a4b429f2d4bc7496ab5eeab0912b4bb96bc58a52d251363dd572d4349692d4bcb186aed6b13)
(br 123
(k 9 14 0x66936c5092a059a9092554afc31cd1568f10a2c749d4dafd8a26cab2128b89b274a9929a2bf66acc66891a6d1a23a9b2b44db15e2334ad1355688d2b51d62a24194756698ab355c4c5994e5c92517f334ee3a2028e8cb3f2cc89898b912e45e7e59c4c31cb3a28b347c59c4e6a22cb9424eb1d568898a74f84cd4d3b2ac8cc4d0723e83ae552083a65534b1134595315af14cd6c4c94e57d3f89aad671d528549a2404ad86c4c4f95223da2a55ab4c3aa022acbf34e3a0eaf114eab1228eb4cf64951324b1d226754b869c9d132e566232d31a68c8d3466a6a908cd149ea3353698a914f1343c54cbd56b35290121f21434a904ce5b0f478af44e1ad15a8f12770f0b987889a5d0f40c5c2e61e5149d2e447a5e8cd4d2e1729727556245e2b31364c913474418e70f4691d0e6992748d55891235e2c76285597e50e1e8104cbc4b53688b4bc3492a1a14c3ac64bf9a8bf0758c97f3517e55c9486956b59f8b543d1952aa49989127499aa478a1e6d9f848936ab1199a86d62a3662c712e4356a4cd7e54c5aa3263ccd0613325252a587b443a89d296324643a94a48cbc528ea8f11d8cc4d562748989f9a6669178840a74c51d4a587acd9acb)
(k 9 14 0xb954ab4b51a68682351252aa42a4bb44c356a4343a94aab15286ad59a2cc890459d57627e8b69966ad0bb918cb2ec5dcea46a2e7eb5788cb34cb319669c5c32c3ea2ed329552b50a5659522a61e556a559b342d55211291c74b52b5215d8a93359612552b3566f187b5c4a56a3c4b566878a948a90f3a90f3c54acd59886bc478b34419e2a512d5488f6893348e1ab55d848a03451d44c8996886918e1e5a22b6d132a668a2a52118f09073a2b44ea1336b9d4688eb4586890ae4d726ea99aeb32565c89957b1c8b97222c8d6baa41d4e629a8f0ee99579aed18aab46b8b935c6bccd5252ca9a6e5ccad661732b116ad17278b5e2e28aad2b624e83a594d958398cb4356d55a214b454feb929cafc4c32932a0aa450509a590995acca5923ad88b03995c751feab2b9b92b4dc35d6ca7a9b463aa50bb9088b9ce126b90935e2a11a8f29447b5d522126bd341a4b19b9f435ceaad15a26e7d5890935d1b2d688ad514ada8ad786ad5a707))))))))
(br 127
(br 85
(br 99
(br 96
(k 9 13 0xa726e670514e50d96232a70d29b89c74207093f4f50ef869fabf58869227191a21a3134bbf444cd17a8f534a6e3a10e48a3b190cb29e06fd19681881539134cdf69b82a748e90f1d45f88eafe2e84cd420731aa8cb44e3a46d1348c1cd9689c766ad17e848a1b133ec4ae1244df69b1f640cfbb689acceb6bf10f8995d2273510f89db66607726c6ba0ab3138eb443891357a3a7d90f21e8dc75a2cb82a344342f9097787717d173453389cd51a46489a34ef11a227353abf47ea32f5588a31a25389b29e7242d0c9089ba4a024d48553c8c4285052d31cd4688c29b044d1e82fd3483b8c73522e68bf4ea0d6850d13b8451d4be344d73546c4e3aad097569354083f913aea06690f54ba068182828689d753a282cb1a3134491b4cd0f429a44b877429130e6cb449d42868521f235391729d9634433a1e4ea9e26818e877c2415581afd2b3be13352564acbf8b95d7d81c656899a5a21c613050cb17e2e8484dc8c1cc2fd74d643d21575371368c751ac5)
(br 145
(br 130
(k 8 15 0x264a945c54a3226c47cbb3d962a99691926c58aa61a29cd1162551a269155516568fc25fa9512b43cd72a88b9f69994f35266818aa96c35228e89a9cd038493d03da0d7e53a451d2a24d6aaa4c256221e554745fa455211b4266a3d1354ca6632c489ae41c6e7a8e91b1f73323b1f29cf6550a79e865cf5e24ad190ab3d4193f8ebf5a28d1fa8c949464fd9c8952049127c4c89153a360645cfb2655209938b2c8ca54405f69b11940a02a73d86ba02a714e80a6d2e9d27a7e8bb9693a3f440cb49d4f8d14ad1a1fc96a548d2029d1a24b52a4e9ecd23461229c2665a99c044c90946b463ac5)
(br 98
(k 9 15 0x1a53d4b4cd19a5689d335023f4cd2b4a0a74d32927a4255a2033507b90ab65a22741425fa485012025343c8c33590ab421289cae82fd4d8fd2543cb445692d80cd4d2053906611c66b0907b9aa5e4d54d968a727a5f13d2f8f683a0c859a990d14d52d98878cd52d348388ad309a3358485387b41c84aaa1e1074195cb49588ca1268d5484cad073566a3443d4e9984199637a243354e8d19a9a8f743c5fa4a64518831dd32a911b9a84d99a992367ba128da4883136755498426c969fa4e97ccd4c84ea0cef32cde43d4e81a092d3dc694cca72361532da693a99988206ce276d72d29d3313b09039cb4ea4243995251cb4be99809090ee5693661106779969994e810613354e8d04697e2677844c3c7504687b4b3c913399525f4d8a72568366a664225c4b9e43daa441a2677a249fa360bf3d0be4b9dcf2990f2335029d09b17e964b8e64e84ea0c3c8f6a766a35a31d)
(br 102
(k 8 16 0x28468884cac89a3ed17ea544a87eab4eb2910a5554e435964250da190d255524a44ad05fa13d418ad3f97c56cbc15a17d06631fec6106fb44e424f44ad54e2978ad2127e9554f64283256826917e4a8d14250623e631fd961fd4e9f0ea568fb4a9091c4909f64ce1a84d6d061fd9610b3d1843098c7f1ae2827dc855a551ae71539ee6a990915484d67a8111332caa328bf32d0a51509193f4d70fd1354c9fcbf13568ad1faa12a454ccc1a55a50c245489ed05219a89aab5fa992de244a9308559eb45060c63fa642427b4c9548c9fa8553c748e87e921196d18e996ca5248108eafca7afa332105f87b419971d32b46aa1961cc7f2fa8434656464d16b9c465a7a3ed098c9095f84c8f6554f5a2839a850e832b2522568332c68a9e82fd2123c430a0e3219c7ea132b27c84b5c8368cd52a8d)
(br 126
(k 9 14 0x4341963ad1019483436b653a64419de6592620cef32ccb1d68d54509168b94e2fca784939109959d49f2363484329caa84a0c458e655d39218cb4985553a3f1d68cd4505068e91d3289b10325d1daab44ea9d0419d56214e14627454c8aaa8ab18684cd14a295b177133be8244cef47e3a756888326c9ca34a70d2468eaef282235a242444ceab12274113246b44e7631164d8589fc8b2621065fa09845883097e82689cd32184b13451a1464b50939d05124505d94682508779d48ba128d58846c4c398f2ef68a1e6aad10d58a3a4a51d4c8ad19653a0410f1d5085be3aef29d5b3509b4caa6822fca721c9a9545f9964d54e698ba140d278d042ab4509408f1069419971729c16fa098507090aa0ce3da0e6ad14683395a5f0aa84a34775881de8246a24449a4234f69b0d24d54d1a35546884c7d3e2264ae3e8d1454263e7758829d795555b4344c28d772ba097d3295)
(k 9 15 0x14914f21344186124c94e23e7568a6c264a7426e228a9912f0910aa7a48550eb4568d0c68c64788b21d51ba488b26442a9e424847511f3ad15a2ef2725d9431cd393a868984bb2a90134468a02611a33917e41a0253aec8a28a2a97ca121253ac4899de538a73bd1339d043aa5a4cd0b010c6779092ab46c61fcef08d5fa2677a2ca1a03093450e11abf4042a90a46a9c4bca3a7bbd1390cd40e226d225088d689d65226c8d46468a5ca92864b9527520250a163a17ca14ec9992f550fe7795221299c751a7526685588d107f274ca2a90a0bb50a03092024dcccd13ac744b5034d9de35c9b524a74052d17680c25039aa644cca74292d4cc8fab709508bf464ef29e424d4a1a0c9ac4ca768a3496a1229d098c881a6653dd52d4251a77ac55a1031a5de4d8809767b54a6410655425428d096c7ca74cc38c24ee4b425daf0946ac52b0d)))))
(br 75
(k 9 13 0x3145698aa310d4a814e2295668d747d5a03da659aa762ccc4a9464b49d2565393668a36662b4a30d125ab187d0caca821632d87ccdea10956873969d42f89697d4615b0939a7c88a5a4b52143dea4d4999473f84a358a07590a64a3a7ea1839b16564d4a920253656c599c4412b11a1a322b438a566a6904b6870f6287b1cca34a94e8d66bec4ea120bead314991fa7a98a2560ad18f90912a4e91a1d55ad14d91743d2f1224d5415355b1f1fa568ad62d0d4e232fd315df030892658a2423450f1d56941243354759a05358a5425e46c45414ab34468fe11a951d50e1a48d2664211ab17aab42252f3ecea4bd1d40844c753246b165a08d4ab34428d13a877c76424748d7aab421cf53365e33468bd51a26cd110268bd4b5aae17d47218eb14f214e8d10d3f5629512acd077c748d9088d4388d7aab5161ea6925f11242969ea7ed048698a7aa347e87eab5eab1101538f56284094d366bc142658a3f4ef3155a4d88896477c8497a8681538f5102c508d62c3d1968c753b13)
(br 68
(k 9 12 0x4b5768184ea1f03a6a64466064cc5d953139fc44346aa40c2563689d05321329505da071b08aa3c4e82ad14e46da215a68d662e84a366afd0f122665d0496a422a66afb1e23f93aa72361e481a7682d146bd490a123ed0996890becd17a9214b48d8f74b626fd12d90d35321764fa9a5d0e6ad08c9e317346623ecd17a88cc0e128d9a89d26a275a28d17654cb444d5a234f10789748d41b2e7a3c4a9226bb96cfc78a5a2753e4b6822752d46d3622c51419a8cb44d522ab1b44da228689d04a942889a845391b68a35ea236998a989d148508d688a1b459623626f54e8a30bfadccc7ea862b65f1765fa0c21686a79a9df1b1324650a282ef3a853a35ea1772d053b1a5a9f95b8dd066b135691b23e9582fb444c9a3312829895b2a5a3430d14b4923acae368325a50636ef27a989670e6759590f1841ce1e9942686cb2ae4e82635d87986662632d0a32f82fa8ceb418b87527e8d93a5f296399772d2ba98a430f4c9110f24e8e68d2630f68c4d8b1d)
(br 61
(k 9 15 0x19a432ec22282aa4cd21891335772b0a97e89d828d711aa766c6c689098c8c54245db46560aa34a12c52428c93d466229ab35f7631ae19a951dead31656232cd2b4334d6c57da8c629fa11aa766909344a72548494e68bf44b6224b63ac52124c94e418a734486cd659294b53504ad965a4466acd7dd0c414bb13a50d2a4c90f46b354e234a926c335053bb165646c96a7b110a98dc144866a4f54525a9eb153588b35f73328626e6646c47cbf35e36a323a34637430b16891f43d33037e881a747dab4344cba18a999c74538fb4893a3ed5221e8dd0d3340da28d14604a95a737d88d68c3c7d9a31ba188d1a28eaa666344a781ac5ea0994fc6c8da8c88a3a4ad01296689531d14e9f8dd0c9492d8885f1522648d689d63b330613451a235e30362cc42655a4a866a1a99418995194b1ea8c883688cd19ac534657631ea1faa94a90f1a254bf53a22e84cd44c8ee425a2753d484a3288a559a4b58b4365843d5af50b19ce5a1ea8d78b141119a98a8cd8c2561f43969634fc56cee4222283255471fe56cd7d8cd23ead2a425aad335324ab144693a7a88d4849a88d4ac459a0611ce031f0e64852b66c458afb999051a2f520a4c895a3e8cc14fd68a5468a1a29ccb26e0a9d1eaad12a445196884452b435393d252f511b191a32b65b3445d1a45d2b0c268c7e0a32c9592ad112a4e91aa78cb16074d)
(k 7 11 0x11350c44d36a19d5351034c8689d50e1a2752c53a2368eb448d91f29e0689cd51a11b44e824fa6434606506268d04b5327389ac52afd1334e89d0d14ec74ea40c4594ead1f6a920665b451a11643df74308d5951d54ccd62f510e4e92a1471d10922681b453640d3ead254ea4b496a7c46e869992d3f49d89d049988389c753228c6893e7a94b51d559ac0c23a794b4e71309ec3d2d4c91321f0353b2d1ac5))))))
(br 107
(br 93
(k 8 15 0x1fa25c9985b342171d5292d5a9334650b5688cc4c1c66689a169727a85a32a56691315a5accd193f45a8b5a6c2e1a8b07aac61a444f566888cb5091055a92d434cd2b6132321b3314148d9a96c6cc607b25c8899e56cd2470d85845a12067a0a8d332b7ea548293d1630d5a91b4cc8ec8c48e3b19045cc5238ec2d5a0e33344c899ec84a364251b3d8b4a64e323049ab4913ac642849aa449511b9aa66470b6684d5321cc973aab446e6a44e0a957eb4458932255fa474b17a89925a20e46b15a89a92b09595c6e82fd2364fd324cc576231320cb945c754aa925a2371d23689a55fa47484c2d1b25a2b71da089768c4d5a0ea97897254d225ea0c4d332d5a890c4c44e831b08b11741899418dbf54aef)
(k 9 16 0x9fa26970349622532346a5e1b330a742d1a2468d246b186894a349ec8e0b0f091a365203d9133d78a360b1b256909a22229ad0ca30f728c858883dd328b3466b139f8868859fc442a6229089fc44e21d48d68cd44ac2d2e1520c25197d2a9912a12ea768a364627a8ca172112141aa422e264794e0692363685a2d06d152b34235fa5a8669fa9528689c3c4151a4755a15aa77e99a8591d3f44695a334ad53cfe268b0fd22cb59f8ad334fd8da8cf6254a91024a8cd2d5526716a54bdc3bd5a13f352a59a4156aa391877ab4cd10b669fa11a8b42d2386a144266a44d2321646cce1a44dfa9512a22d1b0521a1a65a436164d60a1e32325a9a87186c4c95a6a4d5014461b3346ad52e1168d0f12350b4593f143789471b77819e831b28295bdc8dc5c505468989346a2d531d1334591b5389aa3a8b095cd5e31b8bbf54ab91ee45885a2c1731b9a9521168da35a2fd10f688469531708d41b4636f59882355268bf42429aa1b0b45ab4459a305448a30f743517429a24744b51b8b81ce3b1b68a3552f51ea28cf74f846a8e1a54885bd5a29d0a33dd3ead216237358b84d51aa31099abdd3e2048ba343896b50506995491d2346723aaa9eb0f68b3646bf0cd9192a2471708d52ad5522d4469de235528939819c9329e8610a66c8e1a8111729e868990b9188d4494a951ea5287342d6aa987886a568991252a544ac4d506b552aa5ee20a7a99b232248ea9423e8d435de334b111f2f8ce8d54ad546cb))
(br 101
(br 82
(k 9 13 0x4747e93f4251b8ea8d0314108346ad5521528d335a2046ad5526899e1e11d44e824c96aa97b87baa4ef23a66c24fb0cd23552b51fa6691a44d1b8ec5d46214a321ea928ea091b171522d5ea66bdc379a26781a3c7e9de1fa469418ec5cef8d87e8fd8d8fd8984e48b1d8cc5dee3f517424d10891e4d141ad606870e64a91d43da20b23f4c533c3c9181a9c7a98a469132825067287915fa28d132641cd1a458e87ec4c4f4d63bd0d9a21f43087c162e8d141849412362efd03bbecce43e2e26b0928246c5e56cd4a880bed0922efd141a191b2af09264e71d77887c2c87c148da964e442cce73b188ca167789839a248da96879399ea0c42e1e77a1c744189526e4ae8e838c833a048723a77232a1a6e95a0e16cd688d106739899344ef4320a4d59a123177e917264d18ec4c5048d474505fa21f3d8ed0e2e414cd7d8cd06b1dd131d68a0d52af)
(br 96
(k 7 12 0x14e232f78bc741228e9cd039a931073a5c753568881a1e46e3a06730a044e6869f57c5c87a3ad182a348ba0668884ac61a10f4290f53c3442c5c3ab463a3ec1ee815389cc3da31d7a88794643d03174348486753c0e0a9d08d29e0a2c48794b1546957a361a435de235a2b5043c75ee578850a787c8c45d3a0c31746a8d3e22e96a35de09d4fc1482a3606c5)
(k 9 15 0x34444d0368a3445cd15484caa4d110b4cc0d3af5053a360607746aa65ab511a11d8d88d819ddde22e8d2069d4f87526552c504e99a9f13a5a89f66b446896aa93387745c5a98aa787821d024cb3442da253932264a782a744e932b50f5415a25aa2e3154e8d818475325a93a771de3153e871323bcd25891a1ea82a748d3153f175185caa4d12120eeb18ba143f952264d129e061178dac50af522e28c4fa066899d7e28d0327cd14394ecd053c0d0a234993bc4c866a7d4f033f8871dc469329f51845d024b51d4ca7d52c50ee3450e2354eb528c8c68866b450e286274cd2d53189d1cee50c50d9a5a88d27666a058b3f8b8b528689b446694344e8e770b557a4717068ad6864fe262149d1a2b533646a7878772d49527e5aaa4315024452a08ab1b35523f46296aa998c4dee4a478a333513d8885aa2e68cf65244c8891b199ab348c846563351a3294456b0d0a1c5c33a9e52fd05a94e8d9a8345629d10e45dee53a35ea29dfb3109d3f4cd8b90e10a6299a4ea7c6753c8c1054ea7e2e2754e14f0f20c2350e3b9d56b4d819ec27da245cd1468812743dcaf8baa4d18e84eb44991f62a62e8d7a8a32140e691c3e2e264a781a74688a350e2eaf8285060668a428d13221c30abc4055eef2a51b2d15e5490f6889d08343a3607055a8213033f8fd47546692568e9cc4652146d0b41909958fb50e1e8eabc7e91e48c4293b0309d3f4d2a34f91b11a8e8692353ea30fd4fd0f2a48fd2d074344d5f1722e4fd1d77858cc2a1abc30a8d3e8709588d8babd2a4755281bdd8a89)))
(br 95
(br 117
(k 9 13 0x54c741169146a22588ef2a63a6513240ca999829a0c2990333cdda2751214ce221a65250c99286a7046a2cef9ba870914345cce3a851332675b4dd1a1325391611aa742cd53e1dd372640d2859bc2491a9dde1d48ea148f9119994f4326e2228553c644c9331624ce3b3745c2c8494e404c13b858c25332673926e53c0d173513253bbe1aad232548a1a32a781899aa426e8b99845ccd4f0d1399988ca526753c0d1b0510a267554650b458264eb455484ccea4cc2c85a671113299a3254c761a26e3a91b2911699c4490a2286a6446a9e060868d286a4919236aa20c91264a9869d44653a10e7554d15a21d48b13e8109f22e22ad1a2344e291141408fb18c22ce241b44eaa910621a8331903344e247d0b0d18ed248f91d85cdcee435ee53a644888b38871218831c4c208b3a9c4a18868324639cdda227cd153a366acd0993366a828998e867212415327707719d1aa78182530f46cf46691b352ae2970b4cc739b8cd1cd4e0f24e8a199ce68d0739184693439a9e8627452d3b0b419decf1d689210a72ed332d053c848dc251b354a4236124c88d6892353c75dec5)
(k 9 14 0xa30ad314cd95ccdef0b1176698a3d61e99bec236ef40dfa2a420d5268a34ad1520b187947174e97dea50c1333354bdc8d97613a5da648d8197d8b3110b3dd464c89927426335549a28d7e8fd13785c3446e3a2371da2bbc46d032edde42d037bcd55a8291722f5b0a34f95211b352234d81bdc8591d579761768ecc63681bbd8a8920a568a76695745d4627c5693e6299b211ea6299ad108d2a5ea2749ca360a62c5e362b453b14265a2cd5d81cd4e27b177e87362c6c11ad129dfa62c0dde26a9f10a2162e0b123522ad10a26e7356a7e6a45ca09312451b3554bf4a09522328b2a64214e4ca3442d16ad81854a1e8d1193f516ad14b569527b8bbd42360613534a149aa8c849cd3e4747ea6552c50992362e4ac62c5d3e2570b3150222ea0a2c53a1228441a66829f9a91d11a41d05522b4264e32b40462a0426656142639a98a9f083468714caa4f6cd7bc8c8289f45e3a1558da06ef4344f88bc6dde81cd439a06d122e68c151a1498dbbcd140c428ef58a3b0d21a819178ebd5054e84fc744fa1a81ac48e884a7e6a2e49f86a3481829e6b1b2ec9ac0dfaef5680739aa354623a852422366a739192129d0f28cbb7da7c4251b0334446d032372d46bbd8ac1))
(k 9 14 0x11f378ba1a4754a45c77cb426c7746c356ac1068cf54a1849bc5c909354855518612ef46a0a0fb46c8416a8d96bbe0215268a0c49bed438788f8c2830838baa423c4e8339dd4a54a0e6ed125a0eea50ee8d226122c68350c54d05a2ef8eb144389513f51aa50321a8e8b53167ad120a528d162abe6e254a927cd11526893f630b15aa8d3327a8694166c0c13385c352a1332663ac52d552334464b558c3462c75a24a4cd2522d5630d0698cc160737478c518aa916a9f05a92b1166b45f627e9515a5a88ccfd9a4758ad127c9a8cd8c891a0a8c9ed8b03538fb23aeb16a62c0c2c51d7588923aeb4988496b0d182fd81a3c226fd4a909212fd2554a26430606fd1a222e16958a0c84d189c755a0d21a5332d5a89ea5a7ea049927a96c441e55a9e9faa5146a0a5a426164b509345d689c758a9728244d0d4a8992271d5684592a695a89527a7ea5a811d6991d71d628ad4f4fd045283638d82ea2e271d52a9ddebb)))))
(br 88
(br 101
(br 130
(br 117
(k 8 12 0x9a106a536a7c133354f91915e23caf2baa66e2a44ca7e4f2b2769587f2366e27c4595e4f97e5725a93a1d3246422e3a8d5385dc652b2a49ba5687a2d6b0d13d8c93a1468f2bd1a273190a68ca351611aa7ce411a9347cac116a52be73194a92b2568ca7b1d1270f29caf5492b4f44e8832754b1908ca0d4aa94fc5c4a8a721d4a0e32b49d6d3e88b0da14e439b53654a967a0dea712b45ad61a4dc338aebf116a3a1c87a9d1a13d9392795a3c87093cf5194191921d275fa7d3b03)
(k 9 16 0x1273f4459f6af11b49cda7ea7c8da1e2d64e0defd2a55e6b88d95e6f22c28e4f094fcac1bc837e95e1ae4ace53b24c2b6839ebf4418f53795e4f926a98d813f5b54cf44fd0c54a4e1e1cc4f96f51d5e830a9274ce9313ea393c5c26c4294e8d15e4faa63624c41a3a730a941abe4e13d5491a8350d1387b44478bb4393a22c6721c5b1ae4f90e6d10e6ba753621f3d56c9d0fa9f5484fa2c2aa9c27e2e831354e537be9bdfa22e8313b0f0de6713a56e728721ea713a33946d746c0c4f89f8683f9fa9f13f170854fb46364351721a9b15268afca88ee1dda2214a927a5496e2ea709ec5cd17e8fd4e8f51f4a5548fe9f8787ea7c53b449e8a1cf673170ee2fe2e4f49ec5c4690a54c354f0f458d71ae93c34a9084a2efd4293a2a54a9f5186bcac49d6b0d116499361fa7d4f84fc9cfd43b45761179ca8a9d26aa4aa229cd7a2c342a2a79c91722e53a966a29ca5a2bf44593e2344f9f4ee1528d2d44689f3ea2c9d3d86ba347e9f4da136d71aea70a98ba7d4b3d81827e6a8b26aa726a1b67b170839ea8ad1127a287f2a65a53c45a326f212837e81f6729abf52d36a544f916418fd51854a0cf6424da9d0d79e9394f4fa4e5493463a1e28b5ca358f23081c341b5367ea944d9fa21e6d4984dcb4fd918fd1366d81a54de0738b9160e2936383ba2e069d5f90f1ae1b4af95a54137414e53b0303d927279589ac0dae87c356a12b0331d1720687836c0daea509340a1a63c751ac1))
(br 122
(k 9 16 0x22ef708d54a2f0f22e234b53eda31b0c72a51a46df645d6aa30b516ad72fd521162a53a834f813b198b9f69d90fb5a0d8f430a91a27b94f0f3ec8ca5ab511d54bc496aee2627b0f252b5252f18191735c87a33030b52a51ef7152c70b5344fb94a2eaf1194a952bb4187dc9d1d12a49cf75489d14e7da358f191ee0e6fb93c5c2358e2a48d8b8d123246953174184991ac727c41a5445d06a91362bcc741b46870f063a0e322651787c0e627b14e27e4e29c459a2751a235d2786a6422e7a96c5e1e09945d3a4a5e29f1aea78182d49f93a1cd75d8f11fb350fb3a92d4d4539af1d4caa45da1e9384fd523b9168d538a94a56b0d14e46cce4589f1fa875db444fd1b49d3e6b86888d54cf446a930d4b61f172f8b51fc4d94f0314e5a976d10936b846d3f8ea1419d2d879ae8d53aa45d8fe3c4474fd789073f1529aa3a7ec6d0a9f23a8696a3e868c6d0f10f03469359689f1e27d235fa8b28c8c40e824f5a25062e15293b45178e88b08b1eea98e840d1659254a0a04a97ec5e3222f1b22f271176bc0c21cd722ca7818d73f452d171d8bc6450656819a2465414762f0f4691945c2451b1b08d8ba330f7d8468b30310626c8d87b446b91b43cfaa920654c6411e598193d2068368ca56aa511796845c3448d224652d4091643d274fc5c3989d1f526c7232988fda0a6b035f91740c8192b1922f2d4356ac1)
(br 126
(k 9 14 0x8b29eaa26e6b1326b0310a4b4aad052a45e6a830951a27540e1e1a31328a94a6b0350829e330314f13788849a29d31c45e328788ca3dee63a5485419ec688a93450a21c639ed2a2141a2c73aa561e1a3550ea43a52952561d495639298193b1d5a30f4685498e6891681cd449a521419ac6d0343a14778a1d058e818a99ccaaa0d03689d57f311a25f8bf31d413449c922344aa8717248c5d1a21a3ea8aaaa0ca122e68916bf28221d168b840d0e8b6887d11643b458e8d3a89f2343bc78b1e9e20683291a2752828489f6894424d8e5388b5f93e2fc9f172c74189127e6b170ee3e94e31cb0a7cd15088b13ec72ed7e22ec74346d18e81b451a8742878b1ca724e1a58e7510f4998f1714e5089d31cbb4191a870f1639358b85da0c63a350e6d4ac8c9a87503ecae8281a2f0f4a88b9168d1d57ec109e8ef419589ed06064ad3d8b88727e9b9ee8b42422cb29e84ea7caf1a92b178c91721c81a9c2c8af21d1653859252958bc64818af206a712a938bc3d1a06d81a9c81a7c33a12bb1de1ce2eaf1035393b26a81ca66e27d0e1273920c29a7d038ba2d42a5)
(k 9 15 0xd7182af2622ed2784a641cd0f0b29ace6324ac91c3c8ca0cd74ac5c9191935e7ea91de1d65da4eef84a2e3acaf6887705150c8e2a5d73745cf7458a745cd110e8b853907177ba2c6890f234688315e4d89f2be165491ad108da188d49c5e1e465274d44f8428db1945c5c938935dbbc9b94e4390b52c731072757b45431d10e21da21d6a94c8c713249d2343c249188775b46aa4755522f191a28ba343d9d6a121e45d8227c4fa1dd6bf429434648d2844d8b2c2632508d14690f40d7f231274793e5948ea8ad1426323451a21d17345422a4acaa2aa8a9a2b457eeb3a832baca90994a5d691a6c48c48bae2e10f2322e4d50eeb84c643f9163698209bacc3dd61aea721f1791a3487a324d4da424bb1b646123849948bcac84c65d6a14a893a2e9e91396d6421d3634a133507b9772d25b0f898439af5f819030a97ba3c43aec3babd067b1766b88b2c2a89f65210f2740c27606d71363450e40daebb13622e675389b6bc3eb20ee7f26c6b9773584c8c3b91658551879031ddae3492b146d79ab045488f21c9b3bcce26e93a3c93a1d76265170da1b5de874184a99d1a26c68a3c96afcea0bb1d68b274ad2d888712568d10e9b13626cd28b09b3e83aa6cd2d194838a1c459d4132439c4851b5061a29b3a9044e51621d2a689a40f73aa3e5621d77099abad6b0d))))
(br 93
(br 90
(k 8 13 0xa5418674d844d1f191378c9af0320ed11199f9370cf2b75d74fb0526a1064db5e060958834de7e8f206bf3ec155206d25c9b6bc15a277cf48292e48c7b6b882a541369575cd53e0952648f95847c4c3ea8c839fb5d532d12e8393340cef0d13a89b10e7d20cda254f73f12d99c1c26da20834cd655215c83a1c859ed2b236b82a51e2a57e1d44aa1d3677d644ac47cdd0725a91a1c8626cd1254ef33d14544ea4b50e2549f12a4793e7113e2555b43a6e5227c5451ea926e0a7d0d12566a77c25d70d)
(k 9 15 0x41c971375088b4b9335f93f789b40839197f3524689c645f9064bbbec617e41c8d1343b1c11f193a899a2626e46754b90b1fcef28a369d444cfe246c7458eb4795542d103eb5d522128321293894a4e6ea11414ccea46e52f177a9445843a0c26a7584a5c1d632d76889724f2305121d0719638eb266609d6bf20625d1684c65de26d270479d475a1e131925221d1648c91a328784a5c919274660e42d2746493a168cc1dd6253072131977a852b0d09b4f9526b868b5c958537dbac49c63c654235c83b1d0626c9f92b75a0eba7d09b49cd7959133ed2b041a64a8bee4e0fa8354c1d8f2d095883839367d4c89b99c352b0514a475298387508f3ac1c41d37b2a94346264dd4aa11a252845c0e5244ca0c0cea978c9351d499a064252e236932533383a157e1194a52b072768ea6a94a95e22e422da28308391889a474f504d183a8424ec681893282671350e2d1ad9728b9189f1270717226507238dafc4183aa0c48d0e41afd3220c899072350896c4d2ead087282849a32341889a2d094b9130e645c8c9325c94927a08a0b460a8383a558efd091a0e7d68896c3441a64869f486a5a2963a4352d17f1d4c896a3a9941ca53eaa44752e48e1e4360647636d16b8d71ae12b418c9f613e499f4ad5fcc47d9139f8fb969193f516971164b9297887ec4e822fda209582aa6664a52d7dc1d8ef5))
(br 99
(k 8 13 0x234232a74683ac1d42fd232f51ae35e4660853c9c20d0afd139539ae8d2a60f0511a48dde48e1a09ac5d06851352f92e839d43790645c2b8df3b116879192ead7e8f130446a5dea20e4b88b2a5064ebf44654e1f4a76ba360b1305fa3582252959186bc249d11a949a32311ac18290f11335cd14ea5c5fb05ea1069d0bf0d19d90e838c8953d61f312b65f9de1f49920ad195c8c5f94ec17e84e8d746c8c2e4ef29e464b982fd1064b982f505ccaca70a746b5e4660c1547030fa96889c653a2e475061918c1898e691469462a4839f4959512a60f2d20e20e919fe4e54891426329d2724b6462449cae60e8d41878a2639a3446a5a1ee53430914691b56cd40f70f39a271912d113466ae4b5ad2e23413f1b98a5aa925229e7f193d91b49c49e7b051274e91b3f91b292522a62f2d83a0c2853a4688d56a8deafb)
(k 9 15 0x10d09b4689b06746a4d2b0512a1174ad269596887a3c9b86ad44592629d36136228d3294d506d104ec1482b06064342367642d23948a0a34919f4369073d8283dcfd2386c0c8696a12a8d04a8ee7d94ad45abd4539292350d2126d4ac1606c14d81fd3e296070511b78a1aef15a4151a27cef5ab0546d70ea21a757e8ef5a899c343dd063de46d17a8ef3449a88568bf456827cd791bdda2f51ef0d49822dea16a8b868438ce8b7e8b526afd414db2321613a712350b7aa0a7e8b50eafd4142355af54586bbd47e9ea82a744a4e247ad5369711a5a88f7aa0a7e9352d43abf516414f53f536c18189aa7c8caa425e564f8976888da7cd149850c9cd4c93838968919ec5cd191c6d3345c144f848ec72d15b1b43c49d3e5691987a4e2e09d8da7d0f68bd5f64d44292e1b50610e852667545bbc7788b27c5488d55532834284652d45d3c234a93beca2a68a22eab3309b23506d13a89f119267558587546a2c5ad554191948d16ef56c349a84fa9c1d66611a54a9e4629e068b08d1f54e48dde9b2669b8a9539cc275de5491a3bca92350e194694c811755298f69b2a4ea8386ad420e4e106719a8a714e12e8b4ea6c998af538a74cd168d8684e9176b046d6d3339895a748d1f5068f5489b20c53a2c1b4e619d094193943d2b45a344f9362e48c8e25c91d1610f46ca4a8c8d1949d069d81c15d6bf))))
(br 101
(br 130
(br 104
(k 6 9 0x4ac19e5653c6c3a88f41c0c56e8215e7a2354f0f1413690f0e7278e90343c87a7d1ac123627c8346e3223a730a13398c9f09f54d2b10e8e839389f43ca3a0d52af)
(k 9 16 0x141445392ec93c044189922d7680abc3f63611b1b236fd458eb13d3f646bb53880c8c57976214a9142bb9ec6c2ecf22045da863657c9df63ac8b28c8d96f8cabc8527b27127204a116397a6f119eaee129f15d126fd235276088d9bc9922c8da1e43e2280ad55220cbb0ce6f0ce22d76571321066fa0aa55e22cc12edae43ceb126bb2bc7ea8c548a36287ea84795d85dbf4a90c65190727579f45da1e6ba2c2bcbb9b8af15e8323a9ea6aa193c253f2b1d630460a05461fa3051b1b43dae43c20c938d89d7586f518a927a41942fd45ae42863223687d050154ad44e51d759354763687a4ec147860a3aeb49c6098b0f539273ac469fa8b1faa3236a905b46d52236832a546c51358d9414e61e4ac49c65d6474fd3148d51b053e1cc632121be3693a1e0fd4494e6f9c95318c87a728d4a84a873449bd526721e9388d54c041a5194088fa352a1d67b11aa0aa66f54a0c41840a0d8a28c83273534681dc95a5a4e79304a13188ca0d529f57c5c10e591b49f4695221e33a3cd727ca745cc67e846936b522ca95c89f5d83e88d3f516b91ae849194f479538549ec46cdefda0aed0227ca71524e86ba3516b908741a1e22c26e7a6d6bad40da9bae92ba6897a9c22e6a4db5c54cde7abb8884689f7ea2c136d729cdab50f626c45bf68212731cf5190daa0bf54e424a726cfd4faed4225427e329384de329f6285b1bd3626c8c89f23d8a47d375318a48d367714223d6b27a69b4479369d0f60a34d4fa520a79bdae4fa2c4fa9e6a22ca70639ba566fa0bf43389b28c8b6b93722ca0a72535354e633174fa358303))
(br 90
(k 8 14 0x6b98c35cbb88c0c164698cb441074168818e828915e6990bbc908896b9214451ea92026b8bb2a6d7236425051124e46c86064040ee692245791f5b48e83217788f0d257caf425126710a448d2836880af2144b5ca094190a021d68d9ee819b6228f54cf40af449065dbbe121dc549de57a24224ce499528314ebb08f819760c63d8ef031535345844e7e2b9dd46d79082ee0654cf41ae99459524d8888f0832ecd7908832ec31b5e328b12110f19419ae5dbbd4211e57a322be566711e7503ac6c758757bc651e2428957a0da335232234439ee2ed4e6ba6e4205d944c62c8db3129a35ca6a6e62c111a0fa2890f35d83414dc860640d0f20619c8b87b5d5220693c5d1b21629d3646c3c43d1a40d37210ce42c46c0c6941ca5a2f5)
(br 125
(k 7 12 0x3bd090732edde43d5311176282a92ed3f2109f404732424893e80c9d5e06d4fa02af548792a4ef27d773514e22ca73bd764651117680880a1d07210a9a09a22ecd1848bb051a6a0e42808a9346233d142468d18c8511a287419773557b348c939214bb8d91b54894c6c536330f8b885abda22bc8343c938af54a7c46516549294faee42f5)
(br 135
(k 8 11 0x45e329f344a908c952d141917106d1a1abc57837848a34c6a781941548912bc848af8ba0d3ec520645e3218d1340d2390831a2eaf418af46893a7ca918a5491b170795d98303046a2e561766ba2ca78184fb04af15e832362f19a6bd48ca62a09394a45d8bbae95d94a2d0913b18d5e2ed3e22c6f54d06562528b0954f86f478d745845b5d77410c1a08673048d28652a7818a1abc81ddc8d1038ca7c5c95e48c8cc0d832912311e53c0d8211a549ec6357d062efd11150499419412346f2642bd1a54a2c48ca21828d284c69f90827b214c552af0c52a636931823053e2854e142469ec359413051a5098d5f438b847c9c4fa349394750d170a1cf62ea949c49e530b41abda31d)
(k 9 13 0x8da06f50a740922fd0874594e68c7445cd14f845a7c93b463ac114681a2e1230353b1413e6ba2ca709f4ac5dfa24ed145e3a23b1712226a5469aaea4606a762851a7cef2a4cd22c24ef524efd958cd9c88b8ec5c1031d8ba9d5e1fa8e8a34fc5c3f606848a90fd81a2daebb102144a6a775354854a8675cdc11d5498ea6f745895bf4489031d242cd848a5a7735256f512240bf45490250d171d8b94742ceb49c368939ee631455211c6334b35a2af41c6449d3d4d646809358488b254d14a4819294fcf44851640d4e8ba1268d343190e1af414589f14131c0d4e29c8784a2e68cd6324244ad174a9de45d3e27c8368c655e29642a2c0db198b94348d1b49c8cbad3e46c24d1aeb0ce4dc8729ce72768b046b93628284cdc49c3ac266e93141424a79a831a9d0993c8d3e24e75a133777aec2428d8b90b50d3e49c418e7097790b1063994331c9da2424ef045d0d130d683369031719aa59d693b4632af8e840d3e6b9039ba2c3dc8ba58ef29c9f9389522f295048b89f35d1653cd606c1113a0a124e62e424ef2a629e8689c5e32af084cddde40c2049533889cdd17416b84252681cdc84a0622d099ac8d3e2530353aedfaa1)))))
(br 93
(br 119
(k 9 15 0xf34d11250506328f22255e5383cc852ead2828894190cf45381e4814b94ca72269af11e20c6895a82052f0b7d8b509740916498a731bee82051448a72d453becd321031a9c419f689286424ad0632146f1949011121134153c8440481848539a431d0642fb14e419122244186344d064248c667a20495a36a10a726e892856a102972d44191210645a5d5a11263539442ba1631926a17dc84958519f68990bc44b853a250629cafa268229d220977da5489089a99f6a77890916a84da45aa121446353d4c2892629cc6fb50c666acd14d0591b4a928903411299587d1164098303a6a5c49e820ce3dc0e9aa18c92944c94822b5ca79ac6c5189bc0c7d29e9b1978bf4938931ce12858a9c25d619e66262a0c4d271423794eeb14214eeb42d03098c8eb4fc6bc6c94c4c28cde4d9134b85194433a6e6b98c4b86f25cce8d9d6827d2c685a36504a7a5e268b06f898831be8e9b94f2b52e46dae9915a22c635c8791f48b4d89b23646ed25c9bdaf3312f8993f5054f8d89a9ec6f23e6399a9de31d)
(k 9 16 0x43beca9a9d3d13f7d94ecd4743351d3ca123155f2b11f212c523e874183e96a84a5d054d87f26c338f71921e789651027b8cb142067a8cc154f031364149fc75065a84be7f057d8fb57aa44d4a911df619c20323339f43ea0219d0784c753626b2327a4da3282c0d4e9f1e23f93685a324cc8cd4dea3c4899fd0b083a6c659a12b78cd451a42f5135ae9323ec14509417889910f49a2e0afd4a9111115a92b225e33542c1ed4e20c7b45c6450542789411e3353f85ac84c12850f0aef1505362d5298588329b5d1e2ad0a720e9a6d8cbd4348a73da8227a7b12b413f88b1027d16a29cf66d8c92314e4a9a5414dc14948a0cc44f4caa087b50ca61e14241a2c206caa7103418c87b2a2990f6a72268ca374182854d32538a63d9544d4f64d6a629e32506266711944cce2e4f68b2824d54137c6de2fd8191d283191411418dcd5fa2831b0ce18d467d13641a649995389a2e3af126290ad552d7))
(k 9 13 0x296284b53ee7229c4e51a9582b0434506879f68281dd3d68a0c3451d41c3c94a2e9abec8bc16963bc8789320e3243e3ad14b8fb10f405f69320a4650f8ea0d521a246dde9328c3bca97d9a22262e8322f0578b1429e0a252834141f48d94a22539de22d1b06da1a9e0b034d890a2294a0c8f1291b66aa10ef909438881a5e250cd4508a19a5a33d8ca9c1e25364288a2e063bc80a2240511a2aa43bc464eaa9418549df213c513358da8d9a3f453a528788b788a713e27e6a4f48ba7d1a1e29f7ea2e0b030ef2968b1de54c6de22968b22f03032c5e6b1b7e84762e9ac6c9e93a2d66b0311726a8b78bf60aa35c88c98c9aa1e3bca78cbf427cda4649f7e9192e51b050f5345ee42c53c64878a78cbf429e32465fa45d1b0581a4c3463a43c1de832129b1909da2d4129e32fd1a23f44e519a99b54f0581a6c81a468e92e08d81a2e0a5aa8d82d7)))))
(br 130
(br 85
(br 107
(br 133
(k 8 14 0xb508b425728d172fd22a6593a5a9a61a62355f151765a9722d51a4ec3c849095c82454152a2c9942576fd4acac17f438a88eae54a2548117e8917e22d725ac54273435ca961e0b940a34892945296a173630b9b0d0d1b155789d2349512ab92245cc542e502a569846ae5d71729e9785fbf413937826d3ccf495fa76361254eafdd6048cce48cef494288b9ca74284ce3b92e5a873073959234ad431c692774eb2c254a57eae61e2d452c744a94afd29e978959de1e9d69acc4944bcee4fad646254978675fa74b55984dd254eafc8b88da7ae4a788da474f80962b575c3497a3e8a9157e91a46caec3d4a0ef152b30d019ebaa587a356ad1)
(br 117
(k 7 10 0x9ead446ae44fd6a53c8c34e5e2932f4fc34e7ab913f4eafe3626c5bca723b3b4be92d387acc4e97608b53a357220278a348caec9fa2614f3f9186f48e1ed35ac342cc95a3867538b0a7a6312223c9f419e228f1357a3496a1a44d1a2341bd0ab39eb4d7317)
(k 9 14 0x344c732c2fe1a56ccb21a9929d096392d1e23992f3d68c8c4494a6581a353adc6d661094eb1c868f125d1ad191a6c968934691f15c935c9761168d12346ae44a8a72551acb8b814ecb4e8b95a9c56629496ad42d6468d68d0c5c842a4d095d852ae4cb8b98e13a4a9742157281294084cbd5340a157252cac254a50671dd028e8e69d8bb2d662a6bb235a2fd115295725a88496b23588a54555e4c8951435392b4aad41ed1a5288a8f68d08ea9e7aa54084aedf494aae62e0f6b10f64aae41629591ad61a09991a545393b273233da758e10a458a523a9d37867042ceeba6f4c891c05115ad6ca7a5e2d45ace49e86f2d67285a99492644c99c264a533c5d2f9589d10d38a02b5919ac1028b2454a22c952256a1cc409bd3a4fc8ed0c92a3b5323b3b0b14467a0df3d9d93da1cbc2c67a868b18ec8d0aa75985262a0992ea472d5da541751e4a85454126cb53d4493f48d1ab516a4f62aa568b4c96852cbd4727443e472d69909052bc64a25e12b914abb7e8af26a46845a34957e84fd16fd52ae411ab927e953d8585119fa12b54494ad38b85c91b1773f5acd425d722543b9ec1a6a22360288a256ad3868b926a22dfb3f052ae5fb0f16a27425c8b95ae4b597848ae49f899979aca787b4d6621a0ef2d69895acdfa9514e84909264a79192e8d27269a321c48112f378eed30815765f1959840bf48fa5ed324a84c652e9d6384b83dcbc4c8f7235db4c87a3e9792e4be2a63bf4a50ba0ba959a889698d386ad446cd38f82fa8c8b524f19f95948c69a961e4b496a7e8792d2665e9763a35a313)))
(br 117
(k 9 13 0x14323b130b93bb4cbb09eb154f031475a97611d429721a4b15aa9da70d10d5a85ad0d4e28eb52928e90d1752959ea621549a3a9da651c4c8ba2e5032f13b0b1031d0818e8a50de33a06a610341236694768ea762acc8c892c2d1916b354f88323c8911d47a942726740830a05067d823e168189a355e25e96a3a2e61681033a06725049e9a61e12e818ea9c40a1e2a4818e8952a44e4ce2351e814182063a2548146a0e261352051a837dabd8a314b92440e288ad53eb313e0679ed4e1e29460a44608d2a08c5469630f1091a4415aa7e9e0cf3947626a769c5c4688eb14b6a025c96d475012e67e8d101a2892c8e3a9d5484c91d54b1440502888a915242d268e9d598c5123a488127e4a9d2da19c575ca360648c4ec948590e2150910a214ee99a3acc446864c89d9292948d4f03092aa4153474c9479294f434e82a501a3a64a1a9d1b0d8791d05d1be3b0b23a24b1d4053a4cd1b2311b46cd48ca164951d27f1b43d5223aa926454a758ab30509dcce1de3645899c6582464518ef0b0999d54258a02a94e8a926491a665753985a2c8d9334fe46a746c34284b13061a12f449325d6281be4a91d54ac88192c3d3a21684a6653a0448cd419e66556132346c0e6ebf)
(br 105
(k 9 14 0x2ecef3f1522ecee8911d68a944ca12970c123460bd53e25f135da9c245663158212b44d3653a36121a2b318ac17a91530460a440754dd1d2346c243169a122a760bd63ec714f21d6645596256b312acb84884c7c2e4a32467e52c4c4e91a425124252e8a8d152b2d5e0c12cca7296262357339046ae50911b1353a442354e599969f81c5c598c54d8871dc3051a4ab4460cac599971784826da2b5112c532c4ad1e4d89d21596c10c52d4d1438d1a3acdea4344eaa4d112a8692b18b3f548b568884b2e2e890952355211a4ab2e2e2d49568c5445d2a32d5232da2a557840d1ac510346ad481a743d56a425624258a9523a2342369f175cc547a9093d56a890d11397ac356a1eb0d42840d3d3d0f522f1d9cc35034eb045a92a589228e8b5254858491d44d4f2d47ea1572434913444a9034e92342a05eab31139789e9ea818e8226873b11b1312340bd60610944d0c4251d2c93b475664ed1d40cf49291a2cc818ed3e2e19c398df3b25e5d2068d0738bc75a2a5538cb2a44da744251ac512d84a541c5962548d898b13463b150952a49d4d8d127446abd093d5967b11362996204852454e1029d1a28d4db0426d2a4e9223149d8e81cdfa95848853449118a4a89c9bd3a817aacd8f0f)
(k 9 16 0xb910a4693a54487a3bd53f170344814bb068e3447e91aa75285aa5d7248d25247171822753221ac15a88d68a5c97a2e4f646a77ac3c27d23306122a49d13ac17aafc46c8da362a26cc504ca6e5efd2756614e9d18a4d85f20e2e1d52b282acc3c43eda8ca45a28d608c51669191f4d95327d1f45c8f93f4711f31aab238c98a9d1a24d8d113e839b8233474d4be97c549a93597b06263052327c628934dcbe56256aac542449f4ae6ec15f8c128f1529b238fa36124ac54d3d1f21e3463e8d314468f2236124ea5c4f49d8b89b2a4c597acc2324da9e1a0df194e88ca7237a058ac17ab1c2c69f5787ac6c13a19e8ef54fc0c15242d033b14b139ca02af8b8246a940d1ab911b4fa563152b81844b1577090b3346663044e89ab38d89d2cc4e98ac181bd430636519764544551ab93d5523d47aa35a209294e9127e469d23446ae462bd6071f11a8088d89cc54c1818a957a357210a344b354c6c8f8c14fc0deb175f8c545c20d8b3f0a926d199d82c5073b7e87328caaa0d1a3458b1504d99647d068146b0480a722c5524d8bb18240977591a58a1368f95e950c1a98a3cfe8234b15fa3f43388dc6522b3136972729190246522c14e87ea5a9cc8c689369708357b044b6464b89b345829146c4c3463213ed126e5a2bc27d2f3f0e654d2e27cb191c7dfa1a2fd25a505fa996291f03d93f238fc0c974e8c129e2a6c55793f152329592e8acfc95841b053e305159dc7c3f93e27d2b8f87eade96a5d159fc8c628fe44c2e9159197e7e4ee3e4b451c54970c52f906c14f8c148c998e651c557f4746c24899824cd03206972a6b590320685206c5a3b063e1cc4698a97166a91531b26a25cc14f846cd68f038bbd58efb))))
(br 107
(br 133
(k 9 15 0x21e9b12613a938791522a6f57b2c2bcb5574fabb0339bd2e19c529f48a8ce454fa6f578409727d27526d31260fa1bd3a939389d69825582739aa7c254b9418832e53e27c950eb4e89d2355eb915e2bc5b87afd2646c275270f1822562a107270c71b52abd9620c7b14a32d3a29507172634aabc5797e20e8d5c93a9323624ec13ac4964ea54ea7da71709f24e2ea481766fa4c6c3f88142b4d4a237091bc46d7669a94da17f4949c5fa644b93e5fa1e2fe9309236758eb5f90f34e566f21e698d32953e43ceb4990f46c5cbac43d0a4964e47469294a6ae672d324e535495c9ccdf174eacc4256a529020cb3796aa51765a8c152cdc5296b29ae8b914a5a93e26f152951ecb08175afc5c84392a67409153ad1ebb3e8424da4252a9b1a64d8d33049749afc60833a94c147b2d1a48ca509511e37c95362d6949bd661348f1c4831ea9509569c953ec113e14d66b90a63e829a7e46106c124eeb2d6b337829accc148c8f49afc304a54788148ca50fa1f54ad34fb2d3b0309f758eb5f8bf698c11bc919f41bd660deb30de27c772cd27519392324c4d8c12cd7e6f81a764a13a9313ab346c27566eb1d659c0c4ea361fc9d8195ecb15146d2abb4c8bf32c4192a5f996c10956086f0de734eacc0b94a93a6f2fd671b1025782e4de9d5993e30526d30834f89d598f54a972eb8b8c115ecb246bb12a48d3ed31a626cd3608bb2fc9f91c6c26d7e4e89f6983791e9b27cbf60c0c1a6af4a869ca493d1c3da3647cd453e93234fbad6b0d15e10f40caf9488d8da1ab54d886a7c46afda646c93a366d21a8559883949919f44d91eb52da1ec8116a8f3ea5576d1)
(br 139
(k 9 14 0x31cc118e6d12311e689ed8e11ec760a346094a9d083408835289f9182358281344127073051ac78982358e689ec68a944e88f46b0606a318e1fe368e92b46e1a12737b041be4e1b50d3fb1d2a28c7f1461fe36d15294724c81a36294296065aca58d9bea27f0bf1be071911b4f8c73d92313d1a473b594b0344cdf274eacc2ce7a25ab34a84f4deb327a9f4e84d9a841926af468a30e29f093408f541c4ec653e831064f89320d4a27d6aa724e4687ad452724e5a1b48d4366a9514e21a9504d2329edae4e9d37acd82eb12f23c9f2bdd610a9f23c6d8190346c5798e5a91b31cda1eaeb86cd4e223c23d2a205234e9c4286f541a7c2949d50a4c5794a0f547a14af41857c344aa1a8f5a98e4e11eb508175a06a508113f277589f81a763243c40bac4293a295830323640ccea7073878c1275d6930c147a8c3d6068a93d1f4b99191d60b1c6094a8a89c8c28175abd1acb07d4f8771a2871069f868c706f20e7b63902af19641d8e41c9197da2a310263846e132368a9c3ad7225b07638c7658eb32cc668a4d1a21c7f20e2694736a1a6f0eb32e8e40895c1ceb37abc8da9c51e5668a7c3ae0e10d65cad07319a2934a8839d6af0b93593d2769ea5a9cae4feb311b3accbc18a39d90e49c5be3b491823dce42f87b3ac6b4187d65cf6d6812368385b13ecb6086f59825ab9599bc9f758b313e1bd666d0b337a543892a3ea04f7470fe1ec690f6b9378815190e3accb4fc8c0f6b9a5a76658cb75a4d3a21c42acc1d6834f840cfa9f659669d14e14f3d4f87d0fa9f27aa743865a049f4e84884fb450a36cf49d59c6cf114e518a48a71be7a850de9d59ae54ad3)
(br 145
(k 9 15 0x6f2527883c6be7f4987f24dd6cb25a7592d4d86f425072530f49b4c4c96a0fe7b96aec27469a5a7d28a4e973091a64aad4538b529c9a424db3575a7c07149d364aad5a612ab55d87724ecb16abb0a35a94ed389849c775a8f526d4e24a7f49b2c09b3ea56a2bb05da564a2541f52a9b5a89b53b4e1e0854fafc9911a196854f8f54aa9c49dea1bc94a930f4d8952a27126cd34fad5d70d1a63f8d3378d32ee0e26c4eb4c4ea64529eaa712a1bd3b0987acc2ee5e8f85997623749255a699838cb2341f49d92995a543690a4eb2d264f54ed387b1c3c56a212c74a8a8bc440afca8a4ecb10278b4cc73e8939f41bcda2eccb34cfa1b442b2cb953a944f9a634cfa1ecc117f1b236cb0fad336ad67a4245f99737196f10a7488fa84b1c539961969929ed6304c732cb929c639968714e4d87d29da6659bc9b98e5ca4e9f3d469451974d07b69a32a8cf45441f67ad3a4a644a97e6587d2549f2fda6b519617f2917f514da3214c7b32c1969f3e92646d7f4907b3e9269569c94a289b1ec8ca7e7f094e823546c71264dafc4f8f6d311a5f8bb32c23692bfb5a643d52a2e4d346a9c4d9496994fa889b07d9fa76d34ec94939a657c9ec9ca487b9eb4cfa4fd4d09f93cf5497a8bf09b3db4e8ab586c0c4f96649d762ed1b4b5a608d8fa8c2f863a9c9737b4c255a6bb898b307b4d84350eb52154ed313269936bb878c718e6d0f54289b10a40b4d4a24ca316a43d069b13649b4cfb3d0d35ac34a88c7a68a8a8c6746c4992e5294ed39ea3606d1)
(br 79
(k 8 12 0xd11a271419671b16a18c51cfe42accde1ea4dd1d064d45aa6d7e53c2fa6fa7d4c9585a8fb3dadcbc9a820d0b359e8659f4951c657476984da33410e24dad60e0de6597e32da6869f421a83274d365a644348360935435a6a710628c9a9cc2e74786a0d8211b3e92b2b10a3da770d69ad64eeb1960a352b2c4664eeb31836c245a8dac1212379269d388b50a536b0536304a524a26e4e4d4a58f9ec3689a9b49d6094b1b09d52b2da61f4424e29d09395a36274f6c70eb318b5424e21b536c10a58d982232834eb2c1bd4a236b53691516a639eca53e8419971912a9e8fb1b4eb4e8e17f3f27a86c6c9297e1b4de0df0d5ab045c91b494e216a718ca748691b4356a30437acc4969e9e87120e327b4e92529c20d3ab552b4e7703)
(k 9 12 0x83aec5dc4c2eca741946eb34c4fc94a1b0f69b445fa7e46cd31a33f898d1838991a6a73461eb304cb4d1934626c70a32ccbb9b8a5304b31a74f10669cfc59afe361bc598da2fe1a99182a711a36a1ad10c14d89b2fcda21b3f14ad368ad652304b353c8c8b54d8b35f8a51f4598dabf69cfe4b030c72331b18ecb2ee262549909b4ac25d641c2ecde538b92366d435074aacc214bb8784aaee26d1226c7698a1b2c8795e5dc4c4d976eb09b41d2a4b51315e5dc3d1b6889d2fd0763b4c264d16982553268b4e0e12a34d3a6f29e1eb33dcbc4b52a8686f4bd664acc70de8690d5989d1828d63ced961bc3e8da4ecbd0d0c145676c7698bb24ed121a2552b6392d2965dcbc4acada2d3838d317669a65090c695c34424da465274eacdd60fe879d6cb25abb1d70d0bb1e2cb36a1a43c97c9d3ab312b5998283865a5f274e884c54c141d1ac711ad18983acaa295a67d0c134e1e379293c54a6d0a79ed8e22ac733915699828d14a758b31823db1cde31cb34c88f127639bcbf92a749ca1a44d2bab8c74349d3d8d1a795111b090a595b4c9d3f89d10946c54a511ac147d1e0693)))))
(br 105
(br 99
(k 8 14 0x12337887accd143c4c5192e41d26b905fad9174190753897ceca725e14f2f9db2c1fe76fb41d5e08724eb6bf29c8ab2c20ca749a47078e8539f46590753c5c25da28789923246d10c148e1e7dafe121f67b246a708b839f69725625665a9f1507b5f997238788b25f2753e0e935ca3445d06126c11ee4a0be7b598c12cccb05f8bc1e3a2ce261f6cb41d5e1073dcbc4e54f59a0e0f6970deb3a3887d76231711783a4c5997e22f394752b838b31ee1f235ca745354e598fb4393e232fb41cf609395c548b9154fbec49c1d5e22eb307b6586f59c3c0f648d3d2b8bbec48cf649c1d7247d2b029d1d3efb2468f92395c3e1241c22ca787c8c6596b8b85f3048cace7691a1e2695)
(br 95
(k 8 13 0x22e81a6a68a1c344b38dc244d516b903d9f485a464e42e3a7592334652245032162da8ecfd0ea93463615e1070b45ca748c9c24d238794985c749188385bae1a29c838f69125c454914992e8b2464e52725e1622e0e42dd70d1264353d9192f035ca342a4d127caf13e1f48d68c245b67e4fd3eeb8d9033443ea7caf13ea2c2451d354fbace62470341caf10b54853c9d3eeb86ad4838a940cb321a8babc5990342c60c5d0627c4fb0488ace4a919390d2cc599831710e4b892c364e14d1b32e2f0b0a4c6e2f078e90325c24d238b90345d2e8b5c92342c41c978588343aa437acc4ba1e1f68e216831c4cb93a7dd69d)
(k 9 15 0x274bb08bc2c871be2675a125da541bd2a4eaccd122e9a88b5285f0df0d40c53d1d86a2d1a1bc37acc418b28b4e86711f959d7170ce8ba1c7b12219e566f4aae4849d63adf66891d12b0912aeb11d8da95664240c69307d95a7b474ebac9d94775a4e3f51d0fb3d8d89d9d649436cf64e832764ad254f64e4ad3d759f53aa565846e127714ad114a2131b24624d2375c356a9b1094a93a23ad152acc4d90d275d63444f62f1b12b3e89e9f62e9d52b2e1e9f0c142493a94938a584bed3e2ccd117275a3b0d8385ccec8d8eb5ca44528b99d8cb172fb9386f1168d29445bc50d8993f24c2a51a528a544c914a9bdd73908b3ad1a4ed1b3c445ae54b1d11b8482a3274ee7b1b3c416e4efb52886ad432d1b9ea95d69f8b89d9d6853044a94a0cb9ec9d138191d09f33a95a3290952956653c7594b3d8b8952469b295a31b1221223ec8e268e82d6469b41dd70d1165293d22d0343445d0eb342ae61ea712e87896c54972964e838cb37852c9ca2c1d2612643a0e9511529616cb548eb1765ac1c5c9960fab92d60f0b868eb23e4ae1e759277da5421e859f54acb4f90b22b0f14549c1c958fb4fa1e24e0eb50fa27c4387d4fc9d0f65a95a204349d41cadd683a5441d2a86b441d6671ed024e8a39bc75a0c1bc937599d2ab90b9469474453a21eb98a841a7420d3a8128e9f10e4193e957593b12a4fa162550f1b0a94193e9d52b2e2eaf)))
(br 117
(k 9 15 0x12a6f04ea4d358b817c714e8f54ac5c4ac1cde9f047c5cde43c86c5d2aa7036a0ca78ba1a5a814a838ba3d1a4ac51c9c8c29383c3427d260ff2d4348d41c5d2aaf0424fe952a42bd2a54a0c435329b12eb312a5aa3e1e3ec23d524fcfc2a5263ecb54fcac2551e23c24d0b4aabe6615285a3c9f5ac360ebb01ea4989b3d517238690d24e5469e37cf606a714fa387ac354e3d53d1332b4364e9f878469bc8f08d47c743d55240d1b0f08d0c6953384a89599a3437a66a941abc4e9462151b2e442c366a274f5388a523c4e50b0d24652a76321f407d9ebd636a51ea40e7a8ca75529f8bb2c4e94e2670743d1618c4ce0e87a2c93cd43191941cfd52435664653924f0f8189f9ec50e7ea988d943a4cfcf65325673023ea678cfcfa4691d4e98c9c94987977032ce5e4cc4293f4b51aa71514688d378c621e1e8b0bb9b84c93a839394e49d0f1773743c0c6594ea292714e1073d43cfe362649faa28d27ea722c468fa879b89bc644296b49137489455ad461a2d693a0c9b906874eaa64611d318df071475aa46874d423e6e1848d0df0749d06083379073d949a3ccd02475392670745c349390f2ee6e4dcde49c5dcdc40c3d0f031278694723a49e8e6f4eace164d51d14f0d039c9e1a0e72781897a4f034081ce4f0da387340d0d919f4428e224f359691b3c4da48c1c68f2b1e247c0cfa107274d511107472922a54f2386ad42229187da3c9cc625d0751c40a2291a8f27388939bc4acfb1148c65907475492f41d2712759d1d2385a753ebf)
(k 9 15 0x57b44b39489313e9196d1f526b51268d8d88193e93122b34ec9c8d95e13a91458978191b40d2725d3eb913a275662d5762cc9ac8c4dad44ba060e72759a753f0915224e9d59848e36a940c4eacd220c62e49d91a2c24d3a2750739c9c4d4e64d84f60e7354c6c3e8b34ec0d3e214839f576f52a2234b38d98223c832fcb34e85d89559a1c2ccc14a93a488fa93899474ac9f24cbb1f423d13499669d23e47a5620c9149a3612046d067d7e90946c5429efd499764ac84c7d065389d2ed7f2311b19c957e8fd4eacd7214e3791f419f453a34848bf4ea5c2fc4797e6f4eb0410b470eb2f8694745c6f4eacdea28c4a91e5fa4411946c24af8a88cce67e8307acb52ab309d5988d09d599bdea13ab90399532da3bd4ea0f6276899be72af13a41d1a2772b41dfab909d1ce8ef54189d11a6313a2547d2748d7a9ec89c4413aa39388f51dea11a97899bd2317029a1c7b5f8b328d4e14c6f1ed2a272fd1f42994691898b310e3452b3ea0c0de532323f9ed2a912ee1210793cb41bd463d9069d107418f68d13a4b9464ad0741976fd5cc8c578fd2461472393a75722fc4643fb45069584883214a3927839f4408c1a3a75ea9f7db1c34493a7d5e27c7aa4ed15f8bf18252a4eaf1723d6362744ea964e152a557a7e2e25a8321249c832ecbf5cc8c275722cdea3d50611a7eae6731717223f5384893b05ea4b449d3ab991a7d8e0a589893c5d237ac3c7a83f93ab9918b907b3051ef51733909d235eb0f8b84a93a469d44eae460bd4275733912abb43b1c849093d582176874244d93ab908793a1ef591afc1669d5c8919f48b97e9d848c121a850de42c9ec9e467d18220cbf91a75ea1ea29e4f0f1ea2a69e10a632a492a7a9d2864f1752a7e06cb)))))
(br 107
(br 122
(k 9 15 0x9b27c4eacc4d88bbac4ec0d3e59c644d90d59a5c435364353eb514d50893a1e31d356a5591d5482869e43cba1092ed356a8f81856c650f598428ea3ec644caac47a9a48cee12d4b48d2ab586aec1264fdfc6145e1a40c81c5d4a40d174e84ca74a693b0314a1528fa6a3a4ec5e1e2a447c0d2309d13a9323a8aabe2e22a8f81c3d1a455232cc4562e275670f0770ef0f59bdc3da2aaf55846a6c47a949d4348795e49d0324f2343cf627440d1f4d43582952460671f69a8f52aa56acb0eb5591a3dc8ebacad4f846abc1824ec9cfe1855e938b9331261023bd56662d4408bb3bcce47490eba991a2648723d763dcc127d27371ee3ae362461264f4d4a56a8b8759824bc648d08da6a6aa92fe7799a0e1a434409f48d13e9d08123cfa4693a9b1424b85666f0d54aec8a88d4b886a1481609293053a938187bd4c4cc6c7baac46d33aaa330d1558688555ab4524a4c94a621a65505320ff1b127a4bac94c0cde9d59afc06f1fe4a9d0a691b8ea2a7d9baed424742625064a5063a6f4eace1e0e67583bcc4a0c9454c761e9d558499fc4d91549abc24e6e292834dd1ebb13586a14869233ad5624d0a2068324cfe8d236939ee99a4649d2349a0e08755d4c49d069f26221e530375841bac504de671fd669d5f84ea0c45d2941abc39a8291a7c9491b0e72946852a47294e894a0d2386a6c06f948ba8fa6a1abb0eb4e90f0e23391eeb46aad6ad1)
(br 134
(k 8 13 0x56aecc12362e4b33adeeab04caccca166f7aa859a4725019506d1838599bc8eb45d7554eafc68848e4a9d254ca0b35692a6f13b2505f9d51d4eb46aad309145c7d5f9a22edde23b3345cd14ec641de1df3391a6d826582e52e5595f3345cd16981be731d107999a3554d5155fa34b1863999198188cc0c965f440efa7d1d67b8f7a99511ef6b998f709b3eb06062547d09d5f93f6b69d34de2068a9824b87793e83255d6699a94b12f49d3ed31a70325c69c5426c9ba3da223681a0d7eebac8d340c971a707081ced331df458c89f69bae225444b9361dd3b4d29226693a6c759a69fa69f427cbf1969d13ed381d643aa6a1ccc1a687388d1646b5)
(k 9 14 0x54cad172ccd11964251b5dbbc27ce6408689ecc1479730310317e68d65119ba365c85d96643d365fc0e521a7034dc812e69a6d034ebaa511ec107b4f9023051f4d81852d0f40d1e9b13340ca547b2cbb779f416654d36568b923294b368855b2cd177897304b323cd113e68a942558223d9608352a7da668d644b9234f9962046f294bec8d36499672908f4d88f6588c891935293ba7da65ac8f5f83da6cb368d36069d0bf10ad37ba2e4dcf79a84b9324eb4cab2ec4292e1b532558854eafd66214970ab75966bb7789d236559a6bb688cb19669a7cb3057c6cf715e2a4df0f6593343c50c6d76ef0b94996646c57c3d9669c5c1fda6d152c7446ccb2e4da8e857a06cb468659728d9b446ccb36bbe4a1962850f5d9830303395f0f6588da8576ef3e8af30481b2c1828f2bd970f8b8a16887d0da468fb0307f5cc5c94a36d1698972ac8f26e4251e3447755a5434e6e8d9b42bc1be069b13769a7ce6137a6b445353665976ef26e60a3703479f44d95e1de9b8d830606cb479568d5a9030935dbbc1bd6612ac181859b0446cdebb77ccc2fd6646cb90c647977378185dc645daaddf090eb5587f5f8b32ac9f69c5c4a53723a9ac6d76558ab24c9f69b455b15)))
(br 95
(br 122
(k 9 15 0x10f4dcee27c9b3390e2645aa6c9321c9f2764e2fc8c3f51d4293723cf13e8a946c547b13a4fb042ec78a5e7e9387ecd55213f3f056a2e7e9385d29a818798c27e4e4944ea7caea061e938b89f22b0f07d94956bb6890f2ecad11748e7e9992593893d752523e1e4cd2794a7566fb1fa2ad5a1971d1fa2ad1b35548814d4cb08160aac2a596831027889f98894a74f10fe2cae4814b81f6328160a4e2e2aacb11a464a7bc4fa5ad345a8b523526972662d494ccd270707d8c93ec1868931269d26286a3692a527b0839884fa4e530704fa15264d84997d3b23688468fa3ba4c49d2e2ac8326d829f0973b95645ab6062a63b8d31d0838694124b498ec9c0eb4f868adc9c4c9274f8e97c11b2fb466243e4a26c4fc9e8217c68d565249453d5b2fa6455a2e3a9d1273c4f63490d2748ea52f12fab566f70b95689bc647ba463de671d1ee4dd1b35548634cd2311e55cdc3189ad85499f9359983ed356a831472bb1d99a04918f11479dad5069f1333c60e47529465ee20d2308d4395d4ccc6ad2671d9ba2e1a43c419720ad45ae65e4c61e970a0a2a81879773708194a1a2b66b2781883524999337b8835264f0d24e5565209649ed6a3a646f8ea7423a25d250dac830d250da39279aab56626e41a6a5ac345461a1068fa69f4879294d4aac35068d041c8d5d9892724e9f94a741165dcde8209f41a3c65a488b246a946883aa4a0a93274ec75a2eb)
(k 9 19 0x5995e4bccd1b43e3a84bbcfb3dc5cb4c575414cd093463aeb12715f076983463687a671d2e4af778af2e48b345ee7da120d1a3a0cab27c88a1c1ef1d549337888327c41ace4e6f0b33386f2e5061a4714fa1499a8220e93c444b4c8549e293ccd41378852a42f90727689d5d7551076988b23a5c95f33425de285197b86f246559a634cc6599334254141d1c7784b4246f5988545c74504ea9f75d14424af779f623a60994a17bc944f9662e49f28a2ae6ab37b9093c445909516924de6ab3758599fc3aa2c458da24566f12361b5ee5592345966850599950e215729703bcfd074886d5caec998ca293234450aa2937116ab9abadde2cc45cee59b4c8ba0e22c857b8f125c83aec59a1425e66166858da1ddf1d176234f126755459ee2668b9dc78a0e8b69ae427cfa51410e6577cd532465552147ba6f3545bae1a4d445a7cb309710746a2d72d31e2558f12ac3fc6c445568b438bb22e4d50f1b06543aae1211a7f11b43cfe4ba4c1dd264baec267597889a903a4d3d1a8b5cbbc3bcb3998ef10eb327d322cc9aa6eef8490f2222e52eef26b3741d16eb8aab48a93a2e487428789254ec9c4d5570913eb97d82bd5656cd450c944acd10df0d4d53675059a3cab48972857b859a2ef11e24ea1d091a2af22a29e8d2b66a08d22887428850adacc55174f86892a5d1706d42a1e06b969bf42066d3453a2069d4386d04b9d54d779a29d4d84eb4425d3aef57834ebaeb234788970ceef46a6c46abc498eb7886324ccb206eb479f62a20c81b2c32c83a0dee0c68324dde69abc4388b24e87209233e88b2ee6e51c8b2469f2edde1843a9399aa223dc8893730a1d27ac9044b83d9d53e27d326924688a8e7d41bae1ab5))
(br 105
(k 8 14 0xb313a22f13425fa86a548aa3a86ab44741bc5f4a916ad8a903036c762a92a6b1726ab7ab24954d4d62e957e91712b46c5494a668ba561ab90d12cd3a146b92b4cb045a1d4ab38e859c4c59ae459bac45d134a8458de8b8379dd5a8522e37a55729717249517345961f46f24c8c997354a96a878688394189a545352e295258b853e5689a5d0786ae44a8eecb3442aa8525572284ad2549112ab9294fe284b90cf5543ca7a0f1d25483a950eb37ebdc7595a2962a8e8ad1dc8eb45fa0b31379aa5612fd1fa8a9d6ad2d451a3e959153f5f65984769e95bf596a58b8a514a3bcac2b5fafb0ad8ea1224f0d7594ab37ba7c20e33a54d122ecb8a88ba0e95868839158bae445495a962ecb12e33a2e22b17658848ce9743d173b91721abb83a544c51541d2ad17e883a571527c29a6d29a7d8ab440fa832552688c356aaf)
(br 101
(k 9 16 0x3f4f549c3d68250a33031033c62a156289e27724a9b345fa3045dd348bbf420cb69d1723f55678892a653b037ac3c28e4e1dd5249c4f90ea527487bd493bf5a23f51522a4d515295fb3914d7a9fa29af541c3e2eaf1828d90f40d3a3061223687a068f21d4a2955e09ba3cfb090da534fa468834388d55abc3694d285233ed0f3e88f28caf46a962a23642454abcbb8c8bb1a2af5089d214a90eebb0d141abe1ea58e88c9e2232c15aabc91a324cde31d86bbc4ad0f4d90f57881a7440d3657d34f640c4395e27536ef60877a1c49d06af059aea0624e81a75a254a3d4a1de5495310aef26e47aa4df190499f4549bdde0a9378c68f2cc938bc3e3a30459a85191339f966f118230626232c157ad61a10eb3109598a9254b3a0aac598549f455c2499926549be562952514a92abe2e26caf68c3c528a59a92929f355989ad3c899de2e4c44795f3568bedfa13a2351f0f13afb13a4688f275f6d108f419035584ad7447c0c11e8d3790655aa63224a9aaa4d17d85a9dd030faa9106378fb47cfde2464ab23af1879ec21503559257d8af23d0f14d95a1eb53ed2ac111d234de2a44695f173461e43c1fa8f9aaa44a50687b45f608f9889d92a52d129aa95aa948ea1e43df60c28f0fefb13af128e3f8e70f418931f69d23c4750a8755acdeaf7)
(k 9 14 0x9b21c4392f138aa3aad0879568f8b9de5a89ca3b190ef9c93eb5868869f4b516a957a8aea0caec3d3926e5589ba1e7d47c544f90729aaca6b3741c35a226af73bd0f1197b9deab117476330d0a0bdd564761ef50a5454aa93e4ec360e7b8f75095647498893a763af587b4566eb23a25dea4343450d8fbd55e0b57acfc7a87aa3d6ad11a234444666958c933788256228f27d6b0d8383e9075ca842ae8a75c643e9075784ba2d335c93375bc478a9a0cea686794a84a48950ee33d76522bc67a6bc4fa25c84a3657a1e20632a10a6518f633a3619cfa0b936a5d16f18ea943ad0f212fbaa87d14d9bc24eb50855c4c55a6aeb8c81dc973d8b337d3c998a51765313266eb788a53ac839d63451f1905ca94ee4248b4bc3c454ee4252e345d6ab22a5291529445a5c2667e5762a22d4a7f36bc63a2e4eb06f41c974d9d71912e8a9335c933758759d63af186ab4528759b447875a3e9a7d8a9151f4338faeb86ad5debb)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H4_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [] [103, 121, 97] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
