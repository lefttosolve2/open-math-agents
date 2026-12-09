import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1`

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

def rootR115 : Nat := 0x81000020000000000000000000000
def rootB115 : Nat := 0x200000000000000000000000007e000000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 108 ∨ x.val = 115 ∨ x.val ∈ ([89] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 < x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 106
(br 117
(br 134
(br 91
(k 7 12 0x10f949e44fc8427d212430f3ca7e13eb169c142f4b1338bd2a4b13a8bd2a4b18791356a2c8289f12e51a057a28c959074fa1e795c82ae227956890a0a9723aa350c9425290a3a8523aa9878892842f6420f60a2148b58c3c9f83a9c459724855225ca32429f9a68550856a2c459f441d3e4851987a1562ed083a7c25e4289c3d7213f4a49783a7c2e63212942a9c4a4deb983c3d6244c3cac55b09)
(br 93
(br 88
(k 7 11 0x1da67272948fb3b6333f13f27df72d20e17c6f859da10e194bf3f1e427ea249cbf2d7dd6443907464ce075256324dbee5b3113e2564fe324d9bc3ca7df676ae413d464f8a3379190a39fc2c9b338a324ca190f4ee329f26cf27d04b9074fd0ce22d6a9c5c43d2e41d3f3b8c90747d3709)
(br 144
(k 6 10 0x53a12314a324a84a6d02494a74252abd23210b8393695929198488153ae4a9109408714989b18b07b8830c1d094a89b43d4f4260642dda99)
(br 136
(k 6 8 0x9b29c4da167d0794f90e7104f2bd1f43ab417c2794e879f89557aa41bca79fa3e4155e20b3f13f0fa3cd2e0eaf498950fb94a2e7923293c153eb9)
(br 152
(k 6 10 0x94a6a8ccfdf61f685a65da46428685d2d32ed83a1c21c8c99e7e2970757a125649996a5424e85a64de0892ac9d3ea3)
(br 64
(k 7 11 0x47d2720e45d732d10e0aab54b5462be0b390a34157319232969439ac2496a723ecb5ac87924a9da8d051463ca5a5a92715f2582d64aa1465e994b524f05464fa2333b84d844d825d32c509f8bae4f220f4b1f681a0f594388bae5094a885a4e8b954b927d1f51887cb433ad6a1c9c9685f938899282fc9d25ac9544fe2e2be8683c760b51)
(k 6 10 0x76c5d3b1db294269617a4c9e484a5440d073b67687a1eb20bd2d53e499327923a50c76c1e963ed0740cedaca1c4b6b284a56a271))))))
(br 98
(k 7 12 0x9ea0a8320b0f2b41bd0e498990f26f8186f7d92549ca39270f2d6a1a0f1d82d4493a3e8e82e52e53c1672273058c8ac8978292a672b21560a83b08a74d5170eb4b095959075947493927a39274961e5ac6724e8b94e8f14f4341e3b05a8a044990f4392b43d2b3103c95f474a8952a4814591d1521730f40c154e107592ba26f07b5c753321)
(br 92
(br 79
(k 6 9 0x1131f16a539db0740c2067938cd433840955464f5055ac9c45cfb3c8fb96921849075790945d2747d471904464e819e56a9b)
(br 135
(k 6 8 0x25c9aa2e255219d853c860a810d35391e4252eb114e4b9353b51eab26a1c5192a65282894aa60e93)
(br 65
(k 6 9 0x2169714653cfc29c97838a316240a5e131f126509075488ba3ed342d466f25a90a7a4ed1f8c8a94f4769f6414b18bc64d39c8972c454a4e568f226466169586f4260eaf)
(k 7 10 0x242971a65091f4ba044bac43c96a318b582a4c40942559263ed353187d25caf22e858c8854d885205a7390ed4d89faa5261db1f51854a6c2a6922a52b83a4c26e8ea337882ad44d96a37a8c40b4c2d5272b47851d3940a6c2d6728f09b8990b2a60e95a4d5e75))))
(br 94
(k 7 11 0x25a1f56a448939bd3207d37a8ca249c2560ed342cc33109b3ea125380ca67939bd3226c5663ed30afa3c2d2b211324388343d4e29c33a6cde1f653a148290eb54f821e968ac1d5e71085a5d3f2f896a5d098f89729e1e1d471214791a64dc24698f27d4f86349c45a6cb5a0e84b4cdeb112e8488312e7512e4a99cbe1070551c254cf351a647ea31d37825c9569c5c8ec2c69a17075795125c9529e1e81)
(k 6 9 0x8b0823ca0a8f0ea1f44da0e712863a29c6f3b61e870875091d51841d0e82c3d4e8123e1c453a060a9f))))))
(br 125
(br 140
(br 100
(k 6 9 0x117113052b4512a13eb125e9536d3454a922a67e12b3f3ecf4978b147844cd4955185167e8754ab423d1628c43916b18a8a4a8c45ac672204ad4cea212a850674aaec5b50e1bd2aa90892aa8e7eed)
(br 93
(k 7 10 0x2a456c467e5ae3e8711f439113b4be4fa54938ad3b67e22e7d2b4638fa8c41d2a28c958f92e23e972f9570faa3378a326618e7f074fac410228d633f3ec144a92d368b93044dac4a5254fa25c4962287568b127e296928727e96a55db2f)
(k 6 10 0x2675f53d1f1473f20a1554628c51a3cea23ea333ce476cac4cd1f83876889254c71f51a7c30902c527e20a938182e47d51a06729593d1074aac48fa8c4ad3a36c153ec1)))
(br 136
(k 7 9 0x4f49d11f27d0ead12e5dae44f49d448bb4a8368f2875692b2572d5c98c4492a3e8a322c79568712b4338be9512a4d65e8f9059fc9576176952c49592f0f24acad772d3b5729b1924480bf5f9ecfe6204f9fa1d5a3b572a9)
(br 132
(k 5 9 0xb927cad0b1204958f92597aec56b242b4bd92d44898a5cfc56cbe4b35)
(k 7 11 0x2a4192a154c5c285931315a5c93a44d372515217689cf496ae45c89f5d89f23d8325938c122e5f0e2609495052b4e4bb40cbc2989cc5d3f3392b83860ce52b2ee5e6f62c148f9314a5920f258cad1f1765191328cce45cc6be0f2bd1165ecc458a6222ce2ad9a85f13da4a7c8f04fc957656cb64e11ead5490520a414de4b4798fa044b50222cde14b2d8fd058b15))))
(br 131
(br 140
(br 144
(k 6 10 0x294c5254b913f4989faed4a5b99225cbb5c9f4a18529f6828bcf45c92a4bd761e6a578cb44f941879e69d)
(br 164
(k 6 10 0xa111649a5e3c4b147ab41f52e9f3043292a368953e9091827d498774f54a2a440a549792e4fac5dabb13d3784aaec970aaa976b2447cb8ccd2e819097986d1f458bb576b9)
(br 129
(k 6 8 0x4cc2ecfa5693b4de2a4de9ab122e49533a089d94a3b13172183112dcb221c4fcecf345d0222d0f1bd522528bc452b3d)
(br 139
(k 7 10 0x14555d514094b1d12f84bcc2b476ac458a052e4a88fa1d4a21c09681a7a555ebb0a89b4a9439422a51e4f49ea5ab14b896a9a9e9bc96a3d2ac90a72550a25499ae52e788b1162b90c63b47253a55769f)
(k 7 11 0x2c4951da5c443a067a27e0a0e24194f1d326de1da37b249f4aa14568a75892af1162578812bd361128752844a1d4e2e505172b14f89324a4bd4d8483690a4776a1c308fa76a7ca74aaec458c9474de23b05538872c45390e37a55daa9)))))
(br 98
(br 120
(k 7 10 0x4ac8b93744ca795c5453a268fa7e2545d9e68112ac912aa58bcb45389e9a53a13d2ea4c64a1d5221c879bc9ea1e933252b2912652857a557627a95648a0c4c82a544092652a9e1f210d20fa34a249d296ba294879e69d408a59089da8e6925679a045749d4f5272907d3cb252b25)
(k 7 11 0x79324929024f440c949ea9e2f4103252e874495d4c843b25522149912e895ecc42ec4c94b0fa089929a9ea94f249593210bb27f5d6085dc949294f1d23b17a8844933472dc5c88ea9c92a5a87ae4a61525524a899f4398ce3cae65e810898e8935cb068224a5dd644c90f4e84092d2a7d1559b87353c7412e819683ca5d7a24c973eae64305))
(br 92
(br 118
(k 5 8 0x49a22a90ea11eb72a6564a61f132c4508bb26e5a95)
(br 130
(k 6 11 0x26c87b4cb701bd270f5490f69892cac9fabb0f5b9740de5a9d45796a9fa589f1a6953985d2d442cde954b9772d13e85849c3c975b89525da67d09f26d5e29d0a1e487a0437ac41bda65bc852ebd)
(k 7 10 0x1251a636d749792a34ca08f26d588d30fb4190d344090a26c976989f5baf42ed361d50f698975bcb4a2925ae8634a5171a62ed52b59e83c8933a8af2d4794fd2c4d93e4a9cc95a2e9713e858b54daee5b11)))
(br 146
(br 105
(k 7 13 0x12945d0521c298ad348a52b65e265826d043ad622789823c511414276232f20ac144888cbd5a50d742862a16a7182852b25e260d241f53221eb70f27d4e8f150c8420cde4e9362245065ead4baf40debda39923060a4a5e295)
(k 7 11 0x8112e871e4951e21e50227c4c92a40abe5681aec82af45792e25e97438ad3c8ed4449f4a8870ed4aa7c4a95aaf5dd442f5312855e15e5d85da1d834976a223060a1931145420425d1d5ebd90c2c4ed4a44d2f56882a1289284848bd3cab52e11d4bcbc9f25e20b4b95c3c5d12b43ce61f511243094b911819e2794e882a249f21e9d28582b7))
(br 86
(k 7 11 0x2bda717113a0949149978879e9c6a298c7434e8222d6d2a445adc54d5f0b13222d7a22d62d39885790f530ed439c43e83cd15160e28776bc45b83cb4e3e57a848596e69916b1a4c542931d38825b155bd256244d4312eb70b75ea2ed398c2424cb19886345e7a4393d418698795b88754a3c8babe261d48745d2b11)
(br 80
(k 6 9 0x9ea164f51d21e292738ea9c47692524a7909f56f05052d0ed38e87d15e69c769210f3cadc8b8c63250ed39ec544f9362155244d6e5262a257130879fcc45490b608279c65e2be274916e54cf63aed)
(br 74
(k 7 11 0xbd4a485a2e22e45c2cd325cb48b8c93c652ed22e42cfa2172d1023c8793e86f45c857b0525a7691f17b214d94769c244d947325a6252bd0610c28b5e9932d78885cb62242c4da16c976cc49d9473265243d178289b2a6224b496b25db3d)
(k 7 11 0xd32dc34cb74b9364faf42ec7350cd397873898859a67790a644fa1632464a1d134d8bd21da6b52865b9a6889da2dcd38aac44b51d5a9525e982305da17b151365bbb65e25e76ad48e9dac12f4a9898c13c45e9522f56e1932f69c545a9521bcd32dc6996f415e8d32dd830513621c81295a61ac634156e2948754c467a89))))))))
(br 98
(br 130
(k 7 12 0xb713b2123a4a93ac1176798fa4e85494e55282a491725e6f29ea29d8ea0481a4e8a92d15f15a4854a2c95a3222d36af9c89d2a4992dc4dab61544e9f454ae65e2763281a089b045bce5a22e7a95224a913d348f34aeb29d08f4595e24d3a7d78881a728b12a40a9c4ea658313)
(k 7 11 0x648f28c88b98898cd683132261e4c946643031e62eca7a0e42041a947da6c84928ad29ef3458fa3ccdf3d818494a7a6c844192a4d64a53cf61e4843ce8a96c5c48682254875389512a9d92c3e3e29e7d056d3e724552d79a2c568892b65b1711e94c0c13a3ed75259492ba0c3e26f1))
(k 7 12 0xce41cf52d16e204b16983e8a75ba3c466c620da66f0a7af9070f029e33392a502af9e858d24579465a9391cd4e811a695968a70a3699bcaf5ec14449176982ad12d326cda43e5a28c57a54579e69b5ec244b50626c5195e83848750b595a3e0616f294261eed)))))
(br 92
(br 93
(br 125
(br 147
(k 7 11 0x82a929aa1c828fa1faf327e97c1502414851e56219c84a0a8cbcca485aa4ca584a1b2f4397c80a128c909465051630d4988721286cbcaea1a49503053a43c86397ac52e2122060b2d20a58bf4828871e4b197c35360ea32a1c84a32829fa86a04851f5466f21a075849298694cf3a59353cc95c36b224c6294ca33ce0a425d29f)
(br 132
(k 6 10 0x27e8119e28e7f0b12a97c653510520a67d1e669792f4167e28d3f859f44a5234d93f8c84394f190589d6da9b97c34a7a6e91a3e12a730ca9b09e9993132a1e5efd)
(br 167
(k 7 10 0x45c102a32542562eb196c64465037684bd4b8bd4494a569a97c628a3549367596c4495a469789797c754c4a5d443886d1d536b196c3427c33a052a0f3409bd461bc1bd0b510cf40cb5621318c851466237511faa8a225e6d21632464cb5122e2549e464256a31732cb50efd)
(k 7 11 0x22241e16256327d24a10ea926e22ed11740905958a913e810a9b18e695292314a99fa1e0e4141d4799fc45368ccb4304fa4288fc650e0cf1f27c6f22e829824665b6725f5125e4ae0a5f40bf428e168c90d21a9b19e4fd0f0b06d25563199681f53e9513ea325ab123e97a1dfb31))))
(br 131
(br 79
(k 7 10 0x510fa794b42130343ad4ed0e925a951e612768795aa6c485e63b666435210fb3d81c64205211030512f172984ac04e93084f61e96a054e48499a43053eb14204898ba060c31910230cb52a23296c5d2b58a0afd)
(br 87
(k 7 11 0x1593b51113b277093ccce3ccb60baa7424c6810e93b5029b1090caed40886a4319242c520a90c2cfd3ea4c768424ed1f96c1b8c263212309cc7e98a425a667408769d44858a7e9f430a1283212790fd91a56314fd9999d261a67d2028698469c247e9522b32d85bb50e95)
(br 103
(k 6 10 0x1fa5483f5094965f0369a1c2d54f21d52930c24eca915199a76fd338f24cc3e86192a1da695095cb5da2c4851e6129b)
(br 135
(k 6 7 0x9329c589334981fa0676970e26287b54854c85e621295242a509525ccda650c8ea834f14a76cee0687)
(k 7 12 0x4a4753cc4bcec1f4a72a4952e8b50d3929f4a72562216b0b314a9498b8a8b2149484c75195290b2a5da87136538a79365644dbb676814b83b5367e95303296d3438971e6930b152521426663f6061f48e97499a97110f2368e6a569a1c9f2f027ccc7e9949b26696a1225b17425faa543905266875388b96a84a9e4da763f0c284ac4314fa31499bf4ba1337ea12655050288a1d2f1f)))))
(br 128
(br 77
(k 6 8 0x6d0798688136c948e8794a90d25e8fc750b09086cbd1f4386f4488713f0d474f21418fa5e81a1cdab5)
(br 68
(k 6 10 0x2d46d4399e37c2c5293b5386d21a22f5f4ce7b274f95447c979bc9aa7e3a27c9ac7e764d52f8486f33c2a860976ba36a7e4e6310e2548ba12818c89727ca34bca2fd08753887a1d2ad3)
(br 74
(k 6 8 0x22ec534c69d34fd117939fa43d172827b205a73d1261faaf408c534e8249cd30afa6a1ac53c9271a66294c8598a699f60b2b242a2923848d39e8a2c5ca2c25fb19)
(br 82
(k 5 8 0x45c4990f0b0fa36c644650ec5266033a1ca340d462e46612fd)
(k 7 14 0xa307793a4c7ea3234d194b8c52227e98a8ca1d3e2332113f9395f0521c629e5267d1a64d6321dc8fa1c9a90da89bd4610f0f18a5f49a143f43ce3e3ce7e17e8648c69c7d2fb18f350e4e7724e7e91769cf41e5412d4c68b92f9d90b0fac5276d382cac3ec652e10d93c1443bf48c8af0b61f4cf3f1560ac54f89387d8c8a77ecbc93a167e848ec69da7e7d8cc7c939197ea7d4681)))))
(br 116
(k 7 10 0x2566a286814dc8c1029721e7e5791d84c2c6982a4f72795909434b185c14243258592528692a7b218787142c90a6e12f30814464a12e4fc941e62234e42b59e84f92e5326c4450e4fad49d83aa6e5f09868438eb1109b43a77254a491c25db03)
(br 134
(k 7 12 0x959a7271a71124eb12162d4a795c84b18814455e6992b1472353825b4b4ed0351444a89a625c9596ac62e2c425b1740a545192a12ad358c8e12fd0952c612ed0d39087934d6234c82cfd215449b0f2b192885953111464ad449b2c5da34c4389b3c9a7111a7215a83ca32b12764648ea53434f99f210e2699432d34f4dcbe1303)
(k 6 10 0x4aa5f19032a5a872562e13f03102214614ed0f1714e99852a1e2f2f08110e4f9862e958cbf4939277e87ea04c18e89b1122e87d0fa5d40a5c378673ea7c25c7340a9e3f05))))))
(br 105
(br 128
(br 77
(k 6 8 0x6d12abd1123c8af3a8da49cdf2515e1e48567891c35218fc248e91347e1a3683a84d1d4f244cda8f5592120689c3442c741be4e819b50eb5)
(br 74
(k 7 12 0x10f12b2ec9c9ec8c11943a5cba9183f6766310b4ed2ebd09aa7a5d47aac2ea6a8730ccc52e0e1768a4852347c42d1e67c0e761ed3511f4b9764f250814d50a156ef0b09133b40c7d2e145858d681578730f65599c204e6af67c5c17b191c89aaf6820fd8ca3c3f632af20f1f40c248993344e4e4cd2710f898cf4164e7bad8679e492c1444a7a6ba5945424fd4361610fa096b82d744788f5ec9e566f)
(br 80
(k 7 11 0x2dc2ca3e750fa970318eb3329d6e4f449e3a4fccf9e91457ccf9ecd50d3d8774cc3b8e6a755a14ac8cf20eef20e77d048ea7a83d648799e56cad9ecab9ea33352ea1c8687b1ae7a43ccf2994b10e971de277198fa8cfa073216333b0d72b5391d4ad0721e5786b67cf56a81)
(br 75
(k 7 10 0x22477a1c918ef938bd8fd6c1358ba1d2177882a263f3b0e98ba0a47e7620a8520a7d5b90523e6b5ecac4289fc84fa27f074390520a890969191f4fd6e7d5e92b41c5160f1723f0940c2c5b8ba36882c7d3b0d32721d0aab)
(k 7 10 0x44c8784a1486a7a5852b4f4f22230d1b512b51562148195843e272b0855b90f3b10a2e91336aad12a70774393b42c466168f3e84fcee9ed2c89a773949d0205dae9fa86c7c27b3393bbd121bc85a1d1323f3b0de22f3d4663a47cef99c9d0aa3)))))
(br 126
(k 7 11 0x6d1f562b712e819dc7c8f8a745e1a1ec9b25e58ceddf3923e85a0a41e661bcaf29e9da5e2e14f4ed6282a0d4f2b1029782052e4d9e5058f84da8c558a5206764dcbdde25c9b2964badc26d4b42d0f5126297a860f1d055a154e10319099c650e795285289d9756e558f6852049aa1d420c221c8ca626f42ccc8cc5c86c252b0f)
(br 130
(br 135
(k 5 7 0x43453888ad5568f1563dab219c791cc854092b42cde95)
(k 7 11 0x1132670b40c89a0647e764cd214952d85883cb47d3ad1c5e840c5dd222eb10eb2724e42e421d47d215634f8689795ea30ea8f0de9b89ce42d4a705d222755aaad1e2bc3ea3c2a65a216732a642939bd2a1526f222b54d88b9146f16e409f4538813ea0d2f2b11329e8cc2d4642d2e4d87d136751d223caf89a0e81a08a7c2ca59362dd2f07908a320e42a5d831d))
(k 7 11 0x4850b1d44f4b590a1a19e9596cac99c3ca5a562862e5389b84c744b5368785aa6e3a2849b0815acec27681227115aa2e7513b8b96a156b526e431d0f623ca79d8a755c3e1aef0cf25e2e10e973e8478754dc756a21f2521e4ac9792887a3c35a1d6b3d749471f4bd1371d8489713b42d0e67a848ea1e21cb142d2f25097a6c97a5e3b090ea139889d53619e7b1028750ad61b03))))
(br 87
(br 133
(br 118
(k 5 8 0x1133a474cfc3e91328c4d8cae9409431d107a590929333899d432a32495d30f)
(br 90
(k 5 8 0x779d286d3c414fa4143ebce4e4b83cc050547cac202475e74b498871e6814bc1c9b)
(k 7 12 0x8ca9ea325680c1c474bd809845246d8e9079689b41e1a3a417a9595c04c32523a1ec328e9404c2879a843a84971e652e0e953787b29ef329ea31450cb1d4bc1c5192e7e85092f2b8691480a1a6140c5c7e851642a11e43c94295808a111f2720297828ca40480c150f0ea77945809e7218c8398833cd2f2120a958971ce03331178087590d2e0e7d081798652f42057a95748909f49526e0309)))
(br 149
(br 126
(k 5 7 0x27a82ccc97888cce0a20497284d64cc40a4e6b4ac5c2065e28483a060aa7)
(k 7 12 0x9b11d40b144cd0249aa4f312623c4f92e8124e968c9252d5364b55d2427d0999bca73990f4ba058a1ec81126254ea6f0812ea9d522043d926530ce1e481798a127cf66f22686902b5111868446ba8f899f64f0503e97b398c8932548f11e040c167a869f5265593882a7c9729c20b5d485263c890aba93359f436824cf31be0a7dae917869330df275ea558a24f252d53701))
(br 121
(k 7 11 0x22705093a04939f67b010a990c1c38a0f09119809fa46612102e94661e4260e03ac04849852abd27c424c2232a325cfa41d6a812dcec424c29395221e89ce4a9ad8ef2a424e430724293c1477a4f0110738c26967b089c9e4a5a889c9e129b)
(br 137
(k 7 12 0x2a676810ea25a76abb331df4b9d90f233015ea544067a83a4c9e919848c54660a17b19809ac779190c2812a51e1f4a9152cf15286c1427952754986520276c6476c1d427b0b54863a212ed3a83c8eab5426029b)
(k 7 10 0x2544249f27b0f7ec344993b408a33d93624c7b1023dcd44f8f74b26e1aef14b26cf21cca396c778b74b26d2b070ef9e9218c893c64934094227c9da5ca5a4c499ecf22762f632815190949c5ea7a83d2c466ae4f55da08408f5195eced2a494b50bd4ac253701)))))
(br 81
(br 125
(br 79
(k 6 8 0x24e8124e7d21a4450d7793b7ed3c999114352d7791f7e831c2499bf4a5c350593a249da7e93927a386318539293278f8554b41d69eed2a229676fd07558af66719)
(br 121
(k 6 7 0x20282a32bd21693a7e4bc3794947c9c37cfd7b0922e2048fa1ca79366f9f8609bc9aa933b05d4394937a864efd)
(br 128
(k 6 8 0x2167d102fd2f4a6927869de1e4517ea24154953e84ee7e5455597a05fa49d0912a3e90a3acfd7b190ea0ea6fab8f61edfa12e15cde812157a9b)
(br 65
(k 6 12 0x10537aab3314f37cfc9fce486aa49d91f4487b102888de6513f8fd569efd1394d6664ec0f2a89833b8193599d7c4e5359993b81d3d1e48d358f8812c4a715247e728710a5494f9c9be7f19)
(k 7 12 0x50a1c328ba52876c7cf6890ef999f447c8290e922b8ed20afd99a04849da88a9286a1621b038c9de4b52740d364fc9fa1a96c6499bbca905584a0a8ca1b2721a52ca996a4e9b3790d21a96a0496c444d9deed10d8c9365aa3ca2ac689919266ef266a9a790d938206932d4d9be7275)))))
(br 133
(k 7 13 0x9f9dc7696a3ca3c869da6f14f86853e7f0d829db3910d818e940d3f7683a5db3f426aa29e76cfc7e9da55306728325a6092d769511db3f868379db3f0611e4752169f0974c7484884c75d2f307924e999bcb5a898217a8ec9e122129b49e3e4645851926cde799fc047691e4ccde4352d262a7bb672798a697b3380933119999e44650e4d82b29a9da61508ea872726fa7cfc1527576cb63aef)
(br 129
(k 7 11 0x29f274654b29f3b13b1ac3aa6e1a16f3b26e032f0fd0c23e861a7c64435019e840c05121847d426325b9d847677090eaed2d5368f27a27b3b5b9fa4ec5bd6c7e9ae1a7483e8c35b10d30830d6d4f3d8b73b127ad82e91c44956766b8ca7c2d8ce30494a3aed3d87b2d43aa528ebb68e44c49e027e9da10e44cd4858e9ee6615193a7cd6ef)
(br 121
(k 6 7 0x89c9c77a322d5362d45e95c8fc764f012264051393842af53610a93af6330913f49e128b82a26ba5c5ddefd)
(k 7 11 0x12706b1ee4e9f24f1d13674a33090bd4f89f475defd23e9f9de424fd2f563ad89f2f48b97afd3be9643477c5c3be6635af64e2dd190f249caa4cdfa5a8bd3f6329f9d9252d410242af65e2f63f094dc043da3a2249b3a84d96e758491d16e0df178cccc434eb278294b0d63dc9c2265eb711d4d4bd97c640debd84a6e0313)))))
(br 75
(br 121
(br 132
(k 6 9 0x13b52c16e5e48e96fd27f0b0bd2055b97a6c938b58593f4bd2748d36e909a9fb239f8aaa4a6d1d3350e92f86f2c48147d264efb2322042046f5ed1d3707)
(k 7 10 0x14b43c5ebec43d0b20685d164240d0f42d05938b7ab641e173f8eba48b91d5a89296b0b27aefa584851d5abbc5aa6e0611f36d744d9df3d1f6a8955505059faf40c2671e6824fe4a42e2f1d93c048788160842d0301464a5c7477c9e2e45cacc2c8fc154b232a48bdc2c82c7e7e2548160c9df6fd))
(br 125
(br 128
(k 7 11 0x4dcfcef20b2705050e5ec9e3e21b278293f3bdd2672b226dd2465df570d2368f24cca8c9d095e892ba50540a3c426327793b6293b2772b465fa10d77a247e97b1993821e7e3ca130d10e3cbf4214ce2148184af5372f)
(br 79
(k 6 7 0xfd40d092123160b2725a849093a64f6b21a8882263ec5829d2670b1416668189dc7d2b7e850676891197e93b96a0422333829f58b07)
(k 7 11 0x55c450d0ab24e072f12d88ba4409fa23262d1ca7a4e0653e661bc8124e4f0512786a3e29f11102fd24e9d957191430d1338c93388a1a879789b2a44b502c5102fd829d339266414bd0f284ac51e16282a3d078f86321c589d23f222464fd0e2889027d829d26727695c1e7e83)))
(br 129
(br 132
(k 5 6 0x2dd0b24226e0f1d15674a0e277075ba7c25e87205361f56f01)
(br 96
(k 5 6 0x11d12afd256266fd9dc1c1f58a5bc0416b019e9191f5fa4a5daef)
(br 51
(k 6 9 0x41c4da2e5320e405de2f656314d623b3321b4f5598486a023169e3160e215de2dc6296e4b958a78ef9ddd487359f44ad525b93626dd226e0e0879d9372909b43c75deed)
(k 7 11 0xbd20274c5c408caed29e809de8385ac360a3f476c34ef58886a148ba4a817490b26cb741c43bbc3e8ee42d0e0da3ebbcb725c3c74a7c4a89b368ee254873ec04633f10b4ad1e54492c342dc964dc1c3ebbe3a21c932ac22e4b40b145591d5052525ade1e0619dadd3e1562ad6f332765596e4dc9440c5e0279))))
(br 133
(k 7 11 0x3a4ef20e41c84ba69e18276a13494363f4b20e1db07a5a4216b0782885204b7285d33f0e9478fd45c74a0f334242c60e74bb67e8320a4fd093b5d226296ad44fe3ae9232ed77c3c47c8f49d0f3c9822a29fa047498252ce93ccd62e23a83cfcc15a85ebbc2dd1e8791d779e43bc5fa185f5b93b83cfc4aaae25656c1998791fa95073213a4408a21f4958caf61301)
(br 149
(br 128
(k 6 9 0x12ac11e62efd24a5a9fb3f018cf2fd20a3cb14b78fccc07333d058a5b8c52de770f17a2dcfa4d43ec14828c62dd571f999052f4ab9283398d6a2ae2f27)
(k 7 9 0x8fcb44ed8a5bcfc2de3f3307d2d63e1c43eb14b74fc9c869524941e4dee95b893a4c3eadc96c458b0f26697a0a23245e5a9516e45d02791614088160a23058f94b09dc3d62a724ea5c5e1afd0c13990f9d93f43c82ccc9691f99a1ec50b198858bb676fd2593f494b53b53707))
(k 7 10 0x1d30f16274c248497a0b63b61b0f9d9370713b8f8bd4f833bbe728e85bbbd0d18229cbd41e134b0954f88fa550258cee1efd1172f6662f612212bd9391706b84af69643d1f0f2ef12a5b1575052a3ca7c35831c252abd10f484d6b79d90908184af53701))))))
(br 129
(br 96
(k 6 10 0xb523a8511d3f4c27691d3b56a8f1561fa4f4993d3f5251f489bb56e4043ebf4ed1daef43a843c9023f5263bc80bf50e9504a98477ad67a41d198e91d4a5190f71720afb7e9da9f)
(br 90
(k 7 11 0xe927b053b43a4ee4793f0d1014750e1de875090f33c4750eef4988ea1a7127aef4790d20e74a1a7120e5b67aef4f9114046d22280c744fc3536790ee3bd0b2950e4f90b2222ae3aef498415029f2dcfc3b51e52876a3a8f4d874a0e7126d3f09)
(br 84
(k 6 9 0x94bb47d87490ddb511f6255db3f1197e8e91ecab8b939272a1544438a2c460afd7d8256ab111d2438f454489d5489d050e11e4dc45d2510ba4aa85da67)
(br 132
(k 5 6 0x9b1e6809f440536bd16e4bd3683c746792a2dd1949897a431d405370d)
(k 7 11 0x23a5e8ab4790f01202fd0be2031d43cfc232ab8097a284ab8e90127b197e99c5b90e18a674a9191413cc054a33ca52dc679ec4367e174ce87509f4878ee2f99e47880bf4c52943d99ea111e67aaccf171fa4050e4650d22286a33512328681d6a30d9590d809e51e2849b1fb332324dc04528fd4351955a3c82a1a931de4e5017eb3ccefb)))))
(br 135
(br 57
(k 7 10 0x224951424f92a7913e4ac24809da4acec254f22561216a790a95acb48c96f099d905404ed42557130fa1424a9f63e16f0116f0509537aa2fd998fd16280d454e1564153e715a8ed1fa3f52d82ccc7ea0aa754cac8ea027e96a3a5da45ced2d65a2028cccca6901a8c5c80ad4f2256130b)
(br 45
(k 7 11 0x102184f29f0fda5a5423cb7498f344c80a0b2b378829fa931013f50595a3e660a0c04b195d8c528aa415833b18313539071fa74a0f2344c4aa270d84a1489896c165612afd416661d3630f73b082a4e5b135393b44ddaa9)
(k 7 10 0xa524cef1fa77c8c628fd77bcd330957796a3bcf344d3342913549ec4a89abf4ed5088fc9c5291e3a53eef5a8ef314358f6a5135438b73da850a21c3096a769ed533b109152b53b626ab16e62a0a404fd9384f95649a6680c9d6a18a5bc0424d6f0522e41666fd428ed25efd07b3796a12a7b2ae661d283a1ab549c15532b)))
(k 7 13 0x434434eb130b58f89b378609bcb5478c14fcac8691713e4ab0656fd22e2ac9f5a89f7ebbc8292f44d0d3a5051d24cca6a831f82cacce23cea3a440c144a8952060ac14fbec44c8fcacde1514a9426f9983ca54ab1dea18b8509bc8f7d91d23e67a6c37a54ab84840c344dd8c4f52b21d425593623f2ba899c09a875092b4f9367913e47537095a83790ea127c27c877e86f9ea558301))))))))
(br 87
(br 137
(br 77
(br 147
(k 7 11 0x1050ea50c04204a182c941e6815e9014e90156c242b5e22b4bd8492b2f60a292ad102254e6bd079568db5d809294142843c94323416bb0186a644c842e1ac93a8e90ad2768b012030d3d8750c986a027949ad4272a1948b5888ad455e2434a121a75829e64ad0d28248d092d6428682da646797a49aedf48aa5690a1a0df41414512d6ba7528215c67aea86027d)
(br 120
(k 6 9 0x1e42f4d6810f34e95b251025ea2c6492d4a9015e8711e55a991422f47b388d2b53b428642274ad2d52628c95404f340880b1d324043790b91964248249ae46ad5e89ed248113d5ac85927d)
(br 138
(k 7 11 0x86994f69915a751414c9f4868693e9520fa414cc843c8499e56a1e47d0faa30da3cb3d330103c9f48b568753ccad40480b25323ccad2f456a647513d80b256a7121a7487d808c954862bcc8ca0b015ea044c8751cc269e4f64343ac748ebb5021acaf98c573cc2bab41c86f48ced4c99c398408dea321acf2a9d4faa1)
(k 7 11 0x416c276a04325da2060b410c9869db31076a7475324ada5a7222ced54c445096a79a021f4b5264c941c8e83ec2d92ed0bd0fb3d33d325ac04e622c993b5532115a64a02434c916a4c93a5e89967c04e709))))
(br 69
(br 84
(k 5 7 0x3c50525a1c63a3ac1c30a5af31e23aab43c4f32e8f1569da3b61ac9)
(br 98
(k 6 9 0x79a0c1d60e2f6024b5e641c4f6ba24cbda2a5af378a5478a02444aa87da2c060e4c5013c5e6a50a530a2214a6114a79808529e5e2ad)
(br 119
(k 6 9 0xa143c52a0c4a9d40fac18abcc285da1f5e22649c8f6a186b249c883a1eed25a9cc34c21c4134393da862a888992947b24de2ad)
(k 7 11 0x17abf2b48a95af32023b4ad848809daa1294bd3990515b019c828e02799f479a02a51daa11428090138ab62a29463ab479a1ebd78c64aba6632876a84bd8c8951d4254ea64bb4434bda58bd9cc04648c9a5bc57e40476a64a11da90895968a18ab043c4614aaf60e1da4d498d761296a7261232388ed50c542925e9f41bea65529271a5bc55b0b))))
(br 133
(br 86
(k 7 12 0x11542479915185db3122a869060b5ac8de52a6b153b50ea10b57793376c449a86199830d75359c917435350318d6755a9353c9435d93c04478a1439314b53923b4f07b30d75324e5194a4a2a731d0ba9ccb62e262a4c5449933455a9daf1)
(br 131
(k 6 9 0x2f48ea4b211d262a4a5247d3b5431512a62cb451e4251e2a96b4c12650933318a83e97a2663b31908c50de9596d2c678c20ed30a2275a38e9958ed64873274bd5760333)
(br 95
(k 6 9 0x10912651dbc76a228090517b019c8992844c942a38a8a14e501132aa992ed30ccc434a1648bd8083b61a0caed3aa02991923a8c2a13dd2c3a867325e21424ac3449a743daf60327)
(br 140
(k 5 10 0xa92852d1e29ca4a406669d043a866696985090779ce6629419f3340a74a19c85ed15e28a9f4ed)
(k 7 11 0x8aa84648f179b1449d2979ba4aa9929cc34509114564a24c889e2a5628f3152528f14853250c75d2193154e4325db218687d095265d2bd28e2667264c3428592edb09942548323da62ba30c045163a132bd7498a2f52d4a942f1ab87d0ce950ce80a6421a992d4ea4164a930fa4148b96aaec04ea4164a8f13a50879194a11bc74bcd327b938a1304ae905285579cc06672b)))))
(br 61
(br 76
(k 7 12 0x26690c04f30c3092023a95a64d2cf1080afcad849e64150d27a869155150d5697f012a90d3cd011d4c921aad202bf38c9c74a1aa921e568ad585090f1569934b838324fa2f2469993d33e9707127a4ab602d320e868c924a8a9d276c3c3a95a4944f642ed64c36963a5e6ef)
(br 78
(k 6 8 0x29707077a4e817493d49ce2bd2567988c9c612296d32a60ecf12b52e0a5052712595bc5e64e456c9e02c5)
(br 80
(k 5 9 0x2a5334e476c549ab04455398c9a6cf20a4150d3ceb29a94a26b0114f0d64830bbcd32a5da87)
(k 7 14 0x651dead0ef405923ccf14058aa506d648ef3154a3bc79b14a92027989aceede4349aa1b254268e3ccaebc48bc0509ad84d6730199ab4c210d30ab4a97682229ad6c5556c9c4055ad35a89aad43cd8aa50f362aa54e8f14a3cd013c4889e2ef0ea798755f901679c55a1e24cd2538ab58a20b331d28698aa73b55293))))
(br 53
(br 131
(k 6 9 0x3c44e92a8a9e3193143b4c9998ed8790f78bbc4989d26448e0278a55a72b12a4c90e5252620250a1c80a55a60ed4c942c97789d10587a029524d8b4b)
(br 128
(k 7 13 0xa5a2a87843926b599cd42b6b59f45f270814e95b4c8994ab4c24e0fda61067d1bca762a053a204a52f46f4a8d34c8828eac549cac1d4a51bd06315274393531526ad0619d8ad0c7409f5420c73e89ad6cde53a053a2b53d212bd4a92729d094cd2719)
(k 6 9 0x34d190999ca1e2659224c952644853964a869e24c992567aef0a5325de27448e7a9562bc46989d2558a22a818c84bd8a81284408de9526462a4e5705)))
(br 45
(br 149
(k 7 11 0x2060a809e6204a578a0c0839be02d33ea64839334190737883bc54e9514e0f3629f43c4f3629854a18a61409321e7254ecae4d4991e6c90f1ad90199a04c68f24e4be1e4bcea252a0c3de24641f51ec5102418eaa98294b1053aa4b277981f4ea92b160e93)
(br 157
(k 7 10 0x28cfa809cc1019ea0e7d39a6442483c3c698bd8ca6b0139a545283f33d0243d334aa0c4d4d25a8ad2e8791c4ed10d779a654b253241c20ec53ebc41858b015288c98b150862bbc4454f14050d9ea64203153c67a83ad43a5151784ac64c51f9012b985028f)
(k 7 9 0x17e839cc49c3aa0eef3ea6417e83c04839d4e6951e22b60282862a4b3d2b5e62a4c583a4c24e0e5693d2d4790c92b5de4f4ad629f46626b330c6a70991f67a8395a9387864bbc79cf4bf0f362c1c265e23cab64a8f)))
(k 0 0 0x0)))))))
(br 131
(br 132
(k 7 9 0x2555a5ec642562efd1218e8732034b15a5eaed362556f25c4aaee322fc80976957ec8ca589512aad5d93b14956896dbd2abb8c82b5d20815ec8490cfd2abb4dbcc3a5321013599f234d82550e4b1327b1214c86110e4b4accc4c840af52b235d8408f6bb04391f378e8992562e2649591c0696d3)
(br 157
(br 153
(k 7 10 0x115414828c945491c5e02c509eb148ba55764f602fd20225ca9a48a4cf4e9292951523a54a3f430bb52b615dc645691546502465daaa9192328ad268e2fd92466030b17e9e9d21424abb4928959ec04e9b08c905ecf6461e49592c0696ef)
(br 135
(k 6 9 0x62cfca3bbc3b4d6202a74a8ad20499284792629586c8c2eccf4aa022543592a4158b01a096a4552f202954154f2b)
(k 7 11 0x49440b144c48142cbb4abb4e90c9564e25450298c348c895465179691918a77c94929de8bcb6ae0c592a32bb0c994c2e7e1df25a5bc44f440a46529932b5399e8581948391a545653d4ad5d76fd1fa629470f2c91014ca4a814d8cf1d2a917653b14a4c65e62b37f106611923a6635324a74d5c142ed30692193710f61ed322b50eed98d2e1715)))
(br 142
(br 133
(k 6 9 0x4154b50d248892b4dd42e90bf3a67e21c710e250d26973113f5f8aaa860afd18b2d07da190d0a545ba50134949314e916a9fc068a4058321)
(k 7 11 0x590d69b07b4c936bb2028ba923a94296949142e9137aea2e5156b0190d2c879fa16b4c96a60a5f0190c8c04f58a939fdad1633d362a44994ec5a581e58b155249296d3a4e280cfc7484ca6e03215dbcc284c5828a122dd25acb518b5d808e9968b52a445b148089b50b4e2a14ec514ea10995fc05fb2b))
(br 152
(br 133
(k 7 12 0x4b4458fa4cc8474a42d315a8086f4a9534442b4bd809857e0bd30c06421db510ed2f5768086156a2dd3330fa265162ec6f3cd0e1762ecf1458bd1bcc2950f6a10809bcc2995f92d436420f645ab4bd3b5d33f14917b0192a22789114365a5c4bb324458faf30e25e93274d1e2a14a33d2a254c23e932bb0baf30fac90fa5ec06434b)
(br 149
(k 7 13 0xa68c9284b59ec05114345a9324abc4454b538890a2a992da7d80888cb4f14aa6c4a8cf74aa411e45ab4a5a427d80845a954e5052d2528bbc52ac51321bd060de789ad211e2953eb4c948499be5e06f4ad044aa6497a9e46fd)
(k 7 12 0xe2952a41da958c9fa3a5525952c8ba2290864a0299286661ed3612a1854a3e932871ec254b3335d82850f154bc43c4696d30995fa422b5014584aa02fd17e4acb480c85362544590f34d193f52a5912d4a834a66429b5d880d0c86d443e8f63a88b1ec64a026b4c86b1ed7aefa5c8c90aae3be7e126e94d892bc4549df2118a77c569618a54a3287092a468b9c47d78a3295232e92868cc8576f3)))
(br 133
(k 7 10 0x12d222954044052b2522a4b5e288a034b202404c24a52b78a2a1841865695265764551124b01a5afc4ad420df338ca0305050c56662b6562675944652e91d253d174a9473cdde2549d12abd1f6929293f2760321)
(br 149
(k 7 10 0x22d3318a69d0438ad4698a190c148b92f4164301142548a16998a255291421658b21919018b8cf24245d294a95ac514ad392bc456952102f11e58a16a8149475102a169c5450880a045f8d6539bca58b9294f646fd)
(br 121
(k 6 8 0x62a32485de15321bda2c4991512b2167a6c96878b164a2a44abbe434b1199193d52e4a4952f8a892d25179689926c2052a48cfb192a642bb)
(k 7 9 0x629531146494d245698a8c8952944a8fa9f80c5c969152a6664d91112978c5c4c8fb2120288901446c3335d878a22ad24a1cc24a5c3e93d4c9e642bb22e889179291790c0696d31172f67a9086797a831e2ad45856bc5214d85252556bc6962541e494a55e34927a8c8bd62c857723))))))))
(br 119
(br 133
(br 142
(k 6 10 0x222ad1328c9153c55a5ea8c5a942348a17687928d37211165295a0c2815eba4458508fa32a654613a50bb4b5264264be27a2c3e94245502204ed4ca8e7e1ec50a728aa8e66bf)
(br 152
(k 7 11 0x76a849921a7697a9510f32696799f43d9e63e97a868c97691113264c3430932bd18264bb6c2650995183ea8e7e1da80a64bd326969b0ed184a3909d31912621d4251c5ec052a1f44e5da752470132532bf)
(k 7 11 0x4d50d4b52912a769d296c94185d31921a928b5284c92a5da1a4a52d4549424a94aed25864c345fa540cac9868c992bb4534ed509525354b1930c848aa22909d24046497b254d8613c42227592d1c3e93a1d54339325015f84acb479a2c17b393257e909f63211930c04295431508738848cf68b3c851ca4faf107b4557e7487522d25a5c455b45)))
(br 121
(k 6 8 0x959e9471949c9ec5c4863a52e2e2333b2967b1d2648795aa6e4f0112a56e7a08798d2e2a23b5b07b98d2c4654ea3cedd30f)
(br 145
(br 128
(k 7 11 0x17e132811f67a2047da59ac5e9154ca6c3ea2e4346086717eb73d4c9ec3e92a1328b1ed7e4dcc431d328c84c94d19458792fca34d8790fa4c916a324ebfadc744c8bd4089b52cfa466420999e9366713253099609ecf226c8b1327b5f9410f226ccf6b21e0b73d93d0d2b3b)
(k 7 12 0x4c52515b24cf2314d73d27a92a542fd8a43ca32fe6212a5ea8e321f445b140d75b87a54326321ac9587cee7afd27a1acbf254b0c867624275265161f48ba5893cf42f4d329d2a255212d8d73b0c935d2e8614e76aa43c97e566c2988bf326429917ea13d8889427d2043d93e990b528499a3cc493c75470d))
(k 6 10 0x1ec475353dccc40a6a2b6234b09aad4f2909d28ccec4ee4a4ed6b0d1019982b68b01a592d079204959a88764c04fd9dc5c4391d4ccf64350112aae84392b01939533d16a7694f213a6770f))))
(br 128
(br 149
(br 147
(br 71
(k 6 9 0x2949514a1d55a610bd828f20ae4996d2a7d06d434f6254bf4094a23a78a0b2149836c8436afd92991822049352caca3b213c8991d4514828124e0a26493295d213240927251d57eb5)
(br 62
(k 7 10 0x814ed171e624d3b45cf39e9e4514b2ab32521ebfd76162d492aba7979c8425c9b24d6a1033d0811a58b5d4e86f2054228b6506b40a1a5ed85591e63ce2a21a9cc2e7f5d4cc14aca22a0a7618d6b8b8399363799e161376527de695)
(k 7 13 0x2fc8ec844cc141bd325653e528f332437992994b93314a4ec9485a3a476424961a9911d2cad5267915a4e8ad1656a21a35cf49d90d858a18ec84a38a11c6b30509b1791d274ad2f50d2fba451d595aa725761abf4c9ec3153a4a97e17a95308a12169513a7b0acc94a17492af33789b2842768b0522a92a1a13b718e94aa2ba4a29acbf28a52a5532414a29ac49afd6a81)))
(br 142
(k 7 12 0x9d284990cf859a662c847ea4245d154f47894242d6b21ab8629e317a58a18c669cf482c2e666b1365686f4e94a07378c2d3250ba45a89d1f4c5ae9fa264b518b178a850cd342e42990cf508faa5274ad7889f0e70b999e4568399e26f4e84ea05421e30b5a932bf)
(br 152
(k 6 10 0x10d1b45aa7a7d0ad2d4e222e433e92321f0b90862a2c4d98a7e9f65e6b0ad16b3d4cba44794242d32bf1fa43e821f50d3f5421fa9ac3c9ac5de295)
(br 162
(k 6 9 0xabc64569fb151165a8a6ccd474fed22b4c267c2c698fd9792f08169cf4f234c3e93a81828992757e097aae6f39bf47e8cf4fbc52b17)
(k 7 10 0x13b2145429d7a4f53a811323c52b233248aa8e43cbf9a88aafc2b61f3d64db4535255745ac364218a22eaef38a8a0d853587d64576428a93d1364fd0f2da542170fac9ad020d70f21aa6a7aaec848793d57642959182ba6b87cf4b2a9a9e93daec85927d242486162724847978d343cc558a4f5faa5)))))
(br 133
(br 95
(k 7 9 0x4cc2849543c9c2668e1332145e961325098666284434d2608ada2a664e7b10d4c8951c8992046915b4574899212951232d612815ecdc56a7e1ec5697a61a5a724c51916b1d7888123a991324384ca2e9d40ba42d502bd09356942474bd11e508e2ad5a94945c568db5d4c9ee4f5b)
(k 7 12 0x4c96a3a6131d09d2566b250cf4c96b2103ea8c95ab97a11f4b1325a8faa310d4c96ae9adc9c5253f3ea0a17b0990c648ea4e49cf14a867a4e889c46923a929253691da4884d6d439aa1a79145424f295a588ea2ef111e3ec9c7883aa3cc34312a2bb270c930c26ae6997b37519314d41e66a1e61b271425250d3cc75d2ad))
(br 145
(br 95
(k 6 10 0x15912a4e9326913a4d8754996a4ec75102bd459331d18a7ecc44e8348c2bd9a89512a49ab49d8c8997ec2417a6b4e8bd4a9264348115a7b23a358fd4750d23b5b3d9d53327)
(br 77
(k 7 9 0x1f48ea643ca5eb525e2f52a1ac932ecf20e74751c248e95d7e8a34762a26b2f8495d0ea3e8f2b523aaea1a102bd9ac264f5b1154265e2048b24e7d908751321a57a7d1091ad7a4ea054612178a2b1d0694cc9c5693b093c92717a5dc252b37)
(br 140
(k 6 10 0xfd13a274d2528fd454faa31638aa673d17a4e828d4f4d4f4fb21040af54145cad9419b9f67b272663586b978a49f48b51c745d8bd2b5169087d275460d293af47e8695eaed2b09)
(br 86
(k 6 9 0x11538cd4d30bd3ec9c93927868bd9acbcad8d3316ba50c97c9e9212f2712e2ec7b4cd0e1a22e6a7928c3c4e293959425a695)
(k 7 12 0xbd12ad33f4434fb2710d4c8699f47e9e52b3b11787a7e2d64217a40a6295082719a82c27d2962f3b7e95b1e48109da64a60f6a31aeb67d05b3e90298a55a62749509d2c8e20bc6997a3c9475b4dcfa05e992f52a5b1174a8bb4c86f17635a64b5408ada6456d329d3d93b43d373e9064f3d)))))
(br 121
(k 7 11 0x38cd55a4d89b8ea33092da629fa2d66b151098c93721029ce343316961eeb614b3d2b44f9e44f53e955dc5c478a5a3c56a4cb63a52122f4b3d91d1d3490fa33d325ac853613240ba440a5456a1c2963a45e7a569e57727)
(k 7 11 0x2941c67a9917a17b19a1a5423287529333927a17a958ca7c56a5e1fb094d6870f16a16a9cccccfa19670ad4f5321024392d2b435d88e85a993674de8b3d0f6ada59371763ddac1eca3b396714f054f6d7190ad3c8874a8b3a7b1940cd443946c99d84ad0c4f66293d6c8b94d9093d9a90dadcee1ed3)))))
(br 116
(br 121
(br 133
(k 6 9 0x10945d1921f2511d8b91d495214c85e95abb8496b4311622e8a8e88b9f9172d4509032593cac948718e88b958a917a8ea644c9c478a56622569aa044e97a7121e84a5632275312864b4f)
(k 7 10 0x45454bc63b2b2869289549657270e20815e95abb4d8bb8c8714662e0f240a6c5a93a710f6204b61c45ea045297a569e5774393c241ec53cf438cc449a4e62c969651ca79d88121c4958a8c96c4c51d549eeb624a22e328108b6293154cfc0db434c94a4652a54c85770f))
(br 133
(k 7 11 0x10f23a23a9d379164dcbd84927b0a042564ea288722c8133e3aa105d2a495a963a4d410d5d8ea057a23a79569294c4a1881a7c752117a4555a0df370cf5b8ecad322630f17b2b2b4a7a56a18509173f52e6e29481176b71d8b838af4438f6ad5abc44790f43840a94184818ca549294390a65761029d12548576990818ea857eed)
(k 6 9 0x56c24408f74b0ad84853a060b3b09513340c760b2b1438284aaec2067705698b0a05110e29292b59092c9d3a4ed4aac8831c49598bc6570f)))
(br 134
(k 7 11 0x9512b0f15a485324ac8c50830ab499192a19880ca996496a475434303ea4a996484c95d3ab25434f90c2c88a1e4450f9588112b2eeb212ca1a8e8e0e2698ec842b2991f52a1324ad85024749296b2b3889550c9e170510b48d322a62221c97a640fb2342e9e8ba12953881f6474f0fb1709591c250212f2fd932b116539293ea632309593c2d42fd)
(k 7 11 0x27495a7c2c1e52f27a9587bcc4ad3b8ba467984ac8c79976938bb9dc5e7a07d409834917a8bcdc49cfa98a54608593cd1d40a9e5efd0faa38f31a479a9c9e9f5021e66f092bcd027d938a93042a3179989b9f64e818ec14829fa2542849599c16562544abf6462548aa841855a4a942ed07b9fa2e2849576bc616bf)))))))
(br 82
(br 128
(br 93
(br 126
(k 6 10 0x5f13d2248fa5ec54386f5194123efb17c45e3e45d9f3b33d8c21c9540867097cee2e5544d444ee1e21c956789db243e87d98a765197a2c4494921c9da8cfa0b230d0430c652b09)
(br 142
(k 7 11 0x12b0be929dc4990ead19e4fa2419e43a255a4cc4ee7ea323c6421cb39bc4397e7e24ea321e3e49490947170f24393759d46225d30967c2c1e67e455270b597a1683cfd03b689f97c959259f9bccf348a34bc95d2e3e9b10e4088bcbcce206a22648110e619f92f1362665e6f4589097d2f13643c7cab9e65acf38f873979bcf2c5)
(k 7 11 0xf2c524a0f2cf27e769b13b3c86793f3b115a4a7e90c253627e3cced8a26c30b144bc958c89f33d3607e8727d8b3b36d341120df412d49b272a88acec8ac9c4964e33e767d4dcf449cda4d4953493b49c9a955121b445cd4953090b26c4dcd44549fc94da9a88321c9b67cec1594bd0f2536a6a4ac9cf2ad)))
(br 99
(br 137
(k 6 9 0x22c794548fa5e2047922e899aa74185163c8459b62a21c8912a4d90e7911230a1e8b9aab46293633e824662e4652f1571f99c741bc994e9172ac9c9338aa2c67bee322643cb3d3622d6f3d)
(br 132
(k 6 10 0xb724efd23a7e843c2c9a0e64be4efd2dcfa7713a90a5e28cfd2dcfa1b47da46fd4ac6425f274e85542cb78e8979cd277ea2442d2a5190e1e4a393ab48a91f4c99e28c679ce1649df64be069b)
(br 147
(k 7 11 0x10e51bf4439471d087264de50cf4204992a89e954e613445d3350cf50a10e4cab4db5114b2552f368cf1e6859f66f51cfc254a5a5e4ac944969687cd55a54541257331422fc5c9fa3eaca5f258e895d05173edfa0f72310f958cf91d04819e7252b695c5c879df333ee7a791564ac7b3ede61bc44a3e2e0eea30ee95c85329d)
(k 7 11 0xc46d21e4ae4242c95c850f45895c3cdb4d1f699887a46ef3ecf4858614589521cdaad2460cf4ac8e8247ca323e957dbf44393617c51a6e4640d0b0f32b398518a34c84da8d9f2325703a08204aa3689b4ec0e4a0f25190f5b1ac33e8703087a5a430b0c5a5cae2e1e4ef1de7305f9fddd631de2b48985a1e671d))))
(br 81
(k 7 11 0x26693a7e455274fd373d23211f1726616494990de4c935371d093954691e66a1e52aad084d9c97a3e4f53e47cec9f8574ce5e8b2cbf4425368190985828cbc8c95b4de069f1129293f49e1211293d253f3ec7e76b71514953b9e95a0ad2acec8b8c94b40d2722dde1134b24681a2ca092349e124f4958b8b3c66073b7e88e9fa890898e8fb19212424f2ad8586f08b37a274127f250fa56c2536cf)
(br 69
(br 135
(k 6 9 0x315353bcfd061a696e7ecac9595b0b12a5ba170913d818ad46499cf5de233038390b29ccf2de573b13562840e673d0ad99cd56f13)
(br 159
(k 7 11 0x5ba16ad0b58aa2f3d0a221e2afd10b2dc67a6e9a2dd5a2474b7ec2491a064d495c84314de3bd9e5b9e49198a5bba6c62dccf19ee94d8325de5ac0d0b43c74218616292b0c2c5539210d2e90ae474fd279e56e26c8593677d34779371d1368cbf59f3b)
(k 7 11 0x2b507315d24a856b14b789a3c89a767e84d63b192b507629135bcbc1860e9ea3a2425d254a721c56a0ec52de76ef0ad3f43c992c5059559131072cceca2b7978174b321056ceca255c4c4e95a4ecbae912144de244e32c547843ccc21ed699cbc439210a2e91074f4b22b9e56f3b7793d1672252b9dc2c41d190552896a3ccf676ef2469783ccf5199dbf59f03)))
(br 129
(k 7 10 0x9b43a134d09a8593677c744396d97bf445e7a4261623b413ec7dcf5de1f48b91793cf5facf27697a2649c9ecec55c4e662434d84adc204799284fa04798b8797d8774c84ecf27d0799d957095ba744ae3a9e8cf8591d0f33d7783ec7536b5)
(k 7 11 0x9b5110e4ac1e666ef9ecec90a844253644a7acf212b712b8e87933e7ab51564c889a7a57e56512ad6e9d085c269a3bc9593b14eab99ade7a2c7270a7979354ae7b3b425fa42d3d5a90944c999078485b53cec42512ab1e2338e611f171f490a664e89b153b0f))))))
(br 116
(br 93
(br 132
(k 5 8 0x79a051109a32c8433cf258ab4979492564648e32204195034943d036984297c4c90f3f43e16ed)
(k 7 12 0x4d62a4cc569db3f8cbec8c92f8a94d4f64307078d3469bb4f337887444ad0b11650eed9f99f0b25629da60db4d789e70f27e4fd2176822de3154852567867c560e2c525464a7a7b210d31e64a9f818f14c476c6453e9a9e9db2187cec8791129a4de7b210ba444b1204db258193f46458c95f7272324fde609933d0633c3cd173f9bbc437a428784c902879fbb61643c4dc831a685b3d1653c860f1d))
(br 105
(k 7 12 0x9cb3d062ba4eb3e56568ada6e22e9faaf2b41b3e3a17c90a7e6f10288a428f23b0f76c2c88a4215acf8a94d1073d22aad9890b29c3c9431543c508a58ba8b90a1ecf8ec1c22f254e95a485da256ed2b6221da56a84b14848bc6495c9458a4a8c85ad1e433d9d84fc5c9907b9ea22b515b42e1e2170f27d6a2653b2593c0c8e95a1a48921eb521e4de2e89b3ddb09)
(br 103
(k 7 12 0x20e8590b9ca561194c5df0b8e84652b8aa12fb1319ca560329434f7799e3b0b0a7c761684bce7e8b11909b4664ef384890bcc9093f8888b78c748ba12ad85a8c958834acab22e32274989e68b8593323a9945ced15b8ea2d530f)
(br 98
(k 6 9 0xfb27a8ea7e23af342cce277073cc8c92792bc53b0f27a1174ee4af1133214453b0310f474f223b3323b0f40e221b48ca7479c75024ac9fa0c536620d236d36770f27e4c61ef31153cab5e28b)
(k 7 10 0x9f3b078c75deab8594d3bcab4249593b56c1e668b09fbb4ef85a8c449da2ad3a21684a265108cac506788789b521424a33b1de78aad170f088bb4ad45828c269a112ed425564243990624b4144bb49c88f95919121779073d878b156a2e7703)))))
(br 119
(br 105
(k 7 11 0x1924da962972d192f115a9799f158988b11589a6e3b071e2116c54949ebb6424be2a49492c9e22067ab6829ac4c4869a92cee323c44592f4f4cf3cab490a22c518e29e83907929850e21483a2d9ea127b198ec0c4f49eb262e4f61e06d58b263248c4f4b19dc3e6225f19232a113b29298a228b97b163afd)
(br 99
(k 7 13 0x1db1909d99e825464a1ecab6286b2ac9b5093b505254ce33031423b4a344c59449333b6330b1418aa22444286271525a9da3af18586d2269d99c92a227981ab492899858878882c5f7197eb241e276cecf6475258987b1da92aacaa8fd9ea333b8188ccec21e6612a8992cc6170f262525318e88b3ee322626528411287989433f10e44851bed032d29e194a129f1989a2e2af3)
(br 81
(k 5 7 0x8ea0685d344748cbcdfa465252328b81919262f32b4989123c63256c7616cf)
(br 69
(k 7 10 0x3ccfb0c93ce62314ad0ed5098b218ec2c85a0e3ee2641d19aa88592d89bc515568fd6484c5198990e67c2e3b3324a908aa9e6cf326322ac90a333b23288ab44455ac98991328467d244465e5bd3389c9490a22c526664c64a0a4233e233d8ec0c40cf39e93d1212c56f199d84867b1514192bc4a3a6aa0a77198990b3cc309132586522592f1246fd08785c46630f)
(k 7 11 0xc93ec899133d8225528723c789ac999ee762333b1335496b31858789db132333b23aab09598c2ce70f06f1f6325a8b53c888b153a544791123c58a1f6329d39888cf47d8fb1912a4ccfb8c91d1332162aa44487d8c8f162a74cf03)))))
(br 125
(br 132
(k 7 9 0x4c525162ad07d256624c479ac64a2c55b27162146589f6624c4c92ed2a1562ed9f110876399eb156c2c24ef314628cb13e92abb98bf4518fda08bb44c11ead89a8c5da54c21772d12f5dbf502534fd17665176950da22d2a40cbb9aab56319)
(br 136
(k 6 9 0x1fa968a94d51942e7ebb0a93f52d4a89b92b1c9f93f8c8951764d095a559f2d5488733d3633c67aedfa8b067998c92b45699f2d6388ca4a9b3160713)
(br 126
(k 6 11 0x1924551f63cf431e82c5053962c933e7e19eb1819461625f2558f191494a8792554162879b1d4225e1e6c72ed625f1e65da5633270a312b2b02567f2785bcd8e25e891167d11647d0b96a557731)
(br 138
(k 7 11 0x2a433e2719056c4d8ec50a31e50b0a35dc9e4a28c7999f138c831e768718e79c4d8a810e633d16192569e73b1171363a8442e4a1367da488b116cf11647b1e3233c7995ac789850d249d83ed25e71993ac445847ceccf3cd8e19e8b149338da54aec6495a2853654b1d0e10ec710e568fabb0fa56a2d623cc54c5c3ed244ec8b56cd43cd3b4d9194f91915b0b37cfd4731)
(k 4 7 0x10b051847ced63396384acb57719)))))
(br 131
(br 93
(br 103
(k 6 9 0x3bc5d212625693b2c50348632830fd44869c255a24258c2499cee334910e58a42858f12c52b48536484b120c9b21da7251e27e86745d038c8f10734d9532d3f421e5a7eb4e6295)
(k 7 10 0xfe5e8b1da84c3c79a161e58a4dc944f48ba55fa1f489255a622c39a769562a9c85a22848f38ea764551d26719444799093f6064f97884a92fd1fa96a7f0b18a8c9594ede2f38f8f32333b4850387a1c44889929094a884a2e957e9091e47ea2433a123ca56322049fa1d2106d1865a33a558a9f))
(k 7 14 0x12b12f5bab47ea1695b3c29e7623a6f85892bc5e73f2969d82652afd1fa8aced1395c3c4951d4d9fa255522134d11546509a391522719496673b5b92113b92bc48bc458a22cfd2268c92aa967c0c495e27ea3a21efd14290c74988c2909624495a4ac269a4f5093f498bc5324ac64a3a3c6266f8b84fc89d2d113d86b4db2481a171d4390342c25a9578cad0f2b4445313e95a50c759ed3))
(br 126
(k 6 11 0x10348d173cc27d7679cec919419385da7c8194ef343e773d12a53a4649c63cee2e4c48b8bb53a05e72f11e31c13b33a04f1a4a2ebb438f13c8c725abb0c27886198b4d2b1f)
(k 7 11 0xc7232a88a922e630f09e8798ec4e422749503288f8ca2d56116ad3262f1388c0c092c9e0629e1e6d0f27d4b642043aecd38bc2c90c3e3e14b478de8b0de22d1ed315a79b1c5682b51f3b15b1792c0c15d56a2c44a329d92c3e26f1)))))))
(br 77
(br 132
(br 128
(br 90
(k 7 11 0x83b4c92c0c48474af68e1ce16485131255eba6df271a621ce9486062ed4b1a65ea872117a56ba64e9f0de20e6f17a8ed650e2ee4242d03519470db351bd2374cfc8e9355683ea1c752c2aca661a23c8724e6f112995e83ee1a568fa8721a99112bd5dcbc4b9462f46f5d87928d232826f69869c35931f04393448c9a9925e4ee06898693a24e0df3581a257abf)
(br 78
(k 7 10 0x12a9784ac8e3e971128f2463984b947231cd0249d03449bc44d23938379e4a0aaa92ba4a381adc3a9560eb234ba06c706918d4663891d5ce611e338de8917b2310244d6e37956739390b4ec45a04930b744aac1f71944828e466f40af606bf)
(br 86
(k 7 10 0x4ac645d916991768c9c44c8954b946c918e81923a492323f4527e81c952a0da9288f33e4e4727c264758f93e67c8eba1b5439a81d66ed323b270991d4cf9193f1a71f33e775d12e699354be065dd0e1a79)
(br 94
(k 7 11 0x2552e811768190212597a054610a89748892157e510513589a3785116f0334c81a2c479273ee5e2563e9726a25c9f918debb4487da6e28e26a18cf2fce7270e928d9e5bc8c27f235192e144970f553254e71f40d04428b2a04fa2ed132060db0345afd120d34d4d52b19)
(k 7 12 0x47c39a461ccde4fa3f4d25e8f93b939139a91f69c34699231cd8e34ce95d84dd1f5d93b93dac4598e51d1c268fa36c8ca209591bf46392f1bd760a31f33c6f519f4819a62558e6da087113e918bba1934869fa9509da7c929bd7649d234ec9d9cd9e7d3c84354640d21429349508fc85a634d0a1bc33833b4e429f5d8fb41d2723c478df2f399f59299)))))
(br 116
(br 86
(k 5 6 0x992264a89ac4cf3110ee12e8734837a2cda2469724637aec1965e91c0ceab1)
(br 93
(k 6 9 0x204991329524b1d13ba18b1286992565e1c49583c345890b0ea2f95333ce3234c89f0b64bcbd2aed12740828a14a7891cbeca50efe812f832a064a10291a5c29e91a5d025f27d2abd)
(k 7 11 0x12189bb425d27226a4c0d3ab724636879869237691324e97c0d234eb1c24afb4ba4e4354581af444d46639a6cf0b581867c8da69f1211559099e9d2f64685c74518a312517e7e971136792f27232465214a88192c0d7af3)))
(br 134
(br 129
(k 7 11 0xa59928744c265761e55a21cad265932f1760f592950c927628e465865ebb4c91d12abb5ea044081bc9f649e43a992691c56a0bb27cc9939f45d9c5322ec9f102c94ac845b8b75693e4fc3ca7c41d4332afc59495328f32f5d838cbc9a8751f652410753797e570f24bc1d92b1)
(k 7 11 0x5dac4c912a58bb433c6f5899307028d02bd102950fa4aac5762c59234cbf16a6481957699a4a8c5d838aec9764a5426576b176c8c5f8c98f8c9ab8b10e6c969c4c638f21bc815188131d2a22ca333d624f91312eb11c55a22c5895a4aa8c17e9928e9598b1d922fd6b2533713f4ac1c0cabf4ac8c449275b53225432a1ce22544aaf5020fb6d0fabd098db4ea928be6558cbd76fb))
(br 125
(br 86
(k 6 11 0x8718e5da551314618e5d92e871259fa6aa3254d220f253cc442f5464952e818cf0651bd7a9ac94955dac40da872c45da567e27e061bc9f33e6a71)
(k 7 10 0x3f4b517e89af45a9922f44cd25465f8c92f62628cbb589f4368bb328fa4e8812c428de7135ec64408da205313e8711b47d5a93a1e621ca35da057a13a7113e649492f414e935d5d9f56325146204b14b98e1319fa5de64f85fb1d9226292db43987533a7c1cd624c5411ecb4a08cafd073588a4a325f40af57695))
(k 7 13 0x14663a4e1da3f646955d8951029d2f60719064bcd2e2fcb14845892a2557a1c55a4fd3e1e52167bcd76525a64849196248d2988ab4504bd97f4d9b85eafe4627c5dafe771905ab24ae13f370b14455a7989764cbd3b35926194b53244ecce9fa7cbf5dc960707)))))
(br 147
(br 125
(br 128
(br 78
(k 5 8 0x4097c6f037a04aa4953d4d49ea6a6f34af45188297cf647b1c34956224de1466f40926bf)
(br 60
(k 6 10 0x4c96b472ec1a52a6d29245482c96ba3267a7d176628acc94da4952a47cbb9aab4859358fbf43e915ac85f949648c5acced2f0bb5acd6da2b32582899314d30d)
(br 159
(k 6 9 0x1192d417e7b36b1c4490d2f50a4bcda2548697a8521a5ea24ce5053521b2f92aec5e8bd7485e9a46f2052a2b31f43a5c325fa5697a778264ce7b5f8951f4435925e9d4dea3)
(k 7 11 0x74a0a64a3c439d2ef2b2828a144e6b1f0869d4b52168e8f88726576bf18e8186f5650d8288f748afaed0e4d48f0deef5190d2f44347c48d32bb5f9543681a6ba9aa1ca325440d0e9a9b55a26b1f0559ec65055e8972ec95037d1ddea30a25a8518e6555085134afcaf85091255146695fc161b51))))
(br 134
(br 152
(k 5 8 0x12a58a5c56a8c2d68e099379d546bf0bfa395ac70e62fc4acfd46c909f4a946494955fa5ebb)
(k 7 13 0x5ac146482fcbd7687176791390f347b08a33e93e21c4aa8d9255c5fa8c48e5b2f5da040db2f5d897aed2e5189728c28cea97ab2bb9683eaecf2b10bf3bd4606f64a8e7e0df472b49f3c81d4fb470bf51b24cea1071569761bd0b24c1bc8f82962518408de7328d7f471475f99c398ce49a7c416d6bbb6895a849f0e2ad0954095738aeeb351))
(br 138
(k 7 12 0x97162bb1130f32ad431f9a864dbc4793e28d7f471022d4a19a9e664c7e9213551e62bd779491494f97e7118a4c5d25f5dd8c4acad3258e16282dac1e498afce93899c388be92bcd7649440afc2849a929bca3bbd473f15a264c52f50249449576e91255dab56242c7497e1d52558d1e632d)
(k 7 11 0x4ed1c4d57a5253b0b05ec968e255255d9259593b0815e97d13255258189d13abd13a5725a4c69a6d77c64095409434906f2fd2a28e7f31858b12fd2f17e4fd625f0a14992f408672fca364d244bd022ed629523e49992ef8cbf42ed0212b1f494b19254ec66561d45d84ed7d2623e8f19818e91422828162c7c4f86d2f4be25e814ac6428e8e5ac5592b418fc967f05))))
(br 90
(br 128
(br 105
(k 6 8 0x21c6f05e214829f5769f2d6a9913a38ae8f0c93a97a4753255886a3ac94450eef0bd4751e2267b9a8829ec3caae2244ca364828ec292d4c17b25a59ecdf1f)
(k 7 12 0x12f1e6ef47c8faec8f8995dafc5f8bf3988921a8e9d54647cbf5d954134751b5325089aaf50d217311931d38897af498c3497c751211273112bb2ad4419cc94b8710e2476768517e494de8910e7d5d87d1927551cfc1bc8f21a1d63abf5189e934379f4e61034397c43afc43a0a4c9e66f15191a061f51d79a7d767909a867ac8bf8ea257a9d))
(k 7 9 0x10540c4951181bbc829054943c9a624d3b210795693b118188f176bf85ba42ee1689847e262ec9fadc45a628464c8464897aeec6791421475b496233f22215f88d6cf62427921d92d3818a30cf1340c8992340cf2c911f4fa621e4752b68764b4ddf0d))
(br 146
(br 129
(k 7 13 0x732b642c8ed6d4626427e8a712257667132588408de5faecd22fe3a6d0ad3689920474ac576216a1264ad519542f9dead886a22954144cafc4cba486ac5762ed473f1e28085513301868b106f5da64da13580a1a552026956837a8497ab480a663a4acf32b2a0c04c91115d9273f3e9e4b787b4eeb60872c5933b5db4c7785b99d7e2168e9d4ad965566568ec1480a3abd23a62bccde9d)
(br 121
(k 6 9 0x95409123ec042b602c909d679de254bd2b49d1f45ea6602a30b1828264de314bd2550264cfc27d32569e602bb)
(k 7 12 0x28c4455a9ca3a4ed92d3242888b1869390fa6384ca3da72b89c144152113e3984bac992436222544c9e4a337d2c325593c87b19d2a265473b17a9aa221e676ef69c044e8c53a52e4e51d5191d25a4ece43791f2b398a31d2b15d89528c971324a97a731766d086a6b6d1ee3e478a32ed7e7910537a76030b)))
(br 76
(br 128
(br 174
(k 7 10 0x13e5fc0c5d98e6d1d27319e5fa8c6297e6484357e751f546276a8a14449b4379f576671591a61a368bb56822a841eb142ecdaad8e92319291ceca13e9e40ea36b3e262d7138a9159d86d13e379f60a05696cf20a67d36a7c829d2738e89f0d62bbbc8eb3e46d3)
(k 7 12 0x2eca306d28c7385d442465f2a26d2629eaa2736385f95137c157621c1d551285023e9bd465510d192952f5462fca89bc1f64286b2576672864fe3a1ce8a21b132c24353facc8e7a2471d21691c36a279246828ef8eb4c4163e89851bcd2334d038e86386d5d9465512340e3a7923a474dad3a18ef2264f5d25195428e3b511fa3e9e44567a2557a414e98eb4ce741))
(k 7 12 0x2ee62fd1022f643051e23160b130f340dfaef23a02ecd26da6c860650c2f92b2b0da5ec4e0ae90a35083ece559589239881276b639463382fdac5fa55770b2529c8cf13828ad3246709795d8e4748e99d4723779130f2a885742d927311e25ebb28e7e284a32ecce24258943591427d1df1d3cd76070d))
(br 62
(br 167
(k 7 11 0x4144860a88a5491813a7595a560a7989530691afe0719079df4a17889d19c19d3a19da6c582c4c85867899a61e4a1255fa12e399d45fa86070d033a8e1a698d319e262f44750ea121a2762275819e6ef)
(k 7 11 0x105105193039b8fd206bf4ac640ea9d19c5bb160b130b1232a13cdfa1d4a4a848ccee06ef0bd4799e17aa3255de0975ec14951235ea8e7e48c6f03aa8d7a8112ac96988f1055b9bd3a13e4913f3b11f28a0ab73c8971cca30cf47ebe4154b8edc4898d319e3e4163a1cc9d2bd744e8e633cf251d254301))
(k 7 14 0x474f377bf479a570502768e23da72b82c4c256320f37b77949254ef44dd30314212b33af51219d2a11333d1f268ae5523a47542569d440a554654433a257614681092338da8914636a55a62847ea548e92aad3c889a3e811e682d644098b45296919e681c753b01))))))
(br 137
(br 129
(br 73
(k 5 7 0x12f0f24eafc3c8b54153a8f0a13c93a0b6794cb1c324ad275f64bc3a90ac9768c53bd3267)
(br 163
(k 6 10 0x1dc6718e9797c0ce753e93222c4e9160a194a433b33bb56eef276314bd21ab13e880a2abd7d9da4c8699d56a8f1162589d28cd316e5099cf66f)
(k 7 13 0x1253b63a1ed922741f46f4e9165908b4089d0e9435628b5b89d889d42be9d5b99c4be1a2a48b8eb270657116638c92ac4551d4359276cee5e60cde2771d276c9779ac3b6765f83da3ebe0ed949413b63b3b7783da232b11e338f6569359c886a2c7964c943b433b267627292b4c673dc769f5b)))
(br 105
(k 7 11 0x16ac91522a59321163150c9458c93e837cc5113256b390cf748ef33e421bcef23a1e55acf8ac1c4799e8ea722c4264cf95a062b0513d1bd1f0f23693d474e6cf4c95f26b1f5a84d53bb78b5af9410799ea64378eab5a3a3c28d321bd6b1f149508a118f414cb3e2b010c9414de2035b5bd1e15d4cc063e27a96b25def1)
(br 99
(k 7 12 0x50c345f90f0122b0519256bc44aa0210d77a862a08b40a84ad325e27d23a56a5a26250c541472324cce64c861a7892d19e0a2831f0abc2e1a8ec844bd171580a642666211e67c455a1330115a3ea8456b244c942569928b07156cb62afb)
(k 7 11 0x4b44b67228f398695aef15a2b43b692284b111e5fcc61ac98abed05076a5592f10bdb78348eabd5f83ca659e2d4fb22a7917a9d8fc044350b4bcde24301040c55db0d1e280af51e075a390d64c54f11167d96a475324557b015f86f0204a137c568ebf2728e8bd85adddf57))))
(br 142
(br 129
(br 128
(br 146
(k 6 13 0x57c9dd5c4e8812f6a32f2be4eeae5b5699f89f0754ec99ababeb7a3e964fc77d5c408db51979e4a593d9f8bd97a1c2b6779fa8cab8abcac408da5ecbea22eca30e2b59f87928471156892053abf)
(k 7 12 0x1bcb73c90e4fd464ac5091262cfd7e8b27e9785fcad3b4bc3a90a2a8da4bd594f4f25f9473fb68a32fd3ab506f23c2debe50edeabcf4f21933b4389fbbd462af3b08b266af230ce2f4b5b4a2251cfd7f41))
(br 119
(k 6 10 0x1234ee1b21021d42eda48a148511869295451192cbc1164ba49418c9118693b92afc4465e0993cdee46484b526a9196ef115a5abb6773d09caa35b9193f858b742e8ea3)
(k 7 11 0x82c946297a2f4fa0bea1a0819d1238a74a192afc205125689f2fd4227b1124288d3c5fbb4e22742fce250d445f8f243c464b0729e5f92f0fb4f908bf50951285110999084f8de5550d244853250bb49a264ed484439da5ac444c96a25f691deba21cbf4bddaa12f8a8a4288d3c4bd0eed388bd1c45ac445f8f251897a1c796985b9e50528cbfa8a864b0d)))
(br 105
(k 7 11 0x531bd414945aa8e02282814350182c7c678a1315fa2763a932679e4455de1325ac563e67a8c9fa2ae9486032308f908cf4c96a0e280a4a6f33e5625c8710190902264b549592494b588a3c979d24bcd6414798f9bc12eb2888de92b3e962426f12eef10190b3e4707)
(br 133
(br 159
(k 7 10 0x14b3bcbb1dea321a77a0233d760a9454deef4054699069514de41d0d04e9dce23ccbee91522b4792862a232bf3a5e2efa78bf4343c4bee90ca518a15f9d2ef06d78c06ba8b04557e8b28dde25c3797ebb28e02b5)
(k 7 10 0x142ef40428dde80a65250a3a8dde4349d5fbb47e90723262afe5a276a1c0642bb10d21aef19f019086f33dd2404ef51d5c3c60221c8f9bc265d280a4acf10d4c96abf5d83b6930743476ba5254052e4341b4795ad3292c058f4b))
(br 121
(k 6 9 0x3a448e02cf1d29708f99f3f80a8c74840cfc74c860e24a4596b351325ac84224815e95a0decf4c8891c44f8de795acfe02bb)
(k 7 11 0xfd18a5d89963c145fa96222b55d83ca658f011412d5253b420b47379058fcfd2e494ed0c94c96a76a7c2053d4c9015aafccf5dc1c5492e33d462658e525211da90aee0e0bd5f8c728ddf190c75fb15fa18f1f14ba0845afebafd0504aaa3b18a32ecf24bc6945c544c96b210794c91515ccf458e94b84c9a57612e5dad45ebf4978d31551cfe0323)))))
(br 105
(k 6 9 0x13eef1df0d07e92192a54379234ca8e3f011764799e33c6f51c8aa1ac910f11a58b1192992428a8d68f99e6f958ef15a809bc1dd3237b3e4707)
(br 159
(br 125
(k 7 12 0x9585c349dc645d99e778651ee17111116798e23e80af4b14b86f51bf488a1628450c0488ab4c963959324cf45841ce234d65762d4ad748a10de17a713aa2c4caed7e0e28c9b45da5c3e8ea8c8c934a2d622f45695258c445fb244e63e859bd4715)
(k 7 10 0x5a917010893796a4589310d3eb25115dc1c5052b17651c7e023252522cbb83bcc4550d5d879bbd4624cc91d280a1abb10d3f51537992a34c84057e74aec4e62a88a02a35a8869bc8a97a869fb4f1d2779111bd7eb51fa4ae1a8885fc1c56ba4ef8ad75170b))
(br 99
(k 7 9 0x2657efd133010958c854cb4c9256fd8684a9f48b1fa33cef90a6603231de1e290c0480992ef4c91513339325019284cafc06533a8e7264bbddb0b10e5093221cad264c917ea11423b4c94ca2e2a2567b2228722a86a22749d476a2a4acbb86a6486a4688ab65afb)
(br 93
(br 150
(k 7 9 0x23efd14f4cc3486878c7d0db7c2c95a460959ea64b54f832a2d9e1da9506945ac4b50e28586d91a657f0705fa2d6224c8fa1d5217e91c35322c487292bf388e92fd194489f33c9195795afc91c7d2afb)
(br 177
(k 6 9 0x4044044cc35fb23202f325617f237e8769623b57f2b8a8f30cf45c8e43070bf95845ac49591858cac651124aaf63e57cb126abf05a9c4852266b1f08b58cde2afb)
(k 7 11 0x7ec8c4c96b0b3ccfb1e6455f757216a290720f0b9087e9f72f12e246656797f07a5891c1c7dc541445f9782658b2f2c4de25efb163236792b133235fbf6ae8b0e976a1a838b5116348c9428da9980874a970b41de22244aac48f92386a65fb51)))
(k 6 9 0x77c2cfb1f641d013f6461628f3be168b1fa3bc8fcae0e3be1651cad7dcb41548b8091145432501a4c7df62b4c91e24cc04809547ea2a405e28b0ad7d89977cb61620323123868c98abeeaea3)))))))))
(br 132
(br 67
(br 105
(k 7 11 0x81176b1324ad8c9a1c3c978bba18bb27c5892ac9a58951625a977438784ab2626ed05dcbd2e0c9a7ced434dd3e0d6c913ba7a5ebb4ac0c2edda09576c3c4be1a43c4acbddabb5890d12187bb56ae90818593745d3e226b52659e2666f2049db244492b3587c044a9335ad164044c92ac9a5886a4a951d28692a8112ac94450f33d7707)
(br 133
(k 7 11 0x47481ab44aaec4fccf7988cac4992f44667e19519a797e955d8934d41be7e33cbf9a9c411cde06daaa334f9aac44b9771156bec2063a05aafc9b995324aaedda21e815e8bb2aa8cac43cc455ae912a448795ac3f51daaa04934c828c978ca057a0f28956847ccf1269a93d125fc7440af449ab21c4799aab56b01)
(br 126
(k 6 8 0x41c4652a2f513010bb4bd353262e1774393bcc5d926809294be1a27e3ec6494a32324bb38c356221a25e818caec5064e8cc057a22c971018fb1c9b8bf939118f90797aed2afb)
(br 140
(br 125
(k 6 8 0x12e51a7c63bcc86aec2ed62113358093b4bc4492b3525e4aaed02bd28222c97499010e23cac66aad12f868819774d25f0d4a881a2d5ac9)
(k 7 11 0x146ed26a87af451ab419ead518952b58ef31015e95a2b56222cde4342fe3ac1202bd4088eb0445ab52621ab10e2ad13b93a55930323a4d44f9557a568651f4ad25eb48c2957685049f28cfab113586a5437902bd0934d4475893538ab6062551d102589927d1269aab5e6bb))
(br 147
(br 125
(k 7 11 0x2f47d17e4fba464c349ac044ee1a9aab45da54568ad436032f146264c92b58e8f102798bd1d2a4a1a995d886a6ab521a9aaf6021314cc35924353526ab121a9ac055a55192524bf3e8bb96863b241965ebb868499b50327697c344bcd55a71)
(k 7 10 0x27cc9909022b4c92863da5ebb38c3440eb618e51a067625e2b4ab031625a92a8e8b156bcd76e913581a962b5412b73517e4d55ac93d8ad1825e95b5916a5ea045f8a356b26762b5562f4ad43427c2adad2f4497e2d47956c757701))
(k 7 12 0x9731ca695a4be1a3b4c9308ee3a62303262568ad8091d3b5d24a4a7ced2f86aec224ad18e5dba5e615b0f898bb3a440ad44bd76bd2545d8bb5ea245192e4dd2f5dab5f61124bd5a74bcc4a8cf5a8cf5694f1773f23ccf1925d95b2f868b574c0c3250f588a75a8c92fd2a22d5b1325a40cc7324bb86849a5f0325c99a5ebb56bece335))))))
(br 57
(br 128
(br 95
(k 6 9 0x13e851274fad41650244af44669a869195e8fb48dfa952962dc379025ba8c4bd579abee6627699c6499ade061355ebec23d3e18c9f4096f3b0895baae4e9d)
(br 131
(k 5 8 0x1a6b50749b4a59767d6992f7ea6425f032073b5ba748c843d934d699fa95)
(br 140
(k 6 9 0x97a1429e2625e851f546bd24e87a3e5193543e2644c9abee5e9d085a3d0f47c7dcbe9a7e8a3a4697d3497cd57a95)
(br 68
(k 7 10 0x74c9d1326228e6a2664f0b10b3edd249d314d6276f0bd4950d748794a93589c3c42d465e8a344d32cf0d32dc55c3626204b75192b1f102474176992ad6b0d93867ad4ab1567d976bd9a8511e5fa4ec4eaad6f2f)
(k 6 11 0x21a38c9c3cc2cd33ea6413225ce32734e1ab50793261647da634e1a7ea5434e82bd13e2057a12eab28669a4e9f146815a834af43cadc4bd7a814e90b12f7da16810d33f682a1a5f2310b3eb253277)))))
(br 116
(k 7 11 0x2ec679772742c2ee0e28691c1e3a27cda12187d0d1376b4c96a1a1a6cf2fd063ed0334d3e12b2d18eed2969dc361e10a9f21a991074fa5576b1099878a72657629e5fa0e714fad440e329388eccd0f42d2767883d244fc0d6e9d0fb9384fc0c23e064f92f4d576fb8c84c4b1a3a3ccf43e162256ebd)
(br 134
(br 88
(k 6 10 0x9d916c913218d2abb09727ca73895517ebb4abf44d61f1312e2147d4f8aa97664d3c2ee864ee3f1941d2ad32322dc839c425677194f89522c2553f3b64c0c53ccf419274f89529d9249c4acbd76fb)
(k 7 10 0x1048114e89112176899382ed4653a250211240a9c9f698ab25c41e429f38ad481976194891927107164976fb93891a7698a8d2f7ea640c29f11940c3d7a25efb5d8989042ed3b69a048ba5e91a26818bb7d8d3839c59295))
(br 125
(k 7 11 0x51c2d353f4bd0b128e167e9f42f4a39dc4c994a3976898582929a9c57e9f132bb3264f251925d8c6192bf4c42fd3e5dd264e1771f2934f8593512d40a4f497ea542069560847c4c955e840b048188f63ac44794623e06bd058c0d3acf41840d7e82a742057e588b15e9f49394781a553e2c4969fa9514f5189597af5760fab113b49d2fa6a559319)
(k 7 10 0xb70ed4ab242069f1f56227d7a1473349c096714f85baae3b034e864ccd27193031da91aed2b1916e7e89d34e4a0fa40e761f576b109f2fe7667a1e0b19db3e069d8c85360652577193f4a39925db4d2b07)))))
(br 137
(br 105
(k 5 9 0x5ea2c8799256c3433e829d94e51891b3c794c8992b4b5a28a3255174ee1b01)
(k 7 12 0x10331c648bd3251e3257e2f42fccfa4c554687856c558e193451934151c23ccfa39933b81c640de3aa4a5551863a4c0993ac04de67a8cd64342b51e67c0c6797ea33d897a4c8095a8f0633cd1ec710d524de1d4c6a37dc9c2b57e0815ea3ccf292aeaaa56afd4624eae99e44bccc9404bf22aad63c2c0f69d8198e13a5ec04ad3241e55a8f296aec3c56afd1620c5ec0546b7))
(br 125
(br 147
(k 7 11 0x5fa749728c5fa5429a7112fa6a5632254bf4be6228d2f8093b4144bcbe4b3f14d5664a2325697f2538c0c4a899518c72eca3589315f8c912a4b92949932bb97c344f837c049da8297ab2810c62745537b05464652a08f51bcc51aec9f58840a8c254c628c674caed7f49)
(k 7 10 0x274bebf103052463792f2073b40a8c28d4e9289f2ee92b12469d93f18f3b5893b5f8b18289729abb979c448d3b5191f4cd3f4bd766312a5d8a7a552e13b8aa8c99a969712a2f93312a51cc69ebba48b1254bf17e5892a5f1933b6383cd264aaec5897e4aa2c94a0a4aa5c46502888753788fa32819da8e7f0b0952c458b267e17f3f5192e1931f1192fd2a4bc8d8e4dc8fd2497c3576fd))
(br 128
(br 147
(k 7 10 0x24c43532971e69f1a68f2765d85bab6972b67735cbc4353227485a64ee8cc84324d386a329507b12c818f8814784c99c5e8b540a3d9e2ec3cd8418cf2ad4653e21abd2642b45ba5a16752b299933253789da748caf56ea3)
(br 157
(k 7 11 0x25d0313ebb103519024842f53e67a8e464849564c64ac89527ea391992fd2422f68e2d5022d456a3d930b0993c91f23c9f17a4fc652a246cf09612eb219c97918b540c7d46d309d90885cfd2f22a2f50a4bc7d46b7)
(k 7 9 0x4649bc5d2347c9190b92d6448dfa1dc8f859a74b232255a647e172116e4c8fd037c8e0ed312f48e9b194a852e3ed33cc98a8233da65b8a6c7e332351d8c2865bab4d634d0b4640f33f859de423f491c2c99b4c91a5e30c652a5f)))
(br 134
(k 7 10 0x12a58aec5192a22ca32ed631926228c64a2c27aed62fd1315889524652e2e28e76b176b4c4ed2949d2a324ad9785ba8c69a55020bb2d4e327464b70bb4ab4e424ed4313e649772709f28e76b713b4fb4d6303)
(k 7 12 0x4ec9da8c4fd0a8aa2c455da9f91522b3f5198f0b0fda195a5193e3b4fd4aaec5886b2ed3e2ed0b3791d2ec5da7d0242cbb33d2627c956489dc2d6f032064b89727d7625c79a2c4e92a23cbf33d162fccf9dc0c5f93e13eb12569e27c76a5676bb8c822c92d2c962c677035b84aa92bb7e84c9e521132b106f25a55a707)))))))
(br 137
(br 62
(br 105
(br 128
(br 103
(k 5 8 0xb529c4ee7a4657a56a8c9505d4390d28c83a14f6232a340a8449d2b17b39379024ad274564699)
(k 7 12 0x25652c88a832713a484ad5ad1d333d94151d3316e1d5052f4af6b1314868e999ed1620657c2f90cf4a4c64649172b17a2e9336488b5bab676242b526241e4293d74afcce168f13a48d32449174341ed0b4ed1e48d335d56c7c4c8accad39829030c64c97a2649582cae822748715d95a32265339e95d4355a8f11e5ba9e770f))
(br 119
(k 7 11 0x12f8a83da863a33ca192864c95122429522a8ea667a07b78c7497c541ed9f115694151d3b8cc0c788a2a66f1454a1428a72668745856c5456c4697070c9a488a87bada86720671463d9d54339142c9448a32567a272a322ca5a3d5b0d)
(k 7 11 0x265112568ca4a9e93a5391142d1ef11278c89d9c8992728aa4e81a0895275e288c148aa0a24295035a1c7ba7a769793b1ed9ea181c3421c3db3d421ed3211e4ad9e9d8892b4550f8293d4942f55a64a3de307)))
(br 69
(br 119
(k 7 12 0xf32330b162949e7151125f9e656d2c162ad11d2b50e79a862a78b1c4a6722c4ea8e89ec1ca1216b1568a4aaabf2b4a4c645f95a215254a592fb11556c1dda2b51d2333909356c1de3330b75699213ab79d856adc7b24e521194e962b715a2c6328f3a83da5ec943c0c508a0c9531448f1142ed838f13b50d5694f51d3b8c8b71ecad87ba5ca486a0e78cec83a1ca5bce7b0f)
(br 91
(k 6 8 0x80ccc49c0c4143cc0666404ad81a3c22b49486662c60a061444c127a4e06bf1054985ec045e96305539214053b0f)
(k 7 12 0x14256c545265e304c908525af51e52521454bd3c57f3311e4cc935fc0ca399276c3c18f339783c96228d02bd4782054ebd3261e1f628449ac60b3319249c0d7e550abaf480992255833316240b1d1e3b4f11058a95d78b1c2f84e9d4c92785d2047521c1c9eccf335fc2c829e28198e40e5e40478a2240c14c715b0347825a9cc9204871053cd4e43a4e1e11199c14418ce6495a63bc441c5f49c0d7ec5)))
(br 96
(k 7 13 0x1d4b747c048a9332928c94b98c5453d198ace5de7991549c8bc6411e754e4f38abbdf647c8f42c97c64b780a8c13265285de1de8ca0440a64a17d8b747d2f80b1c264a1779da4f6030f064a1c9d28c8f24e3227b0149d193882fd46479294992c7b5b841cf494a8e509331510f3264a9ebb5de1ec95252932658b03)
(br 78
(br 99
(k 5 7 0xc54650f23303232a0a572721624c51a06325b98b392464bd0f4089591f0f4996f01)
(k 7 10 0x2dcbf95c142bf2b5bc047d99e3eccf938ed3c4cf859113c5de4056ea301339ecace7015b85ba0219c9378cad8a77c3c1ed9e415110b693222cf939110a39da049325613cf62ab3e324ec933ec94833bec49d398c9ee22cf7784449e931113d90549a3c4c90549882d3cef3d9bd8a11e28526338e72b088a024f28ca2242ef509ed6f03))
(br 60
(k 7 11 0x990d6464c52de5611e932dc3c1f6872dd424a8c54c84c98a5bcacfb0e27798a5b49c0c2de0221de24983cdf64ce16871e69320680a0ab75081e2c54f5e6934a89390d7798a5b20286bec93a42475e30b4cb1c7989933e022f6322430d1e7252025ed144c97b75858872321be1aa115a79c95de17b1d4056ea3)
(k 7 11 0x1621bd330f2d45894249d32731264c825a3cb7958a123df6c71054064e404f614148e2aef22a828ad11e379d61b277da8c0f6c581a1e21eef19327202c54c8fb4ac405055bc3c33dde5bc0d4224ea15a82058a950fb7786f196169916e10da79acfb77a16a163886bec7d97e67c6478878afd325ac2c5a92140d153c5321ecfb5090d44515b1bbc23e7b4ed0b50add4667))))))
(br 105
(k 7 14 0x769ec2590376cec76c2c829059e97a0eab114e812a4548755aa242244177a861b3917a1c56a434414f1a78ef8ca0ee920a83b15521bc74bb53240cef2070750c744d68629e76838e91160963da856b0d81881053a061b59828a0a7a33e770376c3c24aed818ef1327b8384bdda45a84358f628516ef86b2416a4cc2c5aaad1e2b7410a7a188999cd49aa324cc47aaea79ecee1e13d41d42b52659f01)
(br 69
(br 135
(k 6 9 0x1010ed9da6a2f48e2ac647993b8c8ed8395a1943c592952b67aef1322f4958c8a724e0e3c55ac50f341c78ab58aa9)
(br 119
(k 6 10 0x4643da5e652b5930327a8e84bdf6ed6487124a8ca3a8aa849ca2ab113d83bc55b330a11e6958c875444ca222f114238c555ac7)
(k 7 11 0x1e643552474ad324bd8ca161e2f320f336291d2b419cad3ce3262b1c8c953032fd3c324ad8188ab1c324bd2b4aa8ecce324cd035488891d82a0e2b6033362cbc19cc922a88ab6064ce0211d3b4ad50ccc475424a95a938c888a3a80a726731e16264ad12a32532404f156ccd8abf)))
(br 99
(k 7 11 0x4bd1f0631e542bf0d6558a18ea1a21a55b190b14262aacf22033d18b1d609844cc791524a899bc55b2d859bc86a3a47444cb5e68087956a6482a7a49e1a22280cf454ab48c93333d5277c0c3255232532504a7b255a4345491f53e6aad50c54ce324ad0e277c0c82a1b273c8b12547993945502992221a5319c9e6a90a3588869be6223c7928ca988ab65afb)
(br 81
(k 7 10 0xb544aa481a842a606ad152c9086a025567854a323264e553bdf7630fb56927868ad5e880c9d192022d55b0b67885c747dab5de7921a4ecfb748b516aa9325123ccf11de78c2c58bed5b2d17a224a142ddec1)
(k 7 10 0xa11332d20ac110d508a126583011f6c90ed3da765589925476aa4ab968ab3c8c52a45056a3b4f6ef0c532532182ef2a56a3bddb3b2accf0f15610d3b542710aaa9f1d50bbc50876a84f62b5f61ec3bd5afb64aa4ce2026495a8c9545aa1e6495a1ecab8e9c42863a6495aef3c91d0404b59acf542552025a97a17ea18e9da710aaa4aa176bbd8303))))))
(br 133
(br 118
(k 5 9 0x2857e0e23ed252e2fd77072869f8bf17f432225097f3f81c34285162a4ad63bbc27e995d9a6e9)
(br 136
(k 6 11 0x24a8980b0431cda0e26f1f4ce40c6f1f4f252c7945ab44340ba26d3e7e99ba477b14ad45aa44fc718688695556cfdde4fd3308927c0e02b5)
(br 73
(k 6 10 0x3797e8b9fc1c9393f05093cee4fcc34381c342d454a2eb230bbc999165d8b5266ef1325acfc9f01077ccd16e9)
(br 64
(k 7 10 0xfa9390130af43be1a80ad480a8a8c982c50d3868d3629d2a912162903869271de0222cd31173f748839dec513f81c345d91669c04459a63c67ee9aca644582ec04ef639a6a117a69a062f5d227ebd466022f5dea3)
(br 55
(br 172
(k 6 10 0x80a0ec12d4a30e2809e2ad0faa48ef3a499a7e34d1f01369074064249d0386a6456931629038693329ef174aa480a1a1332aab474d3c33afd079f982a1)
(k 7 12 0x16a51871568c53a5524cd3f30543710714055a434c5549a46096a518a356890c3441cef90b14698f19fba5522fc459014358f3f20ec15081828b9f9a7073bc908da69c044cd166994f2267ee92070d4cdac5a94607974c055a3a55248480d2cbf304518bf45ba54335))
(k 7 11 0x2d48910a44a8c1d2a59e602ad0f174aa4908d374a842258228d6a3c4789e471568e922c77ad55249441d0a32a2c83a02869a6609f49f9a6818bf8093f77ad543590a36096a1de9728d5a3bc2892f1722cb55483a45a93e7e8f9de26619e068b5f94542304b503cad602ad1d2a90a5c04e928a866a18a80b04b50e2809e2ad16aa917e3bd6a45874a033315a5fa0e8b202b59f90141da62670160a86b25d))))))
(br 129
(br 119
(k 7 12 0xa10a1428bd4bd449eb4c34e4e9f8c799876d44285473f34eb67b04b18542548d35a8bd2d4339ad022841e4d39ead66a12f998864b2a26b648ad2641ec899eaa4218cf3387b69a85db3b086096bf4f5264e49310eb6284ad3265e404147014f56b6b998814d45495a2fd0750bb430b26768b1167696aab)
(br 128
(k 7 11 0x13f1e499b048b13b11256aee861eeb62f41bd4645ab49d916a18c9544cd5b09f43449678c93308b50d6d7e4ee0efd036ccd254497a1929722d5a25c92b042665d5f99e8b50893a86bb4c84bd6cadc9c5e8cf2ec9f435a9c43b87b93a76284992d67a265190815e8cf509324fd6b3da18a5cfe0ed3)
(k 7 11 0x2f445ab4398ce19d5745a8445ced2d67a2ed3b4194b0fd978ada5a2c79aec19ea976cee9292c1c50921544a7a4aa12a8890b6b3ddaa154882aa33b2d63dcfc5bd3f5aa4a33c4f27ebb76d0c3b686a58cf0cf76d46770722290aa34f3881c53eb516a4f5daa92de3587bad93528697a76ed67a85a70d)))
(br 121
(k 7 11 0x82aec4597682c6428463916c57ebbc1773f938c50ef3148ca9ea9adb1c2058a4edde8b15a1033f6295b54aee1ee912e16b351fac1518568fd44c5d8e1124d56b2f08aad6c62b67f1f5d8a1224a5956970cf9da8c5a95a2b440a64b520aee4f0112e0939fb1516464ae84ccfd02c51025aaa57707)
(k 7 12 0x13d2a260a2414f1740c660ac50ad2a5e2e90bd8c8b55f8b52f42ab0512568892fc44b049aab4ba628992d51916a19d7a2e8b52a85560a245a9322247951ab42657e56b163f0120a74a1a1bca589aaacbba1a7e023a440c361e24e879ec4369e2d4a99eaac46603330b52864e7e82664f3d8093d87cedde2ec1328b9c4a762a1a92942142cf14e4c9433f80d2e0ed3)))))))))))
(br 98
(br 142
(br 134
(br 136
(br 123
(k 7 11 0xb513656c9416a45a1d9252c876188b56c9b23e13651478631ed7f4b4c8a2a734f2735b16f4b14e26d6a8f14f52d86bf55c4c132539724dcfeb62fe260d6458f64da645caae9e25e5faac29c5f9fa5e5fa6587031921224e9464a4949d17e4393653ce63d194c94c89f11e4fa1cb92bd6b0b)
(k 7 11 0x48d0b24a689f34b14591cbc808bb918af85afc6492327f0b5ac8461a421729b30ca789bafc84344b2ad3254d98669cbcd65a4b51de5a65e11769a7aac35986991264c96e264b547d7e262644caa4b50b592a144ca2c55a74648ea45932911564cb0d7f03))
(br 131
(k 7 11 0xd31519e9695765f2327ea28d14c492d44989e69616a515867117138a9e7a13261a444ccc4d11a2a8a8b255f92511953a4a911c60aeb17a4ca8e1d411e9153a66a230ca73bcb99e89134429cb55c93f618792e5373197879126d127f311223ac9b3cd4445bbd7f03077a2e163bca710b8296a71579366184c926d130c689864ccdc5e90243d32a7759050933aad57321)
(br 91
(br 123
(k 6 9 0xf240a5c2f4f23ad2b82a44349024add642d1320b2548a2c85a0689a0244c98a032b42d2242d1324b2b24b2775a6481a2675a9c1025f2fe06296adce626c3)
(br 117
(k 6 11 0x8124432921404ada460a4844fe0650e4f0544c1233f859374064ebfb5a644e8a6a730548a9c9097e296990e28929a9ca460ac317e21f5144c488992ad0b40e02bf3c88127f012460b25)
(k 7 11 0x82a5c41532c71864be0213ac313b0b82c9ca5a5e3444cb0e2612313778091adce4add0ea31382c3c89a5e5f8809e5321e64a12f44d5a796884ea9d722646894f4d27f251372f1a245c4c53a4a2b33f08fa1d45a30510b24d1642d322323ca6da2bf48848c14bf03ba460a5fcfc82992488c9195328b0a58de7182a758703)))
(br 86
(k 7 11 0x15ed1246ef0ab21e965f823eab3cd2e8697c043465e346262b655c4ddf0f0e22d47968852cf2d12d44fcaf11f23d5679a597f2580bac262809a3253c9019786f53d2516a3cb462611f4b09347c4c5e932bf75868af44bcf24be4649a6523030eb297138b93264880c0e5e10e9724421c9b55842d0e5d4c9e43484d90e511a5564cad64af7)
(br 76
(k 7 14 0xeb08b80951758a8c0423e9b4ae0223f5168bac3b877345d623d37033cd2c346071320221693c05d6404d10f264a4606bf07726cbf75889122772fc9b81a022a30368c143ad2b1d7310bf75a57012e84d97eeb4ac5fa0626e570140bdc48e4e3e61e24453a034d81921247013bc61937039f898a029b1864dc0def2f)
(k 7 10 0xa19a29590b5fc0442d5ea89a70514b82c3c5591f49c57d2d0e8997e404812460aeb1512249b89849d457e136ab2f4f224e13653a1d460b0313185a560f25a944405725d5584aca69120695c057a25c45c145e9e4a8ad502f7))))))
(br 92
(br 116
(br 97
(k 4 7 0x82a0e20e812f65a41e7e9714b4b936f7)
(br 83
(k 5 8 0x12322705176f3090af62679bdc48cf322f4b7b860c3e0b3d1a640646799dca597616caf2ee7707)
(br 139
(k 6 11 0xa9081a0a155619d4a4fbdc95b1c30952205224eabc3f4f79586f2f453d073dca62152b41d828185a5c17d022754ad3)
(k 7 10 0x89c1495a4f010733065690c2ca595e69c1c77885275e61274b83c3c2dc87a157a2047ba1695a6a8f5585ea5c428ea930ef8796e12b34c057a9d06723da64ea94df330a0a04bd7b9fa26c5791e5053f2b8091113b0f414fd1364cd2795c04de3dd3f2233d26a9f8f7b3a6c2ecaf87a0a7e840c2def4f282888af13e771ee8f80caca725))))
(br 126
(br 130
(k 5 10 0x24cb714fa48d34fc8192b40e7ea72571713f2f96f338c92b83a04408ba92a32c1)
(br 123
(k 6 9 0x22e44aac2dd869b296215564fcc34dc045584bd2740d24215571779861a6e471916e11f01528b8aa31929649479ade8a45ca7a8c05032b)
(br 151
(k 7 10 0x4f548e6222a910e7d3393a1a73118f013ca945593606541ccf175d8465a6611567314a67358c30c333994398933388fcad2f192e861c1d2523f492caae92b15ef334e921cc2ea5ea3190e626d2b4b98e57c04f28112e578ce488a7bbc0de6199d0319a889734caf988972be02bd)
(k 6 9 0x45c9b10b4cd2e63867305771f0ce34cf655bbc4fe170713f11f2d3063e4fcc134e0e12ba4a04a8a62bd10298c1c45d8e47c268ba8f40c04f34b))))
(br 130
(k 7 12 0x1ee810bd205332bb2795c0415e69a3e82808e2879391a64ae5e5d1c643070ce4e5223885d52d0f49d39a0895d2caec9e02f309ca4a814b892a0492af5220bb014853ab7040a5caca7c338671e4ba938b840a7c973783c8ae9752e174e6815389720e9f14b24f2b5792e81a4d6a1bc449745a8de932dd3ac1)
(br 128
(br 96
(k 4 6 0x2bd2620e934285bc4cf74e9a4242af4993e75)
(k 7 10 0x8ca57270f303206156810fa29af656f729648d2b40e5e26c47a672b0ab1d51f03899037bc44978878885aa16424945ea1452d1e4297423e4a7981c1c15f2ba59259788f13a339253ccbe062ac55c644790a9b09f12740a3e4a23c9f2e85454b47a04bd42cadeef309799849556798193325f038994d908ab2468187561a6c4288fccc4ea9e9a27c4097a8f92cadeeb7))
(k 6 9 0x9f95e2433fa78af4fd0f5ac2ca29135149f5a87d2d4ea0ba8ca14c308f69982b555c0c5d84ebbe062970f43a26f3097215025485396a54aae3e27e4793e55c660623e42f7)))))
(br 99
(br 82
(br 126
(k 6 11 0x151444194511844c9e6baa7cc43dd0220692505179bc64504c220a7bc65032506122e462234f97bbc2064645c45d234ae3e79a592b2a32525717978a59532329654cadef01)
(br 136
(k 6 9 0x79cdc999e6276072513f85a468f84cc8d034ce5f01246798bb4960685bbc29733808994cdf20d74f798ab13a9981c4c23d25a2828a55dae27392034b4590108b2ae9e8fc4d32f7)
(br 121
(k 6 8 0x139244416268cd444c95a819ee44e2b3125a49cf73ba560f2ad1ef198b895bdc416572792c042972d49e0221e9391c4ca4b4f2a2459760ad1)
(k 7 11 0xd14048bbdc48c143de0225701067878739395181b460a131899a2f92264ad1368c1489a064165649da30197a6408b89aadf21ee3cd34ab12d90a267b92b26cf29980889a029912b4ce0248899245a34d22739081a75024888b245a32582adc81879345f223c9911e459849125e2649b24e87a19e602ad))))
(br 76
(br 77
(k 7 10 0x40e4b050f25f8797c891c45ee20497b460b1f1234adeee904b69e5f23dee4e469cbd257ca0a40c8f83d4797ef788c4c82937919239791307396c2c4462695bdd1e1fa79040abafd3cc8c97a4a5ba4688bde3e40d2307a408a940cea42c457f01)
(br 72
(k 7 13 0x8fbdd03246ada3e25a288f323568f71e656689274ad7f011a280a3e40439a4f2595c148a9ee2fc798088a9360a8b1d281a0a25f230e72b0bebf80aec809ee89888c4cf75691316e44de692c15a20d192c1449e4b011037788180c457f0b)
(k 7 10 0x52e86929157996c1e6022033347e2211189994378caf311132ab516222f9414111a7c3de6e90de88a46223235fc05762050544cef3449f8e624b271dc82927a0dacba24a7791c040cebf80a4225b016893f77c461687)))
(br 91
(k 6 9 0x2024bab4609029d23e2b62680874a26809d5160f2752067ba0a80a064a0ea40cf2ad68a6c3a903404f3898f374881202757b95d52426e4a811d224b03203273ab460a91)
(k 7 11 0x3cc8797e3e51ec110b608809bc8c9a30b54a1c2764a04ec96068f3a5a29b1f23bd2b42dfa5042e9d281226c11171179921404889a43ea04d14e85d444fd3a4d154abc809de2231322668c1420b2b3455e1d57f016083062680a4aaf29eef798929170f22e45c048b9a24ec15d291080a143a8ba88ab52e3cc531e6c10ba33aa445a152640488a24612044e9d256b4536ab))))
(br 148
(br 126
(br 116
(k 6 8 0x214af17a43cd34ccc4713041168bc2c4f95f2b498939d56e9108b4d98645cef15f2b2592b42c85b4cbb2170f3b90b30e4e81)
(k 7 12 0x13279204398a7a4a8124e4bade0a2ed7e9109fa0456b06b215687a2c288cabb79a1c4592e39b0c4be76082d3ce33f858793245dafc5767f0595861a9c618794dc94bf81c1c09693a465e09693c0d7eef0c9488732eca48ec999e65f0eea74085ba44959e69395f13e4dcfe06818292b07548c0d7f19))
(br 130
(br 96
(k 6 10 0xe64b93d4955ed12261cda299026ba5021545b92740c698b64ba7d020eab739935a29124a8ca4e95a0641d25465d69d)
(br 116
(k 6 8 0x45a6c539a2af127aea5a52c734549768a642bd029d1862dc9a49c53dc53a16f1504ba7d0243c7325d275b935a291)
(k 7 11 0x47c44d1f3391f48b444e84bc7d322448989768a665e9cadc879762054925eeb0e2af89a322a50322da2f31a29c848cbd213453210b9fa434f21e9fb44e3070bd3889fc3c9f85dcfea2eb40d021768109321e75ade7e9d07b081879d6b72ca335d0552756f0348812e99246bb0f0974c96a48c0da325)))
(br 124
(k 7 12 0x264176873ad32619c44cb44c122668a4a44c5ab45e61870383889d242fd135ab45828122622da244cd156a4a44d211870383868bac9f60d1c5792e8a8bf819de40e0e25c8b2a498a4268ad4818b53392e1c4d145ab438a4240da29d15aaf12e2b51617e47c0c97a5d0f3e89ea3dd657b06269305462671484c142913544a8a5c30d328b274ca30444e9e92a6c21ef34cb0c92bacf2b7)
(k 7 12 0x9c8d316ad13065f13206ef02addf0f89bcc98aaa43cbb2be9e3ada22c72f9b82ecaf79cbd2153857c2dde2448129e688d423d266497a1d6a705d2d54f4298297409a24b89c1c4fd22578bb24e40abc4c899304911829d498689323aa456e2148b2ec9b0ca0cb152ee9244d19aea44af40c3de61370b25c5e92b4ed3d40abc4c94ebb136d327626d3b89c3e0ee9))))
(br 155
(br 123
(br 71
(k 7 12 0x92a6e034b1028285e92f529cd2708b5eabc92a6e032b05acbc9a8992adf32580bac82a2246475a96ad2ba9b13693cae02f318226caeab519296f97982ad164cda4617494b09b55c84265164d8852d556f988c4c55932117118c839a645793552a2dd30b)
(br 121
(k 7 9 0x45a94c3116a71562ad168713229d562ac88a029d132a75288ca2c1749fc45162a54aab4393c529324883b982991d645a9c464aec050a9b4085e880bad32774e97c42853a14b5438910b68ca14b54096349d3a9f)
(br 151
(k 5 7 0x101458bd2b4994dc8c2b602eb12529c40abe032b)
(br 51
(k 6 9 0x42cab23287202eb1861962675888832a1dd33f8597c8982b64b0175c7c2449b5e98622674b0d5625685a44c3202eb26d32bf0fd09b80c9656444c14944cba6169f)
(k 7 12 0x9b2fcad04f95f2b80bf42648110a872f97e2153e2f4a52055ee90875489d3895a27cbf4c84397c4da7c4f956bf42c4430656116e92b455b04b225615e8b85ba455b066a204ab21648d0b9fa1cbf11985a7d0a2570110e4492217a40afcab45ba42aceb8fa6454a0221d22ad0814f956264e6c108744dd2256917e8bf184759de0210291156c311940a6a44e428788a16d63f)))))
(br 117
(br 128
(br 71
(k 7 10 0x23e85a6c8a9527cab4bf0ac9e433a1e3e85b4444d2f568c15f883c4cbf4bcf3958ad18292afdf3692164144ca16bf338f315a42d332d34cc1279dc1f359569e6414bf02eb450ed3928931a25fa658327)
(k 7 10 0x5fa145a8baf30614590ab717e978bf25e775aa6460932175524bc5e9bc5d4284cadc929e66f2fe4e9d12760887929275b90505da0a1de616a56982878f88a99c4f9797eab1074bd321274cd3abf5b8a713aab1a23ba658273))
(k 7 10 0xa5c5c1be265f84ccc65ed117a5293222d6f21053c1cb79c8479275bc652227ef31224e93949e7eb7a08554e21dd332f90883ce43bc844089d49ebb1960c1421c8a9e62e4e43465f153063e4c4d11164eadc1e4af68ab422c9d68bcc11e935697e688ab24c9d9eb0626f9))
(br 87
(br 71
(k 6 10 0x41cd30a54d5162f49313d4446661a2e9644537131118994b49e0a3a51149e027e8a5a9cb1a969383cac34535929338997e82893b44444ca5ea2dd20e9689830516a8b91168c06970b)
(k 7 11 0x9f19424e5e27c93a2a049d15b5f885d660e4ae5e17abf4152f33bf43489f116a9275020de9d5e8fd1a3052762948145c1cba4ac344be27495a4e99a064b0b040a7cc22ae93a94de61ceccee9029517158392f49d117e86912728be49f4eab48aa4e5d8e97e868d2e0a08f4b0fabb8381a28cc16162ed0b83a053ec1))
(br 105
(k 7 12 0x11e21c8f529df071823464a9985597c8713260a7c216d143a3e9620e1d53588a3e26132c190895a7c83a1dd301033cbd3213347c4cef88855a1d821368f83be4859367790b3060e47d0710e8fa588f26c83a1e5e13e811234c91940a1c4894140a95d2fd)
(br 93
(k 7 10 0x1d22458305095a95d24ad3226582133112562657ee940c047497e45c77cb68697931256731d243a04ce2644653e8160bf421e7e7789fa428713f485329b5f8969835d484608ce9fa053f071fa20b3f3048288774cb48c91960a2e77bf502f3)
(br 69
(k 7 12 0x9b30c305fb231051072dc6774a0aa5a79071845aa3311074c44ce4460e6511133aad0e3f5054dc2ca5911748c182855a1d057ebcc7491f3bc23d8223c43a8b5f2ae23137c843873186aec110e5fc943791e23cee4b479569231cd7ee923e9f8c3256735fc46020de33ba4c1232749828f29e39a268fade0a0e6b74445b9d4932048290174a9442eae33a1dfb33)
(k 5 8 0xc13f4908fd2dd7e74983014140d147d2e021a2c18289f1bcd1305d30b)))))))
(br 162
(br 128
(br 85
(br 82
(k 6 8 0xeb1cc671ee4acd197873132f78f9de9d2262e9de52e3e4b4799792121ce92325d9f92f10f1f23dee8b)
(k 7 12 0x7997ca19434864e0b5a1ab6267ba3c44e863dde63464b1f29213da32f25e3448192afc0f69d0f2ad68856a22755a9033ac47a3ed304fa1502f74ca6c3a445975524e91f2fc8f408d12fc7c98447a3e5fa049597e5d4cb0c126852b4d24bc7bbcce90c2459a22b4d15ac4421679cfd1625eeb5aa4cea2fc4ce23192d43c8711e52e45ab43484596b3f88aa4ba3f4e917468ad50287))
(br 71
(br 123
(k 6 9 0x44d033cc309324d55a5fd2c29606798ad89a2c93a3e97bac4ca3e89a6c2d53610a6310a7510af35b9921d451297173cd4a4b493d05332b)
(br 147
(k 6 11 0x69d6d0b1a62b582eb1fa4ae4a798d13e48534e860c1689ccaf34d0f4b0eba1cbc126c1a1c84ad89dabe56e90ebad8e945c3995e7526656bf)
(br 117
(k 6 8 0x1a256d0c85a5689d5c90a57070b5306868391379a4b1f1495684f6896755456abe2aab892da6572f)
(k 7 10 0xa525e88c4c2fcd18fb0c4d93244c90cad864449123268a56c399a5c9589b89a1625ef326a90c4c24d7e74caec650489a5715486962231328695c2e66af10e9092b7491189b4c2896a2d642296990ea499329b102288ea52c33a6d32c33c92f41c2e96aad09b97a671189899116338512653ac315b4ae4a88a6d7f03))))
(br 78
(k 7 12 0x27c3c97e9316e1d7072fd865d01d2f393abc3ccdeeb22d261d6a722d6e690792fe061a30318e221872f3ddfa29c8b748eb1d6818fd4b8e92fe4f3b5b92f44ce913695bdde68122219c5d3ddfa3dd035b9d21253d8cef710645975e6a51a64adee0f65f1bcb58185f2fc68a0e5f9bdd612f8397f033e481b462247cad25ed11d6bf93847cf37ba947b8f78fa5e5fbacee99)
(br 57
(k 7 10 0x27c2148188982b5087888870ba3aafdfa74aa4268bf3dd6e13e7b276b71f485408531f4d130c4b8f74dadcea9124a21e22444909ef4d5b90308b2be5e7bcadfa1de8b3dc95abdd2a512b41cf74f875a269b0aad4607072972b978f725f4910e89b463e99)
(k 7 13 0x4badc5f94e339166995e471e67e9d24296ef71faa59255f881c4495bf4494b6f37b8a774a7c42a227e9d2464c92eaa4438f22ddee21cf78884595e7921cf77e8af22cbb74a94134f23384d9bcbf459a64bc7590f1f06722c7975afcba0bf8faec971d2d34f91f25eeb1495763e9b12f8f93f2b09b3ad0abf7ba644289327de615ed18890723ec312f958778392f5fbad32b5)))))
(br 116
(k 7 11 0x2669fa2caf0bb91a4e2564469e8b0de45abe16f30814acef918939a645d2460a572585bf44b9a65784ca3c48532d32422f49368abe2612345c853f5385da76a71024849dd054a8b77c1c9582166693a05354862213f4ad175b11749293258589d132730a5409228894f5393229290a64c28f11152abe26f7)
(br 126
(k 7 10 0x49425c39b4cf249c40aed0e5f92b7bd2427481359268f83e6ab2f52d4e079a0af4f915e439513ca064b0724640e22608a49d491af5224fc56d028fa4ef348c408bd2944f95e819289115e8153cadef1920e34ca8a22a51165da465e2457eef)
(br 124
(k 7 13 0x3c97e97a64c10b516aeb8b8bf047b0c9b4e9e60725093c8e22ef04bd32b71d6f3a883ca66422dc1e6799ea65a215f2b1564787d4c93b3d09d5a95ed109975afd820ab06f819ee99b5a9e13255cbc64d7e673d1365fc94d188c4c77857977230bd57cad4e1327791ed32aaaf898bf0c31e67a97a9d2513652c26d32b4aab2f3784ea4d7e14e49c445a6f35147c4e0707)
(br 136
(k 7 12 0x24685a04ada173526b1f2431320e92a6a68a2649c8fcd5eef329e4bd3d53853a0453cc3ad93f53d4ef7061a7491adafe322326b0bef7122bf27e9797ed19284ea4c23d4a499d45f883a3cbfa592f13b4f294733793668a649788b30c9b4788b5faae27032469392f49ed60ea55c0cf342e9e5acbb15ef314f52c0e7a40e4aef)
(k 6 9 0x979de34c68cbe27031de29eaf89bcc68a42408af3ad035045bc854e103032cea0b445e933218992121679a05df07))))))
(br 85
(br 190
(br 82
(k 7 10 0xf78087ba644c975e620267202f77e867202f734dd2a9202405322de721ee991014c975e6105689564a081ae9a30f1a280c55d21f281b44610c301568ef0f301232812024ecd38f985fa8b24a23f054c833c64ef7e8f743dd21ee2665e77808f33a5a29d)
(br 117
(k 7 11 0x89bcc8b8f34652540840c6583050791c42151e4bc8f4988b5b9a49913d4797e1325ad4433b465e818985692c9295179a063ef921681a4e174b58f94349c3a932409272ec7de61ef1f13abf9282e9e42ea044c85d4b55a4f4565f01)
(br 97
(k 7 10 0x1524493af31d47e9d223c68d65e60897bcd42a5ee79cfc4653b038897489913a0889bdd0398a0243d03688e940c81b445f91f7b90317ef789be62299047ccd0f8989291f88ccd278090f10f1f7e9e63cc8725c79a270f08589afdee4051909d88c4e0681)
(br 77
(k 6 8 0x215ee6998481030ab6023dd13202899d622b511f405ee8987cc45a60f30181a6444c33bce1e4150f44da61acbf13f929e606d1)
(k 7 12 0x79224850ad809d47983f4e9a0c2c45bccea22cd2931524d469bbcf9428610799ef35429528b1134066a77ad4d13ac447988b25d5a226c14289744877c442228b74cfcf71d2809ded309fc7cef45bcd525d07cb052e3061e3048f7b844def113f47bba4899d28cb06162a48fa26b529e8f889a02b533bdc27254d3d4b8789ebbe7e8b79913404ef3048590ae93f5a681)))))
(br 82
(k 7 11 0x1d2871e63ddfa1ddd2184339a644d017ba6480b451ea923e23e4a24a809df0b24a77c0d6e1a2f94055a1a305226f7405d21d28ca0489a3ed10f729e5e9fc05e68b23e405fa43dd23cc799ec8f9e6995388f9de8107745c056e9d)
(br 97
(k 6 9 0x4790a510f34e90abd0f774d1c1c4d10e30179889bddd3352027e8d1405e622cf77494b47cf320240cf78993f5263f6b20680d1d325d11347c8f799fa25c40cce45a3c92afe023ddd281)
(br 117
(k 7 11 0x4bcbf12f7988160c644389abcd4e1163e55a13d8287978995f822cd22ed643c9829326697a7222cb59ea0429c8b2d5f33547c4c10a3ca3c4293ac11e63455a2758335132798a760a05f31f1164396b1ee43c95433ce3e266b710a4ec957e3cc998a0cd64f250ba4d56b43479152f45688b428b74c93e5f01)
(br 77
(k 6 9 0x1a65b96b1f3a43a5e681b441d2f3878f785a072505691ef95a8814c887be50368c4c2d4f2428a1a5ead3a44293a3dcf3259a903344995b83dc9d81c950301)
(k 7 10 0x414fd3dc54b4c3aa4a45bcc10abd27297be626798d120b130d1929170b116f32ed644594f44dee182f722de6266698f37b9d43de325cd4b5056a5d808608f756c4c45bcdf33516a44cef4b8f942c87bcd1693034627053e58243cd3404459a70b226f7749fa4d45496af708ccd61e77a2de681))))))
(br 128
(k 7 12 0x1231a2206d12fe4b4b15e61ad42feb74108130d2e2fce72d1ee3be5a2bc495029b14a5bbae7e49430ceb5bafcad99da4578e9699177ea42759132971f17a79c8c5b9872f7b8d1998839bc9f0d2528f75ea3c9dafe064b123b181a57a4cc8c91d2d0b398a50e991af5364cc18d324cd7b2f25f71759dc40e4a979de3f63e20aacc947bbf44dba4999d72fad86196b51555213a48cc168727)
(br 116
(k 6 10 0x93116b70e681089d26963ce4e9911382a321be822928bd2c87a4ef348a4243c87bcda2a51223cd0b4ed02909a2af2261e681929a29b)
(k 7 13 0x9da174922e525417b97f5b22ea4cbcc140ca898281c1cef24a539ee5fc649784d9e461936bf8187bbacb89a260c3e3e7787989b69cbc4867b03838eb30c839e68148443d39ad939978ad81b4423ceb49b0626f91d681848c0dfa14e915b92529de610653a0440bad8224a810e2c30bf92885dc5fa79885d256e9108b5bb063e52cf342c9fa42eb83840ea325206993062705))))))))))
(br 117
(br 134
(br 91
(br 76
(k 6 10 0x2fd310de1dd7f2b2429492b829d4899ee82905908d23dc94a767998c3c98ab496890a574d3c8acc9e0b01252899ee085c0cf34d5f87324a43e5295da456d4b87a067727694a4a9c939a6c9e0a91)
(k 7 13 0x89172792041d6525e9ee136bd5f831c3cbf29e2061e9782a442245ea0ab94b90520b0f20a5fc053a6f17a3dcd21a4829255ea2420b0f2fe4a81339052f60212ebd3a8f95685fca45faf50548a2c43c3aa460a081a1c3dee256f907195923054eb0c4286920ab90bd41657014e8f712540c1522a7))
(br 131
(k 7 11 0x51c930655791e1228728e3a922952fd86812621e6b24c57e9089110ebb1313a8875d922bf486529909cced293789ddc529408a72634b03a9be6278a54a29732124a1e46512af145afe8e2fc78a544b8bf4cce45797e4963e9107721e3e57aec9ba4aadacaf4789224e50f4989521e9d28e91091ac90f37b0c1d491578549727537848d846f24b4b87a4ce221e5dd44879764e4bbacc84b0a453305)
(br 86
(k 7 11 0x23d0f47c43d4323cf34b0792ebdc8088fa0c77a3afc5fad63dc689171f2622d49d34cd55608f8ba1e87067878755791e2bc8f92c4d26f90612462e245a217532079438af8997f311a421c798f97e57d6491928989849b244b58bf1e68e99087488438f31f4b89157b4686bd)
(br 76
(k 7 13 0x28e9117f590bf1d52b2ed0f2449fa3e5fa17013c9315ad3495a7e8797e3b848afdf7290ce2fd760bfb4cad3968893d1cbb988f70815a8f2bf80be42fd76338e22eea290847cac9b0b52764ebf80901348bf29e18e1e4797e8124d2305)
(k 6 9 0xb53c4809e4f72560f34b87ca41d56a12a3ca4e5621cbf3dc10f59a1a76a5c7e02f91122549d5c8d24d52243d011165a94e81558ad85aa069f0f4041a53a57cad2705)))))
(br 130
(br 96
(k 7 11 0x2444892b1b50213941d015a9b51e0de7509595a3244d199e975729310f4991e44cb9408368ba4f23d12ab202102910d2399223d96a642e891408de1024197d0f2fd564bcf343c819bc8f49849e03592e44ca456e9d)
(br 91
(br 72
(k 6 10 0x93c544d4a61e325ad8b995c3c95a2b2f25e4a62a081b0a9e1e1e227ca41e97e788b927c967f07092a067d274f1b4895a664e0e6a75cc4ca692725325534da40c40c9d3b19)
(k 7 11 0x2b28926480a527d17a0f26f4081e60f0f0e21764240cac584a39be57013eae4226ab0baf1448bd4c9011254e67a81202898811e64af152a2c12792c4c93c6682b09614dcb99093f06f939e31324f197989294e5cc84949724a4a4c95e3138787d18692a823eae41e48192bc44842ec64afcad1e2057e465214ad139793b4bcaecae1e732c24c8f92f4acaba56ec32b92c9e029d))
(br 121
(br 140
(k 6 8 0x24445a94529f481a74409224e481a2c48c954a15f3911657d74fa1272740d3a8f0a92760227495abd025d)
(br 137
(k 7 12 0x1154b427a4e525e32504595e8124445a94da294fb391e21232729ef1928a5156b5244af9c99c368f9525393e9254e84593aa75586f13a45a9d7a7127a2264a15329274ae93ab92f453aae8215d47cae0249c4793957cac8391295c95e25d08f1bc87a992d2764e99)
(k 6 10 0x9fc9c11f5bb0a4e2768f15ef195c540954cca44e8a52da935c8bb408c378c967e09d3795e47d2d3902edb52652bc44051e29caf40853a3caf78c565707)))
(br 131
(br 76
(k 7 9 0x2ec94c3ca89c44be723aa1e585768126e3e93a274815e8499f44bc9a810e292af6c2910ee4ac5ec94a697b15a9c04a98972ec5dd64a59681be2a8b25cbb5e854e02a9147b08de972ecfa1cd0f4053b21)
(k 7 11 0x5644eae6426f24a9c9393a8afbc45cc861e4949cc3c4ec86029322a788919c88abc440ce42a4af9cc065643d0113ab990a942e92b2b3213789d0f14aa4240d8412a40c961f4b12a52d3a54a3c5c92a5492b4e9bd2608b78a5422de29d0ee43a457a71))
(br 76
(k 7 11 0x4ad39256294ba9f52d5dc84504df1312b90a2a0df2b243613e85f8552567337a057a48487a43612fe5a4853b010e22ac95a76424e44186f17f6133cac4da570f25e5faed021cc8f0ee5fa74b08fa2fd3a810a53993a40af5220de8123c19c9d87840c3c8f2432fb09dc2765e4e49d8792f43d1f2b25e2ae1e1f51e9b2fe0325)
(k 6 9 0x2e41b54a9111229d022bd4a0daa548ce445d2f52878a4e9d2bd272b1413c54a3c5270f25e9bab64bd5b2990f4d8f749e325f8a509d87a4e5701))))))
(br 124
(br 146
(br 137
(k 7 11 0xc9294b71e2f3141183534092f5047999260d4d1e15e8f264b7306522948bb244593d57bcde27d0b794956bd1320b290a961328f93d05693c65652d2729693b44478af23e96f179a742dc994e9311167110e3cb444788f49b055607d57a4c870f2a50e23caade2ad)
(k 7 13 0x534a6a825326cfa2955a8f0b53dc792955aab0de40a745f84ec045ed54c997c0c1933b3cc4a8832eca0c05334d2e834d3254d4d4bc9b4ad1f0111657bccfa25e5b9cc429e6ab5e8790f2d117e3caac1f4ba52bc55b1512f959762758224e49e5e9d2731f2bde614a793dc49a74f15685d159294bb2b0ce5792a438f27ba4ef3067438f2ad3251f17))
(br 138
(k 7 9 0x2c25dc7d130399e4fa5ec043451e0d2872fd560af9bb44348f255c065ead0673e864a2d7a5688517e64a2ca695a7980adc2068211e57cad297888b102790e240aac9da264a85e8ba3ea2e7af18f8b52ac4bd2b3e87956a3e02f3)
(k 7 11 0x43c8795622687c056e1a31379a743dc9d2ae022ac528b555c063e14b2f11e8709311e875a9a2f3079304695a87921da22d662ab89ab445df61365594e4e8989e34f4a8d152bcc4e5e7178f8a70fac9094d061e64cbc1928b5ece42727d3c445aae62ad25e07d87a756e55b043087d9c87d789312052915a94bc55e60829de23dd1e55cc50a51423e534b1a32716ef14ebce273d)))
(br 128
(br 154
(k 7 11 0x2bcf7529b49d304458f247c8fb0d2523211e9564d74da047ce522811a244d393dd1ea5968b523ef70baa54ebcc3c89111345a965a1e48997e7b8bf2072f23a053ab70c24586d0827510e795a90f0ee790f7488752267b9b5168f52ab445897c54156777bc7c274de53c4de614e9d1363794e851ee4957e9121e43e5e1e2915fa2d6ebd)
(br 94
(k 7 12 0x1367397a643de3e89bcc438a555ab49090f7b9139788b2457eb70bf5b94112e25676f18384abc4ab7984acde9919281116ab97c545f9411167b95f5921e2b2c99788b16e428ce915fd4d0216e9109797eb73990a6913f4adee1a57f4112f83a3f594e92f12ead1ee22d7eb75583dd0a57bcc2149d20e9797add7325)
(br 100
(k 7 10 0x214f30a54788f798f120e95a3cbb4d1e6979e2ad11e23d4a23d2a4bc23e9a950f10f2579a68fa6c84fa56c944788b798f313b95a3d6a23d4a484b512197bdc42ebe0fb5387a5e734c8790f3a99b4b2bc55b2d)
(br 82
(k 7 9 0x57b4682ad0f7243594e8d156c94928f75b8ab2727ba049c9ee39b453210ef12ad5b2d0d197a1e1ccf78f8992de422dc79bc48f88b1e65eab0611b50e4a84665e8b2ea3e2a264466568f27e2ac9d9788f7bb444e83ca2d6e15e6147c864b4d)
(k 7 10 0x39877a592f939753ad10689755b1508a1cc936887ba5e1ef0f2fea69125e54dee7d1ef4540cb41cd2a3dc5d6888f2ac1e51e7d12b97a76420d1a09743796e2e9ce2a2748fa1e90a5e73272932925f9ee90ade5b4d)))))
(br 120
(br 131
(k 7 10 0x1744cd474e97f250e32d14e1c55e478a721e71618f35bcf44dd21a688fa44b72b2f32b289ab65a21c5150e90d364aa512a44c9590838d348bab4958a890a94ad17e7122f1314f3ea2e95968a51f49105340cfa8114b2108f9da2e4f6529592b245c94130c87a9c4594eb7037d3d4e71948b713a53d2a7114543ab65a0bf4dcdc4d92e3cc912b5171316e43d0aa70ba29c8b389170df4f42a562abd)
(k 7 11 0x13529444d4bbe8932e8919a84ecd54d5283eca517535930f2329292d496264557a25b1349592ad0bf9aa5285921878c92f44897b2989adc2961e17a26c92a55933d25b0b8f9031039ecd4a58c9254b44ecf49e9743465aa508b4955a9e856c5e5ac9098a568b8aaf626f3))
(br 131
(k 7 10 0x4b468ab4908bb2e82eb452147d346888f90ab212d4ca044bd323455b370ba43c9143a268fa0a9417662536424f5024654122f314866ec9145564f26485921f5313b9797f372a7130f2a7a0af42bd265b9192d4fa45e5a0de1bd47338f27d29e68cb532254910b748d352d6485d992991925b97e910799292d12279b0a057b29)
(k 7 11 0x122a529a5ea260f2bd92a642951e4c4d155ab4326425f83caf45ecd45eca626b72c22f68232642504ab4a57e56bec23d924f52f4082066aab8f8a510fa9b245e919b8896a9e29e7a8cd4e828108b5ea6a17499116bda0aac2325a9f52d40ca626f3)))))))
(br 137
(br 134
(br 136
(br 123
(k 7 11 0x2fca38bf808bf489ec619a2af8eab70ea8089b568b52e49b2b51e3ecc35faac4b48342e7228a8756856a6d1e515010216fb5932ce63e10a8305ad1cea80a6d7e42d254b4569368f47c4d8f6bf48a644c8a5a8a515171f4383a88b43ab4895788f08bcd51f9c93547e8a2265b4f1323dafd22c9)
(br 129
(k 6 12 0x339ecdf4f09d22e8e4992a264d72f23c49afc5396ab911629d6e648fb1ad3291027a453a3251616947d1c429772153282d3ccec3)
(br 147
(k 7 14 0xc320a990b710e39922996392f3bc4c8eaad105a7adc61a168f4bcb42dd36558b5a6c8f9ecab42d322ac4d89bad95f95d441d499358c32ac9b2e43a9326bada1677cb52e6716e55932256c316eb94b89939a744d8b534556d30755a98626c3a8d12d4d6935694b193251023a992b5296adb0cf6af)
(k 7 14 0x778ef5696e1865cd6d1f2d11734a0a3a92e54a42788568f72d485921d4348a93acb492a2ef10de1d536c9ab878a4c3c6ae8717290a3c4895a2e5213a8871d5927ba5abc1a2b70ad4050e42d2299969172dc45aade2c71a23aa568095a224ad24592d3))))
(br 91
(k 7 11 0x21480ab43499339242988c978c9440cf798842c9e029910a4ad3920b0f4488b12780a1e794c81bd0f17df27956b447b8f9414c9265161e2819eec941419516994b8f71327c8d30f20b014eb0c27497619033dd4eb9206495ee43cae9a22567992c0e52116f140c1d6724cbdd9226c8b1ee4c53978b457a26493cbc8189b87c94a7a5e5a445d6e1e5fce60a91)
(br 86
(k 7 11 0x4c4d124e0d2b5878711d469578f712e7b917351169316a344f29b55be493a1e3ed8e7b822c379e6630312798be5363ed0348a6426497a62794b8971328b4d8979e48f26d5e12eef3ec9cbdc8f1596888bd6672f148af47b87b9ad2e4e52f4590f0f3030b53ee5f013c5363dc8b9173ee5f0122ea194592bc55ec9)
(k 7 11 0x20b392442acf182c3c78b2430e0a909353dea2415e32b07ca0a759ca564a4bd4161e30d223c5929b0c222caf408f7414f1a392120af19582047581b0d2264afc90a562457e3255124451cc9479473257e3de1f314d8f7272f941482c3da21314d86f809cc15d4dcc4d17c8a4a729b80c3c7c9a248a02c7145649590ce9b68a0215d49cce64a6e6248c0e5e99))))
(br 130
(br 94
(br 121
(k 5 7 0x4c9228f14b5586fa99e28b0911c4939398aa06a60df275c9274ade2af)
(k 7 11 0x5f94b5106d2b651a0c3c26e1e938c322eb69126693a063461e26cd12fd2212f012465e991221228f4b89c8f638a455e1730111e91698a0a525d4948090248ce44390237a64274de12d53459c61f071011730f1274ca44e6244204f1404deb94b84b24516b708381916107590f2b94b9330df2720f015792d4a457954538a7be8afa39a4404de1bd5e45a944ac9b37ae61ee9))
(br 78
(br 135
(k 7 10 0x23c799bcab0b9339821f52b26d1e123353e5e64ae0e931013e88148a649c94b244f192939495e622ca70df4113695c95d2257272833d4ca94a0a020fa45b1c92bc54a26c8b4887d1cc448fa6b202789bd72b7)
(br 129
(k 6 10 0x5fadc3a5e2609254ce222949930c8898223c6f78d3d2f1865b93240afe72671722226f2228f52a0c978c31279ca4a88a9499478932dc63a657e91)
(br 147
(k 6 13 0x1c495bc49114a6189b53d1715f2b3dc447da4a5a94a61a564e5257c83e94a8f63bcc09119cd385578ae9bd4ae9156c12ba4497e958834acf39ea645c9f2958f917f2b3984ae4a9c9f4959bd8eb7)
(k 7 12 0x1272b34c0f69107c9ee56f357d2c0f695907a5a4c0f74b8396f79a955e088a451ea5265a61827494f88cac97c042a2a0a234b2a69ef308b498c12dd024c8b723d4b3963cb45f8813e51737869294b99a8b91f58e1825bafc3a6823a525789822bf3d8899e563c4e93049a8a595c45062bc88c645565e24c7b1bd5f072fe020e94454a4ca3cb716e49afcd322223c7ba5abc499325b92f23cbf9cb1d2333))))
(br 150
(br 82
(k 6 10 0x1e2af11622c7da79a2c71723cc57c45e27b0af31c8b22f079c89ca0491256f19288b256a5abc95b4cc788a3c3c50f4584d9f48b11648b458eb721e445013444d1f58e99)
(br 76
(k 5 7 0xd325c73244404934450ec70d163897a450222c9731e224d088a5f534b9a64bd8e7d)
(br 91
(k 5 9 0x22cc31f4a489743d2768a6e788d163a4430c409f52e1f58eb9)
(k 7 14 0x1a5d3350f394897479e225d726f29622491578a9296af34c446091e7986920268ba4c19a8b91a6639a6223cc9b1e7592e502ab0f12e60e31de62a51e60879a1ea91827521e7990f3391e6093657a046395e3c4c7748f647857a258269016a60abcce819c8af79d6443c79abca7b1cce272af3d8c760a44da15f4b3cc489e25c8f1459ec2c69b2023ad2d5e4953963a3cfa93))))
(br 158
(br 121
(k 6 10 0x1562e58226a499a4a5186529747d45c3c22a8b3052a4c939444d152b1c52c408e2609f327454928693e672116952ebc52631d4aaf)
(k 7 10 0x2dcc181cbc444b745982bf25e8a91141e662bcd1304f193854c44f11124cb042bd0223cc13488122d4a6d16e40e22789f67267182574304f193cae4a40e2231c63d442951e5ba2c31d32d32bc4cb0672832d2a89e23443e87b2f4c84ca04713c60e25c5c98e6714a3e9e43ea2d6e24c2245d55cd463abc4990e53ae5830f))
(br 62
(k 7 11 0x94c9d1510394868b1e5eb7266879331a30f94c1c4a61e524af31e2a504af93bcc49e824ac87c1cf378c944a4f1998d39392981c442444592c51e56b978895a028797478c948795e698d33dce60e08f24a9cbc5170f24a2ea72c70f1928f19cabde6404809752512e6718e8b5b939202689e497b4d335d)
(k 7 13 0x1865d2dc6395ef34e42028f31cf14983395e93549122bd02e924e4e52743b0419c8b102af12ac77985798e93748a722cc347893609a4329e2478204c757ba47b3052643c2fe4b034dc81bc445b1c61c9d6e9110f8390f175e649ca0c3c99a0693cdc95bc5d241c5598ed118e459a6f1928c72bcb798e81a1e8b26e4798e9118e40cc723d0f45bc672a5))))))
(br 150
(br 136
(br 123
(k 7 9 0x16e4c9e6c7056a947b8bbc4ad95645e7a4d53645d5a26c64c5c8ba6af31e656aae9e8f08ba74f626a7b798f12e28b91779a3c4798e78ab54a1ec2967a8c9128f2b592af10245d9215a8f2dcea5583e9231748532bf)
(br 99
(k 6 8 0x56bbc998752ad16256bf4c899295a30114f33842dde99abbec8589108b35a969e14b4f77845a4d5ef3)
(k 7 13 0xafc0483a02a93c423e1727064bc42d66b01af94b132fba78204ab68c04fb97842d5a83d2dde971f60f6479f5e221e0249ca922ef17989b8ef3ce521ec6722ef378914809e735348f32048f2027dae4ea296fb103012b652d4ef361847aaf0b11f0112249d4b2a51ef315256bc5923ed0123c47ab4a59173d95af11f69aa2e24a45c2ea64ade2f352abc9592b346022568f14aaf78853d2dded3)))
(br 120
(br 94
(k 7 13 0x4e4204a52749134c8b9c9ec244c957916710e2122f79cadc0e28b2dc45a3dee23c47ce4459c55ef312e23dee20279a055ee911e4396e69830a6c911223ca955e24424707379f52e20e2bde6792443785c5e6af5298516ad)
(k 7 12 0x10718e30d5ef30af1228f1a66783831d57395b8c73dc47da33979917185070f745bcc29685c5d3b41cf348b4422c43b452241d12286c73cd055aa5038a7aaf24a959de8bb4e0e2456e11747bdca487d4495252abde608b2248aaf15e4b9f4578f345a955ac9))
(br 128
(k 7 11 0x1562ad8ead06f4ae8a23e5fc9c5fbdc7495a4e5a30fa992b2a70f2731f2fd2f63a644e53a2bc68b1cf77986f11e9b74823dee5798ef3133309165587963ab54b350f72bde649d072fd2b1365fd4d3222d653dca28fab556b24204b7295562bc3a55f3b4bc48cd66e2650f122f71d23cdee8b07d5b9d21f55a97a98b712e4eba572bd)
(k 7 12 0x14aad41c0d163a955a0c748a6582fb0bd50460a828108ca92a7a2d032917a52aae1e29460a0464ca55e1f7350911f6829910298a958ef30f33dc455e64e52f3cdf7294090f24ef34a5321164b95e5cc1c4b95efb081172b7a0a6a91bdd7ae9))))
(br 138
(br 94
(br 87
(k 6 8 0x1c5e247c1c2e88b1c6a62047149c3889cc6503534781f52a4ad165d78bcc7d8809f51e2534f09b3e92345bcde2ad)
(k 7 12 0xf311e911cc012e8e7d4796cab87847a46062dc48a3d2f28aac9864882ebc4fb074b9e48083c55af925f013ec2b5e3079984a55a7916e8392956c645be5ec9818f941c4891940956f320e32497a73194792f55c0494a8214e7d79bc61e8b11e4a4ab23e4a15b31344f9978a526c78a1c4d8fa971e264a3e0ed3))
(br 86
(k 7 11 0x23cab182c72bc0fb293cd265d16a22cd331e823e44b98e25c8b31d0f412ea648089722d0e4a480a3d5e112af16a45a1c43975e2c91a640cf913598a82464c980a3ca09a21e602ab20e41da65061ef1458458f330a3c7c8619d8f979bc55e34c43abc2adf23e6724065e3c50179a2d8ea5)
(br 158
(k 7 10 0x465165788b304af63bcc31de6991595b9327da0e4c5e6a502ed1de231c7d2826703cb44cf2f4c8a0a647d5b899063a0c5b8ba674c9f582304204f13ea2c4583ea6582c7182175e2af79be45b9f6838af799073cde2c9)
(k 7 10 0xe93cc91091405d240457c65e73516e838877485791945b1de6a520619caf8396e6088b31c5aaba2eabde61e6fb1e7414c8c12dc3c9a660925aea64789823c51623c5aa04f15788963bcdf2504f9202a0c1cb720e639a63ca643c55e0baaf0f14c4ca8b63bcd4a7d))))
(br 158
(br 124
(br 86
(k 7 12 0x2624c916f71ee81cdc608511e55e1e62a65f41304d187a07290d226687a06513e881b45114c8889f56e9d131344f21a29722d0e1e54aab136558d11e69796e37cc5114c88b1e54ac71561a2379e5360e22f4f28b3455e2749710e79a2c1ec8a2e85d79abcb8892abc8badb244baf4faf1)
(br 62
(br 100
(k 5 7 0x10f1e688bdd3724222caf34c47bde234501eb4c69a160e18c878888b2bde6f1)
(k 7 12 0x264439312043db0532653c440e0e8896e2bc8f5284da3cbf24e999bd32175e22d32f182bf2422f5e288982af2ccac7889731cf722d6e2645d6083dccb3928b033c62283037a6c6b339312524ea8f21045af49342bc60e0f4c71161c53b295b923252b724d830f1413055e264275329cca61e444a598f317b89d1269ca2cc73dc1ed3a1127b2d671175265eabde2f3))
(br 94
(k 5 9 0x2743ca3c3886942bc60e26d6f0f2825ba0c4796e1a69b42b247b89d3c55ef3)
(k 7 10 0xfb33a64839830f1ee63916f312a54b248890f8398212a45bc5e611ea964abc7b9163dd0f15f3717e57d15022bc4ca2d1e10f83aa5e2c31322dcf39b8888c2af1393cd166515230b251e43cf363a948795622d6e3dde622f071e2f35784797e4455f2b0ca0d3292ade3390d21a60f0f2969389a9a61e0f6af7bbcd8613341484a58cb1108343d3279b454a9d))))
(br 120
(k 7 15 0x43c30e1eb70599588b26c3896e9d174164e27d87c1c8798e274459755ef3143878438de5388f4e95e4ad2e4d8539f5170f838790972bcfa2bda220638c1d17295688b15aaf79af410a5bc860e15aaf798479e62bcd3839f64ac90f34e883206673ccfa0f330d5f2b033b0e5255c0cd2116951a4ad1ee7d648af0fac930c3d9168704aabe56f32acbb11)
(k 7 11 0x63906648c999becf30992ae4247c8f8b89aa2f5b3ec2148b4797eab41845e96a515268a649aaad5a23d1f22f391174c51e22c7b57d2de614590aa6732428ba3d92f717e1361f4ca9908f2ea62ab1872b3386889d34cde992e44593aa54189d23c4eadc17c6f4ea645b9564ca6c4795663a955b03)))
(br 146
(br 120
(br 86
(k 6 9 0xadabd034988755be43e89b81824eb6af137037cb2422e504c93ea2cc23e55d1f2aea2d12488a4d043793345be4f2a5)
(k 7 10 0x24422caf838c72bde60af49cac52d5e7bbce2220c49cac24d5ef37c87991f2b26cbf15e51da707648af06d959f2889928f10f458f95755ef3529f44ae6641cf32de1e2729dc1cb781947126228b92ecac93bce220fa34ce434956498bb2b08f4e5ee93bcdf211f414ec4787ba3e57172ac7cbcd4a9d))
(br 124
(k 7 12 0x60d2d2720e22caf3dd7e23c5120537454a4799362657ec715551d5331e4260d7449da2132d1099132a5688f460ad67222e55c9c7ba4f451ee49e8224e675a9213cdb656444d10514453668c9de69d28a23c7baac9d93847c1cbf9889597e8314547b264249d394acf368af44e8a55591163868a2260b1c60a22ab7b8af3047996e4ca7421d2eab15e60b1e4e0f252aac60ca452b1e06ad)
(k 7 11 0xd126e07292b25ca94819323454152a74798f31ef0f4d879506561ee57a063243cf71eef368af4909ee32464ca6061ee157192fe06831214d5ef472072b2964acd14664ef34e818eaf79c9c68a6af71324798e55c0d5b11)))
(br 94
(k 6 9 0x819ee9994e9d2669ca2c22d56ad15e23deef3079818819e52e2033323280c0d164dc8c921405168f7b868bdd214055ee9)
(br 86
(k 7 11 0x1ee81a9411930a2d1e22c911167963845bdc3de8a79a5eb564c042acc7439225289d11652aacc77d8a09922ad6b01051526b557bce4e23d4f244638ab45a960623c68adc22d1ea518e47a1c4793622d4aab7bc443a8f74c50a16a673dcd23dc97c9d033c893bccc95792916a8f31c2d52e4ccf21a25acccce7b8791ee999c516ab438d122c809e54af9)
(k 7 12 0x246321ee819f71952ba49c927798a59199cbcd4a4bd393045290114ad17b901304d193bcdf20df0322e204692955640e566717223d4a8315f233177b91981a441a5ee174b52dca5af8adb0ca58b92747c618d239afd57011866896a1bcb530d5e23f3911f4b1865a9a3277bbce229d)))))))))
(br 97
(br 123
(br 125
(k 7 11 0x2424863e2757f2512f809219cc14404548ce488e6c997c34294819c891af51743452c152224f1748c869368ccbe0228b174642465f0d64bf426b018b891d1632e91364297e26c859791f21b2f8091f418b94dc9ba5f0d4893710ab910a8ba3e8323e4d4fd4365e45e5a9109186b269e2073f26e8babc4a8854c8991ed22bf0e64b8f71f04e946021449aa1a654887364cbe8b11)
(br 121
(k 6 9 0x1ed5f270852748b2f90157c5d0f1164e89b09eab22e5e26cab8784beb67b57c64214774d8404d359458459dc2236b45a1d571f)
(br 129
(k 6 10 0x1d3194344352264c4464864c44e9a797c17b21445d280851cea48a0222d92992de1b2f123808ab244c92029988886a6486a029b5b9112f5d2bf)
(k 7 11 0x10507792c041328b17e9d808b982adce9272808f92dc9796e8b28a7b1013da5eab8f850502bd12305102c98cbf42bc9d808e921e85264b70bf809ae963a4429a48120264a1c7e9014ea648289d4cadd1640480922399194053b4529e5fbc4f62fc7ea3f3943c9797f0155c44748a2a631f272172915e993197e8a6a2f1912d48ba4928b97e94ba2c7e2209d92a64e913196a9a4eadc274b98bbf60323))))
(br 87
(br 121
(k 7 12 0x4548ac1c254bb1922ae90a97ea0283927889278c85d8ad1420511102fd0cb0522240ba5224aca48b93b8aa1e0872b93893c4495c06968f13d409f22063280927888a5cad0f49e0a9d20e43a0a09134c148117444a9452af5d2f1)
(br 116
(k 6 9 0x13b2773908f9b9e32b0819c8811e2a595bf45f93717af195c04405161194554a91406762229d9173714a4097b0195c1c12305294bd9b83d92688a465222f3525b1107b48ca480af502fb)
(br 126
(k 7 11 0x45d0110280ad7071074592529d5b41d0d404f7230a9244788ca8110e48b261a2f49ea950527ac98c93d1224a9ac809224f592a783cec29481a9a528887ca229d294959e90d28a94881869be5e12af92f51107b48b257e245114a5613c60b2b13a5850d1652229480a229d09397a045fa0a913385f92a752f443522c9414958a99fc44e2fb)
(k 7 14 0x24e406972b03492652c16570f0f940445a1f0595848c8c86be449657051054ea1b013d90d2742462e97d15f711064bc5013d9052036106f829c48287cd16027b9990d252404a7a6bc4127053c4e24f52d4553f12a8094f632028accec220a789c4df5914a5e94d808f11e36327b337cd165622c43d397c9391be0a789c4516024950525aa2c06668a9e27b9d882a224e475909c5f707))))
(br 135
(br 157
(k 7 11 0x101064c35e229a992752f809011124c97248c351f82adc0c28aa2d058fbcc1bc4cadcd64b54e10e916486b17a52992a78c82dcc995cbe0226cab11664a3cb714a64cf448c163efd053ca62a54cb97ea1a3c435be44590e204c94b91e9517ab90d6214b6a79e8951a4b911e53a94ae8f168a1a5cade0b07)
(br 149
(k 7 10 0x2744ac1c4d878a533145bf478a0e41482d3c88cc5fa4c4ab4ca5c4c895415fa3e4bd41c5ea147ea1a55a6662a7096916c90bb11908f94d4809fac93c888a5c539118f9cc88a2d2a1171f24d3525a26d3a45c460a8f1314a5fa10653972fd0794194ef99e9291fab94365e404f9908911e48b4a44c9230d2222c30193a7414a2e9cd3a4bae60ab7)
(k 6 9 0x1190e24ac1cf31164b9321166b5b86b47de61e4951ae069b105929014162247dfa26a466234f81853c651f79aac799e22460a808fd23cb70d64c54f438685bbe45bc14255f291bf63f4b)))
(br 129
(br 95
(br 100
(k 5 9 0x4a93649d36228509186adc24d22fd1257e8910670ba2a8cb2f35a2e1a99)
(br 128
(k 5 7 0x4890d45c4486a642049945af424b595e840ad4797c8692de6a554a6d643986740d16229d)
(k 7 11 0x17a94bf50d1d286ad439aa48ca0a4c5fa86a2c4d888a153221a995490d20b25103192da9bab7114e99c0d311429113889d5b87317a7ca32829297e89386a2cea26c42a6422e66446b6a921a8c9193c478c164a0fa38d3caaa0b5988a74cf2b1197e88f2de1a13b2524b0d10d5b9d335409150fb94bf50d4c886c1c86c9491bf57a1d33524c2763286ade0a3f49f895a8c341c4d24090d4ca762291)))
(br 71
(k 7 12 0x1e6489172443a8bb014bd4424e561fb292f5054d5224ade64d4f9809e41ec9e465e629490af45ecd492a42f9446029d0811d474af45cc1482a94978f92f6423e60a9d9589bc650d0a5265fa5eba41732b40526794d8b92c299242868a3af5d2855599c48a021e680a22c5901a5cdc82915464fd434c29ecec4349a1235919e4a4a8f12d47980cacae24a3f632750f291099a697a7ca6a88c06668b)
(br 55
(k 7 12 0x19d050ce3a9923c60afd0ea4ed93071164d5053a9114144daf4cee911622d020ce9b22de22232527b194ebcc94a222de0a14a5eba4689e221a890e29d888719cc14ce252e9414ea6489eba494c544d93b2579cfc40516405114a888bf474af50219288a0a5ea2c679b888a0a749b48aa227d3f433af6524442b3075297a88c053a41449a8e7517b0109b4b8b745b261b2f)
(br 151
(k 7 11 0xea654899c4359255a2c55a5ca70fd193117d9052f44b9d4f374865414a39d44b89945b261a0f2672c23a4997da5e025f12a3f515445014c8489929912b3ed4e65949154444a933015585ec84244cf115c90525683c444460f014e84ba6425c9933a14911014c92229e9964a2c48a761a4f)
(k 6 11 0x25dd213321414e933ce4889fac93cc24e0a214817484bba4ea648e9798339e73d20e79a229501ee32917e86721a91889e7051164b8a53f522e90f60d192a336741d163a50595adc9f3f)))))
(br 75
(br 125
(k 7 11 0x2224b4797ec7c1e49d7e89996cbc4a5052e5d23f63e2531912305434749330197c9c40a420ea48cbe1a8288117a3a9230d07538923058384aa04339745150648aa2998885ea8294a0a88cac3a9320b933d662282ce44c97a40a2282a45fa56441ceb450ea40a448885d82ae5d33f)
(br 131
(k 6 8 0x254f132453923050b98f925255172b0ea1bc7cd16023e50519c2f65f011722e63247d2a5b9d89512aa2c7e5733)
(br 143
(k 7 10 0x1330bb110d1a5a222ad3397a64b7266a58a5a3cab4349d8896ef924e99a224453249d3352ca593a94a1a5ccad6f05276959924ae0a2773d11195c164e2728088f64a2cab20b2b998828f2911454c6464156e416232b17a176230110e3cb2696fd)
(k 6 9 0x7e919172a2aad3b4ae032f1053a6561fb2b25701a58325fb1920ae925618c9592e96102b5081209725d9ac06668f10d7c84f6324add33f25686cbdfa2750d2e60323))))
(br 69
(br 153
(br 131
(k 6 10 0x2fc8884ca0a88afe6e5145fce64a67125255fa4e60a7525e8f879478992f505078cae5a4ec457e91079979112f57e2049d16a3ca3e3e2763aa94f94144092a4eaf4df01)
(k 7 10 0xc988c7c23cf174848c944eadd118fc1412264cfe3211f198b90517f3920a88cac4457e5b84f47a4447b263efd0aca049d5f8770ee8ca3c415352f5d2325fa88afe2e1923dbf43b92f5fa643f4c21a325b791117a2e9fb595149e8f0734c8bf4eade3f01))
(k 6 8 0x11141425519918c94147b20ab78fbf4a38a90def14dd250de9595c1c4ae2212a4c903150a2c94def18384abf48ac163ef3))
(k 6 8 0x12f202bf222276912232b8284eadc4153b118089d0914053b3b2224460b2b7ec7c97894a0b1f7e9d2fb)))))))
(br 92
(br 94
(br 116
(k 7 11 0xf71294961e12ba0c95ee951f69b29c859ee10a16cf641a9e0604190a5b9da9c9092b7892b9392120a9ebc5019d9be1e9d0de164318de7921e418f2614a890ab210f7bc96826121687a2ef12625064a22ef19ac050a14f92cac7da17010a0c952d4169f0f40a5c7d8de21c30a0c9a9e47991743e564ce0e6f4a84b9bc8790790a026129d02af)
(br 126
(br 125
(k 5 8 0x4babe5679a048184b95f2b3cd035122e3de3e15e873de4625caf40a4426eb296897cee3301)
(k 7 12 0xf72032d23e8585ba5c9f2564648eb33123283a561074ac8d2f8092b879bc82ab210305566c206b28c8c8cca559a8883d666225f3b0ee4da0f5980c942046f9486f07995a7280a5e96103512330197895c6440ce60a54453d2e30a05017b847cf69106710e91699ef393cd01acc5c20af14e8974083ccf34b13b4bcbc95bdd0aa7))
(br 121
(k 5 6 0x4f4f715e26d2b7bc0481a4e1ef25489252321be4a7dc9d5f05)
(k 7 13 0x1e4a710b0f32b29bdc38a8225caf42e420a27d48c1440ca640c37c9e321bd364be5701121579a6878793eca7818d32bd3b1254a8979dcb60240c256c6a793643b4c95a16af0a7436470f2064b95f3b7883c676af0811be769712287b4e0b0710b43de249c92a669713a2047d4bc86020733792548c3c3c8fa99a4a1f616978289d93b256731ed3aa72423c8912760b2581882c6453c343ec05eeb7))))
(br 82
(br 126
(k 7 11 0x3ca321773328cc42ed2b999197d85dc662f0121e8b9d2f10bb91863c063e4e533202fb1e680c961618e4e4ce810c79cbc463c04a89a61865a3c49dcb4cebb8bd6431ce619d521ec45e76675d92d12ba492a938792ee772578c144ad0b87a067b9762a5030939be0b2b9992b2ed4e1ec639766d1033d9569588cd3d76678b8639ec8fa5e4b539a799df711)
(br 116
(k 6 9 0x21e8bc9482834e0a6f54921176873c888aec47b4c878f15dc94db4d20a22f1141552445055dcf44049da9ef192811f0f4f6567dc9e0a9d)
(k 7 10 0x10f3cc4ed770704eadcf3878d312a90aee0f25081a4ef34e8bb2de5a136b73cc4a8f279aec9aa429d92c043c5014e81e67ebb34e0e1f493c041e49d92bc5e623c9394e3ea756f0527a1bcfb9688710b37a3cda1ec969e28293d7999d7622e82d3482917819ef3d0d33e9f64ac43a1f3345c42e1e7d47cb5522427bd3431cd33dc5c819257bbcc79a0618e7b7d87d93c153b11)))
(br 130
(br 147
(br 91
(k 5 7 0x25c1d61a9112b4b8f31111834128cad3a6f103111b8cac4064b5d4e90b2320ba5b8fcad2e7d)
(br 79
(k 7 10 0xb52ea743e92b5a93a21ab52069d3dc4449a22444ba4ac49657190f633bed02fd0ba378978b9f65a8379ec8f2162555d959f65d4eba47e87b0fd9599c1752e538b83dcac4adfa4ec2cde07b4ecad6a1cc4999c2055e2045d399edf6c10fb608a79bc7ebec7d578fb1f522204339f56a222511bc1f656b53ed3af3)
(k 7 12 0xb50511a6569d2bc23e5611e9d81c4495bf44e8bb4ae32c11398b8af0f25794c6f0f2b52e85ac0c5764a23e1f2b4eba44e87eabcaea764a2bb193e87927495c056af30f615e813389d2bdd229e95a6a8cabde605f2ea5c90a5a4fdfaaf60bec0fb33a05fa0ceb57985a9f66710f40a5d821826725c6092f2512b3cd012e90d3aad51eab)))
(br 157
(k 7 11 0x14f0f21e5383aad51ed30817e84fe5687a0582971223c4ce41ce6304609d2839cc839e6f157838c1c4851f0fb44cacba256fd40b052e3f4f313ae924a9e9f614e5d20632c18190d1e25d2044886740bf447cba47ccef312540ba48b94e3f48937b05769f1e23c4ce274e61f443ce6a78198e12b449026f24243e56819f52eb7)
(br 91
(k 6 10 0x1f53f4ccc713a3389d6383aa449d2787d4b87e93b712ace70f2321f475206c229e1af71d28f89d929ee63bcc1f5ee12b4e9bc7ba7e909f52f0b)
(br 79
(k 7 10 0x3ed0b2167d90b83d2c3ed8242e0f331d2799073cd4b1fa1ee224860f337d8754cc92a1b4b85abc74a6a07347a752d3f6223a61641d2547de70f1e6748e94b89fbf5223cce911e798733dc453a494fb0ba3ac658303)
(k 7 12 0xfd60c2ca590730666fb24a3a90720f3324afd859113f4c120e749834b23290a2252d83337d9e6af29679b1c52e4a0ba88ba6563f49d85c3c79848c65fa1197ecfc9fa762210f3c922fd275d204897e32fd16a7da75830316a2a4b588840cccd340c8bcb4444812e9112065b0f749033dde61e687cf4879a67dcb582ab)))))
(br 136
(br 91
(k 5 9 0x18e12377a434f87a4e6b0973692d4893ae9091204da42cfa2ad4ef7)
(br 85
(k 7 10 0xe927af724e9734c34ca7c3c47bdd0d428814bc9421a7ea4aa7a052efb0e64b81ef192ed8c176067ba1b4f42a9c34dde799f67b8fb3cd2b2e8819eef309f8190323ef7799767a3bd013ee5a3dc9f206699ee811a67b9d61ab5)
(br 79
(br 46
(k 7 9 0x3dd031f667102730c1a087d78aec60919408fd1fac14a8fa971e62ec78cae2e3f44abccde3f5f61e73d1e7453f4faaf1063d9170e993bccde53879d3df69d26a48535a6895c1cf722f031030cebba7bce7ab5)
(k 7 11 0x15e5aa54579f48188f2067b4a90322e79c9dd21e7277ba747e8fd0c1399175d92f2d2686725cfa21ce91ef27206799ef193687ba7a6d1ef0d5aa043ce4e7b9213e82560e7dd2c4ae0274c9c14f60c85f63edd2bb0fa5a9f6f7968b54845abde1a75))
(br 46
(k 7 10 0x3f69f2b3ec7896abb1524289ea1a853f52f3f083cf50a3f52ec112a24f2b2ecde1e73d5a9031fb4f7d99c5a92b31d031fa83c3c2d606f3a787b4ac958e9799bcb593a747792b789192332b7e8fd0fda7ce4bb7d878a545a93b351e33d2327dbf5e6af)
(k 6 8 0x95579f457c3431e06798fb1bcb54a9d29d12e15e5d8ceb586893abc3e88519df687255fa8115e0fa5ac0452d5e5dc1c176a5d3d5efb96857bec57ad61a75)))))
(k 7 11 0x10b232799d23a65b0120629d6f0d1f683a5a20629e0f3d1f72d408859f69d903484eb0710f3c94eb78686731c5dbbc4b9195d97c3c8fa4ad4e4bce97dabc42d4b8b94b3a69f0f0978b9f653aac43a5a2ed3d8ca7c43cf227c97378fa53addfb29)))))
(br 87
(br 162
(br 94
(br 131
(k 7 9 0x3f4176714a9230d0f69d1a251ca795a16455e68f12174874cac979d33914e19df6bb7e8910fb2d8f2bb0f2f38aa04565234894727648d16bb14b45c2e6e2467d7792342c799fa74d04799768b21618577174a84acac4ad1e45bcd4ef1)
(k 7 10 0x22ef93dd0b1f6789170918bbbc9292585bdcfb86ab41c4f105d7da062af31a22ecf34088ca2ca394a40c9616e9091bde324ac9294f2386a16435254647bcac389221c4f3459194acdf538b8e9938710f64ea442ec7bcae2e86a2a3a4f78ca05f6fd))
(br 82
(br 121
(k 6 10 0xf978c947d8e992c2c4f4ef408797c8f78092b2b50778c5c7484ad35357bc6480869488873089163887254e97888c8ca3cbf5031504ac1ce9a78bb2548cbde2e4b5237d8f127af91ee4ea064b11)
(br 116
(k 5 8 0x4ae9a9dc1c103594d62a103414d6324bc4ecce22fb07b41e762b50e0e65110232a1df62b5170b)
(k 7 11 0x2552180c2c3be161df231df0b09cc5dee43becf711222275f20f29d8081e69a43c848b87943d2de2405150ea446034b47c1c83832b45f60d131c9143bec21c7b20df6f78889791145dee43b1e021073cd2c68bdde2ad20e45d07408bb2760f6815dc5da6444f70f6ef15a3e5770791897c1c979277bc5e563de161153cc0421d53110ca91092a1eb2978f73da05f6fd)))
(br 100
(k 7 11 0x80c2c7c85d10b77a027d9f5521f4859ee7dc352311119405113dcfa454a92ebcc7d90143519102fb4382ea2c8c9f4755f8ef0979ee7532902fb0f63288b3eceb0d48bf47e89188b79a16ef0a932bee221f4859d60242c3de2f017889724c2ea2c4592f48d254edf68710e791117790b809f642c977b9d61aad)
(br 79
(k 7 12 0x568fa1ec7d4e87d10b3ece67890779a549d2e8733ac44839e63c483bf4f33052a3cd074ebe4123177b8f74e85acf5192e894c84289a23c4de42d295a9c60e12a9e9ee7d1bdfa2d52d0defd6086f34485a0e88a6afb74816d6a9316a37a970b2ec8712d7dba4888c25abdde681)
(br 124
(k 6 8 0xfd868812ee0f2314b0bac13f62e3c4a5a3c7ea0490a2e94a760f2b2664ce0e60bec7da561e67a49e221f65d8a84a9760ef3)
(k 7 11 0x3cd0d0f32b5de748e97d8bb3cc9d1e65d1d60e1f7392462eaec74cac8cbcc5d907979d5fb290f121a1eddefd086ab5e307919074944e9a4751de909f43d85d1d60e8b0ad77a02b585813d5a654349d0bb41ce23d89533a049aa1a45c879c90d205765d1525a9392a48695b4b32838c1c67409d5f64d4810eaa913a2d5023a8ba297171e33f83a544d61693ba5e711))))))
(br 152
(br 94
(k 7 11 0x10b127868348c28bc36022870d21b5b465e2ad0ca52d2b42d1e17e9146414f4b1bce29578c1c8092b838a5a4293cd616e921e9192b14b0b2ae4dc8d16539331e286cac12af138c8cdefd2968aa4e49cb1a9715a98e90c2389fa22f2d74a55e2f3)
(br 82
(k 7 11 0x839fb2b24ea59eef31e652cf7889d27ec2c839073f6563a4fd8592529ca5a2a54a2c7ca227d185e7611013de1641c466174d7490113585bdd5a4cd3b48d0b7ecdc3dc8087b7b9b62252cf911643c055a4044ac641e55b2579901232859f5250f28b7eb1c4952d242a5d360e29693c2dd24947bcb4929f5e642d074547bc947b9d35b4655a3e448e0e256175927685ba5faf1)
(br 100
(k 7 10 0x10b12342cf78690b21af747c442461a29d25788a93e4f110e9294e5ac34e229c90a5a3be7a7d087b8a5eb547c1c7c911456a64565241de2f31ee839f2809274ac21e965fa5f0122e45e16f78687d1e49ec1c21ce23cc343e8f22247986d6de2ad)
(k 7 12 0x17697bf480877c9e1a454ef21afd2e8c743486a5efd3a88bd8c3ec9d4b24e8a9fb291d24ab1de711107434879763d8bb2e8eafd21a78ab6461079e9fa8f0712560ef111778c365631cf179be42171120e7eca52a15a3f52a7b96b1186879974839f445ce2ad1e67ea55e29f))))
(br 147
(br 82
(br 116
(k 6 10 0x7992a745362a9aa4af1256495e61e4ad3f4799fb257894c496565066e256817ea0229e56c2c92cade2204f1799bc40525a09018289d9254d6168299e6efb1ee4ae0a4549bc152585882cddf6d1)
(k 7 10 0x24e0a7bcac68c2c0fa68c165640616257013bcf71105f91a561033d7792b14e024bcf7067b0c144aa0b3731df6fd0bb8c93d1fb013be2e2048aa228914c47cac5d9473de57199290131df6f322a8ca2220268bdd1e2448f1157da321e602876393b42c80a2a92d2c688f992bdde2ad))
(br 94
(k 7 11 0x161959370106995a16d1101ac8672467b48882a5e24481ac99c27481489edf607b7dc142edf680cbc80838a544aa05f75937bf43ee5256480c5caca5efb10ed107b1e6b29186842e5a8aa327d1ee43a45e24047ba16d147ab4101b093578c5d0f9586124ad1858954a437a7485a5680976817dba4379194051e404fb2026f4e8569f51722ee9465e2f3)
(br 100
(k 7 10 0x1014350b0da968f74887bcb4fa22e912d61b110f129959378ef3e838c35f63ec779f75911e439f5523ed2f0fb438f647afc7dbdd22fd232789014d8a9119549f480ad51e22afb4951948bcc3ee521df110da348ea3dcfb01478b54448b8ea3ed0f018689da1c86a24790f6809f5e2ad)
(br 79
(k 7 11 0x22ee90fb7489e9d28ca05fb29125788711a61a21b234adfa60be4809014350e20292a1a87aca424ddee13b014ac92c2dd3110f1276560fa812441ed02fb7e8892441ecd29d25619df6274951ecde68a05d20de5a9a20bb611edf68160c148c84f60afb3a519949014451942c4ad0b88ba4f72327dc153a21674a0a7bcade2f3)
(br 130
(k 6 12 0x2d4aa404fa344d24950f889fa0a647c3dd2204c760cac7e89d25423cda4ad3a69749374ad0108f95a02d160c2c488671ed024a49d7488160bec3e96a4d4f91e32b9283892b4f52c2e94f38a75f6f3)
(k 7 10 0x3047dba4276024056af31de859230faf33a45dbbdfa0bf85bf61a3f468ba44bdfa752168aa32f37dca44bc3dbbc3f58f01102349230d918fd40656434e921a4dca23ac06160ef25725aca544ae2e1b49d9284e9a56ae979c441fa889ed011fa97c364621a7521b1795834c34c17d84ebede6f9))))))
(br 82
(br 116
(k 6 10 0x1192032512b82c3c50440ce62e0a92ee82818c840ce50192bf45bc33c2d012a5f7212e219d0290905688814848ca0e7db4456c066f15080cad16455a22970b34c465397e9498ad4e2e45e4af1)
(k 7 11 0x82c2c404a5c15154792d495e30720a24a8f80892a04c78a896c1d190bb83c95e2f32021f6c78a92525a92a328778ab49b98e4789d0a98ca2a8f4891708299e2afb12a45525a9895b0c1c4f6824ac9994f392ecf382c650224a8ad652f809072b29512a92c15e2fd))
(br 100
(k 7 10 0x42c8694b5652f17e97a3e0225691c350f42de2ad12d808814062a12db0a04918692d4f45dc95e30702ea0448ca62a41de2f308f54e2e839f64551721a4cca7838479c4818bd64409e27d9e87121b01097379173cd167d85d2f54e2a4fa8106b21ea67da465efd)
(br 94
(k 7 14 0x20a12c8180c2c4b60225c3890248ce4bb8292d123398688123e2a2168f1224a52d45d2a7178c1c455f2808695647da461a48ca59e448afd3d78ab4379051772f408fb22f6b0fb829073ee5e81b68fb48d222a7172028693383c8c8690239880a062afbacbf48c9fa82a8e415021a30b3eeda4952922f2d2530f2168bbc4d245eb2e924a8c85d8a84890315478539f72d297254e92b48c3ec65e2f3)
(k 7 12 0x7dc341e29512578cf60e2327dc55e620e798de7da32957e8d13edd21f6e921e3a616f39aa0420ef13e912408f12050e9085322e7d99cc1252869e3073cd2af91f625478a244a93a69244859a28b9f68174878a2491122174448e26f4ad644ad1c928e21bc713a52a1f632818389a8baf12165da05e620e41cde5a9a20e70b7da058305)))))))
(br 82
(br 147
(br 99
(br 130
(k 6 10 0x2565dbf480a3e7e8699cc9192848c7c4ec04f697a64808919286d245a221c7b1bdf6f30f21f53a3443993b014c87b48adc889fa92a32444f31232568895a76028f)
(k 7 10 0x9196bcc5b9e64950b5655af11157995a92be41e690a5f254e879cbe5a1e41f3253cd2c48a5a4d4f32f56c043ce7e3bda61df2f569254e897c043ce4aef96c44266624be3221c811e6a99f813d52264e687081479329596880cbd3a23e8cab448d4b2996e97c3c78a62f310f3bca63da5eacc04f2fd))
(br 78
(br 91
(k 6 9 0x4151f13782c649592b8790f4ae06205e72512520b3340c048284ae82fd4463214495c14f3928fd49495c16027d1ee39905485117490b11e39cae0299)
(br 71
(k 6 9 0x4bc8c8732264a1a6030512544492c04d23bd2544ba445c88a02f37b911464348a3254060a7d20a88921445d216d0b20b2b80a64979257b87992244c95d2d1)
(br 76
(k 6 11 0x415d25f10b2fa5e3a4f9414d1445e72525a92a0a0e6ab97c04809fa7b87b3ce0b1f0f32d9570f040c1482c8511344ce445e621f2b346026f)
(k 7 10 0x495ef1741437892c1448a02f74f92f3dc4960a7d25e25725829bc9794142c4fc5dee2454182beccefd09e7b8fb2162d9bc4192544b44ba3443e64a80cbc7dc14495013e9a2f733bcc9e82063278a7e4a2f4f3414798e63ccce9f7d919077448f333c95a23cc4488927901399a67b040c0d7a2232579892bc501106818299cdee9))))
(br 93
(k 7 9 0xef17b2525e82bf47eba4969fa9791f43a643ed014c86f21c9f798bd7489f7e896c05111f6e910efd39d141946f4c95a40437c1447e0b112b4446b21be0afd0dee9338871126f1d29f0de9923282995e737)
(br 84
(k 7 12 0x96c04829ee257056991f3bc779eca88ef2568cc15a67ba3e9a404ef257053de5b1105b19e0a1564f12d3e88368a3deef30d34de0a414798d345cd136a3c34c23e5717344daf1a69034150f9eba41d2f13788f0ef4ad327d9ce5a21c7c8879dcf4809de7dcbc4acf38c9f70522e45e56859f6e9338265564f17c95a3deefd)
(br 72
(br 71
(k 6 9 0x42c7496c25505968e9415a7251a64a896c450125a56c948bbf5ee611d23f4bd828bd7ba640b7017b885d34ad7489285ba69b4b086d92af60ad1)
(k 7 10 0x2b4454fd748d18299cb710592905748f3264465eeb7968f722a82a647badd7a414e92dc9f21e778e94153e671192f92b2567dc653ef77ea0420abd4c9d23a5053dd6e3ec4c90b415f72d256f77e9cc7b8f30cefd2b4568677eba62e1e71913f2b1e72d20afd1eead928e912d829eeb70ee43ab5a2f1))
(k 3 3 0x2b43795ae9))))))
(br 157
(br 99
(k 7 12 0x1254bcd134c4895afb24a7dbcc5b9e623287a1d5af10bb2068f929e622a8b1e27956be42ee3e2728199c912ecd12569c9228f929190e697c7c1cd3985a07255b92522b1979c142f92a92a2e4e4bb48d0fa082885dd64ca8712b43e6217d25789e4aca543992578c163e20b393cc4acf63395b417d853e62a0c3ddefd)
(br 93
(br 120
(k 6 9 0x12a82a7c47da682830c7d0e28a4ac7d0533bf41e62a9686f4594b20f0592bcc0f3154b5255151943ab43390f4588ca4292c0c908ad8cc2ca0c3cdee9)
(k 7 10 0x10522a4be5b011158fa028ca4af327a0df0f5eba4404874c880cbc9f12a82c7cef33bf447e02748ef10e33c7dfa3e4ef83880a32f310e4fc1c40d075eba427d2a47c83a3e674391923295d05d2fd40d1497a0e798415e66f4c8fd569212031506520dd24fc0c8fa32328465d240e0a6f20a9f40bf4cf37))
(br 105
(k 7 10 0x12b03207051f247e0a992b445e5e828613c50f778409e2538ce790f2186322635978a548a873489e3058fbf4232959b4a695b158584ec947888bbc4da56cd468a4a8ca433d818f121e2ba9fcade26d23292a753d8287914448e828122e929038ca448ca46928ef27c9ca566f8bbc5fae9)
(br 129
(br 78
(k 6 9 0x4d5210f32520a7e88bbc519415d227c3cadc1a5d28f0e9788e94bc798099e4a4b1017e9321012da7dd2484cefb232465a23a6433d)
(k 7 11 0x3f4e90fd3a4cf371d27ebc439a7a3a4865350520f3d3f48b932e933a3c4f88cd451e0a77e9e4e64bc929f6e9414ce9122a3464a23e3215a80ba44660325b78ef1e642cce97921779bc3287ea54a6a6a9eba63282a3e6e494489a3150793262a3264b01193210952dee947c668a3cc19c795e8dae94147788f19cda3e95b2512b7490f988e98c90592bf5e28b))
(br 135
(br 120
(k 6 7 0x121414688dee916e345d273099a2a6f748e9202839bc7d8299c7991f405fa202b73cd07829014c5191123c8d315415d28b)
(k 7 10 0xb722a8cbcc9ea2ae91325b8b72d899184a93390145bf442ce60e7053a4b612c731fa7496d5246497c04809fa9523e83a03051fa829058aba4809fa3f5d22560b6145a3c569055b9157488f9de80985fa074c2d1f33bf552ab1d233880c14414dee95492f3e480a0f0515697a32fd1197e90182ba4e69d))
(k 7 11 0x5bc7c9783395a80bf63e5f12f7d8812560e20483a76026f20a465557490780a3c7c9fa2b50780bbc2330ba79de3f4b78f91f3be0ef120a4044151940a026f7e856aac80a324648fa330155bf4c23f420cf3404df530e92b5f6ab8a867324ad23ef310b77adc42d055b90742cce648795690742c4aa0b1f799bde33f))))))
(br 99
(br 126
(k 6 8 0x3c43cde2791a6ac9f2612222563e43ddf4f216404ef91861079879ef0195d04858ad2ed013ceb27cc944ad2a7b8a0c3cf243cbb77880a1e9597723065439114ac2e3e99)
(k 7 9 0x22f0342c7c9254b6029914d789f20794c9f602b720226f4d8c88710f77d3e2a404f925b1592bcc7b8f73cc79bbe7a257010329128785bbc42d52a5bde5b111e640c68a4af78895924af7789257c89190f979e421f233ca1c3e64a9abde02ad))
(br 120
(br 126
(k 6 9 0x3a41e73f10e5d9a71f8588b20269bbc3bd163cc0e4759077c8d2b838bb4052b858ab25422d5224cf2e987d045d88791a3e48e1ef9)
(k 7 12 0x22f032b2a688b5e84a9f292aecd34385ea2cd347c1c8783cd34bd8194d7badc819252b33f43c85a1f4b4593923287d3410e45d662a5d07cc1e97255d836d348bcb4a5923257bbcc2067cc94ee3ccde10743cf28b1e692a8a8caed0e45c7cc95eead1e622e2ea0879c2c27e063cd2b7bc5e6a56834535459121bcef0bb3bc3cf25d08b8194b8583bbde2e1370f09b2ecef03929b69a0f30b2ec3cc0d7ae9))
(br 85
(k 7 10 0x7ec3cad12d40cd325af788896bdde64f5d24cc4c933504cf0f132f77eaa4878f93f501958ef40487bf616222655dc3aa0256a234b24a4f622405d2232611e55b35818fd455110e9328f23a53d8cc0ca78a9456c6a5c3c15a96c469e2a46143bdde68b)
(br 71
(k 7 10 0xfd3cd0b25685a443989b338b1ba523032063f656346163cd2b42cfd54bdc43df24f5d23a4f71ee87a16878892514b40e4a96c443d86185bf522d316f818c969864be50b233039092521ef313340c970721699a071110b8389169bf52a1fad33cc4d5178c9154d517444cb0326e1969e1be6669a1f0b7488cc0c749fa80cac36a227ec2c40485a9711aabcdee8b)
(k 7 12 0x1033e5110f37bcb469a1681c54859ee6992f818f740de64bc77d0576fd1fa7b953838fd29677c1da63dc699ee5dbf6463f45b9334b818f70fd2f4cee9206990e981ade164044bc5e9de79819eeb7081a434d8093d7cc1c3e5766993d819ef111013c8a29e97ae920225497a2e064adee69821d325110e4a985760c228d3495d051148bf68a73)))))))
(br 77
(br 152
(br 76
(br 134
(k 7 11 0x1fa83a54a68c997c047ea021e4359cc35a2e1e4bc7cc3c80afd8e2861e65f0110e4a8751957e97bf5075dc8c445164448f202bf638bf1e425a755fbf5075dc2c5b8b70be4e57e214b51cd3f1185bdc3c9ee27e7baaf115f8950ca3aafc790bf13ef75ac444a88b5f8b73cb24922460d6bf43d262ecde2b50143d6e7912a2b4f24ad7e7bad493b269b03)
(br 126
(k 7 11 0x12a7320687a3e85a2c879298fb4c94aec53529818c72ee1631d2987a4c7b941809e622cc73de1624ae90e67981adc2ecd33e5039b84893e879cc8b0aa288872fccabb21ed39491f16f0f2a62570fa0c058f231ee4a85f92ac7b581d57e7baa463953a0a560311)
(k 6 9 0x2072521e83be440c7ba567a1165dbcc799a2f796c441570f2ede62b485992bd81c5448469d4ce620643e4679638f9568735e8bd8a8d33dc95a6e47ea673222ab2162fd1f918951d52b88b1e5b01)))
(br 94
(k 7 11 0xf31a64ac1c48d0b4b8953a61e2b4e95d9073f5a7411fa868fd3a4de2fd223a4bf2467e9d2872dc5b95a6f308b722a17e1a3cde28097e8504ac660685a1ee934a2c3485fa14a2206bf48840d7eb73a496c340d685819a6ab30c94879f2798214915bafc92ba606d1)
(br 100
(k 6 10 0x4a9e642c4ac1de32d04f52b0778a22808f94044860ef1929f47890e206f91a687c047cbc4f2ad079568792fc2fe06891a6950f2ad928d323c979033cab56b0d)
(br 124
(k 6 10 0x3c5e6f740cd3929f43de228396f0d09f3e8673cc8a20687a4d23444eafd0339a50e1253450a5a9a5ee52cf721b270d30f40c87aacf2ad)
(k 7 11 0x41c92c0c92868a4cb7979252dd7f0d125498495d240c8b5fa456efd13f4342fe1695cb60212b4122dfa1165dba5e625456ba4a78d12dcfd9f916bf818569e73540c85c3456a1ad17b8929a645c045d916f30c71a2ad7486722cb54a8339170d5fc0c9a9a240cd13990342cd10f6b58694531c4588568c356e20619e1eb555bdcd311)))))
(br 146
(br 72
(k 7 12 0xe93dc9d434f31035f885addee29a6d7484ae5ae93a87891e4eba416d3ef779c442dc8f869e24a839c0d7ec91fa1e65e445ee20288a04c75f9d217e7bd361a990674a901464968a30d7b885bdc8c86785c0d7ebd13e27c93338f11ccd331cf60a30d2047d344289a2bd478f729639c2c3dcb6f321650dee17c3ea3c3a902bfadc0d6e02897f2d3dcfa7ea0426b4440af44997e6890b2ed4d26c353305)
(br 62
(k 6 8 0x1053e47c984a09f225c9d82a047c8b713a8182c84415a616af37b9053cd3b1113a638c72761e25c3c9cc79a0a9d3787b9cd3e21c595f21ce0a7920a40c2dbcdf25ebdd1f010f388a0a3cd92f1)
(br 52
(k 7 11 0x17c9f2fcab15a2fc81d4479156445e6f7428b723d3a5b17a40511558792fcf7869e21ef112230d1e6f15a840cdf013c437c453a671321f75108f27e1a5ebdd0a0debd17ab74e9cc40aec429d2569323dc792751ed3)
(br 42
(k 6 10 0x10110b43cbb40bf44861b4d0a22b30d484434f2d14c86d1ccbb27503050e64357613e5fc34f340dee698891e6814ebe45d8e64ed4d3cde2202990acc0532bb34e1ac9)
(k 7 10 0xd12242744e99c649cd1234c9ba1af7429445e99221abd17ad342886bdd3261029aee5a7b93a8115a2750225440a75f22559212d3dcc2428b442e827c8ad1ee81c3622752426890a434c34d4c8513444a90a610e64b8f37b92d5da057b45)))))
(br 125
(k 7 11 0x3dc95399215d9395152d526030d12f80ab4379155e99246505288bd264930735fb252210e7bd244c8f2829ee5f07b4be528285d9ee9fa0a550245491a8297ab2bd17e3cb2602fd0818aa020cf3782bcc9084a4da818a915a489d1029f1195e84ea04919498e5f4a8bd41602e9)
(br 104
(k 7 12 0xf9455054447ca2282c7c4c8852456f0d22a7c91574d2487a063ce0a20682d6e322174f0793dd395ba5e88d6e1a3ce3e5f0f97b833c142153ef78885fc0c53523055b824d0b33c1482a228cbdde7371ee828f72443dd7a855b83cebb0512f82af43e97a4bcf382cb482a5f0d4c87c97b2f26af756819e1a969a68725a86bdc9693abf0da26f2d3ec162301)
(br 76
(k 7 10 0x4443ce2af9129488f788bf47ea2216c40aede7052228a8bd82891217417eba421c96afc958885d9e551445f24450b82817d6e1ce230b7b95126e97c851114f888f7414a4afd234d81c345697a1e75d1224bce6bd8291122a3ca7e7bd05fa414752f42a8f239a04a087385a234512b4085f1cd8e911534de0a7b87bcace6639f65a4bd111ee828bb1ce1650d514b6476b28aac9f282d761b01)
(k 7 13 0x4145dbccfd0bb799fb1910ba492b4aba44ae5a1d4957e97a10f74af4b74e8871e55b0120a45505798f9204c97e9053dd411e6958884445fb25fa2228f05b47bcc48ade0b37079cb6227ea563244515192fd22305809f445505799052562210e82834a7dee0ce870d34397e27dee8523e6e09599cd27b4ac461a3243c87964ab43e92d4343dceaab30993118084aa03111e280c15d2b5))))))
(br 130
(br 76
(br 134
(k 5 10 0x4e44b829d84d1ada068118e4ea4c7dcbcb0a728193985adc9693a2760711)
(k 7 14 0x2dc4e92618229c2d6f611254e86542d6ee907d6392b2fc85add3b0126ead92b22a96aba7d276c23f4494a679a5e4bc97cb4fa17c9f2fd3b617d85dab7613f496a4a9d748772fd2b029cfe5a5849cd6eba4b55d959f43b97e97a76028118e3ed013e8e97eaa492892d850140816ec32b5baf449925257434bcf32dc9a4ad0b129ae85396bcd2f3e897a042dadd7ad1))
(br 91
(k 5 7 0x206f131c16e568592f0d13b0f663d6e0624a9d13f3711992a72c7959f44365621b2b42d3ed1)
(k 7 12 0x1f69d0ce0652f99c9d7dbf431d25299a27d8533edfa3ed3ae921e2fbcc4eb0414d25345d220669c94f61f4d1798fb344fd3043e87d3dc44e60a2673cc4048cc94a27b4e80b70d3490d28c947d3451e19c8c911808bb929ec609d2465fa4652d27efd11f0d9294c338a614dd21ec4a94d8279bec465fa23c7b8888f929f474982d140a7c95941859a206740bedfa27de6bd)))
(br 94
(k 7 10 0x24b010ef3ee2efd202204737dc54928bb34c1cdfafb43c347d9e643de2808809f7252de1a0e6264fb4b9e43ecf647a55fb4b2027d8fb7e839bf485adc85a3e06bf2022661a40469c34f64044cc35764643d8e70d7dcbc1e73512b4789923cb71ed3b258088bbec8bc04205f7197e92540c2dda21ec9f23e2f2b1fa9296f0b0f697bee1af7)
(br 100
(k 7 10 0xfb25e5f9ef110bf92bc47d83dbbcfb12e79a583d976ef3ee5e3ecbb23cf12327d9cd7e464fb7bbf4439035f8f719c7ba168f8b8bf0f64fa9af77d8fb0fb3bcf34b0875d8737dcbc2f8ca81afc95a167dbdd330d)
(br 76
(br 134
(k 6 9 0xfb3f412e797ed2cbf0977dcbca592d858819ac96aee5e5f839c2def1103bc0d7e2ddee3eca597e56cbb3ee5f2321e9797e931ee85adcf34d)
(k 7 11 0x10f1a30b0ad68840a1c5bbdcbf4be5b0109fa57013be5b111418087d2b5e62b54b18ebf0ad94ba5f71525e7497e216779497dca4ca2fd0f4e9554dc94ba4ef406463a45f9ee4c52974c2d6e1de5f9eea98894f04bd25013cd2c7da032f12b80bdc42d0fa7ba502fd))
(k 7 12 0x3a4fb4996efd0f31d2fb8aa1a3bd193a47492a7794c7d1d23a5de232e94fbedfa3a50109dbec7dc5dd32d2743456f0d9aa042761e77ab29792d2b49d74863a757e3cc40a1a871e234d1e408d3868969d44b977173cd2b4b0815da06bf135998adc643dc362e2067b42c4093af392bdc39875479024e88f2043da762ee94f90b10b92c0c3da16f7081a16799b49d92ba56f11)))))))))))))
(br 118
(br 116
(br 137
(br 135
(br 92
(k 6 10 0x56492d454921a96a3aa90ee3294a13a48ca52d8287792875435251523992e48c1656b7083a56528e90796bbc4b95e1cd511ed9e9b)
(br 103
(k 6 9 0x55a1490a749d8ab488734ec64214b60ee712449da8685398ad21a7b57a6c55850d0aa18687321a854eb4c8ca4296921475054e90555a1aa9)
(br 94
(k 6 9 0x4643792e3ba6c9084e90aa59289dc265aab24a82877b687720a42b44c1186b329256116b79da5e15f25486870d1294b5de2956e05b4293b45a94af1ce3251c4292f4b5094bd6d3753)
(k 7 8 0x1363bca4a525a94a824ed4790aac2ad4a2870d48adc5890e2756e10ad33bc819294b5dea9a4556c10a0a963224426cee9994869c94b124a8ca953a21494c54a1c9426653058691514b214a525152545224ad2552c1556d1))))
(br 123
(br 103
(k 7 9 0x1ed5a15a9b51856cd522611221354da46862bc698ab9aa44f74b136418a58e9174d52273091508a1388a312256d0c4752ba0a3d361954109b9aa562869b86a85a68526a4d52d48886cd55a2ac4294a8f1ee56256a0a42a5214434f6519d63aa9)
(k 7 11 0x870913b90e28a7134d2e3f056a1da224d8226d86672429687321c99136bda292b4d61a13669d2e527b07348adc4894a1d49921ca55a8ab25656c2cd32dd822e42889b466de294b9959d4ad5ea3c29506345221293db4494af55aaf))
(br 129
(br 119
(k 5 8 0x2244d9bc6096a8f20e2968e8311549428cb92accb3560a4424c9d4365e43652ad)
(k 7 11 0x12b24419e569b12b3389599da2a915a95b4c0cec354833cad361eda66f12e7d87dd1c2e6a22dd8269d55221365b9a6511365b9a6672a4a2aa22dda25c8b960a4e562742d345689a70d56cbc5a92b5e94753c49cad82548a524445ad41464bd1cea56af536294830a54593a609d428952912b56e1374726e9da9ea3a44529572b0ab2652252ab5a68f))
(br 105
(k 7 10 0x11524a8e8de274815792b5251e14552d3c52a3caf90852a3c4cabe2b0b0d12be8e2ad173452223ccf958d1152cf11e2a59f2b1a2d796868a5e9aa5347052b465ed70672969e9791e67cae2b050de47949485353988f33d3614a4650b39d1d062dca7aaccf19f170cfa2956ef43522156b56b8cf1322459e8f22e53e6aab0cf97c355b09)
(br 87
(k 7 10 0xb1a451d045932a983b5c2963a42daf21276869f6858c11f64db3ec6244d71293dab69715030af55a2f5ae224811ec2f5ded72b6970903d9f6cf13ad11ae56af6320d7849f6bd7791919f15414fb548529254eb4425c61569aebd0d75eae61733)
(k 7 11 0x9b1830b1fa0e1d56f4f15a6bbbc2f51e17b094852d778ad09aa52b748929569aeef09196848cb60a35c912b612cfa5a8c2dc56af4c34791d0de84b5e5e7781cc5561675232ad5ea3c2756e43839a0cad5e843995075cbbc489124648cc267613a9109d48c15093db3d46156858c32e5521d56f4f1225c8b761a3c212d7475162e5f72f122568d75e86ba3a655cbbd2f33))))))
(br 132
(br 133
(br 155
(k 7 10 0x6bafc2b50f3f17e0cead8b84faf4bf91c0c21e3a5e97ef70652963a2f6328aabc4651d478474ea56b0439ad5174f95ed30bf3b8734f85550f3f17e5793e9fc749fc66864645e94a4aa04a1afe46515b0994cebb)
(k 7 11 0x2049ac5d1d14a28d6b2105dd1429576b98e8a316a7b8bd879cca293f5caee46274ab28a6510a1d58220576a12de55a8ab590d0c1d5354edde2bd2a2bcef5e82b666bd4784cd6250502bd4e81ccd799af4d355c6477949a78266428bbdc2f68e9dc0ca7858b04bf2f68eaaccd1e2c46115ac12fc214ad2469ed31a6d75584aaec91176750da3aa7c6bc5d7331))
(br 129
(k 7 12 0x952e48bc14609765fa842fd3eb509f8b8bb90d0c2ee4230c912b4639724861abb9784897c2f572a4cbc9f2fc6397286cd6469b047a1b071425295b378aa42b728e9d93b53c9f9089ba7e2e26e9f91888a4425532ad10286aee5ed30ea5d93514a5a93255d1d3312224d5a265772f8a8ab14a559367527c52aee42ef)
(br 145
(br 93
(k 7 11 0x12126229e9f350ea50d334916f4fe8627c4c94e3bc3c5ec66a681039cd6de5bc6b86543cfe868388ca94992544aa044993f528aad4d326533cdc50d367e827cee4d9d66ab91194a8952644d6869156b1c1d542328875a93f4bc2d4ee719a90717248a5f350952e6de2d48587d0d361d450ea2b106158ab440af44f8879fa563215acf12a42ac5a70d)
(k 7 13 0x3dca30e6c70bf7b8bf51d2c55465609721ae651dc45b3cbf5085ca7d6a4ec5cd2cc73513a22acf5192e4fcbd15a4eafc5293acf4589d08758ab58f1918e2776f399454d50a21e8b4b8a99cc83a7487a6243e0eb9a5bf4a49024bc9f9ba1a2658e26ea52b59ed314356c4ba1e95525020cfa592f494e8bd19ea30ad67b4ca49a667c3e1a22a67ab58e31c51d2c679cc87a5d729b))
(k 7 12 0x8cabc4de3210b1926f1d7b81eddeb915a4652ac7232a48811ccb977c1d773323a6787326c912b51d978b521b2f0b555cb4264912acea4a90a5dccc538de33921243534785ac85560e630a558e4861b3b8784098f330539cc77a1e85a1aac16aef2ba6643d4e0e6a5122ad67cec21b354b5374f90d569378e8ab6bd2e2ed3))))
(br 107
(br 133
(br 105
(k 6 8 0x9d5bd3c21488a62b58a88ba74b590a7c4191252932409473dabc2767b24ab74e9250ce3b8915bcad570f)
(br 87
(k 6 8 0x90a641ed02a513348532bf08aa054a2671d48440933254eb449884e94b338c861344819284099c27507432967b90af441d06408f6b9)
(k 7 10 0x1de2757209d83818556670ce3293ab79bafd17330b14861a2a4bd264379dea5255021ccb917e5cbf521a8826502bf266ef45aec459254849cb444292e24a9168d443464a16f5395a2d5646458c9452943b6c848c9438e87b10a2a6ab9c99e4ad14e84bc9482a3a1dd2b92a75730f)))
(k 7 10 0x12311569c148bbf41ac7b919292e4488815db4c5e9024894a24c952449ca05732b7e89d50c529761c48124572fd049a4572b710a868ab2ee860ab3396f5b2ee56d382c3c2228ca528b07ed265244572bb998bb4cc435362a30d54c3e461167323a9d11d12e5d99f4538a044ba1e4357622c86aed9e9512620a4abf52e24ccf5dae65707))
(br 142
(br 133
(k 7 12 0x2ac2ad82a1087a2cd368aa4458a97ba6c51535698d36896960a4426d167b9766989f26e8724a43aad82850ef48899578af1a660d151e8689b1a288a4556ad2b26090f0cb39688d14d89924ad157a74489454dd3227e91559493bca49de812324fcee3bd3f88cdd7620c45e1f2527e2748b879a6ab0879f9a657cdda2a50c1256f73a94ab9)
(k 7 12 0x10f14234d3631e1f230c708caad225088760b4e2e0ef9984daac4cb1e86d38785dcdc9d2e42aaa9a0a6260b1e46fd14f4dc5493742a1c9ba9429622c3998a93f50f9189b294b91a633c33d43254d9730d95bdc0bb2a4eb493bcfd17286c3e461729714a4d8a55caee5707))
(br 97
(br 129
(br 72
(k 5 8 0x5cbf49b2221d61aa91292acb97e92b21a5ccfd6e4f1112572521a55a88514589b339828f)
(k 7 10 0x5ba5c9b116a507ea14a282a4c5aafc445722168aa90fd21a92a6c90a1aa942842d145bcdd4a1fa494a14d90d20b4554a145590a2e4ab54a9656671254d8b76089b5a97219cfd2dd4a049d166f2154823e530d142142674d8d154c544c6929bc868e12e458a12e4ce9b142b70855094afd21a52868903154849bab70da290d5caa65675))
(k 7 11 0x95a5c4a99ec718f1925e20aa93f5199f91957854c444d9050eb2d54c5419ea94ac658efb232959160a98aa324fd222931526f199c91195a2e660819dbf420d3752840a452b1957c1c91894cbdf648cfb0b72a67e9188a1af7))
(br 92
(br 135
(k 7 12 0xfd2829b92c0c15f412b2276830345c4088f99a834992c2c252ef3f69650cbd4d90750cfd5d850606306932585c8c2ad2249911287053dd364350554824e5275049a74e21ec734889d244732a4eb055b90517725858292814acb5251052852b297ecac16295968b73bc7e9de952d6522469b4ac952d61a4a52d09ca74911cdfa2456e54a165dcae0b3b)
(br 129
(k 7 12 0xbd1d52903bc9fa89d61a94c8c5ba164dc9426cea2d4339d5771108bcd4ea2ed4a0cafd20eef0aec44ce9b4acc491a5283a561255ba4454936879782861b29778414b595c34306572545d1f3b09f20b398b81d60a5ace428943510bd14275a8c8e1a1d4438673aaee2226a7e93685ce42c58e42d832b04fc2c9b3aaee4b4f)
(k 7 11 0x5da5eef88820a9aa465b630ca839054d69f398bbec19e3acb5520937eb1e2e21abb8389ca4a96bf4489525baa25096b0d7bcac25a1d68aa913654bde220bb4d95225ddf2d83a1a4ec5dc1dfb231465797625660a5c92abc9f98257aee664450d2564e4911414bcae9f254c5ef0b)))
(br 87
(br 133
(k 7 11 0x125484204699c80be559ca06329284ac3c4aa0cbb90af445c8392b53176ef4de32102bb3464a4e50f2ee42a50995a833aed4a53d4917743908a5026d02bb32af64b4511545d5a5e84891267528912ed3217a951769917668a94e64549ba8ef715a4c8a3a72d152844ce4ad5eccd1f31)
(k 7 9 0x12910245529a492977c1c4149cbf6764550533ca587b4c27317779fa22a32ab46798e5ea54a58c8549df111359b8a93be6715a2852c548b8a98c8a58aa444a44cb1e2aad24a568fd10319232d152ce676fb))
(br 82
(br 152
(k 7 12 0x16e77a4467bdc42da267a2c43b4c1de064660e22cd34fc4c99e16bb19e81888a0eef42d7633dee40d0b698689a7030cf8ac1c5b9de1df0369c4469890aecf734e9e77c2e8a73017aa9c65f685a2e662172108b5b88b85b4606272489a3194ad030399d49921d174190392c2dee40c43a9e8188710f4f7b94922ad1b7c2da68f067a7f193bdf611568cfe16465ee21648b46061cc8522217e168ba45a6ab)
(br 105
(k 6 9 0x16e47cac8aa7e4ae1f190de47c94a7841adc6723e572126e272d19286f19d370efa2a6e4b21e5dcf64303117928a18a8592545085dd35226d20632fd068c9447cae168b8b08835b93d47cae1f05)
(k 7 11 0x1054650b28d0323255c3c87a4a49495a4692ce5fa0e69cccd0f8ca0423d3f8589285133a6cb7818a9c2e1f21115465f683895cfe16232fb11f0b5182ac8f54c541551e275362168b5bc94a39432a657218189ecaca4c5485c8423c5f85c661ed109ccce328393948dfa3f61ecf2163be0e4ac33c55034866e4643799e879de8b4fc81a0e48dfa29e5f859217799d02bb)))
(k 6 10 0x18f23222f7063a56322ecc78abec48d4652458e2b295dc1c16abf7bc2c4c8995e8455a2ad2d492af51e1a232ab4bd1ee69ad6525446897e673dc5ab4d562b58f03)))))))))
(br 131
(br 117
(br 91
(br 134
(k 6 10 0x2f42457aa322a22e56b10509233b9490f1163c53a1dc934890b3f9282c2774890a459273f95c1494845ab66e2b4428fa992244ea864abf)
(br 92
(k 6 9 0x9d252889f4519d447946a517a25c21f492f65e9d2e8bd51c949690f4e8999cc4f25c4e9270f95851a243e8ea1d4bd3ba467f05)
(br 164
(k 6 9 0x27d3a7502fe4a9d3883aafd5a8b09d3885f9d55a8f152608ad20aa93066e29505143254e8a578a2425e5a84830a94a92b45fac51628b1d4a525608a13048cac53a7d)
(k 7 11 0x414a520ac116223c53995833125239887ca51d4ea849b93aad04ba74c136c946094a4544ec7444cea9eca542116bf568c90eac11822b5161836d42afe621b64b031e20f127632a9b685897e82c666e3c48ea8442cc44e90542c654e13b05252295e22fd3a6d92cfc194f198898bc55a1414c516264a36099438a764abd))))
(br 133
(br 134
(k 7 9 0x5dac4bf27e2f4b9a28b12f44296b3f9cc7c5784296a879f94b688a8a729ba657f1d12a8a93f12a43abe96455621154ccdc8aa0c22e2a955fcc4438d12f5460bd43abe9615ebd828a1274568ad9c8a3abe2a991a298af57f25)
(br 104
(k 6 9 0x6b871aaa7e2fc5290ab19cc6444d4b2fe6f1d1624c8b913ef11628f058ce51e4c9554b2d0855f89f9684091ea32fe732511e2c4bf9b9e22465a1628f0554cafd16146812624c8a5cc55af123d5f15)
(br 159
(k 5 7 0x9598cb498c444093b1d19213b05262b6a557f1907727c6f51982b9)
(br 164
(k 7 13 0x16315177190a540c945153911e17b25475031515af15fa2c8e8bd2fd4592a742fc52973398ca3a2e44eafe4b5108107d21de23251f318a9338c82657f375163a5149d23cb992abc478af23c4c8e2254c2bf9b8bd24abba285e97664a55e227c4fa8c8f5ccb42868a1b47510e6513e5e90e7113e19532439564ac1)
(k 6 10 0x98c5498a724f9414c57f2508ab24c12f42be2a95988c98c8af09f23d2ac91465150ec1272bd929251766bcb4588c117aaf82ce57317)))))
(br 140
(br 104
(k 6 9 0xbf24d527517e51a741418aabe264fab444d264f89f35d0f4ea14216264fd3b4bc8547d46a513a22ca312e45ab62a4e49ca8cad5282769b3f2831543c9bce50ab1)
(br 100
(k 6 9 0x2148ba544a93d9f8852562f37122494fa4fd0a19c519542465b17152245462050b3f4aca42464a569251c4a4a4aa311ebf22b133a89ec253f428671521266742cfc4089147c252b53)
(k 7 10 0xb141452a8c828af4a90f14642cfcaf52843cfd0f5884a90aa12e53ebb27e4288556878cfc2165282ccd3a2048f274ad13e5690d5da544a9371ae5da733b86a1562bf1622c54a2c53a1630f4a89d21e958682fd52751625fa0a9d0a925e1e953889d14e812a44a61e9513f8e84acf61e9cc350ac3)))
(br 84
(br 134
(k 6 8 0x30c4aac42730f61c145452a0c29941afc3a90a4f56a345461a2995fc742557e1ae95345621624a9c5871f05fa154221ca32fd6a2e438875378a142cfc5dc3e0b29)
(k 7 10 0xf12e51345c5689320ac35c8a55548fd15a3110f15688f1331e31f5fa2cafa485288ba0a3c998bf95bc5a315085524a89cc9d5095a14a8f275a31d1261c5861559209545a7e4e90ac3508c35c9151327509143f0a14448a1ef1b6a15a329))
(br 77
(k 7 12 0x2925ca1e49450ca4f10715a9430d2e53e21a9957aec2556a524949e29529240931495e2a11471d4bb9ba4a4ac353219c86aec9d58afc49495a89252565a254f124e0624a4a5427511e78ab444ad4968454e267176519565295a4b2442515137a49e32d21e4550fa4ca52a4a44abc6623c55a1c57221f2b2731f0989c56a43e0b29868912a68b145a9abca0a764abd)
(k 7 11 0x20a7721a8704e975053b886ad442a845e9a286a450e214b5538fc5e84aa6441ac54e1054b57a993b93711fa48a19fca44467ef11768e84acfd098fc350e4f0a4a8442976954383c52a68a64bd51afc68885255055884e96a956189564a3c96a1a12b2d2d6224363a12b2d3244350aa10bd86847cc57e2867ab5949114a494c360a9f))))))
(br 93
(br 92
(k 7 11 0x28c872c45187ea5c65438a32849f58c94859522bc4fd252b7ec142bd2626ca943946244a928cc1829d44092610919d3e712a50eb513e184a943840bf49b2c420c97995fa8733854cfcef27d46a513e528f14392b5886513f2b40819d022d50939a7d462c695a772d25a87216414b52a8b553e5a9f15220a597e9034edde671fa77c24f695)
(br 134
(k 7 11 0x125254cf2fc4f8955f9df030cf4bd193bec71504dcf6a24bc5a8752d48554a1c519255b50e5fa6e071d21e1e29554854c3e4685b5c4895220b0b508255e3231318ac2d3212250c5491bc55aaf12f43842afd361372f0bf9dc749d9372977843c3ca5a7c4c8b1568bf2c66e2c4e21952a9b10a17f634ac664709)
(br 120
(k 7 10 0x2d491a569512b4ab3c2652abf232879254659e2328712a9f07d5189b3f52acf98a945167a2b4991fb314a949464a12b498a5616af1325888b10e2a52a58cfe1e0faa31fa95678a920c5696b494944555245dfa955f925232928b5296920cf494ab3caf918ad1c42b57f250931ed7e22c7b67a5656d7)
(br 148
(br 132
(k 6 8 0xbd0714d9fa77a844182feaaf9389dead27e1cc88a1d7e2853e17e4fc0d3648dfa22b311475540dde95)
(k 7 12 0x15728b6312bb1c542d57e7793f030bf4d885276a3152568c92a4ad2d48538a1c56a1e4f9de0cea15fa6e071d0bd2a498a64c13e8ef1fb254550524a5fa0a75508a4bf4ef26d5a246fd4cc285333b4aabc928b5284548a17ea56c21c450afc54832b3dfa952c92d2bcbf43e462b4a121e19ea12d57e7117e8789b67a5656d7))
(br 155
(k 7 10 0x3bc7ea5acf23240dfa779153bc5fc0d373125e4384c9429b5fc744f97e4d9fa27a9f33c4288b9cd2abf8c89f09f2d50239afddf09132082a2b493ea654228450a652a2f4a50c6991321de4f56a4c569fa8ca1cca5842da129528477b042649f3e905425423f5094a99d02af)
(k 7 10 0x3bd4907d1956252c9492882a7cb10ce57a95fa4acef5262a2932384a841e8bf85936304b1778e235ca5182af328525ae57c5451a7a2164da64fda4c743be6691c245888b4d8cf2fdae1acbf57c954281))))))
(br 129
(br 77
(k 7 11 0x339ac8e8713a8ce6f0de43858c3452bc49d2e4cf0f13a5a9724390d0674ec95628f037a8c4ba54b1a3898a2a254b186d1cae1bcef27cd6bd06f4a90e1e2ad15a2050b2516f24e4a95a89314552510e51873898bdc4d2b293c4439465892b0d339234542da6f4a93e77ca4388754a9df0d84b2448d1d2b91d17aa32d495a3a495928506792a3a9d35926bf)
(br 119
(k 7 13 0x4be125cd3c8e90d849728728a5c91147488c953b13043cbe128e8c189a2c89886cc4568ad8aa1b2f848679ed734b28a25caf99c8b14256b04304ba7d05d6089d67a44679824942aa55927394842a1ac9145488489425499c50a2d0ecf8e89e8a1256aa568ad3242b57f5586ca4438a15fc761249492b3d4a48c4892b290f643c75733b)
(br 126
(k 7 11 0x33c6489d67a8c1922b59f3b94a1c23cf198856d14f167a94588bf22a116bf8ed244a65ea75089d3044ede264ac45e9620ce3aafd3a7109d2bf29978751168543842a1d3b5888b5fa864a4ac8795948a742861e28523294ab0c5193a33cca1633f30458a74bd928a352850ca52ab9)
(br 91
(k 7 12 0x518bd4a612529724b12f2fed63d9cc475164947512e49916b1116bf95b0c24d2224d824a53a2524e93c8f13b0f3d9292f449d7cbf0ad2bf25a288594944378bd57d1e4a61e4cd7e65252f145c4c0b627a9d864957223c8b08b47974a8a528a84e9ec8b9793c1cc3d9163993c5d94c3e261064792c494a278a2d622aa91474c921a5ccfc3e9bd464cd7f3b)
(br 84
(k 7 12 0x3449599e6893b5062a0f6c90ad0cea13db3c508cfa2b4653130ce27545688d18a8bf22622d7ed11924290f33c6f3da5652091a8c8c4a90a214bf256772917e4acae1ac316a2d419d9f45888c333e1ab90ad4343a94ad116ab92d833b0c688cf1a250ca4b93385c99f415553b131a2172cf33a1c67a8cf61c5130873a94ad12fc145a25087586b3d171d)
(k 6 9 0x4797e67cc45f95567ca4429822853a34450b3cc94894b244c121a8521ab543c744f93b5f90d64c2417a910cf329429da296ab9))))))
(br 135
(br 149
(br 137
(k 6 8 0x9310a5c93acf07d4e97209ea724a9d1331f5a329458b939adc25ab93c60a8a8b91a25ca9c5ca4c1eccea885b4eb3e52a9)
(br 107
(k 6 10 0xa940ca45a95a52bc413acf8284e9925a9ad05b69c422c9d5b8409a26b416db25116398732f5fa54929434ce1c4c92f52e06f54a2d9e9515212e49c15fa24d6eb9)
(k 7 10 0xf1344cf12a26ca90e6b70bd294b6a782ae45094a0733894e6b978359cc8b4a88b1e20e3395461a6b5894912e548e72916e6b12d39a9c4dae60a22282a74670933392e9b01ee0ab9338e633d16a924a274d62e445c3562274509254eca445c34274e6b982adeb2c3)))
(br 137
(k 7 12 0x5e96e54cbc53cf417a5b953499785e9874994ccc8e845d24579824ebbe4b4b25a0d639916d10359f52e22a7d45d256e2b494ac3490cf94be4b09925c8a7689295859e5b09d3c5a28b54812e6487167a54a5ba9293c55b498c84a90a5ec645e8a14293d0b6bd4aca4b977cec23c5ea74b914915a50d74824aca68e193293592549842a04b927412b294c95aaf24a3892525532429cd9e9b)
(br 145
(k 6 10 0x9ec350927a25c8b438bdb5c5ca1b094a833b0cb921b0958a6c929ae2a30d2e63a287492e50d84d2c255722a4ef868fd3bc4aae4f12c2428f14aa86325de14ec333ea30d9e833ae42a52a42c35633b)
(br 157
(br 92
(k 5 6 0x2d41cca93da540dea93f66612e5b16e7e9ce3f05)
(k 7 10 0xf122a8ea522967a3c4ac87ec14fb29a4a84588b19f89d1d4a54f43e88f52ac6931905490aa7152429c65e4b51558854ca60ad116a4e905548b75087d58858adc82aa5062dca927a5b952855385acf45399f2f10ab123f0538c3496854d26324251509729d0a47c66a60f7610732a4f6fd2142d52e524e6719484ba6c8fa52a90714ba2a5493d42c661a95))
(k 5 8 0x2322f64a9ea0a4adb42536d6892a2528aaa692414d13f64b5923309)))))
(br 87
(br 133
(br 165
(k 7 12 0x3997a1825caaa6b99255a4898af419672c1325df250fa328bd45c4ed264a4a889a4a9d688bd1a25e9ec4fb05732d1a232443b455a6083eb044cb44e606323ac19bb44273539da8b25408d1044b25460c23b568730ca39b25333186c54226d19689f3246497a7b192990878aab662f1)
(k 7 12 0x2771528a8ecb49b8d15265a1a2872564b590688c98ccdc326a6a4c962a1a31d35c494f13eb265b131459690d3c432464bc62b59988652e4a31028693abf8ecfca494598a3228a17f3935cc92ad264a11f3151488c4cb22b46ba049d24ac126ec9378bd344c91935911525a329857a49593130615e88aaf68e0ea992f49d9c8996b92564afec20975ed1c51a0b3935d7333))
(br 125
(k 6 9 0x33d150b9888b93465a20ad18aaa49da2a1926891d31272b999c6425e668a93b20a326764e64a204c18acce9213a409731925240c567e4e467d8e2efd)
(br 137
(k 7 11 0xe733425153c42b5a23c4ad5ea2c849e28a8d12e4ad2936199cec56929466c22b6962b51614b194a5051125c9a32d25296bc468c54f6a90c99d84eeaa22c5e9ee8e64d86668a8ad324a391556993338487b172912b4c9a5bbc22a754c84ca4432a2a78ab57a52c48a8c9913a8aab59e2d492cb4206931515a92bc5929b)
(k 7 13 0x3f4a9119494a17e88ad25527b22a0c94e69333149436728a9e2244a1274c62948329d527b8c8910f992878aa6927d20a4967aa1255fb3b0f12e5fa7789ed15524242b68aa919e29ccfbdbf4ef458f12a4fd17e4aa32778cf7ed8c4e8a13464a4a9727e949254b95493d2fc5f965df339d86497a67a8c35926bf19e4c9fa24e12954d8cf494b90cf78a545c92aa905ed164a514b996bbe9723))))
(br 81
(br 133
(k 7 11 0x23c41a4ad10f1688bf3bd37311a218349a2a1b1d052e82c192a62788c91934b9682b57a64a3caa95abf18223c9d5ebbe671312524b0527ebd1625ea4475998911d65a4b52521d31119999e34f4f8a4a772d11e4192568a743a8754fb049dcfe7225a2d53f4b4fe3ab9)
(br 125
(k 5 8 0xbd21ac91fa8c9a2a50bd2a6663a8bd488a59c84169f333f53eb9)
(k 7 12 0x8cc245f9192a59e2e48f97e4a4f167c642e63e67bf6673b064c257e43484d259e9b12d6b8bf84864afc3c692cf4d819ef196b5d1d2e55229c98a129514a8ec94b97e83aae5df4b0ef2fd3617a26d928f1097cafe7625e5f878c5433e9268ca52d5481726f94ac22fde3492ceabc5e333b998c912db78d799afc2a5a24cd094b50225a9b4eb3c17331494de0b733d3b252e52256bbe9713)))
(br 75
(br 153
(br 92
(k 6 10 0xd743bf4ef1292e962b716e58a723f50b6ba5610e58bf489a56b75ec947e868cb56e4ad3a42c4accefd1063eadd7b050d7549deb52562452b30d1e95)
(k 7 12 0x3242a44b4c164c2cb73ea3c648a92dcfa48cbc21522568915e8488fb2964bbc4a97a255fa5b8ad2f425652c977c243892b345527ea16d708925e8f9c4549f4ba3f4a913a714a8952c49d09ea91629c92f255aefd1053a962b7458fd14592ac494a544156e7ec7e56c3))
(k 7 11 0x415727112aa923efd11f82962b71525b8fd8fa2c17afd6b8b73f5863f45887d82add732b2324ac4ece5fa10e5892a19cc182bf572fb0c15cc2c6ba120a11f4e6c13468a15a4ac24d74e885b5d098684ec14b512b2465a0fabd92a0ab724a828ef5ab05734b))
(br 153
(br 107
(k 6 9 0x13d2551f04e9c5861956f2f0716196e071a4b0e5e6f0509c50e284fd4ab3c1c5422f4cf4e8cf22a8c9112ab1938b0d5224c4e9524a542c37e899232264bd92a761608578aa478a6492a756ebf)
(br 97
(k 7 13 0x3451e54d7e67a7441a26a525413a755f91c429e2276727108114b492aa9cc94fa15567878a726f2fccf92a74e21e32510f1f4bcbf508914ad2afd25e0ba5acfd1f27882a24a10ea95379295144ad0a5a99c42a0c1c632689d57e0cf4912b339223a9c43a9229567aa494a0a1f4345624fe0aa5418b123268c152244c92a7468aa4eab7)
(k 6 10 0x23cd13bc7e9decf0b78fa5e479de2dda267cec8cc2413d22569521a24f5b8b7216bd4782dcfa830678596f2b1e24a5172165496f493eab57e2b45896e43b05df13)))
(k 6 10 0xa53ec4888594e5b9e2d152cec10286c76168717ed70e27e9194351f548f1294388f192a756e1c4953f44eade56c3)))))))))
(br 134
(br 91
(br 117
(br 135
(k 7 11 0x13b4a45394f38c8420af738885244829f442a854e5ccac7ba0a568388fa44c84915e834d4e1a4e2852fe7d58895c1573391627b882a9c53972f795a3a1125b4a7428fb0590d0c908388fa9d2647897a91284489e2b9828892649097a569c41f6d29128450ae5ef25)
(k 7 11 0x829429f17a5cd3c548b9489164650b3f24abf15f95a6e2c49ca4a22c2fa4e57059f93f4ad375fc0c4f83de4a90af4163398ca422b4912864ad3a7937287214767e1428528e9f88b9ca87491398ca3b3715a4c93a21543255fc2c1d4ad2446fa78911e288ab51e2743c512548f14c83ec948550c74888f7509d43e912d713a4291e45ab57f13))
(br 137
(br 135
(k 6 9 0x10934d0b3d0ea42c7521085b4cd48a8a4ac4a11a645b46ba28445b46d32f1e21629b2e69290943b494351ea2126910734884b2e52ef709e524e6136c32e52e9d0912c4d19aa2e9725)
(k 7 12 0x649af2145464c248e9ae6486ba1435c9192a75e28aa12193154252f4b09d22ebe03ed7d5745a4d7e50c56a3a4ec8b64d5ca8993477785ca4c215429b27426d930922a2b6d25156964a2e5f0309121278ab6ae246be12325a791512f4b8f8285313ec5422d5b0997b4c10abf9884897f4b949358f828ea59d6ab2928b31888730ea569234b0973c69e8f28a2b51da5c7c4ace6819e2132509d4ada5afe4af7))
(br 129
(k 7 12 0x4ec9da8c95bdc5f8bfa892f2fdee1dea313213b2521542bf8ea6c9da6e1d48547464c86862843e93b26ceac997c242a8b1146bd2769d9284dce4892769d129495399d9f60a136a309b9792f28656f725634677053aae49f84164a94a3b3fad87524445b266e12f8297ea92c43a90aa10eb510854982fc152f3f1621c5928b222aa8754a4b95093f5149cae51182a7656c3)
(k 7 12 0x1624bcb1a9853a167a415730f21e7b94b2770f0852c6771f84851bc45489cbc50a1e305449234b1230f6bb4c4e98e35e7e698428fab109329e7e4593b0510a2db2f3893d2c54e264b1244388ee9d82b5c2764a2c672b98781a6912864b1d0d12c4a192951464a14c4ea5153982ae5ef2b08ba58bf7b877c8426d5626d32f78e809f39d0c9cd3e4a4e41d4b1a79ce56f75c84ec85af0b))))
(br 136
(br 117
(k 7 11 0xbb0b541652a914f152af6883ad1ca95f9a7131398c9a71716a0654292b3f909451a6b54fe6215e5d89d5fd0e4b0b16a5891650d3a1e282aa5199f9a64fc5fac434d3a9f568672873f34433952bf4c8bf232c334d1f2b09fc2c3aa4a52d2a9b16a3a93f4aaa57e13a549d44c9454e994a2a15a22751914341922a96189d2acb114655ad5a71f)
(br 129
(k 7 13 0xf7144651a6b512f3bd8e13f216164fd2f77ab4aa90aa90e222dde1c5a6b5438bf0992fa145f93aad9de7512f3dd5a4ec94699deb54dc74498f75492b4d882aa4428ea2566782a6da21ecab16a4ebbc97a56a9678b133da71321633d3a2760a2a4ef26d2a25e8987bb1d1e51d5419d37053a8bb1ee755aae42444153a67a7a5e2442452b4299d52c3)
(br 123
(k 7 10 0x47430e5e30d5233caf27c6723c2b59f2f4dbec9297215aaf2e4b598856932c72964dafe3b0b09b2a57e4c59e42ca91722768b5541922214b92a419c8f9ba62b58e8a93442a2854d952cf13767b4d5b13)
(k 7 12 0x1a61369d8e95e6b99412b54b0df70523a6b986246ef2970b578d75d826ce31d25713146d769ad45c9864fdae4fd4b244b927ed708b2d67a52ea31d17622c5cad55222caf4dd164652c4dabe2628c52e3aaf2ecc78584393a56c74d744da6f1))))
(br 86
(br 151
(br 132
(k 6 11 0x4c4a12fd0f40c87c4c5e97615ec931c6498f0316a17ccabb4d8a331c2d50ebb38d0c5254663895578712c5771909108b6499ea12c606ef12223c9b2859e285922448522d62d3)
(k 7 13 0x28669c0c6999ef71ee0a4a634338a1c9893192a6c50bbe071d1a626cd30facf033e2a7d50969689232913669cc6064d4459a216d9ea917a6788b275a29b19ed387c4c244b15d83eac5a62a489cd61ed70143154d95313879eeaf))
(br 161
(br 117
(k 7 12 0x24a2652532c2c92a622168555963132269292a3c4b132c7c4c9632b10e58aec20d25478913b9562156242d1f4952b4f87d09e7123e652bca92ae26af732a144751f3c5192a90a32a450ed10757b96247d56d31463c55e0c2af0c238a8c9126285928919588720c952149ca4442922a2bc63ebd)
(br 87
(k 6 8 0x14b2ed0f04acf44ad2de20754ad2e132311d5f9464a91da59250aa4883da64c3317bc2c4c4c2185364a5522a61e14248d2c64986121ac7b42c3e90e4c5253dd2c329253ea6de313)
(br 132
(k 6 8 0x5896c5f89ba5a8cc71ee246bd32547130ab1369f2c50a2ac3bac522d30649c469a8491948bf8ec0c21e2fc8d625f93f2fd0343d0ebb)
(k 7 10 0x29e5f9ec0c4793e67bdc28d3628cbb0bba8c3c5d4ce28c911de85a8877cf67f0343c745e90e122bd2ac55a3da623c549a26799cd3878245a6549ec17a913b90f4b24a10abf98c2c43da210a789dc8f5e850a159e9b7b833ea31d17e67cc428c85438552a49d214fa48ca60713))))
(br 146
(br 105
(k 6 9 0x3ac55a45313c42855e6b891a76c9788bd75a8c4592240d0f5e8a14c49dbc59267c4c47536122bd136cf8988fa5c20da250a7cab75bdc244989f6262150f3c5aeb1)
(k 7 13 0x206870cf8189187c4cd73ac8798c339162a257d2cc93c52a47d46588af192f13aca791f0343e262f498bed034aca3828d45455e8a8a159f137ba6c44cd745891344c92855e13f512bcbb272d10c250afdd653c5197f1d2962a3375fbae0644ca8922eb23a57b1c4e5d652e62d115e184a175afdef0b1236ba1e81828ea5a2d930f13b67c0e26ef))
(br 117
(k 7 13 0x1c4992467e870859fac44fd1f439ee2156228a7526432a1c42ac66e27e9b97f8fa1c42916b108732a32f728ce20919fa6e8728c4653595bdc1467d8cac506d123e3de6a06722d6251c7e16bd11585a3e29f0b47d2b4188ac2ca99bafc7b95628c2463ef75e89112e4fa1562d3)
(k 6 11 0x10b1ef2b1ee9d85d91651a1c43bde16071a7868aa50bada1c8785f1c69e9b3be071d1f64645a830afca38acc47b8c251c7616af0b19d94b8ba1e958af34e16d7)))))
(br 81
(br 151
(k 7 12 0x2442547184b2464c74d71196b84dc74d79089b192679c4bf1925dd0c8e9ae0ea95648a11d577190950b5439c592254b16bb4e132315e69869b5c69b2613131925d8b9325eefb29e324cf89884a4467c74c912243aee861c4a72e445c4d520bda3909679d49147484aedde0eb474e47bc7450cef84aec44d160ea9584b253703)
(br 146
(br 133
(k 6 10 0x75b44b918e1155788545536a15f9a299172b10f745475a6321a3851dd751aa832abcb915e10241abe9e34e3e2057eeb9caf422d36194a111250c855ec9)
(k 7 13 0x17aeb20613b035c9ae898d12aabd7588ea770311e3dd9f1317a4793eeba19c4af97ea78bf064abe96546074f9188a8651457a679234717e67c744852a4595ec9898918bd4ed2cf70915ebae3e9b24633c2be8f158988ec4e06ef064abe766b9d626cd73ae3e1aef1918bd32626d3))
(k 7 10 0x8e9af4b19f3b172fb1624d4b15c87ba15a22bd7a0835ed3da6eb14b4d87b6ba762642450ad12e458b4c4d4e224438972754d8811f4911233b69af5d71f05aa1e3a75867d0c2d63aa90672769e5fa6e770307ba3ce277899324b58e898b249091598af44c512b517a8316a5ebbd5e11568a64a787d20da2b10d338ad41c4838b8811c48353e421d49120c34d3e718faf5d6274b51d468a328faf5730b)))
(br 76
(br 151
(k 7 12 0x1093dcc721248c0c194b584aec3ec9520687c4cd7b08b52bcd790887c4c82abcd768aa40ced706f688ce45c4e1e44c8b0d189a62678191331c3a8ca5a92abb19248977038483296a4ad0c8490f3262b131925dbed5e4c42fc0cfb7ba6c4b98e5d864c4c121639ecbb3e9371d0cf3a922116952d5922441f6d29b5dc2606ef)
(br 77
(k 7 11 0x11340c2fd0aeb31c78942bb091879d62fccf43c552a67d99d7663d445f92321687d5d0e21c8fa1f050d742afc95a69628b2268790b48c87c4cd62ec610c3151e28a8c31348cfb5f92aaf06585810abf50c2c48c4e8e31c9f2fccf958d128f1387a3af7)
(k 7 13 0x1131a25dbac1a25fbde262edae0c93297f313445f9a228e750c268b5cbb3287528abb508751943e955932117e68bdd5e2bc1f4918291f2bccabd1214e8af50afc5f91e52c4890b397bb45d70b10f52c7dc855e242656b91543d030af64a262613a45c4c324bb90abd7eef)))
(br 105
(k 4 7 0x67a744ac28c3e26578f741522bd1222452ac9)
(k 7 13 0xfb42c82882ce551619353bc275629b89c3c5e885589720e28525430d0ab11864157a68a444aae6a2136bd07d4d986b14591320a58a16b9089d7d3719f4fa8b0c1446558a6d3b031052557224c90a1ec34ebac3bc9b899f6758d12f4c985abc899d64aceba18d1226cf13ab11472930f24626bd048944ea0a2d13c4b14eae536136b1162c734424626bd28a0eb55a885e8f42f5224e945059cae616f7)))))))
(br 104
(br 146
(br 133
(br 92
(k 6 9 0x3dc25a7ba3d4ac721e7593ec110524d822f51eaf18240c732c51e9d12205547a0c9f5282c66681a728327d3aa3)
(br 99
(k 6 11 0x7523e28d5e4552d2572110e519633947a9421d213dd4a2647ba94ea13265043a2ea5264caa31175293257bdd22272872c457bdd5b311324795a304992b69640d462757f1d)
(br 78
(k 6 11 0x23c1bc6547a8c9ca42af1ee3dd2b52922264ad57c4c1bc52922774c9461ac4fbdc4893ea339890d1d0f428bf43e06eb25a87a729095ad71035f84cc0d471d)
(br 85
(k 6 8 0x11d0509d4ad438675fbac47c8f2fdd621ead6b8eb23ed744c8fa1f0521d4a8b01174b87b5e0a47e2691)
(k 7 12 0x10f28c5fa26608a551abc5197eeb1ee4cc5556999a2ef714669ced4a21e1ce66132559ca2b4f5784c86543ab4039a7ce49cced464ed0ea5758588a7ccd3b51a9451a0a5fabc2768ba95462657eeba9a3c58850b5d7e1aeb16985897f318187309cc0d4a8f7b85295a8f3dc22a8b21532bf759530bf9c97ac11eead2728aa3d5f37)))))
(br 129
(br 105
(k 6 10 0x2ad1d05597d0f89a44264d62150e58a6c4288729c4f43c7898e6f4c8c756855c4c459633b5b905276873dd1ea5)
(k 7 12 0xa34743c4654394633e26911225187b2f489a4cb14eae42453b4c85fa749155bac2a8ea4dd4f4bd0a5ed5b10b2baf8992b4a32168629478a14ad57d161d4c7244414ea8f11d52a8c87a141aca38ea26ada88ad2c488a3abf15a1463aa34e89599c959ec95cbc8f2fdee9b17e7b92f27f3b52972277390ba829625fcad0f61815cb9978ab5fcac5c88b2ae6622d4f0f89855c3c4bd225d276a32fe3ab7))
(br 123
(k 7 11 0x4443d94f5bc3c88b4c34e22446632318243d6f2b069d1c34e8aad888699324bd43b7a7426657290a547ae61eeb136a589715e948af9ad2d3a4a517788a2a6ceb0633d936af05ba8499274eabf0e6a587b28c734db3e8e26cd32834516f293c44dafc26d0acf9586726a699ec9adbc264ce1374b1a64da14f65bca4b91325bbc61f13)
(br 130
(k 7 9 0x12114af16bb4c2869da95e3174ac1cc975b89126c31cb995adc296b75294b0c75bccd0b5961899214b734daf0f0a56995e1e2d3968f12e448aac67cae6615650de29b34ca192e429a6c10734894b25d5625d7278ade1f13)
(k 7 11 0x24243b5d1d24243bac50d2226d4a2869b4c86713352a2d6f1306bb4e667586bb4e2a23a28d1d578a5a8dae1ac8709f6ba8dd6d38b89b0734c90ad31a612242b4d4a50ca322caf0d751d4ad3a5bc47595e5b92b35da71513a7889d2bd699a88b5b92f13aaf69cce26f9)))))
(br 136
(br 130
(k 6 10 0x2a47d152757d84d9827325c5567e96aa656b90972a4548b745a942a4b781a1e2a58e8595b0c16f0f10ad395b5c6987517e67cae661523056e69cae0713)
(br 82
(br 105
(k 5 9 0x3adef1909d2acc7359632b1ee53c7c819ef3725a2be6e4ccf740e8b13)
(k 7 12 0x2e5130b97d9d6f72561ee6bd4d0628d722bcb1262f79b8a5946af89c2c898b912d514cf1375896946fb42d8e0439450a5f22610e519ba2c89a760617cb987828d9f411195b497a3e40e6e8f3a95a87945ee9b033e82678990f1d73f4ac51c6496c4e1620cb1106a37d87543c2e4af23df689a0deea90ab89889a2cc728e1625f138185cc2d1f44deeb7))
(br 66
(k 7 12 0x10334cf704ed94879984ac43ab6cb374a6062fccf2b5ee2dc9b09d818657bab68b131f618efb1524a56f03958fb2327dbdd064ad1987b0c175a0cad1e44ea694889a6c275f6a923ed3a289ca1f538cbac75916097c4e8a9bac5a634e16d7)
(k 7 11 0x859a69912e51ae46b8ab75ab485a3a4658642d0375a741ef1340d6e0d74c93a40d5b131d71f69d1434e5681a162a5f60b1479f46b9c428e166556c5447dd68e85fc2e6240c22d5a549728718e57838bed0b75855bae06bf08f7da622e5d6f7aa8132d375c7c282a922c9d34e062dc2dccaad7bc4c44d5e4595a5c8f72fd3a2fc8754bee8a75))))
(br 96
(k 7 11 0x43d132270318689c1430ceb4ae1e43e2612256a1f137b92b266122812e4ab87c4e0b350245871f8285ccae1e24282b0cb98188510a3ec55051292e65f0328a9a92b94bdc3e9221d5565cc3e26b720608f4a5ee8fc3dd64544d5159791587be4a2a6af712f43d230589b4c75a262b4509d63a4753144e2a256b944e0b0b)
(br 91
(br 137
(k 6 8 0x55b4cf71e2819eebf12223a9aa5a91558912428578c3c698518654587d69c55f22c3152e61e0fa4543ec15221f49132ca433ae6072f)
(k 7 13 0x999ae17297172c7958912525588578b5da7050912a49746656f708e9aed3a18f78c882b0c82956d720ab995c3c828a2a9482b0e4231ca94c45897e5360ac38a831cb92ecbcbf8ec0c17c9fb1e428f8485a69fd3458ce63231cf70852f9062066998f4d589462648cd35eea598863a8e3a27e8fa8c1234f8cbdd7220a5cc3c22d0555b4daf0b))
(br 86
(k 7 12 0x4ddd71f45cf70f1758d71ee78bae570f22b030a32c62afb0ca5193158a3b0b06b88f75ac6164c4af3adf656c8310e3acdc21ca59bbadef19078c75198789119cc72bca30759e28351857a0c4ea6eeb7bc66164760628af1252f709d9ac3c4a6060574dca5eecf1297b8a578abe274322644e1e3ad1325689a6e2a465ee12999c4d197d869c5463c744ec4e072f)
(br 81
(k 7 10 0x82c7c7dc648a88b8287cccd1540e8f1311589a071d09accc69c562644e0ad711f7ca063ac75a0c27d4ab91533c50627ea55cd6c4e90a5291d3887ba95734f037a95e2474e2294655cc7e1613aaf22e8aa3227c834650aeb232b911554863973311073b858830ce418cab98ca95f739)
(k 6 10 0x1d648c0c7d9051f315579ee23c42c4e1e214918198e9b1297d87da5687ced1382aa44561e27b454562643dee26c0f67b138192b35c9e93d94c4e0ad3)))))))
(br 119
(br 129
(br 92
(k 6 10 0xc11232f3f487832b06272928e21c4997675075194f65db3e5e0ce8733e460a344d37552546594c445b8ab25e899d43d90b51994b5888144a1a4a62a50672765e51995fb1d)
(br 137
(k 7 11 0x39aac50ca44e95624652ad242091a3aae620ab4890e5fa84ad94b04568ad8a826d6ea122aada289517e4da8422d7e26536c922aad94cbc13a3db3d295689598c446993a2ad8218291b09365f855b3c4eafe3a0ab32912c187894ccc9309147869a455607b33a453acf5689b2b44ed4b4883ea2d7e1cd3656ca59325)
(br 132
(k 6 8 0x9ec748aa3a28642b714798a524c53d90b045d8bb19ec9988265225dcc62a8ecbc12b3794a5e4be7a294b526e948da7d14763a566311)
(k 7 12 0x58a43250bb2de422252f7e863aee4a1a6c78885d98e518c95bc8497c5497bf491848532c9458bb69c94458b169c45373118e31cb529662030b4c8963a945197e9d92826e525189d2ad7efd10e5189da6d7f255092910ec70a5065a8a1d8ea315663afc4795663cf55b1d))))
(br 133
(br 146
(k 7 13 0xc935c12256c4e96a32268a83eb26420ca5f9929917aa30c94489951c91324cac12b696af113518ad13132a8d5e35c6ba2c329214795aaf6488728c3d992b089d102bd518a156abd7e0e6a33243297e21c32a8cbf9cabd83330b1325af0f15e305625f84ca54a3398952c43055ebf28d02bb192569394840fa9990b24588bb968bb90a967625a5d95e64a544849957a7264a2464afc5d9929b988a32fe3ac7)
(k 7 11 0x63cc4b90af28cc72ee121226bc551d9cab426d7e4ba1e2329d51819642a52c4ad14658c658e31c8ca3aa35cadc44e2a454bb43e1244c9a8a4ccc5890f378a9458fc255a2bc872fc439948498e1928f31d5e890bfa2a2a7d98899a3ea344d72c123a31e4614ac71f44b58e9515e558a52558f3f9891d44d0f8c891c3c29697898a9518bb4acb57311))
(br 125
(br 137
(k 6 9 0x48a42252c18aa8c908ad3264a88abc8a97251c2a48555652ad252c997867c64bf2b43045eafd47472963990a57b264b33)
(k 7 10 0x63bf47e98e8fc551109592a227e94628d7646496c458ea50c12864a4953748d5a31d294de62139568957ecee3207d5dc85251461f58256ce42fe8afd8b8bb246ad0ea5296a4acc622af0a5a7d39095a7aedfa2ed390954893e4bd76fd8c8a525497aec0eac7438bb4a8bb51cb622b9))
(br 137
(br 132
(k 7 12 0x2e4a5a8c2d63e94ab41ed4b5784a50e55a84896993d2e61e23cab4a55a0ab3297ea112287a24b92b6aec10bd26475a395a6b87b15a6b93d64a2c6b9929799891324ad15b4512a56ca5a72f2524c8b957898a44ada5855a2494ab5a711)
(k 6 10 0xc11a7111ae2bcd364c9434e5e0ad60a8c8b0ada5abc26e8e6bb4e4b150c9b0a7a5b832d85821824ec4e9eda619361459948e9928992892a74494bb2956ccc4755a1948aab5830f))
(br 145
(k 6 10 0x98ce525182568a135e4b151830f1a64c4ad63c44116ad2857e2227d9e93d232a59d8a518f19988d3056d8d36c7052c658ea315e3993a2658ebf8e88ca445195e9f18e51c74a193b9ec3d72fd)
(br 105
(k 7 12 0x2233112a52cf435e972513b5284da8e3a254a36b8bb0959dabc464ad6794a439471d04aaee6621c5da56762b428ec256c953da5b5e2efd1fa609111123e8c92eccac198889192959e825576039a0576959dbf632297292ad5a25ed70f635c7355d0c558e613e64bf4a34d84abf5ae2ad5b4b0ad5884496aad3f52b3b8fc244251e25abb25a90a3a6baae8613d43b044a88f976959e91f4f51958bf6770f)
(k 6 8 0x4f5192b42fd4256972c115af926e2b69235e7a474408e70935e3229432a7a8ca5572fd1722e6870f)))))))
(br 107
(br 126
(br 133
(k 6 9 0x8b34ce3252ec4b976b923e2464a12f4b989375d8bb5ca5495942142bb34e4a25cbb2bd730526e578a126576bf)
(br 149
(k 7 10 0xde5faec4fa5ed30b75f92a255050e24aafe7e4152f4b84c68b2f0a524633052629569c7c3c55a52838a0492ca65e0e3252921f65278976a18283daac4e8e64b8cf5327aa0a0a50ca43dbc52a14a2ecbc2f5224b83d9cc970393dbc53b051263c4bb3da55730f)
(k 7 11 0xaf12f4294a2760a122509e33b051d84e2584ad489422b5e34b92b4c5293310254ccf4ececb9978872544a4b95dcbc5589d2ae66d392c3c4893a25e9d4b87b2dd1625445a84a1a5e71116b7998a34bd431113c5175320aab14997a0b5b0654a8f1828f113a78add473b27e4f5258b90512e9513a78902a3a4d2da71f)))
(br 133
(k 7 13 0x5e92b6153dd687c5c2fe6687cac29545409560fabf4ed243b8e25085da9457d1502558bf4ec8425576132673ad7e5cc441bcbf5d86f13333afd166987d22d5e2129722c4e44e4ceeb45afc4a962d3558495d6bf4eab42b55604f38c953a24a9d09182ae61e13a9f12192c3c152ab4591910b254eafdd61625493253542731218f9254161eab12d4152120b398c9052c52192a75a6b7)
(br 130
(k 7 11 0x4a61e9b04ad770f4dc9494887a067a92b4c096a552587cad368c9a711014a4fce572eb8ca3e4d51934e26a31462434b3c5191e2896982263e97b4c51d7e524245724f97bae26284508a1558eb44c3bcad3a78c94898771ec7395913494a5a721ece72b4eae61eb7)
(br 132
(k 7 11 0x1231a71f0e24a5a71310a33d3a5cc645d931263234d8b52543e6273d12912a735acc5a6991139a89d8c8bd22c5eca5a628c8fd2c57c4c1dc87898ab8fbac0ae7b9491f44d56d30a5c8e52bba1ab4759764d8b52b5a71108575855b4e3e08575afc42a6b0f0bd274ad458399d51513a8575cbe26b7)
(br 124
(k 7 10 0x3c5d65196f1f0952b576698b73ae3f1106799cf15d91512b999d73d5491112b310655bc78aed3251c95a71715a5b82852b290a94ac4427542b71564e9e2ad95c3c7590f2bd5a33cbf25ead17e78a1e0f14eafdd743389614f49908544c444e8c978ab5522644853325445a613a94cbc5fa8c11650c565ed305e9cc9d1423eca65e13a8913a568fa8b5fbac2754256c3d6f13)
(k 5 8 0x4ac95a6c2a52a5c89b928b18cc4426e4a2544dc95195dab422e76929257592113a90c9626b7))))))
(br 125
(br 126
(br 92
(br 93
(k 5 6 0x1944396325414a7887204ce9506f328a310f2f414cea5)
(k 7 12 0x47c9ba7f110a39f93f9dc648ba2245d1f829058c92347c2fa07111ee1ee6728e7f19aaa443dca39288cc4467a0491828a358845cb8c469f0529e931ee82b0cb14e882832b1dee4ed466752ce43e911448af4d891c2d1115e51c5c88a2e8fc169e4cd318ca7c58819e9f334fe0a19d2a818a514b0509d47ac58e2f4489cc52a0c7d09f398bd4ba0413982a3e2e23e334f4c5ef2b))
(br 97
(k 6 9 0x24696639ef1f1622c66212b63cfcaf4a833c0caf50c545894a2452b4ac4448a6213a94cfd5e47d2f2633f7b8b107d9ca569d256a511e95a558f19)
(k 7 12 0x28cb133c15e06bd2924aaae978952c66ebb19e4cb1c5689128e3240d9e033a050e519632512a58cac4a86f58ab58e40ca3206465eecf0674be6ebb15a48d7623f495195d2b52b7b8ad58833a5b2b2ed2ac798a9425f19409194895a0914ac5448c659e6088cce460ab58e45c328eb190c751c559242d1724a8a8918b8651d622ad1052fe2a0eac98ba868a2fcf709563c4463c64639335fc5662af)))
(br 140
(br 136
(k 6 11 0x3dc2a52ab2939828a312e2452b54976959684aa2e8f7bae45c94a16251a945597263a565a2b42558ea50eab97bcc5130ab568b19592b6189fae576eb)
(k 7 11 0x912c51548429642c718e588c75295f330529622466b4732666293477bc4c27d7e5c89164bac44c2275d3aae68e25ab95d8759949fca5924fc9fd54c90bf3dd15a39214559313192eb928c927452b1c4ed3a4f88713b33b1d4ab99ca8c639254555e9882449d97cccf7898b12ec5893a55afdd6ad))
(br 133
(k 7 13 0x5894ac72624dd3157ab4b90ad1218acc55e103395cb0409b2bd5a2bd3f3dd2d4ab1e620a398a9f3f4ad7311176639ee11e4fa8cf72ec96a427b851a0a4a92d58a428f9db1d4a12d4e4b163a3cc129227e66a31174ad1ef75c8bb324264c19c82ac85928913b514ea4e9761f592bf17e8ba6aad12a5f9467ba429b578999ee8f133479ef4711e2668f44b047bafc5f87ba3d7aad11e5193315b1557b262725)
(br 84
(k 6 10 0xad0af13d64bae2e8289110394b26265c816b0389ca55b2f083528bb4a8cf0af67a74c7568a5176b528226e0a416576d23e91a7e27e33cbe0611e9595d557311)
(br 77
(k 7 12 0x48d1f2e41c4a32c62aad0a36497698828d77218286495aeb19256c0e272f0bb758a11538fa2caf1314595f5f8a96f0ce4ea4c9ba5e91aecf781847caf518f747af4cf1462fdd67bd1c579ee67ab48a88b0e75175815c73a2cbe060e7214555ec989c94898bb4a8951ef5f9887cd1d2b2ee4a1ee57b1d5a4b496cac2f93e47c0d7311)
(k 6 9 0xb975c1451cc9999477bc4c3acb982c0c64a72081ca593130949c57a12b2964bae4a4e42f4ca44c9572a3115758318aa948cf7b92981c9626ad))))))
(br 137
(br 92
(br 96
(k 6 8 0x24b0f21e23ab547c0c998ab75a1e2bd0f4be1220a5aa3c508934e96b0f81cd42263a95c2c25e662448f758754adee1d492a6a82849cac893acbe0613c8ea6a2760a0f64f2264b031123ea5e1eb7)
(k 7 10 0x1032448595e758a4bc61e52442d2e78cadee10f4e9ee9b81896c2cf740c15f0b999ef4751c940f71053da566754b3e0711296848a924a1f60a9787827cbc494cf0f8183aa6dee3dc81cac929e30f28c43e4a9721e979333ad0f3dca89ef0392a457ab7))
(br 86
(k 7 10 0x5b911859f43c57aa308b54824d16b722278aa4fb031e22f632524bd8588b5b952f7085439160c6830ea45adc88a4a994e8632a4438c6b1152991165486342add1e2dcbd24a991f2428ce495168778819d069d26a43a148596e8b55bac8c847985153c6163c552af)
(br 146
(br 100
(k 5 5 0x182eb2bc518a15788f75c2c4d89b5183eadd161f58303)
(br 142
(k 6 10 0x1f4759f215e399d4857b851a6c55ade06136f978a849985253685d141c4a15bd2dee788eb4d444951266a5aa2f1388752ad42b7112444e23dca350a6e069d)
(k 7 10 0x42cf926aeb0b1a4a6af716f030fa5787ca16bd265d62549a87d90a8a9d7b915217330f99090b8aabc2757a19d56829f2eb1822ad4252df20a1b0df642182509ce92f73ad1c85822d3a0969d3eadcab84ed6cce9b818a115781a0a9d2f4997582dd3a42a6c6090a42cb74e9f44d84cadc9b3e89b0e64d9d543450a59c53a6083e9d543291294dbc5ef2b)))
(k 7 12 0x10a9b2124e9f44dc0c94a62418429ed92f70a9274fa1d5124743388f849eec942bac4add6132a114657c55f23e535848cf08b0992165267275431d1525b92951b26072f16e16e216168f1d6ab028e8af75ba167d988af143558854d5927123a64c2c215d6554a590b45454fab750b041053c5167baa50a4756a5543ac33c0d532b4a875214b513685a56620a8a14a927657333de3311))))
(k 7 11 0x48d0b3dc08763c8d2b7e8c70a97ba6e171d098bf6463251d4445ea8c7b9e28aab616af1232bdfa23b1111d4e956fd48deec309d13b0b5b82ed2b237e863c8c2ee870b56c24568b72b51109588c7d2b7b91128664a8c3e91d3250a4753ab72722149d99a7e4fc78ce6da27442aae8211f4f16f378aab616eb)))))))))
(br 94
(br 134
(br 91
(br 132
(br 117
(k 6 7 0x26ebf11d9fa6e7915a0ad3cd1d7f1310a4891d35cde4853e204852457f07226297257b935262850a7a5c94f30f)
(br 129
(k 7 13 0x817b90a1ccf7488496032f48ca36926a50e3a3dce9a38bf3a677192969d95a3dca78e8244fa5c95a23c9ba7cef25cec21572489ec9ba268b11e225de2b4beaba38539ec8b6b9e44094514f253e88b1e55ac9)
(k 7 10 0x4eafc4e9324f9ac52cf274c3c3a61e8b1271734b35a5c8a93b17e9bab8911d4c9a588ad1e4ea3202648c911f568ad64a5e9635d013248fa5c64a8e4e4d5250f28587892ca42b4c9a797e87cd5ef130ae1e4a38f897a3e97359130ad6888f17d1347d2f48d2deed3)))
(br 104
(br 107
(k 6 9 0x27c82a644b57e3ca0a9113644d0548c3c0812154f1387a2c4d94e1e4bf488a714f0f1bcbf45c0c979254b62649e0a4153ed3)
(br 92
(k 6 9 0x20640e5e40cd38990f24b0312992b4e0a26dee9110227c3cc7d22a320a1e64a971134b89fc054626ca787843106a78186b202a36994b40d1312f2b42dee85)
(k 7 12 0x1be0241a8c2b869cbcd64163e7ba5c42c82b4de22fc97a4b0528e0640d05125829ef2b14b4bc21c16b611f2b7b96c17d257ba0b0b1039797e58496c960aab9391540c92a6af71ef2d2062ae4e4b55187c1447e8a21672f189a4424f013c6461015fa8e160b691214244bf0b7b8e93dc37a8c49d0a9b91d9288524b1d80afe0640d0f10af110f78a2c40546244ad4b90587cb40ea972fa1e244755fbde269b)))
(br 146
(br 72
(k 7 12 0xeb1d685cc48793e77914751a643cd340d729388b4acd340cf32f12d43dde21f5b81c4c4d89f3bce2206755c9150a2753ea8c919469383e95c93c2e062b4892067d75afc3891643c850af2d3e90f055d6e1eeb40ca7051364ac2fc2e9e28aa5aa32b29e5fc2c2fa5e0f29fd4657038e9031458ecad0b08290a5b95a1699938a8a734f23aa1a9f0f17f270ae0d527215332b75851264a29f626f7)
(br 92
(k 6 7 0xa77ba043ccc425e5a41cf21023c94c4e8e60b21136114812567d4b8691ee1cd0397a253a4150b01)
(k 7 11 0x7b9a68504b3254e8b15a9082ba2cf740a5c2fd063aa8c87a067b839c9d034e87ba428920298944405d27ba052e2a290c4c5fcc516192809448e91d80992811de7151a6c2650f14f0334d0a10738a14814e90f34c8797f0345b5c3e912224ad3c89941d0a1f443ca689908379053de1e8b0a727ca383a14e21f4429c42fe3a890894e90a998087535d0110aa797c1f60a3c9ef0f23a22c9d6b84d80afd02eb)))
(br 83
(k 7 10 0xa310664a2c4adee1e4731ee06519132768987916e9f0f20241c0c95bdd0ab904ace69d27a3f50595a2e1e1e41ccf69d27a87a2e06d71072253a26b0f459132be9fa9f2b27a959214c4f1a7c3c1be1e4fc1d0aeb)
(br 167
(br 62
(k 7 10 0x25c8a9059ca8c429133ad4628c7ba5d036102e67f0b34c8793e27daeeb828b920a878eaeb44def211de42dd731069cbc69c4df2216a343dde5c442e973924e49d2d75d860a2325729a9cc9d294bc399d689d85ee91)
(k 7 9 0x151484f10e3311ee3dc9cc3de3130f18e8f789a4469a16d7216485052429cbde1e246260df3b42e0eeb0f78590f21e89a2c49e1689bdc77a4689a8d36256859cc8b6b832d14459e2968ad3cc5478a6244a142aa8a485ae48c15d699))
(k 7 10 0x96a5c35a02a33dc0e72b7b94b40cf78987bcac8290539c2e4e911229691649c8524f0b44dee3250122a4d17e77c2c2fcefaba4e7bc4d469b12b42e4e2568b81b5c35c2fa14809226bc167e21683c84f74f8569ae8e9943e923051018ea4298a157eeb))))))
(br 126
(br 132
(br 145
(br 93
(k 6 9 0x13248ab44c50197a2420d624285144855215324953551502e91124c84ca1c4dba45c68a4da8d02650c24d502162750e6612b6a7ac28196a3218417cafb0a04ca95)
(k 7 12 0x58c57d5d0f0a71375b87a141235b3d8854d89d936852d8e60eb015789f1629b10e4f95e9569dbc4be02ab8979ac9dc7da62549b1175b87a5c8795e2665e7489aab49ac04d625e8528d9f2712a0f2b12455a6489756cbf80869a444bab456a02a30b0a452a5c57307202998f90727d013254f4b))
(k 7 11 0x40442ab29a92b0f05dc3c4b5224dbde6a4050f2ec9492f969850220491648c90ca588814aaed0110a2ed2b0f2b264c7e760c997c1c7b8955d9921025da55ae80c5c58895489012c4de2ed0135d02245931fa5b4c52cbb3dc28cf7b197664ca66e28e760e759193290afac8a35d8912c4ada93017bcd64e1626f1623784adc502bb0513782bed32540c043a90248b265efb))
(br 97
(br 72
(k 6 9 0x22b592b278cd42aeb22ae5e7b9c44fd4b4b88f4be060e71f879eeb912b47cf72fe6a9185f91f273dcaf25e5a48e3295)
(br 64
(k 6 11 0x4bcf715ee915e950e99da524065f6d26a32833ac4950afadba6563a50622c9740daf451033888fa5c22b3b83abd2741871254428ca4a9061e40dae1365580d644b4673dd2eb9)
(k 7 12 0x819c441ce2614592757a545792b20e81d651633c830ca972be46991625c81628fa5a5e7bcd4938958792549d2f81d6429c6f2bd2b2338a74256b116278ae483a5691a2e7e1e29d25c789d2388b13c5726793820f594bcce712e42e4cf2b0719ab5e060ab38a1c98a5411707ac86f19d72b1879ee85)))
(br 107
(k 7 12 0x11706745d224d6632f102e911657afc8792f12b598f883d2c98cbe4a2ec874bc1bc6b2ed2a325234b8bb4c25692aec2650327748bb25c9a992d304a8f264a7da65dc5c204c98f97e8b19299a5c2c98ab24ae6a4c5274a5324ad194d52953840993291233507b9a9310f25326d079dd664b03)
(br 92
(k 7 13 0x404699eea8cac951594889523e919189142e721a6b1102f795d143992e5794674a9652e161e34f6989715ee94be573526a43c41c0c979627bcad0aa7159488791224da8e6a3dc7ba7ca8a33552167bcac4ae5b014a9554ad0142bec566aa4a53958887a064d656858a32be474fa888194b91c3e621124e9449da047b95e698d33b8514dd660325)
(br 87
(br 125
(k 7 10 0x4bd2751456aa35928a7b8c912a97aeeb2810f74be4e1bc9aa5e4a88725676710a32567681acc040af598a88cb253517759a284d4f6f70f75926a4aca64e9125e2545d996469a8378ba891c40de57569e45d996b331)
(k 7 10 0x2552f1e2a39dc5c8b9012fc2068af7648e93de6b2b252648bf45a4a5153528ac98bc2c3c662a289142d7e13232cc65e4949912a459018b8914064a6b06f4aa4a1129b4c9153c516cf21e64a02a70a7264ca2b68a224912065e14e71264814aaeeb323))
(br 77
(k 7 10 0x56464a4448d242c4ce404b1968bb32501518acc04f14288132522991ee9796d564913265212f5da047b90264a469226b4b25e7bd549ad247bd6602fb103929f618478a2c2fca232bee6a21e7121e6797e7521f2519e25e655dbec9292a42843aecca9991828cc29517633cbb459c419d165da2440546146655da64df31)
(k 6 11 0x12d216f702a8ea4ad865a64855214aca55e24b4f146559146c948c8b170774ace256a642ee962eeb25253517e7b14d4d6928f7b90b2c68c828cd602f73984acb51932652fb)))))))
(br 116
(br 133
(br 92
(k 4 5 0x3dc80abc8194f475ee53042cd5e2205ef17)
(k 7 12 0x12e405472715af71ee22e7e55d2710b3f91845bc4d19ac7416a8f33dee10a82a4a28cbba2a6451b44339014797eb59385dcfcf74944d5ee3c5019fa2c45b463a9b15193a4a1a43c8f7455a8939a44e4731d6894522d1749493a72d1408f111778a2c8e91256b44689e280ad66aaf0af8386722e4c96b019388108b259353087b19e4e690bf4596a68db44c96a92d1606d7))
(br 145
(br 119
(k 5 8 0x3dc3c87c740f6a787880ad4a7818a59ad2ed71464b843de28553ae44b64a544226b3013c56a9b)
(br 77
(k 7 11 0x12729f031094b8675ac3c5192e2d64e42437a650781d1c2fc97a58f19f884839d656b0193835eb284a546bc94b91ae9395b84c06066b084a14a1c3ce643d162130151b3c49d1d1e3454c835eb3015aa4a12b0725e21481ad828a14890ee81a1c0612bb)
(k 7 9 0x172a32ec2ee122e4c3788b981cd430de229c53b0e060bf41945839470310a4a96240aee131905a9eca39d8971466f0f62fad873212a3678ad0f6d723af113284986132555ac04d61014cb5c5ac257727)))
(br 129
(br 77
(k 7 12 0x459a41632f3ac24426761d5012ee5e94a040d6852d6be11e9ed7e0a0e2b530cd108568a122ed6b3b938d116f57e033b9292510ad12d65224a5ac04bb97d6411e856188f1bc25eb65f44da28489f07b92ca349ce28f13a849bd6b471514064a0e244c056a25c8b1123c50a676185da04b11595ac061335)
(k 6 9 0x10e40a8c40a748498695186848de990b19a8d129dae29c9561c64a1a4e5188f404676184fcd44c93a4fc9dae30ca75c9c42a9453c9254652f1620e6b580cd6124d4a75c92524a5396b354a5aeef))
(br 137
(br 119
(k 5 7 0x4d8ada5a5c3a95a4252947536a31022b51d78abc8e8a79489296a8f0814d9253dabe8f0f)
(k 7 13 0x10f3dc20696af20284834c05095785ac04519d45798def351012b51e1594a535adabc97a5c57a8cd61325a9868f959093dc2d46f4e9327306f4e932af0ad67a8cf7271014788ebc4ada3ccf5184d51e67a5f019386126a5ac24ad5781a284a5c78abc8b4085b37d6ccf0992d4d182a134787825c952d096b51e31d15e214849a2a3678b547cd5ee9b))
(k 7 11 0x49c8ea0283abc2329abc55e1e2809cc2545a92a71ac84a9c66aaf9390535c2d4f115f05938b925468c1501203254dd661e12aaf1729b838b524b1d11da3927ac88b494d10f6b59aabc23c85205368bae5ef2b)))))
(br 131
(br 105
(br 117
(k 6 9 0x12557a1f6f1254bc7c12b92abd0f47eb25d21e0a9ad4e26b23a9cc2d5e810713a89543d3fc186ba0b2547529b78256528ea9aacd8c8ed2e3e6f)
(k 7 13 0x19f231bc5d87164ad464a47250a34390f4c5210e2b5495371d16a3c64633e56091bc52256925649ae9612b1729691c957641464d2e16af296858f18b94b4ad0b68867c0e4ab91234583265f0348d364bc4ac8c4d95e43d0d7647477ab47795ebb15a13db0a04914ab26970910f4257647c4aa4abb95837891ac9c4acc844e92a428af38be6964fd2921f2381a16d7))
(br 119
(k 6 10 0x2626b5792e2bde34b04c55f4b53c3c4c69611f472e51d5189b5d8f12fc788c998d2d5f0b276495220f6918859d947325235a93f92cc53616c7b29d7226d25475291579493d8ccee1303)
(br 133
(k 7 10 0x5c91d35c7da4a96ae6969713f64a3a2ae27e972d29e55d3ef15ca8c27cabb3d366baec5f9473c60a51d571933f908d751c98a8b2332696af1766b93947468cb4a58af2fe2b31132688388fd17212c22fe620fa51264299a43990c968e4fd2d4854b2e3450f11373924b6182a421ac87a5abc2556a6895352d4792afd02eb)
(br 140
(k 6 11 0xa3abd0f28b23115a3812b5729e77155193b15a5ca6d2e57891abc97c2576fb1868e82fd0a22d2b312caa6cdd3d0cf2fd174591826eaf6512b1512abf12a29d0a22cfb172a7426aea2cf67703)
(br 77
(k 7 11 0x12e87cac8abec23a571ad024951d64921a3c0c0914cafd02eb12e2d8af1d76b4c84ab256a61865132b52062bd7737103a390243e4640d92952e613430f18789724aaf19f0f24abb3c6562144a52da3a5c98832cbd2984aedf6254bf2c443e4243e5a929258e8852ec9794a049c92e789bdd62de5d8de425932f2b264c747d96a2d593290949bd4658d1e076d)
(k 6 9 0x3250f0320a51851b44a781ae4c314721f2328b3b78abc2065d90b2910aa28794ac7eb243c94abd021dc19e9e6896a9f2be8eeb))))))
(br 86
(br 146
(br 100
(k 5 7 0x10311549df626cd342e073109512a971094c4eaa34d85f91493a62849d55f01)
(br 150
(k 6 8 0x12f35c80a4428f277dcc48f9234d9de2cb471be4ef91f62ece248d361d648a5ef7698899f69da4691545df59)
(br 60
(k 7 10 0x12310f9abac21c7d2464efb1ee3ae063ac912bd0f93875bdd03a19c44c4759af51819457bc2c878910de4fb5e0624450d2e4fbadeed30d72bea223c51a1c8fa1e5da8f090534bb5d621f7590bb2ba5522ef)
(k 7 13 0x10a6915e2bd7e519ee20d2a61206759765195e7b9c4458ce6b95e758a33e8ac91485488a31d6f7688699ef1327e69b5d620f7ac9c47bb444a8f7aca447b551d61f5361314da8a754b8d7030c7503514ea9b459225445f99c4da2cd31d62b2d14dbdd0a51136425621e8d10f7589a23dce359a2828d36439c46b90ed11ee6988720e121de976bac50a65))))
(br 161
(br 132
(k 6 9 0x3cd1d230794b68e34e4664a5464d146487b97cef488779e475588c980896ac475cc425475b89930130889bac89bdda335)
(k 7 10 0x42cd313e711f28194578c4c78bbc4b8ef5785dc8e8a2bd2a1de9710e3ad2a3c68abbb5a64699463dcd34b885a5c85a8cbb438216022eddf2709689bdc91869aeb314a8939a73ba2bc5222ecf7404f11de809e34b20230cd55f170f7578973a84ee3ef123e57c8e8a2b32728a67c4c8f93eeb0f9939e32342848cb425c9189bde6ad1))
(br 151
(k 7 12 0x55a44af1f66343c40626819557dc9c424af7dc6409acb626d10c99a89ab262709809ee4d4519165d9bc40612c98192d06f5891940d2798a5493a5b1312d9ac05f69b13684889b4464a3b0981b4c4d8bb6b90334c9b35c42a6a3ec9b0fabb37c2562207098091340d23176f94ed22ef)
(br 104
(k 6 7 0x40d1309b23ad337dac758eb589ee42e27471452aa78a164e1ef451ee4ede28569d6410f1310e57d0aeb2bc2ba45ef35)
(k 7 13 0x3bd0b0f722e1745217150e28c8819c5134d8f115e475ef4732616474f723a9dbc5a605f9471d81a161eca389bc448946b1778eb1d6f70910de718ec0c41a3a174c92c5e23ad1d7bc2c40cf14d8c928a8ebc61623af169c4d163bd0b324174c985d14859df154cd3c3c5a6778de42c58922d3033da75932626f71a63255eefa28ef8a8579230b4aceb16248c4ca5a265890b44d22ef4066b17)))))
(br 81
(br 146
(br 77
(br 100
(k 5 6 0x2044099480a06712069085fa4471988811c42b9a60295)
(br 128
(k 6 9 0x134b91c457932951234acb40bf75935023890b24efb34c141f49511f699ee57d64c21c532b50754d61215cf78184c9024d1f5f651)
(k 7 12 0x51207231137ba4e8192c5792d21689bdd2e0c295134d15f8a2810a2484c223ccf16aaf2526f388a29952d5887d2e5094083e9232d92f2d1ee75a4f0526247c8f5c94523470717c8b12e66a23eeb42c4eeb29ac0cce2b23d1445f95f0548ce42547d30922425021bce2bb028ae47ba0671a88288ca5ac0e62415a31d)))
(br 105
(k 6 9 0x2bc2463eeb19257a3b4f0649c50e48cc9488fa12305272eb24e75c05727715e185d63acaf9c9318e992652722763a0d2858086948c4fa3e4b17522d1)
(br 119
(k 5 7 0x53c7dabc4750e474bb8490b579943e90344cfb42d22404fb42d5ebf)
(k 7 11 0x7bae44054f5c9dc8e9d65799448afc3dcd22e51d48e06d117e898652fdf67b91347dd63e49132440a02b089f6897eeb0c9328f75fbee4e1f4eb2e5010fa298c932d841f480a05d64055ebf14744d277b8428bf40bad2780b4616631031d7431d67bc2e9e324a8c7449cdeeb2728e992af32893a448e99248c4c85ae437bacee1231324e808917bc2c5c923030de42d5e0d72742d1f10af74fbada271))))
(br 151
(br 100
(k 6 9 0x585314c9943797e95084a55f7191278988f489230b593bed5e711227bb4c4a84d4eb091154c89925613138094f2021326f4ac26064047113f42484afcae9510184aedf69b)
(br 93
(k 5 7 0x40c77a4493893becc6204911cddf09276213013e6460deef4c44a8409bdde80c25f69b)
(br 72
(k 6 8 0x42c24d12268b1326886b84c8c91a067d917424fb3a9011a713458fb1f75b456768122e1ac3e9ed3b1a68ba7927405f625b054d5a25d)
(k 7 10 0x4ed3703038be64681c7469a467b8424b54dc4c5ac8dde29e71212ef2121c56a9b818899f40df278cae4425621c6c21c46f98a6df67512357844ce2872e41d48b919f6af9a884afc8496a2d48568d0c4268e7bbee4e0bf93bedde4544b5332725a2d4eb091a21326f5ac0c42895414389d4de40bec212998a9094a90a1c4995a828c24b53ac8d3701))))
(br 117
(k 7 11 0x1f47129c0e31d5aa04204939f56b474d4818de4f92726d7e2d50b0de5a9c41d4de9b8fdac20c6f428b09550212240c2c9b11382b4cfa105699f5722bc9f1bce34f06f3290b29838cd4789723886f588af47d02d3a2c5c2a85ad1c699bcfa3e5594d45f8d337a0c34cf738a7d0a10a2a8bb354891f1357bdc44d4b54563e26b0b57d6c8ac0c9dd1502d1)
(br 137
(k 7 12 0x1f43188b389175ada623c7bd3e167710b20a96d6e9e3e63e7787bc2c20b4f418ead30eaef3e885ab6811d478b255e650b0a05313287bc2c85bbcfabf19e5f8de6483ea4440cfa75206c9a78611c4388fb010ef389d4c95aa6c40d020fab545535808d32fa85455354187cbc522d1)
(k 7 12 0x68dad3b0b523a9ab4536a5868bc6771f1725783c69eb90d6afa58cf1731f9dc5c0e277a043269e9114f2fcef409f4d18e87d264b5344648c9679c5013bd3632481102bf1df170514c25aa04ca086813ed3c475029ab455e3dc69c143b9358cc5c9ab45730b085688710ded129e68a463a3dca7345724fcbf3bc475312691d778e25cd3c5f91d37b453703)))))
(br 76
(br 151
(br 119
(k 6 10 0x678d72d19d37233ec1af4b919f6972124d90926cce2d59222a6b48c0c26c738487b24458a6e06bb)
(br 77
(k 7 12 0x9517f050918290a510e2b5162989944261e819ee3dd2245880c4c2550580bed5e15efb5da0487a06458fb57832a0afb5d9bc2ecbe254b5808af1bdf2212852bcbb0ce5dad61e19e2d8cf0f2bc5a9f2bba1c8c0e70f0e7275a8b557898a4f235d8af2ec5a89539c9df62ec50d76872fe06c9)
(k 7 11 0x2bcc3a5c3cf740c57aec56e761a2910ee39c04d73586b9226487380c4c4887380c8c808ca1bce3033d840d545ab243882f16a770c6898085795592737d8551c45a9091c513010bea7c0c194c639bed7727)))
(br 119
(k 6 10 0x137132262d9370f2267da169710b5f86bd8464a6e262169f0fa91247010f64db5c299aec9a5abc329314252a58aec2c2796ba124c4564676bd84ca44d120fa915f85dc246499d3703)
(br 77
(k 7 11 0x116952fc4296af715e12aaf216026b83eafd2210e5799576810b624eeb3386745913202fb57833a1cb1415766f11557a1e51480a541965ab15d85fc2e072310e5f88b4a84554557afc45a55f611695116872fe06c9)
(br 133
(k 6 11 0xd12fd05123133ac82b5c5d8829ce4e245ee13ef77582bcbf52e5b650fa3ad2748c14bb470fa41522414eb40c5fbde3a8122a17ed781c8c8085fb5e064055ec9)
(k 7 13 0xa5abcf72ec23a81a589d2d4bb8fbac33e2675c0c578ca5f85fbec449a2474691f57eeb338bb324f63ed1e25705878b0a032b1ee951948906775b44e61d6bf225312570110589a562044f97f4775b468627caf176579ec9596a3293a671223ed5e8f14782c3c829ee2bc10e568f2e90f47ccf2bd0240592731123b8f748656688eb1a35b3dcbba58eb2ee3e58d0ce327)))))
(br 105
(k 6 10 0x81a0a7b89545a447ba0b0101a6a327829eed107d8984eb457214cd1579743e90e257015c8874d9bc26dde25602c9)
(br 129
(k 7 10 0xb509d4ed72d110547461d653a7bc9c2e54e679ee1e48744833b0ccb351a225c3c97e7bcd63a12e3c94cd15cc2c584ca21d1344bbc20ab1ad8672028edbcae859594bd3509182a6a25d025708b40c75ee9b)
(br 123
(k 7 9 0x205369aabc9a89ba8c74578b5202a8c7473270a3c253628f4925680abe4efb0919a9294754715e48cd4e2204b516b474d43e96b1d4dc4ca49221f455428d1e92918984894f4ba05475c8810ba3450291578b50799aa4414c8ba8a063b0b)
(k 7 13 0x58a6c245f680c2c244c989bbc77a263bc9b7d8b09a315193218584ad0132536fb0c989bbc8e8d1488698090164c2e96af2269584096280923477d8fb20ab14d9de24501416162964dc4d2b061d44830e24896349a3bec68c2ce62b64dc4d2b1352060264bec648bf256021a60b0b57c9c13a77388a8a6258d6d3626dde13553c16570f)))))))))))
(br 126
(br 92
(br 125
(br 128
(k 6 8 0x854acaca241471faacd440ab2aa89b224a3250e628e962464ed02954b92f48d3f4aca5cd64f2d09fced464fdee5353b49e5f19)
(br 121
(k 5 7 0x425052b282c9c859358bd2c378ba408814a92782abc585514c4ca42d1f4d88fc9e32a3)
(k 7 12 0x15e51c2d052465889fa060b191032168a48c5262e83cb47bc652a079b0c5e6a4a447e536152417d3b40c660a26a48d3596c2c8fc1491c66aa910a32070791a3e0b14acb5358b8912c60a29495416322632347c8fa470714a82c66e20e99ac2d0524719aaa7c4f91e8188f7b89aa3c49d457bc5c3c9024d51f2d4b8811029720b2757849e3e99c149194a40bdccf2b)))
(br 128
(k 7 11 0x4251751a4424f2d51a0425f192e9592283deb245448af1d24adee9728d0226a5112f41c81a6ca3594ec943dd120de3086192a0546a509728e3a53a1211d9fa5e815664a1ef5914648d1d298d3274a337ccc8791d819eea7aa837cd51d23aa72b28e92b9ac5de22129994f2f165536124fc40cae3af78ca1434e4a030d662f35788c3187711079998613683dc6128196893a0484d363295)
(br 107
(k 7 10 0x699be0a9d10b5126a21d4a2e2424d39a8d3aca5d0a4b455a769599c20e6a41eb2854acc45290906f8b88584b4caf4a91f465252665b21e30e3eab11f29e86414cf2b2130b4ba0424a79a58aaa153520e95c965e5542ecb52a1ad6f42c57a0669c5c29a6a5bc2495a3e40d0f2eb0e0a91)
(br 116
(k 7 10 0x12308f9dc5c42646819174261620657cee0e830a520e959192585a7c42e0e10b9fa166242de31d26226e4a2545893978a7440a5c33cf792a6e464c498c96170f23a87882ac64a246976184ec3c47bdc3de9e93a5c40abe2f2b)
(br 119
(k 7 11 0x9484aa7e624ee73074648cc744a9620de5ba58953dc3c0f3038e891a7697c65e64a4872c61ea713b52e728793529632ce497a4f19798ab0872c6773943c55a771d69c5c8ba6a4be3a2c61e2971726b0f49de709)
(k 7 10 0x8ec0c5192e4951d8192524b1d69d2c87a4a21f1f918b7c96069b11f5192e5784a96c2066697619190b19cc94878a32c6733310f3c94e61a4b2981cec9c9534764a4762f0b067819232dc9b246c34b84b26da60b0a9d03052555f2b))))))
(br 128
(br 120
(k 7 11 0x409231509ac5eb248a541b461568911768126a614aa9448d32246955780d630c8e82ad0bb1cc37a2cc29552cc417e9128c9d99857a951515e954c89aafc9512a4d5d2a517e7492aaf8bc9c2ad1622d368c8911c445a155a204912b4a52324d8699855a855184da1440a95d22649a96e9108781a157f1d13a2fd22132bf8a94ac3)
(br 85
(br 82
(k 5 8 0x19d2a74c3c9f891184ce4ec0c4388c9d4891852a145d28b11f49de60a230c25277da56f7)
(br 72
(k 7 10 0x892b44495b591025b9274ac93c64bb2f2162de6626b332de4e22e97b0d1d2b32781afc2fe4a26f358489b92c4096e618e884adc17ec32aafb9a9d4799417da572593bdc4568212712cea49c4b308d71ef272ed066a2124be4f2d24ef712e47d051940869d06b295)
(k 7 10 0x4092f2fe6a5ba244b5414650295112429194084a984890894652a8184a1c12e69986621c4811863a565317d8850519a96e8910a25d2a8184a6c4b916425022fd6e11695798812b2206129569b5c3892a47d0f23c11e9784a5502c3)))
(br 78
(br 140
(k 5 7 0x9c87d9469af723a6196e40d5428e769392728cf7528a32fcf78ec942469193a1295)
(k 7 10 0xdec39a8af20ed730e4b5915e619361bc999bc74476aa5b54a1ec81164899a852a24519ee1d57e919288ba464acbf93a452b411864bd4a17f1f1d30f6b89292a7325e1214a2249b186bf9adbe3a12f7d9873549497a942fd86206129593cb481897b4897a99252264e49cc335cba2bc929f62147384a6d460e657cbd2b1e6619f64266e9b7b88ed546ba13350919384dc0e3a4be122b2716bc957e51))
(br 71
(br 169
(k 6 10 0x85c5d3328c215151ce662561e8b0d34dcc44d8a54cc9c40a4a24449d464952774a6cea3dc731d29b21d0a3dc749472506d48ab54a4b5194ac243ece63a439a552e3a4bf25516c3)
(k 7 10 0x2671747c22d2a0ea4ac5d5e22ea323239abd4b3b22e4ee3e92c24429594889152855146a5424de244a512b39a558727115495198187da8c8ac0c69a069b988a310b43b4c26ca595bde3a075a5a8c25616d33de1228c91304304e60ea9b1373b519bc255829993893cac93a2e8abec7497e4ac2d5f37))
(br 155
(br 64
(k 7 10 0x505191772d1768aabc7b8f74894a2655f270a54491515f254da32d715e20d0e2ec8b2bdd2294a726caf7b86f3bc4386f2bcef4dd6d2f2ba92c65471d0a0a5a8c8d54a28c8912f518a35ba6e6a21ce915e4dbdcad94b978858ca8e4a123bad052d4652b09)
(k 7 11 0x13626e4a711d27b8609be5e5b909455322bd033dcbf4da24699164c51d4d90342c81a2cd36b864cd6128525e4649aa571d26b097b87726c84c654626d2b13645c0d7e9108514640cbb3ed09979ee912c86715e81cbc4bca2e93dd12a526aac9094d65a4c4448c2a52444d4bf91c2682505274263295))
(k 7 12 0x14657146b728296a32871464652b5d9bc04a9562a99496b23dd2f25499488873dca32544b52a9909b51a566f1471952c9c7b919458915652ec30a59692750c93d6d2f9a8f728e321769b21c4b936e90a68c9071365ea39282b66f91d043788926d2f2d25e92abb194ac249c90947e6a22d2f92884a5e32d7))))))
(br 116
(br 82
(br 120
(k 6 9 0x4ac2ed2b85a1f3112b4dc51d6cef32c749ca4e9194111657cd6564e63215e379de2f8d410c6f418bb2f9de658ea040de8ba471956893c65318789f43caf9583bc8665262a0ab63a79)
(k 7 15 0x991128f112ab095a4b5347832a2c8f1165783399576899b88b558448cb37127465f695a1e8190f40e168f10f42d16ab989444e646247074ae3a8c90f5144ad191cc91aed27418bb778959cd27246bb4a86795e87c2e4b5323a959ae1dd7737146578a32be3a6b8ef29c9d8796342493a3292abd776fa0849e6a6b8ab35c659cc5c425769cc8c9593b4ad235d895c5d239cc66c281))
(br 97
(k 6 11 0x8b28a48eaa20f4595a5c0f191c0cf74d8f118441ac52e53a144ac4199495bc646991238ca0e18248e62972be5645dae950d78b85392a4bd23506aa55247458ca1222c91a5cf720e95abe3a81)
(br 107
(k 7 11 0x11943d0712726693abe2e2de1f2b24a98898c247113ec105dd06126098433eae8b9a84961e8b5b8b6a3a84c3c3997649516cf1414c916af40c2c858a745c4fc2e6e18230a5499948acb053a4a52510424f37a0a6a949548cd150303)
(br 87
(k 7 10 0x465253c42660a92c9d3121626657452c28490945df75911749e5625295a5c7315a95c9c44aedf66f0ca216c1216714a895a173744cd454e1e838879769923a41d065da2e1649c4668a42e4ebb7d92709922e1745032a5cbb49e8a42d5b78c765681)
(br 77
(k 7 10 0x20a9920685c94176818c823d034585bec1e323459237d85dc8c91ca60e4946f2dc78c8e1e49d2522c3988b78c8c4cade173125228a559868228a8b24a2f9df414088121691a6485a1e4c9c4ef78c7492a4e10325858952744961e24b535da064709)
(k 7 11 0x49d0b12b23055cdd4f204c185c74a99254c6170f112224514de654c92a29c77a8c9540aec28c60a824088b78cd6160cb37146a2a04a7a3256bc64619493bec49d5a3063a49df65dcd424ebb7d9bc5d89acdc264955dd4ce723216879352474519e97a1f535da061287))))))
(br 140
(br 95
(k 7 11 0x49cde9d254788d7998951bcc92de4e3255e0b748c74af7bcac1cc558914ec9ed612738a4592fb0c97d8949c4b7325360e65ba449b8e838a6c39a4438a75ae25587030d6589121ee3ee66914ad2a2448e95523b25619c4a2a121f72748a553b23)
(br 125
(k 7 13 0x28a79a744eabc283274e95691060a568a61a12177299784252a44b04579c60a4c4c3425626f1e65d922073454aa48cec4aa0a7bd155e2bc93a7eb124f2f3dd863cc97aee128109112a48d14e642495d1502555454249292719d2a914ec8c4ce8a849099785152327425eec90894c4a220cef156ad11e19d5695488f717665149b88bba0a5502a5)
(br 107
(k 6 8 0x93d043053a6f21e69adc44922c91253889732a0426e8b28893aad2240a9449d8225ca74092722f3b1e681cdc81a9d1212740d3a6f11653a04e305)
(k 7 13 0x1e24eb4c204a54144153a711229561a062bd1f12acf2669ccbe468b12f33d1f918b128e069b14a206122bd0999a0642646bb15e20478c5d7643c950814a94b5315e3c61ecf618294dea314a4ab3c61ac6073b2464ee5a1e69dabd098b857c5c9fc0c3d8a55dccc3c63b235190910291a6d621ccbb4c45d9a6679471d064d4da679c242ed2937c9e5eef))))
(br 86
(br 107
(k 6 9 0x11747d2a9790342d7e8b17681a1c4c9164885dd3d2a29e950e260c94309592dd35a7cc4cb290874892513544c252e2672f47c98a570f216bf458388752948b89f8fd64c29523e1854a5b9e5a6ab)
(br 125
(k 7 10 0x2174124a94a444394628d0349e4aa528245caaa4b15479151232594abc91a5a94923a285dd4c3c8de91ca458cd448962f33264b0908726aaf3c92914a25481a8d3657c8cca5644d95f3511557a0651a951e21c9b2955731)
(k 7 11 0x8b19e9b21caf3047ca3a91cc4849224941bcb748ccb314d85d92e51b055f29122578b72951629458a6cde8f1765188ba1691d155e564a308b9192337a542564648cdeaf1060de791852aa598bc43c469aac2ae6a91c9d2226481c9451c75362acf152893a64256765dc5d5e1941e52258b4c28e9292bce12ef)))
(br 146
(br 56
(br 107
(k 7 9 0x1e681937511334293b610813265217f1740d07acd144c93a1e65641481a1d362bd035f89d60c74538e65585d91622cde654c8bb2bcab1365f9cd2b311f2525618284ec1cbfac95913a49d57059a90321e2fe06859cd9291)
(k 7 10 0x8f48cc914b2ed8281a1c2066f48e629b159a2a2a20576af15e43d0a12ccf81b0c5195615679324bf17f274890306f69a0643cd391cc4918bf28e071d4d84acecbb57bbc49d45578f361893cd55124ec94a430ce63ccc9479575948857d4c9bc0d351232bccabb3ce62fb))
(br 68
(k 7 11 0x5dc244b9164ea444cd0f45a065d847cc5a6a51038ea1223e629b2622a68f4892f4090b60abc40d4a182af29452d2f79a464e1368f21eab9884a89b97bce122ae3aef08f488af5054a26ca0a946487997eab23e82919389b2bc872fc32aec5293657bce622a68121c488954d92757bce12fb)
(k 7 12 0x295093cc399020ceaca4455cc6aa2c4a4a05e69b1270c33148afc4ed274894152cac2666257819caf8aa1e9b488f343d4a4b46543c9abce12ef17610260a5d865792343e121415da054a21230d5e812069d14aaca3d23070e6848ab528a7994859cc4d97eab98857a94416c3094092b11f37c1c69a165654b83c25824154120455a95350b240a6c4e8c3185030712b42d032eafd22d7)))
(br 152
(br 74
(k 7 12 0x9989b819e7150ca1ecbb789564dc3c2ee3e879e70913514b1f0cb238489b2c452d2c57afe161e452a6a554f3aca5630caf5fa3cac8bf3c9ccac97eab8abec0af43c57aee472932843d87590671d522a5478459bc2e8deaf2b2878f98fa94488459bcc21bcf22ec6f21e37a2d3629c8b2566f57c8de3071593c837a6a2eca4ca2571f16ba0c0ca5a570f08b9ac2ce624f1521245c2c44c3d56d7)
(k 6 10 0x12f40c43a5efb20685b5c6b8d753887206bf4d94b4bd4a6505bd05598a94a1418ad2d2f778874bdf640caf5fa3c34e1242d0f56484cbcbf6b845afdf6ab))
(k 7 11 0x730de8b25cbb34c5d9a684a244b8d337a129b2fc82915b590f20b4506787a4e919a833a054b2b0f18a899a172d0deacca4958f19dc555e22c6f22a81103296b90f2669725299a57156191f84c1c47d46244a38a83de56799355dc5c6090223c8148840a468b155792b45d1f0e64ae2aaf22ef7618f7252bb25a4895e15b7b97e919a94b0b141acc564e25a17f7182a44bb49e12fb))))))))
(br 130
(br 91
(br 92
(br 104
(k 7 13 0x24ef340a8c338e61ec7ba4e44a7c4fd1f43e8640e5eab388f70b7272268fa8c1ec7319e3e4d52d879e697aacba27d75083518674fc39b4d2d559764a912568fa264acf327cfa4ad071270d74b959e71f06b9792752e3f13b08792244adee2ad2b449964a970979da164d84fde6a30de97358699744bcc69726d1243c87c253f07395bdd4e85)
(br 83
(k 5 7 0x12b3dc3dc0c4ace68187375a2435e067b90f20e6f75a144050aa3)
(br 132
(k 4 6 0x79a1e8124a91081c9522d7102e9)
(br 62
(k 6 8 0x1cca29f107488d6a31a6969022568c975221e4812452183885cfc87a5e49eca51d2f4fd41b0cae0297)
(k 7 12 0xeb195029713b3ae0e6b90f4fcd33dc8a9121e41d014b841a572712f0f8984fe568fc9c4050a40a8c56d2e4ec3de61af2f29695c1da64042149797c4c25690a5d1225cf25b50b07758206bb2743c93a1f13081485014bcac4e8e24ae4280b4c20f4148501448974090aeb92878a1f394bc4eba46994628b2b4bc1c4493941d2f42c044e92e4fbae666f)))))
(br 104
(br 107
(k 6 7 0x217271364c9224944ae4a9155c3c3990b1165729e6e26492a4653031324f8488e69994843ce693a4556d3)
(br 82
(k 7 8 0xe949474a4b3d0ce41a64195564fd4b40e6e8928a4dd025149da9c37a251e2872744de2851373c53247c819e66f40a8c7b8771b51e515253991f41d1378897a26939741b6963985d1b60620c7393c955691)
(br 72
(k 7 12 0x27c87a06979e6ab0aea32164d91f97a0e23ef179a6487a064a5371a9374049ac121e0db2981c949ba3e21e7309a810da8f0f343c9bc0cdaab92c24878ab6992e34cee12f1f0f639a06bf51c4c27e764acb644d3617c4b8b68f202f17991397885a568197442ce640caf37929194bc18c57a1a5e7104f23e8697b04389e241d843882fce75d268819a68f20cba11f6f36c955727)
(k 6 9 0x55a244953e852c2428809e6a325e267d0e93cc79bdd2e404f35182abcc7d22d322c29744943494f324e87c4c79c250a9b))))
(br 116
(k 6 11 0x43d0308191d78a2d320aa9fa8c93a7479a1f0922d022136144a6c0e69d878449029d81885c3c9f97e87c0d16d709296c73404f1878939bcf18188151887a068121f013c516a5)
(br 128
(k 7 12 0x9fa8d0f0d33dc85ccd2242ce63cca34ce6e3cde31d12b5290b4ac586569126e78a6d3225cd34dcfb2725e5192e1f5a62944da56991f64e87c4c938ab8788b116ab69b5c92a4e4cd210df2711d398895287348c96de17d2f13a2050a979bc4c844c953a1cd22bf9b839a44a711238a2d5614e4c9168121445a45e2eb)
(k 7 10 0x22d033ac4d8d3528c175c1c8fa4e89a6e1bd0929c9ca2d024dd82d7102388eb40cb0c9d2247469a6687c4c9089d3887d4084ba049d48982eb838207292ba442ad1629cab4289495cab48893c74914e9c5af251225287d9f8a5245a621238a6c4f9467d1258487b95cfa915f85293e22d254e94f0313e4eb4daf19)))))
(br 116
(br 147
(br 82
(k 7 14 0x2645abc5012c2a8b442c299408b578941494fb2d60235da21f68f07d9cc7da8cde81146d18c91c4789d88f28cb615cf61cdf65d9bca18e6879454f6c2994087dc5c879dc8795e2bd1f2b8090f0c357994770e62d4ce4789523c9957cade20e68520c87a1c41a6e8f689542a70f42867c3c9f16a4ec04e62057640480a3c379a2cf518b92a64e9730134485bc4ce9b)
(br 64
(k 7 13 0x6b93651b3cbf17efb089338e63cc675783987b81b5c338f6af4e8fb25e79aed2e172f32ec5c95efb518970733dabcbb22615cbb7da8d366f15e6b93617ec28089b2bc9fa02d78e88babc4ad5e7306bc5caaad2acac32b579615d97cb489b256af2eeb30f2a9534dc7989babc5f5d93d6bd86129910f35d5e4b8a7abc9da4a735187325ca31434be1e6babd36d1)
(br 55
(k 7 10 0xa31629d254404b9428b920c5ca3d3a2ecd70f6af1061ecbe734c9133ed1910f3995f2b4a9541475b89867d2de65d8f323e56176732e5f66304fa14790f69d818ce2e5461e29925278a547da569d579c4578e65d823cd2f12c4819c53a2c41ee26f11c52a42497275129b)
(br 154
(k 6 8 0x23c23cc621cb951867425364253e8505a9a284a6d1e8920258901304f15a895a3c80abd864dc33ac61295)
(k 7 10 0x952143c52a25c9f23c33de247a6d0a691464f92b26d2a23d3a710714e95b1c4ada6d1e8913a47879224d711e1c53a9b5a88968842ac481aa68f8484a8cf4291e690e67d9a210a8f5a98c6b879578af2a69598ce6991cd1c4e9326888f28a389e29911ed1579724e40e68f0e6834c9194a9544e9395455e71b584391e41a6496a546795e4acd18798c4e8fb11f2b256f3579c6b25d)))))
(br 133
(br 82
(k 6 11 0x4dc813c43464a3c63b4b04ad4f4e516f18ecfc8e94f2f8731946922c8499d1e1e268c74bb6788123ad14055f330d18c847b464b030f13463a0af22e9e814048488b55b464a1419dbc6570f)
(k 7 11 0x2e4406671335c267098c8b929260842a3da30992860c24d11e2998ed1c226a7a3c4abc545579456b93f2bd720e64fa14890e62ed6295182215a32545e133504dcfe3a0d2a2a2cd15789fc74b6a3a1065da2e8aaf12e57ae66608b5fb5e0624a94b5cb90d1a1c761e27e4fe6e2a6bb99c64a1a9228caf9bc74799ae5766e23cbf2be8e1a34987c961281))
(br 77
(k 7 10 0x4ba3b3f2ec78cacfb233071096792e17278c055f1309dd7c84d1c558d740cfe3289c0c1b4811bd2e294ce2a6850b538a3ca99e2a5097a188b47a04864242c613250a8c96a6346531340e8e3c45790a39c4c45cad9e4a48ebc5770f)
(k 7 11 0x4ade226e8913268a0696af13a559e25cc3c13b254a5ae29d73031f61e2c335cb98b8970d75399e224d1b7a12af08357895abcc7331af0389cd43ed760a340c748ec244a92ec313a1f67325d02af11e4ac57ce50268a942a6818494a57aee6608f090973393779b0c9f92e4f93f4eb5c4093768a960719))))
(br 131
(br 105
(br 92
(k 6 11 0x4a92ed722f3925a12f2b2ea723d8e225680ccc8ca2f3942d9c216564cc6f3ae022748525dae4906f3450b0f2664d9334e61621656245014743db5e960e4630ee4b974a5242214e2809bdd725)
(k 7 13 0x5845da647107d9c8e31907195b440e2d1a28d194c74488af80845c64d1a2891948d140423e9657ce48093c2bc8f408ba404de97968d112a2bda3292028f8a84a9a3298792b11e57c0457b45e3131a24952a12e5da544bc044a89594c545dc3d0211692c7c970f6af43cb5a8e95896a5438c9501a59bd3ad70f1099a1c879bce220533494a87115e4b8c11c4de9d9285788537a7437bc602eb))
(br 140
(k 6 11 0x1473ec4ec87150d790aec11668abcb98585dabcc32e5f73f1222724fd0b475c8b1ced4a30c7d88585ae52e0b14794a8092313139404de4e54ac345840ce49c93e809bd5e2bd7733)
(br 133
(br 82
(k 6 12 0xcf10f3f19e1946947835cec874f9494949f4e55540666272b99fa8c405e2bb242789618086bd2c6bd85a20d74b92abc5c8f1405255793eeb)
(k 7 13 0x972e42e68aaf35c80a4aeb1ae485d6474d72964e9e2af12178bae02244d711e78abda235c4793aaf13aeb9288f27d3f13eeb12d92a5c92abd734702569268a033347447ae5464946ba3b0125a1f67eb94b97628a494ec4b6768ec043eae447696d129618e672557899243012e4a49214e6a7251214760292afdd681))
(k 7 13 0x1e32b1a2618b95396ca31599588ea436b5669652d3b21f2b78abc29d02ac857ae672274b92050a15f2143de2eb0e22ed0221e8110243cdef107d338f637902102bb4c8f138d252a1772d2bcb69773f113a9c3c4085dcfe52eb928af1d63ad175321e8f27e75a1e9d11f9da2621f2b1172175bc60227e37a5caf0de51e4aeb0de61c3d729b))))
(br 121
(br 140
(k 7 13 0x7da5f1510940aec3786f47d3626d4626d5e5d84d95ed7908618cf3eabe565054515f2b7d837d949f14a596d6a368c9c4ad5d30e4e25e9bc254508f27c9795c9da2f70de1c423a145c9434894b254799e13a6f0a55ca7c4583d916714eb3daf03)
(br 104
(br 147
(k 7 10 0x6f10b3ca3e4b0304da14913b8b94f84890c92a565b47bdc20c8f8587723d324f895a6e92a455615692a44854d99c09b92b3c4d9bd022268fa449b7886f27d720711ea761e6171f27685937250b9244aefb47a8c7890221572224479f47ba0444903252153697)
(k 6 10 0x1726bc0c898b94b8a39f8c37b91f44e1f351721032547d2e7888fa5c19c8b8fbc61e0855ca5c95a3ef17b89ba7e426b623def2581a6c7888f4fd464961e10b097b84253b47c96070b))
(br 128
(br 147
(br 77
(k 6 9 0x9125cbb16a51976550be2953e4785cd1d1f2ecde67089378895aa74479e2618479c56a3c42da3d32f707d479025c84aad42692a991f5e2af)
(k 7 11 0x95419541a5f68f1d63e986f12e415e815a9867da7e214ab7c9044e93e14a9f1325aa3dee11e408855c98d2e106388691c51e1f5722646f12ab540d841c4824abc55f2b14a4e8917d986244a325cfa23cf10e29d4c9dc7d8c32bce225c4ba3cb91d661a74c689))
(k 7 10 0x15e7bb0cd70b94b95f1316a61a4aeb09d3c55e7b92b44c3ba7227d0a78d0dd671090cbd5e05cd1d5f2b22a5aa4b2f7592b3ed1508b78c742d52e3c5771f9f89bbad1f045cfde31d7ba6c8e8d711313476964852b14b1d9f91d0f12053321495d70b))
(br 125
(k 6 8 0x5da6c3891548536424af85a542bc9b15ec39089ba970b1769b84c9426e4a216972be42b9162609372c2811c4c14492f112244e29d177372ae4a25caf26a92c245852e5852557c857327)
(k 7 11 0x78abc578af4dc3c848af959090c638abe4aeb0eb878fa25d86274af92a13270ce2e8e22bc97408eb22a8fa6c4ca12589096088130513279e840bac25caf32c2c75840abe4e81a6c57a4e15e811364893eab0ee42a4e9d759511369d819c64a3ad0315e10a38c95d681cd412f2581857c95d70b1413e98625c9d2be4a10b2584c9d72d7)))))
(br 96
(br 104
(br 161
(k 7 10 0xd724427c915589135e5247c48ca434d1243c69c7d22ab06395857cad0338a3c975912b4892b478af15e8f859293d884a6687a0627c38a0292a3e4e9155d1c1cc9722687d64319a7094489727d0a3dd3b49455c3d2335047c7425d570f43887c4c4b9352243dae0d74b21e93cac474d7a5c2d5e81)
(k 7 9 0xc344c4ae1e8998c428f740d23192565192b47895a4481a3d572711e07384a14919a88f28c47546af40c2c1cd22424914788fa268488f93a4556d30917d83392e91558971ae8105f44d02918c848aac2450225d57131ee4555f2b9a92544c40925479132272755a444bb5da72f))
(br 128
(k 7 10 0x264af119489744f92aac8c348cd428e4e6f2161331349d224650b4d489844ad64f615784ac9c6f1224acd5868f095c9d8643c9f75869b5c4fbac30cd248cd430cc63ac47b0ce23ac3db5da75925887d644d0d36b9873d2e87b11923a8993b0c28e4e69a5eeb37a74898d344850d3e8521e4fa5e8975849eb25666a89618459f7470878f647a264e4e443d1f44c95a75908f61cd522ab)
(k 7 11 0x1d61ec6f9386f0de99698831ec8998c3396ad3a1884b4d12d708f449472b257cac9138895a44af85834cb0c2e126512a4f8574892b1431eda6959d6774e9c5af25023e4f4748857aec2e902919789f244892065152e650849952e40d4e8124e6987b2d73d81a75af19)))
(br 146
(br 71
(br 128
(k 7 11 0xaf4cd0f2163ecb3c2e662e51f69cec6992b859ef1d09b4e95e54c7b95e3dd365f958adb4456ea695cb49d12aaf858619a48ba452d039975225c94a9d22e5289598d7252d36f70814d4e220536af7d8ab265350d15c9744d9bda727)
(br 104
(k 7 12 0x13349c55c3c2e61e7b8b0ad32d2bc8cac226c635cbde4f2b15e7b8af9d95143e3a4742be3b4b2b6f715ba38398f4859a95352c3e1242484d6cab93c2c15e690ab2ea464e07237c3e1224495a1e855c86f8e848ced1d1214b6768ea130b3dca99730f1534da56859572752b4c34c8524e6d4887b9a6b9159295ee69c9e561a6b949e1e204b7a963b03)
(k 7 12 0x2bd2723a49e56f709161a128ec0c2bc95a6a71488af0e6544e2919388315138a4606107272bc711a68188393a1f4124e85a3269986911194ae6681828a4484a0e4e87ac5731311944e664649b819ee4647b93a9f17e81a464e1230923217e449518ca4626466133323285a6af70b9849617cc9e8e2324dc0cf72824866e42d4728ef7b0c9e56fb)))
(br 81
(br 92
(k 6 9 0x555390b1699bcaf4743b95e910f72bd224f89127e8efb23e4cd278989f858f749d0b40eaa5d481d763ad113b26e3e27caf8590b759190de57a6df701)
(k 7 10 0x5123a8109d899298e9c4174694a893a8e958c873274e2910ca4d85da043eac44d9d6710713b93e254715fa468e207133ac93937370bf48a76aafb11f2fe4e75885cb51d21615e9b7dc9c26e5e5797eeb9b842c9a3ece2af4748589b2444da95f72725e85a4eeb4ec048590940e6e44d092169988181c7652d1))
(k 7 11 0x672ec588e2d724ed11363892742c75a06939c5ae3acf71ee9b1d70b06f33c9e0240da2731623ec1be06d7388818e6910df1d68ca4859a622452c2c7595e6bb4e021746f38a747594b578891af611d67da5f013447193893c7c6892b345af0f12a4acd16babc35d167595ebf8590111642d5ed717e1ee4d80881935a2910de1bcaf7d86f6baed3681)))
(br 151
(br 81
(k 6 9 0xb9176fb03e91691898939c4b92edf71928e4093247cfb10313276b948b44939277d9151733313a5c95ba884da66a6275f32789893cf4939dc2055e2b61ced6a9c4cde9b26a93afdd701)
(k 7 10 0x90922255275dbec3ace65d936176816992722610f5da052ad39eb5c13669cacce47c4d9a67d8d38fa3c819ee69a4e89a052249c49cde40b4daed111d3ae963dc879ee8f26e3ad0fa9a05362865fbad131f226ea68f2c21ceaa3e53f9ea764f01))
(k 6 9 0x4ec8f2bc123134588f204fa23caf5cc641365f9a55b4664e116770af93a6cad95b48893a171734afc3494a5c94e458af3ec662701))))))))
(br 138
(br 120
(br 131
(br 140
(k 5 7 0x98c2c26e522bcd315ed10bf99a2e17131133e88b2966612e579f58615ebf15e87c4da33b)
(k 7 12 0x98bcd132023e96a45bac6790f8f9773b02fe668b10145c3e26116ad75adca394a3ac45c4d3b05dabcba2654a2eceb64cc52a15e514fa14a9515f4545d242dc52d5e5fa2e8a22d2b315691314b9d8ad89abc4597e1c4834fbada30b025c4daecaf4a96f3185852e630f10b99ab626ef043a652a569364ad5e0fa80dac56a034b0af569a3290fa57c2e262831f0ad19abdd6d3))
(k 6 11 0x1d70113b3ad2a4863e898af2149126c7595e7115e47dd6959a91f44ceb5ba32226972bc518af899664ef3))
(br 85
(br 121
(k 6 9 0x49c26d2e49d2f25f2544d1f75b5c25f0981889a25190f2ad25a9b0ba40b5d2eef04aa6d4b4b89b2de4e4750926cc38184dc7c4dcbdd701)
(br 91
(k 7 9 0x4d881afd2325206849ae43c44d2f0b147476130377a2440d22244f96b89706184c0ddead0aaa4a899082ec0c22cbaeb97840d538489993d172f8988b25a40ceb9291347d1618612915fc041ae792fe568991d49cd30a54592e48c4e022127910948afc5fc4e06d1)
(k 7 13 0x8593677a5c3ed2268a03271df0f0f245a130314ad30ef8b891688d342d19458ef34c25afb4264e226977790169d648091349c9b7d90b75d1c43e164d9de69a964a40d0120680d1c244eb80974245a222e02a597ab4464d381861c644f92511f134bc9df62442462621e1289212ad778891de899a68730c939de8ca4602c1)))
(br 71
(br 128
(br 169
(k 6 10 0x424c307dbbe1226d864e49b89a5c13645c6626a312a26d8614132516b715a608b597cd46194e6084329d171989c3c44e5e4ac84a6c1f4b596a122d536a37992b60c9cac9079891f41e12d3)
(k 7 13 0x26c3bcb745e663cc26ddf0397c2452da695941305f652caf16a58df63ee96a379c9c15e60c9cd35aa322dcd314657c9e8215ef39a8939ccaf4ac8192e5193557a6c5ba6a28e328b97c4c5b884bbc9b08b4ee33135184d4b729a92c651660cec8cb0c5b8254bfa6cee3309819093064e2329aa4f130ef26e4afb57889a3b2b0b7dae268b22644ed69b23e92ceda737))
(br 125
(br 121
(k 6 9 0x568fb1321677a5c9d892a4298c2e96af0712b490dbc98a4a56c2d5e52c51d35899df63091568faa31024f559b794b85abec327)
(br 131
(k 5 6 0x92c0c424af9994940e771914a5552b23298b255f0b)
(k 7 12 0x3bd1930caf1194893d15b592589528cc3378af64c9c4f4a3cad2a4495a51da2524d18593d22457ab5de13349e829da04849861de239d6274715ec98cd5c19e06578aba073b4ac99d1e3228c99cc422eaa64a8f1305f96349a3c24958ad1c592af858a0c4c26e6226c60ab6275513630627477789112bb0cb509121aa85fd865664abcaaa5618c0fb613c92a589cc48a8e8e64b064f25)))
(br 119
(k 7 10 0x12779c2493a62af057bcd121253ed060e16260a827d56c4c30606698f314f13579ec84a0e79a0615a51cb49925a2042da44b1a092f0b7478c9f438ad6269b23a26c1f696af989494c479c642324da8e8f25848174f257929183254c5334b9f460ad6270b)
(k 7 11 0x2dc568af92c9c12cad5b845c4cc342633030d31622dd7f279587d2fc4256e4c509858a569c944de9a9c90992c6606d112e22c7d07d89a5e164ec92a630b5789b27719878ad4945f93d898259f4f2b703dc4ca521c9b9e91367b4c459474d885254671379e88b424c1899f44d96ebf9dc660707))))
(br 64
(br 128
(br 155
(k 6 11 0x283271d65d95e77cbc7597645857c4d3b8c9de475a707069ad491cbd258482bd171934e26464d39d85a9df2f8ea4ea304d9d6bf4884d94a6f136bf4591d49d13103978914257f3b1095fbad46b7)
(k 7 11 0x5fa54cf272267599256d55939df2f22649e4a233234ec4247591c9c93c4c93bae5ea3226759134ee32779333ada70712e4251325eeb9a8bb8c84b92a519bc51b3e4e28c5192e4dc9ddef314634c97a46a38492f2fe4e25e5fc9c45c3e2643d2f19248afdd6b7))
(br 104
(k 6 9 0x34c5fade262130b0bf6ba12b7929391465fc96330310b57bec9d851a0df628c51afd6e06751bac44ec2a5abe1625c43d3220caf51bada707)
(br 140
(k 7 11 0x97aec60c4c28cc13e92584c2c44c84afd6e424bf51c0c9f95e648bf3be8e4fc89bbc4ad2a51abc4b9464a8efa984ad4d5f5760bec84825cfa37a6e261469b9f489ca60612b454a5f635d138589728c60abc1826f3e8a35fc0e770713657853a8c9719caf4a88b0de44d2777a8c3bd2a9712a518411745590abcfa2ed2707d2558622e270f1823883ece5463ec8b2eabea6f3)
(br 146
(k 7 11 0x43caf1ae22d7f0327e3255efb095224bf26c579c5f72708b818716b90f0fb0325a22d1238bae0eb70d74259e136fb14b9da262547175845e8290a5471a2c1d5e038a2e8a25522eb1460e34583abd095fc2c8581f6970b83895798a0bee4e27b0342c9b6b85ba5ca317e7910b83912c12b20fa44d2e8241c9b94abe2642cd712a44d1c44bce12ef)
(k 6 9 0x42576ef1dec120677adc14b4bc4caf77bcc1ae8b25d6e295a677c1c42df6778ef97842d3510b57d4e92fb212ef798aca8287b4cef0973acaf8590f69d260e95)))))
(br 57
(br 91
(k 6 9 0x122f91098cc0c40e4a244fa1d6a744b5c26e260f27d2244648984a6e062324652e464f27d22616ef06b9e4bf95a26146bf81b448992b99a4e117134c509048afcae53cee0627da64bc48afdd701)
(br 96
(k 7 12 0x326569512b4ab4c5191369b4469a168c9a30316a2559242513326321ac51aee4e1769f69c041bc89345324b93e4f52515f574a87d4045367a95122d15189f12591992af8589087264a55298cbec48d3d3e8534f52a80912202232a384ccd7608cd1d470917680a4e99a46af28f137d8952248987d51c6616ef)
(k 7 11 0x22444c2c27cbb3252a9b0af858af939c419e4e4c50969c04295a680a06d10e24c5014a912ef192938912ed0177cbc40e3268a024c51913146612ef10a48a3277c065e1f440536c91e47da172d1de68a167da02af10b3bc5fc6522589a22071980c264aa3)))
(k 7 12 0x20efb04daecc94c8a316eeb2167dabd232510b1225dbbe4a2fcb542c5dbbc48c660e3bc4bc65820eb5fa4444dde975b9f43264a46432536fb518fb29eef1f71960947262c942c61a2719176ef83a546090b465355189388369d1d3212f0754dafe06915bb44041a44975dccc3d92e4dc4c44d6f0b778af1363255f2541df6ad))))))
(br 146
(br 128
(br 92
(br 91
(k 7 11 0x959cd561d536f71ee25e47c737b915124092d25b2125e6b11d959d6f73ea5c42ceb27f199088cccc8cc265e23b1923b417ba142c8939d622919429bcd224e75a072f3dca29d0309f43aa449d4f89b13668d6e3e0859dc0c83bae5ea3)
(br 105
(k 6 8 0x1368726275a8221f41aca542566a1a327103299a33b2e883a54de8f0611bc45d2349d5e8fa56faa3)
(br 77
(k 7 9 0x4b8972bd2a245eef311d295ee8f03d9bd3ae909196e1e819d63a48fd64a0a333520487c8d2e3ac81d651d23b412128ec65ee8505184a3a2543a9463e1a4851f6754781ce5e751f68fa0e95378379d55ea3)
(k 7 12 0x12f11ef70fb40d1e9d2bc23ca7818ab3edee8524e2bd2f9d881ced277da8c2152e518850e64ba3ca38489511984a147491e9d0d22753ea314690abc8f0b2123ed464ad5e1471f75847d2c8fa8c27d46eb256af8582e92f3dd0a97274950ee95ba43ed129592f3dda28f0eb42cee1d72f68a8e4e10a49d2a972424aabc9592b79bdc93a76859277da8e3263))))
(br 85
(br 91
(k 6 11 0x9d10949dee213032067b93384c9d7e91073879ee027a265e7313d4ecee061ee852764ea524e8788493a42afe064adee9b21e43d1669b5c21e5d9790f7b89d0e69105199a2d7eeb)
(br 82
(k 5 7 0x1e695bdc93a1e16a6722d1f0b07721d0a16af747a6c16b0927606ef)
(br 64
(k 6 8 0x11d21625ddf091363ae3e4fd031594abac4b96b272f82fa5ddef304bb0cb53de4e40c4dbde3a2248c936f72d6128f)
(br 154
(k 6 10 0x608da4893a2452a1d72f24e75bed0b55093a3d222744752747a44ea4a92735ceb15b1d42d043de3a43c44c852f133adbde13191ae758890ce69a6e621648984a3ab5)
(k 7 12 0x35ceb49cef34c4e885504b53dc9d9389d779a63048f06781a1e224857ba6c23e1222582ef1123dd5ad30609a67ba447a4e90f23eb08d33dd37554291d5a9c497590593acd717e9b428694252a3dc49e32bf4887111e3ade6951e647bdc87ba447afc9649c42d1669b5c79bac2b4f3968eb0da77c9e821ef278ca44bb47)))))
(br 78
(br 142
(k 7 11 0x146749ee591c4459a481a047b9d2214b75f8ad936f716ebf8c9143acde0f337a473f4d96e1d73f13703aa8c33ac399c424e671eca228cb238a6d6a26cf38ccbc24685abceb28e122dce91de5bafca39994b18c42a5e9b34caec65ee3dc5bafc4527a7bc664f37)
(br 132
(k 7 13 0x17e6912e2fe167796f2d46448d03238a326ebf859de3dc42a8d3626d072fc8191c7b2256e5105182be6eada6cfb7b9643597e3edee89102958c84494415e5951a056b351023dcbf349533bca224e778ef051338f69b97a243ce4e77a056b59)
(br 117
(k 6 10 0x28a144d96e8125e4bdee892aa4a93341d0a7116e2645d17e7badd123a8a092faca242fed2714292a6926a2e9074a9ee2bd4641d0b5f8a33dcbf5ba44214a34d8839ef0f107979bd6ea5)
(br 147
(k 7 10 0x2043b8699dcf6d70de389029b26a408de214956b84b2046f5786f2bcbf1194aa3d866909b4a82ea3ca32dd7e204b72325d9791945dee2545b916b29108977822606959bd6e3dce9102a34d8a33de32a5)
(k 7 10 0x2864a96a7121e23e069b2664649b8184b52a691072172da58a39ca455e266b71deaf2325b9074da8c484e928d6e11ea34dc0d4b3b1e66994b3a4bf4f6063a481afe164cc7793638abc9734c3a4bf25a7b039d88fa0ed317e34e0f3343c3449b2fc969ec0eb2d7)))))
(br 71
(br 169
(k 7 13 0x42d472d08392f0ba590b999a73126687b0c1defb16f3992f0b998fb26c20e8f92c7326d2eef14612c7326d2f0ba587492a43c2e1e42c911cc9b2168769c2468946232d1489191bc994d8976192f5a8f321f2b42e5a1a30b6093b26c4aa4274c2e1223e9092b0b24451a6da727)
(br 155
(k 7 11 0xc32628e90b4cc4d93585d5e12a3074c26164acfb05acd6130ba5884a3b0b99abc98a3a12b3b12b0b84b4c3ee6a34e3af710b304d39d90b26e62232a52dc8c96b351ee3dca25ad66130306796e7634caf2828ebde562fc81a8c4765679a06f74d89ac246092a7b8ad26d471f7d868cd4bf3a61727)
(k 7 12 0x26c968c399a066990b0bf85ccc1c5f72157cec30c5f84b324ea4aabc853492d2144dad4fa55442d05192172d488852b697ad54b2721604d4d9defb3cc5ac0e5e09785a3e465f7211a649d0b34d2aef16e8c9595ac0e7709)))
(br 155
(br 57
(k 7 12 0x10935d0324e4d9a72116a449a2873dc578eb2bd094490b212ef34ca60df1f42536951de3ad0320684a54f74dcbc679de9792f3b9273be7a24eaf9597ee9011e5e89538e921c914f864a247d4c8894ad2d2469a86327eb2b51bcc90c984a4f194ab0447e42979d224481a6d7eb715e25a81a6e6242e4e2324d9d43ead61212abf7590927642537030a99bd365fbae5e3bc27e4e771091f4de57a6df6a3)
(k 7 11 0x10919c9388ea1536f70ce5b97e216995a9093dd0aeb12796899294ce2644a99c64a324da144aad612bb0a58c8bf8596e2dc854da2c2073b07d5aa1c0df03919ee9b84a3a424f73ee4e26d2f1f62ed03979bc48a1297afdd6a312a748ef42d2726d323ac859de4d9853949d46af))
(k 7 10 0x13f4b487b0c3a5764cd0f45b5c4392a5197e0debb2d65e9f8bf3a52f96c9c2de5e42d7e4bc872561eeb099be8eb2ee5e2650e13b4fd2f4dda52d748731d66714e33aec969e63be0e974a8b524e8f9df7d2ca21527238eb3989b918ef5acbd4709))))))
(br 116
(br 129
(br 92
(k 5 8 0x23d3d2b13a7112e4eadc1e687a052e21c87a42612047b8c3414293a9b)
(br 82
(k 6 11 0x26c32adc2dc9ba08ef116b79b8ef26cb7559448790f13a9b146b7a0a0428d4d2629ddf51e23c6f08137869478be1495f2cd14ab4d86d28d6ed1)
(k 7 12 0x77ce50f21e4ac56e530f898812dd5944e8a2dd2321f290ceab98a6c389454a53656419d37459591910255a6de6c31594c5324ad2a42d3e09716e8b328b73c90b26d6a6913626cc331948b522c790991de9716e8b1e65265085338f242d167327e81a28811c442e4e1c497450bf8596e1bd362b2659e826edf415664e694eb5c0dea293f55a6de648caca6b3709b91a75af09)))
(br 125
(k 7 11 0x3bc5cc9c1e721528c3256afa28a39e6a514a14a51304a39ee81a0d164f1915e51e6612b7bae44094aafa282e68f33988f314a5ccac5ca7c4493651656af28abf93c2c9693599a4e46477c9cf7a382e52e5bd5f2779c4c2de732fe160e6b1306327784b947310a33aac5364dc44936a3a057621677d2c1474733cbb4dcfc5cc9de709)
(br 123
(br 133
(k 7 10 0x137253130cf49d364acf357d14a29459088b409a2a5121524d1478ab232734f9438793726f3579c24a29452acc2274971168f1370f26a8babcbf40840912872bd831d0975885198421f4f4b94d0214647d062e141a1a6c87d3e422bc8516e16f4f29a5e56b9)
(k 7 10 0x79a6cb74744645cadc8e8b987a6e462ac68ab6631565cadc346b63448150e1e2e6462e64e9b79c2468a564a52715735389452572911eab8c8a29a2a52e56e48d1d2ac48682b928291a3b4511e8ea1e95ca53713))
(br 132
(k 7 10 0x13720426d46579ae87c4c8c97e4d8613048157881102af6ba3a06533cdca9a8a815d81ce86ab11e206875387c2c329a25c8b742cef4b8ef42d5e15e4ba6c25d37239f97622caf26c811a2579369d16a428974daac4dae61e5642da162d48528d368f16226da29d4dc3290ba79694dae64ef3)
(k 7 10 0x2049d09d5baac3393a15667276b6679769b0a547834d0502af16e27440abd36b923a529392ed1d578af25c4bc65ae26ca5157314761e2bc2e4f226cd1136974e89d2e430a055f271274c54a5cc3de70b)))))
(br 124
(br 119
(k 7 11 0x1a6d713b52d3a559f6274af2ede72727628a98abe670715e1a58228f07097609968a304af1e460996520f6a33ed39474d74e864a8ec11a6224ada58af305f64da3c489829d1a652aae4f130732168e64857d1d121ccab308b70bf3991f470fac9488ad1f4a3927798d36b97665588d716a1cccb470ca2c2491f65939b245a9a67d8656b883a3c73649f42bdf65dab58309)
(br 105
(k 7 11 0x4a89932c8c57a46528de2ed83170de4fc0c4ac9e9094cd27b09965e4ad5f1308fada520f28fb78579ac52bac28d5e8e835a65af6f3de2e09b47bdc3cc74d78486f2bc28cca5aca428cde106a357a74ab89b443250e26d9e21cd726c6b8b14d996520d137a943799e9b29652e7295a3aaf038a5f332676f3787157b5d3a52c8712222d2b3ec4ca5a56af29643a6d1f07)
(br 91
(k 6 11 0x3ac7b9e6d10f2156798487913abf6bc0c26d2e998d781c1c4bd326897e2144cceb459827b996522665fa2d1e40ceb424c109e5fa2c48bdd56484910d7428f3116d7329c53b13)
(br 77
(k 7 11 0x10af348c47dd679a46d126e3265e176b1a3bec1ee51b45e63cc9bb25477dc9c5d89d27cbf6b8a2a2cb516b0968c0c578c9848489e69d1e664c24af758a51bcc9818752443ce8ad17b8f72bc9592257caf79a764f131134791d4e88f4b95e5d9292de8f0bf25e35e966fb7a760707)
(k 7 11 0xa2bdc758793049d6bc0c3049d32606485450bec117e9d759457bc4c3cda23cc4ed1cc97d9532566b848a75e656d64518af182fb478891d6d14ed1c47b26263ccbb1691e695cb6b2d105d1d66f4eb5c6bb246b9ee23c479bd823457d4e99303156428798489ce8e790a36095ec9a286b8398f637b5ccb7d4ec4ce327)))))
(br 119
(br 88
(k 6 9 0x339d44090324f4743d1e7d023a151e11e2fa7d5628eab8cab434eb29a89b5d89b34cbba38bb42e1e26de626d31465ae65)
(br 96
(k 7 9 0xf6d71a657d1c2b27d478e6c90ca12e7d64919195ae6b10b6b90b8786512ead64a1c20e32a325a9f68e10e6556a8c948815d90b8789aab2656b83eeb32d0bb40c64408e6b5a38b513b33a1ca5a16d71029127642ca6584ca3ed0b8c9cd9295)
(k 7 11 0x3c9465f87928f3721e79aad12096d1d465b9cc5baacc3310a18ce594652a474bb3cd1228c51d46bb0734ab24d7089acbcec28117e8c83ca3cab568479132fd6e510a2156b723cf359448c91464a8954d9125f9cc1f60e44a3c3cc87a06b744aae623ccac8ce5fa33470d342d1ec90f3aca245594794ab6c291)))
(br 104
(br 121
(k 7 11 0x42a8c81a2c27ca39a8f728d4a2448b23ca340851a448799e8b27c7b84fa58a1d3d3b81a4e8f1cc2ca589d8794b42dee42cf749d462745ca1e970d248a8c5ca7dd66305c9032f7592f8189721e81a2d6211e9d22c8511eb521e2074356d1e977b89123296a048551a6c5c95635848aacb93c842ae54623c3cae5eeb7)
(k 7 12 0x4d52944d232530b1a644d6e18cb711ed33d83695f234d8519829d0e626c730f2afae857146af9acdc0967947ae61747039d26165c90b2164dad6530f1464dca37b8f7878ad4d83c922a307955ab447c6f27e8e6ba1e856989d1ee9f2b420c8517e81a3a3aa385bac42c6797f236b85b9e4608d326d1e51ad43c9455189d5fc663b03))
(br 125
(br 77
(k 6 10 0x814a8b132a64328dea312258ab4478914a88ca457e26a6120447d2e4797e91518652645d87d2e4eaa30bb32ab563470478e6bf3e95a244814ab2425e8e5894620576484b113a5794747a8e4ef3)
(k 7 11 0x13b4bc518851cdee28e4e5dd1cf30518b51951e5fd268e173472ede6544c112ab11465887d60d9451e4ef3176c98c8f72fcc90ca5ca8c5888f48ab45c8b951976f39a98c28cca17f355682e5469f097899194d546589ee8f13548afe8e13e57c9de62b5130fb210e64fa54a32fd930b))
(br 107
(k 7 11 0x21e5fa54ad0408c2954c95a9b132568ad2529560b4c649820c2ab56c2c1e4bf3995a2749f5cadc1334f2b4bf859a6264ad4d82e53e7912256afd6f0304dcfd2e52d5e42c4dabe4e12a9b2dca7c2dd616e4d92a812745bae606f3)
(k 7 11 0x42d1d0ab2063b0309b2dc8f0b756afc246fa5b8ad5fbae8e0b794c0d928788596e484812c4cb7d24f1979c4c489022ecc9908a388164cbea621f5327ea3a5cbb798810bb97d64c98184dd4c40aec4ede68ec0e3225c51cfca5c3c4be2628c489e4bf9d937030894093a28c7993e879e572eb5b891b3c8e9925dcbc8ea525cbada707))))))))
(br 142
(br 116
(br 82
(br 120
(k 7 11 0x11e9b2dc1b5322dd2b18645a6d024ac9b34c047b93b5195e3dcaf4fc51d6c7ba7e57d153228c4088f34abda21dc7b8ce0d23c9de7e5f26612cad7ba3c19502348f2af06527e83348a33ccf2cf45c2c5b8b91175b8588526dde45cd13cd338c89b464a0a66ef8985d8f33da648714e8526e870f)
(k 7 12 0x2436f13ad10a2a6432c5e4222ca36894115e98ccddf0b0a328abb2148f85865909272ed1914539a4e5dbbd0228da30914e8589b1170b297095190b578d12e61e1de815dc1c8ca1e4d4b74662614e95847946274511991a2622e1737a09374ac30d371390bdc7b89b4ae4e3dca306bc2e821332716e77cceaa9d2aede282aaccc5d8bb99bbcb749e6f01))
(br 154
(k 7 10 0x57a053723cab137918812ac5050ab91465dcdde7091134ba667b85fa8c892b453927a0a166e109a0a157226c8ba667b9168578c041de614b916051bbd03092265691340a2e8a10aa349c4098250516f79b853cf2a30a7a16121de853ca5caf5c89b1a22ba6545abc28cf73087ba7e9b45a15e30b)
(br 66
(k 7 12 0x26c87c9c4064e2edde6f1278093f2ee0e3ccf187884a1ef344dde3bcbf23c4d88cce52e5f08f2fd464b91622cbb25cbf6b8590f44c80c9c89c64a0939b2a8aaac2dee8120e26e2641cf79582e61f13778971ae990efa2c2617472123c61e4064e8c9370732f8bf45d145192eb909b4c93f21d16f18592709daaa1733097274a75c8a778c3ddf23)
(br 162
(k 7 10 0x1192dc79943466470903bcc29b51834632779955e08b40a6cef2dc5b9134d9de754b8579de815dc1c849214c8750f14da2e460d29f97e8b0ca78a656e4245195e9915e5fa2c3be12459d45b94625e124c8a345995030b)
(k 7 11 0xb71167984da0444cef50d5e9928e3796e9d78c3c2dda226cb79088b25cbb24268a761f070812dc5bbc532083205e2af68856902f73cc17d02f145c2c9b84bb5c68a6d5a1bc6bb044db453a22c84a8cbb09b94a5c4bc0484bbc4593626d86f7409370c26090f68ab44d88b518ef1ef294ba048790193a660e6b72029b4590768a76aa75)))))
(br 128
(br 120
(k 7 11 0x2450e51a9428d4a1d6a7428a33dc1acf79fa16484f7998a717f3381a169ab70d630dee26cb722ea33dc4d8fa28da29907b9b4771ad221f48b30ab54a1166195e564fa22c7d4d9c56a04d97cd72144c4e94b45a8c8c94b5464e5053f5b9414dbdd0af3)
(br 155
(br 66
(k 7 12 0x274ab12f5186b29dd620577211354fcf342d461cd762dd3517f0b75883a1caba8da70927a1465fade9a2dca32b6873313e4787cd6521a1921212a379c9c4782d66aeb978a089b5acd42ad6b27465e6f7)
(k 7 9 0xc125aad1465b881274e22250734583551275b92d798146d1aaa758224e8f56cd47991942c96a66ef5196e2ec51c2c5dbbc1cd46b71e7274c851c9c7b916ab56a9450dd62972f838bb136f728c8b79840bcca593677cbd3211e9d0c685a4e891f582b5))
(br 92
(k 6 10 0x3ccb706f186dea3030dbd46a51274cc35c252e25e6b137072de0612f8cc254641da625f197b81a6b799d54438d3518f37bd04206f335a265184d52f099789ebcd2f7bc66de85)
(br 85
(k 6 10 0x2168735136a1a9469913a184790f0347c47c4d2f9ab0490899c0d7e47deea1829cd1aac0e5eb725e93a2640cd6294244c39a9c447a6c8faddeef3)
(k 7 11 0x48c26e46f328cb709ec0cf7799465ba944cd6e79840cf368987553a8eb26c40e7af313d81c1d6a71107859de1bd6e25e631e6839c56a9912f68853916618909d5a3554666a565351bc699076186f75d54448c338cf56ac123241e821e683d043cd2f9ac66da2074120e4266b199e8990b775a9c818f341e7e9993397a2eaa85)))))
(br 120
(k 7 11 0x2b4b716f032325b837a148ca94246f742847bdd4af310342add7214657d0c48add5b1320685844e1e81ae56e0fa8590b39061899462067d9ed0d5aef052a6c3eb4e2681845858a306f89d145189128caf15f4389a955a14b0b40c489325690f52c4d6e4849a9e48191f85a8c758b587c4de6d1)
(br 124
(k 7 10 0x83c8483cdc266ef16e69c4ca595e69c1e6e94cc4608eb328a7a675510ab7948852dc48a9556ad0f243c2de5303aa860c9cd3133032065b8a5a8da7070b74cc4e8a146d3554839074390751cb54a2748f136f3226a311369b056ad1)
(k 7 12 0x9b96f070f3a08f39bbbc4de0e2aca30d355a45dead0978f319449d0328de7419ea15de2941ee064d903779a68583ae42e52241c8392f28dde1e6a33dca8cbd72810f79b9de5ca450a5145faad5a2152f28aa33dd8319051c654a5a814703a2c643ad03a29e55a147191a683ad582d1)))))
(br 154
(br 128
(br 120
(k 7 14 0x10348c34da28c97f1747c8fab7273ac4283dda3274881466f9994e34d2768a1572116d11a2a33dd4a43c4093342c85d6b706195e759c469204479024588b68a943453629cd15c9d685909374652345d2704175c7d462563463f277b96322c9b2bd3b14e2d63eeb22e5ac9d2af317e4c52785851a145ca5442cee22caf95a962ee9)
(br 92
(br 116
(k 6 11 0x479a42468988f93d04aa96a049525a97089cb52aaf10b48e7e22e89c0c7d8df2727a49d234dc268285)
(k 7 13 0x2468b94c9b2b6d12ce89c6444ca73ecd1aa893bec319371303a90a6389a3eeb21257c8e8244e5a44e332f10325caf1277d9a2a31f668a16aa274af1224e502a315e26d467515e9511748d46939178191347dd685a0909272af243038cbcc1a6d18992e2666f20675a9d3a1a283204849a2915191328c6f22675a9c97b4447d4643e262671326653c3d0997d049993f5393f34da22664984c650ab7))
(br 85
(br 90
(k 6 8 0x12f1128710e97bac44b0c6ba263044da161223cf719c61936979391f75bcc529039889fa5e89848d73bc6b9c62e4cd03136f74be26e9)
(br 82
(k 6 8 0x3acf70da8721e8ca148b14e19dd630ca77b91945bcc45ba4899097b90921e758eb44deea74281dd0a1cd12a74e92d25e7bc649ca5f1347c44e5e9cc3d16b7)
(br 66
(k 7 10 0x12147dd62ddae25e8b89ccc43d1f7588f43d2f21e75ade26a70f7899e6fb11f44c9635d13748eb24eef206759ee9b798eb49c97c243dd4e4592f84c4d6f411397b8bf4be66879ae484f750c44d377bbcc799f699cbe1319)
(k 7 12 0x1d2c3479825ba5c8b0e984a0421d2e45ab4425a2618c31a5097996e9d11668a1249d7e1a6d142626425ee3ac939d7133dde63458291061978911852e45844e5b0922dd21ee33a4419d02971098ca2de695))))
(br 78
(br 121
(k 7 12 0x35ceb90927186f724eeb8f861c9d3914e61bde27551ae899d620e12122d106f4da543a92a10709429664f410d1a5a5e909ee15f392bf4b15e418de9c9832725e264252b2d04bc85094e55e12f097b884cf607191824f495a546bb450226c3dd867598d121d6d124e81a6c6b95e758eb81a4e411ee75a0693d64e2b5)
(br 91
(k 6 9 0xd744ceb2266b9d73312f8991343dd6267214bd13206bf6ba2c4e5038981ee7b036b9130e63bc3dd6a71d60f7333ae5e0a32fe164f60719a693d2258309)
(k 7 13 0x3449b2bc2949b5a9a3271222fc1a491b7abe471320626d0a3ee4e04d9be4f5b8982e8e6bf1274091f38ad41cc851d6268f9bdd72f11921644c6892b0b27a4aa7ede22e5e42dde738492748c698d185c8443e863dc4c1ee472f16a956b83ba2c34a9c87a5e24e9f1de96d11463465e6f112b5758689552d082389121c6b2b546586c1)))
(br 71
(br 169
(k 7 9 0x4cd0f4c42561ec31f63ee5e15b434be1e2430b29a2b6870f1e67dcbcf78cc2496a12244693a5394b92f1865ab061e4acb53ec8c939ada2def1314a4d8892b49b848f33052f6884add2973058612af33a44dcbc61b056b27)
(br 155
(k 6 10 0x15e69c4c3a4c1899133ed5e69c8442c85d2d5e69c244d9f6116f33a4c189bdc8ca2e98851c6612465861176f2dea73de27030f71f66896a84a8de630c7b88985ad5d327)
(k 7 12 0x2d52d14733121233398babc8b9179991746606c30b56988525c428914ba24519a64595f3912a4294a3791673182578e2698aa52ad6661f695a9c4e6b68b182b57b8429392a92341464698812a936b581c4c5292e42922040d04aa9b09b3ed46a53790b217412172d6887492a96a5c56e26af0aa4ab05861d27998241154429020e69b44a956b27)))
(br 155
(k 7 12 0x15f2344c898f78496aeb1163ad2751adc10a9b7b8852d5d626d762149fa06b72267ba6c75a9d1644d2719e1dd0b090deeb51bcc2bd4e5187ba14bb52ba498837becb575895216123ac5751653c0d2729a1aca742c256e13d84a7c9796e892444654e8b9196186b98685c0ceb49d6a32477a5f1984a558225e5ba2442a8c9f093cc509216af44a56950a25aa95d273)
(k 7 10 0x3ad271a28c88b3dd7f131238488b89884a5b1375cbc6b9d653a1256468a44a59c90924f1308584bae5eb71866ba2616a858482d5094aa5c8496a33d1f68a8e4e16a216132f7591f116cf7bbcc0a337c9cf789833e474112e3bd2a50d4956c954dcb612e9)))))))
(br 132
(br 116
(br 92
(k 5 7 0x40e9f130e6a7c9c4aa7c1de854bb5c53d1e4d92349c85c5d460c2955784dc8d2ef3)
(br 85
(k 6 8 0xf31337d91985a2e1ae56bbd3389a5c4de16485f64dde63ccad89bdc2fe86a7a6e8b88f20ca78c2ad89842a7cb7a864dccf471dea7bce3303)
(br 155
(k 7 12 0x834a94e4f833c2d1e23cd711985a7ce70308f7988756831c9c429cd3ef71f60d72b4c29527c8f85abc7d87525485858cf24ef708732c2d5a3ec42bdc8cc0e8e1a28179a8c7b88f2fcaf859ae3dcb708152c2de68b0298ce897d8872bca510ea3328af1cc8948d02bb)
(k 7 10 0x3cc8cbec0e657d1e330b0ada58ad7bc4c77898bce272709b898ef859f61ef1912d465ef1329226e9f277984dabc972268b6b9272464be42fb3bd768117640d0b9890342e8651c779cc5da04409474fd07031a3338c84ba6cd7286a7aeca792a6b976739196f16f39a0c578cf1028f7bbccd716260ab62745))))
(br 86
(k 7 11 0x3bd1944e5e0eea322de74f1f72308b68bdc779f63beae44cef34687290897788ca44b17d8ada6ef73eda28f1e67d8b130469d25de2c4c15244892f4592ed11d669a1e4b898ade5e79a24f7898d321e69a147da5e2874f89a5c60a27033de32ab)
(br 96
(k 7 11 0x12f9ea2412f759cc759e6654acc432c64398ca3251743d139e889cc4156b5938f389cf5120e651c2c51bcc2767335e0679cf5134be32ef0ca13713e514292240bde321561ed3b0f13b2f25e0c69d87bce26d1)
(br 121
(k 7 10 0x815249ea2490ae422c9789b44484957d9de484958c8ef25e8792f195c893bec7bc65a34d24224efb282ef448449277da3c7da2644dde4aaae622544f64eef3ec8786f75c4d722430343cf7121819ee6d12181a1e838c893bec5bc4c4ddef1905aa04b989dd449df61730f8c8eb13b0f89a0da285)
(k 6 9 0x3ec98bbc42977190ef24e8cbee8eb934425e98a32856b842c4dde21e10aeb97c4c51a0612e87d0e26ef5c887c4da2b7)))))
(br 120
(k 7 10 0x5ca07190b98c81e64214b199da4e98c2da2b713149d46295197b9d62e4eb131909ef1987bcc29e4fae427cbba7a869b9088b94e4fd4f45a94214a5338a725c8b79b0e3240c79cfc9f9169516b2705da2cb54aabca1ae42ed166885f33cafa184fd06799768b15ed18ca9616e9)
(br 140
(k 7 11 0x121578979f89708b19ce6a528aaf9982055f455dbec408e24a92b7d9861e6851cc9714e102a545a3c29c8b7995aaf14a4d946cf89bdc7d860ab5461eefb29e89a2d3626e2ae272114e5d8f29f8ab4fc8f45cc4b8a26815286f29c2f8de5fa2dae5147991f1710238a6e6715b4dafd8703)
(k 7 11 0x8b2ac9b19ef317279a26fb0cf89867c4c5d95f437992714a579729f27e9393f49d5ef314a5155ebb7dc2c3ec4acc4b7c4d3623c9726cbf19cf36189f2fdae0d720d3ca7aac5bcdd4a11e5195426d0a3299c4f9e57303)))))
(br 128
(br 82
(br 91
(k 6 10 0x1a275c4c7590955bdc9c89993927758a6c24997ba7435c27a1f3b90a5e7b8f721ea9c4e7206b1855b1378a2c4e9025c897ced1310241c9da21ccb91722d984faa3)
(br 77
(k 6 9 0x109339d64e44a9eef145976f30ea4a8d19ca8c0f4615186f5d83e86f4acbce64787d20e9578a64788f151976ad)
(k 7 12 0x3442568268c1c2aeca2ae9af3156ad15e45976344fb518f115e51c9cbb7990956c649d976139899f73b518f1568bb7983ae422be265188b4ac1c899a24abcca5857c4de2ad8588c9192767cb4672a313a1a2a317695408951eed147bcc2bca347ab64e5507886ba5c1cf3579073cd2f5d90923256c9d46ef)))
(br 90
(k 7 10 0x899af531823265e891274bcde47c3d91327a3a74a3aac85a26838eb44de62ecef2272797a0442d822249547887ba5573107b4a88f2c2f33049394777ba51224e91a25323bd071de93bcc798ef978a9c9cbb4aa65030912a44d3924f2f518f312ac1102a39b860cc4b09830925e54e8234c9b64c4c255e6978c960c9d1e7d)
(br 74
(br 100
(k 6 8 0x3c425c8b79873609f44784dbcc51c1de33112f42ce60dea33cc779a68587342c8b8ca3ea62ec979ce6f09)
(br 145
(k 6 9 0x424993a444c8b30d27488e984a7493a0e12737a8c4da5dd2b91d249de615f6722d3b1a685c4e0ef1)
(k 7 11 0x44c78a2719141594ab270bb49d070b18223e0ed311e4e9134ede241c77a4ee95c88ca6c2bc4da8de644e5f2734ed66f2261331385a7612f13095ae62684c9c5ca133b7493b0af25e2693d05e6464eb23277c244bc4c4fd53266cb2797a048f82e52e78c645cc3e762e50f26e5c9e31f42dd634c4cc2c26cd34bc7c5cc3e6234c87bbc40c2c87a3365848a9b047dcbc8ca12f33a64f47)))
(k 7 13 0xad16e74909232839f5468116d618898492221ec325e43d2fa9c2497c9c28c4d96e97b0aa697c4cfa1f7271f61f49b45c4d5a8f08161a6212eb720612212b748aac5b95e2046f23242e0e7d3ed46b913a4097216e74b5ceb44c5356e74ae66644d2713657bcc89b04e97d8e913a4d9bc749e68124e4dc8d8755))))
(br 132
(br 116
(k 7 11 0x5149512a6f1e63ed2e5da04408b1206463446898d6b2704ac3d27a385da4efb24ef304bd6e1f133790f12abb2262bc974abcd0221e972ed2791a6c448956085aa24955044ab068e2ec5192e5dcc47d976c13792743c4b89557bcc4da8a5052abb40bbc568812e4ad10f7789789d94eab7)
(br 86
(k 7 11 0x939bc2c4c12bac329057b04ea58a3cab10b3bd5e42cb77b9231ae7dc2cd30f74891345adc518c957bbe9626cd33bc2c5366996e192c1779d4699de7ba46654b837995235dd1452d272ad220a33de4e8f10e45aada2a5)
(br 96
(k 7 13 0x7d12e5d897bbecb19083146ef8c8d116240c668a65147325de42cd30d73ce7aef448fb1030b34da2b51f6194fb85881326324c47ccf41be7a6510e4091f07699070e6c917613b3ec92971f6612eeb234cfb2ee8e102972ec5d9cd933d0972047364c65de95)
(br 76
(k 6 8 0x8396f4516e699de9891328298bbd6a891a677a4e205760ef40d859234c79c4c49de6fb0815d9a707a488f0d347c1e6295)
(k 7 12 0x3bc7d9deb91766494b193444485da8d2a25d728c8255d612aeb4b8b9a5a8c8f6989712f3b0c989d2c40aeddf07025e269b44893a16fb177074a881295612c2954c5de0f748b247ba0425cfa09b4b9767dc84b14ad363221614647ad64f61535a2f301df658c9f4759ee3bd46b93a8b0cf48c9f4839deb90f3b08f7a6b454ab7)))))
(br 124
(k 7 10 0x304ad15a2bce2f315a4c5e6d70f32a96a3cd4ad11aed302ecf36bb067a15e51976f39895aef1315b95a34cb72d497a95a24f42ed824c5e69577c3c1a6956b89724291a545b92369b468a263219b84da5cbb2b45b9a6d1948c30af68d143bd5a68a946988f8995dc8d363bc5051795a46d357a55e307)
(br 120
(br 131
(br 74
(k 7 13 0x28cd32262b64679a16af24642d2357aec8bbac42c518875d92f234d8a334d7252d2b0ef98c8d5e28c85a5caf898992171775d9c23cb95187d2e52e29c959ac1ae270b5791712e5f95e4fc2dd64913685885abcbb779338c8ef161529930b8bcec8994a3ccde9189dbcc4ee67138c8579d65d0c2a0a95238590b48c610ad37c4c37bada68b)
(k 7 11 0x1d72942c2b6273b2dc898ef9dc64226ad698830d175bcc9106f34e2675ab5163ad762045c84b2e4e2911a2990e230a7aad5785c92e5d1c42bc9b40ba41769b2ddd234cb768a644b91622d0e27e5da65362ddd61bc4c9752357ab4cb45171293453bc459466990b57c4d5a146b726e28d0615a6f89b4da213ea35c93b2162ede72108b858af9dc4e32a5))
(k 6 8 0x64adc8b8b72be46ad12a26cb756ba45791f16ea568bcc2dc5bab4f3898b728a2bca389ab5de204b72263dc57c4d5a47d135b8a33dd1379a95a30b))
(k 7 9 0x1770710f246f3898409726112a5c8b951502972ee0e9b0f3878d72e60eb726257894c4dee2549dce444d36970a740aee0e1134c53628e98a5d86751762c4d22ae62951270e73bb589530e8e40d15f719))))))))))))
(br 90
(br 134
(br 100
(br 86
(br 120
(k 6 8 0x1ec8ba4c47e8a3de063dc8b89a1c21f1333946265169b20648d2b44d2e518ef45b5c3dc32c4cf64385544889a6cef42cfa42c9f1ec359ee9921ce2af)
(br 128
(k 7 10 0x3bd4334c4992e2a4a2b4d1f1312f38a4e25f0377903a192724e77a87038e9112a5270f74389a1c1ec218ae873886113e3790f033c91312e81a1cfa1a68f12e8723ea322313103456624d61228c9740e8b2f3aa6c899ee52c89d164e1324790f4b0eaa39288f23a35a187dc9c4c89749d153aa6e5eaf)
(br 136
(k 6 8 0x2bcd744ca5a2626da644c89abdf327092c752f4d9ae3bc9b1de8b136d389c0c23c9aa4e33c8f54a1e2622638c2d5ef7)
(k 7 12 0x11643c4c57bec10f3510f29899af03226f70ea2b8874bdde69903a1c247da0685a2a69897c0cf72f8d74a8d308aa1c754d9a72f2ae69d0e2624e879f620ea19e4a34be069b35c939f610ea926e062a5ee69c4ca228d272161d48793abc4b8a310c6b4d90b44ca36b99e10ccf43c0c939a612eafa1bdce331))))
(br 81
(br 77
(k 7 11 0x8925422532224eb010448e2872227512f8aa660278c7c1d60211684a7e94c0ce21e313117034a9bc3c847e768ea248f9e50e514aba16454b1c9df731424ea8f03c49a7b4c94d226859f6990b7a17317d9150af27809d512af)
(k 7 12 0x49c33e262ee121948920684867c0cf7899c66a1c489a241c59f3b10981aec84bee4e0819e283cee3a71548449ec32a2da6871110fb9ca4a81264ca246f13dd0b14e7b8f793a16fb41ce244cfb1e3432969d9f7270f19c8cf88871a5c2c1ae9680b4d12af24e5492744457bc626116cf213272a606445a6d7))
(br 76
(br 77
(k 6 11 0xe7012fb3115e81c44788f11cc8b8797622301112f157a066b0f14491f388ca224978671e8aa711957645a1c195de196060af40cbb97936027920e2637d97a2226288c0e9a95)
(k 7 11 0x879ee476065da1c879eec314b959e27babc42676ac87dabd09a69018e857d2c57c4cf7888224652a9ec84aec2ed0e5790939bee5f271078e84f11f38a1c950fb97bdd8622daea911d51622838494f3036bc2c2ed2a23cca20f0f40cfb0ca8b4390342c8891181a168b6b885c8456e267dd85091f63590785d2d5eef))
(br 71
(k 7 11 0x525361370196a13272270f21677912388fb438ef1013aa6cf2af08fa6dde2763a9e443d368725602d321e3bd0b57909475a707226618136753be272d1e64e3ec3c8f64389b3ac4c24ea29d6261d4f30b57847d372715e47d3713698750a97da1c85abdef11)
(k 7 12 0x44d528b24c53a24348fa40cf7619036ba5444d5b47da657a6c52d5e699521e46990e448f3254d91143c672a50b34d2a27c9e8819bd3d3e86f3ca6c9e9123aa5c87897206699769b9786986b29d5f311a6d714326c97a6c251da5a1c3793e43903618d36b8378d33d90f4d84a54e307)))))
(br 76
(br 97
(k 7 11 0x29687c8c3ae3a811ee33c441ee5fc750243d0147509498753dd051293abed01978499d50117ed7748af3ac57cac7b95e711d6958e2670ced788c9c908f79891d80843a0a711ae9583891d35597493147445a4e7b99c45b5e22a92229185f9d4d78188f06b9191340526678781d57e87a4c47cbf80c45ee9b)
(br 93
(br 107
(k 7 12 0x67a2c7b11d2020ca8738d650592893c0c90c2dd2979bc92a5e549de41e168110924e85c0c4dbc69a24b018ec8c91903ac8718e8aca3b2323e8ba56eba8882bac3d8f3039382fcfdde21ca79df211dee90674dafe1711)
(br 117
(k 7 13 0x4145fc7502a350c40ab24750512d7c86f5351d5fab24ae0a559390506543afe162fc2257e829466f20a934dc944392621e3a216815f8552a49b82c1c4f84aa7d3641c83cfd1f4380c759a1c7c2d6319e6b282c9cbe24eaba1c226024aa6d7f11)
(k 7 13 0x1273bc78952938a98194524b03859230f997c9e12870de414e94bd2625e74c149faae40dd311a28fb27ea89de81c44585119f86f3c92f7d87977d3492a2274c16b24bd031074be46f9257110fb48eae53d0f4bc952fe574d98837a53031f2454e9a6c8e1249c499253793f55e230b0de21cbf4993f88c0c8fc8e3a9b)))
(br 103
(k 6 13 0x80cbc81bbc0893da067bc46023dd5a3e61e534ef84888c0c45c8c9292740e4640cf722e230b8ea1c1e3234ec4994d37a232b9386f0712190137c4616af07b818446068b5489d9170377888c0e16d7)
(br 117
(k 7 11 0x2023ca6c54a168b20240d1f11d8f855a3c9c80c2e4a474a90a1a6a0a8ec2e0e6f14b8e882a3b252a952414839514064b1d85a0435c8234a863592b52d438f9ee0eb1313e15dae95098d5e268fa4e23e57014d88b3dc9506198c05524744a93c6b8ea8e9961711)
(k 7 11 0x42d2740c889113a844e227522691c7449e224451d91c054649ce905b3aa4c4761647627117b816d269188ecfcf7889d49f81a6c15293c8d4626d0b81b5c154f64450191856a4c154f747446567d883a034744488bec4068e2032f4987588c4c80c8d3624c4593723126fb778d70ea809af051ee404f1a592593c746ba621d456cc4c21bd2350877ab5e34d1e22b51d7b8a39383c8c2ad28a75a5c4616af)))))
(br 64
(br 136
(br 105
(k 6 9 0x28e023aa567d146af11eb91d65c9ae1278091f49e3aeb0f73387bc9c1b64f5b24e8fbaceab947aac28dae47cf775a3a11e43946eb11f2fbdda23ac7b23e8591f75a8cfa9f)
(k 7 11 0x2ec57b3cc32028e84fb44bf7589727c2ecce956b8712558605f4992f5712a4bcaca75ca143dd0e1f685bdd720cf276192b3ed0b30d5e13d3395e873dc4ab0cbf75a3c5d87bc5d0775892b461649c80c2d1324e8988b81b5d9ea3093bdd9e216d111385b3d5e0cf4a93f2742dae15627602f72558628c33e4e82aec93abc3cc0d727b))
(br 131
(k 6 10 0x3ac619d61d6519c5aea90bf75c2cd3186f9216699de0eb5da8c61a1ce31d1522e4a5abcd709fb6bae162e5a705)
(br 81
(k 7 9 0xd126b012e447576711f6ef1d61c4b9a797e17335475a30b23e85b4c3b82e4ee555d8eb35c7d5f89aa0a8ec2da32510b20a7d9c8829f602404bb1f22ec819ce6b258489cc4c1f33b9cb4c10168913359cc2d5e2070520284a4a49e264ed2581cd5aecf)
(k 6 11 0x3dc579d70b12b7b8f775875579def90a5a1cf72fdd65782555e55425863ad035ccd43455e758f716993a06d15cc1475815759545d6790af15f5975a1da22bd7f1d))))
(br 58
(br 136
(br 103
(k 6 9 0x2b7030ef909467bc2c8189323dee23da61ee698713da8d0f130ef44d4627c2a4ef9f916a381b5c85976276062562571355a3da6126857bae43de16225a60893dc4d2b42e4eaf)
(br 85
(k 6 9 0x9387b23e0623c8fc4dd6d112f3bd0e3dcd710aeb11f759ae56d0b43d147bc753e1273ca6ceb10e23e793dd371d23a898829ef5b1ef4d9387b8f32775ae51ed3)
(br 73
(k 6 10 0x4dbdc8985b4dc0c28b7b49c1f4c34b478859de6156abc2b4e94d9d6bb07d898bf26289bdd363dd130f27ba3dd61ee93a269b1ee3d91f0b57b4444dd67b8eb49d0b1ed5e08283ba576b9)
(k 7 11 0x206475ee9b206d73ac75936242713eaec2bce913657cad0b939ee1454290b479e447afc85aaef775b443dd362bcfa1f5ae15a38bdc8292d49dee7d758b590485b5c49dee858f78fbac85abe8a0798088f47d0b688e34b48475936f78eb4c3dd1eb9))))
(br 73
(k 7 10 0x1f457a24b921642d5e2e49b8188e9e4f775b445c882b0ceb2e5521a2af2e4eb858f977c1c152f72062bdf313678eb22caf15f2f2127cbdc81a5e1a55e2bdf28ec4da2207130c2af5fab48998629ebb5c8bb44cc32e60ae9)
(br 154
(k 7 10 0x611d681a0a3dd9e710f2978b9828cf7b97f012164bc2ae4f05698ab21cbf759eed117223a4e6268724ad713944abd9ea30a1bac85b4e963ac75b4dee3ad7e40421dd69788b25e26d1558af2067b843cf73950e263ee5e8767ab46ba125c8d15590107b50a03033dd86e9)
(br 145
(k 5 9 0x97b3c38893c05034259ea30cf77c1c518bf10a27ce321838c313eb974ca451986f9)
(k 7 11 0x11e74b448389b285d2c31463bd1e1527b4ae0a4ac1f48f51c4df2cf19e2fd3e2acf917e67c755a415d23e50912768c74b92ac7b87393b3c389d28e9f2c3478e45f8cf568eb3bc5cc2cd314781b3d4642c484e2c3206cf83885c1c69c0c839d2c39490342c4bc9cd319e69a8c958717594b3accf859a70717240d86e9829273acd3226cf30df26f)))))
(br 52
(br 136
(br 79
(k 6 12 0x1ee9b15a0c682c9cf747d0b4abac496160f3036b95ecf10b5195e42dee10b351ef4324b0b758f793b44439d23acfb42d461363c616af49d033dae447c55bdc82b5c17deeeb42893b44851f50ed3)
(k 7 10 0x7b0853db3cab1727595e136d35587b9a7131a6b91a625616af678fb3ac26ca99f9d6414e92fe4f2b6199c42caf40d2a40d165192740d8612a4bc9cd33ad56d72064fdd67b90b49d5e3dc42e4eaf5f95624c28e068735c93abd9ead))
(k 7 12 0x43cd30fa0d392b453ea312625727678eb2bc48d0e49c9c92a269b68ab46b8679a6713c4d14f92b3ac1a34b3ad3f0b34c1d70b1ae759c53f4718657a1e75a4e0e24e9f30c5f92b136d761bc449a1e127274f8d321eab6bb45d30514e4e8b934419cfa4e9c53e42c4dc0c85499231bc699a25c8e29f518498f740d9e26c9f69cc43ad034390349b455b1d))
(br 124
(br 40
(k 7 12 0x7bc742fdd621c9b7bbc4699862fdd701052d278e9e5d6d11131767913ed393893a3e8744dd61276189b69c744d8d175a7dee227273dc7ba26d31ee8983cd7e0247cf744e3a1e4699f53eeb4790144cbb1368ebdc3dd3633e26d33dc444d98669c1c34cfa4ec9dc4d0e0d3759e4779a67d4fa8c2ec3dd9f13439273dc792ed3624e7924c93aadd6ad)
(k 5 7 0x1a2871864d9a67b21e5d9de69c1c44cbb43a8c4d4ef4390a21d12ad))
(k 7 10 0x1074448891eb910351b5c83925227351bd46404bb35e228710720693ba4de1c43da743de026ba6c95aa622c30fa428de214699be4a215d20b974c9c6b8791c5730b20e74a6e8e1d66b97325172e99a8eb35c6b9d6710d73ada67d0f20f7273eae6229f1368883cc9449572f743ceb47833a6c4db4443d367d4285da6cc32e5d293)))))))
(br 142
(br 128
(br 120
(k 7 11 0x871d640d0e57b2428d02688bf3dca39a92b1ee51cd45195ad1938264ab8fbad2320a5f9ef2b133034d8a3206bf77c9449cde4992b344ba214345372552849d1e57b0c92845a7f5910f5138b450215a8727e9b15ec312b3892144b3d32f3)
(br 92
(br 96
(k 5 8 0x1d43d9562ae572708725c9f2e84793f0328c1a34b49abceb0b0ead3)
(k 7 12 0x3445d9ee4ae06f312e2429f926a91e6ef5d9a634e0707051d04a508177cf52b26de61de67aec77c2477c0cd383a1499844bccd111f2b939354ad032064cd2740d46d185840da2750a368a95362ada725146338f23e81373f43aed033dcda3bd070c669cac69a4e7bc7c28e1669b450215269cfc69c0c34e073d0d381c1c3195269cac69925938a934e06d12e851c9cf740c55b4c6992f9388f81b44eb11))
(br 85
(k 7 12 0x9e974cf07126c9389b81a3d8669903067438f2eb34da32514381a6a30e7a958d34d8819eecf448d3137031d64d92740c93b4d0e8f68c444d85d20493c7c959d681a4e8f38847a94a924e819274fe229b0814ba0620443975d67168bcc30c449a2eb31823c9675174e223e9e88f68bac445a28769b043c8e20f28f698444e2d14388a8c28192e750f744c9988b4d36ad)
(br 155
(br 78
(k 6 10 0x132d72bc4ed170e2f39a8af1465793e1669d2c4f8c347946608d34c9cc498f92049908f959a75b35e4a1f37117e7518699888c335de630c9915775a4d8327)
(br 71
(k 7 11 0x10b30c679827993642468ccc67982295a35785a8c9290b5190b60c9c26e261329b49e5624a88afcadb443a9924cb0616af1e62a52795936f71364390242c92a229b33cea2130726cad4cb4c4c8a91c4994acd1839e649cc9132bf34c52b464a1a6990f94d4a94392f2a532c95682af0b49cea93276c926582eb)
(k 7 12 0x10f634cd2734c284ba6493e21c9f3acd342c1c24aa5448cf27d094282e992710f992a24d143a8c938a364885a153ec11766092541da641d3d19e438bb242cf2ea2ce242c3799e444d75786f60c9c91a16ef44a64176350ee44a56257275fc943ad5277cbd323acbb34c97a6a939de69cf442e4abf24ad15184f9467d83827d4a2250e14e8917dd6bb1d693b45e681)))
(br 162
(br 71
(k 7 11 0x3244eb0434e0e34e564dc9444525648872fca90d383c8532186752653a1925fbac83b0cba7113a4094a1c4699364397f253ab44688d1798d32a469a14286d13a9027183841da64dbe64a2044dbe469aa4548eba1a4e69b462212675325827d26a548d333c9ab042972743b44ea575350d33acfaa964932ad)
(br 78
(k 5 8 0x1c5114db0ca50f6568939f58293071839e6344bf9283a9e6619c622810bf0c383c84e299)
(k 7 12 0x12742d1f4bc42dd7250f3938f3779a63ce0a286939a6a33cdd73d1d657943978af79cac4ca223bc7192afc0ce9f3e95227ce277875c2d7e2a58669c1c889073cce2d110a1022e9c53217e679a6851c46985d38a660e40d353462210e791d485265821de49e562fe062fd2b75a049597e7793621da628cb2f91023a94ad1928102bb4f98667c1c3453641cd14f99ea3304fa73)))
(k 6 10 0x17e688bf818d16bc946bbcc0b2389cdd66bb044bc93936a392a9493a0626e0e1126314340a7a839c438a6de61bc8f60b0c08f44c9d8642c15f5d92a5f275f9072b5a699))))))
(br 104
(br 131
(k 6 10 0x75a7c479163ad2611675cdc51ae54aa914a20a88a1ca52e54652d5e75c2c28d164384ad4b82ae51ed3)
(br 121
(k 7 11 0x3c40e33f82a5c82c9ceb05d3057226d5623d4a1528b67c0c829114164e42c4f68b1175888aacb93c45580e2eb40aade33d1830587c7c4bc9784a1e25e937584bc2443c3d032124251155bace210f0f14623e96eb0de2951e4250f0385888baca789797a7f0309755c3d3641482cfc3ca5e51a745bd729b85b19c9755c264f2506f33d46444204a58fbc5d63c4cf1524daae1f13)
(br 86
(k 6 8 0x1566913a4788f67826e23251a6445371355c0cf10af3ae6e5592b4dd259382ae3eeb24f2b40c55c4d36f9)
(br 96
(k 6 9 0x10b47c34e3e73084c9c21d1f0b08147b4d570322626e3ad3a21d57259381d50f2544da6f909f24d722ae2640d27102d39e84cd0f49e168110342c3992f2740aac2e44de4eaf85a4e4b05)
(k 7 9 0x40c3c97e2943c9d6070909b34e06f9055c3c57c9e16295a642d271269b14ad381c1434c759a68f7c8cf136ab0d392d1442c3ca6c3ab4e4a8f81c441f3394463e1f3394444393acf8990b216871a624e9d84a0a416169f1366990385a964aa3)))))
(br 119
(br 92
(k 6 8 0x4242249b90921528854f502f3206205770721e28c7934e0628c5d88528e174f26eaa14679c0c9b21e6993f81aac40d0f79aee7b11)
(k 7 11 0x1e7372ac1170388bc4147118584fe16699f60e558f978cc48490942cf11e2cf5182ee13377987107342d545d9a7372760ea10ab3892f28cbf508a17c893be48124e55a24558ab9a902718887c97f1327a518995fc0de3251322fd264450b4384da171147826d26a14453a11388b4d5610343afc35d0f2bd0389b25e2ad))
(br 131
(br 92
(k 6 8 0x1372113654847b3da7032924093621c8f33da7090a9102d3a08d3608d30e269d261e26c54cacd30e22e94b0a32bceb3fb6c2e4305)
(k 7 13 0x1868110361a6d0b34c34d4e3e62634c54a43131a6a79e867b4c5d1a639a64c129c414cf4e932212bb34cc3409c69227b131264cd255a42ca48a17cb4e4b450a998826cd389984c1568c324c67aa50b19ed329ca3926859a725509032a4d319f0b13e40d214c987472aa92a04c938ca4525d612664abceb2ed3626c67a2cbb27eeb54857a4b0517e4960aeb8590942c52e622bccf50be5a737))
(br 107
(k 7 11 0x4453d45c20583490812ae929ac942064a3053a09950b04ad49652069cfd0e42d3e1ed9f115cc0c5088994681b3d5a2848110255c464a40d095cbcc519e6136a19e885857cae4ef32569eb05721c415e524e972a124e38972c11034acbf858b92fd2b93a064b050b98893d27e2255e49e0a81ae5e617e89a6481b255a222992045fc9c2468787a0a2fe069b1114397e13b0351cd64af1)
(k 6 8 0x30475d2499c9426d5e2a5d6f913588bdc9a88b3dd5224c9944537031038887ca6e4a15e81a655af115e26dee23c751a6cf818929e74127ac1829113cde2b9))))))
(br 130
(br 78
(br 105
(k 6 11 0x88a94528eb1214799eb93a895c4ceb87c1c1274e502a3226993067a28c99132713064ad701f64f11759ae305561cca2abc28b0737b5d33012026b887b5d564f94ae9)
(br 116
(k 4 8 0x1270691d64e935c9aec12126b89924e4ebf)
(br 128
(k 6 9 0x42c6b92649c1be4eaf12785b5d32bf12b39893938996b83aa4d72c111e3d9114d4e211f41112609e61cc712226347cac23caf449ee4e21e8f1ed36c3)
(br 146
(k 7 11 0x8192b93a3c1ed2b93a16cf126c124e1a47d9c9034cd2795afc5c8c33ad092e4e21825fc4d098587bb0d360b24d8f7393cc909832b93bec61895ccceb85c1c2852b408f62929aa067b41cbf2b29a8cf51e4f2b38875c1c4cafe160e23db0d36d7)
(k 6 9 0xc34da8a216cf6b8714ac1c79a22608c124ef37d80f72b93bccc16b94926d0b83ae424ec195a1e0c193cd5e613e95b04389371124ef37d92b04bc3d869b838a31023dbcc408f6c107b61a6daf3d)))))
(br 62
(br 131
(k 7 11 0x51c2bcf69589575c4435e5629dd667a047589f5d8f143d869b2264040ce875dae44588b87b454a3c479ae42228b95ccc79bac788eb5cc3c4461e75c0586a9080b3cd15789707b96a76bb0e6348ba37abd720f357a02cf3462615eb92edae25296ae4a0c950175c2c20495a3e262557220444e4a68a3c3d90a1af0b2ed0e2973943d2b47ae54ad3)
(br 121
(k 7 9 0x4ac619762ee4e49d72fb1277882be572710340c2d9e4ac758f64fcaf95c9c57c2d72d709b15f276190b2a457c9cbb4089299f1f4ac61c9de22253d4ad7301081a3c8fa26f14d82e64296a9552173212bb294b61619d4d4f44f9264f085d760289d0489db414a8f27dee4bcae4ed1)
(k 7 11 0x71204f110b49d3990bec49c87a6d8669c0412768c4dae2a4cf8082859f1317649d0b67893a05a7019c87dce4bb19e69c042e4813c64e4d9a6d792a8c4adae30d2b809a24ad1309f6bc945c88f28d030134435e4a809a271939130716bc9501047c9e5689b453644c4ad7289b4495a7a44d9e61c055213e6ba5689b44479030111e4acd7256d152ae5a711)))
(br 150
(br 46
(br 92
(k 7 11 0x23c206569f25c2ed2b4082bd8288cad2a21c8f25ce33510245d2a44d013a66a24c9523e5623da327073688d1518d1608eb11e4a9cc9712abb83c2c478839ec8110780a1cbb4ab4c1a223e570188887c045dc45d212a4050e3ab4d0f10e9daee0ea9)
(k 7 12 0x30cd7088cacbb186f37d8af1a6eb30e0e0e2609cc88aadae9512f75869bacc3478eb30d562fcd31a64b8bf93976eb12a34d32d712a1cc9738952c3a28a952c0434d5e34c69a64ab6b87912e7149c4fd56a961ba42a5e60c140a7d5e6b8ab23d4ad1))
(br 54
(k 7 11 0x13ec11015d98299111749a3290f330525448f329602304f368a044d9d626d864c89b30c8aa4eaf3ad263ad02494e91e6d1ac84f9e6fb1a6e93461224ad152a3c92892c9d8224b116b8c12960221225e4ef335c4951e2a52779a95a2ab)
(k 7 12 0xd112ac108f4f888ae53630c61cdcb944944156d14d861ae460a22ab448338e93987319d37114a9a44795633c26cdec3304ab13745809d226d72750eb10ed3479272029b34e229913669893a3c2ed3689808d344435d12a31113aa3d7228cf30d35c9e635c7351a25a2a5)))
(br 158
(br 46
(br 105
(k 6 9 0x43c55c04749a2af08f2ae02eb12a4c90226556d722223da2a5043c9ab5e2268a950e0d1528d155cac55c3c49d570147883c052ab9)
(br 84
(k 6 8 0x43c67c0433e0224e8f68a94eb0f143e0e1e32b749453c4ab80b0c8788fccd2712b49c3cce40442ba475c1e7e405eeb9)
(k 7 12 0xe918288ae49598675a0289a544793ed109f579d62acf123d8627cf32270f5c89523c81081688813c5420bb79a04c14a9544ad0199ae4c7350609e6fb35d421253cd0278982d74a8af3cc7995e87b04205e660b5d722e497a642a94a5ca8c3dd519aa7ef322e9a956214955cb06021735d12b5c94b35748a323cab0b979a7c93295a327)))
(br 54
(k 7 12 0x13e61893ba4d149a3c74bc46995e759ae811263451e1ae93c0493a4c898f16b9bd3243cf3304d32bc60bac4c982d74095475a2621e81a6dae78899304305ae630bf78a6d121cc265ae26d86f1748d71569b689a4889d218288aace9878af49ce913693b45e6344749824c9cc68aac60942689a6816bc2455869a3dd226d422a4d33a4f31366993793a3da2a5)
(k 7 10 0xaf2127326c44ae4938de2e66a22622871420e23c9bd114db0c3c94513368c250a4251e136795ca7c4d8a30f14db0c60a22ab4489b22279a0ef14a9a434c71579ae12b2711ed33783c52a9b34e22991121d28968911284378e642c044050742ae451895ae50ad14d8208b2b90899ae6f1726788a24338b942b45a6a5)))
(br 54
(br 166
(k 7 9 0x1e2f33ec479e3072226088921271478713055630c47bacf183893a070909938aacf16bc9484925558ab11eaf10a4951ea595849557092067ba4ea5798ab6bb4440dae27e12938a530c958af9bc9c79a1e2170349e6f09479270679592779b0c8190f928992965693b5de2e9)
(k 7 12 0xd11748509b68bcc24cab30e42c118624cc3479e2e9026cd395c44f3808d74444d9aef3688d318269abc9b14260bac40b5e4a4a44d8892655e61a3c61bc5d3591e2304f144860abc79a6c3cd56d7688c318673186495134dbc5d2690f14d8d32269394337176f1748d33cd1125693ba45591e3dc6723d3624e8f69c95a2a5))
(br 92
(k 7 11 0x7724e69a163bc94859a64f92e1ed2b2b10b2432729921242c144656fb1338b869c961e2167dd3c859de4e079304af93a4c69a3c1832743cf69595ba49fa664adee35d2b698fb4ac4ad1e49c964ed111e4b90f276bb3ad5223f3f0d757c86162568f255a707)
(k 6 10 0x9505fc9d422fce283838aacf16bc9478952698d357854cac81bcd864d50b34dae21c9504a8e32b619a68f152f193ba42bca934c23e563c5e727528f12adaed1)))))))
(br 138
(br 86
(br 100
(k 6 9 0x10f031114389321d5efb0754d90f071362627126c21ce2af7d91130443cc5af2913626c4dabdf615269bac69abc3a8f94d4f29b80a3c549d641d36217075789512a9b13f43aa5aef1)
(br 76
(k 6 9 0x10eeb1293c50e9b17612a83a270b57b3c3c5168494717b42d5311759013ec445f651511838e941de30b3bd5ebf08f2526f48c3bcf274c453620288a3d5ed3)
(k 7 11 0x344609a215ed1306269309b3ed0968aac839f67787934cf124cab7588727cab6b857a4c4a8d149994779366b9d669aacd20d1499945798226ceb6999e1e5a28f1d6404ef979d2ab3ac440d2d17595e3047dc2496bac89abe4e44d521560f2ab34b453611e55c2455c4ddef9)))
(br 62
(br 82
(k 7 10 0x41c67c94d11e2478a35d939445a29b04dd7688c1e6241cf31ae938cf9ec46024e485a9b072021aea39bc45a2a92063cd161e28b42d4641c39925409e2a33cd76ef0f95184dd539ebbc9bb462213d88a041d50fa08689d50f88a3e0ed3)
(k 7 12 0x3ccfb20ea91e63ad13839092bcc192c2c6b851c94f3305f6204c124c50a429b2a60e689d410735e17253465235cef78869c94699f677cc44fb44618c347c04ba1a6979255fa3c939af212a426d0b34d1ed13a884bbc69b4428da62bcd34b64f0106b9d70169879c24819e6d777cf503110f3305f628da2147634b44091eaf306021e6c3345360f361c055205d4791140c05a634c89b3cf3305def9))
(br 150
(br 54
(k 6 9 0x1df2f80a6442dde17695345f649c479573180c44405924c50988a53072824f622424a52ae02f30af424c31f634e1337888fb34652e9)
(k 7 11 0x27e229486b9a274c45566926244602749d426ceb47a5291840586a988a644a60e25e4466284a3e02c926241cef1dea388889146779528f2ae02112a368a9480897c0592404d17c87da54e9ac9110e325222e91a638952d134883b246890b4a8a934477a551e3bd57119885591ea93454a5d))
(br 158
(br 82
(k 7 11 0x889117db44819763eda2e90be9da1e23c6791e55a1433d1e559325d45888aae7f011564794223cab808a3688ab2ec55b44da9b146458b22027320576ef0d111e43d56e98183ad0e8f13788ba4a0a860ed3)
(k 7 11 0x578af618d284bcc54861becf11a23cdaeab9a8cf2adde3ac68b5c69c25024c44058622daea9055bcdaeef1ae75b4cbb1120e2a4d3809097789b30e2230d09a68893a488cc4445de405a7093686990f3cddeaf152c32ea6479844bcde229af127ea910ed38389bc4460c9c88aa49ba6df60eb3cd119aa3cf120e2127149de6889b46088b4fd0744552445076997602c9))
(br 54
(k 7 10 0x94c945290b34d92262a926c98b4e5307078a954280bcc448fb3bc6baac55a56621a6ab1575980931295a31115e6b84d9a5861769b34c57987114c883b4cd14dc2167b21d7643cef42d16f152ba4264a5508888ef789a44ca23092964a4444852f4951ea56886ba122a587111f67895e61a129914268854b451e4fc619ae8b78a95d34d)
(k 6 9 0x20e95052b5caf858d777875c1da7251322adae222a961878aec95a0ed352ba4759ae49441d16a934d4ad1))))))
(br 150
(br 124
(br 128
(k 6 12 0x10f0f72fc3a9564c9929b8f84bd37530f788cdcfa2568f274519e67d52c9c23d2f3e888bdd2f879378fbac295463ee228391154d1e18669c4557311a634e4a52d334bc69c1c9bab6a1c9e2345)
(k 7 12 0x92a63271363064f091531104489f1f68f3ec46621925d9e6892fc52d5e26c4dbce4f1113e6497606593c45e709928af08760c255aef1095683ce129dbbc1934b2ee12d39284da7cbb1de549a67d1f62a66669cde630710f75a124952b4450f08f95abc2b5f70912b3ce4a15687569564e24ef3257112570f4d92b41da6d1))
(br 136
(br 119
(k 7 14 0x1272971333ca5b4c8494a9d2268494a22644e16c934d1e405131770940d4c6b97633cbb938af33cbb7d832cc45dc26161123ec9c0fac927cada59770969cdc6493f34d5221289b3c494e9404e627b4c2264da3d929713e64abe96136f39389520577451096084495b0969aaca5936899f6296af25ca38589b2ada61d2fb42d76b9)
(br 84
(k 7 11 0x30c64c4c68837b0dd2f31a21ae61d15d3071362fccf898f33dd86fb1a6688754d82e9a6ab6b98698847b24813e8479347d156d152c045d8ea28c6d2047510f9e885cfcee21e0e12acf11eab959a25d809017b86899e5d1ee21c5f9f99e671d467aedf6b9)
(br 105
(k 6 9 0xd11a244d4b49dd2f724a569726891335cbb74c1c2b6f793a266b826c5d36aae6224f353443464e5da068a19e752057301)
(br 77
(k 6 10 0x3cd2e405ee4061ec313e485313a5013a9014cafc4dd5d4849583a02c91d22aefb404e9398e95caec1cd3e2b5561463d9354ad1)
(br 56
(k 7 11 0x10261bed2b44c9593575d0d0b1e62fe169a8759f4b968ce483a422e6563ac8492b75a7da244c3ade6d10c379ba5019a8579d6bf13ed185d2c7d9d21cc83a0281758858da736b9075caec25689b4468976e979879ba5ee1619a9a345079a5656689f60327)
(br 49
(k 7 10 0xe905dcde124aca33acbb5cbec17261bee8b0112e4055e404d1126b9758d17bc4c1ccbb44c4f976b97d9ae4c45697f450cf4491395ae6024251335c80abc2064a24e26eb68c2c3cdae3dc33e2692bcda21865dbcdd21024dd5b9a9a345113959f423cda34423ebf2b2e889cd52b3aae60327)
(k 6 9 0xd7212569132950944c944492b311f62ee0eb91352254a15a5fcd68a11344cd5730117234892a27092e502405134dd4ad1)))))))
(br 128
(br 100
(k 7 11 0x12f25ea312f8992b85b0485a77071d651509979461d74542449ca9b0a567d79a0e8124e44d25226f322707a083bd2160c3d131df079d927226a91d62b62690a6cef97895936424e2f3212c121e516261e612ad9a9091d69528c95983131133e94a24a56a8d37530af959362bc7d56d16168f)
(k 7 12 0x75a27532a49d2ac619d689a0474a4a30c9355cc442d3a55a7e3a493bcea6205df091020e6952a48195d14959de8585d9524d4c90b26ca93bc8992585b45465149b3bc9d8bb43a2644d2328b0b4ed46a983a9411295b0c49eda84889db5d6d17982ea7667ce48fa4e206262ebcd4b35))
(k 7 13 0x3dcfb41c61a26879130ea79b0ca3854b4cbb91b5e0e99071608c15c883ae4839e6d11e660cd50221e799ae5da246b8e63ecd7939769529a38ab44d88bcc541939a6e90e63ce4e4b9762ed2640bbd3220eef0ef839074f9e74b1e7270a377a0ebb146838a393892c9de6d1528731214d9a7070a59079da16956092540890907989f49e93b83a551e56bbd9309))))
(br 86
(br 124
(k 7 11 0x44c89bac7d8af3ada30918207d47956c189895c5c78c4d5e3ecd1848c13dc688d123cf157c5d090932653a10ec1559e3132ac9c274c12ae4e78888a27273c55e284c184bbc78881927849d440d567912740d56696881e64e8f3c5929b)
(br 136
(k 7 11 0x54c4d9de20675265a7450eb26c6999e4cabe8a9d3c435d563e84c956d3988819de40da6991d6126d0ef26d322ecc984865274ab34a544e9563dc57bec7b95c21dd64d95e8f1aeab98838b244e9566984cd49884d9e48593731081aacf3093a8499943ac977989b81aacd2d1)
(k 6 8 0x2849ab044b9ee81b44156952869a2bceb256023ac43b5c44d03939debf78a644a9294c66a1df35608af3ac93a13352560212ad71df0312b011464a9df0707da4877a2c43916554ac4de2c9)))
(br 78
(br 82
(k 6 9 0x4491e23d36c31e285885a8ddecf1464093b4aceb478f32127ba3c2bc8180a8c40d1ea0912e98588f112e928d36d125628da2224b90ea44b462242d0312b93c449388981b45d2d3)
(br 124
(k 7 13 0x202eb15e3cdd7131e709256132bf05f9d509a3b05f627cf32bd09688bf2bc5791e5fb0e024ac478995f94760bec40b445788f2fd87012ac9c1e6756895623d869b0731f7273ce124d95eef1139c8999593e2bc93bae02d3)
(br 136
(k 7 12 0xfa1f65679c4c3a9e625467a24d11de6919e7d9389f3cd013468aaf2028583ea7d7e13301698ab515a2eb1e64d602c30eb6884cafc75b453e3bc3ab461e136d179c242424ac1e9a9a8f330c930d138a1693a7cba49ccf07b9d74b40c9995f2768a4ceab9)
(k 6 9 0xc32849ab047b90349b445c9aee9081b46167883cdd62fdae61c04689ae1a3291aecf51889345e7099aa04839de14790d35ae147909e2d774a0207190d361299))))
(br 62
(br 124
(k 7 10 0x3dcaf30432582fb15f010af478cf518499d58245d09a695444d0740cea41d3e3dd8641caf080c9cf28f3c5929b2664cd1620ec924ef38488988f49de6c9578af60bbc51982808c933e0e44c1854a425930722283c051ed3)
(br 136
(k 7 10 0x619d7011920d790d7d4a9b17290b4c1f681852d2de7099b92119e79c0e8a35d1378bbc41cd73bd0e7b94a1744da4e23ddec94a90935cb911e7892742d075c927619c6434d1824ad5e7b92b7992b4a45fa6280d16163c45d88f3c53ebf30cc94d8304afa2a3c6ba26f17784f8ef529928f1031d70752ae5a75d)
(k 7 10 0x2ecc1216813c4a6907051a04bb9ebbc9b808a6bbde2a503be0e9538895609613bd0229ac114d77a3c41d1e40bce424849510b3bc57c9de681075a1d024ad074a8af20eef42c9b34e428f8084dc043ce424ac1c2bd3b15f1383bbde2c9)))
(br 158
(br 46
(k 7 11 0x909a2d352c0c6b821c8f5c956d352c3c818e91ae990e2779a4b9878af83bc47595118d7235d32648b923c5591eef52c04408f2bba2614b32626205d6691562add64b897799764fae4e22bcd7295de294206d72ed0e43d0147ae5a711)
(br 54
(k 7 11 0xb91a21d6f313f033dd729b156ef212212ef8890121e6b85f90e8980850b0de709075b5e1215602b99aa0461a266ba0244c81b0cd778861a26f10e678ba4d21a64dc6baaddf111567d8d3879af4d84a642e5e66887ba065d887a3da6b98888f0d15585da1d729b3be0234c7790369cdc11f0369ae5d2a5)
(k 6 9 0x344892549092a186e93c4d710f47c269a9910778888a033526a9584b244d542688d33bc559a6d1888d13bc5060688b4dd228c8524233c67a266a8f1ee77aae02a5)))
(br 166
(br 54
(k 7 11 0x253031726b8d74c88f2e54b0b11e295730f1ae176e93454a3a61e484bf14aef83bc4509a23a474a462ae8e9f1df0f156d74c8d32e4a109b79b454b092564da0e2bcc311e55c25123dc778ce4f8732adaf0938878b5c6ba12d309b7989b6bb0dd220649de6ab688892542ecd3439d227dee9b12e4f92a5d1d423da64da957311)
(k 7 12 0x779ae3acaf35d7e3be0e950ab759ae34d4ad11d6939a27b92b7d92134e0eb917e24ef3172345e6f7888bf344d71766995e7bae4698531dd7668a9616344c308b132d339b5e0635cb987ba4778d3839031a707509a2f924e388bf41ddef1))
(k 7 12 0x2fc9b4c4b93c4e910f40cd342dd3290a1344509e33574a94345563a5e21a64db443acc37d887bacd7809e753112808eb35c9b3cda2abac84d8bb3461669ca426d86225a668aae623c479b454a1a2959ee4ade7270ea2ecf752a6c26c3a9ee80a3d5621c8f52b4d7311)))))))))))
(br 86
(br 134
(br 100
(br 87
(br 125
(k 7 11 0x2a450ce410ea1328f238880afd2f3ad144c4ea273139a8651c44c9841950e418f6a122e464c24d52f279d68af7232778c23be9709043a853ba2821d43299a9312967ba5f355544e542988499372f80d14ea28c8726cb7ab685a8438cc45f8755185543c064b2710e20d2524b1321693d6eb2194754668a849170eb0b14b85c1d259884eeb2a2bf60315)
(br 146
(k 7 12 0x1351455093b809e2fd3bc9b1019a9df4b276978a31e46ba5b4c808a2ab2a1444a2c065e3f5275fcac455364ac229ec50a6e4e26c7b24ca2a85117788ed14498ef4cb5c26cf64989b4cd6de313113889fa28b4b1465fc9e030b)
(br 132
(k 5 8 0x3aa8497946a5a2a712b21d6b68ac049a9354d9450f73514675a1c4c32a2a40497a84ead3)
(br 139
(k 6 9 0x1ac8321c85a56930fd979013beae8b1ee23c9322de26510b52dde8092b2630b7b9d450a2250d2b287137b885a851177841912d328aa5a4e47cae03350f14065620da6107acbc61715)
(k 7 12 0x9bbf43ac04ef1fa9b8a29d6032b09ba03455f9ef0b0757b81d68afd3be462651528a989d6168b113778a37e89ac4d0b7b8a29ec438f744d2f3a8fd3de8a7d1de42dee42dfa8b5093508b264e285bde621454c8f7459944b5454da96958f785945899d6224ec8723a42ca1c4e8a8aa65e34f)))))
(br 107
(k 7 12 0x932544cc0c4d86f2a52ad325e4c95744440e4e85cc43a8f2b13c43c8fa2c4a2c44ead392858c0d1316252c58cbcead384a5c6989521e4a21c38a5612a311377895a2e85d2dfa45c77c4e125149fc26062165ba265190b5fc0e6234c95a1689c0e2223a1df1d4ee4b032768bb4de28b)
(br 77
(br 69
(k 7 11 0x146252a32c46b388553c8573c52a6f12f55c3cc54aa47d2a1f68995cca8707dcbcaa8a88726278c4cca4aa6443e46859397d90b43d2f8191f06197a1f233ec3be5f03848ef2031514f379df0343cb093529f452076197c262675)
(k 7 11 0x1254c90d4b13244d093a984878871edde97c0c92bc40863c63f3b4a4a29d64a33c7584b4c28a6734cfa0c7a79f655438750ce63bed2aa91454b4d38983aa1c515313aac4950ea7912a58877c4cead39294b28f030eb13097c0d133ac545891320e2bcbcead384a5c478c24b48ec0c78c4c83a26d33786f1153ca3df60c27520e328ae6f1133aa3c2547580c7c89b3e12a3))
(br 67
(k 7 10 0x265251e28b08ad2d2e5191915ba592efd45c24a788b928a326a77a2cca4649aa4e28e86710f645bbe13030d655d153bd2e0559ac25461427526517548974e51521e97c0c1c4aa3e9114a931405113aaa48187b9ca5e52e22ef45c4c638cf25ea925297bbe0631ca3939ee23c6d07bcbc9e8b0ae329193f5273aa8e12fb)
(k 7 10 0x7e96e8b0ea9707545bec4bcf74b897bbd170311e1d5161d52ed30995490324d16264978ef81a2c2132f4e6ea3be5a973a9431a68f1034c91ea9111a7a2e84a5c8b869cbc7ba0669c44ea8ba2869a3c779a6788ef2de068b24e859035b8f1445de3c4b0a227569a5e4b13)))))
(br 88
(br 107
(k 7 11 0x2dd0b1354450eeb13a4d89f2760621c9b51b3c4e883c8c93c4d2e49d0744d461f48525b1141dd61366f44c1bccfa29c442cca4450b3cc9606d1126206714da160ea9b1bc93778751e52725b0b3bd324650b1267110e953be2e1370342c1e606ef9292f41c8ca529ac0ceb84aec9287d1bd360f2ef3c483a5f094b892a7c915b8971033ad2e4fa15a2d3)
(br 117
(k 7 10 0x87a2c859174261e8f9350bf1126b0f2231f43aec88889becc61151ca22991594d62a0e6228b8583ea3c9ba268b5bafc4790b4983892741a7e8e23c5164e8724e859a685ac94544c4290620d1e2150f439a84e54543c7c3aa7c1d53e42d1e8328b1324e4652728a9ac7d1342cd37b97e22d1)
(br 132
(br 105
(k 6 9 0x28c9f22c9da461dec79a93b5ba446783c88b1e6b33b0f329378949d4cf918771e443d167533e6a9b)
(br 129
(k 6 8 0x147276b71365bc8c7796e439154da84258de5b8add14ad8879bc549591c644386f17693778ef3453626ca15bca45f8937796e25e3f1bd363bcbf33c50d2f32aed0f35)
(k 7 10 0x8b14645a1c9b0877e96ebf33c2d94612efd45b1c50c917c8711d47d245fa0eb2f0eafd19f074daec928919a897a86c725ecf388454e951b3d3622c45bdd6e2529788b22a879ab1ddf131de7b9a2678ef1f493a1c2529ac9c67c8d0efd6392324f252330712224a654d86543cbd76fb)))
(br 137
(br 72
(k 6 8 0x16f030ab9288b5bbdc8b9e27d88ba22f185899157250c62bbec78a2dde12c990a28b5bb1c45877cecab9288fbc62e22d6ed3)
(k 7 10 0x22ccf1f640cf73ece233c67bdcf1858fb28a8b77b1c7d87bd644460745388f785b4428d9e4943cc54509313c9d5a29b1ee818b740e8a22ca38a8f716e8b5f84dbdd031038aa8d9e25a4ec9c7b91578c2c3c8929bd3a4bd16ef1324793a45add8e4c48b9de78d6428c9b67c45a67d))
(k 7 11 0x2168f1254ea4c496167da1c20c7992aac42d3b92adc20d5626485c956ef70a8c96062fcf1858ef2b3257db1c2fe067e9f620c495354b9e5debb22e025a5e76ef2ac9dade4ad3092a8d9e3bc2f92a77a64489113e8d3acc941bddefb5d8751ee5f1473712b7ba07256888acdc81c94cf037c0cca0ec9925e87a2cea4a8819e52d206659291533c9799f2519e957daec45a4a68b4e629b)))))
(br 76
(br 74
(k 7 12 0x81bf50b45b5c88843c4552eb10b424939fa859be621e602789451d685d8493a166f2b298a8b4b88abc6b9360f29b1bd5ecf079079a6c8c3ca2698c45364c48590191d347da5649e4622e171157b1c404f10f243c9d5e5447ec44f16b87925b11758791ae17e677595e2bc9b3cc468a21c93a167eb5c3cabc21cf9328633ca6e6209b2bcf34d25a40cf932a4c7c87113679a6c8e12bb)
(br 138
(k 7 10 0x17e97c9d0917eeb0ef49e4a43d559787922d095bc4c3c9227883c68b0b1a278c9d5e206b73be1228e22d6ebf75d348190e3c8bb0ef74a167da464e1f72724ed1107495f73157826c8781bbe1225eaf12f57b3c9687d1d542c708b2bd4296b462729)
(br 146
(br 95
(k 7 14 0x2eca388fa7622eb048be440de280aa31db58fb3c51d2ca3aec2f9a3880baeb224c8ed4475cc42bd26a3bc6865518e5d857c064e24e912bdee2447ba4e3929711758eb35c49a46910f248c46070b212177235790b40daefd1e243903488bb42d5eef2168984990b3ba460611181b5d16404f10ca3e94742cee9122dd6b7)
(br 123
(k 6 9 0x9b24e85abc3ba231314724e4e50c9b8891185bac216613ed3614557c2cba2069b42e2211340e229b5bb1c4d93a3ed2b42d5ecf)
(br 137
(k 6 7 0x13a57c9ca5a4e43ceb8ebc427623031118195ecf1e2819039490928f277c855c9c5163ef140e22c7)
(k 7 10 0x33c49e167db1c23e914068a49d2d88aec939034d89740dae4452342d5e50c47c2c85c45d649c8f8ea9b216af6386bbbc2fa6ca1a1677a5c6f15e6b9ed763ac9b49c81c2c8f9274751185b1cad9ae4768a88aed0f4b093abd9e116872bc30a6d2b6381e5370124643bf4ef49d762c3014a42ee4e9118e678fd49d115da1c3c98e1e4875da6e072f))))
(br 58
(br 162
(k 6 9 0x7b9d7311365bb45011d657a843acaf509a215ea180c7440dd217e7490389d54ca14b7595ebf15ec72ee5a226d71fa11e16af2065da6cf311)
(k 7 10 0x12750d246891350ca4152bf1ae5faee232d1033ee4e24eaf3ad7e43ca8aba96c9c26cf303898eb24e8598eaf0798896e9b7bcc4186ba3453a16ed710193abc57622809a29b3c89b25eaf17e5bbad431d15e7ea4e819032bc2bc9e88b1e264745dc24889a2d774822dae44dd63bd5f112857f55))
(br 50
(br 162
(k 7 11 0xf73ad0349ccf15e42c9b89b1c8985fabcc78586798f0b7b8d726e067597c8b2164d9ae31d0313645bde2675adc54511345d62dca1226d1544418e22de271181885a851154481a26b77b85fc2c89a16e915244d8f111765ac85c44a895f236396b1d657c44935fd0c6b9363dd1348adde31d)
(k 7 11 0x21e93bbc89a4efb1226b8cf89c0c2ecbf83c24849d643d0989be442d5e2fe0612e6395e873a457afe4e7590307b42e4e75abccf24e33d0b96b1e27111de89a4e7591349c899d35b1d2d7788a1a5e22e22872a28899f13222bf81877a86871debf3a6131d))
(k 7 11 0x42d432dd2f47c7b82fe2ef1579ae7596f2b2063a4c778c8c14357b3cb77b9f63dceb2bc9f95ec778c9c54501344a249d07206b716f433c90322c48e4eaf20675aed4222cd12ec938bb85ba422c912a279b5a9eb717631ed649a465bd0de31d))))))
(br 124
(br 103
(k 6 10 0x2ec9288568bdc6889549576d71278b9279292768abc1a24bd4315638346729b2a5ee13a4db461e21268842c94faf7156c726a455361432524b093da8c3c92550abe4f13113638a94249ac555efb)
(br 91
(k 6 9 0x849af2910f3dc3c9ef27689af2b09b2ad8e1268518e7ba440d2854d95697688d71ee87944ab45c4c849253e916eb)
(br 85
(k 6 8 0xf724eeb135848ef459f6c721e11f4b9e64e25f277d838a5c9124e878aca6b438f9e5d649c2764f1125e931d64be4e1226b87cd626d1)
(k 7 10 0x3eceb1161c6121d55e951233eeae52e0e0eb09a188e9bd09212fb97a1c212938ee32a45761d42ea444952b3ee4e55dde6957afc9792f939137b9d626a692269aa2a711d55ed103ec9dd61f63ed2b579af3503cabcf795c9c49dee57a6c296519ef25938439467121e799a9250d285093dadee75a1bada29f))))
(br 136
(br 58
(br 117
(k 6 8 0xbb1521955e21c8f28a9f3c91f2be2613c32abc8f117ab8479a48ba3f4569a7deed10be3e9f622d5622d6ebf)
(br 107
(k 5 6 0x85a2693bbcfd12a2de4a137a2b45d22fcd124ea3b3e2703)
(br 87
(k 5 8 0x4e91252ca29de6530afc42deed127c91a567d92d3ee262a49b0a99ba5e89bec3c88330c2deecf)
(k 7 10 0x8b25c34d2e3dd0345adc40d3a3dcd351b3c68a167b8389ee3cc948b346063dc4292e63885679c46788b63bbca989a1c40c69bde4a28a794bce911e859a6f76888b4b440da2790651e6072f1a233cd18589f0b6cf7dbde621e4ef0d13c87997c0c33e1681bde3a1167db1c3ec7d7bb3c47ccf7b9033cb46269b))))
(br 52
(k 7 11 0x42dee2268581b3c5799e639a644dee75c5c2a5ee579d621677c4d8e1517b95181c4c5492aaf67bec328eb428498f74b9948190b44ceb7ba14bed11d635d1349d0310a26e26f768adc75a263adee25c79051a7c87758d344ceb7ba15a216e85c0c4896ef723e8590b5596eeb29642e4eaf5f8d311342bdc6991377855937131465790b0b7bc9c34e266bc0d9f25)
(k 6 9 0xeb8b97c55a2c5790e1a7174881c526af21c55a44cb350bb6b95e489d67d86baad169509f2add6254971de55a2c796b8689c49f33d5e3bc518bb4b8bb459c479438f1194bf24e898ef5faad2325)))
(br 142
(br 58
(k 7 14 0x19ea310367c4c10b2567bdc1135fa2c328f325818c724acf29e92addef31171819ee2a22de2615ebf33e167589b69bdc5b9d6216c7438c74dc0e4a15ef73ae2e1bc69ca612a11d633d36698bf0eb84adc4be12cf3c8d3256f718e4dc0ceb13557c5d0950c0425dd62a60640d511d7092a2a1c04f249c1269b92a03039782a526678a11e56f03899d2d1)
(k 7 12 0x850937b893544a19ef01a28f74066b17286206931ee3ad7eb74893516e8580c247b8f748a021ee8187b9033aea327558eb5ba4493a0675c057e10af740c85869a1607314059f2520225c494f29f24dd628c5b92f44ccb450b724cca0ca934b9463cc9606d1))
(k 7 9 0x5785bb1e262edae71040d6f133ea8422dae226fb5789b6387dcbcbf5d822cf27ba6c45b5d6f310b73c8bb30897aec7badce209b5bb1cbb50c2426303979d224cb71039292557cc5ee4bc26c9334bdc1372f4989b1f56f038984996f2f0932dd43130af26d265bbde12d1)))))))
(br 142
(br 120
(br 82
(br 104
(k 7 11 0x80a6ef385a2c85abc406968c8ab52e16911364390f42c3dadc41b4d221bc612171f16f0f1366996f2513b87bcd161166157c4c11937cfd1649d19578858ca36a2c93a329187ba46988f4d90b34d22a3)
(k 7 11 0x4add277aec5b9ee438a344ddec71253c90351a260af1be1650d1987aedd244ce91125da8ddf5d1ae21e81cc52504f47d8f01a584db1dee3bcd328624aab465dec789843d0b9f9debb749b4518f25d899c4ddef9))
(br 100
(k 7 10 0x45c3ebe45b88754c0c549171fb5b8a80e50aa9a2a4b0128a81945579134d850eaa92c0d0eef22608b81d54ca3f62a10f0f4acef25689a630326621d16f945d0a4fcfd07ea2d0e51c0c3cd7438885266a59c51624e7d579313cbe64ad7)
(br 76
(br 138
(k 6 9 0x31cbf7e9a648d13174bf54c0448e7a5fa26ef15e4d877aec5bb1c8712b44d2363a6cda2162ee1e550ee4595e4d99552e9057c2dd2d1)
(k 7 12 0x8744c899112de06bf1366bba42fdae7790b216ef7491c2fe0653c54cf6263cd230b721caf9b8bf26caf95c2c574a963c4dd217ea98088086f89c0da3450873dc8a44c63977037783e67abb6b9131d6ab35c7789d3dd263acd75bc0c2dcee88d74758ef2de263f5272de06f95f90f16f0320287c9c5792387822caad726e073d1ae40d365789b2dcd33bc4da325))
(k 5 10 0x1150efaec945b8bb7788a87d15e4e8b7459c45b9e64abf6b893c9422a9189adda2f9))))
(br 99
(br 82
(br 119
(k 6 10 0x81c4491a07010f6455161327b10a5da2c91a6cf32f1fa8a8264f27b2784333de68590133c444f33d81a1c8f9361fa8ac8cf34586f5d87b19e671033ca1c439be16a3097a85418aa2313)
(br 104
(k 6 7 0x6116f1514648d0f2710e89be484851c24c212287216a393bcc4790b26d0e16e69cbd134885526d4703)
(k 7 12 0x21c1acc28b14244e822de6645dee850f647903439032ec9591e3227e81a1d138587924687117a5bddfa48ca0a4b2b40d366d22a81a82454a1c9cfd8b89ba4e97bcc97c0d2384d2499a2248c43c0e4a425e648cb195ef3238a118457a25fa44d6e48d364cc84a2efd24681c96ee52d0310e18557331fa23e071717681a4709a1cd499a2e928ab5b936f9)))
(br 100
(k 6 8 0x40c2a5f3130af26c81a1d4222c81a269b42e22ef10a928891127b24a8aa655e0f27b265361b48a8a9918991ac9b8195422dee1f48b91a150f01)
(br 76
(k 7 12 0x10b14210e6f2deaa14309122ab0a184c0e4a2929117e43a862a10f5525e42e072588bbc849237e913444ea48c4dde71144e8a1fb310ef79c4426cdaa18aba409e939e55e4d85b8ba4525aa9a282bca5c9c9b979562445da1c9b819b49389b81be64a1a6959e691a272d2862b0110b8892516f137c92524a494f32724e5bcb496c5602097a6e02929e442e4a8716e4dc4e06d1)
(br 91
(k 6 8 0x1010f2d1206799f23ce03130ba3dce90ab74c24978831de2674b44d29122644c898617bc042862640cf2d1202849a2e93a901143809d3091d23cb44d29b)
(k 7 11 0x809a2f922a3cdd222309778d121495c56026910911184bbc37a130134911207017c9272a42ea47010aa54c0c4d4aa4dbe5a287088c2d0e48d3610ea14465e2827d26e262a444abc4950985a1c1864a84a6e021df0926dd215285a1c9d24e85a3c3c9f29b689d4508fd3bcea2ea224d489bbc41874c262269115809a222d2588975223e485897bbe07090ea7c81e4eb1181b4536ab)))))
(br 85
(br 104
(k 7 10 0x44c89a5cd305ba2a9716f0f89be44890f4589314543c44444ea9b0eab74bbcc13d27456021b48b10193a4438a5d0e404f90691d53f3504fc7e8b1111580974f23e49cc7c4d5f30f89bac4445d80a4a1473ca6ca59e89b0934d8f22ec9426cf3019788094f92a4c48a9422ce31143867a327134c1852249adc4e9473ca6e2703)
(k 7 12 0x3f45292244deee926a9f88548c048990b1370107148937137b92526509226ef29606135849e4808ef84a14445329111ea569b3c47e2e8491e4cd090d37bc95d649509109279142ea2d0e22c45cd4699a5d2c101d50f11858873f66649c93c2c5b90b137b9013bc4050a388be419142ea2c49a2244d015ba6424c3ac451687819013e445602446067ca2c80a2244d015ba6421503348b74cc25d6bf))
(br 78
(br 76
(k 7 11 0xe928b011a65791381848c0dde6b91174b3c9c89342cb7a59416b889c45017b854a4f2b2230b578a2c0480aa5d62aa92b5d412263bd13aa96f52d0992a45111d62468b0181afc0af92d6cd751492c0cf24065e494549a745898d73cdd2d1)
(br 103
(k 6 10 0x12257a4c0f7452145197f2534874a84eb0903dc9340d43257c8755552520634d037795345889f46b8f9388e90af6b8d781be5421a681c4caf26e226f02bcd79a93c51a57277c8930d7899d606d1)
(k 7 12 0x40c23def0110b3ec4ce93ac26a92be4fd9790f899d2d71ee44c3e8f945a44388958df0745b5e064ac93c2d5ebf0654d5f24cd272bd033ac0de9b819d64455f133a4ead111109aa14d3097588cc2440cde3e4749d612d7608579ae749d5a29f101348eb35cea1f43b8de0ea4b0ea5b3ec0c3aa2c7c89d90a698487545bad7eb7)))
(br 71
(br 162
(k 7 12 0x1530367885a8d137797e42d1315f2b0d367bbdd3411d21034cadd7e1d2991de74a959e91089a4b070755fc660640cd377c444897e28c91679921d4a59a82aa64c954c0449a2e9a8eb080cad0b5790175a4cea40592c123e425e634c49bae0e079c9d4aa30b71a89f0eb93a64aa3ac939a74b3a9e60206f2199e1d56e7909b52a8e06d1)
(br 148
(k 6 10 0xf740c819eecf34cc90fd57885679925109b679926121628e99678e91ee81afd6e910753e52664b0441dd242503929073a62a3a4ead1)
(br 104
(k 6 9 0x2948593e233270c28aa4f0b52a8c28ce985abc2dc991d602d313d304a949857a1c808f3ada3e194614646985a8d4aeb)
(k 7 10 0x794b50910993bcc968e92af0184c2c95a1644c92cae02f7116245ee42c95a16995787ca121d47921602b775afc758f93de623e52b3be2222a85a8cf70611b54a8aabc1b54a4be2a4d4f942bae02c90ea95899295d216e7524a215926d2a42dceb491923acd6021fa84cedded310b216af0289d6027cbad2642c42bad92c1))))
(br 148
(br 43
(k 6 12 0x21c4268e0a1779fa6d2a45dbe479a16d137a6442d5e608f315ef968907216ef08abbdd2f320e77be576930f342d331e689a5da21ee9169adc6ba3242c4bcae4a7b9dec9)
(br 100
(k 5 9 0x24a0b75fa2ca32a606d71a62a4d721c37a6e070728222d42ef)
(k 7 12 0x7cb5c9ebbc8386f77ba43de8e1b457aa4debf1f242dd2d11424d959438a907b549a3590839d857977073e5033dcf7474cb3c6b8f90ee3e67b07438fd1e685d2499a16ef74879abc838fd3bdd2bb226438bb033dc5492214383a1d76f96786ba1677a2c38abc3f50b838bb42dde915f885a2c4891654c0caf68a4c22dae22c45a4d22116d76980fa48a2df3130f348ba5a2b7)))
(br 104
(k 5 8 0x43a94519a634d0b578439272f126af75c1c24ea5519d6f311633d46f9)
(k 7 12 0x133070a37e850a949908784bcdd213252c250b778873bc9eabe0ebb1163e4f71221df714d622af2167ea0ebb4987bc2d3d1fa2a5ee759dc7ca163dd2384c9c7c857a2d53114cafc7b869bf44cd16f96b8d3142af212eb8390b22cd377b24528853787e9f29b2770927e96a130b4390725afd1fa97a0e23285a6ae9126ef79c25763bc3b937076990925e6b9d2fd57852c43c2e1242ca94cba5eecf))))))))
(br 126
(br 82
(br 99
(br 119
(k 5 7 0x48c1ede61ee46505f72712f0f727799277dc242c612254478bb45ac6333b)
(k 7 10 0x10b2461b479888794d64a40c44c2c87c8e83310da4a9434ae822b2954d64a0bf3f256af8bc9c2ee2e938bb49e1649cbb91c24a088b8889ad7cafb091140cacd75359888728c9a95d456b33109ac7d0e7ba84458cf1bd0e47ac64a2069390e223317b9b4428c214461518891b50e33cf335809590611e6b30108b37ac48591e42d5e1bc6767d041d66257c452afb))
(br 120
(k 6 8 0xd723291ba440e4a0da8728e0221cb1778a4c9447d168707992a8daec912a748839d3413e6623a4225d26f20274a1e7612b87d051122a21e1e8fcec5194b10f1f4ac5daebb)
(k 7 11 0x22c10eef10ed745887518a11df1157b2420da64ed0b12afb578832763a6168751b3c489422122be2e91ac8cf2bc6795efb06f8bb5c50ba43a90674946efa0aec245d224445df6f734c3cd36406763a493c0616a3678f71de7ba2c4d4809b5f67babc2c3357da02a364a3c4588b6b819df6f70f30334d9eab)))
(br 107
(br 100
(k 6 9 0x931254453228c85afcea8b14681a1c24e566994652d2b42d1615e9321c8fa7a8c9de0c2509653592a2ccb2911f45e8a23e2fe571145d0a8a8bf08522c43a8e2f450bf229f64af1)
(br 76
(k 7 10 0x2829d0ca1964a3a94f15d2b29176f122e3a4959489292b0f45de22ed0367894cac579293c577171295dc2c3c49da0883a2c9d94c0d7e9310b8183cc95a6b70d340e6221cbfaa840eaabf3a857a06bf2ed2b11)
(k 7 11 0x13f351d2254e95d90b2bc83aed035fa4c206bf45adc2dc40d162fd5233d2b3732899afd57110932dc95c4517b2828e4f1719e2fd265bc0e4a44455c3e6a21c6f0953c5762ec9d6788bc0d7e932dcab2282fd27290bf4999e9d2aceaf9)))
(br 87
(br 100
(k 7 10 0x12510efb3bc8acdc32a2a28cea8f119147157db1c4062a92bc43c495a16c78093d2fdde22b3722b2910e1f67a42d15acb1df7270ea07d228eb5d3e64a24efb07563c066b092561547b9142a9e47d21642d8e7b9d602116651d47909345afdde07b0aa87639c4154ae790ef2c87b26493229529a9944d5277b9234644bebb112782ca6abf8a8bf549d5f745)
(k 7 13 0x17e60a4c4c479a1745809de55433cca4798f3117e2a4796793f457dc449185fa4ddef91d27c83ed0732a54e9949e23cc8aa2efb678fb455170fba2a4f0b2167dc257e27480b1ca918e78a5418e957d89574ca4f93793d032ca52afb40494a0e80b3c495319493abf2e25492a7791525602c7919451528ab1c8a9533717663a5493a7aef1150eb4563c062299))
(br 132
(br 58
(k 6 11 0x10128c88bdcaeac4aa9def905599ca3938ef2ad2e21632a8d9e25c8b146fb64891bec74c9c91a5d8e182651d2c75da1c48d462469711ea3648c969851b252725d8e3bc9499474b1d769b)
(k 7 10 0x304cf126bb063a1de6ef23e88a460fb3a4ca45a2845284f992843aed2a99055914f942877aacc7574f9928ab31d2a18e8ba46e917e4d8bb0f225d2736b1d0efb9aac40ca870e23e9168a0589f48b5d3e64a42887038942652668543bec428f243c066ac9))
(k 7 10 0x12511445e565d95626b177485b2acbb779254d5f6b1087328e96792548cb73e46516eaa8b7929157e991f6889f233d623dc3a652bb12a749113cb1d3231c639e492a8c4b962494f2ef07963bed921f6c70c77dc44f912a34c8f8385db3df6b11ee698871f26f252755d8455d2b712a255f71163a66629b)))))
(br 138
(br 82
(br 99
(br 119
(k 6 10 0x91bec43c2c3ce023cc92c2d038886f5188b588a11f679d3c37a250f092467d85d9bc7b79c9c215360fa65478991427d43879becde264ab1f32f1354b4be37bcd1713)
(k 7 12 0x2ac97a6cb789be48991984889a148f69c0c4a8953e64a2c43792258a5479c4e3226295095344b19d95d4d6268f0652850ecf0d1519414452a89abe16494309a2a319e9508b4b673134dbec254f97992344e5e0f348c8f0925f271e7138c84a946fb2130348c45a5a185093449997c4d364bc1326f45c4d6f01))
(br 120
(k 6 11 0x10711749037a8c80a2d368588b9330769b24838799bcda43cfa3c836d363221e3792b57ba6162bd07698d777aec8590b34d4641c57be6261b5d2d1)
(br 85
(k 5 8 0x1031137c90b2de060da87759134bce922674c2c89add16d1206779a2d3)
(br 71
(k 7 11 0x81c667644d362330911377cb616a30fb58a022631326288a8c45ac6161628b1f2a34db2419d0981841ac5d63a5221193a9d61d481a5a6f9dac42770bb7ba51623e97bac7da073b1f7272069b24a19c6941c2d460e97dc6474c2d5ed10ef308ef2b2e9888a3107b7ba5a2d3)
(k 6 10 0x859f61bc87519a6216fb57b2477a0e3bdf63ec57c1c41cea8bbbe823a66abb10e25e877590740c6996f133a485a1d162168751885bed5ed121634e0e4d443abdf6cf)))))
(br 100
(br 107
(k 6 9 0x3792622275458a343c0c21d4642516f91354650b45887087278de27313878a942cb75fa2e07290a31e48592907494c213695a5c44abc95b4cde2dc5bc3c1bd525bbcd16f1)
(br 117
(k 6 9 0x27257bec57c1c44492a6e6183931152a2c44b17d9314243a8994250e28d0f34d4c3c84fcd4d22a4d32e9353ad16028f01763ef38084aa660ef1)
(br 87
(k 7 10 0xf11368ca1642d1e2a4d342de307212a28ada56f312b22de697c4c93a1323638d322ea978c0443a6e89a4a1c48344d251469393654a6b373289ac2c518f29b10136aa51e20c8b23c1d51ebf09a8e2893d87cc9c8bc2d353aa8c1564e286324e450b3d3354a1d8efb)
(k 7 9 0x63bec7dc9c40cf33ed8f191f631d0920281a2c63bee324249c9e68b18e9cbee6a3ec8b54c4c8193243d038984ccc5e240e124acd313284c4c44ecaa6bc481a4e12b238490926626c78088b08b3793f949013e51ea32be2553228c4cc4d1e67b1df69b))))
(br 88
(br 107
(k 6 12 0x9ac24498de26aa343c0c7589aa1d46f918212643a460669837a6c8720e935d8911de9aa1d46212bb3452e09b43a8c3bdf2bb2bca41f29768aac464ef5d9a6f1)
(br 117
(k 6 8 0x26a78aec20f0ba3a221568b424fb9a8428f28f0f23a91378a2d6ebf08889ac4e5e975590b24c4da171121222cea3ccd51ed1)
(br 137
(k 7 10 0x244789352de068b1564d477a46060fa9b4b49ac2546cf0875185ba2c9a9369707d3788726d9ea39493522d56d10fb7c9034a63285847d1d23175de03cbbd228b4266ac134c77a162caefac8859d64629efb15645cbc1d46d45ce66a08345974848ab45cd5222dc48d4648cb7459d420d2234d461df293e477bcd165d1f65b8f377a5a69d94fac7)
(br 132
(k 7 11 0x2eca319e4d867a8c74aed0f3516e698cf42d274d5f62846514f21e6693d55de14683beda3290ef8584b25c4d52968a8df629a9a8d185d3c1be329a96f3b1de85a1c464ea9b81a3c1d5de6891942c5fbbd1626c6899e10f355fc6443bbe0669aac748837d883778ef1f6778ef3ee9e3ee474d3e9112329a8f3222fb77d3c9aa168cc8d0ec7)
(k 6 10 0x79ba42ac63aede6ef0572ac25a3d824947c8831b45d92cb42b8ba3e4c6c163bec5d8a0a323c956d1818bb252d38389baedf617669bbcd11295dbee4e9b)))))
(br 76
(br 99
(br 137
(k 6 10 0xd30fa7524e779a64e6166f21e93a16779a72324e494f3858672bc8b779a65d0fa4dadc509e20a9799d539a38f11e3472e822ddef3918e92a4d15bca4579162bc8b2e8af22e4622d6ef9)
(k 7 10 0x4bce90f6bf1013ee465f9d22fce94bcbb2d123117114a8b720693c452374a6c7ca027789b4043789b88bbd2a3bd7e284779a64dc45d3091f23ccd309b93c8e0252d5942ca921654afca0a22957d90b11143c9dde4ac939defb1f729152939de69c45d2af))
(br 120
(k 6 10 0x5d4ac1c69a5685ba4ef579d6bb22620f1314b83a230b579112ddd6bf1a6758d349c85c1d5e2be7a11649d5ef90ba2be5307898af1274893657ca5d2d1)
(br 85
(k 5 6 0x5bafc69b44688d188a6c898ef8190b49c93a26b76890b44c5bc0c5bbad7e91)
(br 71
(k 6 10 0x5ba17030a9888f928288c1d015bbaca3a223ee4e5051185abc54b3c3be82506022bceb88b4c43d0334d3640493becd342d5e4bc930d397c45d6d1)
(k 7 14 0xcf0b7839debf226d11a6152fb3bcd157c44459d6f904aa6df63bd7e216e924efb0e993bbd766984b8fb579a71368825527779d221c4aabdf6bb1520ef41cfbb2a469b5d9a62ca2ec1c54bed5ecf10389a12152fb29684bbd5ebf096a5c8b34e2642c899d2fb57b44cb29)))))
(br 124
(k 7 12 0x4a4c727cab27ab716e33cd147893b04d1558ef3ed8f4d1ae182ef84889b1df64a491a26b727c43a263acf2ab68cd41f668b3e26345d64ddae2266bb3d5215ed13049f20268b3e4e3ccbb3ec2ee5278b5c67c4dde0fa4a4799f517133ac1e27b48868ca4f145b5d6e5d0bf30497a26d194851b3c939dec109b3cb451e2bd0909b57c4d8e34412e9b68917131a2eb35c1a3139a8c777c255675)
(br 136
(br 58
(k 6 10 0x9b0fb579522bda20d12a516d75b89b09381b5c33df6af9b99428d0e0f2d14d8bf5782bd0e3cb45d68f1a234c40cd33cb45362fc22d0e34cf2d1758ef3cdaeab1de1f7310fb74c25364044abed5ec7)
(k 7 13 0x54b3cb71033acd3688d16796f450d132ca44396ec707968aac5b86896e69c24af09368bad1e3bcaf42474add8e21c790d36bba4d1255574d0ca4f927424c10f2d1559011e43cba56f350fa157013be1e2ac55bbe4a21669c1c85bbc42ca913eefa2bec749def15790b1e425c79abc8b499945d9a6f11e669aadae126d13c4459a269aadd65d))
(k 6 10 0x689ae0874258ea1304d19aaac254e2508d71f6af5f8af2ad8222657bec6b9370368a4c116a9116d189874b45360bf308e268a2daeb7)))))))
(br 120
(br 82
(k 7 10 0x10144d161f31f51a6c44d5e40c7cc4d16ef28a9393b40c4ca7622d571377b1c35d6220648e1ed708787c1d360b181ceddebb0446b61bcd65db5e0623d4d12a89a64578df1783b4c83a1e8193634d462dcd316e69a445b91657be62645c51e268bbe5eed1)
(br 100
(k 7 11 0x10a45b5c44d5e44d16f90c722c3bd1687899077588520687a2dae950af206146699bd2a9b838939a703037a55a707123a5c3dae40c4b9162bd123cd249393669a5449cde4592757be6273112a10f131461c5163c90a117699ac45a4d2ad781a03450818b187b5c818d36bc1d132c927226ef226d322825daf2720e89a6c6bbbdf27d)
(br 88
(k 6 8 0x40cf926c889a6ef019d16911f58e1de8b18e7b849bbd167d1f20ce8b7788b5ba457f132322456e698319a691122791114c8de8710e4990f4d9de699f576d7)
(br 124
(k 7 10 0x7bc9d033bc57c1c49e2e2229b3bd7640cb71d68b8b724e07275fb5c688eb2ac935f83792655b442a93a2bd2655afe4e12655b4536254ab31dde22c22cc72aa6c4cd16d71367585599cf76893345a456f13)
(k 7 12 0x44dde69d7448a5463a7a7b97e296c72fe4e2fdd631c50606bf898bf17669ca5116b85fb5c6996f1317e758bf6bd34758ef31c3eb4e262fdaf11ae8c726c87a0eaf03cc0d0f5db5c1a70757850e46bb34daf294452a20e8192787d04a2a0e87a0687091b5e1f3d15e93bdc2dcca2073d49caa154489367794c4da299)))))
(br 124
(br 147
(br 99
(k 6 8 0x578d1848ef55bcc608af8b8c12fc319822fd575984bec4898284c0c4c9224d84ca6cfb8489b54c634bd5e60844c249cb055713)
(br 85
(k 5 8 0x1093acf748afc4b52e2225bd3c9f3c8d73ac914eb4489889bbc5fc0cf74888997f39405d6c1)
(k 7 11 0xbf33d47091361470196a124055e2444da8d9e3ac2656e912bd7e1d657c442be5675c5d092130368880bacfb0853ec4cef1d63ed623ac89abd265560a3c89a2e4f8fb2268bb5d621f424e2675d2475a0c898717dabc8995e1bd11282932de06445d6995f92b0f64dbbc0e27b8987b81b5d9e27c35caf8ba265515e2c4934dc2449a45a29d)))
(br 119
(k 6 9 0x31c63abcd720e0914e9ecc909664b0422e5e32582c789ccc5792e2bdf633cb7a3e970c989abe9632458992c1999133ec8fa6697638a11e435e666526697b1d7709)
(br 91
(k 6 8 0x4cc31e22f7137030f779897b4607090ab998ab7b85fca43dd7eab8189163c4c116bf1169d81b5c0f755afe26eb)
(br 77
(k 5 8 0x1d70144c89ce463976758c72ee2283cb47b8ab31cc94b92331d7709097aac8f6890944d8f03)
(k 7 11 0x10343b44999ee8187ba06bf33d3a40d5663c4c4e91f1a31155bac1571399a5a15697156eb2ee1219f290bf33d269d81b5c7584e9566bcce22818cf3dc24c6baad233318257865488b1122cf4e98e22c692455739034922fb0d22ad2257b466663898ab19e5f94b2ed5efb13781a46d712e2ae96d10af35e46898c72eceb7d98e1335)))))
(br 132
(br 100
(k 7 11 0x23269a1677ab35d25422cae3ed0657cd42bc5f94657bee6a10baea968b2baaf7785fc8e061df4b26a6125caf29085abca5a76d321c3aac6ba4a8ef1620c2a34fbec4fc066a8f0af26e6a3bd2e4fd5329f359389dbbc77c2c42ddef315efb075808af21c9b7dc8eba2647d26c4a94f9aa1e06c7)
(br 82
(br 99
(k 7 10 0x80a548090368cf4808a1405df2f2ba1370134606f71f634ddeb1142488f206d8ca44809e4721b4699d447ceccf1f677a1d6335122162f377868c2d351163dbbc285de3cda35d3084d8f655bbcfb0db01939353ec3c8de4ec30bccf6ef5dd6422cc226df60f52d0c21ee4e81994278ab9390b819b48fa1693a065d9e5df11)
(k 6 11 0x4d49ab3c3ccf79a8f321eb2d109abdcd30efaea929aa8d9e0d24650a44479d64caa31a63ceb23cd0b34c41c0e9a42cf39abdc818cab168a3c0919abdd9e21c43a2da2ab))
(br 88
(br 154
(k 6 10 0x1291d4cf4eb5c4eccf4ea524ec876392752d0b40c67b4d5634d3eef18e6792931d7efb15633d2922685a1da222693afdf6f7)
(k 7 12 0x1e4a12b212eef40e52651ae25dde81a7481865285deab1f62adde81b1c818a6a53036b91908736c2c9b7d81899494a22750ca56469ca5428c915df5d1e611423995de42c6bc0c8f10334dde6baac21ddec7a6d2432a8e918c73beb23bcbf2ec3bd0ec7888ef31c5d98e69cb45f98f19a6a544b98e2acd72789731eda24ea331c973284e8d325e529b7b9274644799f0b11e9b13a94b5e06d1))
(br 76
(k 7 9 0x22afc9517e48a028f0bf4987b9d681afd6eab0e2489421c4a1778919b496a5602c716e779a6328454885bc0c638a9a4d235da54e205bc0dee6d50ca41949d1dec7228939de81b3c2068777b1cda3bcaf2ec859de579034db1d2b11)
(k 7 13 0x2dc26a91a54ca7118ea106bcd542c10938989740d0e42caf20624d429b7bb4426a4aafccf4e8ef17f351a6d12551e253032bc3dd0a57b4477a06215a2cf328779b45fcd49a99481a544bb4556156d144c6798ea304b9a681a3cc768bdc950fb5589b638a5c2ddf2d12e3dd5e22643b455627426cc2a3679942bc876387593a9f13eab689e4eb11)))))
(br 128
(br 82
(k 7 11 0x24ef726aa312ac90a340caf9d895bdc85a8e4e22c8729a88a6af708334a8dd6d11ee21c75a2da2ab1de8589aa1ca32965da06952dca98f79a92f81a6e621a24a9548c92f289426d12a1e74b4f52f369e53f10ba5a5f2d0ef3d9e685abe4ec7)
(br 100
(k 5 7 0x49e8aaf3ad3513234a5448e1e81879132959394508f21c899ac9d5ec7)
(k 7 10 0x69aacc70952667b9d68aaf12a344d30d13ca6cea344bf27cb74e89b2bcb721d8e0bf2ea5433d2a68a6d57271a2798c14996e438d10f768d14ea0fa9f2dd3a1825f9d46d1229534556eb1564bcbf63a223dcbf2294b4bcf76883cb44ab12a445237b92f8189512b1193b1d3624ed11a28f2ba6892a42d273787bd144ac9e22c757822d6ebf10b5f9b48597669a541a64be4e5da08ab88b45d699)))
(br 117
(k 6 10 0x3ab04c9192fb07521c994aa6abf0f74984389b34def453a89b34d3226c515eed352b4427d821f4b72657e2bc9f265a29d0fb40c274d210e45ccc8348cd57e274859367926685c0da2ab)
(br 107
(k 5 11 0x1e64f51311651b2442d62c127ed133c8596ebf1461bd629e90b2dd7f3781994ab)
(br 137
(k 7 11 0xef1de3252eaf0cf778ef4b8ef57d2cd312e79867d2df6c7063d768e95ccc31c6393ad179c9c4cc5fd2c7da3c49d229d17eab9a89ad2c4dd758e25ca595e6523e6795e9d10e5284cd1536c768bdc489363bcd32e9ee33cd3478cf26433cd32deba7d26d3a4c443932912949b63844aca26abf7b8d32ea447ba6c698f763a955703)
(k 7 10 0x3ecf763c2c40c1ed8ef768adc42a0683b4cef1f6878a5b1c34ca5c2d1e63b45ee177071a64e88f7bb46069b1f64d4d17b8a5c2cf30bb4aa66fb1177d89b68bde8aaf1e6146a509d4da5f031378595e27447b4d36f76889b2ec67aac5d8bbac8cf2ecafa5bcddf27))))))))))))
(br 82
(br 126
(br 116
(br 93
(br 120
(k 6 9 0x2b24cc2c87ccd190cf85c740cf4f2bd0f459332b1a65386f4ad3219c7b26e6f43ccf45c8c5051d8789933e4725)
(br 92
(k 5 7 0x24692d447d99c53a4ad310a2931d2e33512743ce64fc150309)
(br 64
(k 7 14 0x2670725e93bec37a5e4fc0c9795e4953f2b1498ea4e9289f20aaf95c2c95c8c49523ac891c266a06585d252b3be3a3ed2b41c4ccfb77a062be5783232cf2073b0d34f95e67c2d23a08cf2129f1332c2fb33abe0b370fb8ca4649c4f95f2b14f35cce19d5f25858a0a645387850c05192172748e1353)
(k 7 11 0xa0932512c4145160a2ef8490b19f0769a44244751966a27caf4aa8467927828912868a23b2b48e5e2034128495c152a4ae324d499119475164655ea9135289333119e97a0e7d9462991d425329115e3b8531de6737a84cb37))))
(br 103
(br 105
(k 6 8 0x48c426462869bcee2f63044c96169182264a206333b8bce422f439da630f0652acb998853ce665217070e719488a7c2c8cc5de31d)
(br 125
(k 5 9 0x32c5442d15465319fce419d570110991a32272c38bbdc1962a102734f8418be92a067245e02af)
(br 133
(k 7 10 0x43cd726b31213231ae5050980c9c2e662506024dc4fd1731116f1044d6e13019a82bcca994241a93132a2e931d27215e93c066a2ac9127e93c04558a322eb6f18ec5c545394896222602a0848bdc8b11e408caa3102af9a8812469325)
(k 7 11 0x4753313345841bc55f172328ebdc8b93a4d6121ac9b16e1e0ef4b26dee49c24b0935901254df4b2121398ca7432bc62e4967f3b0f180a6d46122ef0505531d32cdc40509a9939a2a048ca744e51d999394651d4067e87bc51723))))
(br 97
(k 7 11 0x23ca78b09e28f8b92f23e0e17cab20ef19fa2c458be25680cbce64ad2f5586ba157222c3b94e9129e5f1bde24aca88ce911259ca563c6028b47c0c8c93f8ea2ef722e4e48bc060e24e8f10253c1e76047c5d033913593a2f017d881093d05035311d83d165649c195578b88f93cade2af)
(k 7 11 0x22e92a0b2b28c4ed0592939495358bc0c22dae9893b277038c84fcdc9ea9e4610b9bd3d1929685c1e3a2173b29e8c8ab509e31d43c2761681b5e4a4dc42e772519e5625687c8c6ba1f25212999090daa750a6278c744f525878f18ea56214428358de859ca04778def16bc5d72d3))))
(br 128
(br 74
(br 99
(k 7 11 0x813c4849463d9e42ea56a11368c8af2665643c1127b7d89995c7e6223c1336f919ccbb84d3452cf23ec5dcae5a45c9fa6e8fbee8a5152d93c444da329583be4627f1143e572d2068590f95aae6210e4d8f72322e43e46bb84823e574b20691cf64f4122e91936424af4490348c9b0e69386791a044248b9e8ab4d9843395eb3a26822469b7890349c9b117246cfa0a8c7da16919e28199c2789b8f9ecf359)
(k 7 13 0x19ca30f73990f3dc3c95703338733c55e2328f0f28caac40d23a091748eb2f1458f1494918914567685c5c4de4e24e6178a064ed2785d0546cf2067b8e619eab4595e0610df038ca2caf47b0c519322654224461132a1a285f0aa519cc22eef33e8296a326708cc5cf34f95e5b0993993533a850219d094649acb433a85722768115e879074111547e0e4dd65e2bb))
(br 123
(k 7 13 0x771ec6727a55cd409b52e1293b3d0245d3a5c877139216b68ca2c4bd5b3ba324c4b7c24af449ec424cf2866a9b63c8c49493c267e29c928c791a4f0923ec39a8af15e2867a8cb1c9a94b47b262ef315791a3e1232fb1c33b3e7e4952744461c7e6a2329ed1423d93278bbec8b93957941988a29dc57d0452de655c94a2a82a5c5e3a28a47847c5c9963c7447c9d932b)
(br 81
(br 92
(k 6 10 0x13f1f620f452773d8bdc47d93f8baa48c89d9e7253ec2aa7e1f667288f237c5eda4fc92bcd173da043c4f735)
(br 44
(k 7 10 0x11749c9ac253b12345096cd63e778849453e1549b37a0493a16424b1a6b3b49c84a83534090347b3c4f95e4259e2be8a45c22d09a5c2c9989ec9eb6b1a96fb47b2419f419384fd1fa6bed1710b93d069248c9fa4efb42d5e4fd4b123adc663ac7)
(k 7 10 0x23e7793e8113e77bc49aa1647884a0685d0502297250d6338c23cd05e2cf1e23c48f9ab249293f7d89fc948cc5e3a0a29ac94479de57bee4e2ec28c9e12c706f3bc4eca29f408ef7883c9e2395049d8721845b8a84d9bc4d9845ba0a048ba8245d412daa59e47d1d45c29885a47412891748d1d2062eccf91d04b681075a0833e47412daa58e7d)))
(br 151
(br 99
(k 7 10 0x177191165dcf4a0a4a2ee1224d1f33cf29b24e49cc33b85d95741156a11e67a0f3254dc0c848c3424ee24f092b7179e92730c93977098cbcc0931ae1f41988176c657c5c4c93657c963a028c75265d08b9891d2bd1fa29ad872b)
(k 7 13 0x2ca449582ccce0e8b15e2bcd60ce8ba9a048f0e64096e2e84d99cb73c8811445b9e4fa9d2ac2a49ba290f40c8b2bc4595e872a6794090347956cf08b4f42795f2b26e8a21ea929254a2c7dabd1ec91324c53b2e889438a90ba439649aa868a1365b0ce512a6a2a844d9538c87d28a1d02bb1174d52b8791d2a451284679e6062249b0a22265a5097428a1d76b9))
(br 158
(br 60
(k 6 12 0x24e8bd140e681a74ab87839c5c11e4e9d57b0c48d2719d0255b3c5c559445358792310b1727e99a2e61c453581ae48ba4621f31a582661f3181891a644395667a6a4ae2e9194cf31ec91ade4ec7)
(k 7 11 0xcf030e657a060e6af7d85145b3c0892864efb39b244492d2149b8a245d234ed0635ea66740884c5d72bb0c92862e49df62860691b1c819416799208187b0d3a32428902cf458a2b244e94540b0d5e4642cd14a0927158a0a65094da04928558b91733a5a84ae57649c49e8250c0c88a828bcad8e6b))
(br 165
(k 7 10 0x2e4910a122592730f164a2ca290235c7d788851ed72bb0da0fb4d9b47396844c94aa5849b45b1c779866789d2acb90cf30ee2559ce1e475251e2c930c215121333183b3e0643c79bc487b0c40e0ecf459171369911778a3a43d1f1f53253089aba56f311f958ef24b1f4d96747cef449ed8e79)
(k 6 8 0xc9102bb2da4d64ac71253ed8e5d9333ed2533849536c73cae4578c945833bc4815d83cd8414c673ca6d8e7d)))))))
(br 107
(br 92
(br 81
(k 5 7 0x69c64f14445b90e4651f9dccc47da67985127e07250877783dd2c35ced3f17)
(k 7 10 0x88a0b2b054c452f1e3059599c509113c93a2544c63a889e44093b052d895c449283cc5cf6496775908561c14cf0313115711448ab24a7b4387b4e92526a888889e62f3d27635925143173d9572f4149ea0e2ad3b4ce32284f192a1d0ad30aa0c31769843d444650ed342896a4b1722e4960e8722208799d4443b4e2f3d1079291941e66444a18bcbc9d942272f192c14cebb))
(br 74
(k 6 10 0x1468fa2e9890b0af33c5e82bb1154f525519a64548fa570511f3395e4551f0f71769cf482a83255da0433d1669aac8f883c96062b29aa0b1f069d663f3111f9d94b8b92ba09179a92b82c9576f1)
(br 80
(k 6 9 0x43a2caf081c14ce22f251573d4bc27e87c95e30545b0c22c812ae5e204ab9eb4ca0a621034599c19d1243c95abe72813c60abb)
(br 68
(k 6 8 0x10310f0b06b1eda6ab17647d46f117622d064cdde34cbb15640a9c69bbe5e4dc88a9c53a060b1911f5d851aedde415414e9564148bd448b8b781d042ee2e959e681c466f3d)
(k 7 10 0x69a071113781d0422cd355aa634e6f2f06d488bb40c148193b2ee2e2064a33c67a2d06206cf2eddea30a98c9032a6220b7c956f494e85da1ca34144595e21d7651d042ee224de5e2ed0e34c33aee0a2ecd351c65024ec325165d9a62c2f9504d33c9413e546116c32ecd382c95e27d)))))
(br 119
(br 92
(k 7 12 0x13b2ae0627703639034cc21c8f216ba81cbda6133a8b4d471d21221c439ec9b2ac0f3359e9633b69c3c475190f64665e93c248cbed8ef306f162811f4ce2252f254f60de50cbcb14289f117a899c429bd46bb)
(br 93
(k 7 11 0x309027d13b338f39b8f363a242868a0e64f1312e9be6e1f442a84891425d63cbc204ce232c74288c98e465e2673eac43388ca04c73c4de204f131d122325454110363cc4f14499c8c9bccaa3091119b1d04a144450d14e619d41127a09534ee5a8315e47d17424ce650a8ac26732943250b199e831940867cc447e4a8ccede24ec98a13350ce49df7412858e95)
(br 100
(k 6 9 0x162525e24bd0312297a3c81b1c9dbc5132525e0a74ce4b2f39897c958ea109db1e82888a9b4c939e69db1e5e22c4284591f3b3eb1d6319)
(br 99
(k 7 10 0x8b4941e28b67a8e332307d98a321476f09b97d464b030f64f5560c3312c48fcf6762329ec9c1ee9f3129725818254f731496470f04f61e8ad3e6249d25444918309626ba7cc52a4555144456d3d87a228acc5124c52542445c7498c55421f72311545cbc9e8871ac8b58cee32f3)
(k 6 11 0x88d3c19e470723e88a2662125466767dc0ca31e24db4d3e2332f24624719ad8a0c65254da8e3a22a6510932909a58650de9b93a8c26265a293b8cc0de6cf)))))
(br 125
(br 92
(k 7 10 0x13e445592230533c0c45cce4fa56f728c1950e45d117ba0a20a7b0fa7b99c7ba3e561238cd6c3791f0b11943b3de6c71059ca3228e6210e379965a0caa384883a2e88d6441d1943a62889432f23e464be9292b8888cd150950c14cebb)
(br 99
(k 7 12 0x11922a85a3e47d133112747d0ea10bb3cc85a228a97642d1179a26623246f0ceaf50cdc7b962184810c9479e6b107945861438f74789cc14f740996322ec649767ba1485976f323e42cbb47e0a4e5ee675097c8287d224594acc92ee822ecf3988f328c959928f5887bcacbb162c911f43a0a7b99c3795ef350c9433931859ee17c9899c8f8f81bd13311198891945662cf79833cc45f33d7695)
(br 93
(k 7 8 0x57a12a109557a1341216819034bca3a086728e6b3125e2bc28693092169acc52a1f457a0aa12824894295a29cca4850c149aa54ce41445e4a8ccb48c92a829494cabe4e0ce19e0a17caf282674a91f51d261281)
(k 7 12 0x2c49547c7c4e85f3386747c0c494a717e72f725e829ee4444acf3979ef31204fa205421228f4aabc819ee19c399ee47d0733cc52a3dc4aabd3e2c42c67622caf3de8b194c42bd0e21cf798a26721949512546502af79b3c88a4a10943a2cf72bd42445251ef1915e425272bd0e58853c65eea139851963251164bd5e58949519177bc651ec9))))
(br 92
(k 7 11 0x12a5b61ced2b2728c93149517ac8a5b3e3b0328c85a1e4bc9b142a8a634b22f0b8e898d351d1e30595b4c53858d3d3b13e3b89f8cd8e2e4150b4ac9793e51c5e5a29c8769851c5e1220b3323a82cec8ca4a8ec0c92cac0cb594ac43cccd38f882a853e2b2952c53b67c5ccebb)
(br 74
(k 7 12 0x13ba491f48e63630a4cede30f2068795e2bd0343c47d1657cad1ec30ce19d9e19d5e0ce5b4f90523e162676793e1648316ca157c5c2be6692a46f9082a828157cace610533a7c28282a067aaf33e6e11f26e2a8c89f33caf92cec47e1691a0626481b3e82133232771f7ccc5e2bb)
(br 80
(k 6 9 0x29c4194f0310653abcd324a25f257ca92bb1161ad5e69858c9482a9d768110a4f55e4bcaf69819d029f1174ae7aaf5dcdc27725588c34960af1)
(br 68
(k 6 10 0x1034243e4c21928f2a7493e52225681aed032513b649a620484a774940d771912f40d7634d1f3117681a3217681d045dbe662f1)
(k 7 10 0x2460ac323ad30919db2427a6743a0a10684b3d46bb0a71a65dcdcc230cd3146bb40887a064dd773b589e229c95d04f90b14194e8f19e5dcdc959768792b2ed0fa090f2ed03ac9f2f198949184a0a3a34cbb30cc48798610e51a0b615da048cab264a0a30cbb408c97cac44ee927c93b82bc64a7d))))))))))
(br 142
(br 116
(br 120
(br 104
(k 7 11 0xaf12b57c9c50626d30ad8be465373b86767cfd1622c9d5195b49c194699ba26a36991304d519399388367d6c9fc655f0b2864648311623d5f5b8595b2b6672a4a193b8ca7498a328b798b72a45489b4e933459de270f)
(br 105
(k 6 9 0x92a9f1722f2b23289bdc22c6f227214d419d5629c5e9e33c4dd4f45cfd178c82ae836799c4c8f745a3e570b)
(br 93
(k 6 8 0x13f26e03231254da3277c3c19d12438ef4dd2ba0a9e1ec4de9ef3458a7cfc67cac53c9b9fd15330b)
(k 7 12 0x21e80a3227e6f22d5277892c066a1de80a648b495363dc92c9c92c3de64fcaf13654bde5619ca32bc2329d399ee5791951c5c8794617d3711e4d9062fcadee2255e9921e4fc9bd2e2e4dcef998a32444ccbe6727ef33be9e20c95d6c2990679879995533713533a66efaea2e16cf13f45805d9da24658ba2619656a94655e464b733c67c8c80a328bbcc57c4deec3))))
(br 92
(k 7 11 0x1052750913a54c3ca310a4793654833d0a9b61bdc4ccceb18415014d89b4ad4f859de6f29e7e21453c42cfe8b0b0a142bbe12bb1330794391e40d060a21c21556a5a9dee52d2b42ca7217178388128c42c67439367910e4d9b450a1612d3)
(br 162
(br 104
(k 5 6 0x13314693bcc4ed4619ea95788b4ac44cd653d2da707)
(br 93
(k 6 9 0x20e3be12911dea148433e021a622e17218384cca2144329e49167c2dde7314e26d3f34cde578a74f93b42cf3778a913e9f95f0b20ed33bc9a81)
(k 7 14 0x24442e9e89a56f71111532137a13071de9a9521466992342d1649cf2ef1e650e17351dea98895d1ee34d0b3de9e9929c898ef858d342e0f411a685c264242c909a442ce6792a60242cd32a4859de7b8ef99a2c779a6a71018590b4cdde41da709488d32bc77a0e8b1a619deeab50b3c1e683cfd1649c41ccaa95789fc649b2ddeec3)))
(br 155
(br 105
(k 5 6 0x4f51919e579951708f859214ad3284bdc95a9642c8552e2a15ebb11647d2e1307)
(br 93
(k 6 9 0xa9465072929591250a330b033ca337ccc8cc2616ef24e1e66f2bd5227e6f27c4cabe162130b3cdde810cf3bcaf4fe16464a4abb0b12257bbe1265)
(k 7 13 0x82aa4b74fd271522a4bef71093dd278c9073dd52af2160caf34cd1656c49de74b24f3b1094793a329de83a330b5194b4ad0141c465470b5792b464504a1ae88b9ac2c1dc859cd5622ccaa97bb3c15f3354a269388b2dd19838a349de61159fa2c424ca8ca8c24ed782abe16d1)))
(k 7 11 0xa4c150723241da677a1626c45c2e42cf23269a1628d271365493d8cc3de6d105f0a633b3e1644c67c2e662165485b93985a2c9d2a5e6d18792f0a923e26125a7a266723e16cf7b90f19e9121e9eb44ef29e89a5622c8f67bdda6ab)))))
(br 104
(br 81
(br 120
(k 6 9 0x20285a654d2324ed3780880b3d1f4c8cf47c8fadc89a3e98c2c9d90ba6c64baf30aed6d198591f0fa45e16af89ce4b395123e8b5b83d20628a7536415a725)
(br 99
(k 7 10 0x91a2f2544c8f8176771f22b1397885ccd2792c145c8cf8982ad4467c24858514da764b0324e8593b42d5b8c90b33e26f311622c93a072585881c953619f0325e57a3e47d321f59f2322693bccb633c8acdc92d6d0316e54a4ef31171313f799678892792c2cdf01)
(br 92
(k 6 8 0xa99693b2322f0b25e26d1f0303daa89d16f3f8889d8c830c648cc2e12f31121f4699d93b2dcd32e881cfd0934e4b05)
(br 155
(k 6 10 0x24e6544c41e5a23ccad322a26ce649d3a4ec9b89c0426e2a99c14222655491f5b936276cf93bcc84a02839e6424f38fbac828812760222292abb334b5094e4494e69ca76330b)
(k 7 10 0x14d26481a4f2524e8591c1464a9b20232be479a0a0651360e99a4833e77074181be0e7c9151ce0a991f233d1f79c46262dc9393a39a64549365bc460220741127578f469a3c2bc7a731190de9b4091926cd32ca749396e11ef9699964b45)))))
(br 91
(br 99
(k 6 9 0x3cc2ae0281cbc1749980c844d839a248fa455621ef324a79bc517130ee4588f22cba22c771bc489165d978912644788f9cc7b489165da68810d336a3c879e28b0f69390b3ba464b05)
(k 7 10 0x3c61e3c5a713067788e64ad2581878975a63b8730e695a965b42c3a90647ce6ab93c1434d1e4c89989880aac22626f12e840cd347974788d3478e61d5569982aa47c9e60ca9ed2e0a404809e66b0cb134168a1748fa1f1311397a9a9285d0826d9ec155640492c1487c4de28b))
(br 121
(br 84
(k 6 8 0x1110cf4cc0433843ceec74cc4c2e4ab216c7888268fa9978a1c43cc7969138c880c8463a1f137897443cc7203274c89b93767a2c4790e49b1cbb05)
(k 7 11 0x15b42ccef120a8c8f115647c1617031193291e21d5642d1944de2eb2263c478bad0312f9291e4c8f1464bb272a8224d6674da744bc8e309e2276f187a062744fd2b8f99ef14d830939176faab10e44dd73727e87bc6168b043b3e4a0f12ea2c9388722cba558c88c94b2645d2aa1c92a564ac8e26e9da7e9122cbb0544e16c7))
(br 76
(k 7 11 0x5792b23d8f050c780cbc1bd3a15f059b9e240c56e1e81a4f054458f0b20aa29e219d1306d19e5f0563a6c2472d809371133baac80a26c7828a0c062210144d5e819d74515e75cde0ea922624a73829e2023ce6c782c964e142f906763823cdac792c167a23f0715f3711381b1e22d3)
(k 7 11 0x2a50b34c699530315269d1469ae42bd0308781b4e8a1a70310f0163c44a68a941e2241c4063240c96c05520eaf969cbcba42cd315e40d5241da71110975881c261626c426070b6390b578216c73c6066d69c950e34c8190993885c2481881246175163881c2d1649d0b5786924e6d2062ae4e9169c960a8f)))))
(br 128
(br 91
(k 7 12 0x7920640e4a99a8c3e52b8fa4e23c2e89d4ccbe0620a8f13b2f758a2c7deec32463de5644c3d91685a24a6a4a9b0f7a6abf2b3a93325623f2b99d344ae6725829131130b0799192185a6c9692f828f20f29b50cad3227f0b2268b11f2b7991323f2b222a1d04113138f84ccf65f331ee225330925699a064152f93c9556c7)
(br 146
(br 77
(k 6 11 0x17663cfc5c99e4e9033c516172851e2995d98e6b08f759165d92340d8e87103619723cc995d83ea658e7909940d2b63831cab95a159e40c63cad1ef717263a0606f9faecc74093d3cccf9a9f2a3)
(k 7 10 0x4dc9d1868f08f819e6c71766391e31de6771e23cd8e891024e9e210567bcd8e47cac4e9e223cf3638bb31d023cd4228c8123c9d103ada56c72c8eb41ca31e7170cf7bcac9fa673523c649584799e87102a38187991f4b2aeac8c733c77a5a32a39ac2c78855c0ca367903099c2d471920640d573d638c728a40cf363cf43e8c744a8d76ef))
(br 136
(k 7 11 0xf728c99146579ee3dd3345a3c3de82cf26a778993cd02bb1363dd52c31766188589b89cd4ef40e824649e89a3eaa66745067c9cde10e55aa6662ed4e61ae44ad5211f919ee4d4d84dbbd1342d2b13d77c0e820f6a912f47d3247a6d864ac55c644fd2f3792d1648955aa666c7)
(br 121
(k 7 12 0x5dbbc5d890aed7240c9bc2c9e93f4bd3744bbd8f090f15d8a925e7bc658f172064d8893dd52c31761e2bb27a9590349e32c78b9272a5865d0bb7780df510baa15caec3791e9e9273de5649cf78cb1e2e2e42ecf75cb3e128509b7888f26c47cf73b95ea9618f1678894ac0df6b9586721d17425130b26e9f87d95aa4848799ebbd8e99)
(k 7 12 0x2ec37ae477a32c707ba155b2ed3b9e9134ee331710377a32324b942c244e91e638c74492d11ec90c99ea567d548c92ec84a66c7778679cc7ba3cab1039588fc8c7bcaed684b1d369922e848a93bd2119e77c250a3bca1152779f5321de5d13e77a149920685b3c4cb0e8a1349f4dc579de9930d023ac4db0c81b3d1e1524dc0d3a13f8b8a796a12bb0ef42c0d7307)))))
(br 92
(br 131
(k 6 8 0x20aa915277cec19d869b1524d8b726e1303121a5a8c9294e4860a26c27946ef84aec21cfa53a4a26c43aed4b84847903414860ad3)
(k 7 10 0x92b4ca12721a70392d048c9366990f4e56e21ea7b1de60da9b2dc4ad1ed392bc431de6485ee232539868f1a6cf81c444fda628c55a06b7788d313f2760640d4669ade0a2dca922292a2ea379b5c5d9095b8c728c90aec857986397651c2c3da1642cf35d9f469976a71272ede681a1610e65519039ec2622ef))
(br 131
(k 7 10 0x12133c2454181c942459f190d38885393d77a2711067c0e22658c8af34c338eebb0eb5b89b3bd76699cd43450d3888a32bcbb34e6210967a8c85abceb13e858cf549debb448859debb16eeb07330a7a67b4d421470922e9fbae3337)
(br 119
(br 146
(k 6 9 0x43c3e8c92c923079a893a8963c0c93be440cf397881adc26d429907b63bccf2206cf34c42d1e79b1d0e216cf2ec42cf340d124cd0b8cb1d47090bb8182ad8e891039da6e26f1)
(k 7 11 0x3e48ac443cc87be532c73c4146995b8c779879a1681b1e224244ca6684a06b710f45490c258ef30bb79c467a8908abe5096384265e9b5b884898c5509a7b1de6a125e284857988590f45b1c89bc440d4615703538f1123a2c0d1665093c0e8a789f62319))
(k 6 9 0xb73cd11494af9e682c645b8a16992728cb782851995e7370f992a329d19e6996e2ddf279aac22caf79887a06b70cf81bce6240d138c8b719ea3113414f9699f487a2626cb782a864af1)))))))
(br 130
(br 78
(br 116
(k 6 9 0x1272269586bdbcf19288127e95a664e24f113c4a75cb4c5790b9f90944ca92329ca570b99884c2e1e5144acdf13698226164d88f959be4ecf)
(br 92
(br 91
(k 6 11 0x24f2511f39087a57252673937ac4f10c33ce6a23c6f95c441cdd64ada7072664acfa113351d639cad87011e23ae4214e37cd46194e37c850ad7)
(k 7 11 0x1bc95b0c809631912b4656280c2c639629b0de78b4c30c8f0fb639ed361f4c340447bed521bc7b0de418ea8f69c4442d2726e026b84d478d2441966726f35da6a32421063db0d093ee4e1e3352127dc86164d837b0cfb54bcc0cec306761aa61e4650b2a5d625687a3c47a9c6b887c44b19e9bda707))
(br 128
(k 7 11 0x429e6888b726c458b737964549f67313256123257d85b9dd3223c479bcb216e54ce4fb271322251e0c747ce5278c8639ec8f4d81f4f6f32655243d1f3e422689999d69592c9a95311266759ee2a61f3d06744873478893dc9d6ec3)
(k 7 10 0x2dc87c1c1be2628d9e811136993754841aa5f71106bac59e11e51b3cc74d90f162d75b8b13c4eb24258b5da642cb710f4be26d31364259efb44c9479881c44f36191109147c9493bcd8e2731313924666c3226d30f361bae0e28c81b0c758c393861a4a53cfc9f81addaf19))))
(br 62
(br 91
(k 7 13 0x1170111737058ccd0145a3c75888a068ad30834589f3dc99a4e83a3e8091f898d31a7273de5673a292b42c33c0c99a3e4b616a327e13c5b196968b9bb442132f24e39c7c3c896c2da29f518266d344c45010651a66f44b45520676bc84358b244b450ab91421cd1e172aea7a7bcac47c81ced272e6574d22695bcda226622e56c312b96c9c1e48b4b65e9cc4e02c7)
(br 105
(k 6 9 0xf1929490df179ca8c9ea571104cc95e223ea35cb5c35d2b44d3212b41d4c8fd15131464791f3da56b988b44464d1a28d14792512b8992b6bb45e210e4e4dea3075cad0f54a3c4cd0f68a157307)
(br 84
(br 104
(k 6 9 0x4ed13256878c73de029910120d1620d01578b987c1c10673a29010f77da0c4795f2b9b87b1ee28e5afb11f2b5cc444ae0687a4e18f219f887a3cf1459ee22c45a4e7bbc48f27687b1e5af3)
(k 7 13 0x4b45c8b9978b11766397321798bb464b6ae622fb1e222caf43d9e15f453c5761772d176675cc1c0f39daed0f49ec628c519e6bb31e7e1cca331c4c94679aee5a2655e12b88a0ebb4193b1412e9322e69a2e67b3f2772d132af17278b0c9590f898f393b3c44e5e79b1cb701))
(k 7 11 0x10110163927424c733d464047b8cac747c947d9013c59e1ee855c893a429cbec93c058e07891f3b90a2da2f31764799e27675aee7e3ec99b3c6bb455f0707b8e6495e2851134fe92a36787326e80bdc479e68b0f179a8da228c1330139d1480a5e7994649d9e4fcdc80883bacd792bc5761ee44e032f14225b2780c958e9b))))
(br 150
(br 104
(br 84
(k 6 10 0x3dd1f1112f348ca9906f54c51cde228910631de6a6883a5e799953244c8991f5315e23ce67bcde226d107898890f649d1e45c450795a1e49c83a2313808499133724f0115663c4de65d)
(br 91
(k 7 11 0x24a810358d7278e6b91ae2765d4fbc512217010def32169f40a8c0e6ab1aef14490f1e66f408d7454f11066ba64ba8b0a331cee585253983b947610ee39947253288321677156639e27b29a14cab929cc9a1a643cd35593b6391f44de27b0a647d0f559ccba9126e7883ba654d07349d5678c95222232b22297c4c4cd1387a5623c8b79c958e6d)
(k 7 12 0x7da64898c795863cad1e51c94638832652551bcc8795e6393b15e39c9d1e49c93c0546226a32bcd7838f71014ad13494dac715644de28b27689a4ea379c2c22711257253692535d2f23cf345888a4a3d35cf351a6c35c879ae99898d723d1388831e5649e1e6ba647888fbc5aea321695a1e2ad0f4ae4e8f928245e239d14b901ac57a26967b78b5e0ed3)))
(br 128
(k 7 10 0x18ef324a7da8c2057663a649598e31d1e44d25518bb226c7798cf2ee0f0b036a4ac7478f6216899bc1bc7b2525e9f98efb5183989a2049536aec939114be26c74ca6c8991388a0e41d1199916226c74c92f17663bcc31e27117d82ec4457c1c5598ef361aa43c43c5123e5224d2e58649c165164cc4d8eb7)
(k 7 11 0xbb34e0e811a65b91354c44798bb0a9a4bcc2ed53117d8c32ec88aa4b0b4c3acd75d84caed36226cf30d5223cf169d260e950f11e2bb4d96e3c5a61275dc2df62c4d71ae638d741d770b1e24ad8e18efb35d769b34d2b251f63eca9478d31865d8878f66f69aa60e22661aa56e136d30752173937c1cd70bb2c33941e1623ebb4d9074e51154bed46b9)))
(br 158
(br 54
(br 99
(k 6 9 0xa12331124ef3113978d349e4a44e222272f0675b8851ec8f69c961e24a95adc4792695c9de6d1026d332f3ce2611f2524a68bce4f01)
(k 7 10 0x101176a121e5d9a6e9266579ee4d86bc444be1ee969b44619a61533343cf71114bd2587b4da28f1116b8cf2dd4211ecf8091112f6990f5ba2da2ab08f4d8e954893c047ba3c93ba4f3678d73ac749e7275d8f712b47c943dd37111524acd793ba4465ee93bcda2116e911681b456f37))
(br 46
(br 104
(k 7 11 0xa311647820d2b47abc419e6a393954225462266ba6516b70b95195e19c8335d32d311244c97c9e021565ca261ea9099a1e69cec58cf79bc9d1e49c95c0c95c3c20e062de573f21e419e695bdc4ee1e0df276b88f95b4d7225f1343c5bcac35a56d316e93bcd8e85)
(k 7 13 0x127749ae5dcdc21f07548d32dcf2b91d69c8c742833d1687976952245dba487ae5523a46b90f378899d635ceb9aa154eb969c445d98e31de67485cbce3210f35e825066ab931d6ea111e14679cd5724bcf3638c333c22e2649df649de6c78c93530c4cb1d6e31c4c9168f1864caac4a91e21f2b4fd7249d13639bd5301))
(br 105
(k 6 9 0x20672889bc55837a1572d71152ec73408814a8855cc1c448b142881c550f2872b49c5cc5d02e90519332f0e711146458e6e94090f35c9f10673256b922295b1d0ad1)
(br 91
(k 6 9 0x37bcc39a25a2a32020e640cde8168a2c83837ae5ae1134ad3225f1399b1e023cd0f27c95bdca29cc958deb9226809e695b1da285)
(k 7 10 0x28cf35d98efb15e4c946d72727984ac7b40b1e4a31d33011724dc47ae66a33c4c87337aed02e9039ba463bcd0a3cc63c943ccdf3b51b44478995d81bd7663a648f45889b3cc72e48aa4e33cc792c04939ae79b45460ce6ba0ea12e4928cf31df631d33011ee3cc8b18e673debe3dcc74cb450a9b)))))
(br 54
(br 166
(br 104
(k 7 11 0x13340cf72572724eb72664260604726de7197b92b93885abcd321669bdc959e64ad0634e4b27a9a3c2dc95aa60642cb74586bc7d2b047c9d226bc95a6ab22a41e4222cf734e5622e41d176bb4e4a34c419e72b4964ef12029390108f93cae221231f4ad6e49c4de4f197984d96e69cec69a168190b79c2434e8e2dc8f9595153d2b79c9e4ac7)
(k 6 9 0x79c2c63a6c3cd8f1935d0721e7584dc95e226c63bcdf610baaa4a495aef183a841e6f15d855a549b6198f01266819194ae4e24ec334d1e494d330c9592b69b5c1cd8669c9de2e9))
(br 104
(br 146
(k 7 11 0x12b109398ab40cce7b9372ac8f4595e2768f11d8f0b0e67b9371e633bc48f4583dc3d2b63a6c8190343d3f4246748937276f145899a1e8b123093dc849478999d8eb70915b932478d74ede212d1110a51d1f276383c5ae93a648525e9d92b6155b93a3ea6d3)
(k 6 9 0x4851912b44d8e4ac31e83134ccbc42cb74586bc2d5e69c1c7b893b1c93bde32f312b43e264de4e4de2a4cd2711657cde32e915e45936548d769895c4d8f11))
(k 7 11 0x26de62263c6929b838f131d6ea10b1446564adae245113c60e31cb11ae89bc53641da641c35d16678d75d98e9b18eb750c9412295479375d96e44493bcd8f191ae49d134959e49cc334d1e24ecf2168c92b4664ebb9b826e06c32ec9591392b4de2e9)))
(br 104
(k 7 12 0x2151510af71463cc834892b3ed0b270d749d2224e83518a5a068f35d1635d5e18e22b194595f3b35c19e567486babe4b2723c2c49e8e809012227497cb9958c34ed2779aa49985cc2d4642cf30ce45cad8e25e9fcecd781895ae5ee4dd1f0a341cfc5c8915599c4792b41bde4eb71278ca0e8f88ca4a8fcec4951e41c9e8e2068acec4290620d2547c9e5622c42ae49588321c8b2448592bc5aed3)
(br 116
(k 6 8 0x10b4595e42c57cae4ecf0af938819e28b5b8af40c79a572754b0c6b8f12e656929154ad5209557cac2a656b993aec959034ad1e55883a57115c91741c5c9072b29e95c95e2d3)
(k 7 11 0x2dc5d952953ec5bb5c3cd42858b734e0e16f0f3ad2734cf16bc944add65d9464ac95c95a63ad3f1d651adc378eb61aa48fa4a889e221c8f29c95a16759be42d383879c8428e7e7bc2df6b91a675833a3caf33df634dae12279a558e4dd2b14269ce53f3dd2748573190f36387d91cc3758485e33b35c49576eb8593b3ac3ae0e79b0d523ac879eec312b61b1d6f01))))))))
(br 62
(br 91
(k 6 11 0x1033cc1d4f345c1c4788f45c0480a1e19d098190343cd740483195161af030e70151b444acd744c9791f373e5a210699113459467583b4ca69f24250f0d645bcdde53445bce02c7)
(br 105
(k 6 10 0x226d181826626d17ccbc21ec73c4639e2a310f309e28f2eddf251310d79ba8b3d77847cad1f4dda3110679ce8a132af33e6e106d14784ad9e8319ebb10e345258bb5de307)
(br 119
(k 7 11 0x1955303058a0d1e79a2c799163cd36495113ce1678a8c9790b518677990140d2526707103113ce8a5052f08192a8c67c1c1bd4642ce7119b898a230b78aec98884c0d76424998089943cbb1bc4da864a4b5190aca932558857c96424949998994a788b9794f98a85e6c7)
(br 84
(k 7 11 0x13b2773f2772d63bec6394167c0444cce9f9f60c7208734180b4431cd1176991a263889cb5325b80cbc15ebb33df64dc28cca1628f41beda228c8124e67a3e03110328b196b1e6231d4d8c88f0b6c722ef180bcc579194b4af6788f688af0cf51a044ee0228ca0c4d9e8f2d92d464579cc58a3d06146831a267977371a267c4cca43caf29a51b44579ae42ccecf23e8799e57aede307)
(k 7 9 0x284cf63c94479e2a697627e57a858ef30794f85d578bb176791e2a0898d76b28b0f12eabd9f0722620c67a2c90a9689abe0ed108b202a367845c446b91e678dea36890128c1330139d144c90133d4683cdc7989f83bc5761430112a47c944b53f9c9a2264cf80a8d8e9b)))))
(br 150
(br 104
(k 7 11 0x202c71526992734c8ca1669a1cb192a3c80869be4fb9ea2615293c065e99058a268b2be164bcb144d523c48f69c1c4065e13980aac80a662658adc3ee6e3ec9dc1d06277398989933c9ccee0213b69a4ef992878c1c698eb93a3ef918e9bbec4953b9393b5496f012e85ba4f010fb88cdc49e02c714183bc49aa3)
(br 128
(k 7 11 0x2ac5d92578956f30e679a5e07940aed363c4ab0e695548979f679aedde9904ac649b6182ea2c9b2664cc992689dcccbaa964a3c8c9365489b2a51e2a5e209b75925939379da0477bc57623cf127a3c537231371367a8c4ae2279936778f384897a647da8c21df695a32f39384d672a326af389b1c44d8e4bc45c4c979273cd4689b1c9ab7)
(br 74
(k 7 10 0x42d191469b7d8bb1022458e78a8c3ee7a8ca3ddf25063cc442e62a918e67a6df61ae2ec22696c798c2c263472ed8efb77c440ceef5d91e558cf788bb1130b2a458c644951940a624c53d2474f88bbd8ef3089c2c8b679a62323ad634d3244d95277c466e22ea334c3ce4a51a22bb0bb999e652e16959ae4c5199db3de307)
(k 7 13 0x3cc4bd1379cd47882bde71926d864dcf15d88886779bbd8e44444de3076983be6e78aecd3226928f377b1d4631c4ca4aa35b83cd8efb22279bbc5d9a70712f4ca0e4d4c91de85b1de63c56f130f18389292298a22c77d8989e6c72eddea326869a3cab1f63be22c71de2a60e89bc4ba89))))
(br 158
(br 46
(k 7 11 0x20e88a54e90d3ac9f2a116e778ef5d99e64c042c901445d223269c1d2a2031968883b4cb7509411d2fb16e69be4548b73be83071a71132cdc5b90115ef38c8654643cd018ca2d9e2067dc65a215efb3ac45c047d888a2e02a964888a8264c1cd169a3c79a028c95240c54c059e0e92de328b688d169aac959414461e2270f7c86493b2bde7192a5f60af22ccaf37783ce3222d6f1349e02c7)
(br 54
(k 7 12 0x5dc0434e0e7996ea117669a1261ba480b446899234480a2e1e152c9345d6232d157875c1da68f1a2324d31a6a1838a134477a4f014c83260e88a542a5930128288b451e11657b3cd12763ee4ebb13b81a0ed37484ed0769ba49db456f372024444c91f01679a668aac8c96e849a62230f7783252b117d89528484a4f250ef98c460212b19233010958c91132bbde6c7)
(br 100
(k 5 8 0x43ceb80aa4d311124288a8df63aca934e0e23e0337142889522648527e84a6e02c7)
(br 80
(k 5 8 0x3cc19d8e5d8bb839e69b1d283b4c34cd6399564058eb7)
(br 50
(k 6 13 0x26ca92dcef4d4f90ef79a0f7126b310f37cc842dcef928ef83d041e6c751c441df4192877d060e1769b18eef798d719ca918eef88a542dcef585022066a34e22e9)
(k 7 12 0x1e677b1c4c5de951095651140ba42057626cef2dd8f011464d952699095bb447c8ef34e220af77bcd071df114a85b9de8116e69c45d230cc72a52718eef2de03550bb77907698d14056e2025da64809de24e89c059e69893c05a2a31a280ade6e34c9519f014795741))))))
(br 166
(br 54
(br 116
(k 6 9 0x34501579a73b206579a70949c45845adc9b619a61a67da075568881b46328f0d74ed2b8788c936cf16ec325699a1ed74590b26c41aa454a32cf246d75d92b2572741da6f1)
(k 7 11 0x2ecc785936fb1de3ee5631d3725069b251f070c77989d99e8f83c644d9de31de65b8eb1a68cbc60ea120e95ac6759079d8c71d7071567898ef38c8d7778c32ecc74dc042dd6210740633212062a49b80cbd1e44490a3c808d381cbcb7559093ed01638758d769c1de2d1))
(br 74
(k 6 11 0xaf85885cae4afb12b50ba501216779a61a6c947c1c519f6839e61f68395280a2caf678749e623e0e8b2bd8641da628c57bcd8f19)
(br 146
(k 6 12 0x28501176e9090b0c80b1d123ed3b3ac5598ef3508af74c642859e2bd8f0b20e80a7e63adc5d9ae57bbc509113c5d220683a848990b4c578eb2be1622c6713f9dc056e20eeb35da6d1)
(k 7 11 0xf10f37794908b63c85f6a10c32ecc7239de32489548c35bc0434d421631947881b0cd3558af1e695a2cbb34c79b0de2e91f681a0e4446b88b2bdd7070d7458733c55ee985883c64f15483c517071af035b92b1af031af0769b4477a0e3ed070d783bc5a21e3631e26bcfc2570778a2cef1a251ade021de8b2bcd310f339761bcb73bd0b4592b19e68c2d5e1af0769bc5d24d))))
(k 7 12 0x1111567898ef308b2bcd347a6e78c1c1de8f9282a49b63becef888ab3c44ae164c5de8cb1de64c5191314ccdc678cf44576495a6f183a544956e3c41174f465dec7799314660ea124a15f0b2a4b734e0e3aca931e22d105b9a7254c62233cf39a8cf34488b4d1e2eccf9b8791a26199c678f342e7e87a2c839e622c994ee16bb19e9aa0e88b4de2e9))))))))
(br 78
(br 130
(br 97
(br 91
(br 128
(k 7 11 0x11f49c87848a6e4f13037c1ca49f36926b110df3d45ccc4f5169384dc9c3aae4435322ecf61f3b1194860e4d5219780e65d53d0e1e2b68f2fe4eeb2be8f91f63890a8aa92be97a5dd644cb0ad2aeced6313960d661e31c7318e4b893758e77f93cac8f92b9398e7b8accac90a1a3c44f6b92160cee1e7b)
(br 134
(br 72
(k 6 9 0xc73dca585b9d87395c3c4d91e3984f23eb92245b09ea13dc9c95a6e9fa5e137251eeadce57223c479ee4e4bc388f73f88c0c4783d40e1eeb)
(br 107
(k 5 7 0x2e6761c4b12e6570f0b7cdd275f92b4ec5cd2e1e2247b09e712c67f03)
(k 7 11 0x1131170313f81a267b22611e7b9387b5c9d475810a5f9fa4e061c4819f45894238d1492962508e3270de908eb40d42b93acac49d42172448b922606f112fa5a3e7111240cf6a12e8f14c849ea2b89c49384fe0729959033da84eb1d0711e838a4ca781875206338eaa124f2129240e4a89ac4fa4bd038e87b174755c4b89592ec842ebc43a89395ac5730f)))
(br 107
(k 6 10 0x1270e629d139e8ac8fa1ce532b92819c4f3dcec29ce72b5cc3c49e5621f2b5c93f43d139e83d92653cfe3225608bc29949ba5c3c3d827995164dcfc49afe4b03)
(k 7 11 0x1454744dd2593cac2247d928e2910678c89326c88a2e062672b03dccccf0f0ce4cc87a5e4f3dc0c1bc8f958a5c3cd614920693d064a9c9d536c75cc4c958f34589108fd152f2b9992f3049592b1ce7aa1226566572511f526761ce56b9878879418ecf48e92260c949fc641ce561bc7387ae5d707))))
(br 136
(br 128
(k 7 11 0xeb11e3d9a4514eb3490f23c44a56af21f3911283886d665697a19c4ae91fa28bf47dee4ac4bcbdd71918e4bd1f7ba1e9b07d388af514f61ecba2fd2b1f532a911e3d91f1d68f2be3218e7b23d365f826d1f5308f36c965727)
(br 134
(k 6 9 0x103232a8bec8b07d226265c9ec24e459c4d2465273e893c95732b18e2332b9f9ee4fc9fcadd63ac5ccae4e8324e49dd623e061c481a6c56e572792881c651691)
(k 7 11 0x12b40c419e6fb04ac3d363ac4ac3d5307099cd58e4d60619ef313624d564e23ec73ad0323e95bf49a92b7ed55f63ac54c3e0eb91d689a4e49c950f34adf7353890320693cad0f24e7ba06f34dc941968a2c4fa3ec7b5c8589f43dd3f7d9d6b94186708523cb22c4ce7d0ceb9958591f422cce479949993381847cae4f250eb39a4e81a55223dd0349de719)))
(br 154
(br 121
(k 6 7 0xa59370f12e93a06d723e4955e0bacf63bec75a067bc64a59d618269939279c94549ca2a4f1f7b88f1d693cbc7bc7cbb01)
(k 7 11 0x13924f2b43c43cd2f1093a66bf20675becd22e471194ea9124e4cca7c0d279ca1e2bb0343d331f686c9e56b124e43d27758b93a93343c87bac5f9369ec9cd301139638711ee1e24a671274ae4a71465ae1a43dc4bc3ceb5390f49cf68946447e66639d64e61e93cae02c110f40e4a1ce3e2563aa84aa97240d2792a44256b947ac5f6fd))
(br 73
(br 126
(k 6 8 0x9b24e1be9e7b20687cac95849c9ecfed6d781c645151d95c1c819458b89297303207559392740e56fb)
(k 7 13 0x28643e4e7124e54c04434ca2bcbf388a5abc2e61a2c5f62d72b2fe021f66518e40cce57cace3270fb9382e69e93cad1d819d71915f56e0663a6d1f252560de3ed1e3d8e33d0de4051e19c6f38cae4e4843aa8423cea3796440d2f37a54378eb31d1e718cb04578a94666644c4dd661e23a8508537aa5d707))
(br 55
(br 126
(k 5 7 0x87a564ac92a332781b5ca2ab2b595321f3d21eb99d93395c1c25e93c6672798a747e56fb)
(k 7 14 0x8fa5c79c3c79c0c22e268e9d68796243de23ad33908879ee020f73310199a7e21b5987cecfb3aea22848fc05e6a9095b1e1a1b4837d8adcae021126d2122a92b5ca0c81a56d7113016084db5c1c4ae8fbec47e564d83dbe52b44c05e7271279093958a0240d822033323aeb8392119f0379895a3a80c9c153019991d405d70724e81bcc255d64849538b06d719))
(br 172
(k 7 10 0x304f31527e8c1047c9e02f341cfd289ec86a0235c23e4f01608d723e23e4f017990f3ac33e1e9b839a46091f838f920f21798891c480a3c1ee02c11ae23e02f39385c99cf3548710e31f1259dc1dfa5d)
(k 7 11 0xc13cc7ba147bce448942609e703057bcd06434b92551f2707b7b95e41cb94b8eb3dc7bce4999ee75a5c79c0e320f64f2bc972a695a427ca1a8f939c422c579d71d4060e22de6a906ba3b498f89f89793949504bf81b5c6ba67079283de724b89e9733f33cbf81d24a0aa479a5632fd)))))))
(br 92
(br 88
(br 55
(k 6 10 0x43c9c90f5ba4e277398c91949cfd04b89ade564e50d858a37db1c42e0e5bb5c97897838869d7074289d94f859d683518434fa75a156ed3)
(k 7 12 0x7585f42a4c959d7111494d4932de4a33e2216e85a4e45749033ac85bcc93a16e91e681873859d6b76bc248ca4e8591934ceb42d4642c7ba07197990b3acd38392b21442e268f498d388847cac63a575d27349113958d3a7c343bc1c4ad0b3b93e10aeb49b5d6e7d1217990a5191924d35081a4e9cd1d118c9f51efb))
(br 91
(br 83
(k 6 10 0x959cc34e5675a3c959d6891ec35c73879ee16c7b8194b13f8fa061ce1f3b0b29e93d809124787348cada62149f10a6f2568f152819254a521428d739c3dd65d)
(br 132
(k 5 8 0x3048187353e6aa49d4e924e879e60e9494f73f8190f40e1615c92d25d6d7)
(br 62
(k 6 9 0x4650705b86a44338e621a908e47127a8435e8223e3f6574f20333b89194ac9c93963c4c75a5707ae843e4a9cc4c699d61ce1e3ad0392903a0b5e922962450163cad0714288d3e1a51)
(k 7 11 0x4d43d9d665079cd52b939354ae1f3d0a4cad074653d3c90f26a95b5d12511d479a26858f1405a6285ae23c8928875c1c4ad8e69a3ceb2511e4051247460c3c909832b26a5664a1ad2b27e97bac9a9ee7b012e88ca57550c71ce164052b75a3ceb33))))
(br 79
(k 7 10 0xa5a069aa323a64f2b0ba9ac2c7e9114d55e444a7bf606fb21629de60f32aabc3c5fb033d88cc0c93bad4641d1720e37c9481a9d0938b5c4ad2e42ceb3a6120bb213f51920735538959d7270e995bf50b1d7191fa85c1cde25c1ec670e32b49c9c88bf49085d4ac65f6c1)
(br 73
(br 125
(k 4 6 0x3aaa47ebdc44d4f8894f7ec0c4788cbacdec1)
(br 55
(k 6 12 0x6b135879ec9b2b63a493c051341e964dbcc749e62bc446273343e6a8c853e1ed77e8c7075495e65b0f14ce1e7b939372b10757889bcd8f0b21638842c2e0e40442c6485c1d82eb)
(k 7 10 0x7ea567599c3acce678eb25cbe8505f3a8eb3bb04232d71d28cd6e0633d8e25685a0c889e265579ec75a167e8cf2bde626af313567c44c1899d3091e63ce5683897428a59e6af31cf6088a4b2b93a325b1d495a028ca0e869451e7d)))
(br 58
(k 6 9 0x4d91949c86b4d093dc4448539508a94668e3ce6a232549ee22fb232939a65053920719798d38388f152869ee227d1d231cd347838b4e0e4e5e66f)
(k 7 11 0x1250df5921e7990d3ce723c64b471fa1e2894e5e73523210349e3245ae93d55493a0725206fb9a95554869a0e1b1120e7494e34ca73ec788e68e20e79c843ce4e859a6f1378a943c8798e81a4ef3889a4509e24e50f4ae221532b2266395e44d0b56da68314b93bcc878a5a572593b5cde1af03538fd1e7352a42a6568c8a9a7b1c2a6227ec0df65d))))))
(br 103
(br 107
(k 7 10 0x8783d9be4ee915e8781f6724664a7b2120e27b37ba64f13033ba64e0e240c9495a86e987c2c495fa3f53f5194b26d2b42d5e3a5192569ea327d23274c243e8e24d89b51c964ef321a8c9270a11c4f7199290b1c44ace21944e5172b85c940ca3ecae4a538a1c94a738c65e62163da449f8ee5f9c41be4e45c65fb03)
(br 132
(k 6 9 0x1131473896231c9abdd03488929c49b88925465fa071a5abde6fb1fa3ed131ce3215f37103338591342e4ee9)
(br 137
(k 7 11 0xd314679c9c34dd30f3ec49e1a224a115287883539c60e216830de75519e62851124c379f60df27419e634d271a4a787a05d2af24a5189cc9dd21a6ab538f31e64e51ec7223037da4424e75488c740d6224e81a8e8ec948589b3dce5462324ad3985ccc968b19cb4c38869d84f70f839e62333334c16126cea7b86c9c8695269c0e227d)
(k 7 11 0x12b92c341ee5642d2b928f34dba434d0f83875174937490d20e7524c8b093cae8e49c948588b27ea3799bd371d25653d258587b3cc4cce32b0fa1f4951c4a137c2c34e9695a171d8392b4747984ad64339a6564ae8a2863a6f29dd2232509632233338c1c153338cbf488ba48cbcdf6af))))
(br 95
(br 117
(br 91
(br 146
(k 6 9 0x714f927809af590899f90349e561c4a132c750924e2049394275958755063a585414f88196193a047124e39a85ae7d212b7a667b913789335bc2b88495cef3f8185b26d6107121a664e91)
(k 7 9 0x27a28693071416ba564cc999f50950c4c5063a4591d25ed72461221511085444be2568544627653ec6489a2244d494588e9ae654ac93a45330d24e399454768229a88d742a68a2154d8ed0478a4516475274ac93a453301))
(k 7 11 0x256871928642c378fb274792742d4725206958869f64f11042cce3285c1c19d2f458a10719aa4f2523a48c650125e51e4efb60aac3ece2435194290d27e93a571988927045a452b4ac6582b1206584b098c89147219c64e40e162a4ac8b08e68e2461725153118689790d88c9e0299))
(br 107
(k 7 12 0x7149cac2dd173f16e89a172707d4980e325464deb124d8242c338deb124dd249cfd14349ce28694349dd30b4c835cec995187e9f49926e8b23274c249da7eb7ab60deadc9e164986527e714595b1169324f0b3ec956f03)
(br 87
(k 5 8 0x20c74a0e712167da3c3f4a90e9405272795849c9ca97d81ec9448ba449c061699)
(br 132
(k 7 9 0xc11eeb716ea3081102916094349442d3f375bc0c888ab39855632c14444d64e49e072548c4c889fa51e4a081609fb191039f88124e664d64e2c327a3c9522fb24e49e1608192a441c64a4ed0b93a7e06e9)
(br 137
(k 7 10 0xa30929d656b711155926518494e652535279e28b5ba44246660b124d164ca4428e168c9f672c724a4ad474449312585a569921695adcfa304932acb716e3887180a1a9948c9c4991112b9395299092c9d1926d1e930674d89345adcfa304ab24c49d5138a6424b3345add2303)
(k 7 12 0x1033c486a4a1628f24ab7959f45888f49bec6094623ca34340db259d937496562072586adcfa16f2b16f0b25643616e916e85c05320fd4aa4a8f11e2053551a7c494fd33aac3a5029924df6910b79998e2ddee2648fade4e2649c9e28b0b22de328085bc650151cccf7272c71d228e1b2785849c947d24ab71325bc360624a7ebdc459467b8a393c2c86847a4cb792c0d371d))))))
(br 99
(br 87
(k 5 8 0x49d1e79c041be56e912b3ed0b4461a3cc799ecfb15224c7b93cadd21ecfb1455494593cae0299)
(br 77
(k 5 7 0x3da3efb21247a4c40e4a80939143258988121f1345a12b7)
(k 7 11 0x993f41334f93bcc9c895a3285a3e4a11f27465e63cd2621a4ae032734c4ae4a79c2d32257390a11a6b1a794f9792b92c356f1312b40d6e16f2b80895b4dd24e5038c8465f7038490b4644ce5e87adc8f8992dd1e87d2c8c9a65b8d34665e26442cfa45add1e87ce45b87769a33038983dc244783d847c2c7b92c356e7d2162046d9592b7481dd6f0b86a643b946264e913cf61d24b2326321a9947bee4e91)))
(br 96
(br 107
(br 91
(k 6 9 0x29c8486f1ed4ea111345913849032069fbad4f1914e79887a2e5629c93c2606e90eb43d4e3e5214cc0440a021031d424912c92b1034acde7712b37c1ce224c850de7550845a44cb25)
(k 7 10 0x1091d681a2c95845c0ceb8ccfc8092f41d163a6130f27a1554220f253892a6f1263a51984869c9495a1669ba484c644949569c1cdeb1119819d640525699033ad0b8490327ad30aaf341cde46503106d353a7c6990b34e0299))
(br 117
(k 7 10 0x122246a2859a72524a1bc9f8c8959ea142dd1e46495adcde4f9cc15491928b111e911272b22251a0e9f8cbec8c8799bc8f93922558d33ec8c9a650d0739a9d3e142852240df2f39a2c17cba174e6a75b8d34ac0e72169a253301)
(k 7 12 0x42cfd28f192329f0b724a93a7e06e90d343e4a1255ba2d2b21669c5dd228c2dce7330e6d33de02207192168ba1e81ba61225e4651e1d2b12dd46157192dce73303b91f6f9688f9cb4c80a4a4d4b7a5c3c34c29e5292addd223e33038989f42434d3e4cc0458902285262651e4fbee4e91)))
(br 107
(k 7 10 0x3a48923b250929c49e1648924a7137a2c0e63ba464a0d75b2571307748c943bd25d2224770d73d80a6443e5622496518209e4891d244a067aa71022173940d1329e324b5214e52780848d0501276b10e20d65515d3242d3b27d636192840a9c85858ce6b65383f1bce34f0511d52258c961a7d)
(k 7 11 0xafa3e4ad5b87c04444ea809012c61f0d02e8e2a723e7d8696f4fd0743dd241d1f3c6020dc259033bc3e263e52b11f2c64b0d07785a564ae029993a448790f0fa1cd232f92a3214946521a79f41c63a56cfa43c56e967d48c9424656474409f49187a9e1a20e7b9250ea7d2664e8f28a99a1613292dfe4e9f0ee24a7741c1de4e839f4de10a7d2fcfc39927488b8d7493a4b5b3ec3e02eb))))))))
(br 126
(br 97
(br 88
(br 134
(k 7 11 0x5ca4b03081adcfa7523e4664e839279192741df6831064aa4a2767d20f092e49f0f0bf929724aa444a8812dcea21e63a0c56e4a6708f19cde9196e753e894c94954892d1063aa8519a28a8a532525433a15732b)
(k 7 9 0xf745d2327303206444b793cac2aa9ca2e6648c9b0974acee1e254b91724ac6433e7687c96065149513340e8b2512ab995c1c3dcbe5f99e1bc95a5e5e42437c0e0e256950914ad7335478b942447b1de6fb))
(br 95
(k 7 11 0x10d12b012068390307181b5e4a0ba9186be48fa0e41d03206d792881a4c4ace233c8cb78c8a18690d7c850c942a4e215695c9d43192964ae4e11e7348d2781c063a75103a09e212394c0cf1206f9388f110711869251d60299)
(br 74
(k 7 11 0x1ae83a4c7da1b3512583c8c959e6868736b8af05b37c0c6ba56978388fa567322e84bec959e621e8f8de733dc049592b50c366a812328688fa1e7b8090d21e79c6495a33012ec448b9358784d656731763e12b3a9ae7120432a4449e5687a861a0de67b5caf24b031239ec3e0ef9)
(br 123
(k 5 9 0xab848f34dcd5024c94526a9b3ac048088148e5214280a066a28b3940622fb)
(br 151
(k 7 11 0x3ed071d4b910b1905bca5355093240c9495a064c892c74ea48c759ac048c8b7838b78687320f0349e0215e9c90a81c1c50a6a88c3419cb73aa6b014090714595a0f010ca80a230d4c9ac809254044ad430d9a92513f0a1a8c0e4b074644958e8ca0f018e90109132c36225d)
(k 6 10 0x88cacf306526e4ad728a9a93701222445e624b0343e0e10392be5ae10940cd60215e87a06869aef913935d0192887c1cd742a046b8889961a80a64d73d))))))
(br 107
(br 76
(k 7 11 0x1033c57f0d11d699172aa93c7493c2d7f012064cd0349e164a5276791d69ba45ad592dc35a02790839456ea33e8e27490d1415bbe4ca20e8ea2d0b037dac933594156438c75160e280c75590fb4185c0d7f25)
(br 124
(k 6 8 0xbf17e878cf83a3e9507d87840b0449a862e84cf469c3434c4fc0d820ca122654ac0d9e13e5b87d1c48b49c0d7f25)
(k 7 9 0x1010b76099f2f16ea31278ca4a859190e250c9449c0606bf0c145893d24d31832b37ba421a92afe6a06f81ba41170781afd2621a494c174a2c21a43607255f9f56f290ea4650125678ba63a435019a8519449792740d4625d0374c6582083a330351c94398839e60640de2951464acd59e81)))
(br 92
(k 7 11 0x21a5163295a4c9f12b8b93e679bc4fa9c9792a4993e3cc9327e8afb020cdf0d4284ed2b8cd352a41c83a566f99881a57072544eeb2286530d12995cd64a34c3b9d22860f0b1a639837b4e9e9da4f2b8b90f41ce92450b24e8cbce122530d2148ca5aaaa9a9513695cd5f6b1)
(br 87
(k 7 10 0x7787b9d603453a4809d3270e98baa47d911869d228afb2252b80a647c847c9cea21b451e32521a0fa38a4e4a914044461a809d532bf085a8e4a4ed0b3e52a09ac5d033b1024c93723102889330b8690b032d16169974848a64748a292b294d4e654a044668a4ac45f6cf)
(br 132
(k 7 12 0x3cc809014fa6479ac487a467b99e7509f58858c359e851f27b92a2dc9963a5c4c9de2c5f642cb710d40546991f6b163858bbd9e1f69f4757f271622c499519013a61e3edee2c44452332a657e2c48eba59e202f71d2778817da8c495d2cf16249532bf93a4458880a047525d8e3cc40a159e9b04cd2df274a0285888bbdf613eaa9357dac57e464e912743d630d42c24b357bbed9e73)
(br 77
(k 6 9 0x404292755f90d679f458c944088f58bec2fdde33c95a06bf0fa818c9d246422d7f01102e9a08498a15b99e7520274a064b1d)
(k 7 10 0x495011329fa56e914b40d460ea73147038087574b045190329681a8e0e0a33e9d6322469974b3c495f22968b0b795a66733a901495323e41f63292a02752029981afc4c9de74874a04991558cac5f6207251631910b4cba59e304a312616f255884356f2b42cea7d08f58bec8eaaa80840eca65101a2aaa75868ac9947106581a4c52616b792a657f27)))))))
(br 136
(br 97
(br 50
(k 6 9 0x17c713ec1335b819352fdef131622ab03ac8b13ecac3ed8e3c67e515d63e64e50c7d9edee8312740c9abad1e1d6995ba441193dc0cf76785d558eb2a47bc9c819ee75add331d)
(k 7 14 0x4bd133dc4888931adc7b9e23c66a0e32b9385fa44819ef1d4d848a64489456e1f48924e7b26c3c4d24487d22532b722c941e3133d8758b294607552071912593851264ab33e0675bc6560a34d1e2819eecf2ac7581c49ba7a8e9fbc519818aaa330344dee678e89fbad273dc919d67b84799f2b2fe4ef1465068520223dd67b8631ee83ac6aa24e8f0fb639137b8f9939ee5a3dc81a463295))
(br 117
(br 104
(k 7 10 0x9f079478b94f9560bf2742d3325047ac43e85faab27a2a65062869fa8a998e9944795515baaa332b588a94c847da745256699f53e8516255cb94287d4745487317e4f454c8f7206992c5350f72fcb193d151e75)
(k 7 11 0x12b5392b49d0727c7bcfe4ab716e2dd161f50b2ac329123eade4a3dc26d0a54d1df62dc912068324e81a02750fa4a4a3a16b2c9c5bcacbe85083474cb4523a3e8d20e61622432a443297c7d5bc9532bf))
(br 92
(k 7 12 0x3c5032567d8d18199c44df6788d181a0c4ae2e7da4a25717206fb10a92b44ba9324e819464a857cacfb3dd03207271ee93a070b92a7c5392b92adc19ef192a2e24b0b40da245c42b3d137dac43dc5b962d33e85bcac9b3bd073787b91981b3df616267c0c678fb24f0b47bdda275)
(br 87
(k 7 9 0x23cc724a49c7d2267dd151d3ab44928ea9f0ea91880c9e567d8a5a4f25082809d6160f73aaa43a9019190195c9c928eb0b6890b23b4b49c651f649d1d516167563a649189b89892bc656264d11ef258583ace49cd15f6cf)
(br 137
(k 7 11 0x11d0a25889697eb73aa2c1d57e67bec42a3a5151d3ab442c50a11e33ac47ba06995f9652067bc7480b4d6e256f91f2d30d3419258ebdcaac0d9e24e264a32ddee81afcd109b779ee6992b81b3cea7d12b9288faad4e22c1df2d2075532a658e28c20c9322dde9924e7ba062ad323c46545add7e91)
(k 7 10 0x1d415d25679f480847c0d012027d3ab445f8b116ebf3e90b2561d50149616bf4ca441954e40cf1928b72ac1956e8b1ee8192b42e4e995f8748ca996383ab3c3a99e8b0631ee819d56e559273dd9f25206229033ab45371d))))))
(br 76
(br 91
(k 7 12 0x1135190b117137b91d4ed13818ab11d23b25555658196e4e911135190b81b5c3e881d25013a91d4a52b4286b9232912278c74ca48493a069111d93a07011038ebc64aeb080c2e2620693cac771038ea4e6548b1c2fdd6494759681c49e24d7f031033ad7f01aa8404d72469a8ec95e23dc759ee911ee8192975ac49189ca154b8ebc4cac3)
(br 146
(br 119
(k 5 8 0x44c24e2693a06912bc848a340daecf20631d03127274895ebf)
(br 133
(k 6 8 0x34424e9abf1ef130f749e9aaf07bd352251d015fbac0651f4cf035f90368b5c24e81afe022b32740da31d)
(k 7 11 0x44c95abceb33c2c65667b0c91a06898c73dd862474b23af13dd5e1e31f1598ed2dd6d10c335c911f6ca22490cac58922bf15581b4445cf795926a3bc69a424a69544886ba5ed12a974678eb4ac916897e811d650d531a34d95a4c3ee13477c8809e27bcac5f8d1acc0c11f5128da2564635fbae3b27)))
(br 162
(k 7 12 0x6199f1d1ee75be47ca3a651863acc3b58af44d034994b919d47d8913dcfb1626b9223883a9226bc4da2f94065e226f740dd327075819f28090312b81b5caf17e8ebae0e206d774aa46797e8392735caf33dd30b)
(br 66
(k 6 8 0x1a280cbc3bd9f093ac75a4e8583dc9c81bbd0b678a6aa50b68b5c3eeaa2fc535291ef5968cbd52c3)
(br 58
(k 7 13 0x32861cb4e268c9c484fa8eaa43297eef0d7859df0722681a1240daee925e9188392b485274bcfa849bc97a4c216d7908b79d32193a1323a692f3a42a5f644d27779273ac48c0cca74afc8187183b0c7d9d61d2d73ac74c9e06d19492724280c0c5fbbc68877c0e430729663a1e1a2d79392784ba63b55)
(k 6 7 0x3bc859df2910b6ba121870335e0e123031f7273be5f6524277891a172114b498def1748d740e0f1d))))))
(br 88
(br 91
(k 7 10 0x20eeba68d7252ebb2a149ca9a3bc97bdeca7507d339224b4ea1d5d68b2067c9362443a92f40eca7d8992b40cf141d721a64a50b819f5af251234ed0335e4a35d0a3acc73ac240fa914ae4a20f0f35c83cad0a1d6730699a929b2a142146bc96ca7d24a39a44ca41c23d7250c0c4d87145bdceac3)
(br 116
(k 5 9 0x19ed72e46b92b43d2d0d392bc5731722c44cea43d036bb44b292f4660646467a6e4709)
(br 131
(k 7 10 0x3ec1cda267c0c879190e2959f6cf81887c8d591bda6b9136959094948cb460685895a16d169b5c535297d91610a4aced2b8789b038ceeca94c6606c31a228b1f9d8a2cacd78b917b292110a34d2b1f22f2ba6875254aca8e69a1652eb)
(k 7 11 0xcf34463a44207653e8752458e67c4c5f9273ed03679a3092167da0678ae493a1e31c39c9df643de23c606c30d11ce124d9722e5221f27d42469b45ae44c378eab91a2d703c616b935e2e7d8d72e5a3359c8cf34c68c2432a448590368ae467a6c4d90368b5e4aa3))))
(br 124
(k 7 11 0x1e2bf03a9e5d6d118e68a4c78b3c2e97e4052ac3048c9ceb7d8fb26a2bcd76991f1232775c95a226c35d25938a19cc4d9ea310f6784ac3d8669c1c28451a29133ac69b5d1621f1321ed713587bad4e4d4858487bcac3dd22156f731d4278c4c7ba4e24e78a46263c5aed322644d275fbae4a3ac6393987c4cbf21e091a598d2989bdd86b7)
(br 142
(br 58
(k 7 12 0x1133dcbf2447b97f0117ed117e136a167a8c5f9a2344bf498484e25087168c0d9e207212fd87072023ad0350921226f717e4e49795f81ca54280c94fa464495394899516050a6e06c7848bf1d693c04256a1908a1898652857f0313989bdd86b71173785ba1ed72451633e1214b38b5da2e9)
(k 7 12 0x1865fc942fd86850d19d8eb42c85b464aa308b4282adef0b929a2e90bf4f4819e2a39d875c24a71ee75b0cc640c8b29d56b7053917213c59e17293032a2e42cf83822cf1679942accf29d0990955808a745de2857488c9e21dc6555a2c17335122651ee55a15a6a71d242c256e1de650b732afc33e26518b72257f5103badda616e97a257f0103badda611e932ac55add7e28ce967bc64a69))
(br 148
(k 7 11 0x49492b449c9ae42dee424d781b3c7585fa6e0630c970d767c0d2a26c4fbac87b0d0b07092abcd7679a2e90c342a4ab7122499036182e526f7689462fc2072f6897e9328e3ec4abae423ad7ec38385cc945c9af17049c9d22d174889bbcf70bf7587d89874bdcd73ae9e8b065488b9378f740c17f1381a84fb2510363c242842094313093aa8ca50afe0652d0321eeb7bb0d6e75)
(k 6 10 0x103424a13c6772524a319259d89135ceb8bb4410b6894f393c55e20725849036bb3c779e2224a1928eb112d753855c961243cf73ac509d586b7)))))))))
(br 74
(br 126
(br 88
(br 92
(br 93
(k 6 9 0x21296a0441e5a5d06321e120c6424be9720e8769a142ea222570799895c351941495c1e4a1df5723e4fcac41cba4090ed38b891d35054d61267)
(k 7 11 0x1743dce68f19c2050e33b4c43c47cace62333b4accec72464f8819588b88bcd65b2b3ccba4ad093dd1e48c408df2b33a5c878931bcf363855a770f3cc49cacce3cd0f848fb1f7191272b7b897232870de831560d685d3d1941d0e4ed0b37c3c29e9dc95174b91737cada685))
(br 97
(k 7 12 0x434f721b231ee2148f8cbec4cd2345c1c5594e6797e2068b478810f77daac4b9167bc3412d86a5df68faaa445591e25a1bd83273990d1079995686afc81a3d1623c4b6628b252a2b052e4b448e62e907323e3efb63cac98ab28488cc268622d1e25c959cc3791e2b31f24ccf86a2e0f0f27e33d8ef3)
(br 132
(k 7 10 0xf31077484bd06328123c85a2e8c89734e0e7d9cc10d7d9cd3e22c671f67348afc465f69190d21b3d4661e29e24e32ef79b1c838fb5f8a177874c8c7d9d28ca0e9f408fb13e7cc1c4d646bf398aca528122f3508797bec978ce4da3221e9727e0e19d7f238689329e8c87119d7e871f65f9cd8ebb)
(k 6 9 0x96aec102bb7789723df6c109299d56478f711195c6460bece6bf122678671d27d8672661b2d5d8d309599e06156917b916bf2321f619e46bf398670eb2d86aee629b))))
(br 76
(br 107
(k 7 13 0x8fcc422e4a8691f98be505504304e678a1a42d27a0895d150da68a2b04f18283064e306530334efa6f127848c19292747d0d18284c95f208f97542bb5f65219c733060a8110f1548793194a1a4142516578f1137292630d25285c257693039c2d0d988bf2ede24f52520e8fd1447cbb3712da485d98ca5835917e42cbb2ae6240cbb1033292b39cc437c058311)
(br 97
(k 6 9 0x22c7db1c4351147d8e2bc4c5d286b1ceb2b252098a134d91a861b0f11e444cf63bcc31d26262c79184da56c7a090d1e64da3f452469793695b1e2301)
(br 132
(k 6 8 0x216c70fb39873415768124c83a9a7cc8c27ce63e5295d8871ccbb12998a7af3779272ec79976af23eb79074f91152576737d92d0bf63c8e02c1)
(k 7 12 0x3c51128a88c04458754057e1ef010ae889266712d91a22756388b2222fe472d5dcc40fb112024453186c8d76247010ae78a02bf11514e7395a1622294c552727df65354580b04de252bb08ad2652c109eca576ef405e642c93123446167ba1a751d277c3c143298a95985a0a8890f445def31f695a169192d888fb4ac95c2e8a2571193c058eaf))))
(br 64
(br 92
(br 130
(k 6 10 0x2172509f2993534d0ba7c5c5262f2b2564944fa77175dc1c83a5625caf1be4a0e6818af5d9a7494462e26b0b84b5c4ad072253e2bd2631caf678cf0e633a7d76fb)
(br 154
(k 7 10 0xef292fb2c28bba4448cfa7a3e54474c2647550c62bc9f30de61cc9f5589f3cd0f1f701679e427701308a7c34e91d32b8b89718430aedf629e959cc99a3e9761971406132d2123789f298d710ac725d86a1)
(k 7 10 0x24c33aac3d8cecf19453f1e4ac16d3e67aecf391c647d986928749f6651f7190c39d8b237c1d0641c53d766bc5c19d76fb10f3cd0a47b0e3f7d1424ac50c1c87a5719998a192895c644acbb3386e652862e184508cabb232f31272b7d9745162e515f6305865153d0f6cf27a650ce4ade667d544feaa938cf2ec339eef3a2c648a30cfb21a958fa4052b619f72d07b2ad2b8b849d15f61cc9761c64bb11)))
(k 7 12 0x1053eaec2ae6a82882a7d770935c4261e213356b884cd58e4252e4d4799755ec31d27d882cac82c2cbb3bce911988a0afb5781d25b5dabc2ee7a48d0b749297d92983a323ee0a9f8488796cbb21695976af11215f17416564152983a7dae16c94cac4ad2ed725635d2b94ba4798f394bed86c1))
(br 58
(br 96
(k 6 9 0x1192fc5094caf10b308ded711148e9e8ca0f092128f0fb578af63a4c47e5624d1e3ed8e26647c1df224c399174add33520e74c8e52c3)
(k 7 11 0x22dae57cc4c7033a44459117dcc442d16d75faac0af86c44fa2ad55083a2c9b30be66222e7d8445ae4f459943ecce45aad22cf12938a0210d38be6623e455a5286cd4466532348b0c24709398d7499350f79aaacaf156d75f98e152156869ed7ef7091afdee7325c869297dabc4ace994b1d86a1))
(br 46
(br 124
(k 6 9 0x4344ac48d2b78aee0e4ae1aaf1764f837a2d9e47d074ac9360b5c23e56878c16b8d724487a861ac3)
(br 136
(k 7 11 0x2acaf08b6788b55b5c80880a32915598e25b0135e1ac315e09195a7dae31d86c120a78a3235e6652c809e66b9ec77a3e4351f41aec43cbb3395e25c3eaed3f2b2ae2e1e695995190571e6938cd147997633cbb4f8bb49d3df62a4c710f3992e3ed2b63cb447ce64bb0479bdd86b9)
(k 7 13 0xfb0f14f863b0526af0ab4885faac79b1d4231d82c304ba1e7bb0e924acf38ca5230cfb24a30e1f07ac88ba1e9594f4adf683d24959e7194a54245c49bec3ce32c3608a7a5b174952b41de2b912621e8b2bd760ae49a2d8626ee94a582284f120e509e3250ab28692788f1306b31704bd2496d652260b0d72d7)))
(k 5 7 0xab98b0cef26219cbb4998619d56d71ae23e730de39c1d86c1))))))
(br 134
(br 116
(br 88
(k 7 11 0x5466aacb4d170995da6c4891722ca9959371312d2657669b5c9592d93a0e2a448a2e0620c917bb0c858872eda62ec82c9cf71ef0b09729867a0c7ba5e2e106f137b4e562ec6730d3683ae4244bb6984eddec712241b4cbb328654b5364b44d97669c8e0e40d2327ec320691aee3309)
(k 7 12 0x12313053b3d0231c9395985aed32af133090af49d320c71ccaa57c9e0ac30cf2ed5e488ea24501618911d448b0e220d7889e359101939276b95e26caf638d72bd764450161d1532a910b3be5242e221870334d0b8292742cd302ac164e859a6532523c62243c9ac9c2a6232d82c5c4158e2a606c39584450529d0c88a0b2b10240e22789113c60b4f424206023aa0ac34d8c344461c160eb9))
(br 131
(br 100
(k 7 11 0x55c911ec67b4c968ef81a1621c6f2eccf69c943a8de4557609fa3db606fb0bf33d461e4731f76d5da642a41bd525581b0c4b94625ca38192b13261c0d528584bce28fa167d256a5a166f69b5c5192e5da0625c0cf2f7daec5352992a761bceb034d853677038c88ccec55677297784b8de43a3e9b0439aca73891f4b0f643aeda709)
(br 88
(k 7 13 0xcf30c51cd7246123bca926ccf030fb26d869719e43d0361a2c08587c641bd16a9618a9152c33ed095fbac136999691649414f91a651754a16d72e4445322329f8bbacce21c9689932a6c5350b190ca8cbbe12bb0d715943a47095d843aec92a2e37b5ceb06ba5c875dc250ad3)
(br 92
(k 6 9 0x47c30e1e25c875da15252462e90930eea929d41df4b26d762ecaf49842c0d9e40ceb61c444fe1624dd633df63ad863c5a705)
(k 7 13 0x82aec7cb3c67852ce70b5da642044f9def91de995d9a7091022ee0a04f19d770b4cbac1d4af7587541632c31ae578751473aabc444eaeb20675b5c1d57e23e8710643afdd619453662909e288afdae51c32a4d232623ec455ebb4c8398aebb176879d45d8d23a8879bd32af12b40e227c895bc50f117034cb5d9e126379c44ad21758ac9749387c144161ef927e22e0675c4422e06106bf7587557a6586a9))))
(br 136
(br 100
(k 7 12 0x10b07bba8a3dd4ce9f9164cc0c3a90342e4a8b88190b96c94ae881d167e42d2b96a65372724212d3786f2feae9b518ef1df21132f16384ca4a53cbfa29e47889b77cb64e2643bca97d8994d99c4d9de8b8194527a8f33c2466a939292527d859534f1f61170b3eafdef13091a8e4e1467909b4c99c549de4da168b81b5c4b8fb63a0640d1622c45903549edeec3)
(br 92
(k 7 13 0xef2a419e3d91e29c9e5629e534ae160f69b90342d47a7a56534dc942ec7b788894b4f13de2641454cb49aaa2f1959192a5d7171767b8a31ec9099c794b5de1d47bc2c908f296bbca63ac7ba5b0b2a496bbd1242c4999ea99587b4d8bb3ac9fc0cf78cbec31c8f969eec3)
(br 84
(k 7 12 0x89c052b3ec1d498c05364ad5e991033dceb7d8d73ad1622c9592222d2b75a3d623ac4d95e75d1c4c5367595f2b2630124695a167590b81b5d32bf15e5889b0faaf0ea9892d2bcfabf4caec519ee2025da664e4b48087d33c9d031323ebde26404bb4ad5e2bcbb2168b226a3085a563ed3cce45c0daecf1ee202c740c8b17e41922f73d9554b43dd7e8335d32c3)
(k 6 10 0x3ac85936f71d61f6910c6eb7ba148990b75a2c819ee45b3c48b0c3bd274889161b1c45dd64c477a1619d7ed70675fbad32bb))))
(br 146
(br 76
(br 100
(k 6 11 0x4242ecce3c8a32ecaa40cfb2ee13271af0b11622c39aee126bbbc51884a4e51c0ce21165197685bed0390889bed0b22a939de28e0671988790713395349cf2bb22c4ee4e85a8e0248de29b)
(k 7 9 0xc343c57aec61a1e2bd763acbb42ca76110f63857c9d862bc85bad774f09f7590b49c45b3c45b1d5e18e57c9d872b15e3ad3e808af95827cc6eb2bd761eeeb146af85887176af77afc93a067b9865f85fa6d161874743d2b6393109348cced712691c2576b1))
(k 7 12 0x12921669c14546520e47894c55b4e0b2b18610b48b1c84b0cca122c7216b930e5612740cf748c2d7eb12168792b4b87da44c34258e3bd161e29169b246785fa033549c40e8669881d862613c8f27e4e42d7e910d3b097ed709734902404f18f83a8ae91404424ae813c57e67881a04710cf408e257276f137a6d92a3))
(br 76
(br 100
(k 6 9 0x1030875dc24206c73d9f621d77270f798a424ed272267da9b4517f3180aa42068b14e39aee12ef094a8a1c61303b0884a8afb9091324e5dbec93c0e6211f44e2a93dac81a4efb206939768ac26029b)
(k 7 12 0x18e9b242af15e4c53626d9e2267da6caf5f8af103a69033ee52a9618948af90a62a9959d444e0a7ba1226d9e3dd0561c3c4249b638c722c9b152af5f92720aa961c043e50154b5c818bf7d8779f2651e6622a49b48c93936fb578a949cef6b9031428ac9c9b09b81bbe12bb))
(k 5 8 0x26caf35c3dd031a70914d93a12fb4891340c3ac242b85737bed3645d01425aec9))))))
(br 62
(br 131
(k 7 11 0xaf1320e73358bac217454c90b6b89917eb109b78a7dd6bb26696a1e6b8f12a55ecf1d6478174b1999d71911675a1e57aa4e6c319e58b4c5d842aee6613ebb7581768a90abc4283da7c872be8b3f1464b9772d8585d95ecf5490125a810baf112b37ac5a6b9)
(br 136
(k 6 9 0x17f2726c27e7ba157e5dc6419c792be561774515e7bd7632b91868997217679d146f30cb18c857b3c5cb0e02a9)
(br 121
(k 6 10 0x13e8124efb22615e813c5aecf11ec321627e57cae4e256a942df624ca92c632c727a2be5627f3d0c79f9ee57cacaa15f2b8592b5492f49c2c69b210912c69b451d6579ee54d7632b9)
(k 7 13 0x751ae809746f2043a833afc5564ebb7d92734dae2ec89a4ec780a641022bd272b256fb27a4b55d95c064e4acbf858812bb2b2664855d93d1c93c06326990b2325b22c4263225ac793bec8489193afd6235c2aa168ca7d460815d9016385db1cf15fc9c638bb2bcc75fc2c9b34d3325))))
(br 150
(br 92
(br 46
(k 6 8 0x69c9449c95b4e2ee921669c1c3064e3044bc1e16699073a501549bc93907858e941c9591257a0f1154bec3a5113064e44480ba552c3)
(k 7 10 0x54c449310b2a4d347982519bc3a50729986216c1498e907329707859a6c137837cac51a6c28df6a9889d412f25859a65190b34d820a72b093beca69b22e378d6d374a041f625ca337c2c37b4e0e3ed2b257272267da6e222166f30c816085dcaca786f2046395c9c8b83994d0237b4dd24d))
(br 96
(k 7 11 0x13744c478e661cad011256b9f62460214c891232b74c9c45d134add20b16b9d6a71d3090e64bb0e86093accac74c5c89c244add280b0c2b96249bee4e711d66b88148a12266030b2022462684901758b126474ca5aed3)
(k 7 11 0x44cfb4442edf66b849df69147c9493a162ed366bbcc1d6bf30d164b8995d9a7070c7388898f33ee9ec72ec14d232b938cf1f6bb4d8a1c3c67c4c48cad0769ba444e2243c38abcc383861bcc2ecf32e85d61c1c19f2b43e0e79c4e921f63cd114cc9c41cba4c8cf0de4cb1e231320e798639a622c3808fb1f6910f149932af2564d901222912c59f13057cace612b2ea5ccf5591353c58a232b63b0dd2a9)))
(br 54
(br 166
(k 7 10 0x41c4593349d5e84ba45da6481919759193ee1293b047589960a3c6b9113ccd7405861ae995faac1363ce3224656e916260bee4e18279c9c9b0fb9393622aa92b32795ba5016188c936e90c1445222c68e2332779bee12c7)
(br 158
(k 7 10 0x18e23d87111d661a0e1ae57986f3508538eb35d2729186c7609741a685838759368b18f09798759866b9048191975a4f3731c389279b98f0960ac4304d33ec63c055e18f01618d349c9b43c619826998f0118ef389860c9cd36b8fb35e1299)
(k 7 11 0x17e31a32839d25d069a1ecf30e0e244578c748c0622244c374aa47986722c63b4c3386788a4463c25d2b10d374a0218ee984a6444c979e6eb425623ad59162910f38c9d309858992121049123309a99f650cf393cdc9292774927122eb8cca4c626474ca484b1da6c1)))
(br 46
(br 158
(k 7 12 0x105452862ee5e518d73acc34660e2bcd730d434645d8bb57c9de65507dabceb21e51602c3888eb20287b0e0ea90f34584bcf393bed5e2041cd4e9f7581cd33271454cb4dae22c809ae7312f80b1d86c1232939a61d7071d68c9531120ec120260b4e2e2a487a4e999d6551e675cfc79abc8c880cae4ec134cde4fcf724e8cb0586b9)
(br 92
(k 7 12 0x3d8e6553dcaf34c959a61832b34e028c83dc9dd28393334c399a6e915e69c1ca717107959d619ea99f8e957895c9c74a030b46582699bc75a422aa7e1ee3cd5e24d832185941060a4e5721939633ac4b8e642bdc1e69360c9e32fb18e3988525ca99f8749f695c9c939d719609eec3)
(k 7 10 0x3a460bec304e9a291e1197989395ba4fb63abc465821a7014c91e55bac4590a31d2222caf127749e6c7202732a895a3301202404938cb1d820f779c04514eb80c1c8ca0e809e62bc67aac3db1e56e954b0c60885a2d56d7)))
(k 7 12 0xeb1e6d7424c310ab126684ae435d014c909031a046f4c96255928a1204b11ae80a64619095c98de61ae6f0e635cdeb11f6265ae8160c9c58a6c0de4c85f4bd02d760837ac4811624cd144cd0f37ae60ed3)))))))
(br 92
(br 88
(br 134
(k 7 12 0x1a6ab20669cec40cce7b93b69891cf47724719aaa0c0fbaacfd4b4ba067b91f53c8ba4aa7bc4558a79dc65a6911a640e962473d464a7cd676232c30eed355c3c24cf20a135926c3338937b84a64a21e778ba844ee2e97129258831be7655a9da72b0ce69a1219d0934e3219c4ee4a8bb4c41cc7090ce849bd42bb)
(br 154
(k 5 8 0x177091a61bccf5dc2c1a6f14890634e571708bbc5224ecab87976ef1065d8bb24e56fb)
(k 7 10 0x1054ac3caaaef05f20e9e24e56fb156959762665f0639f8be37a0df719087d56629ea5622f3d1771977853da70b1272b12e49aee0f711e28c8445de95d5469bc44ada7194b88ca4a5d1766f509b443d4224b0f2731722e37cae0a2ab4f0f33d7789cd3c929272b7d89db4cbb1095dbee321a7394ac4960b0f12e50aee0e81)))
(br 64
(br 130
(k 6 10 0x29d252564ada71722e87c2424ca334e2e4fcd35391d84b5c18e5da127ba665f4959efb21eb1a7e29da707)
(br 154
(k 6 9 0x12f21ca3212ef06743946fb3a46992543501a5884c04d79e88bd450121a80c265e1ae33b0dd2a112f434b0ba6564361e798d333e0279)
(br 142
(k 6 11 0x1070d383951125a8c1d013cd2c4062e17751929194ad076190109329ea3253c8bb848a746453d55a72f0a713b809be7e77a8c6189f97d0f3bd074aee280ba4b8a564ae02f7)
(k 7 11 0x107174a89617bc9441e72958cf5dd9424cce879e67914e5b8f343d86a10bb9e8d33ed2b2ed25979ef191457d8d7266405e66bd14f24f435a665d8f269cbcf70a7af8d72ee665187dce5013cdef458c8a74248fa4e339a684a1ca312347d2f7dbdeab11))))
(k 7 11 0x979bcfb3397d5450f3c9ee930ce3c8fb7bb0c34dae21ad30a2cbda6d7539f621e9799c793dd86ab2528c8fb0c39f9a707b095213f7dd866a2a43eec335508e941d25117495af35788559272b067b19ee9fbee2305)))
(br 88
(br 97
(br 116
(k 6 10 0x1073dd2721a63c8c5390648c91a3286bdeaa9112e4949181853c0caa2aca7a4681a0f3b33891a068399c4ee2e91a0d162acfb4650d7bce4496064b8c72a881cd523071a8a4a933389acc5172b)
(k 7 11 0x7d45aa4496061c478902a19591928b2b1f47c88378902a145c1c21335928c73e8971930310264bdc8f9eec750bec8793b4acce20d167b919091cfc84c9cf741d544654f0f0972329333945262a2c65172b388f748c458ce7bce426b318a9314254f0f21e4fc81d6cce20c43d3f2e9026745cad430d))
(k 7 10 0x10d4645fcfc8690d325f6f70733dd7e5dba45fa0e2063219319399073ecf923cfa2ac176f9838c92fdf67350848a04ab14f91a4e4f62e730e6bf2edd20939ceaa41e1ecf0f767bec48839a0d07748917daecb185bc7d23aa88ccee1e20c4b90f075db4e1b09))
(br 100
(br 128
(k 6 10 0x18f2334d0310254c6413250b1e4631e06bf41c1473f0fa794c88b1524bca140a663a9b142265364784be6e4be8aa139c244cd3781a1621c269425d28cd34091d11d45aa5e2d7)
(k 7 11 0x35c8aa3a8488131e3e213378391f17f1d17f0977883b0c4d5f709117a2869c7e6ed79ea8441ca8cbc6ba8c23b513c5099aafd2220663b0d0910997bbc2a32f8e840cbe13070d31cc4d916814391f51b5c84afd4325033a12bf1f6f73991e408ef23a849cc8eb1c2fdae6d1ae9e8b2c265e7ba054227a872fc21cfc4cc936b84ac86bf8ea2c61bdd5319))
(br 80
(br 97
(br 64
(k 6 9 0x27e84c9479bec87c3435e1e21f097c923948a710d87c266b3d2068ca1223b258384968b1d4d5ae4a50986cbc959ae41c1ad8e31e465f8eba48682fd15f6f7)
(k 7 11 0x3a4bf9aaacc71ee83a3248cb71ef359293574884d2c4acde91ba4bf3de1b29074a3ec7ae8a754845aa4de4ac83ca4f131d6e18ee912284c9415691929766b051e28289ea4af12adae11684d2cf786be47c8f9868c73e4418a787c36461099797e7bc356e99))
(k 7 11 0x414f923a6b89da0ae984a040df1d3993582afc22cfb4087520440bed36434d74746b8245f727474d73acd57eab07cc8c74a0a81246bf84880c74808ef4063ac703bdf3314758e4357f234d91d34c6f3e4425518286720b1f1d26f17e8a1bea6816ba641f449e1a3dcef4058e994d83e61ad384885c0c4c92b7cb4daeb7))
(br 123
(k 5 8 0x4cafc1f6915590d3a5014c8a0c059f270cf31dd231e031d029d2241bee32475d24461ac3)
(br 69
(k 6 9 0x282288ca78a0acf1d20e9405e2cf10378956bf43c745b9565190e475d21e33110378c050d23ae9678ab10e10f3355c4474a02995fb5c4bd050eabf8c87120c872fe1a4d50513f78c75d2c3)
(k 7 11 0x80b1c3ed2640532bb0e96789916e43533275fa4440491ba5329b13243946748a33a59e21a995fb5c5f89329e324c4911f47121cbf8683c60b0319ec774b0c489366b89b35d9e2328690574c0d86638e921cd710d0e940616f14c89b55afc126994db1c6b882a4e32444872fe1a2648119ec774b0ccf3f))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [89] [] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
