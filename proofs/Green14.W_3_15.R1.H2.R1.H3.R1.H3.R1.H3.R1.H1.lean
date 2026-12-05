import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H3.R1.H1`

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

def rootR119 : Nat := 0x801400000000000000000000000000
def rootB119 : Nat := 0x20000000000000000000000007fe000000000000000000000000000

lemma r_bits119 : ∀ x : Fin 218, Bit rootR119 x.val → x.val = 108 ∨ x.val = 119 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits119 : ∀ x : Fin 218, Bit rootB119 x.val → (108 < x.val ∧ x.val < 119) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed119 : ClosedState 218 (rootR119, rootB119) :=
(br 105
(br 127
(br 125
(br 138
(br 86
(k 7 11 0x17f171465f8bf2b8ee26aa32fe2e1cc8f0ce3b8de31a8e4e4bd8c4cd274f83c91b01434349e2bd51849c9c4b916b90f27d5fd345f84b926bfa294d99a5a27c9724c7d1629b22e7a7114d4d6024d6222949b22e7a0cea524c868d2529725e98d462233d27b414e56337)
(br 121
(k 6 9 0x12e9e9e44b58a13d93c64ac8fa9ec056a24e970fb595ca1c10f015a97a07d3b92e9b60844b058a4648caf572a30873e87d659495088725d72b1)
(br 128
(k 7 12 0x1362844c4e2328da4cd2746e7a0f236c9eb29b43ad42852e0da8697a49eb29b43ae44d8811fc934cd0e26c534f6319f5822048ba9b0d5c8691f44fcfa5ac9a9b2e57aa31729884393446cc636126b52e4aca831b939531427b12e7916a43542870f25092e51ae666bf)
(br 79
(k 6 9 0xe2871315650ea1304bd10d27a7d6590d50ac451d33548892947d51b140891f4a13cd1c939392718a98d1e66bf)
(k 7 11 0x21cbd23222e62b52c44656a58a8451b142fcfa26ca32c4bf4b63208da0d8421d365f9621fcc151d25195c9d44d8a1438631333da6d820fa49a8c44932145114d898ab30d1f542875a83eb044c936b50f631a264cca3c4ccea15f80ea8750c345f88318e8bc354227e874d9f56244c408813ea8c26ca14389b25d1a25d02bf11a96a9a9ba2e1364654681232a9439d57339)))))
(br 134
(br 147
(k 7 11 0x2c4cb2b40eab12b52e4305aa6d0e12e48a6d62571825c8b92c4ea0634bd6458cd5554e522284a3809ac5e89cd6d0e7c8c13e67615b3d15abfa6860a7cc92b7391394f992f997ccc5a92f3a8974fc5fbe676202890a380be42e4ad9ba5d7a2b73917256c891b56b01438b516a5ea7c50ab69a93)
(k 6 11 0x8731c5bca93044999e224a133d0eb50eab99c8972845c9825ea2ea32a52217ef917f31122c14f86397b3f33d5b2d))
(br 136
(k 7 12 0x892a45a97a9b2622629d80afcc50cf9cab4628915c95b33d5b350bf09b5a97e5497e622b4bd3151210662a1d4a67cf42fcbd8c8bd17f3508754cf58a13b52c7c4bcbc4bd3731a764ba7f3d56bc45a97a6597e106b52f4bf1465493e52c642d4bd41cf51217a60a8c28e879faa44193ea56293133c549d49c9464b952915c889946a51263aa7625d7b3f1365fb3d5b2d)
(br 140
(k 6 9 0x2b58f390bd9ec9c2765354ac7568cf10e67cf5620cf96840d34faa12c43d92e498faad5f853c734da0d0127c479264bab57af1)
(k 7 10 0x314bd22e89afc9f8c752ab462844a1c43ad44faf44893ebf9893d13ebf27a5fcb62e10e9b2d44daf4555e221c9d9cafc5fcd626f90b90cf9cab52a304608bd2e4c14b8ad2258f4d518bf26a2b4bf9ec9e2e4e43e50eb510e3e43e50f314eafcad0bd5191731d7e254b92b463afe734d17a17e26d0e8933d6a224cf56cf63701)))))
(br 90
(br 101
(br 134
(k 6 11 0xa123c3c880afd1a3a84566e9fa72754ed629b22a3ba4e8ba8c0bea12b87ca8c9da6cfe870a69b64e2b5019192149e761d49b86d43ceef293)
(br 128
(k 7 10 0x49d351354cc5423c93938998acf41fc774c88d0ae3ba6536264f34ed1e48d3b49c843a9328ba8c23693d544ecc51a4c91b08e3bc9d26bf27622440c1c6d3e6360fa891270723a6d9393123c47a3450c74909f27d1364c9b62a87)
(k 7 11 0x11f1927a89043a3e325ca94aac1c41a3a1f48964cc41f6628c887509193a843cb45ca347d9c93d05a4daaea1cfb318e8a0a42871173d12747943197991123f21264444a14867e9356c542347d07d4ee428da0c44b2662f9)))
(br 77
(br 67
(br 134
(k 6 9 0xe224e89cce720e236cce3a4ee03310e23e483a0eaa4cd6b0ff679c8b5c541b489b0c9e034b27649df21f58244a0ec9)
(k 7 10 0x8eae4428da30449a64ca49d070db1b38c043cc7523b115c8b9224c10da5ea3a718c9190db212671d13d998751b6971580a3c49c4193e2265164be49c95d8e93f15988bd3063217a369f3270da7cc6c369824f493c74a321266369595e8aea66799464246df315809f42031b44df21f27d8a8a522a54cc63aa1))
(br 131
(k 6 11 0x2029197e5895c7c8c924e1a2946495a8d24e425fd3423ca12670d3c8a14357e29699c3562752627c88ec860299222445154668e4c63a4c602bd02ccf4b18a93d4648e88f11a7d27c0642f3)
(br 59
(k 6 9 0x574694491a643261a7c93d2888dc05327923ea32621f4a18a92740d2386ac412e62608f94568f13)
(k 7 10 0x2232d1827cc841be3e243319996b12e27151392a6424742fe9a486730d998af11e1629fb5cce2b371822272d9891d46d21808499833b2272d1139888560cce1b5709656d1f07580a1a7ccccde4f50d1d4bf2c53e1e4b149c9c2351e4cca5ad727a688d2967640532464369830179817a7d98c547988a9f57b192d64c4c1aba4f0d58886a148ca0286934989827cd557e57))))
(br 69
(k 7 10 0x21c19c7790a8415cba5890e19c15cf31556a7c3b8774650e0a315569152465289322e7f8ac7417d0f335ca8c48ce6818878a8a5a7721087a1a2715a38870ce838a143c3443c5666246a19dc8741d2613188a2a8c93b4ce1b394744f6968ac059ebf)
(br 141
(k 7 11 0x11d43a8c83abc9f13eaabe479a5aa6c64438a34e9218ec044c820e2a794f883c85264450151ab40ce19f3d838ee791078ea02874989321d46b904499f119e8519265693e7d15aa18c844af45927d1d988c133c50be6aa1274523aa110e41cc42f53e518f941d0649d2617a93274264ca38cc4a143d5602bf)
(k 6 10 0x24f0d4650e21aa12b6422b55e183192b53e21a21aa13a886a86028709d989f22759e831114668e4050d2da7c1f47cd5531889034be1a8ca4d7f3b)))))
(br 139
(br 101
(br 95
(k 5 9 0x7321c832ae9f1f2918a150e3a14315809ac29683a8531808a17c8509e62a50dfb47)
(k 7 12 0x44ae4ad2c4870a31458a9e4a0879908a2a6a90a7a4f4ae7988a955a3f531127569197ea94504793e8792955a2b5431558a7c2421f47b2967a792c4264a18a899285f2232a152a1cae25b0725b3113141e43013f44f696f912150a864dc1e58b3da5c568e5845c92b3d4649ea871d18a98a1a8c891264a59eb245092241d194f53a5853d4cc04d64849dcc44e5fb231faa5286a98a12642b4f28da5c563eaf))
(br 95
(br 141
(k 6 10 0x13d2ae99cc407d8aa8692146588de6219f119ece42e2679e62aad09f26410a6ba4a862a3c66267c7498850a146f9999e0874e932af1324697a4ea8ca2a84d701)
(br 157
(k 6 8 0xf109f39857be50621d164648cc9d2d0ada6a62f13dd1c27a7b8088b29a98ae227d827b86ccc56916202569ed2ecf)
(k 7 12 0x12109894313a399f3913d33e87271318e850da6727e8a32bca18092178ccc35943679153f456c35011312860219f3921c97869014c5e36b99a2c8690d122a156850bf450c3672115534eb0d286020fd8c9f457b143f626a1a38a30faad122a16787d284285fa142569f4b98a83d9833986a03331722c4fa50b3d1620f0d0a17e8a1868a167ce42449d2655e41c7b5085e93a6919e3ca44b951c04d74b)))
(br 87
(br 98
(k 7 11 0x194ad4188312a9f21c9729cec9e8872b9494c427e2b3d3fc6c838ca2855a0c29f2a4910ba6511599a3ead418a3a3f4b3b93b1e427d012b677212ba78c4c5691a444f152880bc53a435234b299ec1933d8d90d25a9e89186b240a695b094583c06966b)
(k 6 9 0xd69721a98a0225939404d6f91018dab48d8a6a5a86d2cd625c2967b1b56b240c28a9fe3625c4b943714644b8ad1fd223b15a25d22533d827b0191a44a5a5cd6b9))
(br 81
(k 7 9 0x809013e9224063656af42327d8089186845a365f1327750b0493a46194ad9983fab4830914063e772026ba584f50f331ac2631579931809fe36c50ee115213588e9fd334589710e5311f3d9dc2247b3b9014b9ae9629298a7a909ac909fc80a8650d3129a1e36b9)
(k 7 11 0x11d404f32b516b91414450156cec628a147c9db155a1e699a2c56ced732112a5e848aa464a958a22286b243db155a14d3dc04a1942143153f51935bcc29516484f6ad5cd2c465fa233393261a5095a22af3121569ec7990d56a2d72b116221a52b048d89e94c98c6cb6bd4a91b1453c8792c5168d93d22d4ac9568549822d93d8d8a2aa4f68705b5ea558a9f)))))
(br 76
(br 138
(br 98
(k 5 7 0x11b211524fcc45f9470105f9f53e0faa380be49083da028eafd0e113a48cb90ab54aa1)
(k 7 11 0x2fc1f49f5fa243e826a8d7a31c48df2cb578af4c57f011464d8a48f390c1d963f431d6da49f5621e680a6ca50631dd467d60899a6c19cab390f68dada9f4c50110a579133f4a0a924d4dc7425c679c889ce5438e8634f89f989f57ea100fea14d8a165c849e07515e922866a3c5013688b0fe2ba8642cb3c81e63e50a6c8b5884ccf6a10f6659f57ead))
(br 142
(br 80
(k 6 9 0x26cc744c4858e792269089b63996af1fab110a4588583899dc4459e29392742d6cf64cc6b1333d86735d6d2e22d9ebf)
(k 7 11 0x149576a2bf17a2bb515fbc433d460d627c8463a8c49d0e5192746c3f8d72390b2d5e49c98ccc214d6216631b5fc041ac7d1d59625ccf09b3aabd7ef52863c4fa404f147d361f4b12fd960f64db1c3c4f6bf06d5fb2cea2fc4be66f118e588f15fd0c4da3d16ad14a15a549d4f627c838f6bf8d996c5))
(br 128
(k 7 11 0xbf09317a4a9acf14cd5f3d06b1cc5f93d4dc8c9fa8e91b2d5e4cc22c9b99d353d56c842b4af4a8c12f54b32d4613b65abc1ee9a67ab6431f1314e57e56826d7aa3296788bd2550abf10e15e9517a254a160a8c988d2bf63ce4438ee57836cc5335f8cf1dd5b21a68c732c9510eaa8a35ad2abd2aa0e244af49598afca1ab67b1b)
(br 122
(k 7 10 0x3ccc92fc578af4a97f2d47c09b9eabd92628938a19ca8d824b44fcc47cce57f1b0f65f8bf2b66a2bcc53048399ebf96c4c1fde625f2d628aea6ca327d820afa39d48327d7e2769707f2bc8b83b2c24e4bd6e4624c7b22e0e67afd5b21)
(k 7 11 0x4c4578af17e8327cc998a54a10c72fe26ad064abcbf988bf508a50fa52d553d56c849082f431ed6bf4b6633917e13ebd2fd2a2623eafd4227d8b558d850afcc50bf419233d89be48f8951395f8bf306aaa13145f8c5488af112bd1123e4fa50afe73318989526aa10a5a8982a0b146287cafd0621cb12fd3e1627721cc779cc636fd)))))
(br 69
(br 153
(br 138
(k 7 10 0x284484a5142a32c55ac70a32c5e686a0231c871e6a550b045884f9f48e93e80a1d4218e6356afc678bf0673ce629b438305468733cbf9b89b2b50108750536f3838651f48d4dd1d10f0117e90962ad12f52d4183bcd2eb9)
(br 142
(k 6 11 0xa119f0d4dac40ea368f652984484f258a5c528f6588eaf163ab414a9b438872c59e4f4294b1aea6c9e8cf3ce424865ef5162ad4bae4215725096210ac7918b12848731cf6284b12e52e2859ebf)
(k 7 10 0x3cc2857f01172418c12e5e6142b98087a9e2c72fd5b2112e838ad192b1638c10d231cbf3eac47a8c931cfaad2a4468ea25e022c55ab990c34609075c84db04b94393126347262870ad78c1d7e14a56bd45895b0d03aa0f2d56bc58f13)))
(br 160
(br 92
(k 6 11 0x1112471d2264ed1388cb421d3b33e7a1d43ac7450bcc3a91ead7ac843ea5a0b28d1f672246cf113338eb5b0593e8da3a9fd038e8bf2469b10ea3809032874d56897c1c97a1ca1a7e97a5de715)
(br 86
(k 7 12 0x12d1631d46511155474f5294b25083ba4c838da7f3ec8428c9b9e69a2427d79c544749bc44fe4dcae3ce8e4bb244560ea3890d5526bf1438891325f11475e23c54705978d6e4217f4d0fa234a550c862ac7)
(k 7 10 0x1ea4a8f3255461ea7ec4d211fb1907d79c5542c119e11b214b489bf480c543594348d2667c7542bf089a1e9627cf38a88ab3c4f92667afe32043cc626fd0ea4e59e79c652a1e6679f5311159893b22af38cbf542b1)))
(br 174
(br 92
(k 7 12 0x81a030d1397ec4c0972b8db5597c444bc98c4d4a17e7d555622ab1121ab181c743043cac64688851c8e0219513404f398c543e8da1b410f1352cf3519f4aaab4ca1e67d1364b9b43f8aead3c8f34344d92f012771146c8426d071b62213675868751b4a58e92127689c455b2d)
(k 7 11 0x192485ea4852a44d1525546c10f38a8fd455361f433c713a86495c8733cfa9b868f11930d4aac433d821264ed2367c3562bf101868b18e907889234bc78cde2a26f150c22ba940fa7f79c1e4240497c451d09f1de464b94b216490720e8ad1c31a4d7e27a52c44898a51ee871d11d44de20fea588cb4aa88ec8d3b8685141c971ecfa1611e75597a7a9d9854b211213e9622c52152c558ead))
(br 103
(k 6 9 0x2328aa4251b041f63248e1a3c40cf3b41c652a434a1a471d50ac42449199d1d509194549cc3491c7562bf0672a4758c90d12f01908a1ce450c04f38a8909e4a1a1cbf1364bac63ab9)
(br 92
(k 7 9 0x838a3790cf3b25a8aa0e751e63cd6251923146909d4f3499dc44e728a8d61dd26183211832d127153aafc28a5c1faf34043065a758c8adc35019091340e3a4b43ace4a194950a4298c74a1c0449bce2a87)
(k 7 11 0x3387b242933b83fc350123af10ff21648752aa869bc3c4fe7b63ab4465fa10e9f25e1a435193c4455e64751543a84475e28aab58e48478c749d90e4c4a114a957ec643e8f35095b1565ac45894645501131162519f50e1dc3ea1de719435362944b9ec9f232276423ce2a8750b043c6761ec878988c848cbd1d50a1cd648c40e3290ced26bf))))))
(br 62
(br 153
(br 77
(k 7 13 0x799233e4ae4ba049f13a4b8f2ad12144e62534754e5ea27b23808a186a2a435212947b067519d55ac7107868fd0f3150873cc359eb1131107488f30d588f54348127d42bf2264c62a272512361a0a21a52ea32560223a4fcc45192a144979ec05e2bd0977e9397aa02142f34062a0b1284cf390bd21d47013261ac1)
(br 141
(k 6 7 0x4fcc4851462fd3ef117e4555f07142569f2182a32bcad7a84058a5055aa3106498bf2b4c151a862ac7)
(k 7 12 0x56a5c5897a9f16c4754214ac749890a3a8ab1c93a2a8757880992871d4f32f52e1151930743abca31013250e2fcea2e5e61e7154057a97a59ac2b452dea56abd9212f2113d8ea2a0594392e5390abd8a1279e9215690d1431583abc8395a975c8976090d11d4851557b14276979085f51ab58e226fd1eb2129691a26234a1556430d13e568ea2b49f50c544892e5089f25ca1adc757e7b)))
(br 160
(br 86
(k 7 11 0x11b2b628cb144d3628d963c6371d2068d88fa48db1915d1b67624f5d1b59f1113e498f64d85197f491b69a29a3ab2e6f151261370725d153a90326c81b2d1baf8930633cd6ca5ab71fa689eb2c27c9365bd5e62b6f54f67721)
(br 88
(k 6 11 0x5ca624c67a8727b3b1394db3cf10cb518cb3cd261e6cb4f84f9e7314d8528f6679ac5f19c5b4c543150a10a54550733ee29b10e9d9e667a563233c4fa1cf32849ecee62fd)
(br 92
(k 6 7 0x14a46d471d24e4b89da373d57843c6d47010bf509013cd2e1d48f88779a855e4055f23616596870ee40519439d41d89735bcd4715)
(k 7 11 0x8f0923c8b29b0f5466723f5221fb191495098b1579a8ca594d8d8915bc3ad1ca4b3d824844669af513f150ea4891b4fbf427d0a12e8724d8e48d134d91b26d9f1d50afc4d9314891f2232746c3a9f29dc844fa0279c543aa7691628f93f5014a8408c2324d641e369db14888828391d7ab2d4a20e8cc04a6bd49395b90c744b87cc4e72fd079a34a523287638755fc5542af))))
(br 144
(k 6 9 0x236a326cbf0ee1ed8e1ed2e18f1b15a4fc8e9a5113e498a325cd644c2b6ad4bcfcf62c44bafd36750529629f3389b4b87b24d8f3b12e28d821431517e518c14dc356225c65a8d7287)
(br 141
(k 7 9 0x1625e8bd78cc428cbfa69dc2c59e2c6622c527071153e6721f29b988d61e7154052630458a4e0e8707b4d87ace54629629422a862b3116251ce50e2b2a6ce420543150ea528ee43a6d9e2f4a51e68aac526c7)
(k 7 12 0x26d0d05889fa8c0e1b230d63d936918950ee4399e9b14632536c109f5084db3d62bf2e5fa19eb10d667afc359715154d4daf5e319058bf4a5498bd4b89cab44bae4bf3d89cac45893f5e8c789bc45897e25d7b034d8bf262b140c58bc5971d09cafd4231d375184bc8d313d83b98e930933b98ea30679ba7c404a15c8b49433158a1d964dc8e9e6304bd80c8c304bd8ca1b2f4c53715)))))
(br 153
(br 48
(br 157
(k 5 8 0x2fd0663c6c5798f1312e4990625a2e4694bc84f64f49ec05390f61ee47219389320c569ed8f0d)
(br 141
(k 6 8 0x40546bf2bc28c956297e9f049ab4a15f87b2c55f0711d202ad518f50955195b013a9f2404f51064990f4d15a7ac7542c7)
(k 7 11 0x2a4b14b97e15ebd14620464a1d5ec57c8a518e5fa346311d6397e930f34062a2fcaf3045f982898694d3f50d1eb1dada1d426b1725f92741cc756854b144991eb9086a5c8f34ab4ea0874f992a929456d1aaf7c886a3ac52c486afc549123f50d838915684c5fb1345448c357f7112741d5e52cb14852e454fd5fd6c4b93e173152730d5fb05427b)))
(br 77
(k 7 11 0x45489a2a17af1ab99c809f2478a9988f5405318e9318aa1c5e8f54063a404c12e51f13e304bd44cc62b27262404f58e8b13048a84aa42f380ae480af63e971ea8084f60256c54569015cc851e2b6aa2c479a02b92027caf663071522c454af43cb043ab242a4a35ebe45ea464e2c4245ea4051ab912ac110124582bd4b95515a54b260f0d)
(k 7 11 0x86b04bd4b9131470d6383247ac752ea912e4358ea36283d63a8091579a5d7228d7e6b0a36392e152c50bead2fcb9a68ad2e5e62c4bf0bead10d4bae59e7b051bc57e15abf838a94043d546bf2b58f1b)))
(br 86
(k 6 9 0x3151f2428ca028fd349092780bcc24c9b2c91e25c58a6e3ecf115485e62e49397d9e12349e0ecf4d92148d1f65d9c28c91a4d1f6583fc1ccf23c9199e4bc7d3675)
(k 7 10 0x262950a57a89b28d2ac12fc19f1911346d0f317eac44894a44cf90879ec444f88779c551d54b14478cb16254c6d26202799ad2e52c0ea6b47cee43c6c91a2acb51891115468cf21cdb0112336c747aa3a2362af311d9c952938368d4548fe4d8a9d536b9)))))))))
(br 122
(br 121
(br 135
(br 144
(k 6 8 0x931fc9f0950c2a59295b24e4ad1d32af19628556549072955a51d3b53b1c13b2753b0420f5d459073054eb9)
(k 7 11 0x156c713953b0429e3ab90c17c8fd9c9419283695f4d06b22d4ec18c8a6b241be9aa3b1c24e439ac8b53b06624d46598e272a760cb4a0943250e2309922bc36aa58e60cc6b29502952acb57835a644c8990e693a2682c51924c58e95558a507324556c920e7c95b46cd6c504d53937d3d273589dc9d0ec1538ab2bc35a9d733d))
(br 131
(br 144
(k 7 12 0x591263f955234795052e7d0a510e46ace953087f4c53251cfaaf13a4a94232d521414694b3d974939bc3d86145a955ac713d4594207f3ed75334d82472d4f54a07b234e9ac14a9b22e4622e96594731021ad3323aaa827d0259f54a43a854ec113608f37d753d9994323c8ea85162854eb9)
(k 6 11 0x17297136304d6a70cb4aabc948af29e7b27056d06530300da99292a52928153b04d62bcc14acb42e4a740e7a08ba8ab4b929e5f1d14a4a81ec8b63859659e44051e9556843b244a87f43b2d5f25))
(br 129
(k 6 12 0xc714d132fd64852a658aab2320c7326a3254a541979194048fd052a26e971373fc8c5292567b1e42ad04dd76422428b27a90a6556c10ad0a536d764225c9fa1e3ab9)
(br 128
(k 7 12 0xa7a5c8c1557eae64660ccc2555b270cf48d5b2105390e146814bae6662e64e2b433d5ac70a12052e25d1653ae6431d24e559821366f5c87b09748cdeb915d12b4d918a72666ac1518a7079aeb06431f15e156a12b58e4cc996293d12a99893c8d32a360830a1d723243269a8913d5c98b230a362be45342429ea1e765db5865286b22626d2553d648a6a55212933d91b054f1b)
(k 7 11 0x141324af0712842865e815386d2544b99e12f23b0a04a199ae4282979994126723518a4a9c99a5e5e266b9266a0a544a90e25e6b40a9e96c114b21546578b92be66262c14c931172890a4b14b93990a2e45250ec5a5a941023792325d3d3b27697a6a87a592f25a98a1c952929a92b7939b054f1b)))))
(br 145
(br 83
(br 85
(k 6 11 0x4f45886b252a58d4b43dee1ee90a4f011922158b13097908892144aa464f0d091938c542c3ed6530c38ff3912327898c94b47c9432715b2186cbc43d0132491358b38f1a79fe424352b1b)
(br 103
(k 6 11 0x254810852fcb9304ce2fc3f6829cb052256c4c4f95b0d12133859a5493afd21298b33054701042a85721229b1228b5f898a447ec058307)
(br 79
(k 6 8 0xe6953dc8da5e43deec50e69d91b4ec5b21a9b4a90f7bb04434e60a2738d829a5e7305139a151643536bf)
(k 7 10 0x39c6c5b22644d226b17e9b0d6258732546b528c52fd1a2e4c14dd342fcc5488c54355b29091404d6404914d90f52c0e6f744d2187cad8a123072564d8f98dc050f60a648da0e9792a405ee28c80a1e6b20ea114643cad90c357228c45937071f210a9936c6d7e4bca30489926bad8f14bd2195c1c1aeee9a90142c6d8a93))))
(br 76
(br 95
(k 7 10 0x60c4c4764e25c04459273dacc2ce021ec932ce42ad2261dc37a2d5a910da25c6d3d93e4e4912b69641d1340cde4e531429f451c7f0ee838559392f5b3dabc4dcf749e0219d273de26818404eab30ea33a860e9b)
(br 89
(k 6 7 0x2553e22d9e6710343d3e15a33c4d9f2707515a9b67c1c8f91d324d61ad210659bcfaa3808cb127809ae0e97)
(k 7 11 0x771faa10ee95079838ab89942af26a1371f4a8809ec9f2adee2acaf89ab487895127238971dcfb215686b12193c3c35c1d5ecb1464dc35bdc3de021e5213dce6775580e6631ee6f56c8448837c855b0724248557014b8ab14ca34fb145183baac9f628a309f4aa6afd5086f0eeab202cf27d36c1)))
(br 69
(br 103
(k 6 8 0x14aa120e9b10d13f1d0be205370750afc2960eb32022346d3f4529431d81a1a11d5fa844aacc3a8f742a6e0eb9)
(br 85
(k 6 8 0x7944e8e570b9908953043cb1443e864aae68e770b321a90b14ba3f50310162c84f24352a97142164a15c9214050f1e31311350d058af7)
(br 79
(k 5 7 0x3dc4a64251b2c4a64251881cedeec5304339010c2a14b8286b70f40deebf)
(k 7 11 0x83acc770ad2e4ae9720e12948ab4214cea1a389111d9da844ee024a626ad7bafc4b8a11c52f28cc920e3b9214bb2d5a40ca685f949dc8ea0256a5d7228c25e7641d0394a84a68f725e7625cc62ef0794ab57e930ee4b8c57b8c12fc86a1e80ae4808ce26ceab321a095839868278a02ada68b32fc89a1a83ae43de268692d2b6a7d153383ab6526f))))
(br 146
(k 7 10 0x29495083d9cb228cfaad1264f92f2552e29479137135787725d56c910f3ca2632ccf4a84e9364a9fc4db3e0e27c80aad2eb319e4f89f33d13518519f54213ea50774e8f736aad3627c55a5d66c11464f837a4c9f4e87d12e2549780acd5a26c8d9369325a568f9254fa7b2364da7d42bf)
(br 62
(k 7 11 0xaca931d1831915a60c8456aba2b4a18e95d255fb41097578c14f44bc353628cb31969f24c2fc754b9ee9f5f13e7b8cb4354628c9557828c9593a7c97598b3202a360821e7b27e62a121ec12062b60e87d057f4d12e12e2b9eea12b44854156a4d7e0f2cb3dc3c92ab3282bf4fcec26d461426b26d7e137270754dc1d66cf)
(br 55
(k 7 11 0xa31225293e51b144b880a1a9765ab41accb4052eb913e49d46bf07b9392eb313d8090d41d01a690d94886ae4ea12f0d15b0767a6c519365f897226a319e4b51d3a89183a029b5c8a320e9b25cbf107b3b2c51890c1d2ec556865a7c938cb83a549499e20eb93aa6c40a523aa5d6612eb30b59967bc3d12c521ec1089289228089587ae55741)
(k 6 9 0x127518cb142bf17e91579ec122a12b57e0f635ae4bf57a4c358b92b59667857b14bf276b9152a12b4f6972361eec52cc49cbebf3d84ac3c4ed2993c34948ea59215969f)))))))
(br 151
(br 137
(br 85
(k 6 10 0x24a324c14c89967c9c6296649d9240d828701ad5ba0a94f92ccde4b5393c516c719e33d5a24ecf127529f24b59ec725a7e9553e54193a72c148848ce4f1095488493e54136c9d92a7)
(k 7 14 0x26c5c8bf7c9194b41d4fd1f6aa96a844cd5b7ed05660a32ea2c991f47560ce42954e27293a9d8210228a52a0a72a75c98e16c53a2d7e910b9838b95293912d4ce5225b5b9ca85671d15222c9ca4ec1539392664b1529c93960a833d0869f5372759b2459939538204a559b1c25a9e76958ad214969cc12d221cd5b2714e4c8990d6a740ce536cf))
(br 134
(br 83
(k 7 10 0x628cf5ca4c12e36a4d5250c749d8aacce5220eb9314329f21ac35dae72c1438b90da2eb055691129488e22444b9c55667ab46289b039ce5033b24e5ae731b60a7c1cc39a54f79d91b1ef3b498710bac12841b52a52cba9155849d226d22435a5aa5b144a95249d42b30a4d2c9d936b5ce6362ac9b93b050ec9)
(k 7 12 0x2fc67ab42844b1ad0e67acc49829f2149ab4549215c893569933b52dee20e6099f2181a2c43a529fa0e7c843b243250e67c64458f949845966f94399f39508aaa3232cdec710ec9107116cf50afc508a14f88764acc25d2667ab6c22b4b94fcb341c2e516cf9084649aa86728724ec92329c8de45a7d8333))
(br 131
(k 6 8 0x116b31729b19f2b17e2e6564d99626d9ead0bf19eb3a38c1958cb136cf568ad13640ca9d2d668764c94ad93631453b1cb9959216588b1362cd970343881a2c9b4ad9f1d)
(k 7 13 0x133192609732b0b3439263c47899287998bf0c959a1d321224fa14608544da8764d2c2046d62bc54f1b059ca5321673919f418f89f18ead07d4f95ab313e3e93ac1166568b92cc8d1669d45b3e4233c67acc2b4b92ad2e52887598b92859e12ebf33de28b0bf4b8a132cc5528a1598b367a663a33c325371f0c9a885fcfc63a94cf78c764b03))))
(br 124
(br 103
(k 6 8 0xbf13ec1121958a5c85275f84cc8527121a3ccd67070a707b93a857e49d2113a2747d50ce56649c5064ea32ac9594193a420faa1555419ca9d8313)
(k 7 12 0x998c9538b329e031b236050c969721a38a921a25acca79c88da9d931313551d7e27b47267271329992c31e668b5994f0f054b14bf908bf32e1e2a48d88749cc729e1ebf9da4c908954854e5f9330c15fa9d27868bf32c5fa2d332422654721ca749d6649c9090ea76089315d270c19aa9d7f3b87a7c4e4954854e2764a46e1a18e9112786b262618e8b0c5938c53ba648d91ba989a99313254879da9e1eab))
(br 142
(br 103
(k 7 10 0x29ca10959bca790850c95337b852a6cab89ab4939218383c5333d0a50baa1459332181830a9441e069913a5293b4cc846394e8389cd743f8f721a3a8626b3083a2c8187b89a6489ab481a26a1ad89944c81a4c5090344d33359dafc3dc9cc4c245373337899bdc2968707085509213dd4b03459274ad0744d4eb9)
(br 85
(k 7 11 0x18a599e425cf2ad13989ae45697291113649014f4f76593d44d6725242958b38188f2849094278ace262e4b343c2957263c841e250acd0e284b363c4c509920e2972958a5cbde768b0a17b92128c98bdd9625c9894290a958a44d2725d669924213187c844b88f52bde764f5218d8509735d1425ca14f12427888b1fc8550ace26a7)
(br 79
(k 7 10 0xad27a1e280cedeec914a08b52c3c24ea752c6d0e518999ed2b2623d8975694e52cedeec528e2362161e81a6480a1e799e9034ee4249d46b304c9ee1e21e939ec8d87d2029993acea609959c9c465430d16627a8598c3c4589959c0e76bf)
(k 7 11 0x127b5a36a709724e7b50afc206971eea54588f2954eb909640d322b70f29eadc0e4249c5293254c3c4954a4cc0e7a29cafabb210c94c94b411520a9b4b1d4af10aaabaadb1cc222ca75c94f2d63dd75352a6d2a189acc2b5965f90f40cf61970f40d4a40e0e29c5294eb90a76298e22ca75cc8432d5a29572f709724e7b9ed4224e7b25d5a53afe7693))))
(br 103
(k 7 10 0x244418f640d139290711f13434de4354ead11341d3a41c48c4c459334fc354221b3b24e28626839ed5abf21a899134c843a844b6263f49d81a648390344e8ea54190d40d3e18e1ee4f1312a92933031370756acc5381ee670d44d4244e5648889a1b3320e89a9d5ab9)
(k 7 11 0x1338694ebf21a4352e53ae40a750c367240e8eb30c789913a3a94538a140c3c67b1313329d430d59b245045fc960622ca7869034cd2583a4c2cc325669929e362fca0a4ab38189d9ee64cce1a9f23611f37d042b59325818a7868c711b4b54e911727b94e12b4763ab440d1bb4a4e2467a5065ac91270f145b1d5a14ea11164c94ef164ace26ab)))))))
(br 92
(br 128
(br 139
(br 85
(k 7 12 0x87122af1458f93548c6f359351bcfd67a5421ca09e66a12e4a91143bf6762229aa368d2b422a6a1bd2afda290d514b5cd64f4b035a148d2569a11d3fc34a79ae6e26a88d0c3792752e6a88c34a1a369d95fb5cc50e2149559cf49587710a489bc87b59235189765bdc25cf2508ad079a69b52a11f3bb04cf25c299a51b21)
(br 81
(k 6 9 0x5792e8112e476c65789eace4e6322a32cfb4b91d49d6612e98a9f4d2cd7a6f23aa795e5994f46493d2e427b1161667ba589ea624b205118d82067a8c91333659f687)
(br 83
(k 6 8 0x22c5357e535ee22e426314d7bbf43dcc622c25d27a5829a5e766390a34214d6235164ecfb09dda5119ec6cc61f6a5cd5331663ecb344cedfa87)
(br 75
(k 7 11 0x2349d9f67986d6594b4ee228711a509ec4392a6f0ba4695a1ee4e959273ddf6081909ee6714c569ee76632223ce6a9b8cb0a73b9088b3ec167339ab2d0e2973523a48c9ed36773310f2715a2b4d3213d886a9aa1196584a6838cb9eacd02790bf52e6a1f69521cf740a3a08750cd69e19e3da5499a2252e6a873de76fd)
(k 6 9 0x7b1023d9153050743a849090e2626f2767b0793d92149cda83b3c3f46f8c8a2dad411e942874aacc1ed0e2fc874882cd02630da204a159a1d2aaf)))))
(br 121
(br 144
(k 7 11 0x4ec4dd26a3cac59d374bc8c28527070c122d360fa8e9368751881079aea2a931194990e615784d997355353b0fa509031d4bccc4390725c83a1cfa1748392e7d1b50213c83a2c6d0d649e6a91a769746a9c468fa4088fa34819a86d48c33cf23691a40cd64e11eadac8cf19f5d19f3d9d82b59e83a4c9ba0e8715e5194e24ca783a063ab5)
(br 67
(k 7 12 0x6dac96753df73311a505593e9414d44da067b2726e3f53d9984a84ddad474ed033d93c64408da7e8af5067a21457a54379b45794653a069b1b07d10a5915593cd4b4a0e4ba067a13322d224fd374cd42651d448877509744deba7d0868392e811564d927539b6b31d)
(k 7 12 0xab2bc4d63249e2a9706f4d9564b91b4cc4d95737278939165aa6cab12333d022ac7d19e8122a9cd73d057937330408f66785f37d652efb8f89b2ac3e8daaf8d89ec9c4d95657d3d3313349d2efb8ca54918609be669387dbf42f66b278f8ad4f49ec8c3b94f4d8d8a09f47e87956cd453dfa49cfa810fb24e6f42902505193eaf62a46c116772fcdc3e8ab5a8df2722aa70de53a5e3aa3)))
(br 145
(br 83
(k 6 8 0x14d0a6cad1b31a769311ba7a4e12e35a3412f3d2ea064246493a34a6a7a86a057ecf10a46836a36420858e94deeab)
(br 90
(k 5 8 0x338ee2fcafaf8bf3de76931352b526cf0792b8868d73d4848ea8cee475eeab)
(k 7 10 0x83abc9d942970ae4b87b1ad5e9329e578bd4b99e0eea320eaf25c1dd4659215267d127518630a335af52e12ebd1d53643c519363dd2f1d1662aabd0f24ab3d364753d55c9e82081a692b12e939ad7aa30973589786a6c8a8b59164eaba79bc20ea15f9464b8bf2b4a325d2626c4d92f1d0a325e9a41ceb4f378a79dca7a5c950eea33dd561ef1d0973de76136f78ea0f5d1563394319d2e83d3d9e8b)))
(br 142
(k 7 11 0x40c29d672714ebf0799a8d240c84538974c536f70752f656659153dc4debb2140cbd8392740cf617e7b1213dcfa53a5e76931ee8d897087a3c0c4bbdd1623c8194323e2a599e42ce7a445ee855a82ce4e2ce373d4845ae76f753aac8d93d0a0cad26f73e8909ef2b093508f755c0d162ac7b88f1f55a40d274ec7bcac90c6d42935a88725621636bf4854ecf)
(k 7 12 0x7d3ed12872f42d4fb29d7e7b8af22cfb10d1b536b506d938fd4346d8da9d0f3b23610a48af46d9392b4582ea347912b49d3d4687956cd498a4f0d08f9391b49d0e7b9b56a0489b64e2766d8da1cf753aac2f4ad93a568d8fa4ad1617e46d0e7ba6df61ee93aac8695a935a88d90d40afc4ee4e215271b55f0db3b8da1d4ecf)))))
(br 136
(br 139
(k 7 11 0x28d152332d08b2628d53881225462333b4b886aac86a8ceb39029d17139689da9ca325df614e8b4edfb2b15618287538a72329ea1d4a938f798c3c2ad4e5187f29caf46829e970750cfb1ee52cec83c4d1647d432c6fb49c3dcdb3b4bab4516c24ed139ea1a21a8718aa32ad821faa706d7eaad9e44e0e46c9ca7aa2bdd0f1ee22d3b89cb66291)
(br 125
(k 7 12 0x1372f988a529c208e26295a9712eb114e4bafcaa94a26cbf98bde7693059d1426e633910d44a6291978b34c421a36a6ca99f92d599d43295253a449697e8cc3e768714e548436727ba6cea4b65628a3deaabd05fd554e0cb7d0ca36d5536fd05d5397a5491336cb5221e44992ebf25ef713653c4c4992e7ba5a12f2d36ced5acf)
(br 90
(br 103
(k 6 9 0x1272b126435567503c9eeab0fa33a95164788511e791f50d10a3aaa5271d03dcdaab47820c84bf3dd26ad)
(k 7 10 0xa71464d9d48e95a3dc49e470d21b073a844c345291d98bde76930aaa1a7510345a36659310be598db0d4dc765e21a7513626d663dd4a136f798c742cc962cd170f9da1c43923869234c5ee4f447d319dbde1e2ab1d2aaf723ead8875988f2cd238ec34ea2bf0d21b5b24229e1b234548691245893a067bcfd15479b55aab))
(br 83
(br 103
(k 5 6 0x22ca088b96cac466768e81b6769756c34123aaa163a0da574cb554b522fd)
(k 7 10 0x12b1ad131029b10f46ca41ce562367391846c847ea1a41d2bae9c65222458bf491a1aa192f98bde769308b1175b46ca5a361b516919786d2944367e4c5ee4b0c14653125c3c4346d448651b582919da1c3686d43436bdd0a1628b2147b9b61e22c8d06d8ea1a852c89dbf48b1642e91b0d11a9691321cb1aa91d555ee869b52224e970e64b9632312e22e7e166462273f2ab3b36bdd5aab))
(br 160
(k 7 12 0x970bf1dc972bebe2bc5f95e3cac57a25cf79da4c978973de76871262b52ecf15f0ad4b9ef3b4989c9232f09b8e93d2629b7bced0e234ad1b41dc8fa3c749d91d1b626f75592d20e7d1b43da0e15b4dc8d3b7bc759e8b0912b52b9784b936bd919271274895b4b090d2d274dc8d2b6785ea5a9ea444b9464c53d559312631d4dc8c4d9461318391e9b6785e8da911171d55c4dee6f)
(k 7 11 0x8ea5c55c3c43955a3c4c25d2655cac4b88789c340ad8ea5d2628e7715a97558a51554363a976788690f90cec9ca8e11a9b2946daacbc869732fc9baac750f0308d9192333cea0db2f28689c8d5a13155cee1e15b4b99f3b24652c4c918bf9dcc63af70f715abf918914750e3dc791452c92f51eeebf21d26194794b59f07))))))
(br 126
(br 121
(br 139
(k 6 9 0x5244b94e57cac14f4b46d845a52e5390e48d5f3d057a8c7d916a71f69740857ac4c14ac643590e1ed5e06d4094a6b2c435a1d4f4f050a954e4ad194b84ba95631d)
(br 83
(k 7 11 0x6087d214a321e626510298a344396223b4940a841f46d19e85aa84a69e9d94b98a1cca468631dc8121d431b08b1b66214a609ae7a1b5630f14a294c110e71a48a521c4592eb136822e674748c59e462865f4f25f1d08b1f697588a109efb43ced0319)
(k 7 9 0x872c497a4651e5698c54588ab9ec3c1629b22a8da8cee1ec9357879126af28c8a9038ca1e8b43d3c4644dcdd1e51d5e46d0f21e60c650e4753106d28a959489da548160c652f3309a89b98a1e3628c98a5c28e9e11650a1f4798a1e2a126215364bd468726297840a548712a5e902174dab19da5e32fb)))
(br 142
(br 139
(k 6 9 0x45a9c59a8c4adee97103511513c8a525e32b126a21c5890a8b08cced2b31a5d4a0fb492271940a84a899e91)
(br 83
(k 6 11 0x83873294ada569797898a326391a76930f70da41d1952a2c9b46e5e29298a9425acc9b04b598db199da1c36a267b8615296210b35508ac9626d48aac2265fa166222d6246c8b4ed22cf)
(k 7 15 0x5192e7b0ee9da4c978a524cf79da1c4bb3c25cf6287291ef3b49881cbc81a267bced0e1eea507d19c5952ac59e2ac519260969da1ccf24cab4287b887899454b311569110e5581c9952621d133dd4aa110a1e4da3eaaab1aea2c25cf606f5ed1d3711991a5e973dd265449dcc519438a52c422d6248a6d9f33)))
(br 72
(k 7 11 0x10f1318793183a4c8790f53aaccf23e19c8729e3614eab15653a1c539f73115667ce6272f26220e94d744d95673253034e51626286ca441cdebd1074db3caf25e66163314e53b0aec1d0d49ca4aea1a10f2e9ee58cc4daab045cc60e89b3d4f2302069f4b25e5a19f4f9a85192e8151c4b83c8d6ab67cd6922472b0de3d90f4f948a14ecb0c4c2354e55b3e7317)
(br 135
(k 6 10 0x1f7312ac3ec8b498935388b29cfb43cec578de162cb0bf2c663073dd26558a7a76931ee58a762245389aad4f2314e12ab32bcf63ed0e10e5794e55cf455bde7717)
(k 7 12 0x86cec2ce264ce328a91945526102a7116b167cbc4666610ab119e466768153c8c4cccf1f69d9fcaf0f79da5c4591312ef79da9c57a9e89a8d0212a4593b4bc656244c59cec65a1ca7a7629eb3899ed43170948bd98c54a494e7dc665e5583793124cce8b142204de4c5134ecc64a4b2a791846abc9da5c508a146a9c539bc28546162bf182a7459662f2b)))))
(br 134
(br 142
(br 139
(k 6 10 0x15659a1498a8c9113d999ee58a5c59a624593d4b8bf5f49741d226f29213d44d4650acc7ba5e7227ab341c998cb7ba5ea2810b12856667850c6e6246ea335)
(br 90
(k 6 9 0x538b35184b4d542237314d821acc98cd676872764852791850a6290cbe0e9324612737acc4592723908479b48598aac4d50e478a14588f558568f32111b3aa8526cf)
(br 83
(k 6 8 0x11b26c5991911925ace76872364a53b4ba4c428439c6a29088b5889325c7d1628550b3c1c48cac50a25c589b52246542ab)
(k 7 10 0x2b6a325c519214b9ec4b9469da1ccf19e9d8cf3ca4c40e5e2ac40a1cf712e939d883d450f0f25092f219185894225cf755c0d9e3dccf1bc838bf9d856a5ccf41e06930bf2c6061e64323aea2c7b9273dc97498b323294a4248526979792717aaea5e4623c8b0f645a5c1e47537a6c8c95a4d87d50a4d9f33))))
(br 139
(br 135
(k 5 8 0x9989157afc2c54e6f1317da764e535a1898cd636262bfb5a1c3f94e4d5239e9eeab)
(k 7 12 0x26ab5b052341c9aa864d6d683d44b5907318de3dd573116221d4653850a14b1598a13a83faacbf29c5a54f94a5d223041566344ca291146659135994e3a899cc4c148dacde46d2714f4bd66679347d83a912b39d98c7b8b30fea329e362fd199d851914538eb4d1828727a3aace4f6b1165399e1d567134094f4ed2f44c28c43a9cab60a466b390de838cf1ec7baad3b0ab48c9ea22a29746562ad))
(br 145
(k 7 12 0x12f93ccc2c556a7107458ab4b54e2a22f6626f99d8c4594e99a520e34f0e327127b5a0f63a884bccc53e2a11c671bc9799a2c9393b58e3246d27aaa9d6253ca1a9f5d29e9dd344592eb111617e8d538935ad644d897378f667956898a72d5334a4b5b3cab93d545a89333cab5384da4cab3483fa4c8b29c8c8f29758d8e42ad07b19693126ab938af22c6f08b94a4e0e4a46f0a649c852e88558aad4f0f)
(br 151
(br 86
(k 5 7 0x25244a0e9305d12e6f559070cb37a5c538595ab3d272112e5392626c3ca5d9eb1)
(k 7 12 0xb53ec3ed464d9667f2364d91626d6a204a17dd6c2249b7dbdc49d3b4b8812c4a15993b26d8333142588b12587d042a850efb29cba142b32768b1f697226464bf9da9d02cf08b1acfb4b8b529c8ca859e4c5124c5369302fa1e9e4480fe93a06b699a1d6626c509744cd425991e459368109b50a4d9e750c15f8933065214f27988538a72aca289049d6e6614f94a1df6970359754e55b067291))
(k 6 11 0x22656a1ea713521f6b539391333ee73350fb29c4b1f65397672142bf29e1f6b4382fe721c55a972d73149cec93a2624cbf9d83ca6d3b276a709758bed5acf)))))
(br 121
(br 125
(k 6 10 0x50a4e97127b08a7a0894a96622627daca1c50449a84c1a48b2525594095a53c93a9f414c57aa30a31b50e2048522d4e534ad2f52eb1)
(k 7 11 0x23ca79dc9ea3a475163ea1c2432b50e3a1f6829712e14a475028b5385acaccb49846cc48f4d85288b40a5c1be661d59e9b07d50a821967d90a4cf213324d2e11a3e93d4e8b14249b2c9893d8c84d0b247cf6829b438971969326c3695a2828ca9ea73ea2d630715e11f41558a73589314a49d568f11e49abc2355645a9e4206dac93d56516a726256446d067aab438a70fa53a4c53a2d630f))
(br 125
(k 5 9 0x58ab45f962bd226958b156b3c0de53d03394acad518972567d2f4ad58851d467514f0f2b57f17)
(br 129
(k 7 10 0x9721c8e9664792b4bb3c2c5218ea5e4bd1da0a4cae89599c469d65e21e25e575d4f6462ac58a4d5a0cf48e92b108725d5667abb21246a3a8683842aaccf9ed063a8b0ee2da75126ad97890aac90b3c2949367c1c90a1e3ab5)
(k 7 12 0x4596a3e9d41f562ad2824ae4298c749595a505312848f14298a42931272b0ea53a6c8b8eb3c52d3133c934d99616a33c9345997318e858a4d5a081235161cd42a72d42d4bd98a4e572f0cba2a6225c8b2fcb10a545c855a2425f9628b32c50c6e3a25ea12fc45ac458cc65717))))))))
(br 87
(br 139
(br 101
(br 152
(k 6 9 0xb114a1ec87a3c1d111424a92b4cc8614a7d25a952c81dd3d3ec849579be488a6a48d62122b164c340fa992462467764a748d9087d2748d5043ec8d462649d2357f01)
(br 142
(k 5 6 0x18afd1225090758c34998d69084cc554610e40a857f01)
(br 162
(k 7 9 0x28e25c4858a8d2561ee8ea18ac1c8c8489033d62bf44854a4892116635cf52a1f4a3c954225438a3488a424a921469f58af922a314a17c887598971a49114b8aa366a50c1c51a1e55a4ed2e221fa3c8692349d9f642976485093db4a7441d3ab50b33e67a839f50301)
(k 7 13 0x18a5095a3ed34792fd2107d59cf42366a64850a1c95598951ec96a5e470d0c51c47d0e248a567a4e562fd2421c4c50c9294a67d9e97e5593313d43d1d2af927a2ce2b56735097568694694b484fb150d648cfa2b49d28e219f5673d8093d12a489ac464f2405393250e52c48cf4b13dcce1b27))))
(br 85
(k 6 10 0x1014341a603310fd8fa5c404d6f912243a847888a9f2a12950e2952e11f3bcc4a54a8a1294970ca8d0d623f313ba54c214a7913a52a1c1a6969088990f3138a340e34591846c06627c88752a54a6c5)
(br 61
(br 98
(k 7 10 0x44c80c8c49e8651d3989bc48e89ca026b22a54cce8a14315184f13fc6c7c93d24701908fd3c4f989899a5d7f3b25a92a2a5162229a89ce61a4449ea94274a192a7b4711a50ce492a7a29881a2bcdf214248afc7910d3cc9c4693a444813ed16034b)
(k 7 11 0x27498a0299222a590151878c1e26ad12e5884366697568711e27e9f480894a267f86ab5223e50f4747d2b4598d7014c8409f27ece40ff0d4667698c3c3f6d69ac749ac041748d1f5f2136027ed1d42bf))
(br 141
(k 7 12 0x4c4a2a6301434b321a80a56a12b4202ad908a520e52a9cb39e8a158b244f53127b1d3f90145539a289ca03454c52ac51453c96221b352c666284c514aad3f8a52cc3e673334aa7c628bf316022fc80a54da14240c7498b260e272c517f0117f1114562942c97c8c92544760ea1106358f929a1e8eb154a4f44aa9c64a0e2857e1fa80a567a6b59a1c568f9193013e90125662325422470112b51be58af3)
(br 149
(k 7 10 0x5143e58b3d15a50846c54f92958aa3142b11fa3e5310777cb1496951014695a40451be5420fb132c489ab483962a1648a30fa234815088d98a9d7e1faa51fa97078d14ee4c5454b9472304aa049e9468d7c8814bce58a6329640546508831f58a48c80cc4f913d7ea027cb152a9f)
(k 7 12 0x3c58a633e50d1457cce492a8a629e21454f54a5153ac5285f286b248897a4096b4384edac6299228d6a63a2c043c94321aad1fa7c8f2c5056a5ca5264f2b39e847d5a2b542628a1264ad59c0462be6421fa2cc837ccf49e94c404fd4b9f221d66bd4a90d5ac635f89f203310ce0ce954facc5ae7a5fbe4b73b))))))
(br 121
(br 128
(br 74
(k 5 8 0x11b41c558f914f311fb41496364960ec52321de361f2991f64ebd)
(br 81
(k 6 8 0xa78d8ab95a84ad24e1855abd2362362a8e89348cfa53b144088128e7d93a3a4ad277c89b29e46b5)
(k 7 12 0x4cab424e574cb2c32cfa538a2a9d1a1f53248c29c973ecec3ed155ac9232234811f64e41e8a41e3ab511e4c9275087d1359387d48e42ad649210c93ed142b4c22461b6b3154c8c948cfb2765883c9515628f94542849b918ad284409568f26c938a9f32712651e8a8ec1d6a79055c75195098a08f1f53250c55961ec93a66cb838c92843e46dacb163687)))
(br 126
(k 5 7 0x65cc51b14262c5448e824a993190b15092a99051c56568d9196492b0a15052a8ac6d8aa7)
(k 7 11 0x18aab28214252c9493ad49ea66420fa9958b2c65942628ad2844989b2b68a8ead44c68ecb9089b32c465367d1318ea85620a5284f6c507f14a5950b2d0f070fa1f5252d54229c298a192a562067b276288717a53c7765a5449d31628cb4acf61e4b4137235e99643cc452c8798865a565a21e4f251273e92a508284fac9050984a92668ecb98c860ef9)))
(br 145
(br 85
(k 6 9 0x20286a4480b2cc52848683baf4c780a548084d8ee35c05964052a18ef923b0103bcc58efd50a641e6021e61a1fc869dd96b5)
(br 79
(k 7 11 0x5692a5312ab31318687980b2c629666590d32d2a21a9529c9449862966a32c4f619cb12f5364741fb473b92f5f1317ea0249e1b4d0f2435623f50d4aced967d1f27e8b326ccb28c9580a6427719408fa2c5424752728d0d5691549c93ac536b5)
(br 61
(br 76
(k 6 9 0x4959256c1c5f887cc4fa50be4588c75f942fd166195962844f64ecb13d93accf2284b326c83a4ecb1471e55b59b1e4218e9b18e93acd4649c56d6650c743691a328657ecc57f01)
(br 62
(k 7 11 0x14721b272aa1a44894eb253eba506b71d113555477cd14588778990d21b1d25c988979ed3eb626c9734888a2b4731c9ebf68b5f147839194c5fa2b4a12c61a4842b58ea380d348c87ea6cce26c57938bf4b858c358f3b078c1d014d9260a380a1b5b1f3453c5222fd2ebd)
(k 6 9 0x3e411a559385fca52298a3b0d0bf468bf48893244975691950c045f883b1483a84ad0ee38afd221525095acb4b88398e9d0b12fd8e1c4c583880ab480b168e912662ba5ca725)))
(k 7 11 0x14e6712a5697e16d4f4307d2d4a3568c7263074a8992d44aa8b075f8589155f9c44a98a8112a589464860e7d53cac9e92183883c3c6298f014a84ac1d5a41cc75f81b4b7430e23ed6d4f1b0e23e8811627d6490d07d93c043ec1d2a1014ca9c9716a4c97a2c963075f90729a94a9d8a6b0990f2b533849d6a53c3449cdb0112a264bd80be6363f456ca41923fa697a7d17ab507d98a660e9b))))
(br 85
(k 7 11 0x11b8e91d446a6194244952424aa5e3e539dc344e91b4f63b010539d915958c52849526e361d49121a4eb2626f90957e887b2df231c64893c85971d80a6498a3a4551b2423cc9e0224f017c91d2628ec0480be596b5)
(br 79
(k 7 14 0x32d627d8ebf426ccb4c66613733266cb0da4f5671b8ec349897a1f64a24eb35ac44455fa49d334ae0243d2b21c95af44569695c948a966b5888a5b15111970f22b2b7cd1c7e8599e424eb33cc860213514256996a683cab566c930ccd252d61a196599e4872c42ce4f2508759ad6224953d0869f596435424d9e4298538787f8da1c8085326d2786843ce49e8a72787a55f33b)
(br 73
(k 7 9 0x17f0f07d8ec1c5fccc83a6c8a892c56024c5110735fc760e4845ec443e98b157ccac46495315fa1315ac849898abf0975fc460217f3319226d62889f443eb62fe324ba9c46d2736ad61a0fb2110190a6c43e7a53b144ad4e43d1b5ea543898a3ea1a0fc7b8785ac3429cb3018dafdf33b)
(k 7 11 0x9e93d8da268cbf44bab22852518a59a9cb59a8972cd251f4b523259a9d930d059cf49aafe4f01065967279296a464a52cd4f110bf80a4a16a6494e1a1427b0c59094c3898a3e895548a793cf43dafe1e23c532fc508534f58a2857e7b8995921ea50533f94ec9135444fe53afe36f9)))))))
(br 82
(br 142
(br 98
(k 7 10 0x44d422646112e63cf643032424c65e8b83f93d4590f3179c1c24c871565056b9dbdd4e3dca992c447ba2628e9245c309028710ec711b97a267ba9e9e23c3e891284e640a9c55c4ca0a62f7958814c4c71660efd)
(br 86
(k 7 10 0x3cc84908c733d135087d22c45c0d634909f18e6598ebe27c9731c126c953a4af79d8c708b3254e32e4af7558589f53b29c18f3b2ae060fb3b7bc959f1122628e47d3e673dc3e92f8fa5e061ec97a4247ca17baad8ef1)
(br 80
(k 6 8 0x12b3eac479a2e2c445ad59f070cb2ccb52365896acf83cc4067a7ace0613292c0d8ef129211665227494658e464538fa988618ccbd6646562fd)
(k 7 11 0x31cc910eb51925a962a7043ad62258b2c819e2293134bdfab30fe31d0a4f507465162069f20e7b9facf4d88706390f5d7e883a1e2b31658871971733c32c93a069b36a628cc456a40cf10b14bc9b7e822d9f1583cc421ccf81843cbc89a5e53d0f3b45c8196230b3dfa48d1740d1378c65667d))))
(br 137
(br 103
(k 6 8 0x50bed2b2421294dc1cfb59ab420e5a2cd1226cb33e8a726c488fb448fb4851ec71258188b9fc4491ec77dacd5b1112a137192558225522fd)
(br 85
(k 7 11 0x2d4315f2a731c31c29a9c62d05fa16b312547ea8490a623067a256fd4f682c57cc3c7e896a54a163a444b53d4488b6292d78878c9421d4ec513a4a8a762cf5f2039a9e22a0a328928488a82c57eb243de2278878a9d921fc7bbc424437a264a538c545c458ead)
(br 139
(k 7 11 0x2b456878d1490a4f3d4b4b7bf592b31167d8a11fa3ec8b78b15221f28c9197e9f47ea84495f2b51f2445417e88b78b16563c55a2424f5ef4b49c93927a287dc9e7af904b6929aa84e65244391245c6696fd04eb14d67d8a5b14ad45bc592a7)
(k 7 12 0x5981e2c51e2b356a2d8e0c5878f1489ac9b53c8c638fd62822de2a727a96893cf5f240dfab315227b277c9fa78a6d9229cf7081ad4c5888c17c8c57ed1c3dcfd6298e910c527ab315b59b1df30f12d1337ccf42267a8cbf56627a7e9947c8897e99d3622c7ed2c7c9fa7353b267687))))
(br 157
(br 126
(br 98
(k 6 8 0xa08f24382ace7317bc3c3cd8e4c430d3c30cf50e52443cc43094139cf54f1b1419e8f70f130a56c31714e4f992504fb13e538c94bc5dee22f6128252e2e25d4b7dcf50f11)
(k 7 10 0x45c47d920f31110f0f22e1fc8388b25660a09861eb32c48789f29e2ec14acf44ac95ac4b33e829d8263bce360e69510eb312ac10fa50ac61f310a1648fb1f423c7d43a9ca16081e4fb7110f0f0590c26d43b25662cc9588bdcd3e12efb1f636a66a779b052a21c6706d64acc07e6da590aa7102a10fb3f8f3a5a06788999f6f34ba556319))
(br 136
(br 86
(k 7 10 0x19e4583db1c63b3e4b0325a326ba25cc710f64a7ccf3c8f112f0358bec5152f638cb3267a0e6c924cab5393526b1f14b25d8b3d8b85919252eaa8f8978bcd4628979cd9267cf42253e6598e67cb5f62ac146d29f32c30889399163db1c4184491e7363b3e4af7)
(k 7 11 0x8310f2d07cdb49592b27c4f90ec94dd764a21c3dbdcb12d43dd8258a9c43962cb21e81ace7a7d0b57b8fb16a31d52f79687dcb6321925ad7478a7451cfb43cb4f79287d864bdd4ec710f43833996830cb31b25eeb50837da368189f1f6aea1e1eb39ea249aa4a516da2a51b43d039e8890ca45d2544db4225f72d21e43df73d4392d0ab96a2420cc94b8a94393e3255625a610872c8ca7353cf5eec5))
(k 7 11 0x92ab44fb144f9921fd5a2565ab312a5349f5898f190ad31642484484b13392e7b98ead92859906b131e33030b508793947909ef5d18a9d92859a544a8c950844a1c3fa5567259683ec7da7c3e9f6a74ab0418592b32564f92118592c59e8aecc47bb144ac9518e7ba26632d0b324ec14a8c71419688798acd120ab3c9213fd744c52130902730873c88139c9ca962cf61ef9)))
(br 147
(br 124
(k 7 10 0xb312f649474f864ace2e79c942ac871e7255a98e11792892a1e5a9eb25668910745e5a929079e83ce0e8bcf58295095c5c79c548b9e7253e9170f341d1743d2483835a1c7b8bc965aa122a22228e2f4522e53c543ce8a27cf38a9f6da1f6873cc6493f171570f41eba24317445351174f8ab649e7254e8f3043b05e7151f655c3c7d92b3ccd63d8c955c5e7ac5)
(k 7 13 0x15a51cf74f89f29d93170c5282aaab6428ca4b0309b978c9232ad91c1c9781f4a13154f4b4ac6096a9b12e43b2de627c87089284c54f95b1708ca856a628a113ec5608a126221d4d8c9f4ad58bcdf63ec4f94f1748c4f44f54e56ac5f6315561629f2428f65bce1f150cf838fa8c833c64aad3a8913665a2e679f64a2ac55d046588955c94225ef1762883b3c7ba1ea745c3dd5626d2b67c955b11))
(br 126
(k 7 12 0xc2952844a9420e69553bcc4d99623687d041fc79a2e963cd2f194a83e90e79b1d42b104dc8c8c94ef33e91928ecf0fb4ae3227e372f0839be5687c8c21c539ce3687bcd2a21d2311926d3f2f0d64a90f0e630c6d0ef350b041f4a1b882558f2387acca393d879f2257418889f0398faa74fcae5e27c4a9ef0f918c721c3990ea727b0f036cbd4e4bd0f43c55e6c5)
(br 124
(k 7 11 0x2572146d2f193233cc8d9ee3154b4b51b4387bb252b55c444392b3990a3153a3cd23ae8ab1232adee890a959a565a3141eccb91acc53a56798c729e46ab9ec3c0871be9e952265a2267a27c25489968859eb256618432dee43a24a15a9211e3451963dd92879e75d0655490f30cf58b17)
(k 7 11 0x45c59891a2e9162853c8d1764c1c8b867cbd17958588b39ec5df621d17878439967d24243b1c26cfa11b2121d42c10229ae0e2ad0743b15e7150c595992359624391721e5a48e1e22e6789ec54a3cb50f43a2445c879e8599629f4ae2a22eb116687879f5f620ecb0c167a6c2ad8e1570f3256a8924624b4b439568bb15ef11)))))))
(br 137
(br 67
(br 85
(br 100
(k 6 8 0x4e8da893144a98a44bc42246d538a12ce2efd27e2d51735ab645dee244b30da4a47750b044e65e56d5f12236d2e228953c344a98a284c59a96f29e4a7e8a716b5b22ef78688509a9512a62a767af9)
(k 7 10 0x97a2e5d21a62a2e6f08ba258b11125316228a9197ed1c53e1a304b516aac92c6f7cc3c9290d5a90d53827b0d444e2b55988b508a9274a7a858b1d21a789f225f0d1f2a16388b08927a93dae1a1648988a9d8291))
(br 157
(br 89
(k 7 12 0x1fa87cc443e7ac10fd7da84679524754733d424653d458951e2a90fd2b70d9ca1ea17d9748ca7a4d886be5f6810c729c3f62e4358f331fa7cdbe72878f15a555143352076b8e85ea7b2947487878c94fa43d7af9a392c2255221b1d0fb3928e51e3ab54dc441c67a1173d27a4c61afb4a9331fa86984fb5082267afd4c9111f278cf52d4742648bada66fd08b1f67d63c353621f434bcfb22d4ec9)
(br 83
(k 7 10 0x10d1196498b111368c98a5f9933121a4e50d43d6a435928910d5891d5ab3caa9922234b11148d550f0c22967d9e8afa968988b261a233472229143c86a7a8c886a247d88b25fac10a96296a555396090d4f4bf4886296a4353d60cd61e49490a367324ab69fa5561b392a592f9)
(k 7 10 0x7daa47d888becaac357a4449ccc42767243552cf2724e61ac1588f928e55498c75ef115a843582b121a7cad5929b020e227d4e93644433d2b0d589310259fe622de99cd58267c344e50fac83fc3e6a24a7da3be542bf)))
(br 103
(k 7 11 0x4cacc3e566950bf1125fcbe1a2fdf2a108cbf45ac350221b392592f1155089b142fb92d1df2274a30a9928fb436729b889d4508952861a0b57dcd41427ba58b57dd1df229ca583ea76729b88a0c24aa788893a36a71f650afdf291142284f629c86a8636494889627d15258c3486a85371d)
(br 139
(k 6 9 0x297393f6d6c11f252d82c523a41d8a3ecf941d9210d9c84f64a2d82a707f45851cfea13d8a11f2917dafc999193c67243446672fd192f14584953d7c9ec3dce4c9a58f107da3ce44f64e7eb25f6b3)
(br 100
(k 6 9 0x1530721ac158886aa56a9b11283822e7293c35821e293a37837ca9c5ad163f4a921a7ece486c9d034d886dae364f453a670d13250bf5f6b3)
(k 7 13 0x262ada24f91127cb14b1136b51624c51528ef950afc45936c10d64d9167d8963ecc64445098f0d3f6d6b30fb40a224cc960aad6e1ab330515b58b30b17ea6c59878c95f2fba39d462845c34f96390710d32893c34fdb5b054e29ca1112285f2fb0e678a06b5a2d7e910b5435363f662284c58a84457a5aa6e0e31d1b2b631ed68b050b1c9688a6d671d))))))
(br 77
(br 103
(br 136
(k 6 9 0x13d54af493ab43dd7a49d62569f4838a920ead908752b483a464e2c4a91f43fa1a479453eab5ef250ad6384c672b111e4ed254b4f6ad7bbec2fc20e3286b050228c912a562a7)
(k 7 11 0xac8dead0a1a386f51d5b2914f50c7451d5afb23229d221f4264a798a46464663afd0a14be722724cd27b59bd2f4d43e94f23568c729e3b0d17a2846f21a810a9152a0af64a1f543473a8a70c75194ec12f50626aab0fa4e47353942bf0f65086d1f64ac10961534137af522f9))
(k 7 12 0x1d529252b12645690d3a932b50a33b8789fe0e12288c94ad7baf42b57a41c12256c457af7928c12f2bd20e495eebf3e8f1142609665ebe49e93998bf5327b1222b592122f7304c90753251221a5748b1c938ee2bf1148cf97b8f9649be4a1fac90a12b4ae3b8a12b4fec74c848e1a7c9dc4451ef75a89109186ab411142c761a7cad4123444b236c3522c109548898a74fd0e70d44b254eab))
(br 72
(br 85
(k 7 9 0xf91f2c933c9292386b1c1f3256491d1e28b63a848b925478596789199e8fc9491bc444512496470d63ab40da44c348693af96381961a6d21a2567af91f24f5fa24e9c97493a561a8964850bf4176521c4c99392949e9e448589945d9ec3582a7)
(k 7 13 0xf14355a15a3dd427b5f8bd24e17a4cde5eebf0fd3e4f15e87baf55a51c92bdd7e3dd8a6f5185b1ad4f230f63198220ead28c4a898bc4fd4ccb5bdd4651d1d5090d1e307569ed7e193251f6f920e1472329707628f93f412b61648196c29eb25630d6098d4f171462fca35694e146bf0b19da9dfa0a1609254f57aa327a60a9c12c7b4a84b11798a4a7b3e93949d4e50afdf2cf))
(br 103
(k 7 11 0x9d23c56a229191d48d8e8b8bf7e91d15b117b92b2f495b04378c626483259393dafdf2a326688893be450c568e1f2868997ec5c918a17cb1c22efd102f94c88bc34f95099e7226288a74992863a264a10831ed430d1274e92747c455ab30a18e9f61028bce442c761a10258ce51d7e8b52c6222848d18e379029916a60cac305f695a0df2a7)
(k 7 11 0x2d8d6995382f4a77c8f17bcad46304bd14219c57599471fa8ea42f751afcf72307f4ad820fda3b04ad3d8ad314de598b18fbab8ada59fc45ccc41946f72562b5f66f14211d3310af7518a3569ed7e314b5264609392b6224acad91ac42ccce3f6568ea04524afd14ce3e445b06ae83b24839251315a88524aa2bc58af9958c97d9bd4f17)))))
(br 142
(br 77
(br 134
(br 100
(k 6 11 0xa90de53ac4ab10e04beba8759a0e7927691589f42be9d9f4799083c92f5d58ab4498794f83ca7e765584c47a7108da4e81cbd3b599f50eb5)
(k 7 10 0x53b1c4bca75591b4cd9ead09137885244fabd2369988b29e764cd9e13353e4eae9f646b10a763891ccd7a2326d1226513b48ccf1e9f562246499f54331088bde76918ad246b115a5e99f33378851eead1665fa84b13e9ec4849ec465e444a72ac872ce7641e464cc2ad0a548872ae7f1b2661cca990c8e62b5))
(br 128
(br 90
(k 7 13 0x11f23d56f72147bc8c21cfa4ad1e8fc544c899498f346d0f0709f2ae8e8391b41d0eb30878a9533cd071561e53f2328827c873e91e4feab21059aaafc4995627cab91bdcda24e5fa7cab24e8759dfc4c8ada6526214f74f93346d0e46c38a37210e242bdd573113e49d562cd0e087289f48387d599e642c9)
(br 94
(k 6 11 0x33cab13e870f64b932378912659e0ee4b8973d99e7d0653d99e99155939be46a306f9193e26566bf09f4881ed1f4733c4e8d628e3f233781ee471f4c93b13e56cf7230a391b3cfaf7)
(k 7 9 0x29ca11ee8f9429910a4eb24519ee8f9422ac909237bb3d8e11e50c8592ad24a558cf09f99c8467a8d5a15467a8d215083386d43a7c358c790947234cacc4986b10a10a4d91acd3233c27d6624f3b0ca42c8cf63dd2367a6542bf)))
(br 126
(k 6 8 0x99132b30cf9d91536ac424c91b3d7e5e8971e253e067d58c6411621cc74ccbd661f56227c4ca4c4cc8d7ea1)
(br 136
(k 7 10 0x1b6775d5896af70b117e9ead607190970fa7b33c5896a54cc45a8735747b5e8b12d4aeaf4fb237b83591e48d2f4ed6671059d75621b56a244b55e9f607251212f6466783d92f4f9567917a49566b18189ead43d87d6793b8185e9f4a289f9eeba5991c95eead)
(k 6 7 0x284598c791cf49da471926a499662cd2f64897b1cf791c9431e4222c97588f31ed4212721166b10b5498bf1f4f6a11625a8cf3cc3e96a9350cc60f15)))))
(br 67
(br 98
(k 7 13 0x8baaca72cc8b9e68d9598a92745cf73d9dc08197acdfa2d264aa41ec975494653a4443d1b5592e45cf73da861a29c9389d48636ab80d3c0aaa9152559175994e8586cf44b8f6ad83da842ce4f019d8a129c4cace36bf0f629cb34582850264a9e3629de707)
(br 80
(br 95
(k 6 10 0x10f41d3340c3c62e49e667b25f5b2028ba0e81b2c4365e4c4b34d459a062f1b08d92c59c9e021ec93a6697096b386cec40e76174930a786cd636cf)
(k 7 15 0x2cc81c549892f59bf42147d588649f5660d625acd6b0d115639150f64b99f0d58898a0315116cf5a887a76998c98d85a99f2745ca8c6d33b9c34fd2929294722b2f2b2cfa7c0d66650819ed561571563846e03155a8127015a9631b679dc49c40bf43dc3c5999e22cf703589333f65f1919617481116f346ccb19e935a867a068b292aab2c67c6d6707))
(br 95
(k 6 8 0x1111625ac6483858c445ae77198181b662b17e9f44c84ec6d4e0e3071ac8d89938cc56a26567010914f88127d6a4c4b32228db3c1b4858da9c36a0e9325d630d)
(br 89
(k 7 10 0x1070654f60683c9412e3eac5fa08b9dac607190e288902102a728c46d3e46d467d27a5393e715a897c1d191116483d5acf55245c9729c99a068b15646d175194e650794f917465467d58c341c67a4085593f3d11b4f91b519f56a2074741d3301)
(k 7 9 0x1072370d14f86a028c91b83b242370733e1a4548d917074089dc048c91b67a0f0d388466773f45446e1acf0f345c1cfab50712223f66246d25839f43d877464da83c356221a2ae0240e326d2031515d3ec1d6acb)))))
(br 95
(k 7 11 0x28cea24f014c86b5ec8c86a6240d0d4b90349c29ce747838a112780a6417e568daf6463dc7bcc48695a539b450d2f25996979da4c48d8a1e2869fa7d5884050d9fcec5ea0286c8c83c5d5a2768ba2d427b18a50ab62668dc044a56b2892950c3495a3697bf6620e32517ac511b18a50c9eb681c0487a3629e4e81c3450a022f58afd91a7c5089dc942767d5e8b2ad889fa29cad14e45a8602cf)
(br 88
(k 6 8 0x13f41c27dfb311173ba0f0d19e48d3b2ac9d9073eb261aa7276165562ac975e8165572529d9e18e47d2f03788ab41c93c8c55a5e1aad)
(br 123
(k 6 9 0xa10a155b1cbd22e20f234ecf61ed521bd4e123b5ab62f4a79dcf44bcad3ec508b2f6460bd4b878a2d8f233d92b4ec9db2d2625d1732c1ec7391b1d560f73b2ac63c059ead)
(k 7 10 0x3d9162f52e23e2ca1ac755ab4629563154e6b1560c986b1d4e4350714f86aad4209754893c1d4e6b6282861aab21a55b2c2f52e435567956cbc12e53b15fa11f5599667ab4c512e12f4f4ae4649cf156af602196558f7270f71b18a6397a31ca78d8a793c8e1aa3))))))
(br 77
(br 152
(br 136
(br 62
(k 6 10 0x27c5889327def3b0a9ad4b14f858a7c16b0d3e636c99784355d5abdc3054e4356b1b9da1c21d821237e9ef5d43562cf0ee27e6e2153943821cce4fad49786d4fc964e4044fad44fc944fbee2abd)
(br 68
(k 6 10 0x9f17f3b24a0ca36b054e325f6870a727d824eb3c21c6093af792843b04c953aac558c951c64cbc9c9533b43ad44388751d01928bf202875a84fafc46e02a3a1df6bd)
(k 7 10 0x2f4588bd2c523631f739324468a72f4679560dea35ea448d126438f755a74b3010a717afb0c943ad50a3251a33c92aac64ac522651622acc92fcb15382adee9d17e58af64a2ccbf10e4faf433d064f992b17d8bd1ee9f023cda9f7baaca3886b265e0db270db1ba984b55d36bdd1b9da1d6a71)))
(br 134
(br 100
(k 5 7 0x236ab09599ca4152878dcec3ee4e3ec9d9f2a70a943ad6372f0589f4f60fab14f8a72d55723)
(k 7 11 0x2667eaf45f9625ea4c93a46ab266938f79785f99d2d0b539953210a75f962fd0cba68a72d65e29c7d156b5b5c9e464cca9ad72724ef916a3ec739a8fb2d52629c48c9cf737cbee29f27619f1b3793b4982d47ca9e367d9bc46d6a7da4e5f3924e234a1276b58d853ad463af41f5422ad6b2118e539375ac6c5e96a2f4cfb5c9c53bf64701))
(br 128
(br 145
(k 7 11 0x276799569d1333de4ab5aab5d2427b88da8d213dd8227c6f46c3d8dea320f2159846ea66d1424aa357f4d0c14aa4263a4e274c1067a1532b3132b583cf451837ccd27839070ee8398f4d18f258daf4265662346915d7b877234539952a99608cf09583a657e41c41d7e0df1f51a657afd)
(k 6 8 0xcf16a4693b4e8935e8a119e6f17a933269b1b2362548dcf49aa368aa8c4ca660c94ed554f21608566369527224e6f8d9478aa8d7af3))
(br 138
(k 6 9 0x7ed1c38cac4ac224a11f57e1f5629f7ecbc4fcfd3e8b114658bec468a0d1d593ebf58228c3eac57af3)
(k 7 12 0xbf13e97af4978bd4ac59b26460a15f96a46d7a93122cf16a5e84cafcbd48c8c3d92625eb543b24f37cc1c5897a2c84cafcbd12ab148849cac95a662fcbd2c5f7471262c4bd4fcbc25d625ebcc5884fb0437ac52a254895ec8e320e72f17e5897b230595e8a760850cd50e12653cbd235f9620de7f1825f9cc85b8a7c14f3524e5f2b1825ebce36fd)))))
(br 134
(br 145
(k 6 10 0x691555ea444f87e1bc9f5e89f4bcea678908cf306a36b29290cbd4d999f41be522c556122b14f95a30602254b127cab64a9c558ab8087d4f8ab1333ca7d92b5)
(br 151
(k 7 11 0x5e8795884a9bc53955821c42b9b4731bd6a142f93ea7c3c8a72d556678b5498933eab47c85e9bca7608bf1f6bd49860bdc1c582a755a445a8b53ecae1f4fb162b5498b14ed292ac87538893e41f4ce2d27c99cf29f0ea7c9226f0410f45559855608c15a819d827d2182a96b817ca1e66c9)
(k 7 9 0x1110b121e22b518264a9c162609226f998589b6229f0c14f926305923054e0fac10daa713e23c8727cdab5888c11f44f926fb29c4fad44a8a72d4a5ccd0ec97ccec88a761f3333786d404ad53858cec2f4c180be4facf)))
(br 128
(br 121
(k 6 8 0x454fac12d4ad03ec5546bd17a455075a82cb0460ad44ed827daa84aa32bd22ab528ec17dcf429d3a3255a2644ea9c539f5822748d27cb2ab26d087369f56b21)
(k 7 10 0x4944ed5392c6c5e88711ac12fc43af53e56556166992844c8fabd67c542457a568fa47c1f58355538f71f45eaa63ea7cacaac2ce8a3e8db3b5a891276b51825a9f421e760f34b3dd569d156519eead05991e89ac91f5552240c43b04fabd92c441226f2d57a2c8b55085e95b1519e4cd7a5a8711e43c955333d598794845a97a27ccf59cf4fb23))
(br 136
(k 7 11 0x8f966b50fa5386d2cd075ad5417a7d2b6831906d2743e5927d438305ef47023c7d7ba7e972f5e84fa56489b4448755a8f748af448891325129d0478b2f79fa2a59ab5561b49f0e22c42b8dabd3ea441f5eead0fb2b678f707b7bd543e4f75aa3cb313f1f07b33cc17b8bd2d4b37c9f67725)
(k 7 11 0x1265ecbc4965e0fb494f49ec6647030ad07d92b265e2b4c991c1c33c50cacc91215abce4af9050a4e5e285f61525a87d50c945f9561f43ea859f2b07916a7d9285a9f5429f7c85a963250b52c57b1924258ab45696b8c9f43ea843e97a608b550be42054625d62564a1087a3ac56a1631929b3d60bede715)))))
(br 134
(br 139
(k 7 10 0x9aa84325521ed5a2b562970c13148a304c6314de3150ea32464bc99a557a255624cc7dbdcc52858216c2dbdd7e9f029b24cb7baac628c9368ab919f20daab608324c1b5bec64aae524f4b127a545494f6365586d7db04c6a7)
(br 145
(k 5 8 0x1495193ebd1292f46f4b87b0d66f518bd28451b14bf32d3f33071358959d86b192952c556a7)
(k 7 11 0xbf3046594f1110e379f21f26d10f3e4da44b254eab0bd2b4b17d94e14eab17e299f653a1e7e0c97da7cab08892d0e21d56a7608a92aca714ebf7ccec569965f8aaced4e314bd2fcc97d8b10c97db047daf4bf4f8549626b1f33b162cb0a1359973327e6497a5897efb17e41d8a102286d66b60a9d0e1966514c892b465982f708a388554db6b0ba896094914f329126d64a9d572f)))
(br 128
(k 7 11 0x45cf348c264a74eaac91a221429d8b95609dc450f5d06b438f755a743193a4f95645d3b1750f3d53b048b9171433546891a2ea79e9474444450e49ced2313e48cf3174eafc7b94622e97658f333c50a3eab6391733d7ead11748d4645c2d88e479e29f28245de2ab4a91723cab156f707d67a46a35681ae4667a8c56e6248d8a7da7c51cfc928a391d557ebd)
(k 7 12 0x13abf98a7e67c947da4b030cb97a470724a9e892a9c92a85823c4a32ad2d0f3254f57a4b44a4deb5cc41bed6a3c94b59333d5f85ea54bf14e5fcf61e2843593d4958233d7ea783be44b49d5387cafd073e8a745c678cf53d555a2a4ad06fa2a5ebd10e9da9c98c5d8a087609b41ee8955a747d13a5eafc1b49d558facb13b539523dc9f28d7ac507b9da2e4fd56257070939d9433d956f767ab64b11)))))))))))
(br 101
(br 122
(br 139
(br 135
(br 89
(k 7 10 0x22d3b156430f7331630b0b14284ad059a13b4cd0a5059a7933a7c5493a214a9276422768b5899ab7030a052a648a0984cd11e4e8814a99cf2af10a3e9417e86b9086f3244cd3e4b4de814a84ea5ab725a2e68281669190df5124a9ea6b012469ac844cd3e5593337d04f297)
(br 121
(k 7 9 0x989cc5c9564c4a558a3c1628ba78ab2667993a7c968f24847d56890d45729709d2968ead925464409f33d28eadc84f21f24bd047cab72112e20d4b314a890c8c8ca944199331588ad91b210fa4951f4113218c8f46cc59aaf)
(br 145
(k 7 11 0x1524eadc588ad66921504a08f453254ce9f122ab0a99096229f212c56e2544c92a6116e4fa157e8b14a568ab3c890d3c90d6c909a4954593517e6694b310f7214e84acc4a7c844aa66b7ab74196a5c17f350992448135cf60225431afcb111acd9888d1e4a395611a3ccf52dad9ec9684b19c839e9964219a2ac95a5c9682af)
(br 153
(k 6 9 0x15a7b037a95628f29a10152ae42966aad3d8b910d39ab4de97098a55199d89d0a75193a7c545314a8b13353e3e458cc486a62530812ad6ca5c64f6af)
(k 7 13 0x4d4b70a9a8a022bd634d0b14793d4052162a9415256cee429ebe42b4b742d2e0f6b12942149752addee2a44aa5c80a42a512e2c55331578f70b12fa2c4c91a3366249c3c9854aaf318970f752ab4bf0c93183d56cf620220c8d98bdc794849552abc4e88a568909ac2394113528da5064851af752adc25cf25789712aaf4caace743)))))
(br 123
(k 7 10 0x6f8e95b3321695a8c5299e14a67a44488a539cc6a626a52a4546106c50a580d4e82ab1014c95a98848aac41a74ad282a36785195b35204b74bafc245561b55e1bd5226248aad122c441abc80a7a245014c463202989cea6ab5294b1015695f330ad4394b5bd0d2ec9)
(br 141
(k 7 13 0xa6866adcaf9ec04122a5518830a53e52290a62732cc4c54aa39689e9314f5470191aac5187348ca5be55a8e89ea632380afc214a94f8b72cc3e53148aace62dcad09f9194ab12cc5baa5160e6439662b899244d74b1314893e52ac55ec9)
(br 147
(k 7 12 0xc92862750e67aac245564eafc33d5a48ccf5582463a80b3d7ea32828ca1a48c67a6741133a095d59c9ed8647358084094b41464568f352b26a2465234e8b3193233ce5a972964652e50ca3bcd5612ef32cc0a6398c6a52cd0f4b2c5921013dccd7e1eca0a9625d7e27d62c913d7ebcc90a62a092152e6a1e44ea644ea448d11a649f4598fa819ec0646af)
(br 153
(k 7 11 0xb119a8d0b14f90ec911d3256248c37c1d5abf19e43a8c2b4f315b192fc2b4de79b24e64642ccde5066b1d0b38cc043e972f310156830d0566c9439354742ce330107ed056625435cbcbf4fb2676970f24a99a336021e495335e64d51d11ef326a79c8d2e4854b2628d101a5a5e3215c98a1c4bc749888d2c903015f80db014690130a1c23491294f343cf425d0ebf09f8387d52ac592af)
(k 7 13 0x11927a2c5353ce828cbf425521335e60a54d52240c2d472d0fd809016784ee47013cc283230a89e57259cd6027985497e43a2c245567964bf495843acd922cde72d4b95328cc528eb0c8c192577c881282615988762bcc48d5a0839ec8e020cd91a342ba5cab79c855f4b))))))
(br 76
(br 135
(br 121
(k 6 8 0x4b49d2cc4b68279262969414c55e95092a5a97a0892d043893548d1b3157b3413aab98ac43da0e22cbe24e471267d5681bcd649a5d6626293a0e7f2835b24e2551a55d1d5f21)
(br 133
(k 6 8 0xaf15e2acaf5f95c4d531588488b7475f87316323579dc578af66a5c5793f4894f7884baa4246c6ab2c431abe62f7)
(k 7 12 0x9714f7bc744cd7e24cb340d624cc937cd1c2c4fe116b15f8ad2cd2e07959a5c589fd3e17e58a427c9fc909213ca5c4c526f755cec0f69d2823d9e4fe2c51624cab16c58a2cee13e5b13e5fa2c569627f83848a7c4f89d1e5567f938c92347899a939e499a8e0fa35c1c789dc86ac6b61acfe7b28e4346b93aad5e22c9d156af1415995a57c841bd665790150459cf521559e45793ebf1275695b57b352f23)))
(br 134
(br 100
(k 5 9 0x25cb32063dcaf25cb3999330ab4b9672f3fe4e22c48a5c99abe47611ee5588b599234cd5f31)
(k 7 11 0x12f135569673b42c1ed5e244b3242ad0f25866690abd2f231317b95e968a320615ab12464e909e493abe46091c84f32740cf7b5aac51c57bfe4e2072f3fe4207981ac53109f2b4f3219189728c33d472708b25e462ba164859f0323af7b582c65222ca32bc4895a9791d848389f2b59e27cad91c844acc666bf))
(br 133
(k 7 10 0x40d1b077818ab578809e4af0f3034bc8c579252631d7b91d12f238188e91d98cdd558dafc9795e2fe068d82bcab98c75eec905492a91ccc59c96c212eb3192af1eeab15e25546bf98cb40da66c6e6216733969032064b95f3f0b39f9232ce374f4ce522b4af10e3f95eb110e3f92e57afc2cd0e4ba8ca7831d74fa4dd1e2acaf09aa998bde3af1)
(br 131
(k 7 12 0x1e73166abc126b39d8b3798668aa9e52d90ab4404f21e43cc84d2b324293829bce66af91a5c27e4225e7fc845764a4bcff48e427d5688dbfc3e8a5c04d723578ad12e51d5f2359bc47b8a5a068d9fc973dd5a25a975988dbfc3fa9635c8c43bcd5ec923a1c64246d1d1e325484fa15a8ea2d6209086b96d2d333dc8d5ebf)
(br 129
(k 7 12 0x4943c566166f10ad979febf678116574f8c52ac6d3fcdc5f45f2b4f24e9167709f2b4f20f6ad0be66a7d3b2716617d5a2b51617d3a9791c8451828a764240493a8f215055607f9392f230f722e8222eaacf5f855b3c3d97967ac448cfea39eead246a392721d9eb378859a1c458da4bafc55bdd931d)
(k 7 11 0x162127adc8d5ef115e93afc43c6c2ce669395e051c8d5f273dd561234bccc246afaac9d7e2bc57c9c55bdd92167331673f0b32fd3b2725624ea3c8646af13f5695e55bdde23e4558ab2ce5e7fb242cc6d558ad979fef114993c8e3701))))))
(br 146
(br 135
(br 121
(k 7 10 0x40926cd0a9274a29094b06b4acf522ab0f22a4a3a964231d2712e4b4a8971e440aa49d66acc489414a93f25c796686149e42ad0a52743fa44f22743ca7c8166855d04668fa814aabc12aaf4189319a8f3c865504c9141909e4fa46541206ae9e457b2516b1)
(k 7 13 0xb12fd4313da1a06b726259a06a1aac4f82547d78a7d621413c99c12a37839fd6624cb127d7e2fc56952754b89d2942a69a375b8790f24eb34528ea5313e7f1e24ba555e1dcb70af4a93d3ca5d57231662a4b112ec9988b32bc98ac4588c725d666f15a5988f5889557986be19aa929430902952323cac69a40453dee912c428a02589dd570b))
(br 133
(k 6 9 0xcd166578ad2ce068c8529847ca44479668196a5c2a8b13c8912c6364c5ee1443e5467ba465aab26228d22405310cf489f53a1f55a4cc6140d62bf17e1fca98d8b7294b307da8a5e062c55ec9)
(br 131
(k 7 10 0x13b26259bcca58f315b01998b72ce07230b74c4489f53a2072351c81c7562206b1242a0de55abf133a389d16ea9256b104ba4cfaad978cd12a2759ab303db34fa33566ad03399f63818678dac48d87ba5abe46f10fe578b12a491abcd64b66227ca52a4970fe4ba5566097bc55a20678d25627f15a10f4b24ef35996e972665b91b4ce4679abcfac9)
(k 7 11 0xb38c8bf2dcab4bde24fd4b12f3346e469d0b3276326492713a36c6d56a51e26487cb2497a46f13e86495727267232471b59ab41e2b72ae3a27ebf0b12de7ef12a278b265e2fc8e82ca6b1d58bc48ec659e16259c64c979867adc6b0809e2a0a5d5a588cf5b9f4195414bace4703))))
(br 69
(br 153
(br 121
(k 5 10 0x2b42b4af8385060e80ab483abd2f233247ea0258c643c8ad2e42babd2a465630f)
(br 103
(k 6 11 0x1e2b310d25e468c9074651d4357eb9027c27d549191c1c91aab0d10386c6481c757e10f0341de2b1)
(k 7 10 0x29ab12fc873e481ca4474ea10d83afe524351d4650e9320e2327520f2949878c748ec0c2c5930d0ad90c1d1943cbc43c97a5c25d07568f71e30758afd2621f074f859bc4c925c4a60ebf43cec325622c49f1ed7e163412324aabcae1bc8ca1a4369a40d0d94a7e6e2345895a2bcf6bf1bc7897ea09459d8b12fcaf94a7e0e15a579729f1665c95a6f18a9d929579ed2f23)))
(br 160
(br 135
(k 7 9 0xa1a06b715a3dcbf2c63a172bf2c53e2435b3dd6f3b1225c8f125d5e2c49514a4ad3c5f2be9a2fc9f13e4aa5c5f96290ade7723090a7d722542f8e65c85f30c855a232792555e4644895e2fa0c8cb2562f3)
(k 7 9 0x12f2d3c44b9fa78d2c94c0cb1a460c25ca5de60fa5fac44b89f5fae47f9e63ce46ad81c847b8919e697838bf15a58a8691bc5fe07d2c8b751d5af112b48d62c91fe6787591afe071d15a66852d632b48dfa2e428921334c2ad26e6b23c6789791ace0719))
(br 167
(br 135
(k 6 9 0x5363a81d1c5492a5f82a662b12885f85132563313ac8c5f92e2fc278ae974981e5732112ebf24641ac53e484b1286bf106f7243235bcec3c857cc52a47498c6562f3)
(k 7 11 0xf167c0c40d7e40d924acff0974f8f6438b167c0de31d1fe2dc4f90e5bb24bf9dc6c12f019f94b838589e280adc94c1c41e529120e17e66d356eff8d833de31d0bf25d724d55b0117259c86072327e20d0140d4a2424059ab79187eac59e3cc7ec8d03358f348c1fa83588a35fbfe6248c91c0d6719))
(k 7 11 0x13b5f9073fde32125e50d035f8ff3dd036493f1465893fa1bfc33e863dcb195c0de31d0ffa69e625c78c1e964050d9f82fd6e4bd244bc74588c9809e34d3cc588be2ddfecf81c8c2071da3921064a4dee5f8c93c5631d9d931262af0bf254b157d34788bf27e8e2fe0e484bf2c56f3b9182be7b2d12b312c44f906378a53283dab4b13cc85e70f))))
(br 62
(br 160
(k 7 11 0xbf2c47907b27e669394b78abcad856bce462bcb71628320657a7c5fa46ad0975695ef383c8433d4681903146ff19e29b2333e06b17888715e81ac45896ef764881ab47887ea447f9390a19e9181ac57f1d057adc5995b3b9081fd06b12fc932dc908ad5f8671fd627bcee3a25c25d662156e27d62671e4a6abe4612e90a4e9503ca5c9390ab41fe7e648f2b119a48d2727d624aabde70f)
(br 167
(br 135
(k 7 11 0x51c4fcec2dcaf2cca6aba3252ab198c2c0ce4bacc4e92eb70feb114a488754a962af988974ee43230815293b908932ddee27478a42ad5f83da0c5ba445f99220d5e3fa7c9da4d631d23a3243398e64acc64abe62f3)
(br 120
(k 6 10 0xff1074f89f978a37fc6c2531b40ca35883f92f0759846e53071ed5f230b32fd3a13e43c0c9fbfd5a24667c0c51bfd631d26225c872cc43abc43902a313a33d46b18e8a32cc59256530b)
(k 7 9 0xcd98a0290abc41cfd988a5abe022530740e42972462427c8b1556631b7f8569631d486060cd19b5548c6c999ef29049a44814e8f740d631d85afc5892e8193157a164e4438fe2c52248d0b57cc4123074f8b12c92b298d8b312ead29443abc49cfe49d5e81ac63ac9)))
(k 7 11 0x4f8f6af03dc855a1ec9f3cd5e9709ec05315983dc8d0b262f35791d12b3158c3c439464f8436ab2948849ca5514c5214e849ca494d4491c855a42c1275594c1c87929859ec1ecce1ed5f23206cf58afc2544a53e4759e9d5992117e498a34f90343c74858379275583ca55a091d269a18f07aaca44095d2cc7562f11015689f21c43aae975989f2544793e915891d4a4588b14fc8c4a68b0b21687bcd5ec9)))
(br 55
(br 153
(br 67
(k 6 8 0x598b356bc45f9930d20e40d9e4065e79c8478856bc6171b15a294b3648ad788b34bc74819462cd2e2c459ab58f19)
(k 7 13 0x970b34bd3c19a97859cc339ee4ba6c3dd52518479470b24d8e25e529628f26c87a7c17256bdccd85856b36469728d3428c971ee938e9199788f2cc7ca8c5692d59a5c5192e9b8586728c5696697919d420e932322cd922b4b378c2ce6247070b92b4b34bc2e9e17e670ce5fc1c42d7ef7048c3572974dca443c4aa43196389f2c643d1e975c89756bcc5985895abf7b90d42d3717ef751890ab52ecf))
(k 7 11 0x1e65191963855c75ef2b079c1d2e202979fc8c338f29b8ff9f8cd0ce41cb333cf2ad908f723c5295a21447a45633f8e8ad03fab4f213767339646b14ab391c0c163478187f15a970fe5b85c95a79334954bd344b862a5cf2ab91812d2a25d72b312a1e57248aac6692d0972f8e7213cab5e70f))
(br 87
(k 7 9 0x3e486ca42547146835d04f25050620c5fa4486a0e485072ca341d6c2973dc8c4b91e0b348ceb614a84bcc498a534519b193d91943c2c8584b907079190b649218c84791acd106b111a41e5a8ca561ef3)
(br 67
(k 5 7 0x10d8c97eb9192314c94bacc465471671d789475f992b1)
(k 7 11 0x1522355a52a5c21ea92c51e2fc5495b230f731d524355b3b4b9ec43d621cc94ac4a35f8b912986ab456972b34b8a52169da3a8caa45fa5243cbf9dac58e9316221e64aa464ac51e2424048cc854ab912a90ab52ef30ad5f96611d478f741ac4ad2fd462e485a1aad4bb3c1e6cd43e4e518246a356a3458b24429222149194afcce0f32f0eb230f243e5b3b214528795cbcd2e9f)))))))))
(br 127
(br 125
(br 99
(k 6 9 0x254cd0a566c6422a87334c71b06f22a3d9fc5295d9b2322ab104cc564611539a848da4ead43afc2333f85a4649d234043c61647d4aad318454f956c7c2872d56c2d0ea3)
(br 81
(br 67
(k 7 10 0x46e02b52e42b6322d45c95b3f8893d4d4b923e9aab602892361268fc9e02a51060f3358083cc342c93e7d588b1d24a38a227d127f28f195c8831e4a118a1e5e2591110aa3cc05199aa941663e859455b1521a8085565b1f22a969fd3f46d5af9)
(k 7 11 0x2e4c69f23214b194465a55c5a98a5355b378a89109378ab4a6a63018d8ad0ada6c6491c341e53e56c542753301939dc2e4ad4985ca7ca22476123e9f0bf25aad7c8b98a9bcea4dc78a3215af98d878a7280d345698b718ad5ca49e3273199c456ae8d85fc04ad31896c551b10135c9d3f17))
(k 7 10 0x1271146448cf36696243c5415a5a962938c858c8c534da2c48693868588b931a7c2b59a58a4c21ccd5696a1433f27a7958bce2a4550d10d13a6d80919455e28f11943515509194e89d49afce7270cf3983e5018bc8d1622c75203170bf338b92c4fe5320c8c88b24e7f5698d3e4550122a809fc78955568ad809154064e770f1568ad9e8ad6699c2e4b19c8a58084b5394d5f35556a1d271b)))
(br 90
(br 129
(k 7 10 0x33c6783e91e899ec742866e21cb78f8774dca0a6e875c883116f328290ab67b1523a0a367d555a16e2250ead15acf9ec442fc8728d9e52851a1c2c53643ade3e27451a434d0cf58c7433d0679cf4cd4788933c66c55431922226d621d53914d90ab62a1dc4d8cd48516b7918458879fc645bc8d9f0d)
(br 81
(br 67
(k 6 8 0xf98f91567d2c88856cde2b3f22a8e95a2060233e1b2708acdc44c667f0b1721f67a476628c91533d5a206024c4ad405f31b)
(k 7 13 0x919fc48cfe1651ecf08ea4e6e24e4e0758c8a9334a6c566f3f1f286a02224758cd5e16465010c73149e3614d8acfc49c9e4611f8c9013c637570f13e8815f90d4043ebc51d91c9d9e670a69153e4ea4ccfc8ca1b5785891a6e7f08a9e337abc2cc62fc78cdcabd7c869314650d2c9213c55b4d0b927e7d8a8aa9650d2f8989f51275265267723e23280d2c80c6d9f17))
(br 87
(br 121
(k 6 8 0x1fd3d20e8714acd039d6d4a0409f67b4b8395b1fe472123e5c88b9e8cd21d230a53c99a4d52743d2e022863315)
(k 7 11 0x10d13d8e88756c54a521a5088d21c7f56be421e16a597e3e5150e2508a156a1c568a550b34bfa99cc8b88610e2a4c50d10f01454da404ad24243a85f2464a129666c054a8321a8084d53da593d66c054a2fc22f4b8095a5f98c52a0e2b4311a4c850853568ee993f85896e52a850611546afc4062a7921ab14d8296b6b71153c90d588a16695d1723))
(br 141
(k 7 11 0x509cc3990e4ca0c48d9e8b05888fc059aa54183ca8466a9450a1ce64047d2628095b430fa19b0152c8d16b716e4383e46d439621f3555f99c5890e7fa983b8aeb717e5899c589fe469b0fa2c4bf2c8792fc873360233487568cf334871555691c6f1011f2a10b2adaaafce61219fab4b12027921cfe0cd808cd8ca842850e58cc41f2a14396266d54ce93)
(k 7 9 0x792c45bb340b32119af195a4c21cf18885b90ef18e856cde2b4303ea4c8694a3eb3d6f230a5c1e2af328640519798f34d90733c3699e79cdc28501436c72349867a3c90a4ca19e6870873cc80b3d1f4b0aaa747949afce727)))))
(br 139
(br 81
(k 6 10 0x4859ead2bc67a471922a7ca4609137ab59ea124ea5943203233583e93c37c6c4cc9c4a8ad27491a49578e891468954c8dd9ebf)
(k 7 14 0xbf09e99b014f8ad19a5c95b014584f91723508ad2c44186b398892b516b76488a9fa80c8c5688b509cd7f1b0f948515a5a3610d4659a3e515a5a84a5b24bf14b5091b52d92274955f9cc3e515a5a3683a9824f013f54ac915b8aafe8629715106a5c6414b3d4c6427eb25e63e49e9394d53d80c849094223ead286720f266a3603150fd6493d296668bf8aa7b5b80c6c2b7013d8bf2dec93bc9e46af))
(br 76
(br 95
(k 7 10 0x83c844499f1d08e98d5e0ef1b51cc442d8e28e424c456d5636f9091abc858a191b1e420af91c764e146a14c53d2831d0771f2c751d56370112d639430a163c8d034581d58ea14054628c50d5a8098d5f1514755c1e56b9199f275188b1e45be4693dad8e2166312b235785198e7922d1533e070d)
(br 120
(k 7 10 0x50ac4438f95189ebe52a4551d5090727aa5a2b4328c359214d53d3c87751c8e02af24626c938d84dc6ce64760621c43c6c8ec0d16121456968f98c41d15a59cc484f26692b23578aaa029ec852d10f1510691c758ead)
(k 7 10 0x24516ad15a4a9218a89528e1a0da3bc9ca380abc3e99a1172386840d1b4f9fc3cb1c80a1a19b23207378aa2d5a2865190118f4991c5446c96c8df250ca599af307f63c8e2b4157a84484fe4589ec9c575e649e472157826e4639a0645ab493a4690abe1ac9)))
(br 69
(br 160
(br 129
(k 6 8 0x2b451d3d56c7450a3afd0b7569724399f111e6568b92b57e2469bd2543152aa47852cdd4733c9ba1d4319)
(k 7 11 0x16e631e25f942931925b9721f55a464b922aad508f110e63a0ea107d172595b8cd63afd271b13d8d8838894d4fd078ccec7e8952b4b99687f8e82fd8f2f8a8c716ef13245095a4aafe37430bf2022b5e2af838af334569f4a517eb95b82b97ea10a18a9e2ad63907232b70a17e9e28cb1e762e483ac45490152add9f230fd8c91925e91a862af3))
(br 174
(k 7 12 0x12156c5427d7224428c855b0d20e4fd6f011119585c96296c75114568615a45562c79191521b2333e06bf13b50e2250c9fc8e1a44491c3606c90c72b6224743e849a0f5556c465631c96ab48095b1d13756c56864f531404a18c71e53f3eab6462dc67ac4888878eab606f1)
(br 95
(k 5 11 0x24cee4382b4b13b87e27a4c1f8ce2799f235bc6c48cde1bd2624d0ec70ce438b12859f03)
(k 7 10 0x56be47992156c5410a8a93d66c6d6f0119a568b9358b998852adc33563551633141c6448e2a1e628d0efd8c90715c7ca6e28e32875688ea46fd2471524621d46819e7195c86f2328713b48cf38cac58ea11fa40d5a06b8dc8d6ec9067a329519ea1588571426f2069f07ba187b91b1c81a1d5a50c1ae7a66a322760256c8d6ef1))))
(br 62
(br 160
(br 95
(k 6 9 0x172454f233d2333a8c8ea2ac7222918798a8ad28433a8d9f03028d9f1119af9aa911454f228cb11f24aa85fb1b11b7c9438891b48dfa21e2aaf)
(k 7 12 0x67121569fcc728c3360233466bce2aaf1f21631d7e8ad206b723633a7c3ce92c709b919e6af8aa84819fa1f29f569035b95350ca5a4f0114d8dbe4fd57b240f29f84ecf29f24c878d9fcc724621e3645443be4f2a35691b475152776313d88a3a8a8c998d4d430959e8ada6c8d5ef1))
(k 7 10 0x40c334a3808569fcc728e4240ca3126c750c8c5893e438735ba06c90b7918aa99eb7399155192319f110a17e8873cc56060a18ebf51563afc40cc75889b27c871364f90f0331d5a22a919d45696277246c711b8aa1c58b3d46f1))
(k 7 12 0x6799c8748c398bf4185c96278942674991f0a156b3c499dd464383fa7c39afc5c95a454a950a4e0f1b0a519e52a1ccd8c843bf5420ce67a857e4851d4544388ccfe8e67d5490919438799ba841e50e08759d2150c54cf1f56c0c4652195a468d96214b1948d462aaad1231231b49a857ec7)))))))
(br 102
(br 120
(br 133
(br 90
(k 6 8 0x2cc439266d10e49933210439956610f0790a844e51d1330f2783ea4e5731043902af908b7112930ca87266aba7e978ec045789f9b63a0b289126a106d49ab69a28443a266b19)
(k 7 11 0x21d2912357c04579673112631d0e5196e31c37a5c8c9198e86f8092a87598871bc638a143c6562485291265b984808b33e490a5307aa86d2cc958c9bd5b3312e8388da8c3e92aaf98891cb499a8e25cde25d275556a64988b3087aaab65a24ca318e4989543acc48d2e4ed2618f3f43ab463ac632fb))
(br 145
(br 91
(k 6 8 0x10713b0f09d4896b3d21e2748fa6e0725207191021127b26d162748fa6d2225c2ca6d6b0120646d0fa189325c81a2d6620c970c637a463ead)
(br 87
(k 6 7 0x26241e7a7d4041e54241cfb2b0ad87a03411278084bcf456a646392f258792952c56a2c87a972524a98a660e7b)
(k 7 12 0x87887c1d27509014e9ec808894044ecf52587a4c49cf6a0a7c26c3fa7e0e8c9072667dc64878879fc9f83c9542b11294ed0749d663ec9b2cd8e0fb0f3ed2e24b0f21e974990f41c404fb45946c720283a1e9737927094cdcce5064f030f24f52e4f64f0f1253f890a5a92a84b33d89949657074fab44d90143d264050f1019fa4d2eb5)))
(br 91
(k 7 9 0x935890740d6b19099a464a27e0646d0f7c84e96b0f2669e89d92c0e3a891124b87b0f68b4e90346c43ccd3b4891b08192a74448814bad65f012064842cc960e16703081a2cb259c1e522771f2669dc3c489433d85947d1259c0e3a46c94c3df2ad)
(br 151
(k 6 10 0x4041028925e028189992581a7e0ea104f9f4a183ac48e88910337a6ca31ee978084493f4bc0526b514d4fe02819f24cd038390740d3e1219fc0526ad)
(k 7 10 0xad2cd2b49d1924e1ccc7999f70f0a35790f998838898eab494ace0640c8da670714246e0281c76a69f08eacdfa51c5a9668180899967473e60e21e3e43ea4b0757a0c2b52f330af30894c1c9ec3cfab34f8ad0897bad480c6c7e9f7190a11f27d3ed5a18f333ed66284892b4f95ac3d273b)))))
(br 128
(br 90
(br 121
(k 7 11 0x22e8aa967da2c21d2781a3c8389b81841d02a126c7d91591a4e4e7f04ee0e8bccd022aa8124ca548d6333843c549194148e2a8e8878bccd1624e930931bd12508e2475035912637c8e7e97123469072969f8ad99507aaa5d0251c39c551713341c8d4aaf)
(br 139
(k 6 8 0x5791e1126311657acd0ea1102919332056e9726642c22666873987ba3caf3188f22c43abd66a50818da4e246815791b4ccde46c296828cccd0ea3)
(br 67
(k 7 11 0x38912b7099c64ca49cf727f1ba0cec113414ee368abe44cc934b9214cd1d5190314a40a8c47df64f2a859c9c86a2b033c87dccc9fa0e8ac0d1622c999413ed26a38d84bc352521afb237417bcbc5792e8c9f70b)
(k 7 14 0x3aa5c579464694a1bc754bc2c46c33c2eae7b8fb93893c744b9ef2f13f4bc8c4fd2f0b3a859c9c2ce4e670bf8e9f2f725e769312b8e9033de5e4cd5308ea2b712aa59435364bcbc555364bc2d233a844a6ca525c49aa622444a94c71d0c6f914a17d2e25d5e4344fd3d8198c99a3657a06594dc8ebe11291a6c9188141a943887540a5e76b7))))
(br 125
(br 86
(k 6 10 0x91a2c495277989fc9e469711645c9ebcd2ea50f36392249d1f4b91522e868db252e885c951f4bc7c9e685cccde1e48952a1c3cce6a78869f2859e73346d0e48cf39390f0db273de7693)
(k 7 9 0x9323686933858a38b89731d3b45c63d7e46a123220699a1c9312f235f89321a85a2e8751ae4224932052e1179ea049da4e934e8409073d10e23c30a1e325910e41833a1cde89528439654928a2823ddce4a810b24bd17a4c6542b3))
(br 95
(br 139
(k 6 11 0x25c4f8509ec8727cba2bca14084e9656e07b3990ea127cdf332662748b4b8811428d57c8c409474cc919ad3e2471b4ccdea3)
(k 7 10 0x18e9315e51c2c5195f2313a21c795687b98e930c663a1d432505bd04f98d8a324d0397a1640ca3142c79187bae49f2b4a6a84a318e87999bc172f721e6640c21ed7335b91b7c899adc933e67640c41e669f10d99adc2dcc78da4e5e25c99c1c3d926c70a68eb3346e9e9d9334c50d4dade468b))
(br 135
(k 7 11 0x9356cec2c663a0a9ab716e24e794f88d5789f2ccb7142af9284ba7c498794fab419d3e27d2eb312e18c7f11a534fabc4f93a578754badcfa27c9714ab714a50897b1acc4b8a1a7ab4df2315e25d6e262b731c97998b312e4eadcaf92c2c4f837a5d5a53c1e53a7329e975b88f14a40a840fa8121a5c408c6166660f6319964629a355e2749f23c57a844ed6e37a5d6717)
(br 140
(k 7 9 0x2cc4991a4cd4150984508b712659cbcb1c8e8231c39a5c569d459a3a284b385a1e666f256998b781893126b9266b7276b3978b72e4b314fa68af41e76a191a2c166a14594648c37a3ead2dc2b49d5bacd2e14ab316e25d4b3312e46c8d5f17)
(k 7 12 0x458678da7c4f9368188a89d296369fd3d3b0fa98a6d16b710745a2e484faaf107459073f893a4c19d163fa7d5a2b50759849acd8e0fa8108b98d1a45c8b408811f53e49cf75b13e3d87b9d8c749d07799fd5ea10579ecb188d99adc9d93b99a4e9f3e899d7c9f29eb1a76b745856d755f378af2cc3c879a0ab4ea1665c8b19e53f49d5b4115d569210d35d5cccc5995f257989dccc7e93d79c9e2e97))))))
(br 124
(br 86
(k 7 10 0x3ec21df76345c4c9130f1f68690b435172fc58d3b8691baabee5a1f70d0578f2999ac3c99a9e1e5f715b09c48684cd8e2a43517968799bcb70de938790b1330f099a7c544cc35175f81c45985cb479a2e3cc9387cf43d90e4ed270d7da445a85a84cad60e1e6499de1f63087c2cef4faa8348fa38c8c8387d1e691a661f6317e2647d87cee7b21)
(br 134
(k 6 10 0x2633345c2dd232309da2e95598995796f0f0f62c26510e9c90f9ea5566fb0c24088125b314c9170937da2ea348afc164b18979d995021f662b5)
(br 152
(k 7 12 0x63adc38abc264fd4b4489e7339184ccb6164b62e970de1bd171f56e0a5a092e890c24ba55660f31e67146a555f0f028e9d99d178790fa7a5412d37a949787a2566fb13228d1245c266168babd2abf2162af3916f2b8b8a52466f12eb70de9a835a6a76938790f184fab5)
(k 6 9 0x2cc9197e3cdf71516e5fc5c5f8a1d3d635b84ed1752d05670f17e48d6613e972fc4b97eaf8b84b879d8c7dcecce04179d05173cacc204b09853e20521159309034179abe1e95))))
(br 126
(br 139
(k 7 11 0x40995f65f853d668150ce487ca448879a04917d8a2abc9c9e659bec3d90e3793ebf50d24504914b8b12dc4aabc25c86b38788789779acdf624651a457f3d048a5e1e272b32c5f65f83d90ebf50c342a48925566a88871169f12e51916bf21e25d3eb3508b322ca3588b12855f19)
(br 121
(k 6 10 0x9e8aaa860723093a856658898a5d72fb04999e622856208998858cde959ed049e8529426725e62fb5983ca7c4c5f6975c9295053d11a50cc55f0f)
(br 145
(k 7 13 0x263072630d11d4a5725091b989312c494952a18c82bd1a8d8b108d3ad652987cc4fb4f162119949e57249d46458a35f850c54839ed5e172579ecaa8f20a2b94595e9f252599bd2e151aa929b0ae50d4648c91a22caf3d8be9448d48cc56f330b321e959e895166589f4af12a5097f1b9882ccca1bd42a914213eb330a5633411465896628d7e277394b87507b548a158a0d8efb)
(k 7 9 0x24c81a7c46d3e43499ae56ebf276998b79588b15f33a3c645987d26ea140cb3a0857a7c8681651b312cd72b799c3c15548ae57e131999bc81a768b50817e50a4e5681a2c12f314f8a52c4a1438b15bcce331d))))
(br 134
(br 145
(br 72
(k 6 9 0x389ec50a4c20ea14f93b4a5174bae40cac77dac44986f1ed8e27649e527b13294a4d2ead1464d899b1899c2cf631d2646c8d86781cdc494cf634fafc4da76b7)
(br 61
(k 7 10 0x40c31e673b15e4cc9c6389b81a621f65fb1e7613b99a855e284bf93d1c24aafa58fb9f845c8457838d558e4bcce763ed172a216c71b08a190a664ead20625c4ba849999c743c9429092d9887925c8ba844b8f250a655f0f)
(k 7 11 0x990ea2c4b756a2c19cde5ba6c3f8ce5b98e9304ce92acc7d429f2069d85bced5a26681a4eb5284998e89724e1e4f08ba857e28c975a9175790f49cbf142970b350952c74989325c2333b45aa490ab2545219dad56e1474756a9b0879fcc79da529358994508ea0ad50b1c974c83ea7c4ce52939386716250a424ba66c715)))
(br 139
(k 7 12 0x14323a8788793ea18c95a3dcaf10f2449f21c9ed33328c5097ea4c545452d13f1999c1c0a332a0eb5a492d0ea56bec51d1d40ad6a211f0f589191278cc748cc3c1e6329f11643ab542b31f628d0f5a8fb09987ad67a26696a84b58390f09f5092e22cdf338c86315e7bd4c4f96e27cdf3328d7f31)
(br 133
(br 125
(k 5 6 0x15ab30ee5fcc44ed2e6389712e8799c6424cea17f314c9334fd0f15)
(k 7 11 0x1366f20e59a1c4750f3315a99147439262cc43cccde2b5324ec999bc4d55956a652f2d02bd4347439260b331d428715a9737c645792222a915687ba4c63a3681a1d422bc28ceab9284498c250ab418e9b3d8c749898a6d6e43a466628c1865a41eaaad15aa14cafc4652624e6221d315662a2629b838af8ad51a1c93598af15f333dd2d1027b9519993390d5446521aa931284819c95710e658ecfd2eb5))
(br 151
(k 7 11 0x1c56e56d8521464589662070725cb35689112ead49899c5481c1c97266b34fa8418d0328c934c84996e912069f242ad92843cfc5696e22d3f0745666bf27e8d9ee2c9070ca38d845bac45b927313a9212dc328fa90a4d5ab526225d22276972cd5a2ccb1162911262452e59ab50efb)
(k 7 11 0x2b50f206bf1425fa1e81d748197e87c944650f49d3e4656e09720e0f190b783afc59c3e773308da66ad59a0e0a194a633315a50a661e2a445ac4971664990e3da86322b456903458a8cfc43d3e5bcc666912842147b50a657e1026526621d310659fa5c25e1eb39da4c4d92698a0e204714badd6b1d)))))
(br 125
(k 7 11 0x51d3958c50a7249d5b4d14212e63a4f6156a645c8875889927e875089325ca12c4284b19fa1e3217e63a6487843a8c59a5e7e1661bd473f63dc6630b21e15d4549d5a9c93914691a48a3a8d0f98c5c5c96258d4f508a90ba2cc28a1cf2584da2cc8b27e9354ab44bae68212eb52cc4bae43f98eb10b34b81656a599fe4e49d8ea1a488f116b10a54484b8fe8950acc458894bae662f3)
(br 133
(k 7 10 0x4b491a6e37a8450a641bec2b914224c9915ea190c949fa3621c8d2e283578b52a65a2642deb2b522e5b88ba349957d0c2cd125fd1c2dc6f4b8b33ccce0fa972349957d3e1f31025e9f71379310dea1948ad438a192843acc498c643a8418c75b8cc56b19)
(br 129
(k 7 10 0xbf2334717e5a91994adc4c9254381b4b756d056a2b48ea849f2dd7f2f07b4d8a12ce9e58e6e5f8b3284a7ac7374f91b6384fd8c929252d63e9b5bc8c0b3a4a4a7f29e9299d4263892a3c9f8790723c166369e48ba0a1d6af3)
(k 7 10 0x9f25c90abc939414bc7c2d6c2b926a2bd6390cf4504da0af3f87f44d0449a85522bc4b8a39fd436390c943e9422856225c44a856627ca12b6975c83ea5c8d2855f312a65b88c88cabe8f33098c650f99ade52045a7e3333978b32924b663338b82955f2126222ea3cc449eb22be8f4950cb499a4a28f259093308d2655f4798c3de707)))))))))
(br 92
(br 125
(br 134
(k 7 12 0xa3a39339d824d233fcbe4e7512745d630f0874594652d2e22c979d82e9034b07b454f2b193a7c99a1e12949b3dee52d33122f74b8ab1268727c9492f9a9264055191a5e4ead12e126f725c51d46919232534799e2cbe24c9728c7baace612f23b193f46d3343843ccd0f29687a66971265588b24d9e24d2ef79d8558734393f470ab27cda27c934bcbc7b94717156a6c8e4ebf)
(br 126
(br 121
(k 5 6 0x23219d3f0f0878aa2e22eb121e328b22a45ca5c550e4a89d9e63297)
(k 7 11 0x54917478aa448d9478ca7c5f8b112ef79d9192fd3e2cd570f21e20747236874f89751d3712af721e43def3155843c6c43c0c81a5c24636f76790f04face969707355926f79dc4449c974f89748881a4e9f58855894d3d3e971564fc9d4628c971264f957275fc8c8da1e5888f1668b10127d6697a58ab22c975f8a5a1d4f13e80c9d460cf489cc9750c80a8def17))
(br 138
(k 7 11 0xa523c8099e295e6970f3a7a4e9f08b25e2e0fe4ba7cad8883ca5c52a2de613e8d1e67d2368588b799b459c8b9a8f336ab6b28727245d3e44531a3880a1c44a7cfa27c8b10e5913ea956a8ca4832d269e1169f3687f10ea30de8b56ac444496c5c49d5a80c8eba06322d425588b25d3e8d11a28d33a7a4e27e1e45ab66a08ba393e8d24628c9fa39f69242c4f881a7d2e93c8cdabf)
(br 128
(k 7 10 0x22f5d2248b8bf2c92f2fcf71e69740a3422c8aad10e5f89392f42d2e7924e81a1c39a061b445a7d2ebf4686745c3690343d0b3ca5c81a1c3f93e438f21569727c8ba1cdb2756cd48f8bf879178d851c5def4d)
(k 7 11 0x10f0934ba068d067cbe0652e76ad11227d7e097558974f90f03122f7468cf07f51d2f23697b3d0f0312e67bdd5b4510e26317166678cf4c672878d94745c5296642e7e98a1cc5518732ccbf87836a76912b49799e8b8ad27e774b17f0f4b822d0ead0ab06d4895a874bd6c9dcfccf1125fcc5ef2d)))))
(br 90
(br 128
(br 142
(k 7 12 0x1b49709350b3c40857c9c57ccd0346d0e2ac43c5d4623693126cf5f8439566790733d272710e4ad564cd2b49d742c8da67c0def410f321d2e1e6819388b81c648d946ae8778a877818559fc6728caf9384fcbaf333c9faad2f23)
(br 134
(k 4 7 0x33c25cb38b9350f31155d2d0f055d662b23)
(br 158
(k 7 10 0x2571145c3e91b2312e558ad498791ad314391487a6681a4e23c469aec649c93a671743cd44ed1727c845050e21d123c86746c792e9213eacc35848e7e9722e91a8cfa21ccf45c8bbcd1e21ca31756681)
(k 7 12 0x8145445d1f408bf41e424cd0f0ab67c0c48516972be6a17e52cf3631368b24679abe2a2945fa048ba5f151031fc9722e5e1173340c2be2f4b4391712f0b5fcd6da8d10e21d213dd5622e88a1c933e822315a5a1c91afcf70b32146d749084511a3ec868a11a43c7e6aad))))
(br 134
(k 7 11 0x45c4591543893c5d4612731454cf5f9273dc206e249ea298d5c28cbf5666315a39d45589e9eeab8bc3c4983f92eab21c90a22939dab44be323de0e284815f88f25c47b3c25d7e4ec9733dee931c8971ee99a06871164bb3c9f95e7baac17f3b87898c3d0b7b8871d49fb3e669327847b3c7b8f798a42ab0ea40881a890f988632accf90a4eaf1d)
(k 7 11 0x399671733c97a4c5684bc8d1d5584bc8c22c87a0c759f030754741d6b32d43e622bd1943e430b142156499e422e0687a090325d0f20e8ea2c4690eaf90bcc939ee0f754cb4ea1666f1554d53d9da4c3deba968a92ce7aab878cf21e9fa4c438755195e8da1f0b08f25d5622d0f0310b5193d4c52681bde3a10e9733c25d560da9733d0e19ef749d0c40d0e51955499f451c7d5b11)))
(br 139
(br 123
(k 6 10 0x399146da9c0498848aac5263a95a5dfa28e232d048b3c893995e33d162dd2e51afc40457c7414d6f3b9985494a53d1d4b886cce62b72ace70f)
(br 87
(br 95
(k 5 8 0xa39cca390f7ea17430810a6910ad9aa5cf6434fd4050f330913d9164bc8ca3)
(k 7 12 0x4892b2313f150954facc90a962561e49d4b4849591a3432a0e16e87a47155890f247019090740451e0f0da5a8427dfa7994313eb31025b9153f5199accc80c8c3f63287bce7a25b1121e5683ca7d0f222ad9dc343e82ba04f243c069610b9aa321619a9e64701232f390a5ca594143d4ba181d5231551887c54fd79890a34588711ae7a910ee9528e46ab))
(br 81
(k 6 8 0x2ee43bf48cc04464bf868bf80cc49691925a972fe662acbf8dc7417f1b7ea174f091a5a9f4b890a7d7e2470d4055727)
(br 75
(br 150
(k 5 8 0x21f3d52dfa85acc95a628e9352c2fd9dccc4ee969393d4361f23)
(k 7 11 0x1011fa80ccc1e7197e91186923316032715a48e02798bf0bf3d9e67313e56a3a809e68712f2cd2121e033b99827cf335cf42de66bf4861e8b13580a76203232cc4892380cedfa465452331d296465fa4652380cee66123908a09e47d59c04444818ca470d9390d276fd2947e93b86a54536028ec844f82ea7c86bf27a26a40acdfa26b012329ebf49e97f0d9d859c050d939e61f51))
(k 7 10 0xa113e0f29f9189f799670f1425452d558a12ad7e142bf0917ea1a0db4180aae360f28f2cc3c96679aae1e7320210f3110191cee662cd2311d8c8e64650e41d199dccd420a13990e11aa109f0d9dccd7e294951195892aa113e14c732cd6e27c91966b7a79e48ea665b9334fafe1e8b)))))
(br 69
(br 95
(br 145
(k 6 10 0x5784561b3343ccf4709113e677ea07371261453e2069f67a5c2634d2071d8095d7e9332461b0729e15b0143676404809fb3111d99c3536b7)
(k 7 11 0x232a2ca62b331073de5605f83ca48799a4c08d99cc5fa86903889432be21ed73328299ad7038eadc1271b4ce028390721a88a1cb781cbc202404fda7a4e36436862328ebf48ec36664352921b350faa7c444f9431d81b3c99842a4caecce3a21e9313e438814d59e41c974991925a8c94d6f33868f721f0750e233b))
(br 135
(k 7 10 0x2669307353ebe8e8af26659d3e52b712e5056e4a9628e890adc7e87553602791297e942b12569f2320e2552e254b11e4f70f2909ee9749829a329720e267194b9e450ac53e4050d10b19484ad8d2f721a294a99ea327ba34576224050d0e711ada32795bcec27a97358f25888c9e453e52286329523250ac5faf3)
(k 7 12 0x8da4c20f3b86ccd03262f3079a022b96f4f8a89f26d4f8189f202b73592b2313b868126ad7bcee224cc4391d67c0e3226333799032069f1faf32c657a761bccfa7c0481a1a4355a798cf4ee027915a79a56469709bc75fa40c81b3c80a0f2f3ce2a41e1a19f1d0b19b92efd4050d21a4a8fd58c1e4633c7ec8c7ea069f23b0123a10e25563337ebce32a1)))
(br 153
(br 55
(k 7 9 0x129137230b78c883b3d7e7310142d0e4557ea321a8e90d19f1d42d7ef72329692921cf38391d2728ec8c8cbcdfa48c8cc761a21c8cbce029710b4b90b474ea3dc730b324d624a9ef4f94854c649f25de70f)
(br 62
(k 7 9 0x6510d949e70713e5183dc1c8d5788ebf456c350104fd7602f34bc8c252795b8794f847adc508f29f3cd5e2628093d3de1b3b12b2922af34bc3ca3a5e9185985887ca4a3a5e33e472712224d6250c742bc97299262dccf39cee1a1469f2ab1d13e9489767c8dfabf)
(k 7 12 0xf32bcb7232949e69f10f405198e93b3cc4a8f29f1eeb7146877e87b27c9328e8710e4f9270786a842331f5b9213de7667849c349690d3ca7c86b3cb794880c665e4650f4b6164343d8f25109f86ca486b3e461b491c049f8813cbf5e69715a25c9f3693d09f36d360224cb727c43a544993e3dc8dfa51d2f0f7231268587515e7b91cc425c4ba7ca63989749cee1abf)))
(br 160
(k 7 9 0xf312e5092319eb75fc0c2c47979c3c57c3c92f3b878972bc67bdc4f90e27d9f035fc44574f25183cc8e1f0111d23acf8d83cbce1e43c0db315599ef78880b33f51c8c1e6470f0ab8ebdc8ea5e91c6e026f)
(k 7 11 0x651670710b4a56715081a2a9f3f91557840c050750894c850345433d2295a3afd0f25187967c052f2324640c9728c51abe1625caf28c5552667bdc4389767c0e222071d16e67c4419f558886796f1b98c8dfabf10a4b9219e9317e880d362a2bc97456161eefd8e87ba5c579d44689f24c733c8b352d2f3b888af27c90a5c7ea5425e7e41e367ba4c838b73c890adc9f4bace520e6af1623cc55e70f)))))))
(br 87
(br 121
(br 128
(br 67
(k 6 8 0xa2c5c1854b1514241d1f4cc9e86dac903275ad042d66a2d5022669e9854b191179091f26317466664648bd2c83ab24c47d9ed064ec9)
(k 7 10 0x2ac49d4b1914a4c83ea7502b5132368a5264fa0ae7d568772967d22f454ec479233ec9d3ac92327e86152c8cd5c979084e95a25d1764c84324a51f2578b88ba962a45d15466674ba29192861fd663ec8c296320b5ac8fa5b4ce472120e8a8732467b998774645094b15a3d2e4e79))
(k 7 13 0x11914228e52d2d415a93108b98a86330714a5691d5091907da09233d14a5095b213c8a10a1989f5630f0954f6462542629550c965a14ba387d6493391cc64216b2d0a2c9441d42529333196c8616254c50a53252390cc62e3162a2544b98a4acf411b4d4f44e69e83cb52b3187be42542c52b3d8793d8c80ef315883c91aa0a567b0f3e81669515664b147d93cf62efd))
(br 139
(br 142
(k 7 9 0x5fc6c28562142bf96c2c2fe630f0a35f9ee1415292ef7628b18cbf499907284999ef312c59220491266f7142bf0c998ac61e2c52708151a7a58cce330d17eae9213dc85ccd2e46d331aca312ef72fe824ce3301)
(br 152
(br 128
(k 5 7 0x46d331337b8ab5197f411359e839cd5337b97f0f135908635f89f2ad4723)
(k 7 12 0x15d3eb26a60fac90f612b5d31c3e86f705fd1e66958b12fd2d8588d2c4bf87c543dc8da29393250fae8b72a699b269a43cc99e828e568397ea111e2ac9752a565af92322325fccd2d247274568e4f4bf267199c82ad224c96a4acf4a1bdc1ed3348d42bf16a99a46b18783ba7af70751f4730ea3e98d42bf1232f89136ac5930d))
(br 147
(br 128
(k 7 10 0x9accc24347a189ec3cbf99c54a59ee43cab3981ece6324a74b43e6616546a51199089710eb510ec99e87b16d5a99287a5acc86a6a4347d12eb307d4c94a4e9ae7a13a469a44ba9410e7a7d9087725c915f89f2ad4723)
(k 7 10 0x49462887a941f683232cc96a1e506462cd2364b167a8cbf417f3387a3250c4648643e6a64ccd2e43e2a25cb532487887568792853e0a1b6a1d934b5988795a649a48793e569927d2a24a68e64a46470d))
(br 162
(k 7 11 0x15a50d2ef71621422cd5ab52fe0f151474ad6a648a5a66919673d4a8a59f52d15348c5fd2e8e25b4b3de572550937095a8d1b231213e92146b258af9095a8cbf508ab28425deec96282a563338cbf43de869985fcce8227b338c89713d31a945586352b24509f22ad4aa309e95a875a8ad64acc1e59227a81324a5438bf3dcce9701)
(br 140
(k 6 8 0x1534cc4a888c3501a5acc297338394b91850a034b599548793d999662b53d1670f869fa69099d2ca6a7b218091f2c5faa5)
(br 128
(k 6 9 0x26a908b39e8975fc3c435354f6664f56626659cf54b4b26648459cf64607959cf40e64bace7b2187d6c52d4a43e8614a48d2e46ab)
(k 7 11 0x12aa596b152515a929250c941b1441ab54af70a695a2469128ea596a564a2669088f2ce5a2ce1e9510f59a3ead121559214cd922347987b167af9088a8296bdd8a1560e221cb52ec59ebf448ec20f926707b8d2e922dc25440ad47d87cf6a228450bdc50a54b11f2bf9c9234b4325f2919674b888446964465a52d1164c1c8886320d92f92221e511a8c8d230d)))))))
(br 133
(br 90
(br 152
(k 6 9 0x2fc43c1c4396621d06518b721e66324a1a66837b93c3dd1e16e7baad062dc633ecac464a3c3e422657e07d8ecdcaec3d6315)
(k 7 11 0x36c650e3e4a555a0c294f9909cc2fcf77c9014654a6311990acc485f218e2a24288a2a7d928bf25a46c8632242f117e5b90f15568a312ebf0873e95a41cf946c86034515a2468393e0226e1a1e250cdc2caad462657e247393c515588973c5ee2b48393c8388fa0d2e52878d65215999450c550f1d))
(br 76
(k 7 12 0x3c50143525192789cc809e243cf132642b30f72fe1e91831d7f232965a43d2d8a8bf51c5f8bfa3cb523868751f496a55e248c90bc431e46bf80818d7f0d64cc456521508bf243232667ba42c9868bf808b32b53117e90c05e31d)
(br 62
(k 7 11 0x3dd33272998637bbe5150a3186428a8a34851546894c852f23202928978e828662b18ac3c2c66292818d43257c840a84b110291cce1a28450ac62abf2424c622808f7484b14063a4864a4842467b58cce1ac920e4b97e588737b9232cc952b8b328d0ef1)
(k 7 10 0x8ca8c649563dd2ea910e1cd2ea5146435ee5fa44908a32fd22ad17e2c48725a8aaac7cd16b27b88321e42a115a21cab9689597f2d7c848cb49ca8f3186a54409662cd1e254e648c8eb25191423261af70a2a3542bf1422849186ac4f648d2d464f7142b15b91d2c32d2fc58c650f33))))
(br 145
(br 85
(k 6 9 0x2c480a74970ca80a444c61a9512e3e50d508a1488f94352a6112a7c87724e7912735c843b98e93afc638eea3808532b248c9d3147496a628ec961a9909d23452a633d1471d808792648d25e1ab5)
(br 91
(k 7 11 0x35cec5164af13e50d1fa1f6028690d8c8f9a28a918a25e02a50fa9d35cf4236023141961aa920256c46d158aa520286a321c63aa2ab5161844e8c333202a295c50906435926b3e90143486d3480a1b3b5ac843c60e1f5fa1f43c9928b1154dad61ab1)
(br 79
(br 76
(k 6 10 0xb1929f4a12b49527a8abe49883e92b254c5e3071273ba0e9e87f49cf251c04455426492e25c1eeb24889199c9cf30d)
(br 62
(k 7 12 0x2024ce1a254b11e61e4f5fa8a94f4f529202793f5e34713d788f17e93386a2b3721a289453c94b909114352a9714d9e88acf5fa1e60286c9c9994d0c992a0288a1b3ba590f48486a0287a434b4b87eca54121a80cce4e12a58cf52524a4f5014969a7927afd23693ca5e307)
(k 7 10 0x22a83a7af91228e92998c34519193cc04588f14a897488c515a7915aa3142b111b3c60e87a563c44bc35229530c94285623c8ad4544f58a8cbf48ac366e0e25095b2128a794b854922509ac48919528ada29e450ac60e8b)))
(br 76
(k 6 9 0x2b46b142b178c3c96a624953178c1c87a42998b1122acd2c1e4ab339393343e622c5218ec346493352c434b39ec9cf24cd471a435d6c7f908c72624c4a74b20e2b90d63ccd7f01)
(k 7 11 0x27af91315092e1632948c34508bf488bf46c04549624053a18b0731d222a52e17e911529730c943253a3252210c2c84315d5a64d2c2861a80cce4221a9109490d22ad2857e1e3073f44d9430d589f43c96221ab13b86495b212fd2e142792fc2c5e34783856a34bf3c58e8b)))))
(br 91
(br 153
(k 6 8 0x4c49898a8cbf464a3241e770d10727b0f28a522d4a1438a9c6d15a2be4285624845096ab18688780864c041ec9786c3def1d)
(k 7 11 0xf94751b21e83cec41d0d14a83c7676f71ee53ca7cc62216aab18df23de562033d2c43c64a5abdc2b4649f68225cab928a54c5075a8359ef410f78095ab520e7bc9507119dd8c3c4d695841cfa274a15a9ae36494b58f8f9435110ad88a1ab57bd4c56a2a46d213c6024944bad61a3144bab44ee1e5155a8b1ee879f4434e214a8318cfa1ee9756ad62343))
(br 85
(k 7 10 0x434868a580c74869225494a2952b110a53263695be424602a984e94b01097549114a92d325230d9d94c8ea2a26a50c3df21471d80893a1e8d9931d26a298e664cee1a992227c9110da4bc74369f24bcee1a4ad1121a36d1c368f77ccec4c841a94b238c7602b5)
(br 79
(br 157
(k 7 11 0x495930d14b649e3071276492787d0c8f8809f3418d9412328fa5e1e21e4a511789f4968ad254a38fe7d78c960e831214444b84378cf61e1e264cf488a02ad086a5c1e820a156c3493c04f14640c34b509924b8792547d78c1e4a2843e4f30f32480a0ef14cacc2964bbe60e11f30a4f011f2adc347cc1d9241e322551949c4f4957cc1e1f33)
(k 6 10 0x52ca321a49d924761f431197e82c61e64a3331868c943d198e84b4c3073250f7cccc8c9e28e88dbc4c91931d7e8162c993ccc46d3364c761a49cf14962353))
(k 7 11 0x3c51923612ec93c5ee294972fe4f01192929192fcc999856b24bf369334b9192849ead493b25670d1254ce1a1754778899c35922fc5f964b18ec1c266c915b018f8c92b4bf8d8505931b2b22d54aa39932583be4598ad12ec92fe8250cb3458f1097b1835d8de3071e2f720e598b3648b34b97f2792856c7c3e95af715b41059c7d2e46501529956b11))))))))
(br 82
(br 142
(br 128
(k 7 10 0x22c45c8451a425ba5c8192e9789751c642758e4b9460db039288bc9e3210f1b27e8da8c2646181bde82ab2060cf1b40d0e2ad170b2cf5184b957270c3037b8a325c51c9c9ec0e3240d27116284814bcbc4545bc0d1649d2f2112767a8e46b508799842a1e3610e559ce4e27cab1572125e2d5568781881a672f06d998ab81a1c5aa668bc852e2769710e4ed26b516a1dd0a45c773992e264b581aadeec9)
(k 7 10 0x41e5ac50a398a4250606ab0859f662b516290897cb490cde0e2932381a841e645a0eb19888922c3147d79cc4919e7219ec3c4f8c69d90f0cf9ec0e3213ead21c3dd5acf4b9033dc4b9ef3b1ee49606876493d46462bdc4bd3f27e6181887c2d037bc955643d2727b03256890aea16f740e4a3de627d5ac44558973e9422aca8994b18c8c9156a30a125d6e55bdd8afd))
(br 147
(br 128
(br 90
(k 6 9 0x8aa1ccf167173cca0a2a3248aa6a87b6a3443e6a45cf3ab8a5cd6569d1467d9562052e2669093aa311e33946b38b840a5e4625de73d)
(k 7 11 0xfb31c27e467da8c232f348d179086743821c9f7dcd49282b94cfb9a9b4798f38ba47213c9ee9713b4f851a7c8aa82877d843b1d4211e43cf592b315a4e9213dc7921c9d368851213c9eead21e9190f5ae6a43e4a9d4c8518c54b9e451c6c4ba74f78b8a30c7196933d2364ecbc8bbddf6ab))
(k 7 10 0x1e45a8f2b11423e95a3cc8467a5e13f0f0fa5689f50a5de70714210e58acc56a8e2e9185092e63a1cb179bec64867a5cc915a7baae4a3262e0fac95ac4446523b19ee27a98c3cc93e9191627bd1c4f993230b1988a13162a2c632f37d8326933d0a359963190434b9ee51b162efd))
(br 157
(br 126
(k 7 13 0x1010b727cc759c648798e4bb14649561529f10a54ade1e1194188387add1621ec54b8fb2acf36388087d8fadc2dce6458f363accc53ccf48b8329434b8c92e63919282c92ae368709f878b34592e12655c3c98a32f363a544aa32030d2d171950ac4325122acfb1625b9570f98864aa31715664c458a45c8baae02f7)
(br 128
(k 7 11 0x14b4f62e2dc9aa8aad0ad59cf6333319e1928509f4b4388ca156e27a85338b52ac24d925a8b555a1c48632b739c6c08b5ba2f4d90842a7c22e99cd5213987d1ad0ab79ec3c274514f2ada5a5e1f7190875a95b179e83e88b35cf61e0b58bd2c9296a27b338bc6452e2f2327a4f54d8bc3e42971165147d9b52e14d9994d41c5d6e2b735087a592f451064094b31cf56a2142d5064f25c54e2e7d9cd56f7)
(br 136
(k 7 12 0xad12a628c53ed5b2d049c1e5a0fb5698b2d4bcfc968ab12e39ab5f6c727aa0a2e3256b1b2da256ba3ed5a18e4ba565a24c9f2dc4ad042dcb344d745b92e7d2d425d8a59c5c8b93e1cd8e254c54bbee7b0f1566488325a286b79ec3c9eb251243cc93e87d992731521952e836281a4791b5f645a5c4ba4c1852e45e1e22e97648c71354b4da977d9cd5af7)
(k 6 11 0x3267b1715a45e4228485a2e7d942ad96a5c49490ab65a83b1c3245acb6162b496b262ef709124ac927cc7968c71227356c6c3ed5a2844492b319684bab44f87963acc2552e2b48963aae7b0f))))
(br 126
(k 7 12 0x39a8497146879ee2b67badcab33e360cf0f1464ac6e4643c8da1ef93cc5192f23999bc4ae32266b787858c3de620258a14a9234a112a9791a2ca39e610659a66b73ce1e234a125e467d1015584ac3de619c8b31ca31e6875988b13e79a1e7d28562fb)
(br 128
(k 7 10 0x7ba1e24636731177ba5c8da1f150ab2d4c92787bbed0f39899156694ba7443852e368aad5462744cd2b8bad495aadef6d0c722e99a5cc99088bbec27947238d92545c469574f8788d1f68baadef4d0e69992e454972448541899a5e4611b43bec45b25660fb45d3b0f08928e2e63c6c8da2e7dbdd561ee890f74c8fb3dc55c3d133521e91c856b3d)
(br 138
(k 6 9 0xaea5aa1256b50c54fa56972322445598aa396c2c45d3e31c2ae5a9e8faa3a3bec8b87d2c6170f25a31c63ac5f64d5212c61ef3)
(k 7 10 0x12a9728c859f6c70a91227331df71b0a991a2e18eb312e63aad2a58c3c5a9f62acfb4888bd0c5b87355d8e1e1cc9724c7d98a44aad92f712246c8d9ef17a28ab22eb53247d96b1b43eda28d0745c3261683c850f11764a1ef7ae845e67233ec7bb242cd63a087a4851a2ccab64c3e7a20c54a34c910b107177b90eb51ee51aac8b88bbde564d84ba1cf783a843992e28ca959a565af9)))))))
(br 77
(br 142
(br 90
(br 123
(k 6 8 0x4450d1e30127a16ef180a244cd035b956970852a5262de070721688831adcab80dfc5b92b55a16519112032b46c549e363498b742e6731)
(k 7 10 0x919e72716f3316e4ec0c859e6202f39388b9990d3c498943158d90725c8923e86b260687078a2b1b85849c6d2783841c3bcfd531b24727868774546d2470781ac4494fa46c5bc0d07059aa8b724c93c8ccb0150885a470386878a7f1b0872de0286cce62bf1324b9152661640c44c2d0ea3))
(br 95
(k 7 9 0x43440499cc56e92864adcfa9d028e171598a0218e6519ea386a641418acc4fa264554da7d24e49d337ba069126681a2e1ab10738da064894618e5540c31a068519ea34c923246cf4590b24642e63150b751e92fd20649d039192e678f73dc34faa1)
(br 88
(k 7 11 0x99aa503099819417baac46d267992791892a7e7ec8e064e91548c86b3d463f50345516a10fa48c48cfb1b3f9234583ec8c1f68292c1e06c920620640e3e6d13385a4a595686f22e3248d03274a322d42f1)
(k 7 11 0x31d3243881a65eeab1252023ea5cab1330fb0343b253a18e276068707db499ef750adc405423261a246a1126f120e91b24fa19303236798ab819fc50b1c64a2c45a5d0e12ecf51824e0285a064b9033dbc5eead))))
(br 152
(br 90
(k 7 10 0x2470709e64a561473f46c5f9472d8ac2c99a367b9424cd1b256f73e8f7284908937b9f60ef91467b8b721d0b3dce21b4f93ec4442e2a11b5662b0b9c88d916b11333e93d930d0b7436667b90d8d88d9ee891ee71888556369354ca3978a34cd1b859272668da4ebf28e4701)
(br 88
(k 6 8 0xf70bf3ec543f94633cb7458915591b233330fe13d17235f942fd17e24e9151e4628c8b5088b8c91b22d930d)
(k 7 12 0xf12640c780a7412e63cb62212ec986a54f79290d10d4ab1c80bdd32ab0c98087d508f1404c92850e3c4a17badc26691c056e4450192891bf5113e846848d17014e8f9434fab76488aa0286b1c85a8d320a33791545a349d2668da4645bf41d53258d5328d23928731bc850de7599c348591b48d0b7c9290c70b8a94746cf948dfa4bd0b2533325f23869f542bf)))
(br 90
(k 6 11 0x10745436a2a9a9924988f55c0464c349d926404ad43557112028684bc35572300b2ab3f9e44ba1e02f3)
(k 7 12 0x115404f30da33cab4e95b110ad88d9c15b0179c7c5f95625d0764c3491a0e4bcf38a8bf0f71e542ad8083992681aac9793e80922bf3248085531ca30c9284fe518c9404f35dac8ad28cb12fd232386a641272f24b1178897649014346793e7928e4621b2312386b2467a5e19f25889034553d91bc5624bd073f497a47154441269148d620c72f0cf2350c357e7d))))
(br 142
(br 67
(br 90
(br 138
(k 6 9 0x6d85a668d86746d073ecc49fa368193f4c60ea110b40d4246c8b9eab4508974ccce40cb59e73345a3646de301)
(br 160
(k 6 8 0x2243e95a3dd131107999e4e1e66722e6625ca316631a849fa2e061f4a124e632b251cfe3623c7d11e8911283a85ef01)
(br 50
(k 7 11 0x1010f321b332675b339034581bed3557ba5c2a32746e1a46c8b81acc4661a435019390d4063627aaac450124e90a66aec35ee4645568e264a19a8479ebc606cf04bd8d26399e68d8404b1286aa937ba070723224a9927a8ca5c2ea8ea18193d1ee81c942cc8f81c66222c4a1162c915667a173713d284b181c661a25c31a06a111b22d26c92071908b4c94214c83286934bbc6033f)
(k 7 12 0x101202f11e2ad10140d7e4cd2740e32a120e484a385839a8679c064e464379e64f6621e69728e7f010a18cc36661625095a445122860e9321a83a2283106225270b0ad8693122603337b897a66112b713aab9fc0416e67cf4b19fc6442d333de9a599194f450d559e12e7d24a9ea24a10de8f8daad9fbc6064f))))
(br 95
(k 7 10 0x42ca1926496c6c71011330db18e6436872710633c6d22a3699e8b31d2621aad284e71b18e2c4a17e8a1808c749ccf091569429786ccc58845a5c4355537916915688b1e27d2453a10d9aab4c94c92f22a3f5122652f5313397c9c3f9224eb3d4303)
(br 85
(k 6 9 0x509ef0315a405431b0f1818b1166a1224918d88dc053a43541206f17bc944053a3249aa8e3609764a835328def17)
(br 100
(k 7 12 0x30bdd0325c8d88d9f5174cdee077809f6069d126818399e293c048da4f0740d3a1e33f40d163dd430da86ccc4cd1f5b88b97c0d2ead1167e9311170d7b91b8384e89d22d3e7b41e06b12362860612d9da37371bcfe1325095b1b40d1641c27b6d27b419dc9c22e6722e024653d86ccc97c0d2eb3)
(k 7 11 0xa32c49d2322656611222ce31956a5c839fa1470b19e4cd1b59927146cf122975691b83c345991283bf66e45d034bc9386f22e06b18ca84224cf12e3dd8e614954220244c0c25b334fd1b85919266a1a7ea399606a15981bd9f0310b40ccaa121619ea181c65621ee8d98e1146d8f8df01018a3e23a5e5ea386f12e8b5bc0c489464fc4bd54fa0fe934cc2d5af1)))))
(br 95
(br 80
(k 6 8 0x19c868198e7d0f731d261271b4cce627c7baaccf8188ab1ccf519bc48cf648d034f91541c63a0f3b4990140d9e8b)
(k 7 10 0x1ac7d1562dcab4e87ea8c575fa50485c3e2ab13ecc44e90f40de240c81bc4fb252aa1566b0ab32d553301085d4501aa95612e83a4cab3293f0fb2309383855d4646652ba24c7d1664f55588b12ac589f5930d22e4a54144449bc4fa505110f6f1a1849cf6679643d8da2cbc6aa25d2315d49c1c3d923559445b92648d561ecab28d561aad))
(br 88
(k 6 8 0x22b3124667bc498b2448cca2de0e5590713d9892791903839f5930d103868f72468a8f6c72827f55955156918abaa965e2ad)
(br 81
(k 5 7 0x3c486a84216934b87526646c512ead09d4488aa82a79bd4218e2c9bd5aab)
(k 7 10 0x18f0f3c487b24ab18a9690d509e241d9225cf156886a0281a84c913d81bc56e4050d142358a12b5e24e889649330355cbc4792e25cf6678a14983c5173d99e9721e509e29356899a5c22507509334bc3c949339d8978bb244f531275120e641d3d4212e418f73b56bc56e1943262e7119ea10a14c63654e2e44495a36f192a246792e78ab40891667e67c95e2224a1a0c0d56f7)))))
(br 85
(k 7 11 0xda29c3480bcc96867cb53f3dd5a3c4a71105fa469d8092d3244bc8e1a4059e3f50d28def170bf509122b5490439ef35569b6024a498a474728e91d4448cca192719e87b48d7f49123ad926a38652b4bf7b9b61a45c50c8cf317e6d8a93d254ad4bc50a024a8959e95b2378bec11a9e9c431e6a9d8087186833e4a47e6b0121e8f9f71518e4b8fe49c355a99)
(br 95
(k 7 13 0xa114258c5c40456c44569430d9d87eac48aa84889378aab50d94856c550118e518774dd5b0d4ca4c24e1a4051516b97a8e99c35110e71721a455f6935692f45d428709487b8bccc3ea1a8bc8c864a52641c41e1b5348e0645c9951a7c83a2a1f5177e899808b12b622cf)
(k 7 13 0x1e28889986a4cf312f45d2e519e621b2f21aa34990d3f53d1fa78a8d3ec50f345cf614cfb0fb14e1a88ced170fe0fefb8abcd0e4459e22e87202cf518971157da1c4a5f6a326e445e212e36c35f6f749ab456a1a0930ee9f91c3424c9f3e8933295b157d89511549ab5e24951105260e7f499254c53e7d0839f53e0fe7d49c3592b1)))))))))))
(br 89
(br 125
(br 102
(br 121
(br 128
(k 6 9 0x27e9745c0db253f8a49fe76a09314953d8bc9c9886721c9fa5e3e0fe4bd8e461fc9716a50cfc4b9e64f150ce638b5284379924993c7b1725096b1512a1e46d56d050f1b)
(br 138
(k 7 11 0x20d4a328975aa044bd044b8ca5a92731c9738859195622c41fd5289a0c9424e8f24cb1a0ab425e922469749ec228c97a0ae42b27f9292347d274968231c9709b8d8c725e4f7113f518876392f5b2969fa4e14b2d49ede7fa4a8412651994fa2943d97a1954a37448975c843a8c8b0ca3ea5c224a51b9fd4331)
(k 7 10 0x2b51b14156c3c43d2a5055b2d22e112529fd13938898d89c8209fe9e951929e9413266a274972965a8987cc45457212744a268dd254210f4b89732962b903fd262ea19c8a0a567a13d3fc9c9e912c712e2a95b12a4b94252c7ccf0f0ce20ca1282654383d8652250f5b63c6e62fd)))
(br 139
(br 135
(k 7 14 0x13b4c427502465254f531529fc40a5c4088cad54a2633b125a0a636364a3c4651b4292d4d53149d1b44846525a0a6a98d8d2d274fe1fa9a99d2e5053d4b53151c4953126a96c66c61b4f193a9d1e6f07313d64a6a3c94d52e4c4c535535413fa8f633388c90ca7478a78da1ca3a164c54e23c4ea9cb64d432942a509d93a76a7338790df2d1354953178a74fe7b)
(br 141
(k 6 9 0x1471519f0d0952859e5399c4399ead10d4381bce68922c8753b24678c9262a5145524de3dc9d3d5394550444cc53d29d0f01)
(br 147
(k 7 12 0x9e98c2052a4e919509ec50a1c4c5194a93a75142275625152d495e2ad1494c4fd3e6c614ef1a8b242af391254a9575291f41526c6254408f6a1192a7a88a727aae9ed3b0116f3a8f121a78ac55a14b58cc6919be02970fd408ea14a8920602494871ec1664b0112d3fab5e2a3)
(k 6 10 0x2048f22aad09ebf503010f11638a9e281149435025890d4650e759c941141a7ac71508744d6392bc55a3c54b0de0c73943d8e02a3))))
(br 133
(br 99
(k 6 10 0x9ca1e64cc455e32898ea2768b648ad1d65b0d0871d662529622c55a0819f98ccf21d43150ad96a622843dc3ca2a9aad8cbc40f643cce4a4643dc968a14287294649ee6301)
(k 7 10 0x13b1d4cf2b88cbc433d4298c54ce4548c9194555a13d1980ccd0e8b050a63151e3573388acfc51e32465064555a80ccd0ea312d869e221c938c9574b4f93c515568f9232f107521e7f1506731915464eb579c9572af3380a5c1253c873969ed0e4b9014652528e4b844cdd4743cc4cf0f))
(br 145
(br 103
(k 5 5 0x40c8dcdc8da9c86a2a26e022028b0ea80a6e36c7)
(br 61
(k 7 10 0x11978ceca34cc51515a694d1430d9dc0c2322a30d0592bc06073b0952ca2b4d3fc9c9d88091364a2ca39f8c98d8518fe2dc04c993a9c8c875a38a6a77199c858c542547fa89630d3c55a46458a630d648a52553149e02c7)
(k 7 10 0x518ad404a78db1c7e8a72c693ac6324e4b0ab62a26d3118e53d8e034d21a505158090d455627528e49c1fa898da7e232852264ea70a72764e58c759fa5e02bd13b1d51625e664bc56a029711922b4d2f4b6679389da4e7f1479d8ea6781a3693)))
(br 151
(k 7 10 0x4c41bc938c8a108b5393f09f1b49d0f1964bf451d4233d022c4b0a621e48b58d1cea25ccf21c43a849cac55a585311273394f3b2668187f19e4e8da1d930d14625e662a287818cf21d3314e5e8a743c9e1a09743ccc5e94e24b514fd0f278c83394ecf1469382b4baa1112569bc4994ec927850db4bd2ceadae66354c9333a1e3701)
(k 6 10 0x89c9c2d93133c3c0ae7f4b43d91e3386723e728786a2626b2d0ceb1a5a8787cec898ad8a84492a6710ea0ab4256629bc0636cf))))))
(br 92
(br 128
(k 7 10 0x25e93a1c93a8c4d5fa7906da6897a5d7a25c5052e8710e4fa8ca228c10d1b26a6743c356a5348a93b88bf49bc34f28924e8a91ba684aa5c2047537a8d7a46c338f28dcbc25d472304ba16aa55caba2b373cc45fa48d2708b46d0e1bc8751cc61a9b0a3254fa7e9034cc5e89721c797ed2c9f97d99cbe762f45162e9195597bf64f19)
(br 134
(br 135
(k 5 6 0x971135099c5313e23d63192529c8a892e45c656317)
(br 79
(k 6 10 0x4dc9cc5c8ba5e9712f330c11e65228cb1918793065f03033d3e6e07fa5d3e2f1b0a39189aa928c935b88a3a3c5e961551474d8c9e56228453c6c5e9e420632448674db065f27)
(k 7 11 0x19e2850f590879d99e2262f1319e22c892228520440a85264ccb52666f26c8c936a143cbc97888a6c67d3e6e445294550e0de285272f938509fc8b10e37a8e2e44c4a92f4389b58ccc2850e4bc3c87ba58932ae5f1907997a6cff270a1948b19784d9e623030de04f5096298cbc99c2d1143a8e8e75)))
(br 126
(br 121
(k 6 8 0x10ea1142a924e2551333c3c49887455196781c543191954e8b08ca1eb624e670ca8ca1e3e28449cf643935409954ea31294c61e293274c62a297314ec2549da5e8160c9e3297)
(k 7 10 0x4455928c67c4c4465e33e269322e22f4f24f199792f45d4645ccf89a0440e22445192226597a2e87094c9d2a45c8aa1c97c0c919494662e4665f273f84a99c4485b52d338ccbd2e4cc58d278fa6719225469f129a99132ac588f29f065b0a3246622879d9351ec4d69e8cd2c8cac62f0f))
(br 138
(k 7 11 0x2062051145a1d13116b10de08199c2d1143a8c21c40a8cb13e88bc6d1322e2928745ceaa396ce41f5425a8674b888927a3d2cf246c7d25d6249c62c5c40d1c5aa322c5113c9f43caf5469f0f64f90b49d312c29893188a17594393117b1958a270f1414c50e8989758822ca3a78b13064f4908151a9e8994993c644396251cc4fa25ca0a628ca8d7af3)
(k 7 10 0x39a7cbd04f9b6ba0794ba7d7b0316253c338f2975ec3c51836a2446d0e67a54a791989a042a6878d91721d46759c94745c97aa69da5c33ca7a5c6d3e1044b952329126d0379fe721fce65490b4ba561f2d)))))
(br 82
(br 99
(br 121
(k 6 10 0x2247d98c3c5087d98c4c87935898652253d43c44c4e6225291cc41b69b271313287f50cee32fd2364664f010a15894f4391b4b64e2ac58a626513120a921751642a862715)
(k 7 10 0x47ccb1111e3dc648d8f6ab232254b198c2c22d6250892c4df24a4496533b227230958c8b0cb52989c2de240d1b13f8599f2d0f19f8f1458f140c78a067b3c83c9ccf196cee22ad15a44e4a2b53d7c88dcf4789032baa2bc676ad8880ce878cced237eb245190e28d3646d239e855c8e4f01))
(br 103
(k 6 9 0x78a228a9558c9e63c51580a2c3f8e61951579843a6c45cf60289c6c0f3110a2c662313338ad13f8cc050f03)
(br 100
(k 7 11 0x254429529890193cf4789fb1327a4f453cbe4e3ce271b10f0311e4a92f14733c3c8bc9d0e43d273c899a1ca78d9cc4066a948fd8c8c59e94d4f6624bc88a328781a364f4a695af10954d54556a7b0118a9ea020da87142b18cbf64e7f23640c9ecc6024f49ecec48d179ec6c2b50f03888329b453a2e2233b45d0e7d24aad78917162a722252d3325f3f8ca1c9e8a725e878cc4dfa8b)
(k 6 8 0xf14cc4a52d439119ec3c19e2303087bf43c94715a0821cf251ab5e21e421cf2ad80c9c1f30f2b682206ad88887a24282f944ab5e313))))
(br 137
(br 62
(br 99
(k 7 10 0x2e992f13e42729951c8c14f86a32832b6522751b7cb3c142752b4abb261a2b5e206560860a7e6750ce450ab62b0b24a3067a30432ac423c8b58ab4a09829915da7a3256a862a4e46488191c64224de91cc5faf3)
(br 83
(k 6 10 0xcf43c7ebcc4c54986b24678a346d063e61e0fe6f182652d4a08de304cafd0c187be5e61cc88ad47ca227e9e28b64cf4678cf2f50687822d02c12f420582fd7983db04284b17ea2d9319)
(k 7 10 0x3fbcc21ac9998fe8187f9395c569fa1468f1827f93c5c2647b3cd8243d2764899c2d7e223036799c5a838b249928e64a84b5338952062b6369315a3cd1b49a84fe15af1444418f156af54628449ab47895ac51e6434f14a90d5093324a7ea1b0346cf349b251687)))
(br 77
(k 7 11 0x103216798c14cd03a399c97a460f640865284ae7f79c9c2531549d038688b19e727995a40c8b64a1c0caa14388144491a844e8a186d1cea2224cb3ca083ccd542788f11b4789e622870feab5688daac3e41e68b1143ab4ab95643c3491bf592c7)
(br 86
(k 7 11 0x8b272b125219493ca6b2a11620419abcd4315055a09330f32ac9c2a8bb15093d866a196730d2364cca0c6cab2550be43ca2a968a39f28bc94a39f33d4b4aa46c94a7b150c711663cfe172dac92d45c2c86722ce23cca68af1085a8e7e13f2c912388f345034cfe1667cb58e22c33e4b3f1615553d9fcbe0611f4e5032a6ab2f33e3711)
(br 100
(k 6 10 0x4bc4aa22f10678798e45be443cce8da7a0e624f61339943389e53a256a2669fced8e1314aafca5a724bd1181995170d1195084999d3d143195488cbcd8e31432a8516fd)
(br 121
(k 5 8 0x31cc5017542c7112c5968c59ec542248ca62950ca4ee324d662a163825482448419ed058afd)
(k 7 11 0x146bd2ba4a44a5435d938b14a6063e5298ac348184b488cfd7b0b5189f89933ceccf08f28e7a4561b4763a0c254a346d8e112a921ab10bf3f91663a547e90231ca388b142fca3a169db1e1a7ea84ea0c7988c744a6444aa43798e31d7e9508bbf68231ca32a6221125fa55e2c510b788a3a9ec725e859274ce8ebf869177ea84cf3917a4f4bd788b12861a4f445ac28dc35f30f))))))
(br 152
(br 99
(k 6 10 0x146246995f9ec88a1c4b4969430d14315a390d91896a54a327622752222fd593c6162aca30c13dafe470122248d0b3e8891f4859569521e1ac9)
(k 7 10 0x79b3c9f22ab10f38d915589fd4709ea1b1b6494621a8accd575f99c42cf34cd165183fa7d013cc789f29ea1ac98da1c1d4c98690d7c90146464a3627cc960c365e17e9ec0427dfa5ec644f8bf809930d918324b1609fc37a8de72712742cab17a878082263e85af5e697))
(br 121
(k 5 7 0x4f44b90e5183fcf637010c13f8c14b94951c641fcb128d8315)
(br 145
(k 6 10 0xfd27a56c540b11e4fa9f2b62a17a60a7cc97ec6428ec2978bd3053e284b1568409e4a10573fac43987b338ab0aa7b3fb05930d0d2435559785e9326917a7d9e82649e28cf70d183151464baf6b301)
(k 7 11 0xb5c64ad146a10649fca3192795887b28d4260c341e45eb04938a96b24e1af910e182c98c8bf2c4a130458982c912d3d8bf33827cfec960be61b3b1554f5fa1273d80860b249e83edb43ed55fb018c84ce724fa844bac458af45097b010ce19d2909fdcd8343d244a67e573fb244fb061b2f))))))))
(br 133
(br 122
(br 153
(br 100
(k 7 11 0x15eae297138ba2c3391745afc1843da668e3060e23c998babc0f29b23c254f70f12626cf6bf3e82fc473dcec2b88e1ed7f294588b1628f1e28995e933081436755e531337b1c378c62552f334b12586f13237a5e4b0fa579849e97)
(br 120
(k 6 10 0x28c96c4c970ad4592e2b54687252254e6458ad518ab92ca34bb34274ce1ed0745c87a0287458614b946bf27255d178eb3c334ad8c8438f637ab6521ec449be5a0de43d64b12fc5fc4e3ac7)
(br 95
(k 7 11 0xc122c19d1657d1c5195f171554051657c1c142614392637b1c3799e51831c1d17578ce2046f14293638e412b011843e8eaa1498a123b014c91d51d624f16211675a38c12867224c92a6287878a118e4bac63a6510f429172270721d165184da8499578ad2558e7b)
(k 7 11 0x14708b1bea2ad4748ea5c19aaf838654bc8ca3a2e6788e98456a2c518ce6f438499164712f438ad899bd8e2274708f1ee8e51a1ccd0b1abb3d0619b3915758c7466aaf014bc6423266abe2e1bd174b8971626695e93119309ec6f638589827918266a8463962ac9431ed9a4b1254651d6392d6089a91baca859a6123a968cd8cae50f0f))))
(br 139
(k 7 11 0x4a49aa534b09766840a6a5ba8479a5c8ebc5460f6830af5082eabde2ad14221d2e57bcc2847357b26972d2022fca8a3a79a865a4b4459464c498d3d7f1d0cd98c05e222c4b4c27f2bc4c61a66995931b2320a945ac6a23344b94b578e751928a7ac4a1a9ebf20215e9d8cd2ca5aae55de2cd9a866c665a0c2b113231afc3289d3db36630f)
(br 146
(br 135
(k 7 9 0x17e66d1c53cbe258cd32895096b10decdaba5ca58be156950f6cd39881116499945f9ed5ec70a7d356266adc3067239952668ac99b472b34319a3047936d2c96534509631d0bf57d743cb34a3cb4c287)
(k 7 10 0xb720231cb7a590166c6450a3a20f3b80830902c79cafc588b1162615686395f3395f531859ac927221e022734b20232a5e4653c9cd2c5096214b6755e0260cee32294a89e4545631d18e2c4c2ad16e0f35f63b359303182308abce4f3518a125cc92722868e7989964d2d5e3cc4ee0e5bb26362fc6090250ce4ad142f308b508956087b40b258f2d))
(br 76
(k 6 10 0x15547494a3ac9101475391952f2302be63075fc6c9c883324a7ab6529884b8bf45cfc43c6c5fc0e3af126a5766227298afe3b0f1075f88e95abf4394617e439473f1e664d2d2e0c2bf3055e2fe1f2d)
(br 69
(k 7 11 0x27e4d50d8193187c8c2c64640c67856afca943cfde221c5093b5890f3187c745197e1d4ad32467cfe460ada58879fbc62617ea10b7989861f2d23a4eca58f3a2cd5398c91d066a0d6f190b12b56ebf162252615bb263629b3126b190a15f8204a9a8ced350b254cc5631d87939272879933128b2917e4b90e2956e2c4a354c75e34f)
(k 6 8 0x146b710e28d6ea116ebf16ec90c98e93b12e5fce633030c998843ce44b90ead326522ae6721c978ebc416eb18e852a1cb725e630f))))))
(br 102
(br 90
(br 128
(k 7 9 0x55eb32111b4dcc446d264eeca10ebf2b4388f29bacc944ee068d827a1c4dabcaba5e662335113759574acabaad0874d927559fc742052e16492a042be96f9b69434845795d3e50f3311943c0c9e26c52b3c9fa5c4086149abeaf45)
(br 120
(k 6 10 0xcf0ca8727e672ae24ccb1d23aad087be51250889529265e8a524d9331019547474d50e47443c3d4a0966910e579852719)
(br 124
(k 4 6 0x15709ca26a30d09724c613e9331931b43d1331)
(k 7 12 0x2064aa1087b8c64aca1e51479d650f5789fd35458cc841f4891c487a850e4989713f3ad1c33c3eb33112e4852641d422062251951a1cbd12da889326ca3909715666275a38379445192e811260caa34088946542830a2194894088733c8bc6c6795f575099e721bc44a8c2e4891c50e9b15799a5c25c87328812257aaba4c8190319ccaaba863a22a870619086150a4d5a26c4dd5757a4c90a5d930d))))
(br 146
(br 128
(k 7 10 0x2ca949d254bd0873cc3c2f63287a5c4e92a0e29d224958c84d0e240a74408e230a56aa276953cafc2ea8e13eb22554a5b49dd5d262431923657afd0f3d89b2470711637afd02a109722cbe45ce6116c725cf34d91b9d87b126ad2955ec9)
(k 7 10 0x15b2d2be9b83ea8f0741a3a1fd2f40d5aa110220d2a2071d50830c844987f3da855abf1624a6c24b51b98824cc35f90b24909622bd2d3cd2e4e490ab57e4b4485264babe1e0af2b31b33ce4584a994907252a9aca42ad08157c3c96bcd4315))
(br 139
(k 7 13 0x11b15a33ce50110e21d5f150ad86cb49995f1923214699c663a14aaf09d254dea35687f2bc2ea1ca52044ce3aa29e426273999be02f1080c6d164053346d46236a125443ab44e5030157afc4cc8694252abd16c9033ce50178a5a162569930d4069621a8cc74ad1191e56e37c048ca62ab90db6b2666970256af351422dc7b4e8a12254b4d8c8a580850a1c439cc4e9fc9a94a4e9352952aaf25e630f)
(br 153
(br 128
(k 6 9 0x17f551425557e4ede3211554b97e2949d225e2236871bc7b50cc42fca1326630d09cd557e6483d8de958cd1463919ab8c72fcf62fd0e2bcc730842a8c972ae7312e9b21cdf1d)
(br 134
(k 7 13 0x1578ca6ea109708b28e8e955f9d407d5b90eb15188b2526f548439852a28c955f8b717a7d4b857cdc8ca1c51a5c4eeab0750a0c5195e126615f8b14b8839ec930fa872329b88725e9e899bd42ad05887127694995528b5b845aa43da855e27657a4c9b12a1bd428b6392911637d5d2ec9)
(k 7 11 0x21eb9021d1637ab6c2a10978792d20e8343d433110f326c243c4ab2662f90528df2983a1e1944398e6129e6f8e889cb40c34f908610f68b8e8610f621cca8b0f622d6e43830c1cde7396d555a1f44494c9692e45993451164ba1e25d929598bc41f5425897a2a4b13a84592eb12867211631cde4d69f71568c72de1e21d391464b8b7458872dce755276a2ab50f0b721c97b58a333c61abc75e319)))
(br 69
(k 7 10 0x2a56e4b93919e832b54228450ab57e2c56913f338ae6164c345f9230cf9ca533750825d6233d433908751ab6331523a474c99893f19e5ba0c5ba071d8c92147494d155af1242988484c256afc20cad9691d81a8450a628186190b261a2471d17e5099321809214a51d25a8e85b96652ad0a19ca3a64cc4908ad8ec05e35d)
(k 7 10 0x21f3127e438ad3265228e7b2f50f32662f128e37843a54a3af68b1917127f218c851d0679a844bc3e631508733d4228caf25cea2c4309029523633e4655632a1418bf25c4fe4221ccf9ca52a156890c0c57c6d930d))))))
(br 92
(br 90
(k 7 11 0x2a44392f0f2361961e28e322a51b10f0f10f0312187a5c28d2f57aac744452f4394f8b94d4b68e0fb197994d4c61e48444ca39695987cc63b1504ce32a34863b01113486668185715e51c5c3f95e8ec1c1bc88d2c37ccc88c0c9e24298ab3478aa1cea12e25e8da634b43a6e030d)
(k 7 11 0x43450c748ec54284978ec8c51cfa25e3a79c642a4b71e422c795ba5e3a1423cc7424d6e508b74b9f62b0f2328082dd4657c350f13743873232a35bc744da0f0150858cdc58c64588b0ab2b743c3c869198e91d5ec052f3311d8a88ecce324765a4750155847633014b825cdb214c45ecd498c561f17))
(br 87
(br 95
(br 76
(k 7 10 0x2b5253c49094b46e4b01242204c91863609e9312c614a81ecfac960c3445463c34ea454f1568f164c4c1f58e4351521a8ad1cea3c43ec561e1c45ea560201e9ecca304fb0d64cc4435014090d40526404d24c4f1406b71d)
(br 90
(k 6 8 0xa5919405e29d25c4d92ebd10719d113e95a184789945669643cad4766b1550a1c21c9723b073ea021855a93)
(k 7 10 0x10d4545093a4c52af10a2d2e0e97202266935689c9350eb5986925434ba87508a2933988ca870d2a29174ce62bd4a98423a5d43812cca874a94544438a4c43945639ed5a8b10f32662143393252192840af418642ad3043d9021ed92a18688725d4b21f2521f5d8887b21c2e9454750264c5c438a3a84f74f788464f149ab44d84958f59438a343c6740a862a7d)))
(br 137
(k 7 10 0x22abd2463ce5a1332363a84319262231914a175423a9197995b4b43ad4496228e95731e1a2be45c571ee970d99933264b531d0745e5ac905aa2ebd418a118f198e9922530715c8718e43a2ca5a46992d44a52da5c5d5af1)
(br 144
(k 7 11 0x1851520c439233e92d48d322467d0575290e8b07d98a3a9963a84464ba19532498c5496229710f438ad4588121ea514aad8b8a50f6ad2658ef108bc74ca5690d23aa507b86a3aa10a13d94523c973cab4c24351d15d51542475455698492c44fa4cb2480a3246501a2899989318688ec0430a3a7d1074992e4cc344cab592b5)
(br 165
(br 152
(k 5 8 0xf14c8f125d7a952323cc40623074b8997890d1748cb1d422f51941d6a87)
(k 7 12 0x4b52528e2855a305930d0c192c045aa4b11132a7a2ef117a52c645095a284b586a0225aad788a118418543352963214a56c94b588a1c86a224061e435015087d296322f5e2951115e88cce4f3404ad2727995abd4b9391473e95b154054212abd404458a3af4a58bab5e205788ab5920bd8c95b170ad88a0279142222bd8ca0256a1d6b45))
(k 6 9 0x21a8095a8cad4a29192b63af121e265e24b53711d2471540b1cb509963bc5460ad638f341d2f2d0ca56c3c8e98a1f49956bc432ad50f59)))))
(br 137
(br 99
(k 7 10 0x41cad8a9bc3e8459bd5b1910d2b51d4c9392b51d8ac8c12d88ab516183151154455b2d92aac52d2d32896ce51d132ad8a81d61a4563a994d8aa88b2b6970d0ada58ad8cc54fabf045ab4306967d14b2d9284dc3666c912d6480fa995fcc5198e81e47188a1cab25a9917e11e4aca47d1468737ccd5af1)
(br 81
(k 7 11 0x15a870b70a5a050e5bb062a7d19e2b52d4384dcb5195ba844352d4662e22299c6443486a24969115ec6506465e656d2d0eb509cc35154ca2e155464c199a7e7d5bafc988bdaa8672f67221d399693114f5baaf198e852c5c99a1d5af1)
(k 7 11 0xfa5b856cb50e2fc1f56ec917e56d748390eb5888a12fc60a1a41e62b5043ce4fa2d55b198a8ad15b2d10e2b56f1d78856c642b50e20c0c34537906ad5bbc44750da3889464ad8b81e2ada5a6d6ec916e3e883474c9b484984996ead8aa1a7d30afe668b)))
(br 142
(br 77
(br 95
(k 7 11 0x146990b551885107378b15b93c1bcce5bbc498c55173f10a7883c5153ecc50da793741d6a92c6c5b88722a4eadd160f7470f14e97ab75186494ca31626497ab74b833946a120286a658f332224b92524a99639334956f03)
(k 6 10 0x4b4b50ada796af1088b1c45b3e467890143486c459225d6b210c93c6362de06325161928b1315b993334bac49692d4566e19eb731e461bc63c8d377896a4942dcbd98cccb54b52ea3))
(br 67
(br 95
(k 6 9 0x2e9f48aa1eb521e81a645a91b40d427f132c70a2cfde28a8b7819352b29a8baa167865456228b0b799845cfca78b79fc0c962d48aa2c928675a856d0d170f0b59f925a1c0e2297)
(k 7 13 0x4cc2631550898875329125095aa35acfc5096b1b0bd4b96a22507508976295b2d0b3858a0c97baa8e662cf332729fa4a99ac6071909f9174f9884655a5e98b4f2a3252d6230f0ca2848998a022666518e459f499a8e3212e819376392c575165ac443c84ba6f3363a8d5af1))
(k 6 11 0x13140507099638918e678b1c8b956b7202a497516ad15a5098b4f20e5088b9fc78a2d5a2af338c83c516b70fe28516cfa7ac45b96a225010655b98f192b5e2a3)))
(br 82
(br 157
(k 7 11 0x32443a5b0f25a55933879332432564b1c2dd1615d40d16ad55845d761e22d2524ac764896b256b1120616f1b45d338c9178788ba2c46e2e7f649252756b0118a53d0716b19aa89488b90b14a6cc51987862cb5922748ba434d8091711e43888a42792c56e8b0226228b9691999b1d5af1)
(k 7 10 0x13325aa325a4467e242f119f199983eade375518ef31425a8909474d78c0499a369683c6ba7d1114acb58ec90ce8b87b22d192244955d4b52a736394f232b15b83e85096a7d3087d88d7430d34576228ccb50f0f))
(k 7 12 0x5f8a15ba8c4557ec711128c8b43850a8c8b5b88f28c88a2a5eadd2e2fc8692d8aa858e2dc8acdd2317af117ab517a2dcbd9fa5c4c9154467e31cb78d90d21a5ec5666bf33ce446c995584a91325264868931bd3a25d7b335f92309d92c6c28e464357f335084cd2d332376d0878daf56a18e7d0a35ba74bd78c048a8ab8dbcc9f897998f13e58eb6831c8b88a565a0572dd173f31c6392f330a963c6e1ac9))))))))
(br 141
(br 139
(br 122
(br 100
(k 7 12 0x27c4f84a9335b559ccaf09e98d2a27b0f20d3e1bc9527cd6224a1559fc52ca9b4929308cd12aa99ea2c988a518299a48a13f4cda8860d253112b519e994113272e8a8c9c94a5a86d2d0e06f52ce75321b274a8869fa7f0fa8b5882934b43a4e7f22c4cabc4c501529324052a7312aa99e84a94257a1c8922d9aa7)
(br 120
(k 5 8 0x7f4cc998fead0cda4a3afd242928b4d2d5150e6a336630f242928b712a4c93abf3366301)
(k 7 12 0x334ad3cca6c047994f27d722a4a35b89f2526f2059b2d14e484b127b013f860c9c5b982732a65aab23a0c3212c4a8a52a15684acf498a7b2380afc809334952d14b92cd41446526a79428b9399533da892d287352b6ab8a5aaead9054e2965a0c141a5499294ca0ff5756cf33d908bf0a728899328a5264e6106b754cf4608a95b9425f98450b36630f)))
(br 102
(br 128
(k 7 12 0x4f498895928379eca7292a52551227c872dc6f56bc421d1253885067b5a0e814f8850b30710e538a733a254ab50814de8a2549bd160e21d232944de8a6f56a8410e284f685123399466f99840c9c39a7cb715e7b15e87ad8abac693a8c4aa2d9ebf15e254e64f51621c8910ea127a5686744a7c339254f4e645a568222c950872dc6f39a254ec9)
(k 7 11 0x28412aa792856cb464c960ef102fd3e7992764a86922830f3267afd022cdf2d7884fa241bca544ad4bf11254d2ac998be42b498a557e0cb3927c28cde4fcc4538815195a0fa814fd456a05b429129f0814bd5b4f95b49044d6c954f95b510ba27c6799d0237ce54213e45d5c4592a27b3144a9d930d))
(br 92
(k 7 11 0x4f5012544767a405129f1fa8684bcf3a4bf4ca2431d4060ea104a9134b4f61a226024f47ea2280a24fe3cd0145aac43a2243c83a7c1d5132f21e2053f3d8688ea1a8908751826ea5976d6814f9560bb0752cf602b5)
(br 87
(k 7 10 0x652b44392b3d101436967910d2ea84569314a88715a4ec84a320e9562bc48690d328a5a7e0e5691113f0d4067ab50f9a49073e64a15b255160221e1a40511908a910ea5079206829f2667ac91324d48890d9aa542e830d059221b279aa850ebf)
(br 82
(k 7 11 0x2b4a0a24feab3242b4febca4ef123a3c464a85fa2848aab5f3490f10ff4b485f325062c3c44512c97ecf4242f18789d1132d7c8b53c4c983cc44ee962acb53265e23b21064b145d3f99f4b83843cf278942515927f28d5a0594587f22d9eab0b23e912b51273fa821124a9fc8b53b267b01)
(k 6 9 0x284559936f1925597f270a99ec3c2d5923253218480b25426709e90f53b253e4b5155048103f53b25427f065648b543cc99ea2c5a9e2a3))))))
(br 90
(br 121
(k 7 9 0xcd07d2964e898cd5682f4ada0c4e4af927a5791915f3d5c89d2b4a4a8315147252921267921d5f3d9389ea9c55d27519279ed045c90e30cde3a33c4f8429bd4626c9357c9ca09234de7a48d574dd366722a5dc2e9f337a0a1d9b01)
(br 103
(k 7 10 0x10d889f28721a7cc9c53829d12cd7c99c8390706750c34f96684990291c3486c45729f10e1217ca1c9366ab424a9ebc64e14f230bd4399b378689319b23282296631583c7419d2657d533791d0fa4491d4ecb33d5291d14e43a0e8ecf5721024996c53a2c18c43d4cde5286749c743c91228d0249be419c42a8e4e8389ea144994a8953c8d9b01)
(br 85
(k 6 10 0xa52764fae41e4a521a80ae4ff271125ca9c868ad4349ec063a224ad7c90d112f923b012b67613e569930d1128c8711e4859e95b019789f17280a94e64f4ad2e51687)
(br 145
(k 7 10 0x1fc7ca2a0faaf3357a9f14a5790d5c8f94059a9317e52880ce4f14555e2773d6695c4c81fe029b5e866abc9799a67499194f4f927b01454336023eaf53f270bd15f2115ebf4993d48466af53f070fa27d7253480ced4a2e480852c067b3b2f4ba51840512bd1212861a2149da2602930fa1425b42a7d9aa7)
(br 151
(k 7 15 0x86a02b92fc3361a2e44ed12cd80a9c22ab92728aa6c2ae9b80b34ce5382d82f6025933a4c66a9e4e9f27a8a88ecdc5193154d36508a128d022f6220bd9cddd27499d440a229f2b49e94ec9869134c43393e64c3466ab5f222a53a2c529724de3a7f22a4566e6707f5fa968a97a4654e4553da0c9e0287)
(br 157
(k 7 12 0x103262544bd29d0264c344f6825e94f01029c9b80c9eb214e8343cad9a9015286695b41112a764be423b014f51fa097a0e68353c44a8937988a79093d40de224e819e221e6f3d14ecd2fe0217f0d20678cf49ec062226d2144c4dafc51602cd7ca4c819715453114f2186829ee655e6f3d13656a0ecd2fe024049b90f3d1729309b5ec7c528735ca9e221f50d41cad10e3ca6cbf2021e55aa2b35f29f)
(k 5 7 0x24e53c34539362fd0e504bf93c049ec1c538bd938868b943e7aa70793eaf50f11)))))))
(br 83
(br 100
(br 102
(k 7 13 0x14258d5549293019188b24c80a8289308a1246952244f91251a9d7c978a51f489256474d1ea3e9423d52b29116448458ce39914c74a8a92256e2553e0fd434dac70e252abc7aa1a8091930a7a8b49cec12b3d9d90d404529430fa99162855e87)
(br 87
(k 6 8 0x242a92e6284a941a9687a1c499320a9368fa9390c8c24c50a0c8b898a91faa12e9013f49ec3d0ef3)
(br 122
(k 7 10 0x2a489a2445a541e23cd2393a54fe184f145a944bc36bcd8e12af327cfe48c3d8b15bcec1867af3459f4558ab9d90f3f4a4cf5e629ea99bd4b2ae5e1f465185168710e558872a455be529a989ea264acd54b9d85593e9591837a96874ed2313dbcaae5e73)
(k 7 11 0x79b042de7679a2c2a6761fb1912a3e8cb3d458a122c6290f86aa63a871e2888f3969019e8873c63a27afd2429ec044f6027ea22732224f5497ed2e760f337a96225568724688a0295938951fc3fc9d8e4044388ec04fd559cc4f6020f643cedfb4b3c516a5))))
(br 120
(k 7 11 0x252cd23a529eaab21e224a14063a44c44c754a18c43d01a9a1c274d2ab13e3f55341ca5ea2f4a50e29d1f28966adc4063a4059acf24e8e84aaf55e28cb121f4f1467310f404d651b15ea23afd0f51124acf4e657c3c3995e28495af92767849e7a8527a955ec059b23)
(br 85
(k 7 11 0x45bcc50c748e93d3e61e0959887f50a42c779887255410a2a0cf42ca4f1980a9444850602893f886c3cf312f4f68301428808a579a1cb145ae44861e2248b2741e9b5e64bc348db238089d2548720250ae6721fe4e2267ebcc7ea03231358990e2dc872e6764c4a9a7691cf69f0f428b92849ea42509828318250a7c2146d1749591c04e6f5)
(br 80
(br 145
(k 6 8 0x40480a6293bf4202a33dabc1e6a32c5fa41e1ab9085338e64a4949cd462bd821746529a949e6855cbd47ea329c8fd25f0d8e83b20e734f89524c6f27e1e13f3b33c4a93b8cd7e02cd)
(k 7 10 0xf516e831ea66a7c2a53b4bdfa41c41c4deb1d040d3d5e3f54a7abcc7a9060b949e5efd0e6cd4f8b949cafa7643a9af50decd8092d1729394d7ac045794a5cbf5e7191357aa3a5c91d33443a26b7a988719a9f23260ade762bca506f63bd47eae5e70f))
(k 7 10 0x2dcaf294871823e6a621e76304306764cc84b191843cc458b1c8995e4c69e43b05e6f5050501449853d9d901a986991b344396e798a91e69d57888a2d4a163231025496221cb10c28160bcdea3f4f510d3f6aa0b230cec2bec6bd80c8d9b19)))))
(br 146
(br 121
(k 6 11 0xab43c47cf67c93d282cd80b242f464b3603372266687f5584f55e2bd9b0164c9c294af21e0223a870a98c992af22aa5101485138c8af9f59253e1ef510f7a84ab2602cd498a53359ec7)
(br 145
(k 7 11 0x3c50d04a9b49d2f57f0121a28c4e97b3d80c744750f29707788c92b5f24ee02a50bf868bd4545fa4e0243498ab23fc0480a4d8e1e33d2fc9f15278a4e0eaf03d926af27a7f648651ed7e22c4594665162935bbd4454bd4f89d28c2a512611018ca06325528b5b826d5e378bd4fc1c788bd80adc57e02c799880cecbd0b630916b704dd7e02c74984358e83a84f11e250c059ecd)
(br 124
(k 7 11 0x499822b5e24d49f15a4d98e935f9212bcc72fc294c21fcfa9f2965f8c13e8a51013c9f64e284a9294c28764cec5194a3c4c98983e93a56afc60952c97aadc63901938ad5289d7a85e93b3932449d421fe82295e2ad89aac90a8a559e24057e24e56afe26cf)
(k 7 12 0x41c5285fa4cc92960e43e624e50f12652ab4c913a54ade2621ccf2dd0f16e67c1d9af12322b483a7c50adde21035885578ab53d04f9e562549424ab3592f52265f99a9983294264ce4cd588c9142bf336620afa9c3ea240c5b8b755c3dea3349eaac9e89366b246785ea1c9b818276ab5357ce64ec38912bd142cf66afe020fe57d562ad6f0f17e66c043353e2fd0e21d560c2935b850912cd67c0de31d))))
(br 153
(br 145
(br 99
(k 5 8 0x1154047ca1a22b1d80a6c54a2a435013dabc193317c890d55514eccf868af26d6357e02cd)
(k 7 11 0xcf13eb919ecd0ce9b04cb24648f29f4dabc788bf80842a7d9233d4a0e69f7a97226c6f33c39a7d9a27c6493e9b57c1c9c84e97abf286024f50d6493143428d425ec063a554ad4750f09b8ea77015282a4ce3990d40546a15c817a7d4f9014e8649f536730b1c65fa4761a136bd80a8c4190d5699226d3b80a2d9ab7))
(br 151
(k 6 9 0x10d18ef50ad438f5869fa334f580c641fa809f24f4391326c39b356e19a9310e3d6266f63b248e9392731d868c721e020ab9ce02b7202c766880a1c86a024046543b1deabf)
(br 157
(k 7 11 0x31dea868fd8ca843e50d6384299b074f8fd10b0141c31d9a4c90141cc730a0d0e21a80b356ec919e15a64a2c834388ca2d6ef1042be50e14258bd430b3421a6114acd7ca1d8e10d89a7a8533478a0244e3260919669848994a5ca2d6f0f045b360e41dea4345bc063abf)
(k 7 14 0x11d1925fa1e404bf17b0f8ea1c4d8c9564e6578f12bd0f66c1c2e5fa18a3c4a1186625cbf42e4a35097e64c343355a4d97f018e8a321e26d9313146cd7c8a344c64b34629722fe6226c26de23357e5980a1b1d13144de28cca6d619b072625ca1efd1e2649013c4c966be42fdfa3343990e4dbc44dafe023250f86c76a6b71137c8fd21b1d5f8cd475e2cf))))
(br 160
(br 62
(br 120
(k 7 12 0x4c48749c98c1c578fe1fcbf2b93d2fc7ea3a889119ecdc9e97f27253074f8fd475111928ea233d43cec4f8af334ae45531404818992f6033d93890d3412a9357cf60f2313e8e90749c9ec749bb3602cf)
(br 100
(k 6 11 0x474a6a3a2dc873cd4b21442c9e7a09579cf59b0113149ccda6be42054962a0221caf44ccd2de44ccd2bd27278c859183492067afd)
(br 95
(k 6 10 0xb70b7286a71d23a97a47032aa56a3b1124619b23878cd4f8b12863afd04a9264fb1531a284fcc5fa2b62a2b59af9)
(k 7 11 0x79b0483af451a945b9e7130fd40646cd0f34a9262dd4a8987f8e87ea028ca4c40502956693d1014f54a89bf51d1014f90149b34f30f1e63ce328388abcd1d23249d3656cbc43926679e633e46cd8089f4bcf32dc8e879c55031e727639013cd9a811e61e7271e6c78ca0e957e848d5a79a2680c5489bf5f2a1))))
(br 76
(k 7 11 0x49c3c3f542f3032cf5fac922aad1422fe023f501ad8a1406071d1f28a8b6d253d7e83cdfaa122aad8987ea863a474f915627d7e24d42fd9885f9923c87355cf4648fd91cc432463aae7a518cf2ac9f157235fc76029b1314a84abf542284c92fc2fe629580abc2032f2bd920ad7ca031f21e6491d1b6029363850957012b59ea5)
(br 69
(k 7 14 0xf30af1922b55e3f501668cd5cced264853d2e55679cdc2fd5e5c82fd26af2e647070a1799264d8932968aaad4a0a1649f280a4c50bcd9ac72268e972334ad0cd7c8cd7eb2466c065e0c97ea84c5465010c954cf4b91728095a1e3779ec467623a5caac5ca8480a7ac979a1c4755a2b5361314f5128cc3c97a7b01156adab54a2249e9f2ad23256c059a5cadc2863a2848ec054a405721d4f306750c059acf)
(br 92
(k 3 5 0x10723a24eab9e99b01)
(br 102
(k 7 8 0x2c4a921e3c67a43e32890c243dfa0c3317889198632950952470378879525f2ad19e2b68caab2314f63bcdfaa109b528338e6a54484998439a244d9e55a1932f3cc63a4f234a84990f2f48c8eb3c4dbcd4301)
(br 82
(k 6 10 0x4a48708749cfeab05252727438939fd572f09e8d68764a4613d7eb24475124aa7b012b556c711d43c9ec04adad8ad203318fadc4753d80880aad5acf)
(k 7 11 0xb12a454a2443dfa3f63243e7a9512f0adc658ef37ea844f478db482a28aa55ab42a512152932ad5a29e8397efd27e9b8cf2ae4f0150c74649e62dd5a2248ca547c8f37ea843e4a91e59267ab41e55a5ec064e0519d5faa116260896b255295192324f3609528998854a243cab4988a97e8a380a863a9b)))))))
(br 167
(br 76
(k 7 10 0x49c64a1c3cd2337956c714a325e62be4657083439562bd3e15e9f919e641c83cf41ed0e83bd45463a94a7afd10e48d5f0d649ac2424f6482b50e8b5f84d9e6c95792d192508a198bf51525e918a18e9216492387c358e9321a19d7e3e497a4648e3b0d509e2cf)
(br 62
(br 100
(k 7 10 0x8ea7a8725e90a524ee1aa123a4ee1a48cf39ea6c839233ce4e2dd165791d4650d4f58e9313b4389b5b87eca5e627b11222611fa465297a93b86ac494a85264f0fd9484f936b725293978b718e939d9293e4a689326ca194bf5e75716e3ccae0c25099c4ab1caf3588b20eaf0fd79b1d267b)
(br 120
(k 5 7 0x284812947ea7b11107948671fe769f1150f2bd4fc8c22aa5246cd4fa3acf)
(br 80
(k 7 10 0x3d4fd22a569654553f0d0fd4566e2b6b787c747a85fa7dfa87ca4879492765265f194c5297ea2af323a465294c5fa57c5798e7533e1a5262b2309327ca9a1d7e2728a8aef31e68724d8e18487d4d6e44d9ef9)
(k 7 11 0x93126b710e5bc445e852adcc7334bdaac8c0f558a4d8ef316e2dede3f827b1d262dc5b99a5ea7c4299a933cc3c3d9533043faf488cec97a550e1f33b48c7ad6d3e058c74fe56a768723a878eac74987ca6c3d53a518f94d9ac2c49e935b8f927c4e9631d2b59ebf))))
(br 103
(k 3 4 0x7cb347890d50c74f3)
(br 121
(k 5 7 0x1ea66b25370b9558f92dafd4554212b3d3e4fd64a1c969298ca1e7c885335fa2862ac7)
(br 91
(k 6 9 0x4bd1d4a45f9e22a5922961f3b21e8ac8c9d8c90c986c647a972c12ae476f111789562ac7abc63a3c51156a1e0caf526d935b15a2c4ab162c97a8c966886aad7293)
(k 7 10 0x2fca120487a951105294261444fec908eae4c750856a1cc75f857d0f27a1c11d9ac764a4c668f54de3a56895284ad5f84f648b91ea9bc74ad1ea3a95abf23a7a90352886cf59ac949cbc63a2a3d83259ac749c8c5c87cc3c5cc74ad21a21ef54367ac923a6491d56c450e474a509342bd58eab))))))
(k 7 11 0x10163a948a9354c5fa86a3aa124e47480a958e33c7e84993e1a8ea2ac750c8c7e9138688398f231239ec9c24e46af80891cc50d24e5790f018e8872ae9f20e9307b3389383c8deabf08712a9f98a024c489a632909f80c74499564d53ef55f99ef113d83857cf44d98e5790f1d808a498a4be031d0fa52cf5fa027a4d8e9b23a87868af41c1ed7e55d3e6726a3c6523da1deac9))))))))
(br 121
(br 135
(br 122
(br 85
(k 7 10 0x7f0b148442cf4ff170a9951a59826f3f94b18a36d1d16872aea09621944cd058245c36d05729712e428f210b47458458f2a12c64ac70553050a48cd6272988a13066a2e642852e8529827f22cca25c8b25ac103fd8e7a4864e89a74d210f3148443b04daa7)
(br 69
(k 7 11 0x638fc0c928479a0a4c7fa1a1c0f2c12852a2ba54c9562908929e50f471266390731c7e3248ca5b4f2435da3897159a094264919484f379192a943cec638a73d863d1c609428ba9c9645d2550463d3c51d8f133787ecc4aec843589964c950f4b)
(br 157
(k 6 10 0x19c8707b98b1c8389f33893b250e15943a84951213ca4d8e1ac4b4bd0432443b04ce10f411fa3eb052e9918e6087f0d6c7508a910e7f6489312d2ea7)
(br 165
(k 7 10 0x13a4cab6af03e8da871425d57a9c24a8ba859a232a705da895f25649fc1ed5e478de22ea0d6d2e0cd8395f2509557c5cfe5b0de13b311424ec94314df271424f5354ec5cfe30450a754e0a13fb050e49c3c9824b21d2e6b)
(k 6 11 0x4e531264324979887925e7b1727a44c879ca9c21d826387f21d9227cc73c91f48d2f4107d29c2ea1e72818fd10a57c757215f4145d9a2644299b173c84c532871523f95ea76498e7b)))))
(br 124
(k 7 9 0x22c62a7a22e62fd0f245ab445682aaa623244c94ec19e9f422d5a4d58a22f219e8c727ac998a94839136292144d27568459e43264245c8b38ab43c8b645a567a0c33b2834b25cc920ea198abc25a104f257a56820f741568612251715e4e9f662cd)
(br 126
(k 7 13 0x4c5828c94237992a727298a32c726a0d6c558464cf464c648ca2e8214258c64c58ea1c116c945e3208b50b1e62a514244ca092f3d9d9134653d45abc94a6214244cc40f26f4acf6828bb3410e6549843a2e9e09cc4cca8ca854e4a539273194f62eb9)
(k 7 12 0x2942c6c6a794f43ae48398e5393f2534f43c4c31d5a8ca6245ca75c856c4c3eae4a0a2ecd5086390f1329424d4e4392eb912e9e94153c9798b34d75b0b52667a5689928445a9cfa52816cfe7914e528f25a94313143315789f0a145a1c28516a7262975c93f2821fe4a79142ad82da84feaf66d2c6298e4f4ad458c58e8968f27f22c50b1d4a14e29f1d1b50e8b17a36890962388f33d8ea5d72ab))))
(br 129
(br 122
(k 7 10 0x4751f24e484a7c9c9488b1fe83075088ed049ca6a4f6423f682c14bc8c0ab4389b4bd063e2a2546ba7d0613f8978fab41fe0ecd92b2448c8352e764587ea843cab4c114652cf24ed8e2c59248d273f5827d12e91a2e8212e63cec9dc9e4b19)
(br 138
(k 5 8 0x4ba9e2ac8ea5e8229e7d25e91a9f3d13fa0c756ab918e26d3f20e25f4b43a2d6acd)
(k 7 10 0x50455993251821e592b51195a83f99f0792855c94b593a9491919a095d232908f24652349cd73d5aae431c4bae49b9184bcec55c9c93a8e3208b8392eb920e4ba6c49d3fa0a1d6b1d0c74dd4192826c9fa77073f917256488b1074f51721067cee0f2520e10687a0c756acd026e03238e8a52e487276919f4183274dd0632fd)))
(br 126
(br 139
(k 6 9 0x9cc8c9cc6516af08ca7a7a94a7f55c9c5085b64821d721fd9aa1518c149c9eb3497a7a326529689d3064e43bd52f4b)
(br 140
(k 7 10 0x2bc24d23508a164b1c44d2363a2c2474b4b8458a1324fb1310e89bd58e18f23578870f260a6c48d4264897609f4af93d045c85cc8d462464ed0664c4c55a969da4689a958e277131172357850d2ca59924bceca0aae4ea7)
(k 7 9 0x137370979f94193c8c29e4664c7c314328f2336833d1414f64f0191c5411687294f56383e9fc9395ea70ca98b1e465048b0894f68224731529417ab1d562ae5389b93abc668fa9aa5a5067a143417ab1d9313)))
(br 138
(br 85
(k 4 6 0x21c2d53652c9c16b274d8795ca5c4b54ac7)
(br 90
(k 7 12 0x3351d9fa47013054627e3cd044fe03234b4b19460fabd4b87f91b064e47c8c92f2744c4b90193c8d5e9b11348d5e48ca0c1e7e8b0a310e8b3e94a25e83a9e89a2d7228c41e5a9709721e0209725d8d4f83a268b668cd5142bc8c12e2ea3c1c43c4c51cae899458b850933478387f9396d5f4b)
(k 6 8 0x3348e8795c8815047966c0457936262892b59b2d14b8389b296261032514a40a2d9a31c306932715a26e3a49cad26d9b0191a8483831d4a57d2c305254da5e4e2bcc712f63a2e2719)))
(br 128
(br 147
(br 85
(k 6 8 0x2825aa6ca08c12762e3049d53bd4a512523ab54d847e8279305ea28289214795ca5c509194943cd05ea4954ac7)
(br 90
(k 6 8 0x10e24d9a970cd4b9ac578970ada0abd9a5b03f8f2cd0feaf2d8a5334d74b0fa6691f277214766e33507476822f4c1242af07d9eb26320bd3f95f3d07f57c76469b)
(k 7 11 0x172669ac53a833b26c5c8fa92a96505371911d66925838cd569364849d2b4cd476465052547632a10a09f4af334fe3348715a52d3d7a8fa4959a97097668a12655e5b9d85b28219a7f15aaf92d2cf615ead12e44a467d083a5caf92b3536c9)))
(k 6 10 0x2d5070b91164db356a4f448c8bb267acd22e53ae6969714b5aa3213c7b26ca791a8c5162e12ea5c5d3b8c8b541d1722ecd6489716a45b344f1ec22c7ba5a9e46af23252e0e15f1d33646c7))
(br 124
(k 7 11 0x57d2c6698e254cd0b53fd2d5f2310e2d59a3d4cd6383d8b53fd2d5f2109b334f591925136a5cb5422427d29c3fa5a0fe9b294f252d5f2564890a97255ac9c52c25e972d7a810290bd52f4b6692d1ea246284baf596d2d5e0d65096a64d2c64923324fe52aae4f170568ad9eb255e27a56b258e1255aa6c292b54dc8c6483f95f255ad2c6083fab49d63aae4f13)
(k 7 12 0x33cc71415683dabd1713a57a9e46a1282ab08b90e53a854614ea1036d2c8b53b255e52c32696a719a8b14e45aad8f2d0b615e4ca6e464648cd1c4ea5b29a5891a6c53d2d9214ec12822144e9fd4ec755c9c8993652d5e2527f14ea0a5e4e29c66a2c6688b1ee96af116c7045c968156466c8e963367624a8148d36979693d2472907f4bea2a0c9431e7654453b1c6689635a5c51d172ea46afa5cb59307)))))))
(br 129
(br 145
(br 102
(br 69
(k 6 8 0x15c4a4574f73ba399c32850cecf70713b0ea6583b3c2a682404ad5f89ec7452c041747b24e76ad788b4a6c7aaa592b7)
(br 90
(k 4 4 0x13f4d95c26cfe404f307)
(br 146
(k 6 8 0xcf31cb704ed2d3fbb8c7a79ec5b893638fe24cb7338939f85b8f6f14ecec5186f0ce3fa7e0e0f2c924d8e1124086f24cf2f10933cb256e9b)
(k 7 10 0x5b96d3e24cb716e9f3d9e43594f0f24ec9cf60f24ec9c4ec1c80912b74d8519ac93927949194057a7b12f28e4e284ce2256e9ba09bc808a39f89da4c9f16e9b3c837a6c4f6028c9ed3a41c6707919d3e9b0ce2758e7ba78809ea3d6d63d501a69fa5525e26d6e7909f9d8bd4d99e827d))))
(br 122
(br 160
(k 7 11 0x55cbc33cce3f94660c9c4ed3e4bcb9499569709b3f93b2c69b3381fd264fcec4f8de9b276cf3c8a3a028eb3d1626c9f60c1c508de338674b9461cc4bcecab0fa9b608b12e47310655a945f962569923aa6d16b7)
(k 7 11 0x649fc3f86f51c9c4f8ff071461d4ad32516b71163152e137075f88392f4b1829b3783244db052f2f5589d91d405170713a55c9d9e26c8913a930c1a59361f4759da2d6e4f1161fc8b5f93b19c3aa2d2e22cc13792725d56474339174767826e7e608c145c956e6509d93a0e41c83d3d253f858cec51c956e7b))
(br 92
(k 6 9 0x27c49a842de7627cb75ea5c5b85bc654f0f707508b713b4a4d69f13ebd4b9f441d2950956678ab5b9292dcab4ba2c41e764bd564b845c1d9e304839e53eb5)
(br 82
(k 7 10 0x19e6713e0ce9f2b4a8c059f070931fe0e264cf338ad324f6c70831e4fa20279928ad404b1202569012b9e516b729a7ea2207b63ab4c98c8ad3f45596b3d80c9c1ac63a8c6393e51a68c72de760f64d9e4a34c88390735cec4bd425b8b183a2d9e10197c9c484f60f32597b1c9293d45add571d)
(k 7 11 0x94956c12328089d30666bd1fa4f60213e64d661a990649e58e30486a02bd378f64f9f42ac37af6024f87964ad4518ce2c60e102a32c4ab4b883cec7b2ac3ca7c9764880c9c24e77072ad7e1ecab17e51827a4cf299638b10b14f676142a33a8bf5eccc5597b411621d4ab3c875102bd51c956f1d)))))
(br 151
(br 85
(k 7 13 0x21c5ccdc89832832c455a878e9eac911daa9019b91329425c7f9f8892a6a2445013c832a1d171d24ef564c9415d8e528977aa64888fd3248aab62622aad4054a5c89707993a9a47d826f17290a2deb4111d5c88ec9489a3aad23ab98889712764a1c3aae61a23a9b27aa5089868799eae602b5)
(br 100
(k 7 11 0x94a1e1a21e3a16986adc86a1e267a887474404ad43a96228b10d44d1db488793889a3a878888ea27330f54752e19b61379114def63d697832590d4752744490a1a9291d446a22d26f264ce49492c04f5434f37b49a6c808a0afe4e1f4b522c6b8889724a5a9fc4b8c133ccd3e22c4760286a6d6e31457e3b0115f9295157e3af508b5fabe9bc344d8bf25cfa08b569fb3752c45273b)
(br 90
(k 7 10 0x2b4608a092d0e49a6c21ccf5cd2c9d88b669369b89f15a4fb36970d10d12667ae4ea43460ae53e21c9b56c44668cf08ad2d9a8ea1d1626e16c8b5fb349f0529fc8b83b3c278d641cad45a1e764ec93b0458c96a59119da1c3c97e9ba4d3701)
(k 7 12 0x499154f94180b3440516b90872599a21d110fb1d03f8e72580b34928609f48e8b633a66aa4946695b21a0bd6762dc4551156a1c222ad19ea143c74678cf1325095a872deaa16eada0bd419d9e202a12b50e2b56ecd45880cec8092c8ec4440666b7142428f2132a0bd5829f0f24e82860325203413f8a12749963a4d36bf))))
(br 142
(br 85
(k 7 10 0x9398e7b12e8f050a14a91e68eb70978fa4e0b73ca94879f93f1625e8b7529e4c3250b1214792764e4b8329e43d8f29b63a649087913b219392e11115b410cac93ca7f4328e59c78a8288ad7479fa3d0eb51722e51e4b8b927a5fd0c90d1c504f1a3c4c548f134921505724843c541449e4a09754b3b5b93f127430b928367a18c93dcec3d856c4593471265be862825495a939d8ad0cb41a3add0e8b)
(br 157
(br 95
(k 7 10 0x45a045a9425d26ab592c459371109b3e9164cb24399073c93a13a991367d33a7c2d4639f4b64587e2ee43a5c6692e4f90f27298a09f48095186a6426e02b514143a2e0e9310e13c7f22e0e49ca1a1e6a27c8b27622cf09b4e84e96c5e93a9b3e89a87149ab409e7d49936b10cf446321a56d78a7516b7)
(br 135
(k 7 12 0x23c47c1c4599c971322a24e93c8f3eb1c5a8f23d6422e56266a7c3c98e31cfa4c96a4f45ad1e862d44b96a93838c72a30720e67358c71f41e58e64a64f60655cd0c9ec1d168712e2329e8b679498cd2b63dc4d3d9987abc414b417ac8421c5da0cf43c5417a9419eac516b7)
(br 75
(k 6 9 0x324458bd3c9625aae42d5729f14190845a6c45ae562b70671165e88b58c1c5051699ade3219c59e66b77886122c80c859287)
(k 7 14 0x5b44c4f8cd4987b439843359e8b0ce4f851d325894a22d9a676783295a8b11647438264cecf638328cd16d5a8b5bbc44f845c1d9e11d0eb519a3353e24c9b22d6e1118c95a8b43b248389f1ea22d9ab718e8886718e7b30a1d920c76788b5bc4c528294cecf31c45adcfab10ad2a4a16396a871625096a2942c6aea0add16cd8c88f0cd2959e6731c478f6638ce8719a2c4cd45adde283))))
(k 7 11 0x78d444c9e49d16a1ed929b19244de231e1e1bd36056ad4f1326be87a1d169327e0cf1399841a1d133242f62643bc6d6193474941eebf334d89319249ccc7894164d1c9f899afe2644c89afcea12ef112ec915abf43dad16b704996cfa13a669ecde5a8508b74e932669ede25f8872d4f110e5bafd16cf)))
(br 136
(br 92
(k 6 8 0xf294cf5199da5c5b8871419dadd2e29f0f5051955a2c87a021d486ced262033d0eb0d5589d9e53e13f2149d9eb5)
(k 7 11 0x5aaac80a4a5acec494b55588310ec9087cf64221c4f506cf2de328b16e2b5e20b745c05562b55d64c94ae8839ead676a514a24c4eb3cb73e94721c45a4ab778845a1c2b49345adc16cfacf5f8ad494568ad52a2d564950d055d1d0e8319e43ab56a0609f4b517e8b9da1c22d0da3aac92add9313))
(br 157
(br 146
(k 5 6 0xc1284c93340c2ad27ecd64bd4838cf4e9393267ef1)
(k 7 12 0x1e264bd4aa87d21d930d13d458aaa929ea2de2079499f5593242e6aa2e54264a2e1b5d155325ea555493d5e25545b99a5cc3c4d9ea10f3f66b261a33cbd334f50cf2e6eb0d1064ba1e64bf424ca52dcf220caa1063db367e609847a99a7e8b916250b361a8b8cccc1f67a2942dca58783eac43e942cd64c65fa4e4aaa7293294508ad45adc106b17e8a11851366b25eb41))
(br 103
(k 6 10 0x15af50ad66893a675508741d262856f417aafc49d3e2dc4fdea938a1899ec89a4eab568ab22c1ec9d89cce8f19092a7d9a11f4feeea3a0c99a7deaf1)
(k 7 10 0x2d7131929b19a7a8c93c6268b078c9cf60facd1eac94da7c2664e13221d17478992703ca7b473791741495eaab0789928b1e22c5929b66836cfc568c93ec7c8fc95ea1564d9e49d0f13c9825598450992325367d1ea57d7e16b41d1e321f452ab50d878b10ca3e8e30d648cd21e9d15f998734e68ead78a2e26b7)))))))
(br 137
(br 135
(br 85
(k 7 10 0x8f07f1e4c19296a273470f13d68f4345a1c4c9474588b43b1c57d164747889d7ca94b9a182db247ab04b93d87f3047aabe8b47a9c9288fa848912d509124ec944ea9ce62b490854c75e221582f50897885e53a948eae516b7)
(br 91
(k 7 12 0x1e4c1274509264a54f5b14ea08f94a66629496a842865aa715a448f250a74e67b1197e813386a1542671e49d10d50b04fa1eaa11cd4f3b01935b9ecc6be2b75f8e886d6c8c95b568a51f4adab4b93d9275f948f93c4349727514a5cca6464e4a917254841c85ea691fa29deac10794cdfb190f5348a58cbc6768b)
(br 145
(k 6 11 0x45b1c6741c0bd9ea748b839bc9388b28eaf1167f838579eac12c244a0e7a9721f4b93d582a12524c57af11523d5822655e45b254e7b)
(k 7 12 0x27b2127b31063d0d3945c7445ca45a91622eae262f9252f1838b9334af25a428c95796c64a2d4e11e83ccc3e88391e7da094e5b20e33a2d8e19c538c1999ec4c456e72989e31da1a2c3d917770ca194d64351e3045299c7a94a4a91e4b3e87c99432a3d3250d16c7061579162ba45bc6528ec1d0f3b))))
(br 100
(br 87
(k 7 14 0x869866683132bf0f621a9e95a7b7c93d4b60f4b132998f1458b54d8b8866aae53c86be96c3499be4fd18e83bc6769310710d94c9d360a166a9d1621b4b1fa52e1b274c8f1132a741c3f50d4cb1c4c8994dc9d272313247883d2ca5a2d0f17)
(br 99
(k 7 12 0x11626d7e4cd4b132a0a66bf9da1c21a994d83ea5a1f67e5b17f339d8cd12966cbc164711950e3e99abf0674a47566c8d16932960fd308671fac13ea84d648d361239ca963e59a78ab516b71fa4b5ea224a94b4c11e64a1e4a0bf5321cd4e4344654afd1399792f968791b51d78bd516ab)
(k 7 10 0x45c9b14e7b10e53aac5b8a72dcfa4bca5953114395f4ed9a4bd237a897a1cad8cd1f526b72725299a438a555a9dfa086d7d4e932760c29e9bcbf97a1c294cdb58cd2586743c5ca58712c59a2bea5994ad54865224c51627d7e8a919aad7cade668b)))
(br 86
(br 120
(k 7 10 0x2673b18eb71265bc441413dc952da5852cb667170935798f2326645932668930935798f233e863c8c45adcab8a8af07d4990e1e54a7f2541e58eab92be4498c75596e11657d1c55b1cb78e82ae832710749c993dabcb79183fd2c56d4b3dabc14b57d1c94a8a96d6cf655c9c1ed4621c226d66f45cce2ef5)
(br 85
(k 5 8 0x4742d53648d412d5f2142979bdea1e52d0997aa74e72709922e5a22df24b496d0496a2deac7)
(k 7 12 0x21e96af31c5ba2c33cc7116b730866ccd62f525e4bc49b361a0ad9bd4663b3cb77a88b13645ca41ee2e63837a6aa30dec76796ef58c81ee4f1708b9fc573dabc83946cf2dc1367d2648b869f2c791a8441ca3678af9d892a2e7f19e8ba8c41d2648c3d64f3552d32af3d88b9ec57a4c9c92f8aa228707521d2699add16bf09d95f074992741d9e12d52d4290c34f94450eb5)))
(br 142
(br 99
(k 6 9 0x1f4a72a49d22c7a8833f6324348cbf646a113b498835ba46f1025a850e0b73b16250a2d2625efd2470d3c532bf09b5098a50632869411424ed5c9693aa704b5096278a2deaab)
(k 7 11 0x464b516ef114e5bc8c3da0e1e33b438b10ea9d5bafc21cb97eaac5a8b78c9e210e3dc5cb75fccc5b8cf06fadaddea5a88ba842859f3316e45caf906b799bf63226e462b699c5c55eb699add7e45c988a2d7e3226d5b7aadde2a30fd5e88cc5d4241d6a1eb17788930999ed424cc5d7e41e46af))
(br 65
(k 7 12 0xf145c8b88bbd63278ccc3c62e91abc538a32be2e31d9e2f55731d6e2bc5198ecf2d87a8bd66c8c872731727e968f51f582b7050ca4bd5390d3c450ce62eaf3dd2c2fc52e0e8709fc1cb69307d297177894b3f6327b57853b3491a32789f43e932871ea1624ea3d078cb3c54942b763cec31e462c43e92366a8c66aa47a83e99b558ca956e8b05bbd58eab)
(br 58
(br 156
(k 7 12 0x4bd171366f0de8bc642be2f4b1272bdea31dfb2324aa5a4610f2f45c8bd2e1ab50cf15e51c5cb615ea1146579f422f4b57a64f61fca3099add466395e7d2465798e992d5360cd1f526c72762669597a228745c4e92643666b745afc4d9727a85a9332d274c1398b94584c916fd43445bd58eab)
(k 7 11 0xaf4543e893a6d2307f6790f4b5a8c7274cd07b5798a0f74b92c9d155fbe4a084e95650c9e5226c7b2ac66cce322469d11748cfa4e822c7e338f69566afc4eaae42f51564a51149c2ae5321117444f65bd2d7e2d43d9562be535d16a50c540f6af286c74c9165ac86470d))
(k 7 10 0x45c4d9bc8bbf437bd41bd177ec647cad4252b745cdef1057a9d17265fa0f6678fd4cc9dea5a91729cb7132c778c8c63a664587e9ea99919292668b5b8874cd5707d78a5a4ce82c72de761424c9ed9ebf)))))))
(br 87
(br 61
(br 95
(k 5 8 0xad24e83916a12f6434f51ea98c069624f01348fd3d43392764c3501609171fa4c51d80b1eb699)
(br 100
(k 6 10 0x809273d61a990a53c8a547441ccaf51ad333d14231d1652c9b137271370731cfa2854e2b660c04ad9830d4cc8421a7d4d926458a731c9b22d524054a4350149c86a9c53c1d42cd)
(k 7 11 0x8b18e93274a5893bd582404ad63a6483a2e2329d6392128ccd53a0c4f9110f5a5c5d0756845d3b4b49e0205b83a64a70f34b0ad4064ea35e8a50a345ab4808809e55a99638a507d838f587838a9d1780a7487a0e22e2ead66bc4869ea29c26cfb279090d07d7ac05460ba41cfb21202a35c88095d2724a51519406670710145906a72969c8f58794b80c5d9aa1)))
(br 79
(br 77
(k 6 8 0xb533c9c335fa2f5e2998a11e4cd8a833b249907d1e602b593dac6496a7893352c5ac9cf1a0866ad57b07)
(br 53
(k 7 11 0x4347ea1b4f1925a9e33d3d43e4fda783ea2f11266a5a4f019e9273f63245deb410f2335424f5195a84c9e47d4b8a7c5c5a8fa4cc9e971505ac369e1f4790fa80ad4f19e8b58caf41a9014c53d4369612a3e9073d25a2567a3ed2e8249d331333c96a78d2d7b07)
(k 6 8 0x12a66a0f4120c33819a6141ccc93839e43c86714d2a47d9a12699a560e0a63c60e950614ab357a12756d0c5328c494f14a9452e4f25ec1e965b)))
(br 73
(k 7 11 0x80c9cd629cb73b16a324b55392e8b26c43d27b08951e43c92a6696c6b9d8b54d99c538505fa80a1e5b9d87ac050f0995f8cd64b1d174304594f197e8bd14e3244ab1d16fd888c92d4cd1325719aa70b5264af2717e324bf4cb1e036b04cb24b52c6f14d8789e493afc419275f90f78a567707)
(k 6 10 0x12aa51ea93a047aa6499ac641c25cf13360f633584ca54cd2dcec4a9324b87e21a80c9c12e6b878264d64ad0602f5a187aa4278c044b932c9838504a77ac05474b))))
(br 122
(br 135
(br 85
(k 6 8 0x45d04369e27b3fc5c314f21943c983410c132c5e869708b2e4c13da9c1eca71cd3a12e45ae64222d7eb7)
(br 61
(k 7 10 0x29cb724e142789fc39afe2e304c9254b113acd538fd09d6697e735bd6c4596e13a73539075341e53b173fd2c668675f8c95389d16c5897e8b5b89d0e645afca74a89399cb7116243392da9d820b9aec1c2759a3349564a9cba8da78c5cff3b)
(k 7 9 0x11709ec5ce6b704ca5ca70992dc1cde25c4e9cd6f4b0cea189729d2645ca08b10fecd53c1d3e25cb1a5a4e9cca094e5b0a72d8909f52ec15bcec83907378a797e58d34909824c53d14b41adc5c78a425f9622e49d192a760ced6e8b)))
(br 147
(k 7 12 0x9f242ad32428cf6183651bc95a092f1829728e6633c9f474c95382d956c98bbf43f8ce2c42655650c863a1cc7b29d3e07f33542909ed5a25c7f0b12d87f55a9c3f9ed930d2763d95d5253212afd17e51c768216cab538970fe4bd0c274b63599c16e96a319a2fca59fca3609ee2f010c14ed3e678c95382dac63ea969dd04a73f82c53f3b26d2f07)
(br 153
(k 7 10 0x10d45c1ec37d54ea1ed5a1ee030711d405424189dc0497c34669627b45d92a722e29e1a5547583b3c435068ea0258e2ea32764da5e27d4623a64a9e1a06f51a5f4129e020639d93d33b249d947018b837d2c809263053f3b26e0e97)
(k 7 9 0x10d19f0121ab70a0bf4a08fe53bc6031719214f2d868c915b2183939282c97e8315326f2ac2054e2ac8ba0bf60297282459414b851c7451a0c66b254e083162c945adc8e8b764a5c4b850b350612a5899a8b64a9e1a142a70aececf619e9b4ed6e33c5092a66ced4e8b132a093b53a5e033f))))
(br 102
(br 135
(k 7 10 0x24c6714e8bd0c274e6b71333c8b0c365a404988a79ebc53a7b03fc960e5ba7e20e6f20e9f2dc3f9ecf24f5310de0c707538f70124e14e7b3989f2dc4f64ea72dbc53b4b03ca5d264f893338a731cf60fa971173599c27489359cc4b93a5b5b863a4c2d8a783a7c8b98e0cea1539ed2a50c930b629cb583a7c50879262f18b9ecff3b)
(br 128
(br 147
(k 6 10 0x2764dad48a9e49d0ce27c9d28c5ea5cd617a6f2d53617ebd147173d90499a2e6486f45d2e1469b5a9d4519921fd42204539fd6a12f1708926d7ab50859da9cce12b17282cf3c8a745d3a5b)
(k 7 10 0x1fc379773da9c5e8631d5172f4de4ed3e970bd24ab74d84b96a9b5196316e2dd9e9b1258ccec4ba762dd367545cfc5b94e9f8b729d3ab1936454bd52c27e0e2745b5bcec1e49d5ba6d2e20e7b24c49a5c27ec99d93b49a9cb195f1d5360b3199dadd173319e29495274f62836307b4c4a24653d29ec75f0e675142cf458455265b1175f2827508b50b3d36c7))
(br 134
(br 69
(k 6 9 0x54aaab70a7589195092acf19e5b8b72fc67ad68e7516b9f8cf262a89d6671d0f612f3f498b15bab43392e538a79993b638a793bafa7ea712ac73d89fa96a907d9eac56ec9)
(k 7 9 0x29c53cb42f4a796a5c2dd3609756a3a9b51cfc5b8835384d9072de772d1e52f3311750917648a124c35a7c9b5a8a119e4fad5463253b1931723abd4bc9c2aa7b418b12863a26c7b56829e76930fa5887d4d9124c5214a9ed92c7))
(k 7 12 0x9f07d1fd36458f6ad1271e67a928ad14e9596b2449e6225c99a4ec99e822e6693cc4638c99389f2b4c999cf40e2c9484f14a88b1bd5527b210fe9ebc55a32499a56632d838584e2ad8abe49caaa20c78a7cc99e8a74cca5a668b9892728c4ccf219d075527e24e6f29d1733ce4283274fd4e25e671d0b13693f54b2445c759c8589433f0972c54154cce3a0ca3d96ea964a2e32fd))))
(br 92
(br 135
(k 7 10 0xde5ac9c284f622c8955c5c8ba7c45cab90962a705e9e526215212544058a795585ea4cce22eab0f29fa1a5c30676558ab9093d0ce399162826b14d2f3b1828894b4861b4f3c89d99c8b13dad8ca9758adc3c8b10fe959d897254508de4bac51707)
(br 128
(k 7 9 0x5597a41e76970b78a93626d4626d2e2549096e979dcfc41d1d126a5af45ea6c9e89f29a0e214794856f3b4bccc3055627cab26d6a3047920ea109f3593614f2f55ad4fe2d54627d1709b33af4609413caad2f27)
(k 7 12 0x23b270b7519165596a22a9712f3312d1e57a25f1941c9b509561e4a35ac9d3e146a725c29d164ecbd4bccc3c8bd284b533c9e3b0d1335e853a2f195083c907509fca305ecee66974f933266972668b03cccd2e45ac414f1950a8e3afd)))
(br 82
(br 99
(k 7 9 0x49cf3111e307050957197ec74465fa1e53b23a93878a56767b83b242dd1632422499569e4495e2953d87b27a929e47ea55570f10f28d21a6850a55fa9e8791428a9e28b0f13ca6c90aae3a0f27b33c2754e1fa8ea7a79a0aae4f01)
(k 7 14 0x11d0ba2dcf22dd362323f52aa72de7701119325fa2b60e4ec9d9e2b780ccc67883474475e3015ba8c16b074059e16a9f1f2ad0f645df24f5fac90a7558b5678fd4f62f013f89f33cb551c9c49c4c5014f49f9d91618b3d558f71708b2d677073f8891fc55a2c2acfe2ad16c5538731ac284d639cec484b1988799da2c448ad2767945aad6f0f))
(br 147
(br 90
(k 6 9 0x12f28c56c546497e339310f2c9979470d17e13f212fcce2644baac1ac9f24ccebd9783eaf5470117a1e5261011fcf3412f53f07)
(k 7 10 0x2ab1d8cbf50713e569821ee3a64c3412e952fca35ec04569318888ec65fa4760e14644af45f9471d80d04988c9788b130440a84c97e860afc4be8ea10ce3c982c9868c91833b12ebd33e023251145501142609930d7c9f480a1a33cc1838cf4341d4de67c054623a2bc1c8e95a1cc7964c3451897c74b597cf260c058e99))
(k 7 10 0x4046482d582ab80a5c3260e050add47473261a16ea320e112bd3056e9780ccc4467225a90c359216e8b0a350895649f45fa42126bf2adfa78a6602c70fd5ba0e22aa097ab74b8bf33c4057a9723e67add46146b716e97050a8d6e2f52f0d0ad17aa35b828cea2057ab74bc06662b4a11012430d3f5427d22c4861a10a45afca30e64cc9e485e27980a658f1d)))))))))))))
(br 95
(br 125
(br 77
(br 128
(br 147
(k 6 9 0x4c4f9498c18c860b244fe068786cbc24e363051b8a96b21c7c9e4c186bfc264bd4e4de4d53d0bd336929ec54e20ce3fc34cd648bd1573d4d53b23)
(k 7 12 0x877ec651b10397a568dc450b09dcccce5392e7bc8c858a32a72b3de2228e2a54cc72a71109f1bc9328d4f2f8d83f4ce5392e63ccc22ca69cebe63c6c09d2569b5f8dbde4731099c6424d4f1b97863cce1614612e7b99897cc636a704aa9cf6c73de46cd18e8a863c344598222c46b04c625c873cc56664cc19d6faaa9c91b1e36ff))
(br 100
(k 7 12 0x89a17311310abc4e62919e33d8da07110899793d91a224bd2389889305238cbf49382ad4d98a4a9d33636f91233047f8671fec150b1e6608b1cd4e63cc453a46cd8da061f297a467f0ff9893b2adf246c6791a443f87f4ca6631c7319c7f20b064f0d)
(br 79
(k 6 9 0x4bc3fe5f0d2467fc542627f9cd4f1b40c2364bd1b60a9ce625e435ff33232244c1869199cc8c6090d91c0ccf2721a48c9ccc622f7)
(br 72
(br 134
(k 7 11 0xbd25e919337fae45e95615747988939d8c77f964918a731cf789a4e4cd277f8a30cf3349c55b1cf7a3914938f74996c5384cccebd9392703fc6d8f2355d8c11599a8cce4cd2e2ac48d337fa8d8e2267b28def0b)
(br 138
(k 6 9 0x2ac7f837a8e1618eab44cc442ccf3e8da66963224639c57b250ce458ab63a8440c8122d1a7e90b33d9a14d0323681aacda1fe6725d7ab9)
(k 7 10 0x3fc3de527fc4c3de630b2aa31e16236a711b7f956c72c63d92655c9e26f90939799e06f93cc449cb7bde63559187324ccf02acda4cce5ef2389bf43d9233e556679127f90317aafbdcf19283d94ea325a4b57a9714f1b0f646d56c705895c4ad7e2612b4757e46f79887baf42b92333dee2f52f2d2464bc4b9ef235e8f75591367bf57311)))
(br 149
(k 6 9 0x3dc7ea2a4c622c719e444cd222ff518b11fea13da5c1ff1b22c918f97fa8d4e0cd51c2cab3fd8e7b96431cf7918c73dc7bb36163e428d7b19445fe67)
(br 156
(br 51
(k 7 10 0x1f28ab04509f23362a99182509313c4f94c899132c115f4fd8ea18ac2c226625ca2244c6343498be54222691b1d274cd82226f926315063aaf1398c3532ff1727f8a9c6c284c18accc8cc8e9a1333e9334ab0498a1a495313c52a991eea1859ec319473fd115c9131353fe666340d4287)
(k 7 10 0xc72741ee463dc3db1e1625dfea32167ca2a25dfe232ff78a22b5091c9cfe458cf48c88a47317b92eb11ee48cff4b88749c86bdcb23fc89be515435022ad0b48c8aa1aff63a84116878a83f9168719eabbde1ab9))
(k 6 9 0x1270e691bf449ccd9792791c64988c73dce646491ca47bcc50a0a3316687b8b5284cf4d18e8793c341fb31639230e64350b317bc444588b33842cff33a858e1426f3fc63c2d4715)))))))
(br 102
(br 81
(br 127
(k 6 9 0x1ee9b191224cd2791c344ce464cc3dc6e9b010f1568b1c9e1a2930d46e02f9086972810f64c8c6a19c84586349a855a07bb8c4d2248c31cce0315)
(k 7 11 0x44c4064e4651329b27448752f50d4b893c3456c4df32f09d9391b44c284ad8aa3218e5f53e034d3d85ea26a70915e9324053aa6c9c434ea43522568bd12b4d80b1cdf2322a5adf215a526031b91843502752b440c04c653d131e296a275725b271017ec6cf71716313f8ac4c8999e8e07531a9f2f25b774ba2e2024b5334fcf64cc4c8eb474fcde5f09937c4d8f0b))
(br 73
(br 86
(k 7 11 0x113494226e3190aba5d0343c91c9cc65dd2742c93c8c1174d8ca4b3b9fc049786d25d0b9f88da9d2726693a5e460fea12370167c347fa16504da285419ac544551345a1e1e24310db5a265b93838d5636f9)
(k 7 10 0x8c88128f31868f98789fcbe02b5236246fd236f927e458cf8dc543e6e297c35223f519434878878dbe5921ee22e7e7b13f4b9172f25e49e467fc6e02a724a7ea2a8691587891c35920f73da5f77246979be02a1))
(br 86
(k 7 10 0x8ca168b9f26f22e22a7cc4c46df32337896a36f943429c55fe9922a4ee661e2f789a2e45453c6d1321a29e2b337f93914d8acfc455194058f330ff53c6cf7919ec46e0227f3340e328691b7c90b2865050199bfe2a87)
(k 7 10 0x434ea48e021c532b5101319154650167846646465ff2b13b919ff0109591b24f61fe64ccd0ea70135330b898cf2655f3f6461ec85a471522e91bf65619f1519e7ea1a42e2a8726691917899ed221333790e3dcc5230869ee46fd64821e16455ff3319f0319e3dcc7408c73dcde4ccf73dc8e02a1))))
(br 92
(br 81
(br 128
(k 6 8 0xab27e27f35918ff8aaf485a467fd342f48dd365e53646859ff7524e085b1af4a7d36468583ac344b94f4d2628aaf5ff33)
(br 126
(k 6 8 0x48d170a692b393d99c2f52612e93c8d173d9170def755a44358794a89125e91cc5113e89ac8d17445129f)
(k 7 12 0x9f90ba2ab48d9237baf43fcb685cb42467fa8e8bd24ea45d020c13a9234912659091a4a7c3fd17b6a04fa22491222489655a1f48520458cbe915ec542667b7f9273dc8aa9b170ce4c5ef473a8a3c8cc11ee4ba4c4a517609ec939eeab4883da5242d170df23a8a4491c455a25d171822049311260d1e9229a55151a69e4c199c9c98bdd3f0d)))
(br 85
(k 7 14 0x56c36b3cada1c1fa86974ad1b5224050aa714745d224c61a2629ad8e020db478a9012c69191897d654710136a1b2360c9ca3aa64d62e88c3c368434b34911a6d9389cd25114050d11a6d8d9fc8aa2291a26273134550e22297926918ad4be26a722291c5e361b61e8b24643c0c0db3191887a37291318dc8dfa4b53142c39916b5ca61a0fe225171326233d31389ce22f7)
(br 73
(k 7 11 0x25a948851ce622f62b0f1fe15b15388ada6c9c4590f46e2a40d1b6788b21f155883f8911fe7e8d9171556a1c4292f43c9199f1b398fd45433cff8dd2421d137e87b33e1a3fe2b3345a9c86a22858fd29b019190d445124351167bdc17c714f9010fa9f0fa38ab4a64a443666cf1239390b87af4f62671927615e0711080ccd164ce5a404ad9fc365e97)
(br 126
(k 6 8 0x10344c31a27171ee3dc8c48d133d92f4450ea721e48ac446d0f3de8651d2f99a0614e4bccd0315da2bde469f)
(br 134
(k 6 11 0x11b25e3de8e2c487cc66a4bd0288d0c97887858819dccc4392f22294ced9f0314743a2e3de17130cf4b8899ed4e4be6629e3681c8c25c34a5ea755e66ff)
(k 7 10 0x40d3e27d1a48d5b5f21648c43a2e9733e6a21d1727ca7a691153448e67355690f40c998f791d34db011337f86f18e2e2164cdfe8d1f50e246cf3fd0f4052e45c89c8c1ec8098e66ff53899d1cb1c5c4686d12f33a7c8c2c26399bfd3e45ca7a27230874bc2c29e3699bfd5b15))))))
(br 127
(br 81
(br 72
(k 7 10 0x4c53d8b93d89a16f90798bc04224ad3165a4c637110f6608c79196b1e491d8e4e24c89a2e7b159aaac72307b6392f0b96c3451d7a21a9e9e429d263dc4ee248d1ba28c54c50d21a62a7c55c77899ed8315)
(br 52
(k 6 10 0x304a6bc4aa98af91e22f63288886d7c869e34d07d7c8c186a6672670999885e8954ecc5e28885ebc6324c499896cc53339869d4ad099b193a3149ea66362f49d7884bc63d36470d14e63c6e6701)
(k 7 10 0x23260c5531101999334fc8c2332b13b014085358298c34a290160c56666318e50e9a26260c34286e260c543061a514c18ad366629aa1254ad539ec4e84ec9d1ba694e1e52e931578ba268d85e87b40d36322631b88850d8c264ea4fd44c1123a898244e6333869131424c8ce44c4ca666360ce42668b318633cab43ca7e2a7d)))
(br 69
(k 7 13 0xad4541a582489422455a44de214256c4c1336f9cc8e2ac70f922e53bc44d55b15a18c729e2629cc713e4895b1515f5398f01918ad4051521c89a9d271b010f555387b21c8563c6e0205a9d68e29d933106963c8e1a0fab50a6d251a868faa11d4a3a7c5390d50a4421d6a14e43a350d50c0410ec729831a9c9731c1c4799a8b287a2ab62b33)
(k 5 8 0x5acb45a9e49d14e4e96a3e55a89880a84f31b0809e62a4645565a3cc364e97)))
(br 137
(br 72
(br 81
(k 7 10 0x24e49e8e538fd7bc8c3e5154a58f0b24e1325ebf5ee182aba4f4721a7e9e2f78b86745c4292d21539889e2f7859ec29d277c8f791a1622b5713b2710d4c97b3f1fa869e2f7a3a4c42e2e22b4742d8e2243d9bdeeab)
(br 85
(k 7 11 0x1ee49c0c45542454f9568609f36325f1b40e1a7f0f13e53a6083e54f5f33e3626af987a061830d3c41ec4eb3d2a2cc45ee7315a8b8afc6d4e28a733f43250b9cc3436bc5ee81a2c8da8e439031f31b37885a2248d0b7cce5153c51627f0d3c5153e48a9f28728e8b29851d163c9834327625b3188d5ce6c7)
(k 7 10 0x639ef230ce63c2c7e9e2819f28a9313e676444f91f298bc456c5616870f14a87ea1af70ba8745d42216671e2f721d17569ec3f50d22d0e40ccf3b90d7b83fa367b9943f916435ee7d5888199e771f267a1c4fc8933e2278bdd5a43c97a2cf746d4e93)))
(br 62
(k 7 11 0x50b24ad31d1722e19cf745d421927ebdd17539ec5383c5f2814e86750878be5151f3115689d1f2a113f3e67278a9d928713a22c88bdc4ece56a3e61e4e4f11fa4ea842d92345ac5921f2f11ef1110397a367b9fc7ca747888dca53b4bd4e7b8f94550e8b56a4c4a4998583786f63c2c7bc5c1331585a463dd26304f716c9fa663c5ef0b3dd1cea45c6f22e4fc78bde167b142888f978a4d5aa3)
(k 7 10 0x8a9f30f19256a1e730cf3e515569fc1f29d93a1e43c78962ad15a878ad8da06593f93f0f9509547c9e49d0ff1b63aaca08b17e94742de214e3c55b113d82c52a50ce478c3c275e286b266215b4709fa86723c4a11433956c2e2a09d2b68f254545091556b1c97c6c143319dc3df28b)))
(br 73
(k 6 10 0x15198c34a1c542d9468a8a8ad6a196ca386be47c8f986cec7e889809f21fc56a5c1b481143039f96cc986cbc7ea028a87346e1b23)
(k 7 11 0x16b0bd80860d862a104998d675868fd4053b230609f29d8b8275e3171f30db58fd455010d63ac347ca029d91a7c91a2e7b12f45c7ea1a8ad1c86b244d4f726a79292fd8bd8ce646d0108dc34dec721a4050da49fc1b5fa0dafd80a2a46cc9869ce461ac3de463de2e6f2461bc6b8ba754621ac120286c8e06ab)))))))
(br 129
(br 69
(br 127
(br 75
(k 7 10 0xf52e4256327a91d242f5568fd444429031d5cd542b456ae62a2dc58bd442e2278ab440a82b98ed0c8aa224656a2172123290bc485927115682e4ad8accccf15588c2d6e7d22a8e8f54651d45447666fd33a8427b2f4ed3e48d264ed9e2b51d2e48ea26661214455a265932f19c50eeeb5ade170d)
(br 91
(k 7 10 0x2b4c129a678c133e220cd2e491a0ab62b431417a94d3f456c45194488ca4285bd5821eaa32327aa759e59232232fd2893342ca4a326d8a8a0c5418c93a0c648ca56505198ec45122229d42d33609111631d4659e7d1210a24887558d764642e2a609434ed9e242a8c8c4855a9cc5490962cf1924f91548b06670d)
(k 7 11 0x9d89ac6c8cceeb6434908afc861ac14566623b332333b6791926685a1a7ec8c88a1a465fac1122319fb159b99c359158592611b4d1d4992324dca0c6e2a9333eae7725e19e6e4bd3911133cdd824759e87)))
(br 122
(br 145
(k 7 11 0x929dc9ea4ab724a8e92580bdc2ac7e3dd07378f741d9e0fb3b26d6e4f080a64c133d4624c6f19a8eb3d423dd562e5255b99433c6bb388dcdd072de1a1458157467cfe3a0ab2decf3d27a1b6aa4fe931d16e7bcd60223af72761f59eb79c850c9483cce52910ab13e679b8cf4bd2e28dee0fa87a3ab10dead129378f74f91d67a860e036ced222b4e610cf74d964498c92c5ee679f56f41)
(br 103
(k 6 9 0x202a127280c2c19b414f8cd80c8499c64264592e4a19c90b48821ed72f24aa0ced3f29059789325c96229f0b12e8396f3bbf9fb1d)
(k 7 11 0x83d0c3dcea1b49743cfc8390d1413ea1a879fca44396e1928710daba7cb74b8aca7c5053e5055a932de0e282b705d3250e50464d5d3e0ca38a4ca0bdd6e9713e15a589434149858d056f078ecec2b50e3c5415b91d23b4d4b89721c908b943ccd824051d2d6ad141556669f2dc929e219491aa89f40489ab6829383cbc24c489bc4752948a1d5a2456e4bc8724ab74b84e8db250c98686da6c65830b)))
(br 102
(br 103
(k 6 9 0x1f50d21d0721af721a3dd3eb529ea311d2253ab711533915488673dc5665291c1d3e1ee938e90b48c8385d43cbc439ee4752583cee02a1)
(k 7 11 0x64bdd3e8923a3c51d4fc1c11d434ff074550e2b4534ee89455272f232809012461a43449c651229f3715a878ac2c569424f8ad266a127e0e13f3b0de2853f1d7bc8c4755a27701919011f49f08ea765980a7413b2cca5e2ad838a6a769ec74fd46501448b9163a0ab491a164d9f62a1728122a26e4622677011364493b83a2a26d3b91a461ab7))
(br 92
(br 142
(k 7 11 0x121247410d701135a7a8253d43aec4480a22589230d0f741c94a7697498afbdc9741d3e558b12469f2ac7b8a13b8a14ba4d9e2aeaaaa30d0b3011493ea8648e1a2529733eab5d5bdfc42d2f12e5742cd060f3b49849c1c83a5e9743883c8c44a0f3b4f8369133b07140444a44b19dd7444d2650d1331a462c677415b85bc545bc8d564709741d3e439561627d55443ccd6e2ad9efd)
(br 134
(k 6 11 0x33c2ad8224e2a2ad9f2f0ea5599f232024555a21d230b1295b8c197c4c5b8cf2dc5bc050f19e83a7c7b96eabb6907266b72aacf2785bb0507232cfab86d3052322294c1d233b)
(k 7 12 0x56c8456c2c5b9679ec8c5b93e67891a7cfa246679649f1554fa34959222bb2333d3e7d26a4b9135167e53d4591ab6be164aba96ae9227d44c468fa5055b4583c4497a4620f5d10e5bccd1a4e494cac9f3e849cbd0b48c2c4fab75692f898559272f15723088ab50f0b0da59ca1468aca232b4e4facfa7c544062a89919948b733c33e9f5f8890753e46fd)))
(br 137
(k 7 12 0x454f70b12aa495415549eaef5d3eab6221d478a22ad15a50a465f070c14565e284ad15a474ad88cee0e871153050e7baac7ea1a3c50d8e8f11e31d2763e9ee2767d316b711448464fab108cc44fa9d11148b140b329488f7242166ba9388ab60e0faad4752f8a9193143e9fa86ccd82b7)
(k 7 12 0x33c7704f9562ac9f9dc06460fb25404a167bdc55411e7741276a12c52627a4cc8d3b4f8a167c1c58886c1c62c56524351528686a2556274b11495461a6d1e2a0992899d8591f59eb70f785891bdcad9ef074f889102589227d1930d5ba6c8ca028690b10d48adcee1945a9f497a845bcf4858adadc452e25f3d28343285018a96b50d2f0b128526282ad284ba435225049188cee0e13a589f50d3f59e87))))))
(br 85
(k 7 13 0xa13045550188a4467943131014f5125689fc0448ccfaaab5222031b2dc4dc8c46e931533d431d050c9d9e14279122c13de46f521a31622454cf89844a7427512870da14286a16c73de4667a463a2746099ea17a8cf1823dd231330c94809425661a07f50b1e3a23b0118ead24e7b91512723638c756c35220919ba4f1b0ee504da8d9fc93a8c36bdc1e49d939eecf21646ca391b05ea99)
(br 77
(br 90
(k 7 12 0x4443c8b949519318712e6ab1d27c5c907112b78c9643c63a126f113e13ef75ec464a3fd118c9f44f84fb362a3c63aa1060a14c63c888c1c1c63a668f75cc8cc11260bd83c747bb3646277230871d5b966aa13e25c895bc7443b35430103a8f31924721247118e8c148e024bd2320f3b4f911304859ff3920e609ee9f12366c06970d)
(br 62
(br 91
(k 7 11 0x11da4bf448a228ecf42d86d3392e6088525cc12b9271912e19d3f919237b91960bd4535fe3067a292a17e9138c891242a88c960bfc4a583134761b3313a649224bc0c927a74f7839831189848af464c363a1928ea8489a7e94a45eb25)
(k 7 11 0x92a1a9124e3d5ee474f585889086a64cec125dfea3232869273dc679187fc35258a86d1fc870c992a1b2f0c933a7c86a4a495417ac8e0e10d9db247ac8d0b13b3390eff60ac43d5922644c95dfe3048ebfcc9439152469789e2bc1d26146752164750d272c17f8fd9199c4358248e0ec9318a313a4bc744bb25021ee839cc8a848d644365297a76c98392741cf79199d3ea1))
(br 76
(k 6 8 0x8ac948ec04f50655888ea03271ea8ec2c3391260bfd470d1151470dac8a33f44fc35ea1fca310e4fa163a47442b2442a7d9aa1)
(k 7 12 0x11d7aac42dd22588cd4ac34608f528ece182f55b9193d48cc743c8bd518bd489234e983559995324a41cc17aac46087ac8deea3358b728c94a2a2de4683a447a9fec11465895f4a5222f4c9448cd4ac961a1e44351d3a9231fa86c1e52912328e8679192383a743fd2f12323939eac10c146902a30f54687b8cf236688acbc8a982ff2aa7aa6b237ed0444d1d86831cbd0b48d3a3249f66c95426f))))
(br 81
(br 133
(k 7 10 0x24a4349fc05325f16ab9078a02b7265252fb3433cc19291d26ea1c94bef50cf4b8cf3c5ee25cc11027bb3dea2f57266d3c1515e9e4c14b91d2a233e4260c341f58315998831dc975a9153d490a728ec3532ff)
(br 127
(k 6 9 0x45427d124b88aa449f609accf025a4c3e9326b4b89b9ae46266fd609272dd9f2b0c7a08fd3d5154c85a932894987ea33270595aadd9f1b)
(br 103
(k 6 10 0x4440b33f3dc78a76561f499496371d22248a5625e7d5b9117bc4ca0a9e4052b23a8092914244c753578c6e4e23a80c6d2b5bb343de46485232de96f5)
(k 7 12 0x4545ca5c504b519a9944c6c4748ec9cd613560c9e364cc454c15c9ea6b97a7c17b41266360de750933e8debd126990939acde3dd3e9d8e8975451b1ef2b07d2d4d69f5c8c70809ae3727668f725c4c9224fb0492848a7d3226492a7d831b7ac8c4566612e259f4b516a44c6e3a1265f23a89669ea2be8925e94b0626b7))))
(br 141
(br 90
(k 6 8 0x13f15a50d04569435523233eaaff0cf454b619f5539b346795a1cc794fae423a56d062a15acf8888941de313)
(k 7 11 0x889118ca249397a63c8c508875898f1524e7bb3c2455a21c9125267b3542172731fa8ea2a36ac444cb93f91548ab44a6926389f31c957ea84fb411224e9290f1244fa869bc489eb355688ea2648dea75216870861bd352fca42b6264e99a4d522cf5088ea1c8a91548e1a91246f558c9421a6d13d2244cfe3d66a1ea7f31d423d4869b56299))
(br 133
(k 7 11 0x119474589e414315438874ecff5b90d3d5ee22aff638f515ab91f52f3316e2f6460a6974385886150a5dea1eead2468aa859b251ee4b8aa9e34343915435fe554f12859a032923294768697a5dea99022622bd4ba2a2244ecc64550e975c9213c42867f01668464f24f25dfeb5)
(br 149
(k 7 13 0xc709d88c1cb70c783a2b2f083a7622cf1293f5150ad274fb11898ad19ea11ee589555047bbc55a1dcc733d421fb415b9f43c55a998ea4444485252679115ea5cfa12f2f12f3b12e839eecf5aae42d51249cf767a464dcc7978ad08956ad47d5bb342b63a8c85bb3e2212e7d265faff)
(br 157
(br 90
(k 6 9 0x83c346319e83a2221e02790872e60e278b94b90d284899f441e3ab92dcfc7fa7420e5b8e91d247016684fc440fb4183c7572f7)
(k 7 12 0x244aa98a35a7448ab425dea43522b127e242f5404aac35ee0bd435ee9115af515a33d42cd929844e90a5882c5eb1d46456c46821eead274c72c64a1e4a095af70839233f3dd5a5931c3f90d36ac4963dc9d214c70dab1359f441ccf3f92e3d47bc36c21fc9d25ca1bde6a3d4122654b8db0d5890d1f48387d4bbd44b98f1d3354299))
(k 4 6 0x7331c972d4838e6638534b9e4919fe9d)))))))))
(br 85
(br 137
(br 134
(br 83
(k 7 10 0x46d0f3dc1a46d4d889284e6c70b946856c45124c9622471d509fc2c8f54c9122e4878788964b0460864a3b3f276a3c3d0e0b136c3cad5ca2c4591b22e2a0c764a0c4295a73448f724e9ca2b1b22a4a95a46a2df216431c8aa2d066508aaea4a428ba73608c11f31b22a8b18e45ac4da91)
(br 139
(k 5 7 0x14b064922c1a5cb42b42ca44fe4b59f2709ca446487b48b069654cc933e5af7)
(br 146
(k 6 10 0x7f055455423c982c70614a9428b03c8da9963a6c24c60b25323e5314a851e467532542af21e28f0f438608c942d1256a2d6e1129351d0b4558e938194957c9823d0de3e48921739459546d4b5ee91)
(k 7 10 0x4851512387a2a9316f0b3dc9c90a2e62ab112f638c7243574fc5bc3d262dcc785848b0460a468aac68e0b79dcc4f97bd7433e42588833258207f9ca3af728e3aa3a64b1d3651c9324648e8e753255e1ee14c8363ab4939ee3dc933250b639952299))))
(br 98
(k 7 10 0x36a9c3e54e3e64e879cc7c8a7879fc7c9113f456992f99f8f987a2c7c86d1431515af921ec14582855af992b1c789f2509113e52a1b4c108d7cbdc8a8f14a91d50b1d16274953c4fd1064e5112c992f98babc1eea1a085f142af90894a72a111a4e92714e7356c85f214242a2c41a6582f5)
(br 80
(br 124
(k 6 8 0x7515f0f14e45a4487bd49599224448a9e6a43dea0a26f0de753264a9d12222d9212339aa857a648b29e62fd116455551172548890c3c92c6c4cc9deaad)
(k 7 10 0x872dca313292abc92b1c4488bcb66215b0b8a955075176635d263218ebc429e1e264af9392115a4863a7b7b89d60856933270ad474de4cbdd9ef528208b7ac8e721ef234766218c60b1c8b12d60c5c3d84b244c944a2b1da4822e3a4b10fa39ee91085a0b266a1ec488913dc8d2afd))
(br 152
(k 7 12 0x8e8da9923a3c4f93692d5ea445e9f23e5e29d929c449d0f398fe63864a742369d4191d3e4b264a9c994d91b3dc4e8da4b57b2506d7bc5c3c53a0e70f3dcda1b49d63a9c282b77e878c7592192f9125a5aba39c441a95d3e67a51bc53a8b48a2433dee2748bc2c4e8f636bdde215ebd122495e29d7c8519d49128e7ba2c99058a2d22a77ea544b48d475ee47557126b73dc45923878328da8b48a9dfab9)
(br 161
(k 7 12 0x5931c5388bbf49d45a440a75064667a45fa22c53916917ca54788c90f1254714e97a917cc948a91523a888475170b9fa2a91788a722c3c67a29d1514e8ba8278cf4b2917cab443c29d1745a45fab90f14e8c94a8c748867c84f124278abc56a8e64c9e2e16f0f0ad908e248be43f522429554b53ac14583bce4f11294b4e3270af3a9226491d32f5)
(k 7 11 0xa7891929c4579923f4f948a540ea64aba710e291459570af91c9d321163dcc722cda9153bd422cea0daf515d45bf522b911b7c8957b83dcfcf715af116e2c5417b89d60bd4484639ee9156be5161ecc13c42369156be54e59))))))
(br 145
(br 122
(br 147
(k 7 10 0x285ef01062a849d4289d1b4c50c580abd1a274cf13136bdca32bd2a1fc7b9cc399ee3dc6b8d9466f28e359317b94d231727a9895d26ca0a460246c50e2e633f90f4343f8d717579171230d13a7e890a92ae994a18ec05469908580831cbd1b3f84aa74808a14fa1486a5e8da44e6a7)
(br 123
(k 7 12 0x4c44c8a6a7a8510a4a8da216764da9c534db258dc045793612256d2c989433992c2c15e7b2de622bcad9ce822153b16e735393d2bb314c9632bc509ce4b0f15e0f62be7a274a192c06964c41735d80ced0a12a4ec044e8a3489ac92a84c0cc4e717)
(k 7 11 0x43522b709abf6031727221b47a5880a5b4b8babc29e8b5b8a79fc13b55808c1284917ea4a5550da79cd4e3249ec044895a245924c602730b3a7639cf602858bc6c2642168213cea8b1ecee0e65c84f48a2d6e122ae93c0dcfe850a09368e48531ad9ce2e1224f06945a1428942488851315563691139484a29d209cd4f0f)))
(br 92
(br 83
(k 7 9 0x5ea3a8523afd101428fd43523270da1551b42c3c486020da234b27b8791d15a36a3b0d09b36c06367f2028688ec0442c367e2625bc351d87a2c073879b662475318887317a852aa3f6626d11b2dce642c7602f7)
(k 7 10 0x11b23a36c9c0e71d88bdc4e5151155791d87d1cee11d80a1b3f2622ca1b0f5b9554c41b6762163b0110f98a3afd7ba2c4350116386a027f8d8a3c3425546a582c9fc6b8dc055e2442be8e246c70d11b1fcda2549157c064e4d53d14298d349ebf49494d5766222c73a8c361e4ecaecc435a629ec049ebf5ef17))
(br 87
(br 139
(k 6 9 0x4341ae024458a869a47c85380a1a910a11a51a4c92a404a1435232718a5084ab15fa24aa12227eb15ef45127ad9478690f4e5274d6023e44ec05ef31)
(k 7 11 0x4762a284b1a39dc50901242aec34c23e450bf50123b419c848a8450c762ac7095629014749cbf5423148ea86baf711540487a2b0da39394566e0913693a8ec041852a509230d4558e4c44e97a27662274a18ec044e97a5552b117bc942861e4c5fa23aa18a8f71432713a2d75d534da7ecc47b8a18a8a193c760226e3b88e9958f5d45428e75aec9e1a99))
(br 77
(k 7 12 0x125264b709d80a1a0da5e93b01434fd98842c35313fa9c4c8f9132489824e84ec74b246c88a7663014354f27025683317e82554f3123b25888a72844890a555254e93250c7402cadd3b5d53a821b49d92cc602f70952766206d809fb3119248832c05632031b9891b2d7278ec35324047e8bd1b4fd27436c6e033107351c2c91b484cb013266249d1b8ec354ec7)
(k 7 12 0x1018aa2c0e627a2d6e1ccfd16757ce70d53c6c2622ca1a8b5b839c354f0f09fc5602073a8c3e1ac704cc050a3f48094341494e6f71174c53d7c85393331285fa5ac31cde398593f955284e21ac734ea9d170f27b8fd0a6710a69d8b85325e3f6362aa534e9cd4e14c6b4cd9e021fcc90ca9929e1b27)))))
(br 133
(br 146
(k 6 9 0x22b534758e19e88c75ee9b1424e92218e915191b3dca7c3c9e50c4acc4a19cbd47b886b248da868320248a8e96284910f949a667221ac122249992f91224368623651a550731308992462aaf)
(br 139
(k 7 11 0x50d534550650e1e7b8b74d4f751a44789921f23061b4b3c5064c55326a98d0e1e4c498a45ee46cf70be25acf48bc546f51ee53c60896d251d8ad8d46b910658c48b2636484f14548a898975e3351ea86b2686297151eea5841b045092315b1cd546af)
(k 7 10 0x10d48adc7b8b7b1a2a930f7578f77a972a323a869ea4557223b1122a934389121e245e2f52e56f43056c46862868715a86adc4c5e28ab1ca1c3d222727b898d0e1f1d7a86292a50a8ca390d3c443e628ec558f4357d74808499473f868f71268eb1d3628c86b248095d4561a935791b1313bc3c8ea528dbddea99)))
(br 139
(br 81
(k 6 9 0x262f72027eb3c2f931434de1426f1f26b4ec9c166223de6aaf058e2a911fa89359013f9eeb924e789014c4f61ee914058249df2f5)
(k 7 13 0x2e54e67a2c64abc7ea028689d2863a304f94c5ea2b667a4480a1ab910a46922f55b8bcae50d4c62247450abc508917cbd531648f93d464c04809727a9ac2035b8e8a4bf5828a8f57ca845ba6a64cc433cc14c66a2549aa7298a45930db18f91923cc3464bd43d66a434f564bf6867310d40480c552211ac51ac325f260a62f7578435827cd2c989314f50d60a142649d98bc5ea83))
(br 146
(k 6 8 0x1b5e20e618e6b499b6022c4a10da9fa448099f2719e7386c749aaa624e76b58a113b3106d98c3536285531233524cc9578a9a75eaf9)
(br 83
(br 57
(k 7 12 0x2629b33d0d10d4d9eaf947486c4421af57c8b9889341b58267a1a4c4cf8e8c133e2225456bd5f3552222ddf27aca47e8aac34fd4457210a48b0426a9136be5ea1ea9d2e4509ec888c9869317ea25150fd48b3e3b790892566224efd488892849883f5435f8a99e918e97341)
(k 7 10 0x7e88b88ae43e50da9880a1a9b21a27480a1a6d98a2a918e8c12a73106f31e9ef97aa0c809ea13180a1a9b3d42cae50a3d44059eb94584fe1a7ea24cf21a7e91a56be498a027a83267f1d24ef9869b52293))
(k 7 12 0x24d152023de1a912bc1271d808a350e224bc67c461ab925224e7624e5ef51424c5012b4a1488499ef5f578b7222f75c8911faa12020a31ce92fd405431d12714293d4c2f6022244fa85277ed8d220fdb18cf2dea6734dcc4aaa622f46d24f1d80ae4df410379271d8089fce424ccb27868f720286b1d361f280a1a9357851c9cf723a948a3b5cc4c109e93be5ea99)))))))
(br 133
(br 81
(br 139
(k 7 11 0x17a80bc43de9e1824b86312e2a8112d8aadec6b92024e50108ecc5e31ba785f1fc96a5ec6cd1ee46cf7a79334d52d4c47c8f14b59f6d1e2969940de5bcc5e296a46c6f5182316427883d96ef19989687d7c87d98bc5ef1302b62a8d9a8f9305023e4f1098bc5ee27292c4e9747091406962333321b2d0c3392ca043dde22b501a5cd4f6af)
(br 153
(br 91
(br 94
(k 5 8 0x3350248c34c50a6a62617f86166c0480ae448d22524a4dc62a8c9711a515466627d)
(k 7 10 0x60c050d10d7f9827d1124053a60a6c44a02cd10130428c34eab919a9897262a02224c5789712264dca61a911019182d61a50dc62a1f4b960886a02ff3343aae69a3fc86b359e8109b989312459a26c918e92933e264e51d29a989d490a6250982cf7f8ff47498b34988c1185fe5c95566d36023fccd29a94cc42463a66b3de259))
(br 99
(k 7 10 0x133473d8decd0c17a8bd1bd9b632622063a808bd244c123a98a64f69b17a30502498a3a7f1537c4c3e9024984c90d3d52256d7c6098a5355a5e90d4cd1cf6af29a4b51d2f6624c5ea2735548e0204cd56434d48c5e92d4ccc4488f624532c1868c50c19ca3a5ecc42be7248c343dab62aff)
(k 7 11 0x11326cff202465139c8ff44cc225ac117b198a913789ec4d9393c5157f8f526c3062aff37cdc5c99a678632f8751eccf0fa814d91d121678c70d0f2304b6498c7377fa5c51e6219f55898aaa1420536978e84e49137cc4216aa9c9ec97272c1091206aa8e8a11ec919cb3dea44c256629b12e23b4f3d91d67bd5e2f7)))
(br 146
(k 7 10 0x4bbdc5b8915e8c73dd320bd4bbde3a9b16e4558e2442f5557cce5ef1315a57e722bec7182b78d8970ca968634d49520543397bbd43da5a9b8931224c9ed8e26523304afa8ef90f5918a39ee626092b4dc3ea5a5ed1df2617b94b4dc488bd40932c78aabc2050d4844095a48c5501a592d15f15638264de67cdc246bec717a8eade36cd)
(br 90
(k 7 12 0x4c4ff27ecd0c6af9b99c5c88ac4d9a46dfe579dc23a6340823298a03779f92d9a4d8aacb5fe9711943420e967d7f8f123a989e2591123c4b2752f5361e2890f144c644493f52d030d0cf4091220d1d9fc059ab72429890d0c7314d898bc55e12f1d43572f7)
(br 76
(br 167
(k 6 8 0x4744bc351b23a62a1a25e96434c54c66f1523a46e622371d8091b7abc48e850c75ea4748ebd5e2f7)
(k 7 11 0x1370cd98a0286b1c1f6622559a4760244c26d133db3425e96ff86c8447494a3a91ce5eaf723a47602089668fac79888ebddeaf1066c344bbd498c567e0ee831ea1de1a910ff90c06964c42247d98bc5151130c2ff3a83fd1332cb5230d0ff90c04789155098a80a1a44c758e48caf21b131e31d246284f18ebd5ef5d))
(br 69
(k 7 15 0x7713a6091d5c99a098a6cb9a6c0460bd50d474cd8d8464fac10ea8eae448b162a1224c512cd78adc4c4cfaa8cf9c91d3d50a29a7b33de2f714d1133b9d68e4fe6e182831ea8698a8a8c578a444359a3d5822458b3f5b90d0ad7fa271509d28494a45f244a4c669ea7f891095a86aa9868aad579ed8e22298d7c989293dbc49b0a1222ad3083dab5e2af0f667bd5ef5d)
(k 7 11 0x4b9d51d5344b9823045bcfcf70d0b6ce49caf466c34a685994bd40f6bd42c756f1b0a119c915b9372c9292374927f3108d98c457a1d46711b4fcc1a4ae460c3457a7e89c6503150f667bc433d31aa9318e9292628ecde1a4c45092240c7448ca5ea24294a627b23a7ab3de2f7)))))))
(br 77
(br 153
(br 134
(k 7 11 0x7b2641ecfa19d32a11124c926b523a1f4c1286521231d4c57ab717a245314c96a204c10fa5ea456e351315b8278ff8a99b075787fa1c3e9ec3e96a4a57a60add2f5312e4583a8913eb1c339ee8b50818e0e18263338a128ec13d9f441cc618e7bb04f6995785914728cc49cb0498c056a8d10a22ab12dd162aab71d42c4a15bc752ecf07b6690a0ff438cd4556e8b3a8b716e97808252537b9bd22b9)
(br 128
(k 7 10 0xb92dd17230672de4683ad4469375c85ba5d075a8b55352316b07aa9ac3349d2f56e24c5e92f535a88b132af2d51a03796e8b46d349b96e4bc744b88b5bd5573310ce5b87890a896392e54d3a1bc7b66883a2d1aa1)
(br 122
(k 7 11 0x3c4974e99b5509e66d1c46894a5d9ac9051cc92799b075788533955474c94bc8c4889126662608975c833cdc970fac750ce42c496a6a19a6f9499e91aa931a387b2e4aea86721e24bac4a12e43db3e3af7)
(k 7 10 0x334589827d0fa66c645792220e8b2cae4899720ce48a2d1a25c8999c913e89166a3aa110745850b1d260679c98dfe25b070ea4c9166397b13a385aaf45aa5c464ea476528b5bcc4224459647d0fa2dcb2b58c8890de4996eb59894d4c4cf0ff3393183cac45a443d99e8c91998c7542f1))))
(br 90
(k 7 12 0x435315556e8340444e0e4550e26286c4d6e19c21cbd98a0e0695ecc56e8348d2f3f048e6e6358cce2aa98a0c8a9e29383abc8a97a838335315e99d6e2bd26494aa88ec1cf9809644059b0d20e5b932438870d2b75e82f56f539f8789b4f9aacc5071b097112cd989250c7318884ad273178898c4c66a628327e98c761af7)
(br 146
(k 7 12 0x17a60c356e8348c25cf63392d2c6a3c560eaf24686a429ca2a1332d2271550b1c64a027a95e5b98e2473116e57c350633cb7123afb1e724c62a2dca166c6c9191d1b45ba74cd988831319ca449716229667d2522f528e4b8aea0e97113e8b758c93060ade9713869233e418ccf6933d42f7)
(k 7 12 0x3394b3dabc58e622531386bdc15548af56e24def1b0a699f314356e25c3367e8a8cd45636b791886adc5bbde262c4b1adc20286c1d1a1ee83a3542454f75893f1eaf75bc8c509621f49fcc50d5bc4eba8b0f51230d8d8f519f0d7b91346c33bdc2730d3349ca7f1d3192624c22c6798a3b230673ac4ebac7508c741c8d8f621a98b1cf741cc7231ea1f66219d0750a1b130f14560e4c54f8da4d5e99))))
(br 87
(br 131
(k 7 10 0x78a4450d0d554c2ad22a4348cc54fa464f54048ca623fe430d30ccc5689125d153e886ac49592da39311f345aaa02bd21a446aaad30c9456890d56023dd2d7a9211eb2d18f3178a2a1f434994aea561a992aa868fa3587d2187d589011f28098490a631523298bc4b2b5)
(br 61
(k 7 11 0x17b331f43ea64998629c51627698a7f773e8a1a62869942b9c47d4ca5ca6a624c5ea2f4ad9287aa6271059aaab5164ecbd1ea869221655a5e963293e8f506596c3532f707aa02869866619a71928324f148890ccd1b293e9311948aa4a869f532c7)
(k 7 12 0x8b3d44b4c9869ea78cc5ee21cc73dc639317bbd4da434554b67d1c4264ca3e8e31d0fac915a21a651c5322056a5dcfa2b4b9370b93e8e24950d314ad36a1c2d6b61c4ada2a5c58a662464a4cb1e2b431f2368f94fd15438f52524ccc44c5ea6d0b2f97b835895928954c9b58f1b)))
(br 90
(k 7 11 0x3f97a329b4890a19f87f22e6315286224a11f4659f8891f4652630f88a5c1f4a12b50e998f9262f17bc4c214f1aa88aa1a7d21e661a47d4bbfc508a1568ad9989fab636879313c498be5ee2353543c7c9e212e62f7043d0c98a3286a032f0d2b725cfd2ecd20e4555a21ca1a025698d2eb9)
(br 76
(k 7 13 0x1fc9721a1fc978ea1c4b87925d8e7d03d9fc978787b25c3d92ef564b347b88746c285ea434f96691378bdcfe284f109fa0f0d30a2a78a441b62a872360c27721e7e3e4f12850d7bb3516435153c52109f9ef0d66899ca5254b5eb611fe1c46d668f77acd52ead07d5091d2b5e244c63bfc3caaa9186856ccd1b0f70f0be3d9e2f726687a5deab1)
(br 69
(br 86
(k 7 11 0x9d93394984789fe41cb74cc20ef1a287ef7899f430888c75e21e28ac743c5ef1394a448c93f4ce7218d2e44c50d0d94a334f8aae4948a69298aadc9799889a52770965ca5c4a4ee4ec8eb79f850ca494c34f9226f17bb343e59a41cf9788b94b848942cd111969e250c744b5199fc4c8cae62a87)
(k 7 13 0x334871927d18a388fa9120e998b98798e20e7cbdcc70891edee63a0e4b8b67641cf71927d0c96390d7bb3480ae4c61f418592cd2e444d8e334f17ba465250d3343d1b41c9c9e2f90ba0865d9cc5480a5d0ea10f17a8a11b49ca2a789f63a11d7ad75390fb1511d7abc4b23c4868faf5648aac344fe1a789313d48ac36527d2e522b1))
(br 146
(k 6 9 0x10f31cf721e7ba5c17aad2749ca45ee272f94548aac58f1310f3f830ac43f922a17b8614e496be4b163830ccd0f1621f542f74bbd43e87f3dc3ea5d5a21c7f25c4c52394bdc8ab1d42cd)
(k 7 11 0x4316f631239b96f1b08610e1e972627c83aa525e9fe1a4a5eaf716e2e4589850e2aa9ca44cd131488ad4c59af103ea74915095a475314a562f57b8ad15af517a56ae47d4b83fe1a4388aa459a611fe24626359f4164c93e898bd49dc35224e50d43ac58f33))))))))
(br 81
(br 137
(br 103
(br 123
(k 6 9 0xad0f695284228f944449d397cd04b63f51d2148e9397c97988d54f67d2aa8ebd44c8753e87d4c50d284de9b)
(br 122
(k 5 6 0x7d284a745c5b91799a7e4e450d564e7b1224fd6e4354e9b)
(k 7 12 0x7529c3eadcaf96f1b060a367d2854e11b306627d2856f1503354f3144816f314e898add82593e92745c2664e8b9d498b352afd1153e99a26c3ecae4e4e44699a912b44e4fab72c7278d8929d44c8a192a44495113eab450c5c107250731ed2241cc4fa50ade960cd90cfc3e89c9f4cd4895a2be7d5bc6eaaf918293888d548895a8ea9c8eade360a130666b729d370d)))
(br 91
(br 94
(k 5 7 0x55c7cbdc1f50a2e4c5236215ee7d489149887d3162a2627d7cd8c9d)
(br 139
(k 6 8 0x3c495a9c969e35b14e3145098afd4368f4b0c660886cc486b04f73310a7a8f13d522304f995916f7)
(br 148
(k 4 6 0xa11830d051e967d7ca7446df2f5)
(k 7 12 0x15b4fcf725f331262e49d284c553a667bcac3da2a3dd131d126284c53d4ff3de824bc8aa4c86d1cf745860a1b2f22aff999d414b44bf51553926998f14555b1fe86ccc16a853c6b6f78e9153347c9337e964830de409163343e98afd0889ed23a3c348a3f450be6c63c43ea4af90fb114ea44a222d2b0b945c54315163e9eb5b13f7ed1c8e90d454c17fccc51e2228298a14f18ebdceb5f))))
(br 127
(k 7 13 0x8ec56369304d98c78a2a4e5827b9999c4984c98321262609213a9334b3d890a667b060a2b333d9d4263337e9e28aa64cf471823e5264548accd7a116f94544e5f28a9824b089434c733112934cb1c0c59ec849aa42c1a58318f6f130667171fa90818e668dd7d1714b86a643da2c2651228e673da866225a57d2cafa2c5ec6e2a25663264339ed821179ca432b31c9aa2a5e89595a7bafc6df2a7)
(br 139
(k 7 11 0x459ef230a70f13ebde5645be456c56d2d334589394ef90a09f5f278bde56630fda394e29e4e30460c366628af114e4d49ab068efd28eadc9c60a1b332287d334ad9091d7a8f923b5b4b4515f247662f112706f3ed74a231531788a11e27d429143c4fa8e95b213d5ee7b)
(br 73
(k 7 9 0x3f4f70f14ca228909fc75fa4c5ee7b21b1504cbded612299242788f17bca5161ef290fa66a647ba823147b9f5e2bd95be4435128a831e37557ccbc4a54e19a8a9d491638ad215397b80ea997ac9c568a12b6427abdcf63f44c97a7ca9cc71454844ea43397cbde5723)
(k 7 11 0x264bd9f89b538245ea999388a8fd4359a8b6387aa2c39a6dee265211fa436434b21a7a8754343fbd533270af9f895a3b3f49c8a2b51d15e3e99a56be6424fd277aa9c12afd4c8c51f57a2b4bd3e49898afd228c52b450abe7d2664210a8ea6442abb5f7abdcf723))))))
(br 127
(br 103
(br 91
(k 6 9 0x23af11f278a3a7e88ebf4fb3112b3ec64538fa988f1aaa32a1262508bd33498c742057a5acf4b301)
(k 7 10 0x5253d203192033107d2d4e62447d7893566d54204991422c92a6f0f14a8954c99e822aa989bcaaa62675ac9c8e922455215688e964912b67a2d637988a11231e36b54c6f3180c5c808a18c94d98a7a19c3e9ac731b878cf5192b49a7e85685b48dbc4aa32245425688d336038712a465016690150c9eaaa7))
(br 83
(k 7 13 0x993f419ea6b587319c96498a11660224d1d7ed34508815b8a6a34990fabd204962452715122245024cb042b682515494c6d64adfa2d4469442347d9ca64468fabdaabe4a4a7a19af9aa93d182509025ec64a4a62f93d67250521568992f4518e8bd264b71326f1325e8dc204a24c8515ed560323132a68694a95a3042ca3a56c5460a2a284c52b5e34d2681e26094259a6cac50c75fa7b)
(br 153
(k 7 12 0x1011eb310ad314f698bc480a9298ae31518a98878a023c5fa4f3d8992448d3d4b91fa8a9e27d284454f11bcc4df17142919820b25ea16623145ecc5e23145c98b3d182b8d25318a8306aa8b2044f62e304b9334669869a5922abd80adc9898229a5ece428646cd808809362ac7)
(k 7 13 0x3f6628aa467d3a8406463eadcc7a697a31cb724e1f56e639d4182b7b7d36821dc3d4fd989239e8fd3e51540683274c87ca2b491159e85e93d2cd4e633908eae3494f5018a92d7c8225e23798e0e2e6b0378fd1e4b34da0aae2242cae47d2f41f4eb412aab55b8cd22515202334ea455014cd058e93))))
(br 103
(br 102
(k 7 10 0x4c4b89f22c93e13e2ccc51d44a321274de62914abf4a9a5e2062e4dc4c9032745d3e2855a264892863b0d0732dc2ca056a126735393716b5514598aab417c8a7add3749c244815ba6e5564e41919311224088150d2453662f18b8a117a2ca463b01)
(k 7 11 0xad285254548ba6245e4af90f9b1949448f14abf4aa8a7a49e24c911133239bc04164bd80c747e8fdaa9428692521aa70a14364699809114ac54d234cc7d16e49d2337d8dfa9117a2de5e888a125453af49991c06620fafd264a120286af63a9b))
(br 139
(br 61
(k 6 9 0x202b94c47ec740fefd5c99b4f131406b62e69b27202534446568e9142048d80c84b223b0d9aabc7895a8e933057966473d4c602f5)
(br 91
(k 6 8 0x131454406628e90d404f7a7830692fdb1ae45c9f2245318690d4c44291a58d126b80b34b18d67b9019181bd8df252d82f5)
(k 7 11 0x14f13180a1b6329216c91a760250880a645ebc66214e5b25a919ae1b2722a609155eae49891d7e893c8e0212331434ad405f2cd20227aa4a9b0191901608a599b63202569014cc9df2f519a5c9278092324ef97a9570f94e8f97a9011f2f5adc9cd61eb63998b92c678bd4869fa292f148d3a4757248cc17ac9dee9f)))
(br 91
(k 7 13 0xc1048e029d2d4a248d113a89d9496486848d4e5a966023eaf47ea0286a521f57a10d3aad4a107d114f6bd4dc7491a624cc97a474f07b1d8696329a9497b4f12b948915eccc53a2b1d7e891d343ac74505221ed0abd80ae425e949f27d22448ae5fa2462d63a75122bd86898dacb50b32f21b23028a9cb22aa815cd349782ca6e467caf602cd1f247486a0292c8cea47652f5)
(br 145
(br 79
(k 6 8 0x1727a8809fa6b66cdc359fa888f9406825a8669ea6b4cc9c808c52664e4e5275c9313041ee9a4cc05eaf7)
(br 55
(k 7 9 0x272a7272f727217b018a89cbdd371d0bd9b8812f54e474fd405eeb90999b92929e4da654e4c43a933017bbd47e9f223afd1325ec344a97b01538b1c345ec058ecd1ea86a0240480d069221b4d21a2d54180af63a3d448c34204954d8957ac053327)
(k 7 10 0x59d4f1313d453c76ce23a80a9e9e53e4e3f03d6728ea6c7aa3a4747eaf538af21acd4758e474f57bd7c335f27a8f92622f6aafd0c7b1c344a5faf5489273d55a24e63c345ebf63a1ee6394f4d19a5caf413b2f9395e7aa660293)))
(k 6 9 0x55c5c8c139bdc86a027a83c5fa7d132894563a88c9c5c9ea17266c04f5ad915999412d55b938b19dc668cd868c7133277ea24668a0c9d73151ea1dca749cc766be5272f)))))))
(br 134
(br 100
(k 6 9 0x19cc13eb1c8b2c431cc17fabc13960ccd16b708d091995029957889458f92252222c3fd55328ff554fb3910f2711b5b9cd82a7)
(k 7 12 0x14e63c8c63a4e21c29d5e7b9ec4445c4a23acc5297bade97471f2276a39828b3dd6e2dcc72bdfe2622dd8267cec53cbc63bfe5b3947446d265b8b1978b7444f631c48c9e463dc7b90e5ba5f1b7c91b1fc5087d3f90af7678ff1eeb70c74399e1ea8b1eaf75ba0c7b9337f91b08a94ccc92a52f75ba458355))
(br 80
(br 124
(k 6 8 0x57a647ba2c19c755a8959d4913264a9d0fe458755541fceb314cbf4579ee3dcc61267f1cd8e3dd470f731ce4ce126c748892c6c7aa4b273f5927d)
(k 7 10 0x95cbd232631d0af31e7231caf22d1a968af31d1b8ebfc11691978b78e92d2631d7fbc42648b46894c1ccf22d3a24e7bc8ccf668814855d3e8a08b74edef0709cd6def2333e3af50ff998c62828725e19c97d2682633e8649fe8745898c8c32493978c722dff4922a608c1aa9397a86598cd532fd))
(br 152
(br 62
(k 7 12 0x5924a952f42de3b150c997bc44a97aae8c72bde216b1d31c8b1473aabe2aff25e0733c55e7510e8b7f92715e999199e10e8b5bbf46394519b413c49c8e7558d84bce71b5b849e46495415568e93236a58c778bfd5e2bc19d6f1b10f275abe4444f99d8498f69ca3b5d1325abe4ae95d4cbf6466784e6bb1113a5abe56ef7)
(br 44
(k 7 11 0x46cf70ea5c9fc7fccc7f90e51cafa76a0bdc4e9fb335ba2c17aff33cb74e8bd2349daa92f116ff0f746c442f4cfaaa46fd5c8bd1e29d13ac91115e99260994608872364edeeb74e8f95ecf5122f42f5fef117a4399efd2aaa09e2f94aa9c4996e7b8bd3c5fe24c7baddf2b5)
(k 7 12 0xcd0fe57a64b11f278a7496af64a2dd6a7119a4e8993687f5e84ebe59214ebd0634e982f709d474c93189d3c6763aa2d6e4ad3916e3deba5ec756a891162dc9d99a45a34ce16e8b3a93329c4556e8b48ae457899d1cce938fd2c47fabe0e6393b06f1d68292c8ccf7b8ff24478893a36cd7cb254e95)))
(br 62
(br 170
(k 7 11 0x94c1cfd236579ef110cf7b95ef924e1cc38a4c489eca5adccf7b897c1de219e5bc6c0735ba457a5abdc5abc5f3250cf3c5fe1fef116e45ac4c10b7304e6cf7ec644093264894c8cf933d22465823e449e8249d33232669cbfd5e12260c6c4a52260bdd6e25e1d647273c562f5)
(k 7 10 0x3fe2a4bd237e867c6c67bde2225e911ef2b325f33d08ebde2241d2f788831d48a91b0e6f728a44f1325f3252463de8e1cd2364866d04ff48e421e32f0997bc8e7250481272a0a44b13c63af503f666b7458c9444958b79cbfe3614e4ee0e9320e53bfd5e2f4872765ebfd8f19))
(k 7 11 0x1cd4e5ac1c53bdc22294a9cb583bc42dd1621cbd33d4efd1393c478a42cd5396af90ff21cb7458c746c6499a8ec1c4760e2be466099efd5396b190a7304cf7b8cf3049199f3919e45c45fab90b1a088728e283237badd16f5))))))))))
(br 103
(br 125
(br 92
(br 123
(k 7 11 0x29a931314dc8ca69571704da4e6280a4694a264a52329289aae2efd09b5e83ca54930953ca6d5a144791944ed3139a26ab24c25e8dd552248e029b7e9130246aa9b899b65b11101558809052624c4c49e80aac9f449131cc2d6229356844636934cc4a55a9cc4d370d)
(br 129
(k 6 8 0x21b2f22a9ab344365288c4d266710d0b556c4456ca526872020b191bf6328a8ad48d2f868bd1165709f459b62297)
(br 141
(k 6 9 0x284ad1fa79aa65e3ccff6699c55c5c459393cd012b5263cc7f4da1c0fd97d44e60f38ca1cb145809b97c0526732567ea1a8c923232ff80a2d9aa7)
(br 153
(k 6 10 0x276f30b3bcd0e15a9b588ad10e3d936137493cbcd9b1503cac55b0d0b14f8952c4a3a1de61e69728e28e53ac89b28eb6c65e687232b11221368716729a5de6cd8a8951d412f1958a7e1a8b)
(k 7 10 0x11109314f23889238cbf448cf358853c8cf366c5454c8ad8cc633466c042996297aac254f28094597a6e4645488a1b2f1018c880bfe2acd498569624ac7b13129a2c9894991a6d9b157988ca2a9b1177ea2a7313129b2b8abce9697)))))
(br 102
(br 86
(k 6 10 0x4fd353fd2f15091c3438a1a7c8db154b85067e4666b150a791c341c4918abe58e8308c9b52e2669746cf786939455194045062a96a36f92372363a6c087318ef0d508f746e0293)
(k 7 11 0x48a1a435f291a6c7ea2a86a3224c45438c351963a0c63839c8c2ae71224e6938dc054ebd1e624b0126a40503154351941833ce48ca2b2b2ef010971fe2af34991b237010e234a0c2862a86846e46671fe838c81c6473f1fe49a471b80a2d4eb51e60f222d8f150ef0d4650631c8aa1a20e328b538fd04fde6a14b8f348cff1504ba0e9e9c91b91c649189722cf741c3536b1))
(br 127
(k 7 14 0x5396a4643ec5499c35628b1067989fa96835690d45441a673d10108f56c451915b15419e74b5e879a6695609194345088356c55629710122af321d362d456a0225582444875a9cc4056a16b3d3cd628b53c6c8a88ca2a86ac44465a21e2aad0673ce2624562a7418952321e6a18aa1ab14584453346d5a79088cb49cc6c8aa1b3356a1c88a1a8da540e288ab4a61427ca22ad8dc4d36c7)
(br 137
(k 7 12 0x6096af32b46753c6c56843a8443c456a51d570301ed06c12f5360b61f56a930a95ea6d5a2b4ab1526097a4455a9b8681233158a6dfaf707e93b3d46562125488da8743450922f90f20c3555852311568f93ccad1e71915a889f2915383692b1115a23695236ad88889284ad7ca45562ac44636a920c26b1b7c8ab88a444fd1b8a8a3a6b1526b1b7c88f11f2d27e4e69f1b88ab536c7)
(br 82
(k 7 12 0x2366b202873dc7e94207f1cd3653c6cd60a78d9cc999fa974a885a22952ac46d2388a6deec10fd4b8fd7b8799fc974d820cf33ec54fd45ac44d923459154452221691a6c4a9eeab8088ca54b179b1c24af78b9fa08345cfc5889f2b4f34bccc20d630331e3225cc71627b98e9b13f40cf74190312e7ba06836089b122ab63a548187363ab6220954ba062469b7bb06033b)
(k 6 10 0x46e46953dc51e6646c7ebde46a90a78d98e25c4b9bd2a48deec1032a554e3cca94b89563af4919e614748e670d11146506fd21a3ccfb1545899a4679bf44cceb0d4b891a36fd435eeb1))))))
(br 85
(br 92
(br 129
(k 7 11 0x3c9631d0b18ea8458c348ea1b190952c9013d51a3d4da16450c8447bdc3b91147ac63b41086a3a7910da7a3b2123a88c4c90a1a436228ed5cee15a4fc441ae5e3cc0423cf227c8f60c864e116435832f4852e4851d23a13e6b23e7b11435eeb5)
(br 123
(k 7 11 0x2d5170591b4e649c744748b0a98e95ab549c44fd056a4d6b0d0e70b2224f45496e45c74534da2dd1b8ec068223b3106b1663b015a8a6a7a98c062f230da4b5ea1cc8f46e3a09139adc8f8b8474ad4994147c456b13)
(k 7 10 0x11d254fd22a53c3416e53a7c2c245fa53c5a9172f80829d631d2423c92b010b153a028ec367e45c56ad616971177e8b5162214e6a7869212553f12e398b51b4d6c1061126b53f9414b9e60245cb50a74355a3a9ce27271238b849a270d11749cc61dd27015a80db0193ad41746d486022161aa71fa48e0248e1b173991d0da1e63b013f424d011631d3b96e53c35171b)))
(br 122
(k 7 12 0x10121a29d83270a18bbdc16ef15182b54b25638990b778c5c96c9416e9b92c8def0b1825b8ad0489e49d56a8c8b93253b064e244b1304a11432d15a508a196c5c9918247563417b856d052d25a25aad23aa1a09bc07348cb65ea763c4c6093a475e22de46058a44aa31cf2ada0891182a1458ad3053303)
(br 82
(k 7 11 0x2851112a89a1642c5a9fb137ba0683042e5b114a90b18e81c55429107ba06b70b2c7448f71258589981b1d431d14131e063dc9703fa44969ee899294ec788ab43f58211651c767e1fa8aa431d6389526d3b15a4dc75ee242a7254ad1eea1938c714663c861631c31cd62768e96642a7085242c78ea841b64e9512763ab6361252658f1d254a08a15049963ab60701)
(br 77
(k 7 10 0x2022629129d6e730a71fa476024051d86a658e9318e475ee4cc2c4956e10198a1aa78d81cd33012c64e43480a1a9911d869e42029986880c6e6295639114044c60299029a762280911143018ec95ef230609224355ab78d8164a14e96260c94997b89d2544ea243061aa7056be4fd8f8f9508b1a3b2386a658f13)
(k 7 11 0x7ca02a129c7ca02ad053b04ad80c8c919fa49622494a178c0c42c51a83033dc4960624a5d1463ccac8d87981d3e02c75090b13228cb1a0c0c1467b8f3232373763c055b1d2366389294ec74a853be54218f0b081a5ac711ef79288f8b94f1108a63be55b13)))))
(br 121
(br 90
(br 128
(k 7 10 0x4ed0b22c53c6c2572710f1b499164ac2f4812ab1d53c6d46ff09325c4ba2e3a2c7271171b53a944ae4e41c8725e0610e7327a678d91b12f43c54aec843589a3ecf48da071d45ae4204a145843c0c569431b49841cfc8aa2d2e236891418e92ba4887458b22571540a8546cd)
(k 7 11 0x28cff96a3a23b4914b44e5b1952889d2489c64fa116654ad0766a849582850ea385893126a18dab4334a18d895a7a83d2cb08cda7a7a83d043e8859aca1a79ff1945ae446d261153ea849088da1e82ad51889913aac859af9))
(br 80
(br 92
(k 6 9 0x24ca707d49c0c29e3a668a780a2a9712166a3a10366c851b2071d808a79f481c74cd8a843c543fe2a7d476328b)
(k 7 10 0xa322a8ca1ccd0ff43a26668439f4ada068c9bd46ad08b66936081519167d8c90742d192268cc9c8e8c722e0e28e2721146475161467d0fa4ea2e33037aac4081d3d4a7fd36022632d08b0baa796a4446a6c3fd13a4a327d2264d88ca42ff45a962a093c8e628c9f4818fa40cde4654e9d14e49e0e4ce1689cb5eac1))
(br 140
(br 75
(k 7 11 0x14a4d4a57a9fead24e1ae9627536bd12522ca721dea29dfe29c8b5287ea2d36b10a09f5ea116fd529270fa14a95204bd7eccd361023ec9c9da02a50b123e817ebd49da4e1f696ff53b0445823d16ff2a280c9c23c7d45c0e8222cb39164c5370b11622cc14dbf666b9)
(k 7 9 0xa7146ad0a77f853a8d36bd1335188b0de43a8d36c114e608539f43390e5389f819ad16b90a7518f508b53a8d03588899377aa8c9b1623d546a760845ac413b4b2c5fe0fab17aa9c206f54789d3eab58e83))
(k 7 10 0x45ae4136c131e6226ca722d72fd04fc0d16f513614e9b14eff5199a24e51a6d8229c4f60e53a2d730124222d62116b12b4b98189b206b97e84dab447d361fe819ac7d45ae62a29c9b12753b049392b4ee7e3c936ad14e4fd0345ae602254f50f5858cd8aab65a97))))
(br 129
(br 69
(br 92
(k 7 10 0x434a510152adc839ee9f058c750129e9f3590186a5c8aa02236ba6688dc04f541e3a1dd0786a841f46b4f91d0cecd21a8e87d66a7d422c52b033d3c6d58c74a7c0414e9eaba7d2f1905910f01af907202f79188712366c1c86a228ebdd3e21c3dca69f21a3e8da8ec052eb5)
(k 7 10 0x25e32a51197f9197aac41e28cc754a23b19435fe083cae4af110e21c7d4fc659a19b2b23291a7c3e9432e8558c8a32432b3fd4191c75ea3fcf5609012323c5192ec748ca1aff08ac1d3e48c91a777f2774b80b356aa1))
(br 81
(br 80
(k 7 11 0x16f1d21aff10d4058ecd1825bbd48e8c1041cce16304be6f7a86f11d438c2b16688da34505ea7fa26b710d205eab11fec13ec640639ef2b7a9f40fa679588dc963acd588913fcf55bbc415285a1e3a45519435fe2330b0de2b50143c6d9ab5)
(k 7 11 0xf11fe4059a336322028cb35e2bd06b7a87f9f47ea946387d5052ef58cb047f9ea2447349cf512186bfd2e3fc14a6698666544185ea7946e8292b1c4387d63834bd4a54bac63242ca0a231308da1e22ff0878db356aad))
(k 7 11 0x9092b7b8f546ab41f52eb912b6687d5b87d5ca84335425b97a44c7a89743a26b73355a0f24b9f573191425e91d5bbc48d83ec462611b89c448dc85fe484a088dd051301668a0c6c504fb1322a8ca1aff119404fa0b33b20e7b92f2b46e3aa52562d9ee24e7b96e36cd5082b50e83c6d192568d91b12f0f31da0c1cf72dd7c9703f9e60e4b9117bc8d72b5)))
(br 81
(br 133
(br 86
(k 6 9 0x18ef511b454decd3fc929432d08087d8eaf52e7b90d1432563c8c25c63a864a28443906334f54bac6668bc6424288a1e26152877f854a1d9ab5)
(br 80
(br 90
(k 5 7 0x1ee4553940c4c41a32232837fa3a8706f8b82050757338813fd2e20d0ecd)
(k 7 12 0x2568c9bc466261f51d435fe23278ce48a9e31d25cf74d93709b9bc34434fb190ca4ad4f9494f8e87d8cbc59a4ad1d48c95a3b1923a47646f715599826e672b94a3af17aac431e2a809238991525a9922a86ccdfe25648e733324a8ba664ccb5eac11222331d23a911e245e5af53084ce331d22a4954f8ea4489a3a9b3d4de5251d097332667a91989a04fab7))
(k 7 11 0x494435015b90d1827ba5b25081609314057a7d4bc8c22ac11064baf4fa4743ea0e4a0bd98add2b2724b8976097a4c4cd5ba0c4e49758c76671907d11d7bbd56220222432a46628b5b88d9ee7d5ebc486a321ff2d78880a1a7a89b3fc9ca568ba66f596a5c4ba0244c4bbd6731960840b34ff203231fe66c64265fe4b53566bc57a95)))
(br 137
(br 90
(k 6 9 0x13123719049e4b2b3ebe50d21a2a63a14b27656f9434fa4359aa110e1f656050952877cd052144636ad)
(k 7 10 0x3dcc121a7aa9c86898bf50d282f55b8fd435829b2b41d5fa7a8f55685058e5b896af49d53d2c31c5b99aa7a58a716e7d4dbf43356260bd507191823349b2b61a2b620e7220e96b714b7fa2ec17a89b2b431cb74dc349392b7b93f52c1f5ee6b26d6e26582f59189c9f41f672a714b335275896e0fb2b0fb3960bd632a1))
(br 80
(k 7 11 0x80a46c7202b70ad86a0214960be50148c9c0c6b513743936b78094f2b45ba469b86c740df238e87b5683791d4386f4bd2340ad602cd23a474ca4d91d26e6231cb556848b0531554b516aad7c91d12b476aab52dde23c4304ada68b78ec8e022b44e4ad8aa9a7d2568088756b3632ff)
(br 90
(k 6 9 0x10d12b9892b8cbfc44a1b1d04296489246379194ad3d2d9f5fe23443a259b0121a445017f88708780a259aad)
(k 7 11 0x10d0c10de334fab729d365689b2f533011fa3360216f01254ad202a77fc64475128088905966c05361f43dcfa9b58819b197f9f421443a34a88b67d7f8592359b0107fcc4fa246468ff40a9c26a642463a7f9153dca7919f6029b080cad3d379014c53619d17202a77f8fd232ff13d3788b9be6f0166a557af1)))))
(br 133
(br 120
(k 6 8 0x23a4659a4041663a48a7480899a4662cd45adc1eb23458a123af57b9072dc9711d5082ccad1d7abde66b1)
(br 145
(k 6 10 0x2dc0ee83ae486a024059ab7459ee63a344c8b92c45c96307459072ddee3353322c1fd5a9963a84999ee4cd5a16280a2c569f65e0ea41a2ca585265eb3bd5ef2511d86ccd6e97)
(k 7 10 0x18e60ab23c96225cc7668f54351d7bccc182835b95a106b72b64a3d53115b0d998c722c89c94335167c912868b77bccd432d14b4b91631d1b9285880deb141b356e8b15ac70b716e759c92116ecd95886b3458bd55a21ab18ea5e6719)))
(k 6 9 0x3045045bcc5faf70ad86b1c3f8ad0c119a9d2b60e5ba0d8f191824348ec1e3615da08999096f237b85b20d2307956a658ea1)))))))
(br 99
(br 125
(br 127
(br 81
(br 86
(k 7 11 0xe63bc54488889e27c9e4975290d142f93c5111e3194698c5350b8a93342d2e7c90b529bc88a3286a2a3e4f1237112229d26696a2b0bb89e646420cc23c93f4cd1b28c048aa32f1a69ec07962c351993822ac58888caab4778cb6163e44e63701434488fa244b6a9e51298f128451a28b1404d31599857d4b8d94796c549c91126a9cc04d251c9c9134b29be63e87)
(br 98
(k 6 8 0x14d3e433a5a6094108da4b05e71503db043da475148c348a8919a885a465a2f47595c44a693a2672349e1a4341f69b150d21a45148cd57b01)
(k 7 10 0x13d4650d1472461a25c93a7e99a1e02bd0632f6322721f4f6918694d294bd26602c104c91b314494d18c41af43ebce32162830c69186886a641bd0a4088c9bc2d98cfabd80a9c2f6228c94d11937af602264bd132c186a548c8f9968f32329691966a1e2a21e1a19b15435623cc9cbe50d07d8a90186a6582a1)))
(br 77
(k 7 11 0x2f44049a93f96c4488a36f943488a1a435117ccf55a7908889c9362a8ca1a8354880a2a86ccd5a872324b45ea0e2229a91ab478a36bd80896c8c98a733386a546489926625519434a19c992875497a4451943523043cb5e2a5236f90993f8bd27a993885143c555b13)
(br 69
(k 7 10 0x44c5299279a9c7994a95079a862a1431586ac48981c59b1b7c83367b1b8092d8681ed2244d4a1e34343cb45290f1b888a53343099b1b0ce89a46f18c8b10c6a68ea285414c90179b3414301999130a7339ca1e2aad)
(k 7 10 0x8da9c668b153c541ec8aa3e8ca1d524650d455624348fa5b110d24387b66c643365b15568f31f2bd0ce15af98d85e91471285e71312245636b112d27f15339014349da7e91c64f63e42889ea257b018db354e83))))
(br 102
(br 121
(k 6 9 0x153314042c6628088121c1f4872368151916b18aa84a688b2d82aa4aa90ba36cd50e46d2d283157c8a09277cc5602ad)
(br 133
(k 7 10 0x1150a527643cce328a97758e464641e26d145333989ab4809e221cb15087b2266f25a8c8b12862a465e28756a8c4e4c9868c98c90e43519232f14057a4e4789f28aa6478a02a51f232a2a871153994645519999011e345919ed5a9b)
(k 7 11 0x33a3614f8dab51621a8c84346602bd162a10fa4a8ca8084194632a729a3aab5464644ec04a9043519aa9c44c61ac954a6c466564550d1369dc65061630d4659226d2780a9c514e640486a2a71515364048c93f80d34869d48aa1a99a7899534a6a8e4e13f4b6c21c6a30d9dab4f723)))
(br 137
(br 85
(br 82
(k 6 9 0x3e45092a911119e9fac912a6288ccb44d692fd50bcc85927455f222ca31cd2d46d038891945451d3b458f93c93b7bc94369194acb5e2ad)
(br 72
(k 7 11 0x182305ee91a6c60a5a4e97a4b49d2f64a25a78993119ea2492a4698844cf5e2951f20ca8d8aa84444ca0bac9448a79b488a252a30442df2650c991a168950923236c92af474dc349182c66d92c8de23c48da5a54e4a6d13fa19472388a2a1e26f24e9ca7e4e63641445f2ad)
(k 7 10 0x88a828ca54ad13a4591b3cd1936943310f346851569472b50b14754e322b45f2abcd431515a26b315045694315799470a68d9473f88a2437a6a7888dce6223ccc9508859bc15543353251156be488a46a393127491a8e5346d0648c36c549fa36f95693f1f2792747e8f24293ac11827cc6d929b)))
(br 121
(k 7 11 0x2b43895a3ea9c508a5538a1588b11428756a2c11ac16295a292409f542284ad1354694ac51f8a1142c52b4de51ca5a7f0b31451e52a0a6aad43a8c91a8e4644e68e50cc562304516332308358cc54e113310818aac50e4c4a352bf4448ca30546305422253d22aa524a494ee448c19e9f54e24f354945189145c555af9)
(k 7 13 0x9e8a98ccc44cd5af9078a943fbe55a8b1063f50d6497a294f956a6c459274e5471426292a99122bd13a5eab5472319228562123391454b54b113e45289fa4691161556ba4aa965af116250c50ce50f15568439d444a447892252929378a51e2f9116969194e67f1543ab546244c91398aaa448af488a460264db6196a528cbc54a3c5f20fe571e24e542878aab5370b)))
(br 82
(br 157
(k 7 11 0x40e228ccac88ab48c8954db24889e28c851652f112a31c45195682b5e295094ab5e2f74dc2c4655a1e28c90388ab536871426295a3e5191125698b119e885a32f10fd2c70f07b4c6172d39a07114a887bc440c734a98a40c7356c45eeab25a1833d87844cc5fa162a714b58a2e32f3)
(k 7 11 0xb11927ba6c4aa8c5886f5189528cf74dc2c4387348dee5190b1438792d50e1673216a31117ba5a8dc8d2aab2368aa1e588b150891a3629e399126b87bf52af309518a256021f26f56a8c808ad5187ec052aab9193d142143315254e87bf49ec04a6962518ab2843fab50f1515a4a94251549918ab28e8e12a6da6c65e727))
(br 77
(k 7 11 0x8c8c986a22a90f986ab4a385692264c3425c9d5ec052a5349d51832c0439b2446dfa4e992a920228efd54bdc4450da38808b2c1a68bd4ea8e632310d3dc875490d048a34973db0448a0240696bd51c2c81947091869e22366906d8dd660295918a921688a4614f238da541071146ea64b43da751b91cf41531b8891128f0104ec06bf1b91bde62ab)
(k 6 10 0x9d22a254ad29d6b15a5094f61869bc870a38084c58243a8e2af31e6588f322a86a8d42053dad1b91c352a454f910f7ca2af31510a3b0ab21fea24186c8d5aab))))))
(br 85
(br 83
(br 137
(br 82
(k 7 9 0x24b232871d23a568892b5924a51d5ade2f71420a723878a4a24a164bf42261e13a89649213255af909194941484f18e8910d650a148bb589149c858d92d12d48c9cf197bd47a91d292fd0f539cb54221ef910afd988c546496bd58223a6091d50bd642f3)
(k 7 12 0x3c4a126a9da8264be4274a1225e622592c110d4292a14144636834488ecc48ec353248c41c453a1ea48de288a1a6d1e2f956844cb49d648ab93544636831124eb25829b0e227731305238884495b1d246f778896b05ea4bd111924dcc51504ee971164a241c4c994844b2622c127e45a5a22a93dad83238690f48c46e1e850a7c3ca7b261a325ea6d1427aa349d1418d8f17b91b20ab5f291))
(br 121
(k 7 11 0x4042631b475197e921262a7c6c25519b1992908378d6594ec9e022552187a9413a182509cc4b7ecbc609fb278c8c929693a941b49642a4efd8d89727a98a14a59cc10b314a9634f12127af91fa4ea824868f3120c9e1ef5)
(br 145
(k 7 9 0x734ac044a9630d19280849e370d58856c44429e2a8a37017bc7480860a64ad8689e87b92a63110b22149924a9d98c05ee09d2364ec9663011923266248c352a9b23218a50c9e0215af913a474bb0190846c3d98bf422d1b7e8fd93c052a0f69dc3c32663110594dc047e8ad15a2ca6e221cc9b80c75eea5)
(k 6 8 0x10d3e48093b112c986a2b1d0f74189112a6d49a6c49e02405ee49d3ba19012031521526a5091878f94186d0da911232708952a1526f5))))
(br 76
(br 77
(br 134
(k 6 9 0xda4bdf28ea4c49c2c8ec0c244c1978c164c4c4b4c1978809925687b8ec849e2431307597a9eb5c9c8087b90c74f25448d8f72140464cc52b23)
(k 7 12 0x49c206f780c74474c94492a48d15246f956c4c48dfa47446d2a11b8e9417e9dd3d7bc8e021e2f7256161fa7c8ea64a247ea5627312028591d818fd1fa91c74f23e4fd11b7ecc4818fd46e471d7b91507f1e55af91063a895a3b41a483acc51daa94964bf626a1))
(br 82
(k 7 11 0x2172d3f48da069e9fb01091a4242c7ec8e628e9de1e25b1509598bf5e60794ec9c979ee0f32390c7602c51e64ec959e731193137e9013f44051b0f303a787395c841ce56a7c4c39895a263d3bbde3aa111b809014860640c85be67640480c8491a06f78e845542a08a190be48f87950bc626ad)
(k 7 10 0x4051514f5ae470d0a8c8e1ab1202868546470d589237bc748a8411ef1f7c8209632386c4c48d13474ee958fd0a391a2b1d328a30e6f34690b1faf308fcf49e8a395cc5fa0e70f8687ecc6032321a48d31809b52aaf)))
(br 146
(br 77
(k 7 13 0x8f9ee8ec050d0f71b531476c64c51da9c2c8e886cc52a222166031d20227623317bc8c4892a2452d504f1325121d417a969cd223a9928ea26624545ae4678bdcf517a4e95af92c88714a952563c63a64a248592d97a44d60f2ad24698a5491992a930448d2f96a461b13)
(br 86
(br 82
(k 7 11 0x911037b964c50fe40cf22172f3dd22a112b50ca3858f73c53b919e68b116164f22034747d0b5188b9091f4a81ce47113c53b7b98418a80bce8e8f91d8594c5086294cf21e52a2067ba5b111f28fbc4a14487baaa1ee3b509bc8f94d2224515184888790457ca25e2c510b4862a3e5e27ba851713)
(k 7 10 0x1113c4508a145c54155e2f91013c51249cf19f9034bc742d7157993f25e3c50d5891f42d464ec737bc8e3a4448ea5ef11ee86850bdde32320650a3e86a17151eea091f3dde2f989a4428c85d0d1f2869a1470b44df2f5))
(br 98
(k 6 8 0xa1222891827ca2a3067a4e4f343d1d44c4c368e24ac8722d424053a0db31262a2c8d2aaf12d888898e92349d1d1e313879e60279dd2b3ca7602a5)
(br 80
(k 7 10 0x217138a837c2dea7ccb47c8ee448f93290f8a9030c13e4ca08b6497513134889dc4d0b11546cc2518ef2357c34226f94895e42cc121689be5ea9d0a3859e68992b22c40d4695a4646504869ea40c54c6d0f592072f21681a46f721e7a9e313448546072f0e691a06f744d4b1d)
(k 7 10 0x78ab26d21a3c50d3690d3c513311e60daf740d0d25a0e25336bc626911e68991342cf3216799b66240496a370d3c448901436626d91abc24681c3cc9ae889a4698c2e5a4b5e24f602a510f79a161b485cb54a0db01a6825b4787bcc4e99296c2e62f5)))))
(br 69
(br 98
(k 7 11 0xad22aa11410a18ad3cbe608f94555b1315d86895986224ac41c4c89a62f38a90b44d2b7890b0bb231e691a3a654ad4250434cc48092b989b52aaf0a7c062a4743c8f14a9ef0f1158ec064647478ab61643cfd40498887a7c55e62b4a0bf511282611425055b150969e48956bc626a510a079a0c3de61431d8587ca84294f950d04968fda0b0425aad52bc626f5)
(br 80
(br 137
(k 6 11 0x56be44848525ef1529827cbd43e5ef0d065274ad7c8a54c5fa4c4918692b2244bd4aad7892b21a650f148a1a8914aad8e890a94c13e5eb5d0652b5f221c4291d32b25fa174a51fac13e5eb41)
(k 7 11 0x3cc879e68d1e6fd10f789fb3b086a2b4328e1611b153f5e611b31454651317ecac515317ed0480a1b4f91abc4ad0b518a34490b14f438baf38a8f710b434bea31192eabe463cc7e9e48c92f486025d246f752c7446c4294339c3de611252c7616f5))
(k 7 12 0xa2c8c36cc488a3280864c2d0121e85bc4809e6fd98a9486a624c4da26311435123f43f662f152c4c978a5898594c5e644e16f505bc46463e4859e311a19233cc858792464678d5429487858a31e48a9e29121e034312e42d2348c363a454f94444b5e2a522a48c96a3af13e51548842cf7aec4515529648a94b4e515575230d89852c4c3e6275521e2827323a52bc6264b42963af185d0c89c35eaad)))
(k 7 11 0x8aa8440453e371550bcd0307e9ef314a8952b4b5a3a896282e8ca891fa56c54f950c4c8993188a020f340d1b3de031d508a15547993d81c748a9f2a48f9aa9431356a4480919899013f491c3e622031d11d91a0632626fd508509131d21e8ec4d8a2032340c5088962c4d5aa52322423ca8495878f71acad0b74bd4a60a8606474f71e697cb462a5e4be5a285eea507956be626f5)))))
(br 121
(br 80
(br 69
(br 96
(k 6 9 0x871fa21e2aff115469150fd4561e771fa3ec650eaf12d7c88714f8cbfc91a1e96c4e2a4c50f29f1914b43c548ca2b137ea942ba7d10739cb48ca26fd5287d4b48ca82fd2750ef5)
(k 7 13 0x29498a2a4dc9741deab12168391b1fe66c86023d5137c8a1bfd138aab4589013e483a3a7a85f26e91abaa556c84fd308b18a907404fd2961655a2b64715669fc22657cc4cd20294a95fa41c43a5c87a5aa57aa543d51a4394b44c99c8453e2715528aba96a7a931522a8707d8abfc3fc874bbd453d0a53dfa44cff53e2aa55887ec8d07133484c25352da5a949188798891a8252d2d5751d4f89c555f19))
(br 81
(k 7 12 0x1258aa32466274722a4ce328981827d7fc647c98313a59ac898a7247137e9238083e94eff11a40abc3fd1a408de49bd63225acd096af8acac2c48121c8e99a6fa08cd4c8609f43fd826f3583364aa94985799b0122a91bfe660832062aaf182f50c157c644895f2353c6c12e438bf257a8f52665a26260bd48ac96330b)
(k 7 10 0x1bc8990e2659aad22a3e99a25c7d7aac45890e2028ea2a476324b9993321cfaaf23a7f9ea1822ec6c609ae262bd62a7087a5b13254e614ef511d89a449388dbf4c2871127e81ae9e6f4962acd5488a9f4cd24a538793ea956293)))
(br 100
(br 83
(k 7 11 0x4841ae7b0f23645c4c116c10b2588d63ebfc49c7d58abc24c8b58a9632fd04a9ee4e46d217f95f0124e1ae5a24eff0d612f2f12e45cad2758bf63214b989fab1048b0696549ae360c10d3319d9ec8b24a1f662b108d24c8ba792d4642353dafcc6766b8791b0c18da0c9694a7c9826b1f20bb2d3f47d60a2e26f5)
(k 7 10 0x13d80a2c4a52243d1b216839071ed9b2598aa420cfa43d16b11279099a3fc90a4acd2bc93a3e020fa9707f839194961e2c6168f7a846d9b012268dbd50646458c2d132828cc3c8999af91fe7a830c851b66c0516ad))
(br 135
(br 83
(k 7 9 0x56a4a2769598a324851aa5098c55195889546abc315162966b1f31b11a58a2d071312a58a4e3048ba587b182589ae76304a583eb0677211f252d4760c4c4860e608a7a147d98ac5063e47ca83131169528ea0c851af5)
(k 7 11 0x2c48db34a50a096cfaaf14a8b11612f25085cc5213d9bd520fa0bb4145a0d621338da0c41a728b57bd47a88b5289391a7d1f28a91b7aa0c4551a3c92a8b57b144744b52ecd2bc4854166be44752d46666544b14864a4cd4712f5ba0bd4f644c3c92ef5061a0a5452c6516ad))
(br 140
(br 83
(k 7 11 0x1163ebfc90946458f6af242a50ff9892152bd4809fa4ac93a569dbf5ea304ad1f4458959892b4ecd64ad3b22cfb797fa5c6090108d9f562fd579214ec2c85e9549d358bd2c662116b1274fb4b2f29894d15b793493116323163153ec6dfe11b58bf490962ff44dea83)
(k 6 9 0x7a8ff3eb047f86f495eaa91fe4c4c17a92eb104b583334ba9416cfa4587d22d06af0af99a8207d59deb254b9331ea8d11e6f0f53fd2e7d51883a3a899ea8f2467f9f50618442dea7fa5c7fc5516ad))
(k 7 11 0x2b4c515a539171314157812d32a315e8b14a57c6e6208b89cc54efd0af2268b15e489213ea8d5a1fea30af2d8c12b5171362c543f43fd17150f645c054e49ccd24e116a51e4fb0103ebfd17155685492530616f51fe41deaa728629445b3429cf6242511c516f5838cd3d6163348e99a8f8aab65a97)))))
(br 129
(br 77
(br 76
(k 5 7 0x434ad0318af2360a8448c91c76021233d9fc90aa61ac91522948ebfc334c63dc8d5af1)
(k 7 11 0x4dd1f15a1e54a2dc9364cbc294c164c2c649525697a3c5292f59b23246435197f92321691c04505fa7a90b92a46c9528ff11a4bc8cf15e8a525e85b24509924568214aa69e5e2ff0a3334c93184ede2f709d19d92cd3dc8d5a10d7fa3a66c8c49a1644d1d9986d19c790ce2bb06831922625cc143901121306670d3c899c1c8915380a1b2366b256e7d))
(br 81
(k 7 10 0x8aa16cd0c197860c9616f511d5b92b1153054246d5b417f91d043a84ad7aa3b2585c6480a1a42ca18e8ad18246b154a234ad0ad37a859a2568eb141e61aad1493f50d3e895b0532a17fc8c56d0b4486f528cd15a4ad42ff9190b1ea216ad7fd3442d5aa503dab63a2b4a13151d7fc8cf22b513112f510b56a95eef1)
(k 7 10 0x1e2ff0c94a60ef51194351211b41c3646cd0919f6323d47d7883ebd592b11e280a1e1ac7d64a943e8f154892bc54ac512266915438873364a22644e52913341fa5d44a2a8737889a770725d6207ba44878ec948987944d121e52e7d5b91919b2510e6f1f54aa1)))
(br 133
(br 77
(br 76
(k 7 12 0x13112256c343a87fc4ccd8a9f260852e27153355a47460a8c939b9154048ac74cd15d4562666ab48aa1a98818cfaa380b0646a115a8e8c148460c4c3db3439a2666ab42363da56620a26590aa61ac919a0fe574fa4aabcbd988bd476021cc7fa3b330c92dc4c66a3e80c8d5af1)
(br 146
(k 6 10 0x1012b43e8cd4761a8ac8c56cb4335025286324c5ba8c40915304a525e43191133362b233ea843a94a15acd3d92115acd31926304b706344d82909f6760c186cce52c9)
(br 69
(k 7 11 0xad22a4391352a8446a224ae42c9051cc51a28c14b2d4a69713568a52b56ef119a5783354228e6286abc435fe4568aad4683c51550ab54a1f555404649e33119266c356f231314650d46942252576487d3342862a66a344699ac9578f948c25cf21e542a5142872464ba2a22a8c9f443a85e28d5690d464528792355af124648d9ac90ad434f24391940438cc50d66a5d6f33)
(k 6 9 0x19c669431915af119a44866be4c19c818d5e3cd2ccd86b2478839a9460ade321ccad0c139add929703cc0464aab0d7f90d4659a28c50992af0a15199ab712e7892a66af66212e50a8e3b23))))
(br 81
(br 120
(k 7 11 0x22a7d58a844ad5e899eac50a5c542fc8c3ca94c625689a94de51ca3abe7fcac57e8a7fd0cf644d4343ab42f52d9882fabd42991ea8e8f5246cd589134756e2472d0ff98af52a44c96bfcf5628873d43d8de43b344ae420f26f29bfc4b4f937c4d5b33)
(k 7 13 0x10d11295b1499ab456c6496886a02ff9988aa5680bfd1d23a7acb58a334f525aff2323ca5b2556a5c7a99a4a62648d5e4b50e16e3790f1d3d4868f594a3a8aabc4acad1f260bd4df2d48c44cc60df139488a9826f44d0f199982b4c6cd102af25a2dd5e15e5698d9b4d12b91a33290ad3d68633456c4cf59691544e32879282571596c4c96bfc4ad5f1d12b8ab3532a1))
(k 7 10 0x19aaf15257a347a99a5895e43d332654af10995288b1f5ea49499668f529562c9021d5252cb52e14b2187846abd3378b144890e6694d10e48c3443c74cd309133d48710ecd9291d1198eccc8991312e6b999f56e1138a9f41324b3252ecd08b21e3a4959a3ea9562a1)))
(br 81
(br 137
(k 7 10 0x1398a9827e9eb2f0de5391530532ff23a21cbd97860cbdea29c50a1c53af5ff190f92d92b1f25b1f26f97822516c512f45a6d6e4ac454f92590e831166f112528a1314ad7cd2dfef112a629423144ea856e1170d256f73789531431a9c6f1123fd2af11164d89395a85322b4a70fa3f4f14a87d5683dcdef162cac5387d5ba6d7b23)
(k 7 11 0x434314ca1fa7d43537551ff3921a7fab488852bd4ad978832b5019184a90656d04a08c62897a1bd5a534a6b34bd41a9dff1919a4044ce1a80c54f91eac1438f90617cabc94a4af507d449018ac756e21b1d23a9b2728a8c2af1327ea02cd919313042454e99be460c5424e82224c153c644543069b0199898ce5554751907d3369b0153c8dfea1))
(br 145
(k 7 12 0x15a8d294568c9529f464a9c568ad3e9d43c54ebd1e2272f125a7eb263e0893e67af1262fd454fa48490b261a30486a2aad50a643e5922f4648f15ea9cb23261a32449d92325e30710778af4fa50a4c6497a3c4cd3dc3c4c92359b310cd64c351612139a34274aaa1b2194a847eb24fab7)
(br 65
(k 6 8 0x3e4bd1f2a93047ca0ea3a4c1f4a72f6321397cab443532a9648a715a5e9f425b074555a9978bfc9497a305314351619a43be4c10ff8aa0e60c64fab7)
(k 7 13 0x284568f99dbc42a53b92a8253b24264a77884caa444a9d92931422f5e22644ca9d92ff0f95699213b45bc494899dc5f2c95b8ad1f4a708aa1d5a3e932a10bd3a8bd488a71f48a9f31f0fa4ca855af1133318c143a7624298a3e9998c8715e4cd6e43cecfa5392d3f50d4cb25ff4b)))))))))
(br 129
(br 90
(br 77
(br 142
(k 7 11 0x870d23248e1b1122a8394b0121a909e26921ab120e4b9c448d418084967e9ea82a6965e28913f50925888aea425e9f4592860228c44b3489c44b18c8712841a4b236a25e37f0f21273b21e0e1f52e23f0119a5a65e88c3512c9)
(k 7 10 0x111464398f2165213ec042b62a868ad0f7929f4608c164c3623132220f24867aad8a83c90ead0f251a434d079568b33d0e260af6320f24467e60d5458836ac67e60ce48c844b067225cc190b261aff0369f5624ace2568712471911325788c92c485a7691c861a2950726f1542c3e93d2c9254f5415e844c34bdac82cd550d9dc8e02cd))
(k 7 11 0x974ac39c6c4bc2c78a821a5925b27e91a2a274f74baac809e2288e244a2c0db11455562227d45c4c9191b8a89e2752e4452115f889e34522278c74889f48a8714ba1d16ff11b3993b2789dc8c8dc54b607528c84388a244c0423a8f44bc516cd12e2d8898587316e369591d41c8dc56264648cc7446e3315435fe46410e898ec4c4663a1070b86bfd46a1))
(br 69
(br 98
(k 6 10 0x1564861e3c4495e2f720214d90ab5e2799da944ba1e4ed1d55ae4146c1404f19190f1eec98e85299452bc642f52522259224a88a529122294a95e313)
(br 92
(br 85
(k 6 8 0x4550d21b294451d10d949438ec3c4ac8ec04f52ca1b23202286651651a3d4da4ecf52228ac4d5a246592aa2b465a191c7ba3e3b41)
(k 7 11 0x4a5631cc52a1c52a53130908adaec467a2b4a52263a23dfa1129f2baad86cec86a8221a7921a8744e1e15b672ba809fb5515a4daba7fc347abdcaa93e40536cd91a34568226769f296194a098642474ff2433b99a16ad3c9017b90d0e236ab5621f50d15a80a3b330711b55a3e91d86c3d0e97))
(br 86
(br 102
(k 7 11 0x2469dd1d0b11548ebe21ab1186529dccc2264a0da61a093b22523808b4c8c8986b244fcda4ee0e4940da911e6932947452c8686247211474dd3baaca441eaa8ca420f7551133d8eccc8e89f9ec4eeab0794a47252c92546430c849f93f2869fd6cc61d46da68839dc74528b5a77074fc867bca51ef1)
(br 122
(k 6 9 0x10f2ac909631914349897a3d43286617bbc42c8b13eb245884ee4251878486465155897c94185ee58c7430c85e223af70fab164d741f4a59088d0b247bc4c92ae260b29143894a3a91bc4751f56341)
(k 7 11 0x48535021c867a0daab9292327b0faec44536422c52147bc44ecf24f4aabdc36ac5e24f4f75591924258c3c58bc497a427baad4a163193c4c94d81ece258c642ad474ee7b0f0f65cd432866d1629723bc43d92ec943c748a848c361e222a52227d8c9254359228b0726c4962220d0f948559ec898ea4447a95e3130f2589212c61a1267d8c91d2422c63a484b199c35924f51914b210979ec75e2ff)))
(br 100
(k 6 9 0xcd40466c94225fa4699af50f560d543353a2baf55889d4b91312358bd5821e4cd449f45888d4b858a448d07fd75627d60857c7589a3a5762279335130d)
(k 7 11 0x4343d4a0b34669f6025761a8d091b36de2751d3361621ca3334891e43fcfa7ab044ed8348d5b51cfab1a0890c051310d5891acd101529631d99c644ea3213a52c764a3dc8ed75417aa020f79dc1c9713b8392e9d296aa2c418e5e1e45b9db351ef1)))))
(br 146
(br 77
(br 62
(k 6 10 0xa31e489b040a2f5279463c8f75e8bd306329712128dea475138c8b11eaa391a845890e4e92e24660ac5ea41c9d3062626694c1c4e90d48c8d9ac9)
(k 7 12 0xf1435111e220e9d435932f48d0b19247827a754225ef1143237b8ab3c4c90db2914658c8e3e2746d85bd413a591563da85e227592284b128e463249fbc4588bd51c8e3e59e160b250c8c13b7b3da46f17bc744fd2313b33246f723c91c7de22670713a8964b347a8b186860d9c8ea3e320b62b52f3b0948da9166836cfd2356844cfd0723b234e9649f91d336471f78844a744b9234e9831f19a60c359253))
(k 7 13 0x3ea5c3dcb19dbc4c931458a764ecc2a107d42d2e6490b185428721e2b5e264883a2a911f5431303096de26487d4b83d1747b887549214bab49d1f542f51e24347d64b34c5aee52a267888744c2475d3e93f0bf234e94d4fca6c8e3af550a8c5687b912a10a33dd1206191bdd5a911468588728cc2445413c5eea58e8a115a910738f8f17ba962612f1f3dc569234ea85eaab))
(br 153
(br 77
(k 7 11 0x40519434a49fa8aa021432342e334525f1315a80a1a50844d425899c792763228452a3e3deb701464568594e9133d78897225931d1297e8ad3351d4f48ea7afd1fe4863b0d19a2f451a863b01919491218ec042c529405213c9212531360c35920f24eb351d44e327d)
(k 6 10 0x4ec42d42870f713142ff192cd08e2f91e216474b8fd50ae44e92e428a110d466767f96d627d08339a2620dfe7891911d8c9f57246495a322252b464be4650f1d1293dc4c8e8fa95bfd42a3))
(br 62
(k 7 12 0x284971fe476323fc5d5138c86395c743f55d9ca025355d29a639591f2b73f3dd2b8ebd542a311d33602334977a8476474940428e3a28cc190bd47aa263fe9228d02fd508485428517a5893922419dea8ec8d42a325c49947a58a3a24b124dfa790f53fd1322658ce4ce44d06c18c8489ec668f28925c44e327ab05929b)
(k 7 11 0x47cf7305eaab1fa21c5188744e8e4adeeab8e92b18228deeab7aa840aefd5089114a48c0464a248fab4569927ea863a232809931f66860964a156c48d2260d1c90a3a2364650bdc2246d56d23338a39f8ab2b72352dee60c7dea9b))))))
(br 85
(br 137
(br 69
(br 92
(k 6 10 0x45452e5a30636f50912b65b0d22248bf4245fa0e32927a44cc521252c186c3c2b6227e8912b4fd122a0bd4a0cfd31368fd2bb1111196c351243c88a822cc7488ab54af7)
(br 86
(k 6 9 0x3dd12f121e7b9c41646d788717c8718aa1c314619091b13f48cb2a5bde221e44798a8978a947ca2a788f71eef521eaabe4918a0c767e7cbc4b21e30b3d51e1f30f4561a91)
(k 7 11 0x1f29114b19222788f913af723a7ea222ecc43c53a2ecf5228918221c8a9c4448659c89e99488a2696c948c345299243d82574304cb393c447a1b4b48bd4869e28a8837c9ea4e8af10f42bd5823c51248430c3c4192187d2c90c5441bc54ac5)))
(br 81
(k 7 10 0x20caf3d4152f77ea447ac7426a1a4ea3b251f21f2f11eb2dab8af3d47ea1a91a583b23a475227a91c2448ea908e91d22637bc5c5090a0f92ca0c78d5c224ea3e4bd41d2c9c9e2f78b843a848ea264ac50a57b8f71ee850ea890897ba462eb9)
(br 87
(k 6 10 0x1827cbde96911844793ac52844e8530c2834687721b4b1f2615088f1ee8d2457317232182791c61ab5)
(br 123
(br 57
(k 7 10 0x24698c4512b91faa11425c9ea9b11d18542122535685ea44c11113e523489bd37250473088523489246608fd43512915c84b4f14894d5b1707e94b4e61ac94487895a4c592894e8c12e4bd1e288a1a4c5233c63a594288ea1a6513a711747c8ad788898689d2963a59088c951d2c94b4e63e23a7ea24b998860a634b2765e6a739869b522a7)
(k 7 11 0x4394a5c923174944890aa715ab51226297256936284ad26e4a0da2a73178a44294d649a154f1b02b62238a74852454e5a8c10c54c51260a1c9b2e43f50d3e69229c6f1ea8f368f5224ad78a44a61d4c9086c9536434869b41b61a7153a44c74b))
(k 7 10 0x3e47cc944187a942f18e85091283325821f23e512c94e85910d368b237262609f22ed5c28682305ea3061a1fa56bc5417c93d22a723e5395a2aa8e9929b2b61ab50a9508a12449d9296a224508436bf313e636850ad7c8989b4a58ea5a910f18e94a988fd3d6464c5394d53d7ca754f0f)))))
(br 141
(br 83
(br 123
(k 7 10 0x2441ae76244ad1312cc05372308544898a6cf536a4c202a54284dcc51d10a78bd4da29516831224053a2b4fd2430111227603315287b1372309d9885950a1a89044cc62248e022b5e2a58e82850aa5304809fa86a24569fa2248580c8d720ba9122c4c61e2629164935789b4175494891636c8dea73)
(k 7 11 0x2e4911ea8714a042c8602a53d4ba1b50e8b0c14288e85eb04a580a14459014290d489765e1594f6630f065988b3011fa8792f80ae47e9492f452966022261b1d0f930486a1e6da9bd50e47456942f510d4295ab90b9164a187830c742ca74ad80a964273))
(br 90
(k 5 9 0x22c3e50d406628e91d3c88a9e55e21a4c602850898e95a80bc5ee9b)
(br 69
(k 7 9 0x1062430b28ceeaf083788f9274e260912f507a9118e87380964ee45444bc506a50f68a95550d0d48901286f128641ced4a0873dce6711237ba4441a86f17aab453e164989308580922a312180d0c8eb9)
(br 139
(k 7 11 0x731eea3146225ee9123a276631cc837ba94196427b8779a8f91f32543696af0e67b8852163c4a97ba4546106f7106af23aa322bd4225460f144a8dea0a09863aa35283d46141a849d2355ec50f5294e614a7320deead096c2c4891291bdc449ace613196a831d404959418e92350602852823aa028923a2fa4546b9)
(k 6 8 0x518a57bc74ad0f739a6c518852448926d017bae442c91bde3a1469d7a87ba44f556858d237b9cd36112a50f996a3aa12b4c325)))))
(br 133
(br 90
(k 4 6 0x973dc08d2cc855e0b331435ee9b)
(br 146
(k 6 9 0x2b42958aa30a126e5a464f526d15a58a190abca18a950856bd696296430f14a4d8a128dea4c450bd61e04ecc5371147424436b053650bd646f7)
(br 139
(k 7 10 0x3d48a9214555ab91ea314ad0c52b686a511da1ae6430f142434c53d5062e446b1642af0f54355a435723e50d29a98bd506f71227a85f1dc489155e2941dc834c5e2af25af5628af4648e8f5b1cb572a3)
(k 7 10 0x9d5350d041a369a2461aaf21e7bbd451a427bc74879ee48830c84f7528f77aab41e515484f74681b6ab213de3a1e4f75683ca33213de1ab91467ba7620c4550d989945494a7757832a5a78a8cf78e8a31e2f77a816622872221ef118ea947bbd55b5d))))
(br 123
(br 122
(k 6 9 0x29c8b14f210b9284e60e2a0b15169281b49e42cec458a5a2e6a9089d224b9244da7353c3c5c8ad2853d0fd299068d116b99d88927491202b92b44194ea13988d122b92855f17)
(br 142
(k 6 10 0xe6a7505fb31494ad4f45698a3145ea245e8b2a72d67a27629ce68926e62314528e6ad15d2ca6e4b1124a5a94e314ad2e5162445aa257a2b4a70b2a5116b912e508852ca6e7e06152a9e4301)
(k 7 10 0x891528308b4194253901449cc56931284c57e8c512145ab62229c8b1649ec86033b10109dae8da274b33188a6c2d60210717509454c4a523446a0c52a2d8aaf053d1422e773d152368b331888428b2165175d14d4f62ea0af52127aae88b7ecc602b9)))
(br 135
(k 6 10 0xa6d3e1ab93d43154a4755e7a857c5c86a2ca75c87309762a94af1522cae4d73d142568a123a459314687941b144bab54a234a52b4a1116284e6a77a84bc5c8b29c869e44991a4b9ad7321)
(k 7 10 0xc513b8095a2770162a944ee02b921a628792032147d4a4d90d0f3015c886a6c6295af515ab9a5a5c9298a4054a22ec57a88bbf501282a7cfd72a308d62972508a11fa80ae47ed8c45d423261b4b3c88b27445a344350630a84b95184ec050d2024058a235431720286ad642af))))))
(br 81
(br 133
(br 80
(br 90
(k 6 9 0x7522f13202788754d88692e750674661a96a1d06ff10e454a2a56f940abc4d87d26c874488726d2f1d)
(k 7 11 0x96a1a5925a4c633131364a4878cc7426d1986ae489adaa68894ad199692b10e894663a6125289a3a7a8899eb2d474c3250af8a915496325741d67f4d2724889157ca64625d1548c8a9158ca1c9993380a2a53e7f4d409f41de2a969e28ca6243486c652d5c84b91298bc5198e8f14a5ea12d476627cbc62717))
(br 98
(k 6 8 0x224f50579012ca369a4e47acacaea1a919493149488a027d5ec8c4497a0eeaf44c80bd62e20ca7abd131294b54a44bd516f1)
(br 92
(k 4 4 0x1222f6033320258c7ac765b17)
(br 90
(k 6 13 0x1d6971598a327c9f43aa4a1d6628908921d068e8a3a3a88a24eb0d11221a893ac041d61a809dc3061a78a0243501288809e2893a96445482788269f582bd)
(k 7 12 0x12511a1ea1f51b0fa4c4cd2ccce028da690d3d65220298901469f57b2319a4e898b051a5e866a0ca6c8460c548a92e60af4fa19a8b4c50d0a54c51a2359a5921a8e8ea949f425d0260af6663349d14a205824b9f43eaf64b191022627a9129d2c97a0ea892025292244cc516f1)))))
(br 137
(br 120
(k 7 9 0x4c48e92221d06891064888344bd4274b54483de82a523e2cc8dea9b22e8e91d45d29988ff4a51d8a84d9475792948d2c48939515ea4dbde4621c831258da449b7ca8444923224ea1128b246592f5223d4f911252a2c8daf506c5)
(br 90
(k 6 8 0x4c5190faf7098cacfaf90c141a3b0d2628c9ee0fa2764b5f262bd7c8306724468f4b29690c8e1a9b11b1239090e9b8688314b4ecadf2a1)
(k 7 10 0xfd98a427d434f50fa869eaa714e9487abde2e455115e841be50d454f545b144cd177e9ea3f4f5538591f5331525ea2a2f5fa7aa9d071911298917608871bca745dfa4a51d14eff8a8ff0a5c5eb68922ec17a8454de29dfe14f3f10254cce3a3062efd23a8b853c767e60bd63252cf70f73da9c58e2a7bc947a854bd5ef2912d11995a72fda5818b397ecacf57bc5e46a1)))
(br 80
(br 142
(k 6 11 0x12d3c47e9fe136ffa6c8c4050da68f5b8a8a436b62b6f50af3b9367ad364620291d3d2556de27b1fa8b901a2880a62f12b7370eb2397a2448e9298931525fa26e91a060315)
(br 127
(k 6 12 0x3f43e6572d041926fd1392da9641d3682998fd2034d919f422a7cd25314ad0135c5c48a02244f10f660c64b62aa7acb43ec65063d5195548ca2ea6ce4a6c0646a722a3e6624b63227602b5)
(k 7 11 0x10d24695aaa55682fd247012522434d3f50d919237c9f448e027c93986ad4406464ae2e8c826d2b8abe4fd29a8bc068aaf01f6728ba474f86891d3c91d8c94a2f2b7e8a6c8e02b918294901919f2305233e52953923928f925b2b0859b93178c062ef5)))
(br 90
(k 7 10 0x4350123a4192b20c41a26622247d8c8aa9640b6bd919f602ff0898c9f22251d868f922602cd1f222a3e52b47513310fa5e8b3197f8225f297a473124644c761a18244a468b12344889304f93ea1a6319a334ff1131d48cea592f6029b)
(br 120
(k 6 10 0x408b24c57b01112224f92c8a50ea91226628b1fe668ff4747eb3512026e9b232ca7448d9a09b4293a6998af60247501225eaa7101528aaa026104557b0134922a77f8a745deac5)
(k 7 11 0x101434334334b34d80a2c3d4cdaaa728e83dd4a60d34334a260af6027d1fe6688ba45ea26ccd1314daf602a72e47ea2a8095e5ca3a3e5214048aa027d45ca77f890982809f4a710b177ab1466a1a7a87d7f83ebfe722f51f164336468b25e7f8f5334bd919f6025c87fcad015383f50191ccc48dfa80901669297a8a690ea90a2bd7fa9d0719))))))
(br 133
(br 77
(br 90
(br 94
(k 5 7 0x1c6628312f2f0ea41c4c46c71989e215f3326248c7344c6e02cd21af7)
(k 7 13 0x4c51d11d8d91d4c66657c8498a3ab10e24495acd21a456563fccd56944304ada591b9b860abc66a2d063348311a36ccd2f3b2463686d39913202889e4b123280838c56624cc7786b35163c51129678901465314359b070b12625145c546d57911262f17b90d23491963111b52e7508d418ad0b13061a21b012b51b334582b50146ccd2e2b444e9646c349889f113c5ee87))
(br 69
(br 120
(k 6 12 0xa2ab50115b7920244d5b550892459a33647311ee668a548d1d7a93f8089fc4c4a51d9fc8c8f56d74089dfd9b2d47545aa8b129a8aa8a8e9e51e47441d232cab63256521336022949d11248b366333)
(k 7 11 0x8326219aad86ccc5686b1e480b351a2e48693304f98c8498b36028da69112e4ad15a7a8cd98a1a8d94c8c2b4f26685c828b351b4d15b2991a262941f50d8aac45290d58b35062b486ac452962cd162608b116280b36d22b572970fa80a624c61a66a36671924641886a3491ab456cb55e2532344e7e19a8348e3655531334f92d230498a5d1a66c3666c9))
(br 146
(k 6 8 0x39b3458abc484e67b9191133bc8d5ea11213992966839d2d213355ec90cda9a2223b33222f70a5989eb2d2426696319368f707d40b357a97)
(k 7 11 0x64b3441929649211e446b3646730899622f59a838c866c6d4b6494b19b1b2324a5431591abcf70e648646970792321225998a1acd39896a850d23a56a62f17b84c48ec3652531723c99a730ea814b886a02164ea43652305314047b99a8d5ec8c808cd0ea9492960abc9786b243259a52d130dacd19abd57921304cd182bd4bc64fb33))))
(br 90
(k 6 8 0x1d47d0879ee890c2978ea1c4b8979095e3c5ee8987d1133b1e280901869d59a1b48aaa4892850ead)
(br 69
(k 7 12 0x19a3d61f550af7ba266690f2d19a58c643d5ee89a347b99a4396221ccd2c6aa1ea89bdcb121cb2f115e5893f4ed2966b24439ea3c41e34556c855e324f189b1419aaf0473accc5695e19b4f94c8c2534f8a9ef0f4687d4049486543ab52eb9)
(k 6 11 0x4350e5ea5cc511a1ee91334af789922f52ead1225c87cc3c9743a844b9926294232457a5c25af77aa84c325142335927b8592c5190f72c962c9578f72152e05957c84929f27abdccd2c61e7d))))
(br 123
(k 7 10 0x49453ae4ad15a2b6525ebe42f4875cbf433682f54343d47e9ea7d1f32591a842b5f215b232148697a434ea13d5b4b88ad43d4a114e1656b3788f45ab652494494b2ad8882ccfd3120c4a54a505454fd3d27b31af9be3a494f5284275ea50ce49d97b1d1ea9e94e5aa4a2d4592f63e50ab646f1)
(br 87
(k 7 11 0x107304f964d2c7894283064c7e962f6c723091b35625690d2628699b234681e6b6ad788b1234ad15af911ac164a2c2b433a594b5089ca2ab13350652c279825e99a8d2967ea7221a94d2d638aa86460f999a0d2318291ce44a41ae7694b061a125398c75f7cd2c919f2cd649f488a1a325f2455113e696434f9234931f26320e8a9d4bd4194b0fa512973b1e28a915869d43eaf646b5)
(br 69
(br 120
(k 6 9 0x7ad6cadd548f0e244cc4649ac4bd5f7ca324ec9dce498b251d448839f35520e8f56cccafa4656e7660c31d7c41ceeaa2c60c6f964a3b5f1073b9895f4ed1f3f)
(k 7 10 0x3d50d3f486c551b4cc8da66af875222ada5a463042467d8aac448d62cd41c644648ecc5fe0d71b8887d4c4ad7c89c8889d68f4b86ad47a8cd8689d334f53f49c97144696585710eb3166c35120f51f696fd272222949948d222949f6970d60856a1a66d7c436bf1b13d434cdafccdf2c9))
(k 7 12 0x569311827d41c648c91992a8220d233ea840912b65f333787aa44ad53bc4267073e4de1ea86a252341c7ea1ac109d514cdafbe4fa41d233e41f53144a74869f2cd3054ec9056c5456bc45ec65fe20cc9069afab5f252cc986ad4252f1538a53e4c11f2c93e9154347886498ebef95a8cd4649c8afbe59ac9066d7df2b511f368b25c52957df2f137a4667))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 119 (by decide) [106] [] (by decide) OMA.W315FirstRed.r_bits119 OMA.W315FirstRed.b_bits119
      OMA.W315FirstRed.closed119 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
