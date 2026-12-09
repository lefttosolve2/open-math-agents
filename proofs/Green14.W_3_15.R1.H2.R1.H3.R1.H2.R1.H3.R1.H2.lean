import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2`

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

def rootR115 : Nat := 0x81800000000000000000000000000
def rootB115 : Nat := 0x200000000000000000000000007e000020000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 108 ∨ x.val = 115 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 < x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([89] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 134
(br 105
(br 91
(br 90
(br 68
(k 7 12 0x10134444e72811525194e22ceb1eebe28ca7318a928cea226ff55c4444d4629e0680b24978acaac8994d3b94662274a329ca99093788bb47f959808bb42cacc4d521ac41d4d909a53abd081a4a4220428902a3102a73e86d104808e2204be9d226a3256a68813ea9eb305)
(br 71
(k 7 11 0x15a513443b9c41c43d9274f9e592214289e57a1c42d9563d9e46b46cc4202651050223481948712a4795e8ad405922a498944958be209c5db150ea6488297a714e9530708152cf210335475294462614b3ba56712160ef3949d2b38a060aeb)
(k 7 11 0x4fc2347545aa4a32364547b85a7c22282944469027b15eeb518405213ac746487758d34289624ad2f1d641cf76110b83ce503054e81d85185c8d151d22060a7b216eb4f9f4274e94f9110eb38bb498b25161ac3c9d22ae271113e710f683b451aad1034684fc0e4627c76a2c81a028d8a82348b3c88d7496303121446562366b22da3053688d2568110587a2dd6a7)))
(br 94
(br 104
(k 6 8 0x7b44c939e493c141ee5e8983da0e4f62a7947ab449d153c91a454894587cc4c44c1522ab08abfcf93c88546e0a9f)
(k 7 12 0x10742c54a0c9ea5e1d4a5a7685c56422460a8912f38ab45687588b44c85524153e7d0855693e41c1a60e8b24280ae53a053a59e513095ae4777589d83c152325089a455a1d6b90eb48ab49a90144e2a42a25564853f0911547828ab49f4284fa151220a89908908f94551ea90f282a7c415129d3889d2b4af11b49e8a929e43bc4c4487775c1522ed))
(br 86
(br 88
(k 5 6 0xbb274a714e3b4ee2072b0a28568a4c4987593b7896c7898d0a9f)
(k 7 13 0xd13c4a8a62262959dc8ba689f22e4aed04791651989e2c90819464b290514588d688ed3245c94e9bc44688a776a1453c54f33d0f1768389da3fd9331245113c51623c9322cf10f614b28a2e2aed68cbc4e92253a1223c9d24475aa5da1da91689111da495933111a769254bcf164c54eb45c4c1edda788ed8891122aed26a8d0f25489322e6e899d5a2e9))
(br 78
(br 83
(k 6 10 0x3c69a6d3acf91223acaa1d671244cb290da35902948f1649da12f45c4c9c90b2b7c9441ad022147c93d16ab20621f2b7c91b4add62ac89a565363e97a2d1305)
(br 118
(k 6 7 0x24e77226f92261c60aeb0ee1dc829b67e48449e43057592b145f27d08522735559591447144e0a89)
(k 7 12 0x3e47c94420321648eb589d42169d8ed2b4091f1d70b4f9273ad2b42cef0508510144cd4a23e556253073a8713c43e8e244d248f8eb85c060a25e3e9d49c9220fa8144c16ba8b13e5c9053b8eb3e482c1d1610790a02c90a2f920e535f2b112744d2b488ea27d2b41ca241cf958c14fb2510224a83c8501649624954d7c88b82845c1c89a0af9478b12a57205d45c1512c3)))
(k 7 10 0x111089539560d63ca9c53912a3648a708955b443b986256eb1b54e297073e5a2b182a34788929e453c4ca34887723282a7c4153ed1131688ee8d0f93ad4648885c54f9256eb4991b42ceb049cadd7054f9f5623ac3ae26519d28d09d96319234fb151e21453b2ae261f4289dc4bca271518d11f562850e91d2831f62a7591328ce948511449d552ed)))))
(br 86
(br 88
(br 93
(k 6 9 0x1da6341cfe910da42478bb48b9b484a2f073fa541de2a12a3bc2525838da9b09299e2a0ee672f8ef3c5171f4da0c70945e0e9324e2637d1e6064ed4d7891f48c91c1c77cbe12213493c5da97)
(k 7 10 0x10aa720e0fe8575a8c3b90929a9db450a2ad2a276a6bc64a9711b4a8369fd3e4544a64a4ac1d3626c9f5184abc44abb43f93a3c8774a8eb2525e1dd37094bb240a22f9d6854f86f1d64960e7f4d88510aed06b849db2f0ab77a0624eed85c9452c9b3ae1224a6b68c1d2ebd))
(br 100
(br 120
(k 7 12 0x459ec9f24a3b6464963a6308b8a98a2967992d343e92309b7689745cbe8a75028dfa28e731f4589704bcbe3e89a2c9f12e9512347d3ea39284bd2e51c7c44ca33aaa43fa55db3b09511b4a9168d5388da553e499072254717)
(k 6 10 0x930954f8954d896a129cbfd467b22492a126292d3f4929db45424ea970f28d8e20ef4b12f274e51b858ed0954dad497a268b7f89f29c4b83b3da3683a551381cc42a48b9794623c8b25e2711))
(br 94
(br 104
(k 5 7 0x1fe8d2e41daacc96967904baac9b7fcbc5592f13)
(k 7 11 0x5ac4f937233fc4aa4a46c4ac5dfa7fd644abb4929fa7588937925919db510e21ed2f217074aa2e224949e44bd0a4a88985f3ad2a8d9a986122268511e5350b4b9e41fcbb388ab25ceb30a564a0e32f44c97a4a79089abcf29576cc4558929bd8a4d52508b5d98a792624c4de22dfe769ae5e3aced24a971d64baae2641c3ae121bd5eb923c3d8ba7f87976aad2a91))
(br 70
(k 7 12 0x1524a8911d68555c5c48c244b88554a9c789d61e556079a6a76854bb4497834a8e721ee523b6a22469ac0c558fe2ba16ff23697bb66248cff3ad0768853c0c6b4bc5595f131de81a0ee908977a0e75a8e22b50a71c51622cd63c5112222d60e7711597a0e8b3c8769c4f14aaec4583890353b44d608b9894b5455968c74f229c389e248a5e88a2c7594e4bd114bb4626c5)
(k 7 10 0xbb2e4d110a6285cbc478a8ce93ac741765d9788bbad4674c44388ee779523bdd23c52aed1463a88d9d6a33a6221844a9467107547c45da62a7c7f9a2126f11a2698e8a7344928e93aaec24a68a5e26c51123aad6221c531113111263bd2e1dee94884b9c531244f14aaeddaab)))))
(br 81
(br 90
(br 117
(k 5 8 0x2375b47c404d19c93f47e22475294460e8d23e57ac418c3bc6eb6444951de3e9f)
(k 7 13 0x3f9f443a9c8d9dc3451a6b127214ee54a6c1033577815e969dce54d7f81dd3671162e97682973946e6a8126a10e9b919feb113680b244788d9dd36ed21c544a8ca10a409da64c7c46e3e48d1bada7cff3b8649fe774d88988d2163705689ec3a6021fe77ce50246c4e60268cd4ff272818293912f848ef9ca049da269194f2111b3176893d6c57a7e77c8d1b8889cbfd92891fe2559256e463263707))
(k 7 11 0x4691524ef93ebb42147597a3e4e5fea91da7ca543b50544868bc6468388b9fc8f3fdf29d1521ec891c4226773946c46d5efd4685393eaf2c53a46d074ab241d6589dcd14e8759254255661ca48b88ba97074990761c152ab9))
(br 116
(br 90
(br 88
(k 6 10 0x16d1f41fc871de07591364f9de2549da5e9b378235de9b10936a566a13b4ad2faca129576c5421d76344535387d1a31b0fa534f829c0c2991549cceef4dc8c4e8bb4a83b9c491a553707)
(k 7 13 0xa76892383814f235c81eebe47d6448eaf0944c04d19aa3414d1b13e7b9f89fc0429d12d19a88094e5790161a250737c144fc694d88da7e895583d9d49f9a4349453a9f53e48d1b1372711b48e7b0341c29c9b8189b9389b4ad1b13703accfd1b1104fc8ce205144aac389529f9094d46d2714f3f51622ed))
(k 7 10 0x55bb44b936455053e93f48c82a0e7d08ad64ca82bb491a0f094aac411a25d0aed2564ae069f8a4a5c849b65e1b6362472d25aa2cbc5d8be4a52e43cfe0e9558b0c15e5392f3520e1dd2f0546882a4cb14e86d0c358a5c2c4da3d88fa16ab2c52e770f182917424c358c1d2ab9))
(br 126
(br 94
(k 7 12 0x27c8fa6e92a2eab13e42d079690b808ab27e2e26c8b87b22636ab11238a7eb2870de84986216970f6bb9690b809071ee2e1bd0930c379fe5466b2d217010409ed561ed3f17a588da3e47e9e1f2711853683c948dc2487a3e8da0ec311b4488faac9f3d8af83c5eb29510761a1220f2520ec315f17109a69f283dc5221592e9feab2be632f)
(k 7 11 0x3e43e52aab1221565dc5cc329d0229e2222eaf1862ec938baac1269595a9df2c504ba458a274c50a74251740cbd5ec910a2ac30d5653b1483a6a954085390221261aaca7358ab29d0f3510930d5627a6d53a148b840c24c355a551ab9))
(br 131
(br 88
(k 7 11 0x41a7445cb55782d4967f21d76951054e80ce8d1a9092faed2a9313a4245db0d2a970de8189513a30af64a1dcc98484aaa44aa5c37a758610ea91314690e3fd233faf43f87f184de43a5488a0a7f9dd6a9b0565092d5173f96d4150e955d887cac4152abb498bd1e2b94240c69595b0c75b452e85)
(br 87
(k 7 10 0x45d052544a84aa0a2e46fa59c62e2248f2967127ea5c15a2c51055c8499c49562882a556a8d18a5ab24689024d85ac84d14e8a5c152219325424b5102d14787b4bd2124a12e2e5aa5442e7226d59a5c14e2bd)
(k 7 12 0x8297a68929344952f50561ae46497a2ec4ad2618a7145b0cba08b3e4e226cea8aaf45c89ca5e71173315ea148da9623eb65c8bb22ce2c5438c312d61be424d86c94aaa42a4954591e0e2875d843a8b1120a5e993490615e9932525488a0a414954690548c4392aff5e8874bc94a6295649c536b5)))
(br 136
(br 90
(k 7 11 0x5da1c9f9d644aac225de2c49fa1e061173f75a9c1e51a1dd5646c77c8ceb43a6c2c495cf5058184f4da2fa1cb1416364fd3d2c429e370575a7c6893f3b9274bd3f2b73547d1220a9e905ad9f53e414438eb032072520b014d9ec2a626818288511251b598d9354bd059391b20b2724e7ba68448f2c9136448f6054a25df1b0874dc0ece46d2b13f032fa36622a52b09f82c9dd68f)
(k 7 9 0x14e2acee25da2b908730d0a20b2b2ad1b0fabb58bb4494d15788918668a355612e5788754b44c32263c4f940e568da9d1e29c8daac46d4e46d572f08d53861a3c9712ea755c4c4da2630c2f9dea78da1d0ac5))
(br 141
(br 71
(br 100
(k 5 9 0x85af4b0a4298ad45eabca91121daaf2a4a70792a67a44936b598bbc5488712f62d354ef1)
(k 7 13 0x1a28d30c10e613c481538f1619a2c5051989a22acb09a3153ad02b518a06f9887968a34815ac74156d130ca762868a24eb5c86193e6f05393f3975a056b0505aa7e0616b6f3be9a10a2056aef1a3054484096a97bbe2abd04250361084a3a7175d452112a388ab28cc56a0af97ce41e663270ad93cef57a249ba7697c557aed))
(br 79
(k 6 10 0x131344ed21c4c5da950eb4a8fa688951f4824acdab10389b67e75c144aa3ac527a13725426061e495246b1778893ae0a1c4d10953d9124116282a0ddabd)
(k 7 12 0x2b6a90873685f4188754aec3b50e5d9050ee7790568a356a4143da544a8e277a1d7a9b10276a0a40cf10daef0ba3586d43cd421d6aed414759da82b451a2d4b920ad11059586d3c67a9558a9c4d61e21e29e7f1721e0eec30e2b529e7f5921eeb8292529cc514e97b0de229c8109b5a8c52c54e8bcd5de04ad857a589e31f12a44c3c5e961545315a87758bbddaab)))
(k 6 10 0x1f29d15ec9049cacd13254e1dc789f32b55b148e885a5ceb15675cac559dcd182ae44f875cd4ea64ad49389b8190f1571342d0398877ab71340c649db0b4b86f32485bb62a26d3b44df2bd)))))))))
(br 129
(br 81
(br 103
(br 88
(k 7 11 0x92cfc2b66a1e62327212a8c8c4652349cfa56aec414b59f8389064654f3f88bac8ca8a8a8d1a889d9c89aa764b3b2126195749c88bbc32aa56a4ed25688ef10ea93348d538ef082d14ea66c9d39494525528ccecfa494a73455b1b)
(br 90
(k 7 10 0x41d0268ca4889294451610b1d325118daa4495119f8594e868c7440c14566c2c928e89ab7118d9494752584c9c48e3a46c224654c9023acfc5d8758d9168588bbc22c1cc7198871225e31b46844e62224bf78c6c4595b51e37113a89d23432a540ff1b54ab4896488b27f11494538e25652a328a9565125fc6d0335)
(k 6 11 0x40a742231b4aaa43251a0fa996689d9929aa2c448fa8111ad14e84c93592bac1fd331b276236368b4aafc1f5024c91b08d619329554aec949318e9a2888a742592ad)))
(br 100
(br 95
(k 5 8 0x950fb22d224c92541d3a569444993bae8956184aa6d324fd234ec80cd5f689)
(k 7 13 0x162cd1629d16d2233549d12b50b59aa544491a4a9193f4d653ab446d075a93a49c4a93656cecf646d3714d45cd4a5a333b4484acec8a9128b11283a7509af8b516a950764653598a22ad1624e8988b238a029b5a94426d6a569014aa5c98a2280a267e7f19a4e96a41d2a1f65aa12710f24ec9449a555a9f0895a853ab426d3a22516b59c93f8888aca5faff))
(br 88
(k 7 12 0x1592dc4fc8c24a9d328f24688148cb75aca41e67e494cd848b719b358d89f3bc4f853b34b577c6c46c9ac256ae90b74f9df259191b564494feb71767d8b75a85d2de77290cd2d53f238394421429b2777aecd156853ca5251361d57668c256a9719a23d6a54888b344451eb568884ae53eeb)
(br 76
(k 7 10 0x4483450b11414a2cd14e13a5125cfe7fb0c4a8429447fa54ef66aec9ba4a1ad3a2469da0c2dd3b2513b9495191a560e3349d2548d068c767f05448544b79293f88b343f96e9d75afc3d9d649c3f9feb73bd12444ef26291bfd361dc3292b0712a4a4caeb16e2026b93a257eb5)
(br 70
(k 7 10 0x25484cdd5a4a4fb1d68b4e89da529d68afc94a224a43ac452a21c9fa36a710efb54aec1f4a7222955487b225074eb0c3883da7672748890f7610e22bcc444bc6361a2788f71b828f122677cc4ada8e7140423ce21c672d18e9071c41c60e8113a1fc81458731c47b5bb46524dd2349c4d49ba392314f29b0cfc758f68b11d4c5123dc6e22b5)
(br 130
(k 6 9 0x13668ad430d3a444d15c9113456b3f222668c314e61add3a4d4ff444938eaad9119fadd6a8916a9702764a9f5c83c93b275a84dd3f48c942fe4a9d0e24fcbf40ad56eeb)
(br 136
(k 7 10 0x44bed7261a545f9191967e2e4f62dca92e4a2cd03aae4bfa8828ae428afe7e4947dae53ead1359f91608b9a9ac7f4f83da9c3d9fc2fcef8d916895b91b2be49e533f236af90e851d68d8891724497f5f4a67f35408851d63dcd4759123dadceab5)
(br 142
(k 6 9 0x75214a924a5392541cea20e935f881116755b8918bf83a05869d1255c8bf3443c64a7549ab4275720e27f29d6e26a77c8cff0967fb0c388f653512b73a838a247b17e68c94ada7e75ce45bc1d02b5)
(k 7 11 0x92d449f8e991c24a278b343ad7e61a7427f612fd5f9287b0f62fd13713c636b520e928569defb1df095d87da4d7e20e929169d5b82fe0e9d619073a4ff0e27fa7c20e8b26e4238add6a0655bc94a905192ae4495075c98695186277073ad7e9d1164e8b7928928e2b783ad50329)))))))))
(br 91
(br 69
(br 130
(k 7 9 0x48b144f94eb5137688e2990bfa8925475e29d0fa2f4b5388714e8d10e268cfd4e7b132538996293a123394451b0f19cc76b62d44c96a4ad11539c488cdc5391da4a767e890539c4912658a29c992f4389e2b59ca224dc29d6a5e932122774ecfe4aeb)
(br 94
(k 7 12 0xf2c52b453b447110129c9b3e89b389315684f676a6a9da2510914047d1c53e44d5a19b3b2de8f27c4fcfc9aa3b0f539ec345061f44eb34274febf4864a334e938c1c21ea790a260719fc959a0ca7f15392c2d7eeb2563a485afe7229b3b9094754d6521e3f5ff5916b4d988a8a432b242a8cec4296b312265fce63a3a438b345f99a74ad49bc266a53441a27212044dd36d111d5ac04418798ea9e7a89)
(br 76
(k 7 10 0x24ae91363b8e2cd1a2bf0b53c83b23c47b44716692524aad1957f311d23a6924184eb3488afd2192895c84e9334e30724217ec59885ac869a56442d7f31888ad10acd11164b14b58ea241115688d629fc92c2d7e4a44c4f18ec9438c459aeb)
(br 100
(k 7 9 0xc52d48997ead053ab59a1e29d2b57f3f0cd44c774e88d5387892588a62cd44d5a7b24a5491a5a88d27c9b2fd8a0ea9294e51226669c55b150ad3144dad4c6257212fe9a29c4d95a4e92c4eaba5a94f539d8cd2b4ea89)
(br 148
(k 7 10 0xca3a952cd111408bf3a8bf46b1442c514449bb44713a891424d146ab42889dc1c2febb193a8aea12bf46a744d9521e54e4e8ad1d32128e9ba7f111362fd52d11d2713a8793a44de16bf46838a7c5fa743ca9d02b5)
(k 7 12 0x17ec533428a744e94e6697eb5042d6a515fa345a8b5348792fd1a13653ad4628a75aa04c616b2144c2a4a4a4a80a74fe2752685afc1c60ecd3ac746698a26ca75a8c52d50224a54b341e69aafad4ad2885f9371d266cfd314dad468aa49b9354c53f4dd9a7493789ab4eb11))))))
(br 93
(k 7 13 0x2127d2122c44687758c2526ad2a44497a5a8bd74820a7746ad4f20bd92c3c2257aef669050f2ad30c56c243cad5629b091828c52d50219a3c906895e94d2f4408da1ecf30546a9c448959e61e256839f4ad20a5aa244c4f23348924aad316a22c67e8494cfe0ef9f912cd314ad49832a7a5f17a8913f5ec1d060c63686d3cc3c5e879318ce36bfc44bbd3699)
(br 77
(br 51
(k 6 8 0xe92c586848e92c47968bfc589091626497b2566bbc4c8992c64a4dc4284d1f523255e93f0bd42922b7cdc314919bc2da2bf)
(br 57
(k 7 12 0xc52f45fb4468875cde4acd0b55889f02256b315e932ef66923246b53457f1b0828434c962cd132c59284ad374fb34c5538c5262cd688ef13e77c2c879de55c95d1d374fa9d6a790ea5892364a0a54d0b378589b4349dc80af56a414bd53a748396248d7e3a47fac4bf5a8e95e93748d9b09)
(k 7 15 0xcd2fc2c4cd2fd3253a4417e8521ad45fc245aa742634d4456a848c521e4751113b294167e43929e429d1122b25588ad043688cd84af50a277250cd2c4bd4164a17ec56190568d44b79de5fc6c2b8bf2c5054994e3a4b12fd86415a33f425225bcef2fca58e90fab1a3c242fcb13ecfc4150a42ca7468b12351e795a94d4944097b070829dcbd92bac588ea829b53a5b)))
(br 97
(k 6 8 0x11a234852458aa710a1fc8f2fe369911b5f85fc6d6aa9062ca4f62fc8929c93548932561c5264b16c83a26829ecda9d)
(br 73
(k 7 10 0x5cb3448b149fac45f99a2573f58ab4a68c93a875103610a2b1948eb82a7452d2b2d89f7588296c6299aeba88b133466c167ea724a334b19f8c9144734e8ef2fd31256568e95f9b489858790f2770773cb35d6990ff95833656b13c856ca4990dab1416a241456ac47919c569ec8296e7ed11134e864c1d1313a4a55a5ba59d709)
(k 7 10 0x2129f16a10329257052f64a9d09bb34fa335122748f62a642d4c527652315324dc43d3b2b8292b2257aa72225e8792d509478b54f8771f5090f2b54e8889e488b3451d3b4acf24e92b9fc142761e9faf54e7b))))))
(br 86
(br 93
(br 88
(k 6 9 0x438de9b24ca2833d152a991354467e3c84ad460e5451117f358dbec546529a8778da9b0ce973c94d12eef78c944d4ca4d52374a3648e0f09)
(k 7 12 0x289e2930794a8bf24a7da13291371c4b9668838ecb974c4526750a71845abc44dc8745c467a116aea133722295222b95fa344882fc2c5a98b3d24e48c933fe16bf988a2d44ef7883a4ca9109348e4a48c9328efd83cc652037b16a285cc4496a277bc63a25477a2c4951d336a27e9def10c53bcbea88ef4588b2557e2d44da548b66853e4693d15d23b88a64545d60994a94f319e9d2bd))
(br 73
(k 7 11 0x3ed090f11464b1d0ea4251b2914e68889beca7a884a90b3d3367f111a24ca262a245a7f1166b148e8959233f88911222475e285a650910794a22fb3f88acdc8ea6a88cfc8e8914c65288d5c8ea230745afc4b8a8a7f293c47893f3286575c459a05325707369fd7eb10fe07b929f67f25e7e0fb67b34ce20f3120eb122658a5e1244ccd135446aebf459073c53ac9)
(br 77
(k 7 10 0x1c4a71291d7114c947107b2c8c8dcd4494da75c4562cd132116495a2993c837a46146229966b14086713450e1ec973ad2a11e9106592a0e975884252eb1345d2bd11b98923788f14c4f223683cc491bc44b8f7114a9150fe4e9ec4a9494c4ff076691541c19e4a84a5d62c9)
(k 7 11 0x1354445c85cc459a9f17a3163a2f66a2e4cd88a9c144289c57a4c4f1648bd9e9d226478b244dd1f116688d0fd1e2cd4f87d13566944f60519acc4f12369b8cd9fc450ec9071262519a8649543ccc58a1ff1321e3abd5384c91a26b6b4ec632f9ac1bd325e88d9a88d9259fa6e99888f126b31649fc235222552517a4691b64cde62224eb88c2d7e8b))))
(br 116
(br 93
(k 7 12 0xa90eab519a12991a9b0b09522484d34fe3d92f27089a6bbd6a9907d11b36c94ef236849c5364b85445ad6636339b4974aac48392e247014c89b13707093c2506975888326c91c1c6196a895488ccfc972244cc8d4ebd)
(br 97
(k 7 9 0x53cd14692a2649fa468525d7aa707111b53a350a4546d3f88d12b2b12a9b4bac42368d9a9071129fc6d2a26c42a24298ce9713645c1d7aa911e49d3211f3549c3d93584d1c849fd2e27f1b256972228b5487f1168f24688c1c4797e4fc953fc6d36b5)
(k 7 13 0x4453e252a709d46ce24951547ac424a9fc4532cd4dad41e49d92a1248d4eb924241ce28087ea329fa048cbfc44cd54e2144f94e3be3673106495327f19c459a28492326b1b5392123c77c6d6a8910a4e925345093f8aca027f5a9ec3391e3d93f16aef4048219c7b41a5c5ac1d36bd20e27c995a89a9fd0b54858ad42f4fe85a0c8a81fd6ab12f6472516a48d7b014d84eac526bf)))
(br 126
(br 94
(k 7 11 0x892b298912a70ca839291533124b014d94f1029aa6c6561829ce244c544da0e5ca1422445b3d4e65aca1c9884dc1e5233a0212e3d99e44a9c8d92e8389d19cf69baca543ed362648b4f87b2644c525aca6a7153b3410b254d8c52247f33c809353fe630b45880aa586bf)
(k 7 10 0x4d4c9439029d254498958899219a7b25d32c513205198a659a1074ca6c4ca164a51b67a2d7e222850c5a4a02bf20e0be22d9f118da5586a911a4c845a368511a4ca543a843bec67a0e8b4692b49c88c6d32bf54aec17efb10e5fb0d1a186c52544aa365217e6793efb10ec310a2150e24ccf66a9e22b9))
(br 131
(br 84
(k 7 12 0x9b2f4688957dca46898a5ac744a96b1127648d7a1064aac69a16b3116b218e8bf2c49fa1c30ccf95a56228517a1bc814a511324379925aaf50e30c679871111b61b252a16abd6688abecd112ac3236b5589c45e8835f99a30cbf17ecd0e232af68a17a5899a715a95b6284d8675da3624c9b106468cabba8c8c619f7290c33ed36458c949cad2a99)
(br 88
(k 7 9 0x83252933345d99e78a549d8c324e5624c47b0c4b97661a56a28d09d30e760754192661a74e21265dc8c2ed073b42c645a8b5269114ee4a494b506d5d9115aa553218664a543ed3abd0758883fb264acd22251c4fe52c9b6ad4e29b)
(k 7 10 0x8b1163fa6c418e3190fe45b14bb05957b1910e8d61868ca5260fb424eb191f6c54fae4888d14463a2fe52335212424c8e2c917e12a38b34bf9fc442f4e2254cda38f1484950f24a99a7164db5362fc9092a5fb0c9f07925536c917e2fceb1c6529891d9084acfc8b88a658ab5)))
(br 136
(br 90
(br 61
(k 6 9 0x31422d12bb26a628c542d16972268292a2559a415133351662a9c0fb0b315169f11b4fd0e46d2a3c88f2363ca7c7f0d13fcfd9a9b)
(k 7 11 0x12ebb26c0e69f4d9e44ad9e10e5fcc454a16cf21667a7ca68b09529d7629c53a7c859decf4585fa349f4dc6c1e477cfc9721d7621ccd05dcc4da759e53f4d8bb26cbf216cf2d64de16534583892a4490ebb17e112bb77a2c4f97e77a6e369924e334759e44dcef98c6d3626c49e6267c6d8619e811d4778bf85a65168f))
(br 98
(k 6 8 0x1f6b909f7d9a26188b17ebb12a26d9a2ed7f2325d32a911a2888b25d1e25c85234192554da54f62a23367e3be37230553f90a669ec9fa5d32a7)
(k 7 11 0x75ac44f87597d4eb9099064b3df622ceb33d32bf067a6636c35482a33f6185f9fcbb67c6c5d99e67588eb2147b11219e8f2ec935fbecc35ca541d4954c97629c758399f4f69f5c853a4cbb20a9b13e4c5450e2345073f4c83ccad2747bac4c9192a54e5db3d62cd)))
(br 141
(br 76
(k 7 11 0xbd112a70895e98a23444b150b5fa2c2de7b19a9f53962246cd13e77b256a1fcb516ab1334b7a7e779ec6696a895e844cec98c2c548ff235fa6c44a622d51e12aa9136b104fa8a9e7e08b469fd7e2c445aa52767b0c448829622fc9c2a4b1918c52f50540d467e23a85cc45489558c8d7e42c58a559e534368f667df437962225375929aacc2c62a4266c75debb)
(br 71
(k 7 11 0x5a9056283a93540ad59e19ea90911c62a449251c59e9f0c52e9022066a0e33567a9d7a8b1051a28d5a93b4d4cd588713bc77bec7b0fb4266e9290b77c557a9b14d12aa3b3d3a475050febd538a3b3d62c3)
(k 7 11 0x4fd0e5fb0c5c9525397ecf18a5c99e29e262e50e2d4b95fa345d97e2fc5ab153e14e54ad498aed9e10e6797ea91029d61c745f89d2fc7893a53cfd860f6b54f861a9d9f05043b0c33d16bf5489516aef246bf4d87b081a8a6268cfc9a89b91bbc548a94d516cf5387d22448505679c43891517f2339a6c90a2a10e62112714ea0d3ebd20a4f8bf0db3f12acf0369fe7e2359ea76182fc8767a5576b1)))
(br 71
(k 7 11 0x26a9d05111d689e53225ceb82b14628794f83c59f1d085a6a9f7599f054eae43c53e33c67c152921233d3b353a86794e42cc54fa2d022168b1169b10b45a0532b5276212a70c54b87167a75863150b2624b87167cd51625c4eeb3154daf42d43cced36858262655ea6c7d8bd27536c34b893b0d9eb1)
(k 7 12 0x8b1ec75cac532fc758f69b2ec5d92b34491a6d7a26c9daedde040c167e4ec75cfd4f4acf2531d64fc793da6c4fe0a246a6a3aeb1ecf2d162a9c5d9264b8bb42d9e19a5ea6c4dbbc3cc2e46b11166187b5d89f12e3d916bb628bb22d7e216eb3252307f64879379ed36b5))))))))))
(br 97
(br 141
(br 130
(br 103
(k 6 7 0x2e66ab108b47846bc546b5136bd0b5a8a428884d4c63fa15629516223c9b38842d45274a84dea25666a710e29abc5169d)
(br 131
(k 5 6 0x47cbb13b1913ac523e43d769b27613a8b09ea32ee7eb7)
(br 68
(k 7 11 0x2d45a92aa33c44caec28cee4592a7b1564c93a5c92b2b12a4ea444aa9c28d6eb785656d42a2c42a4ea38f84dad44a972a32dcfe28c5e92a7f5393518a5d16ab716a4a973115dcfc2f66a9396e18a5ba46c249c850de5ba46a224e992e43f8995db16221fc8b214a36885aa8c51b444fd6a28cb74ea2de35b)
(k 7 11 0x4a8e3595b536b5122b10715a89b58ba488a644d89b2c522345324eadc6297e24438ad4b9264ee25e774ac9b22248afd2a25e8fa345ca15a22e44dad4688a3388bb29d728d14655a442fd2249cbb88a542564e990914aa767e7b))))
(br 126
(k 7 12 0x4e86d33c788bf17ccf98aa43d83ba1c959897e4f4bf67ae51b3510e5f92a2744ea1c4da543fba40c28524556bf3d8a98382fe62a912f39a9d9ebd17e5388d5196122a21d8af154b245c93117e53b3c4650e5f946b942899262262a99fa1cbf6293f27a2a67e6d0a35c9ec194691369954b3d2b11)
(br 120
(br 98
(k 5 9 0x2ac2d4ab29c8f40a1cbf1522fc2149baccfd571113a53952c9)
(br 90
(k 7 9 0x3a4ad9168f11e2fd6e9d1625fa6441d1e5f83fa3c46b3c5bafd1623cbf22a7f3ba8c4c8e2519d25f84ccfc38cbcee9b0871fdd24c8873a488932bf458651127f1024cafc4753532b3d46193491464ccdc749c536a9)
(k 7 11 0x28c51ae422aa33e90ab104ecfaa38a844adc9799ea33a91527e8acecab09e4393651843cdc83488a321d4f4d15b4594e4d89b438a751b3d0aa91da8e8c93b41c5371d23a5cd94ea07d54ac45b9022b6cf54c7440952688555651db2bb50a3b45fc7436c9c9b17eb79283499222ea3ada243dcfc1d6b653c8c4790e5f94658b3e6a9d)))
(br 125
(br 81
(k 6 10 0x7d2e4a72349d2542d4ee54877255765387b27cbc44517449173d93545c4a953239f9fc3b93516246993178aa0e8f2224093a444571173d9fd2abf)
(br 63
(k 6 9 0x17e2fc4ab3d022a495888b509b2559ea97685fd345ac5ccf58a1422e955396a08acd52acf58a3c4084aac6462a5922c464a6c1c495a8ad40f7459fb162299)
(k 7 9 0xa95e88555afc274b147dbc21519132a93165ea711a12b355a8bf465354e81954e43a144a90e53a6552cf0bf5e89926d6a25f5b16a4eb3d562b28710f2f2fc4bd3f43b3d526719e14e438de2fcbc4a936cf428c518a5f0ce438bf2f10e4db3d32bb)))
(k 7 11 0x176954744d88726c8b54af419ee94691e10abd538b108144ad45aae54607641c6440916894e85aa1467a8cb117ae94d89b27a4d9ec895652a12a58a6c4685cc663e4799ea3042a0c9b5889dc7ccf51845cec4590f3f1a2a8b3dd24aaa60eed)))))
(br 135
(br 126
(k 7 10 0x262bd32429d923e53a6b085ac8216b2bd3788caf5022b29b274a92e66a29d92872b22748b378f94fc9d4086526c5c9ec45a3e6a950913c44d5525ecc65e2f44ba63350ca1c51b290a9aa8ca96be52b2b)
(br 131
(k 6 9 0x9b212a7aec4e9524d89d10ea92d8b110c9d4b92d0a97696f3f5d876ad45da7a2660ab70cf97a7a3b52aa945cec90a0a08b4eadcb1928ed4145bac57222c38a5c24ea2bb0bb498ed45aa52b2b)
(k 7 11 0x32455977270b533a6c5a92aa9126176974c5fe1764dc8e02c508294e974565620b2b13662c8d332509997a9a2d4992a4458d69d2c42428ba694d97c04a6c167652c7c9521134b4ea2e2626a9d2d42e4a79fcbc4c9534d122389a30518a315054e8a7a6be656b7)))
(br 93
(br 125
(k 7 10 0x1526709b242c59f99e254c54844a86762aa33f888968879faa448e5ac549e5e9919e4265efd1099784ad2eff12b4db3ec62648cac44a92656438ca50ea90677fa6e7f071522a56a469074a8a912e95152468a95a8974a93e5e45c5aa4a29e233f3f8631020995a99d52445074acfdfea3)
(br 145
(k 7 12 0x26a4ccbc978bd4266a162953b4968f6bda8ba44b58ab71e2484c54c92118af1888b52551906796a42a90b990b160e2a426483ac65a84a542c66a4d8b11d49954ad43389921c755453596897a6e12bd74d8c33dd20752dcef0997c9c4ca4a314f1888f109153932c55b89509558932b5135465517faf5d33f)
(k 7 12 0xfd1542de0b3f1d27e96e8b1024d4789f2815184892af91f2814d5fb1723e22d9e3a4b112a6297478a042c63254bb446946b79fc1c7e9d212d4a8f14b56282c444abf45c92a969fa4fdfee9b58fd1e219dfb6314e5ccfe5e3f496c9d3f25a2d67eff5b8679dc12a8b5497c07d1c516a97f99e6713662a5c264956287125493549251c43ba553631454936b55bcfe0f2b)))
(br 147
(br 81
(k 7 11 0x1512747e9da5acfc1ec8912acf9a93f1fb1533cf92750264c5cad99e7c888a0ab522282a565a33cf94e81d6b6ed12b250cf76ba613130f11e2752029933e5e2141dcf6b51f29588854ad49574c8c4892e3d885275f23b4b52543a96248d332d09932435a04409d56b0909e9d97840ad44093a3252a7cc264a2344ea0499325fafb)
(k 7 13 0x2d49d4796f2b11e0f94ea3e4a2a49d7ebec4e84ad3a84be4cf588fb19e4dad53226d131f32b888a97e825536b522a19e462559eb112b4daa5d218a5aa64a92263e6569d5b9fc2ae2618aa90c527ad4b17d92b2ac5a9624ebec4156a3ed6299928952c5134ae222a43baf42053a957e8ad8fe7b0fe2c59e9b0f71315211e4ac15625acadd297))
(br 159
(br 81
(k 7 11 0x4d4f940992fd135204c97ec5c3f435adc54902b92549e4557f071d209b4ad3454a52e97f9117cc8c292928e2b53b84287d1c49e9d0e21c51a3fad502071278fe9d235a24951120e88a342b94e5fa6c889fd2a14f210ff293155ace47f9927692b0716a4ac455213a5ca0488aa42065288a55fafb)
(br 75
(k 7 12 0x12afd1113a47492afd7fcac1323d936f18885e9ec95ac41ecfeb5256a916a5ea6dd32318a0a790b165e132c50a762c86220875e895316232f7ebec4392a829622144f2c68e8f89526c4ab14454c52e8e2748714aaa44dac42185898c7bad8638f8b141526b9958bd4144d9112058ab51114a49343a424aaa416a432330938ac5f707)
(k 6 11 0x3a44bd52fd2dc7e96f1f05fa749e1daf15a8e92542352a7497c4d90a8fafd53070b52a6227e8b574a5e26c234652d4852f8e24aaa60e12142a6427a7438aa56f2b)))
(k 7 11 0x2a496b147d91f4acfe4d92d23d8b2509489b4057b2d26a2c4bd4dc26461632d0b690d444d56a7111684a34a989ba47d87fa3d2f95bf41fb15458fd26a7ec54f98b854931a8916b51f29d097454f93f84ebe56f251094b876a2e2ae989857e4a979dc7ca2a7ec5df63fc3449f2f1fe13e5f3503f929264eeb51fe95748f192d4646a3))))))
(br 81
(br 117
(br 91
(k 7 9 0xed11240646b5212928ee222890ee911f43ba75dab90a78da462d60e29d2514e653f8b90889f60f252d53ecd0b976851e268b10548c94898813ea659a1f4494d69f1098d947899dc334f18da268b4e8814953713a44647011163bc4d6abf)
(br 90
(br 136
(k 7 10 0x11744d1f123a2962254bf8fd44256461dc8b19b3f8fa6c89a3e9191f9ca360a738a2c770949c49e8094e879faa43285cbc6c604fae4f653d8e2e19446a543dae4416a6a78d95319e57d1e27351629f868ac480932bf33c3192d35a7eae08a38b3cca27f0146c2357e67c4cf727)
(br 118
(k 5 9 0x19e712e445c7ca8c9c5793e1022b2f138cd427af14ac9c9eaa59f1b0954691d10f3b4a55307)
(br 64
(k 7 10 0x11d2530707194a3a45d1fafce441e3a1730794aa433ce2414aa414828e2679f8478ee5fc164a4744797e67c16372712a688954250a23c68a7caf1e284b3ce21738fc04a72e49f9058da2e334808f7738f89f2bdf67123e6790f139c89b90e631768f93e584d1679c64b35)
(k 6 10 0x414b12a4898bf8da0e8d13e0958da4a9f348f124e33e27253a8f14048094e89b444c57e7887b29c47bc5a31b468a911a42b444690b3958cd45493e34467bc51a4c8cf27ca7588752664b23))))
(br 102
(k 7 11 0x1113e4912544aa044452acf09fa6d0241d2a991259487daac3e9a29f888930fe8124a4d48ca6b118ba7e0ab91169291309531c9c9aa23191f6a95588fa368b172d126b254f88144420caa2232531c9c8d88da562291a6c4aaa532bf0688a91c62e657c842b44fb25a78c5e6a44c4fd02fb45e0a20c8512d4d5e27d9d4689f68b8a73ee7e652268bc16221f66898c9b2a63627cfb45c8cb460eb1)
(br 92
(k 7 12 0x12715a4e944254f67f2bc26abf92a225689a9dc5364e9508dcd45fc9d1f3189fa3e77389527576aac4952a9a9354947d9d49aa56224951123692cd44d64a9d829274d49aa549ac143c505938f12b49d9ac948c90552e4e46505236f19a9d5da9f09d2b53e215a2b1)
(k 7 10 0x22e8da044d9a29d26a45c89c45f2ad0fa7681d4992367f1119e1f49541e7eed54891a0e8d111469627f20e78a22559631f1271114a92738c5df2cf56aec9283ee22ab2228d222991068992aed5487c92544e2249ddaab0ea49d2a4d64a9f26a88a269ba355a2049abecd11a2851a3271a2f111b071320d69f938814dc953abf)))))
(br 141
(br 103
(br 119
(k 7 11 0x33488ab4ed19a3b5114aa6413f53c8e3a26278a3438909335120ca8ad8482335e2819a9214c5151944495b1d1314aa65da4d5314f43e95a449a48e93d788874c994a788ad43e93d2229a9956a0cb591031707d2154f2316a4d94f35669171259188d9ad255ab1)
(br 118
(k 6 8 0x26c8538aa454a544493156b2453935544e21c53e1e2a74593149c0e331105e3354a8ad22434a549ea9d52b5)
(br 130
(k 6 9 0x815fa744da2e09b92a04fa539a2b11a24492a4e51a4dd39388d112b11145496ae2fca8a24f68193842902cd0bf40a54712b22059a8915e78b466ab5)
(k 7 12 0x204fe4d992588c926453936b16688144454936c94a9114748d0e21f4714f9a20cb614452b270caa6931648691f6228eaa4204651929510271ac8d10e24a912c9988718e864a24205127166cd56af11092066a2b45366eada543299a2fd2a9929e2242453bc478a74cd2b592fd))))
(br 61
(br 100
(k 6 9 0x1db3b26444ad4329120af7dcd478bf55a1fa78ab57e8b16a1c55a9f1e23c56a3ec995f85fbec5fbc66a95)
(br 91
(k 6 9 0xd111115b4fda3056690513e3c4ee7576ae48e8a7829da9d14e3891a27cbf8e95b889da0ee891c4449073ea0446a0e4beb6214cd9fb460ab5)
(br 95
(k 5 9 0x2b488a544fc916695a4a91c8284ac450523a7c3f8d1255367ea6420b134585a933114a9a28d)
(k 7 11 0x11141427e6a8123e444fe8d056c9d3e2ac5aa655ecd0ed5683fad502424b53b43c5115aa349fa3e3fa652a2b49977aec82a22408689db4d8f91123268c141fbb67e3455e222750eaed778b509a9d5e21d5df1d12a6696b111e288a3219b5b494fb27ab53466b051de2743c9e2951e2b5a8a4a4442d697310631fe6af13abb53eb9))))
(br 68
(br 100
(k 6 9 0x9da2e8d274cd161292f13894eb50b753a2c768917d85ba34ad8aa7c3f93e5f9e217f3107f5abc64e95)
(br 91
(k 6 9 0x3bc66a644d53a66c24d12da0e2819aa222bd2f2fe3a4d43294f1d2631177ad45387729d6a2d4cd445a30513a3a885235a2ed)
(k 7 12 0x11d4141f668c14aa7e87554afc19b09344fb9a87da56221d5da344753360ab91f63bd5a154fd2a57e222ad0358c7117da55721e31f23caf11e2055f272a488bbd6a2763aae5daab16d9aa2227e7f23dd23c54e3bc1fca74091d1d51177ad4788ef8e87588aa5764c4849f65aa045ac4482b457e8d0ef5a8b504dcfd1f339113fa5418ce988bbd763f49b10568a357e99)))
(br 131
(br 40
(k 6 9 0x11d11a5d9725ac14aca46b107f5d972ed13e3b4b554b249d89f9fc68a771f7694713f68d643b4d19fcee0ab7)
(k 7 10 0xb9152b517e991362d552b1152c90ee4197232adc7e8ed1da5a9a3055b8a92dc8f27d622d49f1da5aaa592250b78291719a5bc145bad5622a4b5649642d60a468b50d146afca94c82360b4715246d65235882c48d3faec20b192a53eb97689292240bf476aa5924ed1d16a4eda30527698bb56e35))
(k 7 11 0xb919a235762a4549d44cb365e0a75aaecb93f881234995f8914fbec13d4e324b9769a21dd6a0facd3444eae492ab474ad53ef113a3a96a10e3588353ac59aef0b0bbcacbc56a2b478ad51a3ec5a8b59a8ad8bbbcd111e5783a8a743c8d1777b35621354696ef11312890220d633f1624fd06ef345da1c4952b42fd9a26d6a21c8f568b52b4bf21becfd09b5a88722d5a136b50eaad21bc59315)))))
(br 125
(br 100
(br 147
(k 6 8 0x1dc7ec5426c979dd6a2349f90992a557e05792cc55a7b0ea6693e44d0127e955f95a1dd395aa249a92a9c8589365fa74959292513e3187f27cf657cc492ac55af9)
(k 7 11 0x1163ba7497a7691b343bad44c97e951234ed3b1909583aa419a8b1f34b19b3f9784fe4a2fd2a9b19b1983c242262e15eb1668389128b0e244cfc9dabd6a15f45a7e579c55a4fe4a0ffafa9a8b89515246d7d1994cfc204634d83fcc5528ccee0f151019f883880cee2a8d3355e4455afd))
(br 93
(br 145
(k 6 7 0x25488b34769f2ad2a4889074084da555a41d528d1099f8fe4fc43aa5feb10cd4089fa6d094a92154a4e99)
(k 7 12 0x8d2528124e4967eed0439fa4ab116a4a952335028289f9d48388893c144b5df114ca2458cc61d4ab4a5de24c1dddeab095908630774992131bbe7e2327e91a4f3bc2c4999f98e137397a5c2a67e49492afcef9384c994911df2d15a4ac265ef925e198b68b18c8b1236e73f3181fe2f4b0b98ccfd2707))
(br 95
(br 73
(k 6 9 0x3e51546c4c19b514d4c72322e45d1a22aa6c5dfb4b1fa4688acd48d22294bf6e6335351731991cfc4f8ee9fa9a11b354154d4483abb49991a2a2b48092a4c8592569292a75f327)
(k 7 9 0x91cfc4e9fa92c9c2b491a764e6b13f19a5693b27359314547e9533f20a4092576c9e8eab24694892b343f8ae954d891c85521dc6b27329939fa9916a548fa449073f48127f114a8275f33944626444fd534a6a467ca76028d))
(br 92
(k 7 11 0x20483aa484a4e630a59ecfe57c5c4d5da3b511abbbc15275948a92548533622768953460b3f112222a905acb622efab9091128f112af1daef938ad3442056a4295a4aa5c829da1d622899faac9a9114145489d9ccd5099f8ed4164e494fd41e969f24e21442ab52e21442c660eb1)
(k 7 12 0x91a3491ac49a9152be5210b3549e5e83a0426b2daba7f112221d5f2829564c91541511222995a92513f2195e26cef92c5424b274bc68c8e5a09198eaea5cbe120ee31cbd119fa5c45e5a081328b238c164e25b3524f05978a89d622f924620ad18c9364b53f21d520ff3f31c1d62cd)))))
(br 137
(br 147
(br 85
(k 6 9 0xaf2fcef1115c9113b57e3b56e89038c963e77a5c92c542bd9a0c63ba4d7ef920a28a4266b537ca723b4b1ab717888b5274952fcad3464a2d5decf)
(k 7 11 0x2c493162e922a7c894c5523748cf264829f2778652b4d167ac44c9a2204d167ad4225de25d62b90992d502274ee26a8ac7d2f1c4af68adeb66b15a334b719ab90fa32882ce51144ad433e2ebf408ed2e4278c98f8fe4459eb50929fccf8bafd2a16ac9212275da5aadca5afcee22e76ae5de7b))
(br 165
(k 6 10 0x970a89ff1d5acc47fc5468be42659a5abbc20a769ed353f87b454f95b8b1265df2526a2e49aa52ef4b81dd725bbfc4cbbe463362ae9)
(k 7 11 0x22a8b076c566a77aac1f268ac6762fcd13d8cd458c90f68aa12bf46864ad4a8bb43fd6a5faac3262a7ca2d521123dc8c5ac5455aa41129d3d956f9082a25159d88955848b3482ad4f6d11114152142512335f214e94be468bb484b262a8b5b87ca2c4a56e7b0ed3d8b555ae5df57)))
(br 74
(k 6 8 0x20f294449aa4eed3e43c4ea4d4b5409dacf202425f23e5e2213518395149e228d1079092d78a121fe7120f2119ef120f09a88ed3e47c8f7113a64e99)
(k 7 11 0x4cb34234b1848712e5da9294ead2d43a96e5883897292ac55a2c56a770ff3e8849d5724951724e99424a8bc59a3b4f1234426025c90933ce292cd488c9c808fa53add6a8122e539320ea1f62a670832e4eb514fdda23e3f92d67d6c3f8ff58a6d6aa9))))))
(br 137
(br 117
(br 91
(k 7 10 0x99274ef27073a992d424c645d5c4589922ced3fd7c17246a457a23d562a526454a9147ae95f8a9e2c545abc4f60a9a8276973592905264ab22c94a3b5752c1c5f3539cc3c28f254e85ea44f64244ebb4995590b10b485520de27a24651dd324ed1d16bf)
(br 136
(k 7 9 0x2bc2a56222e5ac9d1f55b342568faf90b57c568f71f5592b1ec45c7549ab55eb90a93343da5449ab57223cad28a45e7aa3a5695588a388f93aac2568e25e4e7b5ab3c588cd24e85a548d5588b23d522be8d0eeab11a8b568abd141ed5e2730b45d1d32bf)
(br 141
(k 6 8 0x19eab2bd1d17e668cd11abf4c83b4b567aae4e2049962c145488f5884dd1a8b56858c148fa1ebd085a98f6cf538a39ed5e17258b3c45afc3b90f2fd16ad12767a3d5735)
(k 7 11 0xbd474938579c42acaf8bbc45595ed162be42bda251df735067a056a4ad72628ab5f8b50ab9394785afc68845aad7ec54c8c518aaf0712549da3926cf12717e8fb15f2116bf76aac93a16262f962a641fcc54b89aa8e91578970f291558c54d50b45af55b25))))
(br 85
(br 141
(k 7 12 0xc51525b8a95e98a8b1de4d45ac465a54abc1172f2bcbf9a8a914eb7788af768b53b4a710a1466a88b1442839adc8544af5df3105ebbe6a2bcef76c5451e0a7689d2543393a4295e54ce68d10a11e4a99d6a5798e6a08f5a9a3059395323c77548b554ddecf)
(br 135
(k 7 10 0x2a64ea9c2bd12b514b3995ed114e54c27d6d123e489629a28b09dbbcd12d8bd0937cb1516ad24e4266a3448b628cd2d47ca02c54c88494e7318a09ea73893a8b5bcbc475e21c4c533e0a2b5df25045ce57a2535123aa93bd2e8a9512a59ee9)
(br 147
(k 7 11 0xc5162cf1de13268b15f22d59f110f984a3e24c9d5fadc829da4557a256bd588bd315f24247c99eb106d3b4f933d63254c8ed4549ca244c9da265a2f95b9351de2c5db3119a62be4cf88abc5a98a18af90f967868d8d272f5690b18a990f93b4e24d4ed24d3a85ab64a2b4c519a62a6449572ed19e3be5a4ad5eb53462297)
(k 7 11 0xff3bc8598a2b4c577c94afa3e7f9dee90ad89567cb5218888945476b3dd22172519b110bd44a2ae9112b70ed3e56e3b5d21725fa54c588964778ef989f23a62ab10f95bc26ae314893445f90b3bcc547868b14b95bc9477ad22f5128aba696af))))
(k 7 11 0x449df1b17a64a363247b88abc928448ef56b2426b3197af4444fea3afe361d4bd2227b111628989d5922631b4557aad1522a6a6485399d8ef3da169957a2c0f921499588fb13af956afc3b57eb793a1e12776a0b251a27794576c44adba5150955f9254c90519a99889171927ca224cd5c32462be64b4b56bed5e93)))
(br 145
(br 93
(br 91
(k 7 10 0x83488e940536bd15a498cd2b466ac4bd4dc9416277568215026688174a6d7b090b110144af536b50ad335f24091a2042063a33506892357aa718a668da0de9b0ea832d4668913296a3e5013cb150214ee92d55215a19ab544925314b5359fc31896cace62b490994d6a70a22a8ce1bc6718d9a2d455214d69b13d87ace3a4f921effa98484be659fa0d7a99)
(br 76
(br 98
(k 6 9 0x3c96b3f43d2d1012a65b1113187921b19114845f937019f890a02bd96cbc5461e4443aaa4bd96c1c88a4e21c7f17eb25648726e5e26d7f1b)
(br 84
(k 7 10 0x12f3a420c633ea144d92f539073a5066510e5f95174841ba441afcea29c4fe8a831f50aed05f1c50e328bf1e2e93aab446cfe20ebf1575fa1c968ca9b3187cd1457994e64982fafce946c96a3690a8b0741a5417d2a17e83a543fce2ad4384a99c8389a3a4a27f0da4bd1b31a1d36b5)
(br 133
(k 5 8 0x4451b44ad42d65a74a364b64abd07920eaf909571ece9939110b1162ffaba970796a3695)
(k 7 12 0xcd0ad334c7070e21018ea256a8119aa2a12808328ce9b9286795efb8daf41d60e213554b57e20eaf0c6ad3c8a6d15594248da124052d2a9cc444f6aba36635a884c6c15f31425455890615eb131c1d1a0e6650d64b5072231b3995407f96a1f2b8392d8d95c8f9fe24e569f99c8887f99eae2fc1aabe0e8d98d369515a2d5023a441a154506f1fd36b55e833a6c31abc18d365893176c6ca2a03113a52b27))))
(br 86
(br 73
(k 6 9 0x38c5d25107a490714976cbce29298ca699e4397e42448bb5d229687c1d6277077768fb25e75bb50e545d2a91078b88d3e42148d97a0eb18487ca226741df61c4469e2b924f310ca46c25da95)
(br 94
(k 6 10 0x951f32f10e3eced4ad440c23b0c3254b8710e2874d841cc6614a92f46d4f312448591a254fe26a85c952e254710cb254d84252e3b5094d8ee921f72d4660eb1)
(k 7 10 0x1c52aed111152ed4d84dbeced4a9d47ca364260e1e31b173079e97e17238bb44394ea9109388c553be65e41c2d4ed9892f41e12711daf11f3114aa343b49aa172510ab93b8635252506397863839dd2e0ef093b4424ee71067994f13bc953613685a1c45d0927eed3388bcb50983a367f22e46df67691b4bd078498d2ab1)))
(br 116
(k 6 9 0x464216a25133ddaa92d44d89325d0a07738a6d6a494ed0c65147d41d0eb520f094aac484a0e42431ad52e549074052512b0905138bb480a9283ad5362249b4654ebd)
(k 7 11 0x54a349799ebd05f0cacf2fd2ab11621067726d1954bb419d199f8a92c42d552cf16aed90876aa4b52c64e17e2556226d9efb8d8cd314a72d4f71103ed1ac509b38af55e12a5ea6d6a23684a169510e3b4c649892af4ed0eeb54d896beced25ab54248dc2d2a71588fb12ab543d1b22e254b110ebd7d8b1255da136b1136875a9c55307)))))
(br 117
(br 91
(k 6 9 0x2fe029918a669015ea9c26c9980ad45884fd357e10b2109f39936bf5ec247c8735e85696a9f26480a744e8912157a9b5f99b25)
(br 136
(k 6 10 0x67419369515a1524295ead24e789ed2ab91322155220c7b1362368354a652a2555abf15a15a9f5c82b53e4d9d453a1562cd13e538bf13f2742cf63344a88d27e9980afd36b5)
(k 7 12 0x4d50b314a8a1662af41c43892230a557a9b19a9304dd2d7a6689b5f8bf858b512a66a9cbf62a642c5062e4c52c49a98abd33d4e19e5faf53621649ce629d36b512a41ac493a16bd4f85eafc78878ae5da49d7a9f19a678872557a33d629b56841aa4c5085689275e96a9f2bc2557a12acf5889f33d9a9b0cd2d4c50ed3719b252553641afd331b)))
(br 125
(br 141
(k 6 10 0x589727f0cd77a9c3dabc6297e2fd1a5881d55e7b13e1fddead6485a9625fc9c324fe53aa43bcce29d5ecd4c8ef1de732bc4f97f471de57a9d7a12a2bd9a9915e5499aad0bf13f595ea159e9b)
(k 7 11 0xc518b250955e9622c526ad16a5c89362c4416a994dc9c6299a15124b0babb34978954bd2566a6d274c849532cd24f2f2224265e2a4bf254cdaba4e935681cd2a41d8c162cd2f466a65363d875126cf2f454a66af214260eaf))
(k 6 10 0x41c4c84eba4bf76c9c6299a3b55a5ba0e3bd32af1625e92d569d22dd075785f9db1117e80ba64e1925e89957bb4334995b92d4c56a2d52d4c57a262bd3f8cd9bbbe369b))))
(br 73
(br 117
(br 131
(k 7 11 0x548a8cfcb15683b67e57aa42b7299fa2e45c9929a87bb6575115f0b4aaec0ea92bb4f2588b13b4949173b6568d1daa925b0b4a82167f1925b0b0b1214fa76ade0ab90f2132b72bca917654a544aae6523448b9a2714963a01ce96774cadc389e24fc712e4a9c95024aabe0ac5)
(br 91
(k 7 10 0x18a6686d4ac6319a4e9de0a9919a18a992760b2504f8f11dd3b055cbb44a48ec15259f905535251da1db4d5c84ec164a77a58a70e253857a057305958334e2f93b49ea4258d3525a9c3c57a4a4c9160ee4fc9ddb0b)
(k 7 11 0x8bbe58a8708b9c422e65389a278b15f2cd22e49d1718d9a1fda24fac412a66ca4ed216274ee95c157229c4aabc43c8f559174ad4e99628a9b14939514c4f1769325ca54cd56c942c44acce3da54589271e32b4aab5764b53f12aaf1623c52d4a88d2160b1716290a0b2742d721fccf23c9a935416722a4710e2548ff53a28a71355699c1fc795c9ee7f1715a1c5623c5732742d9b11)))
(br 125
(br 93
(br 131
(k 5 7 0x2be568bd2c4854b978bf33c629faa8d2e564a490d4456c6490b167f73)
(k 7 12 0x82aa73f111669116284fe22c5222cd3382ba55273bc17d2aa925ac597a643165218a57d5e224690a2fc2e622cd298b910ec510294897a575788a5488b34ce31428b3532fd2e6a997212baba7f116682a67f9fbbc7725a9f9b5624fc9892d88a544fe22cd3391149d092224397227e45535de27e57ce4e37315e08788962970ff21e2258cfccf0e23bd22f9968993e4b184d4e5ead))
(br 87
(br 169
(k 7 11 0x22492be4cf29a099909fa75989f23f59f2f15a3e6222650790935444c909788b35fb2b1323355a3f44d505929fa19622cd3387e952991a245ab65e2c50522e0f3f03e59a54cbd323e50956882c860f4b)
(k 7 10 0xfd45cbc4c9291944a97e8d3255a19ac97ec9c2fd2a335324a52f45d5a45e0f4b19a324d13349593952334669724acbd5a0bf9fca41cd2a5f99b3519a4bd2226a9fb34e24be02c97e88bd2ca68c594cfe0f73))
(k 6 11 0x10583ae4c50852b488bf5075c8243459799aab2e43f5de83d4d8a0b6bbd5653b1442afc64832993312557ead45cfc4c855b14bf0bf468bf94ae5fa2c4cd12abf25d5b27)))
(br 133
(br 147
(k 6 10 0x17f113a45d93a57a4a2ecbf3348aca45fb262e1774b3a44453157b34bf4cbf4162ad5c856abd762c56e2dc7b4543daec8a8f6af5f88925d1574bb44796e2245ca5dd305)
(k 7 10 0xb917262c1e42344ed8a81fb2595a5c90c1ea64548bc1e96243113a43369e2fccd19246c562efd26296a5618a82ce52d8bc1ec6af1371fb4f45895bf53215b157689725a7e9251feb7a5cc6a625b1141496a6420e954c9da2e69f2b20e254cd132bf7ec5ec6bb))
(k 7 12 0xa92bc7b1274a98a9924ea5925968af78ab419e5e2227ca6acd5783e64aad254b95fbf42555262a4a25e4abe55a748928e2315724aca44a99b3519a22c994abe5fa162ed4956f0f15a4452a224334b15698a712e495a7838b34ad3145353f33a55322b4e92dddaff0b1568a9768a5c5c58bb4e22a2b19290521e4854daea6525057be5052c68a2be97170acc3ea2ed4a8fd20aa5c5c4a89554bb57307))))
(br 65
(br 117
(br 177
(br 136
(k 5 7 0x45d0b13f47d174aaec13e8d8291b45c5893f074aae41a2ab27d7247c55d3f1b09f83cfd62cd)
(k 7 11 0xbf3345cc1482bb48292a5f853cd59ab117e2aca72164c4d19aa7c84afd7a29cbf1a29ea7d62850a720a3b9a24ea7d7a629055fa640954a5324a5daa95f876aa5761a2bf19a4a8957690b1fe0a9f5c8689729d10b5c82fa6576950d14fb3413b42afe3e22a9598bb56227c82819532414e36d94a6c32830ac4e22fd0aa9132688d15acba20b394085fa0b3917e589733176c2d7b07))
(k 7 10 0x8babc849a276aac3b5729f1da68ac43b55623e5faac9f5e88f1a2bf1a29f58a146289f5e90542d7e992165489fa65761daab27d7220a7147d1742c5f8d166c6d631102350a11b3b4caa57e132a95d89d255050cd3a92a2730b82a7d724fc27e32548bb46cec57a2e2e44cb353f0b5887693242aa415f47988af9cc2d7b07))
(br 125
(br 169
(k 7 9 0xc520ebd20e972224860e3145ea544657a64a22cd7eabc9f8cf4d844a66224dc67c5dfabb19a2e4ab27c5dac50a27ecd176b1326621726697b3119a5da644c93e13f354c57a854485c97a9f19282abe0f1b)
(k 7 12 0x4dd210cf2266ebb176428f73f1724b53f2b2192cd8aced5e25b470b15484a62a42ac6333f5dc1c438ab2e4bd19eaf13219e5ecd511204ce83aed2a4d5190af64c9d9afd1724c9920955dc1d622ad1e29c5c9fd3e19aa71565e9624caedde1622262282e0cab1ed5f1b))
(br 133
(br 93
(k 7 10 0x3bc8b13141d5790a4e3be36992623a64e26eaf3be36ed11a588b15b917265122c4994b8e908d5c97a4cbf59f531de17e4aa34bd45907048cd4814abf62e4448a8bf93ba412ab198c1dda2429488d416724164f4d33c7e8ef8dcc43292d4a8ed0ae3b4be9554c1d3363)
(k 7 11 0x749fa8b34441e4a68d4c83876c85d253d177ed8c88857b34bf7e867ac4688f6af7488aa7caf5b9113f4b722e2dda22dddaaf55c9c44a0e17b07928af68858b242c4fe1cd3e1d27b578e977af5da09f2bcef5e9594158a4d448c157f173444557a112af5cbb5571b))
(br 93
(k 7 11 0x13141c4151283a2c2548182cfcef13210248af4b19ac244a89b5e85b90a9126c95589323a5071d31554bb43bd7a3be122fc4aa0a5fa3482af4b18b849e2ebf22244bbd3241c74abc58a2aef76d8c4691788a0a4956212298ac5da4148ba12bd22282a651353)
(k 7 10 0x8f99c48952b71da228c545a14264d19f93fad8993b63e3b5472122f5da18af168d6d5e7b16e8e8d1889da334fd15eedad8ef22d4f311093b63e7797e1fa27cbf4296ebd1de78a0ac545909344ed20a76a134757a243c58a669625e9db15)))))
(br 57
(br 169
(br 117
(br 91
(k 6 8 0x1fc909623b4b524a9d5fc9c214c57c8b13366b0f212889db1b116274fe13276c84b1478ed33490af53f0b)
(br 131
(k 5 7 0x136b11325887125298c2d3eb5256ab8b516a4ec14e2b91724f962bf)
(br 141
(k 7 10 0x1625ecd61ea71724a9364d54ecf0a75a8952729a9c57a9f222445f6494fb82afc1da82ae476ad53e19e4aad4c52e51a1c4a922ed119e5fa545a8bf4ad25628f0a71c59a6890b0ed4ab3d6a1c4951a2414e22629b4ad2a9f13654a9d7a4158a99)
(k 6 11 0x938344ba76a7e163346512a6f4daf48586f4dad43f8959370587b143453224e9f5c8829d480a656a8f22e938b529ebb4c8bf14e8ba4e85ad449d0b4fae51f11))))
(br 125
(br 141
(k 7 11 0xb926abf55a14388c94a9a299172778955392f8488d14e7e90abd3241dabd324cd77a66628917e4dc1c4e4a89df3114f3d8b88f2160a3244d9628f1317690258a141c6c258a627e9de3bc71262954da665e27440a54669c4152713457a1c5628f04697b59389026895958a166acf)
(k 7 10 0x41cfd1211c57a5888d8892b19e9b0f966c443e53629d524859f2f4c8cf32485a65098393141ccf17a4d4c938867cd52f408752ac9988d5dfaaf0893e5211f226d9f2519e136f9968ef84cbd322645e932891322552f5eb3dfabb))
(br 133
(k 7 11 0x2f42552583a5a3a4cd495faaf0e95e8c50e976af4b7a68fd2de6220abd3f440962e967c9c3be6220b254c60e2c59f1b0ef8d845c99579df1b1de57add120fd579df574b8fd082ce5022c4b53466b1b67aac2bcef8d96e19afd3a45eadc21ccd2566299448204bd4a99afd0b14d91b4aba43f6d6aca659ebb)
(br 141
(k 7 12 0x3bced1da3b4c5779ac77a9c768bd2fd0a1db1f29cef2a4bf5b8b74c87794eb7444ed98a2421495588e91e27e8cd74a0442ac66a29cb513ae9828a7254992e5dacf11a588b1768711da954c88116b1141484a0a4251777af429c8fa544abbe9a994485a9daa920a7e9d276a5476a6c255fa7789ea549b76a659ebb)
(k 5 9 0x111234bd2dc994c422e95495fa24a629c4978abbf52733a54a898aa74c8993b5250f296a9d6ef9)))))
(br 125
(br 141
(k 7 12 0x4cac4bf2f4a74f858afd776b09f3bd3617a53532ef5d98c2fc7f4f95e324bd539ec4aa2a448855f89e91144a55de3bd4e45442afe8eab077cc422d2a77cf62219b5114f3d15666bbc4aa0a254712259a5fa2e6a4144dc45359b888cb482ce42ecb9829622249b1528b1dd9a5fcd68ecf)
(k 7 11 0x45c53cad370c53d99e9bc841131729f2b19f214caec2f4c5558ab5f82257a67a54bf22e95b355e2fc455528d0674a81466aaccc59abd088a56629922e9bb3d76fd02c4cd254b9326570b578215528d095a54e2b10958b8af95a657707))
(br 133
(k 7 12 0x49c255214ad5ee922efd0cf26aef5a9a225498ae5da1729f172cf17262bbca71b077a3c96c1c41d2b2b5782f52afd076d357a67ba64e1dabd1dab51625ad249896a4c5da951315abbe369b076ae489558872c4459da5aba55211295a6253d9f1122efd0b59aa56e912b58c1d2a254bd1d2b10efa7b3d362549ca24255fa769df3122e77b3c1f6922d4c53882ea227fcb43fe8b2b4ac1d32bb)
(br 141
(br 85
(k 7 10 0x1a3353c45c9a3050b53463f1112a5cbb44c8992bcef888af3bdda890efac8fd29e6a16aef8885e932ef76cc45e853bf4628855ebbe6a3bce976c5445d622fce91e27e895335d2810a742ac66a2e48ba54265facd12a265deb58889bd442550a38ad4d1828565314aad474ae5dacf)
(k 6 10 0x2d5114143a552ed0711ed2a2d536444ed54a34829fa7799e578ed548fd3bd4ebd06d0eda8c1ccf4a88399ee94dac44a912444ed988711da8ba547f2be0e1da9545d9e444cf12a44d35de99))
(k 7 9 0x3e45594e23e7faad2a7b19a29c7cc5d2a2548bae51a22e9514ecd5ebf44552ae90a78f8957f8ff44a6218a7119aa71fe9792d88a55f29904ac5ced5489b1da95588893145a98a7123e0c6a97f8fe2226357a553307)))))
(br 117
(br 91
(k 5 8 0x172cd3142f4ad5f8f166c950911b78a02b51729096212545c1d7eed)
(br 131
(k 5 9 0x3142b64a2652abf13e42d5e54af425295aa4854a8b16698a4941c55e811bc959058dbb57a9b)
(br 141
(k 6 10 0x23cbd15aaf19e33cee27a44a14ad10a67bed3e172629626689ab34c582d6c2c59e0e33566bed1eab16a12b11133050717dac59a4158a15e811bc87bb4255daad0cd4164a27ccf4aa157a9b)
(k 7 9 0x7da2f5918af94d40ce85589275fbb426d7a0de9b5a8ab62833c2d275f8bd3e43a90f350ce3c57eed56876ab44c88182ad48ba4e3b52118b052fe16ab47c943f97e57a1645d273385fc9d0bab9270cd55c5d1f11))))
(br 93
(br 141
(k 7 11 0x234b12645c899538994acf45c9f653c644c962ad16a92a0a2d5de7da6c4451a2dc4ac4532136ef588a72e49576cc45a853ab51a0e977ad5170c546bee228287e883092629f9defb5e8b52b64dc142d536439c488a542dd36ef20aa74ca24568b5162fb3b5522f47d8fba3ac48b9f65aa045a8b17dcd456bb52a17ae92145e8fb58ab412a7156bb536cf)
(k 7 13 0x11f3fca28e9264ed909fa2329aab4fd26aacabe1f2f0f9aca6a15af976d5c3fd1221ea7495f2b709b8895a7e8e93f43f51198a651247c15f257e9273f69b574b892ba44d5025ebf59f0b1564dd3f26e55a424fc95a5cf992d5c3149b9f89b25c893e65a84cbd321f3251374feb31105390e4ba64b91de5faae23570b118b11aca8b2f0995be5f09569174dc9b91195d5cab8b4a5ccf9689784cbdfafb))
(br 85
(k 7 9 0x29ccf14e6797e8b095a5d1e749fa33eae222b520b253b4af93c2c5689b2b4e24458a5c876a3c47a2c7e9daaf98854af478a0a4ab151222caf0cd5aa045c866a04855ac144a9354795eb1116578af5cbb59f1b)
(k 7 10 0x20e9f1015495abf29c2b58a33d6a33d7a2f419b316497aad53c6c4785fbb4b5b188f0ce2d4ed47a5ccf24a90c1d5e20f1f3bc5a99e8b05e99266c960e2b4d167abe3617a67cbd070cf97892af60e8b13e324bd478a9152712159e1deb5324bd33c6df69b)))))))))))))
(br 94
(br 85
(br 121
(br 87
(br 133
(br 82
(k 5 8 0x121203053a4266e9404ca20a55d3374a2e32830c229e6945a5417d1622d1e314f689)
(k 7 12 0x454b51165a9c474895224c22556a1c4c526290a5482a25165d105475254b91d29e4dc95d6116c54942128945c662a810f61ed36414cd3a50617512122b920c4b9d69526c3d8ba89308e91d28f10275a543ae0274a256a2441954f808a9629d28f11a7112e1c5d6950e68945cd44d89b2a6455de898488f2256a20c95a2516b7))
(br 153
(k 6 9 0xc5127316b22566a712629e838a54c54962af924a225157d91512a5cb36568cbf44c51926ae94688f6996f090811d51e2dd1222b613886527e8b99c22e2a714a89ac5dd301)
(br 163
(k 6 9 0x11b4648cc94908eb898c5224718c8953a56a4fc4193626ce2eb92c148ca4222ab59388aa428b89c048aa4a8c8652e42ea54809de899384a93725466363ac2dd128b0898abbe2709)
(k 7 10 0x21242515a093f8290941444c56b21d248a6c24f0939a245aa3c44a2d6e2244551e3ad2a44d6423c8993adc2261280892a027b9f9191134492b018a88b75cd6de5705acae2a3f6361de7b8982265af94044a8e244c5466bf62e112779a65d2045c96a2549b309130c2e944cd6135b))))
(br 117
(k 7 10 0x9f11213d0a314d34a854c7d4a4bc6294b1f8a84e91622d4b1f89be446d2f4866a4bc97ab49aa562a89885a7c25d5a1752a4dcbe4b091726284a88326e4f3f18a51c5d204e32f10b1c4ba9f92c141225ac167e41442d2a82c9c24282c2e4e5d4f84096a45c149508b388c5116714094a4f1165498a5d9783bcd4225164d54e2049b929a32104f45c4c93a7e908a59694d8a8a712ed12d45a91a8b9aa563f01)
(br 105
(br 130
(k 7 12 0x4652513f92c6c23c9f0be68cfe0213ef92873f92c9c52868a95158ccbc4fcbe49d154bd1e1753f2b08b089214ee459b4429164d53e7b17e7e17c8b528242b9404bac31274852a4fd215cc9496a42d14b8c51c4954062b1f)
(br 128
(k 6 11 0x852744ec5c40825c4f1766a8ac7c1766a9f4485ac9d1f210b58a82f93f338b88126335859311fa26697928b58ad663e95)
(k 7 12 0x119262909632524292a629512a528953bc52c962af911b42e6227e4a24b0b25692a8256663151593e6c23be83174a826c952b4891c6631511256c5c4c5412e94a455031997bf48ba8e4556e4bd212566a22485204b148425e6a8acbe3205a9e49568a428f15a565354aa7c2791612f531a24a95a8b2ecbe4a27aac96257042cf6d6a59ac9a8814d4a22544567a89acc6c254d71702d68e4f4795b4bcbddf09)))
(br 75
(br 153
(k 6 9 0x115232409199ac24a393d2548fba66b01115484e980aa446501494a62025345895ad6be4fc2c2b5199799a1352e93f2542c525f695a6280c5480c7d2afd)
(br 147
(k 6 10 0xee1dd3f278432a7094790905d7d93f84bf4bf471363ecd140489a6280c251a113154042166a2034b54d6b2ec25de6b1211c95a1cd361cd8613644c056a404ad68c7c969f6495015a856a7e130b)
(k 7 9 0x80aa44260292bf42e902224ad8abbc2a4ef8acac09d344a79ac25df1316a4c5358484fab64a15b2577c2c5a8ba90884a02818e84495aef4944dc062a12a56a8b15958ef11d74a43010b54dc1445bf63f3f)))
(br 69
(br 159
(k 6 10 0x101062c1444bf5018f94c99874c050520a44bf63e833ec629fa0e98088382c7e6a9f115a391d3349a8892b5fa3ed8b159993520ac520a66bf63e5f)
(k 7 12 0x51c52a9c3160a7ea2b1f14e85a9a9887da6b474be2a8f1fa3f6b233485a3f3123e53c566a9f1fa13ca92de0227c314ba5f2174f2031f98892a3a8f25e8fbf4548be42d1d4bc85d3d1f27c054a1193896e891194492518b0197974465253888fbf50b2dd5a0968f17d8a793344787ec7cbe958a84ac7ca9314629faa52ddf333))
(k 7 12 0x2545ba24494ef4a8ef44c249ea4a969594bdfa2552512b3513e8584cc424a9b3898a17d2a0e25f2dd13150ef4a96ef916e27cf62e4c525477a25fa0cd7ec7c53bbc5048d144a99aa7cb7988a72571f18a4aa7c62881212b74492aef8a846a0cb925466bf456e4b050cd4151a4892afb1fa0da8d244959a895455022554b2f1257e84aad452b460b1f0ba4be2a494c3344b552a3ccf1b))))))
(br 116
(br 75
(k 7 12 0x1125c98c8d9ac0461bf454dfb0f2027e91d48586ff090b0dfe47cfd43e0b2b2124852b76892d5c4aeae8798ea61e44dabc5324a4944291a4494e6b0921290ad68623c29a944051e57cd490a3210258a3e4aed076cc642294952e656ff99c2c909352a6662136320243e0a8d12d23e02a942c9692d84bbeb626b010a990bfc4d612ef1253b476c26963b4ff99c2e6313)
(br 82
(br 93
(k 6 8 0x1013bc77242a0a4a485da5052527e909deed8da0c15331485fe4648923687d04817e845a242dd164291f33a0e03331197f91f46dfac3)
(k 7 11 0x23a4d4b78091747d197e880901b48533ba3c24280cd4eeff85ccc47a0a23dfa4643b94e512a5fe23d0511f23d0661bf47696a6188368bfccf1b089548a71726742847c2d0111efd12585a020ee33a1453a028b7e94e663f4a91317e99c8b8a1c85da205a24e4a91128545c2d0616e54a2e270f0a99130b99a2644c4488908176c66a668c2d06af))
(br 68
(br 93
(k 6 10 0x8da6684933968a78ebfc2a44fc8b8fcd49aade66476170111b4ac57d4c2bc87a3eb7a9a6b334594efd1fa5b8632de7f05)
(k 7 11 0x213353f4ed0a742bfc428859991d425318985aadced12b7f96f3139c3c3fe660c7352328e9339abfd052662829ac26b654c54a0c3fd533398bf63626b0123a9abfc406668495226b014156f5b899214ad3116f530ff3b6631b0aac75fe11f3176a6b3385a2c4d5de26a769cdfa8286926b094742d5da2434b46e6b31858ed2133512d11b3584d6e26af))
(k 7 11 0xac9da234a97fcccac8b57fc3c47935469174acd14a89aa3626af0ff43c186870b14385cad2abb10f95963109a1aec768b7242eda1c3e162350f8987e97419e3e7795eed0bb829350af9a9022bddafd0717690305a18fd61cfe367b))))
(br 126
(br 105
(br 130
(k 6 8 0x19c8a9c440b14b91023d9153891730d8a30d731f11245cbe488915c91738c645292a26cb9488e325)
(br 151
(k 6 9 0x1170892b6a31f1868bcaca889b0c2ada0c9418684a06d20859fa448115a40a96a6244a525d731910f47d162e4ad05d30a54898491f26d194ad8731)
(br 74
(k 7 9 0x92a6623e570f0ed988854d64a26b2580c2c4c5864953176c6c428f7172622ec44cce1e0891ed77438b8bb4552518630cc6361768a9ec2ecf64bd0c529128ac6e3f59101496164fcef294898d835bbe2e17d1b2029894a40877769ee3f4b)
(k 6 9 0x878c3186b91da898dcc45c887a14e3250652262f0122e1131b98842984b922e489c64a0b93d913178091522b49252b905f25e3ec514a1845f5698a46c28c5513311721847156c94f34b))))
(br 97
(k 7 11 0x105122459f24fcbb8c92f2fe62711761f2718f8972ec8791f2fcf6739587317e911c64a12b5d92e4acbf4597443e864b65646d7e7398a5425cf22757e214792a4429466246c4a94b2b21e294958dcc4c23e487cc4e212eb8ac31f25efb1491c65f2b0a79fc6502c51229894a8782fe3687cc4e63ecb0c7c99a0b190f282cad2eb922e938bb4cc3dd2e3e233331094bc9c8caee5e26e1e4cd7f01)
(br 153
(br 125
(k 6 9 0x1150ad2261212a7711e890459c67ead8ad644a91b5c8718cb3445445517472e9191124a88b38c55da22480c566abf2928c88c95b3f226132f)
(k 7 10 0x45a2abf334299618ac945297f0111e21e535292b7f94b33457afdda22c449cccd2fd6f3124a8c8bf47c42c6512495195288fd845fa3f49129b0c94488cd38c662a294ad22452a541848bac8891cd6e4adfebf07110ab9368b92894acd98c6c44a325686291256d663e7f9254645351544c065e1c59a2620be633ba565d03099c8f9c5f2732864065e4c6364c50184a252abb))
(br 161
(br 125
(k 5 9 0x66cfcbf1de5fa62424536132f4164e7323210e4e970ae2187385abc4190977844c265ebb)
(k 7 12 0x1130533429d173b4e69521e0f2a52ec43d4a408f29729852c3e2e224af2ec7f9019aa5e122ec95a4b0f76c2c7690929c5cbb6a224541095212b948a825d14e81232232915cbb4f62329ac24ed50512544ed4944661e579df4152885244a513e52984669ff09020cd4e64acef5d9352959aa70ef438af4a88f27caf66bb6631b))
(br 169
(k 7 11 0x768e70f45c8090f21eed47c478e6204a7254052e4054a49d4b98c2c9292519aed8c85689f1cd7f253b66247ca0cac76c64849db31449254653152c6c334989cd5e3bc8ca132f5d83366b31149aca124be628924a98a9636fb)
(k 7 11 0x109a4c7ca0a1277c644d4efa085fcd61276cc4809093b6630b0bf448e2263353fd2a2e62e53889262952e5db2b129293358da56938939c45797e9528240b1493c062a15e77c6c95b34bf98bec47d7645e4e43cbb404849db31b191f27e66c64212af23c9f669095fcc4213498f9093be3226b41424669deed98d8e361771720a66c9c62aaa29457a2692336631b27e66c65f683))))))
(br 91
(br 128
(k 7 11 0x22c6b44cbc4b430bfd13212662ee4a16b43496622bcbb22d33a697e10fa1a960b0b21e2128926c8b90818e1f438284e517335fbac29aa1a24459524556a8f908912e448c943b91247d0e0ad307713da643cf93ace63ad5e266af21e45442be6668b1335a8778485717f3345bae5e274eb08f5a9a2d30895a9a2af15356e1e1f31504d8a94b359990f112af266bf75a2e7313)
(br 130
(k 7 12 0x528af2fe7f1b2361065fa1276891295a31b8c8d13e6576315e5d820cd1368bb44cfc68a963613681245d74312b287194488f2249591a489c448c95a20eb48c944494ad15cb4c6893945868b4cac8d196a2d4a28248a2445b144592748b462a3152512245b45f21132f1cc43d2f449dc5f9120833562a2dd713)
(br 124
(k 6 11 0xc5a9c3c43d099ea2a43d155688fc558a92ccceb1a2d3042a2e3a5062a22a8b568a710a1c4bf9ca2d8a2348aa441c6728b68838a2c38a4438a764b13)
(br 132
(k 7 12 0x99a870b2860859aa2a89419731b15a22a5f44972d30bf52d43989214f5a607353cf636456265c889a455aed2862b64a12f4f5127320c6895a4f513438d842a2444c54585128aabe26ef0a78d96121442cf6264541e5232510a4588b48c4d5a22692a4572eb)
(k 7 12 0x1131312fd1356848b35136885ca6252a2acd8c89122c9588b99868a94eba9b3475afc455a634c73939d71392898a2a7105198a2452b440e69b0bf75a74e32590bb419a89c3c89b4c9f8cd44cdb1b8c865294d129a22639cc441cf6364c4a569a26421a31b0d145845c2e63330a49a31b4488c9334e6924867a890e2ad17ed145c4c48497933526733144898a2d5a2248f68b4e2aff)))))
(br 86
(br 105
(k 7 10 0x11922a0f29fa588f8989758c949792f4588b08f979e5a20851e6371576bfc4d5124d51f44d2e25e8dac4d18a8588eb4322450e6b31162688ef8dc55fe1ec48a243d89144d0dda26b2f095ac89576c7c4593544c4c308796893548c95d709)
(br 137
(k 6 8 0x3b4f91da7ca1213c8748bac629de456c61deed858ff969352243acbb531225894344bbe129711942c1c637357f87588f8ac2c8cc6dda2261207952b15f28b)
(br 153
(k 7 10 0x2329ac6c46cfb9a8d16288dd2616ff22a45438c65f64dd1b4641e6965f848c5433931524f29758c9616ed0eba2a2a9a9359286d10ceb2a9154d51a4bd3f0da4b913352169abfc8dbb476a6aeb31c2417671a1892c24a510931bb64e1a2a53fd8af9)
(k 6 9 0x26275c2cf908b2ee5e858898d91b2172575c244661e10b0b7590b5d87f9db0f7c89290b1b14b85a5c3be8e1df25aca6a245dabb26a929593b487a4b3531bae1343))))
(br 141
(br 71
(k 7 13 0x5d049d225d2166a7fcc449e6a34d0a8912a22caf08c9c50a6d9888511342c2498c851246521272668a990bfc496430b52bb442cc54592b6989122c852d446445b14d3409233952c14415da4cd5751df6928712267daa489a0a548e31942c89abc84a32a4909778ff98b4d1242cef34d2a11638c14ff6289cabc7da2c7f9f7330c545b0c828ff4156a1feef3cb4da315)
(br 130
(k 5 9 0x891d62fc27ec24d5532dea3c857eeb38c9434c5fc54e250cbf44c6434d1234d4a29c41afdd6b9)
(k 7 10 0x1128c84acd53e22f41227355f94177bec187353be6230c44e6afb8cbfc4489f3bc4f9df0b1166992aff9889f3bc4f8eb4a9370b9289f3bc1c53e2eddefb1435386726b4750ca6a7b3f41bfe32ed0912049893592bad2a4642c66a8d1de7b3ad72041226512fe6a76cc48a9212fe6b191deac8d33be82136699df413095128cf51309)))
(k 7 13 0x33421c55f6711f282b143b6621a49120448bb62a3154b0b0c3243337d88b424ef316262134324f130b1486122948125602254b92c5db3385a5c26b0199a2622d091053394354e1245cd40859094cb522e020ce45d4e0aa51224b916ed85c3ca1915998828977694b530a5808b176cce161c484a623162a5d1f3392d626af2123e626405054d4ed2961e24335093b454b05085388a568bb616d3)))))))
(br 93
(br 127
(br 86
(br 105
(k 6 9 0x11b41d2b0914aed1154643be5f0960a620ef97c251558a5c1327f19d2a20f093b5629b22a47d194892f109a4c1d196088a9e438cbc235fa8aa56628b)
(br 129
(k 5 6 0x7ecc4213198aac44391b58cf46094e48d1b84885a2d1b1294393545b05fae9)
(k 7 10 0x2168dbf429e6260c648dc24469123f4c542c45562ef4b90b3f498adc858fd60ba51645441d0e555615265e910c53f50e18b4d21e7a22c9721dd33122a41d0e5265e25a8ea5dd2c131ccc4a94e0cb354650e42d193152e4b430923094d862a5ca48e2232b1304711da1c9f8878d96ea7218539371522a84a32911da4d613311494b92a53b04c723)))
(br 116
(br 77
(k 7 14 0x9fc6c0513b4b5a6c85099a8fd0cf0998a563b4b513d4d6128929637531219f84193f5392b2113f5260e47512718db0c948b1107311c6324ee420e2c326b098dc0c84a7e4648d8cf21085256630976880cfc1b5db1b0815bc266a40480cd4a9a56339014cd443e88329d0144ade5b23)
(br 83
(k 6 11 0x14a9f94c778c6891df3d978b0a7a8b16a895bccca884753331a266a8c8895bc8c9189eade420a545ade330314a48c43cc477a967a4b5351fa9acc49a95277cf51229454c8141a26331b)
(br 74
(k 4 6 0x1070c69708b11283a9a944258242d2e95a0eb1)
(br 75
(k 5 6 0x17c3fa170125aef1012d61640dde7d242858ef3f66642d19918ef42d6283)
(k 7 11 0x9988541c1c8e96a4766a891071fcb7a2a0a4142dcef96ad5122144f66681a166510a32c8c8da6691c1c82a25069920241519305214051642d194cd03439031867f0fe338de30cbe80a2d121a49922490994459554fd4933a0482a628088926a769964230ced18676cc4619da818cd4c4ce9a4387f0ed28aa499ade424ce022a4ef266b740cf506a5)))))
(br 91
(k 7 14 0x44a2c83112182d34044c49a80a25164143b64353101459db3d41a949ea0a414fa25b0125a7e84cd2335cb60266d5480ad4a8a0305449051e482a0d8a9915319b030cd91a3632242f94148d6286b08d22e5e1ac8b9ecce021fc8313d8a9e44ae4222b218cb342771981c1512a7236405099188cc0e0a9b)
(br 96
(k 6 9 0xd383c265a41e2a82a543be021867f1a68710769a2d2aa51fa4d477c5432912fd988531df2f8091b4bc4090a44c1632a7)
(br 126
(k 5 8 0x4bc3350929d1238c6433a5683867236a798a546192954454d0f314c9510e32d46d4ec5)
(k 7 12 0x3148598a4a895849db310875494a2253108931642512047153c643e49ec25054aa6224669c7490c158a0f918a5311263968638ecccc31524d84dcb58b23808953144860a898da644498a11b48cfb90c65064c5214a92334d3380882a2485891be490c15a6951217cb1497a0a9190b48d098e93342c4b6166998b2390c053208ab4d2ab11064851622a8343aa43f8ce619014751569a6ce307))))))
(br 141
(br 116
(br 77
(k 7 9 0x14b251de91a62ed14e4d5123bd9f090ed399312574144898a0cc3528c3524928e3530e6ef67bf4589024fc8144881528b167c1444925529259f89aa2492a95df032465a90330cb54a8c32d4ed388529da7f2bd0707)
(br 74
(k 6 9 0x14aed26a76c243f92577c0c204af4494a6788328695abd8305045b055e5287722506fd1da829218590320dfb07)
(k 7 13 0x20e8267bf4409db070fd4d58240c9abf440c1512a71378287f819377e87d0ce328ae838584320a7ea0c9fc0d0e475030ff053f4505faef44a94109414a27fa19039386541e1633ca5778fd283051c4ef448a51fa9b9de65569070654160eb107e9966242cfd2c2ef4090b90a95063bc92c0d0510344bf54e99)))
(br 130
(k 7 10 0x992dc7b09169c1ccf0876990241d6190a945b8835281cd22b72153621452b054f1913720d6e15120add3621c6196f37528852dc5bb054e06f27f095ba6c419f661a947e90a60a9e328916e24ab74d846add4e21643a427b206b752907032d867244a9532c514a29cf633d0742842502892825888151e430712144a953215f27187350fe5790f4334c2bca5238af39c958295)
(br 126
(k 7 12 0x464629cc9b8e28904c94f316297429ca58c869a958a29c32a951206798244d66a69a98d0356a1c1c63226c9929c54d6e5394a6508ad05365394b1944b34309da262652e9350a530d049aa828126a654483beb29ab049899e14f354bd5960abce695)
(br 118
(k 7 12 0x38890a94778a548cca9b8589b83c9426c915b8489627d428a705899aef8aa4667a0e9b38c6490a6267898c24f650d0b83a548a89b21d9e2be464c50f2bc8abbe16494a1cc519838ef153989744d6628cc8e12ad)
(k 7 12 0x830b1255073313d3fa6a30c52c9466a9e3212a66cd4b526e9ed04a0ab325778ad21677a559f0326a939238c88cb055e4659e1074115e53b04ad77bec3054e1363054f1513248c94fa2640989cd9aef5b83356eef42a6c5ba3a2145bbbe2a9aa9d12264a19a7071eca4a4a9e94e10639bbd5ec14a9252c446b04778d32e95c2e925919955b09)))))
(br 148
(br 86
(k 7 10 0x1f683a1684d0c16e79458c73303d982ef849fa83b4c4b8953d90b4592340d0e4cd0348c3f5a63a60624b09212ed91cc4c2494a790efd22e87a0eed38903125849fa3bdd2971fa84892c26469560825c9b92c2492be56265)
(br 116
(k 6 10 0x16206585abc7d20aa740a5c41cc23890541c92c0d624149748ccf10638c1d029b1238592581848ce24199438ad60e2073f0fa41c1e0a992164ac60c2e0a2c52b26e0640d2320a76d0d0b3f60e95)
(br 98
(k 6 8 0x51d2341457c1c548654c883a64953886f4888cc550740bf48289153d4120b254d88d53838a42f91d683c1532b7)
(k 7 12 0xfd14e20536b73048a96203c99532a71025a90e41d629b929c42c4e24156e6089b12e53b0441522102cd207054dadc50cb742e0a99929f484a0a3e475c1498903099282f9c495a067b0cf408cf38abdfa3ec91be450d2f98c25050737e8fd42484d8531328fd4165620b35206ef9ea9c212654190942cfb22a7ea0b2b398f942646af6089198c4258283102d31a6388ba4090991ac41c58669ad60e95))))
(br 64
(br 155
(br 91
(k 6 9 0x9aa329293d8ac0c9291274c2429c52a25d2fd2161127f22a92a333f81c144c909539368a8fd4748ead5154151229c9b7593323a85a0d2340d4b01)
(k 7 11 0x1014149ea030921640d3f136eb8283bcc55299caf8084dbaccf84c94819257d88ca9c92a561225620c6340e7a9514e8982b042560229c254ceaf8a89914c448834a882a0d8a675292f14d9e22453a5582fd2168191d2bd3242d0540c30cce1fca68913d0df1920a49e1761338a6835290908333a9449616af4a9053f52340d4ee9))
(br 169
(br 126
(k 5 8 0x82cad1f11f4ae0ac510f95a3ee914b010329c59e255820ca41c2d4b2510e26c9774844a960b19)
(k 7 12 0xeb4a9394858b054041e61618aa512b62936eb82a1210e85d044d995052d603250a52b6919d72f1d63ae5f2512390cf602b72320a78c9964a4942bca54190353c660ac10a53064a242a548dda27f19246459419f8529940de8352c65823cc96061199aa4b0304dc666a92c2ca2a6a92c8e122671f187234241e826cdaa532c960209b92a3303063578956084199c535290967c2e0ae9))
(k 7 11 0x82b042d62a82c1c95a3efd216779035b9da848c11df093f52a2bc652d4e3251f6175398386520e95d05fac520a42c90bed0560891c8505839fb1921282890cac8cccc90c8e0e26477a5c1c525a1a6c39a549394358e3e779274852567a0c67c8e165a4a54fd0748e06e9)))
(br 155
(br 50
(br 126
(k 6 9 0x14122e84a3b0108ba0777a0843c0c7da0e02a51a642d1fa987f1f68326dde81cc429917a1841c5df620c8799b3c8b8b74c9355690322efb53881a2c871d28ca0d4ac1)
(br 116
(k 6 8 0x47c20d4a4fd33231de91c250524a678839389ab0467a66130b12a4c8a092a1bd07254144390645cd54b03)
(k 7 11 0x2be6258c2c2bdd7052470919e33cde26cd3918ef0ce45a6d4b010eb48e02136eb828cf4c44dbac92c8e132f0eb858b12472f06375d0e12ad19a3ac62a3292c0e0a20675a47214bd0580adc978a79a9599284aabc25e890c6959aa9c20690a4e839a90b96a96022949a95e20d4a9526a496865b9038ca9e0ac1)))
(k 7 12 0x89315251d667c2c2d5123ad2a3ac7d92c25050eb33d6a37a5e49647011054a901414891433ee1280a0a955789aa4701257053ed4ec12461532380a0a112992569585ba44c8cf3052a11287112e95492b3ed4efd1de919d64adfa3ac48932455124dc8e028283bc74cacfa6290544a64224ef66a6e16b7))
(k 6 11 0x12b09414315f248d0b1f613250af929de84899315f282adc538fb24a29c8d8abe44be62928ef5395f094152ac10e24bd8a256c10e260abd2afd0b748e1282833d069919e9b19e60a5616e9))))))
(br 105
(br 77
(br 88
(k 6 9 0x16b154c461c642467f2d65240d3b252460919ce4b151a2929030538bcc2561226309769071f2d18290941c39be64a99091935494c20cb25819fc7fa5e1210915e367f9fe2aad)
(br 130
(br 146
(k 6 9 0x1071079092168a9452a0f61242809220a9d2e0e759bce29d09d489a241d033ace3291324d4f64e4b583890a648515e4f9c5d6484439619098442b454b1b)
(k 7 13 0x314d10c5345e67e92143c87c6d33491e645636711e626467133593aca58da54528b5294858d80e315a488190a54c5236d179861b15fb1f13979891205fa23ef33f506186fd454e3192821f4c322c718c98a05a9c62b494a40c29940d043d87f9853238c852b0723e54c90bfe0f01))
(br 74
(k 7 10 0x10920680a13251313fe2a494344614fa16131b0989a2ff8a83ad0398994ff84ab4486021c48146e2a48c4fcdc8127a98a4b1b84bcc2b5fe1964a4b5257ca0220438a36ff8ac1c125ac9fe1e262ff2062a24b595044f9ec891311494c525acd04c2a58d89f04c994c240a963efd)
(k 7 12 0x42462bf48493134445ab62a0c2ad7e93410aad465fa4c4d18a9c47e8a9bf5158386f54e13251fe7e8d184bbc34484a2aad26876a061a2b584c6c84bcdde18481a12d19292341c4cc96033d20e2666e2d4e21f30742447c0e4a2a707246f380c8487a120a547c0e4a26210b3177bb492c0c2256b098d840d1f1520c2664230c942d62a929c44784c96b3f48dff0183830902c51fe71405fa87))))
(br 91
(br 130
(br 78
(k 6 8 0x12b3e50711719099858f645c045286b22c204c189d667a49c9180a24839d64865613c489dc48cae82b9)
(br 79
(k 6 8 0x34468ca4464fa44871083609cda31b11b688d14ee3222b3b80bfc8195b939093b4d12b7258da562af190791c58325406168f)
(k 7 12 0x8123c9592b758929ec7f9fae48d88f1073ae367d929273fe0223d1b11e23ce70b12d44d25a582ab04af9390a4852b3e4e66b0e687a4244d2581a2da29911e103193e91b116ff4487fa244fe367fa0c8c9499592710b1b92a3da2484224fe42d044b521448418d74142b4572a5)))
(br 137
(k 7 11 0x3785145cc4479070fa569594c512ff45aa4224458f68f818568892b4d19ea2dfea513523d5a4cc244793a1129911e48ab61229422d4b3114b157fbb43ac9b9fe8b54847ad47fc753220e3b91681c742256a45cd53b0113114b15449374cd15808a2a647fa95a21a238a529913252a3c32a764af9)
(br 144
(k 7 11 0x2943053a42c834cc045551522a83ad6021f2991f29d929c43fe0e758f94551e23c7fbb43051f255284556b014953e3ac46cd620285bace7254c9f47fa0220c8f52852c2c85a4b014cb444c94a84a6a23298c2c20d4a14b315abfdda0d64ed06ff1ff378a8752d4a913b3513f1580a24b9)
(br 151
(k 7 11 0x688f93f6564d4f921f2b2da3c4c519494ad488fd3e54a3e53a7b22a47e6e454e20e3071f4ad92a2c16d1e4245cbf4f93d83fcfaa509bd65fa2b7157fab516791157f825a8f92c1d157c852d4c2373798a242166230ab4b97e892a66126b)
(k 7 11 0x10911b5293156972fd2625c8f968c749594a4ada208b989a28f56c541955a132733e9090a2fd3e51e13afd5cc948ca4a20f257c8989a29f266121fe89344a51313451ead8a811629a5168a962aff22af91a2225254cc248ea4e9188ca3b3348d274ec04d73d)))))
(br 87
(br 126
(k 6 7 0x8acac4c62b1b2764c438c5637592362d92b39884a4ab93d88ac6cd72f2368593b46e321075ca44b08de719282464ac506b37a54358e64bae65705)
(br 121
(br 130
(k 6 9 0x5cc849087b9392185c04454fa42e131920e54e16096379c4834e9074fc4a90b4893aeb5c8eb4fe372508da2692388731fd0b4a81f25d296c28f46e4a1d72542d732b)
(k 7 12 0x712544aa051b1213e8955aa3c4a9254e92b0539283ed86568f8a841c944ae4a90a3e0ef91151074c92246d63253e88ccd5152373d4489f2448f5682ecd42c52e48c957241c85a3731075d1d3585a37254ac244788f5c90b0de9d26a92ae52b01))
(br 86
(k 5 6 0x89bb43291e1ed158d88ac6c899edde24a8ac6c4a9254bae5d709)
(br 131
(k 7 10 0x6b4e46145435a0a9111796a4a3092b8aa541bd22494d14ea0c4a89525cd6990ca4544e63694c1502314d11124958b0525a9e882a272db7c053a18a92c044b5254e522243674952f055c9ec3d92123a6ba5913486164253354ca99213dd2c3585d324c72b7c89296a68c6c4968e4e6a70b0d61f499344c72b1213dd2e0a8f)
(k 7 9 0x84d2c4f5f31343c2c27d89a0b2b068a960a54c82b45db0b24a988ef849253b4b5344389a31582c6c224d15286b256734a895848689d7138284492b090eb4a91368c16362131b1019192b7c9cc39a548289e87db0c4df2808c984a3e4a99)))))
(br 79
(br 71
(k 7 12 0x4ec22e3a8accc27b2527a2d90e770312180a0a03ccf64b032b709243010b0d6e4b053dc9c799fa81a0b2b098bb5fe464d10873126268c544ab041e62a898487913360a55fa2121c5da68c64688ad9bc68a95832582c6c849fa1e64a808fd3b49898268c5460c052a46493cc476c9454d2760c064222a4950160cd4ed07d3464a1447d8ca960b0b)
(br 78
(k 7 11 0x3d9dc3acba830d192a327f92518a44a660b1b04ac5da24cc832244492541c8492a5a9580822f01464f68da2445e020e3591be4a9582b043453d2df258b8832249696a958089531445c648f86f93c040e3592e8951c4de52c960af304ace3056288cc151246d0b2244886f60cad2afd)
(br 127
(k 6 9 0x20a892b4a6a1b0421c9598a32fd1a22c6920858ab467a13d84a24ad20a8ab463e26442582952244550a60b444aab662224ad20c38906ed08342b46331b)
(br 57
(k 7 11 0x4a9ec82cac84a0aeb202829db0b10185885a0da21a34b2468b9434063eeb1157c95782cac80905959a30b4ab046288aa6250d832b4abf43ad234acfe8f9194ad358589ac2e6ef30b192841bb442875a14c141c2449492a0d830568898932fd4158a10a24a8558c548ca7a484b192c244add7053e882b4449531768d14f61227a95c960aeb08f9ddfa23ed12b325829254f4a4906d184b052b1b)
(k 6 10 0xf2d12b64a8cbb4448b1389594ac0c3e8b15684f6b715448eb304689ed2b09061296acb052afd1a23e91249444b44ed388774f43c90ad11a32524a0feeb9598c5287f9596d2b05)))))
(br 75
(br 86
(k 7 10 0x24b0958d0b094b04d181841d82c97e92f44cc90912e9ec7990799a268b8488acc5252551385a3c44dda68a1612b093f51907eccd0960b24989153b56289c2cd647c8acc53d2628fa332f084cbd078fa544bc556730b8ac4d16ff0ba3790b2469abacc62554525f35494f61ec359144ac2dfab9)
(br 88
(k 5 9 0x60c2c79835c1532d120a4550512f2068b09798c322683c947fc55051077fa170960a54415e6b9)
(br 84
(k 4 6 0x23cc580885a2e2b0711911f012e642f3)
(br 82
(k 7 14 0x609f48aa0ad1314609fa950c36090768868c1cfd62a747e9194ae0a24a4664e7b1ae064143067af9898409ec408331bd828b4ac4582c8c1249bd053f4d68c8829ae43538386292a8b24e7b85a3c2628cbf43e933070fa41d2ac11058390560b44d61827d182951058390560b4516ff24242ceb12590885c86ce9f9ee0e13f3ae4b21345e610742e632511947cf695b0dfab9)
(k 5 8 0x484fd0429ade649507479253dc04909fa11348ece819ee02c311e0ca28c94f6d1)))))
(br 71
(k 7 12 0x4c525414608a3a668b83c044960a1fe8eb048ec1e0210f80d34283033dc1d729d1153f5054863616a4f12244d3a3fc0cf604ecbe2627666a593d5301a30592d6e4e9bc0c83921829fa51537819278acacd644c21ed1929058cda44961e40d07909058cd4c22a4d22a5144879c55023e50560cf516a5)
(k 7 10 0x20a838d68db04415015aa643586b4c89ea54891131b1ad822027eae4ed3da7441e36a920e40582415014c879a0e7ea0441da23ccfd6290544a746089ec54378891f50b1383bfd4a18a8aa030710190bcd528b)))))))
(br 97
(br 141
(br 83
(br 63
(k 7 12 0x4ddbd3f9288ca148f8ac0c215da255034fdd2ff09fa15da10b31464235192250a5252ae99a90392a2b090ffa889d1d2689b442a267e2324f184d11fe8fa7f2152a2a22f3d0e6d127a27496529ff430d1225073509d9fc65830518a295d24c4ca3a5368c82e696791029898252a5656fd)
(k 7 12 0x21c8f18c3f5823b5053f50a0896093d4c52542b3c214deff8196c23cff609093f5192127fc8c3f4ff42cc4848711a285829197eb3c3fd354660a3a4957eb06a21d2893448acac44c649218b152329a96f7eb0482c7c8c89a995177eb3e4a256ed4146792b98bf61e73))
(br 77
(k 7 10 0x1525a9c443a1426ebf1d2a50e99fbfc5f9155893f74dbcae1633117f251093fd6a3f552e920e3f66216a7174891afe4a43ad99c4797e1d28f3fd0f2b854a64448575aa163e4147e9d2a967a2c0c299528fd40d0e4148ca62fd5f841c64d1207251c56242429533053f52a2d4588d152c1452bf416a9aaa4b13892aff13f06d58c8ca592c0dd27f)
(br 69
(k 6 10 0xc14a91335095224d182868c1482a06e99a874a0b3922682c55038c8264fe13e3e194838791f05628e92624ae82bda55faa51e61071941dda2fc5fb15fa2fc8e94aff23b070e241bf5d2a9)
(br 71
(k 7 13 0x3a433874a32c1206455197d8a4cd60acf39882b3c5266b153fac43d87689cd4d038c98a7ec1c414e27eb3cce1da7b1a2449271fb17038afcd192a3303679056092cfe4acd1464892320ff254660a7eb047e9038c89ac14ed24afd465f6cf39a743a4fd314ce3f47f9fae90ca9b91990c14fea5)
(k 6 11 0x20a7ea7441d317eaa44f424a734f66b0541d821d2b54c8428368ba7b7eae439a06894e8fb11d749db071d22157262bf55287)))))
(br 129
(br 126
(k 7 11 0xe911938a02bf18a49492a3dd21168f3fd2aa507323c948c18aa566220420acf4e9c416c734ab064a8c89d809d2a710e1fc3f9ec671e48f5295112f3f23292832d66627953892b3d0724492a3a9ac053ab9)
(br 116
(k 7 10 0x23c2951f171164da8226c389828f5ac84112b52e52e2354e48d370909b5484da04c15294f1912e25d622a28f2e54a4d447c654e2a22951684a3d294dc9426c92a32a79f9191ff134b8b1232a76087f26c4d845cdcfed13054b05)
(br 121
(k 7 13 0x194fe1958aa52a48298a4aa742752a23a9287b8cb3d729726e4de4aa792b67a9c82852a74812428aa5492902b13fa6c8e858a6cc5928a52d42362e8ea3293a742748b8ba548c9365ac860216b3d4949092b351629b84853963618a91949c33d3b2b4de0a8f)
(br 131
(k 5 7 0x4ec744953a52c64a914a4653a2e52e2951ec507137959205235f8711164ea13254051e9b)
(k 7 11 0x254d149c4fc790d63da754ec51029b0a54d8f93c81bd8a1ad36a545836a9452c16a25346293682a94586560f73538b3c388a54d8d12958af94e93749c13a5ad6e4e56e6e7f26e128f0b12750e1629512a8d4b90112582c9c929094a88d0d689855ada7603350e6456621c64a8cac480a32a5479310e32512a448cb010972748f9da567dc654ec1)))))
(br 135
(k 7 11 0x9b2452152c150120a26e022950192a647692b26c99a2d1e2d4a99484bcac405528b20a4aa4258a029b4e83da74a9256975cc1c0713fc16564048ca95163444a8959c64b0513b3d94b25d17014e87134491be65220b2b25623e268b7fb0445898b1453c644bc22d2aa5a9c0480a329fa2e2333f2dae6761fea7098bfd4ec508b7f9314a54e9514a2752e1e50553ae656fd)
(br 75
(br 153
(k 6 8 0x3a48aa12f3304405197987ecbd3f83cec5498a306263160e14a5cba5fa1f307242e93f5ff2b12a23f07628ff11e60c048d5a8fd133073cc83913475217fba5528b)
(br 147
(k 7 10 0x12b3ec8aa3280a127ea047e8fb609d32920282ac641513968653f5821831518305242a9c043ee9290aa7095a913415093ed628f0c5828838c87da276f8082549b92c14fb9faa63e4fd12a18b6192c16569d20a7d89d42467c15e6425d2232fb4adfab9)
(k 7 12 0x8fc048fc147987f224d10ff3fc05823fdd3130a9315f2136e97f91f1dc22dd2a926cc58088fcac9b3160b210a9799012028d60c549184ab04f3246e946937091f67f85c9d2ff456561d24a9732b8fbf4849fa839150c54662b071257dc24fd408609e7051e7090fb8cbf44498a4ac1d3a1e7092323a55262c1c8391f95907465f6fd5c8a1936e91d21d3197e862c1e432b1194860e60bedff3f)))
(br 69
(k 7 11 0x13a8fc148ca3efd152528fd408fd4ec1c2a42525f54afe0e4bd077fcac424fd409073f50924b054ebcc74a02183019a8e94044552afd08f80896a3232c05e623e5f1bc8aa3e0e22a8f7eb154a14a4849793533c75fee91d23fd7efd20274bcc7e8c514b014e8c594931404e97fc1d5333)
(k 7 12 0x1624ebccd74b115415f32b13a20a92be44668ec158bed1e06798305109928958991541656f95883e64a808fd4066b170c1829fb2b4e8f93f50114b35bcc4e982194f71320b2b52a3c1dd2b79a6cff27))))))
(br 77
(br 129
(br 116
(br 146
(k 7 10 0x10f52a2c975141fe4613e8b102289fd4b1b0692054a91a7484893a5c34902a521f234e957051204d13fa96377b0b19a96e46d4a1fc9d918b70fe4293b231418da948a2533126a5b9027b0b19a902970fe3987797eb58d8971fd022c4d14ec8c8085053a596889d46d3f13b2340a96fa43)
(br 130
(k 5 8 0x13f14a9fcf4a192f2909dad85a9a284d6e87271a2224972952b2b212688e21169dcfd4f19)
(k 7 13 0x49c5294f210d152c65290bf53e4620c951954a2d60e344718cd1422c4fa9e7fa9c4787fcc5161ff318dad64227e38a2c458819f8ef4fe36a78c85acc477a7f1926327102465ff232a29fa324fe861ec29d0a5a95a589b4890ea4490e631b84cd49393141c309034194889295070a79a8893794b318d88322c2067694a9e32fd)))
(br 146
(br 78
(k 6 12 0x3fad423d4a8b2ceab93bb79bc38a9c16e698085fadca70f66f409224149516abf3892123d093e5a21c4839f28f58df47e852c0452b450a20269244f62fc3157e915b9147797e2951efb)
(br 141
(k 7 11 0x19a58a2a2d54a2c48b1ccb5b7a3cabade5bc712d838a14b78fa38a2c9226291a2b5707b98a2b6f39a7c2d442e96915662a21cb12decd564da1629133832a5452d5398a460fab75662acd39bbc16f3b48d0b8a87d3147115c9190e0e4ec2060b5348c33a4f0b36afc68907908a5828ad0ca5a9c50e22a82881849eca54a9071b436a46acc556245483a468aad57e7f)
(k 7 10 0x12747d4d4510f82ca4264b1328cd2fcb1398a54781fe6e651627303ec556252a3eea670bf5b8b75a89194a649fcca25c758f38a9fd033f03e53e5fcdce6264ad19a5fade5241cf317eb740880a94529033d0d1529f30527645616bf0718ab351e8b1325b96a214992b43fac4ca19291a646697eb73985fadd021354c6a7270657ccdc2d4652b66a5bc2d1f09)))
(br 126
(k 7 12 0x4a4a0a529517e4aa0e7db14538e22823fc6d121cc2df413794b1b22a8dbfd2a1cca51154784fa7e455df418da259a23a8d9bc46d164acd445bfc50512b75fcc4113371c5167d8715388b3ed7e09b94682891f6911c59b1912a4745bc9d7f01)
(br 141
(k 7 12 0x1de4a8ef42ce331095214ad988ef8c866a24ad2542256e2050abf19a9bbbe7b410ef5698a2fccd8ca62fb085779414a8b55889ebbc77a3d9a3fc8526eb75fb44a098a4fda24553f3463226e8f2953f7dc141ecad14710b35a0a424088abbd6e899e88acdda24544de2b4d0da419de4552353a14ad8c8a094b85c544a815d7e892550a254b156cd66309)
(k 7 12 0x7fc750910e23d63150ce344a78c8c522ad122b3127213784d36de11533cde17191378a891a748ca2b37a6c057e425154c426f0907377c569ad108934471a6c659ab726e49d3b4de024dc8493aa73bc47842c75234ec067a42429cb580c8498c552a5888ea630926315668c527ed114a23e2b1982bcc94a12809018e8c52547123c3ed8a8cca62b07)))))
(br 121
(br 141
(br 130
(k 7 13 0x19a670a3903255785b9027d3145464ae90fed13683fc9c74ce4cd44cfc1fd020fe9fc96421fc85335a2a5047cce38d252a3ed8a524a71c6331514e6899a24f539289390ad10c24f963253f93910a38a9c52a7d160e3190e2e9071a387d9fc955ecf28214738b3c4f8719c9615464e66cfe4aeb)
(br 132
(k 7 12 0x4653110a92c84308e629c449a2ef42889324818acf456856c549199e7392ac4338ef19c7f3d89fc95d69503f95f3127e4659f6f9a8102af2149d67d1c2d66a91cfe4ae90254cf578578e741205de899e89bcd44fd6b3d6889f99f3d7484fcb74499e62162b53264acd)
(k 7 12 0x8ccd51d14b250b1929de22c15e67d64e24f549a093598a546795eb1095a4a629293138b35f715232988ada08812442147311239c56b33129298898a2439b3c2dc56b3414a941077a26827dcc433e8212b5538c959afd)))
(br 117
(k 7 11 0x10512f92c244b53d24e9508bae9a292c8602475210ce33d169fc960a0fe8519e3f9ce13370af9289f95e95808c50ff012024fe4a8b24aaf8290120b2584a0415138c960a10268c96124dd3f4f4a9cbc9392796a7a4fc428f70949e4a9524293c16029d)
(br 147
(br 57
(k 6 8 0x10121280cf44e95384c841c62a494f984a5484a2ab124a54c9d808b52633509733ea72584ba454e4a5162a1bc8faddf22bc4095f5327d9f05)
(k 7 13 0x4050516309162b1932405056896a2c4b584a3c68a7e84a04849a212a74c05055aa7442c749628aa0a859de3a6032d1125ac251e1df19212e916a58c9449612d11a23bd6b014ea5c7ea0a1c62a42505a987ca2a7d2644269a4962ab54790540485bec8ca027494f92c2492a0a425d280ad53aaf))
(k 7 10 0x1091015a9a248e129d20a678571fd0233d3a8b10790a2a20b1920e4250727f0540c86a6404fd1d280c8497a47090fd8ca436308edbe02829f63a52584cfd3a414fd25e91c248c92a41dd32104a9c4e715098c2c1c5d24ac1e424ed234be2b6320a25e128acfe8aaf))))
(br 117
(br 131
(k 5 8 0xa0a4242cf531404242953160a46ca4ca5da80d0c80842c2437903052369484299b1b92bb4c753)
(k 7 13 0x1253ec20e824841c44190d4e4b05121928959892317f3568c244c6121ccc58286348c82d4e024250b18c206134521329057a050187839bb61643d0b84d4c8593f54e020c29512a8116a57996132392848464a564b0912b0e72109f318e75392c1636990c5828f942662091214813189f2fce70517e7ca1353213239284ec8d0509d91afe02b7123848fb09f48d0a8ac2636ad))
(br 125
(br 141
(k 7 12 0x67066a2ab52b84aa14a911e67b35166313e15cce3355e8327e778cf57c8c11f35849197e8ef12afd3b4f618c7b13242d4cb794eed0de254cd76bf66228f638a8ef17f4710aa791921414414d1254c735105a4d1d370c7430ef4250b230992152584885828989c4957ed4d9e73)
(k 6 9 0x109929fa4852583d4c1bcff23e0e2132356840cfdfa971235692517e82bf4e72723223e4220a669c42060a66bf506216426a72512f8c92b8a88133616fd399072b646af))
(br 141
(br 119
(k 6 9 0x569fc84a2a951da2b62ab12121cdda1319ac2515689234564a225230fa689cc225233393148ce6858cb344495e2a7314183fc28bb6a73139833c651d07fb3c9646e9)
(br 169
(k 7 12 0x8b1cda3350e9368e944c2498898c1e821d24acc612fd1d22059e8388352c143395e2963e4e60e2730703aa24a51c59a428672bdd2838c82c4cd338fe16a32a646d399c44f95e588af66a0c338833f95e39a5662ed0af27cb17687f20d4a0c6fd679050cd988cd9cbb60e918ed48c7eb3ce725)
(k 7 12 0x12322c7f22a829cc10b1984866cc5da688a50ca39cc5d207376cc420ddb19b19052626106198c24b51d233e0ad1057ba51298bb68615a8cc246695aed0b5345fee991cd4456120e6952fdfa48c919cc2968268c74a0a12fd495d21fcaf4e44f8c641985151432059e7382d249891d0b591cd525748a1b3d0782891ba459523535071914b254c5db21)))
(br 135
(k 6 10 0x77b34849da4a962ad1da91866bb423d4b05a9c94282c50a5a9c960a66bf4a18e6262b748e522574348dfe4642d495a6a472127294bf47694b0519e9188b52c96a6e9)
(br 147
(k 6 10 0xcf242829d28f24a7e88174abc335057e857a04a9a75d28348c33c4bbb64a7e867c960a0cf829db6311e3b69a12547bb45aade622059f5348dd273)
(k 7 14 0x3a52524a848ef4315a274a29ff0974c8c839d23a6023a4ad23e4b533bc48425e4b0524292ba6a69184860f5345891a644559a82adc66bf4a699ee9398242514c909a9c9492a42e911577c8e964141530e28b184994096f05838ed74c840faef6695a83c5453d079493276bf6c6af))))))))
(br 117
(br 57
(br 91
(k 7 11 0xf920a214c184a74ababe95a9c3b53240d1b53cc48189f82a1e41482a757e16120b2b3fa6440d0ba090b42505b0a429f3ec9492925829130de4acff054c84ebe421f2b4ec154ec513e0f72b0ca6f28290a4a9f0799590321f2b4e93ea782925112a705fa464a9f84ae453a7a29e4a17e8b045c1512990ca4591344a9e6e20a9f5c8774853d26691a7a979ac4f47797c4c22c7789c14818b54264689afd3b01)
(br 83
(k 7 10 0x80a0a9d143959a27f09d8092b82b1426a7167a2a286858489926aa19c4c582c6c9291d26ea9cd6024ac4f99f354060a24b43113a1be489a470124a80c14fec12064b44ec96024ae0a13790a270111b6792b4fc166a4050941451525b7cd48093782d443e62e1f30595d7cfe2270154889a2af92270123695c158af3)
(k 7 11 0x2d52a6889580892c2572f321282afc2127f42d2a404a1c14e242da2494418f2d122afb04d506d12629e87f92a550b0907d2547f1c64b058d9054042d60224a9a9dc9acf6122872582a549292a10a83143496169aa56124951d2aea18a33580b458229f0524e38a167d1177c92582885a6b314f6129506f2d52b0124a496124ae0ab928a12b354961248438a54b980b45e69f)))
(br 65
(br 92
(k 6 10 0x41482afc4e95220b0b1c55e3b4714fc1c2bc90a9e6a27caf9289f08d5793f35849210628e34753d3f57885974714fc960af3)
(k 7 12 0x264a918243d3f8da9c2a57e3cc2b28286384885c26535d4ab055e0fec109e45892c0cfef32123160b1b5399479883aa57e0cf45bccc15388d1c483a4a80bcc2352a4960ac157a043898a1f6d141417f3568c26361a32520a4164e4853d81c044960a41606a760913113688e262c9415e7192c143464b090712553e57c05e6216950e276c94469dad124ab7c060e9d))
(br 69
(br 121
(k 7 11 0x44c89c040de6152c143fa0647626485138088d8487f33e0aa724a4944fa149aa4a98c561214e9514ec515e4f87153c960b1b08904f66ea582b143fc056e40482a02c52028957892c241359b9964226b3789c048da269587f33e6f0553a0492a26226d184838c94c5828a710544a7e029d)
(br 129
(k 6 10 0x10b314ad20a4fb04809015498b0713a9b95a4851526f0562a620894ea6e4dccb2126e2671d4eafe020879056121f2b53a0420abf38a7427e7f43d4e5695318423a029d5f9964ab7)
(br 137
(k 7 12 0x3fb0484a3e4261f1b1095693512f9a9858242c49454e73054561662a060e15a82cd462ce49ac54a98dabc5489d153809daa983841e1661216b52a5323e5092131b56afc3b462c144551256c263642c62c144c9522fc7f9bbe42fe7297c04ca3144dd122369bce58b054249a9054be6f01408bf202a93353ab7)
(k 7 9 0x24b0f24b0b0a932838abca940c1c2560e4949f8288584c6c7ca021828d8482fca7258590b0d1468bf85c263640480b145788140492bb57f0b8390b24b09071928818aa130724a4e8475254093abf85c056f33))))
(br 92
(k 7 10 0x22644d4e29de7352264852344d6f2d2468184ea7caf79c94a195a12e4fc2e4a13e5792ef313e48c91c4d2ead9a8216868189d2b6273513e4ec956f090bf50d13858b750e0e122ad25c89ade12ed0858eda1abc9f83891092a447f4f98c4e6565294e4ad3b1309d92c0d6e2122449d92a7c8da422449d92abc8d92195a9de705)
(br 78
(k 7 10 0x42c6096e92be492c249298249d6f010c55787f314495f32b5388914ec55bc4c26b0120e954f83898b255390131420284d867a895bc0c22495127809c53e5788191b3d494c51034498a1c64b0542481c054ef3)
(k 7 11 0x24aaf105799034264aa70c525c28671929a2995793e3144ab054e2449f5bca44255a42489a956e525253cc426864266b1309122448b160b390f31493ea05231557879b4430484b44c6425e6954f889c14a18d146889a256f093cd4f1b))))))
(br 121
(br 69
(br 141
(br 83
(k 7 11 0x4648c919688fd465130926a10a16e8544cd612254accbdfb3109d23321829317ea9409f20cd612224e923ed10a5106de57c660a4bd0523e957eb042d4ba315193c92a0b79ea32c1a68814c44c4f2ad23298a249564882d2497c6497cc4e3151d21a30909bd64e3053a66a5488ac24e913a9b8e3058c889465facf)
(br 79
(k 6 10 0x13134442d5a68c94a098220c4556e2266a6b84cf444c8468b344664a4d61218246cd616e911e494e2464fa2958a4dc9bc249b99efb44937304448fa38cfc23d4a9ab3da305)
(k 7 11 0x20b190d6928fd0a524a7795c14ff3f0a582c7c10b52a0dd24ace90cf54c64e242c52ba45295220b498ac64fa454a562884984a90e2928b2c653589c555a454fd2567dc1433505959f6712622a6327da0c609358ac4d1249444d830919e4f5830507166bf4568e23f50b60c552aaf)))
(br 78
(k 7 12 0xa942cfd08926a314ba38a0d3e4951f12582cad6f3f24a8c8c51a2448e3213353e3e4e927a5b47ed64a58f8c54de3b014244d5f63067a909d319538e918a425d241e4a41e323a53d809ad6f3309ecd6024053d9093d08d2de7b018e8c51c47e98a38a9c41d1e328e2b71226890538b3e4a3042253e67c84e90a76092b67c163303)
(br 71
(br 129
(k 7 10 0x131465250ff5f20e4ed338c8e94f60292dbc52a422b474a0aa58ccdcaca02314718ba6e19a9ed3e661d34f8588ca7b0126629617251f337b7a7c8c9015a9524056f4fb3c24282c6421d3e7695a2e4648ca9490a33313e66ea7)
(br 153
(k 7 14 0x95344e93f4b52a42b5fa9e854a9535908fd3459a9f0fd4554595919314718394f4ad074644264a8c935464c542c7ca6a718ad86d23167a42cf93f4859fb092424d4a574c66a61532129e20238d86bf1510790a5f197dabc4f4f93f62e25c80902fd849013f497bee324c4811c42a519908b538d862aa712113752ba61653d6f8a8404f92799a3a632217618ad3c4f4cd92a2a54d3d90dbe0eb7)
(k 6 9 0x1013f4a6a624bd4783c849786a9e9f71520a45df28094d4c45b952f91d2548fb202a985c1e4242c41e26b7848951313cb14ad256839c45b98a44c7985d862a42c8aa264551380aa52f4b)))
(br 64
(k 7 11 0x20c2033383a7e455520df331fa8a93782a033f52adc82a4a44d12267190bb2513574a0b21418e224a74854e164568f214ce327d1d225cba41ce283a2abc80a1219f2182826719849fac121240e32cf1218c882c64e2282c962c568a33e6ea7)
(k 7 11 0x2a454adc608be12a38ccd9ea71194ae0646471314d199a7c1d28cc84c13e92522a7cc4c92d3c6294f2b464e244c679834f4f4988e29090b60cad2aaf04954a7f819014167e33d035387d27b014645bb44c513d90a4a3e98a85a568cc0d3f37)))))
(br 61
(br 87
(br 141
(k 6 9 0x49444ccd7dc5498a327d88966bf44d67a4d632336562e49ac64c57d8c533c388fb3f92c144e9324888f0fa568ca9924a5c95a91318652b49aa2a82935416a2893f905112569e4e93351b09)
(br 92
(k 6 8 0x4943ee6a4d5d301092cad9e9fc14156024ac85c1c7dcfe0b2113548c82a4481319051d266cd51b090ba495274ad3f8299afd)
(br 162
(k 6 9 0x23c89a0a90a9c7d905538913f4f9929c4245de389210e251d23058c9f483a1652e121f4710ca4acfb0b93ba4899fa07d48a0448a3e2ac505198922ad)
(k 7 10 0x404fd4651527a7dc848ac5c80a123bd0b8a87f16a7190d2c08d8b88195c54fa0e232c95054c909455015ac9c14e4cc04ca4b4732032733466a35124d493c1493c6493c94e224f05628992d48311e41ba4749173bd3f809944d482415d241e4a29e32711fa3ee4ec52029f9de8b884c051a414b53891725afb62a26de9d))))
(br 75
(k 6 10 0x4848d0f284c0c4ca125ac9c3bd035386896a95109455de81a9ce617468ad481a9d1f4514e29e0229dd23f47f4a880a12819fc8d68a7424f35848fb29c49e6b097e8424ba9f29cc629d1ab9)
(br 83
(k 7 10 0x12f51c1446527a7977d9c4d5de26b614f51997a8f6f12b4f909455df57082c7d3e95895425de24afd8b9fca19314f5258d85cd3cef9581551a45e7ab7a74469599e9314652ba395b8bd14959194ae8e8bc6cff03)
(k 7 11 0x2128927a1f437a54b920a327312b4a8911e438ad51e3147110b9399e9ed844753580a4a08295224c59ea336f4e882a4491a74529e573031d25c8b9988b549cc53be7a8c92b2163898b5b9283a5de892541de6b4492a9d3f8d131492a46344b59a9c431523288de7d1f69590568a54e71b))))
(br 141
(br 87
(k 7 9 0x1d2a524a424fd9899429dde4a98a4544ab06124fcc182cf44c5fa8283366a8acc4334b73d848cd08177c54fd20aa77da243f51599909938a749ca913e40c56ae454c14cd4122a4854b251828ac268f19)
(k 7 11 0x1facd20a992661fe4a68a94494e94f5de23c424fd3a6ce26b09a989ab045bcc515abbbce645423e32608e9304d1529136f22a7ec7c3f515abbbcfea70a95c9194e88934468a94fe4f49ac6484c8c1c6ce2633d20a58c66af1523e415099e905425d24263213d9a92b0927a5be6f0568b04e69f))
(br 87
(k 7 11 0x12741c80a0f3324a233079996c909191d28ccd6121632540480c144959e45c6198994a9a2e8993915101456c28ca0f2107192b344487d8ca0ee999c2c2765a42d3b90a46274cf9f8328b944c2e4e3f50128a3f5234a8cd9aa4b0905d1c50247c54589354951590c6666fb)
(br 75
(k 6 9 0x4d53f0b0b67da1681058c2dde2433b1630b818d193a3c2029922680b467626616232cf26a52a7e174a593a7df69d1fa1058fa32fd9d827e6b0924f0519e4fc64fd7d87913e9d05d4fc2616b9)
(k 7 12 0x216464d114b0b26a3b89ab3cc168891a6a4d642acccc82c2c82ab2c17d9cd3f2723a1fe2e9188ea4a9d4f8991823bd3a23c9d3fa9c5c921405254645b4ea7e7614a8f1d2ef26a454c1b0a32478a91e5724ea7e1703))))))
(br 125
(br 69
(br 141
(br 83
(k 7 11 0x67c94e219e634acac1c4fd928ed3f662651fac52068a99a27a624c4e213131c55520c69aa5f317ea24548a0a63358aa1218d037eab4454a507367a626506531a251e3f5150fb05153353895a0968f20a9f011ce66d20ea6ff429050a582c0c82c547fa158319)
(k 7 11 0x12564a6b037e90344e2aad15399a8e505594c512678718aaa4418629fb531983052a732b8549fa8ad846f11b0914a8acd66609abf52a7367abc318e607fcce2a26a82d6e06631353f4c2399053f53581d4cd6081c14c6890bf7e9197692528f19828bf9a9c59e9f))
(br 126
(k 7 10 0xcd1354ae167357d8c33e7e2048f10bab9cd5f5315a27d29838af2fc5fca616202814a4564794a8af2a59a42c5698d7e8f8a84793b4111541ce3290911c51ecd038abca5a9cbe33330bf949012b5454dc6295b298a8c51072b53e20e67d4d7f2508f5fa6b018b84f94f0526664afe3303)
(k 7 13 0x109213132027ca128cccc2b48f8588f9090b84827685c54e2af89894ab43886527cad13e679c6322bccf22abf85a3e662b4569c44d6ae4f94a56c64c581c948a899d5c22ac95394a7fc84506ae57c4c57a672f153538812955e2aea729607058c824b2199a7c47852c1447c56aeaf85b0410247abd063142951e2bd027f949495db0b1022fccda394a585252b4851c5db19998a922ac50a92757e4fc660707)))
(br 87
(k 7 10 0x414669eca50ef9e9338c9a3152a68b8654f454d3b89a671977c943351a464a920a90c2d1e2870538c1c426b2478824d50944909838890cf5ca44329258391258e3281081218de9a9c60a0898dcc52528238c659afd1124686f4f48921637b452a254c90b0c9e2e255dea547842d2a92c24fd0ba254de52c14ca3bcfd089a427d8c9094491368c5425c718c9124a51b2172768c1502c1)
(br 75
(k 6 10 0x9399f0b212ef314103090a9c6612b13188ca0258ccd2777a3c4e973070b14789f85901465090958088184c9447c55dec1084a2a9533666253152771981a4efd)
(k 7 11 0x24e8f2e418319929fa4f49096260c64d18da0e9d08cc94fd11268c6d074e93c2124ea164e20b277e93d46490a0a50ca1c067a8c94368c9d8210b1510a6d0b1416321df3d4a90568b0636730c59e88aa3c8a89f91a1477b06321314f50aef4493d22a82a246689fcd52342c64405de1c4ef3289fa16332519e4c512505058cbf4929019e90544842c54204fb2513a47a942a94b058cb0606a7))))
(br 91
(br 83
(br 127
(k 5 7 0xad15989b448a9fb3108d958cd19a8d29b3d9daa7192264d6424ee32e9)
(br 135
(k 5 8 0x4652524b531059a8d10d1ac8fb254c492ba69729)
(k 7 11 0x13b2546c8a9f252d3552913371010a23cc94419d2668f319ab88a8a53051592cee6e4f4809614d64a8ccec8aa3298c6cb481762b3b56e7b37b7a3c808ad92a324e925466668d89d51492ca65622a908e73119a4ae0b194068e46c9e90544c844f4c69dc549099a748c12360b199ba7c1c53a24a3ec14e9334fe4046883ca04809967b25082a6b6bb9c649f3f)))
(br 86
(k 6 11 0x4ac8a8e3314dc12c7d1451f2524a455099bcf48ea2a3891906f235220ee62a0c566e0a248a3e4abf0655f9fe4dd1f131199ba26e9)
(br 68
(k 7 11 0x4752b3a482a3a8acf47f91547cc4344e99583fd531598a327104ce3a8acc5197f84f97e84c645fcc53d8da0c5493d4e8f94d6a6415158d91523274cd44e54a4c93b3d7fc4c829098d874cd505909414f535416324653d4c44c666a0aa4506325766220c6f68837b45419ea962b3709da6f2144e6a8e89dcde2b01)
(br 62
(k 5 8 0x11541ce90e31912199a1622b0b39c95011f2a910a26e1fe26d13a4a088594e423048174c9696a5)
(br 56
(k 6 9 0x24b053a40e63091b1599afc4063a8281968af992a64809d2a910574a028c90720e7cafc60a0e7cd4e4a9d)
(br 65
(k 6 10 0x2fd3d17f013a44de7ad11a2c11a27486f32c1c2fe0274aa42fd8a1cdd29f2023a60e102c527265040cecde1a4c12066ae98c834a3c2146f92d4da2242e9272d10e97fa37310652060274d967aa5)
(k 7 11 0x80c1cf92a4474f980a746094a54913123051e44e932bf6292914a295833720a9ac4c9898216a37904369442b2c1ada626552c95d241432c9482a2a1d282d6410dd2829464aa5689334dc265a232cec99a6ebf0bf1964ae92a69bc4e028f)))))))
(br 83
(br 126
(k 6 12 0x236e915138a565695908fb4982408ad1ecc267c5ec3250c251cf23fc6294c879947fa24329131bac8cd3a55331182389024688d9c50567c6423d154666f01)
(br 116
(k 6 10 0x20a415ff5114a2964a294ff14a7fc6d6b82c641036b298f62428cd4c16b3b90890cee321fe2f3d4782d4c68cade8f0e21262e9ba7c1c49240cfc84bfe3735)
(k 7 12 0x20433d0252c64408712060a204f2c52024088ca0acf38cd45489522a45662899a98a0a9204899a881226133d2aecf8c9352a4c509aa24c51c53e4248ab45ff1942c6c9aa2a92898a83354649ac2636ad20a5692a808106b30513a47c04e233d132d64d6373d081226123fe3a52c1632c1)))
(br 79
(br 71
(k 7 11 0x2a4549377ecc45fa7aad20ac524266a0a484c5418fd3066f1926a549fa1833585ba49a8ad14f988a560ba6167e89162c943e50520b2b41c8a9f2bf92921183058c9d20209233582c9482c659e71085944b514a295831941e421c4c52330709685bf57e24a9ac2dd301)
(k 7 12 0x3149aba519109568fa425133718a3055a42cfb2506099f61929c446e62014ce2bf7ea3731568fd3051b8c92118238c651b74bfc2369ba0dd2494e91d31926674a3646d9ebf388e93e9051335fbf51b629cc4184c982837490162882ba441d0a3d9831923a9ac05120cf8da0ebf24b0520a92ba4e29d))
(k 7 11 0x13146447c044788f31c948ca02fd1d242d323151918a8aa322748ea06030722a8d90710b32cc58a224679c6324c51d4d602fd28a8c9317e8899aba5523243f6623f60e7c994378892466a8f22a455194891908d46e2b0b4d4ada6619e16fd98bfd5abf))))))))))))
(br 104
(br 118
(br 97
(br 131
(k 7 12 0x46a94b71e225656a90899d3195294d5b81f4755fadc3a9c48c8f18aa155333058cce323a552970a1a75725b846952979d84ea3c58952979588d2dc4a93389aa5170f0829cd624589523a9d99ee954822d4b052c56f1b06b9d88b48cfb11635ced7e09f3b6784b88f2fcd73b11e8f84eced4d4a57e4659e8b998874a42a4b72787b1ac575fcec8ca2afb9f9050e33904ad0cef1f23c54b3e36a3)
(br 125
(k 5 8 0x24e90c145cc665e4bd3f88a8c428a514a7f1cd1e23c7f11e9f95d471b)
(br 127
(k 7 12 0x12b4d29452a2b19273310ea2b65d254a50953fa9e9a0e6a72960a851152966644c1fca79f9f32b87889a8422516a907f35897c14f644d16a5698b112229a7b224d32567342a8444e2aa929a5054d82a9636b712b9f88b08b5494b1d998ab2c4465163fa94474ea55aa636e9)
(k 7 12 0x2952b0a542c6c509138a92544d4ab711f0cf999a62ae4f1351858c3d135b82ae4e951a6a588be43a4a3116b79f8a3938455d2ab6982c447a94b995c444a4b995ade1e12f2743c55b4c34d2e16d4a67a2a2e4ab93842cbde2a38992f10a39c7c7890a284b129cdb3f0670e68513f5b9f5424ad2b1506d5382b69fadd0b59509728908b28d425cb3c22c959fd6e748f15190a49c9fc548520cf144a963705))))
(br 91
(br 105
(br 133
(k 7 10 0x105242828ad3dd3424b3949d5a2c49942cc43e92624c8b27d5a2c5133a5524954d11d1f66e55ba543151164850520a9f8d8a6cc48ac9420d25a98750eb270eb159bba427e4a95c151e083a6c85fe112414e947a2d56a5)
(k 7 10 0x4ca52559374a452bc4ab89be4488fa1f51213f1b58844d12ab08989bc41fc8553906448831065b24a7b4fc6d4b0515a528552948556e36294ad2c62a4752114b0511246d3e294a945c563e2ac0f6855090548842c14b152cec428b113b42aa6a541c6e3214b1b20cab145215155094a7b2962ac7ba19dc1f54a54a2e26ff))
(br 133
(k 7 10 0xef6695e368324e3be3626f271623bd9b1b9891b8a9cc53507455fe0e7372e64e0eb531323aa0a1d5058acdc3aa0ab957a4c0ee8accc838791522aa9334e60bf99cc48919a4895b1510f41a26a545854c9998c850526693a2b133340f6898983abbc448eb5341a955eab)
(k 7 12 0x125294296424fd152959aff11222caf418751431539c142955e97a4a454a58f9194967e27c318d641a4a5cabc42945948a52164b53065455052150692919235054a4e2415733f83a8c2fcaf9984ee5a2664af1a59294ed538d8a5ca422d0a52bc5f241ca549c94c548aa0e1dd4af146e0a29426a911ce36266a5038912a98a94b1b45bfc1d2918a84b5168952c143991f5191657be55713)))
(br 95
(br 117
(br 131
(k 6 9 0x458e6a12a44791541ac42a50b9989fa0c4e9cce250cf6455194950a9f10b9984695345898af50cf641a642e686256524949510a4a83dd1496a54e3432a5322748ed144aca51aa3)
(k 7 10 0xa324a2549d234991454ec95471311345546fb0a1255560ee9ca4e66aac3347232d4d330b0af4c88f588a1c7d1355865156cd21442ac41d55647aa4398a9949569513e4cd1e51ae5f612599a868f2e41e532469153a847ccc90a5b434aaae1711))
(k 7 11 0x11308f498e923d074588f2643d9394cd274551e93115478f61ee22455d2ab57c2c4155e08f54ccc4fd334cabe2222a22aa942c42c66668b83bec33d1524a8a892aae4ef908b4ee5a8a88b999251323dcb515a5c1e2618c8ca0a7124e89a0a992268ba328d0ca8cce491a42254a1ae67e99c4488a3254488d0d1996c1c2ad524ac55f6a3))
(br 92
(br 81
(k 7 10 0x4b6967f12a9288cc956225a289fd4b1b14a888959494b9289c93b8fa9632eb25a24a972964e20e9520e44b34a58dc149784a9eceb8b84aaae362560e1d64bac499a364e53a66cd40d34d0cb3958a96321f4652541a55277a94cd8894314b2746e0afb)
(k 7 11 0x24f054795aaf1055789fa5caf88882a7e3622283a5c4ce221d49556abd26fb02c526ad13e2a55f117d866c44968f266c944795aaf85854a168ca4c25b11495294a919588832167b66a7e0eeb03ad2aaf8589395278a547fb3457c163615f3342c5495f1b1176687985baca19de3acaf859ee2212589bac445f689a5d5aab))
(br 88
(k 7 9 0x46c85a4c246998da6c26e362647da3e2222a8383bac8290b9288a9d71b47aac45d1f759118991546e0a28a96a328abac4684798d058cc6e0e48477c54296329d0718aa22ab15e4d5174784191f1577c6df6a3)
(k 7 10 0x14a8389293252c15571b0830fe77a254a0fe77d2d32414f955c4c1179b93a930a12562a2054a284f6ab7483ecdc4c5238da6c9289b25662ab4cc2c3bc9b8d89ca0c99854a0e36ab24d1e24e8c94d77a9440aad4641c8dc843e9364b52b1107f26d0b9693790c1532fb))))))
(br 130
(br 102
(br 121
(br 91
(k 6 9 0x47d031471b1728d851c6e3f4d23e28e4e8189f14645c7e36a50ab8fbe507136818fe14a4f9293fcac78c1c4fc7d1614b1f2525cc1d473f)
(k 7 11 0x13f1cc47d4a3ed2b0be38c7e7e8b1124ba7e23ef111f1b5291b47c44c4d070fe4d840c951ea55184bcac4b92746d4b2527f074f892c6c4dcfc49d1ea511f4fce29755ad41fcf911b33a95365587107155cfc16a7155c9d2e4b47c92d839214951b52d448da4a8fa6c8f8ab92a2620d4a28b137cc9d46b113e11b3f047e7e7155c9d2e46d3f13f4bc9d46b9))
(br 129
(k 7 9 0x45a6488847b1516a70b5478995f87b08da3d6aa592836ac4b5296229b11b0fe4dc954a5c892a36a5588935fa8c8d97e4993745848c545387b519373f296320e6bf1fe3fcf29fa4c538fe4797e295fe8b9584d8f14a5262d4f73f08f4fd3745a964ab7)
(br 125
(k 7 10 0x2428b050ce29fc8526af0b94b897a5c3165aa5126b7cfd1557c4507052a3cb12fd362655e27e8d16a8f0e69f94a9955c6c478f99b9194fd2727e4b9f27155884d6c484e28ccfd724860e05cc1e872d4bd370abada6e465733f88844cbc58a3c4893f225074687126d32bf132af11e57a9636a3)
(br 133
(k 5 7 0x2944c9571b10639848c548795ea5558af49add07)
(br 137
(k 7 11 0xafa191b62888a5e4e991228d8e657891294af45adc96a2a24a2e65a979ec5faac2ace24566e8bab8b720e1c64a7f24aafa583f95e6b12eab938b911abf25eb7050afe6a588915bc545b88d2dd7f0708957a9636a3)
(k 6 10 0x10624b6f4fe867b1071508b2bd06a50bf2bd2f11b3f8c8992b6b7448912242256f490b748963198a89f2bc8f13e57c64524ef1f528b11494796223f495fa345894b1928647e929fade0ea3))))))
(br 70
(br 129
(br 149
(k 7 13 0x19ec31a6a716a5fa6c5fa2c11ba4a32a561962525295a8a725d72f309b5a89b24c8b5fba44792e5893f2d4c55397211e30dff4d1fe9fa1e2d5173d52c444792e1fea549b0443d4e6187f398a529cf62d467216734d87fa945fa6c879fea7458c12fca6982ff0a6bfcb98e8b988cfd26b7)
(k 7 10 0xc146423e9a17f5b11ea50a347b053f9e846c8b2ea944594a51b06333728a8e833d471b0a360bec7885f8da6ee99e89724c67982a314a9b8cc9c3eccf8d8cf79851bec7da5e2216e5b56b3f748498e6a12d41c49fa6f095f99e1f73747a8d8329))
(br 141
(br 57
(k 6 8 0x3fc51afc4d8b7559471f16f7da560b955cae3e7b0b728e5227ca3a8c51ade5b071420a296bcc8fb4d3e41d174d4a2a84b751b044d95654c9ba7a811e2a4cd546cf)
(br 81
(k 7 12 0x27c7f23a83a3c23a8f6093c5a94a6784795d1d20d83271075aa1452869474a55abc43da0e11eb55282aab2834b51d13e47d2c2b8d69fc9d833b07b619272157e20c7b60a8433cbf304c22fd0a19eb578a2c5fa5e3048fc1d1620c55e926b4f8538e2575251941e7eb7)
(br 105
(k 6 10 0x3045bbc42956e53491558a5539742656e2e54e0b99eaaca73c9828911e2954b0da855388f05f3d8ee47d2d275588f52c9ea1536b516e5a85b20d829f)
(k 7 10 0x2e98242b0c419860f13193f79ad53625aa6bc433e4e33d4d78ad556670b7798b10772e89e47a945ca7e1ec851754a52cf144a9d867f13e5f9865b861a949f6084f9825b96af330e9620c4dad479adcbf30d0a2ac4fc9aa94cf79ad4899e6b70a567b0de28b))))
(br 105
(br 120
(k 5 7 0x95a0e41ce989a9483b1429cab8fa0eb90a506b79cfe3e20e7ca6496a9626b7)
(br 147
(k 6 10 0x44cf94ed46c12c4216736088f4d88f4ed46b525644d2ba2a52b711f1f3017986297e225356eab14d295564ed2eb9)
(k 7 13 0xc114e572168f112529f2ab2269da1642d1e4ad0b44c3d94b1f559073057242c85a3c74a22ab30d7485a262ac5cade3e42cabb79cc8fa262c489adce642d1e4ad1347d56305734b0b9838731e674aacb98f87323eab2e626970ab8b91108925d56e92dc51b063e172973e44a546c189c243a54e3a5562dc50d6b110ab5aba4264e953852ba55656c5b42d6e4fae8e629420d4ab7304479fe5ccf50b0f)))
(br 135
(k 5 8 0xe916e2ddd31308b4fd6e2953f8887fa94b96081e28b25e932b17278cee0ec3)
(br 147
(k 7 11 0x3ec2562949f9bb06167da4c588b752b0c2ac754ed8611eb12d4b90d64988e9c4998faade69716a5589b9732b5b819d095a972f34b858bcd9e1621dc9f4ad6ef37c827e56f313e2569ba7d270b1424fbed827312e529821515299ec326e4760247e76b5101157379fadc20c6b9db05e619e608a2b05f25b9ac8f97e67aae2625ca53e494917b09197993f13d57652f984b05f6a3)
(k 7 10 0x95bcd1f20e74983130b12d52d3a4c189c247d8ab1fcbf898fb0e68f99f13a58fb2524a57e3e65e183291d31f1d2cfa5c4e123cc3f88b5a96f1378a8c3c6562229728df61464b9944baac7dc2495916136b51355a9371c56e8b8fbc5e73f))))))
(br 90
(br 105
(br 82
(k 7 10 0xab089a227b55cb48d93d888e9a48852ae4a9b10a40836a2c8755a9c4389ea154e088cb49e8951ae446cda4b60e1736d0ba36cf656282a8c74a6a1485a1e939038d84d8d66124259a99b64a8f1fe23c26c8f1dc6ce9a492b23695cf51f11e4fd6cbe46cff8992d2437d4ed727d)
(k 7 10 0x7383abc1b48d9f62a9b28c2051e4491b0fa8151adc8fa167f839dbc42c7c3090b3f8d91111ee909dd263e5b4a49f51d95c6e2a4ac12b1b2e9033d4b4479031d60a7c4396e204950d21ccf34d3d84f6226d2232d44847c6c4ad1e44adc95c442eba62aab))
(br 81
(br 129
(k 5 8 0x27692c6c8b3fa949391b49e4acf0f62051252840c967e2257eb7)
(br 141
(k 7 13 0x13512aab0711fd2a9f24a5c91ea510ab71564f962214895b83ba24855281ed154f8556794b3519e52c9c1553f29d024294ab72ecf4296865b852d0cb7a588912a5d2dce6224cf2964e4d4a58acb4528a52776f14af1a18a533cf193839a2b492da1ce93075b9f413f433896e8982e9e456e7e812964b1d)
(k 7 10 0x4b4969e27f14b96cd4788f14483e957153c516b70b1294b7359572722616f0719f13a589ac7d079f8ab1024f9569711d9fa94204d6c11131e32535b3e4ef309bcd62a14a7d908a1c447d2865d27647936a5968c11219da964efb)))
(br 85
(k 6 10 0x4acb7216e923674d4c878af7d83da5439a2444840bc5276794a8f8dd0c22497748895bc4c12a4799e363c41c5e33f4588fcfc8e9c52ef3)
(k 7 11 0x3c4fe9f08f3f8409f4e2970e68989f8d807d62bc53e2956f3f19e2956e26ec133c9e8fa850cf2e8faf14fc6de6314041429033d2e83fcfb2b4dc4dd1f2552ade068b16e4a5d2454a58d93f0733d96252c6df625c8d8ff46cdae923646c46cda8f9292b2372574a949f85fc54e61b4a54583eca438cadd2116a592ade0624e81a248187f2dc9f8d9e33f25c22e0647d1d78892c9c47c0ca6a3af18da95e69b))))
(br 98
(br 82
(br 96
(k 5 7 0x11b236831170324e818969169f8dbcc7fa4c8d88f3fd2e3fc41c6d3ed3)
(br 87
(k 5 7 0x24a8f3ec8994b2a72746d1e20c44917135baac495e28d91b10b92a0f534ad1ed3)
(k 7 13 0x23d871b08f92c0c23e4a3c65ad31a640d1b798ff09b8da64f31a68d9128f6182e912c35b9fc6988f1e61e66169895a26f3a5aae5a0c269a168f085a3e4a8896eab878c3053dbde60bb6f619863610769a3cb722647c7f2dc8f61c6e2a13b47c949ea7f1b11129d1e1756f378190346c9da7f0718689a06b709fa9a6d9291f46e5af378a2c78869bfe2240cd3478ff0ea32aad3297)))
(br 85
(k 6 9 0x971a68da3c4b4f94fd16f305d8d93f7991b226b757a8411357adcda113b6ab28b08ac467a5669aaf2e8af11b44d5eb73ce3a891f20bb4b1cd161a689c752e99)
(k 7 11 0x12740c1328b61c6c0db0349b0446c8d9270334d1e3e5e625a7312240b4c6988f0da8ebfe06936088d9cc2367360b4c3067a1fe7f3063b031a6974ca9c106c17d9a612d2465222aa5c2d1e78c1c96a2a4964e12a73205f6c149abc4548a9cc1832757a4e16244a10f9939168da65860a1264fe13e7360c9c47c45cfd1213e8b60c6de612548a6c53442d293fd26c1368932ea8422df223a8b60a6606b7)))
(br 82
(br 91
(br 129
(k 6 9 0x1fe911fe22e6e8d8a322cfa28c8b8ea2416cfe4952b2373d3d9061ec8ca4a9ea0c5053d2da3da62367f518f1256ff0ff22a8f9ecdd165d)
(br 105
(k 7 12 0xd67d2142374d97a421ed1396a2452d3b42c96a4285a365d479214b5136710a3d8fe4ec3c64b1b4187b5352144cfc0b6a78d9725581b6b2969ac42d5eab0b92e96d1f2b10742c3ec3d1e29c85a1e8f5594b44dfe41d1f44de28b2927f9e20b71b42d1e46d4e0ba92c6d0b418ff14641c6cfa9f)
(k 7 12 0x1070b083578af43d17130448834899e3627f3b0db2b04f1dcba44c6cfe3fc7f9e30f27e4d9063e847eb67723c832e9153c49ba7a5d44c6d16c31061fe362ac4b51d8fbc4a485d1f48fa7f3d42892a936f2933f3091f29de31b45bcc8f890cfd1f13e1fec72779835cbc0f71fa59567708a9f66e8b8985d12129a2ed24ef1f4bc3e912af23a4851f3e9121944296cbb3f10623e5b3b8812427d35a7e36a3)))
(br 96
(k 7 10 0xaf30c20e3aa32066191d51845cac93bec3ccc34588351c6c8f191e649d86518c31f645636a3238fb11d8dbcd3e3cc9b9fe49e36c33688b3fc49d867dae47988b61927455471b2e9fc45883579270b172236a30858da9c8e29c36a3a8f3fc1a65a28c40a5e3ab9a78418fea73fc4ad2621d46b92e81fc8141c6cff23d3ed3)
(br 97
(br 105
(k 7 12 0x830974187f4a9ec3e9069912f1fcfaa312213d2b3f897bc516471fe4ad5b3e9065c9073fc254ff2e4f71f4b83eba4de539074952b5352147d3c7f9565c8a322e5a28c2fa268b3ea245c9fe46d4e1ac95a374d4792d14e47d35222568f3f87f23d46484ab20eff20e23e4a89bc5165d)
(k 7 11 0x3ba8c458519173d2e8a322c8f1907f91f110ce81ba52e43cff06744c6c879128f458cf19ef11f693a0644a3d469b21e1f6a393878a64e93cc8ba6e93a8c254f63c5321167d51c6c124f1798f146dd23c5321948d9f54631bd81331b96a547fa363a5e23ea2d122076321e28c7da3e4f2d1e228d733f1fe479e28b08fa2c4194f4d0b941cf66a10a48d36321e33547c1b69a20e7a85a1c6cba7f))
(k 7 13 0xfb26c26de681a36a3081a4cfe4b841cb47d93b3ee4e8189f8dc649392596a067d88fa7ebb96fa1cee367f5182230f46e7a85107445253d8b3a7f07a7a5c47e9a8e91f9689089fa2f4b96c1c97c4c4a9024492dada971fbe91b44c9f8ff1f9d84a9fd1d11e242953f94d4290e5d92a8da6b9))))
(br 96
(k 7 11 0x57c2c579472734c50cd35394657c6cff049bed5e47d1b49d4669ae449cd38d84ed3793a8cd34090f15f1b21e187438d9fc4f95e4dca14ed472723646d4e5cb4cbb3d103498d35389910985a4d5e6d1866994657827e36d324e69a1248a8c518fb42d26af041e1693578c3519a6b92e90b1472734d332d)
(br 92
(k 6 9 0x2bc448ab2bd9f1b1266184b54d3d975467f02e9033b5189698d2e30cab3cd9f2719e4f95657c2c24b3f51896a9aa3448f34952e093958b1909f42bd2658cb60ed3)
(br 95
(k 7 10 0x588e72708b1cd5622c7f61c6c8d842b3c8d9b563031f221693838934cabc8fa0e454968ff5711267c9e2621424df32707b9fc45077d8cf8195b103155341c5564f9332d2864d8fe7b0ff0704d9f5021c5271e3352eb3e36a3)
(k 7 13 0x26cab10f40ea23fe7e135a5976120f647a5c7986589a8e5a1fe991463f87fa1976361e67321e95a3c368ba4cc6da6236732367fb4c678cf3e8f346cda7f21269a5a975890f25aa325c8d844a2a46d9e5d4592e175473512e9b09933d464bc9c5266a7f86d2eb4d56c3)))))))))
(br 102
(br 124
(br 91
(k 6 10 0x2be22d1d515324548a996521224c9cc5fa8caf22d57131293d888bfd3f95946475115344557e87cad36257111331d05195c55170308b99a4e296a32668b8391f49e268491120e95c7606f3)
(br 87
(k 6 8 0x8a9154d6824d4a2788389333912a9398b1155c4c9aa2e294ad8a855cd51726b1397a0e1d44b5334aaac4c8ab4aa6c55b1622fb)
(br 95
(k 5 8 0x26622eb09ca228da29139aa2a22a2ae6b1348d071d63dc452aa3)
(k 7 12 0x8793781a6c446062654375a9c8ba1e898878938abac49a731356889a2e2223e89a2c47e26eb79aac7d835c9de644425a8f88a9dd61d681ab423e0623dd71125a8492b81bcd362261313ca3dd7111134b8751e5d6ad2260cb4588bcd564dd133bd5729c88a9422f3752cb420e653be2e26e65888329fc32bbe27450fb888a789cd444d1f388fb77c5546b1))))
(br 136
(br 121
(br 91
(k 6 9 0x1469b46c46d3240d3f499565f10346e6220c9326c7f22e7e6d14611f334fd170711626c8b4088b4788b558919acb513747cb636a5)
(br 85
(k 7 9 0x9389ac7c4a98a9f8dcc451847a36c545a940e35f47e664ac9f47e4e9716a13e47cbec5458a55185ca345caa4515358f8b5929c52f3f09f3a87523685a35720f32713f0b92a261164d88d2052ab50754a93d46ae63eeb)
(k 7 10 0xa2a9236a511b8f8eb4794ab528a1fc8f5a88f5289740d3f92ac44952e11347ccb4575847a341fe5a65529270974694b1f12e3d94a7f24e839d652a3d6a2c572a323607975a374524f255880f71b348a31ed029514b371274789540c956a25c8da8c234b58d8a99f9253cbad729f)))
(br 129
(k 7 12 0x1727b75d0c58c64234a545b141328b54afc918bf8587f9e433cfe5629a8d11ead098a5610e6e758aaa483a16990af9966e4792b7f96aa545adc9b90227f2987899294b12d4fe2d48aadd7e1452d54a0f2938acdc5894b2547a6c468a524aeb938b18c87b5b88b4245887b14572294a19ed6b3f3f85aa951e21493065a2a349927e4cbad7ea3)
(br 125
(br 87
(k 6 8 0x3aa3c9b28c23c95518511d506a515a5c847ccc5ccfcea2e62e930a5a18368e2a99994618a4dad4a53daac2163793695968710eaa926e8a99)
(k 7 12 0x5abac378732d51f1b0eb5a845a6552bf226418bf3985711914b3547ccc49cfd1618a930713155a2545a9c4b947ccd2e13327cfc21d5a5c945226ada673538cbca19265be3624e2e26a8b99a3c5491a4a932bf75aac46c979a89fcdd1b529171fc55cfe2a4dc4cd310e2eb5584ce6aa1aae7e4f12a9ba3c9b9fd6a51499a7e10ab124c8da05d60e33f1fcf7355c8b91524aaac1ed2a8d090a5471a2a657ea3))
(k 6 9 0x2570f013d6ea545c4c95a7e22d4a8ac6d56ff1061cd6a2160ff2da19ed7227e6545447cb45492da1ad496962b95185368aa316a548a19eca35ca7c51a657eeb))))
(br 132
(br 88
(k 6 9 0x16e29ab7859f6930ad7d88dc5494a472581a6c56aac8a8818d907253158192325e8dcd5f6a3040a5d6a12eb59685a89b3cd35650975593c36a0e4bdb48d93f559964af3)
(k 7 12 0xaf2dc79946b917ea11463ed25558971567b79ad42adf617e9b0f65fa8c3daae36534ab5b8a32fcb72add20e944a8c9b25c4baac91adc558e64bae5e68d16a24cab5684596aad5b8a1146b5083a862a5d17e5c96e2165596ef35ac950228d0716af313744ca75aadd1b290b716a8d2ae3624c3a93655adc57956e985851ae4b52b4568a326d6ab78183a89746ae44d96e41c5c9ed3e55ad5e71d))
(br 120
(br 129
(k 7 10 0x5064a29a8b083a2c47c6e9b255ba646296e8c84dad44c8a222cd2b7051136995bd064aa5074a6ca35a84da657e2b44da0446e9a8d24a995bca40f34954a9b28d6a0a392a657e136b5126ad2621b64a9911613331495362632579a956f1d)
(k 7 10 0x46c7446cd6624d51d5282dd4a94c945b94b1d89aac4c95a15aa52654e14b25264ad55bac948a58e82366b192873f10644e3aa58dbfc535298d845b14a301a64b4d4a516495294b546b77982356b29295d707))
(br 116
(k 6 10 0x14aaf23b1b21e4ba36ff094c555e2530f46d3623aa555c2c49d6e23ab783bcc49515236a32369b52828e4a995f892a6440890a2a8ca2d1e465fea522a22a8b56885c95325aca56f03)
(br 131
(k 5 9 0x13b3aaa65252adc58bec2c5294fbac4a4815894a47448ca56ea3)
(br 125
(k 6 9 0x2bcb10af5282bce2ab123195df3758a8ca084d3167226a8b95aaf0a6bbd5ea35287788357a8c4d8630a5a6a6b17518a355a3d631b)
(k 7 10 0x94abd1b26c8d857a4e52b716e11622d6f130910719aa2e271b55bfc28d4a26c294819fa8d6215a9b1dea313b47891bbd46b18d9410a326d03290755284c536754ee3a29c42ceaa90bf3bcea9b28e531b094a2c4991ead2529b3a84788977c6cff52877a4c8f58d356f03))))))))
(br 98
(br 124
(br 142
(br 60
(k 6 11 0x15aeb34c83b0cf3206758f313d81a6440de68d5395e22693a06995bd14619e62bda61e6a72bcad75cdc2de0669bfc24c69bfd325696e1a639c04a5bac408ef4989d80c9de6ab)
(k 7 12 0x22279d54339162ada6608f34ea34126af758ab2bc41d1a9d11657975a72f0ab619117986093aa71e6ab698ad1824ea9c4cc93569e6ab75a1c34c4dd4a538a5265562ad3756a2c4c95a9d328f3132d316e55abcc115a60a75421163cd3aa7116b710f21d164eaad1b1315e30e4e26c0c139a75264d916a18189911350b05d6bf))
(br 138
(k 6 10 0x5797461a06698da43a945793d5289529557110fa174d34f8d352b0444c7f22d8657d291434d81956b720621c479e2937588b1e55614a8b252932ae26ad)
(br 158
(k 7 11 0x6195e1e6ab69939272a709d79aadd60fe3ca9e071717e40d4e55875afc75a9caf60857a4c9caad5a1263d917032ad6e156eb79c4c55850e069b13989aad5a34d8240cc32ad6f0f079a351629caf69827a34af4e444d1a36a5d5629c53b4cab8792b1445b88b53a360711)
(k 7 11 0x4ebcc3ee5e93c44a584eb4cab97c3c2ade65b9823cd3a3ac4e93945aad5b1316e578445569511741e9aa10ab89a94da13345bcc3c52655bac5bc0c15e937888b55c4d5a3ac15649c9da61574b49dd7171a70717f031864cc40c9d560f6f152c4d3b25))))
(br 136
(br 129
(k 7 11 0xad2d424cd24088dc654a4c887b4c79a2d1aa714e2656e3bc95bfc8f1954a5ac84262ff117458e87fa5c8d8f645a9c60916b79ec4c11af3459361333d54845a354e5aa544591522d36112b75a845a6552bf)
(br 121
(k 7 11 0x26e9fb4c55855cfd1f25a9f45ccc93a3614a7f1cc54a2e5a952562ac6b69808d60a7ce64793f55a2e6623c458e69f1073f16e2148d1154e55bbc5596715652a2ede958dcf44f45b96f539fc22d4e2ae8b55bbe3713)
(br 125
(k 6 10 0xff2ac22aab49a2c5589f156bf45ccc0677f8a53fa54bf4d88322c609cd3e2a4730be4f85744dde10d7e8b55c6c4f5024f4953988d902835293d12a5fa7b154b497a26ad4982253d89a9556af)
(k 7 10 0x116ab1154ac6c90a2622a52c851355abc22c4aabe1625c296668b6191369852c2cd325b1355c04156c399814f3d95b0e1e2541fc735394a26552c322a254e647420e3a8f54aae3625c4dad497a26ad09b43aa4398812262a25e9ea428f549214baada6ff))))
(br 128
(br 142
(k 7 11 0x13aeb2945494a3ad034e9ff0718644d5629606b714e3ac9f26d6a29681a2d4a2955229c8d0baa54e8a513f43a262049faa43ba748b97bad56f312e69839aadd629c2dcf3458183ae5ea92dc4b9a647d2f75aacee3acab2dd1a294ab12f55bae4e990d33ad1a234999b8eb40cd3479fe13e5fa353ac1)
(k 7 11 0x1561eca0bac175d6a6aad3a41c75a9cb71d6ab0b78fa474d96a6424e81944619d74192875a168f156b729648e5e89a665a206559e26d1e2176069d1231571fa5891a5caf156eb9787d1b6432d1034796e60c569aa50a72bc91918aca8aab758f108b52d13799832d0eb79a754a1a67b045c4d4e44d56eb11f44d16a508b89adc5bb051b35))
(br 120
(k 7 10 0x49481a0f4d10e89ab483853a4440de69d928f30dab79e91b16f0f9aa048996e3cc3f916b70b2ad9e855c6d0f9aa34a6892bac92b0e1e8191340d6e43d0344d5a22649bac0f649c5c1764b4d57b4c6994d8a94d2764a9086f89b0e0e10e4aa4b0744de6a5)
(k 6 9 0x103093126d35689360bfc49c1c2dcfa9a8ff40c46dfe4e606b73049cc1e3a810d38388bc6c4a8954851f4d81889ab48da9ac17d8ab2334d18669c1c3fadc21d2e69ab469b05fea5)))))
(br 90
(br 142
(br 81
(br 128
(k 7 11 0x2ac4edd63bcd323c7124e6b7989ba4b3b3cd6e2dc5bbccd34fd1509d22aa590ce2eb55a04889123ccc13e832c953a3bc5c9e23cd1e7d2ea943ae5e83822d6775cbd070baf33893727440e768f60838a6ef32ae228d)
(k 7 11 0x13349c5ccfc9387f33c224c239cf636ef2ae3be7b130d399a4f250d3445d70705596e2b73d5255540c563612341d0325107a59cc2adde9719e92c9de62345d205110e307081a592f2575c243894e2fe2624a8f136799fd4a0b279a127f11344afd6e1e269113548fea52359e2944e9e28b1234689d52a6c2251a1acf3528a567c6ddf03))
(br 121
(br 128
(k 6 9 0x1e2a511e22de25ca5c4583d9168d75a9c4fd162049d24e8f0e22ebc5d62748f69a7c4691152a6c34eb61ec889c48b34e7e49493a7f11102710524e254cbd2747975d6ab)
(k 7 10 0x19f2121d2509ab3d0e9789f25c9b3483d92e75a7c9faad021d69f2de0e26c55a244d956972364ba06cf77c244fdde21669cce4a4fc55d0c3ecdc95a0e2ae6f55908eb46c8d9d6730d377ce41168d998ab9fa5c3bd4e46d37039e88b14e55bae2711))
(br 105
(k 7 10 0x11e23d6f0311b4f9564f5135bbfc25ea5a3d6f07089a2c4693147aac21cab9ea7c98a8643a6dfe23c4690ea726e071120e458eb558eb3bd3e41d1b0909faac75a3e228384e885a3d1a9f6083aa2c3aa3c8d2ad6f01)
(br 85
(k 6 8 0x10f039bfcf31b15a12ead8491180bac789fe3ae023c44592eff56829d16ff4056f331d62244054e3fcf1405128b5b88d08d78a2c22c9d7fa5d5b13)
(k 7 12 0xbf0f642d822951ecf089548692354e44d4ab711b9181e51f1110ead1254048747a943be361d51e4f5fe1d4890ea435fade069b14e17e8d478889010eb11a1a3c0e253d0e121d48d80b053e42c46a170344d1650c9f101a1891a3e83a03434f9c417f434fc2c40d1353a34f62948dc443c55b2311e56c0d36eb)))))
(br 138
(br 82
(k 7 12 0xef7da168988da22a6bbd0b0fa5067a3fce9a6ade068b0b13a6363fc74c6e069b1527496e14e3ba2ce989aac0851de898d8bafb0ef8dc0e7a41c222ef44bee5a2765bc6c8da6f03222fb44d0120608b9bc45f61f74d8dbbcfaa3051c6c51a3e0e22c8da9c74a6c8894d4ee7a8f818a09f54d1dea6c444d9560daab888ab5bcf5fed3)
(br 88
(k 7 10 0x99a3c3ed0b4f91f1b41c9183ec6c1d53b8da3c4dcef26e733eade069b10947aac46d3e83873236a727cab26dd229a7327d6ed3029c7724b4d8da1449ca6bbe128f2e88d9d7070cf8dc0c48e6e949275363688bec819117d94d8dbbcfaa3)
(br 136
(k 7 11 0x1332164f5530314e4b90b2a51eeb0ef8d90175a8c2bd2326a85ccdf626d0b031a3e66bf1533d759271339a9defb0951f5df1b51874a7b09099cf4fb013fda69f14e5692307d7497f034d87d1df1b519214f42b51ee928da6b71f63a6364c47d9a49ec26660e2548af46ddefb5189ebfc7488f1de819ec25a6ab)
(k 6 9 0x690eb978b70ef51b3c47aae370911b41df641dd66987fa2669ab5562068b0e981a6d6e2165b9f50329))))
(br 146
(br 136
(br 86
(k 5 6 0x16e650f23aa3c79a06146eb4fae43a897779270c293bac3aa5de6ab)
(k 7 11 0x116f33ac2951ed326c6988f859271a7334fde6ab13349de610b3313e42c2527699352670b146d349dd629c52a8c52a3e06116f33acd326c8593312f3f49de6ab36d344249b14ad3758eb12a1e5373f16e215a733798b10ef4b88b5b9366d0d3539465d16e23da64da96073d0989d6ab30885974e623e4e127759e61d693bcd565d1e6b14a94b2d))
(br 82
(k 6 11 0x2d2d347ccd1b49de70b08b28c9b8d88b29ad31166988b26c85b4eb26d478a30b29b4ec0c4e85b93703a6bc48589b7585ba168b26e061363d9029d565e60fe40a754701)
(k 7 11 0x8f75d2c9740c5bbc4e9202226cf07b29d9ef33ac75a07298490936885a0709053bce021233ae9693a8c4b8f633ceb25d4ef384cd53a8104ea6c53936d38190352c41c40d1ecf4ec6c518b728c9f4286d41d2ad30f34b84fcfef336a6c4b8939de9779aae12b1)))
(br 136
(br 121
(k 7 11 0x11e9f2aca99074fa7eb11461741ccba7d4f85d5584b99e36a1c8f5888744d4a4903e91a734f92e2be8d34c6992eef49d565f14e1e47d4f871558cf548268fa9f1a65489777aacd213e7314eab46877a264f25c4dd469087d89aa54a8b039a6cab4491658893ba51346877c6cab24258a3d4ab7)
(k 7 11 0x93aae2646c73121a1a26ab85bbc23da644d4342c51b4dd70721624e8f14a46ae5d614689a3446a1da61d61ed1ab92161ee26a555c042267b9a88f1cd362862a6668f0759b4afa19ed5645c99a1c99aac58854cfc9221c632ac579eecf43055cceae50d133dcd45289755bbd46294872accf2a699a273514689bbc8984f9cca999c2d16fb))
(k 7 11 0x69a462ae2630491ba4e61e674c4d2e2de4e16ef30e64ba4efb12f079492725c519a7072dc1752339a4e1c52e5bbcc49c9726de655ba563092720a3092e58213989a8c2ebcc7991351b042765599f1351d054b01)))))
(br 86
(br 138
(br 91
(k 7 11 0x46caf0753fc3a51657ca616931fe949d21fd623a4794d8f907fbe4e29bc4c0cb3788a52e945c0c0f274ccc52c4d16ab040dd28f24cd208f24c8b7fcbc45c4c8e8fe4a516253494dd1ee93a87f21444dfe78a2d4a2527fa4d62d3)
(k 6 9 0x38a26ab2362334d4d5d68393744df22468723d1b81a8c137a0c4d4a818fb2068f3fd264443ee523ee6ef91f61defb4787f19ea6bbe36a551881a3cff1fe9f2067fa95a6c1))
(br 142
(br 91
(k 6 10 0x7f136af052c2e6614a7caae263c5071e2f9236898c278a95e649492cf51381a2c40de20f23da34992967a23ca92968b116f19788d22d03206f1898ab42d09253073c5d2d3)
(k 7 11 0x3cc3ad0343a8c798f9519a69f24a930a8bcc8f3fe6a8d1e645874a7da640c93a069d3fd2675103478d37fa944252e4250b10e89c0d263cd560d6970f21fe819e66b4ba343fd094baac788ff14b3d35a4da625a6920e81a9546b9))
(k 7 12 0x93206b9206b70a36781fc8567a8cd309b34e46977992981ac48590709f24e0eb9758a311610ab169adc49d464253f4b829546850a3529629769ae5e62c445adc28d8258a3c6984799e8525c9f9fd2623c7f51ae60711089c0d074c8759fc3fa8cd31a689add4af115610e71215468190314644e6a24e4eeb6084cc83d2d16f344c3d93645c0d6ef9)))
(br 82
(br 138
(br 96
(k 7 12 0x3bcfafb1068e8d328c28dde5b9a68ca2cfa1f67cada8b1a63ed472d32cdc7d986519a68e90314628ddefb1270b1f277b4cfa8f20e34c5b9de8b1dea3818c32bca329b1901acfa34d3546ef7dc6c226b78190b498a6c64a692144d16b76191d137889f5a6ff)
(br 91
(k 7 11 0x13729653676ff0a313051a6ba481a6c95a3613647a14918193b4ad1b27e8dc0cfe0fa174e98e9213a69a750ff9ea220e947c0ca59039ebfe9a5145b0c40e7640e6e44de20fa448fe77c0e36a3206789fe0e947c0c51bc4888289746b9ebfe9a07d3f9163a51f0329a5367aff9d84191647c0cf10fa8ea9a88bfcead308b99841abc8e90b96a7a8b899132a48f1d24b6263a51e53a2da63e546ab)
(k 7 12 0x26c0fb1b81a8c4593645cfe3fc25e89a2d53071523f9371b4288b1169b20640e222067fac6367f478a913654c0dd227e5145ccf0653fcdc26e064b5f68f04dc965a44d16f11527c9f6ab1f622e8ea9a7f33e071b5180ff377483a5367f8d91b3a51147c0c23e4af93fc42878cad2e3a48e9d54d4591e23d1b51c1da6c3)))
(br 96
(k 7 14 0x28a42cd38dba41fd7285847889a2e7f5cd2c4bccd276188585bc9f9da8e4e8f75c0443828e0e46b4d3a22e89b4c8988351bae6ef9074a271914689a345190b4194f3722685c6d0213f0b11af90fe4692e27ca393c053a25ca327ed35cbcc8ca166991a08779a34d35ca370312643d1b4843a933131164bba5860d645cbd2106b4b8a145c4da6ff)
(br 91
(k 7 12 0x46cc30e947906d310669aac8d90f40c799e31b618f31e3210f14cc4c42de678ba5a67f1e244c69a3c89a0d56af030bfd01619a681899bfd0f34d1340de230cd340c698eef14c874cccd31f23c642296ff85c4d5646c32c8513266e920689bc5e68b09b8191b20281bc53220c7f08a47cb63e5139ba0477c6c44906b90ba405133f8d38fbc5e6226f913f79c0556a3)
(br 97
(k 7 12 0x25d571114d2760621ef14065e34d0720f1190a3c46e4234c3bc4cf90fe45c069622cd38f90320678a2d36991160ba9f9f3034ea5e20e9bc4433d321fc8b2ec064246e26f31362365c915e64c513495e20cb2544df24cc928654cd442ce5c91e7d278ab3bcb4a5a6644de281a2c478fe9d80a8c99a4e113558d854c6e0e1339fa5c3fc6c236668da2dfee9)
(k 6 8 0x5952d1f0312eab081c452e40cf147b4c19ca78182e94f034e833a7eab1ed2e12188a5da6f31523f8ab46dde3bd2569a0e11b4fde6ef81903151548ab77bce02a3)))))
(k 0 0 0x0))))))))
(br 124
(br 98
(br 85
(br 121
(br 87
(k 6 9 0x92c5419a449c5f7271250e2fb8a87d9169588cac49df624d1713222ad84788d389127929e44a54479314ace2cd49c5c8e8898a84acce38c549ec452a1114a95538cad9b33)
(br 105
(k 6 9 0x80c149281e54b2597822d1b6113e9f8a797bc6571510f110ef49498a4b594391524afd4a822a1c99a2c810d653a94939789529c5f27c3da96b789d93bbe7b17)
(br 117
(k 6 9 0x40497c544f42fb352613c8b1e49d92c5c4495a1e46714e8b47c4c4ce5e9299a9e8a6a549ccbe0222e2619c9ea9aa09e46692a4cd4f27a2e2b1f)
(k 7 12 0x25489a0b5109e779e447e0a266269d04a99b112b8f14548abbd261e22b252a54878acf42c281404718a8672575978c1482a228a8951c656cd8f8a7c749ec5c5291e2fc545694f26a2b6b28894b1f299157da1c8b94f2262a1e33d88a5498a5608db09c62a27b1f53c95a545691a15a5f23ccb3788b36668b))))
(br 126
(k 7 10 0x45c3d2510e254ce09ecd21d171f06729453c468625445b36662bc672dc4c94e4ac44ff39838b34578ce952fd272b21e9285fce4738f91f43c87a945fc448889587bfe56c325e888a5a671d7f8a1cc429e5e2252a067a0a060b2b87937253434f450829ceec3250a62165e4bc9533cae2ed3)
(br 136
(k 7 12 0x8529a8ec052512a0e69922d9b1f10f3fc9923e7ac313335846cf52a2657e08b46932711164ca5445a9d9a4f51d61cac336564f44589ea157657b364208742a344952e45ab42a92e17d2f4595ecd99bec4ad2e2b53d11256a7b1f23d164753d2673557c4c44887469210ef334ae3a2648507b529b48ba6610b1743a367a2571d1333c4da46844ccd3942cf626d3)
(br 91
(k 7 10 0x49c540f273a19270f19a8093f4adfe5352f14f3d132cd87ccc4752582a2a50c82c061eeb04cb349d3983ca149d7582867a4ec955e1130f12b23a569061e114714ddd73949487a3e9293d2b4309e28997ccd1713)
(br 86
(k 6 9 0x50c3897e93131879fe50d2f8fa4b3324a19c8b19b338abec19a9398849c75258b87914a8b24e2aeb09c99c79275d64d4890e3394b9154947890f0db335088ea4d3538ce51713)
(k 7 11 0x13d22647d1382b34759a6898734cd130e24ea6ed3b5c7482838bed1743d13668d344c899d64e9a76b8ea4c3b91327290c159a44e7a44ca5936d38ea94879131ded38ebfc27b17759a62733d89889a024994b1d10544ceb40a753325))))))
(br 93
(br 127
(k 7 11 0x48ca73ed33091cc61e48d3334e3a9911d4c8368453ca845090346a9c8183ccf66699a6adc8f88d266fb8aa3ac114d1131d334ad1062652a2354f3d9989fa671d12a53cf6571112b27b2330c2567afb90821d2b3d99c1c81a7621d0715318d0f1f23aef9990f1831d09929ea299c4656fd)
(br 120
(k 7 10 0xcd46a9ca50989872550925528e3071163bd0f99883a0aa192819caaa1256a98b9864ac95c5d1f24a4cc4acad258ba3e6752bf445525529332568b115389df1717e22f3138c9526ad0a107946a9c9322e6611b2991923335212432581a0ab7)
(br 148
(k 7 12 0x469c4204715486712a5f9c4c350bf42fc832551a5387d8fb41ce69350b044ccc6818a74c6462848d1f6711de21c3ed16bf3899526ad12f4ccc648437c0c2fc5f15d163fc1e8e4f4155164abf49e899a565d45c748e9faa91522847145ab5260a590790a84bb1d20a58d42fd335020d358e0f3d3364699081a668b102a746881266929bca730d4220c7f1fa8e88366a0487a4238a661c52181a2d32b7)
(k 7 11 0x1820c6a15b87db051b1512591899235f7110a68eaa124699a664b07057e42b73f6064acfb2dcfd8a87d9448d889011432511b110a546b04a0942fd8b89cc5d2309938a031d143252be91a3a66c860e49443d8229cfb2fe2282a344693229ca5609032430f5bcf4266222656ecd1394f62e20b17446568f850c5d0592bf6a681))))
(br 105
(br 83
(br 121
(k 6 9 0xef45c4ae8a26cb491b2b8aa549589b11b2b8acbc48d2b88877ccd034aca28819cbae2e4bc3ccac4092b60d1423656f18acf42c278c565705)
(br 96
(k 6 9 0x27687a3c3f6c25309ac4d4a6508220a8ba951606514d1623cb6a59d89cc4dd73d11e22e9513b054f83e98c3e9ac829fa40e3a734c882a0482a7482a3d4b2b)
(k 7 10 0x11b2f44c8708b6494a26f3d05296e774f818a52430344c9ca43059588b11d4f431c56bea6cae228f2268792581887cbd0525e889ae561cdd64450343d36992621029bcee2e105a7a7a4dc960645c88a1e2162f3d12688a1e24c8b2162f2f04f92671206c2204a578c1656fd)))
(br 87
(k 7 11 0x89a0aa512b4cd1f1113346892cac928f18bd2d2608d3198418c93959367d4794b22e31bc4f70704a9bc204f197a0a2048abc67a889f6564ec4e4f149cae2efd0938ba0e24b071de204f195c543c5264f53b173c92513d26e4a284810a592bc657150f13f895bc527174a9072832b4960af3)
(k 7 10 0x82c1c45e7a4a8f182bf44090f45a641bd164951712b2b3fbcc44d21414da0c33d3f52a26f0344c90c1c90c3d168f22644c6ba589ec4e769584ec4c20a6b4e91f074591545c4ec9447cad3ec113644c4b93e1751f2b26e222669724c5b12a898c30be938ea2c4aa6e0e23a8aa1c8aa55e6a9)))
(br 117
(br 91
(k 7 10 0x12f2fc9989d9299a22d7e4cca7496430309d93a5626c933cc609374fd165bd3f2fd3b0392c1426cce5053329d253c9234ad5e4dc58656f345c541c4e641526a0894cf5053354e26445a9e6213b0580c3c17f254e892c15293d84ad3a56c94a7498a7125828a7949ec829e64ad3293408ad08f92a843f90a15f95c74cd39a64c60c12fd3b2914e5293b051459788d9c84eafe4a9908a9febe1e34757bcd1713)
(br 86
(k 6 8 0xbf24c8aa6c4c61e4962e116a18a9371928b89a3c24e3a17f0392a745387d2268b14e0e23ccad5ef38a89b20689a2c2ea2e2be269308b3ca964af1)
(br 96
(k 6 11 0x1cc89a068b09d528266062562f4f2272b9289ba56529b49d8290540e3a20443d1736a3c899e64144389f17ae88122e8f9c847cdc9d81a967aa700db3989a949ca4d1e23502af)
(k 7 12 0x415174593aa709cd4d26284c924cbf14a64cf626af08b23aa95f89d53a648a8992a48e88d2967a790f123d4a1fd1f46a2c45cb7c4e8a4f6069d5380a5459264dcbe4a08db0a3c1f48db0a041c54e92bc6571511a8ea621e4959284994a64a3c9d0ba819ec5c4693a4488145440ce49288d11a6497516f19ec4d5ef3))))
(br 97
(br 91
(k 7 11 0x879131e606a10d64da64113055294b4c9fc44e4e10590cae1e20b2b44c78c944f657218193d2072506b2fe964d90395ca443cd699226f340a74818f34153a26e789e51326e78c154a20e81a1f3d0f3210658ea7b1321e486070513f4dc4ecac6581afd328b)
(br 84
(k 6 9 0x254870878e8f19ea2c4d9f64589b0ca8b8ea644b9f64d91612a43e268b4290326c2fe0643e268b8ec1c4593a43a26f308b8f9292752a22c3f92b45c0d7efd)
(k 7 10 0x12647c0c838fd09949c1e068b12e0814c9fc3fd054ca5e7e4fd0313d81bcc878f126d31818229933d95bf4f211f0310595bf481bcd3aa71fa23c3ca060608f9e9331120629c9595bf43c60a4790513a1e5033d81bccfe4444ea3c9d895bc60afd1217f8899ecfb40a652e44478881414cefd1fa1953a99090c1e660a192d7606404c94861e8f2061e5134093a4dc4accd1e4151378bcd16a5)))
(br 121
(br 87
(br 120
(k 7 10 0x4ed4b938939788b0f224d2b2529e57150fd4f4cd95c4452c52d16ad9282562a1ec9392d2e57172228b87b27a8b09d4087d4584acf5274b92c1c3984952795a4cb60fa2764a53cad1718cf620a8aa7a1f43e926ad92d2d1713)
(br 78
(k 5 7 0x4ad071024ace241879334f7172562867a92c4d01)
(k 7 13 0x24cc905d49a5445895c55f633483a56668d19a234959e8a0961469927d19a3351a7125656838cd4d8446668b26ea68125e586561027b8b8a5325161366112b2d936204f67d9385b12a1e6c32b1928b99a3c175278999a44c98a26cd54866a04839c4959157db052a33493903054f89b22ca15b917226fb4cc89871284b693339b0656284389cc817dc551b29)))
(br 129
(k 6 8 0x49932cd1253c89966ab44153a1e29d1e2cd56888cdc8354a7c24b3f958cd4d8a5a5725256cd41516b7045d3e564d8793048ea74a7a6e8ba2e7a14f45983154960aa7)
(k 7 9 0x4f4cd4153a39888a2a66aa5362267f092cfcff2b20a9b5bc9c8a91522a88bc55a2744551156bc53e20a3cc943c60a1e36b66c7c66a0a8acad6e1e2ad0f156cf49b906889113c55acd14f1e2ad438ad9796f2de78c443068a78c567aa711541e7a13e47cac77c550766ade668b)))
(br 125
(k 7 11 0x9f136999e99b1141c40e0e22c45c0d32bf0871ed164cc2764b034ca9c207054e8829cd0322d7e22c45ccc13b3d4fc0d4ec10ff2752e2760640d3644488a5292c0c94c5516ad1020e64ea4d3383838a4c24a7149a755a095a5a4c415264149ba5315469cc1071546a0582af)
(br 129
(br 77
(k 6 10 0x2029badc80c1c2fcca7fa0e80a6419a4abf4474fd5f99a99548cd56d3c668f12528ecc5fa336221e4cd5ba9c1e53211e795b8789e55a2642048b4eadd7f25)
(br 69
(k 7 10 0x4dc66aa466ab43d85313e7b7e8a527d823c4a127695c148b8fd256a7c960aa5478529e44e61e47c4c88b355aa71924c8993f829bf4c109932a5707498c90ca99548f113137a22992344e9e2c926e143074e895c95e29356afc538f1568494e2ad20e8991392a765217e4459a8d256134ad929e443cbf899fa44cbf8e9953214f2b26e9fc960ab7)
(k 6 10 0x2a45fab492adc19c975694e6b15a5b84967a793054e7b016d3ab7998c127eb71823c478943294153abf928bf4c8cd12e42cfc5b9054f5fa7926e44d1d4f6520a3117fb054f2b)))
(k 0 0 0x0)))))))))
(br 86
(br 93
(br 120
(br 146
(k 6 9 0x4fe23431de8ea4c8bbac4463e22cb783ccc2667e4fe2e2656f23276a18a0a72a52debea79435f85f963432de7f03)
(k 7 12 0x48d114ca54888ef8bcb44f555296564a4444934a94b2b8785590e4c875aa94b338f84ad269527296a962efd07ea2295222a5878a5287318b89b0ee9ea22930fd4accc98a7b2383bb41de932644c866cad26779d6aa1471f0be53cc4ef52c742dc28a4e7a0a92dc9ebbe5e22dfb3314f238f8fd48cb68bf7e91777a4e5715))
(br 127
(k 7 16 0x12d5bc3c8884abb61e9322afb0954f453a8cc62631d27b1554838a4c222cd38a2d6e27b11088942488a68d2acb745c7c45cae6a08da498d070a310931a1e3f5312a66cac88a0e8f85591a95222cd3895747d0743a2dfa0754588d5184a9468d3183ad24429633d49c551d77ccc4fd338e8fd17e66c44336671d95c0c2656e2567dce498cbe6b23)
(br 85
(k 7 13 0x2870f45c1462fe235393c94111849dc8498e871f143286cf8b814e38b34a74319ab78789922c22e2b4928651a54458459c5434d48ac44b731a9e3e0b78487988c7e4b330b7272ed878ed4962244466c3c29d25889da63a1853c7c1c4f21c59b0f1da125ac99b61888cd5b98e660ed8aac4339de5fc5c66c3d272b1da969279292584838cd4ed4b43be5a8487199c96224ce2afb)
(br 50
(k 7 10 0x12a9322afb14e3f52b0314e50c76c1d2b2323e3f4ed83915538933b5234ad8c3f5233b60e455f6212ed4d481bf662871fa2dafb8a8a7bf66220683c251512384a1e8abb6aa7120650d3340d234c8b0903b6cfc5fa2c50e0691c2526455035b848eab0958884beca1a6b0348d0f25)
(k 6 8 0x5548ad253112b0749424a938b8b713f77a4e2a4cc6692a9387cac0932ec264a28e2afb28621eed10f76a560e26aa1c264b23)))))
(br 85
(k 7 9 0x1132273512e75947111d68991351c54aa888927278a9132228aa26fb9a8eb1e60279c6733389a2d6ecd1174951512584a2b272124d62a9c92510944512ed93c4d4624a8ac9c849da22e220f325426871f093bb515449259c93945c4dd6bf)
(br 117
(br 120
(k 7 10 0x8b45c4bc95bcca09e71345c548992f8abb413e9693aa39393f49c93c544fc0d36116f35bc9440c45c4d3224f137692716f0312722d325bc4e4a11692c4e2abf0b78984cd929588893c5e5a1365ba2c9929e3acd)
(br 78
(k 5 8 0x1831d0a787a122dc870f6cf3ce27352061034d8a393a85922073511727d47276096f25)
(k 7 11 0xfecf1156691567a6c425172bf398a9092fc5290ec19288bcc63aa31393f8f34d98244d6e22a9cc4c92c0d7e8b09529c96cc6228988ba26c976849d2643b04b705393a268b91384b264a1923266b1326b1122e32626ed03cd345fa84b195a271512764828e2f276088b214795bc96c20f322e6a768a13063b1311a54a4b170c93cc5bc0e4b090b74885bc248b5084be126358c566e8f)))
(br 121
(br 102
(k 7 10 0x2069b1114756e8b0fea30ca455312888b489551df1558ca499a0645d099392b22c5191733263278888b4892d4550325c3ea8d628f0b19ea7422f2b578af3d87d5191123b034d87523aa526c8fbf44ce3e89add16f1)
(k 7 12 0x25d032531506327e4aa31464584d9fca320699a968b84881a968b212a37e87796f091de5bccc8492e5186357c9c88bf51547826ca322d422069b28d63254e9111273f881a6d2e5794640d1345c944b9464955e52c176b25b67b1f4951345c55e2c911751845926af1f6a31094b91648d4665949174753ac1))
(br 125
(br 102
(k 6 9 0x2069b22c88a5a8aa8c32451ac49b993358992d1533326b0388899c4458d862a8f1139aa7444477c5546ff)
(k 7 11 0x2260e329226ff8a8459461267f478a1126714ec0c132934ec9e4abf24e11651c243be661470993a3c1167d425422069b28d629d9288195e9b11347a2c445393f84fc251ea3054ccd46ff8ab248183fcdc4fca5460c64cd3e52a8dde44c4ec5c45c754994a1d5929b8930771d47b2ab253aa3939131fe3fe52a30af4792914a498c64fcdd472703fcdc4694a4fa3c99831cdd2313e31cceaaff51bbe2ac1))
(br 129
(br 69
(k 7 11 0x12544c6322a8d146494a54fbf495827d469d027d46fd2de96f1928ff4552589b241d499479fe78a2e4ed4f0ffaa87fbf662754d63a11f2b8a89323c9d132274f16488392babca454e0e476ae9d14b8ba6e41e7ef149bf4af89d0a6f15ac0e26594d6e7e959314266eb792afc98a7a9a91183888a644acca78a4c78b25fa3fc9ac4c949e31d26e94c556ecd)
(k 7 13 0x949e31d4547898218248bf47f5f96e23d9f2518227afd49d3a4b8ce6b0c12de2644d9a7b17e2fe3a2fc8f4a62a264a766894b042741b53b293fafc9493acf92cac8e94e848fd2131d839350f18b94f1d13960c56261ac9d2728f27c3f8a74e89d27de2c913e4254b49afc0eac1478649ed3acf92a8c3c63a8a858a74274de4fbc64a4549929c47850d4f1d78cc484c1d9a9b))
(k 7 12 0x28a4cc906342ac48ba9422e662c4c984cd422e0ff42aa53545b24c199c740fef10f7275f91d287354252724e2163af164bb43252933e96324cf13960bbe667883db244eb3e4f25045a4c45a357e2828b116ff3c59213545cdc9ca472913945bfd8315)))))))
(br 102
(br 74
(br 93
(k 7 12 0x9327a732630f2470913d8b93d3ed2384a8c11aab3d8ff2ad1f5191f2568fa3478a6d3245c95845e8a969c6864250f9a896bad2b93aae631108bcf5de15671264a38fa060e6ab1564c8ab389173da2c8b932af0ab8ba066795bf4145469cce248c4465645d2d919cd32123949e27fa64204f18ba221e27fcb50991a35460ff7d9da1fe2ea3136993f54b07)
(br 87
(k 7 11 0x4ccf62249d3541c2367b1151c4c8493542517519090e7310734cc860e2ac9b12b49a668f156a32be9acc622fb0ab9a915389353f438c550241d13789174cc84a2e7e8fd4cca47d8614681fcb661529328f24e899278b95b4ce22ab22ef198855984f10ab2061224c812ae2e4922efd1e2409561f6815191f111f645895c453624293242812431155a667af3)
(k 6 10 0x20e8b8191175847c9ec4e22eb5581033d4260f03076cc622eb22a4d64e848ed27b09839451d73d88c4c84884c8d218390926d3548c48d1a559649fa8b3188bed46bf)))
(br 68
(br 158
(k 7 10 0x4184699f614e49989a8ca9a2e7791614a8aa8d077d823502a579abc264fd0ef97a0e505faff52aec548fd9a8ff8a88b428eb318274a278c0e9a22c52852c851d45c0c295fe78aed32294759168f08b4c94b3711640a744c91345bc5e6b7)
(k 6 8 0x28caf10922de68188b40dd6b71d63f60611aa38984cc0c45bcc2662687bad6e45d1314af357a3c40d133a8f35784cc0c44d16f321e79932eb5b8389de7ea6445a9576f1))
(k 0 0 0x0)))
(br 118
(br 146
(br 80
(k 7 12 0x3ec7da8c5d82ad0abb5bccc7db0d2325691b4c28d7e3bca99563995f2724e77a7ea33f57607fa5a4e9094552dfabb69c5c2bd9228d27133b0a56d361857d2995b4c94bacab5b84593b4b2bc3f93a2756eeb063519565789328cab4ec9d7f131335b93325699aedfb07)
(k 7 10 0x2dc619762ada6b118607778c4d6e0ab89c9c3c626a31e2eb5fa7489a0e242518f120676a561824f1351a757e12149e269d5b82bd92fb13f2764e20f2d4fd46c3095a7451bc6268bb4d627d0713c43ed5eb15f90714647956a513a969a6b1618256ef8894328c3db4e2eab1a6132d38ba0ef11e2b15d8a5a4e8a893c4de2bf18669ac59295))
(br 80
(br 126
(k 6 8 0x42546ef22f0712a5f887a2e9523a8aafd172b11d8387328c5184aa8e668b8f84f61e95116bf95b0c7fa2a16e5dcae1e2ee2ed3)
(k 7 10 0x1f645c772be26c9116454fb1d64d6128a93593c4d46bf13d8ba2a48cef848d3071a2c5d0f1df094caec5d9a61a675a16121d669cae2a1764852969cae1e069996527b063afa1e2757e18c32ca4a2a665eeb0d33294a42aae26b7296998b7849f64cc94c3d861334fe8691bc43a92b2947491c257707))
(k 7 11 0x2156e44c45b0d4a0f161a1478b24889560d388aad86a59ea24226af10945626a35f93143d0928d76127899f62a5d6bf1274794a548a949d56c30fb155236c32b559e2bb88888a62444789a6a595aec959431ec1de66a38fb0dfa0fb51afc588fd51952c30389532d425fe2a4fd1111752639cac98a7b2378aee0e95)))
(br 126
(br 74
(br 97
(br 57
(k 6 9 0x10f14b50e2f25156a18775189ea4eab79c7c54850ccd77070ff12693afd4245d11252a29ff3d252a2c154e2870f28688bfcbf558879e64f60e8b275532b)
(k 7 11 0x20440a740f6bb14a40a8e3eab21e83a3e40cbb95bfc2fd0f3fe562fe4b7b02dc0c9992581a569721e8bb4d4e04ccf60e8b5484cbfc8f52887cd48120e8fa56ff5dd3c212bb50869916a147845c7c4f61e266232b7f92b0a19ec7c538bf50c953a5d))
(br 93
(br 129
(k 4 6 0x4a4f13fc1762f071a645a23311325298325)
(br 105
(k 5 6 0x3fc78c1c98849ca4ab95c3c2043fa4d424ad3d14b78c954b17)
(k 7 11 0x2ac7fa64205118b9252147b24a8b99d565ac58d4281444ff4c9cc41ca7c3d1626254e7b0f4c82090719caaa10b2af1e2a58ba4c849fe262734bc55d0e1e08177cf62e212a113d978a53389951bfc2a4ce519314c833a8d4af10994489907fa84819e99ce61323099c3b9550951aae3e33d170b284ca44f51658d4252bc4284c65289e98d3243bfe0f33)))
(k 6 9 0x4589395a9c1cd9e4f84fc960ea311145445c5e7a1339ea8e3e29c514e6af95bcc43c53c5e7a83808f9ea962aa7958a727c47a964ad30935193620e495469324a8bb3d16bf)))
(br 80
(br 93
(k 6 11 0x12510255c1447cef3fe12a3065989099e852d638bd24a740e0a0ef99a2e673045563e195df09519152651740d7e8d1266990322e187498fd8e0aa5)
(k 7 10 0x8293d14b054588f3fd46c1132929254d892a0e9322a8ba3516bf10e5193d1173727582f3146494ab09d2acf32b5b90710752c952b60b4c4fe4a1471f23e47eb73111f55c969622f5b28a84c944ae7e69a12a79e91f21325828a313522e56bf2568fc1443e564163f3d212a588b4390322e0a23d1f519032068b5fc953a1258192e45c154ac3))
(k 7 11 0x43e624dcab9593a22aaf1155794ad36497e14f312144388778887558ef22e14f338f9deab11a4ae8243c99c465a43bfe7aa55da2434c81a8c53946c3206bf4e820586127035f841522d33cc1457e82c0d6e9d0a0a8c459465e47722e0af161a9451851c1c28e2e83a95a62dc653244394622c6ba98b728e6ea581b04fb25)))
(br 130
(br 74
(br 96
(br 158
(k 7 12 0x43d090eb44c8abce6a4250f21eeb252bba19fc22af340e9e3ad038b8a2c5d157d87597b1d6a59cd4657c4cfb84a344265213261c4e8a3acf3089abdf6759e6930e6c313284986758a57da8e6e10649ac47da8c1bc9358b0d3b270b112b44e8aa73992b41d0229ca5478812c53ad3)
(k 6 10 0x11f22a84a343acd315f2740d1e26f2734e5a27ec31f689a8ca1bac5e612a1c0c2fd4661c9c5389158b4d3b251f67591e4551a4dca55165a3ec9324ec334d3b01))
(k 7 11 0x41c3ed06455274dbcc939277589322cb18188b226af24e89bac45c0d3283893954939f440d271f6732aa34939d6818937d8eb19f031d67dc9e4a9d51afc939a613b0313a212b139c9c4854ad34785d1232d057329365fa754628d0f08558b4e0e40cd31a627e93a3e9d9aaacb103cc9e7a49e5a69a95e6c3084975f61cc634049b234d34c8812945d25aa39292112d235322eca424d3224a9969bc60ebb))
(br 78
(br 128
(k 6 10 0x10f07d264ef2709993c4c29de60a527d47277d8a7194133275196e7775917226b729da6c10a312651c9df644c4ca4b2775afc8790f698bf30455bce4e44d4b34c5bc3d16c3)
(br 146
(br 91
(k 6 9 0xf320ed327222e971309f4ac996992b61c9c3b93624ceb26c8b5fc0c758931ec9b8184fcf70361a8428d137589b22cb09164da4e0640c48a2d8612b58d85a67d)
(k 7 10 0x2aca31e69b0a70eb3ecee83a8ce22c5a6c11363883f91e9b8192b182479943891e9b938a52c47169838b4d16c31d6478f10eb40c9c9b5189328c81a6c24c39936c3478671567751c9d4228c61cfceb08f9a84ca4e8626cabcd5470313655857bed03499863acfb20757132559dc9f51c9ce2bf))
(k 6 9 0x146bf09b83b0c819d640d86b71033ec49d0313518f161889c248181f6c31369a04f15b8a311351afc21f394db0c9389322ca346b044ade681a2643d0361add433d)))
(br 82
(k 7 9 0x49426561409270da9b1e30725681add4220ca30775baae02bb0b11164d83ca2da6f1928494da3cc8f45a6c4de065dadd422ac3f83b9fd2e519168f80b0c30c1467727e4efb27aa793eeb4788b24e618b72360622c93a0c9375a3d42c1)
(k 7 11 0x3ece2116a3328eb3ed1f01109899f69ca0e28caf4248b7982be4e49e12a311683880c9d46fb0992dc579173989bac5bc0d7e084cbdf6a314e84add075d8fb17651994898fb0bf75c4e8a22cfb17eeb9b9cc24dd62fca37da3d82a1))))
(br 82
(br 142
(br 96
(k 5 8 0xb713ad320e3cceb3b893b0d0327aeb478c32edff01045cde26438d32edfea1)
(br 97
(k 7 9 0x8b274d31a6f112b3fcfe2dd1644ca3548b741c2751640bcc55c467a891254d8bb5b8ff4dc4dde683c8422e0f1369a84819038389b2ae2222cbb5b8811033f9168f2ac9984f9387981a75e613b1f0f33f9368f09b4cbfd4701)
(k 6 10 0x22290bcc1ec7955a8469946112a38bb242ae96a7e994cdfe16f3314f43558b720277a8c4460616e77cf488c0666ff146f144826526998789fe999185d69cbc2ad6e83c8542bb)))
(br 96
(k 6 11 0x2347796e699f44688d34cfa22c9293b22e7a5bb4c16f3d45b0c1167d256c220c8ba567aa332cdc28c8d13751bbdf68183e9fcb76184ee7a9514f9293b9e895959f5a68f08d5092d1767da3602ff)
(k 7 10 0x1d6899a68f28c809e2f3055cf52a266ab8087da543fdf70149546bb12d8092d1f48f1469b0f13e8f12851ed392840546a934c34e7aab8887d1a68f1019692569aac13622da67d92bc5e6c302047722e7b0199a262048b49492a85a62ac47c94a1405e6b7)))
(k 0 0 0x0))))))))
(br 119
(br 118
(br 93
(br 133
(br 116
(k 6 10 0x2429907790a84b90ab2e6564654d99a5c446562ae4a4dd258d919998418ef431574d90a941dd194851b5291b4d8935c9211063b9371b4acc44cd0208199a4e6e8d88324d5715)
(k 7 10 0xa51631913611acd2c5424acc41f5621ed2b11026e369598858a427d2668d84dc6e42a11564cd1b98823a4d4a9592a646696216292c542659a24d633138820e4258a94fa4948aac4368ee20d4a8a88324e632150adc2544bac69a25499ac62aad))
(br 125
(k 7 11 0x7ea42a515a254b92b5facf19a266b15689998cab102a551c643385099d9a2c55a2c7171fe4e49394ccd47150fa2569e937374a49b8b121656ab4a8ab568fd28d7311095a55322ac20d6212a58cc5568524a136a1073329369598a64da334a32ac1dd46b18a8852b4990ce3ba8cb5528a526c950ab4a89098d428502ae7a4da54e69909b4aab59f1b)
(br 127
(k 7 9 0x9774ccc25c9092174a9474cc6671d097a945895b3f95c642845848350adca30a3a4ab6671527e4844a9a67b0e990a967a2853f2ae9fc54a6a96321425894a5929a234992c4e26d0a350c845894d528aa99d2d4ca56631b)
(br 126
(br 141
(k 7 9 0xb924474964509b4a919e214d328c8355a542848d2ae2a2e44cab4a3678cd1728ca8ca0902e952d948a99e1b49598974508ab2852a2e466a84991564ca56621f48d2a4a596e3a556a18a89504ad05d2a92e59e73)
(k 7 11 0x49c54cf084a544aab4e2126a12948ba566e65074aa4519265ba862a679cc29433946a18a99e812624c51a678a352ae48a8ab5284aa962ed3172508b92ad2e173199887494c8899a74a4c4a9d2d35293319a99a2c284e6254e9409576312f50b4e2b2b))
(k 6 10 0xad08193ba44a52e2859e4c8cf5696e45497172cf74ccc509322aca1a652a2b45092b314662a0952667a8ca8cd3085195422ac994a95b433d89b266a1266ad11940a8d9f1b)))))
(br 105
(k 7 12 0xfd23a26e367e89512f7fa5e12ad1155193d13255889255462143692a994dcc6364555a1321564da648517d2b1b09b8d8ab2fba428c8f9884c53d8dabc8b2369b4c8a5ba4568731ddd3431272154b9884c9cc859ec6d56890a5a5458a863627cab56889a3ca2c6c4de36ab74c5612b5)
(br 125
(k 7 11 0x4a94256c6c267318da228b2362664f5331b237155184e9fe4c440c944fd0ea6c6636a35889da2e45d465849b4cc94a6a2e45d464cc6c0a2939ba32266362862efd57b345688b29c9199e9b8d8265133146426d3249c993dc94ad0a145d1966bf55ec9058cce32889117e9113f457c6d562b4a58a57ec5c15a7b94c6c2a49596a3711126438975890210cea58c43a733319b1b9a846e82a91fa8152c6546b9)
(br 133
(k 7 9 0x4c48dba4b10a9a469b9289526e890f64ca6dd2af15e2269a4c8e94950f153988a9cc4e71b4dadc568995b8ad10f91c94988ad2629991c6d36c921e1ecb7226ad262e957844d6e74abc569438892b475d30f0e939c6d56b9)
(k 7 13 0xa597216ee9222a592e4a44092b2752cf6b933e1214b2113f41c6409990a267ab5232b10a12056a4c519588a12dcf6454952dc9891a4c53240ad513090a25087b2948940919194895bbf419a951d4b74482293f3519a81254f62228ca62fd52ae409940b367a204635093556b3e36a31462bc749fa7315a4a89514b849d5124754aa35c91b12e8d8af2226d23649e228933c9aa229784ae626ab)))))
(br 126
(br 93
(br 82
(br 155
(k 7 11 0x107330c1289330322e4c956d309d8ab2fa2da64ac6f0a0cad42165126749cbca18d3978d3132838d88fa644d5271733a54998670ce7f2828aa328b81878a24a10f1569426d25526455192764cc6d06cd1358a845cccd38e93310345d3454903418c8a4c753527a678d33f90655d0636e909e18288a2efb14d2646625c6cfe3ec22a8da3341329d499927170ca4da64cea3)
(br 166
(k 7 12 0x106c52541ec851dc6d6692aa1222a0916549414aa2427b338a92b8e8c52841466250a26362373d8888b30445a848914228d827d8cbfc418ee628a32a495a652a2a47d9dc9590669a2d121dc6d50aac3ed2625c8ba4e660a26b3a495699330cefb51ae480a3245d1b6284c9b4893159a2e47d519190da449153ecadd2f1)
(br 177
(k 6 10 0x11b27b1525b172324bc7fcce2a4f48cd943a4cd2990619c559dc7f51a26374107533c7daae2a28c99ba44a97414d9e1dd56898d849906953345ca9219602a38bcd42e526698834a9173ed4711)
(k 7 12 0x47d2b26669cbc999a717132ff0fa4cd9e34e2eb91a6ab2567d99a51888bfcf127aa4c6d321f628e831b6791514e7dcd48c8831de37415584a99b4303bd253d8da8c4ab4e2e2ef4118a4a95a1a641d0513170e9b2912cf266475114cbfc46ae43e9254c91b0de28c8333cccd38b91b67bc493893958184eea38d84a9ec6b69aaef245))))
(br 76
(k 7 11 0x33dd22b6aa750cf66c94928d651840a859a1531b212699318dc75d28511b5b90288845a2469a5c45b04699ae5e4a4ff46c50a059ac512b1ec87a3689989096099e1ec5f0a7a7b099bb048db3e5245c8493d26d2b39ca498c6c9e93195aac1124dcc53d8dbfe9a2249b4f4608f68d02fc6e3e84aae2295)
(br 70
(br 102
(k 6 8 0x46ccf4a5e21cd2998a5499a063192911229cd55eb91092771b2668dc7529988892aa850f695a687d98c5145c99ca62aa1)
(k 7 10 0x44aa4424fb5594eb929223a6598a8420669a9d726b08dc55124448abc55a4d4b7608a6c6c4751b103099aa243387d8dc549ab0542a30a73ee622671f0f70f182305a7178088ba367b22e15f3d8db061233cc12e460cf44cd161ed4e46df6306133194844ab487ae44255e51b062295))
(br 64
(k 6 9 0x50cd49aa548eb144259a3ec69b15569718a4a84d516a166850b156e2548d9f62374169b155715304266c14a84aa8d9acf)
(k 7 11 0x55a14c512624d9a51ab451aa4428629765e16e85518788a92e4ba9309ecd5124f6564d5f650c41a86891173d27afb14e45cacbaab4ac44508772125f4a858e2aad5183c63a3c62aad748ad668e928c48b356e28444b142249751ab446ec29595a212fb88a5556236ad0ad4ac459e75)))))
(br 105
(br 96
(k 7 10 0x22264ab426297bfe2a4bd1f4ae22164818ca948a92a748872548f9418da2ee952a7c2550211162ca41cd2b1b4c832cf492ab59227a21dd31b088a2e65a2a2c5c92a4c90346d0e45511465e66b52a9c4ce2a26717b58424f71fad8267494c5ff152531f07f3dc5e9623492a9415a3ea969229481255334b1334693345d2552c5636a3)
(br 92
(k 7 8 0x135214c50a7ada571110905d36a9e22ab10945cf69591742556811357492a214989130955899c751123f094b85327a8519447e76972254e8d0f18ea3299836aac309e2889026b53895a966b10e21d0aab0438fe53a8a8e2ea5)
(k 7 11 0x22e9d1e2a528a92846e7b1124af152ab4528445926d111649114ca5c4ec8aa232b479e2132799ae36a5538a51115291b45d9243d1546c8ac5d033d57897c7511141445121ff1f4452e9911747cf22368bd651136a948e8a4a7aa5c562e2252b14b3da0a04408894c887cc48bd6445e974152a5556c5)))
(br 121
(br 102
(k 7 11 0x11b08da6d92ad05152999a2e2a094a2e662b683158184c88b52b1429516ad2a298a12264c94d4812a682898dadc4c5292064e1029b081a2a532b102fb8a8712846294252912818b84c9ec4588d2062a26662528649034144ccc4c6ce3267e1b4a0a62894d82867ec93d95e36af1422368babd1a45c40c2652544a14c63ab9)
(br 100
(k 6 9 0x4b916a708da94c5538449831b5b9ac2256e2955e2bca7a6c3068a9294a8b568a72bd8a7908192e9b56852cfe314e71b1258dc0d4e87)
(br 98
(k 7 12 0x2acb720660895156878aa043048111222d82b78da6499a3613f45aae5f1d14e5585388b55c6d0e126af15e14f1b2573f45aad2b1111b0aca226d2049520e36a73f855a555e45c98854cc6b31b15621ccaa6c548da5f1d44516a5)
(br 96
(k 7 11 0xa515e4e8fb46d4b3d052902fb57a542b4a514a4ca553e22a2969639c6c8dc0d4e579ec579424e95a4dc8ca7452d4227d5b1b5288da524cabc19636a54aa2c13e3aa56221359ea55022369491b0cb3788a553216e408814aca48d8a18b92746e12405312b5173508b3290212c7322d2b114688ca7426e8dc467a12b378091146e624de326522e7dae54aa3)
(k 6 10 0x26a2a25ba8d0a28c5592e51a142bcba958884ba8c4bc7450cd4678a19a8cf88a55022bc439942052e25e22851014b89d13a84a5cd62129743cd4948af88a551a23a8ca22972665462e7da8d4ab9)))))
(br 129
(br 91
(k 7 10 0x2749913252a2c9b0c54a494c9494c55174b252296328aba41e48aa1e5b19e5626464932529034113252c95361125724a5291aa70a57898a44c748e91a225920a34d52c649a85495b339487d224ada0c5516cd1724e8a0c55194966e1122051960a2e660b9304899fa9e36a3)
(k 7 11 0x1e42950e27ca745c6c2954e3c52623678a9536cd08b66852a2c4c8cd4f6529353b1447467c44fa19b1d4a54e7d89a90b1d4447da9546b90a553823cff46d4a9f1026486793f43c6d4aa7459191314dd1946d4b4124a8a9024aca42943fe668d45867c94a78dcd4988a52c88b9ac4546c1))
(br 125
(br 100
(k 5 7 0x4dc9c49860c66668b083539371b1174264e3988dcccd60899ac6d1945d9aaf)
(k 7 10 0x8da6410333a0a2e4c441d06368ca944092a20457947171471b9a88ca8d4a214972bc932369f94aa388ae457840ca42ae82a58d8ab0832ae82a58a88b08645aac22d3e2148b55c6c4aabe22c50992328aa966629427aa54255e954184aa3494a2e8da64464b91729594a0446d2a4c90946c442b682254ad8a82c9d54d8c91b8887f8ba9546c1))
(br 81
(k 7 11 0x1174494e8d112990ea3c541464d6a50fa5349944adc8890212b1144852c3c8d232bc6a31752ae45b832a5433d2b354088b99e958889aba53d0ad9ad24a492a224ad4f66b090e63a4b79ce6a27b358accd1a0caaa839c467a92a5532172568fb492642828c9f4993a93592c9caca4a4648ca93413e845cf5250fa56d262f151175069215a4ad06664c9854ac1)
(k 5 7 0x42b3ce61cd4e12a33d1a7384ae4579164452513253d04e6c5)))))))
(br 102
(br 132
(br 121
(br 88
(k 6 8 0x2b428d0ab90fa508a356897236cf4d8b2a6c4dcc497136cf32c9426d42568a4902a316e40a6e3715)
(k 7 13 0xcf25c23c814f89919e4f512815189932536b50ad3a8ba15b2949894cc49aa851a24a5d09594a4d321d3350a0a252a4c9d33d27f252c294c550226aad4c44b91342d1b3dc9592af0ad8da6212645ab62a4551d44c74a630b08d2648aa067a98c6d12b704b99e8112e578f68d9a885a4c49a6a409ee3ab9))
(br 93
(k 7 12 0x2c423512234b14b99e2c55a4f532234b12b4997dcbc33d02205295888587b4aca467a05332524a3e8ff56899099a6bfc8144adc284cf408812428ebfd32e911256851a244d5427b46841a8c5aa6d6227a7b081a093d5263a894c840a8439a6c468a140a8d9f1b)
(br 125
(k 6 8 0x324991929b132a314d4692564932af2e419e8f9289b8d83fd35206371551ac41eccf6484ba8d62ad)
(br 129
(k 7 10 0xe908d264c98da6c474994489ac6d9ea311d51ae44d48cb3d4626e4ab111d3a89b4c89aa4a7b33d92236a322a9b58ab41c53a5681333d5ac851209b2b93553c6c4e87b26d03259f8b1264e922494ae662112a326c504eaad0929c4ad4dac62ab7)
(k 7 10 0xb7132a726a5cd6c102b54c820692b58e8812628d9aa244696a2256e0fb4915b3520563150ba27e6a2850216290d6423513350899ea056acf067c6e822e4468812c59f1b9a8b12dcb92b65313092ab44091a4cba55e0da98c3c2e6628aabd6e4c50f0cfa9c94e90b1418b5262b739c6d370b)))))
(br 120
(br 129
(br 146
(k 7 11 0x16e15a9309949899458b1264b54dade7e6d1765b853859a6ab5927b0b5132b72c5361025151c8c519622d6995db3c958ad14d56add16254ad518992776f1d25694493246674d8b299c4a95a8ea64cf099368d20fc993cd3576a5)
(k 7 10 0x1771d0ad8e89e98b211169e95b1d15a53c669ab70b55889514d44ad5322d6a72deb59a8a7264b50995acf45aa84b92b63b1b1235a94a8c9452ee52045a9632b709da668b1131952aec4ed3345ad66ae9))
(k 7 10 0x569d2494569d21328324d6f3f9983151a4891d44adc4f63a92a6420e421066da6a9636bb1299191d52919266539325acf45c93d5ad345aa96360b72b44c94ae999c7426a8b1ec4ca0e7e23499a688ca0ca352c6d76ff))
(br 116
(br 129
(k 7 9 0x13ab7504455764956e81045cccb58aa345a845936b7102bb92a644d94645519282328a6bfca32145846d3731136a113598c5423d1b3fd17215a8a0a051b29a2266b194544089ed35fe0ef418dc8576a5)
(k 7 12 0x4854a296364648d89310a99296671d5dbfc498296369b5a9314544e902a50799493a13b29265270f5b9312948346c52c9452c844a51a0fa7b256a7a2d0315115469254ca6c495e64961e296424a44a93746a062a935784999e750a18a89988b9aa859e8113394a362150f48467c6e3a9922a7f92545521408495073b264cf8da95770b))
(br 121
(k 7 11 0x266b72d48d294b124e5889accca0a6b2757bec4c51a5281756aa096e5854157b150215e7d2b563450812849b102a35a8584a14c66a8d578b547444903415b89298a8115ea116e57cc54a2bc3395e9b24a0ef492a4a0a05f6a358c6c2848b87b1769e8d57848b156e1464da856213651ac55b29)
(br 91
(k 6 8 0xa78cc6c14ec52b666bb15a484b1a687d122c51364cd2645ab6530b1315a87d0ea892b682948a90ff44c847115ab1a694d2c440ca64b03)
(k 7 12 0x24aa5578af14d41c6d62fb08b5a84da52b192c0c252a727ab5232b18d8a52469fac4539355348750440c9562113495ac6e062321ecb50c6bb8da34a0a2e43a9a92a9499a6e7f881928a6a0c8f29a8b9dc4091e630a29fa1e36b17da8c499413a88f3fc22c95a0c6d4a1f646e069b03fe72597d93552636a325225c937f89b8daed62ad))))))
(br 98
(br 136
(br 158
(br 121
(k 7 11 0x12b21e2aab15bb792a2ae2aaf0ab8ab4c5783f9ad3e3ed172bc4088736ad48b5583d9fcb386d1028535b4c17451429024c9cc304b5c56ae8b538af08d32516a715e5353f45516ab4ac6c5a9794ad23538b523645a9d2b03)
(k 7 10 0x29a8aad5ff1b08d2947faac54ce641a6636bb11b2ecab242112bb8da645d89923d56b57fb4c499162c68b55845b04559ed5e58c4ccb4a1c85761163dabc4c87b45a9c2169a5796344d16ab0892b556528854caee36fb0d322d4e08b9488528a9d261454a25422d826b4f9252d56e5653126e53523909bc4a91d90a153303))
(br 137
(k 6 10 0xa52371d11b4592740cf19291b8e8f334c1ed2eab96cac11b79abc22e621ec9734c8badaae5a1571b40e3a89127578939e2af40d2646c92a6b034587b22da625d56ad)
(br 144
(k 6 11 0x52c54819250af2ecfb412d616496562645c93244d04513244f93250d56b57dd3495a16265f612e29452a65770b13252bee8612efb919a72d11b1764c96b0ba182654e5ac0e571d)
(k 7 11 0x3cc79879a2d571b1438b8529ee461fcab29e36d31122ac98a262a1dc89b685794a55c54559120e28b95a34819e6b51568aa0646d1544d9e9a23657bec26636ab1261330bb0aec2955e2568b55bce5a9511b7d839c6c96bed7608755ad5a72f))))
(br 128
(k 6 10 0x40cd3156475764b49d09d6997634d574f92a6424652c2c45c0c4c88b2654abb90adc699762ed323ec4b66a2e69abb52b04999156991708d49d5715a5915127559dd2a1828ad8493aae5ef3)
(br 120
(k 6 8 0x5baec55a2ad30ab698a72b5771b2522c6a1cd4a58d8a508d9ea42b75dc3c116a55b89eadcad94856ca456b2456a964b03)
(br 82
(k 6 9 0xa6b4cab4941ff3340d7655adc44d420ff99aecd31a6aba0ab41178da0df645d0b081859ff3329b035d8ff69b0460857c2d1e2b2a129a206b2c126a8ecc6360ba929f6af10298a2d56f3)
(k 7 11 0x2ad12b70d355ab43cd53310b52dcc115e5396e22d56f39e87f90aab0a181956b7156f38ea04515e6206c25088710ef3488bb16e57bcd8222f1b1a6c115653bce6208b8990ea11e7318e83f9a64595644d5ef31e697a26b70932ec43a268b48843a2d42ad0af7988b69857a557612a79abcbb7db06528d)))))
(br 90
(br 142
(br 81
(k 7 11 0x13d494a795a2731b9eae415b156997617256d54176a55c8bb44cf44d8bb44cc636ff2361733f0d6318ef1b5d8f127a56c6d9f030f3040cf44c903498daed122ed2e40c4455b1b67c244694a4c9a6918bb1e2cf818b91733d22cab26de701)
(k 7 10 0xad112b7236cf2223891250a02f312181a6c878738d90f8991b2bc9fa0249e129779aac10944a6642424f22949e92f50a642128b4cab45286353ade6619f1b2b44495a9913240adc8d93226c44a2d6f2181aec21d4279a121f45388f558bb13d43aac55a3d4ab98889ec44459564d84ca6e4213723157159ebce0244426436aae232f44d5ad3))
(br 138
(br 105
(k 7 11 0x8082ecf4fa5691b23dd22b29ec043a895a3cbae927a890e99a93d36ab55711028ba66225451ab58228cf311e55ba60228c51c0451ab4103094492b3ccaf3ecf44ad1e26caf13dacaaa6d8d8a955ba6228d14d3ccab4a8a11369e956f33a4da14e4253655ba51a4dcb689ba6887505115367b1b3fcfab11318d9824451e11b98a2289285fe445e64f421e3647c0dd2a5)
(br 93
(k 7 10 0x2029e8ab4ac4485adc85956e914a589d25688d14d52a2d6f3315a7483ca6c2227d909d28b5b8ad25450936b1162e98dc0c4694a2061229a6718dfe26f112adf63fc40c2606534294ee2c45895a98a34cf33038a34819ad24534ce3fbc636a3)
(k 7 11 0x9f0a1a6a2e89a9411f3d234ad4f83ea956f030fa4a95a234a58dbcc4d6be7f8458d737116ff8193d2b5e62bc9f099a2c59204faa50fab17d94d1624f66b33056cd61212b3d88abc224ad4687d5883b9f54b498da8c9aa2212a9ec6e06266a50813e92b4512a2567b1b79899c0c21345818a527a56d15e74b0959e95b1b519132b48da8d56cf)))
(br 146
(br 136
(k 7 11 0x1c42acca478a526cf490cb41c556156d347855b4d366d040cbe99097a1946ab5d98228c39946bb1170367a544d84b92ac92dc67a7ce61f6a334c9b47867aed0240cbb789f44d946304cf479e228651a5c51b3d56ad)
(br 120
(k 5 7 0x2829a94a2669abb404568ad2dd162768f46c8da8d9e0fb4d07d52d04408e952cd57703)
(k 7 12 0x33c175f68186d137212561669a64559a62ecaba7869976959e936b10fa569828985693d2b6969fa5de61f460ab6063cd3669b2413b03a691b2ac91b4c23e068d9a6c15884cd770b13d4589e936d347860a433d8d828c8bacb05214ec0d4ae90f328d9e2553213b032067da8cab26c5195640aed4a12e25e7e4fd9ef340c2749f60b4c4b893bcd0352a6d9301)))
(br 136
(k 7 11 0x11321689a569f9392a636f308dcf5e69b073a987325e862bc978991367aac2ae2611f5b2ade64dcff08955ae5f627ac133c7999e6126b3949ca98da8c4791628c9f2a63613ee99582a5133d4c5012468dba53615a6d2942b66a9093d3688d54a2556d316e25495ba662678992aa80cbc224734c96f3d236e9a98994852f3a686264ab12a4cc6d460ab44a65a6bb)
(k 6 11 0x28cd36084ab0414355bfd1260b4c2dd56485febb4c856bcc296a72b582d364c243ce963051f48e5e748c152891a8c69a4685a668234c2251f459214dbcd9301)))))
(br 86
(br 138
(br 93
(br 88
(k 6 9 0xf13fc51cb79487d0c628a6e361366f1fdff0312a1fe7d425363fd2e55b4c40d333ee6a46cf12acee1293fcfb030fefb2ca8c8b9170b23699cd3378ff2073f34cfa18c958481fcb23b8da53425f693)
(k 7 11 0x7f9e2930ee519a6ab07492b293fd265b8519a711559a47489728cb725e74a4e520ab84ba622752664d4a96986340c1173d88b4cf20d394b04f14452a0c6ff05099e131b2523fe664266e8dc0c26a6399bed468d051bed03a0825683032829ba670b8d95652497a7a518fb4ad0440e7b117f8d34cde2a5))
(k 7 11 0x25c255498d92ef31362133516636a311351aacb70af8d8819e622225652f357a3489821d4f1b3fe0619485abc9f79a95160f6ff29c3f9094451e22dfe9f6988d08b818957dcdc8993781911295f68f08ccce6a2227523499a952a2128d0ea4691eb1296931b206898a54cc99c0d1345889aab33133468875883bccd4b498d8a52c4957dbfd46c1))
(br 142
(k 7 12 0x34ca32a4ea52ba68225caf21681a4c4252eab14e528e949956d323653840cf67584a8e222068da8c3a91a52b4cab78ae43c54e1e313499363c484cbc4c892a5de31369b243c4da4cc99a37099783fc8d4b99f09046a24cf84c6c18e123c51a6794b035191b266ff19f0b2668d851ccdfe4d49984a844261634d438dc442966614b3387bc5d2bb)
(k 7 10 0x12ebb33cc1094a5d7667a642ad2e2373534c4a9464baed822ecab0ab36ca45dd645d9573567ac4a89135088f4b89724c9b6784fb4d82c921e698d343d7624640d4ac9146c120651b3cca3ed0b43c79c9c60b4c27d83034784bd4328d097d8b185aed571104aa65112c4a513244488a5d6244458d354b035d844cf644d2e0ee4aa6c4aa268b52c0d92f1)))
(br 82
(br 138
(br 96
(k 7 11 0x2347d8af2ee167d0815781f56f03459a620669a2c7d8953a616835d821cfb0309532bed4737085ccd068184a8b24fbed4669a3c235d252440cf345a35421dc538a37d9173d27b1713d79cb52a44541464459765193748e06535e685d24fb1b119819035d8952327d698a6a543ee0211b8f8b34d8c9f546ff)
(k 7 10 0x749e69b092c6cfaa32dc49a066987d1039e9568905d5088b9573d44c6d0a42ca687fcf507330ea2c4ffa6c0d6e45cff46c88a4a8dc0c204ab92852513171124ad34ab8dbed4629b0126e8dc0c40e6e9283ac754d33e664dd1b3ec2dd2bb))
(k 7 11 0x1a7112dc40ce90a781bcd2655853c44e96990320679a2e7b2ac99c6d46b912f49440a5f014c880d0c80ccc112f190c0d6e1fe0f2898d973034bc818a75cc862226b011131b07d2e6223c64a496370351846cdf33173010a38d88b27a8328c9399bfca19432e61e50e361dccf4d48d90246cee5c99e6f99c2dd2bb))
(k 0 0 0x0))))))))
(br 129
(br 130
(br 74
(br 146
(br 95
(k 6 11 0xb12644ca4c4254d4cbac22e360eb3990649a748b47878a75fa4fceb22c9f9d69d0ea40c6d46cf116265462c5762c4fd2562d9169d28d26c1)
(br 96
(k 6 10 0x13714ad313213ed330cbb24d6242c9f13f3713f1b529b4378d34252630cd31a684a4d6229ca340a74488ac9bd321612aa8c24d3eb94085c8a39bd3c4ae82aca7d4afd)
(br 103
(k 6 8 0x7ea748da9450aec9f9598d9594e84ec9d0b34828cfb1b27502b513a13a8f61976b10f18d89ec9d0b3e9fa12e7b0ba8307b939fac30fe7ea4d3ab9)
(k 7 13 0x2e96a0ff1124d62c3132bb02ecfd3a2744593b3f628484d29d0ef1b13a509e2889033f5a93f5d89f1615066a3f93e49a75727b0a35c85dae42e4ada74bb5913a69a7e7d6188f1a74319d62970995d8a32749e8f14ea7d72eb0f61174f4781fcfd459a68f0bb1b619373c48d9e25d5d8c534c2a9a73d14978bf572a5))))
(br 116
(k 7 10 0x30c8916a618c130dfa0a39bb048d91ec31fab98bcd4216975c844c4d8643d375d85ac4c24d3a295fb4160c9c5c976618c32867760ca4589825c8b1294b9047c569b592225c9624454a7d14a5898293618f13fc8a94349e7e50c7b879fe7d534619325254152bf5772b)
(br 149
(br 96
(k 6 11 0x48529111368934c87dca541b693746c812644093e4cb4c8dac88b27c4fcdd4b3d09f5a9760aa39a642aa4d4e46cff2bb2152b149483da7d6a1ecb0a6a8f1a646d646991a7ea4d86b9)
(br 126
(k 6 10 0x10f3c51512f291171121e7fa52a0a225044f5ff1152b0c8aafc1fe7b5090f22252636ff52aec7d92944586b9)
(k 7 11 0x19ec31416186d58a149f94a2ecbf3fca5a6a645d89921e855888b18667c6ca1a6445a3c2a9367b5a95d4f42d4f68d5c8c329c8b11e4fdfe294b58dd34b1a7e26447a95173d62c4411e4cd244b916cf5a8b129ccf2941a65d5a8d352d64ac94a889f5861116188d9ed154453eb5222a76289f2d44bb0d72f3)))
(br 137
(k 6 9 0xc528c2951e7fb0c8aafccf11a628bf31494a36cf1725fbae7b1108d0bf8da766a1dc6991b6114645926bf948b52fccf19e5fc6c234bf33ce61a64698ab95aca45f8b126425902b547c9e7ac1)
(k 7 10 0x84cf529024d3e5fd0d8b2118a6085d97e5ccd62efd2421eca32e471948b913233982c59bc443f6aa13e8913e9b2fd8a33c7ea249b067d5e6abfa484ca9c9f14a2951e29c7f9fb0c528a51629914258a167ebb14e2351e28d3ec10da4451260afc7e842a84b19ab3e7b1b)))))
(br 98
(br 79
(br 125
(k 5 7 0x5ac6cb914e5c82a93ab93dbf453a6453853c6d161725309d5c9ed26c1)
(br 146
(k 7 11 0xf309b4093ab716a8d891788b74e8f116a810feb916e9d9f9ec0f73f5ca5c274b93d83ea2e8b4783ea2d6ea529e2767a0a74f2373d0da4ecaeb214a3a8da8f232812762e1d46d20434a757e09114e3b9a66a9d0859b51e20d3aa569814ca722d02fd0a1399026d0de45a7526c1)
(k 7 10 0x3045b88b60cdcb91825cd3c8892e2dc469428f1a6718a8712e4f6129b69c4accdcb960ad43d92111711528a127e9ba36810a1459a68f8a89313a5850249a2d82a713f4ad3753d1626e5cb062e22c45a2a8f276b70fe4593a7b0ff528419453a4888b40b054f19)))
(br 91
(br 146
(k 7 12 0x50a3c3896f28a74509020be814e89126c78902a1274db3f08b0b5459273f408399e247a44814d88ea047890224479479b5424a490a2c277614dd9a814c8932de9f9ec4c9dc4ca2c8787b26e7e26d7e814ebac22c9ea570f1173f40839851479b542484814c87b24c8b4eb041f43e9dc789b4459064da067223c7893a7725678a2cbaa5)
(br 140
(k 6 7 0x4ac4ecfd130479854b370b926e8b52b0c1767622c9bbad1e4554d305fe1749b93a3689d40ce67ea7)
(k 7 11 0xc158490cdc9b8a521e90bae92990c1458bb5089093760a2d3a26f21117114dad4295fe1c67e13a8926ea54587fa3648a434914290a23371274853a7136b0c388da4a53940a224a48ad85113f8205d76118275ca61e3048da52908c11273f889b5fea709d444294ff1b6194316a60ce5d643c3acc14eafd1713)))
(br 82
(br 69
(k 6 9 0x1254847e9e60f6a760a74304fd33860c65e7372560f7257e92b79bc4292c329c899fc6c4949d4842867a88cdd86285390419431792a569bd3d4e8f)
(k 7 10 0x5249a2f8975c84bbc4b929a90a3e4ac31727e8b960aec4ad25789fe284c326c789fe7b7e8a77987b24ca7b4c485119584894325a78f14dd1b9cb0d1e4dcff09d4192647a9d826d13908f8ca0c1fc9d9c9ed4e4e536264c10fb7e9328911b4dd3246d3760ce57681))
(k 7 11 0x459ed4f11075a3c45d3d4ef3116509764bb0422dfa22d821fe6722cc15d8c1275721f620656204f6fd3cc8f0479fea13688ca565d1b502c153a4c22292a3c88a5d6a1b478bccb94e95b2b68ac6c5d9154fc8b1b526fd116f35084e9ec53e4a2448da86568f53b0c30c9726d6a46c92a6e8daec1754260a2230642b5458b523a7e925668973356abb0fb1fa4ecad2e6089d2571d75a9d0299))))
(br 92
(br 79
(br 117
(k 7 12 0x1110a75b847b34669ee232b0f31f6c1468a71f653aaec10713e88353bcd3a26b1166c643e87b23cb716e51cfd9a17495a7e8594193a4c3fa94518abdd5611e65191e3ddbcaa3f8a738cd439a4e9fadd3b25)
(k 7 10 0x2a8fb250a79aa74929359e8712051119a4ecd656b50b52aa946684954f352953a1828d1fa2251960a75f6830fe29d171d3093ed1a256cf668929ec92b045b8f67d0917e87b60bed3a9309d9e884a769d8c93b449094b92524ab56083fc5c56cee24c299fc3f8aa6b9ec943c93a609258dc654a294fd1126091952a75f6a3))
(br 64
(k 7 10 0x25ccf16e4b8eb1fabb5089320c6b10a711d73753a343ac2147f92b3d4222416f3f92bad46cd0d3538eb2ed2e51ad41f56e41885a5c4f52b35a9da6234236728511ac10fae90d39c912fd5d88e9fcb724a7dbf546a5)
(k 7 11 0x24ec31828d5aa5c2ec9ab0d6a23679b3d9a0c149c5c679d617735609d30918267976c346a844d56a224eb66a8c24ac14994628c609d249d3f92a4c24e7e75ade120973d8eb51a4c1472575adcb13e96a9d23a3c5fa53c5d29efd298c11827e8fd92aec92a8e2e24c749fabb121929fa4856ea33e8929d2bb1253fa8d6a11b8c93d3f6576327e1fe4e5b48586a5)))
(br 116
(br 96
(br 78
(k 6 8 0x932122fe4aa31256986d499066f0775187727da6b505b69892b4c8c9a73d36835947194f502a727a4dd139489342e5620509102a58c88124c7e88f69a94368ea40ade4a8b)
(k 7 12 0x2dc2dd4e5d9e85bb0ca705bc953d4589ea3da69f36ad44dd1b1a65393741a067a4ac5bce469a563bc9437a2e4595353c6445e6e10ed38dcf4da30c8da6e8b13706b1d51649c953e8f085c953e4dd1613f3737a0c8c84fc6e7aa77ea9494a6e11737ae88311e7fa4c389069f0ae2fd068b9a884916a31351273d8b84fcde12834086197ea1186a51263590945cbe233093890941a7cda8d))
(br 90
(br 54
(k 7 9 0x9922c29636bb13d8d9fe1f652c312e29da625d760de5bca4ff0fa4fd7f1b4dac4136958fb29ae8ff4de9a26c8d8a726dfebb0a78d91b47b4e7b111174588ba2c23e7a52c6cae925b785bd76b624a9b9ecfd862bb3f4ad2509bb6c6d76f1)
(k 6 12 0x2845dd0c959c48da5216e9b23c7b25c8da9657491a7131424c93a4b847c6cf12754b2507d1cc8a94a8f275a69f24a4ac52c948daf888cad255b94d14aa1859291c492a5711698891a45d2366a8b))
(br 95
(k 5 8 0x1866d1121172921245cdc61c6e2a2126d58a345b91615b40a8c5ba2d129d)
(k 7 13 0x8b1f4f644a7425653a7c4fe568ba29e2a50a74689714e6d58892d3495bfcf146c8d88ca232b44dfe29a469fb2b0fa7ec95e213d3f96e5d1f48d9ba2c0d3a79372511f2b789fe16e3623c8b0b19e9fe6e6d52b0c40895a4af11fe4acba3e895c3c8dbfdfa8b1fa8d9257891b465fe6d27211653ce445a267a26c45adc95b4cfa4944594e92ce41fe8d97e82897ea054abb))))
(br 140
(br 96
(br 82
(k 6 8 0x2048b1b4a78da23df637916830fd4587b34c8b29e9f9ff3936a9c1b445cdc45a7d1e22c6d1169f8d8bb1377ea2dfea1)
(k 7 11 0x38c253e20c84a2408ba3c266a715184f90945cd422c94a4d7e6d50a343ed4628c929066f08151becc311a4dd1320d462248d1dd6e8b4885b9bcc30ff89a2c45a063a11a8b24cb11264f9024fd3745a8c9ba869f9421168144ade121ecb705d3d96e6d0cf3eca29f1374d53f84a3a3ed1d44a054e9d))
(br 88
(k 6 9 0x20446e7219ea3409f43fd0a5b9b49f1865f8a314a29d02f3678a53ac6d5ba343ad7e6184fa3c75a8d9e9d16e5299e29c3ace6b7368275d6b728c6791175a3d3ecd)
(br 82
(k 7 10 0x9f14e5052145a2427c813e96f4fcff4588b53b4c28ea62066e33e3622c4de827d16b5ba9dfe0cf45c6c1ee227e8515bbfc4de7226e7fce56e20d37888ff0de8329d377ea0512bb2c690aa64adfe3fc2b89ba4cfe3623c2c94f33e223fd37909f47e8cf47a8444dfe525138d8799fc3f8deb79ba2516c3)
(k 7 12 0x9f11e8b2eca08739288b51847d05254f8893ac7f8ff9f9b54eb7046a8c4dc6186d46d35fefd5d84d9168d30c2359a8f04262a75cdc8b46a8c9f8938abf57e1b4810bb619154fceb84a356ea1022d9e75a3c49bf44f9027583ea04eb2368b67a8d7e29c4f8da512844593e369c422cba22ca28909f204fa538699f48b29cda424a730c289028b44cfc4f902379164fd37848408e21027350afe4a53bad6e9d))))
(br 146
(br 80
(br 102
(k 6 9 0x7f4f9ec4ad9e85a2c67a8c4c821a3d4a9b13626d4a67ac4788991ee7e09b40a65d62372b26d4a28d9ebb13e4982ed0b40a65d6040cd5168f1274d54340a8d9ebf)
(br 82
(k 5 8 0x2c41b61627dfac11fac32160819ea64fe4ddfabb077618811e2775dadc368574593f43d769b)
(k 7 11 0x13f21227b0925ceb11e4092b1c50b45b3cba2dcae974818e9212dc459465ba04fa27c679ec2059e2fe168b132bb0cf4788b23e6ac326a37a6c618f65d93f4dadcdab50ee459465882c4e27e9366d6188b28cc324d821b443a2c6788b60a4c1d645b3d46815f92b1363dcfc4f4f64acbf498eec116f43d3f3b87340bad6e9d)))
(br 62
(br 82
(k 6 11 0x8f69ad4368909dc889e2589b45896536292524daf17e9213c478a2da6c30b1486363f49b7889b40aec27e2c9034148636445212066eb7)
(k 7 10 0x40a444caec758572067e0f29fbad32b7040b3d7e071204f73f09fb0a82505610e6bf408a1dbe42eb5ba74619a626d9a4a4499369d5b840a8c9d67ac44d8714b8713c59e12e67d653e5892113e1ed36479b6222744da7e7b11e4ebad6e13e4b878b3d472713e4bc2c27c9d75add02b5))
(k 7 11 0x4c86d1361365fbc5d6995b89b33d62cd26a1dc4d53e40a9d820de61b0461b3d624ac49dd67726d6e132a324c6796e8b1577599e9f0abaddd667a0422d6e6d5fa744251e26c4dc6c5b8ba4ca3cf136a3a26a8b2049aa3cb29f622d9f2b1a677067a05462dcabcd516bf16e9b4e8bf116a71d617e8167a8c4ca6d9ab5)))
(br 80
(br 137
(k 6 8 0x1d667afc518b5678ff33d86454cf5fc6c7f8bf8d93a528c346e2a1fdd6b70c317e8b469392732b126bf3689d17e6788b9aa34498b72128d4e9b67ac1)
(br 125
(k 6 9 0xa54fd8626576678679469d33456d179aa357f1b17646d155fbf426e36a3582304bb22abf7e8a514b3f14a9fb0c234a527cdac11154fe9222ca330eb6bf0fe30cbb46b3e373d)
(br 164
(k 6 9 0x4cafccf19a12e1c50b45b3d6a234cf61bcc29d761febb6188d9febb5293d1e51b0fe1fc7b1dd773f5a89b24c469399eb0d3ab709d29c3b89345a958614b0f16b46bfd7623a8911661c557efd)
(k 7 10 0x22e36a51323fdfabb132619351b5157eafc5fa720dac3186bf4688daed4a30d3ab706d528c329d3a2bb5b4a51ac10a55d91629449a35862142ebccc1176b75a8b5c6d290fd5d986f12374118224d7e3f5863f57624c7faed6e5fad85657ea0c6e6e46cc121e1b49d9fadc236ff5dbf54f3d))))
(br 96
(k 5 7 0x1024dd32b511b2f90628e26212a327e6e8d1027e8a3469a60f645c4d6e9d)
(k 7 12 0x899e22653940afc56ceb4089ca2ceb89adca0a223cd1b1a7114591b3fc4c83dcae224ddfa815d817645cadfe166369bd047f8598dc448d93a9ba056ea509aa2e3628ca727446ceea52656e28c53adc519135bce434e26994088d21422d9ef32643ad6f137888f0a79aa271b2367888f1ecb77f8b79b8d32de262dcd353cae22b5)))))))))
(br 126
(br 82
(br 116
(br 97
(k 6 8 0x15f4fc8f9dc540a281a09ff190ba4d6cb1b14e1e28b2f935232f127b1b3f89ca6b630fe45d351f17)
(k 7 11 0x92a6c8c8409e25192a2c103418c93592b4c4ee4a4eca79a93d49451cd62eb922e25c8ca2e8da9da64951713b46cfa8f3fd4608fa7c948aa320a7a7a3e2f3714f1b0a78cbfd1624c8ca368b13d8d93b8ca9c46e82466762e52b85c949383bd664a1171b2e66b174fb044d5418d9418c9355053b9292521535af88b2a492a328aa04f1a78a0c94b9282f1878b9131a0c6c4586d53881106a9a0c65febb))
(br 102
(k 7 10 0xff14992bc426c3c64a4fa2d5a28c9b27a4dcf198853d36328b44adc499064588c92578a2d6e08f3c62e8b5388dcc52511b989e34d2371d08ca2e9e7dc4536c52822849ba250208b29e6d8ecc41bc673688945c649ac95e224c8b19c22517197f91912a5051944b3e36bb)
(br 81
(k 7 11 0xff08b27e4af12dc78840881505e27d92840b3c409161653a8f8088f3fc5067a92a631b4ab0c4ede29b99e7f8f126e8133cffa887d2b489254ff12acf8daec4189d08b2ca3e023cc4e85947c04ac84799e59a0c94fa24a9ba3cff5681d5174793f373fc678ba41d3f1b4ab048d898ccc83b0e3a21cf38c93509fbccee4ed4b4fc764a565193c45486b4f8fe09d35a7c8127944358fe791353f9962eb9)
(br 74
(br 136
(k 6 10 0x4ac99a6e93c04479723cc9b8d862a2c9b236c3b3cc446d175d9866788745d1a08b9ba36c130cde21c5da65363048da2de73d)
(k 7 10 0xc1404304c387a37311a65253111f0161840d2531405821012eb0c8094222e7b40aecc19ecd44d47985dbc66b17456024545c87da7d825d9871b9888db0c8d8cabb26a79ae44f91742e9e3c89bd3ccac192d644f8a7459260c27fa373111f2526e8dcf5a626e1ec6744a04f13fc45e6a6785d7fc6d761a645a3c95bfc2ec6d8741))
(br 67
(k 7 10 0x78c943fd2e4f5192048cb4c33e367fa2d4e1a645a843fd16ad4fb044d8f120440c94fa4488ba4a8ca044de32ff1fe2e88144c6e7abb1434f84ecf48c9f69729d064984ecb63ccd6a7205a64653513543e2e33e36194609dc8192d6576b9)
(br 158
(k 7 11 0x40c654e4b853c6517111fe408815148cbfd1611745c04814eb0c8d89913728a2dfe07f339333740aec8d9018b9514c48bc066a22f3788ae45c93a4dd1b4589bc4535369022e48ca748c9199ba368b4fb044c4815384fc6c3cd164093f376087b08179a0c9b236445419b9fe8b5b89b0fe6794f1b12b4c4a1a6bfc29c9b80a7586236f30b733c9f79c457279)
(k 6 11 0x40409330dfe5ccae9213a4da66c32e6031d045bfd1b538ff4f96e618c31e28da2c8d9b58a07761c75733118a5c89b6187b1e28b26d6e14ec53047893ac32e69e2e445adc3bb0cba2dcc12e53f25)))))))
(br 100
(br 95
(k 7 11 0xfa44a2c9298624ac1225169d08945a642028b44a6c4690a2751292845e6a9d80a8c2752627529518609cd3e1354e8c594a4cda4752946c8e91b9aa2492b04948659b9fe1fd0b8dc5516a106d3f9e20db074e91708da153f2513afb519354748c92b8ea6a891115066e4a535445418d9ff151253e9258eb0516ad045ab44dd16c5252a0c640868b9bc062a22b414745095a62ca60e22d9ea9)
(k 7 11 0x4cb1495a6e26c7d92adc9491da48a7a2c78a7e4aad1824055223694bec3c53e25d15305172556a1c1648399e60996324649bc551d80846d4240512b74288091283adc476028c8650eaa192b053a14f3f3fccf252276669bdd5071354ebec4e84ecfc973f99e3c53f2556a8c4d8a95388b3e87fa2d1220e7d928455074d8a91b52609e2fcfd16651498ea224563245546ff14e4f88b27e4a83bc55acd))
(br 76
(br 98
(k 7 10 0x21e2dc2849b4abfe37310a77da4a4b8389432583845adc951433d142bf608791945b94e5497446d4e5b9cc85a7e632916e408b73b8a8c1c3ba373166846cff3bcc50111b27516c15fc7440931668c1116a95f860d552b11)
(br 74
(k 6 10 0x1ec45898b3e36a911b9889322c8933e8222c9b1074597ccf94845b3e22bf262204ff46e82236bf888ff22536bb2224ad071e637cf6524a451d646f929290d3539bc28e228dbce62c1)
(k 7 11 0x5fa74a4ab45f8e9116bf5690211d8399ebf5484ec9d1b045afd5b1110708b56cc5015fc76aa6517e50a0e4de222b51da48448cabf16ecd0bb22d7ead9888889d8eafe0205f8daa54d2cb29749d48e8a19e846d1d5fa86622a5d2102bb2228eafe02850bb66929568bb17e9d126ada48ad1825d99a1366f0ad788f14ea4d7f1d368c10a166aed022b43c4a18ea626d15a22d3b073056f25)))
(br 70
(br 154
(br 116
(k 6 8 0x17e8b26626e8b5f8988919ba2d8261c542a4b929d871b11b459865c8ad13b22eb215d22a32e58317)
(br 128
(k 6 7 0x6551b0427e2e4aae48a8a38b9176083bb0c4ac5d734b13a5d96e45517608274d64fcc143c5d733d23a4de2a1425c94c8f26e4ea8e2ebf)
(k 7 11 0x14eb91825ca54284a75d972cd1762b4a112ac145986bf142334a15d80e647a37498aa857e33c8a99ebf569170839f99f1b5cbec2ecbf5095a2b456b049b9febfa789d8f646d12bb0d34399ab953815a7117667a5636bf0bb8dae5f628cbf15228d82950a14a94f438cf5fae58731)))
(br 136
(k 6 9 0x53c645f844bcd46c1044aed4666901176895faa422abb3067a26ea32ec989337f9339ba2d7ead10e5f87b25cf3a285faa427ad336a9c9742ae43349b5d8ad2257e13151bcd821ec973cd7295)
(br 142
(k 7 10 0x5cafc22aa13057e29d9b4908f17e66a86925cc1c1c4a761976608a113337b057e176a12e59b1903057e3050eff2e6aa1466688d9fe8b30d7ea10877fab62b310b90855cd650e13ac33054628b271724eccd7f01)
(k 7 10 0x6097f19182e9117838f120ea19e8fb2670b988bb2dcb91765ba8c5b972cd2fe33450bf304cd8c8b729c4fb05d218660a8c61ba4cd2921173345e6ebf50822dfebf17ea956c5422cfb989421749b5d839a8586285721bd8295))))
(br 64
(br 98
(k 6 10 0xc31f692a9c26e4ab709d5b82ecfcc1538d73d1765393e95083ae53e26d6ecd12a66c445b9074959b1d)
(k 7 10 0x4d48ea141eca39f91967a7442946455d2a909aa554224acf1298aa859abb05394674cfc94c1d3a22ae913f4dc959ab7083a8e4a748519d3251ff1d8c883a220ca48c966aa3256888652466aa74ab042250751935495074f89f67851cfccf14621ca34b8c383c7428e7e67861cfd433542883986a122e7da0e9f13f110c350cd52ab9))
(br 58
(br 136
(k 6 8 0x98a5582a3146628b712a51916cf5482da4c3892a9ba2d5abf119548bb4a89f2a58a24c9f454cf09f47cc55acd)
(br 142
(k 7 10 0x1494953e6299ead2dc2a5762a5863fc92a028c9429d60a8c1c66222e02136c3508a12a58a0ff4fa8c7f96e8b1fe495e260838bfcf145a4d5a28549293072571918233e6a22ca136c9460c053abf049b1552262932aa1bc8b98d6ca0d255acd)
(k 7 11 0x146c119a1fe30682ad74aec25546136305f673509071b4610dac156afc2fd1920e954e8958a35fa554228c3898abf25552c31d233436afd8a2fd4224c92a6e8b568458c13e97f193a4838e92fd83254e846516cd54adc6693115a4aa8c56ba58228c6288b56b34e95b87d8c526a5b9fead45ccc569ac3053145c2c6292a5694241d3a24b2b42c6292afb60a4d7e9f)))
(br 136
(k 7 12 0xc308b67a8c67afc2fccf54ae4cd1150b94f96f359e91566ab4152931169f668ad1829f2a57ec5176146895f8bf1f6b94f8a32ec7dae59e1168daa451ae586950855c85ca7d8a0619954e1264f99e27de73140546c11864fae52a12a8b078b15169f0cd5c98a932325c98a0cf98a571b4ab0d525d)
(k 6 9 0xf12dc9288b80afc54ae4cd16e4d4d324c4fa8d7246445c0436c957e9d17e83a320935f9bca79885197e66a4cb71466697e28c9360a7e4aad17e548cd2fd6e404c13353ec5))))))))
(br 102
(br 116
(br 82
(k 7 13 0x8953a2c47a8c9094e3c51b1e64a9b14629c40c95361ff2b29a3c66b192569b93589844a3232a7b3b4193b53c844ce6f1511e4d89b79853bc4a32545adc379211364ac443790e2849b4cc95024d49b8d9214641bcfe5b888a467920537250de14e45c667e22d3f3fcd5e2116b709595c4445c65febb)
(br 76
(k 7 11 0x1112ec4786d08b2f91e4dc45e24869222cbb9bad44c4a7c8d07909071074aaec99adc5d87b26cbb9f87b8d916b588d148594648d36111a1bc491a0448d1b37a6d7648c858f1a69b57e07d2fc9b40c8c5f9165d9291e34d4d9b56f25)
(br 70
(k 6 9 0x14e1b4a988ad428c9b888a12d422d53115f9295bc543c54e225461c5113c53629d7229cb513388a321cc718aa2d095b917136b51370926224c818aa2d7f35)
(k 7 10 0xbb2e48b9729f08b2b49d99adc4d88b26d3eb517e5d89fc94b92756e27e9f08b8582a916a149afc113095191550aec8a8a35c952b79aa04116ad5f8a329c952a44a953235c8ad08b3aaa44fe6a3c43d9e64ab911e4a9724251b5190b45936b54f88a8a71964a912b453ad41764dcfe4a5c88aa2d528115228c5495a8b99a1212bada261b66e8b5a9d56f11))))
(br 136
(br 92
(k 7 13 0x152b712abb1224a96254a4c9a96e5890e1d7354f51a3ac3988f7d9d69354a9c83879928788a27324a859e44fe5683ad4f62dcf30f34251a489093a8f33105b95b3c398fe254f27b498b52327916b3d08d5387b5acd440a7e16e85bccf32575a7c46d3e102b7212464fa41d6a9f3d840c945f99c929354f5254648a4d52538cfdd6a3)
(br 98
(k 7 11 0x12a92ad45b94e8327a29c9f17f230fea5a88204f192cacfb9f8ce9316a5444c9cc67a783fa9429e7a997d8991e28192a6c24af15289314e8d1fe78a94da16a99132a54a85aa644ca9502bb15a5381fcf6a7468a70d240ad56e20e3dad532234b50a98ca3c17d6a8124a3d92583bc53e23447c64102f3929199abc54a8b)
(br 86
(br 71
(k 6 9 0xa322c5896c4cafc4d9e4519164953654d3c54974136852d91b518994588b24a9b3ca7c548793a88b26e92a6d32b5)
(k 7 10 0x8db3ca54aa8c2c4a53fa6c4a8da2a49e9b66e9305f1bc8ca4a1b66e7f648751bc5a9fd6e2164c552c926e929373aadd7e8b22a0993d8b752cae7a117350bb5393545a9632ff28a09b4aa667a12abb13e24c37a6c9f3687b2944d976994ad442dc5bbad261fc255921b4954cbad362944d9b44d94a955dcfc4fd368c85fccc2c8db3f5ba2e4af1))
(br 74
(k 7 11 0x9b28c26cf633d46c91461ed369913e4589fb24cf5187b1d6994dc94468eb4f88d26434b3d460da3da65373d1164d89975822d32a92f82653d45aa449d4348d3f929314584c8eb318da8d9ebf1322fccf8d8990a5a08993c8cf5aa044093226d4af1928425327f06d4ca6c51879204593da367abb)
(k 7 12 0xf14c840a657627e811071b5365d93f75a656e41c329e26d2165d946cf58842d169f102a31929b5a8a72dc5d878a04789b56e9911e408dab109b369354584797e67a8d02b538c94538bb09f29c8baea6a92add2252851a94cf24a9f10a16e9316e9b928a726e6a6d58852a3c6794aa31469aafc9994e3aca545add5319)))))
(br 120
(br 146
(br 82
(k 6 11 0xbb0935096a284955d8a30de58aec3ca7d5a7f05d9626d47479cd5424a88b27c95123a6a3a6d56a6c2ec26451a6a828b56adc22cf23484d93e47cec47c5c5bbccda136b73ce6ac5)
(k 7 12 0x2e422d6e9d26a3ac1c66acf51826ac545a7ca35a80e33567a8d762744d89d94b156e811361476b0da28d9e935f867c8d432469b5d81b57f1d11d4a4daad5ba645441fd3624c87264b75dcfcda28cbb26ca6ade0e28cbb67ac422d464fc8b4d9622647593567a557e244995b875a4ca321e1ee3a9b0b775879215369f09fadcf626c9baddd68b1d61fd414a5233da555ac9))
(k 7 12 0x5d94e1319ac6d6a16a5dcf532950995a9e6132bb2d60ea120e27de613b3329cb55bb14898992c4b78386d254b19eab42e5317985aa6c4caec4ca745ba2e0e16e9922f358dc848396e1167556853b14b1116a5a68cf03894a58d352953a66b79ac642654e29cf3508f35c8b9286a75683ae7ab78985c9e7350a329d725a85d9264d9b55b4314a6497216b4356836d0c29cdaad4cade6214d53ade331d))
(br 132
(br 146
(k 7 11 0x12a5c96a1e67b5085d97ea16784fae63a146a12ec51ae48593e51ad45cade528115a47485937295092911d50a057648c815a8ad23a715ba644d89945851246991024aca450b3d4612aa32429b5a89b2649d5b8949943d93645a755ac90818a9234a60e1359ba52930993cd293fa6cda2169f0819487d20636a30a140aed9eb1)
(k 7 12 0x2c51d19258cd41722b65335988649c48aac43991f31a6adc468bb24eb5262b74c9628e90b0ad6484fd246d58c64588fa4489b22d5ab78a8b12d44e9125cadc5c8ff27cf62fd4d4491967a8c9e8b18c8a1324b19893d4c59e850a322d921b562ad9ac6c5b81b55b15589355cbcc484b5588bb0bb4aa349b2de521365bca62a16f3d143291465dae63b07))
(br 141
(k 7 11 0x20c28440b156a3255a294ad5388f192ad5f838cc452c94225522254a42d5b4111e9f9fea75ba2c24ab72b53e2c45a9f62c4a592dbd1e23c5aadd7e9b1625297e67898a82a52c55a22cb529cff5baec5897e324b14a49bd045894b3154949584b0ad54117efb1122c6c223c46afccf3889f16a8f56cc66a4c42fd03255b88d282a50bf458a754b243eca75487d4fac632a3)
(k 7 11 0x11ead242c50a9234b13e937458369e44793b7fa2d4f190b79b88ba2d1e28c40adc8f588b74fc5bcdd922541b56eb11462d4c55ba0653251172c51da29491173b1173f0ad458c98c98a2326295a8b5bccca498b1709fa6d922c49da7e815bc96530711a505335890718a56cc525a289fad45b93345d5b3115a5b840a7cb762c1c8598a5bc9652f3))))))
(br 98
(br 136
(br 95
(k 6 11 0x1128b136235169917647516264954dad45a9824f48dc747d0e640a35169f1364589b0f120f3342d0a4551e8b4f883a2d8620c9b2ec8b17645c7532a91762349919246c55073043a9328f3c516ad)
(br 74
(k 7 12 0x8b30452c5452d14136b529c53db62a8d1151826d5289b0db2b538a908b3da9d92304bb23645a9d1a154618995d9371b071469924ca2c4fb056b4d0f31ec8f6193e40845bcd4a4c8a727de226c3d8bac32656a14e5a9771b19c3d9328b3051b3d)
(br 137
(k 6 9 0x15195982ff53a4c46d4ed315b41c9e9b51e4a4997fb0c2dca73f84cc7429d4a4ccf445d4a4cab51e8b)
(k 7 11 0x14ab90ad498a7469323cd1b23d4a8b132569724b96a608891f48d265169f13e262a70f35393eb9468ff11f3708f3ce6ec109f79ae54a6d0799328b26c4caed4a116b54f9154fc7b2644c9e64551e465833753a04839828a823d4f2b14e5abec132b5479e325a68a72e5078e8b51823d96f230be5cc1c2364da3cc128a940fb53d54fa99045a7c995a9767b21))))
(br 138
(br 100
(k 6 8 0x9f13ebf049aa4b594c1c4c5014a93653bcc89895a527fd364208945a7c45a6d7eb722626e8da2d7ead)
(br 82
(k 6 8 0x22f3924ab714d4592569a3c2569b3724260bfc4c63a4f6b212ac1a693109f60d662f1b0914a902254c113daccc636f3)
(k 7 11 0x2dc9f1e62d4c1045a7cb73056b6d3e88d85d79cf66a46cf30a19c92990a0307083ad53ec18ea044c5e627d823ccc14aa26116b7116c12627d9868bc6d7e285013fc608a730d1798c6e3a1e6a7262ad1e6838bb60a545b98256c4c13e71838b530c488e28b5b848a2d5a24cbb073508732053e8b60afe528d)))
(br 120
(k 7 10 0x2b4b716e56a9c5b85b9a51ab50a111e799132fd6e819cb0c2dcee36879908b527c898489b57eb712644cbf5bab453845a7d6a3cd3a22641ceb5fa756e819484f94e529f49d90a7985fa6c5f9dd6e9d13645a265fab593251021a64593b21528a727c4694a61a3c61afe3608b529746494a9d11b465253693f24aeb4eafd6e23240a9c2d53e53a55e735)
(k 7 10 0x142950b74793b2113a0db210f29da6a94254fa40883a54838a72de9b2107726d6ebf4eb241d652a7445c4c468eb4eafd6e2328f2e43d8ee45a7455c8f16a8b9169d5fa35820ef1779cd43acc141e4289925132c141d7e0eba1a26b73cc22e2690c1c132819284c9033b83afe8a10b073cd25305731d))))
(br 138
(br 86
(br 127
(k 7 12 0x22e76c92372914b4398214b3890eb58dc7417e6496e8b99c444ed4b45887888a59c48494e5aa1e37350954d85aa557632464a542cf4b56e3629f3388afd170b0a29e92a58b4c142a528d7611629e7735608a76491b14e9f14e6d588bb26e4ed1b4691b64a2d7f1908d458a334c9a94a16e6d14ea964a2e72324a334e3713)
(br 71
(k 7 9 0x11126a26ee988a341ec8b89898cd52908b9ba571174adc4694658b3c3a8a14451a26e85c444a541444eab74581fd1a58c2526bf0ea4991626a49ac4a58c852a2e1612aa3468754444aa4c4f92a8d13e4aa95a6c1)
(br 50
(br 141
(k 6 9 0x1163d93651b24b719212ab1232a508752963355d8b15bcfc11d9aa3485b251623546bf0b121c955d83faa546cf)
(k 7 10 0x52ce944c2357e64a2c698c9928bf16d92b2516590875d93649845a7293649b46496e0cecf5186491341d6e8b5faa43a883afc84a46c14687daecd35895521731036a0f313896260db592950a3608a506f36ac5762ae8b139444fe9b0a53fa8d921d28891126b5764a2c3683a51735aba4c4d51aa35f8931264d992529b4899d24a535505115fa2d6f37))
(k 6 11 0xdac90a7609350fe4d50ea526ab15d9922c56f3f13d254e95a9622349528c524e985a6a8b608a934c8b232a364a7c4751a5196e5357142ca364afc4692a4fc4ad5d0e11a64aa546cf))))
(br 90
(br 142
(k 6 8 0x88aa45fadcff0c1949492fe362dc9eb4caa9c60e20ed31a667c6cc189a844445fb05fe26ca32fc5188d5faa45288f152872ea863731045cce2301)
(br 70
(k 7 13 0x4d4c108f2f94e9bc44839e6524f325307b084ae3623c6194685ca4fb4926a9ec25822135f88a5460853cf62214794c1c9ab0453d5d85c452b310d33ce6a22cd34fd3388899c4460cd51e26ac127b119bc044f89aa2d7e26c88a2c4db4cc1949314244ab0495a6e1373194b4d1e28c1b4951fd1ec314e4d84a68e9ba776f47871183494fb4c4593551afe36e9)
(br 62
(k 7 11 0xc113e5bc944f860a2d6ee92165ba04858bf28d6e69933808c328a9baddd215f2eaa440adc2eb4e7b111fe1ff21b69013a5521e440a6e7fa2c45b049ec6d6e183253a61644d49121a691ba0a233d1414451f251829093788ba5a6a51823ccc156460ca6da26c3052a7323e9a26c8da9ab71e66096ed39e85dadc1b612256369b12a4d89b4fb4e4a30cbb01bd4794db6369b26e4fc9f8db4dd2b1)
(br 54
(k 6 10 0x4f45894ae904f5d2d352a228f08b74a2217e4dc269ab7064c1d114a9422dc4dac458b4dd329085a5622ff09558858a95421d21d33598a9413ed32dc9b5092ab1069a9dd21a4a94ac467b1b)
(k 7 11 0x29483992950a550883b4d2b2509722c69a54e630c88b4d1ee91121ed2a1d28b46c28cf345a369b0c146cee22516b70ff1471b4488f74aa450912d35284291b47ac450882811d24a9fc12b11458e98daa429452a3c9aa0542b71e688895588a152b4cbb3d)))))
(br 127
(k 6 8 0xc32dcc10bb30e36256222256e10e9560cc44fc8b618bb30e362773914690d356e2349da8216e77a69f58319)
(br 141
(k 7 14 0xa714244adc3e85d4a8e94d85bcf512c314e4d84ab4d8222ca726c4f5125b52a235d21123ea8ce98c9fd8612b313a49b08d448a19e9d33503fc5c879e8c14a9d2d3282a6c65762327d162a11469ea256f3f04ad340a33db7a2f376193960a3c0fa9ba0e7a64823516a11a69560a7c619762352a12a8d988b130461976a19e851a55528588f116c11413ea8e32cf)
(k 7 11 0x2229c822d11699f5d2c31018887d74aec8088b26ca7749421d33f3eadc2349b2328b0e940b4d8622c3a5023a51654b4d6e8f02227d33ba4254814fcfea35d85492a23502a30de22488994fee91d22228d1366d33888a6c929d3194594129ae9445a68f618a0925889f48d282496773d1d269d356e116699f44089d8fa8f6989f2768b5bcf49a88bba5024f847cad3127b114aa358337)))))
(br 142
(br 86
(br 120
(k 7 11 0x5c9a731021cb29b13669a7d9250ceb5bc941326d2a57616a8d5ccf41254c4ea9f2957216a53d0c3c8b24fc9592a30935c8d324c8b5b9432dcd308b5b9a66d0852d662a964c4c4c8a964857e26895b9464957622c8505ba2d0a892722ee8624e5ba664a6d49911262496229926292a669dadc44d1692b25d6bf)
(k 7 10 0x9d3fcb92365c8a1d553d94c1c349326485b8935fa641fccf5188b5fb254228c69325832519e5f86996e34d833d0c143c4c498b726516bf4788dcc41525f0da54a9d773d1574589995d95a2d1260afc6985a9c460a1c9ca66c945c4dfe23446b4c9319ebb0a95da1cbf11e49c4c548b54fa8d7311))
(br 90
(br 128
(k 7 11 0x5284cafdd72509b226b67589b9fbcc47a7a22d120752ca6aa33b845d5d7ec113692c1c7585b9275197e8192857e668b34c5d8a35fcfe224fc5299f4f1211651e40cf49b7989f89d9dd7c9f99f4311ed383d144e9a614e47b4e2211a54aecd38384792e8d11e53b4d821a68f29c18c8d3da5c85a7de627c9f9078493a7f2a546b904ccf4a793d26d3aa31323ad02bf9284f9373f13f67a2de6f1)
(br 120
(k 7 10 0x4c94253cf48d88f27de6b902a4b744d6ceb9e852c6d731308b5b8b750c518ba2ec4499ea3a1aa44294228d72146cf2b71738cd637311364d450a067a898a79369d14f9aa2d462dc5b9b4274e250cd4508a127eaba967175a057f25)
(k 7 10 0xa719f1308b89bfc2fd579a8a35485f9c4a744dff3105f9c5032513d4f8972a5860873da9443a9c975d87926ac12631b51841d0ea523c2ae0da859fcf50ea769ae41c45b9a638d2542234d35c842d435f9c44b9464fae45f9462fce220572c11365191b4c84fe52bf40a864b09)))
(br 92
(k 7 10 0x1771742c1c28ca742bcc1b49aa8cfe28d6f250c34696e30cb73b89328d3ec116e0cf619dc1dd871319f2b8d851a7c52da65b9b64a2dc495a66d27c43946a979bc45187d3a85d9a63d9f40c136cfda6a7438930dac32a59e16e699f4a71a65ba42c328de711)
(k 7 12 0xa71138c9f48918660a3c6194e898c398c6c16e54aecc32f94e898bb9885da0ca7187138cbfc1e6d311628cf354a26628c869c4c4da8e4a26292a6492a8d760ee44cc52513b89c656ef1022d1ea311653a7d823cc7f05145a3d862a245a3c7989b83a74bb08f1888f2e93eb7a28908cf51bccbb14d50e4289adde301))))
(br 86
(br 120
(br 100
(k 7 10 0x791f45196e4c536699dc3c9465fa2c4b94628cd3275260a558c3d3628c939a67d1e49d4f89b226b7226d345d242c5365194b44d1613669d2d3e590f64b9d613669a5c88bae8a0f74349c4ba6c4bb4e621467f09f48cf29b11748cfe459233cb4d4a95)
(k 7 11 0x51aec41c6d49afc8997eb70d3255725f8bf4f96f11091a22955d91109136adc2dd16932ed7e990933f911519a644d6e26c44536955da943f92e2369f519075f89713e2766d3fadda60ea97117aea940c27f0fed352a541fc875c88724e2e53e4634d3f17351888b6a1e5229469ada3ba69b576b1))
(br 136
(k 7 12 0xa334c9b19e591365192e4896b351925b9355fa2c28cf64b97e24ca36790b60a545b89b589b46496e6088b5fcdc6789328c5a8851a53e6342cd36088b117352557e8f12e5d851195261fd462448510b332d66a4f45894a5b1265192e451195da1eba1fc7d1e53e23c8744c4bb4c25d62bb369091513fbec34ad52ab9)
(k 7 10 0x12abb304bf17e60a7ccf2968997eb71761270b5f88f5b84aaec42d26bf2de529909f2546d8584da74652e646136499b495948af9dc9f1a66d0afaeccac133e6ab112a0b23052b291312c4c14a85fb051735328a34d49aa2c85a6ac109f9a89b4aac53ac9)))
(br 78
(k 7 11 0x4aa46859234dac490858bcd2ac90b13692a1dd070a338afd03290bf33d029084aa04c960867a8c9b58cd44d840a96824f4772fc6196e23c7751936a59a8b716e1fd46a718251a0e9516e519dc51a6d93010f619e529fd4616252a3c33ca53fa8e6a1ec47b0c27a7f67a8e4e2c4a512a51b253644cbf17e589936d2956ef10c15b93226c3053e4db4d6216e2dceea314e4f95927c8b60962d326d4ae9)
(br 62
(k 7 11 0xb721613ea35b9e28104d9cc8fa68bb26e521a723146c17492726de2b1292a6822da6c1ac90b524478b73b93f21a0a021174d121a6a6de2a512e2c4814853e2c5214d9212545ba060214d9092a9b78b2426c4dc2d16212699cd3e2c4da136c909b649627323d2a0a5afa6c9088b40adcd39e88b286c109ba188193cfc5c94347b4ebb11)
(br 54
(br 166
(k 7 12 0x12742cb726c5bb4d4216e7741c9b2fce29912a0b73fa84956985f9c4b74dac4304e64789b1a6731a68f38c444592b1766996e772fc43da69fa6e524448484dcc5a6990c3609535bda6a547ba45b84cba458a8474a967e162a129636f1)
(k 7 10 0x5ccd529098b4c23e16c152869b04b19a9313041dda6b194ba4948e99a845dd33545bc41299fa6dd222cc11e33f4a93f34d73110e9ac834d82e9528810bae91365bbc6523c4e91015c88f3ccb750a0490a02a59a84dcdc4793652ba43f9369513e3f8a569ae6233d))
(br 158
(k 7 14 0x8f3052ab12424452aa6a6423c7774845a3e02a5085588b6cfcb94248097257e12cf4093f1e31b040b3e6b0993811ecf5194e812949913252ba40bb84a052e445464453e52ae45fa0222e22264b184a54fe2644cba45293242502a15b89f2c422c9583a6474a95a65d)
(k 6 9 0x69a3c1dd074797f091165fbc4398d34787314669a3cee45851c6c8b78a841a68f14d1623e561ccf10f269a3cee5fba445a36698d37484c962649dd072fe1295))))))))))))
(br 84
(br 126
(br 149
(br 97
(br 116
(k 6 10 0xbb08eae51a41d2b2d1410ea5292a295734d1c52f3f07d2f88ea348a9f43ea96921ff074a88ec1ce28b1164c50a234954c66a17c95a08951d4ab7689b1fc4aa2d4b1b)
(k 7 9 0x4c54f1b046cc636bb03e90e7e43d194ea5c4b94a2f82fa154214a3bd24889c58a8b136214e61731b3f85b82fa34c98dc545098b0745afc4c90f14b1b4d6623b48da665220e52c3c2f94b1ba08389e72d0e21cc7f2f87f52c6c4b89952a2e2295))
(br 93
(k 7 10 0x63099236627314a989422bd8a5ca4c36912224e60e62fcc53217c8922a44499989cd565290f0be8b14a7fa5e6710f45de24be22af49a5441ed6a98af22cc618c3fcc7314c88e91a314174be95889da7355afc4085352b314c89312655c55da1733323219495a090f78a4d4ae9)
(br 121
(k 6 10 0x5795652ae429d16116ab24d5ec514a222ab5ca542ae7e11e4fccc64a5288cfd1647c22c8f62972ab14a64a6c8fa7e3610250d2440932648c5889c44c94a88a5494a3a88ae55ecd)
(k 7 10 0x9957b34bf15e116255325cabd9a9319a038b262a3b60f335f82bcea52932cd0e664932bf4d8af2e45ca5422f352334126e5cc455ecd49bec09998c44a54a87d9da953a57243c88cfc8b0ce4591539c6c5293214b1b4585ccd44a973117dabd9a02fc543aa251733116111abcccfb988889118d96f338a9cd7eab))))
(br 139
(br 93
(k 7 14 0x814d45c9064aa946785ca960e10641d3d439152025ca95471f22a11301ada0f2f0ad519074ab3cce2244be024aa948cb3c678f14a4ed5fc1d161121ccb983a5483afd5f3319e528127294ad24b983883afe030b22215eb1ca60e58c8b2fcaf8a901156952e54a2fc9a91196a559efb22211abf8a8894f54a2fc9ea559e2bc4ab3c4590e39afe0f1b)
(br 97
(k 7 12 0x3a4438f151cec4f519878a533d46ab02e4fea551bec4f50f2fe028f90128c951e2e95289eba519678454cf32c043a54a67cf5199d9e6126408e92554b3383a2c33d7e2867a0952359f3508d9a94152cf5d214645974bf09545b3e0f1b)
(k 7 11 0x14199a8641cf411b439a84352ae48aa6abf13d5299e4d57e192bf2e60ea32022e5d21724d4af5fba45fc05570b0ab2968f8954494a8b6289aa24a55c8a32ad9af309329d8a5fa4e2fc8315b6297e0e6b967aae36126c509362a54bf0cf454e65051146526cd5784c889558febf07f52ae546fb)))
(br 159
(br 125
(k 7 14 0x18662a04619416297eab0a35f98b2919a08b97a759217e9d19aab2e5da4bc4cd16bf0bf8aa8e53191315f98a3366e19a97b15024f51930c4c4e2bf161388715793745b1556254bf4bccd28d731104a5114c4e3535f8c679833d9af34d88b04390e66bf0a5a08710e34588b14b955888972950be538ce2acf357b350621cbf33c5c9312e9fd861424a93ca71fc22556bf1425694ac914252ae5471b)
(br 121
(k 6 9 0x8b12ac3157110b951866ccccf458c54c9871b25f011726298614ac5458ab14a8b30d2a12a50b0c52ae54606126636a31329b132ab2c2988c588a2d9b1f)
(br 97
(k 7 10 0x4c5154451905d8cc3d1f12f8c9fe2de3e5041d2f18ad352983a2c9486794e5d8c85325445ba4558a72e45ca9632a38f88726c2e92a970a10bec54392a17d1f74a2c3887d256525ca8e0f3b20e11a3a98a6728e3214b354f6ca56c508952da1c9888d14e8529632a31353c54174a32989fc194a1232989c45298b4922298a547641d31ada2cbb1b)
(k 7 10 0x5fa0c9919a294955cbb45c9121d24a8b677318c50a54390ab92984cafcaf418444be448f14654ac50e2525371c4a622506bf45ccc3e93150512474226628cc44678832149555d0498a657e2844587153ab592224a529c52bb572a3))))
(br 125
(k 7 11 0x4ab3ca5cc45c9925f99b2726e4c4af9793d1925fc0429602b999c4428ccd2fe4e14655afe664dc12b494057f334593749c5f88f66ccd5f150b95584ad2466cf62a254b952810f5397aec4694ab930c6187346afc9f988cd4c498a545dab466ae59f1b)
(br 141
(k 7 12 0x5fa54a10a367ab45d8c2b915a2051267a9c28d72ed1424f4bf29572c31562acbf2ec8fb0e2a282bb122a09e2c3528ed14e81051a3666235da2e46540d8422e66f107529577411021d481b088d295e229682c367ba45d9e62fc2155652aec56d1252b3d1627c5da354e1d43aa542f8b967a358731)
(k 7 11 0x52c04528b9454cf106a5338559028933c74a95171f02750e4ac061e4049d050ba452c06668b8fb0c4464e12f4b94ac333d1125f15809330c980a2e3ef31265d8bb679e612a7497f0199857ba5da0bf5da9687cc44cd7f0123a8fba5170b))))))
(br 118
(br 131
(br 139
(k 6 9 0xb911557a36fb296459157d8953a4c90e24ab3cb98da8c2c546464952d5156484a68aa35cbac465155091b292f1568166929eca445692f14a88d10e5f9467510e3fa9451ad572bb)
(br 149
(k 7 12 0x16ea1254b916e44515111143299985091a7898e26eb5fa2c678eb294955ca4c10aa11c57e7488aa52eb0c71b4aa6c254e64d8b52549fba52e23a8aa84951fe33e36e945b0c5f88aa4c45afd5a454ff46dd224d721261166324de31109378c544689b4c98627af1234a149ca52abb)
(k 7 11 0x1154652912ac92322d652b9051c644a547156488aa8d7e232a35cbec78851c7d7216a950952d546b99485091b4a4e2a324e3a1065fa14a58cbac2d49594895465337f8b09624552b33788a31d28312ab58d851a944aa4d72bb1425b632749294a88ca2aa13a49522294a32b95d897172a30952e50e254e941aec22a42a3ebf8c9d28b9d919253157d838a1c464e25ca8c9507751916555195051d43ba636c3)))
(br 125
(br 136
(k 6 8 0x164157335fa245fab46697e8b8a79fc648d88f46dd64b4758ebb0d162e21c9312a3a95511252cb6c28ca8e7eb9)
(k 7 13 0x1174844f5292e62e8a85cc8ceb1733f12f66a765fa2e1c5562af234fdfe29573398ca8c32499b3c17651cce6ab98c8bf0714fdfea38aab4254b5508a34ad7228ccf56864976ad8a8b52467599e850cf5a986891565291e3250a4c99e959084d59b15172a5055b34759a87129c9aae67ea31156499ead1464fd8627e875da16331b))
(br 133
(k 7 10 0x536434916e2acbb88ae4898b988a2aad242888bf568cd242a507fc85a633557150b966a261c47d90bad6f1911a5089748ca5a0823d6b4d1265d9a7271730f888a543c5dc6e321d4b52544196e23283255765aa945f8a7d1433bfd1b5dc8e4226c57aac4dcaf55afc48e6e4dc4aaae56bb25627ca294a8f5a83acdc28a768f112ab5bb4e2ae9)
(br 127
(br 116
(k 7 9 0x46c8d8c39fa844b91b918bb30e7e2372b52d042963614abb13529636c39fc64296365597e1571353499947231562de573f23295a460eeab52c6d8620c8ea3323046e82839ea561634fe46838ca957721)
(k 7 10 0x30c5b95ad322a2dca590c6c172b72b61e2ec2249542972c38dcac15690a95158dc4c9ca2a177239093b177239f84fe56c32ec29452517150b141cfe76d35b845992d31238aaed5a0c32ee46186a79fa14698b930d1229c4690a56aee47350a35d986668c328ca720e7f1518616f21418b730e265ca963719))
(k 5 8 0x4d636eb04ac86362e6220938aaed5b2b17611252add871918713)))))
(br 138
(br 86
(br 100
(k 7 11 0x2bc57a6ca312ad32268b949118dbcc09398cfd46444f34588b28c51c466e2bc8b4793f27b3544cf30cf4a99a9b27a9a89f21c7f9fa8e36fb11b45829e324ec29ee66398bed4628c9b22da6ff0f314ed3958d328e2ef1)
(k 7 12 0x41cff1e634cbb7fcc48d941177317f9e2334bf25e66a4c44cf13cd16b7949d4335e6335f61f69328cd37f879871519a69f083bcd0b4acfb6284bd169fbfc22d1795bc576932e85b93749994859f669bfc4ad1774bc4eb11023dd23fd471169878c4c78ba56e3ecff44c4d5117da8d7e0222639fa8e36fb2220a343cc48d9f7119fbfc4389ea2e5649395c452a51bc5768d))
(br 102
(br 121
(k 6 10 0xfb0b0bee928d57992a12526491b44883c44c94acc43ed4a444fb11ea557883a3d3e4ac2be6aa0bec5789fa2e3e988951c6571155b14509025291741c234ab4acae2228a20d57335b84ac456ae9)
(k 7 12 0x28e5222252a3c5bca51645e36eb0b7558559292733545c4c9a8a1504a7a494929e331b51bfc8b8594c622038cce227315e83838b132423cab3fe333527a3f97f17246558c97fcfd0727e465357f83ab24ab5fc6c529265593f98c4546fb))
(br 98
(br 121
(k 7 12 0x202852948fa5e4d1b48d9d6405a6296a79024d1027d2951717202888ab7dcfc8d95e1d6529131d45845abe571329a1866d64888bc4ab080d3511a7a3d4a952224a4a5252c9ae883a57111e24bd5701a6894a373108b9fc1d014bc57c4e3a5d)
(k 7 11 0xa730e6a2ad1eff192fb0d32ed0b2622acc39ea7f1b7f9238085d9160a2878dcf5f71108b24df669878a1c9561864b4c9330c64986bf0c36494a9514a49987139587da4cc31333eeda5b65230cd344e3a811860953796ad347b244989b22da6a5908205f675a4c1e25d49b4c45b0e2f07))
(br 90
(br 116
(k 6 10 0x10111b22cbb7888b2ee02a5095b0cbb34e0eb10ab6997691845a473f7880faf145a56c342cd3838952367d0faa2b4de711)
(br 128
(k 7 13 0x45c2c3338b93d235133ae6a8b2272d2473f14b3904cd1345957354fe5eb70eb34d9234e3b0709b52867a2d3f34e3a64bcc2ec9eaac4a97e9ea2e66799a60bf4f6668b34e2e0c68b28c872ad232662ad46fb0fa51b4c55bce7f11)
(k 7 10 0x78917476228d1f64453f22669c85fea50f18d8b1325e623669936b13260e08f75976519867d88a541fe7dcf43cd07b09f5023fcf3227078ea841873f08561842b0cb6a8e7f1b23688a4246c38a8cb79fb4dfe26b1b18699947117d87d9d6256167344c759f689a369da8c4451246ca34ab0c8b93f43b4e0f31)))
(br 116
(k 6 10 0x20c9ea25163ccfab723611d32cce0210f8ea2c6988328e667d78aec2ad1b8fa561f45d8a6ccd164ada626c839fbc45f62e8ec6e0e11a1dde33545c0ee8d9a8469e3338ba2e02c3)
(br 128
(k 6 10 0x8f28cf310e8393f2771713f7fbed46bb1561751629a7994d3a963909dc1f4cf1719247cff9a81f6b7338ba2d46c31219994622690a2d86b7)
(k 7 10 0x9d956ff9e8ff242b71fe3fdf6a35d8789ff2f08b2adff3d20e22d6e79c4c7d83bd2445c4dfea361a245b88d518b728c58a26f39c88b2e8a08f1a6a2c51aec799211f683d04ba3fc899dc7dcfd46c3448f10ff5184fdfea361841a26ff5bd044fd465b9e6b13ec64117839117daec1fca6a22777fb0d463248891155b0de695)))))))
(br 142
(br 128
(br 98
(k 5 8 0x24e9faacbb27eeb2269fc44126eb9f90b246bb08138932d33ae430705d528851165d4fdd6f3)
(br 90
(k 7 10 0x96a8cd33ac898bb9187122dd72f226938448cb5b99855995d711146999a626e4622d9e224d375bcc49c5454b33519764cca579a0f1717669826577239792333de60f3a5a8c79a2c91aec22cba3fd32d383c844443fd0b2f0635b933235d891cbd0726e4bd56a375848e7b110b943c1da622c5ca8cab26de73f)
(k 7 9 0xc910b49956267214fd1751ae445e0e5b890a0c9fa2e7d4c87727e7d0fa19cca1f4659fa651751845c843c5333f26a48d1f9fccdd2bb13b5b9e633cf38893322dd224e0ef2f99a8c99a4ee98b8649743ea6478ba642c3)))
(br 120
(k 7 11 0x89a56b9464256b908b6789b9fe7ec352ba45d8bb9582b54b46e569fcf45197630e7e132bb17e5b932c30899aa8e37315a8a6c6cbb17628d8719042cc52b8d96e48546b909fccd2b5d899a2c9aa571b0ee25d72419373f61ba54aff23216ec35c85b85ca1e37315a85aa2ebb5691b8981073f52aedd30f)
(br 116
(k 7 10 0x11b14b2108b44832c854ab719e52ae45c89bccc5588b9b83fcfe36c31a68dae54a0caaf2b4b966c440eb455c94145e3646c3a9334566889d14519764ad1769ae428d7227e3bd05761165f136cf61c6d4b0704cd26752657628cab66889a2cb9126518a09f441a66461f4832e666bb08b95a4224298cce7e4849909b338eeab8db0d4aff)
(k 7 10 0x4cd1b9e91342e32186adc6e629082ed47332b628e871b9f890b0c61931458c52fd77331762e4c55585ca94c561c6e56ff236226c38c933146c35c91b4fd2b5a913146b95688b44d8a27f372e49fc6d9af3))))
(br 102
(br 136
(br 125
(k 7 13 0x55926b7ab731262eb23624d5e62c8416b2146d8a2ac931564984999546810af4994675235720ca5cd0e6248c0ea7121d73338ccfc24d9e4fc47ab66245c47a963226657a4c2d52eab13349b3d7212e990ab4ca958b2d1338c95a15ea5628465473f08cccd26cf099a3d5649bad733511e3e8839d68d29433dd6c9156a3136994a883a2c55cfd1b628459d68db248da655b3d)
(k 7 10 0x6494a254b95a91722c2dcca28d733fa2bac2331b5191b1729e9d333237211164cd2f2b2333f55bfc329139a9359582d67f6116b355c89aa5aa5095a2e5b076288d9d72723611a49ae5d717038aad1b95838a573356e2f2d055c5e4e50637359885ac6c1dc9ba089b41d6b2124e1732b99a365acd423e0e2ad2e67cb5d2f3))
(k 4 7 0x29414a29636a30b552aadfe16aa541de721))
(br 98
(br 136
(br 158
(k 7 9 0xab30c6997610e8b61c1c4cd2b6185a932ab132c38d93f2a69fc6c18c734be1f2b5d91b4cc83c845a986569333f69bfc22e6610eff204ab9f88bc8c4388355cfe3624248666296364b53720ca79fd853224cbb22d5afb)
(k 7 13 0xf3484bf17e1f67fa4e26ad1165293222d862255623c0fa9741df699909013ec4495b1317644de67dc5c808ac972bb08b38b4e0e2ecb92adf679cfc2ed0b3ee0f21438bb30c41e2614aaf2accef31e655a3c26c79cad4a0f39fa6cbb83a652a264891365d93361c1d7f2d))
(k 6 9 0x2ac851933d26a96bfc64ab4f301f5d669987216487129412a9b69986c996c1c4fcf36490f41c7da465360f214c93f262c9192eb22e3388b2ea966b01))
(k 7 12 0x89bfd071075c92b4fc95c1e7a50d1342c618955dcae6279867ab417e7a898bf95a173117614a98ccd0751ae5f60b74ce564c93355b0c4c6662acb795aec2e5862e5a63fcb95dc1c378fe41cfa4dd2b41da6f374c445b9e67491f43d1342d322e45cba47985d51a966a4bc34c9fa6dff07083c851ef36481d512b90ab898574cd46a51e689b3c439722255628e463a5a610e55932a37d8ab79cfe2301)))))))
(br 79
(br 144
(br 98
(br 105
(k 6 8 0x88982ff1321271de3a9960c04225152951e2d48925d32237250ef1f4ac8fa568da9c2991b9289529e5620ca78ca958305)
(k 7 11 0x2ec4499a6c1441d2e0b957adc39c6d151728ca4ac115e2e4a9972af49c1e0a30460a5c83a668b13a5c8e22756e60abe030b12e22d3305db1abe220935c8e74d0e72d27e2e55e2e482a7473939ec2162249c25e961b49d1ce4e9382d0d821270509749cfc16b1145ccc414e6253152970549abe0e4b41cd4e4c9821fca742cf4318c1418c139c1636fb))
(br 102
(br 121
(k 7 11 0x26c495327d1024e9e28922a528a4cae0a26a33e0a812964aa109b2ad329520e8a892c5449c1542b122242c42e56839ec2964a9b5089913692c452a1e27f1074ac2c48d328894a9b74ad48a8b53ae2241ceb8284ca0b094492527492a943ead5d2b70eb88a0a16b2b15709256494a33acab0593875c448dc2475c156e4c495a624160eaf1114164a5aa12973ae16b9)
(k 7 11 0x5c9423fd2a2849541536416322e4950c92e4b184847294b120e44ae60b191fe82a0e414834490742483913055cadd471b1424c4838732956f194191141d2a2a6730e71b24c285daab92882add7249c41d6b1b262a1a3283abdd30b24a4956e2e48d8b95bc6450d425b87d236815cc960a4cd251193eac41cd493ea4ab7050cfb2d888494f70b82ae60eeb))
(br 118
(k 7 11 0x46df61fea129693a3626e4625616e969ad412afb069ad52b314663611e26d5f0b92b2442d160a1c2d424ec95d624afb51afc052c963705041c6636ff69834ca52864b057594d03e94ad3a689d75c645a8ea2d5333108f275a6e91a607569a84e64ec9616b7)
(br 90
(br 105
(k 6 9 0x7d8891123cab8ac9423c7d88ba498bfc4ca561367112a4ecfca513a4ab064b052721434ab044ec95921e71511e7f8774eb060a12342ce6a1b044dbce3b01)
(k 7 12 0x7492a5cbfcf119e2fd075c9352dcac96f5fd0e4b0526a28695c159eab2023a5721cd370b11e19f1b42ce64452524b07237359991112b1b2e556246730fac94d89c98392c9c4066a305358accc2129eb05074a8889f4c1295075c9fd46fb1d227b1d5093d20ea34a89d20e9520a84a3a4d516a11359ea0f016787d49d3d093c762242c4fc9d38a232782cac2be170729a4baac83a8d72f3))
(br 130
(br 78
(br 92
(k 7 9 0xc124a4bc1c49507a1a6a42632a320e30507498892948cb050751bec9395e3ed461f653cd46f1f692a4ce25bbcc6094628c39b04fe20e496de733c479a4b272a9073ed254ac399e6a7389274ac7d4956eeb)
(k 7 10 0x950738d91b41dd6213193ec92bad46bf10938841c6cf33ac52b4d4e3ac4c94ed31fe52bee0210649bec23273a9883a1bac389d67da8c52b4e4ac11093894e3ac53b4cfa1a70b8082fd271f686eb28cf30e24fceb3eb4e4ab7))
(k 7 10 0x10946dd651afc3acfb3f91e41c977988941c44a0f1b11283bec92a0eeb51ae42be162250715e930baa37d9012127dae5e640414f43399b45ccb5d62372569b0411e8d9fe7d4956e23c7994669a54419d679926a1608fb25c60bac2dd17233258d85ba327d7582edbcb79542e8a67f7da8d72a5))
(k 5 7 0xe95b87fba44e8eb47c05821e6a35c8a311ec911e7887d7fadc4a8a334d1e3ecd37fb062aa5))))))
(br 154
(br 105
(br 98
(k 6 10 0x9522b113c45a95a2369560a22ff08d1dc4550359798468ef4b608f33052b011252d42d67e234958a91252975e629cb54792b4648dc944792ab523e456561cc810e69d8da9d8305)
(br 90
(k 7 11 0x10908521e36ed0c1849157fab48a8349421b5631b3052584949075cad02f323ec11632582a5445425662ed858a13040be855892346d42ed8486149427a858da9c0ea4142d828f1829582ba4609d229f0b1d61060a42dd327478e94d8e9508c91d6468eb40bcce92b24689d64b052b01)
(br 96
(k 7 10 0x1424a9ff1508d2548f8485192b157fab41dd3d50841a02a34492556884a348111b45d5a16e56a54a82949540c5c5295b0b0953fa16538a52b6de564a78ac6dd2fd14e2365391b47a948d74841a028d20245d1b53a7512256e922f0113a1626d8dc952b05)
(k 6 11 0x14e40513051fe7e8a713a53c660a1031511f053f48c91e53912f174a94b110b7e90b18c85ba5daa1216424ff58ab42b56208cc6d62852543f8b14289547ab61280845e0256a8dfac9))))
(br 117
(br 128
(k 6 11 0x5b9825ca94608275e6b92dcc185c1492823cc1829ce4e2551fa193d111479576096ebf998b917eb79191d27467c8cba97f1f5192d035a764f3d26de6b5)
(br 130
(k 7 11 0x30479839c6df61f71b5f9829516a1dd2b304bf4e8f14448128651afc4eb052b25053c6d9a13a7160c645190b7994a50ca327af35a8757682dc558da059a46d4324ef34e89d11a4ebb41cca320edecd0cd9ca120e69d3b4cdabc2c47947178c88da4e8f0ba7693aa37d8cd04ea9e86732222748d6096e930cd2764a2754e5abce56b9)
(k 7 11 0x172ad0b9928b99ead42d4ab5688f9bc92a56b55cb345a92a222ad16ab9669311725b97e0eab966c6456941465732576c2c28c55a7299ab456946b98c8b98d816b494c52a18ca356c6e2a116559335cab44c52a2ad5a0d6a35cad622fb01cd3abf236988813264a9508192ae56a051ae6331b7690b45c8ca4a9d10b5faac91a4ab912a79925428f3464fb8ac6d5b09)))
(br 121
(br 102
(k 7 10 0x8192abd1b1d2b08ab46e631515a4c442d4325578af24b1b45d72fd16a4551b13f45c7d8a47d721173f09d5c9432707726e7e528af2e59f1b92c1492893c956a294af12ab57491b1562056a4cd4a8b12aaf6288b0d2ab5689fa5ca32161027b95abc4c62e1ed6b1b5cc44175425b89e936a15a86128511568b690b3da042dd0225d1ae90ea2bc9746cc57309)
(br 98
(br 130
(k 7 10 0x58d3b78c7c8a8b5608fb09d3dad4ff2716a2d62a4acb6a9d821369d94d0bb3d276b2a70d24dad4fe495630ba3ed1a9691f226df6d0fb3693a4ac8922a78cf4bb5945c6c969293c62a3ed25939253ee3629f151f68094d92c9e16af)
(k 6 9 0x81266454f11e28b11a738dc440e7118d8294c199c04999e3112027d9013ee9629cfb9ec55168713a445821f71527b118d9113f81c5f71540495a369991b3c43ecbb159ec455e95))
(br 92
(k 7 12 0xa30a324e978882ad467523612ad111424f657836ba53d3991d4f488ab546b51114252e23e97438c1212970deaf4a888ab478a9546fd27e5190b5785798228caf2a9747dbf4a50f61ec819ead43ed5e8d24a8490b7da764e2d4528952056b3d14652bf48d112418b53ed46304cf39a763705)
(k 7 10 0x10504f5472747c049508dabe0a0da4ad1b2ec1516a1222ad1462854a5a882a8d2a3f446c548aa8d5a10550a3427b0550ad446846cf52b7e91b14f2b82a54e620a8911b8494ae911a4f60a7ea55023f449d0944c1446e0b19117147277e96a82c053ac1))))
(br 125
(br 81
(k 7 9 0x829fa8913380ad476a221c62a2128ca2a88a2666ad13a56844c6dda224a52b5fa202fd1124a95b1b8ab24889014456a224b507f96a9446d129d8291709799c6424e7544c6dda4cc88a0a891129d222ad295fab9)
(k 7 9 0x8f99c4492a6616325849338a8579173388ab4578a127499a2d7e21282a5c1ee0aaf5cbf46284559ead919061565320d5e28410f3356b2482b14bf458b52548a91599afc7eae417e858ab14274b55f87eafd2a5cb3ce71b))
(br 133
(br 73
(k 7 9 0xfd94a0ab903ab04b974a4aad0b75f92f3319a4c52576a020975cc241cdfac174874ae439adc74a0223c5392b060b271825884c572fd668cd15ab97483dae4e91728aadc4498a213434a88d5cb060aaf)
(k 6 10 0x829625a9cc17e8345866ac4829d2b539c6c828c5123929d2cd40882adce939abc4c43f662b93143f572cf8d8c50c52b57e66ccd161fa8ca4a74d5c96858ab42c55acd84d0d2e3f41427b66ba55eab))
(br 141
(br 81
(br 126
(k 6 11 0x13abf304306628917e42492a9582e909ec244251733e9299985824c5255fa5444860c9492bb53a524f1262893052a4954ab9131454cf5f9924c4288c2a55c84a972e924e30c9582ad)
(k 7 11 0x19f3d10667cc467c6456915998cd8493125478ae56a2628fa3219b19a1841c66c65682d9563a99b4344ae5daff09d5f89d3b6323b4849db19448c17489ea4ac10cf3064abf4a9191db1f27a5a9192dd3a464897699a4516a4486152d257305))
(k 6 8 0x106a9ba5190853a59b430cd11542b14e6ff18a3a55e0c5b1c544a90a74b3ce7050951338aa62a123e6792599a2d7e17e9508d9888d67b344a87b66abd72fd))
(k 0 0 0x0)))))))
(br 139
(br 105
(br 98
(k 6 10 0xda40cf557113c44654e44556fd115409e25651155c0452a020f660ca478a95fa952864c840a22ab222f13da362869d46d8305)
(k 7 11 0x216ed146fd1318da127e8a378ab4284952b62a84a0214674a4a9d1d24eab48a94e5095aa52825f446d66522054a957e8295d31b08329dd28120244892a7b1b53a7428a935653a409258da560ac108da9dd25684ad63253b48a92b4dddae98583b52b314f476956ad09ec6c98aaddae9848306b2888fa183594ac94939560429054f3d4ae36e98291d07d4093a1e6a755cf485925559de02b5))
(br 117
(br 140
(k 5 7 0xa392ab464852a4aa35cbb423d071da4ea8d7224e9d60c140b988a3ca382851ac451ae60ecd)
(k 7 12 0x78ab42b5920e21e47151c1d72ed0ad2e60ecd04ec95830516a6683cca34aad42d6222d60ec909582b067a04acc5468f2acf156812a931ce0eed3341ce0f055ca3406d1e5732566851c6c92972ed7d860a232b05ca4ca360cf4518951c58223c47a4c8328d732582c9c45433636ed98866c544e573058383051e2e60e11e56ae5db533ce4b0b))
(br 81
(br 125
(k 7 9 0x444ed2364064eb524676a744ea4c4948915aa57e88dc9c56bf62ac924a2250724e8ca960a1fd1924a58c9dda2fcad22476c1c358c2a57eae417281444a58289d2b495294b97e88927a4f6be7ea54ad8a82764f050ad93c548a925a5880a92751932593bf526c1)
(k 7 12 0x2e495988f115a5c8cd1727f4abb42963a16ab912acf76d0e0e254b915b938609fc3b5113892acfa1ba49387f33e8725828811154f582950c9a4ab4255da52ae4295725f8a56093714b492559ee917264878ae54a15a4a9fd821f4950fa4aafc76992ad67c95fb1b23a236a57e85a94b1d24f15232449722e55a4abf5820b998a4b273f59af3))
(br 121
(br 102
(k 6 10 0xb53d9fc858813c42954278bf42056a55c458a8b081295fa254b9889491113c58a5c9ee0e454ad22462ae49598840c5488a949574893c4452bf495a0e56c2e4aaf)
(k 7 12 0x41e3ab50957eabc14b0110a52ba63a294ad2544a9cc818a8754545095a5ca9424d5e2b288cf4e6957eb044463610315103114588e88aad4a13c6b241c4f56b15305023c54a0ad36aac2d67a8188a2d0e13d88c6c8a901445153c52655abd2ac5))
(br 125
(k 7 10 0x7b41c60814c8382b0482bf5723f4255fa1729382b04e7271055c98262824e0ac193862c1c41b04609ccab8a824d8a0de8324c735cc14957eabc414fd3151645450d9f053b4fd398ed3f40ff3d82905255fac120e255fa1827f82ae44467a82b15071b)
(k 7 10 0xad60972304e7270cd7495a41582334668e93060ab93d82362a952b4c93149ca96b983abc458fd578fd408748f6af7689892750e7a85bb42bd721cc11ae939d0d9e174814458b05092d65115f844abd72112af6293d50c2be872567bf636ab))))))
(br 105
(br 130
(k 7 10 0x46c22d1ea503ba4f19759129d1d68593a8d8e222b592931b4952a11ea48e22c52b1511ea574ad42764a2d525748a7449413a429637254ab044c91e454a58d8f1224539115ac5478a95e623c4792ab513a4791540a9c204955a92553c6d82c5)
(k 6 8 0xb53145a95ab11155aba416ab18a85ac55d216eb103ac556ee976c2c143155b91b608c1295110ad1f623159e8a511ba089394b052a14a294a18ac2c948ad8e92552b05d2fd))
(br 117
(br 130
(k 7 12 0x7116a5b9daa12545b9626096a8f20e8dbc42e9115a8b74459a76ae48c96a05a93b2538d1d7e4947f29d6e14ea1255823b4388ff0707f3dc441fd2a4e8a3bed1ac124a275da3f94eb75c9cc1273dc45075c92711f196080f31176ae56e9316211138b3d6a4a56e28488a5453c65820a788a3478a232724a29ce6b715d4695d4ec6572f3)
(k 7 11 0x5cab44a972b5093ad64a2c3253c55a4c5254f52a494b55cb345f8b913656c941cd7e23c7b5cbb6222228f46e2afb1296684a5929b9285cab492972b50969e6b54a8f39287b2d572cd8885696ac933446d5a668f35aade2a46cf1192b10336529539ad48a89d9299ab70569428b3c4c60e292a8494a54e6bf06696a4aca45a8eb11494e60f31149ae5db07))
(br 121
(br 130
(br 141
(k 6 9 0x1447d1253eedb294741827fa693630478a3ac545a94334c5256825064f110b512ac12e64e224a514e929b44c8ba52a5460a9227f3d7d8fb8a91f66a058b5905058a92cfca747d16b7)
(k 7 12 0xfd039adc78b162a284629c425278c558a2d59f492222d62a950f65aae6aeaf1561027b071629254a972932ad5e2d4c12dc55811b6d8a9c6529b8a54dd252b2496227178b15173f16a143256688a9cc2964a4aabd8a27416b594a9cd822ac4953a930f61f433cfb5d2049549abc5793a2752e3ecb5609cd7327))
(br 136
(k 7 10 0x12ab508dc54fd4ab049f874ad64e2d63a12e24d5e957eae422a813c5168d892a2e7e1831b1fc928a6c56ce4cd259eabd2ac508da6eb57488b56c45cdd5a14a36cdd8a11657ab4c51e33f12e57c9e4a24e8dad418cab4cabd2a1413dabc9fa4f251273dad572cd)
(k 7 10 0x57ae4c18ec2c495296692562bc485a9a478c18d9e21570b588c146cf18e84ce165bad457b145b93385b36531523a5c929295159e8a5252b909394b052a142af2e442d5e475728122a2e63a93129506368aadc525258ea959afd)))
(br 125
(k 7 11 0x254b908b12ead99c9446d7e4cc304e71b9eb1493a324960e0b55f97333888631ce36ed062a4e0e24d82479562fc94a22c512962b04e61ce3715049abc5694ac111b64a22c59e88d9432915e15eab8dc4494b04b94a89324e735fbf46097255845c6cc61c495285272e449cf64563646e0ec514262b04e6097a1cfc3f57211e7360c9d2705)
(k 7 11 0x7ea2a7322a3a4bf334957ed8c314e7270b912a40972cd7e8e941ccd2dc4dd256292ac11257eae60a0b72159afd3b66633430682e9172334bf3abb45ca4a07b4e95eb97496e0a72560c164e9318a19f4317262a2a73828a125457ae482881668734ab144cce6bf7e8e9444fd082b14e7270bf335fa334bf76cce16ab))))))))
(br 74
(br 139
(br 126
(br 97
(br 82
(k 6 10 0xd322c3b8f6bb0eea31468f03bb047b5d84f46d1613d1f33d46176b93f91c9a848c1535a485cb06b230432a2e023a68240445c7d2b1465d9173d889745197222d1f4f)
(k 7 12 0x8d0c14c8cf41d411729127ac1829744c8c10ea46a86520a12e4c151976fb08b2ed422e5832b82a4c6087f28c29da6519774f19e5f48d609ce5281142244812c2808a340ae42ecea2ed1a0815cc9445d3e7ea13d880d14918a8912045d93ab9678e914f519d45d9468d14e195468160cd446ce65d94628e021165daad8a33c67aec60a8d7311))
(br 93
(br 82
(k 7 10 0x6799d1b15e6796446e8699cd4ac888865456b26799c7c808cf2bc6799d5619c7f5c857cade2930ee46c9e2ac8a8ca678f88d99d9e3fa8c578ce3f94f26b510b91958359157411daa0a6af1928af1fe0e1ac3c4f65599c3c47e839433d9fe3ed3)
(br 103
(k 6 8 0xe64999423475205828326a46d7e1ce4a9e8204ca6711ba19ed72ab076c963609992c6d82a3222769354448dbb5462e4a0bed26ad)
(br 96
(k 6 11 0x15e7517305083d050557a04518a13992912ba4a0335203112a881565113e90141c4d55ad38489aa84499064253539abd728d1464984f1fce64a4814463e4061299)
(k 7 10 0xab2e450b4c5c8ed4455646d63399272b08d5cc04508a13c5263b5630d2d35588b58d1b15ad33dc542e9261e280cd51a4c88ac1457973354082367aab11f55b1496a0a9a88a4d51a1f7052369ab988a242c2a8a05423c45195e81948af28c509e220c735cd2450cf5da0fe57a0478bb5324a4f12e496a86284b9959fc788675cabd2707))))
(br 105
(k 6 10 0x41ca1404f120a9327a8f88f9ee7e44aac184f11e27f51a9405d8fa7b3f20b1520a8955853a04b912ba0aacac87ba0bc54ac523e4ec9e2948d985153f81ce36991028da954ec1)
(br 121
(k 6 8 0x1151e2a5224444a527e8b5589322480ab288a955ec51028894a398a55182366a8957ae414e4f47c3ee924d6029e9fd46252455134914b3d4ac5cc055ec1)
(br 125
(k 6 8 0x83115214cd45a4c19eab5c849a8493aad7e7318a678939bd8220327498b9334b1b3c4693249b04e6af26a1327f28a94a4d7e17e8391293202a55c892a7a8125282a4ca50575296582a3)
(k 7 9 0x15eb910ac515e6297e831725f892ae59e730ca52a0e4489941c92b3d7e0fea55c881294565354694ae913252c9582a30fe314b9286cd20a7492b3a64e20e8d8ab055e256a19ec40b3c29516c52fc5f8cd5299e44abd570b))))))
(br 130
(br 105
(k 7 11 0x75c94295562ad8a4fe7a1eceb242a53c64a1eceb29452cae36990eb236895a84f1fc893aca55ca8c45489559152951b61855cfca55cba43c4613f9265a91b6186f0d69ea04c5126b9578b93c51b2141fc58abe3678a6577071725894a256b949840cf419d72a55d83bc7c8391b3093d8a9fd462873d2049d24a95c6d4ec1)
(br 97
(br 141
(k 7 12 0x314509828d19e4690a214fe1827f5d88f1827f33e4e2ec7f629745bc9ecfc5ad6cf6284b18a8b928d120b1929b43f8e651d259e0db256088d74cd422b2b629434add206d589327f08f369328d3167b110bb468bb2648f6292b1625ccf495d84e92c295a7a5d13274a24fea5)
(k 7 11 0x13524a7f7d8c133c304a5329fc32a3696a314660880972c14451a6292d444a1972c13faec4d582494274fec118a5cc46570f176304a5111305724e9ecfe27a2764afb08913a9eb04a53f99e57265462c488ad4a518252a8c608c17d9cd1f27))
(br 81
(k 7 13 0x8dc1c222fb46d1283927222839fdd61077d9d6184f18d9fd4ab91253a471a5a1219e9d938a59fc92a7b277d89393b2514b3d7592505d529333d8d896a36e91f64ddd68dcf51ac10cf938498ff3f49c83983457d88d088c551a7f20ecf8dafc7da8633cbf93883c6c17307305f6931824491b83a647da868d88146cf1929438391b448c1494caa53f880a247da373d2fc8dc1d1abb)
(br 93
(br 96
(k 7 9 0x4f6375926e46e7a2e657111723691a14e5790f1b9ed0ca193d4085d2357241d252873d8da0c236022570b49c9ea568da986d0b193cf484a3686732b2848a9a873da2854d4357cf50227a9597495a357293)
(k 7 11 0x5d3b48da485d234edb094b63237431639591ba1c4446c36d0d5650d1b41d6250c67c6c50d6307398ab236b14182e60eb149a14759121ed0723684a26862948941d064ac893ac9591ba1c1ce6112fb3ac78a5e49e232b41d2699))
(k 7 11 0x10722c242b98388f50d0760abc3064e2fe360c1469cc60a0c3160e25b4b4545cc9d829357bec938e987889a949910b67ba55e078cad6a4595ecf0af62a0c214e9679ce36ab08f44e4a8896244423526af12711f0b9292788aad7222629cf149c94991270762847c4c6792585a0ca726a5292b578c553a4d82eb)))))
(br 118
(br 133
(k 6 9 0x3a4cd0e6b91d220ee95c849ba59aaf11583afc286a51eceb1a643cf675a2aad928ad4c63646e0ebb)
(br 125
(k 7 10 0x6794683aed3515e2fd46065a1a64a35dc8488a6b152222e451aee4a41c9fc451a9abac9ea622e4264da1cc6367aecfe20c2b57723192a39a87f2bc294fe57aec398735db3e871b25e17eab17e5195ab992864a8c294fe57aee3727)
(k 7 12 0x88aec2e5d64d5435dc945c8f68d84495e93c44e91d211e57cc53d66c6d5646d7623c55ab4a33242365ebb75851ad4bb2864c556ad14e5a9762655f1b057cc63622a712c556e969c24496962bc7f15a5aa86cf8d847ad452ae4af758f14a5231071b1e2399272b26224e5625699c451b0991c65af105999a5b29a8a3478898c6e1242428d9f1b94d0d7707)))
(br 138
(br 105
(k 6 8 0x324f115e11a64cc612f30e93051a3cca364c04176ad102b5468af2ec9358878a36a3648c107f5195f1b0ad5dbc54b07)
(br 98
(k 6 8 0x8f61c042058215e8330e36fb052aec479e2af499870703fa3d4a4f447a368b3ad4e2d4eb14a4cc44cfe228b55841a9447866a3502175e2932563c5414447144aad5ef3)
(br 133
(k 5 7 0xfb1d61cc835d85f982af49c1ce90a526274a345292653c7155b355ef3)
(br 147
(k 6 10 0x3fc6d824f52b12b49b355e2bd561fd86f312514655c44e9305862ade7010a330c61946c92ae4a1fc1fd82a319aaf2ade614a7f0c15288f1fd92a32ac5290628d9aaf2fc21586578735faee36fb)
(k 7 11 0x934cc83b0c88898aee0eeb25227f298389305998a8e22fb29a13d4ad5ecd88898a8c4c546f164bcc78888aec7488d5188d60b0e021473f20363106918c92bc46afd465253d61c6df611146aac4ad56af1f65a88b07145ab54ec911b5184f53145a568da355ec10a545946236a53fb0de735)))))
(br 102
(k 7 13 0x2952141d5ef30a375851cb45299e58e42bb0c62ed26295473f0b94694511ab99abac4f6861cc52a8e6a62c6df62e43dad42d64e4684ae669fa2d8aab13349d3f499562569eaacda8389311a62aad4aaf79c4427ab52e49fa62ab10722d1a263292e5264c556af79c2452892cfd56256a5578265764d5d7258783acfe4b51aa3102316465293350d2588aee0ef1)
(br 98
(k 6 8 0x10b1b27a1833d8d8993065abb0ab998a710aab8da4e2ac55c9d5ef30d313b277988d608bb34c48c60b4e9f0f49e4b010c92964a8883bcd42255f117983ad26af126d30a596aee0ef1)
(k 7 13 0xfb24ef317e28d922c4a54452314b435d8bb325a6f1055b4c324b1216c120e9eb4de6305d673227272ee1226afb3cc9a98479aa29a9cc839f6bb1e7278882eca39f9d6fb0559eceb93bcc95ba4146cf4093d4c8c324ea320e4eb4d9301132588ad889233ce6a64bc64ab5)))))))
(br 149
(br 126
(br 97
(br 136
(k 5 8 0x1022ea62c11764592eab1fe8d847957154592e0f6ab5da94415762eca69cd56b9)
(br 138
(k 5 10 0x4085f91f6146e0a2631b76a845851e53636a520a4d4ed5faac40846d354229d8329)
(br 135
(k 6 10 0x8d8757f957311fe9912e2ecb9988b92058212da49d4ab52cd4528bb2ad72294b92ae92ed0972ed4248c14183051fe995387b25d560ba7f0bb8d87f25d1e55d354b4106092e8f1ee9e1ec7d24ce729)
(k 7 11 0x25c2e4f65254a9124e9fa842ee52c114a2952e414a56984b60a94c7d77071564d90a2643d8c2ab2942fd4285458504baa7294fe29cb91fe8f94e5fa842fd5653cc45fc1c29a994154ec13992914b054bc5594e3fbfd771b))))
(br 105
(k 7 11 0x53c14990972260aab11e2855624af18290f46e82a52628395a25282c1c284ad94c3d2615b35414ed558894c91b1058fbc48121e25c678faad4abb20a4d50552ae41d65229e0a4a494ab51a20aa74c91b14e3a9e7354148dd054ac1)
(br 121
(k 6 10 0x1292530b13252c6d1114a1cc94a0a3c54a4fe228b55849c1455c44454f1828f122cab88a955ec523646c931267357b0446df644417ccd88a4d5eb9)
(br 73
(k 7 10 0x2fcaf26a828af31457b0653150b93051526e55972cd57c445c9825f8c11d23060b2717e41583150ab33932cd57c2c94819c5f5cd5c33bfe223fc4c8ceaf0a532942e90f6bf17e5798305858ed41422c672b4b24d8b1925ab9cd5f298392d2525585d265422ad4a8b172c10fa4cabe1ebb)
(k 7 12 0x5fa6c409fe29cfb11260cce6a334b9889074c5da44460bfc5d22532bb1165791523e7b5d83daec88b142ec9776ae4ba314bf20a9a898d0e22bb44aac4d83d982a126a88982af1073048391b98a147fa0a94c7d42995d81da88cc476c54ce3b5114c686bb29a3fe5243d1f3fe0a14e7d9334d09933a5b3188b14415117d91f76ae43ed318d876a673188899cd51119aed8aafd5673)))))
(br 130
(br 105
(br 96
(k 5 7 0xb129425d7222c8f528a524287ae526c31262e51b52aec8d87324ca56291b13a20ca67aa7)
(br 116
(k 6 8 0x55a36b125a204fa46dda3b54abb186558e220e9b28eaf2ad62b516a6183ea4a4ebc4619632d4b94ab9)
(k 7 11 0x2eae5567589394b96d045cc84f1528b52acc3296368f0939297624d255c84d976b15a824d627116a52a3d87071565894a24c24dd6a7112ab05d495e2a56287d12655c9490b0d72524810de478fec3112484818aaac3f8a72bd02b15abcc90a367894148490c6cf14485dac4a387337902b5838b575890b0c0ceab46e822ae4278aed4a99)))
(br 97
(br 93
(k 6 10 0x3147f96a154b54b57262c442e62226a889db438da1492a0e284b18d852c6d079094349cc588a649389fd0e3646c911ff112c65ae92528d9721b66a11b529fe4e2e51ac1)
(br 75
(k 6 10 0x4fc46b04a191162c840967f3153a2e49d8388b8889d0c743235830f0b93c8f34e95960c9c87a4e47e0e2c521798ff31462ae62227f111c448a22b92c5d229ca2ac4a50c646ae5832d)
(k 7 10 0x8ac7c3066a62a9c2ac9329cf68a89383c3c24cf63a62a60c9c2664a33cc15894a3a4c15c85a9625288f1ed73110b547972c1878b519eb12941ee8662a9c4c96a5888952a6e367f22a4d8183155296acf2fc889830f9a883c3c5fa9652c6c88888c6cf647c558a8b)))
(br 121
(k 7 9 0x1e28d45ad44fc46c6d56216ab1e293a4d5eb90eb4991646ceb5388591a8b252235729357b047893247c8d8a7a3e2aeb5382d4cf1b23e2967e8b55860ca4449d6f1117111e2a508b44a2a52aac969113064e3048b8a88978a4d5ec5)
(br 73
(k 7 11 0x93885c1d5ebf21e758b08fb38c1d5ec521e445d63ec7da4aeb3a55eb91214555e2e4af93837927929d25cabe162e430abc62a9dd6c108b3b52578885a2d253b5423fe220ceb142862c843d94a75c949392d62c447893662a17074c8a12c422cda2bcfb5d1632d10f33e4e0ceb18aa5aed74846abc9797e5155e7324287bfc2352d7dae582bb)
(br 137
(k 5 7 0x57ae423516bf08d4595e53b0483a4a60932c521649c2d4cf1b67892c9d7e46d2524e96c458aab)
(br 57
(k 6 10 0x29d325c97e60bec5f8c153bac15efb6088da14c15887b1e21f6422c4af968969fc31abe870728690a4e5165ac121eeb4caec242bb25a8789993c4487ba450cb9314bf3dc6e9a18b113a62aab)
(k 7 10 0x11b5aa6c4b99e33e36ab16a2d536eb23646c97bad3224e96a5c969dacf74840973572432f0b196c6d82bb16a2d5360af67c6d561565cad446d6255a143e96ae91f653b046091ba387d4091b16af12ae22991d683a7e10a74aad9e4fceb10acf5abb57743)))))))
(br 118
(br 131
(k 7 10 0x10b99afc318e6eb085a2d7e930f1568c958843d32735aa6c788f13fe5a8592545446ab49b236b13182871b4b4fe9904298c96a64feb1399254b4ff071444ea4c87167bc4166a2a188d569372949aec294b5458b126d2e1fe8d9c576c3)
(k 7 11 0x2b5925c99eeb11b66972ab090cf41fe864dc953248c3da4c31a4b4356aec30e3619f1b0cf55aec2b4b54293f46d627f17e5d986378992ad1b58a34949d633e369b88bec56899b0cbb7489b19aab13131aec3990a3a576c38dbfc32487ae4bf17222abf43d56295234caee4a2d4b90b9878ab3fe428aaedd221eab12eb912699afc2b4969ed7243cbf55aee230b))
(br 138
(br 121
(k 7 13 0x1f6cd57cc43355ea1304f12045583391619d5eab3c58a34d1b6191b60a944b4731fd1b618b569ac45395a137598d8b578b246696a64a6a2ac0e6c146abd8a0d2b569822c55ad6aeaf0afa7b4e17290c345a4e19eb57589349cc55781c51649d6acd11657b155633c334c5ababceb4fe5216ac90ab4fd164f55ec578866aac9f99e9b19aaf0b511e8b5594e116ab57b163711)
(k 7 12 0x324c515abb09b15e5a99252b15d616a589cd762ec94b150b498c9534182932c4c95696b29698d361c1c6494d3240c347ac69a90cdd828384597657d5c5d95e5599c57a3e2211f250f62b5633ad1f1119246986568b5126af62c1e521562ad7e73176445293fb0e36fb))
(br 136
(br 102
(br 121
(k 6 9 0x22cb907f4dad44ba4e8d89722e7eab038ad4fb4686d33d3220e85a64a533d16172909b4972955649d2d26af125233ca578c8467ae526af)
(k 7 11 0x1722656aeb074a65763144ca6c29cf62ed3255a367a3acab1765585d99f234da964a16aeb9abc40c58dd353f55896a0e7309699d4a935dbfc57a7e132bb2be7a15633d26af0ab568ab3fd32bb9694341c4595e8f998bf19eb9758a72ac2faec5ab3c4be62759ce36fb))
(br 98
(k 7 12 0x3ecf33c4999e62ecf378c942e53346df679d342ae362ae1e4b83d932b51330f5d8409564c94abb26e7f89fa1557330c15dc6df615f1b4fde614ebb15ef30f39faade33d1560ea619ec1fe1e3aa657608d295822fcff4caedf62ecab788ab156af0a557bc5e72d)
(k 7 11 0x8b25c25acf55972bb998b975bec265d62da9348d76f11274fd925cbcc5346088b67ccc4cbadf606367bade208b6795f330fe4dcfc9f95f277984b8ab156995dbec4d87f6195630cab4b8991323d98cc35dbfc4b86199e55c94e993bce5ab5)))
(k 7 11 0x41cff0ab0bb919feb54c94acd0a566c942ec96aae361565da6494b153509329556295762ae6a334c594c961e11b2932407348d76991924c89b3cd1ab594b344c992a0cb45d8b1264a5698918ad2d5929b192c5192d394c960ef1))))))
(br 118
(br 116
(k 6 8 0x559330b1130c24bc2d5646cab1570b69ad4919434c63629452c6c3baae164c49b7faec4493623d1b2ad6a2262aca58d9dc8da6dfec3)
(k 7 12 0x176d320a84a8c26d46fb2127fcc44d9a64fceb8487f26c5a976d37f87f1329b7d8324994d9a610ac99ac2426d864d452a6d760734cad49e936bb69bfc588cd5595e26d770b98c6c2d5437d8eb0cf8dbed37111d65d8d31365fbac28c6334c9b5d89b61c6e0a19e631fd1111b619767713788a369b19e1d693c4c88a6b3355839baea6bf7d815e69d3d5629636bb05daacf623cab75afe1725))
(br 102
(br 136
(k 7 12 0x28c3ad46bf2bc7daac7daec5d9d616a33d5e81265f67f0af79881265f69b1d62ecaf1924cad43b97e2bd36ab7d855936b51f685a0e4dabde7251d62bd9e2d485bed56b909b5a883c2c679329b57879a6d5628685c1d76e91762ade2294559765aa65f6c5)
(k 7 11 0x294c97da8c64c1c3256a2955ef312515e5abcd07408ab28c919e683abc7fa0ebb1feb54c89b0ff3da8c51afd930911b0eb9ac961e18aa50b54db260ef115621335408ff2ac8590b91a6c33e1683abc4b485a467fd360ebb4c8338ff45c2c83abd4ae9))
(br 130
(br 131
(k 7 12 0xfb1e675976618cf24c162bf162bba4894db5727f7dd0c3ec58bad7e4949fbed1b1f7435d8ff2751b61a6c758c62bc9b11557976fb4987f94a5dc6d86c523628641afdd61cc496a6831326322c45aa6935788151c831255ca4c4c96a4a442ae5f7435dc2c528a5132a3609414943183fd4b2d30a657610ba79f45197642d265890b17658c6d07255c82e9cc813fcbb1365dac56a172bb13f5dc6d86d3)
(br 125
(k 7 11 0x106619272bd26c1020d5e51d3d822757265092c9d1b6194349d8228cc15d92f46d8a771e63ccc18088d9fd271e70b5c8993058a892363fd2e3fd4628c4494a75a65763cd9e0bb529d69962a6c286635d94354e4a0c62eea6eb888bb1cc93a4d82156bb13f30686935184fd867f0e6cf18251aee36bf)
(br 146
(br 77
(k 5 9 0xd346c5abcc34d568d8b59f9ec2ad86972366991b6191b28d76a5236cf03e9cd8aeb)
(k 7 10 0x6098aeb0c149c2c9f9d642d4a294eb14aab4c8b960b4c1a6a32757234d7625a29ca34c962d3609943da1e9f982156c324e4fda6b9798609772706723ea62acbba1c3dd608f55b146992e2868f75ae4cf2ee1633ceb18267d2d470bb30546619a73f135b68ab28cbbacd0e367704cd0dd620c67a8c67b0c75a9a848bbac881b6d0e36176c13ac3057675d0e16bf))
(k 7 12 0x17262b050b00ef4361ae582d305aae4c55594d1f50918273099a699e635d844aec5db05a61765f9727b294c133d4658d6f50c7d1832d10a368429753a5bc60aee5a8927e67afc1ed6a44a6d871b04cb4d6a608295a749618c3186d35cbcc1730f49c23f3b21f43618ff4cb4c93bac2969e5a9330b6084c94ec12d44eda693b0de701))))
(br 98
(k 7 11 0x7db04648a0a9aff52c1c0c3838bb60d354a07307d1e5febb96d353210b47c945ac1d93012263246494aff8d8c91762832569a960ef10c14b49e8a596c1d7641e168da2614abb2ade241d152aa5a91b64d34529562644b97645a96aa2656a116a764cf4176c152818536bb4ccb5f711)
(br 138
(k 7 10 0x4d9a6c32ac859a66190b34d565d0fa8120e7998220ef369ac440507618839fc8b798c30fea37da164d92540443a53073cda6c919234c859a6e91fe7da8d761117d9e67f0fe51a6c839e6d3618798777dc9c3e9170b07d7fb4d82a5)
(br 150
(k 7 12 0x13747565234d4fb05db4e0eff0bb26dfe26c51d23a59235db4e0ee9404619a65d99e4798230cd383883b4c9b79ac4619a613697798a342c41e96d30a769a164d9cc799363ce169780b24839e633df641c92a0ef30998398267bece641c4dbcc5cbed0bae90b19e2e962fb4b83499e559624cbec399fe5cc1d7711)
(k 6 10 0x424f14050721278a02ab202cf26426d07799e2b113f41ccf799070f32ae7e5159f3d0ab99d35f7110619464d9a74d29a4ba0ef38487990769cf479a760219e83bcde2c9)))))))))
(br 139
(br 64
(br 98
(br 126
(br 93
(k 6 8 0x8eabca126444956538cd415431520a414cd50c1c20e0a4cb049b88312b9c912d3828536684c8ce8334d0ea5)
(k 7 11 0x673591ea512b46d863cd162944590b1510595a32c169a9c2149d9f91e14b2b0a533a748aa161e4148f12f23e6687a942963e4cd1e8791315133278934cc9ebccbe538f344cfd1647c2f88f94e8b27a9d2790b3f13d509131569aac7d915698499925d7991522aab0fb419e669a943ccd32eb267a216ab22a115306c3277da4c83b4e0a11245bcc3cd16ab24d9aaf))
(br 130
(k 7 10 0x29c41abc4e6263050620d4eeb116538c141c8388d60bec78bad5e9315e458a54543349ec4e4aeb478a52369fa2c4e99aeb4caac46e86172af4989308ca7b3941a9441a9d8241cc1043c871ba1c747d17e83912cd4caec44cbb529561134491a404b91c526af838559d6a720ebb4c89e9218ca9d82d3)
(br 128
(k 6 7 0x91a7ef30bb2bcfa48c83b0c93bcd3b250a53e8266af88afd1b150c392893a944bd571579869aee0f1d)
(k 7 10 0xcd09366abc9e9072959abb19a2aca518230d0aa79ec6c14e8b2bc5395f1b9e845cfc4fd26af66bcc11a38a4d5e2fc5d88324d5f110af49c1c4994e52b05f629420d253c8a514a8b24d9aaf27a7da9c7d8af4467a11657bec4595f1166aade7152328a875a3e4a335e62ecb6c5446d8624d5e5dc960ef1))))
(br 102
(br 92
(k 7 9 0xbb0fd5dabc6797675962444e91254d5f6fd24644bcd5e931f62bde64944991f113a424c8f9ebf59e093a3e4b050f34991a4f51f1175aac194bf7d909919094151224b0575876a850583832bec8941dfaa3)
(br 116
(k 5 8 0xab28c285fa112fd14b0751a2619ea124e164544e5358591e42d1344a95e6af)
(br 146
(k 7 11 0x2ec0debb4c90b3f4859faf349abc7599e7ea8c20b2b41c9d5796210567aac3ba0ea35a824d5e3c576415469912746e0a41de29d5f9c441ccf1f6b15185290b1fd16f31fa33cca3f60ea35788dbec8d8ed46df6a35f915146cf0f33f6b667a16af19e33df685afd564ac1467f1c5dafb0bf4c947051330b24685c1c52bf576a1)
(k 6 11 0x82905455f6a30679c45199e5d98c93c55f71b0af2ae2af308b578759438dc15155188a9c577070a5798a37d95626f1541ca55dbf48a89984864bccbb7e90745489a3679c24558a55dbf5433d))))
(br 118
(br 92
(k 7 10 0x11a33dfaaf0fb3f883c2d5e9313924c469ed5eeb19e5a8e623dd61d26710b469ec75a3d5eab08296a92a84a5084d1525509c60e09382abc55b3c21ccea57eaec4e52782927a29fa2250722292bacea112fb5a91149443c648890e7f0fb2971b43bf54aa3)
(k 7 11 0x5594669883a8c51b4d42b50eb24b075187da8d6a0a192a647d9190fb2575a3c3ed07509073f512a357b243a55e0934cabdf627e8b1d2af5584499e4ce0f1308c9c5259f925939258abed46bf067a0d4a41ca314634c7b28cfaa58c87da8c19e631fdf71b14afd07b1cc7fa490507ba2a133d4188485fc54fb4938c1c24c7348d3241ceb33d46242a89cd0a0bf7da0e7115f0b3f4fa20d2352c9542bb))
(br 126
(br 92
(k 7 10 0x67aaca70f2af0bb808799a7379e8d31cdd335057bed2633c3ed9eaf558ab69850c1cc15dc1434d4e1b4d35594623682a8e0e0e636a66ab67a14558fe18226e6b42a9c1ac14c6b8ca1d0aab69858d0642da7051063050769a1d760fe47d8c224fe46d1f370bb3384f2ec7f328d330a1d46a5)
(br 93
(k 6 11 0x8ca8c4f5018aa0e47c7f51846d46b1c542bc9a41c1e0aa120a538c310e8319ea38082c739419a7051a68719ea33e89ca0d421198293721e7a830871be7a53b4c6795133c7f80a8d12a5)
(k 7 10 0x69cf44487da251aa304659ea74e89d454455a6a720e23a873262aa3508d3274809427904e9f64a23e02a308329da68d939504418cb35b188b20cb6e952b0c3ce321f5d20e98d919699cd4e325371f719276e911224b1b0fefb399191f72593a754614e51c644790620ca76988aa2c8f20ca761ba54ac1)))
(br 130
(br 78
(k 6 9 0xa326483c0444ceb51b3c23224f1319e839ea2546464d353b049f87498293938838d9273ec838e96092567c6d46bf)
(br 70
(k 7 11 0x2bdd2ab24e8d9d6a313751883b4e02b511641d5e2ae3614550bec15ccf50c6d46bf0835290120d4246501889010c639a850a2d44ddd71940411941d06672291b9ba8546bb10642869cfca52568ca7aeb88833d5eab14ad37488d88da853b9caee0eb911b4dd4611238abc328e2a38c8d309bcf636a37481153d49abd72c1)
(k 7 10 0xa309ea0dd65191b74b04759561d71911b8e9fd46b90a123a893f8368fb392862663a55418b9224449fd46bb14e27a895d8852ac83912bb27a21cfaa35cb4c9e8fa44ca77584751eb9558a1112995d90117f250b92ecf4939f54640451ae5a6b5)))
(br 90
(k 7 11 0x1071e71d2e42e5e61a6a711b7da0e17de669a862b3d17623d861f49ca2283a35460fec31928d79855bcc2251a3ea8da61272951551b0c2b73350cbf51aec45586455a6f31764fda7078ec04519e685a2218683a844ea3a7178885aac528bf4caec87a4ec308b2ad5ef328614a67d2d3f9a91d1f49d93a8e0325)
(k 6 9 0x5d8bb1d280b0cfe2ee1605da860f3d10761ba5a60a37d9e73d14628d870118241c519170161ba51a2acd307f80a8c46cd33cdd2c1202bb20e49c93a64518fee980b0e3aa5)))))))
(br 98
(br 120
(k 7 12 0x2b45084e912fd55857c1d2705113569862b489a2557110899ee2252c2bd9b117988295abb126af83a341122ea26f35782362af353889abcd33ad5ac91335d9052ada625692c158644c9f8be3fb0c7ea2289b4cf624aa70cd99a26ab0fd446661ad054861ec3478ab26675a4d13125524a797a26d35687ea021ac6d1a54f2f3345265e80a26c911f7ed64a5cd466c45e6a5)
(br 85
(k 7 12 0xa15291a7dbcc448eb46d424854a505254e47585f4989c974cd1854b491264951f52c853305047642a54c8a5a728ea94194795291d4d452e6b2f46c55e70120211305266b245489498a085d0ba791869236a84978f323e970152bf487a3669a26809fa46c2946da9ac73f7d82fa34a544c4c66611a719fb35e711)
(br 78
(k 5 6 0x34d82405e6a52fc41d015a823d23051079cc054ac3)
(k 7 11 0x405054442957669bf424cc35d9a675cbc266a5a94eb53bcc9f97618256a4e2a23511838af3343249799a8d5794f15798c929c64ab4a10c15da65fb2920a2bc41a9df6444285830522299106a55d8889924454aaf7982fd35829faa109982925525faa561c6c2960a29475a2a44c88942cd52abde64444c992a10a6a3b0125efd99892c150187a95868f))))
(br 86
(br 100
(k 7 11 0x28c612140e2a398c55d7091394554b4bc4558252a8da6fd11b668eb7689318252a8dfa19c9aa8e2afb24a11f3566a120a732b044cc9e47a9427d2c85335fa4c4a49255794f1b13f53e6234d0b92ca62af31e61494954a4ac52c962af37e827cbd1314a3fa8da6f1)
(k 7 12 0x29cf38891176aac222712650b558f11fa85a64465f6798f385851c6cf37e9e2a557b3424cf344c7ea2a0d346e6efd9aa8d1a1a71121669c540309fe4b1b1a6a59115062b3751bf54ac10455fa8d518a5c24f189849bf499bb61644c3f5154967e937dafc7e8f13f622768a5232f122a6094afd22276c1e6642c266a5668ab5fbf4a9bec838cd20ebf95bc5263f45294b83bc5a6bb))
(br 90
(br 105
(k 6 7 0x14aa110780a743b542bb2524e8652029d253153fa8c2760a51880b24a579a9c405e61d3050da9ec4451bb512ab)
(k 7 13 0x296969c99a788c97d8a5324ed8da8c74a022031d19252c95e2c31924fc9e788c92959af30bf808c3186bf74a343a63646df6495053ac50a0228501b1bed464066618252a8cab109444c144bae26494e911211aa3295d24953d295430522611b1513a47b0667016187110164a9ca1186529928979cd4829da20eed988a118c75c4e4a41e0274892915495d280abde70b))
(br 82
(br 93
(k 6 9 0x11930e0ac12c69991969bf4809a64062221e6693734e5ea10d382a25faab26a20e16097d24baa1106897ec6c6988934d3219b19186285a72512f99c05faf1)
(br 97
(k 7 10 0x8d34e2af32321d28d20ed38abc43cc78cbc8f9983cce9788a355a362b011d24f5122266a236e946a320e9789f478a25a7051393c50620c30d24f1115609e3253e81951f4b0fa57d1f3380899a3c3062a42c6cae8daa48f233d0647bc5d23c50f46cd332542fd)
(k 7 10 0x3cd1ee90f347a3678a24898fd42c7f79a847891e5190b335e611e7892566bcc44a8dfac920a3ce6a3a501468f3029e726575c1632236227053a51eaf85829e0a9d698d323c1a64f23d4653d2c3a63647c55fac1)))
(br 102
(k 7 11 0x1273f09aba6671b5582751b0716352e8afb0a133cc9265fa33d1b1b51afc2fce92253219e46d0b3f5daab10b1bced92a644ae367da26564ed0f138cd5464d5e68d1fa11b1579b2542af0f12253233c8d41c58c83ccd1a1c526fd08941e0a19f5392a6542bb)
(br 78
(k 6 9 0x24ac94d426b1b34c9f0551b045589aa3c5091267aae0ac3083bf5863f467a161d2cf7ec6d563ec8dc144948524af18d8937dbf546bf)
(br 118
(k 6 8 0x11b073f452d3f7ebec8aa9699c2c679320bfa4c55fa4c482d240e6bf4690b3383aec5189914244a8d5ec9)
(k 7 12 0x11b2363c60ebb20e8d92628d1b9ab0c46c46e6a83518eb4d428ed6498c39acdd1b50b0430c991868db25422bc2fe0274819337ae9019a99546c117e28c85afc20f4920e0abbb58bb23a83a0a4762abf49905176c32364dd49406c629280c5666bf27a26f0132b066a26ac113780a7b1564a851afd)))))))))
(br 98
(br 130
(k 7 11 0x1835324c8f899444b724b0795b0c304a59582754a993063e2d4929e2a9a960ed311e6092b5b96315e4054b5383bac3d94a758eb2951e20c5f95e935b8a508f52d4d8215e9314ad316a5794b5383c2c60919495060eb66a643063e4649b92a96a6444b72650702eaec618fa95871b20e23649a95822ad2d2741cd1b5d97e126bf55b3532fb)
(k 7 10 0x2945299283817512ab12d535564fc4ba0eb566a646093255a9622fb04958689a951e889133aca55b8b69139ea051109330cd392869a671189a960ef109aa752d0f34d5285093a96d353213a47c9475add923052f21689c1e3b01))
(br 90
(br 128
(k 7 10 0x4943cd9e1e73d09760cb54b352263fda67da1697887b4cfb13a3e9370b928478fa25c73449372d455e6c9125304a37d9078590733de61e73f13ac1296a9c1da7050b734e2685a5e44c69c2e0e4553f33c9fc1de71d)
(br 116
(k 7 10 0x89bfd070fb153341d4fa1a59a25c9b6185d3355711044d6e44e230709b6189b5dbfe5a16f07444ff42d9a991e63c478bce2a13589bfd0b22285bcd9aa510f698c326b318d8ab89895a66bb2669bb0c61c4dfe34d2b08f5597f4ccc4132776997f4944e16ed)
(br 80
(k 6 9 0x4251541c83b4c858f324a79bee6acf10942d9a8ea647f9e678a9479899295363ce1642ca314a67bccc392c1469867cd49b26a85cc636ed)
(k 7 12 0x4242de66958a78dbfd0719276a2229d119abec3c51d838a788a12f30a58a9117f8ff76b4c9a915133075b9a71326a2271d7f83fc8dc4d6f1d4d5e21362166b1b1868989944da6ff11b9abec34e9a8dc2ddb311e23c66a19efb3cc559e34d0997d9e6cd8884ba3cf11e26d0e64bcb43ed4679883a8ccf6195969a744ca165594679b360a2dc85911799e2a5097445e678b243cd6e14a9d69c14fb25))))
(br 82
(br 91
(k 7 12 0x42e4a9cbb434e4a335063cd4f05047bcc9dbfe2a494146ca9cbfdda20458d2baea6e5398469c960a7d0f38aa0a236f17690b3fd9a156ff414f35388e89dbfcfb151e67f9e2cd1fe88bb626890895588319b138393344c20d76ed1338585189b35fe30cd344de23c4194ba3ec54888a278b35e6e90f34ce9a1ff3344cf33e90b3ce0a44c2adfe79cce3b01)
(br 96
(k 6 9 0xfb186ff3cc8d8da4ec148087dc042ecdaa18285d1f6799f62a7f0415071b10689a3d5e23ae94950111d7fa84835dc2c21679c1dd23cc464faff8a88329e0ad3)
(br 97
(k 7 10 0x3bba47d1e682a02891fe23e02799013ccba3fcf33e8f346e0a1398dc1420d138dbfddb1924a8391b7f91b237192568dc960a4542763292c15e611b8ec1c9591b76bfdd228ce943cf380a6c227154160e7990511179a0ef192888bfc78c1cf33b479c151241cf35087993f889138ec1dd2d3)
(k 7 10 0x3ec44bcc156a311250a3df719089a648d956f350c2c232cd7d9e623e16c920a3ed33838ff74883a84fb0998da0cfe265073a419a894c8ed74c6d361fee940417d017fa4c7f9053b63624b053b5014c91d3344c636ed74a0e1624a9910b4cdfe78c1c879e24451d83ba5a6bb))))
(br 102
(br 80
(k 7 12 0x1e620aa31259a92582bcd02414f344cfb20b1912b79c2d56146fb24a8abcd9242492c1c4ad07799f70509b41e4b0b4cabc849fe19ea382882c1dd6293053b4c9264416a699c95f623692b2499898eb1daab3a51b41e16bf20a4159e46d0b3fdd22060e0fb41d37051d276a0a2beed92c2d32bb)
(k 6 8 0x748eb1058db3d46bf0f341512414f39f9293cd0583851a4b0575adc8890b7691178885abc839d6b782885abc9e879c26aab7415122ec9b17657c2caa9120f342eaa7583addd299))
(k 7 12 0x7d1d21f689a16bf098c2d3226d9ebb0e23a51b8c936c342a8414719495860fb44e32a3217253a57e1c5253a4891ff3f10a788a39ccf192bad6e28d07232cf1f6758ab30e3620e67c6c239e2eb51afc34cfb24a9aa326993d462131953b0420e41e36759f54620e304eb25634e9707ac94b849c4519027d92879cec69c2ceb80ade0a9d)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [107] [89] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
