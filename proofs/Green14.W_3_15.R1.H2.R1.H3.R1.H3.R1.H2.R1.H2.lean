import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2`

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

def rootR118 : Nat := 0xc01000000000000000000000000000
def rootB118 : Nat := 0x20000000000000000000000003fe800000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 108 ∨ x.val = 118 ∨ x.val ∈ ([119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 < x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 105
(br 122
(br 121
(br 132
(k 8 12 0x12e25e933992155ab4538af65890a940fb2b5183da3e42cf56b1c5088da4e7b4a83d91a875789733d5ac90ab569428d8a59e93133c67ab48da8e94a96420a09332750c5427e4e7b13e2be9b924ce2854ea525d2abb0a143893a0449e82aba68a71332111997a42a15292b142a0c9c46d422c2a110e8f06bb0a9d032f8a825e8135a9c409272ee428f1534092f1772121e6ea167ad452855c9d3649d1b538569429f08131a9c26ea54d8992941f6f281539ae5e4bd0f1366394b55c9c529424d52f53c6d0e22b1b1368d98e55c9d4615a50b3c5a91b50a7ca18d650aac568fabb18e43a8e06b22d96c797a9642c1)
(k 9 15 0x90a844394a9b12156b1c2d53d93893a7a9ba953190b2c52a4e6892711e29662175433790aec2545da8696978a086d2be9a951972f0a51ecaba38d66784ba55774b938a52b432d4a294cf56b1c286465289367ad40ff3b528a5284ad67aee431915e4e42864e25ea143c65215a89b284a6a62950b2cc52a262953467b275d9311467713687608a6aaca914d8ca953113155b4429632ad63c6c25e4ad04b3c855a143212549715a509314a94946643275d9211372f14212655d9e825051f90c9c4794150a1d6a28c93a7c5063e9715649d3ecb14a2f9474582966287b3a6ca093150642a160854a545052a1f642ad63c545d8c727abb948d1254c91564f9591f54ec10d14c89f4aaee622625392eab11b53956c12d63e0a55d88729d6b3d18e5acbe3a1829713160a9c29d6a608a92b58f2f0a1103394bd6a4c4509365399f2f60a1ca0976282875a94163a562a2b63e9dc7f03fb54fa9713a3554a0d64a91e8d5485251a574f2a512b47a86cf56b1c23e7624e5599ead286821433113ea59baec3593d3e88b21e860f66aaac658874da943ea9cca2aca713731d9653a945593ead3c84f88f9e556ada08cf21c7b1574126e3fd37a08aba1a7c086791ad4ad550b046788e304cf2b96723ca147d4e12f506cea19ac8f26ea143ad64303142638479856a18515608c90815ac549a8812869b190ab5a87b2ad762ad8f4118e5da4a2acc78ad652a29425556c91a252aec40aa2a08a78ead41ad4e295a2c19e92314f3b0a54dcdc9193b4fd531b12a49d5a5391eab0ee4795e2ae2a13f3729d4abb0895495a08f3dd1d3b52b1c538c7528a1136509ec16a791b53650d055614355c9d3e24ea76ab06430f))
(br 103
(br 96
(k 8 13 0xf2979433109f5388f9e433a868920c5052f50cf28f568ab3fc4394ad550c8481897958ad18f2b9786b2a6a32fc1f5023dd5628d8e3dd1f4d18f2f9392128c408a72b49a1ad4a28d1f2f8fc244bd4a20c9f07d7ccad4e1027d2144fad57e2424adf28f14aab176ff5085f8f34917e594855b150f993a3ea995703690351aadac4e90b3947e6a2ec2adee5fd553947d219d84da7cc913b524f6ad97826e5ec90a7459369f91c343d94623d76283275583dec28f0451650a0aea13a8daab1474e92755be64a4b45aa3c192a740d1426d930d978a512b93a8c3a836d0522ab1229688390a9dab13)
(k 9 14 0x8593c4c25a7ba462681acc243030bb1350aec244a12fcbb326060f950922b312950aee2626e94a8444d3aa986727c9132652b3109a9a6eb597a6421a9cccd1f48c92c4d661ee2729b93a757e4ad1d21a19c877fce56aa323222725136aacbc2362b432c8899648ca563e19329266519297bce4498c73d9372f8690925ea1c4c4a5ee93a270da887fafc23e87132524793b6388f12ac78191f28cbf0bf3dd0dfe49492ca4ff899868212a9783db1c2ad66f78ec0c49c77a182967b2ae4af759c4c63c25220f749c3dcd653134545d9273dcf61ed1d49ea23ec34818ab276272513a9a84ee327b26e1b2f5084796a23cc7a0c0c3d9364651e1ec8d2d63eff2770d0ab1ec4495741898224e65598f4181c9423c7327695b1e122fcb331e0624c9d9ec9b86cbc1ec5da3c9d0eeab0f61e556c78187b11ebb0eeab898bb1575f48e1b4390ab424606484122f78e88d25c9da3e4303266a88ab26c25c9b2acf246cee430d5689d2264cc91c0d3e44d0310e40d173b2269b8ea841667649c5064e4ee42ff44cf6ad5f8a128e29e5a51e4313090a94475479da84ce242a524222c7b8ea850e4745293b2163c0d66d5))
(br 85
(br 96
(k 9 17 0x11b20624f4387d1c4264e8d850c861f3b1ee98a87230ee86946245ee2450d21f3d246f72bd4c40925484f210e7323e6f23ea19dc8a20721454518a3a588f819ef1f11ea1c3ca1c4ebe19224f5750e1e8910f3ca94519153cab48a95750e2650e1e8519651913146873dd1e75a494323d210f78f8892864f0925a7fc4c496d6ab8f721d1e1a287a1c3cda121a19438fc248a83bd0c9ca8e8f8f8479d643030f7486d6ab8874853b47887a1c3c4d95a142f7b594747856c84294ad21489c2c952dab87f11250a1c8fa1c4caf4123e26cf78789cbde4e31c87a1c8fa1ef7149868ad43cbb9085743847c249cc35ef279d887a1c21e1f2d918a323e7711f2ee962b4bb90c9dfe12d50e4f0922a1454390c0c93879246f74d8a14f450c9d0f0f27a49d0e49d1e24aa126cef13a39ec86a1e504ff1ccaca867990865cdd27090d1e1e93d0c3b9ff1b48d0e25c8fc9d464250d24aacc0dee9f27aa6a72a19278485dc9c4fc8c51cae2a1dc32539aca1c9ca4ea34863612342cf416536479662ed2750c861e5048725d270a55d92264a9e26f90d6439ee2561753ea1908a39d41ee8f29e829110349e4a1b65ac98992324e49cf798a721ef3150b24a8864c6d279893b9ca461a1b53921443acc10b41899ee1dd2790a861ed5)
(k 9 15 0x91344b52b2488c72454631c917b91f43c9dc3423ca223d1a51c55232ce4213f272428995c4864644871247212ec4ab24be770915052a518b3454a08f2a590b1e86ad01a315296870f0ad2f8a752c0c9d8478f7478a95f7cc4d76121a18953dd2181a2aad6392315b030915992d919f31364c940f9549324e53d42c3c4c8e2598851c54f1d099908b329d0226c5f38a7c8aaa248e42ad5a88f0af4a95a3e47b4f51347c9c21542569dc8a8917c83ca648552a9d76036a7d2b2724e4c95aa71525364e3e531254b32850a87648c91522254b3d19295272489a2a329a8a8a34887923642ad63c6c47636246762433b56890a94505229521a4a8a57ba42ad2ce06244a689152a54a09ee90ab4b38783e5394c5223dd4327093a1d42244a5a56631b07cd44e23e4918a77ca55221dc873dd430f10d4d90e12e59a47294a9237bc0c539f2a087321c3aaa4af11e43a154224ef948c4d92d51213464650c325f2a98579dc6c24c579dc9e123e43266212a48be6735f10e63cec4388742a2a12ead90c8c6a93e35864cf456c85272786891c841a28791c543462a27c6b24e1a2b64248d218ec9c474ad3b8c9438f9244ad15b1d63c6dfe13e4790e571fe919239093748d0e7f1210974ccf63a3552212e95649ac2562a1649f166ad90d1e062632b139536770d2424765693c0deecb))
(br 127
(k 9 15 0x45662476429b0a13a8b510e4da863a1431d2b64dc553ebf08b2729b5a845533395fa8c21d1e0954994664aa58e3e447a4c439329f2627cb248e8872653ea10c91f8c9289211f25192b3113ea14c8c923c4fa850e9b5a89b2844f9327ca3c7c89f26662950d19e89ea7c8f4ac9d771b07b25e1a8c846aec286932cafcc78a8c7488bb12f8a9153dafc8a8c98dc654244c9da5f190f69cc7424c24cb2509ed7e6397715a089dad41ed2ebb2529f16a9913b2657e63cbc63c6e42ad050c8d364652e1e5132b48d8f989a855e0f2c92548ea328fa1a2964248441993194aaa48ea3203b11d3f9d9ec9da9642ad6391d46451c853101f647214c63a9910d4653e48c7b2064d49b99a5e3aa11162668b4b84654327247213dab57ed52464c852c8452c549e848b54c9a5c9c4e642294998a8d514b4d23a9993c8c6a8751f2911f29f4c91d15d4a1128764c6d5e13e1f31b4ab249b89f93a649e92a90a95761464a907392ec43c744851e10b1d43a944c5f2242f94188dcc47ca3a47c857699086a1d364c532c95a84993315059436528ca44253670bfaa985a19d4499462b4114a48d3e49d262bd490ce514687731c9d9334914a8acdcfa13e49c8e1b2156b2c196a33a9223e5215d808750a731b48a8daa46c2ee272d051d255a5dc5425d2728d5a5dc854a1324350e9b2843da72ad6482feb65d9971525e48d335fc351b236196a328650afe2a236a1909d48d8bf8a8b5286429928e5ac50d6c52a6c52b2e2a50c4ec8c4dcce1a24ea18da1d3ec1)
(br 79
(k 9 12 0x19660cac9ba5224f334ad830907bb051e3047b2ee863044c90e6087349d7e2fe667b6ac3c16721658873dd21608b3142c16ac0c295765a88dc0d0f6088daccb511547a36bb17640a1a81b2d2a4ac4e51557c6c4259727518d532cc11830309b608d53dc3d7e2fc4364ec11832b7bd4c16650ad496b06362d4478e6ad11ea1b04cb09ba656a26f5f60cac5a98210e8549d931b848b52ccc115a5a86321d835b15a60b2c608c149cc63a842ad49cb050f1b868d532c5095a4cad465afc4da3621d96b30b54793a26cce4dd2721cf7a197e2fc43a6cb36ab06072f050c6d6a5f9964bcbf1668146d823547b8f76aab4568a18dad435536bf0ce26d7e6ab04242d55697e51c2ba1d66cb8183d87b60a744a9ee608a69327b5fb5416a60a1e7a29f3d90c6e1e25e50a42ad12a2857ed50bf4d850c9c8b3189d43b04568ad28c875a89398c4ea1d831b0b34e894c855a18c8760b2e1b23)
(br 73
(k 8 12 0x2951e4390f4352b1b1ee4352a294f990b5447850a3e3665aec4849547885438a53e485538873dca6c9c3de627cc3596b511e9394e25cb521acb9091d434b521acb7bab421a7b568ad40c285f23dc3daa1275a95b0d65afc568a312f216584853650a6486a8c7b94346e42ad0ad86b2d6a146435966ac7429c49cf6a16ac3c50d16434f62c26965ab57f23236a68d18a88db243aa3b212461a0a186bdc42448c352ecb56820699206d550c744b90d93ab57e14e4dc34479ee53cac4c91b5393626d1e24e7bb2cb228c9950c741cc9b4793265b24484a18aab56b2f)
(k 9 14 0xa32b4cb22a8793a29e36c10a36083aa6d7e599962272f4e8b3206cb948a32cc60a9e36990974355a264ad5f84bacd0d11b53c3d82d50af658976084ea36c10ad26d1394afd320979092186ab459b04508a18e92712150bdd5a24ead86857a643dce642a4ea187afdaa12a3550d4bab4b327a2b493b5626af648b328e46d5ac108aa1275a3a3a23e4ee330923aa4c0d5ac716611e75166916097e9901ce5229a94a84c186a5c44d2e8f141a690d60b1d5a19c47bdc26e9a94899a5676c759b265e7b0a56086135566212518d553b04b34888d8a760c342cc914cc0e7226c9b9aabf09b28636b511b4293240daab38e86ac4d0d07c92cdb1b13647aa4538f930536b512d46c4b89896a7f1346e7ab3648c73244351e214c919242a6d6a2143db25671b1318d90344d0f5f897a072926653c6d669912724ec94356acb12784a2614ef92463611ea7236a12ce1e44c938838dc244dc3d4a26c4be262669b4f636b311e49e1a8da9d92c11212430d4d9694792144d0f1224b5922731b49e1a49e1ea76090f1278e8c124e7b87a857e4f429721a3a3a11ba5b0485142a964c4c92a428e8a93da7a51c970318e264a99e93d4594729cc725c3d66d59d88e9a281b2c26e1ec123613681ce51b338a732cb34884d98259c6e1e9913d5982ce071b4c90d2bc86acd961ee8d84d9f61ab3093cbe1a3e636a760b264687)))))))
(br 127
(br 86
(br 144
(br 82
(k 7 12 0x2392ef30512c5e749464fa06379d248ac654245c8bbcd2f7daec25c9e0973aa8434a36c212e479467524e519f447c8f1f49228a344591f4b93e79a4b0449d175193749c33a2f1f06781d1ca395cf20a33e9126708d8f9f6508579d9cc31a0c9d89393d427b57b2c3d936458cb26d4728f3d27b193e87b2ac97d2d3b14645956890ab399164ecf6cb8f91b3cc33d85f6c7)
(k 9 16 0x8b4ed1b09bc553249c79cdd9ebb25e2ecb5799961d41ed7e65b5479c56928c91b35626a10cf558a087746aac524f29f608ad9ec8b2ad8e18eab65c7c8985651aab1829f3569629b2f91849cbcaba4e4252e5158e8d18eacb56770d097455320aec14f88925c504cb9bc552624c12655469249aa6ea09d46388fabced9efb24649e2a23582678c914586943230ea289325d9971513e46b04ce19647543230516a9971533c388f22c47946b04ee1828d2643c8feab1aa4a46a9e61a7d84cd35150553cb563e7b0953d932475413a8a3469aa21ad53cb3d8e11a3cb04284f64ed1a3ab3cc92765588ad65e6b121a47e8a33e3ad54ba6c1e45d9d4a18a89908fa2a5565a349307919d969f4486ab244caed2e47c650973cb54638932362f6705564a6a31c3cd148fa1b596acec6390d6488f47d0d6a9d4a2a2a5250d5151d6aa84f6af0c147889a5cc1455f627e3e15e8d33c5d84699ebb9ba3c26c8ab2d1a0ce5492f45355921e660a6d6b1f26a12e6099e8d0eac9a28799968d8a849a24c1126cf5abeec226c9724c8f1924f88f27e9dbed26af22a4ecf33559e27cd50eafb23e9a838c86aa724fd975f22b29095b29622d5262ba976acec998b54f8b5498752d49511e4bb55934d1363d9152d67224c7b26daacf869a42fc65a4c3cc5156e4660ac4608a21e69b27e92c903ca6d8228c9b58897499942b67da5d764f92f25f49649d68a57c46c5c990cb498cb4fd3427e9a4ccbc4c863d7d628cbce2a24ca3126cb22c31d1631d365109b63843435971514b49d5e4fd9644d7e146631473f639ec3c97e1d46f0f25727e7b63a5daa7d))
(br 140
(k 8 15 0x1a497c2433cab4492a5287d549373251e1aa4994acb14abb12a51b3c89b24bf3a8c72fcab1155fa4c3c94625c935fb3c2c98ea528d042271d558955e88dcd495678bd18e5ea8c5d95e9552a441f53e5549bd254a6a8a513e5d9788db262624ccf5183ea7ccf0fa935fa843c92a255261e49523c91475561fa9722697c557a22a9552b445591b23b2791820e766904292b7520e76914b817e7a9bbcc63ced4a1c455cde2ab1)
(br 132
(k 8 15 0x29412727127378a9274dd4acb09523ea352b1c51b3c679438aafcc912a4491f4b8bf6785197f3317f374be2a711561e4a3156954b827655cf6829528d4a28d9e9111524ecba4a1a0bb52d244f9930d979460e693264cf5fa844f83dccc4a533aac7c49d29a188b1ee670d14b11aa0c56669784f8ef4b32e4f495189d9ec8ba529f5fb0486a3e0972163f4521b356091f46cf312b3d18e939277989f32e2f4952893d0d2f143a4a1a710a54595697cde2ab1)
(k 9 15 0x15667c4c17ec18b81dd56c1182cf89d24489a225d62162688912c4d12567b23122cf8bce4a292f35464b0460a46b13e8609631f1825f87d58c8e062accf354a317667afc5197e3265ec1123304fab19392f33c5ea44c115560ac43d8c1318b15dc5c4a93f518b3a8cbf6093f0ab0f73baab0563279cc3443546435622c5a244cbf0bb5fc9c5fbf489b444b9279182ec7b79c9d4ab1a482fd26588a32c5e626e649dcc755c8c428636a850afd133a95679a5c2ae7a89a94292c751a2625cbb5fb3e831d0aac7cfbac95917aa34d825eaa9519e5ea8cd217a2ce6986a8cbf6088d26e46c345597b55588952aab1688938aecb08b469434fb043db4425ce31314214a8d60a8c608a69ec93893265174314b8ba4e27c939bb2d42bf22e9393349c31e8aaf9f4e21767d3543e94acb14a4995657c46a9517439bac6920a51f692a30c752a54bf28e095a68952c5e667d54a68b179d264e2c42927d51b3cab638bc32d7e97cde83152aa13e97d548d8a95522b2f27caa455553491d2548ed55150456aa95a68959ba9423b150f2a5a4946823ed1f12a594dc4b99e7105594a67a566f610f2518bd2949c8691ee36cf4ad54475564bd7b0d4881ed156599e52d244fc348a94b2f0e25554564c4ca324ea2a3a8a87b4f95ebf50897af418f1b5197e1dd352f6275522a8991f0574fd0d2f2fd133992f28d1352d249793e468d248c35820cb52a2e1eca6a9636286694bd4125e658aa5425d761dc9760c4da329))))
(br 104
(k 9 14 0x4daa48aaf4207558e8215429b2aa989f62abf081d563a2aa554ae9b272989f62abb07c91eaf9c84c5f27914b194f84c90b3102869b314abe48a9153e50a232952aa8c9c51f2727a2548598c5d762c4589562555e106b1aa9315563a9963c6c47532475562543ec748da0d620758a87b26e3a9904da97154f88b10e7b0673aa6e3aa10851064f9f62a4563a2727b8bac57e11946e62832328a8bf0ceb19cabc48aac1e62a4c63646e329f5e93114d98c6c0ce8d7cc7425663191134c87d58889a64bd0e2b1338bf0ceb19bc549b858cde2a17b2f4ee321c6269708ca54d625d153e9334dc4b8f648cd543175dbf42963212a52c843294b1d10a273314a94b195891b06b4ac651d5591b12f171274f885162fd4b91b52c657a4851d22e7b0b1328b14289f1211b6321b417d3f578d99d174acc44a87d8b8a12c63a2f4952c632975dbcc4851d4e921528914a91d07d8a90a9f5f94b2747ca5452cea4e8f94552a9f04abe636909558e81e52a9f079a587b5f9d62a990958da2a27d1d90a955e12a8ac84bf11b7c85f9d47d8a88bbe5154aa7c3d9f20af7da971715e4fc9c5793e2fcaf378aa65764641b4cb1d04da347e9f4aa45c465e65d9b52a4650b311264a87d2548ba153e2ba9ea8b21465e627481a2c4e95e658ec8c8b93510b318dbe4b091942a94284794f8bb4e526142952924e5f27d4c9562544c94b1d0f251cda8312a15d0a52a7d0f1558b2c11e0ae854d83dc54fabb508bf0f31b13a2eceb210875082536d10f3150afd0a1e57b154f91723731282a4a63150ca8aa1c25c4392f3548977131413a82eccb311e65546c855610e89ca44bd27438554c2a14fc540d69726ca179c854ac1)
(br 80
(br 95
(k 8 14 0x21c90c4c21c33a6c8226cfb15087448f61f59f190b58487d4c62a1ec4287b3ecea7310e252852ba6d8222c428f74b02b99e2a9b7e84d84d3d887a19433e89918e63151311f6670d087988fb190f7176a8458753c96d42a1c498ae7d65a7c2d48522a429f498a6d321d4850f625d2643d6c264ca42833a7cea9b7e893a667b12e6788733d1633d234cc8cc9cf75b0f62b90e4b99e9b6a8854552709393c8c43c0d971d1152b9153e8991154350a9f6092f0cf3726f1d46422d323dc4c3dc5dfa4ec8a983370852666260893a6c9c9d9154c4fa1154c5327b57c5d96bb)
(br 93
(k 8 13 0x7993f1707b3cd4a3cd9e0eacb3049909598a2af34f99c4b92132c45562f33f44792f2fa492f24297b061a10a6089544dfa7f1fa97a79210ae32d2f8acdc1ed5e4dca3a6f215299c4be2a898f390a5c3f4c1162f33f8fd162f34b8fd3cccb57c5ec26501968d93e629914ac19088a9c412798a926d8aa65628983e63b491324fcc50d0a5659e6454a54c8a560c844cc4c7e846cdb154c931455e6b1338573f458bcd2e9b0859389524c4aa7cb10ea8ba5229b4b4855ea5658a522e3e84ba4c4ba965e7904fd346b2109f1ec8e3383db24a53689f57a548a8f63890ab17984ba9452c4c4bd3b4dd4ab10a533a2e2c49f4ba55fb19)
(k 9 14 0x3cc674d94714a40daa42c74848858ea3222e2af343909475150792154b191aa19d4a9b4f8909ec4769290a94525e7151215282950ef38ad84355621aa8aac4ae9b25a98a1213ea5908f32429f8aa246a94a8a89f29449d4ad59087b2c44aa7c20ec220c9fa6a948aa6221c3ca7c8352b56971957b2c5047e996f93a84c5f287428871dccf4a8659fb451fa44eaa7521a1ee322627b3e6263e421c77a59524664e7b2324da5e42d5578af32c65a5498a32851274c536121a583ccef3f939ed5e4649b4bb5562c914a438874659644d0d465aa1f25888ca1d4acb0b129487988cf242a58cb568e10e21e631b10e86a9e8cb2c3e421c578dcc53229443cc5aa9b8e89b11e4c826cda99aa931294878cc6c8ea2a21e6221a794847da368721a43a6df210f1952b553e4748a99f091098a86aa1d1267955126b121d4b1979ad41dd462354155889aaca32520b2878d893a8e121dc7340c9789d54939ab0d4889090e9b0ee11a45521b6d250eab046cd43ec548a89b90b566212746994750993e87f21d1b150870c652d3f3b9f62ad5a4a8de610a770eb210f93a90a876484884519d36529e49884da9475aa8b548498a6e23475aac54aac6eda86a1d3ec1)))
(br 74
(br 140
(k 9 15 0xcf2ac5a9925888f19d771b0915e97e58833a94b15dbf4325565d8c95a8a5a2a7b588bb52b2c5a89f24e7b5d90e26cb51314faecce2ad8e27cab0febba58a093eb513e3f94133aee422635d13148cce3dd546390f1558bcc5f87b45c3da1cf358b545a9925892208731de6b18a8ab2fc55b246491579ac48baecf60b579947411563cd525d9ecd56784ede6c70cebb52dd479848a82f30439227b79996c95597e32455b2ca093e34bcd6a2952714acb0a527c8e27ca5338a54bbcc48bf576156294bb8b83faee76cb0bb55bf421d92d513baaa7a24682574d52422ee368ad8662f3589b4499fa2d5e66594632d4a25ccf19679ad4a90cb5da94d22a4bb3d879ad48daf53e2fdaa276cb22e31d3f9dbf49fb5452e6251e2af358a0c52844ce5460a55d9a49f18e9dac5fa2824ee425e8bb529a425d224556a49d769f1393f67612f3b2eac5e6079c84d24fa9445ea221ca59dac5961853127679ac4970f365a95aaaf)
(k 9 16 0x324815045e83daac9f64a442ee362bcbb6588baede6a5089a2ebb52891d0562fd06acb45892d5dbf62ef916a46ccb19ea093e58bccaa13f79ac4bb162c93e80c2af4fb2c63865a3562f31e665aed4b2102acf6c9a6858bcc79af43cd5e3f562cb0922bd967e932bb5288bb2df30907cc6d7a2f55e454bd33c136618dbe4679f2995a91523446d538ad5445596b5588af08fbf51b348fd46df2bd0931f2998d845df29965ad422abf236c77e9216a9151155ace421e368ad5596b14184e546157557eaf47eac52218515282b1162bf0aac6cf23f47e91547c6e5abd1363ed46454559848b90e851557ca6443a3e36b54f8a52648ba2a14b1b4558eaf0ce1dc34b1e364b61209f38cb4798aaf411ac78d88d9094124f558495505563a34a18ce499962ab1798cb0bef31962c5e7210ce24e9965838ccc58cddfa2c52725de7151fb1312d2d479a6a4238865588309374d1c64f1b13e57d2d4c87da7cbf658a6a94b179c5d7622e1362099d178daec10447aec9b8d84ca6c8765ad436821c91369ede61f35f1f26d6589f4caac9e88bbe48b921b09b59658509798976aac5933116a2457a2fcaaaf433a4e3ee2eb59c841976b5055a2f159c88ac5d76456aab109ca1d622626d3e55622e9f5db25962a4af1319caaa12f3913f1b52f3164ac5ab0d))
(br 95
(k 8 12 0x50c90ce484a429f1fa455aa0cb5ac5c4c96a5ec56724f89f2f42144cc559644c27d0e4cc55fab1176c10998e95e4f89927d13226fd58b54fb3117a24ccf0fabd9c82149f38af442ac5fa10a8aac596484891c44c53e3ed3144ad48e843a6c9322e9f3eac5ab1913e4cc5aa4cbd07d26e66cf9c84fa7424cbb5a90a27e467c89ca1e2ab165844a8c9b27c4392620d1d4b93eb16a82066667a8cbb10e44a7d830d)
(br 101
(k 9 15 0x1216a8994d84c8c2a59eabc4854abb064c5c874f87cd145a50f15208a548442be46d9e85f3e47ca1490b542c8ce7993f153b823a877ea947e9324bd2779c54909fa2962ad54dac4079a366a8a90ac11e6a532556484c913e3ce9690a955e21c7ca433923626cab26642c95a83cc9f52abc47e82325394688f84ad67a89156578a5a42af4e89127a3564253440cf52144abcbb5283554b210d552a04559c4295e623d923c8ab1d5463544993114a816abed0e895a8fb1232310b151aaa52468a89d2147990e6d989c563191212455e558908ca38aad3a28c4d99219522ab60849a7455848d92774d9e455926a323a7c8f96a9821929b38a1d6a22b190ab24d6a245aa771395a9aa9b1554993e354b523a854383b90eb53553671126579224ec55d399d99c93a6e774d860a4426d826ab246ac74609f28ace50e652722ed828a84f9dd0a207514853108749cfd156a9f5630d)
(k 8 13 0x2644c9136ab246aac419cfd26562214fd2654abb0d51aa8aa654615c43bcd4a4549ca2a571e6771e69ca1d62c110a2c58214a3250b1b7c843c6cf34be2abd04faad8213e8744d7a14643ce56a0875a90a6ac6c3056b21648a9294c92f47982bbce42b59ea2444c875e87921c439c56a2d4bd10ec913e2baed0a33c0973ad2d239caf546242a510ac90ae4b8a59e8694bd46bd10e0a53385747a264227c5721ce2b50b54547d9c89cc54e2b17985595ec9176a525e4be2620431ea6979c546bd2c5fa0a964abc90898a1ce2b5115295e64c50e4c49764ac5ab190b111533d310caf999af6722ac588a30fab133ce416a4699d0e9f03eaf562bb12f163391625dd14ca162484f26725e875ab2582244a9122c107d9c8871f592b124258931486ae938b12b8511d4ee4c4c11928e9c48943ad5ab0d)))))))
(br 132
(br 86
(br 103
(k 8 14 0xb34ac51c7c528bfa08a15062a59047b068a5159247c3b92f132fe82bd12e3246391e8d3994512e418fea128a8d5292f4dd6b210b246cc15e83c98248af439c868a46c1cd1ec11515051e50566919a82656647c856a0b27917a1e4b259a442cb04448f32152cf422e97b068a3ce2a2826128418546c15292f23c3dd82ab14690a5e7bb1d3647c8fbf4f32426085aacd322ce832f39d249095d508c72f4b34896a28429543418a824d3661126a1282919ac649a8b244446a6b1ba593b4cd351273996b1126a93c6e2649c9f2d4b32560f64793b1d4624ec12769ba4f117b89ba76735fd5494a2e49d33a68691ec8d9d87316a931ec24ce6bb2426087b325429b978a114e47946c112f3891360a4273145978a18ea6e370d)
(br 85
(k 8 13 0xa125446911a984a8f289d0e828921a1e6aa197174aa5c164bd889414a94389c54899177b89f4aacc3a9120ee639774323f17468a1d04a1a2e8d8988d13e5091b177bb047b8952164e63816622791c49a8793a90a4a984b14b8a0a55132c62a51c2558f3b18f1b5987f0f6589c4308e28d14e2b8a12767b235ee8560a6c49c45a9a822764351fa2a6a652148ba552e5055512e519ee47d63450ba43ca17b94658cd58215c54e528ea6af72542149daaa9a994feb159a44a48b26597a47c50d8e591418faf67a89847af4a1a3ec7518378f6914a87f1826f2341845994a4e7b18e5988f5e8aaa7b112c95c65c75ee1e4a14648c943a4d040f639d0d8e285828d079a196650c7642a5)
(k 9 14 0x25cc92f4ba8bd8a8a2af4952967b2946c7b97e32448af52f0d1764d4956487bb04915ea3c5e932649164f5499d935039936bd8ad8452d268214b3b8cb1c7ba4e32cbf448fd17e7bb2d2e50ccb04723cc2950b25ebdcb152847a241ce6aa28bb86a5c2c8b125576445195ea9423ca74a97a8c8a12c61b1597a4c528a52cc24f43949ec4adee5fb04e6294b30f27b1363d946c1478478a5c9ce67b1629b111529832b060c9e1acb14d528851cd663b8c15387b224a53064f1ba989b17a3e93693c6c3dcbe46e4e182f74da3c2cc97a28b18a8b3454c14dc34938a5b25ee2552e528bd28650a1abf8a8bf3dd6652d2b21aa197495afd827397a7c52a2a2ccaf0f2a59e8a5454598b352cf425e5e65857c544a96265a95273732893286509ec4457a6489365a5c8883cd0ca15d8952bd96a52222fd4315192468f61434b23e50cad3ec1132254de264f64facce62545dc84444b14854a27d822bc9f59cf63605fa7d42589ec649625d85da4cc965a5c648712853e2268524562b325e27c8d5085f5354958c54648915892946d3ec186c5c4ba2a6084b92652b2cc13241fc9b608c12f4b117449b2d2f37328931829f182a71429709727e6e97897222a59e9e452a521821e54b43a2c8452915b0941aaa54e629c5a9829f27a931824854a456327d232a10958a94a28d83558d84ac542bd12b509729522bd12ec9478529414a88b5188b58d5444a2a4bc95484f64854a8f1828a8cb22d4a1cc488a590a3caf3dd0c25e8a27a8cc84a4916b1528a3116b18a9f58ef3)))
(br 134
(k 8 12 0x5ea445ac7433cca534cf3a8ab21d2a12233d42751565da559225457a04915e850a4c508e29f2bc5593e9b0cf5092f33ce2875a85a99f5547546136284b333e3a2c61eb507ca7c43a6c8bace1ebd12a4d8b326d7a1372f0e6ab33d4227c9158aed0b1b1175d8af26c3e90a8bafd3e27d1d558710874bceaa10974bd174f8975593b13d43cbc4f90f1759a559221c9b1314d88750a4c1c592ab5a8978bb8bc5438ad42ccf9535922368fa4f3baa92f15f175da545d93e4652224457df31d43a1562cb16a4888549e1e14253994b5648194b543b265e43cbb1422ecb553b262e14e50b244bcfabb6784d9b493a523dd134da141950e4d942c92ec9491f26b2746ea6196f747e7627a89cd529a18858ba45561365fa343dc872fd42850a14392f4dad53ec1)
(br 80
(k 9 17 0xca3b936bb28cfd19e42a2a528f25192f28d6a24e95c5562f315e4fb2c10f2f12643cec5da5717658bf0a58baedfa45c4ae2e9f60d145a9762fdfa1cca533c9f21e876085883ea5d7622a7d5fa4c8710a19d4a9f6586794abb2c44f9274399eb579cdc1371d4ac43b2c49e5e5186327d0ef35a887a1ccf27d8225e9327cf333d768f0f929626295e610b1d24ef34ad96194851ee4f9d44ad0f44d0a9b0a321e799f2653aa1c32a2643a9582ab0bf608bb2fd0a4ad4a1925da644acbb94992c13f4ca2d49baecfd192438f609b2f3dcbf2d4a54fb044385faed2664b2ce619e4fad44388d2959e14af74fb0490a264ac49a6e5ebb478328f7428bb2432b52b04648f72949595b2d5613e58c5ccf2824be6f8d1454d4ca194854db245389916a2947353d7d3e14f5f559355049ad2d9e0e6a78bcae36192af0ca21d0a264a321e2a4bc8752b0426c8a8c62ca6a65978a59092f4aaec4555645636b179cc449d8249d961949b8d8bb3f45a9275897ecb4987b97ec10994a9627e99660d4d3e254bb0af295769928c7b9135dbf42bd2a5889dc6d0e5664e21deecb1ee1950e10349dee912268da4e873a83fbdc8752b055617f2747d570b53050e26a9914e43b06262ccb551c6d9e1328daecb50b5aca1c5a87b2626522a3d9dd76952365aa8c535372ae4e456564ae36b179d5421497aec52cdc5da3c428a55daadfa09fa690f2f09749d2643cec27d4a57a6f171279d89f8baad9614a0a6a066ea53c8c914a814aaec24ccfa089ba429790ea533d02b522a5354a9bac410a52c9d764c592ab7989509b9aac493a6aab07d3269a43cbc2ed2629d56554c943cec578a09631512fa6a956a1ec58c5497a9576f31275d8875ab3e3719)
(br 140
(k 8 13 0xbd136b307527d6a5ea3c2f656c70811c56a588912c57a13149a5535558bd16a4ab24bb1562c54e136c9192b343a16760bd4794ebb14d4f9365388559b265e29421d0238ad4a367c6c21566588895e8914ec22ebb598bb5598eb14a840af4bb2c45d962a70bb40962244ca44acc4892b6388122e7b5da554afd0655984baac979538bacd2a194638c73da2a18f3b45d66955882cd928722a44a4c484e68e8b364aad6a254b123aab12a5890f3b25a23d272f09f5992b9b9571752b2c5383daad2a08965857a04914ab1c97a42538fa155b0a9a814aaed4a2152f07d40a8c9d8c72f88511efd488b39a52f29a7b40a557a2248f14e23d122cf154aa042ae2a46c8f679c56a1964d9c41c62a539f40fb4d0f63392e8dd55025553155955294fd63a5562f3)
(k 9 14 0x1e629d9ec11e6b11825e89b31c6558d141f2b1166bd8d8b117e4daf68a851320db1b1e6c758859de69b2fd7b1518246d6631d9623c5d9e71b31e7a3048d91e63b2e562cc889e6bd12f9b8cf27e36bb10e1ee59679371cde6c131d36a50f32ad1a2649f2ad0a0b3609944787323d1b5988793e79a6c9155a157a0ab879224851179b1cbd25e21e224f911a389dc451b87acd4a33c6790ec108f498c15599f2b10a21556478ab60855a2e858dc3c26cd62bca714e43aae8611a731379090f032832747bcd6a14ef314ecf27c8991aab1274bde62bea3aae264397e51c9f59af47989109990bcd8e1e66b21d7a12f7ea448da7d66a50a3678876088d91e9333c65982ab95ad662890bd488bb07159b25322441952245d02bb15663ac5fa2d4bb27c5593e58d5445d6291137588973e55647c2150e39c5d66c9658bd2ec31d56c90b587a246391795a1e22efd5da94aa81c56a9f08543cec5896b1787897a2e7322ebb0ce8b90e8564ace3623693b24b117a89117558b3d05175e92145d629717a45d76488bb908c758a95e613e195371263da3d761767b11e63a969bacd929916a559172be8baae560f92cd3221d1eb54f85aa6427ca716b174c9549baf5760715a9ccbb043cbd662ccbb2acf6990ab4888758a15931b0af4f8c94385da9445d66c939895cec5acbd1e6389127c43a4e4ee5a49d26244878bb2556cb10e2c4bb4985897a5dc6d3e2f4b127c89aed56fd0612458e3f4995d846cf6ab6488f31d3b1179b98e5f5e832c6c17d268baac3269a4c9fac758bce6295)))))
(br 137
(br 103
(br 86
(k 8 14 0xa1c75110b325ca93dc94978a13da3a4752f3dcfda4925a087b2a41ed1ebd88d151b2922c9114550359b544bd763554312f2f3d87b60869474998a18e91b9d9eea228a25eaa7514311345b489d25eaa7b88c34928d58a92590a3613a479dca71924ea5dfa07b9792f8aa4297192a72468891197c9e1a252a3a767b47460bf49d87b9e87b4768b11355ee9b1762147f60941474608bd256832517b11b187daee421fb17156f759a9492a362cc6a9751d28a6aac216441aac4425ca72e9511aa55967414ac96064d4bd1e45ea8c92855c5e32a0a55fa1641ee5216d1ebd23a5593514288ca4a3a8a99a7e15e97253dacdee91)
(k 9 17 0x5ea64a917a2f5322ccbd4e8f93dd529b1765e8f95386559a44156851f2a94db2428e2f5ee8f928a78d91b17e28d6617a5ad1d1ef788848af42ccca9d166a57e8a929451d1eb56ac64888c1988912fcc947460992f992847946bd0bb3251ea91f2c109d59982304a35ecc68a49c64acc4ad8264a9e363dca30fd98a9c60946bf1314e87ccc532b36a9f41d6227c89d2ae4a23d7a2ad8226c5ea443e66292859c95229d2227c87c97b113f4c19892f17af91525e9822a51f4192d1430522ab0fd5396a5f8f940d66d5a383557e609f460a3c2d5f33195813b2560a9c1cc8547a36b31417e9f23f536ab64a2417664a66522ecc91229d05468f197d88ca5a915e9925da3c5d992ab92853b24bb0b52a592132c953bec5e976648c92ee62f98d81ed3a912fc23d1b48af4bb7e881d1c9090695afdaa951368a97e5a852ca5322951512252ca43ebe4455f294cbd821ee9b0c932a1ca517e09b43be5829d1127b9f21ec9b5da3ca094e53c897c8215f2c17b9273dd363dd4aab928c11671d166c907cb05228e832a1c7d64a9c5064a177257cc9e362da98aaa83474a507d4187d9592b1dc81c9492be52207b2cbdd36c123207dc95193aa1c3d91540df63e94a67a3a3ab30752d8a3258f63ec7c9ed1d439273dd36bf6aa84508bd2d6222d5aa4ec9d9f4518f69b6089b136a910e4da845484db5542bf0a18dad63a2848d8a1479829b5d8a749c9089b93c941f2b51f27d5391b26aaaa8b274db05930d))
(br 85
(k 9 15 0x155494eea1182889aab30a160b448d9fa225aa434a4a82aca242c2753e4b0b5482a1075508b2d160c3c119599c56b1d10a142858d82754f0d282891f2555253e4ea3e50aa16081953a42a85fa29c435822d46d2766289116548894e9194c50aa11127c8da27e9d2089d2147b9b662956ab243e4b54787ccc5aa6088da2251dfabd2d4ea0a79dbe52508f5ebf47c9251a2512a88928492b46b2c18784362224698c35aab58e88dc544baf47b92eb316211e512a88d5044bac68a05746bdeb2c15690d12149e1a7cc941f2853050e102c153c6c12a3cc85278692149df2d514ea3842a1ca725e46fd64a6c9d88f265f2284b10a125576f9928d1888868f950b25aa43c35542c903ba35424aaedfaaf0d1889821a31130492bf68223c47af423d42c195a3a4948cbf48cb547b94e53c9b438a768b061e0fd8b95e46c993054ea114e7ea55763dca7176505836314e7b8595dc84282613facd5aa50529f3253f54246cfd4a82ca94975687111938acc504a3cc5197e87b10af988a244794196a364b5197ea543dd1e4b847cfc7baccaead5e853c6c224bd3e64a8ca7afd049cdb0d5381b64ea744886cc449e4a98be5421ef3126a92a629ea4ef94ab559229cf903a97a29c8736c96823f53d495aa890f746df2969033de520637eb56622146d35449e9e95936f992a849482cd562215c4b8f73fac64aad047bde765152515f8dcd4a214287162a7a183dd2c53c9e2e26c8f25288a7a93a9dab0d608ad0c2518f925d76fd08d12e43d05fa12750c944b94f357cb05a291)
(br 139
(k 8 12 0x449a2a5092a85f2c107b7bab453843be54225d5a25d7a18259ab47ca854afd2566485dbf5423f4c168a04888c90f7279285ec942c4569ee4ac112256c45ee49c49582913248ca42ad7d8a72fc5797e2b5667317e59a148e95a2b5923da5dfa9d15a5d99223ab314aad0ad3db05ee17b250a56885da9542c17cca460976304b32a25da455a097244f6ad5e8538a743b05930d087609313e4649f2224a152ad41f65652ca29579e9f59224493b250ec1538c957921474ad2425789ea2d4b3ed0ec95987b9ec3e8a28fa7b509d47ca632b1ee59c747b92159ab57ed5)
(k 9 15 0x8f5142068aa6cbb478fba2af481ca42cd0d5d8995f99c2b57a21abd648a12b5765fc9c2557a8e95a5d85ea6c8690d3eab592970bd868b1122568f751af64a07d344ad51bdc5ec362228c2fd622b57b457e8a70ea4ca6c29d273dd36bf6a84d9665f95e2bcb31311f542bf6a8772f41dd825ea6c6aafc4e9aaaf7ed1c4895a4453626d7e3555f2717a8e90d5685095afd64a5c648ad5e8bd142c132452ab6522f4ad26c5eacc6495a974e85883a9f54256afdaaf73dc8caaa3a6493a2447cb251e3e4990992156a9b1924da7ab3192a78d8a73dc818b52c5ef4710d5f96b1d8885887521566c915e478fb23d3646d66bd7e8539f47ca8448c344dbdc948fd2fd1a58847a96aa943257cd1c509a286c3c0b13293b252d50d4d94ec960850abc23755474529127cc3c44b254e55450a631d32536b526250a1a40eaa648fd0da39d5486a443de969f8acc6d2db78651f67ac943d4ec112124303a384dc363a4353d4661e28f3d12c879314967e24aa999bed92b31038ea1e4848cc3e8ebf6a8f9274a31f23e64a43c0e693d0d4ec986b044e894accd17ba1b111a2294a1398a134428da24daf4bf1428cb253afd918b30b56aa6c5a89b3457a3550359bec3561a4a4f9355426897a2aa8ca5a4baf5669104dc348d9aa3561aa15a89916250b557f1d04950d608c16aac47ca1ab50d57caa5362c2f93f49924ed523681a4ec15386aa36f927a4f6366abf44cd0a54bec4a50d355f70359b265e87))))
(br 87
(br 121
(k 8 14 0x952b4a2c842748dac64f2511213a7d6591b485421771b4acc4254872c66631e421424a8ad254d212b1b31cfb4d276949212c69aa59386509d4f962952424869aa598c6490921569190955e92556d0429652a12524951963c8463ac64e4944aaf4b109f0ae992c576a198c54448c9294ad9e856af546087348a16ac648a8a6aee37314a831e2b31464529aa8aa8446e623544bcee329558bf4294fa4485e9ab412455a46cfb16aa14384d9f45a98e93a249391b3556a29576a11528e8fb1ee4e4557631c31cf652d751518f272ecf2ad9091924a9b22a3564e4951529576a158818f21399773d0bb52c640a6ab3ed8e494a55dc9d2b0f17a528a732d6207b28d7a9b16298a7acb3e8bd0875167ab513143a7a13ea528b3d90b2d121649eaf463847c9d7aa308d2d67616a31c9f3cd167a2ecc792c855b11)
(br 126
(k 8 10 0x32e3e254b17d85dd5e369f23a3461e4544aaee36ab1921771b43c87aad2a2362ee3295344355424aaad622730f27b1b43cec27e6218e6ace51551898a548aa843e92b191314a8fad1588a12b5111ab3113631cf665c757e1a2569927325c13ead88d1448868962cb4fcc67b2316227291445122fd4228cbf5685fa74ad17e4e546bd13a3eac5a2464ad1195897ea13463a1923255a68cf48c89ebe4d548919508f968a5450865a563225497142bb68ac67717)
(br 125
(k 7 11 0x47d1b44422acb9bcc48c90d17f192c28c88f25c7b86c855a15b0f888c93e4b14643d86d2cd92273278cb2c464d187c450f3b1a23446884aaec5dac6631b0c99d9212c4bf98c95321a29f0935a9a339518284d1a2c7c4f84e9ed6339095338b13baec5144ec953ec9659151a2a34852714a28b218aa4c9391548539a29ed5b17)
(k 9 14 0x4942ae4a2ada31b29246c8eb2da2284b192c8c919230d54dc6e624ed2546c5164a2d4a598c8d1213e9dc9458a631b13a554ea528a31eccb3ec8da31109eb46224f5ab0f17e4482965b3168931262d12762cca12ee97251429894b24ab168c6d3227a1ae4b4b1a250aac9c8b198c6d464f4bf254648ee43d7ea16a93d090a94c92c64a7d2548ea4aa10d65151b28e8ea73373e94524b1d50b44324ab3565a91a664e4bb8dcc5971708f32c64cc44dc76361aa569465352965c9c0b33197a5dcc6ae1ec8993c6c8d84ab5444a8ccb93aaea61625fc445fa42ad2323e5365692a5fb541ecf96ac3c4847ca551e2c43e4f29b255aa2255b1b1212551e284956a996ab046a247b2cc28512f98da222cc534da4bc9d96232a71ecf92cc548f67c8a159c3c5084ac64bf368bf32d2e7cc9daa879d8b3162bf2369393e49e3aa31368d88ea4f1b4f84457b2717ac73dab44a853d0e761f4952b63623aaac6d3615a59c6c8da6d3e2b493b24468c94d922c73d879244b12849555b541428725d9212599a1d2213d1515a9e97e90a5e8a0c24ba7c2d5254392ec998a3a32464d345ac44558a14fb546a8952662b9e53ead93b2e46176bf01957a5896b39a58598b32256b3947636a32763d8798d976ad15a27c875089152c25d42b16493b1ed7ed512a5894227d5a12b3112a6120456a44988b57c8952362ab19c856a445fa847cac63a2627912250a1c939274ce627cac5923244691527d2ab15db2e2f0d))))
(br 82
(br 142
(k 8 14 0x17658c3c88bdc2ecf759bf4126d51aa42bcc4e8fd639aa10f0392b2d620cef3121205e6a732d76030a1e0640def411ef1110e3f6768bac4888b10c74dcbdfa7b91b0854399e48532c781cc4204a3102f72765dac5fb19599f419f0397a42206cb7b91b32ca4a5e90bcc8c82bc8487819eed55a89494f3da6303081525e6fd1e7215d82ee6e8dbccfd1022328543b2c818fd40c9f65b5562a126e22c9b2ad376384654963bf54646cd50b2598f61ec8b79b1d6204db3d662458e451428caa232c63cec9b99659aaccf88965ee43c1563db1e8659c0c538ab22d8e4a4ab354588f2c781d2642ad0f940d622872146c47c9c5888f35c3c58be4a1839d0d563ccd623ccb438ad58c0d8ed1)
(br 152
(k 9 14 0x2ee4a4acbb8d88da7cbb6589f25627d42b56abe49689d1832916ad59392b17af31420fe994aaee3632cc10a129d82f326e1cc4a9434f8daee4225e4bd0b1b122214b14f89f45d76cb127a691b4297631d62f314643850a7d663cd62d58c8b12c26089b928876ad1c11e9b92921609476ab3c2eec260a4a257598d9ab171464a96243a42f38abec798f35391b3dd663549d13695893a369b79b044facc3cd36bd27a97a6e2ce36bb3e8f93cc3dcf941ad44f9155750e7c87ca449f7bacc27d0e46d2d7c9e6bd4487c94628d0628d3ebd0834fb04b108326d3ef718e49c4faf4c75190e58bcda3110f34ad825997613eb32f5121429b25f2b0438e6a7285825e8b115643a558ef312a0f69529d662566ebb8d8284954d9129f2364de5ebb25e28e97a6c8a4bd0ef31e6a3850d7e5f2b8a89510e3cc79a558eb11714facc3c9121e4914aaf44a9621ce5ebb8cbf4609762656627cf365879c6ca2c4448d82305e7219e8679e631b0458a4679b2e5624c6097a832ec5ea7c10f1b4dd825e962f34d8652ac33c8732c6c5d847a1d3e21cbb2c5e69b12946e5e7b96246e432b508cb242f305da6d9631c2ecb1329569b79c945e853c6d7624cab08258bcd8efd1067986729d76994a8fd32c10eb310ebd88a44196ab63cac678795ea7c4697af344865ac44aa5e43af425ca79195643b043d97a21c5091b2160829e4ac758bcda303)
(br 147
(k 9 16 0xb10a6ab44f946c168ca45a8cb265255d8a13458256c849e85da864a4945190ec168be4137552ed42254f7568ad3cda2285490cf8dd064a04fa6e521b556c11825ab553d0f360b44639561e6839e823556c10fa234e63db1c6a98eb113ea298e25c9f6a95679a4ab460976979e615aab67c9643030688d19ebce524f4d10f363ab4595a2c1356422ac6ad1d17058d358e5dbce4b0f14990868ca4a4b5432c2c542d5a48c12c5a3170b150a5249642f37d81564fa8582156a15dc949788f31e4a28d2f60b45f315067cad825d8f34ad9619ec12ecbd08733d8213a873cd62594d8f310e51deebd448419143caf44ddee590794f98e28cf75e84fc84b128e9d956f72cc955a11e8715a4fbdc4fa8c11af33589f3cd461ac3ce6e9b1e6ab4386b26c9f7bb0424b474393e798a35684ea1d62cb10e958ab8795a28c6b2c5e6c768c442ee7a31cbb908bb31d621f487106a31554093a63ac62209f4daf4ad32dee2c45355b2917656858d35e71b196122909ec53ac5e6c718e10ea15a85392e2d4cb43bcc9f58b55f719)
(k 9 14 0x589e65dc947983394e955dcf4354c1345210a123696a9d8259896a36a15dc95f2087508c12ecb318259976a17cc95fb171624392534468cf6523cc9b956c10cf959e6d51e66a9133d0ab639e64dcab5dc947992b12e6394ef360b4425297236a714eab6081e6979b994ab5d8bb2cd9e3cc59b3c7b1363dd1c1ed66ab63ab6430306aa1c959e9a221c509a26a8f31025dbf43cb567a950ad6a8d160bde521825d98ef31e66a9133d0b350c53916f3286ab638a75dab48d8a77988760b46430f0874188f879e621e875e8912867dc3cf36384187b3561e87598f31772109721d3653c0c2c59651d36f71f25497a21d66899292f35463d048d06a98f2f4dcb21fa9723eab5e82c9cccb0b2bb12e4d89ba3956c7909e48d9aa22c7b63ac422a4212e4d87b47956c12aacb2c84509b678d5558f659116478f246c858e24cab057aa9ec555372f5ebdd5a12e53b048795a79b1c1293d87b60c0d06798aab043e47b47b1e1e8718e418c111e23c9b3db1e1e2aa9712e651967323cc756bdc22d5a65ac5a311022a9c878d96218e5dc844394e63ac61e0a94a99c3c962971aa116952c5e6c70c779863bcdaa870c7798c76a8d558c3c799966a88f3cccb31c41b550f2d058bcd8f217d85255ac72f443d6687079922975e839a450f5982b682616396719eb30f6a15da54205762964ba54ad63ac5fb19))))
(br 142
(br 77
(k 9 13 0x12f46c4bd32d124a2fc9d22ab16884f5318daec8cad45aa2ab179867ab53124a274b58c91f28ab30ea1ed5667d555b237bc44464d18882b49963c8e4a8d88aad5e70f13a355621569d13ab192833d6633d7e9d2c6322fc5d9153e92525d3ab16886aac4b3162bb13e9589f9789d35646bf508c728c8a93a2cd56b1246599232cd9ef756bf44e9621525f9632309d58cc4639eeb392888cbc27cf228f15478ab59c841553db1e46246ab59bdc8a892aacd58f8ab59ac55a3dcbf0d521cb1798b1354871aab31ab2397d242c4f6438f7598f791c9425299979e621e362fdfa25f57156f792cc5424c42ac55ab58e588995fc8c4c9622c55b1568c0c1667c9d42b6066aca47c8b34c6062d4b1285310b55490af98da1e5e0cab10b19b94e639ee2c4bf196f77ca4c428b5658b192838ad6222cd316aa1e7654c32cd5588cb444d5908ad2d4cb7bcec9ea422b4d558c6d5632c8507590ab45a898ad50a4855b1b17e2744b9956325079568558a319d0e655887115a38a9caaa433749d6b110bf18e939ee7617e7b3a8649e493ac43a94231c973cc8556d59185087554a8c4ed7e2152354c44484bf50b549794635523909394952f25f3b7bab44e82ece311484c95486389eb1cf3111763cc855a2ccbb50c6d9f0d)
(k 9 15 0xab868ab33e065dab4538d1558c9265666b1a219286a9c7cb44496068685d7e8cf26286a7d0aa15d8c71ec19693868f297206284a95db3d5a324465429f1fa284ad81b3c4f519679ad672f12e1570d6389f33d66a30d5508498d555a9d8e0cb253249f27a56e32cf0a7c9606ab5983daac4995613b86a4cd527692a2eab4bb2c55acc558ab59b3d5af72467ca628c891b561a355920c77c8d5989f43ba321ddaa157233e4cb0d65831d0a7d2360fe8555995661650d21ac70ee43d030f65451955c358f230ab2ee1a972324b8c73d8428ca7f55acd5ab108535465598a95f86a836cfc63be44558e3f5ab3165ac458845532c73541466558c969e2c4a99eacc408929969963952264fd32d3a6aafcfa19eb532c16b1159996f713a2142ccfad558bf63213b6ab24429aa1199dcfc51c8c9da36cf38ad41d485355520ca8ca143e8cad5588d51568514e4f94623d56715aacc276a93d825e76b16aafc4e89ece459a8c9d146851c56a28c88a4a91a744e8a338ad41b67e59b54464e232951235192687ba8c932467e8558b2e1a0f965ac43ce92264cb46df240d0d67ad440d0d65897c0daa1aa42c363643cf740e4ab31aa3556250d1b5a9dc6a84bb5440cf932b2d620fda4a1a8521a33e06d524a8d8f740d967e95d214fd19f036a995663cc35b542145999ed586c6c59b2d6b4f12797a1e7b8429aab37ec64928819949d56dfa4cc93cecfd277036a893c34fd26291c0d96bf508939fa81a7449de68184c91f035485510f40de6659947e9f562c711524e87cec63c0d322849d7e92745503206a165afda287))
(br 77
(br 152
(br 134
(k 8 13 0xbd17a93058c9458c460649511246d593aac88a6633e4e304d5156cb9185a9828733cbd978b105fa14b591b0493b542f4b593c445a8c14392a355631bb8a7c5e8afc6d564cd1b678bd2c458b54538d51c46743ad6762c4bd17b1511a1f562d50bd4791b4ed0e08f439c53eb597ce42c45899cbd9784aca4bd2525ecbd3e2f4c167aec93a661565d9945593e43ad6362349d254bb12aab12a38ad5962745519e1632591a5e650cf25e87929f421e7691a5eb56087d235330a73992f10f3b9cc6c245625a92355c9daac9)
(k 9 15 0x2accf184559665e92a7320c6097a185629f15697cac5ebcc5e99e4a83ea7d62bb02ecb54990e5ecbccf8d89512a51af4b1798c92fc4f8c943ad49c92f3ce4eb16a84f9562667118e695e8873ccab58a542c9420694ace49758b55fb190ab1572ba385dc6d9e2f43568eb17985e9b44ad1b4f976991825ebce5e26e23c58b568e9f18246d255e89f46c5fb5542cf1825e962f37dc542c63e254b18d8659fa27c3d996c992c7c4f9931b5588ab048abf448515659faaba38c72ac8f156c10f2156a731d2a5893911ac943c6e76192b10bb2d63646e7694a4c5a92a2849594a7c5893e64a1c11e9f92af4929253d8649264fcdcc7909351925da54b58d8bb0672a65750a7e2a99978c125255b2c3252a0b54cb26431b16212aab2f44cac5222f53e2552f2c593250b1338ab2f4b1488574fbf6462544c93e2ab5955b048aa424aaecbd0652ac4ba469d92a2ab179c0c5897a5a85997e9d2c41624fc0d1513e91cb64abd10e55ad4e20f9355569d24a5590a468871eeab6ab0441ad4978b54389f5faf51219e21daac10f327465354da7cac4798e62c432a1e3628d1ebd3e88d2744eac4bd0f34ec944c962224b15ec543dd3e27d7e1329f5d89f5ea15a311))
(k 9 14 0x354949aaf311b97850afcb50f24b8dab16a8bb2f4b516ad579d3468a3217e58c65aa8d8b130521929262d4bd304a2c84b17984fb048da5ed1050cbd3e2848f1aafba3893142cf5dc95f3150ad4f4abb4582929532f45aa25232422ad631525213ad190b05e70f24660a921833d27a953dd5a1965d8f76097f555088dc8d45255a2246d51821f646ad0d59d87d918bb246b5305e73d0ada28cb3cd2ad1908a9a76ab1621f7219da5e3244bac458af4bb79d3421e7697b064b030bd518bd588c148ccf7b9450eb551e6909ee8f10e4f9e67d22b2b15579c7da22d4b103ad54b591bde321826795aa387b33cc1aacec2ed2b3591e30447af452e8e95b3c9f3ebe4515569788f11369156aab0677031765e89d58bce4b1117e2f5128a86aca4b12fd82324cb0a26ab04952b22b68a304f948ac55632c36c444e50ed518e53962354bd2c50e43c3dab4588556ab25574d1626a891122649218794448b5556c124a889aa43cc9558495928f46d0ef99d85eab458982c9155a6a2a9316260858b54c164a1c2869a284b18a8d560a7c4b86aca5829113e30460ad6724444697ac111e935d843b0592f9978ab1625715694a7c588b1569921a450d153e24cb116a4a962c915a589829f6585887d90b25ab4d0d51aac1466aa5553d3e5931b0bd3053e2f592325f248cbc48a8a1ec24562571b6ab11918b5b046a97a285829f17e28d7a3547d60ce44a8f24691b111aacecf63dd115e8468d27d60ab42472156982c92ec1e55a2b5824849564aac4f97625ec164be59f0d))
(k 8 14 0x5eb452527a1424ea7cb13564ac1182274b1928b16acc4254d598842a8cbb305a22acd51761f582a71825da8429ca3285825d8c155b464af90bd3067a2ecc15092f3dc33d073d5686d25cc1688ab0952c662f31833b15a1b52a9eb3c2c55614155a559e159559634179c7e4b03182344d57c9172ae4b0f11b10af32729799656d544bd3b9fc95f71911231cbb304890dacb928bb2c458b2e320bd7bd542f67e2f4ab608f767c955b1113129c2b84aca53136aadaa3543dcbc4acec356764aac40dad54aaad8e1253ca32a35e827d2a8513e27e5e8f5d83dcdec90fb8bac45893b6aa1c224da9f0589953d224daab0f64393e28c6abdd56a16083053ebb14622e77499174f8652550eb113d2231936aad9628c518c1538bd2c52f1712e91a5e255626a9ec4eccb7b8bd5185da5d2358a4c3543dac4f72baad5b0d)))))))))
(br 93
(br 125
(br 127
(br 141
(k 8 14 0x2b4d10e33105199b358a94d1c4bd3266225b4d528cd67c6432450a349998895284ad5285494a9528449ab59f21065509354855a1433168be43e5313893d4c44fc6425662f9a687c8e33129627e9b195191527b291418ac66e60a5a6c66c634452cf44d9a33114a8a9151b4a5a6c65e72726a94a425c89cc5535688f9146a99e69522ab11e6a79a3219884a95aa52a6cf9ec5c4557217ac112a89c5521226518c12449aa7271aabe55a0990f2ad90a967a214a514a950e3151823cd4b2122651be662102bd144418e64e490a9a8f2624a924989c5e6254cd429b44be9a15679c850a56a9632a714e4d8ad2429b998ab12a45466be5a2990b1485557cab422a9958b2d061212955a2c4a54a9fc52a325c9a256a2c8a94aa77985c858ab6aa2c6322c663150ce2b4dea511a48be546c7)
(k 9 15 0x465210990af498934bcce422668b58c544ccbf8a834d8e42cf1176897e45517589334f642f902c64e2e6670d29a55c64536c7174b8ad12219e670d7c89731c526c71717533cce2aa30a58c84a942f9172a53394e1725287d5ed244fe1b334b82c61b3309186a42f911990a955a25c4ba5296c4c4ba4e25cb590c35332f1314b62e4b6262940c673468ea5b50a1cd1352a84a288d52ab45162e99a26d1908205367d2b48d25e4be4e4852fa299439a2627c9b162ad0ce9392eabafe668586849d37909275f9cc4b827e8ebf3391e2bc970a13453252c8456ac44b93258afeaf3306725e662e65a2f4ab98c4c2669f102a55c849d36633e8bd568b915abd2924ce1a9898eae25d174ce72a38ab043e42fe629ed4e2e33c2869aa58c90d041d354b19938c74dc13e52d36c7270c151c5e422a69331c4f933470734c99e33c9f318952c4cda995349cdc519614c6a7171464989fa6c9e2acb13d93a262942952b3d0a59eab413e7d3352e2349f60b445093d4a8579173d56858a5da212a56846d95a2979fc4e4245c14b574bcbc254a152871898a6a965f2d10a2d45ea569a2c44a90b4b988ad0a14fa5f4d52c9e3222690a6c8b84bccd274da5419e660c6abc9d4f12d4cd9b613283392f3349d3624258a9e6524289a4e9b98a849484dd264e52463d3c4099a1c563619986096c26e2622d627198ae4938aa9c6524fe42ad29658e8e27d4715b412834d93c662af3))
(br 102
(k 9 14 0x1454dcb90fd3bc6c3f4ea1a27725d7a19c974cc4c2f51e23731294ee4b8b993c64898b90a54c7071b5194522ab946d660995394a7312e47acea608550a94a99a29923651c9c92a8a5ca37633183f45fb2d4219465a84af68d14345fa65cdc4acd18a9f22bd668f0cb8a8b3455fab92627ca7a45458be5a22629528458b44ee3455f1b49c5c242b094a4ba064a6384097b25126b92c64c89b2fc6f92b1d4613337b1c92a32a50d19b8d163a6440877399729365c2c0e6654a889a045d5082265750c953206549acc9b24aa12325a8b51ccca4d86d0ee5d2d5428f08bcc56a4d942998d898a54528bf2369793d8b9952ab31134651b4dae5facf0234b15ccc6265253d0ced18b84c94a2f493294ca5089bcd51b318d8588e212e81244a52c4cab325a9393385a1e8da6c46c9312e81a089b98a54294e60a533d035321f373b844d035325a8ba1f373289b14a589de36a192858864ac64a7d15932a6219232a8233d1b1b9ea549b89b24a778da845093258b46422cc47a369b0655984bccd271624b503474dc9420493a083c91b1b31e629513f19e8e11340cb533163505032527e8bcc6a624e3ba2f318da844ba2e5064e4c44dccd9e147a4ccd270db3158ae62af3)
(br 137
(br 121
(k 9 16 0x46d7a9b14a45458cc4cf295362d4b11629129566126b328e678bd2c6629b38c64a399e51ca525ccf928529ce621bc529926717a23d624c95c5ea5d661158c94546e62bd24a6092598b248c86923662a5539f490858c549733ca53b94151d3625b5319f1b0a52ae5a8dc44283578dc846792152ca67a2ac4b502948b58dacca3891a096315236cf0ee4b88dc449ea04cea58c93f14793a7ea9aad291923b8713264e3248d53c6e629522a9487d29425ccf488a725ccf3e94b252534f12229c972429499d4b613287d252a514b311223e99e52c94ee45452ca4a9a8f252a694a37314d91533c24d66504938a99e912ca8a99e7d11bb28ab234e731094d254733a9632a119e8aa2249c8dcd6322c49fa5c4bacccf0b333e831b2ac4454a679ce4a19e52d14a1a7eab14f1b9085995c770b333c5992a974884ba4d5e5d1825299e7394ab42f4992c4ab98945608ab4b89767b4449e3219efd9a9270654692a52bf6622944b94ac146c4b94b0f94867927192832724eaba8e8c82c5168d1d4589b6c3310816085709760ac28d38ca62ab9)
(k 9 15 0x7c94b254842cd1e4c89952cb42e5662854525ab952bf4888a53a92d8b896d4c1667d3392f0d4c8b3142c10ce8ba94578ad30536304ad4b8af21a9b22aad47af44465a1436122aad479491f260c953112f211316095751e4b1586a64af0b11e5697a3e4a54c8abcc4f92e4a5338389933117af915aa53b81f5425694b2915a284ad48c3452ae52e1f22b62a7522a90a4a9689b86a644795a7722297a5e1614647c94479731128a29687210264ad3e972973e4a59790d92c9c23cb959896ae54afd8ba4c8b90b1fb174a84962ea13448ba5532132d111aa16082b62a8f11ec10be36983271f221a8f60c5c324da2b5f22b582a70a6478ad859251a32d27a9abf62e97488ad3f41fb19479b47ea5c1fc8b23cea4a51ac15c829c778d94f4c982a11469507f25d82b907342e4a46e52286a742c1fe871790ab54aab1334bc9f8f260a3c4692a4c92550856a3d72114b35299e8e54ca7a6afd08fbbc442e4a58185cde496284ad06538ae5272f4b8c1166978a5c952f4c85ca95832d16352e4a2e66a156953443391eb996bf62ecf))
(br 92
(k 9 16 0x10b14346d829f0732b4cb8a9434de22cf22af30fd1e6a78d8738b9030f3435849f99f5588867a6e1b2f08b98d2e4bd1725d2625d563452b25c959a3174fa8c19f2f888af0a4cb51ac112d398fdb1b3e2e147632bd2915a518ab2349f60caca392667cce2abf14a22f150a3608cb8ca22a58588a94651ca3c55827514a2fe2a5984652ab3658979ccb36089751ca4304e625d464a53512a58c549159c5d3e2c52f0b39799c97a52970b32949512acb28e5a294b38d95f174984aafc9712ea3039c5d1a51b05561832912a94c445289160860ca5358ac5c12b2912b358babcc7798f311a45511465e61cc7f5688da2e6725d969505699660c5424c8d7e89765c66661972d8bafc1fcae27c3f511aba4cce24d034bcbd9f4f1116891134596455e611b1b7e91724cab09731e2a99c2ca3a2e9f5191546d1912e51c2c46d8251d965193779a7c1e6c18aa3625622cfa5821a8acce8e9f182ab0a3ccd9614746c558288b3c63c2c24c8d65858e2a8d60c5d7e28e9f42c23ca38aa36ab07199a36116c78abcc0fe47c6c8b2be2b17588a512a52c6412ecf88c0c688a53394e2c48ba7cdb1b97cc414b1929b15659157e8bf6082357e58bf45fb05561271929a499830d978fd304234a6182bf2c5562b44fb04c74313e58a8c7e8bf2c4a5a1a4e2e25cc1294529830f18287a36fd12e4f9414c52a27d464c54958c541d4a52566252d475062a2829552d2f14ab1a6c65e727)
(br 147
(k 8 12 0x3994660c548a8a3528d160ca424a79488b12fc51a45830d0da28e2a28cb1608a352aac29aa32b4a58c8369f24654a93095284d11269b29663038d93112628a937cc6c5fb047ca3613650cc4f925d2660a461b2f24a254a32c62a1469534423c87252b5f22048f58d2e22a58e4a792c4a3608ab04cc545f962c155d0c3f5a20d18ad0d2a56a4d5e264c10ee32b2c51996485329506593260cc525a191bb1a8494a322ae42ad52c5c162254b136c6e6219494c3d822648da55212c62a495194fc2c4be265258ba33310ad146d18bb04b18a313e952c6621634750633154885e9827d284ad1453e9425155b210fa50ac44a5194b9290bf1b98899262a08a1a6c6c56ca62a9557850ca45092a8a858a862f3121e285250415392b3d2b62f210b1a3a5e9489f4bcb1a6c654af3)
(k 9 14 0x34636ab236f31255697e14256d5e430b1e6304a52ccf39e82ad82a1182d11e623526ad908935fc5c11b79c8463962b321642d1790897a2f1b4867a27c971dcc7a7b2cfa1e70b2372f12f9b8c13cd5620679cbc3ba9f178dc8410b178dac542164c70fd3290b2358e4851b2173339846bf69ef3041c5e36558ab42d8ea3053e2e1e59f1b2b8419113c9dce663b2c2b90b3ccfe5390b63a652a21b030fe0f24ad5cce23c713bc6c97896a97112362a65781cbe6e4cd03266979cd0d20658a3e8e9f01e52b114866e3048f999114365e2cd332a6999dc59b1e36cf14619d2f9b833a6497b04a3a8e1a4cd1e24a9917a52a66a363c2c97858c466e2c521464a3c566615c2948d3b9cc97a4258cdc1ceae97a9e36f34d886a2b3708aac5219baac65865a54b19bc2c0cb1548616194b3162a10a1234ce952424a8a1256aea78dbcc24a8f32d2a5f860855d5d32bf0c123ec6b18a8598aba1b04cb9085292b3d0833449555927210c14188f49ac63613232d4a46d432111b50ac44f459d3e369579c5d5f31))))))
(br 95
(br 133
(br 85
(k 6 8 0xad304a303da6e1ee2f434c818d428d60abc4551a44d2a45c3ba554622225489a2e87155684b53713584a2b17a1a3582b9)
(k 9 15 0x972068b1424d9bc5089cbfcb94a892a845ca560e2bc89ae52e2558e204255eac72e69a1f44351aaf29687ae62e7b0cb434c77a8cb13b8387f569969508ac355a975c8973044552acb57886b04cb4d98c18d2e4950d4d8ff2bcf631c50bfc639ee5a2547c92e83a6c49431a153657a85963d47d1253e88d86a6c928a2a427d8687520e637fa8582c907a9fe50d7257966ad25a9fa2acb9b83fca6ae4f6434ff29a8aae65ead142869fe57d4d5ca8c7a8a16694d21296ced72cb4b8b90f52e49d9f562cb12f07da6bfd72a363850996569f465b34af1961ed1556ae62e1731321a7f897d05736307d26cb1bfd425a86305faf9d495913a1dbc6885f4a9022042f9d59614265161409a31538d8d732d10d31dea31d362b55e4550d7f8a6c548b8b093c473acb49d8eb195ccce0e932123459a26ecb3045347599c1c4ce0e60bd61a1174ba8c254759889bd35178a92ecb1364bc1c3194f3ab057225ccb0a142b044aa2a09b50c56670712a4b9154dd962e4a1608a345425c4d99e2b33839d5fe9f0509672512550c755e22b1d227253e83d92f2566868c74cd42424a674bc99c1e6211d839966324d5e12ecb4be1212f3132c4955325cc6c11151372d31850cb527077a9966e305494c52145422b314dd8222b373385706515e971583a6c8b92589a3a52e621ee4251c16707a5cc62aaf1394c66602bc1e97318abd61a2669b0fa899ec65a0c456aa525319699c6089ca5e678acdc434609f67222a7d97a5c3d65a131a3ccc436725ec57dc55944ca398d2e2b077f9312624750d4c52d55496c54faff166346624753186a6c4865a2547d9891524a1f62b550f72d68b358e99))
(br 129
(k 9 14 0xb31665cc444b972ad2524361223b0d07158b1c2c50a1a51d2c532657a8b1284b543536194889621d47da0ab5730721a436ca2c4a12b68a1330d8a89915b2943626214990fe86c1cc74d8519dcc76685550d5696a972aa25cc75195b1522a0faada0c1d732f1ea1f4950bea16689899d093048a983534d94d26460a6c10ac14dd4e1a21b09146598a183b350224f294c43a87994c544a51546b048a91541cc13a93141cc10e260871305371594cbd729f146569822be57e86ad28c4591ac15caac9388d24e0e235824a511408992b4c14461a204569830d84864a549914115c9f1434f9f60ea12b42b54260c34ab7a851a549909f83a84508a192850ca60e816689f11a7111a499514452ead12e4bc8ed5d274fb2c235274f88d4bb044e44ac453e084c1cfe3e8ee930fa975689711546a7d83415cb3c338676788b4de2a19d46162ad2644f9554ccc42c55a3453126268d553315978974c450aaa6795598c7415533d5e669784f962679bc55fa13f274dc0b9284ce9f9bc540cea393b3d9610a3d6424bc7ad5e26131abccd2f8ad044bc1d65298d5e262af331332f8a88d4264f5506311a574d921454634b8a122a908eaf50673aae53e55cdd82ff)
(br 137
(k 9 15 0xb94248390d3a84ac1e52c90a11f6524fd1586a647c8995987d43483ae5190f51eb2d9489299460a4a7d86a64f717242968204a6970fa46a6cae3248d21a50840c552d3ea64f625ac910d4ba2a2865a9997855593290a5cc533150ea2851a608a1142953d8989494ec7ad2d427b4ccb60e25d170851d542c90fa293154b535508554da7d0f69598a65faff0b97e92993957172abc444c8ea4b6aeff15a2527e932a166856bfd0d3e93b4a5732f4b9093f4568fd50a6259c64519253f542988fd265672d8b85a896a12714954256ced170af282ad1493ea84ba324649ea518812349538a842aa712c8f522d42ad39ca4948ea1d4953d43a9c4a1ab6764cc0ea7aa84e32d8bae497a2a2848aa53559987d2d4b79610593a92b71526ae1ec7a9749927a865aff83a4c08d39ca4b97a83dc9e1a284a36089497309115569321f5830d978a196650bd4408339f54260c364a4250d2e6222b446aa44b4fa98bfc4987b4a8493351ab97e8d111aa91a23e90949542811154c89b4687d3d87f12d4a8cd1f5427b24c8e12a0fa931ed432d2e80f3332232d3da5454a349339ca452e2a143412ab2912b31998609f5310994994b3da865aff0f54a8471c4ad499194c4c14dae60ecf1293ba4e15a51a864a28493a65822a4a1444fd046c84714268622c45be542ad141428a9a82855090d4c450c251ac13988d2844a892a84f69914212198a12a146b055e1631533c263094a99f1113533c22ce331468a1942989ed2afd0eaa0836a8455531ab884d8e8665098a2e9abf4e67114384a1a7746b0572ab)
(br 153
(br 127
(k 8 13 0xa4c555519e58c348b91533a8c5092e8e8a10a1b4a5e1a5562b2f29a67895988cf0a13acc63a344a18b94109968963550ce19c7b28e92a126e57cc62afd1352164e12b3d946a109f2c5eb318b8a307b18d5728e9255e6ea109f264ea1ec992c4fa272abd251b55132282854f96213e710fb2146cc62a11a9b27d2745c2b48d31946972ae1f48da38979f652192589327d2364f5509b27ed645529abcde1ac1142256622d43987bbda56aa4b49481ed736196a844693e58a5b318b8f53447a8b8d06c218ca324e92a10f54c9825689f07d4fa65a21cc39a127b24c678931cd1b5909b2cb0940a8d421ec9358d5427e52b2ab21d6821ec990e28d08dc1aae9f2c68e1714f98c51d32679ee97318a92f3243dac4a69929f129468a1264c14f9633711a58a9a97884a84c12c62a2b442546a10fac194d561b07)
(k 9 15 0x4349d89966c1c5c84ed6695285924cc2487863c644952d7a8b3c661216b195c95e0e4350910d8488c95c1d6329697d730797a4c988cd8a8284c194c55723f4c18793117242b044a5732f8485cb2c4547b65d1c4269a2e458c262b2f13654dea5cb061a3d4cd0813aa52b90955ca9a0f660ae4ea335093d6527313133a8a4090910a15cfa468734acc430942f594894bd4b491b31868389d41828d3398d729b21a43612127509a3296688ca1a7528a26e2b295ccbe0e9f25230460954a38685684a9ed42930f660a7ce612983994989425889960c34658b0a6e9f8389f609cdea4a48113e2cd46212fd41d42736687b1fa56a5c41ccb368cb28d2e09584c9cf624eb1a35829f07ec3d2d3d92e4b44c4a1b0a127383a4d7216246b04234b14a60e86a640cb29435327b1fa2547d4353256a4d5f171828c99a11ac10c14692a304fb175c8a08e630653311a245e6e17c569cc9b94bd43888d27e624084ed273dca44a64a8150b3445519509191cd274f817d43614993128498a327130536b983841dea9930409f39c1deab5046b04fa2aa8d107aaa4ce6ad09b25e659491932c4dc1d02a11362047e9828d1f53e1ec38a4d5a304cb50ae6122d4ad051c1ccb508a3609f432d6a4c921568429292fc1d422649f60bd4264a928446b060e9b040a7c49d029b0baa16595a26e8d60ae61acf))
(k 9 15 0x45c11a7caa6ff5089b679cc24ef58b8b116267a543e4c790a4e997fa0c7f88cbfc15525466c7072322aaa22e67f0d93898c1c41dea5cad4465fe24a9b2e60ea196812a5acbd730715a97a232705550d8e9960e41dff6384a4c4341fc24456132f4990d0c186a124a62ab94f8b944424c9f5cc359e10d0f6b99387b39846c54435327b57d2e2f432627c93183819ce715306a60fa98840a654307499270fa98927455430767917132d122e22ea1498d1131454e6a14fbf431cc93d84a929689454a542734f8a32859f07668284c14c62a282969ec8aa4e63a193125a7d51a7c49d424fb3c2d622878a143e2a1ed3b03e9c6c71796a4c22a7d20e608c118293ac71531a343d96331946954f9152aa456332f1194b4fa4549550c5d2626249d828d25556fd5c87c863839829f2ac6795683045d2ab93d87b7e88c973174fc3e97297132c7978b912e7c8ad67d545ccc44ed635c8cf9ba2e93a85964c4ad12ab916250555569412c69f2b5727d0813e89512a8d49ce61f4652d4b0a5572a183a4caa98e2e50731c8cc5d2616a4a9153eae53e142816787ca8456b04b955a8c9da2e1ec9327e52162936380e256c1e768ba4c4a9118a8b50f6951467d1c60e60a7d723047c982ad1fa519155688d60ae557438492d0fa4d542284b996bf424c4b542f94c5fb1d1319781cc9550be45551a3eb05317ec2467893535317e8cf04acb6a7316584fa5c27d6a17d2b31272cf51c64173639696328258eab270319269b50cb63a0c69f15a830f6099b19f4a131a8c568aaac4fa9896349d429384c1dff2b)))))
(br 135
(br 137
(br 121
(k 9 14 0x5095c688a54a8a5509dc3d8de4752d4954a608b0a85254662aa716a59852cb5424951914192974fa971ea9292d46464a7f254b9661eb410792dc3cac683254d47aa332d8a82867f252761ecb316e2d5622bd1b15a3c842544c91af50b750cfd2f2db0a3c244a58c8c17a9a224a908f5246822466a595687729c5792224682974a84aa3256a4412748d052d8abd51e24b61244465227ac54968af2466ac129542ab27a9683e9bc9da42a52829ab054e0faa124248542a507d6893550b056f1b03d60f0907b2c92a57c54c1a085aa3ca708d7a94a5aa5e3a232b0c54c116a9712e939aae45692a5385c9744a9a25c91d2e182b9282952b4235364a95a5c9c6aa12a992dc90a945b8d12e48e2ea5c254d18398252838983498aa34c93e84555b211c44ab251e192c1454305925291424c8a495934113224b074999252849b3492a2a7d242a5409ec8394a2bc9b8aa3441c90a96771d508499fc47b241bd4a25592a705d37a5d6729)
(k 9 15 0x1c4b35cbf44a95a47542254ad578952b45792eb32aa4ba86522ea389eaa12d4af1ea5aa5d7255ca092d4652946a3a475635f142545617a8164952ebd4b55cddd1f070ee4547cc264e1f27314ea590853a4414e912bea611ef5a3c5457a5c7aa964a252f9172276f552885264a51325690a917ca9e3628450abca50af8a9745c95a688afa9cd649c8e94a7c9dc52a9d42737e8f503da44b2ad06b0ae53d0d22d104b9ad1ab90ae2954e54d473ba84245a25088d25d721ad4325a9aa85ea5d04b85753a444d51ab9a98929213d91a2456343a3c3582ab24a494e222a7ca5b4322a60c95ea0c19a915a3a84ad06d9a925a3a648ca424b5eb3bb08909b4a53e441ca58c921569211d542495a341142264164a2ad0f528a84a1942d17c9833517a3694a4d582142688d14ccd5f35315a2b4a11426d7a91d11daaa84d10589c6aa5ac64344a98ebd60e0b14dbd490ab423642a1528d114241bd5833b8d84c91ef5090d0d4a24a7c96522ad0ad2648d24a91a1b4424c834891d042aa71b9abe4e624a96bd492ac32152a8556136710c13264a7d1153ea42ad34423a9b23222a8d1d6aa92a44549f4e21832564a865222b290f98ea434306d48891265f226d82284ad1b44d9213eb06771b0fa4ba2a608369f490c54264fac1a3c961ab7))
(br 102
(k 9 16 0x10b0991e53e8ba068f14268917478d128446ae4f61429f1431714a7ccae12fd07d344ac9a2a1949724a6070709b10ab3638a74f89912a4d942771664db1e161eaa1142a525a68be49e89f23deab38bc6c40cfa4ed1e24471464f58d89720e4b9f41c6aa4790b41c973ec64a9a063e636f54d8b1244991621c525488f94c9e44ed1d4a60e46c53e3639d4c4d899aaccc638e7437ca342be669768adc8394a4b89b244975989746c22a92ac60e4ba3c27cc948962b37a840a370913e3256627d232912e46d2d59d044ca368495e2be7f2115e0974fd04f218f4f64c9425a8db25220f6c71924fa3e82132b51328d90bd52a25c4bacc1e4839ec5d409229f12e235ea11a62d4f29b273cd262ab15c9354a51522b6122a1ed412826584a535512d5a94a24c998a92d15c52a5d3627e850a99755e23c6a4a4b922c54a53b84ee428ea533f16252c2447515a9ac294abd2d32d24578fe46d293d87923caf15e97328b11631525a9f95e9727e4a55e8d9ec1cd0aa53b94749cb3294974dc941ee6a25d154b41b51f25a091b4de42f509dd865a92819693378e8aaa4a9914a649ecb0a344b47d999554966e9f94c1d4226447a842863a28653071254a51d2533b9f89f96a5da2f3)
(br 88
(br 121
(k 8 12 0x6531d4b190c752c848a94a0c756a96a26085362a8f2ad5f2708f4953646463937494855a46c1966e8da9452a4a8dabd4268c745064e2b63a14a7b16a429944283db1d4aada486394932a9493a4245e36959e85a92a9712a478a6a558f070ca2b58ea50ca4f91e638854bace330912e6892a4d9190cb2527626cb39ec86361432fab4952855622c2c9552fa5c4bb4417d161f490d0cf64ba544bacd8e1279ea544ed4d4b9671915241da31d2923e9414a9271a25f42c942f95e59c84a18af9f8af998592be4f1547bd43d9194752e44493a7b09127479273dc652a23a939ed4a46ca6c9c569273d8e31904bd755b1d7a82bdea2be9f3313e4788f57c9e2ab9)
(k 9 14 0x24c88c2cab45c8b8c71370d5b855d3c20f0d5ba6e063448a94fa1ab468a331116645d4b258585298f0b0a54d9073e532b7172ab14a5995f178dc7490a2229eada18c78c885a2f3709557856a1ab74d967358d94317c2dea69b958465fa8da0e9f1828dc2c5687ca331b5089b86adc9ea331799c241567731e9e05f56aac579322bd568ba3e4a42d172ad820f292cce0e11e63c9454d372b060a3d0d4dc0d6e2a6ab14d4d4214919ad7d063e5260c14d95f35a9adc2875392842a7e6b0b125a18c11ee7a1f27749966294c157c5e36f505c9fa4c982454c147d4d3e54509304b917260c0d560f547d4cb91193d51e23d723061b338bc9c0b337a3d2e50c8f2cd8e15e4b98c2c29ec6d4a4b8c1578af0f98d982f547a0c46dea195222b54a5c87a9bd1e4bace2e122831ea12731d5a917c9834315a869ea25d73035590d2e47ca6e2e62e8f12a5c9fa56a3626d5e3d47abe51e5717221a7b56a5c7a94a244a510af5598fd23d72c70ae8d88ebd5723d4b92125c91d7a95d1e23af514a7aa545991eb9638af17c478b9638fc214f53e9225c88f4d95e1b07499073044cc934d8a53d4489ea2854a571a26541c6c25ca51223ea0d5ac70da578f5106915688d1f46d20e60995370d0ca4296a25c52445953518ec1cc17aa3d6f3b))
(br 74
(k 9 15 0x598f92cdea57a641cd5aa508d284e61a250c6dea223095e85cd0c7eccc9ea122ce9e11a3cc84a17ac6d4a7b0a53e47ca3caf9384de22a1942a53e4ae10d2ceef3d2aa869429e95c9e8a17a8b5234a15ca3c3e4f246abe0e1ed072cc88932a5638f91612854a294f57cc6c7e8889f3094355a77086a7af9848599f31b7aa3c20cb321af98dabe2e930b9a1847bd509a9847bd425ca184bf44952d7a9194b61307998a120e7912988ae4f58187905994b3d8bc24294f9142b38bbd6369f0a52e4f5223090b93d4f62bc96bd5f2534f552c6ea64fd1507931d3256a94242a75282454ead849eaf908bc2450bd4f6243093d54a22f090eef57cc6e861321655aa51fa25d1549e22b924af581aac4c91956890a32ad52811f2bacc4572484638a59b93731e331b16690a5a25e571184915464559320e62ad5f5947c941434d3d94a7c92531d671b7ac2c499566393e1dd5e25d0720e63ae42365a234a19488d25c94a86320f246cf463c6642a59d81ed07a0a7c1c62a92d6425cd1ac9254f5224f54b2d24a8c93d29b1928652464972955645572af93846ca5210a15b6529a883db682b9222a092d4a54150850ca60f5505594e4f9e4c9a68ab28288af49f4b9111372e68327088a349fadca60e26e910f246c4446c854a27c3da0e4cb24b559cf455992325415084ed8e55d94b515e5ca7d2e204912854a1434d2669bd060e2f4932a6c92a653d539ba7d67198489e97c9b25b43107398b52fa3c4f88ca5b71558ab0c7599567b64a44a7a6e4de5a0be57cd49a9934b8ca8446b4431d66508b32852626e93a3c8cae53e25a971274b5431555d0455850c5532294d21431b31c39aacf61b497295154688ad0d3e22aaba0c85eaf3)
(br 144
(k 8 12 0x182f31112de068d9494f5e71d092a842dd424cb442de36ad85849e2a8ca4aa125223ab7509154688aadcf2ad79abc608498e6a1adc42c6c21632f35081ce3679a8735568f32cd6b091e62dc59bce32136f32cc5593b46d0c7990323a93bcece3cd1b27653d1aab29e5d4e6c7a19e55a03baae86ad0a7aae06c112581925217614de86b713b8ca4b1b0ad398ca55a6e8ca4a11b3b4749dadcd6f350a94a194355863d0e760a1a9556ad13b45adc529364ed415093e2b450a9556c18181cd42a18990939fa8452d0e3ab712624ca53056f3b04fb04f9a184f9842656b3d59c5e3607b9fa844fad48d0a123d2e0e6a1528a160cdc4c94a27ab35a860cdd3b4fd4246c6c5683ca9cb352b1c5395a478a550aade6f5)
(k 9 15 0x7a9a22bcf559a645ca9499966132b529452b06a69f1ea5c8d12e4c1296361ead12e6862e47a88d5cb0606ab1ea304a59d88da94c12be9da1b334d84291af568adc6096a2cd4a2341c51e59ad4a5156c17a8c168827d828d11a2349f60a9572f317226e38ab50716a5cc461241c4fb05ea20e424a55bd0c52a4c5c98252c5c15b092bcb93d4f6608f552d4e363042b612b720e1830d5bcec3e4a5568b9294f560c5e662b52713e21b075ba6c53d5aa510d2529f60a0e88ae48389f60bd6061c47d16a52982f516a3d54a60a6c3066a424b24257a2233752ab42b4c19a9ea5a850cf7113054ab9172265ead17982b8ef1b0ad1f494a850d84adc7aa220a155bd64a223095b9194347c94b0914a24441a85564cbd6375321a212a10a184c356e928b783ccc638f58d96e294c12127a9727b27c8494a0eead7abe62e26e1dd5663bd48aae6174315a50894a32ad232a15287d1224dd4aad12254d3752a84d19388392e244aac454aad09f2ac812963229c3a94a7baaa861231c991412caac608aba0a9c4c88ccdd3550556a1345ea2443ba347aa5c9d92e252c12ab1146a944a5354569e183554d460c564e9f5cbce9679))))))
(br 100
(br 74
(br 131
(k 9 16 0x9490d3dcbc50906cf09752d3792bcc4eccf26ef38c951504679e67d9293b33e1a0e72520699ca467a16c709f266cf42ec70d21663cb431e1657d4b67c6e629b07b3cccf968278ce0f657d1f25a0b3e3633c67c0d2746c3e8799ed232d94c4c27ccf8d87988da84f64fd565212f50b3cf30ae63a370b2064bccf0ce96d85315992946d427b1299993781833c2c39c5e369f928cf039a84b0c4e5e7b28e8ba528da7c8d98f0b8cb348b88b89fa3de611eb1285264f99f371628599e5049fac5e6c792a1a1434126681a7e521e7131310cea185a52732268590b218b3a26a11c4b245c8b99f1322e89c2ec213f9293d8ba276179a3c79a16c79695f0a19694b98a720f73146c2c24c9f398a727c97178dbd44ed067995527e27cb1a8cc498a530d99850907550a789cc423e261628f41c66362047104f99e8fb09515856738bd423e26799021c4b09e68f48c649488311e3dc4cf38c87344ca0bcc2cac2837aa8452de689cc65aff2329491963a1a4dc598735088558a3cc718e869039bcbd2614b86cbd3e4cc7321a1f2589fc979d89f2cce6630a139a4e2e27c8ca842865619d194c53d8da0c19a352e64b1ed1e1ed3e4c50d4bccdfe08f31deb2d0b18b8b193cf411aa0d55432913f89a6e639177f95525d3794cc411f759b8a123ca725e93a96977f89daccb163c65e709)
(k 9 15 0x10b3fc4dd664de6309161485317fa122cccf4dc34868c717547820ace8f96bd4cd858f50f667b36061ec2a83da0ccecf2166787aa1acf2ae4e908972cc4b96667bd65a8f89c947aa12424f5859091f2f58b94b162837f8369253d5f3271f23d567174f9312ac98c2c98bfd8e19a98c0c57e62ff6792f42c7fa7c4859a285ea33455bfc859fe539374fbd6626d02ae629f938849ff4b53898bfccd639ec27e1213ea17aacc869317fb3d321b4f91f31333455a165d4cd3d955435f245c4f5264fcdd67092529695f0cf552572d988ab2628ba0e7a44ca6a0e32ff1fe858930ab85cc4da53493a0cab3d90b45d6645c4f9564962f5f7cbd51f1b09f868cf4d90313e6791b8bc344352e2456646d630b7a89d9294365f2709f8bbe42453e1229f8bacc8b8f6267294fa5e1223c81a7c49ea6819ec33a2ef90838ba3681b3dfecb0cd92a627a93126ecd90818eb39283db1e62cd0b392a324651711e639572d1173f8b363c6e62f58584656140956974848ca528d9612844fd27479574196bd62601ed573d8da272925a898c729d5f2ae373123693a7eb3826ecb2d98c841f4691214be5a938a12ae367ba6833c6c468ab3dcb6621432d18f1b67c65fe4dd2726e7726e63ac49b879938ee2658eab1734798e2327a91f271dd420f54c4f34b5389fb1c98873a6c9d567b22e54d3d15e6e44d170999ecdd1e2528dd2d4e484712445b29f3763acc5849b9891345c89a2f5f163339e893c5c55a53137a8490ae999c4559fe8524e4dd2f49caf4d8ca5e12f3))
(br 80
(k 9 19 0x86c0c328fd41d0342c74514ca46473434ea0e7350e679c650b090b7428ea4750d81842c65e6ff2ca1f259a073122e678eb0da28f94364a5d0b73a8859e6774650a183450ee8ca14fa1941e73132a32850855b99653d2b609e67d7f860a36799d46596e3fc46c2d8279994869450ee7d85c955e1f492945235826516e7516e854dc8443582304fd0af369fb5516e7e91733d83453287cc6cf325296c1dea21ac11fefd0b9a967b60d142dd1b90907136cf548f333d074085b994609dc9b86c9419e799765a4b529368b73cd5286bd4fa1ecaf2dc8f2cc4d95e2be4a7e982771330d21a911fa609b44c8c11b51e1b56e7313623c93af99c23e2e25a92b3e0e3f4c13b8f323c3f4daff4352e25c6d0c1469cd6e6b24a83a3616e60d3d0d3e896c1c8d90d5b91f25166839f2fd11e4b8eec14887b13260aac25c863dadd5e22ec141c6094b83adce64f256328ee25c911f21ee0eaf92860d144b8f336cb5ea5d3a8b725c8d8972ad220ee7b3e91c41de6558f90b23bb056e7307741d459890708f54a464a125a2be5ea5d42c4c4d49f8d9074d86320f173cd5e11b909022dd0786c948d9fe850b786bd4fab1025e99c65293d90b3fccf38c1c46e52f30a7979e68b831bfe0efd3282ce2efd41c26b09798cf1369f8da0f3123683c650a44c3cc40c5ccab31663d9e646d9f030f64b832a36f359c2c266cf3cc4ccf64fca6920cf8d8f39bd4446d334f9e646d9f2940c1e4a24a33c39a7e6e7f87b27e530712d83a1249484c5e6e44dfe1b53594bcc9687b20e41cf68f13e852c84fa166a42d292171936c6deacd)
(br 122
(k 8 14 0x7f99f0746c3cd5e4bb2c838991ecc18d91b4250779a9c1ff33839e68d9072a2989831b2124952783bcd4e424579334fc5d1b11a5ac3596256999e7071e63ce5a99c5c3d90d0833cd4e6d98853a0e0e608f327d671b35cf47991b7c99e46c11a712665aff0b52c9528f8398220e41d6a3cd1a7116e2de0e41de6911323db054e11e0f72983a361ec8f46de691132798f6c159c4c4c8496630b44d035b90b44de608d2456ef98d84a6263e636b711b98c2c1f5229f8381b4f98da0e8ba3427d1e131369317cc6d6e9112246d0398a654e46c22685cb5e627e369159b343e63624c4f9fe71838839f31b5b92525c92a4f31799252630d6084951e799827d10745e663cd8e27e36855984793e851314360e45c8bc6df28d0b223cffa494d4ed17869f596b1)
(k 9 16 0x22617a14f1336a6489a12c132d549c8bd11b44d36ff1214dc2d834516240c4bc253d41d664853685023e0f135986b2c41ac8f33cf92cd313a8cf2cc96cc45bb057b134d885cc42f56f0733c17a9983a9c48832a4c9b58acd9a162151a7ac62e3cc489631789acc66846e829b89b3c33e26c1079932655985bc4d4e13e79acc89b05370309b4b8319322dd7a9b60819b1b2bcc12b8ce4bd3c9096266a6d670b19a44d5248857e531333502226a90d63ca2691a094910b1ec9f66af66216eaf16f13608a946cc758c1cfb251074d88d136b5849fe2d425ccf48acc1674f3a90a46cff5aa6e26079c1d6a9b5890b33c4be668d99e46cc785c1c1feb546a9c7ea0e8592f42ccf8dacd9a1625b9e611b5b96b1311b5bb349d8c679ac60e2459e9b0912d5fe9888f071899e68d2460ea71134096a5887eb3522b332889adc9cbcc5bb3c999e63fc71237252162642c99a7d9a4956307079c1e4aa70b119b1b8593144c4896242c25e63cc8dc4c27d22cd18e4e51e4fac60e44c8999a9118eb17eaccfb1903cad4993995e1565ba5e654889181848d841b4ca990fa4fcf948adcaa9322dc7b3eb06260ca99132af1133a91332a444265e90962306267d59841d6b090b58499442532589f4598929f53e58a4427cfa132659ea420c66558abd9633cc115460846e265538af444d822164fd2cb125c90962b32264851385b04cf929f416325234bd33d1e33d96226912c56e41c85acccf4c897a0419e5bc4ea6588cf2dc6f9783c9633144d45859f444eaa18ccfa2a35826516e244993ca42264b7899d41e6664de361e5961e56e11b5bcc5322128ec1c4be6e44c5bc6e973138ad5370d))))
(br 140
(br 137
(br 85
(k 7 12 0x1222854b1524e4b59e505478abd42b56e33e4e4d42856f3b7a852a342854a5c9ec569312bc41a44a5468a5214ada0addff1b11e5bc4484a5a9382227b4acb4494b796a854a135b3d2c538a15bd3c2865b571295c9534728ea0c9e2a2ae55e3693d94295721c485509570f6a72bd2a7398bcc5c8b9172cf28315142a5b289517254d1715f414a9ac24f418aa8429572509a254d414acc4e6fd)
(br 90
(k 7 13 0xcf44452bcc498715b99e4552d49de649e222f45b99e7507acfd09a0a4c8120e424f55b9e63359e8d1eab1b0a3c2b41d4814795b0708f83a4f114991549de64442048d47c1c4b8469028f93bcd9eb922a2f433cce49cc4349020d2b738cb60e4d48a94a67c8438cb5e6ff14a29c8f5e9271dc23e770749852c9c59890a151152a9de65052f0db5306d9894a83cec52bcc38af56e444b70b3a0c1d9f1b)
(br 75
(k 7 11 0x41d2625e7b24e761faa12ce2e3f59eb912d838ab99c5297a4acb5faff22279850a4cb73cc7996ef594850adc1d5424a8a11ec718ac1c508b1908a18abcc8aab5fe2b48a92707444254f5939358abcd7231099c5cb7838a1295e62dc19e3da5522bd1e62462eb1478bd4a450cb438a428abcc2c4b622a4aac4e2fd7f90b22aff14b170939da2e67bf452c449aa2a7e91193bcd7247)
(br 80
(k 9 14 0xff0fd3387b3fe0f3b12583c5c49d2f8a8b090b6598bcc7f90b1fa2a6a78dbfd0a42ca48b290bfd5a0fd5385c65b4b20e0f3b1fe83ca420e0e7ec5cf629c41cfe1ed4e22ea3a527b3bd2c4293b51c253491b54e3fd2cf6470ad214ee53845904ce6f79a944a4f30ff42e2b5f1e677ab92917294a82f3938b31e7318b894bfc38cec5069e9fa765b25253d3f7fa0c85906771722829539a3e0e9315e4bd570a596d2dfe22a5290b4121298cd41454b9a957a0bcc9886d83cee3622af511541ebe97a52505e61b53f12615d07079dc6c3d9264d8469227b0fa9323833c543acfd06ffa78fd1fa750b236a144d6367f88d7987ac6ca5bfcea3d653152163fec611b2da595f4ee370710b2c8af3691b90a94e6b707d40a4a08d1264dd3dfeb78d947141a7a96b724b277992f25f334ec9dd2c2b4669c4ca2cc8d9c52a2dcad52894d852f297418aa4b4f12d7f88f19c715c8b9abf3b8dd960ecf)
(k 9 15 0x8f2dc1eb1ba78ea7b0957e9a2255622122564ef312afd5ccc4144b156850531af94eff8d8ff7e8a91fe9491ead5b847ab493ae49785c91e62b179c542bc8f9da2e14b98c55e6152730ad5791e5b162255a22c572474993f11c4c5ff4b5bc1c538a70e69b5b89dc1ca720f0b45c5c8b93b8492e48153bcc4ed294d8909f55ab7a59291731716e5694e5cbccde3f485c4488bcc4456e79a9c88ae48ea5152529721e683a54b9b090946c8d9a2a3388d12e4688e2957e8ff46ca09a27d11b90a3d5acf1663f54a41c7ea0e8120e599628f3d88f445078593b1ec38af49da2a98bf44b6ca4ed62214ad528b13dc1dfe26259c5c23d3f0afa794f59d5fb2c6e760e33b4fdff07499334fc8aa7f5307196896a634b7ebfc7aca494931a988394b659d8bd2c411a58cc6961a23e9168315277072a6a09414eecaa5af8a0c541f4af9dc1e9e54caacee7f1b5b854d46bd13352e0e54d46951665196ea51662cc9547ab59e83)))))
(br 121
(br 88
(k 9 16 0x26c57a542be967b09b1dd551726b16f5ba7893d559615a4abfc93a76c7116b923863a5463b2cb998a9452d398d84798e5bc2e6616e5e15e47d9e4f1504a95aff2e43fb1caaa3caf939551c4852561231c1c66247ae497bfe2b072669d8af9392f14a8ac9e1226c8a92aaf478b70ee5bd2e36237312368acbc454e33329b2712f49cda529314abf57216e83cec2dcbc8d8b620e7f2bc9fa5cc5fe26c33ae442bd451cce3f51b49d4f3b84099c854f8ff5ba966ea112a46c3f8e2ff4d89b0b090b373fa9542424f549c4266f0747ad47a8f59391b17250c9e2a1394690a5126e0774a97c4a9426d93a4d1798aac58c9f2d61218f2110a5aa97079d847cec2d5370b9987ec748aae42e52709978851fa426c66724c4c5fa294f54c6433b1272f7f94d11eaf1ea5288f2850a510ff569315c8b950a4c408574788f2547e90aa17f8a525572679389b9730914a3d5732727a9ca62ff12a508f51949547abe2e97)
(br 74
(k 9 14 0x40c54578d17fa12345112233110268a3d730720e1fb375c9ea4b51b11c569474b12d2bcddfecf262222471fe9b99caa8fd44662c73092d1fa88cf44bd330cf3bb0852e5b3b49e235540a947aa127fa4e08f40bfcb9838f5102b9599113d42391eff67ad4167419b9ea17dfe1d4611dd7241c40c249bbd48da127e8ce93ae4a5abca5a62297278a92f49d3725b4b83bfd3e26693ae452e4e4b66eff678939173f86d4954e3bd2c92a5e858ab9fe9f9b99c7fa4e52d5e33b2d4aa1088d8d4a2e536578af33c85a4210263c2d11969faa59d93127dea32cb931c810ae3d98e40af49f848889e427d227a94b2d0815ec244a4b94fabe4e4dd270f623a942b9a24bd02bd2ae17ca1968533e89ed8d530d6299f4989432d938a11f52d9b9794c4a18ba7dfe9712e25a9bc2496cc6163d5093fc7f95e97212908a196a9490cc62e3d5090f61ed8eff127318d8849ec7a9725054d8495c7a92246d7253511529b498a2a2cf41a6abe4eab)
(k 9 14 0x4c4166612054a23cb35ac2426d4a5a88b14a57a347d23d5aff17a32d4a12e4259e1c62ab917265a951a424b95a8b90cb3a8fa5ac243f5090ce4bbfcea5aa7c45d3e4b86f25cf64247d4284fcdc9733a954219e8d12255af47e92d46e2232cb94b956a52125cad67a25cab2848b93749c76b50cb5287d1c455a1542ff909ac4c6364cc4bc9e0e14a5ac9c2d4de295571b7f88d2f45eab498a94b58487d12ebd14ab532cd111a2949722e9f358a5988fab914a45c5119e3dd3d2225c68a36aa2f48aa34faad12d7f88119e18c7b52bfea62b4ab2127fade822e4528fa42c248b8853e8351c65aff4f8f54249dcb616a1a5863a62a522ab914256893204ad2d5364dcc75285354298c55730708d27d721f54a5a95a24ca510a52a05430916a41c97509151f42e4ea42a844790750ad53e5e87d2b4409274b692a152bfe5e14b310cf5696a2848527aad24e638a129e374d52c243e852a6c8f5a8a54bc8a92f49e9a9f29b415091511a7a8d2cf11a97a955aff909e48a96652a0e2f4b9296624bc4b93185cce3a2cdea4b411eb34d531b1c5c599422f51e12e932957263cbc2d4bd478976388ba0e5a8b54ba4c40a95733325e4c4678cf50cd6be2dcc799c6e12172ab156a144412ebd4d87d23d5a16a9f262ab29452a057233cab22a67a0543090b92d852b1cb91729f4ba9707938b91726b15a13e4097b272424097b2f4b9f425e5e156a912ebd938a78da3c1267d21467a36ca5a833c550733d5214f1541c970facf40a85fea3)))
(br 133
(br 81
(k 8 13 0x55a94294ab9fa3699ae499c748dc249982454a55d5d177a95118f2d46e6251e127318e142b78a84993eb918ecd8386397aad2e4950ab4acc4419f54a14b1d1970921a5598ef53348b85f55ae52f6321241c41942b78d88b89f25cb73a962f5869171427714d8ba5d72254b91730d22aa116e8bcc5574f06528886a5cc62044b98d4a102975e8a14c4650cabd17b0d17ac75ba6c4567257c83a68529beae63841af420e9aa15b80fa5320c8f9fce4a4cbd2e2849717b3146c9889f136bd4794217a4acc4a1a5cb60eff)
(k 9 15 0x10924d6ea116eb50a165a9416ab94f8b9284f614a9b14a1de36a1429310faa534426ce61d4a6a9506a15b91520e8a9cc7fa121dc3eade368320f335685bc54284b94fc1c50a94849733314a4241f69aff2954241c7b29465a5d72939792532c849feb7136b51fe84956ad039d356e156b75087fa85961074d56a9642791664184bcee22236914452112e5999d175688ba0c976582d9cc83ccc2e48e5aacc998b959a5d3e45cc718e4ed313fd099b85c9370731cb72f08f14a4d99cc78d88323d5a26cb925aff83d9d2641c84acc568f6b3a0c5691e40a22975e88aab5110ee63c6d56952224555a285963fd312948388f2adea16f3941dff154244c4ff839313d53b14d54d1e515bc6d064fc31e76a6a949dc1c2dec7311964c63612f6397c2426ef553e9a2b48faf88f5589aa631bb39093fc2e52f6397c541f5fe4d95e31d4b21498cb12547a5c4bd5a5b93b65cfc2ab1b849eb1519631cb78dcc42f51798857c34c715e8f2e67707998651093d6768f11b7a9365ca845c9ea84a5d66b10fa50966284ee6385889f4285ca84f7330a12be36285fe8318e27d72b383811eae2958e83a3483a0c0a2a563a5c529078d8935c8b12958f3107b20c975293e45c9749a84126b913e49cdd42418b927d2eb36587d1712f6673120e41cfa24c9da34534a23a97a8398c6c1cd1ac70ca2c8e22348da0c589c662cb1624890746b456ecd))
(br 141
(br 85
(k 7 10 0xaf2a629e76b914a2444aae450a964e29452972a32a649a54b198bf42c5319dbd45b890a854a678b928442ac45ca8ca22833d14b2122a9398eb149c245b8a522b630f2152c74a9ec4aa3463ac50631c90adcb1498c72dd46ff)
(k 9 16 0x2845297a6f0de8684a99aa507ba694a8306d29562669be4e484cd0b53d4aeb12127ea945052a66962b39b841ac44d996a519ab3638a09424dd5f46965505069508faf8c71364894a5741ac60e14d2f6629b22a988b537ae42be95988669bd3749d42fd0ce2f64e14f5362a52cdcee2958f0997a4c0cd19a4aa85fb313d6ae424cd5385899aa52bc2d4a11e696588a1669b64e19b1512a3ea62a524e2c4959891512a42d359aa117a2464e5cc341d4bd3e88a94a59cdccf0997a7c7e8b1838b12843c88358c1d4a28d073f4bd2c4979624ee0eb5162af146162a17ea966222a912c4a50b268a3403eac438d54d141a367707668b1294ad0855897a454b15694a8310711e5f38ad43981d4518acd6be4d449cbe9a484b19da86122c4cd1ec24c3da0d633b0b19dc35eab70a19888d4bd722e4a515593a629528c389724ab35fa1e42ce973149ca5cec9db360e28ccd09f38ae490ab45c8e256ad4126b797a426692751a8612cf0b739858c1c4699e66962b7136c74982c48d47c1cc7142b7518af27c4db1ca72d45b94ea10a9254ad2b95e8387d1ad6e41cb75a89f29c4fc1c46add42730758396a20ecf0752f8c6b750a8e9614150a9452a0e8d19e27c539cc5a94b3d3c8cf13e5398d2b5307134467a0eb52852a5ce422d4a166a4c8e14e4f9e44fb349099a938cd539cc4d95a2c51e2c4cd5085eac450b364e14acb63a4c33d8e19e8f19ea120a8cde27e8aa9a953345352b0731c46942242ad2d4f222a9166850aa546b71074a9461464a89166c56a6bd0a2508812444a99aa12289529cb728dea29ab790a944fd6e838989159c9159aadc8a89398b1c2733f5b931638852960f3b2884ab1cb2aab075eac506ff))
(br 153
(k 8 13 0x5192b171666587b0e2cf25cb35851e45ccb11ead5c98f2f2766785aae4af8b8cf12252d722555e2bd6317658cf244509631d07150962b90a1598a167848c5d2f0997c344bd2619b1519a4a8952c4cd8a966a1252974f8cd5b83366ea125c4f92e254cd57ace2e49d0924e95172cd67bf447a523341e64e28e13416786793f0913167a5421ab74d97233e12a313e5eac44792911aaf4f850c259ecda3859b3cc724e84c3421a7948a124a59a5c96c1e463b34b1c257a49e5297978b090a2bd63310cd2c69252d633989557c262e1ec5494a50adca085c94a97979e43d8c720d2652c8367a544a52e2e4c723d1acd16e5797212266a0d8e1c4b347ac67707)
(k 9 14 0x8d1bc2854a4b60eb709b254a15289696a956782dd427b1093f542a531d4c4f495142cd485fe26215e0eff588b12624854a484cd2c67eff0f258846cb59b075b8285ff534f5211ea4d8939fb5352a559e830838b962106a52841fb6f41a0e9567acc528b52945a94aa19788d1ff2d425272129398f2f4a87ac34568b52554252bfe420cf572dc7e906c7213172130720e20d8e47c9d6249c93bf4478a550bfd9a930a11425c8a152d8c284932ad7225c832ac32e96a125f3152a544d8a12ac9712655c557206750a62b952ac48b8b150a3a45c2965aab9385c94aab4be62a3163aa94a58e2a2e4a3172934b8c70ceb741897a2e93252214a5a69298aa7d42cd7e8cf19b3b45cb1898a95153987d23c8bae4c75188aadc5ca5d3f0ca4a8fa38b1d272f12612655a854a2ac4fb344aac52f98bf612121529272f142669634fe424265e25d539cadc24d624b52720d4a20d9e33d1e2be41ac66219f0919b2d14a7314a4859e8319a90a5e9350b2cb18cb1ec294935092f2f4a849cc5620952869a970b199d42a566bf497a722548f0b92dca527cbd4b9f42dcf6a1a693f32ca9ce59e3f44a8c741d2d2f0a52d69b2198a8dff2b))))))
(br 90
(br 150
(k 9 14 0xcd67bfc485e688961282ff83871205670919626c4cb360e1c49f09f83b351e27c5e9330b20e27e164cb36365590b069184715187326d331b29a46d0b5187199a27071263e48f33d32cb7fcc4979e683926297074f8772927cc1d6e1e69f0f384867858f342c9f83a6441e3a23e1241d0b24251c6c42d331398add36485610791ab2cb722642e6e4c636995288bb2c44d37b0bcc98c2c16140bcd3211e992059e2c2f34fc1d9a16e71107848418e647547077ca64535616589f2dc9929429499338a35ba6e3612b1383cc5fea11317f90b8892f262ff0a53b92b4bc2d460b38ba4c3ca5ecf19eff0a2889664b94b0b65825e5e4a8888792046b1311b3d276205118ba551e077af92f0b2171751a4c4c616166a33a8934cca307399ace2e9f1264a92f1422cd02cd222952c288c4d1ecf83ae4468f228c51996799884ce2e2de370711e5bc2c1971713f1b4abfc89d04c22dc46bcc5989f2ad1e5b8ff658952cde65d9087c97423aa0976270713342cba2669b86d3e69a5d8da7c41cbaa3216a08733fd3e529464785f1cc39a7cbaf302ec4d1e17506b7508a30a38bc1c4bbcc03f39a85061cc98bfd1a484cd11b1347adc89a624baace246d1345c146ff83866be63616f1b3fc8f65966455071971742c4dc6d2b3111d898f38b9178d84dc6c8d9e68f7fc84838f3478519f3073cdfe48490a96f98da8532f5)
(br 165
(k 9 15 0x1110f33fe0e27d670921607384839a659a9f20ecf8d95646c44d1551a3665d65ff3111314a41dfe20d6f1b9888dc2c8dbfe4227cb746c65a0e79a36a513183b3422c4d94689c6e62ff8a8f312745d96839e6810f34f8f941d6e73041adce6256b732d077f854d0a4ca7c3b93e3f916cf10a5bce6b78dcc43fe66898ff2dccf958f3938679c43aadc8396e998dd5612a1008b13d33432856e679cc3e686ab849094845ba85fead08ba13215b85b9e7090a184c5c2de2b0b9b8b128422d432122b317f8a722a50e42ad55842c8451a17312421464abfe62991fe79a2e42ceeb115a53aac10aa18aa720b250a94f990873216a98c651a148b1fe858ff7ca0e62b78dbd40e228d036123633d9622d5b4120f318a85291a5113ea11563cd074f91a710a727c9712e5d79859a7d4665a061246c8dcf485856c9de7550da4acc622b91465687ca856e658b727e0e22e990f98daac21471166998da0e9f11541ce226542b7848ff42c65ac48d95aab11328c42ac6364ee42b77a88daf4991532b97a25d62ff222838a9a14a9a66369f2420e30926284c86660b10e67998d4c98a8e3646e26b74d83a89741d02a32ad730d)
(br 155
(k 9 16 0xcb25e90ab44c4b321a266636397a848a81fe5e9327e0e23683a7d669524220f0919683c348199683cc52a455075088ad04a10f367c855aff1663c8b148483c75095088392e27d67094a8b72a2889e44f96e7fa77211098a90323a9383ac4545217f84f9c441ce2b184a561a42c86c6c2dc993cc0c206ff4c827c0d6f2116e65a0e4ed0b2dc908da998d82f6061e5268f27631b2ca9a2246adc499035b9330f245c0e8e9986ac43191146d7a2367fa16572369f4ca56629b04ccc62a5261210b15425621e6850ff2ba6642a521a4359611b4fd444bc249ca83150cf6590b216932ac9f8dcc52a24e24cb78aa3a8bc1c2561223c534b7265370d0be9598c6c4aa3af31e622e774989b5b85ba6e2a0c6831dd4acb5894333cb7093295fe4ad4340d6e58d3350d9ecb026ca15ba96768bc6c3fd2e2854a4259ef390bd4838791c48184a1a11e35c6e221968b9172accf27e370d10740c2456c549da2e4f9566792779c452a42c95d8c478254ae4ba4d962c31779c248a89388c0c09584a1a670be529dd2645cf34f99f1b97ae43cc9f8da2e33c5999ef39090723481a168390341cae99989032128589367c6c1be167f8ff0ba32c2526cb0992b87345d3e4759f07084d263a40e42f350840c241448184b2c4ba3af311784a0e41d0979a7c509021028f8384f9270979b3d723cd0733c8b90b8dcc44c62e6786d262954cc543fd1765a3625ccf79c85eacd)
(k 9 13 0x2c2204b3090b384b3488883a4c9f33c49a0e3629a83a4ccf2c5fe55cc448479c76062dc98a6ccd858b73ce2614b154760e1e6cd1cc41d6e3cccf66890a4f4d4da3e124551d20e5bc24498854f8cd678a511342a6d6f318d88ec1c4bc5b99f1342a9b317fa842dcab33cb32083aadd4246c3e4b341e268f089c6d424752144d1eb74d830a428f2425912e5b99ea17fab43ce2644e421e72741c8393349de69f12150adc44d0730a345b8958388ac9d1d485e6b1478ad0f258a3c32c89bce425911512b0365cc444e0e485e6a17f87955bd433c67b2cf327b07166658977995f4ec9f3ce0e5d20f3920e67ab63a1e6a104ac1e5f4d10740ce4468f2ad8a824cab3c907469441e49225c1de0e4ba4cbaa109f1968391379a5cba81848750d68d1e46788d79889aad1e6d25e24cab33e269eaa41ac8f898678a759c6e7a810be5993b3ce0e2174d3cd3e25c8108f073cd9e4c52755a5622b9))))
(br 85
(br 150
(k 9 15 0x24299048c6cd63c86d89b054af512b3a8fd3ccca0a32de56750a3aa8a33ce62657f8b70caa34881dcea3290b92931495e7215785b9fa652bc0735b9d65629c5553139adccaff89885b051b3cc7f84c51aff8d88d79c848b90b5b8ee46a8ca1a824959e2826d1dd83137a90b46c3e63685b043fe5685adc7fa16f30329eb1b3cd3221683608835bc847e92142cf54c9170da329eaa71dd82234770e6234daf55bc4d4aa111b7ea161aca14c50b8990b44d5e42d137ab44aa9a242d8245d111ea52c6e7a14b111313294afd1024591e1dc9752847c5c971dcd146b06263d44acf547c5c859dc4ba9546b922e7fa1229498c25fa0a398a94989431eca352c2447946b9888f514650c8f5788f11e5dcee4b94363a8deb2507b5297284897146c798c461619efd2627cabc9883bcc616285317ea94276939edfab9047d4da228e2e285372727cd0c3b98f3185bd43e54f7a89911ecf9e8a398bfe360f6ff1173da821469785c944b87b2949885d5ca5e1311053a94cf39bf6260a1266630907b3fc979891368a4489a168a92e1e47711e3ba849998abc49d423fc57c2e620ee539222f89957a862a4bbd4988c74c91148525242f524a7a8eea10aa444da1b45531d33313da95e695)
(br 160
(br 137
(k 9 13 0x4954ac10f635a6212e244f6b14788f33c9891e77498912bc57ac451a968611e3cd5f271dd529505d4891146c4894a39a4c1cdea2dc7ca9d2748839adca724a21757909dd4b432cab4254c17a8a92555e2dcf3097519154fca75bc9450d2afd28653b040f667c9515a1ab522d111e0ea46cc49892e5d7992746c93a368f08f8a83ba4ef567d0d5a09547cac5292b310ea4a94a67c9e2249c2c83ba34d6479444d62b59131819358d832a2c3ba362a555153d64f4360ae492915798af7e88f608fd494929834f0a5928f9304a57ecac39ab45698257b441a236b06862be4a79bd64e3cc79cfc4a531609fb030f560a36929fa2e4f579c9c496163cd2524ac17ad5cee10b1b183592128d98224ac1a79a3435389323454a150926292909454176072522892c5616911a23b86546abcac94f2b686a524a21642253438492557bd56ea1)
(k 9 15 0x12117256a7e4c498abc4a8b2ad3443a94d1a3314aae62206592a442c662af2844a875254ee32ae45cab4a4bd62a27a3a92ab9292aa91530686ad0ca17c7b304ee568c17aa8613271272544aa94b98888f25451a845c89f9f3554c52b1105f4a9ea1467a93d90ab4b7528b749df21eb2117220deb2760d0e132b15e1d4955c8a52bdf214228da32712a50a944dc68a7b274aabdfa2949b9273102cd3c2c9ceaa26f6114a4dce659a1ab42dd37aa8b125662a129a9e94e2b447cf66eb9848589475516ea112739926d12e42e4956782cab4b952cf44acc5ff1b1724fd314a8b92863a15a50c943cd7223ca10bf434955ab1163a1a4a1dcb934662a329eb195e50e62958a850c945c9a33115a6897292a62a315e63ac410a79cc4a59b8ff63a5636063d0d4aad0ee24aaf106a55ba842555ed190c2c518909e55a34449de6a14a87a96ea1146d123a928591ea92a3d62304938f2cf9eab4444b3c967e444369272128db1cf7439899e2b4ff3d62a9548814f3dd0e42ad29e51e627e94614f4356a5414f3bab4a7b04b790a854a24e9ba548a8ea0ee344db3149d2a26295a7693a54f711036cc4974552a4f4a99ac93d0cf61dc974c4baf322a33e7a45562ad2228db04a792e42452c74f593a8d7303))
(k 8 14 0x15346d0311af31e610a52c45098d8ad29488ae6060835b8b93d531426870b172424d12e53e15a3b9cc579ea2b54a8385c6c4c6162e6221644bae4a184bce96791037a95e5491a304ff0f246bd4a1a955a046b04cf23aa584c6d03212305ea2354af350c84688939c4a19e6791e645d2511147c6d27608889662a91568204778aa3c3d52ef32568191d7989724d1b23c47d0e2aad5cac47ea123d5094784c55e5691e4c623158587709f2e4da2b4be2b54b4321606895cda88cc4974552226311455728f818993f44c6128881e6ab090e6579273185a2f1510b3f55e42c8d5c89f23498c2dea6d02398f0b4ca947eb3e362c42864cc9cf29f42c22f314457242dea7f9b442522445175ca5c1e52e3ba95e695)))
(br 80
(br 155
(br 88
(k 8 14 0x572dc569961c4ad839074792e1f46d5ba4c978778d9071fb037f90729acb20e8a915529ea7fab48abf5262123f4851fa6d98c6c7fa07211ea8495e7f909a6c556e5116e3f48ea2b077f87f27c4c4da11a328db318aa6c1b64a3fc9f8ab36060da9b12af50dacd4989b59a644d903424fd12f079d8fd32d1b12f5cc1d3e13b3ebd4b1a76a50a5308da3d61a1e4ca9b2bd6e2370923684cec4555a65a6c92a2a45596af8598c329664c5498a8596631b2dc24ccb077a883acc7ea4d9a214ad16649d3c8da12495fa5bced4a26684a2b0732ca8bf5722949309383ccdfe14a1dd1a8320e1f56e6598d5f1722e216f58d8f546c45d553d52b31848a4a1498909a4a94f58e9092caff1fea50ff4b94af59086d19483bd48da162ce06204a89960ecd1274850224e40d452132a964af3)
(br 102
(k 8 13 0x2167fa14cb19626d07338a7936670cacb37bcc22a41a0657859071964750b83a0c3d4d18ac0dfe1b53f2947f8ff2bc1c4a8da2560e8f24a7a8ff68a5de69922a42d1b1034252a5292b26cd18acbd324244c84d9ff0333c551b115a492ba89a3177e8528ca97a2f0914a8abfc8a92f0b6595146c15e6292a43030a53463aff1029a82bacd2a23a659954a7ac24504b6cd6123d65a2aa653463a2a31b4ce4b0b79a4c65884a2b2b7e8fd22acb819330ce93c0e0e4ac1fb631b62a83a3c2170739966852562ce0e68b2e2e0be85c1c8383554e2b034c899214689ea5d206859b43fda242cff7aa5c4dacc26c774287726cff33a949381762ef59688bbd6528e8810ef3340ca89032792c1de69f212264858d842838d54ca7ac25e613eb311546a3a8313e4b4a4c263a92bce0ecf)
(k 9 16 0xff212cf1157fa12b70cf29612f323614a67c6e124351532dfe24b4721a92c5e0e425e69f11b6088583892a2a8db054a3d492a2b0707320caf1b4c84d9cc4c8ea835b92579c2c32d4a5651a25c988a5cc55e11e528be577a91b84a661629414a8346c1c41d153f86d5794acb7f8f52365ca3ccb14a11ef5426366584b6168bbd48582ecb62eb924e96bfc23d1b0983d652642d033f4338a545509959a2cb1663d5098bc6c85a2e2068dc35290f58da0693c941cc914ae2e859ff2d426b3074f90d26249492c9c7aa4b2d14a5cc6eb3076784f9037ac944cd2d8587a9ff2d8b8529670b3f637310ff3f425ca57acb62f2913219c99528839eb594fc25e69520e858949e71d14a5cc5dfa42e2a0d198bf4265370d8d84cc951b4351505a533318abfc2564a2524ccc62aa526294a1a1ff298aae60618275081a2917264818ad8442d038a8289329b9acc481d2419e8aa4cb38d9291331581c340aecb8a90d207158393e0f34bb2d4a20e5f2cca54ca56132f09b6792f4ec09f458eb3e3611a14b174993e5bd0c95cbc2cca54993e11a42b04a55b84f2959f1b282294ca27d417abce124bd4525e7982651b315b9314fa6c799153048d5b8f34fbd40c6cb3053e3d5314ed6e27de6a58188d11b0303ec54a581cbc33d06454cf29526454c129606cb04da7cb2a7eb71265b93e5f9892e27c8d6096549c5ba354a0bb1d67bcdff21)))
(br 127
(k 9 17 0x4a895996954989551c1c8a9822560e5299f1307c92b097e85bbe6360de6526c3054aa709b799827ea5cb7898592266d0ea6694a44ccd0fa66a8e5284a04216a53c87551be4b8a1294909b09fa109319e69f388208412f9ccf30acdcd4b3992679a2647212799298996c23e12834ca560f5511d44d3666827cfaf30a3999e689a6c5ca264cc4f932205474b126235e667933133e87b264176669f2359b078a8f329a475137ecac998cb29a51ade16455e689a6c5ca5e22b33102f32970b519451324dc7433d027d08eb989c1cea3f43192618d470722a4560f3309741d322656f0b099979fa24c238a5a64e75519e4c899a5c560f13097c744d82da647183c4eaa1f43ed2c3ec4c4991a38b362af3328cd4849790766a43330c125e6596e9990c2ca7a0e4765e909071959af303d96e4b9952f0735ba6d8207b235826526de67e86b116471824542e0f1352d2444e0e468da1faa6ac244eab2b2425186d89a6c3e5462354142c6d89c1cea2dc991f2a30b20e69936c4c5163679c84ca44c32d3244d8226de7215289320ca326424e56cb226fd22e22e5392f1332bcc95846c6d0b51a667990b89c1d2b3107b48495a16a30f64c86d5bc4d821f298a9a73174988cda6a7ca32428993ec126a28d13378a753d0649c3991c39a2649d065729e9699131499063062651ade3633c992964b93e1334b3992b49906951334fb349590b46ec24d823552b733e96a303dd869e2967b0dab7294388952ea4ea20b24b96e5da0c4e0e27ea5a2f6106793f594a91d27e433119e5186729d1b45d2a45d0733c83a7d9b4f27633e969f8a5a98b7a0867d2d4146935234592a26daa8264fe5b94e6d2a495a7c4de6f5)
(br 137
(k 8 14 0x1fa2052ef308325c478b9e64ed1715340bce4a293173cdfa7b1ea2e61625de6c110932961839a23f50724a83bd62e4c5093d423c9792d4e1645d071fca720ea49a21ec6f15deb291319394f1b2a6b0a0e23dea68a5de69908493699344f39388f8b91b494fd1462ebccee3cc8dcec409723e96c4ca0c7983c976be419dc0399645d186c2955c84a975ea8f8384edea68bcc388ba294af0724a7ea0e798f366a042960e7eae52e93182081b0a5de60bb2508f4bbcdea174c111a9919a264fa7b18220d3212a833d4f65708a598af1b14a4c8ba4ed4192a0405d49502cd2d88d1b4957aa3c11cf60f6f52e8a523582b983b3c3a94a484a9344fa1c44b89733c79c5696f5949310fa1a27daf8459dc1c2951a4ecf61322eca460cecfaf58d832abc9b07741d5e4d90b41ce6750972791a0be579b4972ebd51eb7)
(k 9 13 0x12b12252a3a7ac6c9884ac6e4a4955e4954a305251061cca528cde15e992de971b7ac5c49d3e295e651a5e2e5490b0a554b258bbf4584f58b898ac27aa3c45deb29798b716e8bd8445d46fd95c2449509978849eb338ba764ed171662952599cbc4cd6e67a8c8b9174f899a768167b368a09f33d1766a1245deb33948999671711718e560c72f14bacc5e669f2669d96197a4c1e52a3a87b32c6a25e75254f52e86360b3d7220c8f12666946418519ec59a7e97172629d91d11a344f932bd546b71615c96651847668a30c61fe763dace96cf8d84be2a4ac248b946f513e4692f8ab34aa94a5554606b093452a194468d4a513e468954cd54d16689f28c255324689750d3ecd7aca5e7070f5295824bca33360e4bc3d552a303aa6e4b215b91d4242944da5d3b92b3483848596a522e45d2e2960e51b364b4540851a6caf3d42c292abc9b90946750a1907071324fc95ea95478908cd37c943d4cd929dca98e657a76296990957a8eea51a23bb3479abe4b17090a964a50dea484a398adc20e622864720dea1325bbd5460994aa941955e2554b311321cd6ef5a589f66c1e3628c8b92b4bb2c52b043362a7a92a28c954996132cc152c1d730b))))
(k 9 15 0x121479fec122abd2227e890bfd823cd4e48596a50813f497a2e204c79d89b9024d94ebd295e707063c84a35299a19a89af56608179a945199abd4dc2cfb250659e717167131670b488b727c99608f33043fcc779a9c8593b3ce523cd0b63b2d4af52262053e184811fa31e227b1fe408ff12288b1c813dbcc585317f8ff42c90a2298bcccf63a8c2b888922f36383ccb32540b2d4a2c3073cc1ee271110b2c2f3408cd21654c3ad85e69147883a22f342d8f250859e667a451e42d8e10b51a27070ae4fbcc89bf5ff315ea542544abf44aabc4ab34f58b8cd45c2be2f3315e7a92a2dd9b3b8391112a255ea2dc9f66c1de61f41e67d4cbd48189b44454fa216b366855502688d18a9f54618265a0e791a2a333432d1af522e1967ec5e66262a332d1185a553e1827eccd136791329aa31174ee0e85b2c4a94689bf46587b8990b51c44216799990b518ff08f0b2c67aa5ecf89b054ab9)))))))))
(br 101
(br 100
(br 87
(br 122
(k 8 12 0x3e48d8bccc608c31b15641de64b494c351b7f9511f2c18b899c9c868f66aa64435aa911228d43d2c41d1779a463fd238d8f39986d2627cc5c9187d4c5e7071824ce630d16b093c832a448d899a5917849f49191d8bad4d73d2162051a50d3310742e5a4cec224ea59f5396087d98c8d32bf1254f41f5222dd374b8d8355224f10e27e2e799866623c812629111eb523429b0d919fe8b892c1d09799f64eb116e4cc24697438b88f1359ca442ce5a26a7398a649b91799a5e16f7)
(br 86
(k 7 11 0x17f410f98d865848639391b23286c9d09a58a29172322e7307b0ff239398d7e25c732dc6a8ca87276859edeea121a3e5073fc3d9454fc36963f492a53073fc3ac24284a2a36970d438a29ff1742c93c35095f87b21deec107c93f177d8599273dd1c5b8fb3dcec49d3f14d93b54f7238693513a8b96eb53ce122642767b868996a9843ecf27325e163e43e4e7631aaf321a1f5aa434a1a2c8dff21)
(k 9 14 0x4ba045fa62356428d12e3dcbf9886d48c9790a7424f254e841a748f23699a4e9b5a9aab10d59091b486c22c4f626631831ce53ab112535506918389924493ac4265ab219186ac8491599091e49b2169907b98c879d8b12fdfea2a358208ece52558a7441cb3a58b37ba46326517e2c47cce485b068a242ff13626c975fc2c3dd2258c1daa2fc24e8d98d829b1559c932272ff5158265102489d440931083214c8f748931098c1d3e6d58b561a41d0b07b86cc4838919ee1a85b047da172117e29286d2c42cc6bf988fb42e429d27a9128a4343ce6707a5885d7c50cc691c5c26cbf41cc73b20ef39c9074ed173ce4eb1929f4328ff4756a2167c8eb4512185cd42adf283a16297217fad6622fcf73ec5f9ee7505bc2c919e6ff909eeb58c885b0485c847ca965f9d45f83dc1d0b9890b90a764a89127468da2241852758a6d070c6bf17e908971e72722a764a1cd272c2609177e8b358443b061b4521a8490d41eb258884a0f2724e7ec8d7e3f4c17bd5448d1742e8a3ed07a591720ef393c94ca4250d3ec20f259890da2a123e5023e4fb59d2c48e0e7f86125e167e92345c3dc2e6641c48d333dc364ebf0e649c4c6a67cc6d5641d6e234f98b9352ab1b46616f73a90d236999e70711b869fe4b5194953183d2c26307a58c2b1123839fe859fa41d0b99afc12f2386823662732baa298497858611cdff211f222ebf989314a41ce771d83bdca4a321edfe07bafe86999ec9da5c5fc8e1a0b131d4d3348c58bccf783c9daaa1)))
(br 122
(br 88
(k 8 13 0x11784830a1c3790f1786ccc92a322dc2cd0e7fa58b34c53d11e4656681043b045b90eb384cd49891741c8759a5438a3a5864a9a8a2c8d5f52e62f942c6c4f9264649d8ab23de7090b51f5824ec4997d1929a60cc6470d0a0aa284a1a939d931919e7073fc9c1ed2a47956214436767b0592063a49e1b07498951338ca368559bdc1276a98c60a1d3e23a5264a7d25e22c45b06930d0e22d4c6535253c8869f583314d88525421a7960a629b08792a455703)
(k 9 14 0x8b27c4750d81a5c4b87ba0686a5e629909933e062368d4390d23dee910f38487f12260c34a597e25d2b0993860a1c2ba7a439fe3625c87182bf0e2988cf4892e958190d0db3105721cd542e624ba5442b043d91749ea63561a11e428e753858711ad0d4c606917baac2526aa5e0e8b8918d845a646085d48a5e5e25c25f094bd2c41d174bccc6093d48c6c97897a44993089967c0d0e25c97a2e11e758590b0b7a9c6d5691097a590b968a5a44973e91d42d4b42a65ee40c4390d67a2c21e0621dee216f721cfe3dc918f78bcf52e8126627c86a1cab4b8ab27c878d8cf818ab33c877ba452ab3212948973e6aa46494c24b2254873dc7c9233da2c81a6691a5e1a59c8eb3cf924e8196713f55839f240d9e7f22c93927aa9273ea5ea22127911642d094bafe821568dc9449d568dc247b87f27c97438973e899a461ec972ce9f93d24f30d60ab41cd2e4c4974785bc6c479ccab1032f881a1b2f39a5cd624c93a06ab20e8487fc9d0346e620de559c493b061a9b3c8869fe4bcfc2052e0e226a5e1b3321226c8f7f81ce5ec186c9c3f9091830d3e4ca4c48f7fc6c84898a344dcbe1a8ec0d0e09e81a1c3c91e730cf40d564788f4352e710875591e40d6623c9fc352e814a856a4c67a2e266cf45d3b86a5c4b90d46d265f097c5d278491b4760625f613053186a1deeb5))
(br 127
(k 8 13 0x79adc9090d609234d879a6d6a1073b12341cc14dbcd6210e58d0c3d91958bcd56254cf12a9b19ead18221d42bf12a3f85fd0d9eab39c9c2553623ca2a7a9f119284959190687589562469f20e608877c82cc8d36559fc8b8f927b2343a2d5a27a56a2c3e48b30858a7a6742a0d6e254ad22e3e50eab2aa486321b67a4f4978f35398adce71b048ccfa294d6ac847e90a2dc91afdab1d12a5b91d5fd55422c4a28c1aa92b2912a306ab0912319ebf246b1a4c7426e67d154219cd58f8b29f51d24667d141fe46d5a4c855a1627d2aa21d565f9d49094b4856e28562242a11f57e850b790ad45887721d562126d33d7e959886aa1c9888760ad421e4621d8248cc14fab41fe4e3b89f246b124e1fe7e7b3050eab27e9892167adc26e8b919276792960afe1b03)
(br 132
(k 9 16 0x48a144cacc60a0618c9307790a748f42ac421465598f71ee655585991e65588b14e8b1040a1d2e715ac641833b2dc7d13b60962654e85126438a444c8f948aac26522b33a8195326b1564c8e2791614c89d6089925ce28725e9096221d822c52f38a6d6b0d0c11834515610eab7b9624cc7340c67c9d7f55328b316e19c7319e7f25d668724e8190e304e629681a4497132839cd6e19e5f25e67a1c466a67359bdcea10e9b2664d60645d2739afc7b9565887321d665fc650aa121a40d0e1ecf92532f1f3173984dc1cf910d43a5d6a3dd1b22e798f72d4799fe9b270c68b9e64dd1b43a14439e610f2f86c0d6224c42a444c50e3dc0c3cd4154cae858f63ddf273131586568ba168192745de6975588510283a5c4b9192773d42a444ba064ed4b46c7b8b11a5174be368527699a5e7a8708dc1e7611b9ea1e5e3dc8f25e2e2c3312a719859cd6695022e968192f0da289da534b1ee5fc0c4993f2725eaa20e6099f1b0f38387f6099f2721a60a0f030d23c8ab4aa5d36126f713a3ccfe3cd174b266156b37b826a4a956b1599833d33e36851e63d87110aa1679351e75560c9c5989d1421d4f70d9994b1429d2ade6971567987712e599823dc365e13b5512fa28c1aac359f034387cd0d0d132b318459a323e6aa12a9712f86b3c4392ab33e6c2710872c9361c443ad4754bb04438859f355252b37b849956f7126bf21cca0b35bbdc99a4e870f6bf42a84e6ad)
(k 9 15 0x91c1c948bf254b14e9aa2fe160875aa5e1b331625b88705a9e4e6b7868b50feb183c6c9189d8584ac340ef2331a756210f0d5a8909cc90c6c31a521de4a9d2370d5b90d21d212c44de16bf255570312333d5a48d622fcb18c9251422c8f24aab412549cec6ac8c92bccfeb12d60e0bf50ca491891b55432116a55cc4979212c5e647c4b93190bcd572581890ab483895156d591ac49703d99e91c855a15cac9ed561ed0748d629d20e918ab4bad45f89d19e7d92897a42ad2a83fa1c39b3c3997eab3296ac1869171254a9ef0312a7bc646092e254f64f89b6ac3440c4ac1e4a41c958c8839949520f25304d586ac5232710d41c67c0e5e43486c0d6e5584650a6aa84329ab0d1424c519428a14c50d6aaac4f455c650ab37b87bc6483a067ca62262d5869f56224698c0c48d5a6a96b0d1078d8fd41e4e41cab81ac485a1a41c4ec364e0ca25daa0ce9f4293aa109d50a1a98adcab81afd3648d0d41c2c4b53547313b238388399e3992f6319f430ad2a96b2386c9c163197e82d4d5aea728b1225095a5aa5e1b33093c95fa2aa653542067a852d60e2b5274e61b1b056a14b516256b560e20f550ca4856a2c5ab731625a95b63868fd15a9c8aa2b5aa4c56b0d998651f2ad4f483cc4aac3636f704d93ab19294513b550cf4ec94a88aba4936838cf5fa1416665aab55421aa9ad4458d0435485275423556349247215689d2b41164ed254258a426512e48b543895ab586c0d0f1d)))))
(br 125
(br 102
(k 8 13 0x2d442c254b97fc8d02a310e46d02b311b4a84692b1945572144815aa4c5291910b45e628cafcb951852c54b0899a55ab195984495e4557e5acc46a8d55995e5ac6449cf745526b910b57b46727512343887858877f87b42c8da3250a1c2850ea52367ba4d661ff2110b98943150876ac656a4552528442e4210e6523c4cb1cff8ab44859fe146ff10e9d135555254eb1ca23dd2613ac76ac65628311508bc6cf737b566228c938c89ac651526a8aac48ba2ad55c91729428e7bd050b928c78c86558a1c2844f19e363f915465174ba4d66911729385291a58c855e266af04ecc55e2bd8f2185822daaa11aa0caa563acc4791663ac421d166394924d2eb9262509311fea14c832a84b958abe2af3)
(br 127
(br 141
(k 8 12 0x8ca04d152abc4aad4988692963210f318aac427aab2c6321c4af1466aae4b117268b06aa910b94389e98453e63158b860a2ad12971993a7c22e33ad67a2d4b10d558b1e3231c3e4654c8ab4aabc8a95eb16886311913ed14a9632312a1fd0e33a4c584958aa32a35cce4a690e2457128c43aaab1254d19c88716467cd4a0a54294cf4ab465231c8729621d631526a9ea24589a231c7349d154a91f24d0ea533e3229a31c87aaca431da21a34baacd44386558895688b124458946c7aace5f22d53519f4527e97a946794ad11126794b1908d4499e0e76352cf642ad)
(k 9 13 0x16a21d5a3cd631509110eb9087a5a96320c63053f4b8b88ba7c528ee4384fd2e2ead9094706324eae6709cae4ad51e7e872722e4c133922568ad25a60a7e97178aa8c4e4f38b93f27ca5a96322941eca5308e6ad26e45e473904d53dadd2e2ef39093721c9b89f4e62f4b13991826642ad0574c923438831cd56d19bd8c1214cab4e624547571578f9212c40aea1a4d2e2ef38aabc2e479a96322ac33a8c4c90647d461f5459183c91f43cec536332323ea352ab44ed4af390848d328b1233cd16b10ad919e6a50ad528734c8b179abc29491918b1254ada19e6ab1824c906157432df239c88719d0ba385567ea1c2c52d0e31c7d5aa38ab1c608b92b4a5305463cd5e27c57ab4f3908a32444a9dc28c51a7e92891464fafc2bd4a30556588c12bd3ed10b3d0521688c10832bceb41aaab428692254ee2bc2855e5cd25125555af38a89115e5a8c72bca35889f13ea3609dc48d3f31c91a8caf58836962835acf41474724cea4fafc29b218a87f1ccaf3d89f60ab61a27cad1cc5694a1228d558b129507631562ad624e58e16a4a89558ce55f23056d94b5292d54484fd362a4bc9ed8e4653490ab54aa31560aa34ad442957499aab13f852d8d8e2d4a6a945aa2a52c854b57bce3327))
(br 92
(br 121
(k 7 10 0x304af15e4e54993bf42552e2555e63a97110872bc97a5c22d62c79986aa5c4bcbe4f191274b93f2c2a794156ccc3c8ce57c9c25cf24cd1657d2d0e21cc7119508ada0c9c5794b44a33314a88731c328fa4aabd6315)
(br 86
(k 8 15 0xaf9cc5c8d87bb462f2911b22d0e48982a083493ea368c549792f0af552292f2fc55926f712e0f72ba2d4a872c849bdc27cea790f722cca1d4f287688a357c446091b48ea233d2319f2f88c34236345ef1794867ce40e649c5dee294cf8dca421e072320625c937bcbe222529995e4d448d332992659133299269524699926d143d9c21cb22bc4dcf3114a857a55a2758a9294d424def2f0758ac8c948973dd9e2c4d1438d13acce334f0952c54b88a321aa97c4433ce649a1b297b894c344b8b121d8f1999cec2471b45e520bf51cab3ad062a2347b354b130427d2e608511aa793dd461a24caf24621c939dcce3327)
(k 9 14 0x21c1673b43a5c43a8c2cd2a519ee931ee2325aacd2a2fd3acf1113293340daa07f43accbf508444e6f740d3a1197ba3cb1a768b1151cc98c0e2287528979bc870958ac2c2cd1543b55461fd0324ea320693bdd561fc3dd6b42d0ea311625e43afd3acf043a4e68cbc93afcb0bdd3a49cf722b1751a4c2fce63f8454e6955786ac5c87518af182a37baae727510e7b86525d4627497a16a3aa8af40c8d28c4b9033da16951553290d0db553a89cc2d2af755843a064bcbc4b8979793322a88c0cf6951458b92f888256662ce9f558cbdd9e277110ca45e32951398c9fb3515e2550e2be2f155884bd545592e25ccb610f71b49555a244b881a1c4aa5c36bdd5651d3daa9111f25a9cc5cafa5851c666622e18d0f4b2469b88d8bce6362c6a7a2e22c7f43c6c10f33a3a2ea3139b38b39ba2eaf8a84e62e2731759d2c86a3222b2322b0b4391567ccd2e08ad650e8d0ab28e878aa244bafc48c1e50e25d9f2f888ab12ecf1823cd1e2b4f819032328682f9e43ab062aa30a3146d58ccbc68a5e5f8bf2c90d4be6a1fc872ad632312e57852a2b4951c5e4e9f)))
(br 87
(k 9 15 0x2fcf707352ab42952e2b53963852c64a6c364e2c415a739d9255548cd3e66f78582ca94344ea56963398b9ec4650b4091142da222b0b14b3b5887ca94b11122c63286ced0b0b14a9a2464195630d9d865254d185d552204ec2d2321b3b41ac6721ec90c8c434a65987b194e73b22a9388f8af458b88c994c72322c7213de22739d92151616a556a1c294ca4c4a54a89d25493a95a220428d8258a343286568a74b6ab298a54328c1449a24c52a759c89512a53119328f92952a68832ac4f71f2959c8d12728aa1cc749c93bdec68310b7b90e8ba4ea348aac42c55c7d2e46c974e4b14854b12155c566e2a7151a3398b91559c4864685a2b3721a8f9219192185a5c3e49e9a32d48515a588d9cc5e8a28c46d1568a1a295359e9152953590899143172ad632393a7c49c9395e2a13f278ca2e1f45a91152a249aab67a1f488a324456a297194451542d4a8908590b8ab1d2245622ad0ab8aa850e1562368a8901ccf6891964a8ca748cad4455254664e45662a124e4fab43d93e15b4531e160c78accc4451a4fc7c9fc2d0ea59092118f1118f1922a2969f122a5a42a58cc9c8b91545c52c9e522329ec7c4ba7f0b55846a16a563cc52a0958cb1c8aaae8b88ca2a9563cc41414c52ac78a898aac5292ac78cc9d62f3)
(k 9 15 0x1a286a7c6a842cf48ba1af760aac22b33439154c89728ca0a5e6aa1c8bbdd261fc9707b41a1cf755ab498917929254c62a1b48bb0445d8225455b56475127b318689328c8bbdcc78cac43dcb1688a58ab8aa8c88a2b0311742ce64650a81bdc206ab1e4956388aa24f92554652d1945c39c2d037b9d68e3dc95085a8cf768b0420d0e2328f1ee63aad2a50acc63ac52213745c8758a2c45503a3a2ea31a2974f86aa2ab114268a5c8ca2a454b127f2185b1de621c484ce4fd0f1945c3452246468b05e62553327e28a593c9292ad2b2156a5c3cd126893d0e64b8ab3cc855a2b468cb4558734392e25de72185847966f316221e661e46790ab632c72162242c506d188885c84156c71228739859264930ca2b8956aa0d2f1156bde7616323119588c755a447b962518b54384ab1c3aa8cf755d1c345829f242142d58c982464c14b8c11631963bcc2ae2a2845190e24deed1948f340c3de5255c5e4224c7bccc55a36838cab64ea5)))))
(br 95
(br 86
(br 80
(k 7 9 0x8b4cc338634ec9c4b8fe3391633d3b032961267393893a1c33c2c43b3e06ff0b11630da28ff4362a24e63456aa49d330fe2ac639386367c0d0e0c69339c2449c7fd2d093188724643a2c7fa1642d238a8ff9398daaaf)
(br 134
(k 8 12 0x2bcff464f62dd0b1ee7e09997bd4ff8a94323b331474ed0999c659e1ec2888b4c88b3dbd419c9d9398eff0f64cabe472124e13acf81843c9c91a655e12650d036793ca5a462beaa7b5cc4499a4e819554544564e99a0687848a187991b1d037f810f3f3f91545a348a88b91c6448e4e1265590f273f83e985175518e7b8a8d0e4e292834547b9988b918a4c8e06797a824e4f3f12622e6681c1c1fe4e22e072311a2351622cf3155cac414348e4e9995581a750e21d620e643a75561ff5521440ca8c9dea40dfe794f89ca4e3e8d229327a2bfc7f82fcd64e24e514e5298aae51ac1)
(br 62
(k 8 11 0x11128a6a9297a9648491d117155891560d244252e9c8af8abe46093b50df23d4ff8ac843f4f98b9453d61222cc18a93d3e62242481bd481bfe434b116292654e8b16383db555e0b14a6068ad2572304948f21e67b217f903454f9304234797fc85eb230849ff213567a928485fe84a1492bf440e3a19efd93a1224c85a8dff15a4891a670742c0c2d54f8d567c0c0b2cf3988b2bc67a8dfe63c55eb411278898258911424e240d29206859fe94c5509123a5a0633c9f24e4f112c91d4241ea7fc550930d040434ec1e3a848c78aac41ea7fc550967b069211d7fbf495a530921257a52638c17fc55f355)
(k 9 15 0x40c9326681d04a99094566681cdc849114a47fc5573612664cd239384699f1d8195e21285a4c8490b24e2b331164751543c0c0fe45c0e3a15e45bfe2b235cd2412f273dd2627c8b21c7b10922e82939985ba5c8b2ac8e99e878185ca5caf09d439570391bd44ba6693871819274cc2ace260c0c998711867673848c7183037f87fa6487578455623a923163153c831e6691c552930d248ea2a7108d1d4c23892358c65ea2671922248c3accd5d8c9148ccd442515999158191d4561642d0391d248496249e22955c8af0cf2ac879384aaae56730b94b92b7b8ff12e39cee4e930f52e52e2e58e5784bc747a90f072be4f230cf8a827ccf24e2af58384bbd51d15f158584399e7113ec184ccc0758ea5d6e3040ee3cb3d72970319e4609d5728b4f88d5588a9c483a3b112662229d67b050f032cd545596e475092c4c17f87b2655e23ab122ac11aa63c85ea20639a348922a0f72fd562284d743f8f227d8245683352125888d1e55588a557249d032062dc9339c2460843916c18188b63bfc7f90e184c13983d99e91c84b15052a1166123a848c78aac44f916c10d242903468f3212f9170e71527e93c8c8ea2b5538bd44c8c143abc45d039489393a4642493c4491c7446c56ba42458c7449916304b146c5692455410798aac44391a45b066a33c3a92788963154aae48e31d2740caa96e31d275555619515305411835543c24304cf818ab63bfcaf25242d038e8c18494529681a4f55123a29aa4bd2349eab5d10349d9e958888b23445a4c42cea49c8b2be2258a562ab90f93061240e3a40e420b945a7c58a8295116938abd4b343))))
(br 79
(k 9 14 0x50c3442a2a2861b1d0a142c248ba0ef508ba0ed550b34354753090941d9a247638aae44ce127a8d11099990248c91c1daaa1668b18cf2192b455074369723109a790d4264e0c18692b84c9e2e53c4d61a84c9d9e4d48a9eb612627ea128687d13438d56165343ccd7297021b2791a0e20f4b12a50d233ec9e629d21ac17f842e9e274bf330791ff2d4253224323247070facf4e89d60c9dea3d430a544c91730b541f52e44a04688ff4484a64ed183a759a2132b2463fe2e83d2c3aac64250ba7ccc1d4839e52a20f311aa3a9ad12182ff43507425021a29190c86a0f4b22b093ec9d72a30c14d81f6aa9d2aa9584826e919e55598a741e6621e62ab1305fe0f224e4c5fe71aaa74087073cac44293ac17a8f5254a0a2531668811aa7d1114e833c5582204c144488a469bcc5168d097cc62a49d23b891150c88a4731959e4224ce4a52e1d47d235160898a9d5824c44c62b635c4f34124e1d46d4466222e2a0c2408e37749c8aa4685a1d2e2ee971295062a8ed5d276781e62a8d2227560d55724949b90f1510e6692784a143fd0ac124e43843948632526aa6d0a424ff22a3aae5826707d848cf21d72970fa424cd33d026a867c5433e2a8eb55720cf377fa2d4303)
(br 142
(br 80
(k 8 14 0x8ac8c908d58ac2c22affa18838932accf84cad475708749843bf50d9183f5732b42c868877ec8d2e2162adfb235790751cfc42492c1c84a5d2612707398ab33c839fa7fa4e5625f3f15694a820b2af7f8ab0fe39a4e131533e8615e2ac42b3d3b0d08651c1c68a32fd91c9c20e92c9c97335260429656f0739819e7f275360ff2725d7266a4c5ca8c54d6e559076a9ce562bc9310aa385bdc16543496165551984821d2eb745c3a90f237e8871725790f3f08742cc49392f2308b5c90e1d536cf86ccc266875b8d50fe45ae487678439fc4d90e85558a322cb721c5ba5ccf16e4310249cfe2750eabaa84b8ce7524e632c49933c2e4fe4eaac4e916494fd33a1e4703)
(k 9 15 0xc74daac554fa7a898a259aa30ca449113aabc40d2e09b819fd56335292acc751831e167fd8c1ff274ceaa7557b4481a0e889231fe66d563216f07055c0eaacf24683a0481c85ea33d230ca206b7206cf2cc448395e24e81c8d5681868b72644c9f43dd3340d6e5926a928f74cd2d6aa24668d54d8fa1ee99a069b3feaa13d0740c81bfdea7198891a66af09fc2d235787fa4739638fd19e91bfe4e26c870e64d90f5581aada29d137354d61eed5206ff9886acc426daa7f9c63216449a0498a42389320b29340cdc578cf938cf81bfdea262992224453228c972bd026510a6a92333e4225d025986ad410343911224aa8599fa0526272a0a359eb54b888a0640dee49c88c547357a355634445a071120e4b9aa8124e818d540c345a87ec0c40d337ea2238c54b5468b1bdc9cccc55c0ceb314d88925c25ccd40939454fa41cc73dcea9307544aad463441fe4f234c4889073d5a297246444d1839d44ba6288adc3f503aa903989233dc0eb552cc9c21eab038881fc73498971cc67438eb270b2438eb0368b3d3ab916a4fc41ccd234e88582adff6391abc48daac704187f499f616f716a3f647339c84eaac36a4c31c58e767f49c1c4c89b1ea86aac993f8ab21cff4e89b06555a749957c8e4e34457916638c70daaf22e8b5ca3449899638995786a98e7fa4d167d8a863a4e999077bbd4918c74c8c7499f50a0da42aac4386321d3621a7f31c8b4c87f2149d55c8e06b1))
(br 149
(k 9 16 0x41c50aac24aa183b3c5b9562ad2a1c4592c4a1255aa2ae2a156c749e2219e4a4c7aaa5b1548e0e0b74bb548c88caab63559aaf731e162dcab81cc425a9d13ab5988b513b42ccfaaa7632264b1073988b2ab4a8b7262aaac4fa1568516e5599e9d16e2059e7d24e2156e49d567350c2441d9e126a113a50982ab1074986767a8e4e0ce2fcc49930442da260aac212994192621283212933eac58e14b988b71cc6750c842ac999898267c2606ff1023fd322173112b194989728c98a6498a4d6a1ab31262971fe9908199c7b8e681966629d5b867216a311783a2c811ec9924d42cd10328dfe35481c45155b846a748aa12a16784ec44518931c4774e88aa22354d8d14acc4444d5519f43de321470719e5bc0e2aa13a89d12a2dc934e88d255574322e1ef17948b72ac5aa4e120c13f4cb494a62aa116a455424e911468752d6823e88aa06cf24e4558e42d2d7ba4cab22ab14acc433d0b84897126c749c55c0e2242cb1206cf206ab8ad54b2b9)
(br 156
(k 9 16 0x40c8389d589f449956678f70d04667707436668193740c6a93b33858c73d855c2e2b3107bc2c988658b90e9d06d43a556221a98a345b53185a747ba16456629555abc4c9561265588d678f72786828ea6cf4ec5793b238388d504b52dc93aac55c8e0628c4dd565bc0caf13255a32f785bd42662a2de0e28c40abcf785b3410b43d8c85ac55e4ecb7c8d8e2bc7a9a298a7467ad448d5eb19384ec2ccf81bfc85820646ff4e898c2cff4356a3fc40c8d72123839fe21a8d5ca74a0a329193349d234683ec8dfea36782e6669b2668595581a756e42c21d3b91ae448d0343bfc4391948dfe9d085d8e764ec98c2e662630b8188aa06b924e7f9f53191a6d62670b5868991a2466ae9d21ab5988c12d448e1686b1c2ae2a33e1b0307d256628c9312061aa37f842d4625cab68a6449dfe55b043fe4686a321eeab20e60a8e169d7a81c6329d232b511542dea8c91742e62a36687fa7495286998a1c5d157f898cb5630f518f3196a8e163d47ac54989ea7b1157a832c550b68bfe46991f2859324c47fc8d3a3d451c2d82ab578f54c50b45c3de16346631924628cc78584999f437b89199f554c607110a23066a26da228ccf15eab4ac541aa4fe2a519890733c7b888cf40c357275)
(k 9 16 0x31c96898a662aaf1ee4464e7310b9691742e2a4b455c558e45dee2843d932af15e564e6ab93d0c2ae1a4598e444b1931a59848586acc60ecd3f41ee1b271421828d254a1558f54cc555f230b70e6874e942284356627bc1c8c98f0b18f151424a47998c35362628aa6c8714242c50a630d4c9ed5f3315e21731669fe33442e62ff6a885abcb9558ff67a8c335a24450b45493a2aff24a8ab3425af7858952662af5a189b2c449dfe9d22283a168a89d5785193b0b669277fa24589153fccd4c883a176d24eff4eb442c5361fc8b4c8ff4ebd4678af6a8f71fec72bd5631cff2152713657c55629598857a543fd46992749093d3d5314969641cff428ff938ff31e2ab13e885bdc3d8b11ecf294ccd15247270c15589510e55d2c8ca47271314ac5562af19e8aa4eff16a1fc8b4c8ab4e8438f733232f729b2727e3cc5562f586893abc409462bcab68a543f98e22c975b8cd3d4ab20e93b3d0b18e93bfd46991ee938859fe815790b11146c9c7fa1248dea4452342cff98c0d569d0ff13b11988838ff98c8c1c51a4cc55ea19e9d35433e9633e4eff8c820667190c17ac8c4452667c9e1ab527641e66216af928ff1eb3391857c2c22deb2318eff8a89307ec8c84ced8e872127aaac2adfaff93ac6aa83))))))
(br 90
(br 121
(k 9 14 0x871731514a5cc448396e25b074dd0f092422e4853363a2ab078abfc3d4b98aa324dc8723256adc47942cf84ccc4863a5c9152e59a25a8cccdea20517173191ea4b4a166c5466c760e474b9889372c2a4a32a110e6692b5525e1c59a294999092a3d5028f0f59092a16e50a3cbb9ea812e59a1ea9ecb53743cfc958f5142a50b921d42cf978ab1cc59942872962f4b84a5c22a5291f60aad0e1071522290a949e9ea8c9114ab3d1e4248ab344c962f512a6a8f52849558a6c24259569093352a19a58d548aa3dea4650726f0950a4c23a58c65fe2b6122c52129b097aaacfe19cd50819ea4d151ea50cb452c64205724aa33110cd5090252873142a521cb9679372e5262547aa329e9ad57094bc9c24eff41d150b193c2420ecd23a8aac6a624e8ec1dab4950927254939fe84a234b29321568874544392aab5c844c85070a5a268a11e8996c4499859d2e2e254892e4ab23e4f099e8812c40feaba0c9c2c54193a47151631d0c26091722f4b335032d1ff217a84aa05112cc21daaa10d540cf493a16234a57f84f54aff6ac844d92a4551e1ab3349d42b18cabc60846a8363669632828f7fa228e86b23c4750eb3848cd4252a1aa4790ecd48422daaaac7421cb749d1e49e6e476ab09509210d543c748e88fa1cb790bfc5599e4ad215b8a12cc59d0d0f0956833e4e9ba3c11b3d3592a9714222e8260a3a49d1d848acc9c59c8e22875c855d0497a4625c47ccc479632fa0c5422e831d25e2ae8221c97918a550c8f9bc85eb03)
(br 86
(k 9 15 0x9324e304ee4baac265564b92649cb351b3c9088b3cadc48d3225450a227cbdd2621a7740c919832725c60bdd5629679212a5bdd6e9b1262dc5ba4e81a6cf25052a264ab0e645adc1fe7e9307755841b3d6f0390886942930eeab11d8b88dd7d23338f9242694ab3d46ff11922e91c352e2dcab8a9192470d67886b3ea224e28d9e5bbfcaba0895a4693a8cf7608b713f7fa4cab115498735b90355d0c4b84bc8d2612e8d5596e28699cdd2367c343dd26559033dd9eb390bd44b8f7678890869ce4e1de067ba34970cf25e22955585192b411557b8cf5552a49e1b1149ae424e63888ff908458ef4b48c7ba430b12390bfd32434434f98d8f98f907454f999d2c4b91641bdc3c90647d0d9987345687215babc5054b28911145f2475210f3154459e27eab6088ea4e692e42071b41e3a49d1d2e6225123a33e128a9c4c1aa884a06973047fbe43fd232891228d9e46caf28df26312e7c99e958f89199e792464b923679a47aa3aa5a465113223a5799467a7649e468193cd233cf22e449a471d28c4483a4611651d2d232f92e2559e7119ec186911132d512e4fd1b3dd2644481a374144890cdc734c8558976acfd1b40cf738c741a64260bd423711348a5c6c936789da5f1b19e9087388cdd322167155c256648486d1527045c55f28c828e969bd64499aa67d1642ff26e10db1d2eb22ce161468da4e9333e8219f370658dd55f309067cdc4ccf740d3f32c3445473aac6c42d159fa3681b556622b1b19e91c9d0331c754287)
(br 142
(br 122
(k 8 12 0x10d19e55c0c818938daa32f246578714592350e4e3e50d999315463650606870cf3493246cff504c22accf3892d46491ce449957511fe55d0502a325a8c881a88972ac9ba148da6e999888519e55c0c9b97307a0bdc226724cd033dd1b236834c8a325cab388ff067869fe8dc8c4195621d2e3dc459054b3742903206ff1123fcc238a3c9887191c353628681adc869fe9314acf15e7b9398da06ab2cc8481818d364395723388a311b47a4cab42843c8cf907f8d9ee579dc7c9432fa0d32b1)
(k 9 15 0x1211167ca8cf71076ab346a8f79bdb423cb33fe4288898a42ff919030ff498a567881c6cf755a1481a37110ff8d9ee10e5598606d5a0cf484a5e4cd27588b1668b1335070e21c56309a98cd24f076a8af0cd579473f49dfe0ea66c2c42a225799b537bc6483a1681a463349b2bc83c9d033dea621ccd2163360eaf19e83c9c83a16f79b824265579ef0b09791c0c334de39849c9d033dccb076a86a9ff2b1323fc99a370b6aa6d079892f42d070815295ef720e10e9333def3727e93bfc42d0766a6641e4ed58c8ff4645b92643c1c438b121d6e41d9e712124266e40cf98d866cac43a6dfe0ff5199b2d24e0e9913346d0e12f5710f3346d9a295ee33467c9dfe19e43d060640c6790e49a06f72c44c902378ff1950ecd83b56aaa12061163f93f4252e9309784a06cf97845a36ff24e4bc25032862bc978586d22e07591277f899a5e1281cf50e42ca0a24859fe810ff42daa42c40a1e22a513a449424c5071bd233a90748caaa5d02930479dcea2952325d02ab518524caa10ff5192e810fe2052e84840a85fe936689f99e83d044792e558a112e8149974559c44c60e0eaab81b544ee1624e4eaea07117bae4389ee90962162af0cf318cf4795d9fa1cca0714cb3cb30e25ca5e7a2368710e57ac42cd0e21d26f7839270f949a16f71f23e5271b127334d83ba8cb90a33885192e719e92740e0e46c81d248dd4493a071116242c84ca8709ec9e86264976aabc4c8995189343857c9d0358a6e4612e9e8af58858cf6472716e4990e10250a1c43a4ccf518af21d633308713685088a1e7e9785bde330d))
(br 149
(k 9 17 0x10b08f448814a8a349d42930989e51225d2aab04e9e51212e49cbc7cc8542b71094485bc25422dc4c92655c9d031562856f4b9885ba84a3126558ab51cc63212a9319e2566245ccf8ca8cd2ff2123fd098f92a24eff15658c26323fc18d6e4cc25422c47badc589eeab1ee4c8f749897206f75581648b19e36819e496a968cbdd6e8908195c6f18d6241d273dd261630313a8d9aaf75ba848d9ee274ff588ff4c89755a56629b09320d62222838f840a8cf72c51e4245b8849ff4148ccf1f26e8f0f75b90b3fca33dd1f1924e40d6e21681d3455aa68dc44f21dc339568f5191916e55d2def31448b724e24d0b4b9035b849bfd0367c8445cce45ac48491b3566233e32f750a944651e1fcd528c6aa5e1614a508284c6a58ca3dfe0979891e8926247a547b90942cff45ccea14992108da0c979687325e97310f74d86722cf75292f195bb34499362acfe50898a2e2167fc5cde42d56a33349ba828cbdd1e14717146ff153506127ba4c7bb3cce33440cf725d9e206f7558f749c24b2b916233cab3888ba4c51a06ab12622b27559fc8ab3c909ee22d62b7a191b1324999e5b89958bfc4999e4c86358a74939472de067baae62132611c452b043790b33d1784a041954ab1478b11627115f3199e3fccf45cf74996f4310b2c53a45e3612658c6c67a8dff3110b51840c2dee4644da2b0b3fd6229b373dc9890258c5d264550967a3cce4844c62ef71fe3fd1747ac449c979091549d624ec85d3498c5dee930933fd039090325d9a0e29d2828f7b8f740d62b7242a5a4e7ba062428b1264dd06f7529372e52ecf0f93c90348c48e068d504f99092740d6242d037baacb2f5)
(br 156
(k 9 15 0x51abc51bfc28d5e08f40a8dff191460e2a37f8a357c341169b27455abd0e16691a0498a0e37a469321aab51ae47c9721c632cd0ab24e1a0d599c35032430b217159885bc1c256628cc2c8b8a1a6685a76b14396e3047c9836d455570d579230f95192324e421a47ca6493a7e24e36579848195eb14acc4b1851a04aa10ea3348a3254711464a9a44aac663191199fa4ea591533e070d7f85bc1c8a8b1356330b0712c632ff668b72aca5946cf42c8190b4ce2a8dd644860646d273fe1a85851b3cab8ad0c48e0e10e519847119e817f8a3336172d12e937aa0c868932dd2312199a2b0b9884ed030d11742d234aac42c61a44add5e41c2562a1c4b18cc2d9a12667c357250d231361631949c9c21d6224c8ca46b14ac6c46491a5562af04c52acfa9844c661633d5fa191f91a8dfe22b232b266c2c41e3619a90c8e4eff21627636b724e998ff91b3dea67)
(k 9 16 0x444ff10337a5a206cd9ba9628d57150ff968f79889b21ca310eaf8aa8428d8220e7fb5440c8b2cd0e51b0682146d533c3c94951aae6215e51c552724ef72aa98c0e22b914628e62938af28dfe1fed5978af28cb342cff6689899b0b7bc644cd034d933247272630343852e2b313fca59159199f275188ca62af25e98a32b949def0d156868ab0e66a957159891109588cc44c56e859ef19242a296d56545a58c11a483982b135488ac34532c3421c88982ab86c9c142d5438a15b957155791122b311318aa8445662859ef195290b4646a90740d6e16b6acc617156687cc851514d90d2c10b3b336333f49c52d43486624c61b037f883a172d15e7f94381c847fc648ca4648e429392349c50d8321329037fc349684395731a599a40c479574390818c794d95f0d2ac8192115741a1a3d63157a82acff40963090aba69153fd324556210e55abc4e9569b88cc4334733fe2a16f1b20693bfe122373104999eff93c24336165050b7fc560ea11260ca6923e4563691d1527579277f8713044094260d4c8dbe48d93b3fe4e8aac6130d1265590b3de621aa694c55e204b12366a8d558a850b3dd4a52d150872c662254d252c6ca6c9dfe194950ff2dccfa590b7ba841a59e5586942d0e7122a4ee4e26c8738ac6121ee838a11c6171b14258bfc0e33b5b90e4cd1b85850c6dfed566c644c82ac93b3dee59409230ffa58f966c6c4369b2729a4cc55622362c54193aac84a2acf0f98694b8ac8d824251916e3dd571b0b186c8c98a5a3692f0b2623699eff146235594399a264872ad631538bd6aa83))))))
(br 85
(br 123
(br 129
(k 7 12 0x7aa347aac47ab54488284ad48972c1296520915c85956c9c4a94b3188d4c4c643471ea246629589b3d64b0b21242442c74a6a233123b255292a49492cc495c244c50a2dccf294a7a1c9b928a533dab1d509211ab1d25725166b1242c17a8d50d536a4488893b06520db11989d47a94a3d5494c4ea122451646d6ac757341)
(k 9 16 0x4f44a9ea56ad75515b4d2c2568555f361b1c7c8eaaa1655a5548ea241ccb2ad9295514b25c7348a54474e6b92b449c614188d3e4e7638fc444185891ac13e52225e3a19e9319e609f27356c348e9253d439cc523172623e4c1579ea5290d33cafcc47c91260abcf521ab99c83566286cecf911a6ac44256624c5fb4128250488cc535a9c642627aa0c439b4e60f941cec4195f53a583d506c111e529835333e4f550ea6a92a2ccc1869317cce5220cf868d5889f33b1eb195689cd7d3b1eb2d0b350973418ec6c14256c748ea6c256621431d4c632a522e4c632354a58eae5fa0b93fd8c52c9c33c8a4d84f2154a5552d54c52c5dfa830ad2944bae4cf2191d3e5412a719b1a4c54d1d8ca82a30a114a8ccc6a647c1b662609f3554ec8cc5ec22b47cc7ca0cc47c8a53e56ea17e9ce132b15a2ce72958b34e64a273312628929449a5c284b94450e2e4a52b4a139ace3a494ae92b214599ce4aa5262952428e849ac659984a392a84959398eae495a728ebd682354ae9474ace6a512b52c94136579d457a0c59a4662950a343936106615786ad553158457c94e6a10892cd224741ccb32b4b8959cae44e92b528a50af1cea651cc4b33a89d0e6a5419312cc59ce4519669748bd65a244b91ec42542890b0a729d7a857a0c914a89d0dab93a8870a250a6c58a450b311368e8ea5c84d923554fd5a9717247456c444e522b9438912849c9ea84ab448ae4e6b3137257417a9372832b849515052527f118e9610ea10a5141d3420c914a8b31198a96330b))
(br 129
(br 145
(k 8 12 0xa52442c63a23a872c52225ca3528770ca52a1c43a5d733f1274894a1dc8715a975c8b17a9e44894a4863a484b17aa742851b1a29d8e890a74b113b1d4d88eab492ac52215a79142569a28728c599a256943215292110e4eac5ea28c7f0f33ca5d72512429e821e3ed1253550c78fcf5fe13d43a44439629e9fc23f5543a8d72146750792c58e1a26d43a4413a58a6ca54188728cea1fc44a1cc748946624943aa4ac14a40c19ea1d672104e9456260cc5eb6f0b18e858a7ac710d9ec9d22484a4a7b27528a3079a394f9ba4e7f1514a941444f2975c891504b1097b38991e49d2fc85ead5)
(k 9 15 0x244b91e6a5122d507f25d727a9e622af54c68e235fe27e88ae4ad1727ab048fa9488b567a791fe4c68e23686a5288a3448b567a30494d1c51c7ac2d82832166abcc3c93a5089760a7c46911496160dab96a86d42da291aca1c5994a1664893a8710ec7a182129292588a1e164fa44989662454ac72222ba3e4945cc461697ac8369114bae4f56aa544e8f36094a304a14f93105560bfc8abd47995aa5469ab21068cc509368ad59871194ad0ad3cbd58245456a4a275eac14d8ad5c83d58259a635124e7ac9522b12228e8f512ea59091514256c746891d56898a4ab121a442552e51a944796e354fe4bae67e284ad1420eea32548756bfc8a8b198a6c19efd0db157f8b18ea449e921568b721d2215a850d135a458e0d6c751a9433e4e1b50e5b8369947519e36b54fe24e43c7546b98d93112a20c6d93a442dd42455a24d54522a9156bfc92a7aaa888cc68e4945b92b31286564848a863c7ca190bfd5aa50b179a56909378abd43fd3f46e52292ad8a92715528e79c54db3188ae4f225495bd44aac48894621ca33a9434aae490a4e1e685438855ba8449d4259895a4f49554b347ede1215b8a343c7c51a430b087598878a9fe86ad848428d136a44454854dcc468922454851a2751b662ff129485275681d4e6488b1c94da8728da2a5075568aaa1d4309135328ad52888a3e9aaaa870aac7d0ea33a89715a196b287075a4a8e2ab90a392a2a24f4714acf90bd58341))
(br 81
(k 9 17 0x3fc63c24454c12bdfa172569ea4a8955781dca3a24f53a95b4960c55fe1d48fab6132727e474b949e2231c67c9e132b15e2b48e95ec71255295e67c9dfa474ad0ca4295a8731c67c9e120b92b6867714256a1c56b1dff1b1252428ed0eae1a31546d3f4385ccfd2e224951a27aa4a4aa448f87721e86ad63c2c3fd8e4241d49fa49ea4aa123d63aff93909142ff2948aa2ef52127fb1c22a754f9aa3d48a9d4a58eae6562628e868a2eaf4764efd0af989177abe43a94a9e848a952a508a50a57cb05ea27d1d5cbfe36272a4a3e98abc4c5127a9a22722562a755c9dc295a250e36102b93467e870955ca5c988c17a895494a1bd47aa3ad148b1e172d093ae5fa49ca9b1c67a9717848a6a43270b129662c77f88495e52b1c26b09439091233163d7ccf0a0d8e4e2c4912b58eff8d91511e4b54a2af094b9578a863bfc4bc767f750ad31dfe2b61252c8617190b93d427e96ff8b8a510d9f8818eae52e13945616b914286bfc43636f51faa189eaced18f94286939456371d4390d07aa253a528ea28b474e4508a12894b1d32a1c12affa58958aa8e47d454c67317578d14344492a434ea52cc468843c7d122455a2b61b1d15a98841a249522aad8f848c561aff638568c12c5ea8ea62234b127d1d358ad47542ff232345199882b4a54197e7afd0ad8e8c10795897dea3555e15b155c89f51c4653e6b18e9348c364f23)
(br 99
(k 9 15 0x1a2911a28d12246d0679a74224d18e8d14890b79a948696646d15424b3a0ab48688d1ea7fa1a9d418f9232ff4352214aff183151314e94a68c45e63f4f521a8fbfc8f8c186c9d5a4c456a94688f97a95a3cc912b479a9632ff24a6895a6a879a24ad52c44418d548848dab2756c34f34b03462286a358208984a443fe324b62222612f352852bf40a8d0cd591a44c193c343ca36ff2827c91f2cd1b3cd434387952c255b3d0834d8f34690d2144761ad54c9313d486a5a91c7457a3a84886c8dfe434ff7aa0c92a3268919578ff7abcd3a50c93232929ea790ff7a91168c743fdea42da223496c748cc2d12f352848e1a9b2c679a46ff2829ac248ca82434f21e51af511f283433990a217430a0c26871f3ca955b2125a11aa593830a826a8573acc420cf398abca092b988a09855a0f2354c33179a95fa4c42464727868968ad90a9414b2d454ea485152bde60598e71196d6523318591b1a28da2b0b7a91922b2d121529a28d1262963634452984918ad04a1926246470b7f92b47c5713b3ce5a7b11f15e5624452984b32771f02b984e61ed234356d0448921798489668fd052156c2e12952969391a262849b4849fe91a744693b1d11d91966ad1474fd37859314764625488964a1ac6a59ae4ef34394311b231eaf3232436464348abd51a830ee2126d41a555e1f28a96624f511ff6191886c8d152ce32651f21962a59bd459a2a2cd0e37941464f69521a7c9ea7f8f51e646d06ff8a891a2a8cbfc4446ad46470d9387f1bc795051984ab522b1)
(br 87
(k 9 15 0x1274650d46d0b0f97fd2c14a591aaa19082ca94b92850f1d09593a2e12b27263178d8849847cce48bc5445e2ab185885a8e95474e75304e632fdb18a5c65637f90d4e62e1629ebf50d938792c45b88acdd272dec66b0a54dd2a3e4ff438b1a956f1f8d88ba9e9baa71b0d196a32143215bd8e168313e2467a284469429f9083d51b1511b4158848a94282d13a8ef154a89ca2a951154ad044552b4b112508a59e82ca9452a2a68a86431d399270d198912528d18aa5484a2b2112284a3a989a260865344f58aac4909099ecb42de164dc68ade361424ac24f593d0486a128b909435172aa9cc5444c7dff4b41d0c7a915a38f9355220f596c5435c6c3d4d7274f8614e51549d062e45cb5441a9449d3e24e9f3549cbe522959e85c922256631b0ca58cf94ace45c942434a12e4f5468834ac54869ea2544abf44a9ab0d9ec9d62184529eb1513a4a9eb3922a6a87fcc52a3e5ea9f0ff7a9a23561a49c93b55431d9083d62a8bbe41a27ac550e1fe4e1d49ea329511522a958fce62eff0eeaa9275148ad1e2e2428ad1c3d64e916ac369723052a24b97ea124264e1eb1526250c645cc4450a4f09a5893a8450d0449cd55c94b3d0597a909444c129512455095c91546493c25434b4384953a232592331f42d4a890b244a969396791bd48b8a5354c21ab314762a48d1993a864247c8a9aa7ac9c0ee8d8a927455ea4554323272a592347e2a454d593c656224a4b66311088ae4f5a1942928a196c549ea5a6ac646a92550ca18a898c9e23230adcc65a2af312863228697171278892710f157fc7c4c65a2632d4662a90c2d2af3)
(k 9 15 0x1633b1634b16363276931224250d3d4d55c90620c9358d4c5893d1ea56ac5222b50e1d515354f54f4b127a58a4d73432321ab1958a7a2429ec7424d63197f858d0dea222ad2225127a2e49156858a74c17ad0c908ad2236358a4c588b17a9722c522d586c8c24468a1e964267a2128cd35234564215b5948511155569557a9594854309608344aa4e9ab191a20b2ad92c44918858c8ad4662aff0ca569430922a84bd562f318245442682c19084858343242283211ad82f33b91f12b552330d0ada5a7a90d0d9e2c6891093f511b1a944250db1b043ca125055a1ff4160d0ca0a7a18341ac9411833d12a68d66c61fc4251135b0696f3439cc938ad4762e14a84ab4ae3042823fcf57cd2d212568633cc186ab4ee164831fe84a1a7cab43e63e67a4448cf44189d8e8a514a792755b215b87ab0460ce435a3e1c48925485acc4a8dab9ac8d59e88d3564e911425293b1d1122849152891505f23e50b5058223b3d59ab50e304b915a2e43bbfd2313648a0e967909356909246f59bc84454fd918455269b15aff3b8c10b9369835322a49bfc5c95a7f8918687fcc5eb2393ac4448da6095a1431d2e48a9f2ad4989108550c7421b3d8eab566873fc6c216126d191ab63a12a9ec252212156c8c2c9a24abcd4a1670b48c8aa12f35c823b09122569218cc36c73b54c4f5fa4f456c861b23088ae4ad222d1256b2095b1c267a90bce4e1098fa443f5098fab44c5fa0aac44b279256132b23eb3127488ad528d52546a92a912b50d5c859c5456c35eb2322e466621726b9389ba62b9173278883d4b935c9c21d671784bce9697))))))
(br 80
(br 140
(br 87
(k 8 14 0x3fc46d33309233ce2ab113a7f92342ca3bfd4a0f70742c83a8eff6a8839fa859fea504ee5a9fa66a4964cad58e831c6cff0d11b63648dfea512d8d83c8d71799a5449e461ec7941e66d54fb341ab152946ab3616354b0a9aa57f90b22f3321a45dfe3fdab234f8ff4255a2946acc5090d52952330a2a14b4d93bfde72116e8b9274c5aa2dc43d1c438a26ac8c234b1439335b8ad0f7476acec6a93b96c5e0e55612294d527c66a342955a7322a51d4a4c483b3435a95aa8328c83a2e45dab237f8b924e98b544d62f09043a427b2c4438593db568e455472b898b54feff79d2c2a72d99898d1d1d8b852d848ec9452ab616f7)
(k 9 14 0x49bdc33d46ff24e5189b21c27526cf7bc744b94624251d0526236874fc244f89bc5cd54b89743843a2c9797909116ff90894a5c42d294ba4deea512e51933439ee0977b99e4fa4499a967ba36518ad67a1e1219e8b19ef7528fd12f0b46c42d1b2f90ef71ee8da948395585899c2cfd8eb54999aa8da7d9ab30a33ce6227c428caad3ce1249cd52669390b7ba163a4248ec948ea12652131524ed54d88727c47bdc479aa8e8fd9d8612771b849fe8b529173fc499fe7f0b324a939b8a37f9276ac743fc874e8ff478ff41c876aa0c9388719e369f66ac45287fa16421233126252922ff25e90c24e64cc99c245288529613210fd41cf398854cea7313af384d2d2e1fa752145950a7ea94488a5399339484b90b3386c74a98858693b097badc8e9aa1e68b28d5d13e79c552758879ccd1b2675d04fa1cfe4cc913cd1651c544f8d579a5c488974f9e627cf36ac9e5e4d515254454ceb1091c1cff33b549186a9e48b99859a46678da7d9a28c5996e91109999232cc59a46d53f91720e294d5255fb232cd2e9f07b21c3ca9495081255fad54bbce962544ba944aa444ad174996e2cc8ea4d9e859d5eeb9))
(br 145
(k 9 15 0x1074359f2709aa459eff10e3391b40c81bfd274f9211952ea51fe25d4a07f45bfc8aa1b27439331f31b11b2750f031033fbfc276928aa1b279790d2063550d93a6c40cce292b0926873f83fa1d16ff0ff40cce458f95852ea590883b3cd543410349d3b0d28290a1a7cc6d0f1d11741d9e11715115a09438eb3d0eff51ab44b9464dc41e070d10b1b4386720e2628ec1d9e8b52828d0f1b0ca6a89f8dbf43d93e43c0c458ce46d3e27dab0766acc66818e3693a9479a36cd3388dcc4308a5356629b23681a0ecd1e68bbfd16098a3b078d8993ce0635451264f393a6c7e86535479cde064564e24f1d0993ce072583b34fe1fe8b2625299a23a7f13e8ea15f31b10a434ff23a653091b030ce40d3a3fc9c6693a3fd5a1fe8d93aad11b7c9963aa343ac40f2d54f841d3ecd0c14393e21d37033390746c7fa1b3f09b7fc54b0a627fa0ecd0b13353e26d0743c0d161ff154348a9154750e52e0f1b1367ea1a13e953560f2719e1f53e4349533c4fca5ab033f86a9d43a8fd8ea1d4622b0b0409959e3f54a33cf34a5ab034344a52d4a92b3cd1d5291d3cdab074bae48a8ff3ccca3f48abfda211a4f9e73349e0e49c8ea648751931514869fb5d0f3988d58e8653561b270ff514fa8e9e62927d6a97232c5562354a2c5c98a2e3451f0d54f8d515d5a2e5e7498abfc1f44bb553627cd556c34409aa5144acc4d58692d13f1b92c1e964c44bc2c8ba4e585279b92798bfc23ad54d8d556c364213749e829f45c688ca6aa531510e6a8b946d3e3548dc963b0b0a544aaab08a52428aa7c4cc75a2ff1aa21c6a9ec9f266f39292746e3a3548da4e9f24ef394c1d9aaf)
(br 155
(br 87
(k 8 13 0x109304731074254a6aa0c3354b83acc8aa421f231d2e8e334569a3338ec5c0f23a8ce5cc560e0b33099a4762b1b0c266a2a4343548da2c56e23463b338b9174350919a564d541c1ea69f08ec54d58ba36455fa1b4974561a50d1b4cc56d56122128d8f954e4a8ad2c3551541ac60eb70e652d274188eb348ec9c52cc715a1bfc20e2a42427c8759c6c84a4a8ecceb208751cc3250d5aec75ee15592a2a8724a45d712662a9f133928529cc8368c759b0b)
(k 9 15 0x25c9f1e68d879a5e072f0d13994742e06425e6870ff40d3e40de72128e4961667bdc4b94a678ff26c7f92ea54f879c251b0ff4fc0e5e24c9f1cc7c92e67a6c679034ba964226c938737c8732449da16a54ba4c5292624d36cf7b88dd6422a94a43037f8858ea344b827a4deecf126319fe1cc4e9ee84a4e7647481c844fc25e72743ab43fcf393a2a454ff49d3e1fc8b3e50e207252128e91d6a86140d2792c1c568c2f92364260640d2f3fd17154d8f327c13f033f8873fd1715125798f31aa7f19d3f076689f0833cda24fa147f9e62069f2b51d23a84bced246a2d4ab119e4f90b4b48b0978599f3f10a4559f1b19ef74391525c91264b11033f92e48a7c428951d4850858e9e66530a1c1fc8b1ee8543b3e120f3459226127c7bb3d4a07f8ea4c476160f78e99419dab07b4a1c20ed54b824a65354c28781bcc46d124cd0346e0e9f66acc244a526c87429178a8859f290a944d65e7ca56aac251d398839a2731e64893a9b1222c5364bd21399553cd0b43c248fa4225e918abfe063cc2672583a168aa0690a942173343a431d0e62570397a42184cf43c252eb713e4552621c8e9fd661fa6a8932ceaa91097859ee3ddaa3ddfb1d23a25e12f3067c252916e67a53154892979d84ca10b7b8a0c5467c7636931fa27d1d848d58691d4561733122454a53053f032169390910e66ca606f34d9174a47ec7419a652552e608f7678fd584c152c242c6922c30940e53159588bc252928294c542671784a5249c24daaf78e845ac44fb362b49079a2c79a5d4a2c4cd8a845cccb18f78ea4c45accf36a94712e81a7cf34acc446962166873dcea12e9f4a881a7c24e62910aea4def1d6ac360eb9))
(k 9 14 0x12783a1211a912967c9d5fecf0e64250746cff3cd1642421e770742cf34ba9425cea292973291b8a90b6a88b3dd4a073529aa32c2d9a3dc3a94a8910baa996123dd1b35479c2439916a511d12ef36a93346d3ecd83acc1f29791fa5a44e60eb090e66ac741ce6284883cc509a5a45ee41c7bc2c4ae2e4ee0e0f7959cc7ba0e1679a9499a5e909077bc742569d155a5883d55ee733a88f20e7352c252eb720e1f31b41d6e7f8d54961608d0b2d541c1c8a9158da0eb723e8a9362768383bfc5b92e839257b8d566c2eaa262928f968c5c3da7649697071aa26e4a909257ba2a3559b0ba3846d43909331fb537badc484ca528859fea33aa6442d3613f859559da0c4c67685ace0ed58e88ba0e811314951783b5483c6c50d06ff2422c72520f1b3fd9b0b4f86a9844f9ab2709f3560e9511749e1222aff24ad583d2cb09aa849ff2112a3293252a4e4941952eabd8425d36d58596122a52a25fe133aaca4a4bfc928959888d0ca7fa4b560ecd79abc12651bfd0b4243fe3a85d248fa17613283a94b094547e89328dff1b146669ee4bc2d3645cff2830912e951154f90b4bb3445c9749a8c33e122c26aa5e2e25e16f7959151eea50f7334b2d51fa9511b10e6692b334f849a54a395d8422a9f998f7334a395d260eb9))))
(br 140
(br 75
(k 9 15 0x4a4859ccc723c7a8ca2563d5e651445123cd1d4247b9e6f5266a9b34e29d1ee3dd06798cd3dd6323a48ccc52cf78892283242f332820ea6f768a943365214a4e9ab6b19a68d4d6e4c5391ee66c762e29441841a55aa872423454a66ade761534ccaaac68352bdc274d528b36162549d29666a4227d2aa512ad59193d48498a429d08123d0b528a549cf54c5aa9579abc4f84b4ec7e9ef5342c7b98e9327d2219a9319ab71215799a9f4eacc8aa4e7b8f523b113453a42cb763888c9daa484d51faa51e7271177b9ab1d2164ea2f098f87e8937bc744393e21d270918e6abd56619e57c9c27e714389fc2def1d0b733d1722a9338c241554fd2999cbd4b3dce24ed2390bd42129ea1ca310a7aa16f749a461aad0cd3dd1a205aa21ca33dd4a45d3b19b2321a51840a95ee425273367629443a8ccd91c74669ef2b33859b347b82e88a1b616b366adccf488f74ed2312b0b16e424f733a2e6ac7c1ee9348a230d5692706abf6474b2628394b4be1a3d52b8b87ac8d0b1463f5675f4390d67ccd3e49c93bf44ac248a8a524e132f1aa1fad5988d559d2de6b9)
(br 70
(br 87
(k 8 13 0x8bbd418646ff039a66918814c5e6b96a87fb1c8d9fb1f12a1850ef352cf493879c442b50e21d2b3b14a4a9ab3183961115a091548c7c6a879255e7317f888ae4ad45c2053e56b561b4b14a2770d5693114aff79c8454c29663335b88311e39a9616f71ea93898c561642c4e4fd28c8ebe42c85ccc45c8d0e49c445074b12b399d94b1fb274e62e12b3952c7a94b2723e6393147d7247c55e6b12162171f2732111235573312884fa5442d074ab54c20ceb91642ab3932a0d62cd)
(k 9 14 0x688b23290763a6c79a3a11273988f74894b0e679c844d92239bddea22499cc4aaa630766a74419211b4d13983459a834ccf34596320f3314b35bcd8e23a489a27311642922215a2837ba9431e4e1e6a539893a7c9313e489e68b08aa452649d1579b1c3a9e64a94a09186c6d274e9ce5e454458733cd3ab7083ccd1648a6c4c5169fa5852ce6b724c999264349167a6c2567333a95ee26a91344859157e88b6a85bbf50b8f91e9b26668a7d9ab911549cd5979271a2ff3d4d5a587fa2c52b1d2a22c8a933a5b1d0e31c6790f273d54641c889a2a51a2cf7b8cf19c7f14a8b31c45def1d1e67bc9c0ff5320e3612a9090ea54548348d8e5049119f2151bfe3e115458cf51bd49d8697f91533deb2123a5cc447b9074556e9186ab428dfe1727a8854e5fec7116272ff63b35263f452c6c4c4f53363693263335b8b926c42def1d11b8590b8abd424e472707eb1e463dca331e16cd31852a0c8f107436668b083c6c91a0f27499fc9188f318911fecd418555fe7eb3432a4447a9526c79d86731c4bd474ed164c5156393b42ccf330ad458cd474ff4358f2319a9887642d233391d07145bfc3fce2cd288d12b54aa34387f91ea30834e91e5c94af78b88f0a3cc5728b1727a88b8a88aa2c8f52b1de6b1))
(br 88
(k 9 13 0x1fcc70f34aa2c42a2ea312a31c4aa4b274e91d424c73549d51a1c8692a475316a91d4241652a6acc53a9b08a9a51d328849953a4246a98f311391a509868c7356630708f79c552aaf11126b3949418e1a3dd0959a14ca26a8ac7c4e90963acc554ca49cff8ac355a2bc8731cb31ec4950e4e5279d8c77999c57c5d2a9110a2bd3a29693a629d11718cf398a14be2747fb1c85a2ef73d8639ee952675d12a45d3b4b16e63a2e18d177ba156631c31cc679a14438c779a562af524e3d4d14286aa367fa14799ff154587f9443c90b32a1c3fe963fe4f175188b8ca45d3a7f9073fdab4b2227e9ff2711e6ac555e236b708f42c2c4794752d3b177ba942be7631c9d318a52750e27447857c2d3a6309d85a761466531c9d91a1cce194859fed1166f51fc10e9d85bdc9d90ec74982cd558d9fe650fd3fd463f4aabfd26c70d1838af21e162ab397fa74a215ea541c47bfc4d8ff4e9c47fbd5aacd)
(k 9 14 0x2549087fa0f2d23f17146967b99a9d1fe838814eb540e6817a89f5787bb3d2242c9d18e7ba4c8d9aa4ea7d9ab308f7b90763adc244d1668346c6cd33888922688d527eff3cd2d212363f507356764fdfe68b35161cc51ca2850a2cd11f328853351e9111b4299ad17b85ba167313d3356e67a2c85921a388927c99b3e0e8ba8c5b91d67a361cccd4746688f42d1e16f759917127236ff8fa133d14785c848b8689ce16f728e164a210b9290ba6965a2cd0aaadcff3488ba74ff3d8ff4f9313d4a3bfdab4b24e49e420813da74ff20ed5a5bcd5ea510e33c43946513569614b1b31cd514a438614abfe7a24ca533dee22a9127ccf22290839a5522a5052c85fed58f867c9c14642ff093939217f9a47bc7433ce230c243dce248c9db3e42f5126918682452a90a945189110b0b7bc74388c23dc63a1d2309117a58691864246d0b7bbd566ad))))
(br 75
(br 145
(k 9 14 0x10d18f3121af5042d8f2b98881c8490a75ea20c4e9ac63a8c262f381c85a2a512121ac11264fa75ea27c9d26642d8e4fa459ab323a4889d79883a17550d143c744abcd4a1a31519a4492a20ecd688336670742dea81434688d13da753e242669f43c99a90bd4798914fa55aaaf09531dfa1f3119082ba0f292750d35483a1a4367a4364345578246528a84a96623551fa8a8d188a427d19e5788724d230d9384e98e6aa1b21222909a23453a2443eb458e2a29186a1c6aa8e3a48427ccf90a74489270953099f03a08219670390b544fe2a6086aca52228a8d0f27b90c35eaad1114359e7989121a81b3cf311a44503435aa1e7032071152cf4d62630740c48c34b18d59f89f33e07111225684895b03679e72f0a51aa7b568ad6783da948ab55e620e88a94868cf88b54a09a288c553f4b3c83d88d48bf50d23e59a6a20649c450baa9946889f4688690368d9c8b56c5427ce24e5226893a1650d56bd4b09823455a4c5fa4fd2740c1e55a79d2e22a54388aa449fa4e68ab4688608f31556a7c499174fb540ee6f21d5a1dc8121e3a2043cc5c30a1d3ea55194f4ed31222ad2223f662f31115689f9ed223f5e6d50878893341e52273677a92d3f5039892d0a69e9472922317262aabce4e9f2068687ea07314ec36c9e22cf4a8911ab5134468c5494a624b5ea0f7316ac1c6a9152631d43c2d9ab9)
(k 9 16 0x27c98a127ab3c7ac2c2172b13a42d8ef3989072571742c2426b97a16f37a89dc1cf368a9498a2220cd5838d120c68cce2e14568a628ec5d3e27c224f58e9cc5289d4fa0e1613252c944e99a8909f102cd21e0e33616f508f91e61244815287aa630b41daa9579abc29448b3441c3ac2d8e31d224e89b09d31cf27bcac8586199c1c63936274c783bcd4b313e8356629d121928754547cb5662cd448498a541c1c3dd06335272b10e7b863a459b0b10b43a424e90718e9fc2d9af37a88e8a9c559a3cdea992564ad064549dc1e6679a95a2b70859e67d27d8213eaf4e92a103252164fa543cd3b27e0e5852585a459a0d54bde6476770745c16ec7489821453a355330b7aacc45421dfa849eb174f8fd8e8254d588a44545ea66840a4def1d9d828e235f052c251149cec84a22cf2664c52651c5e56334554d5294a22962e4e51114a81155329ea529650f1d0ca7a966194f549832a046d255aa9113343a7e16b9))
(br 87
(k 8 14 0x1ea9ea8c5cac42e4ad45dfe294d5224ad83852a24b92b62245c408d598c1dea1d4f5354ad09f21d231b86d2c3d6628ba3a90844cc4246622727d8bcf5fa1729107d9e9331fecf410fac12c421ca32c4953f87b27c5ca1e67318387928c952e458912294d53e92b318884c9aa9130498ac5211222b5212c4f71186c9c529aa04f9e73d88a9512161aa9e69cbfc2b98e6a9397fcc52a254ff4745192b1121659dff21568408956ac1c409aa58c2c3ccd5528993cd622cf2156bfdea1eab12aa4fa544a94690ab61a6111f28652e3eff0f9439462952b551823fe43495691121c95161525e6b15c84aa42572e4b08ae5cac5ea304a4ac2b113e5155b2186c542941ed4b314490728290bfc638616acc52a11720ef34fa048e9e6b15c89c94345de6aabfc9c8d598c2c588d598c1deacd)
(k 9 15 0x10d48c9c4893e3e89f86bfc638c727d4618e8724ea368a943fd163d47d11b7a92a41cfb3b107455eaf33f88704ebcd0e8b0873360621e36674d87aa1a68a1d462948e9153e8b0995230d10e52a547f9211f481a0e8366879c454ad163ac44384fc0cce1f4f5182872c64a87fbcd622549d9eab18da4cfe10d5890d43c748d9036a89109ba4ac52121e1af510721e3621e06ff4583ec1c871230d1aa45c9186bd433c87329aa21d152461b2710d8384d59f27338f918258d2481c7c304fe58c350eff519074450d45422aa5588a4c550f1d2369091f428b121e2aff10d485fe4a88aa2c8199d0e9b20e8683e9bc7ea1e3a0fa86c2c40d153390f1f7fa8d8ead1624d93e282b0a62689fa83a7d9a2c4cd0ce87182668916a8cd33a7e061e4953343f53944676b112a13983ced631b22a21d2914b2560e86a2acf12a759387581840c0d9a9f3f8889e49514947d0d4da1c8b9e6b109ba0e794f87995b6f19c3ea7d0f031033f53617c3ec1c6d1fa6a9ea814c483b453ecd4584cc5779ac4cd0f219d0e9b12a12279c9d15589153f50b66a4d8eb9))))))))))
(br 89
(br 100
(br 122
(br 141
(br 48
(k 8 12 0x2648c90ab116e1827d1d4853550ea10b0a156210ec12c53625e85d853215c931bcb728a3566a10b457ca1d426508f2644c91e4d98e1618e8b1627f7988f21679a2c9b3784ca2c669629b5b8f710ab115f42b353f571ee54843a6c43a7c996087d215090479f55242c656219b0f41c94bdc4d5293dd0a548e6b710f9d9e64a4f991a5e87509ec8c929b0866d864a3de7226a414c89ca33815a49e8b127e6b710ca27ca10b11f90e659ad850a91)
(k 9 15 0x52c2f91739a844ecf33d93e91091558a779842b049d90a915bc4c4c8992b54213331608990f69548bdc4a92249491a07313e9254753512345d2a9acc50ab12264a5517b85396f1310a57bdc4f9293db354216f133dd821033e99a8b1193eaa44fa1562351363988f0e70d2e85a9cc18e9b428a739a044283fc5c4fc1ca739a842967f31de6277391cd1e2ac9f42a452a41c182ab398930fa4a9ed52a71523049139ade264e48ca62851524a48c9ed0a28a8548d3c10a919a85ba4653130a124498a64f623c9924c489327b27e721ed52af0266631731887c8d2f3d8569fd5613548c3c5690aa14f80f6318a33542a84c1131a590a23287abe852666a915b9cdee1454c5253ea443eaa49aa624c53e514245f24acc69e11e5d9da26855883da5426c8f27eae11ea93da049289f42ac47984f9cc40abdaa42a8424c7b106f3638854f8f321e9f4782b9cc2ab314960e5b0a93e6729ac3c94a1689a0d6e9166d4c52c733352a13c732153248d29156272b53348ba5e8510a993288f2554e254a93dd8423cca538a71ed521cc45e6645e0e854ad45022a454b3498a1285588890fa5aa6c9920e36a1b390b71ecfa4bd175a9cc98a128560891a5e79ce415de63d86d4356f4b2a49d854c5cab4793979a5491a1e0f76192b34439355ba2e21c9f9188ed448ba6b0987a15233d))
(br 129
(k 9 14 0x1326a9624e5830d2722ac58b56a31d1421f56231cab6093f44ea3250cd1aa979cc2157e66a6d432916e2dc91b061a42c60cecf3638304fa4ee7e89c945093b58c75aa1371f1ef230c192c4d560855b9e6a1948838b16ac743e962668b13367e2ae27250459947d1e66d21543291ada45b87bab47bb0443bcc1b63e3de3ab7558ad27691c1c21d3191b049ca3a988af9f4509227597ade1a4bd2313f4b9134584c9558325043d45420fa8b2928558c75aa1633b4bc215624098252d2f48c945ba1697c7d8e1444c9e681079a5e8b4392f3cd2e136970d685838751b436aa44bc86855ba849789b10f3b8394b4bde60af13296f713ecd4bd6e919492c3ccb79282c4f74295b1d28260c958e10f4108760a83256a90b4742c60f23097459233dcbe1a26489d042084f8f64d196c29115a246a3a6c498f73b8388705d6695de6424f75b93b17e6687b43cfc2b92e297134350e8b6aa8652610569fc20e7ba550216c6b29652dee7b50a14475328b0cd2152f798aacbd325b85b20c5bd2cf691948b516e8b8681ee4a8fa558e11348add56cf)
(k 9 15 0x4cc608976ac34a5848936671aac107ba58bf33536af99c1c94bdc14e7b9ed82838c12c2569822c54ba4c1e1a286c15582aec3354b453983392763a8a741cc655d05ab0f25210f4b296af6a93b63917848a39ec25517a59367f29c25acd26c8b34866ced533d9628f12a1ed0e49562ab14b9293d2829528248b365ac703fcfe962a489284954f4a0942cd9694b2c632d587bcc4794b334a96a82ebcd2923cab4b90745cd50cd52e8252cf6285aaf35792f3cc79a5e3ce969722e0f694d2de6af8484392f3b10e4f44b15a4ca4d2f2f07ca5ea12c55a83821c969722d8222dab1733e6641c53bcc2dd070691ee5b619da3c6096f0d26a4b5358c88522c5b90e53d2c5396ecda0b541aa735389124a969cd6e247253cd2eab8783dca49688b2967b94adcc112394c1def1311e2ddaa0c1586264aa3c334962fb545584d93dab4b4b83cea68112e8f1021d5424cb555e2a42dcf366a443cc96956388f12f3ce9697012f5796c4d8279abc12af38cb1e121830d35412a58d5cde8f0ab9bd1f1707530440b548f06a9ed7e99a386a91e3f17e9983849a0ccd126bf8babc1612ec4c9512a428deb1479073061a334b11425893daa9706a9829baf84c4b16ac644a963259db1e66057b35e6670e64b96eab11d12e42c95628f0b18ea5a23e4a142bf3344cea2b18cb548ca5a19b199c91da19e61628f92b1e1e272ad25a26439aae7297adc2663b0726a9792f4e61a0a29d4e72398b05ef0b)))
(br 102
(br 80
(k 8 12 0x45cf7091c65f68708781a127bb3c46ce24641ee8dd56527b4a867cdc67c6c27f03949294ec33b3e367b9284da1737067c96067bca454ce64392567c6d0b070fa1ec9f3dc8c90f1b13e2a72583a050a1bc458fe45cce930574764640e5e8d897a37257da1c9791b51676496527b32bf42bd0f929252aa22e4a659b89b1032bcf70710343caf929965219c870caaf8dbcc5248ba468dc65fa525194a457cb50f0871ed5f332a2aa8c227ea71b8384fe1e7f039d4666879579688c92e7e9724226696c1cf6af8584990726d3f2924241e4af31079d92927e8d9172530a1e0621e21e37252469989a99e1e8dc65f6d5)
(br 74
(k 9 13 0x31d0f13d408af99d17262f7678813dccf23298bed0e1bc94a4c87262cf63867a4a651177d91710a33a049da2e7184cf484a763dea61cd1321df667c651f1b09f1ec4fc6e5223c9ea163231c8da3c33e364798e7b929614a5232131b11e338f62fc8f25a1ce367b276276cf8da1667b0c950222f09043c8c9db3e3631e171911b3d90e46d9e46e164ccc740c8599f1ba8c94e246c9ca9a7b1658d90a27c8d98e7b92a444792342ccf6395306fa98737c8f6cf8d9c663071411227b878348f70f44e4218e410b5b090a811c6124b49719c839c48187b878c78da4481a36638afc3c33c0d03411039ba3663c864a424972530319e8b8cf3389143c6c1c6128384b85b1e62f308dc1d039291b25a0973ba8c2ca7a7621e66fb8c90f103a8903a0c950246489cf64220e0f72d85b1c85cfc4ee164b917226fb0e30b45ccc398a731ea631c877dc6e62d5)
(k 9 15 0x18e1229b8d84dc6e8a85354309021ec23cc7a4d043d8f3a0a05525e442d0346d3623d1b83cc5221f689a1f3d0a98dd3c878a98da6c81a3663c1d622368524440d1b1952641d2e40caba2c974dac481a7211e4ee7e8dc1c45956c21e70b16e439e667c0c99a0645c8711ecf8dc1ea2a938c9443cf731d1b355623f52548842e36bd126b108f5a867a3c559291b075aaa7afd25a46c6392f334fea212e75aac2c4ecf629d264ed0efb6aaa43dcfb4790b41d8e0cb55495358da44e227c452c48d9fb5511b3ed0b0b723e8261548bd4888f1531b1f6859073f676c758c943f8936392342c8b90efb45b54fb1911d27e7bbf43f6831b4850a21ef341d6a6a831e168dcd425e8f8dad4d58c829ce71b15e8117a91042e6f0f0cf0310b1b5ed05219289b16e730af3de262bcf77da3c3a90a92b1c0e265a2a6a41ccf3ee4a31c18c7b3293757ca2b727d0a0e28f5ac6c25e668db566289)))
(br 87
(k 9 16 0x1364e51e6a9824e46aad63252c8ece50916a42d1d6ac8485a12c116a48c43d2daa1aa872467b60cc5321ef0b1fb194899415248c1c89bcc54d22fd085c1c5ec6e629910d919e6c1aa8f33f412263136246467b21e1ac1a28f307b7988722643bce821ec89bcd02a92368583da174b3ce26988f322e9dbed0b90a6424c839ec464baf389a4444cf644c3d92ebf8589943b064a44c4e4a4c4e1ac109786a7b2121a90cc5aa7d043c35821f7210799ee269113244c4cc2cf646c7b43b064a1943f50e3f57e10e7310e514f74b1e647a5e27255e8993ccfd3042461b450917d885b057e42cfb9086087b4cd2ca9a5e27253a89321c8e91d9088dc2e629922651642f323679a1621e1ac15aa24799fa3f68a30452c9785a64484bf4d95221c86c1e967b15243bce4a54c60a1c8d87325e4a0e68dd1489c95830b0f78da1a46e1620e92984ca3ed4710b89c1cf7145919f687399ec0ae7b25e2646d0ef33a887bcc869e60c34745c9785c8441cf612e7520e7b85afc45d0722e4b6ae57859e629c79830cb617070bf4650730d1cf63cd0f136aa8442c498f3a3893838f34bc4e823cc870f643d1443c945151386a4a891ee3ee263cd0b4b9d58220e8b8ae4b9d43560e51cae7b216213471ab073dafc4f846d233acd5293dbdc99a1251446e8a657da1d424ec8987b86c8c84bcc3550da398e4e5ef0b2264fa2e1ec3dc36463547b425e627c99212356264fd4152d23a29d43568e1094cafd8e7b9ee16610f93562e21d178d8b51ef459190979cf4498c73d90d3cca5c950e3dd1715287898931ed2327cf345c9c8c755e4a31de70ba2bee42ad)
(br 132
(k 9 15 0x1c44bb04aaa642dc8741e3620e8a85047994714884bc1cf35a8798918dcf41cc9f8d9f424cab2c51e3cc3cd2f9ec6d0e7b9950b1913214b25d83453e85ba0e910f697a64ea04fa5e8738b049791b4bce2995ac34609fa10ec1a2883bdc83a1c3dd6efd10e3ddfa7f1224d489d54e6067818e68dd550ec116e838f32dd36973a8bf41c979e6838878d9ee652a63f5567993516f538dc650aa1043a2c97899297b885a36819fc40d0e8b17e7b91b439ccca31c731830d21a7111b10e46d434b10e4dc0cfe23ca1398ab1ee93206a5a1d16650f721cfe26c8745885a3ca1398f721d2e75a28819fc9f06558c3433ce222cca25ccf3aa1c21d422fc873885093c5099e873a9ce6a33c9910ec108d89667c350e715a81cc8799d14678c32116a3994b2adee43de61cc60a1c21d3eb18dcf4478f3559214d4b121e371942ab44360640c389cc868e258cbd5a1ee851cc8ba5c26d3b94c0e0e21c29c6a1ed2f13f179e8a741d17a99cc31c98cbd0b4c95b03153989078c86713f07107349621bd3797a1c398e25888727d23179ea163644c5591f0f46c48b1c48454d1f198791719c878da1411e530309faac8cb1eca156815aa5de695)
(br 137
(br 75
(k 7 12 0x892b44aa5e3de3b2916e40e5f0d10a15b3f52de6ab0c144850adc713a8799c4c15a8812ad0a214755692f41cf34aa6c4a50d03deaa3de6b19a99c44650d25a87c96a6893a82dd128f112ab42847a53070b0a328123c8caae5af34aa44858f3879ee4b4951fa87c95023f4a0a067c8b74ce17251124f502f3a28b720687a5b0721ef33de5240c5689b2fe621330b90c945bb061a7d)
(br 129
(k 8 13 0x1f6a797a4cab07b27ed51ab079d8d5978609d48510794b544a5821822fd17296ac342c5824288b6a89308b329ab67127079d845b565f253093b3f451c8b94b551b15a15b2912256c3450b549e1ab2515b294353133cbdf68728e496be979214c49a95247cc3258d92147531122458e7255584885f9ccfb2507b3a8bf3dd0aa10f74592f1ee7b39ab652156892a45051d4a52145ab45490a26a90b04e6a16a88b09b6089b1524d9f5164892c24497b04fa6ada61ab703dca52a41cad5a8399ef2911d92a631b4290d073a8a83250733de52505318da14fa14b83cc45396e16f1b4489da971b83c9522cf)
(k 9 14 0x1f4b708779bec5396e52d0f0d0d5a587d35552fd0fb858264a92bc2e8e8b86abf4a5c34a39fa1ed476a92943442952d597bed0e15b454a456952d5091a587d54c356f3314b9d9567994b9e9411523dcbc2a67ea5bcdf61e6a95393d1843e9f2850fa8c95aa95b843ad4912628c8b7048cc60ecfaf9f68527a8ca1a092a160ecf2dd224d86aa826f0b59d9e68325efb43aa4ce1079da1cb794eab0f62454e26292d4c23c92a14ada0854922671224f9dd7c3d84893e762142b89e911324acc6a74b83b3ca7aae1532526b0d23261af86f978892149114248aa6a626c992a441e9655a459eb739c6c26de624c8f83820f2579aa44aa454e35491136b52528d9aa850f38da1a4ec3dd1daaa924a7e93b8d93b2c218687476a8a71848515aa915a8cb55e68b1aa41e4646c5a92a568ad6ac1e764950709ed0d16d5a39cd0e13648c6cd51aaa924a949561f61a6a87d428568fb2515ad554a2c4ed5a1c48ea850a0993ec945095ad55489ea1486cd45395325489cd6f0f1fa5b85ba84990ada2a3d8222c33e0e955485bca49ea6267c6c8ca1e3f5f68f428fd071284e6ad0e62643aa84c2c12d44a60e435295696a46d074aaa44f51b3f4ca46e324a4ab23294a3b1b56867c6e0e854383e95465129a792983a622a6b78693541cfd8c9d4296cf83a54838f94485599f1b067c6ecb0798855a3c4d63611232cf556b78ca1522f7)))
(k 9 14 0x10b1822560e7d852e0e95039d2d324ac8616c706a87b60c8e1a09333d2ac7838b716e2f5822dd6d6aa5c2157e0ead52652ac785ccc4398e858b709548b1c3eccf9b8915b8d52558f3926e5b9ce1a42cb72c427d223996a4287f58d4c1cc854ab3c6796e33e962d45e92a8591cf60f1b13242a4a1f49513e859484ab1c558c12558f211830d18297ca4964bd1b17e63b05f7030fd264ca10d31e072f0f94367254a06b19288cbf50346c8dcf48cac483844c6e7a20f0b8cbdd0a05ac855b0d41c31e32fd15a3286541c6394355ab50a2b5075a85096290ced2f6a885354429416ac940cb216ac34c210a1955b2915a5ac34c767c0c2c54192890ab2d586842cc525141286aaad16b0d678b51415a93150491d450b071aa4c56b0d9ec6d0e24a6ac3490a0e7eb1c929fa4360f0f13109731d7f252625888525d7ed599858c961f0b13b4a64a4956e18e554c831e469dc95fa4a52112992a62bf4296a25e86c84b1568b525c5ba2c4beaa9192c43842a857e49563696ac0c262d58685b99e852d50d9e93d15a6a96b0d909254343290acf0b52468583cf50e2728195325116ad15645952d558c6d371d))))))
(br 95
(br 137
(br 86
(k 8 16 0x33c50516b712e3ec7b7b8184f6990c293579093048b153a290af7206849824552345a1c4547b98526af328af3dca325c4ab3c0a2a945adce7290614993210a5f224459462dd2e7d28875254a1a22978b1a49f6aa24c875a85bc842bd26613043f92a3ed2eb11094b9162971157a64ca0f6872bc428cf2dcea5f08b2dd0e579941265bc3c3da174f2b227ea3bed4ba8dfc9da165b89333cb7118cf2c4b732d564a207559783f916b133c932de867d50c34318de0fe45a067d588ab90ba1bdc88c1c0fb3b83a5e9749883d2cfb678444fa8b5ba7440c4ed0343cfcfe5193343c8396f034e8a39ec24cfb0745c24cfab7058a22a0cbcb7818a18aa1d161214c9ec9321d5ed50b70f65bbdce61fc1ecb79fa2d0eab)
(k 9 13 0x2dc5ba8c3d87b6aabc6a956217070a186add460573da6450932d557c5408b86c2c869ed326787b21a8b5b8b721c6110efb0f6af0673d96ea36accc518953d8a58ca7b4c90728c9b1ed9e1427b10a4ea6c5493a8b5b845add56f70675b89fadd465785ba2c2de16a39984c9ecb716e494429f5330b2adee27e13185b5667471294cd5221a7d4cadc13acf48e964fc588b51cdab33177949ab039d82653a6acb42653a6acce17071265b99e55bdeaa831ee16ea92c43f6aa92a868a2dc7b8f76793340c4dbdd6ea1266819ee9994850adc286667b86722c9b81a661a40d11136fd08b28e16991fa3de223dd0383a4c3dd36cf1463d51922265458fd075a7a66f727703125949039d8711faa13ad5d36b74e85bc0c2dd36f75588545450b348b90e5bcccaba2e1574da856ea313a4c885a0442c57a3a0e8b9ec8750abc8889d99f072dd422c45b8cea1a0c0dab1d04c942d5839297b84e885948af6ac1d260a1d1e1ac13f42f68f0704c9427b50c948a18cc1e76d5438c13f4117476a87f60a1d562524ea6c4a5524c93a8b03f3985493a509cc9eab156286522c4c1868a16acec3d8674d89d1eea139d4d6f0f))
(br 125
(k 7 9 0x31c6acccf721715085b1c8aa16d54c885b1c519576aa7455daab53ace44cc88d1dee9f21e15a7b918569ee2e21a639ec8687563cc61610ead5e89906186a521a461a2ab526af081262266958c9d44a93a1ed2550c3daacd)
(br 133
(k 9 17 0x102869156aa2c1428b6ac3c6ab1c5b98e6ac0c568434b9194351619c6a90c8ca2e1e22c50d55639aa6715586cfe071122a28e66638992ddee25a992f45890d35432aaac74c89d5eccc31c654cbdd0312d6393a5a8a340d7a759c8284ab42bdd3e274a31377bc1c5b92e5198e2de1e2de061d4ab142997bc94a3a6e4961e436071125a4e8b72624eb1c3396e9716a31d3250a8e6681b563a9b03ea756e43c4fcc5821f49f8889d31c88a1d5b091823dea64fc8b90e2b4c14bccc3395a6092f5bc0c2de32f78690d26c43c9f6084b8ce7d4c87d0ce8b5bda47bd4d3a12552d435bc0c608855bbdd56156c10951f48758ab58e264a11069fa5cc70f64d90e4e51d4b939474ad63ccc4e64a8ec0c968b1132c12864a21c50adc4a9427b8cc3daa204508509d53ab72923de725561a5545f4ea642049fa863a2de72d551bd49893e27440af5461469291990844a8e629d5b919119388f540a744667e49499c66aa20672495194861e9507b21e7e19e1ea16ab344848693b1107b869855a1368113a40a8c504c2ad5e81953731102f531c0c2654553645896b1cf625a5acc4f59c863cc498c9511456aa751ea92c3c839319290d889431d09322cea3e955032c46aac73dab53219c99a8a7a8a18e98c4e5ea2863a08ec5536633e916990996391583a4c1432d4843d5254c6724c6426115a4ac44ca26443cc2a18aa1c24cc247492a627d1479cbd4ad4c815cc227d2c8aab48391799c74438cf0f509edaaaf)
(k 9 14 0x9bcccc725a31cfda5c444fc341d49f99c1c1d4284e69f8387c96a4c9d49f88bdc4351699839c1d1156c8b15aab878991627ea22ad639073f47ed8c6a9fb3320f0f09333c9983a22504b1156a1275faf74dc744c8694c463c744caf50e4c441e1b1d18e43e0ed514547516ad4982b58e2b61a1d66243456b1e3a9921a988ada2af486a3a988932655a15d172970750b54f6af10f6a88ca628910f464e20f6d598a54a913e43daaa17e87b9ec9984fa6deecf050cb50f4093e43d3121ea13db5498838cc53a40af60ecd04c98256d2e2a08b6aa5f4712e304d50d5579ee8f210ab56845d1d8315868ab156ad07b50e1a4e956c10a19d9324b9212427b8bb561e3047b24aab7b820dab4b0a09a4498ded52c51626250a82754d856a2c5095aaf3dccc4e84acf419563498692d505ab0f1162049d4d8f61ec2853e9b94bde0ef52aa24e5e554fd919234f897a7c67819562a0c867610e8b97ab6123f4a32dcd509b3552a44833b55429f0d59d96f0f668b733cab1294bd3b5b8d567956ad12f33c33e433b2ad5a4ecc7354ab2d455b06734112f27d422972f8ad550f18215a6aa4c9f4b9ee19432c35394c458dab41141355164dca60f237a848d2621b234384c9956e4a49d3559e8b0b72644453a4ca4e5e3f43ab549991a6c214ad08b32a521958e991625a94241d55328a1a0b550e2641166543ab41fca0a2d0ed510f5561a286520fe45a1c9b6ac1c6a8654cb1d261326aa1c4c93a21d43076785893a65284274a9889435502ea86522c4a16ad056f3b13bab86a95a87a181c6aa2a6821cd433b5baae3b03))))
(br 90
(br 102
(k 9 15 0x464b947485a7c7d8b985ce425e711850e1f2a0984424ce19d124e51d5c9ea81498f94759e12a612124f5727aa053e21c8eb3c3d5029f51837af41f261204ce1454e93030a54f5284ce871f24f63acf0c240861205ea2a7193d5429f42c6c98a32509190878d91f315e9314648aa3291a0d39474518f933a3b1b6788d89ea5a9cc6dea5ca048da853f0712f46c40a374184840a364291e93296422c22bc9b99d418da04499022053f214a897c252d1039086584cdc14667a04ce43c6d4213f1b22e85a3625b0b2731b4f90367a05ea13949c3c1539ca5e81b088727281a0c545089bc6d0238c2572f3103a0846df33923612f3f46e171d98879a04205e7414c442e7241ea211b43c0e8242e631d5c84f9230653f92e83cb5e7494c49fa0646d079889b206651022048732c1eab1d13632c854248c6793f1b10f498a52859e1c4a143bec5090f2bc9749832984710caa143c2e32d5)
(br 103
(k 8 11 0xf3354979e66abec52cfb56c6c40e761c48ca0ea145886a7a892daa107f1ce6e41e82ad8dc7411945d2de652e062b5194dc8c9424f95b4b8d8ad2228395b030714f8a321d5b1b39c2446de6474f36a88cc1d11354445ee2acd581903067a0cf6371d121a5a364860624288c6e32f3448f313242c6c41e3681b5542a50fe459394750e4f8f725e8ea0f0325e2833d8e8873dd3f1b4793314e41e3a20483a1d3f1b20e46c88d2c88bed0f036a91510e44c7dd5ccf1b1162468b43c0de6b91467b845cccf783896a3b07156ad898a314127e468ec1c9d956ad8188382272d83a0696a312f8aa3a23c9d90c0de6f5)
(br 94
(k 7 10 0xaf1e6a511b878971ade70915e0ea60c0d0e182879ccc427c446370f102f38491b42c8495e8311b5781fce242c6d369f98a54518a5888f329451a8e8788aabde71314612aaf28de709408a320e2553f1b20e7ba36879e71338c6446d0687827cd2852648121ec18489bc6c3de22519d460c3c46ce29f4d827d326113985a049c93f111022168744b055f0d)
(k 9 14 0x43c4fc6c40bcd0309f29e368189309f8da06474f34ba04bb2f1178e9173a88ba053e14f8aa3a8179a8c45c8d9bc1d60e932ae3a16150676932ae1e26a8dc6422cafb0a831579c4c22497a05f622efb22a4be23032da8ac2c3ec8b9f88ac2d5e11657c2cfb9988b81d1cea0a332a2a546670b20e868cf1b27655c0e3a22f2d4cc86a0f1b40d3e51d17222446b30b21a07b1ba5a7b3b13bb0883cee83138785592f0315541e82505519ec3cb1a762be968986529d418dc644d52f409421848da06831579a1c0af525e6a35c8832770f0f343e268920e328a5bcc3ad549dc3e262b30b98a843a90b8794179ae50e2bc55509419134261e871361e687c4c7990b87c250e1319ca1f0b3cd5e890aab550d4390f3cd5e3549b2be623cc8784a848591707cc6d0f2314b9cc2d0608d985f28742e1e12143c6de6f54c8ad109878f32166ac4d1242cf92830956a1c869e644cf70e28756a6c43c4bbcd0b439ee08f439ee22a96d04d589c3c2269743bcd12b9096c4de629c878d92342c908f343d0606112a727a5ca5c216b94091323d1287879414c5eef555843a8441c4da0f315087da367556abca5a1e21d0726d422361d471a5a8c388aac6cd28756c24519ee4790e4f50720e10f1b9ec2405f8dcf52fb5891a368728eab4f40ae44b5218790f81843a6c7baae464bc4c902a33de164e557085438e6a708151a5f158dbd53ec1))))
(br 80
(br 102
(br 106
(k 8 14 0x232fd40c0fa878cc2c4b43dc66161ee47071238391510f197d88722acf818af119519154655e8785d1c9da2e8d9199192324667c6e0e0e232d544b8a1cdd079fa37312ae5ad5799c661620ecf81c7441d5e1712cc6454d233995f078d86781a7c226819694922e85a1c486168aa0e97a59494755f1615262689226f525b071f643a8c224f58592d83a5e7e3f5150f6102658589f21ca4a04186967b83cb55e13651a1c0b331448fb4d99c8b90eaf08796bd63613b33c851524a94c1c90833da64b3781bcc91a760f6af11d494cf4f1528979821e772d7a879abc9181ed5f4b7992345e3621c53a4e76f5908931ec15ef3aaa4a3cc579eec26527707948838cf1b22efb0fb4391b10e6749cec578872bcf68d89fa6b4f2bc4765a8d94d46e7e8729aaba373b33c2e330f)
(k 9 15 0x1ec8723acf1ea308f726317a999e9f11b40d198e90323b1b67a8c8ea3240c8ec6cf7919294ee1e2369bc948dc648d9031d43d0a0f746e4b2311b9b843bdd1b91c7491c3d621ec237193da4448dee81898c8d378dc759e252af040c8e8a949cc99a0687ae42e55e48c98a535339c6c8591d495294084c52925319a99ce36854fc1c45c878e90f22e2328791c74ce22f0f3d82e6468cc7442a468bc3d6246c52a445287b24681a366732c7458a362c4ce45cf70f4983d8854dbdd030a73dce65784a9844aae4838a5255298cd4cce184339ef5342c6d3efd03ecce8babc9796896a0e7f19c92a5c9aa5a9f8784da0e852944ad5483c946790b2c51d23a8592648525589fe1e2135510b49963258193f55484ac52e659b8459362072343cf67f0f6af1378191d22e7b87a4c42507518f581b3c26e0652d0726e1e52d5e9f9490322f0f3ec9724a3d6424852eb120e81b3d3a26c8791d4a6127e9940f70f94a1295252f51261ed3e3f4a49c50213f32a5d63155c89f15f171531eab94f99e670fb4595e10a9b3d6f254a1e36f3))
(br 103
(k 8 13 0x474fb6aa0e79a2c488b7355725293641c83ae52a2330926e42465071078e9e68b0ad869152b4858485690b378e8ad1aa9bd660e7f438a91e7193eca58712151d2b60e7f89c6c274d54fc799372d0f541c4a4faf3408f920e799ed3a25af56ad2e2620e5055a79c4c2062b094763641d1320f1d10d4554e3562e52e0ef591a8c6a95a44d6e1ab3b13b3392f1eaf345a368711d8d89092a677991d51a9c94972085a09aa8b7aa3b079192f46c0cf475c886a526789b542366ac4d0ead7dc0c23a7ac0cfb97848e3b030f6558f54189d2ad228e8274f74b48c52d473dbec15c7b3e522ab56c4e4a1414b697130f52e696244ad27c4ec75372383844e32712272524a8512226d0a9f2529aab49ba828194126ea09d55248d3742c7636f7)
(br 96
(k 9 14 0x7d0fa1eceb470de214654384250a872bc4d52186bd4f6424f585c3c51a262150e4d91b578a721deaf311789848972244f343deb13538911ea52c7da1522145365c9fdee236879ee53e266121e1ce067b92d505eab91224261e799ea852b50eab1133a91b1f5ea3dc9bc0e8e40c8d95989bdc8585d8d87b1ea9a9f31b42d472d10f374889b97297236a37987521419507428f91ed2212f5322af91127b3e8434c7530faf909d339ed37131ee26a7b3e62690bd442d0e19d133dae61eb72127a87b9cc83a1c456367d891aa71b42cfb39abc246738d956f51ee20f2943ae4ea3dd0912343e4248d417bbd50a9f11b7994f21f072dc55a6c4b54b7989d99c2766720d850787a1e260f6438989ec98a1de66510e10f1343d0b25242e62f3a7842cc287839d41ee46879e67d57879a8d1320640d3e4a515799294361e875c8a0a6221a89a064b28e432320e27ef385830bce272d26a928619685b90f418984b90a4b90c3dead5)
(k 9 13 0x1ea8ea14a923a23a56c4ed215b13a99cc152878e8874850b7a89daa4505357aa148d91d3d65a4eca9c6d0a1f53a7389c3c1ea67439134744861ef54293b0304b53f43c2e3a24a90c0dea9708ca0e261d5ea23626c8785cb63aa310e21cfe2164fdf6872dd46232969598ac2d5e136674b47a90d20a0f1b1f69714b8dabd3e09796c2c21d2389abc4595622ca325e4625d1585cfc3d454c662622caf25e173322620f31504c28a8a8a827554c6c25e47038e8a5a8c972bc22e971927e10f3f5188c9f44399516102a321d5f151154583ed3733a1d5221d5f1b11611540c8d2f03798535559d85d9ac649da2b410f38ca9f2923a8aa5a3cc2bde66541e53590f5969070ce4b9073f95f4f9489707b5492f4f09f8d8af79d2e329510b8c941918659a91b8e8a0c75199d91d1e73f19d2e46516b1065b0a0e22c45cb5ea11657d85079492d116578e625553551e7358cc4e1eb9))))
(br 85
(br 92
(k 8 12 0x16f03048ade264ac6c4450344c504ea8ec6d1e1d48da456ef71ee40d0f232fd43894a3e8dc0cf7478a0c0c46ce71312d3abdd6e1b481a1e4551f111224fbf4fe122b72ee89a1240bcd2ebd21652e363d61e3d4acd56060caaa9417aa1c398f522516b71128f898b727c7aa3deec110312f0f448455e73f1115661679c3c8e87f25e7e1951660c0c5283ac4479d05531b4390f23687aa43a860a1e1e7f059528f312d5b9d5128b8996243c2b9193088ca1de616230a1e1e8b21e79a5d2ad5)
(br 122
(k 8 14 0x81d0487882a901ee9152d056e2c5aa2a49135448962ad8589ea444f5222456220c58a463285162d5122ad8d8295024f522296424f5630f79b1c10216e3dd2d23137b85b9aa2269156d0606cf07b488d521cb124b13428da13a3690d42cd442e932548492ce4a21d47b9b53913b9cc7eaa2433b1ee90ce43dd3640cf325cd41ecd529ef945d0b3d3283fc5c4e61e81a9c87a068711379a5c98a2ef79190b12179c4c85b1c8589189bdc2455a244ea11291369251ef230a7a5c4c288d648dee9b11e0d532d2e268742c3c48892c4d0a0a231e866aa167b03a0921112871e63ce3687c4e5ac1)
(br 82
(k 8 12 0xad15b1315b1b11344c3c44c0c4493a224ad4890f21440c89c3d12b710ead39821e1e79a2443ab4fe10b25141929138cc3c163a0c95122148f2de329102b9cd22ad7baf444c954744a8fead8d91d11e6a9215bd04950e6ad81881a36226268f028e7348c6626b7065184fe1225739ab47ea4a91a064c53d2b6371d7bb3c6a8f78e8f748843cf5217992544442842e22875ba44908732a65a1ed1b8ca130f11b9288791ba0c0e7a4f64242c91c0ca0a6243e7b1b7bc74262889ecd5232889039ec750ef34490b43c4c4a988a1e28f314ed227b3548c836922819ecd598bcd2a1093989ec74ca910c248861246129506518439a463af707f328289cc61a08618cc855ac7)
(k 9 15 0x23719089c3d12bd112c104fa157a950b725e2642dee31d2aad089878894663a25d5a1116aa2442ac4ad0aaa32710e2b156c258e1fa216370f0fe4bab44492e4650a56c257a10f4299487a5a1d68227b0f6aa244fd4b4bab42370f328879947544842d044b9955b0960a1c9e8f38c85064af71ee8dcf49d44881cf479a3646d033f955505193dac426e73858652163681bdd5a054a24ad8da06f767881bdd3d0872c6370d0b18d9e7190e6388ca1fcc718e6123623e8da327f63995627bab496a3211baa8731ee828cab58e9584811e4bcb52b3d27a988f79285bc251b10b3d08f2ddef25a08954f479c965a890b78d9111c48523ca589aa24e6b77b8f323c9ea162badd2f190819551b0e239bdeaa0e6870e6b725e8216f1b0aef78cab47c83dd1b7d8b13e61e6586822a166522a9ea4b2d1439a8fb8aa7a16e4392e751033a88abd92d051245cf71ee8f1ee2c61e1ce8287071af8712ba5d5ac123a7c91908a8cab56e0e6ad8182764a89049696735b953192540fe4d4f74b26a738cab5eecf89a442c4fe112c181881871214ad8d9fc79a3621606c14391d23296a44ad43c07348d06266a887c4c42a1d83035b82dd3a226b79690f162ad3ce12bd1e624509878714255ac14b88da148f2dc7e9415bc3c51d1e4b49ec656e910e24b90a0e239d551948ab485c2424498a1aafc76360ad8dc76461531d0a5add3a4aa4415ce63fab626cf21a2c541928388caa0c952242e1221662495451f33d2ab354255ac17b84c85b982f748cc41ee43636853555210a5bbdd3b1d1aa84a5485a3621c1fcc21fc919cd22f78eab58e9b))))
(br 125
(br 102
(k 9 13 0x3dd9e184b18ca0c438589962e14a349026567a442c62f0f0928919e9962e22e671f28c94192a459e504929943d9261950f1942c6c8c90e2f45298e8718e53c6c21e8f0b419171ec1964a8748843994839ca8c2052a5e83ec656207bcc59e650670cf1546d9f410cf4a89799c4785733b3ccb55046cce9332858a1ec719489172828b8c78cb3c31e32b19c846d263d9631787bf426289288b92244b91b4a9950228e19f47a0ae44b48d9952b310a228c43cce8e4bc64ea25489a373d08dcc52a652c22268dc968244d1546e62890a9288872a4c23889731c8746d63194193b45c58a82b94944ed2643893a091721c9758c661ed511544d12172d5518a0cdd1721e362a49d292811124a9734113a2254b218789512b151314ab544848aa173144a958e237310b1244fa18f214acf487a6e46c51b550e21ed563a25062c48aae42f4fa4acf487a6c22b414c57a3f50f455aa894b9170506ae6725ea0a1c52b1e373112f42d4a294a0a2f3d4ac84163390c791d057224c7ea94d518e8dac663150a3c550f4e5020e2bd246a211b44923590af25c91c2946622b2b2a96421029711b31cd544a5449a468228c7f25cc758c94caf3)
(br 92
(k 8 14 0x85a5ea3304256664553351b5411146e9e8ca559e21ca7a5491a8daa12a1fc8ca2d0e21d46d53ace422e7f8d91751a7c10e89aa48ca2e362ae9b1578aa371951888a2a8ca548a93b4c632a563bcc528a96a8f3102fd0104cf4faaa331112d464fed54a88ac44fd22ed55886abce270f0518b128de6bd8a887af47ea7c4550f8cbcd2a24c81a829da2e8710f0f12da7a3210f4144a7c8a93b8cbcdaa97272254b18790b2f54604099e5e910f70f7e9821ec931119d93197911aca1c0c28b4a840a1d467514e45d2a498b14b8339b49cac289a2c33a5d0f0f6a86794e29c45b3d0f4b1ab39232356523566b0f08744cae146613d84659e8b28c9797843a2c2050ea325daafd2b26a9314a898b5546116d53062658c55e665)
(k 9 15 0x9d3dc21d464baf4589aa329ee4bb0448d0b1d4914cb1c125818e68da450e7b88f1f46551832a2c3295a6ac0c32c6c35516106d5486061066711e799aa7f0fd264f3329066aa2e629511e2068f264caf76787ec3c4652a0f6abc6642f312a4656224b4146642ad089216464c29579cc47ba2228c51c4499489192174b455e60f679d2c6aa227ea5a909cd03222929fa39a06445196a91196a54569aa485e6b19d9958ea52768585742d317991112156c8c56a1e43cad88c2c8890b4566242e42f35284347ba1f25859e66515a9f609172b44662e9524a0c33d46489889fa0d29156a1c7e891568ad7b8fd2b415e3298bcd2a97111439118791121c11e7b24dee43d155a1ec88a6295799957aaf08543cad7b8a343c32bcd4e2b48799481a369113d237190aa8d995060aa831593891b589955aa34381ed4e8ba0c43a2ead1123281ed1230cb62ef357847a450f10b5191e1f53f97ab44a85d448454fa5d8c844cfd1e15c9b4ebcd2e24408f92bdccb0b0824494743cca7b1174792e45c7ba3c9758ab429cca4b8bd14ed54495af36082454f1b033c44254ced5a38fd4944e99522282d5444a09aa418a21fc97a44ca8756c0c3f4a0c95220f69d10a4ec444ebf50654c8f14b4890a7b1214d52554cfe429226556bdd9f13)))
(br 75
(br 133
(k 9 15 0x7aa7ca30ad2e68a98c444c5ef0719a5c8c72e4bd1824993219cc15e99662304b9355eb3915a4c9aa27ed551a0f1d23a66886972a32b57a0eacd6ad5426aaac2463c755a162c70af275e63dc9d5bb364a13ac109cade3e52e4ac723a1635192b55ea11d9a9ea222b0a1c8b3062ab70b19ca2a47432d5622d523e2c4cd8ebcd730f09d304bd1225ea2b070c12f4ea89058522b7668f3265823cd7a6513666b545e9aa9598855696bd2bc225e7131022f481aaa1e276810e240d551379b364a2f4292aac3c915b9944fa54449025861ed55c85ca8c1132eae522b701f49d9cc7566a456ec71223e8f34e9322753ec10c1278669728110e4c8a340b04cad57acb42c63a7a8b12aa8a92a23d630f0952c61ef35c82b5219d9e62e4ad43adc8e8817ab5443972474ad16f0f3cdea84ac58e0c64390ab113ea327e2a491638b10a21c4eb534e8389630f27c7aa6a915cadc2885cc3ce24744e8cf0f58b559a26657cc412a914796e5692d79c4c1034b79c24274915b946cd05d4aaaa2dd3e222b78790f79ae57b19)
(k 9 16 0x9166ac487a1c87a5e4662ebd21e568b943d9a930b919a5ea6d2241e3a1333dd36910b97e9257bc745682e6667ba6d22bd8c89d43466983292529aae43e99a4a57219a589831f4dd4c949722e5fa2530d2e4a090d58bd5833b87adc4d89b7aa261aab911d83a1c5c9aa1aab18e91d354f590ade77030c719ad59e8651ab3d225727a8431fc13b254f59a31c92b55ea10f295c9ae963d51321231dea5c8f52e5626ad2d16274b91724eb34b11138faf536173111732919a569ea25463ab4f5a0863bd563211622b67a2e59b1d089668258c19ec85ea040d059a58c744f50743ca572d59d81f4d598b044a883ced5e0ca839f42c3775bc3e93b4b2d8d68989af42c3134484a9ab3b8789793e6ad2c5e9ab3b83b346093a6a86692b0f5ea6c9d89d11e2ba456e4f89d6090713d9dc3d8e52c12a44cf6770f6abd65a296fd16245a96116872c6770f0879fb3b5787ea2a0fb5396a044b5369d8989b12a58cec40d2e1252c9ac2447d2b0f25f155caf421d0fad8a0a6af5a58b910e90adc43b543d61e7e89584ac676c78cbcc205622c63a2c61e52d3e1467d2544a9468108b4fd02b17985190e22d631d162b9638449553ccfb130a5be50a18cf34ebd44895a4d8652b49d7aac45c9ea2e487a06f579b545689d5c8757aa7d821c47ba4433ae49e91243dea194a0c3d155cbcc799023cc2e60e7bd2d229f08aae5fa2147b994f58388aae45c93af579ac443ce24f899a5b0713d2e6770f4091941c7a9730f58b559a3dd031128c8915cbf4f320e799073ce2620ea33cd9a244f35cd2c608cd8795a2e4b1334ce4e5190c12050e5cd042755e66be4b1838cd28258ae5e73b1466095a28c588b15c99cc1182ad438a2a0458a74b979a6d7b23))
(br 140
(k 9 14 0x1f5471311644d0b51bd4ad23a22d0b1631b7aaa410f1b39852e26512c51623b0b51a949da3a0b17a8a957a4c2a421676b17aadc4ed5a3549dbd552878d9212747a9531b1ea56adc2a55e7ab542ba95456124ed1b7aac5e6c70f5a5a761e66a8a73dcf74b899094fc7a89d84d2d3b568a31aa519e68b296f752b3c52c88cf4a38d82de363fd2e764ec3ce369dcf42049d8389156891c1d0b5189d79d2d5e21ef310aa591513e855890b3cd461cc5b8b79d9e6859ec6e122522c53a274f621cb785a8c7994b0a740c54f625a8ac1d1185abc439150fa857995328d6f1b89af47e87bc1cfd6788b266879ef295b84fd16b733daa0c73d8c751bf46389f2c4d59994b7bc1e4624ca307ecf4ce425476b1fa838b13561e2c454b56aa122a0a4c43952d506749ac4c33b06a9635527dfa2aabd354538a343ac458a7e0f230af839ee4250f2bc7eb1cf74982729342946b1294504eaa92e244d070e6294cefd9da525ea456e184b14fd4e362dc51a742a56e4f8af13b338a9294e6b7a98a697ab7092554ca8751c6c2254a4e92a2dc8751846cce932745ba2c5b90ea358b5616cd)
(k 9 15 0x15a54c4c548a0a148b58bd444812d9dcf6828954851458569ea8b58a94568614a93d2554a42c2161ab10caa58658d91786a56123ccb71e65b842ca60f3b14e439e65bc6e26bd1aa0faa73cc48932569aa870fa0ca8ac3522b78984495a3a8b12bca721ccb4b15a122b727e1a858485b86716e854c93f0d07ca143cd1742ac54e0b732a15322153f1b15345e3621c42ac67624af785a3c215035893e9d10b4c93e5b89cc6c5b8f69ccec3d96e4f5e74b538672bd0ed57ab044a843ab5aa264b1122354839aa21e366558c342650e890f34ed6246d0ead8e84abce123542c490aa6369327610ab108558a4448676a98dadc1533b4989509da5a869ec85aa5054927b210a7a5c9562f37ab1c1ed072dc4ebcc584b09134191894d845bd06a612663d0490863a56826579c6c7990e7b96e0ce43bccd514ab744c2e4a18e7b354b715ef301ecce815292d6a8fd1fa5051e40896d058ef315e3cc7b96b552b3b28217a895b89331ca714e5ea7c3d8e2879188516e484f6a53541ecd543a567627c49922872dc17ba0a5526c779c6e7a41c2450a4f88f215631b10e8394f50490cecb163bcc23685588c71f31b48adc1e6c79c881a08c727429c7b9daa64258b55eacd)))))))))
(br 95
(br 125
(br 81
(k 9 15 0x2f45c8d59c86a99a5cce4df23012b394cb1c26662d54d95e1314cb544c84c62a999cb1d9b0b0d58c87b2ae21681b1a66632628a8a1a667b0fa6386a6672ff24631e161276ac65fe0c785a2f311fe255ab196687bb0463c449390b8b9eed55c898c8c63c2c4990b45d56af2461154cb1e168bb3485a2a7b885bdc859ef176a885c5c255aa53e16f755ae43592725d26354979ab0d9984552d554aaa2a8698d3255860c56bec785bfe7226ccd19a5caf44c9aa246f74d8255ab314659a5c9bc265aa0cabd3542f662c74d885b1c4ab559a254d55c9ec869397c93998982585313062a4c57a3e44c8b0ccd3940c549694d93915999edaaff0f75caae8e750f64b850c349d498892230d3e5aa24c3061a3062b332825e9267d242609a5fe49d330f64baf44d512ab232466a246515a091345cf788a4d721237b9213fe4e8ba4d5ead10b4ba2e1830d1313061a0fa678ad1e66131869a45e95a4c8f94e89d6a9f42261ac193860c34305ff1529242c4bd7a48e536799a5c4bc5c304de22448ebe4e68e5262e5f98bdc3d9128692f4550d1826f08186cd6661e44b9f460a043a9aa1d66a89a4c9d729f)
(br 77
(k 9 13 0x2623250f3de272910f3262651e4e0cf4727cc998c343f9ee57aac48c91c2d9a20685b2662c70ce93898c36072f1ee13ef79891321691b1c4aa2b0f16289bdcaf3d848dee81cc5134cc4422289cc443cc755c568e2e51144e5e22b331931367893a8e3dd3e6494c81a4f2f0ea64a4e7ba667b0b7a667b5e919648b94f99e46fd11567898a15562170d31cff33849626ab87828eb933c544450d7b9fe14e7393a141ef3149e1a23572b54f863a662347d93c342732786893c4c63a664be4f0da299424ea19092198a1414e9398e1a49d0242d8e19d2731d0a40c53c4d274ec9592c124e2ad8e7b8ff42c992667b09d304999184c4c643ccd6a4cc99a1c4ce624464660a357339338c707fc9cf798ad48189899e4e4c4cf19deeb912e7b92724689bde8ea13a90316a535254358281c9c4c622f74f84398f331564c419d3b238c83fb061b270c186c0d92d5)
(br 85
(k 7 9 0x7b1aac922aad1aa568ad3fc9d0308b22a737e88b6ac3c3448923498a1a856087315a46b058eff21e285924c489c3c24f3192b2532344a123582af0a99ce1e1169f7e88b21e1ee939d4868d60839a343d893234469b61e7f0ea48d137ba062266d87a2daa1cc8d1fc44e1e21e067ba2d5ab9)
(k 9 15 0x324ad2c443497ca59229c3dd92a1266ad6a9ec13afd64839ca50d12e7ca755a206c922aad232369f30f6aa1c50d5a45c306770f10d89ab48593151646c93dabc5893e5787b33c45e8a0ce8d8aa7dfa19c750ea207315aa7d821851130412f139aa2ab1569190ce971ee3388787a84918cf9588787a9c43abe21e66ad25228f338a90388891bdca3cce629f6aae412350b24b931dfa132b51238aa2e8991345d92a71196788c964f646592a16ab344366645d0b4bc63c8d13129a1c544861a163438accd5a0c791a272115731e422b44fa145693eb586ccc568a3ccd3f156082b58f1524627c2e487b0ab62b336abfc0af0f5c85cc3d5e2bc4355e2759b0f0b64599a1f48957b253213ac9142cd21e64abc1f62a45cf64d4458b157c561e43cf722aa7a5c4bc9d3eb97e8275423dc81a2d62c90b52744fa5e4eff1922256a46449d0343e4a43d278cb2542cd0f725e5621c4bcee1e19ef70fa3d93349e5e974fae5aa21e731fc4a65e970fe6acfc8a8a2cbd2e8b19e143454ba749f9ee44486d4488a4233ea2f74293f222f74b8a1a5f2908757d17a1a5f0d15f8ab55161eecf3e497a5d3a7d1214b92f55d16ff0cf24f3f3f8b1277111c4464e3514b8977b87bb3c99a5e974e8a721cf720648def5f10d979ee0e29743ccd16b907ea4a9721e731fe5cc55271868251465255152473f2663e51589c944482bd14f64a62b43909252529cc5c9090f486c22ccec0ca5e9552cd15ef2388abd5a93))))
(br 129
(br 85
(k 9 15 0xc11317e9235691342442cc492a46f549d828710d5688d60ae498a3a13e2ba6d0a26d321ea5cb3d5a3d48aae4475275cb3daa3fd090b94266e95c54569558e95593a56cf23a4c89b42cc432486ab4e61029d2341926b7aa1a98a153622c368ad4ad3b399168d5cb047f570a18e9154755a435156088aab44ed4ec18489d0ee6392767ab45064ed5106458e6c17a88e9157fbf484a3a3fc458f30b8aab48ab54285ea3fd4e85b050e1169f19e454cf45b5404dcee43a4ebe21e168b8a99ead0752b50e448ad1d51646b0573430c1938c1638ad304cf8485698248deecf16b1834148e4e5f7a92b0be44c742733591a1260c9c4e5315864660bdd72a303dd423261ac14d92919e4358321455fe324679418aab6122b4a928413a7322e76cf2822864ac17a8ad1d4d521e8d1121cd1a234b20e68d50cad7208b36ae4116ad2e4d1a194350c5409d236ab3b3988b5cb3e3a11b5510b4121646a5642e6e2228d2570baa8b9a09d41a28d6097a830855088d0b29daac745e887092a6e89a9a6d3a44d1d21c42d21475129b42b2662b7)
(br 77
(br 91
(k 9 12 0x1291eb2120f1d08d5c9a22760e2128890e9d60d5460921455074743253a305aa274a4b04bdaac4e4a20e9d2c443cc99290f90b05ea1cc475398a982ff689f44be1241c9d20e60b24306770f9486a9eac10b5356934d908b94250f1ea2652984a7e2a2744eca4d543cc913ef5928fd24a3f6b6971417ec54506569dc1e3aa12720ff998f597a76c1aa860cee1e425211832909f60d5427642588ff3d583392770fa589741c4493a25f133e91ac164c3418e1a7f868c2c8aa34b53a94d06353cbe561427316a4a6e30d22ab7aaeff11ab94f818c5ed4d3b2513e97ca4459821123cc948d4ec359217b2f1824acc91ef1d50ca4949927ea9a4ad82ff18288ae6820fa3251a304ae1427310664b04f732ca44c94222a8d60860a856aff11147488a5f2921d1a4e5113aae485a229c9118e87ec4d1d444ea11a97c4d11474b2304a164a76aa116992d45e8bd5c9111e529b88711f4a1222b9aaa7c8aa5e88a173917a9090d94b266f31)
(br 131
(k 8 13 0x4744ea1a6a84aac496c924a19325475023053994864b053a30572266538fe4586533a648788d64b061a07f86b24a0c75ab3b1921332b3f8b9638c72aa7f10d5a98e9912544656285418e992d5098a1a795aa167693035d7cce264b50b586942851aa793044c4a142850ca5827310a608cd2a4c11154690a3aa84e61428510ac1868336525063aa16a88d2523a9e57267a9a7c5c9414a5ea4752527264a3a32652f535866a3b3d1324f9922a4b18ec9464a3a306723068294bd4fa19b553554528264bd43dc674f9eb2507121499192d5a4885356831d508c110f0f3249f2e42656243cc927d8294bd51d868654344eac4434ce19d3abd05eae6728ea1c5e98e1d52b2f53a1fcc74c8b542a4c8698e2c4a116295a893a16582c90ce2d433a84c1398c15ca7e6323)
(k 9 14 0xa73dcc705e93f3126647111157f853c953191bf42aa8e93ef791b54649274fb042c5824dca1223556a8894544566e4464ec14f89f22b3924efd21a25e3a28642435828ab55fe434c72631124a7aa1a49542c117f32542d5858652630d31c4c5331113e7fa62fd0f5508989eaa164892cc4f558850a153ec11671ea7d12764c35621373fcc6c924e7ba7d42d59199c5aa621fcc74c9aa1379899c285494950d9388598b053e26289c7490a3a4cd378ab5419d3e44d2124293a530d64b05ff571264f82f6ab3124a52e622f6ab150bd88a63231924c4a14fa14a689f989315545cac42c6625c9429f8a8b92c4c924a98af646677e8a749c8b0ea1130d649fc11db3c8d557f91548e1a6724268a1a98b1d32474c92423261b4d24e284b914950a1b273387518d2e63c8c958b250a4a86c55aa2c41426731e162654f2b2aa3fd2916ab9988b55561a085ab99c872ab2750a7c9287d7a88d0ce7d0ca878692510e9d5389f0ca429aa4ea1d42c960cbc2f4c1538f54c51d23ad57b81397ab5646f72628eb1e162044b9d426286c2d8e53a64869234e55598af5fea3)))
(br 69
(br 127
(k 9 14 0x1dc8708735a166709f474c9439314355534a5c53a8c536424743ec848ea1a29286c869b2f4b87d14d90cbe465550d1633726e266aa2c30d556972f16a4689921d421dc9f21e8221d63438aab4988aaa5ccf48c13eb928499aacc63a28455e82ad2649ba62b111a588b94c4a14fd2e2afd11a588ea4de56282a4a7287568a4a6286aab2f0d6870a194ad24a572a7053998cf572d22851a21c754a573374f90d2b4a71d498a142932386bd592c1095a5c4bc8c50b3e3a21c4de72b913e2c55a47543498a8ad0d6f51ea45497569f42669bc54c125ccfa4a86420cf8ed544bd2f4b48c8aa433786b544de428e91d23a4f8ea7a87a973415691d68c56864a43459f1d09f5c830d055a68c56aa4a467c7460c84304b1346864cd4b8989342e6f153e83f6aa64c4c2d6724f9929bc8442e722e53f152ab1d9894b3249b88a94e85ce4a6ab4c9a5c848aac44f9293d4d564b061ab7)
(br 92
(k 8 15 0x4bb542ca4648d0f1d60e51897c744ed2983964756a84a6ee4544ae231dafc8c0a277af87114461434739490725e272f1120fa86cbd2e50e0f3b56a4c0cb23246677e982222a093f97a16510f54364621a8d1f4919e62ab1568ad4748ec2c8e9074555b2f6aa1c98829eab2b8aa164dc8ed7c5060e751077aca460a168791a7c5063a25711084a235595c4c44d5a95c54506271daf885c5485a631128298c749891daf89397c4cea20ead4c43a90b56c541d62a0fb1550449a66859952e36c750e4754b0faaacac41d15569ab1312e538a7a5cbc7a8e24390d89dae52222651aa6d30425ca0a262361182889aa9886d306aa4361e0eb113563a2aa86a5ca0a255b139dadc26b23468ea2632311a3ab0488adc45542d59588aa22fd222204791d48d8aa46c112b8aa22d54f81947588a82b713e50b563acf)
(br 102
(k 7 10 0xa319e64a84325424f99e1429f8388a91267aa56e7312f50946142cf0cf50a7e0e8111351832642cf09bb2513315b8b71294c646cf27c344a1aac760e9d16a112b7518894f841ccecf0de4990e67c7491b2441e463dc8ea2b0767a7d42d5)
(k 9 14 0x19f25445071fa2755a25ccf5b8ad344a183d142a471928992dda21447156842a2b2f33d0750ca43293225e29e232356858a5ccf5b82c95aa71953b83c34588b52c61a2c471454a0c1d5a4550733d42d520e25ca0a2294c1d5a15a50c1daa2c4591d4c909d4ba0e86ab65e1535f1532f15588a629d15256897305924bd3b290514e992588c960c343253a2255ad55b8568fa86d7c9886ac1cc156931435932f0b7354da495110fa4461ab74b864a9d82494aaca50f1a2569425068a285ab1d83ced0f130c92524ea1aad4984ea15154f883a849d21ac1678c1192aaa756e4351d032b04b7988c186b24859114e883cec589832f86ab50e25ec10a2a528e91b072be44d0db194d456af2f56a4c285824555a9f20e43582cf13a262b5275123061a25c88c1c86c555ab739c24899aa868589f521a090d3563a2833f94883ca44e49f94d0411546a1d5a435934b978972b44bb548ea1e29c6ad055b0719256850a5daa434d560894a4aad43c868b1285ab1d83a1c43d26475ee2c4ad53856ca456c94a207146a74da0d1328e23ea4c476aaa0bdd2e21aa760ade7607ead28c3aa521fb5453c1d2f1ee132651ab41839bc839ee5389bb5494c1eb69f13a27cc99789d56897c358229c4c9826583a1e462050d3542665e5bd8c3569a25f0d35456cdd325f03265e979286ac756f3b1022353a23ab722aad3061a4e51d6aa1e1610740897a46814fad4a111d4c9923249f50ca4aa89c93e8ec1e469d1326084fb050791c345193e24b4148d1d50b559ef5))))
(br 81
(k 8 14 0x83c7527109939293563acf083bd53e3544fae63b2316e4c52514e5bca47ac8d9e16e41cb71d59ef504b98e5bb04cf3abfe72424f5568cd252b9262ff1092525eae52e839ad3f4b1722129731ca2a125cc1c98a2a6685ca5d0789d55263544ec244c4fa68912cd0a1499414484992cfab95b89d1ef29354949aa4b0bd20440d5653090ce19e5209f92d553a2dc676ab359e18f1d53c7b8f735a7c83b36462840a1275fb1d426aa426833113190b0484a3acf0973598f237fcac31dea31d9a1d4bd5c863bd45b9aa63b3423a98bdcc72dcea445094c57ab92f87a8bd5ca5c475ea5cbde9e14127297d562a52d5598adc4769286a2a448b9264bd98b1c9896e256d510d456ab2f3ca129713131cb79c92195b05ff0b)
(k 9 16 0x21e2c4a12e63afd1427a8975cb54475237ac1c1ea92b1d62195425550f5388ea1ea71073e8f5878f564ac50a097aa9075a962831112a3078698e0ca3aa847a90750ad4c7aac7414286c7486bd60f0f12e6394225ca797b25320ff86972b504f1fdea5c88ec943e90f0d3690d21af52e52eb112e878a0a24cf25e3a1932949413d6209f49504b31d83a85aa1218e99279212731721f4b97b8ff1ab1d2e4f23251d84a5c5a8f52e67248525648889a250d541b56250d063a3d44bae61e5b5b8226127312755d093dd9e14189964b1282aac260e7f1aa5c8bd7b8398fa32a8488d56129702cb550d9f93a29c2765e973dc4a4d5274fa50c1e2626eaa94ef719e9d7a8a0c752919e3dd2e5a9554ec457241d3723b551432845092b55398891f573418496d5b3b2822b45096e7915583bde5241d2f4e867a75aa137274fb11085264fa1cc9950c1c25eaa4e8aac1c2860f2f39ab42248a915aaab45aa84e6b78481f4ad4b98f2f0fa679092ab31398cf4c49e26321475094baddfe14e9b98f2f0d1538649332f50bf42252f1eecf50b544c93a448fa9889968add9a0bdaacbc3f92e12d8f230759888d3e91550c1cab8979789d20e679fe8650488d54faad0f233d424456a143074bb5422267d553a1e4236ab312842c95516509259f52eb75ccac4384ebd4cd213114bd321728726e23b1122ab9439fcf721a3d4ff2228aae65e9756915334f507f10e798a886cbd2eb913aaa8c725cf2ff6a85553a10f1d1fe4ecc4da2d44399a5c9e62a5b1123c89d2f8274fa6d19a5ca2676555fe4f09d2849924a697a8ff424fa4747912530a23554388ea1cbd5ca5d6f0b)))))
(br 133
(br 81
(br 123
(k 7 14 0xa2a1a4e9ab130712063a91a262b463aa4f6434d54b891ce58223a26672652725569e899ed413e9314e465274c7262184c19cb54bef50c74c9095e8c12648121499a56976aa6c3e8ab509062aa935688325a1953a609d449ab456af672af26227e5a4ac8eccc0bf073acb5521aa812b42fa7d2e4649188196a3a650eb412632b2f672b9)
(br 99
(k 8 13 0xa9234494fa99046cc4f56099a3fc86c749ccc4494fa4e5150facd98cb4868fb554c8ff3342327d7f99a25663395e99c183397a8935c84a973231726695e4da245c4c62bcf52551a0e3714fe5a2e495aace6621312a4c19cbd48a97ab93588ad248ebd47aa3b2508ab051218e461325ec949fc54234c72327f2d9ccc424b5124b4109b99cc6463d5410f94c8315ecc673553e87ca2a456629b09d328af46ce498a3b235561a7504851a7b579095e956ad)
(k 9 16 0x990818aaf43fd3250d475e92d1255ed1e2b0713996c5c2e4ff356329291350a1a1fe990614a9326a956af04dcb57b07132b7988ff2e4f50f56a9727f9f47f96e3fe0f5522a334b98ba0f430ff4b9495b8632545caf60f311ea5c840c1dfe41d5f0d9c91916f25434264d52acee26cd52ad6f3121210725dfe991febd1aab72ae5b5508baad5e20440b559a2ddea25d072ddff3941812f6334502cd25e98a5a0f240a5e2a12f15a7ae44ba0eff4f8f528288982b92bc7f95f211427fa5f0956d2c3345e956b92221ecab6ac4c5e8996a87555abc6aa1223222637a6662d5668bd132d55799e8e3344be26849ea7d43466b542b5265eae52e0ea5552d47532f5102cd25aaf15a1eb3905fafc54ea1d57ab98385ec34d54248690d3abd48c875988756ab3422c891313067244cb4eab95bcfc929258e84fc1dea15ebd2844fbd68a1a29893e5ed1c989831711326c4fb366260adc4d8935789f0835e93f196689927deb074e95520e5e9314756e9b0773d83dcc57a28f318384c67275474ad8babc5693e3053120f394cbd61a45d0722e24c9b83af4a6a0e285418a9615353998982b720e8b89325d7aad12e17a3ae2cbe2f69e9f5c89b19a5c87b4da5c1ee262b47b57c5c4d99a60972b76a84fc55311558a8d54e6626711d50aaa484c186831b553998a5c50a1a2aa750fa5ca7cbd98adc27ca6a66621f4a113e4c97b311325e95a50d562a147989e5550428eb7fa4a632386c1dff33)))
(br 73
(br 123
(k 8 12 0x1ea6695f394747a99b0f23a8790a2c44c97aaf3dc44aa8972149d8987b7a87b578919439fce572ad0b92636d1314d9ea6697265298852462c662f5262af0af9cae4928c9989f2cda185895a33456abc7f3b0579855a509d4898f5878cd2be5a993db54222978984e63a96cfc4e90b311139d8d59fa5dea262851319993d364c4d566845a247a9aa5ea5d72b713a6a91d18e6113b390b58e93189a15362c4bd23a64a641f9928eb5455622ad5782653a6ac8c6aa272d2732505f44e7e4b54112e42d45399dc75ea0d58ea562f55a970ea7ace57307)
(k 9 15 0x115a19dc455aa25e1625ca2355a1c555a8715a2b5ea22b1d2b50e0b16a91d8991356c5573070ea4cac69d95d4544cb362614136a2b1d0518aab50eb720e2b61241d0920e6a90d88c746aa22ad43850b559a227072dc2c61aad355ea41cb70875b85a9660e6ac74979070fb4d0e2870fabd8aab5729703aa1daa22a87569554343e90e3559a27d733115a2b5731510f3f5b856bd41d4adb7bfc9c89f2b62ab98388990e3dab43db546491542486bd4ff21a456aab956cbc44d093e90e49438cc59a27c595cadc1f4aac35fe2845a962569848d7a89f21aad5cc1d2f330436231d26e4bb253245497115a1cddaa22e7b13745e2b43568990617f9ab6312da18992b67f151aa2f4d1266721ea86a64d56495156cce0eaf1ea2759a4244ebd4af2aa45686b95682ac9d56a1c568f6af4244b91d22caf8a8f6b98882bcdc334b92bcf6971433285cd0e2a876a888a5d1526c214974ec242764acd097456aa27458942d59fbd4225154587d2849d90e5ed552eb95bc3c4ec9b5c95e22aff23a13a759c89b8aae49c992af8381952d0ca3ed555e7543c242448fb2557b25320ca3e87d4e8326627d4c92aaf22a555fe0f7394555e3250f7aac5aac7))
(br 85
(k 8 13 0x1f22b50f60a1c608d530536f731c446262231d223134389b1ea87879232263b88d11a8760931436221728d21a99226a16ad1c9ca1f17578306973109cb5696f544c608869d62226452e264c52591a85aaaf7b88ca4a2973998a6c4e5fe4363a26e6323639ec1ab1d2128ea2aad43848d0a22e2aad15b091aa468ee354c143bd48a88aa2d5a6a982b9878952346a9824448d56a1d8e23414b8b98e7b3a93164a641932d98a46264a5a1ea13d8b908b8ea1ea18ab543a83450e755090f20d1ac157d0c1d626569135c845d0c9b116b98788b26deeb7)
(k 9 15 0x107304d52dc15398a1a5eadd07391aa839131d4bd5bb2432582304a3b54ce30511354973d8b198d1306498d823545caf5133d93235499b1cb60eaf06a9335507d4ccc4b99c93921b4547490cc4869fe989934b0b983a436391b1c9b98e2747b0991ee3a5cd4d23889092e42e6462744c9f4a192bd5825bc3c5b84ad3a2661b072dc2de4a95b56c61ec1ed625ec1c7a84eac662c12620f73163a647a8998e8752649598e622e4a61ea18e62b10c6a13381427598d2cf6d591899132338a5c34f7110632f53a5cc1c5c892d2e1ab7066d5495cc68a276cd969254348396e3dcc41ee6275a5b5626f71319b86726233abcf78688ec340c3470eb7f3dcc58e434c79788699c33b1c2748a9ea59272679889c99e1ab10b945931434ce24a7ac34b97ba7c1f4309ed5e2730d3387b4b92563b258221a0def725d621d5725312e63cbc0a3313051a43412e6321ed7315a9394548690e97588430f742a2a4b98d42670ce53c8ed9d2e10a4ba84af7b8c92658e7b6a939355252f492a1b4d0bd4b8d50eab943517151729285cce4c986b0443489b08b99ca9a1d49bd3486274b90a23ab55ee0eb6123a64c949dce54d24abd4bcc56e246c917227dea1624cbd6aa1fe5cd25431519a7a9390649c59a899eb51304fa1d49f276c950c9438942284639ab559d8d5192a189c645b9322bd7a648af0994595f157f8c119cb7324428e2bd4e8f71ee48cf72d6aa834ac48d5ec96a8304fa448f6c96384e62a7527d73310bda28a9ce4c9989551165796252d833928f318a8bd3fc60bd42be8e0f6af25d93319189c8bd429ab318cc360f33))))
(br 137
(br 85
(k 9 16 0xfd1ab0d2474319256850bf50da39ec8e992568c986adc609aa569094356eb902da1cb90c1509327b3a90650c0b7432ca1c86ae55a1ec8310664bf44e992d50f923506234a13a88927444a8592c10f54242769259a191111ac18694950ab4e7271471153068e572ddea29c3f982572dd72283152a2a0c74424e613b237ac847c8e6b72125c89d7ab04484f9305ead52c845ab4c13542a5fa165826a8fd354c1061a39ed1624f4322afd3048eb54b68726c6a88b60ae47ca4a54c494ae8e9093dd1dfa10457475aa4544ebe56e73508a8c8c58923a8c9c91a2b21242b715a5bc94908aa2c4438e7213c88aa1d16d510e10e855388aa1c5ca9d1626c6aae4a1a1cfec186c3c15af90a0a154246b06ae23498a54325fa475aaa13d90d193312856e22258b54c11624e9823552a16e9d354c12ccc452d6e476226a82350b0f60c341d5fa16582165aa18c5a5aa590b24f5ba853643cad116b708ea1a892626d45b541cd1ac15cbdc1951a2a4ea4c426a5b3a992a17e8868d19891da18a12234b3d9d44c42b9ee4ac94c815515a39ef0d0b98ac3c988b94687f28e3d555495ee51cf7a59ed42756084e93249d6260bd42ba9392790a2a654cc348791a304eab90f7418a0c8cf987a547ba2a1dc45473a387b7b9661e0b24d8f70ae27d1e967b3a8870ae265ee7b64a85aaaf17207ea850d3b9eeaf1eeb9a3925424f516e939ee1fa84d1cf757cc4a38c17bc35060755ccfc508f5968d58ad5c5cbde3a2127a9dc7ac9ca3a2e3d64e7b8c15cc349388e9dcf739a855aa3)
(br 77
(br 134
(k 7 11 0x7b8887b21daa182f75b9110af2b90ed5116275ee8aadceb4b1154c96e6a8f7888a32dc33cb73eb0416ec199b549487b304cf93c4507550b733def1d0975b92f4840f69797ccc9799f27608579833349daac92464556e21c9495392add830f)
(br 80
(k 8 13 0xcf8396ea301ccae7b6aabc6a87b13b073559e10b3110c21a62573556ef716e20ecf518b733c7e81d6ab2983bfe6614183b3e4e24a9920e4ca4c9d8ea1d53ba297241e52b710a3aa4acf0a3164679185c9656e0f2429659ed57bcac41cfdab8989ead525e7fa2a2e2ff98bf6662772910b451455b99f2516efd0224b241d313ad74855b9355255d4864667b55ef1d13213b07438fd277074985891b3b0f931d4c3aae44560e4748723a9d92ca56f0f16e19473266ff0c69d60849e46752dc3383aa5d6e9d15e99bfdfa0ca40a463d525214e7291314b666ff0c1aa84bade4a263651032542a760e07ba3a0eaf12657c9daac9)
(k 9 15 0x58bd4274b5a890921266c64f5b0962710398f54ec1ce2b707b4a9731112a48c872a288af4cf5cbf496a6617258c8cb733dee48ccf93b545a93a274815cb045e99233c6796ec960857c9492b0515132929830f24a24ec960d1502146cf23a88919525fa49d0f92d4c2dcc924e7bb3e4b454e896a2a4555e99304a5bf5fe1fe5bc8490a46af2568ebddaa43c972224cabc9699ea33041eccf54851c947bc4464b0503450a983854ccd0f16ef79284254657a053249d09152f7889832920e0e258c1e4a7e8b71eecf88864963493d5829d1512c60e4c9fa60bfc0e6c1998c122294d2ccd7b83ac8c92b04cf93b56aa7d1fe3d9623dca39fe94ccd6e0b14b90751e6633e4e274d57b9c47f8a3bddaa890b14e84ec1dfe6aa550612f38a749913abd1eed51aaaf1127badc3de2215f073ddaab93a87fd5c3fccf7eccc0e61275766a25aaf78e82f4c1398c1265ef29126679333dc755ba744c982474831d5faff0755ba4e264c15188abfd5e145596472b067d2d075513a4a9d490c75eed53e833cb17b9c45e96a85071215479989d1c4857badc848b910a9d93842a4ccf13ab77bc442f4b12bdfe2f4cf13554e96b74e8b72f4aaa2b1d5cbf44cc2e682f75b91558b043fd6e9389323a3abfd5e1627b2769328e444aaa3b579dadc274855bb3deed52c8b70851c52e2655f0724a849fec124e0ff90a4e7d57b559331)))
(k 9 15 0x56af4d517a6a8839ab473abfc3e85e9027d103554186a9f55acf22e18d171d5fe28eff4c8b92967d434a3a668313a6a844b35155c9313e6d71d5b8abc54cd10a8a931669d4509073090a29d078aab5268b0952e6622625cd0519554fa354b950a1a1f4a11424ab54b9ad8951aa892e42dce67f899255aa5c9f47f9aa5ca84889aa5bc36962631919a24a81354fa14e7d2f4b73561b4b1aa3d4ff4c90d5e8cd21abd2559f5541898ccc50bdc948679027d549451eb29508f51eea16a83aadc7ab55735b8e87f9727ad043d5ab212422f4e67f8bd5c86144430c85aa7d03de221f4f560daeaaa5c341f59e45c4fcfa579dcf76aa855a7b04eb34e24a8b72f4838a77e8fd354505fa45daa9599bfc2565216f074e87ca247ea55aacd06aa24839d52641d7a304338ea895bae6620eab735420ecf33b347e8ea5b893204956aae5422b42a496b72f44259e3e483bdea68120e90a664c45bd56120a9aac1c2dccfaac95ef291230eb073e5260f992a047c9ee63678675ba74454aaab44560e754984b2531522a7b9d56eb920e4cc93262997ebfc0999884ecc5155098349262957e91549c7fa2e5b99f4b7c9417bb54fb2b)))
(k 9 14 0x3d4b949caf11198860a6e1ac70fd44572f70c17f9194c5fa888c18688ea1ab94584350f1d116b918286bd61e09588cc4f515a475316a88d60ae5ee44493c348892786b544c91ac1578435eb0f1ea8e888a2d72f72621ab0d8e9fec70fd989823d46b1fb316aabed653039c9cc70e68aa1b0f56822d430f31dfa274ad09f86b0456a1a8eb1dfe1cc2748539b0421ca09e49d568a0942736a9830f7a82b5fb1d09f6083ab54ad3fc9c23a8b5688d24c8ea2daa22d830f5c864cc4f5474a085cc3d1ac110f5c92128e93d05ea2430f12a46927274561ad557d0c285fa869721fa86a6c3a95a7eae415b0d60bd47ea22446a23f4ff3d464c358273938538869cc86a2d0f1d1fa6a916434e6b924a1cdaa96939494d54588b60bd61e3f50d0fd988d524e8ec4487b061a9b3fd8e304182f58782c5f22c92b3188a6dee3d43d48d21ea13ab04434b94683de6289344b9434eb111111ad1268972112759888ea627550bf40f587ae51a12786a1ef54c90f1ef1d1eec950b555e7b24e6394521a256733121a34460c368a1a29d1ee9598a0c344654e8f750c755e15eb1c5c60860c35aa1ae73273ddea0afa5c5c4092a3fd0d3a8889830d56c9c4753188bdd72a3)))))
(br 103
(br 125
(br 92
(k 9 15 0xcd232f70f69107340e5e7ba7c2d49b9789b254757b89b66ce48da06127039787324c97a63037b8918989344c5589f12a8acacf232c0cf7112323451a2748aa34954986726cab0194cf5549cbc4d929564ca24cce8d2aa26caa25d2a7b488971743451652d2e871159989b22a3d9ce96819e48da064ba5426e8af74fbf45387340d3e4d8730a52d663032369b9789126e2627d2b0ca52a6deec12c28c9039588722a8cb354e1e48ca1c45e56f74f92b095c559a43a2c4886721c66a9c831b272446564b93943c0c9b939438cd4bccc89a2286bdd2646d0344c0a7238889c94e2e8989f091a7ce63695bdd5612f33048b354f1b04a51e918980eb55a2a632344e2227d3986bdd36d522a3f62648d156384ea1ca8a54465fa4650d979aa79159438f2c7998c78d889ca50d226516471115289c65ee25c8892981a37130d537894964fe237394a4e6f755810e5ac465e4444eca6270307f5652a50454b548196b2f4384f1225aa9e271b06743821c5ecee332f038c650d4d65f134bccc434a19ab1394826e5f3344e320ff451cc37ce622f749ab443a2227e878a89fcc422e5e08725479b3cee671912a89a9711256056d06ce8725495936cd9983295a8710232a56cd0f7139fc552e08b99c6466917156389799a6713f4dd16870549ee26227513981ce967921d16a7053d2ccd45b1e36f3)
(k 9 15 0x85222254f77e9238d88dbddaac712163890b1c3ca431b53891b55eec10c95392e1929563af46a8d50938d9aaa15a8799cc4954f0311e92a5cc75e88b0f27ba6c8da5e40e42206ab26deea1097c0d2e6391126deed1608f71e69f896941909ccf36383997a95344979aaad7bc447e88f3ce5a10699b556a2b4f363c644492a31da22ad5a31c55b0431d56ad90c0e76a503cbcd4e2b44495aa7818ad12246ca91955a9b7b847a44819fa9788f9f9113c82ba6c7b7bab42767ef34b8a505e9f4a541ab40fa52cfc214ad3e94b0341a9c68890a5d5a1f31b14e4bc0cf748aac3ccafa5ead8d9334b892a444ed479291a485253dab5ee9b608889aa8313f4bbcc2371123679c8526ad5a81249a856aa683252629abe47ccbce6a716a50897885a0a1d5a558c12423eab54f0315a3f556f764c4c1e6b5242c145834c8456b542b6428cbcc2b4958aaf43ce2a266ad15af39092d4fe26c14b856be4339e63cd420e643c855ab515a43a6c4f62eab034ad5262545e96b191e6648c14855a491924d52156be4e6093959924653d79ad4c145a9e361529b2ac538ab68b0453b545488b4551953bcc2327ca6c8c9f2ab8d89ca32d15048da1e2a58c39936c114f48d371b106f390ab58eff0c94d8a0a4c24a8c841266631b6488ab1c38c0cfd41a9c799153f58e465ee14e63b26369b5e845cc4648e3193540819c9191333164a4e3679a5424e362329306795a624ce32836a91579a856acd))
(br 85
(br 137
(k 9 14 0x152893448c93613d1258da29123e8cab43d52234424479a1a3ead39c0c5491b1f3252147c9ead524a8ca5aa948841a448e906a568a8c689031092cd2d5a9709752896931a59653a2940631ee972546c9e91508971cd5af72226a8224e71d8d92a28327127a1889254504b23badd278d9cd5ab50a09aaf74d897528a30fea5097a0b44ea40c529367b9fc68a067b9cc68a8d0624a4c481c95aa8924e355ee40d4ef50a1bd64e3e4f5518a7d5436c9492bd6063546ad54f5075a0941369637cc95eea114624f43a08a0bd65ad14888d1faa191b2307ad0ca7818f51ea4f9392e25d474156b043de366a85bc6d110f74790946b042568ad0606445317bb54ea40c479faf716e153417bc6e3a236b71273de8246b048e92b110ca5b92afd1ea8d9270e6b78191b2964c4e6b725a8f7bb552211ea19fc8fa1a3fc6c2dc3d94339a9c7a9de830321a47bdc12a571ef1d88a5d5ab90609255ba8495488c1214957b92d49cfd12a914b886c9d033f45b894ab54e29c2bab64f4321a4356e1650d5692a26286a24ad13144ad4869f29553c6ce6c9)
(k 9 15 0x14a23afd5c860a9c977fcfc889317e9aa29456ae52e0f5a58f590ab4b921a90864982fd15b11a59ce87272628e84aab54a868a1a351d7fb1c4c57229448ab498a6c4749eaaa98b54a6b988bdc2864e639ee15afd529ea25c469412871d56b1dfea30896492a305a22b29547c7c9822568268d0d5a13eb53248690d9092751ab6121fed1284318e6ad192688631cd5b3d1fe63a542127fa856e1f22fab58ea315523d5af7488f71424a9a3630a1848c116e2158f4128dff2b2425084cc85a31d2424a9461cc7723deead5287313e56a1a84cf456a472110d2564e2b49553b241a355193311923fe3b3d434f20ad84d8e42b727a1928ecf4d11526892b55243311930d4987ecc44443cc863b0d91b1c306628691d2dd261326acc450a62c191bdd363fd230ad7e9cc4250d3989116a9f36891bfc5ac363b3d09ba2e917e9169513e12a36d55316a83a94a5c5aa592a63a2aa98a3498b5498a7cad475fa272d515a18c796ac751986bdd731b2125291f14356c85ea1831546c95a63115c860a443458256a946087f56ae43fd2a5ca1a2b4a12e5ee1aab935c6c608a53fc23e9156c758ea39189516e60b444863e4a51547686ad15b09092a8c6aa4af71eec15092a305a24f424a8ea124563a8c9556a44479215b892bdc909eeb750848b552a146b7041cae4251b05a22528ed0c63a8c9511e5091b3563e31e872156a946a8590f31f1469082cc84f343568848f2ad5a943284a3276f75b88a9e45092756a8cf713e295a21b4a5508a128c790f34356c8582f509160911475aa27aa1ab48ab042dc442dd272c9634acf5a5b54f20ee4bab488b552a4448d8f58ea56b7236c111b2dc8f8eb55eeb9a08ad1318da55091424aa4423a86ab5ee4abd59303))
(br 121
(br 90
(k 9 13 0xf552d4f272268893327a66c9e1225450b34a59583494b1909d90a5b1314b110cd21d4309a5a5c3fc47c255a4251d2948aa12cd5091d24f09143a5c85eb0306b5c895c242d8d713508b92567fa86660a18e8a18cc1c568471fd43094444a8cd508b92264259aa14bcae4e48c19b418ea2227a7ad0450c8e433b13f14309a0a472b81839c647f99a951133988f43ab411f113988ad0440c2440c644aa7b1133ae489833b353784890b5497a4f098ca8636932360818dc263206952cd6817a835bd483a2a3fe428db352a08f7acac53854a3d1f43c6d5a25444daa46513233094763687052d2b84d4d0212e33cadfe6a833a04878db3542a3212297217f88dc24ff8c81ad2191c0d4b7a838c64cd23211eff90bd52a46483c7483a3309137849217fa944ea6e5051d7fbd4439378492b3d5fe4551d83b35423351b41d034648c87fd8519182f541e820a7b09c47aa0ec1a5c543593725e5e6689f0d6c1a5c242326ba585393e4b9ae7a4ac45728b)
(br 100
(k 7 10 0x232508ff4aaa4848989ce36819252552e145989f432a842267393a06f56089092aff424f563a9c494f581843c0c89a5d424249099a44c98a4acd39c6d36b71190aa4fcd3217f9137a84858f3b0d23ecae1244c4b92139c2421e131b4991b25c8992a46e3225e42ff20e89a32f51261cc8f6392121c7d226734bc24f6119839553d61213b134252e2552144ce727137848ff243092ab1339c6d36ad)
(k 9 13 0x252a49f546ad1315189b20683a26a36884a4faa324e51a6d5ac106696c339ae060cecd8d85d254cd6393146d363350719afd06b21d4f0308110e669c6c2a09831545ae44a8a3688ff1468a9f55a14127626fd0ff56c542b4c7489364fc457a1f445bd47a92152a2228e26d10a24a48996cfaad0d13d4a24447aa93153e9aa9b608cd44d2b27e4f6066b19a4760619b494ae2a1949588a2c4551144e4e9b5c89514ad10d57a94622449e120f74b89bd54e0fa4e9ea52c4da2c11fe227314d91214a89937114a91368af49591549489998a544da2b796a5c1fe56d2d2e3fcd11fea9275462729b2b47faa448a4268a963609b27cfe4ec9c9391e0f7274e94b7fa8c9884ea6d11939272762611e91206122772715a51d2dfe975e84ea6c0ee9b21cb739c6c4f90e4a9575563613e539f4389ae968b1559d93b3587a9aa4acecf63549d425361ec8b0f29b07d97c26661acd51ea6ad443ea743ec243e87eb54d68ba5a5d7204ecd6957faa42d91b358a93d86b45ae43c909478fd4251b51ab4938a548c68a471d0955c94b3b14a4ec9dfa1311f65eb92b61248c28c8ba5845a96432b07b25521538a52a4d73b7fa5c071a5bfc955e879095486768f0ffa59f55a8363c64274d51ed2e3d49bc2453bfd16425152128ac6c4de4248e272721289a5d3641d1342414e439162b1b2127aa7481a6a7a846c8e2a195151d4f514946c8cc6ff04593749485fe899137ab554640c475fe44c909219d857a5bfd06296ff3592142536970c64ea360fb2d474228ea42d0446e32a97fa8d6e054a4e271910e2572f334cf032128aa3289933455093d9331831542536972368489bc6c22ad5b293f4b8c8a5acf150e26a9ea077a4bfcf58aa3b0391a2d72a1)))
(br 129
(k 9 16 0x34456af49e95a0ce6b4bcf76a8f7262fd3547b93195c1c8690798c6d1a23a95b5542b90d53fd422853b21af53fd4e435310915393e3456120eb3a8f3133bf4c11633d53ed513e4f4953386727d8227daa9707acbd821ef2b41daaa15ca2c23ad1468346371d3fd5a49c4a95aff5e828637270d550bd42355a4ac48b5542ff60a8c425212731d9d8f52e6562e6220b6a109f2dae63646cf52568da550a2856e25683a371d09f4ae2241cf72368396c978eae5aa11189cfc2c91e50c242d88f2850e4ac6d5a4348da5450a64a0a223352150b544861a50ab6464743d68a6a93f305097fcac50850c248e9428756c6c8e8cd3d4ff958ad23aa18dc8c7a92a1aa83508ff424f556d2d46334669317fa0c91c750d29641e76246c14fbd441a5446d4a6a90620f091aa83b34f54f88dcc63aa102dc6d3913f114789ea96446b29f608a0c1d2b4344f53f112831d6aae516b511b5a8fd2dc4a9ea44ccd92881868872545ac4c1f64a4ab3637551fa47533235389121c4892e24b5f4ec4c86bd542274aaa4b2943490c6c4349dd552b7ba43091ee1ee1af52863e9424861a958a12430d10f618d825ce7511521f53aa1aa8730fa50c6e831356852c2759b254348fa1af55b90d2468696aff21af560a9d16c9)
(k 9 14 0x8dc64354c11aa60c6d427f15a18298c1d722e4ad0ad8d906b78c8474e30715248b5409ed5122569aa9da590ab72826ab0542f70917b88f889fa0f68ebf572212bd3dc2f5ef235683d87b48a572d6087e9f5333dc7e8fda588ec45ef2d5ba5c183554355a262992b49a87c9f6aa1f64ac15382799a6f1253e82cddeaa26a92d7e634b5b898a1a7a94b92b0486aa454492b06aa86ab64e434848a186ab47ab04869423d5832724e90873608c17a8c149e1b251521f47fd2d6e1c4c156bf52ec91a21073d696ff153a5a747b9ead55087f83ad2d3a6aa84d18c897bd4d104e9fe6ad2cd14889d3fcd595a844d8a56887d4355a434d126d1a2644e9d4435153e9224da34d550c8d820f73ea6caaa82953443ea1aad0914ad2a68cb44888f568ff274839fa691313353a7b41c657a2541aaa12550656d2c3559a3d483b352a5682a681839aacd50cad6a344c11294760e1f5fe86ab4488ff56832a4448a6cd15bc64849fe4d81f34b454cb073fc2a626848a97fc65221a3151aaa98e813dfe849258387c9a307938ff41d238aa447fab582a12723988966866cc50d8e83793191ce47ca0e41d3ecd4a883d550d1025563acd5094b49c9f23e478d2ff1fe84a3a4764e297094f9413fcaac75528756ad636a3)))))
(br 99
(br 85
(br 86
(br 161
(k 9 14 0x22a9523a79146c1242225461c4894552b090f2588506967922ab1468794a90b518a322a7cc84c139bd47e860c6e5214560c9e1a5548d344b111ac12b3418a90f49d1b2247fa16f92168dc54aa946c17a8f342c64c0e1244481a46b10f2d101ee43233c891c45121e428e466558c34918919ed1a598ea1c5063a10b3dc3cff425279f892929147a8a22b186c9c40e82f51553d68309608ff24e3fe96870b2b128c4e4858da4b0b3edf210e850854382c8be7b58c3ca09f28ebfc3fe3a888aac45290792763a162a59949541d461b279188da4efb1ea93d2c2b8f6952161cebe1c47fa12873d5068ea8c3fec218c8e9ecb2b18aa4487a46818f942d29446961cca5c8ca0a2268bec4287b818e620729252a0c551142e96594388aa2c30a06792528aa224f485d0612734a91b11d92c2c93bec93885d05113e5493463b23518859dc859cc4a8734c994308ee3f90918424b04e68d0a328891a9e8512a732c840d0b39d8c81c251b4488b46d0930d0428e53966062768e9ce1646ca08e7039b8f3236632c69394d4f06ad34f92c9ce1e43d0b919277d9e642a5)
(k 9 15 0x485ea4851da48a73de4b0313f4de3a48937529274ddeaf30a53fc4f62292c76461fcb709b296928e9ee060f7272942fa4ef5121474f6ff1297aa4e4dd238ea1de76f24621d2721e93bd5e63d49103b3ca943f9233ca6e06d52b2289821f260bdc49ce24ba2a958487b946717a842484c2cc29512330bdd4a3dc45656a31ee42d471b40c4754624ed58dc8d2240c85a1c79ac481bdc1f2f7398ff043ac439bde231d918c111d3dc8c4f4f687254223238ebde0625cf511aa52c484a5494a3a93868c76468779dbc1ce1643de62443c9eea591848c8ca0a22a581b54b3550e651915252a6a82c1818515fa9cbfc555397ba7a3dc43ac4f644448ce5410f2d151c76462a64498249c9cbd5f28aa0c7fa8c58d2129b09399470bac8a52a6f51f251bfc1e521399470b09127255622f71faa38e8c1162fd7fc8c0b121e2a3048da9643417f8b13de3a4e460d04a0c85eb032891b207272162c54181c7485a06f56ac7c2c4f748a3a26f5f139609f33b7a88924ef9456b26a9461ff2123aa38587ad35151eac10b1489fe8e94d2721e642c17a9441634d7ab56063fc8da449087b2449b88c740f3218e828ea31d48b56470d079304d59e8c148c60a465190ab20f6609f33d24a21b354549dc9492a2a8328ac479d6486932d54884ac650f07388bdc91c844f46abde221ecd190c0c304f390c9d4a12951c543994b21060c84e612a9191847ec7591cc9151ce495a4e49d3f8abcc484f90b14392315acc6dfefb))
(br 104
(k 9 14 0xb128c4492a2a50f4755efd09cb061ef505292343a0bfc43d4a4c8a1a1d822bd6222b1d51858d54aac74c17f8ff5145892a0f6953acc51d7ec8c98843a949b8e8a51314aa4275245320898e9eaa924443d2da184750f1de867390a956e0f5a1a1c46c858212b47d4396bd49ca831d51c2c48ca34e88aa3afd2ddfe1254e92a7b23a24a7998a64b74d8a3489ea43c4aa644954343adc48a8d4a0eaff12792a2a911224ebd443946244a1c3cd6a560c0c28a9d578a39d481c3d4a121454eaaf2949895e4894a20dff1b4c898a54af7e8a51365794b2160828e91ce63212b413e62a85a4546fb0a09acea5887b22287a16819953a1830f2060ba6b87c75222632346c2c6471d13a245314ac65fe40c8d85190e892629596c2c908a9968a59ad2e13b2160c3dea3049950ca725a89126858fb44a1c4b4e67d90342cfb3ba8c8da1e9394e27b0f14b85a232d449ac40cf53fcf6048cb69681839cb5333185a554af3)
(br 74
(k 9 14 0x12698a6c64bd40de6d4186b053649ec83a1a4448848e5b3110b968aac0e4e912428593b879313a90328e819039dc2d22a522a1ce1681c24f7111362468ac3d5e43420642c6e1731216ff4259249446e630b43d4a9914a848a513250d2340cf7313a9090873d9633141bf41f691a1731578a092b85cc54a505ea4c5091f64c646af3d50640c22c8317e3640e4b411034364e849fe3fdea7b12d50e2257a12465fe4e543505eb0b48a8c41a46485031212ca330f22285a0691528869d481a1ac9246af0b2a512581894aa32386a464e0eafd1930d2723261a20dfb1b1922471b3dd362454afb09b3a91b4b52246d930b98898b2452c3c48a630b094a454a252c92c69b037ab54878a0a26228a90f9e8fb8c88a9154fe232511535947505f719489194449ea33215292d14b210969527b504b12a8a0bec6b488409227b52c65fe4b44bc3c399624454b55206938734852787d0c2c6ab19848a0c544567e57c2c2c4af296228a9378487929617430b14395e52a4c24f1b7ea2a2bca588927848a751c4fd9252d948d505fe091aca2217d32a50f248932af85cb42bc1d55f1b7e921232af85b566227293c65292b72128315129465219b89d939152963627b0f26b1913548a432d506f26b2424269a42521529414b62b4322a2c6362c47184937506061e4a585cc5eaf3)
(k 9 16 0x304b73549311d889fa84a1f530a5968916a9521aa5e99289295271b04494b1b428a6aa4f66a8d560c0c215921aa891276ac3481bd582222893d4354f581a371d0b716f11449eb0f52835a3e988609f26ac7d068911f7c9ab0d1ea46e6212264cb4e70b222107317e9aa4643f8c985cc63610b1b24ed586c8c92892a26621ecc13561a0f68db54868f68db05eb03a59e41aa3d5820a938be4d5b1c7e3614a296ceaaa6286c6d261aa8887ac3d834708943622325833b52c354c19ca3a1ecd54c4c164c6c928c18f844d054b32662274c93061ab7818436368513d4c5fa21a9eaa6227b21ac191a1c92a6286926444c17d8893e53121a9c90ac11ea4488952a4e3613a22636852dc9935446d0a4c96e2dcd57aa943c9471aa79418f5878d564b060629519232fb1264c9826acc41ee3a21636608c91331d6ac3647210c1354aa91998adc9596e938589d0854e5aac12a44c9520af313d5835f0488b33d44a32295ea869414653998a4e363543d54a295aa4cc6c6aa4a989ea4edf67b098a254ab72125666235447d6f417ab06060b2a52228dc9428e7b92d143551f44c7451e226081668f116a871214a5264c113944b56373191bdc609095e8fd23643e0648498bde46852f4c92643dce22c90d23af74c992d515981a621e4f7355120f70348cd586b05361947cc948527a58bcc2c61ac10f792813932b26771b0cb2386b5522242f33547ea22799030938da149902c9ed1d3cbce4207b46cb28526487b55ee895290f324499032b296a0d820f94e52353091214d73b041ced230d6ac6c10f60a44a5a7aa5358a5206849e452c84b198bcdeaa7))))
(br 125
(br 121
(k 9 13 0x45410a8358c648c87b3c962a5262878b14c62a1ec3dc84a3448bd22a1eccab129632af08b226622262a0ba42946bd242a51aa1c62a52ac632ff141283195e88aa0d624c422d631517a22d63197f88aa173113264aa59a24b21117110f68591b22d6331121548a9588a3bfd27519171952842cca46a94b108d52a8c4f531465628357a5433552484cd23288a5ca312e51b054a12f19242cd123468ca12e858c83dcee22a558b4460a328a91907921c843f6220f232c2c32d86423f533345218ca2c9093351c9d4a237114540e68d42d4b210a587923496222963223487264a520c878654c94a7b90cec438872354625292c3d15123190a58cc84f727578255927b2941f67b212ab1515e26a891167b296362964246c91a2e2b197fab44b92a4559a263111334aa6b1914fa092f155188890b8ca2c445314b9194447ea2a85cc5169521634485c44f6870c14c62a345318c92b4c6224c616a35293124698c4421d461ed2e22d2a52c98a7699a5c535472752c644b95e2b440995462628d45c5562b9)
(br 127
(k 8 13 0x54a6c58e325ea9c2253620d2a26c58a0da29912a9084199caf2468b8a83e50699a47216491527491a2a8b588939630d02447146a1cb145c56862c45894a61091c854a8510e0a2a1a1d63150a5454aa8f290be66629f2191a6c908909d4f61a519448b18a8872c4d1163557ca0e36ad21a324435929b14ad10e64d94aad9088aab562c116210e4aaa5362c4cd1cc631628353893c34a09631512a439631956b545ea722450d60824f3986b05aa4a4992726a9bc32a2a5e8c16a99c8ca1a354c69153899122bd3552a1d4914e5724550b23648be494b0446e528c91b90a949c97a23686a2b4310a32a2b3943ac448858c9e1a18c872c44cd0f418a87b1f487294b18cb555aa3)
(k 9 15 0x7eae44351999a86ad12553486be55a435aa2a4b914d3d9114854aad81a6c7c9aa5895e27e7b21af91127cabd5a83093c6d9a33446d5a58ae5162b4d14e41aa911d52a46d5aa50fa32a32495314652a2c5a2cd2822b54a22249e729158ae5462e483083325525ca6c1f2915783454b45458939ef6b46d36ad0f91117ca0d7a16283245a21d458a457250432a2ab114b452362c5fa57c9d5aa343851ab446d7a3f4d5236c954860cf521568a3236bd98a6c3c9223dd2123281cee564648cc848ca432756a94539a2194b1262a2b467226d922429b2427ba0c4467a909117bd143e5464351990c9d5aaf09b568baab44895abd51888a449dab562b914e64925818b93462a2369ca8c5e962338b141854a6d92fd162d58cb34f723060b454a2641d53260b455e1ef1146447a660f2329ce8721014390954654c9ec8c86590a94e63268aaf5683a91ea5304516228ca2aad5c84b52388ae4569826a8ad2e4c61eea515c92a5a222a54aa427b9ece73b182182c95794b3dcc15ccc41f4a9649196ab35360915e90ead2224457ab91325e86f5295e17a9b2e4ea2f468a642f572264bd4d98c6f1728748cc44a9a22e4ea3552548b35470b)))
(br 121
(br 100
(k 8 12 0x3b9ee1e85a0ecd3fd1908f3d8949ed22f50f6465fe4fd1910b9f9161ee37317a87b126534f72740c9784ac48c91b0d58ca4b0701f562d58ca4b0f578356433125422d2a2544b916b16ac65fe232651161f4733da56120f7271825892a54c6c0fb4b3d9070325a4a8b11ecfb0711a1f5624ac24588589ecfa24b4b25b3b35c3deaa71822a5272ba30952939ec50d453dc2e4246c4f4fb211162c6aa3ec65fe04b986825044aac4f70f42c544f7074a44392a1169758c65ea2c43ea5c50e42c112b10e7d4ba2cb09ea4d4f587a32254b1aa9ee12ad)
(br 135
(k 9 15 0xb2ad0bd242d55689399b251472ebd5628f1727a84ad544e88990d0d4aa703d5a2cd548a1ab7215691529454bd5623d4888f29e94b2128e9eb5b1494f6b6aeac34390ab55e2e42873b90a942a479908f558abd4e8d1ea334f5689235c8f53347a9e509398549f4689726b43835ae4a70fa9d15a5cb064e0ac9e55a58d5437a3c29452a54b1aa8953ea9c2c52a08ea5689726b9da5c90829677190f27d08ed5676f5588a528285abc2aa4b57909232a53d5628d4a84e9ac7d10e6685293a7b1c56355057c452a3d49187b1c52f5524ea7c55620ee474cb5524ef515ea7a931566a342246b50e6a16288cf54a13a589ec444ca971621ee22a5aa853563190bb1d7a9e5729315a68aaa1ae322b4b18e8ad2561210ead0d6b17a8528fa294d68722295232b15c8871eab115a22aad4388ea14f51eb15588b92950925a8abd52b43039a95a2538c1454735c9ad1a13b56a9456bd4556764ee528ea46b902c48d2fbd55a2c57215a48d2b5d578aa921ae9947b5298414aad8e844ab5ea850a1c74a1c2490bd55a2dd722235524223a85ab4b988d0d4a733ca2c588bd2c6122f521125454fab1578c127a9388520e60a44839827d9dac5ea242a0b3490bd451c876a8cd4651b49abc485254655e4851b13b46e9b198489fd0447c65eab14a8485ea20ea925d9ab703dc959a23b0723a977aac5a22bc58bd47a90e578f612139c24f52bd17430d52c51641c9ea427b9da368f17a3450e1ead52648a8f5b2a364242459642f5589f55a83)
(br 140
(k 9 14 0xa3890aa5739da94b12962e48896242a941e49d52d2e76a724258890ab4a79193b1f4b929e96af1a21a29d2a4a514b3d5c8790a7c6ece3d4b925aaaa9676a92ce484486b65b9da16af4a91b172b71274ce0e256463f48552ced629306b1ed6242c7f9eaa94a849e22a5688af3d5092363d50985a3c9ea3a8a9f55aa30591f5fe344a72e6620e7098386a92326647aa8fd3eab429c6b6895a8515a4a8fa2e4d6735283eac4295552bea5cc562951551f5ea7fab435899a5e91a5755272a5cc562b98aa2c7fa46939212c6562c4589fa90a5a849ae762c4a568898994711f458cac1dc7158c2c17ab1848388bab14e9ad72212999273fc5e8d152cb6966b24e3f63a7a8a725a2f4b9a89adfe2f4b12dc1f5729384cac8e9334b5ea4ac55e2b3384c2d461fa4eaa2b925696a671d12d1ceaeb3bd49693b270a72e6a2ff2664ce1654657091624b44eaa4b14a87e9e49d163095c8aad450924e84a424249d99a3d5a162295fa90d449d4b4589ea5292b0953cecf613a5b87d1ac8f52ae4438951e54a2945d21cfa1ff216aab4689723d499d549da3ede14ad114ab949856a94ff3d5aab145a5c52daa5b9213447f9ea3d5aa955483e9e4871217fb555a1fea707d56cf4244697fa8c4ea12205fe1a55e955e849e0e8aa443289da36fd41d2aaf22a554a6a3c4bbf52b090fa9883ec8c2b6ab279d8692448a9f43e9a24a9ab31a58aa9f46890a4a885255ab312629cc5636ff12e4c5fe8abd56283)
(k 9 13 0x44531216d51114c546bd0a58384acee12115a5a77317f909183077aa9c5299a2dca58e81ae76254938e66b95a9622d10cd22aa54589133453a948aae4f61115299a9519a4a52d4751152b444551d7f91d4551152ab456a067e8c122e2a22c7b24d2b88ae6aa2e490ab452b44116ada4c54242ad2e4f2608b92d95b5542763b673dc0c3d9aa9285c9a2a38ec1cfa2c45287719a3ba4d62d10b17f88b1627b52a9c5894a294fa2226520e819fa88a9526b998841d033f5633115e0f71152907668613f5074441ed4a57ac662951fe8e890a92a5474f64a51508ad25631d08b1165952c46aa121579ec475fa3fe2a8ba19292072120e4851d8182c516ff8ad24faad0b18e8484f645ab4a92c5fe254b1669211171d25290a6303253071162c5261ec8b53c454ad12b63b95e2c54e0b195856ac68715458fd444979747ea2a88a547e838d7ca292a57888718aac48ea064c5fa555491c62acd49ae51b23))))
(br 129
(k 9 14 0x244a5162d108e9edfa83ae43d98221cc110e838f67956856982875e8254793dab5aa9b1fe859362e6aa2e490bfe563446a94a43ab452ae63a3fc529f4d560a8c3352a0fad158853e3683ced4e11d1d4f695c1caa8b133662fd5c87d24498b3466a548e91b66b4423e86a1e3a21660d251f435fead5193b2948384a90e66bf4ce14a3ac449d8ea9521ccd3d982b92365190d20e8da5e7928cc63dc751ee4aa423deaa86cecf6525551a2a49f51f4350ead4da342352a24a4ea42a53c89d1e59a24a88c7493a3a7b1825550d3d91f3b4388f12152b042b4b988a34928ad2e62279858f523490868a228d13a978e852d449d216c17aa1c90a1a4951120f3d4863a7911234507468fd1a3253cb356e21a21ab17acec549ea52a54112cd5ba6c88895d8c9b222bacecce2c53a2949d4b88ec1c58bf40f6a59e923aac44f2b949c3c7a9621314959b230b11c5ea7e892b344959a954cced4e254247253db343db0425c4b927070711f59b239284bb5449c1dea2546ac861aa912e608ff24721318594349523e3050f1aa4a8f32386c84f64850f2761c65e9710d90c8c3d91a47e5ec143ab49288d86a62212971eac10c146cc50e5252149426f212d32544cc45364223692d2e623553160c34f241cf52243d46226f253984e8f28dd2c3ccdd133166add36c9)
(k 9 15 0x13966a5421e861fe6321e7a20f27474870faffaaab43e8a58e90766b443fcca83939448609f5364a8832451d68cc426d225688926cad8ec341eb5f48c29ebeff9c8ff0fa86c8c9b345221ea84a1c43c8cff568669bc14e6f3f59abd21c5e883b35a2b7058a9cad2890e2445114e692c57aff41c64888cd929235697223619cf643ab4c15294d494890444eab9292aaa969a735b8b70cd57a545ba22b949839adc4ce0e212878aab49c9823184555a5c93b52c44e70f0f7254cd0950facd98a655e5c8f721c4a90eff1ef1d56c8c579622e447946be152d547454972668b958ce44da46761dc3eac4950cd6aa6cb99183aa540e2894556e2475545622b987a4c4d95a4749b11e2f95e1cd1584a3a45536ad3191d26c529098aab50e0facd0fb1d1fe988ea952428687b21e861498aa1b437f92b293430c6478eab419b314c90d0cf316083ea1b454755a9b91a8d1a4749143c455630722a48a5a3d466d561eb70f59683da457a222a5046672cd4996e4388ac652d5ea457210d29bfc525559f8f243c74298877aa3a84c655aa30254f643cb5521e51d276468a343c655a3044b546751731d09d9ec8f8892360c3c999462552143ce62431d91ab54a4cc56a1c4c5093d95a9533486a628c87d60a124c43ea465aa35e8b921ea52f4752422465a878ad3a9e4908e22c8ea4b522cd1724966210c56a1c66af63224acd87ccc2465aa35ba6d2e334b11339d9522dc9324b335e8d526286b0492898cce1ab707b4bce63fd1d91ab4f22642666291b54c12a41cc939d932b721a43646ad908f5246ad4a8919ec3ab54991314c8f5484319269191a4ccc5aaaf0bd8c9ea2355324c39839af66e4bcce62b766a6d930b)))))
(br 121
(br 104
(k 9 13 0x444518f5a591d66c1c4fd4b358ab9ac933ea3e52e531323a7ea428d858c945286725cc17ac860644c89a5c41d1b7aa8e5aa108352a0e2e5464d4850a5aaa8b28d1a28c42e9eaf9467341a96362265c9ff4b0b983ccd2f1914a21e167fa2625b1322e7fa263d4b935d2d2e14589889cb5ea8d12b23f1311f2966b44c2e5aa5518a953424a4589cc435a94246823fd1ac11727a94a505fe506268b044bd51a2350b52a8e3642c88a4a790f546c84485fe8e88d10e7598890b05eb4181aac23c66ca46696c3d4cd838969ad4a739d84652d484cd39a94c1858c10cd39a96364850b06b39a34b110e8388d1954b1d12e9a9294651d52ae4358a5588359628f2e52e4f4b14851af511d5289711aa59491d3d5355cc4d160e6f5116334e6a50968f2cd398793351e222a55ca5c898a55cb05364652910e1d51221d5b4b93f4b4458d73d4854b1d0a5a5cc14389728646a94c190bd41531f4583ca5a1ea92d05131f4bc4d570f)
(br 100
(k 8 11 0x156ff089989828b20e449cc304b5398c145bd492a1241cc17ac3c48525988b17ac0c1cc598d839b360619b032269292d7ac3e0e44cb14945e9f4968714692258bd52e2433312139c6d031134290f46cfaf56083fe360d6f587cf4969194c6364951f87c4c4890f46e8242d1b40e62cd21e6690f89842cf5fe23499a370b40e632144a6c22cafa0873106a58e6af03ecfd16ff90884c0c94abe0e424870c247e1e1c61313109b394508b2ae831316aff8fc847f9eab14bab4a5854bd51a2bc4c6caff1319a90b09908a90da548591b6623d5827310739c3c2ae9654abc1cc7d1fef53590f4da5e262bc42a5d62a1)
(k 9 15 0xb51fe5c95eab0af929093fcaf8c91b2bd093fcab9e9093fc8d95e849ff191feab5685794142c42cd74b4baad72791222b93134a828584884542d13415596a4655108955973418788311144ad44551224498a2572ab57846616ad14b8ca1eb94bc4c1c47f9f6322d54e115488328d6791f52f195ca8c2168accd0346d362370f22246e2684ad42362650e12ab0889968a524bd8a94128296a6d573144890a5aa0aac35889cb4a0c863eb50d64e63621cb18f858a831f90c3c22d2d8d9035589c9071b2ae1ea77a84c50ea52064b91646d1f45e7a8d2068d88acc44d62b1f50d1250c6b20684cf48da2b1346d041f4b0a92aaa7a8d438f225d1589852cf49a92f134d812f3589a35570f5c8771150b11546e62234738491b7a88d9ccaf55d2c968afa7f419a90b26c8a9ea96aad5e1372d4b846d3655cd423487a4ca61f131099b839c24af558ab7f89720646cde621574127deb211ea4e8fa2965ca36559148d95675a08455fe2447d89cb48491b989ea5ad04c6a350b0413a51448e24cd22485412428a92181a36f55a88fc6c488a590a3c3c8a24494a839211c4a987da0a44b14bc9409dadc85121212c6769d0e248963374bbd61e15e38922588f315038d862a7aa5c2bca09e62a4d4f51352f63f154ba6d72cd)))
(br 129
(br 100
(k 9 15 0x5359a7f9574b0c14594ba29f42c445c4cfa2245893a4ed128b66c9448a622c4f63fd8210e7124443922c1b0845c4cff1167fd2d1283c348d8e62da8287852e1a8916236912435827d06d3893b21e628d45956f5097588ab097459565916290c344b8a0a2486a5d167d8983deab4d23eaa8b186a5d07849294750d53429a7d90a244861a47d0e484fa97242ab7f88fa5c4592f5108b89d04355164bac5eaad044c6d0e1077b90e758492f2c49d84bcee52506568dbddea43c41a1e2a5354a5aa9121e9d0ad3d89d9590d7aa5e261fe0ae6ab06264c5ee731aa4c4ba35436a4c9e305317ba4427e773da3a0898ecfc7ab05aa8755a84908909f4909631f4b92942458c760e30460a3a669644b9512c60e46d2935473609f64a3045891360d24589831f1124b982112c14399a47562597a89d26ac109d3560e4a5254d58247427693254493c4b912872c424a9d44885355254b98321509212c490a24438f22364253562970f21e48ea5d6307272948d590a122c5ea14b6aca4a99aa84cd40892a9e48d6a9254bcfb4989b061a4a51b236a6885c6d45929826f29a54e36831577fa5c2af2589aac8d83c9bc97978ab274508c40b29d50925304973e9ccb58983e9bc39a368366d544297a1948d26aa28d42f6361e55642c898f3534ec95122145888506a2c8cb2527a7542234b12360b246c6ce6cd7a88b1222256a2247b1dd3a4693c978973051a8711a4eac44693a46d075a9e61a1ec973049cd14334598dbd42f6364bd0b39818e93531dd3b2529a12f42d825507b3ba764a7ac34fb4b12e588736684eac4c62348da4acdaa8cd948a2c345a66a86a43253ccde629b)
(br 135
(k 8 12 0x688d52c57311434aa8ea3c88b27a876a83451a6aa1d4b291a250c84558ab5093b21d2558a420b943a2c448a52e48945cecab9e88711a4f4f258ae494843a5c795ca6c90a7aab68c74282c18a82ada33d8e8ab060d0556d135450a86284d1a5c2e4a23b3b125434a24696a8b125435829b5889d91e8b14aab3549d8a1a1d5604f55d1c0cab186ced36c190bd4284b93d8a1172225432b050d04ea276527b6a9413444d53a5c8a19488aca458aa72586b053610a48cfc688b96a9e49d2429286a9a2798a9cc971123561a1730d2b85c8ef6b24b535392ec15585aa3cab4a44ed364a4fb0d21ab92428ea3e11a32c757294b44488a51f4294b2873d6829091d2aa3061b295cb5517131127a91d4a42c4f3155c849682909cc5c99c23e4a689727927536cd)
(k 9 16 0x3fd091e485a1c7a94b212c44ed7214b217f854c9443ca5217ab54c12368492e4893a6a89120c9f608451330b27c85b441bc7527663a5b54f209786b550e21a9758a6c2e498a3688b451a22284ab45c9ea9ca56c11ea24662d109cc95a3598584b91660ae45292e60bd5aa3445711168a34688d141a8e4455a95892b46b30b15a8690d4a5115cb54f20a568a34305ead590884a4a4ac9198af498a124546acf489c9522c10751642ca141b5ee53a44a18ea6aa2582f5087296267a9091eea53d5060ea42c2451bd47ba9656092bd6263d5ef53234a34881cd4a27e54c95231308943a2a1cd210c2f752c747b92160bd5aaa10792868fcf61225e262431d3d42788924d17136aab43c8ea5688fa573f223310f28993656c55220db1b44d110615288fa8d1311295bde7f1d11f89c55aa1b4790d536a448a8ee14789c55127a8a33de567560ae42272514347e271548830522653d51a24448c54975692513f8e93f8f8a3cc5252627ac7e96871fe7ac8423e9722d1224d4747ce7133a859048a9ca1d1c9f1315a16582a691d929314762287112a352b4682ab1563042f63655cc50686860a0dea0f566a2cab27c888ab9891f4c5ea10ec186a0e9647c3064259474558972ae568e94d4450619a5ea0c28966962428d906cd9bcc48aa421329f236839892146d1f07158a7c27841c85625960bd46089f988519064fcc4b793ec127289b56970d4d8418794fa6c95a1a26ca59088726e3ad5509214441e62a9b08943c7422c9790bfd5ab5)))
(br 133
(br 81
(k 8 13 0x9f3d42f4d54193f0d0d541a847a9420915eae42254a474268ba32c5522d155d04106c17a92e1fe7d5e87d2449f2f4548bd48aad7255490cfd1323a89d743ca7e89c554b1725563a7aaa5423d4265ea7d0af98a3a7a8652254a44cf514b1d48aada32d0873293a1e4892c5aa20c7112e915e8a495e7503090b3f15e39d2e624fdea834744393f7aaa54252ca91224f97a971524991644922ab5c8a5334bd2e4469314552252aada319)
(br 85
(k 9 14 0x2e4d10b93465b3f17249922568af41c6c1a31f496c62b48ea2ab923a92b46870f10e21d1643c2c86b50cea48ae4a4a86ad06b50e1ed10c9354b25088ac3c5e9aa915c875245a2464b94543b9371b23ea1c255a793981dd422f55a4c5a2791ea84c3c529a28b26286830b546a9e54228488a94489427968abd074b2324c44ba1ea5929193261a43c0f2464c2d541abd4212ea5136c95689b3fc10f39d0d16a5136508a9285064994308ad0e228352abda3211156a891295a22a4b0a1a4895b155c84b64ac92b42b46588ae52e1224563b5724a90d8c6aa2a456ae22ad59fc6423936488a122ad141d2c0832ed8d22284d18ecb44b6c6496961ab212a44487541d2d42c957c4c41891898b5294b25050f6090d24c2464b135e841a44af10d4c63620d0f92b048e936529314895e484f94c4e644d1d3d552d5508649645292546522bd568aace48ccac246ab2d123310d54ba4c152d596c4d72f7)
(br 73
(k 8 13 0x4c572cd0b97bb449bced170d166868b35ee2f4cd0b1334cad157a0c549a2554d1398f51f254b55eea12829b8898ca1a7a858964bd13798b355e20dee474f75082250f1956ad415a4c5372126283a2eb10bd98b36364ec99226bd2b55e3e5190d548a85eec90b12267baf632554b164843626753d43dcea3d51d43b554226a21daa4557b191aa5ecb5729710950a4a3ddea5e9191624450e50c747b89758bd5aa25a974544bac4256d54bbdd721ea3ed54a191517a97aaae59b0f)
(k 9 16 0x2b5425a9924bd2c8c8bd5a8bd64868ce4b5262c966c6cf711522b5507d556725069b1922aa6bd5250f2d166c3c1bd9a578d17b91b3441e55ed5a586ac840b279a5a431b3dd422428c91966c6d4b5a84c59b2d4845ea423c95511b3166c6d921e4f7122cd0c93c9ee164913259a510f27b992484a9cc491669d42e5ee66af52e0c19dd849d1ee294d190c6c9aa5ab91f2a68bd92b361f6319a2f4cd399fe8683ccb5aa354a68a23a97a142756ad2c6aac44968a496a62f6c64e4ca2c5aacd5787353c6a9552336321a98b24e74b21c3288cce5156aac40ca5ecb6c6aa9317a87d05ecc6a7390511d4bda9d5498a8258922528af19d7b638c8f9033af6a73164b36360f560994439631b0f58f94d3e8ca14a929eb4d1394b5eaf98db361e131688a6c659b1b434d57ba0c669825e8a5122cd10ec12f662475721d49921c6aac44b8d54bd213988ea62d57bcb5421aaa15542c97a1cc96c6d9a0b2cd6a91b0e6d550cc428e9cd2d823fca3cc51d6ac356a4553113e2c8b934483966aa1c48546c28ce66219473274facd19a8e84192f079d838c84388a2cd2c41450e669626d165909626696662d519a5a8914baf63221ac13e5312624c61a791f22152535663211162d4d54bac446d250732cb5662cd0f246cd5668793360e7508b6090d83a6412539cc59abd6484e91e56572870d147972b12365cbdc8c9a2929250e6d122ab9aab361f330a5b556a52cf930592262d51826aa84b51822750d929aa41cea4c9312632524b2d5eb245e856d2dfe868cd52c8a9d5aa83579190a23a8511d53a5c9832d2422894f11f6799921436ae24b2d22ceac9182848b91f6660fa4ad1325297112e65abd4b81aa75246634b0bda297252c41d3199a96a16acb45cc65ef13))))
(br 137
(br 85
(br 135
(k 8 14 0x14ad5304609266a9531b2529288d30491aa9294961a355434b0d19a8d59484d94244b053f9281f361465aaa12e4d13087cb546aae4d15481dd196aa846aae4a19422263ed18aabc4894a3050a14a48b062a14a2535d45522d5568f74348690d8ab057252c612a5153e444c7da28b25a908f5a09213463a1428fa5a2863b416a847d1243d049115a5c8c248a4223a94d752150b5446e3a96a4ad15290d5047ea86d115a5c942d58a8355230d3d47ea6c86a3e4f5416a848cd521a1ab42166a4d5aaa11424d63e15b35a1b45f2731a25c8ad182b909aa263ed17e8a0aa6c11215063ead3464a97)
(k 9 19 0x24448b54c921a449f28a922529156aab4569154894ad12965491d8a8d544a1ab91222831f24d5a3f572122c125aad88525a892d63ec90d648b4448ae424284d063eada5a5ca39068e92220d1d3d43d65a916a8609094b4f675122d527f1d5c8b93d4a528e8325a7ea45a2a3242988f58a9311367ac56c64267e3f4d58c9154269651cd125a548d18ad8c344d5a3d2d061a27ac55192772d1a29688d276333f109a3d2c26cd13d44dc95198a8ff96d8d22122b927e8aa848a9fa8ca5ad18e89725a7ed8c929ab4b1faab952282609d52535696a164abc50860a2460bd4b911ad1173551a2282a5a24b9346beabcc49a9f27f860c8682a19586897245536930d1a09f21f3416aa9caac7d223d5411fa54a5ad18e941465551a2a14351f5695543449cc4609f2214da54854d4cae1b4a949a84ad0226bf0d3fe624949ac34f52ae436bed56085092244cd5317ca9d922949110648b047ca1aad10d6aa3ab9282456565688a94b418eb44274436be89398f956b251610648a3ad51222a63ab909347d228eb454623ea10f954868937418a8a10f6b9aaa442952d68c743088fd2d1252c611eaa950b255f1b038a6cb9958893e4b94882ba455a02cc95ea123250ea48d65422aa7a9d5734160911113310609cd362634b2a522091a5a42c17a89f98275296910e6123253d69659112a950836cc460ca4225531d5cd04474f54492b0e651c754214b1d5c8a14ac91a5848a2444a85532d6a8355124f1aa910894e886a4498a25aa730a952d2220ca9578c11827522e54a14609f22629694e6344b54e6a112e26af939ab592f7))
(br 77
(br 135
(k 8 12 0xcd3244963e972d43e59283a4a73282a3a7625c2cc1c5a90af96482d4c6970635ac55836124a968c19a8c93048cac48ca367620f1d4ad2d4d525a9a748a9152860e26a4b54b3b2f5fab91357c93b2a7351826892550d050a2433b0853e9428f83eb04bd92d042aa50bdd8335a5868a9496a3b070a0b466af966c6c24ebe326a6a38c155d477b8710fa5cb06aa1a2a51eec14963e20ec915549515a785290a637bb0543291357ca4a4949da6a94a4aaf1ea94a6a9293c4588d19cf68512954e4a970a49f6529ac55830d)
(k 9 14 0xaf13b6abdc3454657c54488d10c6d55188357848b55ef4b15b4ed2b1fb1dab848ae5294ec3f63f533fe964bc97c1cfd3fe664ad1d1fa88a4b3b7ba5c2b636579ee4cc66c6c66bdcde22ca32bc3aa52f73442428ad1cea242af56b569626aa3a52f73fc5195e28c4555aafa5b55424ccff01c662735e87d0e7315559b1b19a94bdc398b133516518b12855ed54183f6b75752c4e8fd5ca53331722d283dae52f74bc64465211ee713d51e1328ecc495c649dbd63652c9d8c6971558da1a83608a5a5a5794b2be373122246cf738c64a3c357a2bcf74ac8aab41f35f99941336367b9bc22c86942af998a0c54cd8d9ee8307bced061133122aa128f0d3a89aa42f91171556d2daab51fe86886b56622147f8ff6ad2d0d60833531435ab5f7c84d52198a1a4cdf35f0afcc59a57d294ee965910d609257c8833354b25f3d98af4868cd988830cd31d7df26713da086ad2ca5c366220c98a4a7aa1b4b60810b312970d31d7df28b8d81dcbd99a0c19458b5506cd08926525989350fa4e97b257c9314952d838b52f4a2a4a4b5ea54d1b28f25869f5824341664a98a5b071ea11b3b4a61ac12620f246ccd3e98ebef96ad2d5e1fe948fd2430d9dd5c9d97a1f3254ea52868ffad87ea4a9d25aff24b0d8fd2c1d4b59684be5a594e892be4478e6fda282c97b07949554c5fe16a3a97b2f09d1f6d32586ccd2ec9))
(k 7 12 0x8e8ea1facd354bd48ae42631795a528d852c74915cb44a5955476361ec3d98e561131d20c379067b46d4b131489eb2b6a92b4a448a3b1b68a848ea564ad4b10e83988c17a8c151d1d8683e4c72b236a5a56d550ad452dfe152838d97a11654a0daa24475354bd5c8830bd41c6c3f5153eae5a21071b23a2a656a59067f92d1133f7ab554319)))
(k 9 17 0x47d5e831f28a8d14595e932628ca1a7a93621a87b54c9508f5324bd56886b54c15c9a27306aa9c9b21e1f230a85926b54c7a929848a78b9ff433987ca1b313fc56c24245aa46bd4d122c3546ac7d4268abd062bc434b93455f4306aa84d157a0c20c913266286864cc4262f9649ab0d4d90d3e4d5509093fd5a17afd435724c4f93fda2733cd2c4d90e35a864192614b631073b3fc874581ad12930a568a0d5e2e4d1224a51924d8915c9a33121286b048fa62112bd848d17f8894c4c1869e4304b22f5923054e47572112a51ea8d689ace73d09b498ad34441a9516344c90a130952831a2935790d29c87a8452ab44d90d4490d56942c914e3fc8d50a724f592c111a13db1d05fed139c84579ea1827aa44a52bd4256889294c15c936474f514a7a9acad1ea294893263aa711260ae46aa769b14a7a9226091d123313d59256860a34868d6895c87aa248e9ea851f247d55435316aa454f533989b13664cc4a790e57936f9498f9059284e6284ad464f542952a52627cb241cd4a0c2a1578429644349b6a9b5eac141bdc1521f4658abd5f24c51d106529734b2a5fa3e4a908d7aa3ad18388aa721f32b26cf54c53d6a97a6696c29d224fd2c909f25499a5ea0dfe20c54a451d23ad5282355222a5418eae47c88d7a8f52963ad15589ca3a9b10660936f52128e8c17a8614e5153348e8f966d054b98a1a89098bfd093d6561ff314363aa15a81733986cc49cbd42256a508a52c47a88598a84a941bfc839365c89b2256a4d4589224487d54a9d06cd1090e2cd41898a0c71245365caf441d9a2146685ea0d2f8abf4295070798b4632a3))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [119] [107] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
