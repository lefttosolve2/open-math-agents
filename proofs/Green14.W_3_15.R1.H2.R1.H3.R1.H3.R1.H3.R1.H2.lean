import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H3.R1.H2`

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

def rootR119 : Nat := 0x2801000000000000000000000000000
def rootB119 : Nat := 0x20000000000000000000000007fe400000000000000000000000000

lemma r_bits119 : ∀ x : Fin 218, Bit rootR119 x.val → x.val = 108 ∨ x.val = 119 ∨ x.val ∈ ([121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits119 : ∀ x : Fin 218, Bit rootB119 x.val → (108 < x.val ∧ x.val < 119) ∨ x.val = 217 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed119 : ClosedState 218 (rootR119, rootB119) :=
(br 122
(br 100
(br 102
(br 89
(br 99
(k 7 11 0x96c4c24e7b98c3c4b8de2bc508a137cb61e1432d12a4b5426f89d04139174ada0cb6268da2c808b29634b089285024ad06264b4678fe35d2cbb0912ca95a59ee0e162bb176a39ee1e0df5f52c1eebf1b07b2448a2ecb42f95f0f85c943e92e19e4725d5a283010a6decf687a82814a84aa0c1bd1641902472b54309)
(br 141
(k 6 9 0x1012c42a5029889322e8f58837b5c87509944d8b745d5c15f294b54235d1635e4a49c87296d7849ec3d96e21c85add1614b81a1e872ca9aa16b714b81a16d7928879168723e2e91)
(br 71
(k 6 11 0x4b457ac25352f96c1c206a25896a1765bcb412a7d2d46f5dc9e83130af1fa8ba586f1634b3f52d5dc5c283271ed4b22cbb4a9620ca0b727a0a056b0912a2ed4b928958496a137471fd1f2eea70f)
(k 7 10 0x22e9ea5caf1412be268bc9c5064b03107424b64da9610e671071ed2a509367f878929ec9b57d4ca086f939258384ba06162eca78977ed2c2c577278b8d7102116871bd2b1f297258189aa841ed429507f4a94224ea1a7a061329))))
(br 93
(k 7 11 0x1010b3a6258c951f9b8910faa4ac6521127cade360e28d2c458a2c4051a41d0f5896489a1e8dbe51e9b0ca2268bcb40ff2563d748a1ec4c62f712c854e2e8dcc48b9fa8dca4da2826d063d050a11f41369bc42847d04da9910345e6231d1244d0967a3444d0b94a367b9a8cf19e8d0fa42d1b12f13459ec94929839fe1b51e2265767a652aa1)
(br 91
(k 7 11 0x264931311cd331b14142d12679528b22e84a168dabc42e5a8495e25b132570963a068d8af40d0f27e1b4c31b4982268fcfe828925a2831f42e8a971624b54540e832325a8dbe516ad109479094090b35d1641ca0c4c399030b12389bf4205299fc255e11283c951f0ce45c8e062f25063e8125a989f22bd125bd1f4ba3e1e2465f0b2a991a4953185a2484be6369b)
(br 99
(k 7 10 0x8788f202989ee373312e27e7121687a0f31404f7250978490924c89a3684a2d42b12568da164ad1b22d42af049d2d67d062655c89d042c60e4b99f2b848f98d88790f42e4a13b929c612972028da1e406128f3d8a19f30b1094b67e7cc4c85a9a7cc6d16ad)
(k 7 11 0x46c7c92f09092c8e0684ac44bad412338be47ca2e2e1363d94d3e5032745c3692e297273dca612205298589fa2c85d2c85a0d232167b8dabc8489722d3621623e12975a839a6c253274b6264b61623c2e8e72984a5d5acf)))))
(br 88
(br 126
(br 140
(k 7 12 0x29422dfe5598e9708b7f98ecf0c73eacc1f5364b95e2464dd9e3b4591e215561167d2cd8f5d12e45830a2d4a45d1a1262ec8b47acc9ba469b3e96445996598659ec9733d1a30460b1c45936cf103488a7c0d16b33ea0411ea5658919f566a9)
(k 6 10 0x87a2f5d2043ed0453854c94107712a5674f10e1f54e1532511653d3d6f238d8972ec2bd4acb1764f441d3e3693ace2f2908b5684b916c70fa9b32c1f4ae41882b3228659c44ba850309))
(br 86
(br 132
(k 6 10 0x970b721c7f15d671b016d4b93accfe1ae7b26cb34b8b745a3c2ccd7428b33f91635d2eab02dacc33e76832acfe2569dc945d127aed0d2e0baa1a5d16c7)
(k 7 11 0x1171ae63ccc53c0c3f93329d8f1b059d2d238d8cb2ce068b18e31c87a36b30a581a1ea745cfe3052e2dca74ccae847cde9b0f19655c0d171920643d033f835cf64d9668f2ad2e1570f40d162dc3face3644d0346c40e7685a36b32ac1e51e4a90a50c85b5d2e7b14187a2d8f25))
(br 70
(k 7 11 0x5dc1c5dc5c8385d92e67db6173310b998cf32d1653c0ca794e52d4a91c6cba90343c63c6e9a43c63c6d16247032071b08d9ed8f0f538f949d0f21f1b24e878b72ee374d8bcc44c60687a36116cf46c99a92a0a630343eea17d2311657a5c2ee6640d16cfa28cf0cf45a365714ec70af4b8f6bac3e9b190976b9071424db3c4d8e240c8550d350211e8d92763cc5f21164bb1c5d492388c7a6aed2b09)
(br 62
(br 166
(k 7 10 0x1165dc24214bb19e8b4a8b354c0c538b2548b32ed2a7cc6c24d6a548a721e81adccf4590f24f0957a048d85dc9e0e2668b2bc6595f271f31b0f6bb848bb23646cbab3212989f2cb87a3c1ee4a0b6b32ec9320e325460e40d2724ef907f818475da4e958493126e93c642cc8b538953dc961ec7)
(k 7 11 0xbb49d0b1378f8c191c0c6598f0f15e63a466788199caf21e81a2cba116c72cd0a1365da4eff206c760c6465976174854781766e95a5f191832763c24658674d97619f0b1277cc2459c3d1e12f4aebe20c8b2ee6f091f23e48f0b0f659c3d8f2522e2a2a0a6f25938988b791bfe3631c292b33f92b258788108f6590f5988f5d9272ed8e9510f2151e9b92763be6133d))
(br 158
(k 7 9 0x426ba911764b8972ecce9518e5d9096b887a371729f09599968512a84ad42cd2e2ac6547845a9c87a0e84a3d6a32c45a9c63a36b31274250fae90a8f5292744d1b2630f1828dc5c19d436397950c348be8f4c57631c976bc252a5d)
(k 6 10 0xd723c22cbea108b5390f0e30919f1947ad422d8e08b599970f4251ea524e08d9eccea70968b8185598e8b29e1e17cd749e2e23624e9755894a4e5f47aec33a86c735e1295))))))
(br 137
(br 99
(br 86
(k 6 9 0x96a8506539354a52d3e5174f12b50c944588310e4aaae4e2872d5152e1c455b049a9f2a139c243e91e51ccf508872548f21697598f925a51d0ec11829f9851615ca70f939a855741)
(br 83
(k 7 11 0x34acc6790733d1e41ccf508458de409756660cb419d2222d827e86912f2f96a949786f1c440974ae34835917392ec8f045d2c971bd665da084b68225e5e8b6086b22df27d0d6458912729aa5aa10fa96d05768d)
(k 7 10 0x125424c12a4426860d6910d7411c65aab05dd045dc251a12e5dc245291a8b29e2dcc10babba09f65a4b5394d52508d9ac2456d124b983417ea844252a5282e9bc2e92221d828b116a596941295fa29687a44c125e102a1a0bf45092225f4f6081752e910912e9829515754e86a7ab6a1a0cb4fab3)))
(br 93
(br 126
(k 6 10 0x13929e14e7323e76426a62ac8f11247d4c50a362f2d12250c942ad4a2851a2349f350fa46a4e3fcaba492d368a156e6b41)
(k 7 11 0x53a325048dcd61246c38a6a4ac26528d24e948a51f4a0a564a08f46be45052260a56133d07112a5d848711664a9762e29cb30ea3d83da5cba9516a5382d556974a9c6c22d4628fa2ea46a21b4b89f48d2e25d0e64792e3fcce67a55420f6a723629dfe7d0e61edfe956089928455c9750a548399e1f582509cc4696a14e95489428f0594d8c11b54e508a14abfc1752e60aae832d))
(br 103
(k 5 7 0x1829b0b5478b57f8b52527fab41cd5a7ba587d11e42652ad2d64e97)
(br 89
(br 141
(k 6 7 0x12915f271fa278c1142613d9092648b48a1c489523e516b70f61ecafa9a5e4d52f7e857a041a44595e969112f45b067aa7)
(k 7 13 0xb716e8f07b33828e85a096c51d4e8b47813d4e8b55c3c1f4ada582b74142e5a5d3f43e54142d8223eadd050b2e9f485a4f29408a5a9c5b2828b26c848a09232da5c2d1e27a96d04505fa5065a254b59ed2ca09413c857849832755a5c3e8a7216972e89b12d9ca4e15ca7a59eea61ec849fa42e5b7125b1924e4b4ada5d151e11796d2c4d94b3dc9e52af))
(k 6 11 0x514ff12d858d642d4221642e8a8f25aff9fa5c4984fd4b96a0e16505234fcf93151623425e7e7d4d844942c555abc8392e7c873a992315a973049ebe5570f15b44829ce753609254d5f31b)))))
(br 74
(br 158
(br 89
(k 7 11 0xbb49c15ca7127214bb3dc95178dc0423d764ed8e2ed4b4a4a0b1e4f072022ee2e1eccb2ec4090b292acc7939652d637090f622cd255a366383da3c1acf6c722e4594eab4883db1d8224b5342420e9796d0442982b0be5030f)
(br 85
(k 7 11 0x1c5f2bb96c5c96a6211ebb262c70d33c8da4587b39845d350ad780c6c8b8d32ec8da4e5d9ec93a2e97294ba50d3112280b5cdb090da7c8973e50225b41424f9488bb1321ec6db090e53b4c26b1c8bc6e630f)
(k 7 11 0x46c3d916c71ae6990934e3646c1f4f70f63a9c8d9fe11684a2e5d4892545d1b8098211f071094cebe23e971707ba59a71b1ff1f1316387b47c3d4ebb18241d0fa0847b2c4baec282cb4ba046592746daec184891a36d31098ba36bb22e1829b8db5e02b5)))
(br 86
(k 7 11 0x4a4d312e45b1c49b3c8490994d0c69c7c22f2d40d0b9487b3e442e4a94a5e12d7047a5c7393a0609755c7c93a362f8cf12e6f29cd28f6990922c2da36858f645a3d8e25c4b8f6a5c9c8181e682a5a5e4eab1459387b43c6c17e4a2823dc94a0c264ec759c046b8875988b25c4b99669c65fe1a74325ad739887cb41ee4f094658ec1)
(br 150
(br 165
(k 7 10 0x6091eb534c23d6acb08f12585a027b54b1c22dae4650141d8e23c1cd830941da6a712722c976b90114a98c2d8e11f0125229e4f0969aac405079391611e55a53274b8a0a4b0b10b92c1d8eb30b529dfe2ac9915e121535354f018d87711e55a5c17471458b333e4ac7858a0ac25d1c45296653df2a114259b062e142ff1410fa599ee4ac70ee2d59e939618ba3e0ebb)
(br 151
(k 6 8 0x10b14e3dc044d8976590167867a0e8f69ad480a4e534a563893c25a6ab216839018d95333d8e2530924a4ed1bb0c050793acc6987349dae4b89731d4a35c6ba3e7911b63a954e49d1b31d66c1)
(k 7 10 0x1391cc639fe9712e69aac41d0b4caec1edfe34e1e838c735c5d9ce16a912e6999e23e975587f13b83a169759a04858cb34d6a12f610d347cc55647c31e0e46cf9878f98ba17315d9c434cc75591b22c87a16c72a463a5d6605392d326d035a2cbe29ce65d10b41ce60ba38c2d8e33c7b7f9f576a111b08b8794ec79c88da9ce647d371a6ff31d2e2368fbfc9b8a78d9cd76c1)))
(br 70
(k 6 10 0x10711940a02b509b1f4b5a6815e9a7d11e73509450a78dd36020993f87d45d093b91e1554ea111ba6c0696bb)
(br 62
(k 7 11 0xcf14a53b0433e4a33e16bb107a996638887acd2233c83a1293aec52e4eb380a3c2ee6234cbb8cbfca09398785960e878b31667b85cc5019283db4cb32ec52b0632c708dc04f612e815a8771fea529c31c8490f8da9cf67111f14f1b3dc042b9093fd1b3da857623d1b18e8dc0481a1215c2bc9e3663a8442494a3284c9d2e815985da2e878b331c2ba9e37311768da4f09103678a5639665dc65834d)
(br 54
(br 166
(k 7 10 0x8b29c20f2747acc8d97614f0343d0969aac35c5dcc54e11f194a45391b8bcc49789352e6309559c4598c7558c724c570f6b321e8baed162acf90e657116848d72ee367b53a845591631d4e99a360a5cc636ab84c04458875987315c3d976ff5388da4eb30de3da9d8ec1)
(k 7 9 0x8b855c0e3e31e168793721269aacff12f42e3287b1ecb311165a8ff232c753848a032710993b1d6613187a2c247198193187b4c49d1f0955d040fe9922c4594e8f5d90159859c650f63891c0c4cc3c4c52387a2cd309998c255735))
(k 7 11 0xc70ff46c733d88b52aec6091b23c46e02c73790f0f71b45acc404de214bb25e978490f21287977172368191b5dc0516ab1164b91b25c81a2d661ec870d7319cc458f6a560931404a5083d2cd343cab9892515542735da9c4789755884b2c4baaca0a32b333d0211b59c6582b5)))))))
(br 151
(br 89
(br 99
(k 6 9 0x4b41e4fb4b02e8f27d0a952cb64b0b14b67a4e214a8916a50a125cba7d7ec647e93d2e8813e4a93e84994efda7c6c24f2d5295b09)
(k 7 10 0x2961af4b94c249fa5c2e85b0f74b478a5c26523f4608f22ec5c106962d4ad3cc25560cb3f94e8f213291fa8ba12ab4bc9c7e8a749d560fa56d0456c2653030849fe4e2967f8b837a46676b84f40cb545c93a9709438a91fc848ba48cfb270a949e032d0c23f9195264efd0de49d5691cf54f1b))
(br 99
(k 7 11 0x2ac85a32928faa90aec65161ad522144254a5d55a843d9522021b5425d035cb52246d16c1528f94651aa723223e122d9190fa6bc943ea866bc244ee82233411532512736c26028f2123e63635c8da3cbaa73d92529c24f434bc25564cc99974949192e85d1ce5b0b09994e5d4b8c13e4e70913342c6d16ad)
(br 105
(k 7 10 0x5aaac53bf45595a23c9b5a89b29c36aacad7ec645a93153856a5c4da9e3f031fe2b4a992c1c4d8a2a051b294c5538a726c8f08f53a056a22c94a5c284da8f1e55a18240bf45094e2c9025d182ad0a123ea65353d8d84795c96a9c478f293939b55709)
(k 7 11 0x11b0f93992ead13349e02848592a636b51194252e2527fa2e25e134b458a5901919cc8b8da9c7ea162d4ad849171f24bc264e2249909136c24a7112b52622167a8b8daac514a55392d40447c2445a9d6a25c4ba3c8491912f093d859859274d9cd5acf15210e9b26693a3ca287d409334649fc2c369030947a5d6a20e84a5c93884d15294b9ccff569170ad3bc243056a8b85688f369fe13270ad84c0d56cb))))
(br 67
(br 158
(br 124
(k 5 7 0xb318aaf1a687a9cab065abd1e6390943d5621287a2eab31d82a5)
(k 7 11 0x9b29c5b9662cccb1ed5e2cd2e99136305561567b18e2acc7938ab31e1f4159a1422d660da915789153956c50819286d2ce368788d9b6ca1b45389729e12813494b2033320e2ce032724f090b34091e55c3e82b50a7246a5bf42c93336c063634e0e18e55c9c9ac6e1211eb32acc787a948088b25c8da6d6e22c1b636d35389129c25c6d8bb2d5e8d))
(br 165
(br 70
(k 5 8 0x45836c6da6a710940636af05b8195e314a745adc22caf8c8971f280abe2ecb1168da1ec7)
(br 124
(k 5 7 0x4942cc3faae4f0913159c3c549429692556c6ca2a4a11ecb35c54c479855e4bace5b17)
(br 61
(k 7 12 0x28449519aea9446cff41d091122c8c24d2367fa12839754b2d1666282ce374910a424ea31cc232cd4599654a31d52fd212314b3458b34c880a954e6d14a18263a94da10128636b331d527d0733fcab65884a0e8d95d6646c3ec3d8e46447c259ead)
(br 52
(k 5 7 0x65966b51415a98aab0811b56aa70972ada646d2d5998ea910147859aaccb33d2ead)
(k 7 11 0xb516aab0faa720e59a5247a64166857e8faa11661646d5598e1b50720e87accc1a9863a84c13b8b316ccb67ab432d5e22d4e15e4bd1481ca4c7598c72cccb18e835687ec5d0f0b31b6122246d80c9d56166fd1525a9b4538b32bd32508b3549f448d33183278ca1e20e36adb2835b4ccb2622d582ab20e8b8fd8dacea657)))))
(br 124
(k 6 9 0x10742425d97170fa31c5995626cab47ad42e982a59688fcd455cb55b0f1522d4c22a4a52d453c5e5a2a55b1b)
(k 7 10 0xfd1326d11e369252724bcb5027d0919ccc799a1ead10f2b4fd918a92b6361667d10f96ad445d1f99a1eada08cb206ab43c448ad6092d59c6ea65709759956539094b56a1cc975692d4c5526920647d0fae887d755a112328c2fd2128d8c787ab66a11b608c2a523687ab4da41c7ec6c1f4ad8d95663c3d527b))))
(br 158
(br 53
(br 82
(k 6 10 0x8d9fcbba98833110915659bf66a1ecda9103491abb8b8a72cc55b5c23ea6c78dc0443d1b31cf6c122e848c71849115663b061ef9)
(k 7 12 0x1f48787384a341b5761170f46ee2ad845c6dae47d0f46d829913625d221075dca4215af1b4cacc3050243cc77c8598dabb236c14c87f2ec36a458a236d32dc0daff8ba36bb46a9c4c9172028bc6c183414c8918bc3c35e3635e2f0942aac9688d11e55d0440a83258792345c48cae29d1b1b8091746c2347353a0612b5))
(br 124
(k 5 9 0xb0c3c5864f0911f1746abc628c72ed1aa72ac43d091831755859c1c59c3d8ea5)
(br 70
(k 6 8 0x404848d780ad48490743d762375b515362b6a2c5d0f65909237016babc498af3d93625c714589b24487a0f414c48dc0576a7)
(k 7 12 0x5296a6d204599074258a18eb316663a9c5d14e6d529ec8f815d9655909a5abc578a596a12bb8b880a9c5dcb46383faccab6b880a24b553d2e362bcab0c15da9c6087b48acc3e96a9b87d4c4c9822655e4a4c759860aad0a2bc2ed32a72ad8a08f96c1c136479667f35cab93c05091021fd1e2ccc155c3d6b41))))
(br 86
(k 6 9 0x8d216973e42ac7b4bd443fc8f9692b4b6ba31e6b41117a19662168b2169796b044b893acd1e21741a490b12312f2755896c9d1f41368b30c7a18c74789759cb5f2156c524e63acc8b8cf39a3e6b01)
(br 83
(k 6 10 0x10129b310209b4fd1832d4054a7b24a405312269a2630996d4c608bb4c859a658a11641d1f2d5ad048d91b35883a1280a1eaf3d87d1ae71459094a483d0487cc48dc05768d)
(k 7 10 0x1fe8b8eec55da943fd4a504f915cfa25b1743d1a1c43da958a5351713246c243daba1127b14a8396c2daeaf12e9392587847abc978b94d202859415acb452bf5ae2d4a51fa9962aac4892902ec9cfeab03da249192b1d4a0d7a0bf423d772d4c92eb3))))))))))
(br 88
(br 90
(br 142
(k 7 10 0x10f40c529f254a071b1fe81b5c7f89bc6cff5089bc6c9b92eff4d88b1073c8e2d10f238a6c4de0e7d47aec5197648c91a0c8b4e85dc9d0b9b93349d03142a32ec68a2dfecf24e45503a993349c3f88b23d4a1fdf30f9b89baed1549ca0c0dfecb)
(br 140
(k 6 11 0x3fd465d8ff45b3c7fb0433cd72ea341654a32cd76088f25625e768322c81b2d9e9d045bfd8246d046083eb5c0fb09a5a4e1f606cf0af46b2d0214acb0819393b2132781b3d1e0becb305574d)
(br 144
(br 102
(k 6 12 0x9328438a6c839ae65a045b82ec8ba5a5f618a9472de0e585f22ec8b504508e283cdd9e8f1366b9f31b10745897418975d838a5c45b3d4246c9da36836b91541d96ff)
(br 78
(k 6 8 0x2067d24626c81a8d82d721e4250f41e962bc839fe4e41c438ff2381b2c4b820cb74b51891c0d1640d96cf)
(k 7 11 0x21e3060737057b2e4626c8b1aea360bfc40dfea0850515479f43892e47a6d76106ff1465da3d9e5050341d150e216682ff6587f16e41d179b9acaabe4204ff8399f41b6a344184fdfe836b871478136593395538bfcab27e8386767a3d1a1951b296ff1970719723304fa19e60964d124660aac48ccf68bfe833d)))
(br 132
(k 7 14 0xa2a3419e6bb44f992a74518b2c951e8db3451d2a274ab68cf4495a219a3ec950249527558d14f6374d24e12b4d92c3c1965d9af179e867b464a52425c4cd5b2ea8cab6b855c9d96811965da54668ba197332ee2e174ab93a36d1a691b197257ccdc4a8cb28e5bb3c938fa65a551e558cf060a8cfad732c66a850341)
(k 7 12 0x8db348d9f41a3378389d87d448793746c408819bc1d0fa8d344b937679238da0617665a952387d644a9021965dc1c972e865c1ccf3ed043e93a1f49d838bb93a36f90bb1272e91a55b2e1e2ac9f93f6bc6e4646c8f2bc33cbba68cf0af47b2cb28d1967d196cd7c81e51ebb0790b25f47b2c65b5c27f4d519166082de9b490cb33e4a59478c17f9f4a68cf35d2a11e2ae9acb2ca347f857946d740b368315)))))
(br 135
(br 99
(br 101
(k 7 12 0x488fb1d5044669aa0a04478af4a93b59122b712a6891915b15458573ed1c66a12274fa931254893a22d4a1faa5274cd13b90a4e7d499e468aac47895465262bd0623b49052abcb724e9f31484488ce3c95f413e9194589da8321475a28d)
(br 46
(k 7 11 0x1ecaba6c9c6085dd3caf29e8b99c543f6761675d3f682a6c641ecd129c8aa2eca344849a27b27aa79d9155741dcf4cd12e45ab683211f223c8312609e933cacc1f27949a84fa46446676b32851622a7ccccae8932cc7b4292e1f27d284af3b53855a748b68c742862a2854a535414b94742d4b5990b09325cf2bb29e939ee06285595342bc2ba2d064bd052a4542facd5725)
(br 167
(k 7 11 0x14d07ba0c9c60850be55999c5499a76a0a9b1907b5296e254a11faa7498255fa42a4c50ade821a2ab2ec2354e689ec8ba387d07b46a54a0a844a94a20cfa15e932951aa7a6cc48a9763d8ad558ab2869a0f69514220d2a7d3343d96eada0c9421d664589d0a953a352613a282fd46a0429d1a3ea4c3451aa53d85c9428b156458f657d261ed4aa74288b568d12843e9a245a0d6f1d)
(br 178
(k 7 10 0x50b34459427d0a13b88d2b506254328b28d3d87b3e87d119484f68d25d1c1a31d4ecf60fa8b50898a32849a27b46a94388cd2548d308a1255160e28d538469ec713ea4c8485da843391b48a0cfa2b4972351612ebb22da2b7)
(k 7 11 0x117152821f4a74269b2707b4ccfa459a31d09721d6646d0628295458513dc9422cfa4952a276a70a79da0c11a3eced4e7b0fa46a2d0212ebb1151fa2c93a7629cf24751a7b528adb348aa3493d34538fa45c750b08d08acd8491653871214fb3b499092165dc9441b448ca2d6e47)))))
(br 101
(br 85
(k 5 6 0xaf22e3e66e5364f0908f2d8ad3f88f57a6417d3a3e4fed1)
(k 7 12 0xaf49c52cf48c94afd0ce57b342dc673e8f96687f0ceb73287d33445a951f3724a24f7d9893149d2327b3b247559094745e3222f314842467f40ccb25ac8a58ea749394d9287f335034e8259021f54a9b24c499fc818cd40a7c8f9b86695b4109323c8b8aa334d5c9e48e8937c94a3f86722d6e4842a51668cc53a34440e3a2de2a8b5c9371214f51557c5c7d03dcc515a396e9907b506628eb451e8d))
(br 93
(br 85
(k 5 7 0x2b4be4551e2b43da34ef47077568569de9e9312e5088f25c84916775685f116974a9a25d)
(k 7 13 0x952842dd429319a6892a9707d5b9829b18208d989fcaf8b8d112652a34254ba4994aa13b8a15bc6c2b46695a47a392645c49d4d3e68e486b2ad0fa66b44ba14198a2afd47445ab42c85d909650f65d68b354212a38895ac97468916b74b91524c3e9a2b707d8a9092bcf6498a93456f650953e95e5d46a3c23cba4989327d4a2334d475421ec5d294a09169323c3dabd1a15a22d0a9322e84a94849752eb9))
(k 7 12 0x25c2050e53c6c8b93e45d2e9d04e9fa7f8b893ab50e48d2e3f54eab0ac926a3a2e7947824d1e425254c45cd053e791414093aa133892a848f2121436592a74fe4252ecd046d0b3d0858d9f4fd4189b21246c9b3395e831322e612976688daa446a2c6691655d414da5da2b7))))
(br 140
(br 75
(k 7 11 0x1ae559fa2ad5a2ccd74eb047e91a22d3a29c859824eccd092668bb787b4945cc2446a9c99aae439fe8b33b3c11733425175c8651168f5b88523484916ad498938957ec5dfebb24a539334588d22c45adc84921213494cd16a52889d5485d1fa539668b0a17e9491434d2ea9445884cec8b53a3484a6645a7526c7)
(br 85
(k 6 10 0x49a064255ecb0ff24e6208b4abf453d1684a34ad8a889a5e2764e9313a56d1d66c70952128d2b62a08b7ea5662bb059c5d3a22ca6890a2c75a0dbc5dc5d5ac1)
(br 65
(br 99
(k 7 14 0x675348a99e8d274456fa545fa8e8fd276a5c0e9a7d22630434889d94faad08b67982fd53462117150c253916cf284d7226b31155690344eba7ea9a7d2e9974729a3f48d2367d8a91b0fd4293a1fa5d3eced66931094695a0cf30697132770314f9488a9769b1b3eadc29ccb7e88b46e2a40d4b4ec9da9c9da2d9eff)
(k 7 11 0x35c3eadc599942cdfa1468d8a3a5a06939f69a8124e6ba741ae8114a8f26691a629d5784091e4ec944ec247fa2e06cb2128a9373fc7edbc7fa124ddfa7da58810ae338409f54e8b9989d424a59367d0ce23c9d29a813ea8e4e14e793043f903091fa4a91a6711e1faa57fa2cab91e28c8b4086bcedfe23ca6a0445bfe967d1163ea7606cf))
(br 80
(k 7 11 0x10940cfe424ad1fe409f4204fa9d5191511a3fcfa2e93b0345b3c1f62a14d409f59e0b67d0f24553733a952628e7f21c9315b0910aa707f24cb67d59933484a3d742e8fd528fd7fd2c4cc99d3d4a51d668514f97895d3c57d1cb64cd2f0bb47282ffa5c5516c70ad22845cfe1fe574d8cf47926ad0a54abf4c22534715a4694a3f5ff4b14a67cdd164dc5bc6c22c8ea38714996ec7262a78fda0bfcfabb)
(br 103
(k 6 9 0x2b4fd0c722a40b5d474f1761f547330b751a9c7e94b8a8a7a8aa5a9e0613a7117440bf6668b17216ead25e93d36929089b5350309)
(k 7 11 0x3fcb716e9314f2d851a5a2e2a1f429d3342676931fa4cd0a52e2a8b5288d95e7d20617e2b0915f2374b9da9c3f4ffa585b0a23ed2e2a8b3db1c26c8f8491622d26505fe26d6e22c4ac24af24ca79168bbfcf652d3718e5352a5c91c2c9725352b4f52aec6395e2be2e1237ea2a99d545b9034e94b40dfe63cc516cb))))))
(br 145
(br 85
(k 5 7 0x22a93a3681b04d111709946c555e1fc4eb4606cb)
(br 80
(k 7 9 0x51a060fa42a8e36d109d3fa7e45e4e4a6068d91b0fe534cf2922a90bfdaecd08b90a4e4cc51c9e0e4fca3253278989b1369728c8b8a94d3fc9d0cd338fe4eacc9f9fe0ced14ea8ca699a475724e91d7fa2e06cf)
(br 70
(br 101
(k 6 8 0x53c1455bbfe2a1731599a2c21d164ccd13388b0ce4c47d45d041fe8b3ea62d15bc0c49ca290f33839270fa989af338b88ba82ff2e62aaf)
(k 7 10 0x11535a2c9b04bbfcfd9f83fcfa4763e98a2e061531d1fe81a8b291523fe8a81cc636d10a38d8ff1a220c9b1ee530307fa36a32bcfb1566b5c538949fe7d2b4a71024eb45463449f93f0b627c9d153ea8d362deb3ac63fc841848533667072525c9452e4a7255ff151021f5fe3fd2a10e9d076528aa3ebfda21ad1f5cc0d16cf))
(k 7 10 0x19a8b19a13a40b35169b11545ae422c9b818fd9fb447e95a4e8a5c5c206824fc818aa2d9a5cacc66a06454cd7fb5c0b333345362873f4592b1ac3c9829b17250dfe8b8a93f1a2a31a293a6e262b21ae9d2da0c345fe5c9ac409fe4e91f5ca2e06cf))))
(br 85
(br 160
(k 7 12 0x10349c8195e4258e344424be955dcc42b4a192784895ac97456a4c5c92a22d5aff5d8950d72e9fead63a5c0859390e3fc0d962130342c4295b1363acc02a974ee8d0499dc8b46ae48487725d163f47757a542c9093b87747c8f97d16ad5d8a39e4849fc4aabd960a11751a4bcb5c9d5b0907511a56d2e2697a2d8f1519649ca4c2422c96116597fc855ac1)
(k 5 11 0x1271fabb07fa2d2545d76638fd40da25649f12a639ae5d84a5c11a56c258ef9109659174255ac1))
(br 93
(k 7 10 0x4ac9c3fe3e0be953463646e2f310a3b35a2296064247d3f52b2509912b3385852cce2e2550349e0e5b43345d32b46132907f9fa7d68c743feb65299e4760e45c8b23a22d5a66c1eca2827fc744289733d072eb353f21)
(k 7 10 0x4252e7ca8c81840cfa41d0ad15192eb7216849277c92140d278385d4b90b212973e4858a79f4d7075182dcfa1f497070f9a793b3e4972ec25064c495c250b212336430745b1c6891626cc728c336428b8382ea8c8b4946bc761619a4e8ba9731c9b16e49ccd409295344b99b592ea8c97a2e12cf)))))))
(br 82
(br 105
(br 144
(br 124
(k 6 11 0x213292ac50d0943c26d3b07b0847a65090cb4382c94730a6d1f079ba36b50a72860e49d568daec41e668494e4b4a192b1c9b8a320ec73e93720ec746e5a137074e863c1c63c267ac1)
(br 142
(k 6 9 0x2ec5dcec5dcccd116a23d961854e14381ad5a223c5ad0d7226ea1b1c81ad4bb5097463972998308f2c72e54ead15e1f4cb26c8d956a724e67a857635c174828f1fe9ba856a99)
(br 148
(k 6 10 0x2b49ea8f072642e42e8cb176da8d2b45dcb60f332068384697572d111e11a8f9e850aee5a2855b09)
(k 7 10 0x1729d2b4b51765a972638a72d4b991ddc2ee364ed8e4cd727b1039b8c12ee369f172638c73e8344b529d82b94e92d0a16098ead8489bb0465850ab4cb258ad39b1cb983cbc569824ca6631da2574639832724a53aee1e26431d379695d49cdac113e479568d9724bc8d1a58ead8485dc94209062e4daad0d736841ab44dd0e6d8486d53b04275825da660735))))
(br 151
(br 132
(k 7 11 0x94a442052a5386d4b5a25082ea855ac715a7ea7a11f5d4b64e8ab141ad4e5354229a8f2ad2746da2b507e99d434084392a3f46d358bb4d508498b535a874d68ae416a175434d0c555845deccb63cb62a16a629435914e7d8d8a48da6b1f44c56736cd632c1)
(br 138
(k 6 8 0x14e629725ad8429cc52e65231c4da36b0ad5f2a124a5383f916a71164cd744caa58b3112a40829cca31d2afd15d639f6b20fac718e8dcb5f2c1)
(k 7 11 0x5a86b68b2ca8cb53308b6394d53d821b51d5aa4f1918e0c796aa66635cc768836c656b1b17227c934cc4293152696a78d8812840ce8b29d42b908153b0632fd24a4dc53b141b4d153821eb2a760853eaaa763c6e6294867c9c970d15ca1c9196a5ca9c1a26ba88a7a9cd1aab1e3b0324a18f2526232ea31d4a60618f25126cb93925252c5136b53044bb2e5b07)))
(br 81
(k 7 10 0x87182d724ac721435d82639841f58319262948c114b7ea2cb58c8912665ad45318ebfc549294758e4ccb92d50207d206934d25a46cc73ebe5831506b1ecf92d64a495294764e2527cc8c6296a2d5a31d968c516a813062b072524a65621c850c163c56364b433c5a9ad020d2b5688831ac6392d2d5027d60d343452696cd44695a96ca64f09)
(br 74
(br 124
(k 4 6 0x11543c84a0e879318daec4dd1b969154de7ac1)
(br 172
(k 6 9 0x25a81a84d111541c4f9570f0ce53c6d761ae5d94e4fc6d824547ec6c344f70f63cc429a96aed4268863a1f2d46d8309)
(k 7 10 0x41c609771b0ab5d9822346963c3c204d146a5a50c245d98e23ca71f5025088160c6440c29d76fd8d88d4f61e2bb0f25b4b8c92d1965d86d2b48d938fd15f4d8dd9c46cf6133508d3f58e3f43d93e415d87eb1cb9408ad0691ed5ac724a84a0e53aed222128d2e44689f7e89729e96bb508ff425072e5a329)))
(br 67
(br 172
(k 6 9 0x96a4b0705c9ee0e91c542e4c17e933424f61fac518a50b053e305f31b0614f9f23e4d16384dcb50315715609155cc3c32cc51fab9408c71fa83b16621730f16b035085cc3c9fc0da31d)
(k 7 11 0x4b24eab042c9d566b26635b2c92a12689099a884b14b9346527b1159888dcd6122851b34447c26528d0b5509824b6124960ef906d9898213f09408b549da2172fd2a231e630f0b92acc1938c513ec18dc266a2e507172628912051e1572768c265216b4919662a44628490a75c8b95aa15035118a63cc42d6062e4c72d61ed18e887b1c4cb1449e1e27727849238ab05f33d))
(br 158
(br 53
(k 7 10 0x5453114e63b44309224091543d096080f653034250f689ec91a6a84a524889ab149aaee6240d0f16a10b275c94d1758f0968a345c96a2ecc5488c51725aa06a222aa731c36aee6249c48d4e5c9556396b0313116b5b5398f0f68c748790912755c3d15628ab5d90f24f0945582f9)
(k 6 11 0x4a44a5151730940915425f36104ba4e639ec9f9a9f214e5aa063b51266ae884b2cc511d6298ea79a909029a9d5663c3df33111b456b24f9f2c1))
(k 6 10 0x4c498d352906b9bc7f5587f5791b424a6c1d4f5315e639254d484ca6861af1542492c1eb27b109948891f4288faa798a3484a2af9)))))))
(br 135
(br 99
(br 124
(k 7 11 0x216628a8ad09b9765a8ea84d1aca1c10a79a8927b0879584859881748535a344b4d6ab68855b4445956a732d833d0a73463a584a1304d19ac4c3c9424ec508bbb5d1d4e584539744b91a4b4f2ad12ec118253a861321)
(br 142
(k 6 10 0x1311663595645a842eb44a8885988794c6660f351929a33d12250828576246ba8b143558a15dc945da76a7a88a4aada3132764ed4e14355975a321)
(br 172
(k 6 9 0xbb24a96aac90a5a4852d1a3315592d11731484f26910e486761ad5649531484f27b1318a89898250ccc50983093465a2b43095a1ada245542872621ad4268a564b0b)
(k 7 10 0x1831924e46cc48c92515d28c2e634b2129292555869212929ecf24c51b3d0d62857618a73151289bca89ad562cc849a2ab262908ad8cd94d212d48686ab296305319ea42793d899c65094c42e90ad14851a465312666885192d2e1735))))
(br 101
(br 144
(k 7 11 0x1ec2e4f29f0ca478c15593a25c732ecb92acf60f29d0f2b94f8af10ad146cd43296a2bcb5468b523c5a982650d64695a5a9ce6e50d3715f1755be40d6990e6d1a1917344338de8b88f2ead57213c5a9acbb4f41ac9b58d2e5d8b53451739d6e6f1d)
(k 7 10 0x811f24fb044b96e9d26a544d18eae43988ea04d15b92eab0815b9725a8a1a76b768a3c2bc97305562133d4089f52e6a057cf62eab7c8209728125ac109755cc6b2790c13466a8c88f15eab9893d494609a32d0974795731ac855cf455cb5f295))
(br 93
(br 92
(k 5 8 0x4abf45d9aa3aa127a4aab214f4f27e6ac10c14f8adac8b5276a745e3b21)
(br 85
(k 6 9 0x50c4d52e4d583131352cc843b89935982c50b7358469437ca3b2144ceea108d9a8489ae7a224a149e425652d18250cd626a7121284ee0a7312452e28446cc54e95)
(k 7 11 0x7911d9092aa1159474f22348ea6e421dc974a9944a917908afa2e770f64f92d7c9218ea9cf2242a75a9353e47ca3b2127629e6b130ba4ca554214257c5c4dadc4767a5a87b24298c75424843c92b3146a9c9213da795f1703ca84ba45d827712a12a5d304c612a90cb4f61f31311b21378732be2ea7050c75354962622e8d90adccb1b)))
(k 7 12 0xb91f29d35cf5132a685a6a8e89d7c9e445c3ca9c8798aac1168f23ab910a5ac6c4baada212e9f156f9609312323451a30617350c19a95b2ae62f91566891a2acd18e8d130460aadf33d0b9858a17c8971cd0b12e9b22c8e8ba4752d36aada35943855916a5d4496a2a9a9357cb045c89691b354763612f354b556d189835a6cb927c9e93650be445aca1f45d4f91a1165d156998eb4642b7))))
(br 140
(br 142
(k 6 9 0x639772d29f031762a29763ccc81a4e2ec5452ec799d9c49d9e49d96267011519292b4ed4e25d16292a755bf58f2f0a753d8e285765245dd45fb13)
(br 166
(br 151
(k 7 10 0x8d902c116a25e964ec4ba6e4ecf08f84a4ecb22a304a17e87e8959bcab8aa2e9e284972ac8d8812546d8ac042055650bf54e0a980cb452e0250c564a22aa122a0ba28a84e6284daab0fa4ed633996365a5e12c7)
(br 165
(k 7 12 0x609fcbb102b50a72ecde3f4d62e83594e8736aac0b751a059e830bb31d2a4b5091965da552e5a8cb12f5f12e459b4f24045ba0445b2d06691822bc35a5d964943ca9d8e14f1b12e50c9d175d9ec8485aa2e84d85022ed4232c9baee028d0b72e4b56783695e7926250a55760a13695f25639092d435e6e9a9446ba05830b)
(k 6 11 0x57a021273d9293391d375092e55aec4ee06938409428d8d91512f0985b1c308cf26ebb26ec78085ab3c84b1d021e47d2542690b3ea0582a3)))
(br 148
(k 7 12 0x53e2a244a142845c54a7c6c5d95f33b6a3454881c95222072540a741ccab16649d034cd156bb1c8f48897a9e99b1d42ad0a163976156b3176a1898bb9982855abb8bcb424425cf6a15d98e5442cd222cd6740d254f518ab083b0aa2b29a425d9663897285767b0cb48847d85022ed428da5892b1e5efd)
(k 7 11 0x99d8448596639215da1431e660a2c18da1220c99906852966d90ab463a069991384881a96cf0af2988325d16cb21292a66c7908a729635e6697196485ae8360a74a3a9689850b1c63b06662bcbb15e36b1c1b4a2c1849313043d93f2181d7415ecb0a13992ec7226bbb0839956bb142c712e5d8a163b3d5a03fd966be26967b0a1a5c2c9f1561974b4bcbd832d))))
(br 145
(br 101
(k 7 12 0x3fc2ddff1522a5483ea1d6b3302b27bb3ccd7221c9ebe4276427e9f34b297278b84e9733317294c9e0e121404c1a5aac2971729aaccce02b98aa5c41cfd409072b28ec040c63dd6e0f214e8b57f9270f98bc8421a8f1555abc2dd165591d23b01117215a890cdc5255935ae498a4268ca52f03)
(br 103
(k 7 10 0x11613b1d4da5c4d8d146a8c5183fda28d45c0cb31fe50b042860620315085809a30311a8ea85164ccd12669b2027e9212571d8186d2028d3f490c762a8b4bae4276421fe5cc0440ca3958b9358b927eff45c863ab5)
(k 7 12 0xf927b1b3f94657c5c3f91657a9c558b512d68a5c459468a9a28d25a2ae2af9a58305469b0d1349828b0d1468f93452e202d109d7cb05466b9f83044dcfe3ea311d235161f49f60c860628c4589e1cc8b43a9c4590151890a5a9ec048ea7aff6889f3e5826b8dadc8188daad4625d03202a35a80f3031431b539fc3d956af0f9309a22650125a8db4556a36288089f81cdc4d8b551bfc5ac6d82d7)))
(br 150
(br 85
(br 93
(k 7 11 0x5928c25d831328645e3f2113228e0260b14638ee11b17908a5c5e26a10ff8d8a18b88fbe67a46d1f908948f646d2d1f23e91304a189a9c2f8d6509212862e2b2a3a9b2526317298772869722685b1d1645d3224280c7ca69f3312854e95)
(br 99
(br 104
(k 6 9 0x1534d4744ba5693c249486b97a3b1312a28e95d65133989528c6b44c3b92a495134493c899ce96124438d64492b4d495530b)
(k 7 10 0x226979138e9f31511d8982ec547385d7497a4e4ac80cbe2a53ca7c9c2e92b158d8b32b49792facb042ea8626a70cb14481286161ed2f0a980942565030ba68a5a5f0b7cc9489a164852b1430b26b13ae8a1a5448513a1ab497b2d2e0a1a39470b0a1af881404a13698b2f253138a9292c2609434d3e64f09))
(k 7 12 0x85952b7a2422685d2ca9449ad464badc29d273f88744ca7c04d145913227174255e13284c04a68a69cc1646985d2d6ed151b1444ca32bea644c62a8e162368712e6b28df2c110e25f1545c97c9d2e4249ec9c3e6971742d5ecb)))
(br 75
(br 99
(br 101
(k 5 7 0x1532f344266c197c547ca3a1a2609ae5f071f20d6c197c244098224aa93065f0b)
(br 57
(k 6 11 0x1fcad29c8aa1268a343584ee1292ab460a9cf6226c145cbc0d715a5a76f907b22d5a539a31d20260942404c12855b0b)
(k 7 10 0x42cd114e3e64abb0539a313258be2dca68b15a9294e689ec44e5e4569a226d1426524bc84cedf20fac1146ad8584bca356ccc99a7695a26a73463a24a53aec60a4a539a27b0f2306268bbd91c4898242c84a4a7b08ec84fabb1828b56885b05ae2447ca3a809827d23cd753885a3a7ca2c44e3a7caed425d)))
(k 7 11 0x10b4e9fec12164250b9b9fe5351d040d65430b23aff5ab3c3e50b4d88d16b1d22651c2d9e22c8fa269b14b949ada2b725e8584be0e8ba17594753a4742dd02979f30911d3e667172670b9b842d5e5bc249091f1734652cb04ad66164863a1225d26c4c8baa7242cb2167e8794c883c854b2168ec4cbaa194898d34908a18bca450c75febb))
(br 90
(k 7 11 0x85a12d117634a368384f8588123e134b0ff6b9371cc8aa168f679972f1a245ce68a976177534be26284659ae50b044593707d9badd46292b78db4617591371531b519ae1fe9ba2c3fe4280880a173768a8d9e242af6582866e7fc85771d14b518a5c6c4da8d826594b2768bc8576f9)
(k 7 11 0x8b1fe27c9b22e36c11fecf116b309090ec139adc52cff60abc07f29e96b39388d87fa5acc2273f51d4f37894c2c8d1822ebe6968b8a820f4b97a2c305170b39b1c8d90b63839c2e6e2648d9357f9ec60929264c73fc2c63be42bc39a9c772e839abca71fd321ccff3da569645d0723a8bc6c2e91b3711d45e3622f1d2366e7311d83b1c52e2eff9088eb1c378ad266972914e8b9218e83f92b4f94bfe26bb))))
(br 155
(br 90
(k 7 10 0x1036b9771b22e13665b0432e4e8bb469b0925e46e1608f2eb46121af0b1771b0a368c242dcd768c0eb27cc948086797701938d10a35dc06371d12f1729f819f22ec65bfcab3e455a642859e3fdae25c8b65835ae4a15d9763b21)
(br 85
(br 132
(k 6 9 0x42c2e90b27c0c9711aa30279ac27c2e064f45ca7b2f3e50b4bb2c06d81a864a1122e9ae36142ad4f456a364293b1c938ad1fa9eb14d2122ad8591749d294851abb)
(k 7 9 0x62996609515dc5c4063b271a2808b932c7c942c111a8e9febb8bc849085d997214c827617290ba60c85a20ad3c942bb07927616c7068d4616cb92c0c98a3a10b27adc2863abb4c854b5c284ee1acfebb8b8952846b90b50b1e4a11d23546b720285b1da31b))
(k 6 10 0x304849161172160b3c39921819214badc474fd3392f484ba42d0921642c6c7ec748ea124760f2145b1c1fe16494a691a3fd3f3126692881dd4ba4ca127eca52a2128d2668bc7642bb)))
(k 6 9 0x32ccf19e6bdb55d97c8454c4be42cf3453b2521649c40983151022dccb286ab68c96134d055b2e422a655b2e4af9)))))))
(br 76
(br 105
(br 90
(br 142
(k 7 10 0x8f1074092f7ca8441ccf208cf28d43410da6794626c8a99e83a3cd79ec042bc87388873590733c11e6f435691b2ad36404ff4549bbe4cf41d1e0879fab6ff0fe0baf94f8514394667cdd4227650c8daf21)
(k 7 12 0x10f42433d5a284bb210ba96a0421e1e14b39937270ba468da878a887678bb09090f4736a6e0e8f10f6090f918479b44f84d9b51f278a9236baac96a3e11f07224a190846a3c23e0e43a2c56a862aff08f909150878ac043594747c851a1366b0399766e8da849792f4868e8f9693af9))
(br 96
(k 7 11 0x8aa5a35c96896c9e121d62a7d51a048aa421372d0753ec5546ff27a3f58aab146315562ad1b4f92f236a727cbb96887a9ca1254da3fc5393f1b7e8909dc4058a6ba8c5f6062fb038d86b87a9d3b3521e1f62a518919027d9b85095528cfb2d8d86d5593d21f351af2106b1f5a26bcb53af9)
(br 93
(k 7 12 0x4247cc6c2b6827cc5446d4e29c8f0f9539fe6b468fa20e7ca9d8b3d053c3d0341da250836b44a17f883c751b12d508a18ebfcfa29c97236879ff3f127505fe94c54478a123e5225c8f08da09fdff0726e11f079491d505fecf56c842827b4795e4f9f22825093f276783fd1b368f73128315236f933cce0a15799f2914225aa1a0bfc24c732be8251d599488d08f417fa3e0e20f294d455a249ebe54e95)
(k 7 11 0x951fe83a1e9d115a0a6a42483a2b41978d74a8558ff1e6aa470974983fd05fe7d0ab84a06d790ab427e5e21d524a44f60680c6c40a52286371513d5049eca4d7072124ae2a8d90f45484cec84a2b2b9ebe54e1a2891a2f910ad70ae938f95387ec6d096bcbc819fa87893b5cf62062a47487a2b3d7c9e55613a8dbe4329fea90ee1fe44901919f2776baad46c5))))
(br 90
(br 142
(br 144
(k 6 9 0x43c4988b5bc1cab27e7c9671b0be41c4dcfd1e4dc3fcfd5b50bfc87a4e097ad9f30f0d643c1e6e2bc8707f9fa3cd77fb2c2ce462ec518509e48f5d8d745c066e32c47942bb1376ba2dfecf)
(k 7 11 0x21c81b5cb310343b2c7f8da4089bb3c44e36bb7ca8449d0f40e922dcda32d0235ccf41d0f9b862a055620e4090432d0289285ff412369993f6788f32c55a36b319ed79e8b31fe5265acb33e5e35cb31424d966bb33d4701))
(br 124
(k 7 11 0x39ab440b348dce425e2ecafa5c051a0bb93a5e49d2f55d055a2059b15033e5e33e97015055a4ec94508bb2bd1e23ccf0af5595547b2d1a0f2505568daec1ce6ecf568970b3a5b3d3a33ccb46c8d865cbc8ad1ec28f66c8421d422ac5790f1b275660812dd475321285cdd9e2433715eab28280a428f658a396f4b157215d847c8465a059b2d)
(br 127
(k 7 10 0x19f270cf8f860b5ccb2ee2e33c8faee272d19633dae33d1e1165da5d0733d5a33c6691a8f27ad744867ab45d99ecd50c846688b6788f1fc4fd1f0308f66abc2391e8b6585684719d2b1f2423692a2551a8f3149685d66a857715)
(br 85
(k 6 8 0x48d152cc8a839c3e5a43c2e95a97848909b49557b2c4b847a562abb025d665d9e84bacc62ade5ac1)
(k 7 12 0x599742bd662bd972d0af28d121426ba8d9ecd19643d1f44d762dccb2ed2e12a36aec184dacb8a84a94724cb736aee0e21e81b2c3caed661030915a3699a46c5481c7c5dc4d9e24a2562acb10b57acc24ecb8189539b3c59913334da4aaeea68f10f40d9a21684b34c16b93f18287a0f21097668c51767b0965893c259e24f090a1668cf4ac948488d8399e143072ec857737)))))
(br 85
(br 93
(k 7 13 0x6d0daa10af12d5b95e45c4ca35089ac6c5bcb4538f604f9ac6d2d44cc422e87cb5135b9fe9712d5bbe5a28d25a1f3410aa45cc42eb0460a36968f2d19e91718249e8296a7c46d2d44add46504969f2d125ac189b149aa828a9f21f3351432d25a4549745d06263e52722e42ad05f9a9fe1419397c45d27a0c54f94792d115238bf413e55e1ec1e509a08f9969cd4e95)
(br 101
(k 7 11 0x60c544e87956c243f896c76022827927a4065e4acb4c18a896cd41fd5b4184c9c49d094e845d236ba76424aabc6089089e35a74c1125949e6462b50927ac1a0c0c629823453a2b462cf460a62918d130531a5cd49a91722e4bc8e7af93c84ba4eb309f4753a1a273469ae422bd2b0f)
(k 7 11 0xa940c48d531b22c1ad1396a5c2065513d124ba8c4e8d1504a0be516344f92ae08927cb5a25f518791172de1e5b28e5ba2d661e5092623450191c6c8b282848fd4b47f9ec8d8939397e6246c4ea3617e5b019189d425f2a36bb143e42ed067a1cd3a26a968fda0a8d8a5042156e5b0279a6268b11349c5f4ea5d66c1)))
(br 135
(br 93
(br 141
(k 6 9 0xa712a66a7c4a99aa127e8d05ba35a216ed1899572cd3f057c5ca72dd1b5b90c749694f9886f2273553866a356ef9)
(k 7 13 0x2823c91b312428ec1c474f2137215b9949f8cd2366227e96c863a27f212629fb3495a084b5429512d45490cd4a1be4f250ab4344689ec6d25ca3926f913f353c86887b4a8db4150b34284da6886f152378bb4726290addf244c7b2bd3f4b66a8db09254dcb71491b53525682b30b31426d09695a0c548ba4e234794b68e4b4a725a579a896a2e79334de44ccd5bbe6a68f))
(k 7 12 0x915051321c4c66a7c845a3e827915e4b4b621ca78d852d0b9aa5d3ac111622c8d9e859a6a7cc6e260f98da143e6367325c46d0a9b12e46d1a8b6893507d2dcb41f48b43937371164f50a50c6c90a269d60868a3647a347c848cf93992f414091e244f98da0d9ab7025682a3b355e5984b91acd5b84f92eb32bc46add1d4e848a8211c7d90ab43984ea5c398d68d9084b4e68d0e69766ade6ecb))
(br 80
(br 155
(br 93
(k 7 13 0xad4b6173501760f4127f1d103424ba9f26ac19391d1fead6785d46c847e88916f07304fa46860a0e730766568a8c259353fc8f27c8e2da4d65b0b0fa7ed043fd3593a7cbe3fc7f8e69f60896c1c4d65b0b67a543692e42d9e27d5783883a7dfe4244fc0d0b3fe6a45d0920684cc4479ff3f212859fe9733e82cd)
(k 5 10 0x3e88bd05fac133c30606296874b88dc748ebf419f3f46e3a25ad18594b7c9f481a3546b7))
(br 145
(k 5 7 0x2cc4fd46578a381adc519826795e30460a5caf23a46a8d6eff18a6096614f8e90346a8d6f1b)
(k 7 12 0x28c8db04cf1292530b66abc9a8a367acc0ff3eb3cc14b825eb685a97293fc60c6c6888ac523546b711741d2a20e346267d22e8386d25e2645d1341ce75b2425190766897899fc8595983a262271709facc1cb633e9695948f929e9314e8bd65350da60ade3633466a7c668cd9a917506425049f53c6b369fcc114e2f91345c35a27072d9311ad730f713239072264767a55febb)))
(br 75
(br 150
(k 7 12 0x10b14e6bb04504a596d0b0e28b66844e527d20e89b35a2b7296859f2b310b4753a242ad22e85ade6e45c4795b3e9aeaf2cc4882bd268245d0790ab4d194b2c090a27431f4b3568899f5a25794883c842825db0c4cd126a7ca8268b351e07d1168f9099a13b299168f89ab5febb)
(k 6 7 0x7d275aec1039d05163053f1170368adc45a967ca82506deb316e5693f2ccad22a66abe5247493a3b0716e8e8ad94c0d3acb))
(k 6 10 0x8b10328d4ec50ad8fe4a83ed059aff65abc314d1948c54e86b7f8d11a26bcfd460ff66b2d5e28ccb23e5698a8b11666d044f4cd2431d7fa52d1818a318a4db344f4d62b6f95187fca4f966b4636b7)))))))
(br 124
(br 85
(br 70
(br 91
(k 6 8 0xc53441c55b2113a346364d6129e8a72d6426b0c53461e8d8c52d5090a11c58b172121c61ed1a5a1c508b522b174258a1cd391c5a2a3)
(k 7 12 0x2b4a1142bb3146998e44d76a70909c4ad6390f44d275dc24399ae638a35da7221e89b1c2561ebb38b4414f151470122e2bcd38ab5d8a25c0f2c5a5abc1ae421e602b5345972314e1dca70539e64ed76282552157c5d96424a714638b458e8114e1dca7115425a649cf2069a125f93b4546d76299612a5a91368c9c90a5a1ce83175d8c51428b25e89a9c51a1689b458e93))
(br 86
(br 93
(k 6 11 0x10f2421cd4f3c92b3522a2a71387812e87170961424b4d4b7a5c4c25c7e4228c792436b0775192a93051404f24acd64f4122e9382f8e6779091f50d2a49c37c7d472d)
(k 7 9 0x4dd272829a94189c3c84a8c2263cd2d2e1bc9a879379fe4ec1077848954861ecb08b979099b90b25e49e430910e90c3c5392149e83139a852e168710922e83135b856e12426173712189a1e93d048d8974565e9391510f0ba5cb4dec7))
(br 78
(k 7 10 0x4dc8ba272393a1e23b1b43da6c504bc9cd629c9789890a7a4f5a30f69b04494a70bed18d89ec9c9391337848929a32d85a262270927a4d5398991348a9c1ae7a4d62643b461ec710f31cd646c62d2d0f4394b23a9c8a79ac3e2631546b7)
(br 54
(k 7 10 0x46cd317663a8484a4229ccb9e887a6b045da5454893a2b2f060c9e6a9cc4d4234c28a82871358791793a2a79a68a0a267ac512a4788712d53b0414ba6c9d028f69887b4caf12369a1c25a5d9623b134856eb5)
(k 7 10 0x8b45ca72543459611e38c5c68cd4935d868a1c49d82659e468a556b2d2368b916698bb21ec75091722653a2e4dca168c6c69c54688a7346270f62865a1446cd3428f30121e93869518f2d124e272a36890f658a769a056b1d)))))
(br 91
(br 90
(br 141
(k 6 10 0x346b7398ec4c404a19c89b60a1c2265a0639ca844766f016289d25a7d609254e49ba731d2929ca960fb494e54b398895dcb5a2a32a24e602568a29853611a3e8835187d4dcb5a2cd)
(k 7 12 0xa918a9d21611ecb90a2623c8166835a1624b0b44d9e8322e84a2acba5a5c91923a58c18983e91ecb908890c28f1968166abc4d83eb465a4ad231a34b0a5b465a42e1337398a10871cc418d6cd22e85d2e5ad1409374fd3952d3aa3242969212434b19b2d47aec236423053a2ec26d9b2da989b3054b33446c866f0f))
(br 135
(k 7 12 0xe653a34c113660a74236c7509822855a4e89d26d5b9e8c53445093ac1a5a1c3e91a15b3eb1d4205d509dc8d9470d2add058e8d5693a1f49d60c8446846aeea64e88b176d117645c858e0a7a84d18ece4539a260cd6371301ccd3415695213668cb468c6d222453d4b8811769f27498a828bb2c9b1965d8e64db451acd)
(br 80
(k 7 11 0x9731c4dd8e275831b15e638c18dd2c6095e8d835d2d1b6385d5dc851313f8d9291831b236c7152346361a35b408adc1d8e8d2729f90945e969d968d145c83a2f210c18b829a5d39a347d215a31b05d85c266ea3)
(k 7 10 0x13656c543468b13136629a2a30c54593633596af131405464551726d9a1464db35a31b15a6589d60856a2ecd3062a32cc113f4da7433e9618e8d33e42ad12383a1623f150fa56c2e820e2ad849a2177630d6479674b8bb365a97))))
(br 103
(br 90
(br 64
(k 7 12 0x49d467d12e44d2751a3449d4659b34336664550720e43c2d46257094550b4b92b93cb451a3e143091470790839cee4f3716624b0711e13b252a32da98668fb7da0907a6c9c5991e17542495153ea1d461a27d2848f1278aa264de168332d2f4b14e2972784853cae2ad3)
(k 7 11 0x4691c6b13e34d267d19628546143094752628c4aa7c65a4ce73713734d2634d0e54c22c979987328e4f371474b0c221d42d32e88a984afaaa186c32124e52e5a21e7e69c048ea12d146a3c2e8a5975a23463a22d4b9092149c14287519674b8489789868c94438a12ecb6169d))
(k 6 10 0x4a93ac11099b9099493b2eca1c2d8ead09d29693a054628c5d6085692b295d853e971514693a965dc1c5985f5190f0b638a309c9d442d0e5d51b066ea104aa3e0e274539430914e2052a3ec5582d3))
(br 105
(k 7 12 0x9388d2862a46d330fa45aa445a9d0e51b14455022852d8d90f4eb0429a8f4a868a561e1425351e958daec48424e6e40c9e124bc9192b26e5e2ee4f458a9218785862b2f1029518a5087d49d028711e40a8c272a7344fa6292d4e54d50843a3c49e9aa12d8765d97636b5)
(k 7 12 0x9d204a148c21d42c526e4093a50b0484a1660942204a3137270918ba40cb58248ca4a5a8166c6d6a12712f3d6099a9d1822d59b1b87acc2055e03eccc19a7d99c8d5e814ba1ecb09a8baaca55424b41746f998793352d93a3c23c8d3788f254a12ec6d6a284b5234468a12d48d4a8b522e8d66c6e1ebb)))))
(br 70
(br 160
(br 91
(br 102
(k 6 8 0x1724b89b27ec5518812e55e26e07231963991e425722e55e212b94dc3c32d0222a6115e8162851a05121124bcb5a2b5)
(br 81
(k 6 9 0x3e92b6ba044b50222556d11fe5586b19c6f40913226fd25b071372067f03689072122b70790cdc5591519f4b20ebb96c4c42c6b2f8849ad124b59f2b63a8442c68c1e965da7241e121162ac5)
(br 144
(k 6 8 0xbacb10347887175fe22c5d55b4429d0a0ce9710a8b68ae4578839cc85638850e65797576a1116578309cc8b638771cd7619ec7438bb4fcaf22c11e691cd76310ff23d76639849ead)
(k 7 10 0x22a4252d5aaecc712d6887329cab62915144d15cc3c0af55b144bb461e1155ca2d098193f43c42e5ac71969710b62836b155665abc24572628a4a0e515690f68a2e968704d956d13988aae53f4589b3452e11541c2c8b22aab578ad0d6a11429315a8b22a4589768aad8e25a4b4b21851e47c8f2eab487956c522a94a5a9aa843f45d96b457713))))
(br 103
(br 90
(k 7 11 0x14712e51c8c4a9a241d099ba4c0b3010cd80a8e610b2d13784a9967317c44d2b3b335268f04bc04de27ca79189519a8994483a26d149ae4478d64a8b966885a54cd4b88b5383e8d685d9c6ba2c359aecd51a0428cb628c3e9469507390ab4688611cd2a8f5d99628ca5a9d16ff)
(k 7 11 0xcd0de485fe1252a23c33bfcc751884cdcff66a841e4954b88f08f5192a9314689a426f05951a2625a6f9092aff5d85b1ecbb4d43ea5a28d426f119484f65dbfd8ead126808ce0f635b1c975386b1028f8486b459030cd3593665a5c9f8a781a2e462ec2150e19d2a66a2d4241d01243092424aab40929545a844588535a9da6b9))
(br 85
(br 104
(k 6 10 0x3d92f2d23a6990b968b581d3496a9a3fd2e32c62a8e47392028988fa3b758193d5d61e9088b21e8eb4e7217d0f31cbb9697487a260bb0f45c4bc4d76fd)
(br 90
(k 6 12 0x34ab44e4da4482924a95a5f93a5f1505f9393d2b62a96c8cf301022c6d258bb15a382be4e8b94f1525d26113217f83c95ecb10e358f2d3919441a46b538976582246b69c55ae81)
(k 7 12 0x9712225d154594e49d032271510b4bc49c4e2a8b1152ea9d42c7051224499fe97348974882b7212b7132eabd42bb12e50c8f5790953423d2629dff150ba499fe3fd4e5790f848933fd16975d89712380a1e10a6b1b62aa712e10327a6a2b0969ae41dd2d5d8bb43ca6c9c0a74b3c93d2e94715578c70f2bb21ed3538bb42d132470f2969785d5091340c55160ba42cc450c5612c5)))
(br 93
(k 7 11 0xcd19a931425d19a4a895314a18a8a1839cc43d9a28ca114d54e1ecd448cd19aa116a66943278a87d24e9d94287a4e0e8f05ac552a4549712e6f6688ab3672243072eae4344a33f53d1a62ec84cd448368cd28ad490a84d38a850a54a3143218386899a950d62eae52eff)
(k 6 9 0x1ff151ff2366ad4459463355ec510e5190111648536ff1677f8ff45c556ad3043e46810fa44bfd9a246611165792169bfd5a10f6699cba99a0de689acf2970a6af24287a062426b8a90366a2d72cb)))))
(br 148
(br 104
(k 7 10 0x19a28d9ebb0bb40e4241d46b705d13a978194d16e9784aac10744d42cf5d8975585db3c4fd46485135dc1c4ee0e89a5d6f2d081b3d724fc908a966c6c2a53f438a2cfd4626d9b035bc8c0ee6b98f1b18e4387b32c5d98847bfd2e91c0c2ea9a4bc2556d3)
(br 132
(k 6 9 0x81adc5c96e5db3c2e52eab0ad6389120e67c85766698a31c90956bb1462ad76b7176cf50cb4558955d8c7242cf5693122a9f62822d21a1a5c489029092150b3d72d3)
(br 139
(k 6 9 0x14b55b144b89755899c8c9ea9690aad5ecb2a6ada9e4b9339ba324847ec645698a50cb556bb04bcb5762bc585212855f1519697a5866c8e36b7)
(br 153
(k 6 9 0x1233148c8cd48646cb1198aa0e4baecd312d08f3db4d8e245213341ff2d5192a1ff2d66a857625e4a99a8125e66a44aa90769c8463976214cd2551669a8572cf)
(k 7 14 0x1278a92ebb206a5972cf052d16b96788b28caf62c8c52c974552333e0683b4c1af155687e89f2ae2a791ad72628cb156c51524f956b94082eccf358d37eae448cd3a1ab467b5c69b152233454b2c9531662334d331c8999abb19a5db3d422b428d6e334cb57c8c28d6e25576a13e88aa0e89a84143156391552d135d8a5b1d9f1919f2319e83b4d4f4f)))))
(br 142
(br 144
(k 7 10 0x81a631b2aaabab6ff10f5cb2c226360e22ec3d720d22845dadcddfebb15e26eb9285762ecc75389712750da71514e65c8d6a24c2ee6eff1972312e919c4ada465d68aac43c50cdd7643d4e15a6115a69136479c48926e7fb2d6a48d1b10f2eca68193f4e45f1b6b6390e26968adc176ff56869942ff5c8555a6b9538b72e5a222c68a0337137498d332c8b14e6b91ae414e519c45d996adaabfd6acf)
(br 104
(k 7 10 0x13719e55cbc938bb2de373d20616f238d85b9573d878ff1a7030a35ac6d2da6869ae5fb4904b546bb2e85d96ea37ecc4157371675a96f237f834d57230e63692eb787834dfeb50b3ac7237faae5e0ab2eb1c63956b748c13655a2426eb6559b4975bc3e2633cab2ec55b1c83cdcd31565ac8c8391b54e2642d079b91b91add4739)
(br 128
(k 6 7 0x2dd370979baec5ab3c49d56206ab1565d6585a916b967cbc48cd35c8678cf14eab699c4659ae25ccf5c94323cd769a156b3d)
(k 7 10 0x156c511742ae455a72b50ab628d35c8cb5acbc22cab8798f1328c2dd8a33d7220ec5246b92a54e29ecf8c8b3ab419ea735ae429e46c5a4a4455853b4d724dd8e1a74f5181765d87a9e26146bb31c93a0699b3e32a118e5b80fa53dc58ea35082dca75d98ea354881c8c87cf455cbd8b31))))
(br 103
(k 6 10 0xcd2264d90966a8429c8cc253a11368a8cbb40c5da070950adc4b6329094e35c2ee4280a3c96b1e12ad09740453c0e4614f0324285ccc52d2e819135dc26324848094290c25a6b9)
(br 91
(k 7 11 0x29c84a848494f3121e4bb4431d4222480a072362842697171131b2032368a8c9194e4b62e4fe121472325da3132124246591b62cc61e2e4c5346473d12e2b5768494e285a3211214c490a630912ed187890c5c878ff8db4646cd)
(br 85
(k 7 12 0x43d3148c3692e202d3629192630f44d8e46c98c3d2144d76a724e13a39c3c9693a9727aa5a42af6581b4af90a24405215ca5c90cc57717101a68814b98a5353115a97638512847b172975dc2413c7311639bf5a6212a320287a12d36287f8a6c9e1285a2687a243fe36879ed8e0e6c50e6899fe7b5d91343cbb2127eae52ed1)
(k 6 11 0x1211a6c501ff239ea424bc5d9643c7fc8d9aaf0cd40e4643d1912187c5cd14bae46685099aff24287ae5123448cae52ebb)))))))
(br 142
(br 64
(br 91
(k 7 11 0x89b145c8af2268b6292327ab34eaac22d175c93a970973e8a74ea422bc972160d1ada2b0f35956c78981ac4b6830b3eb1c4dd124bb4546a122a42ccb46cc256e422bd0f46c8d92ed18984e91655c3d0346c87a0643d2ed10ab87a06cb9e87d41c9727f030e69c93f81c6d46b5)
(k 7 12 0x2e450822e2a8769b1485a3612ed16b8c535c93a84a711627b01286371569ad4166a1638458974bd4ed35c84e5a2c712527a9ca9d8eb34e8fd214639ae454b3438fd10f15a0a2c49d2d43e9a43d6643d418ac5c34e4622cc725e9eb4e2a1949d59a9c22c9d4484eb4e46d162897a148aa0693a725d080cde3693b5c8195e10fadc84874bb2c6b89ec050f538b91272725e9ea42a714ed78ab4d6aab))
(br 58
(br 85
(k 7 12 0x63976ad1669d1661a7015693a31d4231c91912c514631e2622aadb1cbb90ab41e61e5197669ae6826f04dd531b49d0f629964652d504a125b1315b215dc5c24280b1cbb56898a82892cd8a27290c8d152cd728b2463d8919ed522267322c31dfa794493ad1)
(k 7 12 0x8756b2c15954a1c1edfea369b142065d2154251aecb9121568a354889a42ad27489b452e12585a3681b1c81b4456d2b6386140d762ee2e68c8446d268597645c63d0446e1ed1ada331313731e4a1772d23690cde2e26abb2e4c748682a350adc9096631c3fe824860663881a74c751adc89a42bb508998ff31e82970bb7f93a4dd4163a8448456656a363b4d5a1bc978ad90b4d72cf))
(br 85
(k 7 13 0xcb2cc26ea0c5ca722e4222cd380ae41472d2628b0fe639765191741045bf6822eca396b45121668b34552c50b326a4e642a763845953311670162a7425b432b659cd6a228d2f80837a8c4558e4552d5dc4e824ad3717717282a790ab42ed2e44e8221e9711669c5434d966bc8cb39094d25c90c8da2b5)
(br 91
(k 6 9 0x226a90c789a42ad051cb5a22265554190a2d720bba0c4ca0a5b215690122f214ea5c87a3625a9f8daffa085da1f3712b81a7e12e7d4dd76ff46e424844dd3f90bfc26ea344c6da2b5)
(k 7 10 0x275965d89d5ca5c4bc7fa8d8ad30b9a087fa2ad31fe5caee4225d0768ad42744eb4d7212d808c728c63c4e822752d90a5c29e42d35686d484d108b27d729bc8c5994110a34d5b21345724866e9314625ca728e821965935e4268bfd6acf)))))
(br 64
(br 154
(br 85
(k 7 11 0x25b4d18ea10849a229d0b4d2e84b92f53b4cda1a6d122e84a15fab91093458e918849273d90997a16c759a7450a7a2854136881a729793f234e92f22e346174b2731396b145389b13daaa26a73698a25a8cc5c44e5a8ca9c6596709109aa89f23e62cbd0b96b453ac1)
(k 7 10 0xd318a43d2366abc48d9a21ecd4bae48792e6b868a74c52544aa8da6c124e24f0945d2e4051b40e463049d8c81e52ac1314b18792864a8490b46e2ecd87acc3049d21e858b9a0b352e2149d28285a8d42b70b34e829e5a7e897a9d3ac12823f52a66ae52e2146d4b481a128596e9d21242d0342566cd5081ae0684a9c29cba3691f7eae5a6cf))
(br 85
(k 6 9 0xcb2cca10a72e8da7e8a70f636c24fd69ae47e88497484bf57225da2951a29188cb1d669d2164b43d93f235388b2be2e2bd0b44c1b69a2ec54fda086d275a2c5)
(k 7 11 0x33466ae52ecb096a32cb4b89384ba2e5d96b3542b311562b4c213274548513b03103a0a4a27ca31ec8584851a074191b354229c953344248b66a847ea123f54e5092ad35cb3c32cb925a54972cd1669d4b82bc973ec2c4fc8448d4b4e835a16c725e5b1301769a41d5556e5a7d85a8d42b7)))
(br 85
(k 7 13 0xfd2b462825e9651569fa7905156b4c17713568c72ed432d0af7e8b34e8715688ab1d432506b9c55a628919418aab5728b12714254cb454bf58a25c2e4974aabd962849518b2d0a14abf496a2a4bab5771706d29b2d3f542262cb4e84865a710c78a966a156c243692a4c53ad1)
(k 6 10 0x4b566282ad26268a75960d17fa5576971663f47ecdd2d10912e9bc5e5b5948576a118a1a2955db4c1f51727465aa430ab466b452e4b54b3442ed3f2115b96a331318e2c87d54a8d42b7))))))))))
(br 126
(br 100
(br 98
(br 137
(k 7 12 0x22cf91417c8a8a22a0cfd16ab236111505257cc6ce646c88a8289236f945adc4795608549d225499e36514429531b45acc88848e7a93a449ca849ca4e54c46ca1f73f14a44aac7d9ec47acea64e527166a9a0884a832b49492aa5272563d8894588b55ce5f2af081578414887b0ab45922a7528a110250abca57c8671f3170f9938ab8babca09257cadd12bb)
(br 151
(k 6 10 0x8b0f71b0898d8a49531b45aac10ef9849096b8f912950a954ed30919387f22e12b311b529fe08b2454f4f4f4772cc50be612bb)
(br 67
(k 7 11 0x55d0493c8c93bed5e2bca53e5a71724e7cc24539564256642541204f9398489b481282f993824461b0a82b354c6c5384a54149636d70da495f3095590f22cf95b848c9d0922d674b10f22d6e539410818db5d09558a090949e7e6d0faa09277da24489ed5e2cb092725064eaf598914454a21e8ba4eaf2942762e93c25f33d)
(k 7 10 0x5bbfc5b82ba45670908b5b8d3202a0c6d09558a553b5c2ddfe2ccf984869a3684aaca76b840a1e849cca0c9d5e0f6915288daec2456629ccb2cc48aed4b0916e11248a9576ff13a46d4e2362162ed355b5cd73d))))
(br 146
(br 102
(br 89
(k 7 10 0x9112e488a194a6a06548c6eca5711e24494a84ae2069b25d0263a032f21e8d9614064e2971b6b9514058e7b05729848d373e95d3656ac429e4da044daa4fa215424d48111e42af5120c746e6a851155a244812f440aa422d020f76554a84cb41)
(k 7 10 0x7d499172311e39a5ca09412c64615cb12052e9b0572054207b32a854abb12e4587f3d8970ae979632317658a9542c708dbed5e282af2b52e2850152b5c528a95b85dc4c58c245885ed156e1cdaf1b4d863c4c6393331ce7091522dcd739c6d5acf))
(br 88
(k 6 9 0x212a11097ca74918a95989b6791310b097c9f409722c26ba12f131562cccb3f92e63c25f2ad0cf32caf31eba15f295488f0fe5d9a653c6c5087b56b1df2a5)
(br 137
(br 80
(k 6 8 0x18e2b5ae55cfc63c8c5d98e8c8a956acc31e5e35cab4be6aa51762ed8e9784e94b6131dae2b4a5a9556f9)
(k 7 12 0x3e51e33d36a90f254abc6397654d5e4ba045d99e33dae1568959a4448a74598b344a9425d6622c976b8973e58ead14a67966156b39a88db3cb35e84595e19ea76389ab1d2ead17654d5e2bcb348af4e21129d0732bce244af503510bb2ac5d8898dacd2204bacd221f659a455e895e86ba2c9731d5b41))
(br 151
(k 6 10 0x598735dc045d850b1ccf8cc9c34e2e15152b1ca5a4ecf8cb5c5d97a46566408e217697059175761746b2ed8ea50d6b33e54231cbb2cc2958e2957626d9e59af60309)
(k 7 11 0x2743e53ad70f948884cd602a51013e53a10184cd4f95689ac054a12e7c967090976592729cc759a944b8ad59901529f2d7a59e44066a54855a85f21aeb71ae50aac50a322667ab3428d74244d61233c976bd441667b84a844595e49d099a953015041cca184be55a16655a849ac042ccab50be54a87)))))
(br 128
(br 102
(k 5 7 0xaf085b289322ab42bcbb31df6a50b352c5c528ad2868309)
(br 151
(k 7 11 0xa73ee8b1b23253c2cdf73d45c5254e7dc664ea517a46d4e46d5a24ea5284438e6ad638bd21423499328b24d942a55d88515663a9567091162124294b194b82cd0a53d4b196383294aa726c4250ab313a5150a52aae36d7)
(k 7 11 0x14e5ba3459a148da2e468b32ad0ad71765991b16717848a590b1b6ba945793d2341571b9ea15ae15e59c5d278492345c6bc6cb8a6b2714e638d755893b1d674b529e44e83ee4ea5cd55a12784cd4b292349c93c266aad16e57a34ca24e13793cd612ad16645daf4b3a82ce7ad715659c250a32c6595f3d24e919232132724649df71b9e899a4f1929f1b16709a59ed4a87)))
(br 140
(br 82
(br 88
(k 6 8 0x19e57a3c498f6458a79f73b59b1c6988b34c9db1d4e31d663b2c214e59a891e2521f48ba89b58ea11966991e0f65995d459b58ead)
(k 7 9 0x53844aedfe46daf1111a6bb0465a7a1f45998e592a45691b6b857c44c12ccf4f68712ba492b0af8898327a2863c2459d3c5dc5e5a244c10bb2bcb22ccdb119ec4c2cc5997a894881ad765905da89b54212ed70b236b4c3e87d53b1c29ce6bb07fb4c4586b53b1cbb12e1ad8ed73ed95832f))
(br 66
(k 6 8 0xab2cc6b9662ccbb2f0975b8a15595a35d0959a1c5d98e142c791891d047b11b31ecb2f59c4c3e8a2c8d5a6580dac73ec4c36c2566b1)
(br 58
(k 7 10 0xa146adcab2cc4590935d2e33c4592ed7a4952ad15a6797642566182731525589759d95af2f11a2bc97568fb56ea60972bd26bd19e59aa6824bc2cc9cbed531115e4b9762bd1b54d06aa25c4baed231164b8915eacc0faa98d92e2a4b35db3ecb1314219e9b2ccfa2121fcd322c977fd755ab1)
(k 7 10 0x8d60ab44e91a2bcb33e84690e45b1cada46af56c4c34ccf29cb33e95ab10fa848b3305ae2f47d0c193c26261827d19e425829d1828d438296c156860adcaf46a1c15e53c9d825994129d9e2bc7da82c791c4e8a65))))
(br 86
(br 102
(k 6 11 0x67c9d1b369f35514b3d045b1ccf292b330835cf6a5508b733c45b1d63290d7508cf0ae43accb722c284aeaf8d8b333c3da851e3e4b707da4e36cf39889a375111f4125e2ba858f35)
(br 88
(k 6 8 0x4a53d1fe34cc746c25c8a36c9e13550228b3117fa261161345045d2e591666988b639b6521fc4bb3ccb34c48ebe14e7b2cc8b36b1e7aa5)
(br 137
(br 154
(k 7 9 0x4396e14e44d2dae8b0a0aadae282ab91a5c7d89d4babc282d7448fb4388f2127da1d662127da1d0610b4714aa745b1c3e51e42542304f914e93a5dae49c7dc6d9e1564f696ad99f41055dbeab0924667bed8e73)
(k 7 10 0x1cd8f511822bd4b17152a2d044588322d8e2bc41916c7a79451f33d03a91ac7608a0c9d9e7cd54e70909722cc7528919641cd5e4baf43989791aa68a4b527296548af938c449d5e25a8322d8f4f1561f68763c8c63a56969411d4a0b3e4e73aa8c711663d2c4ba363ed8e851165792e1f72363a967b11))
(br 67
(k 7 10 0x29287860d262e7510f11b17a48c17ca94a4a1e3fd0a3068a4bc1ecdac152ca487a36578f950497a848b94ec1938459124de06428c133ce71b6bcd44d67ab09555094524f5507d1654b3d60c24a28595291b24e96bfeaa31d0f52c8da46731ae850411946b9b457964f635caf246c77ca967b11)
(k 7 9 0x679cc39a4e1f27388d545268a25b11aabfca0860d162e55612d72222368bb0692a51ae22ec15291baacbc0e6939ee1235c1ce6a7cc250a15649e1e49cd78db042bd1a1f6d70861b4fec718ea73d8c77cc454b3d)))))
(br 80
(k 7 10 0x8ba368525253e368ba945d9354289da4ea7c6d1752cbc3ed0a2466a0a79f6c72eccb3552c4c44d1b5990f45d4a0971ec9a2a94abb2822b8f6b39ab341f6360a79aa8255032b1cf99c9f6260cac717646d67356686bb3466c6c95a5a1949b104cd9ac4e1355)
(k 6 11 0x16e579136ba74888a5a4e919a994066c6e8288a6c50636d75b848b5d561568da45668525e3d9f221e899ae53a2f3522ef9a887d9ae1775f52e27350c748e9e176af8bbe622a5)))))))
(br 105
(br 88
(br 92
(br 138
(k 7 9 0x29d178fcf52b28631c877d88b0ad4688b4ad3ec32909ea051a0fb4d2844392e1f55e8d4a97b391163e9fe25697d3529a7c6446911429593e8cb11d43a94b229ca511643b2c4d90e5654f4f3682be9e875652a3ed7b31)
(br 82
(k 7 10 0x9b10a1f52643d1d4648ca1516c72228ea321369dc6666465f6474ff8b89ea324712a5d84a5c165262149ed8c42d3cd627b630da50cec94a3b4f0fa12ec69d8811b69f19458674da9c4769e0a729b089b9890f46d2322f33222ac9b67a05f3ea8e3287)
(br 74
(k 6 8 0x8dd3448e1e15f2325e2f390f643c215271ba691baccc42bc6d4692b0c27750ca41268b45cfb948cf25c1dd764bdd425c338ef47b99b43eabe9b19)
(k 7 12 0x8b3449c9765f0be235165798e7b08b53b3c88ae24b99e46c45c466217e32465025e8a324c51849c458e439ec47e328ba22464afab71191a5da23441b4d146cf4498c718e53d9ca1918fb4bc66ca2463461f314241b69a4bc49cecff4b833a1c24da2c717768a5c36a9e4719131a7a324cd4f29e5f1d1a24751f2386d2baa708712e5fa2a76d191c46aa85))))
(br 104
(k 7 10 0x14581a741f4a1639d44e8fa2764a2752a3e44090e2ee6e5552e750934ec963a9b0bb4d897408875588725d8f090758e87d18e8f86d8ca548da3e27e2285988850ea4a90a7723a8710e4589549b1e4626f1d48c88a731f2b719106aa919b290e8522e8ca552eff)
(br 86
(k 7 10 0x1110db1945b1c48ccf928918bb67cdca725d36116c752c742375560892bec7d678519164bb1d4b0923ea088bcde524551123b09aa836a14954549486d88a967a1268b14a91c5c15d7626d9e639f632ff)
(br 80
(k 6 9 0x14f4649b232929414c62a46463cc52aaf0c74ac24aa919428aaa347d8a91b455310fb194abfc3f936206320618cbfd961273114d98cac4b90e1f5264bd3712f3b2767fd2d4745c658ea5)
(br 74
(k 7 10 0x3ec8a9175d98eaf1179482a8fb15a0bfc2acff8b8c18dc243e61231e83250bb3392628ab0a348d846a1e2b417f8ff4e87b1dc84d0c4395e9355846a828dbfc16ccb46d2b8aabd0963cc4538fa7d95e5c42ed824bd06124e8af263095584592e4c54d36a948aabd8e263411268b08b639f45154191c5dff19)
(k 6 8 0x1fe579264eb2c5e824e6ea3af64a9b11511aa50f32508b52c658e3e5152948186752c65254d852a2aff1154994ac709363c95967d))))))
(br 81
(br 94
(k 7 13 0x22e4bb44c5055cdd2f090c1206320ff3723cab31e6225c4baac9ba3c7db1d5a0c33745c98b1d8aa523620e322ad5a222a5454638ef3162bfc4a8e24c8c59c863bec998aabc9b9152468a868c7e73593b84b1a28f204ff4ba6c989173d9313465e23c6f25c4d9eece1eca518e851fe4da5ea211d3bcdc99a5e4de3a9731c359f63dc5cbeb9)
(br 92
(k 7 14 0x34484a148491668c444b90a62c740befb94897d242f90e21c8b204616bca62e292c18a88545d2984821e971b14f97a529ac566211f3daa6798895144426cd70cac7a7cc63a133476621e47d6091d8891460a544388bd162210d1f1ae9a8ea0632a5)
(br 96
(br 107
(k 6 10 0x116ad254c52743452a810404cb352547fb162e4d46289594931284d1096959ad2e36224d1316229908bbe5314a8278c31b44432c558a253490be3f99445b1d5a2b414481a69f632a5)
(k 7 9 0x990b222ac74a84398f1562a949b98e5588ba9487a59372acc70c508ead528ab43d2cc2156529372b4cc55c5d2f0911a4c86b4a91123ea4a343d9163ea3ea5569112ac1d8d6a50d645435d2cee996284a88c9f50e4ba944aa6536ff))
(k 7 10 0x212a13fc1dc5f5089568b5c45532af08d475116b8ff67ab44483095f314a87dc455aa509d579321a31d2128b889296774cbfc84abc8e89ca262223e77222d1222894c888cac49c5df2d7558652234b04528a23150aed652d989854ac5))))
(br 74
(br 94
(br 172
(k 7 13 0x4bcf91a23465a928b94dcc798c3c4f826d3f373384dd6d333b98e03db45415595f5b28292dbd336bc6c4f8af0a6689369f3389f09f98abcb93fcee34457973014b933030a6e632504b9ed564fb45af1f1363fcb92bcee102af2e4ff4b8b93fc7dabd8e2ad1b2365cccc9991ba09bc99bedaf1518a809fe0f6975c8a0b14298535dc7cfb5789d1cc7dabcb78929e49e57aadaf17)
(br 151
(k 6 10 0x27c46576176ff4f86523226662ff2e5366714a455195ca127fa5c5c89784b1d17236505258aa2ed7)
(k 7 11 0x45c970e69f26e8baac496121f74d45e3225cc798a94465174b88dc251755ae48b91784a6220e32ff16f13f018d8971fe9f2ae2a1cc35aae2ed7091a7da248e823e54148ca0a6315a191b1092323dced2eb912eaf236d78083dc64f917237a6caf08d94c9b3991e47dfe9f33884a5c7f9ae9f046cd602a0abe2f67)))
(br 82
(br 152
(k 7 11 0x1ae6394e2650f150bb97a4c878bb8da7a26d2b2e49baee5e6711997860a349f2368cd4c8aa368ccbd0f2923e52d0308d284ce1cd4ebb8d86914e63a345da7e1e06730ae40c29f1a4ce3daecc18cd349b9032a71f1825d9565c98f2f8a83db1c9f87829a9cb91563d8c2c71364fb049baee375918a43d76f9)
(k 7 10 0x22e43cf4308f93154e12eb93e62e4a45c98e22f435dcf6136114e8b9f62ecafa6c6425d5a3e413f37b0cb57625b29628bb8ca442962ed2597d3c2e65f2b94892b15f211653cecff0f697d3632a11163d887ca4286532b6284391a4fca4f9b090f45c21cf64f9354a51b091294de1e10e6526e7335e2ef99e8fb0c796a2e3907da7d06810fb9d9177fca632c1))
(br 124
(k 5 9 0x4391512b4f6df176baac4c9aec109f2ac53c3c5654f1b27b1784aec2128baad8aaf)
(k 7 11 0xbb30492a325098aab18209ec5dfe455aeab628971fe6b9ec3dc247db3d7242484aac34450a7e12bb2bc7d887b44978f70955ae66a810d15c88bae602344c12ec7d9a2b92be620d73992eb92ec5db06121aead21245dfebb2acafa09091833d183312e6528d0d75695e1fe225aeab628af4542bc3dbfcce53cc4cf5d89f3fc9b26a948874d6122821ce6b1b6ba9d8299))))
(br 67
(br 92
(k 7 15 0x13d8ba128108ec5d02c51364453acf27a10b3d112658494e22ed7459174748e995a212345a9c28a029b67a344d88bcdd0f9e8d72249b1339e9ac7d8c899cf44d5296092908ba79f699d66621ae2265284888db193d9490fb314446086b29e233d468456629b2daa4836c6c628db1598d3c46d0945ed291cf40fac1a48d73683ed3503199789994f311495089b9884588b30cc6b34f4663aa5)
(br 98
(k 7 12 0x8b3ec53e3610935ca47c9af1b60a6410315448819eabc3fcd7408a0a044c512d18884dd4b8bb5c52d1242c25f212f4eb463aab0ca0b32d1e445df265a5839a36a713a6390231c812088dc251d4c51532d6453d2e9e2368a9035944430a22f9448929f6730a794d2c30929a5c5c4fc3c60836b0653094544247da2f4b96c4448c60c5cca45d153cbe67aa5)
(k 6 9 0x14ad71aed11a2a101f4a18ba744f51999a9596af1ae1a2ff0aac254222f0968a355629c97b5c8893746cc7ac8d78c9f44d93b424ca26c65988598ca854ac1)))
(br 151
(br 46
(k 7 11 0x34452a84509a2d714e232a729e22c978ca854ac114a2944dd4b25508ff68aec15731448ff08955b5da2bd13e538bd5584dd769f18eab7f898a24508c14ca9c2f662226824e5a2ab6b80cabb339ae53cc42626545b04a8a62949317ca854ac508d538d1102853155625c688d16b92eab5e894a32a11194bb044792e4651d1644691e6d53cc54ab9)
(br 53
(br 82
(k 7 11 0x60a6c8f091a6c539af19609f435d7a63a248b94f5392e2ed371fe9729d824251953d8ea1094a133d26d1960942142226be36cc429e473d0dab1c672a1431755ae48b88945d76479ae4254f638732c639a473d09363a364ed3d4ec5)
(k 7 9 0x182c511d18b0912eff4caec29d1ab90ff688a1639096088b94e4d5a28d5c88924cff2e444902275a2d762aac1fed118a233094488f2249768b5d56212928ff12ed768aad360d73fda2970515652e9b12e8b89768aad72bd))
(br 92
(k 6 10 0x2ac62a0410249d15159484d868a5ca755cc66a8d0de3399e21293638aec7c4db3d3327411e6246542934b8a10cf3108ba326345936c153a9429526277193448cbed2e25c4bc5c4bb4556bd)
(k 7 11 0x44b5c6b8ff23ad75599ead1125688b2ad42a51a226a8d568a714546d4e465367d276a791598a32a11359bab54ac111b3ecc1538514e631d167d87324e36a752839a9c39c248ebfc8ea2a454f939912d755b144651235c13c97225aeab6886baad8a0a5455ae9f1f6971fe504d16baad5abd))))
(br 60
(br 165
(br 92
(k 6 9 0x812368aa342228ba752ebd0cf3ec4465709233332eea286b7fc5d2e2228d53a94315020d69729d4a12ed112f175e88dc24d10d66bc5c6ba9d1aab)
(k 7 11 0x2acc5039b453e31556bd19e0d2c14f8689374d55ac11a2c73155626246aac5bd3368a7d7aff14e3053e31c7cb15560ff418f69f14742656424d19894112247d1e4aab5eb5c5097a12e539f44653e7ca858225c4fb04c70bd32d2e4681fe2ec14453f375687f98e45daeab29d8aa5))
(k 7 11 0x35df2c51ae609091177cb5d8aab14144488b5d0946ab44b95a3e58aaf0ab315020a78a90b1123634468bfc98c25573546ae44498e4c46baad8a0cb8ba5d72314c112eb918e6288ba66975c9145ca74f6222892522be22ad0a7408459ad821b622b9468892b49bb053e31cc112387a2e8ab15f2a5))
(k 7 9 0x3043e5aec54ca9c26aa746ae46093a204878d78b94e12f3568a35722643e533092e44e90a4c902d762aac1027d22576608ab0bb8b98e6b9ec45ccaf96289706d206327b1094086392f096086d88a3572a5)))))))
(br 85
(br 107
(br 99
(br 137
(k 7 12 0x62c44629c4a116f88c252512e26a8d112c58e93f88b4414aa7346228ec644c57a27e57112568ad689a4509a298a366a2953f4c622fb07c95d4207717eaa21ccaa1132d1468895e820a5cb322428c39a65124bb452a265151a2f90ba359432a68e1aeb649d2b4fd26896288d2148a9664b9d4691f2732b650e8e53a255b41)
(br 151
(k 6 13 0x96b4480840b14ad2cc80a929a97a4095289a084b66aa0a25a31b1125098a56c54598e64b85e9423e5a327968bd254ad316830910229cd14551a22509494aaa4a8aa9d7a29c50c954b19)
(k 7 11 0x3493146c448c8d131622464a12b44e95ad18ea2a23492af453a9515a58968956898a2d8d1a6a6f119ecac4e94a0895ed1ca514a316133d3c89f8759886fb3d042be8315282506b3094a884a334751c9c4490e5052a4548912a6f1ec4d5297da8287ad880a74a514ac5212445017d8a9a0a54848bd292a52a5f6890a94491ad13586b25aa0a543d91ab2879a0d2d4f1b)))
(br 81
(k 7 11 0x3e427a8a8911d689114750a3ed114a88ea3317088a54befb52ae44aa624253716f4495341112d18e8fb0753088b34d047d88945aa44a9270ca7d927a097512d188846e82d10ee4fdfe889a27b09e97e8212784a3b41a491746c9fc4413e7f1d68a253222c92cb488bed4a16e49c251124e44d175b92b10935c9e2222a89cfc4c9a32749d05f2c5)
(br 87
(k 6 8 0x2948aae452902c512784a2e314cba088ba4c444da46d11448718a95df6950fb38824e62fb448fb4a88aaf488865254329128d9abed724444b622fb1424a895a4f470b6399169344d058b13)
(br 75
(k 7 11 0x23ead929f624ead84b2c5388d255a22233f7d88109393a968d84ae44bd13969013453a4bca4a83138495f12584cbc11309345412dc4e7e15a79141344d653c64a09a225b4153c4c254b94951925ad1404d64652553c2696bd)
(br 69
(k 6 9 0x53ae48ea8250622474a0a0511a691125eabd062a52b1447443c448e94a88cb44554a94a22fb11544513a391349d058a47d1d22649bed733f)
(k 7 11 0x2342050a4a8d13ed1ab9222969117d88aa04a9a0b144692242853d2d4d254f61354c5f656e831318a7926aa6a62a0a551226afb25f418aaf445cd13ed095c8b9254d125e51d418992d22684d04834acc415a4ad06363ed413cc54448a0c952a569a2f95e91150488d3410363a0c548491544509a0be58b27))))))
(br 99
(br 82
(br 80
(k 6 8 0x4c5f34b29248df25450f4b5198ec4c8c9014c52d4654e2331d23313928654ac569772d292a6c66132f)
(br 98
(k 7 10 0xc2870c29526260a643ee228915a264873b88ec4492a133144944919370df134c821e4731ae87ca3a97cde12445f66512f12f98c8eb24c69a4250f94887cc525425f2207310e65454d91c063a7923a349137d889d664a3048888760c9c254d244aee132d)
(k 7 10 0x1ae7afb1117d835cbe02a723ab30f9474d60d73d84884a6293cf5f61e488c4c89cc44c51189bed4e21287125438f99e90197c9c4bcf90c31d9891d88c4d668921292a32212425137da342a6a3c4df719889534bc309ae62132298d73124a565f72725e8da4e46d277da5a8cc26029526e49d114a8a7426264388722c309fd662029528c872b260c9c88c4df6ad)))
(br 87
(k 7 10 0x7da748a88ed55314c91326b317d86584894a6afb4ea845057a5056222ab1458a0a8424c5faacc532127589b4506de898492310eb795df69511d3e5124e8bd4a887a267314315458879cc7c94250512445414ac9e122548112abd226112574ac45f6c5)
(br 67
(br 132
(k 6 10 0xe3550d665232689353e4caa109e9964e113276887c995429d075234b17d88d2c4f950ab44081d6aa96d4d4188888b44a146962950898e854da2892562249d0f1275bd1265cddf2c5)
(br 142
(k 6 10 0x2240ca9d9286521516a102a6832544b1462889d6d422864a28516ad087a32aaa74d6504a09d4ad8be449f265508a313a5f0655093af92467b0f65453950454a730f4dcba51a258ad1)
(k 7 9 0x2547ca84c5162314a17cc944a837a855a3e4225033d2b58b410a115a50d051a27ead27ec5888a1246ad2469558bec889627c9411823068a65468f94d40a25791bed5a11b351f635c442ed052a48d2d2cf4124624e82f962b442844c622c5a0835a6262d04608c598c444686b4ac65a2ff)))
(br 127
(k 7 11 0x12a9912abd0c53c91660d7422c45a35422628ca2aa14a8899d48d1155a45495c4455e271d62d044a860cae22123b1a54c514198a36262c7238eb44256864f6564665f090bd53931449410d71914e4263296a83314a89509512a45a0d0d5a4bc1333598c4c6b123a1ab444d1ba094d8ca55a22621e6a2a73452d1121d52a08a4acc41e4be60b449e92a894cd058a69)
(k 7 9 0x4f555194aa91332a84bd12e7c92f49d462229abec7ca8626ad12922697be54222697a6ec122293a5e9bbe532475112f497a4e8792f9bbe512c526a4ad532234321f5b4b9414a493a1f352a711989274be9a95)))))
(br 93
(br 137
(br 56
(k 6 11 0x4d5113e47c983171222e51e284c52555e5707ca555e11668a35727717a234bd369598a84ca22ad234bd11ab9449827ca9c609093052257858a12851824d61245a357297)
(br 45
(k 6 10 0x1413447cc5c772624bcb45098a478b93ba62283277c8952e52f090c58b85ca34ee2b4b94bb0426542284896290945c44a652aaf)
(br 34
(k 7 9 0x52a245892db093d226828ca54968609132d8f8c1295f6ad23a424a709740bee6ab91725e92a4252e12aa0a45f2112bd1f2a0a343b9225c95b3560b44474f94092d6091d3e5a20a72dce699254578af5ba2682c5)
(k 7 12 0xbd262a508946b442a50a1dcd146ae44c90a5052d282b744b141a3573b8732954e25a5d4ba5492a7298868cc6222366a182ad3444a8c18bbfe5a5847715e538be3ba54c51314697a4a85e902b762a242358225522d1a092f5045e92b310fb588a1256831517ac109596a5ea58c85698a52a24af2827c8ad5298228295346ae7718ab705ea24e65c88d4652d52a9c5f63))))
(br 74
(br 87
(k 6 9 0x531dd474247d92528afb3bc7d1b162283430a52c6865384822d048ca7b4d7d8894f533270a0a5b612987da5aa0d64ee8c8731c4629f67722a7ca3e7b17)
(br 127
(k 5 8 0x848d1a6a2b2722b171a24266e1a5158ba7c23731969278ca9c45e124c65a97)
(k 7 11 0x53c54f91f31b22245ca7345f32d1377d92e5386145c97bec9714d466361ccb1a9a6b96a9e4ea52228c9f64662e14d4d4eed10ef178d84694a7725d16b90a5538a53b92f0d14053da5c5d0f4b84a4893bc3c3b93f371199794387a5cbe45c8d8bd224a53e61e7722e97a1ea73987527c5e9627728650e9a7b222a6a245ca5c0d140ab273a1a7af92964f09)))
(br 88
(k 5 6 0x464d123a9388f23e9ba5dfead08b9f71546845a5c849198b9dd0ab9)
(br 81
(k 6 12 0x12e9bb44304a0be5a3270c515a97978448a12b4c560cde362327ca3c39a84c58b83ba847cab45e93e284eec593c24408975689945cb762bfc7d8772641452d3ba258aa51a225d0a6290925d4ab9)
(k 7 11 0xfb44a9429a4766e7752a8429dfe26e7729d4ac5236608a5206127dae45e8a77f972d11fe848a598909929720eea517b093fd8a17a9110940ae453bfc44a96324d44d64ebd2e4ff688849fed1088c3d1ab911202f9748a91682997f972c515129d095c8969028962a967a6b)))))
(br 101
(br 88
(k 6 9 0x26c8f1dc09e8768c0c849095084964f095689b90f1d424ff24a2766327689fc153317d93a22ef91b52aaf)
(br 74
(k 7 9 0x27452c243ee2a529dc3b85c94a77939271ce130f0a5929a30327e11168ae66217252bec47e22d1938a5cac43c5c50ce64dc3d2784a5c47ca0b14538b84bc3d1749e1215c88a3212298a95119ec7df6af)
(br 67
(k 7 12 0x12d4249d1f624e12a506b8488d68b041429d0eaad23a88b1612565f6222c1689fc7da628ea122942127d91d689d55a52d664e45d3149c598d62b4a593c26969714a2132d504fb6284fd277da74a51027c94ac59eabc2b49d1238fa3aa59285693b11475a303)
(k 7 9 0x235a2b90be1dce6294409cd2f09097489475c89752c9c344feff13a2e58a424d11fead888af2e457bec49e6ad1469092bdf240cb71473e512af1f656972975289d18aff13a9110a3451ab91272dce6212b94ba94d73d))))
(br 91
(br 137
(k 7 11 0x504892827ca844392e4591746ae45396649498c3c92a1259a5c4c51f92abd12569095caf455e82474f95061e4449fc7487be5414588912642af5462251708939c243e54144a2d5ec513147c8a8788d458832846b51465122bd5189fa4c14b3ade51a6b21f1f4b8a322d8ad1)
(br 81
(k 5 9 0x409164257ab92828e8529131da48a550498a831d228a52bd097c8855eb1484891122b95e98ad1)
(k 7 10 0xb912ed110929c8b8d88e9f3235055ec5112509533e58a236a70c14bc5c46b445389aa35a3315c862a2c44a5c68942629cc235a24454121ef962a1e1211746b44c518a468c5a09e45058a6892e6b7fd2c212b94684251ab95288dc244bbfd4512e7cab5a254cf92e421d1614a7cc3ce709282ff1f23e54a40abd8b3d)))
(br 92
(k 5 7 0x4648742c0c4758a10e65529628b049df68b9e442c257a97)
(k 7 13 0x40c84a2611989a2458ab64e7f10f15b4b848405199792a890f2ad93843cb64969689111a5c6491ab6269704be4e45c8bc6626892b4fea5056a4a226131315ab13f9094ba6c0574495a978989726a5e8bd2c55a7f93845c4c9a962112973ac250e0fb2b458af64e7f21c2257a974db045691b7c844be6122b63a4251d4581950e1854e8b2c2184819e8872232744861569fd4ac5)))))))
(br 125
(br 88
(br 99
(br 82
(k 6 7 0x27a98a3432e625c836cf525569e41f67a25428e9a7d9888b14d3e9e4979dc6412ba6cee3232e624c48ccec459666d2be52a1)
(k 7 12 0x284d1b2a15252b222e829508b4a95948d5b15119a3898a4b47a0879ac8b2a4b41116a7456467d12a34420cbba38d1aca54b28cfacc94fb0911a1f596263155088a96c8aa2c834aabc94898d56222df1113b91d96324e468cc446ca43d8fb194a815e8da7ca49f95f392b288cc62ab915a12389ce491cc5a24c50a2127f92895a8450d0432c8ba3cc62acd))
(br 93
(k 7 11 0x12a5cabc569fc8b8af9399e8f040a5582425136791309b2bd1f313362a529dc2e4af15e774a94126e4a1027f59846e4e98a6c40abc8db34a692794ae62a464af1fc7752a844d895578aca561234457a548495f1147822caf9cc4d09408234e24c5171511684a157297)
(k 7 11 0x2b449d173f94e4649b4ba544652e4daf4518811e52eb90a18d9721e51e3f8b94bb345993646d11454a50853e9a3093345291ab945931334569a30911e2954b4ec4c88a3219b3f22e2ab94bb3c424cd09da3ab3274784aa4b37334205298488f66c9cfe1259bc2447b34454ae8b93f43ae516182952322864a8112a4654a8f1522964e9d0958aae55ecb)))
(br 94
(br 99
(k 7 14 0x51d4f192948c89788ae4578a7125455112cf1b53b5c4e89d4bae41e54e4ba94f612ea55da545394a08953b5caf41c4c23d4a20d5ecd256565479387b2b44ab154a20456a34539ed5e1bc7b4c501669354c4a3c644c646336568c9ed72a3)
(br 93
(br 102
(k 5 9 0x19411540d0484a372f4dc044683392f2f59a24282652366219498a34499034180a544252ed1)
(br 137
(k 6 9 0x53a24931bc57a344b96646a5e1dc97a9a04568ca4689512288ab4b610257599254c488a8f1938a3c47840d052f15d4e33ca53b85062a59c9c529414bd12a73788f12a7729d1b1b)
(k 7 11 0x1318da6c0cb318da944d8653154a29cbb0911e22a60a366f22a60a049791b314d8409954a2333349c93a4b3715a2cca53291b1b84a8c4dd1b03bc6ccb314d880a626552898a8246c6c496b3455783bd4c6096619d4b2f2028cd04a68732bd828d11e40a5e1295)))
(br 107
(k 7 11 0x4a99a9b12f0f3594f93145422495a2b054e1e4b7a543ca9c2053544467983594a99a9b8d9cc9a856cbe4a23cb98a8295732f8c8cf888479737925eb28d19aa7626971362671545c41c6eb21124448139853c64c52e4892e9ec98a4e15e7e9389823c818accc204ae9b112809727b1170e3155ca4d9aaf)
(br 103
(k 6 9 0xcd26c668cd4dcdc44c38cbcca544f2a71665399a6708cced2a1824ea553629711454a5a5f195c892cbe12173154259a0f6b91315ca745c9354ed2e2697)
(k 7 10 0x27c489722b32726e3614f27978576699ca093e4bd4ea3089a0453a2e798a89509f4ad64b2a8313939411ec4a95d9aaf079254ae4f90215c9f0812bc4d5e12a574d8404ae890a092b2524a8ac04ae816683c9354095c8091398a128ccbc3ca7d7297)))))
(br 82
(br 99
(br 70
(k 6 8 0x11527b0913d8da1f310fa3067a204a115e51b052b19089a869246d1398cd4989725085098257c652a56ca46594e1cd125c877224a68af21e8b1917657cf52a29c39abd5b11)
(br 61
(k 7 9 0xa3236b30a3939532d0b31834d4a9471918221e7d2229510ead968a6c9d2312a43cee32971614c56643843c066a14e3f9669528ea321e22652c287a128c853accb99890f465822468dd35358086515e892e459a5443ab62279)
(k 6 10 0x1114551935a5c33cca22298994feb312ebb15a8099e404de4453d4d451cc4ca2264aaec1f92e37a8e5a0d6a327a1f4b998a2cf212b4c53ba592d898af9ec449e9464ad363269)))
(br 93
(br 70
(k 6 11 0xb914229b1b98a028c865102899e9ac28692988b988c4ca30b94de02948af4de222628a9cc808af8ca044bae69a950a1a48284958dd36622544aa0602cd)
(k 7 9 0x4644495a539cc518893162666a0453ae427d2a103691274be9b195ca5c94a32213372e51b1024657219c7724e98a9e374d26212b1946e4e496132997a844a935899016689ad849ac048ba6b6312960a0298cdcd21734946501084a37598091b98cdc26a94cc4ce53ace5e65))
(br 101
(k 7 10 0x4fa54cd21e479cc1dcd73c873222d74a93f4393766a2c40a7a4649bcf52a292111a5a1ec26529a4a90f195c9370e660a229526ecd13349e128756a5c4493a2ce93a320cb598accca9840c468a2b4892a665acc7d0e222732228ca349f0439ce3f5314d464d24693f294a8809428f2059aaf)
(br 103
(k 6 10 0x566ae538d73fa6c455ae1954e1948d4aa2c465ae4d95a11939d35374aa5c10999a6d2e4244d8cb1b12f190855392e7906533a1c80a2221e329545ae40cdab99e36b3)
(k 7 11 0x2028146c2bd024560208750c6c5193f159485199622c513e4d91657898914a592a51ca445d1151cdcca31428cfaa6c65021ec9f26c4fa8c974eb0444c9f919a59ed2e1e48dc4c8711599a7d162224648dc44f68a9e44390144531464be6551ae44e902274409fc8b28cde2528129b013c96108740ac3290a33dc44ca2848f18a0f68907f978f74d8093550a04989959ab3)))))
(br 76
(br 99
(br 102
(k 5 8 0xa1142bb2a2ad12a629a20aea1578971ec8db3d23117155690f263134542851647c6d7741)
(k 7 12 0x167271354455a59a2a8728c2ba5428d1221cf6608c194a6a0f69528e22d715a62819e739aab50e51c4d54793a9cbb176c5518609ccaca6a14ea326a53ace83272ed2b0915a509a22ccbba98ad344d24c45db451a2ec5989aab4c5346ca5712d4d55a4d5a248d8a692628d8881bd4611268cc4cf5dd8c629a256914568a326267aecfa5796c1b51525c8933d5a8718a4a95e53d3d3e8cf2bc7d56ace8313))
(br 93
(k 7 10 0x11113f1b12a5729c60a2a256364b459c6cc148c9c194a1a0a5298abc6294920535978a131462ca462c6d462cc8da224f652c14ac2422aa13f95e4b89522e4bab51e04995c6f599152ce6b2710237a229aa9e371315a689155089745c25e2f3726a2be622852745e2a67c6e82cd)
(k 6 10 0x26b1b314688ea07da0c6c88cdd294a839c6c94a22a362b04cf11614127b2957a55822266728c28d4e912364a64e84a1d8ab3)))
(br 103
(k 7 11 0x8ca557212acd2ec8d83dd46264065e4052a66ae66a8109746c4a53584b1d5a1099ac4ccd5d91f20298c544599b1b14b4b97663c4c46e329792b295ca341029560831e269d5997618f132366b8bb0b2cb50ec7899d55a1ec9f0ca42a1c34898a96973dc4c4b844e7e9731c98a6b1b3d8974fa557311)
(k 7 12 0x56859a555ecb095579aec118a232a14aaec255760a7a44af8ca55822845d95ea6c6572142af22ad7628952cc4aaecb99aa049aa2a1744a8952e62a816084a9352562ab912aaf65935212579725d28c30612102c157972955da345c95e628ad12a56c3c8a93b4a85bd2e9587ae45bd1f4aabd9618a5ca8c4dd822bd2e955d8628c518aa322a11b3d4dede9560c6daf11))))))
(br 135
(br 99
(br 88
(br 104
(k 5 8 0x14110e20c8f2b69766d5466a141163da35729519b25)
(br 140
(k 6 8 0x8ea2c1169553abc256ba8a8b34554eb90a6a829329b474ac249293b499254556e30445c568e7d0f62ed155751651d3b5392723b374c61251e4aa5)
(k 7 12 0x29d251414555e9512643931ad941819414aa849ca828a89ca3a8ad5572294a71967914a428f240d1ab922a52a84418932954253d2332d4b44d1a95988a1057d054295929dc5049294a79234fa22d090a7529e41b54a8aa3572282aca2ca095e5554184a0c8a94e1f6822bca52e44b977093ba352b3d25248c93c544b8a0c8eb71daa8831e43ea341ec8b3c91aa59e8a521252a564aad)))
(br 82
(br 80
(k 5 9 0x22d0929c9285c69eb3a4a628c8bb4950966c74989272c3354c626f9)
(k 7 12 0xb9525310b92549bc65175d2a225663251312b51925296a3298d6cf629c95458b92557630495335970918a598b31f2a7358c52b43092e651f2a74589e87d98be59629c6b17256a4b431124a973311314452629e93cf54b53accf67914356814f43a79431ae13119e8b908b56b069242435b041ad4f118c8cb1724aa2c1ed2b0929e628d))
(br 94
(k 4 6 0x15e2628d5cc4c11a935797295172cd)
(br 76
(k 7 12 0x1f2c517639a5422d2aaf0ad4f566458ad314a12b859cf526871422cd2a14ef92cc41b058a688b30a962942932d8b324e3615f47142934585988d8e9f57713014489a0b14d15b83c952c5285260ae68ab4f61264ba8576cd)
(k 7 9 0x53d25504628812357257cf445869235728e8c5566128710934421d4222cbb56d051a15a6117262a044987d35976a11424bb463a0faa1142ad13a50b14d17cc4c3e48d98889314ada0846aa484a5da2cd)))))
(br 101
(br 88
(k 7 11 0x929f4ad21257a546689557a84578af4687992895296322947d508f968a041dc52a6d253e8af2352a2954225422d42a58c8cd68a3c2b4a2424a58c90908598a4a7d3c91a49c81a6caf50840cf69b68a7409b9e99caea068b5287d45ca7a2e2a29a95033a2e32a5119a6c5542176579dc57c5c42a062dc81c462a8b3451ab9)
(br 102
(k 7 10 0xa11768f0a15d96657a0422e849a3354084c5a33522f1546ae456832972913463a3148eae5021359ba24ad31456b45f222448a62b90aacde3a9ab451ab724a849252b4c512b31166a194892a136109f94a12a12124950939cc66ea5)
(br 74
(k 6 10 0x142bb1274093a911769b12e304a112e9d20652af212a78799a8349e622253572231546ae42be9a5989da5c9f2bc5d95e2bce647d342bd3eb39488d12ef912e5d91e9f9b884a5c8d1764ba7d72a5)
(k 7 9 0xc513ab704598268a2a9f46ae43e9123058a1ec9f1021b6228d5ca9457846a5d031314a51146c55722bc1a473a5885315f3091158888552d1546ae56e098ae516234f939adc5b95a52519267315ca5c5698a2dc9f59884c466e2247d3153a2347b2229f5ccf54a79))))
(br 93
(br 70
(br 102
(k 6 9 0x2848926cd12628ba3c449f226ad19894a771124c4f968adc4a8949f54245d72af2821f662295425c93d4c52a4744bcd5a309)
(k 7 12 0x99212b708925d153066ab929414299424714782266a52a9c26ad122ade365cc4c44d314d88bb048127a899a47d2520aea78dcc55e2bc55622ad24e120ee36b05155c9195851125288cdc9e8c18c8730ee4bae6634d52a542bd2a56860c653d4c53615c4f61289a62529dcb78d81dcfa9522a1f6aaa13450226c4a9158cabd1e1ec45d2a97212535314f4eea50ee8b91145c5572b1))
(br 80
(k 7 10 0x3e4346128115e9929a4a5194f9f2a509740a365b8a752c4c256126889ba24971ec475358a89594abd1b4c815f498b8ef1b1293dc254acd1024d91b23c81578d146d25103156681167ba6a543d917155c8811094b94d3bae54ab1)
(k 7 10 0x2b49512a668953366e651621a309668b12949694a6695e1673d3451984a7d2a81132233090b38495e953357a34445a12ad255628f1114a884a1445a12955884fa2c4cea63d93ec123a254ba4fc254ab9)))
(br 91
(br 102
(k 7 10 0x13252b1484966b93445698a2134b41884ced665b1020814c9e58a2048a92eb15c9a26b07ca658a46832a4c5b598890d2c5034be682ad2627cb45071b04694662489625042f683250a52366e8dcc512166512444bac55a2f48d2c5095c87c9f53126a48cf942a34369127c9e45c95b3c93384a5da29b)
(k 7 11 0x2e45cb4462a3218a8b18a6b9888b18ab31a2629cc509a2504f962a1e1213e27d4a79266538f235a344facd734b08aa353626d4a1f260c25a20c18dc2435cec848f9529e58a3143cc4454c9f3ca948a933425361373568a35733d2129884692e9b2e5a2b106b11e39a6ea626c4ba2d3a294bd08b46cd435936459a31d5c85e91b313e429d174b28226e62475413e58a3e5a2852a63713))
(k 7 12 0x9d3a9f22bcb942502951420cb314f52a9915a204974aac4244874c8329ad4b1531b1f28b52845a1c5763a0ca4ecc4817ca94f2c509d13e8ba3cf22052e13a7b528975783f9e43ca44af8d86f4d89345ca70952d936975caf47c850a2450a6d0242442517328c5409e42bc6794a2e84a854a0ca8dcc43f9368dc944bae57a2b42e536569e43fa8484a5d62cd)))))
(br 80
(br 88
(br 140
(br 104
(k 5 5 0xa325c4d9fecb1024d9febb095918ff23b2325d0ec7)
(br 99
(k 7 10 0x919f414e57516b936a144595e29e8d10aa75c94d15f413ec542e51653947506122831516641926a38af91d3459974fa9517649824cbba89f64a184972ee124ed4d29619c859dacd4e22b4f12e4ed375dd4425d1597a4695d3491d1cc285d3ed2d16a5)
(k 6 9 0x14a8124a5c94a61040a14955c9157f84bae4ff1027fcdd4a8b28e5b8954544aa4c2893ea55c915294957f8b328315295027d07f14abb3088aa6caf22a4aae48abfc8b8ce4cd0e23c87a5a9516cb)))
(k 7 11 0x1a31d16f091315dbfc4251d3e6aa4c50968a144a57232c94a82bb84a541febb8ba128e91d29f1b1370998a94658773452b84881b2cbb4d91d25ccb23ac72cd9a206cb2ec8d89323a8b95b1d4b2522a928ff688871a2671fe22a92a1e068b136669fe7f0b98aabd960b945c5495866d062a15b413e63b5523a0a549c6c4aa2cee95cc40ee569f6264555e096a7528ad4ad9b25125898758e92566b458f23))
(br 82
(br 155
(k 7 12 0x2ec27d771908b639761728b2dcb322e8c92ecb232bb4f81ad8f1b1966bc5df34b035a36b308552d2511d95d76328da2c45a5655d2b3992f096383393237d3c5b4ff33a7c4a69e4a632950c74489fa7894d3c526371d23a94c24ee5d5dcbc65845c758e0c31b22e849fc8ea2c2b4658eb1d6646c8ba13350a8d3e2e84ca480a620ff6346d09a4c7576cd)
(br 140
(k 7 10 0x2dc45b2c97b1c2ec9fa58bb033d3c5d4594ec797acc22c21516b3639632525c98eb35d812f5145b1c31d66bb89c745996e6598e438c12cc598a7db516c714e8b8891bcfabb9784bb2c4ecf64f89d9ee9629c9797aec5da960bab311533a2cbb97b1d2b4d)
(k 7 11 0xb314f8d92ec72367f98e1fe63a254f18e59a0292974de5352ebb1275d8c52dcb307f29d66c729e92aee3622cb72cc4bb2c7f8ba92aee2f4b0b32eca7b1e9206b2ce9298aee3b1312e8984bae596334b95992508ba7c048dcc498a3429e4a4ac45d3ccd808cd98c749294b9888b89be58f23)))
(br 76
(br 155
(k 6 10 0x4a5412ea6a7fb0484845a1c8eb355ac72121a28d212f918e62c7546b708fa2dae63acc5193545dfe26a31682a318259a56123fc5d18aa38e862d053525247d1b9aa3b3125d9abb)
(k 7 14 0x1fea3146b70654390946d464d4d189b1c406127f8c751a26bb14b638a5b1d0e2b64b966c72ee26ad1fe46d66226c11278da26b363831e12899ff4f34576950c7226bb7f893b1cbb8491316f1b4a5ae2dc89aee3ac50af8987c8d18ec6cff518af598a325208b24d2a4394755a094198bfc9892534531166469f682554aaa4a7d4c5f31305b2ce2646c8b43857d6d471d14156b358f23))
(br 91
(k 7 11 0x1092124266a35d09a0a043998e8d1aef9091a336714f4649b42a063a2a484a04505fe8ea12c71174651b6ba121963ad14683449b9bc750925642462c5e96d77ca8c48c9187d358c743d051a234753147f98f2318e5dc663a31df313)
(k 6 10 0x206127f972cb0cb304b93150ed72ec628b95985ccd4344ea8abfcc511268975772f1662bd962e440c24408933fd1b192127fb4576950d112a62d35765989aae4b391845516cb2bc44aed1acd)))))
(br 140
(br 70
(br 91
(br 88
(k 6 8 0x28c2ed4a20d238aa6c1dd7663ab44d9964544099c8a9ac1aca742a2a6d45ae440cbb4d89b23d2e08b4bae50ad1)
(br 137
(k 6 8 0xd6c722c29cd1bcaec29cd15186890f41459795dd2c52c63c8d1618252cb5315dd8c53c3068ad18885555331456831b)
(k 7 11 0x35cd12b41f652b91ae5c8ad52b2c195725694e29888ae4d13589d6587331d068713a5c836c45413050e12ead09b3692eb942a2a1725317244b2c99a6c40c974d99606529cdb1145a1c5d98e8da5218e5dd3d5d45e226b52cf452d1b102c13e86b448cf538329648da6684a049d0ca22a7d29e6540b04bd4d8505828e995a2a3)))
(br 103
(br 82
(k 6 9 0x28c589828494e6b060963334b8b151a6c60962cb0ce608b19991d0b15cd3612bb0c13282ea9cd73e894b04b14a91d29a8123b010391269ac105133ac5728b)
(br 74
(k 6 9 0xbb1771b14615d761bc7d60c9c23cc746c8da1e83130c19491b196ad1a2bb306821544d894a6e575d9167d58bfc5da6668916b9)
(k 7 10 0xa08fab117628cbb3068211626d47231365d916ff58b44899625197228cb156af444ca38e8c1a08c11a31d0609a2ad43d0417c9b51af68a650971aea36091328d7628c28cca568a3b2c243ca26d15e84d95a3e87d55425d363ed95a2ff589d4588a0ab4b9378ad2e4205464db04518ff5d8ff4dac4fa26d1b5386b936c107d7fac4539529794f246ff58ae51715)))
(br 93
(k 7 11 0x454a304bc45724448bbfd82950d17f9314546b89909344a712e9b51825cd2ff0776092e9b0c17f8974089789abd2abd0fa20260ae49dc4c1ff5fa688b88cf4d626d46204c127645c44184c13688157d352aa51a22e49511e638955c95f4d3d8ad26c2055e9560815dfe7515e51caf5c9fe63a2e2a2bc369dc256122b4cb45b1d4a3047f8d1b2c241fe711b5724da2c4aabd2eb1)
(br 101
(k 6 8 0x1fead08b8a92ab9116af0972be2e1726b15f1f1335cb5d161ae8ba5cc71ae1aeb935a2e96a507f172c76888740c54abc2950a8ab1d16b1)
(k 7 10 0x15a7921d17150a74b8b1a9a8127d16a50d1518a33a8568355ca2e2a0faa32669b0b9a48da40a2d4ac1049a5e5e25c60a2aaf89af45184bc4c958485794b6b9ec1c4d64aced4e15ea712e21497498919ed0ed10a32f9f41f52a4b849a6235ae50a1fe7d29eb98aa2d6228c93102255822b49558c24588812c49d3da9c538d71f4608ce6b5c8b156861304b14aa2d4ac7)))))
(br 75
(br 82
(br 101
(k 4 5 0x2771f0da4acc499b5c2551e98933535af4b)
(k 7 12 0x4ccd645ae499a6c9994b4bc8153897a9c27e533360889a5ea5a9c45ccd72d70b141892a133b14e5cd2cd624a84c9cb2a5e8e98248d63334d897b049986ba5ae44aac516cf2122c49da564ac249da9cd64bd2b25a97a9a4ed2d3b10258c9495881304b19dc24f64bd3b0d795a77571133fcd753d2d16c7182226a71fe31ea658a54594b19ba9ab923829a041f546305094aae53ebb))
(br 94
(k 7 11 0x12742435ae484a6c1ed3b5c8c72ee120de674d8bb57a5426ebb7f8429ac7b5c9360b39dae4af0b9919029bb3ac45c90948d3626d664cdae1029b5d884ae449b5d8e31c68a12bb7fcbc7f8ff5d895638409febb212c72d95714e68ce4b2a3b454e822502bb59c4c689765b9660ad39ade1242467b445444e9acd2a70a7969821136584aedfe29a792750922e20612b35c92f1676b14e68bfdaf4b)
(br 88
(k 7 11 0x344679a32508b099a4d1745a12bb5c847d948714d594d60e235a4d8e27693d347fd9576b968a146393a60a123fcc72e49d425a22ee2e172bb2cd26ad1364e9094087f9ec999829b22d9e116b945c849132be2e8110922cce8bbfd762a58e95)
(k 6 10 0x2746588bae4ff2bd762e59e951ae659765b9d444d3a1e4505013459e7556c744ed5a1e49d5b81a23eb3e9612768b3e26ad3a85c9a2b7428b92269d9ec45983411762cd7257a7d2b11))))
(br 88
(k 7 10 0x1223e87d4ab041237fa15a2b71364554a26c276267fd2d4623c9b1023453aa3938910a749676a509545a76ff81b3c479254e8a54589b294ff8195ecb0fa1f62a2cc4e917231a2116a7246d13ebfd0a0ba7d3fc7f8c1a3c24928fa45abd2ac7)
(k 7 10 0x875695ecb0ea4ab044084a8ea40a8d8231c28e227556b3c8ea222065798e8756adc4751628d0322d6624a2029f45c0c99abc27d174b658a7102a332caf13a5692a9f60a942dd36424d129e36206518cecf2bcc74a8d12cc5bc245396e4251729d66a50a35b98eff14e1c4d14fb5e9614ecf2cca096e295671b0d129d9e5ba8c2991b53abc92895848cf4754153b1e26bd))))
(br 75
(br 150
(br 82
(k 7 10 0x18e2dcbb4d9973129647666928c70595b9769b32e130124a6089b266c1679112128bb059647c84a2f3713329996815d832d0260c258e9511f5d88bb2d0e2dccf212bb22ecb9b8cf304bb7f84db3c9b90e4ab2ce6479252021cccb60c258ead)
(br 74
(k 7 11 0x109445aec12125689d2055ecb109409febb07fd04d1888539a2c12ee26cf035caf26e62a71aed1888ff8b898a9d174946bb46262de73095a96a727cf64bd36d704da05124facc2451e639027faee12bd)
(k 7 12 0xcb1962dd36c11135b98e304bb2dccad126226a5bc2602928c168a7435d1fac85b96665c269631d4633cbb274732c268b1e26212f99291d212f9087344d2b71092dd0e8d19e25f1d425136397699328b733c65901297115b9111830967a1c475111830967a8c5b888c259f133aab48982dd3626d6713928d726c26e654da8e022cc244b38489b2edfea3167135690944c9b2124da26b72ec9789d89b5da2bd)))
(br 99
(k 7 12 0x1a2568d15c967510cd1f5a25c84c91a529f55a599e428cfa59b0468889c9415b1d3e972d14e8d11f4ff2e5825b125569720f24c5824ea940b2a53c962b9538669feb1689ec6694acb0872c68a4a9315283e966a2b349ebfe2a21c5995acd1319595a495a2b18e8a70b32e45cb465e344529a2b99fa4e268b)
(br 101
(k 7 10 0x2545799aad07c91acd5b88bcf5251113067a92cdd4a650af4a8b76690152a0445d1157a3a11d32c054a9d22e40457a4f173466a2562226668b363a40d4b25298a033329693c5c8eb451a10f1152d03087476033313d93c5d4ab9)
(br 103
(k 7 10 0xa72e4b13043c87fb456260a0c4e913162ff688d15c96c1febd3054e14b5b89558bfda240c5e91d46b45726b058a554a6684f56295345fe52c32a1c53cec1dc533451a455628ebfd728b13a2c4f2608793062a1a29d08123498a94fa80b064e44c928b9689ac809a2609f4808b9494d1588b98ec7cb394123ad1bdd567e9b)
(k 7 13 0xa5b3411f41d147face9f8ffa594d9a8b1ac0b19e8cb333584991519a659994c588a5608a5234b19fa966b45ae47f8851957227ea5bfc328bd234b142ae4d6334b913f40c669963aff45b441ad1f223554c57280a8228acd9288fa04b93fda247c2c63ed18188eae53d1a260a8cb123a5162acd99a6c57936568f926d3a2bc2764a9b5e865058a2d4b92a059a2f572b3)))))
(br 99
(br 104
(k 6 8 0x2ab1d2728ebfc8e8b7116a724e22b90aace55258b342ab1da0851917139c9f421ccd549722a43e906a35b8498f65720c88849d6e37552556331)
(k 7 10 0x50422d4b11578a2abca525222e827d58a549e8a722e8609929d5f1110e264a757d06aa1138acf52915e44c871631daad04faad0b14a42c49549c4516227110f645ac54eb90fa28d322bcb145996474528b14299a8b5c8589f44a962af162a50f622c7b58ae54f31))
(br 101
(k 7 10 0xad2c45687fb456221d72474ff22ab9202cd5b880a94404d15bb34669018aae6668b10e6688f8fa2547d98a1d62066cdd16b94f8ad12944516b940426d722a4a53ecc48e8cd548cd4db456f031115ca620fb271115cc567a1027fa542562ab9589011f42c57280c5d9aaf)
(br 103
(k 7 10 0xa32e45b92651b44818d1519ac5c99a26280a9cad345471b2025887fac52a11d58bfda2163154044d6373123e50dfe3fe7a98a9f2911b40e6253c32b360268c75728b06b0facd5b82bb064e17280cfc215155b96266c6d160d160a1ca703ec6e624760268add469b)
(k 7 11 0x11b40d156090307cd3e8b1b66a6c60828b1b66a6e628904c4ca2c8fb1b66c0457916ad0cd33a06578a74d8a51950322715115298a9328b1163314049faba45666514db3516b91fe51454ae4ff9f86522647533398cd32d15461721e5fe66d545899b45818a3131a2ac49a90a5c94d2b7357fcf49ea0226b5b2674598b3636d1))))))))))))
(br 138
(br 102
(br 125
(br 88
(br 92
(k 6 9 0x8baeccb1968733c8b90eaf0a34391e45b1c469234da561ec2be73590f741329414855a970409ec4e502935789595a27f59504ca7b4b87d27e57c84590975365632a0546d7)
(br 86
(k 6 8 0x24249d6625d9e28daf610797ca831b28214625c7f5dcfc8b90bfc2473d7c8a53fc4bc8caca8450a2e4225c8b48682c7)
(br 80
(k 7 13 0x2ecaf1415652e2ee8e1dccb939331020d4ef276b8bb22eafa9a3c45c775d87b28daf1b0cb081479273f92ebb32851b5ceeff08f146871fcca1af3349c5d94657917213b92329438d64458d63ed3656c7059a988bb5e3622c368fa23ccb592958f310551951e29b3f51d8e5042e8ab4d1471b06321c8151b1daf25)
(k 6 7 0xf231d1b594cab31262d4b29951e4db5c56541478872cc20546d78d94128265638af46c65b1e627d))))
(br 94
(k 7 12 0xaf2cc5a9ae9b0a2a6cd7a088f2ce627d0ce4b8af08f5798f316b8811614c541939318ba3c989029759a242bc579671b08257b1c6388959893099449368157c96822bc6b8b32bc6c4c8e28f13238b1e629512e25c5796b1b12eff2a611a5a9c6369b5d89724e8f13657c6d6626c972661ec578dabdae23c9712e578a69ed4151a558f0112b4b98e2025846a38a4d5e2bc40493d053144a5d665184bb3d36b9)
(br 82
(br 124
(k 5 6 0x25459b1431e42ad196315765992d1958e14f96b1d5b01)
(br 166
(k 7 9 0x2344b5665ac9495044accf61ecbb46b1412ac79283f95e2bd8a8d089b791b599ee92a111a9288d4a8ff31d5a3fc56b1d432115e19d175d88fabc9ea2e4baedfe22eb311aaf478a9acc1128d33aed021127b14f969a4972858f01)
(k 7 9 0x578feb3102bb31c908579672511e63ab60269090994a15792523d1b59889242ad25c80a4265639ec40844c8444cc42554392a6215b3f90a858f0b08d9e92a4c45d90b63a648590b26d854215342d8ea111b6162885c855b35)))
(br 76
(k 7 11 0xf9449594d55e14228682af7fb2c9a881938ada39170ce2848f2be2e4ba06a6314a12832711f178d8629428d08d4a98a5092156d05febb1124a890a25422627d2629531552224950770ae89a0a855e217212aa48a42f926a48d1b0fe5dc9cb62bd13858aa9450e494af1fe8b90d055ac7)
(k 6 9 0x115765aa844b92a4dae411e8d9dca7b1d765a96128424c9732d044ba6d728d08da55662ed1b089cfd2e48b1d5af9)))))
(br 135
(br 99
(k 7 12 0x264a10cb25c8d2853250529928b31ac7b4385bd2d250da1bc7d4b84bd064abb898931ec2643b8ce8d5bb2c48aee9f3f14a1125eaa4a52b4a1378ad2f4fa1270b0988e2735b8a7cc47154b2c282ad4b8811cd42bb4ccb4a58b1658c52543d9967d1124aa651a32c20d96b126542af)
(br 92
(k 7 9 0x4bd04204f3172d4a092ebd22eb10f62855e1264f91e7d58aec3a8af1f4b19bd1a15f1711e499f562cb067a08fa8b90b1521f49894d5ecb26d1a1024d53185a4c5051a24c8f58b2c3688a469021853199a6cf2b7)
(br 148
(br 87
(k 6 7 0x4da644c963250991328192a545291a1f502c516e4ca42ad0ba4947d4086594b8bc954a273170ba7d4956241c9f2544d9073991e26c8e93f0740aed32a1)
(k 7 9 0x4992e1e53ead0f29895a27e7f50ac45687da783cab5318b8790fea10fa1fca932ac489a9e4da064ab3132489622c44da648d9887325c3e91e599e55a099a7ac28121665a458ab70c54683f9f499508b0b144da0ea79175289f25483a0532a1968ad45c8bc9423d8a4a95a990b715c8f589f4f2bb))
(br 71
(k 7 11 0xa08b156a4a9b24a5a87b24a56a6e82b31179e8b5a484c9e5223144facc4fa5a579333d2b68215a99508ad4f41f682acc9562bb162a096a2bc399aca09325aa4a264f92c55a9b5b8469f26f11a205f258ad449895ac8812555e4d65a137353e4e22be42995d892ac4f916f410f95b9bc24ea158ad41bcb72d8b1c9c62ade6a18a4a96c2566a7c9c42855f21a3a659761)
(k 6 8 0x1f683253142652a25ca50ee1dcba9f1124da65422645babc1f55e9f62aec2dc939f6820a550d253d8b8a52162e8a69f5a9595064ab3)))))
(br 90
(br 160
(br 92
(k 5 10 0x2728124e4b91746c9ea9e8fbfd2733aec20546d72b427caba4e360fa4aa35764f51e24d5acf)
(br 127
(k 6 9 0x2c499057c7c36a968f4c8bb061b0a345da652b3d067976952251b011465d88d2056e46ccb0812f912bb4cb144993e153013a890a2c4588b1cd5ecb08b90aed32ad)
(br 141
(k 7 11 0x95102c524ea10da8ba3c569427c80826762d3d3d4089511e8922e93c057ab309390f014a8655088756b3c468534f502102a32b59e2bc9f23c4f48f44a6d7a28562d713620c9b8085ec950111a17a9b9eb5d122344fa048908244a658a404693e48f98a47a655ab7)
(k 7 12 0x31525044d851a7cc044a9120cebb35cb3808bb13eb76290b284b709f3589f1173f93e6b50893a7d8abb14649d2e6790b45d274facea681202132c52b43154d2b6929ec24438892b56f0317a679035bc06a610e1073f6b8b7102d721e1333116598b16585890140a5d761174b6bcbc5b95e5989fc0d0e40e8b1f0d72d9671305b678a10cf2da05465796635d3665840c245e91a31503015dc9ec28f))))
(br 145
(k 6 10 0xf95984fadd8a8119eb916e6b8b37c87ca3a8749ccf09b27d7ad707d4d89cbe58a53ca327e9b6bade031b19e5b95e146d70a36b8d75bc06362dd1622c2c67a80abd96ff)
(k 7 13 0xc517a254c540d84525614c94aa128e11ebb978712b63a2dc9c8ad5bc6df3010cf2ec5dbfd2aa4899628bd09f4beb21665da54b9a685d96ec57ca06c229299292a5508b9176ff1f22968a5c93d7fa2c2854a7cabe4211e4fc945192e205766b92f1132725e8146d66bd0659672f1765995f27b08cf9c88db3d5af98084251e53636a332c1950747851b5e367fa85634b)))
(br 145
(br 80
(k 6 10 0xb335c0cfa0d3d256b8cf15e56a96031b19e32c45936cf4696158ae42c4f65694622cb12b59e1627f22c58932297498babd96ff0a322d1a4948b5289320c53e927d4948b58845ab532c7)
(br 75
(k 6 8 0x116c72541ec9eb2c9ea2d8ead07b0b73595529a2d7235c298b163a2d5aff1ae5682a6828d15e1ec9ba0a2ebd5c87b32c32e6692cb452a2d8f01)
(k 7 12 0x2365198eb70c7659aeaf0a3639213e44cd055e95161a08c704cd3e9244d04a09321c50345d856ec518e22c141328a68bb0aa56e16e8b32d3e4d88b0a92c682cb57ae40ae99abdae19428cd68929ec50fa6ba6d6e2f4af035906d78d91665addfe26c939969f029aa49b45adc50672136b7a6abd7301)))
(br 80
(br 82
(k 7 10 0x1164bb2c4787b22c7312a8f3fd96af0875791624aaf22d028dacc5664a4c839ab485a665249d178d949171a497437916ad265febb0bbaf92e0febb10e859cd320ba8d26220535b0c2c97a176d4588b25e22a9abb116b324a98c2cdec7)
(k 7 11 0x9399c8f0fa459741f4ce41ca4c5e729283e9dc84a4a3ec9c94c1cbabb166175355db3c24d9e3fd5e0894099c4497437a3d070ce83bfcb092946cc73fe9e4d83fbfe0ecf5da34658154e7350351566a8b6382292aff055255160e28b0e25b1cd96c7579612c2814a44495ac7236408ad63c2c4a88e91a3593f494493556bfc1036194c1d7699))
(k 7 11 0x568cb2ce2f492043fd5a9285d966951c613610bd1027fa567a92949292b723c4d5325bb1cff56d04a988d0e254a64bd2958f3111f5b92726d7649d662041f576598d72ecb337af457996a512b4cea6b7478b72f44a95aa5638a50d784af48b28256aedff01))))))
(br 94
(br 92
(br 105
(br 81
(k 7 10 0x14183d9c476621ed1d8091f49ca787593c04ad93707a09bc46562808b123301a794f51d272b71114fadc1e827d11f3b8be24c769587735c5c464fa144810fab15069e2972716240cbc8f090a3ccc3e8e3278c9272383da8242b1e9efb)
(k 7 12 0x54a4c2833d42aac9b212a0888a34a508d88830aae82859ea5c5789788f9394b4bdaf09040a22a59dd1a49c5d562ad3115711222454b9e4156859883ee6a2be9b190349034d57a360225c930ee6b92eab0614ba6c4d9f63ed1e0ea319849356abe82950af13d8b9dc955583eb1c1f4f61f48cbece2af4987b424fb4d8fb2127dd341acf222e6b2acfb429152eb1))
(br 125
(k 7 11 0x25ccf2bc14e8922e93a3c9f5792eb30ce6789f2adae24e98acd2e11f0112b2cccf112b55e63a5428f619388cd866a15e7518e491ae539234b98e850976b95e63ab6822bc449368521e6395e7198c4c05f38a4ca68e25351148d1a7b5798e1e491a14879ed2eb113614f3514ea3c9e322327b15a1ae9f4107d84a5d8ea3)
(br 85
(k 6 9 0x9728c5bc6c2b2b73cc3c5189728d0f3c86b0f2d70eea38d83cadc8f0e28892a5894d5f1721e818a09ce362cd2ea712e25c3aabdae2373d28c0c28598c4d6e4c44bacc4b94d57b5e3309)
(k 7 10 0x26c4f94ed72dc53b1c4a962af12b14e7b6b95e0f253d2c9b5989b2226b5ba5c19ca78d89f29dae46d6e1629316309638a0a1253c4c4d87149ac55e35cb72cc5996f6321653abc9587d8584dd9d9e2967b6b9272972f59835ccd2b5bc252f1907b0de8bacd2a29c9325d620a73d94f85accf30f))))
(br 85
(br 74
(br 87
(k 6 9 0x20c309027314124b2d309dc25661638613ba8c3b8589dc792996a8f0ee638c24c52711339b1c26e4a80a62d77d8bb222989e48f8b96a71)
(k 7 10 0x24489857849369714e27ca77f897102a75288b9f614d1984a5d22bb131848ff4258ad32369690b4647dcb62649498bec96b154a4b4469018d88d96bedfe11afb26341125409232d102589231984b1c848852b4713c91124b414042ba44b58d9091f73f4b821bed1b131a0c2415c831bd232d63901424b50793788530b15a6d7))
(br 86
(k 7 12 0x10996c0484c646bd048ba4e5281f6739ec441fc9759a461234cb74bc53922717f891282a5a5c88b4dae7918e1e48cbec16f7196a3309488b30574bbeca76089b18e5148e9852ed71ae8587f0ae49a5d6691a0c4c11f0130471244de1ddf611f090594b91ea56986f424418e652922fb63a8c8c89724e3fe2e8f084c9d173f9191e52eb331d2225cd34d93f2928cc244252ec724a25c8512e7984b4daeb1)
(br 98
(k 7 12 0x212d30856bd04224852228d2132f7f8698d32ecc72de5a895284251a3ed12c71125490ad36b9ac7d8899882dcc28d2041755e89a0c4c1c6c211eaf24e2255e23da6d7a08a0a247121444c9662790c2388a50b746abe56294eea3)
(br 68
(br 137
(k 7 11 0x1090b0b5caf2e90a2dca760d04244ba429823045d1e49afb16a5382ea44c17d8a0d84c18491b2bcc126c642ec8d9145dd8c71136c1538579f2fb2b27cc24aba962d88525cafb1d05ae0b54264e539fc608f96b9229759cf43884bacd22566622be8325)
(k 7 11 0x53a948498e69b5c98a3226e4a25c2e92f272946992e5ba6c4fc58d6b93c252e236fb11b096391711e42c24b569b5e7a6b14a4243f85d4bc9c3fa956624448d041c51126cc4429314742e96f09a0922246a09f65aabc91a3ed388cf5ae79))
(k 7 12 0x1629b35c2bc98ac5aefb1366ba9c34c57c4c69ac53618e2449357c4c489e416a8f0b59fa6d5eb16bc94529662cc8f11e71135ae29449e32b30ee38a9e46e32d712e6ba6c48869b5d36598429cca526c93acc52d2e639a6d72c85ba6ce33d3594701)))))
(br 99
(br 105
(k 7 13 0x254b10be5964e11a4da7a8c18a4c48d464c52b6367d099ab4d2fb51bfc224d64787d51847a8d5a07da5e32c14c52aa50714688d569620ce931099592c469628d96c0ba8399bed2aaf12e112a5358849f6af4a87da549712a495193ea4d62d7)
(br 125
(br 81
(k 7 11 0x34bfcaf12e1137c9bc8d9ea5615e7fd36327d12d4c5093da1653c42513379de82468a544cff14a20dff1b093d350248c24af0a5a6a82c18ca54399f2426821ed064ad1ac52261ce127f91324688abd093fd1a4250612739896a369f090e31320246bfcdead)
(k 7 11 0x29c35ca54b90912e46b5d4e95212578ad216976bac42b6260e3131fe89a354e2267fab47f8ad89cb4226ad9f8b12564f094baec7f9ae2bc62899214c144846cf48926b1938a9c608e2ad898ff24499abd2a14eaf08f8c919539f47f922ad0af9288d9ea621f4af8ca556283))
(br 75
(k 7 10 0xf6ad1263db5c89c3c52849577133e8ff44d5a14b2721713176ff4a852d2b358f6a72b5af2d08c9f5464654a1fe42e267d5688ca94ff538a76bb0435cfa44913122a35685b56d0b0d248902bb4a93324e99aec97cac28cb15687d4ac2e3309)
(k 7 11 0x57d2c7f9ae538a76087d29d5e44e561467d23c44ca33e9097f95e9515e7fa9c53b5e37190539493ea8d5a35c51622af4a89512229c7d57a8d8a2541f57713878d70ad899fe6b885a555e7d0b13052a2c55b090a6c24fa2c5ae14658d347157a9e328d))))
(br 127
(br 105
(br 77
(k 6 9 0x1194f4b38694be3211ac11c55a1d4992d46923602a30819e8c125e818c89925e27ee213f2dac9c66207d9af4d46cf55980a544a8992d43f85ac9cae1f4cebb05798cfce2b1)
(k 7 11 0x2c4fb12f1f4893c9629f0f21dd175188b9336ba7c930ee8ba8ce20e2791264bac5762233d2664689aa670134a8cb17dab44454a479315793e41c770ef1b1274fbed46c515e0d29f2bcada66d72d8b10ee83a32a33586096319046a3269518a6a355e47cacccd3f0115e2fcc5f6294af2c41cd5e4793d4653f2703ecbcfe2351f0712d4f5313f8534fc5c2c50122a5d7695))
(br 125
(k 7 11 0x29c2b4ea9709ea62952c5361633f12a58ccd2ed713e2354e0fb1927a8914ec52b4f22cea725c4ba349f518c50719ac6453cc62622e4794f5322215e02b50d2263554f5192ba5c4f5193c93d4ba7c4b5350fb4d80a621124bcf6228d4a87112e236624c632952b562bb)
(br 90
(k 6 8 0x35cbb2364d911212444fb4b5da544f43eaec5ba6d461af1b1598da6c849074f438cb4fabb4ac046b851adc58b5e361c4c12c5360fa17d714aa041f52b010ce424be4dac57719)
(k 7 10 0xcf35c5b09599a6c2669b3e91227a7d17c754a95abb0b735e02254b62c5490b799c05360b15698a28cb14dd2429dae5b8a726ccf2bd2a26d470146c8c27c9b6b88328d6e19d072dd7616e6bcd42c53651d4d5dc9c29707296975dcbe1252d1b29620e36d723646d4b0ce8d51adc40a624d53d4bd4b809131832f4baed4f19))))
(br 141
(br 105
(k 7 12 0x53d464f8e627d31528c513d4050298a555f1715a2b441a553e126a599ea329a9f29a8f3e85692a9f23d4a24ca3146ad12647c934094a405f2955793d10247a3e67a8c177593ba54254ee4089f2d4aeb14dc9c2952a07b20c5b4495a444e27926238883609415352356602950fa5692ab14f88d2952f09f2949240a5491a2240ac536d7)
(br 90
(k 7 13 0x2247da542dc80a8288a9abb53853d3c9ea3327598b30f93997659a9ca0ade267d0895d91124f0159a944644993f3d44c8ca8c8591e27b4523292a7b091013ee7b592ba5566af071404de19c80a22a77d8478952bc9d66051124faa318238c4d6e9b15e16271538b14f53e53c44abd2a27c2093d4955e955981f489248697dcf4929253eac41fc308b2269cd82249115660292a5536d7)
(br 125
(k 7 14 0x7906f1e491c654ea307353b3c26c27d413e94e4d95b275182b4b3a0c9c496827ca9e264245653553c4c295f23e54e478912953f273c89391153c2491135444815393512b4d93a6d1abb067182389cd2a588255f27724c8f111228e2733c844a9c4993e11129d127b23c932b9e566af10622495398792553e0c120c8d39a54b14d8b11e4222c12b9629b12553a0d5ed7)
(k 7 10 0x9b0c50d69b9eadc4d89ed158aaf05793e5b94f119e89b15e9580b5c49cfa49e124249b6790957840aec9b2bd4e146af147090fb135b8a71629b6b8af06f15e13272265295ea70ad1f459cf4a384a26b72824d460a034d24a0fa795bd067a89815f4d40a467d58b5d0719))))
(br 71
(br 105
(k 6 9 0x5f0b61e4955dc9c2d4ad939cc20e93a8e2298a94388b516cfb518f92ecfb4aabc27b27448b5388511c44c4fb390e2b551a6c4c5119e8a0a04714aa5e12a9796c5a9c6c2d7)
(br 125
(k 7 12 0x163090ad9fc4c519134b93f122588ad51d864eb328e28cb10b1b0a464e5252d095a0c951909b92cc4a3a7e93d142a8a0c9e5a49c9748d86260e7330be1f6264dcfc8cac252e164c4489632589d1c44d1256c9e12bb09f95d2e8b9272c493c4ec212e5364e4f62e95a28a727a54e63172d6b185a95e972759abc224ad1c6c20b15359f3f4b9594f4568e31313d49a5442c71898b558d855ed7)
(br 90
(k 6 12 0x42ca9aecb1085acc92a320e689cf45350258c66a6bb3ec24a51273391d44e5a445012c6125992b44d6e9b05759a5628b2528a8996319859132c536af119213612d8af8592f2c536d7)
(br 135
(k 5 7 0x15f4b26c588913caec58c7426d6624492ac44c9473e8de1e46f59d057713)
(br 140
(k 7 9 0x9b07b26d661f46f5dc9c518b72cd2e1f4a714f2d0fa795dc4c8192f42d2ed702de831305bd068a506270b3e87b2ed4eaf05196e022bd021f56216e5b24eb30af5bc2d0649cb725689cd493acd4d03eccecf0b040aec5d936b3a9cbd2f09)
(k 6 9 0x10b2262b5222555e2b4aca2240c9536bb2dc49cb7488bb42d5e44d36b315e4894a15e95989411330b8986f29d0b6b85d96e59a2488ab4102af5d840aed0b59a561361))))))
(br 64
(br 162
(br 105
(k 5 8 0x25c1413ea8cb18ca6c2bd6a8487d4243e9f6af8ca543ed5ec5)
(k 7 10 0x89a242be4a951114a98a8d085a5cfa4f5121255dc24d720e9594185abd2ab50b36083eaec3eace260fb0b6b8952827d84889ace25e4aa725685ad42ec8fa4f6724a93c4e827d57c6412744cae49616975994112ac1141938799282bc9d83131124952b095d88590b4aa5dae07d608e31914189947250f2c527a217111124dd064a24b418ca555efb))
(br 77
(k 6 9 0x213014951325430425cfaaf8986b12fa69f4b384c644a8970fab72ce270f12e2ecaf25e26fb03ec263220e1ecee4ba8e024044bc252ad3)
(k 7 11 0x34c8983ec25a6a312e9389789aecc52127d96e21f2707d5a86b29a7d8c9f7092121f496a6a92beec6464e3135da9c28c5d9f697848bb0a53fc3c16d193ea5e260df0f1462ed4ab5015cfb195da5e4eb3038c4e3222425e27195998a2d51912e84c2c4bbec29d1a0cf254652ebb11984b4d2aaf)))
(br 105
(k 6 9 0x4455e4b9e457b141e53e0fb889827d2b52ed726c49cd72bce214a972123edae9f0f6468de52a6d8295)
(k 7 11 0x136972dc4f8c14d8950f65395a793052ed71125692a2971146abc1ae579f61635c518d7a5c2d2b15e2bd0610b3eadd2f1384c64212895d9093041f626af4d90b26dae2ecaf216444c14db5d2ab513644d5a4a84f8892554ec122629cad3c93313e834aa5dae44c4f94a6295a539e428c9ba393353c2427d2a4d94ec15d838982950934489ec44acb052a790c11c6aa27b11127593c89389b5d5efb)))))))))
(br 86
(br 88
(br 105
(br 107
(k 6 8 0x26c951494d92b1b12e235464dbfc24cfe26c937f956cb1460be3ba8d264bae4518ab1f6929ed2ec7)
(br 127
(k 7 12 0x7d979fc559dc45cfe4b8ee8b25209922e864cd437dca44593f4bcdb1daa9458c8a324c9722c458a199a6c4f98e7da48592567a7109b8f94247ca14c95528499c7d162831f8b90745c518999433f4d9dc93a7c4cd16c73e88cd053f4f5f721)
(k 7 10 0x116c712e5392729e361277da5c2fa9e8b63a941b5f629cfb9088ea12a13ecae0ae6793f270962ba9e36425569b09526ca32aa2ee868fa2c2347d45a4cee29e8b6389b10a930fa368e2b18791b4714d8591c46da7a2d4e4244d9f63dd9ca1a568fa461c425c86ee4cd1f4bd23b18574da2d2eb9)))
(br 125
(br 99
(k 7 11 0x22c4fd3d8d845d1d3d9592b0a322e9b33a791b4cd0f090c1a390e5c8188bb47282aa943598485990e6d52c9c92a7a9f8310fb254a68e116949b54a252a0ab27d294ba304b0cfe471311e4689fd65234b99618c7b21c9fbe49fc843190f335188525c93a7e8d9ec8da7e8755b5c4cc8baaa7a4fca0c9ca0ccc1b50665ca494a2d0e5053d0a325c3e9fc8322eaa9ecfe42ff)
(k 7 11 0x26cae55c9c9f25c1fe974d91b242ff5184fe42a35cb5c49cd70eaff3f8b93fd16cb1ae213334fc2967e849ae8f2e4283333abfd2ecf11b1293b92f338482eca48da5277121496b294a5e2614b292e42ac9f95e522b2578d9fc3689b2b9568d9dc258b1d84b3256b21a477498ba8f93890a3c1b64e4fd17909fc9e9414f43acfc8b90a5dfebb))
(br 135
(k 6 9 0x24e1f48b89aec93b2c4da4e1f48b89a3c24596ab1323e87d43916938ab304464fa52a2e26c70f21ed8e5d8ab12a2dcf255d3c91c4d16b9)
(br 140
(k 7 11 0x1466398463a9c505fe8b0976b8d731d1b9289731cd72dd4e24f41848cb17225ca1529fec745dbc4248b6588b5da4c6b88316646d367f059479fea367897c243bd3c3b8af130eb27116ff2dc22dfea15d85f2dc8b17621d4645a8489a127fa0d8e7d)
(k 7 11 0x1093fc4ca1281b2c42d22bb08b59850c250e46ca4c25ae143217fb1c6b9095d8368b2972428f47d16b919e65a261fca3182976b8d78d881b2d560306669fa5d36cf07d3f8b728516cb7f840d6e8b1ae975c8d7184285fe99146509f4538f93eb0455899508518b328d43493e4fb1b14f1f25f21e3a0fa8d0a5a5a8626071aaa5c166aa197493ea868d292a17fa2d8f23)))))
(br 82
(br 144
(br 105
(k 7 11 0x12e53aac55b5c267552aafb938cb3edaf290e647c934b91610cf20e6a7297173ed7645cfb60d144b8cb6b9552853212ebb998d70c14b93f277d9332528ed253d8bbfc4991e28c47cf68ea2dae029a362e2347b7dd9c7fa3a8f8a5c5d431f57649a2d2e4bd1d23446a5e8e9e54eb9099398fe4583e8ff55464d250c7f9f51a11692d1ca19fd333d88b2868d157552863ac7)
(br 125
(k 7 12 0x9fa66ff0ff4bb3c949ae22c39abe8a13d2c7358fabdfecb24e49e520e6afa28a725c1cd5e29e668d7faec49d3330467cfd0f4b899a7e6351831a5d7632c85a32d745ae442cf914669aa90b5093346849cff99a5c4b91aa36083082ed0e1621e66d711aff26a5667e4a535a1c4d16184990e63f9a443c2ca107f458a2984f614411e6693a8a899847d21693a274339a355ec7)
(k 7 10 0x3fcab0ff4db3c558af22dfecb11616e8b46845b2c99b5c3eadd2eb91553d9965551618451264a75582ca2c659167d468af4cc8b50b1c35d4e35d279289311f7f945331fe899aea79ac64177139489722693aecc155853a2ebb5c9434fc4748d459771349d8f0f)))
(br 80
(k 7 11 0xab2cc4d5fe9f166f9176678ab5b8ab6bc2c678976588b19697698975d8ab2168b638c759865976ff0eeab42c3faccf32f1165b95e608424b2970ca39abc3edfe8b65894acc7fa5d9e0de8ca967d9cc848de7dacc849f6ab1f23e5f64bdfe43e3a8b63a1c2dcaf04b8ef4b94aec1dd2f1bd1614b9aa2e324d437ca5f6c78584bb3c3791d26b0b1f6f945b1d0e2ec3f8429bcfb4387f25a6f45b1d6713)
(br 96
(br 67
(k 5 9 0x35cff0d799b1c63aac4587b558126927d22d1a31cab7cc8c2acb235c7d2565247cd79ac650f)
(br 133
(k 5 8 0x4a50f0a4a8c95638c76b897116c789cb41f50944d2e0faa32551363889a2daf19)
(k 7 11 0x1e4950c79ec4435d2346822e96ff31e5a3fcc735e333512d2358ef92924a896a8c46a562234c22d572d13e8f9af190770ee8b45e3e176559dd8a22dae8d9a9f36306b92e593d862d2d1a4f8c71fe63c8cab34d199783c8a28d116629af35116424fb4b9654643cd33ec69a1e790e634dfe63cb4848b28f9f71921248d0fa18ff4cc7fc5e3e24e733fcb931df66ba352b4d)))
(br 128
(k 7 11 0xa690ec70976591f5d895314b363aac25cc5558cb7f84bcd5720c5a7cb43ea5d8f230c74a8ff23cb39ac64438b30af1728b6599e63a1c1a58ea39a85392e3b91abb1722bd2d2ccd2c74a88daec43b1df2fb)
(br 136
(br 158
(k 6 12 0x97176638c735d8a8eaac3dac6d31ae5d98efb3e443c63c8eaa35e5a15ecb20ebb21e7d91683b1d1a9508bb4dfe22e8fa3abb559235c9e431d56b308eaacb911ac7918af46cc77da1e87)
(br 165
(k 7 11 0x12d25a46cd493a5696db40f227c8d4a9f327a1a5624e858cf3c8bb31d2b4308b7fbee5b6106d3e532256fb3e5464b457a0e591fe6d3e4f248d274ac95a4e31e4743097658ab5d8fb63cb52b5511e32cbb31cab2c8559e4da31c93aadf20e655b2cbb31d2b25)
(k 6 10 0x2e45598e5c9b463be42569fd545d94351d8f257d8c72e61e32cbb12e495f6c7968cf0b991a1ecb24614794d55257d8929948da1b1ece950c791892cfd35698f92ec4d5aeb927e92a9e95b1df6a3)))
(k 6 10 0xcb3ec4a996ab21e7d99e22c6baac4692d234657cbed8e2ac22dfe7cc8d1911a7cbed968708f4ba266ba1e26b617d91335c31d1e7d8876bcd6330b1194188f1f2c77d83d90e4652d3fb1d56b3))))))
(br 76
(br 127
(br 144
(k 6 9 0xd2bb31c22e7a56696b508b142af658af1428b63c8c2bc9fa2d962528d505760ea50cfc4452946a828b63beca09012536d1f51a8e8a0d2439d547db1caaad4ea51caaadb4b26d1647542d3)
(k 7 14 0x55916cb296a0aeca0b4c1f51da484f91657b2ccf2ec5793e3b99ed39a8d30fe45aecda27b110d38e9b422caf6597652d6f35389e4679762467dca4e31308b6598e31c5d916b5888c7117505a67daee0218eab116b534c9eaaafb38a541f6b5678a1116fb6387f2bc8b29639a06578a0c7d16b507f2bcc722e6aa109f5089545bed9687))
(br 137
(k 7 10 0x45adc8db3c4894221e7da447dc86c22c291558a725aa0ade362ac488e22be430f14e4ba8efb15e41c974589759a8652bb084be5f643c7c8519abec4d6c32d488af22c45c8c4d5239fbee4225a84916971170f27a2bc91b0becaba09410fe5d897599f4af16645a1d42c7)
(br 132
(k 7 11 0x31c5dad45d98eab0e250b4c6797659a5233cbb2cc6796f1b5a9352aa9ebe5f612ecb2ed562223696c369c5a67912f1254bd430b638cf0b367c6d6a32caab1df68715623cab0e29394efb5d871405a607188d54a0b4c42c38d562280bed8e95)
(k 7 11 0x55b2c2428f5ab4c5392abb14b1b4b32532107323da6955d887943216590f0cb43a842b8f64a850ccc7f43bec4ab4d8eaf15632c5d99eb33c846a3615c7f7db1ccb43a44599a62451187956166ab48cd38d8914065e13f878af69ca469b1e4214287ca42d59f1b25e18a8d15ea1918a4c2c8b87b1d0f1d))))
(br 70
(br 91
(k 7 11 0x5c9fe8b08b55be4425765593e0ab62c24b93fc7cb5d174b11648a0231df22bca931ccb2ac1c491629ae8ba5a1c6391648cb5578ab2b631e870f08b63c8e3a47cab07d5ad2ca0c64086af6587d45c8dff2115e29c50c24a0a52909f57610f9490b48682bb5488d9767d17655c258e26a48d0f2a6527ca448fc84438a5ca52d8587d514b990d051713)
(br 103
(br 127
(k 7 10 0x10124721212539092d576659f62d480bec724647dc045a9f72128cd45192244c4da1ca30717da5582152a314687509233ee43291368992a1ecbb26d461365d89b284b254a8c23f67a28d25ca569a0973a9427b3ec9b32d0e2ec4d9965dd9c2a96734972fb2864341)
(k 7 13 0x1aefb182699137dca442465b5e66908d3176b5938c77c891122609427d14669aa6526f0c743847a265196c4d99663a1d213791917284b4cfb948fb23cc77cd1c6992229cb518efb898c7236b534e3a0a163cb5018489b2d4cb2124ad1b5aa8dae176b507925602d328290a02fb5ccd4699f62ed1e4750944c4ab2e528d921255729318e12e875c8b946c4bb2dae474938878eae602236d744df723))
(br 85
(br 107
(k 6 10 0x4444d5220879aa2c45a468234c9588ae44b941445a6cb08727d46143090b311699353e4a10c34127b1145b14488a19cc7b30839b143995df61228895c2542eac3139aa230b4594ec7)
(k 7 10 0xd2ff12e53a44499fe9a8898717fa2e4225ca71dcf24452ab91fe2e4ff3c8fb2d50e4ab2c1dc9526e1211677182977f87713d889645a8978b87953c84955cb4c7d8a1a1e3a244a723645922fb89913222a0d0c48a9c2c92a4f5139a9274fe42fb7f92b44c97a272d12f439414452a89d0e12c7))
(k 7 10 0x88a463e5f6a3222b911b3fcb94a879266a5a1d1648d112232b3ec8891948e6b1b1f6ff51b048494e23c15cbf1b939177f9116b87fa4e445aea3629092224d5118d89594b5c7d8a4b5d1625536ff60b4c464fb1167dcd5231f711578af34dae25c3ec7d918a5bee22af22243a2d723ec8b0a18b88bd2d1622df6af093cf51f9086b8fb4915cf24ab4dfecb))))
(br 124
(br 85
(k 7 11 0x17663a4431cc53888760850b1caa31cc1348bb31d23130a3488cb31d0f1d18e968cb12abb146c7888c732d2216b3528c62a1d8249c7d911a5b2cbb0fb2850ec73ac247da9628d8a2129f9168721245a8d8ed7)
(k 7 12 0x1f72760ca40a59e56aaf1f70960c6c24652df6c194b5c849aecb25221d8e0df2907d93c6c4750943b1d4227f134242934b29d4649a2644c59d2d0f1b5a93d2361c4912858e871768d84b92250a1d8f1309794b5df6cf11b48d0f438c7908a12d6126b85d8c74a5170f2c28dad626b7))
(br 136
(br 46
(k 7 14 0x2bc7d8ff08b9ec6c8f5ab5c584f27fb2c5791f24f4314b8bcf5fe2825ac844487323d1b2371f3ccf5aed3125968ff69863a1c1eceaff35df64248d91ed70d28ebfd6acf21e4b64a2ce8218e878e8639b4950bba198b4b0bb3990f3d84834bec4ad0c5d99663a02628d322e7a31d0e90d041fd9662a7c51a4223f419ec75fe0e28b12e25da6cb2822464a9eb1c51b15aeab)
(br 58
(br 144
(k 6 7 0x16ad70ff5ab4c3fd6ab71a635cff126b95a8ff7db3c47dfe23e7daec47b4d7222c7da8c9fb1c6388f5ab4daeab)
(k 7 12 0x1fe47adc5caac7f865966575788b5ca7c478b522d5618e9705cb1d9efb172b50979f97263aacda1f64bb3cc75481b61247aac0feab65a7c4bb3e96870b56b9a634c439ae35d52b56785c9ae8e96556a31ae5c8b96586f1ae194795cbed9e35d0915527f414b5ae13f858e3555052d84b1c7faec3cae55695))
(br 91
(k 5 8 0xb52bc2ed1b43e6a1b535a5887a6c8f1fe97909e432d2e14e6d25cc7558af3fcab0da54c6d6a87)
(k 7 11 0x1f62e56ad71f62e61ecb26a4a48f3fe4251b4c32d6a7d8a3485a627ca317695146d32f85a9470935e4acf12e5d9ae26d823fcd7475a632cbb35c4f91e59d2c47cfb7f88f5c89734daf213c8b54248eb14d716a8191d1b52ecb1f6c7438b506bbed8f671af255188dad481a1e4252ecb0d77da368490f96b1c5ca127faed2aab))))
(br 142
(br 52
(k 7 11 0x67aa6aa16a55d9d4612eb70c2ab8987f96eb50af5bc3c84a36ab9ed0427c935c9fe4fd563fcc718eab918c7878b51fe4f95629d0728d275569c8432d8e96816709314c743947414b556079a1c85a701)
(k 7 11 0x51a27490a369a1f2919e2e5562ccc7508d30d7a4b3c0c2d75c97635d8eab5190b1aea1176184a163aac5d8a163a36cf89d045c93f44d4355855b1e461764588b55b1e1e1ae16a8f35d72ab17226dfecf69c844856e4bc8d8a33ec8c21d961668710ea38dad59e28296a1c43b1d5633cab17263c85a701))
(k 7 11 0x484a134c3ed5e5c9fe1217dbfda62127fa5c45b4c4592afb6bb0421c95578fb6b9723ec8b142af12ad37fb2c8484ac268210f095087dc847f9ae28d046b8fb43a12a1639761a66b88728d0422dae45d4169c857209fa4bfd092e582ab1524ba2621c18eab25e1659c4e8221c85c4d4248c45c3e42b7))))))))
(br 98
(br 82
(br 105
(br 67
(k 7 10 0x990ba328a6a351283a844a4ff41e9687a4a4bc7b475333112da4832a36c24b47d26a94a34f9a784aa6b0918e55be67a2052983b04566864b414cc28db0898a3492cb51225a7b1031d2360e247552a72d11b849f63fcb92ad538ba367b11)
(k 7 12 0x3e51d08d9aa3b310c74a85d18e8d9a846b1df2c118e3e53551c44285324a58252e224464a28e921f2c11f288a34608c11f6b288cb40a798a665f1dbc84ccc435d4e224b951c467a4511d4c9593e51d50823572b0933354766222e6ba3414e734a9024593f5915654cab9ebe582246a72622352d44a0e41e7aa388d8c3cac225683a5495a0f2f5092b06b46841a347d51d258206d22dae8d26a54a8e234d))
(br 125
(br 158
(k 6 8 0x3d93e0d73cd351a7ca044f88da68bb204ab31df2c11fe8d90623e87368c73fc7fa0ca9aae5a28c3d91f7ca1cca11f43abc7faec849fe43b1c579236388b8db5d1b11)
(br 137
(k 4 5 0x2265a8112d44a8494a9219c55b1e9ec1)
(k 7 12 0x2050b534f6af0ee53aec53a4eb32363e64e6587f6b89f9941b556cb1755e5343d93f85cb58e2cccb1962eabc4b4ca5085d46b1e96870a1638a15592d235120de3c9f4404f2405434d29a4a5822db294d6228d1828095988cb69e204b92ac2848d458a155b1e5695032c44a7a56c13e8a5b5ca6b1c3044fe4644a9f116b9ec6ba7c63c2e5a1822252b88b5c53d2b88b1d1aa3)))
(br 135
(k 7 10 0x2228d659772713e21cc7859294451b31252222479112eabca6b064e1f4174c194a228d98d2c5d91e176c11965dc45724c4c14458e44488cc488a2f1d55cf446a62265318e9071834f948a129e9eb05f313)
(br 145
(k 7 10 0x949f3610ffa6c043fe9a1ff4d8096194889adcd70eec77cb04a7845b1d2a35c53d16b72bc22e9ec79e88dc5cb731d47111965b8733fd5e264cb22d8ea10f9b091d3e5424bc8d11746be5824b4468d797d342e8b1d3ca34cc76022346bbe45188b9ec7622ab)
(k 7 11 0x27c63c1c5d88b1cc771bd8f0b16e6598e8719622d8e0d66f5dcbc5b83da9b250ca254e6c15786b2168b638329027f9ec1fea685a65774b08b63977130ffb09172646ba270b0951b529b0c254214f26a65252271d9888723498c2c4393546c258229ea6d2c84a4a35d1d099bccd69f2f8082bd6e9290b45a1c4958e5d95e45a54a98a7a2d1a8e92585a8e22ab)))))
(br 76
(br 127
(k 7 11 0xab2840f277559cd0305398246a8df610e8d29d4211322cb51d234968be6955b1c2551a18e5f05192ac72fcb5561cca0a3a1365a5f5a831c9f2fcb49a8894aa3488855d049f2fcf5f6bb0a396a3a4744a52a8d398a33e84aa351d23a8750b4c6397651851c746385b1ad468d9184467a451419e93f352365da056a17428c8922c743ba34518a33b9a556b7)
(br 142
(k 6 7 0x2d49ea5eab25ed321e699f46381e5771387a4448e3643d6665891a850f639074c4508f62a60f5923653cf5a687)
(br 137
(k 6 9 0xfb0fb8da1c5187dd04f9879f44688d4892923694becfabb03e91b0f949565052d8dadc608aba082aca122d042449b35968a08a37cbecfa41c7d8b743923350be328b72ad1283d04848a33ebe51ac7)
(k 7 12 0x16663bec9ec3c10f415a8bb31df6504f91f28769855887639141cd2a31c9b35968bb2cc27af951b1c88897a7aa77cb4cfa09593a0e73027e4e83aec939273baace629d0ed30ab4a87c9f44b556555f6735190ec713d55add1b09))))
(br 85
(br 70
(br 92
(k 7 14 0x732ec53b4ca08b52ec8b94ed3889833d13169853aec8ba0901045eba71b088b60ca460d0480d36960451469a60d067a79131699614c4c12baa4d04429829888580cd4a6a622254f9ac46963044d4b760d04878b55785914e6d698711b45945c467a8726222d35608a11ae5b9433916ec1a0c4c1ec53808a1948532d48ba0829abcb522e2295)
(br 107
(br 132
(k 6 11 0xa1404296bea5b61388af22ca31cd43294741468558542f925e28c73509490c33d14230d84ba53c28cf50b4109f8b7b4d3f2dcac309124d4a28bc6e7b11)
(k 7 9 0x8bc6c4456ad31f288a828b2c24be02585017c88b91b7dcf6220e6811848ba08b49488b34e2229c610c28ba0cc4518a76384467afb2d55e17c88d9c53be5a64f5131113b8a66d1112e9313897d16692366392d2d54627ab557888cf5a64bd134f5171d))
(br 87
(k 7 11 0x296534f49ebec88ad45056eff12960820512c1a0c4c8b8611c5461c52a506260e3170877d8878bc467a5044a90efb2229585322e034b182a0c4c306468b8fb16a7da2f2388cf4d3452524b622216c112a30c4682224a328287cf62f3122e2d646081a6d045ac467a2d6271d08953e36959471423898335252a0bfc43c444490ba7a56b7a58184bb411f27126a7cb041c52a43c467a0a09758e5bb062709)
(k 7 10 0x9f24e49da6772569e94197a26c727a42d2ba592b22626b70895b8c77d87731cb7848c70fea71dc698fb6397c3058e31d4f671314445d98f419ea2651adcd2ff0c1458a0bed8e1fcb728288b1c2cf4198835d9cd25ab4dfe31c505119eb4c6396e4f6228b8e838a2cb0982889f63051196b1c93a2e4bd29a3973174c19a8c10e24d5825f14f9aa85fe27b1788b4e1287))))
(br 142
(k 7 10 0x4e50ea1087508a311287889441ae43a2cb55488b08b91cbd134f50a16a439471110e8993f2bcb722d4741449a42e4d7978a72d435d0b4189834caf47ce45a91e9ec4427a7f8b888d3d3d4596a71202698a0d3e269ea150e811422d48b8089ead622445012a497a85a62bc57ce53144450a631387854c4444a8c22d0250913130d72bd021171144cf6825d)
(k 7 12 0x4f47da820fe9f4394134bfc0e25b98359969411a67aaf05d5a9419eb5c4053d36ae43fca09f6d72ea5b29029ad52a29a9596823d126d0d7a696a959e92d25427d0f3d408a0a24952d4ff16aa0b5c4389f213412d495578b50d3b38812fd05fe2d44092a47d05af3d2ec4421c9512b3d283130792555e0f24aabc43b1df627a550f26969b5c257119ec24daf9)))
(br 91
(k 7 10 0x11345a9c0f2cb22e7a89abc476361adfe22d8ea31f2469132568da8e3a4746390951a268d96a8431d294681828b9888b32e7a8d5c8af8e88e9f246a2c4897222d1aa7176a189c3c46845b5c39888c6dae9f2be7a2964767b1b2368b2844448ea7a8149abd0e22c28c6c5d9162ed0260a9c2063aa189895be427b112366a44d1d7cc6c5853d2ed4b9abfd46b5)
(br 70
(k 7 12 0x32c6bb4c3983eb4dfebb11622cb90c19ead5ae24e91111849ccb90b399d277dbfd766b1a61cc7f16ad36b87307da8367348faff1f687ae57616a5b3ec1747114df6d31115cb2c226123e87cbed0f29aed5e95048d722971729693bedfeaf6587323c7d9965abfda6871fe49df608b8ed12225f6ff698c11f260cac47a25aea3)
(br 105
(k 7 9 0x539cc5abfc5496ad70b57f8b56b840abcd77ca545785aa3dae07da9a97117fa8c22d5227ab50513baa45491e898892916a53cba8ea7a730f665a3df227a8329e9e93d5a96c2d69a9685147d88ad67afb22d0287)
(k 7 11 0x96a7a35cba252d77c828b5d02fb0579751d6b8af252d77ca848da1207d7ca543ee7a815782ce97a7b1b3395e815c91127a5864e839cc1c47d0d2958889540bfc22e224f49540ae57613d45a044a92b519030694a9031b9ec45aeb5)))))))
(br 90
(br 92
(br 82
(k 7 13 0x4049fc863a850874bd4243c5d9463ed0f33d8c20f332eccb7f836d2c1a5f7336ba2c21d161bc874b99e25d766bcfc46b4e434d08725e8b19e565969712f6ba8cfa485494d51ac112136aaa04d9b67e95d569a2864867e95d563a0d7afa351d1618ba56584ff53cda3fd2b83d2c6b8da14e6bde63b2343e7b11)
(br 70
(br 103
(k 6 8 0x95a32971a648516a720227d833d20260a5434e431d107a5a5e2167a2885f0f235a2d0222c35a7d8341)
(k 7 12 0xb0cd54110f9ec4424e7fc869a21f3d889e4b0881a090788a549e89a9ad82d713d388852329e9c642102858091f1ad821a7218e835a9c46cda204d63ca3c53881404358db3d47b4c40b5c3c9a657b2cc1a08d724e4485d9ad5da7a574b12baac843fd1d8f85f1c447dfe8b9b51e29e6d17669c74d62bd1b0dad36bcf622ab))
(k 7 10 0xa725cab27c4b92a102aad3556505352561e487256c34d4f8952569f3e84b9a41b4d2ab0fa22cbb1ae5d9b5029f9ec440fb3d4ad4607d34cf43cc3d7627b411172111e49895c8d3e75679134f4a1a569ec8490a7b112261c64248622216027522e27ea32bc4b91e2aa6551a7b416b94f4ad3d69a05571d)))
(br 127
(br 140
(k 7 10 0x6999e5d1426d09a2bd2a8489532cd22ce950cf4a9a42c92a479af0920e5b91b2ec8b679827da0a342ec5d80942608468d33ec84c125a908cb2ee5ea1a6a94155699767d9792f9c81165ba6d827d4f682b1)
(br 128
(k 7 11 0x33cbb09f7d9af3d10e4da5e25469a6d3e11f3d0bb4a88758d1e23c4ad0e5b09a0a6452cfb4492a4f48926e1226c8919e951ae59cbb4ac247da0a3446a5a4b4478d333df61748d6bc6e7a2dc4a96e572349e896c1e9669a7cfb110cb2ee5e1351a13efb9e8cb4f622a513d8d85b9f4a52844ca6d76484848ce285161c49957a1d9650d4f1329b4844c8994d8ab6bcf5a71d)
(k 7 11 0x2c490a9444e8290c7448511a588891a40adc99a08a5235f6264a569888aac55a341a68f3ed0e9914b9aa42a5658cf109a0a3484869426829911622eaf55834a0e9f1072fa65760fb8d9a59f111591f51627e47abc9f91e8b6589b1f6469f5761f435cbb5969ac52b3d)))
(br 85
(br 107
(k 6 7 0x25a849018ea5c448f258858c952aaf13d4650224a71255621b489888aca7b1113584a34329369ec7602d3)
(k 7 13 0x202889624ab2c444f92c64a8c959808994ab4d1304c9632728a9569889162951114a9a427b113e52b4565abc24288cf5121762bd972780a941b4a769846962718c8445a66d234305414451b3d4485dcbc1b45d4c92f52cf48d8082bd62cb10225693d5562d34ac244450f424af65852936224714395ecb10e21d4e29c874db4e031d))
(br 141
(br 107
(k 7 11 0x4ac444252a8d13d88844a8c9b46adc204fa2bd2ab11358ca02a512a4051a4bc9ec063a888a130511528929c413e81a6a4a7d2929c88113e419366da6a3aa114d92827cbb599ea5562d309fbecfa50a5e29e7a1433514280a96964a89ec44a6a7a8114b45a9566465332824051a0fb4148d634913d80c7546cf)
(br 105
(k 7 10 0x16317162a71350b14acf6ce2862e2c48d2224451a305115287d254889c5633d12a8c93550a4b4d53c24266874f54e2bd0125697a9c80a1d431d0f93e95e3ec92b3c80be50e1f56222458c654a27a14a889f50e9f2c53616309040d35627d25f1d29a3e50ea550884a028d20284a6405daccf612b116280be52b27)
(k 7 11 0x96a7aaf15e0baaf9ea643e87d9ea264650114a589f27d4d91350adc1329523aa123a8896e255627d848939e49512d3ee4e991f6b1036c4ebeb74d87d99c80adc80acc8893d80a9c8b9191327f9394b44d4e44c96d2d6ea152aec4082064e5ba844ae968c8b14467aa716e3e51d53c4cfa1493ebe428cdea59f628ca7265662334d50c249e96653d431d4388ca028b22280acc89a564b51d3294d8ca854acf)))
(br 71
(br 162
(k 7 10 0x8d2222270724f19589f4484f95b91a58a6ca593d0af43c049f9162255f215281f64a9ed2c93c6562cb041d4711296b13e89eb5d2a12f40c244be7ad74760222c5894d40c2632cf0e6438874d91d445ae1f687679191129ec443e48d44c854ad3)
(br 169
(k 7 11 0x58b2cd312a65962af0bb589f41ac88a6da665a94518fa528b11627d5dc4c2cca352885a8d0e3988d264a6a22589f44c91a58a6d762dca592a9786d2567a991014665e9ea94939f24aac59627c20e954c9ccaf13e9b04dc1e6626ccb938a12065e87142a569c246596e878cb2ecd325634e0e34d3755508cb136bb13643b4e031d)
(k 7 12 0x25b59234992c458b2c4cb4c283592c596af0f94c91a5899f130d34f8cf27e22468fb32c8d58b5c2c596235191f232e5ea169a264848d2c511405aea512a1365990f2f12b3d4c88127d4a0baa17c87110f012551b09)))
(br 64
(br 169
(k 7 12 0x2cc3892a50860be4fa28d2b3ec9694d3ea84b3848fb2cc59a854acf10e10e93a853e3e44729a8ea855e0d63e54d2c4c63990f091427dabc428a5a5e448fb4d8ca7aa553b4c5094e27c970ce5ba9c58c4cfa44c4f9ac3f93eb31194065e1ae7a89a9d4abb)
(k 7 12 0x7d14b3ee125287da5e566570944cfacf202257092bc60a94fad30b73e88947453511339f54abb0a33e9a65048ba0e27c973ec257657a5413e7d529822264be127d67acc4a895468b13e9254f4952344b9094ad464454152d167d6788ca94388fa4aa7da6d7))
(k 6 9 0x2544f9f40ba954fcf426ccf2dcfaf90d380c74388fa2a4af65888a5e90c0536448d733d2a8d1a68887d112bb809011f582093c05f6bb34d362bc44c44c113d7d8afa5c0596a5)))))))
(br 92
(br 142
(k 7 10 0x4692eb127a4ce9a1e4a722d0b211164b98e519554f49eccc55d3d0b010c725d4e27a63a35171127a22cbb27ea7916c7988a1a7b21a684f692b122f2114f5096331428a72629ea2e230f12910e14cd71f69b495893353ca7a1c438f221d4221d6285989434cc9ea1e83d36424ac9ec244c53d87a9e22d3)
(br 70
(br 136
(k 6 11 0x48445e433d29e31cd7556ba14e8bcc54f878b145ca725629e86b0a626514e4ae13556992118e5da54a1a5698ac5f635c48d31a7c3c53a128bb4e7a6d1624fd43516422eca7a582eeba53cc61f07)
(k 7 12 0x4c56103ee676190cd48081650ea1949550811b6ab2958a149eaba84a2e0d66bc653d0975d9ae91c06662548748487c1c45c3cbee423ee274994b041fe6ba133d3c92a21c955083ee13330d687d25824f491899c8e5e196971966ba2cbba59e48717695809070a4c5e1e182c7256b0b4df7270b74598e22e321133345da64fd337dbfe4248cd329f0f2568ca9e31c976bbec465f65554969c25634d))
(br 62
(br 105
(k 6 9 0x4c443d252124210797a2c4be0e9727a83a1d835911960895d2562555191ed2f2c6434d262958b19e8909632b2ee7f9ae43cf6ab11)
(k 7 9 0x22ccb4ac88cf44ae9aa102cebaa107b4394f85b065222c95b1cbb1428092f42d824be1297a6c6454d422a6b6a850a1e48ca869a20ecb13d53d96798894f31c49d134ba9ebb32d830f2429885892b50ca50a2b28b23295a5c4ad2ea3608a7a575509728cca35e576d888951e4890971e4a16bcac12e51b5c51962c795c669afb))
(br 54
(k 7 12 0x564b11636110faccf47d9564645d99efb1f6d74252e1eda60d33dd654212f45a8484a5c4590e3db4d634d11943895bed230ce80c652e0bba6c055621da629c1ae678ca5d6244c48627291095b69ab150a144b8a729e32a2c53d1653d7679879310b1aed5443917424f629c8b58cf5a64ac7912baad75f711)
(k 5 9 0x11720224f4d60a2323109a6c645393f24280a228b14e44d2145b06be1ecc1a4aac30521a6a22d3)))))
(br 80
(br 99
(br 142
(k 6 9 0x52531123a4c4c8993f52531879a70714934e42899632b0d32e87ca14995262629280c8d0f34cab4385990e499170f34d634f)
(br 166
(k 6 9 0x405274244664e95084a4f194a841e667dbfe428d037aadf6256130b0ff83869c264a20eff426021b5271764586b53bfc23d03098ccbc69a327d869c1c8cbee4e46612b1)
(br 150
(k 6 10 0x26283d648d03b8d69593f83cc6b30b1257d8c1495f2586163fd312350b12593a9ef9a5a1c5d96646860a534908ba5a53070fb4d6c33f85c4ca7a0e7c8609334f80845d8459974c18c8a7be64b2f)
(k 7 10 0x979631925e1fc8b58acc4adf62268b426330b094a15f625295bed198591308745a9ec11a7257c9290bb2ce53530b719e4a22cd342ac48cc2ca4a4a52525a7be6ba7d08b5888b43935524ba20f2921c5b516b108b2be5244c57d3e6a4a443a436da4976c252453917551f6486568cdb50a1f6ab2425762643c95ca4f9b6a2d828d))))
(br 96
(k 7 12 0x121196459a6872330b0fb85db4a5a5e2ee261eccb26c8b43845c4e172d15e44d762dcaf95a345788b8c8977d89b52d0b5b885a42fb5d841d0f2d235a6732167c93344c57a548c9a6874680e6bb938af20c8b6bd2d139694925f1912a73a6c6c34c84c65294694912a8729e8ca26979134bcba46cd65a1dc48e023ee429b1294aa42176a797c669aff10e578ee458871dc459744d9682eaec43a2d1aab)
(br 93
(br 127
(k 6 9 0x4a47da3212afb4666a94a3480a521ed2f4ccb4a7a924ca26485a71d2021f63220f010a59ad4f199787d45d19232fb90880c1c96a52938a797c652b4d)
(br 85
(k 5 9 0x46a32a724f4d07736c943ba141e4732254e990ee4748d35adc3d88b0f6895396e47492d34ee5d)
(k 7 11 0x8d25f4d1323c8994acb42665a1a68cc269b2725b13226a4a031d08ec3cd383a3226c83c75274f89525b612149921f25a79094747dc4c3d91b612624b6c25d14b8990b3ec9443cfb599134bc9585a42993292f2548ea26699f72123a3e9072e8671dd074ac2ce72929e29b019792514e5d14e992de9689826e9b0915e3fc5ca76988d0a74ccb44a9634d7d824a172911342a352d536331b)))
(k 7 11 0xbafb4b93646c8f24694a3aff45842ca421d4f1b3fda606735d1681ca40bad7458fb1f66512da7884cbe9b1933c6d6608cccd36975bb3c1ae8b5996e0c68724a7b22d5e21d21216952dce6116b121e7da323ed194388b5892b4652aaf478d323a8b2dc4a9093ec45c64ba47532af7f89090e132734aabd56cb))))
(br 74
(br 99
(br 70
(k 7 10 0x16120f310af53869bfe667dc843ee628c8358f6a723298a2ec2b11fe848fb051bed5e81212b18cd340ba329ee665793108e17cfa4ccd71914d8cbed46065248fb43cc331092266359f6671f4c31945b0421669458d791853cc61e14eaf10e85cc5f711)
(br 105
(k 6 8 0x175253252650f3107dd36332112d1f63207d8c9ac8b97884cf4459f63ea67193db04464fa9e81b4d67d9253ec669ab1)
(br 85
(k 6 9 0x85c444392b85cc442cda80d342654d446aa40410efb80d643dc44cb3d091404ba404db1924a2650214e3590e7b2630b888929b4a6a8ca7a125d05e59a66032d)
(k 7 12 0x51b04fa167539ed54b68d229e89acea64c6172d29a60c6442e624c62228ea5a86a7c4487222b311198c2e5a2cca9cd443967119e994609162eccb44c1f6628b266c18786d404aaa9b2b0d26086d58cf5f62020f685ca4fac18c911244812029883d8d785c464a13185c45f6a90cb22e5e2127fa4f194cc873d9132233185b065a97))))
(br 96
(k 7 11 0x459365dbfc35df28d8ff80c8d0f0ff9691111785ca51a29a7312d1e48da6bfe0208390be413299aecaf40d4c2bcd7a6c6e7afb15911b79848998e6f9a28878d843c6caca52730fa96bfe62d31fe23f2d2367f8bb40a366a28a730d384a047d845a355effa6822d1a6729e99cb45192e418859e4975d9f415eff49e9a85bee5319)
(br 93
(k 7 12 0x588a740d34206a646c3c46d532167d3984cd4d0254c888a319e9a9f7f854e032d080d66a6589f33d3285d102588204ce53bfe034d1fe0e640cf55f1146bec9684464b2d252fb12729a7d0213627e7afb081a6c65fe9702e919a693d4cbfe4246cff588b0cf44b47d8cd347ca6502d312544490a025d3b8a314c88a02489752e1b48892d809225d10196a654eab)
(k 7 12 0x25c12e8f45c643fd16fb11b2e9fed321645853c6df6b311e2ae064581f745908a5a170f23efb889cc87845ea73d7d9a62350b8ca3c4f5f629afb22e32ff04190f25488fb1f285c949990885d348d24e85cb47c91746cf622ab5783395e465168311623d5e8d0af7fb4d62cb))))
(br 128
(br 125
(k 7 11 0x14d2acff2663fd458fa1d5ecb1214d93d2bcff12e57aad9614690bfdaec114d539661f4b30ff5393659d4c266ff49d4e13eff659ae7a15e732ac4691726ca7a6bfe42234f92cd46bb0a309a9709a44aac43994f6534a6c84a6966a33481964f3d0876bcb5f2c7)
(k 7 11 0x2eccb23c5b976ff14d3e8a6cbc876592f53b1c4f56e14e4db0457b2dfe0facb29d8f2314e305069e8bb3051a4ac97c248db5c26ca76099625c25e5ea75dbfc84b1e9b1908eacc194baa7638c70f243abd964245d86d63884b1c8d44863b5c9b4d8c8c74253d1f3250c73054e8489e946979f2c7929646b897aec4b95ecbb18c73050e650f9929365aab))
(br 68
(br 99
(k 7 13 0x2272d12da9cf42cd0e9091110f539e9942be320fbac9f290a226521257927199e89929c98c3e3a494810f99ec44268a3c96162a622444998ecc65aab119a6843cc65a24288abc40cbd5312388a42f99eb4c1f73da687ca9b3db0857a9c9e92727affa6bee42988538af7dcf6228d)
(k 7 12 0x699f62bc458872355efb10ed347890c8c8c9214f5a629b210baa6a233d7dabdfe131879ccd3092cc50e51d119e89ebec9949642af55b2c14e81a6a1e1e4409137fcb446ca6a22ff4f9f21947c9e6a73d0a6bfe4240857cf6228d7d83e51b22eff9ec44811253ece65353d235ff2169891444188b3311a63cc8556bb))
(br 62
(br 140
(k 7 10 0x31c30acc5d87d94ebb7f8d31ae5163c8421d2f1ae59a8c3fd763ed8f21a6a045191692a9a5d98e0876bb1d4d69ac49787b4be521a68b58869bfc4092f7fd345d903294d8ff0b163828e5691bec93a5697d3d034d2921074f40ca5aec1)
(k 7 12 0x5dbecd31f61ecf969b1c43c9709730886af658971e5762eda71106533ccb35c43b1df6087658876bb1da6b10c12edfe10ecb3058e26cbb32c6091ac78784d96246d66cf0791956613eb34850b2c536bb057bfe7acb2b248469b2887a991a85962c77d81ff214daec7f94ec10609332121dfecb16225e8ea8f2127a8765b1da731))
(k 6 10 0x11b31484968bb32d1b6149420ca731cb8b2cb3489742630b5b898a6ca75d83ed225d59ca465a529e91a3eccb2cca72eac4116cb26a9b468539364513653d24814d65ac1))))))))))))
(br 102
(br 124
(br 90
(br 104
(k 7 11 0x4e52d8bd14409364d52b1b1074264e4b62e49d0725b17a6a3c12d87a3c8ea5a9752b2c0a322e6626e1f378e89722e87a3c879460d48b9f69a56cde5a45c5360e8bcb68a18aaacdc2c8836291e44eb7351123e844a8c930fa9b23eb61f4ad34cb489828e6f3980d1636b7)
(k 7 12 0x8d90f01a499aac259f3709321d9e26e935bc6e42ad023d76184bb4f90f21e8f05144c6d6f35a08bb1272ee1e9f21eb747502c50af8b82052a44b3c4dade360cf2dc81458b78d95f390bb338a1a6e89205162de36859085d0b79bce424ecf2de6ead19e4e45e8929b598495b8c9126cf2dd5b1b96852a244dd545b9966512b8d91b5bb1433cb78d88db3cb79bab63b01))
(br 100
(br 86
(k 6 9 0x8b9b93b2112a52c24428849172152b1c29555908c723c59a5422d8ea580cb40fb39c6cc721e1f6938dd84e221e84a3c99a127dac29d16f1b0d244b1e4335)
(k 7 11 0x85d142730ba2adc63a3631d1baa91742c4dc6e8ab300fb1ba2a6d6e0d77dcd485a2e52d155e1f48b065a2c5c6387d23665a2bed6609b5b8c759a1490a1e998c742a967a8913d11e26f099ec9c4788122e41e127da3e7b0f0cf33c6d662042061245a3c41d1e23e37315da542ce2e16e9b2ce3645c5d94d57bee4212759c5e7a1ae35d5e5056675166a51665da565b01))
(br 125
(br 150
(k 7 11 0x21e4b839c84d11d58ead11226b555691b2052aaf0ad346362b58ebb04dc6d665550b46c8d98f0156b3c2ccd79888da4755809a22ec4f51e4bacc11b499c49998a02af4aaf4909171671b31c999888dacc98a652a2ce026888d89d9bc6563c848d98f010489bc6563b455aa5)
(br 154
(k 6 9 0xc746c4a98aa513d4689ea354a11b4ccc52a62abc4a8989e54ab31764845150d8e08f31cd22cc8424e8d9bd8ed1528224711458f2146d9ead)
(k 7 12 0xaf93c5c15e9d90c4c5d96657c3c2c55a196b12ec44acc24d62ad428bb1a2bd4a98a4841fccb272eccb52c2452868a964e4861e09990a14c51a2346622b642a589b1c1c485296262ccbb2be2e2bcb331ccf166a58d867c6e0213a4aacc4692a1948d80a964345)))
(br 135
(br 104
(k 7 11 0x1eca511d3dac45293e1e49b23d62cb053ce7338d852cb6161e419e528323c4c91ec70a525a5c568831948d2172d529cd9614a534dadc479625b90b4f8b126c12b2d948aaaaf358da7d1a0e33f23a9ac244acb52ebb)
(br 98
(k 6 9 0x2ecb74ccd44ca044c8a232863a944e83ba7a4f4cadcf20a6b713e4caed1b310bb4f84f51a9f2b420d138d8cb212bb9ea656f41)
(br 86
(k 6 11 0x11d33350799aa444c8854d56f4113d5b89f32cc72dc9ea247184839b2cc74c8639dc4c8bb32d261956e52cf52f212aa4c8b72948b976659fe7ab1)
(k 7 11 0xcb0cab30b165863ac567550b32dd0a264639332d5283fc245b91b31d76999a85d884af5661a56e850bb32e668b92184a967a890812949913331949271844085d4de812f682184711614fa061252ccb8bcf5662948d11a6112d46a6447a2e1847109fb0a06120e2794ccf57695))))
(br 75
(k 7 12 0x254ad35cb311222d5ac73444c82627da2a6cc72629eb2e6632cc768c1c32e62688ad296b329657b2e7b1713a63856ccc56b463b0122e1667d1395e96e65296621665dc5c85a122ee2e38cc52a0bb52a445b89952c8431e430b085a564c8e35590c244848f52c5d5a5045156e3a92a18ead52cce0229441d4ac72f42052a32aec2b4ca264ad52adda32d)
(k 6 11 0x9b28ccb10745d02040a2471a2c5d016babc13345d47454484dd560225aa2a8da228a8b629554d545314aaa6aa2b4636b711262852cb513107a2ac5a2c7))))))
(br 128
(br 100
(br 146
(br 99
(k 7 12 0x598a9284569665da56ca57256458594caa109650966a55dcbc2bd421263790eb34a9534105da554a5790710e93a9f1b548952bc891274ac1d66023cb3acd2cfb44c8446d1ea911e28e791c5667da555a7b0a91593da952a0a53291283aecaf5084b9ed5a2543dab507225670b)
(br 93
(k 6 9 0x93af502972944ba0e2148da24815e94a9b0aca052e15924f414ba041a60e8f5987352a5433c7b25d0241c2eaca655066e25636a1)
(k 7 10 0x8da9452ad446e4613b0b4b94a42c274af1b3dabc2124bc9c6bc6d36216975a90308f39c6c39a5d5acf1524e8972068da4c4ba2d5a42d2112e45cfc85ccc2f5121cd9f1b2462f90b44c0d36b709b2bc4da16975e8f622e57c9d03a090723e26e0f3f0f62b49b2b83d9fd2f83c9c3dacaa0abd1e2dc8719c568b74dd7c4495a8308916a9b3387b09b5491735d2b414595c0695497b41939418b89b6babe36b3)))
(br 150
(br 90
(k 6 11 0x972ec4b91b236715ba6c23d2e2368f5789708f4492e714db5ca9a16a0816cbbb09372725f0747d1e2bca989b9799c33af419c922ed0636b324685a3e48e3647d1b478936791f2972746d66ad)
(k 7 11 0x714ba369b5b91b5143b87b4d8e244b5d5e2a5662bc9710ba2a2c4bb3c4fcfa4591b47b1ca0a12b3569d42b59e0f641c7b37aa41ec874588d9bc8b47ab58e23cc746c46d1e63a2c479659398f095990712784acd769518e6b8af2ec1a6363fc91d3cf62e95ac799831d2abb2cc1666963ab612a5))
(br 158
(k 7 12 0x7fa4eb524615e7b639773305292a73a68ff31eca1665da1418f6559a5456a9424d9e28297a3d665dad64f0915e49d6629493acd771716a2d59e6389b5d85046bc8d0a1af235aa6d6e246b716a52b5d5e2d40f66721c922828ba4e41479090da21eeb416383d9e46d0f68b2466b90e4d99c712ba541a51ea55987db3c3ed1e41916c70c722eae3d88518e95a0acd5b1b)
(k 6 9 0x29b1f1671711e4d97611a9b5b89b5787da6d671b22e2ec52a9aaf0c75292a42acdf65952f0b34da156a16646d9eb545c8d99e578cf5dc22e7f0b63bed5b21))))
(br 94
(br 90
(br 142
(k 6 8 0x2669728c38912bb071479371131b5ba6c27caf8d896cdc48cda4494b1b4db5c9b8e24087113747a2636b3)
(k 7 12 0x812828f21459c8c1fe93a3d766b96717089478418514dc8d6e678a513708d248e72344a6dae24c6f1265715e812828b84095e6e8f59c6c22459a06c291a3e2b6b70a08a29b27e4652b5ccf26e224a0a552f939aeb38dcb4426a641d2740e6e2dccf0aeb31234db5e364bc811c42ccd7848bb4cdf75319e103095993f371664fc6eb225cb308959a3d370d79199e24c42a6c8111e8959c6e8325))
(br 125
(k 7 10 0x45c4d8b3428599bc579948d4a8511954b1b08da3d5e59848d5ed712eb321635e4665aa8710bb2be3e2ccaf8dd352a25f1b48c6b9665d0e6519762558e2cca311b6babd064bd354b2d14a4b8a525d36424bb46d9e0f6a50f6a310b40abd8e04ba266f091654d9595051327095a0c6d6631c972369b136294f649abdaf25)
(k 7 11 0xa326c28da226633e3614607554dadc5b91b4f8358b79994f67c6d362671b57b5c1726b1378ea6cc709d26e3ad7998951ae4accc4492a52c242956ed116e26ea54798e0a289035a951e4e9a417667cec91d8d2a81a68c7a0c965a97)))
(br 82
(br 142
(k 7 13 0xa4b1c224ad63acc84a4a27c8142825b1c45893524ee3f9946f2427356899dc549484babb1332571b218998cf8d9cc54ab26527e8192925142652ead45d81aa2c6f639093452e424a13442a4cab52e89ba2c53c7f458dec72421a4a1848639a5a29756cb499933494d14e85a9a33f49c6bccdfe314d116657a845b9663fc51995aeb58d86584855a7f45a858f23)
(br 166
(br 125
(k 7 10 0x12ecb26e2054621c50aae3d99e36b303da04594e82891b21a288bc851f7f8d78dabc286362932d08d3bc6ca2c86ae1dc90db49694590d5d0223f2d12a50c853725d177faec9283c9a47b8d8969ed2b12b50c8616c7)
(k 7 11 0x102bb9b8b314f3baecaf35e362bc83aedfe24253e372f21295c2d8e2c6c73fc56c7c5095b090e6638cb2849540c940e6692056e1a58ed14bcb49984d95e62a353a0d15ba3636256a1638af2b431cd799cb5ff23))
(k 7 11 0x858ba56bec7d859bee369181e636fb56cf4598498de650ca671757640c3dc6e4625e9ba2450a362851e6d1966bb4459897659764f8509673785a056a0da4aaec4cc9bc8576579cc5a96657a3c6b996598a324e675d87b57a041424092b331432185b1c3dc6df725)))
(br 142
(k 7 12 0x10abb176cf18a05dab5a2b70cb26c8b4256e116b7569d52f2d12d45a6668840ade4a508cf2bc26cb9aa9a2b7051b456ec546c8c1579ba04ff838346364dc8dae2b483a056608b28e7e81c1ca994656a243289fd148f56a5c7f8d18d8ff8384788f3fda2714b97144a34578a3838af28291a6e6ba8d1227e8b2eca9b2d2e815b8519944992e8f91b47966ad1125ca359eb5)
(k 6 11 0x6587d2e4ff5da5c6595f2311b5d822cbb96a164e6369523e35e364b451c6e72892e56acf12d45c6895267c6d6a1a296c6e46b7)))))
(br 100
(br 146
(br 89
(k 7 12 0x4a8b1176579162da849532ca44195e26cad28450a54ae2424aa1c33916d72bc5b32c6c4a9421533fa5441cf632a869e14db0a542ee0eb0a5d6a810ca4b95a52821c8bb2995420caa1204710a7d8502389ed2ac70a53089520e32ad50220e95388b2995628f)
(br 103
(k 6 8 0x274b52c41c56e5d9629b12e18f2b4587f4d8a7a04839ec22cba18f2f2427fb299576a11263f9211652e1c481a3721398b11ed8ead)
(k 7 12 0x2369fab4b116a970ca4ad0b4b8a5a16a6d8427481a5d4c19697292971b3dabc2635342cb12425e90297162714d858a169756adc2c60e2d52e5288f16140a5ca54a8256ca1dc7f5287f23e0e6515349cca09fdce8ea7ca4ee25487ca60e7b50aec1f4f61ec975892a12ebb1071163fa95766508b58cad422c42c6569725652a2ca884c98642589ed5ac7)))
(k 7 10 0xf6bb0bb4aa42a5042d047b0f6775dcd453d665296a42ca10733d8c718ea585c86aa4a4599163db1c8dad45b87b639131271b679ce6aad1665094a1074798ebb10b1c58eb34a8b31661cc3d9dd76a19acc42dd0a215660b0a052e52aec0d2491ec8216b61408a696ab2d84e2b34a9350cf8d98e2d6c27116a39a8219e6391c2bd1b6b8691858e733dc84428c752ac55b3d))
(br 125
(br 154
(k 7 11 0xff5192eb512e25d5acb1122852ec71212931bad8929c4890f6a19f91b31e62af18e09f3711aff2827fb1d1222438ab52ebb1164b95e2173746d660ad90bfd7648414513311497fa56a1142d163a944b9316b842cc440c95665048d98f314a851b1c578894bacd721373fd2ebb68af45996a2d452a7a2f64ab344892ad4a09febb508810878da4d7212d63c847125e50a955acf)
(br 146
(k 7 12 0x44942b32bc56b1cf61ec26e63cb4655688da6eb544c8485a5e31e563da86b2a528e2945dd1ea68d98e1e4b51ae4d96a710f6a1142ada68cf2cc3f9765792e81242408cb371af1b0e25692b50897284cac7acac4063a24a365988d726c25d6a8925428e97acd5144d650235d62bd)
(k 7 13 0x4b95e56a64344cf046e9ad151b5c23acc3fe4ecb428975aac4449a211b6bb456a133313452abd25e988ad11a959096249c5652e46b1da2a505da54c54c8b0a0456c841464b9a58ed112a508aac855a68d354a2544acc412eb55db457b2d)))
(br 135
(br 89
(k 7 14 0xb7129938c25c8795b9d44d53d05ad554220eb55c9074f52b4d12b6113550a1450c953e8112d1951223d6a2751b21679989612c3250b592a2502089338fe3da041ed5e6523ac750a9404aa04578ce5bc6c8f44cf42567a4bae68210a30c6cb998af41feaa555722b63fd555a2b427eb63f8b94ba14a59e8ad12e6515a5092911e9bd6547329fe4ab1)
(br 101
(br 82
(k 6 10 0x4bb44a1216284d18e9cc4b8978e99425da2508ad3145bb44a1398af102509a29732ca468a745a8f61a31d2c4ca8f23a58a1616250a4c68a5f0614392c2c4792f1d32881344449e4f6c7)
(k 7 11 0x1a250c1c689429756ca48392e49d4224a952855e810a6a066ab9024c975691268c74d22e4b540adc4b8929e55e24a7d1319aa4a8920ec55b89a935476ab215055a12e3daecaf12ac7508839fc9713da0a3d6a991a2215425a8ad9e4652d67a194d11595366e949fe4ab1))
(br 93
(k 7 12 0x50a64bd142b11725689f4a91a13258c9535509ec26a8f4690218b415b9172dc7326a8f20450b1d325049b98f313457a891255e84aaf69a2c45c9a23458a8d28652224ad2e4c516e4953ed10f640a863b07093588ad284951a265948b11a2bd17a68add1e1254fa544d51d5ab445a8b5ad92aa1408a12b495638b15ca5c09792a04994a825ccab15688d12b0b6291d11d498fead2524c4778d9ed42a5)
(k 7 9 0x40c2c52c6c2666252b142165e9cd4a4bb444b8975c86d4c58a9316a11ed152a4a14a9724a5cc1c3a94b3129a6c2de36284970a0b156e46d0b5ea2462942a54989aab4bd126569a292ac42c55a2769768a94f6c7))))
(br 90
(br 150
(k 7 11 0x3e8d6bb12e52b2c5292e25d9617a3ea5d76d114a5d99ea127a92acca089933ca55082dca6aed2ebd295a208d4094268a954112f49d0759825e4ebb35da2bdb0a3c24b61408990caa5508176cf56c764212ebb12e41e3ab707d4b82052e44a3d7625daebd083348671cd96a568cdca0833d33215698a12e8399e9929542ff)
(br 155
(br 142
(k 6 12 0x24292a2409727eaa692648d976cf90ab46b85124d9eb904ad0243aa8b335cbba4a2ea10e6459334b946295960869729aaac1d7626c8925daed11a2c5)
(br 146
(k 6 9 0x33c2cd0233c5999e655083290b3991ecb68a94589a2bd047b2da2284509b44797623d966bb45622c289254b105d4794323d6e6bb457b4d0cf2941aecf95a04bda889f908b72f465a95a335)
(k 7 11 0x68a9468af4206c26896217b61344b18d86bb44b18bd34679622245cb3d1a166895ed042e98a1425c95a62d44449662859f418d8b30bd59a8c6b93d59c6c1a50b23512bb8b84ccf4ad90851adc938bb8ba5c8592765a95a335)))
(br 160
(k 7 10 0x166568852b59e5253f25ccf4ca84126852b59eb90cf2c495a05425c85d2e43a8baad31445c59b5e375ba4c7445d4d658951ff21205ae35d7a2056e1028f1aeff2e52e047a2502bd5989724223502a32cc4cab440ae59f3d)
(k 7 10 0x8f32da2a505b9965dbfda2b112a2dc93aeda2bd04aeb281256a1196d15287d5644094d565a28f1a26bc6d62112b358458567592c428c9723d6e20e8f5db457b251fe24a8925467ae5022b456bfcb990895b3c959fe67a6433e56a55085b97a9710b8d9fe65a95a335))))
(br 80
(br 150
(k 7 10 0x950ba4aa4abb24ab333c5da3422c976599e31535639252555e107949ec112c762d044aa0eff5da6425d9622d6619753107b0ca4ff57841ec28110b4766e26f619499424307aa929b0881a4bfd7632c224ad37acc8b1498e9946589752576ff12645cad8ea5)
(br 154
(k 6 10 0x774baecb31274969e4485d5c976cf07fb3d768d13f4c58e67846e6231d8a7fa257699049cad8e59976a5)
(k 7 10 0x2cc6598e679769910b639664bd0b5da9a0debb948c709363ca656a50c72eccb19663cad4a18e5dcbc4bb5cba19e52cac95a042ecc735cba31d4ad194865b469ab1065976ff0811266117665b456265aa868902b10d1589964a22ccb1960fe8b5683fa2c68a4c8ec72cc7faed4a068a2d8e5da958b1d)))
(k 6 9 0x17a52cc44c57b25102102bb52892a057a950cf3a92509a906aa754c9431648f528e2ad1965d81acd2a55b92524ab735d7ad1))))))))
(br 98
(br 124
(br 142
(br 135
(k 7 12 0x274b32ecb7222ab156939115da944ec8b5295e294af558af166a55d9e414ac714ed39d8d34e5161c4889a2ad13a3451b390d353a128ba155687045a1d3222d1b5396a26256d4f9cc6c8b5b82f51b2852699236a70c250a2d8e2baa55d8c729ca795a5a94e8755855a2c45956c72eda313)
(k 7 10 0xcb31cb708735d6ea32366583990ea35bad428e0228c4596a8ba1e3649d2f1a33d2221272768a8e12ab18e0a31a2a7cbe02ab93868a62a324e4dd3f518c797c0637231071572b5789d1524eaadae444938c2d15292729f1b0d19292788a945cc38a734f8d97353cd193aad0e24ea541c24c92a954268c265e4dc45ea268c9c5596f41c55cde221769f2aca568c267ad3))
(br 158
(br 132
(br 100
(k 6 10 0x14ab31765b88d57898a2295539cc0d645b4d4e49d66294ad578af5da3c0db11528714a8399c55aab2229d)
(br 105
(k 6 9 0xc71ae22271398fb43a9c638c723d5ebd0bb478870e26088d68a54e69f063a6e618887311ac76888724e7324ec760a9411f3721d4a0f2892546ba157a14a2bca5b5c9d174451aab)
(br 125
(k 6 10 0x2ac9ba1eb3156222ab51b5c30652af0e62ad1192b1c4464a264a50e28d94aec5987106f4f94ac1176d19484f966c13453a1826892556274bd234a8a8260a6468a958f27)
(k 7 10 0x2de97131771749c1cc88b5d46638d11a3295064f372522769624f3b0a53fd2c2f51e4e9e5664ec49d6d8e0b7294f32965853974b72f4a5038a3d5e13e5139a357631d17093296b62ec689cea6182a510e39ade9729129505264a54a1774b9ac9d570f))))
(br 135
(k 7 10 0x7d91663acc45adc98aac538671313cb1cbd3256622d6e7d2529392989889c7c40ca494c9eda3e89d07146ca4c711a8baae62af0c72ed82888d1948c118ed11a3298984ca0469b4455976c19386b22e8f1a3291a249cbb8baac55911468993cb1e62a5)
(k 7 11 0x6383da74c757c8c13aaf648af69c5c3eca30d14eaadae08194beca59f65db2452d76ab5785794b29146538c15287157a7442946154413c8499e4bb5787b1926f21d4aab698c919252b4e0e15e5db249483ea6460a958efb0518e6d72bdf618e264a7345ae57c8c68982fb24aae2727)))
(br 146
(br 132
(k 7 13 0x2dc0f27115944944a13453a344a11e4a35697aab13a49d4b888b768ad421d5a4e8f252cbb13244b1e221566389faac936bab542fb17a4444595ea1569112853ac912f558a13454a295113e8793251115651b457ad3)
(br 147
(k 7 10 0x792b5ae12a44af55e444d79baacb508d9fd4a2adae08f274f243d2d5e14abd5db24aca36102bb050a8d3ad7081a0881a5abe2e2f4ac8ab31e82ad89becac8a514a35ca55eaac404d1a5a762e52cab0fa5e93a55a8e222960ed3)
(k 7 10 0x64c2c0f2c72748769c1c3ee162d4c90bd51847af52a43b4e0eaf05698e57becc985b5c3c9426999234e76216c713b172dca795a15a7f42e96870bdb39414c62e9515645da62acd32d68aa3578bd056d04d15bad42b56ec914156bee271b)))
(br 132
(br 86
(k 6 10 0x5d95e5596ea13445d8e693cbc43e5221f4916663cde361567f159559f6c793a1c2ac9f9384fc9eb22ad371276bbed26a310e157270e2a75d92917639c6d6e2adae17639c3c93bed8f13)
(k 7 13 0x53e26a102894260d2d274bc578ab5396e63c4e9e17616e5ddb53341296939773122629689aaedb114485596e73226a5abe5635c63a940e6a39ba1eb7087a5a2621c7338897a4e8760aada28d0d72bdf60e7135594249d2b08957a4e224e76d88821d573743d8225eab222c92970f988a535da29d))
(k 7 13 0x275a29dc6c98c3c5d8c934e2252e1f270fb9394b88a1629ca294b93ad4fb8d898d2e1eaf24e858ab88b5c3ed8e2d4d15b821ca563bed3a3eca71f6c7073a09a25aadd5a2ccaf31cb508d2629d2b45684394ac74eb46462b682ab15e2bd76c9057d051a4e863a855a2ec2755652b1da2fb939310d12b556c70ad8d8d12b556b713a2091224d5aaf0559774f608b768a961f13)))))
(br 132
(br 142
(br 151
(k 6 8 0x12765856a958ea114a1334937aec295a2132a514abb80aac8d830a941854aab6381dd4aab1495754aa15dcdc2b5224ac31cf2ad5083f94ead56da21435d142a52f452b460ed3)
(br 81
(k 6 8 0x991ae2ed6e2ee0e26566b512b969595052d10a5dd6d120c3010e630b441a46168cb54aab2563464e56c5297a9ecae0ed3)
(k 7 11 0x12741c5bcdcb527e0e71b0c2c79b863ab49ba9411238ab4feb393aac53d073454ad31665d8b3a09a214a59c6cc714a5eaec1854ad115e639375d92759d05562dcbb0bd49a235b17b070ab9a855d253224cb75eacc17679488bb8884393aab68a961e2f44890f4dc878888768a95a73d)))
(br 158
(br 100
(br 89
(k 7 10 0x4bc21d5713045996694785aa1d570f0694795615b2923c52aacff270b5338612151622f4b12a8512b270da56a1cff1b14a488a0a4c2ba444894a56a1e360ad348f66d2f51eaf0505319491f5d0ae47a54fa0853fc6c48a3d7abb)
(k 7 12 0x2b46badc439116baac24461b094b88abc35d565d8914455e7b0f64588d698735b8175ae8b0e69929632e4e2645139a7428a15561c49d574297114e84f489b488af55e2545583ca9cab3daf577312524ace6658cb5b83d922cb0f62f51ad357846abc46a9c53af44a4ff53a5577071114684891130a347b57911185561a6ab10eaf658256c2911333114e2f4d61a4914ac4576a5))
(br 94
(k 7 11 0x236c70479722de37413cacc4a823d67413caec988bb688890f6650c21ccbb27d132d2620c2af17e7e8d8888510a878892156f312ce82ab18e1563fd3f3731d762ec88abe7e222bb528bb49c88a9c8d94193abd66fb068cd49bd642e927418d937888559468524f4126451c4662256a311a23d76505113dabe0e13331244558a2d109f96c454ad3)
(br 82
(br 105
(k 7 11 0x45d1a4f90e4ccc428b44b189f9b839c6c36c9d0ec10929b5614888b21c439ec21e369f608890ab9698460945a35904ca1d220da876084f91f370b28768ca40c25d2241858e73468d15192d4d4d12aa96889469cc22e8d9a91768d2d0f11)
(k 7 11 0x252c112963b44a597711036cbc9791746cd529608a305d18469aca52c7688730d10d73f5ba3623371561a260aac79348c14f8c14684ea642ecd24f91e91304d1948651cc4e92aab1563586b638955da36230f11b12b274a5821468d2b20d2469ce52ab688599566398419435aee8d639cc46aee22fb))
(br 76
(k 7 11 0x34e0e59d843fda7313042f9825985694f07305a641cb387d045d89121e7d598c72ac3e9bc639565d97455add834916643e6234c8d60834d7617d57310a76996b070fab31762ed47398b363b06823ec2ee5aab073558c1225768d1ae41d7659ad6229515650421da65dc44546233f4488d97c55c3c43b4e6213efb21d660b343c3c6b8e628d0ed31ae39ad58335)
(br 70
(br 136
(k 7 11 0xb7b05f71b40c3050ed304acdd8243e0ebb182368c16894b46cc11826b87adc1cdae45c39cdd7610f6f45c3bd6c3590e6d10f43b458258d574b4428da68b4c45e36bb0d15bd2c4a90f0f40e620d135adcb90c730976af15e4590ad70c242a1e7eab)
(k 7 12 0x9fb4410e9f215a731236879a64ac39c6c459770f5b845e6e22e346de87879a4698775b94556c112221c9113e711565bc3e6243c6b90e5bcfda22ec37b4c0ba43d1cda21da2296a9c3d3721e6aab06b0d66d3461eb760ca456842b4cbb2dc2e86d42aae6214b87ade0e34c9aaec1132d90e2ed246da38b921cc726ebb9aaac0c26b1dc4acd66d55add8341))
(k 7 10 0x2b46b04ea3687368a368ad44a8b37d907236b35a835d82fb112d3182b52ea7c256821124a896a2487a150e6d276ca09f42ab41cd8298a7421d1256d045995136ad66a2742ed129f0b2651ae60ad45d98298d04baab))))))
(br 150
(br 93
(br 137
(k 6 10 0x2dd071928f04caccc1a78a5568c943e0e68ca445d273d9172dd122648d609172226095aa70bd44add4aab0de49888a2507398fa2843788955c454ac7)
(br 81
(k 6 10 0x18e9924e13788b044466e93a94e61126729dfe24a80a22a563bec44907468ff4cad46396e1833718327398ad1dd4aab)
(br 74
(k 7 11 0x27cc909f9ba4e839cc20e7b5295e3041ed93075388941d3eff22241d324697a2cc5a9611a6cb0764a3c888ff3d857c44ff4487752aac244a1648c93887f94b612c3014c899234a5608a9a7ec992cbc68a9e2cc88a943fcd34fb066e284ab31cb39289918ea51275297ad314e1d54238b260f59)
(k 6 9 0x55a34839669908f5988f83b24569072cd32bd24e216a1329fe49d0b55a942bb074c8b341d921a3255e8b095aa14054a2ac389828d0de7f8899aa6492932bd20ec91322acc7928ab60a94d72f))))
(br 165
(br 105
(k 6 9 0x14aab14aa715e538af7f8a541d1e2955695047c1cc15395e194609cc8f52931294468d152b0556871fe4a44a582ff4c86b90e8d5593741d7a2931749c448c22251e4fcdc55a1d4aa3)
(br 87
(k 6 10 0x2dc60aac26a36add6a25557110c19a9411832910e51c456e8d14e43860bfd2950844c2d56a50b7125251131155af415caba796a41ce60f69d2ac59ad4839cc3d8aecb3c8b50f62bb2d0ec9)
(k 7 10 0x4fb04cb0f64f843aad962acbd2944392ac9599fc4f99265888a1ca510ec959911304c95b88735d568b14e438873296a0c19a9fe8d129a38c19a9fe996b88d42cff11342d824448d839cca3820c6b1cd1ad12268985aad6ea3)))
(br 147
(k 7 12 0x2ccd306393ea569cac7f8bd2958efb1326489f52b2c529112be7eab1a6295f6558ab1669914159a0ec91a649a9596871a6294c113752cad56264609a2a52f5f6a318e698d36584c94acb34cb37d83492543b1cb31a294b0463899584ad808d3688a19ac8760a95572f0505665e94ac77d8a53042649fc458e3041fe7f11b78c1949255713)
(k 7 11 0x55a2c2ad2aaf0a52ad0ed3068b1d4a60a0e42d07439cc598735789341c2648d55b04509a253cd17d911344c155a958f1325641c31d4ad1929171a283c950e17a8baacff08bd5d3f559176993c0d152982c7859cd4628c15b0b5292555b1c83982d39787dacc43e52b716f6b8872de1e5194f578aba1eb739aac6888e3069e13246c1c5596ec112242d426088d42da2a539b1e275d))))
(br 146
(br 94
(k 6 10 0x63a5431e5e274a5224a2ab222978c72cca2fb1468389f2ac5290aa3b4b4c43cd3988ab34da220ed3ac9e457857956176a72acf74f9883baed4a2ee0e2ac52cbb83a3d66c9)
(br 100
(k 6 8 0x2bca72cca510753847c1d669512a5796e1aeab2bcf621d4a12acb83a74142cb34cb3978a51013c90143ace6aad)
(k 7 11 0x2ac55a841270750ab444e1e6992a2ccfb12f44cd798aacb52b66a9912a2cdf669913254d10da6894444e7ead558559b4d116e839669d5ac444bd5a1a32b0f244a56225a29d146284613465ead558d1122509a32912989ab4559353ca761e28480a229d17621ca36390640556404f231d42ad7d92b3449ba53070799792f83ab5a6a5)))
(br 86
(k 7 11 0x5b8b757cfc50a02a512280acc8ba3616665cdc4fbee4e46c46e7eb722e2027f93b2c0ff118b888ad4fb8d84f9fe4eb3a5a1cb68a5304b39b8d3a49265250193852aecd38bcbc2cd6a69888a243990ec15597a1127731c8892768a02fb22e93b4d4aa3089438e62ccbb2ad411828d878a52cdf66488930423cab43acd6b13)
(br 94
(k 7 10 0x2ec639375daac68a22d321e202bb7d911345a64450164a941573793a5e15689346273f089a262217651add0a46c51c466e26ebb2ac951565d9a313878ab2bcb7095a7aed9209f429329513e27d0a4ccbc4c8c293893a2e5f42a8da7310859e4fb2ac55b269e2823ca270f3ed12b3)
(br 70
(br 96
(k 6 10 0x51adc3592a51aec17717519270d63baee5e216b731e2610f4b4be6eab12740d4b519030a368d2d135bad44ea266385bd1221da313559135dc3c5d8872553e1dc532242f8d72f55832d74aec9d46d3)
(k 7 10 0x1a2888d11a6283175dc45135b1013296a1772744e9e24f115b51208738a22ab2dda33f17644c939774152d5631c4aa26bb87869a8c42ca24064f4b1a62ecab93cbe9e16ec925e2151132696d3958bb0a388aac5dc3ca58e65da2242b4da331))
(k 6 9 0x3ecd32dc60aac988ab34d82a5262254e22ad0ac9044add6a16a6944d5652c3ccbc89c3c59bec59ad5320d727087a5c2d2f2270f20268bed4a0899ce62b7131a592797b2d929d))))))))
(br 128
(br 142
(br 151
(k 6 9 0x1966382b4f2a55d852c6e6e05d32c8b52b1e46a11769191b2e566b50993454a1a2a918f0315a2b56a31ccba79a3279185dab4918ad06b54a654b4f12752b465aab)
(k 7 11 0x2d4658b93db4c4dce614b4f40c6c13240b4e36274b534d9609d88c8cb329448d3a3cab557270ad24ed19b8c749c63c0cab151524ca5695168c6e460c735e469912752a8218f03133279189d5e86bc8c0c3279ba95a2ab1ae68966b51a25e8d12f63641c7b27cab246bd93b4eb2a3))
(br 150
(br 151
(k 6 7 0x59a65352f465a3646d762cb1b93a94132ab638a6a94c118253c7d76ff0a38f8bd0a9a6a9452a4655b2636d7)
(br 165
(k 7 10 0xa517657b242958e15ecb34c5ea8dff230af31d4a6bc2c7f86bc8c5397691bfd3248cff5e8929a27dd354a2bc7f87b14cad52a9c29b5c938a72bca5a795a8764c6c5497a4f89f2f55e2acfb528d318252becb57f8324ab5d8ab63a9455853d3c5ac1d76ff16a55abd2a11b20e8f2759253d56af27e9894f60a0eff1562bd961a2ab63a950f11)
(k 5 8 0x254a9246609113d91b1829191b3dc45ae991077faf46b8d742d56a5)))
(br 146
(k 7 11 0xb34c8b35ebec41d3220ea35eb4c4e8ab8889d08dab566838ad274f687648ab34c31c91c6da655a8d7aaf0da4dcc75683ca742f6631b49d5646c2b4bdacc9df624e3ba0ebb19657a3c8da4eab20693a7592a5055af45e9b67e1b42d5321ed929d12abd91893aac46d274eb254a2f48897a6d15634d7a236a7236ab2bd927b12755893a069d64a969e14b1b2d45eb4da2d7)
(k 7 11 0x4fcc10a2aedf6a50ffa59923fc4fb05a7171ae6393b53d7234cc77fc8c9191f48d7248daf032827d8ab182d32ecb359d2a34c59d04fb51846b05318b8ab0d11a33750556a311a5a846b4cb5608c934e634b888af34c2ae9e95156a352e4727))))
(br 137
(br 150
(br 85
(k 7 11 0x13f16660a7ec70da919179898245ca5976b71165bdf6c744abc458224ff1712a46916a75d86b29c53a350b11644aed6e0fe2a63a99116a717654bed2514e2dcd621ede4fe16d163a944c6ae4c64e2d443b1c184b25488768a8c8b9fb5c6b94b132a9638b752c29d834f1325bcfd76ff)
(k 7 11 0x276a5916c71462f55e8d82a67ea36b8409ff1729d76224c12ccbd2ca54ade858a910b9faecde2ed1aa563bec5d8ff6b91b1474b1a27faed6eb511622d6e2248b5988324c7b1ae8b0a7a5a1c539264591b24e29e968f599055e2bc252b3a7a0e7d14e839cc52e2e45d1283a3c29707479312970753bfd76c9))
(k 7 14 0x439268d27468af421cb3b6ab4639ae55d3f5bcf435da235c873d8346b65dadcc735d125288b2a5671d11a2ac5bd2e7a1a2b72ce3ab50b32256e2f4ad6b82ad4b5294b59a9c1f6962ae82b7282d79eb246b8ab14aad2f48d6383295687045ddd66a71825e956528c12951ac7055ce67ed79ebec4c512306da2bc68cfcb35e8c15693a2cd6a2ac57accbb648a0aac1ed5e28abd5d8af55b264b27))
(br 81
(br 150
(br 107
(k 7 10 0x13252b4c4cad4ab16a1a43a94a6155a54294ca26493a95a65a81ea241ea6430a9556d11564488dc5cab3ed4aa905f3049c9ed322a54a1a229552d30d12a53252becfa14b2b2567da2455b448da5673122346633946dd40e6d11573f4489907368a358234cab5284a9a29918245cfb4487d68a36733d)
(k 7 12 0x4ad5246d7a29e96d31a6558d32ad525e8d32ada31d046b4468c2ca922ebb5586390ed122e9290ea96985b9a6d18e863a2e68a4aab12b2ae4ad393a942acfb34cc22f63a34cb727a8d2ac69956bd9c91741cfb2d429d7b31a5895b4cb52ae4eaf05d9862e22439cc4c1295324f48d835cdc35c1e9717698a9296b720ebb5a821d4a5ed2ca908929656c70be6084699cc744aedf6ff))
(br 147
(k 6 10 0x13a8b8d76885ecc4c1a089914a91b463a2946b95f4192aac6096627e4a2ce3ab51172d4d1558d11a31f1a3318da5629d17a5907156d14ae3a0a535d2d2b1732b4f64487b1ac8952aae4ad3)
(br 129
(k 5 8 0x18f1d14e5169e515a2d724a68a3a23ac7a79727faac4f9fe3048dc8daeb5)
(k 7 12 0x8d8b8d768898abc9895ad73fe82ab1fe235aefb04c6ce8d6b8fb7fb4c7f9aeb50d16b86ba471713235d1741048d1a736bb45562f49f94aff13e2de5d5594a145689cc851a33946b5df62e43ee8aaf0859a846ce48568b5c2f50a45cbda5bfda60bb4fae4ff0b768a72d75acf46886b8d754a645b854d6d6f6bb45560bb9ea24b316644aa491b456a25698aa4d117a68cf5a71d))))
(br 74
(br 150
(k 7 10 0xc91162ad5293839c9d9614ec914eab5d87da3485976549253464eab63a945a956132a0aad8e29447819d2d4ec909ea7e0eb51314f98e53aad76ff0a57d87daec65865a95f74b4696a0fb53eb25da2445ca645cc485a9556af09f2bd065a8548dac72bc9894a9fa2d564fca514ac116a46d4e578c72bc8b55ce67ad7)
(br 158
(k 7 11 0x35c14abb28aaf15e53b5df68d0a53687a22cc71177faed1a31cbb2bc6ba2e82ab09f5d9fe5789f0daab6bad4399fe276a722e2947b53bfd761ec851ccab6bb24539ae2e4ff558ff35d6b03106558bb648c70bb53ced1a22c639175da34b55c89f22e1774198aaca5a723eca745d768d2d55f0f)
(k 7 10 0x345412aa46bec6bad4c911a5aa2e1967398c3c31c9d2bd5632d921ccaf5ac9c95a862cc5c94abb11a5aabe2f4b1926b8cb296af21650430af55eab3261e296af27e4e82de89a6d055eab0ab57ad45d9564eb264f25)))
(br 67
(br 158
(br 135
(k 7 12 0xa7a5a36ad98e8d13f46aac52d5e23469b44fb52cec0b946d828b468b95988da9da6264a56394b2828b9b55631da33117263859ad469b4442d4676102b30d668b4eb634c69966b58d8b32945910a4e8b35aa049cb45571d)
(k 7 11 0x35c919567d88d1f6a514a451fe6d13e7d95681a5abca79a2344ff5583291aa57db1c234ff5586d2768d2055e3fc689f6731f68b93b68d2d4ad318e22d6e4745393ed7132b35a87f9b41cd4ed714b57acd9216a6494aaf14ed77d827e8b31dae3ecb57f9b435df6a091d9ba973516a3fcd7a093e16791a9c4fe46b58ea055616a9f22e295f6af0a5308811b56aab0d74c53bb3a9da71b))
(br 165
(k 7 11 0xb99bc6d274c4558c915e4eaac358e66386b4e8d127556d393c941fc649568b125345567db1c45ec245cfb44a0e2347b24e9f68b4d4a31c45d5683b4dfe4c42d4fb9f8b529e4e8bd845396a928a57dab49f88d0c254a6a7b52d3c5a8929eda622eff64c1d5f2d)
(k 7 10 0x548a93456a2a507345a71d18e6589294e274b35a8b5549a31d5585593e9d0f652a0e68c75a72723632e4e5798e18ea97d8ad224a518e57a4e810a563b44298ff388a544852b1da2a9558a724e9f2aca514a6d20e811564ed2752b444fcee1f6a5448990da3ea95a283aa5a72d)))
(br 107
(k 6 10 0x31c5388555b4c246832956e11b2314afb14ad308d368f6c953839bec204d160ad53e2d47322e8555c6c53891a9da608160a7d6b03)
(k 7 13 0x2cc639a6a72dcab18e6990745d761a663a774b14e2ad6e7326e29d9229da67daee3618f4b18e5b9cc46aec308b7399773b0d1399771d8785398eab0a731e3ad30c7a79a28d81a941769f0448c1abaed3f4f177171665da9e1e14e8baed5611d2354aa76989f5aae4558ab69852c4891b3b53b24d32ad763ec29ca0add76224a563aac5291731d56d38d868b4e06ff)))))))))
(br 94
(br 132
(br 146
(br 74
(br 105
(k 6 9 0x34423eb23466a3253397a5c2ad92156c99acc424f2f47c1c25a69326020d28f12e6baacac8bb51cd273689634d0c251c55b2522588ab24e9ba8e730be2464e39a3c55b5da2f9)
(br 99
(k 7 11 0x1944bd0bb4a94792b25bc7b2270b8895912e3da17110f68155cb4988bb1ed0b889630f039a5e4be034d40963191761bd2e15a972b889aac889022ba5e1613301244aca044b8e7113d962fb20e0e6ab4b90115691528b38416b96f21f3d39c44398a7294b3010976b8e68111941d4a55a44f6c9)
(br 107
(k 7 13 0x3db45110797c92e1ec88a5caf96aac1ecf93983cbe55e26c732c48114e631bcb79ec9faac85a669f4bbec588ab4088140566b50a72acf67c89bc0c48a031b59826e634d9cc4d90bb0a049f901a5aad2ec9)
(br 89
(k 7 9 0x8127ca321e649fc324ae16280c1d1e28c972d5027d09b9fcae3260e2c4814ba6c4793e27df615c465f68f4195620483a3d9212cb295c812ad2e9110b40487a3249c577da451e2325ac9e360b53ecaf5342d02af)
(k 7 13 0xef0b27c52d4c42d531124fcde2214b014c4cafb2b21017da6e96d64809a33507b96c451e2a6accb48940a5c93a6e49d3e4d454e5b1125a1ae6f594b8afa5c3da9d4a112529f2772627c8794b519a6a9ce612f2d12e8f57aac345f28392eb508f488ab156919881f54e8f2ae2214e7b2950715640a5e02c9)))))
(br 88
(k 7 11 0x26c67b5c4b936b310331d9e46d0328d660f229ccab3878a329aaf166bb07b6bb1df61947cb5da629c83a6c67a3d6a7d0ab34dae2ccfb34c699f69b12e7d9a6d732847d1c938cab45588f5a9a625cab0ab4bad4498ab4bb4daed1)
(br 81
(br 104
(k 6 9 0x8f1022759e28a732052e0654bb3d1f1907333d064d88110a730f240aed1eb5262ab26212e93a941ae4e4da151ed3)
(k 7 10 0x2364e903191113ea02b53ec2dce633c48902978c89726280902657d96a14a650a5214d28f69a6c26df61d485276322056a1474dbec41d02b506753c972d503193e8b5222fb464cab31667d9a6558699f625c3eb3e6e654b48ca16022acd30ca31cab88becc218efb34c23cd31908f4baad22ad))
(br 137
(k 7 12 0x1663ec42b266235e22445023ec59d2c649f624497a5abc2d447b2622bba2864be63613164a9d8e7d037902975d9192630f5b8bb2acc7136559311a4f95dd8c3d887cc5365585120457c45f69d5382dd594452f2d12e40c6449d5e4d559444794bbec2ae8ea9c3d66891194890b2ac28a734b98ec915e2ad7620c7363bee22ad09d4b90f156975b8b50b725d22ab5d8b52ac55a5daed1)
(br 151
(k 7 13 0xfb192c72ac1cc657d8815a8a52627d64aec31cbb808c734cab48ab41768f26e93aada6d10a59ed2e27e404813295a97558d169b5c16abb15652b4c5592eb344826da65dcdc8131cfa04da7423e969faad2ed712e22556b309b7d853a056a05a90b639ba6d9229556bb192294d755b1e021ae5dad46baac1132735d56d3689ac649563ecc95d95a2ad03102bb1f45d92e91598ad6b8d30ab69b5da279)
(br 60
(k 7 12 0x7ca256656a447d8ab8783db1cd32ecfb11e7daad5a3ed031570f5992b26e9fbedaf11097399565d84b9cda634cab25daed10444fe1fc8f2dd2212caca227b57acd120918d84fc451eb33e855a442bd1e1773740c85d14e627c9124e9723cb355c455a1f24b9cc4892eab13e2ad22bb12e5593ed31a634d5613f4d4bb5da34b)
(k 7 10 0x192488599036bcde227d16a55893aedf6445a6222b507f93aac48a5d66890fb2d54a4e8a520ebb6485913493bed362749732440ad42264eab5989f2d71d1a65ac0c6789fcd52efb09d2169b1b6bc04275ae4b52e2dc4bb5d5624e8d9ccbb2dc4eb5d6a112ab295a6d1)))))))
(br 154
(br 74
(br 89
(k 6 12 0x7d92f41087a6e8dad48db25821ec9f889270af8dc3e833d08d99df65948d973412369f8791b53d933117255a5a6496a2d4c98bc042ec9740485409220972ba6c12eb540abd8319)
(br 107
(k 6 9 0x44501156469933112e69b449391b31cf64b8a72bc57b04975a8c70f6976494d3053145c27da260a631b69d9c80888bec3db266225da275)
(br 99
(k 6 8 0x3ec97222a086b60cf442d2fa6922295831916b7d87da165dd9e330110b888c914ad34c8c934d8331)
(br 105
(k 7 9 0x4041ce361ce2ed123213ed14069a8908ca7da2a51419e94d68a0217701286d18b89129b010e6d18ca5c232a53452e1fe975d8ff1cd3ec1192504ba1172fa8cab137a0a7d0a0bb39a7d824dd1b3fd3331)
(k 7 9 0x3ed13410899ba2f11192c129a2b52214ec912e0e6c953d9d83190fb53a6e3fd37b393793852e32ff18252cde2f0115639860c64d625d1e0d24f9372ba5df6d103cc6e1e2247f8659b97c2ba5df617446a824fc4448a1556182a72659331)))))
(br 81
(k 7 11 0x1673113659b045d9f611f192d47f91ed30d297a32fb4d8b526f1959c041831769852c04914796644519233017dab42cd0a09121617315584bc2c4b9ec25d3632a32b37d84651ea50f21750a970b6a69eda6b912e5596a25df60e64bc649b873358939cd1eb56793746c4d89b39a371910b234e6968812944192e858c9ac172858ccc56e0be610ee8ba144dc9f529832710a4fa5da6d1)
(br 137
(k 7 14 0x59a144e93625dae25d66c11ae598c11ae49d1b59d056a8782bdaf1b222c77d858e22609d435cea2ed6e851ae939274b927578a75d98efb08528846ade3663c3e622ed0f09b2ccd740b06328921e1ae73648939af1b31df618ec10b360aad0fa483cacc6bb0632ad10b578b71952e24e9724eaf31df62cc42cc61e21442a5e32b912d3ed2e29cab0fb9f87ba5a5dae25d6e29c44922ab16a7da6d76d1)
(br 151
(br 46
(k 6 9 0x1f68ca5c1ccd15a86bc652ecf232c7034a24d12b5f63456abb034a2448b44ad5d856cfcd16baac1fe9f2ac9395652a3da224c97127478a54baad725454130447b455ad3)
(k 7 14 0x29a2ecb31cd0a8916625d5611eab69ae469b4415659a952268ab426d82214c1176fb14ad3085a08c15a859d414de369b6996735c6bc9df73d0914298319448c723232aec49cff4dd769b18e26d194bb5c5a956b38087d8978c89b2ada74d1665589b12eab69a157225a8ca5c4bb3c3ecb54daec534c15592735d364bb4da26b))
(br 60
(k 7 14 0x1954a57acc32c645584b95e8953c42c656669ae448a32ad12e1129f2b4975d9a615abb1f6174ad8c9cd9ed10879f655aa731444af0fb889cc889224455eb34485994a910fb5299e59a8634c47aacb38bc455a12e47a6259c642952e57b4ca191e54e6250ca0cc56e49d4f27d66ab5c8a72ac9f09f67ad43ed9e15a735d89f69a15a33d)
(k 7 12 0x4c46b8b3a6f1b4db042148f2ece629b193254a26f1926e7dc9d364fd37267191563056b2745dae10ab559c042edf6558a56985050aab6b89724e8192eab5985d9a65ba6c5992746d364dd2e21556d75aa24428854b89894a7314142a5d56214ab18e4ba95a6b90d78ba4e35e3611b25d6ad724ebb7d8bb4cc20ce642c6e32214ab136b5295a6d1))))))
(br 142
(br 88
(k 6 11 0x3fc2ce6e0bb8399e7d35da7451669ba1e25c751265192e8569ae41ae4bd15a6d1032a4d5a1941f5666ba4cff42c643e89b0cf5d9f44bb5da2b5)
(br 81
(k 6 10 0x2b54b0134447aac2ec4b87d0e64ba3d9e5dcdda2b516a4dd1e514a519e4b94a8f568a511e855c89708f96a94b568b4c294b5408a5808a2a6e7d25e93a95a21a3455688f1f4d31723eadc9bacd0b19)
(k 7 11 0x68ab5111a6156b7a093716655c3cd388a144dd5a445724650f59a942ac4dd666bc45121768933da2b50a50f92dd12859b90134440d6615669244815da16322ac4457268a95a61a6225568126f1108142933011278cb456a6b202688a54b5564045db456a2d42d576ff18e1acb35da96322b47f94ab91564f88f26d6a25d4a56b45a72f)))
(br 74
(br 93
(br 136
(k 6 9 0x113075a1aaca3a6e13f37a58c72ae27310813e8ab15ce6d10b58383991e1ed8ec91fe979d857aadf20e6c74dc59d4e1f3d)
(k 7 11 0x5aa3ca30c3314044795640b445a8408d28f192638d325d027b9d8814c4eb61143b089734c488c2ab0ab48b266220f3b80839b4cb52ada25d0639fe9711ed311eab488ff808fb2b239a3da2ad2c24dcc73fe622973b80a645289bbec93b4c53b24e63ec87d0519345024053110297c65fec1))
(br 105
(k 7 11 0x1cc57a049d9317dbfc0f94b93e63b067a2044bd2e4fb06324ec559849913ec1534f998a9453632584ad12fb0c65222ea912666241d2780a3c35c970d7aca7ce64792f1835912f4d408d722e45d27a697d0f127a6be556d1)
(br 99
(k 6 9 0x41c91304838f67921e55a9460c4c3d91943d4a60889304649f64051155a96de731415661e192912b2810e62bb06260399ee773d88a5c3a860cf676565f61e5132955727)
(k 7 10 0x30dbc7d8fb2d696a30fbb78b5a5abc4085ad84c14453a43cc90af2d85ba5ad4fb47957270c19e8c1216acad5022d5924c45dcc63794b2b93f3d88a5c13e5a9cc68aae4e30501222fb27e47aad5e2dec9182688c164c4c958b7a16ab8993f9ec452ed7))))
(br 90
(k 7 11 0x2ec4d9768f2ad67410b789b04398455d8bb12ed746c444bee21672f28d1360c645064e25c59c9c2eaee5e2ec9b2cd470108f1f54634d130cf51d2ce625e8f0a59cd1ecf156d7938899f46b3ec23489a247d35adcaca22d74b88f22444a6c4f85ba8e9a42c9f889f576d1)
(br 82
(k 7 12 0x60c9c60831d1f2f28e0265040c4d2f53632890594979ccc94db063252c2a6ff23c734da8d139881cc673257626d2f2f1f64ba8e027d1460fa6b4b8fb0d651a5d9e12e6b0fa47a8da6d11562acfb6997625c8f222c72ac63b24b32230b898fb2cc4f94b858bb1f6ab2ce7b113c85d98e97182688c2d31228f24e25d762458efb2cd46ad)
(k 7 12 0x31c2eaae268912260c6447947011822ed4b0bb25c738898313183193e92f176217114bc4c097acc4d8252c1674b5792f3d889951207d5dc4434d565d8732ed466568848aec2be9613d889952e0cad14457679166222754b87917c889d576a3146638c133ce63ecab5d81cd92c10e71118233ce6654bc4d5b45)))))))
(br 128
(br 81
(br 142
(k 7 12 0x40d334b46791b11b40d36b791a3433a0613663c8e6626e7e0fa9b11ead09bdd536651a2a596a5c5c8a568aac12567c6cfa282750f917e6e4bccc479fe23d55ac88f67c9c3d9f267c6d36266939d43e8de855c8aa9952568b4c5d95e688af598f941c974dc7ca0ed312e529f281a5a29636b72cd36b5)
(br 150
(k 7 10 0x11b2ac4b95659a949b852aecb78da6c2b4d19a8ab4be4a2ec68a0c91c1d2a51d23059ad6372f4d92328e2cd4f4b578c72a7372747d8815aacd4b270bb839066985dc7d1b998954c89716e8d5389b2945d92b2ed4e4bd367d5a9652344aa7c4bcbdf6ff)
(k 7 12 0x4c427ca57da2e91bfc33c9b2bca55a8d145d1f6989f2cd177da47270d32ad5e3ec8db4d3633c52acc9723247d5a6889d5295eab09b4b91b7c94a6388ca0d6657bec31caba0847b3e321f2955791b0d28f0f937a7536d31667c95e0b2b352ad64f25)))
(br 74
(br 150
(br 107
(k 5 8 0x3fcaf31c889fe52a723253b48e4f1b18e48cc92964e4bcbc529a219e8f34457a96374b)
(k 7 12 0x8f46c47a374b15e5d83ee96832ed2ea50c7888bb8d8bb25cab2a685b1c29cc78dabe973111b3e95e488fb528af244c9a0a8e46e4646d311f61668f1f6c74b847ab4af27da634556911f62ed9233c929f6bb4b8af55a96960bb8d9f455a445d93283a965f270fb4b8ab6391b3ec3ee323ee374b698389f40fb2d6234b4f8fb47e5e5f2229889f265332d4a7a585ac650797ced76ff))
(br 146
(k 7 11 0x34d1b2946998e2ac7cb4cb58dabc63941559a62ec4e93ed32ac41956b38c8670b5acc6c9d107acb4d3652863becab2827cb4c2cc30be6b2b557c9c25d3625e162bc3e96667ad49f93ac90f94e8a557bec2ae2ed3938b518e4e936c934e0626c529942958e57aacd30cfacad42754e29556599754db2636d7)
(k 6 11 0x5798e4bc651769ae4698d38bbfc26e3ed714e18ec94654a5c91f6bc0c2be825a992324b5a58fb504c92d42d57634caf559f7678f8fb2aca5acc7daec608bb98b4e2f27)))
(br 151
(br 53
(k 7 11 0x4652ed71730349c324ab1569b818c76b86b94a4ead44fd76fb0da4653aab93c9429e362372367976274854cc99c8d2e48d031a31b559371666b8a709b33b5e471b5ac742a6bb2ac5ac6d361769b8e88ca36bb12f1d11b5d98e558ab59c9d4a0a57d840a954ebb7f81d4b59194a9b2cc2d51e73156c706887b52d2d338c899345338ea5daf2d)
(k 6 9 0x5587d4b96ad70976b86b9ed8e1f7275984bb5c8cc9d5623eff49d76a524e2ad7225abb7f88ca5daf351f6344b35585dcec599767d91955c9d4a49c23cb32327d4bcb5af25))
(br 107
(k 7 11 0x9dc45232468b8d38eccc1f69d34e2e13b3b26e639a76b8ec9c12f5130448d4e6888392a763269860c6448d3b1d5ac0c4d9324753a282ab428fb2ac30b254a0c14d93e7d29440e2227c8f26e9b2cd3208aab2cd0b1d5a89123a9d1b413e53c8d3a649ec6496acf13a559925aacc214c77d956215925aa964b1b)
(k 7 12 0x10aab12755acc8d8559a72528291ad5359389b93a972068daac49d56d313746d7623da655966b58ea6c8b8bb8d8bb4cc4b96b030c95396f1b9d8c715663c0c5ba6e2dd375ac6e3a2d43ecb59baecc713a5a88b96a7f55ace4ea516e4c8c92754e3ecd32ac919a7339a89b2ac8ca9d0a25c5592eb731c7d92d3254ebb52bfc5b82163ab72cc2ccce4ec652e40d1b5589726a42a6c42aada6b9)))))
(br 124
(br 146
(br 141
(k 6 9 0xab324d347469d94989a2a51414a9621c4ad2c46996a95b2abc5b96268898a9556255930b059d043e966a72dd6a5059224e8fd05f713)
(br 147
(k 7 11 0xb5166294af5db24578d72bd1e24457b5d3afb13e2bd2a295a215e953453ad30b34495a34da24c4d15289d13db79e4d36b81f696a4ce29557aac989a22bcb13456a048a3d66791769564848a3c4e94ad11612c5314e8a34bd1e9b69c1c1ccaf558b52aeb21a2b534c5295eab518d35889534c59ad697112c65995e2bc57d2d6a31cab1e4af13a2ed5f4b648c7161478735598e791361c6c29d2bdf713)
(k 7 11 0x10769a8c34cc78882ad7695047a560e4d8d368a8e62a508f2ad2a20e4da8c8395695988fb09d59d2ca2956a312e55a5622af1a22de55b45a60e2569a34b8585598e6993f2c7374bcf622d70a2994b113a9569864851a6da7315284acc469a3cc7578fb32463a94649f6af0937d93164b5e1733)))
(br 142
(k 7 10 0x43c87a66d34dcdc96a1ec721e69c6c899230f30f9ea244cd1b918a39691317663956b187ab45284bb5e4648d1b1472d55889adcbb5a9132aa5aaee1e1ae792aa6bac432a8c9bad49e88da4f1151a95a6d1)
(br 104
(k 6 8 0x5d956951465a8d32ed274aa6c4b92741d170591852751c45a6a50fb2ae4e26e5bd3a952ada68589734e22d7)
(k 7 10 0x6992f1114b1cc55aee22a50a53e86b9944ca22a59e8a526d473124e223556b8971aeab3ec25d8e6bb041f6c735e7a51c454aad1116b8275830f15e15e69b05af1708f3ecab578fb2ac4ddf6976bc467a29a9c90b88a5d270af88d2c8ba2227a83abd1e2947d91a45da6af26e3645ca755aee6295))))
(br 146
(br 147
(br 137
(k 6 10 0x5045d87b15edf5307d4b49d6794b599414bc64598c735e564d8c70952b95ea9d157619e73274f6c928a33d62b50b51cc91294f24e8892d55eab)
(k 7 12 0x893d95a27d66a50b33f9761ed4e1ecb0ace8eaf1ae578af2d8f61ae672bc9d4d8d7244a52bd5627c7b0795dc3c33cb36b8b357ad4638975049f57aaeb22acb31563da945aabe96950a52be960679cc8a3d93f2d4b8af5a847b449b6983dab447cd18ea94af55a8c4d9ae578d72bd2e2ec4793ab32bc9b878d727da612e69b5c4aabd560fa9b12e67b5d6ab1))
(br 129
(k 6 10 0xab156b317618e69cecf62753e156a72cc919ac2ae46a38e89528e16a51765b82b96e5da5cc9338972dd3a2c5a69b1374fd2e5a93f4a832a32972d5621673d4ac8c9927b1630b3c89f1ac63ac5a6d7)
(br 135
(k 5 7 0x2acaf0af5590b63a544dac42cd4a294e6579762bc4ea6e8c93755a6d631d)
(br 137
(k 7 10 0x57e163eacc599ae55cfc33cf641e16a31367d9562ccae2ae8235cf685abc2d48593f0fa2cacea69740854cfac90fab515e0a695225222bf0b27f533ea5d1e4fd56bb0bb9faa2296de15a9135caea0a16c7)
(k 7 13 0x3d93e85a8c34c2b44b853dbd4b64a5676c73d8972ecd34f8688bb12ac79dd2e16a50bb3ed0ba2885d143da9c45d4742e8ab3a58bb22e5729625cab5dd049f20f0b4a8fb4ac3f94f4b2970b51abc1ed0b638611cc95a469fa5e7ad7)))))
(br 150
(br 74
(br 107
(k 6 9 0x15518eab25c4bab73123627cab1ed2ed112e2ad5e2acfb12ed1b78c785c4c13e599fe7229c9f2ac4f95649398fb1671b0c2ab5785593c73638fb1f653b1c55abd2f3d)
(br 87
(k 6 9 0x73858830ae73b7bec4f6a652d5b2d9360ae4fa5df622f3d8d8fb2d49785acca990b27df623c89262c1468750913aa3c504fb45e7a814b88f3ed56bb)
(br 93
(k 7 11 0x1f498a6c639f626453b1d921f6c74b956a50fa23cc707b0cce6a76488d7d883a3d6a1e4910b5346763a8572fa047db1d2e216a555c4c066a76496a4f52e15425d37310a71a98215d2e7d468a530483cf53eff)
(k 7 9 0x8d9fc29df6a3216970ab4ba4e9124e42d2e9b1273f830bed46a50b50ffb7bece6324b5938b5518fb42c9b0f62767f1349cff4bb3c2628d7d851956fb4884b887a9c977d84f676a7649ec2ac977dc2d4ac7))))
(br 137
(br 104
(k 5 8 0xa328a970b52945aa167d518ab4badc1f68a1f56abb14e5592ed7)
(br 86
(k 7 11 0x2ccd71674f1766b9671727622eaf25cf645d3fa08bb25cb3a993f85bec25df6599ae2a9223ee333501154e738e84bbfcfa26c992347fa367da784b98f3b1ae638859052e757dd5431c979d96e0fe5daccf68e84ed2e63bee16a5)
(k 7 11 0x15f1712e6395357bec2bcbb3da94599ae2ee821f51ab506385f26d2e42d5efb328fb528ff46cfb1fe8da9425cfb85d14fb3116e598296a6b38b80af574bacc2ad8e4b8b7d4d5ed77d85513156cb3a9857d3c8e8f673aa8af5be6a6512e41a3a112bb3da954e2cc8d42c5991215e4b99616a517632c745793b54d7635d1a859f56b19)))
(br 81
(k 6 9 0x7d9945b96653cfb4dd143ecb74da9423ab55991d2bc52acc9b329452d49b23693accfb190af7d8ff9a8a715efbaa9173ed4aad0b733caa5a91d42c2fb4c1ad023eadd4ad1)
(k 7 11 0xa71f414eaf0f68583dabd66a532852accfb190c733cab2edfe0fb2cec3450ca53cfb2ad555e2cc9f0c77dc2d4aad34427d763296a2b4569455999459ad55e1f65592e650e657ad5ae2ec5dacc598b335d122cd5a7b0e65da7d4a1941a69b32bfc34c973286108d689127311255b4c975ab5c25cfa2ed12688d71aed331c6ba5cbb3d87325cbb4fa94d73d))))
(br 142
(br 137
(k 4 6 0x35cad2e444a7b31344b5)
(br 81
(k 6 9 0x2ccfa2cd6a49d4f1923634d365151b28b1934cfa48d4ead0851d5a63e94eb90aa34cca5a82d636b734d4ad1)
(br 88
(k 6 9 0x81c650f1025cb4c879a625d5a990975c85cc0c98c6e464ed45277038c88587a9c0759fa5dae26d7643d270d73d8654bd15a6d101f60ed34d9036b86992e9b1564d9a64bb5da2b5)
(k 7 12 0x157410ad69a648c89791a9cd116668855a25aeb52a23468a2dc2954ec72cc3468ad791839a9cd1558c72e44cb5cd16988f2cc539f446d0659b5d6b0318e699372e566344b331cf61a25b9cc858d8528e6a72d4d1558529674f29cb5345770f1721459da46a73463234556345a634455a6c68956d75a8b71a2ab34c26cab6b8b7246d768ad6366b))))
(br 137
(k 6 8 0x2b41b4deb9344b508998b241ae89468b735da25a87b23ead8d79fa35f6324b30ab3ecb55994493a4e831b)
(br 81
(k 5 8 0xd33ec731f6af13e1a2ab3ece7310fb4fbfc4d9197f9730304db45a645e9727)
(br 74
(k 6 10 0x7fb1caf35d1f45c8fc9c3fc9b338e63ed5e4dcfb6b98f1b09731ca72be32a1a2f4b23222e7326caf16b3b09f7dbfc8b9927d96ad78d85d95e1729f59cec45e3663cc61f3d)
(k 7 10 0x599fe57c645789f42d4a14e8babcff8cab450e62d110f539f634da22ce2eb9172399173ecb5578b93467645c4693efb7f83ee629b1a6b9044a349f7dbfc28289428572349f39b5cd629c4cb4c25c8346d4f192d60615a68cec2955a98abca58af8da9e2ccd19dae61f3d))))))))))
(br 90
(br 142
(br 128
(br 81
(br 103
(k 6 10 0x87294d71a2859375d9cc85ab62965649c7321cd7256a5a990b12752cae6e8f1761433f95bfc2a5fe3983ecdcb3528a913747952ad152a12cd0e1942c92f54d3c908b33d14a46b45af1b)
(k 7 9 0x174972372311617d378da941ae4e17c6b9faac4b8e62ad0e4d88dc445d528ab1569709f8d91b55c8c2f8ca9291b2acbaa56bb442dd0226f07399077f883a7d370839753e815c9360bf3726c5cacd4abb10e1ae4e538ab6ba0e284d126df2d3))
(br 144
(br 105
(k 6 9 0x5d2b4f924e1a271439ae14e6b9c4ad919f2ab1425c8b956b3c478ad28483a3d5e2850e3e424f3f41d1e509b53648dae99)
(k 7 10 0x174ad4b82b52f3f559fecb1fe10ea91ce36cf14a16f1b4d9077faec0979fbfd1b1562eb5da240d270972eae49fa4eff6593f0ba56ae45253d539af1b67c8c8d846ab52e0baab345ae2569722c598a9458e71b678569368d294529369914a26d6e6b0b91f49b568ad16647a6d324f20e3e8a15286f23c40a5c9f5c9757737))
(br 151
(k 7 11 0x4593e46c2ec9d5624eab68b5c5492d4b8d70b952a5e662ac48cb3559fc52a46264a524e5a9793a06cb05ca4c0ba52a5d1e5cb2e4e818a505b43a6e930ca22d4f238db3c5c9fe408b93fcab528839cc4ca6c14e652acbaa514a4ba0eff9686b174328a17f8a533eaf2d166678990ca5d52c6e6ebb)
(br 158
(br 67
(k 6 9 0x8b236ab09799a0640daed10b92ccd19385ca8b3b818d72ce36cf08ba5e662ad4519e55bfe4e2829193a5d27eab81b2c26e8f35d563447d206d791a0e29d9ed3)
(br 53
(k 7 10 0x2046596e679cc4cc44c6d6e55823cdad34ca6c598469755667ae40ba95c9d0346d9e12f3340d27658ab167375da949982ea94659a6990d391aae4e27c598919753aa50d34ea66062cc2659f371a32312355b4e36d7)
(k 6 10 0x48c558ab68b5c2cc739388f116b98190322c7335cb38db3c0af2baae4e265ae1372729c55b5e468385ca9d9ed317213eb9a1867a34a53e91741c4d9c433da2234fa08e8d5c937374789929566bb)))
(k 6 8 0x103266819035bb44103275592709d55c0e46cb05d9382ec8e062b49b9b45095af98db3c248ba389322ac9926c9392755b464646d277c836c6d9ed3)))))
(br 124
(br 104
(k 7 11 0x22d330ad55c3c4ba1e8dac41ce8a4ac9b9b909558734e636a3025c73a1a72ab87c4c21d2e25e6687b2c41d0e1cc65a1e6ecf10f4daec4d99624e8f558ab2965e2ac23cc223e4ea55184f94ea514e9b0c29384ea847d9ca1d62d3)
(k 7 11 0x12711b275a6b108ba0e8169a1e212cf16297b4e6e21c4e49921562d3136bb8d90f20e4390f5890767890a6d09162205470769cdc21d9e5dc6eaa08767cdc22f1b3fa5ed392a844cd0e5587308728e1221e4288cdc4396649ca951937444e71b678aac44a10b78da6d76ad))
(br 132
(br 104
(br 103
(k 6 9 0xa295716eb19dc0c5b9263997624d2f33196499ff2712e5be4e5dcb48d94616251caccb4b8a314d444ff58a3d7624c8da8c528cb49946730a3959969709f3c88f5888f1947351aec8f37)
(k 7 12 0x35cb710e23ca75d9ae2ec5d947370ff5dcfd6e8924e8188746d4d28d035b91726f2122e8712f43c0c0fa11d1e9311e6b0ba23cdaa7a6c9da6a507fa6d62172a3136b15d8931726b21d9626f4d06b2c51f3f176ff5b87146487cf52b09ed364e28c95996471ae7f5514a8f14a294d6588cb43d0c9392d9fb5d569710f4ba062c4a3698972dc49ac5964dca31fe4de424dd469f0d33fc524bb373eac57707))
(br 93
(k 7 11 0xb94640795c9133d8885ca5ccf2cce21ac5d19e59a8d43351721a699388a526e69a644ca8d42236a158d248c8a35c844a0f492b6a8883ab67d2cd4658c645457259cf62e811562ce6e46cab878a52249b1ff07508ab2dc479fe55a5c4cc1c50b3cb3569412045295b430cf4694a25cb340cf45289367cdc6790f4fc1d7321)
(br 103
(k 7 10 0x2e4699c4928d346c95a068dcd67b1114646c8da8c5654a4ccbe92a104f916a18d89ea568c98c8b4788da84dab126e14b2b26f075088d997552929691baa91b9ba1c9b99651b5c23d26a484cb2caba6f1baa9cd5a22c4b9a66715a468979b8ad69a4d7321)
(br 105
(k 6 9 0x2327d10e5194e1374390353cf62214f0390ae414e4389b35d265e10b4958a42a115a4854212153ae4a485d90a854a1c47d15540a856307)
(k 7 12 0xba97121b78a39392f4f5434baac4c86d5589752893aad0207f93a0623d2e810464d69752a865e4cc1b4819988125eab2e53d9fa5c7f8ff5293d0feb306b9ea05572709eaae8303438adaad0f10f8bcdc7fa841cd0325cd216625eaa695595b13d4ba4f373fd32ad09310f21a2e49a5d020ba970ab1752f0f52ae6421fe8b43c1fcaf2acdb2740d62cb)))))
(br 104
(br 103
(k 7 13 0x6bcdc5c9123e90635887658a910e7f9ae97458d723c9d51cfc25d375c88f7faec9b9624b49d518b19d897484b1658ff5dc9c45845ced274fd1e1e4aa90e9ea2d721172b7f93b1627d147234ec0c28e8224e269b89322cb114aa3aa87d48d3735e7b1b)
(br 107
(k 7 10 0x236a3051c6eb6ab0ab96a5c96a4e81851cde3624ea34853d2769ba7b770a98da075b69a9428c9f26c93aada60cf3d8dc8c484874d86511e1ad728d97d46236a312e36a6d622069b14a8b236a35b85f23c8fa1c4790ed322c4b4be2427556a5d573f)
(br 91
(k 7 11 0x2167d96a9441e6e44e5abb0a55482955656dff214b83ea0452aad4613d56cfa1f6aaff5dcfc41d1e95887a1a4610eab3fe7f030bb26d622ee7a13687162a59b84f5124ba1c9ea42a555c3c9187d1473d44851d5481cf54b1b)
(k 7 10 0x9b23c53a2411a40916b95582351e9b58a5c2e44ddfe7d90824c9f7f91e7d58c1c11a9706b4ba964211f55a5c7f89faae3f27157034390724e8f24e81a1d62cb09b47a4e5880ea8faaa7aab4384da9c4953d558fa8791865a1e0e50c478fb3713e53ac49b93783a361ad1f93a8ca193713730d6eab2110e538a78d887a1ce62aea781cf54ad3))))
(br 92
(k 7 11 0x4dc2b5533f49c9ba56a319f130ab294cfa1a6e48c971262eceacf5693632c4b93e52b5c49916cf2be57212569ba4e89c6428d1b40dae21453c0da623687a9d7646d0314e21eb39b9413fd2e43e0ebb4f89714d5393f4baec528a736b4c4fd2eb31a61cd398db5d560bb351b434d4e6b89f21e6f1b0d226e5d52c859f3d)
(br 140
(k 6 9 0x1351b46b97665a042957665c3c5da564ae0693a8c6b91e338d74089b35d522044d9966b9b426da6a93286d35ca72ec4788f2ee4ecf3eac40ff204fa59d3d7713)
(br 146
(k 6 7 0xa30e2b1162d30813e91232cd7918a741c26ce28735da70314e4d9622acad27a2a5569b69854ac5970f)
(k 7 11 0x43d032ecd333c42d2b46d9ea326e7f8ff5b8d75589ba649b8fe71438a735d2341da646cb72ac4dd3f83bfd761e471264959a49b9968da1c12e876594628e36d767c846b92e2a6364b51b5dc4c0da73679764d46d81a1e1569740c839aed311e1f48f5b956bb11e1671b43851c6daecf908972bc9bc3c7fc0c7fa062de3646e6e23ca52ae1ebb20648d378db3d133d))))))))
(br 146
(br 132
(br 124
(br 104
(k 6 9 0x51adc5091e28ce6cf1562accf2dce623d3a2acb716e1a5568756d2c5596e52ce619f4b0876796f334ba4e2ad772d0e6558938e6a52ae5ad3)
(k 7 12 0x26c88ab40af41d1f21204fa4455ab30fb428fb9992116e2a6889ce0f4b5789792aa114a55c842567e41c4acae97114bb2c5994e4b445a754246c47c4432a855a0ea7f4bc22c65a8a97a594b51c4442a4eb13e88112e53a242c9f647a3652e22ad39b3c5088911255c84a19689916f1b222ab56aec2ad121cc8397542254bb1571117629497974e6a19688f1cd270e652d2747c448da848dac4fad3))
(br 88
(k 7 13 0x4ae975940b3c6586b9752e1f48f8387da9c8f35c2068146d4e7d678479027d11ed152cf4658d1528b289534622cb8392e2846d143211aed167a74369a64d833d025d1b54e4846d137459262089383903296a36b852e06cf53a04fa11967a046d236a734d4225c5d9a7074a8559ac4b9774312ed70b732cab36936206831b4976bdb44e9564789b2adae4f2968d956a734da34d)
(br 100
(k 7 13 0x33cb3568ad888ad276033513a25d1b3e88d84badccb4e9f424d9e1ccab4b89759ab4d2294cf1965d8ad55a0e32ca7528ad6796420e8f3e84ca3c819e55ab397856acc56b3e1721067a3c9719e4bd2ea72e93a33cb320e67883c869aa729aa98b32ec83a56cb9792b85a5cfa811762044f4d22ae2258502cb09b2ace240855c85113489b85b5d2e11f4d4442bac2712cb012056695)
(br 136
(k 7 13 0xda4aa6467a744492a68aac659666b92a1e56e112389b49534557531a63454a2b4d1678368970d70768adc1ada2a50da4dda2cf39865a5ca329c3e94e51b3c28cfaa51464b8cb3454b534086d2043ec8495166cf4e8811a6449b4950892943695a97a18d66bb44b3559a425606224ad5d8a56893740c5688f68d2d9f0b14b6785994abb53856b3da69f)
(br 82
(k 7 12 0x13a8912d44d6429c0a28f2ae5ed344d341f54e19435a9d9e04f21d3a891f596810819e87da6ecf27c9d9ac04858d3978bb24223e5ed3a6a8435a864789714e47b3d3a28497a168f28647cf467a76b21465926c46d6e659566b097204ab23d9634847ade164f2368180d25d458d74b46d9ea70da5593e28c6b34b4e9ad1)
(k 6 9 0x21689559b442d5635da29d10e29ce621c2ee6f2f0a368c2c5381cdaf4b68a7cba3ec29d42870a74ad4214641d2da2d74eb3c2ee7e5984049f569cd9e99))))))
(br 124
(br 137
(k 6 9 0x13a9713a56abc4eb3cbb023cab4b679762b55e08f1f4b6cf4ec9c21ca714639ade8233cd14e82854167a1ca71768fadd5b1b)
(k 7 11 0x11141c5165a8daec0acaacda8f13e7d888b10fac983b4c137908d14852f96a5d9614e83cb57610f2d698969fc29e5abb1426884eb4622515534be0ed393a9411eb32751208fa590b26c53c6e42b33e8874855a54c22495969014444ad4b2120e52e56b13ed159614f1b112405112c4fa0fab14ad144491b3ec58a6cfa508ab0fab14ac9da6af))
(br 136
(br 107
(k 7 10 0x25c9b8d12c68a2b5573f0d152b4c3992e23cab9f854a95a72d162324b127d2e32566146d134d4a25a8326f2b11e4bb2d9e25cb329557270cf4fd1e5bcad0b115e7f3d42e6e1a667a027d2b44f85d1f5633d0fa56c2e8b03)
(br 137
(k 6 9 0x16697166af3445692e9f94b4eb3c42cb11cc81a2956bb12e578a56892b42c1a67e9767883a3c3251e409f453a95772d1454ac95a759e0fb4115652a9d7727)
(k 7 11 0xc927cb112a1f4991a64258b2c06943aac9f2c4da2c60ed3192b3097a597669868a5c53aec58b4e4211ecf2ecb30bb2ea9cd38183e93b211a2a30cf2ed4e345a69f0cb34cfa1a69d68ac64ea5013d1321a2890d15662552112ea592a2c643452562644aaacae12aaba089520e7d58c9d964854513e23c9f294b1112ab36c9da6af)))
(k 7 11 0x27e67b5c59a0e659a650491a0ed35796d50446e4667d65ae9925e2b92e23c7d8392f41c2b47d4392a575980fa8143d050b57820974a292b2d10b4ba7412a4dc6e4609740cf49b59897aa495679f5aec909693a976593f40d9e14e732057620425d968f25aab09765a764e4cd2714e275362759647ca755a5ca36b9272744f6360fa815d9a3594f86589704f346b3036ba749089b6bcb616a5))))
(br 124
(k 7 11 0x3450129e83cbc65976608c1938cb236bb49e0232c21d4e88c9da2a50a1a491b23727039c851b60a234580abc1948f2ae96608a32bc33cca972ec52d9e5d9cc1650b4b976ab9094210eab1763f9829792f14a49d0e39b066ea1a48cb10ecf2dc8b90eab08769855b4ccf146b7a59cc5594b28d6e67a5c4f86d5594b67c9c2548ba4ea339aeda309)
(br 136
(br 104
(br 107
(k 6 8 0x938c169834b04cf8da7c1cca923636b714649c51aa63604f25e7a8d42d1ea50692364628d271a68d4481b6128d4b88b1134f4d68d42d4aab)
(k 7 11 0x1452ad2f431028d9f56e0d27d67c4c5b90b5583ea1eb7216cf13ed3398ab13ecf938358fa1f5022ac8f156479ad1ab70d2cf4b84fc1ccf11a8f20e67846aa69727cfa812ad7709116518a71f53e28e1649c976587d44c4b90b87a1c23d2e4ee1e4f5138d9ac20c8d358faa35b8ab23c3590f439cc2343ea7d0f3b29651c9da6a5))
(br 128
(k 6 9 0xa191e33df6ff14652e6a4092aaf13e9eb5c46d455789f1924f91b3d6b84a96e5718283a34256969f0ea102952bb3dfe7d0cb35cfb102971febb9e893acc46b2e96a5)
(br 140
(k 7 11 0x49cfa166812568aaf0cf4a91e33df6146234a5a7e0ebb02a6caa3254d2cf3ebfc3e91a4ec36c6e7ad705be6ea96b8479343591e7d99633d666510213f27599f69622446dae1f5fe6d097a99122ccbb3ea067aa507d5b94a1f460b5c49d5629e36b36488d20e599a441d6e7d053a04faa55d81669d12affa58539b443a563765145a5c2d9f13)
(br 86
(br 158
(k 7 11 0x11335cff0b733cab898cb34ccf7f89911eb757d2c7f8b73fc8f578ab27e60dbdae6119669845235ae34cd791857b2cd3838d76087f9af1b679cca2839914679748d8489d9f6cf7f8b70fb34b3e262647323cab6ba5c399562ad2a11a8f2ae260f236add070fb34b3dfebb)
(br 176
(k 6 10 0x57bec6795f4b09f2352e166695da970915e4392e0d2ff678cf4789b5989f92e1a59eff12e4fabc25d9e877d8ab27cb7146cf6bd6412eab6b96629cb725cb35d8d70977d9666b9a59f13)
(k 7 11 0x43aa434a54519074d46d438cb2ed2a20ea308a36a1c95578bb33c67a8c67a1c67a55ff4b05b9ccbb27c8d12f0b8494525669cdc54c6dae1a483a349f7fc845b8ab35cb71fe1ce36cf2ecd225cbb0afa5e8acf85883aed1b13)))
(k 7 11 0x324810ff0dad764902570fb6797644cbb599ae690849fecba187fb2ccf7d89b2bd661b5ae450cb398d2167212045990353a5829d027d5da94514ff425a62947dbfd761a6a53fd961b5ae8d13e25c4bc259217484a641ce364bb25ae25cff35c8489735d56af658971460697dc6ce622cfb4bbfc1a52e1ce36d76784b96623e0f090fb3692e1a59e1f48f83bfd7695)))))
(br 132
(br 93
(k 6 10 0x242809a22b4d126d2e679012b6828d12a11f1741ccf399072cd369910290a820fa8120e9784ba36c2718c8cf13246a6c254e27d80b2412153974998082e994813fd42a5)
(br 147
(k 7 12 0x40467b444d582305a615a6896c6b67a346b8ad2544d4ff80d2c479ff3d0ff4d6032f6588f10ec169832d1e598cb6bc04409aea167a645859e4bd96608cf306021fc60a7c659a72f50851cac479ac97b2c608ab0ba36a3e9ad368a945c502608c156841c972cec2710d74d8971fd96c14a941067a3c2ae82b3438ab0feb34ad2c4d99655cbe02c9)
(br 75
(k 7 10 0x43b2ccf0fb43b446887d0d647b456e22439ab4d167a3435cff509012b46ba859e4bc4795e4bdaf2121d969920210e97b2c8cb3d420d2479566b0d6959f63ee26cf0d61ae5ecb68a9438a82908812ccd7609130cf1ae732ae26c10d72ccd2217554f4b3215688d2e2810ad348599f503210fa388b34a8b340b063211a85d2c35cb3a5cbc468b0accd72346bb3e5e234cf85c8602c9)
(br 57
(k 7 12 0x4f434583210992429eb2582d719252b2c14a4ca2452b44ad90a26cf02de430b529920c6aa94b2144d82af1a241ca523cb765c3c5067ad311a5b8cb4c823c8d57b260e13ed11ae5ba3450a6434d4e2b55ec960827d42d308ca3e5ecb0a69ad466585d22e6b22e8769b454a0c960c650120260ab4468a352b459f4b)
(k 6 9 0xb733c305a63456e1fea367a346b92a5055a25e85b5e0299232909828088599667a2c5ba8c5591ed368a942cccf458812ac8f69846c044e90147ab55ec9)))))
(br 82
(k 6 9 0x48432cd760d2c6ba4e5dcbc90a5f1f0972ed4b9d84c9834b6bc2c46e7a3051a2766bc861622c5988b6baa41f465937336ba5c5599659c9c539560baa77faee5ec9)
(k 7 11 0xaf03eb3e368fbfc9191b67b5c579fe2a5ae9910b28d2157890a65ae25f1f27f217f8569aecf3042cd5e81a2cd4304fa598b39791b10f4b4843ea972711b42e9615b0b90d155e47d2f0bb97c848da3f45065a1c95484ae2834b4851a20ebb979f5fe484236c238897254ba2748da169560d142a485a5cba3894b12a8d42c4b9372f609f5aec9)))))))
(br 86
(br 142
(br 105
(br 88
(br 136
(k 7 10 0x1764f99f272868fa5cd724a590a59e8ae9f4d78c92724f09576aa09b93a744d9aeab31e4a6d1272ec97196aa12ed79286b9ed070ea564ca97a284bae445b1d4ad113da28538c7a1a354a1272726e95926294d7a1a5c52aeeab21)
(k 7 10 0x24c56dfe2e6865094324dae971455d87d638ba068aee6e6510ab94980fecb9ba87550d15dd15ff07142aa8970daa11365d9f5fecf12e3fd1619526136cf27c22d72a713345b1cfa0ba2f8da53ae40fe6145b1e861767f27c32a5c45b1d42a5))
(br 81
(k 5 7 0x23c42b5c88a12971a225e22a51ae0c24bd6d1152830a027d2228da959ec7)
(br 144
(br 82
(k 6 9 0x4ad4326450c3ccf58e1e572a70975c87f63b4431e869e9434b49ea928d08e26f5b0ab63d0ce625d9755278a1cf44b94e5d8ab63d54f309)
(k 7 11 0xff1ae50d0109729cca84d54d2176639ec47a5d1a2b697284d72e44792ebb3aaac4b92326e979a83fcafaac1c998fe3feb67b109398aa92c7b3e9116ba5d8e24e6d023d55fe9713744432bfeab075da644ece60e6994cc9b143095d8692028d155499010f3090f261479d572cf))
(k 6 9 0x11e4b9aeab27c6890a8d0d7929114048f0e7439a92519f355da642e445b1c9285d91e133788a944f8a12ed324d59e12e63a854a49412e5dd0d4a912840fe47916c752b44bb2f))))
(br 135
(br 99
(br 88
(k 6 8 0x42d0f112dc3450e12e2cd5711aa9d488a14166ab488ab43c942ecc64588b29c1e44399686972321f6b6a1a34f6a5)
(k 7 10 0x4d4f9444d10e61755f210579a8df13166ad9357ca2287216ad87ca445dc444bb467a0b3a1c2cbb56e4289adca1943908b30d19ac4d22344aaa7b1122248acc345f2a143aac489432ce222cca14443d956d1438bb284d18988b2ec2ad175d0f650d56a72aa5bd0ba1b440c2bb039d54f27bad8b32844590e3d95f284e74355c2642a5))
(br 101
(k 6 9 0xb94dc9b8975c956a50694d8654c89b5589b8935ca5c4baad4a4f17626cfe0fe932dca59493a5c8939fd56b1)
(k 7 12 0x2ad4a732a4838ab7c91940c50e4289aad4a8b052ae5161628f2e5362271f55a5c156224d511559111b4d11a2f95b85597311528888cb554d45789bc1c973e536b7172ab0b9aea2e11a731941fcca2ea84b92ae12a59084856e990e290a9cd189925137aea4a909f2930b923d1a558b94bc44488974dadc137484ee18d2f09328975ca9562bb)))
(br 85
(br 93
(k 7 10 0x4b53f979469110a4851ab91462aa6d345624b6264dd4308f55216431111e50a86121a0a5b43242a14481d5122eab68f0f2588bb434bc2497a8628d22f922290830c8543242a18483cc9d098c850a3f0123ea344c50c865aa5)
(br 99
(br 132
(k 7 11 0x971114bcdc4488d1d52ed712d4dd1934962b325aa08f95093f12ed16b87909ea3291348ea8759cd4284fe85a33250e635c4b9f273909464448d27a909a48593f3e4b2d12850e1af113fd635507f909461425d0b3909e4a3309018c8d1242a194226e95c86de7302cc86869749e5aa5)
(k 7 14 0xb113251a949f8a0c9d3f4dc92c8c918d13fca59fd56de1cc9744e5a59052b465a4dd2da6829d4b2191d0c294fe44c9ba1e16b327e9ba4614f51938a72163622c9929c4592ed196b5c96a364964e89be490a6ea0921968910657ca1c43a42a55081e64aa507946e4a45a1d6701))
(k 7 12 0x8da9c9fa2c11b3f45946126b14bc24424a551852cfd094b861089a94f939c6c91c0c24cff2032390a2624e06975bb4497852a02d19092150497a432d848770d147d4a8724210ed12cd1f8084b541a1aaa872832184a5c68a4226496b4602059d64ea871744feaa59ac6127f9382193b011628cc2606cb)))
(br 140
(br 88
(k 6 11 0x12b1a33b0c75384eb3cbb3e87912e9d68c9c40ca3678a55d98e16f63a061fecf41d774511631cc2a5689272ec52b1c63a6f5d0939294ad15083fe4e294ff81b3cc74185da4d2f09)
(k 7 12 0x31c6393b03101998c732e4e18f0916e65a2e068d0c72748b14ad181a661a4d12961297080ccc3491b035b93349c349660c79dcd4f7030d146aed9e136cf13345b1c36aed4a7914a176a563821d42c7998cf19663976a5938cb0bb9ab3c284b35d880996972858ea584cbc23d7653d8f13011d2ebb080c252ec7095a5d8ed15283490b3fd354690b52b1c5464e99a5a49d373fc4694ac784aed9ea3))
(br 145
(br 128
(k 6 7 0x90a5c7f84da5d728db3c266a54b93f49dfecb196678870f6794c87b22ccb25b4352843b3c43a6453c7f45a9542c7)
(k 7 12 0x27b1b1ae57ae493a0622caf5cb2ca19ae5bca7aa842c84116a768d167ac70d10cb1966bb44cb219b8cb3453a1a33f0f64d997270859ea8b035c852c84294d74c9161ec8b53d544853f4b6aa10f43a288b4b54a6bb452563a5c4cd9627b112929110aa4885aaac4938e6d10a7459216594335c90c1cf69724289a858ef9))
(br 150
(br 75
(br 82
(k 6 10 0xd11429092128612174a348602bb068a233743899cde421094066693a1ce6cb0a78894944491286120a12eaec99b2c10ba19e6124accb1de672112b56cfaa38088b146439ec43b2da2c7)
(k 7 11 0x32cff20268a7468a02c714940442e23556382ecbd135d8d721280cbc68911aaa1d96222d11424ee227cd541973597a43016788894380c8468c4d6e65051a5ea10ada56cf21695add8e5557721848256c72ee43098885b99e43b1e0275))
(k 6 9 0x2ee42992dc5bbe418ef9398f94be4e50d370bb2f44c63a8d773514621d96146a91cd8e26e638fe51a5f095d9d493843b2ce611673639172369b98f5b18e8ba6e7f0fe3b98f2f44d76a5))
(k 7 11 0xb16798f2746c65c8517090a95762368725e90a958f0103fca530ac497162a367825e6693a1cb16582ea64b72c43c962a505d4c96e12e59b5d624bc45ac54a61638cf2947f28c909a23fca53fac44c9253fd6209ac06c66152cbd7709)))))))
(br 132
(br 100
(br 124
(k 7 14 0x22caf25c2c9f65bdae21d13499cc49c39a2caf25d1b31cb226ccf32cab46c13dae8b2bc19e75478791d5569703aa3ce64bb1c83211ae2accb1974b4b8b335cab9395e1c4938a73992e7963c444592e31ce622c972e8af31c8d9567b116639950ea126e55a3646c5ba151610655c9d8e27eab0f23ab1c6b9752eb1)
(br 88
(k 6 9 0x1667f22c971161ae754ba3c0ae7f31d6626d9e1752e45055a3669a683d9a74d0fe3092f5950c8469845a958e6b8d70ca389fc38a2d661a45d1c4699660baab6bd0d2e95)
(br 144
(k 7 13 0xb711b39b3c3ed1e53636b329aab07f22caf25c49d076999e73478348f2cb4e865cfd56276591e46125616461a1a7673638af2365593b6391c6798e5d0a3cad3b6384bd2d3b679ceee7b12e2950727e97658ab41da622c839fc32d569759897274479cd9e1565d2663da0e51d335299e7363cbc3d8d2418af25cc75984cd3b1af4b3da5c39b1d9f0b)
(k 7 11 0x69a5c52a2d420ab31d4a1a42c9ed0ba5c4447c04f225ccf24eb320216753889a4478a1107a5c44b27b083964c750cbd0f5d0f20f6679cd0e07a4e90a7b5087b10ba1d2ca9a1c39c4e2231c9718ea52cc3d8b331e5e8780cd46392e0e6976b85759907057a1a5c8192ed7156858839cc3eede85d9cf6c718e3f92649c972b8c785ace2225d0709741ce61f67952b1c63ace0295))))
(br 88
(br 105
(k 5 8 0xd72eb1c22c7f1ed8ea50d75584ba958f4d0a19487d63c1c2ba9126df650836a226531cfacf)
(k 7 12 0x15523c63b5c31c7f65acc31cc22cc9b4b92157576196d194a9a25df231d2725c31cda18ea568ca4f995a8431d064b947558833e8cb2ed27190529fc9b0f68f2844451e94a5cab5d8ac9fc88a9a9d4a4ab6581ed2e9509159aad8f0f08e49cfe3b94a24e7f1ddf21752e12ebb678f90d7889195291c5652e679f23e4fa25ca39edae464a1529758e22c939fc49cfe3baec21d6649d333d9f252b1d96fb))
(br 124
(br 125
(k 7 12 0x444910f243a866e9732850922294cfa5a5caf39956cb0a3c9c9729d321431b528a749d56bb0e65da26a3955227473f88b1edae2267312e39a1d9e25c4dd3f5bd473cc44aca4443a843c85d9e622489427f5286b90e5bce73749d56c7)
(k 6 11 0x32c6796e52b1c1cd9632d3b42d8f110c752b444bd764e897a64b724297a958e2dc14a4399e973293339b2c294cf9094697b1e6ea1090a5e7f2df0b638cb111939374be16c72ee5aab))
(br 82
(br 99
(br 133
(k 6 11 0x91073a1c44610c248880d651132901244612ecf2fb02ccfb489a230d66ee287594be9aab1f64c95f26622266025dd4d3088794550df63ee5b5933d22972b29585d978aebed2d899592450ea1)
(k 7 10 0x14643994245762ed969710ea129a94832a4461286b2ab146d31761f71114d7dc04d14a8ab34c99becb3518ab266fb438610be44559328c2534b27914321f47ac90f3ee2377909ec32e5a11643b2c4b53748aed42176a14652d5592d1e461244d10e63fa85a72f))
(br 101
(k 6 10 0x12f10e4bc2c1bc87509a3351a642d2f1112a3ec874892f509a3292222dc4aa5cd297881a1c95858fb34c484917d9a7590af7d9a711a289521e7da4469b4497a86527310f49ce669834e5e9342d2eab)
(k 7 9 0x11b43cfb284ab0972844bb3ce61a445c2d56b7142133370ee5390125ea19bd643ed2244d2f50ca4ca4845bc2c808774892f53bec256a629e5ed302e9dcb785a5ea13988591c444b34312e3b92f53bec174ee5ba8556bb)))
(br 76
(k 7 10 0x328f291156699c434d2221e7db1cd3389b49520e44c874b9661fd9e25ec733cdaa1093a88c7508ab4bc7b1f650aec879017d87b50b2e7e284fb43d6621c63976404e6fb25ed367cd45d98e598cb6b867d2e164fc63acd5612abb27ea18facb2165dace1e29687a7e971661147b42d2ec712ebb27e5d98ecf7d90733da711)
(k 7 9 0x329c45590769b4431d3f2cd565ba8434c3ca5c3c8794ba75961d43cc3d6e174859ae750695d98efb13ed3678950bb4a93e5d127a58439fd3e25c35d8e7b85d3435cbb2e8cb34826cfecb3dcfc21cea63acd5711))))))
(br 124
(br 107
(k 7 12 0x196fb2ac8589744e7e2969d57b242968b2acb7bee2607ba1a76a08458f677a5b24116c90ba99296861ee76fb85b1c324af85a2226523090a5d4a1cc973c8fb4449ba22ab12ea543c2d8f2d18e2432d4b8484ca57b2c2454a58b1df62c463c8593330ab12d55c458e2ac63879274e657c4c6395657c459327)
(k 7 12 0x12ecb2ec195f685a0e90a364b50b97b1c658fb6392164abc5d84ea5caf648bb5587f2863f8cf1fe7efb073a1a7eab638bb052cfd8efb16e63b26371301fe0e89a36a16782c636fb11b229f6969434b54aab5d91129483a2697a842c4a589bec04396765a0c4c4b5412c96711489113ed2d52aad8e4b51b11e55a36a525c46ce625c478fa734db3c55888a367b14eab52b1c8d8fb63abd9327))
(br 136
(br 107
(k 7 12 0xd30a59584c9eca925e4610e9785b1c5595e6998e39867cad232a73f4bcf49f98f1304592ec919265bec5192eab9f84c845c2c1e6de7b52bec9faac5987b2ef0b52b258e256ab31d3f69c84638679ccc7242638cb39cdc63a5d921eccb31ca307b63ac5a632c4bb2429cf625a95244aec71461b562d355c9c6598e2428b242730a53c966c764863c8463ac5a703)
(br 137
(k 7 11 0xc71562ed9e33c9da86a515e52cfd8efb16e274ab4b95e19e9fd1445956a563b242dc3e9669721659abd9209b1f45ba3e7e976789f8fb52aad7615cb72643ecb32b8fb67a16870fb2cd564ca4485a958f2d08f274c7678cf162bb176c74b8972ccaf31d9214abb14763acd5727)
(br 147
(br 85
(k 6 7 0x32c2c99659d8f3f12e3f98eb30909659659a6c255215d9664848fb2c908b2c72424ab243faccf6a5)
(k 7 10 0x58b3ccb162c71762c4a527c245622c49f3ca75962c43da958f0f0b15d8a519e1e495529cc679329d658992c4589191322ccb4f6a563a5c5283991e63a9642295461369d28652b1d62d303dacc4eb2d0e33cb312e398a59ed8ea54a89734ccf2cc4e98e52c972cc7ba2abc3991e286c73da96421f43f91e63a9562c9))
(k 7 11 0x27e1965b9cc8f96a5cbb0cf2ed2e2cd930324258b4c649a634c40d6f3d8afa2e16c99094b25cbb1760b2973eede7b1762cc3cbee9652d214bc2e5ac70c7a58c7438c74a89d31e422a431d4a9501958ea57d9a625ca52cc5492f1f1670b64c868aaf))))
(k 7 9 0x11b31c7d8c718eb333d07a0c9c8389525d0769921242a92559e20e7f25d664d49a8a29d46954a1c4ea361193db1e4e236b32b21569a7b42e8b2157b2432cc718f597d831e9a7b42d922ec65976649cc64a3c509931b9d84bd7663bed3519e1fd665787b63a6a2cc970f2598f6c74ab264ea5)))))
(br 105
(br 92
(k 7 11 0xa10dab12061467d4bb44588b19e87328da25d097d245d92ebda044b9b5625564227a9791f190db5568d344bca9cf50250853a04539b5628512b9088da1f3d0da43ebab12862f28d1e67a4aeab215389b4ac21f7721f072b6b7cdc9f3d8490f49c4b8c7116d721e073d0874e9161ed2eb104bd6c1ad1e3daa8359a425e7aad9651b211273e84b9f4be45a8da311)
(k 7 11 0xc72ec4953653ac44658e1965390311485760bb4c66e4e849b2cf963c94539af19589f441e42125466132f0cb83c858e0ba4de4a1026b8cc248493683c85760da653fca690a22d96810ba22d96c70ca1970763be562a10a94f92f21d2128c0d65d43a8490adea91467c89322cba25d421fc8b53ac58ed1))
(br 135
(br 104
(k 7 11 0x88c842348f27d3a4648d28516b119655a26137aac85524f511464a940c2ab214f6228d14e4c54390a26ab4589ea650915b439622acd7114badc2a5625392121d2e242444a158a3c1ae42976584451a6122229a329745890c2c21e8621e628910ea114390a9c2ea4a484236873d889ad56c7)
(br 101
(k 6 8 0xc71024e98e7d073559092358e89212b9117157094490918e839ad42156444ca50c25732109d194fa2e51a22c5d95e45ca44f91e5d9173731d42b1)
(br 99
(k 7 10 0x8893d92accaf8de46525599f4929210919293d889e612121444f62cd215d9e44868644e62ab53a245d919ae9314f54e08d5569a888bb2127a17632b184ae4a786f538ba17653c4d32121a485d5dd6c2ea42ab84a32a1)
(k 6 11 0x12e465315b94e599f44264289890a9c6514e733c86b55a24196aa92a32265f2358ba8984247d494f68124a6558a845348527a5d908429dc2ea5d6215d3da2c9ec242ccf290a9e22b9))))
(br 140
(br 132
(k 7 12 0x65a0459a446382ad026b5d8559ad9632cc74788188593aad67010cb4b9035b86b0d61ad96972ad8ed112e679662baa1196284ba972cc6896617542ab638a10972ae0229a515088d1bcab409ad772f176598815c855b1c4de161f666b768a8c1b481418c72eccb328c72ec47a5d721fe5c897639b465a054222ca3146b729ac708b63a84938b732e068318e33cc792a5da2b1)
(br 129
(k 6 11 0x12e55a9d250a763c8c18e85938c735cbb2ae9e166ab4ec55c9e4a196d72dcc72ee670109d22c4ee22972ad7222d6ed10972cd766397231c45adda2a30b731e463fd4532c4eb450622ca73452eb1)
(k 7 11 0xd703ecad1388b44b32bc44d4e42d2f44da2c70ff4dc972acc729e5e14f3ec4e22bb1465b8af08f35e7a9765848d0a1aca7284d72e854cbd9697638b931c4bcf45c98e40a4a7928d77330cb156c727a518f2bb4284f556c70813c946bb928c72e4d112e3e94e20c9768ac62327)))
(br 145
(br 128
(k 7 10 0xa72863648453636a325c28e361764296aada2b72067fb2c45946938cf35e061cc35e9f03090d555142c9d4e146ab25da2146d71164bb2e66b91a24acd15c94e0fa2cccd962cd2b22c59933256a722e425d19687508b328465893975434f1662ce372502ec852650cd71af2d44b4446d273c84ea642c9428527a5d90a9d56c7)
(k 7 10 0x11a2351224f0750b1cd10972ad96081a36a79ea4aab63833e068b13b4b8ab938972ae068da9d72234459ae5586594f2740d2eb90ab5192e28a8d2ae0628c9ea3636b712132a5a32cee1ed4e2429e9129329d560ee28d129308dac4f6a746b1da311))
(br 150
(k 7 11 0x2ec9712e639174857614925d8e525772184a842ed2e156c709b9ad3218e6f4dcba0ba6531d2e0ee5d132534baa755aee5e12ecb053cad2ec70c70bb3718e174ca97142ab84818e9b9dcbaa199aee43012a224a76888a6c2454899908d71ad4701098a246b51a424fe27115582172144d160e6225532144d8e42d1f11a2a5126b51aac888c720cab2566b26d4640495c46422acc789a5d6ed1)
(k 7 13 0x9e8c72ee4b1113d2cd8e5dc248b91690892a254f194d726e362ce125dc041771b45a2222ca30eebb84ae48d94628dae4851b23684a8d6e2431108f092228d85935d119085191e128963b446388db1c638852645d5dcbc6793363917264ba97577218082ccc2458b14bb3c4bb2c32d2e2ace6156653442ad322ec842645d809a32f0d1baa4ab130b1c2eac63fe4258aee12a1))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 119 (by decide) [121] [106] (by decide) OMA.W315FirstRed.r_bits119 OMA.W315FirstRed.b_bits119
      OMA.W315FirstRed.closed119 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
