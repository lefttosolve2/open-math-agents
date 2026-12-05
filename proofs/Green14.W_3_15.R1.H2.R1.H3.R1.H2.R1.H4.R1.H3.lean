import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H4.R1.H3`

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

def rootR116 : Nat := 0x101002000000000000000000000000
def rootB116 : Nat := 0x20000000000000000000000020fe080000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 108 ∨ x.val = 116 ∨ x.val ∈ ([97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 < x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([103, 121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 127
(br 94
(br 95
(br 117
(k 9 14 0x116f7135458715790a771030ef379984e63b378590d08590d9e8e435012424066b377b99c418789d48ea0b574dc8ebdc4060b0745aa440e0a54814cee41abc3b88dd9d068527266886d551d1a33942a066746a9c8e89ad460259c42b349a87754c054e56cb12b615465a28cf1d26a5a93554c051608d66a1438a2ca2a1aa911baa9011861a0c62b99e56b541a6418a7d3383dce33526e4d51da1c2c28b1d4d4eaa945838a047ba4e3c66e6326e93cac4866a8685f1ee718e9d50a42c839ee40d0b3dd47339c48587518b1d3591d7b8f723b0b33cdca70c54d4e21cc1c65a18b1d9ba625547b98e6a3dc39054d496a6ac53483168e6755c051aa31ee4b4f75a832a643c8ea3dd0aa31064290144512b59a8a7435210ce8fcac4149a5894f1d20a1dd6b012025196275468a290a20d015a8b13ac3428cea22c63418a316a579175580cd44dcee45c7616475352d47b9d50554884a0c848eb2b11a40c0468a42808be28ceb1d62a5c11a5494538c749395246c343887146cb4389521c51b353a927116712228088b38a3431aa60a2b67d079185328322215e0a22e6a715a8831067bc9c53a3431aa478aaa51d4b5255b50cbe2ab1b127aac1d070b23619ca723697db64210498a8a578887924e7bd2caea16a18f793d549aa7a49e56f18e815e531b829c50a9f)
(br 75
(k 9 14 0x354b52b651a87353f45aaa4c51ee969d46b8eb0311a549fa9091d405ee2e433d6e0622280ad42c4ce6ba3458bf40ca994193513788a42b56b90d404673aaa6668b0d5349021ee8b3a8ad99c811ae809a47b9d642101449b48d1f4869d42e469428fa409294b51d3a96c6b8ce18cbe1ae852026d1f6a22d51617ceb219995b2b67535e069b1013145cb56a252c4dcce5a15333458c50fad557857b444690a3aac48e87d8cbc46295301b18a58a6c6606570be14684d458a9315e213510ce8b4688b549091d58b339b8a91524da8c468a38c93685172af87719c3a8ee63938838c8b94db5419cbe234a99b8a94196580ad42b9313195b4c4ce5152d474eac590cac27c7523f0196862a3e9f4ae12109a49729f292750b7019385ca4e9f08fcd4da628eb0190bec9aa528e89599c448ef0120e424744749f3ccd420cb998962fd15b2e53e5546d16a77809061e48b3a85a9dcb923daf21a581e5e22bcb9aaa6e63057c366e6b9dca1937404ea2ab074183aaa480a6eb56ba2c1d562a488b5c8a4d15e24351d534a2c1e6f2b998a49d41d66b0112f80a3e9b83ac05f6770831d4f22d4c58483ed25370fb5b33a7ca6aaa534519e4ea26257a3c98a9a6728ea32b9395b1730d5240a74d869353391d51cdc9a93591a53437b895a6a4c52b2fd6c3caaa2a3114265e0f284cad462c51f371aa214799a885aaae6070b)
(br 131
(k 8 13 0x2a48f19aa71554a56a54a6c1e2715a95229c7142a7c0e241a656213c789059ca022c6aa6735d3621a7ea0b3928a752567e99c2936d82c04d7548788831c562991e20679c9c562215395ca6c8c9264163e50e169f1457eaa6368b1f62c70b09f3592d424de0ea6b42ccf2b9388b08b859554b5367521645c048296a2c9453c5554b4ea26c514c254a2ccf2b9983f4ea5313654d144b4ea82ae4a725a4b5059c8fd15c67958a9aaea39bd1f2153e2aa82dc490d163a7111a4088d478388d28d206ab018da8c3e88dc051a449391bc8923c95a0293248519272720c4187118b0120d271b3eece0de8d2241aa631acfd95a3c8366885a6ead994892727120c85c0516af)
(k 9 16 0x12d0a742c244f94e5485aa6c15d0a9f2a4a733c6c4f84fa16a223cb93ac0c20c5493301a8abc202995a91d19d621724d4e2d7173034f95e8b0a98b9ae2c47eaa4ce0778594795d2c475379087719e564ae2f3351822c4a616679ba7d2b067549264fb5e065f14e0a2fb4f89307149a7c1211c4a2854fa9c52442e3b67559322a4854d87d42d3e051b3a14cd5399e3627c4db5c498714f94e7314e234854f8544e2173517e9a2854d99e0610119cd68d0854863aab0d12a490a02b54687142cab42a7c4051950e36931015a850d3d4f97c7e9a26742a6dee20c3a90680d5c55d53372ae27d018dc5c2a61613985cde0610a2c53254cde666707eaa45ca6cce26f213449ba86288da714f82a66f210ceb18e8992ac9b2a4aacd602f745855cce8b94e9bcc49c8855c94e2ad2b9bc84476ae8b94e1324dc0cce21739475ee7107b9c4ab2667b9a51b010791ee93d563a416a231495c2429e371d24efd9892b475390d655a563163b3729e4203bd5616811aa85a4e62955315568d80945472314e11738a9c3351e2a695d55362153e54868a14cd5399e362a4ab35c8da7c8da9c07193d6cad8c585cdd3e26d4e67818559375750c1cd4e1ce0216c73adc6c56d4328a8e8d19acde16538d14d99dee445011c46ba030b2ac0cf433893517d3720a718189a8d5a19c5ee9f10320c99c05ae12d4fa3a71405ee9b1ae19519414ce1363609a3a9dc23a85196d255d6a18e5ad720a67999357baa5162d44de3a41b141c537404ca26b015a88362cc48e885a4f1daa9091171d2aa47c066a2656a0cf2b22e19ecf1d62d6d5e89))))
(br 125
(br 79
(k 9 14 0x10b3f88a32f11075788522488a9b5127e5f33c84214da224a5888a78c92345d0729e431b132448d14850a8c84fe22613451b092364fc215131b1d622637458884bcfc19ce32710a4c5121468b1b8c825cbb44b144da462364e8cd3612d50f25a89b16a718d87114ad11a31b8c90b12a4dad45a91b52c6642ed079528a5a5829e332f0da8f9f8a283bcbe7f117588f2166715f019387591e0ee952e54679095202772028997abc9f8da4b8a72e5d611e691e54a4647923512679083c912bb11246bac5d98e58d2e75cac9788d9bc843149b5dc8c5a446d755b98867908972d60223c6768c9c4be4210a9768c661220c214e28f13138a6c554a93b936a7152b90715395207942a9d8e2555e1e5768911249d0624e953b8a953bac28f1134441bc4a72d8a790a96373525e95853d46468b8bb4ac62c7c9ac8c60c66122033d1264054e5b08d3165252463a0e7a2b7113466b6322e9a9294d5452492904d94e85c0cf468cd44492960d16ce214609cd1731c5490aa7a89c636252a2b0480873106af112bb6892912b4560d9c12ac13465214ad19a8d1a29241371b48cda758af44935808bb2bc9768919515835193c140a926d77113049397647c060a264389728d0a96392e29d76896a92710738aec2027d5da6d6a1075792e8d051519764fcbb4b9f41c55e27e5f20d2e19c715da258a177233ac17ce33109e39883abca33091f4b9193ac97236891364b8f3075dc8451e0e44851d1dd61e4895d83c91230d1cbb4bc442ed121dcbb49dd6184694bc040795dc1e3298ab218612c14a860c6c4fcbe1724ac9e0e25582a322e78a4eeb11a0b6a94d88941cc14ab1c90a0215d1f6087d12a44c258a971364791212e83c84c14aaeceb2d)
(br 93
(k 9 14 0x7108352a0ec526482883a569320d8a89030636731ac839388383a548d9114851942e7e224c116a1c51942ccf3fa386d2428942e6e202891da82b042e96a44cfe4e24f2b038a5632858b54dcfe0e8f1122426aa5a69106839d52a484a294d2033593cac4666b3f20e3b509107279588cb567e9585896a2290921859079392735460cb6329531884cd4484c6486565350b0959ac867e5f0b53e9090c721429135113f90a1212b21969d5361f4890f24c9114851351090a9468c266a969d44b496c84c6247094b48ca6a96c867e5f62a5c4c91223693a263225e8db1482a5a89037a263719a988cc248ca0f2d25e83c844d92b1b11941ef72725a4b6369092f2431b9aa24c64851b2376520b2300fa429025f90a5d8b0708196896aab21b287d206469b12a2554d4d5022049591c6436952445212232d4143c8924c4cf1931a267ea71074c9194b846e3296b541bc638dcd51214e8949c559062c52f194a87d0812fa0241d3148c893899417c67919128310a449020b72d4242565b213aa5d36c7)
(k 9 15 0xf124e73252968a59a8839832d8b92d335279fa8c11347cfc4ac9e320b14ac665a54c256333f84a5c4db1c2247323e364fd177591126a27ecd93c644d64e54d3f4d6330922e4fd17336222c73f8ccb52e1368ca5c84a258e16a3989ac854f1b19aeb24e49d213c88ccd52154e5a44453c652142e7e970ce4dc44c9ece2267e08925e6b1929a14f1b9ac859aaf11941d2a4d842a242163290b354ec7aaa0c2950a2959a14b273993f49c9f8c1939d466a4e675193f1528cd8c54cdd2142ca6a6e858499d7358490b2166898b3722290ae4ce2434b3ad075124e6892a4d5192d4a941b344665a26f2d217358489509b24d1fa6cb4ed909d52e19c315273725483047cd69212e60a3c88a12899b875a3419e6e896292a41d444488d11b371c51e4a84251b9aa3293a9485a5d0741b355e484234ce7120c50d1b5595e41484927909d5469504690a5f11a674d9514bae58f2b212829210cd479512a4cd53c6c5a88925daa45e0b279e84785ac9d4aa33ac1d46990a4e2a3273389391e8d112b584a5c4b912c70a72541a51a8f4b94b16b21102194e65ac9d4a485d62ae5ac845288d1951f2744abe6a1831b182eb12a60a8c759822a52b4d512af053c8cc14d93544860c9c9b4ab1c938a9cbeaa52c254754da6ac789a5c30546535355788fa34a5a6d2e93a3e5b01)))
(br 120
(br 83
(k 9 17 0x1034688cb3507390a566c74465ee4f452c66069f08e97e62214732024bd3e7f08d80a8e4620d4a0852fcc43dc1e58ecd0854d51a41d9e3a236024fc8c4fa94b74b13f4bc3e9074850b234f9191ee40ccea1a0f2312f139c852c8c18f0596c4e024fc7b9439fc8c7b9433dc308be368cec710aa391d9e3a9b0414fe8d27a8ea164618a8d0ce854b8830ce4ba047910333a154aab1aa66a5a3563a203518284f6b69f404491439ab34da04fc64fd42b360e3f4a1cd41fe9e689371d10a4d506cd52c6c3e90648c4ba0e5153d54647051524db548d88391cd5322473511148d2ed5036cf67e4d890c0d1348d2ec5409531e440ca64da04839369952aec315a247527093a153f1b9e84d52d80c8d1713e236031ba785308db08ee670cf21273170779e9a31d9b852c04809071b444a9a7e2648d3b866a648d68c768613f271aa8d20aa931427cd546b360eeb)
(br 71
(k 8 13 0x51cac40e56672571705dc0d3e40d0b51cdc4dd764d88da4e20e7f2b08b8191d85cdd3e6d0ce8088328c476027726a52d33a6c5ca4a022367f1ccaf41c9c3f91b19d4645d16b99590b1fa8ec5c28c8b3a9de2624e6299c9aabc3392b579ac5788199caf9ac2c8ca1640e6a8b9ba941d6429b85cc8446577378188c8bb4066a4fe3b37858bb2324fd372123a0fb1d9fc2e261727d0b28d264750fa419722363a56e32234c58bd8c464c52ba663f8c55dcdc6a9363364e4b4a6b563262c845464e476625153f0796ad455e23a5124e677ec2e56971214fd761fb3f15f2795890a6c314fd95a8c7eaec20dfa8b99899116af0af4ba6211c9720e52fd858a48719cc1451cb4968a3389bc7e9271c60a52a0e3707)
(k 9 16 0x9f15657842c2d3e772324ae6a7e8a55789a94b1b24685cdc215fa82c1d3e8310720c8d5785d92d808bb2fc1c4b602216754dca8a5b01959dc5492b4d54a834b89b8e22960246d072b0ea3e885a36a32bd1a46d0b074fb1422eeb42d2e2367f28c8d9d645a0c5189f41b1c4b5d69f867459350c5a69d71142ea22175122d06979590147454946c711d4294a829069789842a8c51a2c18aeb4acce295069709356e0a25d8a9f83ae48994a27f138e9138081f57723247030ee1dcda52c6c19e4f2b216526462173f45977074f91d23b132321aa90cae3a1c475214d589cc4475aa828a8a8627f438e9fa3f50b650519de274527e5d94589b544b5395462695c14a223a8523a8d08d8285b1ab4d8e8d4408834291b3d23a809764ad012ece2652fc8c4ad3341899a2c498a35dcb6470763933203231ef4312d99c1c458c796a7e7bc4c99a461aa3ac76864ce0e1f47595d3440440aee46474bb23a751aa3ac066625abb25b338393f17653d333acb6261aa8b23b3f06d6a8eb2d95c8441a022ed0127e464a57bd0c45aa32b9a8854fc8b1294acbe4199dfa0812148d29a8633cfcf78ec2d2e9b)))
(br 130
(br 56
(k 9 15 0x9b23aa70b54db5c29cb69ba569f18e27d168324e1169f2a2d78188ba0c55a3c4e6a2a728a5466a9cb5e3613e46d036bd148e8ab24eafa2b4446d3e49d1b9c93940daf519fa2441a3e19d362e44fa029b63841ce51d344978ab3386d8d840cce214891b6369faa88d20c4490aab9cd4499a4e26cab6395150e37015389cd444d839d454e077226a28ca7ca8a029b3fc6c19d36236a3036bc8c9584f94641cac9b6395e27ca3042a4d3e6395f6711e6b93e26c8f1264d91eb19c9263623a2a656b118f011392728358bf4429522c4939cc6c9c8a9418a980ccd170714e48d3623c206ab478c74d99e560de215568f2cea78e8af29c951075188da568f57a360229c9398e9b0957ea4f2b0ee47c6f2ad1e0b5939fcc74d8ab5454f1b11e46cab5386723f594dc0d3e14e4db1c4d88d26b1f15c8e9fd3e53c6c16b599aa73036bb04628b94f92b418c50b6379069f8384291246907392360f351306864a52783a7cb3c7441d3e46d072468ecdd433bc054eeb)
(br 155
(k 8 15 0x81a2c544fa54aeca8a7a4ae4f0120640d16d111e3157623e4e2ec8b0675da9c62867538c547a5e6614a4654e670c55d8a2aa23161245c45121171152a3e075b053a7c5192747cac4d51981b5c41935465ae14d195391e29c6718a8f44aee22256952a4958a78e9ae8d14e6d5886b94e5b0fe11d3ca347f4baac4191e6ba2c2988ca9cce3152747aeda33f02a4cea749e022e481956a704699e06d758855a5c339064fa2c4f86753aeda3230c549d761533345c1c89823ea651c0e3228cfe1074f91e1e54e6b0852254e13e791bd1ebb9389590355a3c2ad1f0111e9f206d746b04458b94060e11701152b1418771628357811a679ca3ab10893fb0430433d4646297678ec054eeb)
(br 45
(k 8 14 0x1270214bf338ea02a1a5c40646c722e20c99c044fcbebb4b93f1724dc8c4db058f132869c92744d7649c89cb60227e8911d68a02a50bb6885dcb51b80c8c8e9068892746e02eb1432025dcd519449194289f2ecf2c1b388da4675875d0d829f0fa2548960ce419e4e9192397888cbe26bb08bccd12225822ed3349ca193db3c6e4646c93d0dd701a89330c14fc0c80bac998a64fd234ccce97d6c68982306024fc9fa8d771311d9f901475d7432fa9c49d3e0f241cfd7646cbb0957ea9c8da669b608a72bc4a6369f266bb689274cc918a72be9b2a6362375393ce426c95a4cb6030718e08d96b069622e7e305090c13fcfc468c14db1c4da7ebb9192926a57d519ea332381903214ab0c14a88d4488325480906893fa7c13e33a16b630480a94fe9b14a21442d464660a9e36d7)
(k 9 15 0x5453553c8d2b256095a2bf4539772d0c146ce646c70a75d86728d434d880a95073046f20e572717620c2a55631d370118ebba884db1d173306bb454a29cd791829d13351133960c0c41a0e10191a4e6f2868353bac95976818d71d6a71aeb50eb53a56136c18e875abe0222d036ba36be26cd729c6b94e8909f4487735d2a18e8d4d94ec111d2028ea354eeba58359fa254fe9f07f4f9d62a26b232735da9c26daeb50d140480a653e28c40d3667202eb5391b1519ec0dae8d9188b20258a3491bac2154ec10ee539ae895589b27c8d91b2ecaf22e7e8918e19d76176d78d8c72f9172311b6395e2bca727e5f5d8968c79ca670127257ac5170720e1134341d4eeb4185da9cd71a220c4b6029b638673455118f012a2bb5388c936bb137036bc8c126469072b26d8e57895a66835d8fd4cd1707063a6d1a35c267455da9d12425595152ac1127314ee8391d45c19e872320e1e6872753baef2450c11826392f014a8ab116975c875c6c6731c8b92e63a2c2c4589a335464a94b98e5f41893a7cc723a3052346d3e25a97809dc296365798e2ec8b4ba0e3e29446956c110144901528ab60cad1e514eb1264592a46d1f5f08b5c85db453f2312d62846a145da02689f4be4cd010b92a5172b3acee970af31e3618d193f4a95d9d631c7eaeceb2f9190854e562fd2a516838384fb1cbb2ac4251a8ca5c559772322e27c8b25e3e27cbb91a570318252a46264458fe9f176a5418a555c6daf63))))
(br 90
(br 107
(k 8 14 0xb13048d95208941c6e7a89c8499a5e8ba27012127b88f81cdc2a5124d92a2549b2ee1242452ccc4dbdc84aee03231136093648511256a197c90a2260c4d1213689304e225cbb1524454b1b41c6499a162a27d9583de169727e4d612bb1eeab10347a2d1227c9722d824fcf711f038c845cbc3f89945a3c4ce5e40484ac51e970692528d4b93e11e7126b014db06964253f2164dccc4a93626c831fd32bb40e470d0e209b1c6331b09b28c266223c98a556246c4793651089528894b936671063dc9199c91c6d12a990bb42ac9b0ce9894d83aa6662243f9c44d860a6cfe61246609cc89aa63622c44aac9f90191a6dee47cf707fa59ef1307541c894689f9f552405373320e4cc7f899339bcad2e224448899aa643fa5444c29cacfe8ca5c20e994186744aa499a464a888cc50748ce22a71b1332380a6d772d)
(k 9 15 0x1358097697071759820e2eb212c19583ae232d25689cd602771122372b2bdd6119588fc50e568ca16184c6534ba0c8088b335060d30b2352e0c32d1c5272371912166c2d3f07044d1f9ac8e024b44d6024065a2fcc441a02a520215ce246d2ac115b404ce93890d6c95405ef232022a53f458808ad99ce3235dc1d3e4cc819d481aed2b0bb99844aec75adc841a5769517625b0799a56426164b52b0d23ac1e428312d5da160d2bb1467590c4c4861a0ef0b4848494b239a9130c21f4a32196c052e9b12146e02121a6b553d0832ed014b9830d8f880cf44852f0d1179e94d3049786d446089520e228090145ce3350c1868835362220e4243444c44e22e33d0e33580c9e5620245e433512e4052960c36264051f41c48480b063e83c6c2c4c14a8a59cccd49c93a0ebb3891b4453580cac4ae2e839014b977139682949ab06361c5391829f2ee071f05d867379c4838dc1c5892725d5e3052a15e89304e225d072b096c5c9741cea25d065dc4e324cd032969f89719e664d5191fe06ab27e99a0610944982af25c4352d536969f9fea20fe973344b9830940e6a29458a5c9f95e81b063229b3356c52a0e15582930b14b88499aaf4492e4f2b10d425119586d25c38a22899a8848cd88a0f2b27e84c0e4e25c898caec49c9384a02404a2c45aa425da25c80a24819455464ec186c2e6e8f))
(br 140
(br 65
(k 8 12 0xe633a9c8b14ebb08b2ed3653b1c2c51e6b854b5d760535585358a549b6397c5789f2bca945853c8d770713e938ab13f42a9d7626ca290aab19aa70bb96c4c2aca9a1cad8e254c557a246b8814781cd3947a2c68b355e35c959399f94c9599d762ec478cf2b93a94538a5c253f4d916214675d8bb27e5b08fa597721898d11a21d563630a6338b147cdc93a7e47c86561aaa1cfc811439aac452c83cfcef2185a5c639455554e6b840abc42a7ca92aab28a76a9460e2229f29d3d165a9a232d027d176542bb45798e6b8ea31c54b5d1735335124443459b3d216408850732a90b66d55a235c6bd9642ed1ae40bf4908d722ccd8884599d021cc8505729cd2cd68cd54b1b)
(k 9 16 0x4acce53a8cc740c4d94e6b85198e9b0b142a9e3a29c9f62c8c5395225666a5447a26c557a244793626dae5189b08f3a90a9f2164da8e3a4ac8f57b0428d3627cd7458af858853344fb55658dc1c254f254828a755493f1ef1342a6ca713e53b144d98a4a97e4622caf12b5798e539ae7314e47c0c6398a515aea912d4798e23dae53aec3dc5dcf4e2424ed3151d288c547622854489b1134492aaf146578ea206758b881cdcce8f08533976a7053a15ee23d165db5d4a27246d0a45c9b99e06256675d9392144accebb8ea3c3391d42a6c8ea9d82ab1122ed0b1ab2b4784dc7cd71aa8391f41d36475076bc2c1094fe3b2b40d1e0ca8118a8d176851ee8190b2367e754dd6cbe17642ca8caceec51761ab038592d5148525a2c32d9aa8a752948597657b545d8d13ab16568f25a8191da28bb9a91e23b45294fad79b90b18b2b04466f0b5d8c52c4579643a84734aee568f216a1a561658a9b23e5d8d585c1d2a27e66c7442b5c354d2314de33aec2058b035381965a9f8a3214c57b8f72cc748595618295518d13b8459572142d1e22c8ecfd2d12151bdd3675216498fa0a9c84d2952a69f8a354e6e652a623c9b519294d553609d65abb11258952156891f48f3a8a74288f1eeed474fd52b5e2697))
(br 85
(br 150
(k 8 13 0x46936759541dd2e08344952c7226974d889176c105dcdd01958bb89a5d1e2a48d26e308f2972628e93110711a29119aa25ae650a94f82fa349711a0e33154a25ae1fcbb22489a3628c89a567fa59375db047e91a4d48d083494065623444c8626974787b931638cea906bccd434ae9223e0289a5d367507907399a2671639760e63c87151b1c4ace2bb91839b1c404e2af0a72bd1138aed1235d134ac80a46a1901899ae11f3347e568d22695bf49b4b857a7d0111f29a0ca775a542a4bb3dca7918f722695abcbb4490120ca775844d2b2998419e3a3c85f19c9f0ef014aca226cc28d2629597618481809943b9364dd1f4ad13479d52ec5)
(k 9 17 0xbb11a515173340c5c881a16812351e12b40e6a1de16475353450946a3cea2347f1294751133a130b25623e3a42d356bae446a9d0a1ef011ae80c2c299093de6a8d4a865212773452b20695cf4204653451e27e84a3ceb1d62a5c868858e842c3442dee42c76aa42c84d0c9faa68a12e57977093dc47c0e6a4844ac8f9ac244b8972ee7e4855e0754b9768f849ef1d62a241e4a920644656c59e921768408f744903aa8ca20cf3114847bc066a1d480a24316668129642a6a404d13166629c77225ef5511e226127b99485897629e63aa50ee23b0b0658486581cd4428858e9039aa351e2073553b049aa1a4d6023163a0a69522d0621b4311fa1cd4c520226b2133a342146899d1b1d53bac9f9126384aa7cd64749f1fa474fd5291d42a5c4bb441e53e80a543de3a80a56c53b91b23e5d91ac7418469494299c4291d44c9ac04fef71519585f8e9333de022928099cea971120e2654091a28633aa4ea4a844e6b211830d3f490c750ac74d8892145294326d0a62944419024a89a8f5120cf3507166851a8c3466c74fd42d5410b353f53e315761c5353f4c58e9e418503334979a98a4e51d42a354e19c33aa442e3a9a93547552f7042a266a4d91d46844e6aa2a2552c71354aaec5c8f7449093dcee242854d889548673dc8ea6b0946a5daf23))
(br 145
(br 75
(k 9 15 0x1012ed2b51a549fa025db14173210a34aa8685a34a912b2ed2afd314bf071ee3f4a94589f47486a6a52c05d61731d40486a430723a80c4e161fd0b25a84a42859d619d16404b1a8ae496a12a8b165677075a56b9a8896a12eba183ca7cb113f2f93527d2b2c6a245ae61614c812c41e495d453f22e16b9345fa5491d053909e414e3f2d26e1d6570962a0c23a84d0cb654576424b10a62e4955896d1a2432b5481e4ef2124295c74a5a6681c3419cf7aa8b94251a294b932cd616d70cd8e8a514b4344e0250ca90d142a35ae22e8319b1d06752c05d61a2fd0f24092f68a0ec55da9c3f6724343ad3c204c196c4c63c1d76424538c14ac35ae44c3451a215025f1ee8b1464b53398962689d63a24ea4c74aa91b3543429cf7899772d8087d2544a9a44aa04349024750128a94809016a98a8d08112d98d24a8a127ba5b01519d69a4748690d4d5013290d406aa69084994be4cd168110926a8b4ad039890228d6249d09809d45897240e566ba024fd498ea3616354752940a76aa14953483d408811454a1024aa8ceb5512a3490244c2ee262ee56a33acb483a560bec58e83b8f46d26a62c4e023aa36429b)
(k 8 14 0x203131462a5724189a9fb390ce51cad1d4db1c63a0644d5219d36d70fd25b0d3497266839b44d726e3a20d071ee30636868a996b5c30a069bb2841b4460b5c63a6e6a0eb41b442898219cf7688fd4351d38a6d0a0d166a64c128c42d47074a88392b2b6514dc8466c05aa4ac0ee83c84f78ea14a362a7c6ba0250e7a47501a792f203433b880b5512215a21aa511a25f0d17ba0651d4480a0e19da2cd358c728c9a9359099c83a024e4d7406a220e6f2b6676692c2a60225b01249554e4d7406a220f2126ad14059a5b8d86ba3af70e26899c4e4d706790c750ac70c52163a80a8d360cf392869f18a9ac04a18a194d0a14cd162c75d6a7))
(k 8 12 0x4048335c8090623a88995ae8b1ae839fa47c256430762aec888809af1129ea1c74b610197b146b8aadb60e95047c069e8f8a95b60e7590a6c30602418ea304536b8750cad7458830534a98b011d48ea0207f3de3aa33ac8536194fd0694a8ea1027590a6c90aa62cb214467ec55dc4c2556221295608b988a0223b3112ac118b0117311a68b121a88d442234da5977350ae49977272a4a8b166e2a45954d51a6c5c8b94db54536a214d3aa8d369510728ceac590cac6a8530fea30a683029c7d1b074a8bb2aa5db554e4ac8fc048320212a5f90c1c8eaa68ba9d8aeb)))))))))
(br 130
(br 104
(br 82
(k 9 15 0x4cc16e964d99625caf7dc9c538fe4692776c6c40e3211aa791919a6893a07239b93708d46cee45d1f1f2668dc1c8d8a1142af25e4efbb1a4423efb48e120286c64d32cce1fd824d54d0e650cf6121a42869a5d0929bac67d57bee4e20c2350a9a8378a745d06859ebd44288329cba1f72745d0729c93a2e53cf51a15b7d9968fc9ca0c1ca77696e369f08d4b89f1fd0324eafb39071193ea5c8d4582c8ce7d26693a0c5248332ec64ce6e8d5b846a529708d4b8a0a928d5bc0d1b1558cc9dda13f57cdc65873418af50c9c4189b509092fa5c3f8ce5092e0e73349d06b79e820d5e20d1f4452f3323212a2fa6d2e19d6f0304d2c68332cce1cc971fd8232c8357c9e9b2b08b9f826af553a148f86f26a5b20d0a78a2c7691a9e88342935789fe362568fa32b69f48f845cde334d10a4587f379234bcf44f54d95a520ba8b9b85a5514292f3d91a3606d727e2bc8fa6e4de56978484694541adc41abc1dca726ef650d2b3989b949374ac4194f4384a5e6627aa4bd48387f6b8f11cd4e5b8d86b039a3e5737137a593658d092be5616e36830d64da36a70e657b2e4f1d)
(br 70
(k 9 13 0x2068b0975f8c71fd06a912eab20e5f906b71fa848cb152fb93831e7b23305078da7c31e4618f23998539549191309938b12ac63a9e360d32342434a13270864991260a0e2154f1b4f84baac107299988326e46b712986919818c725e468da9d235515646d274f91b40c2a51b83a2d7e27c8da0c41d160f70941ac420cf660aad8e14d33ccc8ccfd0905f2fcce5893f11f3355a12751365fa2d2e3053f1364184d99d2e3b51660ccc1127f2a8973389b60c9c32c9b3389b4587f9f838a6d830313f9e923a4c256f2b091a9c55a2e7e13d53c8c95bf491c258e1268f93247d36b724627b094bac44de3e9484d8d63dd4646a78188b2c444aac589571f1fc3d43696e7e10a6731e46a78db5c22cc1256c77e838cac95b1e1229c4d9072b14178c4c2f96e899133f94e971ae41a4616ea0bc6268b9f86b15331eb69b020d6e7f4494183838add2e23c9b60cac60b2e4e2dc44c9b20d6e48c7b5385b4ea7b55b1c338a0cfcadc256226d4e23cbf26d6e4246727e849d556970ab4b98e17e4dd6d6e8b04d9844d4b98e22638a6d6ec19988b1163fac456549918c760aac65a0e5f8fe44c8363907a092341e92a90a931e7e31e460dac750a9e371d)
(k 9 16 0x2bcb7176898d72ed6ea117622e4683ac49592b9e89ec6d335263aa90834b91b49c974f895add226b89b24e4cd3f89adc8391b6bbf57617e41a2c5b9072dd264d91ebb35d6224e8da7c8987b41aec3396e0be9f3797e1b4639ed064bcad5213471224ab0e6818898a2c0d334fd2795add2e0674ba6c44e66b710620c8f9bc9c2dbf576a11078d8fb2fc83b186b17c9b16e835d87acd499a7e93d3444c83a0a934595aa4eaed04da654e21a9b50822e1a971fd622070d5488d9275da9c4b927839822464faed36a120e5092e5d9aeb117e48e0648d3f2565dc1e4e20e9f17650a9c6393e838daa5da1552da9c8394e5d845c1c83aeec6a126a19653c6c8b9e84584fdb637418389f9faa49188f2fc63a0c979590725d76b17ea1423a754b84f97497558752ac8d9274266e9f5d8b706d4d626bb20c8da66a0a131d049df73726e95a0cba9f57844a06ab0fa52ca5cfe3a9708941cba1368f92b93a06b73e89fc9c53c6e3a41c977eaed3241c9712e36a9c3686da68fd5360eaf12e4d89e93f8e9fa974cadd220fb9393d3f6369f1365f906534eb2b08917d074f86d53aec578af0a0a92fd3aa5e7e0754dd65418dc7552c5099a4ebba0893abcb19484b91b83aecd70958bb99abe0f5d3e92b26625e4ebb2664babc17695aa67e60933578ab2be12103425571f4649590727ae9742ee3e2ee4e24ebb889b69a15654a5cc72bc89aec5dc0c4492e4a5199185793efb4ac535238caee0f2706b9546d9f9190bb539af359194346416e4e54d060f1b768c11824bc7c95c8c6397631cd72ecf62ecaf6089f982849d484ac42be86694bcd49584ad27418b7078d84bcb6d789d0414e579a52246d234f891a0f2f5d917106c729a9795c65fa95)))
(br 99
(br 74
(k 9 14 0x3ec45cac2c4bb7da565322695cbc35c9f389eb1b1ae20c54aacf51567195858cac9112258ce5f610124536b90911065dcce3e2232d4fe56a9a69ec3c84dccd1646438cae12232fb24e54a32465ea2846bac4e32b2566b9eb139f84dccc4b63e93bec2233f548519d5432ba6a5c0519dc9b3aaa52226c93c345ccb6021751907551a3653c51cae5aa90a796a3428c9f8f94e4ad76fd25a2e8ea9711b389fa5491a6d508a735c8cc6c4887f4194c7d9ae3b8be3ec3bb5cb64ac3bb5ce27b58c8c8084b4e240483126bb2ac9c93a342568d9f4555dbf54229aa12348887548a022465a9b3f5722ed390aa38c9c93a5a9ca3456e725544192f45959455dbf5621d47b13fad93f7da37392b25767220e82a488fbf68a2bca0a232d3f53fa6cac47d5d48d13a895e8d826ea31396c0424d424fc9cc6c3a8554ccb506bb54c1c35d0125c48a854e27d5e4ad1349c7f20efd3a88b25c75244d75885ccad070b983a7c5053983b5d1ac1)
(k 9 14 0x428fa48c9310991a368346ac4368f10f13d67e852a23e8912a2713abb44fd0643456d1378c74ca4750d3a8f125c46cfeada0cdad55489993e8e8910da86c76264349f12948889cd6b284cacd70b7ad848d762686ce4e28d60a6c245da589271b41eb5136aa5aa1ae339351b636b10bba8a365451b8386f20e7ea92369c9354e5337ab050a46d2712213fa7a26f18eaa4488839f6724fc2929ea325b91d9e3a233236bac51aa70b72a60e2dc5d25a4d93f549d52e2a4549b441cc199c342266d9f95b1525dc4c36a9e4623a6d236a983bf50a2dca9151869525127aa4927127a8cce1a13e852448354c1c8687517552976a8a70672dcd6236f553d6c53b5c818a7868a720d522dd331ae45a131f0a98d94633a9cbe2dc41ac44d9ae4bcd789a4c3382591d2dcf636a736c8c29c46e7a9ca3b5b35cda2929c891a8cce1a2b72b3ec41a331b54c1c898adcad1f123139a92b56c48a3a9cc4e1ac146a849a883548548a3412c42dca983a44a0a5cfa1830d06f20c5d9073558bf50a272a9292b127295bc4788675888b509523c5365f0f5538fb1115bcad523c485075a6a45367b1364acbe26cd74589b5ba5c4fd334ba4e3f6723ec95a6649a6c99a9eba2149593e489ae97256f11e258ce6924ac9ccce1a4cc3dcac96a72fb46d530710d4985f1ac86c1d3e475392264ce57352aa0d6511a6730d4db051ab9))
(br 84
(br 159
(k 9 13 0x13727c46942b706f5786f2853f0702ee26a323542143133ed1d1461d60e1f4715c87550cad2e2ec8d8379f48d5c88b21543074f97c759f646c3fbed3e12afb1faa8897b7c4e7212e4cd43138e84cceb3715e4593744cd612e6f21666a107f4683f8868d4f8431fd2eb91621333aa5d2295959dc5b92e2dc979c9762bc972c69c9fcbb7d83babc4b5f62ba66971f65d99c99976b79b833abc58a5c1fcb258ade5646ceb1ad5b0af95cccbb83a0c1fe3646e4e48d1b157434acfb56cce2ee0e29ea1a267f22693d6c89ab644d4f99c74288ea1d428bc4b17a85aac499907ad9d4e32b4ba6c3e8451450a3ad1b10aa12e889214428da8328448cda13f1948dda224a12edc57617148bb4b10f5379428505d379629510a10a3da84ba244f536b541468216e77545220b6eb28caf23667508911f5628d9c813d7ac6ceb78942853141bcba5b933a093d1ea6d788eb06f758f65d50b54a0875cdcf558875d9c225d6b7788af28c50632eb50a363aa7)
(br 149
(k 9 14 0xcebb177233ac8b865c9cce32c833d636a5142758ed1fa6f20e360eeb90e6830ce21576a193c1c29b2733a363ad074587712da6c9c45c1ed649d2316351949505458d917077eafc468fa5085f4dc769c4ea44c9309b529457e97e061065ca96c6405111e2a09413c4bea4883162951c64e1c5fa40533899d46a828eb2839d52a505daa1968fd29a1f4752540e2595f9eed61014469a95a1ccc7ead63d8cf030bf3dbac3e90d0bb4d2b32d4a9da7e94575c1d1697127519d65d9331426597f030b25897632d4a32c46afc52a0dfb6333899a963acd68d20c3e8b14687d235d6cb0ed999337eafd1611641cbf518bf4bd1451916525414ba26ed12e659fc76aee5ab70f61dc8332d4a20c3b8de41a560e32c469dcbf2721f68a837593720d011d620d4acb14a4b8cb7588383a551614a835b844a349505d6a91a4ac1c4a8d65dbad42af)
(k 9 14 0x11b8fa0c49d2efb18abf23646dd648dfa24e4f6371152a7c7e8a58d8ed8c899adca7172b792d3f4e27aa5e273924e759272b7338f82a3279e8cb26e9b2347d4a4b627011f64d8892266b20d5e5b86d3b45d53aec406468987aa9d075d82fccbb18bf32ea24f5518084dd07a8a9d77239384ad44832bca8afc25ca7ad8af89ce51d14e5f84cc8d462dd165784698c45c4d2f0120e5b86a92b512854ebb9982c5018ecdc5fccc45a66a88bf809772317e2a8a732cbf808a75dc9dd70d25a25b07358b925496becee22496c1d19418a4bf57e23232caf9ec9c2967b1b13d8dbf4939fa20efd96d8d3e3ac2269a32dd623699a560e6319683bf483c4c658af488cb58a967249d1311625cbf5589717e8badccc56e0f1b20e5388dcf596eb8e92720e5fccc2fe664b93346d1246e0e6310799c4c5053d15ecb938af99a36a580c5c4b875a2c973f57e17f3729c428facb13648d96670cb91a6e3b45d294fd8fa2c4f5fa52c6c0ce8dd6d7e22c9e9d6633f488a9597634f87691a4f88c8fd91d6cce8da9c8ca2e9189ba35d68d9270ce2dd172346eb6bf0aead848eb68b5b8fe1b47d3f450a34a54f88d18cfd162a533b2c7ec4e720855082e9f4449ea8537a9d7703)))
(br 129
(br 107
(k 9 14 0x14225d6285060a4d421272325cc158a344c8b71f43d9830d5191f4b8cb4dad42de3e2e4572c9131424692e2dae42148d60b2e6a11a2dc5d1b0bb1f0b709a46d467b23a4a9448d0a4b9722347f26c975a8850d68fa358228c7f046a8c3bade965b26c445493c88d60b2c7a8a4a349abf4b71b52a7c3f4b93050a1424db051a2dc5d1115ba327d2348892960c341a532444c1868a12e8c146cd56a45c8ba322de3e244a14467a5d2964d9115ba327d0a13c66a3c491286928d0a18f91f23f4b2266f1791b4651326b1f2dbf54a8b09ea84fd4288fa6c2dc6791a363063e44c608cf234993f2366753a84b689b29d225253d84ac51a15d5b67f2912357eb7391364fc3ca7f235bcf413669b68a1306b22b73d84cd56a1425891778a37491423291a3d63627ccb8fa47512368bce4a4a2616cf54dd1b292569bc445385b99626c8d3dd44a8c7c32ea29cc5c5d94f1b5083d8ce6587b1fd6f2345c4dc6d6246d2b4de233d529b44de225889f9820cba8c7d11a69b45a96260c366a4ad1f46c5463e7d27e60c353648c509622c6bb4914242562237354e46b0a59ac7c93609b51a1dd394ac14a4ba84296a226eb2c19ac7dfa95)
(br 79
(k 9 16 0x48c8c85b8b909435199385291ab79191904896d4a50cf636157174bc33c8c9ea731ba7a9c91927758a8c8d1ba79270d645c8c44c6eb6bf05094ea58d850a95398b8ad96c2850abf938710b99ebc45391745a864624f0d14a46c6582cb2324667e608518fea5304d64586b182a75594d3042248533923ac923464faa75d88c87d5dadc112b745afc18b27465764a51945a3eb614262d6ca88b97888b50c8c8888b50a9494a2e1e64e8c91ac165cdc1c57e25d2308d33a94c13144a982adaba3061b199b878983351fb41534aa899ad8659b4955844ad8e8227b09436b258c8f32e9aa19380eb5ca44cb26d1a5097e67136478b95fa2c65936296322e465936a5889e44dc71468468db119e9db0916a5291a56d3736b056f2b1091968b50826cbb48b1445976a1a88458a75da845db15122ac1c656bf4b85b91a59524659b44792a2ec5b96d4e9122e4a8146a2b8cf4a8ca44d91b413688d2dc9ba4a854a4a42accb8b8ed16e6d3f436a36b335044adcda46d05831f)
(br 93
(k 7 10 0x1423f582953143052a5fdea4bc6d2669faaef58983ea546d8fa6c24d420fb130892f897899b536b701f63ef54b84347d5aa24c19b825e262666eb514d8fa269b93727f137aa84da0daa110d465d660cdc4666e1627f7aa5d2a8f18a1e46f09b3d6a29752852c9cb727afd508ab1e4c11ea8ca852aa7)
(k 9 16 0x4a95b86c649b1fa3049b26e8b5b83fab73f22cc14bc4c8b90d9395b3066e1fc8b5bb2c5a91b5192e2c4da434b921ab145afc14e9746846a9d0a11b2325d6225c9994e855088ca36a714255cdccb11a7ec4d4a3b489a35824649b172284b1adafc5888d5094acb21a468a57ec4d160a79eaa726de260a94658b7538975fac444d2e5b95b5f87ea154ea13699c458eb3f8ab338b1294ab2c86d2543ac3c9834d5a91c4a895389be4e15b4fd6a8908b2c94d56ccea50b1286322c61aeb2329390d1b48d33b066e26ea313624d6219d426d02366a8c99e6e8b5f89aae4a109b49cfd509b49aa327ea2c3c5725298226c05d38ad4b12951f3511f19172fd459644d838c4c266b186cdc7ed24ee294938f54d9faa12c4da1fac12c52a754b844a12a31fc4d911529e4498a53f99c2d52609b4699e66c112626c8f24c9e424e6294fe1e45f99c38c252e24c52a3c33a6d826d196235362c57e304898e260ad45f89b2e51ab11364dc97478fd2c51165a94b22e47130425e96a29fab13aa2d6f2b07b898b10c67e8e2a19587528536123a49099b8769c476a6737508609d6a15ccad1309738a3e89a6d6e23ea12ac5291fa483792e75a2ea52ad2b4d17228495a3e975b9567122e8c8972946d959562ae9a156ed608a50d66d16252a2eb612b1924e8cc35d7374790946ceb29216e9bccdd66aa2c50937135626d5f876a945466aa4a1a8d14a75a5447ad69786b11aeb5089b07719d1aeb5ba366d14a1d6a4d451b4689391a7ea84235421678bcf51352d44c146cda1d61fc5552d4437b04a14ace54e91))))
(br 134
(br 117
(k 8 13 0xab0a78c86b13f2eb3933a9d0a57a84359265595ec11075c9964cd7e8b0ce4595e4e50a4ac45a0d075c88f1398ba4ecb1730760a7c27cbba89712662365b115c92724f7111d20d4f1922cada329f50b54418b73990a0e3454b8ada3cbf26ecb20e7223c47adc5fcde0230449a8412683889822dc9350cac1454ccd656234b791849d44c193c04ee2b65cc1c9f95b938939bc831c6568f25691a4ebf4fad44f94612f4328d5e12e57cad0624e652027712215c755dc644e445a5e6a304af8c8c193cad1e4dd2714260cac8babc5787760a7d9611a50c9c80d3c4fa02772242b94357c654e27c58a5c9989f96857a84c12c6728d1292ee7e56e73190a153a5a2ec9fa889f60c9e0e95)
(k 9 13 0x11f2b16e0feb52349f255ae404a8b5d2e27cd71629513e26d2222c6d6ba35834b08b9c8972df136b89f22caf2dc256ca7f15e3f8714b8d74696f6f95cfc2969b246a5add6a6a854646959fc4ba0e9b4aaec0a34fa358214ea32034b0c153a029b146cb1362ee0e305012ed4e95067ad95b4d850c1d762e4a36589b32d829f91883a847f0a183a8c58942971aa5a90150abc1728d5b8b940542c110725d6a5c8b19075d99c46abd422d45ca3a8d60a7c838a32ee7e15996a852e41c83a9a4ba855e27cbb2bc57976a160a5657270a129d821da7d214608c19c8c180ad546182851423aad42ad0a1d56a7112b4056a1d4a8bb5622c5015455660a34544755882fcad015a88d60a6d2e10680ad460a56285568d57907304a320ebb0a151883a8576a727e41c9b968a72c48d60a5c4b9122ed824e4bb83abd2a1ea8f2fc284b94191e5fa5c5a93716a7741d5e2d442ac41a56a58964750691d56a2147558a0d2e7120e3d50705919d013ba0eb94b92325d075fa3420cb95f85d85180ad446ae44751a4a8f53aac52e9b04bae51a6a838907392ec1f537015aadd1733))
(br 79
(br 154
(k 9 14 0x5288d60abc469375298a3f52a25ca5419961fa78a9446b0452abc5588bd0cb7419ae97a5850adc975d8c517e518b1afd6e970b78888f404a19e8f114bb1a85fa284f116f11a6a944a88d658469768f32cdac193cac0538faed2e12f118491945e7e0a32ed8a8917e2125d21275629722b67150a5cb088d50a02a593bec9b82acee6bd2d2e182ed1724696a5450162860c5c970fed74acb465bf465bc5460cf372fc9b1824dd46cb14a28d8a316c22d6a219d424b602fb93862bec8098a3382e912a55ba9c42932ab957338755ba6d77230d729e867d853a85ea16a42976a10a735e7af11761e238cf56a29cbb509b6463b48d0969fcafa58bf939e25db151235cf510aa13c4418b635c8f29d2210a4d1742b976539ae6d50cf4508a147c50cf4b6fd5289523e9587726d1f0df2b4abf49591f3b94eed15e8d60c6c9685d608959dcb92868324e2dcad9c6568f15b40532bf5a84a9972b08329cfe3492b8892b1dcdb4d05b538b932ca788a033d528c13ec95ae4389f68f12734834892c1528f15cb2cbf0b65ca9d1aeb)
(k 9 15 0x84abd3f08eb04ff1b025506b93fbac9f871758bf24d1f8dc1c468e29f86094b1f1827f8db5c5c92a8f8953f94b47c4ac24eb38a5c5356a444910e2b5304b2294ebae8eb2baaf4dc41a5d2b190ae92b079692d5d89ea95078d88386d2552f2d3ab148f9119f94147523444c1a58c12d4a4a84c55d86092f4b17238a465766e4192f3f2ee1227247696a11424ba944797eb507f1aeba1c4cb36a35d6b70ce14ab93f860a54cb5782ed42a511ac15b851a36a511d1b51a4ab05ae2bd3f17e499e25dc6e0e1c52efd18a1f56a5054a0fad5282c50513ead4418f2a55b82ee0e758b560d654d1073acc1ac9113069ab716a29a2de7a915c8af2ecb521542106b5758c54491d60dc48a3049ba949ca8a514eb531965ca6f410b52dcce2d465a94f260d34b211f3709ed654d5a9c4444f1528a69256a8316a5297e62c041e54acb23a32e9a751372fd2220ccba094d8893760adc4251d304edaca8215e60c7e9a14b3d2834d1374054b1db8a84da183450468dec196d641b58283d044887f2be221b5834d18296a8aac8c1a0871244c1a69d496875a0f2dac87eb049741e8218232d5e5d92f1fa6a852b2709cc8d9618a7e8959ccad5e11d57cdd3d11a8ea7b2b3c49188d255832d19616d4a255820e32b4bbf69635c3fbee7e27b5b23a96a7a56e9b2b2465298257b2c2d4c129447a5459a684aa5ca511ac115e529826da095d53672968b50919fb14a1142a59ebee4e29d5b4f48ea5a0aeb59e9c41f66bad4da449824f54a7f16a2831d4b429d4252cf4da48d07282a5a4883cb52a8d27a4aa924b53d36b149592341ca59ebf63620f394f432cb52e4a19ec9c65a0e49c5942465d2e56b724e29d5b9fa7a20c52a9ccb9c9394ac65d717))
(br 74
(k 9 16 0x3fcfceb133609199f88b27f4d4b5d7371d65d98a1628b272a3106bb7ec1c3ad621fc915285aac5761fac1294b13a94d182a69cc23582a31da7ea9abb50c9c535123f54d5292d3f49160888c04837594d2333f304aebae6e29a890917ea9aa5176c118223f4d52a864e16283282389415665a20e9a5654d50c9cc50de284b141bf60eaf12d8892d809623f51960846cdc479334d9644d94a58a0c8caecfd4591949c466124264eed0e247e4f2d3f5424fd2730450bb415999a0ec1519095583d8e36f0e30758cb460884ac4e2fd3aa5c4fdda0c1a58c18f907306dea323e971464daee5a41c294b136a0eed8d8ab25ca513f459464b94d25d76a11464b8975db05fad724e8d9357590799875a0e6149d5e4653524e47e6a99d348f9517da0f2d4b80c59693c7fa68c1535fb4b26621245a0dd75d0c19aa8228499b069b2714253447abaa6bac7ec1d06af13542516222608c5c0cce9a5254d7e8a12c491107ac95641d627596a5e560fd5898297142558b12952e7515e22c969fa970d6af508969fc092a541d5e8d20efd58a0c2aea244d3741e665bd334b94d1c435a0e63578ab2854e29412e5323c7b96ac4fe50c5792f1314a4b95f2b257077ea467241ca725683a5c4e51e3b91283abc5392b305074b90757d751b49e02246529828d14a4ad82fd1fa46956161b7cb5173f11a969077ec6daf17)
(k 8 13 0x468d6914048ca0c1fb2b33a023f51941a5c9a89ca03351651a7e88d0d64e506a55bae420d5ecb2720ba2c8dab51d620cc199a956e2561067d9cbae321094c8ea80ad44292e80a940e284a5d6a2033d529741dd3d5a8651dd3d529b66a2c420e6605ca0e5683cce9aa57ea3c7eaae0fda0a7a9ad6e36244809235b0e22d51a2e5fa6912346aae66bf112609352dc8d3f54a234b52967e11aa1050cf66ab527216cf59aa9636d7))))))))
(br 85
(br 102
(br 82
(k 8 14 0x8ca3c4d4fd25689c651e284808598e941234a1256f19a9137ea3c5787b99d2e0cf413c51ec540c5c26aa693d46523172562432b256f14dd19a399d1e53c0c4ba2e45cca12e8120d013b85362ea322c404eeaf20288a4297958a1106918ca543b95e20c950578cf2b3ba5d8a25596a90678c91640c9bbacfe12b4799c42d331fcee3147f9ba0d5e0ea339dc45e56999d68f4b88323a348594699c4691b8e9034fd1b8ca454ed1)
(k 9 15 0x1394749147c5c22747579dc40c38aa596f711a245f60ea772428cbed2ac70d1468c747468aed324aa9c27f1731df6464cb818579ee1d5018bafc4692aa79982be8e7715e18abf2be67171111065dc652ac795d3420c33b2d3e0a4a668d3988127d464cd171710b8199c2027b8b880c5d164f93554bdd7e1fa992a48d08541881234bea11f617713176fb2fa558e2444d4c55d820cab352158e1fc3fb153e990ce3f8676898e8d0bb4c91a9553c8c4cc99a64ea1f6a911a485f6d11017d838d253729b01959dd8a102bb1d44ac2047195cfcea770c54091a769091472121290cfcea18a8118d76fb4a845da2c5095234756890118b1d8bc7c52d2d869338b87f09590aee7f130958b921465a2fb1320ba3f4ea994587acd4fd266c54084850d4c9d41c58a8d688a5a6684a35110b22ed02348eb4d11a465da88cfd2b2b478c70246599fb151ad11da46a554e9718a688628ead18ea020a1a665a954f89f41888a5488a42d17d89cc5c4fa3a8083fce462c762e474d125b0d11945c852f1f1358688d8c862cf48b18a77021b151ad18ecdd1e08ecdda23461627c48b468e6713210a9926885c851d4344666a465434de3aa93a88ea658a771195484dcee41a64a986bdd7e0719a98a9923450d0a4853546a7c0ab354c88ea32671551a0671e4ef1d067282798ea358ad113246a554eeb))
(br 118
(br 82
(k 7 10 0x5db5c849fa9708da571947820e37196b86b8ea972ec8591b6f4ac842446b89b35e57418e92b8c895077338830ce778d85f25546d790aa419d36292511644ad13a39219b99d1e0ce4a9dc608b2488ce8f0ce19cea9b4b8fd53c0c8d90314e6bc6e521066ba2425dae7d9d4144ce25cb28d908af1d44ba345789b4b9af330ee6b94f1b8e8af07f2bc679c8e654c6e32d1)
(k 9 15 0xf735c9712e7722c304ce48c0c60b1c989228eb442a572988a11aeb93d85195ea1448af0f74d99632e6e9f136c7608339230331cd10c7958af31d22c1328b9344a91a28918e40d722fcd754c8c6888199cee26d8ec12acd454899a5681a423d4b52e3450398881a2c97206b12843dcf6272d1338d16baa646f50235199fc34ee4584650d47646a763835c8199cf75f9372306bc84a2146828954833b5ca714e6b9ec13ef74fcc63dc8da7ed754a25422667b9dc11a50cacef0322c1dd239a90914391c3491a6e7dc86ea1764de068f29c9b2869250c8b2364ddeea18ea7c3892353b1d82850ee689ae4f86bb44f628c732422fe6b0344835cbb91c340ce9f116bf91c0d7209b63921435af451496bbd4234ce5197218e9b20e8a19c51b5dea5f1ee2469b639ec2fdee3dc8ea5b1b2264fcbea36b96d43446a831d4b58e890ce226a34487ba5a7b19d36975484d4fd07719e6b3747c0c7d9355c92b26f0b46c19e6f034791b0cf0365a7c47899a068f339033b91d44d2ed11f6c7609d453909638bb28c7aaa5ae2eca31ae8b1e4388c7308f2fd0c758cb6621764892346d196892d46552c72268d91b177139692d18f4391b5cf62329695e4b5aea94483a8fd3293146c8c7aa4247d2b84d05192527ea4248e136f23e177033f6264ae1359232a92568c92b89cb52e950ea224339068d12e7586895a5c89921217039b9372669795a3d1625c579ee830714baed2a2721726795a5d524c4971030cf0b478f74db053e1122fccc25e6a9f12b4fe32a927e2ee467b8919c4b199c344f9163c88b4483b946711852a25c4fe3644d468954c85aeb5))
(br 126
(k 9 15 0xbf1172ae673dd7ea911d4f8834758ea106ba85024598e2367bafd527b07aa2e261dcc7538b120572970d14b532256c75881631f2ed062eca19472b4cb1e460ee41976c7282d73d848da28123244d7626c8f3aac52e950974087b8be9f1ee9b1369707ba7e4645d2b3452e818e85db4503176399ee7b0a78189f8b8bb68c8c4f90217d5268a5d32c512a29c6722c8fa268d8cec76887a99c4ab1c4751b7a8a59e230c6e6ad7548d10ce7a8673aaa450d1fab91f8ba7c47502a711f5091347da25391f27c834ab1c27e1a27c659dc55cce8b9eebf5488dbd455d7e8b688aab458e51918af15e32cbf33d1c1173346caf5fc5c40cd13fa9c409424aa1a106bf54bdc47d2a4d8d1538a941b1c8692a63839c6cc768b5cf620440a6c7aa9ca911f44c9b23caa9c4ea48dead121a244d732886a0610e566727deab905f23d6223da247d3e6ba552e0cb68d544349f4797240c7ba7c8eb1d3640c7727d9627c89b1c9768cd5828d0914b91b6b88f899a96f589a3c4cde2d71424e572418b19497acac99c4d1e2bd960ce452674d3d54e3c48b17247a8dae810ea28dae46522958b91332c89a3e8c9231712b65a2678a326712a8f833ce626971424092246576a78184da5c20ca232d2232d03191724dbc44d997411964191944c2e66b1b7881967f1346499c5c45cac4192b1ba0b5d52a5)
(br 98
(k 9 13 0x24245d117892b1529f8c92b1d6771524f92b115acd446da214a4bd46561414c94b210a768c457646423741908b525690d06129905c9dc5f4b91b2127ba3741464f144c453f3d0bf19e064ac97689191a3110975cc8495a424fcd188c253e45c4f9030313f2112ed17a88dcac4b95e7bc049b99625e570312e0eb30abd0625e562bcaea427ba129780a54759092132b4bb4428667518cb28c30a7eaf4484267efb4ba7e6a8d08d5792e11a405d6af1021f7174acea9712e53aed2a0fe45d467b9772302d8c28d57846984f151976892560eabb0bf3f7da5d3e44422e7bc8d3e5f83aa56809dc5f4ba65532d12d8d88f758a557847bad0a2669f97c754b52e2368d2ec518f7429772325697236658755192b0bb3713f45e96cb5785062f1b26ef7429764ba253e1125dcb444a462265b1b08996a361ddd6bf01de7ecb0eea544abc968a5266fa1234fa049913644a96ce1dc9b27c8ba42bf3abdc2267e4b496cacee4da5d520ee8b873538bf54c6c11b4b9b8aea354e54bac0999d6772ecdd122254aaf05351275cdd1e59d4ebb13f4c94a2bb332bb3f0bf094683bc843cd144d91e4dcef3f08d145999de6f093aa5da31d)
(br 122
(k 9 15 0x26491ac44b89aa530314294cce4613ef74cd830d09b639213c5521eeb14b899152b19888b27c46cee6b9497baa6464cc47a0447a2c8da7c4db1d831d045c8e1a48c97204992568b8bb91ac65a9505d98a5a90a1a15220cd78bcb4608d791c3562b52161fe2e3dd038c8a90673f93654c0c1f71b958a96bc5e7a0999ef4140943788f7286f146cfe22cf78cc5c578c142c9b9983bbc636d103dd9651989239091b6889b1310cf4341b5de2a98ea941e88b89563cb5621336899c8ec6c28cb5522671740d6a12ac740c4a9aeb50cb8eaa4818a98db4496863cae967b90d11d18f2ba595278c5e664ae074d3d85187731c9f57a841ed02688af3dc7b0a268cc63a142789548ba572da6aa4b5448a93442a4d18ea1a4ce0645dee4d541476423d11e6b972851338b89f81a1a26d4190ad42a5354863a6b8b1c5df68991d1536911799a3f4d95cb52e13321a5caf1a24dc8da32a732c50c4e0646c81d3656670a78d92b48499a4278c5d5e45dee83042a9a818b9213c55268c741a31d45e667b82694ef18db5d4a23b211ae29c8f94e6bcb52f4b08b8e833c5daf3311d5482cf1d5499da23443bcd53e8b89f1fd4e14aa90a99ac5cd16bc6c29cce26e5646c5c99c8b0cea14fc0c485039c85faa63a4853512128a853e14aa96bbde468d)
(br 90
(k 8 13 0x9aa728f20c9ab5c25e5625c5d2ed1e6bc8488a2e23cb926e421d68f26c46ae66a9f06125cbb2e89f35cbb4c86b9764bcad621843b9ef011d69f12b46e3e999eed713e23f2b6ba5d1a9513e11ab926d2e0be4bc84b102eccd2e4191311106404b1144ee4051144a35aea906b99625d7248d2b849c475c0427cd2c10973ac759eeb93884b9a44bae6421dc5ca7d832946825c4bb5e6612ed77b9d61771f4ac5dc8e135107ba6cd732ca9a6c84426964264675c053212ba6d2d2d0891ae979aa9a75d14418eb4f90b4fd336b9a46b89f35cd21ef4b4b6b20d799a5ceb5ca362212e9b10a3acea424c13ba3c22e8f758bb4ba541764ba54a99f89591b5d630d)
(k 9 16 0x1dc7895785a3c4ae16d70a1974a1a56f10891fcbb419a878b5d1a23e320cb1468f29c7b710cb23ca71ed7d37256f10a7a09e2a19fcb2844d954d7899ba0816d21cd89c453c66a48499a574d09e9c92e212565126675cdc8991228656f1afa34a5a7e849ee20ca775c650317106234ee958774b844e7ef74d9191dc3ba25964cc9088d1063b91341112f199a2ca0a4225c771366778cfc3b8a788926eb7211573bc2e822249b28e7778c6c9e936448ee4f54126289bc6422267726e89a46679fbddaea91165395e26d2e0739babc6baa42a5ae8b25e222bc9707aa19fc9b282a94667a216af25ca91fc4dd134b9d42255e45889548893f9743f95e182754b84cc78c6d52d745934ee1d63acfea70aecccf145b5c3f8672685953a5d1ad118e539aea6841cfe3211b1144846ae4329368c88d226a1a561d5372d4667eb14b8bb176a71521525f5db5c0bea94c92b1aea94685486bc251a7b58b1c2e51a1770923e5dcb43b9373358a5e4605cc049f8f9dc25e322530b2345dc666e8f11a8ca9dd70d)))))))
(br 139
(br 90
(k 9 14 0x20e5fa7c0eb479653e32d53191064c547ad997210ca6284f8eac509f889769a20d2b17f011d64c57e5ca7c3b888a132b4052a46c4bcac8dbed3ec5468bf23cb6a324ace43894b3ac9a6292b2b12a9b92b1d7194dd1e5fa7d9b35093caca5a471b236fb4f92b0995089ba34995f8adc8481cdd1e9f11e32c8f52c059a4e425d532b1f61c5d63ed4b4de2252d1b90a7c33490a5eb623cfe1c47f4fc05ab3d2669590346d3e4cd0346dae1969507ba069fa6a94b18c89f0cb52b5e42059254cd99a372b2561e33f7d8a1c8c485513c51afb8da7c40e9a117039e89f1b481a369546b5e52f51354ba721fd520c19acaca93a8974e43faa42e832d075791e614688f4c88f1529712b8d9fd62954194b0c52a60f1b23216e8cd8e0eeb18220dd624e6d4d483a54f2106eb11175a54c147cac54521232753065220c7f255326a9350dac546475a0e4ba547f88bed3e1321fd1aa32564d6369f0c1a58388a260a36668b256658468eb3345a36a96bcb4919232026bccd1622c809ec4596e2bcf68310680a46bf23c23e6a9ca031311351916d7a58586b288860cd6134b20e60888982d723cbf4588f2fc2de0e8357846c44d50e3351734d4bccc11e714b858a3d8223cbf19caf3069b2795860abd3f0a5abcda918af60c9cf765894a5c232a13a8952e6567727212a46ce55ecb03a9c52e24d339b88d3544aac6728f2569ba0e2c48d57846a5458c651e830b9959064b60e52c8347a7dd70d)
(br 106
(br 95
(k 7 10 0x1012455e51b141ec63116b751ae422c868cb8e88d4c6026351866a041e24bcd4e24051a8b57a64818af25c48d464b52e7507a5c8a32a92766c050226b0124516a10a65b891d2d46112a32b6979391d11b3d1e63656c9891227a46d6cf31b7b82251a2259b3512e91cf4ad91665d36069f)
(k 9 18 0x15e10a8b75a949683d14a4aabca775aa46585b94e57b2c4195e53bae7240c20ea720ec6eb4f829696af31ca6c9c5354a57952eb958c704e59641a2c914049ea6a0f7809469a815292b272cb54adc06b48a958a4ac75c7d075c93919b0165a7ca59d68d90d48a721fe02a791a345390723d1612a5ca03232469ba0c45a3ca18f6a7a584aac693c644a883a55721324892aaf2e51f2d959094346292a20e9f5c94f2d0fead8a98f840c754f1975a5c4b8af25c9512ea910a8b9989781852d1fa8a730d0a754c75d64dd0727b39053d2cc79e8639566b0120293a7f0d918af25c8eadc47dd683a7cc70d641c97419133daa41ec979aa4e32c8fcaceb5b94c83895a5d724891b27c46aa32b7aa565a29d3919b1309795cb42555b9594e29c9f2bd97270529ac8b32d3f0311e20d5e4f89f272af3589f272af8f8830e633a7c4f95247c19e7e8540c754eeb8ca844b9462455e2569754852cad3e1478ca434d11a66cd42dc7731e9a0a5b4cae6b1d2562a4b731e0e2bcb789cb5422843d845a5e5623b5b75abc35a9625caf9589bcd51d7594d47440e6e41cd516a54781ec63a26671d0af5286d11da1a24a52d889a871d404f74b14344a9e8389f2631d7ac6c4dd194699a07d4fc669a27e5a4dc4f903198ebad4ef11d6788eb46c9f878a9673191462964f01468a74659a31c256729f8810f29f52c669a24e9f0a78dc4452a37019e9354c51b7a89712e7a8f53fa7c31d064f8c525522a722618e1dc5f4bd1c20e32a712241a7229e8e7f9faa65afb))
(br 98
(k 9 16 0xf12531915d78853bc4fb2fc2dd03190eb53b451a14a5492a3ac3dcd6a553c659b3523e8d8f175857ca44bc45f72d0fb19acb8c8f10a778b345195e3ec8cb2ceb53a366a14b197e8eb32c41ceb53bee5a11b32ceb4083dd2d1b32ceb46abc3c52d9aa322fd32a91f62528cd2cfd1d67dcd5e2a54181f6972fe6aa90f14789abed2ea53ad1c16eeb11b789fd4a548bf51878d3478b353d3d48cbf452c245b9532d4b94d4b4244957d97e4b4b7418cd4ba043b94d3f506335f620de2a512a4b495449968d57cac14af1368973dcaf1f69546c047b8a5578cb25a93cac7b85b9ad014ad1b3f8cb51c8d1a20c424fd8ca5b2b4b89ea6a28e474b1094b5472b246a08a396c6d7e0bf9ac0c26ea528cb74b2b65f92d83c6c0cf4d93a5a5792d8dcade212e52cd49a919242f50cf354b93d235473f080a36424fc14d1b3578abc20e859488907f78a966a5045195e3fa367b1b01fd1fb1a5e5241c46a8d479fcb5f69f22623f4d4c65629dd6184911ee57a04d11ee204a9102891524ae4e12696a557a0ca5841d35272b76395a5c4192e25d5e25d4e25caf11aa7688a725d52eb8c8a914e2055e54d6c549462255f2b20e102afadc6d7f1d)
(br 122
(k 9 14 0x31cbf2361f67f588f13ed4a8f0bf3d93513554cb5f69712e7b8899ee960a594a6af14b63614aaf6587d25298b1c23363589522a58f2d14a96c6df68310711ab920cbf17f0345822d7f03658285fb2911b3526b2d0a7bf6522fe6af18d91911f3509aa36c7211352a441d8e579528db1cb41fca8a3652234a59ac6df69f0c72be9a0b163bc463841c652f4b7e823c83a6a5c4c9415351a20d62af078ae4a14687520e8358b1e5a2e4a92c48694d20e953065aa115220c694b8529a51ef1998968839abc44d65afb8dcac548a327aa69fa8150846d4645afc3f54645a85322fca13c45492b2d58881a36a714b4fc955198e31d358d916a11a2789514b435cfc8b32c9688978a471b9aaa49987b32e7e31e5a14e3fc8d2d8dac51a26b1b20645a8411619c8b65a3607190469eca596e0652d4611a28dfb2903fa0dfb358d84a4a1cd4bf4b133a6cdc4d63628735a5a0d16f152b5c2df13306962e65608554ccc306562574d306964b9532d508a923420d525098252d4a2972b4bbf413541d2d42f78c82c4a925c58942549eeb73346d7e15e63a8425eb21ed3f535024caa4b126a5c88b205624fc95a373154a1429eb622dae07b579ee45cfc4492f5b8982be9b4b12e479af339593f0a754cc6368d27e14f5b116d7998f7286af143419ae8ba58d70b4ab6d74595f4b95935107318da95e31d)
(br 102
(k 9 13 0xa5c756ebf056d2f1d5faa448846a7d4211a9111a9f08cbacc746c754e85099538af132a73c889a56b715e8f09f5b95ecb23a48ceb4f878c8c9ea32465a2eb48a9d1a3ec7723c4648d48a9d2e1164bd6c4b89748d46750d64492e9f0894f8712354625d4e911023f4d146923102a0a4268a24ada32973aaa57e0891a2a72feb71d08531a7c1f6adabcce4fa049b9f629c9f91848afc40d19344cea73d85399d128d50cd49a846522a71d447a052e2654248c2bd074fcb4688af959232bd3f3546a5427c4753ea7289223accb1d7350a775c75a213e951a23452280a9e46232950eb689228f08eb46961228e92b1975a9d2e12280a9c32d077ea7c759164d55f371a240e6a5351d4d5221d665cf4448ba3cd34429a31d25640d97354fc654227c95a268f13ea710a6884692f415351311a8ccdd1e46ca5b454f1d04d1d7374793704d48b44a587919dd69ba7d4f3578840c851124f011a27888da462290cd5f6a5)
(k 9 15 0x215173f1432dd5e4bd2d3316eeb15e4b8b1a5e5653441b2e4e32c94d2c65ce5ee2849712e8f0d125d1e34543370ee2044f95ed150b2c68881345424ba9c48881508af4249c8a7a5955a28375c649ba3689a561b4418b63ae6e812a56249d4327240c64a94285b56f3707b95e6b22d6f13127a6cac20d5e3f87f3454e22daf431d6aea7226e8f35c75a0ca7a6c6696029d5b2db5e871b08f3466eeb2fea1822a0e372b9abc441c47bad620c19aa221133a9ec8b11e29bad0711f2b58cb4272eb4ad63194b883cac9f0c195823d628327dd71920235c9f6089735d63234684f9323a89f46ca42bd1a3aac425d3f9ba324b50991cd5430d063b454212f0d588bf25c2fd0689997235493f35c9711e6ba265c996c10714bafc5c9ae1729795bc4206918f91f0ca68c4c51b2e7228c5cb1e57239a848903233c4a92122447517281948818ea8420cbf83853a34a12fc868c76893d54a0e4622c5397e5b4bac41061ecb6a725de22442457ea90a74692e29d062457eb125623522a11432fe7295ae647354286bc4c95d3495a3e6b8eac141c8994d95a5c122c19488325d631912b12b58a0d8e538b144d4341c1474ba6cad2e0b74328d1b4accb4fc8d2a25665adc48a9c6094e4a9969f0952da569712a9aa56095488e633a9c9722e724a5394f4459974d23e65a57354fa842451d20eb623c9544c4885b4fa9cd70f7358b623cd745a0e9614d93a0c578afa6a56561949509f2d89f2bd2aa115b459ee4ad5e8365c64103195384193f1b83852d17392731d89828cb74b26a2867741e668b252106659ac6dae12e8f0972be9aa12e48e85c9966a25c8b2be9a8395bc54afd))))))
(br 76
(br 90
(br 134
(k 9 15 0x95a172708345ccd030cb95a4eeb22232c5d8f6831ae958bb89a5e7e1764dca52b8388f32c44602bf2863b92750d3e8308d41a55d72d0ee659ae2ed1e2549aa228b2233f12725693aeea22ee234d44899d451111f5b2a288a533f2a34d206938d77ba7f0b2ec1de16535ae17680add0b479115357e8b4b85b9525364f2b2521dc9f93c2c5b8b79992985aee0e041afd2bacac4419764d54d95d4417e834592a3bca447c05d7370af35d2a3dcb735d1622c7b916832ec90b5c478ee5f9065d9216b9ee9a11e9f11e5baec44a0c90b5e7e11683075389134061677044c972b404ee2ed01176b72030b45a3c22e6e1d4859dd3e42d0680afc4066a0e277a89525461623d16d74b8cb1274a93e8f0834fafc5089523d3e3dc38c2506809ddd74b07599c3aede99c24ee16e85a5d164dc22e96759355352948606b71163b97e97958b75d82fcaa9de6b09809090ef0b2dc3ba0e95202bf12a80a6d3e0a965a027f212971533f4cc4a50958a43030835487f4aaedaf23)
(k 9 15 0x1d683aba9393741c758db275dcb47591183b3475a0eaf061222919cc54622bb96b5ca695d1b67a42462c459a4250112b11968136f72ee132323688a023ed2b26c38afe126d0831f6859dd8a4254244495c2420d9b0b5fa5c404cd3b91e1c5015fbae6a9f25a20c52d3762cf52d88899d351b4048d8cd62c4458e021fcd788cb65625a46e62528308eb38a0c9f66c45019aaa43d4cd27e83cb5768083f9361fc9b5dcb5ae4044acee3d4cd41a5cb709ea9a6795a0209a9741afc12e919fc8396b5d522349ba2683b344f5aa41c732dca925e5a2fc4dd7e7512e536be858a6d2d6e8366cac5b89ba6a859344f59a7a9b43d6e25d47aec2353d6ac044d49aa9a6d26a5d96b5d1626b1b1aa4dcfb9f9b45f86acf52d536564b54d2fca17da5c22c8318a979f8975d94d9392d0bb96ca420e7a96d06368593d2532d535f70715b4067a96a9a26e83a0d9b234fc841365fc869a1374797f216689b12e4d66e1d7374a84a66ecd29af536a3d7623c9b2629eafc2dcbe2365f1c57e47d6c75a542de56336161b51e4a52b19b0b0be8b5fcdd3e29b0b085d34db29485af03))
(br 95
(k 9 16 0x4592ed120610b9892265548f706554a2c9768cd44752354a1a688d1436aa13f1b1033dcbf0b0a185a5c689524190327d4f239aa142163626278c747ec6d5235c4d6369f096c8e3aa99084bd2c25cea8e9af3312e4589722e67238691d35c1d48b99a5caf26685a46f71ae09f46a16521ae91bf435d311ed0a35d528d9a87888b46aa63b1b6888fa5c22d43232363692e4a48513635a3646d781bd440d214347123a21695a5c8b90a1ab725a0c321a0aa48188d1c6428691d09f51917210eb94c356f553a92947486922a32063f5a2a71114851d469452431d8590748dfa9f42895c449088e96e8b23aafada2453922418adc2d3e13e54c2c4790268c34ea9714e28d0211d33a84448e241add163f5523dc9722da20a78d9378599c8b12e831274dca781909475ee6b4fc8c8188eb454e5b91d548d14448ea232b47d3e155550ab2d86bae6a1a25b952831ee0f26b22e061fa29e6b238da7deacd16e25653a5ceb205221ee81a1490a068d818642426066b919270fa42c860e1c4475119aa433744a8c42446bde1611a66c2cfb90833c9e564ac7ec2e06974f84f4fd8da7c9125c81a3675b34758eb4bc744ad2eb76881d71b66c8446cf79e890a6b474ad9b1111ba0bf44ad2e29dd641ceb48e3618d217bc7420e91d15467b890d2cfb28b2b4bcb552c52024d883caca6a6b01468973dd07858a1c750946c5353151c9c49cf78e92748e122246d8dcd43dca3919078dc853e22d2b14993c2c2848b9988b3dc22d1a22e1697a58a32bc3aa5c579b64f4d2164589bc2d5f0726613ea393c8e1a12390a1b2b12e25e1aa126e7b91f56d2e236124d52786a7e06d5)
(br 125
(k 7 12 0x11196aa45d92d54a9c08d2fc845d91b099e8888751f5769796a7c4a6168981fcaf2eda32913e1e29f46cd63626aa99692b02a54f358da7c2560e27d8a3165246e6abb90bd426b1b26b094f91b20e898972edeb2d5485dc4c4f637010969279aa354f0963b5441d5e0a750aee4226a95c452154854a5caf12e4d55ebb12e5495e5dc45a22aa2ee9a2ee6b211aa242a7112bb9ac244d54e4ac458ecd)
(br 120
(k 9 15 0x35c9b07741936a926e1dc42e6e89adc57a9cd7a586b94f412569bdc5319a88b4db4418e839591b6b91b53868c1c9b35d1308b54a0c44d8e16d138193568a9d0a236d72270352bf452846d4ad79a96e485354f9134ad4d4c432ca711a1fa5f41b5e3735484247210be5bcfd4e2631b262f715e7bcfd9617c7d2469f9945285b66ea1cfcbe8325daf1d54853c6c196539af358dcc435dfa4dccb85a27290a52366b218183dc6c7ba373116e2366b210da4f4fa2dd1b2912e25cd75d95e14e7f16e8b16e53a5d1a35c4595f532168da964d9ae7752c75a2f515e32d6e4dd073d465cac46ceb53853c8c8da24eb65cd53e26e8f13ecb13d949379a8a7a6f355d82da149acdcf54fa9e06246135ada871d3d82acd576a76391b06594f3513553bd6361dccb16e8385a27291ea2daf51d683d5652a6875906cb4de6b2109ba26b73a89fa4675cdc57b2c4fd233acaaa79a85ba4f4b2569b94f3552c75a2cd2568d8c780895c6c152bb63c4e5a4d41959617d4ea909ea9f230f74344d4e0db4d14b4fe265b4db1e3a10b83a26af15e4fa3c4798e2ed3e9b13e57b2c09badc8d0744d8e24ecd4fa9e42d5)
(k 9 15 0x6a9ea1eef568a7c7ab5c2558e152f56bac41533525431d03aaa3ad17e84d4f768a150306746dae3463aa97a89510a3fa7c42b458a15186a445461a9090784aaa9f1464fa1b016a868a4422507849296887f1a2670c728d56429f09ad05214f98e19cc768c759aa70a718e45cd5a213e659a3356685489b45cfcf70ce4f9af037a83dd094066a28e429f3458ab71133b832aa4b741a1a10d4d51d8997c43489cd56e5494a8366841aa45d906b77a9131dc1f5ea42a0dfa4ac42d2b419769f23a5b8835db448e8fd4047bc74ee3dd06a9628a908d689211ef0b54bd5ae176fd15268b144058e404bb86b54808d5758fd1a2c55d97c8e90d4745dcfda2474bb63b354e33435e964597635e56f514b3acbb53b545d8832ee5614e8f91d89d2c80aa2669435ad1347ccd41cad52c596a5c1ee6a46d2120ea592e5dc35ea0c72acd4f56687592f210af25c8b31c9fc3a5f0d6a8bb0cb2ed2b86a273f11a7e99a15f2b93853656fd5dc1c14e8d1772786bad2a1d64595ed126a207359089f26ad18eb344b6566893544ca6c2e062073512e5da06b790bd480a3a24ea541ceb90b5429c7775893aee0e27e4bcd59a216f72969f92f0320e4b52f290bb5bc85ea25ceb07d4babdab0d9b8d108b2ed8f0d21611b8e977355385db449ac0dae2ed3e40c959064fa5c3387d1b60696aed6ef504a8ef0d27c8ea028db1d4ed5216869a224e951768eb454e06746c740e283838a79aaed8e42d3ecd041aee1a116bb688d15b8d14743d4d181aed4e1d4951064a87194a6aa6cacad88553c74419414a42fcd50a1465f4aaed8e2ec951767a90aa74fbf646a1)))))
(br 148
(br 82
(br 104
(k 8 12 0x135256235160da8b2be16f520652d035ba4eed0b19990b75a4f1d04fa3446a2c19c9f1eed746a5dea0b2a727c4fa84976684ba6c8d92714f1baaa35db23091468eb4b94b25c75c9e3a15ecb27eaebdc27cd72dc6dda18a9f116590cb44cee40d1b0672cbad4e9108f29dd697075a153e48a8419caf16d0b8d90b32dee2369bcd4b1cfd2b75a0d9b192361224fc9d5e4b826d3e27cfe3155f1b7a8b193e3f8c14fd2e59ca157c9c3382850a674f8fe49d5f1b76bec4881fd070b0af859f428a5622d0646d3e6ba35ea0eb2154e95c649586722dd70744ca1a6e95cd59a46d270b729c8f3f88f2dc75a9d22458899dd5f4b1d64687785a4e6f24e4fd2e45a6e3af1)
(k 9 14 0x4bb34ed27e838771ea978cbf47691a04d9e576ed7d8ed335421da66c8c26ccb289423b4cd958ed334a14185ba6cb95d8ed6bad46b8d73b936134a16687d235eaf145c844fd1a2bc5caed424fca125c4ba541de7e838c93f18acd1ae8593641c7441d06fd78878c75d61fad720c76bec7d9e2f58d91910b46cdaf10a185850bee361f62851b0b1f66b87953c6de2f5079236910ce19e36a18c93723620d8b2b78b34468419967550895c6de2fd9a88da969bad42859a62841c6deaf108dcf5ea0cf07669db2326a2ec9728d1b2bc1b5024699d8a76bee429f0a719b374f9ae244d7af83b95d53a458a28c8b1366586d5399c6586d2054e911fa66922608cd3d465bf4a29f35e4618a538abc7d361628d6bbd453936ed0958f94efd0912058a27cbb4acd729c5da56957ec652e09f42a345b85ca6cb7919b44f84aa7e32cd16e13e9b91bb4658779589729e3e32c958cbf54225c28962b70909429b769d44daec5c937478b94da7c484fa284dad75a92b067aecdc11f0b3e889ce49b94e9f0a78db5d1af51134dd1e1374fc654ecd05f4b91b6b91953bf5e303))
(br 90
(k 9 14 0xcd136669d49ca568d2566b89735e26ed12e5d9ae1851a35dda1ea8d11acd20e46dae4852eed95a5425dae26c95a85da1969599c8335d6242c9bccceb0673052e57cac58a0c4bb5d1a1264dbdca68d79190b26e0ea310b26cc2136695889b389429714b46542eb3a820c5caed42ed0d22ecfab11365f89b25e5641899b05ae8d075a0e6ba8c6b8ee973887d589d51625c5792eb1222053579a48d3094241ceb26c7f235628312e23d62bb0e23dca325cd21ee610a326c8b99b051a4fcf758b5d2b0d17e26cee28c9f9169b5b876a2d2e0eecd08b4b94207145a5d7e5352355536ed11e5f9361433f3b871296b145c34ea1161da8b4ba6c2de269b9621366d3aa3d760da2c52a8d0973a84bc44b10ee51936c146860a341ee7e60ac52b0d6bc0c9e8758db35968429213eafc95a0e95668d70b7a5a6c9727e93c1c254ee4197eeb8691b27e8dbd446d8a0e26d0e2f17ac0c3ed1b968616685bc8c336564fdf609bad94637077ac84315e2608308e26d17238a5c268bf30bac8db04c7351723acc23ace252d233ac5c9b4939d7072881fcda3ae0eb960c351a20f2111b83cb4a6919968f166cd44d90b308973ad071d683ae4e20ce7d0eb33ae5430d3a841c6c214e2206f74dc8c26e8f26cbf81898a429528450ae4989c6366d21a959f62fe069721b0711b3ed1e1c5360779ac6d0711b0d5cb05da9f)
(br 98
(k 8 11 0xaf1d425a754baec4b8cd57cac28d6e08175c654e28c2466d3ad22a7788b716e29d228d16e754b85186d2054e915fc0c207193c52223a8113f40ceb46d2246e3a8d538810f140a455ed117e1b5e29681b5077891b40d7e0ce96afd2e912e4ea25afb25abf0a7918cd29e0ef1232788fb96a5d020cf2120e4bcb433a5b2712f3f17e7a92b9f9373c51933c0c3c436afe622fc7729e4619b2183c6c3ed2e1e23d5f72183abd1a9f)
(br 102
(k 7 12 0x1dc8f32ca49039b9964d5d6bf01d70d4d486a07493aadc8d5fa8c468a393e68a35d61e27f036c8c19e6aeb8198e4f5a28d42a9c25aa31192362250da240abc1a576a74ba541fb2b42d2e4de0e1353393f0b5f883c9c48e0efd15583c2d760cad11239a9234abf44669a9fa0e637688eb44339074fa1413f0790a06f52473509583abc4f84d4f58d99c9fbada226a91819070b6368cf2363a9d1aa1)
(br 118
(k 8 14 0x1194ba9c4babc0912ed4e854b82154ec7345f6c10c717f0317f0d3a8c72fc18f1b40e622369f07538b1c4f94f039192e60a366a0fe9f20e9b13e63a063ed034349f4ba35ea09b13651c6d8efb018491baa6cfd91a5a974aae46088b40d7240c68d15353291909f5da6c81adc4595e8d7a84b8973bccd3f3dc60826ccf2330486c1d7624e9abed2e9f1823dc95add2e1826326cb75db444b88f2ec4b93560ade6e5fc0cea08183868c8c4da6e8cc352ebb07bd2cee688bb81a9c40ceabf0f729cbb1b646063adafd2e46e0e1f7454d5829f4291b1770d1ae7b1ae2443daed4f23116578fd5dc1c3d5764b4c641e4e3dd2d8c92b7ea5d2aa1)
(k 9 15 0x1eceb0c1408ea18293d54758e24dcb4969d71958a5c4086bc8d6207d2e646d760a344b8eb578af155765886392f2d3dcea15e8315e9f46a8431cb1869333051b10b98afc85bc44f8c7588cb6089f272c725c5393e9c85bd4657035cc8e6a10d31c8198ea746c8c83831d73239a8c720e81a1abf3a907019ec6a7a29732340a84097339dc4ba2e4611e53a5c4bafe060839187183a848da9d8eb1428c71764bc1c1769735d0799c3447cbb41d2b5882c4b963cac9f46853aec5dac48d107639d54323206958555d91a41c973a8959d58231c5d92f0318e4bcad63194abf422c29cf6a31f63d87da0ca783abc20dee5b93744c95a7e832b94e9713e46433bf54e850f64ba5441e3668a1a8198e41c7b5186b96ed120e1ec6d6ba547d8b79195b4dc7ea560e9f0b73f60ec75d90d26eadc0c4f8f227cc79686b91941df66326e7ebb20640da24f98eb74b9d44595e81833946a72bc40cfb46d4e6d9f89f0cea728c8b9188d9ae8b12aa321aaf1e21399fa9df6c783a354217e4752e20e9fc75428112d4ba544f98e5f8214be3dc345d98e6d509d420ebf4593963891c0cc7538639b491c0d3e2470313e8b11b272fb83b1d4209b22cb790c7429d2b8199c5f9f69f4ba35722331d1420eb033dd2e1ee973fc344b841c64bf8698efd08b5088b5f88b1427b81845a064dafc4d96ea168883bc47da858e7d25a9f87325c998cb20dee853b85bc8d0725d1616e23c9b4bcac4bb5e0625c86906a72848392ed7638838c77da471b27e91bdd030d77ba5da28d25631d066b97631c96942bb83863cac8335cbb3d92b35d0d13f95a32fd17607b91c35af2d4ba5562f5))))))
(br 58
(br 166
(br 82
(k 8 12 0x4acac7dc24a59397ba6625e068081dd2f2b41dfa346132321220c957e881bf5425a9097dc7c2d4f10974abed9a4acd72d44f92efb76c84484a92541dc8f7888f4b875a2cf741b459a1532b0fb2f92a49c7b916773ed072112e19e4e196837bb45da10632c83548974acac549964ac0dfb1903ea6de252c8cbac106818cc9c9390b3f52740bc5214f89fb5c1f4c5a0a6c6b93641c649593f4adae4ad3f4dbc55222c3048f75a842a4c527e93a6e463ae32971379f83bcdc8345bc5a31d)
(k 9 18 0x95a5cbb2428cc0c868f53b58eb911e112f16591d4d57e2fc2fdee4652181a3420e1697629823044ad3741de24852d7db141ab074ba55764e486a0f270f55d98efb1d6bf18af15ca7c4d48cc0d7e4a817f1d4494923e8ccd45f9f72146a7c956288ca547dbd47dbb5823b4f541c6a9da9f1dac73c4435aa76afd72a30957e847d8e40cd4868bb6892d63c75ea0c14fadc49cee4aa8c46656688fb4ae4227f2b2fe1a9716e435211e57f0321212efb9089b213378687d91e950ced120e9f8caedda3ad031d70d02264e55113035f84dcfc9bc0d6ea312a818bf9084d99e1a9723a8692d8f923838a4cb656c76aa842dcd741d16116b75d9d60f6ed7b8289dd070ee93903338611456ecb196638f55bb44d705067ed528c651a0ed47516345ee2430b22e0e31656770c52891da0a0c7a92176b5c7aa023b51d2891da0a6c1de3e3b4f56b88b8387aa871d4d826c956ac1c418f54d9af1d95cb475842ceb4ae6ec53b8f742c6abac1eaed3567f2b418486d69fb5495bb5363d4ed6bc652e4346ac646ac745b90d1d71d15b8eb1daa5523a1366bbb48ea1ad527ef59186ac1c7eb5c6aa6ccb8c99c41dda4ac8ca0f3f31daa18f2b7acb5420a58d799cac3dd973f8ebd4c525a13641c1e422069fb2e324ac7aa6c3de7ecb8eb55e21fa3461a3350335045b45ea4652d3dd8b1d25a4ae42868a14b47bc666a48d194b5eaed5faa45c6320f134c644da33099a849e565067f19549371da6ac7c5c4a96ac66064d44f84ba2c4197e9f2a49aed0979581c5368b2a495a4e83a7eb641d72d5908458bb4d86ba6d521ae959dd2e232eb48d3e711365f9336bab64181c5375b2e5ab210ce848759dc4793e4bcfc75a66676aa861ab5))
(br 184
(br 142
(k 9 13 0x22da2a50eb22e7e52c629db3f7baa41da7aaa4ee20c8494ad10777baa58a2947baa5ae10949da2a527e7ba42768f76293f7aaa5363150d1ee9588335c85907ada6e7ea913f5496252c3bbac9caab2752b4632971d658e4e435ee1aa7aaa47eb467e15b4db1c49cf79aa421829768a9446cf75489f9eea94b8bb46cf74fbb44b9822ec89a5e7e41cd78d9eef5918759dcf727e7b89fa5daa3ddeaa914a183452964e75b441e53f0359cc83aeddac19390b7ba7e6ea108d9ef2325c58889a6c65a6e774d5525ccfdea28a2835b44d361ef3f65aa5aa32d9a172b726c4d51b6b9359b8a2aab273f49b9eb3595a7c25cf74d89fd14117432691b7acd5aea925649cd7ad8b725e26106478ee8b3ae6ed152bc42e4b10eb338eb7ba861a26ab7048c8deec50fd8d9ee1ef0b4b9d6a11e28d9ee3564eb94f8912c44ba85a216e93a0e75a8c3164e12eed3166667097a59d63b44dccacd99a2c5059a41deb1b1ea6293346c4c646fd9abdd52bf)
(k 9 13 0x44cfb9085fc8454bd5aa3ecbf26ef10fb688fb9081ee59418f74bb4632a59ab3412a972864640c3d5361970327d433516595a071907ab5e6af15284d8836892b2855541d2a970a9345060b6d140d2f190cb8198ef126a23283a2c976889781afd62fd232508bf03396eeb25e6e8ca8450899c1e4228672b56a84181c613554a943232fc7a83fbac974ac6426d0725cee2325fa5c91a6d16b558c3460907344529529b048c4d2ea124648d52bf7e89b1723888f8c19ba3ccb2565b66238a6e06b5848d726c52952fb0a2bf26e47d134dc83a2891c4c5d9f73726e89a36f59aa843eeb69b8a5c7c81cdc4fbeedab59082165da5e6e27c972ee467ba8441c4b93f23388f750ad61a2832b4fc4dc7dcfe4268db4418bb49c6aa5d2a28446d3f107272da95a3550f7508a15ac341c56a2ed42236284bf0f6837bc8c285ae7d8b71ed073f548951eea10e2b527e56d0b44deea94bcd632ed))
(br 175
(br 142
(k 8 13 0x5ca3c9b35de2a51723dd62112839d627eed3ba8c4fcf77a8ed3ba5d430d27e5d827eb7305da972b2a0923305dabb508a125d622841dcfe35d16f1136227211d737a993352cee26ceb4ae4e9752b44588f14d91f41d2b1234da0e95b5483ab66b982f550b1c45931505ee2dced1fc68c643de7e3de46d74692341cbb09fbd62665bdceb13f769ea7b82fcfd46d720e2b6d591b1d4232c9b27e68996b7136c727e4fdea1373f1464dbdc8b52b5de2142449a33f41c3b5432b21645a0e3d445b462627eed3165677116465ee0f589d2c1ed8b2b96a0c8593f1eb2d958ed29516d7116525193c67e435494853f7b8b6b549fa42c527e89bd65a9b4b8418634dbdceb23691890b15d6232c53f662a313333921525ee56d4b3aea64b6569720e4b865668d176a2d7ea9)
(br 118
(k 8 12 0x18e86ae45d8f78692148e06b50bf5c844d172120e10ad791c356a40cc760a8c8c9068d8d72fd163ecb59f8c711651afc2d4a390a5ad79190d18f2d83aa4909a2236d1485f6504a908b479134dc856aa50b71a254b5dee2dc608ce8f8180bea96bc8c4b55249e1b073054626c68a0c8c8b728e42d70d1839828f5da8490890ad61a20e418a95fa2c838c76baec68863b5e4286a6e4617e2ee6f210bf459394dc7e0617c7735c464a52d5ae8b103a3a6c5191681890a85a2bb8990308b4d8ee5fc8417e8cd1cd74e552545214e56b0d858549425ac347e8b584a1a4fd278cd54425425a8b5478a8a1323226c15190d465095bcd44a98241d425a82de7e7ac4d0754cb65697)
(k 9 14 0x4ad3112e12f2b5498f2d7a844e5a78cfd031232fd52176469164bc8da3657e9192c2839d72d03fcb65609596a5eaa23484a6696a5daf2326e2d6562d64e16a254f54bcac28e974ac1c25d2aeb9687acac4b52e42d5b93d5431c9796b5e475986ac41433990868c649ba267dc84f56684bbd4a931c838cd2d657219686898ea1256b2aa46598e8184bc65a255468bd46392e9595ac48196595a95fb41121819a244c4a953190b14797e63c6dea25cc71139fa46a9152c51232333f54ad65a17ea313990aa46883dd063ad2ed18c8418ee971d67da3e42a566889a5c89942c13c4177135083ba5d2a0c73dac463a8444d2ed1418a165c8c10aa98dafdfa09140435e46d146aa45f96e2ddee5198e424f54ba8425ce23ae02b509b11e6b9ed6a44c5aa335b4b86395b4bd540b746d460663cac4d9464bb5e4623c47ad5d6b186cd48c85ac84a9668a3c856d152cd7a8971722ed2b210bb4ad6e12a8ccad2ea91075484ac1d42c796828d7eb91224195925a9b4baa42aa9b9fa5a3ae721c501acad4639d64b8819dcc7289191466392f2db293f49c93833a5ceb95ce475a2625d2b2daca861ad5)))
(k 9 15 0x8cbd49684bcae32fd43418e41d532d7a9033c52d7e8bf4dc839d72d86d644859a4648399b217a88da4f5912e951199faa446d133c5524fcacc1d42c712e51e0e2e4a175c865a106a925a31e0e2551975a8441e423ae5a202893ad2dacad4bf86b543ee92485311f65ace47dd26da2fcfb4ce8a4865a4348689741da319aa9094352d1a31925b211219685292e8341e32811a28198e232d140d0d14a5ac84d37da38a2a1a4de42b52fc6389731e42fb18263952546432d25aaa8a12a5065d4aaa0d4a23c2a4d15ba0d2e46e0f19a990924e5f8a19bc349392a2e495638545eb0754cb6b2ed0fb3c5525a8a9368b51e268b352e334b5759823c4fd528c53d4cd0bf54982fd0b5449d70d0b5988d12851244d2e284b560bb6b2254b93043044658a60add3e13ec5305468d0bf4584c5db034353640d2e06d76cc4973acc14fad468847907192d642485e27ea94d22d2f10a97699a8918a7e8909ea84a848c9eaa9768899f7213c59a970f166bac7e9dac1242789faa54084b8c196bd45a9d70d02edeb134b8cb78885a5d7efd58cd424d76518d1478a5304f7216bb4f90b24ed11ea6aaa52e20e609075d9d69f0f53560e60b1c5096208362cac898e24ad07909137aa6d529796860a0429583354349fa72083b4adb3f988d725d62a904793f07305769393f29693a7f2b4b8a525dd6d18c87a8f5acaa45c942588b4bd5533f0d554a2435552973ac2044dc85354f85152e9b13fa2a6ad75489b26e4b9af532269b9dd2768a95e218b1b12e83c9ceb12e989d7351e2319fa4b94b46e62315d64c496c1c9391696a5ceb95aa475c3441e3645893cad2e75b457f1d))))
(br 166
(br 40
(br 82
(k 9 13 0x57cfc8cd2c25d72658b91731d78857b2e32fd23a32e32eb04dbc63a4dc831063cb2e33270a1a6ef18e83bb2c83a6e6b87b9fa8165a0e323f4b51964b8cb2dc9399d071922220e3226e3af195aa44b8b56b9362d5960b776865abd9b193c5060dafb18a29c51b2d1a235424ac7ba6de31d0a732e32466561769b0fea732e46d514242495abd063ad4e28c57c6596cd4f91f233070838c8d578a3c4b9e217c830fa78c05aa4adda9b041c65dad723291b2d1721111095bb5366b8d765c856a1366b9970b050a7d96fd1370905f4d89f658c5539af2191931445217888f0c52ee3e25e566b97c409ae4787723d8b371ea1d6912ed9aa710223ca7122c546b2e330312b35c57bec204ce6b857c9c65bdd0719769237a86726e539969f0f72bc8b236323ee128366857c2d2708d4583e8da9b31466a352f2311a2b6971072b32e4e1067d1524b8fe4599a8d75c643acfe4b8eb26cce1d7374ad5e11f37266d745bc63ad1)
(k 9 13 0x2bd4221a8ca85da3c43c63ac74345f9ae5786bc75194358e81a842972b1973f7886768aa51af515213f5497ccd4b8a95f87d9f47884ba045c9b65b2b40cd112e0db2b7884d2565d5faa6222972d1e33f0a4972531b65b2712e518fb578bf48e3a196a30a365cfc95996af66c8495c0c09fbad9b1d53b451ac52065492b32e42216d74ac5dc0c2ed430d026ce3518685da6cbf35e42a97682352e5d9376bc345d88d6baa495a42818bf6689b85d9b4a95ccae5a1275cd2c93cde1a9f88ad44754e4644ba06489190af958fb2146a7d8a47425d1a0fa2670146a5c99a2d7f0d5c8eb0af8cc9c5789b45c8422d3e90c0c3384fceea32a9170d07d98c7dcfcfa4644ae0f214351ac750826d1622d97210cb909430d093afc9b908a186a7d6a25c22d42142cd41954419233ad4e4fc9fcb53632c8ea9c7aa0e95a0c909678ea6de26d0b93b9961b53644ad44e458e47518686594ecd9083c4af4fb2c3ad3ea72564852b7598e29d0b51e7e838ca3552d5))
(br 49
(br 82
(k 8 14 0xa593349ceb68c740d22ecd7a0c7c19703a0cae4288ad45c9068381dc9742c83405ab2b10222c9f6ac1e424ac95b36224843ae6ea1b449388f1de961168f35cde35c974dcae3af1109445274f927688bb25c939764bbb45d8ce75a02cd90bec20cd79b881658335231109a81143196eb34a7e6a1469f2ed070cd579eecb35c66866a0e3e47d96eb1763b53efb908d53344192e1427d356961063cb2e7e4dc8332e4e20ccb75a7c9b996112f12445ba0506a915e4ddd615c832be4e354fd19b2719aeb4ba56563acf724e142cb2568375c741f6672be4e7bbb4234b22349724e95a0cd2cd6889fa4ecb35c5393e102fd6b84bb15231f0796587735cde2552f2b050a7cfa27cbb2458a2ec9f6acde0719)
(k 9 15 0xcd04752b4baa5124ab144a84a9b44aa5ceb4fad4095cb495c652e956684a9a2832fd8a07d6ba2c86a5c86a6c308cd4b81ee572d5d92d6ba54368eb3e83694c758bea33352a9f5a9a4548af31d4208344a84f566841c64fb15ecd1763350d4ba852a2bc81a9c26c837897ea925a47cfb9085d8c86d4b4cd88a3a9762a042a44de1a8ca85ea12d4657ea90f67aa859a0a941c648c8bb90bec1b61a9087b25e3212f192570796a852a13e7913735d16a10f6950a9418a96ba244d52124303509521c44b9852a5d1362062fe1a974489f25c4b52e714a9a56aed0b9344a15f9e22bc485115fa32a91114669640d967da9d9a03fcae32fd111959f620c9f8cb352a1032254254c6431de21ae65a56f15488b14eaf2b66bb1d431d7a84acfb4ba7c90a06a32667ba06a70cd959210979690778caccb4fabd8a47d091d6938d7819520e2970cd30bacc14fc642e4e235d830d044c2cfb4190b3ed3e95c848695208f30a543ad7ea94187d91e4d9b4959f61c57e970ee4357eeb4f92b4cc99c35af115aa34538fb14e38c652a1771923290a7c27e33036292123a8fcac5184061a4fa352ebf1014b884c7d3efb5c91d23a2563f2b0951c481418cd2051b192322365626e3af1548890449d72731e3a8ca42464579173786833a8cc72bc8b409f486a4296857a7e329524e19d4e2572110190a1b3313f278384f9346b7592d2025544a35422571908b2ee33031065d820cf636adc46a5e57210e21ec979088350c3411a714b838c34da435190a186a331f75a7d6ad5))
(k 9 16 0x54b344a89754b146bad40af7d8474ba559a2fcd12558a1dc5da2c5d9ae955a9a45486ba85ea17ea91eaa1668485195792112d34c6576fb0d75487126d191372d34a5c489766ba852a2846908b86a064a953391f683aec4852a1766f54b5d6aed0832849115263a1a891e4aa2852a40cc70f25aa3cfa1e2a9152b53690331c50a5486a3aa912a474bb54d045490d2a56a2d420de2a93685c90757cac286467dc052a21378c7254a92842852a2573f2ed53411e23c522508bf3c4b521aa1ac914f621a912e42ed2e4dad47da5a0579c59abb8ca54d2d50a93457e7885f9722dd9640d4e9120c63cae46232bf152cb20663a9d554e52b6686ba0323107190a1419aefd2224192b80b352a08b68a0c5c8d1548c750cac54942d70c750863a7ea114b4ce5632e7ef1548998c79f916a968c75ea15f2b40488a570311d53b458a12149e230d2423061b3909730499c461a81b5d6a09fc8d5586a442a6322861a1a643390975c94622cc75084aa172112b194355e4fd532b24286c05aa8d01f536972025c996b79192b41de24accb0ed33656838c829d76808bb839af2320231576fb0fb90a2225c769aa5099b278ccad2a2034111d80a3488ad43e8d73ac93cae220cd41c45231920e4d83b93641a5e5627f1d4adaef15483f54e9135c244bb53890cacbb4d9ae971ae488a70c52ccacbb244d74bc64465aeb5136232a7488a75d897959aef181848d210eb50cd31966909444da83233390cd908cd24eed8c846506cd88cac8f87bc65dad706da08eb25c8b3351a0fa46c9c46bae3226cb71d7195084dcfc5ba2caf78c75a2a5)))
(br 49
(br 175
(br 106
(k 8 14 0x8d28c46a5c4d834cad2eb52564053623c4f50283106cb8c89b78a9419a8f2fcce3ad0725d06a111651866c655e177194b8bb0af41866a5d771915e3352e80a86429505dc1e5a2d45096e25a834bcacbb90822636a72367592d9fa0c76a5b2b1dabb8c8958eb4ae3297019d4f3f44a0e2ddd61952ea1048abcb76588953bc63aa917e1e25f99c4daee42272672ee330323a4743d51b191f68c92d5d8973c63a9b54841c64adc750125c969f70750b1c958b9255061732b4884b8eb41aa63210a4051a975f88ca9c4584598e839fa242fe668589120c6795a5c9f90b93c1c47a5a338af25d06eb5087592e4dd2b56ccb9c99c4b8973ad42834056b0d)
(k 9 16 0xa13f42861a7ea5490a322a65ac5095518bf5487aa0cbb50b3454a423458a4652112a90cb59a232957e89999b211a24658e8335c57cadea284c112e35d827897efd0a7256975c8d7112465066ba05522368ca0cd718e519ae8950bd45195e1194bb454ec5121548af078a24f58d87b8ca9e7e44d2b4b8a975b34868f1306561c5063ac84a5cc1808a920260c35aeb59aa340c79fa0ea115250a15ea2a4a19352a90aa1668bf1192e9a29762835cca42aa45794e32d52cd18e5392e0bf28cc4d114e29d964cdaef1548a71ee5798f5b18ed750bd48db151b1d044d1f3ed065dc848c8832ee433d668338fb3e88db69039ec85ea40c4a95278cadfa09146c64898f18da32f50913c457a3646d137b88f75b463211b8c9f675a0cbb90b34fd9a84d9aef11224c446d04a0caca226a4bdc419cb741d050216e7726c9f88b26e664fe56d778aa4938977592712e4dd2747bae3211e4d94e6735de2d18ea9429cd14a8bf12d7a92a975c8c726afb2fc53895419197dcfc7d9275fc1c42d2b469194aa5d526084299c7b9ae8b095ada5c2bd1e538b715e8f236a77a854a9d12254a71766b96b95bd52f3f0bb968f5549a286c1c7a91a42b054247493a0649d03338b75dc8412ea9958bb35c429f44dd06659ae672a64249d1b12242c98c6d0642daef768c643463290bed4a25b3f12f3113f8caa425e82609770311e54865a6e7d99e720ce8f2dc2dd0633a5e5620c9b5d89fa668f25a9527ea96bc845b91e1ae33d6d2e2428312f2b35e7e12f2b60c356aed))
(br 82
(k 8 15 0x26b213d493bb424f2b4f865c9ceb68c74808504c195bb6121764f9069bcf4cd8891f11b9e8837688366cac76893cf4cd3b6564048365d2c4cd039e9db3790ad44fa06549110f25927a669db211da7ea563b6423b4cd44aa50623ca725419695c743de3a66cd55283488ed1eafd08e84d9e9da7ecfd355488dbb6428340866c6c49dda8e9fb2b0428f29f9e88346dda20f3d66c849e9fa11e53b366b0350841875a5c8da0e6acd24e25c93a0dd71d106959ee0b6838dbb5a31915d6a8f71f5197a895c8411c9720e573566820e56a1cd5fa26c24f5b95a7c958974d9334acb2cfdaea913775b463af11356a92146dea2421e480a2491284f58da7cd19e820e5668c644f95321768972a4939274252ed117675a0254c859afb)
(k 9 15 0x6092af53f4c512e2a5f64857ecd097135a5bad6a1ee999a22d4bf81817d523ebc50225c7da325a9e29f2ecf58a2d46296b3d1d6789f7451e25a8a97d91914ef112b38ad52e2543892ab575cd59b110f154897628a91524fd4220e31e7ea13ebd450d420aa42d0ca95fb3425d52266759eea95fb15031d10395945938858e8852545b9032273f54bd6422541450a4a92ea91134ac852552e12b20d9af52144ba567e2560ea18c85063a908858caa40f742c76b649e0ea15f826aa966883aeca94ac640da3d45541cfd52284a94ac85f60711461a8c89e9f671908339af3320d135b0f50a9419c6320898ca6e7d99c511aea990cfc44881a6c9527c5d3885dc0ca3310979592b3ed3ec15abb429de21c4fb4a8a325440d193c5129f628a30da42a5c3b52e4d53efb5c91d0aa8e9da1c59a8311b888cd8cbec908225965d9e89b29c46c53d2eb67584f8835bb2ca79fa263af1548971124d977031d610680a252f0d2565d906a907d1b6624b89ea1ab975a7d6a4d453a562729ab1d0627a9ab353f1912e1f49b9744193f41838419add613f3f768973ac4667b0766c844ac5fd2cadc6485a56224a7adcdd2e217274ce0e107190d644cddd70d23627d0d7b94b6393724e99cac7b94e49d2117f3326d6d2e1ec57044cef4b54a245498ea79f839a172746e0e27c41aa426f2b54a24418b7a5a6e6b75c7542d5)))
(br 106
(k 8 14 0x4051a404832ecfa9b0ed3363219b19658ed11a591763c602419f536a50478ee5fa149b338af41a845f8bf20207fa89dd22975c8a30774b9366712f015a833a5c4fd2e7b9dc20d2e5fa2d430d0a0add162dd362dd0d51826e42788818ca9422e425453986a84ce16e9b0811b536975d85253922d430d48c0c90a1a232cb3ee7e12d9cc649f896c6cee14a8d334f59cc849cc350612d48ea30d488a322c8314241abc26cce4652d41a5e562333d0838cbb429de32d5d81dc3dcfd4ea115e4d8378f73f53bc44aed629c8326e7e20c9b52a5e3aa90869228edac107198d9197dcfc78aec4b51d25abb40a6d524351d25c4ae5b0725a5561a29e3b2324225a838ca1a1528329c9b8ecfd42c7)
(k 9 15 0x2a45aa5acd3145490afd29290921368a140890a858e285a2f50638eea118e25cb2c8da28332c8f1164887b916d141afd0a08d958a91ddaf0d5a8a91ae6898e7d0fd689524ae1a851a2549196390315ea934486b1e564650d4b5ae8d7aac48c9034adfa1a31923210283909191761dc3bbed0721a2b346ba3212e578ff2168bd44ae321ae65c6606fda0a942a50a21a68853a358ea12a59a15e4ad3f4ba846898eb1152508c72a5628504bac429e7ea163897285a214e7f13f8589fa9cbf8d84b20c6b9599c3f93f7b9310ef3f57b2c5f87f27ef731cbe2bd427b54a35ea05f26e7e972fc27e973351ad16284ba6c8d1aef109fb5c26cd707765abe7e838c8b935c9b4b89b25626e7ed778aa41fc8b46893a32af5086f1dc75a3c20dd64d99d2e26c52d16d778b454b1d066a44b105ba448b869a2a10975894209791ae58e2860612eb1688a166d54ca18eb10d14b85bb4576a11264b8bb50b34162978187ba5da212eb16392b25668891d9441abe7e6754a35ea1f6c104b97e7717e8b8688d9f6a7638fb2fc8dc1c6bc8c48dee8da9c7b91945a5da2b1176177218183de1628e564d9dc5f951566568b8686ba349b68a84378a1242fb9f91b3f60e050cfe7a4e54990c7435d4222d7f4529234672f591aa50a12f2312e4e4ce4e5065d9af1923a8c8b728c971f64ba6e42a904252195895c85369791c0c0a13392f2b2467da368335e4209b4bc8e3a0ce972bc57c9c44cb7272a5d0ccb41845a15aef72731b8cb454a0b7a0977030c148cee5d822667529769b2fc44d12d7548658a54791b33cac47936bb27e44eae9cb5d172104ccee4599e5628c9b246909dc8b6bc356aed)))))))))))
(br 123
(br 142
(br 94
(br 95
(k 9 15 0x86a6c3583ac7cf635d16152895588b4dd34464f6225560718cd1c9ea4a8687b1c6336b4dcfc3c47e1e27b37851cfc811e335af901067448459bcf711a98818bd6c338a59c48c9ed261ac7b22d321ec674dacc21a6ac9c54e22c51553c61a496233f3d8868a735e222acd5809ec80a226744858a146690a9b09f4988527e2327137436aaa91aa40b160f3b0a9a98a9808891fa9324a4591142a6c929169959819a8d20440916a9a4c044286745ac457c40b150a28f5554c843f50a2a64249c4698a7ea14a9a9d060f1b03fc6c4453e67448d53c47896288cdc4948ccfc2c6973729daca497214d1192a6e354b93c481ada8d2e1e299214434f1a3a9625e6e53085788b13c66a1e49ba162226e974099ca4833a253e22d324dd271b598aac84b114790962930b124c2e52e9b10aa3a3a049fa6f1183c2c83a1641cde18b092142a61a2a60e6f4d642032c1d0d46d7d2712f0b1099b88d86cd5624d449ed20b24266b3746c342a49729d8b0724a2a4ab0b1338a69728e6f0b40840955a3aa492c9c4693222c9740b1493a3e2349928e6f35808aaa148684fa9e8a92c9c92c2c86a02928ab46eb68fcd622eb28a93a326289bd26165142ae6f358491923262c1c9ba7f0b24afd23218b53838a351e1681a08a2c1d2724a1175fa2c2c329568da6f3526e22d562150b5ccfc458b97ed4d6229c85cdc4289f548858c93785aacb924e85b544292e939458cd4e22213370a329d0a5488514ec5408755c885136976ac1e420ab46b34971211023dd4eaaa91163992e1175354b14409723289912e816287f6ac9c2ad1a4cbf41cc659b8a5a04890eaa9558896acd60323)
(k 9 16 0x29c57a24c109b94a6f0b116948c19b8c163c4c5384fb1475a9e6e1494fa6c18a9f83a9c1d5354fb5e362261dca09650aa7060c1e920b28553a269b638851ae83aa48398aa720e41d8a9f10a9b5cc8c3554e31566202656b93629cb318b07758b91d4629ae5995f4d9962610d206b6a735c304ea081adcbd0ab30a786a6c444b13293f4a5371175340c4cada7e2728556e1a4fe5227cc52ce6f0b8c8d72cc37a9c899ae2429fc4c28ccb494d85f599255387ec7ce74514e5998a314e6146c50feb332cdc9e8549fa62c1d1614d0785832a04a51028527e97a3e8d4dae43160e3151141d01538a74db56469714a214a548cee4051129488a03233ad8a294528852952eb9226260fd42cca9710aa51521be262a49f3882a6473580a25ae1e41fa8ca9426b152e812aaa09fa226a0a5ceb1113b93f236282c8e35b305130e233c8e32851119f9d64f519918cd3ac979a842c8ceb25d8a8d0d5294554e2859a8288e2858ca254e123429233ca5c2154a3f488902c54bcbc25e854b888c9501448652254a7f0fe4b93718a3051192a7b232471942a7d6626b0b03aa7eb6a7c6c46cfe0b38dd24c7a7a7f1309f98f3b3dc7c25e021663d9fc9789cb45492f428ce8593f89c643f93e166639fc25d6663cbc42a7eb613e852a5ae1bc3d9fe261ec5346460bf480a27494d63f234daac1de464b94a09aa35574f09ac467b5b14b1946c27f458cc8c5489187b9fa14a58cc4d4e25f1925e8dc3420294cbd0b4b90b9f90152d3c294de9186f14c3f92e7b9fc4d3626c8b12e4d90b4c9943c9320792652f5b1333732cd419cf24c936a524685a2612f1926c4bc2cbe45c93246673f91b26f0b4fa1566f1))
(br 99
(k 8 14 0x59aacb915620ea769ac4465668391941e46a10918ab60c4cee14260c4e32246a130536464d313941c8e0e8d040bc552589131fa89cfcc12768993b9b9a707508d3226f11e2b9089a6da6c118259a0e44cb341d02a11e23f50750ac50a2966b972f114eb116e4d90620c671bd4e9fa848dbf4548b70ce5bdc5424648c8c22de9678d6c19cd655aa5131315f9b9a70746bd4548549724ed4e4dc8d1a29cb31124d9231d566a9136c1558a748c4ed4eb10854db05a6ed09978913469522027b5582ea444d5e2990899aa354e3c444cfe4d83f97632ab03aa4556a95988d2273f2264654e4dc8c57accaf8a99ba3291c1d42cd1563c44d52355a6c8984d9b50753b4d3234c8883fa262627f13789110872fc4c3ac1da69b549010a92de7f1313689c8c26c9babf1b4ed5248d6e69c1d42d5)
(br 89
(br 82
(k 8 12 0x2bccb370b12467f2913e57a0457e8a9482149f409735f2664617c4d6169f26aaf9ba8423285232915387ea143baa424632a79782462f4b1122233746523350a94064626b69446267b040cd59a1233526d526727a10491a2685a0490946aa15251206822448112240cfd178ca14feab0be5b91926a4dc0646113178d8215567f29619c7b9fc64afa7e9b09b9f94b3fade26106af27c5793f1b0c694a2e135564f99c53d3227c7f8bade16f1)
(k 9 16 0x838ab85c8c28652558c125eb10a7a7a861b191324088bc9542464498ab1431b3bc2d62bf2722c66a2fc35ebe5f998b126ca91fe262fd4f2730d297170975895b4ccfe16f104bac63227e4fc8d424fd1903fac662899139fc8d56504ab11b9aa46a122e4d556b15fbf420443632b14b8afac57e50486c648da4a7f2fc1371342e82c111348cfe42c2225919d17235faa5564a444e321c4a991aac48d0e43481af97c21e472f1563f6362829faac564c73785a7c868ab918772ae16bf5083f90b4faacb9085cdd0d4b84dd4f859213d6267f55883a057ea90cb4b92325255cfc9e0e652dea4daa48516e4d9196593785a5cbe3f47ec6c4652352e6a41e7e214acd2e6f0b4f842c35231374b90b0b5fa84eaed0525359ba1a5d204a4a6a869d52e53c9f089a14653fa05e21d48729c53cbc4da7c0ba3f21689a466732cca26cea48cf12228ba1b194288c974759a9fd564d40a633c2c9b22eb73290a2ae6a8104da4a6e38a02755f82aa9acdd0d3aa5c3288b937254d50226aaac6c80c34eabf0aa204ca1fc8b9224dafceaab5493d1dc9aabc4d4cebf09b42a7c227352290b524ca26e9199cbf2364de169f42bb542cd09f40891a642441faa4659ccea19533372264fe3241e46232afa992f41ccb9ba0405bd2c9b2d40ae52e09aa44a99b8912a6367514923684a0e88cdcca9926641e4641e1641caa935adc06a61358599c75c1e6e2a442a64adc5e36815f8851214b9528909f448971fcbf549d4406364064622e5919c33d3c4bd7e2626d7e46c85a5ccd2153e8125e4452310191cbd2e48c4953748d1ba0a153e09e42cce19516a90a2409254de22855fa6556c5))
(br 84
(br 134
(k 7 12 0xd321646afca14667e83a1452542909d45f942137157555fa04ca26e55602bf3ab344fc854094b4fceb4684feb3370d34deb3393a81d68d9b93fa4afd195885392e9fa0e75a8475a0ebf1553a86f46b4e4209ec85024bd6c1d6674d2b22c481564fa29d1335c898da4bb2d1b3f78bd4658eb20f4920eaf957590af75c854241c27e4fd6dd6a713b88a429b11f4b93747dd60eb3f8389b90a85a6d5)
(br 139
(k 7 12 0xc518aab354b929c8c8a55c84492ec5295561ea7b2ac528bed36a8b725c2b27f4192e5bcfcd514b27ef53fa95e3130b93552e1dd1f18a6a8651dc8952abd5614a10248a955eab8cb2c262f17a8ab46d8a46dfabf)
(br 159
(k 9 14 0x12ecb17e294c58f865a94c58cc44314eb5f9a7071164651a20c539063a9bc20c7537bd54232d2f1314a629161bd961ea8b14257d2ecb89862bae0e334a50675f8838cb14418289dd7e20e3232d1a20cb2ce542f58585291a7f0c520e162bf1342d96970a09d4f50ea4cb1616bf32cdc2151a17e75768d30532dda691a3442d1a217393aa85217a8811073ab4d8a2268d1075b9aed352ae42fe4617e853346b99635ccb9ba9424b235f8870ba9f0ee6594a598f88f9065fccc5f907239bb162229444cdc225da668a362afc1d59a6294acb858328ee8d0f64b87f44bb40eacb4bb343f87526d2ec509e379373fa9626ab048e6e8323e9b0fecb0cb9bc2c2247725a9b32cff1355885a0d1312e45c1c1de2620c8b83ae41d46d89a0e9b13626e2683a9da610737061448f53d85b9d4bf1326e20c7b1d63d9367569c1d42d510b4d93b6b8b735c1b50baea6e26136671eccb15946adc3d9962356e4f14e4d88d11a6f25d967f15f258cb3b865d651a5f029a1c9720cb7898534d8bf99cb75f89b25d970b7a8a7276cb04b8ef3165c2c1b54e2e2a721cab3788729c9da46afa6cbe2aca7083428ea20cda57cca9b3fc4daaf1)
(k 9 15 0x3157f110bf6294b011424b86f91c4c89a1642c20e1689ad90b44e629188332d4a2fd0175cdc48d42334c519b110650e2329d662fd5fc6c14e4dc4453c4da644d42d517e6595b1970b6a880b5d4af123691a020ca40646bf7e9318986b9968d26ea0bb4c535432dab1140423448a2296a82d53f8c557c4d1235c3548d1d6aacb08fa46979dcea9b4b91f11a2bb016291166afdd62bd1f15e35c4c8f8175166f44b5c122af418a9abd12132af2032f3bb2c3392e19cee194fe9b52aac2ac3f95723898f10ff230eb9b97227c4dd39afa84468ea4cafe37077a844d560f5a65f9d44dda620e815f9372471355d044c9028889729e3f95eab8991b83cb58a26cb923419d2f6b913a08449bc7f2be6eab1ae35d722e536d314f1de260ee44c05136b9134dbc54a48c91cdc3b8a7bc5370b136136f19887f91c4c214a489fa09d54253c459372f69c1dab21))))
(br 79
(k 8 14 0x12346c6698a4ed4b110f58583090aab6290b1eb3b528a58d9234ed1b53cdc40676355d71f1821faa1232813c54ad70ab858ab888ab3c480b5532216890f53c616970cd40a36559ab2350899204970ab85842aae228962afc8482664626e36d50d52ae468588513331262898db157e3d4789a6a56b852a34c517e8b1a6468bf62aac4c5aa3c47aa34d352923294892fd8b3b0bf62c6e6e2342dc28a349b91a942856e4db544590a42d2e46d7ec583c8414a629aad38f86acec559e25cc2c98c6d7f1704fd7f0b46d075090b136d360878a343ad5e42d2e13f85cdcf134cda29d3f14e5fbad0742a848c9a6c17a8a71074dafc4457e2fde29904dd7f0b26d0aa16688d91b83a8483a36bf11f75b4dab0d)
(br 134
(k 9 14 0x4292e46afc4fc8575c644fd2ef1083a149ca429746ae441d5e2333f4b88c9a6a714e83a7ebf42a8469853a1632c113634d1912ebf9f825e16bf83842d2ebf5c8bf2bc26ccb3aa5c839075fa15422347a936d360bb40c68bc2d2e4fd694c90725da625c4babc83a7ebf0bf4285f98d3f45d2ed350b544d95e26d561d6ab2657e20eaf26a93a16bf50b3425cf146817e8d4285fc2c8d4bcfd075891909b42b4d8213655a148da16bf20e41ca5c7d0a8304dd7eeb41d0a20d1326d2e755084b95683ac41a74b2ac28d7f0b9f90b83a848d95626ca169b05da2fc41da6b90972be167589fc2d7e42d073aca59da55cfda6a16a83ad0b5f825d573f78a646a90b9fa0e42d1975a859a770ea558bf16e4d97ef14c83e90abf34cf10f14da35721075fa1421441a357e12f4b4fe3212e4dcfde2f5588eb23269c1c3b50a1179fa0dea6aa5c41e161e35b9aa32af15f232469bd352be85a76ed338d548afd428b)
(k 9 14 0x2360eb91ea2fd0aed0af2ad7e26cab25d7242c69c1d42d51a62e4af4b840a34995f81c4429651abf55b1435c9e91aa19b84bc4c3165f0712e9b918a7c4c4fd2f4bc1c4ba6c83a26d76983d4775cc4c809a6d70156668dd3e022dc3e9fe269b78a94202c529483558a55c8ab35457a9429556c50789fd4ab9898974659609758bd450956cd14655b142ad325096ed55f86aa84eb26a7e88362aac7598b1914a6a98ad312e25c4badcbe2325ba0d5e0f555b0469a94529ea975c8a51125292eab62c4c235ea237353f54a25c75a367f62825d1af5354c59685bc4de214af12a678d2c44d4aab3ae323148ca94eb69a9c7e98a17d4bb163e11aa514a4bb155e334d501d557134bb14f5968f50bea5d56c51424194b5752e29c41abc2da9a97a989712eaf55a9632cb0b94b8ab2859a12eb9089216975194e99285aa1574b2249762afd0317)))))))
(br 118
(br 107
(k 9 17 0x2470946c55c2cb508d957254648dbd6162ae26117192771113b88ae42324f89844ad4852543ba9622ab9faa44b97e55885a26972fc85aad52247090854382fed3373a9570b44d42425135a89b1fcbf41c214b584855afe4b0b44e922862ad53111290b54bb2c1f8ce65aae67190ab84c8c4083f952b55c8a0bf4a916a529531955c4e7eb316612a3aa0459a2691aae1210ab38593746c3a92a7aaad5242ca1041a14a98dc64898a2d053744d0b40b4c89a162274113f89c6552ab528a51369510a54c6c4496613c6125d2a2950b14b135493eab5ac845493626e321ee264647b2529b919372e616153134642470944ebe6f27e9194a548a54587ec4d2f1f21248e162ce369f55885a5c41d2b290b3529364a9074fc6c8c88948e12858950de891129789aad6a1361064624c9726e67111362ac9b91c2484a32949730726e22c89559255cc2d7ebd0136bd5f9450859da95a71110653a27194088b0a52a51711142528a54f892a84bf59c2e6e25426da6a50a39dc1c5087f29697116d352c4e5212952a468d119b892341e7694a8636d10a988a12234288fa46aa4bd8c91910991912bd12388aa556055a1622b12a5a6c708d42d2e2cc895484fcbe8510a4baf420cab428714dc833a875235eaa98c8ab0ce9b0ce83aa4a30855894641d533b07aaa4b12e52e21442ac41eb334dceaa95992783c2d7e2762771f445210eb1911a28cbd1225e75216f54baa48fa5ea693b2ac55aaa8c9ee7eb169841c1a6bea6a5e4e52e524a6327113b93889698698c89f2a451616979bc444fe3222465cfe6f210aac1d3649d2f17f3344d2e21ca94aac56b0d)
(br 79
(br 125
(k 8 16 0x13d26259cd459b449aa36146b92d41f946a5136c1097304a6a11724aa7a528b55993d608a52d4b92546d98c6e521e541284aa8c155831aa26d17c770c1afa6cf24f4632a49b50c6e4a48d1f49d31262529eb3714a2951b3923e939373388d2a49b8dd8e43031567ea4e2acb94d64a14a50a04ab90c2c4289faa5aa2cd6a2f46993668ca54a1f442c9b42af426cb342ad4858854d82f906d169a968a1a70304952b46631113f46cab5a890c6d4a2951b9392926b1b16a54aacc77ac646aa3e8d8a99692347d1b7ea322e2632068728abd888d5106a52548514b190795c97a4a8a2a7b03508951aa855a9c45090a4a93f52bf41823c9421c56b5f14212b5f2dd8e062e4bd63a6c39902284956a95d5c8b9638a568a365307)
(k 9 15 0x88a1a9b21288a1a44497c363f4b18e558a52e4c71a245ca42e56a8724ebd28a98aae222d4a50d6951162e536871168f8b91ad6631cb94d9d48c97e4daf4334855397e3d5559b9494fe3eab848d1054bd5a28b17a51440942cd49e529b83c8c26c5ea9e462b727152204d52e5164a53655c8d7e090dc5295096a246a95f9ac918ce8b0ce2a57e0ce7159aae6e0e25ca2c2a542152b95a88d2257e6b1465397e304d6ab25e2532f6985bd2c2e56f5ba08639726acbc9494e469b8f8b50aac464e26e52bf28a848b92a51617b09444173451737bafca5372383c0c988b5608549830d21b1f4184854b192d47ec8c55881ad6624654a505831f4d8d121c4494b19060c36be1833548ee294a8442982ab53818d19869faa12321319abf6ce4666eab14b26e8586a06b55993121c68ca4254a5688a541c648c945868a2aab271370394a8481a1ab583c6c4d468c8c2a51252c6686224c143452b46364345ca1ab5016a57b89a2909d4bd8d973234d85144ac266e5ca3297109042dc68745919254666ea12627aa324de1a4450d4c572b512321b1bbf8ac8cf2509133cc6ce495199baad66444515275ac3519838f55147a937485270eb255084ba0f274856a113275ec3450912ab1ea22286ad64e17a972626d92ae57f0b))
(br 72
(k 9 13 0x92c2c1fe47130ab89c6488a32495721a67dc45aa47c20e32fb1128cc4d573f123425194b91b5086522685a5c89aac4659afb3f95e2052919685a5c94a8441d192e49e204b94a4fefb226858a953c9729e3223284c8c338cb8cc2c98a4a968a551e33133faae7eb30838f92353966464d3166ab9f855937238484292b198388d15e214cd25a92aa67f111660ff3f4a9355484aaac146be83a9c9facd9b197db1c34e16272812467dc6dfa48cd33ec9691f918b32bdf707949131d44b875598cb52cdc528eb1b16683b1c23755838a57dca632d112a4494e5989a9bc7f659294d492a526f5084b942262ab3facc37855accff370df0728a8489b9ac7e460daa724a948ff131569c9454f612156a726e531f6992f14a5094e6f14a7f145b39453a9431f0574b8a94395f3f897a6eaa26b1f9cc941535597895554de12a573fc45f7031664488d6095124e49d5f710978f89723707378d557d643191a9f88b83ca542142751564b83ac2c832ad5250a544492e2a60e5992950a16324ec4ed2f53a266f1134bd36539fc4b8fe1b54e2c4d125255a76c19cc7da70d)
(br 65
(k 9 15 0x22c86a3645b448ca1a5b9352949ac8e3683aa47da3612d8daa60ec7055c4c92c2d1b5992346d8e1f71b6893746d27869fc89a3646e324a48ca268595f8dcd5661531b12b196388dbec46c93ca54b1968836a84a58a19484a9427793ad493c661aaf0a9598a96890b4ec94ccc1d5523bc9e1abf14a5092a25cbf4087f2dd1316f1142d7219cbf1fd5621688a9488a3281688a71569563899c642d5424bc9e1a0206776196a4b1310b4ee4f0d12a2346d2557248d2752c44528ea868956391355c65533f063c8c8d852abea6236a931c54aae46fb8c93b2cc94a461528525632c708b2fe4629caf8db460e48c59cd48ca36d107d549a22867752c8490a32465573f85824f0b11b3b5484fe968558afc5392747d6247d0b4ed52d3040c2deb1986ce4295a22dc86c1d5246cfb6390b0b55086721a6a9ed521ed2e5bc4c18f193dbec284be42d2ecb25a435298cc1e7e11390aa460c345491b52b447db1c237215282c5eb1b4aacc4ecab899f6255973f3f820f0d4a89529566b51523454a20f0b46c59b2d2b1924244d0b25307689190c131cde1a2527b32c18e6b1b0c70b59a848d8a989996ab5789b0b35a886a15629726e42d7214d318973ac2c83a7f3b869232468d55aa57f47)
(br 58
(k 9 15 0x5487da0ea94a83dbec9fc1d42870a92ad2a68a26284d17da5c48cab152fb438a931d2a2330d2ad2eb305498e8d5b834552fb094c0d36434b954ad4688cb3ee7e215661ea5cacc7dcfd524352116d7da6f2981a850e2260ef37465670b113949aa86a069b1669a9a2819293567efb232465a281a1acb4b97c2d95255946156774b868a84a325e0e27e68aa4ab08ca94a983a5c5c96d4aa8df60b54bc34d16585e8d4b71074b98c4b828a5d467720e6896e41d4f1f683cbd2f034d9bc4a90314154a54d17d8972559621a68da4a54c490c8c5aa26a79297dc0c91b1d36113294b925aa9558710672a557132e56a9b254288fb9695297599fc689f64645e9a3251572185859ca51983842a6ca316a9712568a42a924e28c979f8f50ef0b59a0ea186afc51886b444650d31da3075490d15303217072164a4d581a1a9b20641e4685acccb4b826d8eb907f4a92eb31a213703232d14ba946885ca765c5eb2318e892949f98f07378d54baa5f61f6a90d17da941bd1f4be1a52a6da612eb332c23651a55f6659bc294296074f4d871304a50b238aa454a1686ae566305967f1fa152772543da6ccb8189786c7d5641d0b092c2d3386a6cab0e241d02a320e26ca381a1ab923222d0b9b87aa4b0b5589fc95721eb2126e1370b4ecbed186aa57f39)
(k 8 11 0x4dc31e0e548d152d7c5494a5c93641d4f2324620f2321b19ad9962ce169711b48cfe40d4e246852364de16919fd6640d96ab0b12869da5ec18690d53b4c92894a9cab4291a1368d2ccc75c8c11a681137212cc8c9293fb454a48ca553d2f11a5586f92c6c59c2d0708d8d853a358e55c6552fb21a4644650b0d58842d2e8113653a2426cab91907a089b2ae32855e90d21686c9448455c8d1af526e48d5686a1552bf))))))
(br 106
(br 128
(k 9 14 0x10711247d2152aac3b921435034d8b4c0d0d65a0eb51968d84dd360ef123e24a495358fa5d7a05ed2e4a2f63e9704dc7e9aa581bec7d9562967663893a5e9704fcedf655a946997f07818658c655a5e1a2d45f8adafc9b9992f7da5d075ec445a9e21fd3d4d5f616e93cf427d1a5ecd57e2967dcf456d7e7d98c669219e8fb2fe6a794b8bf3ec469a67d9e3351a65f9f618abf3ca043348d5fade9a26a8d2d4bf27653a265fb4c539355fbc463a221b4b59abee624d49a935a5ad453bc4315274d52e12acd4d53d0ee4a93b40d34fe4f54d4fbed4b171325589f4484faad3622e22c9f4c957095f89d9569b1f65397f176680fa994ecab4fc844ed3e7d89d933074d89f26c5188d4d8cd4fcecab12146a657f0331c5385a99a2049f93934132554593e66a4e795fc5e7a0f24854a7d0fb47c4f902bf8b9070a583a3e9b18abf8184b9164fc1c4f98a5cafe428d0c7485325c91f206fb207070979089981a6d4a6d2068b9035291729cab4ab369a29cc52fc9b4845f9361351b0918a314aaa6e07250789fc1fcaa1fd9a8d539590cd1325546d4428caa6684c9556b275f90748427d1b034dcf44091214e4d9551a5a89b89913224a1a269b1462d440a8ed6bf84cd57b23)
(br 79
(k 9 18 0x4b45fcc462952245319a8c52a4bd4e6464f498a244c66abfa394d2253d52c942965298852d74a9284f19a93d27b318d93114335a8a5af509183152757d179ec8eb60fa4697b239bc8456e2e26cd3314b717b3991c957e4d4a546c9ec8c17e7acd452ce62f257d89506d46ae466a842dca50ee4dc8ea214b2919b2350a83254863f0302954ed3a1a6e1d6ab2d44db4e3e495352f5f61a67aa5b1f0b78f8b798935a1afe2e156bf0ab9aa622fd3790bd40f4514d9ea52535287215f846a9c81a6c4c8b5ada06bf36d341365fc86ab2d0f52ad4e5f8514db341fc7da3e9b97ec52929ba0a42bd91c2426da65f8a123e2846d53b4c50da65fc5d121571f296bf4b91734c69c7dd70d15648e363ac759439ead4d32a2a285eb167b238f82f58b3d10a9a8894698aab0ab6289da2f3d52b4c46e6ef15392d0dab917a4a92d12ebd629dc214a95e94a45cbd17a9722ea562cf44ee6a8b8ab62846cf49da632d54871234a9051429095152ec55ea25f6276d348c16abd918b52a4a569d0ca0886d2da691c7c48e062966a0a59aa347d2ba969b67e2e489207235ebed3623442c5c8b87d9087110ac55ec8c91a8645cbda59174d4bd7da5c25d1a05b4835b9aa141f58a975ea257f1104dad493bee128689b0954bbae421f66f294969f614293939c4296764b5d64b441bc6361eb037da342b3035f91b96881c6de231df69b13605b50c367675ade5208b5e936f12fd370a1af65aeb17278896c3430af57f3b0c52a67a08562d157a1533f96bee22234b72a49398a4a5e288af4a693d27abd88893aa28d2dca49724aa6e53030a99692d4f4a22e4b52dc9b24e8d4b6524b4629373d4c862a2c5aa4e789529ba6862c244587d1c53625d8b455ec864707)
(br 72
(k 8 15 0x19a142cd85c947d8d30a63b912fb438fb34e760fe44b2c9b5587d8ab92b34979e24bdf632d573d0979f7559d9572d9fc443352d91a0e8482ae7f2d0fb5489fa6d5626a8d3c54ecd88b1ca797e3c4bf6689504baa4ab29c539fdf65fb364a0777d97e78c9447da65fc269a4e47dc467a0895ba6b131f64fd7f4796c5c839134d9961b57e5361214f659365fa345589b9a97ecd0a92e5363c59641d7f3d888cb2fc508bf2dec67d0b75f9b47894232c9b5586d5fb364b031d644865a1697085a8eb59be52eb15e9786f94c1d424bc838932ddd729136449d6ab252556660ef2975a5e5a0a7b1c7c446aa6f094a6d2e1471f75a0eb91352de3ea1698948db4d22e3d8cb42cee458b729cdb3f22294c1d7f0d)
(k 9 14 0x50a52bf05e943235fc8429c548893fc95f717092aa5f61f6a51f6a965890a84bd5fc2c22ea5a78fb091a6d4af1246858fb48e6aa114a46aae7f131562e5a62e57e4bc89a5ed325297cdcbf50c342a454adc4aa5e0e15249483cb54287152509094aa5df62844dad440e6e7daa454936c71e291adc4861624aa97d896c5d0d65925212bd0bd85c850d2422f653034da5cbe216a32ac4992d16f0d5090b4bc1c28d7a49552fb12986b2c90877868bd2970d9f90d247211432981a6cde0a95c92afb05a9567786b2c44e428690b44d0d9f87daa58e4850d81a6cfe24292af42e6428ba530d5f85498e5ec8c496461364957ebd28653032061dc9b1725097abf90c2c5fa5a2f4a92ac7d9969725aa1142bf92c5c2e5a62e57e18e5bcfc65bac971464bafd430d9c9d40fea6a94da1ea83abcbf468bf0af52c4e7225ca5284ab1079ba5aaf4a8909ea7f0e27ab350724a34cf120e8d90c2c2ad5e8f91f9089dc9498a3455cf417d365585cd56772d2261fdf683b367f11548335525bc8d092470709691b313355311638fb2261314b5eaa97d97c2a5f67f0f15294b4b596af2fc284a90fea57d83c4db254b6265fce62e0fe1432957cdc8387f153079fcb4bf085a5d7222ed35481de52eb22f3f50ce42860e25290ad457a7ea12fe1609b25cd2b527eb988d561a83))))
(br 136
(br 102
(k 9 15 0x264b35a8fb41d5217d6e132fb20e5b8a96597d2e1f6a96385999cb721a78956cb3fcfc55a32254a5598958698e14b1968abc2d53259840a65a24fd350ab9aa349f8551366a9954afc549562ad2a18eab4d886a6aab1f625de255cfd662949689b32e3221df6a91964daacde1dc830ab54b2c55a6c3ad2396a324dcc77d86599485295560f67da944294aab0ab4a4ce93a5b4f78accfe2ac4d49a9faa4216528b86521556b35f8a915255b2c55acc32cc778956a715625c55bed199aa2e12eab8689b11aa763c7c45cc727eb3918a9106b3434c7136548a559aae322cc2332359cfc1532555c0d1714e4fd1759b1df67fb1a444b51948d3610a4aa5c2f50a4dd4af110a2329ea6f1b3cad420d6a1dc9b4643fa3262cdd0a4aaad661d72d217191a3233c60e078956794c9224dd5325122204ab4c91ac50a9434bd3e91b3cad49490d4ca2e4dd255e8bd2cceb55a157e27a3cacc9e8b5868852d4c598afc3168683868a0c6291aa79ec8c8d862a9e462ce1a48c93a468324e91a9cc583bc44c54e2cc9b20d6a1071b5298a286adc6ceb9a90d4ac6409a7f1e56a1e24f51a851e2a553846a1426ad57e214a5688792d5192352a4ec68d148ccd58b37b893710655886a6c26e3e572ae962cc2cd56c59bad49ba0e14f5127e68b167a1569b3464b23085599364a87331d1a31483a54b34b862a545d26a8d13510ad194a95062d4538bd59a14c5255571914a4953d919354348da473d0b726e4725598c59b891a6c2474d81b160ef1b1a7c5f94a4a83fbec92a8ab5152254a54d8954958aab059a04b5a28912064abf8187d96a5fc6c4955262aae2e24455aa45493655a558e0ca4aaac48afc38ad61b01)
(br 98
(k 9 15 0x8c9f62628cb2cfb968fb9ecfc32d2a549668988cd353d529a2af1661347d548a91529968afc268528fb40abc4093d52cfcda27eb92ac52b451b551e23c67a4ec99968f1534114fba69332d5986993f4bde26d07b9d9332d0654b5f618c877897eb39a80de6d78d347d9a606f36d353b7897f3d1725b8b92054e5f8b7102a72fe6a8d8184d5f696c6c46ae4a6a5af18ba442968a4dde23c56a3c4da1a25fcdd1b3c484a62ab46842913450bf9bc2478a957a22e52bc440e8a295e25a84ba423ee074517eb52e85aae4f136d34345454b97e5c8852128955af64a2fc52a0c81a96425f648d079d88caf68a3ec918b35eafe367311b4ec2ed14a28c9174ed1a8111652c97137034687d2068d5aae49fa4659a1210b0310b3f135486c7414648f8977d966b52e8b90c281a247da5d1aab20691a362e25d10abda2890d6d2341e76f19e85fa0f3b26c97aac5f8bd59c6c5493b9aa2e152ab2e49dbc67e1cca968bec918d17d8d126e7dcd67613425df68d55836ae57b5596a7c5994f44d2e5f8b52ae2e5345faf6064b42ce5a810d33ecee3293b5fcdc46a624c52e2fd6652aae6b01)
(br 94
(k 9 14 0xae559c459cdc465f683aaa951e21569b29c55accbfaa883c64f1a292a166712547d5ac344dd660e2bf758ada6e85a294318efb112599a25fcde121124d952fb3c54b350972ad662e48918e9b7d87d224852657e2d4215362548559aac2e489318b9389524dbeec614e5f9368504da155689252a517eb9aac942cd6a07f49c975ca54b596875a9cb326c86ad454881d3d1f4daac549034dbec20489869275cafe4a17e5501e96a8955a966b0124646492c8c5487d296328b12599a5a4a6469b1458cc2d2e25c4d6868b08b4c94a1bd234d89942d2e12b2d4dcaf2915226ea59ac6c41d528c84face6e4cd1342d2f0d5a91b48c89cfca0a471f1125292e42c9b4290489a368595c529234d4a928b199f89717252aa63e40492c652312e1c48954cb65f335588da775512e59cdc25e8a49ca925d6b2d0711335b156265664bcde8a4de13350854f9564d899a1445a65660b9408fa32c2d2e3dc957ed7)
(k 9 14 0x911634889b41daeb10ee4da0eb90d72e4194ba91549d626c8092f4fdaea996aac5593e3aca3aaab141c6457aba0f19fa955217c7f2bc4cafd66536aa0ba2962eb92ae0216640d366d14a5f8da3ebc42eaac5f84da94da1d74347c54cf4bf2eae53e14a40cfaf11234f93348d6614a2eaad52153234ee073d12a3687d2ac47cbab9548ab3c66a554ab27699bc6422333f4dc2a4ba369272a4faf181d35ae19683abc65a0f3f0ba4cacca912a5885caa51b5512a3acfa4d5272a6363ec9b2cd5625c25e434349ca95ca7c59c042e44f9566125e422e4ab17255a5c94933275991b2ac4391ab954b5e5a12eb315e9512ab105f1fe7e56431d157e990eb5489b1d6bfac9728d1365590a2bd2a2146d255621d683936692acb946d544594b0c6bf7596652eb21729717eeb46c044d88397e41d374d3e87746459a6c4dc1d2a52c5f90b50d67590bf26cae2cc9b55d15322fc4d9f44b9d683ae51a9f1124588b32cab26f0b4b89fa9a7d4d87d4f893cb52a04ee7ea69f4da9b25c96a0e955884b9352fd66a690baccdc19c9dafe8aacbc5320f14b9a426d2e44d649da523c69a7d13342d2e4b60eb946b5e1ab5))))
(br 133
(br 107
(k 8 14 0x2c4a5484558b3296535d0909dd56485734d1379791a5a9564bc9f8c849e6f090e29bc657e26c94c643f8a51de521829f8dad459840a46772e52e529234faac237034d8a92153e1169920440a3655a1566252b128a81286b94bafe4abd1625594a5a93546c5296b293688da944de9b1916b29344fa236a9135536324d63612eb12d4a594c0c8d8a594b451af512527e6a16646d53351354cb4494a4abd5f8d169bf43793e12eb10b3559374baf6322a483ac5a62142e4b14ba0e8d0409636b4b88928a81215665560ebd5f85faf45f8b1a6897ac6b24b0c125d626f29e58897a5c9f60cd56b0d)
(br 79
(k 9 15 0x5cc2517464fd0a6c8c51de291a37317a88dcc5fa0bf68b3459866afd029b8cd55d364a16eb586a649b8bf7e9373ece62d4cd3f556284b514268cde1a16b0d2629bb35e24642ce1a4352af50ab598957dbf4788dac50f12ad6614255ace6e4dca0c957ecd4090d23246deb3707ab147aa25563d5e2fb08186956bf46cd43e9192330712e609364dd661d6a15f92783ad61a2d47d13728683a6f3926f3f5096b0d27e2d45cc8d364fdf6173511733f06d50ce57e2a2143379cc360e8d7a80857ac8d42b341c1eb355088d5cbec41cea46972bf7e85aa6c5a89528502b31434349aa1ab5418b3c8c81928992366ebf0a1235a2102a12d61b0766ca48c9377885aa6c5aacc8ba42fb9293f40c92d744c5f71711b35125465026897248c9bc65e34d0ce344fa204a110ad146ca5ea2045a9298c91978acc4949a8cf293b9358c84a519a1a368368cdd076689a8f526e525cbed077ea9446d0d5a9350f1919199bad412b452e6464266e183458c88578a5c5161a1c4c19294591884cde6aab598fd16a2d4a4aca851734578c360e14b29119a289b34652254b3212895584b9676d16662d14a578cd4a08b99088926d83257d894bf4468fa1749b972933a85f4dd0b0d1364289b10aab2e68224e422468568c941d71b10b29213372b8308e285234895593714542acca4ab649e6e9778cd57ebd)
(br 72
(k 7 10 0xbf2bd1b3c51b352062fc5fc5c4a57f03928fb284ab13759996f111a166419fd4b191668c8ab2064abf9ab342a5299f9a212992afc92a52fb8b82ae264bc26d567f59c8c26d52688a52855559bec9488d32956bf9abf441c93a36aa41c94afda6166f11e25a459bc502bf14255840accb75fca59a11940ca41dc94c1da63ad078cac52b0d)
(br 65
(k 8 13 0x5ca36a59091b8b9fc58abcbf0bf8b8156af52d364268878a943c54a6d0ab5f919484f157a366ac5232688bf2e4f18b892a6a9fa2ea5368d145cfa26e78a37351e28d87f94b449aa631746bd42963294840c9452c641fcaf52894abcbf40ace6a03fcdd4b2514252ca45b8fe2cc94a955e2657f3568b340fb9cc5cd13f89c8a998ae41fe2e91aad299f8cb22efb578b3132d108d988999a93155972a95fbf47896a1965b8f18b88d8ccfc668eb3051aaf0d146866bc532bf9a855a34a112a509020c2b528450bad1b55948bf24b3712e8391b7abc49a93f7ac64699194ace424d7e3ac3aa5ca692934ab26d5a8579a4b94a8465d6f546d55630d)
(br 58
(k 9 15 0x8725c4bbec438bd4352eb30a6429071f72f54890c1c4a9f659cbd2e77246434fd508a97d8a32a5e248c66bc56e19ab340c7da32bd0cd59a06465255ecdc7a99a5ebc478859af6330d4b97c68865c0cd17a99a7e919314b50a97aa34fd11954b366a0814bb2c41d0e4d89b4bac61a6f12a43495344ee345f620653552f5334fd0774fd2f0d659213444ba46bd4347e8ab5ea1b3f11986c0d363344666a2aca2a5e4abd1565ac35667f13562854d348d7a93566855aa5fa3c478ad43f9274d92eb10a1167197a8d1468f15a8b49e29966cd61a051d1633350b94d926525374b9213c48151c3448cb34d9465152f255eafc1a655aa4699569521a7ea850e25494acc7e9e286a52cb4b894bd42a5f6838fb2ad66fd0a9252a1839670d0ab598ab659f73516665adc5497a868a9255f64d8bd22e9ab3494bf50d5988bb3494c359697978b10fd42a84435a6a90f15ea8c789a6b717a668b37a9fa32cb386878af486c5c52997031fa5ea1a94ace9e252f512afd252255623c57b0d9fa5cbe129a6bd42a4a568b3444cee68bf425d962865212e9558c34de254294972ae7e770a5688cd4abec7e99a86b2c94a1a4fdf6434cd2f55633450e6a86af5e29b14a668fd334a2a32bd4b8cd2f4a555accfe284a90a186a3494952234ab58bf4c53343e99a5c891a6a8d5592527f4707f19d67351fa92c8d364988119aa92c52e184f11e27124a8124ab951af57f39)
(k 7 11 0xa92841668550bf42fc770ab5fcd542cd19a3352ec510d2a5fa4a5034d45fa6b0d236a97a8a326aab62a342cc83966a10b355afd0ab1045c4de22068ba8481a6c819198bb2d2e3ec2a5569b1e2334fd55accfea51234d89194a9b19a52acde214ab355814af12fa6c1a478b350ab34b8a294742c34fd0f1204be3c4a29e31938cd4519522155626c9758858a5ca340c957ebd))))))
(br 128
(k 8 11 0x1fa3c56a17eab0aba0bf58a9905f8c155a35fa08da5c356a12e8d05594f4f46bc58b350ab2e41fd7255ace7a3c453de335172558a1a9e7d9dde34d628fb2ac2cd02f10234a957bee3629cb3152cb55cf59a196af0b35593e4954d4d63f2308faae72040d65671b9ea6afb7ea9444d1f4683facd1326b1f14a4d6260fea5538529127f59d055644c5593586acd6a167357882e4ca2a513254f44b96644d125298e2cc53a95e3357d88921a6291b92891a8e6a4d11b4c93546bf57ebd)
(br 79
(k 9 16 0x16e91bd44959a628ab3c5ea99091a3278a15ea62836bc4ab66878c64c515678bd475c351b350f12ae6a49646bd2323d4928899a96de2a50c716d3b27a68c6dfa8684a94afd435428c9a743103788f12d42956ea196e960f57ec8d563d45ec344f525918f59a94a55bf63617b2d2d48696a6694b1975acc495354b646424928d37ea1b59a587ec8c4d4a57ea1ad39d8819a7594d451c8d56172f5435d71f1723d5568d91b43492a1af119a7e94162aad320fd428b792b3448d568dbd4a5a36b59485a98a66bc50d166ab1432cdfb1b9a9254d53b1722248528d572305650a7159c6d7abf0ab3c53d4c91b3c4b952a5a4652d15955c94235e3350f192a958a4b41d631e7f6d296424a4d1464a578cd4296426285a8f290cd4e22a4759c4c1a3c957a1233ed05292465caf425cb348cd49a97a3450a2f58b5910218250ca49e95992c6cee29ca18ca95fa142ab31cf12e44b58a2adfaa6a645a8b53fa32102a17e8d11d62e4a19fa0493236a18b99f94db1c8c5a9734746ca40b34fec6fd5085992ea14a8ab3c58a284508893ad031b12eab0a1368a944b1c629422ff3f53bc51b35242344a11fa81486521fb25485722a525081a6c64176ba214bf9767f35789294c53d2865a68f358da95eafb)
(br 156
(k 8 14 0x1191a729119348b146453a26d348cd4918ab2e4a14085d20535232232837dacc3f97e464d12fe4a9ac8d624ecbf32c9f88391bec9f95f130ee658ab48d424357e25cc768cd51a1a653df691ca44b96629efb4669a49646b10cb284d33ecab48cd52afd0b329c46a842055691a56520954b8a7a55565f92f2ad42810ee6897e31e3278a366acd0da968f14899a0465f6a77891944d573546b1446848a363278855c667a3c64a2ac48c6426afb92bc59a2bc598d35399615ecb142a714232a5450acdf7291426987f7dae42bd962444953b53972812bdf619653a463e47c315027f2be26ab7ea948994e29c3459a5cacc59c4ceb4b8b344de2294b92467729c52acc8f8ff135585c92ea9276a30b34591a44aad7ebd)
(k 9 14 0x425250a72fc7894afb8c8ab464f126a8da52bf0f12066a52bee4acd09da36bf9a92b0d0ab8f82de971f6994d12a59ca63214b4d494408a72554b290b33f8a957cd5f6495291522a4da59cd57efd1564b96e3ac1d4f633aacee1ea8325c777d821de24bc4c2850e4352ecb0a3172a943865bd4f14bbec5992d6592e4a4639e3354b5f74f0465eaf1436262330d6585caa42e58a7e99697135549eac77da0cbe16c789ec41aac5c92a6698a52894bd4fd14a24a7755b14588fd3d6361fab1296529512d7aae4ea0f54caa494ad47e8957aac446dea255faa541bec3c59a4a8b50cd3aa56524644b48da0d2af5588975e8fb2aca6a7a830f166a454ab33f8294c58cb2c4347a9fb191ea86bc44d51a52aae264b494963191354692d465630d65a0d5e04ba15ea2a56ab1039bd5625589abd5528d0d12a4b34288d21a5995278956857a98a1624d5e30d5aa6426a94cfd2342894c941ecb3228b342cd59a1668162a445e8ab668bd334c517a62bc65a4a4c512ebd928cd2a4977a9251632924a7a88d5eaadfa32c65cfcb32661eca39da974d869d57f47)))))))))
(br 107
(br 133
(br 105
(k 9 15 0x2a44b8c13284ba3421c1dade9797d560eb121a40d325c9562368697303345621a2ab12e24d1b368fa28ac186917127a2a730d83ac52b05047b053e22a9555886a341032b4ba557222f1d0818acd44bc8f41c5ca5d024ca54689356092b4a5358aa3542fd04a606b72ad32608fd2346d1fa4692b2b1023f53246c0c3f66a94a3a46b454229a99098c6e6a8d21a8a868a7e371d54bd423d5622aab22a558fd425154acac8d8ea2ad2b210ab9187a9493ecdd1b2ae2ad15087f2ac1dd2610a774b91512e8a9948d9dd2b0d0524fb154994223731237154ab45624dc9512786a435b25e43890a1c8d9d53e242a113e89255572328a90833bd5022555624e909d44865e9586a5c254d1a78870fa9721a40a2e5e4dc4dd1646c357e1f49b94923b353a8d142a8450a228d4fc5552ed10526a45505949b6ba2c42ad1622250c54c14f952172c141d2a5d1ea08f5fc0cf5949726da691b13f372e48f41c4a93e55c144a54181bd51a2429528a21e3655aa44792a4551b36a7dda23c89089768b14451aa91233050758a543e92a3b62a60a7e1ab50fd5c8952e52e25690a06978f81f6561f552970ed3f50255895bf5728b07ec1d1640d2f1f2f85c85cb052b2b1728e8ab76c8455b448dc0cde45cd122e46a23031a24aca48146c7e8a7a0a8d3f606b93f87ea0c7a9fa3f4835b9494dc4ba0ca6810b61d876a24928f5416927d299051da8946454bd456e2a548ed42b45071b4f893c140db697abf47e9059384e572fd08d60c5482c9d2b2b23a76c848e892a15da90876a0a858d846bd4a491aed9c826e51a4bb4aac462a2570513742bb64ed1135254d19b8acc95154a4454f59bd34da223153d5053e828d3c94bd5054684c636415734f7ec0d1ea5)
(br 129
(br 130
(k 8 14 0x14a5f9732512aa297217eb99289c8bfa2c6c588975e8b14ad444b8974f89537b061b270bd91860ac44ba4f45478bf1665f9747e9bd2311e50539234fe1fa46a7cb6918fd37a96362d433a36b116a4a93e25d1ec1869230fe458f2b325c50962a521ac15cd3c5896e5e82999697196a50bd3292aa0b06523044f8dea58d9512249729e246a2c1868c1292ab99697282a4a95731f14a1bc7f2fd262149117a5a9fc599cc4489539b053e2943452a52c54c147860a7c3e88f1fda2a50c1868fa9509f9196619d2e5288f60af45a89727c8f5e94a2fc9f4364654509a689527c52a3d826d9390d0794b94abd5c8b5039a64a1439264253f2308b5084a9b5631516a58a5c23cb94f847a8486a7cdac106f4592e254d13f93e47a951b37)
(k 9 13 0x45458952f5043aa4aa2a4ce27d830d17a11f3716240bd54b1929e1628d7a8673061a2e45cc94869736b1728683cd3e4a5319d7a11ab126e6591ea505a6be8f92af6329723211f4d4a66e12e8f2944a4a69519aa52a59b9b49ba9a16f1f27e527d1168d7a9faa11318d8a926ab94683e91aa109acdd1aa911a2355248cb34288d4bac5ea4dc2ad545ca145cd144c4b949bf419e4622c9ba1a8da156626e671628f4bc944d87f25c8bb589bd54890ce3f916b38d88926e9747cd57abf0529e4c1a5852b066e162c1236608da90860ca6baa53e8a51b48b3045992e2c5827314a368b160a3e9a4dc284c194962889f4948b130445c466e44458a233747d344dd4f8d88da1245cde2246d621724aa7d828d8a89b91f4d06d3051e8da9412a8fa6ac4508fb291624787922e5226294ac6368d7a85fca53713e5fc6c224975fa6e8f2460f2849fc3c9829f2fe6e2c511306521664d9fc599369f24659afe364dc9726ec113760a951f255e8264ff23222223375ba2c48d624d42fd334588c6c47a520de9b25c8f5889709b34a7c8f5eb061ab5))
(br 141
(k 9 14 0x1530d2f43d66a2a61a5ea7c5494a242a511247d06a9768295074fa0d7b1923a4749b8a946cd410a9f23e3b177a9fa465250d113f198aa4659cd491c85daa121a475252957a2941668558c348694a459494d4346470d13f1d54a35ea295fa0d145cdc5988aa2ca94344551654b466e9f04f19e1a284a9254a590d3c21a9aa2d1252c7ddaab052a96f54d51a45d355e90713f23565354461a2cc50a2427e63151124bd67192b627c989de969196d8cc844d8a5a2e3e116a91169b11695378a7accfe4dd1e444714fc35dab507f5288525ea57e8b325e29e7f4fc8c42a02a55e8b92d4a50da26dfac1172979fab307144966528a1a6c47a942251941a7d82bd9a855a3c234b52ea7c7ea545e9fb3511e29227cbc5ca7c3d5068f458a08bd418951b54946d84f50da5e92a2366f4f3fa962e41c1cd06c148c478de41ddaa110747ac4418de10aa1768428f29f5eacc5e91aab0478934921515459271415257a8ec5ca49bc8d3fa95a22ac80ad40ce9b978b53453f2306f9da730708b1fd2a0deb13450a4056ab31175893648c544d3354fb061b0507f68850c55161a21f48d45a842361a688feb126a13541d1546ac61a2d24d554acb443f91622da28d8eaa5ea2ccb914168819d272eace6aa11418ba6a6895526283d05324d54146aa5fa1169aa3488883aa56241c598ee3fc8d330d5a8ab1114dacc44535598b34dad4aa955839faa9136474fd54881599fc9889aa2240a656683a2d7abf)
(br 93
(k 8 14 0xa6bd4284b18aa126088f91f27a6c142c60a455095096a22a8f55bb4478c14b8a550556fd045bb5421eb372e45cbb56a3d48abb4fd55aa411eb529eab76c840de47cdcfd045c566eed509274a42564e4566e8f828829fa76a5556d111e1dc7f26d192529b9948f4b89723c60a960a1093fcdd292623b60e265094ba3d6a1234a91252909225574bc7c4c41dd2b84a5ca54a90544cbc4951d4aed24491198a3d56bd0338bd8cac52e4bc8f559513060a29e23c80cbec66711f918674ba0f5114f47d2f4ba2a4851183a2d6b0d)
(br 147
(k 8 13 0x3b4bd434598a9768b323d7abf1725e8b33061a23cb9435dab50bd608a5688b12cc5756634652a5328c122ea509329582bd13752b451e183352cc529664ad829516652af57227c5aa244aacc4f89f4696a23d2ac186c148690d4f82a447b448aa7e6eed5086897a1b52a25582b10c14789ba3da2a112ab312b0bd9bb46122ccf2254bd26a8688ea9b3795937475a25060e8d60a7e0a037c15424cacc4a97a8f1663b60e84895c150760a7d6a7323a5a8b97e84f953370a6cde56b9768a0c244797283b0449483a55722e66a9f172182fd9aace0a13e97cd43a8b932a8a23e6a0791fae64abf24a76ad4a09456089bc244799cc19ac157a162ed2f4255630517e11b05588a8afc58c157a16280afd515a99c5e96a296a8a8abd2029582b061a97)
(k 9 13 0x3f445a12ed25e82a3a928bf7eaf46092f22cc17e8bf17e8f13f371da7e8fd599195ecbe13351827ec345e8bd5a85a9cd0d0eeab76c847a9da14a769bc10aa51a31576a3c0fd8ba951e97d05562a423e3aa515252a5e2951eed2f6324a50d2e4598b952d2cab29a46937769113b61a6f14a296baa6899869355e90d41c98a2b3776a3d6a152ed2d47e9da5a9113b57b3121a7e937285da2230d5a840a64ab5eacc2e51a7a96a434b9067444d1548d150cdddb150bd2d65217a11aed548b74cd561a5cc1d7e2425ed048697b37065bb66e908cb869373f4ed484485dabd1473b56b0d47d7c4a86722d520ceed3f5662330d838793047a9faa91dab3658ed16a76c8446562444ed5ac345aa32bd47d3c7a9fa768ed5443b68a5ca2c7e9dab39a8b53b642172ed10955a8a5ccd57a2a4b12d48ca2c8c8bd5ab061b2f09b962ed2d5660ceed1db372e5520eaed1168d2e43b4ceb113505a34bb5113391145ad61a41c9b99483897bb4a4c1cfd33c3433a12444ed5aa3cb95eafd2f33))))))
(br 129
(br 130
(br 143
(k 9 15 0x11ac112e60af42353eb9136116b946a8425d5f938a77e8a76984ba9c9f9193f453a367a1168da0a86d65d2be0d33ea5ea6948bd0e2b506d4d91aa1050a366ec1ac82552eb117a60a9c9ea52a1b59bc25d7a389221bcd314e2fd36489b42e4951eda6975889f9168d9744d916298f665a366d0ea25c724c82ea44b94abf43686d2a8b945a354222c911462e53e8d0deb589b11aa328451ae6be3b0a7284b5368b97e8a70de9b5e89f28c6d2e51b591971760cd49a9a626cd3638d30fa508d339972b59e8c118295182b509b3db4e1a26ac7060cd4d39f8c1a8c34172c15093729ccba8cf51a46460cd44f9764d83998ea73dd457b231421b47d1424c9cc34d6260c356a32c8b06d60ca4689830d05b1ccc14f916b946adc2ecfe32d162f430516cb116495361363eadca34f87d1ec7f2c69b9188b6595e520d39ebd43f94e5b4de3627b492f49383d8ef497e91a5ba84234eeb108b9a91a11a8b9eb0572a5)
(br 159
(k 9 15 0x8c96ea12c41b50d9a93534e4614ec1284ba11b599742b94e9aa842eae5fa8504f92c7d08f9397423cb92ebf5421747ea1a3488f2e4bb591727d4b8a72e486ac5a695132508994797249cb7788509114aa3c478f21fd2e4d4f14c8632dd433d2e87a9ecb71424dc6c25e4e1ed1b4d8a126d6ef129a9e9a6565099a87b22c9b2ed6e34e228f3696d11e2bc644f92a1364fc6c8f36c9c4f97247b4c47adcfa3c4609252b31b78cd4a49722f8c1586532305727e4e8c8710d238a7da7110fa448891b532b786ad44b8869e247ad4b9176b208f5a9626d9a89f1626d888c1060cd436c451e78ad447ac416c8b4fae4d62dc1b62227c9778ad48992ab112e2dc974fae4fe3446986d358f68f1420b79ec8da2f12e54e8d0bf4d8bb1fd2e06dad8ff1b4f89f12a4dad44f9254dafcae26c5fa5c4592a1c5364baccca1a2389744692e30497588bf38cd40d645c5cda5f92f11478a727c975caf423516254bd1b4fe0bd3fc8c3d9161f4953f94b16d233b82dd3e6d3f522579489f1a62551a7f0be1626d3f99418c7f2469b9e85b4dd7a2845393e5b7e8f56995e360fe46d2c9723249622d3125b7d34948d38dbd424e9e91b2baf95b28435a362f374787f0fd92a927711a699fb4f17a7ecac3f4b7a48859a87758877608b734e233d5c92522669891a6cd3a488b9fda27d0ee4de6a68a34b69250d392dbe9a4ad1316e495379a9a717ae9b42beb30ee4d96e4a89bf5e2a5)
(br 167
(k 9 15 0x454459668a85e91a936086897a459fd4b3717a7e94a6982f58e869bcd36087f18252c666f2514a2f4a504a97b515983ebc54a7f0936085b52bf429cb952b4e4a4545cbf426e8d34d7208da89a67f78a944483fcdd4a13733a362a2d48d60a3e6b17022e6b5d888235625e9726708f9aa2cd326a1bc8d49b061a4d51934c3e94a34d2b4d14263847d7e6e57d728d0c75094a5cbf62b2b22232d5bb18cb0b1afa2f5ba885896b5b6989e824e1a8f2a26fadd7c2346f869b5832722a34d822847ea7c599fc305a6a72e859bf424eb5286b254c875b09b255667f0fd1f52a4f57aa9860b4ed63041c5663f582bdaca9cde4f45457ab3456223f4d305b7e95c3d4673789d9bcb616da6a717a59aee4e6b22cc7d9d82dbf62e11a5eddc46c5e6e699fd4b1b0a14386890d0d234d34b90d4d8bd28469ac4a54993549c1ccc75e8c73c51b5111a4a94ad3538bd17a608bd3c9c43c54a31d3d3ca6c16d4e2a33d3c9828d12a5a8f152b4d3e0d64dd8c8697b51172d346d7e4653516a589722e4f252d8c9ea331b0a5588a578b4c4f54a27b1b4dc995ed44ff23)
(k 9 15 0xde5ba36a522268c542366a2356e5451b52ddc46892d35159a8c114ad12f6322ec8b5ba3c9192346d4a48d1a46d230fe236a5236c14551b6f1ea5e8fe22c36b051a939a860ca452c944f54a2e5094688b3ec55235b8a52f45e94a7d14a5ea4e329f0933891548d1a146938c83ea2d6e2ec5094a6723246b2c29516b737860ca4529825bc94528bb11a9360c648c96e24c6b46c551e4948cd345cacc196b1b18bda88bd84c8c589a3151665e8bbbf8d14aa94ff5f08b46d2922a8f16645c6445add6a11595c251b22d1a4451b127230feb35eafc1b54a255661427b18ebb4b82d5a6235830d4d821a854aac444d37949e2a54985991b529bc48e522cd8e5ca1a25426c7b59af4329e2a5a88c72e6135f3f8d34ec6992e7106b60cdca68e22d4a5698a53066f6f0689c489ad858a5436ad69a32d6334d4a505394f54d272710b53597665cdc468de5b836a35270d60d7d1e0de1e2a53c8b38d86f6084db04369e2a569cec56e1a58c78d6e7b2304f64679304d64da5634c35b0447c26b62e4a5305975f4f90d344bd0bdad8bd38a24958afaf6b69729a919091234fc6eb66d0852657ab35fc9c9d85bacc5a97278a947e8f152a2735a588916eb316322e6a226a2113518da966e18e5c844cd5e35baf816ec12bea592836a84a68e2b50da7aa128d9828d9ad2c0752366b5b5a97a1fc8b0b53f86d46d6d4a1b4bd1268d6083fad445adc525619aabe8d8acdd1e1967ac9463c6414d46cd696698cb0d73b2475bbf88b49cc721245982b9afcf42d42d942a5318b51e4fe0fea50feb55ba321e41b55f9ec5489236a5126c146cdd3e1466988f45cec425461126b478b70899aa3d175b0fe11a7ecd47fadc6d7f17))))
(br 136
(k 8 13 0x4dd6e8d09f23e8e4f48dd567e0da1f5a27f0fa9f08b9da3e6ed327e1551b0d13f698528db37232b348c2666a5492334cdb3f9e8a79354266e5f9cc464ba3e92a2dcda8f0a50e2a92e8a5369272a4faf10e62649b9b51ed3a685bc8c0d34d14a47a9a6d1724792a8d9a88d1f4479b56f3709f0da8fa39252e67e17ea923c9f9bb4e2a1fc8f26a266698ca2c2656611b1949e471b11a12ba3d3529939372fe6a1a48d8ccfc07b92cfd3607d36cfd3ed386ad454536548851551a0ce19e7e47a0e978c89fa3692c9c388711e64b1923625d1e1c63255c4fc6c8f9bcd56a0cb451455566e5ca14b516a22d2e2145a9c5662d6adcfcbf3513e4b832a133549d3225c8b54840acd234dc957ebd)
(k 9 15 0x5b91665cd46523c9aae52946c5b845a34b79ba84a68fa2588b9e91a32a5222d7227e36d3047d6ccb5b9a62849523d6246c3fc8c5496e13545a3d1b3fcdc8d972d352865cdc1f53e5f9012c4ff1b182b90c19a860cd66e8f4687d07d5192a2dd1eb126a23e772fe9a48d599ea643b8a92dd1934d162328b4f845bc4b32e4fe09a921369fe7a8ccdd1ea592ad49e84f91e632a436ade6e129a69f63222c4d4548ff4d529b4528a6a9632549f5e23c445996b716eb1236788f10fe8f5b847d3632a55a89aa84a926a9910a46cfab15f85aa474114248c32e9b3758c54919e25faa33128223cc72041fe769fbc69b190ce3d9165b8f1a88a32dc529e45ba2e968d8b565ca4658a12a9168485522de20ff230a136afcf18dcd51af50c146816d972952816e6a8510a7a8f59aa3428cd61fe360775bcfc8f26b4f458a71165f26a0eeb729f1ba59fc214f2539290a73550a7cb6a5788495e28da64458adcd6368d5f8236a112653ae66a8d20e9925229e8b5c93578a36a569bf411f199a83fc6c8f09f8d860d2c458ff3747cd56a06d2ce37250894784c9fc549335b8dcd57ebd)))
(br 131
(br 130
(k 9 17 0x8d08f96a5411e8d9688d78b4447d1a5b888c35361735b1731f1726121494973397e8570a57e96e4da3c5b91f46ae62a284b916eb522e89a5295a95e225286cac16f0d2e6765b0b94f9a2bf5195b13647d1a3b4a57ecad2f3f17a688b93444d8971366f1829fadc364617e4f91ed19d96344c712542192650ae423da21c4528eab94f84ba3d2aa313e27d7225c6f4a9ce5727050cbd3f4591f27c599da23c35a7d275f17a27d7224d425b049ac51e4443c982934f89f8fa0c1fa93af53e10d93a4d6222d426f9d8952f4ed093172f1968939c8b1126b98aa3423c9faf838d7c9f4b95f304df2717a1bd2a535395c849ae44aaced676bf6562a224de224e728d1e29b0de27e761bc9fadc9e46c717a3c5a225e1a12e91a849b638949732b4349da46c78f8c718f3b1fa9392f2b4789723c89c644190d4aa6c265a2b79faec295720fd9491e244515fa96b04b15ccad2a2c44dad45a92358a561a0ea49a5424d2ab925649895a4d2ab16388d05de5a93a475b4ad1a4aa8c4ae4e1cc49b1d2ab122a4791349d2948c3e91f2b78a95a2d3046a7e4627c7e88b28d1ad12f57e28da627c5f9a7593b44fc8c862f45d1364f9bc4fa94378a3388a37e852b45a76f2b89f13e22e1a1da9f63a0c2f4b926ca1295166f1594f8a36897abf2b252b4e3e47c7a90f3f48c4352a68b4d771b)
(br 118
(k 8 13 0x17b114a42f657091525ec9c26d7a54c6c2ee7e1166f57e561772946da217263aa4bd1a22a57b1309f638955c8c70634aae6be222c72e57b2b4b82a49b99a36b3236bd2765eabf2b5acb425e668d8bd1527512e8523612e54ccd1b86ad4e2294a12a51f10d9faec21552c70c78f88b21abb9fccc4f863d4e3e29455676a99fc6d062a4ae9525d92ebd236d189c64548a94f9a221a9b9985ca1b2f5d84b8df0d27e4e26ca91a25ea7e360b138936255529716246d528d63c8c549a2253491c44a6b68b10d5a952a30812a5462bf2d45ae4549473b9f8d143468ceca2945a4945388b55ccae4e0bd1070d4da5c29a4fe768121a75549a2a3119689294356a4448ca044ee330d549192d486aa57a17b2d5ca2e66bf)
(k 9 15 0x17e78bf478bd44ca52b52f4215e2a51fb1304cade5a296322dc853d4b508f7ea95e2132b52f57f3325a7e88f46523469e212a8d2a44ce1ab70f17aa95235a84cd1af5252b55fa8c464f17e854a3412d41a3562f17a9195eb1c2a4fd2d65a0a546c550d0529628d26296aa506f512952bf5e21529f9187aa345e9eaa92825ebf57f1b09511aa112a997e9294550d5a817d7278cad1b12a2e4f145bf54ad30c72ec9fa5e8a24e4da5d2a2644f92a5ea3c4aa8a3e89faf5772924e6991a2ec8d54ae56a054ae65ab517614d90a2f331373f458106bb54cfc95a765b93f45e868b5abc44d95224295a2ef152b4e2a24f230655492f2d1270835492f33a2c645ea565443793f2791a549d85ccb52b13654c8d762f4992346f0995491b510bb5483491af145adc2ec975ec66662a33309fad9772313e5dcee4e11aa969ad61b1117e5c8b331ca926445da681508a1344a92e428e37aa4d15fc6c54a32c70b9638a168b4d1a16246b1c41c6c0e2a12c4a3a5aa98dafc1a29f176adaa637230b74c8c75083ab1c4391a4b4ea2fd331b54b4dea126c7041a7c4daa58e5dc644fc5ccacca2ee320a93ab1c1d6b65dc9e46970b92a5161234da1491916a98dafd7a1732713f1b1465d8bb89a4f1922622d1b8b88b2a6830de9b46c46e82b95492946c8f68b4d4b1d)))
(br 130
(br 159
(k 9 15 0x156b92845c95678ad44dde2a51723c4895a8b11568d1464b9512dd32b53bc3428cfe4788d3f4a334c5894a7fb08478fe34c7fb0ac61a2e47e94669aac388bb25d622c5830d3b8a32ac60c35120fd5197c7f0ff37088a3d6a25d623f5567195a54304774ac5092e368a360cd45cc4428e3e53c8d1a23c2c5a61b51a285fb612472b0990db394366a284ba8892f28e46774ab1c5d8bb176b54c8b9232c72ed4e46d375283894a1c5128b2ed562acbb4ad19156874baf40d34a942bb18e86a5d621da851329521a48d8e8d51869c6c46bc41fd2a16c4b4449748d1ac753849e1a22de28d5b8a19da3b5a67ea544baf422cf64492f25ea721a91c7d2e8d558ab1a63fbc44b91622cff3752b443b50a3b4fd5296a1c49a8ba768f152bf4b74589563853d0c10aa755cbd2e2e4bd25c45a363d91b44a5695041dde365c8fd1b4d178a94feb3)
(k 9 14 0x52e1a689419592b14ad16984a542d15dc9c31cb33791530408d8acd54a8b31c296364ad7293ace6e14a671ec11b4b6094aa38b8a5ae42cca5a5bc45dcdc60877305172832b4a9232947b21ac15e89712b15304a56885292b4a9ec21ac12c4b94ab2d6727af9fc506be12ac18697a63863a5c2561a638c75eb04e20e32731e2e10d4ad2a6389324ea55eb0446abe57e4e26a8d63c566e8f2b62cd9629c4494eab8d868c9c3057a2ada2fd2dd7628496a362664e22aa13046092ed17ea5449d5191982bd15d4d62a29d2e60a358e1628b9174488b25c38a3e569508725d6253b1c254975889193295558971e28b2ad4a12a52aac46b1d4ed169cbc5ca127e94b14aab6983b91a5bd2c24695a5b4c1dd832713560c6e1a18252a2c539563f54abb17645a5d7a5ad2f0bb150a12ea6ac111a9a95b55da72363825e46938bb22a8b9b99429cba0eea322d131b22a234a551976234fd4b84ba3491a5422e2aa569aac304ba34c52e5a8d91b1c2be5bd2d1a306363049793c35a31f))
(k 9 17 0x22556b50b52acee44869ac48aa46a12d41a6bb509d422ca32eebe69aae5695156698558ab46c8c48d2f4ab4d6212bafa5c9faad614844ad2ab15ac345a8ab458fe25f350ea5ac652eb30b15a9192ed5649c1ee965d9fc4296b194baf42dd511332723622f10d346855cb62211799a428d9e31d528a334c84a6486c456a11196a5c2a5764b52e4d51d2232d45aac2ac49e228f9aa1ab55ec04608c71a245966ab1420da8d5c88d60b4e6a2ad7a4fc55c64519334fd16f112a4d57278b4d4a2cc2cd5615945cfde2a903890e819f966a111634d726092d1e28b1560cb2de2a8b25de33f2571b548789432b4658e0f64b9833568a3427e47a5cc78c84d5173f2cc9fa5d56bd27e69855a96772cc9f88ba59a71704592e7d549672b78869c5c2155678cfe32a58e82f572970d122ca925e7e23c22c975997a688a5215533fa0aac9f93f5293f5491b2ada22ac972957b190a112aab68b4ddafd)))))
(br 117
(br 131
(br 130
(br 134
(k 9 16 0x142952f45094e8d0955097e698af15f9ca7e93a7d1a430d35391e1c48d11aa14fa144b5275088d48825542469a68f093c2d425491a9f216469a6af17abf218a913ef126e9fa562a447c2e3623c9f13e47c6e4ea1428bb18211e8550c76d65d23634cc1938a746453c6c5494253c9d2214958aa4939499fa84306761533f50a9e3a49c6995229f298597a0d30b2173b1d52b3927e96857e17398d8b89f46925ab914238a544a90ac193a7c14f3f525aa1533f589831dbe89f13e8d12a46a4446af49c8912a29f93a3a28af195aa44fca2c6e1613f274ac2a67e23e36969d52a42c4754e4fc9daa1ac56e4ea727e49d1b9ca3b0b46a86b26f0b92cc10ab394a9cde17a4692b5512b292ed5e49cbb139a792d11ac193ca53e106b50e260a544dc835a84713e6f20d2b1912a5a8b31de6e27cde4cc58c5cb327d070b127958b12bcc19c8ee2e4b53053e8d0c14ab4d1e9313f938d515e2bd2e4fcde954892d13fadc9d3e465275d89f2fca949c5cb4e571103b9d49f2c2bb509622fca70a9509722e4a748ce423e72304b19fc74284b19bab65c89160cac93847d6e5a464284df5b9f8b960a7d1a06f48a9c4f89f48ae425cea4fc774892d4fa85aa2849bab72b2ec0df5b47a7d6ab7)
(k 9 15 0xb910e418b94f86a9729f88c9c5b9ab192720de4fd4e7b1b06f1757e1bd5e214a5058a357e539be3614ea1142b70891749f20d4227c2e8daa0a254e6f6ac749684f64e9f0595290a5491946d2b392e9292d71b10711368c50af3291ea50852a542d58e842cb799a5b1525b1b045adca95288590b42a85ab1da4acc0b997b4d5218a4b64e69a551e254d3578b911b272a53e0af50b541b522c50716a8ada84c12e51a9f127314d34792d1c48d4f95e9513e27c852e84a9b45362a8d0a14698a505ab1d37aa6b21724acbcae8da62927314d34aa3c4552a46cf154abc8095d5c92a46d271e26b469529f5289f15e9512d4f92d4ac9cd30d513eb99e84fae69aa9888a50a547d1438ca450b5425cfa46ae445937404b9629aab31a64fc8b2be6e5c88ea8541445aaa95bcac2e448c444e5724aa965e4754e1aa4e5732f172488d58ecfd6e1532b0934a8952c54b394744542c507394a9531b0c5234a4a967295bc44a96ed55788e83eac56f4916e26f1923b0b529645296e6d18a9585298a5d14a629b67229491304b18eacc52a22316560fb1912e2c5070b10652ab28d9ca551e2147891e5c8b925a343891a4e5192351e931531111a42d722a48d788a92730b8da94059b0a35727892f2b72d2b73f6aadd3f1713e296522026f2721be0242d06af116202992a4ba10680aa4debf11a0e35b29c9393822e835b5494985a7e3627c9f862bc4c152ce62e27cbf0b15797e650834f8a7378938b1405526f5fc6cd58e8a72e43c55e2153e710b995aa49685cafc5ca529f9fc9e22bd))
(br 142
(k 9 14 0xb13343286594a8abd1325eb541be4229c8d205a235429d031f14e959bd7ac516e46a3666859c9c56cdeb76a84690b42c5c3791e42c8d57c3429d1ad10de57aa42050a37b342dcde45c85b451e1a28bc2d5ea50b39381bd6686abe1625caf5b93f09129e7e6f2bd52d59ba840de5baa4ea468af2a49488f2bd3f11f099bc5c53927948a727e83a286f08b58a128f10b24ccaaf9bb454a15e25d4e812cca910952825c7947a9d1ad16288b91740a944fd06a922e13e4194f3f548a986faacfe1aa16ac641c4869a33716ea7508d15888d43422d3f3a90d1cd1b37548d129cb316686adc2153e6888540a842dd3e47da226f0b2de1a991a2232751968a10d9f8718d9d6aaa96689912221532b30991ce6e8d94146502a915e0ba37cdd522529b9bd47265462a68153b458a28c5966e85086aa4de09f37c6c58a230d4289728ca932d5440a2227ca329e4e2051185858a23550cb4154d1425d1228c94875a2a5ca92168e214a72a4de2a4428cea9a9d02c55eafc5088f528972bc2326757a9c57842a854ed515e4654ec58b82050a47c856aa861a204a70e6409394fc42cdceaa12944fd6e57893a7f0d0a1489754ed523e2455e0e675122815f94ec55489913954a344c95e12e755488d53b1450906142835781ac6f9ca04735388329c3a9649bc251f47a95a2d3)
(br 136
(k 8 12 0x8d9dbec4bd3e27e2e11e832e656f10a97d92b788a96989f0e2b32562329f8ba565ab5145788952d64ebd0329454fd2742d557e27e96a4f4512b5f9274fa15e22c4266af27cbb4b8af2a507194a89f13f5b12e27e49e5a694fa542f4fa2bcbf27e93a7cd2162872644b64ebda2a0c4688d96ae56b0d25e3797e43423d1a2ee4e955a90d23c23d0d5a88f5154a11f454352a9f2ee325148ca3df610a9f0995a94a8f0516169f4288327d6abf13d5150a52a9de2cd0b547869a3c939a6975c92a34c2a67ea723c8c9e25497a5aabd063ecf114f2d48854bc4b5152fb090a572d4a97a975d82f57251d2a234715acb440e7a9684ab361b190b33893f4185ecfd1753bc45e92d4fd514693f4b63254bed3ed5)
(br 106
(k 9 16 0x12d5a9f669c24789a681c55190a12cd2e15ef116e4c8b7a6b4e562bc8f12d4a972975d82dd425c8714aa5c5092b19142f14fc845090d4888fa5c4b4d38697aa725a789a6af122435426fac90d2f4b31668f29c59a56af498789a72123e2451f032cd4a166c534c5e88d86a9c969e2284bd2551a17af1629a6afa386f29451e3e379f6789c428f0d17251d9b2196881c55f629de28d21a1430d4990352c653e08f5289150c0c488455039ba45430d142b3050c35219690d8c86f2cca711aa178a7d6f290f1465665e851d06d317628eaf41bc64222a94a84509274a522d31771986c2c86a5a2bc8f958a94653e1f71522a8491e106d357cac5488f20c66a54a74f6329f52869964969a614f154b5e2911194b6b6464f153a7d6e2849115248a9c2428ab4c629a72d8fa5c4b8f14b5221e30b2a4d341abc788957d89529c83af8f13ed5226294bc52d5ba7e8f17)
(k 9 16 0x4990252b14548a562c542052b0d0cd2d45ab4c4688d4982451aa709146abd02c594919126acb4c4651eb5588a72a478b157a46423caf7d8af69c554b390f5848a6bc4d38a869c3469a0494a963e57c8104092af558d647a8958aa947896ac5478f54348aa1aa925a789f62048aa966ec5052a862a2561ad357cacaf8be1e2f5548f1629a64a4794b4455f63165a2e51569c7d2e434f51e2a905978b142862ad357d1c869a631447c5478bd49f91f0d3a8f10f18aa944a63278b1522b705c91f5f2048a8977ad6417a6696a7ac7e522d51525d73479682e6a2f50a72e4cf157d85ac3451d4b15126ac94a2e4a7a3bd5e222af15484bbd48691eb527e948f56696a52bc56e086ca56eb5334a58ca7c4fa3217abf1325e89f52bc6421e2a50f134c8c8af789a75d5299ad105c91ed31064fbc54a34c20d4af194c8457841abda6292a551c4a52f52a7de3178a89917eb114d688f18bc5434cf117e6989f295e33f6886688346bc62f297a89523eb511a46457b4d2a254bf1168f5a846cdc69a56b2b10de22d3f176459829fa551e102952728d578c12dcaf1063a9bd6a2d445a341d44fa34de22d6f555f820d1a3aa8450ad4588ea55522956984accd3f8cca451d555f8af09fa164293a7c9ca4e21642bf78af61b0b)))))
(br 139
(br 79
(br 125
(k 8 14 0x11b4d41f5e28d9fc78aa49e8f2579394d53d8da344f54ed3152469a62651129452a9b2b14d52c6423d4b3d929294d425632698952e66b1196ad426b591f56a4654a4689a92b2d2568d05724d6a29ca12cd4b3d8d88f2544792a5d14e8d5583ea5a46cad730510520440cf1a6a963241552262909319f9318dd7c3c67e96c6432c67a3d451a2369527e90a3627e8d9b5e2a511e5589f8e26d5c8a707996ae5e2545478da366af514623d6a5482eaacfe445471eb351274654a3c4659728d9ad34222a39f56a32d4b3d3c845525a394b27040d349ccf54b1910214ea52e4b28d0ba29ca52e4b5368a50d6cb11952a9c7aae51b353394f26a7aa349a89fa9d533d8d8951fca3c9d191ea4ac40bd573359688c83fcf63627a8c99d4aa769b5492a0a6a8851a25ca8d2f2571b9a89535488c148d94e3c51b689733546952bd)
(k 9 15 0x1352f455a3278c0c19cb746e4616f234654211b3511a52a6b0378895232850f242a3556f508f49d1b9e878a945c9e28d9a9352dc46a3c2d8f169a9673051aa7a84696ef59686ac24294ce5bbd6321199ab3496a6b0d0a53f9524291b9a83fa356ef57893d12a1fcb75287abc51b3511a9f91e498f1528d55bc760b5b19a6a8cd7a90924a86c2cf55a83f8a15bbd65a13542af49aad4d51aa66c949a90a236855e834933355ac3423a8523aa5858a55bbd5e22f4419e2a52e6354a54494f86842d648da967b271252e87916a8f4994b0b0773d64a9e8f50b52967b71ad8792943f92d304795ccbc608e28fa7cd46aade0a16ed521a951098ea94295112ea1ab50d5818b521492a95e2cd8cacc319a226ab54791b26b2d7a897234bd26a5bb545e93586c8c434e24d50d3d4714696eb51ea8ea1a6ac643552a35506d3849191aab72369524e17a7914a972366a5bae42a5355c885174468f2934447aa945ccd636831aa5c8e28da3225d1b9a96eb316e28446a948c96e2966a22c5738ad48e46411a9360cd5068f82cac2e5aa42d154d56a26b1591847b56320d34665ab517b0d0a8cac96a251a29da60818ea9632d58482e51b0342c46a6b2d152304a99a8834a4d552c64a6a329a86b51c8deb1f04bc654a465aa3345091a234cd8cb56061aa5cd6c5b9523446a93d5cc0d1b230a54b91b197a8a52a48d03690aa5508c146845982a541a3c46542235830d12a20cb72a54a3048346ae41e4a915e3ca856e88b560acb))
(br 87
(k 9 16 0x43486acc4b50d2d5ab1f16a5297a6a90d45637371960ba46aacd54363e2348a90d54c6c5491acb9bbd44356611a5ec366ef1050a344954a40b15f60a53b9354aa3c5298ab318a5491b23d2afb8290d3143b8d353b54f1a3a445e9199b868af61a2f452a4450906488f152acc284a55997a234932dc4685b9dcdaa548846d6458a95073714a11b3529506cb82894829c839fa524a5228146b149f89547c1478a7a2ac69a862a26a6d254a98293d92a95f73911a20d7a2d44dd1e2c5968d0f1a6a5c589aa2851a837a85acdc3148d5a8d58ca0c4b51e25a9aad4c511e8d2f66e18a5bcb4bd6a935464b786a5c5a98a6a8d586b4e1216a62accbd34c3148d9aa225b94a5985bb149516e6292a9747a442e97a1fd1a12a5e87f46c6d0d3c42c52a46a3e6a29a9523e220ff1b09ece4fe8f0fef1528f10c12c52a8f49a0e0a11e8da542c4814a8a92551af526e8d91b7a91934ca992935142d38aa9434c47a352ab52364688da44d124af1528575e32540b142a63620d2d78af5f72b0478ee449a24e632a50a98c95d3bb566e3461a3c42851a5ed73096689074b47cdd1f142284d5236320a723e6e23e568d78c35ea02dd4315196979b8a76993726f5d196978ca94484d12454a4ad3746b1434d324848152922d5848c52945b94acb08b2a51a5e87923d2632d6e2cc62a16771163bd245b91a6d2f465aa54b370c55991e2a4bd122c5ac848942d55b899a2b3746cf152cae0b1d)
(k 9 13 0x3d49e9127abec2a5eb1f0fb3c4ce27a86c24469e2f53ee367f0855e8bd08d8c93578b16062328d3343f87f34e2a66a945094a409520fea5119479199fa04ced57d82850a3ec369515ecdd1a1fd073f18a295664aa3e0b3927e4788c92578b14465564d5e2cd818b1294c515696877469a6d58487f27e8fa7a8cb141e27f0ff151e3195291988b345491247c4a8ff3f3bb55f646c62952469f627b1b3fcfc2566a2e8951b54a8f82a444689faa542304469433f8c8bd1374787f56e7ef578852aac4294a8d0ab3b823e6e8d68b14688d5294d18fb4c3444de7a1ac7326a054b19848bd152628abadcfc8f18a9317aa582c74434d50feb9828b984852c143560a1422a51b5b8690d4144351a236b6f134cff1d10e3b840c24d31530521aa7881adbc4fe915385cb14d52845c94a285ab05052c744754a913fbc5661424e56b3f0b58492b4760b2f6589bad4a126a58a5a970629aa971355661ab58490d14a4b9660b2b0a718a6a99a86cdde250882cb41b58a6ac252e9120a19a52acc4c9624fd4a46cdde250858917051170b14a629ab094bc751eb7)))
(br 95
(br 130
(k 9 15 0x2dd352e45b8389328f2e66ab508d559422e4c5488a125cb79585ca350b2dd3f0304b9cc42e024d50b38a3d6a12e991295ba458ab311a2366a888af1fd0b2e85c9ac404919acceae1559a91d9fc6c4051aab202f1438b94b8f111ab95baa480880a1d521e3014c82166a712228d11146d0ea90f12e66b0b4f9293c4548fe85ae52ebd2323f96b0a1428c24bc8d1a5b8508c24ba728d8588d08533885a14ea1598da728546a842dc8596e755090b234b780ad4ee22c8d1b442d425bc341b5424346d4698a6726a2c433a851a628b12856f2b0672dc99458a73685b8daa708d45a8d8a91819352030b12e25d32133350774cadd22c55989c9d4264b12169ca46859fc7411b509d4b18685bcfe561330d80ad44fc7d519324ad01474bac52664cd16436a20fe914e5195467e272a8c349ca3221c588912c54132ade3b3f8592b2a217232aa29cc8d199fa46062735554450923594ac5c55148cd44d45d438b12b2a0a72a1544df3f8da35524ac2a4ba2349faa4de3c4614ae6b1b1019ac2c2a49923aa725c4c899a5ca72728eaad1a67588519334ba349906f8daa603235ecdc4cd0b29c53a1542264509b60643441ae53e4d50d051906659b9733f0b986b4c474de9585389141d54b99a90b106879fc6d5228c3aa852b12e1d5424cc0451c0c2028750932b321a2c50628d3f9591b17286b4e02a9085ac8851f6225b8809866a14f3a8c30d8585b8cf3f26a86cb4d69f5a82dd4e911b44d532b30a39fa36175e2a9629012368307b10f1b4fd524fd0aa72468685a99c7f95a3a0ab511e2b51fe02990895994e5887f29e5a97080b151d4691d4291d40532a321a7892f28c863c4b99f8ad98c719687110c1cc8551552a726b0b8da7d7b27)
(br 136
(k 7 12 0x24f2d4cacc46878cac93c0eba21280a6415cf24c9725d1728d9aa7c3c4b94fa02a91660d22aa65064f822461a2c9c8d80c3426a878685b94e4fc35324ac9f5a84c9e21354fbc64f2b818b31464c9532b7d90325b0d2d44890246aa602cd10ba296a4764a11b9aa7df64d6024d5254742664a5a92d9ac040e2859a9328e90b78a7e5e0287470cb554ca0c42a7e1a56cb995bc455636224810c69996c064ebd)
(k 9 15 0x4c90254a6abd0aca15354c9628d9a646d3713f42a9d7b2716250a662864208569a842151ab1156234853faa6360a746b44b10ea464d353a863ef51661473723eab688851024dd628d1239bcd44de4268b157b0911f46d5208b54cdd6e0eab305195502a1145554eaa99389ba3440932b311669a361748dc8d32127ae99502a9628a94d425c8daa646c519a4ba6a6288b46d532f26e86c7c9b9e21bd2531637275ec04163354a61a052d553a9dd422645093240a8d53378e89f902a908386878d35294353e4341de6ed18ea642a63ab13e8194819bc744dd533513f0309493f52d398ea84a380bf1baca2e3ab19bc3443a8e2a44d55347129339533903bcfd3954c766ed146853532b31274fa03030f1a691b3505cc051a26a93bc493c053211aa3cdc4dd2751d528358c356a0af4895281068a025da6a642529badca326eab818ab68a3426527598a3688ab49ca1a3651cdd531d628910d1489531d092a6e78ca44dde335489355055226f1d50a04419358d8d140e6e47d3f1073551c3d51d68cdd568d26a237471073768929868949572543493a7e064a52149c8688b13f5b9dcd18ecdde299668405450cf55939394066f0d13e8086726ea6a830140886c052f10980cde4643509a3c942bca90f2a32acc59b85494655cde4612e51cdc4de8a3a90af1a3c74a087899c78a7c1dde25cc065e2032f12e3c53e6728d1b9390d213470d14484c9dca378c7497927338812128d22d47019bcd57b0b)))
(k 9 14 0x8c9a69f48c4d632fb1434667e2351986c246a9235e8d16993527a23446a7e6ad5334548bb27e6abd7d90d80c44234c50a2c64d35288d62b4612156bd8090934d190a95093f8c98213ea169bd61b1d097958cb4fa5e1969f2f52b84812f1934da26a88f2ad8a234c55ec245ec063a2d4d310d5a9a70109aa7d6a12a53cd57afb8883550ea113f9b9214d50d8c8d513f35112bdab8f52f49bc36368311d68845cde1a8f236354c52d66a9082ad4b1d11d559a6f56891d405412d57a34d1914280cde1a7785abc266465a9032928e95ed5508849cc8e95ed53142969262ae60a1425a8a16a885a44bb82888ad4a48b21748d9a915444db0595c0d1e13f0918a6697278c042e66a2e445cad53050f16696a2943c5223aaa4a11e29f6a92b0fe9f82c0d961036aa841fe7a4dc8f36a3a24497628a923aa16ac156618a6a99ab322229c8f4c96b0d1663345ac3622234c5182a58ec04868cd5982cccb78b34b588842e6e8f1e243542b30a52a4a1a887f9f9194fb2dab0306f23d4260891285aa1328f5a8912ed2b176a732c2948d3f91e65a567781881972868f19f8488893691b3f6aa9c43602cb548b925a1c4f2234a56089369a3c788a9869722b7355286d038b4d5250c35aaa726a2361a969034d4f2cb4f86d27b350fe3c5233f04fa44da3c63a7911d2652e26a369e496a5d22c510d50844cfd52d559c164eb7))))
(br 125
(br 99
(br 118
(br 131
(k 8 12 0xa94fc58a3c29d1a4aabc5c9522a4a7468a711ab911ab10b182a544552d9d86f82aa506136b912337a3ea93ace40d69551a7e478951d4b1139afa8cafaa63f2b05c96253c9c53c651e2545c92aa3105218d6a911546ebe115256733b9fa9cde25229e772709558c644baa45362a23ec69cd7e3e4a49386f5491b0524e4687b54ced5e910fd4b8919d496a05362a67e26d772528aa3258d7d1ebb1057e8795d88aa0a8d1d5822547aa2a8290553a3409b3cd1652136bb969278288d8a9d5721d42e8a742848a9d1a344eb055487d0e28890560a1498a2296a5449cfd5152d949d57a9f)
(br 143
(k 8 12 0x952342552eb12a44d95f4aaac4c4f2139af915a3b044dae54625a3451a1e5360f3317ea555657c4b9363f50e454d3afce48aac2a0d1c8aa0ad1549d4548b110ea94a8b925a609a6b127e51e5a51da6a92bcf61743d54e4d92b3914e514cd3d552898d87aa9c2e8e612b199cac51e830afa685895e7b25c94b060a5843064e54d8c21d293352b19968892bec18d8c1135368c1af9359cc944ba4660c16060aba6a54b909fcee32306be254659ace454a32469319693721e3623583478aa441ce5a3ca3617d5e48c8a91b44a0aa71053e91b3ab45521131b112ab25c25e3244519449e57a1153d48d36c6c9592d4d9ea795c87aa4b0312346c5423d59428d146c15829f)
(k 9 16 0x2ac9fa186d20d5269c442c51e418b12f4a99287f13e41d1cafaed2b190b109dac4fe958c8b9262957e8b12e51a2c5a62ad114143fced53150bb54945334915982fced4f4a827ca37e95227ca93f977050bea7c55720f71922a20c918ccec244ee44d154f231222a55f1465f2bc8f9c9152a53e1724496641aa49ca527aa543d52a5f1468f046c56b27aa7e8e27cab122b10a6b916295145918f5afa8ea93f89112255906a923c4f90520d52b915f1e483152ab2f8a936a557622482cf466952244ee44d142ed393b8cd5dc9cd7e3211acd44cc49a935afa523060af553c6c27c5d8ff5f928b329c60a7c959764faa642176539bc549fc9f13e672465988d609232cd531b828b913e95a542e6468d0a79f8893453e3455f4334c2bd66244bb19d2146e462148d254892bc829b4ac885a2a0e7ea988896868a449f0ca95a19fc5588f5888923633bd54e304cd57a34538a758b4c344a23460a0ce7f27dea0cd48976872e2689d4599124aaac8894968c169e1114499caf9daa62b371525d8c14f89f57c4f4c14fca42529529cda4f8bb27e622ec831729f9189f1d582fd8d8bd13eaf8b12a50657a54a3a9a20c44922af9dabf25152d58c8b12a4a7152589227b25c0de9511b28cdea729eb9488a72ec9fa0d622eda24fc8c418a329caf488a748d3ec1828b12a45c8d1549d423cda8d825d2a47ac4a929e7e28ca760a443054e4fc8d9fc60a3d621fd528326a1628f968952e41fd2ab1106a99faec96898ae4d18d868aa5a617275235829f1124a53b235224fabe2b27)))
(br 106
(k 9 16 0x8fa22ab0839bebe8f9254567e2ac8d8b8f14b48d88a9c245015383f9d501599094048fc6556245018b8a7202b323696a3e20cbb9faae229515613f3f539662ac8fa7ea72ce521a69691b151272254e59c5e8e1279ea5aa74083689af11662254f179a88d33466a02950fe1f46d33536bb1274d517af92d07119c6d41e128d4f846c245da6b2d8f83fa448d8ce9f0e24f4fe4daee7ea727eb391a642366a26b3d26a8d1e32d0832fa3ecd9189b234a793e8f8919fcd62a11a206333f22a25e329ca0c2e90541cde91113011198a9174488da3482c9d1983a7d4e1363ad3c1be5a4d5192ecfc41a02cd59a847aa22544d3828910914c67e6734e2a13f1744446425d23055393f27e4550e4b94e911059fa3683a7d425d9e93526a5509ec6d4f111224dc98a7d3953c545652341c83a9d23052629aa0af54691f1e248c55072b25ad2323e83aeea247c8fcfd07a0c144c6260db3914f3109fa3bd44187f53a467f170912ee9e20ea74f855a765388d3fa0c9f2ec3f93b53a467f1196841ac315083af88355c6414e679ca564952317083cb43fa6ca74888dc7c91cfd071166aa4468424c28d25a8d8bb9f9c5561114268e113111e284c8d773f111959115da0242484a0c25e12750be41aed0191c7d362345da5d1e2228ccb49fc6c8cc2496a3648e7f5513749d1e2472d10244c263e465050514b51944c4426c78c64be224df239faec4d6128d92393c054e45d11042a9e7f191114660e4488f3cc0c8ca0a20e8f3cc9c38891c1de25162245c368e31198cb42629b36a0e23280c8ca2a631144c6c14e4d468791852a26c46a6b1144c253ebd)
(br 130
(br 94
(k 7 13 0x41d3f0e691c9c41cacb04d625c8392e608be57a5493a3ede48c8398217e46838fcac539114d8b94b85cc7c1366d8da9e4623693d051183848d2753a1429e461c6b29560a7c8f84d9b67e214992549b918b112b1183aec48e3e8d9233064f01)
(br 70
(k 8 13 0x41d3f26a29ca937c9c3f8a79fc8c888a73787f06f9fa9e461425c8fc5c9fcafb1a441bc4b509305628f2233f3582a67ed11623055e9512e91952b93f84555f5f22eaf8af95650a0cbb59206938975c85ca462b350958aa125cc441dd424194d4b52a25d73238fcacaf91b9f8c1938a7454ad92b0712ab911746e7e4fc918a88d9be0ea91724ab06b222b170ada84a7489ea4555b5ccfe6a0ce8da9c5c962609fc2e4fe2b31b1726753cfe47390a929e364b83382fcf636a18a85c92b2b26c8db45821ac28636a724e8dac625b6346cbb1f838a9454979a85cc5507888b947c7f09b4663683a9e469f)
(k 9 15 0x83a84b111f9593e27e369c8a12e859aa42ec9f07f9f99d52d10aa69ac49f93f37a6a4ac9ea8abb4e646a17ea148c85998241cc1579c42be565d9564e256c1344609a317404fe2bda615ea914e54b4c690d348a12b10b13f93647d2b698d145c2a98268d664f4d369510a927ca193cfd1b1725393ed320e41843aa51946caf41d421533f34d2e5d24e5365629a9127ea127e83ac67249e026f0b18c9194e64f233e883d64692c4548ff23444a8a22304ca23e0e1fda25d0d14b98283a7c488578da83c9c127adcfceaa950829e83a44bb2734d822a29a9a71349c0da6f48d3d0758ce454959938d324ea7c54fe4fcd10b3a082ba842bcfec1346b3271a21aed6d3b78d35ac0eb694ba2b3548e3f2b0a91fe9e4d43ca27238f88acd52393c04175351362564d9a23fab947238f868a6c48c889a25d2f85d36aa67e0ba970d11f93e478d12e9b5239389b0baa983aee5a246b107d509625ad231f4b7c26567511e57857182589fe7e8b8578393548e3e8308dc549748c91c1d424d52347c9741da211b3f975829f1624793e25c132a13468b238f95928b2383aedfa95)))
(k 9 17 0xa90b99c93e3aa845989f53a645091e26ad341ac40eaa11a20cb015ccd50229a3ecac6891583a7d014c8752566895983a0d62951a2284a7252b9429594653915983ca52a20f4d4a43293e2c673598a84b8cab99aa3406d9fa628a99d1b4b45d46896d8c235723f44293f4b51b50cda8d50ca50212e9fa042a4f19f8a91528925c2e4ce8d9b6c68d9a825a95589fca90d12a65a8aa34a692d3f4855892d12e1fd66fd3a8545e34d46cd6562845c92d29a3abf5424fc968b8a5dfa959aa041e4be4b833cfd155089acfc50a6a969e34d06750c55720894193f3f54a3446839bf4850e67d234609158da5a5d4183f92e25d1f2d017d2a9712e8f7e88f1fa9796974eab1a3bd417ca93a8928afa6cac4554e914c849672a12640d7395094e8d1394acbe3f84bb4552599d446847acd02919ab342a48ca565a19529053c8e5285119a3860d352395a02957e8389751948d2b11e549417ec041068f27e4e4fd5229c60a3dfb4792895224789628f1313c44bac51e830fd8f95e5353147cac4853f9888f2e4da4b93144a7c7e88f172fd32832a3de3019aaf4549568c89f976712249f9968a0f29f4049fd2ca1a32731368093e971192faed2a1773f46481a325caa4849064c5095d93e8fa6e4a47d090955ca122ad342ed01a793e8491f8dcc4425121124ba553e0be954c5095dcfe6a11aa311aa70654085dc8d0a9b13651c9aa9d0607f9fa0ea70da42a6d76990ab4d945495154d54e23c4569e22a5d9f9fd669116611aa74889b808af47c2f68e196ca47ca71fe473f41aa4928afa685711f559534741841e5a41d3f47e3269488bd8089902fcfe32ab5da559b11))))
(br 95
(br 139
(k 9 17 0x26a6ac9d1b0fa9899b49082a5d7ab908f969fa25a8151828c971fe6af1354b99387f8d8fd69894a4a9aa0a3c5292ce9a2a65ab51294b946c50b940b5425d6254bf446cf19a9aacd9c850bf443aa43f54254c9c4c859953251ab150a996bd454bf6367f19a3c5fa40893c944991f2d246fd5ea8c2f5e27e878cd5251aa66c5478929acbf4949aa2a5e2f59f8a12ccf21025eca45e8f540b545195258bc4549630796a5c25ca32e5aa7eb4e8e750da27eb9548ab68849ca478cd45863624eaccfcd39c81fe36a926a3facc5866aa8c8ec70510515315292acac7358d865345562b29aaa5728d7e8d107532acc9a868a4e0a2a6231b3c49a81fe5a4d5995e2654e81628f1039a363678cd49fa064fde2455358dc459a19a53a05aa9116a6a9662ccf2197292e4d525e658bd354f32716a5e89294cf540854bd4b510288b14b1af5e22d4bd5c83894c1c4a62d8c75b1971f6acfd2e3545e9ab2711224c8993cb45e88f206c212246b1488ad42faf6522f57247c576acfd4611eb522225d02c526a8fb54bd1aab19e60618a6a97a7e96c2e5aa5a8855e85f468bd7e94729d52730fd314ae23483af526a38d850bf44083ec56360fb1178b14989154c636b50a38f93f25e8e2454ed569a7c1a634cdab99a8b98a92746e0a23646c445ca37055a94d1568da34fd6282a6068dc459a102a30b32a93d167353cc9c3696628caa27b234445086d48973353cc0c2664e28d9a2051b1b13e1425cc5502d36a90324e7891e7ea5c4c91a3aa8c35546552821b45ac9ca99e8a9929fb1b06515505939fa5582d53223d0335789252cd318dabd7b01)
(br 131
(k 8 14 0x2345c9670508122ab954bb414568d660a4b62228dda5354516a6acc4b209928566d50bd5a84ba4ed122b0350952ed1665897a3b55259a48fd12e40bb425ddaa90854d94519c5f4b90551af5732b2921fabd9f8bd518fd6991512ebd115a4acdaa5248d972a93460a0e26897a54a5c4fd025c97aa326228aa12d6524fc54cee2b03769d48a8b14a5fa2cd0316681b362246c46ae462acc1468d9485d48c6f0e2938db460a6aa44388c5152ed408fd2f511789192335b47daa4442362aed11f3ec14d55c876a045e98b291da5eae5462e4fd0e64fd73050e69490545572ed23e39b564e08aa8a819fb147ea2a2a62210aa12d6522d4672628aa228f9e572ed24ea88798f89fca62a31551888b51453caf63248d1184b560640cbd056d433d8197b2917a54d520e6a747eb2498d191c16369f)
(br 147
(k 9 16 0x59d35292525c9e33526a2ce5278b14629722e552688f14a4c559bf459901579e2cd0f12e43ad15297e92928a3a93e80a3c525014bbc44bae66a2bcb992af42cc0e6c55987368a4429c7162a7e521225a9b44289a9b56a9f1015aaccd106d4f89922602bd47923046a45425a9b44483894f3f368739181435b399b66a9f053cf64695846d54a0bf66a9faa49a9524056a2a449a458ab313e22424d8ab313f2338996d10892cc4994f234fa02bd8d87e91aa92f5730517a549024f8153159da172b17a40a7e925781f52e9f13eb52f6524fd2b20abd0db03050c54da9f5cbb44991576828e499c52e4044f36c249d943159a880a044269a9f0ed405464054228d02214a34fa245096a2129347d3e425029713e3c5015a9b60610b51cfc28e172b262414da1c512465054252e9f0995a92351819e6b0b12523e6b094bc057a0b5216bd4b90b4c84d335426725a669255e850c56927505ec6509a387125d269f0266373d5a897292a166819d32b52164d612975ec0566d5)
(k 9 15 0x9f4c4b3048a034759a1c5497aa712b629ea7e8a2cfe0a6888092305355667f0995997a41552ab83d60aa9218b31453d60aa93f87e99a7aaa4918e2bd19ab30895e8a1264bd33566d5a38d53143d60aa911280af54e671da82816a6697b258899e5608159b15224450519ab3236bd80abc8893f829da21da242c858ed35513471da629aaa74fb4c1729b2acd62acb31daa93f8559ac509629320a92a722cd222660224499b39fcee3547e99a6a8bd354b54fd541b60a90a47390b36ac050e0852f4c5aaa7c76ce50153c0c829018883ca430b062a7c5ec065b11202314bd88892a7c4faf5ab09a584c53e5eb5451cc54f89f5ec2484c14929722a5221aa5ebc44968a84b153f11149a2a526a8f12e552149a29d57a1fa5ebc44a5ea82ae53f0b9f8ed354516227a9da82aa431622d1698a2d442e65624b016ac252117a78871494a74058b1181a5c28d7a5492e1055ea5d72246a3142548ed51ce43b6068714668869bb55347068d160a0faa12d4a9768a2b4e5e142d59c8bd152d1a3a5cea11b66c447e8b99f8972e6570526a9486f13f25d1a46dfaa912e539b60b030870969782b452244496a370509791c0c8191148d4620a9aa255e20a8f20ab9212d54baf6020ed53c0c0ef3fa38ed44a8c46d124545aa36518a33bcfe8e46cd553b4c889da5e888b1450bb5022f4b525ac50637697a7934e5208d5a9c4399f57218b3f1039aa327923262c24d36aa5d3f1f))))
(br 131
(br 79
(br 129
(k 8 13 0x2040a78da951a2368d62c544847896b296285490a67151a39e51af5033a96723c48d0813c54a58542f594bf44088125ef133a12172a9040972511728d33a12c58ac442f4e24688da4cbb4d98a3148d7a846ca62a152a12462f6525f17a534fa2f68a710bda2a5632464464fa2a67a0fa42d157a294b94699c8c9e4136a99ed462228b1f08da69275ec8c3157b1184b540b9306a31b0f22d8a9945afc6c9e1422f9735f33a6c2347952972555825a94d5146aac73d47d4327948670a4a86bf292729882e4cf5f4fe528d0674fd42a98a89faa454d462220460c7c60943150f2234a5608a4d1543290e24fc94d1d4e4c5414ac6c3c9421e52a21c3c943298aae5faed)
(br 141
(k 8 13 0x176bd2563c4bb5eca42d4d50add3de2c5968d509329d4a4c5aa8d252acb162a4c4628a10b52cbc453a151b2927a4b552d57a8a7a8f2d14a2c24994e8d2862a7894724ca72550b297ec5c28ca9afaa63048511aaf2ec468a72ed0a344bb0e6af8f9742f4a92be3e539beb2273494ac216b3172529cd4d261fa491d423e953aa442ed7ac106d4689329cbb7ea845e91ad15282e4bd344ce9310a5494939a9c68aee47050fd10a1c576bd15382aa67e51c51d2a5ca8c1c47aae526670e22e5361c56a4b541095a0c144f4e32950aee5619d410a933976752f48c895214e228d1b290ae5152b54d26515418f83e92a5650aa15dc15a2ed)
(k 9 18 0x91b4482a525464622a7976a232b0ed4452948da241452c2ced25a7ec8d11959119099c486324a4f1242b985896cac4b6232162a5c889da314ed45eb64151118b295d82362a7eca616415113b430414d4aa17e88d62ca63e0a194c2c4a616f525212b2909594c7e2efd216454fd4b62ec5252ed4088a9faa50bb62c449d8fd2f4c595c2de2af0b946a323b45c9ab11415175498a3c47a98a3d5fb2917a4b44f4bd94a5b454258b110fd949155cbb4455524b5154258a4a53142632d5a38c51527e98a811523b5057e98ab9232628a0b1498c665a84b563e2f4a50952854a7a9da4a5fa8114a7a8a17e88d0faa52f58af11ea8297a768f51c4f2294ed23582b98590b23e4a616fd23e1432985bd44aa52ed08bc7d0b2d8d6c50629fa6b528adb162211a94bd43585f1c4b6c585bc55e10ac50529e5fa1234796a542354a234f53b41645330652fd4aa047694a5e876c2d6a42d1a8f062c468e1da82bf43eb163e1db150f2fd85ae5461361e23c4b990d354a0792854a7d94c542334729652d514b0520a2544da3c82a5ab95a8b53c4175e33d13684cb58a10554cf52d6a92d1e48f3c484b557b110479730b2a62aed5dcfc9493b1d4134ce57d349083ed8e7f295283c69a20c95a0a94bd12a628ea5297b297e885a94968a55eb444aa6e4dc294fa46ca5a2731760e65dcde5611aa32eca568a3c37867304a1528a0a9460a5b5995ae60a142609d4a54545d8e705142688a0b460b3712b8a93f304969834182ae4308e260850aecaf0ea42b043398257a95a329768932531f1cc4257a95aedab27)))
(br 87
(k 9 14 0x34cdad14fcb52869daf45991b5e91946c94c9da2ed2528d8d193c1449da24667e23440b36430b0b31674d52852b447eace5223246616b315242c4ed07195290b1bd2ad17691b0a537ace0a3f55912a6684994e8d62a04252957eac4acc14409a247a9229b154166e1fa815394311f0b12aa14ed050818fa76fd41a962f390a0bd65a31452942d38a893292505294aa95fa3d42948d948a10be50a569a66c545054aa285e94b4d505e22f49594bf61615268a94234bd218a137d640c1284ba950a14a952a58f87ac6c6895236a9562194859ccde83828277155296a5e8498e73b6290b3159b370859533b4154a5a97a66a0c21662d34cd8aa5a9588cac54a161428d8b8b33444ad352912a12a53ce54b177e89cc5c2062f2926e9690245de31162852acc9b94ad106b47e5a7ea54688a50868f9752a8f8290b2a48aa0a4a494c1519529154dd1b233294ab45da910fd94a22294889425d24e0a19a62c4642444ed1429ba3705548f53f4cd10221c9966c44629112569324e8d9752b051291630521cfa21d1b4a52aed6882567f1908178b148dbb449d1e10e6527e838dc14829297ea4278c2d7abb)
(br 71
(k 9 16 0x1da42e0b2b105354fd85acc182a58284a582a576b4496a2a7a8bd29496895949cdfa2543f519a3a52d116a3357a232a56899dda2cc7ec5c52b444897a6899e0b1b16a589a2334bd4d85eb544a9a25ebb50545e32344bd2cc47ea7051599cc5dfa16252bf4f507eb054a5a856652fd58a54162957e9dab3106262fd3aaf61617a68bb42544a9d657052732f1fa82a420c13abf5665ec2e4e9719a1d4a57e9ea2344694afd335051fa49d0b3f60a76a42414a58b9d4768752960a1faa58ba452a234cd11a234ed3354a670cd52a45a21e27ec5c7e99a334b53390b3b4eb2b5ea8c4a5398aa32162529eb2912952a442556219d4b397e92b4545094a1d56a48ca494c65aa246220f58d8711eab94d85ace64f29252304b19c857e761226d1d68eb94dc55111421cd4a2943aa54b9959150f250ca5222e4489545c99e72fd76c0c2962a282a57e9aa304304ea932d4a5828b514b291ab11819052227a8a48754acae0aa568b4c82849d34a6c54ed859a62c50511b58bb5fa446421aa66c441c436ae5362531b7ebb6064a4fd4444dc859a67ecad3f4ac144a52a12afd5093f4b45520b1b58bb5a216aed414b68e29b2428188141425b6ba286a9c66266c44ed9fc6482bf44adfa908ed9fc2d7abb)
(br 83
(k 7 12 0x214cd09fa051ac522a12f3f34dfaa5172215670514a46a5e215661724ed033f54bb4415526988bb4e3e415171398294776aa488a52828a92f5114a68e8ba5c41552d39fa0c3562220488b55da82846e0a46ddb3f5991f0d52ea22529033f8b86294afd23f1518a66c4488a2a94911979154a63eed81a44356221aa5d829da90882c7c4d95293c8d2111b76a0a4a505113116acfd7a0f197b14cd3b606bb)
(k 9 15 0x22a7ea16769ab314b52912909369a962f391fa68a4218a8c9fb2381aec2230348890c2e726f06fb592976868aec94d4e0a4ac5a85ea6d2a668d112d4da329508190a52c52faee22232b51297ea32ed252968ed16b29a884d8df2d669091195ecb53117a5aca4bf11a38949ea1aa952e6622c47aca435553312fd1e2e0fd789aaa92f4b3081949aa9522a7a88d82888a5481a69054a5fa4adda5eae45887ece45362a5660a94cac5299b214a8889aa76dc495c1517549314a5215e97ca68ea3560a948753364212b39102948a1255aa75599390b99c94195c15526f85cfc20b39ad88492311a38bd8d54a9732b2447a9e23d57339858d12cc252b3344e24a52a4157339938a8c44468d554909629fa938188120ad10ea9520ab11021177ea430b4aae4889ea828911d52d6aaa5a625b211da1a6a8c45096ac0c7e8b1319aa4258a354812526aa5536bd162d15dcbc22282a952a1a6a5688ed0d395c15523b4fd22276c545e8cd2f6222a4bd76d15023d4c50b562860a94b524ea176c0c969062ed8abd12776a0a7a98ad107eac6a22d52734d061457ecac7e9db393a845d4afd414ed4887ea057695948950dab52f48a92b968d34190520b2d48aa45eaedaa3d49cbf44a5aa1aa9176c0c8886aca606544318fd948fd82a0c6aa1669929415fa5f958910b169a0e2e951fa7690e29496b562e25b2b82aa441af5731f)))))
(br 87
(br 139
(br 128
(k 8 11 0x1fa992045a98a0798ab148abf51b35046952cd8ac442ac2352a8f8a87d22a8d8dc142ac8f2d66a1549ac164e0aa32a3de215262c9424d83058d8558b378cd5fabd0817e82f60b270fa468bd32bf6762c7159b82f9425492a2a4c566c541966a14232a04959cbf55633413ec52369b1524a2aea7a0672fd0ca27d8a0f2b30aaa1195fa0aa32a047e8aa629a57b3578862d6454d045b4a14699b151255ec1416c3face4e54cf4a0bf636a5)
(br 156
(k 8 14 0x2cc971ed229ab148d9e2cd18a7e8408c12852b598a8a12d448b1478b3494894b15e34d019cd2c53350248943159aa3429ccb8a89711a50c552a2568ca0d6ab112a0a79faa495468b32a423e96952e88f4982452a46aad1b9ac1414e8d789199e87d2b33d9282a67b1b828478c555d3446eb21fcc5a69b44a48f8598a34433a05a6549f4588671ec8f4084aaae7614e6727c9550a362a3449388aa04b21431b16640bc66a67668912cc5889550ca4ab16619483b1823cc5284cf0b5348fd8d5615cb1a9a6ba99412349299433a8652811424d491478674654e1acb14193e26a9126a8159bc5faa5)
(k 9 14 0x47ac6222ad1b23cba9509a97460a2a814abf44688d88902c524a828549748d8a9252325d26b4f7ea946284692b2925a7ed05ea4b4508bf15096c6e0a4b44a903298a88d974812f64b4b47eb23d51b3f44a942254b34cad42e86d40b143d54250c8aaad1b05f85bc58a8d05992e959488955a3678af66a12ab512d46d2abd1e20ff5b9684092a5d1027d0be8d8ab162211a9ac5433946811ea938d33148d49446a862a25433a85fb290c52846b2266a9288951bc47e8f545535494fd3fc6d4a156938a51128d78cd4468a19aa2226af11561f5e3112058a4dc314bea332d1b52c549ba4e2353516a52cf637051378a828e2a8125e9abc67e1533d14a8d06d46cd636f518a4a9ea3149549894c7eb22566a102599063052a49d961965750ca4284af1b26af152bf6e29f17a669ea3364a41492bc64e166c50a5b4a62f50939a93d828c52a64abd26a2964a98b36362f48144459cd4669ea628a346d2ad11624697a888952d449c164e8c8bd2d4cd3d4959aa3e5a16992d05655346293b3d506304b39292a9312e3356735282948cd24ea1a48f11eb1b28278c9e4a46d294aa95fa314b314a8f039a951e8311f3728655a6e42cfd47a545a869cdc3448147a0d4a3f488cdca1ca51b4a97c2928d29a95ac8912d4959a94d237371a619c9f4691f10dfb49129a18fd47a369552a8420652252aca55620c513e409fde34d4a46096359528204abacb16232515952a6a3149588b362b2b)))
(br 147
(k 9 16 0x4ccd44f9663c5a20ce47a86574d13e599a32913e9594d92850a7c4ad32b39aad40d19da4b4d5293b10278d344f9e28d9a89f0ceb334652c504fccaa514a9abc55226480a95661322854b4514a29542f1959a2fd12b3454a09fa56a5a2d04909a295d349592b9bcd50229452b45e2cd0f10ca95d15297e8a6a8b2b928671a28f26ea29e32b10619cee2251ebb0b3a2a52295e29f14a2b68925cb32966e14ab378c066abd115509823f54a2173f126378ba96b054d20250c566e282fd8d84ad6450a941b495ac89552c6c4b91a2856a1131b4a58a11aa14054b354f8a522a456561dc679fcdc4954a2966a3f45d9967f1b5484f9753511e8dcac2e847d64939588da7c85a84a2c066ab508327ce28086548b1423cda1b65627c53a0d424d49ac6c2e8ce8f24a7e89b99c8fae995224d602a5598a5025d128f80acc0e2574f8652248f5dcfc406369b937183459d860aaa306b31b92cad7a22a690934193524c5d5d93f3722a60c6c4b9824fcdb29112348ba2449f24e361669194b141c46092e954f89730576216730ba8f41af44ed673685d1b52217a692365d0ae28449b89f53e11e8da0c1ce7650cde56a568c1422b295d88111212a871065dc167f1b5493d464890950ab3f47aed7a2ee226bf1b42c4a94b392761822854b1b14a8f8284ba5420c7f9f8eea594a448297a66894c5505509054551b12e8aca52abb689154144d4d18aa0b37052c15a2284899ac6c092774652a254466cea56886d304a550ca53eed)
(k 8 14 0x334d12f45ea4a1773f27e6b2114a439352af2b2573f4bbf41fb151faa55094d3047ea36a5b392d3f4175faa14b9150a55dc6c5292f2b12b29c878d8912ed573f548951bc5d2946284d4ee4b9a4870ab3b9154fd0e5d4aaeda2054a16899f94a2548960aec8dc057a18a4ab44bd1962353f21d378dd640d165a5ec67ea2a9f8a945637352529b85d1529acde36a54fc1408d9ac552a344a911a4ed5227da7155290122a4ba7d6a12b9eaa45db440ab9ea364214b3d8d89da1c2ad9651cde2a9f6284cb450112a12aab4bcad9a17695b14147634f8c52a4511e577210a53167a314a90875dcfe0a2a66b1b5ec44b393f548ab12e4393f59e72d1489392c68d8cb36a1c559299788cca4ab65a5c2429ac6d4226b1b14da2216d165cdd3eed)))
(br 139
(br 79
(br 105
(k 8 14 0x3f4204858a896a051554b144f6364b5359891b1018da54a18a982b50972e8da0ef3f02ecfd12a7489113e81b66a46552a798b5419d024149b8f12fc55a214c9ea0a1f53d8ab45061259ec6c534838aa4af10be41b551218219cbe129b1a72a3a151f29c5433a3e455192bb548c90615ca6fd508d114c11a538a9190fe537ea0482a2a53dfb1b3552a30473204978fed5042cf6367887f6aa24789aa7ec654ea5)
(br 141
(k 9 15 0x14b050a55498b15127528a56a852a0a6ac9c52cd56a2d4a51473d54253b55522ac3ead58b3d1055a9aa3d4d52d66a548a92d44a8fa1f64644a8d8b2d26260852cf414f3f3691252cd58a4c498cb45294f3d6a83390e53040b14ce7714a890bc4dc5b52a4c224cea78a873112a724e1828f0b6a5346b2938289ea4696a2b4706742a9c10b2316a50c545a9b652931213444a6daf12852653a9453a622a4da4496352a7f357aa34628c149ca93165a50493cb480cf496a7a9186d2cc8988927518292b314a99293f4c433a242d98a4ad6ab3152a59aaf44953da3961344214c5accf42b8c52548549d3e46143292b25ccd62a12691598acc148a9268d2f58224c4a942570f250a9c2ccf25099c498aea31261464295c48a9cee5b528528a114978942a542ca41479faa4da598a127ea3bc54b357abf4354513462a345215288912b22492a504952c143ba9e528ea5844ad3c52a26fb150a594a628a86d9abd51a0fa46bd492a949a94ab51524c4f54494a14ab559b541b67e2b33f91a2a5994ac59e8f52d4c50d18a982314b5355674b112354b53d567359685c9b42e4f54ab042e60a2553540acc53ca616c752b3253b84fe6af17aa95fa7f)
(br 129
(k 8 13 0x1aa6297aab2843f8a5518a347ad4789aaad8c53185c94cfe971355c8a7284b9142857e89eaa43e9154d51ab96a8b910aab26aa69faf11564d5155ca358a0faa918a8ca342f9664791953a14895e8c529c8907d629729717226b4f628ee314cb29e3222280b549abc5128d1fa4688d3f50aa152854836a350250d845c952529641b51a25c78a34a19fcd4508479728d2867e35498a36a34729a152a13e8992944d50aa17e8a714a5c9526b46d8dea6711a4956a2d4a511f6382915535354f42966a2964e7714a8914d52c65aa4f4890892cd1e1f5aa14f3578c657a2944691f3508d47997477a8bd2e494972465e2a51639a97252bd5fa7914a2e519829195e9054684792a5ca34bd12a47a525ca95fac1)
(k 9 15 0x789aa1347f5cbd452a6a829aa7ece420c533f88aa0a7ece61632e8f7b0acb14fd2e2f54082ba16677893519cb8bd5aa5b0829eb0b3383690b1fcfa254b946c56876310225a7eaf4a5949aa1266097d2f1829694d7225a7ea0429ae4d5658495fac11972dacd2c1fab9173594b8894542362a789faa53c8b5234bd04aa362a2548f2e5faa56085f354b918a5c9aa571ac7e92d3f49918a7aa365212d3f5569911e8d9a89512aab1828f2e57a26b313d5aa390b95a88f2e57a15daa2b2ab3543eae58b11095608c17a9aa8124a7a98a0f27d0896a91e8d8a89515c8f2e5faa59fa8c2360a4157a3056a0c146a8d4a3049aaf42562ab50a3968b53381fe5a33acd02c526a304d11d43191aa18a86714e418ee790cea1305faa5948a5314bd1424d4a57ea0a4152d2358a414508a133982a51054b91ac5b094c18293828673054a23e6b2b5c8339f4339474d0b933852d364ab511512e52cd44091a4d54b4d33b1425ca53c8478ee539a52f33af429c52d8cce1733525e51a94f2fd17a05ca5e6a6717a46a8d8b2d7894f1dc2ba8c4a9723b9662d96a7f119a396d07fb0c8c5a2cc6d244b99acb42447d2e67e454369125996485a392d4f42cd36461b49116a224a746cc45085346ae66a534525618a87891a50c5519a6836d064b635299c254895e87f5997215c6b1667f529e5ab27))))
(k 9 13 0x18a5e9ab3d225190f68dbd51f0bd398fd4b8529aa978c83f502977aa3c4ecfd5298a6a91b7a88d355527f0d5294fe1aa52cfcc14b8a9698c526a8a99a4544f51940cfd8a8d18a46c145088d549254542e91a3ec6502d5050cf65e1127f27a669fa855989735446c543f92eb19a6fd40a94cf3918a23c7f52897294816a86a9027f19a3f4d540a068f179053544fd1b52acc6aaa43f54a629aa819c8d518a92a04628f17ea0a25ca56acbd1f14a1397e99aa57885291afd11ac54084094497295aa7f3b849cd39e8f166a9444552d54484ed1e78a52a511f0510355846cd49aa95e2cd03f99d022049ca95e2c58ca446697a40d2725e204ff1b529270ff1b34daa334c5414d514b8da946a9a6414d524aa53f6375f09531556789aa6086acf6372f0d5518c52960669c7cee254237153fa9423c7f938529fe3669b5481a4e8daf449d4a46c478ff276ab351301))
(k 8 13 0x8d99a26a9fc6c698898da7e91768b98291b2448ca5abb13b9c91544505489110da224bb055dcfdaaa912e49ca320a978088da6c84a429fb14226373546444982214895591f0509b466624b84da3309919054252d4644663696cd41462249e0a8ccfd12d55daf45e8720c144af4de1c49111a4aa84c12e85b4dcf55293f544f54245497b459182891b390ee26d2a5720a4147726dfa2866a699b5db0320a305da2f5152945eb04908a9354235aa891aaa59a9fe36237594d48499723142a5304244a9286360a5939f4f249d82ed818c52123caf460a120bb59444a52f44489152943358d8fd47c144665a84894cd444af45eaae36d55d82947acd63647c1444a2a5494a41582ed20a3d52f1318c9eb1b9ab55a69f))))))
(br 129
(br 99
(br 130
(k 9 15 0x182a10a360a551329c5090a4ad2ab32264d8bb53875245667f1620e2afcacbb4b8910de36886a7271afcad820de09360caebe95355668f2be29ec14d8c153a7c4788f183139c8f51834f4fc5c468a357e5608d57e565da8446cc195a542471b48a9c2a5aa4292ab3378455524bae458a5448976a71224aaccfe22a3b5831b11530636911276096e096b31262f4b12848d35b043051a9d88d84c56bf2b2be2135f8aaed1e23422a8ca34d6c1046a862a1568560a9d3f37088b54a8aa446ae5223053e304546468a89560a448a88560a7d4e177150d6c102862b1b30522454c14f8a95da9e6e26cbb0fd5dc549cb0626424711a74d17284945424bb4dc8c508952e5a64f6131504fcd6de34c851728d12ab111aa111a5ea6d26c195850c6cc10a93f50a5099c0a133cd4a93f50a6a8fd354a94acac8b95276a45672f16e156c1358c147886cd454972ed2dc5b8f62e4ff234d8565831b2ac235826b1091e4848f37191842d65829b4f854a5cab03a91aa10609ad3e5dafd6411eb1304b93a84f8fd3ab0543350a92c69a8a89b2e582ed2123c9094b9a62125c871aca3582b70754a83da8d7252460d65090a92e4ea5b8851f543454dc8e562129a8b9284ba5ba5c50a13150509dc9ea6ea2244509545e9e68a84c8d771f)
(k 9 14 0x1562acce20ea110746a9da739142559a7010a68ca3e2551b83a7c5596647846c759ba84f114eab2360cea126b63359568d4fbd413f2353859cd4997882354e83a7d4244c4f88aa7d1aa72cd56cd09f5389f8c92e14f35788254854fa9d56bd11a27d2f5588f042aad3e2ad193c576a71094b9564bde29b0cf075e89f41c4554f231134a9352344892b19538a8c8d3625e9159aac48d074d9072ec83a454e59bc59b1108d5489f8c92355895883a3f0d48aa5a613ebd1320f29f5ebc4d347897aac979294460ef1028a230d54b4c3b8f25d8ab34c792ee9e12a809772f0f246a7e0e2ac8d34c669e63f234d847da70d23f0122647c5c4a6564bd36970cd9ba364bda7150de978b72ae3e12b9294f80cbc3c87594c7d37232464888d1d48b90d9199d1b4f92b086c8d223ca6d6f075090112f5590178a6445ca8cbd5678aa48b8752ad293790d334750aa66c065ea159b543d84a97259bf4a9958a75d8a92f494a442e4bd97aec4bd52754d8a91525193f0709f0eb1f5ca6c94a9d1a10a4691b11a679aa9c1bd5211bafa44feb306b4a8c12454e1ecc110a1e509389823dc8d371f55825e3ea90b10d6ab8fa548f1824bc2827568c7d529b09295c9da4a6d488c14fa9da6ed))
(br 105
(br 95
(k 9 14 0x6aae4216974288abb50546ac422c63216816aa842360a4352711a42cdddaa91075a87ea5d623f4b529a12f0b8689740b5542314f543486c1447d0217e1a22e6eed549d4235722160ca86c2d1a975884590b3190b40b548588598e4e1f5099bbb54222282b1441485a2a6eed549050dad50e2829dab511a5a9362e52eb108d8284bd15daa92c8c51e30516a2dc8150b54142b75a8b926e5ca85ab0d162fd04d99c8aa8a8f12eb750881434859173754bb4eb2b1621b63612ea929e1a25d72172b112392a6b170b13686d3452f057e911414888919b60aa76284d4dab90779292322e1aa16aa444d48d16e4347d2366ef50fa24f712468aa1c8fae295ca50a24e9b3abb446d172b9270bf3749ab64548925e3ed5508468f182bd43a9234566e0634290b3aa851186847e8a7a9d502ed548990fb1107d78c14214b64da9d8a12588a0a73242849213eb5492a6f0d1aa8888f1459b8fb111326a9daa126c5476a423b6623d5053b43ea12d548476a849a1db31389b40e62ba1b11256ed256adb566e5f5aa7c2644c8998ba0e41d1a86c456a4d511628b920e48d3e27b234cad44b883cf54d09722e6e93c36461748d8ba85ab01)
(k 9 19 0x2345dac8ab46e6a26cab918f55289918a6f023cda95316a65d48ca55d852ca5052ac94a0a508fa5295c50a4a6d129416364153655a7dda1a34f2369f14a13ea59cc14415154691b4883c9e34d29e47d4f8aa360246cab4fb149d852c4d5627d018dbf62ea711a2254a1018f9ecbb5092b1164693e4c8f52d4ed355431f3b90d16a52c1486bb43692e42d4ad521a354949aa6d2664a3d4fd4145094aed14ad5a483aa95732f1053b55b3d8d55d88b0995a9aabb97c4c2343d4da995a86d454f5528992962222ab528485916a56a83aa84a501ccb2a568822b0921a92d6542529d452a44da4fc2c8b0564f5369d542bb76cdc528f65d88b08bafcadda27c488a545cac4caee0a0c15aa7c469aa3b4fd52442486a4b59769ea6d3aa841b4ea488b945a943460a2edea295fa9985c7d1e234a51da2054abb53adc8a9fa23cbb11eb54345d8bb9f81033d97aed4e534488995dcf51ec58889b254911224bd1f95897a230d4daa44352280ae41292fae494a544a4da9b52aec21b2b5491f4ad42b7050973151730d958a6c845cc550d5d89b16a5b94b2b24486aee522d4a588a3dab07))
(br 95
(k 9 16 0x12311b434db2746c144552358bb44690250b541178d916b18a86d25e1a7a8a922eb17e89ba34fd1430d8285b902b9285aa26ca313145ad5da7508b5b88d335561aa46ad54644445c15522a422e0a1a45ca35dab54b8aca84346b2a91621f48d50bb450b549aa1654b349a99a889aa1434d08118d435f76854a169782c9cce1299fc3450962fd1564d88151b3449c6722e9a49dfb050b75a94266850d64a6c9e1ad514625d6a1e467085d15029750bb4eb2b1620439b66b2746845a362e4544de2b2911236cd51722b116691124f0d16f15224970869d56e6d6aa4422a8b25d721430515650935415728d7e84fd031741413536c5d164bae5ea24e4328a9399d0926e8b0ae408ea97021cdd1f369052352eb97681b4894093578c9c2dd324551b370f526f15948912866a3d5031724a2362b11055c8d0a4de2aed6688d13721a3eb708d9184d8e323a8a4e9aa648ba0a8c89399c8ba2e464644890a3ccd4b78a88f9c43c8ea3eadd2ea11162362a4dc9ac5c91a6a913691f0da3eadc8fa352eb96aa7c4d64e173358b93d4342e66a8d1322a62e8690d46c456a0a98ba4f116685352f23132438a15b8369e48b16b094bcbc888812169a9b52e4f49e87f86a66472729a8a85c9e5094b9354252791c5dab01)
(k 9 16 0x3d45cb14cd0816294f47dfaa518a3d552d5202116b99e99a2e62a0a5ac91e5ccf44091e4d5734f7e85ccf4888a580d3daa13554a044b87145ae5ea8d1099b929067469533766852a6b4f7e88d2a492c9daaa127a12f350cf1512f23468c5235096a88d7e8c54f42ce6e77668973054148c7e84699c3ca5cc19b8669fa7930683477aaac468ab1313d5568d628f54a494a95fa23c46a22ab6689ea9a93862d1dea8d0892951a50b35ab190c11825d9e814285315565ccf646314564b960a366a11ac58888f0799eae4546226088d50cdd4a48c3e8b97e91b5918223542a59cc141433d3466e204ab91a322ad3e808a9284c182847a0a8d08146b143152ea5246102c58ca442051a3348c9faa511f05508c51321ea6746b35569f0fd29647018ba9c1aaf14896a4dd2e3148d0d54151aa916a82a64354f2848c53b448b567e973f9052d448cdc888d17686d6a87582a5d1e3546287f6ac8c3b485b14d59ba5c769236aa842648d1d59a4458a1b4cd6abc44b8f3054f84b97c508d54b96b392321fb194b845a5e7218b1948a028f0d51ea5c8f56a99c8b468f52e47aa12d54b8a5355429f8b8c521aa6b54409728683fd34869d5aa8d036c2497768970eb236aa8494890a95da6a92922a94bb44b95250b5450c34ea23d0d08b91b5602b516a4a5116284fe22910c588a7d0166827d9a9ecfd232434d6abc4529524592e3f8355535121a8b12e2a4ff2b3a86aaa43fc247907d3fa2d3f05978345224fbb41129e8f29f4bb5440932528975082e66afd4550d4689b1fc4fa849490d3a929a290d84a5dab231176284baa44252e3ca7dab19252455253b50d35412ed59faa48b3aa02b50f28490d2e5450972968a59458354ff091aa7914a1c5728b4fc163eb7))))
(br 131
(br 99
(k 9 14 0x8da56b1084a84b99590a4ad2a272a1304588b1689d44e46d50983150815095520562858ebf44bd5f508a92850a1375f0a37114e68d6c4dcbc98a4224cb768aa44ad1bb884b24c7e5b8aca7249c6c41d6ebe26c6b97a851a2e424d7228ca1a6ea0a4296a7f2b5ba841372f5089724da2a93abd42364ca9cb12a44ae1a8e8b17eae50a49d3313626e4e8d89bb1a4496a7e97a46152689635b306371d11b549820b13dd6c539531b24623d269b5cce44d88eac40deb741aa5a21238f92f49a6c41926a95ccad1a15e37ccc1d45dac896c7c6f91a442e4c2152752365d48d221748d6089348d633927222e918bb4d99a5b011622e88d0eab90359d4dea90beafac91f918a0aa4b14bc8f2bd272b4ac148ba5e8e90249a4629d5e4051d23a48c6c2e81ae5f1d45d02af23a4a5174bc978f2579ae56b7508247598689b82a229125e8b86f48c82a4d2a4bd372b08324c49cad1b5085f0be754dc7552d5)
(br 104
(k 8 15 0x43458bf4869fb2b08329aaf29a8f528a52341d4b79b883788af23d4b151762fcb746ca5ea264b17e8b186c2c236aa23e564b4a689996aed8b1123643452a16662950d21a8d93822d4654afc24f0b52a3c4352985abc2365286d552207d0be8d78a1aa912ab11e239841bc69aa515223546bf12a5249522293a2b4d52a3c0ba9529aa52fabc24f0d4692911a8f52ade5614e47a1453b14538931755e11ba09751e955dc1447d424c91b0e68691e8dc141cd0d46d52f54688d2bc2bc3a916bf9ba36a912246902265768da9d8a20d5b1068b137514bf2b08ba2a6e50893a7e6f41adc3e89150854e535b0b150cac94c2c49c6d06af0811bc489ce36a724e56d372ca3e4de124549bc9e1628c9112653965098da3d4b1d)
(br 134
(k 8 12 0x40a8418d02a91e3051422863a888a717f0b58895bc4c12a60a851721d5155895985899a2a2de72a10850c739508a990c75ea29c4da5c8b14e2991d45ac45bb04889115c9513c4a8c6d4ea982a342fe160ea779488f11e932b6b71725791e5bcacbb8288f152832ee22b522a9c93993923a295525eaf98c871d6b25655e24d23216489154b4af95d662e11722b59589591465a9769347858d655f0b9482bcba5ca44c112d3794e57ac60a951114292e204858e82564f054b52247d2f25a82a3d762369105f40aed4e5a88324448a54488da4a92f474ea9b256b7091acabc26d1b4892146e3a4bc2de5e91d34a888788c1576a75489fc2c919279492945d0b14e5fc8ec6911025b9297a92f4a6b32b23e578a74290b26d524ac9fc2cee0ea9b908852fcaf8dc7542d5)
(br 139
(k 8 14 0x6b2024145cbf4d54e484c0666bf0829fab9315264a48298a22a82a3a5f52ae452952d58f8d520a529aab95b8a52d4d53142862a969fa4b5aa955785cbf4c52d450b546aa048ea0aa95fcac406420a59cbc60a0a53e8a526e4aca4b946ce52b16e5797e838a85782998290a5d72a51025cb1450a42d58e85fbc44996e52ae46288e97d72294b95b95e811294157257a55fb0b0812863a25501171305031d2f83f51d53a94d53146a94aa92fa82a5a4b5157ea555e354828c58eaa57f1b)
(k 9 14 0x25211a50a069b154b4204b9a6839d04535458fc8e52fd25ad514a3f5623f6528d9aa22b4d162fd23f2d5cc143f6522d532454fd529aa202b93045d182932d47ea9a1fb3948a960a8f1fa4c8fd08f2054315a69153f6524b5296a8809cc8f35480962492025897e0aaf11a23d4a2dc8f22a23d76b5176c5888c513653d5f1772f5c96e14244ca35b0a22cc2d1ea58e84767e97a6cb52842ec37c769e2ed1d9f91d2ee5eb92dc1d56a5093227b2b2171d52a3c5a942bf6a81d51ea514a2952e538aec2d5e11914a6d97a164bca791d3448d4e57cb576d54ac844685c96e57a969a0813c478cae2b4d7a8b90b95fad442e9a29d762be422652d53656c58883aa84a9a04b908d98840cfd431b1024dd1b2e51b211414843aadd72a5075409720be3ad06362fc969015f9d6561025f17e8b1361cc815f9d642c58e8910878a8a72de5abb0838ac2c5d89125abb43c443b936418952dc4aabd77212164843ac565e8884bebf3d4b54d5b89922a85d355f2b25e8f92d2856e578772e4a126c1d56e26cdf4f17217d42539767e25ca71640ea97a7a6c26d4e6f0379b45d53942af90c75aa42c8322285a44a0a171d2ec488bb2e8915b8910dabb88b54445224bd2d5dbc45da722c5418ec6c4a8a525ec57884a974a505337a35721bc5d3c48fd05116a88d9aa95579593c4b95157e0916a94a444914051ab95bcae0aa9)))))
(br 95
(k 9 14 0xd53b44142dd1afd5c8c5788a32ddaa11d5094d80b55031708142848c15aa4684dd1224e8980a8d6a24e20e2a931724688d76a5d6225d292c48d09780b5493a7e9b93f8ebb40f533cbd1a6a91d76a2c12e9ccddea7689780a05430d2529a9324551a23b37234102852366f0d7a8a4c9c92a2a36a3c84a2b371378a87505b18e928593c35da25c8926447a358a24f0d088cddda1daa186c5476a524d5058d8a14061a6d5aa7c4356e5884f8ee78a6486ac44c63686a35fa1b41f66f1524a10a9cc8d159ba85ea22b0d12586892c9c3e9ea8ec566ea17688da6e9911e8d122af62b4447488bc58a26af110146ae48089394c2c6932f46c360a098c6d1b354141dcc5262689e2990779f8518a65bcfd42789a27505bcfd424086d68a366f1d7a828d244468a8e9eb370979784b8ec4bc9427cda4492e83938672dc4f92f271a3159bc35daa9)
(k 9 15 0xfd2541748155b14b5294315e28a9fa52cac46d8a3056a55c475a31b52a0c548772261a0952951eed688d51daa908f9f8ee415130d21a435dad18990d0c578a1a82a0c92942519dc828a5415a24161a8f958d54750114a6a840a8cef2b12a4767e9887ea3a6b20d4b138b883095102c535506974bc2253e20d052644a9a33120a4ca24ef1b09535876a24eea3105534fd9588925e1a20a76a54c50ed93a95a28f8fabc769ea5c93f54a1a23aa515ed58b84f9179fc750d3d41d53eed68813eed27e8d86b447e8d1578fd4353f1713f5c9de562bd2f097978a527ed58ba04768af6aaa447452bf62e25e1a1ea6aa3b3f4bd52b910d769290f55093f54c3482bc51a4a48ebc54ad18990d08aa85da4ad1a52b44769ea5296a2d4a52360a2d4a5a48fd4c886bc5159ba7c09b9dd2b3a9b4d55096a089454ea26e7560bb4368869b4c195ad441656a54f8454183353aa2aa19bbb482839bb66ea568c9d1e2950d08d76886a360a7a846b056a1cc4d60b2752a7c29aed9f8fd354f540886a429fbb55208f4a54afd16a26a90a7e4d64e8f27f0d3abb420dfaf54fa843f62e25e1a54ae423e0a7a893a730d0939d5428f7686b0e69ca4e8f52b463eb7)))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [97] [103, 121] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
