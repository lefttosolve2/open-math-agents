import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H3.R1.H3`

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

def rootR115 : Nat := 0x81000800000000000000000000000
def rootB115 : Nat := 0x200000000000000000000000007e800020000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 108 ∨ x.val = 115 ∨ x.val ∈ ([95] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 < x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([89, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 117
(br 134
(br 91
(br 128
(br 136
(k 6 10 0x44c4c92344d0345ab49191348c95a4b0345896c4d235391324e95c0c20642cfd2d45c8d3249d869d0a2468a2a7ca2c0c892a4ea1950227f1d10385a274512354cd6af89b85cc532b5)
(br 166
(k 7 10 0x9990cec92c2c3991622ca70d21dd734c97b259f8244855ec966f031164c88b29ce629e062069d61cac628ad274ea0eb1d116c54692511a314d2a707f4890a46c257a2747515b1511545b144da153323)
(k 7 12 0x44d4e61889a16815acd493a5689be4908b5859864b48b89c145a822c4598d3a6913a8113f81aac216460fe53cfc28ecf3b81a663a16a4ea652b22b237c90b30e0a16a9690a1fe2b2304ed5e762aa9d9f833917650653f94f599bc0d7b25)))
(br 86
(k 7 10 0x42c8d0bd92a44928ed5c98c489729294f2314248a171309104e90aed9398e863b48e91d44532769fc9b8eea78183b57a7f40c13a9bbb4fe6310a3f93a7789aac1233729aa712288c96461d4992c44e448d34fe4e617370993fa1648d2b88c94918b19d88d2c66e95a9e064253907518e229d078d1e7288c2e268b)
(br 79
(br 92
(k 6 8 0x41448d039a90382a9c5ec243c62240e0a2070566839a06915ec941434ec9d2b39a06297113c546ed)
(br 83
(k 6 10 0x41c888f15ea0f1b222589da5ecac5a9221448d93b052f50a10540955252f4fa50d0c2146b218f6534bd4594d3349d2f4e72308493b3ba19579581ceaf2b459570be2dcfd3703)
(k 7 12 0xed274514fa5a8b1285da7340ca2a0644a123e893a8d034c882ce47c891829f451a0699669092657a40d43768a11032fa047d0a13a8fa42d03392656b4917a2056a4144c8a3110e681206914e89920655c9151a74bd448631cca2a0685ad54325)))
(br 72
(br 94
(k 6 8 0xc527289889a6d3244d713ed3c147372e51342c2419a81a2d3a14c819f5461168955891cfc34a2c3dcd32b2de85c0d3725)
(br 98
(k 6 9 0xf6a105340a6c24a9cc15022a6814da9c81a640b6774c839a044ca0a46e9a7753b0c828a6a5282c953625282a0481a354e44c85c0d328b)
(br 102
(k 6 10 0x82c449c9399b939446268b081a6c3b916a39488b10281a6c3b916a382889a2d572524a9b937548b0a224164a8b4eb0c22d56196224a4ab7c889a06510e636913459760aa714699)
(k 7 9 0x1cca32648b06f5193722e262573f22e06a70ee5c87f9bb0c558991054d90539c9606222a7095c44e7050a382903929f50241434a52828ea55532a33b889d1ca7226f70c38da26f12764ed37a88a7ab9490ff25256a79fc0d169d))))
(br 142
(br 80
(k 7 12 0x7f28c51a06a708553b0c264ea07f3a9dc6d9283c93729d0b9fa13430ef2542bb41564a29c7bb0d0ac50a911e4dc5f429dcea0d653cdd0b4089b0c63ba8d32b511a408c630c39a9cba0ab4a4ef43424c30ab3b8e6a7428c3077468baa7a685d1d44adf26312b319563a9dc1d87f2f8ab33a064a9d)
(br 64
(k 6 9 0x16aa311230d8a9914917d123ea744493a628cd0f2c54c89b2f49d9289d61844d169927432912a35a9d44d97a186854453a26e89a8d6a2144250abd03583339d0d0a88a749cad54e59)
(k 7 11 0x2f42f485a6e899a546b516aa918a328459dc3b99d6a9903ba154d4e97a548890f2c5146214329d4ee414cc843c91229cee4589b274a71e431a256a53476aac769d55213a459044fd473b916674cc4428ca75a8a7116690a7889653a14e9d16a8f0b23aa2d5222d3214e494d22ea743a8a329cd2b51161dc8b33a6512f1)))
(br 149
(k 7 11 0x16a9b274c310219d324e9432513ab91252d5360ce9b4c85919d3a5716a619da2d4ed5089917b250b25ead4454ce5ebb5363b5174713a4c88b264a19288b26424288964e69d0e6a176862a6492888964be2a5729d619fc5ca4aa9854bb476ae450c94e62f52926626f710a45a061164eca45a98a1ee4ebb50a5110a1753a2228122c1427502bd39854a348da144448139a7586a7)
(br 156
(br 58
(k 7 10 0x2f56a9b07f40894a9ac33ba6441586494fe5350b5aa84559133d9864c942a909ba256a335324a542264b5408b53b4a1548f12057aa31194867630e3628e162d451af490a1699929031e254e070b112a69db319b894cdc3de9e1f4b1a3c2e268b)
(k 6 9 0x16a0d276ad51246a8c3e91a4291318d6a2c516172852257a9b18a2056aa120685a2655877204bd5193740c81c2c32c4d161868197c7ca1725045bb4bd85cdc88c4e6299))
(k 7 10 0x3ea74a1132c324288894bb5427b14344dda4caac3c5115a8a14a5217687d076cd2e5025ea8c92925242ed5ea6c768ed50889bb489a6556619114945c8fb0513a2e6164452589a36f1519dc1fced83a369188ac1d1b9b888d75153c64a49422c46268b))))))))
(br 86
(br 136
(br 69
(k 7 13 0x11f23e990eab129a48d2b8184aa8c2ae368344c95c0ebe8d103af83b4692b2468fd349d4c92347d0ea911a589562468d206872ac58848cbe48e8b4d4690e55a154e23eab21d2b19053c6ea68184eaac8789cd481832a66464fd2d47c9fa5b238094540e4a273472073f09932c8d060f7454b4a7ce6270b)
(br 84
(k 7 11 0x579eca31da831da5ad7c538a35ad34919460d2a70c63abb5069f14546c538af3f2be46544af898635d84a8eaed41a1c5189528c95a367bc4cf6cf12a40495919395162610e955d9550ca26293a464347cab452568fa550699)
(br 79
(k 6 10 0x11942cb926453a17031323ec55c950a4e96a6313242e4a5383de8685c9446a9c5664e2ae7e7bbb50a1253b68663112143928ffa2c9d32554ea0c3345a9a52a2d6023ec154eaed0eab55c92742e4aa3)
(k 7 11 0xfb227554d44ca26b511f4ca6a2aca983eda6869993c944e879214172ed85a8c3fa9c7694e9d55840d4ebb1da53aac76a0d1a0b6b52343a9fc3a8794b64a5ac2d32771f62d4c613a8358858aed0e21c3b4c61fe267b0fe24eed3da8c3092776a0d9e1e43c4aa7f0a2954cd3fa0c8fa560f73f858879388318e86bb4c8ed1037d9db192268f84ebb64e6310e8d0723dca64c93176c2d5695))))
(br 118
(br 88
(k 6 9 0x49cc68303199d2a43aec4397a4f83e90919cd28331a14196865e8298c74327e84a4e4ae0e18572834a9fc3e91a18d0a11585a328340e0e8b)
(br 120
(k 7 9 0x40d130a9955332b0778f877255324ad7b431438f82a8fa99099a1a9a7b95aa51910e50e9a15242a0c5650e55d0e7e10c155327fa889f2ad3b2714741a328f8852548ea3e992f68622c45a6420c729f17293af6730b)
(br 80
(k 5 7 0x2462ae4f4303baae87370f6548ab2167b31c4c4c9563e4c6a88438ab4e98e4e2648b27e1725)
(k 7 12 0x4c8a3264ca2649f21d6a041a7e8f271454289f28e970b2170717a20d3e594b4cd52b433c8b50a31e4855585a90b43469327705551af485a6a4650b42a2ca225412aab12abd16a9fa1cd44969a9f8992ac9f7bc9c4a849e86835584d686834fc644792a4e5161e4a322d7a296792d53220ca19e4b54fc2c20d072289544e1620e8b9ba34c331))))
(br 154
(br 88
(k 5 9 0x119819fc20d7a8d2269198c5591b1b2261fd72fb08daacfea70fe46a728b)
(k 7 11 0x4f8699294e212792d427d6a517c8613ec51d0b2522c328c53c8a2a75e85cbec50e265cad428c835490a3e45fa1a9c5391384845a6ea78d9851b3107f7c8fb0654194d3ba9c22b099ba268b4683dd0a5328689a061073744d1b0917292bec40d568b5ea447d94e5a88fa5689a9ca2a06b510efb468ab40c678a9c9d56f92f64b01))
(br 145
(k 7 11 0x9292351236a8a4ea5cc48588b62c0425430a0cbba1c242d4ea49434ad4a14053e2870946931077a8a0701287094cc748a9523a8a943884cdc87a192713b434f8a949c98c94245065dd0d32f90952e5f68494f17221546fb42686207512030b1014c8791851648b164abd08da783abe6ba0fe9521612212955d846c2485a2e36b1)
(br 127
(k 6 10 0x8b23e959528c94f85a0c4f9f229cf9468a942ca75ea8c8ec0c20d3214662a17315e88b4650b58c1c939312d4a74263a2d4a90bea1245f23ed0910941a457a20d6343)
(br 163
(br 124
(k 6 9 0x496564e4a92728d315171324a132f111ab18da0c46d5246d1a13f2593a8c0999298cfe284913c4f6122bd27c4aa354623e9114e4cbc4488fab14250743)
(k 7 10 0x11b47c8f91585dcc8da4e84d0c0d284a55062c6a8a348ac2d16b10c650ca9404f111546a87094195123e8daa484a4b4349d460728308328c8b9cd3c298831228b1cc9616bd17a5590928d135083fc1e6224ea3808ab2f45ce169387789877a1a65e31d))
(br 172
(k 7 11 0x2ac9f045c4d435393750e125aa34349434f9431f72714e45b155647c62a9cfb2d450c6c8496b4346be428a02788fb4252548829e3e84a0c23ea74251aa323e84d0e76495098eaf422d1a28650cc2953fa16b123e47d0629c849e3435e8212953f90922d1a835887f49c84909a1a547db149398b257c841dac8b29c50a8709116c518a93a87258e853e2ab1143494c68990122a9122af112ab141a66165d)
(k 7 10 0x49c8191949d06b108da0d3292c2c2331f49d0651862c95278188b12741a644897b2585d3449cfe49d2a27c2f64e7f9289ca2c4ca0d8af914e45828612539dc4698a8b55885c953e40c3baac89a2c8090b23f2778a0d331d))))))))
(br 81
(br 136
(br 78
(k 7 13 0x2c9126895493a167f9229514349dfe48ae44687d4c814f3f81a2c954888d12581a3652d4393a47571275cbfc859724aa453f551561553229cd122d1a1dc6319422e2659254b93a8ab235222da939541546344c94154fa7d86344906b921631a553f471434c846995a24d6262068d33c99539350559e5a227c6344d0e4b1d13240d1a4b536858852274b40e6a2d4d130c244d63ba664f01)
(br 90
(k 6 9 0x11349c9b1275d83286344c762653972450fa2354e18446932bb4a83a92a9f5cd344aa020cb130f695137014c831a543a8954cc051a1f435c04a1a5407baf98e8635ae53f0b)
(k 7 11 0x4052108d3293927d0a20a7d17620dee45a14449d5520812aa0a9f12718ca909e3dc2d3e755cbb43b5564c9764892346c4c53255c2d213ee8e42e020ab051d429743769f6631217d893a7f1f76aac80b0d72950d10ea829f53e1d5522047511492c2d221563a99f474a831937792725da8f2124b0b0aa42b4449d760de4dcb450cc6f1a3a5532cd)))
(br 146
(br 133
(k 7 12 0x2d57680a0447448943052e85323acd1229d408204eab976aac5aa8694848a74b58e94f1234382840ae5da9f12a254bb284de19a4890a4dc1413a5ad2ea268a031d40937406461366893a3f0752ed42215a34376a641e5a240a024888b091a3a025d041a14d2474f21a523352aa26672ed0b2ae54590aa252c45dbc488cf535ae725463a4b6028129841b449151d1d40646bd)
(br 77
(k 7 11 0x811d43aa745da02950674590508b1d6692a345da992460574a951819bd221a47b48c1a4611466275057408b91f496a0a9537a468e102831021457275206919c851204913463a47d2726b03065818329a4519ac8e02bd)
(br 63
(k 7 9 0x284474bb40b340eaa167a540eb0161876995564750140a7429d3a4759a3352a2764e1d468a0c5090268c7466aee8699246184a8944d1242a89d68e264859c83cb463a0d2475024cc8c4293b3549e02bd)
(k 7 11 0xed16a4ebe44152a7689f2053a83081508811a280a7c3b902a14ec744e9a24a87b19d0240cd1379da990998297a0bb0d30182a66b22548112a4ebe4bd226a1a668e0f12656da39d49f132bb7693752c2a2ed5653b438e8cd2143493740ad426e815d8fb80a544f844bc440956d18ea029d080b450a4744ec050251d014aaf66a63))))
(br 156
(br 94
(br 104
(k 6 8 0x812344c94546994b1855858859551a48cd44c90b48c5446853a3502b521641d0b1567e42e3620d1627cb8a45ee85)
(br 118
(k 5 8 0x1d44c902831025388fa1693bc485a05067d102b9)
(br 167
(k 6 8 0x2529ac7c819018f8f793d34948a8ca5524a5033fd36101bec164f371011eeff4690349e0b210fa1f465458810ca991f43e92932a2ca60b57f88319c75409f6e30b)
(k 7 10 0x20b4711382a0454d1aff2268fcd47f8ff309e2808651f502b513729d1a29d3724f013290529cfa154855cb0c194469666e808855c89aa0420cfa154b2474a2a068332a344c4a22e4c24d6024fc8ebdd1b2ca154e10a829f420e8a654c93744c93a16613c501152858fa2ca056b6b))))
(br 90
(k 7 11 0x693b4318a1549d44049bc9cc6137509d50154b0c3e90a9f0b923e93c05134dcc623e5519f375487b1ad0144e16811317690208998942ff2066e0c62aa16818992724f0580a647f94e898a744cc21651329d022261bd4f1d6890542e028d)
(k 7 12 0x10b4dc48d4453c8493c04a7986b588b4896b7fa024dc45c2e262048b1026f5390144df6a10859550648411715416427d08d41b4552205050f14f88c9198fd8c8fc2d02755cbb418655a45f213e61a442acbaa182890aa4913a8f918668c747d9866897335113459f7054089ba3a949d445a148e9543f952318a13dc1532cd)))
(br 131
(br 76
(k 7 10 0x12a66aec989a31d095469520ea95318f1344ff4712a25503468bd25536414b1ca4a8c75524dc83256166f12d28f218285d9fc2568e9b2a6522929b94f45414b58ea044593e2f536334b58588ed15524252d4c49bc843090b8a9764d9525749f2ecc7294abfc419490ca3a96b518e841c2d1d988954548d2a4a1a6e52ed)
(k 7 12 0x13a42c7422e5225305488a78eaa4688d12d6162d552334d12d63a42ca93ecb58293113a54ca5da9f12251d86849312056a689052a4910a1429a21bd524ee0645c754e244a910ad14184c4c329242a90fb3b5095da852a8d1da5648ea0490a62ff2968190b434680b942cc5213ad1c40c7484a45362444de36f128e8ecc48ea8f215485c9152150640b4498bb616bd))
(br 142
(k 6 9 0xb516af133437aa449c3fbc53a3459a5d0755e89f345273c53a29d6b4d24e848814d885b3453aa52737a648998653a6229cc314e89ad5e22861285)
(br 79
(k 5 9 0x2d482ae4951724252a3ee0a7c8245f668c9d7a12b274c9548297a5aaa422b09345068d)
(k 7 12 0xfb3e412b4d133457ca842a4cd4c854be586132817dd4482c844c8fef10812a4d146821552f14244d4ba51d0ad15e8f1345231272a49b40a4278a1222af968d1d328313a429f22a60a2748509554be42a953056191a4fd4710b4acec4acd4549742e66a20d378a8fb42c9b4ad349aa6284a157a26ca911668a353291)))))))
(br 76
(br 136
(br 74
(k 7 12 0x1628b066d1cc69b1522a53622cab2bca9a39d442c85a2c208be3e87d959451f6aa7f5891f2624c4bf472861f4559fa8b5554a0c3193642c9b18d0a041a1a4681a6d6a9f11a28b1340d3626c8b8594522693a173154c049f92ba986314753d45336a2671527b91893d14336a285cfe062565b2063f9553d94c15d6247d0b40d568329aa2aaa496a25fd5519b51338b5968f25798e86bb)
(br 90
(k 6 8 0x18c3a93e5da070b1164fa6c459362168b10344a6ceb13131b890b2992724ec315e438634d87545c4e8a42d274fe0701)
(k 7 11 0x202a91762a4bb41a0a328af0a295506a92ecfa4fc8b14b89abca93a8235061368353b442568368aa50aed0a1c0e4a26d4e548750fea72a5a2cd1522029fc0ca2c4c24a633bd0d564949115293c05862350b256a90754fa4a82acb27103a8903858ab46e4e1f45563a6554cfc46a1648d5244d4f0ca28e6568dfe4f4525a1dca9328821551d4491d10b250eb550a9219621f4551050b6568d0d069d)))
(br 131
(br 65
(k 6 9 0x951630b17a9b0ffa6895828f176aa44a8813fced1027f9db434d84b5314a91576ac6160ff90a6295549844c4915e830c85315487d16ba2a122a4bb98a55620a932d544593a54d149086994a15a28d)
(br 97
(k 5 6 0x1174708b7f9d43594e910a3a551629d22a91224786b47d474594ec5)
(k 7 11 0x4a9227b0949027b9faec254c5a3a1612b474d8b12562a44c52aafa3a6cea4a5252553e27c76aec2f6122edf619494a3e989d5db4911d768ed5dcdc15e9b3a93e4ad2921347252813b57695a198c244fe2a48d314811253f90eed5d8952a4489fcc527e9589f4092b76a6c21d2a62863136c5408872869b1f5dabb948316a254657692363b03)))
(br 141
(br 65
(k 7 10 0xab0d1558d158c2c3e51d6897a0c293b0d2a7f127216919857a1859a9b28e12281344a3a467753b146887cc7d020ca4adacd1379514c646a9246415862c29109537ac41527d58922f9b58854561228e93be5a28d)
(k 7 11 0xa7488a78ea043d8ef47040a6cea26d2212295a6c26cb13a9228ba389c9d455a444d9161628b26cea48d1e0a1bcab22c9b8ec4c3a92242ca94f8a93150b458a299af927e45c746698a9ba4a53a4419b25286a72192a9f4dc8c428fe475476287bcdd1a20a2163a22e8e5d48c813a9230fe5491a629343ba9d22c3))
(br 98
(br 145
(k 5 7 0x2a32b296546071d09b20cf21fc8b5096b0104c686631ed2a2d49faa2794b502bb)
(k 7 11 0x2852b08b508a5c0da31d20a5588fa2d43010ce31aec2f46322d2b47626116a129cbb819bc1fc67508755a8cd2460a123290abc0e5282d66563e50580831d0c31d4c94c0d763dc8b2ec6734425759a2c0489a56a18c344d03a5d463a8107d99d361dc558674d98e862ac55d0d0606333a6c83067a9aac5a9428b898b50ce45a858747))
(br 133
(k 7 11 0x5da8450b349d1065ddac8984591f4f4de0620d03b59bc3345ad660a415764160244d4340e3a81105a9845c16260732113ef7a1d1c9b8b54dd2d80c8c81a7209ed115568aac4d86357a84ea2750613a68923508fc7b8d14ed0d3e26d512bd76ed)
(br 77
(k 7 11 0x93d4c93a0a94a3b132a62ed1d93c0c4dd430535da03538284aa072b949278ea0449ea6344bd2542bcc681a192b0cf5322e27472a647493d1e263ed5349e064ac51cf227dee850c6bb2be86ed0632129f989a21dabb17b032a67db36a323)
(k 7 11 0x2572947440d534166f5911d9fa3f6b0fb618cd2f49d89d1c474a9cde061e34789bb42257a4052a17695335432312a539424aca76191f23f471228eb34284eaed558d12ad0618c28502cd05301369b2384a3e6350a55774317627cbb14268c759a21c9f5a93a768a109d68aacfe08327cbb4060a13b4b1a3438ed6489842a7cab27687470855095610b431f5760caab4ebb4c727)))))))
(br 71
(br 136
(br 74
(k 6 11 0x15311f41ce641d0cab90ba78750af275866340e8640c5ad0d3e1f661cd49287b7d9874348d542d627011862c4c33f88318cc38f88b30d9f2b)
(k 7 14 0x7dae4a910a20c82a3445a1552234579d572ed0ab0fa9f5c841a2695c1552cd024e85dcd4341a7cfa20c89972418b920d3f43768a918ca1a7df6083d0d2b5ca0273203032561e686836891617280b448b61a7450c85c0d3e4ac4499f1d8984d9d439863a1893a167981a7d724ac42d1b1330c4d9164ec0e02b5))
(br 146
(br 118
(k 5 7 0x57ae42e58612b9abc53e9d1366192750d0b4f8c328aabaa275127aba163aa1)
(k 7 12 0xc35a850aad8a274d31d0d209531586a1089116a162aac4293a85a7cba1869d20612b2761a849390385a7cdf050c327c9b5a82545098d864fc9d3a23ea12ad8af902e4ea34a7586244c512280a5556172952741d606b54fcd426c5593f054d450c759a2528ea8411f2099e529aa0a8083f8f245a84858eaad8a26a3163ac327d6a81))
(br 131
(k 7 9 0xa1bfc62b0c61a0430d2a4ad395c8d141a343158630c68a0d1b1d0b542d3e3149561c140d141d544a5a32b4e939257375a88b20cc34aac4455620af46aa6722a4a18e8b92a4a1274c328a9caa2b19584e509a1c7d3eed)
(k 7 10 0x6896291474588954f84aa7c962d4d19a827df7053e4a48afbed2ab1a99cc9ca0a162b59a8cf8ec4c4684ea7caca9a9aac4ab68a0c1fc28672c57c827522509746f8289d284818e8b92444aabcaaa729591ab104acad622548b48a766ac3))))
(br 66
(br 131
(br 97
(k 6 10 0x4a91931516a1119315162c48d41a744a8754589ea22769549ea745892288c7c3b67e22c9f4741aa44084e9ac7b2445ea0d1a27e7b2443b67e4ea0d522444fc9140c758aa7)
(br 65
(k 6 9 0x3a9daa9048a9ced549720b994a75a28d1a242d3e1a25c8d28d538ff14378bb5363b552bd08cbb52a13ad14688b344ed548a3c248ca86274fa464d2ed3188aa8a9cbb616b1)
(k 7 11 0x5da9c5ea6c5496224a76af536217254f85da1c4c5215ea1276a6c769093b52a9fa198c5097219c915883b5524ee32a74f85494268cdcb910e53ac47692a252ed4444f53a7e86732325e8bb1224f9bc488734f879425768194853a349294e818e92b2ec142a950d3e344a146ca450c75da2346309f29d3b43252af895252a78ccfe2303)))
(br 136
(br 78
(k 7 11 0x8b344b90ea45868ae51a11a67588a719d872b1166188b495562068d2acc318655d0d4f1d09b6894e5151629d5701095d5d3f818fb29d563447d26a93a54a70fb3b5254a9452a54f4339a7c688a9619230eaa94f828ec33b4d12faa46187568ae51a5583e8e45c87f20d1c1e4fa20cad6283)
(k 7 11 0x24aab14e9f07dd1c78a05569507b8639fa05f668840cbe8d538772167d88361a5556b903a8b980b453614ed10d27d06931a553eb50915393e4fc5f0ff1b13e41bdc3186341a2d2ab10fb30d2a0f65da9c27e86414f655a0dda3ec5d8a63dad45587b2ec8353bb48612b82b0cb53442dea39cebefb8d88d9cc4fd0d1330c44d4376a0dee44c95bc4165db1d0ab29aae8da0d16a9))
(br 130
(k 7 12 0x2ac4894325122fb0f1244a127caca064a5648151df612295a9c9094778c9495a4229e72fba99cc26c7722e8e4f5391574778c4c2ac51e42bd92a0c8c883272915489ca843f952f12e854bc4b7a466ac3)
(k 7 13 0x18a512442e5364f85330d4e41b44558912989caac4aa7ce612aab122a761a043a839aad221cd3e27d093449541ac4344e6618b929c4d94e4fc9453b46724d5f6034a6aa7689628d26c559369124610723a1a7e1226c899076b0835393e107354db445c935153474194ec378af42ad062f4ab898a913154a4453a0445a85861025ea9c39a26b50fe2f552c378844af48124446a86131d))))
(br 136
(br 90
(k 6 8 0xbb404b907580a2c44ca1aed1aa70cf1528780976952025c8a299c5c9d5a2112674aa6c5c8399a4814a90b476469f)
(k 7 11 0x49c45cad13829232e42a2553dd3e8328ea2917133aaa45595e1070b4a45da1c89972a29d430e3693a5650cababf1343895b0c2cd0e430554a341fd024f89f4883e89f68972750a75c8fb050754599552cd0fb3b4c35593e3f92514348e7e2ae96ed5d8a70c3a3aac3e94e9f668a710efb28e24e91cfd7633e56ed22c33e564892780b0d5295))
(k 7 11 0xa75dae51a15e8d26d7a2f4d11059ca522be769588d2567eed54a0c172d13aa0a4a8815a8b908498d42950d13aaa4b57684dae4a129c212bb50a5414f514860a54468ce5daa94689f15253974579525a94e811364f952ed5ed0c4958a12ac550862abd4e15e2551617a6f2067f290919ca570503acfe52252a6cfc3ad4656ed08b1d491a49062352b53c7552c3))))))))
(br 104
(br 118
(br 131
(br 79
(k 7 10 0x22a92c2c5c9ec2e6862144289a0fb1538a4a8b9998c95a861e4852a4b99989d2e48cbc67e832a62228aaa494aa7199985c9d48ca1494a5a95a19cc216524651d10b29a184292b4327ea9253198f82e4cd061b8bc65a95454a9c9616a3)
(k 7 11 0x4c8995e91aa31625388aac4fe29c53c451a455532b0519c53a548a34c8a30a332d151b1d0c35088a91585a64c35787b12a3c4e28b549d44653a12551c2d7a216a34c86342d19217155884b68e9c929aa943a2c44aac64515471d468a1aab292731908da2c741ccfa47c555283))
(br 96
(k 6 9 0x135157271568d23e9585cbed1a28cf993c441f41cceaa1a292b7b9f71314655867a8c2864aab9388ed551b0308eaae6a2742851d133393aaac285565c93a42a7e4b0b)
(br 136
(br 125
(k 6 8 0x2ac5193646ae4549732b136578b95491f22699d1d56750b788bafccc4ed0cc648c4292a5cccce62545cc8d469f)
(k 7 10 0xa291e2871f55a644563e89a5693a542874589a560e74349e4a9d13a0aba1a763a276262349922a54a3c54ca44a8eab995c0c0993ac4e8e1731f9c841c8c42ccc99a4f2528a514b9b8aab1f4fbdc5192547899c651313f254e83f93a8d1d4495469f5c89fa669544c5552b1f0a99d53251d2a207434ec95570b))
(k 7 12 0x23b1323b031133fd034dc545491d8184d95f29476262a4af8a9d426606085789730b0b985c645c8b9247154fbee72a3256147270a5d0d274cc4df24e4509332b07526c61956a34e87524e14655a1a75331d81939474a12544ea7c2543353e8ea755620c5ca7d7aa30afa98a9abc1dc4fa1a064e6a6ab3a906146ab266a1a745589d31947534fa661725))))
(br 98
(k 7 11 0x8d1febd11d7f8ab1424eb0df21424ebe5011f28ea02ab92a3c538af8a8ea122a712e3a206a7468245e28b1ec8e88b80a9d7b0723a476022271d5093908d89c74139338e634cd47f90397c751b0155b0440a461232948df62460e14e917f881c951505593b258185593a8d899ff1d7c87ba5a3c93b2541c8eaa41764a25e5d8eaae0299)
(br 102
(br 136
(k 7 10 0x4953112d469330726a4e9363ed074c88aa6afb559d41d55229c514eaa90ceb546915156670fb559d533391064d9524d49aa0d4e0ae9b29d6a2a586494a94ccac2ac8f14647a355224aa323d3a23e98c540a71f559d4a1a17254cc7447a8649c478f73595885255538c84ac7df22151f495ee42d3f216a327f531395c6168cccc2753fa28a5a54b596d0e0e9f)
(k 7 11 0x54ca53f0720e4a53551a0425493a6a85a44839f68151af48382a69b2a6831b7d8285030785927152fb153077fa6444e3a0a34085064f6b4cc764a0e31b465fe4d44c85ecd5471b85814e51ca4fe85a640c6a396a16bd83bc45591b24693c55321278d8559c4244e31b7dc54455220ca5ad0e3a4d4b59cc4d46f9))
(br 94
(br 131
(k 6 8 0x16a51c74a38a378a3b431723fe3a54ca39284f88151a55e254c95106991fe9f0fa25a7d4c5e21068e8ce7d40a8e2b0b)
(br 81
(k 7 10 0x12a2d63a4e66b0b1432d626f911b9aa3b0909a9f29146d39899270954fcd5f715048a074328e8ec9df225a4da442056b1d84c948595b44e6a8a85ccd63e4e4f149c5ac751513949cf1a88469094298c77b3915214f145cd65e4d50b20691a4e4d440d3b2385d5497a3a918574766a9389d2e49bafa4185c7e4b01)
(k 5 7 0x4dbfc4fc24539233fc814d891a6d0b4fc54808819ff458e893a171b8a8a1a4ef913a8fc064a99)))
(br 90
(br 142
(k 7 10 0x13ac113a2e89d3aa3c45a8c7f87d399024450114539c951e8392318c3fc4ec064e10343404e27360907129839c4424e325405469f0514e69b29c81a028f8891340c5493e7383880a3caaa068b0358e30139a7d8242488c1c2ba7d7cc4ca28c19bc05468d)
(k 7 10 0xe6c13e49c84ce6afb03d9c68685c1d3f1119e172c1469f224e8d19eb988c0428df23a842d02a38090142484be450d2742d9ea68a19cd274ec453f250a78891e3e4815190726a85a0451be42e92742cfb114f885a2c4fc6c3fd5339899a7c81cae228f13e13e3a9f5161f51385c1d6315))
(k 0 0 0x0))))))
(br 94
(br 131
(br 98
(k 7 10 0x26ca9c6cff0914d95212b899ecc35791d53a045484cd05218e8a72bca99c8b72a45bd053948c14968c38e881a2cc32428aa4b53408c37f88ec0cc34ec044a94e202a74d89d19c752729105d8aab5162a49d29d86f1)
(br 128
(k 7 11 0x81a2c4c88b53a128314ec32a689a063fc8190a7fc750527ead9552e60621497c0ea725b6a6c7f8a0a62f13fe2a13a9f9660aa911d5aa4a51d1614681c74b2117130912164b6d9892511d9fa76a9a8c1a5164ecccd6b7051a275d14689bc451a26994ccb5968ff1fe8b2d63a2e4205164ed4e4b0b)
(br 120
(k 7 11 0x76a6c518a344d375f16b4322a76c2c389463b48327cc99e876ca451d7e621472d107051499694994a62eda18711daa3192455db3185a5422e6647c5063f0b41a2642d4628c8328e4c5fe525da8b11345adc22ced4ce92504ed98c2e2aad1450a376a565a0913d91b4ad2141d0c4e5224f9f60ab9)
(br 118
(k 6 8 0x5ccac56a3f0921656c544d90350ce2136811c573292065b8b9273538590309db6adc13642d16a70ba0c945a92516e5aca4ca4544594615a8ba9c2dfe13685a5485c957331)
(br 130
(k 7 10 0x2368ad844291d5bd0446d0b1f685c569227e429519a2a68104da04fb478583ea456f251860af489eca321654a0c419469f3e9291224fa5646d0b4109f9994e61ce4418a71f53f21a189b19a92a4451a7df6b9)
(k 7 12 0x4f992952b4146b94f99228d5b4b4748e992898c9818489f5315bc9456819d46a9bfc4089b2a5fe892363ecc3a3992408a37fa5428dfeadaf88113335a6289048a064a15e627d0ff45ab56e4cca08ffa4ab428cae28e7d40c94a98a312b5313e54d17337fcc61715))))))
(br 128
(br 91
(br 98
(k 6 9 0x732644c91d24681a9d254da1429c81a6e6e10a9b7890344c8ea266955a2c22d5a22c9949536911364c903459212064cce71da69232aa538814dc0e4a9d)
(br 152
(k 6 8 0x11342c247f9e25ac74558b5389321fe78a2d5b152268ace4485099a890a0640de31d4250b4d1464d842a8ca9a069b39884a4484a155624484a157325)
(k 7 11 0x4d4a6c7425e738a92f16a92c9c92c2d4622e66474a696f97cd48ea13150a31029b2666e4e97325919154cc4f8554c89aa4a734ec8c97909212551a4b99188549616a3b39ac416422e64625a59898918a93308599c5485a0699c7422c912669aa15fe4753526b034e97323a6889a2b41226b5099a989d9989d919ac4e8ab9984fd0b1d5a9665e42d2327e5c93f4ec0c4c9234e8855c9ae4b55)))
(br 86
(k 7 10 0x34922ab14eb98fcd42466a2a48fcd5ff1508aa2d56c524e8e9273fcab8a842a8c8b0a32ae1210aab7d818e66ff12230aad168d9a878a2c45516ab62cbc5193222ca38f9270a39ac2c99838a45471f3ecc5558a31238f9fc3f95e5052d51c2d7325)
(br 81
(br 146
(k 7 12 0x26e97c0d1f1374bc64d553181835c0e464bd3f7d93f8fa6c26f0991937097a763b551565ccc6064fcbec842447521573398f88540c38aac31ae5f7351024e96b4ecab2e49d41a3b270a64e9722ce9d29eb3ae44883d40d3b37358952144a87148aac42ae6624863f0b)
(br 151
(k 7 12 0x4147fc7445a7ea92727896a8981c58648d32650e2b58e87dc851382d448aa6213ac30e24ead47f9234ea66aa415f7272627da3e1c51547c4e63ec33ec8a9373fd0b09b389d24481c2423e734a87740d225347146bec4091a488730b27f47d2ac3102b5a884e9726322a8e9638fb0c42ad4215727fbecea26c8a8718ea351735)
(k 6 8 0x1214552307fcd62b6713542e42265354b64e2baff10ab991d5485a2b3116a8a8910cac33fcf114e61ae66b1f)))
(k 6 8 0x47d17154144d916c51f63591623af12a6ff4dad478a2a359f6af21648d034d92747cc51164dd4d0242d273153b25))))
(br 125
(k 7 12 0x4c4c50c998cd52b26b090b20558af474dc95224fc14489921929b22b3122ac58d882a4e7113e4888aabd929b3164a9909f8d882a4484b2426c82848cd62a71a491598c6d2a11b48c157226a710574a97245456d513de6b0538a4413b493e5152453612305454e347031a6e3e12240a6cae3e51538b264aa3226495f20c5a09417c9319ac6e2a08b988ff146b931cd612ad)
(br 137
(br 86
(k 6 11 0x4c541045a067baae4aed25a2165b9868a928b78a83b4ff2f818912c431a0619517319ac248e8a0c545b98b258d92531448adced55be447672819393b51d24e1f4c597c55f2f1)
(br 91
(k 7 11 0x1d5169d13a22d56911923e5234308b819f33109b0f64dc6c40d22ab9291d3244e8751169155c96aa22c849cc92a131b1257ca12ab98a241cd4e4d9923b4a296af9193099887507322d36c907b9cd3651a464a7d20a13b253c4ea04ce36611beaa292a33ec1522b91924888b2744e90322d3691828a726c991929d7c89d245e2c5)
(k 7 11 0xcd5c89192c149ac2464895194f111d7cc6e621fc54cfa913264a123053e58a9911d7c9da3e509398f93b5e21f284b247ca131b4a882a129107d82ce57226275244988694185742d2355286988917c88f98e1285b244150940d0648ae410755206c9768a4aa69aa869182898c9d437c9c47ca062e6aa2aaed3e4ea8e85caa70b489f64aa3)))
(k 4 5 0x10645ab47f95af1078c555af9)))))
(br 124
(br 128
(br 98
(k 7 9 0x8d2742764626c8b5ac742ae26264ab8a8b58eab430d322356a2644c9568d2b51613240e9b1d4eadc1569d1565aa366a2344ea9c2751ab52ba40d164bcee998eb04508ab36855a84818ee2d64e998e85bc0c81aad5a30c4ad87270c34796e73256538abdbd458ec0d3b25)
(br 86
(k 7 11 0xab1f040e22a79a9370a3a5bfd6b1d1160b522e5f1326a5bc0c2dd175347847d167dcd48fa4f112dd564bc8b20c8f94e5a9f6a3035a3e8b2829997c8dff1507dc0d3a40d1e3ed0355851aa68f2749a8a9a6622ab93855c0d6f25)
(k 7 10 0x494c108f11e6f4c8a313245c4d6e49c4e5331313989bed828d1f60fb39cbe262647db04478c3509f72593a7426e4a11f450ff4ca7221e231546860c9c4d8999396f254e92f12f3063eff2233117693d165a2844156e28582146ff1525b936654ccbc7f844d1f4516e4ca74cb1113a1469d20661a3e4e26536206995bc963ab5)))
(br 137
(br 86
(br 85
(k 7 9 0x9c88b62a4f2518b1508b8e90949e4b11062a2e3a2127f2449ba2e2a18a9d22e4ab71228488aa254f4e5f61dc4f206a99fd4e40c8db3497c545be5ea7ce5173512788881c75314d6864544e8ff4b49e4aed)
(k 7 12 0x1da84d0d3919ea3098d75154696e4ca2c4399e2d63a4e458cd42dd163dd062a33c9992c6c31952588a1bb53222a9a91576aa663438629b4a90da54a0ca324a496a6630c68b648a30ea4ca2c8a915a0a122068aa2dda639ba3c3163a0c6b11168733e6a16e62c0d2792a7431845c94ea2628b12f49516635b91558822e4ac90c645bb50e2dd1508b98bb41ee4e5bc9532f1))
(br 98
(k 7 11 0x409b6728e89d64c94408de1be0a8a866a063622c549162d502cd9ca4a2048b1168d8ea645093a494a11214589b92a749914255866a2d3339338ab16a4c98c2054e5593a4ca2e3a27592b708b50853a3a45a756e1171d4c84d51b3907311b3945c7556c1)
(br 146
(k 6 10 0x49cc116e2dd1d0fe938791b45798d3675508304af3aa8451a5592ed26a4ad6e938a3264b728a50e971d16f2b18218d465bb25da9d13a26495a764e475362756eb5)
(k 7 12 0x2c499057d174554b3446a3ab52728896e26cb74c8a926a67992a32dc996688888f3c532b5768ed1925bb349d9ea241825bca51d4e45b84b60cf45193d5856e475829d828b71395bc144a47b98c995bc756a1d4cf3248a96a28a1b62a9b3aa64a2a2a5aadc64909aa88ed54ea5ab05daa109911aa49474cc6cc18284d63664a8c98a2a990c9a2867b267b116684d51567b24aaa641e2839ec45da95))))
(br 125
(k 7 14 0x334b5222669117689d4467a89093a8cc146e0aa11da849218291502e8a12c4e273a4c144d51538a62cd8d9820bb3268acd3b4146c966cf6229524e60849e2aa124ec17690309993c153a49c2851e4ca6d6b2508b2d4ab9c8cd3a9761570308daca370560b142064e956ed4b40e2ab66cd622156cd19b2d8d95323e93aac08d9c9c63e93a46ff0ab51c6e2a2069d46c849438891181aae4aad)
(k 4 6 0x12f30461c6c4c92356826682831414cb0e3715))))
(br 129
(br 131
(br 118
(br 146
(k 5 7 0x142950a1408da3352a991424a8a8a5592172634fa6c9f89d2b516142752669fa7cdab7)
(k 7 11 0xca63459932f06103fa84c68d0c645ade561469564ca45496a2ab2908b336532b4a8a92552b568750eb2b13e23d6a4aca5722b49f0755cd0ca1a56631107322c2768d2de53090b794d25421528f568b12b49f25663150592a54923c4787139a7a14699a4a868a286538e250e2610eb50e289a86859ea62132651d44c982b5a4a86531d))
(br 142
(k 6 10 0x368c540cfc92925888a4ad44cb16032f132405194689d132ad5b880a428d2658a2d45696a8f15a38a024ed4e9d4f85acba2d56f0120311548cd202b51424e93653932c540d142856a13240a2d8b29)
(k 7 11 0x3a884ca5114f8da27d0140adc5b8b78889564ab426d9208148adcc994b149293b64864a6cb7464c516e64c9652172bb262ad0b54697656853a54b54fcf41f5214f8c94a8bb40c9622cd18a22d6e16f3116f4d2b5620ca58ab6820c36698b376488b4249892b4ab3454ab6222a48d0fa50adc23481264b73e846a3c994a88132542cd0bb4c8bb19c48a2d1a64b165315)))
(br 128
(br 98
(k 7 9 0x1210ba91c542665e08b5ba764ac90c925eab5684bd16ab6082ae4a30c408d28b64a7429c1a69a9d45834a2ca755a356f3516e132c1ab869265352064a44e5e13a90a2c5685aa05332f09d2650325a29250ba89cbd571d)
(k 7 12 0x1238596e2e45b99e43a3ca78834a9f6ab2662226a5088b7da74f1648c904ca2e228f12f9a88f2dd2f88aae2a22299132c92842dd164ca3c9292f9a93f4bc8b5b93588aac5b92564bc63aad09d9284ea8cb72128d9a8ad4f49d8887520488a3485a4e991462aa55459364ece6b715a5b91a4093213a85a064a0e2409ac1d5164ea3e234526a409352dc5ba045ba4e9997bc63ab5))
(br 125
(br 136
(k 7 11 0x2ec5c9029f13f3592ad45c895cf52a2a4aaa56953e860a569516260c643064238ae51a25428e3292a669f12529ec227d732b4ec145a94398a4a27eafcac4ed552a0952a51f2b2ec9f92bafa7d72ed1325c89512aab2e57664b342c499458929d4872644953ea34e89f5c8754548a96446a329525e19c4965e7719a92a2c6399cd556ad)
(k 7 11 0x4caec91a6a64ab456a4b151565096a4e93e3146693b254c8133254e9bc9f0669732197aec4651b39518ab0b990a3489a325d1298c98a4651a4653a6f09d9296d5c85ca349d8c8a72ad8a8160c144acc92ee420aaa5652c9173395195a20b21608c923c5092a992b4908994fcff430c94e97256cd4648ab1423292b514ca6c4853a5c8bb55c9e4aed))
(br 137
(br 136
(k 7 11 0x27b2b0c18c9728d26a458ab4a9350fa4cc9d060fa2dd734107dafaaf3d95a742764a1e2892be7d8ead423d1a22c9b27453ae56e4c8abc663a15251cc592cd09d938254a947cf53111e0eaa926d6eb9958b5495318ebb4235721d4991f53a21ca9478cf518998b74668a7d0faf116e4ca3d161d453917351277693345964aaa5556ad)
(br 118
(k 7 12 0x4cc7f50d7cc923aad2526495a8e864ca50510a5ac76aec10a113a8b14298a64fe6785b9824ca7a98a92a18e88b08aa559ea36482c47521c84a2a993fa2d5b2f0714e89ad3d564c826d429908b4e942b7958c116e1b481aba7440a863a33c9928253e6aab5689927445ab426218e86959499ea31164da859325)
(br 130
(k 7 10 0x116ab0459bd8a474cd18a9d92a641329d92840ad72f8ea72a323a18d3d4a9270abaacd429c8b9a903194e895117192e412eb2a1468b52642c88b29e6aab62b043e87126737468c12ae9d0ce4ea6c479192c9574bd5f3e98a8b9589b22c8c98a5ca34496a249516cd08baa8aba2d2b92a752228c8b29d33133a1d7c45956494993fcbe3ab7)
(k 6 9 0x192cd15a204b7948a0ab593254242dd35568142c9668c962ca64a0b728d92cd0ab468674c992c508f11684aae6a64ab65f15055b153197892a649789992adc57d6eb508b5b88764ab5e31d))))
(br 86
(k 7 11 0x454559fe244d2495e31d0b74788326e85a2dfeb108aa8e1245516305254eb245392b45a662568b11f339a89d2aaa29334fd2b42a6a8b28a789fe50d56a78e89fa86999065c9e24515647cd447a564b11)
(br 98
(k 6 10 0x26a40c151d23aab048d2464cdd1661864a3a205229b20a64a3aa108195a3a64a764a4742060a9153adc22c48a9d6e47556c1)
(br 102
(k 7 9 0x4ea3e6b053241d4912263a0714ecac1453a1f5255ca7c274fa1b64a4947d156a7a1a460a22592b702cc153548895cd44153e649f53a11abb12513b053ea7d722743ea2c8e992a320a8f54827d1f2b3252b11)
(br 130
(br 78
(k 7 10 0x30c9f09548a6a4f9022063aa326650c4aa8c4f8de6187d41c9eaa95c4445848a2ca71274cd226faa84fa9e561bcff2063ac126ea1893a667724a6daa847a2c519f43e94f434f845d6ca72b693d34176b640c94928813e83997439a054f438e83f9259997759d57539cc267113ea2c45b0e56b7)
(k 6 8 0x7fa84b9173110fa1167d588a74cd09508c342572b72121573313f093889f5c84867699a6f0950b045089fd54a691647cae22204b90ba50d029f0dab109f1febb84a358295))
(k 0 0 0x0)))))))))
(br 84
(br 128
(br 130
(k 7 10 0x3fd373ee428d2269f9f68e91a242fb23a4eb15332f23a1168526448a8a5cce4509734d469132267308b1fe56c34eadc5ba3a2345153ab70a6a2cba4dd4546c547fa8b1d958b188ba99865b6668d0b99994e4c89961a76430726622d2b47843ccdf626623e574d0fb3d91e9fa1d1a27f2f16e4bdf647ccd2711e7dcad3b11)
(k 7 11 0x459373c67e851078f91f29c8b95d143a9924694f3515a234813b88d33d33458469024cd16569f89bcfe0e4fc95bfc89a568f88ad44685d4ad074463a0fb9aa34c91069923a88992097ccd1aff23e6a8b0f1648fb3266aaf56c5418627646778e91d13545b255a4760ec5))
(br 130
(br 140
(br 136
(k 7 11 0x44c3ed1a4e99b1b11a1c59a4eccc20f531871baa86693a48b0c4ea9c26693dc5395cbb68607b41c9d071871b4ccfa10a254b93dd0cc328d337dcfc30e9a1874d469331733f7689f9f411f35999c59a2545891e5b9f53b2b)
(br 91
(k 7 11 0x61851986753b91646a4429e869f1ee1f51629d3f210b922cab4893e28421572409f5461431d2458614f1d27c3e98691a1cfc1647d4583ebdc8b31853b3453a2c3b4fe53a669d0ed1f4a72e686f7398a699b1b22c2ea75872b)
(k 7 10 0x418cd4fcd466cac9b9027f85d2067e234959a850a34c395a144193e20c9d3150254dfe09d619c4419868513e245865d0e242a0427ce22050aed9fc1c1bc5dbfd1a2373927cff6687d1772f50dda474509f62b9726f2041c65255972ed9f85cbb48d27220c9138b366aa3)))
(br 131
(k 7 11 0xa4a7a62ca426747a4aaa08399a7e7a4f6731b1550815a9873d5098b1d11ba09e22d48d1f49d8884688361c44264ff3b563494a86f0e2ed0c6234f6b71da1ed865bd24468735b97611b453b53f3d508b719a4696e20d871b16e4ccc3b3adb115c837b0d8b2b07527cde29d6e08f5893295a489d3342051b6d5c8752658b21)
(k 7 12 0x8da22952225559a19a915bae4c51412d44697220e7a85266362841f4a78da742e4a18d9ec8b5b88f1f40f68d2deaab988cac908959772197830e56a0a9290890ae51b6d149488b926656cd11a589864fcf63612a13f332bce32b0c32be564fd2109f4e9da469872baaae622fb)))
(br 118
(br 131
(k 6 9 0x336aaa2a84b912a3c55a5cc4450c74292a115af145c5478943508a320d72089255e33d2520f6b59eae62227a4ea863a10218cc320d3a20de2851765689d64a56333f)
(k 7 12 0xb991d548ea1456a54479564d5722e427eb93c4f743568a315627eb93dd0d6e0f7550f69588c2c3e8bb3265ea184ed639cc7d439a86191ea1cd439916085a19cdef2b5b84e6833556bfc88921445ef1322a27ec903ac84fa4547fcd4e226a755cce44d5fe27e7b4d572ad8c84ac641bc7f51955464f6b94842551e267195553a4fd335ccae22fb))
(br 138
(k 7 10 0x4851a64b34ad8cbfc3259a4d55a262cd1327fab4af8884091a3a992cd146648871d51aad0c93d8cd398cd61cae36fb1924749c93ec9106464ea4fa2d9a1ccc34744c6528ea228b0ba409315b895888c364b348e9921fcf188ab446d32264c364b165707)
(k 7 13 0x64a6b1b2330b12164c1c89c743fe621171320f3f4ad5a32464cc445ab4b9061c6c539869991e22c83568c94abde6b1911a6488b4fd6a2320a35aa7d7247d5b3fa2c1c57c87236cf648255933fa292b32423d929504a9ed9e55ae46790ead9abed9b11)))))
(br 79
(br 154
(br 128
(k 7 11 0xa32341fe5597247ccd1ac10e6888a988f999cd823c4735b92742cfb51a740e68f0953d873479733388839ccd235b85cccd232669188d8f9cd8211e40c2c4084a9748d399c46089dc7ce69d2164eae546b514eab8fba991f3ec7da4e9d0c25a91145a3c41ae4479f6ab99846a2c1aeaec11929d2e64618246bfc9d09d2ae4a692e546ad)
(br 125
(k 7 10 0x4142d42152a5cc14e71b11e5c8734e84eccc99a624ce4a50cc6951433d87b39ae56b111194953a5a8a4c1482c4476c952a16a4ec148cbb572a313a5c93942447c54a185aae66711319094548dc452514b88ae546ad)
(k 7 11 0x8d94650c50ce66d608712544897639ae51a2666320ca303896ea7a1895999cd3b050b9518518e69d2e56eed0f18588da760a28dfe267114a8b71daa31daff0234e7335b9435193347c1572cd13a559722ac27466aae67117b858c54cd14341a9c2c672ed7f892858c56373313a5cc8c28cc223cab42d0e12ad)))
(br 144
(k 7 12 0xfa14331c1d761cc399fe6d6087d8bb929f5460e6b90e6266735cc1c609537f9335bc6416f33099a9a66ff6092b14f531733383c051a49450ce693bec9293342e0e5bc043048528d0228d1b41dfe0fa53d0d6f194ec142de0a0a34aa64429325ba9c5ca325ba2222e2a0f65bae60b330952e6224cc859375382c960ecd2221362764f05929434cca1a8c849fe8594382ade32ed)
(br 128
(k 6 11 0xc98c91a192888ff3c63b333189d2e64623af1274b923a8f41ab42bf5319e3aa4ab98887b24a8898cb748e3ab504a91a4ec4507304838b92762263a9888c9d199984e9cd6f05)
(br 131
(k 7 10 0x4144191112b29414e6ed0b9668738a8c10e6a107da667388ae60a0714a972730735095a2ed2a0e64e977115c98dda8d11166819edb530b988d0e0a2227fa8a286522d433c457343085399250e71533d4dda9b12566a2a8289d2e5da0b58a9453060a284b97693ce6b7)
(k 7 10 0x6693910ab776bfc8d84ed0d3388850d334ec4439bfd822e49d13a669253b5ee2754e234cd27666735bc140bb7f98d2a18c9b5c89b2b64a2bf1b4448dab62a06356c6413a7109d94a541f87b3aae4e62be8f274a18afa3e66b931c45da3044e8bb5cc4412a858d91911999a54b9889271728d28a8d88da1a6719609ce0afb)))))
(br 74
(br 149
(br 130
(k 7 12 0x1421cce2456022bcbb20c7390c1c2e4bb4056b1106f3995e5db0450a36276221165d98c8360b3c3987320d0a2ec8322c45a3e220e69b0e2418ed31d0e0e24e23cff20c4cd223fe8a73ae9771960ac4314f64d88b24a9b15e7516a5793701136bb319069904ec9e4a1fca710b198d8486ba8ab160e214b52744588f578854ed751549e22c3)
(k 7 10 0x12564c1c569322b593011323255a4a4589871b7d8b113146839a358b2913662b260f150f14c85dbed0719e4cc0426d33255a89b41d012a68d9e2ad8a846931494b54c987070ad3fcb93199e137254cbed9b111fe22b2505898e32ad7da2608f5898c990cd47936b909b5aca6224a511132455627f222456528d0c6428c93d8b54ca6e0eed))
(k 7 12 0x1db1319a8a8994960b07078b14cd24aed8984cb3505838cd0858d8b160899ac60f05aaa0c1567fbb4c18c82472f50cc6990631ce0ac10cd3185719c7f98d323b4cd55a8df622244532cd18a0e6fb588a705c98e86fb1063d8e73346c160ebb083a8430d2583892c45f6a3668a1628fb13a5189985c95dac90559fe993258a3ec990993693b250378bb7fbed1a3fd32c109929c39ccd1a18b3361c1e0b01))
(br 98
(k 6 11 0x2ac5088f30556415015ba0420a44cc38ea844a496a78389b8a783c1444d564dc056e13a0f21ccd51d55c05828d101508536029d5bb244760e30cb71d4fb828c911ab7186ab2760299)
(k 7 11 0xa720cfb256418b73e98219d431925e5b8811cc99bfe0e4e455a147d9427360c049285bcae3223c46b04b7808a720cfb49429cb24ccce41c6497a0e5196f014288396f0178a743264a24aa14e4c97d82153ab74e43ee4ac98cbb441c64c94828b79592564c653a20c5ba253211b0720a187058396446885c5532768fb21646987078299c233257db2542cd))))))))))
(br 97
(br 129
(br 100
(br 98
(k 7 10 0x8dc35324050d7ea2c3a91d3f50a0fd428fa67075869fd324544063a17e1a99202fd45aa48e9fa21a772a49d202405fa8a84ecbd1b869fd32a705b21a7f4c95b4ac36a4d3a0e71b13a4896d4e13a814d88d1f244d129d21a0cb0d44a6516b7)
(br 126
(k 6 8 0x2371511b237558ec1c41cf950c94469624e82162a8b509072b683a151554c649aa521b52591a0e26aa112250a362b0d14224695a2e1a22c6d41d3b01)
(br 102
(k 7 10 0x54a6c4aa4aa713683a1498a2a455f683a4a1114aaa61a991f6136a192a32194a74944c63692c561a7c846aa48686b92a044ece686a560e2848dcc445636fb22b074649a8ba4cc34868ee4352a49c8bcd435a6d0228290a74f1434c72544a8c46cf144a0e22444cc47d928a91f4898c84590283a7422c839f64a9124a8908b44a661ab7)
(k 7 11 0x18e4a895184d9160eca74acdb3f12b399264d90145c8d6e252b71d424c51a6d6f2583846cfe45aa446e6e1d67e9d83fcc51141c4ecaa4d8ff2344a8d2b0d2624c44ea864a12a3e4894ec95f60eaa6a7225431a764a898683e53b2513a4e51a1f51622d130d5b886a8c24a8121a98a554642a6c36adc8a92a86aa60eed))))
(br 128
(br 94
(k 7 11 0x151424fe45aac9d062a4f0d918818a8b592a645391e19d3626ca945c1c4a93222aab488918759aa6d524d50d262ab4587f22c99116475594d99d074ebf44d4c5538895591610944cd50d2656a2470d06722e633554ba43f4ea5a91913afd12240a6e4a116fd8a840a6c8c9fa464fd35a2e0e24f257c9254d54b09926a9121a8d35cec788fd4d51e4bd3b86a2d9ea3)
(br 98
(k 7 9 0x22d3b070fe3cc544ec8c11555a35d222c815bcd448e1a2a44ca2dfa3dc55a2d1a264b7081a2c1d3b11097a661a1169927646444fd10299222ab8a8234819d96995d160f1d050a3e9a2dc8f264ab8e883a231d13222d6e2d48b8a2a147c953af9)
(k 7 10 0x2ae3a2ae6a8b067cd55619516a90678e8b190e6d33e6ab91464c84ca24cf8888b26422d9f117ea544ca224ed2b5b892a6445ade46444438eb1d116991254c92f4ae3b077ea744c8812667a2473509b5189b4d51e2656ef94e836a6cb70ba36a2d092128d8a867a8c45502b73a467c461a0f941d3a1f325445368f13633cf993892a228911acf9aa8c26e0e93a6422c9b3a932494999dade3ab5)))
(br 142
(br 131
(br 77
(k 6 9 0x1033b10d4e85ca057a24481628714456b3f24647a52314a18d8712443aad4d68b27611e71ad848ceb1b4ecae2454ea313a5e95948c868fd4ebb5424a488a750d548ed2f57267)
(br 69
(k 7 10 0x18a868c548adc49a761fb2546446b46b6a321a7e9254356e0e2914a50d8c85911a912d58a9d0712c8c58da521f44e9649da570d67aa486871aa90d4283890aed436be33d52436321f35b24d8a174990ca8d2524e9ac316522363618a594ea4dfaa1)
(k 7 10 0x18a8116b291a28c9fa6285ec64fd316469d076b3d521024e9735b518852454e146bd04d1c54653a34c535cec3f5421cca299e4b1ad3a13a489cd4e3f453942c516eb52525c8b7314fd27a75272b21a28c5aa4ebe10d42a1ca3548ada8cb78e6a71325aa4d6e4c4b914e49952a17e88123c2da4268a4d8b1b)))
(br 134
(br 103
(k 5 9 0x256a915f95c6c428495115ccad3a46c8b50a3c9ca4a89a362f468a3453a26a99da8c428ea99)
(k 7 13 0xf128426e4a53a64276da2e52224a9395895a454eb71e209b50c9492d4492b454620a4aca740a756e494a74c8878884dadc7f8ff50923490c5489519597b2517a4c9465ba9e9a891565484d9d48d2f6362e444922ab0c592a851e136752354616aed29a8d2a2a5a9a755b8458b7338851263f9d4bec54ccc42e4bda894d8888d9367509b538bd929454649446d34929d56e4bd1b12ba8c94a8a9d3323))
(br 140
(k 6 9 0x5eb3c334bd92a8c3fcf144adc468a72a4a6a74ab62c44116734298a142ff0b29d2e42884dbfceaa907129dfe5caf6462f4b92a49d2ad9efd)
(br 137
(k 7 12 0x40a6cafadde3250ea4ca0b1b13a5ac448d91b5088da8cb768c5426aab9788f4d64a1269ad7e362a622cf0bd13a8f16e7d929a209d4dc945ac6c57d3ab750be41168f2364da8cb75a8a35e85e9c49917a769d525216a2495114be6b31236266222ae622dc429331b8a8b5274a149499116afadc4cc45f2c5)
(k 7 10 0x18aa1274679c4b90fe338629fc62a2c9326e36994449fa9a2a5da2a4a726d9a1424c94ef962adc09b33a6419ca34da859a26c9912240a8d7a23c28d43271f23e51e9b4e91b4a511132285164ebe58b25)))))
(br 72
(br 149
(br 126
(k 6 9 0x494b92229294e494a315131456369491b09a38ca4b97493529a9fca61a6d3e422d2622d6e1733112645d164707)
(br 134
(k 6 9 0x2e56e7fa229b13f5466e41d3a5c9ac414bd44845ade2a7f13220f1b4fc4ca2c838da9d5ba4c416361cc9b5b87f0d63bd4532a7)
(k 7 11 0x4949294d88b141a29ac6d077ca329288399f2588b347484eadce913b114cc7484ea2d6e136671424ea2e375b448d117a3ed3b2513ab77c8559421fd27117194ea3d9f051427492a2049908d916651cd6e8d628a911133aac1fd568f0e95498a9913253936b7668ab2648c91955a3d7b15)))
(br 170
(br 94
(k 6 9 0x3f443536435321c4b97e82ba6c8b83aa4448f94547ca2b2547919435faab12386a4a3f5721fa8aa1b5948e0e1fb257c92508fad891a6a7135c641c63647c4d9ea3)
(br 126
(k 6 12 0x1252e4435325094e2ac9799c9794f1b5490d495164ac544ca0a0e71b48df62661a6d1278284aaac4452a9d0738daa4b97db3c505234cc1c46e46f9)
(k 7 12 0x3a92536850c5451b3d1a2546d12a899f6cf4ec140829b56e4ccfc24b294456e29d332309b276b79488b88c1d3a41d114ac34252f192a322342369a998a853a344aa762216e8913744d6e4cc560ac511510a4cc365e3e51526a82a2afb11a0e2cf2260b19436360b78a89986ca491be60e20e8a86d53ca5d213ab719f351d28aa1a9919e264b736c164acd)))
(br 156
(k 7 12 0x3ed193a453c34868b1265f64c45ca7f2527f0d172673690d2e4ab17267549073a51943436a0eb946bf49291924afb82820ab736cfd0786a74456264d467c1451a27158c8d11fab91194d9f48ca0a719292544c89115acc1e1abd06d8291a44c4c8e28b54889a7445a6445902227292270536a6d6e21a5ba0e4ea342350a5ba0483a654ec5)
(br 134
(k 6 9 0x29c9b26afb4288acdca74cc6c29e6a0a633ca67e19d3546d2f8a8a791bf497a4694a6a4551a4d59ae92325389b97867918fb22c2ba6ca724e5307)
(k 7 11 0x62c550505cb3e6a4d62a919350ba4ac5662fd20a2562a18b15428a688162c549b89b44c156e55d4f4c53f18b237ec647ca3231491c64506361174529c952e647317e89893162d64668409172962ade2b0708d8a883ca53516e9a8b74d49a53c559a247311f641d16314db2913136cd5fa08d9bc560ae9)))))
(br 149
(br 51
(br 77
(k 7 12 0x444891f241c88be4fa4151144a748a90d456524fe0a7f93f53e2285058c55da22e226b0ed5886d5c8c5334fd0b974bb5523f4e90e958c9491ae57a7f05b9128ca760a2e488aa49d7e831a14b12e436a2224aa12e60e68a7488a0e74aa5da083ca5da9aa0a4ca8474932a9669254645cc1c8da4a464f146d52246855cba57a3fc74cd4b709ba9a9954c458b5b)
(br 85
(k 6 10 0x1fb0d099869fa889db31222929fa4458af92b276a23152621faa123e2b3313a76826b2542a8438a659acf)
(k 7 13 0x1724e92c21b2941420bb4fd33c40ab626a8167b354224a88d6c629fb071a25098af913592a221dad124abd25b3d3a8f086a258a07174bf50d589193150d2323b5a286ac486b3d3a119344c594a6f150e9769fa62c1c444e97697a8919a76a1a4c84697d0d7e88917dd27f2323b5a286b3d5218a9921a26b1574919435fa83a348298a28ae9769157eccc4d59a76b3d428b)))
(br 58
(k 7 12 0x2a5d28b19e3fcbc24dd233c8b26c5ca4d0a1fe8b24d331b13a4d89b1fab12528a9299999ea945c1c4cd4234468c95074e88a96250a14b51e47e87ea6b257ca749e4543a66a62935414fd455635b262839358accccf458b91631518a5e9fa2c44a8e268a764af911511a4ec142e66b0d8d94d4153592b3cfe8f09d498e6172a9274fe454fd22a44aa49d04f4ea4c369fd16b7)
(br 91
(k 6 7 0x5a93a931262254e48cf914527c1d3a731052d4a91f29d259fc41486ad56220a891fd52222c5113194353a8b)
(br 71
(k 6 8 0x5c99a5eaac4697a096cf4a867a5516b119e414ed4288166a847487c9fe36b510d41445c459e345f23f60e9d)
(k 7 11 0x8b26646eb63366e5caa4ab0a9459263348dad536444829114a52b1905ea56627cc6dfa1113f4ed4a9cc9326c8899a2d5da4a5fa8b839c424719ab9d21725493b57888a712667a2c4547ec35119f8fd446a24e9fe5e0bd3f91539aac889029b19e8b1725aa4e361cc9326c48c50a0652888436a27ea844699ea976a2e0e85)))))
(br 51
(br 78
(k 7 11 0x1254644441c4b15ec960e444b90da40c95f6ed1f2678cf8c8cf24af97dc142de0a88a0e2529aa0b1308150c95f2c50ffa4a6e22cbd1b67e1ae0e2acfb25288a0a2866b1367c3467a3213723838cf48df6fd)
(br 98
(k 6 9 0x44a2c449113dd5b42a6c389021031546911103153e532ab26a3f6524d49915ba697498a0e8d45a843e5154c88dcdd0721b13105444fa4657a7ed6d165653507d4cc4536a9)
(k 7 11 0x10d3a474ac41f51226ee927e8dbed138a91367a84b90e23a4459c5521c44c4db251e27fd6d422c57215b5097c509c44d9562ad52b946bf42254611a9b58955137909378aba4459074dc342f8e2234755cbed52ed0e22327f0adbfd0ab94d90d3a5561165cbf445937070999b9730d13341d5b458839c483ae55b4dba5520fa68c544cc94156324960e712e546bd)))
(br 78
(k 6 9 0xfd0cf82c4d07083aa4bd7ec6446c50a8c828b99a9da8f6789dbb60e28c7134447946a17cc944a60e11efb44d9f0d)
(br 69
(k 6 9 0x464e91625ac3498b144657a3a60a7694d414ed4a61b3711283848dfabd8c9c428d7a136bd5887d2f50d5ac941f3314356a4550d5e9073e58b13)
(k 7 10 0x749dab911eab0e94dac42dd8a990c510d5eae5360868f1135ec6d5621ac53f542851d28690d136e941cb79f899131a6a1a3a57a9b8dad41d27ebec4295b74c6d0e46d562375b3dc749fa434bd8d9fd36a919e1053e91a86c6d6a7e891a0eb97688a94438b3d7aa3)))))))))
(br 141
(br 100
(br 134
(k 7 11 0x8aa0e6548d248b0f10b7789b67e494a93ee468388f0a740a8c458afd14a2b77ca740a24c8ea9b0754e932b740848cf94e932b7142fd45850c54988f99da2e65292b0a423de627554b345088f0f19d8eab714e7ba65022749911eaf1faa14584d92244d167b24241ec298a6552c5043c45523e48b2c51e4548b1eea94c8731fc484ea4c9ec48a62f741c1ee92204fe454cd262754d87b1fc7554be54695)
(k 7 11 0x14541c4fcea4fd0b1954bf47d9161cc45c24f729c83a8d2a26af7262fb08b90ea11464ca55f71522a4560e0e2758cbf5520839c5521c4378ea0ae7538cc546957cb343f516143154a81ee22f722afb09b78c1c8391947c8fd642e87b7da3f454767e2645855e3fa92539ee56fd54895284a916e2de4a9d08b5093a54c7454bf5f2c5))
(br 142
(br 134
(br 124
(k 7 12 0x50d2b1469b14e479467f2a42e93228445a460ab71365b9112dd222dc3aa6d322628899552cd1120ab274fe4da3ca3489524caf4889374d96e3f87d225521fc889e2654c92b2dc44aa47f4092b1169b2a4b750ad4156d115711448b54088b075929cc959163b99d4210268942751114d99d32c5)
(br 123
(k 5 7 0x245111325abc4889227b222265e3371522a4752656a1dc8b62cc42deafa2e6ecf)
(k 7 14 0x3348d28aa913f11707b78369133f41ea22567b2b250e722aea33f2a245c1c3388d45b3d4250c54cac24d0aa886f216df3f127071263790acf90837d644699e838cd0ba8d06d4da667f5168c142e9323a851cea4ccac494b9959ed6a5e80a288a14b2a194ea90ce9b2dc264b74e8a18b25f2e56a7f9f854932b50de9aaf66212b50d3a7f17a45a6c2e8855e9354dcea4caa59ef1)))
(br 104
(k 7 10 0x8ac4ca6cadfe2a4b72360e29cab28c9d2aa997cb348389914ee97f8258de7f24b271469b7caf45494e0af74d9c338e72b7f84d956891169911e4ca7423d5e26516a17cb144c98a46893cad2541d9a15137aa4519325487b50b344c94254b14ba0ce519d2a915e8aaf42dcfe579135262a54b144d952132b74595e49546cd44862a44a119ee918a469f22de2b2b1425498a46c1ce705)
(br 116
(k 7 11 0x10731423535142fd66907414911eeab62a2caca921bd4222e9fd0d310e62ecac1d69241d42146628d7e83aa561d662fd3fc32945554eb07668a0a62fd08995bfd051164dc1d8aa912313567a56f11353987191cc5fa1bc4d93267bc60a4aca1a432310a6291628c524a2a93acc5fe14eaf11a11a712059a26c379c50aa31464acce33d5b45aa60ebd)
(k 7 12 0x4852b316628a9357b842a84c582aa49898a7891533c62cae0abd04c9957a334b72a47f1527d5a878ad41be62bd928958a945ad5421527f19c258a1b489988a2d8af9050bf4c520a62c85161215c92b1bc3dadc19c8b9e975421758b0514262a62fd549430cd82a2a9b17298aa498972fd15253b157a2f45499a2a56b3124a2a56aa1040a74a12c8674db15f307))))
(br 149
(br 51
(br 124
(k 7 11 0xaca4f2514550bf4594593f99e24b2756545a3c340b13c5367d92892d35421fccf0a1a699e3a9334786ad492905455a2564aca8b4786af45496a448b726ccf2e2a2d1e1a2ac4e9329b2dda2cd106558a94d89d26422c9b4e886a6d35549a44c94345a389b26b2913a593f84e9642c9fc2a5365590eb6c5)
(br 94
(k 6 9 0x548c578c1caf915a399efb26213a4cb168217283a2b45a38e99abf4998c5ad99e33e6a1d262ccccf3348399f25acc147e905448f141478a5298bf60eff)
(br 84
(k 7 11 0x83a22c50fb88b34445f7150cf9a94d3eccf88c343a98a868a0d167e11a7f4a44298b330bb5b988b14a474cd5118a941145315ff2983bf43d956284cd4d90621a9ed649ed343a6b3153f957224afc54accfc1a51707998d117268888a3513550cd3d8fd3a8ab2e88b2ad1aa12229ab143fdfa0fe50d651ae9ad8851a2869d238a2d9f05)
(k 7 10 0x314ff2326299f05078ac53514d78c442c4f136c14fe2c4589d43c69a204b18aaac88a668e16a99116a12759f0d0fb29aff15f0762929444a6a2a4a60f471117fd6d9a27f3356ccf19f270995595e56d42c50a1adb360ad1))))
(br 87
(br 61
(k 7 9 0x41453a0aa90d14c87552d352528896552cd10d3e4b2b512240882a45a2444f9549113e6963e47cd566a20e7f9fb291223351b11142f92cb144895951c96408f9a587c9fb4721a8aa04b223444aa491378fb41448bf66abd)
(k 7 11 0x7ea0f1718aab1a254c14bd17a828f118af914e49c160e2a44d6626d1055497b07106458e649be5fa711fa4450d2f5054486697a4abec3ac14fd8a8c53f42f5fa5911a2f4957eac60e1475e85552b35669c48693a4356a22a8692d7a7f28e4994724e1afd26a2b74924ceac57ca3c498279d51699))
(br 69
(br 44
(k 7 12 0x89be47cc54888ab2ddf2cd1117883fa3cb77cc34ab88a388f941d3a2742a52b0708fa7aa94aa3268d35fe10b3510a3da0ea91524eade8a46442cd41c552ff1531113ab766c144e8629314abe441e8a98a354212a62a1b4d223152521bc9ebfcb782c1c5351a3acc5521c49d25562fd)
(br 72
(k 7 10 0x18a51e1af110766bfc2dc95868a95e868a1ab766be4479d2454cd8c8e95888c9748d5081769a953a432a643e97a669c552344c523ecd27266a756f050a97498a4a8a131495a694b3c53a2a46d3e413c6f54c1ce2fd)
(k 7 12 0x7717c5496e7f844aa4b71bc44cd43e9d2b18282faa49d0fa1f495989154c5d2b17eccc0fd5e844aa60a6f9f854c1c4e92a2ac9962be49f1f08916e2353315829317e89516f297c9fc9a8f183854af468b34265530d152c57c868adc1c6da3e93324d9b131528c8e93466a19ad15bd160a2a4b70953a562153073e4e34526a5b8e3317e88c9d27cb344489583c142a52a8c8a974bf5fe75)))
(br 57
(br 124
(k 6 8 0x14ecd09524e0efd12223eab19aa74a9ec3142444e9d5fa95508869a2bd255628f0915496a628a2a0ac50a282c353ab7)
(br 131
(k 6 7 0xa986945282957eac48a8b70ea7fa55fb2914e508418832454f45548b5bf462bfd590a153aa52b05)
(k 7 10 0x10a78c351112a5491e2a4d15bc144458a11aa182911142fd14e508a193c152a43446bf45c92a234915b94f0554853bf57a7b111628e95e8cd2f5f624c5ea9cf1868b112246aa42f8753da545492a53af5fb311625e87511b291524aac4bd445f62c48885f58a548896220d1aa912abd7e8e92dcbd142aca229519a5bb460b15)))
(br 124
(k 6 10 0xbd415153f53113a5a97b2513a454995eb445480b31558a3c995e84aa3cb72656a24c2c9d4691b4992dd3b0d16e4c84caa4ea156539ec20a4b4eadcb2c5)
(k 7 10 0xb1264b51329d262a699e23e2abd0b9262852c5112661a2c4994944c56a758abec5b8e92deb217a710c5548a94ad34f63c52710a3d8baa904e92d52b74488517b250e9549d59e254689d468ade2b051412ea1a14e5caf425488b150da6aa4f62c6b12545b82de3274ac68aa912a92af62a2e443562952829aa225baa49aaf662fd))))))
(br 72
(br 94
(br 134
(k 7 11 0x27e829bc45e2a83a0412d7ea55f28283ba7e7b9adbc828b912a5c9ed157e8a8934957c9fc4566a828549ec5d1466f7cc7c255253d9134947ea55f2f71433f4fb3c69a3ed1224aa3172fd918fb3c62a13c8b8387ea543f9fa548f4929448abc5f347)
(br 146
(k 6 10 0x2c2b2c64c54248389d679195c98a464e2fd1154d9fa38be40d2952b298a7f230e3357e849ea69f9bc1b59f35828fd7cd54224d10d11e9c5f22e48c9f483a26713160b39)
(br 140
(k 7 9 0x20e62cb5351135348992a5d12a857d88f1467722c42947537fc549a841a2cba2249ab3d07389074fd0a59d4310738d54379077f9f4c59cc1462a0e8a99e45423e7145c1c28d2a22c9b38b3ea63145d48e7efd)
(k 7 10 0x26e2af9033e6a711476368c1498bf48a91533e0a1a315415f31304da54f1968a98a859e72b93460a175312e5fa0f6af22d8b0726a2e4957e867cd60a2562a2a4989a2a33b82565af919e5c98afd2c214695a4c568e2544be92a9a7e33e6b050b3a7e7b33d2a5cbf44b53138be6aafb))))
(br 134
(br 124
(k 6 8 0x45bf441a649293244ceb472264188f3f8a34d96f3916e22caaaa482ade263f4b70caa9418a90fa9907782add4ecd155549420afaabf4555627f4788b9563abf49b1311d445976c6aaaa54695)
(k 7 11 0xd13147b88329c564dab97e8f10a32a4b98b9567b40cd45c87d9dd0a41d3a41d2ab11722e5f6334c5254f63151311085b1a722de8fae4c52b288a54f62e4cd2545190a5ba24ac96e6d0b93d8db399f95924c45adc8f93722d276316e45ce60f05))
(br 124
(k 6 8 0x4b468974519f62a60f4d4944a8a11c48b92a7492850962730cf47e62a94abf420f2d389fa1d4a29fa6511e389fa41c389fa7551a566241d0510551957350a38aa0a9b22a82adda2cd)
(br 104
(k 7 9 0x41de24a4998ab147fa0e2530778840932ff132fb8ab347f98a264fa41d370ff4ed278cd351a20e8311aa720f3724a44a7e28e0e716692d06d34d3441e2e459749687d1b69ac523222e0e22d9e8d0fb4669a3ed198a845aa4a383b36c705)
(k 7 9 0x5c8acb3dd28d03aba65ac5232749ee7d867913193160acd2aa509722e2aca628d2c5d2fd1f60678aa22fb6685ca348398a2ae32cd8291f41c48e8b1905cbee47557ecfc628952a462a4e0a314a916291a55fa18b1509ad252b051722c5494abf5f62a44690241d4e20a83cb552c52929abf43ee6a88b35d317)))))
(br 156
(br 51
(br 94
(k 7 10 0x7f83896262d6c67d0e0b192b62b33f146cf82ba42b3059f99e7c9052b21de8ef99bc347ca0a1ff05468810e28d20a9d8c98a28c3fe0a7ca0c3a531418c53a6b68b548accfc464e222692929599f95d3707)
(br 134
(k 7 10 0xf741c839f74d1ee3442759e817dcd46793133dee17cb97dc44af8cf41ea64dd3b1729bd667e2b33f33cee41d1345c145b9364148913665548408ec509524dcfc3f96e479327719e3fa2d6a0b534a6ca90ea2ad02a10be2193699628509625d444812dcb7a8e9f97f45db53af9)
(k 7 9 0x67b342660ec520f050c518afb8889fbee2a3ed071f656e32235d335159839f674cfe0aa91112228abec4cc1d8a4a449532f10ff4cc547b846aac42a65f71166b447da2641e6216e4d9f64a20a205f7254e832aa4b522a4eb459a2d4a926483d3454932cd26a7da0e1a44f132408d3411176d92a758af9)))
(br 65
(k 7 10 0x3ea2c8c87b41e1a74aa4549f220b071624cbe61a9d1163e4839f2d14e88a9d2ff21af709986be486c1552cd08b956344a9a9b0d4cc45ee1124ca2c4caa60a15245a649d7cb142a454abe0e15296a6ae91a3157f8565d33f4541bd5245c1e0a2a4344c54ea3c45a65f2bd)
(k 7 10 0x54b3451a5a2a52d4d5febd19a41d7af108caf45eb45fe26266aa4d17dc548c9d2898b916e7fc1d1311a4e87166c64e954c142a66222c98cb64a4e838937255e8a913ad166883d34bd13254b358af920e1ec5caf4f72925cbee9a19b1509d67bdcf19a8226b73da8c50962a8aa489a2e0a2a426c7f5a8a1628d12853a8f1161fd0249a64508fe28ebd2053654a8df30d)))
(br 65
(br 170
(br 134
(k 6 10 0x958383a532fd91ac43c60e05158bf646bd091ac5fa17b3f78cd478821495549edfb1114e3d888a64b716e6d1ee7e2349b2a55924cb783c1411e4c9fd7a2659a132bd25552f9)
(k 7 11 0x10720ac520e255fe82b3466a0e0cd5bc645bc1c46ba60a48c1ee7598cd5faa905793aff62823632ff11a4cc1d9a20e7d1d21ce0e8d24a83b360ad11fa11f549f498bf58a25483aa445a659af91e224648512e9133157f8ff1cc3a4de164e99a9334d5217fa260a41c8a9cc8c839a9c992828ca62a974c8dfa2548926462aa5f2bd))
(k 7 11 0x12a20ee95488abfc74bdc469330768883b45f2cd14d888346334d455fe4d48ac7c4ec95f2c51238ca0e265d2495f2fd0c527442aa42569a44aae2248d1541c8aaac515894d1237e9e3114c89d13a589527513a54a65f30d22a233157f89d22c4a8f18cabc8aa1aa983892c1c628af48c7bb3c64838731332591ba449507589e30d7e8d123ec511e162689e27f4cc342c62a25ab193c95f2bd))
(br 124
(k 7 13 0xef2792ad48a9a249c9b92af492b14548959394b1622d53715125534995a92a2553b27142a9b68812c44c93ad113662952a1a2c3431525839252554586bf44b4e22bc45aa58a688691a3450a340a561acd)
(k 7 11 0x314cd136519fe12151cb60ebd1197f8c5334bd83bc4335f63eda223268bfc51a4a4a9a2fb5ec54a092394a6a20ec514538c6426c91a8ce2e91622c471a2c957afd2427887e9d2cf1fb2341d151275149e465498ad356220ea8a052109b67a4683ac4f11a23f507589e291d34102a37d88d26e0e1733b44d27789fb715e8689eca299acf22a4554617a3dd450afb162fd19a5cbc66b0d))))))))
(br 123
(br 116
(br 145
(k 6 10 0x3151709925b111ff1d6291d4459a7e8ff4447fc75daa91523fd11768a11fe88aa59ad10a33a9372e445a42ff8e88eaa42e4fea726c4d4ff4693540a8e02bd)
(k 7 12 0x3143160240c5c768c57885a98b0126f1d4584750a3abb4444f6cd2228e93244b1556a9111669dad10ea29cab28e3a08b549568980af468893a0440cd57a15211b352062ec51e2061adcd467448a367af602474ed1525a8a7769b42451d8f9ec1d499234895e96b4d080af54629a9a9d501474ed54b3e1b3b2223b5a24057a3346698a911355ec062efb))
(br 126
(k 7 10 0x17a7b09d2559e2747b11d9f99eab548cf5ec648b91f5ec047c97a274b90c945c5c474e21cc4da74b948af632159459731713645972bd80c8c3d9114d60212a9a9b4245013d99f178692926b0d064ca4f71f1226499f1713a5cc8d5248d0d09ac5c55cfcf6678b991a4433e6a91c057afb)
(br 91
(k 7 11 0x4044c9234eb143b5058ca02a91da92a621228ba68326968b89c348ca024067643488ccc26c8b98c4dda4350522282a1aa912588a0a86a659a2442149186a2282a6ca12024ec8b86a658ad120218c9b1359c89d769396696a62a2e26f9)
(br 136
(k 7 12 0xab1567b0ab1927b54c641ecc58bc043167280b448b91d45e020f683335a23443dc5c3d9a21169d80a658b23099458c51164cb4517918a310d51c5c4d8c545a64ab4492119a62b4466c5c22e970d3d8ed33427495559370d6789ca4e9aa8caa9929512aed1324ab3409bd45330d80ad48b895558830ce8b4cb15f3130c5335170f70d488a291a4ec5c9aad4c507b8bc36023343dc3592fb)
(br 146
(k 7 11 0x9d62be5051f61f2819dc342f4c57ca1250c22df3133ee1b471f252d3b86c7421a7cc9c9b5a90d5e8f913b2362c041f727808a1245018688ea0a8921acf09186831c9e02918f189be53a13af94344ee1b1d22e869f278c056a0a17cc4c50c34869a25cce44ee1b1d769134348690daaa4486c742462619f3b86ce47c99e9989d2e473919237dc057aa3)
(k 6 9 0xcf1139abe44ea2e8c8f9869f70502e5f6a9346324eca72e61aed1238c848be43447d245f267cee1a21a89be489b3c9ac8e02bd))))))
(br 87
(br 131
(br 153
(br 149
(k 6 9 0x11119b0519a82a2a8d22a1bd1107b3e94274bfe0aa922a4e4a933466c56225643dbfc5e92a6f82b143265219a8a8e6952a4bda29fefd)
(k 7 10 0xd11464eaf4c520a769d2a9101628cd202c56889d24454dfa8ca77391fa2749162c057a6b18a23c4563262a057a232bd1423fc8148b15a21da62a043298b29242ff549ec7e95241468952ed15223d7afd3a88d152fd11ec51fa409febd488b53f4c52428d2326288ad851e7faf6028b))
(br 159
(k 7 10 0xa786876c34f18aaa474a1a434818a891325e2c50a9c55da4e8e90f6a7868bd3b5e31911a20c78882a9e1a7b28e8b548204d6458930b28b789c44565211aa7868a7789ed8a274f128e2869a94c35fb2b1a21ed5224c2a592a786864b34a94e8629ac6487b62a9c76a1a84a4d02fb)
(br 177
(k 7 11 0x19b5b7ea2c18b1723262c554f3b22efb1526292d788c58a8c90a98ebfdfa1e239b14418e6fd26428a8aaa59a515155e90d629ed4e21a82a2a8d07190901434f941672435e220a5d8ab14459154abf5272b)
(k 7 10 0x11717b45e467b0ed548cd8c98a3fdfa19a51d7b19115a3aa42cb16268b1f2538275a24e51522af15ec645e901245a27cb14d73b24618af919a7698ad12c2a2c5e7245d92fb20a788cd4551a28a66a2b470e62f4cd3da9d5247454c4482a236151453926478a70ea93a2c84408e610cc947c5453926f16291d0a791850ca49524af91d2bda389549d15fb2b))))
(br 126
(k 7 11 0x2f456cab74a031709d4057a434f63fd0143517230bd9a8b1254869d335444c98a9f23150d4c4f97f81c4ea62aa49512a4eaf5010992f68a1eec70d91cac808931ce562232b22e1ee571511739a1a4ec8c22a87ad94e4349d2acfe14238aad0d3dcfd520f71722f1548d2b22e4566a24e9d91c057afb)
(br 116
(k 7 10 0x11d4ac2f55611a23523359d9274cc5a848a2d8b1595c145a840a358a1314688f44cd4815ec04346224d63a4c642334b53145a882b458a3157a17a62c76b68917b3195bfc4049162888b34c522e95c5552256cd08148b15a222e93c057afb)
(br 136
(k 7 10 0xc58bc047c8c527493c3603232624c5564050d4c45a98a894591708ba5c347699a2028b62aa462b44f62544aaa53519a76a1b270893db15f3130f63143458a7b7f89d12a49d32b5093c348d3db16021a27b4fd158289d12acd13512b2780ad444878d2c4092b274551ec57ccac549237c86293b01689013262e1524a98b1595864a03172622d4c57c88f8acae9618a4aa452b3267efb)
(br 81
(k 7 11 0x27e8ac144557a68c4c8988b91c3443592fb12a4e90d2628ac5d6a48c0c28b9ac557b010a78689d21a7cad49986526a6b91af602115869155ebfc22f355a9155ec050526a434ab93be62619a5abe42353f8a9f30d1da66b45f739202648869195ec06461da64bc5051393264ef98981fd933f19b171274e96af9093be6029524e8a8a5a4e7180af5f725)
(br 76
(k 7 10 0x10520b13049cfe0afb14b7d9e2425391f74b4551a41489bc43267efb54913192fb93c342f63a4150da68bd98a4621a8ba568d8ac0482a02255f625705212fba18c925649c1451d2b89be424cc995c04255264351516af9408cd64bee4f25)
(k 6 10 0x95c1421b5924cc9958326963264f2b62be41269a993279589d1f2b52f4c5a5c0478a0a2d5210c9a5b1495c9df313076c9d3a5a81fdf2b53350212b93be52a09ac9d4b809c57afb)))))))
(br 81
(br 125
(br 100
(k 7 10 0xa12555214592a8492a747fa55f2ed049dff214a95213188a55f2cd27efd0c654829e7ea94687ea7253d8c4cc2415532928912254f3f6689fa72838a12264a814e89d24f0907b509070ff25989074964288cfd2b0d)
(br 128
(k 6 10 0x82aa4d10b949e5a5351125af949e1a45dfa9522e2366a86892c9c939117f927a2cb5f2b510549d1215718e6b3926a5aa0a92c9df29d2123e6428a90d3e515a58fd0f94e8f97fa664ebd)
(br 72
(k 7 9 0x4348aa0ad122a7e9153f68ebd15293be47e8813448ac3493be59a3f47ea4b275e9dc4b59a4e90d4144a94f1526a91bf6c7170952760a06755972a97e83d8f933aac7ca759a14e8d24a53b3440a743e511a394e958695b0b97ec7c91d5413725848954962a2552586d1d7b3f)
(k 7 11 0x112a922ad10896696a48d134e84cb34b520a9d93be46696a7711546a52235258689ea1a92be49ab453a344815ccfc465077689aba62a4fdfa27f1920efd12b155e83bc9c23294c5492c9d424a4ed98cfe1a2547110d93c95f20555090740c343294244a263f49fa0eed389053b572a910d44d255a90d6690d0e2508a11c503254ebe67275))))
(br 137
(br 165
(k 7 10 0x6488b8ea2af11da88864cb48b48e1a19aa926b0d2f62aff08b99f355a91522a67cd57a45c45a470d88c046489d23a64b3445d9276a1a95202b588878a745ea444ec742130d4a8950ca4498d3ac99284c63a86a2c4c50d45b3454aa2bd24a86a7672f9)
(br 147
(k 6 9 0x2e4f13e4848ef0d17a8b9f35b1a24062a405397c99e41482a1a4e57b010cd2f6a227292d24f14ebe6a69b1e24e60a275f22f49d13b3944602ab)
(k 7 11 0x107454ab1e284a027b2128a91580a2c8aa03531074560a80b4483a032120a3c50580c5c1e551424f64e5561316689d3eadc4a9423ea2aa945be4415011014ac8480b44848f180af48ea03173d8d12f4a927280cd5175585e8c976cc4325019aa4a9cc543a92280c1d1733)))
(br 145
(br 128
(k 7 11 0x7ea232786a543f49a92b2786a749d99e476422762e4748ea75f2223514d474a232786ad49a9358493596a2a0cae91ec2366a8c9fa6b9984852d74a7292d443d99f351724ebf6960d7534e4fd11d359324dba64ebd)
(k 7 11 0x43486b2486845b4533669210cf434657a232812327543492a3ad176c1c475d20c9668c976c6476a3ae9909192428c88b8eba57a264bd474a1b2435c9e1aff0bd928cd262a983848a3a64c94889432dc9b92cfd2786be44e92a6489fc64e92e5527c9252e449c93a7e714e8915cc64468ca7f972e95e92513a5e94e0f6bd5c88b0ea7b4aa44508a192b261afd))
(br 153
(br 131
(k 7 9 0x80af42f50548a02d104f80c5c2b3392b3015e85e9db3917b01689ac405395e8b720a5ec05a23b5051da80880ae60a8a95476a0a8a99d533b0fd4657a484bd038bf43b4e3195ece4ea414cd3f4a920ad10957ea32bd488fd41442632274f17eaf6028b)
(k 7 10 0x9ca22475d21a274d8c5ea2e11ab768c763f050ab9f916474915e82466ae98bbf42629ac75525ebfc45cff8291f3f52a5a94d0fd4aae5175e91f1528d2744762eb544819516a91222aa5a889fa9523a548a92362eb50d647a3e9ca4a23e8b7eaf62b01))
(k 7 10 0x928d15bcfe3b0523a49d222559224a53c3672f917a4ea128a92593c0440a6a4e49ccd60a4e5f249c7c893af62a8116a4257a102b527512272b521a409e2bd67cd60222b0119af964c5c929018a88ac04b3c75a22a5257c88ea0440b262e4345b9da21b3121b15a39d42d5022a4d1948cd2161a214a95cc748a8bd4541bd368cc368e3450d5ba4414e812a49586b267f07)))))
(br 69
(br 153
(br 131
(br 84
(br 128
(k 5 7 0x16a62d0462c4462832d148fbfd1a28b1f4ec1462ac23fe3ebd)
(k 7 11 0x414fd20b131a35b1497e88ab45da4dc68d6c3fdfa76a0a7120b139c9d43f4fa3f6623f4989d3151d3059c91511574bb41dab11bef7051e2fdaaa0c4458a668bd8a873037cdd1a444b7669960a3c4ff7ea447882ca5ac58892912b118a9592dc94ab2525fe0dea13a68b7b0ff4a87fa227d6891162db60a2dc82bfdfa08d689f48aa8488ba42fa3e445d28314944e0a8aa2210ad194964455a2749d5db2b))
(k 6 9 0x80b14668389053a906cd68adc628754056e9d20a13b053b49caf6323456e3a474af4488ea8b91595a55fab1094a0a957e919314d133a021fefd0d182a3522a1))
(br 126
(k 6 9 0x7b3fc9187f9eccf4fe3ea905499e7113b238c92b2ac8ca3aa9748ab48e02bd1564752333e32284a909120e6aab748f148c788c95088f55c560317)
(br 128
(k 6 10 0x2f4a6cd45493148c485532ae5f1562a641ed156288d274174f6c55496b110ab3fd521112e91aa95a88a91aab11d2eaa58a2ac8ea6226b1d91aa57ae91526289891d44aa56a48d3ab7)
(k 7 11 0x3a444537256f17488ec951101ee8a735492b47556e9137548894eade3e44492a725ba229d16ef145627050a94c56e4c62211f4c5531101d63ea976882c7c8aa659ab7688ed142cd2d455af495a22113372562f66b5b8eaa5d2ff))))
(br 145
(k 5 8 0x2a4c5888c51330d5bbe47484288347553194e84ec4442a2ab129a45592b7143250a13da561afd)
(k 7 12 0x86902415e2e908ec15d213b055bc7c3b4509531d4091d4ea1a4645bce49178892a329d434928a9284b18cbc68e4645ba0c9121b158fc1c435fa13b053f47ec356e1c449cdc669d28a9da810c5668c524d1f829da7ea74669528a9317e8fd152629fa37a563e214c53f4b749c34434a17e882a858a129534bd3b62a86a234754bc60f2b)))
(br 147
(br 63
(br 125
(k 6 9 0x5893b0d16a1b53af920a1d491325018684253af916264c364a991325892a2472d095869565ccfc9d54bf42e552e9)
(br 149
(k 7 10 0x265112a2e91329f93a3446887b54b36222d4b12a5d25bc148883daa5d216aa92756f010792c53a4c84aac44ead45a9ec5aa66222644158a868632650580a756ef909a9daab2544aaa4f64fc86d8e2a2744ac35f2fd)
(k 6 9 0x4243253b170f9929253261a10264c5e02992dc828810f12e60a80aa62ee90bd7e8fd7480f69588be45cbf61a16b0d2a49b16e9d80c8c78892af50d17a67ce60a13b397c8b716a4e8f962c460313)))
(k 7 10 0x24a2de1a284a9748fd2a447a76034b13a5b8d107b82a02a974cec6293a2a48faf5faab1f25e96210117b4786a2ef94e81dd2280af50d45dfa284a974bec86a0a2a4ab889d22a5055b888a54a93d90d3a51117a4b552fd98854ba4548a925542fd152b78a849a743153b11047c353afd16a4051f4eaddf32b))
(k 0 0 0x0))))))))
(br 93
(br 102
(br 131
(br 79
(br 129
(k 7 10 0x8d26491c8446a8450b244a5234c89564843cfc7988c349b9112f8fd438c93b49fc4536264c99dbc43aa3a8888d0ce8776ae40cf3b7788e8859497c358cf3b6288526536811114a8f1172917e806743c45213eae4444c695468494fac93b51d092cfcc711102495933b48d36d5)
(br 153
(k 7 11 0x629cc464e7172527fbbc788b92849539888bfc628956a9ce56355091cc62bfe424f1724f4b97e8858c98a0a12e4957e98a73959191fec5908f13fc408b9284c57fca42548539b241ce525c9feed77d5c264852e6164458a264d51aab943881326773f)
(br 145
(k 6 9 0x45c4ac245a8fd3e5da56c951a6123e636670c57c86aa1a9b3165a464c59086a9723561a7ccc41ccd545a4476a525ca2e86a85fb57)
(k 7 9 0x409929b0c99dbbc5ac81326ae284b58ef7fad4ce262952e4e91fa2362aa176cac19d3f4093f5c87d2146ab244ee2e4ee12818d9091dab922276b54c610aa710288ad496bb46487ca056a564c98b8d52148d256131b39d0c3e8f69d9fe11a7d11a425f264a54e61734318c4c9254099c4ca4a890ff33a5616a3))))
(br 64
(br 81
(k 7 9 0x38831c36173b0999eddeff0ae9b0ed22e7dbe5114a89ec5c476124a5daef50a348a8ed22f15509494f52a26e4a25492a6c9292b0b86b2442e1a7c84ee7a8d42c2aa127f8b8255253f915494e33b81933424f93b5decf)
(k 7 9 0x1fcef103929c48190e9524681b146a84a8958498d32af1aa4c92b3ece60e72b1217da1263a190d3e6461234ee12495f676b56069b22e1f721424c618a3b5de8b999171d32113264c36460e31721276bbc8b9dec93984ed330922c64a6e06a1))
(br 74
(br 76
(k 7 12 0x1113b4769fa851de17e069da47091118190991a6c3f47ea8662a62f9918713bd1564c6c18aa8c0c30be646137210fe3da859248d43484a8c0e230d1fa26290c8cc9868714c5dad513da184dc0d0b86903136a36493d4948bcc5daf116a7786aa2c8921a42643233190642c7dbe442cc70d3bd46ff)
(k 7 13 0x10d28c9b3ac447d96af912b3d90eed136424aaa62868769c4f144686a73d876c5c88c350343b54508610e648cf6a1848919fea17e8a3025a8c73263238d890bec51a47097f9c5f23f4518f639a843e52b7f9c5da232849c4849db31485aa0c639818d17579cce2351fe7b88a3423678c5d0343839a1daa4fc18e872b23686a66ef3d8849ed4228481a2e71444a1a3e98a1a7d9da7514e769ed46c9))
(br 69
(k 6 8 0x1daa108756b541f2a7629231da94c0c4ce42ff26e9093b1db33779cd428d20626e461df337f8908ff77ccc495fa77937037888912390ba4ad10b91c35aa99)
(k 7 12 0x2349920c9d8854ca9c539253a532870999182e6628d265da9b0ff07153b151a40c86c8c3fd1148e1a434ff6298d32f9146508ea769922069b07f9c4d64ed0650c64cccf64cc5c9c4c6a728c94a668b88dc5d338a955456122931d4c5292149994639c55daa14683dccc428853f9370313640c81b261a22b337f87fa8d257898d32ef)))))
(br 116
(br 129
(br 76
(k 7 13 0xc52d44a637491db2127a595552d49bb54c59093d40853906852d4d5868d51aa9f13e41936c7204bf2311b948b5356422a29fb561a3b53148e4a6d0819287fc869a1e3256aa2494a468892317e922861a0d5388b53aa2e425649492963a852118f31368585294466f0b252ef3150315)
(k 7 10 0x4cc14cda2f9722e53eb516a0be8b2e55a24422d2315558691e43eae44d98a914fc4428c62a7c4ed299aa864628c5fe6aa18a82aa85128126228c9f9189f5a8634a44087958e53152529f06745902ab50bb44d90d495194f86d28c9b2322e5369f918712b428e164da462a3c418d26ad102a327d12d5))
(br 119
(k 7 10 0x115109288ad3ac7485a620a350cce2b2916a4250b0a294c5542ed1fe4c5158d8891db311031585a7c5688b3a8509470b2124f94642c8abed0950cd502285dacf0a4c75418d91b7d88ab1c2045d8ec6e124748ed35fe3fcf10a38ea4a3b451ca62a8185894c2e1a99)
(br 99
(k 6 11 0x4cc2406d98a66361d4ed0e236a1a9991bf44c8ad2665623218b338ed6d120ed3563262a925ca7c435fa62a6646ff050923155590944488c544d94951c8d32fb)
(k 7 12 0x13649ad410a92bee6a496163fd0b76a847d9fe0d55aaaa7120d2585a642866a46c2e6468dcadfa4ac7e88cd04ed10250c24c59a919132c590c8dfe50c284c59acdc55903250b53da423c4b51d476881299b66ab985a7c559328a91b0f14cc2d9e2048cb54993f6470d))))
(br 119
(br 76
(br 134
(k 6 9 0x4bc8e94654ccf4564a33c8ecfe870b26224d9e27e98a559212a8124df31b2522865f05d44897da58b1d12a0aa8992b26628a86f24c93a772909550b259f03)
(br 138
(k 7 10 0x13342d030a1206c5979032a6ed20685ca64a8106d37850ca526206891f425682fb05d51a06a124ec540c6c40d0b3e8897da6224541569030de33a8c93a369350b1c22caf998a094950ccdfa9786290350d24a0cf636ff)
(k 7 12 0x2430342c1b4cf81c948d867d5531859212631d13650498c76d633d932581bc46292518f31262c581a2e18b4d24a4ab3c6282247d37c0c933692b318dbf4449423fc205131b5a93d1f68918e8dcc52a4a44758e892367b12940b3e4b0922e093aaab49531636f9)))
(br 86
(k 5 7 0x8a886c75e27522a8b90d7d848ca43ece27526a518dbe4498ea09149c6df2cf)
(br 81
(k 7 12 0x225152123f5098da162862b29172508811dd0d44c74849fe858a18abb4224958688921278a5636f90ed4aa2a4751222498a55f29f098c6dfa12b1b84a163fca6c6cfd475121c481232910fbb1a7e8485126729293178da862a7ca344a61220440d3c40c9e063c44d64a818587ea128d16a8690d4abe4286127c8a116af986a0636cf)
(k 7 12 0x50a3450b244f942cf0952859e33e3b0d10946d1a0ff8d92246e628d538953247c88d9c6628d579170ed98c651523a9899e8aa1333044bc4cf03067a62913a91a255f2225931b4f933207310cf15115288f6932524482561333262a6c6cf611b40cfb98cd47f8f633bb433ca62a8d046cf685a6b2542fd))))
(br 125
(br 124
(k 7 10 0x29e1a1370d8da24849567fa1a2acff4c50d888a1a4c81a4615d269b8da5486882a04ff908ab08b91d14ff888872468b24e36c5064840955332729c8aa367f9c5123fd0d4447f87346877939371b4aa8c88922538914452a264a1a4c4564ec713549bfc88a5a4ad3924d278a9152631b1ff119aaace2ad)
(br 103
(k 6 11 0x86a6c266909cd2a4dc440719aa5556fd09fc448da5681868911357ea1a0e67188a5556d524a284d5458a11372540885a8445a6e1a22c445214351b2fa4c8726d2a990d5818d512643c452aad)
(br 68
(k 7 12 0xff51c147f91563a0a254c77ea3431c40c6c8b8eb0d5190343452546c77eb247ea0a909414852a08bc9cc58dc543169240e4b05409fe49433a3619d4715292a8a622074925682fd6387ec54a724e98c9490a5453c161a9910b1fe1a12b0d31d034d89521286a6481a1a935691710e4cc354e0752661a9509546932c71178295b4962a2474986a0546d5)
(br 54
(k 7 12 0x13150bb55611b8198ea126a26aab31e62950c726b0398ae51a18e86a8592fd2b42acc792840e631b24a40d2398b1dfa3fc4c5fa92b1c28692989273f6831b8a892a860a2545452150c161a9912312b418c9238682ae929115b418a8fd1538ac5c3f52a56b1c2450e49830a5491558954cc3662d5)
(br 138
(k 7 13 0x2acc7222285931b04aa35426709125556ad10b9fa4e21a63c8c9fc0cce0ab48d172115703434c713163a1a51ab94943443936c713617d8a81282958da6429d222047d4353224c9926a9156b544889098c1dc86911212329ecd54938a358e4092aa3)
(k 6 9 0x12aab17225556ed3246383a88cbb4e2ab4ab543551b4a8ed4458e2561a990ed4a90a215921d4a76a88dc846ac0cc7142539114ac35323fc7ea331b3550d21a8121228e325cb1ca323))))))
(br 134
(br 129
(br 76
(k 7 12 0x3c482a3b5116942de22d71b494d5a89b43a9094a98a5a85f9294342c97a7ac58e8752552724b0b648c71f427c8b9bb143c9929588cc46a9113553646c9b9514ac44486924866ed5938d546c989510bb314466f258589ba9f114c5fa05188d5d2f0d71b62c8c1474f92925629fb15094a2295a185447295c94959386a94f88a5433a4f25858f1445facf)
(k 7 10 0x1d4c923a544cf829fa13f2333e22851923f62a414c94484d5932512540ad49a8ea205929567a8c5599e0c25aca467c44eaad04da46a25451226c204a2a306718c6b9d8b92549194a7e462462a0fa9f1274fad4ad1162053592a559ed5))
(br 145
(k 7 10 0x15b1d3249908498d2a8cb544a8b511764a2295518915694326c41c9c0be31a068621d2788a5488a36c54cbe44884894f45d2a7588895245f20cf1d6621d4cf1ee229522e916a88b252a16483268a4ac446a8a33109594a8532fd)
(br 133
(k 6 9 0x932d441a645a932a31322aca348b54509aa51b3c6abfc67943568a1a626792a998d850d3251b3e22f10ea6a911355322648da4445d2964a862a4444452ad53246489588a659efd)
(k 7 10 0x24c6ab3c4cbc44a84b64e62c45322ac88a649356be44c9aa8899245ca708388926997cbf42664e2aa997ebfc4455a4c8c99889b678991ec4ca0c26d0a4ca4ca30b54f946508814db3e0a4d5110916a8a164c54255aa649114cb3dfa31448bf4409223f49b4aa8c245564394324526ad1064452a255fa10288a553620c9362a65f31b))))
(br 140
(br 129
(k 7 11 0x44c142544ab1647110da45a2211a8aa859212a551568b12591c6d0a1114a9255ca7cab11a23592a133bf446d2231d1a20a9323463b251211b6494f9aa559ea312633e2212394a4c67c44eaad084912485113ea7d721b478a2491a222761e69f439a9112cb3d2a11143a541e3491b4fa4d509a1a4d5ad5)
(br 99
(k 7 9 0xa312ad512a4c5436a8a1a5546ed042d233da55ab0912b0d584c6e9a46cd58a8a32b44a95ad591bfc5093e3d8ff3b5561ed2622a9f192898d85ca7c4291aa32b48b89f76911469176aa544aa3a64a8646fd1721eca34888528d4305)
(k 7 11 0x48d4255bf4ad354829ab2122253d176a8a305f98a4628cf6d576848d173db561246c59e46d52472b7f87683da851a2bdab230af26cab3a91a24c42aadda1ec8915f236acadfa9509ad353f8282567d4d5723fd2a7b889052244860a4889aa430544ae4789fe9551909173232468d82e6c72333882a2264c6cff1fe5cc8cf72b7e891846cc32b7e890c8dfe9512182891cadfa243237fae5aa9f)))
(k 5 7 0x23688bfc23697a05130511d4449599d3e45c91b1d32fd15a20441bfc8ac8c41c6d32f9)))))))
(br 92
(br 106
(br 129
(br 79
(br 131
(k 6 10 0x47525448fa6319e9499c8c9fa5f26e9f91949476ca51db6a1c8c90d46cec8492b50d3f7d86d5a92b48dda9b)
(k 7 12 0x1012524a47dd466b0d464308fa474fda1a024261a434a0c244367f357da245441f4da3c98ca88aa2a30d3c97eae2770d3a4fb8d8449ac4498d46434464fb3b11b2933c8c8887d1b461426aa186860da46d56020e33f11b35424888fd8cd3df64ec872863b6572724295d3c3e879235da5ad5e1acf212585354268611b55808318ed38c9df6c1))
(k 7 11 0x1fc8690d8c9b41f6327d88386b3c3190e9307d9b50e11b0d11a1b4cf589fc445f676a12874a9292240c27f84c1c8692acf49ab44261a7d87dc34ed3689121a930618ca1a7da559e464fb60aac3ec424c63ba4c809f64261a814489510924cfb1924efb60a8c436127d83cc1dda1f6849db0710d3f5f6894a8812d491bec4951d83bb4da9b))
(br 79
(br 125
(k 7 11 0x7346c141567196c4439c6c76a364465b19036bb6323060b271071271b948c18293188a46fd2224665a12a4446f48d23457e8811bc60bb41ccdb2393c5c4689548cbe2232d234fd4488fa2efd424468917ec6c3f637336786745d191fb1b36cd493a326791b48eea46d2312298a244c636cfa48246621225318e4f4325a9fa4e4b53f49cce123278dc8cda28ea1d8c9886396d2c49cfe0f0d)
(br 131
(k 6 9 0x7e9db2b2427e8fd4850d8da4c76a425ac6324ced7e84268e506b273212938dd0c7e8969fa738b8fd86951466422327ec352133c8c2767f98c388a63e9cd1a1cd218c88ba0a94a627fcadfb33)
(k 7 12 0x2351d95828e7e679f48d99c1460a464c44692ac1098d8cdb2395bf49593b1d646ff1237fba47f86d7e88933c84a2efd8d884c6436bf4ed91c347e86d939261344fcc19a974112639aa326d3f43391729a366649c84cd447cdb190893691ac11193f4c284a564701)))
(br 74
(br 134
(k 6 10 0xfd24e4fd2782c944064e2bd277ec5c678b136bb44fcbe48cda545fa20e8109b40d45112a236ac44393658cc65a48ca690f318dbec9aa2e2244990e3fcc7077d894a4c8ba0418cbeb1252569ee4709)
(k 7 11 0x9fa630b109468fb0513345ced95bf491a56ff13382a120fb0510558bf42632d4dbb6560c691906438e6b11231fa84d0d31419191db433f4e6af8bc1c1b48d99a121079998cfd9590b21299cd4fd15651c7c9a92393a1614d1b318bc0446c5711b5897d264b4968938d97c674d889236cf28c4b53548d31b18b1939fc44a1e2efb))
(k 7 11 0x10120e2ba9ec8e027da9c212893060a2252380889305f6a312249d1a49828e1253bf636244769123da4c49c7ed3d12a385846c252714efd3b64648c8385f1ed5e9310631831d4443a7631d0e0e42450cc676a333b91a9c49d3b44893c5c76cee46a30fb3b476cee463eced0c709838fb3b50967a6d030d))))
(br 118
(br 131
(br 74
(k 6 10 0x33cb125686bfc959614acef998ef1174fa8e5a2b511544ef26e064adfa2b563311fe2851a5884990ead2f88bc8cf709)
(k 7 12 0x26c5a93b0c157a4c388b584a8484a8e2e24c8d26e068107f2667329c19e069b4690315b174341e48a45cb24e5026515eb09362c8af40a1a75102b549bbc07ba2c44a146aa42c62e4097721e4a0fd49cac589ff33829054682a48d3983daa471438674dd14ea15240ce2870be859de4b51d424e2810fb4c50939a356a9f))
(br 96
(k 5 8 0x4993f032062168120a8d4fbec3f50b08bd148bcd687094451aef)
(br 116
(k 6 9 0xea81a4c3aa7c27f0b4f9b4778939589327e9f859ec4244265e51c0c3ab1d263f488a1a1b606969d4b54fc8c4155277840c8e1acf)
(k 7 10 0x27f0b091c9e170d09385bbc4953e4942bca1779ed260679191767bec67bbd1a2668197c4ae33231f677b3c262c79593128533779ed2afd152434ef3d99e0f70d26640d0d44497a670967bbd264ac81c3458c8c4ccfd42622789ec7ea0640e1a19d2720693cfc7988b3d2aad1f68684162e7d1d43f5099194385a549384092b0991c3445d2a256127f94385bbcf6a3))))
(br 90
(br 70
(k 6 7 0x8692f0ee54c7602ad11d448262a999c04f7110758890312333c461a1cd2324c26d0a38c0e3a4cc7324e0b07)
(br 103
(k 5 7 0x54c143d90d4fc44444f6509262a4714fc1c4381a47588bbd26ad)
(k 7 11 0x2b6a1a8cfb41c82a3a56c0c83a0215a2fbec9891796c1e222164dc1e0a950ad24ea33a89190b83a8d030d0ad1073ac362207744a8c4450d1a512ad8ebbc40923868217114a8812561a7b5190d0f23a925434fb11415d220640c341f48122e43974749fe989d65a0be4d9d61b11146205527793640c40c24e31d1633d90e2055221a754dc160e9f)))
(br 86
(br 88
(k 6 9 0x2127dc349a9de107230ee2371936a161a40cc792a448690d77a4c839f653d2310643c1c779f61fc838bb3dfa247090877d9b43190e1852629b0941c1c8b8877db3e1a95)
(k 7 10 0xa31de930855582ac34868559a90aef498fb0877d9a52a17445434c725a789f640cfb34a564b111de868928877dc452a223030f177c744fd1b2bc838832d88917475e30d499d44ce026391141d0181911405de19cc7152497e8754d43da0e9109d954519ac0446c80c8e2e7da0e20efb3ac461a8d))
(br 126
(br 70
(k 7 11 0x7dcd43047d99e6a9f21226df6c722258982952628090a43495588ef0f70d2142acf622e732bd82958884f9090e6fb4ab060a49085a37357d877ca5351de8287d4252b4d3d8fb10a3ec86c266a4ad349ac5c2161a19df729918a915231a141ee52951fe8bc160e207052062670977cd48ba0a256731946d94a5582a1)
(k 7 10 0x153050932adde639526910d41c559b542b12123e89f2ac877d9e233c46d2d3d99f171314499efb349172221fd82fb117789a60a0e6fb1333ee6241d238cd8c256932f92b45ce71b20f0924a4d52b4ccbe4352b918ef40c92cae0e26b256799d6295))
(br 130
(br 70
(k 7 9 0x28453c342a5f6cf133266753dc444ee861536316140c6c0e6818da162e2a5f62227faa420c7354a1667071578c8a1a7c358cf038485793f1947c1cd3e1fc734aa862e0931cd5e95099c85033393339a7df6c1)
(k 7 10 0x236ab23e8690d1274d7da8c8da4a8489f8f14463717868a6c6c2163688c64fa7b133939033ec86c6d0acf22e9f8672be422a4929f6a39692b49451bec28c9385c5e361465350b0b2a6670714347c1d53efb9691713549e2f0112b499274fbecbac1))
(k 5 7 0x3ec1cd9eb11092131958c1c48c546130740a8c3c4f66790392878c6e2e24cab2c47fa8df711)))))))
(br 127
(br 129
(br 116
(k 7 14 0x3ea7c990a0c6d3258bf44256aed1325896a1161b5332528310e8b42ac44350a997e899628a91453ea84aa8852425497e8a9921ab10f245ad42650a5ac25da2d448ab426e76b114d1363ecf6425461a996ac8c5a888a658a132b5236c5828990da86ad486a32ad6aa244ccb17e8c58287d0ad4992b4fa15dac1)
(br 134
(br 145
(k 6 8 0x234c9162ad29aa48959389b62a6432433ac51653845cc49886548d4532fd0a32664226562254b52a284a648108b1b5322647533ac53622c4cd44a8c2522d5)
(k 7 11 0x48532671aa790ce4865e8b133514241572fa54c50b57785f62cbd32518a7244499325f26e5ac8cd5cbe8756895a644cd4443a6e536568b7ecc476829a2c677e921424916a81f642d59d82653612a99629de791312544dbbd321329b7699c7789129eb17ea2c2653629a9977c265f15))
(br 140
(k 7 12 0x28c14e6d4ab0488982c512b48e3a2528d27242636b18aab4508b1568254ea5099c2850a4ac6cfa4dd2346d4e2b4324b18a94c6726233cac98c6c2c55a23b57428c92c4cf23458a722c2c52a8711a589f582fd0c12c4952b516254ad13b8aac4a315a4ad0425546c13e8609f458ab612d5)
(k 7 10 0x3eab488b143163a505358dbf44f9464c8266371162884916b528dda11aa131445c441b4894c895a0c6dfb31098a2dfa3f4ce518ad08d45bf6660cead3140be993ecf44ccc65e02fa64fb3d15538aa6abcc63715022d6246ab62a314314de45a442c5167d7e8519f5dac1))))
(br 145
(br 134
(br 126
(k 6 11 0x4a6ae8b424a2a64324b1458b184862cc4459f3454ca0c19d6235419cea19d0eb145894ac55113629f2d41cc53210eb114f52d5153662589429984a545095ea7)
(br 106
(k 6 9 0x12d26f271153e94e2b4b1848a314e8d1629b76862c8527137094acec8098a5696a489270f664c252b4d10b26f277690b31498cb42f87d31c9c5191a2a26393c252a99)
(k 7 11 0x2d4a6a344ab246281ac6384d3448a028746962ad292968955147d90831a564e58d2d62a642e8b1568858b1a8a544ab15323ec46b14a6ad43ed62850515375142d2a0f29b62a664212a8d10a4ac6613072122c56a26ca9136b526f270a19a89f938b54dc25dae9)))
(br 124
(k 7 10 0x10712d8392d4753301084a560eed22a2368708f9f71543c066a2d498a7afb93ab450876a84ea13226438a2ceb55568a590f310b1286c60aa9910e8ba5cf52afd047cf3154c91d60a3623b21838a7265fac5)
(br 99
(k 7 10 0x834cbf42b4d58a9dafb1da3b441ac55a2b4b13145088758d6c58a55fa3149512aad0ad848a376cedab190834c8fd2c55a2b484ac5da2369f08dd263a9962848ab4b12123149b90a65aae923a4bd323155a25425612ad23a56a65ab01)
(br 144
(k 7 11 0x8e933013a4608a92563227c0c685137339d53ea12164fad44391d3a932a974bb42c4609627d13176a563253427d1ac12d44269a95095348954da660227c4da65d2d5099132c1095a6b551d8091d145968fa8ea7dd2c5)
(k 7 12 0x3f51906956c047e9d2b10a3355f6182c51099db5632182848c14269ad58089490e284eaed35436ad496a36c574a7c316021427499c9b94f0727a0671ee8a758c8b1265d262907a5aa4262ed5052983857b54b18ca55fb2b)))))
(br 153
(br 119
(br 138
(k 7 11 0x1467e8fd41ddaa11daad03ead4ea18283a85da9f0a130531768ad46c98bf4319311f546c1af8c12869a2546095548ab4c520e11693182633e92241c7b39a86528d0989f4a17e8832529356ac45698a608569635d304be183313a8a30f2935083ed16ad13ec54889315a8b2855e99)
(k 6 12 0x3a5071321930778a02c526a4a818b314f50a9918298ac4589824a542536628d07b62b2636fd18274874cc45093e23546c184a0eed16a628c53183c501284f6ad2d4484a93db169a1d2c52d6631d))
(br 99
(k 7 9 0x22a9920b1b08dc553ed51123dc44849da4451231443ab4d518b1b2924aa8e2afb1092c4a9768ad6a8a92ac3d9129962ba454a2226b1d0a98aa655a3a4ad14d3da2a99628c528c17c8b3d95d43ab5ab01)
(br 144
(k 7 12 0x20e9504593e8e8d2c146c0498a2a808829a433916a942e0e74ad4608b52a5d2ed0215829f0d26093e8d809d22353110946b0484a17074ab547da024462a4042bd26fb608af15e8783857b566230424e5631c1cfa0f683b2499548670ced52631b00c3594c65a9512a8d3981d4e24ccb4aba6e673ec1c4b51d23a8d39b053ec5)
(br 149
(br 131
(k 7 11 0x3b50b04151b4950bf41c5012788d2247d26e809cccec5222768d53b6164049e8579d65b1113e0fa9f2bcc63d92705629310a1a6cf4a6a528d7ea544a5111cd8a1294aac4c92528d7e9da3a480a7ab6a1483101469eca08a1a688d8898e0aa9)
(k 6 9 0x3f462c4445912e93043f55242d1d36854a349927d1220a88a2c356021cd8a9f6099c829fa29b513062208d828a6d458b110c54fb5602265d27b1aa8284450539c7d8a4c5d31b))
(k 6 8 0x1aa8d853c15829f3a48889ec6c5092aa3354ad8abec4598a53418d5a51c551a16a1ed8b110c58aa9ad511f4688d6a88d62b053f01)))))
(br 141
(br 81
(k 6 8 0x2a6a92924aa7c849d2455f6c709f5a9fa2b5f6f90754a850c251a06754e62954c86f2127da347daad5a41c1bd333d23a7c899a9cc56aef)
(br 73
(k 7 11 0x4142652afd0956a96a2558b211097e98af918a2a67d6a8629821ec58b052b2b7e95a2b456b5613190c52d53e63ba45358a1830514d3060a9595860c1460b16422b438a9a56b15f2fb0fa525352554150845475151f22cd8d5322a7c913091354f6aea9bed5a1d44890a990998a9f2fb628c53a4ad15a752656aef)
(k 7 11 0xb5356427ca2c7d9f29f1fa27daa3a56a2a49f29d8a354fd07ba6983054acac3a56a1f33b6287c9fac5648b5469414244090a3e5f6c555bbc5a94e13ed50da1fb2b60a546284fb04956aa9e3213ed5305d23546292a6ac5460c14f97d89f3f446ad5df530958c9d2464b11313e9d2a91624ca55fa31c4ae0e956a8a92123f4a974b1cf90998a9d2ef568ef08d779f2a7074b1cef44a658a83)))
(br 125
(k 7 12 0x3540ed55bbc62a929f938d53b44f92b0595b04484316426395c1c22297a6442d1998b55122b5f23bcf90234e66762a7d823a4990ed74cc4f90514e695469da27d8ac19091f8ad4c1d2ef938d502fa54ef86cc490b0476893c356a629824350956be65e0c54aa1a546432b83a4c3e455c550511563b563e1f2630f9869daef978132ef2569b0d414d545427d6a56be4769f20faed77b064ea3)
(br 133
(br 81
(k 6 9 0x1da5aa7c74a026a9db2105aa7c9520cfa20e8092a634dc346a8ed3549586a02c7115569074556a455070993eb05daef)
(k 7 10 0xfd08b3ec54c11326a8e93f44a96ad53b6628a89f6099c98a0e3f486b54569fa6a93289a9886d4e4e15277a1a9912ad545415a8d2c5164ec8692b2b768d53f47d3a42554595c353307b1a0c6aaa61fa6ac362a405823bc869d263c9c1d29f31c95306c72b3d9634dd4b0955a84aa654157cae0e93))
(br 73
(k 6 9 0x11d435313e4c11f26398257bf460c84435fa9385a9db512bcc1908629d31d1426095a2b5db191012569b0db19ec24296ad58a435fa314fd0c5a08fd4cabec707)
(br 65
(k 6 9 0x578ce10d7e9d2a93dd34869faf904aa1a992c5fa132fd1330543486bb552414162678fbf4ed1faa8c351b0715a2b4e9768436c67b21a62be53327)
(k 7 14 0x3e8ad34a24f9304304fd4690d4ccbc6a8d5449f249d82234c914e4a8c5234958c8a7869ec6296ae913e14e7b4ab5486be44a9016a87d29d8a11a234b14ac65fa13ee976b044a86292aa7648ed3f562050962fd3e9da5a87d628b53b52a674f8809829513eb521aed46c1ec673)))))))))
(br 132
(br 106
(br 129
(br 77
(k 6 8 0x2360219497a461a1330d3b5d2512328092f3b5d24ed3726b3f29a9acbe1b1508d80a1a5aa241f48d4c87d0cb0d5896d27d6a4352b07)
(k 7 11 0x40582ab0e9428e2448aac050d46a7c869273b5d29918295132468958389ac049ad04495f674c451267ab4a19257d851a04b150e1a27c8393eb12b493a65d211d40a8ca18c14992ab12b6327d24a4d49519f25568468874aab60e09935c749aa345ad23a4a6a4d5f6ad80827d327d246a6a2a10e5597e6aad7485f16210e4c97d07569fc4ed0680a361a91))
(br 134
(k 7 11 0x8ccec58a62fd2322c5362629924497955536321325f4aac5fa2d4ad26415e8b4699e26d332f19226d3295808612d4ad19230a549d93b4a96a8124e0c6955795109a3a4a3214c44f92a414da644f9320c65f4a936b176c8c50cbe07317d2b438393f49e6a1dc808d48399f6d1024ca8c31877205122fd0e5e29c50e0e9516a5692a48831a55634d136cf12717d220be954da6646fb)
(br 99
(k 6 8 0xa1926b11123da54ad23624e7d9191b48d6256ba4568a32b6161fa99132ad91c043f52a27c4fa64fa12548a8e2a254b12b42347da4a664648c43ab512fb)
(k 7 10 0x101246e90b5254be48d3367912fb09189b85a36021dab5748711d2852028d20e7d4f891bb50141d2b2115a4c4fd4a88d099a86b14f9f4ad03dbb666282fd91a5632102a30c94d51a3f4609128d4f8fd4a9271ec89235033326a5684f92a8da684fcd4957ec8e0317))))
(br 90
(br 134
(k 7 11 0x3bc8d1d2b111a33d62234ef8383f8c67791b67a041f477a25028d519d2730b14283eac5d25692349c3b4c61126340d0d3287042c1c91ba5da12a31a8d1a58849c6c448654991541ddb031164f8654ac8d329b)
(br 141
(k 6 11 0x14326c92be44a84da4f034d67a22228e0b033e83e62a95468f956bec116b12660626b3d4fba458a6a7c8b1051469329b1024451a738a8891f4ad1024ca863aef)
(k 7 12 0x10110338c1c83867a8dde7d1de1f2fb3bd4648d173e4ef8389aa7c4cd26ef749cc2664a264ad0812651267a8dde09892a7346895a1c5c2350276c0c39bbe0e40cef27dd3371f2256224d4f99295a27c48df2819fc21c734aa3412aed81a6e0f29)))
(br 86
(br 99
(k 7 10 0x143152c4455063da649a91549469888457c93b10d8d90d9abe49d903978ef88c551a2071508332a2a1954d92be56214386d143d9f32520691c5532912064945891b1521af9488f94341ec2fc8e1b45123869237cc9448df286c553208899d07231414d51144c0d2a87)
(br 134
(k 7 10 0xca55a4426e933bd42ed112578af308ef246af50832a2a1ee6a8b22a83bbc419def948a3477846954653f4ef45893061404ff23202874aa644185f49483bbd2645832be49197d221e4850c66799432a550eb1)
(br 85
(k 6 8 0x2664ac043ee4a4d52f8a92b0324af910649a864942cc561629e93a4df623697c5606ef0892323b5d27da2c7da560687)
(k 7 11 0x9192b0726a76c0c41c9ab051a455624c82cccd9eef1234a84692b07819433b4aaa4b233edf2127430bea795f330a37d92f495079989ac95078184ac1c58b04f9a1995df2912a2642f982871624690e77046c1cfb43a56060d2932526789aa863a14245a44af8aa349a92ab10934aa65de12afd49450d0e2bc9aa1e2afb23a9a9558a89392bbdf31b))))
(br 74
(br 134
(k 7 11 0x3be0e813b47794648dfaf924610f1b14248eaa1225f8cc1d0ab12865394241c839ec1614960e6340a6c3da4546c9093589927c8a8a87071121fa4da4c6383cbcf97d93b26c890ef49d925f818af26c2f90e578634dd0c2065f18e5f2705f58bf64699)
(k 7 12 0x28c1cd1ac11120e65d265f21437c9cd82fb0ab225f648d0113258c1e2e4a444839ca582fb0578e6c1469073056229aa0dac93445331b778b12247b48d8e4a4a3931499254c6460e62e9624ccc52577c6df2fd1113f4f90fd999edde0e7171232fc0c3be622bf033bcaf1de7350ca60eed))
(br 70
(k 7 12 0xc10fa398af1cd82a146440cef508a2c8d330d13e81915779158c842a047c89b779947c9de73509290994d90f2f4ec2c499a290b2386c1c48e0228b19060cce8a246a19ac062e194509cc93bec465162aa1ce633550c6dde2c448ccaa163832aaa1363999662ef7c8b1324f91433520efb1012c457a866a0a24c8af53a868b2386bf429c7c9327ed25420e631d4631dfaa113750b063305)
(k 7 10 0x3bce943477a0e74877ba68a246e963891ba61ab10455030374a0e253150e940d15de41c77ba48392374c561aa1142465018b864943291cc49d56fb0b22c66b1b7792319e7d841ba646b1868a124226c7350bbc50c643064277850982812ae06e90ef8390350c35da85))))))
(br 87
(br 106
(br 74
(k 7 10 0x10d0ed86c2c1330d7e849e1a9980c8c7e8b13b5230b1265fb3186845d1a4cc8e026d1fa42c4cc8e02c12463ea8648d8a3c6565651b8694348c319013f43e8c30549a472b1119998aa1a4717a2921111318fd266a098c789d47ea65272b0b258c5e6307)
(k 7 10 0x18b0708d62c0474a0a0cb232468d808c52c4809239890b74a660e262629313166691c1c236626285931531998c54c647018ba2c25e92a4e0e4ad078585651958c1c41d231d4c6362644891a4cc04ed9184c963054044c9ed1513280c8c488b0aa2634c89b242998ec1d030d))
(br 86
(br 73
(k 7 11 0x8ebf4ed83a026510b9898af12024a5171e23b62f318389ac6df6951117e9457d9da46d0b788fd42c8d80901133451da4ccc52b0d22a8da1a16485c3423523151434ce52889db07a28f11e30b23686cd63aef096cc4918690d21b1d21a7dcc6364747e98a8ec6de2f9)
(k 7 10 0x8aa46fd0ef76c1c22f3591c0445ced839f61fac121699c5507779f32922e7d8fd445de7cc6c42cc610ea722c53a026391880aa4809da61245070d21620ea93bc444ed31c36862a476bbe662547da02a93e43190b3f5161da5f195524ac364699))
(br 98
(br 96
(k 6 9 0x82c6c810fb88a0a9528af908ecde2e0cb372560222c94a8a957d90b3ed011f7117788dc5ca2bedf28d02671746c04fb45822a7146bedf2236858f98b8737da35deab)
(k 7 10 0x1069294f0d13346c0486a362249123686ef10e266631de7d9cd1a1b4953e44088d7cd1411a818bc75261de86a4421b1d44a4c45ca77c9434cdde8d3dc1c236f9448225df1123645de2f94a838aa4a10e29555877a4445a843a90e24499a468b3daa592fd0236ab44a4dde2228e97552e9))
(br 74
(br 96
(k 6 9 0x133135999cd1aa11458cd0c39962fb25282a2e9a9f20fb174d51a4c89891791c6c4c4f945e0e7d9cd62fd)
(k 7 10 0x1f7355588b28a4d66246c39c8df28d508ed22e4cd1b778949f28b9ce0e2ac4a6568b9cdf67158bf407d49893a1d160e24df62630b262fb1e298c1dda48c48e0e20f2b236ef98ac5fa4c5072627c876cc44468a3b66307a198c4c4c23e8da930ca4d8654987ea0e3f686b112f7c9317ea0e9b31c8e1a99))
(br 118
(k 7 10 0x5490b41d234cc343f43dc1d5224622b2354c341b529988a1a4e1aef4c8fb12920532ef609f414577ccd1a22c7c9de8d7e8f91f3070409d6470d2167e93383bbd322628d41cf91324a54520e42d338acc51aef60a84869054555211540a1ab11338aa65dee9)
(k 7 10 0x1194050d20253a8699a848086386a6450899a84fb80b048c83eec699d16024c45092998c1c3a9423dc64474cb015491b7c894c7494cc44594e8bd149aa53330c18b8509ce2afb2324d542444934d6631b7785892275284f926b311322c60e7c901244a1a46a13dd161afd))))))
(br 142
(br 77
(br 90
(k 7 10 0x1130d20a24ddf1b0c52853e18a9f499030ed39a7ce30728c80876c1e520f950a4c24e6250bbe36206a1405e241d23256f924e6d2464950181b148190336891cbc92aaf0331a2498893839f249501919961a99088c344c8db018193ed5)
(br 98
(k 7 11 0x893244860e325fa11a409928b102a71032581a142052931c82c6d3ee910720e80c8c41e4b034f9053f44464b0344b54a18938394315240927078590d41c49be63618efd1aa8691163c0463a36f9918c929eabc4488a4a97a37230ca2851192a2418c81538a1324814464b0722246c060699)
(k 7 10 0x2644d5921d280a6467a2c989d31b54845c043bcf931d3240c63c8d16a146bf4839070aa32c353219f0d18e86ba552145b1bf44ddfa86c8c435d30b12b398ca216ef8ac1c4961a27c8110b0d83c0d42ed21a2469f12380b1c92a03031da4860a49e022450181c3532d5)))
(br 72
(br 106
(k 6 9 0x40c040e3273f602415074058a9f02fb160a12356c9c1332356b1451c2e02c70716295a15a609acc580c0c82891c064e2b49920c56a223142a8ca36ab6a3250ad459274cc06070d)
(br 98
(k 7 12 0x41c8d90745c0c29c41d1aad264ca39bbc8d93746d458390740437c15822370777a6a9f0ca256fd0c995c1ce6192ef41e36a908340c80c8d3240c9188581c1cc153881c451b23691ba43a65a9fa36216070720a81b053e8109f236a74295a1df1b0652fa0f034cc3427d1b429d25690b4149985f49e470122a1fc9f2fc0d32c7)
(br 86
(k 7 13 0x41d013e446d0649bbc265df0d20e4055240437a6480a0e858fd41e36937789309977c6e06092a4ddf1b7c88749c3be0e7ca3493a661a650ef7c822ae9549df114cbc49a88da4dde4d6062368d44443636934cc17e6b0345aac22e2240df2455031def946888d0c49e033312780c8c3f88dc8d1541c0d32c7)
(k 7 12 0x45860c5e6e28d4ea120e285332ad83011561b5de2ad3e54874a7c32542ef2624c5d2a98d832aa41cc658b9235382aec699a068b2924ce631b77a8407b54cacef399571915245d4232840d338a8ca8b55c051afd))))
(br 84
(k 7 10 0x2d4891238dab4768857e8c73c55b190894696a56c044287d4c9013c45a8992d60225f01144f153c0d5b0d1f2465fa18e2fccc7ea5f238087ca1b2383b141e263a655a4fd452acc720f1b62841c2ddae9)
(k 7 11 0x8d45b141128d112d51d2ed6080e2c146a2c639f58a9f202868853558240483a358aa721a40e0e435aa0d540e02710f988a0ec54fad462a1a7ca062148d26643606d526631e46c54f87111799a4681c04918c681831be50b32c348688dc8df2c55aa6480907499013c61a1169343486c8df21d23c61a18b2380a658e3c4c73548d9ab071323c4c798c04234895390b1b4928ca41a86c74cc3606ad))))
(br 77
(br 152
(br 106
(k 7 12 0x809db0b2470716a48d321067d58c3448e0218c41dfa3ed0776ac65608280a641b5da46c445233a92336cb5f6b186a543b476a4c76d0e0e12707282fd8d89554c0b27317e369320e8898c93a373527e4d5439393f83a370d7d890c1c4aa6afd404338fb29e3276c36469f2167e899808952028a831a8d2386a65f6c7)
(br 118
(k 7 12 0xf140ce295081c1d2aa3206858819e295838651078a8aa9586a64818b69de998690b06d22d330d03a90a36c3533039288aa06ef7e8f93bcf1085bbec71513e2a265919253be1b0383a847d9d283881c1cca125369949586ac425478be4ef129329e3038389f3bd0374881c1ca309798c31bbc8b328550c6794aa661ab5)
(br 126
(k 7 12 0x95a06c518af92223e59e508379f288a7d8a752e231c8d98f717d94f18e77bee527ca347ca4624b0d11621b238daa50a1f2458f98d8c796c8d2a04960f2394a23033e442822d434d2a8a13a8f932c3442d1b40c75888308cb7d0a34d21688a367591b1d8a991f277833bbe1a46c7307345a8248d359299c48e3686a652ab1)
(br 98
(k 6 10 0x83a34c908d86c450120688ba418ee981a027c888a5f231238dbe44991b179496a3079187525e8dd4c4fc9c8d6488b1d49fc94339174f88c0e1a99)
(k 7 14 0xc740d3f7d9d592a320e49896ac4f991830895c2ceb2d8889dc0d230ce3be5b0b24e81c4417e072f0ce20cbf1b0559fa369690b5b64a8ac1d929922258881ac481a648dbe4da038c0cef0acc0c934d6366d74ac49925e83a2240c88bbe368d8a8e940477c448dbe65a2342c9114aa8c3bd0b8192925644d346325246e9a954992b2527c9964640c8b2569588a661ab5)))))
(br 106
(k 7 12 0x9fbeced31476a0299202c903eced31c8ccf20216d36ac4917dcfe1a95a542661a24a1232586c6e0a48e022873f0938dc5486c8df69f1237d891bed8a246fb24617d230d40532c712574a32808acac4264be91868fb1f692c3488b144061a992d5121322466e76a9f0d1dae923216248a561a80bee4703)
(br 126
(k 7 9 0x1df153e48a9f2652067cca448c80d6532284fb0d0ca3ec50a0299868991414ca858e552467c8ca324b12469986864aa488a029963cb4749de3e4c92c64a32427cef49c54234b14ac8df62470328288b1ca0a5288bbc33c8988c3462be5331b)
(br 118
(k 5 8 0x31df658d5186a6463903778ef31e3245450be4cf86a8c858c781a1a2049f3bc77c34c78a99ee9)
(br 98
(k 6 9 0x4699286bed1120a48e020c7a6c0c80c548d9f680c8e1a23663a3424d118d888c6d23a2c35f299096a049aa0624a6d1f60b1b4f81f53f052658ee9)
(k 7 13 0x3ed92a30c99088dc8d624be0255d012242fb3e22515f2991d24047cc3486a55330513f48e368a9f223715445de234998087d10313e81c16366d7491128c77a0a3bd62e91de8189308da4d0336d65119f851d6497a36938a895a36937c8f94dd011113191146cbe9591a661ab5))))))
(br 106
(k 7 9 0x1051334958e49606e902fa7c60a55fa3149513f368859b5832582851b1c1d6362631b2fa4a9f8abec27d323144489336bec44c0e4a18a2b6072524648e06991561518db153efb2f84fe07251237ec5c62887368ab0f29f2fbed2b0d07127ec5071469fac14f8c15189aa1c770f69527e28d23a8b1d5b01)
(br 98
(k 7 9 0x3f505234c911b7e8871ec8087d8291b7e86586a0d32a922a869323ec419013da658ead0fb3f4e9969253ee363ed056088da1496a1a992364165ae91f62360ac140882c442fa644a5357da0224a7d82ba58e9f)
(br 86
(k 7 9 0x21ca94cbf4548992367da4ddf150a23ee524c88abbd630d11512643c963624c8b9f6871269986be426b0309392a6af9368b11f6f94aaac40e221068d10681a46b1091d150640e4a99868fb14691cb51b8a87dc5450e3681c95f2c7)
(k 7 10 0x22258a143e4a6bed92a30a18c8519f2832661a284c180886841c36368519ea322e7db052b051424292a2847786d4f91754a148b93e58a56361354f8da82a8414cfb4f91722efb58a558211b3051aa107da3441a6636a9328a1142c107160860a35429f10d8b9152245f7da5aa90fb2c65a21b170befb8da5556fd)))))))))))
(br 129
(br 77
(br 131
(br 142
(br 73
(k 6 10 0x91122c50d542ae43e9da5ca744844291e4ccc501368854fad44698a508d53b57255d3a214d508f288ea6d27d6a73038a75da205aa212d5102ed5c82666280899509b56a7f)
(br 145
(k 7 12 0x14523262898bf636869728523686a6435ab6d51328ca8cb18d513a5e9aeae274b9356b66710213a8113a756a91b18b0d35532464c518b1b434d5212b94057a7f0458da5e9db4b9885caf4d50b96aa4682354992f4f93167b6f)
(br 157
(k 6 12 0xb96a8a762a04244b5236bd274b93150d1222448162cfd4eb70912149d508812f546204a90812659a4050d5ea8cfe3349d1230d07f4cb154ec924a6aa1a355723546aa74571326a9fd42ed)
(k 7 10 0x10d274d51531113eed1310ed54a84c594a1a27daac90b59f85ea8c8ba585a96e479aa8b1225aaf6b61125ab5484992bd3f92c1f4ed4e871286523b57210ab913f3b516a16a8326972515251a64164c9a5c243250927696ed2b8a5a56a11f2a3358a92344489986972cd11643546bd0e22f4c951a744cb154e63))))
(br 132
(k 7 11 0x5b9033b14e74c8d32cd123769aa9d08d1d2b12661a21ab121ab96a85bc550d1ab235ea4448dda4948f24a9114e855e8b91ac5ca9d9a4348f2e4444ed24eae735a8ed24b1148cb69ac936aa7c23c9893b47c957a0b792cec8a85ea3e4b2f17b236ac044f8a71c52a48d3b4087d4c498c057a2629520240af62a48c39838a5653317685ec545093a28c7d5ec940dea751a561a2c49f255aac9)
(br 102
(br 100
(k 6 8 0x12b0d12a8aa9c29c4ca54d586a2afb15550a2a0e2735952345662ed10d9b8a713abd0fe8197a2609928d4e952f6624344f87f40a845e87328d4e2f4ff313c67725)
(br 79
(k 6 9 0x17a5bca52324aed44462921435116a9115a8bd27691b551192898c8c50c95da6b17a7c8f176a22a7)
(k 7 10 0xbd27643652354bd91d744c9aa4ed235ec94254e9948992045e93b3b9293191bb486a2a409194556e262fd4650d09998bee464948d18a9922a94a4a811295386d354810aebd92adc948fd7c9aa3f519435f62f64b23aaa440eb2326278bb4815e87ec8c53c441c62a888a133bb51a106284ceed0c71105099ea3234c831a9d6f2b)))
(br 152
(br 118
(k 6 10 0x22abd21ab50b97ea2686a2a7f0b93f99c589724a8b71d56a0875719d3e25592790d62f4b13f88327d4e8b0ca2e4a13a84fa850a3252b51)
(br 94
(k 6 9 0xb528c8b19c3e672809fc19e4a495de4951b7e88b28c4ed1b929fc97590518fe20d4efd328a75cc8c28cea22b41495221258da46de27685202a313e8b53adc328ce8d9298a892a44671fc92a8e1ac9)
(k 7 10 0x2645487f29d46c91113e53e8092924c4fa8294add118a82e652889d44fe5288a7e1ab516e4961a0eb0d8889f2ddf21227cd751a2a49f234488a74fc353214f0d21b2564b14254c59196248c952c68248d4111a91bec48d4e49a7c2e50a4c96e1fc6759d5791cae5218b23495f2fd)))
(br 137
(k 7 10 0x4444f6528c88b2d62209d50d0497a8288ad602d511b5e9aa6485ec065e16aa1091aeb16520c98c88f80af6831506d5a89d1267d2842dd114ed541f53ac96a83e9d488a444ed3ac962891091aac6c3a922f93257b2507d2e6562862a17222c7f1326750cac50b26523c48f0754ea84444834ed544e9422969d3eb264aed)
(k 6 9 0x21442becb517a2f5f6fd1fa8696ad5111869fa6a90d4057b2506a8b59ccae1a888d513d0ea5e93ae991d16525144ece64aed))))))
(br 124
(br 128
(k 6 8 0x9d9289913b114963ab511a23aa12764a0a92d6231d4c845a348e8792064a9d5bb145191d5b8a316a3288ea74f737a3c98ade4abd)
(br 125
(k 6 8 0x1a3051a2bd33466a27110b14e89f5a8915ec94889da222cd24aed3a8b529d3e335229911a6697a14e8d9c84ab34ed13a5ec9592a3)
(br 137
(k 7 11 0x42424e728ead449b146696a62c44588750ea45ac53a62823a6d499d56a0de915ec9416a68c463a2d6721a33909d8e86f48c957a0a798b342764aed24abd64a8c3265e1645ea44c957c6e19293938cd19a628ed4ed6cce50c6696a5e98b271228ed7deeb70652232b76888cad9a444ff6284957a66cc488a369ca4a7d2365b8cd29eafc7622c5418c512688b34316231d22292bb4ea4945e94366b452299)
(k 7 9 0x2ac8299a1c63a9316b1104698aa78e82459a938d8ed0cecd88a64769054557a4758a123150ce458f739c1419d321ee6746b159a14f1d5aadc5e898af67223cb79589d16e4eb14274ea5bad4918b55baf63b25))))
(br 68
(br 81
(br 100
(k 7 9 0x262cd4742853166c54a194298bb4335163354f191fa474996ac0444d31768fd237156688aa3292b35136abec24a9d24a95116d54093b3b4a7468898a6a5662572168b22698bb4ea1028ea02d5031c8e4298a542b8c63594e8ab35330d)
(k 7 10 0x4e48693b011164ec742d5166888b3a875404adc74c633480a7502b70d541612769a23ec9d2d4d19c8b544484b560218c76cee3a8d0cd3b62618e40b35d23353b14f2342e1a15c86a0c829da3fced435aa679c86716ced1ee3398e3a2d48692a4351d40b560299))
(br 91
(br 69
(k 7 11 0x335134753148c9199a898cd3b4bd988ff48c78cfe3a6309a93b92b248ead44f90d64af4c6a713121b1d9f90d2264063ad53fe5620a5e9aa47505abcac84a623545ec363b3f258c5202bd10980b56464c51308b252568e8bd08ed580cf41d98421b7795a264b9dbdc2cef74dc4e9314650d66864a23314758b3f378a4bfc7491962a623be1b3f0fa868bd9893162cdccf0b)
(br 51
(k 7 11 0xa14344c992cd15b76a7413aed9a88ebb5aa590c5355221daf13550a9f1aa3564a41612434b929a9d769326d1ee0ca28cc5190a2146430d2624261b0142890bb53a4043ec648a8c23ec9482905929ab0948af4265da445054758a10d3ac74ed21a2e657052659a4dc82a44849318aa0a202515550586a157ad1)
(br 57
(k 7 14 0x2d4ea125283096a9b4d1212bd489310a6cbd375e9ab098082f59a98c959213b25202b52228eb4448a0309b795c928c97686d1da828ef8e965015a901246123b5050755ac75a29313a5aa0a165da408a6a74cd6490d4653110268c7484a0c8491d5353b0113ac95ea9c768c511162b443aa3a48a02bda684764ac535480af646f7)
(k 5 9 0x131869011daa1c353e414ed6891943447a1b015ea145e93f86a02b51aa17d7a91))))
(br 71
(br 138
(k 6 10 0x4c50d0e2fb1095ec948e923130a16a96a5ec04668bd335f62f612354bd458bd23a22e02d55acd41224f896bd458d52f49933bfc26284cde1a4c5d227e4a49626ed0d18da1311)
(br 152
(k 6 8 0x2e4b51a462c446698a4051d4456a8d18a22d6a9912550925222755c88b5abb45a8c52d4961bc4dd3e8b12580ad66a3451b4245aa168b7f88b425dabd)
(br 166
(k 7 14 0x22290921a4bec27c75939217f92212355222769ff399bc3417a7d22dfe668bd3561319086a4268c16b22d66a435da888731325e99c6abddfe4851966cac82a368888b355118c8b51fea12461b1d0559aa4c9b4bd33656314cd1da84af53e1aa4ca8425b442861a2d5a2934463b251aa44449b563b01)
(k 7 10 0x889119eba422d271271b82a23131136a9fa88c0488941425aa3fd1124e0a3346ac246a97a8b9ac64205aa334ed2d5323b4cd4f97b252222f64a17a6a96c889f45e9aa8b8c8931e3251da78b5511899111164cbf4264b5958992d64e9db56031d))))
(br 51
(br 76
(k 6 10 0x3fcd5216219da7f992c71aa2634d4748eb348e91d86b5646414fd4348998b1d7f91523afd435920ae31a1486b55daa1)
(k 7 10 0xfd0ff7e9d30518b111425cbb45090574a3421c757eb243a93e1bc86a2ced1355c86d15e62fb7e882a6b413ec90bb4869fe3b52363a7dd2bd028c950d489098086f4d48ec8e824349aa222f646fb3b572164c719a63a342366a476467f91d76a7c4593e4652747525318c72750e3ab2542d5))
(br 76
(k 6 11 0x5aa2c4f9258e82f54e831fe88a7cc9428ff5a8ff4317a5a850a14b522cea64cbc4990a4588b5a842a9d062148b4f8539fc50a2d931b)
(br 106
(k 7 12 0x84a44792742f4b5919cc9196a8b06d2749f2445c97a40a1b1d849da1d56a193194951d18f0b16b5b1fd0c24d6a45880ad4ab3f850a030d1e2508a18690980c769a2a2a48e31d5340db0947602bd918a0a0242a843aa3a11b0980ad62b2f142284fa2851624466a7c544a1869e31d3264a0933269a436472744df6474275565ea442457a9f8488b2f478964495133a682889d56b1b)
(br 66
(k 7 11 0x48c145a9d45aa3a76891828b53acbc5a88ead4ea254488cd3ab460b1b1fa3fe0a14e929a4758887576aac1d250bb511a19111162dc16369f0ff1072374814f19425d2ff1d292bb6860c72313a45a12ff0eaed979090af3b14eab13f230ae8490568bfe36bd142c9)
(k 6 10 0xbd262a7064ab26b08b46eb29acc57b250bd98bb42e646939119790513598af4c98dbec4e99a5a9231da668ed989ff434bc7ea6a8289aab33192c6d7ae9))))))))
(br 138
(br 54
(br 91
(k 7 11 0x1313457a4c58a84a143a53e3aad4958d1b1919434c521ad18d8d58484c5a2bd354c59fa4426266c9458a9c3aad4334ea2f522d18d8a726e9f1aa5ea46127318a7493f4de620bd8ca1aff4dc8c9a24c58a355d22653186cfe1618a8121a2c4817498a9f102434e93151a9153a2c45899043859392ba850a0ca6ad6c58ca6b795c3bd193a50d9f9099bc2d2267)
(br 106
(k 6 8 0x404c512240532ab03cc34e9908e25651d25f0980ad41c5f63ec3fd167d8c93915333a37134261a245d2b1)
(br 116
(k 6 9 0x18a2ae9f1d56b2916223c752c56b3508f5abb427e364056a76c244091b23cc74a51a27dda4a4910a61aa7d32cd)
(br 126
(k 6 10 0x2f41fea699282931623157b59038bed1a5897b351f6ed09950a031d17a234bd142ed3388d4790d4cb3446c46932675092346e322c61aff)
(k 7 12 0x1a275204425428d232628ff989a2bd1260cd4c51d68ad4ea408fb2d51a464fb3457a2f4ed92a3c91a162135fab9093b51e48ced338a1434334ea48b4468931508a11a250cc4ea48bbc46c065e4c4a114227d0b24cff98bbc129a9bbd5fac92691bec98c3414e6f24d2366b463699)))))
(br 40
(br 132
(k 6 8 0x464e921a74bb44c962d50c93a54214274a050d4cb34234d58087d0fb0d21a8f21a80b544f511236ae734fad442898a4a9f474fa6884ccbc4090b2526a5bb5602bd)
(br 141
(k 7 12 0x4cb141f4cd4754288866a1a7547438af44749977a7e62b50cd508992f48e9fa66a85de19a5e9f633410b114298b261a282cd4091956444eab41071217555b993315ec94326be1268d2d4bd988aca229a96391a4498b259afb0834c83e9d56a1069966881215414e47fcc57a2d440af491a663ad1)
(br 159
(k 7 10 0x2dcc52345188d0eab53256f0d08b4698afd26aac8b755af43f5de2ae0227a5198b016ac7414dd24345321a64cbd321425a9fdaa1a30b29d6e1942457a495924cc345b8d188aac4894150b54ce32433a4546cd)
(br 69
(k 7 14 0xbd1aa64b34ff0679585a942ef8e93e234b52f602143254059228c4f992b73a54e2c43e902bd2648eb54fe3449c9ab191ab250d566ba50d85e5429e5e3f9194347e9da5ecc4142d580c76ae431015e9191fa4cc3440ba59a4950d3a5016aa444c8b516ebd9c85baf4ed3264a192a11fdab13)
(k 7 11 0xa797a143ea443456e978d124c2f50aa7ab9cc479fc54868bb50a264ed4689932468add8a434fd2dd7a23aa12f47f245aa1fcb72327da1afd142d51a276ba59a18a2ac8766a846297a668bd3fa640e9669fd52750d586a3a1d2a9285da0d15bcc57a852627485bcc61a7d8e976a36ea671015a8cd2c8cd0e95396ec5408d52628ead42d5d2cd4f8c50cecd2c48ead5a279)))))
(br 47
(br 91
(k 6 9 0x13f16ad110abd19a5e93f62a04428bd48884a44c940868c6c97c25262054e2145ea444252264a04346362148d84a4c48902a7ab9cc468a13150a10a9968898a1a62a157a67)
(br 106
(k 6 8 0x1c462a443ec9948aac445d2388bd11a7926602b526e1fe769f8fd04b45b26ae0ed409fc648fe8b9784cb1c8b27cce27caf99b2519afb1fa66d0636a1)
(br 76
(k 7 13 0x1253f41e4989d23261a559033f424fe1926b1fd175707f1d30b548ff4f84ac44ed5599c49916204489293b4ea64c34ab3f8a92accf2f16a8ea1a314957e8d12548124c9ba4a86c2c475a32366891ba4a143498a551b1b)
(k 6 10 0x3aad446b14409922d51b1b0754a848d9afb46901262fb5e8c909f4a922bd152509d47d9428d3388d3243b6627faf50afd0a92d481668b57681c636b51014096b0918e53ced252a133b351ae9))))
(br 76
(k 7 11 0x1311da64d24a7242638c95ec942f64a5086116e9119cc962c4c4967e97949484a99592f8485b9db0b98ba446e92748cd44cffb08655893744c64b364242513508c91fefd26e92c2e630d10d9782a622fd9888d848c73563a48cb75ec042630b3a97a1c467244445524356e756687d1e58ad1)
(br 91
(k 6 9 0x50a142850a1da6aa84f2284ea9f0b131838ad4b13a861194749c51a8b0cd3ab443150a1cc689d52223ce2bd)
(br 106
(k 6 8 0xbd13e4251d8085ec04e2b51014953e91232425f61d47f9f61a74ac44688d9a926649da0fb46a44398769f4ce9f10ec9668ef4063aa1)
(k 7 11 0x1d4c92c43b4fb45a3492af4628a14688d2628e9d57a3b4fb13e911daa90fb3b51aa16699c5a8a176901314475fa76a851a3b4a164876cc4ff07fcc4c249522262fb494e268c6d7a85076a844fad4ea284b5468344ea4fad495a4aed58868a32710e31340476c957a8f1622d51a768ed1428d848284fa9f16a75106389424fd4f48a359ae9)))))))
(br 54
(br 145
(br 91
(k 6 10 0x2f44957a6ac645096f19e6218aa7505258cbf414142502bd9a9096a9fa4ed314264ae926e204a120c948cd4c9aa91aa8a718c34522752663a19e570d)
(br 106
(k 6 8 0x3a448c044ad0d9089980ad4426322134d495d22452b86ac42b9ee234b1338813f8912c4425229f9494f474b509dd461afb0ceed3a90912548bed7ab9)
(br 76
(k 6 8 0x19a2f60284c951d0d18e9094a5d24c51d92bb433867928919791d8dc3446e62509f655525748914c61a18f3147602fd)
(k 7 11 0xbd109468468eab58ec343ed1a588fb4957a0bd17ab9abd44508c54057a8b0ea3ed7b1b428751297d8ed50a342563286a4ab124a494fb5c8b980af4cefd04f94d6a1a292a6acd31502314fb21ab50fb4259a629015acd51a3f486ad56225e850ea4953e530b94f9255899dda25e8dcd52525e8da145c92524afd4c5064953f15b2e66292d5d3e8094c288edaa841a02a92c484ae66a2c4b99299d7ae9))))
(br 152
(br 91
(k 7 11 0x1325ca145882570d339257ba850aed0ed3451a3a8689d52210d689d48ec9532cd07545922425132121649f53c6476b450a272852464abd1a22864a4351a2147ea4a915eb144a5da86925076bfcf190a4ae90b153862a9e570d4f874bb44a5d32527295c34ea1a2f111a1f4d2284ea4cc363ab5)
(br 76
(k 6 8 0x4752512a5aa170d11ba9a16fd086a459a21a8e9d56a930e9435faff1562d492a84ea0c785c953eed)
(k 7 12 0x12549c348ea1a752128d1febd086ad4ea21ab5468d14257a0935a9d4ed0b92d46f809dabd92a3c284c53a93529c14eb914f1b9abed1a0914ad2a9299d621bc8d9f642e03353fd7a76bf414e212b96698a4851b23d2b4056b354696223c671fa92d645388b7ebfc18ce65a86b109ad90c2e67610b538da9c458b522dfe5c88b47c2d3f355e885a7cb92c413eff90ad5dae9)))
(br 91
(k 7 10 0x43494a4a234b90f79aa0a918c868cae1acd0fd748829a24324a82bde320f792a4485ce52b86c9c3a50d4f83de3274c1486b552309142495052d5a226a42a4abd14394c1450bf45cb56320a74e8995abc45a93aa112529d6ad109942d9a5345cc953a6aa461b1d)
(br 106
(k 6 10 0x2c49f2b301202414e99282d92533ac61a912d486a32cd12280902205357d9015aae424af710c934f92524ae9435224bd1926b2580c248ca1a13a5a9650d80843503092d5731d)
(k 7 11 0xbd11978a7c539f6464fb43612ab1564fa0423af120ad15aa4c46c24e36fb82882b45018e8cd4251d92959245091221a32995b34408d12d5271d86a643ec3fa1642d326f24a7dcd44293293938a0927194359a2e4a146426abd265e249573018ebf4629054899a849293148da52fd434234c527c9120e4f05ac905315022d4cd2e4811095096a5ca3419d225aac48d99a8491b425255caf66ae9)))))
(br 145
(br 40
(br 98
(k 6 10 0xc92f4469921cd3f1111d539a22f64a7dc6c2d466a153e1064fcf51a2a47f14e80a4a855eba48d89f20d8e204bd3fa64488fb50b542f4b51ee4097b2525680b44e6b7)
(br 106
(br 128
(k 6 9 0x13a5ebecb50d248a643ed7ab91722444ec948b5e9322756a50c745c96a2d413546998694d4695d4945bd353a0b720ecb3508d26d3440c957b09)
(k 7 10 0x7d1dab90a323a9299ddaa10408fd48d55721930992bec2dd3a588815c9424757b1908b5092b0fa58932c9bd8b52e484972b109f93a3aa1219092c684ca440925509093ed73511512df06496174948c345057a5c8ed24abd9c8672e43396ecd95892bdc424cd4590924e84ad4cd399ac4251a428ef3e90d3e424cd09dd469e84c3522e9))
(br 126
(k 7 12 0x2dc9f3246496e9d14f3ed1a2528cb3592768428ce51bbd018ea843a419e8a9abed1ab908b4693a434eab107dc650d3a4ea42aa4495013a48a5484f92280a161a9913910a41cc5d21d28b3ee323ee1a26432cc51d2e6022a285244b90ce458998dcc48d98e2453a5cc764abd)
(br 118
(k 6 8 0x3386506586b265e3246792a6486a4a8e9253ee7243592a30ce4bc58972679585c9626711a9ca8d06e9)
(br 102
(k 7 9 0x10b1923a285932516e23a29d7b1b428d114f2f4c864a8c5e992b714268a664b0d085496321331d68895992b713e68a661b1110246886b45255e885495323ed254885ec6493cf5090ce4cd3d254f9114a4bd2652f11a2e57a31d0d4c99ca2972515a217b4592ade56e9)
(k 7 12 0x8e8d18892564a8c245013254e84a4ab713e688b70437493210d6e9f1318893301868a14050d28c998ead48c8baa3a9ca8c98ade021923aa0248d341f491a6adc53a5e29cfb34636850a716b0197832cc4d18da661a2e44c993310c71470d8e88b10b5198c04434d18e8b70ca992160309929194250128284a0c5ca56345094190980c344086727d0a4c8814c50941c95d2bd))))))
(br 91
(k 6 9 0x19ad106ac050a48af4334d54f8995e8752f5a267074b342464ac52d53e26ecd19a3dd8a8d688a7354869d27bb34475a292b150220474a028cbdd7a73)
(br 106
(k 6 9 0x2448690d7d87f7688121a911fe762569527c7ea1a91948489030910a48bed7ab917225721445d28688eaf49980ad41f676a34819d87d9da8d1dac927e521f71b18e5319cea43443592cd47532a1)
(br 76
(k 6 10 0x47474af4929a23ed114f463c95d2cd24a31c676888318e9f74bb47da0274942fd13d3f5257488eb1e02c510a3c91620cfe1fe5e21653a7c5a96762c74c98d83a92a648caa9284cf0d)
(br 116
(k 6 10 0x21a7e99a7513a66a042a450a14b54fbb468a127e9290b97da133566880c356a1f735628958ea3f4bc4f94c5c99dda8d09d8082153e424b980d5c21cca4699eea10a9f4058a14c3499d06bd)
(k 7 10 0x648eacd314468ea425258ec348e8fb668d1768b92d45aa7c345728d868811a27da34c91227562c443a87d9daa14690123aa16489118431e628e9253ed73015e8c9232bd1923a9014657b4f3b45ec94115352551a24acd6497afb388c9234549d480a1a7daf4cefd))))))
(br 91
(k 7 10 0x68b1417239a7c474e6d14683aa7c3ab4522cd0a1768a107353b153e1113a90d4cb3450bb5a285094a227510d3ab343dd3f4fc742c93eed42839a7cd146ad43443ac950948864c2421d6ca724e3467e848f11950d33c2d0abd)
(br 76
(k 7 10 0x1110ff46dde4058b1d23a92af41d4914752625278c959213ee9254c534622cd25e858d12552619dfe14e3f91b85a542a65e8db159215780a54a1a3685b16230d126062a7e16e92570d7f89527219c8b80b1622fd0aa3282ada27f3a84fa850a27cc94a96aed)
(k 7 11 0x3fc7fa348ea4cc904fc344fc756a27cc92358a1a28d27cc9669db1109f2ad8a284a93a8a1768ed25288a6a4abec23aed50a147699d1a4d52f24b1d42c31a16851563b616675ebf44459a084ae66acd252b5080ad66ac54687119c4fad5da1c4458ce8d27627e1614f1942d097f89f76a157ae9)))))))))
(br 85
(br 102
(br 103
(br 134
(k 6 11 0x22d2520a8e893c151d8da144764aa33f45493a4ac440ce45c452a3ec17e6a85a2d42d51aa3eca788ab420c9f2b65224e3a2562299)
(k 7 12 0x2aa9924406ad05da8f9586abb6aa951053b51e23495245aab920a0ced57692206792bb63aa12127c8f99a8a5cc54388ab423ca323ad51aaad4992524aa32b44a8715688b50b566a22c9d2a444ca79aab4356569588c64929058da221431512b1113a4a917196a84660a8ac6d253548ca369aac6fd44522354f908d9c5f3350fea7c455afb))
(br 124
(k 6 9 0x3fd278da648288d11aa78e8918aadc62a2b1108f95899aa81c482a663b436886893ab71113a906996288b0c549a64a191162a9c62d3c9a98af756c4c46d11959154440a2aa9c52653cd55afb)
(br 138
(br 149
(k 6 9 0x14e244e67926a53a2c929a2222ad53cbc40a2276876a233f8599c9a8868f2220e2fb345262b49953c6c3991345a7e226992229192823552e9768ad0da86a454e0be992c2a5a45a2b7)
(k 7 12 0xd51aa4cc34424ed9b8a7a7ba4899f61f711458930e23ec858868b28cd444d16b76a91343532ad21a20dd222e611fe5ba6422d6e2866ad5568fd3547ea37190d13c8a745935b9906e914197a371326afb48d8c122751228d0be89a652628cad3f4997f844d331b4949b8bee94089fa0c7489986cdc4c8bd92a13135b925046cdd06e976d54978afb46371d))
(br 152
(k 7 12 0x26aad1a2b7095459f6fd26a5b91d3edfa8d26a4650a9289abedfa464d15baf4071b5c764a0aaad2452624ad12b56e9904cc764aed11148a3a222fb3b4ce2aa628719aa343aa229174853a1276874a232b4748e9cda28d14e495a2915b81c66a62a2c309d55a0aa1c4d18e8948b742e3b0d56c947495a444ad869d424e7e86785cae2227dda9521a45d297490d24cb78e89f11b1d88b15325f)
(k 6 9 0x82adc8ea125bc947ea0a84bec19c314ba857e935568936a868a34a1a456f1908ec6d0a1a253a456e568509a3291e25092568c7532045c2cb7a8a45ab0d)))))
(br 92
(br 96
(k 7 11 0x116aa899554f5d3090ce4fbec1d52b398a1c7495a33554f4ced11f6fd26a9284529e3aad0ce2529c99e0a1e47319e6a2273508922c955a1a3110e6166271d0a0c7627351d27d93589c1419c9f9a86723ca3408da23da3253abb44049abf4c206d216331d2aa8d848fd7d8a12346d3ec94bbddad5)
(br 103
(k 7 10 0x223017da141f653c350b0524aed14e0672fcd5f67687d9da674a888c04404e6fb42bf44a448c75261228d08586ac66a3ec42a9e2276ab4405223f50d3084695b1313542c361220a84a34fd11a405fa4ae1a850e27f7d8a123ddad5)
(br 152
(k 7 11 0x495110958887f87f29e6ab14461a10aa78eab42344d4948b19a9ff1b36a154e4a45451a17c589b63735445f6fd0369fe4aa08fd2a2939fb25ac8fd7f836ab4fb1fa74833a0c7f569466115a1068942a9e6a23c849a242484c95225f039a154e49612895baf43f4e926a328da68add1a234895688d06d46adc8f3a81564aad0f22a9d546ed)
(k 7 9 0xad214569aa7f07da45aa5690d3ed3b42c6c1230923268c76861aa7f2161ab71054461a7e9115691950d0d3edaa11186c9d1d222a0c95daa311949486a4aed5b9254742463a86adc3ed6280846562a786cd55a163253eced1019a843a9d0b1d7e90d3ec769fc3ed0e41a45aa6d))))
(br 72
(br 142
(br 104
(k 5 7 0x2647cadc89b044ca749294622b391f28a9c4449f28496f36c956ebd)
(br 134
(k 5 7 0xb726453932ad1264cb540db2556cc416e855e87f2ddaa2f4ad16e3f8a344616d545888ab54e89)
(k 7 10 0xc16a8f95ec944e9aaa11422628b4687ccd445c44fe4449aa4af94556ead0d52f64a116fd19ed55085384f499b449b3c22d422232b4beab1556bbc518895b8752048d608a722c8d215fa2628b08b5ba257a50c50e1292914a709fc466a8b56c642dd7a16e29c8b9acbc368459a9265bc951156836a9c9912f4fe6a4ae968b7e909264329552c94f16e3fc4d1e1448a9947ea6a5d50a2dab01)))
(br 127
(k 6 9 0x8cc2427632344e90db1960c14505119891b748449823692aa78cbf45b92a41a223460a0ca8b29c68af484885a0d16ad1ee8494e9598c345097a568b3c6e321173914efd1332f868bd11653ab62715)
(br 132
(br 86
(k 7 14 0x20289cc42a28d2c66a1b6530d05b9b69a4d56222c958888916e6d5e9695745bd54aabedf3251f61f741449131f72567b541c5162271b4bcda0fb43ac4bd17a4650d3a497c4c833ed16809746397a2e34f2e30d45a366a22cfb3be2212c613bc388da5ec4d6f15)
(k 7 11 0x23cda3441c5831909bcd438c6582e94695507192bec60c64e94ec144ac341a4712546d929d21b48aa3449d253ee7e60a760286b546a89522ad112a1fd1285115536322631568adc8ab56c611947c940c234a264a8aadc2dd128ab5602bd))
(br 137
(k 7 11 0x4ac441c4229fe6a22d6ef907baddf2bd0cf888236668b06d9ab3e02d51a22764a09350a349d6780daa1928aebed558ca7468a358305026a8b50b551a1e43fa2c929f668c6d7a1b43fa2c1fd330fe8f25f314591b53df73508f45add5b151628884a917110da929f7355687f5e85e9ab2f1527796f2911b7d8ad53cd62b0d)
(k 7 12 0x2c44ac44f920216ef992af488829ea19ac5c4e97a4794235c9492a6afb80b54151389b64a182fb495a22dc5ea225ba244eb3c7d9a2c18cc1419f1b0b1369524ac649fc04c2223014c8bd2369f9b44960a9aa243589336b05f6fd1ee24df668932344b72b49912558856bee6a6d9891b3dc6aa0afb345130d)))))
(br 67
(br 142
(k 7 10 0x45468a3c5e942448a17792f2236780bf42253a1fa22e263b5df1550b549a926434b9c04508a0a2686ef849112227f5383fa25133bdda11577a265943421b35b9897cd62731097bbd138a9f2a145ab45093a2b4769a28d898811fe8d3f488ab44d51144942d58c8a711b150fd8ab5602c1)
(br 132
(k 7 12 0xd53b51ac10d160a7442a4a888bd274857491513a896a874c14215d2ed355829f0e95e844a7446b05ab0110a3c87da2ce22f43cbb438850cd5112aeed3cc54be7c8bd202d5286989357d91986ac4da1fe76a22c726a76a227f448339168d1f288c9445dd277bb582ad)
(k 7 11 0x23c22d4280b5429e1a17dda0ce3f94e4bd17350feed8a87d94f350feed7cab42360a1433911b016a9da45498bb55ac120a8890d7e8bd2740ce5f5ecc5d21d223633053f42632174a26ed60886915436268b21a899318abb55aff)))
(br 127
(br 52
(k 7 11 0x4647e8d186d545690d4657b3510d3a53b0513268b14255fa14f0d568869d28b05f56c24d108b16e7342a9d7a23a9929c95a3ad162cc40c78ea658a68be47e92b3a60a29cfd12995a270514e11aaacad3168c758ac1)
(k 7 12 0x4edd2869098ca36830bd3b50a414ed2f4c55bcac3451a3a8d15e98b1d08b29dfa29cd16287eccc1745142a9d7a11250adcfd3a5db310ed31626f92364bd1b7e85098b1d10d5e98a835b886bb45ec2547150e9232748a1ccd1d68a360a22c99a35fa0758ea844ad42ef23ad1256e976847502a711a20489266988a11c6568d8eb458ac1))
(k 6 11 0x77a32689d286a34951da6a99e3b5829d0d51aa92a74e24544291ac1749423552a9f0bd778d51aac18c8b7354cf86c744e88a89bd3512b75e85ba743ed554e8fb46b05ab01))))))
(br 81
(br 102
(br 103
(br 137
(k 6 8 0x131193251de54ab433a123b53a568672763a13c4ea127320e6f1254099d933b135929192d893568938e87507192a04849cc54e4e6f21a4aa4d931b)
(br 134
(k 6 8 0x4aa3a6486b2b51d24ac993c6c0c937a5498a6a3f64e832629aa8725a7c2c1e3253553e568789425d8e961424a712a990aa2c2813fc95933b)
(k 7 12 0x50c7311d2a2c93f9094551d468326631554cec4490b12a9f11b92892c6dfa8aa46aa568d524b0b1252864f1b8ebbc6a8d53e893a9f050e21168d93a6f48af49aa464fb56aa13e4ab555a1aaa12f49129e8b4ec4453a789ab0b8e893c6c25636730b250a759319)))
(br 68
(br 100
(k 7 12 0x98a4a4953139d2d1b23a92a2b3b09aa3a92d0d312d88aa66361e3311026acd5171314e274d545c649d90b3fd130fe85ced16539273fc35cec456630b4cc3449e4a4c48ac4d278d92524efd638fd135a4c54a0a6b196a93124f2308aa04ff3b0758acd61afb)
(br 142
(k 7 10 0x3bc4b0d577a332709f2664a2649d20e86c24b74b0f131d0d4c9196a884b456f3b16e25eef25f137891944dfe2dc9da267fa64938685092719096adbbd136aa2c4996e14eb786839ade0e0d22ed34751264f5fe997795b29c3aa0a4ca4e271b0d58c8d550e1a10da7a4e931024cb1e4b0b)
(k 7 11 0x3fe0a6ac646ac348586941ba476a6a6a94f3fe2aef113498f10f1424c6936aab418e68c6c8b08498daaad498459d41d60a2268b6aa456e29ced424d1468829ab25105858d67d11a7c9196aa0b09125829aa8b3b53e42c8511b5b886c9e467fa1709236c710d85a7d3355)))
(br 124
(k 6 8 0x1551da64a54ad09ab252a22c3492238a4d5b13015ce31b6489524d5afb12216e46994b509d1271ba1c4e3ad1)
(br 40
(br 131
(k 6 13 0xa188d204bd3266f5b2634b11d4693e244a1649cc3251d8d91d45c4c22a8d0428fa3a96c9daaade522e4989238cd557a425da464ed8e88aa8531495190993fc35933b)
(br 138
(k 7 11 0x41a64689d250a047da343ec8c88174a1a465ab0ba79193a5259dcfc2456e469921fa92b261a44525122e94088c8e9466174f1d28cced136a9134346ac65fe8b1024891a4752609941b44e91064891a24593199d8a0c65fe17a4693264a9d5b23a64a4e271b21a8e88c941779f53e11640a859309)
(k 7 11 0x8e9251258dcc5faef0b92866a8891b22dfa324bd928aa9f4a16ac64ad89935835d050941842e368491b426f68324a91aa8d556ba43590618e8317a6a93291aa9113555a4849aa4e77a329d125a7c2e3a42484a0c45a6aa708150c95930d13a5690d0e31917a9dc9592fb)))
(k 7 10 0x27c4ed3e0d1468eb555bca44567644c868918acec435159dd649dc8eaabd0989e2bd256764fbb4a194b398459a2ed899191a2ed0e24889168ade771d0a91f6953991b898469231549492a2a9543676c9)))))
(br 92
(br 96
(k 7 10 0x101222ad12afd15a42d6b1d16a569274d50b3abb4769222763b050758e89d255fa0937da760a1273ac450520f1d5a9251de6b075495d30b0c793bedda9f07d2167576adc8096e4f49cbb48cc7502474fd1fb191daef3ed3ed5)
(br 68
(k 7 12 0x10d21a255fa113a8a126356c4418d5a0eaef18d6b1d063568f7154eaed13f3ac14434fd8893b2b42294156c94758e83c62f250b67da16757689d4349dbee0a9f1fa2760a474928eb0b76adc4255a8089cbb50d0c71d3aa0a42d6e1ef3b2765b11949eb64650d9d9ac9dbed3e42d4b15b46cfbaf9014762e2d6773513e80919404b58ec2502d5)
(k 7 10 0x474b721a7da7c1d48e9dd26ad26a8e91147486a053eb50c71dcea56bb448886a450220cfb0fd489ad3ed510b1ac9d4188310d6a9fa3f64a6b48af416f3b869fa43622144750b53f51349c6d3b8e8fb1063aadc7da7dda11d8dc4c76a3a92884d152528ced7b07)))
(br 72
(br 142
(br 133
(k 6 9 0x33d7a13ac182c6453d06929130d1259d84cbf64e434891e2cf3069e4ec8b8bd849332759c5e912679834f6ac045e8996a8ad2862a4489d0bda7b559eef)
(br 69
(k 6 11 0x3fc8cc150d113262389951aad1ee26a8ccecff3588f67af48c9012d691c64ef4369e26a5bc0483c344499e60a0e82c66762470d7f8f916ec11f260cec839829389a74898b78088933dded5)
(br 141
(k 6 8 0xb79dc1c424d129d124ee0f0d13a24f25284a2449251a2929cd9eef1de2a6763bd2609377abe7d17b2517a4eb449713)
(k 7 11 0x274d550c8089d8c9df4f08131c68a7632355de2f45e9329d0994eb56032721a9289d13afd80880a4abd344e2125a2c1d0d152355fb0117a54c4cb74b24a2f5a208d32a0c20f134153a6fad86ac049ca4a6ac4dee2725687192af4d5678ad125325f283892cd59ebd21a80b54b61ab0110141d7a7110786a3456a0a193071e2cf5ec64d73b))))
(br 137
(k 7 11 0x9b9266545cd51b15068be4cf142c14682dc93aab044ab3d3b0508b5b8ad8a846c5449845add3b25405823bd9ed5037a662bcec2bc6e2a4547b8ae5bc95f2355251524963221325354973b1314a8e23e8711f4e647c6d9ebd049c6e2b0d)
(br 127
(k 6 9 0x24646d82fd17a234bd56c5422cc146932829aae91fa3045ec6e2a13a8911a4ab060b190d514e9d0d70915a7484ea0dfa2a26b6aa2e461d50535453b25130d)
(br 147
(k 7 11 0xf992af42653a5ebf42f49d8cc141329d80b541f2bd9289bc05aa3a42349d60c660a0b76a9928986cec265fa355d2081346b641c163224cd5324f906b4e95a264c97eb0477b3e4a424425aa64a261b1b04cbf460c14d57484cbf4bd1122f59e60b56020d53e9a28986c2c7e84ebbd01869016a925415f21fa86b24435056aa4d1213264bf44688124d3b0524a80b5582fb)
(k 7 11 0x11b150c792af49bc144de02d510543454602d515a6a97b25358bd20a9d2470d13580b55164644449399c546a97b237d90522274c544e95a5ec9429b2319e5ec9602d585d3c3261a464fb829012ddaa2665b86b91c04f9202cf5e9cc26ac78a88c96e2dd829d1d2306328d82867c64679932524a234b78ac057a13791a2a103258596f016a8c916e4ca4a839015e9aa512261b3b)))))
(br 62
(br 142
(k 7 11 0xe68da7646d3b5b95b4a51b1db3ba1c1c29d1267c345697a608c16ac648391b448a13459eef0a7448f729ca1c2e3208545a372313185850b54d68977bfc3f99e7b8b7608b74e8bd2a48ccecb61de9319e5b8ab9668624cbd126cf77824c8a9fda292d2ebe4b8d8bd20e57df260a34275f22d425a75122748cb5582b708a92560d7e96274c13a8ef57c7ca74c12c91956a4d1713)
(br 137
(k 7 10 0xd522a495f2bd1822157a8b04ebb60e7c99e3b5833b060c550d5a91513af933e0a0a18d9171513a282ef2db3c56c67bbc9dc662ac16a878892be51541c6c8ca2d7b390b6454d5116ed4691b1dc8abe48ca2d2641c8abe42db3d7aad)
(br 127
(k 7 10 0x262fd11b5e9422831b2928b56c543f4ed4567256a24265da56b049ea12769fa3b4d54151260ba4237155e88dc555a2930515ad5448fd355831915a2f4a12b5168486a9ac83262ad9182b66f5f22a829ab4906b4fa65130d)
(k 6 10 0x82a74d52dc8d1de4ee1a990cf3a60a434e95e90d5a88933d0d465aa10535488c9512464ef67a744464a8699e7c9aab5aaa7c3bdda21aed3e5263b4889f3154691133daa1857aad))))
(br 57
(br 132
(br 100
(k 5 7 0x1aa86a34306025092541ccf86a74429f240442c959ebd1f62770d8384953a46b558295)
(k 7 10 0x67a746aa0a12ac1346768d1d28697a1c53a1c59e1d29d235822748d4aa7c688bd92a1a19eef081509a30708d2897a3459f0d8d86ac644691267c345a89f2dd3a1c4a13451b079dc744353a8a99e41d0d20e60a763a19f0d13b8399e86c751a2347da748913a5351ac116acf6a88d11a1aa92bed3b2308d6ab3d7b01))
(k 5 7 0x1df233e464a24989de74b043b5d21ae1b3b0c92f54e3a56b1b))
(k 7 14 0x11906b7794e1ab0b41c3420d7a56ba41fa82c6d214767a2d4ad485d21169f324ad8c893c444a91d5ac861a1ab191fae905ac851684aa30d918ed0ed9dab444e3ab598a244a95af91da5a846bbd5a24256aaaed415d2c1))))))
(br 69
(br 102
(br 86
(br 106
(k 7 12 0x11d3ece910e498f11853f191230d2268e899506125051d4f4318a3351264ed6f3f16e4f9263a8a34d8c8c92a30b86a247d9197484ca8442d32918685f88c8c4c87dcd48ca6a51a0874cd62224c86c2c49bbc9da6628a82b74888732491926ef42c4f9261345d43cd5431510e4a48ea52ef22e94c64de464509235191843c662244c4a5e2889227f4cd6f07)
(br 100
(k 6 8 0x1151f2b73bc3a90efb1de28b23143158cbfc466227ca744752577bc4495e24a4a788717e8b1191853cd42669e8d86592c2e6225f3524b0b2862b0d)
(k 7 12 0x22a9aa447115223cf24ea7ca0a621268978807689ade62510ff44d264cc8ad056e61099ade0ef19490d1f71522643c1e227511b2258a262515b8f129a2d652b7839f6f92622165a8b728cc436a46a194883d44438bf0b888548f96296f3b1526288a9f3375b90788c4d1e24b414e90d494435fa8590d779bc77a269320f111254367643626b7789150a18abbc94a22e925288c35fe99)))
(br 79
(br 116
(br 149
(k 5 9 0x23c7e8bd35632778d54ecffad9ac8d90a5ba4c2f632f709d3396f0b)
(k 7 13 0xb76acfc298be9307ea157aa72528ca630b083d1444cd4ea20ef1204516527688d9aa850a05094e6a5b9de7323d6a1227512250a343aa3c49a16818a828a34b711250c648abbdaa484398bf1120494bc58b711358ca4a495214550b9b83a9ab190bd354db25456764ec98d05290879fa63353fe360be41a3442af43a98a8110a3aa7420c639aa325b8a177b564755))
(br 134
(k 7 10 0x2dc91a6267a1467a169917a3bd9e454cf478ef31532192829f49da256f250b72664667c445e8a13c59233e22fd0999d8bd4454e4ac549df3b67c1c488b5244fa16e914492519f191354a66efd13b67bbd42d5)
(br 140
(k 7 12 0x82964cf17a275126292b1931b41d42851e22153a494bd2229d3e89d20a8962adcada2a67a2233cd2224ea46d074949b93b92a257a8f17a16ebd44895a369d9269988f21c544ccb289266adc1ca4a422c8799ab3d42d5)
(k 7 11 0x28467bc462a4a991123c58ab718a46c67509fe1431d78bf467a2a4492323a46e4acf06746e931550b543f6aa14eb71daef1f2fd98925554d53c5121de7eca440c7410f3329dfa77bb48a9211da9dc951d455de4cdfad55088acec7c9e288d6c4ee5217e23330e642a9d8b07))))
(br 100
(k 7 9 0x434f91139292586a2422731448751561a9917a78a323bc44d132522b19065488bd24b3b44c356ea708aade322dc9986aa422b1b0cf77c944a64a4ed1b85c35323fd1b236fb0678a8a77fc644cc35fa3bd190554cc3477a4a7ea321749986a243f5357da4a5261a1748d8cc55aaa1)
(br 142
(br 80
(k 6 8 0x23c4e8c52151b070960cf4941d1946bf43fd0a991324399e0cf4f60e872c84ec1c89a168115b4adde89a4c9643467a2686a4d22d5)
(k 7 12 0x4348da0e88b1444d1e7893d3fc98bc5121de751553123da2121446268f6291341c89a168986adc464e2244ca7c8c5434789643ba44434baa69196a891504f19292d129d0fd2dd7a31471468629a28d1121c4f14453a3451ab72c893234434c53488893ac546add22a720e4c56e3f444adc8f8c898912b72644ca3da244d07628b744498a0e68a661aa9))
(br 149
(br 91
(k 7 10 0x3a4c52270d2768f10544bfc1fe0e0b2d1081a29fee91070d2890d22a82974810e97fa1a7544aa44961a838e94850d4643bc1512315f29d10d5e91a345111a262a3462a1b0548894be468c14889a48d16a449114e98cb2a7)
(k 7 11 0x1fe4697a13a679650aa708299e5d6a89ab5485892a1b356799d0226ae926ad51fa45490a32cf253076a9643f507354c66799d1aa108a8839aba51a3dccf26286c1c3fe3286bf41c4ea4d506e95eaa42899e31522254ea10d0621677ba50d21a88b156a18d4299))
(br 72
(k 7 11 0x7e9d28d05392a268690d4391ad51073a51aa70469948f7e9d22050d4caa422b3329c91a0e9d398e94649bc35fe4950513b1920f0d1d24353253c5676264829f27120e9d89adc435324550d8390b10798b3dfa748749057ea3444e5204346d262a86b55422354e4a47ecc44dd312530768c54828d18ac4c949155e8e99a89d82c656f63)
(k 6 9 0x123436767f4ccf70899d90d7fc2c10a695e9073f4e92dd1aa71d241c86bf4868ea484cae95e907246e94353211a4ccea731f28f1d28121a389fa749956ea9)))))))
(br 127
(br 134
(br 138
(k 6 8 0x26a77ab49a9ded5056c4d262454eb70b14994efd048a85aa4d448c655a4bc3e922b753cec4dcce2c4832456e1f4916a9fb0b)
(br 145
(k 7 12 0xef14e2b4b52aa95992569445396ad126a91a6adc5b919234d62b6924194e2c4ad162b515a33bb5de20d494de16e9075589324989b94cb7095a7a6e678594efd064ac4ad1fa77aa2a13587526526091a8cde16d5)
(k 6 11 0x20d6f214dd2f0a77e9523dca73185e932671328f8587ba0c48a9d6f2b0b58884f89f53ad410aa75e8995aa256e2f48d21c16b53d347bd3e569bc64418bf0b56843ab53742c4a8bd53cadfb31)))
(br 116
(br 96
(k 5 6 0x4f95b351629a9d44d6122569f90bb442446a463305)
(k 7 11 0x388be9f13ea72b412b4fad642ed05e9632b8c858933418dbf44f8ad5389d2f46914d779f44f95a2750615b4d36c64488bd4f89156c25aa067549374f90b95c8427cad9a8ad4de170976854a3454a6498af426a8558848dc53556885a67312455213e56cc57a51027ca798af6aa2b66a6d7ec8c5393e29c698ca1213598af5fa26b092629b89f2d6572176856c444e9424f55b196a92b27b1b13a5ec660a89))
(br 140
(br 106
(k 6 8 0x1121e2bd3ea7c4f91e8492a2f515304fab110948c4ed0958893a0c54faad2569d844c14fa144c14389f13e7d1828724e82a1)
(br 126
(k 7 10 0x47a4458a0a2b4895ece43eb243a97a5385b9d48ea34b8a52b115a509453eb242b4d625662bdadc8c5e88d2f55a282c15894e4788929d6e234bd0da60ac4cf2b0692369a918589935b15a4aa4cad8ad49d7e831b)
(k 6 12 0x88cad23141304fa4a51a283392831b5895721253c6d93150b12269da16918a8569133507d8594f155b868c5636bd17a27c5ea250a888911f42453a895b90908109a3894e89d54954e91a914758305)))
(br 119
(k 7 11 0xa6b443aa22534755b933312b49e95a508c188b549884be3b2356844cc56e28450c75aa284ad424688b598c8582ed2221aaa18e98228250d553d9188d2c49912b1109aa344690e8550c7662fd0589f4ed11b4453e4cad6624a8b723ab568876b0497a3633bf43391d8db55425253d55433a84236925088daaa44505113a91a237119e941182ed234a0b5448daab1a49f55b15)
(k 7 10 0x5bad4183214756eed0b760c142ddaa0fab78290515a54c75358889a9495563aed4158216a16e9ad555b1d13597bb5f228456cd42855aa90ad488d126e38ab4fab78a8bd2d5151da5e8ed4555ab7085539db5117a25e8756cd66313)))))
(br 132
(br 72
(k 7 13 0x3ed193a458a544c8a69cc44ced135b892bec4755560c64929338cba60a9d13223c9912544a756ebd1f242d3228b070b6cdd0b21e223a66b154351a3e492ac477a1a92a653a21a42e2ab116e0ab1937af45ba169947ab43a56241c5890e49cd4bfaaa80c2c80a1a1499aba49ac049ac362a24ca4a1b5183a355a2aaad26e92ba49ba770d01cd12514e95a5e89d2b677011074e88f4350756c4d6ed5)
(br 57
(k 7 11 0x86add6a5e84696f071826ac645bc353a235431d0b75a90723ab74e91a2dd7a2669daddab01077bb5820fa4ac65aa17aa71253ea756ec90d5495f63544ebec5aba4e2183050fa19f3b4cce2d510a1f5aa74af6320fb99b547d07db5507809c483a84e94684edd245525445824ee0e475118dad5de2d476b04afc1c4e96a5ecdd6e9f)
(br 67
(k 7 11 0x182a721a4c9822760ea116a17ae941cc14e9ab010ef5a836ba57a3b61a0e2b54085a98283c047d10b91a0e60ba53a435010fb80a1a74cd5196aa7c3bd825ea1a3053a12a3ec650d6ab244685097d07868b12a28cc1daa174930e23e542369826520224df644480a227d9c4b18a8b183b56da0c9589b458c1c9abe43264a554a19ab053aad)
(k 7 11 0x1822dd3a1824b50c743a5da589193a4b716e8f5e90b23a88902ef1de74a1ab75a882c64b74e8b70a09457a10d7158c65aa9f1da868b74344e836d3563196ab240f958a3d6e434d52f48993a53adcc61931b2168f1629d0a0984b18cb553e24a89a748cc5c17cadc4dde85ca4494c229b1938a2694b5526071306e27c95f94c543e5424a582650fb44d0788b551aad))))
(br 137
(br 72
(br 106
(k 6 9 0x13ab70a1314b792a022c462aaaad88c1c3160a4d499ade02c110d588c50ba870ba3ea4cae8c9a4a1a4ce6a8d5087f4ecaea8299adc3150d94a4d5b15)
(k 7 13 0xb730486a54478a76081946d408d246ca460c156e0ca479531d43532c511547915839621f53315347a656ebd16e13305494b77c85b91a889271d839354743ed558c8b724d8b0560a74223073e64a6289abe4454517cadc868b7237358aa3462a1a993285d1358aac43dcdebd1524556e62a651e23b070a19abe53aad))
(br 62
(br 86
(k 7 10 0xbd43462be4355623551b110f10ca6aa36be43444b55deed11931662608c57cb244c511449294c4274c711838b11daa08a758cdc718a8b12f45111e4e98df2b71153e44e9ab110da2c5f329089889418ad7d6e0ca60be4449f230489afc448894b4f5f2f16284a5e288c1c8e8a19491b35683157789d222f122a83b563293)
(k 7 13 0xc1354839f218d82b7182127196aa842256ea90d5468b54988ca3cc1232d5588d54346aa8aed09d7cc156e314c11073e4c15ba74a98e9641f260a756e4348398277abeed232d54146ace562670b73e44956ec14e8ed112b7549d42dd7a4e8bd2dd521db071da82c44b7304999eed520a6ace5628318a7688918a92be56e285aa16e9d0a72756e14f2577bb582c9))
(k 7 12 0x8e99315142455929904be6a46c0446b244f66b1d50b542c8bd2d6621196ac044e9196ac7543070ed53a6209d355dac916a4693a465ab1d50b047ca2a305153569e9c8abb54a0a6b1b1254d636f97d880a32d51271d09d8ea4aed1dac126af91da9a91b2329ab559315508933bc8dcd61a11b3c63a3c5da86d44649e31925e86cd662ad)))
(br 72
(br 106
(k 7 12 0x15ab73f4a8a22c518a13243926a0d2444bc51156894a769f24c83a1ccf50bbc19289314ef4f8a7d451118a8597c5ba0c43926ef56843c2ca8a165f2529d90eef50c3478a7622447aaa713153e1325ec8ca6cad334bd4110d23e160ca6f24d8b4b4d55a1742ea4c288ba67a1d4301)
(br 78
(k 7 11 0x468b748ccf9295aef1455541fc932599f257ec1c4942c97b457e86723cc118244ade0b1914f4ec85d2e4a2b4c19a89796e7ecfd4d7885092c958e6934ecf9a2c0444846c05196085e92ca2a768d4460ec513b5b8b79f93b2b45251185911236a299918992dd1916e4b2345b91a8cc460f0d)
(k 7 10 0x4650128aa11524a443c1d4280994608c18cc150d101202f14348ca1a53c9acee4a80a3d3e4350154af4469fa4ed6e20eb74c89914ec1408bd324839c441d4eb70a794b04e6132a92849d8268e2bd1a49688a7d1ec51f210e7ca4c4996e2470d3b8aec36229920245d2983843c8c43c1e1a8d328bd0b79da651ead)))
(br 134
(k 6 10 0x992b42d532139a7935aba5e5f56cc477a2223692c2c32bbd3220226453946229d56c8c3bc50c96364bd1b4c9aacf15a6a8ca274a9b6a4a15a65778592b54f07)
(k 7 11 0x2a49d285fa27582444c13c55a285ab1909f5a93a508a14c821662a922a144ce23636a17e8a16a94113a6ac44f122aa156bbc568da7c9822d44ebf4ada2898ab42f66267bf5e22b43f85d2f8867785d7e98267a85ab0108d508a11deb52f50215a650caa10a911aad1a2a176cee522a4bd2d4a10ba3f6464f526ad8d8569ac4455a591de7ea327d27a6791aa14e838a0288ab48c9fa8aa821fb414ea85ab07)))))))
(br 73
(br 125
(br 102
(k 6 9 0x9d1d2429321326d8d905355424ea444c91b2648ab5542c92820e2d59a86aa449d1fcee324d50fecf4a87f46c9d7c90d109a0b54daad)
(br 92
(k 7 11 0x29f11435a29d0d58684eca5fa8286ac34ed20e20ac1a7a4e9d3acac829117e8b16aa4413a47c461a13b117e8c16ac045a8fd608c14e8d51aa49ddab520e9d2d923084d7daa5051ecf1da6a9fb07127768d5255fac139a7c214444ed3e9073aa749e3b511504214c63acd4436226a8b576a6acf30443c1cb62542752b1341cfead)
(br 132
(k 6 9 0x7d0fae95a8716a87492a354fab5aaa7c86843cd5ab0107d0fb25435aac929a9494d8a8f921a7cb264a495aa1f236ca4cf274d54887ca0e24b2943438a02d5369fd0ead)
(k 7 11 0x1c6364ebf46289d82b047ea0a86b5426a9d9288586a0a49477c35aab10da7c836c94f94e9aaad1aa608c15a8c120af94e8d580876b0460a759215f678afc54f9369fc3f9253b488c353a6089499331454da3049298a9d7c9f55a0a160b144151543542d52748a9f23e53a33d156aab52313))))
(br 133
(br 96
(k 6 9 0xe91ab0113a8ca0213a63c646ac05231d0d52b63227cad7485693b2535603091da3551d8c890bb5d2ff0ed928d513b058c8fd16b1d3560224aed09d4fc15d2b9)
(br 68
(k 5 8 0x132b50d5265425a821d6a4896d5b1b080a1d6a2b5728f0245434d41466a649eb7)
(br 138
(k 6 8 0x4749f0591b4fead1625696a46d8eff1625a88e9fd5a8706aa8436ab6361ab0909e8ca1aff5ba445095a2d4ad8d836ab42f90d7fa656ecd)
(br 54
(k 7 10 0x282ad0d12656e568ad1d286c6c495057482fa661ab793a445b9058d8ad929aa355d3092361aae93f50d5b825562fd3148d9d2b50b586ab662ff09f748e95092521ad51aae9232194f198d0c264b71b568e92b44c61a21aad74a656ecd)
(k 7 10 0x4c8ed5ba8466876dc52945d720c276ae52aad0769929556a14508a12656e56a443a4d512aad3f8354fea121268a74495093fab4998d88527466a656e16a993f4ad07f5cba48ca4a2661a13ecd2b5d31b2123f572434fd7f874a04d166adca323)))))
(br 141
(br 137
(br 86
(k 7 10 0x41c86b3ca0c54488af93cc13e53a1231522a92be497941496becf3f9dc4e844a2a86bbc712d8fe9523a495f23e4c913a64b3c751e248a1299278990b2868b11d662873f864c24f91099ac644951d78a2a86bbc710669232594b14b66d)
(k 7 11 0x214c19582852309182d146c1416e3264a7d435620fa27b158ed043ea1a435358ec9542d51221a2915088510d4c8c182a454ec50c927867a14648c548a654e19e9132542cd1f22e47d82a1a434993a87f073509d42d8b9509663ab5212264b5828425ab294760e49509344829aaa110d3a8593463ab5678a134449cfa305423896f251a292a0a4cb15f29d))
(br 127
(k 7 14 0x444cd18a3056b1d2b6b494160c146698a828429824ec144e92b4abf411305ada56cd0c156d2b3eb541d5fa6aa2aada08d50c10c19ad6d3e2352748c1612454245830568c6416b059e8a72d66a18a669ab19918fd988fd1294d539a1a570560ba4429322658a7e8d50a12b499a0bf64619a56cd4fd19a6296a56c745095a5ab542d63a99448b1048d25aaa129d0919ad1262b5212ad15a48a662aef)
(br 102
(br 57
(k 6 9 0xd550b249a90a1aaef4f8abbbe3a35485649ac22e68c745bb26627c8b529d9f430d128268ca475988a72d4d18a9f32b)
(k 7 13 0x10926a2dcad266129d15a2b4d68511d5694ea699e314c9266622b4a74893a34474b14ef5a96c428ad2d44c632f72d8b53444e95a0eaad5a96c50b1c97630958c9de19248a858e871174953e284da6885ca7ca10ca6a875262c942ab44de12679f29d279051a31d4d456d3415b293a8ad648ad12ab54ccc42b5decf3e4b611247505264c936a858f27))
(br 92
(k 7 12 0x2b441dd219e9f19ead84b546784dd3584c64e9468839e8cf4ec1421e2294a6a82a2e92bf44445acd4ea4d5113550e214ad0755ac4484b559e1aa42b3e0b0d0d5409fa1ab0929cb5868678e260a75a23f423612ad354285aa56ad5df1d)
(br 132
(k 7 9 0x1274e98e2d46a8e982d0ce69f0a18c89918274c153a3a50d6aa44465aa264d586b2414268ad60e132b577842932b53561b1d1de8688d8a9116a88a9aa4b16ec64348ec9486a4ad593892c9c86a4a9d21ad5488e926b190c936bbc435924a943369fd0ead)
(k 7 10 0x2858a4ec14d51d2778731829a9f29d92bf44e9aa2dc89829a24cc343a4ef7e9113a5aa86886ac4d53e64aad10219e5b2f9174949624aa129ce60dead494a715a93a65de2dcad20aa714e998684156e4cb149d6887f15afd15a495435a94f0d0a0a4ad5508a15a8f1434590b27f56bbd0f1d))))))
(br 149
(br 102
(k 7 12 0x13216a9f7495a5104ca85fa749aa569b4889194355a49daacf1aa4e8d55a8a72d8ad1e286a65294fcf913213daa56b3c574310a192ed3a463b554235474bb4d14e9322747f56cbc2759e3b4769a24b508e913e3a9e4929d2f75a87b9843e5eeb5092a23133f93a9956a3c1fd321fd5a4e87d112791153e4fa7307f5aab476a7496099869b4264f3153e4b6b7)
(br 92
(br 103
(k 6 10 0x13a850f75a90524a88ad444626ed096d14ea3c2363a4748d2760a2d468a75dac112788827622b58e89d868938e277a7498a822d495889fddaad05b3e9da127a1a0e4f16d6ad5)
(br 96
(k 7 11 0x92bb44751ab52227e855e02b58e87d2d5aa16b1d24a888d52d63b5f7698c889aa10131ad63a44c2835f28683dc4c616d6f1d11a5bc45da7523a1c45aa6a8d1136a8ea4d53ab776925354957eca44787750a32749a305)
(k 6 9 0x76adc13afd2b4a22149d5bc8c5a8c63aa0a89056c756a2b42555aed15a851da8ea74c643444d3aed0f211eb543447b453b1d3a87f2d4431aa5a83fad5da255257e9e42d4d18e8ed89a765307)))
(br 127
(k 7 12 0x232f70b17e8b5748b54c95b313e43be3a1e662264ad7c931132a163cbc448b531427622d17ca3c4492216d6a11244df2b51f25b3c89104c9a27497cb6b57b876be53ab70a78e8a78c8fd31441542c7978e931495184ed2d48eb4469162569f51e1d2b53b4d11fa6a9da7d1317698a8c9d20ea82bb5a2731d2414ed6896d6ec1)
(br 72
(k 7 9 0x46482ba492c3460a0a6aa8488ab462873275fa16192a760a6a8d12661ab718a0faa16a8b7868f918a82b05074e929434f121a9d19ed556c4c7e8851025461a993058a41c4e8c563b0449cfd3bcfad55083058b29434949329d252a08b6d55b84ca744c9f2f119e4cb555b1d)
(k 6 9 0x7916e6aac42c56eb50f73fab4639aa16a6aadd1931652c10ad7c83fca55f8391931582094c95dac125282be56e9d0c556860b15f297888a748e9f21f29d88b160e5b)))))
(br 53
(br 165
(k 7 12 0xc51aa568ad46856bfc56b358a29c9fb3491ae5fb0d02d6e309182b92522e4c5b8b353e21a8aa342c499a893a60bf4c5488b93fd5ae91fa14d2f4888d8488e9aa8d2222763a6abf5730102658b0d35439a75220be4750139a361307)
(k 7 11 0xad488b12e50a552022d4851425aa663a790ed428e966883c744cc056a2455b09122465fe494829fb1923293c7572c10da7c8b93fd820d193ae4f94782d63a92c260e9d16a244b99f8b53ca123fd823bc93ba45895a4e8ff60c66863f4ff0f22c4ad2d6124ec9d1e21c4655a5ac260e5b0cd0f2fd19ae9355423f4d558847c953a454416127fc648089d5cc7476a0a415d2355051431d8c91d80c9d82c7))
(br 137
(k 6 9 0x20e92ab47c892be55a3b4d511d2cab4e343262172ed2d5820e2c133ccd6a8f92c51e434609f3430fe8f56cd44c8445ff1d608992228ec1c88a3ac1538609f49a8c1949b55ac5)
(br 161
(k 6 10 0x13a5ac74242d58483894f114f46a96a3b4eab98ec1c424cd2e53e445254885cc455ae9025a463a2b49919295062a456e24532569b66248484c9462c75122631114e1d4b55cc760f0d)
(k 7 10 0x3fcad748b980d6c669625c94f56cbc19ae99a8e922a9fc35fa22ecd3fd8a531228e8909b484b0427cad66c55d2099688cd1395abfc9136cc4244c92b6131586adc888ad1226495ab784848adc6abf49ca62c50769d56e7eae63b07))))))))
(k 0 0 0x0))))))
(br 125
(br 81
(br 100
(br 102
(br 124
(k 6 9 0x13d4d51510212210d5265226262448953c3415231cd4ea08b63cd4e2ad1094365e838ff436224c488c363695)
(br 68
(k 7 11 0x2ac544ea372525446a4e7e89a94949503153f5ab170d58c885c864a27e4d50b4655f3924249d03251131c6e2282989d52a8c8ff49cf71b8a925236234758bd25fac71153564e7ea6a1d5154d44fd02d5269274ed319289cc55214c6261ec90a629f9dd4e2649124a93a373109b4cc852b0d)
(br 61
(k 7 9 0x46c22b278dcfc515154954246d2b211258aa322327125636bd02366b19091a48919ac94e2464246371511b494af090eb114ab1c24abd409324883197445a76319954226431a84912773124b214452b0d)
(k 7 9 0x4c45498e5ec6421281638715ec943a9024c64a53c34569324692222c869fc4c9dd42236a92f44793246d3f4891ac73888b116a910d49a84868e2992621bd42910a19ca4a8128c5454838c957a45d214a875136812561b07))))
(br 87
(k 7 11 0x3e48909393c53cfe1a4e52545450d162eed21a22450a35da3f5150ff8abe4378f6469013ac355a8b1424d4e223492a25da3e492a253a45444915459d427693c949a9c5127b21a1ee6a0eb131c62a8d56b1c10790a4f0d0eafdaa83dc34ada28912041c502195011c51a489ee6a49c8092293bf432a6c7e9c64a1fb0112292a02989c446ab62abd)
(br 77
(br 99
(k 6 9 0xfd21a80b54ed24abd0ed2f64a2f60219c8da12574a9ec2760235493a561a49dda7ea247697af90244eb0d235aa76892a62714057a11146c913d99c4264a8d95d2b15)
(k 7 12 0x509124abb476aa44552776be453927929aa5492724e84a7ed51f28d20e92892c9df29d3180a281264758ab548d2751641c92c547ca0e8ac252722a8b1318a83a9327f42e4f3f4ac34869fa2744292b099290724b0912584c56ae9388dbe48dc55160e32524a7c88146e2a954042064a538328eb2f496022172720248903154ac367ebd))
(k 7 12 0x12b2112780b548c89d23454a56422169593c34235aa31c8abe45092a8cc85da26291a0e8d2a42a95246c552786863bf42558ed50a14689f41cf94e82688d948573dc7f29cc67b4ac3486a4a1ee0215ca73e52abd849cc2129d18e8d6a80669190c7b8da4b1507b929f22367b8aa557a17a508bd92c9dfa092c9df2839129d2f41564e538449718a9548d89b541ec89939151ee92c9caa54a561a91))))
(br 79
(br 92
(br 68
(k 6 8 0x52dff112ba3f64e26b3b26aff1fe4ce6b274ec14a79fe272a0c144d672609d52593bb48c9fa4cc9fa67193f499bbcc24d4338552d9353fd4131d8c465de9a89186d364ed5)
(br 96
(k 5 8 0x1112d44abf41ec811d52a2427307190933939d53b0511e42cef49cb540bb43f52a255ded5)
(k 7 12 0x1230d3f47ea4abd0d643502d50816a885a9b2724a829c57a21a76a056a49c71568d527e10249c1486b564f5f1054957a3f5276a9db491115a97a7e9aa4853f829db333e88d82acd6674d1193f63e49911464ef3f66673236a6963535aa0e64a7ec9d2a7b129869fa829254cdda4348691992af434667059d8ed2430d07554c15ff07)))
(br 127
(k 7 11 0x13b490c1469dee917a4e982274bd17a4eb544e91ac199c044e8ef267355a8f95e9c47c90d3e60e454d541582950c176a0a2266a7c85ecd498ad4994cdde2f505808ad21a82a248dbe47ca1b074a9a420f0d4e860a34ef6a9015e8a4c14d5434bd4aa445e9aa1da82a2b211da8abe4e21ec93be52a1aa7b1196aa244ce72889338dc548dbe5de7d)
(br 132
(br 57
(k 6 10 0xb524e49cfd8f92748dee4147eaf4d5999269511a2033310d40880cec80c8d1a6b24d6a5250149492c1c92be53a5116a1f2b5414d54e9052764d20a714692911b153f4d51638f93b7b92699c152ac1)
(k 7 12 0x454893e43d8d5449113562b4f07c9c62a3de8618f15858639ab158ccec6aa4a31c4ab54f6414d5448254718aa0b1b495f32712527692c14953567eb190d2f49db5696428d524a808f6bd8a88d1829526a928f982a7492892b1cf6bd060a76024ab564e91))
(k 6 9 0x1c5820bac14ac1420a9560bf44958291a6a1332324af9868f982a74869fa9290d49501288951df257caf4524754a892c550d77891a7602d5))))
(br 128
(br 94
(br 124
(k 4 7 0xb5b6d2dff2d25a2bc9182c9c4da4f25)
(br 61
(k 7 12 0x2ca548aa269391327e7ea4b278698e2b4956aa447baae49dde0eb2f4967e24eef23e8ca2a92a621bc9ac2e4f3f6a898a132363a6c24446c34de2448d13248b1e463a41953638c9502af1053f4adb544dc95224cc938a0cd6675123293cfc8ca8309428d5534fd4cca6a7e571d52ab9)
(k 6 8 0x24eff1fe5cba493c348698e5cbf484c944d4b9998858489ac2c4da764ed507524a514d891bf55e434c73fcadb54388eaab0d5ada323f54d559452315)))
(br 106
(k 7 12 0x49cb924a1171345e621024acfe4e2a2859fb311724dcfc2467f27448a6933090993fa172791909156910999f9169b8ac34264abb193a454b193a43533274d9274cd722df4d18286c9c58e4e24667157fbbc4a93a6090d4c84ab04e627493bbc84892a6a9d4364f0b48891a747b2467e91549d2386a6536c7)
(br 70
(k 7 11 0x13af941441552415115361a2d5f24cdde3a4fd849cc8293f22e1a415a2454997788889993c3505455f29b29a88856bfd277c886a2ca97e8a93e62a24ef94fd1722e0a9107fa2e0a28a9522a818b8415159ca22810ca8aa2e1a22a7492345dfb3524711778918592564f0d09593c148ba4693c55f2af)
(k 7 13 0xb52741deb512afd131a59ee9fc35721de52e1a75579ff110b52b49d579fe4349110d2b492a74eaaf93be47f8c15c8408eaaf1279fae56a48489a4ef94ec1424a88a9a911f2af07ba6ae4829f24fe230d3f52a44448c142460ac115e7f8af93be53a2e448be55aab0858c793abc9b15e445370d3f52a21677c3412f7cbfc98a469fc461a9b5a860882c9df291081449277cabd3a99))))
(br 86
(br 94
(k 7 12 0x7ccc42123be2a7cc4e8229cff22e24f0b869277cc4e627d12a3c89aa2a8d2888b07b86a2a8d308f912a45c54e2af11e2466141d0ab9093b552510a4964f35246fd17293a264955e464ae24b272a4ef2ec34f612a92c360e15c38aac9286631cd591a766f29e3bd138689544d25282ef2e8d5919ee2a1de93c9492c55f291)
(br 70
(k 7 10 0x88a464d50d98982c7182ef0e2f904362b297790d0e2f918246e22ef7f86abbc153298ab1c1ee622862b0d11b8abe6267d1138690d6a88abfd521f21bd16652ac22e2ad577889b5477a263e4e31563a448d842e2b13869152230d4a915255f20fe9321a22a9cc44ca7b7781d6ba1d6721d62a670e27c88aa55826f26a5343ac2dde1f315389ed8eaf)
(br 106
(k 6 9 0x8aa22cd254112cd2462644c9114e89b3516172669227b4ac346684452acd02ba5616913db1c49c93aad1223699c4c4669aff267273d84cd1649bfc24d42cd0a2964f655a462aef)
(k 7 10 0x2bc24eed5ca548995e5c8af3fd138884aabcb976c34455fe5c95e3fc308279d6721d62aaf888ff2665464eb90c2af76bbc9a9de2531b8983366a71038d5636ef7f84ac34868929c52aaf93be45c8cd1354351260c4c66a1a77bfe2249c95768938ef8aa444892d555151fe93a273538b35f2ab))))
(br 72
(br 94
(br 61
(k 7 12 0x113136d108131e323bd138690d6a89b21aa2bbc26d8f19929f423a9a7e92324f41928ea53d3b44c9b2ba549f98e3f5de31d36b912724ab97e93f828d1237194c439c962a71119639aa5c86a86b86bbc2aa544958e7114d4fe1a4fdfab9378839473dd0b9fc3492c55035512748d358684dc55a28984d62ad118e2bc64e21fa4d136839aa335fa574a89b1c48cbf4c720a7ec5d7363)
(k 7 12 0x494fd46449cd6858464ef3e9726fa3c343bdaa2c65d48c91bf6323bc85c4e1a2ada20ef37c8c858ef378ab38d1e4a354fd5348c9aa28f0b4664a7d28c5458d027f82061b3b26cff2b8434a6ae2b1bfe333b1fb2337c1c868ef68849e0a49e2ad13891f15d2a3bc3792a7792738d1e4af9))
(br 106
(k 7 12 0x44c335d242d72811fa952e29187d2e4f6123456270b3b8456171345815c8e4d9ed2b0d10b9387b2053657505060d2617152848922a456170d8987b096a22cd3dc2d2ac71551832d88931445177e885927a39ed3f2524cc8e1a4341bc7b3ea4ac113f858abb1a845168e1bec60df0b0434a3394c4fa3a9ec93b8b362aef)
(br 102
(k 7 11 0x27e28c35151fa2acc74645598ee98aa341f4e915663a82d18aa1a9927e1724aa4a7b4558e4b53f1332341e1a15263c64b943673110b99f9194945c8ab8cd8e2e42d078689fc6c891264cc5446c1da2232712e52523268c558f0506393249d14959888ba27454d41559ac6ce3051de49c9b3be37156884cbbe1af9)
(k 7 12 0x889f211a4cc8c94a230724a4d8264af9ca4cab778a728e7794f4546be53b0d11211d4915c68cb50d3d9071278bb0449e1a1332792be53a2267c91386a2ca909ca862a4e50d7c8e914238c6582c70f9938a2b0626d146c14275de10593aa40bb273da555613aef1d2a913b0d4c853c34a90f68a91560bbd1afd))))
(br 58
(br 156
(br 92
(k 5 6 0x33493bb483c34869daef060a04a976aac42e2e0f70d24660a05ded5)
(br 102
(k 6 10 0x3541c6424858e77bb5111de44827a34e2f922e778ab54c6490902638ab548ff27481234d577ba490935354f940911454204894c93af989845502d528e49be5df0d)
(br 87
(k 5 7 0xf92d492bb44ec344950d5aa2c3e53a2648121a44a4d6aef1de1f47107fd160aa146892be53ac7)
(br 77
(k 6 9 0xa122c2849da4bbc4c48ad1542c70ed7c8fd3b5de3f4ed6392544c7ca267f8ed98bbe1a99040a64a2a62a16383fd23318b2a1204165420f70d4ccc5ded5)
(k 7 9 0x9986a74414f949ad410315778992171586b548388d7c898a3552131509828d638c11aa1ee1aa11aa868c176a25de3b4a91d2c73e46a91976bbc9889977c34d2414ed1aa3551589c34f910546915435aac70f95a88ab05da434205424c8a6d2583156abbcfaff)))))
(br 102
(k 7 11 0x10d132839aa74c543bca2a6a8aaf6324d4899def940d84829f2246bd3be3248d0786d448286a97b230bd919133f8ca2a7cd049f98e7c87ca0e5ccb61b110ab2e66a4445caf67e4fd4927e749ab154458e4646387d264896ac55de7c8bd3e44c8a2d512a5cc461b31)
(br 92
(k 6 7 0x27e49ddeed1074092777893cfd3155c344091944493c35ded52829889fc1dda1ed078c9514c61abd)
(br 77
(k 7 10 0x1c477ad4435153f5de3f51563a843f4ed638fd1fe98c55de22aed7c91124e409de4946763a8463a264a9113f4853b5df3186a644c52a459234545092b3163848dfb310818c93186c9c1654240c55ded520e22a45527929c6c248cf9a89255248ac4e822a4a5952fd27e436932712a38c5662bd)
(k 7 10 0x8d98315085b562ac71457681ed82d58abbc2764a8d9258abe449df2252a18a8f708b6ac56630d1f2235525e8c121b454c52a28489182956391944488be476b0499cc498a222358315779191aa5e885bbd3576cc49888941e224c64f0d348183498ab1c183498abe49891196a4f0d24e44476b065a355118abbcfaff)))))
(br 106
(k 7 12 0x33542335328b10b1633fa173f669728114d1fea6b05121f5424c4c11360a231c550d7fa8452542cd4688accc455ff5f408fd45442d9a7fc3532ef13a435322658214960a3469086a66163051a2848aa65de7d7f898a841db3186a6536216812349d07ed24fa86a659ac7)
(br 70
(k 7 11 0x1f3051a2638919f29d0c6b522a9977a6c41d155490d7c882a2b213e50d4591506960c158e3e460bb515133af932b577bfc1c67e205de3b4a49f250c54306270563abc26a416434954931262717c85a9c47cc4da23e50522638c558e2167ea333512385bb489be428f0b099a3c8d8e48dfe4fd5f8dc55decd)
(k 6 11 0x810af1a2cd7ca74204c7579fe4143ebfc8298e435a2af4e8869deaf1529b5a8ef3450d3e43bcc73e848ddf1b3fd0d2ac5463a4a22483a861b05050bfe427c88986ad59a99)))))))))
(br 73
(br 87
(br 86
(br 124
(k 6 8 0x629b4628714ad2c4251b7798a4f0e2848c54d636cd08f46e6a55c38c6ddf1521a8d93545480a1ac52372518280ad4da404c11c52b27)
(k 7 10 0x1151fa8a99b1b111244859864a4c485a6b158989922ac980c3442d19309110c2a5a2b313a87ea1286a02993686f1d4ff11183c34a091588c6d124448aca47ea228ac5d829523624efd2c9094d5122525326a84c6cda49c3aa4a612f2648ff2e480c369a4f192cd3d82c9f4751c46d0b20b3337f891869ec48a821649588c6e2aef))
(br 100
(k 6 10 0x38bbc4ca74478ef1275151540c35321f27d60bb447892a04ef0ef4bd130d4cb3489a8a94a1a3f4e2c5)
(br 128
(k 6 11 0x3042e4ff60a541d61a46846c451e7487ca358222297c3532b5091469d21fe6d23582c513249d1e9d1de1d48d2652afd)
(br 72
(k 6 10 0x22c60973050d13e4e21de7cc950d345329d0ef344e21119189293c454fb174167286a04f60fa8134582c5)
(br 149
(k 7 11 0x13188a551507b868e93062a12a8f24ec17cad41ee2222aef74982c509d22ab1779114a52afd1251030d3453a3449a9f2a2c94ef5a888bbcc11c58a3f4278f925a3c991057fa623f68ac14a8d112b0514b55e0e3dc3572454f922a8289586a64344e20f6d15c92b111de4d5114abf59a75)
(k 6 8 0x224c50b94782fc3532314ed60a04434cd182c5898cd38a2c4358a7e90d4cbbc3be2a44cb986899304ef182b97688f2659ad1))))))
(br 123
(br 102
(k 6 10 0xfd464255565c8a1274ab20522142fd6483d8cf4ac455b17262354998593a26485b552203dcc616d522667c455a354a708b8992aad64c34889115a922d1)
(br 92
(k 7 10 0x40460c1495bb423695a159f0d0d530656304fd356022147f56a5445d114643062efdbb8af8d53b692c19385f26d272d86ac8ccf1274e91a6a9da415177eb04e69f1336790a10b058d889a2282bb582d1)
(k 7 11 0x6acac5ab445a90d10dafc6daa9f095869a21058db449595905356021aab54f84ea0a415aa9f3444c95a04ccc5625f405ab0d48c9c569aa76901244116916ab244590b22d22ad15a64936cf86c4c2149523c9d7e95a4946333daa404a1c1642183056888092afd4942469a64b545694733cc96ac4e1b09)))
(br 69
(br 102
(k 7 8 0xab1fa1570d6aa443f4d550b24559111def93261a10f0d6aab489a22558fd354d14886aa85921fe6abbd5b3312a3e6265a89a9c46aa843890d6aa9d221c4d510d425faa16486abbc64c34f91aa21d921c4c57ca9d5b1b)
(k 7 12 0x20ad13e44cc35224546a9330d6488ac344d62af956c6c274d52b60e4344c90ead0c98690afd3564609d3f4d583a7c7e9ab011aac92b6661fa469de389cc829aa1aa389cd3a9121a7c91543ab43bdfa568ad2661ac98dc246095a3be5e1aaa12d4455dead3d8ed41476a2b0b838455deb512b2763209560cac839832120e6090ad146c1482a329a911455ded51f2222d529a27a66afaaf1577ab636ff))
(br 63
(br 147
(br 86
(k 5 7 0x19a6d0c15c886b24d566a542e4f6096b11aa7d334daef22a9289d8991b439221c59af9)
(k 7 12 0x1f22560b1b11b255fa1ee1a284c182ae4304b53e8f9132d12546892b2b1425abbd361aab56683bdd2435ab2312a7b1dac15c9d462972264d52e477868997c84e962fd1fa86a2ad51aa99315de3a482b05a2910998684ca6d6a5590d3f5055c83dcfcef6ac044d99a3bdfa2130d4c8956091b236ef6a88f30477bf446c6d77b5562c9))
(k 7 9 0xd1050965aa1656aef254a490d408752b52a415a23f4869fa56a54d198ae42789d3b89d7c9a2778ef568f921a953bd930907d82a2a7c8f94561a3e486b44869f2ef9c9153444ebe4455aaef4891521a8abbc51e4a12339869358abe55b13))
(br 141
(br 100
(k 5 8 0x958a8ef7ea1b271f277a1b132427ca1a77c2425542cd)
(br 79
(k 7 12 0x1aa86d7c445aa13a712349b82a1a26b5f7e90d3f426afd436bed598ae4af90d3e47ea1b2326e8f090ef5a8ef6a9153e4c107b306227cd358a455070e23451a4858ac182bfc8a89d7ca0a41494a0ac10e315af85a9296acc482a928bb0492a1a8298af9a190d3f4d531486dfc7cd1e4727)
(k 7 11 0x41cc13e43e56b310f9629aa20e0db19315829582bfc434fd83982938d598ae4429821de9b5a8455056892a77bfc60c4d421aa60a5486a0ad121a435aaef5c9d42161a1c5f218ac10e2ab20ab9688cd19a509ec19f357ea2a889f27119a850cf6689b5c94255b55de91)))
(k 7 10 0xb525498a2a9f101369095abe43be124ebf4508855898a544589a32d4256a4eba445484cd53e29b5113f0986855c3498a472f1edded51aa8a8b92560a3245ca03051da2e4769ed4382a7e4220a76ae62e14247c14899055cbb5a241489a4aed29292a02b5315f2c1))))))
(br 85
(br 137
(br 86
(k 7 11 0xf9048c5476b05de4d4ed7c88aa1a436229abbc9abe6367f0778697af70f99c8af9fe9ac6e2a22e77a6a86984869f3390f93bc1c68f358dc55223e59a8b0455824d5157c9fd2221a9ab5422daa9ac544d516f96690d2243148dcd64ef92ae8dc550ec7)
(br 128
(k 5 7 0xc782b04304c599c44939272f50d26267cd5ee22a6726a93dad8ed5)
(br 72
(k 6 11 0x60b444ebe516183278b8689194eb058f0504150b1b4452a4ec34829f222cc788b340e28b1de63a1636bd2368b8869fc2bf358aa231b7793522aef435164d4a3c351122488b041c51ba3c558ed5)
(k 7 10 0x1aa60c9c19b358886acc61af709d3360a3361b1b1aa6090d2f4a09a2cd8dc547c8c760860c153a22b354144299f11132f9668137114cbe4c162821aa198982c76a8c12e486a74265f260b1477911638c722e1ad5054b3cf9889aa22ad14cb34eb39))))
(br 153
(br 57
(br 96
(k 6 9 0x18aff1aa46ae45ca024e8ff629db21142749aa44446bfd8a1fe8d76b1c256ff4250110288ae60a13a46bfcb976846bfd8ad1)
(br 138
(k 7 9 0x66cd4ed3f46397ad52be344c525501a7c445498a3b5d209180af5aa6708d1aaa1254ce284889ff3112acd3a8cd11166ba44d4e25eb544597afd48d5c988d12f6122544a9d440a22284e9344959aa459a13e42cd5ff1b)
(k 7 11 0x173353fd010b94f98e6888dae52b0519a6a880cd57b09172315092e43fe56cd4ac442f5d27688d3b4fd316228907fba57a0babd7e895c644a909465015e975aa254e9355da0fd33656952a45c92ad188cc43f4d54f9a21fa76aa4911fa6aa7d722459acf)))
(br 87
(k 7 10 0x1051d2c7274bd0bd8a8e93f474c566a415fe274c511e2a5252e4f6cd88cac334ea18a7688f66c555219c6698a7b6381d622cd0c13abb5a33907ecd5115493a22c8d6288f3fd7b0111a7e8fd5e829f358aaa476b4462b1e7226a8d11ac52f60253)
(br 99
(k 7 9 0x1358aab44150174888a033526b15568c50c560c14d2ff0ad4386a95a7b93860c1456c55fe3544d64e7fab47faf4a69110509598c442a5d24ac54ea4448dc544960a8c8d53a62a889ed224246aa6b1524a4ac455acd)
(k 7 13 0x21c43ae4829358abfc17b2b0f73593833a7cbd08f19dfaa95c8bd66bdc429012b46897a918a9013a42a51234583053b48895a2f523157f8e9355110d146d191a315a488abfc87388fd4452a75115414ba3f4e9465251a274c566a7fa223f492c15191027f826ce66b15444a6912b59a8b))))
(br 57
(br 177
(br 141
(br 127
(k 4 5 0x4144a9df153a482846a7d8ac1)
(br 64
(k 3 5 0xcf067b362ae918ac1)
(br 46
(k 6 10 0xd58689f7e8cf3060ab9292868cf9ac24434d19c91595b342f572212fd4a9091a30567884b5505608acd2477c242a4bd344e253b362a21a8ad640ca8d255fa668fd435aa5ecd66291)
(k 7 10 0xbd3892a9111a5eba462b04959de86b5421266d262a4550568a1b4705ecc4cf3888d2f4cd74867ae44fc242462a67b35aa2e495123153e413eb97e97a27cb91fa8aa45ab311474fc244288b4acce214ea1c4952144c52a86a2ad548b347335))))
(k 7 13 0xed26b0d4545c99b1747c5c9422452a449552128fcd6622bc918ac9c3451a5e8c5448cd2f46695e8bbb66267a2ae91271ee9390949cffb68ff2be02345728d8282e62e4164e8d7e895a3431e5a8aa4eff628ff22eb976b0421b3166a1226b3147c4d53166c5dee21a24509639df4722a1fcf786d6409548bde1a84a2b350b186a2a5cbb64ed5))
(k 7 12 0x1174acc12222bcc12decd908cd223317ea12c7109a390d42662213473b451d2d86a13316a863c64489730520a6ac2583270c15799a84895cd5119895918347938cd2f44a97a77a15310d182b04f97fc6c9c8769aa7ecc48ab358e1ab3133c3b4fd5cb05ee304af0519a9028884da46b224481679f2cd1fa6a8e90bd2c4e2aabf4454cd95b566a26afd334af2e84abf4d50e25c92acd88cc63753))
(k 7 11 0x2a485076b54fdb1ae45698e3f4cf7bb3486912275219c8b23a95a3f4d52b4ed5c9091f3273347cbfe362649521c49e622153e1ab319ca6c19d322555acd093c955a5e893c351124f096a90d44488be59a9118a8689f4e5274d92712119ec7391254cab59a636390d2547eaf4244f6444264eaed988c560ce55f43))))
(br 77
(br 137
(br 106
(k 6 8 0x19c7b98ca39158da2c7b916bd28e2c7313b458923153f93927222d930d33c0ff5348c5636ef2022370d9888726ac920264a2c19c7fa9c6e2ac7)
(k 7 11 0x3e4c71ee48af44598ec915222a48992bd459153247c9478aaf58e18f1513577b3c48af4c942c6c5899233486be4cf8d88696263152cf7b88d63c4422a43457b35f27532636404c646c64abdde19b39244c911186bdc3e68e489924343a92264c54334ea48be6a71b458c9202bd222cd21a314cd88c8c6297a66be41d68e2f59251ca3993538dc558e99))
(br 145
(br 141
(br 100
(k 6 7 0x4cb1463b544a93249dab0d1523be4e27cc784bf42151610cce3bd2518a8539af45787317a4cabdde1d485354994584c8ce2bd1d8ecd)
(k 7 10 0x3f8b963c9c22a86d2519b183e4e37117361a2b34444f9668f92a488a2acd4c8c76a88aad4c51454c5ded51164544cbe69277972cd3ace42f4e219b0d6a8c5494714c8b9354992f58e3347e9aa35439af4e24ed541fe4f6377a447b86ac654545849d6a459ac6ab3c49dfaf7298fd28e629aa4d5fb290fd314d5b79273468f4d0b97e8b96ab3c4c6de939271a309a3af4e69f))
(br 99
(k 7 12 0x3b50d4542862a3261acd17a66c24768952e59a628b9428cd4cc4462899668ef25aa2ae5da4057ae91425c98a0cea10712851133ae51a24a86a84a919a2a50d989d49f0a94ac05321ec4c9413db34b92af3119a989d49286d5ca7c3d90a214a0a6a969ee4e0e695848a921439a5663015e90d0a1a28bd84c94449324293a84c0592fd2624552238909255198090d0cf1507f98c0542d5)
(br 123
(k 6 9 0x4243b44cb35a3111524f98a27cb9768d16692546509173015eba4589322c5352e53e274b95492b24a8cca49d0e2244ce18d0ab95ebf44253e4244953584c057ad5)
(k 7 10 0x45464a14d50e92650217ae94e8a76ab342030d4c9aa3a49905928a52524589b4ea4cb55de3a4d51632757a2f5d21fc4089d5ed243a96a4e9b5aaef18a4545ec25d22726b6aa7ce72719219a5e9c60e16f338f6ef0eab119a458668efa29d552c90e6274b914c733892b0d25cc0493a44f6bd7e85492a5e99466a04ff1221fb1549e0210232af48b64c3532af))))
(br 57
(br 169
(k 7 15 0x41dfac923e2e62217a7e9ab19446627c82f59b2b11a4f8bd47c7e2ac70bd324a22060e7c99e22a7ca344d4814644ad05455662a7caf483a2a7cb241bc8148992cf6682a49527e0b073e4469924153e4d53d5ec55fe1f21b5de5c8fd3552a67a347e9aab122a379fe2e4a795af4af8ff17b1f36a0e67a7c435aa33d9a5eb26631b)
(br 177
(k 7 11 0x98bb4c926a64c351519231cf62f4ed988638ac9c23c7b9a8a4c9d7a262bd1425ca7cc776c7c334bd9a8cf8284fca62a40927093af66319455dae91ee4c4c78f91913e63c24284f70d17a8ca1227c3f9ef350b97b98f2986cc447d3e77c564ed50c995c1c21a7e91f5ecc66a829f24c49ab3cf94f89535453af4813247c898a9a67cd5aa31502648c95ea7cf71b)
(k 7 13 0x3e5391f2c93dc3d8d54147e9ab0d9389397266d1ca712ad52f44a97ac98d84357a58bb476cc5ef2b1fa889aa2443de332b5e8889ab313e592c7262849094c4a733e363145e9096a9db491094368f310ed92be64e0a3c35116a9db3133dee9f)))
(br 49
(k 7 10 0xd519c214a980cbc54a724fc1c869aa9c992cd1522a4ea23c9f224b6425312630d2525ca1b59086b357b351722e662ed444cef70cd448ed3545ea7e8fbf6627c827d0119ac945a844ed2d4fce280aa62a0d5494b986a22751aa7fa224c52776a7c49dfa6a8a192b2686c7)
(k 6 10 0x88ae5a254902354811eebd15e7b48cfc4fccf1357e9115a9da6acc5ee9f122244854f9924a46290b5e9ab3519b119f888bf47e99a993b43ab5442d3ea3af43564e12b0d8db2662314cd2f5f2c7)))))
(br 137
(br 86
(br 141
(k 6 8 0x10e628c54657b15222608ff8abbc5ea62122bd15f51ca27b8acd42362254e6a51e2b0d091a3862d1e724e4a8cc61a504a3b164a11a514a47f8a9a9a1e6af9)
(k 7 10 0x111434992f486c24325351de649f2ff9c8ff436af1508cd5c4cb36120bd12299a3c941fd321229933848c2c58cd51f391397c90e64d5e2ac7222304949fe55c7b6ac55de122bd0c71628f9cc566b331922730d4d5aa45d354346aaf466a651231c9d354889924e9ab579188f0cd9ab543561664c34f6f7))
(br 100
(k 7 12 0x4250d04ea44cd508bd3355e18ecd19aaf4cc940fb3d29caf1ef0d2758a133231ecf966c444c59a3bd358690d334bd7c8cd15253af62b1b12524b21455dac1182212869b4c14a83e99a7bbb4216cd7bc344d59a86c55420f6f746d4ed5)
(k 7 10 0x8298220ac710b98c35aaa1222a90b50f946a1aa1438c52d486a0aa166a644359a5887d3353a444315f31b5484356aaf0f96290d3455ecd2220e2cd4caa47c87d60a76727515e266a9274af20a3de1a9988857a35821cc8aa1dab010c543552152454e251e4abd4789d24a8aaf4cd3153210122ea13451b051054451ac56088bb14ef07e8d21c3bd0b4aac43348d8a8859ec8786a85aa91)))
(br 102
(br 145
(br 86
(k 6 10 0x21677bfc77a4a9d0c57c90d928f9778859fb414452ac721a7f98e3fc86bbc88a54ea24a4ab1cff1df0d4c8ff43421b1c28a750ec90ef14e7bc5c3dd339a9de4fd338ccecf6254ea3bc77c3532d5)
(k 7 10 0x4e9fe63a344c51153942d52723a4fd3dc3a59e4cce5521eed52644c949265ab395099c448e21a286a655e4e8ed44486bf445692779112f4e2e912a99549d48891a5e9321fa86b55421fe8d3554e910bd435113d84a9edaa434993f5521ec7eaa444a655e0c7928ef86a648aa1ad50c729e7a9289986bf542c9))
(br 153
(br 100
(k 6 9 0x1251ab190d58c88927e7b152cf8dbf43bc6ac652115e39c94f62859f0909556895548ff3554e1454aaa59f11088a55522367f9ecd55391b3f492b5542236a90959ab1d5b15)
(k 7 10 0x889054551950b5435542810af3fcf63fcc68d0ef8aa221a299579053b482a644c636fd0733fdda2066ae927295c4552750fd4151a4941eddf156a94e26afd1195ec5423dfa204ff838389ccff8dc149f87129c9595c45529118e455fe4ac4ab1e222168cb1c3fc7f90f358abbdaaad))
(k 7 11 0x1ee2a4a49053889acee4aa19c99c3fce24e92a1fe71549d449492bf54253b2431c873fd3218f1564ab411aa10cf7baa4ce1d2a9254ea22a8d12a2f4e2a929d2222b1122ad511550bf429e2a7c8a7988989faa967c6d922bc14271254454f954af63e21cbd538a70ea3a522a96782f4f6a7152cf64c6ec673)))
(br 132
(br 145
(k 7 10 0xfd15ead3544355a5e864c344ab1dfa4345393e42d5b5d6a9845a97a4644e93f356a89519280cd457c35fa731255e9aa2ab357ea1a434d5808fd2f59256a14405aa2b5d2192ad15abd356321aabd15ac71fe5eb461715)
(k 7 13 0x11f0fd4d4f64c5354886aa9d931b1013257a569297e9aa26a859fabd354929aa778af9aab4c2203351213bd3e1faef649f4aa8bd568ff356023f4d52f59287428d52f46ac045a97a3f4d598925464d167a0e1deb5354fd60a7c33dde6a97ac93986a883a366aa7cad5e9931915a4957a3a51168c2c1a2bd3da2274880a7daa234bd17aaf0868756cd42648d9feb156bbe2b33))
(br 127
(br 153
(br 138
(k 7 12 0x236bd10160c845257a88807528db5dad12f60e56aa4286423b5a241d2a0ea2449f5ec1cd5a4c2c4a91a3457a07b46c0622284508915ec05aa5642189f3d9c4a710f3d17a5786711b5743c055b3504fbb5820993b4f7390c7571622c67b1b5684fcc44f922a108d50c0480ab5aaef)
(k 6 11 0x569356ac444d49aba57a26b116ac04214e990bb429c1cd399585940642a12442369f6892180b0468c1d1a095db5a22253911a590e24a8fa751123ea7c91a4c1d5305))
(k 7 12 0x60c7c8aa0a08caa43aa551b0526ad53dc6c8ca16449f2608c91d241582c790828438ab616c78a8f911b153544a89f3895212b073051b052622a46892b3509f3892a53c6453cc62a7caf637530c121a40616ad9688cd5cabb062a1ab39057ab5826a89aab6af15638bd354f909eb54ad7782466aad14ebd8cc563723))
(br 145
(k 7 14 0x21a22a8cce58ead1198ab05071fa39854bf6362b44cc8456c6c406aefd868fd17a56984769fb3963cc41fa993a860b148a9524cbf4bd48813194aa5fa3be228aa1a1faa9435320c30d5e9949c9578ab1d5a1824cbb4bd21a5e87b7eb143f51145488c34ca4e51563ab59345)
(k 7 11 0x4050d5a9da5e876a644798e32af55a3b46391e8d97a4a492a72abb1d5b1564cc4769113b50d4555a2227b26448b049a9da31e22ad468910ed83a2aad5e88ca227b3e4c117a6288f56c5593451da4d5114893544602222991358aaf55a314ed3f50d15a62c5592530953aa0223cc10a74ce2a60bf59273))))))))))
(br 85
(br 137
(br 124
(br 86
(k 7 11 0x3b51b3f9154e484c351624f2545492a72c511545a13353fd1163a1c42495868506368b24f099a90931c47e6a24d0d7788b5bc6ca596ef70c74c893254c7298c74ac8b2792884c6c84a8cc70937791b9a96e8b8aa4413327869273dd0d4a8b7aaa2a132c722d8a1c4a71223887128a2e6acd)
(br 98
(k 7 9 0x2a48b334578cd45a3457830abe4a222cd45a3c0fea734636274cd495ee3dc9d45adc152f721a468a94563ac74d8338ab3911f45c6c9c91d88bdc24cff23b1141b1d9a9910115e39d147b9179c9a51a26b0118f394e8af3dc11a7350b1e3ac1)
(br 102
(k 6 9 0xe335aac6d1105ba2c4ea9e720ca53a749588888cad330d18e8aa4e519275b9278884d6628f9cc515514cc3636274910a1d150d3a8b78aa6672d1)
(k 7 12 0xb73050916e404d160933272128691d68c6c4955e518d18d8245ee4955e45a3ca31364055e9986a542dc99496364948fa664e1a3111e32512268ce41cc9598c4ad3939c6d4e4753940446d4b4e4ca9145adc344a5a7293995229986a74495ee24af795888abc92bde3aed116768494e2913fced5188b3dc24af7449093451a4e9cc9b1a223f1b49cf792a456ebd))))
(br 96
(br 118
(k 5 7 0xe6a115e890f78e95b17050c54835783fab64eef15e7f9274ae0ad1)
(br 130
(k 7 9 0x814698aaf0af8c98a26b014649cb15173317262c9c2363226693a76022175d24e49d229d091ae8752466a8d5088b15d459398ba34475394388b234e6a12658ac721299a369393346d278f88e9cc4cce693a454218e8714231d1a732bd8ad1)
(k 6 11 0x3dc2168b8abfd8e10950c55dead1ee3bc39a2ac77f846abc0c33549d1ad123a2749988b1e02c521215d888a12748d2466b3308d57c844c9224e90b4744ecd542284992758ac780848c55ded5)))
(br 103
(k 6 11 0x769526890d778ed1ded539c9c0a13452782c5cef488285530566a8c2b61a14f0d3460b1b1116684ae4a88bb52a3b5521117690a1fd5a215aab909aa064a47532254a16a89988b361af7)
(br 138
(br 141
(k 6 10 0x3c45e95b091095e92b11f354a854b34bd0914257a8f8c8336672b0dac7508c73c49a98f41628a1132c568c1429c254a1668ad5ea2e6a264284c599cd58e2b445a9dde23ac5132cd11648af5a2ff)
(br 106
(k 6 9 0x142ed4042968b80c344498a7884cd228b21248abe02bd15e1325894750abc579169186bbc55d47869e228450932c58284cabc13397a866a62a2e0240612c7)
(k 7 12 0x49c2452a0e2af0e2915e90d66a8c959a26292b668949d4914061a99101459461fe8b4258ead0993454619a994b58e099a456ebd31417a91808bd11e63cd4ef1de85c35fead11e5098a26aa126b0d345fecd458264d1668488e28b3457aa357ce4146bd2b5de19cad22ca32aaaf0264eb4757c35db25)))
(br 152
(br 118
(k 7 11 0x10942c3a8be44d855749511077aab2509968c44d52b4ff271174259a0ea955c90915ab1a5a84ae512a302661a75a3a3a34495888308ea36a550d07550a5a93bbdaaaf21a2b44da54f622eae43622254514b095b4ba39170d45e4af7)
(br 106
(k 7 10 0x57891968af9388ea9e370d0c799a2ef113363862a16c718a5ba7288ccd1626a8b31c9aaf4435269a9b55e2349ac5ca5af456b1c51e4ea5c36130108d1b6424052145d354452a2143990a771228b05bd5d472f248a174b459ec468953194708b85ce51b55d626d8693513262a169a9b58ef7)
(k 7 12 0x46d2924ab11fe80a6480a4e8d9ef1108ebc488bde2e3c52563909216c749cff3c408b85c95224446d5cbde1aad1fe24b1d7b9e280896aa4af31c99a2c3455e3449963bfc346364595eef12a45d5263bde22c52522dc2661a758e8a0c6c8d22e63a12868932de3a99085a2e1a2b62f117bb345196e28cb7849fe1220e29145adc7fa1aad78884c9c45ce602bd)))
(k 6 11 0x11118f1d25e23ca1a4a9aab612bd1ee78b144d61208b9fdeebd22c99a4e84b1e021de63a45e2d517a68884af462b46362226a8bd5b89d2f636914582a62e68a4547051161d4ad5183ac455eed))))))
(br 133
(br 81
(br 87
(k 7 10 0x1de8d0ca5c942d509968a1acd0712051a345251ac9a9c522bd0fd22f0d4a8206026b21268a0d3a1a29d254779d5da890ed334950e24a922bd8c8d5102cd345d208376d3e1a076c7542d512a92af5df151421067688345ba482c04ef46880b1c88a0276bbdaac1)
(br 102
(k 6 10 0x92ba42e4959f9ff190d12e4fd9fc342aa554c92a5084a942ed3fe3224b4f74a1b152224d447d4f9aa05d212b631322548192c9e1acf)
(br 92
(k 6 10 0x24f090ef6a886c9d7a610f15eb4449d0649d2aed0957e9115688bc34ef6a8409e3170eaa934493a7f0d07596bbdda891aa24f353bd5ac1)
(k 7 13 0x8695a8910d5697b3130422e68ba50d418d545e0277888bbcf117a54bdc68a0333a785484ea062ee91130d20ad10b7a6a4b019d86aa773f1053f480b567e610bd356022f5df4b0812562e5e9de8517a748bd77c561224b0515a5e93241463b55122a4d16786ab1cd160c04929a21064ac5d253469b0d9390d21a5ecc4c117a58c832661a52d1b77c55fe91))))
(br 73
(br 96
(k 5 8 0x2bcc50c58e8af76ba423a56c6dd280a2c415223fc9180b1c5c93a2bc49ceab976882abd8ad1)
(k 7 11 0x7e9aa9121acd1093358e57d0c86c6c77a1ab70cd688ef346361df1b578cd2443552256c6d16334f71aac70d157a3c3f4d5578fd21ad563d0c45adc689de474ad1a29186c6cdb311fe848e92655e1a2af4788b5b90d4c4ff15e8308b6a8af22d8b1d244ad8da2412ad15783bd0d48a2d6e15ee919ad119b0d12208d57b163a56bbe3715))
(br 65
(br 87
(k 7 12 0x314bd17ad12628a9a30d18a5e9db2503aaa4cd08968b14f71108aa2e1afd1de768ed0958cd0cc51db0d9f84d57a8d17a91236184da9598848c362ad511b153334685e9daa92445e99a26a989862e849da8d3d8ed2668da744591d68b1458d331868618636bd448c53347689dc5d098da362ae918a76882ba4c545845b14ed779a2c1)
(br 123
(k 6 8 0x11d1dab93fc9b12a2dd52cd102548d53b57266848a25fe1daa94dba445a3646d126788d9dab929e4cb36a62e44899a7fa645cbb6c70d)
(k 7 9 0x669fe2f6131919a5eba498a2b0d24e4353621a9b669fed1084add7a264ed8685e9da8f08d7688d2457a4c50d66adda2212bd13284bbc2dd7ad121268ae417b09265de68a6e367f0bd9990d21a67212b71aa989d23fd1f3321298878cd48ac26767fc6d224c4869d21b56f3f131456767fc6d9a8b)))
(br 153
(br 128
(k 6 8 0x13529a4421dfa3a57a6ac245ebfc93882b04d518b11438c57fb1c17a6a98b2b3d94f0872b18a6a97b313051eaf)
(k 7 11 0x414ed2dc76c4457a4e66819c18cea8f9ca3aaf76c947693524a6abb5118e892a870528692a231d4897246cb71aa8889f76b1cf7668c11aa2358305115479aaed57c647f8bd172a97b85c9ec66b4444af450c5ccad1a30446c551e635784d4ed4463a7f89b9d4ad668fd354ad26e92b35225306a9655e66cad16e9))
(k 7 11 0x22276cc4689823b5eeb91161c495494cecd03b61a68c54c13a92526260b449cbb4ceaf098a7d367f90d1fa1d49576a97311328484cc75db3f0d14c876bbd1ac15788ebbd0d424d111aaf0ff86a126886ac650d4c5da3b64a9b0ad8ca1a98a4acd1da4449b222918e89184898c344893268bc4ed66886a649121a76a12ad1de4b6968dcc47698ac17f94d8f43)))))
(br 127
(br 104
(k 7 11 0x1b439c7d2ba685487b39d345b4e6c146c1460919a6898ba4c73bd06098a8a8d609cd3e126418ce69106af29a7c8a2a349d609ce561d277b1c44883959deaf2623e4c1958e9779ce3ac51f28a839906915b90574af42568612b1126705958bd12239c7e2a2aa62c753547df2cd)
(br 119
(k 6 11 0x126ad1462b5269909d0a1c44f94fa568eb14bd39a9c2860e731aaa4425485a1a7c7cab5fa2744ed0cbd2b4858e8aaab62b09)
(k 7 12 0x22a989f2a0a0ca7039cd5214f98e0c13999a78cd52122ac7aa8cd0c1309ce573304acadfa5699a1cd4348458def2b2f54e41427e0a5689f66cd5210734484ac7e2abd84c642f4c58ea0a29c5ea2e6a31ca926a63ab42658e26552c526653af6621357e98a9f1053166684b1d82e9)))
(br 132
(br 119
(k 7 10 0x329d24abf47cc342c4f9869550e69d214555f2957e82166b31435155ea442549d10a74af4e62b667c9d469f142428a31f2679cc854e8d1434e95ec743a48ac35061171521caaa863e51586c9d261265cc9d46ad)
(br 116
(k 6 9 0x2748e91624d1d26a83638a1cd53e68a3444af415b3543516146a1cd53e2648d6383986141a257afd)
(k 7 10 0x92af4cd08f5e99a1b439a3445522bd3363f0513f5e83bd0c63a431f08d68d542e9274693f4557a0a14697b1563a44484a4a8d3324343a38add8c3999b439aa7e0b190cf588916a8cf24e2e58c31d0639dcc50a63439a85196ebd125519322856e9d132cd08f28c818f926951254d64e6685b926918aab5f30d)))
(br 124
(br 102
(k 6 8 0x730ad265074111f419261cc4aa8c4a95a938b8ad26448add4f0d16e2de2a456222bd2609346922b73981c477b1a8c5b9ce3e2449d126314b726d0653a661ad1)
(k 7 11 0xa1314ad15a53c344089d2b52725045bf5429292556852d329d16ebd29678ab61a1635baf5a217a2855b250955195a16ebd09329ab64a2b5330d21a4a93a28d1f2dd7ad193a44629313148ec354e17a4ecac628b75ecc45ec764a3149d2f4929070d21b31073628b75e93b1d68a6c50a62274bd9287b3058a11e830594e92aa312a62a4c4189551927258689d146bd0952750649b15a2af))
(br 130
(br 102
(k 7 10 0x1225d10639cac92851d8da31913b929338ca1a4642864a539330d11f4352b4cb44db3f28254c4cca52744439c7da218e9109f9987353a8450875149534add06c65d48b46331509b54a4e14e9d12593a849b2a61acf)
(br 142
(k 6 10 0xaf26c7316ebd136c518b251522257a454c16388d292fd182c50c140885acd0e2e1368d1154db15a2e911653932688a1344c52dcf610290885788f168a0c9395e5ca8c42899214da939f88526d9f0d)
(k 7 13 0x4344e92a5e93e132509b58f2515263b444acda5342569b252661a232c129a9522abd68a441a319434ea184354c162a2c6388d5497ae94343a5524a97ad14185e8bd68c64106a94693ae91463469b0d4889f93f8bc343058a5eb464e3a50d1a34d1d22f5a3153068aaf0957e97a27c93a5444af64a2147b33ce98b81cd3ed521a852f54e24a8fa8c548cf23ec139a3444af5a2b9)))
(br 126
(br 142
(k 7 11 0x73a5d2450983350732e96310a469cca322e3054f439aa7c2666250982c708d9a8732e846cd51626d32a911298af45098a26d32283152e48726c428b9285aa62a8273538c52145091574cd62e49cf14c44db3e4aef)
(br 102
(k 6 12 0x4444582166692ca44ab55119589528525638a75ec64ac84cd053e262996395209f1164fb3ec698a366a26c8726b315eba44c5155e8a14c5aa4c456b3e230d)
(k 7 10 0x13e5ea9d252c686c5c314755488326a49cac92a3274a1a918aabc0736aa7cbd53a4a15220d2b1118e9317a4fa9c2f66b254d8549e28b24a77d5439a66304b1499332b57cc4245de2461a132ef122bd15358cd64a2e488d0c49a84c50cf455e2534cf88c362f27)))
(br 123
(k 6 10 0x1319a99b1911798ba429d7245c9993878c5c9929e3a49c9b2bcf62e4cd2569b16e9a89b5ce3b250b135511a98b926a831272bb189391a93446e71798885222d5494cd26d9f0d)
(k 7 11 0x17b4d2245ec543457ab929a678914ae2a92857a5532314bd68c9c26ab9344a75ecc49aa222f6624459ecd04da15065c867cd62e2e44ecd5a22f4ad136855389b13628d1267a74ad92c74579722e54e15b2729a9899f3b929150d539946b90d598a2a1ed3145672af8b8244a16acc444a4ca1946274ad49c94579369904da0c93429e21ec6a94342cc4e6a7126494994db3e3aef)))))))))
(br 81
(br 133
(br 102
(br 103
(br 119
(k 7 11 0x999fc345e90d49411a8b918dee98e9942f64a264a18686f74a74435325e8e946e3a1d2bd9abc42d4999f9331332174845a845e93153ee2918a94f58de2d513346d09928898bdb1ce61a27e9b125455224ce734f22a9ad8dd281)
(k 7 12 0x4c5334aa4b2145c2f64b130a92f6d60e29d9a89526abd78c64274f18e9aa9a841bc64249517409214d53e102710659fa6b375480c67178cd4815eba44d89b9292a06aa65064452afd9f92520cfd1114a89f9bbc64f0d))
(br 68
(br 100
(k 5 7 0x22ef124a4c62eed24a8bc1c2429d35492b1ddb190f1459154947f255330d)
(br 106
(k 6 10 0x11325474a0456896bc626c71157f917265fb0d26274889cce322d5172641d4994dc6e1a1398693345e6a4ca849aab24cee24ccc443672818a91d267194c5e2ef)
(br 76
(k 6 9 0x31c4c62aef22ad1434769d2869d4929d24c4e97790509b8dc55a286a0c3a64222ae9495de1df314958e23663c55a23bc931e27fb1e1b1d121748f124aed415156887fd54f14161a9f)
(k 7 14 0x4c4e977d6c92c4d161ff0d21aef5a86968c74779a28b898bbce93abb4495a286c142d4ea1a240cec4356a758e9130eaef172a9345da0b98caa4474ba40b449fc360ab721a929d22043c6b68b3463a31cf11727f9e263172639e3170f15c9d5da494245214e935485731913f4ee0e2e64ad120f0d82a7c9c876b1e62274ff1dac78c8a927c90a3a9abbdd211b4ddd31d3b48dc15a28d))))
(br 61
(br 137
(k 6 11 0x3fc284d54962a22b334948b838a12544a83eb5516f198c845c882c1de2d11da2731d354ed98c5c489314b5159c95a3b4849da8ecc4928af9c87d2b4a16ac5666ef064bc66229f394962b0d)
(br 119
(k 6 11 0x14b4fc253099fd0c426662050d2423a4ad2863a28632d59fd3c5089aba4a1468754c95aaf24a86a728d8195d26acc54f4e44cc367e19d4b46c2661b3f91a6c53e4622a76d56663c50d3b44ac2686ff)
(br 134
(k 6 9 0xd582cfc939233567e9913282ac64167ed1098a64c9285fa83c9468a9e7e8f198892bf64627e9f1a2bd83ae48894250d1541dfe1369dc1de295)
(k 7 12 0xa109963bb44f9a290a2e1aa5cbb67e27ebd3449f1e27107d5eae6622f46abb64ae913f8d89ca45251c58e6a91b1422a49f122d1a1cfd7212b3f12ad51723892ac7768c718e68d6cadc5c45a674f78891c84a1b1dff1913638840ba57a4a8bd2d4ed5c84a972b54cd2590874a864b102af8b88ba7f6323678cec4cabda307))))
(br 131
(br 40
(k 7 13 0x4e8e946933211224cc3474a4a3a62e2e52586a041d2832e6764d8e99088d204c98b8c92661aa924a3a93176845e3ae93b51a4352512940c5532ef16a1931724a5c9070d9d9337fa7c868b94887d8c886ce442c65e2106e9496423b4a69daf10fdb8a3a649da65122b998af4468992048da363a10abd226b1a6442a0a8d4190520c3e93f41ced3ed1)
(br 26
(k 7 12 0x3b4435230510d45952750fa4891d173059d848c74ed7fa7c267293b5de8b9294148eba6420cb0568a34789d22561a255062a50d0d6d14890d344f121aff4fa6420d5245d2527eed4ab246493e0af334187f0ae649064fccd3f15890a5aff10d3465a929713b6634713192b24a6abb1d22868a631b434ff8a89fa147d0489c48e8b20c768716899c3891d689fec6bd)
(k 7 10 0x11d244990ea3a51a4cc850d1293b4ea2841962a90ba51aef0754152220c75648e92851a43532a909fc15224a48dc151a1e3134cb44414fa17321435fe9f23292919434b94892524b0d24ab9106e9909632c71b4a4869732d17274ccde20b93e91d4e4e215d076344da220c7110af11523250a469944889b42ae662bd)))
(br 138
(br 40
(k 7 11 0x31c2b9fe2445e9f48d638a16ac64549dae90a14c5fa2664a494d141c3455463a850d7f8bd92c4c10263b442358e6ac643b58e1f4a16acc4a594f9f899b1c367211a6526e811322734f4c5224e502d574848af463a644f92281928d1434a2c944d8d5b1cc45e91a6ac6636ef)
(k 7 9 0xae639aa2445e9c5ff19152769aae91923fd322664a1d4bd1fe68a65070d1324894221aff9ca4b130ad2a474a44ea2843aa45aa13e7d0d53aa457a1db39354488e31913345e72a111b3b529328916aba51aef))
(k 6 8 0x18f191199aa42e94345c899548a0994b95e94f106994961afd17a31cbd8c82e506bd7491d17283495a2ed2729284ca4b1b8686a9333f4cc4dc6dd2ef))))))
(br 92
(br 94
(k 7 13 0x409ac49522770ea4e9fc7e89f4fe72548e993a0c13eb7828418c64fbc4fd1064fc16668b90d4744b5e242c15a24044dc6c25a7f206034b9292d3c53911ead2669fa0c7fa7ddb070464ef48a161226280b5441626779d21a60333101488ad4050b092027e9aa406132530884bbca3a2e4f89ca8f3b06148ade7f0511b4b68ef13e901091256034b09180ce44abc478a0a4193f80a15a22b493a7dda7b)
(br 106
(k 6 8 0xed5ba248da7e1a4ed939ec76a46202891dac18ba048b880a142b61a80c9cf660a543a880a056a101a59ee2e12a757691d3b48ec0666ef)
(br 79
(k 7 13 0xd1494839d48ba4a9524a4abf49293525525889174940b683549e31d3aab420f0d4090749d2520e49cf70d88831927869e26920e405827524683982818ead4424fd44a0e49d82425073053a3a52527707102c15ac1482882cfe9e1e2757f83cc364e4fcff8387fd0cb71fa29e7fd0e9678a4e9529e4364f05494a7883cb5fe939d5124945a8eb4b16a928ff3ace40eb3574c9d82ed)
(k 7 11 0x2030d3f49290d77ab40ff1ed6b114a61a751073053a10a225e2ef5683a90740c3478b441ff0d9c91b78bbd6b1d18e4fcc6194b516a92d2cf18b8f13bc3c62e955689ca0478c34c713543483a0672ef3abb42ca864367e2547890b0d34512254d18384eb1cd12029560c144e88321a1064b4f689549d5dab7))))
(br 87
(br 94
(br 61
(k 7 11 0x4c4769e2d10d59c8713b62a454d578c647890248917344ed41c34769024d481ad8e213f9da0506e91929189b8d8d120e7d3a502869aa09186d0d8f2524a4165241d317888a9f478ab5316a876c561b132624958e234166b69126474a05aa53e1b01078a02d52486121a789f4ed3a880a641f5aa1f47163a464aef)
(br 131
(k 7 11 0x3b5454743b6a6102ed9f88d2062f3b1032522e4348ec056a3c531769d4b1a4623c40ba6b61c440bc4614da2c2b4fa1f5322b49511e913a87f584590c29b408cc40a4219480c14759c8811f4754ec22c7590d1de24353110d4dcee2a22a813b67e2b4c9404309259ca2b6122a59998ad34498c04ed43480a8268c7456a8a8e88f98c54869317693180c969663)
(k 6 9 0x3bcd11ab1926231dfa0ca7f20c459adab010fe1fc83a1a622133753cd63ec942726acc4ea08b569a339898459a31b1da3e9a23fc8b34523398c87d0c2489d61a13240bb46395540bbe4b15)))
(br 119
(br 106
(k 7 12 0x1013b4812029910224c755689c98c7522e7f23a81509331510108133c34ca4843acc4913c4fa2450151480d2c3b6675d262f110d204fa4caba1f68b39048d2c2cccd5b9c9494c63b15508a131c8b22e459655a7b0fa048a3499989f44c86322d1aa18a84ccc4a176a02c1)
(k 7 10 0x76a741ada23e86b44a021f4893aad418c51888f1454ea76ab44051d5a88b45c44ad61a266ad20e60a22750c68b931434eb39768446aa74a1aad0ca63891869d422d5a4c4e976a862a8d0958684461a754043894244c756a24b390c7988a18e93143672272ff434c78a9d5da99))
(br 104
(k 4 5 0x76a749522641602b51254e92a99)
(br 99
(k 6 8 0x20a8aa34495dac91825087b5692ad5092b249944864bb44aa642b64a7ba1c344e8755684892ac11323f5822b4f75b6ac042b51207d4c95a4cd2550b562a11aad12a0c675509153eb558313)
(br 74
(k 5 6 0x8aa34991018b88d2661a8908cc168e2355a234992127eb5602c1)
(br 69
(k 7 9 0x509d28d24a74a02b5131789da20e654551a304f145592ad03b62b5b748c180a26d50c97686091b011321f58232543136a81ab313ac4c8e9aa46c056b21145a58b54485aa25231fb15a788d11aad0994dad60e444ad2d4a5b55230992846495b2576c56270d)
(k 6 8 0x76c1c76c94468c9285da6ac644193a20dda6aba44e9075a9ab011254e96a1428d13f1f532d522680ad4f607549592ed1328ba4a9d22680ad5130d)))))))
(br 77
(br 99
(k 7 10 0x202fd192ed142435014cb54809314047133af45e939898bd2728d8c8c91311f67264af64a2349924a769d61b150d1468d53f52521a92bb5923f433b543be1a3264aed4ca243444ac343f52b014c8673f486a4aed64819d2aed0ef262958684ac3602996a93121276c6476c3484c0449e12a19094764630c957a7b)
(br 119
(k 7 10 0x911bc354bd988bd809fc869aa5e8d521abd488d51d2bd0a94c8434ea596a8b5345255ecc6723a4d113a265aa5ecde3b1b0b5222998697a214458de5a86f4c87d5ec55aa4561211a4cad44290d3a5528aaf47490a3a45096b318ab563b3f)
(br 159
(k 7 9 0x1311095ec642d5524749ca4684a0d7ae911b0bd8eba60ad10919b8bd214a93463a22ca9132bd3450651c6aa44c94ac345e8bd4084756a84af53a17a4aa64d1222b586826295205325ac3448d325a88584af5ab01)
(br 69
(k 7 13 0x1da274d53b5d20d598c4ce98e99219ed580c844553909178c1e623b49892264c564a4943fd213c4e31d7490733e02bd11d788bd80b4419299989014b4fd918914760e5c5213c5311134957a4aa4492b262b0d082c1e4212b3149478c649c92341e3ae95e9056889ba0f1d86c6c688d13a57a1a286adc86a6512344bd43539091af5d286c759ef7)
(k 7 11 0x125192ed19e808ed64876b261a950ed64aa45b8ed4151ad10d5808ed6487ba2a4ec948e92764bb4496023b52564a561a264b521a64bb55211b1d11b0168898bb4749a292c744961ac91a292a130110d4962a67c9c8e91d9191d67bdd7a63)))))
(br 72
(br 137
(k 7 10 0x45d2645c8abbcc746ab44692a49e468ac3450d278b88d68a1a3058f052466792320acf25a3fd17159c87bc8ccf18f159283abc44591f150f6479172bcce0ebd12a3c55a4248b809053c4474c199a4f018b90940492c548922a82a02c16382f662f11335085ecce6292c55de3dc93c8c4c8534598e4954f77c561ad5)
(br 127
(k 7 9 0x569aae940429a4cb5602c711b8a8d58089525b010ad2562a80cce0ebd08d8a91523a2862a750e98ea2a996a90726219c833e93346c84c64d7155ebbc8a93912b317b8d509a4abf4f72bb154583eb546ac8d070d5b8c55330d)
(br 147
(k 6 9 0x24abd18292c144f84cbf49bc1552415a2e9078c5dfa1a240a3460a760a414fd08167c957a22e4cb1c4a91e3b8d6bd6ac04808d54944a902404956ad3cf644505324d54493720d252544abc62b0d)
(br 132
(k 6 10 0x254cafd09d8c89d74c1418602d52762f505354c2c708da366a274952b41464abd1021ed7ad5809df4b15a5e85ec05aa344bd9da1474863a3492af5df15)
(br 157
(k 6 9 0x3dc74a1af111a5e8d15bc144e9e24f95241d7a2f49fa9305689c44e9aa3a50222e1a2b5521e30d5e90568a0c78a6701)
(k 7 13 0x15b20cef4949ba96a1c5c5eb443ddd23a5fa828538a9171e31913545a2ee922a3c60ad1ad8bd2628c88d275d3170f182b44e24642062ee920ad11ee78c35062a5333f4749177ebc44c8f18ba66d58088d33c9d10d9c896bd22a22d9e44896d577d8c2a5ee788a91e24a481274d59f9ef17749151155ebc5a2106f7868bd2a4f11525e8bd68cce022f49d05ecc4fad509cbc57a4e8f11d3156accddf4f))))))
(br 62
(br 137
(br 86
(k 5 10 0x35478952ed04688b6acc4f63b62a67c344a48ac351a6abbc8ab1c3b68211eed9883fc1de2bd)
(k 7 12 0x22a6391577b550522a4cddeed24a24a8b8aaf43b5273c4f798a2b0d20a5e8bd4584ebb4d57788ac346abbc45af6aa831154356a434c78291545c8a982c70a12fac18abbc8a881285ef0d6a896917153c496916835ece45ea1a1ab173446ac35da2f42f662d5788788509828b6acc4d11ab1724a4c5aaef999312f44599f0d0f16ac5dee22abd49444a2ad53058f1d))
(br 127
(k 7 11 0x12ab504fcce6213f157893176af4286ed12ad5639074557b1909f20dda6a8ed475075eba4939ee1d44e5db15142d51aa3dd4288cdc9a50d074a8bd27cf741c34a6a3a869da4cd23434a19324852da6bb48d84ccc666d53d90d3b4969318ead499a72535e2d5448bd47490c34ed8382633990bb582116273316093e2f55a35d2c838f1304a1a48bd1833998ccc282ada4a32354bd98c6e2aef)
(k 6 9 0x20a769aa5ea151508dc660ad11235e86ac5cd11aa9199ebd8e8d52f55a17a8f2049299e9d4fba463876a4aada58bd3b50a2b42f64a812631b31e2aef)))
(br 134
(k 6 11 0x2d4ad24293a544c96a890a5a4ed54c8655a88356943354934a849daaed25a93a64899deb544cc4296d5988d5969fa93c8c5a9da7792b07)
(k 7 9 0x2d4c115a5aba50123280aa474860c04956a841ba5db210ed4a8d58983aa9a4cb5602c71371aa837481ac83a6b544cd1684cd6022024aa2c7eccc74ad4ed83af44c4e95a90116b075e84acc447666e97688ca028912174a032316a3a5324a91d4b476a3ab544cc480b05aaef))))))))
(br 137
(br 61
(br 119
(br 134
(k 7 12 0x5acb5d5caf99e475331b132264eb4b1094544c97b270d5264bd929253ad2e8e13267c6e3a19f0946d5a45048af4a8a65f23359e0f9a1d7e36133470bd3568e911aaada596ca59da8e84cc444cb56462724e542d58a99f21)
(br 86
(k 6 9 0x1ab1117a6abc478be446c242f4d578a123fc66bc5f34322260a361c5fe2f5723e4bd789aa7d1f2355e2848ed22a92be4e2a1)
(k 7 11 0x1f4a1398997f972750a112a733fcb93ad548aa671d1474c9338aa3a51d1d768ed0ed264fa26543157f9298484c6727d22a4cb4446eaa957cb342828ec6e2a3347578892a461252c84ca44a91d68838d564b1b12af17caf44545c9431daf88e9478a9f48accca3a66ed3a890bb44753950c5532d5)))
(br 139
(k 7 12 0xcd0e65c9e30543446b542f4d5788cd7c866a24712e4bc9f438a860a1eecf11a2a4b6f986ce41ab33829f24c456eaea5be5e2514f1434d57bc747b8577c9726a8a13e4f78684a9f2710ed4c50dabaf4d578ab45a8b93c48d828f15e84c4b990a85aa5149ace4d524e5496e1b01)
(br 69
(br 134
(k 6 11 0x4553920a2629ca35357cc6c9ab54668ad1f491468cd2456e2bc6aa444a95a50b366a451aa4451b5496c3b4d52726ac76624e5018ac842355e255222a59ac9)
(k 7 10 0x11f1e33120a7b919789f44c5fe4c57b350f73e81f60b1d246528d87d19a5ea45e2d11da15a592855e2f5221e2952b48d848adde331669053348dc547ba3615af15eaa43390548adcfaf91aa7683551a5ecc423592a15785e9da2dd196a9d41f2b52f56e2f4ed54c74fa3547d4c4789317cce441d431d0d53c66250b259b21))
(br 59
(k 7 11 0x334ed32426696ae60232491406127baf40cd2f6369182a027bb4435480af5720a97b9d4fa66c843550196a129392d4251b3de6226b394951b8ac34768bd48846cf74caa448adcfa424548915bc6c3ec9d9af9)
(br 49
(k 7 13 0x3dd0940480cd57a4745cc05a35b10d649e20953a9932116a7694f0d7f939354a180d2c66a0a5e9a286868b3444942524fab521a757c8f93445ca42689f2b53546a97226ad58faf49a8f99d93b55c91a64b5425aa2aed126622172b5115abb4455d7b0997c360243476af4869fe78be55a050a4a9576884a559b21212809e2bd17a6694347ca1495daf90f99288d2647b94e958488ab552576c35937b)
(k 7 11 0x7699ac9404828ad2d6023b642a903eca5e2849334d4830e23ece60a35602bd202d1057923054684ab25da11568a4a712557a4251b3fcf156846d2a56d559a4541e35b24eae49637550d149637393ebe454892be522234a9568f99c91149c35643578082aa65093b5930d))))))
(br 77
(br 103
(k 7 10 0x20e4f0524a334bd9c9394964e5052524486a4ac98dbe42661a5e8952f5ab012121da92b25f24e4d5808495f2c91ab01938444eaed3546aa4abd7b98c7ca123b51146c17b258dbe5093e92917b1b356621da6a9bd4224abd24a769327546e1aef)
(br 124
(br 94
(k 6 12 0x3aa128a88aa0a86a442661b013264f2f02b8ff31a5c1c98915475a212441a661b1b16a808991647d0ea2c8fab58683ead51568ce446d272549d418611c4ea1de6f254d11c52223693a559325)
(k 7 10 0x3eb341a5123ead4409011ef0d4591d404c69d19a8a880ad49249d05454cd388cd1da5a99b5f888a73441661a809a2b59ca3484a4a24e78c953a43453a12956694b26218e4e710f14e92a0a2a853a6393c95dac905bc151a0cb1d0ca19602194eb0d5a88322a7576886c541f68221b1b8aa0c869d468a459a99))
(br 131
(k 6 10 0x4690147532b5252cd2aa29e6246646474c922a84c043ea4b390929d4c9406972131890a3298bc4245014595f1520a92c6ea6bd0b511550bb51a3b47d285322128d9e27d4c57aef)
(br 138
(k 7 11 0x10511a6a8abc257b0117a4e52586b2424ac93546a992ed86880a65a22bd1b057389013a87d3190d7b53050b546ac0642689050faff2a623e726ac057a13b6a9fe76d5c64a02928ff9cd2d1b86a2c668cd4c84d51b4e54305468a124a84b2418cfa98942476024061a996a8ff415091163ac057ac704c97b39554fa1aa9cd2e625088d264bd84853a44a7a5f391253ad1e1aef)
(k 7 11 0x1111ab211aaff10d31daa10d6ac9c9ace57b01042af61a17b0d6a88b2f5db090c76a9da13547e02d54957af711d1de755a99a43452cc6ef345da4351d44477a22ed468ed1db0d648752046322c849099db1c0eb3186bbdaa11ad1828cd3b482b443c48ec05aac73bc689de25aff4ed8e3fd161fe51dda75324c62032d424328c72791c353289)))))
(br 69
(br 102
(br 124
(k 6 8 0xc7424869a315147a591d4f6422b6130713584a431107d9893524d5a47da2274c986ce45490d5e8a94c911254d1468d113a274fb0d5b83acc494a0a7d435271b)
(k 7 12 0x3fd092528494b2331b090bbd355087d126a18c93986945fe18e9126aa1236d182c544c9316a9e28481d5264356e3bd33157f88db4468c560a89232989052431d5090568931285324c4a9069418f1155769c4ea48c657a1f476a3aef23b210f198b456f07))
(br 72
(k 7 12 0x92a6af926a639073e4ca8d2460f14ea4ca92369c9e2b72369ca35f30d11911b86add3a236d12369cbe4c146c1420b5316f338383aa0a86aa43eaddf2bd1122dcef60b543e4c7468ef0f99d8f9436528d5687f96f0d21aef6a856a0286aa41c603350ff354fa38adc99838b1c8f21c657b15)
(br 62
(br 91
(k 6 8 0x3b4f741454a2b0d1525ea0c17aff8a915869f23e60b39086a42b52429d448f746c4e96a5e8b34b7c9213e5831d)
(br 73
(k 6 8 0x11516aef1e31920e7c88bbbd6a609647c88a93351de2ef5a919609d478a1a7c9071e28914238a1b1522a78be5dead)
(k 7 12 0x2468a982ef0a5c742b69654bb5058385092aa2c34aaa8aed1218ead48da73057c85ac74d50ca7f9aaed6091d1525ace4d50e2ad0949d5fe638ed273297792908697a375f7cb062a8d09656a122b5f21c4d52b62a1317c898be6724b0f1839f2ad548408ea56c544e440c54f125c1e32bd)))
(k 7 12 0xf916e890c944c64305aa3e57b010ef235aa24299304c9768951aa9ac057b310ef2dd124e5f30d086c756a09ccd602b546850c54c16a8408d54e48ac351abd41840582d508d98ad42256b0d07ca54789c66286af4ea4c50d0d54d4f90ff15508d531cf99891586a3438af55a0f931ab4bd15a4557b1928a3b66a3b4d56090143450a1af98aa3592af))))
(br 141
(br 37
(br 119
(k 6 10 0xcd19a56a4c4d59a8d1aa41cf90ff1549a4a5a9d4454f9498569a2f9669ab2907f8386892a1a339489bc831fdf2bd03e526ad474fa20493668505f2cd0e6bd35522cf)
(k 7 11 0xcf82aa50d1098a99ebd3444351a669255e85ec94d19c9354955a13556b3484c345ec9592f9078a0b0d4a90d4147fa0b155488d0cd2451b05689053fc2447d8a89182c1d7a4143460a8d274929a216a8d2dcfb0d22a92ab45b91a2de822b56a235a2cd0ada096a6889192af5f353024e327d123093460a12646c158219a930714887d54af42b62a6690568a35f2c7))
(br 45
(k 7 11 0x67c348a99f050cf2f41be1a99a98c749be46898e1ff5341ccf5ec64415a24158e27492ab4326124c9a2cd7c95326a496a71533c68a4af95e9c43fc5ec162a22a2f60b5383886a6456a1abd7c848d4c8689156be59ea90d54743fe2a5551d7cb350d4c90d41c1223ed6cdef95e840b348e95a3e4ea7d212334bd7ca459e2d44e99a444f9454fa8ea1a7519a9111d8399e1f4757cab526ef)
(k 7 11 0x1d4475de86a650518e68a1277a0ac115a3a91d43532828418feaf1cd7a41468af44c444c34ce4c44ac7d069966be425eef66b3c6899e10946932335f26763cec4096e649053e57a2bc448ee3e53122a7cc3506cd4c91541c4c91af933c4359a5c9d4ad5a8812648d05e91af986a0da3530b525a8ea1ab921acd3a8cd6483bbe43bbbd5a93)))
(br 157
(br 45
(k 6 8 0x17a5159af90c97697af71f2638816787bb3d7a304608cd7cb24bd31cd48b9a222f0733d7a2f58f1918e4cea245c8933e5aa9)
(br 99
(k 5 6 0x11a84c542b59a5e91af91924244661268c151ac1)
(k 7 12 0x30553112a906aa34a9918c911a64c262b0d1152030928af45487924a9d4257a45456c251af91192a54e3f9214251a29c78a125107d90a12f95e866c24f164c5c11af933cde3e4869f33917a6ac04c9399391ab013f8ad1075e9ab01324c625b15304f941ea61ab0141c80b045ea3ef9202cf8bd2c3b4d53049cbe6a61aa733c46a846be57b3910d9caa62ef7)))
(k 7 12 0x31cbd6ac043b449c362215a4ab264af919e78a023b545454264c986c442bd5a64c95f222a60bfc3ac046499ef99a98c41d018b98e405a241d7a2123eab4286956495a3ebb48b9176499e24532cd2f5f2712028384cce5f20ad436229cbe48e9db07a888941ccf96aa43e8494facf1aa9924a8399e4e44ec95f2bd4890d0cd3b662354ed3e9254e48986a6483892a45f2bd0ed44498a4af93eb3ceaef))))))
(br 127
(br 119
(br 153
(k 7 10 0x15ad53d8cd25abd838d598bc466c249194960a0e48ca1b05074c6e22625bd82d513e4aa6498af6aafd0e93d86a9ed239e84cb54b52f6631d0ad254bdaa87d19a56a869217b55282264bd789f67a23499354ababe4aaf66315)
(k 7 14 0xd598844b567a1233e5154cb3448d151fac13a8a1a68894c52327a98c54c14cb568213e5551a42bf4cd22a8eaf6126b048a65aa1d323143153e4a69f343668f92228ea467c86f83a2a75247290a67cd0d5a1bd6a24e41d0b1d23a7cb3456c5612931aa4c95550c3ecc4e95e929265224bc24c7b2c97a16a42c1c8926af91aa7bb7d0e3a246a1ca4a4a86f93548d2f55aa7))
(k 7 11 0x20b7927d2131cbd18e90a874126a6488a99ac712366c85aa2869f829155ec245495a5a8c76a97a2125aa7c5259a213496ab1c6ac84a88719893546642bd918c715a5aa7c4f90563a3582e91053f6662448acc47e9525bbc482a2a3f5e2511198ac26924744696e8e9923a4954cb3474a66232cd84af44593e466a612b495566705909312f4cd2aaad2d427c99253097ea55f307))
(br 77
(br 100
(k 6 9 0x93c95091f24957b070cf9b92a262957889d354cd0f932af478a554e18e40b344598e9d2f44c467cede295928d5274cd2f45ea56130d)
(br 142
(k 7 12 0x44cfd9b05152688b394148e7efd4257a246fd3dd8ee9152212b90fda4c9442a82e95e8a1495f3071ee7895241cf15e8cd2a4bd7c8488b5265522a325408a9335a3050830caa766be67e29c831d4a91f2cd1377c99ef145866be58f0d0594359eac90233e2219a8d1d49910d66878c357af9b583794e68932cd21ad520e84878d361abd3d8bd0cd4c97af90bd26541988bd92bf42a5795396a92c3646ef)
(br 156
(k 7 12 0x9899e33cbd789315345a9d499263151eccf77c34548cd77a1a50466a4698c957b070ef494d10ef469323bceb0d5a8838e32534498892cc4ca2d4b22448d1f5a30d5e877ad41e2754c8752656b0d21a2f4998ab459af91074fe1a548cf28292c1c41e76464e94964f3f5e88d2f486a32cd459194958f05)
(br 72
(br 177
(k 5 8 0x1330d3444657a689053348ab45f229e1a8b1f2434f982b1c218d52654e039cc5fa849bd9eef)
(k 7 11 0x4245eae44157b25082a0f254257b1918ee905ec95f22348aaf444b360ad10829f33b538d52a2bd3e64a13292be5a2234d52645253746a32bd84c344949986905688549255ebf44a97a54889435a30517a434d166be67e354bd0bd7ecc50908caf5fa82892af4d52661a435f2cd458a6a2b0517a66be58e24e54bf44d5fa7cb3412737d4d9e7322a425f30d1f2354cf24abd265fa24e9986c8ddf55))
(k 7 11 0x105456124259a68a3420a8166b541d3237e8fd414f91fa7cc8d9a3550908fd4d3b7ca46cd86a64131928e9a0c8dfa8289dc3498c8c91d060e4352522ad17caf48284560a816a88c9d28699b093451a1aa84c347c9a241dd212af94161acd4c886a2a3a50d91bf484c1c6884eb461af95e87e97b1919a3f57a63ba4679f211196be59a4dcb95ac34829f23f4f9a28bd31cf993c94eb47)))))
(br 87
(br 119
(k 7 13 0x122869ec41869184754582b51d8b88ead515849fc388fe41a9c962843f50d4468a13e3a84ab4cd3da34335f28689d35522454cd31e3a992b21ae4626afd424a22628d272569743f89d35c8df20fd3e4e25347198a343e4e2913daf4335f245e1a1f29d355223343460e345f29d112849094343469af92cad63a3e486cd48b90d7c8fd41c889ab15a28f98e9640c28d8ac255a93)
(br 131
(k 6 10 0x3453b1d2b4993248ea0a8692a688f11e21ee0a715ed0c45c8692a6f82856c750512acd435f28d081126953460a3245920a8a9253459a789bd095ec644351a7899a1d484a34994a8cd3c57afd)
(k 7 11 0x424f919b0520a7caf42748d8286acd482a3466bf516183051153051afd63905688fd5eba48286a92542592fd4158e68892916fd0917ea0b1508b7ea0a849ed7b192222d4cd829256487f3f5322d44ac5d09469053f42656a568995e9fc538f78ba128d3d8954dcd14944c9923457a7f0ea3349d1d5924c82ca12915ebf44a9155384092351123158b87349c4a984488c31584a35f30d)))
(br 102
(br 147
(br 124
(k 6 10 0x135415151227113e950cfa488a9f4a2d0da20b5688fa4aa7d3998bbc449324083b87d4fad440c24d19b90916ed1418a916a27d32649552a474f112a40c242248167926b516a4aa65df0d)
(br 130
(k 5 8 0x22a9f8fa242447b6383ea4a911c57a68c649b99f0d)
(k 7 11 0x48e3a45daa22a919ad7a475234c84cb5492cd51d67bbc2349944850c74f60818aa7ca6a2a1eeb71d3582651255d7358e2b1d498b8a64ad1431d67c2435492b258e4257a4d44caa43a91a50532c719e0e28526646bd748d5122bd24ac91e26aa2264a661a10c5057a4c89122444a653e3a4b92244ca863a6b0756a941494a18e8914ca4c17a4ad5682246924c9418e85ea449512a9978b3ddefd)))
(br 157
(k 7 10 0x5bcc4cf08d2a63a23a8d2a5195e9190992f5a2b778c1c464f606b5bc3454c7e7e14268c662a132d114768a345084c9bda2a927e86949515a2b713e2457a11a5ba444291a268d69f68c660f0509528e4cb4448ca2d1da28d2a60e1929512264a9e1af9)
(br 177
(br 37
(k 7 10 0x8684f916890a1245a3158cc140ea46b1c4c51abd74848af467b261afd20a254911124192a2f54ea986be41f28d2dd6a1024aaf44abe61209546ca45b8a2be51a8caf45b93746c15a23f48d8bc1c34517ad841a34bd5391722f0d22a8ec243aa2ef94983e89549be44aa1ad52f49a895379d445e1a84a059eef)
(k 6 8 0x4f99307084cc484ba4499030d77b3c91864bf505448d11270d7c8235a228a7cb7838ec74a1a68883ae4954f89f234e94362e7b))
(br 197
(k 7 10 0xbd2130d3e4d11fa83a1a7c864af4958488d0717c87b82a4483c75a24f1f27723274a1a98a464348ea0ad18390d1224692ad17c87d1fa9567a7c4cdfa8690d345f28492321a849ed070918692a20c9168be4255f22829abf4f948a12cfaa883a1aa721ab511583b449999e97c263aef)
(k 7 12 0x45e46245394759eef1de5e9524a91723aef9191245c8ebbcf64351f2be8ebbd9efd01eda3198a99f0509bb45317782256a68adc4aaa467bbe1af907ca3aef408ef45c7ca3a4dd474ce0ad1468ef5b86b16a9292acf1a282ccd3e45d9307)))))
(br 92
(br 94
(k 6 9 0x122fd09521445d0b4d7892784a0a1227349dfa7b082adc960fe82ce43fbc4429e31914182aa49f8d178ade7707)
(k 7 12 0x88ad484a0f1d0f12740ea9377ad63a1ec789a21d47b5ac9e230d1258b8f1215de4342b66a4aa7cb788bf468a0e3050723275b18869d486c764e12a254f627583270e9389523064e750c19388941cc11829d8c8893066a54ced3e035a253e9d5bc147e84fe765364e44c1413e5184a2efd86927112b52c61ee4f171278e9334fbf5ded5))
(br 132
(br 57
(k 7 10 0x1824a9a28d1f2bd10d7c9056888d3448a99f195ea44749f224a5abe61a5e846a7453a4a83ad4929d2bd68c7422f0d4a97ac90e23f52a10a3a51abd16e3a51a38ad47ca0e9d288b51a2415d29d1a274a347ea55820fafd0d63ea344151a4e96a7167a7c468fd4889d2d41f56acf4f88399e9d22a3459eb58e8f91ec48b3d7aef)
(br 147
(k 7 10 0x2f456d3e4158e33d7ae923a41b450d0830ff2513e9586be44948abe53e08d8abe5112f55a2d5251a2f90f62048d25a863aef20a18e4ec1632355d23549f2f49522a9289f17a64c7d2af986867ab47ca4abd275de91)
(k 6 10 0x2de769f1fa77ab42f4d53f4c29115a4f8b724d164885ec64b724676850e98ba1a12df23456e414bd8c8b72044ddf25e92dde434b7466761d2869f28d2dc8297b190bd25bbc86a6a5b9058cced2315)))
(br 147
(k 7 11 0x6abf50520ae908fbe5063e5df0d083828254fa2b5f250bf5df410469aaa122a56be692988fd415d21ee831f29513a1f29d49bbe1b170ef0cf77af5fa27c60b1c952f60a2b4bd7c8828957c9545e9aab71aa4c97a45c9949bbe1b2502de3f157c85e91a92be61a1e31f33c679f28d095435257c92567af60ad1)
(k 7 10 0x10508d2a60a13a9f0e6a97eba45e9257c8bd1d28d3f439aa62e20a8aaf5a3070f78b9a21ef170f99cb45061518bc1cf922d4e344a71e27b94f3b5b83288d8290a8315aa754c34918869faa91aaf115a6a97b15258a1274d50f992a1a68af4e6ef))))))))))
(br 133
(br 73
(br 99
(br 96
(k 6 8 0xed4144760a0e29d23aaf76c94314d57f9094760b192125098a8a8314b99ca3e0b130957e848a85aa2444aabd8b01)
(k 7 10 0x33542990b980bf40db0d48942d50891ee76c9532192997e93119248ac4896ad0c82a3220ad512a998682c4a14762ad522a2859a9977c6c4a8ed4c94226c76ae462abd12424344ea3b64aaf8aa3c7e87576875254fd668fd21268b343abb53617264bb41f432c043ec3532d510d4c8755cb343f5113a8ef46882c951148b155e7b))
(br 87
(br 104
(k 7 11 0x27622829158eb1441482a458a475055a8c5202404b93aad6227b1114147fa371d6296a4e8c548ba4202c52d63a254c518a5ac7501be880a0a41e3ab5a889d13b1d4064a2244456a76cc5150ed9894b8ec1cea8f1014a9251e33122a41d11aa9e31d7691b66a6420a7540435875479134acfb1d5a88ebfc8ec048aa4f056287f91e5c9d5dac1)
(br 119
(k 7 12 0x435251da66912e9066c853336b54ad18a2e478d0d5a0ea7d3b43b61a996a866ba45cab4172593a932d5999ec5a9da3b6623b63a099aeb54769ab2d1db391aaf11da388ed568ed2d5aa08e751aa5f4cc56c60a6ba4c2d50c29cbb45a962569ab1599c1c62846a22c53d8c52d4cd18a66c75d245458c94b56a8aaa1a8b116434e930cd443446861444ea28c568a8e9641168d8ac255a35464b34ad255331b)
(br 74
(k 7 10 0xff6a91560c6446daa47c343fd8209986b559a225e222ac147cac3051e45e322868d9db31444f186ab426583011053c5153a89fb5505808f116354e63154062e1aa830c28a9e2ad8689935488ddd3f24a405aa86a0a6120b15056a1a994a44cc14d5b1bc65707)
(br 69
(k 7 10 0x4a45698a2c72b74bc43148d8e93756c6c568e9404749daad20a4150146b14ca10146b15022d4c513276ab5e3070d5988d58c846b56023558a11b014add28d8748f180ad423602748753eb548e8f13a9aa1c51ac583c8445d25262448bf37b985a96248b543aa642462a3b4c278ab60e28e0ea4cbc501a5dcc92a032b1214c5156a896a634b88c4cf70d)
(k 7 9 0x80a2b250b9829da62b04234b18288ec056a4e51d76880a358b071824e9da4047d2728a9153064f1d6299ae913f46c76c1daa2d45ac551e0ed9fc14629075ac5cf62247f0f74511e4760e41d2564bb5330d)))))
(br 123
(br 104
(k 6 10 0x17325092cc4ff44cb95ac3448a122157260c1429ab7305fe4c53630572ed21a82a224c8b57485ca1b3f4ac415729f20a92a656ecd)
(br 134
(k 7 10 0x5ba44245ab1d0ad2dcbe418d54452acd16eb90ad48a3a122ad12ab57f8b5245734d1324947f6a9621fd5a19b253b53e05f5895a8519a4d9727f4a91d1d4185fe1fd9a5c92aad15a5ba4a26cf69f5a82de9ecd3fc265aa51d4b54d5a2b4f65bc4d1731)
(k 7 11 0xf10a12e5aa10a45b566260c84568ed60c5c5c84aae5822ddda2e4ff2545cc5d5a0b95b8ff56a7c4455a9566c642e4cd8b88524a15a42bfe6a8bbf41d5fe30572ed24a8b8a12b66acd19a5c83699a9b92ad53ee9)))
(br 69
(br 141
(k 6 8 0x1a30743478bbc86859305424355a8711721dd277c245095a11aef1df19436c6cd15a48632838cd6884cc7468c54b7ccddeff)
(k 7 11 0x788ef6acc4899aac12123a519494ef668a12b6267f9ec689de484d13be12494ef66931898ef0fa6694d76b4438856d35dee9405feb70ea5692245448a02d53f44fbb4ad7fc1c7e8a16a907434ef9c856bbc50b562a21aad7886aa8477a1aad0a18a90b0743888bbc6ac0612142d51de3f46abbe1aad050b56322b5de254ef869ec354f18c9058683bab44b77add9b3f))
(k 7 11 0x60a46e91824783a95ab93d89b1053d8d541582b980a545692a3b6463f62a15acd3684dc551e3b4991328119a6d5b866a84b919a22f011d4ad5ca54f70d222749822e42d53715172c1478750f166a649f983055bb442d572275d241d2a08148c9d1d07b5a9071ee2eb98690d2d486a128ec15a22d4869aa56ae50913a215630da875688710a9b5ac75df1b)))))
(br 99
(br 145
(k 7 10 0x434768c5296ed3dc441932586895116c532484af602fd202768ed7b87bb14cd13168a1aed889112229892a92c3452e223163a848531ee4f017e8ef1df0d8da642f64a4061227495769251230d405321032521a8088d33a6542d5)
(k 7 10 0x115444fd3546a9fa4c5159299c8c8ed9285ecc6028f212689317690d7e90d424ed6a9113f44c57a27d72ed928a924ab91a2336133f0ed35632284ed2552524a76ae61b3129d0c5e8c94c8c5336223c50911a324ff4c9251927fa65433108b50c55ab13))
(br 123
(br 137
(k 6 8 0x6717a8f26e1ee8e436971117ad524a3c5ab2b047bb4a3c35321a286a662217b230b13391f316a84368f311325ea256e8b)
(br 145
(k 6 10 0x213250d188868b3492af56f1927e95892c752b5e8a9344526c6bd338ff2e44c9daa919a76b444ad1d38a9259e4a21572bd2182f503350d1adcc525153494fc5bcad16e9)
(k 7 11 0x335a24c5533917a2661a21a82a4a6d68a448c9d2868b99f99e314cd3f447972ed1a25a9da92c36629f1d2262ed4961a68a7e9c85490c5b2629a9fe4c5da7527e67959594d4ed213110c52d4ed98a3c74a22ff2e53e63068878cc61a8b5b8d12630d8d8ed0c519a62b456f1926a6290a264ed548ed68ba48dc36c6132848b73a5a33f0d54a874a655219a76ba4b768cac5c90a4c4b954a7e8683)))
(br 87
(br 145
(k 7 11 0x162a92f4929fa710ed778ef1daa96488dc94b53b4fd5e9ec0ed86a0327256cd4a8cd45876b348687b46d431577892c550921a80ad48b5eb54255fa21afdb188089186c1d1b4583251d8d8cdde2843b60e77cc4325df253443bced344f68392758cce24b4524eed64c341fa9296a7b869276ac04c699)
(br 137
(k 7 10 0x779271931576a64264779ed2798c4476a723b5e20ed779ee969387f9da753250d0ea3daf44e4f6ef8ab5490899779153c4a093281326561aa35532630eda98f1405253b4c6bd0f66a97a4e4c931bbe9707)
(k 7 11 0x3f4e90ed3c5aa4e5d27ecc47e828672ef1df0d6a8779f43e9da992048d74c541da7ec3438ba476c962a8f24a4964224a998690d9588d282929dabd21a928ed3aa667221a993b52564c1c434d152e6212a0ea9586a64ed8384ac34b54267f431522361a3b57a41ce221a9d0ed335de45a34274c6494e2bd748629daa92343b4fd1dae9b1a36bd3d8b1d3c0f67d77ce48d8816691b8ac35aa83)))
(br 141
(br 65
(k 7 11 0xbd1925e932a908d2659a7f88d2c4992f662d11095e8bd265522f50568cfc495aa2648d66868d54a996254cc4e924b0d5ebbc34495355622544aaa5322a677c950934464a657a7f0711850a4c88d3548c9a22661acd153988f18c9a219e1abd1e2c55b8fd434bd3c43ea6274a1b155884f97a8519a5eba47499a58b44629d286a65528b)
(k 7 12 0x19c849051d31d68cfc1ff391856a3f4ff428fd5499a9f21a3a454e4abd435fa16a6a97b310b52cc75de16a64932a924abd3453f1d2435fa4642f692e943466c94869f1418a91110ad52f49bc36621a31510d5a8a68517aa98e85ec9446ad4d121a7494d9aef338489930d152fd10d7e89911a6a932e9435decd2827e8852a474b35df1d424838bd3f51d7488aaf4d58cbfd1723))
(br 69
(k 7 10 0x58afee93547e9aa671625e96a6a8a98e8b566c1c1d2d54362a1d2bd3145ecc5e2314d1075789aae94346ac659ab70f16a9fa3a478b5480a1afd2988abf48697af15b8fd454869aa2057a83838e93f47e9d25321a8c9fab72ba5a886d75070766d4c80909405aa7486aa1301435fa40466ba480a1afd21266b54ce3a50d464ef404274d580c2486a323a50d77b356f23)
(k 5 8 0x21a6a9d36348d131fa6a8fd354ce2f51f53076af476a6467c46272b)))))))
(br 99
(br 106
(k 7 9 0x2448698a8b1f480c2480a1a991224251a405095e86d424f106d93c05333124a8490d20286af4c54888b4251a40480c3533152021feae8f792c36624064608157a367d0ea3fa365ed1b33a644c90e46a2e2aa1)
(k 7 11 0x1154442f6622f4c9425258a8629f464c251113a5ec95f28f12540492a2ac95e9231f3111a298897a4d234461a7521ac96685ae230d080c461b2321a808ff8dc544359a1ef1146d8af95487fa0a7ca02c524664b354299))
(br 123
(br 149
(k 6 10 0xbd18af91f30d0999899e0cf9ab351d43451e1a997cc6c91842c359e33cb531458bb4bd0bd434ed9390d62a64274b5948915eaddf32517a1414acc5e2262957693549ced2ae9533e1ad5)
(k 7 11 0x1a25ea1b3910da390d2f6728ec9490a1a21b4b4e462c05a2314cd2d49d7cc448691d24667c057ad50b73551b5e84ee1a1db3b90adc18b1d3b6424ec8ec6e1a9909ca367611b3b0c74b86b5662264909015eadc808a1404b731642d59184e9db25444bd11e334ed2d70d3146698a8f888a3c345098b1d8da6413d4053a6318a99888c52f4629234717a78c764a3348ea1a92922bd13ac59caddf28b))
(br 141
(br 119
(br 134
(k 6 10 0xbd264d5445392be354bd0fe49a66af1d16e2553222daac92729ac5414f5f5b9274bd32f915f8e992cf)
(k 7 12 0x1ab07454f91393e57b410c966c24b50a2be59a444f91f31d5a907455aa334d52d46a92992bc484b3c4957a5ac541ccb592be6aa7d16e4c9124967224a71214993f90914eb739929474c913217a4a9cd93090bd5b932f966848a3a649f4f1224649cc458fa4c89dabc8b53bfdaa3547c9113e9d4991f2bd0ff3c57a889f33908721887538bd264fe1d49949c756b3104cc756a455aa4259aa1))
(br 69
(k 7 10 0x3c44c862a0c9c92d7b0517a2f464c35e33116e648bd0ea5eb45fe12a8c8d52658abd132d182c54788a13160a132949aaf19084e64a4843a923538cd541aa4b53cc4c55ec1c66892cc57a4349d13a66b24489253a992bd4786698b29414434c53451abd13a435154151a675b915122bd17a4691162c74308c52d62210d1b0d33532f9)
(br 149
(k 7 11 0x2d462aa462b44bd23a3351d949252d4d13a90d4c925264a76a8ff41d155ebc4265522348399e9d24a8a99e7d1aa4cb150d4a8992d48399f4119f255e85098b1533da3050a12f64a43446b143451ab50b53455ecd2f4f6334bd17b2503f9d5261fd7ab54786698b29122274b30528e9394ebd0cd6899d6e2d4c52f4789531d33433c3532f9)
(k 7 10 0x2a4d12f45e9a3150c9354bd1930d98864c362a314d5494bd83bc467a1a4550733c915e8671331533da30519a19a7d17b2506d2f672b5478335a2675b88d2f4454ea2a50648c3498aaa868953450d444434dab733b3532f9))))
(br 87
(br 106
(br 119
(k 6 9 0x39b2511a59e33104e4eb4b9887695d43152224ed4b98a4224a7d19331285e24c44a5314968ea18ac1c4464e52d279887b2462b0d)
(k 7 12 0x933160ef11fe7886d8086d988754a499838ff11b011922be9aa360255dff312ae80c5462c1d172124222e1293896a4f2b109aba968b9884ccac7f897a36028b8ac34315094e527808849e29ca4f0198895919316a6f183854d2b3ec640e28b7fcc447c0480c349294e4588b48b162abd))
(br 76
(k 7 10 0x41e2a9534446be43c4959088d475f277ad4778ef8aa420ead13be3a24aef64bb47c9de3e51e344957887c9e33120a78b44ea64b3449c7cd4c719291522af16888aa3e024051549592bd212989277c848cc924ec72b8a92345476b24769223bcbd3b5934b28e9599327928779db4b49c939df2312b93be6230d)
(k 7 11 0x10d2f43b5625e89d314bd64be413a5a98a63063939d5f2344ef0c57c9de8d07c9f55266b24f71122a18ac9548c518b29908ed192cd4144691d49592c57c8a13243c592cd16a7177869066299d4324fa849da506723264a63192484c9a58ed0f1b698b2bb19ec80a42415e2456f23c5015a915929c57b07)))
(k 7 10 0x4145ba2213a43612bd6ac044e89d889322756ef922a6786ab3e0a2dd1109d5eb56022744ec949916a6693a5eaddf3530d54460282824ccf2dd3b250b58699a768ed4ec45f32b04cc362258d2d275aaef0cf2c5f25e905122f94047cc95322a4d13e6220b5426030d0b542602bd6a8829626797af920a7ca64678ed275f3119584445ece61a9907b4e4ea48b55de7f)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [95] [89, 107] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
