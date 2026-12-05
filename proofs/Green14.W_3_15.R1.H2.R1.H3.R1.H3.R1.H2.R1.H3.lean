import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3`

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

def rootR118 : Nat := 0x401020000000000000000000000000
def rootB118 : Nat := 0x2000000000000000000000000bfe800000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 108 ∨ x.val = 118 ∨ x.val ∈ ([101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 < x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([107, 119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 127
(br 104
(br 105
(br 82
(k 8 13 0x1168cce48524e1371d89b048aa3a19e4247e0a47dee8f13a22f15143194150a22d5a4848f91b2872747c15829f1e64988aa428f885829f53e23a9321c8e88299c9f8fa6d8212a82c6c9ea0b270b32112319023672674ac7d560e68d2449510a9f2428ca6c8aa428b56b1c2b51a4490e0d7154643dd5b1315a9c8a6bccad4e6424144754156c4e0619c9f0c2ad8ac7d1642d1303dc7d13948ad8cbdd2246d1511556c4c2848f7b9393ccd68a93d3ce0b1f1ee3588727d4213f3d47879ac427e4f051398ba7ef741c650ab71054f88f9bc6b20e9611d9ea0b5345ce60a130a7d1d106ad9084aa7c831f6991064aab62a244830c6439069f23a4752299106ad93835c6ca9887254c31548410e5190a3612a43b1d378a86b8bbec2562a506431f1212c5064784398433a04754ac6672af)
(br 88
(k 8 13 0x8ec4c9c90b0d12a42c645da1a8ca3a6d2268b879234be2743993a26c9d2648d2aab66a2728316ead24e8b8995baec3de32f327c27e1a8ca1d0a5543f50ebb232f32262864220c6d8c9ed2b310930ce9b5d83ea4d8e10d4c5193cd0a8297d3e0ae85a7cf3474b089512afd89aed0e0cb1d28a829f49557c8c9a91b12b3189a1a1963af910643905176874d8832727daed26554831f6bb4c8994153e20c5b8fb4347d43843bed322dd42bb010e6f17414fa1430d1f50e9f429191397d88798a0c50a329f24e33a2e49cfb43aed2a0f31704f499168b88fa62734cadc1cc8b4cb1d5b15)
(k 9 15 0x1151d5271d0fa4a927454c13a8fd0bf271321f7454c50e3ec550a9f09549817e4e23b4b1f62e935f88f1f4fb0ea1e4bf429153ea84415f64148aa3682bd44164f0d4291b485054351ac108745cf53d9151eb1b45df2954faec2e88724e8acbcea1f4894e83e8ea6111542df622a758fa24455177dbe52a1947a9f2911150f68fc14f53e9154aa7c82a2a59dea24242e626d22ef94aaec8992382a520ef138e92731d371054fa3b494e49b87b4fa72fb26e51cef131493cbd62a754cabc1ed1522a8b638398ee3c8ff15135909131e62a7b5794b4851949845c541a66a1f4a12662b2121a3cd17988f1484f648582141979d49945e2a790f1143219e62a954fab4485054f8911431d0ca4e51d46c3452e4e11d3bc0d274ebd50e1eb0544ca5a26a110e4e62e21e4e4747b224ee9d0899c92219c91859f24c51f4fa555e12160a0a4161a7aa344649cc348ebd69621a8f99498bd6429d06b489157a88cbcc9f272919887b1d49f0f6918fa558e1e49893221a8ca629090d3a9e5364f5222767b073244f71f4ab1d5aab09f415124749f8a81f5f28ac74454fabb899212428d82ed1e35a363b312623ce428923a8dbe4226bb27ed221cbfaac55ea0bb2467e4d50d7c9942ee968fc5443519a6848c65139f87d2271d8a9d48983dcfe321f53e52d2f464358453dc4d7679a154224423522551194993e85a1494a422463213555a462648494a430d4669a1cc4891a550f78ca1685989ec17c434f88b0fa939787d1e43ea4c28a8499908458ee9989c555ab7)))
(br 95
(br 93
(k 8 15 0x19e9519e8d2bca7127a6a0e11a7ec1d161377e91d939d49390b49e2a7d60893a6d9ea10674a885609072568b1f28a91549e0e791054682fc9d0ac1498793f515085318f23f516a10551e4c62183386793c1ea295055172754151a26c33c9d0ac191a7c454c63051304d1968a4360aaf88b1e66b2314e43abf0346890cac60aa28ac8ca8c0c0da57abc4d3618f212c663c56161b44f89aaab0d20f05a895441c4fcc61a33ca29eb2390891a7e2a7911a4f8da27d0ac193893c3415d368584398e4f231371357a641b52a2350a1c463c2c4aa6c4d828a2d0e8d9195307949c1c438854fc8e4e10e54537233e6061168509591852d574acc6268712a4295f17247057e8525314cc9cfd1329dc2c4993e10e2ac64fd45a144790e10e6d578551751649c91a4f0533a562ab1)
(k 9 15 0x4accea12c4619622f9121272b8384f54c8cc5d9e9d03ac75422341427595c7556c113a106992c4235724c91f5894e8b10b03ac7cce8d55b045591a588ea23449d9f558692149d0b217237aa7672099284ea2ad1ac108d58833ceab74c9422354e8b19e48c7eb3cca30498a7293b3cea282235319cc8c55b04a193950e4ecf7aa763a10b5354258956670a0aaa9d98882aad8219c4ea0d9f2704ccc4cf428893e49945adc30ccf4291a1029d16267a1467a5433e824a50d476aa4e4fd91a0a8d33a9e5703142274a72c4435194988b4d96e759c8b92640ea46ce61a33e329d1214651798ac506232468c1232cf49a74a7089a6d9e0c1399d526a1050e6267a6c4866273509054cadc8b9327cac656f70ea4e41d673070eac14e91d2654e13646a16750ea790f24191548cce951391d44ace71d46b048c895907273f498a473910d9193998c0d1a20649cac48cce48ceb398583d606c10679a8fd328fd3ac8e3a9d5588b24c1cd1a45843c8d3b1d115a188a9f31f4ae0621cab9199c454fa25483a75fa434f913242cc493c1d1a835887b224c120e27662830759394d22507306569322e8fa3210d31b064e3062b43055b195146421a99b1c84b1bf4f220afd45516234856090b4643048931886a630b2f87521c9c9c8791d6628cbf53b234fb1c44e8285894a63133c49aa8685c5442cc63bc9d3223c7ea4e1de2a9527586216952747ba4e3dcfd49d3ac313649dfab141848d62205869d2540f540b0d3a30c814a81b6329558a0ca09f212731d8d2385885d0c85c8d3220449e168aa3295619d6722248a9273aa841eb393f6469d08b7e8fd49d3ac30fd4eac450c438ef239390b2a689bc4a1a47273aa663aaf))
(br 120
(br 86
(k 8 11 0x1e58f1fa284cc4c439ee44e8a751ee5b93e859897c85a3a1565bc0c3f58f238f96515e7bd15231fa5bcfe2612ac710a20c93aacfc49bde327b2464a89521d139891325f27226b7948b92449f10a4aa4e3307081a1e3e2542563755948fd42c8510b3ca56621d63af924655932a1926286b72469f1564c8aba19269524e4188b49919918f9a1a1e9648c52d6f43116939791f132fb908bb0fd28a2c5d94342d5e992ac4ca3e5091f1e449a869655ade2715)
(k 9 17 0xf746a144288548b344acf327d0a1ef199aa74093a3cea91668cf29d3a1d48288ed0cfb47d9a991199f8cd232919184cc2e62286918aa558eab11f554ca4291f4f87555841c543a9224748e9cea60657ca2a914748e91d7c98e861d4336aa9181898c0cf779c7c4f5f28a8731567f0ca8b8e898bdde7134c91d23a75089c0c97a271b3dcea91129465ee4f86740c8ca62f779a1542b70754f88ca3620a67919e648df213f33c8c83bccb620e634148cbccf29f4a84d92a3ec8c83bccac84d9e6624d59a12b3146a9c8a846cc626b74c93724ca71261d4951f6467988cb348a9f60e9f20e20a8d3e936cf20a46d1926f133aadd42bb0652167e915678874153e7d26a45535b090b2165bc1c97c669a28aa9c4dfa75509150574d91585aec9f1127da0acd0fa22b0711f4dd313e9cea628a66a0a7d91923454cf3ee86454a98ef1d899d532093c1e528e8a18ca7b1447bb3e335507b8d4fb47cf613f1f44812241d0def194759f354e9354c53945427b137c90b83aec44a1647d137caac98a7211b49cfb07418465314f5fa206726722a4f5fa7d91a7c1bd0254c31d0c8cce4ea50c7ea73234888cd4c4dc8d7641ca1c6506cf4aabc3c9ee4d45dc151a1fcc71ee5db3d2a2441d52250c5da732322a8ca0d2acf57898a327510e7988f939273757dc1e329510e1e4873a8754ac545060e3cd238fc153e22a4aa44255230311d454ea4d505469fc50d133a8a1a24cf4aabd5623a18667946335509f7ea54146329392333d5e27ccf8dcd53ab9))
(br 125
(br 147
(k 8 12 0xad0f33faacb38419e649cfd62bb0ce415825c8c30cd619fd563cd625da3c9ea0a2c4b92244151a30cf33c942c13f879a3433a84465e65097c8a90a50882bcd1ac15da7c3f90e3cc1cd6287162834c9231512a93a60bcc17c89304c607d5d97c89305e67913a58912834f86088941d8c85c8cac8a59e96220d1566d0c218d6828a58cbcd56c715aa1939294859622c67263aac9f09f2a8b127cff434181de430b10e4f89f41956460ba60a44828892969a20a7560a7c288a525452b3556254cd3ace586af)
(k 9 14 0x4f9e6b10a543ab49b8cf216a5568294cf0b12a52c6672af2462c441abc4650642e46ab9c89dc650b217233042bc8b8c8851ce16a55688cac491aade6c70ad4395e284992f8255169fac44cabcda2648d27d8228443ab43490e50a359ebb1622c66a09343ac63210e9528422c8ca173f4387f50a4c43a169926e8b89aa64952ae459199fa4d0eb108ba0f3f49a7d76144ab99c297299bd0c0674ace4910a543ab6ae54cc383c64139399624cd4eae3352144e7f0b578b11069f2ac558852553e0c68b13f9cc8d4b1915e4f84f90e244cd55cfe470b14a4f89fa0d622c4cd55d0d8f150ab2ec3e5223e526ad678bb4f8225729f19a48aad8e07331d572913e5883e522ab63ce4588ab6788299cbb4f8b11063ca0a9f122ab63cd4e213e58956f50f930d2b2948467a0f052aea38632ad8f431761f28aabd573b85595a4719e61a568e27cb122aab63cd4fe2e4ad07745ce69caac3e4fe1f542bb10a66a72127175da3c838f941cfe2b4ab414ce20b075da7c5589927d762b4bb27a829769f2acc62b4b1090c8cf966aac1f562bb41b1d1a2acaf11a4995ead2ec5596219d4a4f8b92b4ab2ed9f470ad2c6622c67224cc39fc1c06356a2d4a17ca54f895295150b123506cd55b1e331b))
(br 130
(br 93
(k 8 11 0x86a7c4d860c9cfd1f53eb91154f841abd9e950a0bf4fa20efd4a87d0de9f2548f42ac4868c141d153f8868fb23455365b90748441d628393a64434fa4d8fd21a994393e2a28da654e2a29913efd048d3f679487da0c6e0e67883a1a9f60a34214a4c4e2a4a5821d4856792b30449c89c6d36cf41eb22dc9b0f68399e60841a470744d5e752368a15f2345491a568a92b8da4ecf12b27e4e7ec1cfa44c4292648d3e46c64468f34fc1d9aa1)
(k 9 15 0x11652ae441e3650e2a9387ea2a0f3159a94393a5493a859e49d4aaf0c74691b063a1a26af31c3f98e1b58303a0aac5295623663c550758893b3cb12955e277190b16395f23067bf455d35073f824c9958c1d8e0a1286958cbf55f27036ac6a6529ea4ed412dc4a92752abe0f1baaa0c5396e33d073f890a9c559fd82061a14cea53040c333a2d4a55b3c528736690710a66b0ccea7282143418388b19d4a14a852359eb78d8a50ab33b0422d4a49d56cf1821faa12c452b04cea7067509320ce852669a0ce8522d4d528a1116a567ade0633ca5232b129a2859e0a0a14b7032c2a69cd4a53450b3c45d21b087ba6a9506b70a192193a3d4a2954ec17b8a72dc3f527a089322e46b124660aac26c46936932c890a068d33a958f2b0509571f8a89aa33153f64641cc11832122a7ec8d8e11928b07919e48aa0e7f1233c846957433fb04528a560a46af9386308957b0c418b720ca6a7a41a154a60cac4d5120839ea154a60bd4428852562a20c30d342054241abc3789199d4241a154b1908d285479481f4fe1fe4e42cae83078da7c48e324643ecae42142b72c467a0e7f119529511e60ec7256838ab8fb064e1833718e5396e2de9a2dd9e285832b48c525235895611a671e48b5b8505568724ea760c7e06284b114ab71725896e528a760c7c2e59e18641d3450ea29ea9a8552c65eef3))
(br 85
(br 99
(k 7 12 0x22b0b29a8a982988c145687270fd336368ea432b2368a8274c14399a750ce48582a54548aa56071f0cd7e8afa3446c2e424749cc2c1e4959884aabe72fd09557c563e15a8711ab111b2186c8c4e9225889111a48c8d9a2c44c53a4c51b2111a48b366a1cccd019dfab19887b42d222359a6d4a89899a9519a918a840ce46696407323a5672913ccb191b48ab54b19)
(k 9 14 0x670be4499e7914e52d2167a7421e964acf390b04485824c4c3858cf3061a27c79484b13362a1831d47c85bd48f8c1a1c56820f29e96266d5456a42668ad58c56327f0b73193e6187ec9c3f99a194a5254e6a706713c733c8a566ade5627e33656a70959cd22244ad454feb78984ea7e4612295a9c4ad22b726a3688d30d9e245132c62a7f0679ce6a4a89d528912c62a48c23cda41c54a56699e331b0b11828d338b71824ea1c6096212a66d54a6c55f2678f860c348fcc51585846a44939cc668cd255f2588a54699d4e4c4892263363ef9091668f956c54fe08d2629c8c127bf63e4dd314e61687122a7139436164e49ebf50b8f88d49c4a99afd5389092a8d6799e4642c7f24ecf1fa3f4da908fd554a58ea9c66adc234fda396e50c4a8a54699d4e12afd0b2b76787c99e989d42455b153fc4c274aaa2ac14387f23660c9d4e19f45226669d4a525290a551533866c6c8a9e56f1f2421fc89a44ce534f24e82750e9b60bd68303093b0e1649c3c92a5899b15a188aa4419ea18a865285fb1d89893c5493c2c47515a1c7c50e2a7e8fd287154891519efd13a771fb3f8ec4e8222b3712a770cf3ba6c55e264e59a90c2c9c88a8ef1d8988fa559afd19a27d1db394386c9c939fa9cc5e4605899b3932a748a9153f626669d41d6863394322a90a730b13141ac4da22675077a1b0d9e9523648441b369a4f52111ecd9ca9632af))
(br 80
(k 9 15 0x7999a8d3f47ec545699a7e867c4c89856c4d1644d53226ad39d5c9a8b726a63a19fb630cf5ba6a30c61a3a630c661b3e874b8aabc8e907306264fca993e4991ac110a57b3e4254c7eac4932dc49b3d0b1261cc9fa4c675b89b2c29367c4e2abb10e6692221de60f3438f2cf569073cd6248479a1d821e73d484b11e458a7443a42c13986d16266c1c15cf2cf242c13cd76115486a66342c86d0d5f2704d6621f261cd6534b3362610af90ca42b04cf86bdc608a73e56229d86554893e56e11e2354e226675bca521528a716287042ca5212c4ce1b4893cade2b031621828724e7ea9e0626c6794e8d8a781a342c50e2c54efd45893c343364e7ec1c669fa3351aa711a4db3d760cd4753267c548aa6c9089fcde2b0b23a45443994979d61b2719a3a93e25562fd57c8c334a521d6221d5a23c58a9c9085f3cadc52d9e0f2915b85121cf3589fe4e2443369a8b0674fa146690a294e6a722a5294e4fac45299ead095cc50a5294b4bc398ff1348ade3606d5ba44cd052de6b74289321c5950ab756cc41069156b3c3cc45de73d4281e641cf56e8522d5aa57b8ad1ee15acfa59d467a54187473a93e1752227d9a56c548d88acbd4b484cda688322a9156a955e1fa67a542c62a8512f44cea15efd4a88da7f1327cb142cc51d12622aad67a44246854fb357719)
(k 9 15 0x56a7c428f566a9c30467438910f35899d4f030cd9ba1a4399e5385899b078d88e9e6b12b4cf1faa781a2c4355a26b675548ec1c90bd4256a25455f3f5173110aa2aa30d5887ea1c8b8ae24cce4350ead67886b041f59a25327262fd4ac1d3e41c7a91d1eb1baa835c6c1dd4662055358f32786a654ebb0953348bac5fa2951d57d0b90866d551d049ac4cd8ec9c2c4cd9c8952c662fd8384aa6c3e50e21d62fd8f8a89e4872c458c0c2c499a2c861ac7095336367b84aa7d7620ea75b8938c7a584ade6cf7b92366d553518e33dee10ecf5da6c23e9583a7d723349189320ec348e728b90e6747441d262e49b23ca223e2e44c4ac8d0ebb0aaae58e83863bf4f721662f358846c8b2bef744c57d4b7bbccbf311165d98f23127b28b11274baac1c1fe3624c917b93555452eaa46e62955db3d5a0599c95a4c5e6c71625b95a214428e6ad63c9c19a6728a762559e42890aa77511639d555b1b13128698d753d7989b885a4cc3af99c8b845d4d17af8b12dcdaf39c8499e68518e4990e52d5f5b9cc49a5244d0e52de68b56bdd4a093b3d2a19e957b8950ea7f22d3e33c8731c5558ecd0aad2d9ef74eae40a2c31ee55696cf4e86194ba1b3d2aaf24e8d845a7c349222bd0e35adc50cfe4fd7609d3ad0d5ecfa58690f346cd3319088510a9316e7b1264e9224ade6124b70aa5c8d275a1b3deead26266866a4c9d32850d726d41c3d8fd36cc52a1a4cd13a2ecf78b8b2bdde731428af31c8f15a15e639b52a878aac46796e30c33ade4e16293a3c42847a156219d9ab78d89099b4d24250e96ad0c6678b128a2e22f4b216b1a1ce55e4acf315f4d041144494588f589862456e50d1757ce448ab4959e6534ad27f3da191e857ba950719))))))))
(br 134
(br 129
(br 145
(k 9 15 0x1574a4abc84a28879fd84338ad3251d438d53058e9b0b52e6ae4252216b095882b56a5251a293575fa2d8211aad2d429d6a81244b10b5234bf45b06c229b4b0c12ecad4685da1d6a474ad182bb5fd5e6226c4e936bf18226d7f372b64a63e5fa6e8710e48a9d43351314d5450d5908bb33d7f49ab9052622c4ad2fca72ee929997856aac2745f1d5361ab2156b2453856cbd0e6aad4b38b52766219ca32ed0221c9f60afc5697e4da869b271924094227c50a1d8231c46942875885894267142792744d8bb43b057e2ba2d4bfa6a746390ec19884c9564c55a792d4a10fa98d244c942274bf4590c2c4d88e8b148aad8e2ec8ea16ab10a2ece2608bbb0ac50e28460942bb0ee55a0ab10d2b889e99e52558eaad15a415622b58250afd3ed30875d95627cab3b858c7458a7c588914caed36285631432b09f50aee9a14ebb0ca42a0ac1063cad562ed0e2ee0ab1b084698f2b2566092b50d3410c98b0460cdd3e27c9b21d6716215573375dd5d7e2e4b1172136995884f99c8b50afdab51)
(br 130
(k 7 11 0x2541c5565ba744ac699dc9b90ad44865e9584dd464ea10a19653919241845cae727106930e57215a9721f55124e53657214e89a91a5bc7c2ee7a5fc9d2b50b3c215ea5d92f08b4d91aa8cde4227c4689f389546902ba7d1ab9949290d35fcbc5ca8627455a15ea11a3499442904592e57f271322048f0ee8b4e90a1a4b946cae72c1)
(br 105
(k 8 12 0xa8c9c2c6a31d16216248c75562d4ad0b543a865216e9d16ea109b3892a50ad431cb78fa4e90ab69a7b0f55b8835a8c72264d652b7568a12d455ab6d20b742a841dcf55b9569d09d2356e4a53e55ab464956b52f8b11eac91438e8f564aacdb3106aa1cab5a846b1cb713798a429f5689fa5e4e66e875889f2dc64a1d431513a5082ed36875889111a8e877544a17ba168723ea1b1d562b456cbd212c4389427aa1c93a6e948a143afd3ec1)
(k 9 14 0x4acb10794d9eb311314855a50d3958c5421687235222449b2748d3388d5694b19d3ec10874d95a4ac5dcc4264b14dc54da2ac99234a721c978ad8a8568ce8742a7d82a1081a693550e622ac9b2866aa0ca19aaad438b12b54e10656c54456424253f0d29d10e99051569e662589dc558a13a8a1419b56e2869916f212c4136bb2b5165124250d4d4e429cb74d90b2c50ebb989b45595ac19bad4469ea2868d2dd6a2e49913ea12b66a063a1ad495cd4da4e44caee6e4bc9c85098e8613e7922d6e9ad2c27c8d569322de4226cb71769ca3562234b8a9a6d50cde2a23e2a28d95a4e810b795846a8c6aa3c8793a859e2ac992aa9f16a428ab2643c9429f9a98c438a14fc2c5d88122d624ad1d558a14fa6c284b9949519a8a1cd5274be921a4439f4274aab99c8ab27e96172ab2b4bb1729f9ba3582bf14e5b95650ac221cab12b4bd6e156912864f4d3d8a18a894d0c5f8bf93a0493a859e4bd391ee44d561ee8d5fd0c3dd5625f4911a3ece57f27608792429cc543aa2a4a8875acc45392f43b044a56743832a573f06d5acc4588bf2b66315136c1538234f631a9def431ea274795a9290ad5a9eb311aa4589d244ef4d3d83f9227711a0e256cc6868b8a8a6cbc5a9eb312723d6634336ade96116ad2548d2645bc84b108d3556e91122284509634345944b8a42254c2ad44aafc93bd6626d1360c74329b275393e1169b49c8d43b066e162b71ea2528d3d41c63a46ad50ec104e50643afe4e47c21d42bf46856c84a15bb3ebec9))))
(br 123
(br 124
(k 8 12 0x2573923a9589146b04aea969cab415b43a5a84a88652628ea6cadae89b4748303ba4d365bcac49a26a194260ab696b51399da3a287398f94528aa89cc1b583399589b2345696251583399b8a1136952728d09b5a88d509d4184815a88d58a0c3c91644d5f50ce65bab696bf2629c838a8c284b1a29cc4a88d2554658838a2d5b3952e8644d2b0d550d2d6e0ab12258a8e732b85b24509222acb19c99210e1dd564d8bf50d2e3ad3)
(br 103
(k 7 11 0xc327319041ce633171065a97e2fd92a88c920cbf509370e651afc324a15796a8340c9c2726aa064e116832b66e49c5353993d4c15b3937a35933b11d2424aab66e64c4c9c86149c1b583395f82d6a34d15a55ce66e29b211825cce60a254a1a744e95a9b0b92b6ba611512069b2715a2ad3a51ce6332b)
(k 9 13 0xc31ea8d10656ad48994ba1b2461856bd458a1420d0ab5a1c643256a276935689352d134ed62d315a5889d2c4992357e2c458cac5891d2b52661d2d6a28685ab4b1296b564850d4b49ab48ead43548543ac5a6771621395895b43468b15f8ad276b169b1c10e83589424ac5cc655654493c842ad064752b49c64b092b476a34b5a88cad45ac8461ac592122ab192489191de3ab1698a12720d53ac4e96bf1578e9130ea2ad072b47696b52a614da5aa72b498b52dc5a9063cac687190a1428b56ab4c265ea534990c321eba715a84891aa7265aa17e30d564f1cd2ac9989b449d5649e9a5f92f4fc24caba6939536a72b22e2b4aa4a67e2c495284ad16a56d357f438c855a746492195ad60a284ad2c449d4e5bb2458aa246529b0ad4568995a8b5a8857a0c2be868cb2502106ad16ec948d34534a69e45b97e639598615e31d06ad2fc4c9062648356ad4a68b594b26862b48e94356ad4a1b262731a5848942b714225592ab0712863a64ad4b0aaa12a42a1c918c91d3251998ac498a7e498ea5f839922b7226a6afd164c4ee16e58d0c58a533b11d4891d58a634b63ab5a67b0ca49dea9585ccad6a0e22c9732b828671561cd26595f8ab17e4dc747a8ca916982732753cacbf127578635388f5a91a65272f56491312689a8630c9d23a93126ada5ad44289326543938672b51abf11a24c5f95c149392b0e7310c3a5ca495ce45f8c3a5c9e86c90b1488a5aae3a28d9222ea5a4cab56b4cee2569328695a968d093236570511a8e8b12ad2224445e9623676ab56b4d8ec1)))
(br 147
(br 99
(k 9 14 0x56ced5f1462c5274b0955c89f5693910f4358a0c5353948851908a3263435694358aac265159097309d2b633439894313a42a4d0b09383a356211aad27c9310e1f52610ead46d5582bf0a88839cac60e27d83050ad272b13044d5622ac9fa68acac60e83b18b90bf4f89d2bd5b3108d5593e6aa444c51541ac45f9624fb06862c4b90f54fa744c88657c545890b4fc1c27d2246b0546fb08d1e576485315f85f8e29f09555a453a23a48a74389229f5c84f4a32faac2acbf1e6e33105d8f2bf4c91a5583ca648d6ac855a27cbb214524fa848658e9072fd3e4886541cbf5da6427c935fb54218f21e5554e94955612ad588ab2342c4a346956911362e57e9f17e245561fc6946ab58323272988e22ac8cd34254f73948855a6c9f0f6952468d16e558ab4e51b312623d91d558795ba455a27c4893e851514c522d52633905f1dd464f85bcecf617d56ad5889d2148d15658a449f0911212fa35564fab582d3)
(br 79
(k 9 16 0x32521244b1296829436495624df62b4ab3245c95aa1919ec2856e41562234a15c8c31725096343559b420d9282858d8df61aa792844a9aa82ae4b191c1c46821e46a1ab59230c5469682d0d562150550b0464858c1c50982c37d8ab324912c452d421f43aa84b1274ad419ec415422043a92a82a84b141905619b456b06863244cc8456a42611724a9192a2b93269a325aa4ca04559924c9aa91132b10993a95a6a885d349936a8422e43a355ac191abc284c92fcf66090526e82a8460beca991541ec62146d60afd263045c8d4205722656260afc4c9828d1aa09998962f5354fa4ab241f4998a8991b52a2450a20f4b4bcbf3aa8450a42286a2235830591aec5f8ad64a324c55120ab120a85a962fcc923646438389d32448ae42364648c38c64c998ab464956b12f8712fcc9091a1d9248cf2ad091cd55a8d60a8c4855a5885b8815fa745d97ea11054e9aa4150ab111a4e90a20ca4937230abada17313cab4be07d1c56e57a745597e3555e17f4d5da848b95682ac43ca422ad6221542ad3d87117f4d12a3d4d548b242fe2e26cbf3a91f55a849a905429aab1369352348526aa1a73052fc46a6c2730542bd442a84389422ad1a52ca142ab582d3)
(br 59
(k 9 15 0x978b54160e9316e2d52641d4c369092c62b431622ac82956b136b0c588b18e8992acb1568559e495156b164c8c29cc62d50529d864ad053ed2624cc355b045597e22b43649070b1368b12fd0d6a325070b1a197d3a2fcab2c42fcb19ca56b50fb4156254d6b07a88c91874b414bf3ec7d85aa9e9611aab15a935f93982d0d82730b5324a6a7260bed4b618bf326a6264912c430cab264c99892220cc3589b4264c240922589ec2648d5f8c3a5a0ac1a18195326aa4446b0423582234b54cc744c5214cab44e93229c4c8996a96c4893a4693243b3899204913ab2646af1565f8b15a90927592244b115658ab44e92258b242c4b58e92264921569464620c9112658956ad0875692a2bd094c922354ad58b262a41458bec4252658ad454d4e8588758b260e2ac82ac49116a58956ad162409324a5395253a2468756b2582a30915b8205aa21ca338c7415c9342cf7395a89b1214c53a48abcab13ab76485f8795bcc44996f2156856e86c921426d924c522d52b455a633958828d0eb12ac28cb12d63a9c834a748d56a4d82d3)
(br 74
(k 9 15 0x499564851aad0712454e5fb245584f9da2eb114624cbb98aa2588b53245a992812c54e1333118681106b1578c32c4791628d0c651a4661b24418b146abc2476715a48d766498d2b9887358afc870705acacad13ac95394d2a695c1d7e2b4a72c4c30b7194141aaa1b254f4b12661bed233f821ee6418a7a5b24a59071920f0509c8b91569b2bb1931536a6bf132588675f94f235d8bb23c5090521d1758afda67b0c9478ab156912124eb254e2d4509629d5f864986b52e421e7eb13f8266a2b5099326a691a9c4ca8448e7e19d7eb15d8bb10a6aac43256a55a3c2c576bf69834eb30b0d23a94228522c33545da6448c61c1eaa272839f834d0f3f45d76b1579b49c8ad326ca146bf6a9190ce2b4e65dafc26e42c9a9841ae45ab0c2fd26544a141aec4daaa8294d8ca8e562a2bf16a5695e2fce7370a3a88af9ec64579422fc7520ea305a18234d590ab426d46c90a14093152551536a626ca8c1d1a6aaee46cf)
(k 9 14 0x82ad41324e9427364976a720a6496a35632545ea4d89b50abc2ed322ecd350afc6987d99d5e15e5dd2c6495efb53897a84538d3438b59ed449c9aa538d343ac434daa5356a7ac84db3f0b142d565d8f516a2ed4264d34324fa50a64489424db555e28c33aed7e2d4a1132af09d5096aa3232910d50b250d34c653421d0cd53f84d922d52d546c914d649aabb53c8c355722856a5883c91ab1162c90e61c546b50b551a854e274a11325884298d42bb151278cea35f8912842d5059cac4284eac30c93e9429917e284e6618991426391b555f0719210e51ad67a2d4b91869d5f87115eb90fa9d8282ad725acf4274b551976bf0715ac16a22569d324466a6918c328e56b5908b924282abc418c39588d64a8c20ca395aa60fa8d91aed42cf09b5186526d5e14e51995f648d2b194a5a42f55586523da60fa9b14628c50d37491a651c868a653d5920af34d1e5910e14ba8c7459d4d84b254671146b95a828e56649c45596a29d3a5908d9cae60a1925d9f4515760e6c928abb3ed2426ca35dae44d84756a732ed265548e98cd34e9657ec1)))))
(br 138
(br 105
(k 8 12 0x22e55a540ee8d908a30ee9b388bb3252ab522e11aa34bd8e5b87913e4ab248589f9b9842358e710b73b851a358e519893f13f371164fadc4d93e4a91ac790ab411ac95188d55846b1d5a1e4a4a1455a2e43a353ec10bf4a9165b851ab58e1dc4f95ac75589bab4bb11a4ab249faa654e6ea5ce62e09f4291a710ee63994419761e53e7d155b0841388bb4289da2e7b9ca550eb117e57824d76bf8b84ab250e2fd6e1563aa6c7d0fab715a5fc5c215625f88d60a1d3ea1)
(br 99
(k 7 10 0x9b1828d5550b046b06ab4301a4ab51ab42ac8d51ac6762345597ead2764fd56b1a1c642342c67719276235559fc2d46146ad15e9115f3115557a7eb111ac1a1bec4d448c655a244b15d895156a30ab56a162969fab632910872fd1ac111a38a168cac6ab23)
(br 93
(k 8 14 0x90cdc4dd17131212c52a458585173189d2c2c50e12646a8446b04b144d7e28450982bf2c5139b898cdca5c5df621c21cb14592aad129aba6c2c45091a5cb06aebf14221ce2588aa48d86473503d56290d4e9626d92262a584dd2d928b89adc21e462bcbf1f62c51a2633f5aa1d2a17349cdc43a6f234fc2c2859258921284b15f871284b127f071725088758d5d26234d52c4ab8c990942488b758d4c5088558a4cfb11a9b8b1246af234589f92fb1c2cab8919bc8d3f19)
(k 9 17 0x46ac4a10b133906b5162c926e538fb48d0ead1424e4835a8b0c8c43bed5b352aa162f52b592b70915c96a0a2872455a15a87508b52b64229c214ad5864649a1d631911720e90c2d357d80f246a7e168745ca79187da9c42d0e4f963078c91342c94a16ab129a1afc9d95620e45ced7f1902c50e8b2545f9dd5a29221e328b2547764846642ad2e4c9156b111ac14fc8ca4a164fe322b443b2642466622e45099c2625143ab41dc8b43a466afbab8c10c1648c14d55a8720e11a8ca445096a468b53548d2c66a8cab48988fab68651e32c94386a9622c45146ab4a1a3222f4346b254e8b22e838c92454e95058956ad2622b582c9a18ad2445aac4c19a9078c9dc608c93b8b13062e15a5f9e460a366a4254741e329fa5a8c272b142c56c4e6e0ee56d65294d483a430b7d949292c94d50b9185699232522325432f1569dac4534cfa9c863244d43129a1afc458e6182bf2c6862164c4a15bab442cee2534345b2627370649233b33ea62fe87190ad3245f8a14a963433990b899194d50b51bec609322853e30421d16a10d285c855a4a43bc2c5894248c659323ab9374bc6494215a5fa2d83290917d827c8b56a34b1284b0a46473508791c2c5093b588a14f897a44a690e9dc849193935676b145c66c620cc9193132dc7d9564bc26d3f291b5424e5621932f07b56ca6621f44393ead1925693e4a5393ba358343079568ab235222728d1e5620ca56a358228e9b2fc469f24fab5433515a4e49f2b52a1928d2545ba76ad908d52ad3b5883b29abb8ea2b56f434888d244ad0ea9f0ba6d50c6696af))))
(br 132
(k 9 18 0xad10ab129648d1942a845696e16243c746796f2b42ad45b8c2c91231c5928c856a1c56a9c53a0f194281ce86c920ea1c644ed31648c92fe862563227c16a87a1a3221d299aab50b23ab84654391d5c7c8b5608318ad325164fd0c56d9e46464511625696af91925ab063e87060992bf27cc64748fb249f38c5c5a8bf17ec94d8bf12a3aa7e330715a12b0764a9e96a3129aaa322dd196484be333f17e4fe327b1925ab06862546a92a9b0ee56aae50d362546a92b6f8c9864612a6ac6427cd591a325b86aafc60ad6e2ad06aa6d7e35632194755082ca044ca84c15ac74183438f8f9286c19489fced078c853d0c5f95b3510e53a0f1991d5460a7a568ee2467729d074d836d0d6e2d4d5142ad8cb2696af0c1a1a5626aad08356b540e67ba18739da563226d190d5162958c98646c717e2fe5626b639b90717e29c839f2875ad45350d56483e6a68b5aade9614e5b98e7b102cf0a3a5a7e356c70708520e6267cae322149509543ad431d07b7a6c5f94b2d4a197cd4678b56a992588d5214b54093e6389f13f4b102588d431d72439ed2b1991aec9792a176715a8c92ed422769e92b1f4bd2156831e768b92f4ecbead1aa5893e4aaec568715a8ad245aa162559b52ac9988bb1d485176b516297c748e9925dc5df22ec4993e2ad3b63ab443a96b517e1431d2ed0e17e43a853e856082455a770791d55a3252a3247721e964f0c7568ad3a84993e48ac448ab5aa2aab12b52a6117e5683e95643ac4948433cab53e8515e9b8b52c49543aee46d3)
(k 9 17 0x19ea721d0a8d0f521d6210e855a849a1d5b191625688552d6a30d1364adc29e32464fbab8a71515a9dc9fa587a96a28a1c0a2ad42a9c11628a1d5a0a287648b12b50b2353f57918325363990b414fb9cd5c3b8b69948d6493f4b60840a34b52550514e2b49babc8c64a469fc659ea321651a264650b9192333c3d99e4650b91d5c8c89f27ec9368c92b59f6f308c133c33d5a0db3113685b04cf64d5ce60b56493e6a95b192dc4193e464b7649b40fac92b5361dcad46b069616a54cd564d7d051633699f1919e9b8f59f8c30cf28d4f3b8cbec16336b56327dc2e72af0c1a58abd4d1333e6e214953d4d512a6ac8c47646b54144f88758bec609475aa6e829674dc8ed5e469b1232476751ec233cc115360c4d053ec3ea3b23aba36a212acf0b15a86326caf2468726ecf4a8589b4956acc46795a10f2358bd6321f69199c4fdf64fd5791a1e164145aa7e67cdc192d50dab5988649426d2d67f4b5baec4689d162853563242cb17d846d445345893b3b41c65053ecf623421616fb10a46c1582304ab08d3eac442a0a46895236162c6329f0ca0b28546c740a2d54684a9e4a2a345591a85858514c4429a4234d2d58cab42655a2b48d254859f562bb91b1c2ed2a2ed4231d5a2de3e16ec92b65e0bb4389d2b56e0469b5575da1d2a1aaad63cec4e95a4f8bb27d0e63cbc21d763243252a46aedab379886ac746ab2463ab42b5ea12ab12b5aa0e2b70953da1d6b3916e0b136a550ebb9f850b545f942415629f10e142d557b244fa6e17c4a6af4b3b84a8f246b558ead15e4fa6e2d42c4da9543aee460654d8eec927c1dd264f98ead16a31d5a649054fd2c2acca2fc4fa360a7a8bf21c499dd6b3920a3d66e43aed82d3))))))
(br 99
(br 140
(br 82
(k 9 17 0x2ecf3141a6d54919234fc7c7989309323984b12567ba369ca06aa6f15a14ebb079a5a42ad288ad488912ed024acad1ac56c7c2bcde489052557649d2145c4aa433b56d4ce605f90ab42b642892541bd5a6b1124a9211aa8ba434b56c7d4612b390c24882e4a20f637ced052cce563551720da2726730ac52b3149840a7c912b416ead97a825252b2b6522ef1d8bd2c475395887bd044a9847b946810b925672b133898d74319845190eb1569235fa18cd2c4b9162ad10258a54206c2a088290f392b562590c228d024888758d0c959462735d439622569c9852a90cc45895d5262b1f9189112a2f2a722cd67ba0493a722573922a93ab6aa1ec96a735f1162f96f4b1154596e5b14e4e49d49c8e86b10da2c44595e7bab6ba0aa368c2b14acc429c9398c85e68d102184813280e6479ca049c9852a2468106730912a1a4626d0b235272b1397b99b1d2c8165124acc5211234aeaa54686817985d547411467b92a61051c2c8d28c855a3dccd0b2890398f6479ca54af8f78eab522ab23a2445748248a920cf3990adc908814863eaf448a4a04f32729106d4f91f45ac43989135a3eaf4a842a8c45a54f70f728d1228cf7459443dca38e95e9113e50ca4bcd3b45ac44c51f449172156b4c2e4954f843a557627655a555a41443aecad288bb3ccad15aa3176aea1c54d3b3ccc2950ad254c33d9885755a8715b3d15aa306fa591b4555a0de5591cd39ca544a956cd489274e45da772d2725dcf48da730540834d2b3910ebb1a69f0d5938959688d34e72f311b458959dab5620ee53c8cd34eccd08d4aaac9f07321d2abb29693845a542bc8b276726591a76f32469f8a727c18ebe8ba8cab21c922c45190cab9d86519d1722eb10ee5145ab642fb)
(br 88
(k 9 16 0x2ab3b13908f559da0c15b3baab4c54e7227c4e52a9169bec4193d475358b91d4d55743106698ca34d2a1224399471164488b2ab10e335562e4669667683122d3aa848aac48b4c4d62e355354389117ccd55a0e8634c4897266a0df66d1063895a2c8fd4e4f32ec2fe767995c5d86942a0d2a0e650cd32aab44e8f323679a868356bd4d508d5191722e9dbd506699e6852f8853543cce6276f39c8d320cf36a8831aad39f8f32a6bf20d763cc79956419a73b7ea54db310bb4289d214d250c9aa0b392ec20e0a20d5755668bb3c44390638b344693b055c845d46439565d9392ee77351e69c97705126d502c9224eb36720dacd389ab553285dc857511a48884d250f5510e146762374b4e4852ecbf353555a0bb98a1c789315dae4419e29117621dfa2ba6149e1222e9f20c3c5faf30bf989f6bb5c8799564734d226d4ac8c418952b5a648caba184a95b711715d56d9ccec5692266aadf610ead14320cd32acf3083b6cee62957e93b3ccbf0959da0c0bea348d0e79bed761468722c9120a27e8319b2355a34438e23cd16951e6559231c479a2d2a5baac5498a722b6761e5e63cc66ce60a3543499a71122adaa8930654985941cee7e13ad58b827d76fb15a334e355a48a99cc5da4c830fd27355a9c14989f717098a357623483aabcd2b07)
(k 9 14 0x24c338f15d8712431746926a72bc8f8bf3092321de29f0e20e220cc28d368713daac5b8fb21465106f5071369069ac54368a191cf69555a44319464184498d02439260f24120490902890a32f9c53e224419a666a542052ad55784890738838cc48979a34989221a49138890bcc979ee9144b4d6e12265262f509f2452a273317a84f9c60b27122388f52768148451a4512081aac251d246460a29cbd41ca56624f0f618d1285071a1848a54246167191b35569d27620cbfa18619889119d1a255461ec20cf7434c53a10541a6c79a0a9d5b8f12442fdea82a741075d0e278cd4f543a2e3d5157982fa060a8d1393f4c2489e220e813c6a2244f166a553eb927a2257e1a69d908713c52a4c4f123e7a85198c851a1c4f11e29884ecc642514392b0874593134cbf2f9c444915459230c28322ed315798bccbf211f65ca6212b2334cce5f8f321daaf14f8a19ec8da87314fc1451213a51439244a91a425121c4a0a249893a519450e1441e4a3214d8519143da5428e2b3548cec28c918a927455317a8989c4a5a7a919a85111246c5498bd6425f5589108e22b43a594b484f779a344c5e626b3da1aac2446b228871aa79a58a1a7e9aa441e67ea7e4542cc5ee47c7aa2a0f29b27d0a6acc642830f20d257cc53a1e498a7e2166af748b4d6ead)))
(br 122
(k 9 15 0x12b0a1b064f1d14381a4f0b28650d5e50c79a872760c543065649d3d2374f35852962609f31b42eaa4ac57e571b42c49e364ae1773989154ac98c5de6334c12c428e722459af914a609631d19a2958258c5451915588f966c2e872d1211772d4c62e49e2a4751545c5553a27d3160c9e061f24b52760c745688560846d556315a1856a729d15ac12069c8a0c1e4f1d15e13e49a15822c6ab1504096213a751f58327a48812c6aa304b198915a1cb616bf12d27a94846a06731b02cdd51a5bc854a0e2409631b8392149c6b55583050d523a90ade7e25e2fe730b0854f8ab9cc6c3490a6ac766213f310f996a5215e81246722449f98c6c4bcc227c4abce631507ba8261204fb1d22aa78d627e8aa7af33e93935663215289d08dd55438e9f49f2428e8989b4a1a631d8d88ed2d054864eab1054f9438e8858878a9d4f32427b86149d0e51c74faa560846a8cbf144ab0a30be559e49598c6c4fd434888d0ab7b9466228c9f2ad831d09d984712fe922fcb20a530d052b1511a14af34ecfab387b2ac559ac7da788b1e45589cc6ebe8d98c855ad30f320e7caec79cd62e50ca4a7a98bcc13ed32c6a3a4a630b938a54c4529632d0c12c68627ea398c2c3054ad3146588a52c65a534f32b55e28d82295a7278a810ebb2ace22ecab46a8c4c55a1f2ad2a2b94f8146a73125a9abe56222b43263351622359af955a0c20546354b8a7e8613e5291b394c6a64c66a4d4ab30448a72988919aab498a95f26309ca955e27d5ad38d827d3a1e55a2b4bb58cd45295a2ee2e15a5da8c56976838d8b1262a58ad2ee7f1779a349c860d243c91b3179c9c304ad52b4e42fb)
(br 125
(k 9 15 0x1215f9aa9d10b51915579761f2a314669a7cbb5fa64698bb9e89f3cc85aee42a52423cc5fd0d0b34e2ab109f3cd3a2344fafc4fc85820d34f9e721528cd0f349cd390a967a8920a9090b559aa48d0705b34d3e49c9090ed37988b5dc556248455c559a1a74112734d0b8aac4858f327da721529271a7292369c927838d352c14448f349c4fb4d4b219e8bf2acd5083984d546a1669a9420cf31e6d38aac6629520e8287988b16c7f42e72958a828ceb0b1074a84e8f24697cbf9aca4106895197e20cbf3e8b13c52a14345982bf46c542362a93c153e4544fce4bb13e27d472710e51c2d4ab90788f246a564e13e46cc4c18b8a516434d4a954d63614baaa62159439c49104398e9731035d0d0eb19ac6df23c44e469ca4b20c10a31cd75469c673437c8a30ab23546912365d9419fac66b6104f91abf2c4b2116b14a434e17413c52a46c58c8c9fc2df3550892357e5753507346a54e23cc145465048d145e73527f43438b12fd4326aa334e17318a8f1039a2a559a87b224c1a28d328b5f52a3469945449f23e4f349cb0b4d4b3d14a42cf21454cc2de211b42d3b519353e6a655da77f13f85abea2a2a0a2a569ce49d84922e2ef346cc642ad)
(br 131
(k 9 14 0x589f6932714993ca43352a255732d1294e57219a44972811c4b19ebf4555fa294338bb529f4939fa7cab5463f4f95881c5763abf52b31096a4e7ea054a246bb3cc0fb237e9bc83525622949d11a4ace5415247e89cbf471b080cefd37ce5622dc95c9e827d136519234f8b127aa0a7d071f5cc144543d90727082aecfb2313e58c7c389621fab18fcf414993c25020cd91a9ca327ce2246fd49c85a4f4958d552a27c8d304459274188d39ac55a12a8310591a7c3c9274e53a93106256fd49d0b4f89524f0513ba4c55267d22a829631f5c91524e146752c458b54937ecac54c995195349c2c4c91a2e484a56a2858f913e4e95a752143aa54d57e83aa1653a7c3d906ad12abb93c8e62bf1314c9622173111f49d0b9695594b345264e20d237ea16b14a91f48d31083b18a325647290952fce625506518a38592779c555a0a4c2d1f96a62951624f8fd24c7ea7cfa2469f8fc145192f4c57679c5572f1)
(br 86
(k 9 15 0x51962671e44d50ec10a36088758bf4518a338891116b10f9aaa92c143c543e63612b752ba7ccf61228c51a1e2a3052b14aaaa62511218599c51a96534f99ed0e0628c95474f923b0b0ea0b1b199df335163090f951a6b1526260962fd91aac938a2b04f94551a2c53111a8ab05fa1828aa3481cd484c2c9c860a366a2c67a11b4598bf64635515207350819e53f0b0f9306068aa36824543ea12f911530d042361649d15a98fd918f910eab266073124622e2a22c737cac4559163f52743848e921c5f31510f0346b06aabf12152873356624843e97e52cc4f2484a48a590b04b08a590c548a915388ab90cc51a48427a7923642a50529174946b04485aa264a50be9a94ab142cf21c5211fa90c2d1b31af9091444f9fa849e44a6c2456921fa4ace6628d918a558484a2a1174952ac49aa523f48ea9692c10aa1e54a2291b1e53b31b490310b81c740f27b4a9aa58485d24aecf54b0929a609472ad4b2114a55830d269a90c568248c28c9584a3aa54544a899256173110991a2a4545593295356627114a3de3a40d5d1569584a44424f622d4a8aac4519095883c9d53e1635f11546d251d55b06aad324242c3dd4c2a6b77bc0c4292a265aad3989494f4954740b2872c68a4c52afd9184c851aac993ad545f9314f642d57c855a8c21d5f4348c55932554e290b4e2af1)
(k 9 13 0x81c2cfd3c45b982555621366727d4ad309f20c3e546754c90b3f44fb4d62bf03f57f3521421c9f5fb553a28c48d034fafcd32aa4285b1ac5f4690348ceaab6088594d81a46ab1224fb4d4a27c132b77888d1e26320d7ecd15627c9169a967a8915613e3dafc3da16a099aaba687d3348199b099184693ebf11aab272aaac62a4144851a0ce8da09094b496c8616ab102588a0aacea0f6b14fb4d4a34cbf282ab2067e8ab27c9178858bf4f19cc8e7a09b234f181858bf50b91aac4f8a348daa07320d1afd2475558afc17e7b58956264bf2c426cf6ab4fb4e62950b19c99a4e4cd7e8fd0f24aa6e062249b254cd2c62a25627d82a327aa0a2a60c0c5193640d1527afd4fc8c3f4b191a2a838293508d9a92b3112a095438953acd42566b054fc8c91c55e212a8722c831e260881cc47ec8d2a48d27183032472d3c66a11ac182878982751fa7d25419d828d8aa7d7eb9))))))
(br 124
(br 122
(br 105
(k 8 13 0x236bb03bcc636af11b4388aa55562164e5318da455ec90410fb9089598984914388da2747242969322967dacf2d9c91b6aa1c908612662b3757a941dc871f54621c23d0e855584762619e428f08ea7296984b24791d0c251ce4fa8752b0420d7e4744c9022babcbf9b8892548da261273751e428f2fcce20c4cc74c93b88123b4327223761419925da3c8da2a27ebb90bec3241852abb8d8998ecc50eb51134896a4745dc853225f1d45497c6c48c4cad8d65dc854ab7)
(br 129
(k 8 11 0x52a1ca7216486bead11d43ac4898a72de5660853cd4339314e50f0b919210fe55286791631b54e8599cc19baac40826e4258adcb24ac909073747a6208194a628326260ab43f99f1da1ad42ecb1a8838ab4b133955246bb24298ab4f20ad5bcbd2316a5894e4f8b756cdc8b9558ed0d1642c474fa9b08b56cd582bf0bf91a6e97a864bc468fb390b72aea228c9b60963438e94310a2dcab8d8ab2c62f5142e62c9)
(k 9 13 0x2be962c9621644396f31cc536bb1625781feaf43518b72bc17f433ba0ea3a59351632b5dc7452caf1aa28ce2bba896f17055a7eae41d5e1574fc1caba1d770b0b75a9f64ac8e87d3ed5b1323b175188d4d4fb11a3ed5b1357847c4c89afc59c8baaf314688d9ac8cab93f55e2efb5dc844de964a52f5b87da1c1f6461232d7dd5c4fe920b144cef5791a5e10c732273f9babc0b17dcfd0e1634996aee162b4911925ab0448e2e24d0eb1192a58fb52d0e2fc711569108791b040fa8791ac6ae3251d8ba8e87152c2aa885a9662272859ab31578a32442eeab312bf215683ba6517106875890b22e9aa17311626687f28d0f4314648895588872958214e5bcac1dd634366cb556304aa84d927212c56e5916f4312b50cce1627324cb2204b14184aac5768f0879c84ad7d7610ebb4e54342e4654450d5a57d76870b14195a5dade97315a821d8258d0cac9439c855ac438a8d2f4e6a31d0b13e851aed1e10661d469e0e351136c10fa38ac6aa28c9f156872dc5b8b89c50eb1a1cb43c9622552f13eb1258af2dca72544aac6a625491a1c43ac51a0714698c29c4aaece35110f4342d47316483390eab13943ab496ac4608852556a4b5622acb5262ad262b1a19fc5865228d219c945988439229ca62ad262b1a189f2acaf0a216502b508396ac6a28d05da9cab2bd9a28c870514394f31055aaad29106729c871451b21568ab2645688b5d906214ad3f9472ece28758cd5f71b)))
(br 86
(br 125
(k 7 11 0x98c4d0b0a59ea6a2ed5785c843883398ec650d8214e43d0e7e5d8508e329051d5c50cfd0f35458a126f0b578a317657c2eab1526228e720b143ce410e51c54e221eab291e29ccc6862845a90a18ce6579044993e69162551621125548d54908ee2ed0e53cc66b1b)
(br 137
(k 9 14 0x6496a55adca719229cb778842add566729621de2559fc3397e19cbf4382ad226708742922cf16a4dd42559fd6e1e2913044899c559fd4f0308aa349ea62856494b23e4fe62c9079a5bc43c9828baae2867f23438c948d4e26b6324c988989ce428a8a781a34469267d5fa8c52cc98d8871f432662509ce4226460a34912969197e2c33555c9ad2d3f9ba862a0b250a3491147556629ea65e2af2529a8c93c69215f492c857946bf324132af8abc4fa52c64cfc4767e1934960c0d1b3de864fcaf23a94bdc55c6c9f8c12455e8dc542529aa1d8248c0c46caf3de3a1ef4315eb794bc6aa57cfd1aa5aa6a57de34b1035a8ab132af78cfc5a94b1fa6f10eab78c6c42a9652d7e207371374b5a88d6495f42c245aa5ad0de2f7989dc2acbf5892224652192aaac4918a89b8bf3267b1f9088d9eeab1fa908afa5afcc90fe46d4b9aad662115a49439e90415f15a4929aaa7a552443dc87a591b236be46e8610e57cfe164fc9fa36ab7ecc5e2950a57e8af8a91f28450d542dc4c94287a58f7133039bcc56a45440ebe8d1318d898d7e428aa6c4de2afd1159ba96b76486aa1c46e869fadc20e8d5793120e9b50cfd438aaca45acc56f4b23a356623dd36262877e9bc7ea962daa19fa87262b78189b253437b843932b716e5398c7ea4e7f377889ea629ac844fca7a1c5414e4fd0f15aaa7a55e62fd9185dc843ec0c7b85398e061c4878ad0c156c290887818557bcd41f54e4d5311f5eeb72aa8a850a1e6a52d5798bf57e8b)
(k 9 15 0x2ac8aafcf113f0b08ad0d354f9094550f23064a7c8d17e2c4c14fbf62e1e4c11faa1c24306869f22a5a9e222a8bd0cfd91a2d0f4b2be1e2fdb189f0c92fe727898e1642caaa7afd91abc5396e14b5ba2ca9887262b7a598d6a4c54345420e2b5564894a86a989f29c8751d55e31b2aa17f43a59e22d45b88d2dce6bf286c92a6a1bc516f70ce4d8671fd0e21c55512789e47899c3c52252c6a9e5427f5b85aa46559fd4e19caf85ab3e9691a1ca7518670ce2ea6746a8d7e04b1ede29b0ab33b3c3384f19d56871921cc4899d56918fd78a9c1a546bf4a84699c2acf19e8ab33a14648ba99de25588d4f5aa7f0468e2bf2acf1338f12ad2343a8d3e0c69192351a1c789433f592a7182295424559278a7c4544553efd3e87ecf42a855afa350ebf13752e629091555592112731f57e2448510e39ad5e2b745c0c28d4b8f8bb52d0b9188ea474b2de121e2af0555272b5faecb1a7e4745fc7e96a308b9ea622fd554f55e11731045a1e973d5dc8dfa47478ca478ce457cb7a5842a0c4a9cc85a8d9212695087b69fb4b2167ea8de22aa8742cfd91cc63707)))
(br 80
(br 131
(k 7 11 0x1d4b525abb10f1b17624678a96a3246bb968a2977318da344b5135d9294b416a7310a63afcc636b70632ab3f516360c6af28c73146254d557bc4a484cc8e62bb96c2c7886aadcb116e58cc63630cbf17e75214955192d4dc27d2a0eaa3cc5aaf157824d7e7521457922952469ea9576fd)
(br 125
(k 6 9 0x28a514a55dc851b22e28e2a8dd0c4555e4891ba391b5dcd42fcce438bf578675dc2c22a9f2fe8e15e5fc551b3391b17f15438b11769f2bc4f857cb5315dafe2ed3)
(k 9 16 0xab23a64afd2310f0b0bf8b84f45c8b18c60bf50f4b1352aafd9184852d85bc47ea4715b182ba6cb7a5abc4b4f12de566485a95e52d6e6325629cb7a99cc438872c56e830af29d2a58b0c2bcab3382d4ca8b438913254ea3aac6caa99225a136d53f6623c66b558d8bf17eb19cc9a9fa52d6e8325a78a8e563245b97e64cf478a963c5061cd4b84d5686f723a17e61a7d1d9a827cfa8494b378a826d6b6d42cfd2af35988a32543f54e7bb0c27d1a7e8874db044dcf74799e5390e21d36b51225a89b4acf2584d57badc4587bd2d361fb3142446c74e611a8b438c11924f8877ea2cfabfaa845a7c9b3f44d4fd4292a3f54ab123a4fafc5288ebc50a4d4850cea5368d52947f4245f99d3eb79ec0c5d94b14595c0cbb9a89babc91b24bb8a834e8b030a5a6c609a645afe87152969a857c566efd8e8b6ad47b9a617ed3ab8852ecf19f885504d3176f18dd945867e90895d2e373516a5797e1e2f746e560e6d52159219c91324bb45d144fd4b27f619a8a5cadaa17e2fe5663a2bf6624a4586628e9cc98875246528ed2c324e626af7069ca63a9aa1c64ade964d4b716ed35dc6c2bc4daed322d5aa1d42dd76999485f9d45a8af34cea998ebc434d6132a563dcb721d361f57e2dc4cb4e625d45f9162fda69917e21d36c18e8304bf3a9aa3d1565b97e6d132b59ac0c23429e565fa54578af5f9d6621565d95e5f9d63afd1fa69ac23f4d31fa69dcd61328fd4486734c6995f370c945a1cb74d8d322c7d182579a650cd33f5171d5fc56aa10ad31452ddee4d4b78193f7e8d33c450de269a163a670b7a586a8dab78181ee635ba14d578881a9c339ee69adcaf7ea4422caf26cb734e427eb24789172dc69a945b8a569d5e427eaee7b13)))
(br 74
(k 9 14 0x9f2ecaf23e3de56ab0fb5da9440c64a8d7e11f7bcacc9558bf34cc91930719afb5d9c43dd5612d66a8d7e424a5cb48fce42357e48e0e899f6cd5785465b2344cfb5d992810a31a6ab2ee2a2bc5195f1f44d9af111340d09023d0f038fbc66a41c42d5f1f1a7171f6bb96822d1a648f126d5f1f091a1d175d91769bee2ab12421226493e21d76b113e6497721698c93ec2c6af0d67daee5a1e2af2c62c6aabb7ec8e0e0ab66afc282ab7e9e291242484fd5f8aaa1da623de2485f6bb1a6c98984f992326aebf1e227c84a444899d5658c849e3554e57f0304e48355b357e64bdc4e51a9a8b1245fa2aefd78abe3f3d15e0e230cb48992d83bc576139859fa69abc4390b7d826cc28769aed4a176d315e2bd5650d0b7d827cbf9cc5da61fabf22ed35dcb411b48cd3aace4ce1246140d0641c9945c5f923839f6875da35623c47ba061ce5a71206a7069a1d174f841cff5112396a6d4ebb23640d3640d1b3de1621da6ab0fe6981fdf621eab1b34ce6819171039c8e269a1d7611346e8669d950ab1648538ff1b14f031e2f710a3991b4fde207da4cd22ac873092358c6cd39c99c4291b78a060bfb6c7c4dc1e964fc83a2e4790f1b40cd39ca0c34e9a21c6934e7226c24a1d620878da6de2c910b34d326794e2fd1729c85c1ce606d4cc1ca74d95726c45d7efb1364fe170743aed6b31)
(k 8 15 0x13ea31a627de2af08540d362362ddee91538d510744daa9157b245f9a6648d33250ab1146819395790b7d89c904b72c5a6a513e16157a345590b579d4853559227c42d5efb2067b94657aac8b96ed3528b712d424c61de9618d0b9fa8c47d1742e9a4c89b2dd0b9cabc4d96e8e99252c853c87722e5398d4644c9320c7355439a165b9dc418a36498d0f1b22e5396e438b72657e2662703099294c65198609ba6db4aacd6061578ea64958a364b544d65664d8626f724221d061ab1364b4d6a17e041a649f8fbc56e57b342dd0a29c89addaac90af245567d91369a967a89)))))
(br 129
(br 122
(br 152
(k 8 14 0x45ab443ac458c9c2c50f0b22ea58cfaba4e858569e485bdc9093e61a169d0f2b12aa49d0b3cb066e2169d3dc9386d85b0682ab23a8ba364adee1772346c5dc5e4e16e8a8872de3b4b15b37a185592a36a3c2ecda2ed2a870dab785ad423447a163a5d88b3dd6a49d0b0bea1a2cf7569551554bd0b50d331d1234be6a93a8617e16ad26eaa92791ce53a10aab08745ac45693a1e50a9f26582bf236087a5a6ec1045a1cb7a5c75170ab4386d5bc6e86534a6b045352b1b9394911a58964559b495a88a3146750f75f96e990da4aaae16c9095106648bf0da875da656a568c112abb1213dd828f5292109923495aca42bb26e1327990ab413a5f569272b582bf4f890a7c1fc6b36a3a85a1c8ebdd564741b53242d4a0fb1d4ea1ca692f8ebdc4e91556afc177374694b5ac856ed3)
(k 9 16 0x1822944d6b227e86c19cc6c27cbb2c4c19ac5c69a6a34c146b9338fa22c6734d7e811a65fb0673230274ee206ce45c8d62081266aaa1a5ebf2aaa1b4c3e8999789f21e86c9608a517eb514369992910995f99234e9e52e86c19c89d25ea19354beaac114a1271f50e44cf747a94a1aad82d30539f5822459ec9a883dda63057eaf92717f23438c92fd9e0cf9ec9c85c8d57571a63dcbf85ce448d0e48d62f314a21cc934c21cb1a3a16ab24ebf60851aac60afd9f43a0c7410eb130460b4e46060cdd7e156671e4c1438bf69c8c2d4d379cbe8234d370c9246bf60d245aa8248a5673150b9a484dad4ad10e5ba949d2c846a8c9f19e5b8bf4fab44696a13e5923da6a514a953084aa344f8bf2d4d38a97c3f8c94584ad0d6a7b11e2d4c94a91748d16cf04757e9d2559f513885052aab0ab4ab241654ad3488b52aca70b94f8d3274515f94f2308d2757e325565c91349c8bd0d6acf08d5596a69a95032907b5882fd9eb74e85a9a6b75288d1fc0ce8d9c85f29682cf558568d32468d5da1cb723a5dafd361fd2715a5594ad3067c9d562657e1565fc7455bcc5892352aecafab51a2ecad69d9cd657c9189b234b752c140a74dd3b279189960afc1374f53943a957627d5a274a55bb4cfa27d4126eb5176bf09f2ee6e49e57050ce5d93ed30b79b8529573769c549589396f2b82b3d1f21))
(br 137
(k 9 17 0x2d46999c911055285a9932919321678c98aa54908cf828cf9a8cf19f35294d58e8a58bfa1ca452e3a5dcd464977378a8c13346099f0516e4397e14e5bcfcc133e5614e5f90ec133e6b1d0bb4c8a529c872fd825843e9514acac43afd9f2925e26cbf2565315aa840ca416ed33c63b3f0bf338b75d922cf9ea84305565f8cf3053d0bb19d8335828545354796e48976cf20a0cf474de6aa484da3c87156772feaac194821e6ac10679dc87a0ad423f553a843a759ebf3c63a2dc2ae8f35051d379ab06c32926a116bf8e977498aae4a488fa7b4117e649a62fc60b4d17498e85097e55a1d5510e2dca1a1d7e69854c6346a2e6f498a853b2453aacbf142b70a15bb4c19e82509a6a514e43869d553519269d24eec11922344ed0d5611b435f8915052acf948b0a1c9b34d351a611a50cdec31506721c772debecf90ab4568a5c745d95a995a8454b560a6cad0ada1a9c2651250ca9a873756add925444cd0cfd2dde22c452912b714a50aec24499242a55bab5a62ae54d4b55cf729cb31d1d4bb0ea2dd0a286a245686c9143438a1a96a9a9d6ead17656a657e0eaab0595597e9d2942fd432663ab51a65bb243a96a2aa9d5f9e2b90fd5f848ac5a619eb7649f44c89b2dd922af1d2c33523b43282fd55860a9c4eb3c46bdd7e2dda634c991a6a19faab14eb778ab4ee2d4a5b24bf10a52d442d478aacbf8e993431724c9432e5562e57e2ad4b115b0cdc5dafd43350b7648a53e855a3cb0a7ab72fd42d317e284ea14ad3176bf438b729c4d99cbf122b9122304ea8955bf4da15a50e82ab099568875dad4a58cf5d94356afc15a5fc5686545154db2450d32f11920f652a1d7656b4c439590da78d1c19d4f41558bf67bf52b31)
(br 74
(k 8 13 0xb9505490b15cce4a4c1485c24648833256a5561210eb909d4fafc5faacb17ecc4256a14f55626c41cf56a2452112341568829fa2b5a7172c6859394f5fa8713d7ea9e460cea0aac2b6aac90874189b6495ab516a19d5a2d6673dd56f116a5895ad3989ec7885cd04f182869d54910d52aeab41848ad10e5397e3251666d36423c4d32ac85b245390eb524e9c992aa9fabf98a2455a0a4c59258855ce455936449412c55b3714258a829cafe8608d33aac1e55ab1cdc50866a34a1b0c8c22d625cc166a4c498ac5fa27c1e53f1709f569565899da715262262fd50848a9d56292fd8284c44a4ce8bc855a9f69a94948bf2d50516a5cbc419d7248a8430d6a558c35f9c66a2b4b94c453890ab4cea314e21c6729d7e8b468c91414eafc27683210d55fbc45c8f19ec164e4c455662bf4145cbc5facf)
(br 86
(k 8 14 0x12328d425a88d246a3649e2871e245445697430c143962fd64a9c4c96211ac143afc909e20f24690ad32d535988d3324b511d318cebf4494b162c9162d3282bf12f54c8da5a83218a83cdc43ccc541292b14854ab70fd1a70991851a362a48c8535469a945bc56821fa0ce879ac8c8ea1289135a08bfa4c549e8d31a68ba4a95423f5352831514969a95620fe338fd45a8433aac42a2ac927a1f65e1e6a558b4c2747ea2cd344afe621e423547751a72f087a187ed262f4b0ea19c46a2d720fdba99d0ebf6084f5fb2327a5f8bfa2cc5e22dc8a94a2956ed30f2ada6a2848d1e62a45535608792854b370d5454a5a4d0498bc6429f)
(br 92
(k 8 13 0x8296a58882bf54a8f136870678290ecf11a4e94a78adc2dc878e867a34ce2dd062dcabac2504f19c983353aafc23c3fadd4224e7ba6e8f136875a82766ab77887ba3c7b99ab70ba7e87ed5582283154c4aab049e870cd9aa2a2349baa891a63352967a670b5988872c62a7f558988cf22c8321eaa9d0b73186722d0e354ea9b019d1b5560aad7e6d060ad4529830547842cfd55c8c85a3ac10c14d93d7ea950e0b70528433aad9e0cf2333cc15fa043390e8b8a53053d48d4230428d8219a6791cd43c9625651315558ac93148ccf3578878cd433a2e4f5fb2308d1f693151497ea944d8458ce8da0815edaaaa366ac182822eab310fd9a9aa22c9d3f60a8907523516554f210e8ba2cdb1511619e2a1168d8282c737b6aab3542d273ab057e9f)
(k 9 16 0x3c406da5cac9b5bb2422a52a7d624f56ed309d306aa3062abf0d35b88e9fb355557e1554fafc21cea0fd3ad54daab6083cadd551a715648d35282ca3ca733cbf17eb7192d31465b99e17e834ccd4555ee3250e554c32657e6d5a820c9f5fb344f848a42d35ba943dd02828a0d36422fca513252adc235566d0a35fa0506b59ea243051a304ea4e89b3350a274416564d97e8d16285459154247b97f1d1155897ecd3684299cd3304414b121d36699fa8b5286690b050d5a0885829ec2429f42b045f986cf07911a8b82844a7e6f1505b4f84dcdc5bc14ce26d1660858a7cb769a96da4542c4bf8ecd44d6464259e52a044d582474619367eb257e8b328a51365b9fb05454475295fa045897e4190564a2c2c4fe2fc8a9fcf214ab10fd44afcce2fda6112bf45a7cfa13e20b4d13b353f54ec314d454a54794e28d9e23a8143ad45299e5388d26d0e21282a3ca7368a54fb04224a53c87d294a09e4f736adc1f5923053e13a66a3a84a243ea12cf40866c151505593f27a0c24304e71d36afeaa2c4872945fb4c5a9865891d5fcd421d625fbf48a97e05599d7f15608d32fcfa2dcbf17ec13a843d2d2f2c43066e78c844d982bf42885a4e5bd3469962fd242c152a7c5a8b0b4cfd8a92115747bdc7b9624d9a8f7aa88b29a7ea6c3f63a731f44c84ea6c7355d557e6d988295626719e52962832442d47b14ea5a68679186767a04618833cc915b8b4a14b598a4629c55922b75282464ea723433add9e6d0fd829051ed0a6a87893569a16620bf458cefd34e461fac32dcd352a7e7aa1))))))
(br 79
(br 144
(k 9 14 0x3cc2dd0616ec92ad0561c6c20ea64f5864b456bc50579abc56a4e4c616a322a3cd4a11258a9452943154a89d1e335454d50b150a945894d6a8f38a8b72c54a7d0a52855e5897e95988951aa52d2b31236a59e8356974d1e24aa6a2967b6acc4c12821e697152528b8799e66ea0a955ad30bb49d0a414939a7153e860b4d4a17e44a2a52c9c2fe2a448b12ed4ad34a869cdc9a91f1629314a2fd2abb69c5c2c4c94a842b05122ec534994ab4d7f2798846d428526a2ecaf938af2eda6950b112a50aeda6a59e8a346c3c91a50abd0b14657982529432726e938954d62e3d98222e3066f618a852e3e2bc5d4ad356bec17d0a4e85fa6a82a751208d82b3466b543ccce458b714ec38d866c8cf35da15421465795446d922bcd346d633105d9a66d649242c5a6579315d8d310ebb3dd44a114622b1f2855e28576cd4a8950a334cbe348a157cd48485f98b5434cf3988d315568a31068b07969adcaf14651d5e0f3313ed7666a545195e1e5a6ad0c318d0a28e9bb0cad459a63cc40d8440d3441517919e6855d8a6b348d57a854b1920a14a60c16361771918305798bb272235762359a6b11b310be45845d5e631908d578c15d89d292ad2c4bb2f8165565251b6766c9e4646cbb10a5897660d445da2f1905f9c84c97c60d45e7277d84e527578f35ba7415679c66624c53759cadc9e460ab468f36724ef33ee2aad1059c8873cdaa0fb390f2d55d96e4a4f356a949ca4e568692047952b05a6f5)
(br 139
(k 9 15 0xc9163317ac8c1ac93415724c4a156bec246c97a8649434b2c4cd0a59e85f29562830a158c8e3215a2b66a58c55197d815b3d7ec8c64a0af5139828ad468b92b66afb8da2c15b353f6461428aade962dcfd838f350c938cd46c8ca192791b2493c15ea48c833cc414959c93d52de68d7d9390812b4a1528a1205aa0f39396d2b3d2463ec5894252d0e4f0512350b34294d54268620cf37da3e0c74348cf350d2e32af17e4d6461c5150a4c14bf5c8b1568a4ab582fda5820a7d8d8ad17e7d1931fa5bf60e1498a86b9a94908d49cc64f23415ea4144ac5452d721c513351127a95a60a347a8a59e9479887ad0e93277d8fb052ce29d5f871588a597e41a75722c450e4f315697c5c93f27b27988c94889d0fb2a9d502890814492a1067da05725687920d62a58ca8c5f8b73f54252d464b5e64142357250bf6461b4c1173351822967b277d90511b9aa4efb0b39834917e234a6b26cf3193c8dea4c4fb28c9f8f62845090258bed4b5306b5292a5888525449e7a213374b696a550bcc3252a1b5f649e6249cfd50c8e32bb22a425394568622a954c47e8959ccf42c6722141e6635d849498aab646295152122c4a18aa548a8b13067294ab47ea9a2b4b8a854d52cf696304bf29427abb52a5452ab42967b050c915e5d8369056251c7d5fa86922ecad036d854256ac4a9a86bf98c55f60da2fac4891f6176fb9f91f918b198a5458a62ad10a5d836a54d593879214af12a91a5a844096e2ed2a0f2b15692710a1b64e5dcf41846d4a94d4dcf251d0f4b50a9632d3)
(br 149
(k 9 16 0x47429cb73c96228441942b966c64839823c4a14a8f128507668a115a609e4cd3a87ab24f14c895334c93c42852a2859b19a685895af112a5899aa1798b129acd558b91431941cc182c9c3a94a4a962668c3264569ea4a98d920890635c9b45b94ea5a59e4952c450906cd8c86d1720ce9556a246a8b93f5294ac1de21b4c12c43699d562acb9106b70b745a945b9627a8b75087ea2c9ca3e3e9427f5cc1c4e5727ab060b1b1313051b0fd3c6628d866a3e7f19a3878ae4bf1eaab15628278c1447a3e66c669a3c4c9132bf2168faae628908382a9420ab93d5564157ec193849dea4ab2493afc5692af105f8ea82d2dfa2fc5cc164f1f1278283abf5290fd5cc15e249d7e7d83a8c286320bf8c9b6622854a60875253373c4bf17e17e751299ba954319050c9d4a608952e4a183c1526294c10f12fce24a841572bf3ec1d46213194fc414294c682a8632a71314a8f15c8f150a1611a78a0a98a544687d82ae45160a12a7541696a17ec1e46bb)
(k 9 15 0x414fd2471509eae646f1246828a119a899689520ab916191866a26c6a1246ad8a91548c27afd9182d99c4696f6379a25e2af03c6c6af419862ac20a67448b960afd464142b53d55a0a78d8de72712d5585ca260a1068978c6c6084555649e0ab14a846e6291bc45fa7b2717e5855f1550860bf460c9c284b1b4a821e66f1556b4c224ad939312e46d2263646c2e63693c8e0a1a657a62951766993749d5e2c54b2fe62a10518da46d84a64c4f1449275fae415ea1b088d9fc8b28cd32be62ad8abec6695e699764a4b13064e2eccd14d2e2a6ae499b399a2656215669d9d3760869cbe6327858a7a87390b191aec4e4a0aac8d4f52f9193d79c9e3a13d949551e4429768d98c8c9883ccc582d3262368b92c4befb1025887960c1636f50a5976b94092250962244b0ae425576a110b50b3455ac67e3345ba0c48eaea30951725095a75356962859aaf05b90e8550b4c3daee12112af262bb112d312a5dc8c2051298869cc66e91d2c34e1621ca79188729df73f78828cbb3888d255e228c8d3349548ae417d46ad106519a62560a33556b10cd3190e2475720a26e3390e5d3559b6326f4b578931573394f233cd7625e5892aaf0855f9628769a862a244b1085334bb3c54e0ad4299b430cea1ab83a8f12451ab911a2ecea42a8458ab62a5bc4f6df432ab3f16f4b0b12ecae78d5e625f0b73a90e29c3cadc5b9d4ab14287a5850956859e842a860a142af2dd9a8916e6694719aa3aeca720ab750818d9a672dc31906875c88334d0519aab589b63719))))
(br 74
(br 139
(br 105
(k 7 10 0x1f64c5193694ab113f27afb4c49f86a9b663195893d4c4589aafb0fb3f5626ac654abb0b52c6721f691a2b212c4498f73156843c8d151133d83dac50f315dafc295762628a94abb7d82854ad52c6324c446a2496a42425215692d485e62349d8ded52c672a5056a96a62b51a58c563eaf)
(br 140
(k 8 13 0xb52fcb10ad5397e7b1315f9313ed4e89162a50a5a7686cf14220cc95a95a29d628b08d569921aaabc7cfb19293cc57e2b4c98394a4e423cc33f286294918f9434b17f2767a8c24cd246931588c90832fcb5499a48d44879ad4ad2ac98ac4f606f2348345ac4ad52849e9a9ccc4a5a84308e7132962b50622c519a4735fd0d9ef70939cc468a56aa8c909fb1319a263517b8d5164b193d0e8e3ec2c48d7dd4c98a3e2c458a35f7230c2488a533d0229563439c850a344c51a29542d5142b179abc968a14c51a4c5aa2bc8758850a344695ed515e27efb4c50eb1368bf29c5fa844c57e47ac4f6234469aa58bec41a62235427dabc988817d8a6d4d42a7528a320caf23ca992791a2731045a9642fb15e9396196a859ebb)
(k 9 13 0xf72ec2d4d240942558912848167d942b4bb5f942d516a15afb8d8f37b8ad33d4633cb5226bf0b13699efb5d8b53242b4c98aa8c2b4c9989eb1b16a64a0af7a19c44e5291922bde7219e87b3545dac6922b53d17656d94d50ee56ac428d925dafe6232464a5ab10f7290f65286acad4367d442ee467d8fb79c847d8d52c65a33c7b1a4992c56a54c1b54e51b54b164cc5eb27051976569c42ee0eb15f89c976a5176b90ab33907418bf5dac60a13d57a945d8f39f85dcf54b1317e2c55e2c5770750bf42d59a2a2f54c46791f1b398a8a62b57b8799922955a66a9c1cd3998afd165453120f3919e831ea3d506bf26219e734557ec9127456621eebf294cf90ab54644ca8c1ca1bd531246839212c4594c258cc5f73925a4a5424e5621273e91ef513f9e93f49e92fb9092722a9cbec93cb662f3578678cfa8bf41b51e4387d2c256a964667c8429caf1c5fa246872bd495885f95e43cb6a2036afccf2be5b5150c1c8aa5222b495882474996c1ea2043bcd4b3d90bec4b6a22a32d45562034a9caf36c8d151625395ea51f6348fb5295ecf90bd4839139b8af46ca4c9e461517ac6c2c9629a9e721455f6264a11c4b117e4ad5348cb13cdeb5f1eb2796cc5768d)))
(br 149
(k 9 14 0x14d4c526b50f13dab43cc499b662b11762656a17246bdd560b629ab539858c65772706f20d6227af133556f73d91928c66c6c5090658956f71472752a3c3b9093f60e4647b098a6d0b96838cc61217250a4cb1ac5fb075d828ccd8cd341ec6d8ccc41ed262b4b11631f2853139863264c324c6751c1e4e0fd41c7c0e67b1a4b9336334d0ad2d526648a69fb415593214258d0c4c899789fb133d81d527190ab7ec4cdb317bafc262f1648a8942c9838cd12631bc4a39f849c64619573110a414992ade266a24829e2668cd8f8c93c66223461bf543072963641519232266627333498bc43363290855c667e2d51917e5599273156f1989b44c86aafc8cb24e6465317899a89295ee284f13d509066d369278c643363230e7e0fe2ace649286626d13b334b21ccc316a5f95666d363e1326192662890ab39a945f8b23c5050b139afe3e324b52a2bf988accb41fe5b491e65660a18cf384cf4a58b618d7f3150c1e4e2646a9321c51a48c630c699988990fa8d50c1c90a324fcfd89878b5450b347d919ec0ce814691b4b5272eaa6c6448cf658cc6fd50a9576a70a71e30751856c642860a2ac830d2bf8ca8e4e28450ae464ab44588b5c986b51194589b24d72f109398c8d33aae36136308c92d4a142c4c368472fc5a8b95fd0c1d4529728b41cc49e15a7517e8b308b97882b91ab950c65ee2265f907190969fe268ccdc25a52e37538cc9c35498a355144e5a1426324e3693c1d76cf)
(br 140
(k 9 13 0xab2c4af29c34992277315899c2ec5dac51e93156324c66686345afc3493158846aac21e6221c699fac50624caf0af34d1398ac5e6142930f30d39f84745a1e62b15d814ef3589573114e5582ccc562870bf5888b0f398aed4e69649b43ed6a2bcab418b52bde61a67b8fb5390e93568a317e3ed3119c7da8c7d9cd4f3b14e8b64a24588a76495a3ecc92b447bcc30d922c5e6569fe4e1621633b56afc5587da6339355628769869aaca144c5591650bcdee2c466a848f01aad39f9173158a1c1b6620d3316aa9d767b0fb45946698631f75319b23276d3578669aa142cda3abd060d358a2c19e726aabde61628b2bd5a11641d1c41c9c31cdc16469986627da1c205f618cf350a9d76a50f72bc7ba2c919534fc34a2d6a4fc7dd4d5e679c8b5052c7daa24f539d91f45829cc74b14e8b50abde60f2f51c43f91f5195e7b984798499ce367b841cc51f518612a66aced5e69568b51fc8b06f4c54645a6c519a4a991354c8229df673648bf3ec3494a4c50f232364fe274702bd4cd59894257898c8c43bceae21e7f37272a69312864679c9d76cf)
(k 9 15 0x19ea330c5596227aaf52b4c85a362c4a56986322c5a96252b4e728311b4da4e24f31859a6c90fe458f14155e7b833abda6f31e6324bf14e5f9eca533ea633cbf1fc5299f1b14a324bf67a8c52abcc6454a545818d4aaf22a3dafda6ad14e29cf61ed0e0f761918d38a8a109fcf50ed35289b94f6117f5715e5f8a12351b53a649e9e24696a5fa1e622fcb52859e047cf4ce334ef3f176cf0f1579773115623d6a4f543351ee5da6de634c43aec699772333d150fa4d9a73d0cf5195f2fd7655cbb46d36858771766aa1da7316494934c678ab34d4a591a62bd1b67c7c6487b7883cc45d5d1bb28f3aea36be2d4399375da366a4fc78bde1651d573dc2fd32559dda73156c4c19ebf3381dd5f2734de6186a30a38a97f2734d921b4cf10e53a94678a543d3c49cda67afd7627e9abcc648ad9a85da95a71b9e8c908d9aab42b5a737045a3765568bba8879234f32ee6a2b443aeda7570792355a2fd15648772b5e72798bec11b2334ccd5791b49cd35a852b4c34d2782ce4a3c6d0619eb52fc9aa4f230d698a2ad32369aa4e2fc93295a6fb568d312314e2bd4d321332334daa6d246828ad699ecaf937828870c7277d8354c28769a940fb52cde0a2fcb589b3d7624626b2313f46bee26af20a5a9132bf232625287f67cdc57cce43cfd1abb1565aa62163497d8cf82c9c2bcb58ab4de6f5))))
(br 139
(br 64
(k 9 15 0x2ac27279bf48d10679b4d4aaf24e69a1247c33a4e6992734d9249cd379bee42b50bf2d5ee24ea72fce620d1d10e7bbcc3367eb12fd1620e67cad1d10739b25463cc294d579a3a630cd79a3a8d578fb2fc1ce3eaf698cd49c630fa4fccf3ed07578af29d4a8d3f4d35d8469467ba4eb119aa58cf7ba4ebf0cd27f1341dfa41cc922683c7496a4e398d566bcd1aaf0a5c7d5e5fb4c9692d9f93f33ce2699fa33c69a95f63f60ebba4a842ac3f65b137b83559aa1295161fa4190ea508d67a857618c6aa0afd1291f7392287eaed399ba355e10e6313982bf49a9398296a7151ae45395657844afcaf4e85d9eea71a6ab11f23d9ea30bb3dd4e23d5e33d46652127b8af28c7b946638f85953d9ca4f817d88ea8caf47a256a2bc7b41c699393555f3b17c0da879f8bb839c56222cd33dc7d91ea312328c83234d39ca3a4f5e6af1a61aa8751851b5423d47395a8fd1e6d50f7a1943a489dc84b17dce55e11a69ce4d50a721e726abed7665528b514a8b08752aec272b53551eaf16a21daa1fa6aa1d4aa35c843a8c5f851c750e4f23a58452d34d51eabc13d79bdcd352a14839072948494b4b578bf15ea56984f55ea57b9cc17257d360a534b133d6a34cf3474b96a87334c79abd4b2720e5395e2345a8e246b3d72234838d39babc4695331a9d4abb50c64474d596a0a28c829565a9931b20aa1bdce20a5c1ea2b0a423267ea30d5a88f3b0866bce42af14652885538a5c74c957c6c90842a94a5a0a64b3ea2f746814af719ea347cb4519e73d3ed432467d9e63ed23a1ca42bde7212467d846abde629c1d53246abc7da8d9349939211f690abc5195f3f14e5f847a94a1b3d461e6fb2a282d0d5f270b510b1347851ad4af2565854d41a94b1a1bde32f5)
(br 140
(k 9 15 0x7995aa52729111a324e666a842e467afcea2c5225688933d922ba5fab4c9848b10872be6252ab446b2642a30c92b4be44856c7d4a284912b60e2b54e32456a4d7e0e31f50ca119250afd9e0b1295f6911e6a115a649e70914a28592798d51ec8d2955b2157d2c24498a354e20e98a4d620f7215688d244b12433116214ead27a9c99642fb5285a8da930852e57e57ac482a4296a344b51acf14d968cf29e42a550aec58942284ad142d514256ac57e122ad09156cc56e112b752b4c274a52b48d0ad3892343091296c2fb15e538c92871d43a869614a911923090a5da867a324b09aabb1aa42bf6260938e976a1668b515e5ba0c348585f66552942bb16a6ab247a9752354a6aab64235441977351aa8716a33976cd0bb529aab90cd2163a64976a10836aac290bd44997610669a956e3ec8553ab5633f05290aa30912c4a5478a550852ce663539589aa844b53d4fd2150a94429473249fab6c33189931139a9a8e256a1a5a95e617e93122b733c988d39ca944999e184a15295c14b65988b59a9a42b5422dda6126ad5f9ec508aea153998a34106a59c852ce44294a7a8f51a641a955b5d988ad2733f9aac686f7)
(k 9 14 0xb52445291f3ed6a2dd9321095a3ab59a9372fc8e9aac95b9a62dc7d99217f219c9215d8bf8aa345d879976a55b8832ed7ed33ecc43eccf3d93d2fe3a4acaf2fdaa2d4b11eebf25633cb12ee7a2ed7f353888aa9c5190ec114a67aec5da2a3267a2ee0eaf0f74559220e89d5d76bf468cd2ec52a126d0f33255e296c95f977497e85acf48a8859887d5dafda6a10f75f8a1679aa2fd622fccf14650b545fac66a2c441daa23cbb52a8428576bf7e8bf1052c55e5fc5457b34508f31fb13438fb14307579054544165a8aa857ebb4689c906b12fd6eb908aa355e3056148490a7f375a860a2a83a274b5f8891fac1297150b7909fb136485282baecfa98c8484a2b431214c9aa5891b350a1326c2fd9181ccf6b12628a8f74843c92146ac54ab72627e852ade43136982c9a60f658d8455d7e2ed3f34d63319ac54155621547d2ae2bcc1afcc42c6c2144b19c9e6a5469311f5a7217dab47da0aa5856962c99fa367b858cb4354b18d8d52c65afb4166a0bf8acc457a962c67e7bd2414abb969310715dcb4da162bb162f7a4d443ed2248d622ecfb3de63350a72957648d5a29c919f6af79c851a1e737242a1d2cbf252988b18a848a9c46a64b196b2458c156ef5)))
(br 140
(k 9 15 0x29c2dc98a1c5b9e4326628d0c9226799a56e894d8811028920c44b254633c4499e224cf4fe72672627daec7dbcc7d820ce512c953ad441976798d52c93f27e4c48f4fe726720c5b89343aec6aa468abcce2b114e5f8895b8bf13cf16794d262a6c6c91a3e8d9ee2c498ad4fb9fce4ce30c9fac50633c469073116ed37989cad46564a740de419c9e629d761ee811ee5b905061dc871ee8f2dc9c976a3c6cb209f9472de37395a9a6671865b9a6f31ee5789ca9a42cc442c7d6e8344857bccbb14e4388fa46f35786720cf35b8fb5dce45d8833cd1ed532a94186a5a3a6e30e7e7b8cf2fd3714aa714af72c82c59a2bccf52d1cf7418b13dc33d6a529aaaf79931334a519e52d1c4991a5299f3727ea75d85fa1442b5592a103d91a58c563e11528a1c9f99258a9df62d458cd4d5848f710f1b0870e642adca215f428aa51051428792aa1d6335192b516e4982dda76555e7628c58c4d0e24de7150b721ce246b566222416e4991b652888358cc42ae5143bedea2249b9aa790d32bab2a34a20a21650e79a34b79e5633122a419a71f0a2438b153bec4691557a854aad)
(k 9 16 0xb729416ecf8f9f6b50fb5ab247d86493729d76fb176324bb32c4c455925dafc1767d2954e7bcad1a324f31762aebb8ac4d3621c45536b12ecbf6989b4748313f8ebcc14f3f89aec33d7619ebf26d0a48daac99ea842fc6988564add3a16f2b12623b1334d6e6199c5b9328304cc4d6e69b256a0ce41939476beb52dcd35285f9e29d17e1365fc54d569ac47d843b04b71365baeda6a51624285ba7469ac5aac93e81aac99ea565fa342bde64f4bf5dcd4649e615cf721c7b99c7bbcc42b242baee269b079a951e3250e5fb4d43311828a94a3048d296be2fe6a295151352d6622fe9a8a94b533cd6e14ab76986ad2561144b0b045256191a942fcbe60887428735a8871cc5f97daa1772352cc4649378a94b1ef3716a789935f988a12de5bd65abcc6469b1315a9232c3375088d48d7f3508ecde6252ca5abf31262a5c55924544fe6eafcc5e23c57eb71312c4995f87d08d98a3ea55bb4e2614e4e50e8da941ec5757855cf346cc47b43cd4d37dab4578b1294a75d8870e2a75694b11f3719e163374791d98d44a5a6e0f39fcdd1e15a418b34b4de62b75a898c8c454c12c95a5dc4d7e0c133d77370592eece14acf5bcae0a2ec5d96256cd5f62949c9061eea52c93779ad44e8593cd4ab71312dd324fc304d59f9f43eadd4abb0995f9135bab5a6f5))))))))))
(br 123
(br 104
(br 121
(k 9 13 0x47ca513223e7323d4ab719a27586b312585893ca60e1664956267a745994b2989852c9c49d4b2116261c9493c1c294b392c2c2b4de19ab32c4fe0574dab43facd9f139ba845b82764ab115a58c453647c58c9493c842dc98b1c8f92c2c2c67e4784694ec12c446916b78fc454ad316e618b319aa0ade3e19a96adc14ec39384cb3453942c35bc960e858b909b9887f4989324298a352ead2162bf2513ac33facc11a992b68a2cc504c39fc850a47cb39430725c8f8feb30a161a833f92ade26f114a2964216250b0c2cd62cd19e94841ac51e63a944a92e25d4ab9928132cd2e64ab71730b1865387f588f15b89325d7327838b1182698b15b84b90ec12c64ea504594a8d5b8b323d62cd2520fe39a9e6e2cca12952ec30c14d82368a8b528b72952eb98fc147899e5b96224448b3c48adcb1938974c478adcb10973c522b30a125d5a59b3e2616f2923c1068f58a742f885479a6c712e3988f275622a7295bc9c4c4b7378a9a5d9f13528b10949e285988b333d22a110725d4e1fc41b3c9759a744b8de25d9e0de8522c67a3e979491f1164b9bc4bb3ea6a56189523f070834eacc11e730be47a748b4688f41a94254a54585987598a4e8311647a353acf19e92a0a30d2a47d130c254d2b45cd2444db3152a5d7319)
(br 86
(k 9 15 0x8d89cec44cfe97a4c4d90e57c2c93895a6e1a0659abe48d12b2b9f29b89b3c33cd612eb78f88709b2e4ea42d0ab725e5ca4c5caa620c974aa6acf1064b91b83a2e31c439bcaf85a966245c4188bccd2e528a5a9adc838b94b94a93143b58834bc8ba35261d4b90b7aaa44a5a9b3e4e173310b748894adcaf52a84167295b8b98ba5c54e0e8d94b4de86244a550859623314bb3e2719059c2d5e5887b2cc25cb3a299495166b14384ecc790863a7f3b94a1c9d92f94c9c2e50e25cc72be2f1918e57c2d4a14a5ca5c25d724f1195ca266f10b89883994609d5727f499190653f91a3f5194d4a15993546498a6afd4bc4c8c8979fcfd0ea89a9f190e68d49ae42565244e864e43dc4e6a2863d84e9d6a731135a9c4e324451722e8dcd5faaf67bec2f92908d1a52f0d5b897a4d3625d0b26222e9da5e1a4a522b78991323f110de8fc5c4be2285cdc9782bd362e1bd4e40d135bca41bc731ee2e8583dc4451c2e76c752b4c2aa0e256260f686a6caf97895858b944c871bc3d9f289846d7e0e7f27e465210eb313fc2c92885cc4f94d81450f0725d732f4990b0e6499070721a81a5c0de50cf61eceb0310b0b98a6c41875516a6a1abc3aa322072f92ae490a522423e45198a1eca485314ec598afa9ca68a2ccf9116245674792c4d6ef1)
(br 72
(k 9 13 0x2dc5bc5c5b99f130b744d171665796f0b9282356e61995fa0af92c2c42d0d60a4c93a26cf2169490315f0b9286f0eaaf86b0e6ea110b24f29528859827f25c46b3d7212644d9f353f42866289c2d6645c7a94b0b1177eb3d5e44c9cc7c5995e2bd9f1b23e26acf1fe2615f2783ca45192f1fd66154652727557c3586fb0658ba163d526538286522864b17093a3e4b0b529130878b843a3e16a5599270a593ca43998f1724a7a9253d58f0b15f7c8752947c99653134356ed3050e1b2f42d5e20e97a16b94982be4f076790b2170744c29e5e378fe57c344bc6f24eaf1fe1a2be0e89c958657caa8b1cbe4b1f42c5155594a5a2844e64e85132cd92c1c13241cb342d1652968f92bf41166b3a7f4792c4c9c97156493a650a143071433125ceb0d5bbc48392e21697b356627a854e48ba16cd44c4e62eaf52893d4c3dc4c3a94a24aa189acc9292a3ecea46ae59e19449e4a7e97275063938f14a626850ea3c507539660d23aacd2ecd0ca20e364798ea55b8af0f15095e7b0ca54c94cb52a428af3aa5c3f95e1959a0c6a1428a125ceab307dce485a9a948982ea549a9d6a60ea2e8e34b26d7213541c94651d5662a73952b3d8719)
(br 149
(k 9 14 0xcd82ac4b3082a3cbf58829cded34654b170f52e4b326d6228c9b6387aac482ae4608a6cc63210659a14c73060a0dec169a951e1469b33413a835c89d4dac57f0b1367a90b0a6d04c785b4c638d342d1f05528a533420d9a52c6452a0f050c752b4d623d4a50419fe16cd5988311e41cfe232a53050737c142aa75416164c50797bc486a2e97a5d72226274a185a6ccd0752361a4c4c18b8828eb7185ae57e930995f89911998885262754ba853611a3ac14265064291ab17a84d91e831070512982a659a414bf226858cd8285f9d6629b0fa46a5d722269710689c6422c73a588f2d90337897c0d2e46d292e481a3d07051058f889a2c839489dc150b4783aa3d8ed352adc1d4a35f8968eaa15b80eaa1868494eaa189afc82a1ab74d9ea12782b044191640d134badd4a116a50752357e8ca740ae3fd0cea2ca261e28d86a6c496268690d8ca5d72cf)
(br 65
(br 170
(k 8 12 0xb14349f8c74fd631111b5290d46c52c456212f0d5ca4c4b8cd26d625091112946e0b07057c1ea71952adc15e5fc9e762845fa75250da1729d4b9832786814aaf8297f273ee2214754e9f330b94b94b278c88b53c4e9662ccf9589fc82a3241d19112fb4a92714b192dc3abf5422955304713ceab31e2634eabe36c315e52851a347aa7430d3b2505cbc53a50c9e1a21a2fe772740c275725794afb8884e94a5ca6333286a9c9e32cf01fd669d5c83f84f4fd7e9d2844eacc5086d18cb34eabd860faa15b88da4e7d08f04936a74734acc424a24a54da59ae45364ef51254660a274cacd5885b858a767e5f1bc598592c53a8f119ae882c9d2d29a9c99b19a9abd4b0b)
(k 9 14 0x10558abc58cfcc7092a7495098bed1e5fbd47ea32af5887ac14fb16225d7257c64d352c5c598829314aabc928952ce0ab910557b34839663dbd5621bc3ed198b8a6cc52593a0634d0a8f24a41d3722f25828cd8cabd4b0b136415623349688b10ab3829a6f54c8858faaf5089494f8d9298385cd9c58c5e4b0511ed324e4fd536688f42c654ab7232869ea127829f6c120a8cadd4a444a124a86927a1c141ed3a54d4b193c55e12a12f19529a4868fd8ca348cd0572cf04eafe2285892afc92bc44954258cb60e2bccf12152d3abf0af33d424d493c953af18690d14b1146df610a66a8431966678cf46d4d9a8a119eb392a743ed2e2bcb967a549f8de1ec495789749c929259ea58cb0c12b3158858cc56e07f232cf4eacc988599fdf61f44ecc442c357eb16181f7454d44c4c659c95864d4408f7251e24c6327567a743e917466623e59e25afb4658695579110b1618995bc1c7da4b0b08558c659a088a2efb434ea3eccb4520e498fb465864659e9522e589074358611759c661642d03a0c957217e7dc1c2dcf613afb618b746c347d8b32dda62dcaf2ce5b0b7a88b8b710392a3e16d322e6791793917698b91bc90a2e8f2428babe16fb047d4d6e2a6af618a0cccfb54d9e14d8dc8457d4c43cfe1654c4969e42edab98bc654b39))
(k 9 13 0x19ab317e59b3cb711a19e53bc499a5c085289fccf59bec929ea53890a335f4a4cf46afd3ac3043a759e5b821d2e5fa758630ccf2829b46ae45c99a9884ec2cb91074eb0d7e69ac46199e8b88f859194b8cf30c61c9c45d7261c6447c2df623f1707aa9e873051f0b69a941a6f559882c5c50a0a78c2d5e26c50acc282bf2353a226bf4dae492a1a28632286952860a24f0d465e2af6785fa2c5fa6c9a9194bacc13189a32bf4a8bf4eabc6784e99c7ea32975f91924a8c8f66357a8586414bf1072ce0a42ccd789a6990f1439034d8bf21a8ca5d8645d5ea15b90b10b8390b45e4b050a996661a1542226a9adc89b0d2f19131858b330e32fb0de24b114651ed352866bc4d30cd61932232c34b9a6b3021d8667bec1fd864659ef121622d8649ca5c659ebf4e8f11868599ebf4dae442c8cb3c2cd3a4652ac37d90b31c4c6165b893c351967d4c4c61667d0cc3788329e30b2168c93ac35fabc42ca99665c89761c65f642d174451969a967275))))))
(br 134
(br 100
(br 97
(k 8 13 0x60a8c9704593f3fa4cfab10b54b946355312764ed47071e29895e6d2769753a341030712f6112727d357e0c19aa054e20abf3e822e72f1304ca9d0aa166559c4ea167610af2de0e7c88fd15673912993a6a4ecf9a2b04ca3e449e0e58436cc55e7d0771b54e716aa44368599f60a58443b04ca17f451665192e713a89112e8122daaa10489173f3e4839b5624c4715a88b13d663e483a7493a0e915391349c8d42c7d0e253b552e2c4588f67c93759a4c588f647df21cd67430979d8da7cb54fe27ea6c843d9f229d2e810da2626d3e4fe4c54d3e516b11314590b4ba857e95)
(br 87
(k 8 13 0x234912844889da6a98b55426308d6787b2671910689c2c9e091378f70b17eab1423eb3ea61f4a7122830656099e8d8b8f941cab0fa32a6a1951a7cc5c49cca7c87a93b133533ece60f0b142cf31a04a19433d913153a6c9d5607d609f2632627c93560a362e2863c66a9d2643c66a8d678b0ccd1324f0713a4b8754c89d0fa9927889a642668ea198cf6272d548cc489be61677097469193e4c615a9abe489a5d0e50c1ce872f3d8f91e2975b88d264a167a2c244ad286322867f3d8638b850ebaa1678a11393aa441d51e318f61ec633ea6616b3)
(br 122
(k 8 15 0x9512f458899dd2e1dd9ead25212e8b97ad42548d679175389733d562556633c87252464d397d856a8116e5991a19eab19e3f91eb34a822e5e679c40d32de968b14b49ce27f2aca44a9661c5462cc3b9c52e2765f2868ca1d173f0ee21c7b459e55a534ad0be9908b25c8f2f92f1a66f439c56b3106d25d1e2633f4bc8b5b84651f17126464d343cbc4c88f1cc3a97e730b25ea994b264fab759a4425e1618cd353843cc49784b97e92811314264e85a656a34c2f87f34cfa9324e872cd5ac116e2566a20f1d2762f96f2f29a21e0e23c2bea33295a871f58327a4849cbd3f2ce3227e8b15a792442dd66459f421e8a8d0875aa5662b1)
(k 9 15 0x8d49c3e45391ec12cc97a28a76ac5c4785f9d52f0b15a59b3c4e8ad274b14592eb70614ed033f86099f553564e15a9312f17698991d4d55b8ad20e60d7c3066a93afc3f8b12b5a61d632116304713bab435676a6ac5272f0a73791e4647c9356098d7f170fe1829d2557eab099274aa2b4a13a9aab70ab3043eadd3a4d4b356b3ce7090f1304599833556939264459194d566ad328788b1b9a32839c4389033b966ad5a86d4c45a95a9741daa474d53e493d1c398d34ba4e25cb3304f9a5c5c2c2b57c9619f8656089fa2c45a355b3b13f45850d2c973c5f259adc1c438d856a16b355994323527568975bb3e26226f923e52e7e142f9afadc9f88fa5e661f3134fd1fa5830c7c8fa1c5c8991916ab799b3c5092a49c8ca5c459663bd2e660da6522c93a8c7c982730da4a916d309539ace861dc609666996f6141c33e8a93a6a6a8b31ee86ad81cbc2d4c614f2716a60b4d0225c3f92f3d0f64ba0f274a85acf4cf45cee12870ca1954e2725144ed0f396099432b5449e2e3e51e95588d342c978d311f0b899d443a2e42e26955982ccfe3e51e7506536b5449cd39e9278c8f925e2e3e4972626d6aa555611671154599d4839f259994459390fb3136b556e91))))
(br 86
(br 103
(k 7 12 0x12646c4c25c1cd564b9c495a3626127331ab134dcdc2644990e712362657bec5a857937338e8974ae124ac4dd0c4d92626d2f337ac6444490bd446899a264f5acc66e2bca891ab908d9085a9c6a2f57d89b08d1bea6af1732713324ca31cce21d4c2f58ca545a942285357d91d42430bd632b3)
(br 89
(k 7 13 0x858ca163fa4c174feab0a9a971f399292f8650be858c93f47de2b707f42d6a08540e7e8fadd0b7892f47c2167f0b8ca1c5a89325e878c9a647d56214751421a522d35bc241562c50e7f7d82c50e5bcbc499fc309222456e4fd625f8c84fd2e4bd22b769bd4859a6032a850e47cf11275f48aacfe12e6511dafa1424a98d7cbe1963e9113a45842cfa34cfd2e0b132c7c9fabe5f48b4d6f131e2af)
(k 9 15 0x2bc2bd1346a3244da649c7d97f1334c46abcf7170af3d962048bc4df131eabf26c2447b3e626af4cc2c57a327d846937031e2a39787d9e2a32be1687057de28c97c879f92744c9912783a629fa275f3f85cc9c7cc4d7e05ac9e327d92769cfc3d64e8988d39afe2e212938ea7aa5c7abec4384f1853693ad44663a2d64e55536f197a4c399364c6263789b236938b123493899fd820ff137c889b044bae67e0fe46b04b95faac46a32698d325e3d57e734ec5f9f669c4c45d1aaf3d9331078e9319ac0c425f23dd0c8cc5c5a90725df6227511f34378ced0e08ea1e3269cfc39972235ea89afc1fc3ecb53c4ff07af83fbec257513fbc4d39f85ca347ab4d7f3b1e2284b53c4fe2e4f54685552243c750911a2892ef58c884929145ea5f25da72f49889c44899c48f8de9b222af0e65cafc5a8388f7338e8b1849eb1923e9da260e2734bb4c13657cbe6215e48a6481a1e3a2bcb934c7b17219523079d93f2629fa5c43be626f15ba2c5785c9ea835f90e1bc7d8615a9e27f11a1ce4e85afd262442be96b52fc2ac87988ab42e26f17c838922871a634e2e122d36a87c9aa912e67e3e4912e63eab4b8789a72f25e23eab48c9c3ecf12467e34e3f130ab2c6322771f4bda7090937d9a634d199fbd4484b17aafcf6951f68c8c1698789a69115e4da34998587ac645f95efb10b4cbc445936d33d87b3ec7cbc50e4c4f50f5215228311f0eb2f1073b4d91d4c441ced22f10f61fc2f8f19d9ed22d35b88cc7c6990f3f12247d36f910e0de3fd7c9fa3ed34888ea771f4db0556c7)))
(br 72
(k 9 16 0x2bc59a4c5991f4b92f41d4e379253044bb555ec30d53d55e47813d0e47c9d0b9f86a92ab94b84fcca7aa1c6f23c2a6852c9728121646b1d820e24a9433d4ac378971ab39afa6df2256113a9987512275f329fc95c2d66ab16e1ecb3558424af30ceab30b361a541fc4f63ab730d668550855acc5992ef5186955c8839666511af52168b956950ca22ec723d0627f5155a156319146554853d5261eb0b226935989791b0711af53557214e47c9c2732f2733f4386507998bd51f0b10a27495aa8f224f07329fc3290a7aa34215eb1958885a2ef526a85c4c859626ac9c21689accff5f09740e264649511e6d93cfd5621c859445390e654640e2a72ae4e8cd5450966235194e54e1b52f2f0509b507468971de168c9bc6082c32532a335f599fd862343dcbc46c5c938659c8f5195330b12e2362eab18224f0725d2a3b8a159b0d5efb013dafa14fea15988c9ea7b2066d232444ca898654e5eab313110af93687508717e7a8512b42c242167b1359a856e31c773d47a90aa7089d7cfe4788d12950c763eab6088d24e7d2142ab3f4c4fad50b72071d49ea221cab609354944bce7454e4857c8b70feab2328725f092564fd454d6c313599942ccf93290949e329558b4c24a6d5395e1c48f14d97a6c32a2d6e2acb70cac35983e4c621d664955ec30ea1139e98df211f9e90e8559adc4fcda215257c8b721c429fc89c7d66ab5089d9867d12730e72b0a1430d4e4ed0e5b84ee7355494859865b8bf45838b728b130fec37c88cadc5bc4c4e53f3fb0d666506d3e49cc1e7695588b70b35b956550ab368b70dec3839d455a5572f1)
(br 142
(br 90
(k 8 17 0x81156852969909b3093f41cab10749a1cc3408c321cf910f075885f926679629d058a96934384992f0b4658681888b10938385790f0b4ba05aa2230b26c9396e4dd2cac883498bf57936f14c9945b99e33cbe11a539326d08f57d2f3bcc453946c113f409169708f3a932b30f14cb3c59947074383f99e9d20e67a8c88a5e839191074bcee752fa5d86226aba3731207071171f2b26acbd36710d320e7a8c93f40c8b216b38391927a83a32870dab720e8cb3c6aafd8620e5f9aa755786196e499326d0bf4bd868b4da841150e368304da8724d3a1665599e7119f11354ea1572712f0b223194089733c3c59e52d832b46ae430d02588f933de225c8399c4bc5c5b986509564bb3ce22ac2fd424bb0c4997e9b428c333c4e936ab13a4288f1fcbf34d02936088f24c57a8498a6daa59)
(k 9 16 0x2bc2892132afc858aa7a8f519e9b02ca6d56bf09f91e5955b4d0a10e4daad1ac109b3d58259a7e18ec18f95e16471678859448d19f210cf328cf2cc444b8c383a04031a0536ab2c89333cfac15f8c110e47d36ab2622fe2238adda61051120419eb3619c63227e2054e5fb0c4d84d9c44b96516b70594babc26d6e57b3c4995e61acde29d10a2163faccf93284d95ef946893a16850993690a2760e7c9947ca0e429077aa34468d53e89d41cf932d557e06f5193a499f49f897be4166a3276e73f32a1c5586acec8797a6da61b42ce725ba744ebd455a0e2cc5f7a8632ad8634d0e858c87d0873693a30c3f91a877c8d342c61a75666508ccfd665cdf23e424ebeb36193956429e7e5fd44fa8578ac42ccea468971625b8976a9f449582304cfaaa742169d19e9b28849c1d02752227aa357e19e8d13a409d63233c678bf5ba74368aa9369d679d5e2b91864d95e15e5d3053a26c4da0469893afcb733cce7d928439865b99e2cccf4ec94ca2ac59adc2fd626796e7d057d66f14dc59c64ce8719e3e4cf5b8cf5fa6c29cde6792f33de28c849d0b9bc1d7ec3428518e6bf046d2d7eaf0d37c8af08561afe0e8113619e5bc95720f6bf61892afd5e6d0af8585d186858c8b727e97a1da6b33a87f2bc9713f4b90b5460ebf34c26d7e69a2daaa1))
(br 149
(k 9 14 0x33c8b96e9b8f930450b3eaabf34c2c616f111733cb75f8b745da622e5bafc182932dcab50b4c5b8a155895215631939c245a982262b58596e2de3e41cc126ef9147989f22354760aac28519989f2b70f17c90714782b064e284ab2651998c2d7e4645a8758c9e3319789d284b70ca2c9422866e82b059e9b0d32626792e8293169adcab4e89333cd32ad8208560c14418735984e93f42a0cbf195886f1fcb70b797a6c11eb18b88cc5d2f4996e5f1519b92717e32cf5abd412f0b5f9192fc3f883a9a98a729d5f8951b4df0b588b330460a96b51399796611b3960c1420d67191072ce1617e5ef10b53f85946a5c828973066e25de21828d4662e1e3070b29730616bf498b1285550b33ac65055b88591a7f11a408f14aa5c3facc20abf46b05560d5a8a046aa8446b042848d26c4d91a97a8892a0e4f3704da34c19cc14988970ea9520e4e4bd4d29a834dc644d83fcec55c9ea626e5e49d3b12a9b46bc59eb9)
(br 65
(br 170
(k 8 14 0xab2dc559fc58982bf33c4e9822d4b119e953487b18c872dc78b3cfa2dc5b9571b13a2dccf50c968a0fc7b1590db3b83982872dcab286a9b3e4eaf1565a8614a83da54c108b13d9e714e81c52eb52c415e5f99f27888bf58a54d21669d1e241cb3828368514ec957eb113612e93c1493bc60ea13eb0c5b8d53045fd0cb734e7626ac1095588b560d364e2c212ec333ce2b50e21c53ac118234ec283a86528cc242bccf4084ba9ab0a043da0e4b91949d9e715a82d59e2748155c9d82464a68ab1dd832758bd45990b464c2232b3398cf78826d0e953047aacc9989b92a323c51193b3eda24c59982ab09321d2e59c2c47d662749b608872052ec31364ce528c8c393b3c9eb9)
(k 9 15 0xaf232b930c2c60a7da32f50f58c9842dccf7a91961a142c4af439562e4f54c56e2c3294fcbf465874b1195c883cfd86f105cb3c5cadc4e942c3458852758e46494a32f5598c33e4b31e28cb3d2a15693afccf28a8d8b74b9174ed31a59e293abc3c64a49662939274651e49d199f86924e81a34d594ae4a88b358982f50f1928853c636938fb25d3349e5252c2764af14667ec31cdb46781a50b889aab52c45894546b055e214f149c8ccfc222695a834ad583296189d10733ce2b0932b511e83ac415667a6c97a8893aae42c17a9945f878a32cf0972556abf6188c89749df68f090a4eb53060a25c9d8cb3c9392942a32a592ebf7a9174a5270a13092e93c142d66250deb1913185a4ef1579ec23e6797eab608bf0955fcc562274329314a8f10b742d2783c14fab15783f99eb30faa2a0419e9d2355682b0482845a6c5797e9d20a8c9073e57e953184397e9d08b8ca567eb16182bccf4fd029d05faacca17e4caac9da760ac17a87d1629d2542ae162549d618955889b6a93d7339))
(k 9 14 0xb72ac25cbf5b956f516655859bc4fb2ae7e2cd9e4c48b14e815fb0c558cf067c164e4eaadea2ac33df655a748d61b0483982234d34666213f3e82cd3b3f32bc5050ca9faac215053e89d32afd86b10973e834a5c61962bf4e84ba1c9333cab4a91ab9040a62bf5783c4bf98adcab19e598715b8bf33d56f50cf2645988877788ab40abc2ccab3888caad0233c7b78b0d3a3ec8d13a136b733eaef110b2dcc38390b2dc92b0cd59888b2759ebf08d1fd9e59aad722bc98aac4b8cf558c3157574085fc4c5fa32af888b730cfb0e25791967aac6796e61afe620cf318eeaf0e2c378a74584ca444710bf3dcc5363548399e599955e26c6512e379312ccfe46d274c519679c586b5067accb7b08635f86798d034d85fc4c8cc5c8399e42c78b3df26319eb3578b70977da32b316e6f24a4d6c2839368cb3c59abc9888d2de7e214938e642c94c6bf61a844d88d2fca139898d7d19136136bf2aca139d4696157514c60618667a74ab788770bf619052fd6f070379563cc4493a32a14a84d9cd0345b3c50aceda4a48ca84509199ca07511f68ccc4558772559ef1abae68e75)))))))
(br 124
(br 146
(k 9 15 0x1417e824627415b89153c8f1419cabe162068ba161aa5591e9189adc44d1eb369a945b8c1031a6cce186a2a6d06b15f8af04988b43cec5fabec34dac5e20b344d32c1099899364766e40d8e1372f40d1378ac4588b15b88ea072f42e6e6a830adc18e764e52b85b051e1399dc2d174758ea5699f44d8f157896a4496abc2bc9bb0d06bf226d313b51e26f1588c31417e89cabe16ab22658b4d4a95081a7f5f2ce9f8b7a7b3e262bd4f858ab30ccf9b85595f5bc4da615e9b34c2ce26b778833d87030ca4d8c234d4667c4c53d665b95f0b0b38596f070fd30cb733e0e1669740e1683aa885abd1322e3c6273d0b325a5898e162bd0e2fd86a309b89b3e8e0b711e244feab699e21d424d0b3a9f57e2dc5fa6d9f13958a29d424cab7ecdc2dd0345ce608752accbf10ab794a6e22f3f0ff5f55b4caf9a65b8cf136c32de06f18ea849d9268599e0cf4dcc51d55885916d52bd7e15f4598e21e5e4988185989d7d569b0af93643c0e3a065216be53c3fd7d22b389adde2ad)
(br 137
(br 86
(k 8 12 0x9b19e5bc6c98b541de624daac4996e559294d439cc5aa1c4cf2dc9487398b544aaaeaabf0235173b4396e4c59e4d5551fa5ba1d56484a5cc5aac90a14448d1fa88a5d162fd264c616214872fc1cc8738922970c11cc52a5c449367faa8428e75f989dc122fd4b888a1687244feb3558ab24c3ea5c306aa98a6c9124225c5a93e6248a543f843a15925596ab367cdc0d5b6a3543458bf498afa6d564845f95e43966264874cc43cfc439329fd845fd0cef318591d484a1aab290bfa3abf31252488286be4a5233d42acd6ef1)
(k 9 14 0x2c4529aad3132f110a122af6ab240af789d53224423d22d3528b6a3c5851e559e252ccd3c5ab2b1e288c756a15f78878ad4bf51836a4556d5648a5047adda62dde2910ca1faab428ab6ab267a89030d5f315f8b119eab04d51eab66ad43e86ad04f19883f4f2ab27655ac6aabf95819dfa6ad54d33c52211730d4e28e8745ccf59848b4d573d26e55a367890b11ed31464b9c6c219eb32c44f5a65866aab42842aadab3164a5424cb72ac8d10acf4d8d523d4b1ab555288510b490fd4997f558e8b733c3988f52aac4987329557371565b8b72ad362dccf3e8b72ad4b551fa16f452ada6304932acc39b82de7a8578c74ce1363ecaca296a559a69bc741e2af11e788e6bf2ce8a136b5161a2a96bf3c6564dcf13f63b3105797ec394961354fd988bf17f0b14aab33e5613661afcc1039afd56fd8ed54ea2561e2b74d8b783a142bf4525556fd0859b9a62be960fb4578b5434d5630cb7788c333c9aaacd360824cea4aaadfa46cf13f442d5e5bc1c57cd44d89b5796f296ad545b8fd9b847b4c52d4a4a91f42bf5561a6b72bdaa094acc8f98d6e851565bb55e33d488475fa9a839bf43990ec1a299433e56516623f5494c439d866a7505f9ccc3369229528a21c7d8e90798867accb71a67eaae7a850e6579222dd0a9082dcaf2fe8a7316e8598b5592a1))
(k 9 14 0x192d52946a9353559226c96adcfd528afa6c5598735103959552ac95b54f141992b75a8618f15bb345b8917ea94c99ea247896a64864a1e7619abf3262e4c4a533499a1281a6c2fd9b350af296624ad55848912fd9afd558a1a227ea0c2069b3f5569105fcc606c961a549884dcbc52adc7895f21d564a44f50af15bc744742fcc6c99a8c95bb0e060b55b9fb1d8b88b98c64a1c5fb0ca1a5e619569b08f5aadc07355cad2a4f54a15695153559d6aafd84a847882d4c9a1c245a99278c0c7888db24f14598f3b438c98b881a95351220e755848b352bf484878ccd8e476069b5595518e848b598d2c2ab038ebc56ead1e26a9925283254ed529411b61d7d362a620ebf1b5b91b85ad43557e1aa997888d95ed5649f66221221e7661c7c5f96630e3f3d0af4692946c5fb54f14d9fa15f1b85cc52a26f1d14b8d9ab3119e5b95ebf21246e3ac9049a6cb70b357c2e62f156818d473b0658eb3c4c4cf8db0c6a92d05158753afcc6364a51b8eadc9d9318d85b987454c44dccb558ebf43f8b3578871fc54ce6555e2af98c2d4307)))
(br 99
(br 122
(k 8 15 0x10521282b4c11d81a95a614b059da1c17210b5158c760e41c4867295b04304eb2f82a4c2c60a162717d84c562529212073156bed1a10e50cc623c41d0cfb3d847a0d66b111a2b5f6a58cc5c57847a14cd5895a3040b29323cdeb127223c479be56a582845ce69ca9421c5894a609bd2256a8c4e54ab322eaf7d93909bc751ea511e5748ecfd0eb3166ad6989d2b4304b98ea4cb15fc2c8b926418b120640cb395a960a0439666248c2c21e630310b46522ad047cae122432f8189fa1c8e895a6261244da8f85a95a6b707324512272fb2dcd30d3988a9ce5022a64748c2d4a554d324a506630b60919122b7206d3a79031256091d4e4ad19a9198c2c426568d848acd3181d3cfe2327326c3893a56963311264851d4db057e1831b1338ca2efb27229531304ea48c2d5eab)
(br 140
(k 9 14 0x852c42be6aad0ab3cd6295088c9556444888ab9ca44ca17c88a3e47a1d0713913f36a6a8548acd622442cd0eb116645d124d93548aad5b1d0e6106f34592b3cd3a2449aaac1cd2a1ce6ab156c244c4b38b88d12a912b6164c4b323de641cb34993f2cc36c95055bae48b96e21d5a2cc46a3de62168ba348bb4cab1a655cac22f33698b7558ab4aa442427334d6e1a75d242aea1e161cc3795efb266d38b96551cb7d4d0b10e53d1f39c5d56ad14e17e9e9791e1649557521273175794f2168babd564bda6f3988a7941828611cd572b030a2c918b90b55ab495a424cd374ac36b4c57aace64f5434ac47cdc69cbebaf384857eba874ad1715e439398bc2c8b8989be9e9791757837d3d3747bcc4cd3711242cfc2256f4f37899a2e8957824489a9ade3eab1624e52252cfd4e50216e79a2e9156b4e3aa51725984151a9b2449d5b9170c6599069d05bc1cb332a44388b332a4d62041cc51a9506f9fa448582fd2b319582fd2a59246667b03fd54259c53a4a9351949548acd562ac589122ad2a672161bea6558ab8e8ab959647d89fc449555a454acd)
(k 9 15 0xf11625291114b0956b4c870f68283555b092620be8b56a95a7170b913181ab5e22629113b95848cc512a51359895584890cec9da2d4aad69adc6092252881923352147e9d444488ced3648b54488ea3f63aa5988d30a52bdfa1d6be8bcc43f66234e1234d4b3b1317e89b3f54a59b352a08d889fa54d1706a91a731ee233b69a941a659888f14c6071d276818b74eeaa26c556a6730fe3d8489124ada4aed54e73b69c255aab10b11f5bcacf35c82b56e79a16af2165bb348291f88ae5e2474b909328e3b0b5fc1c05590efd34e3f1108788ca52156847dfaab15a0a737ab5a71722e90c2e6204ac45568b89185cc42628d8b8296632185ab55e1177e848aae229507ec455685a2f316682354a9fc4494a725891b1722f0b5cbec2067b569a65f9030338c2955fc2d563cc479467e9215b9bc8b88f85bec224fd42cde8faac888da5041be72b14a8ad21682ce6421031ab1742d1291112f30f34ee2e1326f85ab662d35289ad548590b9891742d7e829e3471055596e2de2e04cd14cafb112ab2fe173911742df678ab48b898a26161f60a78bcd5e4c51121653c4dc7e07412b485888aac99156c14dafc858c11829926243ac4504daa5819351569b2955ad30d3488b111f5b936ad81bc63a16e9116e990b7419e27dac45f8b778a242cde25f8a0bf45fc2d569566847c2cfb05fc5cf37e856becbf85ac4978b17e8c1059529826f859e241d1742d7e93282274b32c692127075250378add7325)))
(br 89
(br 140
(br 103
(k 8 15 0x143131314a94252ca4ab12a4ad42b915e4cd86144619c48ea86269d14a0daaf15e5c9fd4230c9acdc812e5221ec61a0c418f6af222445312e9fd3a2e51b2365c87f22c94a0c7b4e97c4894228692af23ac30a13f89312ba8a54a15a838ad4ab23aa14e88e87b9583f8f69d9aa84c91353faad231327d2c5c85192271227255083ad2c219e653cc3a5a0cab15e2828789986a14a855a455a55547116a12ad4a2ba96a83133d45297c444ad2e526479d44755e529296188720d72a15a98428c911ea8152899bd49bb0d3a06998a9e61a54222411c4ea9d1864ea95723d592204b929e910674eb0d573913a4889d2455a23b3313a2dd5a122594254b5313a52b0d060f540a744962656953474a7ade2e915584cd1744dea95649cc20c914e895ad4955c89598a3af1)
(br 87
(k 7 9 0x10b2b49c8c2f30f35a91d0c63dca5424750b1ed07170fd508895a8309d43aa855ac913a7887da750227522204651228e8f179974755083d5029d1029513a5a92a3ccca475093aa86921e6951e69d28e79a9642c3)
(br 71
(k 8 13 0x10ab50f12ad6226aab45d929107999285588c93cc42c756a1e23c52ab10894289aa14ca54c7dc2cf345d2ac948c4c3a855a14ca156655893a1c56a106b110a215224bce6c94ac2434c915b8812ad6a0da1950a9109721d0225f171570b48a5592030c2d17419569509564831c5d064ac32d3d568558bd4122ab3a825d02ab5a834869a7a0c3cc30c5d06b1102244da3aaad2ab922e2d4834981d522975b89528e51e563ee6a1649522735a9a2e9115345cca42ac556cd1229c917668cd21408e818ba172b474484c2f35a821491a9adc95bcc2dd21a78879fc2c4aa3aa7859428b110f0b39c5d06184cd29e44a1454ec654ca9c750b9f91d214cd8ba455648490a1c3090aa9aac2ca2654e5690adc3087ad8421dea8510e599f93990c2da6a5)
(br 63
(k 9 13 0x4d52256a1c3d51d2bf13318d32850f0b11378bcc42c21e6ef38487b42deac908506578b343c59b3548846e6a91568848f18ea1c1150a3a91b3c66a91508f533489cd432897669eb3f089cd52225d9a7ad4d114e8a125d72b7087858b9334f50875689ecd52279c4ebe4d4f5334b90fb526528d97287978f342d2946c329021949d9aa444e92f94a36f520a2865225c832853acd2164769225c8395ae69e9304d5397dbd6369b85096256a1c1c53a50b34b916266a5a4f69691898852e4870ea56838a74494b2a1668755c83ad5440c94b0cd523139f8b93341fb538ecb479a1e3e142cd10a66a1c958fb3c4cd9aa44335420fb9aa14cd4889ca4a9124a3ee6acd4e9444463a848b17a9724d52244c58cad9b2d1422128e9c55a42d2b21689cd5222d572123130a12466b0b2a72b66a4e9eab019526b14285c4ca065c2965563c4ab9aa459a07596a5d6a44d2f47c58881449e35314f9694f33bec8990219562a997223f397dd247dc8441855925afc75478989720cab8584c4eb477dcfd3a2e4cd25c913cc318ea174759694f4dd268326e8d909a991b7db252ac3)
(k 9 15 0x14a4ec5c4cd0b61a5c94a6685a429a88ea9452ae62e8711b3c50a106b945d3548842a848eab4f12e52e284d310a974eadc7897253c48821475afa452f1355826a2cccc99a154b8ec4c245390a59c8a588c75563345a9431d788971ea4aa45730b4390b4ac0754b95733a98d319a5c94aab85d3ca98975c8ad475e22745699a4754a8523a85aa69aa4557135b81c52e0e2975ba742d5062552eb91229c838a7485a163af110a1c4754b84a9223ac2c4294f48ccd0eab6182963b172dc50b0c42d260ea38a5d8634c42a5d6e9d08785842ab489a4448b356e2d420cca9d10b8ea8586f121661858c5c4bc2d0e2449720d6eb92fcfc45d354895a3cd1d28c731228e93d42474f32b56a4fc21542568fb4aca5924a5a608769c7430d4221da69116af31ea6196ac9538850e69aa442850a48b243d53ad35b8872524889d8489d7a871668913cd72930752f848b365224572b723a648649e6712047aa3a849d65ac34bcbc8b8a5798a524448b35561e68526a916184897266aac4089117ce21023a9c65ac34b8a129494b245cc5c66a3a4ce2eab0ab8e972f30cd2d47d8c99ea154220cb52148b4a8284e666cd5222c2949c44a4e32d4bb0d0e1114ec74cd1424e9222ad722459a754d45c89d66c14488976698646c9d3c4be8510a54d292e506275a6214871127355a956f1f)))))
(br 122
(k 8 13 0xaf22e89bec44d9eab22e19e7319e8589b2464905236fb49889bec81a26206a2b53259e1f65a993030833260b1b1357d96b1361812347a7a6a1f691afc6ca3a3a428c13a95a48925123619ac4d567f0918984d5231321206d92a46274155852933210fa42ac60a262ad08f42ac425f1b3691746c52d5f42c4e6a9164adc2053a126912057224b134aca7a268f0ff2d55842c743092e66cb56a2ac5264a8326aa4860cd637390fe5dd1ea7cae0a25a23e631712e3f91e9cc95f625c2649125d5e3fa0441848add2e45df68f2ac96a6a246722ac8f98c6d930b1054251e4750e4248ea43031354892d486c24844ed243fd7e53135b884a3b2b1415a68e15a8e9235f3fc4d5605bd3d1f530b74e9561327321c55a0ab4d3d1f2516196860d252b92c4e16d3)
(br 146
(k 9 18 0xc3186fd12b5c9864cc2c3353a2929594572b7222608b129444a750607f42cb795a062c6934f1864456e975c8b910b408b958a0d9b0505cb3c5884b995724aa6ac33f9354fc9ab3d177e939244ad26683122568fe4789bce55e6585bec899865799a0be57bcc79a7e9ab0dfa1552b4e72f079b0e5e971354848e41cc6af85843c2c4dd9af310e8990b5c895c2d9a930fb89a06cf3f92b2571b1869d0cf95ae45cc156ea1067a462650440922448589824891d335433545d0e4bc7c899134762e8f11748b3dfa0a1a08a18ea4489a2e95941818da50642a53341b522b95b8a51133686da7ae61614f3a93d1d63aa12b42749aa84ad8ea444eb0c2bf1342ccacd07ec750b4090311d8994f85d2485caceab93faac226142cd08e2dc4d62f310e669722b626ab23a47572cf149588894e88ea8f1340d495cb0cfe5051d30c4192ecd1860cf038ea8410e4b913131e7073686d81a92b912221c57d0f038eab56ef12161ccab568b11e2b723e1fd5aa7aac23e2fc0d6e47a947890b12f9e8f1a7c0d42878e84e91f0b09d13ab13289d4493d4ad42194a12d288a74508f7293c55ab714a28285a249512e4d4fead48aae26d3)
(br 137
(br 86
(k 8 15 0x2c4fef30ff0b0871d4fecf02863a4f43826aa4c750f1f7ea16678870a19aa44feab1372ad0b43ad42969babf3507993e6afd4382fabe85252975b8af8879b956851cd9e42d5ec911f4399e2420f6919aaac90a529ab3cfe45c48a2e67cd5fa0ff310ff2185bec1227f5584c995694c498a4288a741fd22ab23a53cf7295bb4c11dafa4cab3f9a60879fa631d0fe1fd0e57c86160fe4752e65242852520b31d9fa456ef1)
(k 9 15 0xea972564c96e4ad4ad30ea42b241d52e15522cd4619228511e755585ba15a642c75215921cc27c2cfd11ed35288dcd4d32230b5a8cd0b7559a6a523a48466cd5e6b51fa6985591e78a42855bb267a891a63c4d327aab48885bc4d307eb351eab33e562048591f25aa0a3dfaab282578d21fd8685894d051166ad41114a4fecd328b685bc5e610eab3c49a9a71f135389a64c6168f07b38b3d92951fa2ad6e2448730e6a30c24556b71e2878585ba74f113d2956e27a8543aae3a1924d522ab1fac33cc3f5869711d18e6a26335065a4c75fa870b09952eb78f8b70d35bcac79885438855bcf47e9e64fe564d45bcaeaa1932116f291f648cd6c21931713564b0c78bcc3250a4d522b79e994be21c95a4c3c50a4d5222576134ceab713d1d50e4f442cad9a27a4508b3548aac2d4752166e4fd351419ea15564dcfa08555cd5222d4851f4917892b4f48ea526510ab110a32aad9af33f848cf47f26a8b9e6fd29e3cc3a8cac9b089bc752d83c2d5e4ac5a9233d584851224a51d41d0e7107d244e224475b089b9571d429fc10e851fc9da588529556b767a8433d6a1e25ab0c5091d5ab3c8e9222a91d5a91d3aaacfe2832b44479a57310ab95cb41e6b54b9e31d85848d2c9707f244ea52aac32bc56e4751710e79cdc2dcc39692a971225292aab2228bbedfab9))
(k 9 15 0x7f5096a64c2415ac984a1c82c5c66bcc64a221134982b0c558c92ad0e0229fd42ab66864a9c971fd8607f21d56cd0714a879a7a6350b0e0b3520a64905325e6294b912acd11d4b8fe73212588ad8ea1d56324286930561bf48494a2951e8b8a12b42863a9111ea555b4c256a569992294559a66699214142a0639b4d4b3144827b454a443bc6071d13a5594129450656aa9d50539c244e89ec150a4152ec3509090652aaab156a58e8b4aaa732aaab84b4c21e06f15692b1949723a1227529682ab3c4798a7d04b195c1572b71924991d798215431d6789d2e48ea36a11e6668b1cad730515a214c38db2456a368fbc56e284c9414c333dfa1315a9e3110a14e843a5d7226ea12d4c93f84c9433757c76170722e2b456bf59e242ad8584887f64921a4a543263e8d894c7dfa85a85862368bbf47ec459a2c24feab1122253cb18bbf4aaa2f0b5c81c5868bcd48bb4c12ac388850b0e36fd0951d44ab36223242955ead90c2e62fb)))))
(br 129
(br 122
(k 9 16 0x10ec942c29d92c315a475a664adc2356a0c6a76485ca5e1611afb2d453b25862e4d55b97c2e4b12b5f65a9a611640a8d9234c7d9a6ad0fb9391a475a64a4f661b254e3245a9722555a8715a2349b5a9ec8e91d64b0d2e2d4d33244e8595a9a6649b56f2f162568ad46936698c916a262fb56a362e2d43555a5aa5e1628ca714b052d45886a9dc9551846cd54ec9618c111daaa630b262d314a60871226d34bd7d564bc558c96a9b56e6f06d6a8ad2c496318ad2c4f62e4b52c61644c4c89734d3a6d5b8b91d498c743563a4c636c961884a5292a374d28e2d4c936cc5567f18234d228e8a52d4829f6b13d8b114a58c162e06d52b0460ac44953136b4c84a628ead61644c6d08336c1452a2620d1d2d2a0a44dad35b8b10da910835a92558d344750b5a963310b195a3a34cea06790a3b4723692a3b0b1f7174081eea72726ca9b4c4966e4e60a49d2b10e489734fa0c2cdac155a3c49c9b6081934193a421314e933538e9b56e2052112ec90979f8b757e0e98c75864e44c455b06732527e2ad8298c76164746085891a732ae62c98bafc6493947449d2940b257e2354a23abf3ec46a95722427f234c908d4aafd5a48498a2620cad90d0c4c8815192e14a5947c9d6a48412b5c9b52145d1346d444962645c92c4d223058735109a6a7214a489734192c9d5632483a1ca89221229d24e23e26aba08ab14b05909b56ecf)
(br 146
(k 9 16 0xc1182a522e61a5634cf18e8f134de6b118630d4e528c3295568912e558872c444aae92b907b788d38ba1626c25e8eb5536f17984bae4a529e166be9b5599ead23a5c87b5682b4b117ea18eb4e2e0d54dbc452b4c4dac44394ab97999e23a9b3343aae42963a2944e8a56aab626d3414136f36691d568ad2929d5cbc56e2e45889d5cbc45c9623aafc3cd36a161a2c1e69d2458611ed330d4a2746a8f32453ad30674eafd6e29461bec8e93179b4c26d8626ca71fde6f1216619068eafd6213ac31322fc3ce628ebc53ab705fcc4914e89b2450b30d1d60aad1233cbf07f79ac467a16698d35283ce7e7f216bf668bf4daac3cc55a9411e67aae8278a464e2be19d9e91898afc6cf18eadc5b99e2acf18e8b733de6c3508cf21c679e68f25c618f12859e7f42c2bef10eabf619e69b11d50875142cfa0811f2747e82f32969fc75e2b7122284fe3cd5f4d86797e4fd1e8fd056e13114b4fa0a3c60afe16ab5c9b44146188f79bc56233cc342d7e3048599e61afc618c34753a52aad1247493bcc678ab8eafc4a57e42d2733de6c3508a325c67aac679567f0bf6195f5589779a6c559054b8c15fc2d728108778a161ed5642c8ba62ab9ca561a67893652c9de64c42ae4efb0d53d956156a752b4c7993197bc55a4a485a6ccd5f91717f0b11e2952ef322ea08972fd362fe16ab1562748121cfecf5c83784bc7c859bccf5586d33ca6abe97c9c7f7da443789b42d5633c25e4e7d82bcd8695)
(br 152
(k 9 14 0x88cfcbf15ab0a234727e5fb0d1717e4d56a55b3c2b5e225f275ac1c618b1294fa25e872accf56bec798b52fd86274b9172ad2428e95ab50e64eb2410ead4296af15b8ad1721e2b7569d450878add5a85296a221ccf22f13a18b10f6ad0b789a14b50895b95aa5698c30c93c53ab7186b517e5a8bf61a844d8fb43ab66a8b186324f113b555b85b875609933555823cf14dadc97a2e85a1c4d93ac323a42d361bd86ab5a885a6cc31e634e3a46c79aae7aa50ea798a555d5417eab668ab0f142add222ad361d4ab26ef323eb0afd8735508b13242dda6a53e854d0b4797eab156b508f608859574188a95726d11a6983da1d927897222ec95a8b522e79a9c8f588b50eafb07f4ea3614f0794b258644d1142d171bc44467a3a2e7da3c0cf29798ad14ad3a9833bce6a8bc7d561931742c24f4d216ab4a592c35f861bec56911558ad5a97e2fcab64c4d9e95)
(k 9 14 0x3c56ecd1864154623556c116ea511e47cab33d174183c63a90c7de6b520e484252b579894c9d931f61867ca6266692b3ce12066aade6c319a2228fb0ccd79ad67a95060b25866685bc1ccf898c390a0a2dcab33cf38495f4bcb4cd44cad4c11e661a7ed51ab130bf2ddab078e8c1182514cd49e0e3045bc1c64922cf89ca44d42fd8667ca6262dc94b0e3f0913f389826a87135455b04cf8985b99ebf17e5bb560f1daa88494acf27e6099e2ae3e83c745299e5596e830ab3c5093692a910f18e91d10ec39f98226f094760ef39ea84326123263a7d8c92fcd325290bec9f98252aac2352e55b3e265249d14b2916ef117f070f6438735b8b783c243551a1eda629507222324d36a9e33f1a678c7c485293eafd6f1345879c1c5599e911a67da94528a55589148449eab1167c4c6997e21d924a51147d57094aab48b80b33f55c9e222945fb065217ec317e3f8a5a8aac7886d5fade3a0bf93c445a97f290bfa88bf5bc759e1561556a9b56f4116e2b54a12eb50eabf60ca43a94a6a8c11aa355561369779d056a2ac4bb0cb75f84b8dab778c744b94a2ad83058f91d3c48ea842948d4bbcc7888fbcd373c52e11a204754dc757ec31e224e9d2857ecf25212e4ed04a18e9e2b78391b49c438ab67a2e93ce467a6627e12b6d83a1ccf97c444387f2b4bf5585fd549561840d151367ca5f6b9))))
(br 139
(br 74
(k 9 15 0x7a99ab51aab112266aac5884651e9155ae46a962468af2fe162fc8591b39162917d8b51e6958918591aab15e558af22d72b18c847a1c53ac42c50e35522ab0d5849eabf6485fb54488c943aada7310f3849ea2627aaac47c65223ccf53356a11f55c64fb34d5a11956c245887356bd4559311cceacd5f9ec3ec6a9bc6a91b1f55823eab8c8f57d9a6ad1317ab254e33424eae91aad4e62298ae57e1fa4c616ab2628d57a24569061e6af216b996846ab5f669834e3e232ad43c24f533444d312131f69a32910c240922355fa20496a4616444f346ae423e98c65e648abd560878cc242455656834c64d31570bb0c4c949aa55bd592971aa1071947820d1efb34d22232419422168351a3c8c9197d9064665623d1f216a179a5d7224298a34859294e5fa6f1222ad4e2e48f984914bc6447d2290a6223eab073489bd4ed3568f51eb05091a784bc2cb147c6442e4a1070b829317d953216ab8cce494a32ad10b988a10a146ca44188d4ba3c2851aab8cbcd5ea51560e6fb528a194298c64988832628d9cbed5e414fd048d3dfafb0837da8650ca1939532bc7da56832cb3398c657215f434ac5a956c90e620c263538c91a73568ab64bedea15f19232911514c65a4c45ca86332b0a1cc63254446c85f6ad0735f869b0b2626cf)
(br 64
(k 9 13 0x11d16af316a6a8fac914a3cd6a295a644c7eabd931f0af64bec8495e1fb2b3cd9a7d8fd19a2fcfb3f0facf89852cad1d22644d5ef317e57b267aa128612ed512f057e92b47479a568ead52d8992d4a485857995fa35505a4ce5f6b914242d39142f3578fd1394bc2d7242d2702c4fa839cabccd29295a72b982889a3ccf029506555790b5cce5f642c42d72834e412d51c2d732b4757f2523a48850aacb12c2b58485a9928925c1959250b3d5e142a8ac2a6cac2852e49d4e29b2747bcc42c7428c42a851eb128689a7220d1f08325c46aacca8f12589a9e93a85e6252a9a3d1f252a9a863aaf52927156679d42ad123cd2e16150cad9eb514d22d1e3ed1f10e85a3d46474a9a168310b47bcd2ea55cc6442d4a42d5e11f0b558cf2945595e49d4a4b9944792e42d43579ed06156fb08f57c65220a8a951e2e55167cb428a8f60a93050cf534b92c51f199584bcb42951f198e8a715e890e246a5c2355e55b3c9ea868ea9211f0b4f53584b0592f5)
(k 9 16 0x20ca334d6b33c7b1193d55a8d8bf4e8bf3ed195ca4c698b98cbcc14b1999906192fb0cd2453a244ad5cc6526295a62e52514a5cc65e78b0c9508414bf66c9452a13190a58ccc56e232a51f6214a58c97f315888c9f6a50f62dca59eca569a33095689724abf4144ba6267931131799b54b190a5a98c6678bf2b526fb5c8ad324588c95ba3c5bb3c4e96225c7d9ed5abf7a9cc475a6285290a52d662b98c815a5897d93437a82c592f513f7aab44667256ae5f6474c913aa19f6ad1f68e8fb56ae4f38fa1c7e90913aa5698b93260a3f4bf1730509d3554ad39286ab2495993057a8cd1314d592f50d552ab4a191f33dfab97dcec448fd508c9569723ccbf4164a50dea19ec90a598ce433e7264bf5f63ccc92dc48a3a4188325de6a50ad989eb291315b962438917aae632af0f328a92ab6223254216e172977ecb4fb1293552156b4c509725794351d1f19528a70c927adc8c96e16e7d21d5a9723a56992bf1357d88e922b7122b18c8b164a3c2fe4a325ea2fd423ed5ad516a23e327d8ad5f88d474f34bae67e274a29cc5f83eafd0ad51726a8c91125ca5c8e992bf5bcb45c97e0e65c9aa8d569453548564bec2b456afce6324ad2fd3a19256cfcbf6ab4c528ad2fd3a324b1142a54783791ea55cc666313)))
(br 74
(k 9 16 0x414d352ac43d4a555919415864fd311f62be32a58592741498849cc6af52c2c6190b52c64f5a3a0c4388755889a127aaad2e216ab1eafb13189bc4f611a85bec8fa2685b4d1952ab41ccf64b843cbd0b8c84bc2cab28e9da1c34e76858bf3e94709746ced0f31898fb10a4bc4c1f69d27eab3d92f1911984a1617e8525e273161b2488a1615e52c163e20a9f94b254664e15f199886195e4b94aa126e8b8488d2844bcb4478972b55f1911e4bb2457bc46489ba1d6a11236a1ca55582630b55a1de22ac55b0ca54bcfe26f31e6529863ce4e28679c9c3cd872505ad0d06f5828af232a53247aab5f61e4b528698a34a9c648c8d23d919a991afb1195795a30c695abccc989b3c23cf15890941519a985896a64c2686287090a52e4b5324f137c4c2e4f137c1c2aa788891b6c331898399e3512132783afc5c93f4c61283cbd26324f11e266ad43e9ea3c536b1126b90f5649aa5a882a9572970a51aa975ca3c1473b26626274f126258b5536668970a3989312860e930a14c4fe0c68336ac572bf858f1212cd1071e28ccc5364c62624cd5324978490912f1952ab43c4fa4dcf14d93141ca553913107092951eb108ca952eb97985cc2c294b94b94242e620b9a0c4d091730b9f9bc52869cee126683f54d5cc14668fd1aad39dc252f1f12e2128cc9c939e3133d8d52340e46348c2c46a5d720f66ac24988f64bc4d9a1849752a3c13b8983aa7617314d97254d090f30b03a9cc6798c4c98a1229b538c84e63331859b59abf55850ca18c8479431993ae45cbd44d84c536b9172bf93c1c08d96a5d72294b926d565a8509f4b95f8972acbf14a4714a5ca3c09d4b9d6c33109323c7f25d72a18cc4d9f2b)
(k 8 12 0x6499eaf3d452945294fb568ad3ce4b11079a6d625b8c9232f357833de7254658614741a56cf7ac144c56e619924dd5a1a682adcad7a8cf0cac910ead25623c52cc4cf97a6ef38cc24284f58e808d42afcd561a8519648f10f19da1c78add5a0ad64a144696e9716a21d5a5bbc5e61e33b0a1428855a8d36a8f18dc74215aa0b742b0d122bed53eb242a75f3c56e3ec43cdcd516a929aaf19dab4529aa56852a5e5a2963225c56a1456b55921aaaf2dc929aaad78bce6313)))))))))
(br 131
(br 99
(br 95
(k 9 15 0x2ee467b2bc1eb1d31a7491a1645dea0af93c8d0b3dab411228d2a28cbb68a35276692714691c7491ab55e48d3611d37a8c31a6c518455827d31891b44f634458cf7230dea38e84e6467b18d5aaf85a642565d9cd2a4c92712ab91323f4deaf91839ab499aeca70f546a0c8eabe2e2be16b110d4a891bf48e8d595c9c49c93ced62bb3e88ea749391507d2149d1ce77278e84b51da88470fe4f3b26249d3b3ec2d76b17a842b049d4d83f50b5d9f41be167527693a6286827e7e9666286cac1a6621861abb4a8a893b8583f939317ecac8ac7445ea27e83fd8e16123af91e4e12ca895c4f035a2abe479daecfab112b3c87503c966565d8613aa5662184792361a9b24603d10cff2713cea3f52710949cb3670eb310eb0d958690fa650593450d939d63a9d5ca4c42dea0fafd2068d09525ef5a88951297e9f64b635c83cbf44c6068d12a8c8415a323468929f49585d8d9a40c8cccc464fd5c899b44fd4659b2319a28ccd958f59f882d8cf52628c919b1b36670b2f9232661f6a609d3e90a4698c5693a609d4278f69c87da0c1616f51eab89150f6959487d2760a1eb292e28a9ea0fb5f9298c3e93b0506d859254fd514b4aa434f5494f24e9254158275b4ae4989313e83c98da22533144448cc6d14e891a0c7b4a87d20a91a0c828f13e929989ec46912344fa635cb364e20679123262aac0d333cca4750f13ea1a48c1c646bb98a6491b0441502043919034ce52794a9150f3291234cd17054686d24699a2c889e4459253c8cf1f222a2a2a3c46192cc4889e30d3aae5369f)
(br 130
(k 9 14 0xc10bba093958859938813ccbb49e3225c794552d47c4ace649855599bc5d9e61e53f274a825e5af30977993f2768a948690679878a64b108321693a7d630d3e88596339162859254664ef30f354d069f4a816e99107273e8834aa7da2af0f14c9611e7511534fce45bd25621764193eb18c841a8c3e9069f0b37993ea50b741a3e2edf612b419e6b708d49d3ebb3ea65a2cd13e5783ea7cb74e857c2c9398493824e8dd4e72af85a042be162351b5b8af93b454a27442a7c8589f4da958206f4fc2c3ce92526562ee2f2d13e5dc6c3cea62ec9f8685793f530b23e93f2b20e832758bd44e891bf41edfa834a87e9bc37c2d4a4ed4f2468587d2cd0daf9fc91a1693cbd261f4b34356e2cc9d28c85a5e5984b9ee3ea5216938589f478a730d2cc9d9bebe26e5e931061fd1a28268d8d2e4d91f2cd4a24cb34eade560b12cebe9312a2cd4a26c4b4f24bcec86c9d272f5d8529bc4989722c9d3e9672f2bde648d33133a291b4cdea9b0fd91a674f097274794992f42d2396c9c9989d0be8da288d2467fa79415652d93bec46a66255460f74f27b4591853e472d29f1741c7c12b78a368a1113ca54aca74498d11c6b28d93c346893916e7ed26c642cfd2dc5b9237e8818597c7e88185abe8a1e6b722e45539a9a46fda78a9d0454dfa3cbc417682d1939f53eb9)
(br 120
(k 9 13 0x2647b0869aaad3cadc929aa494aa464830fa86a4c24e4af39f93b3cd192565ab107b216217314aa6452e3eb726207d9190c81a66858953e647313ca7d5a9b25210b68a443e92a9f3cd3242c4abcc9189579898a1b2f85a641313aa8e161ab311465c4f3459192f4644ac9d0b79a7c1cc839d9e6b75684351a4c9e6652468593e799f442de69558abc9792f07f9dacd2a4bd4612556849c95e6795b8792e29787d92a2a630f2f321a2dd271275f3ce4a09b929e65e519d447d314da164564e24a8ac9de6954f886a4413e49d7c49cec52526f3928f38a9f497a468f9499d9e6868933ce2a8d0b3378b33d967434b34992715e8d79a5562b909d9ecf359885bcd5e0d18589579abd323cc48c64b95884c646929f491826663234da5442d1242cfa1bcabc8c85bcd2aaf12779ac429b25319257992312b0b444eab94f8f327cb103b9072568a640eb115c8858c83ca7e6d929194952d68a456ecd)
(br 125
(k 9 13 0x294b924eb133466abc8c8a7ab5fa28c9cac5721629cc649cbf55e2c4afa32912be3f55f39669bc6a8bb5284a95e66ac46695e5895a5da95fa2c45391651972ad19a5f19a5c93b28cb915198bd55a6f0a39cabd1b1715a099589fd7625c6f0f537ac452b356647c5695c3389dac73f4889fa955a6f5182b49ca4546244ad4c92313f3ea8d622548d2659a6f57c2c53893ab5ea5c88ca167914f8ca166f528a56693f0d16684a94f27455ea7f5887b12b190de4c48966c2c939111314ab36169907acf64e4452a66a3424a455ea7b858958c88a87f929ea7b0fe4eb157bcc254b148dfa28c952c6320f2b1858b103ac2d4620d625f0ea4b4794648d8b9e74f5c8f30a38ba350b7a8f32348b93379c648b93991bf422b3f51c2d5e25a21a79236b2a30aaa565296a1a354af07b948c6a59ec8c173415251915a52cf4f224446a5a3ca94acae4af4a8a4c945c9ea8358bce4e9f)
(br 140
(k 9 13 0x13e6aab4b90d527d5b3d13a45d72a312645d3e2ccaf79a542456e21a9108549d223555e63918af24428adc434ca5ca4e762444ed2ab91aa4aabe2e1fc9f2bde6b10915896e4fb346a8b74d8ad4888ba4e955c82cd22b71a2489175ca7d9a056a7c8e116951e6628fc8c9799b0b03cadce61bd4649ceca7828d5a4acc51f9dc5c122689724797bcd4a970b70f29f568939112b67624e9dc350a8aac52215ad522298a541e7553292ab1578b724c0f258c9e466316e97893a54a391ca44ce6317112569a215ad115a5da566224c5f0679c95a6f0c642ce651abeaa16268ab4914e5158fcec1664e448889a33b115309a3314a85f12aaf5886f14ba7a4e9f27693cbcd6f3528f322ab112f949392ee2e5751579a542c54a8ac7c8ac357213f85893d546acc646632661a35591ca42de7e688d598839906b78f838ac439906b7aacec51a461ab3199c5d9a8d)
(k 9 16 0x1171467e8f62e47a9722e4ff510b93465f27172fd49cecb1897dcc4c4b9344f235d8c48972b39d90929497ae6662be1ce77630919dacc495224ee622e6224bd3b68ccd9ab72624a936182a3146955284aa944aacc29582a37a89f28c9789fcc666b70915bacd9a19ab712a2548151a949f5cc2c068c9cfacd5d8951ea4a9a28d52966294888b30fb31488f53888d295a2cd5bbcc569464a89542c5195a344c14fc9d224d8a30793ce5e9d2167e90b3f496c9d2a9f5c92f262938ad2e5464c52b0b172568c12e4ad5189f47d314abf54a0fd59b5498a94aa927988d13e893a55729f6695149cb92bc568989314fab53621a435ab2757889097c9e2257c79c9d0b3f4f998ab54a40cbb296751712b4bb1fa81cacf398a95727915a265a2939364343aab55e0c645d3e22f3137ab43793e7d52a8c4f8ad27e623cd3b17649de731529311e7275789da4f67276fd13196a065752d4364f1112e97a3e4fb45729511d1f331569510653fc9e1a24c955c811d4c6bf634ecc66f0c71f5285c92b390c679c9d5eb105796130ca5114a8949f51f5c87d07d4f86f58d544fc7da23543e94ed12e4951c40b23eaed3e2c4a7378e20fabb0dea78dd7c1fd76578af798a74fc9c0fa9f5d87b57c2c529aafd98b351b23))))))
(br 129
(br 91
(br 95
(k 8 12 0x13247509509fc98a1a3d4892e45ca84ea25d064250d22b31132f56486a972711320ca7f4eac4a897255467d053aa18e9b41d43fa0d320873f8e71d50b44142d524af114278c350a2253a3d4b92523ab0d2e9f1a230e1a5c8b116288a62446aa33e829d8e86926447ea69b41847d729b1369911d4c5417a9414ad1d5c8f186a74ea354b90e24cd1f5cb0d3e21229dea7311d3d5f28726206554d4e633ec4d5a8b)
(k 9 13 0x54662456262ee132f0aca5c97a45860433a95a970e66aa46260da910da85849bc58815d4b092e46aa6c4bb0d273ca7c10e58c5436c94d55c88aac487849150eb5921294a2a7d356267f15a28258bd4b219f1b084ab65e679cc4be6ea5a7662444711e4afac61a22f3128227662f522ea1071439630d368ad0b12cbd41d4a28b89b0e28756cc44d9114393711d2cd7d630d45ad449e1a0d548c36122629921a2cdaa9721a4f966917a89d5355f6190d30d090e64ea1a1f49ba5cc4f227ef513f48c344c61a9d1aa42566a1048c95ea494d54363a43446a74cf98d2c399aa4e84ea461a0ff3f1aa86c25663d427662425230d36cbd0e0ca13d3a6acfc5d8e66a93a598d57c89d354db2f02b4a1a0a62878d8913993acf8991d23aad15a5aa2b3103f9f6366a821e9626c871cc7fafd253b250734d8653552210ad54fbd4a6831a6c9f91a87a5849e7f494e6bf0d58b244fe62939621a32949492cfe26494a3c7d9a44456c94c31762834b4385cd465f310f39e86489d4896e5f270f92644cca66208bb1a44bb13af392b36de52c8724aa8cbc1b67a24aaa9644e9230d97c9c948c9123559292f98c4c2d6621a2f392b34a20a748932d109f22661b4652a10979d5724bd8627c2450e9d1d48593c36b224ead0b38991350ca44e8489671356844df29150c95aaf1))
(br 126
(k 9 13 0xb91bc94866ac4a531a9c2e46f1731f528c93c562870b943afc509f66488707dcfd1f43ae464c4d2e32458ae4cd2261734b8ea1d7f17252508a3a524a63e917d82852537a45e213b25648b328492a3a204d12553d91d3c284b97886aa85933f262305469e92912a757d9931f4b8b92469d131918a11a22c8ea9da089d2e43aa86532b1625c84ea34852be94a2c4e86acfd168750c74c95fb0c609625f8ad788609623049da3bec1f4ae4ec8d4a0a19ec8e4e0a1439627d35449529439aac913a6aafe3a102494b394833ca5179b8b36aa8421494b5542bf2462845097e59a5652176870bf4aca64af16682fd3a529f40f32946c9d355f65fa5494902215e2246a56a8429aaf1668853c44f65210b498eb557ea1618989e4b0a3e256628d1628f92924a4ac8e62bf28a9ca368a931496464e62e0a492b1f3cd644691f3cafe52fb131496464391d8b8928d524a679bb340ce8d8a8796a8794aafe52a123e10f2510e9591bc5729f051c75a25c8b99e8952364aa949d12ab998846a1c792369502353f59439314aae42967a14e504ca3ca449f4ab0df630c4f89f4aae5e227489a4489ab592274539295691d4ea1c254d14eb0c11b394753a2c2710f331304f14fae57ecf)
(br 147
(k 9 16 0xb52ec5aca5922ed332f0fe1aab52b4254d194972869096aaee5e87078ca63eac8b52942e4b54092ad59e9591e27d2a20914aab4b52e68278942d597bccaf8f3978c98fb0c11da7a1e7a14abb2b47aa52c91e2274f129aa4c3646192f14a4b5c35f6879788747c252fb24af148cbc4341565f294a82acbe4ac9618919e33d0c3788f191cbde6a715a6494e252869aa4b5d8368b16892abb06da8a82c9b58ad21a32962505aabb318ad0d132aec9493a304a186b24b19186711f40894a55923a884a04cea325e204d12851faf8a13aa5c3389549592a70674e8a115b47da29d29e3a0634ea8492a9d928761afc495422e5e228478bcc3cd1a255e23c543239e894a844a5e2f30f24694278c8c2864624ab12e5e2cd1724351a435420b1869e43ca75f61625dc35296483ccf325555e32f3e892bcc186a194a1a4a572fb12a8689d92b2458972f1ac81e652a1035a5ca09fe5ead21a5092f7dae44682e4f32f7d992bb1f664886a14869fd42b16a9410f34d0cf29222a0a9a94dac8fd7c869ea4e894a54f55c8bb6a91128531668812e4d59ec8c4ccbb7d8c1aa8bba08f529b0d5554f2f14299858bd4cd358306ab29173418f863078b34f24296c336526753d4d7e9f10d978b9304859e90d518bb28c6aa1a84cbc434d542cf54229d3d50491a04888a798a82955a87aa8c3d52aad146b52621ea959488786aed9228451ad413a951e53eb97885ca844c84c5728d4ea0c13a857a86761897c3612a307d30d024688d35864a04e6a71515694e345423c4a4a62194cf2312a5395a4754355227414ea1c6a93a15ad58486a99c224712566286a7586304d52aaa0a75ea3d49d282bb5ca7d7ecf)
(br 77
(k 9 12 0x131569e64bd86f104891a4a9bd376183fcbd3779b244aa621466f3ea1a4345d89556cc5e2040cbcfb252629564c8c2b6be6a92f3d85690d5db5440b242ee5e0c13e942a5afc8d0e35420592424bb2e5ab2f0b940a3e872be8fa55e64951d48c37d7c998324fb5153cbc648b92544aad4c9afc7d86970d53c92a2ecb9668c107d91aec8a94ab1176810750eb5f92925acae43c95a1e5724747f1e562d5508bb12ab1176811254251d58b559219c79db45092abb30cacae40a49e4fb25589252aa48e62952857644572cd78a7c324bb258c618c4a4ce0a79493c673c885608f54c52945d4d3e27ca2a4a88b34a4a8a28b113067a2e6731d09d40962494f960bd494a9aa4841976992c49fa2c24868a14444fc959a2e46a9624fc361213a6aa84b94363a2544694258c349d13eb998d464655499a574113a1ab2b3cd344a972338b9458814eca45c83c93b2964a3b5314627c75458750ea9514e814bcbc4e4c94de524dea629e5e0ce8713150972751932991d448ea4614633cacae1729f27aa2a831d21a5888b5c8754ece44ea12c98fd7d86bf)
(br 70
(k 9 14 0xbb29e345173565ead1230b32f4392f79ae45194ac307d3ee524451d438872945db3646284fb8b91d3d5e611d64a1c5192a668593265f293cd86a714a324d57a850c8c50a62f166982294f55687da62869e49524678b343c46745cb24c5e6875c85cc44509731d0cd509ea5c85ca5d2b291470d61a7c8e9ea78861ca5f62e4c3086a1ca33ec7646cf11d0b988a3a879790d09543ae44c4a14f9114c51d43b36463d51d2af31263138b886c8c12b5594c4c6aa8a86a3ab922e55626f56790d4441bc675092e5194e3d4b99c850c353e64ca495a4610aa127ca335929538b910aa167c7586bf13d4f90e10c21c5c509a31f5f81aa84b9033a7d4268afd9a2fccf17e5c8be9f1f6688bf378bb2fcb2877a82c8a15fa1c1fd7e3d592cf89850afc19d7ea321c2fcb28fa5c5186699d422544bc7d72204b97aa7d8615597a1ccd17e2ec8b1fcb6bed3eb98883c97e43a7ccf1234399e2fd3ef517e0cecf518c92450e254bf182a34f9232b32928b1f4bb0e1a4f42e67a670d627ccf30d4658858c345254ab91a2589950e7d10e67a2eb5142868b17ab2410268a8c8b25e2e2e428c6740bd53e44c45ae4689cd9e34422cb250a3eb91553898222d42285a329246344979787f9fc350e1a219d428b27c33a8c9761afe3b5f)
(k 8 12 0x928b1355117d9137886ac7592162bb0d57cab4c92962b4a1aac757e8721266972132cd5f8ad15a8eb248e992b11765691d6491d58afd0f2315a2cdaa3d592324f158bcc849ea3c59a42450b3464bd562354f55687d8d550ca572334bb2b4b9091c24fa66a6478bce9e3c4c9284649435912e78858c74f564895434b9509f43d4f123ac92865ed543a7c2559224542324474d543a85663ec849eac956832a549f13a1e53ef10ea4a895a564a6aa85720b94aab48995a4743463a755ca744750e474d55ca857ecf))))))
(br 104
(br 147
(br 95
(k 8 14 0x3192aaf15e30cf54eac45b8972be5e264af28e1628ccd0b267ae51a1533aa543290a214af99e8d10a87338ea9d6184aabd63392522648d2861a5c885a46634e8b710b3f9469315e51a16c39f84c9427f16e9713246a8cc12bc58865494756185c9fc971cd2628c7367a76a71d02e52ab143858ae47a90e2c5733f4999ebb0b1419462ec414bb5893ab9498cd1ccb95b8a327446ae59e28c58842d65055088e8ea92d7d3a7361cac66833a849d6185320c434cc3ea4d1f5c8cd0fb0d0f29994191ae576204264fa9d095215254eb0c42c85a55e22526b19c634eb344a9123e87d9487d82ae5469f)
(br 79
(k 8 13 0xcd1e6294b9a599a33456a8c86929436ce59c955c87d2e59abb91a343365296842cbca28af4e8955c87586d2c5d972cd9192f254cd0cd5da049d0f24a99a8cae5e69711fac8b9436164344aca6462ab291ea2450a2ecaf3ac365e2e51911aaca5f2979bec97842aed9a52c94b346695e362c52f5661a2c494aec8ca522966bab87d14b2da0abd02a107992ecd5b98619e97a162e34ba99fc6692a495e69722a4aa8d724bcc3125a5d4c4aa2b0b0ea4b52b2357bc40fa9928576608a9d1452d04a8a5229682498d8a30a352b0450aec55e4610741a9abd0212e60b0c28a993eabe1a30c3e88a9f54225b4b5052aaf7885766f290af418af4b88c912752547d3cd343a94a3051a2bcfb45157b8a572d23e52883086793a91123ec14688325a9711142ece793ed057305)
(k 9 16 0x278ad2e4bb28e7f3b48c1198684f5cd2c52973599f8b921ca3414fe2ec1e27da26879f8ee1fc9ead97a4c15c8712521e7e13e5e935689fa3e8d52bcc388f3978b90cd46a963ec32762ee4612f3f0ad4bcbd262c4f12344994a9714a95a85e625c66bc43cd2f2f05b50a0a4bc7d86a723e41448a85760cd9faa68d0fa4194e21a834cc1420c9fbcd3221d1356bc49b8f34387310e6548a84fe0f1798f130e5e2e479bc6263c59b3f0f3789729585c9e2912b4f3279e49f8bb8991f9593f26f2b79cb52eb7041a85623c51d48c244ada5cbc869e30b0c625ca18e91d91a5e4de16a514218c82c2cb3c8d06b14384a88718d3a18d4ab1059d2f2ca1c439d53a4bc4b906cd528834a88358ce42c52f137328ea8750c743ecf1aca261ac7718e5e1651f43a458641478a64106ad78a44a9912162633f91d2b50e2c50541a849793323ec39daa6975babc2cea590d42a8c53843d555a2b5462e52a15aa352c651a28ca72e420d5e950af41a960a2dc25526b912a22a92d2c41a476748a72af78821c0f1a5a6e6332a456e7f1222348756986a302fa4c7f48aec4750e5b8519fea615b1352c418ad43a3b2331abd42cf)))
(br 126
(k 9 16 0x27c8db3c91897162bb9ba1c5687d274474fa48acc9b8874e93f78ab4bb4b91d11750aed7e176bf588bb0fe4b976a103fcdd424dd2e1173f78ab413f9ba5a651271b5091b4b54f15b3f78a456e15aa30ad46aed9f1311b508a11431b2161f646f15d97e46c9fa36f15b88da9c2154246e0a9f58b344387d51859ced1789a0a1767d23a9d021e62955dac57e2341e5e2ad11356a5d6e09523576ad11a8da759e139519771717e4b9e21e55a3c45566c94568790a34cd0ea6bc4fb151f61474f8f8cf9884bc8d0e95149b184ad33a49f68a1464bcce9f054fae4173054f99e284f108d4fae49d5f827d723c53abf9f8bf3348fbec4a8f166cec8e91910e3abc68f13066bc5199f81d5e2cd4153e274b95f9234163f334b846afc2fd9e2e60a9f1f63ecbf4e88abed733f518a102554291414dea7146cf1462160a24af14159a9f8db0c7888abecf1519170f191cc47d9e3594a919102a121625646f1668919f440b349991f4a8fab98283ea7cad0f189a443e953328a9cdcea1f60aa15b8fb102414fa32881262f13aa8427c7d9d6369517e2fe722049f2265f9d4874b89dc95e29d6184ec8dd64c34abec24aa34e9231062447537ced2af117244cc34ac159e102a10a9a2e73509054f9f49d13e172bf5d8bb10e61a2e7322e4c5731541a5562af)
(br 91
(k 9 13 0x2e447cbf9da268b030d425cafc5c8b989c652f3f0a1b189925c9ba7ea189aec2525cd8d5344e3226e949736382abc2948d1e73f4b87d285761f489a855e33420d4a8b19af3226af079a26654c87d50aee521fcbf19a4694b45106af07d4c89933d1a2bd42bb398898a5a5a5c4babd732d0f32e41325cc95e6cd122495e6454439732556c4c569e62cc92bcd9a618f324a1268798ab6268b9f8928469233f98ab41d67ea11254cb357656482c2c50c4c1d532cd25ea58489333128626ad57bc419a990cf79906a527e0a226ad78894a0a9f5f88d09156bc43e8e6a113ecd5d878cfc78cbc50afc7984f2fc793a91942b0c8ca0a13c79a1c6b96a948f97e9b9050cb2d2fe5247c96a45e2cd0ad928969f4ad8a87d0e28d8284fcb50552ae52e19aa515a2965a2b4cd5ca5c44cc31ec56a1cca28b1754ce6a110626576264a13984c9f61a0833ea7d730557ccc15ea5588a52459a14ab144caab351a1cc20d5eb109fa4d765792d22b373fc4d422b4b9122285760b3a0c955b1315327d22083a9c9532cd7888b1fcaf1163f95e830c333d163d4b93fcac20cc357a7c235ea6689957aee0b1b)
(br 140
(k 9 15 0x32b343364a9d0b14e84a67ec34899a951464b88310b33c9189cdc9da272957a942c53a27f0b44d4b47ca7a7630c9fb1bed2a1f68fa5d4ab915a15e8325d662b489a44cd12685986735082bd4a245873b0a1244ad578cf5dc4e5230e1a067bed2a52a0c7519e912961d6c69f0956793e58aec24e76899311273b7dab5731515a5d82774b4e92acf5782555ecf27d724fd2366867a449f03ace53aaf12e2449d57cfd86f11665697244c79a3eb95291f61858a74a5894cb69eb910551b0c51d2e4692996a2ecd4f8c3262b914a56986a304a92646ab49f5caed9e142c30ea2c576186954fae43c49d262b94fb357e164c327c528834aac4678f23346793f4b4197e5509da0d624f9134ed9e14241a942fe52a9a545993ea9a75864757ccc49866a458620b0b08385ac452942162834e92a48b0d5e29eb920aaf30c46a5a27e9ca635333b353e0df3b15e2b6774b173050a156c4d9f1b)
(k 9 16 0x67cad3b3cc7ac7449962162bb97897798af142bb67c4c928bb176f31769389bc43ecf1414788f1a9abd3e3ec5cbc50567c6c5c84e586bf272cf0cd91a7c7ad2d465143f895a2e7d5f8a167c4c5f8f3103234fb3458bd44fae576176569732f1862ed9a5ca0a2b4bb176b98b90586a7c435722b546091a1d3eb95db3c8ba0a4e4cd13e2ca5c7a99a61a8c329ea2c8f542aee523d44ad0ac386afe6610ebb0829f53ecd30cb97889348c37b0c4154a7a9722e59a246cd415869f0c34a8c351a2682b3e3630d13226415e65f98624c4f8829645149d2d7297091a58e629666d14a517ef54e8899bd1f94a8c2c4f3a288710ebf33e2627d9a194737a8a5c8cb15caec5195a5c81f52d4fb3479c4d76f10519be46498cd0bea3619053345197c3c5463c60a262a766b0d3e14a3c586a344c4ad870567c6ebe8d0b11730533450a0ac38d8c33344b5ea4561a25a99c5572fb21a336365cc144157261bc5460fb0d46ccd1157dae446dea669055ca3466a843e92a469314b59af15d827c997a89f6698627d723349330c61a7e66a313f4393e335423d61a28499335e24548d10e3fa54454faa313fb1a7d72bb5f85666f2523a494b1ac99b1b10e10f13334e71513133559475139b959336372d21a29622172952945ca2ef59682e506b1172cd8abec20d2a4e89c8879fa758621abb4cafc27cb99684c92a4950620d3eb1999374b5418dc143aa2a3360a41515262752449d6184acc427d2b2d089ab4951d663154cbc55f0b)))))
(br 134
(br 147
(br 79
(k 9 16 0xcf0a2ac6b25f857d15398294d17257d65052fec70b20a48885a5ef13ed4b28a9cc15724a52e19e82ae4915d8788bb5f85d9733982c2ec69313d9589197858bec4cb243a92a46bc49cc1616a30b5afd05678bf25c50976444f14b97e7b17e2451a3c8c142576274c14252e939783ea641e5e32f0ea43932bf0aad8d579caa30585cccac92f8c858a442e267a54b89e4fe4b87551ae4af788952c457922a3648a35f8b126c1fcf28d8f12c53a60ae49b92e2545c9f6da2e4a112e419f4f6af82d4c3550e4652a2e433a857e3060a105649f482a543e8ea4aa0a6aa855e0fabf32478ae4c15186491aa309d7894260c1636c30509f55e354f510a3ec145f9aa9921d6233c6aa647a9ab2908d7a94d4a8c92c5ab310ea988c11828d284f1a29ab4b11a2e5465dafc94a8b05ab843ab4b91621e4a14bd727f20a2e4a1136318aa993e8b16aabc2e52a324fabb3d878962609427f18250aed4e12e6491af516250a1464942951765157275131a5a5e9e8c958b552323)
(k 9 17 0x2d5720fea39fa4c489722e60b0b27e2e4bb23e52e7eb58e8b56a891918914161687064c7d46c308730d092856a245724253f5dcbc499539785dcbe4647c4b94264cbd86a7123978630ce3ea0c9e96282c8c1cd9220ac93ecbcf60fa6acec82c2c31c8d0e21c5a9aa355433d1426a8fb284f1324fb2f61abc57936518a115e991925dc8c4c976285932f3d8c116a4ec24518e6959765d499330329fcbb20e7e0aa3290a6ad8cc73b26632c2d23438b527453867588655a9733916a4e8ba1aca791a171d1621aaaf425424953ac90849cc5399ebf2b61afc54d46274a157882abcc12e44995e5387151ad459e76304b9a9afe7210951afc42546b524633942414faaf649231465098d7609b5c9770509b5dafc5fa0aa395b3c415925c83ab250548c56cbcf62464f4fd0e325092324ec7c1c56b3f6192f0ff2312f25ca14889fa5d92c3538b926c918bb12e39b265e7b1724e4c94ac9b063174615685d0870b95ae4fe2132f5d879275090aa4ecbce69303f976634fe7613a634fe161927f2ee468715318d2b4e86121281256a14b946c35f8f12fc91cbd050830aa46cce765553f18e1691a1c2fd59102508859b5635541843a8522c35785fccc3254610f515dc8c6189dafc99ad6722fd235689d46d924f04dab4b92bc988cabb9198c29c3caa23c53abf3989b272b93f856a6cc351878ab282a0d5f532a22e5e22d4f1889110832fd3b3982cad9e95097192a36183c9475f42c57d0b58a0a16a64ac6a6b73f85dc8c3c491324bb99adc64882b0509498b92d5093058697978324b13dccc82905265621927d43c8c4392397854ea2b182c2c20b0b9992f2c6a6b70b1468b1488b14ab0d5e77))
(br 141
(k 9 15 0xf508d465629126e466f0828b11be32afa8c35632b39d83fd7e46870ce4667e931e26489d3244aa46320de4aa8d1ac31053563252c82ce4bb8b8b5414f148c5d94b414f19d8f12ee468d162234b10a159b5677194386489921de35906d4192a2a2aca362e1e2914c8f148d0e4644abc4516b33748cc6b10c92ecf19d8bba28992547a98c51562659cc16164e4f10b59e9624a9aa82c641dd4623477232788a19b98d622c5594a8c94e60b0b61abc1e2873049c9e2b90a341672c31424e5922e60a0f33178a6ebe15e5caec0fe852ee46a11724395e1867ace4850af8baed1afb058aec60ce5ea61c142e4af2ee4641586f1a88ac858aee46a126213661a54b19cb2412254e2a9598bc42ee8a3d673058585da5515162d5297098ca7c5d8bb918bb5a9f62e5e28289c9e25dabc4aa0ab90af4a94682b0d1a5645d9432304ace546c90c92ee76f1187054d8326a634986468bb9ecee32cf1ea578b9244a12325a993310c998bc4f2262ad15a9129638ad41fd66a112236a962849159b2430c939d85ca4cb330eb2f14385c9fcaf15e24c398fe57a0e965dad48493b9ca6ea582447fa991a73afb2498893116d59dc6422ab92be76f1588a11e2b9162f513e57b0e0ab7)
(br 153
(br 91
(k 7 12 0x116bf1054f8b108327d63053c42748726d7f311aa78a0a5fced16b927e4e82cafc7120ab90b9262789657e9d10648ac516c30ad5a856ac57e09f8c992710b327eaa95a846aa452e19eb516a649dc64a7d77090d54f852d5b11284b15a9170a12c53ed58c8489630916331648b90ca27cfab12860aaf)
(k 9 15 0x14b43a7c8ba52a288b9dafc788875db3c177175f9054f8a32ed9ef513e24694a8d9e284b91633914285142a316a5ca5d7ec30c35f8f58285aa1cf54dc5dc162e25c98a8abb91abc9792f6183bb255e24cc325e21c939d8a361a5417258a0c671d5868b5f83babc5dbc5050f56492a255761d4bb11a1d60a78ae516bf6790508d5cafc649e21d4935faec82abd3e12723082a7e46af1261167508d2c50ebb91841a562e4ea8b618b12e491aed3ebf05151a6aaee462ede282878ae43aa8c4ad1a6a86d4faed7ecfa8a6c5a9462549ca2d7e2d43892ab32452e35448b0c518d55d843aed2a2ecad45afc9c976cf5c848b0c8b88d6aa1c354f624586162bb2b48ba450e8b0b69225dd46222ecc9ba9179c84db25aa8119e244a161895285aab35783a9153550e4d9869f16a22d2acf115469622b4a16a89333c6a962874a875162874f8a1115468ea4e90a9f08e9fa55860ea64d4c6187567a2c1d5721e4755da7d36bf05fa34ad8a8c32c56a27cc34a9aaaf988619ab3b1ab174bc21d9261825e768726daaaf0853549fa548b9d8bb3262ebf0bf42a5e354a34bcea354850aa3a90abb8ba7c4f59216a56a8cbfaa8b52b4a15db3e1319186b394512264b0c60bd65e1624d887518874152eb9146c305f162877d9925460af54f8bb27c4d9461ec40a4c871369f5dae44093e2049f51b0c4f89f205462c4609629f5dbd57e27c8d3248a9ea29b157da46aa8790aaa0d2b191364aad4c922e8dbaac42c27da2a925147d7da32244a12c6ab2f0b14198620d0e28c3d545aaa0c87136469327b27ec340afc2c57692881284399451b576b1a48a2c5e72163398cc155f0b))
(k 9 13 0xaf4ec9dafc2633b5fcdc2fcaf22e774b27e0f22d517312be96b71375c93161898bed462c69f2c6bf5d87dced374bc4fdf73157c2c15e43cfe16162b930c28cb15cacc678ad594a1244b15c9868b1aa509223542fcc6439869558abe77190cf5185f99f3b0bf27ec70b48d762965888752c85d8d3ea32c62c70b43856adc49a5e773f08ca5e85a4d7e48c4c6c70b4f88d27691a6d9ebb5c89da16870b24296ebf058adc5bafe768b6188f827ec745978439634fd331598c2c4ca322b418c9f4699c9e8b1829f413f63978671f60b0ba2c8c2eea25b8b1d54b1d1515145318b39fc7e164f418c8748d2ab112a61afe333b57bc45f8bf8e8bf27c5fb3e5657c17ecf19f375dcad4b4d822d864fc58cdd772b1535a96695d2d6e19e598af25cbf33d475722a4bcfc56843abc56a5daa1ec59856acd4687648b35b89117ea313f5a9724592f59a5d274b12624c875196656d555867e1628712f2f0854092abfb1aee3217e2c4c9a5a8c5f92e578bf2562fa764393697262afa5843afccf19e3e50e58dbc21d7e4f8bf67a6d77510859d95e324bf1928727c24c9f4893627d0e970636493e1bdaaafa592f25e5f93f6326227c7521e5f4b5dc664709))))
(br 124
(br 141
(k 9 18 0x1ab5985abc2dd0b1ceb21aa3ad65e2c30b789ca42ed9e7e8b55bc245d8735b9fb1d0f10932dde3139483f543418485b99e732ee3aad025592c348d3619b1748d1a142c37e8254ad4685295a4a924d5918cd2ee2e61d443c4d591986fd16aaa8c912af1ac8891e29566c2d5e2eccd0ad59cfe2bc53ab51a0955da3458831b24a15da6ebe334f10ae6aa85fb2319ac319a2ed42648a33342ed3657a55e30b4f8ad2d45a95e324b589a34508850e65da55929b3f59e1aaad10ea999e235aac90f11cd0a15e3fc4daaa10f2474c98992b20d9a5095324c1febe67c4d5ab55bcc4678a12b49dac5e230c518bb89b3c919869f648af23a9f1865693b58bc43c4fa1e2ad1e27d5788530d3e1f41f582ad67b25fa073acabc6195ec9858a5abc45cb318d53a59ccbb0912850e33caf2ee260fe579f421cc35093e8558b24618a986f1aa7fafab626f15bc9427d76588af858afcc49b1fc85abc0b32d588cd29e62b75a846d7c9698626c9ca8e16af2629c90b12a28d1b5f5da7c234914393707f1ccfa42c941ccfa46cb41fc91216a646cc562b7648498bb578bb4fa35f6f5)
(br 120
(k 8 13 0x12316a5bccc4ce4a21c0aac94aa7e46bb1769f8c909350aec2549b98ad4998429f49289513e62879fab52e4c47d26cfd2630b5f8a13244944bd4745cc41664a22e62919fab456942bb5bc4c929465889b5a867ccc859173f50b0c44d6e2cc599135b93f5aa26620fe8590ebb216bf10b5989e84db556598c8d769f4ab340d54fa644f42ed326acc6469512f8993191ab6a226292a96ad5b833d2a568c910eb13ec94356760fb3b92c4c284589f4ad9280ba919ea85aa21c9f4ac8dfa25f114b412a9f132355423555a4a98ec618c4c8992b4a13192b139fcc616af)
(k 9 14 0x18699a2c14256bf5265b889c2c89adcc39f8b72164ca2e6f99a5c439262fdfa17f2b5b9172dd0b16f0912a9291350bf55e2dd0b1255b858c9464c4e163f429662b78babc8b96e7ea26cf998a52dc3d58215f0b52bec3362e89898c5deab516a1f562bf16e0b357cb6161bc7f14a3aabc328eabf7ea868a731238491d7a82868b2d025ca32be2f5196bd51a3d44aafc7ab2448d76a1146579772d15e7accd361824f8fb047a2a84c957c940a54b95e5dc968a16a9ba5c66a6eaf7acb6162ecaf14a12357a94c34aa5c0b1579f64ac90854f8fe51884a5d6625d8627d7648d2d4744752e5dc955ea17ea042d4bf569ea284f517666a622d5ea56840bd55f334689693127c56a635191aec27caf91ccd3644c5a943335b86694a2eccd4a9314f55b231865d95e519239ea841d46199542424cd4aafdfb2916e2dc28616c31665bd2d2e263233d4b714a4c9222452a5653150c2d5e052471a8c8d0b66891a6c57c2e629509b918af2fe16f55d84a85fd555b231235695e25e67c4d235da6c4b97632626b78486793ebb2b43ea62af033646af3e8af98a6c1bd2a16731669254465e4941f59a4acc4899553249b92a5aa157c2c2b56a4948990f316488babd42b799866a7caf13130c2be63234aa5c98afcc90bf458c31665fcc52e2fc9da2e91cf51357a85fad5)))
(br 139
(br 91
(k 8 11 0x14b1196a94541573332ec14258a0b1b4191920ab920a84a84969923563331998a5c65e6af19253d42678669aa27cd55ccb45c9ab092229d19a4652d6a9391aac99793f3305c9be26284b93550e2e49166cfd2eb32362fc5ca32cd4242b57f31998245722fd1956ccc9fbcd0e23f5309d2e63eb316a969532e4d58ccfd1b0ad15ab95f8b996a0a244ad354295064895ab98ccce762c456a335315a415728c92d1ab1998ccc96a32f3578bf16a356323ccbb96cfc2e4ea5d9221ab1956859262ad5fcce268b)
(br 126
(k 9 16 0x11b2ec56a5c2cd462328d5db3c49592525425f867ace331d1465d8569933f0a1569bd2e2cc64aed9e254569766a92aa15fc4c5684fab458a557e64858c7c4f99227c43b552eb38c8b1324bb14a64a5c4aafc40a369f50c245092e2853e2857613d465429f588266d54fa857ecd11623446a55760a158a0a6690e8b08fd154f8294b0f24fcbf4f7da8ca790e53d42bb4f8b12849f28c99850ccce615b33438ad142bb89a2d7e2b4a12cc8118229f673ed0217681255421068110695102a38fa9452c874092a23a81276955088759b54498d54166652d2311f2ce8b33439234fc91d2e9e9f4bae49c846d57b0a73051059ca2482a27195288d35466a7c2ca3f474e52a11abb11d4bb5448cfb4168a9f5c8b0c947d235922e46a91b230955cbecc90652e67a2ce2719488890b3a4ab4235054fae5820fb22a8d4888d408fb4fae441454df7194197e1733946a556225494d844750227d2b190d599882a04958593f4919a5d91d334bb40915334bb4a8bb3353e8d2a62ee462ec589aac99d8c989a12227198e98d42af)
(br 140
(k 8 12 0x2ec59b34f31722edaa4fe1679cc4669726a8bb1aaaf79c745785ca5c5caed26172950fb5ca05462ec9733c4a94b2ed02324c6af59cec32546294f33252e35435696f33255e06a9519450ca452a044a871508cf59ae45292ad55dc4c64a72334b0976b9508b933c2c2a5324aa6aabd662442ed4a810af33d7664a54324d5578bb3249167ace2617267962b5294578a367acc3354a9f0cf2fc46962af398cf2bccd4e91317e48963392b4ae8bf2bea7115ca543353d458cd4f89719e4f9572e57ebb0bb4fb34af4ab5663331622c5422bccf598c92c52a2846795eb332821d42850972ed929515e5da9425d9225caf798cf5dad5021924fa8c508e2972bd3a0af2ed622bcbb4fa542857647ca14ba94508bb40ad5721164092aaf0c22e4b3408b52b4b92cce29710229c9f19a9713e955989598aedab09)
(k 9 14 0xb93d646798b508b49ae62697262205ea2fe26a301cd4243c4d7e48cf34faec7aa623d45d99b314fc6c2c5ea24ca7c8d135c89f0fb52dea81255461319c99b2344c508cd7abcc48d135c8d57ad2d5e0cd5f99e4f8732055ea14c491850afcaf33e26b9162b08e26abd57644c96ae4334bb25caf96a0af5226669454f60aa10a36795e5f8872bd3e10e9f33c39afcaf4acc6661466f13152972cf15a12b395c99a334b93d451a1d769f172508b1334b223aa10fa7dbd502285314aabe3751192828fb173055191b1f6b95d827d72952c299a048990e2e44fbd45ccc666bb5f89bcfc4089f5c9134c459bd45196689ae67e4ec52502165615cc4d772d0cd8a85ccc42fe62f5968a509693ea1a4ae460bd60b334b9334951d09598850b3567150e65cbec8a8b94967305040d1513058a567739928fb122b37a85ca8a8e8b37aa047a972c128a7a89f5c92ab128a8ea8692295133343353a2c5729f2769f8722e62a355229598cb55f0b))))
(br 89
(br 164
(br 91
(k 7 11 0x58a9452a0e0a2b5e28b0a1276262858615af10ad85b550e1746aa1d723c59a1534753b131cc5163a6aa1ccd10e4ac9f8287d79ae69653d2f09d85a9e979f443c242624b4fa5d1928750b0c414ba43ae45cb366697)
(k 9 15 0x1e72f474354b16694b10e58aed7227cd557c8c5c9622859f1323a27c4296acf2c42557657b5647091e65c95e29e9f2e44f9aaaf918b189bc43254616a64a1c50a9576109528f15c99aa30a1668a15caed3e4248488152a8c848a112d89a55724b450c254abb6783550f0910e498874fae42533b508a14fb349d9478989f13f0933666c34b84a94a255726112f898d504b992a5b56764799879a54b512ad584a043989d9d49f5c8c399844cce8114a518488eb3cc32672f3ce5a44c336773319a89c55aaa113e205aa27444b3586f157c64294875185ca85764cc82a5a991e2c922a96a8a78832cfc96d14d58ea1c4e92d6abd49692d4381fcfabb4cd260959fa1d3eb909510ea18a81d6264392b2d38895025a84b9324df132aa9c9932f1e24e9730599b0d2e4bc286b289d5c6a89244cea44d433f0b93085c9d499609052ae732e4d550c54456b24c52d89a0af115941506495190df0544d0256456943452e42ee5a8cb550e41482c645c9aa184ea1ccb935543151c882a0cb5132c90a5408829f5322e4814a9bcab3357c2c2948ca0ab912ecd9991f22a232cd94a0b33578bb1f6af15e8eb24509920b98f8ff3f4b8952e4a157b5421cb94b88723a6aae4fe939d85d86f6490e23a5dc4d0535443a7d72971e2648f1326b225cf13262617211d433382abe162161e2a12748eae6266693b4a52a21cc91926f20b1f12a668a11c60a9f99a5c464fb4a9131153c4cdb1cec6489f3248f3350abd862e4a5109294b99dccc61a265cc14578af2ed4a2bc82aed72fb1862749da5572f13259efd))
(br 159
(k 9 17 0x32489aa6326771b25221c57a26f392bc41465dae4f5968b950992335e24552d14a4c65a0a13790ecd9bad498881355eac91594bccd88850ae62afb0b9968cd10e4ca5662f157878c551d0f18aa3aad0cd254878a881454953565ab919a334956186d2d443a557215a5a90b13334957882863a4b62a872543a91d0e250c550ecd6acc42e5312276196bd52f0b050a44a52e4cda78fb3c55e172970d54b9292e4d57d8d5648d578a1e7622c7892a454cd3c542af26627478a8478ae6263c4a166894bed2a97618a322a668cd5099244ccd10e9578abc2625cb0d2a0b978b0cc9898fb3c59a14256bc48eb549cae50e9785bf41228b4986acbc668b18d8bb6aced0e61810b5f1d62623a5d5ca4c5c8b98ea5e2e61623a84cbc298a6aab1f2ec9e2ec8e14cff3b09566c2daa8726616a6a9c65e08738ad49d13a7589837a844e9aa7166875094a44c938cb46690664b552ac34b81854a568815094b284970c2834ab5420592204a1255ab2f10221c8d9026f528cd1428708343a55ab0b15d3c4974bc5093acd2c84bc4d2f4089493940cb433506d54ab0d5e33485d3c4b85d94a3aae65a3350b338bb0cd99a5daa870cd4a84acf4cd3392f42e5a204a3a5e956aabc2167a4b4d5071969aa974a84a942af25d9ac34fc645c82ca1d422c487648912e5e20b95899aa51226189d669722455af1458b9232c31ac488fa5682e9fc3e9864f4e82ea45e20d249c743f974f35cc4c47542788556bb1d212ad6a8d55ca1c388718c8f3789114a494c6408a4332bc522354488e32d24af15cb352eb7)
(k 6 11 0xc914b1732d3c51b89a4c9f14628e761772d46c25572b589b3c3c4bb20b334bc2c618649bc13a7f24482ae6269330d2e1054bb0d3efd0af9627f3241fe2639987058d8cd44c66ccd2eb7)))
(br 74
(k 9 15 0x50a3eb93245db5426e5e7b12d1e296cc5aa355765a9312851f2460dea147e5ad55cc2c4d91f294d59396a26c8fa3572f325e324b92d4859faa19f92935449d3a94ad4969274b60ab98fb0c799925d8c9618378ff1319309334c30ff272c8d530c6aa3449ad49d92946ea2c919226d262eccd4c9e6f1988a53348499a7f3f52711b4fdfa93b0d4248c4bbcc0dec9519274bb0e3ea70f51fd62234f14143c59b1f097b1a85720fe56898bc5731b1234699278aaa3241332d91bc662bb4d8c916249572f11ea47d73050b14e8a14157222a82ae5e30b14256972f39392927493b547e93146ae44699247e0aa361a7c3d92728c22d625932411d6250aed2625c49aec265e2a3858fd49c49e7673848a34cc4b55149aec5d85947c7d13a6ac96164fc9c49e77091767ea2a9993a27c42d76c925e22abb85a65e225c48d3e85aedab314d8f13546ac2c18d3654e4e9f66885c9c48d0bb1a769393b2721fe8327b696458915469137e8a4c4e1627e4ea110b4b88b5889b49d3f1f25a25d4257c5dc2c1d4ff2724e7ea16613c4166a285a4e7ea852624e7f276a6a16bb5887ea8c19cea9b217274fcc5722bea71fa2c4829647599a2c49d922531f4c56a16449e2240c7c938c3315c90b13e0e7313abf5429703ca74b93182853a634a59247c5ccc42ba84eaa361afc0ff135d9e230e363c4f51773b11b5dc4cc3a885f9728b0c95681d51578cc57ea31aa2fd727885f99313aa8c911b45592f198aed3611150492a0b534e9058d9e2a3142285726aa36bb192789765f9223e8f11f53122a20e4aa15c9fe4ecf)
(k 9 13 0x1e25ca8cbb46c8d92c414938dadc8d8b9424cd998ad1e27d20ab951bf48297e66850ac45cc14cd3f8669730b0b93c97e66a0ab74b8892b4a0a5a78a3eb90b98297e789f54617e669fa8b0c92fcfa5c8cd46c85ae542bb1ea569fa2fd0519b6120ab93c616a317e3c55a5c882a4d6e2745860ab926241572f185a5cbf630f1589371425cbc59a3d4b9828b90f198973535f8c93c48a99278ac478b3458942335727ac16363c446cfac9284bf1263c4b985ccc669095088ea8a84a85024c4f56a8f54245fcc492a85721720db2550b353178c8d769b0a52e4a1828a120ab95f8bf1faa16684b57250afcf19f85c9e27914250572bf142cd1e62e57e4b4f12859a0b28fae47ea16a182ccd2e172f109b99d42cd0595c9420b2b91faa133c163623685a24335022fd3a789f45f87d1d5e247e0ab951b0c668f3a293a6a9722366ad04a99e74b1763fac4798f39bb35422c451d4c589471b162d5648a11432515a92a7461b544b4a166ae57e19a50afc3f87979942b10f33cab49694d8a95f33cf316266964a192ae5e2058a7454e22a0a0458bc4fb2509d54d823042c8fa9da0bd430e3612ec378a84a2a722349da088887fa09644ba04fa505420fa8dd053d8fae60b27)))))))))
(br 125
(br 99
(br 147
(br 79
(k 9 13 0x12ed11124a88909735a55a2ab27a4950d34546c107b34d2a8683d9a6958cac44f4fa1a65308358c652a23292c843c91ac14488ba168aa24c1689413c521069185063ccf242d21699ec1d5253c91ac156abc799122632124282abc3692ebf4e87b0f6a0d9c4962e455e7215683c9067d141319e68545429b0b99a0658ca6ccde67b58828e5b0b21a1e4f38bcf428cd385a2ebf1e68bc841c481272694e90b3cd4745cbf42c1582f51298a9494944a8f21e32d51d36164945895e60c55e6454419ec1e5466328618d471724a8aa32f3a590d29b150832067b15a633c86346c5c25c449827951c2c5da163c62af3ac88a98c5186d30436c54c63dc5c3069a45c631827551c2c21ca6318754ccf7235f89693a9725a5793a7b28217f414e8a0b451ac182ae44e8f3969820ab0310b35a8c4650b3dbcc59d05485ea448594855a633c9030b62f8d6a322a35bcc489826898d1a4551924b0523214ca782bcca394f172427a87d20a75689314952156c2da6a5)
(k 9 15 0x13f4556283125215624fcaf8a88aac61a9105f9ee1a11a41946af8aab45397e2444357e454a590ab55e2b4a50fd5d84294a4caee7e3fac49c95aaf2fd0f23162294d50c6182631ed06b14797e2bca53545790d46522b19c8bf11a3dabd5a10ebf5dc5c414cd2fcd1578305465f0d182a3c69abd4a1a2af1eab14885fa640bea343ac4a55d8a32467f12343afc2947b14a51a1eb21cc929ec3d90ea590abd5b0b1a2305ea20b0b52885bd4d1668d11fc3fc14389ea344fecd0d12559abfa384c5629526268a7411ab13f95ef50235a24ad0662464f60be57b444ac66462549951e2acd4190d216f528285b4444a4a869174350b68d643451aa09193d43da556245d0d6acf41c47f7a9156887f57d23038c8cbe48cff3f45e32cd48899a2a60afc4653324b038f8a090d6acf460ac4fe910c181a955aab0f54151514b19558b910b5292ebb22a85aae7e1156aab49e860c15ea22af53459aab1ea3d632828c14fe2ab13f882a947a8f58ba324151927ef53d93f2932d1a290a754a0ee32a54f512b2d8aac51e18258cf52114a588529e48d2c4f6a741412a90ab53234c6952878a5456c8505262cd469215253129a98a4a952e446a82a6bd563151151ea92a749084d3f4da9558853a054b41429cf721090c96661ed4eb152c6421d5a66a0a14d52c864a2e48907758a544ac86922548910ead13f3bb343e8992951221d5b2198c2d5ef3))
(br 102
(k 9 15 0x59a7f1127f154644566a354b17e84d522b116658b56331f15e538952e4fe2e4d18885fcee323f45894a53d7c295674f2bc3467a496a29a8a57e848ac4539225da96333f3781c5a2bb1127e8912ee32a508acfd464e8b94893f09968a334f5dac50f232368a9150714e92a46c667e25458c663e1fc4947105f99d8e333f1a21114d51a58d8e331f4885bec71911a53e331b11a22ad13f8d17ecdc3f52a4d4fd688d519c9116248cec418cf238cc7e721a31146c3d4d13f87eb467f150bf4a8fd68c7c27e8d3889527e9d418711fcb197c8a9638d8b196c7d2319a3aac559663f898a24f522a91b455e4b45f9722bda22cc59a94688d14aaaccf390d1558f22cc8c96368aac51566b1a1e5a918f887274a30af8c9a2a508d688d14aaac455a27a843c7c295664e55551c56627503d4deb951887598454e21bd2b19065255559684add6328ab4556910b129468a64de14ab31ea4c5a21dcaf9aa651c632a343aee7f0b1ea22a9aaada242d03217159887aac47125b0b1a24c5ea8d465222e40a38aafd1b31095275562ad1ad108d040cf53146a244c5131911ad152840a544a91ad15599c346163451a23d3153e32919c8992944797e731235894a4c8a346d3c2ce7e16634519919be9e0b132acd1e5fa1d7717058acca590a16242d18887ea54b907ba19fad115657a6a7ec5412e558992255f318a87722455b46430b9f846a162fcfc2c51a8f08f2ad1a7ed3c588f58586524298a24f546abe2ef3)
(br 122
(k 8 15 0x45445563190a9b4e2a8c9538da7c58890a95a6f30ad2ed0e27d7e27643a14bb589332bc9d9e60df3b5196706198d650ea51229893b2b2a6a1e662352d4c5e6b18ac2c4350512169c553e0c1afc0c90c349c82950f5f81c6c4f95f15558c1798af1f33305da3c9f2bd631585cdc4ba428da2a4144d5728d8188ad648aac446a06bf1433c841cecb0cc441cfe3220ca715d1b2126a859290af308e64bc8494a6a98c0d154684bcfe33715688325c106b14797e7308d42c6c13eb1286bf85c549a858cc51b03a389f97e8706d5ca7c4f92d454e612d46be437acd0eb12629093f4b6328588d4fa95762953d52c8594f52e32b11318591a4c563150e2286a58c82ed3e47a1c5f468ad8ad30a2a8d57c85e717)
(br 92
(k 9 15 0x1154452317656c5c8abcc4394653e0a25ca312a519bc875694f5d90529eacc5de6fd021e7ead9d8bb8b9e7190a30b095b15aca1e7e2b63e3cd1f0b22a4d51915afd8f86f26b1f2fc13a4ac663e4567e27f194881fb679f9bc8a9fcbf56cec378952aa912b48aaed0f4f9189f9bc9f98c8f9159fa1c8a93f8c8a356cee1622b3b2068ad3c53d194a94f4ece44e66a9288d8aa442950e29446c5516ad11e5f9152943caa287a7aee2e22b171234c62292883194a7a628d8acfde6b12363f63e8b91f0f2224d146c5c688974555a468859ec893a8d152d650e22b0b1fa85c7c25e5a3cc5d464d46094b3711ad18290b0eb150be50d0343c5c40d0f1f5f91f2331710322b533ce6e3f5198fd2c9a91142cfd08d43c55124cc8fbf421d1b153c55a46d1f45da359115858632529ac0c81a1e3e4544551b038bafe621471f46d3323688a2a82c0c445153a8fd3051b4548a9828314e0b5322a2228c9fa95294466ab15439153a90326a8cc560b2313388a2a8cbcc1d65a828a58c9351514b9033da54a51631525a45673057e835c0cf322a8346c5e9e9f)
(br 87
(k 9 14 0x2328accc9c9192331599aac8c856c64d38acec3c61a8aaa24566a7e8a5122b18c8f14568b230953f856b4e6615a87262950d398ac62af312a309e2464d12b62aa28568bf2243a90ead98c56b2254a52728a9a69f078a2a8998bcca2878a648aa1e62ad90c2c589392b51a7e87f115488fd4555b3b43821cb198ce4ad85931454436ba8aa4446a1624258b4490a248591a9598ce55624282c8d0b07ec56a64864669a17314fcdc0895192a4c921242995695e1627256a3458c6458bf4789159aa327ec8c12a732cc564caa39c8733c55b0b4389d2548591b3c6be9108d44875688fd23439c2d2b39558950fd4651541895265a7532332324269c2c34d4a1a75348c69c2d123f4d3688fd242d327b231470b56d153f1f0d3448d36888d12ad31a7159888c9a6295310a530d151b213f4243451a73146c555a12a7328d45075688fa5692b3115a0ca9ea054a255a234562fd0a556a1a2963243428e4660ab68a0ad51a951507352a2a9598a3422a65689621627b14e6f21d4a2249d242ad244d1a2846c5446a5428d123e86f4a90b43889254ad46a9662d39c8859a725242ad10b4a8254ad308e68d14ed3908b142cd38acc5e717)
(k 8 12 0x439e69f4fd1715d10ef9569a252cbb8d87987356c862f5f0f33789515ab14fa7e27c255562a75f4fab63efd1119b91153e3e10f1110f15a384aa44255629f14f3793ead8b93f45453c5de6d328eaf9215589ca362fa42ab1aa58a7e3e444b117634e7279c862f1911e4fa2e8f91722b3f25b1fac8478f32ecbe3ccbb4e48aab50f3f13e1cc9fa1cd356c7e430b2326990b4648c860ab5fa69d3cde3f5214548ca2a7e8449a30b3f433c6673174783ccad8a8ad8bb4c28325329254c51256bf42433144851c5521689314855b0b04aaae4213937a554b48830ae2589a3752eaa6c855b199f842cd3254ca34d12689218cce429abac563291156242ab3f50b34cae18d0b162fd43839a1c5587958bf43c9174a9a290c64518b1484f6d31fab63f3b))))))
(br 103
(br 126
(k 9 13 0xc30914c4f18a9313c636b914e4391615aa4a1c48992a75788d848ab57713043d3d76b9226172952b66aaf9b8b930c8a9e2af10a3f8b94585cc54f157a1c3f821cb948c555f139facc2b50e2b4bb4a8b32ec488a74eb2455977471254c495a0a6a22298a568ead898a514b2513e1e49e99522956185f93188a26970ad89a524c55588a468717e1229d27cad4388906b22d3ebf12aad4bc7c4c52a13f4f829312629789848a749f1314aab50f475cc0c25d2a2b456c0c4b54abb89905177132b48892295578ad27c4b95e17657d45112469e9508312e9f2ecafb089f25cafa7c1429f034f976bf15a12a8d24a815dc4d73170915995625c498a8ace675592e9113f9b8974ea1d5a09d2549181848a552eab6188bafc4ec4c4ee32274972ec4e8ad4bc468a6509f8d8972ee27350439e45d916bf4f91321d5b150974f91b0507b30d222267b12ec34e8451ec690f28d56830e9699a5c3ce9ebb4fa557227c89a0a26f054fae49110e3c8ea4f922ad12e9d2368a89789953122c327e3e4451b13e34c541cd5a5dc4e6e54c9f8ba555ed1)
(br 140
(k 9 14 0x1a2f10b98f8d14355f3316686c6c13ec329678acd5e325173f0d115a79c86962bca51a2b921af599921296d18f899cc4568ad90a944cd235fa5eb9056cbe6691bd414b39689313d53ec31a3139fa5c529863ccb357a3e4bd138d913091325ea8b1237aa2661a5c64a1a4e4c959abe7ea71a246cb95982b4c95794b21434978a590cfe762942ecad3cd5e61a549792f57c344365e2d4a5908d54bc33d3c21d1657c7c57a9d2ab30ea4a94a254a59c8af56b466215a5dc84244f3325161232d09d79c850d5792f2f7ad5c12e5dccdea61843ccc123150c28a9fc3986748cd6271b095989ea2549f9aa8789aed66117334bd3b30c16a5697f6120b5199bd61a1335fa5e4cd1ba7a76b9236c3088a5e661dc8a95f9a9fe371368d1c529720ad89a9456bd489ae52e1734f242f5059ae450a44a596c4d76226bb09d235932109d908ab1bd2a46ce55f17)
(br 70
(k 9 14 0x236b914a16b3313eaf15ebb7ac845c8b999890bd57630e36d118627e8717657d3cad1764bafd7225457ab42ecaf9bbd6423d5f315236648af7982b4a52bdea8d8f5295e7375d84fd3356a5c1cd5aaf2663567e97aec5d94214e630bb9895e7756c6df246c14b2156a5c8da4250aeda3131235c890ab62627d862e5162b425d6a56bd47a9154e57e2fd1315b354bae66610f234549b8e648d0ef524251e2a246879fc4d762a23b90ebb1564f88756ae43393ec38d89ec8c2b5453d647211925dc4c8d8bb325392b4de3c66b372c23d490ab5392c8f19acbd5f0d026b155f91f2734f8299c86a2a8fa5c4d61a4353153e3651c98a8f358a84c57f358fa1d720d15450f3f26b2310ea3c55217a84397f3f12a2744aaae727522a910a794a368a8a725e5e12b0d4568e25e3e9f619311724389729d233514e4bc7c5c89729d5a6489721d772f0ab99a624c4bb478438bb2accf29af87a9925d8d110e7a9dc9556ca42b4ee6892b31a88bb2b4a130c5d95156bd44b8b0a84ceb917256a466b4789c0c819769d8254bf9ca5d1b115a7aec4e6924169e1398aafe63035c8970a590a5a50ce6bb0aba885ca7cc92f8a8ab4e7037a83292290aec28a7ad465212b5198a42176b92466b038988350c909214f92aad13591a264547a95b21a1aec398ad90890d0e2ac91314ace55f17)
(br 63
(k 9 13 0x11330c888f594a2644e46871135d88781cbd571ea89810ea10eead7cc4e3621cf51571381d1c0d13e55b131564fb0e363d424295569421e4a168c4d762544fbd4ad13e485ea56c34419132ca9625486d157cdc17697bd642254f918721888176af30e433786897aec5db449f9e612a34cdd7721898599725052f0952d48556be6262443c9a29f61cdc619253450d09956be627478d87a9872948c5d95a7a9862ecad17656c95115ccbc7ad5c09d439114aae5861a27a97621c7710e4ca555b290ad4ccc6274781d4430c4ebd6428682c2a10914c52ad12a6a1ab55e254d527cd11a24fab573378a89d2468aae490bd547818688b398cdc27e6e3550eb905ca7e6ea3b0e3617656986489733f08aab67e1ab234bd776723679850d5f1525e455aa24caf245f31b5684855a5a942951722455a50acc4a89924d5a50b442e566d55dcdc50c5699c2b5f250b560630c619aab90c3599a22b5f2918dd1e2735)
(k 9 14 0x1152ec2b4d527d0f1b10e4c62f0322a15a4fcdd7620a671aa878d88751e07631722b5762435751d1781bd4244f90ad48c568e3243e56691126538afbe522ad398b52b412267a3aac21d5a2b522a781c4c51cce29c44ccf4781b0c5a8d15c90d345862d4ab21a688932adf2ad2e4c33988aa364e8d186a2eb9458c908543ab419d569115a04a9ce6219e531755bd41eca1478915590e0cf4720b174fae60628428e8bc557e9f1218687cab451d373ca7e2a1929f8bbd44387ca44236a8ca5213296a950ce3ba4d5a50c4d762d43e4e6ad1925a95b0316a56a5c4a8d55a92f354f956aec8d8d581a2a1558dab4d17ca4481824593035590d44c3e62690c0d5a324ad5dbd48aa2e4bcd527e3617ea127d7641482d1c4e942558794153f170f251d4256a1e064346893f150e627c81a788fb550e89c0d2eb910590844e8e678d82e52e9f24425c9d4fafc4b922d528e4897244d3a6781b0e6a71)))))
(br 95
(br 139
(k 9 13 0x5c99aa322651a5cd309728daa28d572706acc5462744ec0c8b060a06162050b6aa8d7242c68b4ca99f24688185aad5f3922a4b94628e4e2744ea360624c871269714fa58b8d2c3ccd64ea32620f2971b66a12f6d45673035ca7c25c933b8934589712f03438972969fc54518e72710e4c4d61cd4f037a8971264fa8c304974fc0c7e903afa2d7222d0b49cd357ab4378fd1b456a5cc14986a9b490be4328e256a5d0e10e8d42c40b4c49e1ab1578c10ca4aad460ab49f1a224d03478689832786a647c8af1cea649e1ab112e4c53258b55ea28440a6420533450a74a84acc532d56689722a22c43a54dab124e2c4d122e2a0e3494b87d284ad60a4c3c8454e235a347da488aa358213c509631536a7d72bb085439463f5761825da4c5da1e4e0c6a71452ae9d98a1e06116b13050b09f2c576518499cd832726254431a2e6a4c4c1939154c51b037a88f055a064e55162fd26222c81a29ea22c738aa355ec9)
(k 9 17 0x10d1ea66a648712ec32228c8af688999a661abe1b39069bc44b8f145ae434e42f50ee4babe1a15ef17cab4126975c9111271912f0b6686f10b1f2714ba4e2613f89a630d1a6434b958b446999a0e2859a73f89be50ebb0873d460abcf18690d4650b15ec390b244ccbb4390d135a7c650b13599c152e10f192333328c1731942e669710ed37a8466969761a7c29cb94f8589729f246988517a87f89ab4569626999a13e6d25d72bb07ca3626c94389d27c1fc9aa754ec961c0c28d9a2858634da234485833b4556cd0a355843aae06b904ba7606c39c8af22c558875cc0c859034395ef956881a1c7c84ea9e06c310e455f2af648a311620a91bf52f030a74e9461aaa10879f8f2b92069d4bb0d3f1f0f12ad5a5d81cd5694b0d92324bb29c4f14d85c5497186698c34b88742e2a1925dc855191d9ca38c34b89330cab262326427896287368509628725cd33dcfc6485dd9d2e91864bd4319f449956592e582172c3186789d40b2a7618c357946c90b143aee7e810f6182c925ebb498bb438d31a67b1a68715a5d94d4e61619256a8c9d3065e9313a60aadea1ec2b51a43c8d0b192ab5783dce4b11625195ec9619de1a0c643a7442d3a4a9233051aab0a12bd8643457c2c618e747559d42c50e4a43d5630d27e57cc64fd62b949aeda2112ad058c34da4baec274dac916323282448b9608872e4cd91aac57d3a2e4b52469d3a80ce3fa764a8926229e1a6d64b0e0610ac90979a9213450a69a644bab451903216d3988d3368994ba74b110a42d054e9561029d2161ac113a275155184954e9d3686a87d1d5e2a14bb0c5da323060a29a7d1d62a224bb29a9712e4ec14338da3c8f1a6c566a25c6092e59068a352f358689730460c7d2381ae53f27))
(br 87
(br 139
(br 105
(k 8 15 0x3dc848ab44951a24aa9496a6e93a622b53149e1614222b4b6889d56d163e9f04c4de1950ed14c88a9f4132249b50e955893124298a54ad52843b44508d14aa7c8a9f225662b1262284959ea3256a96e2bb15a0fa56954951d48a995a228c1949192a321bc7d98a1c8ca04469f28593137a54514f65192a42d0ed15282b844cf4d146502a521a2bab442e4e98a753e4c48ca04414fa9f06f5289696b317ca54102835289f4ab456339132469021f28aa628d1213e90299244de25e89232869b42ee5eb324a2862af943889131495129d127928b3829f4599314862aad4fb2456893c951910b47e43314e9310a75291598ca52a1428cca452d1502f3)
(br 70
(k 8 14 0x20d131cc184fd4563e5394b3f51b147152ba2c8da2230a5493a2a49ca649c6145506185270af1551a7c4a83d53158a0c218b141c8c528a5909fb133783e467131cc52a0d0e2e4534f89096298a54b91164c52aad46450e4298ac225532254f95893ef5c6aec434a1899279191249e622b56a4c4890ee4093ec13e68a4c4f90814fc9dea43498ab458bd62ac919a4a96212a58cc42ecb14ac56861768723298972b12da989f28aa550628a93853c866287172b127a8cb34157212c4a79395729e6295918ad23244a0415d5a9f10b52a467c8618a91f98a55473915a5153122af5948f55c8c11427aaac9d296b94f87eb34a126ab90b152c6427e5db0bd50225b11454445219fc4c42e928c9195c8a5a9297142a594c9c4a55390bd449d570994459b155597294cc52af3)
(k 9 14 0xa31cc9733489aec254bb335eaf31924c519798a52557721096a43575d99211f3179c543b92a8682054a6699498a5632568a312d52a2b311324ab35a3391462b4c98984a973494c498bd5e72705bca7529633b1a24acc6722c54b798b1102a55d8649e76f1923d5e74b13a5894a558a5256633933642146f52322c5ea66bcc9da6339162166d14c94abb0ad51844b24e64fe723cd9b211391a2b0cb4c911e5cbce7e13258aec398992c4ca254a355ce4f3326af158583da941b4b12950ebb14a42d562ed63391224351913253bd4496168940b242ee4626a8910e294c13b8be7908956b25461ad0b41a7c192899297242ca77a8b1162a58c84c616ab252a52c52a0b93cc2cbb4fbce4e552522046954c4ac2d7612a9127a66895336a685a067221c40c4c9510250b35e6224b9334246169512a66b4424a9ac2e266685742d2af35588310e294debb1425c9194abcd62176954550509d6895a4f5e69c8d128577452462c5064d4b1519594f4b179c9d3e122609627d272489828913ea12b592fd)))
(br 147
(k 9 13 0xab30c19d571942c85aec9da4685ab44a4f18a8992c42aa16ab278536bf0b4a48abc4ee3c4a49e255c550b9fbcc3d95661885bd5190c34b8c360ce49187a9f582c92788712f3d98655cf42ad6b190f691a16f59f93b48c7a95b0b1624e51a3d616ab1194888ca5e72c34a844d1a7b058a34f72307b899468283e8f6c92b53221d630b2722c50b64aac24562608b1306722449ca3592c33bc349198617278d66163d489162a0ae4a18283ccfd98a84225fab92b62a15678a5444a8478ab41e6892b53a55c94295127ac1479879a4695559e3191ea12a56bcde255c564214260b0c519a6305872f0ad2a8a6cbcb212a50d34ad9a9632312f7a95b0b86a7c2b4ee529392ecad10614aa334e7f3b14a2ed632315a4e4bb5893952c2d0e42c3686d7eac4555357e8aaa6b5985a44a08955887533433c861739558c1162fd0a51fe9a45582226757ea44489454d53a5891920d2a528954bccd3ace586224c14bc7e9124158252b0c3a94a46515415fa304868899aa44a4a0a90c54ab2305f3c956295862acf15649ac15070b12e2f878a24a585b4d3ed1)
(k 8 13 0x10b46442d195599c3c69298a7a54e32f321652ab446446676ad4389e95a8d465e68b0a146cb98a88d855236c689788f14566e414951faa1232b92b456b4d2e2348c819d5b4569a5c9a935619a73790a7c2549161850c553e186a70a5254ad438c33254e558c84fa5c78a1c788f3324ad90d5e163cc9cc2c3da163c50ec920a3c4c922a78a850e07598a55054ba7c21d493e9192452a25cb1a3639a1d42c37e89b84855a574c93764c2c3385d255054ba7da6b309f44843a2c9f568f11053d28446a2427e36ad9a8a1272952422733119b5578a242735578ab616f921642c955598634d2e4650b30d0e0b343c2c42d2aab338c30fd42d56670c37e9a6970b330e328590b166c37ea1d2234d0b21699216875689c9e28abf48aa1627a82c8cc12cdfa69cdc255057e92f69a5d3ed1)))
(br 83
(k 9 16 0x12a56a32558d386ac42245f9eb546a9628f0f3928ad86a332f232464da449829f0ee4495a11256c6ebe8c8791cc6d1f495225192b5a615a15a8b8ccfc4895ad39d88c90334d7634d5a2328179cbc489e68f058c0cb60f331a32a15d8589f446cd5318b6a1225192b5a69f93a94234fd5d9a61e664c9d031f2608c93548d9ea32bb4788caec1a6a8a54c1649312ec97305e72702764aa2cc4f9145699bd9303978ab3548cac440cde3e4d527ab41ab1952840a9425b550ebb1aa908fd494d59397613a55c9606c99fc4c4fd279e9278c93d4652214a254716acf41c5ab195db34334bb8da063246aaee7e09f91c6c4f92f64c0c2ed0364cfce225c8aa7e64a8c214cd339471b1356495b03081cfd0e4fe26bb468f32ec569e65dc86322b4bb040a8d62c90a3146933059225de72f176255922748179a3c2c4c1818f35da7e4ef5081b0dfa2c5a630cf320626b0361b254209f938f327da634d927d1667c8c33e6c634d3e798c349d92a113e34c819f2c315627da6b3488d37992764a540da52c0cf93046990e55acc1fa6d81b0d22799171a6f149cc3649967a40c2ad2209181cd4fd49cd364c4c46d037ea4e3cc9f69a9459b3422b3f1931b13a66993039a89f40e4ec344834d664fc90b4e7693a945993ec30ab0f14398646d569159b363210e22af15890313a89156914a91b0ab81848aae37357cc4c25c1e4738bb4d2a4590334d274fa955b1f)
(k 9 14 0x8ac6d032ec8dd7d0b1465dc643552a236b12f8a32c458a7458b569e3548d9aab12ed0ed31124b8da24aa3608d51aa6d21ac15d83c99325254519a664c344ac65620d3509a31b142d50ad3c8ad51b04989a64b4d32631b122465a6d54a92946d42bb1a234e36232d36aac54b2711610b8aa1d4634576454bb8d9352360640c68aec40e0a5190325ca34489728da25f1165193f4b90328c7e91a974488b28c38a5d5a296a311abb68a1e8a0797e88d414cf0327e8d90b1c55612d449824f25b154187ea17153ca8ca595181a5c85897285fa4b6322451546aee9e414aca0a671123044654b6d4550624456c54f2a32969194b12a56cd5468194b79a5c246321e69768aee4eb9046ae50e1aa3cd728d4650b4b90b485155188ca174f484354b9a78d54552143cfd762ec1229ab250a2b2c98a8439e436b25767108b28e2a1726d2bea55da3636414c917c5da8e829150da2fcd5927115a5c8d520ab95da360624c5c9624f505485830315a60906499052360630497ae5e6971054d44e98252ac6e22c4c164a8c5c8d52e52e13148b554a60aee4ef5))))))
(br 121
(br 99
(br 122
(k 8 14 0x14ab725e2dc2dd2240acd9b0b22e4841c5624ab364e0cd3fc24c11318ba4337818b1262cd1552833166c9c3f89f438cd93cde16ab24e20e2e15f1749e421aaad2e4a5979152ac8a884a2aad11eb94bcbe17190af1833d4864e08623d4e10e7d0ca50e5a6b60a941f4af0f3274f91952ab65e13f2102d26b8ea967a90c9c0d6a7528378c635a9c3ea7d5b2f8193f24e5695e95093a7d5a29452a3d5f2f85b4c5c890add1913e47c2d4a6082752eb910ab1023ede81212b14863221296ac4a4abe1669a945c94a58accc1978428fa4aac49716224a81a89a2346d2204b13469aa505c9069f2c852d3c4e94a9f35b064f05)
(k 9 16 0x9392f8ec0c49d9a07390a95a613eb978c2c11e8d4a895668a7a4eab2765899a8d162d352c44609a69688f4864e4ec60d3d275c893ae4b1294b366c142e4cd262a57e8979fa5ba942ce16cd968939fb3f04ac450b93a445b9fa85a9427e227ea1627e4f9313fc9c4dcff033f42ce6f0b68b3485a229090b528fd42d2aaf55893ac45799a5b84884f9332157ab427c934aae43692acd93c44334b9978a75464f037889929e68ac4539274be3a8882b4d1a6c9c97cc61691053d3d3714f1cd4f2f0d60c72f27d4f27819314dc565210ad3cac53f2707d4f95b2f8586d127448f32126e2c67e11e8793b4622a522e48490ab6222624c64327121b9cbe16af698939f434e5e13e57c452108f69b464ea5123588b32644be1693a95a2cd16e5894a4fa5e2bc9d25ca593ae60b25156195623f55a12b274892f12a7ea0b271154c52ab11314f9aaad578fd48434d631d4c469a7a908fd8ec5c58e4211525cd347c867623d153444554d479672182cbc4e8f2698d315a794f88911a9529d5e27c40cf457ac5fa204953449793e6b097a893a1cc95579a68f82c9d4a12b1713e2555f270f14565f0b2562c54b4762e27c79274af93bf44551e598b3a7897254a5274af15e4ea3e4f055c858a5425d3b0535453c874f89747a942054a1aaaf2744b8e64395ea590856a956317117528a6b54a5908b1071a6a74a6a960b2713a569622b4b16a88f2cc2b48e97112484652551e2556224445ac55ad352cbe1319))
(br 103
(k 9 14 0x1868b08cb0e224fe269705a9e25cc1456973114bc9c3c63e025ceaa197c66121824a4f150abc5d9435792e2ee6e1e2af8f8f54964eb98282e64e970f30918211a9713a46c9d730595a7c82a4a09d186b52966f098c9374649bad4182a52d4af97861a94bb9bc15ea494ad0a52b4a18cc240a550c9e4a8c8a5275eb054f91f0a6a855e13a50abe4b2708b49d6a49d7657bd43c64f1116a2752d29449deab527e4eab52e49d6725c53a3eb3ad4a1578d52468cd1c6ac9c7aa5a2967f375dc4d2b212127e90520af546464848d0290bd60a426332f20a4141bd2af17ec7c3f62a2d4c99f947a5c4d5e41482bd519043c26332f0b53267e23321a385c95a212878cad4c92866f135dacc2e6962ecc31168fa4eb94a8a113656942bb24e9689bd2c2e49f271733f7ea5e2624e13b130cab97e8fd2de5a227278ca5e2230cb908ca5d865b84dd1d371e31f23214b598fa5d733309b7a92d89aec25a975296e1e4a15d8464f29f24a59d2b3ca5d7229c94a8454ce6a50974694ab960c9e0ad11e230c4bae60a25c5c9921fab978a1c8eadd2f03450eb72e5e213ab982c9e4a3c41425b96af143c743060aa514249cac8fa68a5e0ac324e4b84bbf6462d48b27493a7c9aa4a2356a9724e1a5597ea55e21664f99c275fa872dc4ec9c3e89f14a4f92a68bf4b7ac92b1833d3464e9782ae63e12f350a74c53d1726ad9d2f272865b94127b0928691c864eb525e939024be52c92462872148e5e0818494f50d3ab530420612b993c15eb03)
(br 139
(br 87
(k 9 14 0x2627ecb4998a2cf5fb2311250921569024b5154ab4c10258d15fa2dc0c6a193c2c58bf65a162fd6489d1114ea24354f2ad2845092d98a55a7251254242ce4afd27b4b6485ba5c3f50b235023f566891565290b2228d4b966950356ae93da4559ab3fa482054a4a9aafd9ea8442e7e3564f31969271274aa3492855c467afd91c4ca196611e8d2dc1619fc4d1e598cd98c2e5a0ab2ac9c1f45dd0e428d918264916a962632dc8d25a44d670b64bd42227e9654a508a5479312c5720b2a523d31285aa2c4ad2e490a246aa5e1ea9d356433115a5cc7c2acb93a94a6aa853e1a6892e4918b54488720c7724ea59a6a7529651f16a1275aaad122352e51ca710e58ccd4a8f2264f452c4dfa2d4a516ad384a85022acb135452d2755a243f65220cd36a8d52670b55a943d51a51ca70aba1ccd4a8f47c163091137ec9d4a4252ea12265d8972854e4f666ab8d569cc52a1931304aaed42204d56489ebf52f572428889512ad584d2d6719)
(k 9 14 0x1093d48c91a7ec4c7e8952944392ad5849ea23c8c88f46cb4648a5356330914a6a91efd89aec91956285a2324bb1ea4263297978f51763d4929ea953452f2d176122952952f1947c9c64a3e324a791e8d49deb030b4d3c2f8e71f8192f938b10a5a7a3f038e8812622548152b54508a15292b4f84b4c69869cc63e2d4c97a858a3c475a71f1727a8c94648ea5e3e8712e1ea9d08ea3deab511ec99fc4d1610e0a11432d3295a4b5eb3f89a5c64c0d6611acd284bb226971134bc645d8a54749fa3e47a352f2d23a21cb152b4da2b71fa3d51a07992ae4cd3d60640c3f52e0975cc960687508389e484a8425cf2a7879494d12859a84bf423f3d4c54f5c8889a2b9669ea8d1560be2aaacf246c9e4610e7a8b793a5c9394225deabb9687aae45c9428713d5c85cc269652d0e2124eab4b993a5c2965a848a517297438a50955c8b952a849793aee32464439620b14e9ab254664e9106ac646aa8562438b135662242589a26ac951993a94142a5588ad55856962a56ac25a69f))
(br 91
(k 9 14 0x4494b3f142988cd4f67e4f49b9e298c8478b3505479b49f866cfc908b566a0a8f36bd42ecb950840d621e6429d69844a74b982856c45050cf037884eb4c52a43057a8b92c505486329f142559a628488a0a8f2222e60a9f4b846505479cc4fa5c4f5214151ed35290b44c8983a855469e6221fd4185aad1922685bc4234a588a172d09f85a22d3988294cd559a7111a67ac2c50972122669fd56122ab2849778c4e7ed11a6928974549ba955a4660a09785cb490c642e59a2228aabe42f10ad274a590962d31863c49d5788966921528af12795a5d73054f856bc43c50e61972274b93c4509413c5726526e245e2ad89842de289092995e2b966a5d6613f29504f14c44dd41448ab4dcf1508f15c94128215ab31b63af19ea1c26a793c6624dd4a274b532587211219296a649e20ad39a95a6b114a13a8913aa161825d669d2821c4fd22b61a2a2d7305141282b35c96a2244591259ae60a032cfcda59ae44e93e8978b36064b41433f9b844d2266cfd567f05ca960a8b24e988a0a1c5ca627914a24a91a0b35561e44957242d4198819c7f9faae3a8726224a9155885cc532cd788b919ab310a33916a582c0c11d9fbc52d8989fd0519889412828ebc490a82789e60629458d1ab919a40c9f5c9e4529335ca2c3e99a30c9f52cb60a9712142c39ac42164f0552b4da31f)
(k 9 14 0x829cc82a5c464f18885298278a5e0b2b22282a7c8886193e52b060a18652c446194b054bb4458a0a24f114153e22a954444f89582a96422c4909624854b1114b0568b4c344952b4b16982bb4cf1192c12424a92192aac55ac5363c46895ad31e2918a569cf422de2872467887169ac63a14b3712ef1092cc492a45562b52e529e4558b5aca4282a7427cbe2c5224850510239ac54ad32824a5a61b4d127e6e3460ac19384c64e9d30468a4a50cdc254f26093ac9142689254e8d160c1587031e2858a58288ad0498a2af148e261ab230ab356471315715415ea4c42ae2a52d0c536a6a13563234cf1414699e21134382c84558d5485a6858a1c860af509d356864151535543194f825d274abc44b5194b866a3297788d3284f193c2c6092a22acd25327508509835712e60cccf11831522a60c9d73052a69f9531e33f448cd34c9dc654a29a49e635308d4495b3f4b856a32971a62b5e3274f84aaac2755ad31274f91227d5a4fc46a5d154abc62213f152543992e6684fa264f2529a14a4fd364f1982c84455213c66a8c89086f78d5c56a32978583353ef1324508d5648d578a1c7894235592a70ea255023c472254cd4f66a21c78a7e7e977eace3eaf)))))
(br 129
(br 103
(br 122
(br 147
(k 8 14 0x60a143049d90a2659103091099e86b1652b59d43909430da56a572589aac2042066ac109d94b461a2a2c113a609294cb463a8488f59c4f95b430ad274aba7a865915b13172275a260c744fc2682bf1025554359c40afd13948952fc92c4d564c44b95a3eb061ac91824e90927298a74be525094344ecc65e2e4c116a60a167a124ad97e422ac2750e29b0d4b895559642b4bb90a3a2aea6aee1a85426cf230a093eb9242a092eb50c65ba96c6156c9296a2102b52e6124ac852a213f43909c525059908951727b86ce53a28c408a09d51242aaca512b90883a8a820f70d9ca742951e5585597f434e9414e4a52829d5c88586a7d8305)
(k 9 14 0x3242b57f2f15630c4ea1c5395b2f5f9935720a14f1364d1c64c5c8b90e28cab10ead5557e27c455294350e8ba8c4a62e33aad923044eae451ad433a2eab829315549182765f1d44eaabf1175194e56913558ad86b2427c4bb0d3a21427cbe61a758222c45d3e9d5cc166a7103455510f418ea74a090ead5f8b32b4408ad86a1d9223a875a84a95ac910eb503450e9d8e99212a8756afc569722b6a29797841ad4c912189aac899921569d82cd489a0a64d468e7f121287133c843d0d6a43453c4d924364621a4ad21a1ad45862691ae60a4754321ac922a172710c321d3ad18eafc5861a9ac8e7e20aa50979a87527e0ab90ee868872e4d591ab428856a1e86b513e23a9d27cad4385cc744d50d5ca7cc917239ab52e3254ebf979670ad5f9934348c2e53e5dc162e8d13a4843990e41cc48996344e425910e4be27415a8730e75f21a4a50d97a1c4c92e21273166ab48c4d924951309d4c4e2265a31d1213463a64c5c2649095538a763a265921555053a7756cbd7e042d048d94c4d2111b1713a274ea64cbe0ab7))
(br 137
(k 9 15 0x262234445254ec9e5611aa1112495a29d8eb0c12a679591a7e89d1cca13456ea508d25c7f9587f25c8d8eae43196e29d2713d3389599e4a6aadd420ce5b9d45bb557249cfd4a858e4e11f2ccea675bc94a3a4efd68a4493822b44539fa950451456eb34884a966fd0ee8d12eb7528770ee4ba347f2dd72ad1425c92724e5ba943b92eb99591b355432dca110e4bae63a12eb95d85991b28a86285aa871562352eb9568a12245bcac5ba8e2dd4213a7721d727511f5b9352dd43166d5438975cab696b507d13b3113ab90874eb4418e4aa112e4c53a509663a2ac6347c474c717568b705ca3dab2711a5b84ec94a13442756eb99fc742554649d42bb02767f313b86913b3112e43ae52aada096126a15a7397a3423572fd0594e91f111274c72f56a9c7e91a2e41732fa89fc569865ca345cbf52e50ca1a6aa8cbc28572285aa3f51d4ecfd0f7712e0da9d9788713ab99fadc4d64a88899285765453113a7ed052915643933114a87ea134136c9eaabf161508a12d61a2ccab688938ce57cff4126b495c8a325c19c975ccd42752e12eb93383ea5e5eb728292a2327958b52e42d50e5ca5425c7b5b961468751ec3fa3572a116e2851aa55dc1425d5a16eb316e49582a70ad7e96e973e8ad1428114251d274bd5a2fc5d9552b291465392a10ac1509472cc9556c6c98898adcfa2fd2a5087eb049556a741ee8ea496112e4ea849a8bf9391ac1aa8569c4632dcc18c68dafc350e0de4399436b04598ee2ad2b310ab598b7112ab7c902157274ac9522c9)
(br 134
(k 9 15 0x3e8b2c1132d12845f98230521afb24328d14c8852cc18d0abf508770b7142639f85098e86bf4e8ac99457ce250cf450afd6af117ea893d4bc6095750afe6a2d53d2b4aba22bf3464f2311d43a3e29ac12864e25e870879f8a197adc9a8bfaac9d9226a871499795a15a508852d6ce875fc9e470912320a4aaac28495b193a2849d3f89d23f6346afeae0f24abc49ac168e4bd051e227d423550248ea27f0bf9a8e68d4b89192f5f9fc78850cbc5693a635fcd40bfabc8c3bbc66a2fcad3463e8d4392f344a111a26b2f0ab9d63abf4ebc45093b055b967135ac8b52549f9e9a2f11424a93e09d9ca22952729f9588d68c145686316c971aa7f21d4223495559571433525c46b053e0ead125478a7d3abf93ae42757ea39231e34723a2feda474ca1dc5ca3a9795d7d1a414bf0a15fcfc7897e2fd2e2fd4f2f10e1c4a151d1e6a1a2a70a7428975c92b24297b453a4f52b5abc4182970ceab958a11432b4fc142e492a863a2849d4f84143e93540d553a670755a82cd553a7f95afe4ec3)
(br 146
(k 9 15 0x3245bbc65e1a2fd5194a46c1aa894e8d52755a609a22526a98d42bf0ad94851ab636165354eb24215425d831a857e2747c9a2a15bbc50f1d0ab23ebfb18bf439058b895135b18abbbafc509677884e9431d5fa1c29e9f475422b43aa757e13e9d4bcbcfe0609a31d43a5c4753a5593ebf23e918bf8ebc43c4c14fc15fa13a23a9d97bc4508754d46d4eafd055bae44e8ab12f4ebc4bf5c9053c444afcc10915589d5f92eb917e53a866a474ab032a7572f1172bf0653452e8297f1f7eb0c1953a1869db38a50cec312a68d65469e92b2565696ea59084eb4450b544ad1d102145a3554e89d50b0c4a93e30556156219b41a49f18c869da0ae57e11b2ceab4aa45923042257e55a74a11825d92e3049d41941112c355a942ac9788a36295822229f4eae60a34468afc5ba4497a0a4b890a0a895587d5f89d21542c307d4f84b97e9f08aab4a8d122295068d463b2f2725053f054eae5e327)
(k 9 15 0x3c48296ea50f12fd053392e2ef055bae45f89d7892106f5197f1d46b0c2e57e17f1d788c114a619571b82c9c2fc509a2f14388e88794afc43bc45093e4ec15722852f4f44f431a85e2871aa5f8bf4a93147494c8d052b26a85929d7e6350b0c2fe4610f59156bf788b52760a1e28297e6720b171e2355424e95a5fa1cc6b99a82b4d6284ad14ad15197e3442857e569a3293c50f1d1058b9233c4954144593abf338474e75f4b9232624d62a28445b04d18eafc27e7a68bc43c4c14fc150eb923a48825d3f05ac9aa2e443a857e112274a15f8a368d5c23a8296d724145fc75a297afb0d1a1125f8bf568bf3c5a31d05fcc52a2acbf415a2c313e4588b439314b89a887aaa748e95a1c4c14fa5c19c87aa860a353e8b5f89d25c4593a409829f828ab27c414ce4153543a744a89ea7e0a9778ae5fa0d1788c927a68bc50e4c4f1284d15fc741a31d7889d2628ea2d7e1068b3460ab90a12b56a274a12b59206d3e90ea12e60a224a11728b1726d5fc256e0c6a127ab9254ad0a5688ad4a91d4267a30ca590aac51a424a95ac901d5a31d1313453a848a160ca6aa0f21d49f4753ac31824ea3ab91ab09a0afc275a21a2b74893d2fcb52744aa6afd5cbc4608a520c508a160a7e7a2ac972544e93514b3d60a7d721827568c164f1f)))))
(br 95
(br 143
(br 97
(k 8 13 0x2626d4eadca713a4356a5083896f290731c6c3055ca5c2852e2629d12ea15b8b5136518b745ae4408b9a08b96892398a7672750a14b8b74e8ab25c2052eb5116b112e2161210a8745a844484396f4b5067e1fa87918b598a74b22e44ba84988b991894a8236a847eb452e9d3ac744c4f212a92cc4971215064a18d0b283270c6b798a253a11689131505166d102414e2975c8b724f0914e8aae2aa8a7279e41c5092da5c2148d2e66a7ea2d429f08b5896124f4d194a6a4a49e627d0814864a894e87f3e484a5c2a9c492a2a7c92f210438ea31cd50b49d3a42c36c9c7155cc421c7f26a8b36ac52a10e974244386d4ba744e90a25ebe21e6a7ea2d42c9)
(br 92
(k 8 14 0x22e810da20c8b8bac44953a2b62a474da4548ba16976aa1c3f9462562a1fd124ad1d0ea2866a928878a9aa7f3688ec9c43c2cad0ea1b423b553ab44ce8d60aac8b845a04939258583ad54e33124e469374112a2766a26e82416e2f1448a0c949aa8293a168bcfc31e3aa0a13231fa08745bf66a3f50b49e4b3110e63a2f153684aa4a3914278bf48d0878a9296a88b2349d829c52e28419d1b150aa3c93b25034c953b0508d42d0e2350ba795549505939d5829f1553c63a9a925a087ecd4aba83259889d0ea4e95a8b1363c43ad050533a7c4db45121a29b27c7f1174153e56a2e2a0d29d234ad10e8b9b435505b1a4e9f3452eb7)
(k 9 16 0x3e542235567f2163456e971a215a7f2d5122d5f218e992c4b53695427d6212e9f56891be4852165ba5d42671291430d3c4ba2d49ebc5f28b2624c6461e2a0a2497938a13451a9d1fa0d6ad3451a2d43a90aab9488d42e1ac115a6484c9926d07f509324793a6313a2629d6489499c8a9f26356a2d6e11b17068a3582ab16a44899274da3c4a13452eb725e8b81326525ef17c9833d22e8d458974aab44c4989b53a6092e1426113a86a3516c943c4c8b8c90975095a992c6163e49e86d25c96d312e63c2d274f90d23c9d15ad55b8255f293aac5893a4754218d5ab73988b18244a8456a7af904bab516324dab723a286aa56c2c5056e15b4d85c9d0f090631314e92e3a12a4b64863cd4fd193090c743c764623aa10f9418ea991827cac484a4e4bb2616092be516b108d45891d5c9ec2421737479e3311a685c9d0aa123a1292ba850ac14f8689fc48cf94c532c712a1b48ea62855099c0993a92b4d19325989e448d430914292a123251d11d36c94508ea0ce6d92c2e620ce36c94509a2284893464b1d426469d1f249cc91094c50a9f0da42c75420ca36c9c36cc42835336c764ac15591d1426896a4bd8c898ab3c6627907cd4e3a11e78cd45a9935398a2c6a815d3ea14286342d6b09112474da11264d4c1d6aa929b6629d5ba6c43a1604698682989e2955596e04d99cda14ef906720e466d4a9232630b3e5a2ab07c8db55989a2b79584c85393a4cbc56e89055454aa96e754cb444c90e4542144b26cce6d55a863a2173127431e6208b1566a85cc5e23c44694d93cc53a8906ac9e8226d27788639e49a9127cbc6c60c34118f3127e449f2f1aaa5426cf222cd5136854484b1569ba6c4fd572736a853ecd)))
(br 139
(k 8 13 0x1956926260b244e982458d569a842c49f274d613ec1858a7a4e9f0f236982875d8d1304a18eae44ca3acd0fa29d421a298a9da62ac43a622dc8b0ca4e98cfaa75681cd5a92a9c29d0ea11050e64593f31c954e7d14e9acc5921f4f90589aa98b4f0625a1d7713131468973060a50c8aa5229e427d0e691cc491a4294a6a9b8c1a18a742d2398dc55a0ca479aa9904398c8b4c92ab1162608f23060a9f12e919f250e2a0971b6c33798a35762ce8d2dc274c6454c155d0e3a4d44bca47cd445194e8122a22df2b10a327c4caae863eb0429ce655cc592f5)
(br 151
(br 122
(k 8 12 0x91a7461982a31a24c6168aadc2d468a4698a75862756e3e4c11f35f5885a9fcb71d5331d099378411c44e89d22d325109d28ac4c14384c93a771f28b5bab431898c8c53cdec645486c8c8aa47314683e4c16398c8aca45ca2a750c25c982a7ce68221a539a72321a47b060a22a98ab44e923456c27c9c44b9f2810d30eb1d087274e83ca1d5ac1aaa7c439314565221aa74a92321b314c88b1cca0b555a12a7f123a6a0a8b58856c3582c9)
(k 9 16 0x63b34b119a5cadc2e52e5b86353b0c48d314e982304f958912688c14d4f95689f13178cd481344698651d4fef9508c9192c111e7898e2846885750a64b15d84e9e29564cc443929608752247d18e789b42dcead1988c79187d7cc75361fc9d28418e78a9ca14caec788863693a0f2789b52a484f10f14ccc51242d2750a7d9a17656a1c2ecad43ac460a4e3046d4d836b1c9724ec185a7c1d63a568974fadd72274b92844e84c53ab9284eb1d0b725c9516e894e840d55315c87925c8b50a7c589314487d4c52a4fc9d22d42c961c942e48a8f17ca62b122a7ca62a13f94e0e645a9c4a8d57c9fd5a17cc11554c8cc4c86d304f95892d763e43ec942554f310e246ab445a859204e9d52e7f29c2e4a12752e53c74519422754ec96184e93218d427f252a714268871286aa1b4d13e53178c744b93145b24274993f89d13a284997c9fcc621cb910e5ccc47c9f516ad5bc4c4e95a22d920a169a7c64897568ad324fab7848c10fe22cc1469a6bb2628a92e23582c905f3055a48c58b4d7624e7f1aab764c244c962265a216250b4e6227468a34b734d2e22c2aa120c7495553b272633534e461cc2866a631a250a3450b4d831d438872dc2c61315058942438e8c9264b1286132313e898c927e121a22c9428727e3ac110e1d478a4630616bb4c91d5b8b7255922c43689390d0aa1142c14fcc5362c436a2a25d156aa1caba4e49d2345492cc4da4b882a35829f1424f83a9b6628a9294152eb75c8a724e64a5653c8c5ba62274a113ac9328b7958a132482927a6a754e6d14e344a13a8a14f9312544aac445a85931513e14369142658e8a16482c8eab523a64c243690268a74fe4ac9d8584091ac953a5d870d))
(br 147
(k 9 14 0x6750a24c111d44b34b90c15cc34988a0c8442c1582f5066a7d4ea088eb367e0f24ec948887f9fae51229c29d36f509f99ae58224a89042c344d97325085a0bd666c1afaac3f91313e3e91d50c95121eb5b4b92514f0d036bc4d14864a891ea869253d50d3688ea64b968a5caa9e23449f94a8331b585cb4478a2233642475a229e26891ea89a1a2c4a1434f58e9b6a6b70a74764a1567f29aa78692b32541989114144157250c942e4474eaa1a8a1219c86a625b21a734eccc3a8b98e9927f29d2e4751144c6495b8e8a79f8812bf1d1022853131b2429cc69f4ec9512c30c32dca68bb9d662abaa860d060a29af1272a69b44fcd39c8329a687266220a195b0e9a970d34385cce60ac18681834986a1213760c168213e4cb4c4f962638c155d06634d26220487608d321ac182ce5ea0ada0d8c64911aaa0a15b415569a9d34cbba84568484dab74e9055c8752dc9f21d42970872645693a4a8ea36aaeaa13e9d0c94e883b18b1a7cdaaba09a73109b5889b4c8214ce9b2e5561429b07582ae53e157412831d26e86ce50ec192c2c4d8c90328ea9d88c74b95594d3546a90aa6a2260a6c82ae53e44453d35862cf5126f550d3b785da9ecf4d262a49821625113e648ea6d13e64976c19b8b1476cf574394d1833910a1b4fe17ccd8488ed5c2fce53a60aac2c5926993a2c54147582204aba68d3172c115a9d2ae7287172608b92629d1414c53aab2f8ea13b3166a7deb23)
(k 9 15 0x18e608da8684dc957226d9a242c1455ea3e41b4fe305259984eb254f3106d98a2a494574cd82b906d92b341e62a19c649e5f226d82f511242490bd44ab35f221d0922692ae4f560d7d563350924a3e642f52223688b4b8a13243eab5f3131424ea1a15a3ac55721129f6682b5f3210e64dc55ea0993ebe422cfaa7094a2d4ec989d4d6e2a24d5570d1a6438d54dc24368fd1429b1824c51a1d4794dc353e2628d0d536942469fd56b905da1c41aac50931285369f92b344349648539439551627d0eb0d4d8276e2b0a043ab042b4851e4c15593b311625366260c366a234f915a6093a9f69bd646445151922acc7a88ab1f46d609393253b2542425d318686d25c2ae9e21cab989e44f93943a74a7956c192ae48a8ab2649d1432b131286aa9f13e5086d4caee4acd09750535aa8ab988ab1769b21a55a1e9a4c6721324f8cd55d3c534f25361260a6c5d91e98899aaa862ec4cd569a4fcd330672878a93107d4c536c90f93051e68a633992bd61622a45ae44bad491a740fb25589234950d0d185cc53a671421737928488d55a248d1529a97868b521a9d2468aae44ba84ea1030d11a88b441f5a21b51586ac4558869b53656d234eae43e99a469724550d42efe2154d234b742cc2a133cac2249192ef512f0d4e92516e890da21a2c5b92585a5d7210c8b25c22c219e46d4da160ea975bc95429f0fa10a4aa6b61988589f44acc64a4c498a2a8d262b17a8951628b14d36a74978689722c5bc34102671cd2e4581f4ce9b2dea72550b258737)))))
(br 99
(br 143
(k 9 14 0x11d08eb0536a510b26d4ab9056a94d585c243054a9a8a57e819cc156a1cb18e82fa6c3f4f24a90e9f5c8b966a34608953454a8485bb459a2172b0f641ac44acd15292eb71364696353d0991a2a2b32b4b8832949d2b28d60a7d73050875688758841a649113620d22ad5b8ad0dab94f84383e55a8758c7426d6ecd08924682a353e2cd315bae4ce097a7ca9a5e48adcb1a1d5b310895bb345b826d63a2a9e9f91a62b93cbc42c56e2b4b716e2dc9f92ac63a09559a649f2dc4f8d54892ab10993d8b11e53e504b1099988ea245aa795bab6124bc254609e55a9f4d90b0914a9122451d6889793c5f26c6aa2e97569ec2c42c61225f499885f496427956a7c4ae6211798a7d12424a49333109957e4f212c55a68add4ad312a2c4485324ab4c355124ad055a123354f2306aaad1a2504f13441651ab13055b1d43859c98c949abe5623c45530498b4e7aad146274c143b44ac8959ec24282ad282d1a69256084a9a35998c9d222743e6bead1a24283ab453a304849c55a870d1504a0c869a49582242ad84892a7492b44908cead989e468c143452141541a6a1224685c947598a5536244908ea2dcd348cc469a424952284869a454142e62952124951d27b09a085190f1d608954f43c9a74b988afa34536be790f93c91b3750642ad06b255a64861612a90b4c92a43414164e34c4e9828711aa38eb454a14d51e16a0819d374152a2a21c419aa58d094c4ce9b9190b59a542565298a2a2630b2c48d9584950ea523491a649d8e8aaca51d45485ac62763b2548b459aab)
(k 9 15 0x156cd052c156e2627f55c9c1a6a53784ca34f1414f62c6a526cd35bcbc8594f558d32429b4f882adc78a0a9f5c8b72165b93f050b33f83c9b53eab668afadc14a8f5b860ae44b9f53f0520a274a55b81f60b5357c2b4b13ec2d3ed307915b4d0916895b313f931098c8536ad0c14d95948a253eab9388eaac29e9e53e3ad308f2e673058b90b10b3e9aa9b05925d4a49d7206f3ea7c3e8f2bb66c14176992c59a1315da648eac4ad2e41946f5d89f53d8caa4c45db34b93cbc4555222649b568b729c53a7cad9384fa9e3ad397c944f88720ab720a9f5c858982ab07f5893f23848f12ac1ec872555a6a8ad244d55588724563231622c4d3173055ba3c0d53ca6c245ab3d9183ea42ad2c5a62547d15a552b23e9e41f562d378891982b982a7e4e03ac9cfa993544c64e4750e131569d5360fa9f5ca3425cc15cc1421c9f5697213eb91761455a5ccc4f2f115a43892ac4a69662b662b7488ad4db4e5f0d1313f931286c14f8b721a43c2c42d3a0f321568f9589fc4853a4f5825891511af966a7e6e1171f53eb10b74ea5c2756eb3092c2c58adcde24a9cc2d1e0dea6adc689d65e0fa9b23447842ac4fab74fa941394ad1f0b529561c4b926c5c9370b4bc3195641c9d174fb060a15aab10eb727a1f443a34a39e6429f12b8295620aa55b84c55a1e54a60c8460c153f271315b88290e7d10e8f0de3d89143acc4d8829ed1e20a8f4f885a3c6b1f50ec15286f35429279a6943948a18fa8ad04c13aa7c504bab756cbda6f5))
(br 91
(br 143
(br 104
(k 8 13 0x7f25c2cc97a288d9ce6252ab44fd0e4c4f22831589a444c55a235722b54a1f3631e47cc4d2213f43ab4b9294899158da44495224957279a088d21694832d55f2496829166aac4d80973a99d42878e93128ea0a5f451164bc7421c8b9892e9b568458ce25caccfe4e87125989e45992f988ab54e7e0f94bed2b0d8e4b134884c556752624bab57211d3aa6459898a6498aac65aa894d8c55ace4a9166bc44c88b25d4a156a5668a52ad72294979385292ec312eb908d55b3657051322649756894a3a58e4b134887b24432a2c93c1445ac54ad3)
(br 86
(k 8 12 0x1ccab3c40ab3d10e6778c745a81bd22f12acce354b52be48bc420aacff1307955992484a15ac241c50e3e42893b314d91311a8726d9213758a3a1e4b1849cc3e9221952952c4da6132f94bc3e5622bef925d0f1d12225c24a91afbe4ce2bef9a1c4c3c9620ca9743ae5e28b1724c4d52426aa945293a485ab092e4f226cb91a6a558a7c559a62c42ad92045338ab3d78a1e3a3243995635592878487f12ec91324752e1949748bc422c66258a5274913db4c1fc1c63a84a5d0e19d4a3c419de31d27af9286184aecf4cf4148aae26b3)
(k 9 17 0x9d2c53e2448eac41cc9d5884c94158cad4b31698599164bc4c7ca6c4e9559589d4dcc5927d192848c989849e0a9d0b2b50fa1e536c99091d25cb326de234cf12c249cf243a26c948864a6c53696829ec78a3a89986326124d9b441656329059eacd630d11d3093a6491334c899f2c948844d3ac990824593132262750f1d13a4cb35e2132cd091485a6a5242788ab36ad67a504a507926ecd2c906b513621d5611390cdc496db4b4eb2424a9d48845d3e7952b4c4e8794d89d2d50e66bc662891922be355e33d326262949b9e2852d66219cf18e864a1441ad61216282cac3260a899f4849273c89285599c9734e6b6107ccdcd39a96392cf626912361a6ab24f371071b9ea94828f64dc84c151e21a64c152ec30ea3389d4260a2947e8acd8e4a75264f2275629b368c344c3552e354fe8704b4388725d9248887848913258761039c161220a9761cac41857d6b42bc452b4e3a1a73529444cbe5d26e2c71d7894a8748cf56621449cfe4bc14978f13567a9124e25257354b169a0aa50f282b0c588d53ca6d3ea109f4d8a54fe7a142988d5489b4246266693f2628ac6c792aa6ac24db4155852d0452ac4225062849795acca08a5589425053d0fb612252e9f8286d2cc9713e46cf49b26a0ea678e88713e752ac519289f82a25e2b9)))
(br 151
(br 122
(k 8 12 0x2649d13a45a94274fa9710a4c94a4bd3426c9493b414c51d2c886a9a7c8991dc8b989cc21c5d98a755ab509fa629d08f94a0a43a94b20e29d29422c9721c8f52b44ea06182a9498a753e29499166989325d028a3d4a4e9aa874889093c57e825d56b4c4369a7c821df2ada8887a088d27c86a52970be9ba6422e1a3f8b549c8d53a1e6222cb314e6d0da599cc434da8a8877c96665355224549b89fafbe448acd62c9)
(k 9 16 0x34c6199b0513a2ed3264897244789a626593314483f964429aa9109bcacc9848f18e8995562a4560a6d0fe649223246f1fd1225c3d9fe5607f69a467ab35087f0eb05262f11e282a5d720999bcc439b2498bc4699e29aa9225ca52c8d345e623ea2c354fe25d922527f69acc949aa25c6a9fe6e45d5f3559250cd578be55a4541bc973a9155dc148a8489fe3614ea594b4c516528ea0af168c4c27d861b479276621729f14abb8296327c4b9721bc97122f98992198ab48999abb1a27c9ab1d7883a9ccf13543287f6aa846aa4211673355f27d0a16a9e222c97898971e48b4dab41de7e27c3e9127798a75922b44f5f22eca72c6c64f4d143c745d9220daa19e8a714a53a869f4495a68c9c2ed4a9a8a7598d53c4da324648f1489aa2ed4aa109131932479aa7d7c8f168c4da725186898b345612344b4ab66242484a5c5d89b21d5b31043ab6120b256cc53626c9d2c4a161d2d6a4242beb121289d84db3f2421b52250a5c285862b4a184c544c962212975087748acc2523a933093990e1d48d1f49d618774d89b25289ab66f3164893a8689a1c64a3a0b727488755c8afd65866d03dd65874d2261e49d27c5ca2c42b46b2970f626ca20f29b1425a93ac3a68b52844d8b93ba74648b528ab50e075215a256a44278f29b4ccc5e20eaa114ead1425695f899f48e8d527a6d3464e57c6aca626911661925dc4ec2244bb9e8a168a1da60a1344fa971425c8a112ec989ace0b0d))
(k 9 15 0x21a7a9b4d10ad2c8fa50a1a415ea2ac9768d3419af14190b9b9211a2cd55cc47a8c934c8999aab3c66222658b4cfa334789a61fd57132c93d44cb11a62149d245e27b8689893550bf5110b169853965e244d43251e229c9b9fd6229cbb1e34789878ac47894258ad67b0d0c95062666bd4da1fc3fa1644ccda0aac43886a1c85aacbed327a51e2666bc5a33f156265a62d448932d32ad120597aad50552814aa1216b9929097aaac504d55598644cf5a9a17371221235f9293d26c4ea169186bc490a7a2ee2628313485ead30a514aa1928a1869eb05368792a685cdc9099af10794b8834ad4b0510552b4da28f0d33c61a1aa929b41f4a169a95622bf2529486b24529ead31424dbc64266890a9434d1e18cc934c974e9f4618fa23d4aa12e44868625c4ba74fa5351ef504eae52f0d82a7c5c99a1a250a1c2973f43b263a1aa9f324274b94fc164e08f9bad4264a752cd59f89127d62c90bb47847c9d3f057a92525c7d2843e8bb50be499acc5d8bb82a3c29cbb9b84c55a8ea9cbb6988ea6aad15731494f564cfe2717)))
(br 139
(k 8 13 0x7aab45a8f51771346846a44378a19fb134263ead55cdc11af59a9fa2b64f231133d577050a7ce54a142a506548ac468942878e89fc74bb18c56a526f13f8eaae260a555a7a68c7437868c7556910e62261a258da4e6a53188ea4446a9556ad8fb4c8488d4387e92a829f4608fa4d6c2ad15611b612c297cd66f318987d0c17e9a68713f7e89f9dda7130c655c9e4a18c546628d49deac921266852b4e624142acd54894f52b4e7a294859a70956887334a126a7ec8ca7a7b055c82864e14f43a863ad30d39c83069f395c99b050b13e91211f42b055a22444c9d22c992850d31a39e43392e8d0989e64e4c51b2312a599821f562166b14084ad65562a259cbcb16ab2458572598479574324ab32956210ba792593a3c6483aa3c63558832acf74360c15ea9f)
(k 9 14 0x9b2b446936c915a2628d64a1c4bd0564858a6c8694f4f5e2878e8b16689b1254dac494a95a613aa50588f956bc50f1d335fb2313d43a4e424306a69b49d9226d27166cd7884da4f09142cd8291d1e250962cd19a26ccd78bf64622c631629112a568c61e4952b65282a944a5050af25a98b1416469b69a7c49d92568a12b456b463a454c149d1d4c46096a5697d3611546c4ca08b178c9c2b4c19e9431d4889119c52682ad1a643c754a0feb327c95122234ced1668ad0ad255a615ab18e915304f91f335898d12b4b111295113a0ab32593a446985052ad356a94329a2cd15a6990d324ad93a3a27c1ed2a554f2ad02ba5d2ac91924e98258c764a212a091d4c5e2ad12ac97c99a9ba98871f28ea6c20936cd23a1bc4697d4a12a58a3b254db4c3e4b14da3a1366766bf646ab24e236463f48d49e0a26a93aae3a235270874a67a4a5fb2312a564cd2348e8f936cf66a4f5fa12536d064eab4882d8c1286b2ab125608fd1832750c153e1827d24a9d09d92a544e9462548d1d9491b450a748daccd49a8a1aa92a1b60a2547d92c9c20a9d20a7d50bf592c3))))))
(br 99
(br 122
(k 8 13 0x476d2196fec147a94ad1395295aaf15e952fc528a53063a4f8d50de4fab4af4a83791d43a949ca2aaf11d4ad4a5052d4fb0431898d6498a827d4f9aaad5189d27cad5fcfc488a356896b043eab456a553e2744e9829f14d4fab57e274505a2a512b52852a3d3ec182c9c24e438879fa62b72b614662af2cd3a0fa910714ea7d822bc8aa0a8f26f391252bb1947a441650e57a7c60a2b2b528a495d57a94a08d6b724a8c8bf1f64e57a7d5b2f)
(k 9 14 0x4fd622ab3f4dd7f0d4644c892ce460a4b274eb442b4599828fa4ad151832c3432c641e26a85f42c367e1465597cb78fab562262ad34425ead9a84faacb14a855cc451b05a32516e56495558ab2dd5a0ab5697c9f58c364e910916a8b14a8795044b8919384aac4e7555689525e588b12ad2a4bd22ad8cc2447921378be399218e8454da6f0de8f9d88f9382728eb450e0ea4396ed193a3c98a6e0c27d1b4569e490a0a593064e9f08acacad9d89f11ed12b64f2f92890cc42c56e4fcac1ee761cc9f95a544a86727e428911147509146588f331ae846a8260a8cb1a490927d2a1cc469313ca5c9f0a3938e64b9574190ab4486c6484e68e9219d8a323c9f93b463e47d3f043a54db2f1538fa7ea388956c849791e4893e0e71f4bd5b0906f23e892cc5ba3e562545f4bd1f1468f4886f4bc90c7d5b3b1a221d631d8ca9498a3a2fe724565e244b1345211a24f95b151222655b31098ab4d1aca435b93898c547cd551d117689f3399b8196729d122485054792144a9484834ce49ca7e6295097a42a5449224aab6320919c8772fcd193a7424a9c9949f4e91a195221b52ab10954f9174fc7b0c31546ab61a4e49113a4c92abf14a4ac645593e15c9f254aecbc8c93f2152a244c94a9c92207d9c8e6a5256622449f938529f4bf2c63ad11123191a264fe28ca5146894f8f11e3212fcf64848d2649539ab63eaf))
(br 95
(k 8 12 0x8ba5493a3292a7cf93450d142569621769512e5dbe45db45323456f130d18e91713e8bc26322c48ba851d0789aa9558aee26088cfd62bb27c3053e25cc19b8c125e2e2744f93ab12867f1d86a1c4dcf14a8bb7c8f124e11f159b9e27526ebb6883d90ea10838688368a747c9151e2f94189386d43c3576955884c5764ba544a942f915a49d2a50c35aaaf13a6a83eb066e4c44c53ac193813ead34c9c5109f5698481056c9d3ec1868c12d5f212742a7c4fa544c64e4783a976af9ba6424c871829f93a75a2f5)
(br 91
(k 8 13 0x1314e95a58c9c4e9222462eaf1273c53a908ad274918984ea1caf22e9158cfc978891dd5e84a1a1f4a12252b1dc98a4a86c5e26264777abe4579ea2bcf54c89d15f0d8b82663e86abca59082bca54ec5c92a656223286abc2ca32a524ef582a7c44d424b93a2c5134891952899232a53791906f428912b52f139f84eac53e15a32ac50509158c244295d524e682a42a51e229491328c944909484f156c4e3e1cc871215263286cec56c2422a739588cd750d488916486ac251556c4c288874891b354c2f597acc5095a0fe43a84176871cc7f9b9e29989892c9c869e32f24e5693239a1a595e249d57134884362a24a8acbd133aa8444cea9907b48932ad5790526e869398dcbdea13f1b2ac82a3c2ae26910e6419174388924482a0e36245564850547abd4ad1)
(k 9 17 0x9d2ad0d21c5a5058dd3c15aa551850a32464a1a7a95624650f1d262568a52b4ab8cc244e9562944c4529f5629d122ab928589829186c9c272a54352a4e456912f14f8649326522490a0b190e678ab56626490a72a527da24e4f115c78a7c2b642486ba9c8d525499415e222682bc456a63212bacc263532cce6294b125672274ad2549f20a9978b468e0a5264aeb315a4a9629f0ae52962559594fb466e54d3f156950448eaad64864a2490ab532b312a90a0a9f4b91f0776ac94143214495a4bd0508f9e4c9414fa55c864a415ea9f13e2d4c92be2555643a0ab13b8812d4c9355ea2544d6b297a7d5b0d0753ba7e3c50d21b3f4393547ca9cc489a5e9a8b3153191b4dc9bcfc90a0b53528339f49520c4e9dc9ba1a87588528a58289523ea5226b27510d496b2915582766250c9456a2b0d14a44c7d3ed19383b9f4448eeb30bb2544cac2972c33f2c2b3328c944a8450ac2ad0d5254ee448d513f3756cc449d394e956262bb4e5159bb441765693e64c84328f93bac4fa13a9f16277192892b496a5410ea5264e6559270b3394eb466214a4c9394495a2648964c845692a15ad59098432a44529324e53ad15994f4dc68c7543251124b94a1613567f13485422944fa74296273714a4e95a184814a91d50b556613968a944ead4588b14e9569514221c774ab56631915a688a1344ad11ab12f95941457e62b13b8ad5846495b27898a1226774644fab4d11397ca2ab19bc344c612909311ab2112a255ab093092d48468c7423642ad3984868e48592892431912a90ab52e28c8cc848cac4908d598a545894a2952ad19cc7e2eaf))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [101] [107, 119] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
