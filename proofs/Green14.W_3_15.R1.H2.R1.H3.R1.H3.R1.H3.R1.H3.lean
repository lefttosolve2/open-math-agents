import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3`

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

def rootR119 : Nat := 0x801080000000000000000000000000
def rootB119 : Nat := 0x20000000000000000000000027fe400000000000000000000000000

lemma r_bits119 : ∀ x : Fin 218, Bit rootR119 x.val → x.val = 108 ∨ x.val = 119 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits119 : ∀ x : Fin 218, Bit rootB119 x.val → (108 < x.val ∧ x.val < 119) ∨ x.val = 217 ∨ x.val ∈ ([106, 121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed119 : ClosedState 218 (rootR119, rootB119) :=
(br 122
(br 105
(br 124
(br 96
(k 7 11 0x3244793b2b1465dccc5d96a137474ad3b212421f65611f3d14247ad435936a3a56649f64f0917629cb51027fa549a12b5aa54a705dccdfea12e893a66ff054e9a97a9d032b3ec5426d7114e998ab5ace4bb04da9cbb4ab264f0d18e7f9560baa72567a2044094ec73fcfa4d464cbe1a1f49926a41a9c41ad53b13)
(br 131
(k 7 9 0x29c3d93945893a729b8985d3fc8127696a121a5ad4b2e885408a121486a55922669b121a3d2d3ab308d15c4a89989a3c99c348992125666ff50aec80a3a64839a73212433345893c04c9a581f502a709d23e4293958499137fa6576b5)
(k 7 10 0x4ac43a856b151422856b091422547d648ab5ac4c5a9764849555a5623cb52745aaae2644c8a89d89acc8aa26b597a64434812749ca3a08163ce4fa49d3b135988e93b271fe1f6728e93b135f937096a725684a1a2ae3b2710255a5e8ec4c55bfd6aa3)))
(br 142
(br 86
(br 144
(k 6 8 0x4dd1e8d276b52844ae0616a930a74dc8e1b2f1234d9762d44797263d06570709bcd5322ec2caad6b43)
(k 7 12 0x151129819332d61aa116a26cab2032b63a8cac89ba399224b1f15663acc31d562e4c74bd0c558fd3ca3c23d720ea9b14352ced8e61a083ba0ebb20eb32764ed1a55b1d221929741c9d897ccd364ec52a6cfac750c4c49d337f8974350124e4b94f039d89128683a4c8d1fe995dafc928b51f50d246a20fa4cce4558ab81c944dc1d424ac9dbf42768f55c9602f7))
(br 126
(k 6 12 0x5294ec92ec4c8f7428989e2994e863c4c55bdc288ca274c72acf3312524ec89d058e6113b2ae5e898ab7ba4451bc54ab312228cb24dafc4e91a52826e5e5fbc666404f1274a51e280a354eb9)
(k 7 10 0x3dc13b7baad4b0316a2ad4a50c4c939ee3dc78976bf8187baae262d4bf11598a42a990394ace5e990639d49d226a55995b037ce4754da757e21a7fa2d2b2ad6aa3048c8d1613b5b508a548c276469b598a50911d53a2154a8b0a195a9d724344292681859216468b14e24f5347847a4d732b5a8b307ba18b5908991ee2622a9cc4d0aa1226a526d7707)))
(br 148
(br 86
(br 76
(k 6 9 0x11f0b31b6265f88faed2b4117e425070832b91f1359a442074341d76276832767b20697a0e7959c841767f23cda1e536a1)
(k 7 10 0x47c4cfd11f072448391e869224343d8ff4db1c89a1abb30ccc2429b86a9cb08b248499a770d3891f488c741d430913b26cc24ac3dcc21fc7950a6c2890948942ab63850a6c24612ab59895125a187f83c4c83c8576a5023d4a1651b133089f24c4a94e43612732128f93386a6ce212f7bc2542c9))
(k 7 13 0x41c5f9663f50753a7421672959fab9045a8c05f33cce7222c9183a857e2269b5d89114d50cac17e8b50aec48bf5728d09f5093927c6d03dc4d224fa75665da6441c1569997a0f4727d665c825aa13690b0706741d2afd5da9442496c4d327e8a125576036cbe1289a644a8952957625a95215370720e40d073dc309232f52bf566c9))
(br 127
(br 100
(k 6 9 0x22c505fa20e9544e5a9b12d4a9fa83919435132270750aecab2d447d0d4652a1333dacb3909796d0626ad)
(br 76
(k 6 10 0x2b57e8f84ab042028d1ee96bf0da4aaee2b4d2263f5760fd899ed8335089a860e25b075f848515459135dc1d6a1427517e91121368fa4aaed822ac9090744c33c7d2abb176485153dafd5b41)
(k 7 10 0xb90fda0b041e2b97e95a226bf136459215dc1c50ae451ad4202958f92d89861164958a8612844d9770790ab6828d16a283155d85052a89aedfa2ac9129a0faa120e9b20e95a0aed8244d194843ea868392a305232ad4618efd25b078990790d055aa5)))
(br 100
(k 6 8 0xab4ac051314e14aa73dd66fd04cbc4505e24ca6d67071074d87ea045a89f4ac354e264a10795292d4365ea755b044d9012831355853aac53a6e1aad)
(k 7 11 0x14e5cbf45193e1fa9127d4ec110d5190d4050750880bf57222680a0e55a8d6a1215ca9c16c9b5c9574156a344da6e4e880d346d1f44fa756607d51cdc27d4e9d2024053650aad820a181a7d015a88f9273dd66ab56a641232f28c4fbf448c1d663f57211341d4e9120626e0f2b1423f5369f6089b1ee1bca760aac4da825052153ae55aa5))))))
(br 101
(br 129
(br 145
(br 107
(k 6 9 0x4ba8c4b946ad0997887f19c7925592b31224eadc869021f5e22b48d1bc99b08c913af192ac44fd325293a2642da756e3c4c12752e294b0d051d13f388fa3fac546b5)
(br 147
(k 7 11 0x17286b041fca32a8b321a9aab456ac4f2435822c4b30be41afd3a990a54b8c151897558a358b446493f2763a1e45192ec1a088758ad421c9728c2b61b2f2c899324a54294d0c12750e51d9c989d5627d)
(br 127
(k 5 7 0x324ad4e45055a5aa8c4c8d11f5224fd6a21cb54e886a64a52c516b7)
(br 67
(k 7 11 0x15ac91025ca94b10b12d5022d4b12cde2344b55c8a316278a6458a3a64ad61b3f16a5685cab6ce2ce8e2e602435927909127cc9948b512a3eac5e228eb116a25562c98684e5fa2963a592cd0d5ca2c3e9fa5c8992c4c986b044fe3a1e25ac749e24258c74ca11a5f96499345229d)
(k 6 10 0x5999e8e0f192a7cb31628b8388b5b83ea6286cbcb759d2f63098aac988fa5999e8e157311f478957674b8b12e478a8c8e9922c4c978ace0f4f)))))
(br 142
(br 120
(k 7 10 0x2dc2156e1ee995984cbdd56c92e44c9164850d4284f9fca322d0d146593eac43dd1a11a6f025cfcd2b7116439eec94b88b5193f06d2ce7e47bdc439ae35cc9c1a2d32b516a545622ccab2d445ac44c96a21da235d63592e858a2c5fa666a10eb5116b12fdfe24a97a2c6ba642cad56e9d)
(k 7 11 0xb13dc52ae418d16ff0a50b31b54a992d5eeab038a2d3a1c4695a88d24e9d6888b13ad1488ab4fc8b1fe4866a9d4c8b72acb924effa0afc5289d2b4458ab37a94b57b837ab4b5133989229d5f92512255d33469bc46a2cb5266bf58c6458a822ca1a2fc45ac5fe264b5036d05325abdd56c9))
(br 148
(k 7 10 0xfd2343ca12ad058a2d1a5689d1faa50dead1aeb1998106812c53ad792c6440956235721f4912ed322ed6210284881688914cd553a4cc439feb107fd54f24ea655abf08d5b9563444fa6492932b324ab74e846d0533494536167d35d62f108b8685fa34ad15b0ba084c94a4352ab310e45ac4ad998fd1627d2b64a294869f4505324bab612c9)
(k 7 12 0x1af33056aad4a5bcbe83150f72b556156ad64c9414a439be6a16eb126aa6a9ef735e56192bf163572822ccb12b4bf9a89764bdc5288f27562d799c64106a52648d2fcaba08a0a6b3f8ca421aea6c66563242b683214664eff))))
(br 123
(br 133
(br 100
(k 6 10 0x21aad0738c885588466ba464daa55aa3c2c2a19cd5a3c50d107435aa5c25d06264e6b70d74189915b0912d4c6a71739aac3c52215647c750a2acfe294950fa91264e6b3)
(br 120
(k 5 7 0x464264b32dd3a2349d29aaa9f563291335c8428a33ed35622c4b72cd322dc12eb25bd5d6b1d)
(k 7 10 0x2672948ab4b90a3928ad35e1214b1da08d711a4086f528a54c9ce5aab0d7928a59689d8a592cacd7a0827cc55126e5588f2aeba4bd063ab51399288510a4bab44a8fa4e85197d1a26a8d56ce6522649d2668524a97283398eafc2756e3a8ad2d4b74689d2d50220ca312a267352dd3b5d588b130459946612aa8e9cc23a5920546554d799a5d4b19)))
(br 139
(k 7 13 0xe6ad404b5162093a973d5291b014756a08e9cea73b55d044a47d2cd0d5689da5e3a95cb41849749d1e2c52b16259ab47ec76671925aa584793b86a5d6a58434aa6c15290d126735683184aced2741a3d6249d2911e54d0639ccc47d2d6628213d060b286a635339ced56c9)
(k 7 12 0xa52b4c935c2c4ad998b3266b1789930712b558ad15b335f8b1294ad64c242b4c984856c64588b156afcc999c342d5565c84cad5e222c1e32f49ad61a2dc569324e87f4989d39916bf093aa2aea9526b5838ab2d428d57324995abc4127375ac1e562b4b92c45884e89d49ae442ac5e20d2ad2e43c516b15f8a69bc3c65e935a8b164c36671d)))
(br 93
(br 133
(k 7 10 0xb509b26e7396b24f10b9998995a8c11832d6492978d6452846a96320de733fc992956a0fa99234b578a8c2eb334690d26eff12a6ba3d6a13647a1b3364850e2a9f87799a342b3338a94d9490d8e9f5e2b113620f634189f1e283a1894a6e2665a653fcf15191d1366f22eb3cd41f53e4db2666bf)
(br 127
(k 6 9 0x45d1913290d8c264b58692d8b890a947eac632830f14652a9082648f275fa4c968a58c92a5882d60e93908f112d4854a58a3a7cad5472b)
(k 7 12 0x17e64c242d546908c95890d5fc740a378c760284cac8685fcee3a0c959cec58886a5a95648992c44ab257f3394c1c6b84acb47cc84479262b4b129507530992954b5a858a0d4b64ace76324bf4dc9a8f95a8fd64d2e8612a58b251917eb94345f8a58c90d64c9c528a0a64a53e51d5a884a4c8ea8d7e252869f295649cc588b15ab5e6717)))
(br 81
(br 145
(br 147
(k 7 10 0x4544cbfc15a8d8bcd44e84ca724fa757e24248a355b291025287d2028d11a4c90140cb56a0fa8d2ad5a2648117e559d583410ff2ad5a4e8b34c9a22156b1d10da18d78b8652046ba3ab513af13e83fc9d2c90268a345349ebf4faf11ae8ead4ceb1)
(k 7 12 0xad3c4b522a970a52c4b58ab5c2b44551b017f92d6bc5c5a90e4e85696b410ad90ac5fe202b52c5e3071e28c84750f6709d9ca3b3785a2e272811629d09d4295a9cca45a962f18386088a89e8719d63552b458c761a2b4b53042788d33ac5af3301f50d56a348096686ad50e304811830d4b8609624cc34163150b12cc75fe22ab186ad5af3f))
(br 133
(k 7 10 0x4656316aa0a32c10ce5596a1292cab52f0908d2649ca04378ff33a956a164a5102b50ea4c87326d022054ac14bcb44ac9599d624ad1d5abc414b2d5a8b59b90922a4e63ab54382951e86b0486ad44b56a814bcfc8698230486ab433a2eb18c83c93a4a51d3e82e9f4ceb1788f141c40a5c2052e23af133d3c9c95a8e9cc9c95a8ea1d6a4d4789bc4da057f33)
(k 7 10 0x15a5896a52c74132bf1ae5064eb58a8bf22aa0a4eb58ebfc3fd513064e4843e493a428d5ac045ab5e971715a2c63278884a5c50cffa5c5c7fa3b2722e252ad84b5d5614b4b35d271e31d2128a9074dec6f920e475ae50483ac51d93bfd6b2b1e249cd73c5624655a20e9d20e86ce4ad5f84360eb57c82d5270d8e92b06f8ca4f1d14a46886a04a55ab5e2f33)))
(br 75
(br 145
(k 7 13 0x9d192a0d2c5c97e1574156855d05931711a2ac913054b1525e609413c8b534696132b703ec767eb57882d4d18e80d7635f8f34193836d06968d23a5a9a2a094110ca09ae962c34193a95730104eadcfa10eb74c852ae48110ef15a939554954bc4dafc8e9376715a2756ad799c2c2641a67ec95a8b532856a662b0d)
(k 7 12 0x569930917e16af116b0db1c744364e21abf49c5c07da2ad5f2424d749d272b0f98a90d15a5a901529931d938a517ec924e16b011fac939d2e2f430b50992056abf41c2c0e72f26e958590d45c4ae5b0b22e85a3495a9424d3a174909a2bf4694b1d5c9151f309073648732c8792fcfb17135295193265e16439b5d2a5fc2c9797e9092f0f6c164c355a21ac94748ba1af910e102f90e6c94a8815fc2d6b33))
(br 69
(br 153
(k 7 9 0x1bd621e2aaac57e7cc1c5988d5892b1631d5a91d5f90d166529cd9209564acc4c94ab56bc5c5c96609578c551758894ae4b51e2b310a7e89e489e2b183878a7c5ac74c914d585e23249e1d49f8aac61b23)
(k 7 10 0x1090b5499151631da1bfc5a89d2e4ff529153c4ff1370d5882fe3a9d1fa7fa2aa52c4ce0b12d63aff14b0111a5a9665291d58c5416af164c350e16227af1348b18cbfc0d69978c042e4ff5283ebfd631523a2649b588f164c356f23))
(br 147
(br 57
(k 7 9 0x2b441a945cbc41272f52d5a296a52649559b2423c93a084aa3d9212a8d24dfe126598ead44063a2d61a8484eacc4054a578b90d079306824bc5764c5c276431da1aac2b5fe2acad9a8b9274ad9482d52648ab43e96a68a763a2544990d4aab592bf)
(k 7 10 0x3442b5930915a598d1558c90ab97a42935a8832cd4358868a0286d8d435fc742ad32274ab68858a0c2c506ab083c86828ea4d6aff03c52b07435921923c97f41568f141c3c5fa83d05621fe83a2a86ab42fd2ab14c84cd051d15641d0d4ab2455ac56b23))
(k 0 0 0x0))))))))
(br 129
(br 145
(br 81
(k 7 14 0x46a84b32b4b516a79274c104ec95aeb11622c4fd3c9ee435822d4b108d2c52280a9c23603071fec11621fe7d60b5e966b053542b77f92927e60bfcf116a4fcb546ce4949e3256bcac1655a598b52fc86b052e1067f8bea113ab33456e15a204f159a1c568f1599cdef0b0812c44756a6091d58c1e9e29c58a8486a3a5a834c051d78acd0e18258a9c2c5065faddfe8b09d202c1938d12856e2645ac9deeab)
(br 85
(k 7 11 0x13b7e95a294c960a9c20d83273dc5c97e5984050a4ec9d4e688a725c2fc59c04f22fd3b27166f74c87725cf7202b50e6a756886a2d470ee35bdc80a5c538ee2e5014bd3c568c95397e7349d832f13a6091d080992a70c94593ab339cbcba132c108e9cd4e4ca7423a6493ece97a2d7e116284de41cec5f9060ca99599cdeeb7)
(br 69
(br 91
(br 127
(k 5 7 0x334b110d668a09f562c923a9cae48ea4258b44132c90fa2cce6cebf)
(k 7 11 0xfab10b159bc4b913914a591725997e7517e9114ec9ad8992945f966750cd7891a5fa44c9a59cc3ea1a2453a1f5a22948d25d0d14a469418e9657211a911454fe1ac9538474caf1162c959a1c274b5408b34c8f75284eca4a5324d2334c92643e9faa5a08cd13a86afcb9173410fad1468f12430d1ee5fae63a13b310c953c3420cc99493a1063f592a7869f47890621a7d64acd633b))
(br 131
(k 6 10 0x4cbc6824363ab521a2351d50ae45c89d09146a845c9429f9490d4c8b98eafc14b414750a4746510178d04914cacc47491598911314351a4ed4267538914757eb1)
(k 7 10 0x3453abf1eeb314258864c357e59cbc2751a64852992a759829d224fa348ea14408f1528a721ccd5151a675c8c925c64d9d4710d989e32f13b5391d13b53b26cea399d62fd0b13257e254b959c5c99c58a1a5ccbd2e1727fa9486ac41f5fa2c52f86b254ec1)))
(br 89
(k 7 10 0x1fa67020d624f3c9412837533c1c908fd41cb7668fd2dd622b429d224eadc648b741a66965b0c9296828e96214a58a9c09178ac4fa3254e677e8869e2fd4bc398f1338b13c480d2cf27bc1d326b0f1339ae495ee1cd5a122871cd6f0b)
(k 6 10 0x670429e56b0712556868ae5fa0f27b93abf0f24e8f17bad450a1ab9839210993393acd14268bdd6f3b07bbc49d8397216a9d56842c84cd142286525cbdc509325aa756f2b)))))
(br 142
(br 120
(br 126
(k 6 9 0x1720c935a9c4eb45572f045acd4a4ea8c429721f532286ab4eafc22cfa29eb99a84e8fa5fa2cb2b1)
(br 91
(k 7 10 0x9ea731f0b385899285773f1461a2a385850ac576558a32c4972ac27616bf45d0c2d420d16d15064224aa17b83d91641d0c59c956216641a64b524a9d0995a9254ea2d7f3b0bf5a9a22e48f2fd162d424516d10c939a9d572f)
(k 6 10 0x16655a944eeba2766ab113558833acc8b2ac33aed7e2fcb30a12cc8f9aaadee24cb1126bf17e64aae5e9908d215425a8d12cc93afd3a2c452aec7baae4a2d4bf0c768aae5ea3)))
(br 140
(k 7 12 0x4798eb1256f729c58a2c589ee9fad45991e3d8c75d956284915f90b2adee142bb2ac9dafcf75b84ecd44eadc4695a5a93aff51ce42ed8e5589d2ad7e2adee1ef2b09d5fced6e2ecab31c55bdd1e2744e9a448a9546054d06a33eb1cab2ba2dca5a4a6a8f2ba146a52de929aa75632508b2ad4a4e84e91e63ab4b92cc4797263aecab8988d2b4b92757e1664596562fd)
(br 100
(k 7 9 0x2aeaeaac5997f07085ae96ab7156fd0aba8ab48698e4950d14248b1d66166b108d264ce83afd7612f7ba64b555d7c569665886d5f850addee0b12fd16b77f8295fa3dd0ab30873dd42b72b58e0bf42bf458ab4116855f8b57badd5741)
(k 7 12 0x1625b28d0b1625b9aebb0934295ab917622d464fca1a2d6eff1ee44cb13dd1e51913286b128c5a9e55a15a68c4cb17e84c89f1328c50bdd6eab04e9c485838a7344b55b855a75fa4a42dc6f34d4521568d12430d216245169d17645bfc1ff27a1842a4d359788b5baad32045a1677073f44c95a932161cc8b9dadc25ca35d916ff15a5bae43fd434293b50d5a1e4f7518d122c429173b5baae82bf))))
(br 148
(br 100
(k 7 11 0x86a2cab21ab31168499b2507d12a48b3427caf9ed9b3b5987d5043e89f66c949921b095dc1c116b12ad7e0f67d10a3ea44a51e2a0a656614b4894a2459ab32ac5f9622c63e86a2d4efd1095085da642ee1aa110d45ac4fa13f0ba8b48a9c4597e53a659a2fc84976a10a5939b5c7d0d45a9d1ab70973d8cd2a21c612a0cece61fc1fc875092ac71cd661634129c793dc97c2556ad)
(br 120
(k 7 11 0x29cd1085a4a9d3354628c912aa8326250a7d32bf12548907509073f46bc953a277073f54a4c4a14cacc5194268837a3ed1142cd4c892a8c47d2afd52aec23542272d74953a35ca71af255285199b1f29a66c2c50c8532264a521647cd745a7e7ba35a2b7096285165188b2ecd75b92b2ee0e29d197e8a14ec1f676bb0fa28d9a28c7b4eb5e4ab1)
(br 95
(k 7 11 0x8142d044e8814289d20e8d5185591641a356e2742748b83a0c51956459214e8a319a4ea2e0e9f4cd5429cd14e8a327d4208b4fa849d4c885a8c4c9a2ab13b7ba2d1b390a1838fd5893b0fa9749c45a13074caec558790df41425760913794eab282bb588b32eca5aaa7b93a3caad32ad)
(k 7 12 0xa3a54a51322567ba956e6d0a3142f75ba3445bf45386f588a73ca12ad0b145835d62669ef2ba0814ab36b95b4b122cd07d41ac46b97635d4a2ac8d568ad1f54758d04598953357651ca3aed63337e82ddae9d07bade5615a915d824506a33ddae3dd42a51560b73eced7623ca19587d142cd2b49d6bac64b19))))
(br 133
(br 146
(k 6 9 0x992c452ad41ef3552863cac7b89da79af3558c6431c7baad4a16a8f31c813e88f31c52aad5a2059b410c70c652aad5a31d9ac9)
(k 7 12 0x2548d2b4e67f9314e44b96e40539439fe2ddaf415a85a89d9ca8c3368222c8693a66a666ab7788b316266adc86b04ad64c7c988ac96f2f5f93935d3117e294b755cbe83150bf648ff17f3551846d045fb242fcad2851a4acd75885aac4f752d356e041bde6a1ae8b20caba6a942b4d79a8ad4acd7a6ac47b88b5f84351695abb258319))
(k 7 11 0xa0aec46afc4588ba0ad426425433c851b4132672ad1313c4c90a32c4cd45d063e15a4ad1f46d06424d445b2428ca733a7e2d4a5a95174d8cadc0b137c855a4c5211ae56d056a22690cd541176b15f82b68222cbb2ae9aa517655916b18c8ab12b4d0fa2d55614b2fe9a7d1b517191561631945c3592c12260b199afe2a0b15dcd49cb263e182d72ecb132452962334bf93d0632fd)))))
(br 133
(br 81
(br 120
(br 156
(k 6 11 0x176409f48d08194833a5a81234de2fcb731d16cd11d5f8b35ba745b8bb05f969eeb746b4450871244856883eb449512a675d89d286f71a31d5f8f727566991322ec8f3463ab5)
(k 7 10 0x23b294c5234dc142d1468b3106d152cb44c96a52c6694a835992d4a51d5f88d4744746b20d4b2d68d0c1015291ad15b8f711568a7d015a85f1f49b588b1a044062e5b89719e66995fcbc52853344952034b4ca1a1a25d966a50bf2ccd1a68bf2ecb3a0a665a17e58d8c0faa55d96279266b1a2c1414aaecb352cb62a274cd28619ab199a0c335665fa7d2b0a53e8794699a50ca52869996aee5307))
(br 150
(br 82
(k 7 11 0x40adc52e6ac12342826121292a056e4cc409ff4d257591ff4126d8211e7fb04489416094192b1d5a9724a5d9430dec708f2cb055a22e8311d398d6286aad5d06b707344b1da2ab09f4ac41d6480d04a6c75a2b5)
(br 76
(k 7 12 0x58c9b54c5fca4b18eb4116a5f8b55990d2ad426084e49ebf12a3989555aeda219a5ad345f9827540d646096a2fd2e4360e2ccb57bc8c12f2f5f90d27583351363347d19a9b1133ea85024a49d598bb2ac559cc204739b8bb949f5a2b70c15092941d332057e1822ed7e5ac1d2aff)
(br 124
(k 7 13 0x2ec069699869b1c9458d5b0704ba6c8bd8d7e4048710680ddca0afb635a839841c352e4d97e5f5a36360a042d4c2272b54084eafc9cad5a22c68131c5d98e5f16631d5a8717656a6d420ea8f0ea2e92b409f4a9c7c9c843a74c72ea8583590d19c95a60cd42fd9a46868c1c419f5424e8a11069b956d15aadc1439ca843eb04638deada0850b06662b5334ac8088756d0d0723ea192e4396e83a0d6aff)
(k 7 11 0x2fd391a2b506f48a02ad1394e85598ea1569d417e5bb467212e45cd141b04304bf68a745fb366a8102fce5a234468a0ea15d89722ea0881275a3070f768ce57e2748ea0e849138ba84a68c72ae72d15b81cd1340956478957fd0421c73a6a72d15a88f3fc5053563a44506928393e4ac045d86f63a855a8d))))
(br 123
(k 7 10 0x48d1921a56afcb51624696a4d52956d144761a46452ad51e63d74304ad8c95673087589415591d21292a3b415a94550c7d9194115b2924b1d5fa144a4fa46a1a4963a23a49519588b1949655a97156284c115a8ea4455d06461429d2b44ea045ba3632122ab1426886f48a74a0a057f39)
(br 132
(k 7 8 0x252812ac5a95663aec8fa330126e23eada09414d632284b507d5290319a6b04aba0228463ab5562ad4b4dd6a18f2b14a9aab49ac0632404ab2744f8cd80a057f2f1015a83347d50cac52933019b9012c480cd63325)
(br 138
(br 96
(k 6 7 0x2fc952845ac344654a5889b9febba0828673377c9f4918aba0859436322ac3ec644185955d054a0b57fd05f2ad)
(k 7 11 0x8152963192fc34562294f950455ac55a791623fc875a8ff5f846ce696ab8a1142ab63a2c2856e2de4648c838b74584699a8114a8f246ff33d056a14199bfc3456eab2724bdf2234cda0a057f6315a1f56e020cfa815088168ade4614a5895a6715a5294d589f632345434bc254a17f88747866a0c5b99d03395a84bcca1425a94166ce49140add7f3f))
(k 7 10 0x4caec95a4a8ea8ab1132c109756907419362858259c8c4694a2856647463a3448a955a12e4e98ead15a9a8978ec95622c42ecfa56a9583190818c87fcc50d4c93112b92b454a4951924ad158856a6f257c90d3463ab511d37a4617729474ca55539265354753a4748ecdc4c83c9164e9336f94c1dfe21a94a0f5526e13b2983ce502bf))))))
(br 93
(br 96
(k 7 10 0x1f31510752cb4418ff4b9324643f9434b9072d52892a327d434434ae47892cdd1739cb592951567c8a125cab5284acb50d64c4c436660fa8f4350655847ccd0d64ac47f92d868a1cb5f22b47d435621f43ec347f90d3ecb592bf)
(br 131
(br 150
(k 7 12 0x52ab43fa6417499508a12d439906997f8ac94299529251663e96a8f07326e82a1873276b320c9baca969964a543c5320f14aa6592cd0a5266821a28d1fe99106a55083e91e4ca6c952e223d2aa164c4c5095a1a329434f14c841a65fe4cc19d2a3fa6592bf)
(k 7 11 0x22c44e824c696b5296bf19a28a7922d621597fa0d2a131505fe992c458a956a0a6a64b18a8435628b94bfd7e5b4cd2530d19a869293c8ce9564ccc2fccd98a5617e4aa64a514d99ac62a2ea4cd628d2664cb3652f1))
(br 91
(k 6 8 0x2d5a245a1278a0c25d5a3242c6326489978a0d36cd27e848610cd56a442e8b59ca4aa10ab468ab4cb465b13)
(k 7 13 0x4b5f20b20e701284912e8a13a86734cb592952321f5924dcd75aa2a1f612b11929b9378a87d3361212aa13442ad2aa50571cc674ab265a9908fd656a4b4c789899669134cd375f82aca5a0d8c294b18cccc9b96a26ab18cc247c855a554b2d9282eafc5a8a12c541ac94b151132fccd2553212f1352cb686ad))))
(br 89
(br 123
(k 7 13 0x1ae5096a4b52943592274a12d49ca96ab92a640f194a46b12942965285aa8bf284999ca3a1224791d429f444d1eb510a39a65930719a428a111642a95062e49d284999c89cd3c5fcfc54e729fc8e3a2844750a9964adc0be8321c43b1c29506672724a54a45c7d649fc4c9927b508831ec7f48c0ce3dca50a48ca5ca4fec911e4e92f3fc6562284bf14b92a724249939aad22ad)
(k 7 11 0x4756266bc44e49cc753abf3256e0c9979ae9910a1a52f4c95948e730799a2c1e452d4a7f21c439bd5a27484ab5564a45899ab7788b113996a541be6603dccd4b4a9be5b070cd2ad2250adc378739289b11c4792a6f998378e68f84ab592c7))
(br 85
(k 7 10 0xad2dc264e62b4d78ad0c6b8ad264d79796f23192306722dc92a3d4356c4c42446922d189889c2489a8452b45824e5252270956b1c4b6462d4bf284d70d75aa3e4a1423988f2862691c944cce55a21a9d12356ac44350689a46992564655aa514a3995a86b25822148b091475722455a730b3c9537232c62b69615a739cc4d6ef7)
(br 123
(k 7 12 0x858e9234cc1c43666b909d4b932246cd26686bc60eb10a1968b14d4308b94b8e6a58c8b120e9191ab42671913b235892314b4cdaf1952b044650d4ad6341897464bf898b11e2990da8e8854bc2cd35394699a2569cca4fb41145b18912b696b39452534b50c942465278b4646b7)
(br 99
(k 6 8 0x28452bc45284a8f32d64b04789923259a25c84b2626b7092cb626296660fb334251a24a84c4c4bcea4694b33509091828692a0c27b66ccd92ad)
(br 153
(k 6 9 0x12f58a64509233c56216271142995fc1c5f9ae64b042942ca1a21a7b6692ac925e86ac55a1ae35e1ab12566ba94294fa4d4b12555a2b49586b258297)
(k 7 12 0xc10b133459244488eabf10d43962668b12c922f10f15899a8310d9799ac991adc4e5254255a2c456a942b59248d4b2d2270960858885648979625b58e832344c3259a1929cd0464c964647c7d23f25898459827d24a5f88166cb410e7d335030941d2d6e97))))))))
(br 137
(br 93
(br 124
(k 7 10 0x234a192550ec64e54393ab49c88f928ff839532ad6e1fe55ab412a47bfe72cd2723fe0e8da0ad4939214d5822d494a4f4128c4cb06722c4b52b4b312755a864a235293fe0ebf12a8e96e18f098389543582c9)
(br 142
(k 7 11 0xc92c68aa6741132265a225c55adcc756cb44fcf6518c92ad6e31e322b4569427d16e992d45bb465b390b163c942fe423fc4ddbc509a2c796c1c2ae82504d1338b12ac34562bf0fa52b26a25047f9565ca442dcb946b465afd)
(br 148
(k 7 10 0x93ab44ca66a0a2ebf3241f54a4c899132d15bcb4a09920b746d0425682990b74cb465b39058c64c999a132506d1f4f65294f24e99a4c7b08399ced1a4242b9ff2d2c44cd09aa9091272d50a357e335274245292a5047b50cb59307)
(br 127
(k 7 10 0x2645699a8a91f9684a99ca324268adc8fcb51b4112a5bb241f4b5286822fc5691a0b3332857f41908468f6c912a50a561ec8d2948aa669623cb0a86674196c1c08d2c4fb414d57e8c9336484ccd4c904aa96a299d065afd)
(k 6 9 0x12524292ac4a1cd41a28d9acb43f5631915a2d45aac44b60e7ea351e17f075c815ec6ad0c19391f142a596c94608968b7b1b44d647bf5574105452a8f0a0a551f2d9290911b2d83847acdfac9)))))
(br 81
(br 142
(k 6 9 0x2ccb18ca750d142c715a2ccb7508f731e32344f791868a757e9b0f792a0e27ea15b89d3fd6a4658f2b28250852cb5a249450ce5eeab)
(br 149
(k 7 10 0x1a226cd1469823dd632309d2956e295822522b52f2558c6422e7ba3d5aab12392a5e2c6b219a8154cab16e83bfe822735319b417cad44c863ce51a1fe66a644e49ccb56e8da08272f746ade521ee4ccf794a47255884ead5f2a1)
(br 86
(k 6 9 0x23491ac4f91622c652435f209729d7f4b7f9ec94a3224ab191a6c5a9433f62e235414a4a49172cac430682f9939354a5ee3e5090a137d058eab)
(br 156
(k 7 10 0x3dcc111a7e8b766a04ab1fa6692a2fcb52ad1aff0a13348a3d8a12fcab4c8539a2b713634556bf46cd41ee9b3451a1ee8d508339f496a65662844693ad1558cd25a9d2843393a7ba642ae5a4e8a17ba357f29049d9b4116e83d2d7e2a67fd2d6af9)
(k 7 10 0x48cbf2d47b2ac7ca5291c1c588409574191bf4468ffa08812347fd049789d92be57e08d335027fd064625a3450946963353e418ea5968957e8a146d055648c9987ea6cab91d041febf2adfb350a726533978a110246afe0f293e6aa91)))))
(br 85
(br 123
(k 6 10 0x1ccad948915063a99232529624b46da089cadc50ab42de5b412c6462745988f215621ecb150ab6525044ca8451d5a5ad463b25053166b7a0847a44234b19aab42156e47b262e45c2656647d063afd)
(br 99
(k 5 10 0x11d1413249d4b64a5053943496cbd4e84ab4688ad212c97cb043f509a091d968f934696b7)
(br 147
(k 7 11 0x12515a7ec5c56a527ca4a4c96a8f0609fa56c5e8226652183412b5f3430b12fd322c709182d126522283092d49956cbc7e8f9608f95699245c7e9175689929583414a46095a64be6860a53e5824ca442b94ead1094b5325689b21aa760b265e731327e8a51223acd4a0be5824d4a8d046096250e8323163290c1a0be55a4b4993f442562ad14a4d8a8c5cf956b059297)
(k 6 9 0xc92123465ab704ad4b2da09f216b2d64b045065a1828f252325f31f9294132490a5a991f2b5a1ab40f2849833548847d04b1568a48da9aab592fd))))
(br 77
(br 99
(k 6 10 0x1395b88d56ca456897ab4b74bc7424e99ab52594852ab4b78ec6442899a4a849c43cd040fa3acbd2ea15692d495095b81f65b414cc56be582c9)
(br 123
(k 6 10 0x294992345b9734124ab10a1469a24c95a25c2b52eb12cc5b87b2c55aa12963d942bf92850646a10b1264589428d48afe0f290a12fe0e7ea4b1d)
(k 7 12 0x2e4c12fc26566568a73e582c9091cbc91c1d42247075f9fc11a3463ab92468eac5fa12d53a8284a34a512f49646b1096ce52f949397f8691846324a594784b65f334261ac956849646b1246a50a73f5337fb244e8fa2b43ec3592f96087d425251727fb44968ff3e88d68868bfdfa3e52992d2d6e97)))
(k 7 11 0x23c649f307a5856afcc93dc9c23cb72b447b2452932649623f4b7266832311e5b95b29a5894a3aa10b12b6528e9294cafc9ca0e8eb24f6f711d4796e296b70b6a5ab54207396a1299933378ad2dcec5696e7cd2d92c7)))))
(br 93
(br 149
(br 131
(k 7 10 0x3fc51a4266ca48a89390c744c94a28e3a175f228d330f9a5c5dff2d1f212149c766e475721325291d58a0c96a8c4754190a4dfeb516226c992c4a59484cd2c266832105d90ac5fef11263e66622ecd509290837f94b788ff96c5d2ac9)
(k 7 12 0xad55972a5324a08c164c9c51bc45ba4205baacc7969e343495471d0cd50993092a64b96a45d0964a52242b749c304b716e6ba8e5b1725b1542556f907d5099a0c9998509572d51c5d19608a346672ff))
(br 127
(br 131
(k 7 12 0x50445a3413c5741ac44851aa082c98e8326df32d08d264a311b1513246c8682297217c8a0a3c1f6828358ad42851a2549b4c9215284a9493ec54255072158bc44a886a551e4db244b45693950d051a25a7b25b292725ad053264886a2c988fa86a0d62bf)
(k 6 11 0x2fc5f99c5096a23a7cad4cea321a8e8a5045c552ab17884c84a99c33a2d63150b13ea631d1630d5f886ac592fd282255f23e4a3508a322a86ac57e2c52d43592c1))
(br 139
(k 7 11 0x2c68c8a53e54243486ac57e3e44ac3592c10a52c66e3e441cec4993252df2529cd6a21b3b093469cd7e16351a34a5a64a5a9486a76b17882551f3b027d82592154b4a9cd9307066a341cd46a52c6321729f28c5ca2c84983270ea26aa0ab4d1469cd7e0c139afd922544acec5292a5f8a0cd59a22a869f49aa5563630a352b5de2fd)
(k 7 11 0x64c244655a2c4bf7ec743252d928c112747ad62a86be49099a242934696252866cee5a2344da943e87d3c8fd17506b17883d93e469625d2124251a935f8bf08d1f61ab121a956490d31c9b125a2a1ab5325f307))))
(br 89
(br 123
(k 6 8 0x2dcad2e45191d334a55bbc49795a244855baac116c90a09cd6eab8b8a5956a510655ac448916c98cbf43e96a16d3219a8e96a2c5e287458b126494a3aa0932a114a5889f4cbc53707)
(br 81
(k 6 10 0x4341e502948797896220480a6478ac4b74b16a295e24365e2048ba0e9c8a580bc68222e83bc5628ea2c1e2fd1e301939015b9ae21a4093aa13c60e9b)
(k 7 11 0x9d0f22d65b0120297ab43249d97bf43c532648994d86496a551325acb458e828e9e49d9dc1c4365e505177e84a55b412d60e7f1e222a6786880a3a64bc44051d5286758866ac592a7193177e80d34142a94a0922992aa3a922b18384eafc4e94aa08a58e962f11e2808b186b256e8b)))
(br 123
(k 5 6 0x4bcad25ec11825aa8c26e5a9cadc22e323262efd)
(k 7 10 0xc1132569af2f17256adc6099258a5e5bbf4809155b86095a46c04688c18095afd8b84ba5ab5405aea311d3c8b59693a2c4c98682c53252d215ad0c9096a53a032f56835a1a791434355b2d1a258a75fa45c52ad4992c52f0c95068650d6243464c065e970bfa08bf648b52665e736084eb444353a9915ab11014a95a2828e9625f6bad42c55a50b054727)))))))))
(br 102
(br 125
(br 126
(br 139
(k 7 10 0x17e14ebd2945fb2450592ad499252b44f54b012c6a790d404a7cf516405254bd5339b25671b17e5c864ab5262f456a02a526ab125e4366ac959bdc23741568329e259a242830126af133a5446e0246e82ad528b92b562bb)
(br 86
(k 6 9 0xc709b63d0431e0246c46d36c7a0a940ca9318e9b23663a9ea223663c960240d1b136c7a0b240ea3ca5d8e2456646d36b1)
(k 7 10 0xf749af449ae443592bf20621a92b2636294b116233b251631d06a710d14d2e1728b0bd808e2979f8c910b01639197b858bdc528855ec042654e63b26369b1220e68729c5399c80bdd7a5047b98e4fd371e637015287ba36294cf530898da0246c8cbdc52b1ccf4114e465ef2f6489b21562b3)))
(br 86
(br 124
(k 7 11 0x9790d21a5662a5d26e456c286cd41456245686ff419154cd2697162809130796bc56c22433f1639099d2d7f858ccd2d20258cbe1abb155226a1cd6424fd2d09697496bfd07438ab1c39a26908c926a64b1d3623c870958aa5a6f324638c743cd5664d50d11f01135bb827b266eabd549aa2ebb22a969579a99d271b)
(br 100
(k 6 9 0x18f25236246f712a54853e2e9336c6e7a216c70738bc6e4b0104e5370b48d8e819171672f7b89310149c5e370d)
(k 7 11 0x123639ff211fe8d9233fd8f4118e7f863c966b0916a126418f739508571ec4d9770ba8c349a90b9089b9febb246a1b1c59c6e8212685c84135534fec785a5ea18491b1373992146e2e7faec46c9b918a09cd4385b1e02a509d31e4a24623ca1bfd06970975ca2e20dfebb166918837fa12c71771b8a88dc8c46e475123612f554e4ea48e2a1426592d6414672ac8bba18bb8bcd61ab1)))
(br 76
(k 7 11 0x44c9ec2445d0398bc42fcea2d5ae40cf717e8b26d9245d215dc3412aff9e8499355dc5e621af3d848a0a6295176a18a935255f217e5a98e2fca733be4d714e458a74d85aa6a938bb24285262fc9b7caee1b1b1762829baec4db1e161cc489371b136c79185eb5c9b2fcc718ebb84858a0c5ab5c56616bb26698a2e4ce16c98685f86ba4c735dc5de325)
(br 141
(br 66
(k 7 11 0x1926bcd4294b1166c935e2f250d79ac2414e935e8a0acd922ec932cd4a2caa089e9a541b1acc528a713d7a92a6e4617aa7295ff0112629c9b35e4658850a04b19ac3424535538bd2ecc94a849a9c26ed664ace0219cb12d45a8b559c044daee1af9)
(k 7 10 0x176932cc648b380977770acaf4a58082cca59ec0592730649a48d39d8cd71621355c9015e99d265dbfc19265a2a6a0c944a9d6a4a8b12d41c4b0ad52628a98995664db244daee1a2a458526b51124dace02f9))
(k 5 6 0xb12cc5e962162f114b0159bdc788b34b57a64962bb)))))
(br 93
(br 120
(br 141
(br 95
(k 5 7 0x254409424f937070b57c925435071f28399d02a30ff51a6e2849f1fea31469b839254362e99)
(br 55
(k 5 9 0x20649a3c5999c5192628e022cdfa85cdc59c5c496028690b8cadc508b7528ff23b0d40d32d7)
(k 7 11 0x4d543251feb50ae294ce5aa4b07202b716e1ec8f1254dadc3e91241d2a9939849464a560e6b9ec8ba3d663fc47c5c3fcbed70b544add474b095286527c9fe5b850d250109552c962e28dae470952e6ca92a02495fa594c94d44591e3bac61a2e4928b75ac04518752c51e4c8a1265270d8e8254e69907d2fa8e1737)))
(br 133
(k 7 11 0x9539a073117e4dc3416a4ace52e638b19fe4da5ca08de4cb1d17968a12fc63a2e28441a56ae2d4bf1029aa56c73933a8c1c4f245cb5338a12cc714585094d518bb3316351c5c294c94a8a550a665a27290a0445d624cd644cb261b0725e14a8ba2896cce32194a58083aa661ab7)
(k 7 12 0x951198bbfc24b1747547011323fd6a8ba4b070c735ca34ec4c96f1d16f17869fe474ff21a8cc5c8ea2f6310d4662e8b7e9194352524b63232869e490a32589fe2545fc96522550d7ca2c2e4a12969a294ba1fe86a2e954ca4b2d83ccc4a9428c883ddc14a6499cbf83cecd7928fd7f844a64bf112a6adc9a9338c8a580972fd1423b889132a1639ae5bc963b03)))
(br 100
(br 126
(k 6 9 0x10d40c448fb1b08f8ca1a8981c63b2546501436369b06120480a15362327d0fa9b5888b032c5e4a8cc6d2223a894054ab3)
(br 91
(k 5 8 0x2141857a589f64b090854961624c25f0942a4a738dc049290b408651f5621312a92d3ac2d330d)
(br 131
(k 7 9 0x25409547c6e2e25b0b40c4751759c6e4a23647a7c2771b4fa556b0103ea7d664042c653254d842903aac7420699a06532550c244cc20d62714d88ec2485a6681c95420f33324a7b26e714a90326290a544f8f640d0b25506a12d5330d)
(k 7 10 0x26aa112a0675fa55425ac3411340e528113695b1d4248441d84bf07399a6c96a662562681a861a23b3323b01162195421432b8ec251f25059cdd42255f222e5fa7c8193ea11124767a45d7eb318e9b80840e4aa107b1bd424d9175f89a936739bc353210aa11422d66e0cb378bc3445d4245d67010c74d9174abe51f1b))))
(br 95
(br 76
(k 7 12 0x7d2b441e06a1242256620de49c554227caf1b10b4a4fa40c19d470b50846eaa22681ca64aa1849f28115a12a4990789a071550bfc3e95a19c614a9f204199d172a96a54433d852a81216a19a8236f942d2a814848192a16d0b9a8858ea86aa27c954748ec6c508ffa893598c2e6f0d)
(br 124
(k 6 10 0x4b566952d44abf41962e52d2d4a91b25422a2ce5aaaa0637014356aa314b1d4b54a8ff4352e1bd223fd0d282aac6d26ad)
(k 7 10 0x14301212858a1255397fa8c7fbf43fd4211b8c942ff519fa206a143450892a8612216b5216a186a8d03351725083ea4aa151828e4aa184899a549993b59a06a125a21233cbc3ec2d42a38690712a5053345d4284a8c4a972fd46ca451843512a35a84fbf57228c8b90384c1d4224d43126b32aa59955869d55b1d)))
(br 90
(br 124
(k 6 9 0x41c20512a321a45c4b503011030d5195f0a380d2e361027fcb60e95024c99aabfc23ebea5c6e4224e02ad)
(br 142
(k 6 11 0x8f13251a3271236296022661a8911e11b52a2546b30a310a47a6f1b26f071468cc356246cff11283c3532a113e83ae423709213554649bc34ea4dd1b43532ad)
(br 127
(k 6 10 0xad4649988f142a0cb49a8ada099e26216bd2c61a28cbd80ce45095a2e4ada08478a3a5cf6122f4b18c8bd80c6c435194057a143094669b07)
(k 7 11 0x2662c6c73729290d2c4654b4dcb997a0e12b15b35a4851b5e7b4b1638a8d79ecde37090b35280deb3a58b39bc6d7b0126e4dd3209f8dcdd7a4dd630d0814a841d02a326542569722b52f0812f46b8e7359bc9428e6e265af1b84816eaca064aa50a38d8b796af6021621432d4ccd45b84dd32959aaf61b0b))))
(br 140
(br 70
(k 6 11 0x162ff08f31e12226ff9c8639370b24e1bd8e6bbfe36a30a122e84a8dfe52c1c17a7d85a024d54d4761210626a71196670b28cb1295aeb720635cb940d168487d25458bfe36fd)
(k 7 10 0x92ab41fa83c2437a1297569d423a85a4536518a312d4250b44add2ebd15a94a16212ad9a832a1a9b5b8ad7f8a321ab73f43796f849358bab52e4948d90b929bc8abfc4251756cd542b109524a8351885d3c3c8e69b2256e094ace9e7f25e3ba4c59926892663fd0b4269e971253f4de84a0d5aa5))
(br 80
(br 150
(k 6 9 0x1174ce2a84c1c45e1a84a6aa31014254622f154260e8d06f8089498f2f84a9447902638c722681858ad26689c1dfe106a54bc63c961208b131370b20e9511b4bcaa4acd61a99)
(k 7 10 0x4cd1d2c71715a83bfc5693251c2c46d4646c92ab54a24256a9449c6e3b011469a90728c51a0f3308b2b4855986f51c6d621ff294748393f51c2c09f1d49c6d330d02e9032b4750b5193524a9aa4d0b979291471d4ce0e102b31324690237a8c8a8779a8778ea4e3709))
(k 6 8 0x2022661a22e959c84dc2e4aa32120cb0b80a1ab704ca46164bd2584a1a22e9118e7fc85f2286a53e602ad)))))))
(br 89
(br 141
(br 100
(br 86
(k 7 11 0x13649c248e9f221c7d0de734d87cc84555f2b14792f2131d3e526650319cd1e49875216734dd5c2dd2643891c9c7ea1280a1c93129849f280a3cce3f5092470128484a027ca3c3c8ea9b6390911e611362a66918d1e3e45ac8d0f0139d047c86123b01202f9a090711930bdcc7998255526709554b1c7ea0273928c710a4d875479ce127b)
(br 126
(k 7 11 0x16c4fc5e9258941549411e222c73a0c5ca09e31d44858c8c789631d38c9448d121d5235489b136929f5630d092a44b13e80ea7da0aa4a50a745ac41ccb126c673e8e226cca9191c644950a1d5524f424a735ea254b01)
(br 66
(k 6 11 0x11d2472511712b2992c1c2566b0b04d9f438a6a9598be4929251af5550c248b87d05b4fad416d3f179e8bd504a0c5c9d95fa0c2e4a24a849cc8923c39ad41cc8f8394144a941ce129b2863b01)
(br 91
(k 6 8 0x125448fa9b07d458869f536b124a7ca440e68f0712476132a2e1a1d602161459943e92647c064aa9)
(k 7 10 0xb524437a548684896267929f22d63a8712a92a6c3a891929250594df3386a4b0b0de98a5af94a9ec92a2e49612162549944c4e2b50739b8b5255e3178692541c5a92a52cf41a4494e6895296b1d80863a6c5548b96199d161a650b09961a41e0221c399bd12b506721a809cc8bb08338e70d83a55f28f)))))
(br 90
(br 124
(k 6 10 0x28c204fa29d123c4814a99c44c744c4fa2c2814aa7c448818389396321d27a4a0e815189320e814351d42c044d4939083ca3c479bc33a4e02ad)
(k 7 11 0x9e8a35fa7c51b5c6b8891464f50b4180a94538339ae4fc35091239e93db8840cf6830142883913014790d42c3ea7c408b1a4e8521e4685c0546bd07128452a2c52a254614144af4a54785fcd441cd75193e4350153c8c5ca029314223c449ce02a54289f22a40682872028f20234a4d5b1d))
(br 95
(k 7 11 0x13f0d424488a14fca445d41568ad868569bd178092543454c044960284ab4d31d11719e1a788898e92545c859e27d48819c7330a54890e6789f53e224852541c5224490a41d0b4ac950912a5189f254e71780af43a8ca554fa2aaa92747527e1a4e50d0fda0d552a09a4ad060207337d041bce7174255af9)
(br 120
(k 7 14 0x1fad7254a11222853e22495285af3510d379075092548850cd53e2472510a2162f0d6bac44350a4a92206791a553e01bca79ec8d0b4145e02bd13e21465488a794e8510a9f868932046f4abe45b93d9a829cd2b71bc932848b97b310a7918df3d126162d7998a748c339be9e1269ca6b734de2f0d22f01428b192c7442e5a929fa254a14f9252863a48c44bf5ae1fb414950b24b1d11d44c5e02a5)
(k 5 7 0x42a7cd74046b8872166f568949bc43cd63227cad1ae21d5b1591ac426e0245d090ce639bd5aa5)))))
(br 133
(br 81
(k 7 10 0xa519c9ca1c52c1c5894ab7096c56728088ace44de1a84ab49293a21c8b63c7562a117a3e492c74ca0eb1d2f4f94e884c949cc350140afc8e86710149613373985fa0f014083ac74f926a40af61ab523a808969294b667554060e46445d3a31d168511753d025ea5421d1633ad672f1)
(k 7 12 0x38d545897a869f278ce4c91e212a4dc352564b1c09bc9502a12fcb53261a10b294b5e2f71014586f1628b1169d202a57880cb1d45aa41f3390eb1d45a757e0751f492a424cec26586a2c9998e9b64adc32484ca49d162494b735d930d8189bcbc52963253e4508a1588a164c35ee42484a1c848dea506f4a9254cd094db258ead))
(br 145
(br 126
(k 7 11 0x28b1d45a9453af48698eb10654587ba6d7abf10148845d4180a14a08839e53e955e895474a0a3b250658ec644ac054a05d929f44890ab958bc42b53e29c4062ef73589394e338b10b69f8396f0331e760b7a0b1d360a72de072523b0116e94854ade8a63c6458c3516c9)
(k 7 10 0x23a6bc945096a26e4b0d0bf26cf15ea3b01049592c7808b150c0e733495929b86ab423227464a2e4af181863cec64a4a9b1624bd258e8b164a2e1a50478c944daf45352578a947b98e5392545936c980adc9985b9384faf4c92c606106b12071d45856ac4bd24e99b253624a812e48e992c780848a024fa94594d20fa80a1a854faf44ed2a5293e4db248ca7a2161a26d3b92ac5e307))
(br 129
(br 142
(k 7 11 0x29af12fd6e4a4c708baf8def1116bf7ed6c568a7a125ac1d2514a5898efd8c85bc64ad0918c95b290a92256e57d5b0d232569414264a1bca0c96bec7648a513da6a4ab7032a9632fd788c921a4e850c3592ad13a434495e29d45add7f3b)
(k 6 9 0x91294328fd494fa2274b4ed5ab120ea10915b93b4f95abf093dad3b8388cb5dfa2953b232d792bc415f42677253d858c356e4944aa4a7b1259d850c94f70956856c950d0fa5286548c65fac9))
(k 6 8 0x5688cca51d83a8441cad7cad42457a435093de52136a33de3a253170fd2b6972709b5b8957e95af77cafc2127b2dc8ec1ca0a3a8bbf5ee12a3792d424b73b1f29b0ad7cd2d8ec9)))))
(br 81
(br 133
(br 95
(k 7 12 0x1e21ff2d4fd6a4c93725af12730d9988ea6b0d25a819284a64a813fe129724a809e2998f158e37170f125b015e9314b5f2033d55feb5048a053694c96361e2bd0de89886a04b39bd36435ff2999c1c1f53a083a2be4ca78848a128192844bc43aa7632204225f24c97a22453d6a5940ce45564278c761a11a5ecc4a7c342f50a4686b26d035525f0308ec6cca8690d40cfe02b7)
(br 86
(k 5 9 0x1250fb1906f99a4b2d25b0963a5c86907918872c98ea121a434ea46cff43496c05f2b5)
(br 80
(k 6 9 0x10d49506958424f133d3d071e32b4cad424a818388393f4dc54f113a4958f199c84088b63c549abc65620e6f2d433a2c8aa4a5a96442b1e3ab1)
(k 7 11 0x992344051a455010b1a268192cb448c652e2c6a79027f9f49a8ca0a7394bc5c41a65e2bd0818388121a4350255de2679c8f19593120e8c9cc9191b9abc4814f87fcb47fc1c4b6728d0b1cb502bd80ad411d8dade0210ebd14a5eadc5e98e17a7d23b0914b015ba363227f1913363c945e9335b84050d40af64b2d1255e963094b90d21a4c8a2c8cfabd23a1648b8c8998688b80adde29b))))
(br 141
(br 95
(br 124
(k 6 10 0xa2a6a0b2755a832d54b52964d8df453e93509f78bf50745d2b310a73d8fa246aaad16a254b5ad66212aa72d6ab010ca4056a96881aa81f475256d739475e30d)
(br 142
(k 6 10 0x12265424f124a132fd98a2421491aaab4468379d485494b598838af42d4e28d2a42a4ca1951653a46ab012aa8493f5560219d32a10893a891a14b526eaac0442912f1349330d)
(k 7 11 0xfd45cff1fa28602202fd8b86724501142997fd04849fa254a17f850bfc4fc35321fef14244fc3503352aa495197ea1a0d64dadd3714e5ac9d07808fd13f0d29a2149586c062e1231916b017faf44ac7ea2a912122160e9f3e8bd264813f47ea0e98bc52a20f2b22b395095b29)))
(br 90
(br 124
(k 5 8 0x4755f1f50d0b63787d226830110278a0e9590d41d3e0ce812a70780a540eb559083aaa602ad)
(k 7 11 0xa14c452bc45095a2b53116229a8f40cf5af090bd27cd7788bd2c66f0d0aca557a16d37a0c0449c9fc55ae8386bac4bd868a50d62354ebd80c8c455621e2951e2d79e95a0e2bd11b3511b41142479356bac63220e8d80bfc3292b38846c044688d919c54e1a4848a58092386b5d1235c4290e41d16b150821c93aac2491c34426aa5461a809d55b1d))
(br 120
(k 7 9 0x869f24c93546a9c7e91d2661a476029b091c94fa1947d10aa70ca9b8693511d819236bc9542b111d869418086521a0df1d23aff25ea08d32380a154e22f011fa9aa329ea028d2c6232ff41d0d9c9413fd17809bd2abd)
(k 7 10 0x26c9598bf42a54e4d821692838506aa5b32a9c41cfa53a6d7b0114e4049aa9c2a68294a6ad75b923254388ff80a9d7a22a388caa71fe84b5d6319083ce51a8e86bc8d070d72b69253d418cbfc4d55a6bc242164614329d0b238ec3562a1))))
(br 129
(k 7 12 0x12afd4049592543562a116e29d7a1fe7d194d718ead58838b5c8ec1c58858bfe7e3fd16fd46848e4ab150c64958ff8488ec34ff45ad447523ad835c91a864ab1958949f4a114ebd14eb74e88ea4aa111d53a0e6bad48e9fe4a51d6badd16f11028693a116fd2b52b7f87d09f849075dcff45d54ad11641de22b483a86132b94929274f113a7f8a778cae3abf)
(k 6 9 0x434a109b8689b2628d7ec8c1419cd2dfe8487f98f41475fb191f23e69608f56be656b51fe1414d696ff7e85095b298489b86898a547d2b486d5445d2a50d555689d98d2df2bf))))
(br 129
(br 69
(br 95
(k 7 11 0x1928ea84508ea770c950bdc9190d4991aa713e17442c8e3b070b9172245fe8d10146b254e4a4919ff1d24a86b2552fd0f1448f14aa1a1fe78c7441de29f24a1549586b2542991192d45c923552ca1a07e99e46b94688d649012572924a86b242ca1b1d5492921a21a75495e31d07d92a322776107d9dc961ac94e8890ff64c3532b7)
(br 91
(k 7 10 0x1010ff91852cecff41c643fd060b1919663a2471d80ad449522808a6c8d1b8ebc478848994b58c8b53c5458093b4a4448a93293a244b1404fb239293320c32a322c22ed15132386b2458453c040ca914054efd91853cd43290a2354f1d23ab178ae42254a454a51cd1a4351910d4cc2d1d5a85a9524ec65011524e9330d6489ec85194a45c912a6a868d8839dc75e2d7)
(k 7 10 0x23cff41c6486b249288586bc423c78a4664a9e361ee53cac8c891a9de31d3264a24af148d1d83a8412353bc50a10b238391d09123a714054f2313e26aa2a349f8e962f17eae48e8f735c7f926a591d40646a70a7173018ec1d0a14a20ea158c751e24af143532b5)))
(br 145
(k 7 11 0xb52fd153c52b4bc86a5697ab45c95a2b64a35e56b717221ac956867538ad5b8464b933a9cd6fd17a5a84cadd7e5c9251334f08529877311f48e8adadc9964c34339923253224501429ad4e508c91927d16a2c29aa9d930d2855b1b)
(br 95
(k 7 9 0x78c7486a5629cb72f1099492f50e3a3fc7bca656ad3f424b2924b1d2d8ff474a09258e9fe9796e56b71154895a2649f12a50b24a1909aa942ad949250a192bc442932569434105ea9c9f428a71bcb50d309568a14cd563b1b)
(k 7 12 0x46d1511e5b92b4954356842ae4a111e238b749cb6ad8dc7495a367e92517a5cbf429d1ab72b65215a5a88f50c942a4ad37bf63b1921a7e8a75b861285091422775f284f70d56846463c05fa5ba9ca104735ca19493a083afcee1a1bc50d0486892a125aadcf723d7e36ad8eb248d81c632fd46d4e3f572142990e62dc6d6a29d6ef1))))
(br 133
(br 91
(br 99
(k 6 9 0x1231907da090d99880a064a2b50117a52c66129703a94b314364627331436664cbc478a1256a328083accc3aa661a0fa734044cc364ac9)
(br 123
(k 5 6 0x2fc56be45cc6420e325fc348c9353e47c966622728ecce1af1)
(k 7 12 0x35c2f5356bc6437932f11458083eaf6622b51907d42c06aa1f499868809013eb5d1992b246490626a80cc50d1e2455454763280a1b3f91835d932522a7c94578cc426a714e51a4c47d5894a64c645f8552da4e6ae75195930d99a2c3ea123c5234582f4fb1515a0e72564c269615b5546525048af4c98c9f49c8c992cc42c55a8ea724943ea727564c366697)))
(k 7 11 0x1ae63b2478a02b9102649eebf040bc46f2fcc9998b92f448d167bac446e4ac938899bc4809e2b917a40992bf42c1c78886bc421ad78db257a22c83c6c20e1af75f848552c92858e990f929491ac52e10c7f25c8488ac8d32c75081f50d838571bdaf1b07110d999ee4a42486cce5e9710d998869ee4a8481d6430d4cb1d92ad))
(k 7 11 0xbf3dc2e4a15f95b0917f0d16e5684be67254b81cd3252ab58e1632549c97b1e1ac9064b1c49d932f868204b138a5c5e91aa0b1c2de82f710d4b91923292d454163b25fb23063b2457cb731d931b8685c99214b193266697192c717f1b7e85f8c723e32fd7bc742644b9eeb798a1a0fa86adc53a42a0ab48696e4265e435fa97071548aa931a29f56e1f47556b1d92f9)))))))
(br 126
(br 82
(br 86
(br 125
(br 136
(k 7 10 0x69ae444cfeab1a67b9cc5593643b1c558559667f1564f9cdee13e7326da62ac8726d8e3326e44e5a0b189d866a22680cd443a264fa32bd2568a7509320c4fa5e737b897d1529818164e6598b09cd3e7925e23d3ef72c5a626d412c58f3b)
(k 6 9 0x63c4c3de260cf034fcc79dc65011825885da5420c739dbde02226bb12ad31771ba0c5c9d8c74393b254c2176d7081a1e333b4884647939906f726e956083fb4d091258489731cd38cced6329))
(br 105
(br 93
(k 5 7 0x157632cc1fc7394841b042c967418ba5414c594b87d4d9060834895d66b1)
(br 85
(k 6 9 0x94a82950da4aa3c63992425173c9464ac7c84a3a21489089a09e495638224ae378fe792562e113309fc979cdeeb3)
(k 7 12 0x4dc8b9179ba5225ca75cd0c399921cd2e4fc7cb310731d4628cb19b8731629f23c93648a32c4519631d13e58cec4458f1359c6c17c57b7a5a2228ecdc9b9931b12e09bd04dab12bbfc24b236083c9ce82c73e85e98ea313788bdd1e25291b045393d84c444bac63e11d44d8e610997b98f112c5669b)))
(br 85
(k 7 11 0x32d234dc8ba3ac90458ba8ca8a02888ff4ee829529631c4bb254f13146818c989a3c8d9234b92363a062ec7348c2258e4bb262612e5da4511247014a84aa5cc751c7c518a38d81bc774965a1de82bb3de26d70f24a8792564e2de0649d2322f133f81bc73a0a2444e1244c4cc8e827906f1ce8295639174944963b2324a8ba228ec4deeb3)
(k 7 12 0xa314680a6c51b2c4d8f71cc6ba8d965e44acdd7640c9b14628d66cb0952c63e2c566bb41c641f51f4d9274ec5cccd131fe89cb47fa3b375d88ea232747d1723a10f296bc64465116b839a8cf78ecdc2332794887255732365a5c8d847b1c5050e27a809e4613f9133dd0a18f4123c8558c6d6648c58a467f246c724e0e7236381ccfac747c8f4bc4d3640c439cc59bdc1e4f739a5d96c9))))
(br 92
(br 93
(k 7 11 0x53458b2ca6b0499a264cd136099612b3344e5a971138b86b44e12ab13b0ee3eccd6225e5ef111a1ac9b25e9722c22e5e8ba5582224232b18ba548bacc932261f67620497a3a7da7a5c2352a29e8d29ef1465628b33b4c46582588b144e2253d192c5138b832a324db04469a634d12536323299e5efb)
(br 107
(k 6 7 0x12e8b11d45bc48ea36b31332970345881a67194bb2c254b345aac99a067b8f725d961ee97559152071945c979ee81c4516fb)
(br 128
(k 7 11 0x474f18baac538939164bd2ea755c8c3c4975384d487a794f4bc8c53e3af1458f152d194f557031178c843a2c0fa873286b1f62a8ba5e46cb09f8891513f114388ad65174452a4b51748dee19c42919194e6f740c4da5c55d6da7a3232a2e5efb)
(k 7 11 0x11a22e321acb322de303091c0d1645d234652ecb0ba4392a7b845c6c53c0cf73c87ba6665c652efb0cb4591926c8cb2d6222c91a329b2467bb2d2e40d13262f755810e7b99d1653c7ba2cc3311368cc44598d611a8c99d164dac5a62ac98c6c48d6648c974595703045d3d1933b4de31d))))
(br 74
(br 128
(k 7 10 0xd75d966f10c72ce822ce2eab12759a330325a328c131cb33a91b4bd161773746dae30481ace763dc20d76d78bbec25df63c5463eca9a8251a4eab6389fa3663bed8231c3caacac93e41e82f10f13393f3b051d05e255c9d6723)
(br 140
(k 7 15 0xd31f6bd1e24193b69acc20d3622e060c758a2c60a6da6558d32c4c729ac17d9033ec51d2cf708322d1eb165d1c8888d26689a5c2836747d02222949ff4f58a0c58b4cfb228fb10258b4e9a27658a0d6649d33223131571b5187fa76451179dd34a6a6e419f61cc9f69d1d823fd172527f93b8ba0c973ed96bb)
(br 152
(k 7 11 0xe6d3166f12ac1956655c441628b1629b698c12c4c77d95747060966f70f260c0d1b7d829c6da63ec51acde29f04191646d36fb6088b3c566d710746de245459c6df64551b0e7076991311b69d35377f89b8c74bbec0ea99a0aae22bb)
(k 7 11 0x1412c4699f658846ccf4113b7dc45669111769881c45f69f094bed82d722644e2e13341559414a49493ba0c5da62372911b6b8d796c45f6bb05dc4d56698ab918bb0c17db5e521824798ed32ac34df747039b4cab8baec196bb26df655b5e821f669ac40d3339464fc5e82b328294aec9491759b5de325))))
(br 128
(br 145
(k 7 10 0x78a2c63a76fb045cc498b1ec64f6763264eab17a468c12651f1825b9ad5646cc73ddf69b0b78d8a355b2c8d98e788f75583c4fb4123655c963a40c83a2e92ab29ec6e7614e350a0ced573d08d9367331d92789f64eb3)
(k 7 13 0x2ed67191ee9384ee2ef747b2412e51d2cf78baac23a892f41123ea8daebb1598eacde222e5db2c7ba7a06b24e79a0cf62e3de3a4644da327d1179bcf65eb3648c91ee9b192a717651b5c424a98e831946d727a1fe5e7bace2e8955c6c32a7a29f2f64a3225ec946497946f18ec0c439ee4dc5997b1ba0859c6d3e2ed032ce5e2071b1ee8d9772f6b89728b0325ef79d8831164bd76d73de2efb))
(br 68
(br 140
(k 6 10 0x51b2c44d035b97665d1c308cb2ccbd488398cebd88b245191328d7646d03177137f8979471b3ec2ccce3f9462ad771340e22d70f72ee6618ea33de462ecc72ae0631c7b98e9b1ee63aac63aee271d)
(br 146
(k 6 11 0x8ba82b32ec59a82a3976ab09f123355056626d475e976d30a359976f12828ba5e54446ce68188f2ada6639774189b249884ed5381a367bcc64646ca323654bde822271b2ec8da27416488da8de31d)
(br 158
(k 7 10 0x15eb246e82282d33ee22b309bc45a69f10344c55c8d6f4722645d1108b59d06367db5c8b837c4e8250420e83117d8a0c5c8b8cf1169aec45e6a46c35e6b17a0834cc71ce273511b9aabab31fe89aee22c9)
(k 7 11 0x11f0a32adaf1b0bba09a7132b20ce5196eb332e8234cbd4f8a92f68f231ae5d8d72ec579a95235cbb9789f3dc19e06bd31cbb7d84facc4faf4bb69c445b99648c63a9c44c4996654c6def415582ae068da8de31d))))
(br 62
(br 140
(k 7 11 0x4ed624fa3a1feb164a2c608c164bec3c51628a8db2582d30b7419f61feb16993e12eb78e8b10b1165a689b059226615da6b12231308325e26b72668da8d769b1464c478ceda65d847d0444d1f1108b63817676a947ac592276b12ec5891ec911e51bc4788f15186147b4e3ab320640d1b5184cd0345bec99a5e7ba6c81a36a360851a04c9146f159833983131037fa361658225d0278a8d76d7)
(k 7 12 0x113176d7a0bec588bba08b18eb4c13647996a9a0891a1d131764dcbd8257423e82a958b2458a46176d79489b146bb8ebc4699f634d363ed961fcd31a6b34f85884badcc74d96625d972311b26d66f111b117071e24f8b29b59b4e3a146f13ec2cb4c2c5f6cb25e27d1d7890769acd7731))
(br 107
(k 6 10 0x28d1308e974949fec145c0c1066725e975e89b60bec46d46bb1768d88b5b845a0d46b32067fa2e0b3409832950481c467a102c12cd46116b354cfb4cd11475eecb)
(k 7 10 0xd3226ab182fb0c141a6c8188ba59467bb2c519964bca359aec91a3e7d84590e22cd397b054e21c8b12f8da45661668b166873dd9634c69a1c7d93b69cbc93bdc938c22f4e654c4d1ec91561ee51b4c988c947c4d366592311ed3176699e28189b2ba54a2e46a30836593618e8b26e46f7069b1e764d97655c4d671d))))))))
(br 74
(br 127
(br 105
(k 7 11 0x8d8994daf425d22c12ac22f352f522b9156bb060ca51a4a45dc5d7a4c88d26682ad2521547d08b33ae6720cf3926ebb9888fa468b2644588741c29a5d365dcceaa23e8bce48bcd48aa368fcf5e250d550ab2ee2e1f62a15a33a46473d1065dcc68222f29176568f62ecc733d0632b1)
(br 93
(k 7 11 0x2f433ac440e5246d1326c690b181a26519f6828d0fa898ad4351396a5c6891913268c7e0645c518b1418b145c5666132a922ea320e8b9311173d6ba3636f115534889d04ea44df2505311464db04d14684dcc50d1f53225c7b0f155531436668b11633a0d62bf11f6891645ca0cb6261af410e6639aed145e36ab)
(br 101
(k 6 10 0x2e4504d146ab42b636236061d440d1b889a445e36f923546bf2061af1b15a6ba8e2e46d0368aac8d91617e55d0451da245c649ea3245bc606b1)
(k 7 10 0x35cf1029cf74356afc918bd8c90713246e2246df27b5f8519235058e8d146bf12d56888cb4f63e4834cd46974dc4c2b4838c9e25f8c115a6bc6c41982789ed462e4266824e51abf17e2fc838c88da3f3d465e2b145c0c568c7a0850d8e53588588ad28e82c7898b92c48ba825194163ab4d78d8789ec5697268a345681a686ad63d044195a5c8a748ac606ab))))
(br 107
(k 7 12 0x88b2c5dc4c8b9350b34cd05290b34c9a2167173465a098cd532bb2ce83118d88b9a311132204264812acd5a23dd674189aac40e2227a4cca5113e5664cc5c9a31740c94a6a4d51a4a535444d155c6d76f12662b6062ecbd15392ab4b98d88b2ec2f6a6f715a4dccc56c0e1a2ac2e55673049af4993291a2c73555aee2e13656b048192ebd12e4992f5593eb9055e6b2f55aee22fb)
(br 92
(br 136
(k 7 11 0x58c0c89aec91b2c175261634308b58c8d960d258aee262ec5db44439628b81afc25b1b48d138b881a269722c96aeda2ab196175762ec8189191923a7ac5162ccbb8bbc45d8cb24d5a40c8d91981a448187959c044ec8a21d7aad3d8ad2ec24cbbaa91459a04559765d1664baf65e22e7340cbb05e9e4e6f724681a5d3e1eeab25cbf2065985dd5627191558c8bba7bc562fb)
(br 148
(k 7 9 0x24646b10bf8d8b391891ac5a74f065a36460b146aee32162cb162bb5f939162ad2eda7332365991912f4f2468cc9d9646d335d9432cc569662cd774f69c5c53c9b40962162ad0bb4096260d3e1a2a260d1c52e8f3b13e568815dd3e321ee9f08b46aee62fb)
(k 7 9 0xd11f6459a7010fb808fb4fa045686722e2a32cab232fb22d22166464599bd16672b5a6b11a6598ad4d9a22cc2b52e63a6df6bd0809eda65593e1f669c044fbc51a1a65dbc45da340ced3469232ec9d93b5db4e334d116698b3276a7aec53d76244bbb0b4de3355880e63fd65e2b320249878a027b59b4d7b17)))
(br 137
(br 124
(k 6 10 0x2ec8683da44b38d868cc4989668dd0486a37554d92728c50522f75591b4348d956915dafc157553a8bd304b30fa4dac5062c4a72751b2ad224949945d76d3)
(br 136
(k 7 12 0x3daccbb1ee4d98e5dac43d8b123e86ab53645c7d4b5769721a1ecb32b6362445190d4b91b2750d7b9d53634459c5d1b2ab0d5dafc2b53a868b141a960caad20cb38183dab40e70d3daccb17b8318f6b307332873539eead8d8b1162b3132408ea25a8dab4d29b6390d46c58a0c975dbec638992c55a0f6972823d9ccea22e53cbd412c522ab)
(k 7 11 0xfb232bb1022ec20576b1a2d045d9562ac2ed0255c65620bb1eeb32d1664091f414657a9109b4c834d5a999789b468ad14659a042cdf611aad4db1c31d3256922aba08489ac63bec6392e51a0e28d1a41c639a699978b3166812627db1e829b5e89118eb30d6d31ee4349d4b89d69a6c2869169aad6323)))
(br 77
(br 152
(k 7 11 0x4cc99bec2c62ad32367b93524d4769a7c46ea624e661324b24da6bb05fb2c2c4bd2ee4ad3838ab146699bc5f9a69f2ee36f90b12644049951afe362ec63acc2ecc78fa37637dc448d9ee638cb28cea202c146855aa47ba3669956bf2024fb04a08eab34c829ce71b31cd307597883237010c78d9d68246a8d7a32c86a0e8b1829725e83bdc305231b34d6323)
(k 6 9 0x222cb037acde2099599ccc75582ce4a86be42ec754beaa80c457f1b0d62fcc12c4fa1628327c88ab501868750debd2c45694180a656723))
(k 7 10 0x7b0f63e60e1d4f90acb45f2bd78c6c5883da04bd2c5e208bbc4f71b5facc40a224b888a6b1b1957ebb0bb6891994917888494cef11e2bf58b2c94880a3317166a7888bb262bf2b4d17c8819ee8dd045fbc49294e8bc6562ab))))))
(br 66
(br 92
(br 88
(k 7 10 0x4c6728d2cccb08ba191b48e2eab091558ad245961168d26689d5576bf08893b94a6aab56889d548d5dbec4d44d52ead3c965237351164e54f230977d9162454f110da5ec76aa1fe8ea2c16e76a724455ab41fe972988b358eebb46b4c3fe4648d6629da6658bf1960968b699674f8e855acc8e8a79ab4d22f1)
(br 70
(k 7 12 0x12326c7ba46fb0978bb4c245a63457e47d1b78880afcfb17648a02d31f669bc62e4c4ad25e5f8d389ce4a58cb93855a9e064fc53c0d16276a769c0647351a6918539167bc8c41d4f53a267bb4c40cd3538aa96516bf9888d91b4fd17231a6f71164dd315b88b8188d833d3ec6ae95d53e7e8b91afe0226de31d23a196bf3ed5a2fd763dcd33ec35aed02206bf1ef2334c9797e7bbed2329)
(br 94
(k 6 11 0x8d936bf1a22371d5f966f112315b29a992934815a6bc4e6a98c45293d894a22ad404d703c5270325cf788d565efb0899ec8f24d5a3c432c2497bed36d3)
(k 7 14 0x2fcfb13a4754ed30f2ab0d38b92f7dbc4689ae34c569aefb1f6d13c89b2ac2ac8b81976bf12f53b4c7b93189822cd39f9ae8724cab97beeaa206d7788cb246ab12380845c4531406aabf2628091122298c4c98a2280afc99bdeaad3156699030b2d345caaa63335fbc63a69091c5c97c25561e43c868d565f11177297d8bb1095593653c44979533ccd5a681))))
(br 86
(br 100
(k 7 11 0x932ac49a6e265f9847f8693e6264a4f98491b1eecb26c498fb4dc4c2ae3ad70fb7b89f8d8f769c26a27111b2ccd31a69b3e8d38b8b30aac9ce67bc4c9aa5e9ea264bd3744deed38488726c1c50e13e79699ef0909b8db5df71109b2fcf78e8fb46cd384c044f91e23c506364eb2d0e32dfeb1)
(br 125
(k 6 9 0x123246b12a24889158cd431e47411398f8f731e4628a58a1c58a466a15686c0cd312653c6e5f11162344bd4d44d6375588c240937bcbc97aee22d7)
(br 105
(k 7 12 0x3dc0fa538a7498de738dafcb10fa49a224cc7d7ba6c22e915e8639a48d11e63af6822ac919f562162a71231788c4c3a91a404915e90d4d5624f44ed354de375588c245e91108b41898a0b1d462227b0ea46aed7e1ecab47c11e8284d5455c34519f562ff)
(br 95
(k 7 12 0x46cab1565d86f26627606871627d65839926cb2cc1ed461448d1952655966918dc745e88d956918e8bb2ad622cc5b88949c6caba087b14e24cb3a0c6cbb2ae23130b15d855c46260b35b88d49c7529163350594d6ab118dc243d91b1178dd0d0d5591d4a50920628c2ca4c878dd0481ac5962ab1b42576ff)
(k 6 9 0x16e4963a5ea6ccb113518d14d91d11751bfd968d1467b8ff588445af172227c963098d9292271147448ac64623cb335c31dfe849aea3127a19feb111e6b8d723663be4b159c4e82ab)))))
(br 104
(k 6 10 0x89a6d1ab714625d36bd0cb7fac43fc81b5d6e40d7af123626b1b137230bb27e371193888c6e121ed1b08388a6cbb898cb1170309758aedfebf222153115d835e36425ee9f5e962fb)
(br 128
(k 7 12 0x17e0a35bc6dae1665fc9e47411416b897b5df65fc441418d89b91bdd5616f2f788b712f5bc0c0a7194d24ca6e3655c8d7f1d08b32d7e2fd662361671b5fc75362dcab2ce120738d91d46deeab20622f3d3dc4ccbe36b36bb24819a61a659afe363c44763678afd222fc45d66d33ee1225ec9222bf34cfb1f61f72f26246a8c8e87398afe36494bf6991d7bc8d3626d0325e7bbedaebd)
(br 134
(k 7 11 0x26c78adc7d8f989936b309f949e2107133fc9f88afc1329b5582ee27117d85daab115f9e2a91f621d663ed7e3c498891cc64a84b4ca3976899eefb12341884912d34fafd36bd156698d34385dc4c4f94ed31113feaabf3c4fab123609f4be22bd7d9032cde2d7)
(br 68
(k 7 10 0xf11e31d4442cde2f90bfa09257885f9f7318891b1258d8d789d048dbc5f2a912f44df64bc59c4da63fc7da3669a6d7e0a0a462684bec4db4c47536bf92af4898ab7f9ae2dc7da2eb3089bddf6226f734e2eab4889b027cb38da44f18eafc5053611d8d9a6b323645da6ab48c4e4ac9)
(br 62
(k 7 14 0x2822a5e2991e2f90b7226b311b8eafd22236236a93584fc6ca95fa468227ab32fde2c9282849413e5a62757e23665c75e23e48ea26a964ac44a5664fa222ccbf8e8f17c859bc426e467f97644c2463665adcff19626c24683631376f5a637233c63a26622bf548a90c753b4c5493a176a97fafd6331)
(k 6 9 0x23a3c5f2b32fc246bf8e9f2a91366b8871269b69824e3b1b3ec9189348e3a9b5faf46997eb1089aa53626d132128ea1d6644c5585ed46371d4257e34d62c9))))))))
(br 86
(br 58
(br 107
(k 6 10 0x5dc748193344d763e51165a5c51852535a0a22a38d868aee26ab15621cf765a062cc50438c252eab89b24505355d85dc4c25ca996bdc7b92e5dcbe22fb)
(br 127
(br 88
(k 6 9 0x266971364fd0346e32a3146cb04bced378caec8c923426aa4261a23da24daac2ad3220c869ed2e28cfa12f1f4343b9f536d3)
(k 7 13 0x4454123c6891eab32c68a6c65a1c4b8c712d1e4c2444fa68a5d365d941177173455622f1109b2669764d05a7131a69a9f22ec84cd432e5af9608ab22f1922ed388826d2e699648f0c120e323052e246c7699f682a30ab30425ca334e2f61a183d97733266aa44cd340e1a28c8d91108b41699ec8194151b2c4b53788aecfabf))
(br 132
(k 7 11 0x2c44b893a5d0e588ab12e24f5549b25ee13a39c749712ec999b2c2c4519cd562c459a1c7364c6c6095588a320e61cd0d4ba6d92222f7111599cd5713097648e6435019a8f70fab18e93747c4ee3e3dc96a6a7389d5622d3039af65a1e5a247d2daaa6afb)
(br 137
(br 77
(k 7 10 0x12d0b74b9767bc649a96223cb3a0b4c50592f92a221ad3588ab0b22085992ac2c7a08f70fba0b1da3230b75991e25cd33e863b4d32465a22372f10e20cb43b90e5bd0d4b9397b92d63d55350612087b41d15f711)
(k 7 10 0x2fc5191b599bcd10b3638a28f6972cc7ba369388bec5f99213abf3256623a88c6458c8c3d9118dafd4618e8dc741ed2ec928a576aa86c45a628a8d98f4121a09769c351baa89325e8b117d8a2d045f9a71d0d1a287da9f2d86c45767d))
(k 7 13 0x2822c5931b1a22c468aae37111668685891b51d04fb2320607359afe3628c971a29d658f70a33de33331671b0b33c96221c9731d462f5ef2309731d4623741030977372ba0e4bd5491c65620b392c8d337bb4d371d)))))
(br 138
(br 70
(br 124
(k 4 5 0x7fc6d130aabfe362ae26bf)
(k 7 13 0x1355c8d32fe3b012522e66ac1136b12262acbb28dae8e82e5f669ca51d37913172d33ee6a1a663a6d271414d9f655c4c65c76461571323a94887a0c0c558a365c8c9aa521f44d96682d37fd9c3d87b819365587fc644a51d5064e8191d99afc47547236585fb2cab8d85f962b91822ad6216682ff6997c5da462931d35c58a82ff819012c443887a0962ff292526ab1d35e362c443d0626b7))
(br 94
(k 5 8 0x3fc52e064d976970a32ce36bf0995d88f24d72226994db4c6b841b1e26fb)
(k 7 11 0xf2ab3ecd3196137505a279559a71d079146918d8918981f5231b0fb135fbe42ad7e246ab34c8d956bf8e8ab34c5d9a6bf7f8f93448d966559a63eda34189a647d84dc8eca9a9a60915f89155b2c4897f1b13665859a4557239384b9a69b17248aac55be626176972fc9b8553889136aac1f5364cb4dfe34ca0b442ed7e246d15055669d563ab1)))
(br 146
(br 50
(k 7 10 0x7d9a66bca46ba27410fb4384bea2a0c8d361ee43bedaebd0c7a089b23d824257e3050ec9055a4464b5d9649cf7182c90b384afe361cc23655a4566bf055b04e6c989be4648bb2069d46d56698b326d1b32d0e25cd32360cb48d22d134aad46246ab1569db4dee21c8d996910ab48d0c48976245967d0e22ecab48acd7f1d)
(br 42
(k 7 14 0x28da2ab34cbf1ae17663d45418988197663d44d1504f75591369889a1335166559771d5fa6413ab32ed7e07f9aa4556055d05233569ac4122f724e8ea8e3635e26143122b393c6c8687124567135fbe42644db04bf18e87398cb3ed03132bf07d4dac4fe2fc872c53ac9)
(k 7 12 0x5f9931b1412cc50522ab32636f9282123234d5415888698f235e87d64846cfabf1413eb25f3130b1648ab2fc25ce2c97cc247c844cf749af5f655992d7113197234b91b1ae48a8c245666bbdd5626459a6c9128c266469d956f769887103559558d9969111b48acc5d9967d5f83eafd931d)))
(br 154
(br 50
(br 70
(k 6 9 0x24491b0471182c91567d8c14d9ae48bdc1c6123057232cbb176593ed22bf2824cd821c61248d366b865b448d9a2f948a8c48d463459625df687)
(k 7 12 0x8fb2c7b8848a7426aa68a46361a29189aac15691898a715548c2636bf025df6873caf44989d6b87da4c04139c25f69d4387f1f689a7434cb3436121ec87aca02794db242fc104e713aa9a280868c4cff17668b5eb2524d11a7018e955545491665d9f6711f701848bb1565d9f6bf08dafcd31f669d3d231ceaa40cf72065da36bf23ad3a4acd2299))
(br 42
(br 125
(k 6 11 0x2fc40e76b108da5f113997709048bdcd39c84e98e878182253ac90fe699ee639a299234e62648d1173f8913bac5771314b8da061c4910e7117b976d7)
(br 105
(k 6 9 0x5049904cd562260a0309176176bd1565dac4be1e41ed6653ac6769123e166264451311b099e9118686496246c4ec280a6c4051a10929eaa911175da3562b9)
(k 7 11 0x474ff8da8c31d469b0fe818ff51b2c44e1244da21cd2340cf7071aaa8268c4d3216189d04918d7518d789b451a0b348c6c4f966a1a0689d0445cff2358aac5591b4063a2c2b313a55d550d898aaa1b130871ceab1b84855997030ab46ccb469097ca8c86aedfe2accb2ed72bf2aa157558999614163acc27612cb4392323e2132f86c6c073aa9c56163c4d3644c55bddaec9)))
(br 72
(k 7 9 0x1c5564f21c55bdcaa9137d87159afc6591b44d5616621273aac6c2ac39c6eab135fbe47b90e3e5461965d964fb5fa3446e5284a8217eff2ac8b9238d9f68db08fb4242ecd35c86d55c4c378fe2ecd33bc6eaab1)
(k 7 12 0x3ece67bc45176ba2444c4b9eed7649c4435134d88da26d11a2519631f18258c35fe504c12268db45ae8d1465f94912f5528cf74d868a82ab1eec96b865afd0f1d0bf38889aacbf1766b90e39bec3ecb339b4d3234c7da1d6217e731b44b9362267b13ce6716485197f1b0ab6bc4c44d1b39b4cfb46c240d358982970c15f9cd1ab9))))
(br 50
(br 170
(br 142
(k 7 11 0x998d3192669dc24f9156348d32fd321a68d91b2ae06a74248dccce3510ab918ab979133dcd39d87bcec499134d8a30fab35fc6c5fb2e9e46e13110ab1525ec8d460aba8c0d3f46c39ccc27e9b2ad8f238988dd2428e3624596595fd0432d0e206bb26ecb46c8193731cd78daac65c8d46d1)
(k 7 16 0x22719232bd13f89d0469a32232c164891a9268a34c9a0bfc3466e938f649e8221aab34c4db24d13ec68a665e25d4117e559a6a70479267f10386a74972a6261fc972a5aefb1f6d112f6b88198e54cbe265064ec90369531b434c789a66ca09dbee272d49c89d047d9ae5c8994dcbd7b1106497f098d84cce6c92fe26f9))
(br 94
(k 5 9 0x699f69b0b35f9a67da4c34c6bbed1e10efb4b9e4a087b9fe91a6cbb28d822ec91a8da28d)
(k 7 11 0x2a4d11064512334eba548ff44e1a6889d25cbf13a871a24b90d4e95263c4df765152114a98085d9969722624546ab68c748ba46576261771354891a1e32808d721c7d9af1368843a769130451aa6521fe9d91f5bd2454c045d91f5590e2eccb48d46d18ea348c91d8091da489326c60a748a2229b1264d87dc453b651828d8689b2fd52c9)))
(k 7 10 0x47cfb17e69ac4498fe3e93ac927a4a57216317b0a028d14e2ac831065db4e2e5952f44cd77d89f404b2b0429cfbb289b978d74fc45930d15641889946ab8e88f58923226918ab2edff4120689956156c70c72fa8e471d46b444d8bf3ed0e2fcd33ed2634ca31a6445f68f3c86b98448d464d976b11466989b7d8ff5db0448d465d9f6d146841c6459afc8488f37b4c2eea2126f79dbed22bd))))))
(br 94
(br 92
(k 6 9 0x6b2346ba3b193c453afc4884ce5b1d4b93116e915fa6c24562b313e26d2212f4b9117bb5cca40cc70976b9966a244c725e2afb12e1357da453a275094049c9e29aa4536d3)
(br 104
(k 7 11 0x29c9d091bdd1a5f84e9ec465feb74ba6c1369104dc8d0681091cc47b418bf4da76260f12363a9b16e78849e3b5505b9ce629b24a6b5fa4636a322e8991311a48a8c46d36b18c8a378aec4f8974d976fb)
(br 77
(br 146
(k 7 11 0x464c90c94a459c757f1b12e07148a3ab34357e236a9275413048dc75931309d244bb46c51d130914737993137c88dc04a38de49992718eb4c648f76bbec2096234886a8ca0b1d0634ca2b1d922752225ec70731fd7f1b1224c93a32b4e6227419532d3043dbda664c6e3b23)
(br 128
(k 6 9 0x97add46f1324988752ce3abf051c6e3ad31ee4be62fb040934655194e3c4c74345991b34e3b151953231df723)
(k 7 10 0x89a5cbf3ec3ed063edae5d9947d8d32fccb3514e7d9655544b9a70928a91becea28d2329c91bee2a3ed091ae2ed1d518bb246c911e59c7626474d77bd1444d4e7dd54cb192263264613b968c725d9313538a344c4e5463252e0eaa330b4c969a63c4972628d518d358aee66464b146d131925db4e122ec6bc548d931899555165f1148df70d)))
(k 7 11 0x21c3c61a11b1b808ff0ca8ec4d1b8ca8c64a12fb0918d91b3fc46e4a0ea38c6e029151852d1b84a7c40522a3698911a7097dafc4c8bb4487f1e269a8d0e32446d92bf24a7dc6478919698438e71b3c57f010bf3248f0fb5fa764a8948acc8984ba9e32122c95997627c88a5c44e062a5ee93046ccb2f47aedf6d7))))
(br 78
(br 146
(br 142
(k 7 12 0xb72c4d31a678962b30c9898b169a6c1a2a326c3eacca222c68a8c98a6c4d922b3329130e2bf2c5a62c5922dcb116649936bf78c6c598d3136b30918dafce226c7897e599929144881849eaa78a449b8dafcb168aac519ee10348992789f44db457e17e4db4562cb)
(k 7 11 0x44c34e272308726c9128849d7e913289b788fb3c5af352121f681c64f16bca448859859994e6915f855a45e213655a0c2ccca918990746c26d06195231369be43eccb848d30f948aac55afc9a96e0fb4b7ca6e2605b996068744daec9))
(br 58
(br 104
(k 6 9 0x19612365c7536bf1f6206873fd962331348cfb4dac45f846d139a91b2ab038eafd22246972fcc717ecb4d9aeab)
(k 7 12 0xf10a9889f229e7d953112368188b26ccb136a999c76aabf0b323abf0ff204a94dac6aa2cca915654b244d99610345a44a959c74ca226b31164d9f626d52bf16640c99a6d7f1d04ba6d6e3ed7ec90ff45889ce555475661f6f12a536b13ec64589fe088bee267d598fb20655996ff5f807b88cb6262c6467d1e27c9921c4649e27d58ccd090f74bcb123c25ca9899ee22fb4d889a0678adc7cacdaf0d))
(br 154
(br 92
(k 6 10 0x1f68ea4c489ec46c5fc0df69f1220657891d5fa2e0645cd12061ce2e0e71b68afd964bc1cd034888b33afd137d85f8f69169a344b88da4e81b2d7e1173345de211778a06917d9a6b1)
(k 7 13 0x738dafcd33c5f2911229f17e78c74789f6d712744d7e4f878be52244d923248dbc5af3d09f182c9848a71f665afd0e11ac12fcb1088a9cfb8985984b25362acfb0f959bc4559e240d82c96bc3427c51a269135d5624e8d3e49f24e4d95539c74235371323a49c329f27327e3611a7ca4626ab11711b39c751acb3ed7e32cfb26d62d1))
(k 7 11 0x5888dafcd37ccc43254e559661f5631913e13ed37c8c11235b89b889828964c3427e2234d62b913e2fe3a2adf227d62d10d37c91944444d7e698ab68be5223e5ae464519965597ed18e88e953191fe3ed363ed094cc55c9d830d6485b9234bd83190d14192711353c65931116e5989b5f8a94243c56f338c8cb35c8d0b21533146ccd095c8cb2ac28e362069155996bf68c76aa65))))
(br 92
(br 154
(br 88
(k 6 9 0x539e25f99629da667156659a61163db4ccb3b86986781a2d7e32cd34da440a73340d16849a634d093ec38a2cd1559133c4fb34d36bb)
(br 85
(k 7 12 0x2969740c3cb4c1c54e3588494e7d974ca424fb4d8fb12f230e71b44da20b78d9cd030738da4681a2d7e9101cda32393845bc48b9ce3629cfb81a7c4b916d70d38b9f6688fb3453b359093ec9db46263ec89a36d122d7ebb)
(k 7 11 0x299a221c675fa2c4b891454d10cebf45bec345e27d868a06f13ecd646c33a2d7ebb1a24550e09768c8e7a0dabb22e8d8979192381a2d7ecb1e21ae461233d21c43c048e8809e48791bc448ce247602bf4585fa2df63c5012769169a9c49c979188ac8c974389721b3346d7e2465fa2c9731df60975ba462640460a45a63ec60b4d1318244cfb38afd769b)))
(br 138
(k 7 12 0x116ff45c11723659035ba4453da61373320699a2dfebb1a640c5496e2a516cb0bf196b121d3945bed2240ccb10e5fbed3e182bf1a6b109b1a699bfd6226c379274f3fd7e8b5d82a517032ac22d0efb6bca432d1b0debb2668da068b5f85fa2da61372334c2de3691afe0232d2f789631d)
(k 7 10 0x2acd38ba44bb0a734e7a2c45da0629e4669cf5032920629da626ca97d8bf5d8fb236425eeab6b9233c45c48a2fd53010bf5d9962fd56d1246339965b89b10348a9c7b8ab2ed7ea998865bdc53a12bf8088711b40d56405962ad76bf68d563a65)))
(br 104
(br 154
(k 7 11 0x22c93a8d56bf23a7f8730738ea8c1cd46d78d8638e64baae26b709b1aea3146738d8b195432cb46b9371b89aec918bf5d91706548c6c5fc4c89c8d4624f1717606515ce6bf48c6c4d92748c8c3fd7605bafcca7348d231355b047d88312f1d2367daed36b1)
(br 58
(k 7 10 0xbb4cadc5da4608b65976bf7f8b732c89aec8d9fe20699bfd76116ff65afe3aa90d7978b73056589891c9c9ca6313127819318dbfc1cd6e7f9371d5faac439234d8cb1195da6c659767d1335dd55feb1)
(k 7 10 0xab28c20d3723156ff47455be423b23519564d89b5dac48b85ba44bb898bb28dae32d13176bf7f88da266ba8c489aeab2264251335d4646eaabb7c88da8c5f98eab17ebb0bb8988cadd2311b5ba445bb5d4646cab3fc559963fd77375faa63a65)))
(br 88
(k 7 9 0xcb2128e8bb8aa6c1ff152c8972468b1168312ec92327d8ff69aec9a965370d0d3538d3324bb4d89b13b4daee3241c3fe469b1767fafc2ec789fea34dc6417645bfd7e1fe91a8c919fe8b4dc34ea4a53944c9189b69bfc7da3a40c8b15245aecd37fcc42ed234da262468da8c89a6cbb7fc662a7d)
(br 96
(k 7 12 0x9b13584afc5d81f5225d9191764bc3593134dadc4d50d34d1326b1b8488b244bb7f848976ff6591321b23091bfc654a632911195b9f2bb4053644c409fe4ce53196ba8c7f9131f689c245dbfd7e1a69f0fb7ba0c7dc0536ab)
(br 100
(k 6 9 0x3fe068b0ff65aa41cc91202a95f8bf4daec26c5fa446b94e2ec8b4d89b48996322269b3c61a35cbb0ca6bc0e02b7)
(k 7 10 0x2021198d99522a331c5183e91d44a8e36236a322e0611d80a326511ba2a2446cfb97a2646c46d6f19519f576d71fe24d036b87f9f5467bb2c5d9965591b32cbb2ac2ae4701328236733e8bb2accb3120691c063a4b5634348ec6c4c63a7caecab8983ec6491113a39762068b23b1b8acc5febf))))))))))))
(br 134
(br 90
(br 107
(br 136
(br 129
(k 7 10 0x24b3f166485173b0972657625c9fa65962651b12e57d333b4584ccd52351c7422d199d94f91c2c2af1b5993b459469f15723e6223eb23e8fb0417da547d5d89502d9967e8f6591b2363ec64304ca53c8d46b1)
(br 81
(k 6 8 0x7526e992b2f127c3c4ca0cb373eac4196e615a34cdf071d44c195962648127c850ca53ac64e474b129e3723)
(k 7 11 0x44cb113b58a164fbdc41a2c4bc9791f134b9139390b13b4b91d47c4dee09f264f2898a6aae994a9ce36ab1ee858b1079254e6ab21697b1847d3d484d29791b2c4bccb44e4e0859bc2dee29c5e8bd8587322cd2951562d95a9f037ddd162f55739a6636b3156858fb2430b418752548d92d85a65664bc4ccb626bb)))
(br 142
(br 101
(k 6 11 0x99bdc99a46b107526546324997ba5e2375158994404abbc51a09728cd24e592f113a51ac4fa214589e240d2380a64cb3d0d24688d548a33dce227432a3c21d464cd03479c56319043b2443a6642ad)
(k 7 9 0x90adc56acc89a4e7baac4bd3256889aac46aa4b11e2995baec7891a3c5321f5622ee06898ab91a8c59956132b31622c66a2256ea39b8bb0874cacc59aac4f455a266a5ba8de2264ab0ea4c962234ada9eb153a8e471b))
(br 100
(k 6 9 0x81b044c885a5f336085bc2e068b24615b23939ee0954c95a738daac8d91b8584c5098d9cc8b9792f2172156acc8d8952c66640c7f2669791847c6d0311ef72427ba5e160b19fc0dfecb)
(br 94
(k 5 8 0x91a06c110b12339c6d32b3044d032f2c51e5b87dc5c98c2c4bcbd32bb)
(br 88
(k 6 9 0x8f246c11ee8daac46d1e254834c854a3d6ebb22619432cde367f8ab2b221d4f1b91a8c274838187ba0d3340d1e55881a3c99106955d9193fc4c559263193894d3e95932c8d46cb)
(k 7 12 0x4ccf13ec46d03acc2c99a3e4ce42ff12a56881d6493a0731279037fc8c6096e658cb2372351865a54ae28d3e32caca8c32d1b51a6e3c513559f7179791311e65982952b28cbde161965dbfc91a7c8da6649d3191cbc9985dd66368192d7bc2d322068b113939ee0ad4a9ce36ab2262b52abb27a2e4712b50e7b8772b52acb23620699aeccb7f89faaccb22b1b91a8d1b35))))))
(br 92
(br 136
(k 7 11 0xd328a9a91e65c044a92eab9a6bb11e4b831a55770b15685a0646c45c0d4e9f1a60f749a1445a366999c4b926cb8e83dd2e25a974aaac7ba366991b1ee8db2c46d0efbbb8cb2f31b8ea4d5a40d1f4f9a44299622cb34e9131969d25e899eeab1561eeab97b4d1e32c65a36ad156479212fd133dd5a23693afcf765c741a64f568cb2b66a55c7d93c2b5557bb4d0b2f4991b40d3e75)
(br 142
(k 7 11 0x2fca72346996655844a7a5f9a54f230bf3c51a2469b94f213c4d29307769878dccd33aa3c9192623d6622c9323da624d770712740c53c6c49bdd562357617655a343dd5646a3c3de020c2752b63b9a6429369ab42b50e22c8f0ad46666937b8918f14ea2c459337b976935f843a74971ee486aa3c5219fa4cd24f487202bf202465e2393fd1acb)
(k 6 7 0x10b216bb2329ea7c7f8bb4065e12abb1769785b2c24e81aad3ec110a989e22acbb34d5a2ec5fc04ad6589f13e44d5aab20225d5acb0404f2ab56b4d828d)))
(br 127
(br 101
(k 7 10 0x1193ed431628ec8c234b14188ecf4b1a191d2c646564bf0c14a97e8d2b29e97f4339c9c968b14764e4648725a8ec1e1623a871628ec9e46a323a28d6212d4aa644852a5fa34f90a8cdd2a51c2c58e6efb39aec21e4e49d314859251c444c927264ac51d43cfc88a3b278c92707d45adc56a3a648c9b0a1e4703)
(br 93
(k 6 9 0x22699a34f944485c1c51afc9b91d2435946921475094c9f22172d34e22ad10b474b15196e2670b266b18384a9470b1034aac6227d)
(k 7 11 0x888b13048c90b3ac442fd6f1d058a9d822c56ec945c0c10e2c4d3114b88d3e5114985f96264b0516fb1824855a5b858b064e2545ba864451d34ab606ab1628e91340d5620c20d2e102468d28383a549ca660b78ecccd2bf1392349f9a63a454accb5f21a44b9527588ab616a30fb56911116c10fb49ab57e115a1a666721d4612a46893234698eab556d3)))
(br 132
(br 124
(k 7 9 0xbf24ea344c5190a60b4c5688132582fb0934285fced2ecb13728e3656d3b1928a90b1b6984ba2b3346d964cc8f4bccb46df6870bf4f976649471f6bb3248228cb32fc64976cb408a31f6bf0ab64c4d8273)
(br 142
(k 7 11 0x4952f0c9938871a52e324e6324b11cd762c44ba4e871ce66cb047cee4a83b4c2de7613b5b996b18c897ab507698b72b43893a4cb2d930307928e02508cb28c9baecd3588599461c5a727192214389428f69c0d0e1a62dc44a4c5991299132acab4719b8ad64c844c937ac889265265b84ccf4564f2ad64c04e71b)
(k 6 9 0x2ec535195dac46999632d76c905fc6c1c5764cd134ccbc56a366a34d1b2ed7a46ccb2366b11b4cd962b5a72f44d9273)))
(br 137
(br 62
(k 7 11 0xbb13951976b116e588d360b242de062470b5193b699760b13254ed38dc7446d46272a321464b05a64cc53c6df6f90a310b51accea1266909328ebe23da675568ad11b3dd1eb334d9240c7c962fb13b4c52d7bc2d061d50b2c57628c57e77030a7599471b2ec53b4e3b11)
(k 7 9 0x23b1156cec2fe3b1b2768587cab51d0992b6bec98dacc8e8ad85a8c46df2888ea0b181c45064bcb323d923248dbe48190b7b8f98dc455afb2221833b12f44c46724ed1b15246c999ef3b7ca3d9228c46d4e7104b8da863ad3))
(br 101
(k 7 11 0x4ccf717e38942f1117031e224e99a06bf28d62465436d0ad998c9276064ec93c0d337b8649633d132519c4a126681ab67e4f08b78859d8c4e9cc789934348e4e20c8b15d9bc2dee2b2a897e264a39ebc6362844e9a45193ab113a4591e3c67e9913ac98184f4bfb4bc49ec8449a7a9197f514666665)
(br 105
(k 6 8 0x50a3c24d23838651c4b3285468b17e47cec518649951e09664a9ce228c8514642be418d0a51ac5431b)
(k 7 13 0x2772728c7892f99a2c1e2633297a5695f27a8395b23538429a4f11461a50a1bd336d09ba46734c946bd246a759c6c8390714299025cfd7e50adc9fab48f25e8391eb39d856d7c214ad53c8c5eafc91a8c788ad64a46b38d8a3264a109f91a9c328655b932bf32517030990cab75f91941c652b54640d1b2373741c1533788bdd670b))))))))
(br 74
(br 92
(br 136
(br 125
(k 7 12 0x6f2acc11667b08b4b8973dd565326c368691ec731d556126f71623ac6cdead2067b8f78dafc4e4a93792e1ee5d9d57e136690891ed2e5d916ab2163d8ea1ecad349bcdb2d16631e367b843afcbba469da5e07191ae4f87ba374d56827bdc9726b032ed021367b98e7312d85a5ebb25e51cd731cf7033a97a790819ecea29ea3c0d3e32d761263da25aef1)
(k 6 8 0xb30f15faec5f8ab2fe022ac25e06f16b86f2acbf3a881c6440e9ef158a2c658f7226bb5f9231ef191672d559e317))
(br 88
(k 7 10 0xf14642adae3ecd32fd7685022cf13da85663fd176988b11b193c4bf1fe8bb4d77071ae136bf4e8fe2fcf11ff39459193c4fb22e7d916bf5db2c26da634c5d8ab2eda7198b86f17e7f31c970fe3aaec3fb4c3fa341a65d94e9e40cd39dc65f6ad)
(k 7 10 0x17e4e4fb78b2c2ecd340df6ad1399993334c99aee2ec11518b85d9394bc5c8cbed960bf5dc5d82810bb1165db2d4232cbb26c9f1967d9a64f976a1608d31a6bb24e7b8f77d8d70d74b9773b99b2c3ed3ec140ca434c4dbc50a0d38bbc60e12d7dc055abd)))
(br 107
(br 100
(k 7 11 0x113116b31630309722d568f08da2d5642c4dc6c237590df4f85a2d66992667ba068d855a5d6226491a068da9c3f92f2507f4989b54bee423ec599364b9a48b94e2a5f74588ab43ec1f4e71b4db0446c7dbdc975586707d7d9fd6222c4cd033c5176113345cf566276a2ccc39c5c991ee81bed5acb)
(br 120
(k 6 9 0x2ac45994d3113e44bdf688aec48e4a48c19c7b599770388826cdeb32ecab8d91b3ec93c0c99be43387d3fc8d96b1)
(br 125
(k 7 11 0x90a167ca644caac8d04fc44f746d0a4b976bd0ab26dee0828f4b820cfd1b5d8f746d1a2067bc447b976cb10a548fe5dc6ccab112e5d84592e9b5384dcc51709b7b976469f562c108dd65626089312f4cce6976588d17a15e23452220f299909620f3111134cc84b120d6576ad)
(k 6 9 0x10b028c7388aa5322c44f8bc6c44c60ccd7642d3365845a64ad2231b061569134caec51a4a4cb2d572d146182a36584695acb4b8971331b28d5723))))
(br 127
(br 101
(k 6 8 0x206bf2ec40e325fac481b2439916518bf3260632493a6ebf5da646494612641cb5771702c6ad9b9cd76fb)
(br 131
(k 5 9 0x1330bf99a8c136c907d11a9b9499222c9b58afe66bb12345a2e324b122c9c95a64a6c4daee66d3)
(br 96
(k 6 10 0xb117e27699a86bf64c0c0534bb2666193337d84cd2ec989a6c4da06464c70ad99a5e16a308b58a022c55a116b11f625e669b64b4c469462fc7da66974d87b12e2657ea31336497e69ac4fabb)
(k 7 10 0x899137ca16bf0bf4caec8c9a65d88ca5cbf85af46996242c63bec649f6d38086491ad31a63ed3240c63becd364c842ed2d7d87da35a701103558998fb89a5d365d9591926969ac672ad192324c71023daee5a18e55d3f5dcb61622c4ed3f19e262a412e6941ab65ac70ce9fa6e0ea7cab65abb7d90b11653c642c5762427b45b260711))))
(br 137
(br 62
(k 7 10 0x2ccfb0b13d87b07b7bc2d46bf0c17cb4c2cc9b7d9a626488a8d7e7513d59962216a360925444c11a6b14d9113043e5114da16a35fa0c7d9a6588c12fc4c982fb94858bec3d962bf88aec1766391b4dcc53246cf740c9709b4c8f658aee221f2d3162bb0e62667b4b9760e7118da6d82c9)
(br 77
(br 100
(k 6 9 0x49c96a5c222a78d8a769892a372115311639114cc104d22c8e3254bab44c5454b9f625e3d9cc978f69753b0460a3625a73236a96397699)
(k 7 15 0x7bbec5fa8c6397e990b1888aaafd820c74b64a88af44950246932c151a0c31c34a5e224444b52f25918929a492c8da6304b11ee8d8c725e5b1113246829dcc1a67b904f634cc73dca755928f788a5e446367111a34965f6ad14616246b042ba657e12f2f6989746df6bb))
(k 6 8 0xbf3241ed1b5f8f746cc764acc8d8a76083e54ec164b4c2fca1598ea12eb141847a748da22a964846ccab319321097acac4649ee19434b26063246518e42905660d258b1c349629741c455afb)))
(br 152
(br 100
(k 7 10 0xc72ec85a471b266d30a71fcc78d933699ec25f2342d8e2cd1625efb12d83c2d7622c7313f97a16a903a97c655f9f6bb8da644b853a2c8d9ccc77d8588734fc8da61f68dd4c2a8a6318ae85cccd35db041cd762a6bb8595342e369190b3e4b107385aee66cb)
(k 7 12 0x5fccc93c8c969ee978f788982fb1195897a2168d9f669cb4f17c92d3ee23390c1398fe305a69f1f2236ab48cfb14691afe22046a8e46996090b3ec788737d853a8d7f1b246d35ec044ce3226e83c2c4cc6d335f9e269888b0463a65f6bb))
(k 7 11 0x17358cbb24c730ab969e21fcbb1cd932534c5f9e2324bf2ad320e6ab5392d1324954f96afc4960ec913e49592f11013c4c9928c953b4df31b0c15d89f2ed7e176c16485ea4c81324569926f272569a5a61925187d60b4df33318234e0e6588528c58b2c51c44c13e85ea1464b0469ab4a3538f13246492f46d56c70f283a367308d80a8d3323))))))
(br 94
(br 125
(br 86
(k 7 13 0x26696ca491a5a43891d552d92a3751125a88a89f6068d82ec858f697aa9f65a13f53d6f4bcb44bcbc7bc2e8b1118e5d9a60bb20e1711968c199bfc4cd2e4a4889cdee22303222f749899cbc9792e4451f1323610a8f3eac576d71ee2231b252f7429334b8974d8f723c3dd0a9b25297a229769ae41e49729a9aa156223545113252527fa158309)
(br 96
(k 6 8 0xb10c725cfb13065589119e93e44c424cab14b841a5d76d724697839b24bb8980cb336ba5cbb58842a7dee9b)
(k 7 12 0x4249b1334bb5c4d9094b5aebb1925d91e324bb20258a3e12192c72ec978a3aec5db2626589ee8f4d847994f7047996c29704b6266547832a3d62bb1625d81951ea9215ee9b6bc94324bb8486393242be53624697a15722edaf1b09d2a59212e83324bb3e9fe113478f72d08598c6cf74d854bdc5893f030b1819ee97162bb6b89b206789d41a6a93c45493b033a9ec17f2f25ef746eaa78a157311)))
(br 105
(br 77
(br 146
(k 6 11 0x591a4611593de3a44626711ee56a7248e022163a51088c4d63569760a92ee37312771128a1ed3ab18e891a8cf78099460a4612f5691e3dcee232d25e07d5493a8f14588ab44eb0626c9)
(k 7 10 0xc115524c43b26371d18283bfc46cf1405464295a2b4c960c8c324a9839395195a4b582193072b47f8ff8ea8c3fcf98ab043fd239898278a14fa2ec5fa0e85162ad03abfe728ea8c98a465552d9d87d7cb04c33311b479015183e91ab156861205014282ed62ff3258309))
(k 7 12 0x13317e2fe372525a6497e928a787b5fa8c8b8938bba2a5aa8c9622ad3ec4c2c49322658aed5aff11b51842902a35988dc0444d2f4b8f74f946c10fab156c24404f68384991ea922e9d8d84ed113da5c405117b842ced1b5fa4d5ab9))
(br 93
(k 6 13 0x3fc88c4c9991189b5c25f3313199c2d469b098963334d8c146d174cd2f0304b63cccd1e4cd364bac5ae3041e55ab184c644c88d98226498a22b73065b134db245191b4ca66f1)
(br 77
(br 137
(k 7 10 0x92ce42172588ab463a4e2b496c45254bc8c28c754965a28d2f46c10b51a0d0258c941ee4e8d9257bc46aabf25e889821f213ebe5fa9c60ade36444c1099888991f48360d5493c8d8e08199adcad07596c442247d92b052ec9)
(k 7 11 0x23a78a8c2631d14e45533019182149980901989352dd4f8ea8de207156a1d9223a85099495314260248d55132f18ea8d7f1b0bf8d860a5cbf0878dbc5462fc51bc5ee31c8ea8c78bdd324b4519eebf3264a0c16ba5cb12624c51926a5bbc63aa312e475e2f710a4e51d3252e4c45b9e31d51afe670b))
(br 89
(k 5 7 0x40c4eac485a8c264a38991b84afc35d0956b244c90b29f1b4284cc8da9e7a7ba1572f1)
(k 7 11 0xd72e4ad20e41cada7a6684a349991b53a127bc644388ea1d13568ad2dd116bb2410aa75cbc40e63e973555387d4c832a756e2e47d424808c27f2155a24b1d09f429f50914e84ae636bf11d8c9e248e26065a7bc63644d1b13391863c8e26465337fc2d5a3dc8095a475133ec6c96a2e5b9117b8990fb337fc2d7ea3))))))
(br 86
(br 132
(br 100
(k 7 12 0xd332cf922693a666988d81ca48199624eb102fcdd3339a07218dc7440cd3909627c9d48d89da3673698d340ccb7f865a5f0346e3b450d3608972af2724f03658fb34d039784ea1c3f90e4dac48b97ec18dcd4659270b194c0d3a1012c4bf93c6c26d6297b4c4be53033f92f4850108f8997e43b04e62433334c4ee530315694c4d2f25)
(br 124
(k 6 11 0x4b89b22a8799a84519625648aa8d431b12f0bbacced9605d50b2d832d0e65d8bb899150e7558dafc49449cbd13163334b84fc1fd4260d1e261fc8758c958e163330b16bcbd7626f2510e39cd636fb)
(br 88
(k 7 10 0x1773344c59c6c456528b9fe2fcf72ec4397f33658bf0bbacaac35d47178dcdc99a362dd353fe07192b2214bb8e89aa5d7241dfe22a929bc5d85dc6d2537c743a8f62268ddbd5930cd4ff4db4c9b8284968599a5e4cc564e2650fe4d90ea1929fefb)
(k 7 10 0xfb0fb808236a326689aec5cb4e2ec146cd45597e22a92a5e717d897c4c4ba2afb0877dc0c97aed421f6555a6711f6699135549b5da845197e89a064d43093b378bf7fd55a64cd2f7db051b290468ca9311a32c06361ee99b2c5997613d471b50834c0c3ab2ca18c865ccc8089950c0caa8b328e0250c6d7e5551915990a027928424e361c68a5660250a343788dc85456393b5f9a5a71d))))
(br 92
(br 88
(k 6 10 0x456469709f5fb2c12f338caec287234b91b465238baac1fcc740c47aecea18d0a0971fd1b671367529aac9e51b8abec29d1a176558f71514e8b8637da152e1353c91b151d536d3)
(k 7 11 0x1565f9a6126486668bb4ceb1d0ab34d4e3fd3b53d157d85d9a65723629e4610b1b69c76022fcd345c4cdfefb05fa7c542ac4cd7ebb1769d956d38bcd5828d0970935faec42aac49b4e2e10aab03ca1556d35385717440e32968f335049bdcd346c819ee8da5e3325e7bceeaa8510a549572267b3998e2ac9b1cc937b90b1372f5d85fd545fc644f9e6062267ba5e8f24c3c9ee9b699d5f711))
(br 107
(br 125
(k 7 10 0x40cf70937bc444d84ec0cf749c847b9034f8548a988bdd264bcf7545211ee81c452ecb0fe3e52e11a79222f74db0426d137ba063fc8a9ef594bac444d2f3a8934bd597c8899f2c146890d65321334d83fe6659479f562bb)
(k 7 11 0x659764d546c102d937335d91b51ac410aa2a2b1b305461fc2c62a49e2ea365c8c08d2c6669b60858ccc99cb57642d3323b190c146c8d96971631332d0929cd66f7858494995dc462649451c5d1909988cb6360a7264f31b25e4bd259f996971622c64aa391aac65a261972344e4e26cb312ecb99859c2c9a890a4e66cb7b84db2c4d89b54acc39aae362221ee427ba4c2c53a4c93e4bb2e06c9))
(br 127
(br 125
(k 7 11 0xd2b116333145438fa1e4b1226438f25656297349211822273f4ee4244e5a6955933273134db1c60a5a90a662672144cb14d846ca5112c4fabb1010c12a8d3294683e9ec4dd3b9097e6918e5f965909d622099b1e429b648456b2971f4888779ca6d62d3)
(k 7 13 0x28c474b1a1c9cc700eb4f88cb463b25361a4a306996b1d571318e48429ac4c799823582589075fccd470b1192fe16324f61212feab1d23a1e4b12fcd2a755c0c2fe06246a38bb2c4b5324b4bf999332c48998288cb442d4658c646091340e2258afcfabb1624a444cbf9ca431d0f648536c90971f4f65d9390fb074dac6661334ed7e589ec58aac444b13eaee2ed3))
(br 137
(br 62
(br 136
(k 7 11 0x4d9772d20624e3628e16216166aaa33d89955576bf2aa5552e598974db248d8aaa8b2f07b9fa8aa8c96064b426cd24f16249994968276bf3f51e4a7b7bbeca2a4a25d1727e23c4ea5e863de7625cba25d93253d8599469d24a9b5887bacca323c7ba6c64a5cead3)
(k 7 12 0xfb34c85a365d8f6919a62ed151762ec7db1e2a8d9483dbdd1b18e8dbedf22069326c7ba364daa448cfb20d664bc8e9f71b4db1c4da5c4d87b4bb4d92a11238a9f234c3e52992a6d92c113a24a97d1d766488aa8e46252f70f7599fc9491b59b1c94aedf6177593251748da6b1))
(br 77
(br 125
(k 7 11 0xc71828d1a663b241a72f1a67bc96527c86988f1edee4be37551a67bc962224b39649a434cea34e2a4b49ca5a758882c5ef3b1ef4792a5e31c3ac463759192166f731c6988363b2420cf2388c7209d62345)
(k 7 9 0x4bd3234ca453a4a4952f110739792f6392718e2c52f115391592c8c9492548d6229c508a725d63258e8b127e3de76104ea2429749d632588b4c236554b58e31c97b4c69c6d4e31c3aa5cd399820cca3a94ec712f39952d30711a4f64b4d33aa5e4ac9))
(k 6 9 0x60943294452311b26566bf092c763646c2aa6566c90695152e4a4f90d24b53fb291f1163888c0d1b1451a6067bb2526223032522146588bdc3e5428d8b147b1d66fb)))
(br 142
(br 77
(k 7 11 0x24af70a350a230b0b192893495431b1265ba8b3321632c9c8cb7ba5ea106f5192e1e576b199c6493a6626721858c71cca74cc58c9636c90f22664e1e4b11635106597c8666132a12341fd62639844ccca92b263649c234792c55664c6d4f231462ed27589ee242c92768dac54e3dc272753265e24deea10de4992f64c849784bc8c6f3aac6661a434c6cf71420fe610db2726691a5cbb32ac64ad3)
(k 7 10 0x1274cc918a78c865649192fc32b256629cc93dc0c13250d557e49592246a15183d8c732b25671b0c7919338c81958e7ba848da06bf59c2c4843253a51ac44b93a42a866620240d62bf0949966e46d0391a848d8558192e207114eb264acb))
(k 7 10 0x25b251158c993332b249542968998892f64c6c648c91a6661e4a32c47b9632588b4c0f243946a788851984a7468871e421eca21c7997b1d324a453d1425ca353d6429d46699f56228a790b1329a67d10e3ca641566a2373ba2a9d9323)))))))
(br 107
(br 100
(k 6 8 0x7344a4a22636ab1ee48d3340d62cb26622c658794d9ce3622c3eb2e06b72aa116a77d88dac53624e6540d96c1)
(br 88
(k 6 9 0x46c4d957232665596646d4649c81c25971914681892a468bacc4ca2e3ea8e364941f5324747d92c8d96f111e6095649492b053626a91c0d96fb)
(k 7 12 0xcb091c749aa5a91916998d8cb26b1b7baac3de6a28c92b2c659351be36998e9f2f11661e28d65ae48d946819030a78da8e4628c28e6a484a348e3b1b5584bc98a8e6a246ab0993cacc494d2aa8f2a38ec6c519962ba8b29c65a65258ec0de2b7040e6a91a8d1a32d2e3e5f6c1)))
(br 100
(br 77
(k 7 11 0x89aac4452569ac412f3344d628f2120738dc95335f81d6668b58b2c78892c4d2e07392a730b1133a8909630b2bf1392a5e6612199c2c92a73136388ea46f11113c9114757e13e26738dadc44ede44cfa49d7e226a70ab334266a21c3eac4918971ce668da4ebf0fa49cd325cf60e6899ac4e4a34c14e5bc6d7e7311314ebf3998e29c7d69c9ccac1)
(k 7 11 0x2dc7da1c7f84756f2343889b05f610ec1699032dcc1065848c12de267355a9c5b85b8b730612099996aab77fc0d16305f62068d91b4bccac1045ade06ff55afc26b332668d8f128607255b881c956225d0324abf12593a06b116e49d6247606870ee5f8c1329334ec7d5b9ce1217f2716e589275fc0dfecb))
(br 142
(br 120
(k 7 11 0x216a314e85845a9e06b72362dd162de160a72dc6da6bf1420cb3315132c95622362c4a181c949a86722d63335fb2c4cca79a90a272a332d1114665afcb73a8519eeb7069658b78dafc8896e9193346cf6b192a6c40c07b45c0e9f1107baccd3998d31a54e8bc6c5897ecb42816e5b16ebf81a2c99a6c45e36d30bf99b2ceab9)
(br 105
(k 6 9 0xa90a34da9ca11111ee7128536b3053a6e3646c53a6c8b88942142284ea9b51afc1ec85142a33e845a8c519113dc9536b111b4450a4cd1722f07444eab9)
(br 95
(k 7 10 0xb71555ba2c45acc1eeb789a6c1465bbfe06ab1ee55606838b34c845ccc44c3accd36f715545c0d6e266ff16e7ba6d470b156599264c84c4f2735b885a6d4613665156519114da9e4614258adc26c755096285162990faab828cfa59328ab26ca32654f11aac6c247253e97210a8d424999089f99432c96222e445c641fe853ed543e841c953640d0e6558821cce8b1f48b9d542cb)
(k 7 11 0x214b704d9bd6226d6ea31662dcff26d470b049ae484a1e0e2c536cb051bfd9632d36ab1724d9661533314303658b12cccb0b72c66692a6c9e1627d2cc50962cb23699a4a9b3288b2849b41ccb7f8a31468b16e9b2ad4f2316e5184cd6e1674f88bde1607b9d4e250962b714222d630713b2ad4f1181858c0c509633345c58c259719))))
(br 79
(k 6 8 0x32c559032c4f77dacc999f68da06bf05fc44ea1117897f03236fb10e9e8f1588b11e4819dc755fb2e6ab9)
(br 65
(k 7 11 0xc10f734d4f88982222d33ed624450b5f9f4818b32c4c17d8c12fcb165c24216a332d7e32c8397e40d967d58bfc10b40a8c40b2d7e24f65226f91f684a358234c3fda7070d3b292725ccac12529a9fe89a1649e46a311624ebf48cf13e8ff84b2d629b)
(br 58
(k 7 11 0xa11f2889f47ca22ab9a612e699f4fb3da6c4d8a15b8d33eccb1f669a6d622068b32cfb26c889f2589f47da857eff16e8b9fe3c4789a67dac66a3ec4d9962ab0345afc7da2e45cfb3db4e22b91465587fbed7e2fc3de22fb1f709599964cd1324e58c8c226f788bed361233fd96b114f4599632d7e31c9696297bdc3da33037dc457347)
(k 6 8 0xbf1f65f9f4216a3509960fb0b22ccb5f8bf7dbfc7887b7d83fd7efb1f62fd97354684d5e2b31e25fb2d62b9)))))))))))
(br 138
(br 86
(br 127
(br 105
(br 80
(k 5 6 0x5fa645d9528d17651ac428d1a242c74c83bc1d629b10790883a6d62a5)
(br 58
(k 7 13 0x1f49723c0d29723cc223c973e8c72fd334b019cc71d9f51a4a8bf4991f1b11111eaa28e3e2d51e11a4b9e495264478eeb5a191f2728dd543c9334358aac88889a3c956089538841e662cd543dc7c1cd325aa668f9084cd544bc7c7d58aec31d4640430d052a899332664212f1f1f5629b2262b30126f414a8975f9415349bc46422ec484f6970ee4ba6d62fb)
(k 7 12 0x4dd1ebb0b13b96a1822ca34b18b86947aac809322c6129b09b24cd229b211269bc051a20c9b58bec16aa31471d3489b5e8c150521528639827b18e60a6c939438b98eab4684aaac5e8b2a326d625f063a8c8f2669622e19d17469621f5333911e4c89989c1d7650c4a9624731d56132c728289c1d360694a833a34993faec63a6c33a4df767)))
(br 125
(br 93
(k 7 12 0x4e432e6e7f26c3f91e080a352a7f0ea8fb19cc5296219d2a244b19c8a51b4bd0793494b210dab112e8b88f9a4ce95b1a0c930d74782551b6333c4c2551e25c630957c9ceae23c255f2484a14699c478634bb0673330753e5533988f9987f35e2613da9c5d271b)
(k 7 12 0x11321d2622eab1f28b90e933f85e9a460a028d0bf8b89b6b90e751594aa2624d7e43be4e71b2428987b50c9ca868ca0d622163497a4e56283a58c1998a52c54244c9ca260914a8d34341d2c4a54d50559349ae9c983337ca5c9fa5a8893f10f2da184b672871119688d60a551311a4a88d0c6a143c6d36237232362456343073a18918dc4d56c7))
(br 101
(k 7 11 0xab04a9534146afc2356a50ca14cc8c498932acfe068cf526b5122468774c92aab1f24a92650c7d46afce71b23220e6e1cc41d7e938daec2c632418b5232830ce41c8d6e0f2b75584c906b7091d9cce875fc0c2355210e839648e922a10b2548f90eaa9508548b28d3e57e7da09370d750d5617c6f5fc6c378cf238b8d72fca13e47c9565f9661212a69234484b254c741066721e869bbe56aa3)
(br 93
(br 137
(k 6 9 0x2a5427d4cc37aaa1f633410b18cb445b9ae968a0d8cceb50d15096a5598e6bc6ca09065251950846963335f93268846d056b07)
(k 7 12 0x2d5472d147190e62227d3449511e508fab12fd062d49751cdc608a32525191d9096337509214e4a0c1d6a304162c13ad54a15fccc8f9575f8234b19cc7d3f8cc0c518bd589414d61228cb13781527da589b37a8d4211e3e526950de23696a35a871146c70b551b5c35d46535587c8ea1bc6746a8c54e4e83a4d7f1b))
(br 85
(k 7 11 0x588c139d0c5ba5c50d2a50d62c70c12c62e4756aa3121a58d75194363c4c898b5a194644c68d0d8f0b2264667e28cb791a3e0f260d06870304cd0c4c96f3d16e6bc4c9512246afce62c4fe50c8187ba1a551363847687170dec735d471b)
(br 77
(k 6 9 0x3a91a588dea126625cc70a99ba8d422969731c3c9cc3ea12a38cc2c5046f265428584bcfc46b1c94a82345431b8cc4c18e8d2858225ac75b92d05e9f51a50b05461467d35c234b151a863723)
(k 7 12 0xb52aebf14b608bf89935504b10fa6bc8c469f22358e21c5958a842a63a202a946843d2df2b517a474ea24df24684651a4a99ca73dafe3617e5918ea112e5f8c718543331232fd82508a931e822fc5f9645faf6aa162a0964a0aa4bd8c9f42fd195e8bf2cc2447952286972c91a43ad616a3)))))))
(br 132
(br 136
(br 105
(k 6 8 0x1250b19bbec57d615566f1b27a49c4fa6e8f2b07b2c5360e69f26c518f28f2f89b94623cb397d85553a8731b439af64b4b)
(k 7 13 0xcb11e63a8cb187323cc751c2c9688f9af1b20c45e36b340cf22cd03588f93448e96496a36d751aac0f2bb858991322650eb310e938d92f0fb4b8182acaac6cd2f913e3893746cab34b4546b50b328e1628c4cace361674b55606bf047a0e962fcb15d8b308759ac58e2c49abe636163254ae06fb))
(br 124
(k 7 13 0x4a4c72d424c979bb2c5581f49b35d2e26c50b5d47370d751aad972b0998e6cb2ad2e25255cbcb12fd764ad25585292ac8ba6b3751851cb53763c2c2ad6a0e6ab5fc4c2b24cd272514b9ba66cb4b9612ac5fa27295d87d21d1363bec24d462ccb144ca31469355851a1c2344fa1d46c1126d15a8a32aa9310e24d22b35f9130c799d6443a4c89cd5f71b)
(br 148
(k 6 12 0x69ac41f6912ea8e4987da4497a854a3eca1294da166bf182d33ed7b6114717e93468912854a2948d84dc1da6b136d5407f52a8450ac4da5ec94898a52c55621d130cb41a661f546b15088dac5f6d1)
(br 142
(k 7 11 0x10342c5c9561a3339b8ab0a19b956a32feaecb1460c649d27375d88f2c4aca8aa169a0707050a8e6e69cbc5894616649cbcb128c589351654741558b34bc498a14dd66871a2a35a9551261cd66b709346a857e2aa5289b59ac424d3652a85a71b)
(br 133
(k 7 13 0x9697eb704cd7641966b122ea39b846546c110e51b447da32b152836a84d10c79b8c78cac56f4d1192272d17651cdd1b15650a332f52903162bb2cc89b1c528c7589b48c97ebd5bd04504608a5558c163cb692162ab46c55b1cdb591624cd371624b53751d5c5fa969bc6e924dd2d3eda21e5130a3aba5f2d146670b946afc46cfe6392e23cce5fac63335)
(k 7 10 0x9b8d72d473162b90d7a6cde66bb26a2e47399b2c4d4bf3993559946166295462848d49d344c8a14f91a58cd66e166ab2fc52a86831b12f3981d57741176b15c895cbd5618258d654114ab32b252a8636d3))))))
(br 107
(br 125
(k 7 12 0x24d131725591a2ad63239f804a9bce75965c2c584b965c8e66971728888d4fccb94c0cb18bd1254aa2690a944cd1e4d5335ca6eb18592b2569bac44dec69fc844fe4258c962225c8d24c9993f89a3df224258a97430934aa4223d63332421fc8f58c0ca38ab24e871394aec2ed622c4c63981fd7699a06b144e5217a9b2c6462aaacac6231b)
(k 7 13 0x95a669765cdc28e5689aac05894c8f60ccc21ca61bd724d4e6cb2ad2e27c588e69b07f528379fd625aacc244d13c9594452aab8d913058c6d6689858ca458c6cfa23647ac5a2a12264bc6314e66971624792e37895245a2ab07925c958891ab55dc2c5894b8d852a8c8d96611d761bd96b1237139488dc75115a92909765ae42d56647546142b311aa3a7c6e4703))
(br 137
(br 124
(k 6 9 0x1829731c639671b24e6385b2ce369127e609562cc608630ed4259a1e36b517629d5613253a447d8dafc27e8f2ad2e23c92a52915d8a3a4a4d6873f09ba38bac163849a9c9c89126eb29ab1e36fb)
(br 133
(k 7 11 0x306524783ecbc294bd60c94b74d8a52dc47a874b55a5c27292a3e3223d425a83e96b672845894a5ec952e11ea583a8c285252525c9b4950a1488b55ccd492a952e26450932a583896ca44ba3c244da68aad6ebb123518a34641f546c1125489832d4b825d4b2d14a1332d43acc4b5233ea8c4692352836cb5329b50891344c1139a087f245a33f5594115743058d6450ec3359ccfdf6c7)
(br 125
(k 6 9 0x19d1a58a4a21caba1b1c0c146b1e9e4b4d31a6b125a6989560a34234e243d0ece21cd1236b11223e90e8d29542304d323669d7c608a569d1e4b29)
(k 7 10 0xa559c6cc118224a3e9a2b78dc642ad6ebf0b352b4c46d6e0b358e86ab16f1ba0855a5e8da95a71d0bb4694a12659c6c418de9b28e68aee320a1498b159c6c4caed7e096539322c458accde9b1365d86128437ac566a5698c71762d3418dad45d9418dafc59a42a08555329b136a550b4e3b07))))
(br 142
(br 105
(k 5 7 0x4bcb118f2116a53ae4638b18d8b15d890a4c8f5c8a715958c6d37071439097e41c51c6d3701)
(br 141
(k 7 11 0x26c63a8d0307d51c042ccfe0939bbe424d23a7c065e2cc59937235886f26b371019b94f63c8cd151a8412650b2c9a8a17c9415542ea3d52a320e9bacd0eb50d180859c042ce033d3c8a1a074114e68c8d623448b9a2a551aac8b86f508ab24cb317a735b8b329c9bc5df22ac9a9112c97a935c8338593f8e6cb1325a8fe39acd0ebf)
(k 7 12 0xc709fcddf299b2c1119fbe66e2e455a8e5a06324ec61f445e5ea180cdc638b95fcb5772b0bf49d96287271a2a355851aad8f230b11239093f2e57ecb2ad2e14355ac425d72bf5d859a1cb16392309b308ab489432d20e6394a91832a5b3731cab2d6235514229556d151c2c0f2bb32d724fca19e556196b72aa730b753aac3e8bba1911aaae57e0874bb2c4bcb728e7e3caae4703)))
(br 147
(k 7 10 0xbf14aa117ecb46c5ad3646d4ad32564ac39a569b2e5a7110a5505961664994b418d9a62d468aac2fe5b2b0a09d5565fc6c5cb4e2216650a6c2865e444b9166a5a1aac4894a1f572cb2ca21eb228cfa1d566234a550c6e4701096a4656292a32cc51966bf132a48a324e565668659aacac8b155a6e36f9)
(br 167
(k 7 13 0x2ecd3176699f4658932872969c1c55a361f59614eab2fc27ceab588c0c5a9035f85ba34a54b93611b4a9cd0355852d9c4a936755dc2c4854a5e96214a469cc938b8a1996a54442034355d4a88860a02a5444a6952468897abf13348d2e63a6c4cd2648c4e66a94ccd0365a1ece1762ece64989369c5c2c63663c8c2ecab4a93e48d3640cbb49c44eafb)
(k 7 11 0x22ecb0b52fe231b0bf2d577070bb3e8506c639aee2e0cb5ba5cbf998ab2ed115ac2c9197e12e1d4b15fb2d0e14eab2fc88ad6364454119723b1c0c53a0223c9b83b4c9090e217215297a2ecd31334854a9ac2c29487a1ca469c46ce2ecc723669c5c90c8c26cf25f83f9949b9e52a26f1b43c44eafb))))))))
(br 94
(br 92
(k 7 9 0x2375f25c5bc8c5bafc1e6061135493e758dbec4b907898f110a5bafe3646df69b0b78d91b7dacc136ff24d59808930fbaaa6c8f3a83ed528f1173ed52932567d94b3ecf6972127da6e2212ab31528f152930ea3891e42a6e0ed3)
(br 104
(br 93
(k 6 10 0x205470b3fc4090999a268c9fe970889e612424ff11ed711f1b58bec4c8b70fa8da8e3a7fbc407947a8c8d849a3e5e2dc85a36a3a689f25c42e6e42e96a3889f612236957f833a3c0eab147a5daeb5)
(k 7 10 0x13e589f242494a46d744d829711b5f91b5a90314b1b7da4c2fe363f87fb042551360bed2e9b23a8490916af90bf94a062644c20e124089bc750947ad45b89184afe1610a8f1497c96e899f447a9444c4cc74fa29cb74d9413e44d8733eadd22bf8d8b72871d16e2464e244f98ec6de2a3))
(br 74
(br 127
(k 7 11 0x146d3101046c062e7517ef951c6c7896a5f8b58cc2c639828d89746da6fb042b4e0e214998d88d25cd3608609a68dd5434d0ba78d399ce44ca462354f8dc05469b133519821394192ea33063241ca79328bc6de246c58c1c83c5c996991146df619c85c443f93d4651f1b0835888334c1d6abb)
(br 107
(k 5 8 0x25c46c85a3d76b5176257032ee221379ea5c9b1624daed8226e36fb)
(k 7 11 0x176971768d85da6616f112e2ed322168360bec305f62ee0ed30bf8d8c71cda6304d318f1b7d858d1b39bee2225cbf85a6c5a9328388bc04f97887c892a2ebf2d6031b599192d5762ec608731ad33010e6f969c9c8c883106bb236bf09b41976d383834e532546df625c83a8c494c14ba0ebb18246b1e160d3609cc609f669a3c5ac6df313)))
(br 128
(br 95
(k 6 9 0xd32cc0e2a304d8bace367da44136370912b48d07699f6494b33ec3ee4629cfbaa9648e925425667d936369b2aa1329b46da646df6ff)
(k 7 12 0x2127fbec8182ee6e8f26e91b051b7db5c16e8d8d91b48df6475a69b11d788995a84ca6da6b30d75d86bc6d672f038932b58d91b8187fa462149f23a98aa6369b6987f9af1109b35e227c89b7fc6df687048cfa8d11d3e4fa43ad636097a3aa58dad48dbc410f1b84b4d663c43fde31b03ea36360fa8d7f82dd1b1b8ec8c46e3a42421cc7a7c6dfe264889f4234faff2371d91b4d36a3))
(br 62
(br 140
(k 7 12 0x11b0c741977130c1899af0311360bec2269b7dc8c27260a6d6e102a33045dade1218297041adc974090747a8c8396ebb1466096ec78991b136b70b14db05af0b12669a2626d6226cbb136d38394d44d0b46c38902488d358ce54626d0309151c2c4d9ae48c6c8da26bb5b848cd312f0b51a2658a6d82ff)
(br 152
(k 7 9 0x41c78c6c7fc0c92bec699f67891b34c88becf19e838a3c4751ed3216f183acc7f911859070eb1b7887fc6c4bc444b913638e7257d88dc4420ebbb3bfda69b2062cc9b8d91b2222de370311b88bece641de242cfb46d031524b9364cb4c16f1d8d91b4cc48adc88a72972aa6785a8dfebf)
(k 7 11 0x23651d2b69be48588718eb17d847c45a62457e4456b091f646d7e31cbb2fcd32d5620832ed36fb34c7cad5821a69b2fc8591e304d3a2a5226d8e831f646d7e910972d616bba0c4c08f58aec2531360a5df62cc216b147aed6ad7)))
(k 6 10 0x7da6c5a883539f7132368584db05f6d70c17d8fb1af1b53bfc34c6994683246263ec122b33ed318dafc48cac8a2f98990744662d34d858bec162bb47ad5af25))))))
(br 90
(br 142
(br 104
(k 7 11 0x6b94a9e9631b558751ae5d11b6bac5768f2361fe2fe37034588b23c35d167905d45a95562c47311647b5c899627d5dadc85a3614247c2d0e2ec3caac45c6dae52843c44730b15d93785a3cf11624dd4a41cb735d164dc7cc5d072dd271b3ea8c22c3aae5525081febf3aa2ca113340d0e970699b8f143a8c509464dd1eb13e91b117370da1ff2320e84cdcbb4d081a366daa92f21cb126ea33ec454acb)
(br 92
(k 7 10 0x91c043490152cf51311a49afc89a56202a59ea3c4ae42127039e8ea55481a568dcf54a4f52b47c442271b598a12349f29442a4d7629ca11764f516a517693176a99268f69c1c528bb29440d1b21080a1491c454a46cf4d6081a2e7e972424869a236819b622a543955126a110145891c0d014ba357ecb)
(br 80
(k 7 12 0x1a7373c40756baed0ba797e95a8c4ad461af0b44d2b5dadc69869a951e2edff071f284887a492b4788b35de21474f41cbf7fb2c3a8a32ec9f22d6232c1dd0abb34c80cbd135282db4c80a92650922e87a97a26227493e4cb4f22707126658856988526566bf4388f21c8b22658aecb305958a8daf1b)
(k 7 12 0x7faec41cb71ff115fc2c5f8bfa48d314ab30bb58afd531b26e294a98d9e217ea31465faa5fecb12f1a681c45565da564bc4b9574f1e33d1e32b0ce1326bbc451bfe7f2311e55c0d9629e8714e5991e791c4990cb2cd0e6ba6e4dc7d95851b5e9f2f087389520e2870b2d74685b953111522ca154a294872cd333d08d388699c4b343afe3701))))
(br 107
(br 136
(k 7 11 0x2ec792068b4fc3c64a958bb28da27d2067da169590b1e32b3e8774ad2a21695c8448e56955c8fb1f72108f5d956b128da34d0fb42ccb10b2ed652a48d0b46e5e404d151cb495a462c458aedf62545d95625596599b6362c5410958dc8e073d)
(br 88
(k 6 8 0x304ab12a5095642c7f87d85c6d1e2167fa8454a3d6ebb11e3f87fa3e060957fa0c7f88385a3d76cb15927b4f8d93714d68c6e121f5fea3)
(k 7 11 0x849733d0596585dadc3fe32a332c51b04fa2ac4bb049195654b2d7228c78b2c85b052a19701262951822ac9565ae66a8d14626ea38d8bb20df62ccab035ae52ecb14f346362ad1b80a8e462acbb296559761f5471b1314860651b045d92181880a0d46cb7f9313444842eb45168da3c3451628576b714290b2c0fb034589765b0616a5)))
(br 92
(k 7 12 0x9ea3c5d91e22cd30859fe9547aee0e1234faad821ff392ec24f234b9530165845a9c4f9768f13e6990127d56c117621e021d50155b2e6a8d095c6e9a5345da033d1a65dc1d0a2ec9e8459773da0a14959774d658564fa27d1b0314995a02ab12ecb34d82a513e2565da154a1d65a2942bc044088552aec43865a2d52750bb22d1e9f3e8cb2ccd3097b2d3d52c042ad1e7511e4b92abb12747a7cdb11)
(br 127
(br 128
(k 6 10 0x1f6659a7112941cd9617651b2d4b530bf14b3d8d843a65a61f49908f1f67aa565d042fc8796849becd332cfaf90a5c1da67d8a307d5d932459f29510ebf8d8872947c9f5968d)
(br 93
(k 7 13 0xcb14610751aa454ac5967d2320e28d9892d04ca4ca333c6c126fb9ec44458fb33b2caa88d98c1cd24e511236699060bf1b19d1e444cb2670745ac4fa95226a6832cb728e72b13ea8412e8323683996953493d1064cd164e51147ac4fad1)
(k 7 12 0x1113e48d264509a2931198587d2543ea84bf8da8c254bf246b18d90751b2c28cfa1f258a2cfb4a87d50b4c6587d162cb8c8930faa3146cb5088f5342fcb1458b1659f5a2752325082fcb13e9a2b734d16254d15581f52d51c643e8a34a83ea8d4355156d185858a629512ed17d839c9c11a672c8339a52aa3099294b19e843a551a13958a23313ec0d9683)))
(br 82
(k 7 13 0x10b1117d895c6d07256c1445a610b41e4b4121731216f12629ec45661074ae162a62331659f48d9f681891a5f2d23646e4f3d5991b3ec24f3d59d2d2311b93a7b1165c04405967d90941d7641da6918cb1829f196565172b0ae9f54da7a26bb85a844047d51909405967d8cb44e461471b0a325e9623c7d93a36cb07da2a37032424393e22d62fb8888b222a311151cb4a6855537a69f5470944e16d1)
(k 7 11 0xa1345463045dac4fb0b05fa5668a8cd312e4ad46205a6c125668c6cfaf90fb508d13e446c2d0611b7ca84d14fa0204f9b62271237012363ed0b2167da7e222fc51d2c7d8f32d7cb44e60a3658a129ad15d9a610268a8e16b110b40d021f681a5c9f0a6c2e6e27e36a368c4432ca717e95a8d8219626e8f95a8c47a7d620a35ba051b5088dbec4bb2c13f3785a264b656137a6a7e36a368be4fb09))))))
(br 142
(br 104
(k 5 8 0x103088c8d72cb09732d6ea10b751bc44bd1b4c92346d0344d6e1cc81a5d9613248a0d46ab)
(br 92
(k 7 12 0x4c4f15050708b55adc22d425589ed05214bb2c2ae364250769845aad6e2ec8b25d974d16e40cb7246cb4b845adc8f5588b1d5a7111075991750d9632c9ec6c29f1b8990332d1b9ed0556505211570109fc049728516cb27a1573d80c6c1e5571191888c2d1b789312845994eb13c45067b1127a5062658c1da685)
(k 7 12 0x17659bc4589761170759b4c11b65adcb391859c6de20b3458b34c91f1128c95a06b714e31d360b33d59c6c8da064b946cb55c0440e0226d6613795c057626280a2616669d25628508b53c9b59976998d863aac4cd132372363a6c41a264de564cd134daed6e12380cbc5d9172117648d16b1658c72367f98ebb18e292b148577371368d962242995db4e0ea1)))
(br 70
(br 96
(br 74
(k 7 10 0x11948c4d883659a64dc8b5d85db4e2f07133107989138c9f5175dbfc5d88d89b41e832d988830673eaee330b22f0108b6b89bd4c98a330b45c98a33295d84da7c45b5c4d89719dfe14c6785aee660d398c5c8cc2c53e628cca506fb)
(k 7 12 0x1f685b5c32c8f8b9231973532c048592b5563226eff42c7d9fe85c657680901658ff1249184dc8dfe85d245d91651a048b91b91c05ae7d2061fe8b659a640d010c7859766993181d7422d0132cd65e26cab2ee261766f18efb1017fa2e42a11a66592340c8b94d91bec81cd60226c1ad16cb0f2fb4f903116cb6b87fb4d131493e9e47da067f9ad76b9))
(k 7 12 0x7f34cb131c16289aed4214355404b125e58db53d5ca141ff1b3ea025d8bb405361e23c62ebb4aa8c28cd3588d35c88ba5420d42855dc1c5184c52a46cff80bed1910141d0b8d815dae8b2147d99e521f68340c90a4dfea15d92150450d840ce8b1bd76b117645a6683d3458845c8cfb80a1572cb1065d885a2dae08b419766bc64fa46d0308b658a36bc8e0231c0ceb144d06bb5088da070110345b5d72b7))
(br 62
(br 105
(k 6 9 0x98932163316089ec6c4f57695b06121732b0b398972bb83c5c5898222ea6c6c254a117250a14c1a0c1d76ff0a9a29e2136b12ec54a6e8dace622ec58cad7311)
(br 125
(k 7 12 0x2cc89aec21d135988b58a3c599620bba0cf4459ae167295dac50a2cc7fa2ebb4cc6c26d4f4f5661068b5883ccf4b112a995dc4421511a788768880cf56620d62444951162634f42ac46ba222548b24dff3d5db2c4de82a9a4615c5928226ea6453c841d3cd126691a6d191592ee2e2ee52465ff5310627b173fd76345af414a89b2ee2622c458953faed6231c44c954bb5c898534944dcc5194aaee16c1)
(br 120
(k 5 7 0x35c589730b09f35e3685acc808a925662237290954cc2c4aa668dbfc8db5d46bb)
(br 80
(k 7 10 0x1ff2360a2c31d6e236d744d829b13231d6e42e0eb31495760e4a44da0eff12a89c2c9bcbd3211342e527fa0d6e20689ca489bfc9bcbc4bd13ae919505072e52b0b60aec85907949fe35c85a5c83895859febb9b89740d013fe46cb)
(k 7 10 0x919fe8597658a8c8596242d77070813461648c58c2d1649576b70b181a462dc4aaec5db5e16c11362472b1235ba2e064051116e89bfc3fd2f60c65764a5012024057323658b9495194c43fd765cc444da324b5199594925f196bb061697)))))
(br 150
(br 133
(k 7 11 0x13109f4592ea10a398a26d12dc60996b914644d665c8a13456f5513151a272b09b60889b05722dd2f1824bc41c1d3313508cb10726e82c11f645c44b1a5631d4b83936991314c8cb7dbfc4c983134aaec3f8b7305161064d8cb0f24aa6e66c14b8cb17222c791fc834ab0576d7)
(br 127
(k 6 10 0x2a6c1028e82ab8d8bb305f63ed97010bb5b85d98cd3608bb176b7282c189a845b9969e8cb438c189ae45188daad7214154e3683a657634c35d36fb282282fba9aed8222cc1055d06577daed9695)
(k 7 10 0x344a11425cb4d134ac95b2c2ccbb788b3116cb09989841d8e2ebb508b31424ab0444656b907f4bd425c9174aaeda7070ab9594f24e6bb463646c6591b6bd3c2cd32609972791c04928b32e62244c4aa02b312abb4c87322c254d74592eb90d72e4f24c46bca45cc452abb6586b972791764fa624cc58e2294a0c94a37236ba5491c4d82fb)))
(br 158
(k 7 11 0x5dadccb3042ecb165bfc0c15c9af030d708536c0572cb91a5c7f880c8ea6233092368c8d791c065e08b5b996116d72ee36ff20626637010cb4a9a2419761669923c59b2e026da0aac3fd2a48c58a2260aed72d30264955d962ff13258967178d88d9af1710106741a5576ff6588db5c2edaf176089f504871e42374117516305ae08365aecb17fa546388358b4622fb)
(br 54
(br 166
(k 7 11 0xbb1aeb31fe55b2c5d9965b883aeccb0bb7fade4249c85b5e5e35d071036badccb58a84206d75b8fb32d62d10b37892e41d4246d5641da62acd321d1e35d6e1e4a12ac9192388a5d96b9166285762acd331cb34785dbed271f6d73fd9695)
(k 6 10 0x1251fe22daeb728258b2c465664c8ab46596950bb35c63c25035b8ab658599772983a8444cd75b8b732d62d10d75b8971f691a2d96344b120ea14292323e91a56fb34e22b9))
(k 7 12 0x464559fe791962ecb378934819f64dd198592142dfe4852f2682ec976bac52f2172192a842dde206bc0ca35b983193c50624c53a2c8f1468335d5619620d826731c7f9ae8b50b442ed07116d11ff0150880bfe3295))))))))))
(br 94
(br 146
(br 132
(br 105
(k 7 11 0x404b10fa9f28c07d39a153e1f489176654c94640491294809228728d1eb311e11f19202c918298a5a64be47b88f4bc608f664d14e7113e828f2d1451e63cbc23e5af9448c92ec6493260a948ea02a30ea5dac4ca9b08f464c9809221365da3e26d6665588a51629b1124be6e7313e8e8653265e8f03da3e767d897bdd36c7888308a3609626532652ad)
(br 125
(k 7 13 0x1ee5da3c5d98f010651227346d0a1ccc7202651772d18e5d90142b253225c31df294a9c19313399ee9b60859bdc5ac0c192a735cc7899ee7325c2d562bb479f4639762ec917c84fbdcc740cbb88a2410e6bca606060a6c9342995ee021cd797a4dee650ea589068f4b9130cab15d89121c24626bb26d8e3dcbf4bc44d2f88cb51906188a0223c9713cf7609948098263b24e6ad)
(br 100
(k 6 10 0x2b43eafc2dd7e25c5694b49cc746cfa7389a6c859130f99ba968710abf8d89105fa153e4c9234b81acc019adce67d8984dd4b839ad66bb)
(k 7 12 0x11388aec3dd5a4056e5d92b40423e22ad51c2c1a33b28cb181858aec4cd0e2056e52e6ea38585196303146588519ef6547451c05360cab1205af0b4bc6446c47636214871cc9ba0e16d15188109fa5a17112170159880a6440a8c51b441a2b147932d75dad41f47b8f75bc2d3642d1b4c481a5685a529ba367d51896a3291252ad29703146819ef0b23a2455a80c6d66bf))))
(br 124
(br 107
(k 4 5 0x85b24998c142c56cb576fb)
(br 137
(br 105
(k 7 10 0x8da64a323646d464eacc23c73aa8b3a096a122b364a541f51e1f58e4a4c708f448f73ed151ba084e91e63d1c23d1263a37412887521c226626092c515622ee626f11d7bc44ca31c9d1834518e60c6d929b)
(k 7 11 0x1454d9465042527b48d2d66f707b8e67d2deaa0e2911f5462829159c6c296959f54617e7d2ce365dad413a9b4b8c15d81c49c9f5829b6396f165a58afadd2739a6c1bd36bb8db24638913253a12b472d463b25822b4a290ec92ec4db1e36fb))
(k 7 11 0x2fc46d66c90b34e84eafe2231c64a3e0e20e952fc4a97f018db4c166bf3263646c8dafda71d0b78580e7315189112b0159c6d7e2670b0bb1cd2a5fc6d9211f2d10b1b7d92723a6394b5664f1b1262036b23cde255922b264c6e3a17664ccc8ea025d9931b98c1c7b83ed1c4c8fa9dcbc1ccfac193c45a69b)))
(br 128
(k 7 12 0x52c23d370b0418834ba5616bb40c26df6f725a2ecb35ac6c3ee4628c28d36bb051d2d36c7858c781917324b50c934ca391a6c85afe37311462962e31e062fcc98d88f31c9b45da7270a32fda634cc78189db4c48d36c77b8a3166871662cd0ec91362cd0e26d46d31a64887359873214650e632cc439acd36bf8dc74859112168f7d897bed7612691bedee16a7da3e062544cacc21566c93ee36d7)
(br 129
(k 7 12 0x5d9f75134cf70ad7da3264ca43d87bbed5a4bca293a7b6491911e599a74531c5a97f0b8ea1c3e8518c75691f194b8b311e63ab5f6252b36488f4a49d11e1ed8ead6989d9f6734a47da757e911f616669cecbb09f4787356bec6494b41c2e8a4643293efb15ad325e54626c9948ad324fb34d8ea52265883d91f194b8bb5a9924fc9d943a8a7f290f64fd15f6d7)
(br 123
(br 125
(k 6 12 0x27d2f24c4f81bc5760a3d2f56a6c274f60fc58a3ca28a98c8bf256aa7b4889b25c2a4854d90e4b99450c4dd2d453d9ccc712e5893b85a3d5b1304b90a651ce4615a5b246899cd26d7)
(k 7 12 0x7b48d2cb559847ab51d1228eafd3713113514a29f48f56a3a0a7236b91d5186bacd6a2445163a9b5fc2c244ad898ad0599ed2256c4e9614a27d373e87b4751ead9d95551c3e83ea7d1e14a591f6ab3b0f62c41f6aa7b488b156c4c28a7d28a8f9dc7536d3))
(k 6 11 0x31c52e26d303ea3cc789aec18e951a69f4bd4a11ead13a4789723d5ad331cbb898bb6bbec8987348c5bc4d362469b2aa56c4d464ec989469b35ca2c4d7644ca303ac4d9248d137da6d8f0b22727))))))
(br 142
(br 105
(br 86
(k 6 9 0x3fc44d1b2268f31c4bae6074125a216365f9ef010519ee8f958a8a44b1978958abcdd459dcf6225148f1923293d9d81650a9dcf6822033b9bace3709)
(k 7 11 0x11b3fc5f8bf7fbc48da223c50a5abe427651d148f0e247ad623192362373d4c9463dc31def070aaa650942884a150e10ac751c6d361ff0710a5ac6d7f0110ea78bf23dfe2828b97e8580859a16122144d94a26d0b09838751ee850b14294a7d0a512e79428f747c2622b9))
(br 93
(k 7 11 0x10134442cff51a26ad25e2770726a52cbe1240c44e8a7d1623cb4623192368989bcbd1359b245293244d1e4054608f3e88dcf51311405ae2dc58a3c8d821737a6a3688c24faa368ad4978ff5183ec463246c8da8e02264b728da2f1)
(br 81
(br 141
(k 7 11 0xa7059428ea9b3441c438a1cb3808849f25b9f5a2b50b55b8b57c83ec4491568538654c96b5580891195350733ead5a2bf20629d171d5fe7c8a097e7512653dfe554b3122bf25e9b5ba14a51665fad602295a2f1)
(k 7 11 0x404222978c96a2457e46501345e30301ee3268d1623131e21ef1189a6c8892309d88c647fafc2457e68bc6072b1e21c5070fa5ace45294fa287d5ac46322d4f11e29b2fe024247f8bf4668a84c455a4d488a948d2fc5293a1cc9ca1c1950eb79bad42d4a55bbc5a30b))
(br 89
(k 7 11 0x25e83c9c26d7e2642dde29b9189b973113c616f711e4e9194a5924a49d5f846623455a853cf51927a5fadde30310a3e457df285989095047b8859ec455a2b49e88f45dee85808ab8ea40d6e7ccc4428e61cd22ad10942c057e2142167a7bae43dcbf42c05e214a438e66bc4421478a3cfb3103990f3d2fd0a4cc056b1b)
(br 77
(k 5 8 0x99a36bf23278bdc9998e08c9f68a5fc45ee073aa87398b263713)
(k 7 12 0x7b1e241cd73d19225e33130b94295a8396ebf202202ad6489ec45079190714e6896b1118ea893b138c8ad34501425292744296e0fa8cc255ab95f8d178cec3c6223c65e3c45ccbcf215d9faa319898b93c5ee0b983a1448a645cab42e4b6b75fcac404d15a9012123dd4380ab5924f4b9345e2344789a3430a0a154e1ccd12d56f310852455a4c81657285264ada096a68d557f1b))))))
(br 154
(br 136
(br 133
(k 6 12 0xb340ca35fcc44a97e2fd5a80a6428d7ed1212212832cd0e465013454a46cf71624aaedaeb50ad404e658d130899fe8ccb55a80d2d0625b136390903b92ead23e5b135d84b55b130ad89acdeefb)
(br 88
(k 6 12 0x4c56abb1fe6b91b3c52235d1b98bec0ea9c92303122f7898bb34ca37f9036bc645f8ff26da63dc9b3fcd711935dee9117f097dab45f946425762edf6d11664e5a6b9)
(br 151
(k 7 11 0x1091ae2ecd13242b566bf84c6c3456a6491b5fc4c53a0256844a4d015a9e2424b95fc0c23626e6309448992370956856c2572d31368187325ca7c0c438ce4d95a98b4d724f48dab4d120669ae61234c4a95a244ad5cc0c2b5263254f1b89849bdc972edaefb)
(br 79
(k 6 8 0xf127a6497e7bc6c49e022fd3d2568dab612d3176425a64c50935e3608f56b4d0935deefb0a5a9c3de76fb528ad8491b16a7dbddae3ed7303)
(br 61
(br 160
(k 6 10 0xb32b48da6c34d7e9e95b092363ddf6d7206206fb5987da6cad69ae4245ee10353a243ddf6953441a681bece6ada28adb2456d93775ac488b7399ef5f8d881bec81a5c56b4d7313)
(k 7 10 0x48c04649a225df63ed3612a56bed231319240cf725df6d70f1819a61af1b2270329ef17dae42fcfb07956b4d7212efb68c248d8bf3245f992f7898d71ae53a12c93c60640489ab45cc5c4f55b09698a71222b572d31035cb1c6397297113699138190944cd78d9cc1555a25447ab522848976bbddf777))
(br 25
(k 7 11 0x31c8f898ad8d8ad7da1c34e567d844c263611256a3c3debf1b89a6c24ebb818d31e2a3959f619331464a34f4f78d88f09b64976c715a5d849aa37764c6e26a52065d9f626e36d714e4d96612703226c77d8a5136852263cab5a6b9)
(k 6 9 0x26c4db4c5692abb0d3a59762ecf77dacc17f134d97624e8f3ed1315b1b5989b14a89272b917e46d2789ab5a76b09eab5a61ef134d8955d84b9ee8f10e46e266b91b39ab5f663)))))))
(br 132
(k 7 12 0x6897e4065a176818cc2c818b510656c66162b5a61ee097479071951c2c23d5ad3abb04345375d8ad2e5a6176b315aa30d1969f7131460ca9b608c756c66172f09b35d823ecd71665d9f66989f5fcc42ecd360c651210abf3ecd35c8c90a360b4c39839a45a664a32b317664b5cfb5687307351885a8cd75dad451afc2b49f398d75dbeda31b)
(k 6 9 0x8c973030d12369b988b75cc2c246321a30b5b8951f69b172d328c3ed174a9a2bb8dbfc7d8a3698fb34e321a651a349f4be4649c52bdc7f972d38b85dadca30bb16aa37f8bb6bcb45a9726bc0e1701)))
(br 136
(br 90
(k 6 11 0x4c4d11772f0c92ee8b0b04fa165dc6446e4f0159844e16a368a9417679479123ec27cfabb68c24699762247d976951467d808bb12aa385bfc5984aa6485a3d76d7)
(br 82
(k 7 11 0x28c78acc31d1b649e2bb2364f5125c8b328d5ad30b912a43b1d5a608c734c6bbdd1e304ad1af018dbec4d8f18d976464b908d9f5361cd76ad6983a9ccf71369712ebb1722ec970669d9cd5ad37dcbc3c6365d8972edf62123ddf6ad69a7c4b9e20e6bb25c8d98e4bc04ad4ca1244da211e56847d2d06970e647b1c8989797aedf70b)
(br 74
(k 7 10 0x688bf3243da5e269b025e17314d90b7f92f1ee4e9ec68c2e26a31460f6f78986b89989bde16244a09328bafc5cbc636b310b3c506167171fe996489b3fcd744d2ebb14b264f1398568f159a45ee1069b638ad1ec26c63a455a834b8d725c3e5fe59a0d76fb)
(br 162
(k 7 11 0xd33d96e9b28c538d34f94719176d11361edf669ae45da1645ca09f5a6176917dab442cbb3ee621469b0fb39afc89a2e27df7193e8b33ec4e9553db4d720b389a36167135dd3c858d325e27091af170d34b93631c859cd06fb569d4699f6212d33ed0b4187b46c1f6269b0f2b322ed342c4d89710b4b9e506fb568fb1f685a5dae65)
(k 7 10 0xd3809ae9912f5191b59d3cd1166568a925cfa10b39ab5fe20d0112e6390e7bab5362a4568ad7ba5dae12e25c93399ed72fb113519665d9a68590111e7d1a635c39b4cc73dae48d98e6b9fe5cab5f675)))))
(br 124
(k 6 9 0xff5d8ff7dc7c42456bfcd75d82b5aebb7d89569c5c4255a424d75b8bb15aa37fc2c8095a6892a080b4d465f8a32652b314d89b2fc5fa8c5fa244cd1751a54ad0bf28d6a7dc05ff1b)
(br 128
(k 7 10 0x47c9da3e8496ad30d360bec4a97e6994628d6a08a952fc8712a5fd35f71b0d328dfe2e45c936d38385295a60a6cd31f65aacc534a5a79553445996aa5939fea38dc8c3fd5a304b712f39a46c71e26497e68c6d36598296626b8b57fa5576264b508315a9752c2415a5fd361241cbf5abfd470b)
(br 132
(k 7 10 0x344569a30b1a61293fd5ad31a212ea556c2d46c12261674b17329296ff69868a049da268f4a45195aff5dc1c5d9613063212eb75c90b3ec69d2c48982bb2162776747d762eda634c972edf6a5568fb0ca2dca69ae8f5aaeda32f)
(k 7 11 0x11b1a248d360d32ee327d0bb34d2398a54d1528d35cc1c599a225434547232dc5da365b8a69f4a093295106d151a96622dd730b02969b1b42d4623685a8e3234cb75c8bb1771b26483936267075d9074cca745e3685a8d2aff))))))))
(br 90
(br 142
(br 120
(br 101
(br 127
(k 6 10 0x103202126b99e89d285a25d24e284a1a3e9d819311333d8da1c46542b1093a4e3624e8722e06bf13a01f5533d8dd5d273390346d0e40c808899ec6daea3)
(br 107
(k 6 9 0x2562aa875c9551ee51cae6228ca9256a1928f78c84d68654a24274a946ae47d9ec0c939eea1810d2f3f9193f1259fbde061d48d28453c44cf4de991eeab28e3701)
(k 7 10 0x7c913254643de330b12527b432fd121b4fa195192fd430308fd0d16495439384c95464a2e060999f86597c0dee48637012162849d81b444b97e4385f93d46a149f86793833a4c878d976021749d0ba9717e750ea4f45d4685d4baac5553a8781849cad1b04bacc2c2588725c2ae8e8f2ec0c49c45eeb9)))
(br 81
(k 7 11 0x2023dcd155c8c3fcd75dcac4392b6b8d71af2b2ad3a35def032321f57e508874e5a30b1ae0a598aa45fbe4fa40ca797eff3e5254f51207fd3eaa870ba7fb5d4235c5569e9ec844c9764792b2246552aa60216e9bc2d0112381b5da31b)
(br 93
(k 5 8 0xd768a5e1af033fe7a5d2c44bd427f8509130309e9be37016ba64418696893311658c0daeb7)
(br 129
(k 7 10 0xa945c944588baaae429d7229cbf498c94fc7ba956627e52a9cd72be2969e29ea5556def745c6c6b8bf35e021ee43acc4f566d74492b22c45cbc499671b50a64358a93451b438b97b8873dd6612e6b9746bbdcb1458d113d8d959445eeb955a3c688a12fcd18d95621ca190ebf17e2a4714385d52b4414ad190b5d16b7)
(k 6 10 0x24e294b9859112e5ee08980b5c4591ed12429e91e48c9323deeb98daac888f78582173144a03214f429443a3d120ab42a969e4067af72fe36b3)))))
(br 132
(br 129
(k 7 14 0xab65c04ad24246d07808889429d06988a0250c6c3492b88942ff2e57f550b12e48dc048da850a2cca14c88da0f012851e1ef554f423def0128441d1e46eab2156b4c4450746c8e55d070932c887598a49d499479af1b0899ec455a132a4c6d4212652c1d115c8c911e24ca55cc1c264d643859518995fc6e03410b19d8a52fd962846595647ac64a17f3b83c64518b74684788f2ad6f2532c9dc1e32d1)
(br 93
(br 141
(k 7 11 0x49d7f550a1aa86b966892e67a80858942852643197e51966ada4d04224ad2e4a19a8b32e6b1a8c2b499809ce9228459b5c17526b9101b18b92b6de7390cdc5691e2656627c9323c3b9f27f50b4c235461cc5f8f239a4cb9ac623cba3988d6ba8e6ed1)
(k 7 12 0x2952723c939cc52ae48b91e132b323e5ed313d5697208f2dcfa9328da22ac8f35e4a35c23ca13466f6334e5e24c68a3cff11e509a6b983cac146d15b8a32e451b4622344bf58e4b0b27a1feb76891924268ae65e3e41d51e39b464b33))
(br 105
(k 6 12 0xad23e7a5fc6c05ca42ad88a5e8f9d852a3cb99588f5585692f50a4c5c95a8d16650a1c568ad97a7a8f8dc9c1359ec443dd1f259d8ab14a8f222b9958ad2e45197f011fe52a863685)
(br 101
(br 147
(k 7 11 0x8f10e52a74ab26e558bf282f7484b258c5c8d27f68a4c4393d4852664956b31419e97e90957689cc3fd53418a9bdd263fc92d4d472b126126b95293d495194793768ccc558bf19d2626e875992f06d4793759a1c49afce64dcb31649bb45471b)
(k 7 10 0x4bd37242389a3330ff24e5651823d4639cdcb99986baacb92425887d24c8e64cddee26f212c449afe368514a958a56882e5262233735d472b1470b9f8591470b142929af2b7b9250a1529ae5c964389cc3494a4391f39b466697))
(k 6 11 0x35dee24af7599251a2730438e7351664a9751c2c554d75582b66e872fd66155399aeab28c90a821ac24ca1b6a1ca39b97eb3428932aa6b9cc505019e97eb320215b3d0b301a0953aa93768a8e4f1b)))))
(br 128
(br 141
(br 66
(k 7 15 0x591af4911a17253c8d37156b3529032cd236b9ac458451b59624753598b369a1c439ae2ec932ce6e1566514f4595659a9e472f1164f8599564dd1ea52c815a5096c5d9f91e870b79ba46d708f1ccb2a5549f2a31ae498b724d9628288a46b935d562848f2942a45919646d7518294d755d0566f70a124ccb0d650b4cb34388d24d72bf15a0b9499febfaa851966a524c51ade6e1ae6529c9e9559fbfe4721)
(br 55
(k 7 12 0x23c6bbdc4c93d47b4c2b4999e97eb30ad7c9662c9a2a3246264ad4996621c8f69835aac43acc21d1ed39e8b35f9552945c9aeab7b82b67e47a1c59a9546a91232664232dee2cd462775f14214e652854aaad3d270a33e942478cb3f4388b6bc0c479ae5985ba9499358ad294b935e4215ab95f8a929546bb)
(k 7 11 0x24d0f030ad598ad559fc978992b642730ad26642bb0ad90b4c5982b4c6877c9a20ba4cb5c3e95a8754a8c6b8b723cad438b7116cb5287914252a2c57cd34dcba8f0e256a35761ee519d456a3434d5f4dcba2b51a3dca352a3c1c54669a1d524327a5f8735189323c5d5c8cb11647aac1c51aa36b8730b35492381a2c1ce6ea3156598cb2acb37b9234dcab51c954a59)))
(br 129
(k 7 10 0x499467917e838d75b9968b34c7b90b1eecb438a327e8726aa9bde324eda68f06b97946484a345850d115ba9cf224acb7baac698459672324ca5428528ea85888f7286ab2ec4851ed35692f2fc870ea52a2c3a8ba8888552bdd96b9)
(br 123
(k 5 8 0x56ae488a4a51b5d572309323c24e57075cb4c20cd755907445722ac49ae656cb)
(br 147
(k 6 10 0xb91110d73294f2f91aac8394a44572bb146979434aca1a5a73a2896b5d5608d5fcb410a934ba4648d7e675c888a8d230a951d0dfecb092ced0e41c5fc4572d3)
(k 7 11 0xbb02352ecb5c9a62e576bf21612e222a943c2d1e09bb46af0b398d7559231772b10e284ad9a8b220ecb2fcad54c2dfea30975b9726b96685891ae4ff6592b08727eff96c2c559ff23518ff2572f2570726e558ab265ae0baad5cd0d760ad5cc1da721)))))
(br 124
(k 7 11 0x11ed30a759842a9da71b11141ca1699960b38397f3119659a24a1152889426589390a6559ab441e6250b4e3687099aec5dc6e4246cd332cbb5082fd471b2ec9fa36cb23665a842fe362fda646d967d989a2ff)
(br 104
(k 7 12 0xab4de16a302ea42935c8d72e61644dfebb0ff5d8b1286ff65c9c5d88f559132fd262ac549ae8b17e588b16baec7328e171b12e12e7517e5392eb745845bfcb92751b2b52646d46274ad11625cea52adc4592ecb10e8f2188b27452a3cab13d4788765bfc3e88f28d4a6bc6cde05b9f516ff2ac28cfa9d0a322c5b3e8791167d8ca3d6303)
(br 92
(k 7 11 0x152931662a5261b4a9559a45da362ccd37b8d348e06a59e8972ac54a4c7506d20a96aa8511b3dc7bc4d56216f75985d5d89ac66062ec3ea947569a3c7ba568d92746d033dd560ba9717e2ea4d7623c1a6425f9ee9369ab425cff9f84397f55938a98d89d25c8f0ea8b26a878195d2aaa91531b216b31278c875a0c0deecb)
(br 86
(k 7 11 0x23c6d2a454c6c23c9d818f711e4ea6ea38589aa3e9d1ef37658692a4a332cb312381cf63687065bde6e2cc47aeca31665d9473d8d844d2e47bdd56d714634c95c0d1b5f881a3735898bb42d1b40c49b4c8590e8f17681946d7908bb4ac959a7031572f8ab5bc6e7a16751c2c9fc4c5f946498d71b4a9378d79ac0e32ff)
(br 140
(k 6 10 0x22615d439947d51c2c91c9c5586baae261aeab1af3785bdc4e91e24cbf1f423d273507d1951669aa68b0312751a164fe262fccb14632c8b54b5c2c5528f0b19591e519f606ff)
(k 7 12 0x1135dbfc2ee6b1b0ab918ab898a98dbdc9a8b3236d791c0c206ffae913156519771b1ff039a8a55482fe06ff1ee25685a8d1334d037f8a32cc7bb2c37962bf8daa4fb311a61670b0da54a16cb1526baadee4d422553452ae0725)))))))))
(br 150
(br 124
(br 127
(k 7 11 0xa3146cb34cbb0a5a2260c6ce644455c2d2e1430b20e41e971b5184144483a22695dab41271b17e997d956132955d85da65a62730b46c4a8a942cfb2b1421752abb518bb28ca11922657643a548d88341d467d65cc490a3e698a5c45f62b44aaec8395aa385856c84951128395aa3262bf8d8cb222fb34c499a62b5471b4394b020e174b83a8cfb01)
(k 6 10 0x12b2b66ea3106648a356a1c7d8751ee51a3c64aaa68a0596102cb065cdd5afb43a5c204ab23da7272ec28d82989122ac859f71114b7db055a15aa332cfb15a5f93351aeda273))
(br 136
(br 92
(k 7 12 0x2947527c7324c24e6da1a26ab11b42e0249d393a8f749d3eb30da4996642e263a92f27c95a0e50da30b2eaec529414bd52274ea0ea36aad76d313e1d493a7d5629cab69b0412a7349cf70d2975588f0ba951d43a8d2935d8978d29369ab42a4439b6026b9762a4ea12ea509e5553a549d45592e49ab44592ed710749aee5e101599564bc9c59bdca1966bb2b8a91cc39b5cf71ae9711e4baee16cb)
(br 107
(k 7 12 0x3ed2342c9da5620c732edf6166f785cdc152a0d0d2b658f72edf62ee261a2832ee168f19616ccb5196328c2655a4ac4d76ff0e654842e868f65845a94952b42a51639a65661124aa654614a8b2548f28c4492a56a65771b11e518990de79097979ee51996021ef0b203350b734a126d448692629926a1a49f4bec25d4a9432dca368843097859bc1e52a44d141ee6f4492e6910b44c255aab)
(br 127
(k 7 11 0x2548332c4aaec5fb4ca18649f67a196a517628d96699f6020a334cfaa91929598d045191b3ec98aaad32ed7e2ec5da8d2a2ac46d2655b4c5949da56aabb11b498930834b92675b2bed5a6915244ca32a5121464b8a3a5a0cc9132bb4a91311e3ea8e32176952fc478faa3808ab11321cea1a55697095aaaec2cea93ea8d5b0b)
(br 132
(k 6 10 0x7da568593e4ad76811372ac8fa59f62632725e5623c7d5da2442c24c834bbed0e099a5b4c479671322634e5efb157aac2ce6ad0fb42d061a55a4f8478a3409f576d1)
(k 7 11 0x42d3912ac921646d6625f1b7dab4a2a360d328cb67da751b3485197745859f49590b4194510b65cdd311a64dd1b59c64fa276d3145a0b2cfb10b51cac478f765b249ba362630b65aed123ec42d5225cbb16f1b3de76157410ca27cbe4ecb20e448bb9d8b0b2ca0c6e4eb38091b2967b8ab0facb93c04505967d94b85a0c51a7da2a5)))))
(br 132
(br 133
(k 6 9 0x304b7202a30a6b44ad519cc60899305062e489ab5562fcad5186ba6480a56a50fa39b2596971322b4810ff41946a13456e1426897468ab49997865946a53264abb)
(k 7 11 0x1aeab93a0f1314b8395a2b4c915727262a5a265f9cd82d30a5959ae2b592cb052993616584091f331a2b70d799b2cad14299978991425ca94c983aec568bf17ed36082c8468d333908a140aee0e1474b0ad17f013994727095d8e82534a3a9aed96ff))
(k 7 11 0xa32cd3232cab64c6c35d2755865aa45ba0e7bcec2cca354b5c65947278da9465a6ab9083a8e821967320c6593283ace762b425d97355c852d3264c6c295354caedaf0b0cb2b8fb176cb468972ec4394aa3858d308728d962aca369c7c5d95750d0751c2c4394b5197e52846a1c5492b31295331ba08568734ac6cbb18256b4c1ce36506962167348e42264ad43b2d92ff))))
(br 107
(br 136
(k 7 12 0x1eeab3c4909ee257034792b5184adf72116655bdcb1369031ee81c2c859ee819dc93a072b4a90b40da34d20615650d9659bdc2b8d258c0cca2acbb40da21a434a8af13dc1a5e22c68b034acf442c4fbed1e40d522c52a48cfb1dc3edef19206919f73d409271f64f596f79b84597620deefb0cb28d622c67a28ccb7bc0de27d14649c4fa170339842532bb478bb4fd2742447bdd56ad)
(k 7 11 0x26566254b165852a7c692c5470301f636c90b328e36a59ec04559762ed27059946a59ec6e03171566894227c97284d12e8a13453a0a13bd341ce6aad4c855a741dc7d23d76558ab68d3562274ad64a030b))
(br 82
(k 7 11 0x649f4892cca113e95b44508ab28da2284d14f87d5dd3413e64ace0e4acc981859aec2cdeefb8bbc454902858bb3dc1564f9ad671b11b59c9d239ec042033d274ca1ef4128b2f25664a7512256cb0fb146b3202cb40869c0d534524e7b841bdd2765cdcf13e8ab21681d347ba073d12b818a38588312e81a4f2b65a75a311)
(br 132
(br 124
(k 7 11 0x28465b442fc51d2da2731f6146d139a743dca3858f74cd4b65849a5df624cb328c3fa84c18d847d2d371768da175512664bec89a167d869a5c4428cd23eca33ab0434b44e6ad1624081d5474b34cfba390b3ec47b4d3e28cb1127518834bb0449d469d95810ec147b4cb312ecb6489ba36978baa108da6e7551b055a7d)
(k 7 11 0x50a743453a730b356880ab4e615a73a6a6420d3a27c8193f4d14d40aecfab10813e89a841909cd5ac91f68591e27cc99e885a06d14e847c0c97a06cb2962cc937b92f23e06fb0cb2cdee51a070b5685d13e6d21617f034fa745da24818a31469d85b4425f3b69a264be061b469a7c9a8db2f7d851d5e16ad398b10fb40d0b41a5642cfb40d3e52c734dd2b5da04fb11))
(k 7 11 0x1933d2167da749da362ce160d3033dd1b7dab42a4950f7859628f16285a068a0b328cd25896c34962fb42d3a8d9f4236d33ed3a0c1479674b42c99bec2a546504a159c6d5a28d333dcd323c42d2b518b37b88f69d140b618e56a3a583acada62b5f69d0a33a8c10eb4134e56648a3284c156c6cfaf9))))))
(br 86
(br 142
(br 132
(br 105
(br 141
(k 7 10 0x206525774549458a94324f21ccbb909468f149a2a6a2c64a5254aa109939a221ce6a4d525215922434916248cf54ab31929a95753c55cf273073bbabea7aee4227b275189390a90d3c3ea4e42a7d624ec7fd3c9f126469cd7f55)
(k 7 11 0xc9093a4d14276971ccbb8c8a1063ace76b1a4a94136a195cd415581a3f3d9d864a3c484b128eaaab14a27647aab1c2eae657111763dc23cc623ca149d14478c72c542a50499948f31c8e26c9323cc77bd5657071ee4bd5624e97c0d761625f94647162324a5639f47b9928f055a6c7d5897e24cab7b89b97a865609959942bf25227c6d558911f58eb103eac6aa264b118ea550bde7725))
(br 129
(br 100
(k 6 9 0x1671b12f52aac52b1c5897f250ab2c54a928b19ac642770750a222367f8e655c4465956a15f8558d749cae4355)
(k 7 10 0x2cc5551b95c844b98ea327ab11222ce0232da2294ff0d32541d460a192c2c4b94252b2ca686992aadee14b4d277071a21f58e42d3b479572558c644f562a28b39a935496321770712250c6c658b332d3a2cc938d8cb7f956990e68d9562770746d26276732569daad6e2751b0852caae224451b24e2de56cb7f9a6aabf))
(br 141
(br 95
(k 6 12 0xd3554889d23491559cc49d6360c15f9091cd24689096471649ceaa93126bb142234214b269aaa8c92a6a09faa9a4c94283da44935d85556e69324e6b3)
(k 7 12 0x28a3fc8576930992964243962b30ea588ba45c5dd64de2ed26a30398a15dc85262aa85202ac8d24c94a792c56624c8f284acb5d4614ab30a14988559c84b112731eaa509aea3a0aac4856624c3c93536ace4e16227a6343b2cab10e931365091e55acd0a2cc368719acf52f1662ce021562790e13d265912641aac84e6c9))
(br 133
(k 7 10 0xc9428aaaacc939bdc50956a302454a5951a5c142a37f8730e6972ec9ba156e485012847b946ab1471952d3428e560737b976b31565f9a2a39bc4463946166657b8639335dac441966f728d4225c9accc6392e4cd76b10e628d334bbde320d2f725cbb5f8c72fd9325)
(br 101
(br 153
(k 6 9 0x732aa295a207348a9451b463297137496522c53aa11253e8909a45dac6aa50afc12737428e6274909cd2ec9)
(k 7 13 0x13d32cdd924195620d7e1922e97f634b8968ba972ac43a42c915564afce727192162bf13ac92aeaa4dcab509251425f99255d545f911649ccb2f72ec5897e13b55156a113a4964e3250a937b92112949afc5cd6392bdd2e25e58a8428526bf5d835e6e970d23fcfabf26e274ff3a93758a841fe854883ad554a224856baad472b))
(k 6 10 0x24d2d25aa3559555f8a11ae2c542a316f1f56319142bf928932c4499fea30fa50afe0e09318d43634665e4bc2c6325fc9666bb))))))
(br 128
(br 141
(k 7 11 0x45c9b9926985faa6822acd353869aa45d8d3549be2e68d143e54628d566997e21d932509b0fe63accbb508a731c8f11790a84a0acd562ac4f682b3166c764a9450566518a194159cdd56484b323492a86461bc39acd7e28cbf698f717f4117f2545d9285)
(br 129
(k 6 9 0xf72fc59b24d31ee69a3c5f8f2699ee484a3282539e42ce4af752aac4394a294b3918793dc504f27ba9556079979eeab648f769b1c919a62fca1aac9d956d3539232ada2b9)
(k 7 13 0x639665482ecd354d14a53e94e31c4399463a95a2a32fc444a5495465f8c7286ab91814348da2b94ba1c14ad155a8c7fafd9607d3a966a32fda7270a19b92b14363852d0da30b9685cd0ca32872714355966c79182354f4369c844b52b6580e6b355c964626a9945c558a123e569dc95a6f7)))
(br 124
(k 7 10 0x11751c6c9f87f8d9257bb2c45e36ab04bb2c4444cdff214caeeaa0971cd46cb146bb68cb47f8bb4fcf765a260a92ee9f551662cd6250c9636bf0ab156c73de261524cd0b5507f21563258d899a2ef710a92c6d96c9)
(br 104
(k 6 9 0x2ed270937f98e4e91f0312b4fd3b48e069706ba3d765182ee432b42d130e650cfe23cf31b7f9415544bae463a9606ab)
(br 146
(k 7 10 0x34c859966991e2aabf0a79db4c4ee2642ccb43c64c94e89125cc90b129676d363858a3cb31626d16259192324b389946a555c0c8589bc2ccb4b90b32d7e0b2638fa2651f3b6989dc0d0b1ae59c4c42d23599ae6d07514ede44d234996556f7)
(br 83
(k 7 10 0x28cab0792fd571b0a298f55918b995b4c9591b25610a938dd557e6492b4ee32126b924289a7abcc6caa876173552dceda6554a19cc44cb1369552ca44488554b26942ae44793d19313097216ab212ca955703)
(br 76
(k 6 10 0x32481d04282ab34cc936a947f98e2ec25cab85b1c4d9fed3908bf34cff93921324bf0c71cd565f9a6ff8d844cbf486367f9bc2ac9d649a621cff5fcd46492144d5669b1e0755)
(br 160
(k 7 10 0x85a26969a6ff10a2fcd37fc0c549a65fc6c93a0627ad38da94163031a6a98cd149398e2c69fc4dfe18eaba7f554b6164ac8fbfda644cabcf45fc2e36192295a655c84558c92ace7132fc2958e4d5fe4d4518735faa68b190a5639fe0e7578dcf6066f)
(k 6 10 0x12746c85a36f728a52c0cbb0f7968bb8ca5c818a95d90a2a45da1719a29272eca2c0c93a065910b32d3a206cb2ed727fd741c4eaa9aaafc938cb7b89d3fe061b44daa636c9)))))))))
(br 132
(br 124
(br 100
(k 5 8 0x85090962b38d9fcc71969709325cc72092731e222fc55c4d8246c639264bc4ce273)
(k 7 11 0xea554d132b2c28e220eaa360c2c8593a1770b638a3236b30fe24c42a8c49a5c499fccacb9ba8485a3658849cad0b7b87335d461472b08f9cd470b96aac858738d88db2cfa46ca317655c4d42039bdd563de534b1770b12239c6d66bf08526e738d88324ccb0a99cd974b091399ae60963334b88744c3e9361ed0e97226439cd8e51cc726c63a8e730fe4991e558389949139b5d76fb))
(br 136
(br 100
(k 6 9 0xe6cb44c95a160e69b1ae2caae26971661ce26c71264bc97d14e61f495887659644bce643bed3a14efb2cc59558979cc8763c0c52c63cece6174599f673978734f855a7d62d3)
(br 105
(k 6 10 0x6589d1c7b8ba26c8f25ce74b127399ee63cec2971f3ec23cea528911cd32b33285598f5d4865b2f29651852a3cfb28d821cd7e9f18e5583e9667dbdccab1)
(br 125
(k 7 12 0xbf3dc8193f4edee639ec7ba7c3dcbb40d572f07b898c74383db1ca513b4dce647956697b85da3c4b976ab31d6208af72fc9bc844fd3790a6443a947b550c22ce9644ce620d134b90b4bd764ec7b63cb43994b658979cc43a5ecb81887113859cd8e16625cc7819ec9da6eb126a1552c8da7320e769bc2c59cbdee65)
(k 6 9 0x274730c751cac479af1310618f3b52e2623cc751c2caa8ca4bcb11aea3958a38592b0ea97c4c3dca3aa9666bc2e5aab256858ab195072660613a453e8ab2ec4c9634b0caaac0c7bc2d66bf))))
(br 148
(k 7 12 0xbf182fb0d1528d358d544887bbecd32fcda1467b9a67da44c13454a17e7d9a6529b47d9ae2fc26deefb38cd4d15899435d2e44d0334cfe3dcbf34cda1bd4734c3f90e3edaf351ae1a6974d9b45db456225cc719659bdc4ad62bb12b5890e24cb320deefb0b327dee09b369fc8358b4d4aa10735f96211b40d3e399c66a10343a84b2c9)
(br 100
(k 5 9 0x1625fd74216063f8e626cab4b87363c841cd8e0eb214bd64545013990325cc75897f35)
(br 154
(k 6 8 0x15505dd76b2a1122508ce80c647b976224912baa163bec2457e18efb4dd42991f62deab2feaa17663bec519073750848aac8325c4192e670874eafe32b1)
(k 7 12 0x12d17663a847b9463dc55a8eae242bb1824f9a263a8cb318e658c759976a11ee518bb31c59bdca396aac5d8ab1ccb3182837b89731caea450efbaca945f8bb166bf3ecca26e8d9fcc728c4dd3651a5c909a2bb508ab0f6a113ba4855a5cda2ad3741c669ab1))))))
(br 124
(br 107
(k 6 9 0x5dc2c4ccbb166f785a26a113385a26c90a39fa5a25abb8ba1613b274fe267baac898cb44e6625aab26696c2c96c5c4851e55c4d76fb)
(k 7 11 0x17e96aec0dec1519663dd01126accb5363dc589ee91558a3132b35f8b164c6c146a12ccc193a7e1cc5387313d6e1426f63966918d8a317655a842764e1563ed2dee24458a827d8dacd7e2ac0d23ea753655a5c1d47d4d956c70599cd36504c13ec6d9252cbb0ea4c90ec70c14b88714cc163ccc648a99cd4e1929b122ab63c6df713))
(br 136
(br 107
(k 6 8 0x1cd96f72330307f1ce06c91215d89309758d96737b88f81bec3ed76226b1a16bb96a4e42c12e48c65631348deeab)
(br 137
(br 123
(k 7 10 0x9b0b3a5c2c4d93a3e91947a5c1293dd2c4ec2d66bf1361669b58852e521f53ab323cf6d314a4d92d2987b244a5aa90b2c51e1a54528a9108f2ba94a5cb448a5a9959aac275666393f558a3a7eb32864e91f773494b50e1628b4703499652a2d2c57ce655afcc13d88f106c72ac13a7b9fc642168e23e7e18e83a199562fb)
(br 129
(k 7 9 0x4e8fa27566830e64e89d59afc3e8c759b241ece61f4b31ed3a2cd8e16cbb1ed1ed30539a4b12c8c759864cbc8f2cd4aab11e22491106874e95657ca1ddc36a8a1936710e5392f77a8cbce64ec41d0d8efb)
(k 7 11 0xc741cbf0ab26d8ec911ed31824e8a59f9766993b50d3f27e87286609a69fa958efb0bf5d8a5d15a62cd8e0ab1f48fb3a5c47956bb08f4b95659b1e1652c4793ad311e45d56bb2ca2cc9b85b1df72d04db24d363a8b27)))
(br 147
(k 7 11 0x12e28cb15597e912947d41c4b9ee25cc92fc6497f43398972fcc94e8b30732cbdd56cb07b5197e5893b13a7b0b259aadee28cb10fa599622c676f74d92b08f11f3b4d8b355bdd4ad30b13dd062757e2fcf72c5a62c5550f658c6459d055634c69b1c0b341909ee324b397aad4b03)
(k 7 10 0x2cd8ec90504ceb363bec3998ed30cb106fb2ce9612a2caad76698fb1567d9670b63cb47d992698d339897166fb324c134e5225e58b4d8e2550b0fe39cbd57030979cd9625c32a469b0ca931622c52a4fa0df6164fb2aa96c2d562ac59136c70e647a7c4dac5a6f7))))
(k 5 9 0x9585a42157215da06484ab07f1cd2ac98d8cb3ec36aadee23659aae4ea5)))))
(br 136
(br 104
(k 6 9 0x22c47a7563030a348e06206b965a5c8da0625d9625d6e2872128296c4c5041ad5244ce72d44add8e11b40e820e6358f65a8912d35b1d46ab)
(br 92
(k 7 10 0x48c9340c5391b40cf745accbb08c9e30345891adc8f44d365d8819ee4b4fb4f1ef41425969724e5d8bb8d891adccb2268f7b83cadc6b9662cd6e40d1ef74589722d1b05bc8cb303538f70858d97681cf612ab15553a1248c4744c83a46b120ef7a09e23dc2ca9c1bc8b0de45cedef410519ec251ed3)
(br 128
(k 6 8 0x40cb3146bb17663a5c5d8a94956640c81b1c54c6e5e1968dacdeec90f24dcc90db418d8cb0c981c9481a36a7978cb5182cd6f2340c2ccda5485ba6ccba7c6deeab)
(br 140
(k 7 11 0x11e65c0c65bdc51885bdd361530365891a16f71569dc0d67250b37885b8f127f234dd670b7b8cb1e2b381a2c698b32de06a71466397678a4e2cc55c4c378b345c2dee08b29d0629d573516e6f0de5594ec781a24819a640cd3598f12a4bb1a678acd463dc4bc0d6e7d)
(k 7 11 0xf74d93b59976d3206c91665dbc47f859b4dee818a934e37311468d851d060623681d3c91a26819358dd05ee14f232127ba0608f21307352a637419e8a0c0c91859166a9a0bde4a1162648b55bdc8d8b37b9773d2072564881bdde289)))))
(br 120
(br 146
(k 6 9 0xf708923c9b7baccbb0de558da688b37bc6c345565d868aad6e2dc2dc8f4493519636b37b8b323c22d1e7d11e5ba85622ec8dacc63b454703)
(br 141
(k 7 11 0xb714f5da6459a14136f759881c84b32dd4240d2f14f818c9a68b72ecb34cc842828526566f744cc422c9bbde16506062ac9b2068b5b90b2822ae9f03206f742ae4282f75596622c459666f26d6e2cd462dcbb2cc548da9b4c85b8a72dcc955cbc5b84ac8aab5c84dd0566f722ea7835ca129d574fa6829d574faac850b0125e20697a2d6e22546d1)
(k 7 11 0xd163a64d32ec2aa555315da853268c0c3dc90868cbe7e1664dd35eeab80901176a12e463811e5a731ac8351b441fe80c85124ccab2cc639ee99a2d72266c7242bb50855b1c1a50644a8da34d858f70a1a647bd051331044d0d16b92830114f1925e05d90d352f4588351b4606b7)))
(br 128
(br 85
(br 141
(k 7 13 0x22426552731fc911326d08a598b72ce469b91735cc764a1417245166649650a7908b5b91e234911cc8b2068f32cba31d322cc5554f53c8cc942cbc2ec732346b94e59a2ccb1523fa3cba2128b1fc50aec98a8650966c74c84dd3d5510927cdc18f4f53c8d0b212829288b4956e49459a45963245086b9668b2c88f284b336953414285091ec931c4dacd32f7096b1da26b91ea3)
(k 7 11 0xa30ff344c791c8410ab926e46f70f7a0c0c3454618f2390a0743068adc968d19fa4e7ba664629cd10a1639669916653b26072f2864252149d2e12ed1426065189920695d35eecb0bb95a1632e4e16e64cbe06206d15184ad9649d1959c0c599462cc9b5bc8def25))
(br 100
(k 6 9 0x1ee818f74c91e24b2342d8e17492aa4458e640d8e99137ab88f3de82858dacc40d8e2cd2f4863613790c1d2f1364852f59c6d32bb1163dd1e1131b399272431b3fd76cb)
(k 7 11 0x2647b98e858dacc1265d8d8852869990aec65a4e0bacb23663a6446d9646d332f5d90b10953572cb4bcb44954641d25858bb49ca33dd96514c71725169acb41c4798f2581c6481845b2ca326c4da14a18d84dc6d6610726d66a163850c6c4d966b710a40d1640d274bb2d7323)))
(br 104
(k 5 6 0x2c5032ac558ab81adc8c885c656e46cb755a8c28d625090329ab94b956cb)
(br 80
(k 7 10 0x5d966d32dc24cb39b859a644da15a71b12e4bd7681b2c5da061ee8569c1c85a069582c656852434d658852c440cbb4c90b218d890aec63c0c4853242b4e0f5520640cbb5b845bdd971923269895a66bb40c5988397576d397855a6eb3166d37b85d9973711f1934d6325)
(k 6 11 0x282b38d8359ee7328d96ab324d30ae90ab1699932510732cc210b59c9492b2d22216496068f106cb58c6440ca0a42cb4b88da06b732d56162851621852147c1da6b9))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 119 (by decide) [103] [106, 121] (by decide) OMA.W315FirstRed.r_bits119 OMA.W315FirstRed.b_bits119
      OMA.W315FirstRed.closed119 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
