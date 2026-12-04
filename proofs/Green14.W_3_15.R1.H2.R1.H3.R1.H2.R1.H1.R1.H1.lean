import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1`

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

def rootR113 : Nat := 0x21400000000000000000000000000
def rootB113 : Nat := 0x200000000000000000000000001e000000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 108 ∨ x.val = 113 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 < x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 91
(br 139
(br 130
(br 117
(br 80
(br 55
(br 114
(k 6 9 0x14f13d489eca295f8e8aa4f5221fc9728cfb3723a4cd2b3995f3d956a70e65354f4289ba9e7d4bb2c57e7a4ccfab9)
(k 7 10 0x12b244ada7e0fe4ecf6bec905ca8c2aed64f9791d32481a467e7714f4e4ce28cb93a87b1ccafaa33d1dca38e839cf49d1f592810b9a494514e7d12eb99c833a14979584d27a7d648a32be730e69d0a78ca422bf1b58d3fa4a14afa5e3ab310a4b83ca5cd623ce61ce46134489742167e7d3d8a48cb9e8915cd7c2e4911f6e2505459595f12eb109b418ed6cc69f))
(br 66
(k 7 10 0x145afa673d4844fd334748edec7b91d72d7e7a14eab86ce49faae4f67213aa9a29632746493e33cfe9b1909f23c6b29c649451553e4d9e864cf53a4fc53a8cb311e979734dcab9f9dcaf92e9f8e89ca444e55d9fc761b49)
(k 7 10 0x2931d1228689a58ce5469194ed3423a9d3970213aafd2519a2cf416b498e8812467a5c47f2ad5f86ce42e8fa11e59959221225d1f440a759223c81274319f448a35ca25a95d7c3fc8c2ea5d3f610e64f872bfd0e12f729cc9d4784d524872e52eb1)))
(br 71
(k 7 12 0x16a4e9527b13d435194eede4e69e730e60599e8a927633330a94ecacf62745493ab531d7c3956a0e258c74913249593f8c8639eb953a5142cc950d3a4f55496c23236b94815a84890ab10b13e9d238ad53e3d42c4919fc0c1e4fa24512233334bd4f28a7aa7b5f2c9cd3a6f11a3a4715a8e55483690aa948aac59902589762244eb142c67695bd4409f5922332b7292297)
(br 98
(k 5 7 0x16697059d0512468468debd48a8c40992494a34892e9d)
(br 89
(k 7 10 0x7f1524bd620ca3eac495ae50a44a8c13471075a797d621bd72971ea9287925c4b9be564f5415443f859379cc37a263a9d10a2e6be648496069d17a4f46358a14de0711e4e69d0793987d42ac5a61347d224699d2710792fac43eae52e9f)
(br 92
(k 6 8 0x1567f0fe8d27c5192e25c8d4f9ac488e55192e0e68d1bc1e4e537a12974f9f4282e51747d4b8b0a5a5d13f9ea727d488a907383a7d1ae9)
(k 7 12 0x7f9ddd23fcfa9d0e5204fa4e9529713a2c49d3884ba745d90ab13ea7c4693a1bc40962f504fa153a58c64fa17a850399467d5aa0488aa40e69f4290eb109f9bd62918689f0d3409529d09f8df3372a349ca260fea99fa45d2a71ea2752513af53595d164ae96a4e9bc14e815a93b1913af53e84ba069d0b248aa48eaf5d2103610bd8e93e5dd451115154a461a89))))))
(br 122
(br 93
(k 5 10 0x25b4144b142a2891f53e4b4da2a2897c89f62a4423c3d9f53e4bac4a49621b489a886d23642a9)
(br 129
(k 7 10 0x2a49d2429709da7a8f5492e830ab8f83693b25b1a44418b31f24b8d92546d3b3d9969f0da24492a5cfac908f58942545414493d11f3b4b8b91461952eb12849d5982cca1a0883a8cec5c93a23d62509ee7f1d)
(br 123
(k 7 10 0x6f534214f73f080cf53b230b613a7d3d9969708f20cbf58856e8261149546b685448428bf9d9ee7e1844ad3d418f6853027391856e76634fd2e9f0cb1ed624fe42494539121b51e41d3450d6c3dcfea2a9)
(k 7 11 0x3e44492e7ccb49d92e7cc24549661435b4ec4e9f4c313e54ae4f60b1a4ac32d8584b95207d4bc76435b1025992e54cec1529196c2d473f0418d69f284fe5184e97c6f0a74893a5098c91966274f997e04e62844f64628e7e8113d918a13190d1627d0f6a19fa7c4e94550be42933d4f852592b151837d253d4e851d44a8cf542b34284697c6498ca3cfd531b))))
(br 92
(br 75
(k 7 11 0x25af707fb1a0220c917f9ec80c2c96b2c34d3f80acc2e91a1225d2363ea912d2e8fa1f43c96f23f677b9ae76266235ee79959969f1424ed025065a4e5418e89f8ff53e733d428b0cb48f9d235a7f3d2e826a049d9969f146418613dcfcfae5)
(br 81
(k 7 10 0x10a4d0309f5062165d2ba9ca067d488e51ff4347d0b3f03cd753e47d0254a243949f216818e84edd29e9018ea049a27c849a61be7e811019e93da0b94fa292ff10a34cfb015ec543a9020de69c7602b3)
(k 7 11 0x10a1f5432ccfe0f659a14979cc729667f5082c8de7f4fc6c091559ee7e23a505caa10f6658839da7e2a59c0c2a5064244fd14e62843fa7cd65585ea9c35a7c5063ea944bdc5488d5391b3948f87b74aa42f9525eaad22d3)))
(br 97
(k 6 10 0x1524e922508b524448a843f8af97e5939a76031b1124ed0b9fa5c4053a5082c92325cfa9d72891cec2245fa44b242c6d3e1230d2244fe7aa154bdc4494e2d44887d2451ac54f90d22552bb)
(br 127
(br 72
(k 6 11 0x7ba0683112d31ca40dd215ba8b95398698a8096c4b8509cc5b2242da5def2b054ccc9ec0dd2868549ca3f93b3d1ee3fc354228c9727b03629ec2a28929e1a27d8abb)
(br 62
(k 7 11 0x4283db95424053a1ed5b20c21603234fbdc3d9962329e9ed3a13e4093d729ed430311265842c053ad309f204f61069d9ee7e4062aa30a172909408a14fd3e970a31029727d6a10144a7c5867ea75e84b8674251a9f62962bb)
(k 7 12 0x1034247b84b9c4b199c3428c9f25c8f5a847c557a1653b01054a5e6625e06e9042632812670d5a97a2ed45549033a5014ea2499a2a3dc44c0caa27a46a7ca488d2767aa93968a224970539750256dca7b8ea842a450b95012c4396675b3d84250228552c917b0110d4b94e1ec9750b96760894ec0cd3658a7152893157687)))
(br 132
(k 6 11 0x1f43e80cb5fccd0273206394814b9f53a1669d0399d566a309d1b4e24ad2d2690e975881f5a64ba06b148ba417ea30cb2ed3ba0a5c2ed3e8d141aea74fa0f65da7d22c5)
(br 137
(k 6 8 0x1a69127e2729d122a9698a32ec9faf602285450a1405467d0bd80a7a2ecd386a45f3331393e939488a113a509f41f64a50a45f303)
(k 7 11 0x3dcbb53842d668151af420651a25029d1034491b21672a8d038aa0e32ca3206e54b84f50b1b40d66a110d72a0e59872a8499acd2eb109c9424bcf431672a8c94a695b4eea30d0a1314f623f03448a14bd25ee4ec58a5d33272d37484ea7c811768387b2ecab9f87d8aaf60291))))))))
(br 105
(br 127
(br 101
(k 6 10 0x56a944050254a8480a749ea127ca022861a9107ca1af72c552262f7528852047baa5428310a40840c74448fabb529014ea1c1f62a1e49d2457e46448c35621764e9f6429f)
(br 117
(k 7 10 0x21b492726489f86bdca8a32988c91f290b951d9e88527af922a475159eb966e1399ebe51d048916728ec3692a1222234d64f509091a4c35ee4dd4990839a7d62ad12e4887f25d5a1473d2629ec85cab9)
(br 93
(k 3 5 0x4692224258b952ead)
(br 157
(k 7 11 0x1129d284549428717e3dd129f0bd3957244a8c4351217aa32849f0d28caa6622fca9152a305d9aa862a8313a3250d4044194ae55096c4551914254c36721153e8e2b521a8927a86a853e25b312630927b154355a2b4a11724e942818093122b3d4344855a50c0480a429eae5ca7b)
(k 6 10 0x21290ae48e95a45543490b99ca422e442a862a4e5f33d1f2266832128aa42b972cc51913e2b6924e52d0b19eccd062b4f72c4e24e6270d0b95193e4e9392629c94599a154301)))))
(br 117
(br 132
(k 7 11 0x72cc472c3429dcae91225183a5cab91caad4b8b31cb31097959220fab92448d72ba50d37d3c294915391203ecdc9174b95721372448d74b955a7f1ee1627d12e3fab6622cc7f74838ab4b1868a50e23eac6329f)
(br 124
(k 7 9 0x2cc4893e368cb16aa7989f4339412353e2759253d3f96864cfc4893ef74be4a8909728e5627e54a9d224fc3428c6493d72a1e5e27a851f444e729107d9893f9eb2414f5f9eb94fe1ee97cc50d2da65865a14fa53cf53ea1)
(k 7 11 0x12e4bc7f50c744b5d29116650b2427ea93d8fe58ab44b8a73786f1622e5d27b9f88ca1a8ad4c568b0d3d432126e9fba4fe2842e5427f97b942b44f9f67a27e4a0be5694e9f9891d09192aa492a7dd212254a9c8928496cac57d4e1fd431d27e3fab45387129d3b3fa7e1af7)))
(br 124
(br 132
(k 4 6 0x226916489f5a9f4519764f8bb60931535930d)
(k 7 12 0x131434f74f455a9c1f48da7e1f593311769585dd4d3364c354e6f1014e94295931434a185afc929424b4979ee728cb9e9f43965e32e7aa198a942749180a4a055a7602a71224eafc2acbb3264e9c8c92825aaf437a368a8998883244c91965193b0114a4893b2525665cf4fa234429f410a7d279393f97f3d50855d233d0bf48d25330c92ed233f0fa2ae9fa9e652847d48ce61b13))
(br 128
(br 92
(k 7 10 0x1568d87d284b39dcf42ce76e9097284f617a8758d1355856898af556911ca4ad669737d7c1427f12242aae7a0fa1acf2972783d8d67f408a312242aad7b4f11a1ec748f27f509133dc40ba5223a4812cd2e1f41f4f6812cc8c922bd51cfc1e52e2054e23a812f54609740ccc40c7542bf)
(k 7 10 0xbd0c15fa744092720442acd7ea117a838bd6093d5154f0814e90b51cfcfb1308d6082ec893ea9ca30fa9f5a82fd66970b33c8649c4599e4e69f56c245e8f73a48eacaa0c4e7e274e5204157414fe26bd378f74245ec4cfe1430d13f93b94810851cc7f98af57e1ee5f8f250c753e91))
(br 123
(k 7 11 0x1f49289f56a9451e4a2a4a556c4c91ae48f92d4fcc41521073b4fc954a2a57220420c9192aa6268eba42fd9695825ed2918e8afb044753948cfe270d1d24ac1ed464b91d52ba460c3502149748ad98a1b3b246294a09f47398cad3f09)
(k 7 11 0x29e6f1fc53d733f11d4c62b0b2322fcfa4255a043a0ccb9ec75421f49123e588735fa5c8a8a8cf63aa15c8a11159bc4441c652527e8aae43da1624597270ad5289d92c4c3952e3954a4893b32d3e26f4d12e469133556c25d303))))))
(br 140
(br 117
(br 114
(k 6 11 0x5493a714344bba44fe0e0faa0a76422d4274f30313a5a8de4bc1e7a12e71196a511aa90e29d74a3c5185aba60e3a612a713d4bae48691d10a26f5326f5f37cf60625ae913f4295337cf60ea1)
(br 79
(k 7 11 0x13f27ea940c5ac7451b253925a4ccf24b44c5d33f8389fa85ea0fab14f49aba606192b13a6135f272839ea484e9848b32844d67e9cba6066f1ea868c984c8c7aa062e5fe4f4e9434f23a53a22458a84b9968b322490ae61297)
(k 7 11 0x27f0d1463bd2e435426709d2a4a125dea4dc9721ab127296ba5fe23c8d1d29784cac51851c354e478b52949d20659b05561d28110223cef59ac52e3d5032154929a5909d7f9517aa04544c19c89ea167f0d50c7447862aacb518aa53b8a723c29c7d518891f4c552a344798a974084790d23e7e8d54aec2c52e519524e850912a312e4b51eb10c55192d5154254c4dea3148f2ce12c9)))
(br 129
(br 122
(k 6 10 0x1d219eb6142a32fc32d3ee99fa34608a11428dba9623057e2a408f9da0d526d0f665a7dd34d05252eb1a88b144c50afe7e5254110236d45831d27e2848f146b3166bf8087b32d3e5463a9d)
(br 127
(k 6 9 0x9f29ac90bd9aa7a4269a8326a4ed5b4fe7a14d33a7e839ca3a7b13e3a53f1d2894e88352b2c528a524297304fabb)
(k 7 11 0x9d2844ea3c4e97abf18241cc150b94839821424e9ecbb3ec4c6093a13ea1156b33c8b35187d0de3fa848f8989fcec41a7dd20fa1cccb1e5433d3a5caa526a1372ce7b3f2fd0a07d47ccb4b9564ecab32d433d1824bafdcab911a2fd214e8bf728e918aa18bfaba766a286bf8e83ec844693abf11e2d5064eccb4fba69b09)))
(br 93
(k 6 13 0x10930461884a04e53ead489af48493e72a9410d1f56a893054623cc51f52e4b54a28c628fb212c53e43441cb5520c143a9c9f28d7aff061225212c53e2c5210ab20e4258cb552f5)
(br 147
(k 7 11 0x292a12fc9732c535d265c745494665b24479d22757e518bf3a52f2b17e2fd2e1bc37a8c23d625054d74a5e5656cbf25c25d625454225cab60c363a2ac32d527316632d7e9725655a8d92f508f4b91d5091d27e3ccf54a49497c7465cf53a0fa2ad0a10a7952cf44b8e6518ab9797f1d1565052b5fa75662745093a2b75f4b8851bd4b3d7288ea745fa8c5caad7b01)
(k 7 12 0x72a94c317f012c69d8c34ec4fd8d7e30c85d8dd240642f5162203072028f3dbfc44e020a6a632d4197f3b7f825c839d860c2d3b44d9244e572d7a89da17350bf7a9fe85095a76834087d599ca97849092e43eced1322644e1613e16d02972a676f502a4be839dbfe7ea31de166a52e5091ca4f96745059a967689cf440859d6ce627cbd14a8117eb342c74236122fe8a0b942cee7a8ea5e0333)))))
(br 145
(br 123
(br 85
(k 6 9 0x152f5101729dea50e53fae41fcef52c4c37880d9ca73f83fae42f4e5378e53fa457f270e5378bd0c5285f339324e53f850a4448ab4e525c729bddeeb)
(br 117
(k 7 11 0x2243d656222ad9e8e50d69f98a343d6920e6ad4fb249e9ca28b315247f8de4f8a4abf7f3f94f3d7c8ef1fdeaa10859e8e52132b4f5724244b53d5098a56be42b6bef5a48bfa7e4a14950d1498c45de97)
(br 61
(k 7 11 0x4c4395fee92622352711b3b528e56185e952ad89c44284e64c5863953d9392b1429112139ab6265152d131484915687316d433d7fbe4398ef9d9860e550a44a593a26284288a12966a1fe7a9f0a19ea045095ae57fc044f89f7489f6289d27e02029a5ce69f56c242baa1808a124301778a11fe0e230ab4a139a5d3e15a8d28552f5)
(k 7 11 0x14a84a2613ec9234a12feb5a5dfe73072cc432456b9662f917e50a4e3bce527e63011024fbd4e624ac30a69649ea16033b14d5289f2a587312629e90af541c6c3e448c0542142912354e10261a84ad4b9093d477cecc3080b94f950bfd065b07cd1542548a51922be892fe029d1f272852a0602a13f9090e65494c4696a39d143d50147e767f4f9453d5093fc325ea84a02294b972ced2e6b))))
(br 117
(br 116
(k 5 10 0xa910254a84972ad2b2b49f13a5393e3f96a5585cb943fa7d2f0912e1ca9784848a34a125e1aff)
(k 7 11 0x3e5929d1762e53e56a345c9114e8f972a5c869ea1fdf2a115a435fe0faad13a4bb1427ec2a17c9e425d5a629422b4a17289ea842847d9eb144e8ad4b91a3bc6350cc5f2046993314bab4c584850a7c46aec4b91aad7ac84274de48446aed393f862c94525230d9f8c511a2ad230d84896a44a08adb0a34c90de3fa85ea4e4284ce64d150d11a50a4296bd5df131422e44c52ead848a125dea10aa125e1ab1))
(br 93
(k 6 10 0xc3484529231313b49d4a618ad30e422bf2721b3f89c04455014692e29462a5c9f3ca2629c3492ead3144b9013153e7d90962ff2362448d2a62615a54a364225d62f5)
(br 141
(k 6 9 0x10930c61a12735fbe41fe761fc795c94f619499388d142b90f2c390850ae4c30a1275861434d5c84fc3612735fc041cd1a589295f82844fa44e6bf0834893eb1648534e6bf0b3a4cf602f5)
(br 147
(k 7 10 0x4e4c91724c521adb945f92144cbf569ca3945fa4556f91425f8b13a4bf4b8bf142559fc9f97e7496297568ab64bd4234a1142bf3d8569669d0a5a4a847497e3a45093a48afe933b13a5c872cf54a44c72cf522ab3f8b3166729ad2110227a9aa0596e91ca3588165afd2f01)
(k 6 9 0xbf2125fa42c31969d865ba613011219d9213a596f53fc3e45298701988778b9908b95fc06761d25fc06122c4143213a4848d260afe027b2721a592809adff33))))))
(br 150
(br 75
(br 122
(k 7 10 0x5f2e69eb3166748d69f3e45d8bb5184f8bf6b7b837ab5d2284832b5635b0a99ea6e3be623acb896331869311034f26262cde133b07cc7c6f4254647c6f425ee1bd09748b920cb32a4599425ca05632b0834088f2a49f83a9034947acd622c28108f40c9d7f0b)
(br 132
(k 6 10 0x4ed2b5ca1a2fd2162a7c4855af917221a23d66ad2e56213ead90bac27d720738fa629f5692b62848a7c44a061af71566588f15ab30fe9f75853172812ce56e9)
(br 124
(k 6 8 0x86b0c890f7569424c4a15284f9228913da4a85d66f0f75092b0f74490b50cc586048d256d7bcac56aedff1f)
(br 123
(k 6 9 0x2e47596b95ba461972758b923cc54ee4a08a9f0de589b4a90e256b9663111d6152569c4a109f449426f1d6b1988b127e451bc4193b29bfc65b0c378ad58bad230d)
(k 7 11 0xe510d4f9ca396426f172262ad2e5ca2461ab111dad84f9ca6f08f4088f72ac5d6e921a1bc72a430b27b0d75bbc20e98ab475ae642244c52fc314864ccbb8fcf62a13d47ab4b90e52e563310d65f94695976c5888ef0be43ac45f95a6908f9c4833be7a4ed7e20cad58a461a4cca0962988b1488b15c8d32b0b9728ad2e66a1028f58badd2ff)))))
(br 93
(k 6 9 0x4f8e5434b147ad44fc2441912628ad11e44cc42c5070d5abfc489314241947155a461a43475cbd121315292175a12ab56be413e895195258851a42f92a556f5)
(br 117
(br 85
(k 7 12 0x3fa845aa3c72a3456a3a64a247a8869f2a11d2892e4de84a444f5317ca126121a2b4b928486a3dca10eb37a8f54349eab444942729bdf327112569428488f5a889285461bd091469ea1aef48c543bd4218aa52851e2d486a8cf71ee51be5122247b93b86bbc3290d4495a50be52339)
(k 7 12 0x46922f524e4f8aebd5468931423ce627cb33fab40e2a73a41cd3ead46874a747b9d2a726274a1aa344898a2498ab50d3a51eb505b2bf274e61a146ff09b9fdcb078a87fa1c8f588518f948cbc23546c123a729fc7a9317c984a782ebe50da48e54765e7307f13e918693d7cce4475ea4f5f32707489e9125e7f8393d7cc54dea1))
(br 123
(br 124
(k 6 10 0x435463dafca1131434da56d2ba4aac256ab2b4a198a945f8a52459612239afc489528395bfc3891f44942c32562d491869271cd5b09)
(k 7 13 0x32627111862a52748c3454aa2a0bd4748a97a8f584d344e4a941848a3c54a0d960e548a842772748afcf624f0d424b955cfc5a8f54e9394888d2841566d93a45ca186489844ecff3917e509cd3e22464a1c8f07b65d7c19695a249a56848b24da8f86d58a0c489ea5caad533103fbd542444a939556a5))
(br 81
(k 7 11 0x10d08694291123499392743612f9048a85065f85fcccc527e2f4a99893d435318aa0e761425b14a7ccf4e920c52a6260d747caa45fc9e56ff044935924fc7cb24c22923ab242fc839d8c985cfeba1d2814ad1d14244966c9938a132552f5)
(k 7 11 0xa4c353d186216add2522bf7c828566bf0ba2457e9ea26ab7a8a11f223cb17a9d23e5425b25e7a9bc4c4c1958b37a82b53a509232b7cafce72720e868bf294c37c87f122589427310d2cd4e5097f272a5eb1b))))))
(br 155
(br 117
(br 80
(k 7 11 0x4f60ee527e7f821672ff72c74b18ad1f4359463fa35ca474e525e1acfe72c1c3fc0c3c8a372bfd0a3a44b244c90fee542cb18e972c0cdf152424863af51391cb454565e5162615ac590872c552127e60ce67af9)
(k 7 10 0xf93d48483f92ead7ccc42b5f284acc819037a9f284b1421c8924446922611126f8185693ab31720b27f56b9612e907d2b43e6263e51d51a266215a9724a8974ad41f52e14692be44753151bd5120d67f156358c6975687ca12975983e8799ea5c1adf29d12259a8d8ac9))
(br 129
(k 7 12 0x55d8c5f976122bf22ae95583f92ebf03cab556e943c2485956659761d2abb1bd44485096a84ba54a598f519250a1c404f54496a7f978518a33a5064b2ed3e4554d0fe4bae431bd57f3b0c114262a8a338629eb633fbe556244649424ea1c7c99d965dc4c455426290910962c550612ead3157619c3e542870a133a0d96ff)
(br 93
(k 5 10 0x2f4e52244bab44853ec519225e27a27072956a0fab51869f11355af5121fe97294bd56c04f5)
(k 7 12 0x30c7c9d2ab07ac847aafce961b2c2f572899f22e4f544e16a31130d633bfe562f489be556404f90cb43c24c30f9424d6ff4bccc23aa38aa0e2d42cd0e5c986a12425f9092e4a53584f50ea159859b24bf619fc455424883ec561217b311158ea857252a8e0228c3157f0917ec37c87f28c7ca8428d924c42963b013e542850f950aa5eb1b))))
(br 160
(br 85
(br 122
(k 6 8 0x122eb1ee97242bb1123048997e91224da1fc972748959c9c23cbf3682b4fe892444b91247d226d228a5274a109d9289d97a2444d2547d2f36a44df03)
(br 132
(k 5 8 0x1ca59c043de3a3dcda46ae4235f2c524289ab42b49d59903172973adcae9)
(br 128
(k 7 10 0x4c45093b1d0594e89d899de2b4a123dca44c3aa3d7a9113a13f89c0c234f21e4594ec9cee778939fd661ee6110620cb33b0fe3c9ee1e67b2772a949f9ee2cc7baf448b94fe3949faf5462cc3cb952eb9)
(k 7 10 0x2e447c4c2b51f2523a12eb992b94899131cb2575ba4474b91caa53add218a98a2432512eb24472a9436837bad7ab988bdc1129d6495a225764c42c9433d17a56c944697a4cd279e881ab64b13488f7125979ee13a6f53cf79ec9c51a06568ad315771352844b1456879508bb32513610ad9889d2b64a0f2a524e50a467a5909d50925449bdd6f9))))
(br 95
(br 129
(k 6 10 0x2cc6d13d889ea8096356e3a594247a8f5404b21232508f59bd5628496c809250e659c063a8484f9427328d731b1420daad48839a253a474f50e70910236c9d2ecb)
(br 123
(k 7 10 0x899832b07d4e8fe60cec28586225722849f256a33e9840faa13f9132e5460fec34e9013e5233907f44922122f95087f4e8b924431522bd51c9c21289a68508631b53ae51224ea7e6224448af48da569d28a9ea85f211281112a71127aa747c9caa1609cc7f986202ff2e4408c709958e52c48093f099d8849b45ca3a7a89d84a059697)
(k 7 12 0x3cc044ea12f92626085e93b312ce02305ea405251832b7cc9c13ab3808c92b4e5494598b947543018d9fc27449cbd988e550a445e84da6ae6021f4c512b48c9d137c927109454c1409cb3b7f9094fd277aa8c72933658b9266c39a9f215b454f260ccc72c9dfe7a89fbd498c04748c193cac40a7e99b2e1297)))
(br 100
(br 122
(k 6 11 0x4eccb09f2246d48982f7197030a13f839a7d22eb256224812ce762049128489235d6a30b14faec46a7a212811d484ab5621123ea7c32e7e811b5ee97)
(br 128
(k 6 9 0x9ea273349c2353e40bdc23d3a56c2427dee40cbb898f7849f42ce76274a34263625d965da1c8d8f927dee27d760fa793dd2ec3)
(k 7 12 0xf72072503adff3d8ea847ba4a3dc575eee54f427e07253e89892ef76284ba7aff13e4792eeb56c4437a063151f7fc549893d959762067d0a13151a0e66f3ed145dcf6260fac51768992b32def31256659773d7f94511250cc462942430e62d8a6cc53daf9644953d3e89d62897cc5132273d509bdd61b4929421e48162a7492a3e7d262488fb3d61be427dee58858cc55a2b49d2458b09)))
(k 7 12 0x19675cf5430314290bfc15a797593d8193d7fc5456895a74eb0fac32964a49c4f8deeb0e53ea8c20ec64ec4c0eb32ebae53ebde62f911256c244192e0735da9ca10fa11f1d2354a6f0a55d9ee51a0c97b1851bfcc308f7b8819e8593e8811651aa52d9092266f1fe1f32740e267324e7bb0c1f5021bd12a507d7ba5d3b010fa14a395d703928ff30c72a96021d6ad53612e9))))
(br 97
(k 6 9 0x1f2bf4bb2c808a124a9d3d5015fc6c4f5f27a89f80aec262f93d67aeb1012724c66b0d8d88921c830b65f8be4cc9e9765827c7f7ca13313d5d6f7)
(br 85
(k 6 10 0xf740c819ee17677206b380c744e90356c247b8891b5f23bc898a793bde1a912a21230d60897a4e43d44c1818ad246122a5eef511d898aebe50998856be67a1fc2bb1d509226f425eaeb)
(br 49
(k 7 9 0x1091ee8491b196f77a9cc819ee46dea4345dcc6128704bbd5621eacb5f8cb7bc9c4b97640c975f87c8a998b2deeff0f740d9713212425ea1422751d4489d27cfb317b88ea6a3e4a9a2a3e26285154445686f3ebe47bbd67aeb)
(br 169
(k 7 10 0x35834bfc84bd5472b0870f943bdcb61ef2723a84a1d2ecb044a45f24f5fe29c9f80892a5303425eabb0fe28c4f5f27aaccde25c4c5f27aa7a58a3c1f4ad1f2a165a1cb609d0def798be4a4c547bbd498c24d6eb)
(k 7 13 0x3fd093d52f304e72b051d261a406122527321aa37ac6c3fcb64252e2127aa1e06cb2121cb3d7f90951503305ea0974093f013d4fabb01cc6b3ecc68a9a87d2b6222b6128a83ebe67a4a456c25eaeb08328c7ba024061211a519bc7c98259afdea738d996424ff3d4a32129712ef73583996243bd4ff5d8478be730f99e89e946f9988b311e509cca37a9bdd76b))))))))))))
(br 132
(br 89
(br 115
(k 7 12 0x9d083ba442dd3014e842ceae9588e95690127d72970c92b4b947d2e2b51e47d3ed31123e84fbf5724fc928378eb4b49d3f5cc74c92428ca3a5fc0616a31058e8e9808795683d87d4bcec5194a0faa34d9bc7497e7e202850ea0fa9d294b99d9ec9b4f89d15a2b61627ca39d9f57f03)
(br 143
(k 7 11 0x4a434d630b0bf262d323b193e869a94c1448a3292bf6282c65672a5c4ace551b4d72fd0b185891cb4c992897146d35cbd421c79568439123890325cf2ad55862a74449113c8874b4e2ad5f810e714bab592f91114b87d3d56239525111448e2c53d53a27c379a6a310a3ea5d7305)
(k 7 11 0xa315ad320a9d89d6190f1b15a4384bab47d9dc0c4a4750ea56cb6161462b52f0b0809e55a8f6983c90ead1eab164889314ad15a7e9eb4b11d5c95a4ec8556086c050ac112eb110b4786921c43c2d2ead0733d439c067655a757f2713fb5a462a6a3c74f90b974c8e9621c7eac6761625ca7cad465d611e43871404eb4bab4464ad75ac59210e3fa942b5d69723da707)))
(br 114
(br 127
(br 86
(k 6 10 0xe24f46c84bf1629083fba4a2861a6c851a0d23cc856a11a3cc843c906b1698d30da7309f699ec95a06975fcec3c880ba49b8f238c856a25c478794bc85a640cd30e24ed2b3ca5d7e6320687)
(k 7 12 0xa309da8d3abf0a5a9e42988e229d2234cc9588409628305940a9c589c56b0d1a621b215a89712e91a757f0107925cb1828972464ad2e9d5f87d26c8348448c9ac9e02909e4b128a9a927b6a1a1ec98a369a715aba4589d2454a31fd03115519d6791038f8ba2568fd04fa97828454faa35f95549c2e8fa58a4c2c6a681a5c5887d5553143a948e8ba455313ea8da6b9))
(br 131
(k 6 9 0x17256dc43e64b5f09b278ad2e53f3b2a2a08b9698a714b92a629d64a1c15a8da69d62b5f321123868d3568d35cac456821c6352b4e3a09ba5a5cd30b54daee46e9)
(br 143
(k 7 10 0x1330c25dcfc4ec8d1529691a561f49b0fab99fa5c294fa12e51b4c91afc40a4719123488585023ecfd2f055cbf4868a58c84bafd722d4b1434b917ead94874cfc569d34d8584da745353ae922a1f52eb982c0c2bebf4e818d7f6d17f5d0bf4e96b253e853642b510e5344bd54d221c8d3890348afd5af9)
(k 6 9 0x5ccc5154044c4fa56be4558ab4382b4fb159dc0c34d0e5887ca9cad202073afcc5f29d5f89bab4b940491ba61609b8691eb127ee9126558868fb3b32d2e7cafe0727))))
(br 79
(br 129
(br 130
(k 7 11 0x11a9b3ac8913f388b52c5065366e7d0f6759361eceb4482c676f70912c69a2c67ee73ec943e8eb5891b4eccb3ad3af50ff9589fb9e4a27e534dab12763ee90fa8e871468714e892cfc236931548b148a92e1ecaec5465a5ceb3e9153ad1ab9)
(br 115
(k 7 11 0x7d2448a8e91f54a8f106ad11d4954a83ae42fce98c89d5664a20e3a891722b4aaae4b255490c6490c94fa0fa48cee1b1b121a190799a3624af728cb924ae99d9ecbb21a9093f7b91906d3ec950d5883686d9fc95d29b)
(k 7 11 0x8acec2fe522b451b242449639afdf31f1f2325194dd414a6424656274c1c2965220c44afcd39d856906c934cf652d36f711d4861a324bf5363e2fc62a1ac99593f2969f8eb2b09d4498a5350d3890d535065ccee322b47d0fabf4845dba47522b3b2321771974d366eff)))
(br 123
(br 149
(br 162
(k 6 10 0x6296a6497eff1d25c8bf62c744852e34e3a234b920e467517e69892c752e0e6a717e53906612928d12eb991cec929ea25d5a2fc975cca43ac3ea5d7305)
(k 7 10 0x23a2e6833b1698695d569732909d3e9ea234a4a458a3ac35a5d73051061ce461f2af1f2919ce966992314b48ce25cca4224916287d1ad73054b94c568399c58a4757215b4b5a8910f9869cd923e494a4494a3ab95f87a8e256cc4f90e93d506a514e4495aeb698c52e60b71))
(k 7 11 0xff96a831f0714952f330faa9925404c32326292898a932315b1f11f3fc95f216a7186d2c73a6616241ce2b5a583988d216baa5d16469b05a9054b94769c945a86369c366629cb91d25cd24538ff3126b2591bac91a62a4846c8e029281fe47312034328282c7e424951d4c4eb1930717e25c91648913ada673dc4235a67396a20ea7649fe1b3b))
(br 127
(br 130
(k 6 10 0x14f4d9da967d2e4234bb91b1420d465d862912bb91844906445214fce2c5141484fa3585d1f6e252e32b94b8891f465ba42ba7d4bae5d72b)
(br 157
(k 7 10 0x970e93165a7eaec4bbac74a6226f018a87f918b90a33117f012c6333525623f4b1222c4e32db88713a4a33f838ad4c90fa27e7592ce2b18cc34759014c4518b9b0c669a262d319269bac3ea3e98a5d5a48c2ee475d038a748d98cb58a1a6759cc8518a56a02970a3989d77108d569fc3894e14e7d588c946c661b21)
(k 7 11 0x5ccd50da5afc2ee46e90a75a8809f53b211a6435d22e4808e29d0c238ab64213588ab44bae50d256e90b9a59a6bf0e252cbb3e8c50a27d1d64b9c53a1e46992e710eb698734b9855a25d7321b898c468ad5a891d143165b714652e3a4a31314b6e23894b4fe32b1868ad20256ad43ea025cb9c2ed2ec50eb56b4c96858d2d3f868b9a6c664275)))
(br 131
(k 6 8 0x2bef91d6b12965da3a91ba47c9ce1ccfe46d5d0e774d2d5e52ccb4b84d94d4a4fab52357615a5ca5c56b25d721)
(k 7 13 0x14d4ec51c1434ca33e92261be45ca1a34c9b0b990cec5a9d2bb80823662b9434494fa5cc1636e71253e8975c8204912362aaf34c408fa48912bb1113893a97748bf46482a245fb145791951891a325160a454bae458c35fa162c934c4bafc25cbb588b186c8c20cb94ba4625e43057a8972fca30c54b9965dc14868c52b642518731861ccc3a5a5ca35f84e91ac582dc4568ad9094613a2ed1ac5829fdf31f)))))
(br 124
(br 86
(br 49
(k 6 10 0x8fc9455a4440c4365b714b9567124e21aff47ea640c52ebf2712f1f097a5bfd92870506067f8f96a64c4c2d4d227e8f9fe9b24a973c92d38c842be4bcae4e3fc4aebf111c606bf)
(k 7 9 0x32464c84bf242495554b5ee5a97f2924e8fa1621aff0b71fa99270ff25a4f035f91b49c208e24f19675d4c24eab0364a1c15390a5ca08a0d4e43038f91f1fc81afc91c841e4b5504ff1393891c848192da9a47111367124625d2796a45eeab))
(br 98
(k 6 12 0x2ac1c53b051054e9054351a5903fd2b5192efd1b5120f736b054a2ac82abc7746a0c55a0a4151abb08724a1133dea663989453ac9)
(br 122
(k 6 10 0x2622c8fa912069d15614155c4d221a68529576274ab5f8a30fa5051f1315646afd93270855588d4b54a15609b2acb341828ab5fa453a0da3ea4451a35931f)
(k 7 11 0x2ac559229d25a25d065dad44894d5a84e98c486a63b84dc9cc74d649f42acbf3685fcad3a13136ad4415229d4489d0c12056a8309d5fa0a9117e31a0a24e819829b25d6a41c1ce268290e5fd7d3ac93ec94226565d85dd35022468d10a46aac256f753b4c5384ae96f741ad43e87d48afd820f7989f43890e8d1560c7313ea45930d))))
(br 129
(br 54
(br 86
(k 7 14 0x113484795047b9fe18cab3c891aa89dc9d1f196ffa0afc0e988a429705351eab7b9d25fa46aa47c8fbfe82156910ff3d956971568f3cb4c749257ba1a44474847aadee5fa46aa17f133a6823a48aa3b490fa47c945889726ce30d3cb9ca1a6e104b14e88f9ff2107d7b97e612c41ecfa2fce6439c52ec9069a689726ce2b5)
(br 100
(k 3 5 0x4b9f50d122f513ac5)
(br 142
(k 6 9 0x4db9c6987d23dcef71123eafc39d2258c141c53a528bf6087d58c6417e9122556242972429b5a88ca6d630d1a61631f4b87bb9d363dcbf47d56b9)
(k 7 9 0x22455a3c628e95a9629b2e4465299f8a54794d4a5058f8b91829b1723a56a971257b92574a96aa8315611ed35287527e8f8b95f85ac35fe834b8ff26ab52acbf1d7054ecac899ee47c8f3fda642d29216ab5f87497f25435ce24ae91ea1dceb0ef3f92a744563e4eb160a91))))
(br 64
(br 78
(k 6 8 0x2d45a9c46492e7d0e77487fb24e73e8c939c9fc14de9b0398fea35a89b7390539cce890fa47501448870fb253d582bf)
(k 7 11 0x1745fc34489f424a914785d5c892c7480a350d11a89276a68ff4edee5f94d2c325829f56a9707d4b9823fce70839dafc3acff86913404fab54484167e5d1fe23f054b88ecfdce257054ed1d5f9f572a308fa7f0527ee75c8c939e1a46875c14e7106c11254151348b24fa9b0b23dd1e39d1234ce75c8b929b013d49da9ae94688325c5db4c47676e723280ad4faa5))
(br 78
(k 6 10 0xff20274b9c55a0a73a6b3f0ab8092220a910e973c069a89122156e780a94257197f91b2adcec12564866eeb090ad63a495cf07)
(k 7 10 0x3d848afd827d10a4750d4491aab073c35222e50d42882a44c14687392582a44b115f3fd92c13e87d40490921404f258c342ed013e90146ba56a9b08a982b90878ca0a5aa263a17e5a992ff112e786895bfc60a1a90a02b51fe49c9b2e67ee7122bf3ea8c20e9a8e8e94056a558ab1624952774d35cea5))))
(br 59
(k 6 11 0x1290c97a85a992a726cab80c8c9f9828e8911769b91c7c176e991c1c4896a0fabb58b9c698b539cc9286588c948b2e4e2bca39f9d64b48316218c755ac7453946c9a58eb2bc5a97e64a8e56ff)
(k 7 12 0x53c8c2ed4eff0a353cec3ea4424c83a9da67389b2a6834b8f220cbb1c65a12e71649073acff15e4297626d2f5314e1493aa6d2f2728e32b10c97b858a269b29cbf918649c4112bb4b9a65fd242567328d7ea77fb0429ca325dee1d453cedce404388f7809125fa5c3adeea710653a8dfeb5)))))))
(br 97
(br 130
(br 84
(br 143
(k 6 9 0x95a7e7bae43f9ee235768915e3a4f51eeb94687f48a0c27dee21c7e86146a0c4188d3f4ee9157a844ace21c566324831d42573d2e85da2a454225b2b448913948d256729757297)
(k 7 12 0x48c8d42af2ec5c93f4ad4216644a85eb1b0da4e8892569fae51a4fc9fa568d27542eb13e1ed2e142c927e4ba7dd6434e90839fa25760711d67720d22a157c1c09d759c49fa26327a89fbac72a5d7208325e96af0778c88d9083bcfe56eb5091913f75a5b2b395d22a29126675a842266711077235432186bfc449ea4fc46c857248caa9eb21508488eba5a9c9da7e8323688a2497a861af7))
(br 114
(k 6 9 0xa7080a6cf238875a7c5da6c30894bdc74cfce2973ead452c97388ff46c0faf98da46f780a744f87ba6d0a09f97a3f1b3dc1f53eeb488851fe8f9f52eb9)
(br 89
(k 6 10 0x222970eb4f90a0fa9f47d2eb912f3390d5267a292675c814f1d3bcfc9fa7c95aba476921dcb990cbdd627e1729f75c1c9e9731f4ba842030747d2e28280cac80d25118d88ec1dd69d)
(br 124
(k 7 9 0x4b9769f04fc6d1f3de1a9124244a1a1f602b52564fa4227a9f388448e3254890723691bde029d11b8391b7b8f5226918f90720f1b15e4bc7c579d63ad2d3f4c23dceb9ec8d3e0832e848cdd013eabceea1)
(br 79
(k 7 11 0x11236cbc5c9ea1431557976142fd4bc7c4fd2e31496a2576ff1125c91d57549508a492ea114323173111419fc65feeb12511a3ec056a3d4889f47591a889c53a3dd590c2f51112349738a758a25c7a9073ac80a5e3a5d1ee578857592e7d107454eb57a35423ac1c51a3acfa975cc844b91264813dee759c56a13638bdc999eec9488732bcf724627e858395b7bbac75a5d430d)
(k 4 4 0x2d475a443995e4fc42bfdd6a1))))))
(br 123
(br 79
(k 7 10 0x888c98fa0e1cb110ff01919114357e0c56497f111130da59ac5087cc1d012970d5aa6c83894c8c9ab26222d61aeb1ca8090d3e44a5f32350880a1aa15a862c45010a9539230d649351292e47d98b950d2622469a94be57f1b)
(br 114
(k 6 10 0x2e4748975cbfc0c6cb2a64ec9e31a9d92928a574c442369d5f89b91c045f8930815fa5c389829b5a89892ea915252c27cfc93a96c148a9d930d)
(br 84
(k 6 9 0xe9242f511165a46972268393f3fd2f8689120df23e4f53f646a121a3e50d41ad47f9ea24c9fa3e9707f9fa0c4c6bea5a9c12e3dd7dfe97a861ac9)
(k 7 11 0x9128425d42bf1014752eb5083a4449d39afa96c15383d98c31a96ff4bb2464a024f5253e901435221927d2469a284435131971fa9b250e2fc25d6a52a0c9114e4e94d62848a9e1ac936847e9697236a11429109146d425fce48d97f0101f66249c8da4f5f86a454e2027d2268891b80a248da26c54e88fa8244d0d25b1fa9dc44b6364d442cf62607a913061b5f50b24c6f9))))
(br 124
(br 95
(k 6 9 0x1234ac95996324913945a942cba5c7c9fc2c489015a823e639588185a5d4211139cac43c2d3b2710d27d225a83ba454224e731393f8e63f64f4d21d3b1b)
(br 100
(k 7 11 0x1131279ea5b07113a087f136bba9c7c4e84ecf4f23144e9f64289bfc9288abfd1f24f079ea275f23e404839f6434d0a18a94f14262a0286901b3d7e36898275365dc9c49ebf1b83862a7432e96972ee3e87)
(k 7 12 0xc152c3cca4328a9274e244cb44c6362461a8590d455217f8832369f8384193e97083244ba4384198c9f3cabc57966c18f89e827e0e7d90a272991847d0e3fe42971feeb115419299084ae7a838988adc50109f3eca4f245489ce44ea450143abe6ea110b928aaa850190857a0c99a3693c04bb21a50ca626b5)))
(br 127
(br 114
(k 5 9 0x90ad4c916a49c4daec9764c345ac0490ae423ab94b90109b38c356ae912b52d2ebf)
(br 84
(k 6 9 0x143151423ac650d2565d9063ad42649ac106a157896a257713071869ea25d72274869d44acc986d3543211211770d91850a430d5a8204839fcf50d2568d8c84fe1a8cce411241c652f2b2ee5ae9)
(k 7 10 0x1232d4fcc116a508e99f9834d1925a8eb0ce972bd42630975a83a67e96a5caf509d426d925a9420c1a5a85d62855e770455434b57a663243cad576434b532450972977589712e465d6a11d2b50a190b24bf0bf3a6324cd3f868a118a8d2742d55e4e9f64251a683a52e75c745d9d7191d25fc345797631475a85012e6f616abb172eb8cc84ea9f)))
(br 131
(k 6 8 0x27c9720e32e9202406366491d325d6404eb27ee94bacc8c8a16485da7e022e44f95ea12d44193e5daa5d32105db051a4b857cbd422d448a848ea4319758971d64fd2d4b92d57a842a5764fad5d30d)
(br 128
(k 6 12 0x1ca59c6c2855e5d8a49026f089296725d96427647211425a9920e69f5fc345a89d5fb942fd3ab38dcbc1dd425f83bc8d6a1fcbf3059212f23216b52fdca12397a844bd42c911b4eafd6727)
(k 7 11 0x1925fc6c9f8bf59c2ca5a7e2a4a18d85f99248ca913d539ccaf50c6e5f0d10b43542918e58c891a842bd42a98988712e60a84394f289c8c60897729662cc4bb94f2434e59ec663e13e4acbb2e55272c642a495acc48cce9f8d8c127c89a46a957a865e0918da841492e65e738da7c6292b12709f39cbe364bd2542b323604fcc5231b5cb957efd)))))))
(br 90
(br 127
(br 130
(br 134
(k 7 11 0x2a29c8508e34d9095410244ce656918a1256719689727e7190d649ca42758b14d875a7c972069783193f519988525d039fa6ce20e297272eb50899d45131d09fc669a465019e88ecfc26cc733a88a10b2812c6724bca8a9b3314656d2e234e591cec56ea2b095baccfe427d)
(k 7 11 0x4ac8aa722063b0303ebae3a54646e509f9f4a99585e9f6425045ed1495a7f1d1d61dd134e889698810dab12b6408db419f9f607192662569d976145367d9088f26c892560b64f9473f5d844cfd367d5e87d14212e9b3ec8dcb01246177235e891baca92f6564ad3947ca286d2f4fb1981881a667b17699c1c58aa280c8dcae9))
(br 94
(br 128
(k 6 10 0x2621c4891a7318a9cc3dd4e4f9467d09d3994657cac579470b1d21f53e51aec9b87d919152ee2648dd27b9130faa33dd823dd129b)
(k 7 11 0xa38e8698519c8d35da3a7d8a8a31ca9b184897ccc41c53e262712263c9467d5dc6460883548f951852cd35d9c53e10a909021f582a33dd4e28c3ec84296f78e9c41ee711f4898eb05370d25624e8189f2a296a6d76718c85da9c399768f15e34a0c539f42ecfa418bb38a6e42e9))
(br 58
(br 134
(br 166
(k 6 9 0x17e51a049fa56999197797e395d2a11067797e39c72d2def3108115e9fc650627c8f15e72a5c9b388932fc85a8ddf21)
(k 7 11 0x3ad63392729f89fa47619dc84968a33492f58a0244cb128cf764cc438a422772110258ce4fa25a27d5e20dcab10e54bafc52cee4bd33779caa313ef798dc480a424fc72d2e6212e75a04a9897a5abeb19cc7412e41ac471968774047588344a04b13267249cf70e228d3625c95a168358cb493c8c2c5d60eea33dd1242c7156cef4bd2e6226caf27626e465f0839d9ec1c6963bc77c8d2d9da5e4359))
(k 6 10 0x4da96759334fd4b3ec74779379084fc849c93f146af8ebbe631512d535de90828d3f213ec644fd52536065148ccb48c8e241d3642e923a15a4cd3f4ecfa7b26e422bc1373f8ea8dde485cb01))
(br 49
(br 134
(br 166
(k 6 8 0x23ca5936ef1424db2c4088f26ce226c38a7cfa4752b44bdc1f5424ace538ba444889288a7609021ca81224699f542bf)
(br 157
(k 6 9 0x4e5352029c84096ea290954498bf4b8e54d9a48c8a12fcc99c871a8872d2d154fcb0c8e427d1153c8eb508c94093f3ad234552d388972971524e72c8e43591a63bd13278e57b8d325d7f31)
(k 7 11 0x14b0afac874a429b2bea650e3b271ee5463240d27486aa54e5a3dcc113e791d23cabe972b0e9a983dc79389134b8eccca58538af50d2cb623c936597616ca1ab6e70bb3c95e7b9834b4dcbc408eb498609e5361014d9e44b8f675936890974da848a28441bdc4ad33508694bafc80ba4b6404791caf720272ba4e223c9726d935f)))
(k 7 13 0x3d9d63b86517ea5abe7d98c742fd5a90a26f90792fc718f8bf9ba2623f4b4de420fb210d381a42a19e82bcd338c844853f56aa41f6723ae3aef98c54508fa34c3ec0d06284388fb714f9215d993191357592d54879276061769f3942769b0390ba490a2615eef1de1e5f2ad1f24ec57a6e427d8a82ee6e99c84999ef2b3be3b01))
(br 157
(br 134
(br 40
(k 6 8 0x1033929b51081226722976da8954396a253642692a2394811929f9c89748c4d8a74f9b6427d12b5488d728851b44d9c41fc729ce96919f53f31)
(k 7 10 0x9b24c7305946869164fa484f2e509b90872a6ca760872a4d626d072a84b1398d2a905f428da242b13e8564bf213ca7c429194c5063e8388b2e51b4a9469030fa3cb94a91821f5626d4986d14e568b141aa44db94d22bc578da73121a5a46969544b94625d06690e629cb14192640483519f5023f))
(k 6 9 0x48c28cc5527293ee912d5494d4b53f19262284ad90856cc67e17664c66064649a8289f643314fc548a8568fb159092177923485cb01))
(br 166
(k 7 12 0x56c849ec542ab21568aac2e62f90fa5fa43191de6588d24222582691d65da05463ac49b2dee20441c2ccb5fc3481a1a1b48d246999a642e915a1b48d1f5d24842b617317c9218a834d420fabf60ce43949f2ee66394bb93a465b6575113625c3b9ee9b3486d1dc69a7cfb2125627da617e8d7292b7bcc61a51)
(k 6 9 0x4c50126280c547589ea629c9f4b62b475c8ce63253627b015443057e589d264ce44acb2568a32c444bdd9272cc4f70d)))))))
(br 117
(br 130
(k 7 11 0x9295474af451d3e4fd76102589433f8ec3428213e92a18e9374cc47936508612ecfb3f8cb9472a3a236e59e88f23a8917a27df27d9289f3949fa360e2509124bd46671d2532b86bdc23b194785ea3b254487ca072507172c64fa16d819ca8f17a2db4181a2427e065e9ca7d7491d2a4f911d1f4e29f23a52c6f3eb95432f)
(br 124
(k 6 9 0x252569de4bcef9892f92c2c1f65e568ad50c54324ab2f4649f6625091524e46cc498aad5b1310b57d4642e2644dde2848da7c4788f27e9696cadef0d)
(br 134
(k 7 11 0xe51631d15ab8962748bb12d58a7e522967906d9f9a611f3b1d696b18ec1c958a723c7d1364792e71728b89c53e4fc8f2669f07da685b18d3626c9737897578712051e0c6714fd2e3af70ad92823ceab1396325651311250a8e5a04dc0d633f4ce3a0e260a6ca5ab27918298c4c25e3a29d3e72ac646ef)
(k 7 10 0x4740ab97a3c9da863207d5ecc4a6a8498c74ad8ac2c27ce95e80fabd98c75de1d297c6423ce25051913b7bcc4fa276654647b963312829dcf5431d72c1ca094b4f54211eef4749d95694cf4a38c881112568fb410ef8e95aa18a87291e4f81f6328f9fca492cbdd303))))
(br 87
(br 124
(k 7 13 0x205310594689b23c47a7426e4f0d3c90301127081418b313a08bd90872c2c2f50642dca9b6084e626c18686720ce5186624150b32c45527288bd60a6e027d04f18e6209b31c9cf2ad10518cf21dc1763635898945369f12f80a624064e27626633e90521a1f50d80c9d02a1)
(br 119
(k 7 11 0x1211621433b7bc742b48398325466430b15a1d4bd8e83ec842f627190a5af4fb310813aa84ad85c548993b8d8b10e5608e54bc8460c4c3e8ea52e8f31858811827926672ac45684f72c8490c4d319187d1b50712139c8c589ee978ec344ee668da4648d1b454f25189d9571d0ab85a76e70c19d9572390883d7497262184978ec8def01)
(br 128
(k 6 8 0x4d983270f74ba0426e0e18495a5dee2946114b39456369f1213a64e48dee1972f1ee74cec8ca8b0583b948398248c7324683c9c4fcfb150e248c899473f3eb0536bd)
(k 7 11 0x2429f2f49d91928b2185b941c61a27d422f48aa0e9f07d4ee0ee574c144843e93b50c75ca2f48392372a860a08d23c9e6d0819d93b9390508f3893ba8a631da5c1c23c3e87147c743eca5cac120a4ae52284948c6719d850a632b0e33b4f841caccb40a5e1af7))))
(br 82
(k 7 12 0x8a9de464e972c1c72bdc65a92224a18a850b963213627d1e41a32b1285d30307d2762642c419771398942f92367c9ca25f1548d1308acbe06779caab1de4f9cb3b46816606779ca7cd144ed027cc949392711f0389cd53a4544dc4c93a27230e593a269198c939de72aac40d3e3dd0346dde2052372cee7a02fd7d3b7b98c25f270b651cfcb2ab0a34bcf79da7c40cb893627676f73183cc0cf755bbe3b01)
(br 77
(br 142
(br 119
(k 6 11 0x267212c41d4bd85a8c12f73946851ce908e2509ce1a25e7328e0217b018ac6c09f1328d421128acbca3809159086d0ea9758c0c81a1a25c9ec8e02f7)
(k 7 9 0xbd2430d2363064e2431b4f91b2ec51b045da257b0108580838d2e1a1c444a420e24f60c349187d608852464f44c057a1313e84f50c1c4b85b25c1f4e24fa5c35caf709f5092506d5898290c35ee0591c61ab10a0bdcfac10a39f92e60a0ea17295f22651cfd2f1073c9ee9f09e7b98213cf744af60303))
(br 152
(k 7 12 0xbd3947292e2f6164e485139325ce899cc72a5c2f61642e8e72a8e1aef13f739ca48c9fb9c4fc895d8898dcbd7a25f1b4f81ce5f1b28ddf01091bbe0209793e969f8684b9c480c8dcaf717617a672ee364042ecbd8393e42064d7e4e7317abb8992f47c41a02ef0fabd518ad27ce513e5587d31c05eef9)
(br 147
(k 7 11 0x738bb4be46afc04435ee41c144faacc8c749ee890f756646c180af4918588e260c35ee1413e8c1acc8e02e50f74fdce0bb9fc649fa4a90b9dd241cc10f744982bd8083dd8258ca5cb0311544e424847295f64b064a3261a0f289ab4e55091311e86aacaf87d2765e631373e8f744af602f9)
(k 7 10 0x5d9ee28cbb3de02bd23e829152035f73850c5456976e9182565415ec065f03077978ce2f5460fac9284484a127ab418cbd97c0606028a34bd97c057618cad405eef92065694732491c849d94258983398686728c56bddf2ef))))
(k 7 12 0x34ca32be7727f0523af710daf90d97a3a242a19483aa860a1018ed7c9797e47ced054089d36c0c46e0225f015d9ee40531454c151af48194619c476367328e1aef202a08ad3266226e64a9ca1093b264a9d3191b3dca3106a1142ad9491b26280906a35e941434a12829cc060af9))))))
(br 83
(br 127
(br 93
(k 7 10 0x10ea90812265a1d2691f67ebd2569f8812253f5ec142882a72d43aa443af6321230d3d4438613eaf60a8d13110548c3448ba5520909f67f05182a310244ba57ae710e9187aa62f927e93c35221cb3b10d72a1d1a262f50368e34b4386548c3552c9)
(br 117
(k 6 11 0x434e90a95193f19090ae50d4665672c148c89127c51b962a4cc1fc73a5cec39d7d1948e1a28c4ddca878e8671dc4fe56a90853d92139a7c1f50d909378a92b1cc932567b8eb960aa1)
(br 123
(k 7 12 0x64bd450bf45f93964be480af464942262a50c695afc4ad4b98b25ca2563196cbf5ec74305ca7c97a738a5b9498996f964c441ccf67c84c676912141f485246561ce96c15f865a76246564ac93cecda73122438a94fe772d25a1527b9985b93d7c1133944454cc4da60d2d924bc9893190cec1234d39cadcf0d1334fe3a0e73dcfe42225211130d95850c845c89b80af495aa64705)
(k 7 12 0x32c4acf939682735088709d319624eccb21a72d2d0e73648e52f4659dc32d3a630a6b061a2757b2b5fc9c1ceef998c941446902bd19327193334d8a92f4e50fa48486c5454c65064650d73cfe763bc7790d14286a45521f57a0779fc35924fdcb15115778811f5ca5eb06964341526744983191ca54cec1f6228c919182bf122c986944a58e51422461aa99fc145f9f260af656a3))))
(br 123
(br 130
(k 7 9 0x4ac9b20ee509b1f602bd162508892369dc1d230d17a17a7d958bd2a6462a4548e69f23a90b960eb907334e5627c9c9124fc6d2b86886c6c90cad2354bd49f9f21fc3fcfe722849faf63a13386cfdca21b3346c69cec7a86f92943234f82c53e54b4c9fc8e56eb)
(br 134
(br 115
(k 2 3 0x48c7513)
(br 105
(k 6 9 0x630c7114a4f90cb27d231d2569f8f965957132561214c65ea936898cad1260bd44892b07f50c75022b49dcad521cd3eeb)
(k 7 11 0x1cc8725249df291071569423ac7c8db3949d22ab094d55823e52929b272969d9571d4891d305eabf146608778af9ccfac12bea98982973b77abf11183292662ad1b113339c818cfac12249c9074be9213e626da5c74558cb2ae6727488914c4a4b0416cda968c11b69616ebe55cbc2a49136ca5eac9)))
(br 136
(k 7 12 0xbd20217f3b98b947585caacbf5e898c4c2b4c998a0327075cf6be5fc8df20ab93c042899249d562fe773172d9c758cb13193a26ab15aeb7c82fe4f0112204fa5a45925fcc5ca13d3a5d65caacbf5ed4c404b917e7ca6b318d93634cbf9d8d375a7c8084895a4f23a0da7ca4485aaa632f13a2626d165224050b2355891ae4305729891b10a7b3ec4d7e46c46cab98a443995a4e54b3ec4d92ef)
(br 137
(k 7 10 0x4fe46f53f40feab39dd217f2339e02bd1926987d5f855cfe46284a918c9ea4a912b449d239e84e98e6b0127a9ab26bef90ab508ab918bf324ab4a41ccf655939484fa1527b2ad43237a848afc56a732326a9eb25f2ef)
(k 7 11 0x1de95ae45fbd427ce548d7e73cc426af54f84ae52f5247312471d779317285290f317ca84136525ea9dbbcbd9192b26c6488550cec64855a149d9ce46ef0854da825f9cebd8ec0426df27493b17b27808e5018cca9172c742033b77c8d420910c64c53d43a85cb1d649a707)))))
(br 131
(br 117
(k 7 11 0x3ea1a2a5d2e5074c653e2ccef4343fa764653743b963aa12521dd3f11e43ace3a0b3afa1c3f95343c45cad30b10fe096859fa85665e850a4c3b8a99fc352221b3f5d919435210968aa7386a421ee7ea115f9f9bd3e0fe47acc1854237a7ca08a18e8a12e64257d3b8ccfdcb05)
(k 7 11 0x7c9ca3242e60b5f599bc90901434a11ca90ae60a9f12123b1350913649ceef10d8ea023e53b27665cbdca087afbe5932711d4043a67665b95426487cc4c325f2870f989890c750129e9db9573058d9fc9f88713f2327f054689893f89be5924152114ae973aec434e53e45290eb323a949137c889a4459ae60b3f8d882b9427e9189be59621c0631de4ee9869137ca4472a9576d3))
(br 119
(br 117
(k 5 7 0x5495a13c6789c8c103398e92344df20e648c8e1aa115a27e96a4626ab)
(k 7 13 0x911362a5727ac64434f9488f554b24588f52e4b1a79372307b42922bf10e2e52125220c91476be9dc4c7ea1a476be3e4f54365e1cb2f8c8fda0a1d422031d10ef50c186886d7df313649312e4175230d7387ea1a910f94365e3e460c36bf1310e55602b909d989f253e464bd2321b3b60bd57e7305ea02bf5c9ea4747aa3b2f1eb190bd405727aafc17b314363ae78d87aca47ac649497abf39e26a3))
(br 147
(br 124
(k 7 11 0x90aac92b4c509ca69c54af956919a70d10121ac90c6d3af95f518a1324d39790127e43a52915fc6c48d422836313f9cbaca0aed5607da0abf1b1232b122ab5f85da1c608929453a519775f2ad9212bafbac0ef5f4fe6247a1abb256630af9dd3a4c50d36aada713)
(k 7 10 0x4a4379925f9564752f698b30d3569925daa646102d31a72f15323aec3472a462f55625e89a46a923ab3097a1e82e55084c572bd0da1cd823db957efd0bf2ad7a10eb313b2e43ba1d7ee50428b2b95faf63701))
(br 115
(k 6 8 0x52a7e765eaec999a7130b1699762c451aa4113315caf50d8dbf45e9420a35e9533f5c8d34562705)
(br 151
(br 141
(br 122
(k 7 12 0x142fd07d28643051fa82a621fa8950aa40e643afcc98087d09d39a860af901dce7490fd39cc43bce5222fc1dce6a142877142f95181dd7e69a4436b258228ca114643b244694643b4d530d13e48e022e49d07d1ccce4fa860a284529429f69844a8d92b3)
(k 7 13 0x95912b3395a65fcc47292b11ae59885daf627194345992b46898b94bd5f848cc472acda6b91522953e2e44d66221e931d59839a95caa10bd91839974a31ca59a1d4222abd05da257a2cd431d1ca0de8559ae60a2cd921ca91081215ca0e6895eae57f01105808399dc6998d421bcc90e6bf122d386891a8443b2439afc438913188752b4e62f9))
(k 6 9 0x80af4f94da8c08d2ae7ebd8085ea34ab7e905182ab21a46b25f2bb0f55484891536aaccb09186aedf2d3))
(k 4 6 0x5eae47297afd3e4415f2f5146196d346df313))))))))
(br 146
(br 62
(br 130
(br 78
(k 6 9 0x3d4eb11d7b9d659cac7a883a7dd72107314b25e564fbddd6f91f209f245f35f0ee6d7a91f4fcf7081a0b9e3a484a8b243251da89bdd703)
(k 7 12 0x40c29af74f89f90a06b910d3e44f8eb3e53703488b31ee7594b4e4eb9f8eb818bf39e429f5c859cad210819f8a359c0d625512225e9123a34c6f75a7c57840cfd761ee9181a6d7a24c9b2cc8ea7c48a2703589b43e4758794d8eb62c0d2240d131f2af13f2bd2269bad7a3ac9328c9f9d7031014bacc1e53f819d622290cec4bbadee9f5c93f3dc1edee9f2cc4fcf659c0d635d))
(br 115
(k 7 13 0x59a1a90883abcc14557b011015e8b12f61af724244d468d92120289a425922286d2cb122a9b57bbc1ed1baf8599497a3a44ec0480ae6762be9325c535d22c61a25cc188a448889d80a943a49fcbcde12ef71e51e9b938bf3dc9789f9ec89304a57b964938f79fa5e6f2234b12e9f901504948c6913c89d2f5469b8e84547b48ab4a511260a8cafa769d1ee4e91d3c8ef51a6e2703)
(br 100
(k 7 10 0xeb10325e89bbd829b27c40deab102431b49acc9f3f8404f30d3e475c8475a7d2ead0f577897a060640e1a17f0372840e269b7ca444bc97c0606242eb13b75c0c81c05de04bd968775c1c4450e9797f037283c97e43c9c43bac6992724ed30e703afc4df29d)
(br 105
(k 7 14 0x3dc2b6427aa02b30f7569630d032cbba28ada0c9ebe11e4fbde7605fcecdb2747e161ea9d294ad2cc7aa7e5e504bf2221ef11aea1b5f052bdcb33b13a52a1ca8a821ed3eb18ec0c21c32d0eeb839074760617f033ad5a40442d2f035cb944bd5a48a06484a38089328c9f7baf42bceb12b93a3683831cae275f07972a1d3a27c87528a327d7af9)
(k 7 11 0x86bbc75be441d0177907728eb7ccf4e90a5abb11779313adf215b1141dcaf72062bca30e6a52c5de2230305c9833d72a430714a4853aef4bc6428e264444b92f72ae44993a51c4c3796225cb3305cb1d8184b9831d44c2c4c18ec34819de4f97a4ed2772c45ee081a367baf5222f5464ec4df214685bbc858ad8dbe45887cd7d1d4e8b311d2d9974156c0deabf)))))
(br 55
(br 78
(br 130
(k 7 9 0x27e913e47ca7e4fd230309f388819c4aa3a49fa56c518b0348bac7b95e758eb598504b29109e711ee3ac1ea6e7e95a057a2441dd22891d64d9c6071d08f95875a3d1f7c88915f9fa3e060b28122566f5)
(br 129
(k 7 13 0x192224715fc7c42da673a3c5eb14e91662ad8a3dc55a45122ce02a52423c91fa0a3247cc56485eba5ce9b0afd6c64c1e220ab48afcd3325f31324e9792f839ca1568925e2ca6c2c8bf5ea3c4bd36b380c7431489558c564bac112d3112aba0a32f5)
(k 7 11 0x3ac23a6327c26d5d91b94574759374b91bbe22f70eb778d32b5cb07149182ab12eef85bd472895d7e22859133d57e164910f53ad1e599c44f87348a25a64acad1398fa449ca5672827a452b93c2c4ace5a58e54b8ad2568993c455649ceb04f55873afc4c98ab442e4e1ce2675b1592f9266839ea46c7797af78e87392e9b57834e0e8dd7cab1a65f956e50d347847a457e4daf483ace4f01)))
(br 72
(br 94
(k 7 11 0xeb22a86a26f9404226ad22649e5e89a0c0c7ca023bd0388a1af7206147278091312f55a25f211125f0355a24b911d4be0695ab5eed311d8190d445ee47447aab278087bab4568819ee891c557277cafc40cf7868bf3de02e72569f9035746d8ea261b4b91130d0f74bd034db15d705)
(br 134
(k 7 13 0x1b50313705105369640bf97a475f2293141d29858bf4389b829947b9a63dd565f8f734cbf36b044d8ef13e5d448f91deab14658a0a9b32b247b97e64889c0ca6bddce3dd1320eeb82b1473a2639e4e1eeab2fdf21a642d5727728bf2ac55c4ddead)
(k 7 14 0x1010c57b9d70520a23c69c7c478e244a7c32a04699ce8296427c3d82b163a5685698b11141979418fbd449da673ba50536c0c478b244485bd65a4e55d1ee971cf031ee2caae3a3d4da1b481c4455c74f556bbc828e234cc9414ba4bd132fd05224da21cf724ebf08fc0c5dcfe261e53147e4e7baad5af9192202b92e8b936840c5918d1e3e63f2717e978ab2fdf27bcc55ae5)))
(br 82
(k 6 10 0x94bdd0740480acc41a023d48ac0546404ad4bbbc9ea3a368f72242c9e4c10f2609ee6d558418c1479b5a673c0c56889698b31b52d1ee449013cab556f9)
(br 86
(k 6 11 0x7babc3d5768f0f29b1de7b8b112d599ca7b9c4434c6434f92787b9b63a794d879578e55c88fc0c59c2dea97)
(k 7 11 0x2cc59a6c59a5c83a0a9f13641cf74f9b45c840d762470157b9c57977054daf41058ec2d662ed032e482906af4f81961640c96a4f0b7aacc3dcdab94b87284f966732ec8ec0e1a751ee81a1a2270374a0a6d4dac43acf22067bb04759eabb368749ee82bac7ab04b94b8829eeb94f8c52625c9b440dce82af4868f53bd034bcf7368f75eb053689)))))
(br 48
(br 86
(k 7 10 0xaf12eeb1922cc49af4e56989777c1c2f434dd69f17e25d56ef88bdc44e52908eba09ca44cbf13baabdc3ddce13b7ba3da6a507964bae23031de2ccef858b30909b682d3282c981bd44795e245ca2e4a50f2af4f898a457a2956701)
(br 94
(k 6 10 0x172a31ee24da682aa42e5a634ceb5584060ab94fa244149f6983ae0b2d11f82b4cf75587b9a673c0440d3fa1a3f055c8e76290322a62a8ca1a620e2f78faad7e91)
(br 54
(k 7 14 0x20640dd6c11071cf034fae42e53e2bc83a06b94bac425c8f578f72acd3758829ee97242d37a8f712e9f5caa472a06222ef40d8a222f71f27baac11247be5039789fbe626445ee74b4ca087bcad3f40d1f0554881ba5629111f819f277962206ab0f547b4e5e0f91970347b4c7caae262e47aa3deea5)
(k 7 13 0x166a51074f890bd4414f741e4241507a0ae5521ea74aa4ef3e522222ef3e54a2c4a91de2adf2a526cb47b9019a852c056612e4fae44f9029123e47966b10e734c7aa5818b1156a577832ac4b972c7451873ced054f9054b96219282966712e552528729f274a0c648a93e60a8f488b120282a0482d7440d075cb963a1c4478e989838a3d5ea91f2a51d27aac45990554882a7e4272ae65a5d))))
(br 72
(br 130
(k 6 11 0x4bbdc17444ceb3d51e6d9faa49991f44e7e1131d2e4559733f4adee34cab2e49fb15d6bd22644e661631d7b89faa44498af775c3423dd6f925e3e63e5ace713af511e629ea5cced139f847a75d703)
(br 129
(k 7 10 0x4a51d1f32f11d4b9378a90d2746d60cec8faaa3a66f0b13a56b2c8ea0e17f278593706d47c9c2fc8f8ecfe762245295a7f27c4ecb65da3e5ed312f8e93a2763e49e1a62b2421b4d938bbca63a8986d0b31d2b4588589b55b0d9d91317e9f28d7ae7)
(br 124
(k 6 10 0x10e7bab44eb24194899ee979651e1d6bd44b4c5686d47827a243ca3e5e27f1343489a3dee08a9e55a2752d1e512eb3ddde27f1349c93a26f78faac272a5bde2652d0b2ae4ebf)
(k 7 11 0x1ea445eea91153de02bd1117b891bdc2fd3a56c9e02e520213f3b25eab2d647696395554b6764fafc27f3b4bd524fb4c5e92b4ed3ee77bc3458a663d69611262c2cab518e711347aad5e48c91a26bf22686aadee1ef233244450d449154450d56aadd6ef))))
(br 82
(k 6 9 0x3bc7ca0631458ab5de97027e5ee9819f2d320281877c04408f25887980983039db9c3ad017785d84b9e55b11106c1405f2ab)
(br 92
(k 6 9 0x40c81cbcf70ba89107728eb1565fbdd7a15ae72fe061eeab54a4c52d023963a1670120683b94ba3dc5fc0c40deee5368e540d5a9715e25e0e2fc9fb9e0639c2e8da972fdee9f)
(br 87
(k 5 8 0x8f0f53692e20a3dd56832ed1ea903e49f38c158a202d347a7488879919016983cc05cead)
(br 117
(k 7 9 0xf93bd5606d77aad825ea241929325d662acd34490d1746d47aa464897aacd347881cf440cf321222f710e7b888cec85aacf2ef4bab44167e25cd3324fe18ac934c44aac648b3699fe5e0f993b247ba0e82a5c828c9548c97c90b72b4d1e4ac88ab456b944ba2688aac62b25de9d)
(k 7 10 0x224b128c419a6a92b42adde32455ab5f29d127809ca778559a6bd394ef7b88912eb12b4569129d81c7477a06368a310b96a5d62058c2e5a4d12e5588f6988fc860a6d54881b24bb08f69aa442e4e975690321c81903438b311e46567039dafc27c85acc97a7f039d897c0d0ed30f749e26ab27e1a72f47e0623c897bc153af5)))))))))
(br 62
(br 153
(br 130
(br 92
(k 7 9 0x3da8c4fe3e9703dcfd46bd24239c95c7d4647d2eb3065c1ceb166852b2a0a45421418f9037fc5481a3eb351b94958e5758e74fc8fb95033d86b1ce7f9ec41a7a8c9218fced4648ccb3ad5e1ec8fc0c8fcfc2be963793b8fc852e9f)
(br 137
(k 6 9 0x4e43c836a6ca39f8e74fceb4ec0c4f5220c7014e82465e4055e6350be42ec0de4f8d9414067e91122af4d8f94fd46bd)
(br 127
(k 7 10 0x246e5081819cb3d23e888aaa36424857a4751126f2181b148f97a1d68fa46a172ba44847293e48d44e227cbd40d062f49b0338e69fa8a844fac6b70d05da2497444215432108550c353e34c91a2aa1728469a641a7ca322a44a6d7b01)
(k 7 12 0x2aa80be448d42e52f48ca02868914057a27f1f1414651550c1dcb3b0b3809ce2ccbd434e58f820c973d97665dac65cbce78189f3148197a72cf44887b5087b58c34224974f8895ec05ef1d13e4ac9f7b850b94f99784bb1427ce659a744f966b12f881cf5190b10e5a8a861af71664353e4844ed45cb07388e54ad0320e9f658b33966eeb))))
(br 94
(k 7 12 0x5db4c830ff405a62063de02e7222106ff3de1a3de02d3088bdcf6bf48ab45da320f2ff0af909ef017382364220cf2ff202f7699033dcff5fa7c3dcff6989f967017389dc0cf713b8abfd7ea3176405ee749373bc4565f012790314689bbc89c06329b)
(br 124
(br 105
(k 6 9 0x49c89a96ff21b2f2268087fce61a22aeb3fd139e93d40450c344e88350c4cc75f1d6658ff3d897a849ea029d319668710d939d648480c55ff4d)
(k 7 11 0x22b532265653d7f875a4f154f6a6632368a91f9e86389d7c8a931ac8939ff159ed3489ca49ea628693d80880cbc80bdc939014555e405fe445d73d289213de53231d6a990d4f5fe2274510188d743ae2289cf427dee3dd2f0daf84f50aa126c44e8a9ea74445d6205fe9743898c6c7bc34759fe80c869ac9))
(br 114
(br 148
(k 4 5 0x86a32fd172648a528e33030b95f992f7)
(br 157
(k 6 13 0x28477a0c4d94a09ead09e9b27d1a1fa809fe779ac3bcc64f9e4e91fa80bdd432310d81886a849f7b903435de1430d7fb241e4a38fa0227b1507b50c35017fb4c445ee28e061830d13e51c55febf)
(br 175
(k 7 9 0x115435191197ea1a49e03230bf98a022fe06758c97bc443ad4215e51977197e8cb3244397e51c66061424eafc5093ac97bc7420e9621c73759763dce911550afcf652cbb1a67b519152023c9d32322286b2536ff)
(k 7 9 0x2be0e2fe4e75d4c465fa2fe071d1a63ae322fcd331cbc5189f28da66487b5f89b3ac27642c925e90a96d31424eafcc6ff17e15f073aea6232fd3dc47cef8cc0e3a28cbb3acc92fc196a12e60ed3978eb304bf1424eb24809722949d31b4dfe87))))
(br 119
(br 134
(k 6 7 0x44c5889160bfc758a34bcb18ec64489d6234a1578ad3052f230734d8c14c5294884dc7460bfd2ec9)
(k 7 11 0x15ee717e8c91373c0c62856c867a4744fdc662ff1551133789f28cb341629295c955139aaa05420b12863a7fafc8ec8c5f9624551b51b9e6224694cc43986d2052e57cec508a3408a358c74518a31644e9ce3b138cbf412f2339d720a3409cc519ef5d8e8f72767fa5f711727fc850a4bc3de475d1fe1ce3a810ff64a3223647214d88ec649789d90946e709b4eb24b301))
(br 129
(k 7 10 0x242ff06d18dfe4367649d1312e4ec7596bf18a0cb48c75130f730672ff8691d0b3305372f80b246093a4793e5f893bf50d9488f2fc5c9831f8ec647f880a329f9d91d3fc9e915486028ccecb649d1d27eb91219e9d2ff44cf62949f1d29e9219bbfd76e7)
(k 7 12 0x8cbf4f717eff232b13247b8af91a5e2bca37fa844648cc763e4c51d2e5ce809ee26239e031d445fe3dc9e9370f2d31069ba8446b14b98abfc192f739e3a39e7639d3b1cf4d0d3a6d55ff019093140434cc98ebdceb2025f8714043da842f906b169838a02bb176d364bfe1a9f21a08cb4d4a5f2568ecdc5192e4fa56b97e8c92430709f90b9e02b3)))))))
(br 160
(br 129
(br 143
(k 7 10 0x898b34f54d1b5eb2927a06350cf6267abe43d5f21426993b4d30632284c10ad5db4c9eb962aff0142a377c645ad46698c15fae5ca1b44bbbc69c4deb1d196177377a89d455fe4fe26454b327e4f966474ff72a5d7305)
(br 77
(k 7 10 0x1f31307928e5f151137cca49e9eb211ea44d2f80b243fd2f9e84889d18cdf2f898ff1ff3d3d66f0514644d5a146a12c4909e67a749271471d80b9c44e4e49d1e4f889c75059f83ca3c9f1473f73913192486724fcddfe24272a843f53f39e72b12f4484799da5c396527fb05df19)
(br 88
(k 6 9 0x69875db60ab91ce7e8eb82cf449d2b88ba48284ed82bf8e8b330642f51263fd3e0bf899069360976172ff3bc83518ff1fe75cdc5fc4d3b19)
(br 55
(k 7 9 0x4f480cfc9ea022033f7389ea45df2b27a748a58c8bb9b897c6c52aee032712b3bd278e877a8497b0642f512f2f90765890cbe6e0a151c65deeb05db4d4a252318e734d7a915689f9fca350851c6c82bac829ed3b13)
(br 44
(k 7 10 0x3d4bd11b4851d7397eb9119608eb2fc60b9d72a30d3908bf0eb89a0f451a73d8893d17ef58eab44185d94428e333b7383c98c4f91f3b11d465fe1fabb97a1da6a51fe3fe228da423247bb4c9eb9c7a8f74fcbebf8e8ff1272746c529eb3b3ae6e32474a3282b9c23cc6d30c13e496bf8983e6268eb4c89a3a27a51c7676e7808c927e52a0ed32fd969d)
(k 6 8 0x2e51325690a26e908ea42ff3be26f51ce5f91339dde445217f85cbfcbf8ecf444c832e5fe106a325672a5ddf19))))))
(br 124
(br 143
(k 5 7 0x11b49c93c1ca5a4e7bbfc49e7b1312e2855e62893abce59ec548d9eb05)
(br 77
(k 6 8 0x93c54319462b5d71310193a2b1b0f744e8a608c12bd7b23097c4dd64040e75f31c4e4e53636c92263149cc06362031b236455399fc4e5f05)
(k 7 11 0x1fc2b52641abc7588357af4569134eb2493a362749497aa389afc2031b4e83ca944ad1b27b13afa74c64852713b1346d0e405135eb4c3148da76270523662850c6e0244439c6e627a915415d646c8dcdc285158dc064e122ad1a6a528c48a025f9922bb2f82a7443a0a28cee27e2b6be7f2be2b65eaf31a86266f)))
(br 114
(br 127
(k 6 10 0x11598a0cef0d38aa3ab9056b4c4e94660afe223a4b98e964908a38a8eb4ee4e4859291a6c574e91a6ad888b93a47b98ca5a1e3a28477ab44b94b519a6b98ac7c8091f5094b4552147d7305)
(br 130
(k 6 9 0x47e77071d247c9b90665c1cf750c748c97a06337cdc9786f83b2d42eb09f9791d3adee2448d9d6a111b37a7c90a5e0e20e9f966a127c9125e3eb9)
(k 7 10 0x9164cc48a82c8deeb8c921918439ef314644b9a6aeba6222bc970a19ebac1223bd42c998bdc5c86321c93a7f3b50ba63b0717e5289b2fd8246c7bc75422944ecf243a5f0714228ca5a5d4aef8cbf4236a19787bbf55d136bd1ee1de793a477a7ef74dcee4701)))
(br 119
(br 75
(k 5 9 0x7bbac23290bfe6e4867622280bde469b0751fb2b486228a9073fe334b14b7f9ef1f)
(k 7 11 0x137151fa730c988a027e97a44582f7252326228a8f560bac46e028a9012968d88189bf48a915107399f9d61827527c83a5bfe323f4f50964a4bd3dc4c256c1a5bfd7e13645696ff23b1b73a8c4095d2c9014557a1ea5926e42272b12f48a915a5a363220e8fa2a3f4f5406475d23a7e9018aa0448deb2150901162fd1132b4bd4dc55ceaf))
(br 94
(k 6 12 0xaf2ec4455aeb015e39ae6369f28c2bc44aee7e9b7393d2dab917648c4c26d224fc1dd7050bf34e22314518eb4fae60af71059f91d28caf26dee1464db9e4e49c82a2651cfc44ca39fa6e2b01)
(br 89
(k 5 7 0x4fae45c93d1730775c14f520e4763646e56fd20e9392f14682cfe3701)
(k 7 10 0x9717cb98c8b9234a125e0aff0a10deb97585980c6c8d9111465da97192964ba7f057fbf47e8aec76021723796212eb9a5c74515065cc7e0af70c52e5ee3dc4b9eeb93d42e5eeeb8282edd2af1eeb90a165972eb838f54551920e75a2a632b65ca7a20ccb20e8fae5d34d0f58c8ad232c52e62b3b196589421649d6289723f195cc15ff21)))))))
(br 130
(br 89
(k 5 7 0x27ee73d47a8f927ae54854212f291cb3783bac8d9a69f9ca4fc4b9a72173849c8490c1dd6b9)
(br 79
(k 7 11 0x13b579ea276afb687cabd963944ed463dcfd731f090d2d5f070f621a2e5ca2e6426ba591522a316433b4ad4643465c85a6ff2023e437937015788aa0ee55c90d4fc5465ef97ac6c7a951394f91eb219192b48c5ca1b217f886ca45cc860eeb)
(k 7 11 0x25c90a729793c28c9790858a8e732b0a325eb73f13a23e9d09197abd02f913f1ff014e897abc75a8c959cc4853995a7e9720e918839ee978e895a5dfe515514e5217593d4204f83939485d6a112175a8c9fa568f9294844850ba2cac9e975cb94a583ae96934889f9454bc6f27a444bd020de4f48abd360d31bcc595bac484c2759018acfd46bd)))
(br 94
(k 7 10 0x4d9cc13e0277c6c5698aeb1217fa02bb1f28085dc06422ecf2af10d3e636245ee45489c34f714b8abfd46bf1278689f28c51bbe2a136af136bb22aa380851c341963b017bb9c7f84855a9e828a8c28a7e62ff8a8f7242518eb4fbfe1a1fe9f7c9072444891a37ab48ea2aa327e02d3)
(br 114
(br 100
(k 5 8 0xff1ff1d1ee1ef111f33d1ee43c760e4451d7fcc426dfe244f727e13cffa5a5ddf0d)
(k 7 10 0x7cc6c7c9ff2109fa8dfe7cc547e8a37fc743990648450ba4ea1e4e90a18694b3acbb7fc86761d70d3e45cbf4e994c8c475272625cc6dfa7c9294351d24e9dc45ee47d2b48c8acecf725645676a37fafc2171548450c75d223691cc4a88a198c75fa41c83c8e024053112785a36877c89dcc51f2029c850cec8798c551d14243850c353d9dc85fed3))
(br 119
(br 115
(k 5 7 0x1293ca2b4b10da5c848aa424550d8984feab2185a8c26e022861a4adfa26e2aaf)
(br 100
(k 6 10 0x43696ff129489013d50a484f94351d21b1314248982f539c6c4892e435ea444f94a626f7216899137a9312521e4f7afcf622eb)
(k 7 12 0x11b2371d25e1d72f28d01b8a52409f31522a25e3b210794869626c27cd64ad068ad2d5e242a1252791295099c46abe363e51512f1114260c35d72308abfd0ba592b42c9492985d2d46164b12743da143d4f9436be1830d9d860bd486c7646730b24bd297aa1a3d616a38d84c529afa771b0c1889f294c4deebf)))
(br 89
(k 6 9 0x21ad3324476b64752b9b923146e7256d35cbf434d23868bf2628eb4e16f509ba84bf1823cb264e2fcc98d9a625ed34ddd6f9)
(br 124
(k 6 10 0x649a7390eb9197e6992764cf446cf7485926997f4d12e6989ea749764a1c90844dee0f71393ab57e4c5a621a8723686a434d649b40c939cbcbf8d915435d646cc934cbfa69232fe529f)
(k 7 12 0x89afc51b4ce727e6997eb1136c903ae56d3b8ab644d011465e578579fe7ba0c3dd370127e95d6d2ea11152531b098c6d7f117e8649a71b808172e774c1c1a715534a219c2848d4bcfc9d34ceaff192699077393b1768d8ff69d364701908971d6792c457a3675a84bf1762ee7e57b9c236f5978909d42862a286433b7fb4c2ec9db4dfe8db261a9f)))))))))
(br 153
(br 48
(br 92
(br 130
(k 6 10 0x3fe3a9713f7e93f12f2b2eaa42067b3ad0a1ecfd27a5d48b946991f418835792350d1f559010f642cfd46bd0ea11247cf675cac8ca3f03122e518b212e82fcf6912257a9f)
(br 128
(k 6 10 0xe75188ea1d420d6634bbbc2467ea154215a55c8d22e51564bc97a154234ce7518ef2152eb31239e9ee97a9a2249131891a325d2b6762b4ea9f017cb3aaa15461471d262bf2468eb4c2caad22bd)
(k 7 9 0x779d234d1948dcb0712e5062a8c850c64e78ec0c4b9ca14a1a67b50b963a4844f946bf17a72b4c548877293ea18abfc2a4e550842accb0a86521a6bd1238d89f2f63b551224b9532d1667795248d1d72a86623bc36acc8125241aa44b8e61de739da529f1424fb9632fd)))
(br 128
(k 7 10 0x59b04bd07bbbe3aa10a35e8e53bc4f9cd4213e972ed5aff0165de32d3e8d508bd0f74191a9f56abc7788d7c9153f5ca0c6e5568559645f95689262ad5ea4427cef3963223a9f205ce48ca6b9cab4489f156e5568358733dcb2ef0d61adee9f2323de46e5508e725eab28d66a5)
(br 86
(k 7 11 0x2457a728af3ad3f111d23a447bae423acbd1a6e588c1c88873c454a47472c4523030a92f446b96422628311e2427939bac318837297a395212f53e6b0a99ea26909ee2a2069588d9ea6239dd2a93943994a3a91f4f5319da7c41af622ff)
(br 98
(k 7 12 0x6d1ee3dd4a578af2434d2633b3f45f9922965a324bf9dc448fa2281a43057fa7c41dd652acc47606090a84c71d29a9f7f87fa5c912942ca85faef0fd4486493f3d10efd50843bfc55bac9195682abd1a48cab52be47595e2bd3e1fe8d518e72fc41c1522bd)
(br 116
(k 6 10 0x394b307fa0eaf245caa10e58893f14246b960e44ceb818515ca95c7c9fc4c81a562328f9fbae0a285111ca4b54d4f657057faa4bd)
(br 80
(br 126
(k 6 8 0x1067796c778837c8ef3e5fe72898a32ef3963a871317789ebfd13549ca1deff27a25e87aac4df29122627d9625c72c65dea5)
(k 7 10 0x1ce97bbc4f64227f3d5491d77bfc13eff1cf1d9ec0c1d69dc6457c8e0e0878cc760625a1367b150c198c75fee5121578cb758899fe4ad3f75a355227aff20eaf0852691aeb72c147f8eb242ff15313468a687fa1e5b0744e6220eaf0e29bc9c1cb278abac41831c56b61ac830c6879bbfc4187b4890e10e851925d31c4e7af9))
(k 7 10 0x17aff1523fd7b111667784adeee72ad522ad7afd1076991f3bcff5192334ca52adee05dd7dfaab89be447606778ef578a913eb313f2a4c1818a927e0e8f20682a25d640cef2cc8189da7cbb7ea254b19)))))))
(br 117
(k 7 12 0x13f111d2394d33262a0a543b96322cc90a7cbd948e588c1c62915475424ddd24763303089d7d1e2429f4460e25c4fb4dee23b1912e305432377c3444d3a5e849e7b1527b135085584ecf5931317664c558a3bc27da6f786be45e93f72872dad664f8afa7f3d4ac27d7a588e55095f0c64f9c5230d7b850b945cacc9f062a457a57e071310a5d848b1472a86064f88559cf45988ea84b972c665f05)
(br 92
(br 130
(k 6 7 0x47ce73dc2e91b2110a47d4647d2eb313e16681518a0c7c7bb1522bd1365084dabca340859a850a48c1ce8b0745522e5)
(k 7 11 0x971cae9091af622f711f39cf79589125c4d98c4c5198ea1c2c98a4754f508852348ea1e6329778ab4ac9f12e948a1464d3439571d5982850b1b10e21d022850b197285991246c4481097db63e2352d9891d48eaa62a457afd1ee9a87590839c8cf723a73a8c91a5dde2fcab13e4d931a695723728a304d1ad4251a142ad0a975988d28c2cd468512b299564bcab2ca457b01))
(br 137
(k 7 13 0x31cbd0509d4d9053d89b15a7b9059fa4473a943d956415369d36c0c0aaa127491828274a555b1424556ad368af20a55c7c2460a69cbc41869a0a9ea7602569921929b2ad235f31be429473a4496358f64bd191f2c94d8c528546ef06b4e9465588d2b55e2bc9d15eab051c74bb40a03054d8ab26c55a3c699054d97f0d0e63d93627ebb1f2d33dd56891ee3dd7e405a6405cead1ce2ed0382b1522bd)
(br 142
(br 119
(k 6 9 0x8cbf5030c7010c57e93d818c98681cca31ed7ebd80a442029d32486a2aa18d852a449765a1c13c919cc80c550350992232fd07591c0448c352e9b)
(br 129
(k 6 10 0x1ee8294ac510562c7c5f83dad6f74be0a73cf465841996c90e22fc152203dd7dee97c15370d0fd4d8cb4385f1c64e73c644f6be5f8bf7b8cb10ec99785ea45cf01)
(k 7 11 0x2f44e96250922e50bd48b9c4c4b3395422cc2ed12bd142e58c905102b31114c63ebd62bf45e84f89b598b3224bf5ecbe3701262394bd88895b145e9cb3d8284d9426313cbd1226494238a7c21d928297a137054fd6c50902cb868528e6579369f0f65549b608912ac9b44af602f7)))
(br 147
(k 7 11 0x2cce52222461af72460ab44a449b5e8bf246a1728a559bf464a6e3153188850b94c983860b2427a7ba5e6338a461af90e988a1a4dd110a172c654a1217ca233722286b24748e988c65370313d4e95a8684ea6c91206a5408a52ec8ca469b1361428552922ab728ad2be55a7455a956624655a6c34e1a3dd124d8e7478ab5fa457b01)
(k 7 11 0x3f5054047ba033511b41d4262be48c9058f89f1964f1967383b94568f741d8abd0895e88dbf4f70f7778e95ea1b0794857b941ee9b779cafd1df0d1ca3dd36484f757c06461665e9cb1f40472c1c2fcc92adcaf7888439471b47c578af90869d4d0f071114b992699292bc94a6e464351155bddf331)))))))
(br 129
(br 122
(k 7 10 0x23e571d27f1327e90a264ac4b93948cfe3aef23290cdca4a422b4da23ca1485f2153a6d25018ec9ca58c1558b33044091d414db4d13af9af86d47444be6a64fc9f86d60a0c55bbd13b5c7c698cb9f8cb0da4eaadf223446a849d7592b10e448f91b522ab182a5a6e3e2929d2b6432f)
(br 117
(k 5 7 0x47c748d2948ea248c89b2c49d82ba482905293214565e3be3aa1)
(br 142
(k 7 12 0x2c4a509d3053644d4a891de899ca3bc7ecad1349e929e863226ab529131054b875518f24d10747e9289a753641cef11b2aebf2704ea6ccb72c7d0ea109177ab426e7e2ac558895ea46564fc55a95072ce4f01)
(k 7 11 0xad3a519142568ad3a4aa4654a3f5234915a2ad4274888ab4a1488ad272a1225373727e7c89d5989d8391141d2239c2ce22ab52c044e89d5691541c274c665956f95087ea8464a3474af45e95a44aec3a450c04aa9d4d85591222493a5e8f5ec048288d4f62a0c62ebf48d27a9d7ca848092f7c91f8aab52239c4495ad30fea11fa5693a36aad4b13))))
(br 119
(k 7 12 0x2e425ea18a8b92b4809f21cb2f7ea84e6911727a850c6c9891b44dfa7a8b94c6234b0fd899ea3d63b3948bdc2e62214255bd4f91565cc444bcf950c5522eb23e1d7119590122a759158ea84b98d87e887235f2a12e446922c50a175a7ef589a8c2e6223d6468fa0e3f50123b079f91f1014dc8dee41dd697)
(br 124
(br 122
(k 5 7 0x2971f1424e5d62a6874a44e95e6998c4e89136aae4f13)
(br 137
(k 7 10 0x5eaaca5093b4cab489929d14a11e55c9d3a24e8aa457b010ab4491a4e8ab52b145284f24f5343a0a2444ebac41922af3b85d15e1ee6517522fd19215f93cf5229d31a84528e68d852aad765792b18c9b91e156638fc5522ad)
(k 7 12 0x83a84c523e23e91d2e0e0c6872fc27c6350bdc4695a448948c643bf5432f8dcc48d92b17f1b9b85f9ee97a8452922a986495a48a46a18dc5426d9209ae55089ed2d5b07a492b41c3190e5ec6e03270ab979ee8aa0a26f1b26f155098aeb)))
(br 114
(k 7 12 0x9fabcb904d32d425cbac0b397a6f2750bf42bd2712f4b0e71b04b95f058eb2d4203ca5d7220d5f4b7485251e4dba427e93a6f1d2690527b1d65a84284972460ab975c1c06321e924d8e8a4c75fa0cb83c74eb82820d431d197117489188750c7426c918fa364b92b75c1572f724e9182864e912460fe43cbd42a513e509229185e95a9197ae63701)
(br 94
(k 7 10 0xa5abceb1123155e4888920e8da457227f13748e913f48b144f922b91122e53e48c1dd70511b439361fcbb34e262042ed36898c857c1c5d9462455f1362bf4444839d7052462ae2313628adc4455c4dd21364893f11048a6e0e22657055cbdc838579a7151362bca38a9773f8989cc4c918b926e7f1d7b88995e4d9733f17e2fe5f31136b38d8ab2bc48cb37389d44a6c51ae43f91b4fe5e1648f55a464f01)
(k 7 13 0x15ea18dbf42632f8dc0447c44cc5218883a8a157cad1b80bdc14b8eba55e5c88cae5d707155579d66285d1d68d5c9ea284c52bc7bae4f508d5c9eeeb95c1412750c6dfa296b93d51b1495088122572eb8291b1a6a524e0c1a5c752e9b0d374ae425e3a6484fc147488a982939354213b0544c769220a4ba7d72eb8390749c938a526e7e14b27a4c6e02b3))))))))))))))
(br 95
(br 127
(br 124
(br 147
(br 93
(k 6 8 0x122404714cabc26602a307da1c8087b38a64da2bc4395e3ecd29731ab4234871ecda3ed0d40886a64578d28d10d97a24c6a708f3150d8b8c525b1f29b0d84856a1df695)
(br 81
(k 7 11 0x204a096a84d2d0b0bd49902fb2762932d84862cae2e57d497d89dd04a4bee028f0f53166e0c986942812f69221b090c586bec316567dc5d2a4adde2d486a65171023ba2e4cbee027909948a160954cc2656fd)
(br 87
(k 6 10 0x25e2125ab9501478ad20341202c315b0935d2c56a023191e47d01a082dc356a436133b0ee404c64056a8489ca028f61c2c424c3968fda0880ad44c8ad319270914129b4b2590135b0d1f2b)
(br 83
(k 5 7 0x16a7b2567d895063569a47d3da5c292ef109a198e7617afd95839509a198df673)
(k 7 11 0x871ec3dc7c48a03151a63992e292734787325cf71707745c634789d438914550d27ab0c5da60fa489ec870e54398d2efb11e0eb2d3f4812164b49d9589d6489d8098c16cea3da552ec312624d221f43d91f171230911efb39810e6b849f66310931a4c36869424c63ed2a7b4bab439a6286a020a2a74e701478ef4341213498d263dab4b089d2970d61c052eb5)))))
(br 129
(k 7 11 0x4dd8a4dd419ec5456c449a84252ead88cac2b6aa0fad39e82ecad4ccd450b4dea25c4bcfb550a33ecdd8b2105da1d1a20ccb504fa4dc42d5a8332c7ea1662a8c4b8f52b50ebb4c831ab56a2173784c7c8f851cec8b32e6f17)
(br 123
(br 139
(k 6 9 0x1312622844ed4656d74e622c3e9227b4ba341f52ec513b284e62449f4052e22c868faa313e27d223ea8672d3)
(k 7 11 0x1514e4469fb2d1012551e65d2c56831a9e771113d263099da57210fd554c99898a2655b2312b4867a2d6629a895d149ac84e618b2116a4e95a4ccc6ba133350631dc8b4c8d35acc6961314c8619d49950bf445b4e7313071304d61cc8328c4b16a63122424e69f9d87ec26561cc91122ad11ab5106899094aa8cf61321cd1aaf28d971f))
(br 105
(k 7 11 0x10d15e62cbc50850a2c459392ed33317ec4c1d4bd216997e90d9689f2661323050cbd0e4b8c502aa2d0e3ea866f1509f6292a13e8b5e87d1ea80a2d3a1f49f2ec3e8ea5d8919c56b80abd3213a5ec056a11a991f543211012643164296a7c484faa3ae872a84a32869da7e2a22c4c93eb521a489133ea8c1f4913d83d9cd3e1176143a867225afb24296a852e1124aa7d7717)
(br 93
(k 7 11 0x14e3ec8b43ab4918ad8aa1299087568fb4252a0ab15425326311f1be2e404f590931436122d434a9c8aa134d10957a644a92f3191628b154253260a1e6a2b53d3d5312631111156838ab6630915b56a0315afa3410f0d4a89525e95a9691c3532fd1328b8fb45c998a8997e847d1221d1a9f21a7ea5612c5)
(br 87
(k 7 11 0xa19c92b86850ce63efd07ecae1b2d18a556172126a8f87e98b4197850b2e6f150992d498a1b099d91509788a2b371fb1312e2666a435fb23458fd4244388b2d51a48cad3bd331565d5c11a77c345a9870b969350bd61b14ef18a25d5a1df4720cad9884c97a7721c9780c2e42045a360256cd486c2c898a19bbbcc58a90b23e9512b46c3418c719aa16ad25626e6356b16134b)
(k 7 11 0x10d10b9689930dfb1f48440586488fb150ef988859de83868909ce02b510b29911212c53bc31c2ee21f68498cd2217090c6fb4aab48a90924284d75152b8fb4b89bc551325b177793b13f15424fb6285a8e7211230b31484932fd16a2b4c584cdc3e94d1d4bd2a89f778bd1223ea65fa4552113309629dc95901498ad254911fa7d4fa5e96a3)))))))
(br 96
(br 114
(br 126
(k 6 8 0xa1172508a32bc87869bc286621df31a09f447542475724451312f0f9894d2628786a2c52ca0cac99a4e7b318a5a2c86aed0ea7)
(br 70
(k 6 9 0x3ec342427d9888b3ed178084492b4d16a3eced1786a8c98898a2e022ec43a2e1aaf22e4588b3ed17809171f451bec488fa8b8a82bcc73314717146fb10e8ba2e1aa1)
(k 7 11 0x5da9c49a8421a95578b91f42ed0e2870d64a2486a554e4743d99243c35420a1a054eb92866a632420a153c769208bc3d33a1c7662809c425e5a3e87d888b9284989f62a808af25ca318c8714e4392f3b1467b29a4ce2e52cc64bd3343a2e1aef)))
(br 119
(br 81
(k 6 7 0x8b45c4ae9a4ae2e8121622d172588d379d49c921809fa4062a86a648b9392d717aba4e3f5011230d07d73c56667b)
(k 7 11 0x5886750c0c4356216c6b24e7b50b4c95850a2280a1b3b3da9c438abc04c931880923172647d1227eac44ae4e436021f592a73da5c9d88d9589724448e1a9935abc26496a727524491c05a6265354dc508f5435332f1197ecae064c421e268bbd450c044888d80c541a6021f43190ea72c59221d230d9994355c2360263266870e7ab8fd5e8b))
(br 129
(k 7 11 0x4743aa5e3286ad43f44e4933ec7632177210fda0c643e8ee4bd4345c75ea2561ab10d6266563f44cc352a24c86a2e8d2642347d8a9fa868499749d8ea1d16a11ea11d3e9723251d7aa1a812a87512a86a65fa4ac4ca558a43486a2c096bb3ea551aa3)
(br 134
(br 74
(k 6 9 0x26457c2c4ca1e648a35d8c92be128d0af848519ec8748b143d92643901245461771721d62d30c97a9393e93b52c9dd354321e64976f51f54e52c959775d1165dccc9da564ed4d5dc255e63)
(br 69
(k 6 9 0x2c4aba8c269a622e915188722e915095f491571dd321f4af2850e34e2f131428584890ea169821ccaaf2851b011263d90e224c61126321dfaa7)
(k 7 9 0x1944d51826c249957d242655e51c9a9a6f745d47130f67da564ad762bc3da5ca32ee321cc95abc64a5c32512bb31a9c69897878979688bb4e7228c578c551a64b529e9628c2bcc6b512e51c5c4e62680a64265fa28449e3a89264c6a7958a31925882aa45474908d0a291508d351c0487851d346393a9df677)))
(br 139
(k 7 10 0x25c69a8cc511d2ed4e4b51d4b88e9f547190489ed2e51bd47b8752452e25af52c418dee0f66393a9ce614301698c52123ea35461f63ea9c445193e91aa35da545d8abc04f587895c3cbb50ce214ebb0a7274da8ec3e3219280ccc9aa2b0f2ed1a5248e977314643ed4650c05a68b)
(k 7 10 0x8cd3418c4895ec596c4424c7baea5a4c83ecf6a18faa72ba96abcc709232465113a9452227d14e57c24b931932fd0630a731cec69a1d3a17695c242bd1f011a6f5ae87329c9d8bb43c265a23d0f2ec1cd771f046c251e1ccb950c069a1ea80a742e66280c2c4b9013ab4c4ea32274a1858a1275a62751a8709d15e34a351d8085db4dea9907d98891c263215e5c9b4859a69d2624cd428d80d351721))))))
(br 138
(br 129
(br 80
(k 6 10 0x1cc6710ed3292a0b9434e7a8686697335a090d90a32286872e485a46928b0e633865a1c9f3c887699ca2650d26749465168909934ce51cb3b35a1621cb91f51697)
(br 86
(k 7 9 0x45c5c5d9173314d9bc244c9ca458ef9ca129111634c8b4b89acf61e47cef0fad33166f2104d4f246d8448b166e34caf95f46a2e7b111124987943932165353948497248d2450d173d46865a7c4f9273728697698a59f54332ddf41)
(k 7 11 0x17645a5c10238ad6321a6bb1a677c8477a461a334bd4f43ebf445bbc0fa675d89165c7c25cd665838a1c475971745d0d720719e92f2229099e6e42522bb62a7c2f4f21f4b94b90d464b94591921a8d316122e5caa3)))
(br 114
(br 80
(k 7 10 0x2892e3bc4b98cb74b0a745e6a4687324c5792e639387d45da73b063939171f5a625cd3ad9ec10a631542aab66a2672f7787d45c1ec9a3ea1da61ed1a8b05c93422d0ead9a821cb931a5e4e1175b468970f65305526a1c7d2e5a6fb)
(br 86
(k 7 11 0x22c49abc970973c8b8879ada5e8b126438f621df69738cd422e732ec4b98d0e0e2973d86349c9c56c3190f4b45bbc0e21c5723ea5cf60f27d4f926d31f69d8974794d2233b3d959504a9a969dc4448d34a61a64b9ec6992efb10e3d8c6bb0fb9a88799a6e98a2eb62666b0c6bb26e43a2e5e8d)
(k 6 9 0x21a8d0579468d1166994e899888b11ed3116a7122af122a380af4409263bd22244af14b31a5c97863a194b77a2c40a4ebb5383ea5c5e8989c6860a74b77a2cbb4f897b4d46b9)))
(br 94
(br 81
(k 6 10 0x7da4434e423bc8d34e628c9f44893e97a32b923a2171d22e7dd8d22c50d3288fa26f214c51a11737444f218a779bc8d48ab4939de8c9a701)
(k 7 11 0x3eca72160ce9f29df70f0b94054321afd4f8a1a7c6711b015383ca5b350b99aa868d569311722e66a7ea329f12f9aab47e92f8ca86a787a2c56888a6221e02fb22e43a2d3ed308f24480a6449cc53bd224c9ae962d41ae0299286a79d83bb0e163f4a4d0c8087956cd5190b911a3cab66aa1a334b26e73c2d16af))
(br 119
(br 87
(k 6 9 0x50c1de6f571428092212c8098d1a24543438ad0c691c05334b1325ac2ca690e24e9ba1c809dd32cb)
(k 7 11 0x10ea129c3c84f9e69685a5c4c92d15a489e4de0f2994f899259270ee9925b176584cb9e16a303a932e71234f90e97a589ba2e9f39c2e4a19c8a12e6024bd5a0fab513eb91213eab49ca3a5689722602a1ad98c8b9ce14eb92b473a86b67b99a2c4c8b9808a14f95a07d9bab44b90ea1093a1c7d5083ea5d5a7bad8a310e4ba2e962d48bab44388727e2ea126596d3))
(br 134
(br 79
(k 6 9 0x3c8cefb32c4258aa59017da5c7e89162a8c4bd1a24499a85fa2d4a18ca2c4c9fa8c899224812458abb12e0f665a862e20265a850ed3)
(br 69
(k 6 11 0x7ea174b1a6285fb331a68587ec3ea624c631d473a6487a58631fa8799840922a7a194c2bcee7384098d4e2b4a14387721ce74ccbc14e815a90f3254319)
(k 7 11 0x20296a129721e21da619cc94052ea112249c84932e745caa69a8c489494053242cbb4babc49cf658d3b4cd4325c3199ca37d88d132635da9c20d014b82449965c3c4bd2d4e1f70f1017da5cd350845d426495448b14d35189142ccb08d6593985a655e77)))
(br 139
(k 7 13 0x7310184a5c4b94ebb28c50946d303d9e52e5182b496a84b93d9f69728c56d72bb9a8fb1ec7da8c3d8fa25a7148aed8a1425698a809eca4a02fb1123e87b62aec3e95a50b2da69f1318789eccca2d5c5095a5cc3c50e1e516ae639a899aae4453187d6c5dd151a0fab52e40f76350ca613c3728697a2ab44cd43299013eccba2a85a68b)
(br 144
(k 7 13 0xa12e4468f2ad15a9ed8c4b9462e4b55dc644b9461373ea6576c516a2658a5095a1ec9baec56942cb3eb4c1944d235325c8a690e7123480a262c6a5af7799ba62995684393231cf4cd12e438999bab480a1e8d508b9080a1e87468faa11234dd2ead698a5a1f31858668fab514d205413eae44154d468fa66a86328b)
(k 7 10 0x2850115a22cd3508a180897a6f4b15a628459cd4333b898c4051931546404b93157669cec3ed2e3eda60bb1d2033345845a35722668b5687da5cd32ed8a8707919aa10e262d8c62c252e14c80ccc98a030f4594611b0131576315a699))))))))
(br 145
(br 75
(br 61
(br 74
(k 6 9 0x46493c350915749e1a55e133b0911f67156901204715388b394d350d344069a909ea28450b3469142b931866a84ad3c97717162619225c8a129eb305)
(k 7 12 0x2e4ad285572648cc144d480b4d5a5d85ca3262a0c912ed03170c53f5ee2e66a2e4d331519908b91c4c534cabc662e9f2926189f3992229cd249e330d10d0f3018b9176989945e4eef21e93a862d48b8b54269aad34858ba43ea84ada2838ad4b11219e86da6a3a27b213e9fab91179086328b170e248d3612ad24282a3a7ea86b6e5))
(br 41
(k 6 12 0x162ef3943de969f266485353f5ee4c94382a2e26505498699de8cc84e52124ccd466973172428693d4c50db790d416ee5ae6f5931a2c4050d3964efb10d3bd330b)
(br 51
(k 7 11 0x1fa69b945da54ef1ca21a4d0991a49b3542d193f516c31f6464d6425051fa84a0b45465160fa994153720a868b58cd5d769f1275d9f62b6aba2c3964efb3989912abb5785d9f645a345d9167da05721cabb1d229e1a8b12772becd263)
(br 161
(k 6 8 0x18c72bec77858d15ca425194f9ac868c36488120a9330dca17c5096238d1482a2f194f90d2d486ab48ba1ac90c24088e8b97ecc4e250b947e8b)
(k 7 12 0x8c9192021a53282a328b9089a98a29b3131d6d1924e9a8d28cc062e4661a203350c62ee2f310d32f9263ecc75b0fa74949388469a631c255b45729012b4e50fb45d2a2b4b572aec98931425358093515ad390856e2e1a6133112a34c0498bf5ca2561a435218ca2c7f57)))))
(br 87
(k 7 12 0x8ca048d0fd3ba6420d3a48b9420d3a4893220e162449935af411982a84236025d95a9990851542f7728fd46485a322666b015ea2c3b9060f739e574b4989d0cd42656953988124429a5e93264d6264ef0ee41a559614e95265761dc425014347e4348124e9a4360a26b015ea9c4a880af4a6f709926abd8088c9fb2f1335786b9d166d)
(br 93
(k 7 10 0x69c5c21a6739d1745a6439d16434f658a544664e24e84c661a2e5191fa8c9ec4be1e2430533a351619c66a123e881869ed2aa720a1a69586a321cb572427ea661f5a6679b8fd4d47e92f9ac3c48632534999a9fa3f5359999d4e26a25a84a561b6f04ad366a7e9218c99d57738cb0f54366a6998a8cd5e2e9f)
(br 69
(br 123
(k 7 12 0x29305257091d23a61221e8ea65177a8a18085ea9c74ad466a84c7351d215b357a93127a134a7a6d4456c951a69aabcd6024ac80933212622af3580c5e1240480d44a8d0e0a8d15a829217a850dad4b0b91ce425ed6c6925602d3050a56565e8b1285cafd)
(br 135
(k 6 9 0x24298a1ad321afd4d42c4da264f627305162bd1d45ea1a99ab9dc1a4e64287acc442a36b61c48d21ad34ac5c4151d436860c2630c71712f80af66a41498af5faa7)
(k 7 13 0x1174344150daa8a17286710b5780d4421abd538bd73a2f351ce5ae2eef17a2e5de72a1afd1098087b729391424ca130107e3db94212ad40539909015e84ac05ca2b4a1162958699eae4853939415a9f2869a4c8fd5e99e6e085809199cd5e2ed3)))
(k 7 12 0xc32d5093ec729de7b0da45cbd7d8ef3da9c4d4fd4f9275388b94f2b13e0c6a74a9ece70f0a72869a98a4a943314a29f39943286a720c93958930316421cce29d29291a2a7cd63944c8e229dfa62a7c27885218389fa62a7c7ea9ce6953dbdc3968224eef4c8e52b612434e55a84e4cf57202f70611f4b52645a9deae485ee0ef6b8b9ec484fa488918bb2d3ed3)))))
(br 152
(br 94
(br 68
(k 6 9 0x1ca978cea7033a9ce5428728cea75a8fb16c7d9cd3b0f09f29dfa21429cc73523b0b0854f86753c644f8674bc6953bf61e8b1014e9170de96a2d5a2328ba2d3ed3)
(br 47
(k 7 11 0x3eca70a7274b629c12db59c53e16b38a154efb39c3c18e86435fa1cc61143398ad30cd45555d85a327eac43e97229cb59fa9f38a161e8b11622e8b5693a1f488a6ea1a668b22efb4fb4c3e90a8b845dad3b99890a328bcec8cbeeae1fb2b42e4ea3)
(k 7 12 0x15aaf1162e6170f24e2b5a6e50b5728ef9989aa2d0b879a71d0b129e1e29d5f1909aa17214cd5e2d71d04c96a45dad57a5c85a69386987346d3447aae52c8b3ee5f3587c04264a7879a624e39cad0b5784fae516fd)))
(br 114
(br 61
(k 7 11 0xa143a2e234fd5391322eef14efd51ccc2d4a12b51a282a17ebdc50a6a25c569425398e8625cb1266a17ec3c539421faa12b5222349323d6a57c1b61e426ab5b0a12e4c6fb4bc9c5889d99d2724e3ee3e9712e89c5d5a1f52721c3ed04fb10a89c5d4218c5cd3490a273b49c89c5d6ad30309f4891c56a28c9f5c962445094d52707d4bb4d5abb)
(br 75
(k 7 14 0xd322e8b23a4450d475134328c445a608bad94da5a569dc2443a771146d5427cc31d61e1ac8b2434b15b0f469de04543a2d3b1f71769dac11ab561a3c0e2b16986921d1abb0a14991a27cc3288c33a887a2d0efd0469c4894e8469c4434d2895a8fd474855c838d0c9f2ae93a1c288c215f113882ece2b534a355a2bcb921d4263)
(br 68
(k 7 12 0xa110ead25ea70fb358c621c852849d2d8a110ead29ce70f09327eae18c53bf6862d51ef713a4990e4fb4c3489f28899cdc50bdca7318ea2ae9f0e28f8ba2ca58757e9a61cd1aa311a5183190e8d5693ebb)
(k 7 10 0x49d22a7087538bb4fae4498778a27d4fad4434fd488714f926b11579a90f45e9a2ab277491d3f4fa9d26a0e65da1c31a4e4e27c9369ab43ed2614f2b2aa31bee1e24c9f7b8ad10e9d27da613eb92d49d1d25c8e2b126aa19a6ad45842a7d761727d27464972851fa9125689a2e9da35465f))))
(br 119
(k 7 11 0x27689abc27dfa1332157895bf44ed0bb5947214bd2c89a7644e9644c80a724bcec4f9324bd2e4247445844ce54b4cc4dfad3116284a714ea33d84e9474d4f445946f58b87328c4b9ac428854384499cde31a2c2e4a12c51610ae7518a32c52e7b8e84b95e519ac2c5a67b0f63187b18cd28b86ccca08a7888c932e1a32c32d3a4b98e2f27)
(br 79
(br 139
(k 7 12 0x62cb46597319035a5c31a2d1a1eca362ccc7d8f614ca1a571911a8cd6ce614c29a35350a72e6866595babc65170f2760e6713151e4ad3b0e64b8c587d6cc6f719622280a3229a2c87a02fb1ec1f67242b2ed63eca9a76809ec42b2cc6d30da44a6a56d578c90f424489132d6287b1b49b9967d225a6bb)
(br 134
(k 6 9 0xa4b1495bf465b4ca5a8626666314d39d94c264a17e93343d4b0bebb62843ccd3b69dc4878a5a870f3f51669cbc95a761472b4ed066592b50d4b2ed4f19)
(k 7 13 0x43d09096dc6234312d84b1414628d2f4b1733307af78ea22282284b9a6dc52f87bf45c8a34b8fd4b46d5d8a0bf54d87c641734b8e91d7b94b0468db4da5aaf19848a72e4cb3ec979098cd2c18767319332b87cd42ed0e1f5322653b4bc809ce296849c47d2861f4d2890f2ec87a126312f87a366a43c4ee6b09628874ec5da644e8b53691b010fb096989d8a5a767da6c263321)))
(br 69
(br 139
(k 6 11 0xda476bb0f02b4c74387cd42035d214979991118dee0aa63878b5c3d575da342c42c6d6a72849d87c6415acb4ccc655e2615a509ec992c48725ed62029925d76d3)
(k 7 10 0x16b56c5d8c74b87d3456e6e4be9655d2f87a273513221c998087d132ad84b4c276e22970f4ae9b1904392f6b06125e9b5b8789921ce711e97a5c2c2d6964b616285fa21da6296a1c3c3d8c73328ea5c4ca615e991a6b10a73191a69ad4d2296fd1323f4ee4388d3f54f0f978b52c45ae1e65a86330d))
(k 6 11 0x1ee4ba641227b879ee3eda629d014ba843f61e7b92e25da6b1117628fb45d4231532a31624b86d4cabc28c932a8a5bdcaf14e4194b80a5cc64851a24eaf85831a4da6b5))))))
(br 75
(br 166
(br 144
(br 133
(k 5 6 0x56d6b1916a84916e914247939aac048fa568ca970d)
(br 93
(k 6 8 0x4043ec34554aaa3603351d218c9586c9c369724050d56b4c4a88111a9f5c8712056b191323e95ec5)
(k 7 12 0x18c49a8c629de8cdac40ce5499863190d314a31028f9d84c98c939596c28cfa314ef4c85cc248690980a669621aef394629425c88d308cd4c88d848fa9f9d9ac426323a46323c8cdae2e40480cd4d33be663bcb591f1995a2c4050d9991f10d2558a699df33b58c52330f08b9ea033323327ad83160b1f4f50143469c667643c3eb14ef1cb2706793c66567b)))
(br 134
(k 7 12 0x109468af42c57bbd322bd8a0d351465093bc8d14e779f56a811a662845e6693b14ada494e34cc54aa4449d333a8729868524e999d49a3f46353933297277787b18633b14d30679a98d2aa11a62366a8e834a365701)
(br 140
(k 6 10 0x3ec80c24a5a1e0fbbbc3d274acac69a4e2845aa3c3692a40dae1e0fa40512424e29f20295212815dc5c939417ebbc4254622c871f5421c4a103ea0cbb84a056b03)
(br 142
(k 7 10 0x7bb14488e20e3715c942fd18a2eda6142d345880b4cda3dcd31ea62a02851d280c250317112488e2508da3d4c54088115a91286930313349eb6858a17ea02ef0618715ac7d72275d21ec42d6c81cac5ad2d42e5)
(k 7 12 0x3d4fb1f6e514162871244c52e47292aa17e846cd50b80cac3950b7e8569d30384c9c283333de0a3dcfd4d53e132a10992d577050635da170981830e92a8a8305425cb1f29e206928f80fa5caee8227ce5244bba8a345cb4c3dd0fa0a5ac58288fae44f9225d95b490f6b5ba6124ccef09150b4d0913a43d423a4fb46cd60317)))))
(br 180
(br 139
(br 49
(k 6 9 0x26474a741c6322061a335d2334a2c2602b522219b119a88f292e9434448c2584e34384ab4568abcb5f62af35234817488d2b4e5a1ae472a1a404f5434adc750a27c869eaad3966aa1)
(k 7 12 0x5cac48d2d6232b19d8e55d9b425ad37d8712e47d5da04459761a6fb22ca68708c9c4e61e4d62333bab838c66d63ec5c9433b1194b51a779a76b2eca6084a6b3b359768d34d469f0a19c48d4591949df6c31ee47535436121b5a6728409ca8d3bc436669ea5ad3b5886a84569428711a4b52777bd43686d4f93d729c4f21ca71478e523c8c9f448c35767b))
(br 134
(k 6 9 0xa14744894251e172d222142d33be3b3310b3ecee18d010c6fb08731aeca4c2d0218ddf2716a15b110635a98a8113285a4506234fd14344942635388d42e032b)
(k 7 11 0x9dc449bc7484a1e9dc649aa027e943828426d6c516238942fd8e8ad26a2447db8b16221f54b43e332b20a2b6224264e4cd3d0b97e8911027d62cae3a2e4b1212b58cc0c4cd01062a6656fd8e9354b555404c5888b58cbbc2e4fd9684ec3498d5b2b88856d4b509d3371723f54274cae3ae5)))
(br 144
(k 7 12 0xad4447b1055c87b3288b1de7b56d5caaa7a1763db4c8b8b63dbbdea216cd8c9f41a68594c34d0b4399d1619cb61cab91f472ab426c74cd3d8b91ea9d1eaad085b5c744cd174592733b34c6a11422ab0b5688bb967a1cc6915e2d4e63498caaa0a85b0e024f450b36328f24e8589ea6a7142c9ba323964e8598ee24d5190e593a828c9ee2ee923a2f8fa2555e5086d1553da7d5ac5)
(br 139
(k 7 11 0x314fb26a99a2cbb1063ece65d88b2eca69f116235ca2991ec30fbab91e10b33828e54f5458884ec9e3211e4310280942858e92723a5dc0c2e602888e981b94f79a8b92b4a0a922b66ae93148f8498c315057b93d87888a02849d3414166615b35475094443ac664e7b)
(br 140
(k 5 8 0x21223eda6687b7e87b43d3f2b3bc284e62850e5c8a13e89d2c6122e293c7431cd56b03)
(k 7 10 0xfd4143d93d10f3dd54fa0c6ad478e5099a12ad31cd5d22bc7e9f4c313e4ac258b112163950b808809d2e540e12213033bc84a0274b9623271ee8493713731bdd339a8a123c88b143898a82cf4859762ecfa142389734345bd60606399a2c99a4e7b778a093716c7ba1ae49ba5634ca098e7a1fa8ba4a8493927274a131ba5cb1d))))))
(br 68
(br 173
(br 140
(k 6 9 0x1170cd95a6a9f34c9b99a9c853d36564dd1d8bc3c508274b2649cc5e99c8baed4f2708486f18e2ebb22e8b4f87d45c49ad44d59a8ea2d4303)
(k 7 10 0x1429a8a1a0c4c899131ef179ac0440c509a739898bb3162f0509d1ca5dd4501938bb3144698b452062749f7b977358bc242ed1a34c9aa2d7a22c9aaece95388b29d3a11793d146989d398e55d9092e5173556c44aa850cd5d23be022b4a11d2a79388b12774c5c74b961e1d25098c47c9cfd13ec57b822e22ad0732568ba2e92a113ec5818c540ce517262a7d771d))
(br 140
(k 7 11 0x40d06811a60dab9459033ec3e97266c5c5cc25769f12b274964acce6485ea748b89d33656730852e4cd9599c4996d319064363a8b8785c92b2b45c40c3576a70a786949779174361e2d49d19e0616a731de7d6989bc0d16a104e99a9f12a2551a61a088b3bd4245e0221a11e4b8bc9c4ec0c86846aee2e81c2502a3)
(k 7 11 0x506570f0e550c7c3f4c5959333dc5db9469c0e3e2065da34d312d5db162f050bb40d8a54541045c0e92a17e850d25ca24f172f450b95d31d0d34745696b277284aae447cbb4ad249392734ba62e4dd1d0ad9bc9c2edd25055b1f81c249a874ccc3ed3a2ed1a50cd62e3be3b010c5176a728c53ad5022b45195b49254a7488e50aa778a314e779cdca3bda645cbc77c0d424cd1d11b2b4be030d)))
(br 93
(k 7 10 0x8c8b98ba8c3e88ca361aa70b524286a354e15b9ac5d2b56a2c2e54e56b948091f84a1a0c590ccd274ad1751901204714354e9512a4b4e247c5ccadfa2428bc04b5255a64750d4842560a96c5d8a29c53a0471102b910238a56329f)
(br 81
(k 7 13 0xabccca72564abdc7792b2711f4ed179c8629a67799c77a9d1799880a7b3b09533c651f266487023bcd39cc5eae25486a024092ad312ac57b8ef192810d386a1295939342353b42e4249e1a77b9c8fa6629cf7958ef2564efd)
(br 69
(k 6 9 0x15a50ce49b1715a254b52b656f70a1b965a27ad34650b909439a8a72b45395a6d266570f26a958a7868e543453942ef8e85c8e2b5172a72821448d80ab4308dea18b90d4053521ad314286bbe4333)
(k 7 12 0x48ab43391d72a844a9223954210aa7142e50c6950b54ae324adfa9f33833a547d96ae51caad09598d2aa71fa4392b53a7ce70f0714a9012550a2455a12790ba440c356af711f24f0d45c8ea3e93a6626693a730d465018ba15425689f11d2e542e515a50c356ad3)))))))))))
(br 97
(br 123
(br 124
(br 98
(k 6 9 0x11b3090246cea952742549d9c82262228a7592ab21a0f69708b8999e7210d3da5c89a1a8b64a84a58e68d92e2f5054251746d169f)
(k 7 10 0x4f43ecc435a63010a78dc3432d2e22ec95387322c72992a709123e96b260aa138d0c4050d4c90d21b015a88928e729c5014e8c913b014354335143a58e521aa129e76264c92d43261aa13d84899c21abd1b5227b55857d173fa9c435224950d80abe37271322661a0ab48c7c24f2d48c352a48c2accb4893f1f1229cc4c1ec6f48837926913b9164fc6d42fd))
(br 145
(br 114
(k 6 9 0x10f4150126280a745e888d1531a19014684053148ae5fa9f09d358bd25516af09d3f84d4d29886548c04e94689510a49c8548ae5faab)
(br 94
(k 6 9 0xa18911258e9c6a25651d62c14aa91d3f8afa1a4e2ac4592242a7d8b111564f89544d8afd035899749fea244d5914b3fc766a22f1b1ee4e4744a9324ecd5fb01)
(k 7 11 0x50bf4a0a621133155c2456c954c89d55c042ae02a183a50b1b2ad1a10aab62882a02a29eb1b18aab156509ed2a20a8490980a34808a1948e94c8a13a4234f70155cd413ef5828b984d0c8287b55b1517211421cc3d9fd4e0f6a10fb64a02a70cd234c53daad2a09da19cc972ae1ce86336368d12ec54f8c919255e03351567f262749437a9094d6028d0f650b151717)))
(br 75
(k 7 11 0x3d8b5cd4c522287d0d1623482a55972118a51e4ea1a762544ed2aa12d4f61a4950b53492b0f459277d8b516a8d3f5970d1317e8693261a3f63a2870f47e0a20298a7622e51029a83a8b9729928b10288839a7ce59abee86264629024066aa111a9a902b53d888993430956496a50cd4729925c9015aa359717)
(br 152
(k 7 9 0x265971346c53957170af2843daae1a0913daac9a992a18ba2c46e1a32464a228d19288b162e0e2b52748518a5a93a4c9b44450a899aa7c889225589f5c846a7d6a22e889c4889fa7d23a1966324eab88a253ae5)
(br 68
(k 7 9 0x4d602bd39421556192a73fc348d83dc7d1d9f901728912a33f86c141358ea9cab27d7a2369f24eab72c444587755862a2d3e0ff0d40496a4f094090909f409430d2b7019a89390aab10a9f0e69d8891107353a370d4059317)
(k 7 11 0x38a7419df656d169f2760ff177d89943446c5d96a7212829fa26a7d9c64a3f5721174d4c94ac258a2461aab1d280888af4203353251699062ce4cd4590a950bd388fd4aa4556202649351d2bd4c838903171933f4a9fc408819fa154e4142451717089a3a775596a48891324ab45c35427b))))))
(br 124
(br 147
(br 87
(k 6 11 0x12b2961c49595a3c54d2355c4c80a1a3e98a48d2d5085ea1b0112a50cb51f0b29292a1a24a869f4c525486a86722649524e564953125b0d2852249492af450c36031b)
(k 7 11 0x2844a4de4ea9c5096a1f68f2031b2026d095848fd2ce3623e2f493153a731ca266022bee522e24b1bafc0427602729453952d64a55660710b238d257a91112808e29d24699558911414e92ae52367dc043e9014e886a2efb4ab254e7f28e489ca64a12394c98fa961ec444f7179590d28e8aa1a752444956ae521a4ec0450b15f62d49fac2a6a845a875404c959a3e1697))
(br 141
(k 7 11 0x9f2bc3f83aa549921638a455e7713a3f84c942489dcb357a1c50833a8516404989f4950eea15784055e613881f5325eabc9ca749ca2aa7080af52a4eaccfe14257d345793ebd2758b370c98589f2858a4e4992749c95164a9cff17)
(k 7 11 0x314284cf0b0ab42c50b167231462a862b1709931566508fb077509670b32e3e0fe8592b4d4c51230b3f5431f1923f8a13261662c5e7e970676285099c50b2e161dc972575728eab825c2e968f09fc2cfd50b2e3eaf)))
(br 126
(br 147
(br 89
(k 6 10 0x12659808959cb3124688c64a2a7a9ac04e29d23248d0b389194ace5888711e6029526224c3ccd44bc8e029904aabe160e642d263a4990d9195b0439ce3b492544ec066aa1)
(k 7 11 0x44414f3115f014c8732bc85a5d4215f2315e48d42974ac340e26718a38972809fd561014c9fc1642c8823899e62852754e2465126242d234890b4d523809b55ebd15e53891a4448a9c3da3a975c93148c4aa0248d1138a5d3ae5))
(br 135
(br 75
(k 6 10 0x253234d51120b0912949a228c884c8d114a8a11f665a566a9f0e21c491a64a1808919d52ab3132244a194c3447491cc4e207dca4fa4aa7d72e5)
(k 7 11 0xe512223d5ebd27c918b99a89893eb97291925e91a6b0120248d353889f5ccc57a3149d284919019aa65662844c66a9f172e51728087126b012e662bda399c1424fc34bd13e4e972e59890d172bd8a871264a1071116619a8731fc45986229559a1c9fa46123959f450a149a836cbd1548e56734f9194345550d91c04579324e8652e47142cc57a0f73f13a244855ccc5caa7))
(k 7 11 0x27e244629665099e168b10d262bd668bd8a83361a3357b4785abc5084c94248c3466a2abd578ab9cc3990a669358a99d3e3949f13e5ec545c9ea86a0239480af439a7e626d538a110a991422557a871ca15e80a64ee11142a749aa849933d5d671b1424553e2849d255663f8911229509136a2abd196e52cd5e285111221d5430d1f620d969f2463ed3eb3091a0b3f52ce25cb952f1f)))
(br 125
(br 135
(br 89
(k 7 11 0x27ca10fe9512a50a5c0e54e97b193890d0e63f92f194a8b508b9fc97a6a54a6838cc66a9d809048b851e031721b2f938f54061649495262710975a838cc53b019a9b40e280cd4ce42c38a03354ba64a092f45496a6af5408e212e9542622c5)
(k 7 11 0x15953c3485a6b014242457a72838a0250cd453a062e7b0a12ac9f3387f8b87b26a6725e3d62e7f53cfc9a86d8b91910b353392529c8ba160e69d9ac040e2855393b115e87f073a3a2e9f12780a2e9d1222f50a45c38cd53aa772cc4508e5559174f8204ff1753c543d4b92162e20286a852a0a11c653350799ac5d3e1c4b5ae44c632408b99ac5dca97))
(br 147
(k 7 13 0x1ca2757aa71234bd324eacc45c4ac35422f50d08ca1b2f448f6e511945d234ed244e9b54e1154050da4a849d599cc27495808ab0994887b1b444a44992029564a9e1a22e07b86a349522e8964a9c8ba468492380a75ca119728a4cbcaea7b2345c8bcd6029d1ca21d1780a55667f04ec062e264408ce42602b50c60ea9562a861a21c8aa1a7519a1d53a4d4da2468ba750d4cc05662e4426468bad5ca97)
(k 7 10 0x21688acce51664f81c632b52e5ca51c811029113529a7c1ed6a14c7b5cb962f3f1154f8c5598fe2cc871318ca9c4645ecd54e4d53e4d4c55999c29dca599fe5e44531262851ca3d5314fcd44fa34649324e8e522ac9539fe2f1b)))
(br 122
(br 89
(k 6 9 0xa127a26a99284ce18a993bc6c1fd0b4ac7c3250125e663144e9fe3717117409414c8512049992866a849a9418ba760210e8b9fc8bc2d2b0f)
(k 7 11 0x988cb262ab368cb4bc3c27d012728e93e4de47058d9238991d2650513f3112a53865a5e8662c8e1f211318784ba655e2631b13248d2b0f53822e1e7b19287a5d430d0a3a7d1d23248e6b01326662849d07b5093e64a145393ecd8d87f13a508c28b1424e9cc3d81ee7b21918a127ca798a1448d2a4fb361e314754749f32432516404f665ccc1727123596102a185c3d2f17))
(br 128
(br 147
(br 89
(k 7 12 0x23c890814bad43390b4b88696b0b0775645acd6169193423d6a7157a6446d6a4e5574b88121d5ea103ca37179e8af1fe1a5e885a5c43abd9a9525e959561412dab6559fc8f8b92f04f2f6aa8f12192a6a11240af6aa678587312f48cb22932f57dca8b9fe369d)
(k 7 12 0xa711d39a8497192212975a8975089757846cfe99132ab12ea112eb522a4ba46af3bc34216a14b8a19190b23657c8e1a951224a92e3688ba5d6a23c44d54a98c688a2f31157234eb9422f1b3f823c71488ce48c47a2447a45ca7f5588d9fd6a23c338d639867aac8c1b4e2554398cf3544cc53a4d424499254ef234555ebd))
(br 135
(br 133
(k 5 8 0x9712e9519a988a7a8e8f4bc5c15566a754b15e4ecd662bd0cd4ae9a2f66e11ebda3a96b3)
(k 7 12 0x44452d6698cbc9e9ca8697b2312355a37171214f50d14e86d65099190d4b8a5cbd1798a342f62a59a224262f19050a5c27eb284a9cab0af53af484c5e465b44697b59142b98a9570ce43cbc5a8abc5d2a55d3b095983f96abd0ca990baa11172f4b212f39cac2265f4b318a138a7445d6a25c734f831d5d6b0c28acbd1627438a2caf5ea366335))
(k 7 12 0x8aa62af42c3348ad7d1a19a89246a113a5e8af24688a2c7966ace3285c6c4cc9ac54234bd3087766c2d5e0e6e522b2b43498a5690d444485e92a4fb34b250c649088b1de1b0b0cd8c82f4ef2143616b38dcbc8a95784a325348cacd2314546c566a4641ed1b091162d4a13d91e27a889c48d65cd52e45457d3e509cd0b13a539fe3717)))
(k 5 9 0x172e54bc7d170a159a3e9f8bd396ae27e4faf4e55384c94950acc9faf453b966e4462f1b)))))))
(br 87
(br 115
(br 119
(k 7 13 0x22c7d2b51b03e95b4b081508fb3f519258dc549da968a92152c2666256acc90cfc9fc561642c8b12256d2e462446b1673b132ab93849902489624c9b6370d08b9187d29d111424cc56565043054f352c636fd22a455424466252c5acfe161174b91824459a564a61126b523a91a664f01)
(br 89
(k 5 7 0x22d7b190bd4a92727132fd1264588b133277e8408ea8b17a23e134b146264b547c9e030b)
(k 7 9 0x8cc5498bdc8e8993691342d2346c047ea0224efd247013684651193bf44251a236570160a5448e02264958995da029521655e4641446a66368b2f89ac0489a1624d358dcc48dcfc255621169980c8cdb0d083859fa8089942c49e6a22d3585c066212a539324c50d45bf4858e626491358859fa9acc5170191848b1462bf422d022366a2447ea328b91c062abd)))
(br 133
(br 147
(br 124
(k 7 12 0x6b24c48d5621b69498672b5664341d543391ea86a441e566ad21a9cc06ba9915a1f5224ac9116647c06d217a868fb2b24486c0437ab4f212a4895a6f96c944e9353f51a969253d4954884798c96acd5b09093988598686f508a1568264df3111b454d447c9602b5)
(k 7 11 0xb313159860d252a86a649a89959c240973068e91d75324243a5032506f19e8e524959191d19cad9aa6566f5099479423049892e60a469912e3bad61a13598a469911e49ad57a2b44aaf44a9bc4e92643c249aa1a4d41ec36aa1b49528e3f6b29aa46798481d46d256aa8f28eba9908147a5e264de23c5949ad56701))
(br 155
(br 124
(k 7 10 0xdeab0c24c6723162aa3156264952b4a137b2c3e931455325a89925446b1612d31252d5159789caac4a966244ee5751d2c4c97a17b012b4912b8b3438f5314a126250d54286aa9117b013085ecc498a645554d2c8df4f06f98c96722b62b1b)
(k 7 10 0x6d9c99a4bbf450909408a113550a62997e925272992d42664612e66a04995ac2602b327e18b5d265fa3a443e6b3109998ace02bd24a5a84bc444ca4af58784c926570616091159a1e360fa50ae4316e288d144894950a231d03eaf6222d4999acc62aef))
(br 163
(k 7 14 0x2cc0da2b566296aacc57b213088697a8b9c859917211273f6688b0cd43acc6694b4fd3598af61f0109304a986da748a169a1c4b83cab50d30a6566f512e24699868cd262995ebf40ee992d48b9c89296b4d0ee45c145989145a1c9910e16526bd3085e932b311e254eea30ea82905468489dd326f19659a1e3ef91193099aa58a5c94b59684c917392624b5257a98443b361eef)
(k 6 8 0xf91154593959cbc8abbc16701909de11f4b1172f16645d3e6b0f0b527f09bb8f92ccae438952ce1e14b8addc6732dde97))))
(br 85
(br 124
(k 7 11 0x72cd4454defd5093962cdc89a46ef18a928751c4f50e26d254774c88d2744eb145da56131f08f98a9d18a8fa1a959294124ca08712557657d4180cd480a1b234c89d31462a1a91a56132721a8484aa57098f8a5cd431499138fd106c537d4c1c4a1ae8e5a5d7e2618b1108b508469428b62c4c89a630112b62c2646202992bf254264ef7)
(br 119
(k 6 11 0x22b1144c11b1160d1c143aed1cee7bc8c262a1af4889630d489014447bc8d3a21b234ac9443e1a4362a49d158e90f24efd04e8db4b98a4e8ec04a5a4f0d4564699)
(k 7 12 0x18243c2ee1e8b9183b89593c8cc186bd44e66a46498a2a91cd66e4447297a50a1b239388d0e52f48b8ca4e4949906d236628b9acbc84898a666a1327793c8e1f0121266a4e19a5dc26461832f0b197c3c255332324645ccc24e9591c261a3144a91f435233326e87a2d7a4c42866e87a2c256470972bf42e5ca14280cd4c518a9524a6285380af44893a5c92a4051d3f542e5918991274894246b9582f7)))
(br 73
(br 141
(br 89
(k 6 8 0x80cbc5e8598095a3f456a033b43cdc7c8c57a8bd0e2cd80d1c7a8a39d4ad7c9fa2d52580880d1e1327)
(k 7 13 0x13280cfc4154e11a56c8dee8b1013dd16951013f5270fd9bade3f501afbde46ef2023d46990546c0491bde4210e234d33f54f2f203273de1a0e9379412ca4f013dd7a20222d4e405ef23779b4404fd4a891a5ef53f425676f786b0493a7e4050d55456cd5de0ad2bcdc808fd98bdc80c9e4622c958c545cdc9fc9c568fd2ca6aa79787a8f5698d33f6aa590d37aa4a7d109469fb0d28245a4a84b168ef9))
(br 123
(k 7 10 0xc124ef91434b8a5be6268b252369054b8e54a58229693c4c7ec344ca0b097ccac778da21b434b888b940fa63aac358210995cd4ef2124b61b277ccec7793121343958712b5010a19c64ae52f4ef3580e25fa28fc779fa5ded6531ea4842b662e52f622514f58282c95b2184d0d1723)
(k 7 12 0x8aa6e9385ecdd277ecac26b31809237e9153d466a2afd97a2c7e9154c4fd12b84916c59b8a0cae4ef9143404172e54bbf5164ac50d3540480972fd4ba2e46059bd4fdae8f53f6728aa2c9390d608a096b275990d30443acdeb4b1313f54f2b97c3c599f23e6261b501226f99592b06d5390f4ba2e46246aba4b270b355e4f01029e5b5728292c9e2289be676ef)))
(br 67
(br 151
(k 7 10 0x1ca46d16fd11b379139ac04226e543445a27358088b2f5fb1517622c89aedca21e8dc35ea23487b94319170d80b0412b0f7a8bb176c1236a123643576997e8bb22c9aa64508fd4cc6e02b327632c2b4c5264a7a9aec4d62a7ea2e2622c459674f1429888d8098a28489b15014c5161853b59d0636f9)
(k 6 9 0x2ce4f0123609992ace4e49c63141569155dacc46a6acb0a159c6e3ef909946d662232746d821831118259c6e0224b1144cac8a7888a79ac6df2ef))
(k 6 11 0x3f5313d51f29c8691980865a3751314d37c8bb22dfb470fd22a7ebe5965d84c4b35ec045ebf44c91a5e9faf98dcdc404265eb0d2cc98a1a80be6372707e92780af498be636f7))))))
(br 102
(br 89
(br 119
(k 7 10 0x87d1c21e4e46e020ce870ce9f81cec13e43c0e7621d1619c9321e372f045bf66e1fe4e27c8b4bc8c90a628d827ea2810c93e913311279d87b1be36a18683c9ec93cec8b12339887459471b80c5c21c43c0cfe07b33d3c874594b43d2e23b4f1ed470b)
(br 126
(k 7 10 0x21ce3012244665e4dd279193d464e219d272828724f0b141aca1242437d064f2380884a7cab25c4fa9f370e28723684c9e229510f49d5611d4586f93aac3f84b45a4c43df64051d45a1e5e49c7d91687858a7cdc9749e46a1)
(br 128
(br 147
(k 7 12 0x46c81a662764b1116a1fdf60fefb12abb439250fefb55cbc254f6559264bc8c276aa2be953c92512a5092e51c35f60ab4ec761224ca325d6b0b1563d8ab2751e0de439563da8437909438f69507dcbcde55a74fe25576102b50817d9bd462128121d2f17)
(k 7 11 0x21e072f19291923848872ae071713b8d89d90f1b9785592643cbe1e13eb52244487f5589f1bd7a9d10e3d8871167b2c94748c43b250a4fcdea10f6918e625cbb3186f11684a1c7b3fa562f1909fa05461459bc0c9ba8f0f15a2ac6f24c8ea053a45d2b3f2f88ba5e7f19d1b0f6a325e760bd9bc0c4ac3d0f0b))
(br 122
(k 6 9 0x12f1722e7f11e4b9272742c43c91c9c4fc5c92c2d029d28493830aee2e24f2314355e6a8cc5e1e087bed0f2f24e87c8c879235d993173f8a88679ca040c72745d9287a861695)
(k 7 12 0x4388793cec43a92929252d66e2ed0f3889393cbc2229aaad5a4fc5c4e9422761e21d5b0b222978bb3262e43c4c61a29eab12a8788cbc2b4a494938a862a2b4952861a0e2ad0e29588c5e6a1c488a550f0be43a772f1768183dd8e1f178c8255464bcfc4b90f0f8589d2467113b25071568a4c5d4315262254da1ecab324bb91c2424d6a4495a525514a83fb24324fe19cc69550c364efb)))))
(br 119
(br 138
(k 7 12 0x10f40c4c90d4594e32c8b5088d9cc33a8c7ea1a4de068b4f9130a745cfd2740c9ac6d272f12227d028784fc6ca3236458f28180c5c1231b5388da4546117355089f112a32b4506364654945a860625f4b26a8bc6e1ae71724654e509218684593e59434a6a2ea180c8c0e28b9892e2444bc855a2243ea644cc8439d178697a9111786a4a8151857d1622d3223a8b43d3c87c5d430b)
(br 134
(br 145
(k 6 10 0x6708b4f92eb509327c9722e8b8084b8974c9ee424a5171449326522ad0e723717459274ba8412a4c942971ccf68d88dd7d16a7)
(k 7 11 0x1031742c1172f0fe4bced261928b2771b738738e7569428b24299151405124bad6173f0738d8398fe890fa9911b3788b4f90e4ec9dc6d2691538752972912d37c5c48af473a654627c46d0b49a24995a85b42c3f8ce8da1c3f916c9043b2e2e85a5c3e9321f47b89ee2214fe22e8522e7d8c9ed4331))
(br 128
(br 145
(k 7 10 0x8ca7c22c9dbdd3e22c399164a9ed4e5908b25c2992af74f8673dc975a8429ec1ce364588d254f65953d54498591135b4bd3e0852f53b3d9fd2f53831a9d3b3111b3991b9d8a7a2c45a36254f6a7a688dd362ea1)
(k 7 11 0x1270a725cf799a068da7c27d6a3dd1b53cec14d8c8818ea851214e22c733253e2d52650439a9cdf1b98cbc26f4d25e9e4385ea8e4a24ca325d6b0b14514e51d351228c973588dc7487a374d23aa69ec975084594687dac45946a09bc22c6350b266317))
(br 126
(k 7 10 0x1727aa332312387848d16b98dcc44c63a46d3e525192262263731978226631b73a8c879318e8989271b11b98a328997846512122449ce631b738730e71b13e8b0c213331464e27b91a9ca388b2068da7e3a2931b4665e0b23dc64a0a3a9a91d283353dc6dce2369f03d652953e929539ec8ea268b113458f54aa6646a1)
(k 6 9 0x89cbc1428b1427b7b84f94253d3425c7f3da661f2313113e6b13ecb2428ca627b87c5c54448e5291568879ec87a5d421ed470b)))))
(br 129
(br 138
(br 115
(k 6 10 0x2922cc34e948aac4c922648c923a64a0512a32324d61a1068d74a7c224719aab42349ba268b9a8a4b25590c64393e45c6345cd5120e69f13eac91d2b49f9a92f64a2c86a1)
(k 7 10 0x12f1fa9f2c647d3f57d5685849ad541979dc505765587daad0b878cb2e5250a17ec065e8708b508791428b1d31b0db3b498425d28d3f53e0da9332446c45355582b6222b66a40ba617371424f8ad8899213e87ba4509570146a161434910e4fba66b17))
(br 68
(br 166
(k 5 7 0x14113550bf43f6925464b050bb27d0249e830913e24cc913ecb50c6497937858810a38cb262f01)
(k 7 10 0x13b0879b893212a393c2c466661be4a475254094946451c05923a66b17031d04fd9a951282e917709929258e85d9169f28c4cd374d516a18cb9c4d51945856a7445b24c613737a2c40a8e1615a8315a43519475428b1924352547502a3738fd4648c93a9bcd48cb253e4ed0b1ce97a2c829196490185a8d273f))
(k 6 9 0x7122e7388b39c405170b37909404f739d26ad073a7693259964dcf721a74a32e70c98c8a0ba66b17459191d3355da7c254ad2e68249465c64e221afd4892f22f6b25e4ab2602ab)))
(br 94
(br 123
(k 7 10 0x1018ea268b0488e28f80aac123518689f29dd224f171fb1d809053a482a3b013888ec069a7b20a8693a0df170a892e3ae703d9be2f01538fd4fa241c6a2545617e81c6a2a1cf5258884e93f117483dcf49d87b2acff5115653bf455c9e0323)
(br 126
(k 6 9 0xa0a6a98bec09573bed139fa2c4c85c92a738d844c6d169f12f246670f62acff3f8784bce7449ce3621a27f2f8098421662405f67125e12dce8945a9c7da1646c42e628d90b9fc9cf62462aa3)
(k 7 12 0x8cc6d15085c35161218ca167b51cfc5193186a2214e73048e3285cfcce8b232888f68aa8e560e799aac4351145616a34881ec7388a9c85a6a88aae1efb0e245e6629a8aa2e3627e99c5c48d3197a2e9fc6ea21553ee5f1b08b28e7f172228bc3e320fb87aac1ee7ea38583f926a708f2469d3f8ceab2162173f3d88d8aa8e4f01)))
(br 79
(br 126
(k 6 9 0x284979cf3121e7b91b73a4c4263e0e6a7d3637471724ac444ca82516ba8492fa79094ac8c979ea4a846cc5115c84c87353c3c144e643c6d43350c20a3314c82ee1f2f48d221ee87ca52f48d430d)
(br 140
(k 6 9 0x1171721cd431b20a9789192f334263e2e4970c2a3172bb12ea18b8398c94bc5e1ef525e8788911a449ac44a3c4585d4ba862f01)
(k 7 11 0x12e255771712a2ed3250c3c2630d0892589530c2511bb90944676f70b926ae94c428222c73a4d0d73050592e6629ac45ee23691c240a73dd57239ac3c22cbb4c4da212bb3dc2f8e70f918512052f177a95f0a32109717c89999313d5053683a5314597c8da1c999ee2563673afc5e028d)))
(br 134
(br 74
(k 7 9 0x1ec4098d0b1ce4b90b1d450a6494a5e85aadfa1f6e70ea484a14cc2c408de245013dc5cfe2043262e85c044ba84c73f0a144592858212c931c9d0b8088cc8487864a1e7b4ba85ea0f7292644ca9c459762126793aadfb23)
(br 64
(k 6 9 0x4bc7f42c8ba16970225ce8b9fc8092e405130b9f89ab9d0b8aa8c1ec977b83fb25f60f6f53de266589187f25e2f270a322c979fc2e02a1)
(br 69
(k 7 11 0x51e169916a50a4cab8fd9f8eeab2327e89128556a70a7286364062a8704d6af15216b193164cfd1b7d885a4489a85ea80c5c85829d5a50cd446d3f64c650b7d85590ea7264a17eb9c0f67f8b87e8ff31738913242866a7ecc556f7)
(k 6 10 0x45e628aa7f0b29c4b92109785c0526b507ea8d229085194449d1742dea2adeec92d6629922e325f62ad1b3dc46dce3265efb0f6558ab64c5d4e192891fa7b8987dcbd172364b8979fc2e02a1))))
(br 139
(br 64
(k 6 9 0x22423e0297274649ee0b225d93498287b325ea22c398fe45a24459ec858c69780a842e5f6808bb20a49464d262afb405124b848becf524e8293f7dc04f6a3)
(br 74
(k 7 10 0x9707b4942b4f69788bdc5385da42710de9125227f3587a84f62b4bb142c94b848d043ea87210909ee1ea191bd4448a72ae460de569ec9747846ea28d4650b19291c9df629a391419f9bca8a3293a832311949e4643a5d4301)
(br 123
(k 6 10 0x82a12889ec56a0264a9e1ee867f1ea9599209d2acb3314cc4c4b250d2489a626d80a343a4a18e8a164898a226f111289ec38aad5b35)
(k 7 12 0x4649aa92163a18b99aaec4c59215a64cc66b3f8a816b318aa23351353262a3a4b988a3636fb14748c6f42d2250c3094244cfb38cd48da5b0b56848aac990991c66aad5d8a72ac98ab418d2ea164bd448509097b1ccc4c509539566d2c68492344e7e284871ee361566d02fcc47ba2a7a5999d7d1a42450cfc29cb24792310ec90f66f50cce32193310989ee8e1b4de1468ecc4a164cfe1701))))
(k 7 9 0x48c91c441c646f725e91893bee1701044cbd2628e16216a1445ce0f7459ec990713d932a7919472129aa227b05f84a272355bf485898cbc45c8c256471949c45c2e0241480a1f2f1193ea861330f5093729d1345c8deb21))))))))
(br 92
(br 79
(br 119
(br 75
(k 6 9 0x43c3da566596b1d44481a233b0cb808a6a770199a1e14129a8a8b4edef2301e66b3380891935b5bd61e3d501445ef17)
(k 7 12 0x22e45ca7c8c8ba8c45e467399898a2e9198498a46738dc044664651898a4661246738dbf44ec734760227246ce7238b84f54339c8c46d3b0fa46c5ce73188bdc3583d646612d4ce45c8b8f591985162b67b0f717122404f5ad92b2339c3c8ec0c5185091b172be8b90e798d91b7e92322e7322e1e14fab83e9434f9bcbe0715))
(br 126
(br 145
(k 6 10 0x879ee8b08b4251a72aec7b8416ba6121f15458cb2132b3ed2e42535395765f17a97a3a3de8a1ef45256122129514f2f9a833d1c971167dbddca730e64bd1615772d141ee0a954b8979444aca5774f)
(k 7 12 0x2569ac6c5187d5dc7ca3a6b0f2367b8879ef1d23687cbd16519355da2494a728d9ee818a8a028951894a5f0f52c87ce49bc0d173f053cbce64be1e7b8438e71b26a1cc6d97c3cf7458bd2247b851729f54639d470e31123e2265ee506d46cd57731058d771f1170fa9843ccc9aa36a753e5f1521e26a88c7c4a66a88c3e9e4ac45a122331d72c3c52d2b84c7c87a0a88bee8e97))
(br 140
(k 7 9 0x5522444a7ebb13b9b87127a814d62e2ed3f73c0c234e62350e40d0faa84bcec81c75430120673a3e48c2357681b9e1209746cd4e52968a946bd98840e2e9708acfe9aa39dbec1b4a312a46aee7e474bb91845e5a5d12345d1f3ed026d21e8fa2e7da352ef5)
(br 70
(br 75
(k 6 8 0x20248deb0f286425059590944676f729e485119dc0c91a2243e8654c88c7e6afb2027a8318da8b1f8f73ecbb28a18c6d1fa2e864242ee129fd0c7aa020c5f636cd4a640c14e6b011d245bd59717)
(k 7 11 0x10944696f722e8b21e848aba8709445ee45d35486021cf1b1eb0f2122f6be4450542686f7919cc45d1643d1b80887a37177dc5422e6a4485311739ad443d2f439358ba2e2b0308941444c2428335445318bc55f608744ccc1ce468ad7c9891721f5129e9dcfe6a6d8089ac5c36a429ac8deabb))
(br 154
(k 7 10 0x9fa5c4492abb8bc044be6645c4a912bb25e7efb05d15b153c88a880bd441c753b9f9e4da213412ab010f31144c0c25e2e91a1e12f8793f8ba2c2e9153d4dabb1718790f4fe2e977d836a5c22e7e8a86d1f6ad4b9e48ea8445d3b4bad60671)
(k 7 10 0x2063da448b9ce22efb3d61e1b5ee819cc48e7e45dea1118ac5df64dc88c5e0628f17415110e7237ba2c8aa228b848c8dea23a8910288c5606bb27e48c48e13177a887a7f177d884a2282a2c91a223ee2e829cc828732466b84a233b7b91d10288c5c9bcee0697))))))
(br 85
(br 69
(br 123
(k 5 5 0x3bc18646fd088bbd134f2221b5de44498c8dfb13)
(br 139
(k 6 11 0x13327f4f263130368c7019a9de61046c066606d1cc067e21e1e8520a4ce021b5f73910991933888fb08d9fc066b1513523662247437a91511546d244569e7a9b5f6bb202748a7a362a6094f3062303)
(k 7 11 0x27f353d472942fd42c82a169a8c188c0c4ce324ce6a7a93f4cdfa8587ac651129c877d8475260cf4f888a7cdd419ac548e9fa53d1ac181cbc2c942235d24d488a6b2f29e9cd1c7ec8cce11a4c4e57e872bf6874711a7ea6ab1898bf6272f538888fe4688d9a86d85d3c328db3943c3c89a16246859158ec0448e3a14f1d89bf67e2466d2462168f1d878608da8e9dc4768660a1e06ef)))
(br 129
(k 5 8 0x13522e84d0c8ba6b1f0fefb24a8ea6a6d043a848d9a9098890949c543b9423946d488fd4991ac1)
(br 119
(k 5 8 0x4bc2846180c5c1ca60cbe02a714722e7f53c3c47498c454e244851fe2ef71ee1eb273de2ea3)
(k 7 11 0x3d4fb234fd1237ebdc49dfaa311a7a88d809fa7daec7ea027d8673f4fb48819e4e1bc9792346a9e7f013f89390b9fc0449e3efd10193893a462afb5184886129cff232ae897baf48b86322e184a78782866b1748e4e7f8091921e8b9fc21d7645cff277d82eca344cc4a110e48e1228497a254f0f21e4bd2393bedfa45c8bc9c29e3a91bf5eee5))))
(br 73
(br 94
(k 6 9 0x43cd33dc7ba2c22e02819eead07ec3d16a71f649e163ed0b8aa8c878ee28c45c3d4e14f013f49fa4628e16fb939ec819ee34df645887b94f71019a8fb8c9474bc657ea2d4e89)
(br 114
(k 7 10 0x1133ed0921e3ee32fd022e1f311f5fb1d11243d2f052067d88ec0dde1df1d7bcec20a77878a7a12fd3bd2e4243992efb93913405051f6fd7bc8c28cad808b129dfa8187d14e58bf5f61f67ea9cad44893c0c8cbec3e9462527d53bf5832f)
(k 7 11 0x56c761ef523b012464a52ef711649c51b9cf63ed121f7011013dcfd95a8d829515a2171d3f4ad448848f75a8fb1d24e409170b4b842e3a7ea8c8a92f4d5297e88b8ea85830314622aad28cfa23a48ca47eac48aab5164056a3f5412ee89a2c4a5462ae9fa1f2945a9cf60fa751fa4d602a708b88a02ad4484455a87ca480cec5ac2d2eef)))
(br 67
(br 80
(k 6 10 0x7aa033545c5c536027ebbce52b22024bdfa8b216852028d9a903152067da163945d11640596818ba5c80869917018b839916fd7290f10b96bd422d1b0111b97bf5de1ea7ea3a5d22e45cd606c1)
(br 83
(k 7 10 0x10f46cfe45516bd026a6d45c0445bf45d91998bee5ee50729ecfb17a40880af4f71b3f9011cafb69931304406229ac551611a23663013d49a9ca4091226a72cc4f536bed77170fe4ec7b26a3053188c6ce62765b69880c54368fac122a87c5d16ef)
(k 7 11 0x4a8ef2562245d0b12d8bbed02972064d57688a9a404938fe5d91545c5c93b948ac0c117118abbd223bc84c5c7d9033bc8b858a08fb969b43ecda1d2516864d459e62f350468e285a2e062168b77c452ead)))
(br 115
(k 6 10 0x42c91bf5629528420a84c6ce6182737b9013ed767787e9ee7f5ea9c4062e3f9fa2670124efd77880c5c85c148e885c760677a2477a2e23b0345e12c14088ca17050fb42c7dc9e7f010fb48bf57aa3)
(br 61
(br 139
(br 75
(k 6 9 0x1ea8084455afb4a8c134dde15a36c0469bedcb3b0f2256a3c3dca0ba95488f52af09202849744ac455a731ea1225da06020f3017784d55b0113526a7126b4d36bedcb27)
(k 7 11 0x1d2898e97a888c552922b3f1eabb23a2c809f622d62951ca416923d5139990510b013d63aa1112204891151ea36c9e028d3f8fb3d47d9eb29113809eb331f67aa530f1ea1f7191f73580cfd1611b313d576a70fe42e7e4d52742c2e88b8e895569315eb4c17543198091b12272a76d30ea4895a4edcb3f1025ec9df623b01779012ec4593f49d031d0fb4aab5eaa3))
(k 7 10 0x1ca97143828f53f52a254a11fa97728ad1faa75ec3c2127da5dca3f5011fd7b2715a21f475093353d3b49d2e17a6713343d3f4596493a368790f50bd442885988b24754d3f5430153bbc2f54622ca33b87daf64e2127dc9d2f0b))
(br 133
(k 5 9 0x95117568236922063b1750a2c448570f53ee5a8ec5d824557aa308322ea34088ba4e58ab4c697)
(br 139
(k 7 10 0xbd1a677a2c45a542031546a8434e3616b4097b1b39976a70b5b4d274887dc9c7db4c5ebbe2a3d47aa4efb60a8c58899b951d50829b277da243fa343ed1abb0fa7a93f3de3a898ad58880c547aaed1a8b538406463ed019a884a2cfb88ab481a4ebb1f62ecad13d82b964617656c0c72bee6a0f2ad88ac4475160da0db4d93b95f6404fb5da052e63)
(k 5 7 0x1eeef2027baf422dee22d6295101414fd9b9eea10e61cd7aa7)))))))))
(br 122
(br 139
(br 93
(br 100
(k 6 9 0xde4c86d3e51a1f4874aa9c1ccc610e634bac4588c51f53210e634aacc24e9136836a45f20da9160aac1c50a3e86d1f5322c4714a86d0fa974688e9b47ca34524d63e8e236b15229f)
(br 145
(k 6 9 0x2b48d24e4596636a6480962951321ec49cf6b14a88d4644c8e2c54f9f42c49f1ed2a7313e23684ab4ab0e29fa18ab938a2a7d8a91)
(k 7 11 0xad1f28d15a4c51ac513e09a46a64a0a5aad7c893a656624493a65824648188799a7ec5b59bc4b9f612e1e2b4770874cacc849f696a564e2541f53e4aac63222c950de9f24225d2a7cab51a3042428745ab452532b31321b5229f62d1c4f8d222c4b88f9c4f69512a1e50eb3568b49b480acc1ecb384836cc636874c88b27c9510e9713e4b90e428554c8734aacd6214e852645890d1fc7143a558335)))
(br 75
(br 100
(k 6 10 0x143286abc8c29dad161e6762445691a5f65a7c2aeb12aead29e762b69f95baba868b2f88b3998c5ad162350349d9687)
(br 64
(k 6 9 0x28c588fa404e6489ec2f8e617c3ec75589ce1e28602632164590f7d996870389cc8b28df61f4733d9969f)
(br 46
(k 7 9 0x2d71d2b56224e8ea1eb13998c488ad15a7d12a91938a12c4a2896a5676ad399ec4a91630480a856647d090e2508b328a8b3ccd56b56a1c808a08ef39ab4c212d3dbece226681a1c4d4e2779cd4222c87a5afb1230f735319cd623bd229f)
(k 6 9 0xb140458a0c318794b4f6ad2021ed6b879031972756a1c49c5f1cd5a12287a02a121eb127e4ce76234e64b5094fe4ead3d8a11427321e1ce6a7121eef0fac52353f23))))
(br 129
(k 7 11 0xc91166f27c558b5a34c54f89d1279ea8602127a09bd5a07f22d5b2564be442d062443eb251623a64a1c4750e8b5086f23ac95193d1226f23a3693b350918eb2556c10a8c763242c4fb1456a03271fcde314509fca4c654143c5093b0127d0203fd3d570f283011163f87f5590ead27e6a13e4a9cc42a8c53e1662a2c15c874a9fd92b3)
(br 147
(br 81
(k 5 9 0x910fba0a3a2544852af92cd5a809bc1ecb356cd4183837d84ab04a2a92f92ce163044abe556c9)
(k 7 11 0x10a7b0f64eacc142913d87b538853043d87b4aa4556f708091a99254a1246ad3d89d0c943a543250ea159859cbcb1a3a2ce0213a50acd5b350a72661e80c8c4c89947b25567f0c14a8f9147325f28756846d828706f4a9027b5091b0cb4e98c2b48db25f260a1c2b52a7b53846c7b80a843ed1b43a5437a756673))
(br 174
(br 123
(k 6 11 0x9f1fc51b14a0a62ef0184f68b568214ad3d9fd4e21442a2d3e5ad35325465f15a5092a4c424279a1c8d3e09f21e64a5562305423053b353185095a7b3f89f15a4753b509edde73)
(k 7 11 0x56a033518ac926a8585698c7b12c9a98a9f84824532409922465b0b02fb24de3d861192914fb15473f23a808e20c67321d137787d15a5f21d8a1bc7b0de4f992c551ccc4883c9ecbe4383be469f1ec3da44558f63087b27d0a5f1316487930a1d1618c48aac489ec5990a873f9231ec9a98c3d9fc658793dbbce70f))
(br 66
(br 201
(k 7 11 0x1ec284c6404f617d3e2cc9f0de27d019a9027b51cfc3aa3a1cc40a1e021cc32aae876487b51ccc3f8e60e6a129cf617c1b9cd3e2ccc91fd0f1b0ba4f87ba78539ec9f2f93d4c4814d42e96d0e26a7da7c63079509ece70f20a7da4631891a2c98bed3e1b4c15594d4fc37a8e285033d28f311019ec8c7d87387cd4f6f7)
(br 135
(k 6 10 0x1ec48c36b25169f27a98a445994e1628b4f97c509354f4ef2348b26afb4f81e67a9aa84f673166608a7116b3408c12629aacd9287)
(k 7 10 0x1930913e27d661226f4d4813d8419bcc927c3d93e7d45cfc3a90558d3e465058e8730592ea1e0213e730caaba1d921bcb31ed473313e32491a78325466f14e519ec325469f2f891bbc64966234ef91a7c779ece62cc599bc59a0459b250f1b192245053d8fb608538fb2353d4f9ce46f7)))
(k 6 10 0xf618c4f9ec80c8d1733064cc49ac8d3e274a1142c93f9237789aa851b1b13a29ca12747791a4ea7e461f691a84f63ed82f706359935588b32ea9a9ed430f)))))))
(br 145
(br 79
(br 57
(k 6 11 0xd3a3aae53c6c5dc7c869a614636ef135139adbbe9a2872182c3c2b61241484ceda64158a46c84bec20271569624ad352909580cee6a0a153c6ddef7)
(k 7 10 0x30a2cd321a90aec3f4ef4584ca0a6769886bf4ef196d34b9215dd3c7b877ccd2e2ba9c92ccb12e7b6990d5dcec7b9a65d8a725469be42ae1e8dbbe9e3be769108c9faa7459a634cbb9b84bb4dde56c5da54ab0fd34cce5d8bb32d2f77878a2a2c82939414f75b3ec84cedee5f))
(br 89
(k 7 10 0x1193f4d34a88b34cbb4c957572368c9de42cc53bd1622c4a9eda65d8ef27469a54e74702fc3d269715a286934b83d9f5015086f236932ad3a24c3e9ec6f2ad2a1ec3dc6c1dc404d2673db4c49a5c425492541555a3692b013daed3327)
(br 119
(k 7 12 0x43d3f3f4fa7b1a61ccf61f52e9328e4b8e6244c9949328b0ce7b839c9c93b4cf7498514f63799c1ee26f74590b21e4367639a4e7b4bab4a387b7b81ee8e67147475fa8da1e77226f74588b42c939227b4bac424e364584c9164aa1486a5c1325099d0a4b9167d10d4a942733da9c5389925ea79390f44deeab)
(br 124
(k 6 9 0xa725c4587322d5a53c6c53b4cbb0fb26485a5d4224c12b093da5d5a0d349c6c19256d7cfe7b0f6bb5389929cfb42448aed5727)
(k 7 12 0x1130235eead404a198b0f2f8c589a64232735091958c14879ee18b0f2faac24e7b5695611b0143d4234d392ec5da0b0f3ea544a83d98327499474588b18c43cc6954b8970ce938589227b4ba555a22c458879ed2e955083b88545c3cbb132424bb4ac9d561568c9fa8b34c55899226ab7e9a70f12a1ec6598d3255865a36932acad07f25cf6c9afc9d4f0d)))))
(br 133
(br 89
(br 147
(k 7 11 0x11d4a5311349ca52950d3a39559a86725d9225c64a8c9ab4eba9926a1f29aa7451a64c92f93932692545291821a68750ce49c993494abec184b156935809314b51b64c243689524c814e84d602795689d25d62194a3a6a794c8568fa8f25ca4a543ea659325)
(k 6 9 0xf61ee3624b0f2374f4593b12a4c92da7470ef9d8fa43cbe970a3a02618d8808ce3fcbc32bbe06264a16992f25a2664aef15a5092a194d34ccd61e87))
(br 124
(k 7 10 0x23e091a5c266ea3142d30875088714645ce55b1b10e4251f4a456c966f03077a1d42568ad92881a1e3e9707d4c8c919234e72957d83f92e48a4c254634b9ed5a0fe9320225a7d9fd5b350fe48b2556244245f6952028112a56a1221a957db254727)
(k 7 11 0x11b4c4c1089a2e8f3f25c32450ce52a1829513f3053164d75325241a74d3d8b14b93960a55f7270ad2c44dd267d1269126e5f1272724a4961e8fa4e874b91f1354961e872121f64b370f250925be8879a8ab28d932760c0c4893a1170f589462acda08522e8e2150f0f3d89ba2ca121eab28c214509861e4652581a1d8210e8b09cc3e3a9914343d6251c952eef)))
(br 151
(br 89
(k 7 10 0x9d84cdad3b8d8c534df608b2fc0d566721e819033ed1b2f8fb399dc4e91b3ecfe10a671fd57270553163649cef8193b46c4abece646c81aac46cc943d42fb3f849c6c238fe629fb0f1de475017ec0d1621e952368ea1e991197da360c6fb8792777a85a687)
(br 124
(k 7 12 0xd347d13064a8cad29cab7da27271f64588b568d31de7326a8b53893bec3bc8ba79f6a124ead1a69aa9d26314d3033a44a7779a7391f63bc4eb4d4e734fc6c9ba4e2268dcdd271359c9136491b80a1d421f72707f236968d891659257d87dcd516875689b916659a7211a71b4f8c124437a1c62c4c2651a4d5414e846d055b210899be827dc9d5703)
(br 96
(k 7 9 0x2067321a474c981a2c869270e71b778731de6b818ef2270d23690a3b0345a8418c73868404c939c6dde43516a721e1469923689a2c3b89593bec7d8c98d85b22e1ea7869371f72710fa0992b10ae438fb3b88745a8606932723ec4890a8b8684359251c9dde1224c9b4a09f64c9dc314ce44c9cddc4e97cee3bc7143a2e06ab)
(k 6 11 0x20727116a71a61f6a745a7c21cab87829cfb9ac6c1848d458e66982fa14739ac3d3e19258beccb08b7d893b24daa78690d08b588da27c6d4c8c953c6ddf31))))
(br 85
(k 7 13 0x7ba1e2464f0d07f28e4eef21e1170f9092743e1a10b0f77cc450cc54e61e22e1a0ef1f13327122f781b048188718a77d1e1e1331d93acc314ef898a08999dc85258184250ebb26e488c91bd0f038f8bb22680a1b5308f3f946931324e87da12a98a1af9fc34a8d5a44e0223438a54318da995dcd45194228d2a22686a126d48b264ef9)
(br 79
(br 157
(k 6 10 0x146f99bc6c33a622ee7e12abb34d6624305434315199fc252e2ec5dc6df31f13f3685552d3ee1a82ce4f60a390c244cc34fb4bbdc1ac146c590a36f99b87da5def03)
(k 7 12 0x32c81a2c8192c4dc9643d1f64a6abb0bb3de3e214bb4161e7b0672ee1eb3098882a5566bb8f83ed0a4d576b387a1c475053d90d7d8d32128692182871255f2bb8f89710f190b13a8ef34d0e4c9ec139428e6ef3dd6c2427d588259b47117d32bb0b1a685f4cb2c868629a75b90c161e0e67bcd53f1216288769acc398955dbe63747))
(br 73
(k 7 10 0x10587a2c4161e1ec6d3047da5e4f0d1961a7270b1a688b215330f3dbbc494ef4161eb3069a1afb93a26314d349e36f90f98d8c124a8dbe60626e53c6c4bc0dde12e60c0c3d9014352eef13a279093ecfe213434bacc15a64bee1a0e248ab4628dac984be64e3046092b0d14328d2e1f4d360c0c29cda44cf64bbbdef3b)
(k 7 10 0x18293c348d8bb8f87dcd4508732ed4ec993be43ee6a284bb649433046491b50be66f0305534e067d869bee8e424fb9a884c6cfb648425760c2bb3fa563eb30989827ca9e362bb0d938c10a1264d625ace06ef))))))))
(br 132
(br 67
(br 139
(k 7 10 0x2ec449668a9334bba411259d255a13ac112ab3396321119b88d9aa7ce52224de6aad74c0c4b5762ec9d326622ed8a2ec96b261a2ed0349c5dd1c4c64ec91278aa5b1156be48690d558955983f976a721ab34c886a64a6a1a9514e8d6486b23d313a53a3245d9164ba350b079728aba2c9746cd4505ca4a846d123cd04c959c9d5b01)
(br 115
(k 6 9 0x19d1b4844584ac9d76b305dace4e13f318dc344d51156888a16444405168d9aab62a0c9928a0b2632b123223e02ab609272b449d32569548e88b569c56703)
(br 133
(k 6 10 0xad3a407b3f8c72725c8b56be4609621354687cd56233756c0c1fb35878992560243d031272722c9390388a5d5ab3)
(br 157
(k 7 11 0x13e4549f7c8569fcd32ed671b0fa1f69a4693a26a8d1071156c0c7d90d18df221af9132568f9208d347bed661768e992991824aaac1f64a8c9d25249586ac455622325355355534ab4122ad7ca7607271f646c3255a32567271273148d5561a51d1156aedf31f)
(k 6 11 0x49c235430f93fb2e6e11ef993c0c1767722e1a0e6699767709787a2dca2ec5dc7c464fd34dca4a61a404a696d98bee6b0f4f90118a2db3587a4efb5991b1771f49df347)))))
(br 72
(br 139
(k 7 12 0x27423e4f2d12a2ac8aa926f81893cb5f2ad06594634d3e7d0655591a2369a49e5aad7ccc41ed5a558c94687b2ae4e69834cf6970ab64c9def0d045ab4d649d1e2ec4b1ecab0bba6a349f11a9395ae5988378f655c9c2b69a8d0ad3d93ed386c044094e5588d4f90349d3a3941fc8d5588d34cde3da2d5a42c4bb4d62e90ad1164aa8cde15af73d881bdd3ec5)
(br 85
(k 6 9 0xfd127859fa951ee738f739d1a2544ac8dfa93c343f61e1fe4ee5085a8e6e1fb4b7b8c91cb3f1fa72cae4ef908d0e933c2e6e7b9251438ea2492b0474a1a85c55ce44456be4499926d2564f03)
(br 79
(k 6 9 0x4945dcec91992990e645c147ca02748a73261a8d051264fa80a1a4abf48290d40cfa415234a8711f27d4cb4c7ba1a919033de76c5)
(k 7 11 0xad2c4868bb32df2a721a3f52a43493b947ba4ef9569ec22d274c8992b5f22b5ca4752915a82b948d81f533275189949d5af9a382b4db0308d34d275395af91622075556b96769325225c6992eb182849c9c46a025889356cde064c48925493932ad7cc2c5388b569621fc519dc91a2d32080b0489858c146a8cb113224e6d49ab606e7))))
(br 57
(br 115
(k 7 11 0x40502b513b45d02c1080c5d829522e21a815a88bc044364618d1760b252aa724645c4663a64a030360a747e82764b03435925dac4277014e9272042c5fabb22e1f72731b252ab307e9f474a321b6622ed66715888d22e11bb6a4afb9a90149606715a88dc641f67181acd3a0fd8d977230c67eacd2a9f)
(br 139
(br 79
(k 6 10 0x274ad2549890f809d2192ad16ae9a19c48690d23c479c6027492a1c461026cace257cc29756a34749458083690a3eba56225d0112f035690d4052ad3047a3495276024ee0719)
(k 7 10 0x1d280a7422d2ead0b54b8c12554e404a1966e94ea04325ee1164b91ee52b5d2b112b4a9013a53a2549d2b59215af713ae95881f5024aa8d1a6f1767b8a32ce022ece5205010f94490140a9c20602975a8bb12ee5589413dc8892d38be44592d7c92380c84255014bb4d5a7b))
(br 145
(k 7 10 0x176952924a9769f13352ca4d15191f6954fa5c9a84aac5fa82c3c5387c9ca971622be6353a54f615a64c345895f56b94f94986f59c9c5687e8de588d30e32956cad2a3244a4f6ad7c8fd1213e9d2b131438858a6a90d167650c8d34e52ad0d33f4c53d943314fd2bf357da553ef7)
(k 7 12 0xad1fbe4a6982494ad7c94328d2f030c18ea021630d648f956bdc1f72986929729297c83f65695192b11161c5f2ad7b81fa56cc5ca2b4b186ca50587d1c314f60e2b11a63e53138ab49512a62c16560d3a6acc94cc47da5c5689d6291b25cbb4abe63e1312344ab4cc57d9fb294161e1f26712a7ca5c0ada19c48d11156b4c92a56b4b152e44535988c51254b4e2ad7cbde769f))))
(br 115
(k 7 10 0xbb7dc65270ad51c2c4fbf44660b2113e3a5317b97717242177193f5621625aa7c93ab44caec5db26630d10d9489f32459ab45193ebba18e9143a7881326772585847582a315a930de435022ecad3253249ace4e24c8111d51b0425566c90c1a0893a76c9a6ac63303)
(br 139
(k 7 11 0x26e9f204204c94fc644462a20cc92b44acb1a773751a7d8a28cd30ad3d93f4fa5ca6c9e621fd2734e1af90d34fa9a51423b413d93ea362864d742344b4f88b32d934d9888d262d33261af7081259067286310299538e51464b9ca7b5a84e916835888b5684ba3451b1429b4c4bc649bc0d3ee9)
(br 133
(k 6 8 0x12724ea3484133259384b9c4959f84ba4f2b7eacc5893756c0c9396a4dd27519372d5066488acdc445263da5ca686392c9d5af9)
(br 145
(k 7 11 0x99274bb2cc65976a712759869accbb4c87e90d3e64e672ec7e9ee8b5387bcec2d4ee9fc9d2e7b1fa7c886bf61e15ae51caf99382b5172119256be5ee931f232d3b34c72a4a6592abb8f8fd878611f2234fd34e565f0974698a1e47b69cedee9f)
(k 7 10 0x2ec4b97651916fb1ec7c9f6222fb8788b18a7e9edee5f1ee3ecf72792918a51c14c22430f16333c7d764b1277c84b89793be53249cfd0e54364efb242868ad7cbde5224b0f44e0a930f98d9f62b6061257cbec5699272a3b039390d1068e99256c0c4199249d5af97b833be462a528892534c51b15f3030fb3e4ce49462be52f1f12e3e4a3262974683da5c88a3aa36292b4344b1ecf969bdd3f3b))))))))
(br 137
(br 72
(br 124
(br 85
(k 6 8 0xf72071142c116a19b8bb539417bbf44943f8b21eca337ce54b7bbbc53a2e929154053122f0d17a4ac9702495cb27)
(k 7 12 0x4a4bd2648297a4cbf44cbbd26133370ee92c9e1621a4e5273e9ec859de6990d939be2ea31ee8b88b438bb48c5da1c919ec4397a4ca4e4e0f64990f0d7792785ab415f414877e887779be8242c7b9ec4de0a9325e8745893a06872724353d939ec4e5ee81a4e6f8ba849388b46e0a1fa69aeccb1df1b438f749c93a46d31271b1a6cb12f93a3669aecdea7))
(br 119
(k 7 11 0x13115a07b7bc8c29cae3db04fa48c60a8d8a0f62c52655bde63110c514945a85ce85c544fd318e8628c150a2c1b6628a9129397849a2c7b9193111d45895a0a8556fd060a1c81a4e764ec9da4ca4a969da2ae78d88ba466f1329316b45d8287458a3858b5c5ce742c2da1643ab43c923aa992b112945a668ba84f623b0f0f6f722a609330321e4fe728a92f818b594e968b1ce8b91537a8d570d)
(br 126
(k 7 13 0x48d05246ab15622c21f3145516870612ed1545aae5e2648b85899116ab91c341428b6086d14258a2d264754128295086b065e8b55c0c8ea0a22c40d1693978a191843c98cdeba8b23a8888b97a9d56e510b51823cf780a1b3326286a2d56bd)
(k 7 11 0x49d568b8c121a2b58b1573c0c314938bd2b5a628d8b170ab60c0c24c92a62ab93b962208b99a2f3115673888992ab8bc9c3d9cec50b5a8cad284f6d386bdc8185694ee59890322ae5508ad13145a1e1a1ca86aac819264fd0355cbc5ea1ae721b231423966286c5e4e48c5e8ad445ca182a30fe4fd3937ab61a10a93a727b50c5da645e1701))))
(br 62
(br 124
(k 7 12 0x934c47e8fd1269dbbe3622c959179c91764bbcfd7b91b16a7b938e51326f21da6a724e6589913a81859214e527242938c59c8d372c5cf618a5939526a30a34c87f34c8b8f6a324cea1176995c21c7b9e9231be635f7288b64a845188a9ec8745887207170f6f7628a314e43c6c4e62290bddde4561648ca32568d8a385a4c1435f5a9ee4ead)
(br 126
(k 6 10 0x3045191672c75050c121a81ac4a145886ac57628c869de819cb1b1422c90a1b4c158a2d272f03d916ef1330d58895434e522d4208b3dbbc419330d53c8c116a128e1b0b)
(br 119
(k 7 12 0x30448e42f707ba0d82305161ee8318298a2d3a22d2648d5a45c93182429ed4e17b310f6c151c4428cad285ce85c5497a164bd0b8a87b27e8b9190b11653942871924c9235554e22e85ce542519ed82126b10b624e362f491992c13d8c1192b145a9c498f651d4b45a842af3951dcea5a8e630d)
(k 6 9 0x11512749888a24c18b9414445095b1518a28e32c173c0c48e4e3042b646bd18303246e50c93954e1ed39395460d33da2d5b1788929193310b573a2f2727298b4e1af7))))
(br 124
(k 7 12 0x42c7b0ad325de8baac7303fa9dde0fd4e515a0856d066a49cbd171b08b4692a4e89ac7c8f5681fd5665cbc990a29412acd472bf65e8b19664c5d430326286846c049da9c42ce597a2c1ed5732e02205cb1750b4c18a8b4688b4a8fd133314354e25f35314a09cb270aaaac0c1c58a8b45d5abb)
(br 96
(k 7 9 0x1dd4f0d14ee5216285ca86a2c938a75d8a7116a169c5c4bd4e4bd1615650a2c2ec8ba388b97a9dcafd0284a772cbdfa254ab26aa388b64a8443ed68da5ea786bbc1fa954356211e469848b558ab23a9945c808499749d8ea2d4303)
(br 138
(k 6 9 0xbd08d62a2c2f60211a45cbcfd25eef86a9c7290d45845cd606435dead07780899cbdca26a7e9a72f39e06236e70e6499572f42dde1ed0b102648fd4066a3950321cbc237352364381b9d16a1)
(k 7 11 0x62942285cafd22f011fa5051162bbc45d43031a629d177288b9fcd35e84687155af499274ad2169aa851616250a2c538309326521e7145af445845d1d2f53b95fa13244a9cb107344a743f8e60fe45c34fd3da85df31))))))
(br 142
(br 72
(br 119
(br 138
(k 6 9 0x1f57b31103a19492cab446cde22e161170b40e92a11462831b4f8e78181ec6f21d16ad12637a8e16c50ca28cab5e95a116e72ad234bc8bc6d4301)
(br 75
(k 5 8 0xb129e7621442e1ab14ca4c3a932435019da168b9ec58a1c45cf63f503959039d88ba85969f)
(br 145
(k 6 9 0x4cd0f13d4c5ee0d3ae97b317ece44f9424c9562ad4e8523627c7b7b8ea202f79d8739257ba7d7a7317a4c89da4d4e29d5727)
(k 7 11 0x11637bf45e9fac5039a2c81a4e6f50c0421a8b28cde40c8b28dce4049d9325694f0d1415ea25260939bd43011930d20229c831bc8b869b5561ce9d8ab64c350142cf73f21699a1e22cf71a65ad47879cf0d3f67243c958a39991739e366f398d307b51ccc39e66325321bcc98b9111129353c6c3d87b8ba1655c3c29d262aa7b4f91755bdd0b31))))
(br 129
(k 7 12 0x117492b43792604ba4a2cbd20dce17d3ec524e7ba2f3d1a627cab7b828e173f15a4c97dcf0d12634d3e558ac92637837d461a88a24c17387f1c4d372c940c1aaa1dfa34dee2642ad12609be4e22c60c9c4bd164cbf4449830b7386f2062f01)
(br 126
(k 6 9 0x196539f4a4a841d4ab50c0482b14458591562cd56020bf0b11ba488b9ba7d8abd04f90e558de4984f944ab91a8662e5)
(k 7 12 0x314d31a70d09729da6e527e8d8408b145c2cd3316731711b3f91b28e1627c2faed8ae722e27c4b84fdad7621440aee3717699178589d24628443a9c993bc3428cab37a82aaaf64f010e7103172ae1a2848baadca0e2ab5e855c04e545c495263247f558a32adcf0d93873c3488946bd13925e0a8892517e1a9f6282b4f72343462a024065614f3b86a7c519961033b051a147325ca186a036b3dc5da6f7))))
(br 129
(k 7 13 0x28456aeca086f808cb2f6b69d21e8f8ef9d8b1284d385850b962e970778ff015688514c6704345975420ef86a6488ab422e4da48e2434a4b95dea13285693245954569fc9da36efa08714648b933011fc4f51938a028b5e84bac49925e9391b8ba85a6b3073bbca19e917099116a1a7cbe0315086a02995996240437a2471559151fb411c445a2a2371769c0542c1)
(br 119
(k 7 12 0x3f43f8a11430d13b01398b1284a71ec4c942b3428a7202992b4525ce29e8b1fe161de02a18ac6c2844c93a50c062ed3050c5ce645cab156b31624c9427b42a2a13222d431585c3c5894e4047f34d3246c498a72666a7f07b34d1b59c3414f2f3f9a68dc05424053b27202868569427b878509ec49d42cb4062e4461697)
(br 126
(k 6 11 0x10121e8da845091f46d274c89b869a373798a92a14066ab32322658a1671b80af429c89274c18c898c3c98c6d42e5)
(k 7 11 0x59a1a72c6c869cb0f10b314731427f8d845c2e1e2c5a62052f1722e858fe2f4c527c8aa8636102995db9c2153526abb25e66197150a165ccda685834d67250f24e9a63042ed32b3928a1274599567f132bb97c5e4e2f4b342c4f966d321a59c9c214bb3f842a649d285a616699274a193c5e3701)))))
(br 85
(br 124
(k 6 10 0x14b1bc37c5c446be4349348e92591238b9f643486a4a8092538d7c56cfb48e2e3ee1b4937af41ec479ee435466faf8c948c4ea5a494e27e9be929511f928bb42e62808bb8692691931435926d)
(k 7 12 0xef17a4953172a064c5df110a1729333ed7a42d234452afd08ba466d7793f48d2a40d1548c91c5c23d5a4c53b1172848ccf331255042cd56226f12f28e6247c5c85a468abed7b0110b60926225923f448d17324fefb14e8894d444c98bbdc929297dc0dca22e225f7491f67b913251111fb7d28923aa91b015e89fa46fd4a8929238bd2451cb645d926d265df0d))
(br 73
(k 7 12 0x404a7494918a3978a385bec42d325894e8122210d60bee5e8590236c0c8d93b2660240531316224bce78a887246994ee1aef1f6292fb9187dba5621f6871f7295684ec5b809f67ecbc7e92f46df72953b943955a5241f66fa4a84ea3ec8d9a6a72b50e101a5c34a72b532f912f80877c54f93e90d445156290d58888a027ca4697a174f12f9f911aac94808f981d047c8f99293f80bed5abd)
(br 61
(br 81
(k 6 9 0x4048092b0d3bc49464bec810c57da561a4057a21a4aa02fb495f30b0953be1a2edf22f495808e91f495408254817dc3429b492c90d284def91637da823cc068e2562317)
(k 7 12 0x3f4246fd3bc69bed2b0d22e888ac885a2e91d452b0d7d8a09a71708f8bb9473af60221dde28e2ee231707f25e5b0b48df2ad12340406fa6c2d237da561a3edca7794114d4347785bedf227a404e5254ef8690d4f46f7cd1ca6c8e2ea1))
(br 67
(k 7 10 0x4047e87722b3b7db945390b8093b42c777dc343065e73a1625cc188c0caa9317e8c5888c186a2a73853c3676ef0738d8d365a06147326624bc3464c55f6236479766f11f4715b1180c5c34d491a7473262e0e277276175a6957d84b3ec8b9df3b1f68db4d4e2f46d5651107dc5c96446767356834c219c65f1722f1b20651d118bab576f9)
(k 7 13 0x7cc6da640454e5ef95da9c7b8e65da3c3ee1a276020c97dc3501609011025e992fb8a90d4c50112cc921a992b6b190d3ee8e64d2424a7995977537ca8c35977231a607da64be80c34812545250d494a4c5d2af951c2c808b139976495011014cc3480a0495202bd0d68d91146d8225bbd46e7))))))))))))))
(br 87
(br 115
(br 89
(br 121
(br 132
(k 6 8 0x49e329510b3e90f12f0b48c859372740ae41029b9f84acd61e48431a6a8c9fa9591840ba44ba544c92a52a1e4ebb)
(br 130
(k 6 8 0x389032d287211159d8c5a5899205772f0b990929485019fc2c3a47128449ae5218ec3c5c8a9316972b)
(br 126
(k 5 6 0x5dc9c9507d93a8c2664e8ca1f3d21e4c5018a895d06332f)
(k 7 11 0xf22d4e298a3b21045af4b590c2c2048b9f9254c485c76430f262929161c5274652511643cc576314ef4bc629df4b2333b8389593f988959e4a1a7a2c9917b252d617151322167d5c87d5d81f63a514657a51451849cfc9f1d5a93b26b2f23b232332b8a91d12b2323a52c2f502bb4acde4ac25536a5bbcfb410fa204a55d84a946811bd7b2507d206769584d9e43ea8e3a28ce94852585ad64f01))))
(br 119
(k 7 11 0x4e51d24298a3b0d2429893348499a4295266a59e677012228e84a97b252644c926408eab58689b28288a474b0fa19d024851e12ca543cee032711621d31436970f04cc8d36564abcf52d2028ebf67648c2af3b92a430145443c46970710f456b24c445a1f114045690f98c56961825c9f4b5266430b)
(br 131
(br 93
(k 6 10 0x125424971a64da64485324853e7d0a5258bd91a2c0996998b4b08acf5329b8e87492a63266121368cc55090ce31cfc4c92a84c367681105969fa4ee2a4ee122042ed644ac4642276814461a87)
(k 7 10 0x17afd23a56b142a64284a2a2d509a192191a6c27e42888c58e89f43c12da662941485731d828bd2429b11d9092191b4e034b1194248ebf4ac94a40c5692868971f412a972da067f3b15a22b4b4844092e4985cc14e9379053a5173f8e89fc86030b))
(br 130
(k 6 9 0x102314fd2a5272b038972c5a5c7492c243894b1733f40942103474fcce13f90ae4ea4ac42643258793f43e030b)
(br 128
(k 7 14 0x3f4d34d4e921c2d61a0f21e4817492b41958bd21e6b2714b21e6b0912645840c9c34d6a509323489360a33211fa8ea4f2f358fd4252712e13a6740ceca19fa4f5a64f49ed250d1772193a64f21423cc8486bf43a97a4cc9c40ab24d4d33f682536324ec993cc252b231315e9234742aec1aec8460c9d3228ce91e50f1725ec864a2543e8a340ae61223c1d47d2064ea308f93ba4514ea4c8c15ec856b0b)
(k 6 7 0x2e47908b5e9332f084c3576516569511dacc2c2ec43ae67a1164ccac43532bb9792b06f2667b274252b0f))))))
(br 94
(br 96
(k 5 8 0x858aca05317787fa9e327d14e24f1b4652afd0fa5a846a4eff4c83e97699538652448c9f52b01)
(br 131
(br 93
(k 7 10 0x748e94555a4aa64464fd35a6246dd28b2628084391b313a4e240a9c6284c9031d74a028a88b29c458fa9f8ccfc4c4e24093b11723a7a4b0d0e954866a8a98c651a2648686574a043fc819e9f48d4d945232668d52a27c9b2558b21)
(br 69
(k 6 9 0x9521a90b142458a255fb5d12a3a58a61102405fa1317fab61627cad09f436b29162c5486931434e91d2958583e8ea4fac632434957eb34569051958a2b54f86879a05d2a9)
(k 7 11 0x10b0b2438de11e992d6165b19a549fa14f198a9231748c9de4b9983f66274ccd251d3418d886a54908918a9f616830614a90d488912968f8e8b526690a9695809014555a2033346c2445162d2d3e6b131868a7968e90408c70d41a9d522c48108192c6c38932fd0379c47d24a81828831bc8174c859a11a334e22347d4c9226f16aff23a80a062a9b)))
(br 138
(br 98
(k 5 7 0x3ccff10545aa4829fe1fe8798a428d0829e67d22d368125e44de60fa6b779fe12b37d260a91)
(br 86
(k 6 10 0x1230d13da093542e62f309ba2d33a4871b087114f2d2344d6ae1ac8b34d0bb5a5e5198bfc10e6f939de28891a64939de91a088b276978619aa8c97a6a9da1d1b01)
(k 7 10 0x3cc6f13b4ad1e23662a7040a3de7251323fd6a0d6669c5362047782365ebb7f9c54f0d24689846922a344e622d61a26448d2f0d33b8692f98a354e24435936779169914e5a828935168147c0442d3114140c65e623298c2c91c35de2d4879771909b5a84791d51dac5c5375714f2f28cc5fe2768122c8c9dea709f49cef35893cfcef51a6e027d)))
(br 145
(k 6 9 0x4852709529e3210246a9d722548b6288b19aa786bf44688b26d0f13727898b908b908ef93a6cd629c7d1ac8b25e4f9169b7b88b2275d2ec4c8de3ec9d2b01)
(k 7 10 0x45c2c29c9b4863aff058a9d7262bf4494a78c9193e88cbfc8da6dd2494ff62c148290f4742047d4dc9dd3011164d61642d354644cc75fe12b74c3c4c91b212662366b138089929cb1172cd7e88b1164cc2c93c3490a72938e925893a366a44c93cbcf337c042e90d2e5621c4b966bf4bf31)))))
(br 119
(br 102
(br 134
(k 6 8 0xb110ea127e9190b48e9e8b15a484814ac943890f46c7fc1d0e48d3b46d0f58a9c85a3649d1bb889f206762768f1629b3aad44947a29cad4b96115b513c89b2b56a1ad4299)
(k 7 10 0x504a526271282989314c9f43fe82ad02cd25194591d4a60e21cb5266161164c88b52cc5e6a11e646d620711b562a78c9194a84ad1b4f9273111aa75c8952044188da1ce631a9c2053635a648c89a9e72b8aa0e3ce46144a58da2d42fd))
(br 96
(br 126
(k 5 8 0x58cac39895a0c6c589ac4aa648c8b19582329ea55e6738da9c46ce64ad234b82c9e73d28e2a8b)
(k 7 10 0x1312328f216465fe4c5e67d0f33e89921e5252226b3179a2d1aa108720d4a4091a282813e83e89146c2c4cd4f438a52928d89bcd16c518a42d2a1222ca5446b15162e4955390f3fc8aa4a4c6bb0b3ec444a8954844ad34da254ff13349dfe870a321cb24aa94fa26693a1ca30c645847ad49f2105b3e93245a551b01))
(br 98
(k 7 13 0x873fc43bcc42cf35295a21e56a1c5152a56c2e222263ca44a595644e1e9586c9427e967f931486165c531127417993112b417e8952568590c8596428292a54e61d49127cd74b889f49e94f52e260f398d2ca7929abc4c4754246c86165048e8a1244ada0a1d4d4a49ea26a5bce0e44c489e452d2398a3b5d2ae83d3e1a2553d7e8898ada5cb4b5913ab92914b32a1e0f4f0ea41d0e55d06228b)
(k 7 12 0x9ec744c536ff11b31890c8cea242589b67655c344084dc8d0729655c54f24ad3b2469da6c47aae423fd47012464ba0e41d4e1e4810da8713b43a9c93a468e88123642b50931e487254a32d851c861610243359f60212a51bcc518d6b10d74f16243a9dfab9))))
(br 134
(br 98
(k 5 6 0x13147421dfa25dee83d3c27d222052e25d0712e46d3b83a460b25)
(br 102
(k 7 11 0x91a8440932ff1524c8994a88b27c997ba0a5f11620d4e1629b23d6a11b41a4c875487123ca74c8652d4ff568a8bfd3f4a9b4878a7143290e323095a7c2dfa0e254d2cab15b2726a2c4a1205fa5486b4ece32b7b9092d44c8ad1d5168f132a77fa5c4452a22d5220a3a9768b588494e290942952624a97656a2d3222c549329b23a41a8484a4a954083eac4992d4ad15ba7906a12768c9fa4da553f07)
(k 7 10 0x20a8d2848f24626dfe9f12520f09588ff203230f22067a46c1d3220a8d0da1c60e870813fd0e99538ff2027f927132fd0ca58c24bf23033c8cff84a5c7e9fe48ca5a7f3b84c1d2a09512a9991c0420f094a93549d0e4cbfd5abb)))
(br 84
(br 98
(k 5 8 0x83c847fc544adfe7bc4490a7f052421d289c55e6445ee8292b4c5fa8b)
(k 7 14 0x41e0a14a597ea543fe6221e22ad11908753cc4a57f840c65154860ee912a1e6ab47905464839e67bba50609526cf312aff90ba53212b88a548389ba1638c8d077e8829fe83a7c898e244d07a4bce2aa11fe88ab47f89f839072171579ba5161d28da570f1fa23dfe2354241dd283222ad53b343fd0743897828f33fc5d9e7072627ba0f112369f9312348195bf428656284e983c154eb9))
(br 79
(br 144
(k 7 11 0x202ff202a10fa8086d7496212e46c1d2abb09a9378cbfc4590620d1a454e94da33075090926a8cbfc4da33074ab341f48d2ee022028d989093dc1e68191c044d8a68cbfcda10941686711561f5768d21e7fc652e52ccd03e9e6861f6320a631a327d46aec334de3356a9b83ae48d911415ee19c5094d337f8574fa514e28d2843a68a951361f48d5dae60ec5)
(k 7 10 0x50636a113184ae45c8950f24acee47012022e61223274a63098d8c52549895625576b987bcc495318495a509d223a98c458af7212998a19b450c54c646450c54465235cc269a2028a8b98cc2676ff0ff5d8951428d464a48529ae6e4abf59a44446c045a91146c1482c642448d9891d4fc319e7312474f3ebf57210f74bfc4086f4abf4475faf710f3fd2e8ac158b2b))
(br 74
(br 149
(k 7 11 0xbb119445facd176938bb7f99a2e47eaeccd919b47f88ca22ff3f47fc158a1022ec14589032511a7d25231867829e66f5c90b232fd1fb1166a5c8ca224ee024651113255aec8cb35faa505c98e5a4641f6175d4f490a7aa29452e4889f6ba8d8088b18ca2a9e6f0ff88d74a9a76918ff31aec43e7a7bc9dfac1)
(br 96
(k 6 11 0x3fc12e5da4ef324e6d8c93549d0bae8a1bcca1aee5a286f32ed1b091272e4da24e85a64fa4244c8fb3b14f3e9330b0fabb22d1b01)
(k 7 12 0x2ae02b9202465febb1fecd18a334bb849197986d132bb80c8c62a4e2aca7aee1e4945cc254f85919405fe212f308d5cc04ff9f82ede71908d5cc0646972868d925858e94d87fc150f6284c86d236aa265d26286d20262d74faff0ba21c633e830d754f46d144669a1d2d350e5a46c25764251913685a1e205761cd0b79ba59b07)))
(k 6 9 0x74a64798fa1f6323cc5da65d220c2c906ff107052163a50b83bcd42cd07d8c89923602464475e70b0fa46c0542c11ee82825c1542c5))))))))
(br 127
(br 90
(br 134
(br 101
(k 6 9 0x22c20c754d91e136389d516b114e25af929656d199cbad1e3ad42810c23e6021e4e2146591f5028d1ee0e27f23cda1d6a1107669c5023dd0745818cc380d2c80c8c0e24b3687175c3cee99)
(br 77
(k 6 9 0x38b95010f2930f29f0ce75a0eb1242405323ad6212d4868e8ec1c8abace2bd1131c63a234bd1463ca66020f738a34b1265cac1)
(k 7 14 0x1d66086d2f4f2930f2389d43098238a343aac421659b890b34eb641c978ca264648c9f459778f921697808c338a044b9d60e2750e2e51f21e5824bc069622ceb87a644f8714589327da6ad08327da62c420dd27bb0dd622c6313219a71204c63ab0d2e1463ca6582a1102588b16689322c41a561951675a048a8989851575a357aa7)))
(br 124
(k 7 9 0x5ed147b9474d19623493898592f451d36166129a9689d2da27e9a7d98a843dd32ad24634d45137859a73911a56cd6262b44695a2970b4ecfb5d2f6420d389a3ca124e57cd38984d93c79276a39b9f62b01)
(br 114
(k 7 10 0x4ec93af5091de69851af5371d20e60a0a3ac288c63acc63aa104c9b50790ab44851d508fa097909827d4988392f3d14daa82ea5e7b214250540ae441e3e49e12137554b49acc443e634d0a6a829b93a170725e42e91d226a4b94a83ba64e08d60cd44d9a69acc6264d43bce49abdc26cfa1a64d9f67b059190725c3ea344cab44ccf491893cf430d560e60af64301)
(br 94
(k 7 12 0x4750f034c8481079a2d4e4d9c62a60c641c51a0fa38a34819d8a18fb234c4c195831b351612f27cc49e90745415e2a97cfc9e7d26299013ca39fc54fac14d927335311273342049f4b90c1c1f50216c9b13ccd38c540fb154769687b051f012428088b5392149d3643c34963194066224f1924e8593721839d6e9)
(br 119
(k 7 11 0x28d13196cd26f211822b53911a0da8b33502f3b0ae41e499166822349990858d1a40d05210fa22d02f35ccf42667244c9ba8e3b310b91f5025c4754f8a748d1f1972779c64799024982967b27051919454760e60c8414acb9e847d845b53277a5c54f2266a5a6f1551899c741d53b3cd2e3ce0e1f4a191c84319e623d02297330eb3714f234588d65c559b01)
(br 79
(k 6 14 0x2025cd0c5cc640268bb5b9ea629ba862a8c9d219b091e7155c87bc75191ef23456033509ea2e6a25e326993713798b4d5a25c9dcd49584b9c517195c9011726d06769c548ac1d3721)
(k 7 11 0xc679ae531414878aa8b9a5c1de6e923a8289e4b846c1c50c8d9b010ad9883cd5750cf5318a879a5dd24cc3cd2c4ba46f326603352b641d0f748a5c1e6219a6d11e9720307aac2c798f34b88392ef39e83cc75838754b93ca3a694d0e22c543051d59b19)))))))
(br 105
(br 132
(k 7 9 0x27c86ac48f132ad14a7c8870ad90a1a6383a545692a2b4758ad83a564225a4389f9dac61a7cb2c468712444b9d610ebb83c852a2434710d4aaedf22eccb1f290a542ed1a3e52a712453ec50309ddd62ecad4b831aed4d8384bc14a30ea4b8fd48ac41ad2e8712e48e0e93123a0a55cab9)
(br 76
(k 7 11 0x43887858d648d1d15739c85270fa46a0b154dc0441e0295058642798a8951ae02ad0f97a89ba7e023d4408db014789886b80af48086b90b955a484a53e49183e98e43074aaec2862a5484064f1d1425692748c6d80c55de13e27d4227d5b1507791bd448e0e4ed6b36836ced234fc064208d0da3ed760241d772112380c55f2cb)
(br 153
(k 7 13 0x8fc144850ea910626ca34090743b941ad0eef13741c415213e50d75a5cc6242a9106f90c70d2428aa1a8ebbd0e12b0d3e4de26d3ec503f50d2622461a90d56a64567e9b8389b12315d074d89f7593c27e574d93f153e841d069128c569069f13d2730d4b5f29530af4838f92552e1f22449786b147ca0e41e1a954391e2f48712a633e89129497378484fa21ce2c511f33a553ebb)
(k 7 10 0x568f941d1f4ab2c4b851a048ea448fa55cab912e4853e41c43c4df2c505892abb2aa9e9eacb4f84990f150d62b5d6c522249e3a3d64227aa527ca5a1e2acb7788327c918a1909018ab2df22b44b9463ad261acbb43ae5ca7d))))
(br 130
(br 75
(br 98
(k 6 10 0x1f572bb11ab48d65d93707d5ddfcce1ae872b0a1106a4a45870d2e21c48361aa444443dd65db0e1a1d48320e9f11f4deba1865abb908b59bd110de31c843e86b37d044fc242eceb298eb47b0e5695)
(k 7 11 0xe522d36b125445890a56e55393a464fd4848cc354213b1907195bf48d4a838c34e90eaa10f3459d63ce569554b0c13f1990829e42f514f1954919090cad4ea986b348aa468c84b612710a63587db8bf484c6418dfa46a544594ea99582344f9f59b19909090a18f5029b2a484bf5cab9))
(br 117
(br 98
(k 6 12 0x30d194244ac83ae8468a6bdd472d73741d74c21e461a35772112a24483a55870d034a0d86a913619d0641cde2748d2429521a9b86fa4a4586bd)
(k 7 12 0x5daf4e5a8c8c2a65711152a18a990d242a6564849eaa586a108d2a656286e511a54cae22394204714daf63ae9091a2abd4853629d521163eb94bd1115ea568da1ae426c41a9e6620c95152a75d8a91335d658a5a84918a196a428d28695a42a961c344752b53a1213e46c8453cad721524aa9d76083458832353ea12725da541dd1a41aa58719))
(br 131
(k 7 12 0x186a0cb41e74950c545398719101203193162a17252cbb4ad265a0a1a552258d251140666bd19a539861529130ccd2ec2458a66883234955dd442ee7b1199c344cd368085b14e9b12396a2a7ea2d723f4b92c49521aa921a80a3576e51422ee1a2a443552cb04f90679a2d4280b34236022352abba882f60279d2c5ad1abb173411522859a2849d2349565976c38c91d1334d8c365a7c3e89561aed8b21)
(br 138
(k 6 8 0x31453986a113e4766e14e8d0a754b3633210fa23d19137438087d50c8fa873320250d193ea9d7248448d24c362af41f57650d7a508a950d72e5)
(br 145
(k 7 11 0x464c52850108d27446b36022745393ecd8c9571772f32d8b2114e7a97262937196a724295b0d42a939453943176459f435a863ea6e022aa915251911b015c89bc858abd072c05320fb015e850d7b013d45e9f466c354e4844cc3596234fd2a490b2c53aed2a4249bd44618fa84c858a6d)
(k 6 9 0x1370111647536e90ee539161d286a34a995b0c25916cd2264792a23c83254ce0fa4a99e6e26d192a486a354ebb09320d2a5489b8ef4b184a92d94121319485364dd76c5))))))
(br 80
(br 97
(br 124
(k 6 8 0x1529cc4c4ec842be5d9e8fb1508b1f9964349cbf533231eea6955217394acc63f52723e5fc4b98c77a595590c2ceb2d)
(br 134
(k 5 9 0x4b60e7b98c839ee752469914d12a43cbb7110633a04c63dc47a54ea4ca5c5c4c625532c1)
(br 144
(k 7 9 0x671d6830ba66a2c839d63362a810ba4a8fa9f25a8e9d411acd8c8145061f4cd4fc65d24d50b12a66c3c1bd4b3e85ad165166c66034d0fa27c39a551a27d9a990c14561e1748d1f48b1170730445a5e32f3)
(k 7 10 0xc685b0523127879824bbf44f44bd361f011fa668731869a79927609d618c753cd2f1921e314fd8e8e9254529d74b33466a5e325c4f3116979aa7c4b90f27295c8dfa11641c1c66a5ceb8c83b8750eef38987766cfe2aa9))))
(br 160
(br 101
(k 6 8 0x4fc642a642eb19a77c0418c9f232ef52a0efd08d8c8c51323ccd53e14e8d1d5524dc871f49ba65df152428f854a72fd8985698a9ecde2af9)
(br 102
(k 6 8 0x35a7c77a04a929a79a2c4d53e22d5277c543bcb61f4952a4ef358fd1de9bc551945a5c202632329f9586b23291a2ddea5)
(k 7 10 0x121454455171d06345cb49a9de5491d728a909a3eb9421e2651bbe2a510e53bd0e4b52a2e8ef3ea5c72a322bee511aef8abac10eef27e2a535f212e7ea2a9f2268abe4dec511d7aa324692d232fd4a843cb49c87d26c46a2de7150b3a56328aa26fd7787ec4d157c85551b21045a1ca346c5487bf43ec75cac1)))
(br 153
(br 96
(k 6 9 0x434a69fb374b44b50e21b4b44c9ba5b2131bbc3bd0e3dc6b06135a1cc6e52427e8959ce5a07391a648786a54779fa22afd4c9154691d4548acdc86c3d0e8b)
(k 7 10 0xb10a6f74bc90a7a7e8fd96c1c808ef8e8f5968f7255fa973ac28c87728877792f136671163594d3f15048c352a20e7325c41cd7154f84ba2b377c8a94341ad3f2114d9bbe4c2c50739190d2a44b8f34060eef2d8632965648d0712a1e47d4fa5c77a94d647477a43152428ea1a3ce2b2d1498aa02869018390779c8d16cd))
(k 7 12 0x10f48d3129b2111a8788d91c54fd47448df2216f90f94866eef8ab2c91a3a48e2a4549743c77c8e42cd12145676958589f48aa35167588aa327d0ba52cb439916fd608ef2328acec52cac9091596890946328b668873cc951e640aa491a2af9658469624550e8b0fa438e60c67997487a1d16c125612c6321d16cd018c873cd1640c66421fa815488acdd237cb2ed6a7))))
(br 75
(br 140
(k 7 12 0x588f34ab04bb1063be7618e5645838a5576cd1fa668de798e9334c60c2c52e53e25645b355252c9e89fa5ae4458facd778c105da7cfac50fab9162cd90d043a92d3a4cd319e62ec4ab1495ae53e12a27d734d09f5c92b2d2744ab364218266a543a90eb186c243149d90874a0c74a9d520de611c46911e11f3540438b36e233501a698c47a1a21a7166886c1c668811a461a6a3e42750bb9094d95bcd2ac3)
(br 150
(br 97
(k 6 11 0x10d3a4869d2a70bb4f8959dc7b9d28354b14348c22ece21375d9d65321675a3c5dc1cc621b4321b0710b7aa12729f290a1a8f3a91f485e695)
(br 83
(k 5 8 0x8172bdcb1152458e531ba45888f4352ac111a4352a74aec588a92548b2ece2cd)
(br 132
(k 7 11 0x1c4cd0e2c13a49091627c7166ab44884798e567989d99c918684786327e3f493a4438c70d5d885a0448e9274a1a7166a542445c45693b3b35976714f84698c7510d308e2870c238a7d2ac510b0c72b4a862dc4a19224851a5306131a553eb9)
(k 7 11 0xc509b72ae441cd6247074da5421aef1de86a6a6309535a7d8a21c35a7d7221b3513e86b15761073599a952e44f86b4ab14799f286a6cdf330715892118471569114352a294b10bb38a543c9214450d38ab59a43486a55821de4694c21d5a14d3f430879892174c1d728b))))
(br 135
(k 7 11 0x1ea2e6620a6b9176c52553f350f7212e9628c326262972fd18a74c4552404889d49ca828494323e024d5554f622634acac56879ae51a2e6160535ca353e1e430e4e6342c748bb30d1e8d4a8a71e6b930d522546f12ac34258b211014a898a5646c05823f44c5e6a708127dd2589314392b0950572e511e234634a84ac24a708f484e253a659a29c424c6956084ac258a3344ad2147a55870d)
(k 7 12 0xe33d7c9ca23642ad2aa83a3e29d0786a545490d1d52ac303ec050d469621f50d538f511b01292a6a430d4ab042661a435412aa86c8486c055a42446a421addf014352acd1432891529d091f84fc54205ca4fc26761f472bdc468facd08d80a422361295a684ac2437a6c4faec1a495a18b1988fd4fcfa8b79ae427ca64860e4543be3a8aa434da08952424ad358617656be435a7c27e76485413aa5612c5))))
(br 135
(br 70
(br 96
(k 5 8 0x404619770d314b915588a028ca1a42e4e4344264286a1d7695)
(br 117
(k 6 9 0x1114648c88798c342652a4359662874c844a94f115e9849585cba6428c890b2c4ab0e1aa92429589584823d2aa721e1abb121434f243498a1abd3150f15)
(br 82
(k 5 8 0x464e90aeb2d16618cb4fcd41dca74a8e919b194069b2b12ae5)
(k 7 11 0x424395ef3109929deb211725e8f227d9b011e642cbb21a5e9728b4390127d9a2eccb23221e62a919abd39480a325ad579889f62c84a31518a485ea12b35808954861a4250d14f190cb628bd539844a8cb74aa48ca42808a786aeca0a02506324d48ca034d90b367e19b01434a1ae4a0986c58a874af421a8753aec7b8a974b2c2eccb4f97ac51526597645ae6626d))))
(br 60
(k 7 11 0x1233ac1f8a61dd96a5304968c5a09d6609d49ea127ea647e8cd8c8759769512a799154cb2c79ae66a9f123368ad15a998a85697262c544aaedd660c84849156589aa54b16697626acb26abb4c8c52edd660c342233d4662a314e9464da75982bd)
(br 82
(k 5 8 0x4dd964c51918a8ca62c354cd427ca232cbb33461aa4c72b13542e02e5)
(br 117
(k 5 9 0xa917262a32810c3728c35493e511525d98a274a93dc956198c254ee315ee7518a8714ebd)
(k 7 12 0x9127c48952771523cd3ef7152a707d2053e2f5220a747af421d7262a7c23c9f21e7a5063298aa45ea44a3150cb309525d99a2a4cd33852ccd1e74165a7cee19a631d280a32bd538fd1fa84cac90bd42566b0114f0d91862ab43cd3eb909f65ac43092b3993542d19a5af4bb0bb539213dd86a9988a92628caf429e332118a5da1c80a3286b362a6d)))))
(br 140
(br 70
(br 132
(k 5 9 0x40a94eb0cec113b276873ce6a9f1275c88b29a79d2d27608c127c955d92341d9b2104aaed830d)
(br 97
(k 6 10 0x7714aa714e510338513b94ea9748a96683ab04a70cd9092f80c1d2b4d127958c190bcc4548b2929f8711a642bb8385da5674a9ca225582bd)
(k 7 9 0x454b93353f211367997266bbc183279592b3cd3e6f1159b89595c7492b07182669de9a1772143821e2ab912ac179a2c4a874bcd523bca95c88b4ed2312377c0432e9a52a472b668f3404511d2669b44f47d80c557a11e86aa438af429b011c57acd20e529d61f64686a5576a7)))
(k 7 12 0x27462890ae4c53a9e68127e950b933642779f458863528a55d87d5c99a8b14a2c443aa4a566972262968818ad2c2e8818acfc918811de4c6a6334a39f9f62a5108f328fa1f4e9b59b57aa71620ee7521e1a0ba36d2c51a74a53141f46da5ae458972cd4f8eb1cc9690d21c86c1d9662d2c4360e43aec30b352b090bb5e93f5489d19a4f93aa9288a6a0e9521a4eaa5d62029512b79a04288e940aa54ac3))
(br 128
(k 7 12 0x41e6661af421b0930c146ba7d90b0445976ad0c14d9720b932ddf15a18cb2e4b23bcf91821dc9f4cc84fa32cc1869e42f48494ebb2c893cf4aec84fa1a47d4261a95212f727a3bc41d0642d2a2f54f21aa884a548aa9e861df3d0bb5385b32ddf1508b2ec9f8388b2a2bd53c84facd)
(br 134
(k 6 9 0x53aaf130bb5698a0bb97b1483986bd27c845697a62899659e45da5640871a882ed326d0c3aa9095dc1e42951764d8bb4252ac1)
(k 7 10 0x1414c43d68244cf798bf496a7a569ea629133de62f90bb2f55a6285da6453bcdea2b53172c84a48bdb094d227371373cb2e821f64222c7d3343be8290bcd722eca0bcd8b15121568cd19b215c8909eef96292b176ad161959e6c520e3090260d54314cd2ece24acbb3cd023ccbb60d252b09))))))))))
(br 119
(br 121
(br 90
(k 7 12 0x44ca594b4b9278794547440926b983c8485a0e51846902c189c64939254f45caad1d90a26264a125d9a25e1646424e9a8ec84409274183c544855a44d42f911a40848c39d2e434724690a2a8ec1c499412d95626c3fb2cab0fa59cf6462744e9fc8fa5c9cf251c8da9c464b616e9655c9d4608d90d1c0f2932064e2ce36103278ad044752e8389b24c7f93c8d9b01)
(br 135
(br 122
(k 7 11 0x21c22e831314e12b232428ca5d16b92629084a90e83132ab9ca4e0752b90e8b2ad2ec10b19881324ad04ef470ef27919250ef275294123290881a09e4504fa954bb2c496421427d14299988972cc919064c51a264814bb2e82cd)
(k 7 13 0x25d278cb044ba1625d1647556b91214ab2c5395214331669564f42859b31658b317273226a90b198a5d16fd1426088d2849918a8b2ae264945e95a50881234ab24d8a22d734108b89c644c98222d73213c85653598a8452c60d3d1655ae4859562634b1029a9534f45b150e5049949492c2c5291a1f5422b4a14cb2d9b15))
(br 140
(k 7 10 0xa3c8c60c4d070932d881256023f44a963230fd4692e81609155e9f44b89724e4bb04fa2464bae43e94a51d0ec12f60226c3ea7ab92624f4c2cb136bd83ccc41e42479071f57b2510e4b88392f2117487468fd0b23ea9440a5c2e89544d4aa16094b48c5891b89a0d7aa7)
(k 7 12 0x50a664f151f28ac4c32d1583881294cd226ab929470cd85a5c50d0e4551d50c1d160962e845c4d4aa12f54f2d13d9380c150bd6434729c4c93655c9e26334668cd50c6c93c4dfa11d4b85999699136659f64e7924e9507d0fea19387d22d2ecd808a092799c842565a9085b1429b93be44a99a908a596c9b0f2cb93c060f23))))
(br 133
(br 90
(k 7 10 0x3e4eb0cd80a94162eb41a1e67163372ee516ae58880d5c6766a5c6690f4dc478cd5995b47339212c60e4ba4c51c5d294ee2c52eab21e56a0223c1454c51f4b27d1c8c84ba34aba28c145456a5d735790925143190999bcc42ceae4bc344992e52c059a57)
(br 76
(k 5 8 0x32c4559aa10fa4a95d435425e91b6588aa34a166c8c405153d5822c596262a13d59b0f)
(br 146
(k 7 10 0x19a611154399a4557a7d12a5899a2f4cd3050e17b4b4544992acd3cc3c529628692d21f4b4858a66895334314cb4a99aa52b8cd498c526e6726f0725acb43a5c52838a232d1e58a11175af44792125b114a94ac5162565214ab2cc2ab)
(k 7 12 0x4751522a8712e0cd4da34a5a5caf2312e11a4a52a7324cae475214a5314550f0f23a8aa5246ca5c550e41c972968d95e4625c304f2485294a95c3d6368aa1e1e1745721c22a36c869a86a3ac51014452128715468b128e3ab955883c8c86a622ac877acb4509154b50f319263e41fc551a12f2d22b0f4390d45443e632147556c510d96b36ba8b))))
(br 85
(br 90
(k 5 9 0x9325d622c4b249c973884692ecb91c347b9479384ba4e6b22a939e4f791c0448e02f9)
(br 76
(k 5 8 0x2029b1fa86a8409735c8dea8a87b8a593c740db273cc8e020db4712e2547993c8e1acb)
(br 69
(k 6 10 0x89d1c89a8e174869fa7991a843f61e0db478e88ed0d134ac98d1e2225c50e8e3b92e951fab12d6f791ae41ea7ed1e2651cfd14b1d4461e28e8d44c509748a92e7921a952267e96b88bde46c5)
(k 7 9 0x51cf707bc45d6405114e5f2951114886d52b04529014e8873dd224450d4ab2c4793a4a927455117c92d22238a561ac520286843e22eb21a4b63ef94a8f72c421e02a50f948e1a9565891be44392e47c44a5093be52388a558a61))))
(br 79
(br 145
(br 90
(k 6 9 0x5e93b2371d454f24dc6725d9b0119b0d11d2f417b1b8eb3602f710166a3a3dc79a08a2a634b3357b07)
(br 76
(k 5 6 0x12ad31364aa349b88d3b830a860e4bb2c4b9212551a3f50d45542cd)
(br 69
(k 6 10 0x86a844b9426b14a8a8f55152e79142b112e284a2a35ee58880a22f741c97454f2b9097284d625c8d285eec520e46cf741c5cc051a1f4b9202ad4b93725cf741d42cd)
(k 7 11 0x8397a833ac418f25e9ac468793590745506cb1969b830af60e315ee2b49512acb2f4f20a6c50d64a8a6cb4b880a54b169c94254b1699422f5061725e9e410d4b62972971ee4559aa13588d1ee83b353608d7baf5d60a641d1c8acdc9988d28479a599b071452f8a60a13ad643c9232535a5d967d))))
(k 7 11 0x3e59675c7c0a166c760234e232b2528ea325ac1c52a0e234a1629314a51d3359610665c349cc744a9164c5253ec45d70f22a86899c660e14235b34eb8790d3dd0f21f078e82e4d62e5d70f21f2588d4c86812ac588c960e1f28ec1d014354241c6697a335fa80a0f3314b25cbd3360f258c9014451f1fa8089521df31b698294cd8d866c6def0119b0721a83be56b3b))
(br 73
(br 145
(br 90
(k 6 7 0x1ee909630726256be489931669611649b908a71f5630d1322e5023c93b266424c51d25c4da37277b8ad29cb31736126d9b01)
(k 7 12 0xad20e2a5ee8d15a9722a7e9ca41eba4a8d31e4b234d627d0b14b8eb1524bbdd1aa708890790964fa22a83a349745b14598f716252a9d063f50f06d5393701468808fd406829296c56a028b4bb34838c52ccf26984450146bdc8daba237412c49b93c1cfa15a4ab4d322c419a712d8cd8d90d75a354ebd))
(k 6 8 0x10714e45c4c5e99b2b0f24e488aa5d70f25641dd6d31212c60e8689894b2b8090d44df2b520e41c66c94335064ba9e320fa53c4462a0286c9c7ea027cc6da6163072330d24241dee66c0489be56b3b))
(k 7 9 0xc186be462996314c23e94f110fd435018e91b7c90d0f983a1aa796a843e90720e613297a44425e227da087d0fa970cb4bc064a060c463652cbd0ba52b360e8353c64494a732e2212ceb32e1a3acfd22244672f91f3018d8fd29462be626d3))))))
(br 123
(br 145
(br 94
(br 98
(k 5 7 0x1231d122eb37c14899218289f226c388a347e88ed45218288b2545ca3622ab)
(k 7 12 0xf95a87991f8e9c60a9b11a2ac4fa3525889fa1f49f244545f224693452a2a1bae0a950f914e0611c54e930e29f9ec451aad029eaa8d24aab888446aa8b29dfa1225491b5f111aabf45387192d0e0ab911d4d8a714ec308b265365398647172538cd2558629d36590731caae98e768984dc864e669f51a1f48b0b20ac713ea6d6a2d4b92555701))
(br 114
(k 7 10 0x3cd1a929f446933011494952e46a54909fa8e9364044dbf4de474fd55a84a48a992943234fd44c55c9e02c320e10f4bad686938284b54dc1d138e8ab15a9b15727808a916b438287d1566513e55ccdfab9)
(br 124
(k 7 11 0x10110138883548917ea54237019395513e48cf55241d390752dd55317ea8423602514fd0f39e87d426aa80a352a031bce2683cf4fd50b041d58620e285fb31046c46bf454241370946ced3e272c32b24ac6184a7e0a2548d084a62fdaba0c1a4a17e8a14ece4898fd84cad5613111b4145c4d0503ba75565053146c25e6c5)
(br 144
(k 7 12 0xf540487a021e4fe43d01468f554a54898a98292704f45a3602a120229a97236127ab0484a0220e79c25014b90911a4b846c150979a2c84905ae95d508aea2d094696a1d68d4ba7e861ea82a2c469e6a75489b2ae4eb921245a9a2560a1524ac15862135d25ca122284a544ae0a88aa55612eab1571111a4b86125d57092125644ec7509aac153ec5)
(k 7 11 0x43c5090f61bf49289530dfa2b4234e2c5848ab286029f105404fd508808ae9c60a84d0c8ea12fd5c82e682f54145251a1ad2e235570962884b344059a712028d2120f3849bd824059afd282828609e66f84b152a1571318afd19a58c15532b)))))
(br 85
(br 124
(k 7 11 0x32ce30d0b54d86d2d4a5226436568d65c0488a1a1c4a93f6261fa533ce3e9383f6831343492a1b116592724c48c457a9513589a1a294869137e9bd9609d89a1b3523efd1e72761a849a88d27d2b8485e8714ea7c5ed5445a36223cca5272b58a1799bc1851a4e9fb0908d4f8fd3ac4682256711535acf38fa5e959be0ac5)
(br 96
(k 5 7 0x51d3511b2f28e97c3c4c91a4be025c91d50b948681c61a80ad51ebd)
(br 117
(k 6 9 0x4148fc450d20a86a845ae1e23f111530fa8913415cab90e99790513ea2a1e48c452a1d30f41489a4a8fc4572bd11d87a124749790f929412f66f2182a1ac5)
(k 7 12 0x97c3486a4c2a642728cb16a8f86d1c2a5962a58b3515232e1a72c4423e93c35865c8adc458a334445d2b92224852b87b16d62023ac344452a54b151e25487a568fae5e643d2b13584a4286a2295121828911d61a1d622a92221de1e28e771be56e565a5c21ec5888fd202cd3141ea7797a26a99591123a3a62280b2dcaa5))))
(br 130
(br 124
(k 6 8 0x4fc344d9f479861468f337a544851b011424048fa548fa85e6cb21a8f895285521431f7eb0c9d9060de836191b28e24a7faccec99a7651e57094f86185093b59a0c7c40c95e6c5)
(br 117
(k 7 10 0xe52f4a4a1a4dd2f90b144a8bd394a95ca4c4bce2234999bd2a4bc9ed7c50aa4486b226e8e88d0d729f1ea23488d0d2a25290a228d0e288d0e1a50ca18df0d50890a54f52421c6230d2855247437a44acc34ac92f37c858ac3)
(k 7 13 0x2e50119630e670d051e86b9499e72b0b98f92547e1a10179b2c3cc9fa1ae49db164207d5ca4c6691f5cbce574d172187114758a122952e501a4880b0c11a4ba54a16183aa4cf327c975cd0c5caa4475864fb164251c8ecbc5450220e22498bd2d4c54fceca1a3654d9644676c386847d2123aa179b2c5484bc86867eae5cb07)))
(br 135
(br 121
(k 5 7 0x2133504bb2e86131a1a2ccb74c848e9070fd5ccc516294970fd46cc596e5)
(br 97
(k 7 11 0x3143d425d2b11a191d4458a1d71154c847584a9d747838255174765848942c58e85f41c18e96c197c3450dd6222eb4a8a5bac4aa02a5106a909545a5d96e508b658496229529ac540435a854a32c41942a91429f038a34a96292f50a2e6228425ca1254c74b6087121aa721a5497ac51ea848bd88a55d735)
(k 7 10 0x11b3ac28654c84e55ca2c9a94a286549cab926a988a18eb1516252b97585c98b094749598aa50c58ec1c5cbaea69f11b3b8c1359d62f48394a75b1516304eb0b9958cd538b945a3423ae5436967599ab5498c5242b9284b518aa51170707f234a95cbad3f2f)))
(br 90
(k 7 10 0x2f41731d8391d89b94608c19484a4fac19d83eb065f0d2621374b1f61a1f60256be47c91b26b1d80921336123349aa8e41e76262808e29b97d2e1a9f097869f24c501435ca203210de408c19ac3493be542c308b8382e6569f8489f182bd80849e3b07728ad2849294b9ac05f2f3)
(br 80
(k 7 10 0x4848eb949a9fa628fd65be44851d83a7c23b0790935809272033d203357cb0c0cb97c1dca25ceb8690d7c899c348e8cd97a77074f832d4afd3e4475ca7cc1de648441d2e75c34989278383197449e8e7586be5872d)
(k 6 9 0xcb3147cc1c629970d1f286c2439572931074457212240cad0720e9dc458a9f21223ef914a254e940c2596f321a2347107586aa5961f3091d31122294a770d4a832ee220c9f9dc458ac3)))))))
(br 131
(br 121
(br 114
(br 140
(k 7 10 0x266b914a1f57220440aa57a204a525582830956589ea0495116859767d5c84ad05829712a255961f4829d2a75e8a0a55828d14e23a87a087d2831d5c86f11d4094aa723b4165a848e8cb93824e964f42465c9e421bca3c84c127a81286264ce0a1c5d2b5)
(k 7 11 0x90ab48fa42953a4234de22d4a4fc9f22d96a109b9086f93809ebb90ab490a551a49d1d0cb93c854323092aa57260847543432348aaa51603ecc51a5d13d90a55970f10989962102498b945d0c4ba6ca2a3a2e525a5c2c49a164d88165c9e422162169393c85d2b507d6591544ca4c754247c505532d474bb7491f474a923aa0a434342d7305))
(br 124
(k 7 10 0x151137272421672792d2c32cb556830e4f1f21693acd2a14961a630b1872750cb44042ee7aada888d0a0a2e27096286296c62a62968279f4c5226bd9ea6c46aee4f230fa42d2a4860225b0b509234958b05)
(br 144
(br 140
(k 7 11 0x4245392ab304acb6128b16b51d2e8a85d5495785b0ca0a8a22c93a126314384a636ba68b326c8b9eae4276128fa6249c46cc542cb084a052e42425613472132346aec9884d9bc3ca4c818a84fa4683195522465aa6e4e25491a3576bd)
(br 130
(k 7 11 0x17b450cb5563a266cb0992d4ff4966a842167d66c9451596235762848d6685e84091aa166a2c1f4b566a6c46aee8619b2f4fe170124a24caca3a0e2b5a2a2c4ba465396a9b15246aee8623b4949616b9)
(k 7 12 0x952b41bc816697611d44d16cd50ba465884d1d369384dba65a4251d08ec04b9408a6ae5274306f1729359c9c498a2c04a2ba51624c2668a6f59c2e96b5046cc54e204935c9252eccb9385cd0c5c97665c9e124bd471734117309046ae68654a2c4a9324090949cf2bb74c3c49d2a49c8d5692726c8d5c84f10246b341e4cd4588d5dd0c17b339ec9e0323)))
(br 94
(k 6 8 0x18a9889b42d6b15049937275ac049986f93837c4e2a22715a4c64a09198a9199992d08d1bd8b414067e10258ba485a54919458cccc8086f5cc569305)
(k 7 10 0x1d22054244ce93361f150c3508c37498a11729505722e4c592c144a9d2509414241bd9b0122ae95a8988b98e90992d2c424f2bb878e925494a82b915140c950182893c2456840c252b2d1524ac648ca5a50d0b4662aa1127297153c9d20fea11c4404fe93a059ab505aced02335421d2a92548599aa196c1692b3)))))
(br 124
(br 105
(k 6 10 0x62966950955ea440fabd4d9964ab942cd3226c93a557b010b3a5896a4450b9596296b35da1c4d92a49cfa131a3925729f5015a98a9315590887988c512a3eaf64a24c39642cb4c87d127012856b0b)
(br 130
(k 6 9 0x2167d13e488c2954044c8de39485a850e12ea1142a94fb2c1fb3b11a4ba469f4aaec8692a4355550850a450185837a46a17eb0c3792311a505433b4f93b0c29f30d76c5)
(br 90
(k 6 10 0x1012b44f830501b6d2d269b20205ec965e91c04ad499872724a80856cb456a032797a262aaa12b45ec06430b)
(br 80
(k 6 8 0x1271fa8721a96c2c27c4fc8dfa26616cb09190e8b569211fa90c8d3ec52422769ec064e31490c2d27226fd919231239ebf4244de43a430b49e5ac3)
(k 7 11 0x20286a5430952cb12abb1165384dc9cfa568f242c80c9d2abd12622d5a0bd26ccbaec84954f976c50ad255964989f0a99292784a1e764ec436769561860c942452ac385862d146f21a49e025698a790998095a62c842cd2918a859fa939d586378c54fa564697)))))
(br 114
(br 133
(k 6 9 0x475232025e90ed323a2e6430520a3f5159b90d2f65a8b23a918aac85a632e0a9912e09390af50169c94929058c9217485ca8b218090d4951924282c0490ba4deb5)
(br 145
(k 6 8 0x10f34c465162d5674b17a318b559c9c8793190a129f20a8c8279669b11a4cb2da60d6bd1322f6a5d557a9b939bc5c9664588b2f42860acb13246aed3e12a9717a9b1054bb2cdefd)
(br 151
(k 7 10 0x173193f4758e92b516255824043e94f1927d764648ca1d968d0b6759190defd4593d3ac45bf5824851d49c4394e2753da0c6596a12861734b8c88d1d60fab9a5c6416e760d701a5c9d26b50a165865bacc624acba984a94a4caeceb5983e96a494b50c67d5cbad26d3)
(k 7 10 0x8caf45096a52ce98cc7426d724cd9622a8cccdd7051765e89b3f474c663a2969b172eb2667eb2c2551abb829191a6bd1fa8c96a69c742e5d61fab996c1527470978c96a4760a24e7ea845292e24ea7508a7101a5a0c9788c6447d5247dfa2e45da827d266a5a9e3305438e925ca12d412b4b3a633110b98c91d22244683193e9325ac153f3b))))
(br 134
(br 116
(k 6 13 0x69aec4248894e84a0e322ee0b3b12982a5a8496a8c91d1d729a990f334b5978aea6509106b59da7c21f4f24eb55ea4c5ac2c2365297a762a4445069528e49e3aa18c85dcb53346e0ac3)
(br 117
(k 7 11 0x46465c148796a0831bd36958285492962c3cb512562c15274709f24d1196853c445aa7c938c848c94a8d1c811771118a930fe4a8b58ca7e0b3b02458a97a3a220c52a52b4718b1d879118c843276931531127e6f82b0c92a624fd4749451eb28a9474bb0cb5968c38c9252d5a627ec325a92a445767f1d51e0b0b)
(k 7 10 0x9f30c87a4c30d2e33466b0e32186bb32e1f4709f2ee32879a72f1a70b09929c58c25262134717a65c3c2549987b34de2852f0fa1c6b24a54d5661248a544a93250b358620c488a16684b976712c44ba461295186668b184b2d3f23)))
(br 144
(br 116
(k 7 11 0x1292a45aa32bd12e8c96ab321e3163a116bd888bd1767599a3168b2918b1da3a7c22ceb5088ea2ceb2ee1e09959aeda6296475162e5d70f34c5ead52609b9899a116b975a3475837a2d9aa10b945a964dad53f2f23a314a925ea3a3aa19692f5a8eb2ee32c31265e8b56989fb0e330b)
(br 128
(br 133
(k 5 7 0x990c2bd132a68b55ec8c5359a3357b1916652c5acfd7ad304e942cd978bd2d45ab367f05)
(k 7 13 0x49a6cd324ec323252ccd4d869a86b94986f0df3350d8705046b0e1e2e4c3334bb828c3136a5a4d6a43c5d8469bc8166c16a224b0f938cb30d278ccbc4f82cda6136b3939bcc306197679a1a4e69c753214461a85190c34a86f26cbb22c9f18d9a8d0ded3a688d2865cd3c235865653ecd28669c760a334bb136b54644cd31a5926d314b26d261ac598bd99eaa9b37c9d7b23))
(k 7 12 0x284569434321e4760ac5464658992a566d318a698b892ac5828c518b054641d4ad5e952d397a4c88a5e0952e57b114542e622a98785ea552508b1f686b98282e62b2f8ca7c508a14690554850c7423440a862b0f23a2eeb24991d37c158a1965d8cb4f92a8d13e5dc1632c311569a3224ab928e834760b0b)))
(br 94
(br 128
(k 6 8 0x9392797a16b534c13e9b1be362333b8ac145d99a34e662d4599be4f231262330516a0e31982a7e7624e8aa4c8ca0a6f12749ad65e415192d6173f)
(k 7 12 0xd3252928b908797c95a711166574fa0de7d2ccbb44448977494a8d342ca1a7d72126454de9109fa45274162c142ee0a244b111d4092269d24879a7315c8488489be830534d8a48c9f5041c53e978cd91a2c9da5e91a9c3c8cd4191a3352ac38cbf44f8eb476225a841b0c476d69f24e22e1f538c89330d0b0ebaea971d1270f276879d628f414469654a7c61aee0ae9))
(br 89
(br 164
(k 7 10 0xd30d38ea1715037ae53e0c35a9c48a92ea18e8b95dc1434d7242c22cde4bb0d422e49713261a853e34d76fd12d34e522ee0a1030521626f0b61a84d38eba42d67649cb54658624e5ac665e3342d677151871b8284156b1b0e95ac9e1634c34e7a1a71d828952059b1b19b090ea4bc954cc9e4701)
(k 7 9 0x1fa1331d7488ead6026f12e21697c056a1c4a0ae43ec060a93050bf450c141bd42e98e91b3ae1ec32024059a0fe8ca05d212a2859afd0fee99484d9d6a10e94d9d6b59785c9330122a4b9c43e8fea112e3acde951325a8cd46ceb37a060a9f))
(k 5 8 0x23261a16e90cd4f91943ccd61a5e14241cb616fd12661874ae4c52853f05))))))))
(br 135
(br 121
(br 114
(k 7 12 0x2cc3b92e59ae4c130c9188d98898a3460c669648ca5398b354860a9c54ba428632878a88ec645c9525892a8cc942c5722c583314ba2c484e98fa322cc4a9355ca5e4b0b0974a9135089395450bf44baa572ab24298915295422e60a0974e94b1909acc5214693ead09f4bae4ba505214652729484a5d2a4c437c542ac54a7cba234de2168cc752740a5c2862a29c9d4f632464a18ea95d2cb)
(br 144
(br 147
(k 6 9 0xc329c8d48c5c91e469431524a496162e55665a5c3e94e5697274af432dd23d64660a544a97218637a5e4a0f25ac96162649515a4a9254ca5d76b3)
(br 83
(k 6 10 0x464c2b309aa46469b66259aa48c9524551a454a5a8e46cc57a07d8ca5c4c6331560a2c2628d25d522c47a854976628d45b2c0f54acd5194b9093d443cc51abb)
(br 75
(k 7 12 0x2124f9094aaec424c34aaaccb0ca7493d4c62aab8f5a3a2c2ed094a8254caf52631538cd432c5ca2e62116cb2e4957aa341d2cd928e9988669d32530deaa9059c2515929159891d4245ccc5d30b1417a89d4b61319)
(k 7 12 0x4790b4a9533f0a9918b1989828b19a30d5211ab9255568589527d96216cd304bd09930cdaa9216b3a399c7a8e92c6624f4e94642ee4659982f5a088aa62e901868654c8d3165bd5324c4b3928b91727312abb26259b36127717233444d42c313e27cdab98a9156085d95a5c9e4858b945a856687))))
(br 154
(k 7 12 0x7ecc44c5ea31498ae62a8714a2e5317e8629728717250a9e2b131318a9317ab3421ce21b45d9569717621d57155c8102f5a0a127765845509629c43362aa11093d4f22859acb16a84ae6ae9f046ae42e682c54644195a4c91b318aaf42054224f2513e49ae4f224a5cc2c53a4a1b5728b0b93caed0e1c45aae52566acc19b419e88b5c8c113e5ca844b88159983190bb4fd05ea2cd413061295)
(k 7 10 0x3f4c542c294992e5253c942771165d9fa47d3185a5c23c83132315866d2ccce2831305d8a9fb311ea99157253b92523e968e992bd42ad9a156a0c95d3314baa445a0a4c5fa17262aad0b338a0ae4e922a7ecc462c94ee475253a4938459be8224b053a51940accc127a49e4a8cc56a6bd))))
(br 122
(br 134
(k 7 10 0x65a7c304cb4caac25ca750b0c2cea612abb32c931d6aba38711664ba85870511a30c46cc4da30c4ca9c53a856610ec32ad832f0d628499668a75894f286a798634d4f0518a61aac618772b697a185d9975d93a664212acd32cc115a489624a9d458d3446a64484b14aaae1323)
(br 144
(br 145
(k 6 9 0x27c8b0bb4f9dc970df2707718297a189755c50a9e6a2eccb9389f2eda69914f6289ccad4f698770c34aa5e87050c5458cd2a4ce0de9593895152c54b8286865498a8b12a4693b09264eeab)
(k 7 10 0xc52cc439323ac2e4f2bba9a7c4c8c545aac4c8599d74129d42c31534f89f254a961947598a927c62952c312655d1dd70518630d5226a8d6684eaac66a342ad524c8c329d1a6d989252649394e932b68714ec3599276087d10e9c93531443b4eba6124a61aa5d72f))
(br 154
(br 79
(k 6 10 0xb91434b9773d196b1156196ab256ce162ab0c65593295abc8c559d614246d34992acce2cceb439319b8eb2ad250cd65a64ef2f)
(k 7 10 0x1bcc318225cc18589729e466311a3054299077918b14baac9294e4c84a9628b12a5899a99858529d72f4383190e832628d28586544a12c49283ba65973155aa4206124c8952642559b0b0a7409332f3784c9e52614e2052e630f299618c30ca53c508f357ac99b0b2364961675cbd0eb3))
(br 149
(br 145
(k 6 11 0x4953112b392a44c5324c6121721e4b114d969f1a695a082cd43acc9455933394c6ae770b97e98a3f4c559931504da30502549391821c48d80d65414aa5c3f4d34a952a7)
(k 7 11 0xeeeb2ac6296612e8d4a952c31562cca911a81619390458c2a19ca7c52aa66e3349c9bd2519a9914aab3b87d0e681234931bd4f2f09924e7266927529276086f294336ca828c3a6a045ca5a9cd652e4c497162a5548a50ee8149c4988124c6faca5d670b))
(k 6 7 0x3a461c148d8ee34d4f2f0fd458cd1a7398d977230993b9573a52f0b1164998613166b0e16334952864618692d44a5ce60aa9)))))
(br 126
(br 97
(br 134
(k 5 8 0x8712e60a5450b3432e262ad2729c84ab2974a89925494a859b231226292a29d1a2cd432f)
(k 7 11 0x44c59c64548bd142a9338cb53882aa49ca529ea32954bcfc8898230523a085994a66cf459cc5422544a9429f216b380cd4166a19c8b32f62a25f31548b3166a1668549430520220542cd0ea48d11829294151184a552e44d0517acd1424b882d54de955382a4bd2559b1193cac6592f44e321ac85a1e0229ca9157272324a5239ea5d2ae5))
(br 133
(k 6 11 0x1114a50510eb32522e60ae504ba2a54a56b94069e2c6628b2029912e4d59a4144994a4d52acd5984bae5cb09)
(br 85
(k 7 10 0x17291394bd0c52e64e66a5450862c9ccd4ad045e8bd4362a2946290e58cc5522632b2025c8b998cd498c357618b1d4ba2c3361a508cd4aa64335726285289f32d2e18a9791cad2a12ab972858b342eccd4ac8e1b09)
(br 145
(k 7 10 0x394b3264335274a96709082ae52e8b10917b31958cd86a9c29e260ea82a5e124ac95cbd1b598b912acb728a73144a99b0117253cc57a12f2b22cbb19b1b1624a99a4bb2e1a6f0cd8085d9f44ba2c6692b82c257225cbb11b2ee9ecd10d5dc252a1628299a7d4248299a5320a669fc5059a0e29784a55969f)
(k 7 10 0x59a2c2a4b3989164c57735116e50da608a159c34548732a45ca5d162cc729f459a641bd8a5ca2c4d50d8d846c4ccd95a9e5e931725d8a58d886ac495414a08facd65814d2eb9038c1482ae61219c2e6129766cac389056288d0910a67184a5d2a0d62e89129a5d72bba98c5285190599e52a5c92b50b342ecfa4688b50cc65e9f)))))
(br 128
(br 133
(k 7 11 0x2e49392ec312e5592512ec3a6b34534da4252e25d86608a7cfca1a5d9a15a36ae4c105c95b09aba5d172110e26a90c955d9392b5344a8f243cd61255c25c4c9e53b3524e4152f2b61830d2e2d5272b12e5096b2166acc9f89fd1c30a1e6216b21938b3668c12cc959aaf44d52e21c9516ab31434aa5d861cc4a97259d2c4a9d229b5790a5e122cc554b559c94142b343cd64ee5)
(br 145
(br 147
(k 5 9 0x2acc12ed2b0d196e512abd17613250c34bd17a95559dc3a9325e8750ee9935976b3)
(k 7 14 0x2127712aa70798494e12e8689790b0c116c327cab4bd3d3116a2b3253cc24e3431965c83e830d2e3bd6509a1c850d3c8af855a5e8650e434f44c4869a86c252a14f2114353af59a8d0cb4c97a2e4a5558ab2f49998a12212559e4318b955a552e21245976955389f30c791862361295abcd47289527c4c92ab33384c8cb37c4c4c92b093b9052554ed3))
(br 151
(k 7 11 0xa5d0c8aa3452d66608a78acd45062a396324fc434bdacc566b1324229e86484e52f430dca86a1d1a03faacee6b115469562843b93e1cd168da584354e47a3576879acc429e5614f2b434a685aaceb298c86864acbd29b218cb342f62a608558ab9aaf42d4818a8bb60c3455996e5318bb0a55aaacee0b59089d1e4b59aa1b4b2ed6727)
(k 6 8 0x873944aa6a305155e8e9255caab059a74959a895728b3254cd5eb0c2428d34e8e234486871507facacd8705))))
(br 130
(br 117
(br 134
(k 6 9 0x1252869516a1525aa3cc592aac29d261532112a912964b95271152a1acb0c2ec92aa4ee50cc54b8952a44aa4c6f53c8c197294851a14eb1549251bd8b47)
(br 98
(k 6 9 0x24c61aa458509505261c52361cac30c53a58673786f0de919c89bb0c498de1dc5d9bea725a8855d1cb5a8e6f24e82bd1861f49314345a12ab054c54bdb5b0e6e2f44b9bc932045ed1e4b21)
(k 7 11 0x17b4f29c48891d44e288b0c908b51c56612e7142cd34a8b3121859a67d0b3a59c57a54511083211665e9c5532512b484a961a849587d25ecb72855d0c30a34a942d7ae91a612a5eb4ca9498234713b92f432a53e34c4b9093bd0d5617a4b5cb3749616b9)))
(k 6 10 0x12b256c52eccb4f8a9152c555884cac32e3ae585a5c54842cfab972c5423a84d0d1b4f8a19791d42616b3))
(k 7 12 0x9f23a18a799a89a9e616b30e28c8952b4e92e61646b9461a8e21ca751e3a196629dca791c3418b238688cc343161aab234da42cab12a8d72846a5469b2c2ac9369ae4618955593543b16ba6112a30c559871112a434f32310d2558627cab5ccd4e226a2ae42b946a322e52112a50d72e5859230879aacd0d0ad458935992b2162a5c918ee2345d434888ba86aac55c8d2a598445354a9734332d3ebb))))))
(br 147
(br 121
(br 90
(k 7 11 0xe907d60a7e2567d137233054e2ac4acb616e9655c551f011252329748c91c4cb111a3e8fe52a9ae984b94748e94864a494b904f92a332128c5c83fa064acd0f238ba612264259267519a7f030a4d9a2969313723909f44c85cc749d172cd2ba909f5267906f518aaa16972968f66a0602b315a1f64a23c5062a929f4a11463cace02f9)
(br 140
(k 6 10 0xc1728bd12b60a54de3942557a6f99850acc4bb952b538bd2272b14a25582e561bf491a5628ea0a4695037a548761a8566186a0c543ec8cab5ec046084bd364224695598b3102a510255ae5cb09)
(br 145
(k 7 10 0x13d4c42ccc5285f3150e53e5360de775d8e5485960c17ca6ccb508f91fa951429955c4c1f4a12edf2334952ad7a19a4ad0466a8567010a6d0d55468f54c48992ac57c82ad73317282059a5b19a4aaed6709)
(k 7 10 0x17b31304f5126284de28642f907750973151314557a7cc042758a7295531495a5c62be52b09029259a862ac3858a718a2a4b350b0dfa42c7a92aab14e42d4b4c53d61a85f231432d1e74a5c61a62f92ce132d))))
(br 124
(br 90
(k 7 10 0x11330c5e93760c2c30e2617a754ae17310ea21653a04b30d1314361644d86a12b41e5261f5862af0d047d656725125a5a8c9295791c842cc8f1f61a4957b2f85837c2c1f57a9330c4be1a57d2f47aae2701)
(br 105
(k 6 8 0x59a64295664aa1c4352aab166868992cc8f8090b40437c352a1272307992c2cfabd216929258994128672212a0a4c9088f89aae562368712a46aad76c5)
(k 7 10 0x10d07d80a6c5386f1e55a435014aaf48695a53aecae95a5db144a8f50b323d2b250a4a3d2ac3859211869591a5c8d94f858991018d9be461bd8a4aca5a5713043d64ce4064652e5b0b1011bc774a94143c6d86a111a5e8a5424c3203414794148c4b61a37af48691ec34a889d053308f958919d67227602c350891a841427589d044a94224c973c91aa0cac4a88d2562691aed8aab)))
(br 128
(br 133
(k 7 12 0x2f452a6a7296626ab361a840a1aea54cb2ccbd4c82ad96e52ce122545092a5e9dc50acd872313f48dca15ae55c87d2657a2f50926566d30d39fa46334e94b982304abc8c608aec8e73130ef2f0994b94ae97293f133230fac129613d828f5e95749434d1eabc844c90237a8c4b8791023c9ac7d49b34528319e5262968f1e532e9242989592b30d4d64a91cbd66b5)
(k 7 13 0x30c335665e8cd61ad459b4c6186f12ac355c443057a72966498bd394b3618e5236bd2cc3b90d59b0d6a16ae513fa096abd55cbc4c9562845aa64608c13784bb34c13195661a543a81accb89b0d32234a1196992555677868b5196c3126318ee990cb4d9424a8aea54eeab728a70cd8d9bc46c9e4ab0c37b4c49936b52ad7a26466a4c5092a86b0d6723))
(br 126
(k 7 10 0x3949317672cbc3954a25582c30cb8684d9970d488bd43576255cb231962562557665c65862121230d61a545cac486b3616972369da4648c91a661609160c3485a3ab325e8ec64408ea59894a461b2361a845e92aa08e5434954c85dc8c9191195a545cb961243486b2c21d52c52844452e5287791a5586ab)
(k 6 9 0x2272f10986aac2aca1055642ab4caa6262366f1761827784aae1b230e969a5a1d248d9a9954866a661a2132d284439024cb4d670b)))))
(br 121
(br 130
(br 75
(k 6 10 0x26459ad465976558f94fe8e27c38accf90c37497292aa6b25d172137334fc90c94fa4c846a16b94656a81115b18f99985ac2c9b9f9bc5aa4a3e66723)
(k 7 10 0x2b240c54315eaf91faa8a33232c6a091b7c9661865d19a5d9be7e26cbb19a990a12eb0eae55e46771425c9ca2ed6627b133d45494246c9dc543891550ccd8b597ca1c5598a254c55d8ab668cd5a85db96462a49532cc50994aaedf22049921c5d89b669bd6747))
(k 7 12 0xc555c54454f91dc598cb42df21f30b2aceea16196a0f50b37a9f2a16196b0ba38729f22847c92b0eef94fdea956196b0b4bcb4142997e81de275719a978ac8c3954a609664852e5a88725c2865e4389712ec14ab0dfb19))
(br 124
(br 85
(k 7 10 0xbd2ec4888f32ce30d132618a526d82f50c24ccfd44d09658711970b3f43b90ea96182950930a34434c343aa41c58684bf5769506f1154fa65961fa7726a8761a843c9094a88d1e52e4ac9f276870711852a509bca894323829572ed390df0544452c541851a4ec26821fa29612cb13a4a86130d433918684a7e6ec5)
(br 97
(k 7 10 0x314434fd948ea95152274e24343b9cb0b4acb42461a244fa2a5ea13e9d6292305d8d90e832968d9966f090b14c2488911969f246e538a5d2b0504bc2cfab513d44d964accb3acc53f4a613d48974c526e828752465b0b02ea460afdb883aaa486b1490839d6447bd65b0b07d12e9182bf52a21a2ce5b0b3f582a1)
(br 67
(k 6 10 0xcb1970b1fa8598a455334b54165a842ee5e858658658969f62846a55773b42eb246d0b2ec50542cb2360e29584b168f05)
(k 7 10 0x135315d67725c7597a2341e4e2992b576671d65dcbc829fa245159b90525282a552ecb1964ca12304cb4b8995084ca844864a12b2184b144c8fabd8281bd82868bd989f4338cb2b8dea10c6ad5ac2c4dd9632e5e1c461445094a818a38a5646cb4b9372548689bcee2acb5087d254bb12a56542cb0c225cfa46d337a81bd2a12d1b469c612c58296a9f))))
(br 126
(br 97
(k 7 11 0x13f4c4c116627e95434b39c952a121a8ea169708344c859562ad76953b8508a165b34ab872c2d0d32cea5451124556954bc8c4a846cbc20d42cd22291982953b8869cac12cd0e2af294444f9ca5dcf41c5114a91154b352f19091629234a9232cd422cd0e0a191a2295222a92cc549114ab952f05)
(br 132
(k 7 11 0x34d052ac334ae4b8cd0e248962975587327e9737c8c968a525e32828cb19ab919a4ba56469f10534e161bc9da5cd34f840ae427d72cd040a5e569591acc3351319a27d2e34c8d5d833aeccd55a544bb2e470d1054b82060a41562975c90509569a7c588d34fc8d76e5)
(k 7 10 0x65a5c25e331112f0526a4a8875eaac609672f0bd339565d90d4b90d20ae565c8c959764344aa0ae565865a5c599ca8295e1623282b950e25e25e2319222d319a3353612ad32357665c8c446561972372c153e7d0e5509a62860a434b319aa121a286529ca564699)))
(br 122
(k 7 11 0x61a46a91a627ccd4ad562545991934d2b2b91c246185da374704baed1b4fb0e7e2132b918871724c869cad0250a7c4c95250b0d670528e4e52e294c120a8c8c196a5e120839fa56c354895972a134c9292a5ca5d670b0b325ceb4f899858eb30556304464a175982870eb50a33471298ca0a12a8f85a5d864b533106899594a54d4ac26470d)
(br 130
(k 6 10 0x1dc7293f3721c728de4395646d094fd1c30e5a84a1a2570942cc37294713e37909a3aac2e5cb0b152858a9396d6394dec39fa5c2452b445566181f4911c48195d65114f93b1969da229f30dcb15)
(k 7 9 0x21a72c645a865a5e3251da69f16a12aa58cb0ca3a228e8952e53e18b4786aac475566996a4b8b5598d31025892eb572c2c5c9968996219caea5aa6a5d2a19c18440a352a58a5c62838b14c14a9de1a34c8d25ca888d88a545cac5cb23)))))))))))))
(br 83
(br 119
(br 100
(br 102
(br 128
(k 6 10 0x11648cf64390d4b123318da43c9ec8e427d06d8ea2e8f27e22ca4ab31b0f73f91c344d9163fcc61ee8da4c1f6361b47d7ba7e7646c8da2e2eb51279d91606f1ed12439cc43a2e36b3)
(k 7 11 0x3de4713058cc4f68bc3c1ee4e4ec7f8b19d9373f2469da2f2d4b8949ce919ee1e29624cb73b2767b7b873cbc9fbfc99c5c0f7299f87b99c8d1611221d672f0e64fd3145b9c1ce764cc8c2ce7226239b9d23a4c5e370d))
(br 122
(br 123
(k 6 9 0x6086d55c5c49d571d24650501157318bc3c55a2e1ee4660c4c3d89758824ea59b66291122975585b2aca4c5d830d)
(br 88
(k 5 7 0x11312991c348b91d7fa5d2708b86c6c549170f6f34b898bccaec75170f)
(br 137
(k 5 8 0x938dad30e248d3955a2c3daa412a1ecab36a3c1c52aa196821ce74912f439fe55ce61ac1)
(k 7 12 0x8d9cc4fb4c46d4b79a2c1fe4eab08ba2e660f996ced4b1569ea962acff4365a7f29639b044ec54cbe1ad3938a591660c042a5662aab5cbd830d8d88dc5c55a36608a945bce1e871fe22c6096655c9e2e0b392891a96b39ec06362643daac9a88dace7b1727a928b330632f38787b3e455a5c810a79f566a124e912361be5a45d3553493a1e324bcff9cb061a95))))
(br 127
(k 7 10 0x21b2d136434d23ec848c96226e4218c952c5173f202254b1868f947501246afa964a9175890f0d45ccc16d0e254b14b8aa9650d25441e1a58a5d364ac4ba473b14b4b22280a1a4650d60a5460a76a5a1ce727)
(br 137
(k 7 11 0x4c479a2e45e421ce3b070ab8ebdc10e9b698c106d2969aa75563ecc44d53d52d4a4f4faad7bc444e9313ea6a12a304fa9d929255555a11e952b421c7b3cd827d9ebe44bcfa4383e9b5625587ca1d520a3312c4559629b5a89f9b47c94b49d124a5271173936aad2234c8b1ec57c16e96f714955636d39d89ca4ed397a1c449361066524e712529ca4e6d48aad830d)
(br 142
(k 6 9 0x2ac56c8493a3649c939671b8082d9a727838ad14248aae1e871a64b84ba6c525a634d1b3ea461ab11079884bd573127aad8889a89749d56a58087b2ac8b0fa0db392ab2755a461af7)
(br 147
(k 7 11 0x13d49436aad0716255a4b1107bc5cc64ed0e2465b24d62194950d33dd126d55c348392d4949d9664ad1b69895262f74f557177c855cbc9dc1caa8ab98bde222ac1f236c6cab3fa1c2ad2e9522e498f655bde02a51f24c44e89dc94fa98c1e2210743a744864a4bcf348cb5aa9f425e79a369d43cc60248c3498255a544b87b204911f646b10c19795654a1e1a9b)
(k 7 10 0x1111630d10e4347d25d630710e0fb0d58c6c8d93320239c6c278e70f439622468bc0452c9755c45ee25c92a364cd1b3de2ef914b12a9e9ce3627b1b0e7177bc041fc738d86324cab27a6125c9e88925d5a737bc4676a5)))))))
(br 92
(br 80
(br 126
(k 7 12 0xff44d4d3188eb3513466760e63d9171328de63dc9ac4d56391396985994b2f1cf358d93919b35878ff1a64bcec59cbc9d88728de7338c88728cf721e73b349d8f65992e5d1a64588b899eea58edc448cfa12f98a72e542ac41fe7625c8b318d325e9da6b1b0d397a2d0e43c7325c8ca2c4ce32a379a0491a2a10ed339d238d84f9e6a98c88749c5899a43d3e1f29)
(br 128
(k 6 11 0x4087bc5d23456ba25e877282788143d36427d0d321e8da2a8b4387b11707909ee8d0d346d0e0d37393c739a65d9091934ce75193b2acd3157237bc74535218ca1e1161fcc72116646cd)
(k 7 10 0x40cb445e5b19058a26f38792d7f8879a71324e872c49dbde0f1d10e08eb4d172f24266c5cf3838519ec5199a8b028ce59aeb7fc548e866a5c8b0baa38c88ca43170f68dc744863af3878234ce48cb410f9199cf648d1775b34214f652c7626f5)))
(br 89
(k 7 12 0x1f6428a8ab48c52c5cf37ac3c34e3a7990f888f31a71d72c1c6991d43dce48d2708ed0d0f0f55bf411b69a1e91d544b91755c644986d55ad50a2d4d325c871cea34088716a73a8ccd44851b9c43b4c458a33363612697974cd9dad4fb01)
(br 62
(k 7 10 0x2443cc9e24280c8d9a8b0a31ee2e7f8f710145b364628de6971e643e3a45c4bbce42146ff11651bce2a23663236f32768b9e763045c8d4b31c844996e02b521e518a3147019f87b28d820b8b34e63cd46fd8db9c318ba589010fd41e5e631197ea033b4989dbf501738a3202e70ba405ee5898e2e475174bd3b25e406765b22e454e597a2d0ed3)
(br 152
(br 70
(k 7 9 0x10f043a2e1ef312e13ccd458319565d07191b348748bf46988d9d627a462634c699170f438439b48b9576327c8bc3def11048e0e5929a6d7b90f29b236688b0dad343866c8d0f39cb89641fc8b83955369172acf34b9a64301)
(br 90
(k 3 3 0x4751510a3351301)
(k 7 12 0x1ee24c48b3436ac5fa24c31974cd80c8c58bfc52901394f71708cbf562f309749dfa49e0244c3fa1c38ac421d16f3878428db1106d88cbdeeab09728c6692d3050f0f14659ce6214892aa912d8cd28c8732c6dfa4848722ea380b9c968da8e92d43c4590a48c74978a58bb960e10a449742250e6d808e7112428899da4c7b872a24852462658aac2946d429224ec3692272cbc8e214a52ca1dfad3)))
(br 161
(br 128
(k 7 9 0x2446996a8119a90a3439d467b8b566a2422c7f1cec62448d2d88d909947f897a468ba58d39d9238d8d31a7275591c49e1e0f6a3738ab085608da87698499568520e8ea056a1ee2ad274ec9f2111669a1c91b351a59)
(k 7 10 0x16a69c1d0f16a698f387c8445a4225cb511d43b4e0e09166a5c51ad5ff150319e7234b9561471d1223363b1b73843c6d1510e58c75a64745591543ce61efd1a69096212e9327dee2369127cff15af710f0f238f72ac51a36e70a54995623b0743b4cb311))
(br 170
(k 7 10 0x3fd192323cc48aac8e86d48b4e2648cf387bd4409194b843a0421e32b13688ca0582fd097bdd4a3f4489b58210a36ac449956f79186d75c4448d5649c306332f48e96246cd3de762d4d34bcf319b238dc0448cc17e8f710a21dfa2ac8736b041bc8d2adef231a655bae22156739a71d43c3356a69c6c23aab93a7666c8e0259)
(k 6 8 0x2d475c44235e71511afd22a46cd37ed24878ff8a8e74550f7e8851d6d339c22d4a3d9d68d88cf443cd348d161fc8b558e73d845a048d30445a94469ee7b01)))))))
(br 96
(br 127
(k 7 10 0x4a9ee4e7327e5290e8b08786bac0fe93d2ceb438eb1d695c64f6a3142348fa3cca52327b4a88c9ed461e71943562971010e552a2cba21a8aa327d205461cb0d58ad44552208b8accc1f4bd99a8e02e7)
(br 122
(br 121
(k 6 9 0x46d2791a5b1704394b2d50c4c3e896a86261cc4195640d2d271414a92740a5dfb1907f25cf612c50c4c874592d4d46d16650c85570f)
(k 7 12 0x89a36d3113435a72f10d4d9d643c87a029510687ac69a24e75c3d3243c898f7272954861e2429ca4e953de02a111375886ac52e7ba0cf72314675901434529013dc8c52cb54225b2b07b91c052e2cc631d6484b1939ec41a1e1f172728b9474e6267b896c4c4b65e49e470d4888c9a7273de0226a9ea1490c9c599218688312e3d3dc8e1eab))
(br 117
(k 7 10 0x10728424e9186b4c3794a4356a10621dcb0d8c9110f643c361e10e8924a9e9f49ea4af91624889daa69143d0f0d69c5c285f2554910f70f86c8c4c6227c8aac8c25291a14d22641c4a194a14ab0f2222ab949489ca7b0f4b62e44d27888b191a461aab)
(br 137
(k 7 10 0x435273dc868fa3e656d307ea1a7d8787b90d87c8ca5509ec87896b950f50886c6d1727243486c45233b69a1c4566221ca5139879467d8c8116818c9f56a21e7b09ca2e1e87116a550bcc22e1e28422e7a7d79a22e7232263110f3394a0a4662fd4482e88b52922fd5090f26ca3a460dad388a461aab)
(br 82
(k 7 9 0x1a6f943c438e588891b4c5890ee77ecc4799ce45cfd69a549683ea1e2a49d2f11b43d0e7bcc5faa110e879ca1372724f0f798593947995727097285e6285cb3b7ec647395645855c9ce722e93c3d0e25d274a90f0e64d8ab1427b9d89d93c8def01)
(k 7 10 0x43c96a1080a1a638b92f11186ced0ed325a9ea0287a2a4944e8db01888f71c48ba5ea3a228786aac6988cc4448c05561bc20632f311940646b534cfa2032312f48aae1a11140636d34bc4065eab232f3055c05ee0d33ebf50d58c8e629b))))))
(br 94
(br 117
(k 6 10 0x262f91ef11434236224a5170499c59a58c8c21e628d86c3c5562248d151ef1744df22248d0aa7ba161aab1313ea2a12389cc5f22ac49bdca30893793e49b344290227c933eac61ab5)
(br 102
(k 7 10 0x21f313fc8788dcc5ce21e46906712c632fd23687852e630f919232cc591627d13671087c8cde545fe49a256a1ed0f04c91331399471b73c3416e3626dee237233fc51a363211b23878236b39ea628505b454fa8d1367104dc8cde3dc91c6d267fa256b01)
(k 7 10 0x8790d8db9c8887f2761e7baac878879318dc35ce3dc43531449fd56147191e70f22a08598c3636e71264c4712592339c3de8258a4cb6b53ec4c398e54052b51bfc7c91da49119e893a3afd3fe3224f015143de031daa83fd4719236e70f992a3280ad4fa10155c9c439624696a73c6c4556a405cea398828d07190f73faac44c98a3b1b51b9c7b94658ad61a9b)))
(br 102
(br 90
(k 7 10 0x39c14a8b73c5c4b5d6464a145bfc7f9ce22e2e1131b25a91ced264ec85091a2c8ba46eb589f42896622e919f5d6a14fc347f839a4e4dcbc4dc8c9594b45bfcc61ee48e36930678d9ee9f9d89f12b399ee1ce3645a962f01)
(k 7 11 0x11622e3a2b6ab0d1d64b88bbd50d45a84919421d7290eb8dc8d1786875c6c549ed177ac3ca3a764eceb21a8b9189fa76eb7f875833bad3e7b28c97a2e3adfe3fc86bae468b50883a1b2345c33bfd2f1921e8d8a525c459b63225d0f27e8b13545a0e91c6e1ae721e9192613e27e7649c9f47646fd22e48e3a46ceb4fc349391b9793b8b91b2373b0f72791c047583dca68e1ec39c6e463ad1b8bc3d42b3))
(k 6 10 0x1f3170b186b9c989f22c61a27ca212658c36764044842163a712c65f0d55a6c8a8a122ef744df2a522a1ef3b0e258aac2ad63230b59bcab7b9460a3379f563178688bbdc55c4df2eb))))))
(br 127
(br 93
(br 116
(br 140
(k 7 12 0x10a3cce29f2944352e9510e40a5a20e1a0812ac34288f620d033f0a240cb4daa929a98aa22d64e4c65a20c3e9b41a56a41c1e422147d0c69ba242149534c845aaf2042cf4d2b520c6fb594d43d2d7d9c41f4de41a067ebd)
(k 7 13 0x4b41333d86c8c5c92a39d325ac842a30591a2239e3a4465a25b13475ca4bc48a7b2312240cb61a17ae710a5ead6429b12a4364612d5ec45f643521096cbe3abd739130e30d10b215acd47290d3952e0638690a43512bd5ac9c87a0a1b42268abd9681c4812465b0d13343a5b1128241cb94c65b217390d045c1c851b53e3dc856aa9))
(br 134
(br 74
(k 7 10 0x608e2992047c9d649e0e8725a8492120f2d1233f13f83c24cae704fd9b2d464e218d029725a44521245521ec8098238a648ba1c3d8973386d6593f4ed4b8398e4e4441ee7e7114d3190f20f4b43b0427f0784a0632c912d3891948d2d5444ba47217a841ce29b0e230a1e125451921e918aec8e4e8cc84fa8d)
(br 102
(k 5 7 0x38ad4871ce6487d5aa7c3f471428545f6739c53227f010b538d4512bd)
(br 67
(k 7 10 0x14b20ebd20c2a46d151549ed2f46c3c44856e67514c8a8a25530526618e4e43c394c72797bec20e9f9d883cb42a4a246a2e5ee725a97a661649890f97a5a71548a92421c65a8d8c84c91146b948125a72aa64ec9)
(k 7 12 0x2248c9f502b508d26d0254512bd0ca44922a91172f61e24ebd7d8bd73830d12bd2b473aa491968630aa48aa51a26248aa59211248aa60a5d0991ce7b54820cca991d68d1827d5e83786f1fcca9b1123ed82257051071924e95bedd6550571bcca9120a7d9ce2d4bd8c9f502a3))))
(br 125
(br 140
(k 6 10 0x82a042056a4691743a7c2354625a87a4e8d43aa44bd234fe6a29a60c9d2d8b827e9a710ae2466933a34234ce6395a54254cd8781c51a4492a51cfcc1938a310738912cd2565abd)
(k 7 11 0xe522e728e551cc488cac84c8c88880b948728e2a9b0cd84901828bd878f94ae224b4988f52565a8d8bd448b88743dea4b5238284391a2352b3d0a5a1e632d8884b50ead10eb91ca8b947318aaa44061e4062e22ef30bd80902a33362a11a9512acd28c43d0e5ecbe23350958b9077c85199a9ec5e022c6a5cb479b9479a8ccd8a8564f331b947983191b49a6a561327))
(br 152
(k 7 12 0x192e509b5aaf45a992a90a95a88b9e6a91e68b468e52a5922f48516b3549ca913548c34cb4546d70f8b8c91a5e68d9090f17ae72761f57ab53265e5d1354853e1128d5484b6228d5e89aa429f12d22d1aa913e448ad9831747af61e153211154650f97a0ebd7388b484a921296be49391a1fc8aa2f2744b959287034a3448515464f6b53241fc7b9fb9d521193ead40fb3f8ab9d7aa3)
(br 71
(br 140
(k 6 10 0xa33ead4c122c0fb3f0c2cd5aa7c414f64f8c94388746aa41c59a10e669c42067e7d8a9171218299b3f8390511a8708d80b351260af4839822049f9f93f41ceb4693f11b2b45d2e95)
(k 7 10 0x90b2490c144856a87ab44590f5493f43c87a0a9722249df2c94acf42562e11a1c52a54c5c4fc759225a9fa544fe5aa9484c18788d242a982bd420f4b43e422d66a17a40ad44092ac99391745521334338a5c85179f8aac8612c924272834c867f0514d8489f19abd0f634896959fc3d1b01))
(br 62
(br 114
(k 4 5 0x4251d20e93c84c91724849b2428aa360305)
(br 94
(k 6 11 0x11141487828d6a4852f19ca382cfd3615191cf5214551a22b2327eb593c04a88953351645458cd24550321338851c480a43070821a602254e24099ca39f98319)
(k 7 11 0x82bf42359b190cb649fa18e321ec6319d1a952029e92a20a4399a8b20a9ea044253f546029546880a544acf64e20a66a7c82946810e23392e46a5633170b51053acce8d4f8f54f464a3464a1c46972cd4588d07f26e02c94a846879a0f0164a564e1924689f9ec83a359a8b1725a8b520e8d66a7c4b87b102676490746a563321)))
(br 170
(k 7 10 0x2f47288ca257b052427c9ca3e596484e579a1c11b21113194f97acd16f88905919094047c89595c451a21f0112a6690190c2473c466a40511222c9222bd09564b964e11a952e5fa11acd19a9f0b61b4cd64888cac66c851a9510260af63259)
(k 7 11 0x90c250520a2056a3351b1522a829fb131fa82cac5a895c24f94851aad21239cc98a9231d6b9828c90f64ac16274914a7c87ec8e0a5849392246d0438922ad8a8cd0f6b949e433d13d9184a97ae706d5c94ab512f425ce2550991a1e8d9a866ad49e92ac993c041a4a54688d4593e3f46d23552224c15e9211129f112bd668fd4b4849825b25a28a16e9b011c59ac92923d8cd3694a75a352b19))))))))
(br 94
(br 117
(k 7 12 0x1352a47493f8693348c28e733f4d844c34e924621539485239fa6c54490cfe1a74aa5070520a214cd26c2c58251c9c19a711a67e544caa986838d85318a9354c52b4b55588bec436a243c86a8ce9989554c419d6b87c3487ba6421cb334ac95899d14cefb15533ad6a1c3e228d08aa8e620e35121e8ebdc26c87a5aa8a2ce2b10e2cd08d95a3a2c48141a8e1a48c13f5138c35d2b5)
(br 69
(br 90
(k 7 11 0x101034c3ce21c60245438cc4102b8cfe2b193e974204ca1028cc54faa3043d1d2592341d3e71868a943c879f632b1112389314cce6232b13e838a14d2e91524ac5446386c74e208e9c67f19588a598c31a2602cd)
(br 70
(k 6 12 0x10e1e7110e7bae44a887a66a2c4531484fa0fb99c0497c3d0e610e95caa4569ca809014c61e51c5482a328a91913ee990a224cc9190590a333f2867dc5602cd)
(k 7 11 0x21a18e233312380cfc9892a43c3c879464060e23b5121a8091d74cd487c64a22248ca043051f0f26a8cc04ca07d87a3c4667f074f95ae710216241d9b0d44466c547e9d2e721a749367ec166620f0d4548abec2e4e9548b128d367ec141f4ba518a9172851f46d588891447dad6319c448ce236ac59b199f8692327d1528cba48cac61e83)))
(br 125
(k 7 12 0x27b0116a60c35152023a5e71912a748536330166880a22891114349fc650a44553314548cb04b64051146466c5445d434bd0e5891956d430e2e574cc4e70f10d4667e0b280c364e49c968ad4064f0d445f24351960880983271ca2351980cfe2aa3)
(br 77
(k 6 8 0x72c85012c56b2706799860ad64e21a83414429153ead48e95a80b9e7ea310d4fc1ccaaa1603238281f6421f63b012028ec356a4748e94380c8dcef7)
(br 45
(k 7 11 0x14624c635a890bddcf0107d5ab948c8f999a0c28dce4643e9130d5a848dee8d146e719a304e6b5809062d5ca1ce4050d4653146cbc91a624453146d0c45488a0298a24c131a3e1f4b16241486a027eb9cb57b88688d80c8c2e9633121a888cd80a62893061e2d4f9305472b)
(k 6 9 0x45e4e733dc5a882a333f419cea30cd468b5499062d5ee262414cd44a0c9192d9890d20323202c17bb9c40512174b198843582b193ad4e6414808a92361a8cad5472b))))))
(br 96
(br 134
(br 100
(k 7 10 0x8b25cf712a519ee7f0a191e7328e5612a589cc292812aa8df60634a9cc264aaa321e91c844fd3bafbdcf7270815183ea2d6225c378f67f07d9099d9ce4ea598d2a1cca322a9ca968b43c6422d6213f49d0224e774c995460c6971214bcfc18d2f3329a1f6aa25ca39f89731c9d2a9b)
(k 7 11 0x24e4898c3d93226c8ca5a7f37a544c9021fd2a27681264caa305139536b10990e57da32815184898c3e9edee194729c5620c70f136673948b88131a452a971ee0b6634a8a31165d2547b92ac31ee5192a7d3d84ad3c4abed260fa954c8939d6914642d9d645c3d0ea126a939264d834a244d9f49306f52c1669afb2aa05461167126d62b5))
(br 114
(k 6 10 0x90d3488a2a19311456da7d0649751198895244872954214643995215ccb45a942a48711f41ee6321cfac907b98cfab507b7b9461f50ea198c748791308798c3d42fd)
(br 124
(k 5 9 0x12745e5afb32422e4acc7275565a7ea847d992f51235087d5a8939f43ea4f2145592455f701)
(k 7 12 0x1011ea21d433529a3250f191f61630f162973ac478fa7da8e324b45894719324fb7a83ec651321ca311d8cac5171712b969ce49df688893c3c509f717087cd52750c85ea19449e8a9a89ac3d21a6a8449e2226d2790b26022121e67b21c93b268a3edea9d095becde5092e43c4e8db2764d3414b177d9423cc4d99d2e1171709724e7331cad932d8c88ca5c879890c7418ca85fa95))))
(br 97
(br 117
(br 130
(k 6 8 0x2449527ce51ca4f92aa19fc4853e4a9ca8d27e10aa119a38a753e2752b191ca48486c3ce5b5816e468cd0d071ca4361e959ee7ea9)
(k 7 10 0x3dcf922a244cd3de1aa921e74b942748d72841c65524344f9ca46552e911954b34a34d2628687d9430d6684851a50c352a48427cff0d1431d74a645c942465111ca971ca5492e8d2852a1f4a112e508e546cc487c35ee4f4a10594a93f1912a4892e50c359a23a96a84fb050a063a1073f4fc65d317))
(br 123
(k 7 10 0x50c469332f0c94b8c944a544468641486b265ee52728e88547454c85238292314d0ff5f86c9c90a2691aa5924b427f2d8693f90c3c7c8c954c8ed67b10d286633cd2e23ae54850d82a6c43531548a9828952a4f9508951f249e1a91036a561a7c9fc7c9ea57d4b868f598aa592cb)
(br 75
(br 74
(k 7 11 0x21b4d45d05117102634e88698d1784c0484a5a82a2e91109a1886d0cb610d21a1263266284719fc14f6484849219fc3536c90748c9869f66393886d36569083dcae0a202fb8bb9421290cce564cd3643c84c9df6f3)
(k 7 10 0x38a74a9296a145cf30c99f8b92570f08d26e6e95d2dca4350f24272a574b121868914ace57d9433f54c147da1a3cc828fb9399c489e72d0da419233f5491d4848bcfc29b097dc9dcae90992443db264e192a12467e106879927b14286cac938832467e4351987bed52cd))
(br 135
(k 7 10 0x7f26250aa48b8851f6731967f4f90d203151224e8fb3fcc5ca15f9898d173cd525d1fa658534bd2b13a4fcfe7b7282d8f6b93d4a8a430d54c14284f540519468e61fd961cc831964fdf67f14d50632891ea8687323267509ed52cd1191c4a9648a5508fd2a4388a1549ee462462667ecb11a0c7199fbecfe18d3f286978389ee9afb21a8ba464851721a999fb2cb695)
(k 7 11 0x1c4ca953a47d8a92a854c651d4850da88e91e695968839f2954ea844883961a848f941d3a632228ca1aa94ab24404f3a58f36590d232868f980a5472a2ee912245e02cd7d84693b2107da661acd2328b919425f619b492646d86a55927f)))))
(br 92
(br 114
(k 7 12 0xf798c751548418e3a8bba47e9460fb1547425e3afd4591575907162970fe7b22aeb0fea596a84459d62a449d0e7f3d893162749ed2e5c47f2a479bf5070f1358987f8b81f64ee9848308814bcd43dc9e4228c5087f49cfb3d147318ead41273fba62e162438c63fc9e121fc40a8e2afb1164fd2e1ecfe2272d4845a90b1d4d89e97552273130a1a4c75fb05)
(br 84
(br 159
(k 7 10 0xa0a5a7b2342367a96a0421e817487b50a42f50a189a1efd1430f6a1126504f6fb6693951c5409f459413da84498f641bed9a0f640bec3ed028351c643a42e903390fb2ecb519b884b68e95d24408f739465425b519a08a14664305)
(k 7 11 0x3ee2aa324228632eb1e6878e91d33d889197ad44748fd8294648d192328abee4e2267e9ee1e670f61d24da0474a96931fa4ad06569ed2e22e2427f2ca6a7b8788ba334d2568bcc51551cb4468fd5181ee1e8d438388ad3dccc889178aa0a8cbad9a8b14148e0a0c7058b9311b44d9e6973ae42f7))
(br 79
(k 6 9 0x4dbdc455050ce66c656aeb0b528450c85353d9ee14241c5c90c15d67f162284c221e8d8a83ea844fcda0a33f1ee4ae7f2333a359a8b)
(k 7 12 0x3dc48bac31a329711a215d63a4eb08d74c3cfe1432127f050cee94b9ec4fceb8c91d3fa8c415ee43d1d9f85a942cd2c48713f748b52859a639a850a1c5090ecd3f8f321442bdc43e2a871224ce02cd4689fa8c87a72969394192eb11d6cd8c88d1e658a5c20d0146b343a52e2056a3cc873351a25d43350da9894246841a8cfa162809067d1d6a166c66428b))))
(br 90
(br 102
(k 7 13 0x25cc622497389ec4bac4224c693038c16023a66a0712867e630a19fc16320fe7b096a669f9ece28cc144487b50895a3b3f3898e1a28458c34e90a53f91b0123a809212c471648a12c5d7198ba2c464f63f83f9edee11b01144b1285161431975a7c2867a829414843889f50cfc9092b758a11c67f058c88b89f9fd043d91b21748146724993ea11264fd444192e256879c60b2103da5c8b38ac61aa9)
(br 101
(k 7 12 0xe91cc43e9a79cd4a6a7e51c649f9ee3dce9294b19a9154693f1d258c3e3221e93c043ad1e2947350c6503170b14d90a3ac80bdd1a234a30e24dac5161161167175ac43e89ac3c93c75d6f711aa340c34519d6404857bbe48a9059e87bab45699287c56624853f416323cc39a7e90c3dd22848794658cc44991a4095457d4624c8b589a61aa9)
(k 7 10 0xf744df209b8eb947bbe4fb310a345e6284a422262a5ef31485f2ad0e626e424acfb28a3fa2e2e287157cc041628b28e2e1f64254c641a47d4b8262714b9ec8b1f5ee0d28d0166768d34a054622c970e64b916712a43ea6d630d)))
(br 100
(br 88
(k 7 11 0x434e587a469fa2c434e53d93f45a5c4b91739947270812552e5182425598c3c5294b3e8368aa7d9c8714b857cf67d1c59b3f45c645191613b4ac352e9b1059e88bcb422ce2cd8c9317a83992e459c49f93622f3148994339ee4b9b44d9230af0739897458f643a561aa9)
(k 7 11 0x25ca322a8b038a2e66254a39fa6c0f6f73f88bc04399174bc452a25a84a5ca31094b9171c4e6f77c86345c894045121a610878796b7b8cd9f9c517430f625c3ecfe8731884c851111e7dc043f9368889b808e30d4ac9c24f494b61a1ef1744c7ba1ef510e0f6f71168738c3421ca3968439c51628e7f159888aa3c8aa4f310f64c90e52e4f0d908711f36109766c3425a7322d0e51887197177bcc622a9))
(k 7 10 0x834b9c473a5a43542829fa06750906eb08b99d42415073f8ca2c21a959cc8b50850a2c2146d4188550bae329f10623cca20c95a1e7112657d063ac7596d2265868977aaa41398ba564a93f197589527c7328c82a1a668730aaeb294cd8c935435fa8b5089522a8b242eb0fe4551654c3d5acb))))))))
(br 135
(br 97
(br 84
(br 121
(k 6 9 0x4a52182a2ab9038c860a505218ac9472a4289c642869a48566f509d43a267ba2e11af59084191a8925c7b9edcb31)
(br 122
(k 6 8 0x2646492b50d345086d4688764cc4af9314cc8c25b0da892390c1490902918cb649214c50b17131468234c97bcc53223731438cd0f7409435113f7b8c92359b3113f50c862f35)
(br 126
(k 6 8 0x234970cd94a23192c288ae494846ca5230d129469292f4993289920c973888d2f4875ccc45060a29e98dac9fd1e5212b2991894b34b58873dee297cc66aa1)
(k 7 10 0x4351124a4fce51744867e8d5c838d45218693d2370d50c1424a5cd0cb59924f525759648393d75a860a48d07286eb0eb32e2f31888a11d6acd452127e24dd6325972919675c5c4c5972f86bdc4be623362a3dccd1437b99b311074392b2916683872d0c72dac4c8db4b98cbe1a08343a533525e41e32bd1254653d758cd3dc8398c5e22fb))))
(br 74
(br 70
(k 6 9 0x10975a1c485ea3d490c6e026d1177a8a58c8f51e68bc25021b6221eb3f48c3d532eb909171358ba5f4d0da1853323809fc94a0a909ca868a8bd5194047aa1a80a136f4862e97)
(br 126
(k 7 14 0x13f41c434fec14443067a8cca4f327ea698283a2243866a0e60cbd7a4f519948c17992b829bc4fc7b0e2b34287b5daac55860ca61a4b529729234a50595a5c305230973068eb5a4729869054a5239584bb341ed0a4b8634ebd66aa1)
(br 63
(k 7 9 0xc1444874a4f310252c5c59a1a18243cbd291caf37d9bc4d5217987dca5051f6f337894b9494a0b0daf87ab05090f6eb102fb8ba5c485358693d465e648c4257717125a1a7b0d0f65dcd6022367d2cd0d7a8e51eb170cd1b5ea88a033522e94c35f6c9)
(br 56
(k 7 12 0x24275921acc1425e0a3dd0590c347ba7b1122e1427325cbba781cc9792a1a90d2eb30108899479b244ec164a4850d96c248484f652fb8685597688a2f250c18ba473d80c9c759f6544f7868c91f70d8484b8db098088ba5c64c34215824ba84276a2fb7acd44a5f64a5d62225b4e8cd32459a0e75a84e6204ab20ec95d9291ea758857dc5c5361272bcd2f19)
(k 6 9 0x10d2b3011e67da030913a184814b98225cc10f640a7542f503ed2ef3848142cda69cc50a748ba5deb1917672909109a6a0e60c35f641d093944453559a0e9d3060327)))))
(br 94
(br 70
(k 7 12 0x11913127c044f931164219f6485d6565ee7186888bdd72850b97e90d7b8224b99a8b2ab46c8a92f98a474b8090d21b05759fc80901909018290d1f67ecc498c450143aec98a321fc44891d353d38a7602cd)
(k 7 12 0x21a893f415597cc5123882766286cbe4e215fa21498a0e87112cd8c84c50ebb334889317e8cd8ca14cafb1e6224eb828cd22af313a60c066a3ec89bce3223286a628527427626c17ea0c8c8c11fa7d9ef0d3897220a7ba14404e2bb0729765e899e64748ed460a7b9fd121013fa243ed05928fb8c92733602404fd989c53aab))
(br 114
(br 130
(k 4 6 0x1214c9230d1594ec04174fe245fab9)
(br 123
(k 6 9 0x27432662890c19a931649c4a7a8629480a76ba4c50d429530f7173cc98cd5434b9fc2632f8693180a34809295c83ea943e95525d22c12522ade697ae662fd)
(k 7 10 0x123153faac2e556fd09eb06b22333d12246c3446956fd98bec4662a3f4ab3248d98bcc22e9d236022629d2347d2e5e7210a99fd561573113155cbdfa2a67f2624f79c4c55846c6c3faae024c4b3305fa4bc8c84293b31979cc4cab20ba4e99331979fdf63edd687)))
(br 89
(k 7 11 0xc6f53f52b1ea799fb1b0fd428145eb3f1124ecc4fefb0fd42885224809ea9d3faac2acb94287aa15420f33faad3a13b0115650bd425d42f32ec841544be6afd50885608b9324fe872124293d243014e87aa029d3f888a14a17ec1444a020ff012247da02714e880c9d351357da0245d357ac6425f3542bf542cd)
(br 79
(br 63
(k 7 12 0x1ea8d14d4f6027ab247a992bb262a1aac8dbac88992758a50dac97abec468b9558fb2aceb43875a367dbd49894b01055c04c242a25ee262f566cd42aa9d809ea2e4236630126a91bd4da4062a156829c49914346ae5d72115609a38aac8290e8d4c8712444c4da8d1ee2632f7da25930d)
(k 7 15 0xf72ec75a84ab1324e9420dabb448851569d38cd440436a6a90cc4f543498a0efb13136aac9e13a42dc436aadd62743dd153d50550a14cd338368e2870da6319a79a0a6f5da34509568283e9ea8d2859a0e69d09d38bd446ae442a866a26497a46a186bf44694a1fa7a9d6a14293152d3a23480a241bdd646ceb39a859b19))
(k 6 9 0x1fcc11ef1d1ef2f1ee9798cafa5e991f65d8a175a1c8a8fb6088abec60aeceb439192328abcc4257701142f590897106648eb3ed2e1f6f550cd4428fb4ba34758f57d9fdef17)))))))
(br 117
(br 139
(br 130
(k 6 8 0x869d26f132bb11196a824467a21abba8a34a0a2221b394293d43562a927a2730d24a86aad6a2cc9eaad72d3)
(br 122
(k 6 8 0x54919378b12ae6ab311a58b2c7b99a4854210ab13356649c90a34a974ae42aca6c650a12a7b242ab93b04465094a895234a990898a3437cb59abb)
(br 132
(k 5 8 0xb91a6e91212ed1a28e91d35a62e44f90e5dab66b311a63045a982f72c66b0d13f4092d52a6b19)
(k 7 11 0x4447b46cbd0915457660a321833d88a5498a7a1f531262a92d6d38684a94a5c9ee32b12824d6622c455e6b31868b18c8ab88da3cd51988b349e93d888b92d4939a66f92829566cd8cba49aa3a4c491cf45297a549a725748a0c94a0a9f310824187b32ebf3d889294e432da66f0d39ca045a9515e8856094f66cd61af7))))
(br 145
(k 7 11 0x908afcf52550d7ae915615a46a64ab4a8950b198cd45cc853e049956d358ad4558994aaec558ab3f8ab24da6c186c24548de34c7f4f89f2c44f92abb305321a72109093cb160c3556f512a5e93e11642af5562a30d03ea1a9e9bea2bd3f85dc344353da8af51a22c5855186ad4b9698484b2589ec3d8a13fa7d5305)
(br 85
(k 7 11 0x3a49a9a70d3ec34d355c8d34d61b090fe0e32124a434b9909768669c1412b2139450ce2bd2091936c4493872a1ac12f4fe26a43c34b310ebd27ce22d5a71d1277d8b98488323c6099a7b8687f1c52723d438e8b92ccbd396235f0889514352182d0c4a4bb44e127acd4e24245ec342f5f71125a2ed4390c151a2528eb95213d410ae55cc15a747)
(k 7 10 0x264d32f46089abed7b11058aa61a3a4589830d7d8b943613291725e93f4944367f21172599425ed6d86ca552484e569c145c99a438459768d5e85ea32b534e3a4242d67a2f4b586bdc46a3266953079487f1255aaa441d268d1d2494fad38293521c4d5064b4fb46af45a9a71d0bd2ee1a435524d4e9435f62e613290bb27a86ca5214692116d86ca45ac955269c168e9f))))
(br 137
(br 121
(k 7 12 0xf5116b91766085ccc47ab051528e838f52e47d60a2b19458f511622d5ab954c8411545d4e3222a2c66274a2d72bd14a09e852a4bd32662609473d8244896093c4c4a1609fd562627d24439a95962e42e6330709ad2e32c10b99ac5421e6a9e85297243cd6962848d1fa46d2ca9a3cc516e5)
(br 115
(k 6 8 0x52c7d608c145c8482aa422cab152cd5a8aba97311170164c34435ee172a98288ac64989825ccd602bd)
(br 145
(k 7 13 0x69aac809ea4690169905505fa0a17a9d2992ae429505a9827b32d0513525576992ae021eccb4145d982991a69aaadea3045da6466aadfb0d11622d963f4f720ab91325096290bd4f6a91ee49d3580898ae5fabd)
(k 7 11 0x8cbd45ebf5291527ec149890d608e534c3061af517228f3172bf63a82aac304f59a8c1868c90fd86b04bd459352027ec35761cc549ca5e9825b2823954a988851faa99f9831b152415cacb11580952394bd8c8872f4f59a8c12f5fa8b4984fd7a465ca86845cc4c1294b99ac043061af5044cc57a11331728bd122bb26ac186bf5572f))))
(br 147
(br 121
(k 7 11 0x5e8955985c84acf582f5172e98b94b0c1529175c9ec5cacc4c5625e8b125ee923254a1d727372bec284a50fe48582f510a4852eb95981b50e7f12252b04429fab97297aab2422c4953a62e254e92444a5194a9d2a572b2c2a50e305094a97a21c84a562e3d4c107d5994d234ad4ac2642bb)
(br 139
(br 122
(k 6 9 0x1825899a63166162c9304c6fb0a1599721fc295624aa5d827b0976498212ec94a89d224214ce5527a908a1669fd66ab0c931886a5556cb25a60a424b4a6c24c14a99abb)
(k 7 9 0x9118c1ee7aa50f6cd09d66884b351e3953d254cd52aaca19d24899a1d2e552b2c60a4225f5319240d0d0e305094a99abb0e5528c9176a520286cbd0e324c12952a1930d588b90f669a95d20ceab11e529ec8a8bb2bcb4598b380a759afb))
(br 145
(k 6 9 0x177210f65dc342ce623345899b0986bf4868954c866acd0d5597b01176176772a4b33d8bb21acb3185dc845d9830d176b34c84852b0d19a34c671fe5e868a59bd2f90acd56f5)
(k 7 11 0x14b32cfb19a23d0e7a8464b97289186bf42c61a7ec74728953360311af83bc347eaf4172777eb947aace8eab1ca434e52f4b37d8b3404fd0d386bed761fae5101729a6cb0b334cc18682da94b972bed2619b0d0cd5ea1a33566304a50bab972c049ea6212244b0444ae5ca3361afd21a055339a68514a2e4c19a9927f59bd5572f))))
(br 167
(br 122
(k 7 12 0x22cb3242a9a7c3f9a634e424d53e34d66ab21a59869d4d3e55c143366a0b1549eebe1fa69a54658e9255769f0731bda6b3242a94c8d38285d8cd468cd3fcd45d9354350ad355c8c5985dacd2af30973d956658b932516255762ac9711b52ae452aec258f39eb24558cd25577353f89532445ae49099a2a271405214aaed1a32c9a8b364d449fa6a91c84659760da8764cc55317)
(br 102
(k 7 13 0x9317a45d2a7b1232f602ab020a9f2f6032309fad6027b977173d85ec05567f0bb8084f62ebb4a8f71565dc057a8d1565ecd43d87b8289aa227b0f6e77baa40f6a91769f0f65daf43d886c6cbb37ace461cc4c57a7b2edcefd)
(br 92
(k 7 13 0x11d17b2948c48576e7116558ab3f891a2cbd46855b95a610e49c6c9f9ed52234a9166d373c14558bd17b21918b5285051163d956e91565da1e2e45c27f174597b0515653455977358b88b82c845d91722b3545a1d1a22c55b95a7010a97391b22c69aae2ef7043883a4e0a8b7284a65705918bb20b2b73bf411a54ba62e20a8aaa421ca1988a145bf5ca1153f54246a2c8aa1260aee6af3)
(br 132
(k 7 11 0x729ccab25690859bce4a0ad8bbde62116e711655c5e1a08745c5cab80b24458f32acfe0429fd563ce96879a8ab12b01698b32470d7eb042552191874b95e64c5013a47494ad38bb2c3cd668ba1a48d179092345cf321afd4a8919e67f24686b4dd2bb)
(k 6 10 0x3a50120288bdc808b17ea7c799fab31563de2e79b942f4c122cbb4382acc12f62ef720a262c132dca74bccfe414192e745d16f7698728e75ecc5fb1d)))))
(br 177
(br 102
(br 139
(k 7 11 0x2a4988e7a68f554c6c989315054d8ca6a4c552fb1ea14d47c643fa1df6b30bd7d8895a9314851112e98947a6c6488a327a9ef35388809f73f4d44464a2ccbd98a6b433f880af51a44458886a333f9abec9abd5527b0f54283d68f3112a5ad344252f43111339ea7bcd4e23d4952627ba02bd468274a1a0a9b19167350b52f50d80d0cfeab)
(k 7 9 0x9fa1a5ebf44adee7a8509cdfa9f17aa19118c888a1af73d66a1359f9fc5ea1b477eaac658f73d4fd3990e17b0117a54bdc338b6fd49836966f53dc2ccb6434cefd0fd4f97a3f5667f55cbc445525e898c441ee524fc55cc66b0d7b8a90e62dc344ad3554ae41fc8da567398af5fae7))
(br 122
(k 6 8 0x649969f074d1e1a1fcd390aac2a592658549a6934c8b31fc4358259a15572f0c14a83fb0642f31ee2954259892aa5d223c4a963192427b92a7f608971ee589cc58aa59317)
(br 132
(k 7 12 0x1925ca22fb08c9a6b13f4e94f84587d9c4e6c9304d343d1c254e9528f73a5722e4b33050e17335254589d2e510e8ec36be2c5013f4e9a3aac7e9019a8a1d2d1b172ab9084d6968db261ae714d908a6ae5d24d47b2624d4c986aadef1708d988b13a6324c44754d5a892b24fe46d0c9687312a4123e9b19908ad254e92327eae48cb25ca25498b24b312a98b0490ae66af3)
(br 142
(k 6 10 0x7f34c73af42c44598287090a85725eba4e2072a255650a1ce93fbcc262e5434508c143cd4fe434cb69bdc07d43a32c1729664657a10e2ad62b32f4296872c455bde628cb9572fd)
(k 7 12 0xe92c4799925aa7c404f33f8fb3f5a6b31ee3f68e3dd013f65e3de2e23421d9260c64fd79b947b9fa888889d2fb4045e90efda3846a2c72bdc1755646c04549ca2a48d4f97a16c508a12366a8b438f70fe2cd0a5d10ab155bf65e3dc5ec042acb121d663dc87548b15ebf5ce34c5294388ba439a420da7f34d0e235d3010e65349655bde2e14d4a5ca9a9c48d08d8a88d74aa44388b1427372bf5e6b9)))))
(br 67
(br 122
(k 7 10 0x11e1ed434d1925d836b24bb54cc4c128e8d9471315d9834b7984c6968b1a6fb2631b97acc5d869d1d2f598f334cbb60c842ecc1a98c1a38b382822e62c9236459a6b3156459a6c197c341fd662cc469353fa95721f6731fc1cc6152a2c1b662a96489aa2c3fa158225a90a1a98a3498a67192a4545214c63699cd57717)
(br 132
(k 6 9 0x183354351712a7296c608e52ccc142b4c468e234cfd294c24291b3cc4054a61648851fb4b60a2c41cf39ba623ce864c5438b91786931435013ec5998298bce6abb)
(br 142
(k 6 8 0xa14645db4c3f8bb2e4b369c14868a5cc450a1ac19a8b914a60aada6f708b38898a32e5608a1c85355dbcc17b551942cc8b32ae450d66a1988a38a197860a869731465cafd)
(br 152
(br 92
(k 7 12 0x11b013dcf3182304d3a181948d2865f6b8d88b34c45d2e0251c6986d45cbdf62a5e73508d956fd2321cc8b388fe54bec3ecfd45b4e5e08b23bf42eaa5e6e523622d1a22cbb46da614a8b2adee15169cbc9ac6c3f9edf61165d9c48d17645aa5e717)
(k 6 11 0x2ecb30d3399ee79a2a8098246d2f3cc9ac0577171197987d60b9413d7e8ab7bcbe1a11a50cbcfb14386bde6a0afaed1b1b15f55ca98d93a11b1b42bec549f63d93355bde2ecd))
(k 4 6 0x80c84454b341e5f0d1fb35)))))
(br 57
(br 197
(br 122
(k 5 7 0x599724d5932f1a64f8b926ac93dc8c4d4a990bcc326622547fa0a8e4c48148cc924298d1d5317)
(br 132
(k 6 10 0x991fb2941459882a2d3e16a56d0d353f4f7231a626505a19019a89ad2d4386b9c9a8809d3414c4325ef35a1c5c16a6497256d0e421473264b43193317287bcc66af3)
(k 7 12 0x7eaccf7231d2809fa9f1ee2a60a435fae70c99a93534e2e3a4fd5987bc5cf3728f70fd599ca3f53f290d3809437bc5c7eaf47289f1d2bd54897b95faf35c9013dc7d864a7c7b7baa413f0d7bcd42f5ce2853efd66cc4739a634e0a2f53534dee2422e4cb72d0c4c573357984f97a172f372cc5fb1d)))
(br 122
(k 6 8 0x48490c142a662528b91f63ee6a4f656c94fcbc90bcc8c9690a964cc6a24c464a62a90cd95c669b17)
(k 7 11 0xfd4d49f0fb54a6a7ecbc41d52435fae70f7699fa598b12ce6a404b13a4f78b8288c72f163173cdca1232f39c9a8f75487ecbdcb291cebd1513a5f650def1703d926e538858b95fa3a45092e5d54bcd721fa3dd525e8f73f53f2f05ec6dfae71ee50df71766cc4738a1b4e0a4cd5b7b8bd050cbe628cb95fa45ca1c840f6715cb94459ce7eaf5e71d)))
(br 132
(k 7 10 0x10d1e691cd445e664d490d6e460b1335575f95d0466a3a56d1b739358b8334f665d7c80a1afd91cfc1fc8b2ac2ad169f918e51165dc85e641455cd45d957210b68ea6b0d73886cc4909d28299b412427b99b358bd0c45956435769a822e42b93351a39466c35fb47)
(k 7 14 0x1013f4f72c4e91929f16274acc97874c04f78b9433f5e6e50b37388b4f822d1ae92c4f63a4486866991b013f5564553523425dcafd79ae45e85e87f48c9d55c04f713e73c16861ce7b2c55212b3d40491a530d7e838bf66a0a922a86cd62efb054c5cf6f74042edce51c5c8e33f55bf662cd1ce69822d72d38293534dee20a294b9728970feab74d0de626a5e8ab72cc5fb1d))))))))))
(br 115
(br 123
(br 94
(k 5 7 0x202c127e25f0191a6c86a4660c4c3f50144880a6e46b910d4f886d463acd)
(br 92
(k 5 8 0x1430e98ea0240656d31360daab26d22398294e655c5cfe9f1174860a2627dc5e22a9)
(k 7 14 0x7ea7ca9136458fb46d2b2fa6d9889fcad2f0d21a2770d84897c349f2a5364254a474ad2a49f03d9c4a18e8559c55a1b42a4da3ecc53f0d66ad43e854a1c8993166c5d5a4842628b8bab6122128ea7c3f92a21d171714ab580898c4c1b49727e8b8bc243f8872844c56a892566a45c3dcfc3292b4ed174bd1b1ece225efb1ed1b36cc552cd86b24203132024853564c252ac1)))
(br 132
(br 79
(k 7 12 0x45cfb64a2c242869f5622b49ac359252c3fa6a1f642735cc6c2d48b2ae2e8db4c79a661d290c75490c62fa647b1d290bce4648490bcd058b85c99a3ed2a335d33520b21436362553f45c669d30d0b52548d27c860ebb)
(k 7 11 0xbb1767f20f3f23c48cf36083f9a7016482fc8c9fc1d769514669851ae4f68d84d602c114d574e68db252a15a20602b5043cd602c107d23e02c945866931439fc4851d41686405193ea0427f432468c9f4fe955dc5c9f95a247015a89544d170a39fbed922470753c918a3335f683cfd770d20e8b8fd1925db4e9e11651c0445946c926a8caee7eb3))
(br 126
(k 7 10 0x10ea92365891b51af42552b5d898c551146566a5083a1d66236875ec744bd2b1473f25e95c45f62ec4fcfc205769f97b1d83a4626abb02ea7e6295a7ea9146588b128e62bd8dae48697a232bd20e91c357643491af44c57a11b2f27e5648c55cbe1abb45822e1ab10419c516bd9f84fd0650c34b921abb098aee5e4fcdebd21a5097a434bd2e45ca84e61125ccd50d5da7e36cd)
(br 128
(k 7 11 0x89a2c46497a7e9b51af4c10bd97a7e1358ba1ce9528e921c9fa6e3abb22e4d8c989b4c30576698255772312f48c2f5d23ec7577074d8bd30460b4e264fc5ea8c40883cfd1abb13f40b4d732104392abb4682f4bb3050f35182295765ec663a304bd052cd582465355ea2e264fc4f51d8caccbd27e9f5c91708b60c4c59ae5a733)
(br 130
(k 7 11 0x2a22370d4d9a65aaec378bb46d020815dcfcafa5e434e99fc6d36bd25641c1f633155ec4c5491b868a14f824286d1d170725d6208b8cccc21a8c92d1651cfc379194353f1b5e844c644c9230d5db3445cb351890c1d175d848577070fb1533b5193b5dc5e7e22e5ea248b9214fc1c4f8a35e82f937452333b54cfe364acbb13f2e9114851aa917683acda6b9)
(br 125
(k 7 12 0x235358885d9d3358a8bb8c91b0da8891b1933f8aaa410e8b1629f8d8875dc3486a32436368aaf5373125a09f9a9458bc6c4bd525987f2ed3f2d88ae44fc58e7ebb8c91b4ac0ad9a88d21d53318dc5e2227f350935683fcfd92a9176bd8a88b12f5192f5dcb45187158d162f4995d89dcc5933f1171c498b267e0b1264bd324e64e50e325373197c6e1acd)
(k 7 10 0x4da5c13ecd4757a8b10d484734f823a7f4fc85721369f1728e9fd7b1b1215cb4c2057a8a8cd2949dc541029b5ec767e24446c43cb5223889188b361a2f44cc744393eb912a544fe265368cb3642bb1769988eaee4224274aee2af3)))))))
(br 123
(br 79
(br 100
(br 97
(k 6 9 0x1129d1f67104f8090d48a34484f91f259131afc363611197cc50d5591146c82a027ac5c45d1b44c35f67f1f21071b20e1746d98bee1a2461b62efb46deaa9)
(k 7 11 0x22f011a69aa77112029882ae5e8dcc4a59a9011230d295a71d069cec36d2c45cfa610fb3f9a673568308e7230e7178089491d4890f5312269cec4eda655c5e1b090fe2b48d1b49c8fb399fe6a4742ae5f0d69836c3552f508986855c5c9d9570d3f91a444f506da584c6766d41c3552cd))
(br 90
(k 6 9 0x243233e474a12a51520f7594d484c8ce29b1d2116559c61a0e3090de4ee570d28a55c5da6eb23a3ae2e396963090554ae42c6122860a26e8d26e02136851f61acd)
(br 97
(br 85
(k 6 7 0x8d279c4388de33a448ea1a8b897c3531888771bc5099e46851358b90d2233121a88a265e0c3550592199c21cbe467f)
(k 7 11 0x90c1c74c25110c266c0448d324e8eb2230d5492114b8dc3490a369310d75c44888511864280c8d1a3f4758f98d9f48dc34df0522291a0e10d82d7e3613a5ecd4244c68297afd9788527491aa44fd5307418919ea9d1313d4daa91114c50a2e49aa2488cc498bd552672224c6364191148d3f21a4d6372f10a9ac5c967f46bec488fd428f948d520e717435f623439aa5d6a1))
(k 7 10 0x4346f21aab1234d50d7ea8426d9a44488cf4e91267dc3480b351a11242a6c889d210b117d88586bac74a1acd55af44bdfa3f89b8288b9fc8ba22a90fb05418fb1fc45d2c888459370191b347e9414860a3acfb88aa51a243070fea502eaa60aeb508759c46d117444da911119787ddac98c462e184cd919fd56b9))))
(br 151
(br 97
(br 100
(k 7 10 0x7f28640996af9561fc817dc5c14b3693f37c9d220b60df277d877a59c58211a6d122c10ab3ba244487d9bc5b60a54ff0d0379123891b119893122298a249391291048912ab0fe37bee4ec186b942860a1f7177a898bee1aa9)
(k 7 11 0x17b010e549a229184daf4e5434df051058ba1a32d52a10890df0710237b061a223171521bc894894249d830d9c8c10fd49d830d18252c5e023053114b17152028d2e4e6f60c35cafb02cc44fb3a4274fe2aa7f44983015e931182771113ee4e7e9bc8b8e94c6227f7283fa2493b061aab))
(br 85
(k 7 13 0x1125558226e46bd19a4489526e467cc142b5233057a4c4989829103fb2662a57286320327069a9593317cc440a580b344753b1f6b99c90a2f59a7fa888ea94f514acd9a9316992d19280a847ccc429602fb93c5c448d3608254389b593274884491d42af444ad4809228eb05360fe4c4dac9305ea324414e264cfd9b0d)
(br 55
(k 7 11 0x889258eb946496b0d0b54141fce6c98bc6c9a8b97e85cc147ac35a72b1ea66845dca86c9c245393261af5609013d418d1793b95723357afb0f93356a3d5a6cb04e96b1d5ea1a17afb17266c143e50d80ad4ee23b050ad4056a7dc367e9b)
(br 67
(k 6 10 0x2957260a844048bb957241d7afb0c186888a1ac1131889f6b98b917434b909b86b063ad31f61ca34ccb7c953110d31fcb6659f70da98afc6c8da8ccb11a3f96c51bec529967db4e2e1b4f929516c9)
(br 121
(k 5 6 0xbd11648e0ab918222d72a11015289326c52a468b5cad41f28bc054ac9)
(br 73
(br 47
(k 6 8 0x72ae44fe02bd080b357a2f495aa5728d1d22461a4450d5692b6084ae0aa95cb4c3edca49ccd808549cab9828853361ab507d868f9528588d360c35ea4359ac9)
(k 7 11 0x304324b534df216dcaa517a44507548a5ad4fb72ae480a0a0eec98694a23480a1ab521ac936b341cb075c8b93357a242b946852ae4398e53eb054222286ab454ae48eb05a614ae50bd8ec0466a3b052028e99b0d5a8435a74f10d699533b01b61b3f9d83ecdb0d94c9d924f10d60864be4e5528a92f59a8f))
(k 5 6 0x1730519a0b70152ad43d58222252a2d72fb12b4754a4ecfb4ad72d3)))))))
(br 159
(br 139
(br 100
(k 6 8 0xd32d623e268b19a2a5277abec938f554abe4050d69b2c9388d226d3659bc3e447c364e1f33d0d37ccc493c054a22c38a3c869fd9aab07f5584c552f50fe54a6a1fe870d7d886a5d96c3)
(br 55
(k 6 9 0xbd334304b53d90551bac669d63ac56b366a2850d23e4eab11a21b3596b2c1ca80c9d823357a5aca35cbec7d82e6728ea8dd62b51d40596d3)
(k 7 10 0xd316a44d728b182103015cbec14b1d3956a245a6cb0cd8088319a97968cd828ad394f5202a515a80b35f62b4608bd66c06467b1d6244cd918b530456a3acd9a94a2944365a182a53368335478295f2295cac11d2bd1ca33ae454535459015eb34feab0632a4435568290d415f67f9c92d4163a4b5050918694a9abedcac3)))
(br 97
(k 7 12 0x9c9ca96855cb437d2c12ea12452a0fe9560d7d930d21a554a09353f6ab13435564344de731350909153130ab93c3592f90ab9c99284c8c9293939454b2642244549213fce454b264705060c9c7f64886aacc9415ca27444aad7b1d)
(br 145
(k 6 9 0x15f17c3e45aaf68a2f52a1f5823f09514af910166af47eab08d5e91d4056a22ca9648c10e956a3a11acd80af484b24fe7b092b05f22b48ec144dc057a6f)
(k 7 10 0x5a9f654c1c7d97c474c98391d1930d2fd7c34e3a548a57c81f56a4bb968a4a9273ec3eb2486b4d823f0cd86a3a1f2a5336261f30940466922245f25363b0d9387120c7f03f4d389a95f223aa52e5ca3f9d8608f610aa52459664c4c15acb4d922648c994c342f4c93d8e565c76beab))))
(br 71
(br 139
(k 7 12 0x20437baccd23a72a02a510e4f5013d42265612f272a6776f3188d32cdec90bd1ea6da791a192a50c236b366a324e5254bd93aac6586f29454b356a2ad7a14af94247a91263196871966f0a59a838a5452871489b64eab64cb43356a5e9923acf554a870526a4068a758c97a83da04a521ac9938cd0f67a9d6a91024054a091a4a9b0d64c9edefb)
(k 7 11 0x11119a43cd4d310d969a74f066c366a69caca5a5a5052da7c4c192f9848c90db2d86872cc47297b01436232707cb251d318fb16a3f51d2ab0d60b4e56334c916a2026d5058224592f92f556414d30d37c952c908d34d574f1a6434f96498d0f3b0a55a97a12b3e64f091f23e64e54c4d92f3))
(br 63
(br 175
(br 139
(k 7 10 0x8b80b3480a0a5a886baccd55af423aa1558f315701918f51caeb203277d8ab69b0482941295235589114ae514b017db0c918e530dd621d1622282ce437ab50110252b95f655ae418e1a989ea3d498c044e4b70d619162629398c80a1a7a9394a53128b0df63cd56c9)
(br 145
(k 6 10 0x111569e61868d19ab51865c99aab80af4284914e450a7af324e89c058224f013ac799f57a46c8320b016184c4f655a942b663091563db0d92f9)
(k 7 11 0x82ae469b04bd0c1869ca49df2c9049465cc622e510964be465c364e15a80af46591149e5ae5087296ba93be626ab05e9ca203417cc4d56435f61d67c8df1b82832e1b271311f29898e1b1b64b0c8e8475ca7cc1c98c264e12730e0298be636182495277c97aab17a729257cad626f3)))
(k 7 10 0x394bd88888cb61a4343ae5ae52f48b89aac96a0a64927a9b0c20a9b2ad7a20a9b20cab7c82866a96c4c3e55727a98bd32516f30cd3d880c6c8b6484d59a8b1d250b94bd558c90bd3d9bc64986830f69710d6491621ac92e5ca4357aab968ab14264a864d828c13248b182eb2ada717))
(br 55
(br 175
(br 139
(k 6 9 0x9721464b348d996631d63054225ca35a8f3558631ca809eca37d840946434c131c6d932719644c80a94cd21a98bad6a28d7a5ca341724abad463a496a3a21e62475d7534cd96d3)
(k 7 11 0x32d114751349c48895648918e93382b0c5a95618626e3a93a27238095a16a55c0455bf448d370579af488a4e122cb8992746c49d931379886a26ab091216264d4fd8da850508089198a1b1b93b2586142c118291187392b43da370113660bce46f90989d286c766693826d12428fd48b2e262670d1931310d6490d4060b1b6192720f1d46c7c8c998c4de6e5))
(k 7 9 0x11322286c9c7ca1ad3064a0b1b2787595727a9b0c6087ec6c64c4c64c9df21f31341d0572823a8993d36b523b055ebcc669d62ac518f655cb64e20274ad43d9972d4151a5aca31924352aab25621ac19cbac989021f4e94ab2da717))
(k 5 9 0x1928711d435a72b192c315f5a8f964bcc0eb9a94a7b5a88b57d920a572cb49ab252e32da717)))))))
(br 131
(br 79
(br 117
(k 7 13 0x7f1171530d669d2b51d21fc50a54b1868e98b88d25b0d11b1788bec6196a2e46f2d5362842f4b99f9bcfe2044a5212ea84334b988a0d52173414448ba1b2d27e4cc7186ca45cc851b0508d01fe5282cfd666f66872c157206f66ca5055a8669530d4840decd948669be0b3f618c31ca86aec30d0a2e5521cd9aa119a82ad43361a72a0e76205110bb9fbec5c91154a0c1673f669be2f19)
(br 93
(k 7 10 0x8894a87254cd101ac9722230166c14335058b9f2424c333482ae64230d0986c8c439055c91b22a82cfd8625612fb1015c87d2469b1e6b99084683e9673b40ae60a48d092e43fa95d214a91c059ab519a9f898ccd1b11b4551acd0fa4ac262e1f4950cd426468d908255864be6284c8df225f3110d4ac25f6c9)
(br 141
(br 63
(k 6 8 0x1f64b4fb74a0ab9212c9074ae51a2e5425a9173e50564cec242c98494a20abd2d4c94d89ea5ae952480c857323)
(k 7 11 0x2a6469b1d2b9246cd117485053a5721f5170fb2366a34334875ca842466d66ad43360a1f6b90a58c952c341882bf4a92327e952b92327eb3542152e91214d952cd5a866a6d1919aa9649cc5099211a464fd50b0d0a122c33a62a12374ae43260a2468d74b0d523f4b520a8d32446a327e9bc54890d56327ec8d9a67))
(k 6 10 0x162829194167e8e87dac43ec144dba5724a51148d056687489e66af44394b27efb829157491148d9ab9468cd11a548cd8c9fa53e7eb9508710f3909d2b912380b356a8b))))
(br 151
(br 105
(k 6 10 0x2e51d44c4d8e5659f66f1f27283261a7c9cafb93a3a23222dd2495277db95729322e869662e52206d1f4a5bf51649df6b9729921727ca424761a8b23a19571525215ca4eb32627dc5d7687)
(k 7 12 0x24cfb24621ccd7dccc1235e9bc7c9e6c94d996093729865b32cb51f24ed66c939843acc2b4c986843b25f22e477192b3729cdf7270f930c869ca879388894a8730c52bcc669864fe270505cc84c6485172319a3e5364cd0e4fd863e50d93bed1a23422d728122e7c9caa55a9213e4fb22e7db0c1cafb938fb8b87f59bcd92bb))
(br 159
(br 139
(k 7 11 0x3a4fb5cb4c5d92f3b101232a54599269c4c548fe17666baca9968cd0bb54bae0a2ec9719a728835dbae3207f74ae42e552eb335f67b1f6245192a5d63ed2e414fb5d8a93ed92c312e3f8a52e4214fb13698489ca66a346688572c644888110ab38e830ad4b972b4dd66f)
(k 7 10 0x26426d6abd226f90b17e9f675ca44da3a8985c96a9b16ad309192a42a975c141528cac5057585cc152f3b06f3ee1a152eb1d297a3851e1afb1f68cba576648eb127508a12f632e98e87d8c690a5c495214bb247d896a1a9564aedf225ceb2443792e13b1975c744bb242e8a964aee0ac3))
(br 71
(k 6 10 0x4993c63869277c87d9f2c959cec3e5f64b8fb234c95d857c9f0d2cdd6c303e4bd31966fb939164845a92e8b0c943acd76f3105464972123ce5b5f3ed760815da34414fb5daa45d8c172c65d717)
(br 63
(br 139
(k 7 10 0x4060a3ec6f2032374ae4475d2a512a828b343b24186265c8b94382e4974f18c8097264a1e362e5f6d30b98299a48c66ad497414f644de6223372bec916698a8650df2d319afb43aec69a6e394ad2eebe1424bb94bd2ecf617b1d102529825eb94deeb)
(k 7 10 0x5c97a5da3429566a124e869ca46d277cb24424f919a84c86de424f917284c854f8d85aaf64e404ad0a5938b366b24425f2bbaf85a982f9080a6e4ebd0e98da4e17b2780accdf231154249192344e12f922a84a3a89b948e93748e13215d8c932cbb0fb608fb5d93d48592e51367d890a6cfb648fb5dbe43a536bd0c93a54a43ace4ef3))
(k 7 12 0x4b992c3246235e68b11a7588b69c5c75872bae2e3ac869f291a5d362cc977e8c948cf39387c99659c8c74931658911315a972e575c5da63e4e5101395fab345c47586648c12d4c97c9ca3ed2359c9c8690d21af93964e9705ac757a599ca17260b942f5ca8d8bbac4050d3e646424fb1d31b1228e858cc5caeb8bb4ebe6f))))))
(br 105
(br 128
(k 7 10 0xc12ec608b314231b042cd3260aed0f1d0fe4fa427489f485770906f648659bcab5a8a79bd761fd8232c2726f659f67f1307d916304b3225768706d33aacfe2375f15640d3cde27a74a2646cfb37a0482a26215d2414e9a1aae7eb9)
(br 124
(k 7 11 0x12d4aa4a4be1a1bcab9eb041522ec365e4aaec13aab6493143576177312845d8872ad830d488485966f10e192879e93f21e1ac13ec4c1135a9f66228c43b044ab261b090ab27d6a21c868911f67a6f60bac1be5a4b42ee4f250fa2845a9f68a92cc65e0a10de7da2cc52589825e6360a8449c873246f6087f5da567aa5)
(k 7 11 0x89aac475827f232162e5988b18685ab95d26f11958838ba56a9f1095a8872344690e59c6c4391a8b11a489caab5c84a9bc9f08d2324e53f86a04de2c4869d246cfb3f4fad4519d27292b598e555ae5d70502c4dec114937b261a4bcb50bb43963114544fba54a2c421c43b953b3fba49fa8b0528a9da4e20498a1c43a95cb2f5c839472cfe0a395d21630d609bc8291974a7dd6fb)))
(br 125
(br 147
(br 151
(k 7 14 0xbd30439ae44359aadaec10132b0cfe404f35185096a633983061a912e576810bb176cd869ea80cd4728f35987293b0161879a02c116ae53984392af927aa1c0576a508da1c296020953367e892ccc186b0c6686d39486ab3f8f928666c04369821bd2246d9b0d5d86090d4899a6f1f28d93a8751891294f321ac310e3d543799010bb0d619442e94a3d4f9274e543cece6c9)
(br 159
(k 7 12 0x304c33240e264b0d1ebb1563dac448992a30c9a48c9989392c4a3cc49d8711bd22569775107f98b261a176631edea23c7f0a19fd92631469194a7b07b28e4a5955f8d9be02cd16133866c04c615a28c7f80b345192e2b501394feb93d89139586e9)
(br 71
(k 7 12 0x3d4609d70d0e5648eb102435929108160992f512aa5a4852b94c11cab14c8bb1eb35176811f2c9061be5929d146378bb14631a45025289528d92c104a9cd9232522205d60b24a9cc7f52b96bf3d0eb324a9192b37a8a4cb4598de2866b51868c917a55193511669d80b3459840d8d2d14ae56197ae9)
(k 7 11 0xf6e510d588f39e9ccbb0ad32652454f930576a314a5d9926186f30cbb06f60b24609caa59e8bb0b95da0479b25460e561a95d22ec6f2a24eb24a5668a30a54e9ca17652bcca360cf43d8c67290129ae561ba44eb36be7f))))
(br 117
(br 63
(k 6 10 0x1154b5d21d212d1b1b4f8a51d266cfe723a44c5d335295cac31393960a4d494d448aa735f139a8a6a235533f7483dcfd9ab9119728e551b0457ea628e6e28c2661acd24640c167ebb)
(k 7 11 0x236abd7c74847aed9b3f19a9a8bb4f9053a482aeccd9f8f94145dc4444474cc50a66c6c27e36459414c5cb150bd9e9d2829055d99b3fafa34418b93d8bb1ed1e08b9fd6c4460b454faa49c83052abb3952d102548e5306de20a66caebf39478675bd2d0b12eede33ce53e1d29e8a166ce41bd465c8852a586e51462da818286f66aee7f19))
(br 141
(k 7 11 0x2c4e90875da349a8bb439d27f0e52b454af48aa352d74888cbc446daa4c168ab913f101469fd2a19caf9fc64cfe0a445019786493588a1b2f12d3f8a9152729fd1ae998b0c324809ecbe619494450126a46a024d61b319788aa1b3f1768d37b344f49eaed9210ac326251c6f326a2bb4692f08d1fd868508b64b34668cd98aee6a12da4a52b910ebb27e4c6464c4a19a902c30e630e7e3f8b14fb2552f5)
(k 7 10 0xf62e50e7f19a8f10e4bd055c9054bd316183950f3158c23c9a9fec6cd8a931334f50f3b7b0c2347f66d8e5abb16274a760be28e770508d4b4be9dba5720a354ae4bb7a963119b1aec2acb1489928097c51ced9a20c66a0a74a44829d2e525e8291566aed873f))))
(br 130
(br 117
(k 7 12 0x9fa7ce5222c313e1f5064363a72af4929ea2461abb1863952e6690d5d88f1d261972832444ad3d91a229f0c39b8c386b944dd022e67a7aaeebe8d0bb3f8831ee7e4451e2d4831065dd1c869071148d3ea923a9c9762ecb972939212bb3f8999031d1563393ba8ce4e5102bb478830b99ca666f0bb336a2336723968b1115142577234f83eb94b330c5086f8e9234fb340deb340aee7f19)
(br 93
(k 6 9 0x4f454c9454c35134246698630ccd2373b476860e59dc8437ccd3f8c8874ec48e76cd246c344d1b0114748d1a2e4c98c95148552f5)
(k 7 11 0x5cc54970fe7b08f598bd4688f548630be89aac58889d7cf655a3c325ea9f4588488cb25ea4059a212c961a3d2f3307b19a5caac2ad92c34b8669013947f1caa95c9ed46246cd3247a9435c99a4b091c059a12e91ba5723d5925f19a284e95c8a964c4d173f0c99f9093d4bd2e440459d4592c33f82f602cd080c552345ae488b0d1a434e93345e91a2848da7ae4a395164bd5531b)))
(br 124
(br 100
(k 7 11 0x2ed3f424486029e88d9772d7a8144fb2121ca3989154fd1b2429fa36c326286c26867f115459464252e295135a889a94910f505b18edf31afa1d768d10e28495619312631b1e72d7aaa41cca32125b4398615f479bc1bd1e9728e5606f39cbca38d847a552313d3f82da1d1f5f0afa1d1a2348925e8752836cc50d489bd7613d2ec9138a548715a36a7a909fd5727)
(k 7 12 0x1131451be26eb24e49e26a524e122569fc2ed0e48a36221435da345da267f52aac758c3508a53ad6b37091295765a8eb4b8bd1225290d2950ebb46879942c35490d28c608bb519bc798a530d42276a555cf45296a5d852aed572f93cb417a5dcc5d60a94fa85862ec5dc9dea1ea52a4ec12ec86a025db0c2ee4eab03acf652c9d822a586a117a295768d4a884aeca91565dc9e2723))
(br 128
(br 140
(br 159
(k 6 8 0x22ca69727ac84529ea950c97a972a317632c324fabb2ad1e2e543130973d9134587b65893966a513ec924e899bd760ff6349c528c94aa3c294feb328556cd)
(k 7 12 0x44c8f0a544cfa334c33d427e467287d60cec60c4c60837b369b63908a69f4cd07d2ccfe234cd2551f6384aec4b8ab2ec5dacc45976c197859a46bb4f83356a55acc5ea3a294c32bf139eb044a8952cd9a9747ccc5d92329459aaca195f59aecfe32cab2ec509922949d55acc23a2767a7f55b065e2544b96a55a9412acd55acc5d8bd55b051f27))
(br 145
(k 7 11 0x8993b4bcfcbb0cd9f864a551333576710cb29e4d6268b9f8958d9133343d4cd4253e955da3444d164ec66c245c99a8494d988c32e66aa1c85763d461a127aa544f57261ba6367f0952acbe2ac66aecde27e7b0c99e8a4cf5d31b19aab0419088d3252a5450966aecff27)
(br 100
(k 7 11 0x4fcbb46c454cd459464fd2e20c975da3450ca1c25762ed438d9fc4a85b9785996d1b3f859c6cbb3785da552e1fd572701fd9aab9fa3629b312367f08d98967350ff435dcdc8a8e630d761cccb2acbb93852c6c3e87f49e3a469339eaed0e1768dbd45dc248d9565dc9d2a1573f49c9393f46aee260feab0a1cfe128b46c4f9122254a08dd153d2ca7d1a4fd2746d094aaed9b5f)
(k 7 11 0x27c81294295d28999a630bb49e265297266a3402ecf576b35c99a44ce9176cd529fc4bc8f4fd76334bb93866cfc9fa5c9f93e21d1ebb469090b22ea2666d8c7499a89cfc5997a2e4bd2ccba3949d9ea2666c9cfeab05299a89aae7e07f52ae4c130c5c8e95299ab58d89792fa892127f1321e6b3105cc84cd3fd0c8989f1433fa042ea357244d4a27c8d1bca566ad57737))))
(br 122
(br 132
(k 7 11 0x2ecf31e65dc9c304b1478bb3f92b2ecc60953dac4a51968193cb422e4625d864346692b235da3427d9a2352e1fc8d7590d23d76434b393aac2e43e91e86b05061fc8f798619625cbaccd4f87d2e48d2544aa95771912e2ce4e25cb3305761029721ac12cd461c42952f191661cc974a903275892712abb8984ac6436cc41fd562343eac5175708d98c6d9ac9)
(br 134
(br 140
(k 6 11 0xeb19a4aaec1831d20c66aec60b251e2c458942cd4fa5f331626097612aab13bb0cb4c164c9c588c341854b0c75b353e5d8b1335933f)
(k 7 12 0xc155c9c6694625e7328c18ce654ac438922cda4c6c52446bae7e235318d89fab4bb0fec993c8c50856a5d621564bab5962844baa5862263fa0c916081fd2260aac469bd7624e95234a91528124425ce2b10714a8ab93b042ec973894258ca4af86f11eb193cc5932d))
(k 6 9 0x1828f3a44648f5da341772d465d6938eb74aac0f73f23296bad72619333ad2149d1960a840a947a2e7e2a576116a51773f232c1998cb2acbb3064ec9)))
(k 7 10 0x4793f2d22674aac74ad4172e9559fc43537749134c50d5d93144c89a6ee95ca34b792e3a63a0e952b0cb9728e92c53e0fb4d44c2d50246a8c955dc645596a64848e26bb0e245b255a2365dcdc89c8d722ec97226ab242c9988972ac8da4eb574851861a3d2f330a33792e559972711a27a26235465352d4aaee32f3)))))))))))))
(br 79
(br 97
(br 123
(br 92
(br 84
(k 7 9 0x23e48d0790ba44b62e45c968da46c861ef512347d29129389cb3187bf447cfb4b91a48c3acbb39247295088dbac46d1f2ed648fbfe82174bd236430520e368eb559411573d4152d27a8d8b8ab0ba36a5c1d6a19651f9e8ebaaa364311)
(br 75
(k 6 8 0x292299e68d0ab3eccec528a3d5f7432022ae3e1c5d23f88d21e82bae860be8d1f4ab62c8421e829c6860ab989f70f47dfae5)
(k 7 13 0x234ab4044693620e6f62c1447e4683bf448d1b171fa3c956e5089628e52f49b3f41c54b7ec3cf24194241497c3c8b887d4487d0e4273468fd315568b11a7e97a728e55288d7584194375c3c449d70520a5851f8bbec46aaeba222ab1d705a5844c1411305ab9218da0c44aae727f08ea2e137079093eba26e96b5)))
(br 84
(br 80
(k 6 10 0x5346a0e2ef505d45e7af92da0e33f9e93f24d231d6ff4699b052468388dcc5f2fd0ce398973ac4c4ff9691b58df664936921d64c5f31b25307418f92b655bacada5ce30d)
(br 98
(k 7 9 0x52c7ea227ac6c8da22fb1eb05111416b61eb17415117da5c2a30db6a224852325f0d1f311ac923485ea43c97c344b4fdaba5f1198aac38a620da4f4e3317c8914860a294910719ea5b318886d204831f22ae3e96a2213cff989c438a461ac9)
(k 7 9 0x4350721a7ac149192f868989c622ab1d24c4989c61ab50512367dcb5053f882bac88a0a4c4f596a1afb4b87fcc5054344ed170e97da1e63114690f14192c14b593197c342464a8688d4b52f98c455689)))
(br 94
(k 7 11 0x1013ec80a3448aac80880c8c42c1ce2b508518475a460a10f759c450d0f759fcfd3c91a0f23891aeb55a5419a9b8287119a7f3c9111c492a1a809fc42a6d563351a8908ea24914584d62285245f61feacc150d14591a0f114682163b2313a42be482a1a8e88588a2556c5)
(br 90
(k 6 8 0x80a94f9097908eb25e1a9a9c41f64250880c8ca3a4707388a104f369c6963a43ed421ff3141ce30d4299a9b)
(br 82
(k 7 14 0x831f67926280b24809f626b016484ee2280cd5067f0fe8d0614b88325c21341445019abec45d3580b24fe1030926a05964cf62f110309f73d8b9231f7179ac051a4053b2031b202fb7ea547da6c4188bc248bc451a22efb4b89dc448489788c5c4f62e8dbe592c50957e879c760211a62bd42366b018b8c53f5f2a1)
(br 98
(k 7 9 0x3e441a348910d5083e66e6144a2c1c4da1c5f244a74524774de42424f54c4da47511435122131f2233709d262fdabc8df28504d4c8534a8308ba37892d04da53449474cd3f1dd3711748ca77f0c97c9218e92d43c8d88dace297)
(k 6 10 0x7c9013a6469926a4688894180cd53a4042760286cd59289122848fd7a9172231f4359a4487126c8fbf5f244471235d61046110d649c48d122fd4ba5448505435d69190d4d8f99a891be5faa1)))))))
(br 135
(br 131
(k 7 11 0x2028ca2c94a4aeb0cd425e63351d1f72f7e91b2ec46952eb82cfc5088aa7b195c846ae576464a9658bb11648d2f5da1343466021051154590539a3573431055caa45cc65d72119632ccd2129591a5e2543894298cbdf62a519474a1c15d70d)
(br 75
(br 74
(k 7 11 0x7fa52bb22214ae50e25cc2652fb0e27a8717eaac7a888c15fa0befd5587e98a5f5d905425d7570b33993544444612bb111559d6b3318fb3acbb0ea44488a34fd3c84ed64f519288c24e2ab2f88bbec45e12bb0c54491a274648fd88c24e2ab29d0ca0a1247dfa2cf4352e321c5564b53f2cf095dbcc7e98a1fab94180e329a590d9190995bf4a6cb)
(br 101
(k 6 10 0x1192324a4feb91121eb3d38aac3d53a0e2f55488bbd5010ba3e91af35cc8405198bd5123e942cd18a3150d3887e91a62dc5170fa6291b210fae55c8b9224a11fa949c55305)
(br 85
(k 6 8 0xfd3d50509920a90a74e2b30f24d47912394a23051e67ac84e2b91e614c5666af3438c51019190164a23433ce0a89)
(br 140
(k 6 9 0x5cb947d89d175e7350fd508fd5c9414d5e6791fa7f8b95d9f650dd62e4fb2ede73d1767589ba84b97f83e91ab90fabb79c8440512404ff3ad42cd)
(k 7 14 0x45d352ea22fb062cfcfa44aec7e8fb628c522462a0c3acbb25a52e6a98bed0e3ce7a4aceb829c6da1f666a242a60a7da841b51a54942f51767a8f5425f64acbb82b166e257571674380879cf484a028d3f44d5f6870f3a19523d5013cd1a62c84a183988b424e23cd0e563f4c55d8a925a90d0dd7055cdc422482ae4a60a6892cc29ae4419e5f650dd67f)))))
(br 139
(br 117
(k 7 10 0x7d8952e5eb2f21a1eb419e909988b91727312a5caeea28d21a1572520ccb7a87f11b214bd72172fb4241c6a290bd446c352b3525e5087acbc4467b055c890a0a831eb2f65aa42a4cdb192f29acd9587acbc670f59791c92885274794aa3ea719)
(br 125
(k 6 8 0xbb2cc5d8e6a50c58a85da554a1fca79cd673d15d544ba4054a0cf0d2a30164a224c4a8c6c529cdeb2f)
(br 122
(k 7 11 0x29441a32a9079599315483ccf45351698cbd4b2b0f21e4a13147f598792554a4c4419432154c6c0f246cbd4a0ce8d32552cb2623383face6a2cc89648669526791aac23cb911a3ca54da19a43a344c59ac9448b92554abb)
(k 7 11 0x20ab94652b11ebb15245b2c84a2a8c85ccc4336630908d28663159a8cb7f89ea63154251952bcc1fe62117190b58d9567f9c859cd47f2464d66219250cf54a8b3084be621e56652cac4a8a1988b51e56652c6ce61168d1fe2a29b196686d0919fcf27d10e8d14a9515198a12334f24c5922368746a2446a3d7701))))
(br 67
(k 7 14 0x649567f192bb0b93148921a72a34a1978e58e836912ab18a1b5721fc84a02bb44a34a19a846c042357244bece588836a1a72bed0164cc45c9ca2e66a0a19aae5fa1428b13746aac5c91ebb809314f53526b377dc54192851e6362844bd37649fdf62147f55acc232e51eb3526b0db68c92ccab07f448e2bd2a64a3247f156509c40e32d425765ea352aeb)
(br 155
(br 51
(k 6 9 0xc51ca3ce4266cc43fd053ed72465355098b15236958a97d862af4a98299a891358d91b809311159a9e5f6b3)
(k 7 11 0x3fe2b211fe7991590c6472aa63fd01a58f595cbc2adea153712f5fe1cb31799740ff3ce9719528a19712f632ff8a9e472a7e50cc58ac149091582905a18b925ec50bd9ac0484bce96455963d49aa42f3416362a43cd2d15395f60f28920c79aac82872a25e71b0a54abec225159a9cacb2b9fc3ca42829e648505628a54a88ac8482a3679b14958cd9aa248ebb))
(k 7 13 0x4d4fd4641e576951facd1237aa02172a975c84599193e91262875c64f5257051d63cd673d38854bd64a1fa82a844d65691aad96464f3036a3656fd26af508d1e4ab7e8ab7a91579cf47a88d79c8444891cadfa62c157217250c8ccb16690c6c1432f7e8b9284b51e66a8ccae022d4a11d65aaf42f91eab05ecbc4f4e2ab9a9fa8c9e42adea48e024d5d7212027595665b368e67))))))
(br 131
(br 117
(k 7 11 0x2d50532486bec868b941642972224243ee7b111f62f49596ba5058b8253434bae4c9173059089510e4abec255770586a34285924550d3a5f624a891214693f484bab9064cf62e8da5290a1aa182aa42e93a668712544ab3420d4274aa67e29420e7eff1f6468a94191f4bc449e87120e7e96a12c98b8a10e21c54240ad48da6620e7ea986864c5c5ccbc8fa5e9fbfe4319)
(br 93
(br 75
(k 6 9 0x86a35192323888d829234b480a868d07f9c51a3fcfb1990ae442482a03214351a11196a12638c9fa9504abfe0a4149687125a9184a561a255f20fa1f57218d2aff040a565a91ba642c5)
(br 100
(k 6 8 0x12a8c9174858b370c5256124860b2311b449094a83ea6c91a36430110d4d91257d2362896c8d2af921a848f92630d8d92f212954167efb)
(k 7 11 0x25a4dbec90888a24888e2955ec64af896a67174fc799ff219b890c05111550d6484cec59bbfe0a4850912afd084a562e19a84a54b990c064621a8ba0b1b12a82cfdf68d202206323ece21f498ba42b6e991c8448e43011d27f90d3a521919c5363a497a0b171433a66e414e991c8572b5)))
(br 141
(k 7 10 0x7e952832028283792d64c15f35f08d669fa314a97c8c52a5d3231d248a62254a3a84b9142a927bec335d23a4749f3455084db342a646e95a87cabe4995f378e991d160a2f529247058ca2c2d48d4659a143171530574850aa5f21d3293e47cc14de214cd15574aa4435d3193f64620a8bc544166e2865298a1448cc982aa5f667)
(br 75
(k 6 10 0x334e914305173211d35b242828a1668a574c647c9facb14224a94a33093f52a1bc933fe0a42454c5454c65d2fb0c52a482be68a414cd8c8a133495232466027eae43350579aa59733)
(k 7 10 0x404869f2242f94566e404fd91a8445e022027fd6e424065e4059ab506fac84dc04f3a78629fa6f48e5e284b94068a284336425ec050d2e5ff0521a5e9054be2a5485ec059b19106484cd24254ba66e1532133438952e95a814274d14de4ddff7b0c25491574915485ff5b8282e8f2ff1157fc148a952e908937861419371fe8350b36333f)))))
(br 127
(br 75
(br 93
(k 6 11 0xe926a8cb348c92122e1c6e3353f519338468e3353f42347d90c65e60fb053a4a6b91d282896a32e9112484fb0533896ba43ec14a6c52324b52126e9fc65170fe31c7ca695)
(k 7 10 0x19b1941543121414cf331d2668388baa919a82bf43ce6e50e7f195089094b22f573ccf3195ca2c3cd2a3cd09153197481e47d1c573433ce0a1e70925a828798acdd1fa5bec5c9178c8388c6a1254464c682ae68626a8cae4ceeb))
(br 117
(k 7 11 0xb52a44850d468b59aa326726a214b58c85539552398952e52f32cfe23323338b52428d2a68e16a64c7c82c8c9ac66ae771114250516a23c955dc351a13d82b2d5232c5cad447bee6a2e483172671394fdf64e5068f19a56d571073f54b2e3317)
(br 93
(k 7 11 0xb94644cb24fb21a64a321d3197d9212430508d2f63223602415124157323ab99c18ac92d6ae799194cc3162a9a911455ca2d45c9e48aa36435723890a2a8d20305121455325a9e422a815a9154151ab919224282c551ac511a6488ea2b4140472c460a8933cdc338b57991920305314b910182882a3572679183e97225a674491f05255f717)
(k 6 8 0x829213368e48e2e3cc8aa43571429089b2a60a679b8466466719632e4717105509153c87d0678ca859a1730916a50c84339971974cde7e8b))))
(br 117
(br 140
(k 6 9 0xcd13f3a51e394a92ed391772d97bec284a250551173395162216a7d2243fa54549c44295266a8593051d24d49dab9351d2810b34ab24a54b864a3d7709)
(k 7 12 0x24a892562305172fb1053d5124ab2446d314b48dc345cc45f64353d27a86c460a3a44ac8d058491543448dd3092a305afa34192cb27aa17c88aa4a9eba42e6232f7d92124b511d25cc4450b260aa90c94844b88f558715aba61211e8dcf4235722d51e4fe36e911b4b5ea25b5b88cbdf735))
(br 93
(k 7 12 0x1562552f3512ea51219192355866c252e3349542592f508d12b35a0852a6b375a92122446a564623622a8d66a2490a3684a559248432523335125287d4bcce33010ab15f3fb252a12a25646ab27a4252ac962be480823602515c8972352a628ab25c8d88889029a5c913fa54c564c145c88ca5cc94a8954167e4162a2e497a0ac52a28c9e69aa565a1dc710e2c92e486a0a8907f18d9246a5636fb)
(br 141
(k 7 10 0x4a9723c94b0124611b23809f2a103fc8c3fa96027cad4908a97a87f19b5111a3f99b5f80b2450aa27287f1514f4f28d808c52a43a4c58aa468d20279888c518a4fd42a964c141c44f9a91a5485a879449425ccd4508829d28d44aa48a94264b14ce1d23a506892d42366ab911564acc808f24a93d74a94fefb)
(k 7 12 0x3e433a862e9433d59305062c25ea485f2cb08ad0e0a0a54d6727294d311e6f50a54d4a76374bec425ea14262c85f218a509eac982a2c284c919aab7a85599291cd48a94a909159799a8d19b19808f5314648711e5573d7c90123262952c94460a0c6f53e47c9eb3d3350518a324a520ab97a935809e68b2ae2e4c5339e6ab0c5435ea314a97c817d568d27a66c66020e254b251182b2d2f33))))))))
(br 93
(br 115
(br 92
(br 132
(k 7 12 0x9b12a82c648fa0e91a868c8818e9fb491192c495b399a82c5c94a4a8c9114692566840c14cd8ec0c4a87fa5d1a0f21752a3ea5c9b16a969c41ad2e8da18cd19a7d12e8d8cc841351d334f23f4cd0fb4b975024751946c2ed9c3c96d3fd412ed2c98b35120ba1f72d3f4c2971e52a2434f5b433bfd1b35)
(br 126
(k 6 10 0x10306747519b18894d636968672631b40cfa11246cd418d623fe0b2b37ccc416c623f59414ce4d488a0b2b968914c636fb)
(br 130
(k 7 10 0x2423149b8e9330f3172d6768111b4668a204b19d8c526e3a2a48d23ac590d1c549031bc54975228091f46c62c75021524cd1b4310730b16435907d599218388bc1d9b110b5235524741ee572d20f21628cd3ee32ff)
(k 7 10 0xc54752123aff0b590c1c5060e4ed3592c0c7f853e7a66c5cb1a3609610d0e31d0cf27d8195d23429f3195a2f2d7dc444ce322333543c41e7a26e3b03484f20f25d0f281a431d1d2909b4254144d73d999071b6428da88a7c5c7fc641fc9b3cc74408fa46c867f01))))
(br 77
(br 131
(br 159
(k 7 10 0x710b5259b409731474da494a0cc474c24b2770fb4250a459921c48087174a156a4348ec84f25f1d2071b6af43a4e2b52c496475217f8ff474952c4cd19b3b6499c4643cc75217f8950f299262fb079808b12461a909f59263)
(k 7 10 0xcf092d445a2a0e28b2d65a505253ecb58daf491a52146622633b8a88b2d65a4ec47cff4b849094c6370d23650c5a8b24dc71404a34b3f846cc44aa4acdabc84a399288886ca6128e9290819ec745287d2c4cd64c967703))
(br 141
(k 6 10 0x3a682929258e852c96770306292b49a0bf444a1a2264a244818ec144350e435624fd3574bec8c8a5929d22366a908476db3f47e1b09)
(br 129
(k 6 8 0x9fb349087992cec8a99a234cd84909213194951d9f8909f52519a46c26766712127f256693f8e83cacc92a3aa54fe1343)
(k 7 11 0x92c248c9154c6420f3150bf219d91d20b1526321043cc62a0fb154c6433b33bfc426861668aa7f0513284bf417a873a662fb3389fc142d6924167f1579c7c17e1a2430d09590ba4ce7d8e90514c96a8c92b21808b133469a55fa2425be1a8ea921ac244e99f98c5f4cd0c7499a4a96227f0d095809d3214c99e12404a4c25e723))))
(br 98
(k 7 11 0x611053f4c289192991d206f448ef251023ccde5f82a4443a22255fa40cfb74a9440922454468ab514c833bec9926e293334dcbf0525ae944895c149ea7e5f22a839194451533cdc839a6234cf213e847cfb86a1c438fa96c8496ba4e208ca22537dcb486a3288a424449fc84fa6721a8cb4d2aff)
(br 74
(br 132
(k 7 14 0x2c4cd24aa689ab261a4354950e5a7121a528cd0c2a53c87d25aa53352e7f0712c497a6810e39d9ee281484338e630ac65a2047115618d2eb18699b1926a4a53b8690d55bf41e8f20e248d34f64488722e7d4b90f45c7323e5364240646929f56617c5d24a6152b4c4386121d1214d11404809854a8d)
(k 6 10 0x40c3cc044ce32fd119649071cc7d2951a4d44fdf7193c80f6369f643014641b6430d69bfc3fd07888648ff3c9fe1a2224ed6330c0cff8c88144488c6dfacd))
(k 7 12 0x26abd1fa911d28290f0910d26a8091f86d650e2a5464b5191335ec060a2a5d2ff2024960611a7ec0696445093f41ff373587fcdcc319494476064748d8bc05465343fc75d2a510d4c486a134909acc6133713b9b90e64c94fe4687f435fa4c440cfd5ed0632cd0f234cc94c83a56285264389328716a588a69c6327e890a6486a6292ac5a67d848e92247d112fd27a748897eb4d4ab3)))))
(br 127
(br 75
(br 98
(br 92
(k 6 9 0x7d21e90c5c8ea428c8a38a92182cfc486322248d1f48aa7e99a044695d3ec860a672423786321c40c15f61c50505346c84368c2958bcb44d696749110f6918287d2364309)
(k 7 12 0x18499294184751b66e91096a129acdd0e8920a908186ba40881266426712133a8c3388ba075d84899909ae6e7d13d28d213e8a33a496884cdc88cce07054497c488fa0d67d909094b5d23ecd321e6490746c2441df68b88d84cb50e711f6308872054a414fd25b0d4888ba3f4144440c6482c84fa117a0a42529074398446a5a711fa8687196a461295))
(br 92
(k 7 11 0x45c8bc741e4fa5ac849091f8bcb48b91780a1245e221f46b2067110f4b4e25390a3427a5f3c94b33512424794b52a2249505d2896a4de5a533f83ecda790a72d2d4e23ed032545ad5c4869a4c4fb8b94c1032129bcd1b3512a1e657474fa55c7b3ce1e22f1f25afb7a88124229cac8bc451b190819f4ce969ca2355511b3110e66a0a7d45898cd49d94982cae12fd)
(k 7 11 0x1018291a7e9a67d1a63691720b1f46a1c69919a58d382b2486a6a7ea3280b348f9f61ae123e91f11f8bcb4a60ce408e27d4683ca5a3186114d1aa5212cd9a841cfa868f53363f1725afb0e28790746c26321f486c25fa1f47b1f69094d8f886a447d8b94da695)))
(br 105
(br 74
(k 5 6 0xf9132848bd3ec8c212f9909093ee32870a51ec7a3e50e21a7dbe4cf17)
(br 68
(k 5 8 0xfb2f21a809ea404918bc149ba1e4349dcc5378a9098ca2e22b310fa7dc347dc665e87)
(k 7 11 0x1092c49998a1c0f243a64b1908b18690d4c62e7d1960e3194dcae1f438c34848a53e890a2a6d4cb2d0e0e28d2030517a549154ca1c4356a07d91a2b014c9e41c4909f662b133a6c909f246426642f5a39093ec7d1ea1b51d4550f80a650e8f0fa1cc9b09e7d90917828672644ca3c26f150674ccc6427d22e2f93b4bc46a433745e2a4cc7dcbdf222f2d3d9c50ec5)))
(br 90
(k 7 11 0x4342fba41ec6d8b921838add1c7dc1cbf191355461a4352143d07748368f7471d71729645d3f7dc1e327111741d1a45c90c1e33010909630d3a451e32710e91f50d91c04ce1f4e92430112f464ae484fe465f63945e89f21919c60e242588792c4e31920a485553ecf3019ba6c464fa1e4e93884653d909c49ea0a519f5022040818c99e0f211c51a0e27f06d33921839e419e6a8290790a3536b9)
(br 100
(br 98
(k 7 11 0x11d4350f33222a0c5428337b188acde060718add6661bc8aa628e8fb379099c829054f6228e882c5e1e4760651531474289f6435106f1f69a9d9320ce37cccfb82882a447d8bcfc535053788d196912048f2247106d4894a958bcb42427d4353243522243371c51a5748d43438cb52b09)
(k 7 12 0xf94b480c542651a3ec7d1d0439332f4692b0d08f7aaa48088ea2ef5388f509b23643013e88ea2ef521f0144848ef317424919f491c7c8bbec4c9f648d073ea6c83888c1cc6439014c8a547c7d11f0f203233ee2e8d4ad4483889254c64843ea2d0e27f077d87d0faa520e8d1232b89fc360e958483e9523ad1a8f10166a24369454f52d388a525b0722484a5a713185294c7d46a562f19))
(br 70
(br 131
(k 7 10 0x26462a025cccc80899c36223963e1f4c52e6434b12a5c917484fa4858b370b9908b1c862e14d90d2e131920282a1a9684ac34e57e8cd25612314cd1329b2e41fc674c97252e32629f643231193e90d464e221b5129238c65124cc8aa333f11138cb5096293f5c84650938d448bc452afb)
(br 67
(k 7 9 0x99c444ce1aeb07d5c8909f58a80c543ae421733745a2e47ca498b3784c6418a999b9094651522a98cd521798712550147c3c4649bcc4f9969119987145c5c91219d8b378a886a3271255d622af323e1efb)
(br 139
(k 7 10 0x1327d2323adf6119909f4cd87a3c4059a8906b87a321b43ec8d19908534a70f0fb1966890c660ab9112528a5878544cd4c8fa679184d67f0128a96c447a8fa5cd45f6950678a88ac151212d82840a43058a99c6d5c851c15220d73d28d4ac5)
(br 155
(k 7 11 0x8b17a72a427d18a44a648491f48e0a8c8b990bcc8a8b982841516b92427da0b2c4fd095c98a1ea8ca6cc523290ae495368659f49da0ab90fac58a86b18d3b5295c4c92a22c88bec88b14415094c63e3162a31642994d84558a893e90922a486131921288a2afb07d1462a31488a033344c157267)
(k 6 8 0x133066a0ab945875dd5333e87140466a245461a954cc8c1c521878fb29632445212131912d8c8bd88beccf47)))))
(br 60
(k 7 10 0x892544050d4f62e224a59bc3cfb0994390d838951f66e10190a1a99a893d20f2d435f69b1322f4994791214b174a855cff1721d722f45894a9b2244c9e65e8a58ba548a88745e5ab97dcd48e99a20e8f294b9254fa51d3741e12224b92541f5724a9963ac7a8e33f47c3e2e41c83a6c4aa9445d0796ae48392a44af5f719)
(k 7 9 0x8fa6cc50b9a697b194dc3154611f1958c5c404f512266cdd1211eb12243eae6321cab97e84499c4fde62659617a8933cdd362244ad3d659220f68125a895cc5c2427d4c90228d222224d9726744cdd8b05)))))))
(br 131
(br 100
(br 117
(k 6 9 0x2a45a91a58c64728e565897a6e4a40c38a4b174845a91ae58c9f47288bd464a414cd0fb72cbd178ca244849b82a121f69b0fb8bcf6223ec84cec4b93f7dc5e3295)
(k 7 10 0x25a92be48a91b9ec04448fa484f927e7c9ca237234be1afb4dcc48c8a520690a6e031d11910e58c34e210d94a46fb3e8464fa91c86023e5216284ee4b5d1f646d352d1023896248c352b0924226e064864646c3fa333f2bf039d8952131912a44a362ecd))
(br 90
(k 7 11 0x711623ce42749f41c502eb0813ea32cd0816694a1f497bace23a47d334eb102a58cacc7d8b13e8eb25efb388949c5d24054a1f472909869c490886c2521a4886c24e2e917a7c909728bd90c06469b090c051a3a4668f3192a49b20a8da383ae8222e9dcf51d809e494ba54a19a82c5c504f28292d74b9494a0b219188d22a8c82c9fc8d80cbc48e2e79c8480a2a3fb341f45f9d91975c1502b9)
(br 75
(k 7 12 0x62a449191a7eb34a505d1f572102b929632424b1335051724ac8dfa294b91d22e64309243236297c4682352d88c24424b18cc74e23e58a314475093898a8119b111094aa962e2043e92aa579a1c62862a447d8487d224956688ca54c552905465492131740ca1881296327e9053eb95733b2764ee86224952e51a4ec12ab123eb98bc4423e958ba9632eb)
(br 70
(k 7 12 0x48c919f421c9793ce2fb1f24be1a91a644550f4fc3ed12e597845ce530a247d43810f19449194a984465ca7d9da9438901484fa44843a254a4858a1211c646732b288a1c9b1024048c90f4130a952b091124a845e8b114150f09590c8e02cd12186a3222490a0a7d6590911786bed19389051f70d1f7194abac8b9211c51619a82c8d03105919e6465d7213e888a5f0322a444eb82c5df6b9)
(k 7 10 0x42443532eb2124591d4a521444fab921a21b117595d4b572fb0eb334a5448cd1f6eb4a88b45c75c3c91a5afb5c8cd07d5c9d70f172fba89fc5c8fa1d24aa05234c90d24a88a1aeb25ab97da6c424eb33445dd67d588cd5e93345d0947c30acc91903889f44465afb5c8a2a7a96bed4b19)))))
(br 139
(br 117
(br 140
(k 7 11 0x14a591f442562710b5234fa0de54bd69292864aa4b50c97aa127dac4e28f087468a3648fb4bd4a66a242a464a3dea2c4e2414cd44b2c484f53ee5a484b13699a414a6bec72a12973e9053d49e9c43ec851ab913d879f620466c44a54b8cd5581c6132d1b4cd25e47840bec97339f592444535027d1851a95)
(br 84
(k 5 7 0x9ebec7da0b0d1f664bd464b2c828f546a247a9f62360ab9)
(k 7 12 0x7c9927a90586888c164a8912343cfb3c83d50592a7a7d47cfb64a5484896c45f6b910d44864a3ce24348789137bd5960e2f54352a1f6f55c90510f110e265cc47d8fb88a1282ae45c9294b53d19b31658614abd6be8d10f9297211b3112b0d8485c9572d172156b14852b23212c904fe42959189595c3dea1c4869ea8f08d2a94a97a247aa54456ce97ae5f735)))
(br 122
(br 100
(k 7 11 0x972247c8fa39d4446c049689784a4425a8912d44a34c246444a360231522a312e2554a254254fb1959ac42360211a4abe65a294b38d843a5c658591e52aa518ab387cf423295808951f5620fa2ea54c548c142147d59941245014488c85946c052acd)
(br 70
(k 7 11 0x1019b9214c61e7d9213347337dac4b84abedf2087a0c1498b3513472422e48966cd446cd690a0a4a99a314b92552112acda78c5334389124aa6448532629f676405211dc71254e7232023ec254c32d518629724acb67aa5)
(k 7 9 0x52a8c8cac42c632264b90da91a458b051f69185cc8c9e9f6a53f85c9fc258e69514a58bee6a19ab9246b129632790e254854c1512246cd1c52a2258a1bc82a249da1e90a123153b96c8d72ab0fa588919fd196686d25a4d4fe4b4e25d5c8919f4b924691628b925a3c9094b4fe953154a97)))
(br 92
(k 7 11 0xb546425d03052622ac66a344698b3729a46a3b1984bcc255565a8e542444aac53e1e7923b050b34095157cfab53f91d1b44ab343790e25e767d8c92341482de4a791b9dcdc36c84174fa8746c0480a2a23446c465e1bd2311b11828e5232b198846c043ec569efb)
(k 7 11 0x464f31a65e8d3648d348c04798897d843a340c33d69a547d9a64f592c57c83ecf444a342468d4a8fa11a951f67b3b0894d5928cc7602a50fa2550d10543b15f208d3ecc446b14528a5438e7197993711ac9464a68a546a1a9512a48ca6c6491a9ad33ec8603092121519dad487a0a64a243c87942592950fa295234a93b21c8da8a8ab25128d16691884a944a91284b250e2667908f64cfd099dc6602cd))))
(br 117
(k 7 10 0x21c9721b4708d11a6d2190d2ad4424a77a98779790da39e4748b59ea1a27ea992c1424a791dea650ccba38a3d052582837ae44b4773fb2c4ca5646f50a1d1e221e52d05e9e52d3bc465efb0b92564626b43439312351910d2e49591d0c5ccd52e1563c8954761a9ad0c485724aa368f09)
(br 67
(k 7 13 0x444809ea849f7350d38190d4dc84a5455a06b97e87134c3898b0d4d469c843155186a43057a898a1b0926284c45f74708d4b4389e6224052d668b35645d325ea1ecb3264c54342cd1e3dcd61214a424794490932438b4c7959a2b4324a388fd5c9ec1f499424e292a3e3b532027e88cbf63a34c46c045ca1afb98cbc5c902166f50999b89992a2484b1425e129506d235161c56784ae66af3)
(br 167
(k 6 10 0xb92547a97d230c581a949aa06a982bcfc545317acd5e7372027a82e62284bec4858af512afda39091c4669295cbf6a6254ab0952e4e24851a254b99a92162bd40eb094abf64697)
(br 57
(k 5 11 0x710be90ae4849ea95011b2f5ac04fb3ce628e9233cdea2cca516d9ad1e1277)
(k 7 11 0x47c8f236658b9334a597cdc4d5727e9f68e99a3ec3ca4a7dd4d23121a9a4b057a894c35212da316a735849dc47531979e642505474f34b89aa1a84bec4bbf68e26284891ba5057ab1498bf48d8c51163cae65e315e7371d25c8f33f63a668ab20ac934c9a9e5ea10d7e90562d1e12770717a9411728b12b66a0a4ac25fa47448e0a90bd50962a5eee5f)))))))))
(br 101
(br 92
(br 135
(br 75
(k 7 12 0x10526a1b55277bcc4fd096687ea060a3f4e94144fdd30938840c7479d64a1c26421e44adeae921272c143f4f59f8fd84b36ee1ea484e582d1c90a6a4cddef3b197c4164272a06145292ac389ca3164305918a90837ab1429bbe2e3a43a69b231fb2920672a470512bb88ef4c4c50816291a45ba6b63a52181c5c3c91aab2fd3c949218283fc250591947295231bd354262eeb)
(k 7 11 0x4d5fa7791a671177abac212ab314334f2ef20666a34ce22eef235d6910414e941c5dd62047b19aab0e97aa34cea9103978829ea83cbec61fa9aa0f23a79091ca90c1dd62427d425fe7f1fa464838b13a62f6b16282c8c74ae28cbcd062943f9de2c5fa7d5087fcdc7f9d64be2a81c5c79a6e1d4a79d71540e2ee9469071de8c9fa61107759177fc54839054a68e3ad4f8b90526b177fc0cf28b))
(br 139
(k 7 12 0x3d5010ef80a850522a45454d0556336321e60b03242455d241d013d4ff6683fd9a8d8c90140c8aa3281bfd421e4999bd1148cff82a2c62a624560a1231522282a2556a31fe4548d91854cc48d286321168d11aa982bac8290918af5090c8d1a33633010710de8d3cc166618af50a18cc067e0a1314e9a7cdc9ec641e50288c160611a3d5df2d1ca1ca5d2364266c645488b46c15d697)
(br 131
(k 7 10 0x66a2c3fc7c668fa246cd45a347587d72c14a3a461fb2947606415d620a91921a09f4fe0fa792c4629cb0522a2969681a1c3cd21379fe1ff2191b3516a10f348d052f90544503105a9cccf343899bbc1848ea46779f43bcfa53a5b9676415d697)
(k 7 10 0x3ad03262336468b22a0cf238da0281a84ab1232771999899c8e023ae224a4ab81a5c9183cc0e0a41482c0ceba0915050b34798ac8c1e487468a166c647588acde0705458c529a66ddc22b3781c1612ff))))
(br 88
(br 105
(k 7 10 0x1031317ea9474c2484bac1f4a5848869c4ad28a7d25420dd24a8318f33d2229cc34fb0575c5c2331d1113ecc5fa13731054a73198bbae1aef21a9d90d4387d3ae0a4c8ad2864ac653115d9d90f0d84856cc452a6311414509314394b1921e96a4625a9ccec96d4dd62447d9fc362eff)
(br 117
(k 7 13 0x4d953052131923244592ef0a911d7aa22efa3c3c2a61e2a5096490d828418df3322d098cc1c434f53c90913d42bd5920851e5eb0f1317ab25de3d4749eb053255221443dea40ce279036a2ce24ab2429af54293a1b4859c8851b49d5490e3d44293a36ba54a8310d14b3d42a843c88550b363317)
(br 81
(k 4 5 0xff2acc91fe206f58b992a5)
(k 7 12 0xf5285df2310a284793bcfa3f47abbd221fa77a32791357a9faab2859b0f1fe1ea66c3cff1ff173d8ff45d4a3243f59aa183c0c48e3286a221ea50a32a5818f34242330964bd47ac1452c0e2e4243bd921f52213d42953172fbd49b91d42477a3254bd62ea58791907ecde3a869928c854b2420ca15299b198bcfc2a62e3f4fa4884753d8cc5d4b0f7f8669e4669fe4da0c5293625291bf59a7fa860e8b))))
(br 86
(br 135
(k 7 10 0x72bcc4765e3c8e5254794ba94908979e54a09746c84bef51212966e338a514a7911a206d33ec84958bbfc1e47fc8483cbd164f47fc843952183cbcfa25e1241c974c886a06792061f479adc852f2562eeb1113c82ea2297223353f8f548501285de1fe614449ea229728552cd)
(br 127
(k 7 9 0x101484eb21a909234de2a4d4a966845c5c5299b412428bbe60648dd6a11219ba2e14b1721d4611590cdc979219ba1d1781845c451545ca1c25d6c9242425232133b3384cc851114a4c8a09e49d933213ec5490c266e28b1540c3c94a4e5153ea8c9526240c3c95c9d3ec862ed3)
(br 131
(k 6 10 0x4387952880bbd9a45dd69704c8de7f22d36454975284de2aef6688b45dd6a111d424fe1dea518b094b92f42606424778978bc45d6c9)
(k 7 12 0x8a92e21e071d2668d825e43238692f81bd425c7d88a0648e1aeb1012470d50b34326028190322ca310e62a5c3c946d38487ca06a1206c9202a318a4cdde9734d4a0612a5928b062984a964a8c1172f64c0c2a479192615182fcb42fc8e42977a8ef2ac81a859a0f59a8a577a5c57cef4ba8a2352b231ea153311f5f284b2425447d2f2184b4dd717))))
(k 7 9 0x22287a0e3e4e98b88bb4e76a50c98692112191ba505878e928d050be4652d52a5c9ea0a21a9151b262ef520620d46698d34cbfc40e3a133037a8971ea913361e07b50b4c1f2d362c249110e2f899b25462442faa4314be978784490e48b2606f53362eab))))
(br 105
(br 90
(br 117
(k 7 12 0x4241f5d21de1b053bc56864919455de7d262ad1dea12628c9314b61a7133838c3482c64a13bbfc414e21f32f102a3414fa7483c8c2a34bce95690d4552f1233fe1ab13a5431707d829252b612425d21ec8f28c56937712764cdff5b0e24daae1af7)
(br 127
(br 77
(k 6 10 0x277010ce38cdc4063a1d61a8c89eb9c97a7b378a93f3e49b90d585cf15909e43895b1ce7186886c8e030526227e718c89199c36b9e1ab12622b72123a718692348602f7)
(k 7 9 0x12147490c543090238c641ece2144fb20a7b9ecfb0d1311f63da2b334ecfb0108b9090d45d217c88bc74f63ec8b242f9162435ee7b3e88bc54f952a844c61227f1748e0248d3114b28a2c3deb6809ee422772139c1ee4251c5e2a19c4ec7b90c5ce6ad))
(k 7 12 0x1dc3ed67472027484cba55b171013a566e720a40c51ace2e214f92767cc0dee2629dc348ac0c415039dacdce7d22a8190d588425d30110d8dc14404b19294d909053a62a1019f9e63b0373817d7197c344d662435f23e48591c244350153486cc480c8c9e43491c050a2767b81c75ee9b23245df6849f2425ee22e73c74fb3e4f750850c5c73c0d093ddd2a5)))
(br 94
(br 117
(br 123
(k 6 11 0x7d0fa1f6911f51227b173ec51d2348c952b050911f5120e21e4fb3d0fb1f0e2fb0793ec955b1103fd1148a241bd229526c2152a7d998954edf6156891620864b4976b48a562f0d)
(k 7 9 0x125a38b321e5f110598fa6f92c140fb25889254ce1aef10e22a874492a454999f711568872675786bfc22285868793e837be492c44a4a722447d92c151208b58879908751e47d51bfc27b11a2a5efb568b12424f522f90c2589514a4b59ff3948c352b17))
(br 127
(k 7 12 0x20c95079254e7170f9405318ba3e3153190a2a9928a8c8611ee91214289cca62347933873a6f15519f4464e23e923163310a2589f4308e2485113c90d5897d5a1ee5126e792021e61a9144a2c39c872428a99c42cccfa4343dd123dce24f04d38a1c9887191ac51647c82c84404db1d1314050f154ca6c8c8ad4050d46662435190a5a1e63114492d45df227b114149ba8c9b89ab16224660298a1e2afb)
(k 6 11 0x86ac47ea02e70ef3dd8a09697a36ef236215570f13317598ef39c3dbdc28dfa81a0a22c5ad5b37a46889edeec5488b1048c0d1b82b9c80880a4b3f47c42cccf607192c150191bdd371d)))
(br 98
(br 127
(k 6 9 0x832e248505ad9ec5188cdac82a44a53dc5c4ea644b445cf7154389fcb5464fe0afb1f64541f52e8b9ec9b90886a221c44ccc6127b26dee0fb3b3ed46ad)
(br 122
(k 6 10 0x4dc4c95259957210be2945f9ba3a91ba44596655c14459f655a1c819232ccab9094643bbc17e1e4ccfb8691f484ab82838c35032ae3a22cab04daa6430512156c2646f7)
(k 7 12 0x2ae22f71de45df21f29ac45177b91139c0fee928e2a23288ba6064bc30a8c81a2b3d7cc5c8b9351f47ca6b251063dc5c92a2e4dc5f47e6afb88bde76a52067e88777821536ab7bc7490a0a748829f4a514ae98b8712249510a9b22e25e764d888a633b0e24cc8ce61851752ab5ef09)))
(br 86
(br 122
(k 5 8 0x25ca311d7f85599c55cde1f2f21e91a3a4749ca630f4c90f436667d89ac8e12f7)
(br 132
(k 6 10 0x3ec49642eb0978684b98c9990bfc2c5160be1e5664bc84a3808589473175c5c166790791f64ab181b9c368f64ad3b4b895a5c80c8c4c90d38cc4e644430d843e8b3315288bc7d2b10638cc5d6f7)
(k 7 11 0x404e708bbec4c5167da2e107170f23f8da39bee76f788a9428d218b820e7a4965f17156998837d8528593ecf5318bbde22eb2021f6421d721318484fa7dc34436667dc45159d921243154c9311ee909f41f642405ee51931435628b3ec5166220e7a0f2a38abae2eff)))
(br 89
(k 7 11 0x8747480c24829474a8ee4152f43bd455ea61f68797884cc4f51ea954968eeb0f95292543443c063a7587928e4ba544be0651e1e877abbc5584ecfb0110d80a561203ecee7af907c9f662fb528b12244f5f2a1109414f9b69de929f492a7a1768a1633d3e84ccde19c853ecf5f228e129575c5c2431d8189b8088ba545888ba764b4ac0e12e7)
(k 7 12 0x1013dd0a48a8421a914ac248188f2249517c44a1e1e43d0342484c34877bbd47b8879258bcb49d448f75087cc5c87a2e8fc252aeb26c434e721aef3e845e1a10d3dccd173ee0aff0fb033cf4fa7dc5e0aeb1f639e4a1ee7fa5e1b094a84bc3542b1))))))
(br 89
(br 117
(br 119
(k 7 10 0x45c8389ca5b0d8bb34838cd8b837a6a5cc5e5a9722eab107a98cd10794a82929e68e4b53d2f44e6a6478a11199a9e6ae282798db362f0f02326797c560e0a12062ecd8687d7cad48e89287da0c760e4752f28e19b4119b312ae8dcf62f0f7a852c9496c5c52c858392e7d8889887da08b525e5a1e4859ec5df2c9)
(br 139
(br 140
(k 7 11 0x6140c97a7a82ce437a8cb520a1f69a21e799e8589b45d96a5c50925448b52c4e220a849c5253e86d07f339f4a6c244252f2d4ab247489796d52571b59bc5c87958cd44ab25ea32511829252e464a560ecd)
(k 7 9 0x20a6f0fb1125a2860acd0de1bdea43e1243c1be5afb88ae44252a0cd4a9bc509f6da49682c910919af55584bbd65a4941e4ab3fae61e4245899a25f41254fef56488aa227499c514f27315a8a84a9fdeac91152f4f21d32d3fae5f735))
(br 131
(k 7 11 0xfa9707d4252ec920a97ad45c99212ac98490506f879117dae4254de12a713eb26a27f0a9925669be0a7d87d4947d8953784bce3253e9fcaf9f685648e9474649270524a74a2b2f5aa6c4247d25e1ae0ab538840ad64a3ec928e54fd334292e7d4252a25488c959a282889427d115979bc82a521f4e59da5c82ad488b357319)
(k 6 8 0x11e1dc84a5e860959aa3309abd4c8c85a9c48cc94b93b9250fefb43cbc445f6849051930924a849e68747))))
(br 135
(br 102
(k 7 11 0x1ec2850eab131494b984925142951fdeb3520e84a022ac1e4c99587f55c5deb192464048dcdc2846f2acce4ba568220e7327e9799841e464dde679256970614aaae12fd1e628e671414f52d3cc5cf62d52329e326af17098bd5018b9ce36ef)
(br 92
(k 6 9 0x48e360c3173d9e43ea2ea110e979311d34f8bbec1850eab0779e4ce464ef1de734096353cfeb520a439e640cc529e84bf65654d171faf37d8fd1c441472a1cba8910e3ca555697)
(k 7 10 0xef314404fb649fc8d95625c4b90aab62892c0c8dbbd921e67e9df1b52c7446443cd5f629a9a9ce8b9cc87808909d28514a444c9439fc731d21d3117da5d8b090958c8a3a466745dde4ac1e5deab4b84153d8bd3c8b9cc8d9f6873f83a5f6811f621592558fb4bd6c90bbd8af5)))
(br 115
(k 7 11 0x1573342455919314809025888182bf5f618b0541c445f72d1f6fd0e212b1f7ec26964047ec24809fb2b2027eaac83bee66b914a41572848a5a76b97e87eae5de25a5ea7eb909dccc8ccfd72fd7da8c8c8358f6c92944c96a9b8e9251f63da1d4307d5892b1910a9b8483dcfd091de475fa7914f95a2e848a89767620ac53f5f61b43c975569724a90a123bc9b8ead57303)
(br 119
(k 7 13 0x48e0e8b94126e91c5c8ba46736684ee4a26c30a1e828b9fc919cc80850c3491c04e6cd64879294474ce83ae480a0e2470d0e64d9239dc04cecd5ac6c4ec9dcdd9a5591924b11474f50f619d1b97a76cd6488aae4cd4756b03040b34b98da8c79a463cc8ac8d9a11740d92f513380a22464b581ae483a66cd9d95697)
(br 131
(br 75
(k 6 8 0x1cc2770307d256770964a1c84a327eb34254e643891c251113f3e91796c64409053e92d4252ac527691bf572fb)
(k 7 11 0x232c9439721f64759291a15364ed232469b246fd668b91f6508fb64a1c6496a284c92d48591a6cfe1f2c92328b9bc5ca2efb10147425602a52024ac25922d5723a4fd66c8ce71b1174659a4ec710cd9dc644054a1e65e0f23893e8e9b5a873202465ca889fc4da2e52e770924a4ec1ecfe87079afa6e031d23a3f8671cc7f9d92f23a88ced36cd6487f0e962c245aae5f703))
(br 129
(k 7 12 0x1090fb4bae4192334b92966f3b3585c8de88c14f63247a94280b3411250d066a88ae55620af50799aae5f67f0a37a93b1425a9ec9eaacfb5c93b0a14ec8e379ec4050a4a8b9284feab66c643d5f6172972ae323d4b9828f529592c5)
(k 7 13 0x415724659a079205d2b97d890c244f632b9156cd18af919a335920bab98c8872e58af599a5cada763cc2e50912f1d336664ee7f0112b64bd63225c7ab258a3d43162ab97da8c3d45c9eafb9a85a9ea829357dae4848a8be501529eac93f87a9fc42a8d8b1b)))))))
(br 92
(br 123
(k 7 12 0x11d18a8fc24849014248ebf68e4b4ef88cc447c30c76b245d093ec7d93b8fcfc8ea2e84cc4ba1372f3ccde2a445d533188a244851d9ba2e8f8534c62213129c4676970a962889152717e88b7787f2a27e99c3f8fd33d5e7605ad2e5e7f152674dc8c4a52d7a8a94844be42f587a121f76d828fb11a548a938c5ca0916ef054c95d28fc8622eb)
(br 135
(br 117
(k 6 8 0xef2a4710712566a11b3551cbe672621fc4597e5e3bca93d85f33c5c1bd124847dcd4e2242949c41b4e24851a792fa5c2a64a3a5318b96a26aa1a5e1277)
(br 75
(k 7 9 0x1749514c629dc29d3c09a4a984d6234469c4a61ac56909469c46d888424e253071299514b509394d7312ea1c18a774a92218b05448fd3c87793d2c66a3ccef2234390ab44d521848f25d388711ea38a43231f65a935486125d1597d9594592184c451a5f)
(k 7 10 0xb5117a7c54222751b5524a87daa43b8e21c521404beb54682b8f54166636aa47d95d84bf522670b5ab909a5a5e2246f22ab506d41905448dec619c829ea81c5e9e0da2e9850e7f088ba4b1b19150f2891b46710681c5e9e1e474962670e229f153ecf21c4ef58871235d3172f83f4e22f8db310791b48d9a87515f5ae9e8d88c550e8b)))
(br 115
(k 6 10 0x4462e26b179fa664651127f1f45d12a323e8b917809fa45d194cdf645c4c42e91ae98bcd612424fb88a5c4266a1d266cd49283c91a38ba66b170c27d8719d99a84c642459a518a1b18b538c767f03)
(br 119
(k 5 7 0x405112222d62a8ba8ceb043cbe2a8e9373ae224556b03)
(br 117
(k 6 10 0x1e48d1c66ae9464f51198f93512b2d235d309142445d248d118cc14889624651151a0a0f238cd4a9235d24648c9bc7acd438c465efb)
(k 7 11 0x1ea7dcb5151ea82895669d30914648e0a12e2362ae9247057d8cd1213a66b4f11a0da90a364648446ba66a9726a8ca8e033f19a519214f52e82a2228c9185d82a5dea25c0f3434bc644383c97c874ba3603330e94149dd1c808792347174cd67e405053ed41212728cdb18e4458e97dc462b03))))))
(br 102
(br 123
(k 6 9 0x58bd5011ea809b4951321866aad26695a1e1fcfd8ea2e45e46a111d43511998b12031d47d0d444da2f458cd6469b098c5dea4960a3a44d63e954962223e9b0615a89b58cd61aeb)
(k 7 13 0x192284a325e66f50fe46446d1d233267f012324067e2b4a18ac0c24637c64c97a9253d55a064c660a4d5092aeb1357993512a4355a50cfd1581b9c53e2a9f87aab65f1532540480a84ad1fa9533880c5c43a6aad3f92e3a4f51259aab4a111a8ca55d70f))
(br 100
(br 117
(k 7 13 0xa123c5697c4a6069a9c4275122128890f354855b2513538a32951221c55a5081555a4aa2afb4245692a2149558bd66a28552214891524753d42a8438a56331715a50838ab4959a8a154bdc2b4a19793b478568ad9ec5c98bde224c4a1a468bbd61e276a18f5a3c747acbe06ef)
(k 7 10 0x974550f22f0311681bbc22ce222dde45d8af707b9c55a25d2a43c47df298bdd8b09109878a97b8a11424e61af740dde9126c48a1221ca30a93150e97998970ad15a891b69a2b5f317818890e277a3c77a542b4c54595212a589dc62cf52e5f12e25e127d9168787887a1a25e2eef0e28491f7d8890a6978ba1deef5))
(br 98
(k 7 10 0x1fa79ccc224fe4e916222894bc3c50861448710a6894bbdc79890d05057c8799d33126a48622978784a91238a5c45e6a88cc49a87ecee22f97bc2425e664245066b177b8890e2978788ba8c283338ba5c749f682a4303071459235486f4d490c8d2f0f2fbd40aa36a2499046c8e12852a5ee9b)
(k 7 11 0x81ab4184fe890e21ce8b1fa77c3c8b9ce77c0c7e9def744a442828921a81a448510d38ad5ee9b16a92854c960a125a3c45f63ed5a09188bed2a16b0d778f93ed31435050a998ba43f9454c51a77ab4469de958b888923251230d0e2ad122951257d842bee220df3386a6deeeb))))))))))
(br 115
(br 89
(br 92
(br 75
(br 93
(k 7 10 0x1fb1f43c8b89abf5058fa1e6f08bbed07a79073161e26b6d5063f111114650534d09212fd4293d20b2d3cac4476028491d82909246fda7884bcd0512d889fb4f3790918a4eda705063999f684bf63e3cc82b1484bf61e81)
(br 121
(k 6 11 0x40ad49b8085ad0d0b82cfc85842c9b2ae3b3f055d8d3b50e3aef80c9c1b64a8ea0b0f0be93a4610282cfe3efd1623f47d4985a97c9b4087ed2cab42e1f09)
(k 7 12 0x12621cd74b1fa82cac1cd02499254250e426af0b10e2d4c14250a53c5d3caac4451d81a122a420606c5256d382882cadfa41d0923afd0be4dc167e23a95bf44cc55cfe57058f9de1fa82cac829faab8799c20a931362fa067e212fd879271f53310255ad455c5ddf01)))
(br 67
(br 93
(k 6 8 0x25b2f47c42a3f090678f84499e5e6f0ba4092d41509212fd32a54445522a4fd8f89b3f4dea30de26cc53c8fd9684be23033f5a626cfd34e12a5)
(k 7 10 0x3ec77c04314a95583ca130b39c3c338c113667978339f5de1e46723a7eb04a987c0c28483888cbe063f5dea58e820ea1998958bbbe022942e9014266a8890952aac92a12a7c2e1ed31f63f493c76163f49b1fa96bee5e3ed091fa7daa63e266fd22e99c05dea3))
(k 7 10 0x8924c5a9265f07ea949b5d8931264dc760693cbc4b60a7e8409faa314620a815da6e131f0bb9791d23b17508a921654ad5270f1014a9360673da8439a542da4e1e2b617b2780a545aa6da626d7647d2f1773f1fa3f5e64057b271094ce02425e617b0115d80a1242d19425faf393a5480a127e87eaec2ee2e93c06663bcfd24e49c40d3e7f0b0a7cfe1656d1993c2485a4ed38ea15466f)))
(br 132
(br 93
(br 135
(k 5 7 0x1dc9aa1c939fa4850d43a644094a9a9924cc25a6b4369a543ce4e7e94320ea198d0e97)
(k 7 12 0x12149687031e7272424ee4a749f691a5c1ec5253274bcc3a50d26a8e4e6992740c93bcd367e9bc25632132265466f9388c9bd4a2c4ad1053a4b1339462031d2427d2b5e66f4dcfc7e88921d4a1fa874c8b10ce1f5466f0a52b69286a1d3634c7110d2b5629b15a5251286a1d2e1d41f8be810fd8892d3f481294ca64a1d2b1f))
(br 100
(k 7 11 0x163192420499b69ab18c8b113321929f443d0e49d174fe3a21c0e70b23b2721ed34cc84fb010794d9461472711f51a6d32136a31f44b9c5630d12e26d1e26681a1e8b43881a2c4da5d6225c8f11f4da1d46ad08593669c946dae84bd0d270e71934c7d8d3809b69a4665a22ca310e975684b9c49fa3e9b34e1a95)
(k 6 9 0x14a519366f14743e0a43dd2568ab1d290a648180a3c13cd3808934c487c956249437c05460de4bc6487a02d34a8a3254495471d1464652b013992543c4649587bcc5593587c050ec1)))
(br 82
(br 93
(k 7 9 0xfd3cc4da7f011f643de680887a2dfb311e7272228e88ac9df631489146997e8fd1332713f2665e9b8082932740c54fd1361373f93c05e66f23283919040bce2b277d915152495a7118185f2549892747432c7d03497e83c88e91d93d2493cd4ab2f07993c3e0287)
(k 7 10 0x10f21ee90873cd0210f0f08745bce621254ea0487cc483c75d21a62045945c74f323aa08ef98c3dfa10f0f2062ae1e9d34c7e95a1de878ea2e22c524a818a3988d310e8b5088f45c7d84d9a71d81a1e2203bc756b0310e2a87d24f1d3c9cc4393325e43c0e3a8b10309b37c9e5e1362564e6f9fa8e02c9))
(br 77
(br 147
(br 125
(k 6 9 0x3f45188f81897a0693191355d8a13c8a120456b25462b5d3151d2978e917a79a16a34bcde13520546bd47c042ee5e095c1a16a31772f378a33251f0d)
(k 7 12 0x22576fd2228ec0c2b5921471d25e4ea257b0108e9d48725e8eaf6062f60279c947e925073a7c34fd14197c044fe02f3379030d35ec051e43451c0425479808ae9e61ac9779f4496062ecc923c5d9bc64bbe1a19c504debb7e80ab415e9dea31ded30a34bcdebb80a6448606285210326428f3c946ef8692f3bc69946156d33ca3c748f63a51e26546145474f23ea8de62ecbd979be02b5))
(br 142
(k 7 11 0x29e91a0e3f63e9704860e7e92180dbe5e3f63ebb20a3f64623ca59bd0d484ef83b4c2f5d213a3c8798a9bda60df01099378799bd03055d86f414e94b80de812860a7ec7d0b51cfc51892a3e863bc4c96a8f9d9012032513ba7a4a67978b516a6f0be1ec92cbcde7912517b0137a8e7f03)
(k 6 10 0x1bcb113f64a5c455f685a0227efb40592a327e2f4b11f68890d64a1e5e4442257a588fa4cbf63e455230b1265fb1f20222228b148aa1a992c5fb2f37aec1628faedfa80864cbc8f3bc809be0ed3)))
(k 7 13 0x7e9de970978082e8fa9728d12c108192585a0277a0546bd01bd1138aec77b152e42cef51887a067145ab41c497b4c45bbe0613b81a4eef8094927b032929abf497c0582a10d3a58d3b5883a076b3cd161a76b858a30c6629fa69ab32f242f31fa69dad76182699ac629e68b101939fa698fd4158abb4089722d2626693c059299)))))
(br 93
(br 74
(br 127
(k 7 11 0x12d20323484528fb4112786a429922286bec4650d47cf62949ba3ec123290cfd4683c244264e22632435194b509202848618ca948191f49e1a909ee9a07ec2632b16088493b96c34459821d2a999c860e871098c9011f658c65114165629e5363ea323eb190891a4efb1274d55a4ec8758c261a97)
(br 132
(k 7 10 0x21b3b20e868d32769b48455c9e062ac86a5c2ad2e7115a4859a2c49986a6e7e5f20e8b8a689791bf61b1f14a224a55588d3f450e1a5f14386c9d2e45c8ca02a1cd49ac350f0f10221a810ca469328923e7b305461079dd6422e93c04f73520f111224591a26d3323569192772529a535d266c9c1ae928c830d36028fc5d4a7f)
(br 102
(k 6 7 0x41c8ca430309b0fea58188dc5c4d87f52c0df71113f8189f93c5f1fdf70d23286a222947d9de3646491a331143516fd)
(k 7 13 0x10303fc5d1981c048ca3efd20248e1a3e8fd27f194043f89fac4bf0d7d860c44fd22301097564c944488c064a8b85892d1e53f9797df70d489034648bc441e55a0ff179ec049588746e06fd52c9c829fa4850343890c1490c04628da4455b039292108752962a7c0cfa5154f07d4690f69921515273fc044093f4468b058b85f2234f24e7ec7c4b62e81a1c4388745d4a45d23939fdf6b9))))
(br 84
(br 92
(k 5 9 0x82ad41748d82896a8c2ad46fd3a5057d846c156a7f242819058b85160696c450511b81bf5f687)
(k 7 11 0xad2247d9dc7d9fc7d9d25f21a4356a27f192470d1d243c55f610e4c96b073f4588bd748993f844cd497c350efb98a6c3ec96c4412796bed471908798bf5121f6889fa8762898c551174a94519057481d5370d136e95a93f20b2d7d88295a5d10d4894ae9458e93145688aa0b216292149c568e32f4c61a991278c93125b358aa1afb21a10d4c4a31556a2d0eff))
(br 94
(br 77
(k 7 12 0x16a770cd4c5f65a90f1f12721b3f7d8855a97c4c8869d303415015a9fc25f0d7d90d819fa48d2f4fe0227f0527e97c0c40e9e28e7e22a90a2d3f40e5f018e84667f053f48cbec44c0d9a051cfe2a4be1afb162fd24693a7e49d2111236d4c8b1f73f97c06626f2069f8e923291ac516202588b19793fb59466f10d98a0e8aa1d322321c61b2d455f64c4588e30d21a38a42e9074a648937c056aff)
(k 6 9 0x434fecd31448aaca32021f7271f70d07f28caca1e4f0148828c7f48893cc50f0d26249cc548c543f9464d52743c05fead))
(br 129
(br 59
(k 6 10 0xe99fa5d72ab1275ca8c7e92f3ece99383a69a4b23aab3f91a11d5aa12ab2c693c5c875c8b1a4f2f3a58aa514aaf85287d434df5318e7e2e488a4a4551d9ca9423ac983a2a52ad65e9b)
(br 64
(k 7 10 0x25c334fea3084b34fe1fcd343a944d4fe0fe6b9e8994edd2c51d2438449fd4621ce928c7eac441612b54bae47f888a3a2662a83cbc51a5eff4390d2123caa6fb22c3a4c543676993f93710da9cfd1b12553cc58acbcde9b)
(k 7 10 0x3fce9334fea513d52b143153d5290e26ae98489e9d3111111c67b1526b0d7f9114d59aad0de1bd9a7f9073a4cd2c67e0de638d91d41c7f8e94352566c5458a2280a965e9b127438b924556127379fead4c91d162ff0fd58ae52e1d2871d2d31013a66a7f0e94b8809fb2f3a50eb911174b154a2e49910ea513b529fc264ce4550d97bfc588a4c34a7a3b2523b019791d8d9bd366d)))
(br 134
(k 7 13 0x24e45d8531544fecd0409fc7f9c59a9710909acd3f8873ba8cab3148090e0fe69a449aa1e126684bd22d37fab41be7e06384a5c37cfd6225f154fd323243353113f98cbdf64fe12b12024059258ad4ee13d4cc8d4f23683cfc264b191bfc4c992438fd58a3a20f6d3f59a2d4992c44c562877fcbd169b)
(k 6 11 0x97a0a80a0e3a4b17fa6c1fd4a1093fa959a4450108780c75090fb9ab355a6284bb348490566a8c1f6809fd461fcd34399aa53148291f3ed622033d2c469a1d4a097a191d809f67f51ae50317))))))
(br 85
(br 92
(br 119
(k 5 6 0x1464f61e11a4bc85a70122e87851cfc25e87278e8c125e42b5)
(br 94
(k 4 6 0x6994717069a261e203312ea1c565227f)
(k 7 11 0x97a949a9111f701529fca78b19fa5c19e1e45c234f780ad509528612d45ac3d8223a5293d3a66b1712549ca1c760274ad474c267e770a3206295ee69947170e987a3f093b87dcac69c5d031054249ac069e07980a943b974bf3f0f74269a3f5054267f1f1179388d222c5a788d1054d6871784c3d2e9510f4b83de62fb8881227f2ecfc88a2445d1f48a4288a5e0a0ce7b82fa3e9110b9c9227f9fbedfaa9)))
(br 102
(k 6 9 0x1b421e718693656a5c1c49ac0c38a42a9749212c4a9072259c61a12e7bc348ec0d3622d5ab50389fd6a1f622dfb310b52b29aa2ce3154792abd)
(br 94
(k 7 12 0x6295a80c54893042268230489acc74808ad4062a989825d20a405a67788b2547da0249cef8aab44783ee2a86cb48ad05052ea26b220212e1afb10b89a2e8e911ee0d344c541ee898ec34e913f8ea6226240e3a5664e7f44c056a9b)
(br 96
(k 7 10 0xfb08ecd50e1fc8f52c050920262c8447447c2512038cbe3a8b5082230136a3ca148846c043f4eea1117495273bb154b030a145a22284fd4448bc052227693c0409ac4d1a8b8a88b7ea8479a2221e8b7eb154aef)
(k 7 11 0x93bdca908f3693f3bc0c8e91d8692780bbc849d2a51528b90f34dde3bcf31e7154588792e69bbc12e8a9c55a1ed428b8e90d2a50321a81bed3640c459f614b43a830f7788b81c544c552476064c48b13187d05defd03f9860625dde1ef173ed523bc81c74476071345c454ac5)))))
(br 77
(br 94
(k 7 10 0x27f0540503202ef3fc48e2621c56a6280d75fe8b0ad7f9fa4748ea42ff8288148c0513ea8e2aff80a644752d929192e51d163317e88ea7281cfe0a20451ab62a20e4c68ea7c4c4a9ef232824e87b51c9e026f23a4760a2c438c761a48c1b5fe1fc7338c847f87f89c54478f7b889fbdd13adc9c49d1d37c0e02b5)
(br 90
(k 7 10 0x12324707123809017fc543fe5e22b2f89901918508a149c74899fe91c04272757fb24ef0d12f3791e1731d2b44d493478df01369152028e91d64c1c479fe9f9ecef0310315aff8aa0a2b4c986aa4292a18e84ca855a2c4649453b23a9c91d909d61a24e2662a7928c91923475329dc8602ef)
(k 7 9 0x1012461d5fe8b2a4899524344ee1b014ac0c508459e62280bbc1f5077787d4960641c7d1237fa2e1a12a25cee45c3486c0e12b111122e0644c9954b1480a0aa09017790710136d349d8818e8ad474fe7fc0e12b9)))
(br 81
(k 7 11 0xad21a569170ff3b89fc05030d2623fd1d868a5c5602ef3e8ef52ad4898a17fa2e226265fe8b923014a81f62a8cbfc0fb157fc05dec122a6090e1fa82a026f3bc4752780b05221f43ec04ad0692448a9f6024ab05febd0978281f4f73f8089706f80b041ec6f80c5d2a415522049127f013f57a04b90f1d99bf44764e8bc05deb9)
(k 7 10 0x1ff0d21b09284819de3bd0d08b869de7d7f892c0cef52ab48b93245891265fe0a97b9d29156888c0cef22a88aa54ac50fd848c520664a2cef2129552b04819fa808a98290520b1721218a53dd25f8bd5c4b62f07858ff10547c6f95a547ea02ef35880c5c20c919f9ff03202ef1058baa44052a2a50374ab4f6b9))))))
(br 119
(br 85
(br 67
(br 139
(br 123
(k 7 11 0x2224e61a914744c573010eb3061a9898a2f4f611d9ed4d1f0f26251ca57aa223e475c457a3d5115c898c4469cec3092f5b65cb44a91e1ea8928582658988a352c0498c457227287c458b41086a84899d941ad90d2b44884f4e92e8925a2a682c529898a144a90d36a443ac9e21aa51e23a7aa620db1d3d6b65b2629db4d96c9)
(br 135
(k 7 10 0x21b2721aeb3d4325ea4d4c986ac450cc17a95b2b67b26e98bcc5351d3d515b591d1675d454f3435cc847a8c92963a4347ab146498a8f7587b2628ebcc75a3c4791579b16b62e464bd4435931d07922dea8ea96873d)
(br 105
(k 6 9 0x2444b5514f65e254c529996c9127489ca2863a2862467b2764c34455215c9691345c942599e64f01)
(k 7 11 0x2b5f22f4c186cbcf31725e8f679c6415a80d8e5e2968679d04245411865e4f50179b249e911304cb316823cccb8c90d314f332d92971828e8f96290d476321830d4742b61ac596a8c8c9427c9ea12748cb61a4544e622f91470d5e8f90977a94786cb541629274b447e5a2b48927b39978793052d47be592eb))))
(br 146
(br 98
(k 6 7 0xeb43c504a587bcc938eb859273de26f910b969921831309798c761f0d1a687a4e4eca3a3a56c4def11)
(k 7 12 0x86c9c98ac44050d979134761e1e49d11e59b96063e47cab5465044a9232d12279274e57585191d21a9197889254c3276991d14189be48892d86badeebd21a164bd1b5224e887bd50152935101434a0c0e5e6f0755e93a49c6136c4512c1113758f94448e93b0113b4b9a70d9394b51d111eaf30b245a1b1d8790d24e89c445994349eb289c743f9224e852acc86a24c22b4b345cbe06c9))
(br 69
(br 98
(k 6 8 0x30a9622f713775c2c4e65ea394151dd6263477b8f3a5c4c4a531b5888c2d1da192d4c42a682fd296a7c55e70f)
(k 7 12 0x7acbe063aca5858f58792f53c7ea1b4789a84435ee22286cbc174eb508a52b4328ba38a85671d818eb3d45694350c761e43481a1aad10397a3aa189b24455114760613997b4d4b8993128711272f3139a1c761e0c11b5114565e8ec0d0f2069c9ef13a09111ea7bc4d0b0ad1b62a2b6421672f5063b032522cd312bf154b41ed666d888889ed6b22242e2b438e8aea731d26294a6b1579c3e9eb9))
(k 7 10 0x14b98bdd1f1f27589ccbc315fb4769848a3c3e672a37bc4c3d6528e860bd65f030c54b8c52522e63a9125ed61e46091d4c57a91478c11fc9779c3c4888897a913051e304c551836b04369824c5015ea4422b1d5c91162a8ea606d98a2a3f6334b146759a7130f5404db03978e507a9b61e7ca02c9146c5305e727))))
(br 75
(br 92
(k 7 10 0xb58f648d970f07b32e470103cd8c4a8f32787bcc4750b101a7c8dca12a3c963435690b0bf0f79a2c8ea422b490bce2a0d67bc8cf347602b51524442ce4f014a88ec3d115891d3d5110798aa1e93c067a4b43c9634c5ca174ad9bca0c8deb0f0a1c3cd39a8691e4d391c05119089194d98c0496c45ef17)
(br 82
(k 6 11 0x3ddeac10f587888a3a4ee2f017bb24649015aa6c1177b9b43de623247bc5e4e778088bbddeacb0f63c91f2228bbdd92ad117494928de45c44368f30164a545447ad04f24a9ee4455a3e44ac4592c5)
(br 77
(k 5 8 0x1114363e2c4f393b244eb04588cb56d0448c405e7274764258837c75eeb5)
(br 72
(k 6 8 0x1b445e4e951ea43512c10da132f524f0d0f745e1acb3887a8f58e88f86bdd124944f64a11f2d8bbd493c352ac9)
(k 7 10 0x1170f337893ace464b447c3e2ec10ad16280a564a4f44aa7b272d66591ef78bb2428c878918df0f8bc858a1d4f30c52262e5d6090124eb103cc3d2b3d6497c22ea322f2124648d1790c3c5187ac5e42ad628ad1ea1be229508b9e55a4ac84569eab11125a888a5521928d355c9da7a4f6ae8f8b9a592eb)))))
(br 59
(br 117
(br 90
(k 5 7 0x11921f1513164be4474e255c8f3dca39891748d830d)
(br 100
(k 6 9 0x1032424ac2d1123a7aa6481898a26227c845a8489b05eb41112224f2549214452a4453b25098bdd124a895314a613cb1ab741254505f2c513a8e88552a865e2a42e92d89a7a0c33d7ba951f17)
(k 7 11 0x45c9ca2ef925b150908f323a3c3486c74a0941a592a22ef522ea0956421174124255e631722f0d7bc3c27489222959288d22486a22958baf451d0345dea21a88d1c868a19cc5d06020a66d691a2f0d282b58858bbd61e050d1e2f0d72b04888445233dd170f206e5a08f51ef0f3962eb9)))
(br 92
(k 7 10 0x80c5491a630f444203375186d589ef1d24260a223f51d50a631304a9e5a6255461ea8e91d81ddc8792f476076311a4e53136a3b1345d044753d459113d513089a0a5b275184a91b21698f54753111d7ac4c80c9def1714681a1e2631d7282950b3d25e909ee938da8d26249eaa40c4994b27a1c7602b5)
(br 122
(k 7 10 0xf728c2f84b17d274c82fa2e824b490c3c294fe51c9c9894af78bb141327f87a062645487f52c5dee265a610d4a962286270f3dc4754b0345b2493a1e8191343c90c0d162243dcdaa52764a3dc4e8da92a832721a85193034c83f8a551c9e2ec1)
(k 7 10 0x60a7460bdc4eb4c648f749d316090144d31475a6991038c91d48c64cbc8e983033dc8eb4e1a18291d54918326da4197c3497a0648da632d237bc746992f7bcc602b52323de6222a8ea4ea38092708f93c0489a85822032723a93a270f1138ec0c44df222c958891722f2780bdd921fa3f51579a8cf722a87a067bc748a87f28e8213b11928f78bc9d8aa5))))
(br 63
(br 123
(br 139
(k 7 11 0x4c4c132443512508ad5e94148d0f628a123d92eb11d4050d4492311148e5b395692724685608891ea86a3d9291182405312b4a108ea26629e9ea80a3d924c54110f54c4464be58aa51ea505238089128c98a2e22b9)
(k 7 13 0x18aa525e65a448085ea2622b918a1ca892b4c51230d2970114b039786097a890ad5ea4443cad62a94c325081c754a48dea75888a26a525eeb6283ae232f5ca2c224a11b58221e86bac4c5418ea958a11d87bd411e6d8ec050d64a644748ecbe1a13186cbd2325e91c760223b015284be631d12f8ec0572b5))
(br 139
(k 7 12 0x11256a829ec9c5051256a1a69c4c49e26c124e9eb2448e4e48d218789ea02265e617523276083ca7b2764bd41eac5969a618b4f878506029eb244b5e664a1ec593a941514f541979470193921698508b546c861eb918a4b53927296d4e261f2c52e64225aa0c4c869e487b1456a42c947915464c915a64bd4284c59c95a1e592f9978e51f286b1456af47aae546eb)
(br 147
(k 7 12 0x2e41d5423ca6c79864a94b997a242f5e62b65e91093569121928952856af4c9488489362258243592295662958b2f1226498af337c949aa466286d6090143592991137c92324260cbe1a0f33d1e72113a608f32f80847967015289e9238e91d53d4197c0572b5)
(k 6 10 0x51a9469a06f5085a8d1640c97c056ab906097b0b51892c2c72c0e5eeb072a02a5819d63ac60bd45aae642454a5206f5053e2a8197d164056ab90b98abacf257))))
(br 123
(k 7 12 0xc98bcc4c110106f8e9f325282505f3175e85ec95171fa7ad058207a9b63b4123a4e5314b61b1764a445e86d505820e536b05321599792f98a43011131d5aa6c5062e869178790f22f0d21b116096a3e51d43d1107acb5231764bac5062292a3a4069a116c514136b05ea23b1308b8ec0445c449e9639885d4746da08b52a48b96c5d92a5)
(br 139
(k 6 8 0x96bd41bd4a7aa32182f596c9c4f63a528c527ac9304588c190a7a8b7ac3c8ea5a8782461b3912d86b94223539ec3d8213d8792d89bd4568799e89596be592eb)
(k 7 13 0xa53d513060c4cf5a091d5ac0c458c189913529251829918a60a2deb0f14a43dea4d8bd32464a947eb0626d31d61e4a523a91698913ac488da3cb4c1a6f52a6eb3c825501224b6bd222c9488bd519be8221ac5324bd26c65bd486899294dac10e509b38b25a675aa443c979f2d35e911609114750d64a443a8f22f4dea39291d13c2b4c94761a80890c05f2d30c97cbac80a956b27)))))))
(br 89
(br 75
(br 121
(k 7 11 0xfa2b47d9296a2b49e9f6032764a6c4c843c3e828b84dc9c4f4be43c3d92f52460fb214549393f52e470108745c3e8221f0b8b81f642935aae48b90b878b5325230b59d937278090f7e9252b4a124f2324b0f12740ad62acd)
(br 133
(k 7 12 0x3248190f1d0b16488088787b04c930843cb546f50932065a2c52114390a2c495214455a8e9e44a8b527cb48c888a552192b9592eb22e80887c74b572ae455cce8e92d56957648ad2aec91730f7a93f24b0f80840942674745cc3c90ab62acd)
(br 139
(k 6 9 0x675c99a1a76b43a2c80927649724059a4b4c943cec668b1334ea7c95316269c363a0ce479bc638784366a88a1d5a0c6f512d9089daa633a1c6f9ebe592eb)
(k 7 10 0x1cb1932434cc986a02496232715a72a3a34e22435110e5b3a871d64c0c8e9d64092d88833a6c1f622eb64c1c4450192911a0864bd448592eb2e6060b59e962eb83a4c9493221a9b33845b34809ca568ea9b8393b43d2711620ee540676b927645b352723))))
(br 67
(br 105
(br 139
(k 6 8 0xa180ae486c7440572435018ec6c7c895242a180cec4944c93d4a94339262928a59eb25f227a95284a9a8e1aeb)
(k 7 12 0x49ca58e5474889ea09e258baa18ec0ed68b10d40e728e8459273ec443f9164cd0349cfb0d64a6cb58649f54252932435371b222474c92669297ae583bac92895284998093514254936c912b258690114b25086b25424443f90a3cb2536529f4998d852c445094b1d14a9bc9480a428ea66073b))
(br 100
(k 7 12 0xb58f70d14183a5e79883d2cf3378f64ece72723a7a845c359a060c1e4b3b3cc9e3ccf612f52e4ef92964753d9388b1cd9b01a0c6c20f4b223379d8485119bced1b0ce3fa6c57e3a8b97c0c5063292a3a4bc4be3ae58185294254d05f22060899dd2e0f2545c5888922d4a5488b56d0622eb23a758f52831b282eb8b84f63624b4b45bd5e70f)
(br 80
(k 7 10 0xa33e9bc119504faf337c9c37a2ea08f3968f345e1ef512d7aa1e40d0b728e543e1aeb1172666f3e9338e92f7e9331170742e5a42d1d1ca8ec54505153e91b8ec048aa369991b3cd16fd9b845bcc3963b0b1ea8ac5e1eb923a0df3325f41808a495a79c1c56c365a11656c1c5c63b0b23a79bf445e2a49c518cf1ba0c066e42ca0bcc859d68dc5e1ecd)
(k 5 6 0x3ac75916931163f98a46485c059aa50c58e9ea314f5435d699))))
(br 71
(k 6 10 0x45c505e64062ecd09ed4e2eeb1d6119a3c0d0f1d71721e2972780bcd9ab5216998334b73b1e637a6d4b93845e16f53361e43c72a77070a5c960f0b0952c4cd318a52c49c8e695334df1775b24d3)
(br 139
(k 7 10 0xa110f49d2ac90d3518d34a91d1ed42b906f4a8a30de95699422843d47d318de9564bac5184b5d681509414049d1d61cd4f3da861e142eb64b344056a699010f58d9d73d3361e46c3e51137bad274f475a4e9533592a5)
(br 90
(k 6 8 0x83d3449ccd4daf448676202b92063ca6e5e20287c8c9189b80a073b66a4c4994a20272c1d724dd0766c2c27a90c1c4996354cdf01939015290726e8389b93c059af3)
(k 7 11 0x14b37c9ca7c2c7a84ad059af312685a467988ea1f0b17266c8cf31267da792f1075c90143d9b2310f66bce82a103954a17baea966f4dc1e46d3127918f526ca0c9c3ecec9d8a0c6d4a1f53641dd72f12380a1acd498cd1367599b3714a1cb2575c1e160fa1f603270f94064ea524ef512780b35e6c9))))))
(br 101
(br 90
(br 75
(k 6 10 0xb9334093d55030166bcc9083ac059a1373f4849fb36163dc4861e7bae4879eecd153729466690d7bbae2e47445845ccd3f80b35e66f216202cd21af79d89fc8480b35e693)
(br 71
(k 7 10 0x24f010d393c350f064c05ee3dca6c3d9a27296992f91325895337c35d71710f52c2c203275290166bcc989318aa3219a812c449e6233475ac6727522e831d669c7493b261a28c8cb4c4c85718e964ec9969c9e02ff)
(k 7 12 0x3ac80a623e89945e1aff1a675866c047d4353185880cc48aa027d0f249d0358c35fe9b090c8e0e8583ec847fa17318a826cfb317c87334c4d99a750a33de3a99808f734c519a6ff334879fe91bae1a931fe0f26f1467b8f34359a994d9271e4404f99dbdc26e91c9c9db4e423cd013c89bbe546ff13b809ee1d47bcee0eb9123868919e70f1e7278ab35267f)))
(br 88
(k 7 11 0x1fe79a2c52a8d0f20e939271fa86a6e468b8a09d49945dfed323a7a87d9392721b034db248387594aa31462671d3cd16a18c888a1af73ac3ae2286a2d9223a36ae441e4a1ee93d746d989f48c8aaae43ecc5198ebf43fe0e2166245dd70d69a1c51841c5dd63cc9988375c5d164c479a2ecd22e3dc793dbd43cd16a5256eb87879a2ef50f58b9fe8b21af722e7abad928f)
(br 92
(br 75
(k 7 12 0x9d8489cafd41e5210f3ad172949879102cd095395fa83ca4df2321e4a5cb0b0fa85a1c8781ee024062b2310737c640f293d64f61cd6337c3e6648515040b347991c044087ad64f63352637c3e82f316b1e50252851a0418b0f3ae7a21f11405eea53784054a56cf4808a13391d7292334d2d56c848ca1e96b34f63dc80b4d0f17)
(k 7 9 0x23516a51a69b0a0a4dfe8ba8c3dd42519073dd361a641d42933e90720eeb1d64dc8c4dc8ec1d4220256d34519d5a6ff459fc4583954645c547b10125e8bb94f345a95420f7459caa520e8aa622623acbd169b115978a524f157f8ff07d8a913018ba8da687))
(br 86
(br 75
(k 7 11 0x92bdccd20e09ec98687d88a1c9092a3d501127949330d668eb21acd49886bd480a1acd37c8c28dea66c2c8582568249e42f587854916cd8a866a4f2380bcc3ddea6689a92191bd487a4648d114d4f2eb0a19ab34f61ea86a232d0f90fb1175b250e21c90a1e4b5eef51ee87b34de0f7648c596a1c758a1878a1969a67b1ea3361e698d343ca7cb5457b9bd4b17)
(k 6 9 0x265fed313241cdec91fea31fe1fef922aeb9b8c9938d31e62ec8495838c91d6d319269cedee930ff334de41d0d3fd1621622dff151d67f845bfe2af99b86f1367d2641f6229d22281a2d9287))
(k 6 7 0xeb648f53ad16324d34ca4c3ce1e3fda614b111ff0d22ef564a3c2468ba444b52242d1164a94f62652697)))))
(br 75
(br 92
(k 7 11 0x889f415b2945872bf48e9cb0712aa6a77013d8339cafd404809cb0737c8c9194b8f856c54244ad3d9371d0f7019987b4ec873e856c8edae6e87058cde3a90a46e52b516ff2568395a3152b27a96a4451516759433dab6220f7154843d9d7077292b10e8b13d15b219d9ee0317)
(k 7 10 0x4351120226ceb88a1b2345c4752780a224a91f1f43ec0445a770d90bfc465fe1fe8bab6220f621d16ff26e1ab122241c6490d489ee46192eb2962e0f6c97f8888f53ae1b2314a75c5c869464ec7d909414343ec85d6ff56b144d87ea1a9b2964625664a962e1ea4ab244d8f6a310d4aac5fec1))
(br 81
(br 127
(k 7 10 0xc12e4f64b5394dc98a5a2e6735375c5c2e4f69988b9eed6266bd4d93954c2f62b3723dd6671d68b8a09015ad2ca9bae4e1725e96aeb49844e8244d218bae41d682455325ad138bb04f6771d61f29b11762bad7a3948cd344cd164da97310a111331262a09f5ca474bd1f6021643da84a59f673155c921445191111d70d93a447a97227542454f5464fa45d332461b3922e938a59648b99c058287)
(k 7 10 0xc5939d7110ce7ba4e75888a1a911f27a87d86ce41f43ea3b0d4daf44591575b14609ee1828accc8b7eae50f2f06098b53759722e4245825cc4ca9862be68eeb3b860a44a510d5e8f94358aeb1d64c602b937886c4cbd21ac52e44758a5ca2c628b5c75731b0a9ce61a5e814339a3be50d62bad0f17))
(br 67
(k 6 10 0x2748b0f27d1170d1ee07d89a36f94459227a929f4fd07d9c8979f5930d58b048693a54af449dfe97a6644d332676b26707115306720f742a2b6b8ecbd16b9)
(k 7 12 0x4c60eb910da68ea454f940532b524e09e3fd2c5a93b278391123b017baf44c83eaf42f4fac12a43dd0d58c943f562993b9ec589075c8f72c47d162995e90341cf94ec484f780880bdcb129a4cc860f2311d2b5312862a27721112a12c61b2f5aa4c4588b264fe41cde58919444b1608571bd721f458a657a0a28d24d3b03951598a426f8386096b1be62bd1d4993bc4c3789933880a64ee7910786ac56aff)))))))
(br 123
(br 97
(br 75
(br 84
(br 135
(k 7 11 0x48d44f52624a517869c47d911658f548511196869fa88cc4e2c51317a845dd67f2ae1a22f3188a2490a528b8cd26a8bbd494a6afdb8a8412671949ea829053d4f38b83691aeb28679b2cab9081c662fd72ae49193d6493d7f8ff7e88ba6b517a89a9ff51193298690d0ba7fae4f59091715675c7cfb22e7fb162295)
(br 127
(k 5 7 0x3e4f51f27a9eceb22e8f8c53d643051928ba0b111179691f4860a24e8f9ed930d)
(br 143
(k 7 12 0x1f28694188854d96f94350514a254d254d0f11aaa0c5645d82889285f212a7b32e2e4161a910cb7ca1a48e0a4c50588b941f32d839fa2e52582bccb6ab248882a1a88b2c759dc8289186a227162907036d252290c1445cf94ed2948c340da911a6c238c452a32d173d465c1465c3542c9)
(k 7 10 0x8332488a0e8b25252993171257c8508c962c84ac9eb23828c5414fb196395f65f8b84a9d44da0c38a44e5071559214ab2432e2e82838d1c40c5df632d925f86cfc18b51486463944a996c986927888fb1cb4312a7b3ce2e7f))))
(br 92
(k 7 9 0xc51570f1ff013cc8e8f39f8f37f8f387a8627e83c750f62a2c404879fef34686743d8a50c87b2cf34a8f33ac87b2c7aa2280bed03170eb7f887a0a7fd0ce232c8ba0b433f91d0799be3e91c15364742460b1f25232c8b9893155c3dfae5)
(br 90
(k 7 12 0x1012027d202a11e6809fee913120a80d0c80ba4e25090317101378cb649431eceb26dfe1bd353250726a64c5c20d013262eff1433891b0f458630cb9fc5c41bfd030d24a8087fb261a3cd01508f31e6ab0facb3f90d20c50bcc86c0536f91d221e7f3e84c59247cdf0d404e21fc80a1b27203351948094398bfc4b61ae94487fc34809828920a4750d7f9c536e5)
(br 82
(k 6 13 0x28441a863250f65b1492896a44c962a12495d243cc97a879a868d1fe029500ff3d3f5227987f64c7d2a3f5175088889eb2e2ec96292345e02f90cb80911748fd44493c052ae5)
(k 7 10 0x1dc2029d7c8c172a6c3890f0c93ba661a325f2c521a24498a3e45d1162a1ac97c8659fc98c3dca890fb84890b261a314648c993c34de21a88a44f310542511434e24251162b263e21ac91f68699271234fd1214454184b161e95)))))
(br 67
(br 84
(br 100
(k 6 8 0x243054448fbe4f51112460e7cc3421eeb82897c1e1a27a8690c75a364f7ca848b9218293188897cc488c1e1a22c8da2e7f0833d9d65551355c7df2c5)
(k 7 14 0x45c9a91788c7c88c143d4c54c4e54353545e364c5f644488cd4a3c5dd70f089878b92e88688bc3e628910f988fb83ae6228d0e28f889878435133121a4bd0f82bacba22445d231f1d72f2630f88aac869d64360e21a7ca447c9fa82bcc758833cdf2811f3358f9174d44be1b0712986bae1ea1))
(k 7 11 0x242728c150ae443d7a7c8c51123f572e518a44af49390a3ac64be49e4684f21e23ef964a158a95a987110f88a343e49e3250ac511a5c8c9449fe2e11ac12223ae3e37992853b897c348d2e47ca844bd0f758f3226c97cb1516ab))
(br 85
(br 68
(k 7 10 0x3e43693ae518288a02bd0f94358a444e91cb311930d1e697939adc066a610f37c9114349aaaa86c057a44d0144497a2264c35cb270da86905263111d31d435ca4457a434ee851ea09192c4df247c5d48e0a4d448cbe1a32c911259bb9445e4a98c3e22a9)
(k 7 11 0x2a4bd394296be979dc7c85ec4dd20e27b1832f86cfc3a44ecc5ca1c53f21a88cc55221aa92643261a917cb2c9c93990a1a324990d61450638a75f211138a748d5e89894141643390fd3e62682bcc75a4652c3c82a1ac914a9c89d4c4a564a1f1154b14908f513187bf505243115484051a48c8c3160a24622eb5e889a469b20a608a991a45cab9))
(br 84
(k 7 15 0x3949f9ca9b052d4c4e9fb233cc7ea1b4b458a58d9314fd963d5111ff0d7593543d0d445177d8a8a4323242ff444435d67c8eb434fb9fa4e0a831d248452c452a44882a444c5fa82a2290c3d728d0b98292174898b9444c3e1ab510f3890643d0d7a8f941452907113d49f9f30d4a90544498c358ac9)
(k 7 12 0xbd20ae510d4c501448894e8202ff9898225ecd45c3479913748c1868449332307d27b0602bd1e649e02f903eb04f23887713e4ee54dad43d50187992234c9308c99c8956690120262b25f23a44cc0480a243ee02950fd7d9275aae5caa5)))))
(br 85
(br 71
(br 102
(k 7 14 0xe26d1421d27acb4e3350b536828e713aac4c926d2e7582d4e264cd4fd45c340b5506033f3694b03088c5d35212889091d7119a9c5929503ed0f389961a7a838ba438c356a1d7174148bbd44a67e1179fcc4da254889c52f0d64aa424471808e912238c3501444f6bd)
(br 82
(k 7 10 0xe92622a509748e51371d22e8d80b2c1a66d7a86d80913405f247488a2f0172b044748892b2d1424ac3e2e818fd44552505f2c50952a62e256123142a67a5698b1788931445ca25e8f845cbe7b1145d137c88b8ff3549e02c9)
(br 117
(k 7 9 0x10d3e487a2e09169c35f243d1744488a2f0d72b044be1e829055490f13f43d171d86882a1b392b5f21bd4104e5428b8ec143692a43525b5a6b0f8bb14415115491144dca15b11425137c84acd47293d25af54ac9c2567a1b5eaa91525453134b162ec9)
(br 77
(k 7 12 0x2063cdf254b147d8fb4051d4bc43511488998e8fb809b606245017c9cac123a25f03488245830d7daf4848bd394f9899131131d394f98084167f014744c5094151d9fd1c564fb808d3988609de3b2f868202c18ecbc86a1290860c35018ed1e06b5)
(br 72
(k 7 11 0x2a4388d3808fd1f2d3898f913f40e5f2524b2d117474f980d0445c898691780bee4ebd0de7e92709efd7290151d11222fd2021bd1181b4cda1c50144c92a82435f7275eb047286d22686b947ca228493b1c61a9593905424f910949cda49d094a9170d6991306522e7d9b64f0d11736bd552c9)
(k 6 10 0xcb98b144062e0954b952b122f01a69172a662c9226099699b606c10c52f4a94488b992a99888bb242b58a64c25f224a849dc4688e9bd0969c0c234c5a0c5d8287))))))
(br 63
(br 94
(k 7 11 0x8ba3a871274beaa25b178692715240dca93914359764a9108b0719087188985d64743e4eb1ec9481a4f1748ab415b117c8611c5d6c520630479a3a7124448b367e12779a268249489ba50d0712069fa263a66c056a9b082a45d61232f44874a0aeb224c205189c8c8910f74a0a88bad16b9)
(br 84
(k 7 10 0x11343474a1acd0f53ac82a1acd50b248b8f945891a653622ef924292c150d75887cd487c8cc97a91312d79993171ea7ec3c879931152b143d62e45e2240d1724721394fd0ea47cbb0530887a2e82bac87a2ea513966c8c989d71145891a2e90c3ce54156ab9)
(br 114
(k 6 11 0x48d0d2229289180a1a891327d91d4362ea1222869214149ec750d50b2410d93a06b54d92526522cb11d89a4625291c3c3ed4148e0290c5d1da8913243174764e3edfab9)
(br 124
(k 7 9 0x11380a1a4349194b1750b048888695ab58984469681ab612cb056c449ec5c4593d8bc054a4444c53d5095b177588fa1a49e6238ab612c921244d1649d311fa49de656c2491a653621b39246ad1314f62e84b25d62223ce1337131849098fa2e83272569e7131827991156c954ac5)
(k 7 10 0xc518aa50ad1b4c2b915a508a53ad8a2b46d5cce49a90150972cd0a16483089928672eb628ad1b57321132315d632c60cbd3625c992859a12243b242850e13250ce5d6c5142cd45c345c8b94491145d1d1eac94054a4fc5ca2494a223163a314a14066aa54588715a9b2e46599a628f5335934d23a12f5ac760240480ab59a5ccfc5c9ea8892f172fb80a94db03)))))
(br 75
(br 135
(k 5 7 0xcd1ea2559aa93144a88bae51a3348bae5524351762a1c4a9212a57245ca524612a678bae58aeb)
(br 143
(k 7 10 0x314b907126e3acb1724d9dc3ad126584db2d5a15a9b2958af9112294cd26d961928762888a44f35caa426cd38499a44437a4688a448ba22ad3cd722e47562905444668712a5ea75c5c21a91535a662c259295)
(k 7 11 0xcd568cd4a9965ccec65864c359a2b495212c5528629f71712b095cc9c5ca6262a1a21b4748df60ad7cc2472c748087ba3c356a9b26262856cc49b992c58484dc45ca49d1d819313a443972c58b8255969b45c4d8cd3bc9e1a254a5334c51cab91f272a061ed6b32e1a9b9f8cd2e464a541eb0d4a996484255d3175cb4c7ca0672ad665a6c4d9722e5161730517252c5c5cc44c94ab169e6f)))
(br 135
(k 7 11 0x8b334c12f47290d5ebf4608eb334b95ea3421aeb5e8eb1d6a16488929572a912a5e844ce2435423090aeb295163d531294eb54b143d4eb2a4bd426a62f4a12e411da9cddd652b15163ad4f8b8286261ecc1262a990d1c7aa3a436135345ceed3)
(br 143
(k 7 10 0x192a91d6bd13b649e6f929a324b93ed523057a19662a9489a4e6f18a64c25f35312f324f32d8495097ca1ac51f6a9519dc476826488eaf4a511238952c9a68f542582424c97cc0c2b4f34687ca7461111282f94e983391f27da158a1d696911a0ce4f31e65ca94529f20719ebe4f575b255317)
(br 151
(k 7 11 0x182bd062c85d67cc147498a988c5308c51d6bd7d8c52427c9cb251d6fb3b87c9d666ab498ae47cb1517110f93049e3e4c1379f63b8f945c348e856c454a325f223a892e4a108ea6eab2524b0d60c0c75875dae6a1f73115aeb888f9304629424a8c53ee92eb27731649313154a28464a6a711124a972d31127c84ab25d6608f952b14df17)
(k 7 12 0xc15097224e89be4304ef1762a8c72a0626f0924b137c8d38bb2c3cdf20f92f66689b14d31f2518f979c9ea6172d31f2c54586728c529f2cb818a332c609c45c86d65b4c4a916282f9304ce5187cd05e665b162f4f)))))))
(br 101
(br 75
(br 121
(k 6 7 0xf94044a91664c250f14a204a9668f92a48ea0ae54dad445ca93956a12140c7e0a234fd2428baa61eb9)
(k 7 11 0x84a54e523e72ae44165621b2b3790d15a5cb948294b94a6aa9878f907f5ab9495a7e16b0d3faa67693075c7c2963f2d2221cceb9a8eb468f53ad530f568cd202a55a8a51094c51696ab44b55a4698b1f439093d50f4b4434e575ad466898c35d656856a035f5ca3453d025285f12b4c6134f56b4c87830861a7a948712d849ea6d56b14df17))
(br 71
(br 90
(k 7 11 0x414f91cb4515234d137ccec3ae1e3361b2f12721e64aa5d643c4350140a843ae1ea9668394b72709396e028d2a450cb4469530f52c5c728e54d8a9669094054a0fb137cbcc9e9171925094b3ebe66240c3ea5a87c85d2214828a1cf53587c5cf9808992029b21ea69ec52e3a3ecc4f910f9a8a6c3e622634d8ebae1aff)
(k 6 10 0xeb10d48532ff3cc759eb05284d310d7f9e610f86a44f51ea82bac88a962ec921a4344592b3521afd1e67f90d3d62ea987886952eb828f5075c5dea9543486aa592b1))
(br 67
(k 6 10 0x81a2ed314aa108b8683361a81a6e0a4359220e88cbc98bfc75a631740c978649dc8bbadff0d69ac4759fe7c8ff9b88bcb5ca1093fa5481a2d92ad)
(k 7 11 0x9956886c051d152819ed6a4ec81992698f95a92c7c9bd46ff15a2a489b94f95abcc759070ff41a1eeb9090f1d70572845a34729f2a11d67f92a15d7fa2e1ad321a3e5d63e612c95687288ebfc66a5e405217f9b61b3f1520da44cbeff869134bdcb311521f4b972a1b072123ce267fbe56a93))))
(br 75
(k 7 10 0x22dff0d08b7fa844588b84911426468b8909ec95222a921a0ea7d9096b2962e8b7fab491891106a58b87b0f6435d717265fe22e7b22e8b13221a88bfcf6a956b1445cff3b8c53d41234920d470d40884c8c528869ee13172024061245cb186bfd2ac12062a43ee7703499212a64620a809522469b99cad45c842b64222e3b037f88b0b1298ff3398c3fd01459f6871f67594f458adb5881519be2eb9)
(br 81
(k 7 10 0x1d65ccbc2b4c952973170952f6762e5162f4b975bfc304bd2e65e30445ae42e5d6bd7f8a5324255d6c10ad255d6bd2767584abacdeb98bce47c840ae62e475015ea14529d621aeb5a875a12956097a254772a45aa2c89a0260af5fe8f0ff54875bfcee2f4c52e5160eb3bb04bd0eb5e86497c3d90d75bfd52c50fa5e952295164c4a57dae62e87)
(k 7 11 0x5a97b0316a475114357a2d6072f09f9bd725a9f22d45a9ec5ca262e5139ca024fe3a6f5ec8c5c880be48ec0d6a264b55ebfc0a940e4a276f940e02b521a80880c0e3abd498c115a0eb0d8e90d3e602b50b58695a23ab580af5fe8f0bd8e8ff3b81731117b0d9c8bd8ecbd1612f83ae49d892c765e25f1d7fb060687))))))
(br 127
(br 75
(br 97
(br 84
(br 74
(k 7 12 0xe5414435ca4fe5a750ea22f116490543511728909d445c3c50a164db2488b96ae3f12d25b213a9051f64dcb5224b50543593070e53261a8ca1e4650fb886d1a69a4b4969394b52250c3450c6450c84ea244e51ca4ea0e2e23f3343c72bf448d2b4890d90cfe0a7b1fa828b941e323d51f13f96ba642f3)
(br 116
(k 6 12 0x112509213b8be4dcfc2863dcad8a3d495d154251d372d19a27295cfe5a8321a9f81c61b6b4fe5a912569389a435051379ca57210ee2f9064dc667e6720a4dd2d90a32f32468fa2226e1ae5)
(k 7 9 0xf510d2e93aa10c9a490f324bac502eb14ce79ae44fe1a435217a8f52230d448fd0765d0e29d50864d6490bd486a9291628fd0ee4fcf65d21e485e648a3573052a2506322461a0ef37134269054993a71102415194ea0d42cd)))
(br 90
(br 116
(k 6 9 0x7513234a0d011019a841a8501868809e6465767128434ae6428b2468f8710e28d84a1a2972345c11a63af90d369452168f4cc9e0210ba59c4990e29b2e642e5)
(k 7 12 0x2049e7d29622e1e8c8aba7275266164dc04459f28691d1364f80a841c4694591f1f5cab920250a4215b90cfc5086938a2e1a09fd44e30d0fab913950e470172c1410d09808286431921290c05160674c88bcf5354b49abed0246516710ea9a9274fc832eea250d395841c57641d45024e602891171dcce45a861acd))
(br 82
(k 7 13 0x7a98a8340418cf35cb945088d2750222a8bb1418d06a1405f22e5cb3d3348491614d93c241b69a4dc8dcae9232185ca3f50125b0919b19101878c9848fd8c8c988dc443dfa808618cd3447e5a26f119ebe44061e88939425118fb94c64251979847cfb3fbe4939cb0111a3f98b1125b190fe84a3242602cd2228cba62e95)
(k 6 10 0x11a236627494d414f34a834a54484e92565a633cc1a64652e3f05729213a41f6428b12d319057ea5542b9))))
(br 93
(br 74
(br 88
(k 6 8 0x4650d1e63f4d247ce93ec83c350e71083a1e1a435f621b214643ac8d169b23282a2e8f9f611783a1e1ad3)
(k 7 12 0x9091a8b3ec4361219a7e9365740823d1f8b901849f6691f51a12da78b92463f092327d3da8c84a6a244fe4b4e2435090aac24d3216990923e8691f4362e45cb41c66a18e4efb4383494c3890d439728b2026146ab47c831c061e1f6f98f84b60e669d32725aa7c7c3d9e72384896a1c8492b4d5f6638886340e325248f9fd1925ac52028cb344d519888fa4d5197d83fbe511464d38f91162cf62ea5))
(br 114
(br 92
(k 7 10 0x90a5a485a6ad2d422d0a519350c72726290cb55a8703ea1c808d318e8279a583e87d8ad043e8c3314067a4051d74a9469831d2c456833d0b596c843f612a0c163e14b4394715415f62832726dd2811f696840c24fb22d3645c5052d8bc848ec2442c15a648c98c25fab1)
(k 7 12 0x1a41c480a356a7d07d60891c04e95289d9c43a8dae9588e92c474962715aa6c43851603053a56a8910e4452140443a42792424b50e712c5360e258a6c2c4da0e980a64c60e3310fb31c051a6923e9690191880a22792366ea51177da1e6a52ce92832104066e799e8992d6420d2990f2a5749172b6fb4398e4e14a4ccf4848fa26c7d469551f533210f248d163dac5a6ad))
(br 69
(k 7 12 0x669c47e88c9a48cb34e2b111966a2407146c84e95a87ac843ac35629b1f24d8e92c407bb8c34e2cd1373c91aa50f258a6c26cf2468fb38a1e6a07d8ba1b3d22286ac42c5363ec85a6ad0fa23269a9418a34d6212d3465628288d4659a0d73d2c43ec14e9818cd074c1e5a9b09b98cf3aa88d988b574cd42355a58b4c95c6642b9)
(k 7 13 0x799eb147d907a58710f2fb12738cb67a1a4b54b642ad052bec993c8ad9085c9e45cb4d0515a529325aba456972b1819b48083361a71588669c43ec648b84f4e31766c056a404e912d41562609f606f3aac6130d21a7d4d80fb194360a135544c70d66ad5124f4e96289690166a0afb0de2d4c625b1934d071f31484a0a5a98a28d0521cfa74c0d7281))))
(br 92
(br 114
(k 7 13 0x9321c50c4c50e4b53958cde3a107a9ad685a1e42254b11630591a2c8ea42919312a6a5c7cde4ec8ea4287414fb4103ca946f2769311f4c54a6326287a591f10f315886347440d364282c2425b058f8a324e874162afb25a8e898c553b282eb9e9390fb414049eac60a2c298ad68b4ec4c4a9cf4f64b53d58bae4317)
(k 7 13 0x46511455050368ba438c709418a18091f5687b54882d54635ac5550e82ccc4e60b2320ca6ab5172111d4851947cf619c90ab5162451d2b6130308b041a05f71196a3a2b44195a7b15a9cc5480cec1c622eb9e8b5c74464f69d8630fa7b2c5d6834044596253c7d4c51f3dab642404871d67da048eac4244ba46aa60b17))
(br 96
(k 5 8 0x84a544ab243166e80917869021930d2026483d9f4eb210917dc5d2aa30c93f421d9248c352ab1)
(k 7 11 0xa34840f28bc367a17c3ecdc37a123e9370190a2c519170ea8b26642a91174361247c31d544ee130d908436132145e029508bc7445ceb0d5088887545e1a8b569172328fc148cc24a99168b93350d3b84c352ab114a485174387acb4ea11796c151122f0d4897156c75c5c996489bc84889175189990aa55ac5)))))
(br 67
(br 93
(br 125
(br 139
(k 7 11 0x4d456cc4628c59e8a934e6240481172cd19b5b9ac5498c3c2b4fe8c88695a83549a739172628713d4c520e51ae4895491931451ae54a434a9222c5568a50d358858d461a88a3307162eb152f94acb4809498a9f21cb5715258a3eb727)
(br 124
(k 6 8 0x25462c54314a525aada9cbcb38c5106a915738ab495a984ad5d2f41cc71f149435014495a4252a26c4f50d83a549793183ab4c727)
(k 7 11 0x13114a75a631112f96c6456971969a62b479ae51b151310c6eb1314b51225aad255d753888898c8890712451141b148091162a8c5166a98a02ad8aaf4294ad318a0c1c4695b310e22551b4d0a983c163e2b44087fa0ae431937a98ad1367145cc411b5799a4f018ab9454d1e5c44abad072a71599869d6d3141e5e2a4ad04ac1eb2979015698e4f0d)))
(br 105
(br 84
(k 6 9 0xf52227ca42c5089a9cc4448f94ac3498a1a1ad315c9073e50d4a87ca5493a42454b29a9158b1721a4a88d5ca2c829217a882af58a99)
(k 7 10 0xdee540c4bc46c858283a628b045c340e27d86b0445cc5362131943490a2e4cd1786c1d2ab124e2e65e45509464b21154467b2f3e889a54f5113312268aa4ec57c88aa3ab912f44913475155ccc5ca2248a88acf4d698ae484a329520e4f531659f47c9094ab162ea5))
(br 100
(k 6 10 0x1090fb27103434fa45a6c0fe8921a9b40a8c23e7f0fa8d3152a136f51094ac66061169b22484a5430a12c57c89572a947a841e2f2d628f52630d4c916a9)
(k 7 12 0x3ec0c1032d528536764c6a641c89116ae21b07b1cb55317162528b11852b091165189519703528b19349525a891074aa2d528d022b21444f2bd25425e511ed1a8b568b918a81254aa8fd4467a7a8891f632465d3035291722f2d1124c8b9255168d54c3c22e06225ca1128bc54eb172e51d6bd51845919435d69b5885ec5c4aa6429286c1ceb4a97244a355305))))
(br 101
(k 7 11 0x14315459152062ed308ea2ca32862a116d352c0c5291721a8bb264e26e8b1170d08ca84aa38c5dd610719136c920a64893c74c98cbae060a14c63a4c5928b0a175c5c8ec0c45a0e45dd70d69ac43e440e6a40ca1c55f3374588a88acddd64bc88a433781a2d92ad)
(br 81
(br 94
(k 6 9 0x11d1dc5ca2c7dc5c3ec8b45c5c91a3ec04bf151068688f8088362be48688ac4cfa0fa9b80b0441a1a23a48c5d8aeb)
(k 7 10 0x10d11d75a843e68e435924c90d7d87709a86a0e2ec50fa4490144d0d1d7173b8f51f44e9333e4fb014348a939456260fb1580a8516c126260a2a4c4c1454fa1f48abec50a624e485273152689cc7442ccc9cc54fa8b8b896cc5155491d5345752d116fd89a3a1ed3b3ee2f3126245d422824d7d9311fd2f3ec55cab9))
(k 7 10 0x3e52143475324991ca3c95229516b1089c760611d8cc0c254de255133e9170d58b04728aaa62e523b038481b62ae57d82358236c848ec0c4851544e0ee545ae44c8aaa031124f19455f61d51d395010da1362a83ae516bd))))
(br 97
(br 90
(k 7 14 0x5e9ca26c7b3899617a7cd2c5edca7ca2efb808a10995e874a65ca710f93a48cc86560ef4b85872ba5f70132ce72720219a9986898c0486a02995e889cc50d09e4d58252c05cb0f0cd2861a7c90d132e972bac19b0d405023a5010fb43e1a809c57a4042273f3689ee50e2bd4daec8992b75a66a5866d1c454cd9fc1cde29438a6452e1629495bae32a1419471d68aa4282c5e1e8b)
(k 6 10 0x3b8739388b1d6fb24ec97c80ff013a49593bec4492ac9728a132445864cf4e91d24ac65d68312a66901748cd254e975bec409ca66901464cd11a8c87f649eb3d4ac3e2ea5))
(br 93
(br 139
(k 7 10 0x1cc5461acd095388fb8cac486a022345eb160a12aafa34c5648eb304bd256324044192780a0486a3249e02bd11a957da8c49c8da085ea0d0111a958788092b271019e92a8d7dab46496a04aa44aec927a98a32b5af91920a910f582a32691052a9ed0620b3f0f68b0f658a0a558783e52a8292df6a9)
(br 131
(k 7 11 0x7d9c52ab11ca7d83db94bd69ab47d886a2a8cdb5135aaa46681c51a4cb9438af536136e50b593a32bd2556211ae53ec90a024c8fb2657a3db4d5a484fb22a908fb86a644dad5533f242465060f9394f7130e290d2d3320d6a232f37d8a92b49912156895549eda68b)
(br 147
(k 7 13 0x4ac242555a54c3c1330d409ca163092652a21a9954b24369335e92a1f290a2a9954b4c2a62a8ca1a254f94044ca72a6c344a9531995bec19a7b368992c57a2c55222b3d4c49d9f70d17a54c6464a435b0da4097a1ed532b10290c0cbe06d7485f0aa811b61a990eb2647b74aa4e2204465d22661aa96586d20451af602b5)
(k 7 12 0x20a4ca0cd323efb20a6496a204bd254a92668b26a8ccfdf64b20a6496a41911153197d9a64148b204569b48ea228c8d39090546692418e2bd378a912a44c96c35214655244d1d2932107d26e430d464db3f121588ad728fb2d57a22c87a64b554cc47d8fb32562c1095b2622898d390be4af47))))
(br 101
(br 90
(br 139
(k 6 10 0x5292d669523363214b1951cfc54947270e996a0a9ca3a648a933440c742dce4c98cbac7484ece450859588a540c7633030e64660627aeb4093d13d5894b194585899b0d27a989194c69a90ba5530f)
(k 7 12 0x21e8b0d3a69f303075a061a34d0f548eb34df2670f99890f2069f87b87c85d28083d9473f0eb03256eb27ed30cd549330f8687c952465173f34c6990d475199fc0c90a062a61b0fa388cd7c64a034b10190b4c74a3281905266420daa92624859a9986c3eae7721e4c62a3352b1933f8c81d69b1929a74c26062644cc54264b61925baf87387879699ec969a62070eeb0f22a49974899669b61b27))
(k 7 11 0x3ac7b24ca54150f284c934c4ea0a4349d649a69912a54919819162a450854cfd92264a91ee1e8b988a940c20e323d61e1eaa964c5d4a133270c9388a3139336564e450c74c9a9a2c958c90d274c954c5dd6b1))
(k 7 11 0x2ba0e93c84a9314c103b9ee424360a485052f8c920ae538872c9c369163b89f211cb0580813cee7b89ad44c9131332156838c151312182c056abd1526287d22c4a909456928992780be43b837a564f0d6087cc044599d2711d26e02775a89c9528a99c5a9f677060c056a4341a4aea18b1c351542cef017dc9d7aa3))))))
(br 131
(br 75
(br 97
(br 89
(br 135
(k 5 7 0x3f48cbccac90da3a2279bec4552525282ae488a0a95a995309594d1e1aeb)
(k 7 12 0xf90c584bac1f7299fba46685cc167e42c2e5364151985cfdd224aa4a3d1f75c7485847be5f616a4aa3d024b50b3ecde4242551e811d258c4496b6b1d24860b7b4d85cc144496ae9859bc5490b3edd224aa92430b829767ef32461d3498589b47c044167e3cc6f4ec1a5417cccc8292b3f4d87ccb50d484cd4fe162426f25b1f425d6c9))
(br 84
(k 7 12 0x7d88b86a0cc9074a0536232fd3ece9242669d275a38e928efb415224845092d86a55921f695242e979cfc296c627f474e88109533485ba67f473a93322e82cfc28f3f7e8871f6b1a55f245dd32d48865c849d4b44b5d282cfde62849518a5092d4abe4eb64c7c759f691a228f82551665c85e70f)
(k 7 12 0x2323e94243e0242cf374ad45d905808a0a0af39f846c661eb910f2ed013cd729520291a22142cd1e6e95283e9427d8a574cfc3151975884a95d31f08cba54a40480b356a8f408489e680a844666696949404e908f96c64c584a952b1710510b408389bc8175b34e95ac343e9426293d3f48591f4d8634891f2859223ec1285e72d4a87d0d29b4156a09eb1426e5b1f4aa9576f9)))
(br 89
(br 67
(k 7 11 0x80c964f0b23a81869b25d71707db4e2e23ae518272c9cd385d3c8095a3ed377291d24f2517709799113245d1829695972c943e69681d3e7610a798c944612bb1765695325b5f64bae2e7f0e51f7271caeb858fb79909216315d71d0fe9d8c6bb1f622576f3408cd0b972c2cbb3ac1e650d259a20ae55cbecba2550515afb888436133b3cc72a2eeb64c7c8e9f6315d61930922c5ca4e84aec8cbede70f)
(br 73
(k 6 8 0x92a03210e2568c5105649c4faeb21e2a5e612182b969e0baf33ec79c2e4e1623cd0123ae582cfe7625a82b95d6b9)
(br 121
(k 7 11 0x3ecdf271091f73f9d82127f1f68f409254259257064c95092d8b5859f66f93b34918fb2e86f2a53b0fb42cdf2740ae4918b50b19fc25924248f092b351d9fa123f40891b34c12425052a66b243351225531424496f6cd64cfcde9b)
(k 7 12 0x66cec4750215a4a9a496b3592eb1f6192eb8b932242eb1929919a64927808b93ad1f26e3a812bc2c7d8d318b1d18a1f49ea55a6c9759193148b3ec22cb969d3c1d2cd2e4b6334e57dc9c334ea2b4e558a6e46121a7b94a7b344769e4765a98896a42cd4c45ac748b9fa6c5884864b01649722b5013259b2725a495494de3a7289ba9315394526bf2d64bae166f))))
(br 93
(br 121
(k 7 9 0x334204beb921c9b19a26e12123a6c264e951725891f43c5c848ad4d84c65aad12d8f9f69552be45690e103272468c8c71f5c89892a7f0ee1d30931c9d19528939028f0ee31c7c20431a95f63e8b15acfd36e5)
(k 7 10 0x3f4630eb3e91f31b9452be4a7c0c869f245a7693c8c4891f5c8b15282554af9a785cb944797262a0452a548f98e7623482b1519052cb4c94663e637585c9094aa944a8fb568953ec62cb51952c7d0f17))
(br 101
(k 7 11 0x192a53ac1cb3b0d38fc5dd62468b22e8790929646e5808e54b443a43310874d86d62c25f22a49889fa6e12f912593a12e579ab479901152f390a0611a69c04f38b8879219fbcca520a7987d3f5423cd4a6f22e2852a45c87bce4247e0a7b1e61f60a9311798942415038fa1dcab922e2a4e55292342c5cc5c4649b49e1213f40b94a91024f5cbce4210f72ae48bbae0a1bc4fe2f0122e54bcd9ab5)
(k 7 11 0x9ea562eeb2164d91775ab4445054352226ceb6488bbac90a0648d1754ba55ac51094a917192f952b042b50106f4d853dd26f45b96460a7a2d5b2123a90893cb5f62c64ae58583f8dee90394ada7ba4de8b072c55d30b0b196905488e95693172bec1f45d3d83f9ec631bd222c55a0fe5d2c496a049e8b196a949694a6f72bae2eb9)))))
(br 97
(k 7 10 0x10d1f65abe464860a55f6b307e8cd8caf42ce5f0d7dc3c4ce0a3e54226c80c648a99a22b0b41cfd6a23321243011668ebf61e8b1063252a204c90cd409330d5a8b52a68c98a44499388829bc794ac3c1cc79928e221488982734ab2566eb102458434e2fb32536bb)
(br 93
(br 121
(k 7 11 0xb126c89a4259c3c8a9f2728b19f8e53e48aa327ca064e127495ca7cab6120819292a25692b345d9afb030a03094a9528d090966495cb0917a90b368e33502b51365884a9f496921394fa9b12acd5989b11796c4d52c9)
(k 7 11 0x16a992c43ae5a879a6ad1052d4c975aa4548d310d649a69b2b4fa40d0523ad31ca80b25321273361a33492a32eb49e92b324a868eb88c0df62a459c14212f959b26761d6a9153050eb54b248c8a975bee2e87))
(br 89
(br 128
(k 5 9 0x10f4ccde9d66c14126793a5054d879a949b66ad4136f32961cc6696ebf3b24b0b93a1ec927ed3)
(br 74
(k 6 10 0xc903fbcc8cbed9269c248790b698870c52a4d343cbc378399be4b0b15239c5d92eb0f321f117d884a22fb3ad92cd)
(br 146
(k 6 9 0x9d9e7091f624d6a1fd923eda69b192698d343962a510f40e5e8b87da6c64c9d0f79b346485d18a791822a592264a5192a969a1e5e4748a99a54b262e15a72b4c72a4282949484e53cb2616eb)
(k 7 13 0x759bc749ca335e6fb19a52ad43cc3361afb938ad75b243aca585b4c669192d606698b534e3a1d72f87875c2dca43cb5799091a69b1e6cd04ca1d0b728a98bbad92334eb0f366bec66ad43961643b4c10b1332f7d96b0d4c51d4d9191331d758fb22eeb66b269271))))
(k 5 7 0xc10e58e9f282ad42d63abd1825a97a2b4b52a48eaf5272f)))))
(br 97
(br 74
(br 89
(br 121
(k 5 8 0x121494849ca7ec647ea2c9092138aac7aa4a8c927426430b26a4e5fa4961220632fb)
(k 7 11 0x152f53ec8ba22eb3f4348c93187f3f4de6d156959f675b149390bac923a589d9a8a6c2c55c8e1245d0b0eaa918dea1e45d20485a1c757e8e54450575d0c3d4c67d8ab18ca39d487278eb0c934902484ea2b2f831c44aca1301135438ba48ceafd24664bd47f572127a98a7e9013d6163d438c05562b294b94a3ab2757d837a2f2109e712048bc45d68f))
(br 84
(k 6 8 0x9194af53cc1d47b7acfc1930d7a8a1445fa8b1fa7aa74505117e9e64163e25305869514a48cd05f6e5)
(k 7 12 0x18a7ea84798e57e8e542464d3523809190f6b93d4759eb218f838bd4fd40511232808c61ea8085d9ec5ce2c94787ea449ac048b9d7117d8911c4c9869111fab90a1c85d648d0d7ec258aab08598b117d831c2dea4f54d80853616631ea85a22ab18285a13297e93d1fa79c6488a4701729113cc33633090fb9692d5467af529a669359ec062ea5)))
(br 89
(br 102
(k 6 9 0x7aa74a91128ccdc449024e865225532513146517445f64c5e6711054666ea1085a2612508810c6389032b4853b01)
(br 130
(k 5 9 0x12144454a848891192a1a08f50ea288bae7a711521e68650dca3f4ce2425d79ae452e863961701)
(k 7 11 0x4d48c98b1d24a94a22fb2ba9a972f513a48d417289d9ac044d6025cbf45c8b92764af3222156b97e91724a5ccd5ea1327d12355a7602284b90e25caacfb79cf450dfa40454bf5563f501202e585925425d652c9a9cb570a9266b2677d8b926454aac548e28b79a1c629721568bae5ea099388fb2511d1b51655a16b9798992ad170faa68e54ec2e0321)))
(br 84
(k 6 10 0x394f5436b28921a7a9faa10ce45a2e72ae42871748deb211317a89ebd4e245cf305198bd5123cc3dcfc7999c38a7542cd10d388f562941445123f48d27e5d5c89d1922e53d2edc54305)
(k 7 10 0x19ab508ca84f2202b50f35d9d6b92027aa8642202b5294869ea80a859b1714231462a9480a84f21a44798aab82840557058681c58aab2323e871232859f602b52841c47d798c55590b314c146542b990a2c2649d809054488e89e7d40480c156a528f31e613c8e38d2cab21c1c44fc9e7d79c843fa167ec1572e5))))
(br 85
(br 117
(br 92
(k 6 10 0xb324a4588d11a96b148b2ce132104452afb338ad45c0c3b8771e48b424a612a66bece93d8b31b48d12ac533c5c496860c3433f952e5)
(k 7 10 0x15a47c0c445f6222fb3c90d45c86cd612950b1598b3388f541512485030b17a92184acd5a4652522e50e4b0522ef50f524325858e28cc252ac90710e32d071589e42095a748e29d59890c5c88bed2acd04f6a2a0c5e0a4a437c5dd208b4c93b1d06f8bbd428e95274ee45d1b09909211f70d12a2a49529c5c389661c52b094394ac5))
(br 67
(k 7 10 0x324e52a46488699271459caad1ea43517848f54247aaa59266a543ecce53c8ba9e71459014452a1b5ca3ec7a9f75126a7d8fb8bcb48b0fb4c4bae554ae45c8c956843593091012c4f27eb3453cce175e6b9388394ba36ae496b3552b323a848b9425f67e88b2429a972b30b95987154c5deac5)
(br 147
(br 102
(k 7 9 0x38a6492ac4cb0e2969964b572a91e637890bd44ec062e7d921247011115d93545d0d649c612951f6799521e6713c898a42f50f238c053a45cfb0e2f396849562651013a892c04f2ad20234a5442ae47990d7e9c612b3)
(k 7 11 0x12b4350345c19279599523252b3d0c51be2e42647210a92ce7a2a492acd6248c59c5e42246bb1518b90d84b252a690cb54892a24ad7289ec5c809ea45d2386a5a84aec45dea40e1ac94aa44314ee548ad72884aec80b247eb152aa518a608da3cc1be2e84c84b10c533892a7a71799e56648552405111f7511fb2d2963148d90c252a1fc92a3b03152f33ec588b17dbf5cab9))
(br 47
(br 102
(k 6 11 0x65972a910d3c8e27d90d11b211927184880b262e3f47137a543f87d96a692c4a93a8254b5809f658de73f16a8f09584bf4e22829aa8f0928e9abec3189543535389bcf2b3)
(br 92
(k 7 9 0x82aa40f26759cd42352a3a50554cac8aa22829057aa3b031090da8b4a871314f20e9406468b152b546c843ec82c25fa57d233f90554b94809e6315ea254629e49898a8d9088e8ba46d0cc58287f314a912a54a35d317)
(k 6 9 0x39472a3a4a8e5475d2a512a52c242cd62246b39e864a54a99591d1230581896c142c61323868629dc8d3cc22c4ea658b239089ea42c11413ca0a4c4a97488d90b145460a314959eb262ef5)))
(k 7 11 0x32cee599fca93144a952911d2569963a58a32cc54aa943b8174eee50bab33f88522495628f3394f554ae45992a4d4953891a27ac9548f519265b9484a16952a52240472ab4c51ca54ba4629ea955284e8fb569fc14df67111a21317444469f73538a547d89d22f2d7aaa59a1f63352d74a54b33941ac6d729667f0da4ab149691672aa5734f)))))
(br 101
(br 121
(k 7 9 0x116ad11923516b90b9909d219a74ae50215b274ac5c14a46ba572668908e94c62e737a8cd48474c5e4ea9038ba61249c92a6309568a5286849213a662730b5424e254d8c49909528a53b88127aa58bc9d72e5)
(br 133
(k 6 9 0x6d52c0c82a4a84a2e950818b94ae52066692aad20614d5cc1484ba5cab5074b9572668990cd9ac5deaa9)
(br 139
(k 6 10 0x1d6b52b43a602828a7c0572668ad7a8b575a3475b142856a484cd5c8728f54aab4748e97599ab50e981a0a7aae4e23d45299ab512aad1d248602829eab94683967aeb3a5050cd15b219abd5527b)
(k 7 11 0x4150d20ae50f53ae0aa90fd4a8fd3d55248484c34e59385ac348491ae50ad38a547f2a5d63d482ae45ac3441572e51fa22deaa90b58690572952eb4982e4cd809ea8d1eb351eac50e55cbf43956a62bacdf23))))
(br 93
(br 121
(k 6 9 0x2b4b90b17aa4e4d51949e1295135465094a8b92129593c5c50d19909479a8f511d84b34b99387aa1343464388712e6a24264e426332123a4c88bc758284cd50eb3)
(k 7 12 0x3d4fd21327086d0d3584bad2a7b095294b91094ab36020b9235161c48d4a9edea14a56d9a631215c8812554a60a1266c042c4ee5987b4abd64e54c45859c06134311622d5a14af54a9ed0e2cc954d4529666f2c4315199ea6a14a5ccd46f2c65a1ec3d4d252973351666f23238972b1a89e44650d4087b4ac25d717))
(br 121
(k 7 11 0x4951942d9246445b250f091174d5212f84097c874a92545c7d21c8597d92f5037c9e12494938879ac24d6424485632521c928a5cc6132785896a4a98c2d273f443cd5f6cd0a91fa4d5f63ed254248b8597c3050985c9d023f472a430b1536324272abe424b6125a5c26167dc9d2652c4d5fa36bec36a2d0eb9)
(br 133
(br 67
(k 6 9 0x2127db34b92423d66ac526e9c8f54265a182f5334568b93693262c266a3347ab14cf57135848f5424809fac1308cd42622495174257343)
(k 7 11 0x101649cc408b16085897c589cc58c9d92f52e48496a7d87da135711784d0ce62135793b34334b94089894b92a3d430f55899b5764bac315ea5c873668f5494cd2e4c57587318af51053a49562bad1e6f05fa7a4e1d32717dea53c55e13276685f4a41e9cb055c93719b252e48489ac263292d5dd693))
(k 7 11 0x5c9ea8b252fb15240c5cca5056292521329abbac7ea02398fd1faa1c15726692719d4355c6b22d2b7a9012022fbd4ada4a49e02cd25282ae527231f611f831096499a5cd4dd618a8b19afb2ae212c5a9bad0e3341927317e56f512727eabcd59afb10e223532235b6688f19c7956d2b27a1e656f52570964bacc717)))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [106] [] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
