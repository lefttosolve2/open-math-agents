import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H1`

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

def rootR109 : Nat := 0x3004000800000000000000000000
def rootB109 : Nat := 0x2000000000000000000000000000000004000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val ∈ ([98, 83] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val = 217 ∨ x.val ∈ ([86] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 117
(br 106
(br 72
(k 8 14 0x798548db29475a627294a8491861a0a3a94b4e26f520f1522e838283138b9be8fa364625a8ec1c8e9eb1f69c24288e2329173791e8989341e5245c77a3e4993937ca44acbb7f8a3146bb8b90794a5e5a4a48f9bf093be464740a74b77c5c8bc4c8f095c1d263bd0743ca5a624c94b4c50e5aff11b50d0645da6f773c3453cde1066994f56e7e47cf62e46d1d7f88da46df1398da46292872063af70229526f5c54699a47177a951237414a48dd3c61a3af78393d48c8bce49e841cdf2952441cdf41b2a475f21246d07a09179ccfc8b8c2549290de3fd064e236734f2522368220c8d9ea3a1b48d9cb7e264cd1b20e939bf29107949ce2b66f28683d2cdf8e8379546d5dd447387f24e6f39c8f7b86f2be8f2267f8b91b6fce61b05)
(br 93
(k 8 12 0x1561b5214688ca461c46196a3447cdf96a661af523e11546c7e46f921a435ce11ac308d1848e86a0c40bce32ff1e60ff61cb52e4b443acdcf0711a4c8992328d1332d3084b5ea5ca344b5ea41cfa99909211ff2b233330558ca0f5109783846c1dbe41d0d7fcb444d194690644cdf3f40c1422e7fa649582886a32611c495a32ff41d2e53d131321dd2b1f558f54644b61a25abe98633611418990d3d51991b7c1473b3ce32ff23250ca8b7e471f1315053b8cc1d1b09)
(k 9 18 0x3d455a3222e8d205a70d23e69be41ea61469134c8971ea47b4c6fc4d030513a2132321282a74a34690d0f649aa49d738839de9328290a348693a816984ec142e50b0d509173fc4693b050ff84a1a1868f3fe0a3fe329722e4788d2163e3e5ded333cac7384b9854a1a655921829c53a1fee708783b4c41d5138c15522744593a2a4852748b25b9c44dea7b88745e0e82b4c869fe83a0a8c91933a5d021df3941c41d1e275ff051a65192e4588b46c8f92977b4d0b0d0d33f9161ef1f3fcef4284585344ca33f9549d82965431d0d245ca169a464b44b48d47cdf45e42491562062e8b2528f9296fa2ea102648d3fa863e4b48d1392aa85de46450933236fc35ea46c9caac4ec8c13243c4da62ab434e50d45646ef7c90d0fef54ad190fe2794142a2a274853887a92b8aa3491a64c31f11d8c9514a4bd28e9991b7e12184a12a454a74869ea8e8a19ca267f22628434aa63a44c50c66733f0ba8690995881286728f2329588c9fe361bc7f89b9c7a8a98c8b0942f51431991830d049ca8626df8281c4618fc2491a3695c148292b478a19fc97215cf0d7b84760ae91ee25e5a257218288573c344690a5488d3091d25d0243543197fa0c2a4c2409151ea899ee6fc2412a426827f212a30fe838a2c4dbe8b3091b1457a9fc8b40c651a232ff2324b440d0626df1525453a7b9072a3197f9bc45519839197f92328313465be8d8282349d215ea184858c94189c24f711a3d5324293b1f558f72569395f45cfe4dd2b24c8b47840c652521317a7c1c8ac7da64e4204fe37d172d0ae9fe5b073e40aa4eaa48b25a57e4e7f839197f8554642e93af56fc1542f3)))
(br 121
(br 127
(k 8 14 0x11a4ad1f80cb45d8e59bc7429a8d266827485dcb51b11a23eb3a368315808a18bb2166f01266a1a5aa593d3466ee98eaac41d2b46846d0425a8da094170c1e2a2349ea0454503073463ab5071968388bb4ba89418a841cb454cad150a1958711766f1d8082facf1d74c14a0840a4421d2249d1b40ba44a95240a7a0f2b9a69760a0b5284792ed3412a40ad4bb3d10250cb5c226a748ba691064f52d509ed4a0a9429a4509745097648a942a5ee5a8a12e90a74a063a1e44c4da3085f3c9ec3ca3c1e4bea324e2ba61b29277b96a254597099c4b54580a3a27a8126f5d709012ba1fcbb40b869a4906fd051d409a2535c221cdf26b611a2a09c217d034d3f870a549ea9a59519749aa821fc79689025048fa9f3528cb530922e91278a9c21ee818e8849b42f9447ba443ca127bc048da8a21e12d19aa151b19)
(br 111
(k 8 14 0xa08a8aa63a8122a7a9133d6123849a8838fa3c4ae027088f96eafc04afa466ab946ca0aa228b4d28b3512da6c760281cde328d01ee524b683137a92511b5293770cb60212996a94e123612a110254e52344a0a729ba063a454f51031981ad44de3a4a44e51737918a4d3c34cde360815269f1b1414750215c5355d544ce2ea048f46cde32102469074f11a47693378084065b534a44091a41c6c48e53572528d9254ec9c2032d544e22751b4b53223c47632819ccde2705)
(br 143
(k 9 13 0x1154b4d322a80af44b6028cb847a830a95019696a29f293840daa152841ddd034d8c9ec2acd3284ba34e0e2d4a12742149d80aadc20a980a753208b4293b015ed049a913a0837d34514384f28fa6c0e322c28cd342074d8cb84699eb418a91525ae12724ed2334e2a2e3152ed5d96d345c89ba3cb98c88f0fe2fd7cf75589cbd49d4dda73528a11e55bdd0e4e9392ee5a05fa2a14a2a5abb1a696ce5ea5c56711e87102b3bd62b4180a3440e46698810818c90e4ea34464b321c9d40ad4405024053ad3a2896a847091940ad4d3948459362ee5a152d30d1a6a368b019b9393dc45aa24ea330325aa2871274b3d144e9176f99811b5d30a2c9d2ec26e66859bc05571d1ee40d3a1ea40d1640d47375091b2751523492a068aa056a11b3940cb511d809c2851ee9d11d3c8854591d7b93b2311a4e88d2760226457dea8d8ad0556f9)
(k 9 15 0x1192828289d7cc4c4de32f71ea2f42153a8d84c5c80931848a0a065a2e4e134e2a4dc4093746b863213b414b49da724ad731513d5c846c9e6f1982c1c4689d7c92d1565c9e49d828469c211ab92ad3782c65ee4145060b2716a6995382c94535c212246ae43da060b192125aa32698d3275394b60b298384b5c24dcb946c64a09325051af517a384bdb28bd2768226ab946c262e1c282c645cc9469ca41eb231eb418488d8c8ab1574126e55a1215735505ea8d27c5c25ae123632264a0a35ea2828111aa308da09e420499a08b946d1a91829057cc9c92a2e4163614da0a048da6e8d8cbdcbf4f2268c9135094f46c89a760a50c8c9eb1355840bd44a4204a52369f2d7aa8423446a834f7a82369f2d2bf4189aacd314529f03408a52b6282a297485a7a3557198b8055ce60b4f8dc0449ea645d275582ae0b4f8dc65ee5155f1bc4752d4093aa11274e54b29e29ef72bf39a99bd022bf2752d3b050854e89c917a7ca495a731d40b4e0e7f2121fdea11af547434a3a46cb414f7aa361341558418f6a525ae121228539142e1b7c74a294f26b37818bb1fca2a16128d8c8871bc338e17291d5d8e151cdc9692d25a3966f1946872cde3aa124a8e9399b86737c144a496c14d2468814ad3726f398eb4e0e12d29f058d869dbe3b0120a8ec1c2966a4dd3d828a93d9334ac2448b2a480a1503378e89ca6ea310ea6a6e8546c65ee8f))))
(br 111
(br 130
(k 9 14 0xa52640e2578da1a47a34af937459132268b5f90d24c89a356a44d2e8122633636266421b48ca35423d52527b1339c7aa34e27093721b2708d102699bc8c3291e2a45926d031311a4094a3f8a11ea818c8af95245a04d31b9c92349491a36f51033d899348e14691b73c368e830e909d83a26e1438274f2e95294123689b9d322744d632ff2324666b1b468599071b2132323691ba48dc1c8da530da387ac8c4688d4091f1927a6691b1320e2364e89c341066910649b9e1a10669669354351b1b9ca44466524648ca048c95e6e2342648da196e1a233290812b91b0d0f54688d3b85741cde462345f9ce811324dc3bd2ce740acc94a1a9ba8e0e2344c8e128672650e12851a8f2822fe722194154cb28189899c3519121a5c1dfebb1521ea9d292b53c8839e64241c5282ec1d133a51b413090709d13b3f89886a360f5138886a349d709191c49491e1663739272b8ba44991a38893236730d4889bafc9b2929bbd4a48bf2a2f526e9b9cc4c14d391c687070834d8b344e0f2511350c3c9a4a1a267fa09431371328707b8ba44594d0cf5d9f8ffa8c65031d13f90854cfe4a2333b13f92d4d434784ba0423d1aa308c996e6476a6939b9254e82ecfc24e7f1d23b2d0992354620c49d4e6e9dc844d91da1a9f337f8145032d09996a744ca7299c345650214a409332da989fc74a8ae32d2731946cde262bf132cc2c8899ed42087a194ca9a7e86c4c2c8f243522934696c89966498af91713116435229346cdc1a4812347b89afc468d22333708d8cd0c8651c7f464692ca0e3701)
(br 142
(k 9 16 0x97101739e41e57e40c8325e3241cf54656a810ff09d2ec05ce275030338d6594ea37011192d5a2ff04ed452219c792fc351a206bf206b548c869734dc970ba837fc6502511094053a49849c6c9d202819148b46897202e7528e712eb32329317e2cdcf0128683a330340cec738d15a8b521a73a456e25c10a4dc4e0e86a06bf39c7aad50252ca450e1a084916a8c7d0786841d0dfe8d8c88141cff107a588191c356a4242460e24612236031b212176029d2463c90134939215230d025d0e0e80906815f91324ca1bfc2050a2e85d4e82ed0dfe86c05ce871fe1a30325668c26461033940c919a30911a6894b40c357e235033fc3453a22d211a238d451b0d73af4848bd0858ca052e10986c8c478aec1c4fe0683d150251445d361b194688d41c2f60f290794688548c3444e0e20c9bc4e02815f89d2965163281041c65024ec0d6ae1)
(k 9 15 0xf54050d257192945faf48996a44d7e4049114393a1c92a1a818cb84406267f90d21b2907fcb61ae1508a5a070d10296b856a4048697a4353335099204bd838872461a81ca57e1ea8489986a444ca12bb91d4c7090d093839fe91a5a8cb856a202359070d0d1204266ca9186ca480842a4441a2691a661ae10838488386af57e692024c8436572d257197085e9c313464b509986afe6a17644d072d0839eb3917b5589afc436562ed2b70c6652273292565dc348fc0c28499384bd4190d2f57709919ec5289d4ca522d49592297226bf232e183870c65fe48c4eb849a92b2ee5a992564ac992757ebd84889942a525a9925a232ff6693ae180d0450448c660e848a6a8a96c66020918dafc43c644b50f3925aa8a330d242246330305cc66262fd19959198dc2444d034348fa269d5f84ecd243a3c28ae633019a91508da2b4d264e196c049b895b865b0d12243841976d12442469b012889e99a28e7620ca3a694441a1e824f52d59442d0449d2b3c901969019fd35c3197f93521c9911f8a9ea3863303106534e1489770d1415e9c24d487264bd21ae14185ccd50d48870c35770991a345ea822ec40a46521325ecdc9aa5291819fe21c419764e523290aa5d9223347713a54caa912ee52990b91a40f35195bfd065daf61a2064ec5cd34a22871f44d0e8d09d8fa2a4e65a13b3b9292105d7fc54369721753b1fa6a94898a09762a86a6602e7)))
(br 116
(k 9 14 0x9ca366a949392ee8213940aae3b1f122235ca2ae3b171a2556362fcd38e8bd2ec2fd3a11a6111ad155c763e48c68cb446d0446a442ad190ab30d051a5eb9447d3d464d155a371d8bc244d4204991a4c39bca57e11b4d2f455cd461ca63e0b723d1a5acdc8f88aa35232314a4088d489cb198bc0c5c91d4e92d08f9aa340f28d9ad04919371d5592d5342ac8f46cd455c75a62834323ad346c22a8d2aca60ab8a92ea529a8e9e4ef237794d2f41a57a47d1b3509d2e88334c2a4bb378d85ec6c54a744e90aab91c757f011154651a2352209334e828d2f5ca2fcb50c35f9a625a9ea06329125a5a8815faee524dc8f09ca3e32972364e9392825d4084b9228161afc25c8540821d178ca04a511b8ba36721024ec5c871525f2522750e8ba2cbad38ec1c274425ca80a36824d51b2822829aa1637091320c342d557a2caa0a6ae546c857e237355a96522e972d4911074bb942f612bb11fa59764bc065a23446a4452aee322ac61afc2051e4cc99afc4295319bf8bf8d91c68a822357e184d1204a98c9763aff1564e8915b8832ec4093a91818ab0b29aa0cc38d84691d3ca041868d48ae48ea748e89b4891b4197623a9169891a451d4eafe4e14f46a443fd04389130a99f91e834084f51e6911ec323523392722ac9d2049ca467e27e52dea8ca051f1d8b87117e3792e8111e4e85492f391537140c74478972fd02bb09d3492db29864a52da785f91e6912e37a0440a3672910a7ae6264e6361763b018389bc5d1b0e35522e20cbf8d8a79b48d8ca441849127e818caed011274dc2ed0ece286812a4912fc75ff05)
(br 131
(br 130
(k 9 14 0x29447a648da1a5c86f47a345a88d23da64b97e37a04668cd25c7f5083bbfc3351a7f24270855509bd4628228e428d19a7391a7f5b8b92048aa73291264091b213894122a9cb84282949be7e204e15fc941868d908992428d70b34cf2b0ff23cc223c9d5091323d0228c7f17e8b0ee4597a408cd52e429d388709e43fd1a610bf3fc6f469c45f8de813388129a9d23669ce41c6524e4ca22c7f2d502494a69414a64a7f4ecfc53440ce4f6274e2bf16a23546186a1d44a1142a32e8619275138bfcb31d08d21a6f1028f166b79587f93a869bc4092786adc4390234cc337a3e9a25a8ea1b511fe86a348aa1ae138895d04a795d336cb29435321a451c64254af290b25492b1b2e444cb35ba04474c39487f2dc9973c3473a2651986698d3a58c334cde8f9ca449ca5a2e4bf23cff1c24b4d39ccae2a4ac95d052d07f2d88d6995334cc35fce63619a23c47a8e9a1bd4bae974479023691a2a59a44ebb398c88f2745b8d31bd1e8126e205c2710ff506565042a49d37a975d9b9763a03d9fe9f4311e2fc7fa385da5cac34ccdb088f274b9a189328cd314d5499b53a7cfc3888f2e85d11a4e9c4aca647a8ccdc4088d206322e48f1a6a9a04ff39909371a71b27690aa68f2fc5c8791bcb9598a11bd461fc9d0811f5724ed75391724397e204b9274dea9336a62e44793a8713a9969cfe4b011023fc7fc9c92a834b287213c8a197f0d186ff2968fa8845e728f2fc1ec9951bfe5a186ff11ab9046521b9bfc46a3d474b0a111b1948546465216182edad19a1d867ebb)
(br 142
(k 9 16 0x4a51721a91122bf21ab51224e4a9698513456a9321a6884ec4d7e4e485404215230d7384ec94711528f20248a15a6870d1395fe4e91e5456a7b92b1312fd2c28e4f194de1a344a5a330d0e752e1b390869c48a1fc71282852c946760ca4e91f1323221a45164de17c6f23cff9ba8c8ca6e2750d7389d2457ec329a9c8e23950a3951ed34384dd31545ce4dda68c974a090398951388a89c5a2b509fb96360e2e547ce434937465224dcb1ab719518e76194b69c362e8d11e7b84bc643fcb2e734cba1fd1f23e72a514b25c44cfe4bce4498851bd8737509392cc970b337d04379ff371fe2cea21cb3f9cd2d6a4b443d2c94c4d030f65050ac35f8e5282545ca27e87809742351696a361271721dcb391265991b275864ee070d7381e4a18f8df4d143390fe9495b1fe9a52c7f8b9c41caa14388d2969ba862e096a194825a2c1adcaa1a08a6cde0285698a5c5c2fc97a1d349c8912d67e11a7f22c915fadc9c89734e9619d254e4de34cb38fa3ca68933fc61afd3f9b9661bc9fb9c61afc2867293850b967ed343a1632810812028543412f79344c34088b38ce57e21440a361c4a2a05cb3911a117214293b0d73af440851914592067e1022971f868e52051e8d072a14ca25c9ba150211ae522c25d37728968147a863213ae51262733fa586f47e32815a8912150d2045ea6e4fd3740c4c204205424dd1a59428654348148b0d7ee1)
(k 9 15 0x8a9cb2d1cad322a2fe1aff1217288abfe02093509541425f728f22aa62bb2629186b9c24cc31869796a3207f9cc55a6405197f88f91f3908f1328abfe9b0173a94454ba122e5a684650a93109455caa39d8809caa343842a44bb0a32152223d76f51a7150859f91e1f45f0bea124546215a6e58b87fa8424c4251ec38ba5cd308f9288f1762ae75294528472b4c4b5ca8abfc14b4ec952d808652ca7d27480975cae74cd0472a1a10146a8c5da02c37f97e1febb0468ff1fd323ccc5770d1fe44c5cace42e510392a2a4b51549682455ff0173af49292b08d51b961a23e92b95155a886b0c49dcaff5f88ba34478857fa1a910fa46846a3d9a335ff0105d9ea1a20651d150d4688110b0d21a8d9db9632e110210abd2043d986995f92d3d50d6987a95f86a056a13a42b0c50502b529a9ea1ad30d339e2a24cc3126e710ad3869665617e738bf39e7315132508995f8a5595a6f522a8cb848c881266ca25a9706b4cafcd36192d4e4b72142c655276d23c87796a65cf0d4883d95f3fd0961cb413252cb4f626f0d0f6a520586a12d48687d4b50d4cafc7f87912259a0625cff47d868112d1e6d29986b9d7729)))
(br 91
(k 9 18 0x7289ca9ae19fc648e9669193781894ce626f506f272ab898b516b2b474e59b886aee46f92a2968ab8d84dcab4699c7aa329112246e2611a910b540c76325f9f90d46486cac4093a8e9772509140a5a1728d204898b90da818ca467f393789922739122b9274b09322442a9e48ea769a92a730d16691c6c8eaacff050e58ca121565cce423d768e8519868991e8d204519133f976a123a61a46730d0a12063a4ad1d928a11425ca345d8ce45a042e53746889cfcde919cc660a4145a847aec918292309ba3d76c311f0346d35eb1708dce51d2372b82895a3a10237ce523058c89acb448a3b191430df3330d228e8519bc8f95c161a2ac53e1b0520a8ec64af86194655c169f1b2321fc6f82cacaf89d11ab92ae7f2380bdc39494cfe0614240c74bb13f102f746e72918284e5230529ef98992b2869ba468ddbc72a2695d7c59a2691d3e1a10b1910d9c92259cac25b0da794d045af66f1d9fc8c4667f0329e22e731380b9c3e50561848c1422d230d03851d9fa14792185e93d1701918216729b10a20482a36728b89842aac0f9a69e6023e5297288533a6c4688d488f9728bd80a2e061158e88b9cc4c47445ce49189c1486840c650d4891972c0c9ba1a4e87f17a8b8988b0ab8ecfc4d8bd45cde07017389cc4c48e1a4e626f91424c833a056a4753a13986b0d230511a4284da04a12763a41461c3522465cb0393afc5d9175183d46f5dc4d5621286cd4e1236f91c2408812ae831d5a880a1b330f62448aa7242c7517135f8f94344e5ea4761a910429ac7b1e88b2449d5f90d45428cd31b10a66d35394688514a8b55c0646ef)
(br 141
(k 9 16 0x22f391f33708d152837fc648e8e51f3011ff1d8a880a951d26ef914a469667f9c8f94743e63f0166aac4051a949094350120286a131d05589d2350f6180a72f977b4c455fe2a48d23e68ce468c74948a54550dafcacaf88d5363ee57cb9c389fe7b8a5488f7454a9091348915291acd958812a5098e8c3234ab26a8316641bdc15335418529031948b9e722cc83186b0bfe030508b92543bbda626e870833950eb509d43b4df23d52b08f43bdcff82879153015e96163441ad44ad1d7c8f54660b270b57f87cb4c80c8ddf150ef3fe0282b348f9013e50e5e90d8b88f404f54660b3946a8c7f99a30d7e6987cb4c5055f7cafd059c87ca0a7a9fc1ce7f2a49d7cafcff08d27477b35f28287f3bcbf8683f984a9335eb351ea8690d14d73aaaa0c54cd7cc7c434fe234bd4362b09418274cd3491af522b0919a89c1407f4693934cd4c35f8bf8290573c3522434ab34c22aff0faf98fa1ae7728f930c4e9524326e91a0af711569829dde46ef1528abfc454a9a08ab09d61afdf31f80a6411b3517e3dca43be271d7a868922e703de328d489a3352f43dce74797e2432377c761a4ac5ec7c34e6a34e522f68234c50d063aef84820cc373941848a6d062b1f2828a9418ebbc2452b46c65fe23422aff46d042e5de1df23505565faf4155469435053f55c8c46902d3779fe34c8d2acbd2aa919a6873fc468695e88355cdd7f1d8088709947422a693351d46c05df2323e204877792b7fad466a723bcff8e9ca434f526f1d21a8e9a48f9fecd80aac9ca568e90d4747d21a8ea1e02d31ca455063951f4ae2625761868cd19a434d28368b9df285)
(k 9 14 0x8fbe42f48d8fc0c77847a34bd8fc04236325c91e234b911a8f8bc144b519469377ca3a2be7f0b9b5a566f23e0a4a52d77869a34c30f71a63269c74f98f83451b2d11b19296ef1229b88f95c162f0d07d7c9230ce81a8b1f80a0a414a09cf0120282cb4cd55909414738ef2fe1282cac8fb94919057b97e779413e4e70bf344960f3033bc8e3f014e83e66e82bdc48e025d9014852972b9c5d923809f2203231dcd150818507012ec94b95cf1f16140646ef20a9590524f2b0f939cf23865a3860b474184dcf22747f73c8c48cfe4e8833cc7e0215487246829ecf910e405052ab9d76bf86886c14938bd5c8bd4161af717a30c61b4d3210e9d21ab57cc7c34d2380843b4c80a3b2386bbd464e43eb950529e26b4f809cb0326a405f22330182850903198e840c75090e74cc3434d4a2cc8340c1656f723a34e2613252b4e56ef1ee466064dc86a7a8ca0c9faec8cc743de732b82c5c40d56405ce405a6101a0aac8eb4c474e57c8995349dd8602e72987caec698a573c04275ce699431d68c7d1f25))))))))
(br 124
(br 127
(br 125
(k 7 13 0x192c31ca0bac3394619cb2783883404338cd80cce2222333455276aa5c39626404d599906c723e11a4e907a6897214a99e82c8e22084c99c593ecad0166c8432e43159f90d22a1a61ad50d23e88d2c94d33466c36022344ea1d9311998165c2848a6964d586cac436c2a690d6ab264ea3)
(k 9 16 0x9981b1c4693281a5c236227e88d6a823669338f28d3f532bb19a5552b1a2bb0e52ee3e19abb899ee2249ce52ee0e334f7658e517672a1c5d8e134841cacbb3092b41cb28d5192b394419871b11a7e89d6a89f40532c711b41907444d546c43bf626bb5f90917680c54809155dc4c11a79668bb4549d256cd4c91f44d0113a693350b1b089aecf7469434cc34bbd1319b0142821499a26bb34a349d256cd4cc447b91525680b3636cb12746cbb7792b0cebb89bf557411fa6587aa7ce513e7eafcce10a669fb3340c4351d42a8486a3a41996b57b9031564783ec04e54cc448692b474e589bf4d51ca474e593c1d2e26693c7c99a4f0d18643c748e91d3950e3950d4acf541d1ab551cdc4e84ad7c835487e9ab2706320e3ea97b84ebf419e6ecb818a9186131afb0c835491f8ac6c4186ad7d872740cfe4746185d31c852711a0f6950f69d618289ecfb111024cc99cad86204fa52bf420f3d90a2a7b886cae4e26c204a2c318e66d54b861d351d06d10e7b4a85fa1d1b1110e12a9761c1c5094afd10e4352a1fc8321d4a18c99a2683871186368746b55765345092a4ed7c5090d4a93a6f12a4e9a41a4e221b6153511379030f230a6caf9a4c68d152175421bd5f4dc8a9118691580a0e594693a8751b243f439657110a530d53909cb0711d7e83347d2ccacc90fa4ec0623334b86489972c46064550d12b47dcb113f49fc1d76394fd14323b338084299b511013951d4299b338fc45ee12b3963ef70b0c543eb963e193617791d1f4c311d3489961aa6564551d6884294c63839fc1327b18e66295064cc61d3441b363e83aee36e7))
(br 123
(br 102
(k 7 10 0x8ec4420d330d11a4788723e3701069256a7c6e03411118da3a22228a34a7da28586ad42dc5463b118f9de16a9f262708e31d8391146d0780c8c20d1d8f89cc6d1d1332b86b9c38a3a1c31d8384cce61a26465893a0e374120ee109947b46561335b9971f48c4cd9683c74a0a7254834a3d3a1574d1c53946c6e0305)
(br 112
(k 7 11 0x8542493c1c79826650a15e71d8083198651c7428e3ab583cdc23a4ebce064949288d274a8a15e71d80818e8d79cf457485284aaad50227242a358e4f5454e53b1d83c8c2c3274e9234760223cab31e4a03fce51da9a049c8c24ba3c4851d51a46c716651a021c49392f4d8e9239ca760f05)
(br 97
(k 8 11 0x40c9d08327da31b3549082769f334de3a20a9d476461a29f1934f8dc0425cd324a9da466f8092306f4ec141bd3a40b4e3a2428ecfc409aa4dca6a0b274753a6f648a108ea053ac94fc1c3f8fd35440c1e4e10242ccc4fc9da67393307f9cc6c274d32713b1d828409464e90a6f068a0ea142a7e6f0d1aa4753a40465c766e2028e99454b548e8a980a760a3944750a4e51d4ec444eadc72c6dce32c49d2ad506d8d94d4f5aaa91424aa8c2560e1fd4641421cb7076aa75931f)
(k 9 16 0xef42c044050a778a33ce3e7713a54a0a4ce1b3d0ab4e47e9e465ad42030529a74868cb80a14a99985463f0526669a6f0179937203058dd3c1be0a11ea32cc4593e47bce6e16a42a04ada8a9d918851377990a8114f798a14050a9d23da7070c71e6d5918f33549f1e695a65a613a639ab1f828f34149d3559247d2311d34e0e3263e919848f9a691a148e9e6444fd649563261a2acd33cc5193ac96ac9d0f09079aad031aa07bb0a74d5345e7058f93748c9189d355e70525617c6a9bde6d383828da3051a295828a153ed38684eaace72022649b8f34ec8e3f0306aaa4da354fa16a699a53a13d99c7d1b110f327e4621c6aa65a7071ce2350116a9f9bc366212f2dccb3f5566acac2358e559aa9f0856a8d14ebce124344445142aaca916a27ea2a9e6980842a1ca29d0f32028510b11289374e41e73780a149183ce0e80a1437a8e6f1130a348289d5b996079cde032339c808f321e0ed342a063a9b2363cc4bb2492b4c3f845bcc9b21c9927863cf4fd3092f238384f5e64f53323156699ce91c960624ab6c0446e023f497202799864a3ce3f0523e495e60ff391aa9791c1c345074f64b039d90706125c64bf60f230c99ec7c50861284d1698a13460b258492524a6ac24fd0284fef391992355a7072364e5253f502558b089e99cb2814ec164e116691e41a7073f6626120441e72929faa110392c063aa5))))
(br 119
(br 67
(k 8 12 0x3ec3d9fa83c8c41cfd918d559b245589d919f6f3042d055644d7e192fd20286bd41529d3d8e22a34f42c764613f1c48583c75cf1b0b55b9153ede66a8889fb23222839ab011fa44daac99f8e70e24294f2cc8c234a69f17e474cd21647010a991bcc8e90d474f59c91d3f552c98da2c2848ea2a939e466a3a65202709252142cce63a668510d18e96498a7af393a76461e70921a79c9df6a3111042d0e3afd23aa30f58abce4610afd3544268e9f8a964a3e26085a2c750919254c8448e3a89ce48ecfe0e09d9c8a964c4c6494f79c249c9554f8d5649e62729d22a42d3602f52a61528f20ea30b2859f8a91c45be0285a7c763613a9920e4fa1464b540b29d8ea8c5163aa0a46205418a8ab8496141cd188bce4ed3)
(k 9 14 0x93aac93a36bf11b8388da35e66ab2428e6641cf328e4e4049d10b1d19298c36372310944c4067298c6c79c551a4c5134053a10746e02854e63a354afce61ad3042b4e360996ab4c5490b1b12991c9e0e24669cbc69bcc69c6e2a236bf09ea653afb2563cc9f22238a348aa6636d30979d93a8db261220c6ab24648c928932971ce7d8fd35593331e7271257991d5f85490b1d738f322d931b08f468fd408c96a842a36834cb4e267d08f093bcd1aaba082760222de73320e518790fa9d28de7279182648d275e7131469281fc9d9ec9de70926693c35f6e10e724673c5441c99142fd1e664b564620cb0bcc8ab55f7273f9134cc8099299a36612822ac55c6cd5b1941484e13462715458899014cc9493c1c91a3a64bf491a2ad54b8fd1fa55b248ea2a7ea0e4ee36e75d830c94185923264b1311b419769908d98527849278abcc4c8f223d424751540923584257413fc6cc2fd0c93cc79c9e0e49e268ab55a6a516e42899a4e9d115476025ac6e4641c89cccbb08d2588d418d14f8952148d265771b73886a8df6cd))
(br 131
(br 141
(k 9 16 0xa087d30e9a4384e9524391a69254439667fafb24a0843c4c8ea9af530d52504c94764e0d2f513aa530e7224280a77870e33966c1433539469012728d3492a514a6c0c0ba4050b13a29468708f51b0c9ca0640d8ea5508a32069f5a87a94a6199c618f55651d23d0ea364cdc43846b36021ec81294992d5766484c50f0d404529252630d3f50ec9262414929fa42a1e9f1d3f881214871f43450acd0815d87d21ca53fb244590a438fd52986a110a6697668887334d1294a68d4fc8c264fa528a50fac3215260faa323a851764050b4543882a344a50246a14930952a5aa3950142a1c28d2624d0a2028ea150f3f2f899098a735f4689d1f532f51aa2ed32a50a5234712657613a991c6723d5091031d42a1cfe1274f1394697c89893a79f49c992a51468494d19d0ac32723951d5497684901272e542a1d1ed30e247849cfd254296f10ab79f6264e44cc0c8eaed4a11f1d3248e90e8faed862069f12a1e5324853146aed9ae7091a0681459264c92740c265a263ce51a22c930fe45a7424e7682a34a287f4ea64d22524c8999dc0c819a649c9c3d91622cb549c4cfa0c3392a41fa6123b4329901396267f0a9809cad30af90e260d69969aed0e0f6a927586bf)
(br 147
(k 9 15 0x619e61fa6f51a746187951c34276c34b91330cf35db541ca7992ef54089716c79a8d3a186798349bd469d10e2cc37bccfe4bb559212e30cce72a0461a74d531c21e26bb5fd0479a061e5266194624c4f9cb0313a4ac37c767ea35a824cbe57d3b37a5c1e4de0de9d43a8d9231c31c9d4f99226dcb035fcdc5495f2fd7618e6f518d51e664d7cbf3f8d51927f2552e11a4cc349c9e65da0479b54ce2ec1bd462ee52652264b976811923f8c35db5451a26c79f8f32526523a649e64b9768115f9d91da1c345d9e6c73c83e936f32cc89afc0fa6f79b1c95992265661c49561a5c326261fc9f598956196c2d91d324f30d2708e13ecacdea34ec144094d4f652186713853a186811c61a2fc619bc7f0348fa709bd3a86a8e56434d50d252a74c714d4f652638e130d3b034f814ad5599fc8693aa364849612d50864f61292a744f850a7d4a495433db1c494f294a8de6206811e659a743eb1dcafb0f327e0a4b8bb5f868c74bb468d56494510f0d20aa2bcc86b24a2aa31d3c825cbbaeb5494bf41fcbb326630d08586c761214a5b20a4696a7f31c508e221cb21c4d14fc744d8a56389cc15454747d91a50cf4fe1bca2a7a989fd46f31aa10e799fcf61fd46c94ec8c4163a648991329b72842d4c6ab241c6a6e5438a52044690d40d7c2050a2edaa870d5215022048d252852b872a06be10a6511d42a04d543cfcbe3cc4da041f5e672a644ca944c9e69304c9e4814d86b264933e8811e54a3f1e62061a29ac93cdaa206525f9789320a8d1aa33a045da646aa1d7e2044e9aa4161b2b2529184e9c60b1d10e2827d4cb944ea1a2a43ea629d6ab244c53a8e86aa34be3e84ed4d23439293549d4dbccded3)
(br 129
(k 8 12 0x121474476764c91d1f6522048d2658ebf27e978c3a682d63b2f7992149489cbd324be5244c26e5f1d18663c944fd8729b4b4c4c6269091311e4ecee4a0c323e9a55677458e89b30cbb27e52e723e47ca2cbe4223ec314a2953a63cee4a30ce10a184986275c215cc7275ea9f94bec4f5c24ece108d1e54a709eaf3a293d17e61a76bb1163d5029f948bf27a5f53d3b11a4fa6d8e13e28cfe324fa52cec4ee026493ec309ea8af32c9929b4ec8c3966226cc3336225753951498bf53d91845a7e522644fcf446a023ece12653ef59083c9b43393e649f4949e6324809e676a505f91e9d808672753e64b0e4b37)
(br 159
(k 8 13 0x3851d23b0519ae70c94754a708e1193091161c52f1d2f884aed0e23a72afc8b0f66aa5d36630f538642848858e8849f4a2b842ca12a54b8476764dafd0563a4c4750e2729d4dd6a334e14760a26c9b93a87648cd1368499cc908731e1270b95f6a3242514b1a8a59958e74dc73d163a4945b60a8e87d9ec8495648276562763b050cefb08f5092a4eb254632440b9d76c304ca6c2648772976f50d564976c39084690a9b11e4090ac30a90e242b96a6878eb4c80a3a729375a8386725910270932972ec46a76235c2404bb4cb1d7e4248114a3ea74bb6492b4760a1c4d52648ea7235592fd11a18cfa4d87d4c93743b95a713)
(k 9 14 0xe109926e91a1dea2748f7088f2759a105324de9d61c84485257da46649234acde478fb3263f0911343873a47451ea6194a66ca47a98652b56421872510b1d44c334a545c8dfa21a235aac9226bf0a17e8872661a12e9914a8d6ac8c21c995f89f30c872345fa661a0fe34a34242919fd1ac913221d1abf6ad8e12bb11a44cbf709362944d87d23499898729c49970afc9bc149b89966bec2ed4a709050614fa359a2349cc142c65946b863b23909254742657e26f1d82c4c285025d8a14fc8dfa4ec3851a4cd0c496768fbec28d1a23a8d798a1234cd4f830942a5235772384b1c44d1d4d85bd1f1d038c766f1343891a94436562ec6f2fe46c308161851d0d0e52c7421e3a5164a17687176999890514a9917e276de879cc4dfa246afb54c71aa19d329b1324a54513ad54394a1ca99354fb131234e91ea288f0a925d925db569e2747d5fb0c9c89b9f44392b82a748d8088708f3e93a99728d55dbd44a49d3892f14ac747c764218f251ab314a421abb476534302648d6388d6ad75e64c44692ed56484c91ad55dc8c434fe3546aa657e1f4a50ba86b0d1f2b085498bb0613e98cf34688f3543cca44753d30bcd4a061ae90af312163b94bb4ccbe12d3)))))
(br 115
(k 8 14 0x222fb202334b78f9f68b11107d4ecbc3243e94b014ea3e2616e7ea9420a2ae231d8fb345b892a227d404e53251f1345ccc868a525286b0c4356e08799aae22cd8faec4c9fa4bc4bdca990c90fae5928728a964ccc43ce6228f89b4c26ca51369d8e899222214b78ea6ca788f9bb0e0230ccd7d83948fa7c944dd7e2669f111568887d4749d80899729932f89c0c4749d2771f52868c341dc8720d771f668478ff2b0992575f3fc3466a1a5349d434ff1f6195f10b2f0cdaac7c1f51e0fb5f3fcac274fe1fd4a47d9ad110e22d6e4cafe271b)
(br 143
(br 129
(k 8 13 0xc3136618fa99061d363655b242d5c222ca37a8c93cc64a8c7099a52a0e4e13945adccb0ce7290699898cb3cc799154c69b331964c5e62fcb5324835d2426889d98c953610a5193aa1325873724a659e618e94a8c55adc4f992cb055a2dc22629ca9e8b7abccbe1e71d1c249663370ae9e5e6f50a31fc4f79a746589d79b25363852924a9d61c8c849ea4f6264d909929090679c9ca64bd4cd13ac3518c3070b9626395873d65bec8992927612485613459a11ecd4f49d70a3a1868f0bb2f936ab2769a53ca7d542948d2659a30e9abb29e939869f326361c49ea9e618ab4da7c4db259626c9f2ec4eb251d9289d294535364ec74a8a525449d9a840d449d9ebd5e705)
(k 9 15 0x558ab41a034148d050cd215254e56e658b5324ab88864c3452a3a80992ab272415962b31d4f6233799a2c344f55597e41482bd43496d3eafc7a97f391152151a294992359b554186899a869eaab21abf22a3368305808bf728f521a8b64c6c658e1295422644cc9480b2c46d06d582841a348093141a657e19a4e91b414744c89b42c048355b1c5f8c72ad0d0c94167a8f92886ad50524e2428b19eae4f4d19faad6e2050d31c66aae222947a97e8743482b36364349fcf41ea5fc6c5fc250e52a35aabb1760f5385566aaee2a14a4dc8c1a250cca8716a9b8e9eb372864554a7a91570aac4de3a48cc94544e9ab057aa8c1aac9528ab70822cbe43aadeabb999292229d0f55d93aab1aa5593ac94dc586525581bcfe81132ab11ad5a88712847a94b611eaa34ec164e1949d1f4455921fcbb2760aa52629a91522b4d6486d2752982bd636f304eacc27592c36a827a813560b513942bef5384860fa52cf43ed860a9d798cd0cacb19622af579ccd1630cf533449e1329101669ea214cd849254264e9d1512764e285ea20cc984b554649c3ec4c3ec248490166c449389c99e267aa12d521266a26cb0e58489ca35ea66a8d8efb))
(k 9 15 0x1fc202cd272a55596a8b13d10acd3f5562ae46bb04e99aab80833aac4291aa3202214ce9b1164e4cf139bc0c212f55588127446c7ace4a7bccfe3f4cd1b48d5daae2628d039b82ee9f0940d0d14f7992943441aacd55dc4e464ac518fef51eb030ce1ab3f5d91b11a50b548da7eab3fc4e0b2709d384ab192d545846d54459f6365d85db545da65a63f4324676a9395ba2c348d520a7d06145421b25aa8745c6c10f39275aa19c46e6a834cb4e6e08d13961a74feb724a868811ee721fca925c438fa9d4190d5da6412e5da64ca1069921d3a55bf43f81846d4a86d46a1d76d59390944c849aad310d9c93e30c27586c925cd36ac9df620a55c4c419762753e26c27602c313af59b846bd41a51a4dc049f2ee5e9908b7a88b4d84ec164e1259884ece6269b13a26d16f5102c39bade06bf06689d1e5372319b3780822a9f658ab414a390a8340637377a9371c30111d42515698d30f6388df05938358be53442c76024e60b1b9bbd5e64147295138472a84d39e8f34e5eb370f3828f39187294c91a0af337845bcc8d8a5509a68f1ca4783eb95961f5e66f9bd3c3369e4d8e10cb37aae6e176993f455b5433602cb918a507d26d0672cecab07d72a65a629e4e5ea4cc6c4d8fad507d26d068ebf60b3f1c2669397ea9e1c2bb9e936214d57a88522cf52028d93c6f08b1e54aa19b86322c2acfe45d3c234863cd3a384f345cf480a6e46102a5156479fb1d132e569cbc1029d2348a9f5aa11a7ea0d010670cebb97b849f91ba39f532bf898f339488b348a9217aa7c7a9116689f48e1233426e4a9910626e02d527a7ab2e273f09b4f8899f5ca1bd4634daa0ff0929427b0944cfe4253ef579c9df6c7)))))))
(br 131
(br 100
(br 80
(k 9 14 0x23c34c6d478d340aa421a654991e11b9cb944e4c70d46a8c1b502971321b50245cff081a5a3c47c34d523686ce51a7f10d6f90d3ce4e1ca2ac360611e408f65d4b89ea54ff0932a8fe424f70d23c7f89ec261a8d518939ec8d20a40e1a8ea053ae10f740c6f409033d869a05520ff36a348f11b3db9d7612a8f11d3d486b851a6f0ff4a9dc196523d48ea5ef7869fe4e9ed461aa7725a849ee3846d4e9ec8e8379b5ea70a052ec311b3d8d5109308b220aff4a4da7b4b87e8cb1b1e6ff1e61446369a3c4851a7eb54fea51aa2041bd86d58e8fd3fdbe3d51d6984a96c3bdaa47b4c0e79190cd6174f6df4e88db9c7b98c434fd8d91d4087b4ec8c13a7b93bcc2971d6ab4cfe061c351d38934479747f91e8d0e53dcf5868c31edfa46c9cbdc7e87713e72e58e9941ecca9d51a1c4e61a24c877e8ff42472c7481843bde730d3f5961948d21a7e9fe4353a3f4ca775186f478d346cf74b48d41454bf41be4e46cf798c35aa13e6d25a8d25b0941484a72212499b652fd0fd5495172c744b51d8492d17516c265221c96a128d9ee8193e6241482c9c699eec31ce8d8ef699ef1d9cc34e291)
(br 146
(k 8 15 0x9525c4a9331b0952f5de7283daede68f0bb79b543960679a7481a366a9022a46aaed3249879aed1e34d271cf0337d3a395294bc4c1de9d6a9763f4e76f8479aa990d53fa5451911938516fa76120df40ad434dde72aa4518a9395a63f4e76fa763a87131264958689525ca96a8df23a7f1ce72a5d020a27d14637d0e1e731404f67924e40511819ce3ece76f9a41ee0644dbe814ea6c202995d8994b8970f7034eb0c3d92a438485a68f2ba90b54fe2526abbd2e46cf2405214ea9486840ad5be11e49e1a9551847a5286bbd2ee1)
(br 157
(br 63
(k 8 14 0xe19c93f0524efd2067e8f39e8a33ce5b0912795a7e81c447e9c27a86d0d2bd849ce8f1034153d888a38e9190b370c548196610cb39cc75022228ebdc52e7a8ec247a9c31547d4c8aa7a23b0977884a2b411f72f799ce2a42ce4e81a05ea152911224d9037aa05fb2911d51961133317a888c9c4c5330328d3639c6317693c8c1c64eb31234cc0d2229715167272467dc0dc30d1de7e831966ef848ef20691966fd48891bbd4a152a32cc5996cbf13186903237a838a447ea95cf1b1ce39c469ce46ebedf31896d2c5d93727798990974cd044a93a1bd332f0df4e9a44450e21b11349090d31549dc28d51bfc73896a12df1cf1b3dcc63d49126c6f9ee938cc4d94a532122648d7a83ee135d5298e462956623291cb448ebb0920a8aa3284c9c84bdde6d5)
(k 9 15 0x970e130d464ba5444ca3146697aaa44f89728cde37c9728cc69112221a91276064549d1ef0d1159fa4eff22a30a3d4626cc310d23cc2434b2e12452e10331a8c3188a970675d94669093bfc4262a8f51893bfd2ee12368691e1b4e75d88f3552ec323a395318a91d8d86f18e1a445092bb154b451c35fe2223ce2a6d17631c35aa9138a344a926129b0a444ba4e81b84349c24d85fc0cf71dcc61a37cbb0631a46f4a8671bc96a2a8697d1aa306f5188aa5a8d31a5dfe1a428dfa631463f51d6fa4cca070a8cdf2717e4c51d1a494a3a9137c0c3f448c74c6df0de358c3384c6974e85da6414b4fe2ae151a34255465d9a44b976c3086a8cde91479e427d5246cd50a96199c4792a5b7b84c97e9493a5b2364753a67818476069b06aa3626819ac4e98c5aa4dbe09924899329ac4c91a3fd3e6711b358ced517a424b32da3d7611a37cfc3386b4c8de9d037c25668f24e7b8da4ab552e7d088a3aa96a848b54b60f786a449d1224e952c321a3dd3f49eb68ca3423cff4690d4893a549a54628ce704898ce22cc634c85f519949f9e68f186599ce79b557639d1b1197ea9673a3c349f63f5ceff2127ea224aa744e8319266d255223ec7e96d52d56fa1c13ef547552414fd4351d4887aa1b1f4745fc6c9493e27c94cbdf630cde122f55fc0cce4649ca5a8cc15152264d8694e9415849f8cf1948bf42f8ce8c89126e071d6f88f12d49de6ff0f3358f347a44c308cc74c3739ca25ad579a1d762328eb94c31ea72a4c9b18670870acc70a4c8cb0ec26727e7b8c33852a4760624472b8632631414750331927385663d4f7619bd2e81))
(br 168
(k 9 16 0x1be7d0f53f4f2a50973eaa4951463d47acb51d388451b5fa9116a548a52a50e4692a37ca3488fd3d4931b0933dcf38290512e48bf6263f58613d7bc15c24e52d20b1b15225ce3297a854bd4fd0f53944898643bde9a466735312234a06244ff1b8ea0412e5d70889a5d211135d9134bb94fa474799cb0930c475ee72b843892f7289740bd51a394c3097a2e719ec244bb852a174692a6510a2975295d11b1f5eb4d11b25ef736cf43de0a0a358e5e4fd35057acb472c744092f3691d72bf5220b61ea1c8d8d3379e71323a0be43d350536896a3ae50b71b3dcfaf554a3c39cc61fd5201b4592051a7b26de67f938708e28d25491242993f4469324892b270439c4911a65a2463a2eaa5464651d121475ca7ec4c7ab0c72aa624656a31ca7084451d38a44f507990b85474b05d50dc261c9d2e2a4e511b73b0c1b4a97a89921dcb131372234b96843abb4b93bcd760fd738fd384c7430b5968917ec4c93846c25219ea5a8e9faa36fbfc918512648d6981f47728a949b0d24c532388f69648cb311af3938474ff31d0d236f8529fee711af51ea93a12f35d8f71b4405213ea641b4fa12af7619c48e9ea814b879bfc38a22c308738c7423c873891d40bd5521ff2d47449de625a1f67b27475ef0514f5d9a634e4e7ba36f50da8ec244748a4085dca4dafd48b5440e269392737dfe8e9113ecf34761249c2f35393bce0a48440d230914681c75ca3947f8df89986817e90948428cc3146ff93c146fc744ba4e47606e57089734c30e3a30d1d6991d81b9c81bcc98913968a92063adf386029d)
(br 47
(br 190
(k 8 12 0x1fa8dbfc4b51b54bd43ce5e8ba5a94c244691e10e47a95fa2a48d6a88da26fd4545ec25334122681a1a4351d7b8d514b7f8d36ac55e611440d1a52c52e5f034cc343eaa5eb3118628c8f4353244c7bb0d2a1e67bcc51d4251a1ce79ca47ba3cd53e872a1228cf396d2d271ce72cfdff110ffa59ee8190323a7ac551b9b9033dcff3551b9883ca8ca5aecdf1a634ca3a591d3fe8689a3d1b96c041e49594851b94f7478df2262548d51cfc51c9dfe2634b146a1c9c94c0e1ae11ca799018e8f33f496c062611b4caec96a7e973dd8634c9716b6108d96c043f92f417a87f2528ea5dc281)
(br 201
(k 8 14 0x82c7c385471706fb85271bf099e90325ea0b4de618689c55ce4f454a3c4ba0669a05ea1ea84a4440cd37aa05fb291ca7a89fa2ef59e839cfe990e794a82a9252a0a45fb1b0f33f839c8d9f98cc34b84b9ce6309b9fc4dbe1cb133cd761869912a4ccb44c92f50d22fd03c9a4e14aaf44fce5848a5cc4a5cbe2a9381e696e1908f396a3546ff0814c5360ee9912e8d205862728d11a48c97d2d3331206699059ca05ea2872728ea1c0c4692e3f9313cd2dc21cf311fe93c4473ca4e11314c9c21be84d0e53650f596a73051fe88a2e70898995328d48c343ce5a868f31e72737c129b8c9dead329f1b18679a46f79e8699ef2f1e72745d210d33de5e91d768237c1fca649c6e8e46c8d8ff96894a4612df109488c32be97c252ef7a185d92ec30f52d936d30f59e8972451a631ea46d224ba4e7ed5)
(k 9 13 0x1094bc3de2245e133120a28e2e4fcc388cb484c8425cfa25ca34a870a54f21e6bb25e9fb4cdf28d223cd1e206f51ea61bf503290a590a2e4a5059e92730c40a0298bd69a4b5297e898aa4818ec6c28cd393a36918b1c9c58e473104c902c3b1cbe9a26303a791b242212b1d865298c0e8e2442647b81946e12127acb4849ea4452270cf44a8e13c9114892f39cf74ccc69626c25deec32224a48d848f798a446f8fb81b86870d2364b4729c33f4b894a5a636f84c91a31936971cabb27edf898bb618fb52c49e96bb798938bd22290a367efb46c21d524c9224bd2d4c52a262909e509262e51ca79cb51b4b0f23491a8e9ca0ba793950911597a533f11a84c9dc34351bfc8da4e2ecf7121adac6d397879cc69e24679cb491b7c969e7271ea8aa4293b4c91bdd1b9e90944cf310991b7c9ec6e8e2ed1b1154252779b4c96a364a612df24e4bc9125e9784bde86d5)))
(k 9 16 0x97a64931468d0a912e713e8953c83ca4c1f5523ca64cb291366192729681a4e8d24e9970c343d9be5184c4e18aa5b4b25abb25adf1c2388519ee23274a8df226295e6bb0d20d32770a8d1a1c2384c28d1f41f4ba79186714bbfc3ccf64a91a0fa99234953f83ea6438a34954b84d9ed52d50fa5181ff1f18a94fe2648d1f47288d25586714b8ff0714465a7d5484b51d729f4c33ca3c5a8e54b92d12f41207297a91d152d30f3939fc974d8699eea92ec4c9ee7aa5d862523ccb3939fc8ea529770a0454902479313cc98c5d1a1fc4c4c6df2ec25b014c51146a8dfe3f44ea532d1e6888fb3ce533d11b3566220652f511b35529aa91b4a65a2648f1bc94a5e7b1317679bfcfa1e64f6229d2230d0993ccfe18d2ed512e1327f1e48d518990f2636fbfc3f8513e9313c8d325c7eb7cf540ca5364b44bc349ca52fd12d4ca4643622f706992e81948819c87d2a486a3662f561839cff1508f25cdaf527a8ac854a485392755d3d43fd023fd1b151273dcfe127425217fa35463d4f708d90a12ff4b84b947214ecf44f43ccc5324f4989099ea8c84a5d1a0a393cf493a07314ec35c2152f54243cd134753621b29474f76184d89761d85ea8127a9687f0d2950f69d23a8d4d886a3b030993d91af76194d0bd84cf434de67b8df7fcb4fb112964551d9b9091e6f54751346c8d9beff96c0454e7e5d93f6f9a68d91d436062ec849f4a577811b0d88a3ac37b85d07d4c9144c91b0d0e254d273eaa5ea3dd031eb2703fcd58ad2cfe5d9a6a50de818a969a6de73111a409314e53f11b273f89b8ff93a3546174a527a7d22e4c5277fa344351b1d4b888b951d4eb86fa49))))))
(br 121
(br 105
(k 9 15 0x1a431cb993c1404f17d0b4f4e468ad4d20fa3c85f42952b92ec74216128a8a9214912864ed509d34834aa72782893ae49d23c284ca2a4ef5c8ef1fd3a4dd1e5d0ca10c4297cef5c893c953a479a63a1eb4f1531512b093dc928912f8a1495df276aa1c4b622829aa2228522a8cb55364555d22a4542f8df1993d3482a22444ba36cf57222b41061a08a0a726993c141852396b55ea12243d443bd0ea107928425a9e8b5c9224d8d44d849ae49121c9ba883fa1d425113945897901a79950a174f2214870baf55083969e7a94d5c8fa8b10a935a88f2147d4897e3a810a9455aa1bc37a44929de87938c70a22565ad58486a9f44b5aa49285ea991aa88a2a23e2fc144e8de48c464e44493c1488a4e98c557240ca09ab2d20a6a9392a727a0c7c11e63dc553a0c55ea1eac723c4ad1f110bb48e8a184712465a0db315062ad58483f8de912ba22c37d4502b906f40a6c3e89d31ca148893bbc6f5c90e43146479724d90e11e875091f10e7f23ea2510d12052f9b8b89034e5021c6ba8b244b5a14a0937409e5721474f638673444e66ee54797e3a8d1ea8a9254552d25b2924f053486386d47847b465a4a67b091031525a2062a94bd65e454a8a73054684899c5d122592a2455d21843a51b179ca041175151b394088d4793ad18e9233dc98a3240892bbd0f270fe3695d3091d48c244388a21cda40c55aaa5)
(br 125
(k 8 12 0x4152925309384829c24557ab908d2f5194465a8abfc2e8f546896ac681949251c3094a4afa52b7c153a0e14688d5c6836326c4f541b1a967b7f9514a4246c26522a84a34a105291b3d8aaa22c29ec55193d65a84dc5aa3fc872745485d7f93a9913d8493ae113a244e1164284e1a0a55fe8d282425c2bd51c9c4ee121474112284b564e1159dc24f50f62347b296bf273f9094ec3e9225091a3d54b3dc9d3e143548888992362e631ee972d11a2345291a8cd8cd6505513dc9dfec7)
(br 90
(k 8 14 0x38964a93444f84de4eff2750e1ee8724d722547d1fe5c9b43e9ff2d2742e55268c74d31113a5c9fe3fd7628c57d4b29669968a5a1ea2ff2e4a59469d93843ae5ef051a2888a882564e61a089588a8c184d1a084a9f46988aedfe0369ed7741103454db115ca3488a0a52e3a7f939414b1961a5d05297a94120a889f49b93743c7426e1ee971196a2aff09cd2dca52e2ab95d84f51d45c44f58194b4dcb97ba0484a2a1c5091ff15a5846a04a5bfc47511a5a74b88229e6ba3fd2a4ea8e4e27b110b92067b191032513a2969bb948d27d7216fa2c8d3752d031d7b89da5f4b11a22d0294c8c4f6228ccde06e1)
(br 80
(k 8 14 0xc78cb84a58e16388128cbb9bc7451849b1ca38e91d0fe3c8d528d3b237a82eaec246e21ed765182abfc2ab1cd53fd44518871ecfe9d828bb0c770c65cb2709c8a1ce5279eb8632272b914a5cc9e0a4e4438b993c6413b45d7572639ab2311e22d726387090e5318d3a21dab4b08f21cc62a67228e4f378ebdc52898c8d297a89e89d91bd41767b197096f18e489bc2958e08b206ba5f27d73238ec0c4f5c22a68f3fc6f8e9294951d91c241fe93a35465d89ca358e26e28cbb7f87163a3413ec77ab5522274ff0ded523a6abdc3fd324dcff46a8d0e3547f9ab2726e6aa2c1b6721ae4ec7102265fe63aed4b2d)
(k 9 18 0x8e9ff4b11d3fe96c71237aa7657d37899febb2971527611ea7d2e3af7091544ce3f8812f499a084e87b639fc8ca82a8bfe9609da89fe46176ff9bc9c47553408afa97517f848a97516a8348713e9224352d3a11e4ec74ff4543292d545fe5c83885148d74bd2553b2751913296f5296ff0919dc547a9413e9224953a3d44c9f44994691a8c9d8e4e440887548a5c053a2a54b4e5231d1022453a245aa10e48a8d73277b9bc4e65a50d3b8a84b46b9d8d597d8d761c2c710ab97b8b910a3db1c3fcc7b19aa3d9fc214d63daec63a8e4e2629da4ea511e1ef3d63b84938798aa5aff0b917cf64594618c8b077258e13188618d4a7f0813554a479fe7b18e3fd465f19d8c9889f25a8f4be3a3dc8b7083fcbe762a6639aa7f93854cf3274b5ff4d1764594687a587b172f740c49dfea3172708e12448ac73788f3fce10a52465ac708f3fe2221dcabb0de0d633a7d7651c9c7092210d0a10e8f1c24da4e6f5193110e4fc7516f71113867b039b89bc74ff29688a26c71378ea267faec5d93b6388ed2d171523e9d838d2c9bce63af70fe4883d8cf515d8ff518c71769f13a639aa7f25a4e88cd76a2ffa58c7036d44674faec2fa8e6e13a466a2c70f67f071aa951504f268a8cdf278291d3d4bb113828bb88b1c42aba071aeb557614630d7496a3a38aed8f091ea20b5d4e9aa1fc3c97d8e1ac6a9fd7613a9b51c9c8294b8e91d8491114645cdcb90b7c75c284b1ee222c22d5197c742e64e4dd518ec147097301052cc5556ac26baf714f889ea116b92aa9ea62c718e4ec44212a89456f7084ed3e22275a3458ec0e468d)))))
(br 114
(br 112
(k 8 12 0x1034693989c052543451c7407f4090b038e886a3a8104d926852a6979ed02bd4b847a5ca3222a98c751bdc8691e0bf174ee6f0346c649389fc74389732151890a8dfe2cca37b9111395cc743d973192233781ad422c89a5d0212f4b8683898c3dc9dfe1ec630855e88b2151b130ff4ec485ff4b389214752527755464484f34142a4d8ebf2329087fa5c7fc9d261332707d978ff3b5991909d90a7f1710d9dcbc2143893242d2e42ff51897c349dc6606fb)
(k 9 17 0x18d3b276748a311ed32fbd44dd0a911d223cc714248a8deb170c61229710ac749880a2b3b16a5f244a151bfc44cd33093734ce22dc7123c8b0e2a31a6855084793150498a82d330ba498aa2713e87f98d36262a89c49da2e853a5221318d97713232378a13fe96285199ba8c479d2d3438bf176e712e3fd7e7398c122c75f9ce2452e931393a52e1d3719b8fd8c9cf131725f842a849b1735173839d73172e2a8cee33032c64fc2451e38d2cbe18f3f27337898a154541244a885da09d2b90f29ba68e9151389d2b92462e2845166ead94546e9e232a0a728523e963a48c8a19ca167e5f43b4d031d05493abf1fe4ead4d343826d7f0312243b4c69897318bf9d8bf2069734d3643c7439cb54e8b8a2e7d1ed6539e5a40e3b130bb5f9412825f4ec2ee2649cb52e2ed6aff4082ec22f3781a2c971bd021198baed1f1313b4b94622e9dc4d76ff20612e5f1bd0222c9718e6131a6c699461771334cc2871ee3dcc61fe9749c2fce2c7498c749e2617d3b3fd19519a618c8cced1781a451b1108f1430d25a46c5dea4b428e42fb2365db9dfe097b1da70908d50881275f669bd428df62edce24ca327d42ffa0889a34899fe7d05f2edfee70b29f49d13a63a8a8d8988d84b4e229911a31d7e7d8e903da052f192fc81b9e2624c88a8c10a936392ebf097a8e42fb39dfe1217fbec45afc89b9d0e23a8b11d408a37fa5cfb18e7f95222c971fe8eb1d0340afc81b9d360a37f8a397c84518a32e9ef4109b81b9d72bd))
(br 93
(br 115
(k 8 14 0x42c6d0386a348689dc8d3ed51d25453b6a83b90c5f18d6e0be35ced0a8111a085a2a051b436462773f5994f1aa42cfda68716681a46404e947e3a0b3032ccd39b91d4ec2cc0cd38d89945c48c753b1324b6772313243acc909fa8eb4daaa51058d8998688da6646444a523486a6606cd10d47486a3a8297c86ced223549da0a475055091d40c9d8bf2d28a053e1a74d0963f8f71707f37ec6634143548194cff3b468df1d26fc8c3547196acc9fa4a0e242cfcbed343ae4ff12969a5a58e42294812f499818811029721c5c894ba5110f305b08bd4a51d4450a5f9f90d2e44b4c21dd2222a96a050d4b92d454f36121a5c8974fcbe859782e50d96dbc43a521ed733f46e3e1ed3f46dfec3)
(k 9 16 0x416262527b91a943550e0d584c8c6ac4d32bf1526889f5f8b92148f698296d3a8a730d17261861cde2e1c48543c8438a9a21e72d11233688f3fda216e61284b990d051a46cb91fe9712e89a6e0cb2906d3dae490c6e46a134d4a46c47923868c37fd349191e2fc96a85ff41032c8c328f32d5085d2427d4357e69ca5322630d22e3193321099121436127f91a5c0c5324851a22c86a428d2429991afc1534f4350e116a521a90a34359213fa664621c1b522a526652d36a8175433d4a42ccd3a69aa27cd5266521aab344cd3a0c9c3451a12269236c210d235a6916a9014ccb46fa5247869235722a6360f661a861a11b1363ce41867946830a36721f430a342834b56d0e619e44fd86a12e88d6a83d8fa434f35b1a67f4cc860af5099518fd2662612266a34bd109948914be1a18d2b44dfe992952e2229f1fe5ca3a811721fe5cc447f973418983499aff51a356a24e9da449492d8891b3fd1a3fd33135f8912220a1a6a163ab911e8aa3a29a2134b31ae6220e291296b1871a1a9e89ae62e8d09194a644a532a569bbc618bd2272db28a0c6d272e91d91861922811021e40cf634fe3296a0586bd11348cfa2472f246d52f8408fb2d0bf2361a6418daa44e0a35646a54b8871054f9aa40d02912063d50991a657e10eff2e47f973055a86aa448f172445054788da869391da7836a44952167e5f22daa87129416261116aa82515c891945114a5861449717c3c92e8b8ea040da875c8b93c8d5489213f5234a4a0c148fc7502a5186222c3478939f5aa4451330c414fad5a8a65a6e9))
(br 79
(br 129
(k 8 12 0x102bf2d41ea8d919ce48cb5246f513ae78e89ba465abdcfb13ae7889444250191a325088a8fa80a2c7f739191397a9fb230c7aaafc3589b3f89d244b62750d232808be8145b9e3a48c6393abf0812e5eeb50c316c930ce9b28bee233b06199cf55f90d7d8f50c350bf646335ce2fc66b9c6393a3ece786a3622990814ddea0fa9ba045cba56a4649b10ac3132284b540bd57e3d4275322746740916bf21240ad422dea4c94aa17d93f0cd45cec5c88e945029b73ca44f423d1b1d8c84de7b11474f55a846c45292229d04ecbe42f52421fe4e9793710aa194c35f6e1)
(k 9 18 0x46cdf52cf73841fe5c96dd23848db35ef0520a709057ba847b9fe3a4ff8284ebddc21ff051fee1a5ad41094750e47636e9385162528ea44e163afc43a767f9191fb1d4853f4b448c6dbee7172285aa35529968d58485551a434e8b513b217489d2d44a61a6aa85de1295a942f539c21e3a6a8a1948f582a2c749ea77824f4f50bd4e711a5abbcfe538d89929414b05142fd93845d044696b4d273057a8489054590a8d14aa12d63a8111a21d6a9d14ab912782884a0228a0b552951a2e4a550b55ee14ad52e47494427484a443453acd35971086b4486871eb0545a345287ac14a52b8fd3d50229572252b9295aaa1086274814a5ea2359a1eb1d4a47a99b053dad5be2941fd4afd0be9d936f703e90536a6d7e5551ae963c8c2156a276f51f6e11cf1b45854922511367091646c82c9c8d9f64fe333b48a345286d1c522a10d2205291033b0867d7f882a2258e52694d833a0433bfdc2b56f89110a245d20e29122e0a8d06d1c5ea1c5c2a10aeca5221052ac9c93c6c454e242cedea1c48570afd8e93095275c21ea1a47170a760a27691738f510af710e6687d5cc44668715cc143dc1f6679db7d7210af72a29db7dea811024e8817b89d29619cfa4ea05bee15aacc8289da448e91948652851524752942bd57e35442b842e50d35523051722661a415aa43672668338712dc9c1c4b7393353a444446aa68c8c4761a70c650a8d0e21c60a4750d6a840b55523848123ad542a85eec3))
(br 72
(br 112
(k 7 12 0x529863fd1b1917e7d8fb40c20646f7468ff12afb84881a04ff27223622f78ccf494bd44287d10224dfe24d8e45a357f1522a274a089d9cbd4499114ad46ff93891b1c9d27a817bc14638854a451b1cb2246ef11942a0a4bbdd031d051d8e323fc1bf2b46bee1211aa311a9311d91bbc2fd05a8bd428d1a61bee4e1234a5be97bee070d)
(br 130
(k 9 13 0xdf2272d1fe669bf1b0a9ca5eb271519e8ff1ce205d3019693b1d3278c866c6c6ac9c7fd1e537b11f44c748d373cfe021866aaa68eba64e5452925a8e91a69ba6361a66930d1d1a6e724e94a3adf7ed3c949aa748f527a4ea3ae993866ca49ea3ae98d86ab7dfb231ce27654e52f5938599a71d39e370d1a623c23d866f12661afcd21a66f25d0231d1b18e6d18f5d24eafa0493dc51a21ad321b4b1232ccfe24d8e27e6f5182350dad97da727093469a71b7a8478819fa5c3fc6c8991e4591b1c48f2fb4dce18e32a2c2d97e870e786a6422c772b8d28e9cea50fd23a7ea2cca4ba044651619d026393a8690d8da35bf3927210ea79a45ca36a98d191a359a12ba0c7c9cc6d237a91b14180c7d2b48e764e45b94a16eb334d022049d4cd044090e28cde691232985f698d14349d51a3469b564e49d19232276a9a1b3993939919bc334ee19a5b3ed0e2750d354df1f6189ca822e4c7b8837d05aa590379a6d543aa49196669a04a888f9cc363af7)
(br 106
(k 8 13 0x3dc388be3be769330c8d91b8684a526df7e9ee3dc499eefd21a89bd65aa122a4b5d27a91b49cdf7e852d1b7a9be9330e1abf21a4352608fcee22f761bec1272d4b9be8d92d2528ab7d1b86b9c319172fe96548a91325291a5310da5952633f84091a50bd4e928286bee4e63909444a126288a0284a35ee2645291a8b1ce4251a636f84c8c33884090cc31acb4529fa31bdc4693231c252f2322e3d5094b95221294bd64e25b0921294bd48bbf51da7893a02ef21245e5ae90a2424c694932f507f5294140932fd9185463a4252d2a72721e52f524e8ebbe1a4250d2027ea132311a30cc643c4437902204a230cc649d4b43c75eed3)
(br 82
(k 7 11 0x4b50109d4b652f512339e0248cd30d3989b47f98e8d7ad3448ce78094114269c7431d2e509a7297ace41ee7acbcc396915425f66991573a6473929698f24f469d36322328ad351a2364bc8c4e636e734e3ae903299e5e3f8848ae96e47416f8618af293fc8f0f731a052e32c3fadc36a3d4225c91a3a8cc0c91891a1e3adf2471b7389c99c9911997a528ea3da6fd)
(k 9 14 0x639fe30d3a5fcf4515cecd0c7919eeb2cb46987ba1cc37d8df2330373c346986f90b0d73849916df10d8d90d145bee710a45b4d0e2068b2364ed2981b9d6f1d272206e78692d19642bec86941a696e42afcb2b4dea22a791279ec645f9ce6992f2d7492740c3cb7c6fb9c939861e51981a5c505ead37e8818fb34d197bcf47d9ee288e724ef78cc346597e1668f30d2e3a5a613952da68f2ddcf2d888630ce1bc637bc643791e33cb47a9de7bcec196721be8b77845a372374afc1d26322e360cb391199ca3c85818511e48b0659ccedbee707e9351e1ee514650a23d16d38ea04283119ea2a0e79dd05fa39e1a4f50d1a661a5e73cb49692d3f50d7d9231870d5f8fd69881c35cf291019692d7a8cb8a91b3fdfb4122832bf4cd434749df2d1d2275ea7e8ef3d61abf1297eb4c1a711969fa06594c0d1b86b9eca1fa869e47ebdc7a9fe5c5239788f3fd872d07e9eb4125a7ecbcc340a1afb096bd64686986bf0c3889d27eb4c4e8df46dfe1e61ae7a6a648a8fb39e1a3bc53dde7bc25151a234d13b892d7f84ccb64625c99425158bbd6823a4e73fc9d92d5c8cd4ed8ef721281869a1c5c98e637b8e732e2a27469ae4c73fe5a6d1ce27ecd7b84fc3898def3d1ef2d5c8a348c9198ce90c69686366bdd8f7109dbde7a32c459eeb796a047f92777821e336b18dee34cdf0c64cc0dcf0d888f53a4cb12f4092366bdc7b8df73c34868bf273237790d738d117263dc5d221a435ce7bd3448def113a4a33b1ee3dc6728e7219ccb1de86a8e222e2592369cb4469a4640dcf0d389234edd26327274888bdce9069bdce95cdc4b23fda234c69bbce726e69bde1a871ce4dcc71a31b74c5e3a8d)))))
(br 128
(br 115
(k 8 11 0x409aa24d4a45449cb5fe26ca59fa5c6a854a4c27686878e8932cd4a4744751a632cd7218c54e4223b4396a4dfe1171d08ed15412ec5539095c44b92acb626df13625c92a229d6188123c1447992a754a444bd5c8a90ba8114a4ed864d89db0cba91a744fcfe428853c87b18d3ab98ec0c3c93a5490a2049d3548fa5a4611e6aa349911d4468a6aa1e2623a8526440932d54d8889328ea049d13a4ba3d8624c8120a96a342a63a29f2d4e60a8f21446b5572d3)
(br 105
(k 8 11 0x4b64699246d525b111860b99fcb6270515211f374b50226f174688121440aa41fc855ca368d2f8810855ca3446a1d171d1094c8c36a83550e46ae4c38892149481234a1b0e0a2149b172215368d1538fb0c9b88f27442ae4d5143539fa1e3af70918d525b6f4fe86454852a6371d43896c442151a2a54f215023a45d2150f1d10e4590ad55cbbc205414c84cc85aa142d52048d0a1408813451b4d1314dcba3890a1427f274856aa1e3a0a792e8d4748eb567f21047d2d1a389332d13a46ce60af5)
(br 95
(k 7 11 0x6f9feef2366f8c77f95340c4e9aa819094c58f234d986e92462e88b25cc72a4349869d828fd22661a469d6a8d510346d025d1869d4c9531ab1309b89a96971133f89cc15171b2268eb7c8ec0d1af50a5a04ff4b846a3a816f98ee1)
(k 9 16 0x10937c9b896a6f45888a9cbd378ebdc3bcf54e91d096d2c854e4fef525a5c92d4e5ea2163a66bbe3629a2b29d8ebd60619b1b2e470a8210a96a04b9a6bd48d9725053b0fe81a5f4d4ea6f1d0612169ad57bc8c618fa2769d8e830e3a7fd347bc44186f78e87bb0ccd8898d1a30d133fc2c8817ec754a0be9dbd4a530d133fc44cfb114c8ff4444087f3ec747fa5f130a57fbbc849378ebdd7a19a848cd8885297a61d4e3af70a5234f24951d40b86321eb032827ea3af72063d49bc75ee8123a7791d7a9c226c4bc7137b0dee26c2f4e14dcbe069d0bd8e9c2c71ea3d5fa132f58482fbd4426c69da9497a6c97b0deed591a5c37d723dcdf7a8ff10220682f51094bb0d3233448dee639be4bcb49186d4b5eb4d2468d98e4dd1b22ec7a0bf54a2a451d2c970859094a31d0337242ae9742e49d8187f8dc8c4b8875187f2a646ef137b198617ca517261a0676147370855c9029bc8d0ef78e83fc6cb909731e4291bd4df15d2e43f92ea530e46f76a85749cc0e46f519b250c718e5912ea5a05ee2ba40c8e071d70a842a69711aa39b852ce21474b8f89bb7cc7898a391cb41fe4396c6f9f846932a3136df31e6e0e22e932475ab3f12607a711749951cdd39a5866d2d3f27e3fce65614fa59fe472115214647451a34b73f4de4211a712665a1fc28cbe479be1a4813fa36731b7a915051bfcc38f86fd0d4b8e8c7898a1c744ed46ff2be31c97b2c4e7f2d25a2063a1bf1d4552d186529733946c6dd20635c8691ec38a7288a328d668a0c7d1970d0c6692eb31414849bc6dea4adc21372b10f5317a54cee3aa3272273777083fce5ea8e8b93545c9ab1f9dc8c6aa36273234ecde50d3b8fb0def05))))
(br 142
(br 51
(k 8 13 0x9fb84def70ff6f93963ba44e88f24e6e272f53dce91ee74cdd1a08189b1ca9a76749c2a313b2354661bdcdf051160ef8d9bf131ea779c268a8d1a0e142902f509dd057270bbd26b50ff468e14089d2f4309a2a5186779ea749fe8d18681968709f43dcb2689d279126469c60a384549a240ba493897c9c4348197b0ea6f78ca5c26ce15e8ff06390a8b89a06f5116e1408e93d4e14691b10346bd4e161afc1de854985abd4c310a3bd2619516b940939151409a34d24e9cc1422d72ef25e31a0af71434deba45cada9a5f22cba4848123cd19cba51a17440ce46891f40ba4ef081a695382bdd4ad3)
(br 44
(k 9 17 0x10229452a052e5fbf43fc30e520bac37fcfd2e2fc27f4343a2648541544a17f9fe3654461ce44eb542944388561a8502fd6985aa1a932a29c9738d9664853910238d468689c1448c651e502fd6f88dce440ca412e4eb0d02fd07b4293a4999a485362744865e8561c341fd724ec4606e717222dc20deb51463899a52a5e5a16a7d13b4fd16435be87116555bee15f83ca349d07970a5c868874ea8caa911b48a5a88fd4e6c6df21b1b918a522c468a15450e44d171b73846926b9116a50a15c93a284a93889d2a5aa0a240d4486a850a8769bbc5493a2966fd04f218c528f28b14a28852973413cb7dce214a910e37cc610e8b91a757e1463d2149d1846f88791c84d130c4250a519162472737d3b1146846a6c46902c32944b4c74694a1e52d4097c4088d4d88152a2d2e10f112528bd0452b444286aa1d52528791c4a32151a5f10e468813454a8b69ba44854a37d021bf414e854a8c9d37863c44968c342a049b8a363b8449d3937d4633490a75870503099a28dc4bd2f2aab865e4241e93a3090b418f8aab85de2329e881276ab771724ea1dbf2346882a3445a042068b40b856a25a549ab3b2726694a61c144dd86518b8c7cef91a1c42b85421bc61c345286f61a742cc637088cc0d3617c658e26f61a052e234a530c54846cb4813895113b415c4814294b6aa1c54d0e204e26ac15a6f7)
(k 9 15 0x28c8b0e25bad4bd0f7889c23842e5c2b59088db9d7a852422897a708e10f639d0516ae15bc84d11c2bd3890d1c2bd34a7434461458309fc30a2da6484d14ba943197a3ddc2073b7cc66997a7f28842ba431c44779eee10fe458e951b44d20d322e42f524669bbc459794c63669b9c638c652831a8d1ef717a2dc8b90ba469a364e5ea46cd3778ff2368f74b44c22145ea7490a464296af71724293ad311b3448a3448f2789d46cf748cd331a8c778b91ce77c35a621a5cdc5be8d92334dee8b38a3414a7f8d9a6068cb51aa3042c851ac713a51c9c22ca6354a510a8d3fc6c2151a214bf0856a9fd0ed37a89714a234a53fc6c96a12a30853550e52b4dde434ef70a841c32f21a324e96a11b3de4673a34b514b5a91a9d6f8a117e50a758e17e0c71b73d0c5f88d2fdbe234a12d4468a2852fe37130e12944eba44ebd4fd9384ea5a8d6f88d1397aa863610a8d2d5ef233f9211df273f44d9666186f31c7a9ff4b37c872d0de52cdf31a743865e30cde48d538cbdd2e1de25dd34317e9784bba58e1fcbf3be36234977b88d097749fb436fc8c276ef7397e12e5fbd4e96386525c4dd3b73a35bf134587aa748fa968b14b455162852e41429f5182bd4f74eb546190e3f4871fb297a8877b88777a144293a18d2e25c852f89722e8d45ba5a681)))
(k 9 15 0x454454619dbd47b919484657d8612052e2347ea05a6a5113242fb206bf34dea990a51d2c34b97ebd046b0c7d92e69a95d31714a388f5408b354d135a84cbd4205eac35f8f5698a51721a6b51039d995ea2066999586817dca46689923418d1ab906346b3413240a5c5ea768d97b0dee1bd4110244d1ad377c443ed4a2359a1c4c30fe40869294b93351a19b5337c9c4b91b468de61cedee1868d1c44b9a65ca05d20e249d031308d3888d40c6c2a661a349966c85eb051022a73d468f55a84851af55f849ea69dbde0a1033d33446505409055ca348288d27a7f47c6f90a75f6e12527f929868bd3561220448e1266a36222f5290a125d4b41142d57e8ff0c39f888cfdfe9734c18ca566a7689831c35fedf738d54a47f99a34d4afd16a528bf5ec244b9a68489728dfe39cd35cc45de1be97a82a5434469aa247415ec249c869a9437ae68223f419dc15ee11adf28c0cd51ad61282bfc10a46c844687993c34214cd7fc2546204a51367f9ec849091e61a8d6fbec2d4a99fc46a8e0af770886bfc3d50222e2e676f54451a3d4469273770ad41f5de70afc66866a8e4e38426642cd7a8519bdef050ff6f89db7c1fe0b2759926618bd1ea669867fa64484717a99a8d13a24eff4a90d4c890a12ff24f0d46b8546fb081235725283553309415ee4a4529aa1fa8129653517ab4ccf2b)))))))))
(br 82
(br 126
(br 64
(k 9 14 0x1136fbec8e8ef3d62ad30c61871744c7bb4cce10191cfc8ebdcd330a5c49cdf2ed0623b4b4e41fccf272ed563d4779ef012567ac5c8eae227695b7e8237e03134bcb49188bd05566992334c475a7490bb559ce25e47417789748c77b4c6f95741898f339cef37c11771a48913bc339fec231c7f1068ba0c5c45d2fa48dfa0c4df644c7bc8c44e5e44e823de3aab2764ee2a48c9bbde3ae713b8a8df89bee02651fe779be12730df729247154891545c8adc5511a67dca43fc5ba4b278b8df89d06561eca4cbde637ca48d32c9e6ef06399e82f5033a5d2737e82e98e9130a5a5d0337e77250ef37df64edce50647151233dd5625cf740cdf73c7602791be39c9f37c4fc9df6236e714f8bc7441c9c8da3aff748ff37c6fd446fc754189c14406066f90337c40e0277c748ea2ef526e7a8d56fc4d161ea44cf52f8c64911d4a539799766520279976177136f954fe041925ea63194594b92513e5dd052922e89ce444e830136a8423a4fbce4e0ab33a3b1313e27e4e226ab29ed397bcd8e2ac8323a97276a7a3a61b4c284ab40cfe4593f20d2e23d0363bd41fc8f8e8836a8ab11e5e69bce2e20c509567f0ab79b1c41aec19c837aa5dfe07f5b93f2ec971fdaa46d0347cec3f92e5d8d5698872f6465148f81c74ff7388b1fc828f23fd56699844aca690f5b1074f4de3a34d1748d1d7a93c4185599c1ed4255bccff270839391748dea7f93348cd38ea5def19)
(br 80
(k 8 13 0xd53f9843bd17949e6791e645cee1aa633f99423cd63fcd53b8ba308979fe6f91d46dde771a67988da26314e4c63d9fcca2528ebbc89b7cc712f639bef33cd241ed2e3bd1614c8312946d6e37daa774891954489a324758f712367f98e44dbf411fe979de6fca4f25911625c4a4ff4b974f60c7a09aa613f84651b6a9844252e1debb3cd165d3b81fe7b2c9bf2b1bf013ccf29523282873aac4665e4fb1c1ce79d3632ffb8923137738ab7b8837fc6437e6e2ecdf7f89db7d8f1327e53431bdce795c6c176ff3d91e9bc5e8211347cdcab2829ec6c84a261ec3da0e32ff648df1fe779096fa7cc305dbd62e3d5fe6f91b3fd27779ee526d)
(br 72
(k 9 14 0x7722f014acfb11f1908f1134651e6d4388b9df3d4ad1911e6909512b416a984fed32323587f8b7493b8773088c9dcd20eed519c532322265b9ea3cdac911e0c6d53b8b2354da970a0cf449de6671ac4ad276f9fe77a488f3fc6a914d21aaef24689a0adf1ce82a32ff2c8464f733bfc6f8ee37df6d520a3de3261a3cda830ce40cef49d6e48cfb6f8e9464f732c3d519339136f95dfe09f271eaa7c0c4191d2c8a6df4e9e46fa522dc8f14c899418bd6ca09cf19192227394c6b230e5385368df1179ea3c8b9f66fca43ee26d522639e32ff0a0b7e26113a093b94b7df6247290f77d9ce91d05de59b88fb44d291de89d04bcc2432df64a62a212df3be464a477d062f611a673cc48b9fe738ff79c66ba1ce24edf7dc5434ddf1b44c3be36898ef699ce23c81a4e47bfe33650831ddfe25cc98b8d3798c904b6ab4dde415be40d1911f1773d3c415be738d311ee78bce46f88b206ff37d927db2e9265)
(k 9 15 0xe705dd04fed30bb3cda67d194639763cd1d45941464799b4fe2edce22c369fda6691a62f63a4752f34de67905919234d3e6d0ce4fa544fcd38b88f7b9fe8db9e32256971161e676c9898df2ac6f91744d1945961464fed51be4fb1df623c8bb5444d1d69b1c25d92ff7a85db9c92a3a5da5c1aa8d9fc8f9da4a46d16c903fcec8b6ab4c25c8b64976ab778bb4748e8d547423c8b256332f798f32eddeab1190958ccbde6047d35e7197b8ab079a6a828ec6c8e9e6d577b4c8e8bb8d845a7cbb8cb9e626108b8d8871768a9be8b6a8f33dc9740c4bd1d89b7d3a3dc6a93a1fd8efb119458fe23c9d5e832a2c9d8bb9c9d9e68b88b23c9db889d23d7ac9106276ef4fd161196a8f73391e6d11e19519a1a5650d194ae764da26bd3faacd20fa32a5c3e8cac91ce31d1b918c94e85d22e919952e7707d18689a76654b92326c63cacfefb4c89da2c22daa20691a2ccae710e4ed1621c8f26c993faac4387baacd546cfe1948f133b8b549daad16c906d8b8d523dce44dbe4cd237788ca2e8ea77331ab23246c37ba5cc24fd2f2263ce3adf07f3dcef64c6c48d1d44c61c5d2e39e062831313b649ce9bc75be9d2967393b7b87da328ba3ae79f8424f32ed2491a54f79789dc6c973dddeab13f13689cbd5619b233ccdf7db1cf301))))
(br 116
(br 72
(k 8 13 0x129354e78a8479ff358c91f25225e72811be33bfca9a3e0a0df73c05171ea738f57dc5447d1e47d277fc147d88123e0640dff19a68c30ff61a5c4f8a629f0347b4e7a6d1a61bf5327ce782a747f89ca0e0a3fd094b88dc14ff7384e8d18d91f051aa47c25a71d22a8e8df828829038c99e6e1398ba3e93c1413e6669a4e6fc753a1cf151ea1bf3b81cd480c7445d1f37ca7058d8df2330314b4f89a93f5469b038c8df7394c40e32cb7f88dc040a7239ac247dc55aa8d)
(k 9 16 0x22e8f9df1d13e8e9053fe36246b93fc7fc6dbe1437fc14fb0fb5ca0e4e7f123848339beff8ea5c49d1b8291b3be121193ca1c9720dfebb0bd5d881aacd334847e067faec8189d69bccf247447e06f311b48cab13e79b4e1249cdf7f88d39c34e5e46bcc5ca7e067f1fe8ea5c1f4bd848e7818e7465febb28cc4424ff5543fcfabb4c8fb23e6fc0c6fbd48192e3d5beff0df7a9ff1d1ea29ee747e06465febb3cc848c91f37d0679939454d325cdf8e89cc5c459a719232971166992f151298ab7df625c5dc842ecdf73c744b93d46d275dc65fe2464f8f246c5449cff9e84b916338db4d7ac64419761e65213efb34c7fc669b218189bc6529227150a1c4dbe8bce48984ba3c4eb7e3a7fccc4b8ae8ff4fe9b193c84e4cf672dd3a19da72722a2726fbd46fcecff8d89d20c5d9e49713ed393d848988f9be7fc74bb99859a273f0f24b9069d34e4e10669c9d3907939ca641b7c4faee374182a0420e0624e837f91b1fe838288a9e6694748d0d246c0d563fd03738aea3b0911782c5479c0da61a655c247988dc75ce475bf05082b9d0679c0d161fe81aac81b9cd34e8269053fcda830ff40c752ed1135117159188a9e5ce1ff1b82840cef91a5c4091d3caac23a89ccd2e5d9136f93581b9c3fa060f31b11b3cb7e0a1e4bb558468ab3ca2dce53a78df1ff051aa3f91640d3ae70fe458349174b40d3aab0ab819058d88a9a516204694ea344151546853e3ebb37d033fe9a4e87f9df1b1cebb1fe73b7e3a7911d979be7788eaac9d3562e4cc99c75217fa5cee08ac14fb8f9ce8b1217fa5c2744ebee3e1727f275cf031fe2e4ff24a9d7d8b93fc9d73b7d3701))
(br 122
(br 106
(k 8 14 0x4192279cb4938979e68196c643dd920fec912e832ec63976f39680da7f2ee62c98d8810fe4ba84c98e88312ea1908f320d271e6c712d7992d4851a46d06bb08196a5e32ff11a27e8d891a5dee3d8e8325ee192f78b8c98d94f3fe334d3688d9ee9c92f234ec04968d39c93937cd3465022726fa2c96a3a184819c9fd424cc31d1f96aec3ec832865adf49c102d32ee3e2058e3eca16fce68246c4ece6022366fa0cab0df45a8430a7293b4c46932bb90c4c123233ed3a0c21e6d398a427d030923417d8a0cbcf369898a831747d926dae88b86d79a8290944919a6649e6324f3458f35d895c5d2e610d2308670f4ca36a465b09)
(br 111
(k 8 12 0x8ebfc40532186731314d8093547c41c86062526d898bb20c3ce3f011e70903d994611b6731396a845d4990b9969294b92d50ce6263852125c3ccf6a11314869e8381846ae468a76132308d8d3010f2f39691f0f234c6d23468f7266ff40d231ee1fd1e63c7c3c92d408db1ba68c725c23c8b689a42ed1d3ce9246d21809e45753d2834d36a84ba1ec689a4348f3404f69d4c890bdc8ec0ca488b9bc8c30853488cb409061b5431b0d24d4c24043da84da5752d0c31d40c4e73052524e9394082850679c163e0e196bcc4b682274b9205c21ec36a0d4339898991849a8daa109d4ca4612535294e49129a4c8bb418a9332cc3291b3914245a0c4e45d45a7e42fb)
(br 121
(k 9 18 0x49d39272831569d11e1393691b373392323f054ec0c829f63ed054e882d353910234adc34a655623e7d87932436a84f74d22b617f8ff212ef47c4e4e1284f64cbec7615664cc49cc04a6a72a12c2326a29882f8ca36c9c614e543351566487980865488c930d249c8a7d363249d3982a4620b274553955a04898ff29a2e9332782b46361198bbfc8c8a6c64265563dc8e2f4f0a18282ebfd1b23e3229f195589d91c7e067f0fb4563e8b91948c405df4b23f391df158d8a5a465366f170be20cc94dc7e068b11a0f66d5091f3bc8f89eb25df1b1352635d8fcdcca12336a844d63e77a35722843f90e3db24228da4c436c15372e882a3296d7d3733a35fe21c8e8d28b0f247cff338ff03fccf01a6d7cda8d55aec8e836c0d15a685d11e1027b939517fa360a1849b9b43c9165d5088b202509fc4688d6591d23681a4f4d2e9e44e84e6272f3fcce815592724e96a2aff26e1ee4e9f7db1c8188ed3c2ec265e9392705dd46669684f99c8393c15152a29c84fcdd539884191f31a788b2629c9fda3038f91b49dded3)
(k 9 14 0x40d56455a63fd927f0fa96a022acff64a5c4b9a69120619c93a067f55891c052e44da69d06d648f782a6e3bda640464bfc649ff4f068bfd174190559bde964a51d32463d3463a7c689762a2028e974404da1b5234d8193525303142829a6c714f82bde722ec7f4f45d9f448883324909f4fe2ad772d0d28290540da69d4cc6c89906273139385591341a2c30e0a24501918ab899fe36284ab0ab46d1913b239cc04559239c8b330e37057b9175342049120e9b1913e4889141c1441922a124e8986726e8fa0d164053aab81882c0c50ca4918991de2ba45061fc20e066d50c6c8b83fa646911b509b63e77aad76b722e7f90127ca69f629aff64a460647482c043fd927da45ee2024892920697c6c8f64c5c414c981bdd1618681a3c0da496483bb25332f26661855b250181d342452661d844de064dd86f74b824526ff2731329b0313e404f3051264e49ccbe2681a5c29b013c89cc046740aac3fd224fbed8ecb))))
(br 128
(br 111
(k 9 13 0x978818ebdc8e932ff0ca4dc4c0ef1ba699a26a195c31f46c8dbfd13061298ff3b9393292536bce5aa10838f8535071d8d8d50838fcd42769a20dab1d7b889cb515475fe23645a3c89a2aff26a9292b8a915a6b542665a4dd139aa4a9d79b248a8688a68d8d822c8e41c6d378e9154b446ce62611e4093b4ec7c40a6653c9b9bc7418e7653e3b1b7b896c545849996c6c4de9b1d485ff0509ca766a1ec22902999689c9332d2269dcd63e09996cd47fc1642505352649ab544d6269d99b390cb7f99b618a9150a2a76ef1f05d9993790bfcee4d521242102e14ee3e1ee273918e9904ecd63e1fc8b8ab541e4c71099aa74648a2d5338cd384f7254d84ec951f1e69dc5656fb07f7f94d81826e77031337dbfe2a2673513a20e9f4d2a659a673126659cee3e3546a887416728d26a416729d20a275332d898ff2e481a745c8612442c9e5fe4ed347ba072509d7f88b276267bb563ae7)
(br 121
(k 9 14 0x22e4748ec8c284ab8ed36de6108d8f8a12362f391de9da324dc5427337469054e84766e64c5c9c8c98ac7c4952da5a2aef4591d4b414d2b7f925099b2a9b2d77d2c8bce45263e7791395c54ff1b11d11a649574d29b234589923c8ea4a9d1a29d82e93e9e8b1177f88ba6a8ea0e9e10626492a3a5d55d3c50bfe567fa592d1358fa2eab1314ed1613cab4e8ab354ff230bd235c319277059cbdc53e3a7f896a2aff7d93906d9ccb4176971d508ff27417e96792048b226227394e834cb5327f55b1c8b8994963e4754d03fc954da7c5c8ec7e3226a63d3c5c892a6d3b1f9191925e46c5c3697a4ec966f031fe3fd563fd9247cef22a84a5aff26a8a8ef47e5b613292f08755c7cef13e25b3111b458fa3b373b8b7174d5137a6a3a3fcc796a845e91ba6a3a2349996aac559fe5b54d6ab269e53c7f91a6717a2771f46ce48bc944549d9ff4d46b5632bb)
(k 9 13 0x1038fb2c9684b9772d89a2a45596ff09d818791f44baf44b94f5dcb42052e2ad7629f034ec953213b999394564689a2c4766e23a81266ab8faeca683cd34bd2764a272ab53445af49d9a8ab13b255363b035b845cfb22b1399a2c45e9a48e3a2573f48e2a53c91c748ebfe669708f9ff15b68611f453e2e4fe3e7f9b69a1548b8eaedaae712e22a2ac84a764a971567faed3219a58e2b2308111a969e4a1a2d56bb5b899069419664b532458995daaca5976c91564cc8e3611d99a2a8b0da3f83fd2d9252d152968a9fe471b2468e91d908ff8aa5daaef0b33fe5a4ae3a3fc7fd0c66a728c9a2832ce0a12e45b9c599072b2864391d33430a5ec65342e4da83a7c647392ed19289d097909391863f2d0619d8617f830bfcc382c6c39d1e5587963830a3cab4b8c30639dcacb1a9e773453b254c85e923469222352d156bd3f923246ab39d3b3913a73a330313a8c89d3460a0f25955b356e46cc7102ab2767f8b8a6a66bfcb67d98c66acc25d0225d1f4e94b335fec325e3ed199a94d4663b0365891cd410661c5e6b6d0c990897928fb52c28a5c3b937239aa743686d0b28d9c8ab3248d3087d1926d4bd34918910c3a79fc1dd929da5891184814bc75aaf7)))
(br 130
(k 9 17 0x9d0ce4fb1cdf0ff659251c2a0a64409424952770d1c49dc21a532912769381c250d4cca4e98f3d1029b89ce422d29329fe4eb249d8c72764e7f89d3b9369f6fbec3fe3650461335032642568eaae9a8d87b30c9fb0adc19cf22063a64b2c13a7b648818eb7e3e27248493ce5022c3274eb7df6206ff11da694f102474c3309fc919cadc66a3a22d9223e72cb8c8b71ec8f081348f6618e1205073927e4788f348f72b08334d1e6fa7c5e89d40c764af71061a71f4653e245139c8f746c4d51f7ba068311f40d169f928d33dd0323f1b09d409a2911218daed3246c4de76475ee4e637192668d861106cd7b899cecc35dc7c8dc4d6e23b1b242fb0b0995764ce3b1f0d14963a4dd1b9cc4dbee7034cf78e9fe93c7c7f86793c643dc5bd4f7bc75278c92737e2739093c963e2ec2ac8d3fc9c9cb7e2649c19dee93ce427e4f258cd448f9ee47cf71f6df9d9152331b7f84ec948d24a7b2322ecd38fd4c8fa32419a69f93d850223a7fd249908d8d8bb7fa4f6124e31dfe49c9ec25befb0df9cc4c3ddfe938f716f279cc65221747f9136f9b4308ba3fc8ca4e7fcdcdf36a7c6f896d263e4e49cb7e261ee93d7446e761b5fe46e4f4d8ca347ba4a49cff1771fa68bb1d5088cbdc8ca3ed337c8da064ac8fc0dfe14d8cbfdee20ca6aae4e0cb136f9fc1ee8d985038f88ec7d136fa2da2f3)
(br 132
(k 9 16 0x81b2cdf09eb265e3fd962444eb2449e527fa0c585c21c33d48935555612529791f486c33d6499470899246d5488d54f8d549493a5e7fcf592770c927e42275c29b1c22c7291c2ff419212444eb856618c7f28270d8e472b6fbec27b1f6493d95855c7c5c8a123ab92ae5f195b8336332b25a18717186ff4be7ac947596070a75931f12270972fb6f8d3091274eec90a2309232d474309354b522fb6a86acd46ac8c699429f0d59a9191aad3978d51c2df91cad1d92bdc52d926984fa3ad30c24bb264a46c488ab0fad35d92d13b254f5932f4c84583ba348b5daad6e2ec8325697163958913853a20d274ae520659aa3a838d92d2572513a97a5270cf626c90a2cbd35709725843859248cf52b94bedbeef1426481ab2d8baec5584ae5e7f91b1c978e1285233fc9c3549aa0c4e9ab5f6492b1494d5c250994d591b7e26132bb1165d9bea12623853105dbfcab93d865a184910ab5d9be93b867a23c5daac9d92b2445525ae865968612467a8eb4dde1170fef746d8cb328423dee284952edfec919246b844597a17a469e5c3610799a8c25081fe5f3d70974325421423cb1dc3250da1a67fcb4c2d58c82c2ff354ff2713e7fb1cb0a7a4952d18f3d508ff275c2df7d8ff23447493cb4fe459bea1092c9cfe45aac3bd162c6ef45cfe43b4da2f3)
(k 8 12 0x2068b8fb2cb703cd360696bfc1074d5bbdc8f8fe4b64e05ed34c72ee5b277f83fec73d24e8f8797fd36061574d0f64fcd427a7f2487f2ebfdeef30d38f9313863214d4f91f191399785d4e5bf13738c932c4c592f3236e719232cdf3cc7993d6fb25c246cd519248b7dcf130f35591b12ed573bbc31d962edaa1c238492384ba6a9fca69c220556c7047dc28d339aabb79c65fe3bc27cc21fc8b27297408368fc4599d22d532c469aa4592727cff6384fd349924ed5699273fcd531d22f31334a5394d831cee5649cffb08ff0cf3926446b55224e4770837f8ff334cb611026493e9ca6c638939fdaa107634b5ff3da093b3fc4ac834bcfc64a567913e9c89d995928b90b7df715)))))))
(br 89
(br 123
(br 97
(k 7 10 0xe12056e9103fa76022365cadd2213265122b91329d41c1465899978fd23311418e513282b2c97bf4418cd47c66cbd231132bec20c4399451428817e96e20a4be1a9112f86b944ec0532e7018d3a2161b2f4c8709eaa2c051d1967f40a5c245fa21a9510286a4596204809eb1b14b2065e4bc3532c9)
(br 67
(k 8 17 0x4151111151c747aa3b1b1fa709ea2163a811927389bc75a68f088b24d24f9ce0d39ca4473a163b0d11d69a361ce5aa162223eb579ae44c87903d60a649b51e3f47a911967fa587f08ea3cb91ea4672122f332c991221a71d5ca8e4e11b8ea3c2331d88ae5521cebd1a6425565ac4491919558fd7391169c750b5107923a9182956b7105478695585490b110f3055c823e32791e6b57088c9e440ad453d56699115a94f203378ca144de32a98ec948084aaac2153eb5888a92460a23dc2cd)
(br 147
(k 8 15 0x1fa12e41c6622828df7a9c23843cdc29d0671927dcbdfa798c925d96415be9119a0447cf5828c94161a204408df4e8ce823cc4e8cefb34c86a0cd221a91394869cafb34c08119a461ac997a6448a3a21a415029126506b71321a50a20dde0516687a99cf334a74feab0e14a90d3ec70b253209cbd5be8fc14668df70bed3a7b0e10e24cc153a13a996980cf0d4ca45924446fc148c840c15116fb845cbcd6a204445c29911166a15569f)
(k 9 14 0xb72568c89719c6f9398fa5f19a8a0423f054c97a414c947847a1a9948c2455891828916489d1a47b2148ba0a25ec94151e7d4c901434cb22e2ae3afd13348d1f8e91f82b7d02f510a27e220d28f8297a11d8cb7c8f40ae45589f8889d0d28f2460acd08127e22829056692313264cbe1222e204b997bedc206fa066f0d8e8c910a4c9230d09925e0a699ce097a1a970923ee13d5928f0fd2b70d8c837df7457088bd148292f6494b8ec345a94b64c6dea811ce2157a34c34e3a914093eb9bb97c1a440b9c0bab56fa7e2217a2653e6fc8e121931b193237a92313e4787d2f5bf190c22d5bf11708851f45a93ae115611f195b8205beb54fae46999223c8537d0239d6e918e84666a19a9f0e18cb7e2239c42aad378eccc4647a99b0d9a92524a7ea7c5a9cedf8ecac3bd090bd5c91d3d4e140c65bf231ce3d59205ed051d7ecae324450d3f51d3d5df171562dc66aae221ea8c919a8a4b1d408559a6f54c840a5c40ad5c21024cbd44091ee110223e1a9164cbc9610d4de32811a664a1b0913e37c850853ce331d4097ab933434d024bd1b64886bec97a468db2532f52fd8c2760a11e9139c73992bd3487088366a7495041b3622855582a51ec93d83261a911566990d09186cbca0c5d922728da460af5064c7e0ae14c87ec64cb20adf1a6851ce41adc2463a1ce9188a0ab919212f7eb262e3f63a32d1b2373923adf82bd45596a4b89723adf82b85034f))))
(br 119
(k 9 13 0x64c24d31925190969a1c4b4e1336027ea1a0918d976c9192d384cec212e15a90d6990d3f448c25932719a7091b27670bee2229281335fa0e18fd545e9c3498486ac9ccd1c225b2779c4466bf44bd322ecdf7099b0d10d70848c35923857b09b099416a9d93a36204e1324ab968d3324355a6872528d869c750246d9291335fa23ab539c2463a6ab4c488bb70b24325c26692d34d1b334b7489961a2f4992ac889c2b51354cb4c3d832aec974cb26134f1766f887246b9324ab8d83562666c543cc916f8df70c45f625c993242051b8887d245921927d6ac4ccd7e89925a64a4470a54245a64756a2459253099275c26692d3ecd31a68db252265868b53ec1f486a45f62447d69a647daf45596a28c4e89132b7c6f8b0a764ef37db842ec5d92e8f16b1b3e886bf4992a20c2d32ec979da3d22c984cf44092f4c9aa1aa97a66461031b13ad525d56123435be810816fb856a10b1b0858e939475fa811fa44e5e1a52f8da64485418983ec8e02d56987d34c4ed3948833cbd331b0a92447f8d84b52746cfa9924576f3354a0a025491346d5108a4fced1d48bf592f5)
(br 115
(k 7 12 0x11109fc748f409329104ea665e4789fa64246668f8284ccbdf60814349d9791f1727e97c8dfac30fd4883eb55055caec4888f35572356262e4a7932275aa4049ca451f1382823d02917eb4c465fa82901099809154e60a918988ca7c4653b8f8d52051989c0572df)
(br 111
(k 9 14 0x8e91d89c145e88ea04992f52e1228ecdcd582bf45a8a927429e9f5a906812644093241a460a474d54a4e10e14750250532971c238491c7502b513a488e935539409391a5330589bd43d55224ea35c870adc8e9fa814888ca7b133d440881a891b5ba4426ea7c747ec4c9bac23f6332748893a048da4e96a65ea7982849c4440ae440896a724e64e8182bd425a4ea0622e15abcc44519798d5808bd0999193ed58490d27c4bdfa20b2744d3a4ad2f44c1e65f2786a641fb418a832a3329869614660a89a05221aa9f088ad53e811273d8834eaf57224486c159a13e910fd488914e82f87997a461a99099a0b5428b418aa1a194b51fa794b4968917ec642fa4f0d12d79c4e524b50d1064bc65aa23289cfd1f1394e9224f9ab2782a05ea0f2b512786a441ec834eaf4232889f56a4ea7c82847d1382d243d82e92d07354e8651ec8989f93a0c80a567986a6482a322327aa0ab53e97a544489e61a24f0d4e80cf114fad42ba5e972264ae1a4ae229d96a05c2fb)
(k 9 15 0xfd15641922f5939fc09d37c154613b05109444d2ab3fbcc03eb25a72f1922660b1b156404a964820d02b92749969b55ea232e1414d5089bd532205aad304ea64c9355eaa37d9150c98a8265c3012270596aec1ab151ab197d84ead4c92ae22102911ea27d229d0ca5c9aa2453aa326e264debb82c9c5a91349e0a2442f63282ae42a60af54184c93af52e5571b79c7c4bccb4b896cbc8ccfc9ca5f275185cc1468c246185cb55f6102b982ce430d022049d82c74699324bdf60d39c9a4c32369cc760a91069ae44bb0cef0174835470a74282817d99291939fc46d7270919848c94642f57270bee4ea311f4389687d245fb1311e6ac244c94b5bd1ee164aede615248b2447c147e9d26a87d9a4817987e9d2812dd2223ab513a5492305122c98d9fc8289d245c2274a96a870bcca0a5e91415320876aa647ea364be1a47a4592a308148882a3d3f808992447d2044c94b4cd02c36494d8e88cc74a0a645053217d1d266a5b0d0248b25fa09117d031d74848a0213b4b8ea0421b2d48a02990fd408814888108497e970d27e3c9747d4cb265e0c9404fa9906f3e9332033f2fa05aa9720a2a49164847bf51b4c8a907d828611f592996aaedeb17)))))
(br 75
(br 127
(br 106
(k 8 13 0x23a9323b3323a4fce7808ef3d5921194aa428d2f480a65464988a832d3cf790a645453b90a3281419f4648476866310d21b3331b2436a0d029b1ea3ecef8a882c445192d40c5eca4f5053f52d45d1d09374c269e47441882a5b2b51a3af57b8525519998c25a659d902830654c91aa32b64265e9386a444152d889018b9014b6424152d8e8a91768ea063209d9081b48d8bd365b4b0fb968818c8818ea433f0c986864d6e2e274818eccdea2b69b9094c686c91922a497a8497a063af5286475219bc05eec3)
(br 111
(k 8 12 0x40936455193e89966cdc1f5024c97a1f5214545ecb5c31323286a22435094451a17b190b22f507113e9111fa84a2286a659b2b1c20a27d1ea464fb0523296b85022268ab8429b2d414f6739f53223289bd48891944e0a7d0518891982b3444e5a8cb851b010791844aea2669444fe2653471a891366c151a40d4344c8989b958e7415199f831a6d43a6d45025ec748e8a0ca5197092f22a86b9d324651522a40e334d0678c9eefd07994831caea30d0be414ce31c75024ac70c5482c744fe0a429471946a4441877455c2235364dc52e6e95a443852a13a9692502092e146a6e1a0f64109d23622205fa9b89840d133e9ec8d0fd898c62447d41a0632c9)
(br 116
(k 8 11 0x1f46197484a2280a3a445228d0851a279618e5404fabd11a5e889c051d4d88ea3480a3abd6192415d7a4c91a0b228af480a3536174548f2bd1ca8d17b338c62fc729dcba996189305ba7a64358b62ba3523511322cb1944505408a346933266819114658737206465875b0f54791997c4d764b5171354697b2113713808bd2824b5863d51b1718721296ad8bf27f2da1c444d9eb137285d10abd26689a868108f619460cf5b9993f8985da1a363a5f)
(br 126
(k 7 12 0x4ace554c44395157a8918684886741bd6321df2d4662246513828899de7a8f78cd443d586a18ea04668912ee5e22a84bbc22a2af544e8211396bd58610350d2295c35ce1ce61c351372a645190a40873c351346586bd0619f419d02917b840942c308f408e730cda9186888cfe2620c8b933130c691778991132fa7630d414ca0423d024ca443d9862ea85eac9)
(k 9 16 0x22b414748aa1a4551d7aa334d29a7285d235eac91ca4d8fb464fabd21a2e8855e9150e5868e58abd43f8ae33c651ae1020218dc32d9fbd62625aef10139642fb8486344c1dd923dd42c3176cd1763d4e1728a30f5408eec36497c498c6988451369a66893a6672a5a7b914be9186901061c35137291370881cdd5b283137a97c4367a5f9a2404e5146c97acec86976cd8aa644291a232856186111aa30e530a15360e119e06968a97bc644cd2d7092d4fdcb1317eef3e8c924c51a35223ed194b49d212a58c91967e9389320c95a8e5aef10680bdc818c99f9017ba6c4e899968c928a96c05197bb0c3e89d4542f4fa46cb44e8b89f65a46cce022fd195d89d0ee4cd1328d368d26689913969f592e1248a9a5e4152d3da048d10239532404ee24eef5f8838c9f43b8992092d2fd0117f0d7290110b197bb0c1f46d648e14988cd3431a328f408229f5321dd1738486a64a346a44226e16484750146a3296924809ca6d408e10da814287d214338de8d51a6ea21ca8d28c969ca26dee7d1ca39472cbc28dca8d8688d25e46c35ee9107d4c867408e50ce912fd1926d1a06396a642ed023e974bd0c68c97e4da365ee19d9034cc266672d1333f101232bb0992e8fac91195d992bd97889b250146b84648c98c8a308f96a6f3312d4c90d4b5024353f1233546d0e02f72762e29fcb6864ed4b18681d6ca2a0623c712169693a5b438685f88fa2c0c329373f89b94be4650d2271d0468f6599989111a2e9667f2b2ec8c8346868d80bdc7da324657611b2d80b859b11)))))
(br 119
(k 8 13 0x64a545ea1444cf6479466fa3421296cbd5607797974851961a99115928406474b49cf788886c8c4365f136fa04474c93ee2213b4f80820264c5d1d40bf4d57a8d33249d1321fb2764ca61217a7093d64c245e8fd40d1470a3a222fd64a7426492a226fb261329899f4649092133b4c9132651e3246fa768d2a2114e706531cbe7699868434fd8998c44dfa86a2211efd2163b5121a6f92d4346fc76224351144d1d7eced021fa7b8a396c5c2062f1d086a4e5234ca38bc9c205fa103018e8938883d4c6f74b52748e1b3b6aa4444dbe226df469091eb1308384a749c8e75dc3532cd)
(br 123
(k 9 16 0xbd264c91014ca742832b7d91d45d2380b5411f1748480c8d3212147606cb37c8ebf502133232470508364c5d1d6a84365e9911d48e5e25f374791d394c986a3434d038e88ebf4df31a0482a3a23b3348e0234c97c8d92d52fbd4869114153b1961bd470d469111ea88a3c1463197d3b32c353203288a3f5053ebd62e8482fa4e9d9961a990a348d2782a2250cdf28d3f256638487aa766386a35aa23cdf1fa6f90d6a826a3cdf3563a6340a445e91a206f522e8ec05199782f6328f2ae4a04b17e866525e9f90347d3c27b3b97bec4095610340af48d47c6622234bd23c406228ea7482820e5b0188a328ea05bee111170891b7c3460248c451a22220e1b390ab84a1b2b4cb34659be28cdf888df4e882a3a6f23a1be9b2f32c8eb7c728e5988634ee3a48c461a28c9d0f62354639d0a8ec357a214cb55821a9188891c063b2f11d889ec4750581b2c8292f7093321b038eb7d021451121288a1a9120243497c063a816aa6c8e8bd414cb8c8318992fcbc9d996429be224048eb2c3262e4063afd08ecbe022f4e18c897beca694d9fc64a6c068a32c37ad291cbe6f11408e5404848929ec6380cbc7d8a79332f80c444953245d1d40923378a1c5c3dc8cfe2f480c451d3265efd25e325053fb2d3a099929177e8c9415975f24a394c9202d139e224ec4c90264c5dfb4f11d32cad95b8ba77114689da451d409014757a56cfb4043b8ca7ab9432a45320ee990dea31ed932f86848a0a1032f20c918889184bec988378c72f488a18e837a2e3f65e7764c340fa4091b1764837c15171032f8ebd41fb233f86f45e9e2f437902fd1f66397c05aac3)
(br 115
(k 8 12 0x1d288c145162274c049e9253a511a7c0c474c981a0a2650580b7c4091e86891c05aa3a440a1a991328f37e269101463a9d81903428262bd91931819edfa1018ec8d03207137482063b013edaa10d469030313a4150d4684363a18e53032228ec049cc1503136fa6c72a0680a0a86881c343961a4ec065e13afb2524be1a3ed0525f014e9eca7a7e21a4ec065e99888899f64fc94cbe06817487d89927ea79ee4729111a2897a9f112471d80a74af903a789d1021953264b94d397c35fa29701232404c939696fd1a634e0b132264891372c0d1ec3091264df88889c444753989b7e0a265facd)
(br 125
(k 9 13 0xa3468f62747b21aa3619ab1708d35522669392444b5023f4ca8cb958624461b94809016599432d031970848daa9111a3e881234be38465a0586e57a9131463d9aa9b0a332d1a14705425aa913346591714665a451a6abd58f3f15134d3f489c295a020cb40a1a910a346851a268197d32f5058652992f4ca0ca38a653a18c7f0f5a68f54a67e5f40b0c519276185e987292767ee172cbc7a8f63f43d92961ba44550943522d5938f51cac33844091a30d326aa462e094b0cf574a044d84093ae561af421b394058643522992024890d4cb8461a1246486a45ead597afc8091a4142bc4482c04fa25e9925282a048d488992344ad0680b544551a9b018e1b236a891c351a9184882a34993543ea04415024c9aa8312f4353225f29415025042b98f354151a247096aa45ea21b0511548a024ec63a462218e9182a344ae224ad8e1ec48cbe1a996689d2044357744e462047a95e6ea3a0c469024bc8d86a449b90d978819282065a86cbe268cc05c2df)
(br 129
(k 8 12 0x187371024751e102fd48929204cb23d871911989881235221231911f371a68cca586e904091acb23a469868f8cb844c99211a91232e57484ddca489934f11a61cfd9653c8089938529729292531564cde5ef510544c9b08ccd5054452f46a45d223470a0a3f63b4f4bdeac70c34089d43537468bd7e8c9064cbd32fd7a881234102e57a881488bd4dcbc20226e6372cbd02c374afc17a8c993110c93e923058984151940a6c46502918e91326c40891c251a91749c21f49138491883246522460a81091a1a9197a641c31980831c579aa0b190f284c8d228d1c2468bf4149fc652340c75eadf)
(k 9 16 0x4bc4fc48cbd8f110bd4d91926e0ae909b09ba063ae563bf423c27f1d4088f46ba438505468e19fb2d8e0f631a6425922948b8a04e52451a235c2c797bd423a814d91d48882a6e020c63e92226c4898e3a2451d82a0424497a6d02c90c99199a33682244c997a64bd7e8e1252a0a3a4765e05ace52d97c74c281252206824065e99070cbe724ec9ca7f0525e25b863a475054e49bcbe024348120ac748a35eadf122465c2132d3465861324650220593131321071910669c751340a4444c40c365a44c48c359232464a0632c37e882a7482a3ac7354809058cc4c4c87ea0b1320a80c750231d1a2344fe4f056aa44828a5a67059b8969a68ca065217f016ab0dd2474e540486a441cb0d46b842e8488e30d46b2412986cb52230c8d1f49d808a330d137284a4ba26a8c86ccc9fc4c40a1ac364a649f83c922c92648698e8d51893cad1d23282c044bc8f9da4ec9999013253f918a291d232e53265f3f89846666a5a3c205932f119729933f61b2c4c90261896a7f138e913728810a332d8e8d48ba495922728e5618a5dcc4fd518cccc4dd199fc4cc38e8979872d14228587292b69fa4652d4d48e564b5095d8559160224ca330dcb414c8a1264a5a4689a044c883409f44792332d029110d4c93311e65d2d02c364bf480992419462ed013264607d4c91aa30fa978939beb7331469f83ea648d84c8d221059fa64ad8818e88d174cb80ccc64864a033f65c8cbe404bb12f3393b332a24ebf44792f868817e87f235772d0ad984714685dd6d330923a265761f481235933f61b55eb17)))))))
(br 138
(br 47
(br 121
(k 9 13 0x1eaab3ec6aa8289d7c245f69f4bc2acb534dd22ac70b24d3808b97d8b5324a0bedeb170b53265e424e13d458e4f139188d2330911af51025851a25a8131c5e91ab9a088d245ab277db7c558b1cf57613246aad8e16b2f6f889cb51b176c9176ab80899234b505dd05324bc5dd05221fca346b25ea354bd1aa811c2254916492d3544bd27aed04439bf35468fd174bd2829aa3556691099da3693c16320cb1751a4cd04d513d99a4e5aa8c488f22674749c8e32440a128d282792e896a05115ab7c4292d48896a64ca55888cb4e511138c251ac77dbfc5aa462f48d2e4d57d88f0bd235f6b91727a9c2ab4587b354fb2aca3938b50f2458f53fe5aab0d596957275d87fb246f173231ea384f545aae0620a64a2d2d1726ac8c2f48d5c9aafb6f846a9b671eb5f1fe5c9eaab8d88ea04c905067b1d23c9b4089c9dc9b46ae41015cc75020a6d9e034146bd5a71f)
(br 125
(k 8 13 0x31cd306aafc469274fb1dd34308b9cf033f85cc7c809933f4589f3958e7b031d03297e88188169c7c619037ac5c4f8f544d1ac7748c344c4fb4daa6723e7f89913f19c8b489ca8d63b2c194b9728e5048bf682c97a85e932244e546cfd8e0913951ac717ab9202d58f8c9395fea3081a3905354812826aa1243486cb5fe991379aa0a22daa8499a2674d08b9cced7244c9ba8c439463cccdfe8d808519a43fe0a930fda09ce8121a3f68273a64498fa2526586832c9dfad51168489322c79426fe8d4882051a9b0d54c8d546c24898950f284a3546ff21a4091f6a9413564e7f88d21ad584a4592df)
(k 9 15 0x4bc30d7e235a717053499488cb70b263e44448add7f031098b89b5583c87746c5da60d346c5d7e4251d13948a02122bf3463b1711f31cdf4d91d68c4e0a2fc4bc9f6997e5ac4430d7e991764893e61c1431c47b0c4de02b918e5ca466a17f2f12291c5d3788884a7c84a460a8d81ba48e88ec5d13828bf324354bd246978d531e82995f89164c4dbefd17e94a3a17e91b7c64846b7dc230e53371c237e3b1f1015f85a9326fcde522ac40afd1f8e8ab2d5c20fe9910d235331f64cbe06202df0792ee6e55a647286fa5ebf4cca422e5e2d480a35bee1046c0cd322e5ec911b5fa3e1d27ea048d6389ba35bf1d8991d2643852224532bf2d4a09c28e9417285366e91c6ccb80a344dd0d518a5a8d036582353331137a69495351b018d901504a929228e82917eb262ef5091648d12ac8e9fa6fa045d89f1224fc6c8daed7e9920218ecb37e8237d1b5363a8d13181848c0d961033fa0481a45fa13246c0465a46360de2349908a34a443faa696cb51b25ea193031925faec64a8c99863d0c5591a5fcce03111564051a123030968f34b46a8d92cb040cde024dc96a6f014696a26f0350c48c4d92df70840aec9791a9911a88afc8889ec7cf58d88da971f2970d51b25caff2361ab1d34cc38f89b922df898d31d286c8c669871b7e8d31be489a6132bb11ed361c7c2dc22d22d58ec8c6a9a621a22dab2f11648cddbf138082de7e4765e3251d6fa6c4feb69bb0c86b344d5be37c5e91b01129409322651a91132e51364cb265f138188ca028fa7ebb1328d8e58991144e067f0c986a022d49d90b013249189b7dfee7)))
(br 61
(br 69
(k 7 12 0xfd3ec46bd4bd23e7dc146f9ea1be77a34b55cbcc5f85cbedbe738fb2fe2f6308d7790d8f8f3077c6ca33ccc237d1b38a34ca22f096a9171ea79c7c80bbc3d63e77846c8dbefb5ca1c5a87dcf4d111a649c2f58f8fb77880bec8ea823cc919f50241602246b970a3470b25be234d51aa3d5027d25286b857e37c80b5472a027d335cf13)
(br 102
(k 6 9 0x1ce37df7111cf0516ae10ff31df637c40cfe9f2edce99232808ff7387fd05ea26a19e4248d39a0a2280b7df620323385de8d)
(br 91
(k 5 7 0x4f9768117e73a14206817aad44145cc0dd226cc3738b921dde45dea8d)
(br 146
(k 6 11 0x325414a4d517a949aa7d0bf5e9aa445293550f090fb3ce3e1aaf3939ce355be3ed8e9b1d247d277d872a367f20243532bb73b0c79888bcd6a444d52f5f6b910d778c92d5e6e1)
(br 36
(k 9 15 0xc90d57d8df2edce4456a3cd92ff1aa5e85aca5ea3547396b29898464b540ca45f91a5ac44d57f9f46a97a144f30df7d87f91c04919f71146ae41aafb1f6f30ff73c0cfe3ccfb16aff5187a9fefb6389a8ffa6a34b52fcc908d89b9c4ce9a9a8ff4262294bec6489f7d96af36fa6c7a8ff8c8a6bd4988a6c05317abfd925f8939fc3563e435fea37d872a367f1fe8faedcec30778bb7fa657e2659225e8bbd4ef063cbe3231e46f31464d97e4bc79d3632ff4684b5bef31137991944dbeff5ab843d488ae5f6738fb19246932f52623ce22b90bf779e6e1938991f67396a7d0f3469aa5eae47a9de465bee18986abec819be5db9cc92223d4d18ead428df65f8df2edce468814456a7d2226a85363286c051146ae46496a1467d46b85fe1f639c8fb26067f1ea444e17fa8c4697e7db1c4696a11af36497e40dce4a484c45f6df4dd9c648e732495222b51012edce997f9192fc94becb513240bd45ac4c35662356022fcfb2d622ff3e9111f6d52f437cbb809233ee228d5c8f51ff1908d1331f7ab243fafc3f946fb27e3451b3f90d2031f5db9d861f6325e63244c97a64b9e067f1e67d888ad5fea314d3d5f6c711a5a846902f36497e739332668fc449fa5a817db7d361bef51be226df5fbbc5a9274b50d3951aff18e1be7fa36323fd1f6491f5abcdc37d)
(k 9 12 0x474c92644292aff1aa23c817a8813564e1026aaee262345496b11355fe7d0a9a7e4febedf8985fbbc4098ef39385f85d64a54394c22545190a5925a35fee117a1c2ff8287d215f62056a0ce3f87dcb5beb50b2850bb798f5465be7946ae4898d5205e61ca265ea355931f5188f8617da8c4a855409fc7d87ec4c89bfcfb9f8bf3ee12851e68f9414fe26796f88d13e809cafb63a6c3d4b97d9ce3bcf31f679b544ca1a63902f505dafdde79b84778428f28d798d508d799ab417dae64e23c991de1eb536fb842048f35576214b56f9f4778a09c28d6fae6262fc2d45d5488ead50a2ecf33252a690b56f9133f45abccd55d8e12d5467d04fbce0a27df637d115a840a1479434e112d6fad51ab97f8c91e6385fea3030bed46324fe3ecf31fa7d9ff3f17e7dc250a21a70a0c7eb245a9c2f33cb7c419ca1be8327ce57db1d3767))))))
(br 54
(br 70
(k 9 14 0x5043267b111bf012324467af30bb1e6df808cb3ccd5988799dc4c5e73d88924988fb88879d04d58ccec659e6276df2dc6f8c723de73da0bd41bf013485fc04f3988f32364c5e6bb11934b7dfe444d52dc69916f337c6991647880afdaae9848659be5bd05ea8716e8891f1ea749aabf458e91eaf3355a63a4f5638811170106ac0626277017f9a46393b7fbd46a8fb888d580c25be9b262889967394d26e7d898a9ad380c5dd27a8e7080b557ee90cb8dbd6761d3033d56ec311734e02226df7a88f9eae90c6a68bd534418c711249594d541445160e2634ac9f13e4648f019db7df60ab48e367f1f691b7c80a268b28288aec445763a4d580b4dde20469cc422c91aec91b4c7db7e6a232bb22cd3a6c0445a7609e25a050a5b828c64d347d045d9164ad1f5a91f3bc8fa56df91895b7df63bd1f69c45e6b905d90d0a144ce37c32cdf7fd35173cca61aa25e9192dbe79c24f51be3a4d5afa0a79c4d163545c9aa2fe362fe0617f392069f63ba48f9fef30ff3ed8ecb0ae318b6246f32584b2c83d0ce4b35840e226316c572b24b3886ac8ce729b7e763d5052327491373a2282c0c1be838dbcd6e911ce227053d4ef5b889b1d963fc48bec535fe29a9c99c63975f74110110631cadf7112264e4ff272c77d8ff80c15becd)
(k 9 16 0xff31cdf1863ed9a7fb9c5cb4c4aaac778cd7d9e61be9f2ecf37fad455866b9cd3548798f343bfccd5a974848df668f355838bcdfe1be5dbfd0930c2ee267f85da1c5da3c3fd6a3cb7e761bf13459a52a44cff13e1e6ff23d0e61ceccd5491913f1113e23d6ee90c77489ca4c9f6f91e6948c143f43ccdf4fbee4e26f030cefb61872c0c6fbec6fbce261be869fa4517449d2f5049fb39192d516464b55bd35ea2d44f9ce464e77e8fb39dbe29b191befb79d9c799fb3b7f8f31befb0b579c9c738d37db0c738c737df637c46e7af35abfe221be27dd25ba4454dd21fa916f8e937dcf1308ca02f39dbfe0a8108f255fe2127a9748f11e23c816f8ff37d3e37dcf3b1e6659be8b438a9618939fe672ec3ce4e8994d7fb7c79a0623cf35d8fb21cff1ce8f232816fcec3cd4d7a8f31397d9e6df1befd89a2d22c91563ccef6986fa14205be8b7d810f318cbfc7dae4c31e6638fb3cda69b548df0bb7fb9c24e4e7fafc37e267fb247d895b7d920c695936df738e93ed7f3b1de73adc195f644dce3ed136482990243c4d7e8b48b5437c7d898d14646fb9dfe1e6ab5c83fb9d8630d261e67f31d361e70923237cf319280b9d03130ab798df7dae516bd))
(br 40
(br 70
(br 102
(k 5 8 0xcb242f51035bb9c263358dbbc4f62231ee23ec779f67fcf5199a87fa8e42df)
(br 91
(k 6 9 0x61c0c808c326cb981ba440c48b7e2629b0341586e70bf848bb89bbc1fe262ad0e2471b489365cbcc808bb24679b7e82f5)
(br 157
(k 8 13 0x40c1ac7f4be32f3079c649b4fbec659d21fca0cbde6f51d27d91b3a48f7ac5c202d34791b3a469b54fee718e5d84dbccce39c69bcc639a6f547895a330119651beca690ef31d2505e6f53fc7c7aa22206e73d6366a861c6c8199c8d87f6ab4c19d22c774afc122bb6a9370a380c4451b2dc246c63b2dea17e7ac6ca317f117291144d012267aad45d98e17485356bea5834922709fca341c646387d2d546fb79bfc13648d22e98182154d70c65fe08f1310989c8ca09c2504a0b54e1af8e191c65e626ca6c64bf226e780901146354fe7d09f6aa1c3c94633a6c4652b3fae43c8cb3386327e12917d84063a2e4c73fe8349484919452034d247597089fd3485a0a05eadf)
(k 9 14 0x1a65fc5cdf226618c374c0c659d223aa0c4dbef5135749aa8885cd050144488c25befb0d53e891b7dc21a6e93545db7d72ef0e1659414044de32e16f9016a85d946ef1336fbece588bfc938ef37e8e8b9197f86a9fc8ca8cfa282b529a749e57250d1f44c44d273f9befb2be49e3e6f9ff1948842946df4dbcc1236fd647f91f3fde7197084dbcc47de6e91277087f5c9feef1093fd3e2e49b79bee225342fc97c647acdccebb17e8c87ad365a1beb99a9fc3fe320c6df4da8e0213581ba4f525a5f8f569bbc137358c9a6f3988f506aa9aff3e9eb211e63cd723cd363fc8c9a6f36acc41bf35355fe354f507f6ac4c4669aff3e833bccdf3a4464fed55c847d4397d34d5618df1fea34dc041463f9f5fe0e93bad47f5c8e923e7397f013ed8628c674dc44778ff6587fc04ef88891bbd013fdbe2569ec453115d7f9be47d2ba6c65e6e1c992497897c0cf31aa7a972fb6f9ce20c70994bf3d5de3ccf51f61e4a3799ea7d1f63edaa7488fa32bb1e5e6b91237a9de37ce9146d57d85da7c7db7de691938f33d43c8e92648cb54fe7d0f2354e93f88cbce62b90d53f9de32d0d6fa46261e4659aa20d327f0fb9e8f338632a31e62ecf36a8df146f3a08a0b7ca0bcdc210adf23652de6bb28e020ee28e7b35889a4889762d4797982ee034d1f7116f8bb6aae43ec536f9964654632e2239cf36a8df28ccb1be79a1437e027dc44d519a45fe24423cf2d311e6aaec21889b7ce9202d5299fc424f33ecff9e8e13fe32a3438428cec71d279b4c7fa8c4890a18d46244f33c888c0cff3cca0a22fb33b7d3767))))
(k 9 17 0x74aac64a1c93119419264acd30bb799c319478fb4f4355e71948ce151879a1c79a4c3fa7d6a7d0795d88f26c6508eaacd34793e4d3f8618f2464b930cfe8f26d7a0f32e8fa9f5aa042e51e3352628c7f494cd4383fbfc779e674c74f50fb6a8ef3ee22b90fb74b0c31cd36aa6d02a907d9fec32e89f39c819ead38e87fc447f9e63fdde7ac74205e67fb856a3445f9f6899fe7d1ce7db0c1e7195597ee1081aade673a6d7a8517a21b3d34676435ea1a23ccc92ed4127dea4d0837f8ff73974649f637cbb73c350e06fbd4698ff519bef326cb41932f3f9be405f61fe98b7dcf0d1fe73af536202d317e82ba410a9f81a364bc98c6d920bb2f69bd46aa1a21a7f81888a04d569946fb10169881a3d1b3fd0d3f9013fd0d5db9d861ea5faeca09015e872b1e428507f9de7a8f579d268234ce7988d5276ff1ce6a8d363d748a404bf39d7a1f682cfc7f9e46ab4e422267fb9dca7f1e63ccef698d5282f3404e57da8cfa25e7f236bb3bc444df41bec9f9fe8d8ff6f8819fd3e43576e766a643cc8c91737cfae9828ff3d4f36491135481ba4df5f8818ce63ba44c93ef332c30e3e7fa8c3eb543561a64b7df63ece7324798c92fdfee123ae91f637ce73263a3ec442fce78e89f3e893a2684bece786b5423de6749aa435be1fecb3a4df498749ea7d9345f9ce49d096a9f437df673c35321fec91bee74f8cece07aa32ff13efb39c9b2d192354e95f90373c743254632596428f53ec8db9d326ac34415d23ee2227daa3cc7aafc6a9964fbec72b9d327d9d81133eb549f74c141d272c0cfa384d586afc6aa0a4154d44e063561ae75b8738cb7dc4473a659a91))
(br 127
(br 102
(k 5 7 0xa91524a8a332d2269122e116a70880b85961ea9f47470c05be8d0e7488e747cf54f8e73d57699)
(br 157
(k 8 14 0x16af3394799966f946e139c4b4cb709cf0d0df649cf131e663946234c96fbec444fd8198e13780b854611a40b243e91b016fa6c19651a35c228c3851adf0e146bccba4bc8d122cb0f240b7c1f45ca36021f4b9409221bc8370bce9a2020df40bce828d202bd196535e66fb850a19341141799be810e7408e764a45fa09f41a14308b91a6028d08d6f83ea348379a05ab192366fb447e941282fb4c865aac79ad5c225e1fd3e991e665a9a27d417ea45921016f92d79d04519be79b84728df4091f505197093780d351af5)
(k 9 14 0x1466a93e499f41a4ce384c95188c96a5f9f4ba3846938a546589f708f332c37a8d92192f36aa44246222e91113770975be245961fc916a8cb17663bcc5e9c2df388f31aa2ec0434c44911c44f519a1a6ee151a34187292acd23cdaa504779f672c451a444d15e87aaacbf1437988d6fc65c285206091819768519dfa415191224650a27a7aa328d33aec48b1de62448d31d962f40ee694a922c92227991970a354624c42af41a47d26ee25da043ce82889053cc7d2e6021773770a35be26c91093a344f911469f464a44cef31c2325221e69146b2c21cf2404e1184794688339c469fc2e9e42ead502df0b57097a245921e44d90e611193cb84659c288a451aa310e2ac5d708fb464e75e873c0cbb1cf1b1cedf408b94446120493a5ee10cb8b9e670a451a850ed9c2325aa7c5aa4cfa2d43caf41a5463c8fec94a83cd6a8e9a4d5384344f225e9fc04e18caf50a0df106f3949c26ac6479136c90677991d3847d6fad5020e15d9ca851c2831c27d0e73e97b550bb5f834b7df62edce791ea88a621f60270cb44190230cf22047a9545d3fb2532204659326a9e7311966a8c96fc844b4fe46cd53cd76465461a44da647dbcdbf0114650cfe39e3e2eca3778a3266df7dc443f97620285888c96594b4b493a5f1979864d0c97cdc9bc654657d2d4dd196fb851a49)))
(br 119
(k 8 15 0x3cca308d91b7c5c99a7a8669ea8d2056a739571b08d5c9ead30869e68d204d54888d7a840ad4799f637e468d12342aad721572b16e519bf23708559a455b845cb544aaf49287a9c26545a0479891848afc6d2b48c45977175c88bd05ea3cca337dc246d9a8d25d8c282df46a3a245aa2828d355e61a6819497a21a2056a5fb7dc3131aa27d7e2e4d50fa9f1ea5ca05a62545c9c2855588d9aa7d0fe5d97a35556215e6b91d2889e6911236f83faade6e13351b271222533f34c4696adf2b88527e8b34d564445ab84bd246405d21e68b38880a2d0a1c46937d6e8d5c9250f23cd6a8b11d5ab7c42b4d021dc22dce7d9a73d10a48afdaa87)
(br 111
(k 8 12 0x812649f1728d4044a91a6388d40c1412350532bf1ab0532626fd080cbd415f8e113e815a840503412029092340c74918b90c238b1c9cab28143626e146bd41ea5c9c319469923d4e12e56a44c7a945709195cc7c64881386332741881102889f423502f516a4451ab916a31c45ae51ae191bcc13240c0d362047d0b58e8819cc148684da2d1b0189844e0a8d2659ae721a5c9266a992354872e57a21480c3420d36c7276d518ecd4c89b21ccd0fa7a99a5cc8482a6a334b9909c49598e6692b5cc4422daa8499a11923cecf35cc051a2d47d27286a6c4ae76465164dae4116839488d79bd502fb)
(k 9 16 0xfe9b0d540848b2cd53d51a5e93270a0b130fb3f4f59f8f54f8fd1297a8e9122b761c0d7f371fa7a97e4ac91394749aabf7d94118e8d354204c9234d5489c27f0e94668634e569f79c9c0e145afc4cb4c46b1dea136ab1eab50f569b1c6189b30dd23244f9222447f64a65eabf818899bd231c2ab1ead379cbc749e6325ea3ec79bd6821eaa32dcf346895c9daa1d2b9334e13d4871f651a4679c9c3f6567db0cfe3f50112d4150e6184760a8730e7a30da2e93ec5a8fd32d92394c97dbd67e2828d3344acf37aad4405c257c95d2cab207377ab2461b4e5e2443a4b746848a3532f53843a4b7468e98e8916aa1c1ca856990d46cd53fb0d7f1708d1869969864b0d174d51d192e18187726cbf0899868d9ac0c5da02244d12063b0574863b2c13b46a45aa4d5ca1a4c33544d97e8d80ba5f610d46d92a30b54094146881245c2b73a455a727485f95664c0c40956d397a36997a84f63a8719211ac98d9aa911928c88755b846988d9388ccec55a3327a68812f49ea568d388519ab1943ae4265562357210164c6d0327689a2c40676d340bd5e71f0e92dcd58f8c38d8d323e5fc6e263a4b7122d511f69a6c34d325bb0c6a9a71380869b0c335161872f5d9a72319a61c6dfa7d82356e27d32cd26e264b79f9311333797a6c2067e7d8bf9bb0c2368123529324bd1929997c4e06e7))))))))
(br 145
(br 61
(br 123
(k 8 17 0x10119a7abbc08d8f992809fd8622c4663a809fc3ee2222c57de67f37e3345708b712782b7c6f9fb452031b7aa043ccc904188b64b7dc2669873d26c66b46220cd9cc9c8e8df70c7e0a193614ac9b13e26adf64bec5eb46122367e905384876fa0c37e0a9f7a8f533433657631c27a99a8ea1c286653d4fe425593d4d18fb0c1e47099a653fa6e029d2065dc95d8dc24048c9f777099445f7636688fc043c9fc829329f4db1c3ecc9b096395884a0ac9050c15931f13a3fc058623b1142484bec3f90b014d84e90a54942830a182a7c1fd3250952c910a1371f3fc05ead5)
(br 111
(k 9 13 0x1053f423428a747977c3479a0a3bc64bf61a0cb1112564904325faa11e6d14e8c913a2768af31d279c143253a4c5aafd3ec4c3249d7e84ec4d197989928464c3450a75f613b053f427626f313222daa2658e3253afb3ec2486a9e74911285de2124253f192132b7d85193a8313ab513a45845af46d9ea346a8831e57a44d1946c25e6b91de1194ae224660a837d8418cb114a505265facd0554ee95d5c8cc9d064a45194d3c9170d1278293349e1a4d6129d648833244b450a7496a2d930d778938458f34f81c64468b52a8c92728d4589918e8d9688f9f64f627714ad3b111134ec25e6e111a4e90511b13458852a4a31c240a7446932275c24910ab7063145054690d0e231a7532cd13a2659a226e15c89d43a850633440a0ab51026aa853e21b4f25a3861a5c899505ab135d8811f44693a84ae42053a4c8e1469244c8d12051a5f1023c8d546a2c264e1206528d82e91b19425721165f6aa85e6f5)
(k 9 18 0x39c749ea7dc9c7a9d31f1f621a7ec747ea22c977844e5af5103290c9234a17ab54509133edc24d86d204a17aa75e6234bf186e73cc50850c0572ef0a14062e202a7a85def58d87ac9c3d4fda78f579c5c7a879bd4b9a783cc047ab25863a4f31ea79b25371f08cb2501618ac84eb268afb4db9e067f04e972f38fa2e7390d7784697e7a8f579c5ce710a549015c94f7a99aef8d8fd3bc9f09d2e4e78ea12709eab18b9384f5046ae50e445c2ef39e9e2e4d589c0489a127087eaa5eac99f879c7c8b9cf631e61ea8d3ce2e73d3e068b0709ea8307a9e4fd3f8f59fc0449e9e3d4fef38b9034251d1ab01222818d58e9035cbcc2e4c2435013450a9c880cb5523cd0132606f58f84050d7090d5c90d4059b4f2224761a334b93844e9733f11b7a8ca7f80a1c7ea2286c9ddea31037489cc4c5b9d2405ab1f1fa132bf8d8991728d6ac5dea1c27a9734f0b946c4c205c27a9fc0c9a2b85026a9035cc7de62e4c304ccbd8666bf461911355730173aec2e45c88d4dc0dd22e481a4f097d8712749788c9f7274f94f4bd1ab9385e6c7)))
(br 54
(br 106
(k 8 12 0x7b9e69f2f43cdbe90a4e205fb130c7798857b9be3f482a12fb06f2fe0ae94364e0fd9c83f14e5a8124e96a128d176414fd6fade26910c749df6739e60a70108d2160248c25ee9b1f62b3051930920a8881fa4612fb0e21f89d244a6103437ec05eec312d425ee212f72128cb7df6425e634c469fc4ed4f9fa268b11669a1a34c469573ba6a1453d3b73aee02b9083549362034d121405723dd86404f32f9fc8b9beb1aed1a1566991b012dc79c9c41aa4df4e8d31a64e5414088164814e9af737d1a5f28234cbb37d1a1ad3f3b1be5dadd221fa8991345d059fa442449c97e7e8d1064fa1411abf8baec489212451a414f340b7d16f5)
(k 9 14 0x27d22c92f4618c97aa047a9095e861c0c8b34c69bbc6685ca35061fa812768d4884059aab4fbde223f449e3280bdc7ea1a4057266bbc45d219abd6368513d4b58627a5d4f89d46cc313a63a7e0a24efb3f44893e245870320640e7a96c4449ea6236f54fc1502202b931c40cc640503a6cbc40d3a4250140d725313581a027a90912268bd4c382c6d1a2e44db1c458b9818ef186bf8d829a5e9b63c04bb5eba4469021228d6384fd928b7ab2c27dea13e48bd4868b988bbd164644fc34274b94f93513b0548ba4468514a44e903054f88d11a4fa730548bd6061de235564088fc4572831023bd1988a0a912124084e8cd5c946222760a9f7b882ba4fd1034351b46bd576b71a67b880a228d819050b782841a04c97ec649b93888aac9d06f2adfa4a4ab93aec4144b6228d48b1e261fc2ac9d3491b17081c053af711ac7848639039ac05091ee818c73dcbb40e7b115c8d340c81a7c4cc4fc0e3f0514248b244167a4151749d032031ba688b34cbb46e5a8d7abcc48a0a0fb39d06b95e88b1064e50d282fd89a44888ef86ae4504d645905489292526950506f54090d0a70513982c4c86c24a08be504a09094e60abf48bd4848fb3de221eb1b31e0acd096c4dea8ca1a4d541848f7434419772d27689bce22b9468868ef232f73ec92bce22b9053572f73f622cd11a3ed930912121341289e610d5090d464f341ca502f509d31e1222c48a7445906817a99b054f84895c242f582c6c414fd898fd13f057aa045b841bd4ba9d1137aa12232f73ec9ebce22b910539c8d488834f8f55d88b64c350edf))
(br 47
(br 121
(k 9 15 0xf54760a80905698b913740956204ab2e6de8b102468856a8d582a22d305ac762210248c74f582aee662e446a02e1040d14fa5151af511622d515ca8b1d81c7c429223844391af5519035151325a81b845e91b0911af54584890ea31025ea2c4254669d04d51c246e1240d1b7aa349e34c46c0c235eb1b1ead53fc5c465a61193d50a40a84ab5d8b746c50e32899f64b51b7aa047ab541fa96bd532102f546aacfe26cfb51c9c11a5589ec4e2e7fb79093848c9097dc9ebe132bb11aab13246a8c8da127e97642a2e9ec70c714642ae45cd0c23a93a3546474e142cde3208d84b54b91727095d8ecde02272aec7421caecde3a8113682b544050a81ae63ef7099518bd25a81458f517afd17b090bd264d2102918ec14f21c2871ea9920a7a9fa81102d550888a3a872056a048ca4ae8726444dfa81122d56491923a22e270529e26e5cbdc8b4b6e3112261fc7912485356330911629f058d8d544e5a4d4d184bd51adf)
(br 123
(k 8 14 0x2df2f1bf373d45b9be3554628c6aadd361f4851be811466fa34971f11d51888a8cdf4693211a4cbd63616e445be8d5c84e632a31f6996385ba5a46c446fc1482bd42231f5b831c7dbf1d1f67abf5024150920b1d127829fa84bec29309469faf56aa446388ec44c746d0a204b95b88131d324250520a84bec848a982bd5aa9f087519be1eafd20a38632df40a3644448c2482a2257612fb11a4887f22d021fc8154bd5aac9038502852665e1faf525f1d5182ba7d1745764b1d438855ea8cb0a32205ea1e4854d85e9848533686b75c84ca8d8e1ea9923a8519b438d820522fd09f985161eb3f3fd745c87f619eb3921226e3a2848d7aa15ab01)
(k 9 14 0x913242044c942d54889164c4c63a4e3549ca362e44c911231d6f8639571345dfa136d30794db1c2fd7a10b355351a505fb178085faf48d186bb08561a12235729f1059e9fa18e5ccd45cc151a9181ba446cb7122df8c8c317ab97492f46c97a369917eb706326522df868bd17a5b9bf29152489931b1432dca1b7c699bf378ea0469b5440ba429ebb618911769966c35fa2dc6984ccbcb781c344cd1627291215a65db544bc53748d32edaa5bae602e709127d8e1fc749aa998cd424e181a2e5e0813567e8b0c91029170c0d27122c76586aa64639aa86a348f98f013254628f0d1aa1e46ac261a9921a7ea0488a0a868f24d50d84a3421c9113f4ddfa8b8992920451d170d70849e8622e8f0d122d584b25befb0ada7c235232f818459a6266072f09181adc4c94f9b89f93c6d7e1a619284a66072f0852448d2050981adc6485da029923446b2606a38f8b732ca30d31b19658e368d11b28ec6d51fa8dc0408d3567e8b658469aa8b0c34c9aa7f8d834c6c61a82fd35449daa406368d51b262e1a289a344750e14631994d54c8794089ca2c82c6c6a8d586c251a910d54caedbef5)))
(br 123
(k 9 14 0x16e798b96fc6427e365b88114d4893e8ec0dbe6abd423b25518c31724853a9f5b9270872e9518fc75e6264911ea8ea0470a75be24e2449b8ed443fc85ab050bd5c84f922b7214325ea99978234ba42c65e62c72b10631bd4d12825eae5be4151d384bd3464a1dc9dcac9b3ec4690a4e92f37c4ecd522f56ac24aa842b0cee1e6aacec9f8dfaa88a70a1c8e992738852a6aac39e84250b5510a51c74f34d8a337c37e7aaaa449e8d5215366fa7c9eb25f64748ea4e7727628cdf438df70846b7d733d77837cb7a299a8d28c8eaa423546262b1cf5453356e910812f68a31cab136818ea1632061a150230ccd4ea7c4dbcda3110ab31d1b4c837a747a9367f6a89d1c4849ea991864db542dc61936d53f84dbcc4dadd3b5d27896a9a9aa44a6a3a96a8c4b4bd4c84d5ea7f6ad2c1fde62e56e3d5aa2e4d551d74c24ec51b0c4696e4d5254ca6e062448294d46a759a3d4cd0b22127099a59204fe204de384ef63059778d13d53e2ac813791b3fcec7a99a14ca326ef346e3a871ea25ef38e9aa1dd3e1ead53fa6d0b01)
(br 121
(k 8 15 0x80b85293548e9017ab4c44e3e11a6ac4c6abd62ebb12f899c2c710e708875c8968854e8f31f4d81e5371f172ef173050b926e3f116984ecde43c7d76105a79bc97848c75114169e7763ccc474a7972524a49fdeb0177c6c5e891275aa1a489a6a7aa347a88d89b54fe07f469844651abb97c24978f5384b923a474f22351d698a8a4a4f11daea4a7f4ea6e3f03109444889d31d20a84b552f37835aec20e32c74f884d0c84a0b4f17a9a9aa88a0b133ec50e3a6ac641ab09a79f635626f53f83f9468ec45df27119818282993565b1309f4750646c0dea10f1d23a89a4494a366a93af58288dae2872e48ea44476e295a74439224b49d7089d5ca362235431cd54ccb42e50f1d09f358c64acb268a744caf4194a2cacd1898634adf61248535632504d17aa3612df)
(k 9 14 0x122335be6a848b0c9b42c651f44c8d898a6c5d8fec3335326a89f2eca6a226aa456e29eb9334876fc34214d569896c44b73557621a9914d61ade070123e1aabb9398e27a96a462e474916f85e91a9b132bb27a0feb946894cf54d414fa9f212a6861c148da367a9181896a6ad30fac728c468d373d2c8ea149691d354b97397ebb0855e88d9ac0e02e91aa658993a4619010fe994dcbc93b2e0625a84a4f43122cb638b923e37a444dc043f9199fb85460a358d1b090e19e89f8a3216128d8c846c26568313d19b458888d264d58293311a429326ac9e1a264a2a6a8d1ab0d84a44465721ac9390a4ea0e129f21a21c918989121a88a75c22443f90643a7612c96fbec12242aeeae08d819036997757748122d58baec4092246840cfe9b035b88bc0d96283130c94c96e212911330110d4cb24ff03064a6606d39792f17614cfe41893a64d6bf20210e4288d245aabb5f8c3122106d55d8d564d3d013fc5e36234358356128d2dc46a64c6910b526ea111a50c0c9aa12fb35a7c234d63186aa6435a345ca1e26bb2424861a8c84ea644ea34d58488d47450b54a09416aa3a6120a485c22e49d206822dca16add62647484a344249d469022e49d4fd3e0629a81a0b371aa818d5848a182d3e36836fbd42a4df888d312241b7dea4bc993545c9223d53242c6c21e3a48842a4e916ab4c46d2f444d548843877939e63aa30439e469235c22363a13b294f84eb85920d631ccc31c6d22df868355eb4b574853342e5d2245aa1eb4b8d91b3d50ad309d439722e50d708346368d66a8e02ef))))))
(br 152
(br 61
(br 115
(k 7 12 0x2271b1134586a973136f8c311ab95dc0430e36fd226254992a58646c256a988a3b3326632637136f84448d21a99a589526636c3095396223a4d54463f335dbfc8d8d521a88a325a9111931954bfccda1827e22cd04354bfe662364a9327f1fa52d3388a36a961bdc86854c448d2f54f5c87f27ebb1774f6183951a64d3464ca486a65fe132df1327f4d84dc046fb242349b88b962703)
(br 95
(k 6 9 0x1771744c37e26fd10d4c91b8bbd45d899c6dea7086f8ff1b4390d4264e355091c30d89bbc237130634c92b335d85d9c28d1c2992a58eff)
(k 9 14 0x11d0ff43bcc7984f9e67f2edfe9911d7e83fbfd177a9e6d522637dfe3fe1ae11e63ccfd0a2ff2f47a9ee7e9a55217645bcca69d2689c21731f1fe8fb84d1799e4385ca474e12065b907177a91d2ece17f8cd504e553431dcb1121a30c47a1e2270ce5ee17c229a2a32ec2fb1c8b799851a22e7fbd4f707f438a32edfe5cbcc79b542e8f31e6653f8f7458f73fc2ebccf2e150c64889ca7a84f8955d9cb110e2659d23a426cc31172a35fe504869cb4d10da6c742350621d3e26dcb117b82dd1172c0c88bdc8c9196f8950c2e588bfdc2b509d6193670820d4ba6c6dea266152f58dc042764e8dc4446deb031138091b17a992a44d893cd5c29d8888d93a2e9aa951b4bd84b7de63d51d079aa5eb1b12770c4425ae193c345d8f36f87d938df43c248d84f53adf2ee1286c4dde42454c4447d1d80a1214b9a9cae130e229d101619eb1b23a848c321e22d514237d3326b27438af9fd2f61c35ee1cb111ea88a1a99103978bb40e22e11ee4464ef32663ce3611a4cbd60646c88b94e10e58fa36f35d84f63696bcdbf73146232f7549111eaf381854c44d55d953152f309d95a4ee1285be83266395864ad46465e60e53cd19969eb1b2028c91b7abdd524b42a46d7ad351111f4466693bcc84a327ab55764cc8dbcc518a9285e71927b131c24d9430d6fd7c21c38a22f310d3cb851a21c8ca22f322286b852a28c2691a7f0fe17cf30d4c8e520288bcc848d58092f5361a4f622f72228ea1adf0a6b7e1a2070d39622e14e91d0f37793d465ef113943e8daf55487090d38492a310e70a7425b0d389fc6d50d2dfec9)))
(br 54
(br 106
(k 8 12 0x39c43b4c26d56202e73bd7e27c84bcc21cc3012eda630c6fa2cbb64a54809012892734869c04f31a6f53087a98516212f73cc4b5fe4ccd386bd58e2668dbfcf322e4b5fef55da3440493c25e62031f46d1710979c9dea3d46fc057e0c321c8d34c0527699091ee21dbf0164a7413f2d7f9fa2ecf7236fd739a60fe4190eff3d592a921211ef7869091767bc35ea21aef226fd23e8da2ef55f90d404fd0a59074f45c8db7e1af773901212f523689bf44ed4b49ddf0d23e8b911a595293bdda691)
(k 9 16 0x8754b4ce708754c641caff3dd0eb51ee25af33dd5223cb7488c72ec43a755611eef13ae91524893af3698951264389f47aa45b91e917384fb9c2edd22769f6fbfc6f96eef3dd6a6912b808f73d56e3d5960bb091764264ef57985ca36638c730c2463bfc69c05d23bcf739440e6e69bd47a90d7b861b9c45e9af508ba6f4d7aa32e581adc405ee49c53633037ab2c47d178190380a3221e12f31013fe420bf34e2e89b1e123d4ff1ff4b8d869c264e1e6611a463a6c739a6c308bb9e02b923e8ca9e65a4606e99a9033fc1cb277f84d9231934e06e90bb7f90127ca7a448f2de06e703fa1cb924636939762e527425a6ef21a20d0d20645d06b98c87f738833955627243606b93351e40461b9429a4596f71362edfe23f1b31c93a96ff4892729f031ef4b5c8459768726cb95585dc5cf723693bbd1f69bce228d0e95487fba44d972f34685dbbc275365cbcd56063a6cc38184e99cc77fba4a0a5e61952fd5f85c97672c0c3fcb974c04fd73af44e509779ee2edfe186a11768d2a5ea3fc2369faedfe84bbcf7888819037fbd41bca63188d2ae061eaff43443a7586f7659033dd0110e244889a488a1ddf090834f8d243a7a86bfdbe0876f94f47cef27adf23d224cd4b3943dd526f9772d7fc441fc54bdcdf2edff010f7a584899c559fcd393a06106696fc248da1211b1f8187f11b0311abb7fbd5e6c9))
(br 121
(k 8 13 0x29a88bdc22ec746e2246cb9123377bce4445223f86ac7c6f1ff3751c9c117117b87f28dff4b29ea3a9631cde11f3fd4f3c923359bc0c3fdc20ff1b31cff468f56a88b1fc5b9e4518c72831b3fcfe8d356320f2e11197eb547bc74519168d9ba8421d2a22e4cd038fa35162127e9413565a9923647e0639511424f593a34fe17693cb499474bd11ba58f54264e26a8e8e1a6c66068d3caac489413552a0997f957413549a22c991114267a952e85da544c8de6aa44fa2ac255463c8feff5e91b14b808918cbdc3f9193d547271223d6367fc0d1ac9122888f52129523e91648aec04a10fa809fa9112784a55aa3551b47511068d3e128883cd3e03171034e6023452788c7d1ad3)
(br 129
(k 8 14 0xe90869ff1d46d1f46b943a4749fe5e2451d6f87f98e7ea642ddea4851b445d28d1d272af6aabf17e5a8bb13ea10fa868489772f7eafd321e486886cbcf2a11cab5708809cabf5e886a22f70c35fba4709179abd48d8e18b9177aa1a28c9188b951b3710d3f4d2394fa4887e9a63a37cb71e49513ea1708795e85196e3fd1765bd48893727c91a6bdc48ba43a66a8e89188b951b190479f491888e544445d37808c719d2239622e946b4c435ee47d0d11b1b7a88ea1af723a4de1a29b1f46b948694b4dd392969bc6d1af55192f4fc7b8f57fdcc9490d7b8f57fd2cab658ff6fb245b9fa27c34a545d93e7d246220e555adc173012466ae94684d9fc8b0a91e51e5bb94bb5e87d2f59227cc911b3faec2366586a4532e7)
(k 9 14 0xd337d365fc4c29e8d698911a68d5f8bd17e69a35cb172665d8d5699be1bf338f8d307d9b9aa86b7e26e71aa4c8a931c559d22443e91b016accc1ab019b8a32a5931b8bbd4349aa21abb4053217abf0992f4aac451d5fb7e26fd24e2fd52153131ce2a592c349cfe132bf12aab26689a358e08d8093346e3a709caa12d48d88dbd48fb96963d64ec9518b52968db241927f4c8c947a36c305eba4f22fcfa28d0f3323223e227ea5e12aab39637135d8d52648ead44368689b244751ba191d40666404c924626e76fbfca6848b2ca33867227ce522c5ba4472a4e184919ca8e223953907f26ea380a6480b844f9fa27d3786837a8e02d511a10f376ac75421fe8d27c9288d8888d51c756a11a6a8d586a44e50992353701132405aa2a48b1aa46a462223cdf2dcd58eccc2356e434a94cb0dce14d1910e0f4df48c341a52f4792f50dfe8d88dbd5aa2463a57c3c8de43cde1a50d3946a8c6a92a434d54c8afc354621c65a228d9f552c364811b398e89cc3592a33f421c64a3d5211ec94884bd3647c34d146c4411d8087f86a1d421930d23e8bc052a13e4ed930d1399da87014688fcfc86a2f3949d2254b55a6f7)))))
(br 61
(br 159
(br 125
(k 9 16 0x12940c288c727642a1a070522e234d545e0237e3211a2ec0481a7e224164eb923282946232c90818cb96063f5111fa82a229d20a88b55eec3096b7e2237e0a4051707eb7e0311a28df20a326233d11105188b25016fa6d3a2028b0c94e60a3253988a02df6a8e52229c8d51aa26d194e51b3580b7d73131922e57a4f49b09b465be37d7ab931c4964ed59a84cb7d031bf2b0c74ca7c26dbe13adf6ab262224e8198e4adaaf71136a91349c64a6d3adf829270a2264e2e513d4f89b6496395b7e53091d21368cba51163911394b55184dc0505082c86c3092aa5553616a548da4eb267a16a274833e8d33d4b65711064ad54620ec689c65beff1094c919232df4e52b8285cc4c639ff2b8883294546c446fc1602cd1326aa528292111382a067214663ba494bf47bb5435632465139a871284819490344e0adf418b1a0c82a53034f9173fc8bb1c23f0394a044e917949fe997292907f142a38fb54ff64bd4203134247ac853a22e811299ea2e9d3fd9620264901326268b272428cd30d3af713a4062f038888b8c988a74809cab9202729928c859404c988bfd4620489a747fcac9f0b5948a37f89ac249ac453ac908d5c913465fe4b52b1371f26a4d537134ec05bee1)
(br 115
(k 7 10 0x37d3a3ddab3346c405ee4944ec06069b176266bb37e0253c37e3aa7c6453e3b0181ae41729f8c9ee46dfa4660acd0bb82864a72a7c66061fc4463e9d7bb0c889de0a1ca6069f27abb2871d7485d9d229b2b6fc749594f256df2ee671180837cf7b19872b13e649ef43085236222869f94c0e32ff)
(br 130
(k 8 16 0x50b251d6a896b251d7fc4c5d94d4f4cd8c8bb336020bb1929d88c4dbee104393a838482750f1d20241ae44688d9cb0e2e13b0930cb9819274751923a80d3c4f85b80907437f88b19c459370120cbb1013c96a1528f204d113a9b41b7e26e90a330c5dccdaa4ad33266e937dfe28cbb324958202cd2eca649bfee6470a613e80b7ee69596c2534f668b72844a69ecd8ca0c548be20d0e93986bf8d87fba4df1738d9394199237e3b4f0838d8836f840a7dd31f8182a70196dd45dba46f88b2ec80b7eaed50812a4df8e9519e85d9ac6c202509029ac6c40942d56fce626f508cb248c8ff80d0ebe1014e9aa13e64c65017fd0c27592c323e4e63a92c0e962321428710e6fbd4c38fd4c276126689ac65ff431ff2b13a7fc0d06f7)
(k 9 17 0x43c74e110e4c9c3090e184a3af745c808d57e8df4e4e1355eb13202355177a870b7e26ff0e1728e18084d51d6fc4c8ec0ce12066a8b9206815bc5dea1875323c33622c77b880d348734480b85fe1fef51fe5d9ee72cd5290fd7a9ef1d0df27dead51ea0a9ce63aa6adcdf8188f7b8819fca337dfee15085c93626dd30322e44dbefd20689a3a1030394863ba4fd146d58bbd48e9aa4094214121d4d46902df3f4548493090250b55ea2345d27dd2ff0cd9a8a9284818e8c321c7d3341f51d7f88766aa622f741c6444488b863217311748464e18e840c66530323a37dc313172949c246e3b177a91d3851108cc45c2817b81771170c4c909ca2ece54f622e922e1bf217091b9492f46c37d034d8ebd41a622222613451a27d1d1964a5bef54083353e205771120644d7633656df70c65feb5136386320a96a90926d3b137e89ac6cd57a843c4c6f8952f5764588b37d0f090bb8884ec4dbe80b8480a1246cd589bd5de04eb0ca5b863f1109ec463e95c24274d58484ec45c30111f1911e475aaf57b89b1fa26e22e505dcf622e12367e8a90d2bb8891170bbc44c70c465a5363b0115207d41d34877b844dbeb528dc3191aa285fa2043eaa69a89846952cb35450bf6322a24323a9ea534b8dbd5fec90bd474878d8ef2370944c63b860245c439871b11110adf6ac4dfa24e404be20d0e61c6c46e025dc5c4051d6f88ea1c998d8811fc8ba2c43932bb6ac4deabf))))
(br 127
(br 102
(k 6 9 0x1be7bb9d053bc46e0af51c21ef2b0a73382c044ad0190837e5a99cae22fb0d14291b2367bcac3c87950c9e0a32d110a395b7c73c6c146828892b68842cae02f746895a34a11e5c319)
(br 80
(k 7 10 0x1867ebd4e11ce319e605f7a9c2f3938f3324e5819fc5c8fb4648cae5e67286aa148d175ea49d1970a8c3c8b9385ca1741746d7ab0c3d60a23632b98daec4052b24e1f6a5b86569d8686d172709e6322528c88395bd636df)
(br 47
(k 8 11 0x548995d9544c92a790e55185d3cbec819be47d1b2028dd0d033f88fa6576e703950a54ccd8e3d50143576bf11f268fa46c8daec86a330320679947274a9193d42ec7d52c910a388791f4958287d222956491f10379c65c232c5dc44df0df7a86f9747d8cbcd02b511979903192464fb79b7c37de6675a94b46c93d0c8d87aa32fb93bcc8c88cbccc9a59cf033f8c93a43961a8087b9863e9b1018fbd449d0352e3f19101998e1968e13264e72bed463d48d91b3de67012227a91b34632465117dbcc739217db950a8d)
(k 9 16 0x39d05326972b23e39c6fc648088d8cd2e56f725e47c94c64fb0308d518c73dd52234749f4e15d80fb0188cadbf2d1055c8e53cc339f48cae496a0a1e6b91f633714083f8a230c748c976519f482a32b9a088cbdc9d10a2a879bdce530a6cb98881eac92fcab0d1e7192565f92d8cc45c3270f78f91f0c242c46660aa30c464e23482885236233323282879a3623275c896c0493a6637ca92ee5b113e9110f37b8bb3ce663ce071f05fc7e223961a04b2ca34958cc9dc37d152132e7325273f8e723e8c9eac9818c924efb5190d3a499a36f54644050d4cb9d763d44cc04a59118fa027ab2446c65ee43519344a587bc7d1d9691d99c043253a46c847b86fd2e5621ac91ef19938c93ee67114d896ca51d2e3194843ddce64841c6cf78c864b7e5b010c94663632493a37193ecce4e88cc6d274cd6a28c95b7e5a40496a7b197bc44fa1bf0111b80b5449e3246c8cc9c7dccd2d46c457204eb7d9211a64a8c4eb7df70d0869ca8d2759296899b7df7111023e90a4bd2d0972746c65c24923a8685c9445d9c62210d6fbd502708f5202868fa445c2c72a61f666bb5f9270e19eaec23628e667baa4bb176e188c7c40a36206812a63ef52367b9331c32b5d84e9f5bf016482a656c32228091d4ac95c3499c050af7080a1b2b6190122280c7e66bb080ae53395b7d037391746c409d3274049383caed1d99c3499a368185f8f2e993d0c3a53a30cfe519e626cf2204591027d5487aaa72d49d1b3cc4a8a619c79adccd763247d26ce181c7e0a31c63ccc242c93ce0a86c9c2662045996cae2216a3ccce1adf7d854c445107d214a2d51524ab2405995b7cbb8087968843576b928a347b9be475860b57b9b437d6a5d99cfa2d43eaa4857a893bccdf5ca063351))))
(br 147
(k 8 15 0x47d254ac4eb24bf18e5c8b52fc549768340c648f8b99291b275920969fcbb1eeb520d02e111ab98cbcc8b91111d468f230d03191ea46586c97b8e11c2c977c3426d0250477c457e2327abdcf33bd923bcc33348b9e68dbd542fd1ea445293843853ea7a3e6f111205364459a3cdc2838cc0c2e44ec0dd212651c6c63a37037a8791c220dea8115251b5486864b0c33a6c5bb863e9d7b8d5028c7d3a205aa9b0a96a98e37c671fc7940bd41e63eb979c14908e517e5099afd1726a90294bd62e1fc3ccfed50aa968f2c70fe4f84f9f4b93863e6fa760a0c2c7142d506d184a120a5e9e5e6b928a6188340cb1bcdea1bef35ca04102f394879b7d72e18c8df25e611be8125e3f97ec308d3888197d0239542f51aa28c836fae4107631e43ba569d6fb861afb)
(k 9 15 0x274d543482873cce0237d3379899d3c99aa73d465ef1f0fd406963cd76415014366652def1717e37cbf808e71523c90a3fafddf1b13312b8ca0adf798df09d8299272c7ce78186abcd0316a73cbc868e721b19b18d579cac4356b337ba6c29e53d071b11b8f88cc7dbeb5798ef11a3c837d074f8dc64234d55d9bee78085da36f3176e7828bd4ccc71368892b8691f8cb7df6b92027e91f8191f23f037d92b41446d2f3fc0c415721cb1f40c97c6e1abb738a1a367f10586a32414e7809934f10111a4cc35ce515f623b011330d465932f0e71324693b5907f4693b45808e772888924868d52760b590ee8cd159221464a04d51929d8ec7deec30466370540dce4ac4ec040f28d478a7a228d63c65ee7790512b6fc45f6cd23e256df17620dbf1f80829f2b47e5b01435de2231f1364665e28a8325af38f89d4145a9724ec444ad0a4acf24ad3b0d99b7df610d7dcbc8c9ca13ac31be9b7dc7e060df4e86fa75f637e3b011f613ac90c34ebee3f1118e958c740c20d3adf8fc14a2a569788d22c799067947897a34799e58f197bb8453c6fc0e3a29f1921afb25aef0818ca1af79586fcb54b40c54def190afa96c97ba063dcdf7dc365e10132483a7bdc08379c6499a3a9ca027993941c169edf20a53d2f80afc5f90121d92ef8d879b7cf706ab25ee8d811e8d96b7d330a964c6de7010f764830d02f78cc3408d6abcdbe354df7b8799867f466365048698e6ad441b5525d88d6f94e67051023e90d20a64d3cbe2ec43532c961868c3446b1c7da0a648f2814dc0e3e4645dcb4619193eec6f725a1867f82c6c31cbb5f88e9775b82ccc4a5f68c8bb82c0e2ef5))))
(br 130
(k 9 14 0x8749446b3433602ff1434cc3fe328f349194f92561bf44693e61adc698a0b4d2220cc9246127f84da7c9132586136c324e9289195c25f6485255b49180b54465aa2349108d8d93ac35bb9c1776d0bb31d1acd4f6c21fc9bc0ca7c669a9c8c3237131064f9374669a2368d24e819cc0d6e20d0109f30a2c93a72c72668ba265858634aec9ca4e9d0f78f85393889d056196a5224f139ca4445d1ba8a428caa5aaf50837b9f613a6abdc27d2240d3a639aafb84847bdc46e328fb9c4658efb6693304fc8519232d549906fb1764f6728094d8cc6c94848a3440a7e33037a91148427cbb90bd48d8cd90c0456c7e9012edcd262449f32501a18e723440a7e07197f88cb548d09bd04d57ea44bb13d88a32c919a355221228d2046aa1df628441a05eb392329aa5a3ee730189b7c2049d818a9a0c0b73946837a049d4fc0c14d3ed3488870c7469aa91236276069f8488323e93b4d1b1071715340883272914688f24e9d232814fc0dea0dea0a04438bb40922570bb4797a282791bc83409a448a023d5761be72d5033bd6728092d1198bce5228d89881d3c831be8dc0411f1343902bb11b4a43e92217d0319819069f7f9390ff54a7c8f91baaa729107fcf4d148aed86e9)
(br 136
(k 9 13 0x5e9ab132aa4fbfc122837f89189b24898d31228d8091312319818c910b017fb9431d22418b1a44837f88d1729f13e3951aff5a846c0da6e9046ae57620cff5a83e9231309ea45bf090fe5dbfd9269bbc8f9de24a96ae4cd8088d1a48499a5ca7ce55a90123ec349da62124267b1f405920a696a444b51a831062ac818c640e6a8d20ec6cd0419a6914095611a832446fa7d73270c615648cd60611a8515281a3c24a06df0919ab3506ff8cbdc419be25a9120dee8192516e92bdcfd618b1c648ca4af73f59a09127d0b1910320e32f723280864c64e940686959fc3a67a21632bb04fcf5d24d52d80896d8ccd24c20e6b038cb7dfee70c63dd06215a6818355369e8d50fdaa99676f76189126c488ab9ebbe2618e611ee8540e1213e27d1a4b506c77f84ad0a659a48c8cb9ea359a18c2366b030959a5062533581c244653d46b34244c93185116c914052625a6946506ff10219b3b46896a36022352210e9b2826ac650646424cfa4890f3d64c4dbefb)
(k 9 15 0x226fb40cff2067fb95010fb8b850cdcd33ee0689834d22418fb2fe309f7034fd3632f51ea3ecf58b8a793e73a444f9ca7dbd448bfe32fd0df808ff749097291944c1074d8cbfc4059674c5dea0df40dff190836f98e11b41c65fe2460626e8cc6c46cc73190f398988c9cacb03897cc37297148ba62ef51ea7785fbd4ef8d8ef11b31d7f131ef190ff42bedbe20c46cff31e82610f57d97e7129e9174c2434d035c8ab3d4ff6585c8a6a0dff191369d90e4ed731f1fe288ff3190f136fc066a8d2067d9fe1371923231dcafb232ff74892ba4929ee20dbf2b1f6e5848e50ff1eeb955a3c818ff738c75fba60244c8cbfc3ed195050b091ce7db0dfabd1de7f94d7a84f58709206e511b8b8a6c65fef56588cbfc4f4e21233db0c25be30c0d30977848943297ac6c61a02504c37ac5c102489172f9c93949cdfa0c4c3fc94a9af5548ff2c684a26938df9d9fe6722620dfe8f48c65fac92327f8c306720e5b190838cbfc0a28d1928127291a092f8ca43137a8325eb1708124683130837ac65fa106e90915f89164bd412f48bd592f709f22c833092b253613892d24f351bf2948bee121ce69cd4535a7171177d91f73a3239cef24af769cec37df63ec9ab25ef091334ee3e8d88d8bbd49c8c92fca0c5dea3a44693b24c877db7e6b132421734d8cbfe02d5)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [98, 83] [86] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
