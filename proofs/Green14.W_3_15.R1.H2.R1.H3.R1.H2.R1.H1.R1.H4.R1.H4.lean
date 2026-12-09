import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H4.R1.H4`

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

def rootR113 : Nat := 0x21000000000000000000000000000
def rootB113 : Nat := 0x200000000000000000000000009e412480000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 108 ∨ x.val = 113 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 < x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([106, 94, 100, 97, 115, 91] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 121
(br 85
(br 102
(br 123
(br 89
(br 139
(k 6 8 0x8f1e32708791f2588a02a91e2296121e2a0a3c9f88b14495e21c6121c4938f15069f258888749e027f)
(br 132
(k 6 10 0xc50ff4f35c3f8c526d3f2312e18aa4a4a38d3cfe494a0a550147c9c48d314951d103497e98a44421c859ba4ac526ea122292a54478a1439c66b0f)
(k 7 12 0x7e92b62a460e2c52e63f0529ea0c4426d274092795881294f116394a828ebf47ea3a58d24254a578cd61e11f2713ea08a615253a5c3e2204fa0572fd14943aa44eb14438716b8b9a7a2e0b2509ac951d7889b136479c60212c91c04b913e24a8147b160ab5)))
(br 139
(k 7 9 0x2544a8b53c51e1d23c51eb59a9c440901569fc509014a87fa7c88a3a3c511a2a5d728d22280aa44094a11340d04a58e94126b2308d9acc498a96124b443c8d36cc41ec7f23e5aa508d3f93f23888a51259189552c45e2c5)
(k 7 11 0xfd4049484c9d28d246c53f683092022361209bc8e3b091fe91c158a204314b98ebfc5c95f237e8a1254569d2b5282879254c41451a4dcc3238492347d251ee0a88b166a9f081a0a1e18b411325053592c3dfa808e92832512d52a62c58888fae42963e95b14286470114a38a562e4c59fc960aa9)))
(br 107
(br 87
(k 7 11 0x5050b07191c242954226afb2d5031512d52a2a91c44459113b884cc484cfc84c8c2058a5c92a1065d50c566a9f08acbd1e11d5ca5f059f91320b3f9a8998589b4f91544444e6a48e227126c3ee2b0b4ac847a9417ea0224a652552d3ed2388891ccc4ae232511690a7f412564cc7ec9e6a4d5419fbee2aa9)
(br 81
(k 7 12 0x1059fa2c495024aad44b9094167ed11090719ac552a2020f73f84ad5a28d08084093538cfe128aad52a109444e297295a327082a053e475110819fc15a2fd22252845a7f411062e502b58aaa48a9099f90944445e22a5223154a9172133144446c553e14b155489923422695c167e7b04ad1f2d88834cb53f82a95a2c5)
(br 75
(br 159
(k 7 11 0x9516221282d3572d11090cf0568a6c24725588494d15a91b099a84d492c8c40ad5a3090b568bfe3a1095ca4ab308d5c9473fca1c8d6224a815ab460a7113e0ff4685340c7446c15a21d45d13e4ae3a8159bf4253253ec80ad45cd062aa9)
(k 7 10 0x21289a3c1730985a7c5aa12a0a421fb1d485a248468bf46889ab44e27ec2656ff2be4453e0712a48d459a3118f8256232b4844063a8893526a5ac74e27eb4488a2aa97fccc475a22a42d612d1478a910b4464a5aacc88b463f27))
(k 7 11 0x11118a6d0f14b51d23622a51fa295525066a1c56a040c4683172227dcd58b151093fe3a25eb31feb9829094551d07b92c166a254476028284f27c5f8483dd34e91c62ab9468a09f7155488aa528d1a31d1a3051418a852cae3a4763eb37e8fd1417dc543465245e6a8ec249a915409131b4a568c158b3f))))
(br 87
(br 84
(br 147
(k 5 8 0x3ba5715162454538894b2513126a9fc2dfa80846cd458e7f418abec889114a887cc51548dea99)
(k 7 11 0x89bd47dbf47da47110c59f94a3d438ae52f0526a17321829051728d27e22172a2a63334fe83150a5454ee0ef1511e97458e94c891c1482c8495c44909230ef33a49419fc55f6ff02e66a871f6928e94c9de2a033d9df71513331262929157dc8433899132fd18a92c14ef3f368929dd4a0f547a645051129bed2f0f))
(br 144
(k 7 11 0x2c412f0538ae44d62aa104fcdaa111ab99a838ae52eff11a2c4994d881111368774ba3572133152ae6d50a7c93a0259d432ce27efb2fc9e4607da831fabcd421c1b5327787d0d0b282929f611e3ba343791e3ba853220447a656b278a90b1d44d92716b1f85a048494d7d8b53ee1e16a818f87d8e274cd5fe1fefb88a352e95)
(k 7 10 0x3f5151fa9988d8ac44294ee3f48d4bbfc205114b9354462a1e27752c9c82a2225dfe2851108d5c92a415431522aff099933153b829a552f0f2463d428533318788b18a415155c9d2b51424548a99d2a998fd5e6a9f)))
(br 127
(br 75
(br 104
(k 7 11 0x8d4745288d15b278ec043891a54a4e254b99ac445284a91e8d1c56a1d4a511e5693d27f4338ad63a2344688d474e2b59ac244051e21287a665367e8d5c8a891da1ccd352132b04d51a58c85f61731da1cfce30525643c415724aa6f230779bc76aa1dc829c4888658e91d82ae6864ad1e4e49f48c99c163efd)
(k 7 11 0x5abd5011627ea2c80aa49a9fa3f53ead16a11c5f1ea9a94c4fcbeb54682d63b353f44d6423a47d9d3219fa35164243ca7e3b915424d68d4f89aa0a4167efb2d43ba2d52b92227e95250521405112423d54953541405118baec8088aa4284d350238ad51a95))
(br 79
(k 7 10 0x4cc99a5b171faa1c3c949093447f3b84266b37908a31faa1a03378e93d26f4326ec53a4a0c062f3f0ad0677eae5161352a4fd5c99e1e414b9143350815c9424dda2fd0d143a2ec55dc8c9085d8c528462c467b579a84a9422ec8b5ca3422d72a907f0dabb50a2217250aeca3a0b162f15)
(br 67
(k 7 10 0x8abec8aa2c2357622afb549330b9469525dc8c5c9531545c8428c8b5c9763a4811724aa342a5eab1918b9254a0aa41c52a2ec88a2d728d8a94a213232222a4444ce2ea06831562c5c20a8b9990f5293d0952127146aec848a17ea2e46d1)
(k 7 11 0x1210f62a4d1529dc2133f908a54555216b1d2021fe12a568c9c90846aed278a92708d80cfc4f58a32dea12a46aec40b16922360315a085dd253f08d9e881061a0a3693152965a18a16e6614b09a1cf411b418abd61f17))))
(br 135
(br 79
(br 75
(k 5 7 0x15a2352a45d095c8b92b49568a1c569724d53f12b090ead17e84462e445a23451184ae51a5f)
(br 51
(k 7 10 0xa123ca93145c98a8b8952e444566c5849230ea62acda2870f559848acda24a8b9345fa1a2849434d67eb946846cd5110d14e8bdd3e7e816297cb693127f674de6a2347aa646f11a5cc8c264d1abc46f69b092aa5720814462f1562892bf4c5598495377e98ab36888d2646f2ae2cda22ce6f114d862a34468d17e91762a048bc444c9a2102c52e56a3162e2cd319bcd4bf63)
(k 5 7 0x23eb368a1c9f9351a31159cdc5084d44537598ef1704aa348ab162e314be2e484b143db450ebb)))
(br 104
(k 7 11 0x52c944694b1d25292846cc52716b639a9252d46597292cd4a58ebc4529374c4a58ea5a2cc3acc66a14a9b1972792c44204a54a56a254b52965a136b12964a49c4094a91d0e3a2d42b4ea9b196918811d56a7124688a366b0908d33a5a4fd2d54832ec71f4949fc4e6a067a3a6c87a1c143388ea475910291a3a9b44e7e32c59c8e12fd)
(k 7 13 0x749ea8f2127d90b235d2b90939a6224d49b42d024249fad51a3a449e2271282534e9909e288a362e951325aa2e24e254e9a9a2eb596846a0ab99f93aa90795692a5c887153771021762327071b19362064e6f9293513a7f2a50b49c0de9a9c63a1a6225888aa6a712a4bb638b87aded5358c1fca9b1c447e9497aac5f61c4950e2b10d28e8fd1c56323849051d27508e9c4be0e30993a056ab3)))
(k 7 9 0x42c7493726b3184d8c808c52fa2c17c4dd312fc458a0ba88ae4a94bccc4790b4a858c2d5a4d4812a57226309051a0c5498a2b1162a8c50850c552310291c045c8874ac451a48c96a2ab18b92551543c458abb))))))
(br 98
(br 107
(br 87
(br 124
(k 7 10 0x1091134451d2da166122c84a2a7ea4a5062624a8182884a2a4f6234f0de27503394a99c93915445f61e2fd2228d4588d30a8c8a89d9288d2269d2561213b257888ad3c9592b9fc244ec960a564a34bc9f93f8ac15f671)
(k 7 13 0x444849fa52d39504f1828fd5362289252204f14bd0b8294d46845a36231520a2862a1dc6f16de20ee8d42e22a50a6224de23a88a251627f0927e56647052631111a4a81848128489b6c14952e87711a7151c566a9f0f744d0225f1542d135292b44c45bde22a9))
(br 123
(k 7 11 0x247052830923a11291c7612146ff08b4089d44d65238284b4d24fd23acc149889d216470923e99c466a9f0a57e92d88aa42ba6f3c5169293511f4fd3b250defda092b48c458aea2d413081c67e8b78c7c388c278c960a47c9f047cf5e23c64a4ca14265417eaa4a0a263c6662721950a6f2d69f9ba2e2213a4793f3524a9595f89941939bc27e6f1109d4fc8e12f9)
(br 81
(br 124
(k 6 10 0x1a284c9c3387145893a671d455124748ba76732f0d19388b4d4a52829bc46671f22a15b598488f0a0b464e8a97d263454b3f08b8a937848a0c7c8e91a849417ecde229f)
(k 7 11 0x23623152133f0f182a12224a5888a114af14462a29b1114a3c484d051146c562e9508ac1509ac88ac262e08d96a83157f88925517889111e288d3484cc44c6133f08d214a21a49fa34c222d0938c566a9f0f188888a965a2953f7eaa44c9114691106182cfcf624e4de3b0913f8ec149ba829692dab92d93c451223a46a4e23e5b1109e4fcc278c154ad1))
(k 7 11 0x84a233109588a942566a5062e97c54aca1227aacbc62a8895945ca7c54f21fa46c5446c452af925e9e9f20a57c9e4234a57ca562a3e54b1f35922a8ba5612504a0c24474be4d481a08a578be62609aa7cf938889295a24f226294fd8f8a58e9844f8813385f27ce227cba89bc4ac94a19c8f11a717c81a69a810fb4091a710e25d4fc560b3f))))
(br 87
(br 123
(k 7 10 0x4bd332672547d312132306d0d29d92916a91e27e88d24aa58ca3a5051d29612282a93c48ea132315278a960b2b2322344094249662891424688d5ab063a2471d49c5493a4693365cc51309ac751291c9622e509e959272831f26693c96223f478c9460a3a92ad43c4e28b8991311da5cac13a469c6ba28a71b7c8c23c7728c9e12f9)
(br 147
(br 124
(k 6 10 0x23ca329a97ab23ed2578840d252522a84a2295a099c44d3d389de78909254a9c9488a12efa0a1c2228d276122249d928c15a84ec94c13f4f248c22261478a160d04234e2fb438449dd4651)
(k 7 11 0x2127ea251522b111e288a948884ea2695c464a4a4a57daa48a843aa495095a0a3a618881828d20683155a86091b352626094a46ca42565a46c449ec747e887234958888760d0612ef11508f2556b294088ad34c1468c10a18a92544982878e88d46430b2cef14d5651544c95132462128d8aa5622e5))
(br 119
(k 6 9 0x3f444d1b0904a9d51711216879154745d44682928abcb44b6174b2970f849dc969fa16791d2e2a2a45de9622271a7c561e3f5152828ac3e4a125a5c3e1287)
(br 127
(k 6 9 0x14a46511426967708719c4fdf71522a8896a48d1584d5e6a9f2224ac454bb4982852a47054549fcb5f6a908d60a2a27c7dd9d0e24709257110c31d1024a91a234952ec54eee5)
(k 7 11 0x4548ad144466641511ab91127e28a88ccd0f150f58293145623579aa7c454ce2548894ae9414ee20a88ccc368bb1543aa420b1d9988abd47d96a67ab8aba4afd08babac71520a4762b3343be4438ce2625d19e8223a878a8674c4f5426ae414989ea82a2735548952344a9d48a99c8e9114a92908d98c4444c75d277222608c2222895485d8aa1dcb0f)))))
(br 123
(br 67
(br 124
(k 6 9 0x6129e2a5398f830917378e94115337d3ca5c964f1123b17092d062e52d171324a22e268b89ba7e4623e4f09)
(br 139
(k 7 9 0x44c8c8e9304989833584a342a63211b358492578a9498892a94c14c61e10b312845994a81027a35ca40b0632224b3102c1a0c744c4da254819e8a9969094c491c4cc14e92d3c55a5289d21478a2c56e6aa2a629e9851b11)
(k 6 10 0x10920484c14548de4c5131118ea7c939118eace4a4751345933263370c32308512d34ab4a587a4eb384cd48c898a741ecb3429826109d44941609bc8b8e8c12a44de3aa09bc4f91d49ef72522e22e5)))
(br 82
(k 7 10 0xc2950613c69e89a2c2632f1ecf93091345aa44d64a186124451326493a269fa5725549092264464a24ea13044ddfa9e986135912589aa5f244489a4af924b0f2232d16649d1340953191f2938f949e4a4954589bc62e7f)
(k 7 12 0x20a265faa908523e3a08f8bcc622e5106518b514126f099a9fe964251926b11429054451954a7c13df258c5ad35524c4309e28890325598b52647ea0b3f2224156a84acc9293218269204998e92526622e52221fb418989fc8c91c9e12f93f905247190a999c444ca3221f254ce233124a58c30d75325a8992d50b1d03e6233709f2342c253e9b1362a5feb9)))
(br 119
(br 67
(br 135
(k 7 10 0x11147488aa4424da45e2a851ea84b04a0888ab49d2346095aa59e8fd444f51278885291a5194c26967f1ea8ea6201da366285369094451d59894c25116082e984a95291d2ef4b11a5293d8e846ae51d88d3e2a8b)
(k 7 10 0x4451522a25337848f526f0996c2c7c91a96c4c3e48e9f230c464a1ea88cb4234ba56d062e2b22b446b0697113e5a2294f94f42367a346b265cb44f51b411f21751a1754b4b848f91f31122a88c5c7ea2a2a6227cd04294f9a585691b411832d2cc240caa584860d0622425417cb454727))
(br 82
(k 7 11 0x68a2ea30a38484eaa47ca23251299ea2659c2423a46cb51388846cb5132528ecf612d19389e8f5446261acad3057609d23612d151cb42ecd70f8b9fc5de7a13268cf4929a23fe134b9391527b0f4592521f1721e93c25762c67fc244962247613272ae445092230b45ec64464e23b097fcb54677)
(br 92
(k 5 7 0xf74143e2ebb28c2361211b095d88ec248ed05462351677)
(k 7 11 0x98c252f23a133418a94184cf44b62a4448f2a64e23a27a998ad051709d9392da5c24eea31124f9274788d44c8ebb2128b8ff3b8776084f68296c5ca0983135d82ec8f8b84c944c13bcf513878bb28c2831742546770609cb414c87fd04f95a891cf4a0c4e2e26260cd6127f93811b41474f33d44c4242063a305f2b514b3c91d3e47ed0502993fc9c4493749d32bb1324266e4552d8b871132c193a8cbef5))))
(br 127
(br 79
(k 7 10 0x4153105ca056a22e8742c541533f344ee8b8774dd361c444cdd0e7f23a8c87acce2e26a72ccc99c5e2226f1d9f93f15333222446134b988426ae72a7e772124cdca8708d4465a58d33a0c5e2aa32228c85cad62a1ac8d214969094b60a8919e6e2329527ab98b844c247da12e5111999ca1c51196889848389162b1712a468849cb1d262fd44b450ebb)
(br 67
(k 7 13 0x4465a4ebec3045dc8c5dc5424f418abeece18341424a33bb9424e4d51114a44c753a0e54693b353f4a5c75824f26a829faa98788d1fb675db449e811a6d48d0a204d13fcf4a08612151a1fcc12163ae9878a95186898252a236511522b114ad048886172911425a28d10268c757717)
(k 6 9 0x84cfc264e53461e519dc2d55217c957283f97669295a32711540854a8c8992abb4642a54644c955dcb4214bb9ec3cd21d27f28d4b17)))
(k 7 10 0xe94149bcd49a97c23459a2a54a048b33ae49b842c44ce9b10223b2308b8ea0452e1311728918612ee23091164e8895dc75a229e42c2445a6222e3a7ad9c2156610a28628c24bb4b98cde6a87050c548aa061e23a88a7b0f10a8aa8c46aee1209ec8df2870e2a31d24f4e92f9234d49aa050f0f0715188911a7143aedea204a9088c551a05f8aa35d28b23a88a8ca791d0ba8d2051143aed7317))))))
(br 93
(br 119
(br 82
(k 7 11 0x11c1aca99390f2632d8ba2425b138ba84af0ff2991f2f8b222e59518969662621f170f61ad1a8ec249a8818ead57211349cf76525a5d4aa5c97a1e286260f28c94d444f996a264a1424aa272d43c47632254a196c9e2e12b0f0895192b2711250c4e127725a87859284f59392d43c1b47e3bc9d2a05d80c7496c5519978455252cd54a14c4569829883db045d50cb626a7)
(br 122
(k 7 12 0x2824b69e26b090d28c856a3a69a0c847ccb6c7171f20f24a96309a389e8ad236962852b099ac9c484ba2be6a4f457c842862a95183354c8b92b62be87218e8478ef471594b98298975630f2828e9f215a4852b410ad2863b2daca8e52c5c9335b28450be422532c19ac4ca5a5a2c446a5b414b89925ab58f846c644bc766e0998a915a5d04a09628ead64e4dd1549cb1cb62eff)
(br 114
(k 6 8 0x4b91747ab44788f239374bb44508a1111424ee9593abc8ba2a849fa27a369fa8194825e2e25e4f095892f49d4110a7e8977fcde3ab9)
(k 7 11 0x22453a129111620612b9097688a7488a1142b1578b122626a7793c2444d273b9354bb44a75ca343e6121a2977f88b24f095c84bc7c25e124cc9d5e9514e4dd1f4b8fd0a28ba031523b2d4792744c4256288888c9df32527e3452e7cc74ac9278888d475417fc55221ec8b24e8f94347e3a2362a975cab41214bab4a78a853835cd52e8d0814bc7572b5))))
(br 127
(br 114
(k 7 12 0x47cfd170a53a54e68852cb474a631d4488ba954229c84a233713734c5d27569fc58853a95424444b9a4a4a1d5a0ad2566e89a5c899097da1da222ec10694b90ead284568ad43b443450ea79884794e50c75130569a64258943177aa3498888b453122af546898a228928443a565aa904dd5a44cc622143378e8a11433d26e2c573319184c6ae47531a5a2e26fd)
(br 104
(k 7 12 0x9713f45cb94b82aa350f3508f9fc9c8f91eb51522a56a06791a9c2e94d3d884d35128713e21cb94588f9fa5d1b0514e29ece488970ce9f5c86b1355c9947126644d0913f1d41692b3a248f4388759c48d0e8b5688fa334d48d2afd)
(br 139
(k 7 12 0x8152c744f57208d5c9433d5288715743a428d568ad21d272a4445418fa0257e7a8d4ac542b4a59a8b18c89722a4bae4a121e99a2690a9d1a2d4485728d4f8589c45389aa8321404b92952e1c5012c50e8d4a94d0952250e47a344694a58cb552f5)
(k 7 13 0xe28729c7e99d1ab912a1c4454ce8d5cad48c834a9cb95a8875684747ca108a9651f11d0e4bae45c8b534a9d1a2e42e51af50749a54e1c41c4ce8d5cad53e034a3d1f4b94e47d0e4fe4e8d4ac844dd3e095829eafb0808e3154aa2d0e2e443a54b525a2651af5908254b933c167ea9))))
(br 87
(k 7 11 0xa11f645ae4f91135091f5cc14415520b94f9530f47e42247277cbd4234ee7ca944c88d0ee43aa60a285211521c51af97a88727cf97e8a9091a35eb218789087d9ddf2f50ee48d417cbf64e9507758892a1c4cc4d1244d425c88f21c3088d84909465217d9dd2ae5)
(br 83
(k 7 10 0x10e46ae42355a08b8aa0a8d5c843a35eb212268292a11143a26fd26291c755a475052356ad123a2564e476261ca46872c9df28eab50e22c4551ab5395722647da5a93be449c4b10e939767a1a48791e5ca1e4289a35ea1bc87a3a97c6421e1e8d1f28e8989f6879e93128493bee5e112e5096a1899fd4b17)
(k 7 10 0x11aad2129515a4688d4abd45692a46ae4569094a89593c5c2e42872384a55fa2221c6471d3f55a2356ad103f52a87848fd09ac2484c150e8d2d57221c0e2b943cd5ea1a24aa1c465cab90ba2c489284952e69e2e45ccd45d43bd62e9f)))))
(br 96
(br 87
(k 7 10 0x8b0a14c844a5caac9e12ef1ea7788749c7ebdc44cee43bbd42a5046ae52e7c841c9c2e5029777ad4748f53a53625a7e9313a51b350752366311232466861ef33989d31d448751192e9193a493bee527e8b58ea057226449d137c8f78e9d4749ee43a94459153ba3542e5)
(br 119
(br 75
(br 122
(k 6 10 0x7e89d2fa82992422fa2693941409417f91349c9e89b98c3e46b1113a58814d44e94352d5b2393be49a8a6c9cf64c484cd44dcb61626a48e7b2724e8bcb5f2a5)
(k 7 11 0x26c44da2a508d5c92d14d4f4b301035d251ab95287fa26b923ea527a44c5190f097c90925af91277cd254a59212b356c54449095c90926b270899ac4c4d626ff68844c24d14e847d139a8871d622d12cd5a2b420612b952bf44d846cc5120b1a1bfd1356888a94909fa88c9c3f66a9494b88c4c52e2290bfda24f4fd2327ea9572e5))
(br 81
(k 6 8 0x3d42b54a14aa0c55eb170f9265ea52c9c5c93a529dc4555a50a824de1244ce5688569eb1715a98943091115691146b464e87)
(br 135
(k 7 10 0x2854a49d1356c5410ea5234b19893d4864e10e5388746cd52989b94529412950e2e4872962a10f4b8494108b4394f3589856d0421cea2b66a52c2421e222c6a9a96879ab464efd0874e94e22c2166a7f4c8a72168714f9aab28b9fd4a1168729d62f5)
(k 7 12 0x3e4809422956a292b356c540a13acd6123e5a2222d1468a742423622d1568ad212a152bf49089ac4dfa464ad1325291ad188b9452d414c9174244651797a7b4d5284d16a7927aa5247137cbd40ef137ea2a8b))))
(br 123
(k 7 13 0xe90b25a94221c80a2e7f56be421c7f8487ca024ba6d6ab314e848a50ef095089b0753f90ead59bf426e8d7f845d1b358989a95b137c88ba344693629ca0bfd0f45cfea1098a961e4c5feb913646ba63a11a29d1756cc6220a598ae4a4a85110a18e8a5a9e630f1421431d53c4dfa1225ca051127a7ea944894a4da344da5e2c6a525c46a1c9b8782854aa72d429543173fc7632e5)
(br 83
(k 7 11 0x970ad2d443b943e4f289bd48ca621b5421eb2f7da94ff270b53f5a22c7217285296a44dfad1077a5b952e46472bf43a63a589fb3345bfc8a88e9fdea1d31d1725687f52c54529273a502f58b8b524e9a840c74fe7ebd56616a139749fd4b1d26afd688344b92e963271621748b52bf423a812c52e9b262464d13a4f51d31d409320bb2f4c497ab498b44a123ae9529fdcb0f)
(br 127
(br 75
(k 7 12 0xf50e98eae47e88d2944697d5a3f42d51590a35728b11d7485ac748b9d28d4485a93c2f9313a51b1705f46a2d5a474fd5cb941ac23a1c4697cea2b51303d134ee26687a7e691451ae952937405135a82da6990a344c495a266b27ee946c75ca0eb1d08e4c4f24acd74b11a475ca9ac4dfad1)
(k 6 8 0xe246ab48a9155693310b0f287277ac5c45d67938554c30f22f27529277eb445c95a28e662b4a11428d49e2e3f4a12e51649da2e5))
(k 7 11 0x2b4f50b546ae4448a5568ad23474c75727ac5c7e83ac248b87584c755a2e56a2429a97c2d4be4dd24b97aacc5284dad42349b43a260a28d74a963a0870cb134688d56cd4757eb448988bab4d147468c4d2211ad10be45e4e89ab54a49cb144c59a2e7f7a8fd5c84694afb11ab51134751a1d31d52b4536e5))))))
(br 101
(br 87
(br 90
(k 6 9 0x894548f9021c48146a5c3dd1249e2a2168111f49e568d4bc844a92523b017bbe43a52e1f3137b94129a91c84338be418fe2134d47a064ee5099234b111e579388e9c4811f240a552eef)
(br 114
(k 7 10 0x8a952670a530a2a44d31548894542a952a5749dc4fe26829094a89694a2653a469ddd29712a4c84acac4bc3e12ef0ba8884a93b1192822a0498a74a11124652a50a96122249528533271422948c91954986664744ec44f9928a13a532f7)
(k 7 11 0xa91520b13a4eea97aa6454943918a1bfd1f8a90f1531f4b91f7c88aa3ce97a86f12e93c25fa951627e93e24e831d277549117789f11d4b8b14764eef8483bcbe972462a662749dd329d2167e91a23c83080cbc979864a4c9dd5221c285faf77c8929dc3ba549392784a1ddea5)))
(br 123
(k 7 10 0x12f192d45391f4d96a3fe0a44cff7ea545297296852bfe0a495faa9089a55fa24427a1c439334fd3697226849fd5a4248ec4d6a1139f92d8fa5c47602b552be43e498c45222630f2627c8f94767f134d87cc4d0f09798c44b5528fd27e1371d87a5d72e5)
(br 75
(br 119
(k 7 11 0x22ab905a95a9b90c75090b99087ac8ca1a3f631ca7ac84be15a5ac84954dc3c3f487b957229a9a85fa0c3dea1772fc3e134b1ea475ca1fae56883963a8127aa584859088a834b84852c24a5c45a2871ea8094184915396232114a8485c95e22955689d242e517252c044863a52c256b27)
(k 7 11 0x1ea3d50e9fa4f170ad728be3444c91ae5488a916ae523a56b453612a74c5c45d5ae511a8eb454a28284a6c8d11a9f27ea911d3d51a909d293c5c11ab52963a2229512744e6a8d7e8a52360ad11d245c8b9a27b42d4a4f4fd8293114a409d29b8eb95730f))
(k 6 10 0x68bfc0b269848794c9a223af523aff2828ec256aef1a22d62e08d5c9dc2d642488236824863ab57a9fdde1fe7e9ea2548d5c99d3e3f4f507b4d9ca688e93d62eb513626e422229acc5a2729fd4f0f))))
(br 104
(br 90
(br 107
(k 7 10 0x1d2a520a4163a46817d1b05789533f12b47e0a20a46cd67e11a49e131d11b054488d23a8f52a8c23448e5ab1035d2d133a51b35848204e33f1239388148e7f092122c6662c438c067eff8e80e246c25ff4b0ff8e87b4d848e9309246f10e31d46cfe0a97)
(br 127
(k 6 10 0x2a51d0ce53ccc5554d2963b2712790a3a2465499e0b0f16211746cd5d22c434a36422424851f17250cd2710d2e999a3445a5650e7e6d828ad23d130a72e69a50ca1cfce3050ef0e33f4dac63a97)
(k 7 10 0x93c252eef20a474ce20b1308d9a9622360b0927e1ee471d4bc3c40509938ba10951c9d1e43d2720a749de9b4b9272268288d74c3d4ea522e23a678782348b919670f538a5394425de29435a361f1d04dc748d87c152eb9)))
(br 92
(br 114
(k 6 9 0x1fb052a48e95223aef3f4ad2a61e8b0fd475dea314a8e90f23aff27eef3688ebfc82a3b0f7e877c8c90bfc908fd3be46792955a97)
(br 126
(k 7 9 0x1469f11651bbc29a818883dbfe0a19d6297093d362228c9782b5c1e52e14e8b25d62ad0675484fc3cef152ff11d4167ed74591312388a541950e4a90f49ca5bfcf24fc9fc8d0f89cd40938ecfdae4761e52488a133323b3f7fc152e8d)
(k 7 11 0x87a1c2361e971dea322e5194e22dae4450f4b83c50e538f16ba2c77a8c195625143ccd51a3bc8d52a5e3aad1fe4b9ae22ca309b8ea5d4a3fc78b5c459530f078cfdae1494ae87092428ecfc33a222bb4338ccdfe2273526a3fe86711ff1187a5d1b05)))
(k 6 12 0x49c2c53623a78a1c93892a6a7524ab18484d4e2872469b8ea5d5a2b4a91238ea441d49d162ad4ba6dca475270ba8285d8e9fd4b0f15a49d1f24e889117eab52ed7)))
(br 126
(k 6 11 0x14278cd52909722cf19f9ee4555f051f645c4441495c452a2bc8b11629682c248b9aa5d1a9f10a3ed1a3dc32a2d4aa920a12597bdd024152a11653bdd4ab3)
(k 7 11 0x13f0da45d3f46a2ca309f9ee8d459671d12e8a91528d3e21646c748583c5419fc5d3546c5516ad14d4050252894a0445a94959355067e4a5410f14a9d3354595e8d8a88b27cb32a24de42789c49f8af25cf74fa363ab50afa1840a7cb3296322be160b19f9e29722c33abc4fd1627f354ba7d1b05))))))))
(br 88
(br 99
(br 130
(br 126
(br 92
(k 7 9 0x1231662be472b2562ba95c8c78a953f372722cca79b8a529f2311ba79ee7b0f11a3e9233d842a9c795991353ca74954b2f13d4947227c919297d87925d665f2be562465f14f91cf43c567252529cbecf73f)
(br 104
(k 6 7 0x13721e48cf93ec4c368974a88f26e91a1d1a1f3474fc87a7e4fc8cfb0912f899111669fd066e16644e7f414465620c8f13f4bace4acd)
(k 7 13 0x166cd08fad8a597822761a5cad3f14b5d3e4f221e9fd6d067d212578b348c46a94fb190fa539f64645b20cfb5787d0fb2311aa525e2643d3f4641f75d2bb19918e68327e9784a545063a21291b3491abe561f4932bc973e5238983e523578f93e88b29d4b1321f099e9134244f92f47a9491abe32a1)))
(br 133
(br 82
(k 5 7 0x3d489a849ca54fb17246537a6c24848852365227f4d8e84996b444e68e9ba5e1ee1f25)
(k 7 13 0x1943e99aa108f7c9cccb23295a4a465259c90f23c47a5c92be4e6658e412ecd2357217d6623289a2d42478a149450c24468a127d9ad13395225425d2a66c9447942599f6f50b328c9f66b465a1949ca1e41d5e4fa84838f68d3ea04286721f4cd27e1728b3465e8d2383d65ef911e57cfcb61ae7abe53f2766ba7e6e4b9252824b61292bd61e93))
(br 140
(k 6 10 0x972945994af741c35e0e2769d475090e2d79191b41cf752a7c275457b88da564ad96f75284eccd2183abc24293838d7236f559899c764624a1174baec7468c6c11d238e8a4aba477accd4b2f)
(br 84
(k 7 10 0x929ee8d84ad1f114965ad1041a564a74abc1067d9288f20eaf1f5d268c4c4bd1e08f27d47ada46833e83ecbd0f2223ea7c4851157e561964a8f68b34528929f73f2cc92a944e91a494faf98d8a72a3258783ebe4972ce42f5)
(k 7 11 0x8f14a9187d9f91ed125a8e8a54fe362be46d70f97a8f9898a71f23d9f46bb45021f27d1d27aa9c66b452629c7d19a42b454a196af3a46bb46472f0a57a94d3e47a99b2d204930f596a96363a4688af74cb4749f43a4d183a4c3d44f6a24fd1ba4b469a2e4a142a963a0d7748a5334d768cb46bcae2227b4f1a24252a4f12a4b88b1ed4e5f2560d7969c69228a719eabe475f)))))
(br 122
(br 125
(br 82
(k 7 10 0x1291fa2be4f091279282f95e2bd3f3f94c2c9485f2a6360a74951f314a64e5240e7494793f0b1494951ea996c5c2848591a54d265a52495929371532511b4911a7ea9e630f14d29b5d14d96d24a6abe4e13f2d8b898d361f19)
(br 64
(k 7 11 0x7d235528f0f29f04f9f6324a5194b51b4d1099392d8b9174f87ec947e90b3f65b5924a8c895234cd96d361e3f45f42d0f45c9f9fa5c4ba9e2335f12a66d251e48427683252932d87acc1074193887c9e4212f3f1274bc3caf968af8cb04534c193857cb6164a52114985a4e54cb62ef9)
(br 46
(k 7 11 0x87a5c87a2e24296c5df28d21efd117968a0a5cf992857cfe530b21e25b0f46dfa21f2502fcfd2e4fd1e1424aa5d3f2d85d644188322c7ea2e85a5e7e30496a32b3141545590e246d265a42cfd2564a4cd254b632978788b1cc84a5a8c98c8c91a7b0c649ccd3dcfc4b61652632b324e24f2d8b92d85be51f47)
(k 6 10 0x8d89587bf50b12a4b8c124a7b87854cfcb324af924a8c92d1e152871ec3f48d4a97c8b8f98d92d43d0946cf61f31b14d96a630f25a3e9e26242d097ca3c23cf64bc3ce747))))
(br 135
(br 82
(k 7 10 0x25e15a8d8bcc47ec648c9193f4f325054c5e6225e799283992f0b2a65b5924e98a4a2b49529e5a2548f29e320c6a7508a4cb4ad87b77a9245d9653cc4184f62ea2f1946d3472a92305334963253d5d2448c85f3c91a7b458a1234fa196234f6810fd4588d3db954f1d)
(br 75
(k 6 10 0x39c2c539ec4e91a8b11722ca74293a29d1a9303cd06165d95b22693aec92a4f0b8487b505192826924a84a3291092b969a733094e44c2548da09197497c8c9cd165d)
(k 7 11 0x23c8b15a831968d1965392c475723351e1755a538ef2a4a799a535531b1fa4b56525b4d54d6d061524a9f48b152a70a953a0445ac6938e656c95a7a4d1a7b1314651e49877b3448916ada489d29c3e91729d4f42a4e3a1dc8ea1c42a9d42b314e127909f5261fa506334b21465c9d06c1)))
(br 140
(k 7 9 0x4248312777acc535dec113e13aa977a5c979de2bf27418ef599821fa4251a4ebbd2e9307b0939f5dec1418979de7b4685d4bd1c99847cb62e11f4d8487311645d5d399748550884c9c96a131722e9f1257e94d84bbd2ea5)
(k 7 11 0x11742447127236122cdfa2ce165d12b2ec812964e89893a7f0922e1649d1324e2954739a270b8ba3c2561612b0b8ba7c24ea78972ec25de3f48ec2d3e49c93c2449d4b1322649e12fd11e1ca974f88b57c2e5aa1))))
(br 114
(br 125
(k 7 11 0x22f3142c98bf44960e87abc85898c6c10b5998c3dfab904e85d87c848593187bf5722164c61efd528a112a8d2429295987a0d5f271021ce8e13a4a97c39a7caf9183995f4312148e8695469214a41cc9587c96160ba9f12f3f2525664b0f7e8a50f643a74d111ae911ead0f64185091b4d51ca515f23a18fdaca564f09)
(br 135
(k 7 12 0x15e534e7092624c543121a1a561215e52cc4a1ba452b463a8d04ac8d32295a2344d72715e2833d535728881e48d94a4b5d49c9784845a5cada843d9161ed2ed18ebbc4252a12e39c249e83da9e62a556853cc5090738495f415093123a4744192f5998a822b7313da1da211650cc44192e4f1264bd16a710614a8ecc4f27b5cbf468852b463a05d4b93e39cde121094aa5e4b0b)
(k 7 10 0x3a43bd16ad0952b54ad12168ea261318bab488b454a17227eb97ea7c49452b46222568b89bbe4697091c1d5e275721378ba5aa52bdf22631b25b137e853a94778ef4089f3bd0e116ef2169f13ea752cdc77c8e3a2948727c264713f52757c8e12a1)))
(br 126
(br 82
(br 80
(k 6 9 0x872324652b8e88cd951d899374b5132630fa7a2c7ca7a2bc4bbbe3223b1995c245c884cf493c652afb15e4bcda08525974ee20443e7a8c97447a1e4b399191f33d1028f26e87b2cc6a7)
(br 125
(k 6 7 0x494494a793c644f90f53887a7f5b92ab4969114689792a329525628c7b9f8f12123c9e33f4f8a7262929ee1eb9)
(k 7 12 0x929eca7116ad09e2b4cbae8cb539f45393d4a8a75693d15a658f7313e9290949f69e53a133d15a16413cb35d2a4fb318789507b23d2b090fa1ed2aa78ca342569fcb61292925426323bc425df1914e2627b8487b92c3d724950913184a4b0f13184a4b2d56a5c44e5a43d134449fc75722e495256a78c92f11f130fa53c3e4af1)))
(br 74
(k 7 10 0x4697cfb2308c9f506c108b77a5c7d8a2a343e9f683286460fa833ed82af252465131e22352991d3d16247111453d9064bc65a292846a332914da7c4449e7294a4b597dae4968f6a095d1cd277d8a3d344fc8e3224f55081446aafb183192324fcafaac8d1a14daac8c49a4643acd4248c91a1c9395d879cd2f09)
(br 146
(k 6 10 0x3e4b9246ad1e266849b34da335020f6cd2b6ba166872e41ed1ecd689f2792827d8cd3d91b0afa0abb0f988d12e53127a29d2b5c9f4fb919f283077ab50e13b0f2273f5c8ef2130f14189cfd9a97)
(br 66
(k 7 12 0x284509a24c4f9119419e250c8cfb130f13ed5a51d23205422471343c8791391cc4a2c45a2cd0f143c226ef918b322695a46ef8ca1f5d4580f719aecbd0f07b878284968b1ee46ef5384c62229d030f7d80f74525ddf11222fb2230f2623d96629c9346906126ef4bc65a2b9)
(k 6 11 0x7c853c8da28d2462822052384d55420c14c6224c4849095063a88d56475d22684be55a2630f12f131232472baaa62a2c24123a0d5441cc61e23df62ab234bb35a275)))))
(br 102
(k 7 11 0x25a8f7db5c45d25969f61f6a54961ead11a879f6b908ba4e5293f2d4b9f61a61ed11a22e491b44ad23a4692356996aa3ec859de970ef4b91ad130e42c9bbbeb6a1528aec2c9190f42eb642dae97091a1c479ec87c2eb62bc38a3daefb92c2499a2e4fcaf9292d495f62e4a1127252a88ea22b9468296aaad2428eae616f1)
(br 142
(br 82
(k 7 11 0x29c7d08eb91de85ab4538a75c8fa15b091df11688d1878aea9c47c2443cba5351e3bd0f88b46328d21253845bbc4690985cb4526130f56853c3c878811b52506b3697633095c89fa1e8d07b87bbc43cf613a77c451f1968a5cafa4e7789bbbc4391ead1de18c771b473a6a9c23d5b2b0bb1984a8442d729291729ca105b9ca4a7d08b29c7d879b632f1)
(k 6 10 0x3bc41cf942cef50925878f942de35908b3a890d1493b5de210e479064bbbcc187c44878a72a854527689099f9ae5f1829782fd0d5d524d143c3d1a10e1ec8b4bc45df23))
(k 7 10 0x859de939064ac24216d796927879de24e27e16d77c94342d5b48c9392727d0f85cb612971f21941cc9787c2e12564a593818df225af928f0985a3c3d92d426169f6bbec89a0e8788f254d788887d24f905b479554af1)))))))
(br 93
(br 119
(br 90
(k 6 8 0xcd496121f50f8ec1cf929a729256691943e3a7ca3c424857a90223aa1529094647a9a250c75fe97)
(br 135
(k 7 9 0x889114b850a7c509dc5095a9752c74aa89f4283ba854a92856a95254bb344591e4c49512ac10faa53b88151c3ba954212a92a051111684a4aa5172569a25052b594bbf4609214c43b9e6b2079234f68f18277a383ca7c475424751a77528af1254ad648ca1292a3a8ba952ef5)
(k 7 9 0xcd13e3ba94294ff8e852c7612e514a23a977fbd4a0a364bc7725e3afd0a125e123fc59a544f87b3ba941ec4ab043ea94ee8d0d188868a14957f8a152a5dfa3f47d10aa52127f87752a3484a2e7fa5deb19)))
(br 87
(k 7 11 0x1b692950fae93d45c9231fe9728b074a9233044ba3448cff4ba55ea2e483a84839fe9727d9b211051faa5508a916d8fa34508a125e3efd4a84aa34919f7277abe41dd2a41d1e49d074d896c1c24a638388b7fa6c8fbf44ca5a1ddf7274b8ff11f82a127a9093d5f695468469fb050ce22cfd4bbfc9691a213210e31da1c1c0fb3fcea40a3e7e318fb12b093bc9d42e5)
(br 79
(k 7 12 0x242f51ea6694aa12d48c8cd7ea5c4253f3e54a0fa48d1926e5b091371d5a8b92a44b51d5096a9b7285ac859b071ca2d42869a9ec8dea5488ea944b54af58cc5c14a36a85ca0cf37243075a8f55489687d90bd49192d838839f51d68838c762eb58c9373944a89568a5dfaff)
(br 75
(br 127
(k 7 11 0x8cc148ca7ef5056bd5368ca2c66a3a2d6324642e4a546a55eb1728a5a9452359a16a9b13619d729fa360a4c44ad4c8fa621c5372564648eb28b7eb4484a3a8b8a546884a428ea4e96d4c828572d4d190a122d4d18ecfc2232d9b92d8995f91a2d3621268d4c8f91144d4b9b9554c54b91a2dfae5)
(k 7 12 0x12d9294a475029b1ca389212947299a814d97c93a3a5a91d11ab98284c5f65a89592a6c5095a4aa948ea0ab972888a0b2145c82b459b1f0b51d24695a40b953645cb311138b459a8f15a7a826e0b09246f54a884891c25258eab4fd1367e8fd2ebd4204751c5273f612cd598ad2551915a5992af524a3d52b278b9092b71d2128ead44dc1447513459139692384bf49fa5a50d27246fd84b35a30f))
(k 7 12 0xd13948b9a2729e4829ea54907304f54a84abd62e1f6ad155526464b5294850949df6957288284c6ae8b12b677e8ad255cb2309925533829cb0768a343d62e3f4f5396621661f678acd3725152254d146c144a9a222e95344a93e8a93e5361054ac84d17fad450a2e0794dc94715988d16a7168b344d88d828ff26d6a1032705d2548193a4b0909b23642ff7db960e8f)))))
(br 101
(br 87
(br 124
(k 5 8 0x1dea11235089ea4a9578bf44bc7ea954228492bdd1f4ac14f525a4b51d5089b1de95929eab5)
(k 7 11 0x3f414b2d4961ef53c47e841c647bc154a1eab560a463d47abf420dfb193c452c15524fcac3c64a2851910792a556a4645c92a3e897a863a464a97f83eae4a166c1e0a1528ca4f23305eb211422952566884917192325283ec9d2a2564b0f7e899a4e46c641f68e19c8b1de4652891983413c93119c308fb2741c3dea24acd23a2564b270ce1070f14b0993bd56aef))
(br 123
(k 7 10 0x83c15171fa82b44789fa47e0af920a5a85ac951d1f224af93454b05978a11a2fd23ab5415fe2d5051198ec5c9890552b461ea716a2545a99ad11fe66aa506475053f468b361e0858c8752161ed107ec3da2cd9885aa3282aa48cc5c87911969094b6324951982b454a226b523a84c15f28f)
(k 7 11 0x3454a8f142425073fd6aa722e19a9f838b509b21dfb19778475fa78a7e7e8b19a22dea0793e8a598bf42748d988faf53353608b7abbcd122e254cd14793916f5779ec7790933474c7446bd62ea5478496128ead47fc1498842a2d82f514a27b095a893952b5235eb1708d7e95a1169b41d6a11a8b52b454e10af50f5778fd68b3466a8410ad17ea0a22f191e47ea854a45c3090a797aa2d3f0f)))
(br 102
(br 89
(br 75
(k 7 10 0x10742c958f585c5c3dd239f90b4f9273f4ada6c989317aa4b0b8790f77c2424b05256fd21c9b7b9de8b11e4167e424fd0fdadc94a4bd61efb21e4964e4d84dbdd2709badc3e22444496b70f7e93f35c4591f4dbdc4dc3e0ad1)
(k 7 12 0x136d70479273f524e226d7227c5063e5246d92a6da2f70fd3d4f7439493bc7e936d14789b292f50ceb911185936779f488a16495fad14fc3c3cbec4d93e26dee26dae24a7ba3c9f35d5a1fa7ba7cd75cbc4429163dc82a8dae2167ec3c7ebdd3e3f487bd5dea1))
(br 87
(k 7 10 0x972850b26242c5cc15114b9237f8929f42344bd0e0ab920aa18384bae4a120e9b4fc8425c35e56653f412e83a3ccb059288311648df6977aaa42e53d4961e2e4a11370f7e81c48184a1642e1e971294854122d422830f24a94a83134dc8deaef)
(k 6 11 0x494f524a7aaa44b84ba3e1246c4fe4a294974fe3ef7828fb25a24f4d445f607d1c51a4dcfd6b0925684a3657e7e12f1f46c7d92e52cfd370551b442a646518415a29b7b8f542d2e9f)))
(br 96
(br 87
(br 114
(k 5 7 0xb523ae911f4588d9189929c8b87885bd4a1a3f215a90b3d4ac9eb213f5f695)
(k 7 11 0x12e6b86320e4f0920e6bc852a24efb47df28ead414b197790f3ec8fa1e7da5c7ba4e7d9064b89777c652afd14e29d6a4b449cfafb2d5f205768252d27a6c65067d10626cfab57790f24efb12349e9a9ead442dae20e4e14d7dc9c25df65ac2df32d1275a927418634b87d77c643ed061af4b1ae730fb3ec9d6a4f4fb4bc852af5))
(br 83
(k 7 11 0x4c516e51191de909cb4b21516f50409f5ea232a53f4908909f53177bd426e624c5ea74b961e83093c5cff1fb0f7a88bc9c90bfc7ac3dcafb14a24f17137217a9fa26cfd728fd1198b85f26e42f507abee4e0bef5295fa4b51d51c7b15d36e5879274c44c51952bf498a468cbd5de9710f35d2a255d27ca3a26ce97289389522e332f08b8c89593bfc4588b9087b23a9b72c3c28c4267a8b3ebbdeab5)
(k 6 11 0x7abbc87884a55fa1f69b7282e97c214ad1167d974be4dd242ea469523243d1791bbdea970f92b4b58e83e5f65aa8c91a3e7fa5dead7)))
(br 104
(br 89
(k 6 9 0x4251d87842c3dfa09f5c9370f72829d726ba160a791ca7e93e2954e6ba8424b0f21eb911f43d72857e9273f44961e9b24ad75690f24e43dfab90ad131adc452387a6dca97)
(br 107
(k 6 10 0x11d1ee5188d4bc1442e4a24e9b27ca313e4fd362567b48e5a48cff8ea5e1227c3d8186467b4f8a54dbdc4ad3fa388d8388f4649b52a8c3de324688fbdc338f73f4da5e0ab5)
(k 7 11 0x25c25d0f8eab420c4592377a1e974281df458888b8ca628546bf44592ee50555fe977e94a3dc1ff4342a2c4651687a5d1b052328393d87a4e13343e7a46c14399164bc75fe20c8c9ec7fa1e9721e939cc879fe43cff8c925475de8b5287fc1443cff9ec74536135511d7f90947484c8e1f43212415fe25b2387ba536b5)))
(k 5 7 0x9f2cd4b1d012f2138a753e09d8cbdc4ea8c4250b4ea5d6705)))))))
(br 82
(br 99
(br 120
(br 142
(br 104
(k 6 8 0x53d0f4fc829468b1274fe028283fcdd270fe37cfe1621c912328b87acc25f514fc23cb695c9e022361e43d3f1475b26e49c45cdd9a899fe16ad)
(br 92
(k 6 9 0x8bc648d3f4444633c88b126458c6797e8f71e51b5d27e234f21e52f21f134588b235ee6d14e2e8791192361e8b438809fa7922e5e1e44bd377ea2d4735)
(br 86
(k 7 10 0x1fa22499143a2984ff0111385830bf64a0c2fd26e89c2e635d0f788a1e3361642e2644488c9c2273f4bea2fd9289793f89bf48bc2e620f7b6ad33153424b5349cf249c3fd4d3351809b41ee8d989273f64a4c498bf626f9)
(br 128
(k 6 10 0x18c2ccba428a11f5327f14f3ebf44c83fa65423dd3f27f251ef17599b44c9469f87ecbd174fd764dc0df5192a2f3f59a047b8a3a7821cb68f928b3a9e3bcbca329ca15d93f3dc7bc947bc5d6735)
(k 7 11 0x21687a6487d3d1722ef907928d323f4da7c9f43e4fe15e308f35d20457be5fa3f425ebb87a23350fe939faf944c9421e7bc951759843cf6f7538f74cc95a861665dc3e6b25177174490f2cc7b9b4458a3578b37ba04fb1920a85893c3d0b9b90b898879fa85cdca710b4c9f3139891329e32a1)))))
(br 102
(br 146
(k 6 9 0xa1c44fead0c67e9113facc4a922c525628c8b56943315772f26a7e89162a7c16cc2948a89ee939fcc5888fd1fa9510f9aa2483a2ec55d87dc5c4fd3b62a4f071273f98b1127e7b8953cc3d667b)
(k 7 12 0x87cd49a9fa951178587dc5d1342e5a44dfa52446a171382a848583fa16b38bc0444e5288a163ed1749c3ed2b0b96885ca5117eab48392b4c5378592b888932232d899051770f26f1199823437a8e0e2b6172d1164693e3daf3118b84e5498ba172d28a9a82fd3caf96c45f6c525245d131230b9683dc144b4d24d4f71726b0f037cfe5224e7f96c2d66d1))
(br 126
(br 146
(k 6 8 0x10f4f9f34b05b0ca2dbe62a4d52787cbc5d845b5d5a1bc79628af22cfb130c52ce7618b49544f9899af05)
(k 7 12 0x8c9e444656d710b9ba5e1e52f87cc4879319f90b4ae5f131378582fa1e1e142568fa32be62680a6427cb305b1466f95abc95a5e8b8a8b9889318785c9394b6b27c9f44465696a2e274f07b8790f4652a29295ae60a21e97a2cbb89a9c1bc7f5990f538ad4f93715f272625cc3d0e2170113e49d0f42e928cca45152d62a331101ee7f278aa1e2932785d652a2233710b968694650b57c9d46fb))
(br 130
(k 7 11 0x40525113809426892544cfa7f06d24a89cb5a2227012a3253eaa4494fa0f641e2a7d3443687b3465a0b67b3ec967625e9ba568b3443ea5a3dc95ae22c495f27d1a228e5f2d89b14226a10bac5ae92d25b1368c2c479ae2ba969ae8b29d4253c5252d45c4d8a1f442a2c3da9d7229a2e90b2344da28d)
(br 138
(br 87
(k 7 12 0xa722c43bec7d23442d2a992263ed2a12b4be9e89a2c4abed8a42c4abee3227d2f089a5e5b3ebe64a5d085c4e924952f217137c87f1168d42d2aad09db14aea930b83892c6492b150b9792b494859f246bee4ea3)
(k 7 11 0x10127693c9480927929744a4fa5851a0b3939fc8d42d5a9517685c4c25e8da7897a8c87a5e879892b287070fe62947174fd2f6b87cb1497a7f0b89a2c4943e696fb9392735e9e41c316b2d71538ba9e7d846d3d2515afba5c9d2a4ed1715262d3c7dc9d465643e64a53a172723292cee5e53d3f27f2f42e272d))
(br 98
(k 7 11 0x42d0f3dc2e5618893b516324bcf736d343ee1687a2e254f72e6228d03cc1d0f979ee23e261ec9796d7ba2e0a3d2cb76d89be4fa27d2f09f2e8f6f7a684be53071ee97c3d1344445d133cbe55b2509c90e7b27ca38b92948d3b2772f4fc29ed751a5f1783851ab3310a368cec4bda22bdf72785844cdc53c9f9ba4aa322ef70fb45cb641cde958890b234459293e9a237a8c46a5e34616ad446272d)
(k 4 5 0x3e50713b7bc45132263da5e44ca5cbdf327)))))))
(br 125
(br 130
(k 7 11 0x2e62a918b9316374f1f24688d18af942cde1a2314d12ea350b2468dbe4fe4b47e91a629532b18a910e642a9d3f3722a2bc4f888a8d5ec515e2bc9d9dc6666344c542e5b070a942dea4a8335664f9ed8a1ec8591a6f0f69f5c8950f63793ec54888f18af90c5298c635a7c57c2d42334a91532342da208f25d9aa942e033f)
(br 102
(k 7 11 0x254c518a095a6a051b49216a4a84858a12b66b3112a62a4a4e542142a6889acc2e62fd12a4d4ad9884ac548d2630b5090b4f54d06956cd5a30922e1ee4e48dfa236fda687f4fc9fabe17010c52550e314de5790745d373f83fab49a8a91fe5ad113737b144b5527ec04d245d0f15262cb47e98a1fc8f549943f966793d87f2bc3164a4952b0f858c515e28d8a68a551b11)
(br 81
(br 79
(k 6 7 0x7ecdc2f8fd35cfc849178c9014ddfa34491629bc04756cb6164dc85cfdfa7927e8d8f58b9178c8a49343e97c958a883a2e9515a62cde228d)
(br 55
(k 7 10 0x404d22b5f315047b2c6446509728ad8a88acfc8f0b04a972c14064e222b91099f93593c06ca4fc809832785bf44567e12b09464d112b11b28c13451124e12b274567f098591718327455257cb141a2889355a4a4d112d84a2ac126f11628c112d84b4496a6e8bc452a8d)
(k 6 11 0x8abf4f92348aa7a404f5454fdac90b314fd3c91a7b084a2a88b14fd3d8c546d3c32849d3f80aa5f2858955248746a3c314fd8d88d8a8468ca8c88d8a9ce4e3d519315254050eaf)))
(br 74
(br 136
(k 6 9 0x2970b20e8ba164b5522569da5b550d21ad17bc84595f432ccf51b1507b4667a1ee5a4553d15ec11ed1ac508da5b3d4661e42c4b4de3fd4c3fabe8d27e6efd)
(br 172
(k 6 10 0x2a4969830b153344fe346161832d62c246292d216629bc65488194fe629ec5265b0b608314ba1166f60c2d43150d749e2b0108da2a879ec9494996c2d82216652462bc9aa4b0b939e602fd)
(br 148
(k 6 10 0x14996a323c91afd21654a3231519378ad3ca441334924f198a857a165d7a8af23cb6a930b21e27ea7974d63d45d95f4f29a7dfaa11ca1161cd5e8d0df0b8a84595e8d42c879edfac11cad1)
(k 7 11 0x10260c5460bf4859fa96c2501122809a215e8160c6480901858c1405fa404d121ec18ca5c8c87ea325d08dbf4c52e9ac7a94d3e2334b85a8427c6f2bc8f20457916c18a8d18485791ea13443fa1e57b06328d11a7e85c4ba4cc54f50af23e928582e9ac7aa12534fbf5426882852da7a4f152a64f92785bf60335))))
(br 67
(k 7 10 0x8da5b171017cab32725a848c53f5358d8c5889154b62e9f1094651550896be566928f980abc7ea1223696bd62e2b5012e417639ab66e5cb16220fe62be488aa6405f2650569fcc57ca84a49728d8ad3c49d318a85255b85cc5fa1fb318c939263357a8a13443f6535b11a629ea7edc484a63194467a49ca91ca8a89695b317ac2c328fa4495a5cbf6b30f)
(br 60
(k 7 11 0x21f1107f48be55b252368cb9415f2785a1ef507f2bc56982f9858c18ca0242e232d0de3991b4450b0cb0f458859fd6643d4e20288ab53efd03fbe47ea7d4221e579dc6f0be7b080c9cf67f5983047f7cc9d192be1cd5e4f92787bf48d9278ba1ef55392713e88bf4939117ea9c25a7f88c947ca6b015691942484be58b3d)
(k 6 9 0x8d272a108d6b87e11562d3c4dd8a3e55ad737a2c879193f4b29f246c9cde971f2468fd45d2780a3c285254055a9f)))))))
(br 130
(br 80
(br 133
(k 6 10 0x95b5c7aa553713f41cbb132766b89ccac8e9294bd2baed250157a6412aaf95a268787343c7f27e6f0910ad1)
(br 70
(k 6 11 0x10929c9591935cb7a0e9510f1329d16af0734f8772266f53aec4f88b29c89a6653aecde4a441d4f4594e3ecbc53a671957b2c8f14e1174954499c66de85)
(br 124
(k 5 6 0x4bcd744c8aa5a2ecda7f27244d159e85d8eb1446e6e127490bb97cf626fd)
(br 79
(k 6 9 0xa7454c7351153deba6889bbd51d9993784c64958b9a793b35d4e4649bcae12fd0bb176959cc8b2e86125643c2436a2d96c5)
(k 7 12 0x17713226cd23751115335165db1499889a2c899beba68c64525321cd4efd15e5d9131767f3142ee7aa4bf5014c9a21fc1ccbb190739d976fd538cca4a024bd4f4fe2617997aed4e29c175374e6baf74247b8a79791e57cce3221e9fa5e4bc654c94e5b4652dea79b9372bb2f1673f95d249b96d296a797c65fa23c525fb09087205962ea2c993458b1d)))))
(br 104
(k 7 10 0x1747d4743591b6b8853ec643990b0b216518fe1fc9e13d9d9af1b4287f0a39ba0292c2d9ab309e4959ac510f13f2d54a5c212465ee1f61e7325c35926855c93723288a374525288d3c41cd63e919444cb47cec8da7e87c4d528d)
(br 128
(k 6 9 0x3d4d712f53c4c1bd662cc2ee266ba9e6a7f13a8e91b9289f2bcf51ef1d99c649c8f535d1b92c2c9fa4aa9)
(br 136
(k 7 9 0x8f2cc6b966a72321ec9f465fa5486babc53854d16671946a543787e9bc54c3cf61af192a48ca5612b099b9aefd4f8930b24ccd66ba2c3d91b6ba9d1ab909bc3d2b4f895dbc9992b592569ba272da989da9e458c33326e9ec251ac5)
(br 72
(k 6 12 0x2cc8f0a94792517566f51529523a91a268aa1e9ca9e123456926f4e6662361213f2f9ec5191e6f929491bd32c5)
(k 7 12 0x11a525fa4bc8d2a5ea2343eaa49ebf5720fda4a2ca6a73336285ca268adbc7d1ea23e261edaea72733326f098c90b46425dfa46ae46591e4cb143f50b8481be16b37a88b29e658cd929bd8b2d09f3e5fa15f250e7098582ee77250e68ad3d8a1aefd2130b4b8d729d4f15f09469f6c23f4a912f35d53858d723c3da9e327d07d0faa9659662354ef50bb234fa0cacb1ed161ee4a4cb16a281))))))
(br 80
(br 140
(br 142
(k 7 10 0x10743cd110e21e1f3302ecce021accb8788184cf4244d61acaea2cbb32e1e4b43c9822ecce0252d2b12b22cbaa77ecbc1fcaf609371a32f2a7179c92f4dc9ba9dfa3461f1308545937958a708b1ae0333a5852d26539bc8f12b52ce652d3937abd96f7)
(k 7 12 0x8b7aa4f5d10f49deb173448b9a29e9ac7aa2e849a2870fd93a120725d7aa542353b0c14695d539a28bc4dca2a713226a74ce2a22629e1f5d45c97ccdea5345d11615e3fc4e164551ac184cd46ba4e153459148742e2621e66227177a87ba6e9f4bd2735dfb29))
(br 135
(br 142
(k 7 13 0x2ba22d1772cc44c54f45a2ef534422e45bd47ac4cba395ee61c7edc48b8f5999a32f304d60e6a5c2c5b1fa729a2345826b0aa85a2d0f6d12fa489998877a269c975ea3dccd345494f612651137a9494f61291065cf4d614f50d17491ca52582b9116ef439493bc57b2d9a21c4fd2f45d743d4de22d0f4f89c542ecde3d47ac4cba262fd7b8632ecf2a7)
(k 7 11 0x4f460cd4e53345665a29cef989175b425a8b60994318ba46a9e6af502272f9acc44bd0b98ca6ba22c871bc94a7e9e848f72552f0e69f53bf462913949354a49acc65e27a9aa527ed3c1ad0f313d53e33460cd443cc4a78879885b89ca51a15d4d50e66cc61715))
(br 145
(br 124
(k 6 10 0x454a4a7a49cef80c749e931425277290926a7794f93c063a4c53d7e9e48aa4e22a6f2129ca2a7f629157788b0fe5796dfb1307f2bcb644d16f72128a9de629317e87f314fd9c93d475a287)
(k 7 11 0x27c3066a7299a394cd4fc2449cef4d49aa7e0315057d3e52989294c61244d392264d69f014c65e22b4f4253efd1ee3be268a8a79133bd3244cf753cc5fa29295b34f78489b9133367efd10e1859aef14b39893d3d33204378fe77a64f214f7e9bc53dfa9f3bcba1bc7f668d6031d))
(br 155
(br 142
(k 7 13 0x11711345b443f516a70bb1fa97080bf65e3345d6ba2cca4bcc135c1cd2760a4c971017eace561832742c56982c548880a367ba133549c7ba261ccbb97bf54e6f22e5d8f7538628fd8999abb4c894899a4bf445a36f929f010739e92b669ef09568a7a723c90e425ee9322643a728b1ad827f2360bb809a31b97949267012b2a487f95c259aef21242686405099a90962a1612b80d3d0929dfa9f)
(k 7 11 0x42d1724e89a7a45c29e6b1372be4116c1ae87f21c9f5684fab4c1969533e42eea67c9fc9f9e93526a93cf5ca13e85cb52953427e573566c247793523662be62e45e162163e51a6f2524d4da7f0ad3792d4a4c13fb162642cf93bc9f0949f27f89ab4566164f5f2c184bd45d9f24c49c92f94a6466c26161fc6f27ca742427d4e84cd484a5a3de62f98d88d2a67f14f2f0a73fbe626fd))
(br 124
(k 6 10 0x236ef2368590b43d2c49e2f3d14f22b33293171438e91549e9f013455a1cc6891d459ac2c90132cb6876089392780c54526031d08ad3ddef52ecbc658ba22e73569faf7)
(br 142
(k 7 13 0x1172032f22ac10cd45a12af22e8f14941c4d62a938a753d77019789785da79cca7c548b85da7aee2614f469ca737b898a931510301669bc839331e445aa2b8a925d80931405ee4245255b0166d7c2933f898fd20e8d3943f59689a027da79019990144c2ec1cf75390744da34b0ef438cb3bc99c059a45c8bcfe2697)
(k 7 9 0x4fd174bc94a3453a4e4bd7689bf5010c53be262b32b939272eccd469353153f0922e174c19392b44dde2134d10745cb72946862c5c57d1a32d8b074f93913353e6b0197c549893f4be2627f137a9494c4f58b9a212ac522a77d2493a2e25e7f13032ab45d57b36130b)))))))
(br 75
(br 135
(br 137
(k 5 7 0xd11fa8b1fabb1fa4d612689a48a898a9c5dc24d19aa342e45ccc519aea4a305a31d)
(k 7 12 0x196ad11d9891923622b9046c7596d10cb9991d68b043e9597a87d262ac8bb8ebd54e2129388b2ee3b3742c116a78ebd55a1119289f1771d1ea7b9e91c7a9313063a27b1d88a35727923a1644c4d13063a7d0fd1a246c76e28c9826b5c8fd42cef0e5989a35b0f635b055a87091444d1968fd608d172846a329eb948891952582fd848c17aa5488a1221684879425fb3125b11568cb0f665c25a2cd))
(br 140
(k 7 11 0xb91f45c8fa344b932cd73d28c1ae4e12735b051a9507b1ada253835b047b4a9fc28d139693a8f1ae4f4a3109395467d22e6b5c9092130745d2a9f1825c9a25d9961766f3490934460a2cbb26668b2d1a4cc7ecec99a8c4c64693a773d3d925182a6c26162121470199ae63aef)
(br 145
(k 7 11 0xbb0cda1ab4951f42e47d468fe7e81bcd788a346b9ed2a08bcb5093fab59b5f08d2a4fd3e8469fa8b32d5a3f52a9f1257e8fd336120cd5d9972735e023f48d1fb1d1a23e95af989cfc2e4ad88a3a4a99a445154393f898474a6876588aa0288a5456b343ea1cf6ef)
(br 86
(br 119
(k 5 10 0x277093dc9c4451d95a66859119d8cd31d7c47901344fa6f0fa87)
(br 79
(k 5 7 0x9ba7f0b217172560d67f839318bc45010809acd2d1)
(k 7 13 0x8ec4c244e70b0f94464a24435b061268c9c1acdf070fb1721649480923090d6d19391122280c2e8e44d3549d0b8ba3c83a2e1ee4e8592719a42cf2631a298907a59119ea34de0d188a6e495093049294f112227c9cb31346770713d3361268c9c6687335c5cff5f22e848cb3788bbe452d1a7ec7466c2d1332e624550b45d0944d822132744e021ec89a35a33f)))
(k 7 9 0x11323c8ba26a71de4791d44d4f012262a662474a9808fd2347f08765bbd827d2127e90b3d509489074253542e0224e8b9fcef07b92aa6223f484a343d54984c2c8890b24e7b84bbd82950fe445137781acfe7d8e81ec6947c4552d1)))))
(br 70
(br 135
(br 136
(k 7 12 0x1191cb311728b29cd118a68972197338c91722cd14dcb9296a70a93d94ecb98bdc3055a26e65ccd174258a18b174248aa2c458f65da9d7250c870e645b15a33d19668b344a52d8392724f43554425265d91696b166e8c845c54c53345dc267a95)
(k 7 13 0x849174248b12aa7a488f2134d3f453a1632424a6bd44f4fa4f4f553bf6a23d4fd095539ec3d55257a3ec2811ea25f4956843ab58a9123a22b29b0843bd69a2128f06b3eb2cb929dfa23ca72e50a2535b1ca424a79a9a4538fa3d5158bcbd5b3107d22e84a55263f456c7485149a7a2698c5516c113d394cd15a60cd6123063ad1))
(br 140
(k 7 13 0x4ab944a8c120477a5e515cbf48391340c54a5a0e7a9078a83ea05fa2ec6525422e96659775d88a9c52cbb083dbcbb378c33d09f9b88b32def1d0a1d152ae588ccc44dea11396aec4ab96231707ad34c2488f712a3ea8c8f4089515e3de3ac560c241862212b11afa5e49d098e8f744c950a3408a3289f5cad1)
(k 7 11 0x3451511544ec22b48995d8e9f489a9e62fd0cb3f512455491cb31116c15686123a0fb138ab058a2271d68be4668d12e8f724445b455a2e40fe439f48b62c4c62a55830903d964d74a87f196af27c7ba264aa2c5d87f458f6a7568bb27c52d5d77a2ca710f151df1d5c8873349522aa2a7b3342424f4f378953f8bb32d3f17628a70c537d3c499164a90eef10a6591639a7da311)))
(br 136
(k 6 10 0x8bacca709ac9499c663a465fa8921642d164f95d9289f65893cdd4e23b3d77ab413e45926478e88b0f6a77eae4a9a164f493cb4a1a329ebf4a1b34aa95)
(k 7 11 0x304aca6a4fa165753d262ad728916293166c2496a624b53177829d252153a4bd5b3115ac19abd432cb906697cf6b324ec54087b27d2f24a2b4cbaec2c3e89e3d87d53ca48592529e5f35989294c4348f74f60bf41eab32e4c540892a24175eab3314575ea2b697bd692ad48853a146294e30ab453ca7a587b2659a314ad29c458f6b9aebf42e4a742b96620c28b116c522e45ae4428f53da9d831d))))))))
(br 93
(br 119
(br 90
(k 6 10 0x14d1123ec763210b1d5ca044b4f912f1d899154665e1fc3fc259aa127a9785d41e5a284b341e964bc8d25a2ec766e24a2668dc750a1431d2ecdd3e2965d538cb2e43ea8c0bb1d50b352f01)
(br 135
(k 7 11 0x4245c98b1108b305095ca5c4f53562a224441f53eb38a888ae4c54dc83a2e49d4eb38e9e411afd4649692e46c464e11ac512532c9f4bbf612952131324a4c80ba56cb692a14c62e2bdfa11b6122531096d849ad25313da8612cd0b926d2e1833d2931d26b593c83066b195652a27f1d14260cd626f5)
(br 140
(k 7 12 0x27c99927539ca4ce3a7ecbc979964f8f69523a4749abd4f71325e9ba2e8487d4f48b95f1328c8e474b193693cf48aa1288a3a7a9e460a54a3a128b8df133b8889e42ca154e8d1271cb3b2e4a31eb133d9130f6950faa3b283d8b93592b3d658b927a790d62f8faa32668ba553e97)
(br 150
(k 7 13 0x839cc1760e8ba7c25f1d44e0e4dc259823d8ad3ec1e9e297074de128b9fc4259a4264e335138b9bc15f3345c66a264ac24ba1eb3345d0922e84c4d827722644c3da558222b4b2032f44cbaa722e3fd173356556866a3ead11a7ca548e9f2a12e8538c13e95a50d945691350974cb378cd050c259b27084a859a9ebfc9d85d4452a508c12769fa85eb133d87d1119290784a2e950f6425172ea853e97)
(k 5 8 0x4044bc9f4d636fd1294a99b090ee46c998de5686f2ec047fc259b1d)))))
(br 79
(br 139
(k 7 13 0x1125c98aa3023bc4fb5192343cf6314d6284a31bd3c3c88d5c813743e3b2f46975422127aa84728a17aa352a7311a3ed46222b928443d235c92a4cd433523b191094451a25542c59ebfc43d433e88ea266a4747d8c88cae4954b8a312448cfb43e6248a02315e25d14e8518a19651b167b1146a1c26af14489720288a352a43cf127b092464745d9bc054244491a1e84a8492a1e88bc58acd)
(br 131
(k 7 9 0x84d449b4648c8c67d91984a84276a13f936b51e2829f64254226d6a172b507b5c91b0554cfc9284f64692cee0a405252d65a224c5212a18ebe42e4e91394b63b194084754d44a3662234978883fe0a84c8c4ecc656505a1c54a48633c8d60c74374c7429ce98ec6542e5)
(br 135
(k 6 10 0x21285212772868ca1c3f69ea718a5482850a9b3b92f3f1ea7da12ab84ad9d0e1fe65a84b9212954b88490a8726c6688543d3cae96a224a131553849117dbfe6e4c42eae4f50f2950ba4aa854f35)
(k 7 13 0x78a0a142957d974cb02551b233ecba8712a465969713342499a12406468d3ec829422d4fb969491125c9d250c744451a50b1613372669b8fb4252a2133750a5c21296cdcfe475192027494323b7a9e6a11d74a047d92f314441fa978fa2a47ca5a5aa725b378ea85caff))))
(br 87
(br 124
(k 7 10 0x1053c5124a9425d2662660a264c5254ad789f68715a5092a970ad469523ecf162c1c56a62224951dca7468632cc771821dc632ea9d4225c4f41de7a5d53a865a1ea305256295a7912e27ac13ba54244ba2969eab2911670156a1df727)
(k 7 11 0x10e3bbc44452a65a3421df69392d4d49529ca8a2278c961e0ba77080bee4f353485250e10e9926a5d53c3c28519a4c1c496921d2a750c9e3a494454fd53a844ca4a1754f05202828651dca77ebee5eb314e3a60a23e2b52d93bf48ec652e2321fc8ca26a71de0b2f12e53883a4f1974c75423fd0724efb4647da332f091cc5193e95a50c4c8aa12232c19488fc66229512a50c151ae5))
(br 83
(br 139
(k 7 11 0x3fc8790f1d131879f72f0899bd424b8ff9192f7d91d21c98cbc8a9ea9587c9c7f8d23fd0f3d9273fc8744e3a39437a1f1d97c64789f64a8ff23a7c8f7271f6870f97d92e21e919ec93be542959e88e9f43e5ca4b5ea4e63aa1898a1464f143c72a4efb979fc9390f205fe21e7dc9c395f6879765e4b4f51ea1be329bb962648cfb43c7dbe47db950e41ce53d52a8d)
(k 7 12 0x3da5e1d2a12d63a7f29e8c83da5f2d939054bdfa151939e41be9ea18e92712b4f262889e2879ac3c93a5a07950c9c2cc2ea865f2d8ea0af91373ec8c93d415139687498cb393889a0aa1142e98ed7cfe1f7272347dc665e4549bc743f896c551147527378f75325e2863a4692d3da2c28493bed058a8e988882a84e98e98dfee5))
(br 75
(k 7 12 0x82a6c829278ea8446a4e84a5478a3a22e5aad08d24ef91731d8f9094144c63e93a5af91425cc767e475111fa56884c75425108d3ed5a508fb4acb447d111729bc76a64590517298c767e7d7fb943fccd0cd7fa4ead1234667ab9119335fe95318e51ca3c81bca63586b3db962666a8449e2a1430747cf67ca54fe0c13fd13459caad1fe89ae489927878c1405117fa551b17)
(k 5 6 0xfb12a8b1727d8b92a43ee229546c5c4492a5c9f63d488a2460a22ad2551ae5))))))
(br 101
(br 87
(br 124
(k 7 11 0xc58a9577ea1d0720e7e8b3a96878abbc4394e83885d5c8715a4ac1c216ad98c7c83a3e47602f74b9071faf750cb47788ec05eeb5097408629fb1525d4207d80aa50b3160e49430b143163aa1405ef05)
(br 119
(k 7 10 0xc5275530fa8d27c8a863a98f526b154451a1423e95b154fd2c4261e25b1550a32444929ea84c3d193b8534ba548788320e73509fa12750cb424e631cd430f8491d2d4419164bc8e02cd11649e120a7274b82362b4b20223b018acce461949552e3287)
(br 114
(k 7 12 0x10729c24f1141d1b23216475ee49dd213f5d4252e0fb313d41f662f7222950a1cc63a948538fb310fb4388ba51b0f23a43c95468f712a7b86f74a366626a9749d078484a9ee43dd28d53c64204184a746a263225c88c3dd30522a7e909918f71278eba61e3f4748a7a4a3483c2e0a3f498a351d23b3312d4386f468731bc83a4e878ea9c83a4f098ca848c91949dea4148cbdd424648cb05d2b5)
(k 6 10 0x3d5154451a85cb44b94e534fd7bc6429dfe3f52f234a17bc14415334b88fc1429898c24ef0f22a8ca1e48d0f84d5e6a9f19a74a3241cf78287d1ee3ba2d1a21e8b27ea9c9474a7d2ea9))))
(br 75
(br 90
(k 7 11 0x414cd8f81ca9b2363b131a2cd9fc1c3da3e3a4475f30120a44e32d146874a32e506127896cfd1f37b453641492a5b012271954bdc2055223ab93d460c648ca52e97293d3344d8a98999a7b234898cd4d91b1d68c3c405096886f0df093448ec059aef)
(br 96
(k 7 10 0x45e32f708ea350b969ef3f0f996a32465ef1f046c75d23a4959384f64f17728235d31d68c3c468f53e46b13345d099392d1370f7a9ee7a49c5662a7accc4cd3625a8cc25339d9bd2a10996d643f515246f99e87cc8c8acb6b3330d64551a7cd2d0eef)
(br 92
(k 7 12 0x8a88fc65ca82c1c3951f8c846b460af723a7e88ec0511266fd13380a23159191d21268c9c37d2e32ef1ea8aa4a2268b109b1a7e6a1528c9ec50e331d29a9aa524653e4a6163a63b09729192547aa3b3312a9aa5288a3b09778ef234f711d46ba4728e97a8f78e9cc7292a474e574c9e2e232e511b0523246a2682c75a30f)
(k 7 10 0x474e53f445e669f93f4d9fa93c8c1f29b22e8d7b88d1ca26df268bde7e3e4d18f9174fcb48e88ad2c808878accc3dc9e461bc9f27a5664e11b27a5a1c68a5484879284d180b365aef07ecf4cd4f8f5142cd779132275d263170f250c24236635b72877ca53519b11034c259b1d688ef09b84a4f1108d88b452b0f))))
(br 123
(k 7 12 0xe508b8ebe4335172d1a272c650523215325284e94048481bea287cbc8d82b448e901424a2c4cb6f91024b54d548a123a817282167aff1fe84d35a3195aa3c08ca1ee58e8e53e5faa160892be47486113e32e511a2350a24c8f1366f27b4421e7b42a2d6aa7)
(k 7 11 0x21c296ef5aa3c345fe3956aa72324388d539192342e51a54a321f28d2858a9f8388c9dc83a7c8c942877780cd7f98aa18ba0e9f9fa2c254794590b0cd3a62eb54789b172548b9ae9a2ff25e15af53c9d3170d11e573074f88b931445ca791ca39431c74fd50b04235167488ca04a122dca0853a4f68b68ad54f0f))))
(br 89
(br 102
(br 87
(k 7 9 0x222ad26288c9480c147e9de8584392343cfead84a84888d28ea1648d4911274cd47ea4e7bcae4af10f174840a8c8ea3e02b523e9782ea171f1fa82a032f438494dec542e0e25e8f3a485cc4a1216f125e85c064efb)
(br 123
(k 7 11 0x4444d62317136494953dc244958a80c144393e45c4f90f414f64063b0926e1ee0ad13fa848ea5643e6a3144960a80a227f459273143d847458b67f8b89ac3c5dcfe4f82dc94f705405a2f104f50a7f5088f9283f8f64fc9425f254793e494ff051370f7253fc25a224e4de6b0903fc3da32574882a2e8e9fc49d1da5a3e02b5)
(k 7 10 0x314d14044455245468c264efb1f622cf6f124a4951d49e02b511721e1615a792d4d126e88c25363c442da280a0eb551a7c1ee6242e2e4c61221f0920e43a2d421430923a5190745d273fc056aef1e23a50b4056a17c87105858f17e9bc5a8fd7884b1ee0b3f4592545cd10fe0fed18287f80ad546d7)))
(br 104
(br 123
(k 6 8 0x7f25a3e64ac501ecb67f6bc140fe0fe53cf50ad782a8403f9b67a858482da3c849358092d7c9fe4e26b010be0c6854f83f1ec9f3fc15aeb5)
(k 7 11 0x9cc756a46de2a31d2458b523a78a0b012760ff3b5aa7d470724ea7116475e242c8da4e9792d47547015a91904acf6f13fcfc8589f3f89e9fca1027e7b493f9bd0a13fa8a6a7f78c6e0ad71252929ba4b090f6a78ad439371d4f88d9ec2d5053d8749ec878ea2d4f0f))
(k 7 12 0x80ad4f10f637c1408fc14f6f17ecfc1171d7e853a160a5abdc23e4fbf5e227d6aa310e1fdde4c51d11545d3c8a9d32515b0957887abd073de0a1461750f4389583843a464eaf7d89f9f32527c0bafb43a1e1f325838870771bc87859157cbec445654d4d2749f32593abc889f221e88d3d164b62e4ac47c5d351ec9f15e4c4f2f992bdde2c5)))
(br 87
(br 102
(k 7 12 0x46a169748c8892e455116bbec898918b6d788a16f12ae2d5257b8b5495ae16ad78589714256bdc20b1f42d0692b5d161fe8323e971423c55af70a145b5e569f2029192587845c04c5828e912574cc43a52b11405f6a926222cb523a85a65421133128443c3dfa284159475072b15b0b22d432d10e4c6170f8484b95b1d143232d602ef)
(br 96
(br 124
(k 7 13 0x10107945ab49e8efaa90b6ba3e9524e77a7a29c9747ca7a1327216d741d2a2168b9794f4f5072171f05d18696ef43a847e8ef4589521247d16ad2c24ad159e915809f4498439af153eb151a21c3b9de3bcf7959cc44dde83a2d43231ea1e4899ee832268b50ad44adae35e1612ae514625b494f52b1525a9ebd64e24f3d24e1067927a956bc558afb)
(br 114
(k 7 11 0x254a7089a2d1a2928d4ac8c8588591b1525d170f2229988353c648ea32b511d83919476563f446c55191d243c74b63a4878591522a8c9fb2f22a8d25a8cc2c092309f50f1d45a847e820e938ef494a81ce9b2774a343a64f0b8a893a5632fb)
(k 7 10 0x971fafb2323f5f72f11f4b9ae1bc973de3225cf735e4649c971298aa22d77da346bc2c2d4d24547d14646d0f092d421f114560e4b891c5443e22c543a2d1a16b2d0ad2862a2d65a9722a8790996a1e16ef)))
(br 119
(k 5 5 0x83a2c2b50f09096444a145c8c43a160f30714256a1d170f)
(br 124
(k 7 11 0x839ae4c5ee938f79ea2b111273de1217516a107ba0d02212454f741c8ab5d165d50c1441cd78888ad253510e459075d1ae93cf4ad50bec254b635cf7415154186bbf48fa2a3f51589d751625e3ca0e93a4ca91273de364585b697072972735c27a56f72d9f64a49cd7494174ad9384a974a36bc55f6f1)
(k 7 13 0x2127dbfc446327888d42df727109829e2f71fa11a5b3ec6f828fb8883ed114696de2d71f6ab9fe14292c14951f6a36b88ca12829bc84a0a78a0dee07492a5339946fb061142737da1c84d5c88a4a8488d2844b622175e28345bdc929190f788bc453d0692c15160bb153c4a37db5e6a9f029c94839ae44cca8b1254d4bafb7889f1ee85a3d06a9)))))
(br 83
(br 96
(br 135
(k 7 10 0x729a31d3ec097989f44bba63a12f1d6886977a6c54cd13bc455d20daa142c5cfe2528bb943a63ad11274aa26ef4b9ec45519728e93bcd1348e50a19a9def53f4729df153d8e52322866af5454fd978a11d27f10f190f25a9ea465313e87b18c319e43ea1d4226d1974b9425dd243b463a8b)
(br 123
(k 5 7 0x8087d5a88dcdc7f50be48c8a17cbf47c87307f8d98e3a5a8446be7b1363fc743dcbe32e5)
(br 75
(k 6 10 0x3a64e9b037a6c11196cad2a7b938fb8b9fc25516464fd8984cd27689cb1d74bfc1bc18d2b334d88bbd448c7ac66669544cf6ef)
(k 7 12 0xfb0919ecf95096aef12b3e495bfc8d9f23dbbd421fee53e426e5e7cbbd6a25f1725ee50e53d65ef97dc9c7484acac3684d1b51948d2a7b5092b1ec729a23e5de9b5a84ac5ce50652848a9e67a97be5f63449696a4bcf97dc5c1f56a3e47b50bbe367f0fb978979d2b57f83d5f2a12d5de1fc3f8b53ee5ed71234bcf95084f62b2f5abbe368b))))
(k 7 11 0x879ec87a2c8e845975426bc4c12eff9981766e7f8d85d87c1487a329293346d0f82ba42350a11f2b0ba1fc8d42c6d0617435d1a85458279a4279b536214a6a349d4b41b49d92ba42334d4950a5d3dbdc20afb07dcbe37351358dc5d163c4b50878ec3c78846a1e1e8b21e970ba569caf710f4b87bb5c4be869b06945826c9e459a49e877a1965ee8d42c15a2b9))
(br 96
(k 7 9 0x8accc8abec09593c55f67f08fc56667da5c91bdc88a329690121ce98eb4411a3fc543fc45f646449cbe314f5103153fbee2e0c524e27b278b9fe2afb7c888893a3632c523e9f9330be4b907278c8309fc7b5ac75a2a3)
(br 92
(k 7 11 0x5acac82b447d8d10fd4e8f333256f720a8a9053edfb3f358fd3da5c46e0a0da25d1b3520a789f73f8a9fa414fb06f829e23f5f71b3d8fd4547ebc55a8b12e7d9e202fa2d8af10c5254befb8b88d93b3520a12f2b7892b22b3f7dbf44d62245de2c54f8202b53c4fb2523227de315041a7df613e8b78bf552464f14747bc15a2a3)
(br 98
(k 6 9 0xf11e28b344a9078a343366ea120d161068b1e28ca2282b45ee9f07f93f11969fa828549f246d3f1112b4cc4fc6e22d17d89f125454f2f93444f94d3f4d22232d3f4ca11ef92daa5e2a3)
(k 7 12 0x224a1202a9202216970e9406168b07b18c619f9ee7f50a7c1742e9a5061ed2e23b01202cd3a423a8d9f831cf48d3c4cd8dc15164044787d3d8d64948dc648dcdd07057b89e99a7bc041fe3603493d3e8529a496c67b7bc153610792a3af124a4fe6a1763b0127e1f42a27d9fa34be2568d4787ba5b5f25a7ba364767e3f3f88323a8d9ac8d8613e9fd194fc1546d1))))))))))
(br 76
(br 90
(br 107
(k 7 12 0x9b9084b9bcaf59c0445c49e02b38ebd420a952a54624623a617bc143de47094fb144487dcfca187fd2cfb9a937414fb4d90583c85161fc848f50ff338bf099fa0ea32464fd0748e42af4a9524250b07ad043593737848f53160b3f2121eaa11eec582c8c4750590c1d3ecd)
(br 87
(br 102
(k 7 11 0x21644dfe9711da18a13a4df0727e91a2a0fb9fa463ee2a672967da46564932467d99e2b2741e429512a20e8b509233dc509d291c1d369f0498e29741d5a47525448974754228218c2ba2c9f90ab4a0a54939558e89749e82a18a92310f44a2a9199c196ff8aa4727112224a13688940a5deaef)
(k 7 11 0x121285154048a90950a033d05d9ebd4405663941bd12b322d431d1ee2b60e49cc125715182f741d2a14292a3b0724a80bddf221682a1e972168492e3d58291c9c82bdc4151d8f943077283fab4a123c7c9ea0da578a9e45662a83a55decb))
(br 102
(k 7 12 0x3ed1707071235fe9715a5085091d3898a8110f8aa551f1711726e8bcd52a3fd0745c83a6c8ba6f355088a9eb1762a7c4fe4223a7ad05071125691d50a5e12285211274d5173cc3c1447a99c40c2416d0236a3e4e18a898b8ad06ea14bd062aef15227f09093a0a1315213077781092ec5ba0c55df272427aa1f171099fbdd1e22c43d5a7a9d2a91167a8a12828b1428184bbd2ecb)
(br 101
(k 7 13 0x4551d7a81ea794f68315475fe22a9ed051d84c9c84a3b070f92a454b951d22d36f702562b27848a0c54f97a83d61f170a92562b277f8f92a48b7ba3c3961e778469215063ae52a4174f905f1ce1f1d90bbdea97)
(br 93
(br 127
(k 7 11 0x13f35093d15355684a9a67a077d5642ad12e2ecf612e50958b92e2844dc04c54f89e88d4f61234d05df1509ea3e2564eef8a92714211e8d44bbe420e25091e4ac5e52f52424051a0aaa121295142e59ec1447a2e3d4c5728a120e1c45f9bb153e2b439a84a0b141b48925e82f57788909b4fa84459024fa3e031d)
(k 7 11 0x22c284958b871254a13160e9f11d8384a8b7418a91d7cbbc23b074f90120e1be4f1515a46c248393780c75de9b0254e7174f9470a1a7f2187c748aa1e89a028b90fb58454fe4bab489c741fd2e5dac895a3d05def5))
(k 4 5 0x1ee4753ec51468792e14741305def5))))))
(br 93
(br 130
(br 99
(k 7 9 0xfd1662ce6e43c59cdd0ec50a1234a907f509a2fd3e87d62c4c1fcfa44c1bc8759c3d3762c241fb3744c8f688d123d8a121454fe62c1c25d23378734f91d48cff3722a479074fc8acbd2327f353fc4d42cd)
(br 127
(br 104
(k 7 11 0x9bc7421ccda89cb2115b668fe469fa9712e1428d5393531446d450f11a7dc849bbf4469fae54fc8c5756d4681ccb69a419c767d4fa341a47d46aa643070cd4b89bc8c62c742a4fa26e839a49b4688d66c853f3f)
(k 6 10 0x25491a2a84a3484bf4454f54251ac5044cdd8a2133750b3426e53a0e9f4689b916890fe1fc8d4fa859a4ac840951f62b0146aa447d1348d1d2264854e2da9f4d9f49fa2a8ea344253d91bf542e5))
(k 7 12 0x9193e95334919f259d1c4487c96d2a871fa46a5c26e7e5995e1152251a9f2a48eb44b34389f2a489b447aacd4e27cb319a23626d14bc3c1427d728f9142e520345468f9344e58989fa6cd112368a3421da2c58e8234fe4fa8412188a34c54fb459b07)))
(br 120
(k 7 11 0x548a98b9112a58f1310744642153077cabc538a931e2622221e83c4687213e55f150d187a2e21c439fd8f1d092ab50e10ef94a811a878ea26d18784065ead1154c523474fb1363bf488a420959aa7c44e7e3f44fe6f354fb461e12b433460e25c6892a2564a9f8b9294443a6234547483a22a1c948893f87cd44be2687bf58ecd)
(br 125
(br 102
(k 6 10 0x142ff11b0705703b8aa1d075790723d42950a12042848d8aa551e2052f17097889fad11fa2b4a184839a862a11e87bf42f92b091424ac56820de3f92547ab622c7)
(br 126
(k 5 8 0x7284ad056639488a563e26b1b97abc439093d4872566a68c3c29f2743d0ec7)
(br 86
(k 7 12 0x84b1c3e64e444f957857accc708763a0ef984c943e64e10ec7848a923e2ce4f351668f911838aca4695246b393c842552393be55e21c2034546c842428746aa43c810d0f0146a55ff150acc854105d90a4a7cc1d5e20f6d0d335283157f8aca543e4e643b1c48523a0c1c9a897a0bfe12e526a8f84acd61e12a50642a78b88bca53511a22c95a086d2b6e59ac85fef5)
(k 7 12 0x11b1520e12a8d1664cc3fc9df33d63c249a92384822e33cd51a9f8abfc12a8d1f307578e93444d5a28d4f45051a4d44fb167b157f8286827d0ff31d8a8d84b9424f171661ff21183174a92772d048fa2ef910a0daaf4acd44fb167a3fc4f9275392f171234a9fe4f94e2429f2562e455cb411318793d8b854c3cff45e433523e1bc4ac8ca78bbe51af5))))
(br 135
(br 122
(k 7 12 0x8d45c5088a9128729d1a8ba543358a236429f15e2a936629fab30fa2859a182571663692a8f0f2a7a38731fc2ba3c3ca9c46863aca5c5091a9f2e8cd212458cd2b47d3cd746d2d62347dadc84deef2868b9214f91721c971faa75984fcde56cbb2177c7448d3f12ab32469f96651a0853a7c952cc45d1a4bcfe420b3569e421d528d08d1fd3ecd988a74fc66dc427d9a7f16695508b32558335)
(br 126
(k 7 10 0x18ead10e89b444f840bbd5ecd0cd77844a623ea1ccd6381ff159ec44c14a913182ff33466c44a48cdaac74336aa26ccd182879acc5a28d0d13bcd6263353443eb1e263fcaf26b094a84d6628a92eef31d9aa1)
(br 102
(k 7 9 0x49425cc56898f1d0c727ad1495353c95f1108d2852a2bca114240a5dde25ca16388911a950a244b14292c58ea6aa14fc2423c7f508ff4b843a7c83a2e4792e4fbbcf22844a94212a8d286429f0f215c4fa3b07508634d4814bbbd5f15)
(br 98
(k 6 8 0x4449389abbcc78989f7fc5425460967414467a31c9f09f9896660a1e6b092262cd1e1e4a11668f639154bca13a53e2bac734483a2a1fd129f0e963acd0f1d)
(k 7 10 0x90abc639662229a9ecf3090a19a83f9de379ff55908ef4d43c90eaeb4450c4bcdceb218889b136b331cd174c7444dde59843c4c4d90f1d0a943bfd1618f133fe7e23b4311a9511d908a11432bc866a1b5352548ec8622ef26a1bc879386f21e3ab32a55f15)))))
(br 145
(br 70
(k 7 12 0x212e5116728e5688689f472a555239472b452eff0a9345fe152f58ba9c4a883b34f51fa7aaa423f155692a47deaf91074ab94c60878fab4a10ae9545abc2563e7c9a211d7fb45ca12b1f7a8e54247f90f17213076287aa243d5123d5424258a1371168cdc3fd178ab2c485178a907848d188a559a9f22a0fa4458a878e8e513e9584915394fd3143e942629fe2634489254255fa8aa859ac7)
(br 80
(k 7 13 0x68b343e47f0f6ff7aa9c3a4953f844dca7f3e87e862c76127f66b1c8e81363e9c537315ff1d7284abfdfa27b1723a629faff7a883c8515424fd22ef566a7c7c96624eb38a87ca55fa24f2124ef90f993a55ea1ea41d2b216687ea55caaf)
(k 6 11 0x899fed13eb943fda2fd15e0be6894172bfc4563eaf9a93f3fc2026359abc505fe18d5ee59383a612c707d639fee53f87ca271f1a2ff31dfaad09f44849612afa7ec75687fbf5a2cd)))
(k 7 10 0x1cd3d20e18e45d3e4bcd612cd07d7f84b9f53584b94669351de9ac9e1213137b1e267fbf445dfe22f414d4ff25dde19b171218bbfd3ef50318dee55387e9ca7d0c537b358e3149b3d484b35de1cc779faf526c3161283b353e334c50c172a9c779ca66a5c335fa12f634fdea3bcfd728cd62a7dff1d))))))
(br 89
(br 98
(k 6 13 0x454859372712748c91bf4395493bc95a3cf6829ac249abd477845a1dee216215168763c74879ee1a2a4a450963c143d5464541f67e21e1e37c258efb)
(br 104
(k 6 9 0x21efd39421efd395057ba6c72a0a24ee58783c94543b1de23941170f72a1d2f1d1114b80df4b3de0f257892746d1d11d4d636f17e91f13e37c6e0ad7)
(br 96
(k 6 10 0x4b848d5e6ba846394113d556832757bed2afd0af4a824e7d909238a9faaf2925395f1d50b941367d474fd578a5bbd2e1faaf7d87ea2c7da9c1f685a2afda0a3aaf09390efda0a1642d178ea5e1ef5)
(br 86
(k 7 8 0xfd6b95e4d4e54550ea10974884bc251d4384554287116859bd5f0f08f4894f2130f4385723c2562a6f1351a64e8757bec2544389537c5488921a09277cc955e41c57c44fd6b83c9ec8710f43bf41e55e43c2e3af1)
(k 7 10 0x35e16549092024bd0185952af24a0df0185b5d3b050a34b897a1e4bddea12550e4143c497c5443c9d0950a555e47485a5446d43053c5aefd0912be4a49dd22550f3bc879de8ea1c849fa1bd233e8ef8eabd42e5)))))
(br 96
(br 87
(k 7 10 0x1f27d224779f243e6a3e451a26c78aa84809414f50150915878d749c1474193b1df6951f61424bd05de0f99193d1f4fda0a847e893cf5f2fb4abd44a8f58787ebd449e7a4551a7ea55f6093db51a2467d9ec8448d413ec547abf421ccb91c7542e5)
(k 7 12 0x18f094f463c746892a1bd8efd3d4e5212346223e493c5dea345fa22a8890937b1412a6f939aefd63bec1a28325c7d99426e87ca43ea1341213355086bb1df6957e8fb1273f5f64acfd0fe879fb3550a54236919fd4212f31c9c8b9fdf6f924e7e92e26d4187bbdea3fc7ea3a7a94223b3d03fc5497a0bd4fb0f087a567a7f87cc9dea7ebedcaa7))
(br 98
(k 7 12 0x22c7cb447d87b9fc9ba2d429f1161428b19b0f4fb2c1bc668e69f41e1222684a3a737c85f45513226849cc8aa1c8ab34458e60e68735c39b35429f918398c65b27c8aa2e1e1f21cc9f7491543c241cd0ed70decd7db1c13ef931c6698f0f1fe7b8f92743ebf491a2acd63c1506a9)
(br 99
(br 86
(br 120
(br 142
(k 7 11 0x43d139fb446d3e47e9d48987ca2e2e8a91546887335fa19b3f4de176b2163a90b1bcf619a6b9d52e12757c862b592028a874c551a45501938af1a2871a2cd7ec8c10e91abe863e51e1ec8b6b92312757c55d311)
(k 7 11 0x874bc4794124ef93ec4c2a60e2a690c1e82889277cabc8992122c7b8392b22c909ee7b88b5c7c90e4a9ae1f46890f313e51189bf47489112f43a2e262867f25493a1c3a55222345257594a92f43c88ab327909277c9cc909f221646d152a8b57c548890b20e85ca4748714ac468a43d134a5117e8fd22687d0422a4ea1c464acd))
(br 125
(br 102
(k 5 7 0x2464fe4afd1064ac5443dfa0ed0f14343848ada862b350795791e43d064552523c8ac3d2f11)
(k 7 12 0x7cc951512e9389aa549a9557cc84e643d2743825d279aa1c48ce6957e843a5c909d23a52243c9cac9073e67a27d2724707282a1a6b0f9092349d35749cdca3a4878ac24728873a442cca46a562a4d5233e44a9d3152628ac3cac8f99292172c1ce6af0979a9218894b22249cdf217c9272630b0f71b445fad7))
(br 135
(k 7 11 0x21642ce6ad92b090cb4460e4a62649c4460e1ee467321621729ada5e12e5073988870f6f725612285310b645d0626fd04d50f31578af5045792ecb25e46a2e2715141262889edfa0f7414464a4451b42ccb12e2391e989ee6a32c7b07365abe2acd222748ef197271d23a487329bc7495e43c46aa24491bf4d14464a48c3c90f314be6a2269724443a2c9aa4242c8b0bacb50abe2b1d)
(br 145
(k 7 12 0x11142457c9c24f5557545888e9849cc2be62344fafd15e3e9d2e513d3e92a439d3150cd4e943554e9849ca35ce91fa84a22cdaf8909d30912588b34d74f874c2513212cd35e7e44ccd77a5c2bc1f4d74b873579d63a1093995e757e90915f0115e43bf42827f27e12504d17eb366a1f290c4c8990e13f3574c25ca1f4cd29e979de872864d51644d0197a4e3348777abe2aa1)
(k 6 8 0x25244df2fd021cca6faac744f8651f24bc750e2127310efd6b8114ff093f59b351f241c9707337be47c85b224f943cd612e5)))))
(br 87
(br 102
(k 7 11 0x4561e7d9e248e0a7d088c559641de2455f6e92225045251165c54e987874c8424749127a49be2b4120f117d874c1de29522a8ea6a918a4c544abf5250a346cd5f621f2547487cd5e2891fa21e89038a5613239a89aa828586f2b29a9cd970f1433f5274f52a2da7113490a566afb8a92310b8987fa4c5485c1e0aa1)
(k 7 13 0x1e228c957d93510e51c544d49da27418aa5542fd12308acd523899233e9498ecbc44df283a46d7508549f49aa1654c04e94e8549fb2311a11a36cd489c2c89bf5431541d2b05127748a0c54958f993c245b6428289adb62a1bcadcd52384a348392748e128a93d7c92148d1522683c2e0a7d24e44d3d91bf4468da8788791a7a24f0f74c7542e5))
(k 7 11 0x4693a23c46db4fb0511e3c5051b498be4973e8fb6bbf4889d2444ef388fa22a7d2551a1064792b252824bba425c7b6892afd2824b91b1587821f41929fa496225044aa362a8f7d883a464b9f41d5067d92325cfa2230747b460acd)))
(br 101
(br 87
(br 130
(k 6 8 0x74aa47f89f4849eb961f2313e5499a29ca94a9134f51f72c545087d4e92a1334fa859a0fa8ea85cb071ea4747d2543deda1ef6d4f4fa8ea3542f9)
(br 120
(k 6 9 0x2864f92a12e98975527c89527c9192188aa44c47b9f552f99287bbe63aad11126b0f41d3e4953541d2acd)
(br 135
(k 7 11 0x13509777a431113e77c7425d52778a922c9512e9f90c548aa0e5081f5438aa349892e50cd53e12a4bc55524949726aa112a2629f3c8a927d2e20e6327c3f92a5750c55decd048e868d4764211a4bc8493a46485234692ecd475de12f3f0cd23c8c468f22a4aba7d9b319abd4899ee748953d488ba51a2472707dacc550947542e5)
(k 7 9 0x13ead3d4cd1ea9eb948991166aa41278894c4396d5a66bbc25e42939433bc5492b278a821c9577c55ea24f1120f493d5ca444f566a343bd2e939433bd278a93524e77c559a226f94543ec7493c25caa1))))
(k 7 11 0x9b4f90e8b115458cd4f8cd115779cb271f272bdcfea119a538889f3250f945c75eef1116729de0d13c9cc3e9fd4e1ea1e62aff1153ca6c3fe7e44a0ecd1154da2d3f0f2123bd9a4849ac25ca1ea66a271721272c1c9fc9c21e3a0f3017a99aef919134551d1a2cd789134244f9a31d227152264d54122c9f84b942a62607f9ab9454c9c72a3642f5050d0612689115485f4fb361e97))
(br 119
(k 6 9 0x22e82f508b8aab44552a25433a6dea8d093d5445d262a4551b22ca0a6deaa10f5a0a2a8d8f526b15859261237ad044fc543e92a8d4d8a0bd485c543f9ea205230ff358aa6d430f)
(br 84
(k 5 7 0x7d12390a229511e42c45c8c21ce288bec4551192d055a97)
(br 79
(k 6 9 0x10b097485e2ad28483a469508941de2a31e23c51220f0550a2c918f5284449317a943494943de3e958791535d0720ef120f230a1ab846a552583c3e429b)
(k 7 11 0x2aaa091afb09735deb050ad4b89fa5dae83bc47fa0e6b88fa5e11d25d0e0e50d076bc169289a84455f635c88bc42ba847b9ae8d9186ba4e1464dc9e7f412468395b48d0737bc4839071129b878939ff151fe9acfd077d8fb50e468d2468389abed238aa864295)))))))))))
(br 90
(br 93
(br 127
(br 130
(k 6 9 0x234b98cc8c4d67a4bc3d846c850b238ca9c1f69519aa190a3a3953309b33cfe4737232335424a972971a22a468d45ca0a734b443e9427f26c3ea02534a6db572a90d21a4813e94146c664307)
(k 7 12 0x2e4d13a4c54641f7155498a8c8d128496a54c50e22eae42e4c58ab366a8108cc7d2a3451947915629154650124890bd462c250107a9f5de62c54ba18a8aa321c5eb1739445573211cad19485392a2025138c8c5ca5c0db194a89b8091f3ecb09c57262c566a8d1366888d139544e31f5c88c9c4d14784866eef09777bd519038946423bd03010f22eb44fa33477975424dc72c1d8b1d))
(br 102
(k 6 11 0x475094545992f0f0314b3409434f8a9ea1a2751a28d13d4a9722cd1577a06122468d80c5c2e51a3163a4744d98b0509b908339f46b68a36461fcc511a62c145c9421df1562c750307)
(br 122
(k 5 8 0x8291b0f45c073b5a3439be62e21f1d22e45e5af97797402e8e29539a362f23)
(k 7 11 0x14f0f41c48d4e4b89bc751525cf97788ca7a8148c919014f62a7c9ce2e4a4689cb1d3e43e58a469cc8e84dc851b231f64f52d2352a4753d5092927a51c74fa8183c2413b83c55092761df092ecd502121a68b0a433538c551a1526291a26c72cee47078282ea03170970699ec84793888d25cbb0f11a43d219186728c3990f7798a5d1de6294c909467110f7798a5f40c1e3ab9))))
(br 102
(br 107
(k 7 12 0x40491c248bc541fe85ba642789a23c484b451a07b84a2b432a4c51eb0b40ca47885c98a818a9371a28d10a929424dd23689728184cd4909e25084de370b23572139175031562812e5cab4ea1fd0246c25a214285a048d80c742e89b9190b408f52e4a12460b99f9ac8f1ed02c59587d284174815cc2c9b9085088f1ed02c50c54091ab99a897102a30819286b1ec42a6e46f716691c6da305)
(k 7 14 0x4dc3c5c943051372310b90850a431f9a935475df1511a629362b4e99abdc4691d778ef1071f85a5c4063a828ef0ad9f8e9494ba40c2c5691d2b6469b90c1c3a4b99090968885172629a215e7bab602758e84d9724bc3c4d98a91c1c3f98a10a3ab44b94dbde0a1019bbbc476361e24f505a0c6d8a85c3cb19fc9720e4ee1677a8c4158af70ef3de3643c970cf0785abd02b3))
(br 104
(br 107
(k 7 11 0x10b4264a96ca445c9f9ef0114648cbb0940884bdc84a5d1b3514b809e29981ce97092462ec0636202839ad2e25c25e7e46c050751c7442881175e23c4788850fa2ebc5667f157919ce362cc9f9673503face3684a054608342d341fd02b312540c1c4688d26eba1ecc24f48d26d0b237b869474398fe42491902f78c9f52d11f9aa467fa352f05)
(k 6 10 0x2361ea7246839f211b233e5361470720b0f20af726d670911b4250f3dc50def059188b8380d697829f4828978ea0566b923a2468b8289ec161e08b1169b91c15eeff))
(br 98
(br 107
(k 7 11 0x51c5422a8b4f50222a8b2bc78cf4ba454f14a8f122aff51ca42be5e519237bc744fe2e8492f0fe57a541c45146a8e2b351e21ccaf22e2a3dd3f05d4a88b2bd0315ac9fe1e23dbde463dc1ee3e1e27b8dcfc5794b3c5ef2305195e5d4a88b0832eabd0228d092e45ca127146c566b05)
(k 7 11 0x3ecbe77a05ea41482a0572671ea1ea4563a815c882a3a9a99d370f1ea5ca8c2057247536f71fe102953a5058786f24c82a3a813bc8eb94949059183ebc48192a3af9838839671d20e1c48159c1482bc447d2b82a4a2863a84be5eeaf))
(br 130
(k 7 10 0x2465353d475032b03da5cba27e7d27f1d40c841f65690845c85fe1664b974472527140c6490859abc90a5cba12e5d40c2c8a9fe9186b4ba3428caf2129fa5cba1ec974fc4584d4b9259f9c53a1448b0f1454beaf0d69fa5d1b35)
(k 6 10 0x4a48c9218595242ca9116368d6519c5023a54146c5414145ab62a4947128c5d4085d0a24b95e45ba51b3510212e405173f116639a840c2533256f78c890d2e1615e4b97480bdd1b1d))))))
(br 98
(br 70
(br 93
(br 136
(k 6 9 0x893fc7788787844cddfe3948aa3a96dc60f4b18e8ba4631c7fc5e2a424ff3be0e26c55e3e83abd097ccf48489bcd5ff051379a90f48c35cdcff0859193787a1e2ecd)
(br 127
(k 6 8 0x212425f63edca225a2870fb0ced182889728388ce8984cdc8a9464b50921ea0c567a283152470966c5c282fb8a9411a31d84a0b07)
(k 7 11 0x3c44254594bec3363b0f10f9b90f63a2e6f27621f154159a26f070ba66c3c999a3058ea04829157d9de415092127dc558e15e43a24978d14259a3450f3110f158783ed123ee2a878bcd4309171a8cd2483e90983cec424c245a1c638f13e4e54260e7323e3ba0eaf2e887212cd4289495f153d483c747a95ef9424e323)))
(br 87
(br 125
(k 7 9 0x8fa5e7f9cc43cff8a87fa1f159a9f28708b3d62a0bb05212e922c4d62aa39fb1c919057c88309e7125495a6aa38a9233e65e2470508b126718286126a7151c567ed72523a51644546465157292944545425f307)
(br 69
(k 7 10 0x3c47bc3c72c44524717bc8c50612829318890f4452339905669b4445de3690507d658e32f10e74c3d8e3349aa8c2e8e3056bc544bd8e23e95c15ae475091e3117bbe49f92f4cc96cfcde4643965b1d25b11a58e923a5d0e265b94ef878f93be4707)
(br 132
(k 5 8 0x1de7ba24f92464d5236b9de127494d61f1b21e639af0b0cd8795a9b)
(k 7 13 0xf14561f2923625315958939fa47051158290578be4879de839af111117c93635c8aa5a3c67f078584b61ec71154b52a82c1d9620a7cc6c4be2a828738790778c2c41482c3c91c54c2cb1e2394c2ad20ee91de45523729237cc44fb4120a8790f3e6224649aa227fc16564d9054442550537c544560e7ca22829848a9234d60a88b359733))))
(k 7 10 0x10e8b0fb9aa46888a321c37a22919ce121d26f4d5eac70736388897d16425117b883a134b4dc8da12226228abed46d713a0f53a67f17669113c48ba0e43c551626a7b9cc8a9e27ba0a8b6b8671e28ab2c7d9113ee961bd9a9d1e246e2a848cb3789aa2ae97d9b4454fa7d88397494a6a4164671849cc838a2c4491c15e22671120e67668e93343368a97d3c91a228720ad78aa2d8eb9)))
(br 80
(br 124
(k 7 10 0x8489aa46ad43b1c84936bb18e4dd167b84dcba8b3dd52d720a31cd77d8f7254de2b44392a71918f547438a2cfb4087aa3b0512a419bc4adae91c242471d30835e2b1d3c5239ea2c254e622ad7458d741becbaaf)
(br 130
(k 7 11 0xcd0e635d160a3150e645c1d8eb9107658439c491a0ecb288cb0da38a2cfb40881254858f7958c735df68318e83b2c9f87bcae46066cd559a4b5e2a83a2cbaaf0f5879fe0fb3686744bfe6e19ad18385c9233b20e919cd8ebb)
(k 7 10 0x35c96c2497bd435df684bf42ea2e68891b1caf438b92bdef1d1ea2bc36ae48ba1ecd8a8bb22a7eb5c7dabc22c639aefb7eae4173156395ef51ea1ed237e88b177178ab365222c17516af0ba4e45d26efd66aee3a81)))
(br 65
(br 87
(br 124
(k 5 7 0xc727ed70aba1e3e6b9eef113355d0e6392327f1f6b92547c84cadef05)
(br 130
(k 6 9 0x3dcd71ef2b11fab9ee6b957638f795c8c879fe3ed0e6b853d970f63c543eeb23ed02549fe204a0c6caca472b2461c62afb638495419a9412e9031b2468abedaf3f)
(k 7 10 0x1311c4f11ee8c8715693a3a430d043a8bb1944c74454ff948cd3dce98e8e93343e9165da085d1fe8790f27ec78aba5f647c9ac3cf735de243cff0fa5d8ca047d9fe2a61e426ae21f353bd0e254cd3a58e27a66cd5ae24a8ca63352628cb95ef11)))
(k 7 10 0x10f3dc879e222a871ce127a834c3d1166b1c7a9fe668813e440c141974f88881444d182b358e1ee811155199a7bc447bbe5aea922e22c22af18b8cd2766aa36b91d11d8791d8ca04668955188139952144a945cda48d3b110a92767e0a27d27e818a83ea2ca7aa49d91c158eb9))
(br 130
(k 7 13 0x19a7fcdd0735cf731c95274911021ae9322ce217d4929271489491ef250fd459c4cb4488abfc789f3073dc9f83b9d996c713638b5d2aaf1220849749f99dfe899b92f43d3763aec7fa1e2ce6e27aaf28c8b8391522b356b8897b8575e27d09d3da548389d1d27d28a44668ce2ec7327e7b3ea058eb9)
(k 7 10 0xbb2bc7a97257b1cd712a2ccbb2bdd28121e5d9075784e9fab9638af6bc4415ac78488489d518a5d052b0757884b1caf6bbe46b859c3d9a0b387a0ecd35c2560e254cd40abe523dca7a568b89d9aae44960e21eb39a8bb8bb3412a66ae58e3355e7bb5e2209528a9f87da5c960e445eeaf18e7b9254451557b5df2f1)))))
(br 92
(br 130
(br 70
(br 75
(k 7 11 0x4990f4fcd620f454589f9ac838d6fb2eb1c849090f74fe56d13591512948e6f094fdf626e9f89fa4cff4465647d3f9a9c516d7058e43118390747cba1099bcd48893368bf49a975febb23a41e8a41d1f0f59ac3e820d66f21e5314588a2e662670743da2cb)
(br 131
(k 6 9 0x93174ff22a4666622d261f645d25199186ba2c53e66fb88b1c4ce224454129c5dbee8a504a78e88b07ddb51933aedff210fb399961fecb1e2714585d27690c4427e6790bfd76d1)
(k 7 10 0xa73dc9f8d17bb5c8f9ee3edaeaf09d419163ece6c70f7958bb2bca735e6a3a453d24fb26684c658e0f2c70babb1fe8b18e3dd1b6b9cc6389b5387eaedfe676894419c719187d99e2253ca78788b2bc29ccebb7f89aa7e8b0934d4e2af6b87322c45b2c48cfb9fa1e6763c541a2cb879ee24c9b32c49b5d5e43c0f25d43899a13350fd99b44a6a232133bfd7689)))
(br 102
(br 84
(k 6 10 0xd68fa049d246a6916123639ef55689d41a2cb838f67d07d2ea841a64a2e867125ac92149646889fe689a44864a9f974fa97)
(k 7 13 0x15e285764bbfcc735c2125db892524a9324a6f908849752508b2bc87a5d0792c84839ae4958e5540846d0fa0a4a79107639ae6f68835942c715e4bb5e6b0b025e8681284d78486ba0491928892929127e3dd66796884d5a28918e6b92b35e12998d79286bc954968a04aa1e2510de4ba0492b1c31cf7919fe35e2220c9740cac23e95d3622d13ebf41ed021353799cea9b))
(br 78
(k 7 11 0xf10174bf4b6398c7d8fa538f1289c463a3285952388c735d1942c889e2fd2e848d078c9fa54b1c3c66ad728a0c3f67e1f7193f6463ed0b8390b4d42bcc79a9c4489e2fd6b9bc2a47132e6643c48d359fa42d7928d7222fd7d8fd2a465892c44e37b2881c5af250e26bc24839359f8fd6bbecba97)
(br 74
(k 7 12 0x970972eabc57b5c1febb3e8ba2846f06f20c7b639767d0fb2858e5d2ac646395e4b820c6f83abc40b1c973ec2c9b0de4192e998d731df648d331af25788831ae7fa5da2454b31ae2927b639bc2aa8431cd751a0c578f79da5d021ae9fa8caf1a248a7e2be46599bc59a8457a76246126b8d731a5cbafd)
(k 6 9 0x1368c9bc8328437a822ed4231cbb68c744b91548d6d548f710249c1c0f7075d8870f65d63c8e3226f0f41c9b91d83b1e16564ff18f3f1fe23251509221ef1968c8dfa7d)))))
(br 70
(br 122
(k 7 10 0x42426e830f0ef45d198a95e267174b8669d24bc5c8a92e25cf274a2e1ecb22e80825e6b0f2028fc8e7a43c2028499c5d8bc8d9a1f691974879f67190aec485174be32455211d2456431d12e485419fcd61e3a44fd174ba832113f90cd5f6c7)
(br 138
(k 7 10 0xc735e233d13b4b9166b9e4779fe22cef8892343c45a9cfb9aa1c948cb999f69512343c4a9bd174b891d152f458919f6af1e27da5c24d1178a2dae3c5350e645c8c399171163ab44b9161de9731c809d288c5d963fcef222c718e77d05091d2a4c5cce067a0890d04fa3a5118bb2e1ecd)
(k 7 10 0x68b5e46730f268bc487a429721e20268d56464050912b346464bc452a3c44849ec5c46cf733b464711a292118e8b93145cd187bc48f9ae8b9174c61f110e94a9af099ab3488885a3e46daef1087334a61a33197c3c6b93f4c4d797bec9e933424d166829cbabb1a2c797c8e6a4045798f3f25c80a13230fb4b8bb50ca43ed2e18f2b91c452afd)))
(br 136
(k 7 14 0x1e4fb3c66a26ec71ae48d8ef115e4552363a0c3dcc791a2a790d77d879688671e519408ba974abf442c57a967ba42a992a6a2be2a137254d5153c92152c4aa9652cf2fd0f21165163c55f6254aaa8242d2b251353cc552e2167578ab44a9255484d95263a6a689214d42be4aa94bd04455fa166959a9e61e42cfd0b34acd5e2cd)
(br 142
(k 7 11 0xad26c297193e86d668c722aaf56a0c809a23f53a4050f10f7ec94a0c555a22e8798e9d7a8a0a743be8243cf78c9f5ca9707ecd53af108328642dd2970fd63976a11fa3bd0b1df414b82ed467ba5e323f474aed427d7287ec8c7ec3c5061f251fa5051787c559a8109b4643459a8c82eb34ad778ad4d9e61e10f4d90f45cc785b340dec785ab5e215e42d8e1d2815db954275)
(br 64
(k 7 11 0x212973ec7d9e47d9ff1922a63859955764ba847fa12424d1879f63ed0950cd42e8509597db1dfaf50a93f51941836d3463bf5f629aef3f4749766d15277a167ea327d4b843d0945d2e1fefb5d88ca1f3d25efd639b66ae51157e9154266a1df150da2ea46f52168b9ea8a845c8dfa2465d254d784cd5423f47ec942ce4b1515e1ad8e14165a16f52552e3d47ac94b89a2fd3c8f53f50950cd61ecd)
(k 4 6 0x284fb079878c77db94455f6ad0779e62acd))))))
(br 93
(br 102
(br 80
(k 7 11 0xfd1d2809de3f4a9c2477aac747ea544d9fa1748ec3ddf152123bc958790926c8798e9bbf67b351233fe3a4a9237a8ef45c83bfc8b8de7fc3d238a81ce2ea0bd491bf50922eff2ae1cd8e1ce2f159aa3465826eb226e6b3787891cdd8e11b3311ad183883a349bcd44b891bf66e83b45ff05)
(k 7 10 0x223251df153d44462e689fa4b5de971faf118e0de4bc7d0f26cfd68c14455de21281344f19a88bd0c87cd622244f1212d112d779097ea0445c8fb466a345fb114ba541eacb3e883c15a2454fd2123461f350d13f61eff1fa3d5018b8fd848fd688f53f4d165c8c4ba0e4258e48e2e8092d23e9768c452a8d))
(br 80
(br 122
(k 7 9 0x174ff2467fbf42e95e3ed6445cff968ef09b7fcde3b2109bc75fee90ba22e779752af9117b89379a9f21cc578e65d909231b47da46f94aa349b84b9763e26c5d48c4acd61e48d0f4cca09f6236663ee472126e11b37a09377dcfdff05)
(k 7 11 0x84935455fe8d0af22aff9797426b0f18f23849357fa548381372ea44a791a363a4dc4684babd2b0f84891b44578aa8c9fa952461b423a7d33a266e538d113f8ec860e8d7fc143bc7ea55023a4fd3a9052551a3bd1720b230e98e8fd4fe0a813e8485053a647074d882c7c3389591c1d5e4248aa424aa340e28d9b8f226dd31d23e4b9155383e91a4754f5183833a6ca89fa7d9bc15fee5))
(k 7 11 0x26e1f053f443e0a43d1f7ea5c41cba91a2244483c8dca3e5237ea343e92e0cf334fd0941c97469ca23e977ebfc224d17284068a89828d111268b94538fa29c8929a9f9f60210132cfb071113ea25a3057f9230a782bfdeaa9)))
(br 99
(br 86
(br 136
(k 7 12 0x4b9e33743c46a2a32cfb42d17092d0df62553785c3d2e254348fb38a0c859073e5f67912d2292a2b2fd3aa5c25cf99aa8a728611f6718aa34e7091e23c492bee0e0e245a35250f2cb1f674a0c39a561eaf1fa5490b49535216953c81a65b0710b2a65b370fd4ac3d2e1e5e2cd03892a92cb485cdd2e26684a7a41e432512a50d2e46c55f60aa8ea34a93f5e2d7)
(br 124
(k 7 11 0x4243c9e2d77dc94509e2424286b2d77dc541c612e521650892a2b59117a1c85f6f522a22aa139842e2afb24a8abc55e1428d42dea216a122af112192a2afb6b9bc25ef51ae84cdd4246d1553d3b22aaf07384cdc85a2ad77dcd44567a4688ab2c8b3ed5e3ec8d242e58487d9edaf23)
(br 70
(k 7 10 0x11d1f643e3a3ee1222ca13c4fb6bc54878e63eca0c3d2e3ec486830f8abd47e898d062a6b929252e5456123ec4ba2b417a88aa84d122a6bbc63a6f0d77e90f8e845d2efb12a97c3dea2249f9213465a2561e1ae2e978490943c14645cfd5e57d4f4fdaefb8acd48a9ae1cc5255e8b32e3a2bc7d9cca2a2e1323)
(k 7 10 0x7e8f3091fa3cb347e9ea41d0b6b9353f50f0e32d84a5c8a8871cd2e579150defd6b884a5d152a48a92f217abec849ae424d77e88a8834bbedeaa121643d1548dfaf11fa56cf22167ed147f24248e8268b5d2e2bc7342c6b32d422035d345232029bc2de24d443b44345fa8324280a1e1facb918406133745d0f9a93568a5cd31d))))
(br 84
(k 7 10 0xa11123e90665a3422a88cad0b46c4fd46fb7eb5c7d8972849fa6afb408518a1c5e42fb7c89d0f94fd064b9f60a1053a5061967d35a0453a4d1af50fa688919f59611a32e0a7d4b9231d27a9a30f07568c447a8813e8751f5a3054180facb8aa342e85d3e90768c1542cd)
(k 7 12 0x20a3c843d967dbf50642c3eb2cfb46a54414de468957d9961059c99b1b07d3361ecb1053d4fd9c88cc1c9efb41a74426161f29fa0f0521e9fbd474b9483a55f619a7a9747a8710c25d8a85d66c6c2988d3f414e7ef52ebed061743e4e2e51157488c9af0522af52ea3422a82d24bacd4588ea344abf44165e185158788ec160ee50859bd238a90b4250f9a90782b3596a1)))
(br 101
(br 87
(br 131
(k 6 10 0x12e3bca943c7cbc64a3be2aad07fa35421f53b050fa5484bc4490a228d568f9474454fa8ec1542e505692b11234494fa50c164223b0f48ddecd)
(br 75
(k 7 9 0x4a99b094450b4644cd1109ed666715b3c8c8aa2282a4a4450599866bf5110a92366705298a1222ad22282b35171f1ea66a662b4a184877cf51105da0b94fa3347492a2a59b11153051417a99a8d298729eaa92b5170f)
(k 6 11 0x91bbc66845ab4cd8a89a88b77c54fd212e5509e2212ff828a91154a93544b361f67106789423d4e5335023fc3d59b0f21e1fb4191a6a1de45d05ff15469f212384c3c274a184bfe0b57)))
(k 7 10 0x7f8839e5364550e668ff3344550ef95087c99b0778a2c53cfe0be8d7a83cc448a9217a853c545f45a35fe47441cf31123422a8d97a2d3644488c1d9b0f1fa405dea5a7e8783cbbc3a8e5256230f1de878491743dea4c4f134468887d0501344d31d1a28b96387c459a97))
(br 102
(br 87
(k 7 12 0x47535444a910288a5488ab48883cc455a8b0de22dfe4566a22a7a97502a108d6b8a1222ad458ad4dc8c9a9d23a4fda09358884acd44d6aea0bbcf24f5421fa749ea891d2954687aa220a19abd61357858505114aa3490a8225622ad4dc3c1faad3a8a19a880a1e8889785d052a12a8126a4dc464af1216548a97a8b32a60229e99c0454c95121ff011ae112598ec8f92b6ba0e8ba49754305)
(k 7 12 0x2b43f50295033a5503351d2569251d5a31d04db448515b359b93592892cd52b11088c95013e82ec3c174fe4dbdda22030735cdf051051fb254d4958789b7b84d53a2052b0f37bc442cef2164d9fca48679bc161e4748ba133512b8489aa147e975a3057ba84b190e4d4fd6b90743cef20a7eb5e964d49fbf5073be7621c77cec8493792b5e1697))
(k 6 9 0x4247bb5c0fb0f84a3ae512228c976ba744b84461e792847da5e123c4871e2f74d8f728cf12227ea5daead))))))))))))
(br 124
(br 85
(br 101
(br 123
(br 82
(k 7 10 0x16b1d3f47ec948fa4a9513d8e91d212fd57a8482a5a2d4af21442a228d1035a92e42a6cef8ec043be1211f84bf4ef4b85b1253c9fa6f538a329c378f2444b29796ab41fb1f1fb1345e724f4fd95888a5d5a2969c95930abc40a5e3ac5)
(br 87
(k 7 9 0x80c142a64a4ae1247d25425fa514a925a445532525b0986a548e8958889528626e51ca8e89b3be4a4b52a86895c9426c8d0b31da5cbe02b524a445093fe3e28333153259c92144c5ac347ec265644dca1093bd55052848d11a40ad63ac5)
(br 127
(k 7 9 0xd32a429c95c252afd12d4d88190aa7257099a88512a4fd2b10f4b27c25faad09b1374d2b5018e856d2c9da5e0c27f1de969b86ad45684c9fc9b87797ad63a21a84cac42499a5c7495a3a8f3490945d0ec5)
(br 77
(k 7 11 0x1291ca62c448689bc952d56c2480a4a2045698a5a9be671d10d0ef96ab61212d369bcc50deb58ec7c4756a6286f23a7f7284394e4f13d39481c452e6f2227f56c4c4251d25a7298b11a791e42437c367e16a7f15a7293c630c52b4e53f8b52b4e537cfe2610d506728eb1413e124949978ab4569358ead63f3b15a4458a2d61a0f1215de81ab43fb14564b1a96938694b80862d650181ad63b2f)
(k 6 9 0xe52b4c51823f4ef5687713cd311240c9482c5d8b1d11d628256a6fd3147ecb48bbbd5b090d38484e4f19289dc9612ef5684949556c24438ad3786129c569bebf137e8469527ec4dca91)))))
(br 127
(br 105
(k 6 9 0x7f27c4a98a6896a12ab51a29f9b99c4c9a2247015a9093445ace6ae344f523ab50992d63ac59b9dc62848dfa9523aa510a9b8a52163ac58484abf5a287051b153e3150f17)
(br 129
(k 7 10 0x47428c91569eabf14356825433c4d4f2b7e8b514e4ad43244cead15ac17ad042128728ca19fc8494e6899d5a1b44c94e8d2d43c8cead305ea45d096281a49133ab43f8ad284cea722a2b4c143b45fb37)
(k 7 11 0x15a6296b5702263b095058a5a91d18afd529dc3f43bcb2ad1fa0ca4f56b143155b5784a1c4555a9688eb167f170fd529153f58a0a53bc553223a7ea949b89e9fb55abb161248d15295a21394791a45486ce52a6712d08926603159f92d26a46c06960b34b3449ccc48eb166e4b496a1b39ab9dd6aaf)))
(br 119
(k 7 11 0x4f52156c244252aa514a18286c8dea14a88ab42955b2b84d2c25d5a8e88fa168b97c17e128e91d3bd8d4a4550925b0b45dea4250ea3096c25ea528a518280a1af512e43c764618b092962ed302965b4b12a9784862cd49ba962a2944266ec588886cec5296b1d18a5a88752c263e242971e23d49aad428e4aa596d5c96cde1623a7718a9090d4aa5c316224f44cbd51d8aa1ad3043acef58a92586d2e46af)
(br 139
(k 6 9 0x255132943d4a54695221d8b3318a316120dead282c57a8ad39439552f55fa8c4692218a6f0c5505ca5463a817a8ad2154b031223951d52884b153ed3)
(br 143
(k 7 13 0x2066711d56a128713222a9f4ad091522a66684c342c64a68a12fd4a92b4551d1094a90950bf54a1a31d1a24e48d4a99c4d91a975a93d08d8888d2962a82a1a2063a283394748ecdc52a3a9737ccc58d3e56467282a99c8898ec944b88133a3ab501c4754aa5e5621a7ea553e25c878ec258aaf)
(k 6 7 0x1fa919bc4c4a9ca0fd1fb0950a566eaf072ab4fe2b5099b8e51fa84cdd22254ad264a70da4690b10f3556cddeb03))))))
(br 96
(br 123
(br 98
(br 82
(k 6 9 0x11f44c4ae12fd10956911257092731741cf425c7723d1795884bad174184391e6d1e55b2524a44d25698591dca34be6f1d)
(k 7 12 0x44c8ea13371c446afc5e62638a3c5093a1071d4c8ad4345a83a9dcde7f9031d4784cafc4e8774c9fc92892c75a6a0a3cd2eb15a7286f0852366eff338ad226e527e26f277f99c2d5258ecbcfe1a71d2b4e547a6c3fe3a8991d3784bd2359c75139283bc7472c8c72d062e13a889fb1d0de7fa46ad84a1c21a8ea3d0247509509112571d12f8ead44192babc251aaf))
(br 86
(k 7 12 0x26e92c445396b1345c8b89b1fe264d448e2644523758eb849234891752c95de5922e4d555496123bd0e29489a128e9fb5553813711aaa3f2511f9283ae967faac241fe97a6cfdaaa9e6e23c47bac7292792a457e1fc47bac3da5e2472752cfe47a6d6a6d10d5a91707f97ad63a45dd626b3726a92c8e12b3)
(k 7 14 0x69869a9c8bcf65e12b23e2448391d551a554eb090eb1d295fa14e9ec751726a14f357ec4dcaa12aa0f6594d91e4dd421033693a42a6c8ec956a2943f9366d06b23e228d72c041a4910654d9420878e9236953b4d3a25e80a6c26cb241811b454765e9b80d2d6b0d)))
(br 127
(br 86
(br 67
(k 7 11 0x45c9b8c58b94e42445e1aeb117426924dd8b277796429dd629d175d884d251329c29d1772cde066d115a0a9647491a66c544c8ea1a9b862a2b4377d2d2e13727c750d758fd3149aa35415d91d45606d1137239570ce389153f4cb3750817c65469df151def513352e92aabf63e25d0314a1c4ea1c50b1d26681bd43aa221954623a711951b15a1899bd48499484a144290932a361a8b)
(br 83
(k 5 8 0x1352cd5442916b107145afc4d8729ea6f18d221b44b98cd21162ccbd4a79)
(k 7 11 0x8496a68c9c3d642504a4cb547170be4b692898a4d0477c24d10f53c946b53ee4e1218a9eb414b62e8f084a349133891424394d248bee4e1caa30ef48aee2e08d48cdc235231745afc459a2202691172d5de595187526e808fb55537319de692aaa78aac466e9b9092d26c77a4562434c5059434d2b5077d554a8b1fa6294b86b462697)))
(br 98
(k 7 10 0xa340c226977ea945350da594d434fd9390d3f52eaf0ee49d175f89722e8722f13698bf17e7725e346868728697918871d72f1425aa8c2fe86978b5519644e90a2fe122bd4211ad14399e6f1d13246836a3c46afe4e23e2e2bca54b96711e38c5d0ebb11e5f8fb2f8874551da483ba3451a42972fc8ba1e6e265172d626e5)
(br 122
(k 7 10 0x44cda52abc4cd178e9134ea1c7289bc0e664c9f613a42a5d6a9b05f4065a4051336886bed0a2161362a8bcb449da71d5288ec9c4e61a8ec4cef093d0e3a1e65b015aa3c9392708fa2c999ca3b034eafc4b885077c4e726d5d88ecd6062fd4d0fe86cbe4ea7)
(br 134
(k 6 10 0x5f94268a444890ebb2721a2872fe4e4e44690e58c9c33a5cca4ac389a250c7449d0e8e8bf29cd3019a88726c93a9d0a9d12b47457c051e4745865e89c05362c54eb5)
(k 7 10 0xbb4692f08729e5f558ea9421cea21c4746889cad1d2ed4a19c7721eaafd24e43843a362a29e3a474fd8991526a7ec4eaae508f29c4d1428d136478a7cbd431d5291d14aa70a19e65a8ea6d6a4841b5222844d52cb43ed174788b5f88f2fcca49c7721d1750a35cb0102848d438a189a9429e5e89ad63a244870978988ea475543a35fad1)))))
(br 119
(br 122
(k 7 14 0x14e56c94968a356c542d65a21d5a868aa95b3721c972ec43a96131f24253cb5928814d6723ae5f1315e5189ca8c4064a9cbad0e25a629414b55aa34bc2c404c52b443d0d2e0eb1513643c05a62b50113d2b6273975c8c8aa429689690aad758ad29452cb577171418b886ab501978a6a5b2b4091315b0915b0d9a896c550944d3b15a9ea5b1715a80cbd4a3ad432429ea5f014e64727)
(br 82
(k 7 12 0x93c2493845e6e93ab4bb26f2b84cf48092b2ed8a42443a6f2756c9480875a4e8711775a4ea356cb4146d125ea11365a2ec8b1175db148bc051a0d2a344c1650e28e6f2756c548989749c44e82bb629271470944d5afd)
(br 98
(k 6 8 0x9cc9cd304bc9d5b0910950945454b525688c251aaf13d4367245d2713943a4f3517e3450f2356886c9c9ec5d76eb)
(k 7 11 0x27293a449a92326b2775c042448fa4f0986843c25a20d1494a393a453afd1397589cbada2246af12786bae02b5052d2f237e93548e2a0a7344b53492e9b11148e2a1fc6f26ea0c464a91939250bf929bc49d3792c444ba6c4352e4d64e8784893a2e8f1279a88709193a9e470d2264b62e2173749e6a45ca0a5b278889ca9c8791c95d6ad))))
(br 95
(br 98
(k 7 10 0x89cdd172ec22c6797a2e13a4c97e6f031324e840a745da64bf272128b88ba128d5da1c4250e10f131130ee40c96af039790b15a8ea470913a4c94f468de40c0e6e11d4ec9486bec8ea664eeb1164dc1de4efb4251aaf)
(br 86
(k 7 11 0x8b1171f45c4953584853cbd178ec0c59a065dc9c4562e818fd11f7ec944bd5746c54e589891bf49bc95158483ecde59c9437a06e593a44123a1c5d761270b2ae5388b21e6f358192d43459c941fe9e86cbc3fa4c47cb39286d8494f3508a539772393bd44948b43843a2e5e44d1f11653c0c22ca79cc8e6e2443aa3c87246fb29e4eeb)
(k 7 9 0x47491c4d0922649e130d109475422126528c49523271254764eeb86a7445d1a3ac2bc917dc9c46a6e53c4c48c5d42e524e3693745c3bbac9a91785c0c3f9462068bc76fa2726344e6a2032f19ceb91c9d3af5)))
(br 87
(k 7 12 0x9aa8442c2ee7afd509a2a509b7a88f26da2b523a40891d5c3acdc3aa1d424f51d246fd52843c552b10ebb13397c751ac51132266d508a1468f50859ae5ad12264f5fa4f4acc4eae44c7dc065ea15288108d9791f010f22948ea051ef525a8e895c351d40822c351d3cb456a1b49e9fb4123a7911dac86d9a86d5288321e46a109723a8f40ad43ed094f50d44451d36568e91372a358b27)
(k 6 12 0x3acf529452887394aca46f5295763d4e5759fc10e504fb48c95155681fd22ad7296a1ed4d55c8f1633fcbc2146d47a5e93091474e53f8b547a05237a83c90e7f52c9c5a88712f8ea854ad3))))))
(br 95
(br 86
(br 72
(br 114
(k 6 8 0x454a1c0c8b94b88853d0e2a446068d07bd2e2644e06fd0929be2e42517ac9177f87f4bcfd918830593794f5f2362327)
(br 146
(k 6 10 0x40cf116645c4445caa40d09229667f10e3de1243443c7cf7898f76bbf424d1181c2c45d1627e7bc76aa09fc8dd6a745c9dbde1a59bbc25e47c0c7ba0658a54de1bc8eaceb22562327)
(br 122
(k 6 7 0x45c5539286bb10922e864e5deeb1170ff2f499430cf0b7fc0c97895378589772d426463ed172eca0c0dff27)
(k 7 11 0x2350b1d6849eeef0a78190388903a1c7410e7bc4c1be268fb5c5d887819eeff4594e48c51d2cf72ee12fd2164bd392876521355778a723e91a4f097ea5424f637f83ca9c6f7789bbfcd71fe6bc2c7f93f27f438ebbd161d633bfcb326e3fe2e8b4c8a725e4984de871d44ceb9192f0f638d0ca199dfe53cff3acd788a2d1b15))))
(br 107
(br 69
(k 7 11 0x7ea164490b36890c94f5389441be2688a2e15d7ebdc7e8e34b7f93c0f515693412883fc934d51b61388fd4d42aa35421c4c5216eb88c54978711fa6f4d5118f92f57e268b82894252ce33528247eae28471a5bf5febb24a8a93f2969fc7dfa1c427efd89a1a889d58af1)
(k 6 9 0x49443bac49e2e455278484449392a2a717da8c4491744d1a19c89234c626a7fa3c48e4e49d3f9a8ff7ea64da03899d0efb11e434f2444f5434fd33a645892338c252abb))
(br 67
(br 93
(k 6 12 0x23428280c9cde1a54e6d0f53fd277da128ba54ab87a9ff578f846a6a7ed5531434c51faff11a62c765e50e2e8b)
(k 7 11 0x1090a7a99df273c41e32750cb67e9093ed0b3f4cf0322229d09779234d417c7197a4cda285660b393beca77591150c29e6a498fb598934d51172cbe067f1fe14288d5e3e4765e48c50bfe6e4bde22be3d63e8b88fcd4fd7fd5c15511758fd7f8aaa4afd11ae598836a3e89cd50b7a853cd492bf47fa228d8ecbc8e8f54248fc766a476222ae7126e677fd0e068b))
(br 117
(k 7 12 0x31462bfca7051c2c3f9132f9a9159193111659315ff3707f4c94f2709d4c915458aaa2d1345511978b11c543315fe20c455327f0ff818712862a8b9b83f91148cff33a644bd259aa467fbee4e42493a224c51191c95ee5522240d234463e315fe1fe6e425257b89d28288a467fa644066a919fefb9389d1fd4e69)
(k 7 12 0x9e33c0c9390349e1249df618b278ba8c729f6848e58b8a0bf4fb0c5a0c9cce53aec44d1722effab8a721296c5d761f72f3fc379ff372a2ab9fe1fe831712f9aa9c7f94e4852f3fca79b8a0cbd438b97e0613548d327f12abb28c98a821fe5e1fd26202989e54125a42e83391463ed413fcbe6a29c4aaee4628cbb7f9a64ef5)))))
(br 126
(br 98
(k 7 9 0x26e6727af724e44dee19d7741127519770921224a84c7c4ac9cff5da1c4a8953391f24c8ec8c1c4f14e9be4a55d37152f745819e828e9cb272ee12af17618438aa4788e29d92893abc7fa8c47d274492abb848a34fd2f29637a231f42c8f93737a22f7458a91278883bd2dfea30f788a2c4463e0cf2b7faed32d7)
(br 74
(k 7 12 0x37c94a71271631f5d891c7c6f11eb10a137d04a748c4c89891a4e1be26a1a0837a44f123e86ac64aaf142868aac0cbb5381bd5e48a8682ff0af3de268f893c2c2a5277bc4e821c491226f192b5c1aef728e96244e535e4e49d7709)
(k 7 11 0x2121d626a10d7264b1868af21c85a261ef13455fed723a49d7611713176ff6ba64a70d789a4e35e16498af9194b49c93aedff0950a3427c53c7484b5e6a7283fcce6bc2c489ae24e6f33c4ca706f6b8e593c254229d098689104b51a2423b312731f57845c4d0b584f16b9c64a9d)))
(br 81
(br 78
(k 7 11 0x4758b3f2831311d35d8a72a247598a17dea3c5ae9f080bec40a664f0d1277d8ff18ad78b8ff4847fc7462c7c3bdfe6bc5ed613249df6af23e435f63162ed79f89121a7a98a9918b4120a62c5e27390f149cea448f749ceb3292a728772127dabd8b111ea75a3e779031d70b23a9cc7e6e44c81bd62e3acef7b8810912aa54f5938513ad8a27e899c41e51338b15af25)
(k 7 11 0x2a435e4a0819c954349174d4759454b5af1125aff3aaa61a950fb0817ac5cd75486bbfd32396228d11184916508ff17c1eb5c8b0ff2aa7d32125939133fdaf310af9ca8492927758956bbc42555e1453abc5af11868e527c89a6e8ba4e692bc939178ab5c84a4e555ee49cfb22d5e109abc55276bc451ac5))
(br 76
(br 98
(k 6 8 0x9d3dc93aec52e3a1169f81bd49893a8e8274ee4964e33c765eeb086c45521dc86aa5d63ad2513b3926f114588d1171d4349aa46475032508d84c4576d7)
(k 7 10 0x5db5c7ba3e85a123dd15424a99eabc284daf50ef5d8632aeef5792715ef71e2d748cff0aaa2c45530d1d66ba1a1170349dea1d70522a455d693bd64612757833a4606f57f8f749e228d0eb808388f144abceb0f138b5e4a414828eb35de2891117b893c45d6658693912f6bbac45efa282679a863282773ac7d91d40646a09fe5f2711f50e6e55e2e5f54193931474a7c0482ce43ec7f934ce9f97c0dea9d))
(k 7 10 0x15e2be1a4347aa1b3554a547595e8e840abcda4244bd275dbac7890d5db5c34902af4a834cd43c49a35cda8154b143ad16488f7116eb548910c234aa51e10146aa5ca4e86bbdc4a88b46aec45a1a435524352a212611fc4acc2af46a3d8b11)))))
(br 98
(br 107
(br 126
(br 127
(k 7 11 0x184990ce3cb44a5c248e8618884292f114c833c7612f72224c84f222214a29f84a8c0c2a326e972ee228a898a574b12e5d9be274110a21437932225a331898d111328c5a2a8d252cce2a25499426521ef3344c8487968cde3ad3)
(br 123
(k 6 9 0x264b5a2c6f0ded31774795e57cdf4126692c3495a4a097a8a65258fc144dce2a0847d4c8f8a15066f6b37c243291f4bc9f4c89f0fc4292e3795f53848afccc45cbda60679ba27274be8311)
(br 143
(k 7 10 0x9d19c44513091e44a9134bce2af159a18ce97a2c4cd16225a25290904f44b448b88a8c528979bc8ad648aa9445c46664bc4edac670e2812964a4bc8121b5968bc4132bb3788ea5caf2ed024944ba654b05)
(k 7 10 0x19cdeaf0a08deafa9c9c42a1223c47d2c854089728c8b1315054647d2d4b3f044d651622c9293245b4d0a1634cc8b38abc4491682a82bb09d868a52649d9c95909f6f44b4cdf2f047d064e2269799c978cf370e23465f05578670a5458339be8292893272309bd1168cbda70b))))
(br 136
(br 70
(k 7 13 0x21c9544c89a2c10b174388b3fc8f89b4c1158fa2ce54252a23e260ff45d1f333ecd11158fa2c8fc250ebb226af1173ee2a1172f3ec454e2308b242c5c4fbfc45c7e6609f9ba56ff22b1722b1f84869b464ea31315161a26e859e91348c4de3a147379e9861225d322671f10a4f54578cbd16f7)
(br 86
(k 6 10 0xd14f43a933211ca84c4c1c50e506268b08f978752664225efb45cd122d0e14af15041d6828b89aec448691d4714f871688751c516a30da23c97278aaa14973c53e132653c516f7)
(k 7 10 0x34c513c478bdc479e254878bdd314250a23d4b3d04f932857b833bdc7ba5c45a4e19d2f7ba144ca8e6e23ca326e8984298c929dc9f22dee9969c743fd2f1fea37d9330e2898f792a2ea9698f723ca31f6459c4a29467b94589a24a2885155022bc7ba668b34a55e30d)))
(br 86
(br 146
(k 6 11 0x25e467948448cf341079a0a42512d21bd233c9c410991a1c9fc4d2e21d764594649c6f176455094bc8cf2d108b3dd231169fa4ce23dd233c88722d4af1)
(k 7 12 0x22ca53690aa12262f8de52a241ee8b32a648b9a422cd12ed0e4fe267b8fb345467126a8b8979190907184a2ad13ac8baec85a2e284718fa2d0e45c8b0bea51762131f17d2f23212455a2ff3c84fbec8fc249392652c5c4fe2e8aa12ff51d0c86887215d63ec3d893388f2d1519173ec2a2893798c89b9447886d4d1743b45764dc1bca5a0a1a8993c86a26bb14b150935661a8abc5172f))
(br 81
(k 7 11 0x3890a09f3544c4c52c5c2249f8b89f45c542949f8b90524f3589a7426713458932962e1dc9f4c85f44c52d267168c748ba0a7da621f68aa4da20e2d12b28b45c7da4de30d07a1a71345d4245e0a254499a499868f11f7051324bda3130f13492652c5d3b391a22549920a7892c8ba62689e293868498f2899c452bc43c4e23cb453b25)
(k 7 11 0x811e240cf4102f7828612046978c342267bbc4da1ee34902f186aa444d0b1ef051eef136a3aa520a8691d1053ba75d610a8d0de2049f42c74204de9d69834e3a86c4c86a54790909863a86bdd162347fa2682c750d5d834c8b899ee44d052467968c74899ee12f233ca0b0d1a6145417b89fa42718282fb443acd3919ee773ca764a99)))))
(br 123
(br 126
(br 132
(k 7 10 0xad184508c2a509bc44a18e838a5d5a23f3b1ff2b0af388c3234fdbc4e90a56845c4c569473744828e6e9f294c22b4e359146478ea444ff15f23418851bc8fc4410aa39bbfc428e2136859ba4b234f9444f84463a82c7d3b43888a3b37505fe67)
(k 7 11 0x9f09ecde2298a6489d0447d3799a4a282ef0a15563e8b898394cb11061214ee4fc7489d05fe870a0bfcce44d1e23d232064a12e92913a09ec2b52e8f12e92a8267378850ce7f262a94ca6c829462a51620a712064a44488a8e82af083888a094283899059584c9171156913264508c20ee63334963aa5))
(br 136
(k 7 13 0x10d26289c74308ad27e122a44f51d2891a9f4ccdc4f84ecc5cb4126e569ca396821cb418b8779168bce446b948b916ad8982748f3289d28847a7c8b46ccc2747a0a69d28c963a041986aa8d08f46c74328429a6aa46ab6128704f99c72a3d1a2748f2b4de27447a34ad848a9235329b12a3c53a1848b468419cb4123a72a351eaf1639e84e8fe4b859699ec8f08b1de6ea38e86d22d5aa5)
(k 7 11 0x4cc82c5c8bc4ca089ec15418bbaca0abca506f050a948745c8c52bc6260a19ebaca53c62ead0de4355e0df177591d7f91d52838c748689f1fc3fe6e678ea6c1373bbfe3aeb1373be3aa54c88e9377f94b034351756cbc8e91d4f897a471d7591d5291d13e78a749a8d3504deeb0f14eabca551889a1226c8737902529b4829e30d04f289a652c751e1d6277099b88bb9647314844d8458f31752bc55b25)))
(br 119
(br 67
(k 7 10 0x9ca3aaf34c4764e52d5e2129f2131d69c442995e2bd1d938425fe9f25e89c75a6fd1fa296236168bc2450e12ff4f878c5cfd276721a3271173462a928d19cbac97a6e3464e2862ed38ea8c899fe84a8644cff0ff9bc254628278c5d090f152e5ed1109388f2a19093da5c92a2e50e121c4691e5a2a39389d1e2919e43c65e9cc5c2962a286728b26e7fa4b0911d93a1248e2a9cb45d6ad)
(br 87
(k 6 9 0x48c8b22609facc7d2ad126f09085a26754b886d4d1d93886a3b27236224ac34509a0c9d137ea3c9588488d8ac443462afd4e66e444fd4e51d3fe4ea3)
(br 82
(k 6 12 0x47412375a7e69c55278ea648e91e51c94475a62657645d2727411b3793c754711084a8e6e9392e28cd38e9091dc975dbf449cfe459273c4f23c44552734b4546164a31e52ead)
(k 7 13 0x22b17042696fd519dc4a8f25191d698d14254115a7928cfe0f29934c95a8cef27115698bb2722792f3cc9d5a42438a832724249e5e2d5419c97d46f503c61a759c8795da3a2ed1d0919e63b2f4c893834bc62f3922e1123ba4a09665284d110a50b4e73173fe6f1d5183c947150ff68c9c91941519413c65f1706d1e56a68879424f18ba3c7fa26518ff3ca5d5aeb))))
(br 127
(br 126
(br 104
(k 6 9 0x24e7f2ec56a5c4f52e23a976991d9b91e50489a843aa54ceaf0579a6a12763a11d3ca5d5a2bc4eb4c4dd3d52ca2974f87b23cad2557687)
(k 7 10 0x12a970bb5551d4bb4c1e49521cce10ea127d4737051cdd3e4b87726e9f4398428d3e3952b88a264dc9749c4de4e49e571113e9bc544392b4bc4cdf411a61769526ea34f9134ba645064e256af296973c84f54193abc52a5d2a49c4b8ee184514fcdd461a6519dc0a230c8eae19c619ba7d0f09))
(br 136
(k 7 12 0x72c9c569caa322ebb0ee93b4c4a84ea8cee09d51d062e117424fe5548d33c0cd3133274ad1baaa46a8e6e9f04ac25ca5689ba8c952071352a5c4688d2561220c956888d49c4754a289dd46af15a4dc770e53b9414dc69a6e8d4f9866614677046cee7aa1a3e28e6e9f8484dd3e972bc4fb4cbb6885189756cccbb7d84e91aa3266938a38aab49bb944f4a306146a3c72ab682bb11372b4e2e87)
(k 7 9 0x1fc671371c53ea322a0f25f1cb3798909389a2970506c7158b851a7e123ac9ba5da2870874fa8224f0d7d8671dd6a1ca7f1d6672ec8eb4c28357338234cf039ba7d322832713e671767d9a24fa1d5b2f)))
(br 87
(br 126
(k 7 9 0x3c64a1135092a67a09bc51913a0a47090acc2cce4e51d518a999d0ba08671d4204ce206b30b78a46d108aa8c8ec8c8aa3b05999311029194af192911246829c4b594a91a861241482d649d254256b28f26e4fa8c4ade2205424a99da31f)
(k 7 11 0x10d3a9134094a43ce45661a34878c3502bb4744388ac251b1123a54d2b899414ac40b961612b414351d098a1c9544e128d88c9c8e89f276427889f0e31d8a89f4764a4550d0694386933a7672474a5254378711dda29c9e29d08ecde667da128d888288d252a740b26f3453a46c4488c74284b51f65aa561a294d14ece64ea3))
(k 5 7 0x10534c8109d4f447a2a2ee7a8d88c2491851a0b3326e414812fc0e5ef5))))))
(br 93
(br 86
(br 107
(br 126
(k 5 8 0xdea0cbc92852a55321226f6889545837c265b1f22a22e265048b29c256661c48ba5c265aff)
(k 7 10 0xfb125476123ee2b23078c7e4b110fb979212c4958f921255fe5453f27ea1c244fdfe97bec3452a4451242497bec97a3ed14391f3fc7da1b2f45cb4e33524648d158f84f23e2e1cb1722b1f13d8a93d96bfe224fcf14b489a22e508948d4e19c4f45c5496c365e8d25a33a5e4fc88d7d2f48cbe21a254d12acd48b91325683114787b23c164718b88931cbcdf27))
(br 119
(k 7 11 0x4d4ff0f2518951fef547d04688d1518979fea31a29547cb4484a38a890d0dea3aca5789211d652cbc2ca8e5a1d7153d4f11ea445d67fcb51f1715f889ea3d5fe44c519bc45e5b110f53f682424b596bfcd245d1349cfd25b3910a4252b1109596bfd2247c889654a972123c88bbacff968889ff153d4889fe951e313488969643cd0d4aa7)
(k 7 13 0x91a227f3d497a4a7a8f58992a9112f50cfe1cb1146a1c24a72c4c78cbcfb50cfea5038a2d0e18d4e1a47aa221c501444d252a5c3894a88869344714aa9c97886a225888aa22fb38a2cd1ab8a725efb346ce879a9414fc254b121e2ee511743946244714a84ac5d632d2963968311103439313ed0d53cbe4e1226892d38a5ca70e5a094e84867425a211398a1a4b63f5745a1dfaff)))
(br 126
(br 127
(k 6 8 0xa721d4a890a52be4e53867067a0c4daea114e6b91f44d09a489f10e53c8e7a2a52d264a724624eb196c261a951ae35e265890e10e6bc4c8aa27410e23d91f33c8d2ad1)
(k 7 11 0xd11a2a112b411055094a096b12948b26489a4ed10ce93c252b1f2228fa261114acb64e2c4898978f847d064e95578952854aef15e14aa13450d08baea662a682255a289978899092160aa1142a52661e359444a5458674ca124d5114b53968a563ed7))
(br 136
(k 6 10 0x75bbc25c8745ca796bfc3ec4c8e2f14b552d70ef45ca796c9c235ae808ff35d2ae51fea7a4e0873da354e1133d88d51b5c899ae539468744851cb47f9de234a36bcf52aa5)
(br 81
(k 6 10 0x2d475a3446a542d4ce4380aa8f5a8554ac3672ff1ea1fef525a1066f8b92e1bc8ea1a813bbad6a2248ec954aef0e22964a8e84ca561a4351ad7)
(k 7 11 0x2c4e525a408f59a8b186a5414d40bbdd6b504d52a2554aaf93886a5493ad429e26a577877bac910d353a962e1059aa462a61a9512aa56b8285ca86bfc11eb5295de4355f271de488a152c5c4f48087950c754aa712112ad32360a2028d475ca0f154a4e9586b5e5e99)))))
(br 104
(k 7 12 0xd70eb295327e825e3efd6ba741fa9aa2a1367ea86872c491a227992a5c11648c7d2f439113cbadaead22e29442cf2eb7790b47c8ea9a2c5014ae17275784a93b2534c8d0164ee1664e9d9292511e45c78a6f2f3bc75d6ef10d9ca4a49486ce6161dc13f1f9bc95de08385a3a224aca061b3908186828d652b4053a8ec964eaf518ef093a2a7977bac4b92a49c3394f433cbfd5ab5)
(k 7 10 0x255fe77bd457893bbdea80880bfc9c91780bbc2741d50193c3672af448f71277aa02ef20227d0186bfc979394064eaf4aa8c27dee4044aa7dde12b2757893abc95518932948994e4ad1d4064eef093c053652bdd1f25)))))))
(br 79
(br 95
(br 107
(br 86
(br 69
(k 7 11 0x86a232b2929b8714464b1f296759f72f1ea8a92f0f7adc466a142e547450c544cc447a9298a9c68628250d2447d31a59c44547594933377ebfc8a91a454f1629392a4f1143acc567e4948d1e288b147da834381c5c92915468f52229725e9bc558e49497c55d649492a6f7f1154d6868d2869bc46070b)
(k 7 13 0x6b0fb8b9cc39952f70978fa7354bac3da1618a729ea7121737206918c588a17253e92324662d2d2b3aca1a230b848299ac7b4c9154444fcf639d0c48e864fcf69529618a7b9fc95f69714392a460fb3b08ac965e425411e48d4466f0b358713c4792760e3259192544616971fa628fb389ccf6c70be1521a58a40d11389f64a12b38ca6121e33b40c506773f8b9250e53d62e22f434fe2a27e93929c5f6a3))
(br 126
(k 7 13 0x1160e5315176b11624a9d31495265464ba5c7c2851613a4ca8c9bb148688eb95428ba5bfc8f88fa8517030629c5160716292b0951a0624b0d425ee264869427525450546c57fcac62a4a315322749294262a2e0608fb1516a163838c94958999ba85a70b)
(br 81
(k 7 11 0x25aff234469174443ac94fae523a8b9174060a4bc97a3a8fa2f437a921103289e24fe0b35928734691d25f0d02f8eefb4ae7278c5da69d11fa09034c9477d92b5044a8fa4ebc62e5ad413fc9aa1afb0939fc5e5e1c44f676611173eaa498a8290a643e8f134890c14f138a764a1d495a3e7d29a3882f9f66e892128b9f695276aaa64959f647a3622c5)
(k 7 10 0x45cf71174ec0d0b11742e5a0a2f54e9ca40c175a70b62aa47b9ca22c7d62c4442e4a4a81f41bcfad3123699c64a9d8288b117030a997bac91a1697b4dea18e20da6a92163dcd31f6229725e88a2d8a99))))
(br 127
(br 126
(br 98
(k 6 8 0x40cd32568a8d385d04216874b9462464aa1d77091ee698858f67d4b885cdc3b92f4b13742e635522a4de1695d054621d7699)
(k 7 10 0x9d056a2e065da1c14256cde0627451a067da2a642ec5390e8b34d4228c8599703087a591f1323ecde068b56c543e87d2661a19cf734cbb508a3116f721665887458999bc0d5a7514b5491247c22e965dc754212984d2c10e8b8fc0d5ae51a6286822ed4e1634b12e5d98c5da1e122ed3295))
(br 101
(k 6 9 0x2ec91a2ed309aa87154589188729e87152a5d6505092071751ab44ee2a4b62e5d87d698a0cbc90cdc9bc5e06f5)
(br 86
(br 123
(k 5 6 0x1329dc4450a2245ce34316a45dcaa922e265178493752e22c5)
(br 117
(k 6 8 0xfb349d484a5477a6b1d23e85a1a143438ead4a09f647e2212a971f640d168729e861de43a2c992d65f150718f834c7d1110e7d96b2f9a88494f3b22a889093898e86e5)
(k 7 12 0x77a16254e531622531117292b430b545d099d8b54240eb2d395f61a56a84a5e96a328243a6e4de2e038d0cc53e8c54ca5d170ce849ea2233b7286762cdcd6454f52969bcd44554e8b9173d4a5c566f4345814288a2d098acde1703)))
(k 7 12 0xc51ea8b3ac5a86762aec90845c85ea3d4c58e83ecde2ad310d4753a3ed8a3bc94a543ac056a40c629037ac840fac59bc55320fae511f7aa3a8683eda6e58ba7441a3a22eef0d3419de7d1a695868a912f3b0ba2aa65ea43602b59ca8c22ea32653a2742352d549f445d3b017290322e7db4c8ba82f70fa849f63a9412362e4ac3ed5532a31414a8a5917ad90d9da1d3219d171cc426768746aed8b11))))
(br 117
(br 151
(k 7 14 0x7aa0afb040aa5ea991054552a80ad45a93214d56a2c5684e98ca3235ea992d66a48d116985ac55de1f424a9d82882aa5ea990f5549019a91577ad4ef570b58e8f5548b5077272674cbd616494e58884aad4cb07d5493a2547d2b8a11f4ce9982d1c285ca7a8729ea7da0a4a445f612a2760292c145493af54c9251ea8aa64fb12d40e4a7a8a940dca50d238a91114246a6b15aba2d5a87)
(br 123
(k 6 11 0x1530521a2a60a9910192ab446925435531b04153251a74b59289d2d4a98d89d152e588846c3492c244cc455b3b15249492c153224b114255b23)
(k 7 12 0x21292b94f508b91896c268ead15a5aa060792226356bec992d52b3522a88887206a39c55a4452a1ca8a93240d16ad65a344550d3d5060973eb959621b471a50392aa45684e4fa34ad44c9395aa561a254b514751a22ad928ad12e83254a3c95eb0b1258492588a2a3d4b512a7a96a2227356d5e3622a86a647ab2c539674e515339154452ead918ad22b1124696a36456236715a888a30c26792d1e16ef)))
(br 122
(br 141
(br 67
(k 6 9 0x424fb4952f0c55d8bb1024968ea963c5c81976cb13526a8d1ed52234c5458a9275a60bac5235769918e0f291a2e2a4be061de4b39845d1c33c8c7dcd47db1d52ad)
(br 57
(k 6 10 0x55ccf2f080d35294153b33d1c5891a54c5c4ee6e0bb5abbc8d2a62ea322a2532329a94d1c46cecce2a4ef5388d3bc91aa62ead)
(br 157
(k 7 10 0x26e32d4ed322a548a98ba8c2469925491a3448d1a918baec4c858aa44c91abb7783dbbd4ea384c9032d6a9454fa265226b1223e84c9e4bea39b99c3089d2b64a274ad8494e142d331456c0d150f6455254b50215b2d29e9bd352525aa4fac7)
(br 47
(k 6 8 0x8299d6a11b5553cbd3722a548912a54663c5c22e5898e7d548672522a62e8b15240ca946b1d5a45c2065e919392a68e672ed334f)
(k 7 11 0x93081629271714663a2f0b13721aa726e999786708b1ec9133ce4638994152933aa4bba3854ab4a31224caec54b1e2e4b0ef34ed618b1749856cde1617699918455332f05499cd397a9c162a91525dc7ccf470829f5525688b34d33372522a60a3143daa4d3a388d314cb152adafb1c2b456c54a94584787d3daa58e254c51328d5dc5c974f)))))
(br 101
(k 6 9 0x8d4b94611aad639764b450e473f07d12c8196b1d531712e081969f496ac43e90e46ab58e69c2c155414faa90874598ead9783c9f4b5ab440aa62f03)
(br 86
(k 7 10 0x4b677172467da16314a1a1715246a98b8fb42c1c62a54c5d4648d3b287171253ebec28cbf0b4bcfc4bd16426764ec28309454bb438b82a64b177d935494a0a4a54cb43a8d33925f1585b1c286b5c5d164dc4d66e4b9d92f131a8893a18a992c5df625ec71271724a9ca828acde1703)
(k 7 11 0x31cbb0bb54c5c5d8a9639a6fb027553179dc0c2769d63c2c9d9f64d4a922f2f4591f45d7610b8acbda61ac54c5c9bc2c629f6859a645cb1c2c8bdad172f81a6415337819258f84958f1f4de16098aaa62cee0737062cee07571258189d85b1e5e56cfb2d6ab8c5102a99fcec4852d548a1cfe2b63242859de16331d027d54c962ea3))))
(br 132
(br 98
(br 67
(k 6 9 0x246859f6c713226471639a6246995dc94918c711f30a5e16fd1438f8fb42d8e69838a648d11a9545d7711050c551639830c5d771b)
(k 7 12 0x3bc117aea2a8b25d1a7109982851933059089ba8f0b48d3b98c945194731e52184a39c60a28c712b62e22aa34c892c0d15476771b20a28c85a5ca230bf4af88aa8c85a5d3225d158b846a3aa323a979dc44146ef3de560e32510538942fd08d28c463e0ba9bc147ea4b298d825542fd2b6464dc4ec94468d2ad13a1c45146c467673))
(br 86
(k 7 12 0x1030cb3bd425dd3745ca325e231524a8e8ef20942b515d4f4ba27608bafd76627146b944581c51a8b638cb246a5b952e22a55394858e58bc46068703c8d22ec9488c542eb9472a36495ef35388e5254697e91746dde22a72a84729c51a73)
(k 7 11 0x176990efa288b1ccbb82bf41ee737e87e8a34489aa17031fa7338c960a9d04ed5f929c41ce36fd4e845d313eb2c9ba3efd50b9428c9d32c8590b34d63258293d234d372877c6c77b2e1a1ccef0875dc7c25976414e61ccbb43c6c6992e7b977231a6518874bc2dfa950ef8693b4c498a8cfa10b519f64ab5)))
(k 7 13 0x751fb050469a6cb3f542e504060a72c5d464c8ef04ee2e81a37313e94b38b4e4a0a278a0b257ea741fa72b2c4448abf4c54969622aad39596c718abb8f84e865a85ca494cb22c459973556cbe0622aad314459a64558e7d11a828ad8a8bb62a6472a9c7e98a3c5df258d8bb196d319656c0c62850b4cc563c6e2e87))))))
(br 98
(br 90
(k 7 13 0x12120a90c74919a64dd2324ad38ebdc9285dcee3642d46058546d18a90b1b8b851a4268c95ee494519ee69264908ba91aee0f091058d9761a4615188bc6c69cbc4ca168ba8ddef506711d454fa4851547532d3978a3254a6a3b2183bfc9d9250ff0eb07a5cc4454fad120e8590b98886bdd079dbc4d20ba951079fa34c21468e9f420ceaa110798915689313465e144d17b9a55aaf)
(br 105
(br 87
(k 7 11 0x3c4a12168da1c85a3684a550520a508ff4a99c849fe35c52a1223623373fc3c5af2f7d8891394e91a7128e979f4ef8d88d2249ba4a7d1159bbfe16a324a8492f28c8d414fa1467d859214550946c21ca63ec8dde27b2105d9bc5421a9ea1e76224951faa19bc25fecb)
(br 84
(k 7 11 0x222f710520b1765a221467bc44478c757546f19291545c7bc467a1417bc451798a948587d8d9f677bd40a3154c8b4a6f3345c90bec3dca39ba62262991f67b418887d28d2165bfc2430b1218ba169992823c71979748592f7da1c4193645bde223fc7f9f7110e217c83494f13ec5c7fa2e7d92f25699a771778c3546d7)
(k 7 10 0x2230911513b9ea3a611253ebc546a51173d8a310a8ba1e36ef02665e216668b9ee3a24a7ec8d2b848854dbdc9792a22265c847ea544cd2f888474c23d2624f532517e9150fd91c2596877f80e28d428469c484a55323fc44c25968708765a962ebb)))
(br 120
(br 107
(k 7 9 0x11708b1f5ef1124b0712f45bf4041cee4a7d7b916a309d9ac97a2cfb8390747c88cad3b3ed46af1113f5159b86f22cd145cbe4e53123e88bf4a6a5eacc54e21ee710fa4ee4251923146164f73b7ba5e4aad)
(br 87
(k 7 11 0x2470d0929c452d0ecb91c1c3461a4bdfb0b0cb9189ba8c31cfacb859294bd0b03ed5d972383d1426ecb8f9ee3f60e4e51127288b2c47e2aad20efd10b46dfa4f505839152973d65d3cfa1847ba0e6f1964563e7ba361ee97839f64a47d1b1452552f071ee4567aad0fa3dd06a368892cdc92c7d2f2228a91147d8ea321a92c1df73b)
(k 5 8 0x10b0df073dc4bcf709d8ba8e4a236872168da8dfa2748f17663bf463ab434a2e8d93a7ba8e76a5)))
(br 130
(br 107
(k 4 6 0x12b097abc2c4e6169d9f70711aa3)
(br 87
(k 7 11 0x37ce4d108b494d1a5a371d10b37868c75095092b0973e8de68cec3988b3dd2f0938bf41c53a1c4614a83f49d8487ec26169dc7c4e676f74187d944a087d2545f979218398497a0e41e7e7146a8c4dd424551a26e8d85915161496b3410a199c749192a5291d3f53d50c263e0c23e8df4124250c760ecb)
(k 6 9 0x9723c68a8c5d98e8db2c3786f30942fd12e2368d196a1116929a30712e52c5d771d12e1431f197175dc244849192e4ecdebb6583ea0ca31214691754b2d8ef5)))
(br 125
(br 107
(k 7 12 0x909430713d4852e991ca43506a325e90852c548d51abc4bca1a5f215084ecb6aba9aa86434322a9088aa3622a34be6e14497897db44a53fa1bd642a11094b9169792927f1551a34e24bc1fc734cc844262290a5e4aad)
(br 127
(k 6 9 0x242ad25e9090e21ca58469462b3751c44849339495527f4d27f3d90c1c0e24aa5c12f094c90e8ba362227a712542561a9ea84434e5425214a8485ca57d1447e133d38a360ebb)
(k 7 13 0xc727e4ea8c9094613590cdc6888722a7338a3490a851b11f9ec445662290c955a4953d4844a93b5187327691a1d2eb314213d38ca421ce24ac8d1abb83c2410e8d28636484286361742ed0d1790ab44851f9d91b8ba8d8ef510b456422232146e6e4ec33a36878fa5e42c21d061124ec44a24451b3b26e22a47e228323676c75196d2430b14246c8c9ba8aa0c2428d25a0cee0eaf)))
(br 145
(br 80
(k 7 10 0xcb12e212874587ba76a547465a427bc258e1ca97136c707b83a12f76bab47aa42424e22952a22ea565aec848bb1770910e94a2e0e20e6f071ac9528b3455a3f44390737ccc9495943a2c9086143c2596af)
(br 70
(k 7 10 0x22c43a5c1ad2ed709b9094311545cbc45b2c42c6d0ec70e61a2736bbdc424e613c874a5161441f4e621cf7459c55a06131a532110d454c2950534ccc20e2889851545a1d96af10e8d91746c4d9ff2f2553225413c73849fe22d5e718381851543c7c21d1626d33073fc2554a1848b43c5d96bb)
(k 7 12 0x1ef0935c1ee5dc24d74c852aecd73dc447f93d2555e424af7bbf41ef256b84cc25660d651578992bca5255770715e2229eccc45b1c7fa0f4b438c722283abe42116af7b890c2c88a4a39511ab868a8325839ac90871223257b9edaead0ef7a8a5c248e91712b0784aed0e21c9552847cfa30a96458d6224a68715b21086986b23ea555ecb)))
(k 7 12 0x2ea2daefd32c459fe1fd038493622e8b5291b12e42ce70911b90a5ef522a4c9a21b6129b2126892f455164bd3d8ba958e117a1c852f13645bddaead1164248b1a2677e90702e94b15217592a65e8b07f8dc24d15688aa666f20e97a2c528ea1853d2ec2596af)))))))
(br 99
(br 86
(br 120
(k 7 10 0x1fa48c48e0e156233b9283ec7cfb8aabc468acc552540dfa12f4cc448ac8d371d29238a3a7e91748c21e475109b53c74fd428a920e81bf64a22222eb3173ec4dc8e2ad726e8a9074be4a07928e4b070fa53a4b037e84bcf251cc49bc5616a5)
(br 125
(br 122
(k 6 8 0x11f14796c5d3322f1b13f23f3b45ce2a31038d88b9c6864953f12f2d85ac49a93592a861535114246d0e2f21)
(br 107
(k 7 9 0x2153529c8589e943398b87183b94538469a3433896d243112434311aa39bc5442e42274859cc855889f9c4a3a7f3507d3aaa49b84b4f6b1a3c2d2e1ec81a1290a227121281a2290a6c1ceb20f74784a9690c2cf325)
(k 7 9 0x42e83250cf15222a31cb0722e838d1286a18a8819e481ac64aa520253879928711a5ca15b288eb253955e2b63fa067922e83a36e552cc410656cf27320f030e68194a9792890a0e05dad9e64a7302ec8523a187321e4a977290323e8721646a8e2b09)))
(br 145
(k 7 10 0xcb10b3c962a50a588921216b172c24212e51629ec94f6d712f438fd4741f54b15b48a523b159e8a50fa4dcc450d074db5c58c25caa115e6ba1229c45996af2947bc25fa28521344a78e890c2484d2483a364d996378713dc7945cc5ca4846591d425321c4cb45a1e2a8d)
(br 80
(k 7 10 0x45a96979971f14b0723a21d4a454a97ac6c458e654c5c3d4a5a949652c6f4688bb5cf572c2c989ae4d6124251f2131b528972147b8d183a368b93e3a287171032a62e84c6c4592f46c2dea276296131f0a0ced4a7aa131b1437a9ae505394b53d52c5dca45d0b1523d4d746a165d1a2345ae46e3a84cd445e7a0ba7d45cd123a8b97a962b37)
(k 6 9 0x395256b8b13454b070a53d4a99dc5c5196243a2e9d8b122ea37a834a8d118494128292b9492c45af0b)))))
(br 82
(br 80
(k 6 10 0x1a71d8da1422e6e4ecbb46d4efd26e4546b21c4555f05469364550306342c5da64161620e8fc142466158cc491cf5facb)
(k 7 12 0x34ce5042d96b1699e2fd0b1379f632d2e1234ee0e81bf5e2184f11ae41596b169c943c63a34c85bc5fa3c41ed0e7eb4e4a8907d2166f8292f010a310b37a3c23636496162a62ecb82851c942151b1b7d8495970b1461967d29e5e82c6da6f50cb698d38e86991b1b08d85c1c426164b9a646b2e0ad1))
(br 78
(k 6 9 0x3ec84b44859257dbd4829f621a92c1486a4a7da3e161f681a2f25051c164a7d69b5c7d9a67e8d3058d1df669c6deaa90a37d9a64490520a34cd19da8d06af)
(br 122
(k 7 12 0x2860a46df624a8dbeda628451bec808535071b106cb495030524a81a1651c8284b3eca396a0636d33e88528c8bb2d1aa925a51c658a39be4b0b20685837c34379f636858286ba06852167d0fa42c6df6b1)
(k 7 12 0x24685976136bb1558aabe3607185abcd783842d07a2abd96a111b4da12d105d94ea18e9ae10548d3605d9b8e32f3dc8fa364261632e470557a8432cfa42daea946bf47e91f41cfb243234d90b243072162629ecde46fd1474d49a9fb238f89942616cb5784b5f669b5c7e843bf61224685bf55e42d076ba8562e5)))))
(br 101
(br 86
(br 120
(k 6 9 0x24b0709710d4950f1b77c7451a224a9119284f5597ecee2a223252371d778fd2541bcaa3ea632583abc86a4a8a88fa5f252768d87b91c342968791c55deeb)
(br 80
(k 7 10 0x1fc83a2e41d177fa2c22dfe8bbaca390b47cff43a0eaf1ca3bd0b52a5c213073f8ff26c72a1d1610ea54b88745c8691721e2aef758389fe83cf52f0ef8a9cb2114a47d0b3f445bbe2a42d0772a1d5f2312e42a2a3948a9ca8784872c1d034d83f51d83a2e8b1ca9ea5d4a2944d67b1505511a9e9f48ba949ec262b037f93525e7ea943f67677a5e2468b27b3f1a3631a284d2dff152628492183b955f37)
(k 7 11 0x1ea7f1158e8ef7a91519ca745dfe8b04c9fc8aa2d0e4554e8bbac5483c92a90cdc2993245a1e2aaf222849098590b8f9092bc3467685a960e42437bd4859a2a523e77bae2e296e51214689577bd43452a22f4f4ecf2a5107469fa474f57783891668bf4efa5a1c468a9a59159e92a42cfd8391552ddeaf0e5254e22a62e24a792648b12ad177bae4697)))
(br 88
(k 7 12 0x3acbb2bc9c8ef42a94818ff24648e7aa5458a55d93d26e91a555efd099bbdd624a957ebc4494fa689424252a106379231be8aaf0d1519763f4a957a960e01bcbf1b3ae1a4a851c2ca93ebd43d552a58bc1428b23475fe42491bfc9e9d70524610f237f87fa1c918bc352a1f4a10879892a46d42fd12a5083acdc50a1e3aff09ea154224a7d82c5d4ad3)
(br 87
(br 82
(k 7 13 0x7a9e495115184fa87092a026892b3b83a3e8587acf4688fd0a6ef3ea1c7e853345de9591a5c1744de2aff9a91577a1620f3d7ea848da460d18ac8d0e0c7371314f61268a1dfed3202548a17e88d9f4509bcd1858fd2a48911a7ea5446a1642484cf5faa112d85b463f05)
(k 7 10 0x1f60a1153e8fd8e9455060f0550a3469a0a4d50942c3691a3ea3a84c1448c91c15fa486170750b948290727b1f7e90513d3ebf6823f43ec1cef9990b41d05435321a70d23ee52465dbf61247c8da464952383869c8dfe3c41767aa1276978fbf5a295))
(k 6 11 0x9b20a950f569aa411b058b8ef34c3fd2afd48848dcb074da8422242a1e021852a45dea1fa45dde954b841d17468fd4ba54f514e92a3a8bc060a22e953d5a620f3b4144151a69c5c839a682d8d42a5))))
(br 93
(br 131
(k 7 11 0x2844bd4b48d42688539a31d82a343ed231feef50a0a1a248dfe52d2384a84345fe52cff1a32384a5dfa9512e1ff014687ec8cff1237eabcaf9fe3fdf628a9e9c6469b50b944b8a72ce0a4951d235124b4972344bbf52a48d1d414ef053c760a8512353bf542a512a469de29cd11dea1101398fe77a55fe20a429dea1528a1254a5085264fb90bfc4cc8d36b5)
(br 139
(k 7 9 0x1093ac3ec9734e1a952024492a3ad42e506f48c5491b05095509520e6a146bee36f51056892a869fe3bc951a24acbc3449577c95d63bc1765b5f0ba25bec4cc8c4b5de54c95eab51e2698b3224a14284688d7da243bd2e46a5546a5)
(k 7 10 0x97284509b4a52344692e9511a1c54210950c8c84a5d2afd1fa212fd25d2a25ca3528d121a951faa578858bf41ea52a554f1b23a52cbda649484a771f14f1b14a75cbd6aef0955a872a8486bec50b4c284953394eb5978953ec405cad3888a7254424d14aa5c5284bc252a12a539c646a1142588d1439152130d4ab4dfaff)))
(br 104
(br 90
(k 7 12 0x8d82c5cef849d74d0eb8b8eb7bc3426dee3dc469dea78d897c6cff3dda68f0ef1fcb3529fe57c1c7f885abe0e107579a52a3fceb09b42e8e137159ba0eaf978ff3bc9294b1447586a6c8d7bab48ba0e77885c7ce641424b6396859b4e3b1707f839252cc7d3dda73b528ef12b23b3113941c344192a59c95a7177593520f3b34c8ebbc2b4779292a1319bd35de43441cb52524b3183c2d5ea3)
(k 7 10 0x83c24415ee42da6d7107a5a5a7d9257885892551bacf735da63dcd710b6bb4c24b076bbc5fa9d15e759178a8794543f5ae85788f71fa1e66a4be2aaf1d67ba1542424af35cfb23e8bbad2ead117788af10985a8e0a2141d4fe42ab5423dc4dc4390a3e97c474f63f8df2551c5da6a5))
(k 7 12 0xa175d3413f40a54b175c342c4fa80875ac5431d3d4434f51ea75936a1978f54a886bad62ef25e909212542049b86cbe367f81f65e9b3adee8f1363fc778ff4dcbdea404424eb928ff7ad352a22a455fe8bd343ae2e3bd17979ef1d50a647f966579172bcff868993fdea2763bbfc25eeb92bdc52c5cfa242203378a92986bfcf710d7f9395246175c5d2aa3)))))))
(br 88
(br 127
(br 95
(br 126
(k 7 10 0x4250ead08b116872654226443a2d5a5525aaa94215e459f61a0aba1e6a96897aaa2d5a7510e53845a1e124c52920687116a717643c255ae521a2447d3a825cbbaaa2d0e20687538a10fb0d177554c82ee4695cd42ee3e93cf443d561295)
(br 86
(k 7 9 0x254eb49c073a1c252a8d24eef05da6527176ef36840d0e3dd032acd5171d12d5d845e5a95938a1a168b81bd44b9264392921281a1d161093da5c931038ba2e86287091f625c732ee5b179384a6870905dcc6ba2ee5b172bea1a2d1ae5)
(k 7 12 0x32a6421ccac1049e8a8d10b7da2e1768d2a4f72d88896aaa6b9768d0d7246522ee2e4250ed36090b1d61cdee5da3496aa4919398bb4d9695045b4c8e869c74facb988498734aac24c8eb3bcd342e72cb096a35274e4ce1663ac186ad44b582e524e8185da172d23b0312272a3a25a955dc9d8223a85cb44691796aec8ec0d96f5)))
(br 105
(k 7 12 0x8b996a115ed11964c45089b68c755eb5045d0f3d8389ca8c45c1c4998ea5caf5dc1d42e50a543843932bb2ab134a88b424af12ebb50857c8d1d0978b298a349543aeda2fd0875d81c50ebb3a8bb428d74e8999f684ca5171238ba1c0f683c250efd037a2e43a452e2132925a976b8972121af2d8ba1d76c12761075da1e46176878bb2d2a2729b2724753965abd6b0d)
(br 101
(k 7 10 0xa721aeb22e688d17eaec7ea1a7aabc40d1642843a2cbb2bd4a4242bcbb4acb61a12b0929c8194e5153957cdc57c8dfaa110b1f66213f77ce477a8452d379cb463a11b212071d1175195e5dcb5ea216549829c8773de968f246a71d63065a1612ca3475266969cabe1ab5)
(br 93
(br 125
(k 6 9 0x93cf60e1832d032a1e0f3d4a89722ed725e2628d49e0e8756b94f50e283a4e8b841e529b4b883a555e255ae24e38ab488a5e26ca92128d83a550f0d)
(br 90
(k 3 4 0x4b65e4b60e8f)
(k 7 11 0x8d20e9b0e2fd45ab48b8469370d6088bc3622087212714dc360e1171f29f0910943c35fa951ca838d7569090e28b212957ea84285ca21a10e84c351a956084b94512e5797543c251b0d11a50b960e1a293cbc6895572c1cab936d708e9c672212e549e0e975689508b38932a104c6ae8b56845cf50d21b094a8aacbd45255a2870e5295420439c5828b56875215a241c7b10d41d16849a2874aa5dfb23)))
(k 6 11 0x10d5789515a7a8952b61aa71ea86b5c42445a9d5a2b45789fa6dae95869437acb52e1214b94ead09b252d72bd2b0d1ae9089b29caf96bd5f6254a709b8ebd56ac1)))))
(br 133
(br 95
(br 122
(k 7 11 0x8b24e8da6496b0457b2c2664e4b9ec23e4e10f47152998d843a752d2370d1f58240d968309d0bb2d929032072f13a21d1b1b4c92522e43cb58210eaf21296b1d0365a443e9034e84b9765a3ad034c8c73ac2764b0309d92c9c10e9d6395e3ed2f2d60b5c4398e1235999c478f6c793892a6a9d10e7926e8b12932c3cc94de918189313f7d925939ed2ead)
(br 86
(k 6 10 0x26b132ab090fa24e954884ba2dd63adaf0d032c2463a452e4de0619cc70318da4a9ed2e8710ea392a598871ed8e91938499947911ec712640d2731814e8f2d25b273da5daf25)
(br 134
(k 7 10 0x31c22e959cb4c1e28720da67d05ace51e25c874c8b525582eb13a197454944c997053e8c132d6a25c18cce46e9e92d1c959a7274aabc1332706593c95054e8d32bceb11e494f7274aa4425f2712d92a3c3eb053a34c4793225d820fa7b69c9c4cbad2ad7)
(k 7 10 0x3ac608a165abc24e33a555f252068d9960ceeb2bc57c6c57b2cd75089544c40c974ac240de49c0c8f4eb5e4b050991f509578af123959222bcea2beaa7d9888324e3aa0a7d12e8991f5793993a564afd))))
(br 99
(br 86
(k 7 13 0x84b9484bd41cd161ca7aa6a52c7c399bd0e4792509db064aa524af50f52f94a43893a3c5254b1f39c2408f328f75f37892a3d1f84b5d2f2d1090df1345872a850e13292c4c92b5c72a4b094bc8c7a922528f54950e4e492c9c7acfcde2768492d939092733b0a59cc9d820a20e709328739698daf2547becf1)
(k 7 11 0x32cd1494508af68bf4788fa57c346090512d60bed1e65bd4509a64e8789a6fd11f053e8a157931344a152ce420a9d86847c144945d54947cb582fb7aa441f5a67d87d1c43eb0492a3e5a0fa47c94435253465b078290505d1ce5afb02965a8f7db05ead709713ad36b847c9413a96b5d1e1492951f2d60bedea26509096b5df684d2496bd542e5))
(br 107
(k 6 10 0x34c5792524ef5434599273186f18cb314aaf92cb52e0de971257292d7aabdf629e9512d4aacda6c1)
(k 7 11 0x25cd132cd305abd4a365bbc83896c1ca3a0e4ae4f2507d959394950741a8da220d2b0fb96b944a8957d86d0ea19e72959f56b251454b4fb4a8a2a5437927319f56b0d25a7d92543423cc72d5abd58212a8284a98d6a77d1c829ea46cf14b5395a87ecfc9137cdc494d17e84ac94d18286892b6d12ad35ac1c3c4929a3077e89ca541f64a68a960a7aa1d96af))))
(br 139
(br 105
(br 114
(k 4 5 0x17ed71ae5fa5414ac79797ea1)
(br 134
(k 7 11 0x935a92aa725e12aa73797e7309511d498cb0b2a337ad54e638cb106c15f9f431cbf4e84b94e78bbc5f9ec24f2d25acb5392732d7e6f4aa442fd3a305390c15faed2a87059926c10be4990ea34e88706fa891a48c539666f05b19e9e9396b052ad7)
(k 7 10 0x28cf232ed278c9446d0a29c8765a84518a365b440e69cb4465cc43788352c945194228c49c94fb1d5387d5fad444cfa13965b1ca752891a1c599bc5fa4ca56b865a9cbf20ed74a87d176871965190aa513251b5da305)))
(br 119
(k 5 7 0x16acb2fc56a36183273ae1a2fccb7ac8c1229986822cfa46d2748c955a037c955a9129576f1)
(br 84
(k 6 10 0x1e221df6d720a3d4b553b2c047a0e365d88f2ed970513f3ea5a35d3a12da3a3e36fb7ab1c728e51323c62265c362623ce56b92d46c8d9ca6ba048da6423491639235db2deabf)
(br 70
(br 95
(k 6 9 0x8d997050e6e507322cfa49d1d2ed0e415222edaf0d040c972364f488a1d752d39cc5caad0bb1cc998d8911cc49c0c91926972429887321e5a4b646bb569030e64b52343aed96f5)
(k 7 12 0x294c114a4789520a88a3d0e1e282a467b20a91a5e871bc788f57d86f82a3daebb20a14b0547842a071d2b47aa454ecb04bab5373c54a1e2d71226ba47458688714a851439186bcc5f6236a535e5aad7290935c11b32ea26f24e3a41daf0d0998e9aed1829374141f685538bb147a7c1472976fb47c6c4be5a11e434df1b7dab442a8e5db2deac7))
(br 147
(br 95
(k 7 14 0x7d0fa993044b576950c13ead46b82edaf2d4a942e504e9c6360e6d77d93b12a2ed32fb13a495499687338c6c25c733d8955d90d0c72d7db068e11b1ece627a96a5576c191bd412a8f9d82daed0e12a4bcb44c813cb378c95224b52a553d92d0e6fb498439ae4b96c3d9f67310ebb3191d25496c94afb96b20bb92cb6222549eb94576868dbd646ad)
(k 7 11 0x15b2d3ecb504ba46f55a8568ad72a445689715a729ccc6f51eaa51d624aad15ae53d4e6126f551b5df6c11f6bb14623c7aa0d5a0c192ced2e0f68dab4e59188693b1ee4aad78823c31d646b9be4aad07898d1ea506f11ed72955ae51ae14e4bb04ad10e3d85d4f4c68fa388f52bd5f6c7))
(k 5 8 0x25ce59197e82c24729761ca8f7d91d39481ab4bb5fbd4176f518ee57d8fb1ea72b1cbb5fa0ad7))))))
(br 145
(br 67
(br 95
(br 86
(k 6 10 0x53a4a7aa12730a1a6a8b39bac3ece6c71f622d25426964d4f522cfb095a1c25d697096957475fb1f4587ac84fd46d327d87e88da1c7e12bb0f54c94e849f727)
(k 7 10 0x75a36650d732b046b9d68da4e1aed30abd25828d84a542a4bb8d8af31c45bacd312abb65c142ba8ebae5e2a4bb8d877abc77bacbb6593521a84c9cef60bd460b9425cea86839d549d1d44c612e5508a79d505494fa14b89a4f4f10589c9486c252afd))
(br 119
(k 6 8 0x12a912b61a7ab040ce8da84698f6d17e92744c25cf145850a16371d56b1c2963a7a91b1d6569eb338688b14ac71e2af122284a2c94d18eb4dfacb)
(br 87
(k 6 9 0x2ecd1069886c1d1a955d9c43954234d769910d3f42ee1a8d4ab0414305434f546886a5463a95a624a68b4cf110d4aaec3c446aed2b1f0a152b1dfacb)
(br 99
(k 7 9 0x2b4cb12734e36658d132cad2fd3c568d1495fa0cb469a71d868d33f4d7828d389cbc4be0a285ca39622608899f7352222ee5e426868d568a521a82a359615a929a31d0ad284bb32eaf1307b9d9965dc25fb1f)
(k 7 11 0x254ad29d82234fd65809efd92a1ac132da615a212ad608869fb094ac7d770715a0279f64ad32cd82f712e6982671f4da5c4be1ad36082553221a712358213284a54d183c7c68823533054352b2f0fb9784251a9912d46b463e37ab576d7)))))
(br 55
(br 130
(k 7 12 0xc72127a8f76b93615ec78d8eb35cf50eb5f95e53a349b9787b9af2569a641a31d0f6d76391321a68c74d769c1c3ad7e2549b2345151d83b4d5e2bc469a6a563b2c2aac73e889a12bf4a82730757b2cbf0a553b1d4229cc72bda2fd)
(br 76
(k 7 14 0x4d89b6bab45f893a458e2fc3daec3db1dae2bc9b3bd6b1d18e6b865a0eaf2fcc717663b5d1a35d365152f0916394f1b1a263c1e4e3ac639f49177c342855e10956aedae1aead2858ee517e35e6a0b35fc6e4e0a722dd6bf32ddef514e1f58e31cd315a915f87d284d1142689d4e52555efd)
(br 148
(k 6 11 0x6397e6b93644ddf2530456c6c31e1acb12d5a877cccd349e1b070f749e6231c3e92a92abe0e2bd278682b47d638e55fcc483c3612fd)
(br 157
(k 7 11 0x1ae4d9df2513669a1ac10ef608ad5f85fa54e524e77ab4ce3dc443055e24a86b054e29c7b63bf434486b054e21ac15f90d24a2461b4521ac163c6c869fa34d7e7787d2b446942a563b2c12eb31367e9dea70fd31abd822bd96294ad3948d0a73e94a57bf44891d52bbd8f07)
(br 175
(k 7 11 0x850d786b045398ead15e21a569eac1538ad2447d2bd8f1b084a5ca735d8239449d5a911ca22cb356a94d763c1c578d35389129452abd8ecb0bb5790a6095a2bc56afc34d5e48b1e361664db4e0e2fc9babc57b1d96750c71ee69b5e4a35c6ba6c53936ad9784d9230d14e8518ead8d84dad4f565832d22a70d36ba5c494cb5696a9b8389d25c1ee93ab57e912bdfa51)
(k 7 9 0x12f12786b045798e31ddf1b1a677b2c6390a2b5093454a25c6ba1484a561a15ac734dcb0710d9387d1a34589a628e93d0a765cc54a24ea2c34d117f3184bf48da0e47426d970d77865c35a6554a285792f558eb44938ef2fcc70e265abe8b0d19632d8e5fcc5fa75))))))
(br 73
(k 7 13 0x27e434fd14a5ac74f526426da70597a9cd714a82b1c23ad36589123aa563bbc728d17e8d14c824e7d5ac34f50fd1af0d46883cb493c356a9560abc49e1a7a88b1cd5a12b097e8f5658728b52561a49deac118ecb0f749ce62447335d2ead9d8e54347ab2c3dd1635d2e39ab4578e584bf65215b1d0ad254b593c345692afd0ef4ba3693bd5323dd1b23a6bb4c639a6cb125848c789bf60abf)
(br 95
(k 7 11 0x1ca5aa843952ead0ad7ba4e9516a4a92556a4e24a7ebdcd30fd4167e3f5ee8b899f45692a2b493a55669116a72893a561a264a74250d1f684b955aeb12a72899132286e5848849c64a9756b5c135235ae972ee7e1af0932c77b052f758ef8d88ec6c4bab44895f4b87d4351d4cb064ef5)
(k 6 11 0x2ec68a9c1dceb2cc971a6598fb15a7ac252e4f6085092a56c2456b44468be995db5c598d74b8468fa56a649d15a9124a6895aa511a9fb5cbec71a64b852b054e2958eef)))))
(br 73
(br 151
(br 95
(k 7 10 0x34c4351157a4e1af0d445a6fb1e214e3c516fd578fd63a4f1303ecc5fa829ca20a2bd6b1d2461a116939cd5a0773995e63a35273bdeb1b08296a929f63a7286d1f443a2c24f258e9cd5a24aad48882c747db9429d1639ab5eb03)
(k 7 11 0x434f524a7a893d2e1aaf072a9e4e1cb2757893c35aefb1ee6b89b24eaf5ab4423675bc5de1def110d8ead48ec15eecb065a960e3f4f59b8929f435e4aa5788a7344a91ca6bcd427313509a2fd82b1c1431d658f7435de1caa5050bdcc152886a0a7d5ac754e0fb07578528a521b0514acb14a82b44fa50c74e56390707d92c1424a7d3453a4ac35aed3))
(br 163
(br 95
(k 7 12 0x49c234fd868c14943e95a4abf6124940c13ead4ad92c2492a5aa5c364ef7111698f52b45a95b2504a9eac139c364efb1ca45927608f722c255e2236970d15ae5888952b5051824795a6bd2ca5c9c2b5e2ef928c76587d4c455d1665a1c3888b5692a990c750a4b057ec4c8484e96b1d395421c4d312a2c3053ebf64a13243a543e8a282a361a24a9122643a2c9390e73568611cc8d0b392a5a7dc9deb1b)
(k 7 12 0x8d3f45a9097db04cb11d9fb4c6888ea268f658929bda6f709284a9eb2786becd360b5c46e5a46da644c69c6e0a20b1b0fd82c4e7e12552bc426b2502d9f64afd32e261fa7d24aa53d6370547b1c24a7e9e31310d388fd3e9a71b63824e7d9291b7a91b4ad072972786ad5820a59a7278da0eb568abc5a8cb7881363e933075ac7483bf5a6ef))
(br 95
(k 7 12 0x12507d939de9935cc113a698e64ad5e1f6d36ba54699ee23e0611e716b92a2363665c143043061a34e4a7d418af196609f63ab52269391d35c8eb060649c8e922c78dbd424e9524ef560b946b88735d3a4889d24a72a45ee11af7103929f62546d18e13273986bcd49398221e061c5af2522684b948192593bd52ead)
(k 7 12 0x8690d7db04d1097598971f6a76099621ab53455f071820a786b0460cfda620a6f09582b4c871a73f1e282a3d961f50d3455ef7083a2212a7ac9e1afb21ad360b5c4151a415fa46da614e7aa44789a67d9f852bc41a2fd8e9af05478729c4435a6829f4d157b1c1fb1d6381f64ac77886596b1d1970d3f5a6ef))))
(br 67
(br 151
(br 95
(br 125
(k 5 8 0x2bd2a2be0a46d037a9ca8f1ae7a92786a643d606ad)
(k 7 13 0x47481ab4206659a8757e87586903274fd4360a4751308b89ab5ca24f1315a2b597037ad748d9de40e6a1558e8eaa110344e6aad2228d878aed5589a55fa15a751de6999469a4e28ea934c51d168d8da561a44c8ec0c34e1b1b82845a54ad7292724e54c6c72a3b037ad3c196c752c6b9ca56aecfd8f825576fd49e2613a4d51156c747295b3b2ec56b2e0725))
(br 105
(k 6 11 0x32c83a067b8f740d972519642a844e54640d96d101f5ef1d35e4a44c81c75a3051135088e94a7d9891d2ee4a474bb68bf435d2a08b89a858ee520a4289b35d3a2bcbb12d60b5d2b0d)
(k 7 11 0x3f4868898d18ebf66ec710a0551f516ad2154a86b2c819ee254d15d8f72bc528f72bd1b1d15ebb65852b44a91ae7acd4929a2fd152378d14954a35cf59ad7d8f0510d3e8fd5095529477c955a44c869fa2da5437a4aad5d85da550d23a92892c75dead65bc449c2224ca352a38abc8284a95b2d86b5d76fb)))
(br 95
(br 136
(k 5 8 0x1453048fa36939f6950efaa840cca2ac766a1aec73bd0318277a072792ab41c47949c84a355ae5)
(k 7 10 0xfa40cca9d15e4357695086c9d034aa3c63a129288d254f511b0d13a4acd5331b0bb44d037a896a742375577a540efa3977094aa361ac108f97695829eacb2268d8f54963e1ea92c6dde0c6599bce512b0d93844d1b63a34494a4a3b095990963c9c93bbe8e49cfb0c79ca371323693c244964e50d1b9bc0e6aad))
(k 7 12 0x5690949582659053c577070f11470534d96f720a69882c0d070ad78c7d76494d360b5c1e282c1d2a1e223f35829fa69a544948d3f60a69a959643582af1117d90d6589bc14d38d91b3dcfb236659be9e12581a26f10fd435ef05212869116bbed1e1c432d4a7d1a6d11968d878c4dfaa15787ebc4a69fb053ecc11e282b5e3ec711b638fd6594512acb788cb08dd55822131b495970d22612b558dbf5a6ef)))
(k 7 12 0xa735cb50eb295de6b8f729d9624e6b91d4954aad63bc423acb7b88ebdc52b454e6b81bdfa68a9429d1a40cdef50a746b5d8f0501eaa393c35aefb04764ab323ad1528d121a9b20a2561a5452d2ee0eb36bb4c2d50533a4e2d4ad1def13f47ec151669882a4e9524ead488b53950575886a547db947dab5ae3ac8d98e731d61329139636a90d77dc9deabf)))))))
(br 99
(br 139
(br 130
(k 6 9 0x28480a364950135d39858d70d79791d83a4ad169acc32dea12e8f80aa492a723463a6b8a31429932d76c5)
(br 105
(k 6 10 0x28d3d087608d10fb2551b5c23679b49e2266621f44c946b368899087a488b32e7ac150c74e50cb0a160cde3a22a4bc7d4990ec128daec5)
(br 120
(k 6 9 0x5d84fcf2c506f16e5f2756c9492892a4f2f5694308b56cbca36bc541fc11b31a8a4f2f25e51d0d5a49e4b1d)
(br 125
(k 6 10 0x96a3c4062a07f154ca911e64a4958aad02b6067fa1856c964e6288f1229ba02ad3591118a93ab472a3d0f3d18a224b3314be4788095b0b15a8d24a9cb14dea3)
(k 7 11 0x196608fae53148aab4454899279eb955a0799eab58a182f534441d114693d0ff25938cb182a385ab65a970f5395154f55a22aad4686bc5456b96161171d4f44bd3d3584be7b1545ab58a044cff3156a7ae50bb32e7ac59181cd166597646ca4cbe4e46ca4cbe16ad10e46e4e2932f85b065aa1)))))
(br 133
(br 130
(k 6 11 0x20451939478af65bd44e682789397eb144c9967ea84d111e4e4855091b41c96c95a2910fd4c996e524a4b60e3149ba26a17eb5c3d6364965b01)
(br 67
(br 86
(k 7 11 0x424d10fd4263e77848909495831f10988bbe5a972128d9097a897d05097e941425ca1ca459a2a0cbe2a27284b9489bf4979df15918cb1973946c3be8268d2c68cbe5aa10a0cdca0c4dfa4dd138abc424b27478448b33757896c963efb)
(k 7 11 0x34539182d7097b4e4a1a725ae9aec51826584065ac15094721212f96a3e4a9135da612d24672a37dbd4659828084cb2c96b0542e528292869c9478b14a1a3941425137284be6e89a8498a2608f4bcfac192b4daefd))
(br 137
(k 7 11 0x7d1826bb141cb1f2b90732cdead1ca56a344c8f539435cfb15608f53943f91e2b939379375065f155693b0933f8de918d7a0a65faa107d4594628c394fa99578929256b9ca7d1bd1ed307d272c5037cee824cab5faf1)
(br 81
(k 6 10 0x3943791578ab44b5ea72892bec3f4f2f156ca4568c13e8c52b5e23d449d1e24d2d1f55e32e5f2569892a025695c3e98a56a026f7d9d48a9ca4e9fa99)
(k 7 13 0x494094b5e9280cb54262b0439498a4ad77ea649aa5a46d439485b662fd395322bc7a9fc9712e35d165720e6fa092d405f60c72d25afb92ab4688d74c529022daec53d5820c68b22a94a766f56d044ecd78ab440e76d7e89b9aefd454ba99508d131422e9296a2aad788f535c60a6e23caf65d0498a6435e2ad10b31f48f6bc95a72f)))))
(br 145
(br 67
(br 101
(k 6 9 0xc50c53f5424551a284299f5a6af18a15a9b31542468284729f62b1369cbc1ca56a6c8483cab582c54b8c1224ad11d609f4d146909213434d484b1445a12fd50c7c7ea2a4455a808a14051b34e3aef)
(br 86
(k 7 13 0x92c7c7ea22ef014315629fb13458f65d901495f75729e564456134918284a2278c963e22ddf430594c51544d1644cfa6884e6268b22622e2a9b5088aa6c89aede32f1159b9de7d8505fa8acdd0122a93bbd431b)
(k 7 11 0x12ec51a2ef404629de51d1d2ec5dbc64afd11d599013e9a23bcfd50a145da02415ae2248eb1622394bb7e8a1414a4a4a77a034b26c44aee5e34c80c14a18da6411a9b68869b5cd1404fa2263b8899e48d4dc740f6699f48d8ab5d8a44d011498fa0277d0c4591d405372f23a7e9de80c6d42c1)))
(br 130
(k 6 9 0xa11ae8ec04d11a650897aed8a1a662accfa14e7f8086ba3ad128441e268ec052699101284c537b2c5393a17678b148e9aed1405667b)
(br 123
(k 6 8 0xa7077a455a8b0d328532404d11554f48dcde3aa160a4c2b5de5388ebbc4d84cc75666bc95a61af2541de27b)
(br 137
(k 6 8 0xd34c95a5b07ec1cb7cbd5a8b132bb26a27e976288d2e2a17e87d69b2c3c4a14c8688d7344fa8d1071cafd3fa5ea1608c53f59693)
(k 7 13 0x222609a280c74d734c6898a56bc4a10729770745501939ae2b43051ac527aa1345018edc42b4fda0a5a2b5e220265a4d42750d7378ca78893c54fd20246cef49c75429924a2b6224944e8ad1a7253bd666f838319331d8083f55b1118a56872a032749860a027d1faa1314969fa2ce4ead37c1e7a25a24ea78ea4b070a74955b114043f5426295a92a02751250fa49d431d83a2280a665e79)))))
(br 73
(br 151
(k 7 10 0x2025560ec107ba371d4c87ec6c7ba371d206316371560cdc495fa4890718a315257ec4dae4947d3463af11ae8a8809a3513f468b163a23ad13d454c06361f4a91e268b1627051ee4552524a53c7606036b147d6bc94196c1628995094b414cb68c760e03eb463b3723a72cc453bd636d3)
(k 7 10 0x8ec0c494fd7884dc9450bf4cb82c4c9b884bd5256988f1013eabe0b1b20e23ccb08dd3e6ec15081ae7bc951f0312532cef4388f51c6da6474a11f489b14d10a3839ee0faaf89c95e23f52524a314a17e997130d18e8c592c1c5089126f1d68c6e0b3b))
(br 67
(br 151
(br 105
(k 6 9 0x11d0c532e22f726e136598c13ec764a1a2508fb1d65c0c629ea3141831da7bd5313ec6c6585098b1b32d3bac8cb092da465d563ac13e8c51f55313)
(k 7 11 0x11f1ea49e031b0ef569822871f3bd97150fd81a3a474cb1a2a0ced038a8fd32e264ec4555a7ed0637370cb2a5ea1e46f628729ae9918a47d1ba4a26fd32d4232da213654c6c4dc4e03050d12228ab144ee2aad9b83e95a7923a6b9765696c2b622f70f70fa7956c0e4a25a92a2aad7783446f2a2579f55b3b2ee26f1))
(k 7 14 0xc184ab4d11097e8ad3f6860e53f63e8ec248fc559650456c263646e5aa103de4aad316220ad7bc9606152136a33ec944c8a9929512bcfafd89bc43147d11f62a8c37a3e4a1e2d70d78fb14a17e91f658c528637052227b87b2228ea3c3d8304fb1d05496e9ed747c96060929f5ae4da3c3eb2e264942ccfe57cdc8ebbe36d311f9c88f11e9135c84ab51f928ad31435d1f56c9622fb))
(k 6 9 0x31459937011a27aa345b1ea808bb629bc9294e314b1ab48e2b4de24abb079538fd49e4aad2dbc46b91d68865a4b1d35d8a7a8f5494915491b20668a37490989f63aef0d18e8d16b90548c9566d3))))))
(br 93
(br 127
(br 67
(k 7 11 0x51a6c23f0760a54849164f62ead0ad6091325460b15fa1caad15afd22ec58386290a4055b070ad96a2acb262fd035a2d5a35c614a98ac146c8c7e8fd1967ecf52a32dea223333f465a0f091114caa4609971762b4c978c583889315175189122a96c4445e2297c055afb)
(br 122
(k 5 10 0x6ba8c9a8a13ecd39ca3a25c9b09b34e928fa2e9512ea396b04cb)
(br 45
(k 7 11 0x3951d4b48e89729e5a7d865a9d6b0109928ccb9e883cf5ca1012ec1ccb0f67dc448386380b065a9514e1ec53cbd8227a46a9d9627a96b948bc760ea113d3ee2225d1d83b144a98a1494ba565a35da625ca734c256122129553cb542fd)
(br 177
(k 6 10 0x889829527aad0a7658379df2f56837cbd824f5faa112d20f1d80ad422f135084ca2f13628d70974cb147e9964ca867ad31074a862c45079e946fb)
(br 34
(k 7 10 0xad3153d16a7dc049e8b53ee022d18a3055a25ac12b5432910718afb34e7a48cd38e9fa9922a8ea5a18a97444cb9ec5c34dae2d496a854e2b4c54046998a889fb3d4b9ec568d39e9014f65a196a116a2855e6b9233ed4f2f1966095a25cd37ea54c62b4445f6255a650cf4254c569bf424ea1978a169c75324551d4b462942658d388cf62f79)
(k 5 7 0x2650722634d2b170d383abc314ad7d89569942d715a4b4fd50a2635c91a852aa7))))))
(br 139
(br 119
(k 6 10 0xf54943786594725444c123e50ab52f2d24a494a36288aa5a972766f56bc4475424f52a424f124a8e865983419ea5d8ad3)
(br 107
(k 7 12 0x20d8a469eca71050a3628c556bc4d327a1c4b5823ed5a18241d432315a42bec42b4e7a2660a1424a92d49539afc14414da598952dbc42b5e2182c55086292b1146c8c4492ad33d883c141e4a3629154b55af13ec264c14a912d3439fc7d9a61a662c95326096b5692d18af134c62c14f649c829e23050ec534e5e6f)
(k 7 12 0x9543c7c4394225ae5569fc4391d50b4c8f895a7a76898c64250ec50b515afb9786595a429f72f22225b312859625efb569bd1a3ed054243d5f6c1246789f6ad25a8290542485af9130a19ea129528705919ec396262843964efb97a0a6f14356a0a2b5e22b4857da1cfe0a19e9827f13d50a632f27a92912871bda6a7)))
(br 67
(br 107
(k 6 9 0x494f1a7c0c4b64a3c69f07056a65e31f037b0489a0a998f84c9f67f0e54cc7e0f230de5386f828c51fa538de1bd16ad78822c9f0769862c45f72f)
(k 7 11 0xfb8d83f52d78ab423646254c582b2e3e1a6951fa69a24c10894698acb1e27dab65eaf09929e0a788951f629c56c249e829fc23a8b6087ec252a254c162c7c1832d24afd4a8998087934cc162831a352727a92b1478bf55aaf918a74145698af10c5578e593bec2ce4a4951262b4e5f07))
(k 7 10 0x20e2356a26289bbde216e0aa70a72d9053791369b5c22682de4fe314958f84aa267f4bc2dc14255053facd4e32c7a89997c9d5e2231f414315016095a4ccbc88a4a445134154e2550524f010c58e95aeb4c9edaf23))))
(br 101
(br 87
(br 127
(k 7 10 0x770ae83a2c2b5018aa9c404c215ac14062a8713d8494b4e63a283397e8ef3f44d4fd91d5c7ea9c1dead3e8ad3bdd7378aa84474fa1ef2d47542475a21072d7a91d45602b50849a33d4189b9d4ae3f43ec760e07d7ea2b4123b090a18eb450ed3)
(br 133
(k 6 10 0x1fa49509969d496cec69a8c2b8fd4ba0f1325b2f24623f594be5a3f52d69a1c4192d958a1728fd4b468a0ce523696c060f05)
(k 7 11 0x11a629fa8acdc4a98a9718a7e9a70726a4258a778a74247d7e907092c1d2eef96862c1c234fd3952b1f829a62268acd48e95ac511a62c142627d72a5ad397813c6356b1450899916a19c92efd23a2247ea85ca0fae531b4c4cd154688ac7444666304a1848a18aab58a0a733056a5ca1aba2dfb1f0c24cc88cb4fd4b92d44501a5883053234a175ab475a9f0123ea7a7b1d8abbe4687)))
(br 90
(k 7 10 0x24e5e8b04cc565e8bbacf722e42d179691726e938ea8c3ac96a8e2e8594b4b4d320669c4c45e0245deaa37f880a4b0523aff22e475fe5b7ba3c20b014695228501396167b8969271722ef777a5c828819cb134151a415a63450113134497a863a1bc448fb2f72b4e2e40d137f8d325b0125e8bb944d90149537318a169c75eea7)
(br 86
(k 7 12 0x22a8b1168188a87396bac8b778e522c689172d7ba8445a9c09e9fcee5a8587e98a999be462772d7b81be5a8d06d9ea46c58b90b4b425b091bd368598a22dfa10efd99c8e3e22a8ed4c05988c1d0e28c87858c12851f1ee598bcb44a87aa547aa3a879987ea5a873d69645c21cf3151010b31143a2f2d75c8dde97)
(k 7 13 0x23c3f4ea419ee20dde971033bcf71fe3be2e8f2067b881bfcf77ea9d423dd1f42d171faef027a7f3b42e0e42dde3be2f2d0469fa62d2e0e3f51d8f810f3d8aa5af577c8d2e45cfd2aa629431d1fa284f596922344c511684a2e68a863aff10648bbc2228aa268ea1dfe10f2512f4398a5553d50c75ee8f1fa344c52863a45dee48d1777a5c1f443a863a475ee1494f5431d8ba9da6c1))))
(br 96
(br 105
(br 107
(br 122
(k 5 7 0x29e8725e51bfc7da469789510f2f3ec504ba1f672a37fc549295f21e5b0b)
(br 98
(k 6 9 0x111455072228acbc8a90737c8c8ea2aff20e8aa1c22a7f20e6f918839bc89a3e164551d3dc359353dc4dfe971262267d9ec44d1687979fe49d3926e438953fc562ea3)
(k 7 11 0x8745c8b18c43a16458c76d1139d8f797a16fd10e7fa26496164b4fd10b48d17969fb2525e918a38bcf62a9522625c8ba9c3fd2f45a1e3a2168b9fc85a3c89bfc22d4f2f8aa8429e5e8991341cff45c4f25c9d94246c0d0e44d1751845e5a9544d2f29e91a5e8bcf49787d8ba8e2ad1)))
(br 83
(k 6 8 0x12a591ee839f48e895bf44be762ab2f50c75ee931de2848dbd5220b2793d4d12863a8708392895cf62a164d106da492f9ea863b17)
(k 7 12 0x11726c68936f7045906ef6283466e1f626ff1de834da1c2451d7f885c9492bf4519fe43c760e25e24c879dc951d7ba3c7e822659629a250a2c9b8e83ac8d1722692a56fd117629431d7b895c8c62c5dde1427acb4fd24422e92556264dd13628a344dea1431368c75fe97)))
(br 87
(br 125
(k 6 9 0x4543b909455231ca929eb2f4984b52ae53d43bc55ff2725649e2a2542af1593cec8da4f2f4988aab5fec50ad9686ba3c96c1d2a15a5741c9ca5727518e508b3acb65f0b)
(br 90
(k 6 9 0x10b10b4788d3bc2da6e6325b0b3ec0425e8f31bd43d64e22dfe25f2d85a8412d474fb274991d7f9154b616d1)
(br 80
(br 145
(k 7 12 0x12f1013d64f1b1ca62c1c256f7b089da4f079ebf4968939df2d1331d3f4d625f353bcfd45bfc8d92d838632665f0b1fa15a47e5a7e9ac8fa2ceb42eae1ac629fa8b18aeb42e5e13d35a16e527afd24f1d8387ec1c93c0456bbe3687)
(k 7 11 0x55d0708ec254131c6c3f4ef83cb48393511675b149da36fd9bcbc4752f95875d048e9fb3323b0935846c551d3f5164aceb09ba2d1f426ae83d2c3f516398c72f96bfc8383d6b2572b2878d8729fa8aa2e5e55d1b41c8da0e8711fab8d18da0f4b12921d1668cbe5b0b))
(k 7 12 0x3190e7d202729ae950fa4a87d35cc611f298fa8745ab4255ae22d5a3dc8741b14a58ad3bcc53f4d63bd168582b5fa3fcf71e58a6b42ed615a8d314fd15a629257e9ad0bab8c53f47e86f21c79629ac629fa8b1fb0b8387ec1c932468f83be972306335cee0e8708d109aa91e634a88b1acaa91e63116ef56bfc2b60e24a6347c2e5a97))))
(br 83
(br 125
(k 5 7 0x12722e7f0ad4d8f51ea5d0f5729fe4f2f13d7a92e3fc4bcde3dc9cfe22ad725a56bfd3695)
(k 7 13 0x939df171de7f9ae3d53d1de7fa4ead3f4809f4d74a8fd49e2616c9b1018e8ad7e9edef2323626f1d7b87bc75fe1eb1d095bfc809eb2f39cb47fcde4e1fe6321c4bdfe8bcb40db277a89924e7b98c878ec8cfe10e46e5f2d7791b07f3de763de5e16c8b7fcdd237ea844d9de12780bfcc610139c9c80916ef8b880bfc939df1789891a5680c943194226e6380c75eeb5))
(k 7 13 0x42cff4bcf710b4590b7585b64b0725243bfc21e970b4bcb409f2f47d0b445d61a31140427c1dee1ee7d34529266a59ee25a954052583907949bc839ee99a1c7f98d2f2325e3fc75cbcf21166f1fe97216919fd2afb0f5404c57f911454889278aa4c2b49b234c58abfc939154689397c7f62c5df6a3))))
(br 98
(br 87
(br 86
(k 6 11 0x1e5110ea43b444388b25c8720da2fb1fe41d2f378eb2ae8da0e97cdcc63443ca2c8388b8d87eaba8aa2cd197cdcfb43a8422ca09bcf221c3ad2f439e64a0c62373724b2f439e62af1)
(k 7 9 0x7f9264b9d425e16d72226892635cd1859fe831ae11f3be768343843a0e16f11251fa92c1e167f885c9c21e22ff4180c741444fa49515415a30b6bb4c6b88d35e2268859c44439848590ed16986bb460a42c3cbf4831a245b5de2a3))
(k 7 9 0x10ea31de7ea0e4c8ef3fd46970ff41a3c7890b69843bc43d91e494fd2624be231d43b4dee11b3ad0e7924e759bc88840a22878eb4ddeb31117f91e3d810f2569a3c508f74b8f142d1612f9ba844be2a48d2f92bc4f2ad4d888bec11792a1cfad311f0f32f438454f2ad8bbc546d7))
(br 90
(k 7 11 0x41442849e8e8bc9492a2f0147bdc4b445e4af71258bc151e4751325a4b602f711b0583a9c899ee829058381ef3b939de93080c9e5e82c2e4aaf101859ee3bc94a0b0b57a8c4c917518309a3257b8ff0d1928d18e9ca82c1c23a61276a3b464af747885a4b271429924e49da2a31125091d415a307578415a29345c7a9431d050c75ee20ed182a3d4ed3)
(k 7 10 0x6520e569ae2bc8bb5d4645deef1057a663a10a4592d3f9eed712f41d0e85abd5aa110b579ee42d1d838f74bd0728daf0523a57847c760e7b8f72168bc152f15e97c442663a25a8792c1c0f67f8ba8daed3))))))))))
(br 127
(br 88
(br 96
(br 114
(br 86
(br 85
(k 6 8 0x1414444d5de44536791f623486bbe2e4f042a454e3bd1729d0e6d0791b50e10d2f9e46d7e88888f90a1a791b5de17c2fa1d1a8b)
(k 7 12 0x25c4ba530f379f69b086a2d0e0791c50e26c165fa38a1e468b0719aa4e77c5d2e25df6bb13626c388f28b103439164b9ee1e26c39c9df6a72667d8959cc4b9294a9ed4e2eca74387d9cc12a53c9ce63d48d3bd2e7b11ebb8b84b8e27e89bbf4ef48ca4469df1715f4683daaf5f4cc989b5fa2730d77a1d16bf))
(br 134
(k 7 11 0x2d416a7d93e628ea34252717d96a4692d234fb5da54265562ac439bc20f2343a2c4aa651a234957d835ce24aca56a9b13655943252fd0f6a1a6e1e4a40cb4394a6df64756aa704396a970ca91255de13124556652551abf)
(k 7 9 0xfb579765fa345393643c45a6d1a234a726d5608b539c44582ae868b26a357e1364aa5ca72ac0e28b3a88e9351abf7eba445d7e5a92a1565aa3e1625c872ac55ad53643c42aacb51d2a72864bd4338afc9b8e84d92a53a5c89aac4c48ed05164aafdfaf5)))
(br 134
(br 74
(br 105
(k 6 8 0x49b5c3ecf697126226ad2452f170bb296d784842cde9748ca48491943caaa52d70fa84a2e45e0ebbb28879ae5dccd171ae5dc266a87)
(k 7 10 0x2ed0e8ba5cb511955522b288cbd5099aafc579760ce87abcd72528b893cb51943aed2e2bc12d5e6bca56a710ee1be0e1cc399954e6b86b9ec4890719cde29cf729212839234b5ae874b90f0389f652d75aa6c109569cc7d21e875f89924c84c3d5e1cc87a069b25243a5dae0ae6b9f5090ce6b8ae41e1329123579ae1ed7e9908f3ec5c1c494984fa4d50784a1d768d))
(br 90
(k 7 10 0x2aa8d4e4469a64d8a71169b38c3c5194e1dd36d70ca4b523272ab38855a7423e2e2bd572b2c89b1a64d96426c8b538a72bc9b658cb116a723d567187840a9c9b6bcd44e465946539372914e469a7173e84ece4538a324da71714e4daacb25155107747ce443cce0ee9b6b88b1169b116a725ca45188b25c45c3d4f1709b5390947aace31d)
(k 7 11 0x274424bf3691a156710e64b90e8d45ab417e558bf43a45de2fcab55443884c3d576522e43cd784cd4ee12e21c975f9a6ef56994156675f8bf6b8879567d8bf858aaafdde69823b4591a1e8746a2d5a8517e1571953a6a26cbf4e8bf3e8ab22e4c8ab7da743ed367d3b87ea16bf0ab2fe3a46535879355da1426d0e5f9f442d7e8b87155ab51612ead46499a4e464fa22d5a2147d5dafddef5)))
(br 122
(br 119
(k 5 8 0x559555fa744e817d16ab12e45afd5b210bf4ec642acbf8984ad0632fd)
(br 74
(k 5 8 0x2fcb5938fb2d537211593889b9089749cbb8bcb44ee06958bb40d2b3f6829a8cb2ee2f19)
(k 7 11 0x9ba096a197178ca749aa32fd12e32c9929d561acab0facb5f865d0d6b1d029dfb414d6322fcb516aab8e82566bd06bb194d438cb4506322accba1c762e811fa878bf1fb0f9a8b51fa0872cbf682bf2862ad414c5fb0f8e83ea3a8714eab8c8ad47496cd44d50f4ea5a207438ec662e274ad0bf4e8fb1926e428b)))
(k 7 12 0xfb6535e2f192542562ee907d14e5ac0e321968d74853aacd32fc34c8da48d38382ca1d21889352fdd28b56c7432da61a7310a71562fd0f43a2e633556852ca5357487d14ea58c83aafc17e752ecfb192520a722e2284d566aad7785da5cd32aabf12ee917e6992e505295d82fd225d94f292eb418189dd045795d5157e4b94f2995c652afd))))
(br 101
(br 130
(br 117
(br 79
(k 5 7 0x2743cd0c9a92a9b22e45dd2a928255e12214cd538872543c942cd2762f1923245e1ad3)
(br 84
(k 5 7 0xbb4ad0f23286bdc23cae2570d7bafc45abc8ca1a4f50d3a61ea7)
(br 74
(k 6 10 0x9d12b43d4e4657e4ad5e0df2b04b1ee870f479c429e1a9b11e21c7310f034592b03ed76566157843a65175da342468b2bc8786a2ed3)
(k 7 11 0x136870b233a9c699192354e3a446c651e22e8f232870cea7818465ee8f0712351f170e22a31d46a9e1a8111a5c88327441b36322840cd9cc654274a9c19b2b8ca3e2e4f4b921e95ba495c660621c388e65150a8192b45e72b520650e3a45d234ae8a8d22248d2b38b361a8b))))
(br 131
(k 6 9 0x8cc84a5c3412a8d8b84aa34fd6887ea853ebb16a2eca5a6c9c99b192a6423f5a2af12a2e47d25a1647d9ca562e868fd6883ea550d3455ed3)
(br 145
(k 7 13 0x1d468a7ca191a8729c3453e9cd5c22eae11668d5d5e3453745d3e29495132aba6c21a8cc85168b9a28d3f50ebb1093453e4584bc95aea2c7a9d286ad5093443450d578d143517573b8bb13950d529f8b8cd2bc11a3ba15a24a9525b11a7e89f428b5235528b53c3c5787d4f84aa1a68c3c9f21b573b9214347eb450e43c2949ea1a955da1c1b4a54a93d3ea7e2ed3)
(k 7 14 0xb502e4e97ec7d374594e466124dcf587a7c2a426e6f7ea129f5789f13e7729e1e2bc2d632a97bcac5d874aa61e3d4958959bc839cc65ee27240ae49527da7170f54590f548751d30f3b9398b8833d5ee4e49c9fab93d484916e908d8bd6d0e1393f632749654e45c3e91653bf410637d4d169b2a4d34fc0c21da623a95a3c45a9e06464831528ccadee1ec95abc9f11e538f65b4de1ed1))))
(br 122
(br 82
(k 6 10 0xbb2bc7e8969fa7ba0d165392d3dce91165d9278ea5a8d8bc6422c7e9bcea27a96aa453a362f0f11a4a60620d0f549deb5)
(br 145
(k 6 10 0x14eab45c2350a4a93f5496c4f9193f54e4d49f2645a8f246a6a54c5e1e8b13e22ce227d3222dfaaf11a4da327e893afd2a22caf5487eafd3ebb)
(br 152
(k 7 10 0x49c5493ebb10a9691d5a8b5286bf4591954bdc1655629c798cc0c4e90a5a89d2d60628717265162343e932b522e4c94345afc57d6a46a9d5214eab2648c953174fc3c45d065a88ba0cab2568ead5462fcb55d84c96aef17e5aaa64e2d45fa2c5a97ea97b8234b5ada9c9a95b17e46d0e2e8b0994688d5956a45c8b5f9172654ea9156079a188ea163254c5d165da7e1e5f)
(k 5 7 0x8b45ca710622e3a45d7653ad4475214ca2e233174f8819d3172654f0f))))
(br 126
(br 82
(k 7 10 0x2bcbb2568189f5c8bb20d2b190fa2b4959a88f129418ee9f29e561f43ca7ca781c3c5794e4dc8708b66abc213379aaed3e27c8710ea78188b08b9baec84abddea108b9b92a425420fa8781815a3e95e6e9f1478c87d8ea1dded3)
(br 131
(k 6 9 0x4344abbc4292ad10bb68a341d529848216324ac2491a2dde2ec3a92aaf68a8443842c7529095a0c8dde2bc918758ea1da2d3)
(br 145
(k 7 10 0x5d90f21b5745afc1d51626ea15d8429444361268aac868679b8d13b9d5a69f10919a8b3466a1dea14650d1164eb44ea4aabc69957459571a65dc261a34dde2bc22d1abb09d9c8955d89f42b4da287085122952d90f4595ea7)
(br 152
(k 7 10 0x1a655b444f887459a227cd114e1557e43a2d5a29c9490e8b0a243956d146cd45689f2a4fa3bc9f848e92b45f9ed16028d550610f5546c6427cafaac3c57aada2751de8695210f1d43c43d7486a3a87a9c43d1643d3f099a84394e27ca184cd4da06908f349461e69cd5a285)
(k 6 8 0x1134b4538a7345ee4a517190ea4a93e2142845b42ca54f0f0d13bb4c464d39d8475a2af1a650a329f3a82555f0909557b444751942a9d566d)))))
(br 134
(br 90
(br 131
(k 5 6 0x84a724e4eaaf13f6994b3ad2753939273292655f1d)
(br 117
(k 7 11 0x43c43cce584f22565a4ec9c94a6a1274b466564a446cd61e8ebdc4a91a2ed39476320f67187c5c4c8a947854bdd16bf1292521c6773933871265294edeeaf22e234719489ccb51948cce22c0d3619ac5c0fa8db187b12ce329878852527108ba048b38ce63aa7)
(k 7 12 0x106f722cbb15f3e8a966c3c0e261879171d033c3c8b8ea9c0d30f539273350957855932af22e26d56a78e9b487952458a95f8a922c549170f5389b1a67d3b887d0c93143878a71de972f232a587187cd4da52c49cf71364f688f75487b265168f0fabf26a9ca3a156671a27326a46a2e1ea72fcc4126d32ed7e1dd275791d15e45c3d4f23)))
(br 74
(k 7 10 0x9122cbb22e53c642351e3b8a953c3cd324269a5a4266a6d0b643d1621f17425a61a6875d887a4ea707d69977171a709093a6cd384cd4db23045d0ebb468bb2bd4215e2ed0f0969c1c4d90945e3211791bbd4207b53aa57e5745dcb443887539234c85da1e2f4522e26487888579175d21f17949f51a4a4872527ba0e2150f0945da6eb)
(br 102
(k 6 9 0xab41ceb0752163a45cd19a88509f68a0e0e3448509f21da28375c6445d0a14e3bcd4e24d55226ad12a454a7c428e254a9dd70f176758eb2ed0e21d07578712a54f23)
(br 86
(k 6 10 0x459772311608546a2e1e34556a70d345843a2e4612343a2dd6bf10f3ad425593685923779033ad0f9a8752528526a4250f42c5da69f)
(br 154
(k 6 9 0xa1c3d3f48c4fa22eb14243cab3889f09f2ace30fabc243dcd343e622be4622e5793e43c644fc3c43b4dd6d1)
(k 7 10 0x48d0f10715f233bc2448cee54c5c43dd6578eb48c8ea72d343b4496a460d193c8c459a3198e868d1d0723296bae2212768ba41de4e994e4345d711aa88724e4c61e464e94465b17233091a6a2a3228f1943e62d1b29d469a462361e1a6d1aa88723277c24918f74ac9f8c8464d34fcc61f170d34f90ed1b282ae128b9dc43a2c425178c91769a7e3a85))))))
(br 102
(k 7 12 0x22c9f2e42569e91aa587b442960615b9abac54a962e1ee4394ea2bac41a95a31926a9684793f358c88ccd49a8f6a123268ad481857c744653e57cd4da2bda2aba188ca2c26aa18ca7c15f439ab46462b48ca064653e4d5dea123229c8f5a88ccd542d15291916a8cbbe0f09)
(k 7 13 0x2ec8b0e693976951561cd392562e54ba4459de34cab4f8d36889f34410eeb5f9233ac854f832afc81aaca1368d3285a34324e779a7078482bda30b1ee45a1224e9cba62e444e91d68b1d6af68c64819a243e2e8d09f4295e34493bbe0e22c5d89b4595e9f10b49d5ed174a8450d03222ef10349e22d14382b4a18488b68a53371a28745d3ed352877c1c23d0a508e3190a7758e283b456b1d))))))
(br 102
(br 131
(br 93
(k 6 11 0x1191722843da3e3317142389197ec34435215a972509fa9f12e23c5150542845e234538a5c42a7e3247423e430546919415fad11fa5a91734468ca632ef)
(k 7 13 0xa9152434a97da8c0b5414e21398ccfda277905549ed2e3ecef20a27f057daa546344554858c9f65ac340839fc3553057589190d7d92911750a1b1d8ca147791968a948c9a286ad413eaab450d9991923321435d615337153212728e9c67f0545a9c2e51917208323e72fb8cc1642465de20c871d43abec22c41bece3051de474e2b58681c4ea5ac3445a171d232fd152474e214538a77197ec15a2af))
(br 126
(br 145
(k 7 10 0x972a4b0a1a0db3750884cd5729f08b3388b438554eaad4bb441428b4b850a56b94f89927c424f62147526f0533a5da2bb26a41a1a778ef5c8551067507d20cce544e30568abc559427a8b92aa9ea84f59a83d9f4f55491d2aa57917197784cd3f45a14f58683d88b559544e53243d0e8507b19eaaa89558cc15a2a7)
(k 7 13 0x8c88eb460a8b0837a8f5050c350b2987854c648cb460a7b09ba84d182abc2e5194f95229d1986853a2da226ea12e45c90568abc415192860619da24d61aa736aac4de7e4d542157355c9521168494f19778ad94f294661a2ac87a328508f8c9094657650d1f5550d2269bcfc9bab48f559d48fa324d54514e7b96c7156e5626f199fc15a29709f1654e43c43d4f039e84fc3d5aa5))
(br 136
(br 117
(k 7 11 0x8b9729f04392f357d8a9a8a93935514f2978cb442a44650547516718688b27d5a0f3351c44fa0c4668a119ad9566a4182acd4e28f6888b3449f5caac9e9f61f73541572055a367b0f68819553058690d0a5416568b21e41506a914a294554790a9f28a11b435290a13e85116a547b4632a7)
(k 7 10 0xfb9a93550e0ab90fb29d522a4b929e2f1906f29e322a46b9c60b0d28693a321f6d72269baac5d91e3d9ef199a853a344194e47aa443cd79aa567182886a1446a4e23e334511e45df68ccd43b8e21c51e4ad0f53976235af05adb445388f5488b27d5a2bc1eed71ec8f8c88b46a9da2a5))
(k 7 12 0xeb27e75ae4a90a99f8a727c53aa5d7190b54155223ab525a8ccd41dca94bc14e222e7d96a8f22c5aaa48cbbc7790554a9dd70d1d68193e24235cbba8c8da23ec50ad42ad53051273bd4249caf53c8e1a1f687a9c27d4253c8dea2ac6bbeca53ad472f0d125a2ae5f350848a725e1aab4590968d0ce225cd712d1733555a1a7aa7e1648ddead))))
(br 95
(br 117
(br 116
(k 7 11 0x26ab513538895a744a61e8d09d2366f1981881c652b54c1422d4e22cb585853a044cd4353a2d1a105458fa9d07545ad5530d0a78e911097968da4ec1450e125392d50d171d3888725c439cc21d4e7b12243a56830873989141c0c3d8ea29d37829354dd0e25ca1a06a794a2c2786781886ccd2f50c8ecdd16ab4684594f111234596a53c3552e5)
(k 7 11 0x254818479c6560e32b5c9034ae32117474ac26506265de9d04595e9985895a3c82a327b5483dd1d2b12e3390ebb46a561a0912a4d3418a94a846a55162344aa154f0d72c4426a1568685a2e0625ea1cd50b34d3e2ac49c59aac45de50c9513e4a92d45c2c1d5161ec754ab4c938d39c92149e22ef86814f59a1c34398f655c24538ef5593549d1f434ef43c45caad))
(br 145
(br 126
(br 114
(k 7 12 0xbb10e7b2ac5d90d4c53755855bd6826f0aec3d563d83dc3d0e19c7b4ba6e2aaae9065ccc51327253dd30526294c36ae2ad0517256cc4a0ba4a093155a52f57ba2c20b375097205121cab9aae438a6e27caba2d0e2ae6755ab6628689728b050f645976871165daadd309)
(k 7 11 0xf50f7425d2156f7275ea14f4b42c459eeab568ab212bb4a88b12a972ed729f0a7879761d4414569d15584aba857b8e91f5520f64b94f0f08b2acce3dbdd2b2b055a2cbbab877938772ae8b89845a1452d16f553843c2411a8784d64469a7294ac341ea99358f64cd1649d5e10e7b0ce2e4874ba2da6ef))
(br 116
(k 7 11 0x4145d9ef3504f51b0f8290f49deb1712d7a896c3cbb82aa4244d72a666116a9879174264e5d83995745a3443ed65daa50625c87a2d4f0d109475264153d4b424e978497650d171d38830aac3d956f71ee939cc5596f4388b84d55d0e1e475ee8b087a4e7bad9ae974692d21e5dc142668ba4c3552e5)
(k 6 10 0x254a934c57854c3d16f50a9878af2ee4f0d09f2168b04a516f78bd0cef7a90b49cef34c87a4e3bc9569d0e1a1de3bd572f10f49e2e254ef869270f6d307b8ba5c3392e8b84d0dcaad)))
(br 152
(br 126
(br 114
(k 7 13 0x12f2b11ebb16b8988f8ea2c84871459ec25c931ed722e6d209f25d727936853a5c8b0a2851b4358961bc4b458f67921f415682f8f6f5041a2cbead46ca42ecde3d516750b5c24d6425762b444cda44cbf5711317eae5315a2f99c4748edad4136cbd1629c56e1e99a2cf6870917b89f5d8e9284ad2e51626a29e3ab91099aab4da13b0929c236ba54a668b2ecbeab)
(k 7 12 0x22e06778e91f5520be7d2b61a3beaa7504553a061f4699b5de22d5286a1487854a648385a3a49ca5a9e1a5048cc351d77bd414e6d818af2edde5490d23a87bd4a7ae516116f52e45493e3dd0355c88a3a85d2c5cc3d174f12b2edde2853f09428ab85cc769687a2d411de4fc253a264a708781a2ca5867859565c90353a7d5b35))
(br 86
(k 7 10 0x20da70d26a4d54342ca4a26d38692f22e21f1738d0d0b7aa2c7a887bd66a4350f0f54bc0e161070d69a7c55d2e3da5e0f63d517174a43d91711a183da44bb1263ed2e3d976719383da5cbb12e17e2222e5fa193c88aae9784ccf711af89497e868b46890ced2907ba1c5c4b93e4dd161769709722ce27b8bc45a6e5)
(k 7 13 0x1deb5085a7c8b87a06f507d264be045a1cf68d0a934cf66572c448b88c9ee28647c3d1612db5c3c41a3d531710b2a53a35d1b037a88e8da4e96a969c488aa449eaa1171d7a84ba1c25c73498f65597c55cdc833284b8e71d0973da3d2938a35cae9)))
(br 180
(k 7 11 0x22e94b948bbd4252438915162ee556c445a89aa3a96c5dea0b52762e1b6067121e4ac8b81a344693aa9829352232d2128bc7496aa48f9358e88b96a568d72ba450d4b42d094f8569a482ae4a99587489f7aa642850e1cc8eae51a23e8756a2e062b45c92743a148ebd5de2530f25b131ea5cc7c56d4b7a9374ad4b74c742e6563da9c3a5299b94b8f87b95c25cafd)
(k 7 11 0x819df4312984b948587b22e3af51160909ed728d82843d55cb1122e23303046ca5194593349cf7177a9032071913aa907b22e1e81a360a21f292132727a9aa531728645e4e09a8b46c75cae9206778a13a4554f5778e972c75194587a87356a2c56bbc45a56e54984acaca0927aaa32ef07195b94f6fd)))))
(br 93
(br 126
(br 75
(br 104
(k 7 11 0x49d2b2731f48d3143450a0a2569bc7523a09b41b47172848d0e8b4249bb4ceaad086a467110d48d0e48e0a6723d36415728d26a98820e6f31b4937aaa32829055c88c97c6b08b91ab50e851199ca0e084cd4ea4d5568299e4695)
(br 114
(k 6 10 0x2b4a123e4766e23eb93a60a1ecada6e4c6ae679191d48e8223ed312bb5aa72d0878392920e87abc8e9e8b15a9923e9192b48ede4ad1f4dd0748e962564f09)
(k 7 12 0x2941ee6ab905ca14ad339a614aa114a23f194150ab911d87a32f514f87a6ead45c0c10738a2d364287a846c8d2d43a2d5b0d15a0cea19b852a8442ae486a3ead6988b14b098cbbc4ac94a0f0d9690d69882a3283a466721b2d247594592b0ea55a32ef2461ed0796a520f7239ac361295)))
(br 131
(k 6 12 0x2844152343a342550ed30688d114f426b29591a1d1a27c4f9d4955084aa1da70d10d0954150ed1468af26e4dc7191a7d421726889586a1da6e508f4689dc2457b4537509a6ef)
(br 82
(k 5 8 0x1caa11a605342cdd429f05c9d305172d37285c92a3ea348334e0687)
(br 145
(k 7 11 0x4ccbc3e850b951a4a99c508ab34d2a5c825556508d16999e6e9f1724a95a2b495868b911aad728ab34c3888e9c4da8d68882a129515a212ab34c8d4ac34369721a68297d2a2355ae5095418ad255562147d255a61726b1647120c98a3a6d46b44ce2541c51a2acd309922eb28d4ac344597220a994252ae5156418ab34d2a28284c3d5121a8ca635746b44f687)
(k 6 8 0xe50a9346322a4d1878d12a5568f1561c5a61f4859ba7c214f58690f26a6d34e060ea8d1a6856883a91ad12e4ad34dca87)))))
(br 131
(br 114
(br 67
(k 6 9 0x2b52345a6c90a5a2a52786bec868fb12a994dc144c91e419233ece22be8b56884d24a292384c352a4351d21afb08fa2a3b0568a3484a5a22f059e9174b46bc75722551d6891726c459338ba561ad3)
(k 7 13 0x7b69a0c69a469b0734688d45abc20a9dcfc8b4d91727e8be0c4851d4367f6b117236987112aa54692744446c850d475de22ed312a569055cc844ca2e91917969c4f69727a90a1a2842791671296d18e88b23ab545e5a136469332145df6434a92428d82a3c5088e9c56a5488ead5de9f))
(br 134
(k 7 12 0x11625c876893443a0c77ab44d89b0be82aa48c84b7d94b8e9c4ef47841494d6cfaa92328e9c438a6cef4f897234d326c38906a96bad4284b525e3220a6bad5520993ed0943a0c1c5f6849194152345a5cb54d88bc65de119414fb3ea3c38a5c3ed2384abc96848cfb38cb4fa4cc992468b45e8a24f233ed1984a1d1a1ae7b1094cce22b28d459338ba1da695)
(k 7 10 0x25d164a93e713a4909de3bc5152ed36889f09f84bbd4a27a7113f213bcd15ac7423e3228422d1ab915221da608fa8ccd1a11ea92c6d396a562e1f42bd1aa1116b909923d1a9590869c851d10e4789925c8f90a35a305)))
(br 116
(br 84
(k 5 7 0x6baac48e1ae525a8c956465f6f511e25436833c8cfa8343c1419d3610d939eceb4788323daeb5)
(k 7 10 0x84c8c4abd47d94225e5ae5084b5e1ab50f515e5a8af21d2f0d4a9a221c2556a8f1f69696a9772c9c3e87d4594a25c8b11e4352ed11424790d4b4e29f5a82d67f2d16a4bc352b1916a4160621c3ec15a20459d52ead10e21c8b4ba544f9236b8459d52eb58689f1d68f35c919d67da1c368de408e28291d20a96a470d3a87d86d45cb4568db2343a5dca9b))
(br 136
(k 7 11 0xd312110e5ccd52e8b06d4bbbc559a62add643d3734d2ed11720d33ec0d0ea501ed3b2ac75ada5da646455a2e8c92b25b177dbad2b0d12a07d47c34b910d4392e206958558ba351e957584690e34c956b93eb952c143ac548eb4dc14d38688f25447a350508598b4da222c86a63170973ad1a3addeab0aa9af3747d0d15645ce3314bb4d5ae5)
(k 7 12 0x26ca91de2a49b3be7e11e4b9c433bbdd70d13d8284d9deb98e8b535cef1f625d6a9b86b944d9de1ec428989a4a535cf697698fb4b5351f69b3bc0ea9b2452ed386ab406bc8c9bbad32a18e8af21e8f19c34cf6d709b1de33a4e8f1524db5d6a34d5b3109b49d0e15f274cc8e1a172a5232eb0ce6b8d111aa11f42350e1f53627a3ea1cd769a564675a660b2f)))))
(br 92
(br 105
(br 126
(k 7 11 0x23e9ba9e85254ce4a55a9712a2950e2468fab52e26b1310f1da7843c4d2914b1d9988ca148fab44b94b1d84bbc5792341c52a3b31439232468386d216628723e1e5059184c63a8741485ca69e974589192398a1caf23e0779acc6469784b94558e5254854389d2555e25441a14144ab9aab44d49acc50591a3a4147b8fb952ed1)
(k 7 11 0x1a27b43c44a302c93655bbc40caba1a228b0f64455652b452ead13a22c4bb454a22dd603ed0e6ba9673175192d4e4275164e52a970974592b213460f052428e88ba7489a2f052624c4de214a545c76720abaa883a09294d612975694112f170ad4bcb4438eb8bc242124e5a28ba5cf64d838d2d392144250a9745c7499a3a1c65a47682909173ec8b1168bcf445c746b9f69d9cc160ee5))
(k 7 11 0xa54b891aaa88a5d56ad1092429755a0ee510f0591d66641aad1a52a0f0501ee1e8742823267aaa5c466aa858289712f05578ad234952bc8e848d1d8299d1a2464699d2a2729aa544c4f2e556a5d56fd046a5da24f868a5ca3528e93dd030e240cd146a5c8394aa3828a189ac25d283a5c25d07829217da8c11d84ba5074bc2dcad7))
(br 105
(k 6 11 0xa110d6b86bc641c47d6b8d7989d70d9ca8c0e24cc75360e53dbec47495728832544b53f4e60a4fe527186a6dae3444a5064a44dc74e30d0953460a27a954cb955f07)
(k 7 12 0x2150638c3427e8b27250ce2eb8e87322c8ea96eb86a9c86885a0cef8e84fa0b0d0eb419171d38abc468719e8d71364fd07579f422e94b950f5390f40dae8d10339491c3d4e1370f137036b8a54fd5f3d828f70f64ba460fb2948d069b1ae9188322e8f7588f26c1d48d2f90f35d36349c52eab2263ad074190538abc2b2a94286926b093890946a9e1ae9))))))))
(br 82
(br 101
(br 79
(br 105
(k 6 9 0x1ea3d65282d04d11163e9093c83c9474127a51c24d12bcdc8a88acdc518c629cd612455a212a62c247d5da1c5092a1373ccf48aa8d5a4f48aa8d8a2542a69a88b160b17)
(br 130
(br 87
(k 5 7 0x889f48910f9b8629bcee2847aa6e6f9ad043166e3a488b149ea866b09058cbb158c952d1)
(k 7 11 0x7d4ebac839198b937153178788d222830fa469faa181a2c4ad1140dfa54a8c222832126f51b141d26f2350241e221bc3e9e4958de878818a18ad4e6e8ba0850bf43d61e5447d9bc0c378f274943355392b21c205724498a3e92d1f4f2116fd40d3550cde12445191128c881629bc819119692dab8f54de1e8d11a31462c8c95c3e9a56d392b70f9ba862ebb))
(br 80
(k 7 12 0x8c98b173ac3361210eef13d31a528b90f358a894cf4cd21dfa52d0310f1527a7490efd5ca2c9ba2a22e1e8381f62a3a53d7ecdd07a088acd4378e931c649492d31bf54e3f50727626a7797485a69350fd31a5653378484566a8c90962cf426a62a33232330fa688b1ae6ecd8baec26ae98e89eaeccd7e94b10f358a87ea6b3d1de9da52cd41c30a6a878489cba4cd15a22c21e524669a612333d2ec55a2af)
(br 135
(k 7 11 0xa9748819e88b5c88b888e968cdc848af689dc4a9d3170bb0c6afa0856974e9458334c6bb538bb2bc359d28b176a73465250c950c55db34e98ba349a9760b99aa23373a8ad3a41f66f151375c95efd948a1c549d1d29abd62e79)
(k 7 9 0x8b9d60f27ecf5164c51f3f484a2ec551ae441d163a481406123a5152aa74b35a2af07953a2e1fa1dc878ad055e3d5153f5764742b68280c55d610e8b28c22c87a09315393d222cd8baec7ea2a45abe328d)))))
(br 87
(br 104
(br 130
(k 5 6 0x43c749ac048ec245492b404838cbdc669a6504224ee45cbd530f)
(br 142
(k 7 12 0x3a493a7a1459a3add31921e0e921cc74b063a5a7ecd8489fc2cef8a92f25e9ea1ccd0831f4c6e993a841d48f20cba12747d0d0166ad443943425632334b2870f3b86b1063bb34b38aa77a1e4eab08f97a26424176a7152969ea863ec9d0ed3)
(k 7 11 0x34a0c34a1620d2b5593d87c4456a1e3a4ad1572b2870f9ac2408f34d06320d2839ec044ca222034112223ca141a5454a162ad2280cbe9a2d485c3c4188343b4cfa0fa994049105da08d2839e8ab1570111250d2747c3c28a0254a0d9a1de93a160c6a9c9cef42d0ea109541b4d5b15)))
(br 119
(k 7 11 0x456468d23a4dc8eaac8eb4e2a9908b12a6698c2034b91a1d1a2ab1505715a878ad2c7ea02cd5087ad2c3ecf4571fa8aa3a876991d0ef1555d048ca3a4762a0eea333602b52966692752d0e5545362a15c80a1e5b4b24e49cae43b35422aa80cd53d28c50a02cd5a84897656a3b3d2545723a876985092b153144b53d93cac93c049ec755709)
(k 7 10 0x25a4b58b111193191af508d538a118a6f10f538a73798caba0bf42850b318879565098dfa20c94a8488aad8b090c53f4d231462c3c25aa145aecae21e7bd045da9d1b0520a203159f81f48e404ae8d4583a5013baad32a9)))
(br 83
(br 104
(k 6 9 0x439d287843bac36a2c7349d431d2b4829033ad278e91519b1d10a4591b058785d3dc16def0524e3dc8b46b3602b5)
(br 129
(k 7 10 0x474fd23aab0a18e9ea44c9528294ba5fb0f1d24c48e99b193a4b2b51ea0c68b46956ad22a7e84e62b313d4e95a9310dea1063669fa1bd3736ba6321bc438de31cde0a2d68b136468e9409bc3a4aa4a505469ec8c879989427486f3e98e1ebb)
(k 6 10 0x87bf484846c3e22ad20a4451a21296c143dbf542bb09cc75ee454733361e43d76334f53a45da84ab2d64e4743367e7ba1e3dd02b5105116cd50aee324042561ead10f4591122aa14aaed1b17)))
(br 67
(br 104
(k 5 8 0x8b08b8eb4c23303157272064de121f62a54d2f93b4e3ac111d1171550956ad)
(br 119
(k 5 9 0x3044252755a8c8c827a3b0955c0c212a156bac41884b152211609e4c4c35d4552751ae63ad3)
(k 7 10 0x3acbb49c45946608835dc644151d2d9d65184ac1576c511155d1512d88982955da344aa0a6290912b15095466a646c157627260ae44e4c12157262a063ad311715a8ec25564248b1ea7e8a18eb048491746aee3227440a8c3aa2c8891f283378c9fa4253606f45d051146aee0a20c429171d1fa7a8592868bae4a11277aa627d8eb04988594c4a2165318b93d3d4454f53f4db313eaeda703)))
(br 71
(br 90
(br 104
(k 6 10 0x3ad2743c53529418eaf74049ac248792766c54a59a687a4e1dd171d62dc9d9b1d11d4ae068788d4f4466025b11995d35ef05)
(k 7 14 0x14319232808f714d584b651c9dea811ea74a62224e92866a22b3112745cf78e99b193a430a6247582f52c82cbd4e91ea74cc44c434def1d7ab047ba2e475052ba84da4f50546450e3a9ca521ef438cbd503031278084b51d45cb240c64939278ea2ef512755a2f015190908350c650166bbc8c9d24c446502832320db4da88f798c3dea4fceb25642e6b0f26b2724e87c5c96a0a7abde02a9))
(k 7 10 0x34c2517184951a64886990b5061e82a651741aa43f43a5a31d22f2d5092d11668c7445bf4254e98b9a28d878f52128bbbc265093b87ac75ee1eb1d8bc0c8eb45561de4252a475a32723a475ea68bdda6c1))
(k 6 9 0xc145a343ae0211675c04f2668f5099a0c0410a7d37c7546b52568e862a0c2c91128296c258b2b22a2832796c04283379f93d93c7546ab))))))
(br 96
(br 114
(br 85
(br 142
(k 7 11 0x53cbc43ad653c4c539ee43a833126ea188b1134bd42a1a9e923dc3f4d250cf2971467b9fc8798ae4989379793128626d114e2d52d1643de824d4783dcdb514e43f5ef415089713340e73133dd36f526e09b4b8feb9136820ee26a848f4587f272a123e2e0ef4b4e44d93f46a5da23f44e485a19fc1e52e42c3c9b88b25e863f5433cd054ee9)
(k 7 12 0x2b497a8234d34778d249cefa0c5c898fb2974185cb48b9a245c50d2e4e50f2343d5a0a799cbe5a25c68a1c98a5b0f1d27b91b17a6c04569d210ea13a68210e7b8f753ab453a84b905f29e82e98793389bf414e809344b94628c9ab909aa196843a851a29c689168710e3bc8d8ba8c23e53134bd5b151339691a4d94e4dc7b90f331ef1712e1650e8b0f64b5331b65ea75686d0fe554daad22643a35a311))
(br 93
(k 7 13 0x98a9280ab480a541de3194ca38a90115b318889890e31d060e0c6b98e83a90e4462f5314e3d62e7b89837a02ad2548ec1c839fb130fae991a5c8aa5e45e6a22ead22b4d3f64614e7b52c3dc4c53cbe5a3f4a5853bbe5f15a092f1328b8f71308b18e6e22c7da0ba63aa1049cae4a51a9528e2afb)
(br 83
(k 7 12 0x282791012b9373cc445c9eb1d0f58e9353dc4c45936282f7252e93d816606fd3ac52dfa8b26c254f59688726b1725b29568e94c54950dfa7b3cc3c1ecef52d2f44e5a1164d4f70f7e85b3ac759cc8b06d3f9ec9ba1e899d27b899943a096c8ba598e3aa107b89a2e4b5ea34426cfb310fe4dbd63ab525a94893ba62e50c49d43a09273da562afb)
(k 7 12 0x2530f094c3cb58188745891a5a954a430a0e874bd2c25e4687ba44a61e88a3af729626d6a11b157da8c4a82028791a2d5a226ad254e92645692a22dd34123a77b452e0979bd2a4052974c9c2565a94c2c5252a256028d7d91d1f480a3d6a4b4fd02bbee1701101a5a5f1508722c3a5168d99cd485845c3d0b7e88711a958ad044dd0e4c5ee1326b0fa87898d10fb4174c7542af))))
(br 104
(br 142
(k 7 11 0x13750abca70fe468c5234a64051e22c2795e7709f270615397249e0367a1aac4dd072f9551d4d75cb4c21e1e5395e1ae87699271dc3fa9c5791934c8d4592743c80baece81a1d572f0a1538c52d485a855e12e50607115588720e1ed0388a5da713036922a15787f21e9b49c1dd2740c6449cdaa1538a725c2792e25c7a232973a9dc21e9f9a4514ba3556e9)
(k 6 10 0x12743d5635cad69c443dc25d56e956c242bca748a026b84fe3254e1622e1e53602af22625536d73e8af087a0a26971131172f57a848986525c85a2c9143aac6b91e4bb4d5b15))
(br 119
(br 126
(k 7 9 0x89d05422274162aac28519538a10a325e82c555cac4588b539a63d424f49a0a855691123459135384a94689a5da6444a742451a274155ab44a94628c95938a1252d3839135787b4bc97aad4e18c99a96a30f60f7417ac4d2ebb)
(br 122
(k 7 11 0x45d4312755cbc559a65d8752ecfa34c51a4eab5684b9a628ca129d56914ac44ca34b897698d349c2ca8d56ad1a622d560f7134baee5b4115a456024645dd048094e5da848cb4d2a2acd39787b05d8a8a09648b9a48196aacd32d5474d)
(br 138
(k 7 11 0xa7142ab0974d92f4588b2355e28c4ccbd57010c612950cdc21d1b234594e29a9b6992f44c9a88744ca3a4a2c08751d06c2506aa44ca0a8e925955ab428297aacd35690145d1a2543d946948a34be9b1929a5060e41e5ed33e81152f5741c20f4b3184b94ea63da544cd4b4ba8c8394f130953e8ab53cbe5abb)
(k 6 8 0x22ed314b558ad69c24568bb4a82caac5cad546424d312e2c88725d5aab15622e3dc4d2ebb8892f28e032d))))
(br 129
(br 126
(k 7 11 0x4a8fa4dc9b8c33317250a2d56284b92542ee627d69a1c4a519748b92e845ba44a9f5762b45cc7495116474fb1369a5c1d29721c4aa6e1e5063222c9526245a831369b5c4bc2ed43413a5561295c92a4752f50d249aa9235c9aa8682f51433c9418988b97cc4e987874d944ec872accb4110e89c7632a7)
(br 122
(k 7 9 0x5d9571f18b170ee5d9ae26d4f0f0d71766b95a9ba0c5425f3526d4e35d6a2e47ba3c93a9c9ca5ea1a6cc555c748ba9a1b68222cb545e3a21d76137412d5ae1566d4d51d3a47b86d749374d53c648f8970fa8735e2a10f411ee4ad36323dc1f6269735c3ea265ca1e3ad3)
(k 7 11 0x2acd346469c242e55669818d4e29d7262aac3e9722e4c52627d89b4e2244ca31424e451d0d72871568f226d72267ba9e331d2864385c95a875589b6b89b0fb195382b66e34d72872624da9e5e2d42d5af1951850a6c5cb4cc51766ba34ad18a8c9a67d8981f5770f14f1910e4e52e4a5416bb4d2b15)))
(br 139
(k 7 9 0x2ac8d11556b4d1326a26a46aac29e7f1911a4654f0f8eba48e9151ef1d5c8f762847556f728dea3d40f69753887ae48ca9c46a328f55c75d28104392f115d92728c9398a25c8746aec0f6d7518875db4e2a14d93a6a8ca9c93a6a29b418caedea95)
(k 6 9 0x11942435c3d9ae1ed769788cb4a694114e7b1af0b127a0a268598e5a10ba6abc3ecc60c6a13ee9aa78cbd421f27578d75d85da5e3da854e23ca728cb785d94c8f96a866307d5d911539ed2efd))))))
(br 93
(br 116
(br 114
(k 7 12 0x44c89c0426e8220f4d9183d8ae98e0f411434d93c2407da0a127f26ca98f89b174808369373ea86a33d91c1456854a574d1365492fb69f60b111364c511505568289b49d431d102288510a78ed05562269eac2a0a060a4d43ec741ec9f8f889a6f3914e84d263b052124fc8c0eaf520e7d8e89791d0542fd)
(br 129
(k 7 10 0x47c50bf50944449e1222d137a8ab7ed042822846b946528b7ec3c5347d7a8318f6b514e9f6686f29c298f6a0a2dfb1907b27d1644c9fc654e8486ba2d091fa8ca9d224bc4654e7b2129f5091f4bcb90a95a93725ea74fcf442502a3a088906d3f98a54974379168487953a7e2305)
(k 6 11 0x1427d95c314fd298c53f54619a7ec24f6971050fb0f7eb5c7a8284a651cdc66a563225d8a2e49ba845791684a5dfa2d4a73f448cf64751931547099aa7c8c9197a89f21e0a22dfaa9)))
(br 126
(br 114
(k 7 13 0x56cc42e4a0ab6621073ea8d3d29f1396a5ca08ad2e44394e8998851bd498ae51126296c4daeab0ad2e65e224989f4b943840c7d2a267310d756c4626d303ea05494a93d09f8fd85730520e47d239e91f24709247414a87b1324ccf71d8992f06b94e4bcad374bd078ed244bc9f9e84fcf4fa8512e6b913539ee0aa1)
(br 119
(k 6 9 0x12f0a38484725ca7a0aac839072233d4bc4bc4cf6113a7a662966184a5d472d0cd538cd8484a99aa719b093d84bc25471912f44cae2647b254505ea264f53dc4d2e2552f44e0ed3)
(br 129
(k 7 10 0xa70b26b94341282254a112ec54c937415195383dc14850813da5cfb510534bd422ae821728735c6baa40f73d6b9f61e3343e9ee32224a11423ea145c9123e9ee0a8b15a227854591320a8992ad71124aa1d321134152e415416b94c989ec43cbcfad3)
(k 6 8 0x699ea8912e69a5482ae49b94e29cf6a1097cdc8725ed745aa42b8a34b87d4b5ae1423ecbc6b8d78892d425427b538469433711a3350550a9c3d84a9730951a5d3e35d532b))))
(br 136
(br 86
(k 7 9 0x49c2ca6a54da66685e6be8d4ac5c988cd9b98a22a97a2e1e44c9ba26d769c0caa98a4dc4747cc55588acf496cbc45e5b1369bbc21d3621d1a20f554c4c645e2614e8d0a735d1a77c4c539af2f558579af2f12e25a8b6ba668bc4da6e5)
(br 81
(k 7 14 0x2e48cc0c3ecfe26c26705959373ed1f8ba3496a0603a8f74f2c8c32d8bb152e9525a4b496c5d8a1572d6baa420b3746830a5c2ba0e8d4a92d3ec8c953055c89a88bcb52a8d2121723094f4dcb3174d65a9762a7c22e893155612a475722a69f1ecfb2d0610de3d9665ac54bbbc2352d35c99887969f602e5)
(br 61
(br 130
(k 6 9 0x8f9fca935c538a735e07190fa3947d539176bc041f43ea046ba562e1f48b8fad7818974653e1f552b91094f909958a6a7ad34249aa7b1513f2d8b89735e06c5)
(k 7 10 0x439312354e6bc3c6b9194052d53aac3e8ef628ef5cb4c0fb038e9ca11280b9477a2ec596c4c3e83e9af033bd7245cef1724a9df2d206548d79ac3c5cb4e2a4550946477a0622a99d05198bb4c25c41a1c9f2562e34ca7a5ddf2d62cf421e96b5d2a4644fcb58acd))
(k 7 11 0xe508725cd7459f69b26a414cd8b9de72a9c40cef3c9a640c31bbe3a72903394a927e0a7d1ca464ab8e8536029f82a24468ef3c92f0a755bbe3a0fa46a2ca982ae4475121e49abec20caf052ad2a3bce512f728a7959352a62f0547602414336831710e55a5445c69d4d0ea909769bbd8a99))))
(br 131
(br 114
(k 7 11 0x25692a115a14b31ab5f61f4990a2ad6992f4f431ab49950d0498895508a31a6518ba285333d14b4692e69942ada0c24968a12364614b56cb4ef13256c9c99c5cb3a7a9393256c8e83011122d41f50ed35c8979179ea268508bc4e7a9950c741a68107b174998fa2f414a8d323f415c89910a8d13210a4d25a6d234f75150854cbc4594e0a14fa16664cc542151b172664cd0a4cc8e0305)
(br 119
(k 6 9 0x56cb58a0a69ed432d66c2493a5a336131d172508d306d3fa855a2d4d34c8b525c50a153e284509a685264c60cda6a269714e3ea1242a9b191134bb4cf715)
(k 7 12 0x10a5793f1513f050099a0cf52ac511a62a32cd8483153e2351934d03098e8a0ab47b33481254a912d4b9f6c510ed38a88125450885284c540847d39a09ed2a972322151aa712d4ccd33da3a12d4ccf74146a1c464c54b8244614bb14fb518a142a7e0b17)))
(br 151
(k 7 11 0x18a9f2061f6b972a1c4555272b5c29c6b94f4950843b14538a777953311de4d4ef53a862a0a9a0aa269a547293635ca79aa84c582853bbc539530515644913509053eb951d80a64262a70d769b942868253bbe2a24ee511550bbe02ad)
(k 7 10 0xd30a134deb030972acd34b5ea3ee02951412862a45d1380b9435c475727f8b87f25d2a4d5053ecb50ab194f835e7e27ed715627df71796c543ea5af5415522ac6bc14fb1123ead43e9f64060a5aa6c438a0aacb56baa5caa3))))))
(br 98
(br 87
(br 104
(k 7 10 0x156778694752b42d07110eb4b897c2ceb50849cbda64a5f623a9734c21e52a123b078488322635b4c4552641bee22ad13e55c531ee4764e8f418959d683093c2ceb41c761e43c10656c9e6b0912a41c65f6232831070f0cd4392e2245323cef1d558831571d1064fa3b0913d9591d55c3e0ae9)
(k 7 11 0x3dc42455ccd2751c4442e122ad46fd1273362241522e90a625705849f64cc88a870912e425432b22a849d24d622fb56888a0c26e6f20e570534c8c86184a2a096d2d159bcd622fb51a7c445f64447d47aa41d71556a227e856c1cfd998a1142475a70714269956fd29629693a8d5669c4612ef))
(br 85
(br 104
(k 6 9 0x7f19a438879792e3348725e12ad11e19a8f2b4fe1ecad0f68ea5e121ed3a23a7b23c4bb5c4bab5a711082c3d5240d0f3f87515a7b03d274b28d03d9667e84c752ee9)
(k 7 11 0xc2445aea31d20c27dcb6229706ba8c35cf68188843d1d4ba05d317081748ad8888ec5c4aa8d1e26440ba4858f2ad22e84933114bc0c1ae95d05fa35d030f72b888e98b81ae8ba572d51c44e97d87ba0c9792e1fa6942d1f0f1fa34d0b88b5d32a909387f0f29728e2b4112e51943095692914669c7428c9789a3b4109728e828ec25fa40c8e95a9725a939328b89511d8a96612a30598e89756b4e22ef))
(k 7 14 0x1034bbf43dd2ead1033455a9b22a7e83acae2245e32207118285493f150a996c45f6a3068c152e34440d17549a277a5c829354b4837ba7e2225cd77e83e89f3bc8368c451e085a0cd788a5d3223aef1224f9156b93313efb3bc3d90e6b8fb4fc5e22a95181ee1245e22970f689946ef109445ee22e6122f311333ee6a3ee2f1151a7c7b93e44c1ee22f74bb455ad3)))
(br 92
(br 105
(br 81
(k 7 11 0x7da1c2833f8ab5c21e0a27b1512e43c167256905262888951f4ad4f683156b9390a19af6b2ae72818ec5c1562229b222ab439663a4455aef2922b47d9e83c8fed729a97272475fa87988d725a8ec1c1bc87968fa21cd78ece4458fa84bf502e5)
(br 86
(k 6 9 0x45cc477c44d1045d05ca68b5c28715116fd8193d44dca3bc50cf2e51cb3d44e8222e3dd17033be2207b5052a89c5489c75a297)
(k 7 10 0x25c8735c6b9df1d0d781a2e21c9768c140b28b152d11a29b438ef34482a0d2e0978ab45ae7b042c75de21dca35c44cf6779a31d0838b87b68c1422ea18ea0a4e48ea12176833d12d47e83053db952f0708b0fa834b83da2dae25dde03ea84f68735c3d9294f5134169e4f50584a5dcafd)))
(br 107
(br 81
(k 6 9 0x13a8b2047d96a9f2323951726e41a2e0a4d4811163db956a27c9522f15395f67f117728b53ec4ccb59788b21d3da0aaca0a227d8aaa48c888a2e0a1946123a2a46196ccd56fd)
(k 7 11 0x115444fd1fa3f60a9740c948ba54a7e117057e9ee22e88c1606e908b7d89a935a09a315444fd4bab44151668905818236070542868941345171508d4d5171156881c144b87b474fee57481431d25f0f7296c44e0a8791922305819ec82a5e18c87414a6207051034391182c3cf68b7ea9c4590a08b68c5442d16e55691d27a8290b8eb95d208ea052ea707bc744c5130f72a2dfaab))
(k 6 10 0x8491650def0502a50e8b25d5625e5067aab8a88b25c4b916a7829ec3948b82c1c4b88591a8721e93a7e848878a9434bdca7f0f644e3a22b4172a5d56ad)))
(br 90
(br 104
(k 7 13 0x474579a7151cb1307b1150b319a6a528b5395ecd0e55395e69c144188f20d5623c34a0d5e5353521458c9f75a8a2369a3ae6a590eb2aca64fcf627e8a5166a695388d24e6927c4195e4649f53cd61248d2711a9ecd5ca03b9651a972064f91772a1ea713d8792926e06d721e8cabe0ae9)
(k 7 12 0x4fc648488b8cbbe0ea1053a2e2e22c8f778ef2046baa54701087c0caf116d708b9b63222c56d2b52cc6f722f099aa7d4245ca980ba45088a9cb310ef308ef40c644f9ae7781f672d772bd54635d1722a8ebbc50b960ed3))
(br 104
(k 7 10 0x20d1d414fb2022a52e1454764f01558a90d31941c448783acbe0a44c9504aaae870f88a64a19de42e1e10f431de9ba2ca1c2d09508a1d0485c4509217017dab487893cd61242d430eeab0aba1c3e3a10e479644aa7c8e93e478ba515351ee9334a0e32e9)
(k 7 12 0x18d0b9ca9a42d5b0123280ba487a3226542fd23223ce91ae1e535f6235571120a4a850a2c8c8a195c25d2111406130b1fa2571185a5c7e9414266aa156a7c4584ac45f622cfb8093210f88a02fb74aa422a84a2d4215a4ca844651d50c245188b4b52356c060e0d648d1945a85faef))))))))
(br 136
(br 98
(br 96
(k 7 11 0x1732d23a5d899c74ef0d0d246a6e4dcde8b846cd51d8489b9dd330325a234fd1a6579464bcb4ea14193a2e7f1275192e875688f075206829726457a3576ef25aa09363dcbf2bc874692b4dd41379410bf44ca396a82690c22fc42a1c4788943984d28d8b87726d32e50777795e12e8d2be42136978988ed045d92ead0ef9392e9d0d3a59174dcef9391714b72bbd2e11f175da350ed1)
(br 138
(br 70
(k 7 13 0x1677da42729277790f0b9879ca9708fd8d3e72a8c5c89f23cd2bb8b94c35cc64787da7e4219c978188ea1dde2622fe6f097284a9460be41a8c8f4399a9f0d266c3c69b5c43b962e610974f8cd908674a9ca99)
(br 76
(k 6 10 0xfed1394a90e54f4fe6b09f2eda254c14950e53b95745c34ce53b8cf374fa8c4aa6c90a068b8976894147c10267b083b92a6768cdd3ecd)
(br 64
(k 5 10 0x669ae8ec8503394819374f8e511eefa09bc4b53e2eccd25a9e99a8fa0c5cfb23a2bd2ad1)
(k 7 11 0x710e2fb0ef1c51ed1548d71ec57a129f0af30d052a45cd123b091764c468cdd3ed339468a127291f50c4fcdda6d7282396163463a345354148ed053eaf449746893e3bce527d0a41451a0b351099bc0c28e1228e2eef10e4dd46e511e23d7659c8f57b45120f64151ed1548e53bd0308f26a675d95f410863dcb4688d75186740c47c5d7613f3557c152a69))))
(br 152
(br 104
(k 6 10 0x748f61ec35d0f43a3cdaa92741a687778f652c7ed04ba1ca99c749d74a248793a44da69921e81a4e49d0e21d3a35c448da875d8899d29b21d2e8d)
(br 76
(k 5 8 0x519a6819dc698bf4e95752e127b8852761e9f4343da164dcd30bf0f4f887a569d3f682a9)
(k 7 11 0x13b353bc49d3ae50f72a6060ee6927c25a9f469861a0f64fa24448872ecaf46985cb330e51b4a92745d9532d348e511ea9a087bd14a0ccc9a8852767b0f0bb2a4eb2d4f896c347b9b42ec8534b944353e10ed33dcda11e6917c2ed1e87729851b1709d235de07a42ab49d176a58c28d4f8ef2062753e3bd0346cf48ba06f736852cef34a74448e930a35cb09)))
(br 75
(br 166
(k 7 13 0x1453344b656b917219a5cc5df61de8ba1c9b24295b35a28d0fb43830c5c99a1efb344af25a99b5c822642fc5c99b459a1ee2365b1725afb5ca7c8ba569092b728e5a293d47c3b92b2b1a25485f2550317668909b5734112b729de90890b35322af217dc2c1d642779ca4acef409214350399921434e53353219a9d26474a424dd9a7510e4da35a31d)
(br 173
(br 70
(k 6 10 0x13348487c5d0d07793e7143840c5d9a3bc878bb9aa0b175c94c90a1a72917a289f8e84fc8419e6ee53bd2b45e126119a9913321272ab4999ed0e213351132124f0d4d845cbf4f27d9ad1)
(k 7 12 0x19cad0cd40a3c958ef438d14d90524295d059a4146712abb35d727b121335327d895b94ef84c2c4ad354350599856d544ec164222f3328321a289d1419090ead848711b57251484cd50f26b414644dd330566a7c4e8ef27d123bc394ef84a24ea4acef13f3340843d14cd11e8913349d3a81689213dc43c388ee9d68b35331d))
(k 7 13 0x8fa7ce524e4744e90e9f99c35034ac235a247d3e8191f4ccaf21628b334fa1c85b351d868d135c4f91aaf959c485a3a46823612e911aa305f4cb353e3365681909265ca15a46ba44693ecd68cdc2a6664c88d6891d81c4c4250eef)))
(br 166
(br 61
(k 7 11 0x415413ec7dcb49588bc144f62f419092b96aec48532277216892d8bb4c4a952728a92e4cd4f84faa5a613e68a1c334b98292b47e83175dccc6889ec1466c662f0305fc662e09566cace5286efa0c9c1cb414c86125a39682693362e47454c7c82c3666f7)
(k 7 12 0x394ef40c82a5b173ecd11f61fda28d1a243df640c95a6b0f1772d8b9032a4af2ec8510a5da3c9685d828bb1851aa399a7c9685d9af1f90927778bb8b893a8cbb35c54946b924eaf95d047d890b4caf68c2c7789d21421d765195e619987f1aebb28c9d0a39bb949bbdd322069d2bda31d))
(k 7 12 0xa927445d0e4f8e5434395359ba329f42952f709fa5a4e3950d42886b4552d30ee27d4b2a50e8b895a2f051ca68c761e434e52a5177b8d1939fc72a3a869fa4ad332570911ed1a58d154877c2447b464eaf068bbe4e434b98b87b1bc8ba568f6b93713386a7c8691347c5d0ebb))))))
(br 96
(br 114
(br 104
(k 6 8 0x858d25063a6d15534a3a3f5373aa2412152c9e8f25cd2ad0972428f9a875916770d63ca5e961dc90a5d3656cef2030f0ad25e8998cdd0e8d)
(k 7 9 0x1744bcde3bd167510e9ba2e8d0439a51253889468ef22e45a357f0d22e4b4f622ca72450d978892661622e4ca3c4cd16bf266459344790e8b8774ca251b0114e1ecef42d0e4b477cbc29e4f411170b489311b4958c7330efb2a83173488f17f3313343a2d1aad))
(br 86
(k 7 10 0x10d13737a1c1a66a7ea9c8091e29eaa45e1a14f0d2c955434daef10b438f2488918a90b404ef23ab93a8874d5214351a8b10d4748ea368a11e4b8279765543a366a25c4b97681a1c93a024852e47d371d76722d0343c74ea25c476aa4ce8287136479214b84dccc2a8bb1d439e62ad1)
(k 6 12 0x3bd19081a6a6545ae4244cb0d11e3b92e554752664d61e6543b440ea43cca876888929ca2aaa53b4495821687a29748d1353b897459a60242d6523522651015f9365551953a161a9d)))
(br 102
(br 117
(k 7 11 0x40d1727c4fa9c86b4468ab49692f22e9f8c88bc651f1194f62efb46a542a5d225a8b264a7569194a93d099a394ee990829e7ae909553c66062542554f2709f4e92b190994faa50b86afc22ca74f91f3ee424f50546446a3241535a1a9e061d33d4648ac7e2e08ba1a3e7dc548c9f613e7956cd5a2b9)
(br 138
(k 7 12 0x11740c1e53f35117659434fa341e67a9089aa7e2e1176594f4113e2ca873781ab4505091023c91b3d47d3e29cfb1f6af08d9aa168b908fb50c7b133a1a7c8d0d799976878bb46cf62e04fd8e6e8b08da1a9e06b940427cce3d83a99c8b2868f9961a51eaf548752ec3aa5c504ea8b12e4cd3e79568af27a43e6a790ce4b9163f576578a198ca93a8af40d052a1e44bd2745d1e5393ebb26e4dd964aabd32d1)
(k 7 12 0xa92ec4ce2f010eae93443a90a4ce0ab90a1cb5164868a429a24b66aad0459772b9691749c6ba4f2ba0917504d11a275236329515286827cea99275a23a446a3c1a4817491f4d4a88b29cd126a4749ad05a2ad0fda08758c9190c741a6895a2e8f0a73ee5623d1f3ee2e4f9a34d46a557645c469fa9511a7da32464812352b350d79aa4299c1445d0a504a0a041167d964f68d4ad357297)))
(br 92
(br 86
(k 7 12 0xd108d68cc428d034f8d3535de21498cd41b69a989d51622c4851a970f2369d5a31d11a3c83ca7c4dcfb47d1a8b908d313343a422aea1ccd7e8d08b25d1a95050d173346a7e2e09f9b84710f3126641cdd1a8b022e8650ccebf46a9e064f422d099bd541d61223a8d4594f431171f7782431d243654b93e79036a1d162669f3c9d5a315)
(k 7 11 0x4547593654cb43acc6549749987d9d3334b842a5c418bb1764bb46667ba689f14e2edf72114353c0c40667178a92114f0345dd68d098a9e06176a7425de22c4f92b3bcbb090ce26b15534d22eb452a2aa98bbc6b827e6ad74b8854d6621af2f47c81cce2a8b22a2aabb7791581a9c4d5ae26705a693598b451afd))
(br 95
(br 86
(br 117
(k 6 9 0x8729c7b94f1d13e42d17210e24394e286a78ec0c9aa1624e632350b4a88d42d170d11da192786bbc9390d77909349274cd2114e45a1d1ae5)
(k 7 11 0xef22c95266939ef0d0853492748b94519de4a9162168b3de1a27cbb22eb656c5da9a69235ca89042a350b869033f4859fb0d21287a064ed5b52def354f813a63939fa691760f6f719cbb3094e2073316f21e667b20d168d72cc4234a38b899a8d3e11b09818a32edde1de911228d728a73bd17394858f626b0f52d038e9353f48fa3666871ca8e8fd4d49a9ca8d99b5d1715))
(br 78
(k 7 13 0x3ba8ccb0d14674b941ee81c643dd338b93395c0481d560a11ae97288513e57a64358993ba8e1a21e7bc14e5ad84fcd42a93242c341bc8b428ba46b96628915290919818a728c4593349d4e7da144fa164ce3a5564e998690126693c344594e54ba5caeb)
(k 7 9 0x3ad1922a21dd70121e75ba43dcaf30a260a8d10d1ee9a46490bec4cd164c9f70d7592f1ec9923448c062a9504c50e8d4790129a75c34f6133989d68d74823c7b968d74c51b0126275c343a93146ba516e5)))
(br 93
(br 86
(br 114
(k 6 9 0x4dd2d131969ec3ac43cc4f3412641af1355531699173444ccbe6e26224f4d95a3c1e66e9724e7ea1e8269045dd68f25cd24dd2f44dae2629bb442ca2d0e8d)
(k 7 11 0xa0d8cd3056daf0d69843c35fa4845d3a43891a879aa2ca682c9a52e11e4b94f2d75bbc9a8877589886999c8f4b9d71d3f4ead110d7ea9a235d6950d74588710e90a343493d96a822bf3d46a562e12a5394f879a73d25f378187110e9388f699e4990f225c8f699a5a20b33723c0d297a5c7ddf15))
(k 7 10 0x1134dd0d1418e9b435e0a25ceb35dca8d080a3cd110122f0d829f668a251a04ca360274a3c3d875a3d1ad10d13a897cc447b451a8972aa445e2a0d246c5dd657847bac86bec8b4388d455ae10e4555ea9109a6a341d68f212d746b944adae20b1f46541a68d74dd1f8abf5a295))
(k 6 11 0x1fa1fad18aa5498932225a29d1033bcd14369a10e75075819a69f09d87843a760669b466240c0f299778a70b21a4da84cde062644c9e5a27f1174fa8c345174fb4e2aad)))))))
(br 130
(br 101
(br 138
(k 6 9 0x212af4fa85010c59b9462d480a655e69c849c943879a71718a5c8b9314c216ab9314e219c3353e8ec25430316a668952d6066983bc3c33a869f11eb50774cb355ed1)
(br 145
(k 6 8 0x7745c52d5121a68d0d6a66a9c2a4ee1dd6a19a4a98a9f8486d3f44dad4cd68abc2d44fd5cd13b90e27e2ed3)
(k 7 12 0x8fa869d8a7958b5346c66722e45e8629e565b0b5315022152a4ac2d6576354bdc4fa2e68952d313d50e2e8f94397a5622e7ba3c8ea9d6b031524e8a9344fe13a42c5ca97b84fc85a62129f0a7878309530f578c52a5ef2b13e4acee5392b2a5ef210b911ec52a5ee27da71715ed107721d3a0b2a73448f5a8f711f1762c0e9a89)))
(br 116
(br 98
(k 7 10 0x1091379fabd129f17657a467588d2e52e951fa2bcb92eaa440ca98790f2bc4fe2f0315e974f9c45792e1fa3ee5a974f89d3f4959132e67f4154899818309530f13a9fc0c8ebac4f9334b63a4750e19c4fa3b3f4b572978ba042261e81854912875d89fc755e0f64fbf421e128d13246c752ed1)
(br 93
(k 6 9 0x68ad45c9424292d4352a404d15acd45ac644f87b33885282689d50ea92269195250848d42e52a50a47c44d1f68a2468a5c394d14392e53c8d2afd)
(k 7 9 0x1ae4b89734c343d9742470f40d0612b34a5e668d02151a8b11a7ec3cf64d47eb952eb914643d522a51a434e52a44593a4288b54c3e462148d10a2bd1aa90a98790d27317518a95791f1071981a75121530d0a74de330315281a7423aa1468fb54b95d6bf)))
(br 126
(br 104
(br 98
(k 6 11 0xaf0699e94d3d89ba7e2a670fe48c89579dc2ee3e25f0f152bb47454a7e2a9185dc7512870896987b2549922576d7232958bb4acd73d8cd4f88f2663a97)
(k 7 11 0x23c3ba643ba842932b4dca18e8a19186b90e8925c4b94e43c8d1a23c47a643da859a1ec47d2e8a86942646674aaec979154f835a3e672468fa1c8fa5c95a3e8ab5cf60ce5f15919e3a972aaa18916b9ed9a08cd0d3e5663a46495a7f1d6ba5c29299c7c4ae7f1927f1d13f8ec8d2e6723e5391d23b234b90f12f3f6b9ed1ab9))
(br 98
(k 6 9 0x9f227412643489f4750225e524c850a561219a335ee6b9ec5d95e2edae8919a97a0cac335424b8973088ed453303)
(k 7 10 0x4fa844492a1ca22b036699c2066d66a9c72b5d42bb1121c48188b54a452a22b4111548d9a9f19a2a51229d0991cac19c4c91a8b8ac0c91b9542bf11d1ed0a1ec710ce3da451a50d1f097a1a3e9117e43a86662eccd0914699a4fd43033954e35c50a3419d1a284814aa7c3da468eb9612b9)))
(br 81
(br 156
(k 7 10 0x951130d23c44b5c3f93d13e43c3552bb075a5434a76320f697a2f0d4548ca1aeb54afc8b9191ca8bb4c9a22e72b4e3a1a6d71528c91735da74d2428bbacbab90b94062e3ae1a1553ed4340ae475a84fe11775a2c9f8c88a9d6bf117a19153ad3f7dae552cd)
(k 7 12 0x3950d0b93150e314ef333dc669763358a4d51934d732118b030ee7b869ae486a42c56bcfc5c97640d216284fb150e152c57b8c53dc6998b216b8349dc5c92162b5e7e8918a18a9f40e6e334505214fb14ee2e4c543869ae4c5242b56bc54509728098a8e87bcfe323347dae421d523bb1642eb))
(k 7 14 0x4fd234567a95434f5285013446b9ee7595e539ea4d481d0c7b3ad421dca768b342349ab35422bd2a13e8d2a4d3478cd19a8d09f3459b3553866c84e51ca8d1a2d36baec27d768190d1d703a18bb11546abc57a1e75a069d07b50b366a4f50d242f50af0ef5191a2a275d70154afc1fcee43d0319b3f0cda091d335a219b3790c54eb3386699ca93adee242d306790aedaec5)))))
(br 142
(br 96
(br 114
(br 70
(k 7 11 0xa6a429bad5170f750d3624299a5c348b937a0843a2e922651786a84484a597e1a45c8b97e62a488710e6728e6e28cbfa18990beb597b147b95e4389aa24a111e3b8be44d3743b162e10aa145ba4909d22964dc85130774de9648830cfd36e94b887a965f43487c4c7486119d4219d2f62cdd0ed1)
(br 98
(k 6 9 0x5aa2485096c5c43b451225c8f5a843d045ca871710ed1509d4575431d32d8b84bba543a09a225c8f5aa0425e6e23c97898a1a5cbe99)
(k 7 11 0x8ba5a892868685fd0d7268a045244dd49579ad421e4939ada2990bf26ca7868bf23c9b29dea50d721fd0b14e9b74942851337e898a86890be3f6268f7a8bf225d2224a0a3da22fc45e6e68a1c43a16292d17ec4c3a62e68935421162855e63117509fd72751315c8a191f6d689311328f1124d973437a840a3c89a249b29e1ab5)))
(br 104
(br 98
(k 6 9 0x11b213a4424e9469c40619fba51a971271dc7544902af26e23cfd50e4e49ece3a62e274ee3a5671dc74c5d1a87)
(k 7 10 0x758993326b3f74a5c3387759d032a8cb12e81a24ea8710d4384364e81a1caa142873aa74aaa8223d153c893976870eb0ff2725ebb439434bcd51a45d2740490a26a19fa4d48d3f5d2970b3cdd019388fc9c8ba5c1c43b7eaed0346a1ceaad14e0d30d90881436261dc1d6032711e3babc34a9e5eb5))
(br 129
(br 122
(k 7 13 0x4397f43282659bc5ca2c36a2e23c9d4593108b18c778691f4b13136d554e29c3b8894594e9da094326ca75a9a447893a9cda3147e98a5f26cee9921e26ca7164b9aa91729e322fc8b264a74e81e69299628a1ae48f29d6a81)
(k 7 12 0x142990bf21d728b14221cbf273334244beaaa710e5551953a161a9d098a868723c98a9e6a21c7ea9eaa3a86725c871d516ad12e5395a50ca1a9d728c8569369729e1ab51328b96a8c97e4b8bf184b945c992d45fc24eec5))
(br 134
(br 64
(k 7 11 0xa71178994e4b1c4aaa32590659644d5f9554654e29d368507729eaa0774adee93a9c87a4f178c8bf29c93c653af511a1e53243d198bb1417d1e32c8f6289732c518be50d5e8f3891344849d19a6bdd4eb5)
(k 7 12 0x12e29c997aa745f94e43a1429cd2b514221d5a8d053ccd17424f531414f2725e6615613554e84847a89296539134ba756a2d49185f32d4987b15322648b909298bf25d32c50691e47162897abc6944ad51a77))
(k 7 11 0x11b555cad4216875c8971d28746ab409e42cbc42ba66a23da6f50a1a1c8f8bfa1843cd5d28d5688cba42161f437a814987a14479841ef4143d2d5ca5dd2c523e478bf24e99bdd8a25c2e52ec5266857494108f42c3d27a1bd50317)))))
(br 101
(br 104
(k 6 9 0x296204439d67210f232264e9d206698a721d270d62e90f153fab44e853cfd158193f0ea19d2250933153f8a12741dd278aa655ecd0ba8788f29e0623da6274895788f2359ab5)
(br 64
(k 6 11 0x3d448d3f3f6124c94e14f237aa74425175089f5c8f621228532af91b34749fa34c3ba4e7f3dd325353f2162ec519a7b901023d9a7136c367e1fc3b94f032bc4fceea30f5a6bdd1224eef29e46b5)
(br 79
(k 6 11 0x669d4334a0942ad0a344b166f090c550e1e3144294246d0c46d0519818c569c5c5688d668a091aad81a9c4dd8a66845c50e2b379fb15466989d08d50b355e99)
(k 7 10 0x14e849170f70934a749c8e246939234d2b50fe519ee2d55e9908d5c869a658a4e8b92248ac847bcc56a1eab9334266629d0912657e21341439214c490a63550ff4153ab445d1e15a6953ad4db0328229b3d486120bb215a889454848695a8c52d4ee16a598ac9d463147aa641127751ad55e42421d5b4109e9fe8227f413bad6060da7f0b547c9d17146266427708d5c93a62a1da6ef))))
(br 116
(br 98
(br 104
(k 6 9 0x27450c43cc5127f13a27f1719b373fbac27d0ebb0774dd12af02f9855a504a0a329d408e521e4e8779f8f2cd4c891c3d4b4cc4ded73f11787a668721e999139fa6d1a97)
(br 114
(k 7 9 0x971761dd2e990f67592e2bc9ba5d1a610bb25d1212e53282a4a9a614689726ceb4cc84214978b875a668d30cc44c89743e2e5944de2f5b1334b10a5d92f4f536421d657984bb13d4dc4cd0cbe1345d5ca5e8281)
(k 7 10 0x3fc3c27512f714126ea1c3d2d669414b467438f70f74fe829699d729710e1632f99d2e4fd1eeb0bb26eaf09e668a32bcc2f71729721228c977bcd6824b496bdc2052e10b31a1c3e2e13a810a212e5146c2425d1b1702fa5d9a4da66429f)))
(br 102
(k 6 10 0x2643ad7e4d62e812868c8eb9a9234661a5055525caac8ceb282aac2e428b0f72ee462b5d60a75dc8c9714e8bbad0a1d6bf2b49aae4ea9f12325dfa0f23aab4a19a95ed1)
(k 7 12 0x45ab406340a5d0ae508b7a890cc486a2f0f22ea321a893ad3a28c3f4a5a349e8b5688b3dc4590d45c8b879ee7b1ee1a516891354f88b2761aeb4282453a50bf452ceb50a35cabf0b92463aa845c942fd728d71d4fd1d6318aa7eb455abb)))
(br 126
(br 104
(k 7 10 0x6b284539ae0ced78990e8d09735e262468d43ab427d5a0bb25cf633a1c22c7b246675d94b0cf134bcd51ab91ae2b4d74b8bb26e7f13a44abc0be79698895db5e5e176d71024ca5e2624e7f11511f2744abc9d1374faec40a5d0ec513248d5a11649ccf1550853c8d1a1dc2931536a855e2342367e2048d9199419693155c87925ca126e3c87749cfe4fc794ba658acd)
(br 98
(k 6 10 0xaf33469141518a1505ee5259a9904bd05ee66a044c466d244ba7c814cc0c2ed12509022832725d3221cbf84bbca883c8a289284619883da86828487b9aea11467bd0532e5)
(k 7 13 0x3bc29e26519aee51a6458a377ab47a9124d4ef0911451653912e50e553c0e6226b3112229e630328650e82ef568bb1773513253c0c819414264eef06d1ed1653891d04eae550afc0a0cde6b550f68ad248ac0d4227d5acd07a8a798a366a0854085f93f3146a2c4094223662a78185fcc42fd76a7425de2044dcf540a15cab9)))
(br 86
(br 161
(br 104
(k 6 10 0x424504f21fca5916873ac544e91524eeb22a75a1cfe26c84a1d2ec504d91e671d634a9c8ab5cf2b50b580929525010ea19c40c861a66a7fb1917418a89ba2c9b9fc970714b9a612cd)
(k 7 15 0x8494ebf0d721c755c9016682828d8ac3c8b94f0314f0d5fa2c38a6e5c82147169a3451ad52d6289d2148d0a7818a72662a794b57e17e14f030a35f99a629729ecd62a5117228d8a26aa4c559a61a087f20675afc9bb3542336029f22e4b88f5a8871d693d058a40c22e8284bad7eef))
(br 151
(k 7 12 0x176a72d4bf16ad317e2ecb9439ae2fcd74c84c50e6baec98a02bf468d769a2c22ccd21e819d6bf9a87115b6ba6f216981c56b3109d1fd332162a7c202b59390e53bbc5d90f629239384698a5db5da608f9aaecb5808b508f5a97652d373f917350f2c526eef49c4fa4e24c8b6bb4e2ad1)
(k 6 9 0xd321669c84a097e69c0c6690b5f92169a7c28d765fbbc2fd3e34cbf81889aec50afddef508b3bca2509a649d0b3bd7e3346bb4d6b0d13d2e62a5a8872eccd10eb90cd5ac34ead1)))
(br 151
(br 76
(k 7 9 0x69b5c9b94e34daed1127919554492740cef7aafc908a18692328693c55a2cd1ea8089f4d8d744ad46b9ee19cf7818339ef0d3b9271d677778f70c68f1dc7b94669976d77284dd46771a6879159b99c99a7e69b5c1c490cdca2f74f834dae7921e9b99c9b9fda2c5)
(k 6 9 0x3ad3abf33434dca66ae4c509d5f901668d35c98b330ef1c5014788f2e4ce2e5ee224c53b88d13e869c4b90b91c53e4c5cac50e25cb4daeb5))
(k 6 11 0x6991777ae45f8d313122ea169a1572e50efb5a263da629f9ca265ea9d1175ca3286b347a877a327aa041d6cd34cf54650271479123bc6bc84e52868f8d36ba0572b5)))))))
(br 76
(br 160
(br 126
(br 98
(k 6 10 0x12f2b13f5489e9ace924e4b9e5a3310c1339a6518a90f52fb952f0b0d725da235c9b54c4c4192a48dca77c2409519b3733a7c97688519a65d9a5df15)
(k 7 12 0x1154fa8491847c3c2866e9f8ab444a8959cae9918e93342b4d666cd44fbd4a6a4695878f50ca3acc44ba6291cd6262844b94e4c4a19bc0c9ba4eef12a4dc6766b462abb095959122a4ef08b56844c3d134ec0e621ee5da7c5d95e152e97bcacef9184895eef0ad2859a48c0e2abf1de508bf142e57a8e543d1509746c4da2c1))
(br 138
(br 102
(k 6 10 0x659ea19703b08afa4a548592a4d50b4589ecd50b4fab454a2e26b615253ec51162eccb819398b89bc2c5db1432d2f9b92f32e7b354fa84a188789aa855f3749c4e49f579dca7979271433babd96d1)
(k 7 10 0x32deab50bb07757b2d2a1caf51a58b4d0d1285ca5a8689a58a0958786995eef80ad4c565cf45d833a7cef3958a3958221e69a6c34ca787a02692443babd968d12a12eef0fe4bb443f92e9f628d33bc3bd4f2f5d853a7c1b45d93bbc538539e64ed134d963bc33a2e8b10b8188b77a457ead))
(br 122
(k 6 12 0xef0d744c8498c0c909de93845ab606bf1de0e57497d2ec51179384e84e9a65fc3d1736cc606cb12140c89bbce5569d2bb0f749e2e81893c8e42cd0da17e53c0d3ac1)
(k 7 9 0x60917a18519764ba7dd23bc979ec2425d8a2a4c50ee6b92f0ba285dc8c2058a3aa5ceb9a9350c65694262b2c6289712f171164a8834fc8e6ae984b345d8bb1d63ac9774b144684ba35a25358ac19084bb14759234b87f31435d5b235dba612e5))))
(br 154
(br 151
(br 138
(k 6 8 0x13143c344ef989232634b80c9c98a02406462d45acc4315a2693361e7709f3358a688346970f13ead988d180cdc1e5a28197e609763459aa7)
(k 7 11 0x3acf71d6cd39440c54c3c27da6c521e57afe621ca6d053c0eaa9d60bd407723cd28d6097624e8795ebf13ac17ac045082bd1291a84aecc57e224509d32315b315d829e46bb688a124e5db44f560bf49395e3d58220268a2449cf75acc43dd6a5db06965849fc0495a97310793b94ec107729d0160ccc2ee622758266b461e15e4067f277d868c3c6ba0333262579826895a5d8bf2ecaf80c9e470d))
(br 133
(k 7 11 0x1011033ac9774b140eb339ae8b569033add2425fabf0bf9387f28cd322aaf3bb2c1d4d19383f4ea893152e3d4a1314d133880a34fd72b04a88b5389ea6295a48ceb584419af511f7217482a99c458ce9f35c4fabd421378aabda2cd)
(br 79
(k 7 9 0xc521a84a2abf1a2cd1015a84ec34f55f90d3d59b3910d5d87bbd57e45cf71372124690c258a2470d4249ba472166ba4255a23a4951235092368b357612366a8435eba84cc57efd21e66915519153d5a64543bb355ecb)
(br 70
(k 7 12 0x68b148aafc778c54062a2ec2fa270f2870186921314d114334c05cac106098a989dca787887cc4c145cd18682a61f3110656c85ea0d3153d602cb19624281bd57e48495242e53458a4244b8eb41c859ae9050d44548d651cc576247510afaea13315f8a143582226d7226c1335a2fd)
(br 61
(br 187
(k 7 9 0x1b432ca77a98a9d21e4e4f72fd822fcb574c342546bba57618d8a1de689fd961212a90f6ba2d7ead09587a46395820c199a126935d7efd0e97d83fb2cfd8790d484cb3f4b08d7a8a42e9116a113f5d8c54b8bb6bb4646cd)
(k 7 11 0xbb4a98a2ed013056b0d086c05829d1825fbf4254e95d98a1fd960f31525c348aabb6882aa2d7ead17e6290d3a487bf576d70509a33942517485157d875a0c3dd1668ab47e8a774aecd7918ad2847eb461ecd))
(k 7 11 0x95344485ea808ad1a2cd7488a89544a46d17eaec569ea24275ba59a213317eafc689313450974b143d4424eec52b6622b602335a2cb21a1163bbd45fc353a7286321a7762b04315313062a19656cc6120eecb3061a334a8c3466c85d2b5))))))
(br 148
(br 70
(k 7 13 0x3346284bb05a274b9450866a630f3bc33a5498a429f3958a27c8b39433a555b150d75d8349af2f6285f2bc989a4915f8a30ff0f3dcaf6584d87734b14e560c34819172970d8a89192f8aafc54b2d22455423bd1722e36c0c5f996a905fd2e5e65c3662395552aa91b2ce990bd44c44aa1aa15d8a11de548a5bd61b315f872c3582fd)
(br 133
(k 6 9 0x3945abd4484953462a72ab43ed8a15b275f8cb3056b0d06734ca30be9762982fd18a7a9232d61a24355242b57486735d0950857c55a2cd)
(br 79
(k 7 9 0x569a23a4ad62b94628c50fecb2fd5b1516a454ba36869c0c5f89769c555af512a6597e5a87f1318799c9762c34868ad284d1a18f5549231373f840cdccf1512174a5d8acd091ba59a2a23a4bf26ea31766251628bf06da6b3542fd)
(br 151
(k 7 11 0xe5262f50e587bf4668cd5a8c521e7ba4eb59885d97e3356b0f1275f92762becf6394b50ee33b15830d04797f0d878e53448797f0d3be4e02bd4268b361a316630f3b8bb1273f61b0f53862c84ef39466b466f15)
(br 61
(k 7 13 0x951b4729eaad1d26297e60bf42861a3692a548a943e4268b3436865bd61a1d2e512791bd55a305fa2b47eaecd722b0f669141358a3a4d1669213455a1ea84b3542254cd19ae95ad34368bf21ecb16a2fd8ac18687a9ca358d74a9d2bb0c6c532c45afd5a1cae9254c53044357687afdfa49c7ec3c659d27e8fd2da423dd277ac8d9b77)
(k 6 9 0xe53d4255ea2562a0fed172ab4485ea749a2cd17e2fdd22fca925477345960fe5f8eec560c34a883b952c59883bb1582fd))))))
(br 138
(k 7 11 0xc518aa3254cd18321242b518a908b54a9462b4552457e45cd14859a7b1ca2fc87b2ec2434e5608cb2fe02284c540480b2e428d176628bb2d52a315462025f11a915f8c526e8ba8419e6ed1668579a6cb90a7c3b92e5f99a394d193828d6aaa93f91c34314d160bee430b0b57a982395422fcc1868cd688770b5578d134c36420e560d0c53bbe032f)
(br 134
(k 7 11 0x1fcaf15f2312a91891b94954f8a735e5e1af2f46aec7a850a14449a28d72b04519ee90921979421a2608c25f26c43e626946b14658d732dd220c90a96c532d465845dd44659762edaf214aad45686095af5182c528891bbca5a070b13a5692b27aa9420d248bdc3dd3ea3122bb21e6b9ee1b4ee8b0eeaf24e182c58792112b27aa8a892b5712b279199d1abf)
(k 7 11 0x2358a3ee1645d2184b3460a1224e779a646aec759764ba5ec5097469426898ac190b9418b0f16a87aa4ef085cdc69982ef8f86b3a4bf87c0c1eeb53490f3dd3e22cf746c5e62f51826297e2fe7225695142f517e628bf3160731878d12fc68cc61639612fd))))))
(br 70
(br 160
(br 126
(k 7 12 0xcb12a8a9159a9234c5ca456064d4953bc93b96121ca8199d4e0ca569433114243c74bde567793128454ba5cb2306bcd55a50c5516bf12a22495549033bce55688b4244566a8499c45a5672b5ca750aec2b4a14589b22424516a12b5de116e9116ad72b04304cd074a5c876099731878bb32c25d8221c7f25c675dcd6260ca8712e912ee32d1)
(br 116
(k 7 10 0x2e58321172a92422a52121e90b456a27e91a544052a90ad65a266255ef231a2973ae6acd0b94b89d6686125d2a52ccd1355c902970cd7ba4228caf25e12614f8a5bac9721e90b35a2c515243cf78b82bd82979087b3ad232ba4b8af26e21e2e95a469730b1612e505fc8dca1ee4861f2366862d2535484e518a814b84ba9c8b2d606f5)
(br 96
(k 6 11 0x25a56976c508b95e34bbd8a12f55050d731719d7e4b8751950e8b56c54525421f745628a6c9cbb25da252498923373bc4b97e3ec9e24516ad1de9893134b162ae5)
(br 101
(k 6 8 0x22e68b347792b3bc7b88951c5e4e29b17668a72d606f519a5698a28cd380880a3ca69deaf5a8668cd4ac3c56c0d4f15)
(k 7 11 0x8a9156bafc5092acd1154a912455aeb51de72b14185311a58a396021ca77c9d037a8b90d745afc819ca77aec729dec58a8e522e72b5cd110321c9f3bc958aae413d273d9d649d037a84f3bc5253e4a9dea3172779ca21ca71cad73c8b93aa2e2abf12d778977286945c34b9434bbe2a1fc9726e2fb94ef84b1686ad)))))
(br 148
(br 96
(br 114
(k 6 11 0x292bf26c7d9173ecb5268b5899494dc489357e4dba4489163ec8ba4432865516928ba1c9e184b50fe3ed174b8fb2d49ee934ab4438d21a5f65ab142a95534874a5c1de9687136a5c4e1ad1)
(k 7 11 0x4bae4e90bf28696bbc3392ea1b4612c51171debb62845c675f92e4844c6aea1d250e8b56c545788f26c47b444b95e7116a688d134a12c58797648844d2e3150ed122a0be32d7d0e8b56c34434a110ead2668aae5160e277c3612fd))
(br 126
(k 7 10 0x1522468aab522bf12acd23e0e30f2151598ae4335425c8b9335d2396623d5318a86b90f4b1225093130afe1b330912857e4c44a97ea15d827c8ac0cdaa1668f543c2fd432860677c5572a709f13730b96623bc43c35424c4a15d99a263353bd7309)
(br 116
(k 6 10 0x1037aa2c48b955abf2e46584cd2e6926225cd2e568ad48190f3ad0a4b875a1427d72977d84b973215a9a2c5256818f5285518b845c8c4594e5aa5c62bae4210f538eb3b9073d12e3ad0f33b15a2cd)
(k 7 13 0x729156bafccd3147b8672bd2a1c58a0e30d254c56bad4868ef394958a84ac557252d2740c13ed7245461cb3128472a1a9145c557e40d174550d424e516a848b572cc4a16290d68848868b16630d20640e62f52422fe1a62c565ead0f71230f8b8af5a8d32d5a224229e06b52067bc5dea2bc27c95878ad28606a714262a1a98c5e2acb))))
(br 96
(br 104
(k 7 11 0x90c5d27202729dc43d199784db164274a3c4c5fa8ca1a9090d89844d37569ca6974a5c998267234ba4ead099d264e25d0d89c3c1d87145aedfa10f4ce26fd405ca44d373a5194341fd5a33a8674c258a87)
(k 7 12 0x1a602e50be38817c7129c3d013b8c52b6060adabb1456a1afd77c240d3012b61a21c8990e74ae48aa126962898ab458531438d2c53a4748ad34c05cb17089314b94088f2024855a977788aa24b9212c5038bdd1387c3486ba5013b8ad31426d5b0172ad480901869d2266e52bd422fca4a628488bd2533aca1d5a25c790cebf23e870773c9d2b53f5728b))
(br 126
(k 7 10 0xbebf56cc4cd014c674f94662b911548d161c4a110e5f99a61b08a12eccd246b9a8ccc508a1a8834afcb998a9c5c90d9192b17f2717e669d286c8d42116ad28450aec28ae663090336468b34c918a9989af0f24635e2648e1e975c88f21c6b90e879ec5c90e66a5c3352e19d4e1ec6743c8d76d1)
(br 116
(k 7 14 0xad35d17332bcf740dea3ac57c84519ee81c5dcabf1ea5396acb091c26a2033a2e4675a0e42cd091c26a2232819cb170349849f91748eae514f86172c266227c25d3e6109712e872bdca45cfb11f094f9442e4cd8b8af25df68190b1433499b5d160b2388a234c241446984ccc52ccd9089f26c8784b152e20d334640e2288d3174bc2466a3224621e2e9784b15d6d1)
(br 101
(k 6 10 0xf5087868f77aa1480c54cd146454f598a4234e024515a66a9c38aa21ee879c6622622be430f8a8af2e602b50a90f243c9e1ad1)
(k 7 11 0x2024062b3321a5d99a27d8afb2024a9121c58a7b919455016bad48aa124248aa12bf509152e48a8d33962e0d29f84b147285110e539e516bf988b980875917297234bc244bc35a22fc3494e6b90ebb2e47591622d7e29c875dc045d9ea809a34909f988b51cafb9090d68b165ead)))))))
(br 148
(br 58
(br 126
(k 7 11 0x2b44c55a48afc8cb3456b04669523352a334613055a0cd62a5427ca235cc260ab45d8a32edde81a84df411d262860ba4a131656314e59880794fb369295206ad1035fa862a15a54a5a50aecc512a98942bf86ccc3bd5a3361a13f4a9c4c107b86a858b09)
(br 86
(br 134
(k 6 9 0x28d3eb51a649cef5d97e62c844f9761e485a2d7e425973109f43a843351e45d2724ecd21cfe21d7645869c4d2ed1)
(k 7 13 0x1173453366cd4c50cb25b43628a1b459b090bb31936698e21c4c10fb85c851621d310d2978669728b424b585cde0613165cd4989f70b1614c66a2fccd81850c5c66d06934334d3e5248f28343284458c184d55de2e432c22d8343a5a1c7d9553ecd75cc843048b4392e6bc4c2e4db2f085d54d79b82c9fe86cd68c5412e69a4eef19703a08793dd2d1465d92f418b9f6484b92165c944969c516f5))
(k 7 13 0x314608c574b943957250bd46d05862a3d672b9728b95a8eb62884b14b56585db94b512ec5748b93143ed4331462ba572e560cb43ed523ec2552298a2d7e34d6a3ecb54fd31628b574887b15093444795eb565c344650d15295242b98a8a9242f51530d9c83de2ef51555c98b0915248c5412b1557b4596242c50c590ae4912d4629225ab45d2cd)))
(br 126
(k 5 9 0xa74cd094291513e3dc252ab930429b414a9414254221f3342572cd2563361a254ef39682c5)
(k 7 11 0x32c54842d34e95c869c8d96f5085115a69345d3a5723a4d115536ae582e52128aa327a8454eb4ab4e1a1ca7a8e53d69a759757214f0d3448a9cab960881a46f50d257c3596b517625ab9728698690d65897175d2c505abae1a25dea2e50d1175c9ea45cb586ce62a21b0f2bc1fe7a2d61a3ddea7b6584a81fe2e689ed43350b9459a30b10f27e2e68b15d2cd)))
(br 126
(k 7 11 0x424919274eb444244bd052a4254209f4ba55a2cd2824254211515f232a92384b452a424d1247410f6a166aec4294e123729af2f176539ec66a7e6649c74c8e1225c4b9e43c855aab35a2b90f53453ac1)
(br 96
(k 6 8 0x11936bd43691796b140b936cb5eae526645c696289323ca34243c844c25ee32d46695ac341a30f0599c9a45f9577bc261a55c979bc5fa2c97a9dea9d)
(k 7 12 0x9d0f5548f53ad3abf03ee5a5d72ae44042bcd78a939405d695225a64051535d72b505abae1a0fb5c8952d4a186ce62acd1726283d93eb93459a18a66c5c4ec24d10e2918cd3dad61a2067bc5ca77ab2c2e5ea10154afc2eae5ca0bb2113e5049f4bcb58a0a199a2e68c3425e2e2845da56470904d314b92568251cb912e959685d9ae7b50c859ae9)))))))))))
(br 88
(br 133
(br 99
(br 122
(br 96
(br 95
(k 6 9 0x7d8e95a8f102349ae97196459bc9391e49d2a49c93b5d2e7b0fda08ad9a893c5e1a49c93d1c93c75968723a0cba0964714e92a504a0b5c869969114165c74fa93)
(k 7 11 0x8f116ad126cb0b372a4e5188b1be7e21e3e49c4598c869bd1e24447c74d78c9431ca49d2a7b24e318de8f87a5c2f90f4b9491fa968fd4b6b2734351e15a97071968e5928a5a4a3cc64c457cb422f5939c944a8734351e23c86a569257d34defb))
(br 101
(k 7 11 0x4691e4fc3c2153ebf04993e6f8288ba34a6a0a1bc7d424e69303aa0b633ca7e1e27e6f789631313ec3c8ba133f14724cfa84c9d7e7b15f27c3eabc5784ea3e2e8d8792509f8bc6c1bd1e4fc0c4fc2423e4a62cafa094d84c3e0aa5)
(br 126
(br 125
(k 7 10 0x8f87a7e6fba93515b2d4a5e29708756837ab546494954785ca8c8f14c954fa9449cde9588f26b1f0df3f7289587acc4a67e5361e51c94cfd0f2fc824942a67f29af812a9f5ccd412a752b49f9fcb49389f9fca5e27b)
(k 7 10 0x87cc487c744de3af115f3d92e5fc9449c4d55a4fa5e5a1ec9f5f92d4c4438e64f4aca6a6a25c8d4a9ee1f0915a2575f4a85f11e56c4e7e12f1312f37509132cc9fab45685b25c6f9593e9578847847a1d664bc9425cb31ecea4950e95878972cc4a9ed7f41))
(br 86
(br 82
(k 6 11 0x1094952f2d0874be824b40f246dd6871d8b89f0c67321d1b849414b44393e3d9e64b0f1094b53e4244acb64afb12a8e847eba8bcbe5af1)
(k 7 11 0x22c9f13ebf1094c53e4588b46849cdf257d88510da3a6b275f816549968ef86d35e27b1ae3990e8e839a2c35e82630ef78a1e3ed09969ecba1226321e5365a7b0f2a0cd4969be4a9708f2e8459ec87879f650892887a5b252e98d2e07d8e61a87086d1d224a9167b5f8a4c3c4ad0486c6c4b92a2390f39c94deb3))
(k 7 11 0x1033ec144a952bf04eb5df65fcc43984ec3d09095399532d7da9440c1bce70f82887c64274ca957d89143d1d5facc49e3a729ae35c7310f49e3a35d3a51d0f35e5aa53d891254e51ccde9711646566167498689528424a7d3dafd3e2a50f10da4c150920a5fc951f1b1053c4fb528e54b86f3c4fb13e789f6a513e72a5d7250812f258e9ca8712d49e4a4963a729bd66a3)))))
(br 126
(br 104
(br 105
(k 5 7 0x4dd132622544ac3d0e2549312a9f39c244590e4a89d21c855187b41d26b90ea1b5ca4e52aaf)
(k 7 12 0x479d466a145cb944b61293a548ea2627d9a166cda084fb349584c14438af21d3a33484a3b2319a5c88f2e50e57cc53e24b1d3341f66e92cc532214e515f357d84fcb34993ecd829e423d5a24c8f4a81ee13053e893668935c93125e4ac8d0e8d08fad92a41437c4cfa0a665c750923ab34383a8dae52555e167352a29a8b3a0c159aa1))
(br 146
(br 130
(k 6 11 0x3345f9394dd4743eb62ccbf43d2f958bf13751d96a5276b3ae8a5819f42767227d0227e6ab90a53792e1bc97898379cc5f8df5d25e1295)
(br 105
(k 6 11 0x13e4bab4aca6a952ba89a3a7d0be4fa7615f37a2c57e629da7c975683dced2aa51ca13552a2c8fa5c932565228c9325e76b9091ce4734aabc5f895578e59787d25eb92561e87)
(k 7 11 0x7d2126689f21d4aad2524a4873dae49489f39493a1e7bac82be4e95a088795e47d6cc13cbec4a848e3e87ab484a550e1d484c3c9f2b54a0f2ad66872c7c9490e7da5a9f0873dc3d72972ba899414249a8fb1d438955793525572bf)))
(br 92
(k 6 10 0x4fa1ea541443d554f95556cd44f95556a540db35aab94254f621c5292a7b8783790ea50de43a543794647d274ed2e47cbf43cd55a15b3507b369029aa941bc973da553e49d2d24f394a5cafb)
(br 134
(k 5 8 0x24678abc78b34556260ea568a172c4e4633513255e2990ea49d2a565ca4d59afb)
(br 152
(k 7 13 0x468a95f9d45f9a67da144de1e4ddf61bc87698579264393ed365a943ecea19a8532cda44ccb5287348c87a3a334a54fcdc338eb130da84b2e6aa10fb0de505093eee20be899974148d11ae9d6aa5044b97e699168a11644d2e439b42b70f1463db4cbe34e2665d754a4bcbf0d33993b4f90f3710e34ce71332e6aad)
(k 7 10 0xcd09fc16731311342c7404b89d463a20a9ab36729912309532cdf075786d26a5532d9a0fa0de6766cfc5f8cb19d5f230de3ec1e274108b24c9f32d9a334871cd661ca4a9cd2e44c4f90e37a549b8874aa26671134990ecb91c241bc879b9f69d81f67f41898f11164bd049abed9a50437a462832343c4c22d418e8a125cfb9ab341bd0f39873598cd9f866a268b25c9f17e87a3e8791c26aaad))))))
(br 120
(k 7 11 0x146b90a55089cc1c46b2d730520e658af223134ac342651789822665a6517a2c3409943ace2355022c87a1d54daa58eab428cef32e1a166a313f0732d4241c48490c5e8aaaa0a1d66aa31053eb2d72121b0d144593e20f213794b5522e8999677c355acd)
(br 125
(br 114
(k 7 9 0x10720e60abc9c95a83ae4609722cca6907aca3caf86c9c1729712ac11594793f07107479074fab642139568acce60e9f2bc41e5a5b5599ca3e1ad711e48d3e09d6ba3cb9254918871bd6621f430f3594bab64b09)
(k 7 12 0x4b4b921e41e42d724223c9fae9ae1bd354844f8319951f5d3986f099aca6a8f052d64e687938790de4c90e65276a6cb52f0910e10f438d737ab64a1af3510f5c95a2bdaf2588b34494c10df074a90749d5e4953504b8f6bf12d31a3c9f92ab49192d49cf660832ce45793f2d83a55ae0be9acfcaf66c34334a52e676294cd12211ea52553f090f625ca547b5e4a272b913e9ca949cb3427c8f96b5e0f05))
(k 7 12 0x87a5e122e481b4424b0f47997090878792e25cb35f847c3d0307b21e8643e4a9784ab63a0875092ead142cb4959a2b44cc751b46424656c750e4895ebf8689cc742855e21a938982bd32a18ec8c44525ae9254b9258ec3dcaef)))))
(br 95
(br 122
(br 75
(br 126
(k 5 8 0x17ca90873d8875985f0953da1c5c8bf3f4fcd44ca4f0d24e24d0f03)
(k 7 12 0x930632e92652e474122e77a7e3bdd67b11d35c4a95b413185a92b273d86b95a613ee86c11179693545cef0ba408d75ac0c81967278e8439aec115e8f4e89aa2e77c3c5cc0c9a9672756c9448d2587a4e2a42fa7e7e5342fd751d2528ea048e89d234a6aba5d98a4b0f1294754140c9e2e18c4e91a81043c5e6292a5293a4e0649c8d1174fd275993f4fab66a3ad034fca4a2e5ac9e1ae9))
(br 117
(k 7 12 0x4bd326095a1bd0618274a2cad81848ab496b04e909aa7dd25153f9893584a1426a998d90d5689f74bc68e6710d4a9522548e9bd67272528e854c8c9f9aa1a116ad28e8eb044c61e93ba6ba3bc7495a60c0e82236ef40e128715210e992542153e43d256649c5a931a7c6c8d88f20e4ee986849d1e43b041c51e47d2741ba606d7)
(br 87
(k 5 7 0x32c7493265aa4ef0ef1aea94c8a965c8c2564e254636b83ea1ddec1)
(br 129
(k 7 10 0x8e95b1721e5690f33a1c4946f0a943cd4cf270de74847525a7a1cced715643ca0ab41267da09231d8b8479271d0559074137a6a6793893d048c881928fd9ac3c5062e1162c9034f87a4f1d4389aa82950b531a3c23b4f434ce8724daec1)
(br 69
(k 7 14 0x7e9d26082b626f130489bf68e67163133137e9d2770e92b4be429522b42b4bee978c5c19cc1a38ef51e9e2a4a7bc62e2648e95a2053e852aaa3aa459bc50f1b0c10953d8b33049615a4a90a78952469ecbf473387493f4d4f7773b860d3c5682e902e9429e23a5525f8b8990aecd4f6525d28508d4caa459bc50f0f)
(k 7 10 0x1de870917781f5533735a7c5a85abc53e7789f9de7d155869557ea64b5549ec84a9e7781ca14f1a3897a9e856b88712a4c9ee4e0f747132d754acc21d5212a8510aef1fa3eaa4f606143bbd820be2d47d3daa41ed3e0f71b494c143bbc254ada68fd2b49d102a4a6a85848fa1df5d5249509d92aa45693b354cacccf0f))))))
(br 126
(k 7 14 0x8788299da693cac869529b867435a713206548d349d039292524eb3568b309641657091532774855a0a4bcad130ea49557274a815259a668a2ad2a132b392c9e1a910b350845cc4971098792e93acd5a4252a748a1255a610f49e4b1d818494ce4bc9e1a8724e1ed2e0ad9a92a974f822d0f3510e21d2792a5e06b90ee938b94252e12395c94e95492506d9392e750c1a392e265253ec9192f5593a561aaf)
(br 130
(k 7 11 0x1d6a1434425a72517216737059a654f86b5dd71b32c6989fc5e3621c4990f178784ea5d7243cd31a622e7f172cc46a5c5992f03848a925d5e46c59c3c49967036b92f16681b5c4b9524a607372369191ba3c35d6e9)
(br 134
(k 7 10 0xf1059bc44289781bbe3a8713f12f1378925818f124afb93a445a860c9df625d1b32cc177abc9296a060a54f7272bc2555a60b4df6d7095939ae3a51111189ab443a542562210e95608a3ce5234d55aef459271de93c448d8ef88994e926a12f3577ab4919e22729abbd0e939ae954c89723674c9c4788374b5d6aeb)
(k 7 13 0x40c0be9baceaaf104250e8ba14aabc6362161e81878a92871e33775826ab984d0caac452eef069b5d270da43d274aa4249e6a978490318219d66554b34bc25df2511d0ef3ed363235ceb4a9968d89f35c6092eef928ef32d197881a6834f91e4bb5dd2b5)))))
(br 107
(br 96
(k 7 11 0xf516aeb12efb8684949987923474378c72d5abd41bd2e3d52587bedca29447bd44748e95b25729eb0f0f6478831f4950f58dd1cdeb581a6c07d5a8df2d7a87da561a25a4188e8839698d6af503acb5ea86bedcaaf1ca4b4499331d7a847606e525a9389929b0910e3794331c961ef54b8952b5a6b3)
(br 102
(k 6 10 0x10f25c3b9a234532af206688972ac41d36107074fad61a27c1726f5990d2e486a42854fc1c27e1a9982bac508869666f2d4a120d3e15ea909ac15238da7d3224b0f25c4ba7d5af5)
(br 92
(k 7 10 0x4b93ead1177590a25c7d2068d06f25d3e25c4b9a6759bd669d74c1415efb474759a63ed2e274e242c160e4245361243d1b45c91c260a9d21e214ab24da65790749442c252f1d74850d077da4a40ce9534eb13f4384a5d5ae5)
(k 7 12 0x1bdd6e903ad2b0d0a541d06e574abc8689512b254c806d4ad34369f4f61538ba0d4b2543440d39a3a6a20c7d758a2a727d9184291b36a0d4b0574a7c20aa18da1e20a850de9d6990d414475258784c9ec8769b960643443cd342b95d6206529d68f0a5a721479ca0e1aeb4fc1c23c3d9be06435d63ad5641cd33ad3e20e7594a831f48f57ba56ad1))))
(br 87
(br 96
(k 7 10 0x31a5c55d4d96c9dea0de977ea547a883a349709183bed2a23a7dc9d075ac3428eb586833ad4ab21e8725deaef156116f5878e9032a065af55a849c9df611a7d96b0d3d45a91ae94d88d10f21d1641cde9710d77849cc72d7aad4838acc1c9393bed2ae5)
(br 101
(k 7 15 0x4343789568bf443d9a51d6a19a9f2a43e893a570f3ab45fa2a4ef49deb3121a1f5252a4954341d5052ad364f90e43c9f49c8713593aad3a4ab45fa0ee9f092a62993baa486c9dea13f1b51c66a1ddf2312b8492b87869ba4a12a493a4a957e89f2a5ea0f53361e849dc8777a942543ea7e0a5361a43469a0a34d2ad17e886bc5df07)
(br 102
(k 7 11 0xfaa9142789f70d12591a0a24692875aaaaca1155546470533b44484ef9292755e1a3bc3ea7dea1359ba7c3b90eef50887bf4fb12691c15a2990d17d9de3bd4aa30b93ee4213e5abc44148741bee1a2d486bc5de3ec82bf5a307)
(k 6 11 0x107107868831dd0772ba40937dc1c4b9d64760ee90fb83a8dcab910528dca10643cd4e5255fa0ef75a8c4154a75a4ee90379c5d6434419164991f1d7290d748e5236e982c1d6ad1))))
(br 119
(br 101
(k 7 9 0x10d1e25ac7491bd43792628aa14fb34848678e88ca6c78a7d9a17c9b23c4f91d4c45ad3536677ac3c21a2d66252a6cee1ea2859a9f29a3d9829b3387acdc669822794733c64f143c0c3d55619b093d56a4351d11721d4a60bd44993e2950ecd8c9e2a3)
(k 7 11 0xa35c88775b948690911175b950d56856a1c495095055a977ab048690d729350ad43aac5361e977a884ab423675a14ce11651a371d41d0ea10eb42845d0a678d8eb839462e475c1c8d8659ca8c3391619546ad43bc486a4a3c509568eb26b394949f9bd0951a5d9ab3))
(br 79
(br 131
(k 4 6 0x731f6a33ac415a220ab9789d6cd14278946cb)
(br 139
(k 6 10 0xe529546fb3ac5093212eb31ea828a6bd5e2b951840d0f3ad56f512d4a5eaf156b344154a3a474a9474bad6ad304753b69a960a0832a65aa546c8ca0a4154b030790f267a7c3deacb)
(k 7 13 0x1fab323aeb0d126ea14c8a12e4d17e89299c7e9ea92a5d5a2b456bd45688ea12a12aa4266aad345fb372e4157819e4ab25dfb2559b341fa851d2b5848ad0fa4aad5d6d3109295a60857ec244c4f256885509a21f5e2cd20a3c89b26b0955bd4cecb)))
(br 75
(br 135
(k 7 11 0xe51ca9b0fb72ab4569362b49b72bd45c95acd11d7289a9caad212957e884a6ca6a5a8e9ca5f29a8e90e4d94d4752d2fd244390a17c9b4e9350f2e556c943190e957a92506784bf49a87dd54f5ad8fb92ab59ab3)
(k 7 13 0xfb56c351d3f48eb948b8877da4a4341d61a712e4b6ab52537b347e823440a94959696625643053f49092aad242475d2242fb9f82968a7349ceb24e7598e3e4140658bce436d05d31d4847dcb4599f72537b9572d3))
(k 2 2 0x394d1))))))))
(br 145
(br 101
(br 99
(k 7 12 0x8769c4c265253e9424aabc285164993e5788d9a9a6b911acd232698d321e268488b4d44a93ad35cba45f88757884cd63627c4fabcd18389a8f1284e99ed3c4b5354f48514a9553895458a13a527138784aae4a523a212955da1c689258e869b467612541d2cd314a66a2e9e4dd2d84a7e3efd)
(br 87
(k 6 10 0xb93d51920e878eb1fb0f47e56950f53ae1e83c344592ad111d20d2b8f89599c869de1eab1d683a1a68a1c958d1ab9a6788d319a3e8d34a99c7a9de1e3f60e9f)
(br 95
(k 6 9 0x11b34cbb44c3f51621495698955dc24459a65dae426a21e328b2a63608545cd427c7b45aa61e27c9508b87a2ea95dbd418ca7176874a8a71bc874595227469a5443cbd3eeb)
(k 7 12 0x1bdd633c5c8b9168490d3463a085689525b07742952d310d7490d78a2e262a42148b86cd5ea2d4850f68b2a434cce2a4f6214de9575c3c8b9171fb07458cd1fb1d135345fb0909d0be859a8a926d16f58781f50d49536cd3a4fd26a4d86f8bbd5760d13a61e8bc248ba95a626a6999c6692aa71ea74a1a5c871254e99e8a5548a299b0d272e919aa18c8e91f418d0a9569c5dd69f))))
(br 116
(br 99
(br 107
(k 6 11 0x851b4954644f8711b5264b85b25cb321c9f10f424da9309796a1a7b4a89327e4ba727b4eb4c0858d9bd4e4b94b2fca5c3d264b53f46c4bc24f68d)
(k 7 11 0x16653b4d19232345257e90f69a1c2354e14e6f25e83a1e933e84b54572a7287a2c68aed0f131061b5261b47d087aaa351614e8d3d89f14c4699c47d0f4a9ece612a4e94c254e62fc95439ed2e07b7ea55770925a9da128e8426568d9a89729e2154e4ba341ee9a10eb325c9c9397892e7b96a54126719c8872cd0a4e4f63952e9d6983992e8d12e9d093408bb9a9ca8515f41c96bc69e1767b84a55fab9))
(br 95
(br 117
(k 5 7 0x46438b4d350a7699af0d10e53a6ea91565aa1219c8797883425ae2a484a366ee5)
(k 7 11 0xb32330d069a1d16e510f46c45b4d3b8b88b25d353f40a6974eb4dcab92327e87d69a6a21e9d59896a5e2e4749d34c25d3a42bf434c8b438e64fd2e8d72c248e84fa167e27cb309f42a2c8b9ce368790d45c7b1f73f43d2e465764ccbb28eaa9771b13f4688b4ea5b0f54bd4598b327ce61cc72d0e1e43d2e5d90d08ba76369f13237acc84b95a6d7))
(br 107
(k 7 10 0x1ca974d44ba341f53e2cc9f428858792d13f3f43d2ed1052a8b3d428953944a90a4b86f4eacd7211f4352a6f0ee2152aab11a3450aa71091ed2a1cd393e93f1d7450fb3d42a7d6ad30d3136990d34a936b58690959834cf6b5425ca1a65a90a972645aa6c1a67b96a55a2bb)
(k 6 9 0xa78dee55cb4cbb0a1c24f559868bf5770f092bd51d1fb0923b075d868c7495a5b0907d75a131769a7c27e2e16685071c0a2684ad61e27d1d2128ec3da2a7))))
(br 126
(br 104
(br 132
(k 7 11 0xbb27a5625da6ab99c7b14353855d0d2e24a9f29d0a09592a7c59a9c5983a91a4ad5556973384292b25176970b3429355559aa73dc3c8793e29c9f428b329c9f3389f43c4faccf6f709faba3611661256731264fc9f45a56cd2ecce1f6cd14e8d13e7d09f7d8732ec978fa54f6c7)
(k 7 11 0xa7176699193eb1c10ec7468c78cc74474da1f4712a23ec4c1f4e6549075dd152aaf21e25cce3d87b4a895b1d0f428970cec718ebb18e5d92e57a2631cf69508325c936394e858cae45da4a8ea2214e4fc1c53bdc2ed0a29c8724cce4fcf608329e76854fb1c368ea3e91d1272b38abe32cd))
(br 99
(br 92
(k 7 10 0xdf2b2130f27c1652e9d12587a56cd394729a641c7d2fcde0deb349a142fa3e8ea2627c78a2e9e2741bda6959287d2349d176958481bd66855399c8ca4a254a7a28928cdaacfc409ca1cd2b1f8493f13f1f9d84f86987cd4339063353e8109746897529642cc7d8783797f0f23683428594b84f9f4b378a569e7b)
(br 80
(k 6 8 0xa7b3453c741f62666ce48d95b25472d14cf09145578418ce5d9f4a589cf48492b6691d44d0a3345799aa7424cf19)
(k 7 10 0x11b0914ecd09309395acd9b2519a4291b41d32338cd424f6474bf2981ee3a89d465e20c9f27629e3a89a144f99c29e3a66820c9f66cfe127b8c9f41a6b3928fb23f455791f1a620f0f498978cf2b379f6262ec3a93e710c239976672763ece64b91f5d9ec12e9f2ecf60af95d74bb33c661295)))
(br 95
(k 7 10 0x256953942ce3272c743395e5087b3e90f4fd254647d5490f285cb1326a959ca2747d27e1675d1323d8cf5595a564a12a9105f4289ba15662863d8cf550e2338f7454acae330929e4266a10f2ec973dcad2a1093da5484a15cab9)
(k 7 10 0x10f092c252a9f1424a8a10be83a5532af07d5392b4f8a710f538674ad0f4b9c56613f53aa425c9f7b93f53ace324641bd093ed2e4ad3e3ed4eb350b343c4bb25d5e21e7bcad3e09710aa7a7866a9c9784c3c4b90e4fbdd66425cab9))))
(br 76
(br 105
(k 4 6 0x549f48487d92889b1c1ed8ed79ea54d1)
(br 104
(k 5 6 0x515130bb46b5d1d11b6395e46dae5143891a4db5deecd)
(k 7 11 0x549369f1ea3954221d074aabc509360fa8dbd56626c8d43c4688d87a1c8da125f2bd2ad713a4a9ea2bc7bb5ceb21a35c974ebd66a242f5097bd5170d0874595e19c3da1d7695468eb23646c97c3d3a28b1b86a524be42f554afc579ae13b2584841de27d0399f439d15ae84a5443a362be0ea14691354b1c1aec73889b18e718685395ea915246c90cbc7d4da7dea176af1f69791ac707b4da7d42cd)))
(br 131
(k 7 12 0x2cc2e4d74191649b1cbb068b351d35def192a431cd12cce55c9aed31a23957231e76276d16ba3a3459a2e4cd15e63b5df67107ba7c8d9ee3dd3e87a9d9a1a2f76b90d2a57625c5d96a68b5da629c59a551d2e4549454ee32cd12e5d8978e2d1a8a3224c9769b5d8e7b)
(br 66
(br 141
(k 7 10 0x10f0f7668a945d7669a7c45cb33449f6689f21b0f69a9c8791a438d15388c9a67b17669a1c6f598688929f4a131b34d34fb5c9d91966a3a465256b9f6c70931ed7227dae24c9f13e6bcd44ea1b190934087b24c8745a34a78a79d93e0ce45a430f2ed0ea97a83edee8b14e234a9459ec4a95255d0f395168727e50d193889f9f55212ad71af0d69a7dd6bf)
(k 6 10 0x63c948b96663ae4335eed14343ad7e205212aa7d9aec75c9a28d18e3ad7e68aa413f17758d11a2cd35ceb7bc6418eb91aed17b840ae5d6d3))
(k 7 10 0x2ecd30eb5d99a87a7c27d9a1a2cd87a9c335a2f7075c64435d6a94a886bac5dae51abf1a28c869b46124659a28b1f3ed1934d72c70b93454a26d2a1a70d2e4bb12a4351953853bc572c712e5db451a50c4dc9475c3421e4fd0deed11d67bc659ad7)))))))
(br 139
(br 105
(br 82
(k 7 11 0x5d9ca9cae4c71665db5c688d75cc44928b3688d70e583a5c2ccbe3eb1c17d263ecb337a9d7285166494639254fb5cfa35c4f9f442acda225c9c87d9bc7da1cea72b1c3c5392f85f498fb43b5d72a328614f4ee4a7d638469164990e595393ecb27e1f6959bc931ee9e3442728537acdae22c5988b1cd0e3446d49a1487b2d4e11b6ba0ca713f42acc0faa322c819b69a28c8543847276834eb2d3ee9)
(br 117
(k 6 10 0x46d071269aba40dee9558953a53ed723212a6f24e1a1c60e51826a854a9bc9374a9c12b4a9bc4ac3d4e3a4869f442a553ecb02352272c1cde1d28d538ab29c9308572a8daeb9)
(br 107
(k 7 13 0x25468a7c18efb4a9a2990813e8e55c9a2a310d46c448194f43cbfb59039dba424a934c9d228cbf09f28c9d74a04215464c8e94693a3a52a275733524cf73f172204c0ad65c9bdd246c408b99a93b5acb937ba52ab3040a8e3628df62557707)
(k 7 11 0x132bf2cc5989f9bc935fba41d2bf4b96683a1c748e94b85ad16e983c4c2544d52a9f0e6bf12b4a8e55fa5cb374c241394e92ae9139a7bec1394ea8df6275d33f6391111d9ca7e1ed2a27f1d468950a6592729fb953ae94b83792ee90de4ba756609d459466f1d2931167da9c12b2d748e5459764841ed2b2d7da5e0eb9))))
(br 84
(br 102
(k 7 11 0x671570f1f44b89ccfc9f538f71224fbad1e3ad971918e53832aac9fa9c125b19951eb332dee20e2ae7288a3c24e7288a9c47b2dd70d14e0e20e34953c6c559664bc951e27d0f3ad96f50929eccb8793ed1)
(br 117
(k 5 6 0x83a6a2547d88a3c8790625649c3d4e2747d2953ecb)
(k 7 14 0xfa27da21228f4ab1c20deecb1761270725ca56393f5fc4c1ec3dc6e1e13f534f71b13e87ba5022cc7d054446d269a8f4fcf71b092a5a7b8792ee9a38a394a1ec932953b2510d1f5065f8bf5447d0b28d478a397e7e07d3dafd6623c9f5454b1b05fd1cfa4642f95146677474d67e2349d4b8851d49d59ba58e23c96a4abf11b3524a4957eb32957628f3340cf72eea7c3c879066389ea4a7d4fa9596f5)))
(br 70
(br 82
(k 7 10 0x4ba2225d1e3450a0b6d174a9c4a88317311214a36baec232d71f653dae952e62234441d1b6bae435a0ea1429461cb0710a7bc6c57da28cc451ec71ee638c7232f73a63a232f74197608f6394ef50e953bae1ecb)
(br 117
(k 6 8 0x29c539ae29c817aa32cd040c1c5c92b116b81cc86a328788a551ebb06f0f649c3d4e43cbb0f78ea1e5da051ecb)
(br 131
(k 5 8 0x45b34cb1267291b8eb1c8f91e40a22bb11b6889690288a3c936388144576d7)
(br 75
(k 5 7 0x911a30933448943878f15dae41cc3da1c916383987b48c2449bd57e22c3db1d72e9)
(br 159
(k 6 8 0x44c3354e5f97c51b5c2fc7a99ac72f8408b54366a7b6bc6c5f8474be3d68e9a9ed8e0c7a38a314663954b99a9edaee9)
(k 7 11 0x7ab2c659720bf2b43d9aa710a2e485458e5244e632d115dafc3a6764cd2b1cebe46c7ab2ce9409261ea86d7c23deacb1ea1ce125cba68e08f39976f51a2cd0733c5d2b99a887244cd0bb4aa32b988b1c4d437a8e3c4739acb463c3c1566b0374896b1d031d30f889110fb97a1e5fcd636d7))))))
(br 140
(br 117
(k 7 8 0x3793e9d08528dae41d114f9074451ebb06f4f85ca7e721aeb3272a58386bcbc29d668f0fa1bcab5383e9ed729f88b3453833ce51d13a668cd9ca3af74788891c4e9c449a844e94a8312a4746d528a11ea8f669bd3ecb)
(br 123
(k 6 9 0x1637db1c3ed8e9d0e656ca563c740de529663a1f6b32aec6cd0972cc7b2ac598b323d576366c443e8b34e88f2e54a68a8c848857a99a514479d42725947c7447a0d4acb)
(k 7 11 0x63a9481b3466976638cd27451cfc9ca9606d718e5d8c7334972cca54fe060bb638cd6bcfc66a5c1ae9d24acd9aacca551823a9f99a06a565bd43d57e4745992ef5638a30b52757e9712a25d3ac78486397e32d3f0944c31d3af527e3db5e06e9)))
(br 154
(br 49
(br 102
(k 6 10 0x2e4d10b93452e2e4a163859b44a14f89327c4fa85ae850976887b25d429914a46c9dbdda2274972cceb868759671b7a84b99d0f27c52b5e4a8f14a23dd6cb)
(k 7 13 0x5da5447996a506bba56a25cbb23ce932d2a31cbb23c7ab2d4a1cccb2125c8cb27dea27cb36b8cb75a142134d6b8cb75ad44b9d2478d72ec8d9cac74289f20d96a59e9342d4c72edae13ecb758bb09fba58e5d8eb65a15eb0d196898cb17ee9848cb75810e994aaecc718ee96b9b45c9ea2947dae427d0a23e4af56387aa944fbad969d))
(k 7 11 0xc732c1343957e6d74c24274e94b821a7574a5d8e65bd40e53db1c5992e9f4eae48186d0b97d9ea9d6390d2746d9f966d713a1ea86a3c9590d87a9c1470d4293a9f65bac659666394e0ce9f8a775c35259c897a9cc70eb3dc9731cf655a3e561eca732cb32ac4bbd486bae1e18e28e7e7b2cc28d0259badaecd))
(k 6 11 0x8124d11749962cc9768c2440926212a8a7ee924d2e27d96f510a3e849afd3ab92362ce1e1ecb381b5c478f743cab4b887c4487a4d4e28cab24daecd))))))
(br 85
(br 117
(k 7 9 0x44cf710da385499b0d13f197b842ae61f1111a8e8e56b8d30bba18a714f4769cb45d9a71d87ba42653e11ee95a846a849abd48ea32e913d4a8e94653a19c819168746c457e335ee27c2ecb574972e52cdaf2f)
(br 89
(k 7 11 0x81afcd71d214ed33f63a34cfd848a97a87acd51112d474d1a1ba4d31a269cbdae444539729289768bf59b0f1ea6b842bf5720ce930b238cd4459f74712f8c8a725e8f9ae7186c4497a4a19d421c4675cbf59af7)
(br 75
(k 7 10 0x3f486ba52abb0a9929fa4db344fae412a9f7eb448f892aa451d1e88c359af70952e5fa2128eba4fd6886891f352a51110968bf59b0f09f254d1928b912d68b362208d57d1c394d1a3cfc424b54a92d68c7c394d1a1c3dd2d7)
(k 7 12 0xbf19af70cd7bb5c5799a21a68c3cfb3ddaf2f23a848a71374fa8443d5ed166bf47a9766b823a7aa2d0943aec699095db5e3e2127acd484c448ea127a8f566d1c3f5168e88b7a87ea7e12bf23a849ea66a9c869cad78787a9aebf2122a5eacb2062a64a153257ab35ee1facd19aa7113a38fd5cafc4342a5372566bdc7b91f698cd11950df6a322687ba5020da6693b2528c2ee26e99ab5e7e7b))))
(br 79
(br 163
(br 131
(k 6 11 0x464508fa4a9722d5259da3a75aec86b2c0e96b9767d476320faa5548af2e5fad1054c967e466424cc5a86b9f64a266418df1175a6c2d4faa986831a147b2a4284830fa6f8cbf5a2cd)
(br 117
(k 6 8 0x1d2d3222fb0cd8185f9c49b1494289d10ab574b4e36d71463343d50a54afe361365fc3622f717e69a221355fcbd0d4c89b25ea90a772b4dd226b3d143908a79abd453c35970f)
(br 82
(k 7 13 0x4eae4106cd7bb440faf7688699527d0d731cc6a10d72a46bb4cfa66b4636850d1668a10fb46cdf192a58e8f0165af2569972424d707d69bdda2a309da9c2c94f250d325cf69509547a858e31ca35cbf45d869c0c69c6dae212bb87ba47aa063f469b1e3e4742166a54bd61ecb)
(br 89
(k 6 11 0x879ef091f65dbd4d70d17bb34097929d3095f97240cf717f1b6b9c41eb1b5f9ae2228dafc478f6cd7bc645d84951ef766a6c3a4958484a9d31b345aed3)
(br 75
(k 6 10 0x3443dcfb6b9c4669a25ca8c0e2953461207b38a55ae2757266c441a7090716b9ec3189569aee3e8788fc25f6e9071284d10c73d9f647d7695848fb1ec458537d8f69d5c91f23ed12e59afd)
(br 61
(br 166
(k 7 11 0x4742a636f501f552bf7aa063d5f6c70fd24aa98d9a63d5095d83f52b092128dbd44ee12494857aa0c25612d363c7c668d33f63a3a61212da4aa2a910a2159b357ac3c3d52a464fd478cd3d5066983ed2a464fb090a98dbd57ef71f63ed8e2332b7b89b1bc63bec38afe3620ccd818fb1d3030fa3ed2a68c6da6d7)
(k 7 11 0x3f49b0e217e7d3ee4a26dd22fdfb0909d7eae47bb345d98e2fc428e254b1e36152bf23ebb05d99a8f3ee3254b1e4a40c1f552bb09d1255f9f552c774bd417f257b88dc658e3ec5a9c5464bc8f9f725206e907d3887d4ec6da6d7))
(k 6 9 0x1093341193e92c9369b5c254a15d93623692b5da6990a18498e12b53a859afd17626e3a8488db4daee9)))))))
(br 157
(br 131
(k 7 10 0xd112ab921a68b344359a9b18e688955c99afd232335363355220d3f19ad123ae57e875c6466a6c66aa43367e7291d335a2fdbea043f58e2a4fd68a4c669762eca99f85c919508974abf4a9638b93a5ca19a3eaa5a2a512d335a212e7126c65a741a28354837906f74db361a345cb11)
(br 123
(k 7 13 0x435253f4549a67e82764ad33f4de3f4549a67ed352623616a6d2764ad73d41bc2c9ae8392b366a334d11bcd32fe227b1fa88a5c3895269bac7a94246da218f25222d13d87e942c7152d1478d33d434cfad12e546a5)
(br 143
(k 6 11 0xb369b5c7ea5c749253f54d35cf634d663f52e8126e0f73f638fd4b9213a41a6853364a68c6daf3518e6b966344b91fa954bc446894621d9634c69c6dae464a934c3ed424a8d33ebf58ea5)
(k 7 12 0x54c6d0334c4647da1d02254439f443a7622eb207371357a8b933424d35668bf54bd44d5d26d9f84f4de4f542fd34d4a34c970d33e94247a96061193d9029a94b3f7db1c34ceb978c727ed392a220f24e8274cd51c667e69c941eda60e29d34e32e90aa3c9ca1bc79669a711818379493454a2166a630f65985aafdd67126c1ec819f86f4456608540a6ab5758d113ae952b4e36d7))))
(br 151
(br 82
(k 7 11 0x1967d15d519967eae47a9ae8fa1e32d3611e42bdceb1aefb8c8c7335faa119a2bc26deed768ad432dea6b9d63d46bc6c4988ea3cc6f71aeeb8c8669ec75b2d3612a50b1c53d8eb9335fa6f11f3e8639ef25344e98e9d61f72525442b448dba5aed3)
(br 117
(k 6 11 0x2430734c7b8f790c645a97e1727ab3536548cb2fe3232c65c645f9aee969a04659a6931194385f996f5879ee16a2e5f71b6bcd46681ca874eafdd22fd2a27437b357311)
(br 131
(k 6 9 0x5c99afd10d66a6c7e8659bcb58e87bbec9b6b9252a468bf59a8117232e3a3edae9304dc34d16681ef0d4db34df11)
(k 7 12 0x96bf31c29d42cd0d37db5c2fcd32e49b8e8f72c70f66845afc6695246e6ac77a851bec346367db4dae10f46c8cb1d7ef50f77d8fb69b5c7a99a3dcd36b9bc31dea1fa69b1cf78e87ec3d9a6ba4c4a93a46cfb0fb4ab4dae10abf7a87b9bd0f66cd69a7b06f24e3a7a8494d17ec3c444fa0f6fd0f69b68942f766869c6c69bddaeb3))))
(br 131
(k 7 10 0x334d729e578d166bf466a6c909338cbac32e3a26dae24afd668cd4a53375890b3433642eb0e24d8d17ec76fa81242275721f721495ae7589b3f63a931fa3f63e19afd92874a4afd8e8d1474d726668b34eb8ca942757250dae7584cceb4dc34b91d7193459b11)
(br 143
(k 7 13 0xd30f64bba4cb15e5c8b93459afd0d774884ba4fd26c34c9b849eb4d35cf62126bba45c99afd4b866bf5668109d18ef535cf613ab925ad73352e3d4cd35cfd59cd4a2a126b90912ab935ccd4b8cd35d67110d12e62231ca125451ae5fa15e4daecd307b69b5dd214269b1d96a5)
(k 7 11 0x1d27ec2488cdc9b93788b5c0a165a958e26c8ca9417ee98c87b26c931f63d8bf334db351a6a592cfdaf0312b0af95c65fa1a6eb0bf75c64345f73788bdc19b352cca57a84d9523ada6810d38e9d6931a6a5748639ec92b342ee5a1724aacca59582ed2e9592c249b8a592c75fa0f6fd1a2cd0154674abf572688d374c244add25cbae230f))))))
(br 73
(br 151
(br 107
(k 6 10 0x34cc73dc34d8e95c3c3dc66bed463dcfb698c734cdb3f1ca10af76889d8d3959253dbdd8ea51d27bacc729f62bda21f4d14658e3447886fad871a5b1da707166eb)
(br 99
(k 7 12 0x14238b340bf16e727d7ec4c3dd1b7a99a9d83f61eb912a3e90329f1b43d1af511e1fb0f3eb369a7b1fa14f4e90afd5c9192a5ea43c47bdc33a1efd66acc4ed137e8a7164d14641657253996d30598c8b91664afd8e92244dca0fd92c744951e58d96f524a429257e9971387a9454889b950f14b539d31d468749722e6e268c7422e270f13989b95fa2e47497256ccb3ec75a707)
(k 7 11 0x1f66891d19e4a8f66907698878a52cd34869a30712b47bad96f719a3367e344e55288eb3566334295a6435371d14b138787bb447290d296d13963ad383a9c4a9721cb0768868a959aaf1a687869c3445ae4f5085538a745c4c4cabe7e3d566bf)))
(br 163
(br 131
(k 5 7 0xe504aae642242b972b4c29dd686b2c3f57289a3a6b91b3f55ed1)
(br 135
(k 7 11 0x8ea2692b1c4a9662e622284bf0ceb97ea2c529669b206549666987ec74adc24f544d7e53c34dd22121f59b257ed6d8e7b17e3d47ed3d8e15e3f57e63c4e7e0f54951ec7528a92fc53b35671b1a6eb19a4b5ea4347e9a6c78e88ea26234a97ab1d4a435d6cb)
(k 7 10 0x1f672fd9f852bf4e9818fd3a45fd6cb307d6687b7acfe36c7146699d631d3f19aeb898cd214689ec1ed8ee914a8f81b5c11f118188ca3c8c8d790d3434daf3f14a75b2c5ca122fcaf8cbf65623cbf1a24954f23d8e3455ea517eb33ae36f7)))
(k 7 13 0x12e5983791efd19a8e9ca7ac6e7ec71a633511758d39fa260d188d3c2958e8f1662652ebf81b5c445a27a89535d039292e4751b25681c9438883688d15c8991c57e970638c735d2a4acd7689be9e2557e7ba68698bf818d36bc967e46ccb75bdc12e8eb94d72bda22368ed7cf1122a94648e9391a31d9f91d72bf58f07)))
(br 151
(br 61
(br 95
(k 7 12 0x12a72ae4f535c43c8db1dea6ba043950e1fa953957246c8da1e8b31dea34cc76bd1c7da1ea790f7a834df69517663a65af3517205396e1ea91e246c2fc3d528b236c77a87ed1ca71520faa945bd6262edaf3f087a148d98e87aa5ea6bacc1f68735c2d5af2b4a9ca072bed2a3ea1d52eb)
(br 99
(br 105
(k 5 7 0x1961a2a559c741d26f8391f51852c747ed3c3eced66b904f3e846cde95274264d1adbdd66d7)
(k 7 12 0x6bc445c99a6bcd44591e8387d345eea51193f68e8894f334f51ee8db5e6a0d1469fb2d11a7d2a54a5b11a494b911ed166892bf63a29c53aa42351653cd5eb0f172669ae3d45c90f6bcd48e853c3cf76b8f521eb91eacd2ecd79683a5ea38dacfb5f4687ac6c539ea29d9a6bbde3225429e322ee4acd29e8793943ce583ae5fa6f))
(k 7 11 0x879d6cd15246aec43cfb23d9a6984663a334a53acde08b2a69af53ae1e8f65bdc0de52c74d10a5958b34363acd7b8cd10e8d1a2fd26c1cc8b2a69a2a59af519640cd12a59b1387a9c59843c51bee7e9b0a77bacd9a05b6693621566f712b10a4859b3f7da8da24648d5d827a7e68a6cbb0de4c9a27bacda6d7)))
(br 82
(k 6 12 0x29caf1a2334d10f7a18fa43cf768b4d665d8b93447ea84549a67d63a14599a225a549ac68a4a5b63a3c3d42a64a35da67d6380fad769b1d72394215aef768a8c494f57b8f76888ea346334d8ecb)
(br 117
(k 6 9 0x329ea50acc3ec7d9328d4aaeccb08d508cb7a85dbecd34a89aa54f53a55221469a55661167dba5ca4f4f53a606bf)
(k 7 10 0x45b4ccb0d34aaec2e4a145b348e9ae34d7643c6588b4dbdc57a6626deefb66c343eda61a6952e576e503ab355e519961e48d12ad35db444a8fa0de245a6850de957e8810a741da6e58e869c6cf76b8c710a43d52bf7a8d743c31ca73790f50bf419c43da28f4d845a1542f720e7bbed9ab3))))
(br 131
(k 6 9 0xbb232cd08d57818d254aabd7626c7dacc388af41aa59b0d0995db9457976728bb96847aec5d9caaf7e857a0ce535deed1)
(br 143
(k 7 10 0x35c2550939576bf26a7d87ed74bb28ea9418a95fb1c6b92a434e5344c78885db443db1dfa971ca3dda24941ed2b1132c3e8729ed2afd1463ec973d9961f5fb4d63a948d8955d8bb28c86c6dae4451b1198e89572bf58eb3)
(k 7 9 0x7d51996a51f653e36b30a9152e531c72ace361d2bb236e581afc31e26444e914f529d68f22275966bf818599d6bf0c7528d359d3e36d710d66883394d7688255d70d3459614a8f818419f68f1464dd963d51e35c8f92a958ef7))))))))))
(br 107
(br 126
(br 104
(br 98
(k 6 10 0x8a9a444d1f9f92f282698a97447d464ba7c19a8e9762a4fcf6a110f0bf1f4ba647da1e1164b9473f4bd2d8992d113a09a51d426562d625ca3b7aa31d4249fd663e89)
(k 7 10 0x1331308997a1e2263e8d25e4be262251516d44cbe1e2b284a2a5d1594269a898fa5412e9987acc4553e448ce20cf1204f628c5191f5d9ecba1e24fd1f69a1e5d9ec898d34fc7b19e3e87a5d1ab925e09957cfe2685848c544693e972ce3e4bd2b494598c48a891599761ecd))
(br 114
(k 5 8 0x87a26a110908997a9626bb0f743d0a43c95c24fb4890f13f89a1ea721f093ed02b9)
(br 89
(k 6 8 0x1726692e295a71f0b9265098f840a22850a4ae54e2464acd97bdc4589d215326691d1e32510a33c257228450b3440a12b985853a4ab917292b365f0f)
(k 7 10 0x8925d152120ba913da2aa1294879098f92f0f70f47d4abb10243de2888810ba87bc64a445f61748927e7b84ae422440a227b2a9151ee7b282893487b5c8af10b9c9ee8f1331f0f66f5288928288a5e12c5050beca30a195bdd7e1117da8ccd1093ed2e8d5c8f115ea11434595e2e52e814458a9f))))
(br 116
(br 93
(k 5 8 0x13f4bc1a29596a7f1f11d7296a52c6496a1a14b2f7282247b15e6996a5444ad5a2d3)
(br 92
(k 7 11 0x8f9d61113c51642bae2e2548523e971d6af2ecd47592e2d4e557a3b0b03d9464288b28c858ea054a116a5598a095e1471778cb52a4b44b922244ae579751d72b4c0f6f14587b5a8a1a16973ad3e1359fa2c3c66aeb16a3c90a44427a062a22d2d1173f78b4e2e8d)
(k 7 13 0x10f10f6981765e85c3d16a5117394b3a084f92b170bab31d63acde91c34e20831727e4f883238089504d96a244b9d44591e43caf34d2a5d13d34912a508926a22f3544cfc45e7ea55183da472d425a62131f48d2e12f232961e8d68ad41d5ca08972c3c45d1715212eb468103172328b9f88b87a2421442cfc4bd170b87acc396869190d85bad3abf)))
(br 136
(k 7 12 0x8d2cc80a32699194051b1708ba3602e5043d1a955db449688528cba3ac7bc6478902599a2d352878cac3c51610f789ed763c5a64bd0f215d71721ed146ae44c8f78c90f8087bacc9b2661a265a23c4af3447590b35464232eb8b9a28d5cb34868a59291f43d160da46c3c4590f4692a2251ebb14aa38b92f2bc97932bb7d87b1b4971253ee9b2127697c35eec5)
(br 81
(br 151
(br 82
(k 5 8 0xc51765c9a63ac23dd64abc58b171765cb944691769889bc58ad1)
(k 7 12 0x3dc3dd8a6997668974699ee811217d878b15ef351ee1731934cc52e8f7408692e4a2becf79acfc4e96a5c8b9274b58c8bb16ad146896ae5a64848bbc496bdd8a89172629355a881688e51a662b4626234d33162f1504e9765c9436698afb908a13ecbb202b51a6b9728d311abb19a3363217da6b92929c8f14989d2347523e6a0be931513c4d3354ab162eeb))
(k 7 11 0x52b1427d8a992d48c93f27d8aa3bec22ce5a3834d6ae59fc4c172eb9a84e99a52cfc4797227d9aeb8c8b969915294f111eeb62c5c5c99a2e52e173177585c99a9f0cd2e5d717346321d69534447d174aae5a612a9712aeb2947b92e12a8e89e47c5dd67112e45dd612b1752bc452b458b25))
(br 76
(br 151
(k 7 12 0x3ecf19aafcc512a5f98a5983d66a46afcc545c3c5f8f53459aaf12119d8af711a4e890bd4a16689fd05511173901de16cd45c858aeb0891d6953d56a3dc90bad8ad327e4368a759351ed23224eb4684792aeb628449234ab45a6bb)
(k 7 11 0x1010da2ce427106136a5410f3ade34338890bae16bf12a22e9569aec22e41a2c822fe164d83392e57a048b83dc5e8685a2ce2cd0d37897626d0b2ed9ad11764b86722d2329426a86a43594f94a977b887a7e812475121e47c5c45a1a4e89d27e8b99c7714f50e168b66c85d6c5))
(k 7 10 0x4b92b0d2409b4977b90b08185c84309e25d99b1775b14389a21c49f1a634ce2951179fb44ba3dd0f0a1b34e245cf762cfc62a169710b8683da168e87166b162eeb40ad422c4a984334f18ba058a18a5ac3da2a5))))))
(br 123
(br 101
(br 82
(k 6 11 0x9da5c96abc57a025a89d95f4113b3d51f0195aa44b83d51e8d11d4791d43c64d311d4bb15020c540676405ea8f54c5c6292b29f1747a5e8f88f94f8ba063b030a93f57245e022bc97c7632e5)
(k 7 10 0x23d534f12a2fd533b21c54a069b20640440bd5522a58acd2127a8bf5c89b42445d8af522e5048d1fd5272ae4959524052b72abe9a8927643840d031d424a3ad53631440c348b88f47e764daa59a4ac87a3ea940c8788143d8a4763f1722ee55c862cac99a76a9840b16570d2023aaa42a4fd95b955e97))
(br 98
(br 126
(k 5 6 0xa0b342059a24a818eacc848a99d9094ed7258c2053f3b668426467123a47a055f2b)
(br 136
(k 6 8 0x4e62e23e06a514ab90b325d3e21e4fa5e42172978ba0709087c954a45ca925d3221a714948316392a7cf6cd)
(br 81
(k 6 9 0x1e34d21c2129f4384f9757213e613c55e891729708ea2ca997892c741dca93f8554745492a6947ce62eeb1174a952494b28e89cc5c54c95e2a5)
(k 7 13 0x9b2bca0a3aeb3345799a45d2f151484cd97a830f475d65d0f1868eb4a8eb549a48e834c5d2f0d30f22f1d758b33ac6d166758dab566a041532b45e822a4cd78887bac41b351d40a944754a0ff3909da0c3c40c75d627c45952710833d917a093e81669213d41fe2e54a9420523268e20ef172a54acd23a4764a484a93fbae5e99))))
(br 102
(k 7 13 0xf528446535388d2203170e335408812a251e32b3488714044886d80901389743aea22ccca544e2815489102c66d8c96566959192a62f01528833c49127c9b2a40f6f19a8eb40d0da8952714cc94245660a925e9138ace322a48c952b380972152eb0e21c55211942c5d1f4bd22b386c448c8a9508a95c833a5e47a4429cfb495227108133a844391d27d2f40ae566fd)
(k 7 12 0x2cc9b2948ca1a80bac474692024fa3a994d94a23dd72511f4688ed544bc7d4601fd031d42881254ce29e5eb37eae42bcb9449d62a40daf506d28f0d349233dbad52951225785066aa975a764a2e44653a11a4e89186ccd2354bae22424b91522a4e591abdfabf))))
(br 95
(br 117
(br 151
(k 7 13 0x31421f57314cd2eaa41cb1351ca18cd2345d5092162cdd1640c66aa454b164a485f6a31352a52a12a8712145ae51a40450d16b9668404ca466ae854ec440eb1926ab92a5ca2a58a23ae51f645aa51a1459faa454b9488c0d3ae90a9628c56684699aa11d2a1a17032cc598f566cd445890cd48181966c533880aa4f53147a8d28d2424066aa290313f35485ea9d18b1d1217a94240d2162b34ee99)
(k 7 11 0x1744394e814d50b48d4718a21a62c8cee53854c34c529c5998a6713a1a5526690a77a3a6413a66c96871118a85853cb442c96862748d3150d13aa93968e09d545530d39646e9152336060ee9d599572126693a772428199d8a24b0b18a858c592c0d462169d08d91aa42658a205194e8814d51b0309d8c850a34a987854a748d91b95d337))
(br 87
(k 7 10 0x11d80a64849ca66952fd1f61fb5d1fabb2a63e4261e2a5371325184cbc5fa395d2779fa24388fb548b9285ca254cd0e21dd2a485ea3d602a94c9574cd97230cd4c8a3444cb1327da26fd4a87dbf4749fac50912e5fa4edd28d1f680b35521f6a332c7dba5cb15)
(br 102
(k 7 12 0xa91165d9f686942990992a4e262845a6f632071350bf43d50128c629ea80aee2e2e4a127c264cea987822e2e549332509ca4b018ba8c54bf67e7b1fa1ec993f66608d3f53e2655267878fd1ea995dc8c3162226aa1132489351634591a4c9b5430311f2833745aa5fa222a980c5487881a1f1751d224050318b0f88892a4445a85fab3)
(br 92
(k 7 11 0x3ec7dcbd4321e81b2c9a887cb552e9084c5e9a11743e9a449748cc75ca1133f2a4e57ea142ecf68c9522a59627e5d25b0b13f2eaa5461098f9f6891465d9ec7d9e2697ea543f87e9d265884c44cf1581884bf5762667b1111c4be444f6fd05497e2e22b17878454a92f8f7179f94f81ba5168d)
(br 122
(k 6 8 0x5dc7c2a48b999771709922c969171754c3c9a98a3a552117392144e916a9878e95dc8c54a3e3a62e1d31781842d3a275521168162ba42a49617cee2a42f91e8b8ba661eb3)
(k 7 11 0xe57ec3c7e98abb13b031ca455033f51640c7b2cd0a43c1fd97034e88b2ed8b1d072ba4fd50915628fe394e92161e39474a760611e895dc2408bc5516e9206fd46887ba4fd728e93f4465d27eccc749fb0f28c7ec0d3a2549d2729293340e2246aa488b941b41bcda45c560627f1f54891a85cafd8988ba0648dca8d11afd08ba1645d66e981a761291))))))
(br 135
(br 101
(br 87
(k 7 9 0x729a24fc54a50c60de894fd1cb388d95884d5d3e3462a671528ea12424449ac8e9eb0d212c591880ccc992d466b462a1844c880a666aa91d2e53454a7708d4a88d5491d7288e90dbbaaf230d166921435ea3463b473b88d15d55e12265523a5cb0b958fd1328d19aa9266c524a3d446ba53284c2c345fa5491a62c8d3e97)
(br 75
(k 7 11 0xe25491b4f44c408fe4695224227e5b4748c3889ed3d03176297ca3a464750962a6c8088d688a923b032128ec5d8aa51ea2a6021de1a1dc8d6888ba04a911740a7d8acd1a226ca9102c51a28db189f45c4451ad13c862c845aaa446a7c102c5a7c5ca39fa5291ad19687ec2cd112a9f09f34686858792958b178492d15253616a19751d1362055247616e93f5cab9)
(k 6 8 0x7745d120eed391bd4cd04dc8cce19d5210944b1475234feb91a62359a1a2d3528a514b470f54761a3a4d368c8d36a7)))
(br 126
(br 102
(k 6 10 0x122b306d2a55e29d66a1125424929ed3e07919d2f25424a759ae4548a92844ba653ec516648c17267b1c545083a99d22b34f82ea849928227c4c9525da4c543390f23579250ee2fa7c84c8d2ed1)
(k 7 9 0x688a5254a912e57b4626053a9656950970f7234ab4612bb2064548948da2504a0a952e40c4388a92e8957b463a07157a5cb31424492ed184b147892529d02599ca688729a2a7081629ca235a2978981ec0cf5591a35a2970ce2ec972e98a1a29746a7e12b9))
(br 116
(br 98
(k 7 15 0x1fc46a2c67274172818b9a31d1664b6470928e40881598f191bd4425125354a3aca55488ea248ea95a2af040a833f19c8b2bc2bcee5cbd45064aeb28e8b8ae102f54253f3d2e84452b093d422e9f5ca065a27a4c88bd0502f5216a54e84452a40abc2d57303096a05ea43881529112057317091a1ca584b451a10e4d9415ca04173390ce50ca647d0503170ea4c91a2934352b463a97)
(k 7 10 0xce083013ba2eeb1ca3ad153babc34a127a94a129469c5d6a714a2468d2944694a9712e52abc4bc256ad10ce2548d3b90e8b88a9d68d102a508152c0c5291d42acc5290a214bae553ae415e951eab5295a63d43acba52abd52bb))
(br 136
(k 6 9 0x8d3150908baa52a25453a14242a7a1a3572eb1662cc59bad7211e57aa4a72c658d5317808a52349695ea96891753d8acd)
(k 7 10 0xeb3d552bb1d6216a5688eb1a2a569ad4176869a8710e234471a1a056a2cc57b454a2d44b94aaf54b346694a21b570ae296169714b1775b14485ea23cb375875a555e689093d51312aaf14e254a78691eeb5d8848813463a52a5d8a26a54a3c71344484ee6893ec566817d8af53345d99aeb0f547a1a3ad763d4a13459aaf17666a9e5e99)))))
(br 139
(br 79
(k 7 13 0xc5244095235a6c574c2414625d97330cb102e9a6c0d8a5dbd42e98a05d4549740ad41e34d4253f2ea22c55184682fa2c19c9694e9e9740cfdd212a62a8c46a5d96b90c55d8c5818a728492b44c54c848902b931546314a340d96172c509d2a45c91e8d99c0622cd0950cea7748b3284b9668952e49e88f8ccbc4a8954c8a947c945cc4576eb)
(k 7 12 0x34ceb0a53add2295a6b52668191d75932888819e46911975a06911d6a511975c4566cd08d6690a698e52d41e45d2163aa50974553f8ea35d2b90fe17250a1a36902729fd0a34c3d4a1528d1669fd323ac4cb34669d7192228d47aec809ca11952b9606295a6cb))
(br 126
(br 104
(k 7 14 0x9f22a4251d9199c1454ba2b773484bcad0b12f533aa3a28b1513334a5d3ecb2cc4f89da7c7b06f4468a84a3a89a689f17488cbd134ee2a069a289f84a3a671ee46bb23434a2625c89ac8bb13e44a5e121764baa22ec97aca263ac511d2e9964f92215c6721e461764fc444c903498a96613246c8ccb27d2ecd)
(k 6 12 0x2466709721d4a26646bb09784b1425e12cb3344a8a165884a55721431d1124bc258a314b9668cb11ab91255cb366a9f246254a12e4894694a22cfb629964459aa940cb3))
(br 116
(k 7 13 0x4ba0654ae4085d15094bcad2a8195240d154253ecb0a52052e11133a768d4bd1d8a852cad5208196a129708195c543c471224a92e95722a6740cfd3ec5084d34ba96a3a05d44b153e8186294a5d54a1abb13e25e56a3a3a2125d4351d5d91a52852cac84a7cbb5a844aec84a7c455022e88952c758ad1)
(k 7 12 0xc5176f5a6a24314cdaba6f152949704a9a26725d76284f522a91b459a62a646288f669a27a891d5c48d763463a9724623d2d19ca99fd1de3250a5235a214a91b44b366866a76a3d36422e4c5346123144a99ad18a8c5335e31104c96b0d2a431b4503a388a99c548b0a9a2cad5094a8cd235a2979584694ad18e8a59a699c8d151724a86f4258a68a5d3ecb))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [] [106, 94, 100, 97, 115, 91] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5
        · exact e6) h3 h15
