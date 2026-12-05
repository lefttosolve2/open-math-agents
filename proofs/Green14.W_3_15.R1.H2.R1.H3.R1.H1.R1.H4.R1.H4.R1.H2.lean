import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1.H4.R1.H2`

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

def rootR112 : Nat := 0x11000800000000000000000000000
def rootB112 : Nat := 0x200000000000000000000000082e820000000000000000000000000

lemma r_bits112 : ∀ x : Fin 218, Bit rootR112 x.val → x.val = 108 ∨ x.val = 112 ∨ x.val ∈ ([95] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits112 : ∀ x : Fin 218, Bit rootB112 x.val → (108 < x.val ∧ x.val < 112) ∨ x.val = 217 ∨ x.val ∈ ([101, 113, 107, 119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed112 : ClosedState 218 (rootR112, rootB112) :=
(br 125
(br 106
(br 89
(br 147
(br 74
(br 63
(k 7 10 0x414cd11b61867554de58c341646d8299a7e87b21ccf3927a0f27b869fa19c37a126124a6d5743790e45d233d9659b01039c8d173d871498329c47c9650ead06f3d80b3073ed7d47498aa8bb2f43986e5)
(k 7 12 0x13e27cda22e7b28e9f3cb4c4f88f9ec4f4fd8f93d4368e9f609cc405028b84266b3345c25884ab4e51d6d74717a69c2d0e1e486a6b0920e479d4e56189a86184d1c39509b5a0f1f4fa5c1a74748cde3d8754cdce2124d48186ccd3e18c434cd409bc738f20b25d2046f339ee16a3))
(br 128
(k 7 10 0x8f232672469acbd2e25e8c98a9740af427c7393e5940ad4478d227a8ca4ce227a9ad4486da41febe998db4106db08e59ea8b1944ab48f9a62d4e621c933f85a8932ecf42e8971fceb0da48732049321c439269799a849a8971f29aad55a7e86d55c369513caee1a99)
(br 146
(br 86
(k 7 11 0x10b0ff1722e7383fa3cf65585dc5d41438478f94caec7f37dac4ed0b86824a25f35908f264de1f47311e4b4f95604b4caec971fc2f62e7343d1c4cd422ed5d1ccc54cc6d44843aecf54ccd4838f939d0b5d93b42c8dd1cfe93)
(br 80
(k 5 8 0xfaf94d4814ac33a7e698f928f499684b8ff47869d41f52e1356a9f09a1bc933e87f4be1ae5)
(k 7 11 0x11928c1029f388e70e561a5c2124ba387b4ad029f176933ead41767d4f8369491b4fabb498751c52eb10ea28d3e28c9327d7627c478ce4f91941dca975e87d1b50d276e560a241574742e563e50d3a8699464d09ac7ce26d1464b9f460c353e45c2043da484d7ccb4a694d7a9b442e56a4a2e7d0a65565e1bc9360c357699)))
(br 137
(k 6 9 0x19a434869b4eaad07ca469a9ed12a311b5691b5da4c28e1a1fc99a92759c87f0fe8724d5a24c439267f72a847a8f9608fd434ea5689790d85a1c8da4d7699)
(br 164
(k 7 9 0x27c9312e27a7d5aa0423286aed264bac427ce54b833a5ca321abb629094647293f0d60a24968bb848a32edfa4b4fd1b43a8da3eaedea13e970fa3aa8c4bccabb86a642ae8d93e1a1f4b54f8fd95919216fd9c83ec64fd1264ed233fc35caa1)
(k 7 11 0x41509212ad1350bb1fe6aad84d5446d0b7e9072ec499427f7ccc41ca972325e9629f3e98a3d484aed324e469a7c8cb9542133051f255612ad132c50bb4cbd4414a3c5e7aa1268bb12d84ab403f9ee6aad84d548ba0b3d07cab6163e62f3112f6997a2b62e28449a46ad72c64e35b))))))
(br 93
(br 76
(br 139
(k 6 9 0xd3ab9bc9a3884965a971fa96a3ec64b157478a34bc969a75737c4c4be964be7e1be3646c89a4a38cb49c9491c65b89ab86525a711f5a687)
(k 7 13 0x89a168703e99e4a19e262665c6369699e1b472166793e27d2e42d4915746e8ef92027ecd50f1f18a568fa13e7d868628fb0524a3e95b0903e8cb4999a3696c3480825b3e1b573389197d4f4b9091bc81065969093e8da7ed244965a56be484a3689cd44fccaabc350f2f11f80a0a4943ed261225b2b48c4b53643cbe1ae7))
(k 7 13 0x11739c9304dc94da9f0504ba8728c978fa36a7c36a6e4a3888724e26c513e27e3227a9f24e0227c4b65e8b92f194050213e4b82053f2f2fa268bc6499825a7c933689fa49ca25e73a3f332ef3f46c15e7e95c2503253ead48c9ea1254b926658691922ea49faf514739d364bd2f0d3a887212e708fa3a7c99a4cfab1096c5c975881c65b174bc979174bce61174beaf2d4fcda8f4391346c8739d26ad))
(br 105
(br 139
(k 7 10 0x254a312a9f0f28712a7f04cc05fa1129f1164cab65a6128e3f52a4f9cc5684665a81509011f4ad4c8569fc398fefd4ace44a8bd1f4954f83fcb43fc955af10fd9c83687196d1d1f4f82c64af156a0297)
(k 7 11 0x734ec4e4cf472769711e4bc2c43c1c2ba0e4e4ad4b89c99c7321a4484b3e919435022b622974f8bd12e50cb488a4a96d742d4c23981d65b194452e9f1624c91b4647c9fb135087ec4d194ace45892a28e4b50b950f2f07ea1a754a93e0db07202794c8439163fd2c45ce495a160ba87a3a0ef150846525a39f499089d1e72a15a88f11e4a9fd5acf))
(br 141
(br 131
(k 6 9 0x94d1c78a4d163c4fe8728e91a6c51de266b0c7299e15a72c8cc35093e15acf45c4f90e21ed747256c30cf1ed5a72c8d2a73)
(br 139
(k 5 8 0x28e872549f15a2a687a399e8b09fd1d2a4c8f64fa8c0e6a18089c9e250a1d5a7f)
(br 163
(k 7 11 0x619cc28556619267f0cd1568b509324993e770ad66866cbd421274b0ea56b342c8ea56cfd163fa1c8998627cab30c1f5425e92344d5b813994109fb595661db6721129b10e40a8455a559a27c4aaae3e08766a849c9e29908b9c9e23988766a559e67)
(k 6 9 0xce3faac264ee3fb0c618cd0ad4059a8b1cc7f43cbc1fd5a12a736182559b010fe39ab59e087459466115a30c87809cc19d9e568c30e68780b365f57))))
(br 81
(k 7 10 0x44e723360295a041e68e1e52e40502bd02f4cf330cd4da273fa387333539ab9bc9d897a58254bd3c9023ea5e669f0bd266024e49ccfc85a721be8f2d3a83a9132d5693f4fc5c2b6ba112ad96a72444404af170ad9687b72c4c96c2e962174f28e85cec1f6729b9f89920430a242b5122f4ad3952a6924a22739a49190df13729f41e49f103493952a449ce66e7)
(br 75
(br 153
(k 6 12 0x9f126438932168756839d4d3b4fc1c409015e82057b013189509fa5b1929294c368e889d486a22ad0cd434bd40844af4ba88c050e435350fa1f61a8115a2247d5ec453f2f)
(br 159
(k 7 12 0x21c30d1e24aa4aaa8714986a32c39791949485a2f4912345d2afd9c9d41c4811f49d99e3e12725112388c34a81852a4b3ec7e0e21261d1e5e9f13b3193e49847e2f6325496135889c4838388fe5341e2e97c950ead0c38688730e3210e49c960e0969aa7c5a92ac38f89391b9423cae224815e93e4393548e2e17a630969f0ba40a22bba1e5f01)
(k 7 11 0x13f2525a20e9f406922b43e95b097c841ce6439874772c7c38892be61643586526724255a43511111928e32d0794a8e21ccfb094f8868c39ac26022a6259f4176328fa1c5ab0dcb2f13e5688f4e49f11ead9289f3889ac05fb17)))
(br 69
(br 159
(k 7 10 0x2c4858cd8ca0ea110b7ea0e95266264ab1e266a56162649567889a169923289a844651167a5672670fd4a8953084abf6722559a7509db9c9e264c2254a166c0412ccd55827858c95e2938382730b789be2e096614e5ce2228b942cd2329287f8bbc50ead)
(k 7 11 0x4a99c3993967861155309427355844d1944672264c26723289a1a2b6235743cbc4d51157cce0df6f0e626a953099e5e13d284e62b6731912a56c46aee70cda489b26443a561a24d0b9586f24c8756892b9c378f72324dcb07))
(k 0 0 0x0))))))))
(br 114
(br 67
(br 75
(k 6 10 0x83c5d4720e51e1e2ed07177170b92b5771f43cc75320e9324e24a86ac48ca1aa19787fac4868fa7ea862ed309f5c8b91c48ca1e8b9f56ac3)
(br 93
(k 6 8 0x2e486ac45c9625689f21ab10c669ae4ad9f9b45583f4bd4e4f86324ca7212318daff56a2422e8dd4c8da4c44c4d5af9)
(br 105
(k 7 10 0x1f47c9fe7108cc253593a2446dfe22442c1d4eb903ebe440c1d4e2627124a989f53eb521a3d90f436624f53107fab29597c352583ac424ef9a38fd13d86a6a226f9a392c86a065e41d351f2818b84b6969c93d93be493c35fea1)
(k 7 11 0x2148984d46d42aae662d586671fe3d856a248bbe5071b8ce0da7ca0e931725ab0e4e0b536a0e93879cc12ab12850a4fd179c8c320e93878a3c4c7c8da83a4cc3939fca39f220e8b93d405317fd6d47398abb9cf941d2626b1315324e966d41e1e1ce0c2a3c4d0d7fcc473a5e7fc1e668b))))
(br 56
(br 73
(k 7 12 0x9aa4a4ceab2756c245d8771fcbb93891a63017bc4c9997629d6b0974fa7e29d833b4152393c641ccee5154d1194c6ca4969a6d0e65d96349938286a62864731404a4c15ee26292ac448d3139a845dab5cf1b08525d293e68e4c5fe9d885236892767f9ecc1999252c43992ea9ab4db0f24693a1212ea107f5689750be66217a568ad50be64a21e43d3f4b89f93cec5089756c8e3307)
(br 97
(k 5 7 0x1f2912328529c3dd364f9050fb194bae43dd3627b194248ca34829f52eb5)
(br 105
(k 6 13 0x15a508812627ca0e6f5387b2052f1708ccfd6b8b93d465021162ec97311364b5274952f4fd3125a2439a5c15e2e8790f5ebe68e9f27a142f9968a12369f3e662ff)
(br 93
(k 6 8 0x212ff0977f9ce9b1137f92d8b91aa71f27f8ff4bab4b12121ce4f8d89712f96ae4c18c8631f2609ce2e425fe9f)
(k 7 11 0x14e0e6979a8de26b0f3dcc7171ee1ef35318a3c6d0f3dce643d4713587bdd0799a7c398f78994752c98a6a8505d5893e9a9027399b9c1cc999ee4f568839ece720e2027e93dcf3307b98a92f7508399ed2f232362630f46df211398c3c27e7b1b808aaa8aad84bfc46e0e47c39c6dee267070ae972621ee0a2d602f791894a622f66a5564685102919237b9cdce22683ccc42884a62e739c6dfe9b)))))
(br 166
(br 134
(k 7 11 0x28c87a4eab126a7061498ff51a541fca4c152ab10973c8408f5052b22ace743d27949e52a2ac558f67910799a370542ae452c7a296939e49a46d270f7312c899c8d4b23641e66730ff274692710237cbcff0de24e7f3d9572342a849781ce4eaba385d8e693cbcde1b493ced2622ca320e7325cbb49e46155459773349dfead)
(br 128
(k 7 10 0x17651e669f9ee11aad84c8c539355586d0dac392c3c3fd2e1fead5d850cd5470f64bbfda625c9f29d871f246619397f92324c4d92651976ff30eae1274b27a73214235421f28d56ce68e1461cd5a4dc8def1b)
(k 7 11 0x4c412756a4e4b070ff24d5b0f0b9918a129223449a866295262b98d895284948ab5566ab987bf446d230c21171b1472349c9b3d4a84fc9b230e74682aa34e642c6d3d5092d5cc14134ab3c882d252a0912254e4a52b554955b09)))
(br 45
(br 73
(k 7 11 0x2671346c5b63644d1e26a94a32855386d4bc3c60a264c50187a0af72668d899c4c86c6e62465136091946e7ee70bd1b4ad4f82253ee73fc86d7c47d1e622b450d25f32710d4f5318d9332673b8c886cee4e11b4fe8ef927e93a667bcee4b07)
(br 97
(k 6 9 0x22e878858d8858ca24464faa3112a70c64fd365193e13f271fb1f13f0f4bae42026505e9033f8c9f52eb5)
(br 79
(k 6 9 0x3dc9b2ec7b907459763dccc7ba664d83fd82895d98c305077b9767311b739479781e52a6f2062e46dfea309536895988a17c8a3c3c97a6b17214bb10a56d7a56c9d12d3)
(k 7 10 0x51a0429da63e4c1519bc41c974d90725d4225d4612e43d3360c3562112f914e5192f015ebfc0c14aac444a0ead459074fd3613f8cb0546e7286899a629c9aabef7102284899a95d462b43de2e9fa8dce25c4cd164ba84a326651a9dfe7b))))
(br 177
(br 34
(k 7 13 0xe63dd123dc730ff2756aac214fe45a842ec61a0e3d9fc3da0e73448c30e6ab488e73fc7b1ff0745a9c2b47fa24e65d8fd2f41cf314fd730d42a8c30c2b8c642c8dee494b983828cae318fe8517291a0e732edce9b24a5c8b94fcf62ecd328d123f4b94358215a7383a7c2864a8097210291a6a7b8b883873a3a6a40c9486ae53e48c86a6a9ec9ca4cb5fe494a7404b51195e94786ae58697)
(br 12
(br 75
(k 6 11 0x1270a12e4af3f2525191f6985c9432d23453c34c7170f64590d0f7018b84f52d53a249521aa121ab931bfc1b5729f16a2146d23286a0572c3)
(br 69
(k 6 8 0x4ed4725aff036d6cbb1b90f53c5c99891ce53326691aeeae0a1a492a6f8db9c27ce78da1e3fce75766707)
(k 7 11 0x93a4418d3646d0555a145390739c4f8839bc6391bdd3630453c3c538a74fc9c87a368092382bdd567313649d174f88520e7353b4c0858b8e6895382e4dae74d9174782629ac5cc6894faec13f1b2024f60b237b83dc651346c3d8df237390d2843dab4890f739a542543d93453964df5f0a14690d4087b428734495e2ea3)))
(br 75
(k 5 7 0x8b24a809733f0e64d5a71704b15c3e94e4a5ca7c8ca024f47d5a86d23286a0572c3)
(br 83
(k 6 10 0x5198c7f1bc730738788b1fc738bbe439d173fce628cde22f0d46502c110a1873f45d273f889b9cff2154621eff458ff45cf71130f49ce67b1a707)
(k 7 10 0x22c20e42c5d16a104165631c8dee12380bdc5caedce9b010339808b94f60b237b89198c4e6473f73a8c26a89a3691c044f647057b93f0e62ee6a89305ceab15a9e9474d63211669a844d50a5da26923dc3988b34cbb36c5d07928609cc8da8c44a4e1b4898baed729f)))))
(br 34
(br 188
(k 6 8 0x1433d03ccd572fd10a4882acf32514e4bc6512bd0f65193e5589b22c97589494c5730d0aaa6a9283d8e73b53c65121563dc04378f655c9522ad)
(br 75
(k 5 8 0x7b85c9ce2e7b176318e6519a69f21287bfc4496a24abd3f48787b9fc3572c3)
(k 7 11 0x4d9fcd3246879a641e668b11373844cfe2ea311b44d3627ca7698911f2811ce8b9ec7fa2e89518c13e5174b0f62ad2234d3e2ac40a9cb9122ad4598429cad4587d102b94d84cd830d14ead48873a6c87935415eeab1fea30f7608ab5697aa7449cc8caba26ab97e8b929c539427f14e83b4c3fe624c572a386a14226ab44855a254639d363053ebb)))
(k 7 13 0x22699a461234c53f4992e6558c341351a184812445394632a14975ec0444e0a9293d8c8ab28c3fe66a78683c92f251a64bc657a8909aa157a48d310ab3288ba9d0a3ccd5fa2b2792664fe47494c61ab9102415194684d6631b47c69c5c80c8dfaa107cd4c4993e7cd1c4ce0e22def232864c5a691c5ce626aa1a668b28c1ee2ed320e4fd3392a4c518f745c8e764250d0611a51a48c05fead)))))))
(br 124
(br 135
(br 154
(k 7 9 0x31448927226774c839b352aab12d3353221233b352aa707f1223fc9c730ba4aa5e1aa12d44f8ff4381fe73a98c6875d8cd2ec45d0c7308b53a4f135592729c45a5496909938ff8d9c4849168dc4d26ad)
(br 150
(k 6 9 0xf521a7a869bd434c9e3992f6d5097c7f859425262ac4ba8449ab6622ac3992ea10e616526ad7a9c47f926142c39893b51d4325ea195c49a661a0e661c7deaa7)
(k 7 9 0x29e29e568fce4699862b4468dac549ca4389121f54222c4fb4cc3a39fe544a89177712a8d89545d2c1b5165949cc434d1a0933ed75422547324d5af515a4a8bb4c81a52689ab489a651a24caea2c975084588727ce6254a161d1c5094789887143074a8731167b53a4e530d)))
(br 147
(br 79
(k 7 12 0x102388c6bb0a7488b531576730e24c4ad495015a90d609094b8b531576930951f4b53990d424848e29347d2ec321a21a92a557a5684495a3ec9495b185dd25250a39f4ad92c243e95a236924ac369a0bba4bfc4695a5dc5c4692b0d7aa8c2edea808970e2bb073408dea78b94d12a16b473ec961252495304bb29e1ad3)
(br 86
(k 7 10 0x12cda39a1c0ff234c98c11e6d5d831c8cfe1bc4892b2339aac85851e267f226bb9f82ee4b0b9688992b0d05ad868f25849478da4c155123c522558a13c526234915e853a2489a4af1318348b35f3c52aa3)
(br 93
(k 6 9 0x9ec0416465a4c345591ac1093518958933baaca746b1419a46a25462468d538cd0caa7408da991024c91ab5)
(br 81
(br 128
(k 5 8 0x95334bd13d436920ab0d4c98a0b22d8f4cd4ad8c3368a11a97d261a52d472f64b0b)
(k 7 10 0xa114262a344961630d0b899f45269a9e91366925526169518612b0d7f823cfa44c94536628694992a561642c46a9c27aa7b190da68a4d3616952ccac4fcd35098a132f59699a4b5054950d29292c2e564152d27e608ee9697b251864954985c368e7522e89a4a2169529c99868ad965ea28278c94468a30d224a11ea060ac6a737d1e1a590865390d85a569291))
(k 7 11 0x12540421ce625485ce48ba1b474052e28e809fc9f90b9c90d80a5d2621ac31230b2021fe4aa46728728e24b0b9ca02971017fa0e202972461686a4da6a112d42495b04e61327f2029721a668ba0ff3f3e92a91618b519c8b96b0107d4358621c6f8ba45a6a7113315325092a9584c91a7f8086b1fc0db6b959cd22ab)))))
(br 141
(br 131
(k 5 7 0x4ae9a4c61aa1126619294c43ec950d39a7c3984acc439ca439c9526ad)
(br 139
(k 6 9 0x8151c86c05a60de7345a847f8de21d76ad0bb3988161880a4b47102cf0e2bb69a7c3789f1012546e6fb185ec952d43466a732312a808b281618a4cb5fea3)
(k 7 14 0xc31472f0794994940546ff25e202d3126bb7fa1c28c498254714891b594d4ceab9584bce6a128e021fe931fea325e4b5357f9cd5a13247d1aab11624a98a6b531fe8b438ab33c933bab5775720234c9b0733ba4c498733c50e33cce8b50889a1c7f92f43a2c4aa4a49626935684b69280bfd4619e33ccea19cc7fa8ca1a4c19e734a9ea21e4a80b4c518b533b0d3f47)))
(br 132
(k 7 9 0x14e4f984cd097c944ac7d3e25f2548c92a4d5a970cd9593e44d5a7fa8c27c53cae1a24451e5e9f92b4c4c96a11ac111a32a661a2248f90d2474597a358a16391a9c9aa5a7144c97897a1e7ea3c955abb)
(br 120
(k 7 9 0x9330e7e28ea169c941a69394a5b0b18a2f6621635189f699f421e7e1bd16ad928699472505d5184d175a6a117651ab65b1707fa2c97b4e7222c21c9356aee7e22ea314e10f4750b4cbb22ea5855aec939fab64b13)
(k 7 11 0xbb1862c7253d5771f24a7a8d3065a494792a5d4212f92a5c28f6325e8792aed5b0b1a65d851d464f9772fa48146a12b6b32f92848cad4594616d7669cbd4f0d1224f839d2d16132918e6a71fe3fd6339a46ad5d8a72c74914b27cbb4ca2449696a113e5dbd41654ead51828ca72ca441bd32710bb53946891391ccb21ff49a5a85a717))))))
(br 94
(br 75
(br 128
(k 7 13 0x25e9ac3c8b935849a72706d4986d4fccc5fc86d5e668f89ac8dee1873587891c3443cd64e1366721a9aa9a8b1170f49c5361a56e6b099798c919fe48cff34e3e2166199cd3938672668b8791f48def5522e3dea642d175191f49c93c2da642d0f25e9ac25868f11197a8219c8b34e622e49113e8907a32a566afd08722285a6c859ee660a74a9ee460f69f6992f45c3dc8c40a4688c2d464652748d273f)
(br 86
(k 6 10 0x6111934a8c42e1a1a632d308b7f834c8cf61f48949a9c58c964bd0f45ce6438911a5460da9f24eb1c5ca3c2da641c96a135b5151949c9499a5a05da2a5b33135699b6321270f4cc46cb61ab9)
(br 135
(k 6 9 0xb92d43d9fea71729f23214d5342e4a21a8ccecff5383cbf50d0fa3cc65729324a2327d5c87ba12611d4794a9255a89f9f4811358b9ec1a50a43519408f411319a38639799d4ec3)
(k 7 11 0x3ec9424ad34aac49298a1370b23286b0d2aa312512f3fd0b4fcb1c5cae9513f49612888ff869638bb15469103bc945f4890d4648496b253e8d32128689330c978ced38cd240da4b6192f23e9799da649c95121192b9e43de2249612610618490923e92c45eec3063448ea434c2d34a91724e1f47999a5b0d1260db3524e6696c640bf3f3dc22cccf23ec45729f))))
(br 81
(br 61
(k 7 12 0x10a48d34c3099c3509a6862a450161cd453909a6cec869094fd5a4fc7780c8c4092b1dd262b50191c2c425114a89a89191c249fc458a444f156889a233b1564a8612169a4f54d34c8e02f724a2561a12b2712b354f9352333f26b130f742e7f275688cccc215497ba669fc8c9fc9e02e712a4f8f74c656464f15688ccfe0317)
(k 7 9 0x89ccd574fc1f5e3170751f48d216172709385834cfcf79589522e93c34aab1522214558de911334fcf7a69a60239c4d9bc425ef2b1253e877127849bd8a91122ad073468ad0ee37b152224f492d2aeccd025543de9ac542c04a323))
(br 105
(br 79
(k 7 9 0x49a6b2712584a1ef711993880c3c92c45ee2c71f8b89295a12c9338c64244b54666b0136cfc428929f4953088fa4a87d1d2723ea3c5ce3311ee8b90d465253c8952375b1172f3089992536c6492a1a80a464e4350109ba3a2e28e9393c650a89)
(k 6 9 0x83b0e56266ff80a1495a02b51164d84ecf683c3d2624a7d22e1bc7b21e0e9548ac43d92540443d273bd6c93cfd07498930de49a2442dee8b9ec259337fc1d16ad))
(br 69
(br 131
(k 7 10 0x669e275244254ea1e29548ac424e1ea728e7b888a9c389130f2a6f73186f28e4950d9d88726ea71121aff99887a665f54c5c912464e33b3fd269f0967f92f2561a8484ccc649cecff2793351410ce3294c418c9338c65e2ad)
(br 145
(k 6 9 0x569565398429e028514ecd1563fd5a1fead538ad73ccc48a0222e7356c6c2264a8e2ab4888993c516a6734255a25439ab49b27689aae02f7)
(br 68
(k 6 10 0x739250e69124a89a37017baac46d269f111a988ba6313109445137b9cf33278ff51d1722ef739ab449a2645dee8792f0f69f0fa39ab421a84a22637f99e66a7)
(k 7 12 0x9accc2b616f7053cee6a42d3b49c3c1ef0b15a4fc5e8629c85bdc80a32e79987bcd47bced0b0f156c5e261254067685bdd2645d0b18a5ca4a80a335313e25a8cbc55b3310e558accb53556c4c7ba4cdb3f1137e9e245ce78d8a719c8ca02e79984328689a9c53ccc569b45693553bc61f31))))
(br 123
(k 7 11 0x113012144942565292c460e19c8544a7c8787b48e02495622128896c4061e1132584d34445252dc1d3e3c51328b2529b0156a4c172fd24709958854f83da5484892cfe229f4889ac7d1b22639e3f3f14d16b3542c8e029b1724d6029289124a6f0c54050a534ad1c50148cd448c44f62544d60285088d552a1cd5a27a4fe9a592d2aa9c602919191b0a4c8c9f272a6959cc526128893580a1512ab)
(k 7 13 0x1231014288524e9191aac19b474d883d1d3ec3131246661728524449501244852268e2324aa14b69f0f633a9d862248715a4fc9c2550a56c1c3da9d270f12325b194342b69b09498670cf0127c1c6469155856a4c51d278094d48849a8f2719b3195aac48e8e4c5ce9b0e73da7e3629cab15624cf74d28e5388d09f29e6a85558894b51b49cc61e73))))))
(br 134
(br 79
(br 105
(k 7 11 0x3fc53c3ca4a662b51236c9c1434929e322eca7978a74acfc9394e29c53a15421f46d12a53a1563310bb9786d3d4bb9392f2024abfe66972368c92a4ec5692b358784aa5c39a9e5e1425696c2566b638bb3c214b20bb7fc9d174951243d27538ff24ccf07340a9d2ac1)
(br 81
(k 7 11 0x266ff39c959022e51925526254b97f8b90819d9ff3312a933dc9c49a56488933dcfc405121bc93a5aff4c8289f473a6a895ccc49d891a38812465e28f3f4b62e0f3274b5097fa5c489254487fa251a3fc399ff47237171fe10237d368e49c9d2ac1)
(br 93
(k 7 11 0x3eae49913210e7d1337fa35724d4814cc45d2f5c98c939f9b4a18a731499ae65e24e5cc65268917299aa64bc23572ff318ff49a5c42839d1cfa1f53225e21e7eb1cb4a1c3c50cb1d1ce649c6c19e8f335cb3c49d0251cff99842c4419ca4cbe66ff31853cbc29e66ff2c7171ff27399473fc7fc9d26c1)
(br 75
(k 6 10 0x83a5e7f9ac1f59f3f14367c3c1f43e8e73ba38851b66a889ff33096a52b9405258784d572cf3fc39aa69d9ff079988c9833b101848f260bfe4e9313587a4e96a12c3)
(k 7 10 0x1b460a448510ac30ab9990746d2705b538a4d1ccf8da1586670a7878a724e4e4cd1b2c66224ca39270f28f1b8399e51d0745c29c9dbd52727609cc444a731907498cf083a8eb9679cc938d87f99e2347d5398c4c5075399e7320e9387820511679fe8728e879fe1ce5ea727649894d768e2b4b921e227fc1e668b)))))
(br 69
(br 135
(k 7 9 0x1333514e7b2628392e2ec974c62e8725e9d897a9ca9aee6a2245390ebba3aac4a44ba0f3bac9331ce8e12ab112ea12666acf10e4d59e46d29a382e63297253079da4c2e65a608abcd53350d9e0db19a69431773314e43c4e62ff)
(br 93
(k 6 9 0x266ff0dacf1fe4cd13266d397a1c36899268fa1d49325d72b1044e5a9944849c6c899732d36880bfd2ead12f7f8968c199bfce74090ea7099089a49de8e234992267707399a9c879793f46dceab)
(br 86
(k 6 10 0x39c4ba0f1151c25c7b99bfc1b4973367e07b0f673339114bbfc3d9264450e4c5ff0799913226731ce8993f41d0ecd8dd4c4b8f68d84bccdfe4fd1b738d346c91a767fcce0e4f)
(br 128
(k 6 9 0x97d2c8b9139788514297336473f0ff4fe462aca397c24378a7558974385c92350d5c8725c3da5ea77fccc5590e26266a859e28e2f1b)
(k 7 13 0x67ccc730e744a8c39e462674b8384f46d336792eb111b4fd3350858c1ce74a89893394c1d7242449a473f0853359e7fccd4e18b171334aac4b93a84aaac8d8ff99a849999e55ae469a7e3fe66a733cac14253946e724cab9fa6645ce70ff99c1e962ac83a9cc21f421e669514724e3699a84ab0ab99a9ce646d332670721624d425588753cfd9a91)))))
(br 74
(br 135
(k 6 9 0x19e3fccf58a1c43a9c488e60759fa8e434b87f1cc9713b39c1c9f8e64b89a90d0a7b53b0c428e61cc4a6a67f43846cfe69cd5ea27e60d1c34e9b2729c30677072da4c44e6267842cc466b3ce6ab)
(br 147
(k 7 11 0x98a7ea308758887538a390c83a9d86149556167b519671473f55a4429c19e9aab3989322ea7698c122e7fcc4a3a760cf517fd341d45998c2d472b1264fcf6086c34b8c334d4e246735588b9cea3cfd3120b230a19896c1233fa493f19cd398c2d470112b3989f93f838da7f4984982e8d33f3dd7c84aa333518ff12e519314fcf70b24da6ad)
(k 7 12 0x12f2023ac8c9fb0c73a2e6089713c94837d56469122e53647012db2b9fa8c4d5018b8a742c9395b4c9198639ca689dab50191d5c53a8e19b2373cfd4625f0769c24918a79f98219ca77f8870ad499ff07698a30f691031c8dff011fe3fda6ad4bccc39d4624cc322ed31cea3a583b90f2f256e71234c5471725624d5b073994d156671561ed42910a1a6a630142891a7e1cd9eab26291a8d9b1b)))
(br 64
(br 80
(k 6 10 0x2264f91a8c12651cfe929693f92a5c6987b51cac1fe9fa5d2f998519273fc8ccf8dc0433e6a3992f13f33cd49acb52e26a971fd261fc73215a70f)
(k 7 10 0x1a72b12e8dc0414cda8d829a5e6612e7394e7e3fce7a5aec608fe24c9fb0c84c052e304838971fd3225d8ac38790f042b3c9395a1ec16989911731a5c19e6662896a132f4cc8c2c66325a738b854e9b2f2c72d0c7337fb0576a72465267e4fcb224501067424fa9725a894c8972a23fd5199a3696c8c8088925d76224eb3f5c8b914e5914e524a72ca442e65e859272a3331732d7f8134df498baed82a3))
(br 93
(k 6 9 0xc111aa70c1468aba5f4929c28e4ac544aac21d22448895388d80889156499b4cf89ab4478cf4b87d10e859b526b1)
(br 81
(k 7 12 0x8926422485539644944292f475092523693a5b474c9d414993a369f9745264e8510b9f9d54221533010939391b1493dc9e9a28e80c9c4ccbe461ec6f24e7e22e7f9ec9360a4424eab4492e2272d2271b2273f24a538a762c9cf6ad)
(k 7 10 0x85c9c5895b1b0ad3064e33e1e73053bd50b938f587a5c6292f4c848b144ba664e2251b0979d68e0ea9aa5f0193a5d42c3202404ad304e6226ad07342c063613551e267f19e7387aac43c971fe915882161ecf2929fc2c25e6b1726296a4eff508cf2029329c93a5d5ad3)))))))
(br 139
(br 69
(br 145
(k 7 10 0x3d42e5113d4fdabaec316222edea1324ac05fb3f0b1b349c99aa12c5225d8fd4f6021ec514959c9bd5b1b1fa8090156866a452b2b446e7a7e99a4d55b012292b2b454cf6495314d6ae8dc04e22b5eaf7)
(br 81
(k 6 9 0x27c4e4f12c93e568814444895b359f9ec40866c04912b4f64fa247a98a3d5497e82c97248cb4fda5a72c1)
(br 105
(k 6 9 0xf6ad15d36c94928ad9a9258284fad4ad88bdc56a9215a97368892e60a88cb43e8a1968949ec123133da632d10737c955af11322c52a80843a9d7225d074d542fd)
(br 137
(k 6 8 0x224c10da26296a3cde40436ab4c64044666a889e2ad3dcfc1ed2214335808146224e4519a9ed5af7)
(br 57
(k 7 11 0xbb19e3dc6c7e8f53f43dab5e2494f53f4db0f13e5690f24498a7cad388a127cad7abdc9684a5313889f29deacf25296a8a98a0e87a3860a7c78a0ea720ead8889ea631b2932d7fd4c56907a389aa1eb667844cc45cb3cc15d8ad4b84665a9aa5d3113e53b3e1f63)
(k 6 10 0xff1fa48a8446cf73e8da205113fd1a2849aae5fa9f10e368f142c3c622f73dab41d4bb928a727cad8890f1fa9f10ebb2b66a1eb0f7f92d025d8aa71e2ad9d8a70e2ad43c44176712e4a796bfea663))))))
(br 79
(br 105
(k 7 12 0x2026d1f47ba544a51138a02ad10a5d8f75185f15a63222409c52e12b25465012b41c64a80aecda12d631012b68a203354abdcf73f11b5ad11469253e8890c238a5d5a1e3254b4db310962d9192d49512ce64b4fd1b4ad9a89ec0496c65022b622cf292929190db253889ec149ebf52ac1)
(k 7 10 0x5cb3c259b438b047f8fd18b11a198c2054324a5cd8d9e494b910af5609cc4282d59f0f091ad99f1b399312245ab3dee2147ed0d070f296a04a59ef1112d369fb354bb0c2255a7e848cb4fd2b4b60ff44cb456bc43e860912c52e65b053f6c6056cd4817b9ec40a5c4a9fe40b05eaa3))
(br 64
(k 7 10 0x8c91987a029704665b0f1ef014ba843f848cfd2e49491405eea7096c65015088cc3c9111b0153b4c202651c52e1a62e65a8912d31a5c34c631ce5ac153aec5ca020cd9fc044aa44f61d466c048d8b996aed12404bb4b87acf45d9727acb582a3)
(k 7 12 0x87a36733dc7f202107a39d5017e867cd61e245011d5ee971318784b8fe214f70f9f9310f701245eea7202489353f9010ea80bf52e20b5d4f4fd5883dbc55a43c82a450108748a9280bf467ab54ed30c11faf73d842cba4c8f27b0fd334f6598087aa3478a0a7a91b5d33480837d1e92fd3a83aa5c2b9ee3dd0b3e8f1668f103792e23bdcbb4916391a7e577e9ed2222469a367b891789ed5aa3))))
(br 79
(br 154
(br 54
(k 7 12 0x9fccc61bdc7eb4c07156ad64b091252b6120e2f5254b97ec6c264ad7a8f54a825ce661bd5720c338ad4f5153318953992661bc64a2b4a99a615a532552f2d8c334d0f411e41c4a697ad6030f14739ce624e1e21ce7458b52e438ac5764fd0f4ccbb0b12b61e934b84bab5a719)
(k 7 10 0xa313346d9eb508cad4cf2249b2d11b7aa022030f46d4221451a243de361ccd38fa1e7b0798786734c7ba8e738db3c87a3e974abf4698974a8879ce1cdee8b0c6399269738884a228c9542aa4ea325d12ad))
(br 136
(k 6 12 0xd31a63f52d988d31a69999d820ad6999d9f4726611a3ea2c931ccc387842b057633cad305a6a7025582738d8c55d88b1122e59e60aec4a8b9255827399b9c998712b61f07)
(br 127
(k 6 9 0x1ce5390f46e6283893c65827308cb9e3687a2c4666211b0911a1274d4b4db1960aec80a124b40cf1ba39492554793d3632a3)
(br 163
(k 6 9 0x1cc80b4c7bc1c524b97e927127928675caee0a80c6c8092d628a31cd5a2ba6d0db2d0daad92c244cd1a368d328c73568568dad31265189b699871b1462766d69c9e9a34e5b19)
(k 7 11 0x21e8b0f647c93c2582839cc93b0c47e7615a6d15a8933cc17bb4c41d861cdce41e5e6f21234ce711fa6c9e321cca31a6a741e5e23e939ee73b050728c449823dd9ed382a048d9278c8e711b73c647bc242152a36c3c46de307948f749c5364f1943c7ba1e2b613079d84e53f8db9c9d8e78dbdc369821b69b2723693c1e0a93)))))
(br 81
(k 7 10 0x3f51119b1924e3f5ef0b26a4169a29e763f53120b4d85898a9b0b7b9272334d7f9ec7ea0a49612336328888cd35fe51cf70fd98a4b2785a248595d0cecd848854e42b6bb092928482fd3673057bc8c978a720af79188cd35fe2ba9cbdc7ec9e16c1)
(br 105
(k 6 9 0x4ec8ca1f3121f4d23287b042b4e2a6a0b07083ac5161fa5895b0749c2c41d4253b0c22e1e8d845a72b18294d2b6324f5e2cf)
(br 69
(k 7 12 0x2ac4454e4460ecf3fc85a1287867c3e6a41ce70fd334e2a78890743dfe6304460eff0f658956e7998ab1fe879ed4e54d4739dee7307739e166794e0539435d0df6998c1d01292a293b9cc142c6ba6695b097bc8c8d8a787a0e3a8789faa120a7eac4e70f743d3fa18f6a69faa70f13f5423f563072c91b2529f9ce7b1ee739b4496124f52578c1d5a93)
(k 7 10 0xab0c6618c129d0749c3c318672724299a43918213354298c0db6320284b34ce2143db34872355905212809e4536022ca1526f729a8ca0e848a70f284a4c1e467a6aae1e39c7392739e9a83a4c939ce19ae751ca3c9e9aab8d85c9632321ea6a0e91a4c879358d83dc0505a68536730524a66c2646ab7b83f526b106f919ce93a9d8273)))))))))))
(br 86
(br 89
(br 74
(br 120
(k 7 10 0x7c99d273dc43a2213f117ba0f53083bb63227ccd8883e663078688b1cc9327c27cb19f9f28792d1c76a4a8884f963254364e1cc5524a8681b5633f458f957a4e0f3b0b6975ea88827288d550f3f49dfa1fc909ea869558cdc44c61a6d2669388cabcb6aab1f9fa1e0f0b2324e49ccc5da7e9313f498c6dea4c61a1169307f4393e1fcaf49d2c2b8af498c921cfe6f0af4c8af4393f1f0ed3990e48ac64b17)
(br 134
(br 50
(k 6 9 0x1294d4939294865f5526a1ce93cd65645d2724f1b4be7a1fb2724e90cbeaa0d2c95564b7924a39dfa8d8544dea587f28e7358dfe0e1ed531332f12e69b493349c99c6d9331)
(k 7 11 0x871467b10e499fc7307f1564f99e7330d541fc8d9b4399d55220f330fe518ce60c9c6688bd4d2f39c6d12083b3636730ea218aea334b2422cda1273d8e65d15648d35589b5222ac73334470e6378ba4bce7368ec3ad551208924e4e4b8a3a245733ce73b12e751074be7a49eaacd3483b2ac499568b1627f0972595e7522e4f956679ccc319))
(br 85
(k 7 10 0x23e8751cf704664e4459aeb4389399af73d8848cf2f0ce8f82299c57a3c6c2ea4644d1b4266a26b25a3c9ca392b54e4688866c6466d566af739a4411922c7d0b308588873312258c7c588392c63f3921699a3ecd439ce19c6d272669ec54d5f3d9cdee8b)
(br 141
(k 7 12 0xcf15e54cce8724e7b0613f95e932464992f45c21cfe57d4c21cfe5a95e93a58872a6a3a468bc9421e8e97a46f59c86f1ec57a1c936695c10f534bdfa39443bf43d9261650ecd9e8cf15f231f258c5e4a6502bac6460aeb126a2b962f71f32724f2f05758c5cf6484929faada8f170ae90858c953d83c8d0e4853d1478ccd49aa2e7cc942c66afd6791751d113253e73)
(br 148
(k 7 12 0x7b21c1edee579464f1845042ab2f99c64b543a5c34c8bd2c245ea92cfc7ec9e8227c7b21d6a2a5920af3abdd278ca3c51c729fb271a699a4f071fa93c5e8226693a7c875a83dcf583a5e591c59252c9f33c83a5f3349e32731ca4452f41dda22c54e0e85cc5fa1624998449933398874b8f745c7cc1e7210f6b1ed2fa59c64a65)
(k 7 11 0x24ae52268ca0e8bce419f1fab849abe2e444933260f2110744d17a08933b5112273532bf49c9179887e99b318887a9d6421ec9fa629c9ea9a9d4cd8cbdc24d5e2168b3789124ed322cf6324933f86125c3484b2bcc3193a851e5f114647ec5c97a2ec9133839199390724b091d64d66711979278ba1c41d176987b7bb3c348ae309193aa7ce745))))))
(br 128
(br 134
(br 80
(k 7 10 0x1ca24c7f1163d8ff73929b42ad7339439cd4da770ee3981ce5e559a87f2ac3f954318de1ccaa1b46f0e6551ddfc3da5e093119dc732adce4a39d2f72a2449c39c5e8a1ce5e3b8871cc4990e39c94a675)
(k 7 10 0x911ca890a625d1e23c4d50e499dd2245c8da4b2712fa29cb6944944a394748ca596b11f4792c2e4e4d4939d449ea248c448eb3bb0c942e8d252ca93ac45ce1cb3d13249d572f5124892712ebd55ceb6197cb40aa8b0ee36abd3224f3515e564a5a4f611ccab254491b03f95f27aec9452dfb352569992f45e3646c73a16af93d14eac9))
(br 141
(k 7 10 0xe593c8ca296a628eb49c549768772cbc9e8af21c6f92c5c47845be52f379564f815e5e8babd273d85e88b19cbb72cbc1bd771725af94389497892af6a62ac509bd2372827e8f250de9189fa3cb5f23f41f2a0a1cba6488f2848937c962e73)
(br 85
(k 5 8 0x49c9992f47dd67b8aca8e9aa464f25132c50f745875b9cf72127e87f97c9d22e5)
(k 7 11 0xcf04393f1f9a82ec7c9f72cbc7b84f95444922450a25088722d92757ec5c5a8552562d62e6d117368695e9f2759283992e27d2f939d47e8fd93a5a1ccbb8c9541b532b59a897a2443a45ca2232d0752228fa665ab512f89a323f63f3526a1ccea648e74bc2ec7e5a75c949792f898878fb96a608b3dcaf8b9d485a3e8baa45a8eb353968a8f))))
(br 146
(br 56
(br 120
(k 6 8 0x872a6ab2528ba7ca9a2e932268889327e0e21c7b1a67ba7c51d0e4f9162f5d13e9d876a649327e2f2124e1fe0e0933fce42527f49d2c8da4e3fd1e2ef9)
(k 7 10 0x2f65e8725e8b9ec9f17a4992e2ed0e24457976930af498f93950e973287b33c9f12f45e9641e668739ca421c7322693a393517639be59e2c4f9919354a41cd27a38a5ca5479cbe62f1b12f3390e7389799c9c99a8739e6644e361223f8913999b2f39dd6222908911fe6b133ac2466a737b83990e33a44909099a8c57c9fe4eab))
(br 68
(br 38
(k 6 9 0x871539a9da0da732ecea72a3c678f98b87c9ce471b1ce7baba0f9af9fe4e1ef1339aac3e5560fea2a82871ee2ef1)
(br 29
(br 57
(k 5 7 0x24e83a2e7b9ec1562e5145da670d97a1ca3a2e839eecf)
(k 7 14 0x4646d2428b87ca6b1326b1945ec251ce709351e970745ea65524e4b9195d9d47587f1edee244369fe4eab24621caf49e2f1b028f598484f147ae91751ea26937dfca3a2e93dcc979ce8b90b4be4f6196845ce749eb245ea21cf4b1be637f06d17475aedcc4bcda12e4b49c873ad854222ca31fc8722e73abd276483d8de3491439c84c1d273d9542a897438d275aac343e68e0df079d82e9ec6d1be2ef1))
(br 20
(br 120
(k 5 8 0x1411f283d4c7cd1c1576186a0e8fcec2e8a0a4c9f1ec5a379515063f17)
(k 7 15 0x33c8727c7ca4c8b982572a2ac813cdf5921751bf8959474beef590fe96d46e642c9f39d2f22e73a5f2db08e711739d2f51eb21cf2da8dfc3ac75ddeb22eea1a8dcc565937912e66d84af0d10749cf6245414399e7312e12d7633ce61f25d12d7cd1c2c31346e828ccd490952ed1175da4caa24c9f72a3c39dd67b88b3acf7ae899a37473dce6244731fe4eab))
(k 5 10 0x1ca1db213f682969922f46c1dd163faac49956f1))))
(br 80
(br 50
(k 6 9 0x24c8b1ec4592e8722e7b9fc549ca4bdf24a66b6d0fe78a528dd6c579223f87b9ceab45839b944e54b51e361ce4ef9439343d8e54350e12e871f88ba2c97244af12e879483e62e97a1ce63b)
(br 62
(k 7 13 0x4b9ee6d3e47b9cc396462a62e226577cc6c0927f12fab9a62b89f39dcc51d5d536624265225ea3cb51b49eb245d471267f27eeda8dfc2b869c5d2739c69cbc93610b94d12f9987f9fca44be5a51e3693d64a38fe17383ccddb5128e15cfe7690928e4b90f3349e5f6114c3427e8e20e939d83f9bc95a72931f24f96347087a8bb62ef1)
(k 6 9 0x15cf63997424d1615cf60deb124cfe6d073439d421caf2e89909639ac4ab11b898ab46e4e93368ea770378e73dd568b3682a5353e4e6873a8870da39aad224d)))
(br 62
(br 20
(k 7 11 0x73c4d0b1215da7f171f272ca428f590578bd465a4cd2764c34a39ee938a3a836349e2f1b0f9a3a761db518bbc45d92e39a3627cb17891b3c43c64272a3eb646cb5236e5b6c6412f4b95cd224c92195224cc3dcfc4ee4e9f93f97cb493b261a1274748c2d8af178d93b1321156276c5de21db171db470d24895c51d178d90d3e4e593d7c174ed8bbc43ac972ee1a7ca644393e34cbb37869499b51f61)
(br 11
(k 7 13 0x4b43265e679cf1328f0b1771711741e7e99ca467a461be2f1b12e45d270ae47d1e5a46d2764c3449876c1d3e1768727c30a4c998bbc41c89251d2313e398af178d89f24c990932d0d24cb261a4fcf924f170d224cb4c907b54ad51e4ec56ced13b589fc7224c5de36127e9994748e3624c8ba7c5762eb178872db478d6c1bc933697a5b55525e8bd6e4239d2f728bd1f19)
(k 7 12 0x9699224c993286552cb1bfc351b0ed8f96225e432a71f2c6da10c266daba8972eefb1f2c6b60d224cb451324b5178c152c3f98276c7cb12b2a88c1a59637f05dbb47fa9db446d27af8da4cd6cca8f10e49bc48d9e319)))
(br 72
(br 50
(k 6 8 0x770fe39ac43f89abdce6ab0ee3fa4c91a22be8ba9aa1c3b9621cd560bb0d0bae52668da4e43511aacd50e0fe5346d2761)
(k 7 11 0x2ac55a1c7f0b0cb5558695616b2ec5de27b1ee1ca5d43888c7c8dd1cf749d56731ca10f470f68ccd4aa0e5969e3610f59a9cb192e8ab21cb09e251e325d07b21c8d9d67baae333536a3c3ad2773814a327895c2b9e24b588f14c88cc4caf1199aa228f3c4f615cf10d2734391b3c52677))
(br 76
(k 7 11 0x51d2745d768f11e2acda41ce723c97a2e73c4cde8b1ce3c67e6989abdc459a64d5ee65898a9939ec19516194f6157133ad273b87b9944590b4b94749c93c5d76754792c25cee3d89719e49aed1e69127868ca1946d1bd163b84cccb0d22ef13d8f724c434f93ab9c328ed4d4aa4b4c2369ed1eaf15e458f13b8bb23686abc973490d3c47595e4bd768f3688b272939e2af0ce4bcdabb25cca87)
(k 7 15 0x56c9696b2f47a1c54829c347327d0e0b1439952e2bd1349c1fcaf2ec57c9ca70d0d257995261cc43aec4389621ce7270b15d85dc4ceb34867aec972590e5710e26b1924cd26d051d45acc3521309622c4d20e62598469bc8870a26496b4b1bcb19895d12e39db4aa8bd25f21b68ee33070938e6c928876a1c13e8aaeb2493348e72329330abd1e75)))))))
(br 137
(br 141
(k 6 9 0x1197bcd4a0858523279a83366af7a98458913989166cd68eab0cd9a9354368ecf21a19d273d8571324899d561ea4f5ca49e6a869450f2f)
(br 151
(k 7 12 0x3950ebb1ceeb272848e53d5359382ebd4e517b1124e69cd65b610fe24e91398c54d4e52667333516ab091998f993ca459666939339a9339684ba8f3349ca799e9f8699d5ea0f65d72cb535b086528464b144483b19542e59e872cfc9a9cb279886925a750d23a9dc96a4e999f49fa669399449cab9772d3a8ca445293e9049fa6693a26ab0d)
(br 126
(k 6 11 0x19c8f85a4626293c2cea4b496bc5237acfc29698c2e4f0d21ae51ee868afa7e13130a2c73a9bdd2755cd408a434eb2d7a8551947527a25cbb34c7fa8c366b17)
(k 7 12 0x5da4c7a92772aaca3a2f0d073a2ea3c666a728f705d466167c93b33e6b617a935314e509193848cd5eef555849df2e51472ae4e0fe9333cab7bbd65218b2d0874661690bd5e3390edaa8485328f09976bc56a4fcbd11238c845597b2d628f739c4b9c49109fcb6c2a99ce8f2ae6a1353165b1739e1b11))))
(br 56
(br 182
(k 7 11 0x8796887a2a6b1b0f9486aa24c8ba1697bb457af68a9a9944a51b968734251b9a9290e645d2f43c85dab50939092146df24d61225abd27a4be5b2109f398f75585593e738dcd622c525e0bb43cbe36e5)
(br 173
(k 7 13 0x91a2e871237ba4e8b9ec9f1264b89743a62aa88749ed649cf625e5e10f2f10f2724f1739ca47ca424868a445199a9090e71162aac888f749e165152d3f62ef11fa4868a5a92d4f58a246872469372843a4f290473d95627a8ca450e4f9ce6b1b)
(k 7 11 0x4d44266b2b2121fa76ca62e4b6365152d4d6221cab2ca54d51484a232d1fa8d91b88cd657610f196a42949298392324eab4a6121ef2d0f196cfc97c853588d547e8f15a8f18b8ae9fb2928af18387e96b292ae2222f2d12f72bf4948fd7bcd63731)))
(k 7 10 0x789f32d27e93ca521123a2843a46530928a9794508fb08af94cd5fb17096a7a995a85a956328e7619a87390e44904993c6aa1cc9907343a458b111ca3f66a2ac9f21d8a0f6992444c922877a9531fb352d443b967b1b))))))
(br 73
(br 114
(br 131
(br 92
(k 6 10 0x32a2e473124610e5198c3439cca196725a8214d21ccc2951947da0c94a0a47211cea393f9da421445d1a50e28b2351ca2cece319)
(k 7 11 0x4264b3b1ee54ce249ca9bdd2b232423f5a7171318ba4e9090f8c91754e4a8f125a38a9bf646484f5494fd8b845a1445aa68b9cd0e93c6c1da89aa93132832bb54227f1725616c739390992a6216e333b5384387357a4f231317a90f171192d9eb3b4ac345392746df212b9ec6c1c67b27849272561a0c7271554f6ce165161645195e939a5f2950f90ca8baa9c642ff))
(br 141
(br 147
(k 6 10 0x39a243f94d504e6c10d24068244d2558860a9a734f8a6a84aca9b257387f14192a5a9aa9abb1394b6ca9a925a6ad5f26d226808e79288728e731fdf2c5)
(k 7 12 0x4a535898f93990f472622e4a99cd136092544e6a2c423d4e46f7112609f24a541428f99c8608da4b5f2715d8c11824aa02b694354e626d29669a478b3984fd31a98950e65dc0682494bb589b4890715dbe50f1708b428288ca712e576305353e626e71f23d4a3ce425652304f9a39ccee1cc909eb292427c9724f602bb8b8893e44aad4262b1369f28b1f259d1736838ac4f945aed0e17645cf45dbe5ceff))
(br 161
(br 137
(k 6 9 0x4a5827ca7f1739c4c5237b9292e62f2121e938f91773f49e2e1ccb94b87d11e7b24673246479b5ee252f727f5f3bbd425e2e3e64e2625a6468b7b8575c9fe71)
(k 7 11 0x4ec434db27112af21aa39ee87832ac5358b9cc3fe66368d322c961ee69a144ecff42a8cd25790928f0f15f270f9a5a1e2be4f1725287a32f739a54224e60af8bca4578e70d2d893c2487a4f0da6893a1f3b2531790a9c07eaf8b8f749c93c243994b4e55e5856593c5e5224f292630f24693c25fe711ce0f6af9392339c48ce757c9e324ed332a6af878711ec48dee7308b38abe2eb9))
(br 146
(k 7 10 0x2ef230f648c47cfd631313348d092470d5794b14733246f789b9c44d722c4e73e5561f2739b4af4784fcf73b86c9c55c5307f8992721c7336a3e8f0f1463f4f614c5790f0e34b399ec5794b39a8e5224e6087b9f96ca98d2878689c945192d4609123dd7c448bd38abd7222428cbb8995c7b8fe49ce65d9b444abd1f17)
(br 126
(k 6 11 0x1230b12347b10ee791c3457cf791c4c1c65211f29a3c3c518f6044cd52db0c4c44c051e48d3507157cb572182714f436bd65229ca8c4c95d1450cf45cca61b17)
(k 7 10 0x1c44367644d0d918b98b896cc50d554aac4dff2125a29f533fe423fe5243d2721e93ae487a4ea786d3438ac205138cf446cc6420a37f9c5f21f28f12e1c5f291bfcb98088ba8c7b23c91982ab0511c58249cf6b98c9174fd270f98ba4e5c96c7a9565cbdc6087bd4ce73681b62ebb26b277ca3e2739))))))
(br 124
(br 146
(br 147
(k 6 8 0x1826d16aaf216ab29a254b61952d34c34a689cd95415662e0b63f8e6c52266da3c6c273658b90d44cb0c6e8ef1)
(k 7 11 0x2bd0d4845191657bc62e43457bc60f4b05dc5e4239c86d1e121465d95f1778d5c06d8baed1e5582bd1327c261a226bb0a68b15d899fcaf08b9d8388ea2ea555f0778cfc2a67f7882e896329b57654c4e5292ecda78c5ca3c1ce60d24a8acd2ce25053937c5c4e4da4ab9d5e1dca3b9e271b))
(br 141
(k 6 10 0x5ac04628e78994d4ac3456c1766d7f9cf6d6292a51e273520e3fe963fd479392951ce626296c5c51d16ff5d88d073348b2b54a89488b9ad1e26f5)
(k 7 11 0x3d44ac34256266296112938d550121e9fa4f139a90b43c4d61f019692724e7f91f0f27e8788f2ae4f137ace4aaa6a42487cd58a43c93bfdea26a971cc8b2d493a1ec5538879cc4361e8b1fe939e2a34a8950f193b1487a4f0d11749e42f527f3589d0c84a527887fc842be4f297a93f43d272521ce1e7895193a561b07)))
(br 94
(br 131
(k 7 10 0x242f106527a43bc516ed14598bf42bc8b328789c58a3b443c350aa72324287119449d464a50d579d485a2ae43fcc210e71788710ea3dae5461725b184469bc7157886bfc8742a5422c97439093de7642e4e071329ec2ab53a5c2d5f25)
(br 75
(k 6 9 0x7fc251928b0d07fcb5e286c4c232a2c350ab925a3a90aa2899a14759a89162c44869e21ad720f68591ab932878c4ceafd22e45c8cc3c859626594887bb61a23256d4532a157325)
(br 68
(k 6 9 0x87a36c51eeab8b91ccf631461117a09ce368b1fe2365cc8dee3f48f27f4b8b9172350b93abc4261e45927699272d264a83178d8c9085a272148e235524a9ac65ee85)
(k 7 11 0x1334fd1b2bc545468d95f27119589114654549616f70c5968879ef132271b9a824f3189a03357e88d91f3f11b8bd6c47c6493aae4a6d14e23c2152d89bc4496163c6774d11946d4523280a264668b5339c8dee21286d343ba4b0b11bb38af2e67f239390f236f115f271ee93c8c47972a590a34ca32be4e2268b15f0f78cfe2e7b))))
(br 134
(br 74
(br 103
(k 4 5 0x20e8bc6c39e367f0c246d3b3990ad3)
(br 131
(k 7 10 0x6d096579646927634dfe2e46557984909a65554799a362133b879cc7f834a1c73a3a144fe2e2be162bd3f9dbc446cc13990f24685c9cfe69dac2e8591ceaa1173b2bc5192342cff270d273468214d258cc4ca263171eb3b42de351)
(k 7 11 0x73abc50e2ed31ce8bc6c57893ac4e78dc8c23c589cf1b3f866d5d16464655791769cfc45e3645ce74592745da64cd1b23727918e71a6a8c9e9a1cf4f22f3b44c3f947279f9ec4592755d5e1cc1754e8b9ce8b3d92145ce72a3270af73a4f3f5194748d1711657b9e368926614f3b3fe1e43e2e0c239d7c399b485d464ec1)))
(br 79
(k 6 8 0x20e34e2e7322e83cec768a325cd2215832707d458d30b27342a9c30a4e0ea61458e60d2754b9455348d42c044d47d27e839d54643c9f88978c5c3e91a4fceb074592eb9)
(br 69
(k 7 11 0xff1fe5cc1c44deb171fe324f58b83d5452cae60e8d083ae50ab11238091b89b9c608f61ed43305fe4fc9fa1f4355c24af14067e3d61e7b0f511b455ca031b8b93f46dce284f128a6511a448fa1cd0a32a9c3d8fa46873184f13a91942ae60f53)
(k 6 8 0x22e731768728e8b9ce85c9c1ff213d52e3fc34c9ce751a9c5d92e398a31cd92122bb4393f49e17010fe5d92e3266a3250b0fe33d7642d2e659290b2eca31fcea4cd3546c5192e60d0deb13))))
(br 74
(br 144
(br 122
(k 6 10 0x13f246f7247271537bc4c9d9fe306a70f0f789a1e23cb90daf18bc94939ee07367a46f78993b878cf1834111e5c8e6789ee2f431237ba2f1b11b7fa4707)
(k 7 9 0x4456515e42d119fd14559ff351567fd34678abcf5fe8bc6c44d07a984cdef11678f79d8a9a1d2729af741e160eb4518215e26b946c1ecb1506b62c489132699626db2bc62f2525234dfe1ef1313d2acfde23dc7ba8cff2629fbc51210a39bdc39b4d9eed))
(br 139
(k 7 11 0x46c46e022bc308d2f78cd15351e22bcb93fc4fce244bc63241e52ed12721d7246527a2867d2c57c3e528d941264712c41173f389ec9da7ea2a62a8a828978c94938ff0f6f19892794a0e5150f49c3dcdaf192860963514c47f8f7298dbd4519271cd82234f1458736988d3c562fd)
(k 7 13 0xff34cf71fe33ce70f213271fe0e66d93c6c1ef3553632848cf8894d33c8cb9e3621e939ee67c6487c447890f3de53077694739c46aaa789c4a29271e307272f7aac2dfa1ee07136a2284d1c7bc8e0e7313f838f142d097bcec42dee42e0e41d1b73abc9da9a42d823c50b83c9e4b2b)))
(br 79
(br 144
(k 6 9 0x31449d8af14ac7ab4c458f5699464ba0eff1fe41ce6a722e93a0e478398f734e4f174ede245e372524e0e2c17a9173dc88a8692a5e5ab9)
(k 7 10 0xb53143ac943a90a3058a3fc73538752d5725918a46e021ef3b23678c9c839ce4a6d2025a98a1e2399d64a252ed10afd11b98a525cbd4b23d50107b9a6f19d91b3c64e16cf51627139c94db172361b493a151e404448da8b34c977f90f46c535ee7b0e2970f734e2e1c61e8db3ce6224939d57335))
(br 144
(k 7 12 0x9729c871e25c94f3b1da92c2c43c3c663139d889bb5258581eccaa72e47ac4e46f703167b391da7ad0e521ecf5496362870b2c44655b50cad8afb2c967e52c929da4e6cb3f899ede215e165899ede3252864fd1b50cf660bd5731712e5187ac4cf6214b5a6a2227a8cbb4b925a76c4eae29ea9bd4b944e36ff08dbfdea3c494a372342d8b07)
(k 7 10 0x24af12d4c5078b165a0b578c643dca5da2142354e5cd15fa2372d4c52944c94ae5ea590ff3c65a215fa4a44a687137a87315e304e71b13b1659fc4cf658bc64a6d1fe5ca360e72946c89bfc38ae4f646cff10ab9589cf35))))))))
(br 105
(br 79
(br 57
(k 7 11 0x47c573dc4b49dc8447ea73545dee7b135a39473fe4e1c531125949faf78b925223472235b9795324a4acbe3e9726a4268e51e5e3dc9ad1c92cbe221e32f76872a6b4726a72c7c72a02577fbaca394e7b91f49c53cbc8fbfe423f4a72544292b258b84aa9e1ac112a23c86a162247d0f12a46c5ddacf)
(br 127
(k 6 10 0x7b13510ae53dc9c3b62e3b419c8b60ad44bbd64227a90bac84a242ba5dca711123692e6090b11260ccd4626a72a1b2745c973da545366a8683dc7c45d273dc6dcb01)
(k 7 12 0x2140852dd1dd64964f1b07aa0242d0992901496233b119769214d622eb7b8e525e85c9424b194067e72d1c84a4a496033512585bb64e8f12f4b85733c96cee2e26b3393893c2c4bb3d2a43c8588567c5c85c9e02112a913b49cd23ba143ea2d4f0d0eb25cea429ea22c75a154e12d2a1da9fc5c25e224fe2f3b21a28e53cfe2f27222a3bae4af1)))
(br 103
(k 7 10 0x8f117a1a9e4d67e80a4a9729c3fc97c352e478768b93fe2e12c411fe6986a5cf61fef52a6ed0ba379da1d48d7ec5c46ea645e8643d179d8ed97c34e6950994785ca5cab9ee8382acd5328f92890a3dda242772370712a4d64a4bd1a4bc898c7333aa5c35a9e1aa9)
(br 127
(br 94
(k 6 9 0x8d1ca18d1283a3c42917378e53188d11a6375a8c4bd12758953960e8b11641cea1d4ae1133b11a97a168b12d4cd4586a6a909d4c697)
(k 7 13 0x1013d4768a2c1dea0f54bc4d320eeeb1ec58a5c2668fc1d1af54a860a3460cccbb07b02ace4f733ab9dc4aa267aa5c9996d5563e4cc1d1721090b05db17155609070d68b5ca020ce3b92e22c7583ccd2a1728b0ea42d169558c348b9011c47749e9a2434d0ee8bcc5122026715e7715dd62bc574b899c350912aadc860e1eceb2430705ccb61a1c61220e8b90a5d62e5))
(br 133
(k 7 10 0xb93c4929db2110725d727a86f1e3177e845cf6f176a547a9da3d4ed3c532a912a0defd8ba4e08b258de958388b10792a5c2766312d2525e83d552e9558c34a288f22e9792825c96fd12e54d1f25a39070968995e7b0328eb3f89a8a41d2f51e4a978884a8957891e7b1e28692a92a5ddabd)
(br 139
(k 7 11 0x991173f1169789292aaf8da243988d57c1c46d0d4a89546b0415d2e12b0d60872c360e12e83c95320f19fa2c4ab0439c1c1e325394ba2e66a76a5d626307ea5d7a2bc94a5dca1e25ca5c4b932af3590d2e4f11137ea1a769e2950e689907226b59db3146b94fe18cfd0972595e2b94b39ca44692a2f4e5223254d52eb91fa76876d8e4af18f8bd12e2b8a19fa76a54e729131255da92bc5ee7b)
(k 7 9 0x26a889da970de1bdea9a8f176a547a9113b4f59f8971eb0790aa45c899ae513459072c52b0d20eac90d76886a5d62e51162bd3f938eb12537847c9622af8396b28a5ca1b3515e898855cc445792a89bb52ebd))))))
(br 81
(br 79
(br 92
(k 7 9 0x182838f775a2c7b84660e93cccf6950f741d1639cf7242c11ea92a1b07479d439cf751dd62d457473253960e073253952e7d21a92883a4e8b9caed21a485caffa58ff45d2760d5b0c62d8ce2bd1c25dfe93cce6a89)
(br 74
(k 7 10 0x7b1c4434ff6087775984739ee3b64e8d877868318ce3bccc3b95dfe890f915e5249c9abac7b8d89dccc7511e611d657868893e497bac37a6a4948964c9d5641c84c2c72a36242637595c3d9094b87b0ee0f337f9a43a8c13089aa129721a9390d7fb047fa8e4367707998eb41c97304ae0f13dc5c5ea574720e3d59288cedee73)
(br 128
(k 5 9 0x11e7516a72a663e58a8d0e5434424f79a9ca8695dd68513588852d272ac359229b33395fe89)
(br 146
(k 6 7 0x22c1cd2e3ac90b051e75147788a3bc52e479f43d92e2acf146ca3c25d68512f7588dcd67a4461289)
(k 7 11 0x3ad070eb888898ca4eab0ea3dc6c47912691ee8ba0e730c91d7474d6363ac4d51242c9d561fb473b5e222eed39917484f911990bb44492e7ccd44c6368bb9448666f57f893dac4d4f993aac1ee427cbc43d97a73ad84858252df2ff0f5395fe9712e850c5788b53b44ba5ac522e90b95fe7d07cb14f53951a429ceda71)))))
(br 85
(br 124
(k 5 6 0x8686f89d5c3bbfc44c4a8e31b9ab9c9298a10d2b27)
(br 114
(k 6 8 0x3ac428775dd5c9c9763bbfc468ee0eb848ff86d365f471350e74710a39c8e3222c4686942cfe26f710a4651b44cba46475c6c1a46342c4e6a46dfee7)
(br 94
(k 6 9 0x91234939ee851357392b24b3b48c42cfdee4ec4293f48c964e7b0773c49795d2a4d525488c54681ec639ab9c1a66af715c2b9dd0aeb)
(k 7 11 0xff55c226850e21c627393dbdc1fdce113404a2850ff9a8e726a84c9e4a80a24ef0d043ab92b4fc9090b95a7e43939ce4fc4d1e32b7b84ee56f719b3f2b8f70731de8f0d75891925649339a9da73878cac577b9ec95a4e1fa577b9cc76a4a90909868571fe93cccf79a9dd1295))))
(br 94
(br 61
(k 7 11 0xde9aa22910911848573a2f1b048c94d60ce3bcbe663ad272bc6953827e6f4d5ce8ba44af0d2024a94e4adee12f3329c998ae5398c2154f2b9784ba9c4f54394a8af78b9cc1dc75a2c4a8af53cae5e55e2ef10a741d173e891c1d17388e54b91922ef14a9233c50ab9)
(br 115
(k 6 9 0xff2e50d1fa4652572925254752161b0712a968ff4a51b7284b61a47d2d1b49e4af92361dc469d41ac6391a161aeb)
(k 7 13 0x214969d41ddd67c8cc3a90a41c96be488a42eb46cec429f21fe691d52f0b0b94b878cee0e23cf112eb9938479214690a45a1272c1c4050a15d2a2425746bac4d480cb4ea9721a485ca96be5fe6310aa088b9ee53a14d24ec469415cc8c214d222e5e0c6aa92b0d3951aff83929434f146c1c65a6291b7292aff13d7fa3639c8df26f)))
(br 100
(k 7 11 0x92925579252a866c4d013aa243c5126087b3fe421ce75234739ee1a8b0eb3a8e71bd0a3f50d3d4eb4690d3c4733daa445ce6948e78d9e205590bfdda0df177a8e74d46f2364adfe789ed9a1747514b4d4f63aa24304de2baaac1cea1547f92b979ccf6590730866f8383bcbcff0ce7542c4312f19aff9990993a7ea73d9a61a95)
(br 127
(k 7 11 0x24e83a129520e538f55493920ef54ac843d5523d52b170a79083d4cea7a28753d65a40475a9d160c21cd122bcd34b0aa57964448c23485739c252b0d0958698a071aac852d14d378af1b7abe4358b3a567104f4ad179d9ac89a024a9ccae48c96a4244d179c94d8dbe42792ac137873ccc84a9c919438da568b95cf614f0d27299c4c98a869cc5c86a124cd4b2675790c1cc6e5)
(k 7 10 0x12b21246e52021bdca4ac5c909f2958e5738f53e4e52027286f4ad162e8f04b9a48b9cd2a44d171eb0754841e46f57c889c8c8ca26e7071609f21cd761ce471772ca412b213e4e59185712a255ea20f6353dca6f8b889b95cf1b09749cf61ec4c5ca578b898b95ce063a6cbd1728a4bdcae71170b809270af3dcbc318af1710a1ec6f72b9d4e39ca59522c9ec6f0613a8deaf22e731ce379a52b0d))))))
(br 85
(br 57
(br 123
(br 114
(k 6 7 0x14743c9a9399da8ea9c4c9888d60947227539ac6c3f53945939a987b272a2c96322024650145d4e3723)
(k 7 11 0xeb1b436d4c42519af9d6678269eccfb1aa68510a3f476d34849258cc8d2b2b15f3d889bb47a98b234688d13b33c8caab3354e6a854f92321e88bb42bf1b9aa77254ac849595f9988fa7711a9844cf73507b88d4d1222280aaa89cd412215d0b3588d4dd62a658a5412a7ba99628b16295901466a6912227ea3646bd))
(br 147
(k 7 10 0x48af4f904abfe8614ebd3948d9ca9591d9c29d12469213950d5152a630e53e51222680b94f94692a7721a72a361ff3329cf62248d2a29598846b9582254254df59123353fdf32b0e23ac9a538c5215829f)
(br 135
(k 7 11 0x9122c989f28f89da6b43192768a0c94835367a54679164451a448f9224cf4a83e4e289a34a9a3e50d9e95ab9dca19434cdfe29a94a6ac9446a6871257582bbac910a9bac14682cf42a7e6a10e950911da8992de61a10eeb22492de5cb470a6c8498cd490862d4e6aeb3e5161d667a7d0a15c20a662bd34484bacd686eb21acf3e52a254e53e522255252827c88b3da5f351fe97b9512a7)
(br 127
(k 6 10 0x11260d1c554f59089586d5c484e5434f660912a714e869394bc89d5df2112a772aec2ae9529e46425113944454f2114353c3666eb123909ca50d3e3b83352b2126af9ab85e93f3511380b968f1b)
(k 7 12 0x4f91a4ac3427c88c84f9759114d488d4c9a9d6951d6bd212f9ab92b19e4fcd4494f537a6af907cd5e6a88d4c27e6a5ed1e371f0a72e51386925315357c8a7728e5053b261a55c3950d2899e4629d123948997253c35828b998f951c871de3613e3352b212469abe44b6021932544e1249455d4715d33429233588af448d1343892a2709a3b95d72f)))))
(br 137
(br 69
(br 123
(k 6 9 0x4f52d22292cfc8d9933503c4ab3d27a9ad562242e4a1ed5348d0b9cc842469dc84c228f3124b234d50a48e72e5)
(k 7 11 0x7f25ebb3943fe6291983212b29189ca7abb7fbe436885609d672d1c5d8ff3e59a57caa39472a1a55a39dc919f2a3819cf636cfca391f29bad0a3ac8590d1b68f3f3e5e21b448be576870e23b8713190f0f9319c68610aa0b0450dfef9338854e4f11caff43cf627e7b21ac1224669e2f997a9c92a6a3365a4d4e59c8aed1cff1d7359989aa8ee54349abe636e7))
(k 7 12 0x7b9f922bd06f0d27b4287b48b94488e50da871ec4798c869ca7742bac3dd9e3b5d62361a46129e7e8506129d0a778688d90d495359fa45f20a3a42eba9875d1c9aa47219fa15ca67067cd52f51e1e58e7e75a3649535123928999a9dc9398df21d613e37531f215cf697a373f1d63b9354bd479f8cc939477598dca7f11a49c87089929ea2248f9a9ddf221c979ddcabb))
(br 145
(k 7 13 0x1270e57fa4e8512710d93a1d2210e29c873bc34438ee31901494a733af4938ee4052543b950aeb10a11993a44575558ca15ca0f6951fa8d0de915ebdc46d277c8eb12575bdc244878097327729fc21c4698df2235cabb1d61f2eb8f863134bb7f88d1ca86bae8e1ff3912cee0a20a3331fe4347eae2f50d47e7e851f2405252567ecd0e2bb438bd3e4ff10e4cdff2f5383dcec88919556422ab1972badee8b)
(br 153
(br 69
(k 7 11 0xe74ec8721a72bfc1bcc94d46e43cfc334269543b642324da3c4ba434388729ce721a21a90a146172cc5fe7b1fe39cc6891ca3fca75cb047b9ce4fca7222f739cf614442a34234aa770cd3c45ec465e4850d7fa1cf711972b9ca639cc6eb)
(k 7 12 0x1ca5e89294d3e1eccf4a88726a72bfe360f6950ce1ee4e9f24e2257a42c7b4a90dee2545e9ca8712a771fe5e95524a88a5f3f4a892af4e54390c84a1a0d21ba7e226375a1421dd61ee564fcc124ef71259a9fe43badca4fc49cf6f722243bad7a9120253860a347fa25cabb))
(k 7 12 0x25ea70ce97b9c7890a116a79dc3c25aec909474465a0950d28533d1e4a2b32526b1917b1197bac488ff1cac133d0a3e4cf8d8a397a51d2a85095429ddd611a775d87725e87a168718275d1d160611c47f9a52a85072c648887751e1f254852742bac8594e8b0ee4490a45aecc743)))))
(br 93
(br 67
(br 49
(k 7 11 0xff4343e4e57fa1b231ca495f244501495526728a3e4e57fa1a484a914f0d21a9abe47cb942a5e2eb25a54a1a4b5f272bfea625c908b99aa4aa90da4b91267c34e599cbc978971b62e86892bc50d7c853c3492bc444ae55343)
(br 57
(k 7 11 0x43d1e2463697d4ce525e46e462268887ad6d018dbfc7f94f2fa9aa48d886dac175357cd4e5e1358d9f286d5c869f327919dc55d1f15e436af2f91846e46244ffa9cbdf28b24eab9412463658d4354d233689aa4aa9395122376350c47ce5ac8e5123592e9ff531258dc8df317)
(br 137
(k 7 11 0x9123678a1a4bd1b1223d4b54790ea6434f54962e244eef92461f32f3fc6da98971b62e3bb94338da2d95725e5b2364be1a24a76cbde33f0da23cb717198670f997d5ca9a1a8d9e2771254bea68d92f869724bde33f21aa44b836ae455e5f0d139abbfe463c472bfd2550d1b2367886586cbdf28b)
(k 6 10 0x266367291b20253c348b89fcbe1a8d924b95486525e8d8ce511fe0ca918d9726d4584f4fd54c6c549ca55d16ff12f808979dd4f0d15315f3f5491b45ae48723))))
(br 103
(k 6 8 0x75a850112e23d6246c4c399478987f98c7fc4d2e1b424a6d8b9cc8b9213d4ef1347be48691396913339131ce3607789d1c4cc5d1ea9)
(br 88
(k 5 8 0x9744c478ee7a86d2449723e4af911e2e4ff4bb9425e167f8c144d230e6638b90d3fdce8b)
(k 7 10 0x10ba298b0129c18d2e3f4c56090b22f230634bbfe4225cc186a2c5c94e3f4f55783ac351275aa444e1a44cff4358a2ea8dc5c89837a2e36ff7abe480a2644c868e6638b8630e280c8dce22e731164b9c4479164bc0431a9c969219888f29c979cc4dfee51134790b1358dc8cfe1e2225fe9724a789fcc61f448ce78d9e27f22e8f5490d12f0b1577c90d4852eff0de3fcc71724a4961a3e50d7fb9d1699))))
(br 69
(br 137
(br 67
(k 7 13 0x4344287d1d552b90869954e859214b4a8a3f1115192bb62ef112f42d722870b192a3cbde26d22e1ff0f4cce614450904435ff33428b91caff5481daa79fcbcff042d95db17788e543486bc49936cc42a5732310d25e48672ff8787fa8e730a2a98d898c344bd1ba3c95e2f91fa51cabc7e2e3c4a3c3c78a6a86cce5e435331117e9da5ca1b3f8594747d0b43d337fa5c73a1a494bd3e5e2eb)
(br 115
(k 5 8 0x4d4e53e472a6a6489942cc97ba3cff1ca51d357cc6c25e9a9fc7cd1e370d)
(br 61
(br 139
(k 6 10 0xb94a48262a9c495731f1db0b22276ac229c96c2e1a3d55f1b57218a485ea869fb5944450e620fe53d955192bb5e33f1fa909ea889da444f5132edb093994890bb51149492ce5e2f7)
(k 7 10 0x21a435932f13186a424863eff08f4365e485391cb1f24286ccdfe770b98590d1c443666f510d9fc2e5e47d0b1394464286ccdfe97172133648cb0d1da24a86cfd92f10715eae65e26a72a1b331531f35b97a870f7fa9c50d533984b5255e8ed90a3c4b57a90bc616f7))
(k 7 12 0x4cc841f29ad1cef1b21a05897af1434b99fcbd2e3e460ccca72664c97a977f8990ed5cac43f94e5c8991dab17884b8da992c51f3f8b98c7f88692f78cfd1b27e7c99e8e2e4f128e2c47abe63e3f53985a3e2e48c47c2dee6f))))
(br 145
(br 92
(k 7 12 0x4b485bf4f51ee969073ddfb2b1077ac842724bbf68a3d65b17051165524b90a75c3445d0727e75a9c30a5cf64fc99a5ceb318610f683a5ea937af43188e3dcde1ea429ed4e0c2369ec7598d2eb12ae968e59983daa67e23eaf135437027ed5c043319fb33ab86d9fa144b4b228259838436667528aa4ab90b4b43389221bf67e48431af44a90b0d99a5ea64847ea3717162e5051549598bcfe7287)
(br 127
(k 7 12 0xa0a7b0711739cad9350129cf60e24a9be0f391354840de4d90ce6b62124ad563f5726a90821e0357202e772957404a7868555eb21212e52aa5552b0d83ccc4351f4a93907b21dca3950d31d5c72a5a9cb9e021ec84d0d4eeb27a26b5b7a89eb9602394f51c495948f9395cf1b)
(br 134
(k 6 12 0xb12560e6f20e7b14d3267e8db9c4fc7309732abc45cfe85a669522f0112f998549955ea73d850a147f4bc998e632a548d8859fc0441e663367ea74392d24a979fb3f46dcf531328d89921e4aeb)
(br 141
(k 6 10 0x10c6745d073dc83a2e28afd2c458c5dee730f983a9e4e55e45c7a92a58c1c58bdce66f10a484f96687a9f29288580aa49215b9ac653d3f4729f30745ce68715e438bd3e4e53892a334af3ae4ae7)
(k 7 10 0x25e41c95469bc8395b26b1fab9079991f75a1c9994e1ca871ca9aa5c5ea9e3e48533838b1d6ca78b9172f47297757e43550bd1c4c9bb8bd394c9afbf5ee7b24a489253dc961254b925549ed5e2664967f3925d0e45c43c1d330e54943290aa7155466a61c6d2953dbdce729)))))
(br 57
(br 169
(br 79
(k 7 10 0x23e4bd1f9892f75a1d1722e87888cbcff9992f8fa5c8fa8e26725436221c5fe3ac8fc3d3376c1c7fa1e4450f838856083890b0775a9c3d62ea386d9a89a9eceb6493512ec58891909a389427b25ddaf7)
(br 67
(k 7 13 0x11f23e53cd446dd7471294b525878f98fa1a3ace543487a36f9a39194366a5d2628389aaf5d711262555d6c91454b4fd8fa8e47d472e90725e2264c5c56ca797a361eb21436663963e1ea72c1c909caeb11b9aa5a9e88dcd52d8fbe49a1c441e668f93483a9cc61d6998973acf987cbd1f21a14b8fa667190c1eaaff)
(k 7 10 0x8d09776ac41753521aed18a5ec452e52c5d444869caed838ed13188af4c9538a73dc7ec7c7b94e5d23e539ef1123e43d4e4c5eeed8b9ec649394b5210ef1b5888b92eaf41d1a13358c1c672668fa5c154c9aaa9cf6242a70951c60e8d12e53af4c6ff)))
(br 153
(k 7 11 0x631ee83cec5390e3267625ca70951c4864360e75a1cc6232ed1258899276c8488911b08878d888a031fa2cd429e22254b9769930d3dcbc24286a1dd6484e54358221b0720e9f9d88715590a1a9702692af5909ca5561b071ca4a5559082a9135586a9cf621c72a427121288a1a2360e9510d97c04438513053e5ea9cc6ff)
(k 7 11 0x21f3b23e4ac395f31f9c92b0f57c9cb1f23f218389abe4438e5839ee36ff0ff24aed4d4839353692f6dad8d620e7ea727b5392908f4a49cbf4f6af8fc5c3dc64c3e7629c438a73dc3c438f6eb97925192588e21f28726d6c4f9ac3188755d4b43cf6a7135174949fb113b4f6f78b88dcd49ac5c27c63a389a9eaf939494c5eb67121e3963646e8e950f62527ba587b8788ca5a7b75a9dff43)))
(br 49
(br 153
(k 7 12 0xa71398392e8713b0873292b0b838ed21e5f0d1474ec21d2b0b83826a4a53a1c88a42eb97bc451c72cec444ed43c2e0e2baa2c44ed0a921622768f1368f12a60e4ba1c8c9da88bae5eb910e2f487a12e510e3d60f21388e7334874a957043c7dca86cbe021ca86d349725e8930442521729552346586c1d4e1ca83c7d2144498a8625d21aac3572ff)
(br 161
(k 6 13 0x4bc539731725e41c3b5728785824294db61653d8c1617ea150d3286d5c90b29de2878bcfc8b90d3c67612a5394792bc50f0f20e10ef12e65eeb21610e7110e951e2a787896c4486c65d6ff)
(br 117
(k 6 7 0x3fc43c3c405fe788b93fcf18c8738ca9912543bc6232f10d888e58c872bfe4210c439daa3a164b07)
(k 7 13 0x4bc9294e4849dc960e97c3485a3c47cda444ed83ae4404b996a42ff0f621e5e10a87838c921c8b9ce439949510e96c0483a9e1a13264c5c2662e8392d1e42d1721c8b9b415242a1dfb075c9170a743cbc8b93e4a5257690d44492bb6763d4952528c9192564b4724a5d085a2c450f0778cfc7888f10d8ba0ef19d89714e32c3429e5e41e4af1438439c443a5486a5a9ac042f65e78a9dff0f))))
(br 153
(br 41
(k 6 11 0xf70f1434b94bcbc136425550d4bbfc86925788f75c85ca5dfe9f0652e44345d0ca4fd7311a9a5c5499a78bae5e85890a1a971ca90a1aeb7fa1c2f4e54d636395fee7)
(k 7 12 0xf5909ca86c1c17286abcaabfe0f0b0eb8d935395fee70f197890a1aeb24286c1dfe0e775c6c7fc1c405112ab217fa1a3d53d5550d0e2a7495e32fa982f52178a1a5cc1e1687078972878382a55f29434434bbcfd0e41dd6f1979ce20f214344f483bd483d564241ca717287729344354e83ca472b9dfe7b))
(k 7 11 0x1ee9f12e4f86510fa3bc4b943cbc23c651c4578da4d22276bc6b61f28735849495479253b5e27b7bc5c8b8259db1721e7e10ef10f143ae61e11e45d21789edef0b1f243a2e1ca7ca2e4d10f42e5a8cd548ba96394f98dca4e242d2a1ac86c2d72ff))))))
(br 57
(br 79
(k 7 12 0x1474bcff21a9a8e524f359784d7f9ec23485555ca868859aceca3896c45fe51c485caff838ff3b4e51ff359798c19297a6b0925f11a28ed445728d8952e44d50aa7172235554a94f47868e526a425ca7110d998ae9510942a9dff4320e28e83c95920972164b0724292c3dda4b51b10772c851909560c35fe28e99cb41dd2d9a85ecb52e25a92af68f2f25b0f08560c1c9abde2353)
(br 67
(k 7 12 0x4457a72cbcff5ac97a4e4f5fe49d4786c8c8da4a25e87cd51b548aaa27473fe1a43d2f21e7fa8f1b7c88dbfc9aa4a2465b2f5e886bfdcb531e2a99fe282abcd5521e32f212ff5e8f154d23212ff7c94748c4abfe1a54d233fdca6321e4368e23727919212a62ebe48daf48da8ae59784acd44360253cb509395fe77)
(k 6 9 0x49cf70e5838a93e4b392da9af41fea6e54bcbc80aa6254bd4b418d7b090c6a9b952e07b4aac54eff0f73d8a73dc444c9929da959091f46c96bfdf228622665a39fe9729e1acf)))
(br 137
(k 6 9 0x4bc86b9c728f939473a5f358d9e2869dc3b5527c8a929d1186a461528d9e28797cfc15221c9786cd49abe59e19c72a5e5f53)
(br 145
(k 6 9 0x24e7b9344f52a4f60292cfc3e64ae70cd4a853cd52d7c89511f43c05caff14e0fe9529e4e2647f0ff01254578a93fa9dcf0d10a2a51a4a87298d2eb9)
(br 49
(k 7 10 0x3c45485492ecf869e3250e73fcae1ff0d67a54548e741d3e4d50d1fee54bae44865e868e725d72213353944bc84aaa025cc35ff3313512a72bb44392d4bc465e46472c044bc94808cf5464b0d24af18788719c33d33969ca977f8a92f5194847f9730d2428cb942a4bd3965e4fc960f53)
(k 6 10 0x979cf2512eb91522792ecf3dc649da14f0d7f892c85352f4e527c9a029d533586b3c789732f9f89aa22b93fdcf33))))))))))))
(br 126
(br 114
(br 92
(br 145
(k 7 13 0xaf15242d5c54aec10b57349ce9b146216a6146851469573a4c7baa62548597aac142ab09583a4c1b45faba2c2ec93aba5d0ab10854986d1ee854d836d5d2e51b0c26cce142852a4fe41c42a72548ce83ccd1645c42cfd46578a124e4e05761895219473f4b9ec2ac3d9ce9b44931133acaa325093cd53189d550abd)
(br 139
(k 6 12 0x24c5787b30cda0e243ce4869eb291eb35b4a5c4a53508fa3a6a570969a9b52e0f6972bd26254a110e618f6970f693698bd1427b51cfcc1036d464a1bcd327ca99a6870e243a4e7307)
(br 151
(k 7 10 0x4b8a125d0a25d2a7b0a728c87a26973daf487a0e3e8973697646d469f0894292746c2548539c3e9a49cc17aaac4a87b1b50a1f44a90a4113f27cfa42d241e5626d4bb0c51e1e2ecc6224769ec92c1e660bb4ba2e261ec6d0fe2146d58a5d862c489a5ca7285a687)
(k 7 10 0x26b27036cd50e4a5ee12f0f10f94bdd074fd4c87883a14a33489741d6216327116306a658c3d5620e8da8c45976399b424b0776a0a7d112bd4fd1c10b478789ac3d273d89510a9b27cda24b2712976a8e27e82a166b1f0ed27f6b54c21cce47d1e520fe859ac3d2ec327e9384a9265f496362ec26cda28c654286d50c6e6a47e0ae7))))
(br 85
(br 74
(k 6 7 0x1ec768f791a14368a391a343dcf6174874487b97566a90a6cc50a14f2723687a2c949554953191bdcf6b1)
(br 80
(k 7 9 0x933b40cb318986580c8c44c9cc8dee7389193889c9d1e122468b33fc9c91aecce6d109929351932f879354052526b318d8a6ccc29e9a739382c52f54e6b311933f8991311687272a0c9c4e53189bde4685)
(k 7 9 0x2c244d774746b0446aa44d4939ef2342923488b30f61ee466554c045264e2a48510a2149af708da4c9e36046ce5ef231832f898c9153313061ef52622b3254c497a0b49428856492f24a98bdce72c2a48df2721a8d6092515f270a9cd5ef131539aa5f0f26280c6d7a89)))
(br 134
(br 145
(k 6 9 0xaf28cc110e61aa4b12a2a113d4bd7624c7b0f6a39f8a92864f13075438871cf4d468872355301166468a38fec308b98a528d5483a9ec51a349350899a2c9715e4b95c2ab273d9cd6295)
(br 139
(k 5 8 0x2a4215266987f29c50a4cf6126a1325473f27a92c1c2553e2552646a52c1)
(k 7 12 0x51c4a94754992c30a7498a70f69561c9c648a92564ee711310aa597753438751758621d1a1167b2cd622c4599a65d9466f0972cc2ed66875489558976d614e9f10754a1c27d4258982bb28c468b49752e58b0e8e16651a445256614622cf7493aaa427c49cda7b14628d660e6b33d9d692a11439488b27ec3142448b2a3a4a35932f)))
(br 141
(br 80
(k 7 11 0x9b22c8d21c399a69f0d32cc854386d2153f350a310eb397a2e2545dccca3739bc16735a4a4a07b36cf449cf659d265e8b94924f2573b244c4ea468852628d37898a2e739417b9cc9b49cf60a95999c42a2c80a62a09cd0f231ee739018b81b62e1b549739fe4e246f749c506471716f98b9c4c4e21d64a213474ac1ce648c91c5c26b3138b9d7693)
(br 84
(k 7 11 0xc933c4d2707d25566870f683c5c4c5073e9129f09acc51221d3d147314ab9c989ea10e46cc53d4a8b11ee8383fc1cf7b19074d9ec3e91239a1e4a2829e9ec8780c8c4a826c4f97cfa4ad653598839a550191880a447ba5566c3)
(k 7 10 0x304bd30c951229291241c8540445da6895e889255829f08d7a91239cbb0fa39c51e969f4a931469cd821cc8512f3991a42c057aa32c22ec91a6c8507198a35ea0f74d07f214ae48d0739c9411639976821ce0b3d14b49c851ee939ce73a0822e9a7346cc52ab1)))
(br 148
(k 6 10 0xfa5e9624ac945890e76864aa4438c1b1a545e8a327caf60962719281ccc324d2e91ac44b8653daa5eb170a917a609627192854b0c5889360c9454d252b0f)
(br 71
(k 7 12 0x24e34e3e9f17a3d562c324e4d63ee7034e5f07928d319269cbc59b9cc38fd142c65e3b42a45da8693050a99ac063e12eed152f54044f95997c94286929284f926a12a603358782c52ec31772f89d4c325424a8c17aa02162509530f186972ec64a829c849a5489acabe4a0935097a30c934ac945192654c068a28425cc14d626f512e2c47f2bca3162c39f89315ea38389f2c5832508d54c06c317)
(k 6 11 0xa38999a68797c1d2713d4aa124948d1ea2cd0e49a560f230952350e4f9863b480cd5233d83aa7ca39da91a3476a467b5089f6097b1f0f65183aa84bd4b828495579ef253d64614669a860e2558317)))))))
(br 94
(br 74
(br 128
(k 7 12 0x1465785994657cbcae48d2f3984bd366728d721ee578af28c679f9c4519855755237410919a45598662184b912f5327f11436aa8d1354288b53833a148b55834cce8957830d4f0d2a69288730c7b9aae52e65)
(br 135
(k 7 10 0x4f9cc45aacf1094b0d4e34d3e852165599c4993e27c9386972525310e6318732ba155689153459a64f845d1d261c47925ea089394a15870708f61a5c4fd2e0e6d324d3e25c3dd2ec31e28b58839b0c8bc348bbc54e03d429225d0c398c4433bb5567b)
(br 79
(k 6 10 0xf649d6673085a48b32830792bdc1eeb33991778b4c24e9fccc7524cf622e5711f273c47b9cd6642c8db0c869727897e0ea30c3519173990b4cc1e547478682228ba6a573ca8d7228c8fb4de297)
(br 149
(k 7 11 0x11124f0b1467b87b9cd5f23039cce7357956890ab45ce723684a2f273983392339aadee3c433aaca7458a745c8ba17273dd467b0d315578a2d6222d4e30c78a4d5e46c61a168f28aa6aab0d2e4a38ed24e16f151c1c5188bd24e61ec5195c8f1ce7b9ccea23c2b9cc446aa789ed2248c939eeab156669e293c2c86b9cceb3)
(k 7 9 0x25c869e2131494af0b21ac34b88f25c7897c9b83a8c519562ac9fa4683d06c628f291671b2ac3d9662ae8e167179abc692127a2a6af18683dd0b55c951106f1799fc465e42e4e1474742d3391c36aa91)))))
(br 92
(k 7 12 0xce44531091a233f80911879ec4ac61cfe2267aa9941ed3e12e6711245aa4cb3510e47961545595543d914ac8f62bca98092333995121270f27cf3250f74d8f7539071e27b48d4629c88a469b06d8da2291aacce4446195630caba390b49c94067a8a5d864995735878a9cc4858a9ccd3f91c9473a5e55cd60285)
(br 128
(br 85
(k 6 10 0x13f48c5867e71488a0c9c91aa43d9cc8b28248e7eaf44c944587322d121ce7ba25526511619c8990e8b9f91b49caaa6af79184fe4a9ac8ce24251b22c929130f723227539abdd1285)
(k 7 11 0x8892785cb45053f8bc9430e3e8993f2cc61a5e2f350e64948942847e6a915981ecca8b54d4c4583d9952e5551a14657c8caaa5eb31652214e579a421c634b95e15e539951607533a5c3aabd672f448a314c9a9a429c99a25164fd472f42c349792f4293f05190b17a0c8e4b1b))
(br 134
(k 7 13 0x489543995217d5e23d2e2268d519d41269f20eaaa8e91a8cbe246a389824c8ba5e7b48d472b25f0f53a145792e034b0c4393f61cbe1ea74288d23c9721e1ecea0f72364a2d526504f99317a295651c598e6c99792f42c97a164ad55919262469b24d92af1171930ba28c997acc459265991769a7c578e642aae4a4bc45aa4ab89864abc64a2c9199c3393e2ac9387a154e89)
(k 7 12 0x2222147585a1e89a3c73a1e4fc6c4d48587aac4f8ea41c9aacc45c8bc6d6623e0f5912341c99a7ea58e6b364ca43de464a67eab48887cc4519568dc8c3289f28d1e1869f8dc1d0a12b3dc5c3da1634c8ba4d5e10b57b256622c932ccd34fa3c45ce75795234cb34fc6c4aca3a833f7b92f42d4748c8a246f74288b4f8af6488522c734bc49c2cacaef5387aad1325)))))
(br 74
(br 134
(br 135
(k 7 13 0x14910733cc1a4a62a6d1c538c334ede27c43a2ca9aac46b0e8f5915992c5c618b92c43998747258cf19ed319e33ea6ab2e8284b13d9825b21d27290d32d3534393329d173d8d34f8aaccc1a4572c49f36913470f644d4d562142b8fe6d0fe539ec23ea22861257a5d861864f9626d2248b9ed262ac1ede2b907b43aa40e75178ac59f35)
(br 128
(k 7 11 0x2bceb5514657aac559862d81eceb55859944fd2748eaa8d256aa8679cf4d1562acf6453c8338574ccf74546ae41667b0f2ab2284999f450cf97a47553ab345164e5a451a8f3125cb312f4d97824cbab38b8e749c6d27e7b1869722e93ace6a494a8cd44b87373d3646a1)
(br 79
(k 6 11 0x20e33e2e3068e1673529d4724cc1939cc61a5c3e8f64482fd35353c91124c49cf239d1c39a3582a309729e5e24ccf3062ed3)
(br 72
(k 6 9 0x34ca99ce4bd2342eaab313578ac40ae7b196aa04bd1e9248c3dcaea25d216a39d542c32668d9ce28c51a141ed1651d567e1cca327e85112a4d564eab)
(k 7 10 0x67a2ca10f145ac44b90b20ec327a8c22cf615d4608bcd5167b5881be0ea3050a9d46534fe7b618e716d0b498b348c2be0e93c2c59b9c919ce85a344d6628587339d27a6a4649d66ab3393548c51962450f6739265b051d1d23a2c2ca890b24d23a2a6aaaacceb2b)))))
(br 149
(br 92
(k 7 11 0xab304a6a8c608f64b01be0ea3618858a14169b07305261831727224ced416924bd0b48e630739cf6591263dc93399173dc495da4968f0751a7c919ce03c9168ea34f894d8c218c3311ef230da4cc4dc7d273d8f791d355667)
(br 85
(k 7 11 0x7142c891ec9999c7b912a31121498d9015561f3521687bb5113dd341ef358da2227c3dc8667859111873587cc451546578a327a2b9ec10cda67282a9c05ef2308d9ce3e445ce26a739388f22c7b1163c99c9a9da19a57919cdeeb3)
(br 120
(k 5 6 0xa3167170ed98c2c8590b83966b11665191769a7c839252bcb38b894c1e1693)
(br 141
(k 6 9 0x3047b519671713630562e714626ab32c47ba22a3b04e69f13f0e74d368a33d84163e730a339d1e0e1278f9cc7f59b0c6090750931588a3d153524aa4c14e220ec3203471424fb9e9a24e66c5d6693)
(k 7 11 0x1cdee7b1a6619da34cb12bd27070e657b046988ba16ed4d5eeb322e9a869b0cc1a391710745d4760a7c59a0ec30c18ba4c39cc324d5e1c450a35ef2339d142de42952f785824d43451435d2a60e30e1e1cc7b8ae3297c49a2c8b88f1ee7383a867a16660c5c49c2c61839a852630e6b0fa493f48c588b114c1c791948790b918389ccaf216c313e61d8e0e2bc650f78ba0e7359a864b29)))))
(br 139
(br 128
(k 6 8 0x14669a5ccf0a33a8bab30c34b99e598b3a9a3c0b3509743890e8d9e9591674192c6c47e8a5f64a07b43a866ab9)
(br 135
(k 6 11 0x1391e2f50a112e8f1ecc112e60dd6521525cb3e6b491264b98223c970c3153639f9eccf3065234cc3162938d8930f64b27d7221c7b2c6cf07bbbab667a4de325)
(k 7 13 0x698c34ba84948f192ac49a8c39490b30e4aa328a2bca378834d2350d145b56350ca42c6d358bc64b3916627e579390a12eca5352b68fc96c6b31e2d343859947451471b23632aa45992e15d633d93920f47524eaa1618496831b4a451e4af158a44518b328e36122b328d1e19f1b0ed47d6683a849e97d236b1a4f4792b04e625ca316392b4de21123cada3da8d729f)))
(br 154
(br 79
(k 6 11 0x4444b88f2a6737b9a71f0f60a3cc4e647a865219c9899e73559e25cc3c3d9865989330d0a24e7395357dee7b1eeb333ce651da649d471b)
(k 7 11 0x99987490f719d565cc8c10f3f2bd1faac442adee5cc4c2925cb3e8f1b0a18f91e30d724fd273dd570108b46cf61123dc7c3d912f75591b1565ccfd861720e63099d561cde2450a9a2de28767c3c49c398f6f755857e37273dd8647d1346d9e7381edee93aacf1aa9254443dd57139c88f24e0cea17baae02b3))
(br 89
(k 6 10 0x4bd132123c4ab85c9c9790b3b505479273dd567885d27e531f1868093f1b12549e0a41e524952991923446aa44d250ceab1432922285bc67246c93a3cab3c53e3348f123445ee3dce745aae033f)
(k 7 12 0xb90f1899ece71728f8b9262f18988717c9721e7b94c2c10e672027b5cc8c48ec64a5238593348c234ce3dae50ecf13233d0b789729b28c8d8871ed72c30f625a1e22c7b9bc1b45d7b9ce7b21d22226cf18447ec6439018590cceab))))))
(br 84
(br 66
(br 123
(k 7 10 0xc942e92a114232c9483bd41be16739074f99e8f0f5187258b861a844f86561bd66b1b19e43d86b91259190f27c43e6232626a1246f519e918449cd13a9c066a20b4921f2526b1324a89a2488a464d6270120233ae67eab)
(br 141
(k 7 10 0x1654cc1bccfb2cbc7aca441e0a80d053125e325862692330d470de64cacbe51c67aed724bd1733e0345107a393f558a3cfd076182e50e899873f678679cc4fa8c10f0733e8e1cd92c38b9074fc9fab20733fd8e822ecc9a2c5e472505f30dea13e61cc430e1acfa48ab45d2307344b3c19c9b3295b50b0e4a1ea50912ab28ec333e2610e33d870f2ed7335)
(br 69
(k 7 13 0x2242e62ecf11767a0f4b0406a71f0e717678b92ad0d91d5c98855c050d9182ae87a3c359e246a3c360f3314742e6283878a1d010f192a6b4310e9accc94832c94a7404b99ad8d9f0f0b985832c94b96783c4b943a2ecf0be5cc2c04d43c94b9789252e60f533184465f0d09b21e5e494a767a16f110e67ae4ab9988f2e4ab51880c3480aacb9919171bc78972871e25c9ec44aae273f)
(k 7 13 0x1e25ca1a48d572713e859ce21c50aac5cb9e4644d0d67aec28ec39aa0e17261cd59f0f0c9558b961892972c3051e67135584968e94a6b0d26294ac6f12aca3ae5870f338a3b0c8f2e464a0273aad473f))))
(br 70
(br 122
(k 6 10 0x10f51ca725e15ec994c1c1174551d4f2310d46d13978b9858b9919235187b29c87a8f1b12e193293d92f48d2946cce6512333ae5873f2462e65a28d0727f2da4839a8e5317)
(k 7 13 0x97a8e80c6d0d1764fd871748c2e49fc062e0ceb991d8c4acbba49724ccc380c2c9190167b245c888992919ecc308899d7248e02ab9f845b251112e579165dc2c89a032386d5410ba2a374944e620cfa2c6e0242d47186519bc42d2f3da0e67b24aa8a34c4cfa2c04978cf96828e7e45cbc1ee169199f2daac4e1a750af46d7617646e7e83d25420af9fce441e565dd257305))
(br 102
(k 7 14 0x1123aabc1b525828494f6c932a3c9e875988c91ec64a1c87992cf0fa32b0e4a48c3d9866528a7580c6c22cc3117878c38081139fa6677266a7979ce8b649ecca022ccac90ca49d935597d2464a8ea48c333cc980d1432627353ac34414829b5420ce8b23c48d3f33a44caab)
(k 7 13 0x67bc445e8a10f299293513e61c95e2a10a4ae60a32485a2e948cf43d3fa9a3c4398618651cfd3eb9045c1e5644cb330e7e5862ef19287bc2c55c89a9e7f2f1764fc5c4fd1b9790d4fe162ee2e6f05dbc48f4388f1cd3e43cf146c21e92bc52946e7e6761d1c021c4e5e7b1293391b137293db0e7e1ee0f7299fc2d1713f45a372f59b248b864c963686c8dea7d))))
(br 89
(k 7 10 0x8917608730c9f92c1d1739a8492a527885062ebb1769324a898bb8ba1aa12464993e27aa0c5d76b11498393e508f722ebb4cb25ea7d04521c32a4c939357baae4a1b4452aa75808ab114a2a6a7510e49956658688da1a434ca7b2728089ac6c97a6b0d64a1c8d8f73da4c40439b250e4993541446d266548b0c22c7f9781950e8b9f91f23f1b3387f938829b454e0b49123357baad42cd)
(br 79
(br 66
(k 7 11 0x13520e0e335678bb44c9455c0467a7e98833e6b2538878a1e8dcd5ea1f61ab106d41e8e1ef494950764887a0e82d2525768c924aed8b88790f4bb0c989cc1ccd330cda8f0c387bc4525018f8399866d87aac49d31a4a4b1b9a861a5c4be66619bc51d3f9293334e022247b53cd61aa1)
(k 7 10 0x25e9218639a5e4aa11623c54241d170a325cbba4c15722ec7324c5d92ea1176c912f53c35ea7d29250a0242d723a8a4a8460ae60a284a2c041828b25d4982ae433d924b572f58b845d2c5c9cc67aec518a3ae583271d4538675cbd61a8d))
(br 134
(br 69
(k 7 11 0xf6a124653ac441d235097248cc115e53b24ca2c4ea45ca39934b25cbb7aa3451956192554c843d1cc919273cd46490e73a16404c93d99542cd07b0de91c2ce728e91a34a393526b2380a1c53873a8e7324687808e75daad4214e50a1c931079199e5089348d4e8d1474fe025d92f24c3390f3587aad7219e33d5697aed6285)
(k 7 12 0x5888bd4543130c18b8bb91a5ea7156176551d5422ec7aac4a18982a8eaa1808bb1945dbd54e8d12540513859012ee5e378ab27e1d52ec3a381ee1e80976ab14e25e8ec39a83aa2653d1d2b156bb26b019189112544d42bb58a1424cc9518851d5324fc25cf6650de30caba3a14618ab30c8742cd542cd))
(k 7 10 0x80b348d182a728c3e89111ebb3c5eab108f26a92c6c789544990e3d9959a1942ee37053d51a3d49aa1c91aec9ac0418e7e21e46c942a842c8935d829d0e4a535499644d562bb4289197680d150512d5dbd51ab9))))))))
(br 96
(br 114
(br 85
(k 7 11 0x44d1e4da047b896bd41ce930d93a44828abcf63239cf73997639c6925e4313d1670d979be4e890da176321774749e1ac5176584919fea3d264e12786d25134492143c1dc89a493651cbf19147073bbc9e930d0f74dc4d8a8d0f52e45c9eb0f4169a2268cb151a495da2ed330e67727e8da1f4706750e664ce5e25f1324e1ea729a5352f1d92f929478997224c9793e7353c9e1a85)
(br 73
(br 134
(k 7 11 0x51c2e52e53cec828af14e739d8af12ab191c9c28f334852782818c8599c652516627ce7279d92507358a54b991c1c48c5cc9dea12f21ab84291b49254b910f49d2a42a9e9a1eb2724ea595399c860eff17253853a24539f457a1e8da54b62e498a32957a88d2559317)
(br 92
(k 5 8 0xaf20a1032d7a9744ed5339d4e39cb61337394e4bcb6427d1174f9295a90745c94a9cfaed)
(br 127
(k 6 9 0x3b4aaa3420e73a8ca7909f4055aaa3436d364282a54a693320e8d1764ba372d0db4d90b148b91ba6a4243c58c6c5a94e58c4e5af5)
(br 141
(k 6 12 0x71255257b858cf60f230b32db41594ae468712553e7a92d495f206d41e7a9582d1c7a98a11a39a8cb13884f9633d4a858c9e4b17176254e69387d2969528f13518a69059ea5562e7)
(k 7 11 0x1ce48d1b1911a50c8d4ac5c29d2a314951c51a76c1c314f54962e22e9da9ce712a38a36321177acb489a0e45d07629077ac842ecaf8ba1e1f4ed83c942556a11a715785d2767d53c66a681093c4d0fa3857c850515f1944dce254b10e689a8c9292aaf8ba3c9292a629312c2c51db253887d24e7ba5493b16263152587826689bdd0f3d933739f464815e5d9fa4f3d24f2d38d0e3329)))))
(br 79
(br 134
(k 7 11 0xe64d2242cc8d90799a4e7348892acd121cc895c9b41277faee928d0ff5d94e851021cd927f846dd67323693acc9fa361e696a3a388110739a4ec916641d27399474714b51bfe661331ff43759cd4e95)
(k 7 12 0x810e71b82a5448824692ff7a9121465dbfc2ece799a05720f3473fd6a3fc892058b2d13b7b873ccd161fe85204b95d88f22eb93fcc61024b5fe7129a95102b93988cb25292a60ef6b54e8f1b599b45186f4891226c8b8738d86f8ca8d2a0e640c843790319146266a390bfd8a8d10a4c5253fd1220e8bc9441c519771792a0a752d572ed))
(br 88
(k 6 10 0x3b47392339d0f45e5253491a2e22dcf3d8d9214155d7fa5426e3612e757fbd41cd22429494691708b0b3939ccde49cf7231160b645cccf620f3325f2139bfd2b0d)
(br 70
(k 7 11 0x3fc7b895315fe9b1fe26c7b99837a6c45936710c20e2ff4da56460e3194347ba2e739054850d7fa54e6af1233fe421238d86326618d767d255ff219891b45c8d8970c6bb90bfd8a1ee37c8c94ac237c5c3249fd1ce223c8617671254dee78c92f1762ec57a39494860e18d2eff14b4ac5e1aa3)
(k 6 9 0x97c9cf73d8514e71973a54af17639d023d8399ed2aa71120573792f3d85d73cf40e66f97873266ff3dc352aa3))))))
(br 134
(br 74
(br 79
(k 7 13 0x67878838cf4775a6c3690a9313349c19d0293d1dd62052eb30a7409267fb4c1ecb2067a3bad022048d8ff999bd09308408f30745e964cc99bfc30a052e276c9107109338ef4d268c2ff0613789140d1c3d9024946137c2c1ec771e4812a8c29393a8c2b9474b9a651ca3c1dd628eff14759cbc3392f0799907127172df478d89db24ff06775967470da2c8ee931092a8c22c92fb4a9e4e73)
(br 100
(k 6 10 0x730f68b20e8b89da1642d2f3f9ec9393acc25ea71fe97a170745e9611a9321299bfd170a73d91b4ccdf2f3992345cff0a6a9dfe7b2124fcb22cce60e7330e67f10c408e6a737cbc92c2e4ea3)
(k 7 10 0xa70f924f0b5190b578f953a4c18e324860a1ec7341d27aaac448c99bfd0b518850a37fc9d3234d9e670577f893c8c99bfcf622c45ccc8da4e22e66730caaab4cde910a73d8458f6a70c60a631a5d029b6781851a8b1324091a31a6c4cd622a2aad0d4d539edfe0dab12a67c91a5898451eca49e923c921aa8a7a69645383da9cb6578f5270f)))
(br 98
(br 79
(k 7 11 0x912046d2148d12e878a30ee37aec938b8bb1bc4289e9393839a448d93c4681dd76811cd224da38135224491aa32664ce4e4cd5397aedff4910a1b65a1cc9749c44522bb82c9424e7348825ebb9994d939cd0aa7)
(k 6 11 0x2cc932ac459264ca9c5988b28d1a29d26910a74988d24c338ee4bd4e8555c3c1fe634091645c7925e8b9bd663e493c2d2605252197a9d0245a643ba255628c3babc558d64d8ab3b9344dc4d1abb))
(br 70
(k 6 8 0x2ed3eb9093a2e97aee8a651768512212da8912bb899332ac4da421fea3a6d16bb136379332334739a7d7305)
(k 7 11 0xb324ea7049a9cb1878329669913249ac57624ea764c942ed325188b11649c3cbb5885da64a308b878935dac6261224c9dc48a048b53bd43acd31654e2ad2219e3da9cb114e93147535fe97aac1a6cf1167b24d4e24f494952955bb61e0ca539eaab0eeb15d8539e42872753a4b0507717c590d397a662ecd393936924ccd353bd53e85))))
(br 118
(br 89
(k 5 8 0x814f885ce4a4a4289a3ceaf528a25c7392a241ef0b45e4a226f51925d8bb25d0325a9a527d)
(k 7 10 0x13121629ea655c94226ff5d8ab25eff87bd4514b5988751f465928c9162bb43dea146752ec92c3d7215e2247d51c945794e43d2651bd48787aa4b0f4997651ae5031708ba0495d2521428854f436c95122a697c14ff14628c92aed2747927399ff177a95521683c950520a8d20a88ad4458e65d8815189328d6a21e8b20abb46c5d729f))
(br 122
(br 124
(k 6 8 0x4fc9d2b3d1392369f5a9b4909f48ba1e24e3621749116b121ea77f826cc66987d49c3c36a7d6b2d)
(br 139
(k 6 11 0x912ecc93fc1fe5caed3e6d1922e53ef7177211621471b4e72707b926a3a54e71b4f827e36956488f4845893f1b5dcf424ca3126b34889387823d6699126b15d8810e636ad53f2d)
(k 7 10 0x7d28e64927132268ca4e952720fb619291342e5a1f49527e32812469786d4bd3f1b0fa2ac55bde4623cab9792f2ae264b49c87d92bdc9ca9a2ac9ca065b27858368fb25838bb16d8ca5b2f8dd245587d7f8ea879233fd764b487a5e2060a49d077f9b53f21)))
(br 98
(br 124
(k 6 9 0x14d11f07190b9ca6c9d5627cbb1265dd36368d08da4cfb250e733845ce289a35762428b91722ea394a353e049c9e1224ebb89a35573d)
(br 89
(k 6 9 0x12d41491a2f1b17622e73aed0249c8baee36930bb20417705409271b3687346c5d89a8196a7c27a9699d32ab)
(br 79
(k 7 10 0x3dd2755953a6c64558e646c895dc148b840a22ab46c399465dbfe428d1055d84ac6c3892b09445172232146cf449471a38525fea324a389ce4e2ec389cdce1cc815383fdcebb051a665f1c5fe970e7469ce421762ee36932367fa8e2f2d)
(k 7 10 0x26c57a4c41c8db9d2673141ae93349e9aff0813fd364a51b3fd4615e2ccad0f4989729d231030b21e930935794e5db9c82a2243c46aecee53846ce4ac92688aedceab45c844c89cc8d5e538a75d896c3c4ba1ea71762eca71c50243d2aaf4994717))))
(br 130
(br 74
(br 158
(k 7 9 0x47ea2f707395ccc599074d92f4ad1747ce4193278b86149d3995859c9df21390b327599351e1274f9931728e2e89f46cace74528e49d3e2c49393951d2739a7c4fb262e24c67a5e8bce424e8e73c9c45cf64995351d3e1269f739ce571b)
(k 6 10 0x1021ec51a04932be571919249895ac4c91ce64a4c3992749a7e36126a0c844fd35fe16224c49d1d3f1b929b4126af958734f833dfe6714717093579462bca333cac3992651a7e328d))
(k 7 12 0x4fd020da8192a7cb90a327c9ca2e51c9307354e42ff4f9c63220e4b832a5d768ba2c41d1619d764cd073988b25a738b84e60e8b25c25c889557f99e66bb12e930f7126a9c1ce72eeda47d274beaa7390a7d728d))
(k 7 9 0x1267f8590e2750fa28cb2818b96623439a04468daff4fc6424d2e28c8b8b8a39b44ad1b114fae4409325348599e49c85178781032121683be4b3499f4ea07323e8e6d0b336a04398478e7470e69336a5436ae53f25)))))))
(br 131
(br 114
(br 134
(br 66
(k 7 12 0x13e9549490a32a72467f873a8cd35392f2a73112f48d1631aa7334389291639d1ca7079398ff31ccd3ea11473b53e27c8d9892f24643a3446e8e9fa4aa4284a7999234d899cbda61a41a662909e50509ba9acb1939d26b91fe4844fccce60ff509aca721e8dd1d2328e768a1256467fccd164bcff69821ddb2529c4ecfe76d24186929514982ae526b1)
(br 81
(k 7 11 0x8912f39e4a7506f9787348c5385d496673b3fcf648d3b0e67fa765d2772573a548b9fe4ce762843aae47fa7695b287fd2ca59cdce9318a2967d5c849c852a4bc3257d1ce66316133b92a7c9193b4be9612327d248b86f18e96a714e48e92a92482965925662a4b24a4aa4ba8d)
(br 71
(k 6 8 0xeab14c5270b1598a969cbc51c7f5496220ab10e693a869a95058992b334e5e8bc9422cc651ce6698939fc3aabd26b9)
(k 7 12 0xb12a4a718a5888d25e939354223422d1ac55387d5c8b929c75266a493353a35524913349d425c98a31426ac49fa4ea108b99926a7468488ff45d2c75a1e4f6364c52321f2fb788b999cc4cd2248cb33fc9c974ad3425d6248d522c41ccfe4fe66a94a8935c84a9cd33116935397415eb334c2bd933397a2e11657953339184aac459916939272c3333992ea122e91aa5db25))))
(br 92
(br 118
(k 7 10 0x10e751f41ee47390faa092f27f3112f51ccec224cba24c99a4e9f4c4e20fa7111658d469f136498f6879cc642c49f13e8f4589f4d8758eb43ce7534cc99c8cf624e790fe57cfc8f246a9a763f92e714988f18c9f9eca0a4c39a7d4725)
(k 7 12 0x93c8d2624ca34f818d1639899df54751a7c28c56e4243c5c99ceeda939289fa6693c6449899a1e821268590db60a7d0a0a552624e0a27c4cd36588ff4fc84db4d04bcffb69e69a127419288b0e74d87b1c526af12540a8c28c9348e4a9709197d3b519234da1632bd))
(br 127
(br 144
(k 7 12 0x1394f52aa30aaa34166cb3d0f210c570f247a4cda9ed352a14669aa68d5344e57d46bd4699164fcf4e2b52aa47869a66bed54e208ba49c4857a838a567ab1029d5e8da68933890a0e28d5353d51b1429d0a11669d34e20a7449c67a28d8abd)
(k 7 13 0x246af28cd349c06124d6a95a6c6ca493345d27538c945c324b12ecf48fa4e8dd352af50519432309ca7c7b24c8d2169a4e52b1ba48a90f64e49c9f6921f4a35381175b24cda39cfb3938a842de738d85096a7b93887324ba3889b0f64f9bc4788f38ac672959ec1412724c8d2569aa1a488511b518e25ed158a29a3d89f3989545ccc58b4c284534e22ea54e61cd471b11e284e269c9e7b09))
(br 141
(br 115
(k 7 12 0x855095210aa12a6468b192a386710a8b91a6c26292a7a955881ec8d2569292d34479053dcf542415527310e143394d90a494951314953d4aac4a68954793d24b4d38a84e6931214a8bd3e6628c8bd123398732ea567a3ac919ce4aa3)
(k 7 12 0x13639c94428734e51f0507328cbd92939255190479cea73d82a7c9885192651ce6b52a4bd9289310ed30b1499cca39ec5c3de9a9e8234e67b27242a1d425484f5423dd6f49d3d4a9ec3893d4a95287598589bc8508d2c4a9279252f4b7cf5667b4d9271cc79073508458e74d0e73d589c47a92a85498930f28d2f54723))
(br 71
(k 7 13 0x4845ea24909421169f28c9ea863254c425427a8a3286332f0a18cb9e924d11f116598e65192719a3919738a313eb52f4b10649b67a76a865e24c2f68aa38b9c42e8a334c8ba4d1a41449993210fa24e7a469da2ea7242c66a695073499ce27e93acc49d7ad39783989357a8e2e0935a9744fbb4598ca13ce2bda28499b424d6a549f424d6a549625d15e69a1ebd0f63ad3e49bb6a725)
(br 64
(br 162
(k 6 10 0x2848c9ea26c9f62845c8d425f2327a85ea2f1962a9c46a9a2ea5429ab52e9da29c8915e655ec94919195385d4a8bd92a8c7688d628d313e73a34ed5a897a8c5792351c657a71)
(k 7 9 0x1514e52a2473938cf41c5ea14f4d08d3993d4b9c48562c84b085a942a7276959c85ea9d0a27aa12d44daf4e31910a28473a7c50a15162f4ed139508af5e9c5362bc759365318c9c89f999ccf60f3332773f0fe5792e712152725))
(k 6 9 0x9f1524c52514e699233dcf52a12ab54997409f3da864aed16a3d55225542314a1126918ba9551873ad49191949d2676a84e28d)))))))
(br 134
(br 66
(br 79
(k 7 10 0x99894bb49387d2411639ccd42126795ec947592610f76a84e6a70e642d864cd0b5188daf526910a5a66bd3e93f2530f2533346e9218675a8444af64a3ac931d63b61e735388790975a36c324c87a367328d2b470998e643d1b61a864a46d33236c324c8ca8d2a24c4a61e7305949a2d4ec5)
(br 135
(k 7 12 0x69a0429d16ed10276854db4ed50cacd4d1614253a05a6870951594a53b4aa2cba18c5494e7325ed3408a9a2c92aa5dacf1599785099e1ccd353cbc548c55093b53ca50205494e6716e7e29e132f0674257a4252b29a3851e4a4aa844a54743aa49795394a564a67ea776b0c2f68e28e21ea72912a45ced4e2556293)
(br 72
(k 6 9 0x30ec6a71297aaa42aaa32fa4abd0e64d9173fd0b6989f9bce70f70b51875a36570de21c6f93a12a711e438df0b087425d68dd1d8695)
(k 7 13 0x9fccd1b14228c9330e7e8dd242f58a0c69b28cc350c9446d161d68da6c8d9e226c5fa2a8d7ab90bd2355230c3d8ae6190b49a8c61a852a14650d9449d149988da6ca322e43055c8bd14669a34218e648cff519ec2126b758e669b0c6297a9353846af410ba38ffa9ccd166190b69aa43d9865c8d34aa84399a617aeb34d86a7338628b1a4f5156543251455eae4eb2b))))
(br 76
(br 74
(k 7 12 0x22c669529b2461e5557f8789bc5785a8c7884354acc5564249ccd988af28cb29b4cda88cf24e9319e49d44978af919ff6f4cc3fd5e204ff15d470ba287f99a3fd17330c392bac0db51928a9a2c6e8e7512f3d88b6793b499870f27c13667548933f89f8f25f23678a6c9d9fe5483c8ec84a064e5510239d3f27f553ab3546c9)
(k 7 11 0xa3978fea925c3fa9c21f2536875aa4a32a842c7b27e4f4924e51e1e9f8a1a885993ea1a2c94eaed28a2bcc307d5493ea314232a2e920aaa2aa54e8d0971164fa8c6484d3c92eb39284ba049f53b1419226ca315ec9aa9d4908913266705a48c922c1ad86af2a440a8e4a2a54ecd))
(br 81
(br 100
(k 7 11 0x12962a448d0cd3d4bb4917562a9c2259a5e8598734fa444fa258b252669fa3649c61c6d099e839ccc61c6d09ba9234cc91c6d092135d05f979fe9dd2c19d0930eba4bc84bfd3b2ac9e9a4845493b51ce64ecf3334fe220794da76b1ccc858f3274fc9894d52d47acc6ca3a6694c264a95)
(br 79
(k 6 12 0x929f4a4a3452cfa4448d96758e6693a7e6f0f21e52b88a4b4b12e7891946d1149697474aae4524b93aa4a21649c9d4b079a5c44424f3254aaf4489123fc7307399a4e6f12725266a5c452ac5)
(br 72
(k 6 10 0xa93142041e52aff2670b2b892a049292b113d851c8658c27d34ae9537af41d5256698a5e9472051110b51e7e164a1959bd2ac318a4957a93)
(k 7 10 0x535429512ac518a24e66bfd0b4aaf43e912495022a4c546b0c5e8a2aba8d6293d5143fe962a2ff9383ca4ebb4d0ff42e66909e266c452a5917224685d1490c452a2a4c5186952f48593f51586a19289510b4aa4c9f84ac9636c328a17c9b0ae37d8e6626c5724ceb9f9258daf68e75))))
(br 71
(k 7 12 0x11b0513e589d42a51af520a2a5ea4d16254887a8461a44548a959b259a324a29d45792e549957b251054697a2f49da5ef58785ea2d3e2bcbd22c9f3aae40a1859674595992244c909394c3eea1422a29357964439862c4af49c3c49d66588c350a4485a7c59b269a0c324e56af0c395bae221870f0c321d0b50830d2e45d1d62750c3a3859dbc7f42c6196747a4942912169f07f42d1b59b264a95)
(br 74
(k 7 13 0x11629c5b42cb354d143fb24549e24cd4246d924bc14e58cece64bca61f7513b878878b3649fc8b26691a5859a442c526599fe4e24ca71fc175624ed2f50c3c9f3245982eaccfe0baa12c6669139861c3c9f4bd3422e7e1fe8b99830d4f2b27dd7111d62c4fe246b1458ce1fd3342cf155485a66b32c4a14893e4fc30d0234eb25255976cbe1e19c8d85499d1b1e509999cc4d92f42d1b599fd9325)
(br 146
(k 7 11 0x43d3f13e9713e4be1e8b09f92ea12244be1e1927399a6d527512328b5943d421f44250246d334fd66a16487d2cc22a8522cd09f3c848914a29d47d09b24d5e45840cbe1e65aa8a904db3512af64af424c8b509053c4788919271b4cd36b3285221428b25d3e2cc7f0915e95d40abd92c5)
(k 7 12 0x5e9928d18a912c49f19e619a64ee66a90753d49f249053d50f11b50b24bb490a97a88b20aa90a97ac3cc946882a1e64aa59a044b0c935791687992655e81655e45a3440916a127c14b4cd1a50a055ec962a9c29a22ca9a2a360a137113a92f878a2af53eb9)))))))
(br 118
(br 149
(br 146
(k 7 11 0x66acc5c942518ea2850a9f16622c78a843dce6b94f9b45989f5c8a29d464b348550a04758738788b23ca35c8734e464a16521362c5166313e7319293116b30796493ea378a5413e85948a32168abd20a649122a32951542324649429f3989f24ec947851a2e7b0f759b3c2c67d3987d51a7c448673250ac378839a7c4d99c4fa8c4fa3d72a9)
(k 7 11 0x27e9a9e8a70e349a2a8432821e71aea729f1865b4f6a95aae48790fa693f43d0a2153908b9ccf424cc387d356a4e6aa950aa9555aca42c93ef14a83c6ba95131ae895a6ad573110999ef49509333dc9cbfd2a444b0ce57305))
(br 139
(k 4 5 0x4aabc9ca8c928b322e7e9f24ac9)
(br 94
(k 7 11 0x255312e45c8c95552713e64cfc1c485a4c3d2b2912e51821652f7172254b5215e33318651c9d3e28c51a159210a9f13e8b25e4bea67b27693047a5d2a4a4715a8f14a50ac387c641733349d3e64893252c387a8a2cca324c5ca7c2153e4a61ec39f8c927c4fbac5c81623cd1ec6c3214cd47c3ea725)
(k 7 10 0x42c94a4a9f222254b93d6524ec4fd4e4a7b216494b94fa8c0f6b93d65219a42a04b992b0c13eb58c84e5031909f8cbc423eb54f993294a87512a23d52c927e4a145272a2bde0b232722d4954784f9c49ca55e319075a289f28ef74789f13b4ab25e32504cc47d0f3f38ad53e2a4548a3998732a5ee9564ca692b3))))
(br 122
(br 144
(k 7 11 0x30c7d1728d0a746c8c368fa146952a45c94e8b46bfc5c8fa24d2f3fd1a7506187b30cd3aea065f0f16a2d4b9126ff3687bd4c1ee7322ea73d08b9993351bfcfa11b619bc388518e661db4a742a0442a4c13333458851c4e64996351bfd1a9f)
(br 124
(k 5 7 0x3fc918d37fce4408e6095b1a8dfe9f14d495221f48d4f82c952ff1862d5ff4d9cc6d0f)
(k 7 12 0x4bc99a76a3925a98f12e4c651a7c94c2c8d9474e4c9948bea05473264ac3025d1f4d8f9398d84f9934d0a19c8bb3d9485d9889f2724f85d64a544889728d3e649f64a2648127c4ca7227cc992878a373949499369474e446cfe51b24ba9501367b058d864a5652153390f667926911470f6815aa7c8db264a7da4acc494fa0a3db51b294c45489528ea94f8af2cca3146a964cf63717)))
(br 130
(br 102
(k 6 9 0x316428b3e48ba3623c324f661c6e4aa908da463207ba3d1b38a4420465a286f21cc31ee36a1a48439869127e3ad1f53272a389cb0d2221cc319e7b64c6e4ab3)
(br 70
(k 7 11 0xa912a479fe06390a2e8b5c8b91727fa549e8ffa4972a9236f933ce47ca44a294e3fc153458dd254222c7fa9d8a2367fc85411ff5512154aba5151b3fe734929a8891b23c51916ff9c94546c4d9162d4af3991b51bfccf3d4a8a6ada95071ae89f9ec679c90a8b121b6aa5732b14224c7328d0249c90bacf74786725c732429fa2d720ce45c84eb243277f88b30c428ff479cc7fa8c3154642a4e369f)
(br 98
(k 6 9 0x3dc59ccc12e9fa6c84758f712b633acb24dce4398f924ab31216489395a54399271ce7336a7e9a2cc409ce9f22e4e4739ce56959ec6c8d91b4aa2e25451a7e42ff)
(br 74
(br 158
(k 7 11 0xaf1ce5733256f7137392567ba3c206724c84398691127478e72b2ed140998fa2e6693a2eff1869193e6488f48e7211f3913e73a3861b25479f8c90b116565a9acf398b92707b30cba32532a91160f66d50a4e09fb1d064a23c499876b162e73888f926c32e9cc8b9677f8731648fa9ce6571b)
(k 7 13 0xc9193252724e637491398dbe42731ba491b92cac32642193214e63292895a147308fb1ce493c6434c9330c7349e57258d89cc842bd21a6d25fe6d1395a92e34c928c990bacf74784f9cd590b32043d9cc8f9cd8c93c649389f4acc939c945490a8c84dd1ca39ce4b6d8d91715b9c853bac75aa48b25cd328e93217f821ccf39075928594969a1112c90b61a8edb2b1210c34d1ef5d51a7d727d))
(k 7 9 0x2322cca9929f42367fa84da2e459a3c549f249566673e848e92b39ece44590215d3aa3cfa11e8dc9423c91d14a2c6e933d50849a2cb6aa5732b1421268f28e49c6c11e7324e32ff368a9893d864a8f24e7b8a324e7eb928e49c6c8ca7a90bfcfa9f)))))
(br 102
(br 146
(k 6 9 0x30d674748c6193f3ae2233cc378cac3985497b533d99e3c42a67f1161c3c30c8d91e8759851a3d7a466220889ed9e51d1161acde29117a2cc81a99178d845d46951174aacde2c9)
(br 162
(k 7 10 0x7512746cde91a542bc918a37f99c40a467fcad2a204205233fd2a2654f2b62c844894798857c843c52ab362c44236422a6ff23657c8d174a811e913a9c44452248c9cd1d113aa556628c4452a51d233fc378ae9551a457b19)
(k 7 11 0x8f2d453b14789fe3fe9a95051bfc1ccb328cf6f14ac445e8919ff2124688acc88cad6a484a76288db3c8dc8c519f2ff1e240a4628d097f867bc6232b4a99c4a8ff3c459b1622910a926cc30f788a3678acc4441ee57097f92f78a8d2ac9)))
(br 98
(br 146
(k 7 13 0x46c27c91ae836a7d2af11924fa22324910da9f78a044f89f7889309351de29f3681b53ef140828c8527a7394a370905d49bc52b2b09509f2c67b4595e51d75e31703e8db5340a3632517166c325ea092fa696b24cda9f78c848d8b34392b51c8161878d74ea27e84a5c8b28c459471b4fbe4325d610ac324e1e2bc42a7c244ae27d0aa38d833992a723264abd02bd)
(br 83
(k 6 9 0x38bfd2b0912b1145c4a9164f8458e2811924fbfd1b2115e1fe8d518ff30cce4fbe44593e648c324c8b38819d1aff3c424eff46b2546bd)
(k 7 10 0x3e4bd24411aa35eb245e9324851b3c4484fb6d51a7c20457946bd88a124ac45a2e204469ccf1889fe9f908a32846714693a7df27113e958ba273190675ac45020a32bcfc90bad279493f484a328f098d89b15e93111959f2164c927e42a37f9391538da427113e5992b51c45e295)))
(br 94
(br 92
(k 5 9 0x2bb1942a6ca9117a2abaa34ac9998625d26445469f13e4bcf61eda610b474984a54742c65870f)
(br 71
(k 6 10 0x61a168bc649f0f74fd544f8918484d986852a637472768590a54cac4d9a64984fa149f95958ea69761c3c5495e25546c9)
(k 7 14 0x97088993334d90f6192669a14a312e1870f3dceb4293342546951465a8b51469114628d2243cc9245364fae89f24c8c9929b28d0a711453a8c324e1e649941d425632913266624cc3878c98482bd638cccc499870f061cbe1e64c86a628e255467502bc654691a2a0409b33b0c9395941051a168f19488215866f24c0712db0c93428c351d1d3e879931b)))
(br 79
(k 7 12 0x14d4440c3addf495d34e25c8959cc2989675a1e7ba36c3040c64e21cc8f4aace8e57487a4e8dd348f08f2d8e695499b428e968fa1216709b088daccc3216a37c8998f9b19cc879ee75a3646ce6c311b3c4ce4b90946ce647acc298e619c5f236731ca8e8e07b59cfd210a3a6a7a84cae2225c7ca42730e6850e68f0849cd1ba6a8d267d)
(k 6 9 0x28e91acd210813ebe448cf67384caccd36784cacca911e51a05872b0cf24c9791195b0d2a1eccf1112eb0d530f1e251d1e5c8a3093909f28b1233daa44ccf794a3624c51eba909c48147accfa75))))))))))
(br 136
(br 94
(br 61
(br 135
(k 7 9 0x53425c9fbc52b552e45c90112eb932838c65015acb416a7110aa78c89f2a678a9c94cc52a4bc8f186a9aae021868745c4292a970aa2ad2f42a9d733513f6189fb0c9fc5d7211761d2c69cfc85cce5215f4d14eeb1d75909b2ba6657ddea725)
(br 123
(k 6 8 0x2273511e5592d47de33f1358c93d4a8f16293b2a71faaa7c9a86512366a567a0e6ab48c55cd58ac915348d2a2ae4a0812458b539691713f5308525a73a9aae6b01)
(br 139
(k 4 5 0x1e32d2bc4d53d4ac6d01)
(br 143
(k 6 8 0x4f93f53a2caf25c999a622e56ed2424fceb2bd924fe032514e4f9012e5521c475a54b929de21729f4052f35)
(k 7 10 0xb34ac4593359b248da5a2ce67010ab2a51646d3f193575184aa8c9f405d6112c915592a444cd5301579dc789d646d3334ceb4f88b24aeb24aaf6493f2bc62a7a86c6c8dbae02870fa6292a0b2952e53e13586ccc868652e481316a72d80a5c578f11667e4fd3e4fd3d435351539fcb6022a689cfc4aa8c4687344abd92a7)))))
(br 81
(k 7 13 0x45c4fa573315645c4f28c8c7ba7e1f495126c525e27f0d859d68e11a42b14316da929f484a7e998999192baab292669dbc5ee952e23eae53e434ff10b3acb4f780a5c37840a5c1c5224a8b525502573de1614b3a8f11cd8a910e64ba2e1cdee954facc4f90105729d2b2b12e2e495a3695a3a7dfe02bb252a809dc4fa0297145405252e4827884a9726312aab2bd1e5eeb)
(br 71
(k 7 9 0x9f2acaf15e731a642ccaa91a68d8809733513619d87258790b27dee85057b0d9a7891b2bc51e3657b365e30c8b202af8b81d65a92c2c4d9e239a7deeb310143cd37f84053663075a3a02b3202d385892a025cc3d8697)
(br 117
(k 7 12 0x5ccccce634d8634b94eff0ffa9895404a997a1c929ee21e5c93f80cd40ee33b2666554c92bc965e46aac4b89512a870e2915590f53b0ca289529e6a1ccd3266ab808a29cc54ca254d432ba66ab928514ab33cce1a9f)
(k 7 11 0x27cd3053b0e6a1a69f7f89b29d730f0a9a1b01326668d89b202ab7bc8c3de166182e4c66199cf74d94e46c29c5739c3c85839c3d86f75590f3dc86b4c61c6d3e89031a6c9325229de24d572c387887bfc4be6ab9436020fa9321a78b0c80b4d3e97)))))
(br 98
(br 89
(k 7 12 0x8714539b9c8699a78cfd2a8b12a45895338e619d9a0ce9514b3365e91aba2f1b0c944922af0f119b350fa814881ece4733c4cd4abdc2270d44839a2f0d4a839934892543a9124ac34484f739917789f53ea31ee0e289cb5454b82d8cea2cb57625a4d559173dc618a34fa433910e21e2ebb8d8e728c80a5c2045d379131ce5f3aaee1a99)
(br 134
(k 7 11 0xa714ebb2643b94e8ba8c55d175195e14f332bce7a687725457a9c51916488a7468f14ab2439ca74595e29d1751c067e7b0e7458e7579764fd171479fa551351a2430c955187b23446cb6024fd3e13e9913e90a157697)
(k 7 12 0x2ec5da5c5da9c809222450149abc3891b4c95e2027b538f151873aec46a5c19c559651a1dc57956e704b46a9e5614653a35927b226428b11a11751b2491cae7a43c51b243fd1b3dcae9a237172021cf1b4fe567b1e240a5d9a9508b1cc48a8c9a1cf3346c78bdc459473f3e81f5e27fa8d124d425b2929af127aff909f42062e7fa352e9f)))
(br 102
(br 74
(br 134
(k 6 10 0x21455a8c3c5467501e6cb3f3d93346d9e45c67598cf14ee775cac3d8cf8d8ff75c043d843889cfd4e7b998cf2acb38d9232cd1b16629ce73dcfd46c9)
(br 128
(k 5 6 0x3daac8f07ba287b8dacc8d851badfe54e4b2b0af28e36928cf2cc4998659bde8b17)
(br 146
(k 6 9 0x8759bc4a98eb11675b3de32b09f9ec55baea61ecbbb3c55bade30f28a22651cfd330579fa8eeb43d56156cf3ac1ee7e8bacde2c9)
(k 7 12 0xf72569aaac64c6ca3859cfc7bc5d934522e536560f751d671b3fc8d966ab19e56cf659bc66a0b37bc5c23d674707b1ee8f59b268b191537f8cf0ca53aac599ee7e45c5994678d1d2233c75d4c678a375bfc28c7b2c8ff39ccf33c6c14e7b24cb367bc65607b90e367f9ec679d68f0f73da9c1ee7e19e367587b7baac21dd651d178d8577b93f3dcf6b322e2ac39dd66f14e739ecb22cc218aeeb34a8d933d))))
(k 7 13 0xb528cbb244579470108f3fc5196af18c84caecc914691928af80a2c2ec8b9f8e77594e117230fa30cb33f14773bad4651c92a0464a9d330d1310815dc94fa206024d4751f50d0e245d3f1565911751e362ae7e7ba664d82c04559174fd35388813e8cb2548acc47864a3e4a1d44c9ce9294f2b08993f539ee6639e36c98688ba7f45267051178988b25c8d9f9943a89aa30c989aa659a3e02a9))
(br 90
(br 118
(k 6 10 0x2cc15c8f3c6ba9f13d3c62e8125643c3d8b367cacce25ceb13f75a66879554c5ef2927e4fcf79ebc53e950679524f99ca79587b28e2eb9)
(br 150
(k 7 11 0xb3478b325e4214e8b91359c65024c5527d07b1258ba5cbb45875132bb5988f1fe23cffae9029ac640bb59c851e40c953e710a3baccf1323991f3526847b3c1ed0b4c9955226a9913e548a947854a3d324d59c04579464b97633c972ed174587d2342ece799a05214d53e10143d2b3dccd52b9)
(k 7 12 0x2372b1d67ba369f11329d022668d846a3c819fa7ce219f2b2369f4ac649c93f33ceb12b4d959762c27d4fae42643f8e643984814a89aa04e227aeb2371703da550e574e33f46c044ad2a204952564aa7c4c91740aec479330f661bdd03019e9170a92559e3acac1ee424094d4a9530f1215995228d02bb0813c566276f110f0f8b85d91669b3ceb1e2b31034d95859a3c9e8f7a6bc4b990a7cfb25)))
(br 118
(k 7 10 0x2665b611cc13b9fd865a8f05dacec2f120a9584fbc48793e8508727c7b789d64a890598285d93ef124299c14fa14e5919e75a7c4ccb2bb428678f6590f689a24eb0d11e43d562665567f2b868758b39fcad0f78a54579462bca3408a3234519d61a4ad0d27299c148d0f645d46754f92d3c50523443917519d552186973ac95a2e2a49f9f917879ec45cf74fa8d2ab9)
(br 130
(br 74
(k 7 11 0x2ac7b21d2246e573d1455990e46c0421e362028799867dbd3390c34548af22c732a5d64b843a2c972369f88799aa4f62675d0e73dd3e95d3445e462a67e7592f0d5193f5344cd1b86c044382ba674d5599d0ab913f46e563e9170ffae93c3f9463d145758a38d9177b8a3999cc4ca66a99e867ccc0f651ccd533f28a54c6e1ac9)
(k 6 12 0x87484759122c82665995976a790c344fc8d91b2ae7e9991e8943c0446cf734ceb4292e5d9012ed5e3ac971564b9014e54e7b4584b67e8711f0f6a71d6e795977215493eb9))
(k 7 12 0x156438b328ceb470670ff46a9c53b9c61b3e424ce1633d1739d672b0859948d998b311a878dc043ad4628d171d657b9c5599e6795873cfc8b91b1b11b338087889799a369f94775a8d3eb90a925e478a73dbc4548abacc219fe67aa444c73979fea73dccd163c45981ce9a897fccc4cd533f518f11e2a38738bacc0867b2ccce8b9ce1fc8b1cc691ece767aa49aa621ce8a5162e73a8e36c9)))))))
(br 81
(br 141
(br 115
(br 114
(k 7 12 0x508fb4917a71187252e49285cb0cff278b52843eae6722928bc8c28495b3d34e621aa117a86a9ab94283fc35527b14d4688992a92c35920ff4f87527cb4a590a27c357226291c3552890e24a83ea84a6a56920fab52f64af92be2e525a38a6a7b2f1fe91d0c86a4b47b794d2f49fa8f0d42846a843eae67227b0543552eb)
(k 7 11 0xa93e44fa541fe9f3ae0a0fb257cad42ec226934cd2ac9909258b9f2cd04fcae75b264a4944f9350ae95649ee3212a38c95f2bd22626444d25a3a44409f2bb0ea48c8b92b259a27cc91d67cd1d7a2461d49f7c89290a45535d74727ea6a4615c92c9c8993c53523929cccd44b252b0d))
(br 139
(br 124
(k 7 10 0x27c4fad50518ae520262a0a4a5315b5ea8d1ca52ca97a82c93e5dd243ec956b2d07113e489ca7d147406969592af40b3056288d41602cd1ea6284ca7c3a92762d1cbba494713e994a8c513e95928cd1325164a950a11e52a49d3246b16030d)
(k 7 12 0xf519a9ece4234bd334e3012b62bb942a4bb8293d729011ec49602c3668324bb2a67b053344998630d930d9fa245e99a4049f2ecc98687b2ecc97a886a7cc32f45d95dcb311224f60272862a7b050f6f51764ac341c67b014685ec9462b968212a86a4486b248685e9c67b012725490d42b9587231054352a2559a5e89abdc2449580af4f6314204fab509578af53eb3))
(br 123
(k 6 9 0x2f40851ddcaeb5586297ab33ad3f470a91129f9a9013ad7a51c4a91b3929a75a6285262a972b0c629ea82a6a18ac990891325015e8b3cf445a34548bd42d049a9529c90a2a4bd3bb0dcb23)
(br 147
(br 79
(k 6 9 0x9929a9e9493e53596ad49a87f9f47fa35f2f5105a69669a88d7cb14af8bb97849a543bb168f0d26a4050d2cc92be68e4d4ff358a6a4a38be526bd)
(br 97
(k 6 8 0x4148299aa91d6335523ac92a02c53b8914054707f44b252b0d0eba3a5648e02bd0cd9c9251c486a565650486a5b23808b509586a4abd09586a02cd10d3bb168ef9)
(k 7 13 0x66bac80af48092a669eaf9095668f97a87abe44ac351a245015ec8c9c90d808cd2f50d648b319a6288d7abe48298a6697a1024acfc772ce1b0119a204958697a21ac52f4cd59b265e3e5fe7b14d7f8772343b8c94ac8e1a2027b5e82f4c5959013bbfc5e8bd256563145e99a713bd1df29320a668cd549471ec8d0ef2f8687aa344a91ac512acd7c8f912a38a44494e3011d63db257aab)))
(br 163
(k 7 9 0x1f2cd434e51cabd0e619c5734dd69f24689880af49c90a54b95d6ab0eb5ea1a2a5ca152cd10175af48c8a92f6021cc8562b950d3bb0c9a90172878a02bd272e518aa4a027718a1cb094152a396025775866a5b012529ab15f2ff)
(k 7 13 0x96a6ac53d4759562a586e5101628f95352b0d0bb55986cd09595842c65ca1c54d80af42ac811be1a82a6a18a5357a5499a7b30e0244cc37285499a8b0c512abd334f6b3649761fc15242af4f661c046197a54b94bb3bd5c5e9f22f4f9394bbb38a9458e519a729ec629ea5e9cb2318a669015e92127a96a9b0172baca2a6a255ea2f4cda4a02f91f225af9808bd1eaa972d5ceeff))))))
(br 146
(br 139
(br 120
(k 6 10 0x4b4ed1db3110d6296af918a66a4449aec13b51deeb5314fa868890ea4aae5da9f03cd5d2a3b5123b4c533566c9)
(br 134
(k 6 10 0xa112a94b245e89362859d5c59a84ea2cc5ebe5224f8c55d8aeac7495841e52b3164c9ca49765e923629cb2d)
(k 7 12 0x3eb94ed0e5618b34fad41c44f9f566bd05d9756a112c9285da668c93942cd2264a557a072b0cbab53b464b344aaf51e12ae50bab511250bb4cd15e7b891324a5b94e2bd39d145a85d93eb5394fa2ece511225ab1d24fa4aa7dda0794ba7d0127e516464bb957ab91f218a4a8fb3d192ed15d214e225c7bb1af67e3d458e7ebd13eed07d3b438af6460ae5f17ac39fb95ef29)))
(br 115
(k 7 11 0x9083892a3ea7d6613e7d7cad42467d5c83ad2a5a9747d848c916b292ac96ae626e53342cd238c828a9559c641f52309a389f8574a612956491309fc6509949f48cae5ca49cf912a42aacb980af41d69f9f41e67e855c875509571ca7b28eeb1d63ad0b2ce0272a84849312ce969f9090773f93b252a3ac205d6bb12724f3f449231133f4ab259a4b4599f2245d64b6475525b011094fd274ab257b0d)
(br 123
(k 7 12 0xc32ac216a92ce72f5186b509555b144a8b3186a93abb442dea4ac4ad73054250b4d56a2acf1629da9f1566185c9f45cbb6460c53daac315564b4ed5cb0e26e51565c87b2469fb0dca07349d3f4724ec30f6618e655972256729a68b238c84ba4e91406121669f24659cae16bd)
(br 147
(br 134
(k 7 10 0x4ab247b0c52f68ef90896495f3d8c52f5f2ab0b380884acd3f649012ec2f67ec955cbc379266486f5d8bd478914c46297af955c2c1f54244885a8ea13a8c58087b20b3f3e52f1f2759bc758a19fd1d220eaa12548964b0c628c5489a6122c55d93324cbd1927cb16129f)
(k 7 11 0x27c59af45ea04969ea7699a5ec2c17af94984043e9d56af91f2bd6183ead459af53e8f1da548829f4ed4f89f4057ab90c52d4ed4f8f989bc427dda174f513e2167913fbe95592ed4a89527d8a2569f9eceb12aa966848c643e617014257aab))
(br 83
(k 6 9 0x2130d2f4869e284862c34bd808812e5ca213292662544492acd9fc34f1649ec5e89fc352280894a1a956489fa04b9435cac3)
(br 75
(k 6 8 0x4341d68e80af42f6022e5ca7b21a2f42467f0da3a0223cb943447a1a1fd734921ac572b0c5e97278a6a1ca849f50d409191e2c33adda9f)
(br 163
(k 7 10 0x23255e12730de27ec939557130e58491917a66c243255266c367ec312917aab84bac4c93e395565e9192af09399331573f89884a54b31da66a04bd4d86296a5ec25d65721212a4257aab2f9334fc988c53367eab8989917285af5362135719b3f6182d4c52f4e65dc25d667)
(k 7 12 0x55cfc434f6404e532556af21286b0c32612eb1ca424728bd64aaec23945eb268a788ab245013945584d3db2464c4e1a4345caf42a4cd133aaaf44cce65499ac9869e27b0a93fb0c4c8a9668915e8959ca6495d334aaaccf57))))))))
(br 156
(br 139
(k 7 11 0x3fcf91f22548da282551b237f92d5cc14c5073205293fd2a284b93165a4a4ff246b9314fa242ff28b19404c546b942028157880c8cf97f8f910a4acc5e2cd16a3e87299298bfc98bc52a13f3d87d4ba7d72ed)
(br 140
(k 7 11 0xa77fa343c4ff66815d9aff11a7699aab3387fb3476a059224e48dee3adff051fecd1722acce3ad92ed95a54469ea51c90bfd355a8976287fa547889a9c4957fad47b8759aae5da9f12a1dab54facc5a94248c39e468da282e9da95235561ee18c8127dce7d24697bb572e5)
(br 137
(k 6 11 0xff3344a9727fc14f507bc8cff7ac8497a1673acc469ea3c58a12aab25ef13fd9af915612a50a53233d91a4a4b96184b572c310a46aae5e1f4a12e5ce08d80cc4236af230a146be5fee5)
(k 7 12 0xff3147fbd439cffa4ae47b8f7409273ddea27b273dd2a14749cf746a84c528e938268ae7b27ec37ba555624e7b30d722932108da4b95ff2320a2e5ea24f49598255565c967050952e60a76bde56314b90f162b341e2f71273dde27fcc52aed9094720a12b0166846aad8a7ac9df30b))))
(br 134
(br 66
(k 7 11 0x9f34c4fc24e515749d564c93e40499aaee53d8bb4049f3952f4d24227e4e459a63fced72cc4203334582f4ee95a44bb26b018493372c8c30d4e0b95ed1cea1bc4aa052217c954f853c9c9b157135d89ac4c918bd85c9c1ec6fb2a8a9ac26021ec9f12e0aa7b539cf3b44c7a98a25ce751ca75cb0dcb3f)
(br 76
(k 7 12 0x5da8e4ba4293d25131ea7d1164f89689f926427d54a34788f124e78d1cea14e85967278093e4fc998559faa4f10a79fa1215653cfcab2764a547f94e2b9211672d3791729e964b84b4ea3cacd760556492207b649dd4f3f4244f9672d93b14628ea24440aec91a7ec9a48912ecc9898aa9e27508599e7ec94a8912ec3bb254ecd)
(br 166
(k 7 10 0x1ca1472f8bb53b95928d05cc9caabd099a4e5d44899a7e93a7c64a4e7b0aa6f489294044b94f2149c4bb951ac512e12e9f296e50e7a5b2642284c9848598c26725347073918f6a725e662ac408df552e234d09998f9a3a7c558f61fc2963b3d8dea79f93384b264e95)
(br 46
(k 7 12 0xeaa120a7298a890c39fa4e9525a514809766483db25cb499f9f259072a5472a364625a8d7c864a348099214f4972a567e6f07c92e8d628c94ac246697a4a8c33a8c32f6021528d5d85c9533f2ac8d72891ccc254de0fe30c86952edcb3f64dd4649ea192a97285dc14f502f912c99fb951a3253524f056697a1f28d2258b61)
(k 7 12 0x2f44f9f40fa44c4c44c055248d72750c5394c92f9331933f8989fa62c93954e8d0fa4cc72a472d3c4c93a8896297a29d1317c80c2cf524ec905f72cc482c8c62be51a13e8d1ca3d51a3c52d192e53aaa448b343b9664fd3e4491ac51239683aa066a4b491a7e9162af46b61)))))
(br 114
(k 7 11 0x1492ac80bfca4ae42da7d5cc845b58a3fd0191c2432586204c94f43b5673317a628e32d949332ec5ea15560de9a8972ecb44fbb4bd21573190bb9ea522ce66113490f54b9d659d844b9767196876a5a5eae4174bd64aae7f132027a8c9449f226a713d57296864d845d0c99ea02769c68a2e54b15e61cfe5317)
(br 130
(k 7 11 0xb316af9242a49178088d174c94a90132454a349f1092ea54e60c9a4a8464bd49ea548bc0503450a9469274844f647454a8bb51c4fc9d8a3e59aab12a1f48bbb53eb91324fa5613b4ba7c255925dc8cb7bae42ff)
(br 122
(k 5 8 0xb33e47ca7e1fef993899a7e9749e324b45ccfe2e9f1199f82ec9d662ce2ec9)
(br 118
(k 6 10 0x4acc6430b17612b2964c5c5356a9f83c66a2e67ebd2423ade32b3a9762f49f9fe95648952f44b9d63fcf19a92ab516a4a92d4fd339aae53f19)
(k 7 12 0xbb26a409fe5ca7c42d52599f301071aa96a5c8ff1feb58090915752c90a5dfe27d72075ab9ec9778c6493961534855c8534c697267233adff019aaf44fe324a45daacc91f2ff848ab1f24f9195ebfcf19a893a2e3fd2e3fd129f2cc4fa023fcf148af65ac52424c62e2ed3145d137c85d992ff84807b38cd57af117aff8c884bfcb50b55e9f32d51602cd)))))))))
(br 76
(br 141
(br 102
(k 7 11 0x92abc9291267aec24e4a1273f48e0a39d171ce89316428b27a24c49c5e4a43cc984a54a91314a833916b5116bb62be412533b0c4aa4e56488af2a40aaa173a2c45ce745a55921133b98667cd52f12655d1c2bd271787867d4c91a272f1264954522e46e73e5770d)
(br 122
(br 124
(k 7 10 0xff167171a69f0ff988a996a6a8bc3c4890e47cce5364f390a9968499fc54a2cea2a4b3488a916a48d529b10eb3152c3338b330d3e09f19e72b525aa969d1c4d61a3fc918439962e7fcb56a51d1713ea9a26ff29238c8d1abb)
(k 7 11 0x4bcff12627d871722e2148b2a61a2a672435925dc8c7b8ff87897a473f27e7d548f734d3e11a96c3c9f8b844e5f0f49c4c61e4fc5e1a7b09c8d3a3c167a1869f9a887cbcff177239094727e89854d1d872f1925dc8e1a192930ea6493ec3096a7b5391aee2e6d054e72f749c244bb4fd1e0a12726bdcbb91893ce412287699494b454c34cf470612a5279e92786b265e2a49127c30c9f9eb243eaee2eb3))
(br 98
(k 7 10 0x101918ab90a2c4590f4056a4e48555a549f07b3ac21e032313ec34283fc9d5644c39d17235dc34235562468d435162356a24c91a34a28e74593f0d5dbe43e9173dd274065a8684b65e675a8ab2027c97443a2f0d459171f28692d436432f16b54cce9f24d76b3)
(br 90
(k 7 10 0x1274f9773d28e938b35d8a3a4e19d77497ccb44f8b316669a7e7a9522e27cbb598bb13e5dd35f23dce745c5dacc8b8599866d9aa7ce243c5998610f4769a7d2b25048d87171a64f9263d917918c326d67059e94728e91a5eb3186439fe9789b918619a6499941fd8629687699664da3be65b01)
(br 130
(k 7 11 0x27228e7ba7cc94289f24ec9928b31fc9c9b455a16034d0679c9923f95e0fa36b24919664dc05533d1474043d986c95484d8f6498a699d2755c049f42c347c93e3e5765352a27c952a67a3e41bd2332aa60227c61cac2155639d1345d1c3ad2342953011127c90191aee1a8d)
(k 6 11 0x2c48b136a9152b316690a4a9aa8a2cccf2b15215643a850b010cf30e6a30e5e0c324c679aa168e24cc38bc3c9f0f145867cbd2345c67b9d52c9))))))
(br 146
(br 134
(br 102
(k 7 11 0x1233ac30cc54b9d69113128eeb5583faac931427b678a13c5864c4cf2429899eab19e12e5eccf479fb0e5e2bcacb0e2f0f0fe579161168907f22d2a7b9f9339188b67b2467a468b86348ccf97a163ad2373885c5c3392e43cbc4990991b9d16bb)
(br 98
(k 7 10 0x186879fc738e71ceb3a5887a850a8b0ab10a3fb0e4e247010fe4590b4773bac1865d808c38793e0bac3538751e566970a129239ea2550eb509934512f918e775cb50245ce72ad16224f94f87909b73a2f4524e8b94c4b50225a973a9613c91239c3a8de338f24d4dcbd66bb)
(br 74
(k 7 10 0x19e3aa022a4f16486799cc999a2c3395545880aa67e20285738e730c9f93bac8b9ce33933186499672780abc22d560ce64aac9f09f42b0c7888b30d52cf9a8672bc57aac4399e8b0fe57b0e5e18ccf24c42b0e2f0f)
(k 7 10 0x1fc4993e971524bc9799d664f8585e23c8d459994da216a92cc319669f2aaec678773d867c3caf25e8593ebb13e85a5d425492f51c9745d66750eb9593349ceb4f827c9f9eca622e2626d3f3acc6a187826d160be634fa857685))))
(br 120
(k 7 11 0xed07d76aa49dc84f91215a867cd59a4ac4fa720da9fb0cd418e5f2176c3c3e96a59464a5457b0c8b14225ccf22502bb668cf2c66344c2bd275de1e64a4c439618989344d2e67aec9889f4ed9ed311321d775dacddb17)
(br 85
(k 6 10 0x8b2bc8508515c433393e6d1ee8790af515244833c3c4fbdd3642c75a7c75b2485854bacaf10a5499ea70f4abb49e8b31772196b1454849e570b42475b2444cce0f6679d667a9c3d2acd)
(br 71
(k 7 12 0xba36825e5f492a5173e4167175dd4cfaf519e759662ce2e4ac61c5cb33e68e9a86199f172a480acc4e4bb406a62ee9af92e8c32564050f9aa7c848c334e4ef91272ed661764fc9da627d872f16661c5c28e6727c4bd0ebb4065a4bd175361f5336ad44fd170cf5d9a625dd75354857c5c9f176b33a88bce464aa52aed12a44d055489f8bb76d4e2ecd)
(k 7 14 0x3e4bb0912b404bb3165a6687bacddb0b16a9699a24c57acc3899e59aeddb170c33165a484b6bac4393e4b89f9f95e2cc9f5dc7c7c966335d6e78285da431f0b59699ae78582ed672d17721898ed334898f23b67e971923b672af10e8995e1c4c533489bb65abb8b844d9ef515e758a989bb61f53)))))
(br 134
(br 93
(k 7 12 0x247495152708b91ac32d247210659083696675214087bbc167e7d11612e43c856665a486d22c45ace2648d4eed123121829b48b18e922128121655a2e2653b340c72396891d244bc0491a9d139f889a24974593e44d3513f2710f097c81d46f1e46726a6c4592d4092d244ea21c573c97c318de438871f99566c5)
(br 69
(k 6 9 0x13f21e634ccb31224f8c54cd9228eb7d0d3387d24598cd4ccf13a855643336488750d3387a544cd2a4fcf948c972cd8b0114748a023c5924043d956c9064a029554acc97998a91dc8725e1f13)
(k 7 13 0x2a484a14cd14733d0e25484a154ec31523348518c4354d1310a54ccd5626a40a1414f3f7aaa58667202898a761855c4c0a79fbd5524ab0e1e7f09f4054b2de3d68e67c3e5a848a9244589530f27c40a8e2061ea79f9130eaed0969d68e80b15669715239ca7668e74a8a910199a54cd55853a0323324cd20287a558625566af)))
(br 122
(k 6 12 0x9759ccd3fa4855c9df3231493389734d3f2124e12d59c9cf19f8599a7277cc2c7c89ccfc49e72b396c4c3c51664c5c988ff3b6421eccf1fe972a669be414e7b23e7e7caa65b0f)
(br 118
(k 5 9 0x27a247333ac50d1475a3c699d6ffa4c1422cb334d1e7f8a19a6f13fe6321)
(br 102
(k 5 6 0x105424256620bb45aad8b2108999d0f4a818d76ff1d68788b5daad8af9)
(k 7 11 0x9f1027fbe444d527c85d5989faa491be4a9acd0209a9f0459775591be5ff010459d68525ca6a5abb24e4b8f92d5773d5092316644cb3479ff2d22e48d0b5491348df28d8088b2bcd33ac2ac579a6ffa48eb80d34326664055e698ff93cf52b0520a4167a2ec2ed67019683ac9caccce73a2c7caed563ad351d64b9772113d5dbe5fec5)))))))
(br 141
(br 66
(br 134
(br 145
(k 7 11 0xe7116498b917b254d87326cab1524d926255573f39d2347092a844d8ab21ce71ed42b9a6a92e50cf2ad4223552194a11564d17d622ac872c4e7928679cea110e73a6c58a4c97a8e93aad72bb0ab1428797a624fe4a2ac679561dcf643a869b01)
(br 139
(k 5 7 0x10ed309558a4c498a93fb0c548c35093e2a469a7d7617672ac527310d330d425493ecf)
(br 115
(k 6 8 0x10227cbb49d0c618b949cfc61931535ca5dcbc24e564f8679cc935dcd4495861874d44925679d747)
(k 7 12 0x57c5592747202177494ac58c968ecf04a95c9f0f675a1cc3162cf87824e564fb0e4e30c44d5627cb14986528433a25873f0a98992a48962255864fbac4f98658b3e8f3513628eab4d62621da61fc3f94933d1d862ed471cc4fb4c3f850a268ec3a685da1c89aac5d93f27988814d44393639a2661d1d9f2f))))
(br 94
(k 7 12 0xab18a5ca02e509893175a54b9788eb13ec584839d729b16d388675c92aab093224e24aa7e333509b13e9330c30cceab9f87344c43d4c0ca9b11948a566ac313ee745cf639ca908b96d869f28e939ee11639b95ceab44830e8eab27ce775880bdc4db9e4725)
(br 102
(k 6 8 0x17617664c14496470145a84ab07b30d4233d194954d12564c849592b339222aea39ef1964cd55695)
(br 166
(br 114
(k 6 12 0x62a7c7a8939ee7b22430cb282a627a9b52a1ff212552511b0162879505051b572ab1721ef054aac448e0a25e6f0f6ff48e022466f1ec24ad3a38d393a7c48eaea385119dfe50d2393aac92b9cdaa1)
(k 7 11 0xce5dae449ad455b14558c5879920649b556c51265c9621ce731ecc35087b33c498c9399866d55c1656950da284959a87d1c44d5249a90325404399261ccd31eec324cda9582858e33356282ba85ea9f))
(k 6 10 0x934fc5c24d3ec539433cc324e565d8eb4fd3e13eeb72c144ac3fc935d93f21242eb0a93950e90cfe0a24227e631707b30e5e30e8e24cc38bdb5ea8d)))))
(br 102
(br 89
(k 6 9 0x1d4a2a6a92b250118649ad4618388f751cdb0519556910ce4152219f0d64882b3e02a91926199e3265e57d2f938cf7b90d4d4f9a3880ce464c962e95)
(k 7 13 0x8ba8467a2e73c943259e950a12a4f93adfe439313e464badce3d864a02a9679cc33d42192e71eecf548292c9869f3050e250cd43266a9555c4c202b5409f20718799280abd7a2acb5075405f2af4aa4c1017c97a91122955590d45d422028692a6d1174097a89087a034d4abe55ec3))
(br 94
(k 7 12 0x59a2c619669122e73992af135435254f83db4cb12ac9a9ca92acd2234c4d53e49acd6a3fcf9404c91fed3126b325649602c357c9c3dce72269a2c445e02af27e623944ac34939ce40472a02938b84aac49fa3c95f221c51d013252b1722e24b53a39ee9f13526b5f4be4e8b8b52568ec3599cc25e9586887a4e7ba2e7b0e20e3174aace6af10e58093586869c050d7c86d2ac3e4e657c5e4aa9)
(br 90
(br 166
(k 7 11 0x24f0595a547a83699ebb9290f4abe44a8ce5dacc3c92a494a3a4b4908b82a4b2b1cf2124af93e8eb1eaf9468d31a624e951ccd461a4a5ca044aa4cad92a5cbfcda9f0811b53e4bcff7a83fcda9f5c89f1fe7b0577f92739d266d5087ca346d07361974185a63986d49bfd2ae5)
(br 150
(k 6 9 0xa936d4c1b52661c5c1a661c9d3eeb0b928f194053e2c4a1292b940552cf021cbaa1a48817a8a3aa687808e7187171ea24cc334d0f4792be42e9262a43ea7d02b3)
(k 7 10 0x1191ee4e5ce30e2e09f54b3c1cd3e61acc24c9f5986743be68f250e24a87ccac5d9533f828394f73f1294e6daf97aa3433cc3598a92cc95496561528724cb31528bb3d7610ea928e2065eb31861b45d59c5e020c222ea3ce6921ff3936c1445cfa41493cd51712aad873678d330e7f4736c953e4d4409f40e6ff4f926285026d16254975cb3d)))
(br 114
(br 84
(k 5 8 0x5997451cbb0d086a7aa4c150e2cd927d0ff2ac7b898f921aeb3983e5fef51fea3a1da68d)
(k 7 12 0x12aab2327aa4a86882d1d2f11692d350d4aacc368730dabb4f839d8645897c4d4d5d9b556b925a34e9a3ac758686f39c29a73739ec5d87b9ed53398ff0a74769a7c5d9392ee26ab0fe4d9270e292c5d7645ca9a9ae739a4cda1273914d499cca3873979271f2677f8ada62738baed1aa124a2cdea51e1a0fe4588b26cf4174ff0d4a849986951177aaed1ab1))
(br 122
(k 7 10 0x4fc9cf70952a61e4fc5c5492a34d171a69f14745d4293142c39f83252a4bd730da69b44f9255891754845d474893eb11172ea4a869473dd27a6b252ab309f9695244cb12a51a22ea6c3d3909330cda2456254d1d2af9)
(br 130
(k 7 11 0x9ca02af19e7caecb12e42ee262930d4b5395c91334c2e9a68780aa413e54baccf0e617552b39e925868589667f0c358966911f259abc589665793e73a68b32bca696657c9c9e91b390d32ccbaa9a2824c9fa69cc30c9345e7a30c93a6ce4598e652459a2f3d9cb240deb39e843b3cab92aa4da95)
(k 6 11 0x22ea3d15350cf2ce5e7389333cb327e2e33cf9a3dd497a8e122c324c4999e4893e648cfa39cdce24d470da59b264f4d07cd7e4e7385993ef9a39313e4cf2ce2f25))))))))
(br 94
(br 75
(k 7 10 0x101226e50b972a031720218e1e43c1d4c69b34c259a6849ee93ace8f0b1664650d9691751c1b56657c9d094888147d091022e4db278097716747242175672f24252d668495380c7c2255f1772885a8f1703ccd52f26a76ddea74d129768b9a3cfe1ec3)
(br 87
(k 6 10 0xe52e4489349f9d4548a99f9942e61e1c4b972893809b43dd27192809cb1749885c9da61e4671b4733358689127618e52e9011cb1749be4398c9668c32542da4e4eb3)
(k 7 12 0x89d1d171f23e53e54926232e55246d2d49559c9c45ce611642a7c8ba16a92ad122e451d363998649a7ca918698916ab36c3c2a48555849a7cab0e67b1725587324d3e6da689f2ac27d0a27cda939f90944c89a4ee72024fc5c93c2d66f708ccfcf9a39ee24f2f42d6642444c3c85a76f71224250daf897c250b464db274f84fdca87a1c3690f44a7c7b9da4c4f9a3c2d52d3)))
(br 102
(k 7 12 0x202c340880a055e061c3ea678a05431708b75851d5645d4761d8c488eb40a1c4fccf32b25430d0cf21e75b0c9319e75b254230d5e282a99873f2447b33c86bad56951d63ad921173f3dc64bad9e43c3ae1f5306d879931355aa4619263c90140826c043ad273eb255245c3dd566799c1fe4ec94a83252a3de6b1912797c34a28c34b61a255e317176758559b64e7bc1522b3)
(br 118
(br 84
(k 6 9 0x9f7599e44a1459885b4c45d66bb439921a6a9bad3e2ec8ba7c44e7ec9679f4338872adca1fcb333c1765e34bad9295)
(k 7 11 0x93bacb3075408bb1ee759767d1766d4f89f2bc559866d1d65d9f5ca126af27d2ab91023688521e7ba4e8b9b53e49d0f2ec75a1e93a7c21ceb879495644fa1751939d61a45c1d49f78cfc9593e64c9c4b9d70f4a893aac9394787a7c34d0f2f1771772a844fc97a2c974a9763dd272553e24255d638baed660c34ba55cab1))
(br 90
(br 62
(k 7 11 0xbb167273dc4bc3c395863952a1a65da1d525d19e166bb0757cb4d0e588f70a68b2ec679cc87b0c0e44f7b976b3109599f2d34fd1c4586794d760ce72a5d864ac751d69f13ebb59a043a8b321e7334d3e45c93a2eb35d889bdd0f3e45dc5dca93)
(br 54
(k 7 11 0x1ca284eac3080cbd5219d2a871863e5a659890a1e93b4ca9873176b330ce243cf754d2a5c8e66a9f0c62ee2627c655983a91780887a7e8b9fdca9727d86810e5328e513e794a87c9d43992769a7c9393639b9487a4e8baed4293)
(k 7 10 0x2c49f0f23acb44398627c7559869a1c9f1d59f4719e59962394f61e4954fcd46790125c5db3d0219d2a548c3216750cf24e8ba4d42bb405f22a433a556645ce716654a1c4aa4c22e734a8710ae814bb0dca5d)))
(br 114
(k 7 11 0xbb97a8e8b9632d0e78c95e559723e52d44c3dc3d09589525d032d1e1e142750fe324ea7b186971923252ab39784b97621cc95495e5d12624d773f8bc3424e9559972549f45052d6193e12786a1f4308587b0d13558eb2ec631ccd31d617681a1a26ab13e7c9ce2ee262ed3639ca99771739a4d426d)
(k 7 12 0x1936f54c42859dbd53ae9745489f5c9f44f893b7aa62ad526d1e239d17579a64248b8b3a3bc67e758619fc2bd862bd6669c2c25d862c567472024fa4e4e2acc324c51d8649cfc9f8a1a6a2e7b0a161a5ceb878559533f33c216619fe4eb364c3422ea12a4da2449f3242cd228785764eb36497449d563a8cf2ad221273f5361e126d34f9b52a2cc6783de8e9129290aed667cac44393f3e53e64aa4faf5)))))))))))))))
(br 117
(br 134
(br 131
(br 97
(br 74
(br 163
(k 5 7 0x2bc32a2c0de75738849cc6faaa8c9fa368484baa6b127ea7328a32e54285)
(br 136
(k 4 6 0x4fe0b2b08fcee8a9389f0f637a467f55)
(k 7 13 0x12e48c7c7b264a310f50a3284a144888b2451e518b12aa8ca448ca7d0a6f23226f59958268c34d564a715e1e5d12b43e9a2864a2c44fd22959bc813d8959bd460a39fa449f2769ba7f2b10f69a050b2908643cb7cacba4dd3b13d5153fb78d353cac42cccdf0513242894a333f13f37d552228c854fc2c5892e2530f5488fa168b2bd1e518589430f04350a7d0aed)))
(br 98
(k 5 8 0x264a3142579462449959cdc4c9461034550c9446442ca52b1193392e57c74469e28ca4502a7)
(br 94
(k 6 10 0x1625ca5c4768a446aa5564aa91124fc555492ea70a74097249478bb4faa3109328d321c5ca2d521f4b95187d2253e4ac28f0fa9a564f99c21cb23393f3f12b32c254e85)
(br 102
(k 6 10 0x24a9f10a9ba4aa31274fd0aa713e408813e85192e9f20a8b1f56e1f54e9928a1d6aa22c459ecca52495d641d68ab744499a8a9f9be0aa920a20a4d4285d264859b88ed164a27d4ea1)
(k 7 10 0xba90aa4508855cd64959731126e53851a2c1ed5e519d64a27ea742454e4a1cd4e9f22d0a215620813aa8c92a2a468a33aa2d7245492a570508343c95c14f68d23a94951524ba22ca4ab2a89eca3929d4a482ca9c3d90e7e4150f45a1552ed)))))
(br 133
(br 118
(k 7 12 0x22cb324aa30a992851c94f24547b1323da54752344692ab115251af6aa8310a19459c9485509621d4a4a1441a4a7b54c74214a92f50651875215251433d842954af41a5414749aa89578af4c64fc8cccd1621c25c8b4c8f152d0e6529678af566ad08b1e62a92860a0c2e6e2a39383ca14c127e548f27b17292a2c172f18a8a4a1632554a8c164a630aa4b90a2b48545858a14993c982832ce669f)
(br 146
(k 7 11 0x12aa9116a12cc45ab428cb33c91d50821c6f18e674782828d0695aa822cca630e708757d2d5532acd5a9923a4455a1346339c52d4679a38ad28ca2c46aabd142608bd13251a54c13c83c943477385e95a50d14508f295aa93b51c60a560a9f)
(k 7 11 0x50d3b12b3f1164dc8e89590d0cc624e951554aaa4aa92a27c8ba2ab506514c50ea60916955985267e9bc752109f41955519055556727aea6445833a6c4aa2d3233441516853044c9e42c50a08b37aa4458deb34cd55061168310e37a548ad1c7f8df5548841b34993041847da4949319112aaff12f4741a1418c83429322cd82954f8a2a325d3fc429724652aa2c447fd555b33)))
(br 115
(br 146
(k 6 10 0x2b44f942568214ea33d1ce54d8488a172adc4aa7ce75323aa3947a589f2f4ad396a62f48115a72d645e9cab719a569455e8b9d352b479da8c728996280f3474aa8d7a2126111e43d2c88bc55ab3)
(br 132
(k 6 10 0x832ce3f3b4a43292a4dd298a84fa0c94a3aa342af411a39d34b39d8b30a31cd1b4d9b831cdd0a58b948c842a0e3e2163aad)
(k 7 10 0x12b0ff3b09594a57471314843fd150628f2147d660a32cc83a3c8466a0a428b362c74117474a9662b55128e8b41caeba990f612a42a7c4898a27d0b5307d0b190a16a6e53989da2c516b2515ff2b0ad2168b43418950cd8e95a4acfc4a51d9da2c2366226e9da363ae517a5688d72de546a7)))
(br 127
(br 153
(br 79
(k 7 11 0x1ec8315a7292a7305098273729342161214285729826328a2662a484a717a834285099a85264c14a885305ca7910a4c982394569d449ee2a298285a4842af4cd2b4569cd4e304669ec3350a56982734a8cd07922d7a58a1499242ad41d543064e07d549824a97263889551326098e4305)
(k 7 10 0xaaab450936284a946b944886b1cc4a98d5a12a134795554e7b0c1216429b72d4c5b94d10a608cd530b7235824298d362aab12b4568a94c98d0615e632ca39495a69e43352b55223053dcac7295a1332116e4c9a4569ec8a932b122a9485990a36aa04cd2555a3c860a8b))
(br 132
(k 6 11 0x8d2f4b1458bd2553e1168356c7c318e6116b127d073b14731cdc459062553f291554a895398236aaad2422f4b1a2a1506030a54639ba347352c94a15472b)
(k 7 11 0x236569d9ac90a534716b1554aa6f533193712b55518cd23eaea54ad41a644c515a181e6c7451cc5e8f65151aa39581cb6b93d0d3e0b70f257358938f28d204ce554ad242e53da8c22d5a48527728b19584a95b274f9cea6a713b41882a0c82aaaa74de5613e1628572cc44fca62a27c9593f5113ec104aa7c27e924a89f53d4ce61628513ead41b964eed)))
(br 91
(br 83
(k 7 13 0x9f13e85152cd12245b144f93b45ab4428851f448994989e44293192a863a888812aa8ca44aea2a859db943c922245162044ad0a48b946295a9090e8b15a4ac3ccc5290fb2149d0a9f39d0c19a8b488428e6cd4f88b568852a4ad07b42c1427ce645cedcb3310a62a0a4893b19a5e88b62d4e3a05da99f48ea76486a68572a8c2d71d0a18ed4dcad3)
(br 153
(k 7 10 0x1729b11626c970d2589728ba39d44d82b9f56620aaac951654c7b628b326d7a9110e4ecf6554b945ab4aa87d2b5222767b5087d1e485445054db940f260d1e22729050399350a488fae5a48a10e6792a61daa139d54668ed56bc505928ed1f47887d82a2d729f)
(br 146
(k 7 11 0x95dcc4fe8e3949fc1cec27cb2a3a7f9d89fa7c1fc509e68a183550fe79a58a9334f19fdce8eb323ad311621e8b218b328c698e6609f43952e532b89923a4faf42863ac5142e52b4d607d59a444c942c5146bd07d54942e51a6599323c516ad3f94549d3f2a3370a92ccea5693f0e6794f83e8f2970ca50a15cb4b15256842b0536508a92b472a84e70f0ea4f88b56bc5db53)
(k 7 11 0x8ecec56ae48295a4dd8a18ab3b5a642f8e595885166c516250b966e31652394518c52b4e559cde77090e527e860728cab39dc75291466083dd4dcb27a489b04792ee539d4c3a91d4ad5a2a4a172ace6e22c3a8791d62a1426d1d4a39f5cb530fa51cea72a8d72ed))))
(br 79
(br 163
(br 118
(k 6 10 0x3cb048520a78a2c235824295524b0524af12e516631ca3956239553508a1a566324a95d555a23485609cc49442667555688b42479429828315a60acc948791153e9124ad54a2c143cbc656a3)
(k 7 10 0xe54950515a1cca30f28342933266853962282dc484a4a4c93349439a9c1beae84a0d0a24a53c455b450e54248494e735690518c3ca12830de92899b954e849cd0a079aa87978a0b25425469511a5548d568398f3250999bc73aa92182d752a0de8313352d05539cd0ac1))
(br 157
(k 7 10 0xf2994945192a28d322548d609bca594e99c443064a494d612b0917a72c963e334bd2344650a60b94811cb11998853043052a669cd4f610a7668a74a853a55824950924a6b518991832521299a556691)
(k 7 11 0x41419a6b929059994e8107d1e2ad1324d8e626566952e6663941e4c14a95a7353c4449c939619fc94d612aad07995a4e94a154e2c24dc9442a544b95a60ae49486b1167d26e4a26d2a20aa91e4ad30572430fa4a90a56982732ce66ed)))
(k 0 0 0x0)))))))
(br 136
(br 127
(br 153
(k 7 12 0x132a91225b9322dc993ca7cad16e27d0abd0a6256a925cc109f4054e793da5421cf65b84fa9d825ad5ae510a2160227c8b568439ecb72b5cad309f5e8458c65dd1535568a708d5dab5cb2d05c50a4da789f3968609f235826714e7b2de5705)
(k 7 9 0xb925642a32564b53e8312d4850b519434183965b3b2432baea2c2b602116ad41895c84a190613ec151c9d2a991679d82564e7b12a8d95873133270575b8994b472a0b2151caea60975e89966cb427ce541c9e86a7))
(br 115
(k 7 11 0x1332744c20e4e49e02e511f49d060eaa31313aa668e1ecc30ea99959ca09991cfd27808a320a27c4fcade32530d729514622d56538a34f9272432b548a3c944b521a3c15320834c91349d1b51d1d2b4ab3425491328892465a44d4e51459cb53248d454b5162268b28647e8a4a8aacb6269929c2ad463f9438f92d89c95e2ad)
(br 143
(k 7 14 0xaa9724acfcaac9caa8ca2ccd3568a92b50623c919ed734506790f2522d522351b22d564ccd34f8d329a9fc8d4e1a72530d1e23446832c94aab0d529529a0c74b4fe4a9a8d34feaabd3d8a2a3532495351564fccca2da44cdcaa2a355b0105e925568774fc8b42c75561d4b93344192b3da559e12f3b26aa2ccc23d2ab315ad34f8a2af489ab4aaa8e951475552a99127aa8b9a2bb616f1)
(br 147
(br 120
(k 7 11 0x1552a85cd44554b244b4cea42aa45393e44c6193ea72c32548b3442a2625c9f5c89f13e9fa154ebd14755851cad9e556160f27b18c999cc42a0cb3079a399e85a8d3e9509929c6994f1d5b9562ac4fd4eb73d85590e4abb48992a99858448ed3ec94a2972929d410cc228cb2951da928d353a153ead)
(br 130
(k 7 10 0x1867727c61acc53899a9c834f91a0e53da9c1cd4e9f4ab042ad1a2ad2a1d48d182954fae4438d34f843a34439eca3a7c538e542b0d064044fadc42b4ca6b9666a9080aa49f468c327d9a0a34fb052a99)
(k 7 11 0x1d5734509f60c9427cf29513e27d5ad313f27ca9254f628d7a2a44fab5a75515a33c969a70b418669e456b4c56b96662b4bd0793da545596e34d3e5b2460f27b2dc53a987789a1d4e122cd2aa51af4a5aaa47946956195d46d5111a27cb396ab53301)))
(k 5 8 0x113152e5132cd048d0aa726602ad2463b9012b50e53a545189f3c666618ad30e464162747)))))
(br 146
(br 91
(br 135
(k 7 10 0x1354fc573d97531499348c561c8c8e8e62850a284856781e4ee855e88b30c7762828f438ea85cb090c362854626ad8e89aaa4525428508522ea6ad76bc454850953433d93e6189f264a96691d30d8b05)
(br 147
(k 7 10 0x30d022c29126566c518b350799b8652f6ab1d0a3cb55a0daa123aa3a027962be48e8854f816747b0a459a2458a0ff3b0f927ce659d1c2247fa5c755af10ea4f91d27c8093ea90fe55966ac8b3b0a459a1b43a8b340a6428e56890c33b96159a458b05)
(k 7 11 0x4ad431455563b2315b130a9669ca33491a14a956cfca3a027c96529b318e8cd395861d4314ee9119a5ec0450b942f6aa2b6ba94ab228aacaf4acb14558e6ad84dfc3c9f33191cdc728cd285860facd474e55188b2f4cd13650b954515a244991caa1a68a117aa39b9fe4629c53d5c26cb322d8a6688b56d1e26e7)))
(br 115
(br 86
(k 7 13 0xbb22c7f5344194659cec28cee459671d25b0b24e28659c7e1247d1b123277c94585d6412a4890a8322c4a8ea42a8d7a0ee4aa0c5d8eeb319a46de28b4c88b0faa34f85190659c9c78c6c339470b16684c4d57470c248909aacd41474b2157a22d452550e25a3d9fcbb0c266a2d3323)
(br 76
(k 6 9 0xa31672b27c938b328e1622ca391c043c92722c918295330c254f21fc8b50c8c458f2b3808a9a4681081968f2b35db148e8b2a0c8da8c98c768e23a5ddac93a3695d64a19068997951d1e0acd)
(k 7 10 0x2f427a544aa468e72aac5ea7c27d2b396c2396b2a10af0599e60272aad8a27caf39572216531cb4344c8f91d669014ad2ac350a3c4747d1d542203053c41345d809ca1bceaa14a840a84956685852a45485849e52d4755510a4aa4e85c057aa3)))
(br 103
(br 86
(k 6 10 0x1ecf942c3d93e213374b5f249c69cde175913e2ab098e89fd545d8e72d7cd1c8783290b09aacd4438bb4c93f13250c263a85c8ced)
(k 7 12 0xa48a3789f482ae44f8ea51a84116a12990651a64c107b2471d50b940fb055185330c7722c809163baac9f13e8e93761a3c40502a35089f2631d4d532cd21e53891a1e995485494633a64c103b91e3d9169954996aa1872326f0b27e9bbe54228f0f4049f0a94048393a3ca31465393ec1828ed2573b1634fa561069987cd45593e20d3251d1de295))
(br 133
(br 147
(k 7 11 0x2932d304ae982aa8a3629bc618318ee3f4c90143896a8aa8c05022843ba8c4052a31532b319a9f37dac1428f28c99808a32659a4058a2a6899668727d5b591554152d4c859cb55a1054aacc9f6094747146284a91424fa64aaa96a307f28c86ada889f13ead69982ed)
(k 7 13 0x56bb68b550975cd2c2b68f2d04d1153398c794c98218c79518ed0cd5597aa32a299aa8c521451d444c982ed5da3a0ee6507732a1c48aaca8af55a15a47946ab21c2b3456287732a64479325686f51a44d325a428489032d51af60337))
(br 97
(k 7 12 0x82aa482a7c9ba4ea3a844a84066e93a455624e95102af2ad8a2149f5c90f145334ed35c9c6693b4a9db1f50a3ca3848b14aaaf4a38a8c14ae4fcaacacde959182458b47276a3a864ea311b808a3958919de3e51c870fea7879054fd1b93847d27809274de3a8788b2168e28c9791a844d64f056284c63b474d45653593c159a99)
(br 79
(k 7 11 0xacc14aaa0a78cd41a660c855182bb45389533485408acdccde555053c66b3b0a198c66a0cb34c92d5543986159bc55a0b31cd2b056086f3b445534aa9e2b32ed474714e20272d8469d664e25c47c9eaa2c327788554f14aa64c1039d56863c52d28755418f12863b8fb5559ab68f1f102414f19a8a72ecf1768732d61099a9db6b569828da0c1847318d5a304a4a428582d0e8f0f)
(br 85
(br 147
(k 7 11 0x101395029a94976ddc6f11d5563e3facc8995156487a3a23c5999e0272a043c6a33523a5d95a72bb6ee4046090b053e4788ada8cd50f531da264bca160a28c4abc44a90b05348569462cd33515263b47)
(k 7 12 0xf28ed1c57612a89295444dccd15a98ad0ef094c63a2b5f3230999a9373f8775d882a6b1323a949da544f19a94d4e0fe5d9dcbbace8708b56857a9a3aa791815d2a530bd4d8671e2874a9848b0a622a3a770a70834a95cc21fca718a4a99ea621442b1431906cd3ba64c111350ea6424d28eab68f0f15a809e20bb3b8ad0ef7780c8cf655c52d5b4715a4c885919de3a55501176c52f43bab5f31f))
(k 7 11 0x3e5460c26712aa71dc8e9f3374c8309955512f2d0ad4b8a92554e314ed0972a4caad3ba64244af2a4ee4b94e15a769dc76a5c2a4952ba9d330f3d83baa6a10772554e43d4214e0f63d809069554a646292a31487a554ec11769f8c645829cfd2a14239976770a13db96120ef1f7cab50f23))))))))
(br 141
(br 132
(br 66
(k 7 10 0x43c5b8b7b5a8f37083a3851b0cab9b9010a3285cb375bcec51d862dc61d1ca39de1e67cd48093f4d61e2c48d2dcc31563956e4f1ca80cfc284a32ae3a2aca1619de6f2326e2b2a2cdc395472869aa2a564628c28ea35e95a47d3e83056984a3a28a33969a959d85a68ebd226a3ab66ae7)
(k 7 10 0x31427d2ac118a9913e39441cd5cead0a3ab444d5a7298ab78789aab45b8a361b145b9462869a56b944395661a566e14d50b95ce7323e2dd454d42354628d2a72d3446a666e2449f0a12668e4fa54a6b95cf15))
(br 97
(br 66
(k 6 9 0x2ac9928427d0628d72bd3145b90b2e4959392b73887a542c4a9a4ab2e505096f4956522774ae6f05)
(k 7 15 0x95406c22569b271022566a4acde51c489bcef370916687d5e8a3a452a72b9c1f4b172839450cadce12c6f234734566e4ace593d344566e395ce202a32464e5d4a93712a26f0b2031f509741230b8fa044892b43d2b3562828cba912544dcbaa166a3c5247d54937244a16289120aa966adc4549b9373b90143aa4518ff27256e74a873c5451c9d8a13743e6b0520a9abc59a99))
(br 153
(k 6 10 0x854159f572266089512a8578d1c0334ee85a3c155613655a1420c7755936999189b2acc11014d90631566334853ba64ad85cdc72839536911f455a666eb7)
(br 76
(k 7 12 0x93d4ccf4ec93a6f0b0cf42d4659859be451c04f289d1c4192a9b90f8288d03baad8a794fe03231f244e0a3e50191adc2564e4d451dce95549614c4b70a3a8ceb2d668a2a462a61e950ab21cb7428832aca32ce4ec58084dcde558914396e06f46c75ce7f145809ce4066f0b1465987c9633589d1e0a28f1313e83106ad08787a55e36b)
(k 6 9 0x246cf123679dc678cd2b48533d1c898e567adc3d8428f3472b61651ce52b59e3e50524f0b51d3e13e66c156e7d)))))
(br 96
(br 171
(br 127
(k 7 12 0x4ed330bb27d0a09122cd421d22651331da155a49c58c8c1f4854d8894fccdca3e5331769962d24488558732151a77569332669b28dca13c2b90f5313228c9b4698d773710a2ac4b4da9f72ae447d0f4592743d324dd292df2347e1218c569dc20ab13390e8b136414f639a7e6695)
(k 7 10 0x33ddaa3c7c9d86116e6da5853cec94d1c69b3d0b0f0ab11d3ba9d0a0e6872345590e8b5688710653a6e77628ad43c56a3446a1eb14ac8c91843957499a8a5c3d2b47c5194e3d90943c8ca794f274a813253a061eab0a393adc5151a4a90f2ba93a0c43aed332362be4046aeea33791876aee1e27c28d2a9911aed18a27ca30ce518e67b4aa9e4f05))
(br 161
(br 118
(k 6 10 0xab21c9f5693746954aa8ada299422643050fa24eab24e9f44893c84252ab7fcdd1ae50e54d8875694921e5b8ee45c4c3ba0d5617c93a0d3e246770ee4593eff13e44c154e85)
(br 132
(k 6 9 0x8f94f3b10f4f90f55d1c2554e51ca714ec5558a711653b141cd167ca1e9543c8c87adc1de6e10a8b03bcd50a9f5384c8915391a776283e50e5893f551354fc644de3294a352aff)
(k 7 11 0xcaa714e43c438795bc9d32c529e53a4e950852550f4585dc3c5858a4ac9d3228f210774cb148790e1f28121c93a1e7b679274fa554f05085575160c628ceec513e878a393a55321dc5bcac8b172067399852a9f998589323dcad0f13339a7c3b840adc7b95b142acee21d1612a734fab44a5025592b49d293d89522d6212a734fb954eff)))
(br 74
(k 7 10 0x14e51e3e1663dccc53be64e9f0a334e4e2672782b3c29d0e28d1a10a39a4e67588f611ab184c8ca3c2c5788711e8d569334f84f9cc54ce65311633895c14799992b399ed4e27694a57474dca7082aaa9f4cc9d46ff)
(k 7 9 0x2668d0539054f965da851725384de128d2a93514f233b49b97222c39a7d4eff42ab429d0a2aca75c85593353a1429d0ab913e5392246ab5fee51224691620d3723425648ace4e2cd77054c84cc1417639d4d2b40839a443ca64853bbfd4ec5))))
(br 91
(br 166
(br 86
(k 6 8 0x25629e3293a44b489991a4e0fe99a295445b142132348b944594e4dca7768b929e8612b31bfe660635094f090b98ca2e4648d331f48b21e95a4eed0d29fa9da685)
(br 98
(k 6 9 0xa711653a141ca855388561a84405860e661a0482927789dc9f9ca8553a443c82166e82cac61c3cce4888a90b2b48e0299)
(k 7 12 0x27d0f14393a5687c141a6a1a9e4e2a4592865622cd32c4424e6619294ada6a187a145c87f5082474982964b1246266a77f850d4e61c85274ce0ab91271a699cad4e073cdd3f3fc8e122932776a850ae5081244aa202812444894e5c9f62a24e49e669192b51a9c14679539f499a1e80ae50abd)))
(br 86
(k 6 9 0xee9125c4891e731fe3b64e12f093b43ba666e5f1164d61223a9aa15db131da45ae4225522ac7b0e69f4283b9ca73488f13fd16a7)
(br 76
(k 5 7 0x7524e8788b89a148284bb0c1de6ea322d12cd11349e3a95855a047722e1ec5)
(br 66
(k 6 10 0x1ff331728b21e2f8e59b9335cb0c8e890a4ee58290f22ce57fa9c879132430f4590f699ca5e89f5885163a4f9e53f34c878639bb9542ed0a35a57a30ca7628899294754e7711d9bb954309)
(k 7 11 0x5e94f1d3943b63b131caff0ed5c87922d4f0f075415524557a0a8c163a87aa59a212a129d8a12eb972891123130a766c74163372e5fee514222c9153c3eea5d25651c93b9462c3e921db0f8992b19a62c3c334c587a1d4f61)))))
(br 118
(k 7 11 0x8fa1e4fd1c58a3a8fcec338ee538851de6e176770ee45a9cf62148b43c8c28e950778fa4e8555bc49bc2c8489b93c7722eaa42cc64dc9b94f4511642c263e1554a94f099582548f29d0b350611cd2a4d50b098c841a7c42b964eff)
(br 127
(k 7 11 0xe78ca0ca3885a0e8a9690b43d2daea2c9b88b4a86710b4bcb48fa168b41a64939195152d24f5daa8af4b5ce49c91a4f4508ba2cb6d6a716b5553e4589f42cc69386398ccc9992b4cd1f51c8cd344fa1d0628f2b08daac7c10e8b8fc652a46421cee234874593f5510ae7538319593bc7e6f09)
(k 7 12 0x8fa4e8eaac47ed68e8a70ee99a3b9c73933514c52e83bcce8f0b020e5b4718a4ac8cb4a7e96cd53228f0f4588b49c4a98a44c54c7e6a256473f1499acb54ef923e26e53c7e760a7256aa26a831ce1e9f0bb87aae8e10653aec8544dce47c214bba38489764299ca71de6eab10a5d8c6458ee8704f418835785e91a83428e5254bd51841b94775db9e4709)))))))))
(br 131
(br 114
(br 127
(br 144
(k 7 9 0x428fab913e518431a631d1d16ad12a17a46a8d8a2569ba0ca3a8c318f646b4d5b0917227d5ab18c551862a3413e58d5541569cea6a70bd4489b27d72524a6cc43051b550f73d4a89b17a1ed1aa7628256aa7b18ca088518273aaa7caaa2d5b33)
(br 138
(k 7 11 0x9da873126212b434f85e91b31a9a9c2e82c5425ca2cda11653a84c546853a84c50c656d3eb93ed04a6a7a9b8a0895aecf65f091421f43eaf53e2f49ea85160714893142a7c3d931739555e9728bae8a92549f2aa9b136254b94f9f41e4f61747d39a9c80941b08a09f4a19ea6223480af6aa8ba9ccc3891a4a83191f395057228c4593b519c4a9a3c4dea67912a27d7226e855098e62ed)
(br 136
(k 6 8 0x9994ebd0b529cae9cf3346a5429c73cceba7d14d266874684d2ba715a809a8d99d3493d557b0125e99899d36565163e1173329c5754da5ad66228f2f12a4191f38ad427e4ea7426aaad)
(k 7 10 0x2d422c9f1424f94b95ce69b330a13689f42899a1d5a29b3334d1b411535a856cf6831b0b911aa11f6821f454ccc4a8fa1cd4247ad67b0510aa694d21d5a3b462a34bd1164b8aa9ec6339ab68a2c49f59c39cae7a12b39cf63709))))
(br 115
(br 92
(k 5 7 0x29b1f07d8dc149983ea9d335bc6423c851f6822f47d53c845187da084f9cc9b28d6e28d7b25)
(br 141
(k 7 10 0x12b1509f3990645547251062849f39892c5547090c92854628cb79cc50aa56a28ca4a86131d1624f5524f5422543dce56b050b510639a7c5ea8c8aaa4fa6285f03dadcc9a69344388b51c95424655b41)
(br 71
(k 6 9 0x12f16e405373784566eb7324fb4120a8e90112a89cc622b51462de8fd2d66899110c92862b2fa9c9415a5098d1d9b85098c8b2ce5f09)
(k 7 11 0x54c5050a6320aa0a3a64a0c4193343acc2e94e54942285622d450c251a10942a84a907592a12a36483e936475428515d8c8b392a3a915b821cb750c74589522c52a5d1115a8a184919446668da29cc29ca9419462a4a311d84a4aa13190126715484aec64284a74ce2a29e3290cf46294213e73142a326cfa26ca35ec96a61744954262c7447e025091d62a3462af68a81))))
(br 91
(br 92
(k 7 11 0x42cc4a1262509413ec544b91651c648c88f13e9089f8a9f48aa428ba088b9987d23ca192cbc2e897a935d14e99cf48c88514649b0a7a58431a16db413ec141f41fcda415413ed84508fa478f3318a87d1e428cfb410eaa19283f9d4ad11652d3f519f632ed)
(br 141
(k 6 8 0x22c5095a3ea7c0fe7348acc9e9014957a494faa314206d50ad67a28ea0cf4fb051491f439ad42169309508b52845aa8d8a28cb32d6d30a1a0d4e4b1d)
(br 71
(k 7 10 0x4dd01a09dab30f6d324a829251a61fd67378edac1cc5098d450c6714de86314b12a4ad59892aa48496aa10639bab5a72f2325a85d1426d1f4a590aad9292524aad888a09f46098a5486d50c940ea2e9ace669ad63a285110714c54950c7450c645495a1d49f09b3690a6350c95db53)
(br 64
(k 6 10 0x146c92d41474b26d61a99f45a93f2d4fb19026cd7535ec044667a27c7b06da6cbe4a2133d139546a7258ea841cd4e97892a849b0508f35339a9e3ac5)
(k 7 11 0x53a2c9f2c4a9043c95da3143d90e65087929d63aa11554651634d2e50ab40feb3438b34885864ab34b8a9c9458c142456621497a9c753611542cac3c83fc950948acc0fe9721299a45676b22a2164a4965e22a97768a124a3e8a7629424d1da5a94e798ed4c2b52e4d87f4cc3f9f4218feed5098ce737)))))
(br 79
(br 92
(k 6 10 0x15b1f45437c642668b1f6820e2479b4ad2427d399590909f6834751cbc14747276a39bcfb05139505318a8a10939f6a7419288b2867328c2668b318713987151d4e32ed)
(k 7 12 0x11a710ea46a849528e2343d94e7188825f5538c452576ab4235825a92a508712547d2321364aa124a3ea8ea68123e0852a47376d0c8aa4aa32cec22b456a2c49622495927d10149622b51194566212b15978466927393821e0cb392bb6a68f24a204c98292528299c168e204c9192792829284ac5612a30de64acc4a8598fa509bc609428151cc92688ea84951927d3c9ce771b))
(k 7 11 0xa32a4a11dab10b55195246501495422868a810ad848717694d1c56a2b45692aed588a112a3eaa5928f09728d7a25ca320ab176ae4319214548a92f25598c5284d354c496a6b3166282b318c7b998b529725a9d14e61a6af2a43b50a69a850244ca99cc12a3ec955250b4cb79618facd1e87)))))
(br 94
(br 146
(br 92
(k 6 9 0x1364f9d4459a611669d4e16619ce6514652d3e7916e25c41a7c8aa8dda13f15988d31164194e4fb0e3f41)
(br 64
(k 6 9 0x1d485a0ca3216b310e5387b578c53cd4c54d361c54628cfa30d8a26cb70e23ea16a359cdc3d8c55b8a929d870f12a15ec94d90120d4e27ea9ace710e23252ab31f546e7)
(k 7 11 0x4f83cd55468508ab25669107bcad364f89716e915982cd924456a671e6a67d13e878f228d928f888cac3cd4ca3aa848b24792d4649153ca8d66950a7a989fa443ca128551b144d83eb0ce7518a32cd3e2b4952163245aadea69b2829f095989662828562a8caf1b0b39589526cb39f873a6e360b74d9872b1873f12e4aace6e11661a9c59a54a58d342a5c324f63b43d90ac9859ce224855ba6ea665)))
(br 118
(k 6 9 0x4fd539484fbc62221e16a71aaca692951154fd2a4a4ca0c63cc55fe0f29fa7c27d2b8aa55e331045cfeaa84ab47887923ef1a2975516522529f2720e2794fcc44c5163ccae2ab9)
(br 138
(br 92
(k 6 9 0x8d09f3ebc40f63cadc9fa9a9c18ea68592f3d9015b83cbc53f330de13e7d5bd044b952538a925c95a9d0a204791d442cc41d68e4f879959f546c3)
(k 7 10 0xce8d3251b13e26c38a2ca7a9bfc30ce7408ac9932f13f11788d31228b28dfe9508b106a77f93728ef113e28e6e4194eff3e83cb0ca99537889f22c45d4dff33071789ff5d4acc4a98c339c5a8d62d567534084dad435a9c39e624ceaa8b7fc042159254d22122b75983c516715785bcac5b9ff53033d4d02c3539091871b2baa0986f13fd46c5))
(k 7 11 0x2233112a07b78a56222d5373fd1b8088b29cc319256c841fea3648ff56c258b3d10a26c61a12a3051add0aa76294526280a1480ad461b1636045b9cc3539c44d901548e730d4e85042a2d5225d6a2248b53adc53ab4ca0a742859cf56b01045c4c4292ec353b15031d))))
(br 144
(br 98
(k 7 8 0x12d1aa711aa38cd51d86a31e285ab43a8f15194e4c9450cb1d24af156adc7f98607547b0d5e24b0b30c8492b4cbfcc951a543a88f28d923063a30cc94a864a1c224718eadd5a414c92b43dd6ea3a2612eb79bc7532b3)
(br 102
(k 7 10 0x1e2a3448f120b250f1929f53e9901935346cfa32c164aa90ff46932264b39984fbfd4e465863c43c53e28cb364cbd0b92a543c4c93d8c93c6165151b24a6492588bc53e14e39a7c92acc24b2f78a2d6e19d1b2a69ea32256a3d4d33aaa2dfead)
(br 86
(k 7 10 0xea432151e4fde3530731e311222b343911283452e488bc53e1eca927cb364cbc087a2d562264c2c4f9662a47890a8b2cea62a43c485a9a668b152d311e32ace5eb71324593e2642648b29eab4588846d3e8564842a8b413244c94e59945459956f1d)
(k 6 10 0xc127c3d9860c33fe576d45860db53eb914323cb3a4a4a30c29dff194687b28c7f9c454946992147f9931928e64c940dec31469fa6851b0c9faeae4fa95))))
(br 149
(br 79
(br 118
(br 92
(k 6 8 0x5ac3c23d3d4c56b11079a093f1e5e24787550c94459114954d3cc543e89522a7d3181f5166328cc39f9833dd1f05)
(k 7 11 0x82a2a4550f4aa4b2f0854a82ba556ac30f22a29cc94aea72496a35b23af747d4c2a481448c32043a90a929cd4214b5063a929cd5b450fa07139ad4b0c54a4a145562a668ea42c95422a661c3c266479e59a1c461a3c4ccf2849cd6b554aca452c4ad5612ff038ad4855092a82854eaaad888950a75092b318a819d472f12a5085495a50a2eaa10aa1948a8a84f353031a64a12543aab6a29fd1e4af1))
(br 102
(k 7 11 0x14f152244c90a16a30d0b1d11d26c16923fd4ea10a2a36b58eab43c62244488933338aa542dc85829334594e51c39add113fd6a46c878c982a3d8701106284e64bc9cd4e1e25ea3d14204733cd4e96252952531daa8f754ca9a8f1b82889284534fa1ccc3509674715a4a52ac915a4ac45e325)
(br 130
(k 7 10 0x28c3794ec1266928c9619b414333a6911ae8c328e7a51d1110ac9929f43fd2a1e28dd1cb73fcda292a10e74091f018e91d1474469ab916e0e6e77f93f88cf44e6c24fe225b91b4fe8f253ead44a88f1cc813fd421c440a367fa845a9868f8085aa3c47b05728d)
(k 7 10 0x46c5bd148899208539ade8a5ca3625e7d284b307d42b245492a42c45e32529a5b840acd0907da6bc68e1663a8812569a7d2b6225340e6a13691b10f97ca4fab72baa6a3684d1c254b9468a6a7a8b424fb118a851986b74442a481a2a361f4494e6a194d1e3ab5))))
(br 74
(br 97
(k 7 11 0x808990dea38ad1ca695592c448484ca34ac974a38de2bd034d05751b262ac51379294711e51a0447946c98a853b9e22cd0860f63995b4790c852e8195431b2e42696610d428f3788f05195e9b1b64838ad4a6ae6230511614222c79aaca482ae4f63248342925252c9519091923a90c3c95c2534d87961aac7d1eed)
(k 7 9 0x4151513d57622b514628d93250c98ac2428cae1cd131e2a33f95552e3eed0c98491166909768aea671182bfc2671b267118284589957d74459062bc949e28b31929444f7338a85698c8322a78acc2b4b378c4459b264ae7))
(br 84
(br 118
(k 6 8 0x52456c4c1f4a164c94b93fc2248f2a925143292e5ee1fead20ab945adc22d3f4488b5087b28c8322d72c3)
(k 7 14 0x50972808b988b9c5097288b0c5ca02ff04593347445ce4742e50149480c75164749941d1c41a025cc45867f92523aa1051a147b23632a2c8f8ec056eb514573853d14479163dad56e23a34c8b42ade4aad2220fb25649057f89994e7b264ad738890b58eab4539165ac04aaa97255b8830e6a30a19492939d058d9ec40a22495015ba2d86cd))
(k 6 9 0x15d8a87d92a3a990814cb14479e2ad146589325099a494a3116912ba574818ea658a2448b08b8e9da849491b64a8f56adc334409e2ed50841d1d11222a3c74ae91d45b1532c3))))
(br 89
(br 164
(br 118
(k 7 12 0x12fa2c7c5095a1864f9c443ab56a1921628f206730b0a9ce51ec32a69f4ac649c8752d66e28439ab45093225e85a1d5a65a2c743255347955142569968a0551954156adcc315a4aa7de3250650f7399467550838b0c50a7d6a324c3078cfcf7388f192a7d2b29)
(br 102
(k 6 8 0xb5ad5330c98ca0b25105998228f132a4478ab64ab71472056a12a6112a8122423e0a30a464a9f202928912843251e958c892a24a1081509c63a123194960ac3)
(k 7 10 0x8db245151e8d88ab712f5bc2451d3e1173b5bbc4116b747a364bcca2dd1b92832ade8b1d1472b50e4e5476187d1193c5573ea05474f8c321c4c93e0e2731950f470fa508e2195326f13d38942328c1296713e94b284711ce6592a063ab527211ec34ce3227c9cb0e3627a551b55d9293927230c9f9ec6c40c649daa621e8e51d3f25142494e223d1b3ec756b05)))
(br 102
(k 7 9 0x4abb492aaa23e323b6168723a56882c0464c9552475330574790e0caa93fc9522b7051a056a23219e22b512951bb52a23c3e9121f5235d091184649e51e950ce8192a7c489520ca40a1d4244447e3288a3d2ac3)
(br 118
(k 6 10 0x12915a1e230a1d6b6d0a18ea333716a4c4ea2dc8756c4c304a1408752b5532510247d3104f93eba9cc652547861b249f9488cc2c94a7de295)
(k 7 12 0x40461cf461c6430cba3698213e8f13ef1aec948c8439033d808a392f80a1c3ab0c949e24787dae88f3c52a1467d40a7e4a13e54a3c44e3224e71929272a602818ead44794532854a1d6a25e872a68d9e29f11e7888fae94b54ade4aad16e61a1224464a565215ab718630d9295097adcc3478b778d7448992809e2819288c8c38da4b3916e438df2712a2dd22f18285b9641bc48add1f5d1364ca063ac5))))
(br 118
(k 6 9 0x4f4b949c788ad9e973111425253710b1347c744f54227d732916e4f9290b727d43532a7133d85cadc94b249f5185c8b9509d49f1424ab258725)
(br 130
(k 6 8 0x1933d08d1f67b1119a9e93d80c9ca494d3360239cb713eb5192c39ec6c5253d5084088f37a3450ad6031d09f508c921cc34a8a109fa9a3d9b25)
(k 7 12 0x30d011d430cda30ca33e8a11467da6a7c4f8a9adca9a7e2228d112e469bc65ead2aa4dc5bc6e4a28c22d6ed3a285ba271b16f3723c4fc943291e1472540a842dcb232c041ec479163dadda651ab56b1d09f21f2f928b5514a9a1e64c96221866555444cf61eca38095ab52aa89889285460f6a161c963acd))))))))
(br 128
(br 114
(br 86
(br 141
(k 7 11 0x21433c9f9da8e5b84fe828591c941ff573dcf62672f10b470e64688d42bdd564f91f2a4a0a150e23c584e6712156e8b08b5b8a12a50e23e714f84f9849baa430cb51ab52824692f14d9bc8c4393f4727aa3bfc50522b7398a0d350b09)
(br 136
(k 6 8 0x26259c9c3d88d4fc7ca98612356a45a3c4b48d3091e0e630a4497a2d66ab25e43d2d95a3e2a7314ad1f5388718469a3e715a89110b3108ba2c7e66ff)
(k 7 13 0x4b484c8c2de769a88b9194711f3516b23898399734717233d1f3548c5351a29c8b438d34f88b5ebfe3f3909f8f825aff91821c8d73bfe671f0b999c4d0f458710e2b712a389ec5084b5358fbfce28706196a356a226ab27a3148f2ce6b3708f9434d91bfd4584cbc9da5e2ae6a277274bd6e2ae462ae1227cab11e62d4c39cbc0a6a155c8e1e28a4bd727b28e1cc8f9aa46871335ca7e3f25)))
(br 91
(k 7 9 0xa11e4495420dea16289ca856b2d0a742892d35521528b25c54a3d6a629741951648ce759c4bb1502314929945597231637410ab919fe24e97bfe2229e1f554282cd5449d562824d8dacc1ce6e7f89b8db1522bd)
(br 81
(k 7 11 0x14d49438ad4236c3628791d56b2d24697a4a8d91512b23116254de61c6e9a4948db0d722051b4dc8d91e409c4919392a636c35a98a5d11195845a0ca191a360ff918ff88a5e8dad4e244c5556b232122d65b2f0b52bc6e6e26f230ff3892d9bcbc4dd563dd867fc6d8a8d0ab2e43786b6186b84cde4648c98966e74448496b2f8984265f1525e95c45fe0ff2bd5c598c362d1c2158af708d61cde36bd)
(br 136
(k 6 9 0x23e0a95098d750e1669a30c2550ea6cccf647a343889f2051e12a8f15d51487d551e7146ad47f8ff5395546d3e11b31127a9a5f555584fc6c08553d564e7b9311274bd8755b3aacf6bd)
(k 7 11 0x53440cbd350a6b0e5e4bcde2e430d02b59a9b447d8630d6654861c3d565d05ab4d9e6188b0d31cd9eb512a5ab0e0a22ca92ac2e8de7316a4f956b31725ab0e5e2d48312d2a73d5ab4dfe1527fa1c459724154123552102ab2ae7b27c399bc848de8d50d344954154846a833113645b15564faf50b1b)))))
(br 94
(br 91
(br 98
(k 6 10 0x25c26d1644d2e8112e2132344c4265f1549492c6d363fc4fe4a4fe831b51a142cc49513849ce6e1cca30c29b8d9fe91)
(br 89
(k 5 8 0x92956455258da2492a1207189c5493c9556455258da444cd099a909116e78a92d39e4a81)
(k 7 10 0xff84cd44750ab51378e8851ce818a8b9213379284bcdc92a5a4be2ab926a96a2a84bfc1d4b5215464fc6ece6b05948889a1e8aa2d1124635c9512445131274bcd7151169bc74558a9c3d732542d5422c9b3a88ac6c99c448da7e43e6a19b234dc951219d3f34c44d0f45aac4d92532ae48abfc146595aa2a92c6d0b31)))
(br 86
(k 7 10 0x111559098dc742163611aab1171b3fe5ac511f7f861167373fe1243cf739c42cbc87896cbe3eb911f96bfd1644c2548555c7d1153cd4738971ccb34387b2a69fa1ca39929f8d92f27d0b39c9783f15e164f9cf310e727e7f1f5c851d2ca09928510a2151648df2091214a7239fc7c21546c50a0cfc43906e748acd5725)
(br 81
(k 7 13 0x315872717262a164d5ce18a8b55c4c39ca0c8e6e4dd4f7fc5410a5a917354b62626eb58e8e73145cd040e2af7fad491a6a95b0e2a081214d65993562cdc3598aff84cbc6187ba4e955592d5c92d25f354adff1110b738c512ac312ae71ce42d66819b87ba14950c94acc4309924dd273dd0ac555893c5496c2d732516a848c327a9ba5ab52c842a4b2713f929873798892cdc9f599091572511a4ab0d8b1b)
(k 7 12 0x16a9898b1d0c5a99239fc9492832a2d5246cff5a8ff5393546d3e455351932527e475257b93f45d55561673de666189f26c955ac6c93a4a47d5745955619134fd4eb91554953543d1f24a53a673fb38c327ea79389ac7c22e2661aa7557baacf711))))
(br 124
(br 86
(k 7 11 0x475351329ab14ad90f1ce5e1673725eff46c858879b91f7fa36a19693746e3ab52968590ba988f21691966990632ce3e85a46872de6e42c938b325c7c96a7e52def235584399e5d19e4393f4724ea3aa6b748c4f99ea3a465b9ce3725)
(br 102
(k 6 9 0xb31057ba2c8989f59ad448859cdd2a5ab0c8984ac8e6e4153f16b2d939fe3144b49540ad65e24e254c59bb0c4dd024aad636a30828aa891124791665548b323d1515545986654884e4b262a056ab7)
(br 98
(k 7 11 0x42c5188fa36c3509254bd1f18647d668f3fc2dd865991551c6d32142c336d342dd0246c2ad4725236a6a4ab750852dee2064f2514b409569ba8b2f1371b4cc7489a4626f2342c456825a9172f51851ad48e8ff8aa66368d)
(br 90
(k 7 12 0x4544deb72d04d1949bd6d3256d02b722a20446a8c4d49b879460778fbfe4659a665a234810f240adc2964dd4cca998ecbc1418fa644aaa69ba3e2a17423d020b7ada3d433926ea390f5ba5e5c4ada3f418a8d32cc599871f93a665a1525097432a663b1b09bc2d1e23c30c6f36a844193747c6f2dd1e4e5278da6446d53ada065a204a98d39ba3c9ba36a29963b25)
(k 5 8 0x29d42a308f9784d8dea18da6497823cb34c93761d363611b479b64a95)))))
(br 89
(br 86
(k 7 10 0x10948cd493a3e4ae5e9f1099badca0a5a4959224a997385acbd0b4384a8db2513530ad53e31454c9444caa3acd56e8f14954c48a830b438cd222b54f8c5495095bc6c2658a49c7b92d5068e6d22264a564a11f4bce730a2c92a466aab)
(br 102
(k 6 9 0x1b4a925e9592aac2229512a815aa7c9b91b4464e16a4ad263ec304bd02b54fa8c1ee8b30c92cfc8d98a30e0b4948846d2544c1449512552228d9d552b7)
(k 7 12 0x12511b6182ed746d92a3c92a568aa361b6ba9912a40888a4a54e5f2d145929534de5f1d1278ec6d3242c222929365e49d2f46c6d4f893c6d873d1354f88da5e6d4c85940cb48da222ba6d92c751eb515626e95618911865aa0493a1639cc342e9a959294646c8da9a5764b1d5b897992a0c7d1b1562ed0224f498dcb42aca8a064a0bb49cce2ec95d2d79297713ca065e8dc7532c5)))
(br 84
(br 102
(k 6 9 0x2d4c94fab4445fe8da8c4485945adc2dd1623688bfcb75aa3c28a59998ab9891e23c8b56821c6c8f06548aac919618993348e368b5b864c9c92a044aa4aab06f91a1737105a0a4a247375ac6d473f)
(br 86
(k 6 12 0x1370ca515161746527f2f5aa3ca0843cfd6b1b23e13f0f13f1f5c850537a99ee69c9d1f08b34ea70f479274dc69c3d1f16f1b173239f89f324b719e4fa2233d921ccd35ba3c5ba865725)
(k 7 11 0x4acf64c9468dd3446d46a12364ca4a8f09a8df25479b4978858d81ed5647a1c91d36223fc23d332f28e7fc6c23e9b1195a3442d1e11e95c151a1028d841a366ea311b3688da26872e91b4451a8f102b79e842932654ac44d1f3f27ea995347c449f93716e47cac9199e5bcfccb250a15b8b74786510a2156e599fc6e3ab5)))
(br 79
(br 149
(k 7 13 0x619b40e661c6d428d0e22847fa648f07328c837f935479c65a0a9cd51f2528e7fc6cda2649792f51cff8d847cf447cb622714684091f250e65050a49e7e2dd1f1b8ead49c8e24bc8f1092d50b1b8e8732842d9928f92ab45b8b7408564b74456b5309564b0d1e16e8b14725eb73990651ad4205113251e5bb0e3616e8b16ea70c69990651ad5fecd)
(k 6 9 0x6d07fc44f23fce211f112665a8e856d86a9a3c0e68fa988f61cbcdab51727f91d43e6216b271a70f478558b55c8e73313b47b4e3ead))
(k 7 13 0x49452c92c8c61cdd464951147cf42649e8f729c993d98646a8d4233d25264237593fd1146ad40dac953636c347c14619ce7fa4a49461c6c9191b619fea3a6b147387b67ab422cb529dfe08da228151ad4a711f256788da8d86cd)))))))
(br 140
(br 114
(br 123
(br 136
(k 6 8 0x1334f9f430d468d2ba9511a28ca72ccfac1236408b733d1e46c4b93e8119ea9a3cfa20467a3c47bb52ab516e4f8cf11648adc9f3989f2dd1e4cc692269996c4a93348acd56ad)
(k 7 10 0x1293da8cad1466095a64b9c143253b4b55195acf23623aa7608569cf350ad62943230855098b1d92aac204ab13ead6798626a4d6a74330d6f0f0a12e64626691a844cd233eae56e09599a473d10a9cc7491a3582085a0adc8d0a13e92a5a8b560cf63705))
(br 130
(k 7 14 0x6788d30e473723a5cb9c1c5024e66e25592272812ad425ccbc3e89e8fa815a81c4e655a6e53d0cb326e55c8d421424b8a125c9f939f572b708f5156b11045cbd5629d9e08d55ccdce1464da04952acb90955acde4617237a7cab2d48ea9e4ec1050a156e10ab7a091a1f451a543eae42dcfa3246f2dcdaa111e9ca4e13e7d2856eb512a5ab067b1b)
(k 7 11 0x91aac1da56cee1eb7055ab66a4de3a4dcab2b647250569748dae94976850adca30732cd0e5bab66e2dc2dcda46a84216ae28e6e5bb1430822dcf134de6a9196ead55cbc5151a33d3b192509351cd472f142e718a5a942b79e8a0b9c4fa5e4f682b728b23048cdd561cd0e2be73039dbd2234a3d6e2153e73cd55b1b)))
(br 89
(br 123
(k 7 10 0x3b4b120412b115a9da2b4b5334ed85a7c6289f56b9cc308ec94c16299a24b1d3b51111e458cd4a9252a6cd48cd55aab1251570566848889a3ceb350ea88a3b255688e92256c9424448ab66a8ec4d8ab7)
(k 7 13 0x44488ab4518f12ac9fcdd5aed05dcbc8da7cc35a8a3156c1122b76280ed5da3d1b97a1c9f39c4be36b71da2269139c30cbe6aab56c240fa255da66d851e335562d44aa3ccd8d81863ea459b1b5b830cc99e99b1b28c4ab044ac9162ade6e3046096ec5738c1244558918db34b50863f94627ce760a564f05))
(br 79
(br 149
(br 127
(k 7 9 0xa31ee6d14e7ba0c1774d5a85aa8cfa23cc128d1b050ad458955a8b715a4a94f4339847ad43dca7a1ab5061064aad546cd09a93539bde861728b21438ad4428a7a19cd6e49cb70ada189aab4b99cbdd46ed)
(k 7 10 0x445350c388b34ad2a661bb42d4cd9a823c3a90a732e56f5376bdc92a2a22a5a92b2f76a8a8dc246096e14660d4d0230c5ab04d319a738eda9bdd1e444b72228d0a37bbb57213f5b8b719f273dce7a69f47390688a345b81cd22b7324fa50b363705))
(br 144
(k 6 8 0x1467d1827fa342167fa8d2a58bb4146ff4ab349a9da2ad1b84878bb61628c539391172f76d4c2567297b4dfead)
(k 7 13 0xa3236479b428cb75c8a34abb497a3e186f187835a868fa04a9a3dee11f46eb6a19cc3dd438da0c9da8dfe14351bfd721823dd0f479b4ed4aad44150f8d9fe266a19433d8738b5a9986858d95350d1ef714346d0a47946ff4ab3450d5650e3650c55ccc4cd571f46dee23c4191247d5b20c4a906615a94353b342b6d38f88b1cca334e5e1d4714242b94f0f116518e61a47118506f7a1bb5fead)))
(br 74
(br 149
(k 7 11 0x455353b65e61c243366a769ce49646f72220f791992a30f79199e73b0511ae87bc8c6094611aa347b3c88b9c49ce78db0e9a172a318624e7ba8d9e8f76c141cc852bb1115e18c8f5a94ec10fa29cf746a8e0a11ab529ca3668831cc3c4f68b14e11b397ba8ddaff)
(k 7 11 0x324c53348299a20c76c3cc92be4a8f014e697fb3672334939ee23dfeed64a8c1624694f393260ac10a77f8ab33cf73264a07b85a3c85bc4495ee3de16ab07322c7b18cb28f86947857cc51f2a6519a68f97bfddaad))
(k 6 9 0xb9172c107d58bb4cd0a320a7ba1eb74482adeea346b1476897aae1215678bb6163b446d9276c2c54ce691adc3b61691aadee2a6a6a5f35075a2897d6ca79ab35fead)))))
(br 137
(br 124
(br 86
(br 146
(k 7 10 0x8724f0b2aa4fd27a9b3c4c860c9d0ee7090cfea6b711f28c736788328c519173973c6ca995373a5e3dce70aa36d045393952dce2548b245ef559a8a10da99166912aa8b5b91f0c52867ef791aac43845a65ce55927117474bd6ef1)
(k 7 11 0x2acb714e246ab25ef14592f84b1439ed69084690eb526f099787346e8e2d509212ab91b9448c558995bdaeaa3345ba6e22d575d62846b9c6790f4748c3d916b75ac7433d062dce60e7099784fe869926eb5272e71eead9619cadc4dd551953221c7510e3da656b2f4794f12aa7166aa88b62a64b79764c8732454e47d174311649d332f558ab33cb716e33533414242a50e2dccf4cad63735))
(br 146
(k 7 9 0x479833d08ea3d4225582e50ea5d8e733c2ea1c1750eb78e82a441a051ecf0a78eadcfab512a538b52851e4c92946cf10e78dc756e176729b49c8a9a649b1d55b1497859aaa950f27173a36244aaa55562365547155a456ebd)
(br 98
(k 7 10 0x21ce72ac2367b97a161cb2f5e8714e556a31ee454559035d13555b342ce6e39d571d9791d1ec4d59a8eaace78da648d8ab26ca1878a72d63a102b511d5a94ea19c851c5431916cd0b39b87f22d5622e371d4cadc0fab7272818e93d4a8a34687396e16e8f5aabb1d4c95d0e745a3556c1)
(k 7 10 0x1225eadc28cb726a9966867a8cb75a828ecf5aa8dcb3109c91ab53348aaf54608f2aaab9ab353214e19ea772cf582950a3051de33197a6410d3252672b78e88d11a11b5d475332f23ab723b1b82884a369ca8dcaa1))))
(br 130
(br 114
(k 6 9 0x1531b30419e4bd3955a8c4399e73b067a9513d4b6c22ae9233ce72ae7216a51b3ce70855593923a85678714e5cf498da8422d2d3b556b9)
(br 89
(k 6 9 0x254a9b146292ac10b5315768f047d265e60a4b0b24a4c99a2658aab1379799a2564c84ccdd23411331d0fa84932244998dcbd8ab7142213253052a2dca9a644cb058ae7)
(k 7 13 0x1371ec8d98246d46285250b551cdd1ecf22216b3d8d982e708d8893908b4fc73c6cf647c444c8a323e7213739d1f3d8dd252a5242ae933927eb723a4acc94e67b1b50823cfa5bcf48d0755ba22ed5c8cd2728790f8dd0c334ed87a3c4bcf646d9e5bcac255da6683d9564396e892e68621c51b3cb73e86488943cbcb7095438219f592cf4787b1daab156c921cb750cfe4aa9)))
(br 132
(br 114
(k 6 9 0x738a19bcf42ae6ec525e17a3eca497a6a8f73c942168e6789bcf65e16a51cf4a173c6c5ec442365e0879ecbe6e1ec9ab3c9ea6ae78d892c8c588b350d5573cd492850d667a9acbd56ad)
(k 7 11 0x92a36ad1562de36c51354f58a8a9114bdda95149859ce3049942cab26e8da5226e913265eb7628a1255da3b45b53d9bcd49bc2c4d65eb739c76830a8f0b4be4a24b470c2e74be6aab56acc2ac73a8cb79e85bc3c1f5462dc9555a4439d462dcfac99289ba3610ac955a8c428ab879924a51b48add8a27ac525f3526a5b93573c6c6293f314b3928912148b314b39aaad5abd))
(br 123
(br 136
(k 7 10 0x4948ec2cc915a11ead64cd42e49508f47d568b56c844b532409ce1554d4eda9ab56e24aad19a9555acc24ab98585cd4d6e4949a9da928a74963b5555af49295a324ad73864aa41ed1eb511ead679312544592522d1e9888b59ab556e5)
(br 142
(k 7 10 0x57532c52d455b94285ca116854d55a42c5997ab70e71ce9959cdc214a35e96654d6f11a3257a72a1516ab62ce4132c50731fe96ad598a35e93131448e929fa85ca2dcbd0b32856f2b396532502428562d1d16214c518a99a9859d5c3151747242a4d7c10a8b629325ad4d6e2d45ab959e1355692b5aaa410a8b62af45196a5494950b95cf1b)
(k 6 10 0x4e52533c608bd92b9d230b72b43256f29a187b1412f5721f4a92ce52b7129549cacf2425993f4d521879234d55a1432372aac2b57a90c2e4aed)))
(k 7 10 0x9f8ad3066eb324a556224955abd0a3a4eab92c842f63a243257688e91d56842c949f9eddaa92f65e28ead3b40f690c755a484458859fc95daa908b62af56e27e90c7425d7b2d0ad62862a8d7a2f63b390ad5ecbc17b2d56c4616f1)))))
(k 7 12 0x2ade30f0ad96c2c5e9caff1663956a395862ec61b950b928339764dd67150b5668838ac6c2ee9a1667d8ac953229b0b3fd82246ab127479570b26aff56be43e63a3e45991d7c8c372a3e4a26f2342c5e93d7caac72bfc2668a14572bfc7caace21ca5e98c55992b39bcbc43864cbc7cc2d1e2f491be55725568950ab9e8ab8ebe428f1d438ad55acd820c3a3c94394e73d1f272c563709))))))
(br 105
(br 131
(br 114
(br 127
(br 69
(br 153
(k 7 10 0x5cc14224715690b0915b110855c95a172694bd530d172588f50ea3e90ab95487d0f66d2b68d50c541aa46bf442c346a91b1550837a347b24d5a1ea56a3434adc7b549945e95a262bd348a12b4f61b4ada08ad22aa16a8b52b4a904d47e9a8aa851b01)
(k 7 11 0x3d8951c5634b08d2c480d06973908d568b12d4a3ab67a0d52c67b4789c84456865ae273105690a38c7d41848a9425418a8adce454c562656c2a4a18a9aca090d526131fa5cbc828498a124d1f46a54a08bdaed6e024f55b908aecf5312bb39505fa23f490ad80d061323))
(br 141
(k 6 10 0x12641936414c35314650b1c4a95a142953e8b12858f4127a1633d27849a858f09272988939e92111f391214068b3d10623c7731a9ad4a09019ca62122448faa312643a842c52643a567b17)
(br 77
(k 6 10 0x2a4fb1f1724a8fb23296908a191c2411a3b13d099193d0f7398f889ce40e23d98473a98bd2349327d2e42b508aa84588855e9523a9844f602828809ee3e8893990ad6a6126a12f58f33)
(br 61
(br 173
(k 6 9 0x46aa42f96ead2228aa7aa095a509f459d5a27b2748c6350c249193949d21a99112829cc7c49c8c56c849eb5)
(k 7 11 0x93a466b24ecf12a27b0526301203111070d548a949d1750ccc549725691f4a98e455213e8af1522a4c35312143562c7998951414f6cead12327a861220286ccc7ece424562548714855a44d422c4a92852b3d8b88f25447e02888ad2e49590d4c2029391a42234a12563e23f0144521a993c12b0912b219ec5d6b4b))
(k 6 9 0x1625695221d422847ea42ad11a5095b01a08b113d506cead12631a861228a5166f0d1625495a50cf45095b018b8a9126ad15a509f424c635685364e91a4c8750c26b66b)))))
(br 124
(br 80
(k 7 10 0x713548b91b2728127ad5919ec1ab4b46e8e4f51d4088dce414c8b39bf48ba121ce4a7191a1c3549624f3d22f3940b3c22e461ce2e20491b1d4623a812121ce2f1b1164f62ec73891e46c4596b23495aa930815a8b512b9ec2423e4e52d1b39c94da2973724b1b2960e74b92b54fab7)
(k 7 11 0x28248d1746c0431d467d0979192323d5e8912e4988ba12929cd1b4aac49c94e2369524701a088dcc423663018b85b9946796e8f17a3ec6e4aa90934786f2dc93176c26a83796e8f1aa9b1aa939284e4b28d8085b9267d0938d8cf24d1e8d08d1f489a3e72817a88111e8d1020ba40b3c9347d352ab5))
(br 126
(br 145
(k 7 11 0x1132518e505ab0109b388a0a12929cc505253d926c7262d54aac411a37838a35174539824ec657c94951169ba361a126738dab44996e52d1a09b9ba1a8da1c4351b929eca60c749c749ca827509e24d8e8d131a0b54fa2349324b0d31c56c7f3d87149b5516a11424b94645c3ecad2621caf2723c9432527224c9525e7b173d86f1593c943254d86f15b2f95b39a267b2dc4d88550a1c4b90f39a4d16b9)
(br 139
(k 7 10 0x31d47010d54952a86ac422d6222d0e2b29728cf625d6e12b0d1f526b90b724c8da58b79b82c5163dce5255c824e82738d8b2afb512975912e566969ba361aad0734688b4392524b4b0e71b15a28a7338cad2652c730c68725692d8d6ea1)
(k 7 10 0x8b1aaa75088b256459f5731d09558b3c0a7428a73eae44de9298a4a8d87d29e56a18eadc1aa86a2d621434b0a16a9135ca2d0e52d1318e285736b3d85c94292a3f4b1720e68f14139a455a1f4a750cad6f2f)))
(br 122
(k 7 11 0x46ccf1522367d29d420a1272811a697531531b5aadc28559a58854594b1428b67850ab645525a5d64998ad67dacf62d4a0a2c5055a29d2550847cfd6a2b4b92d5174b5bcbc5c82850e499ac2561a5c9ec5ca6e6628a7315a50c6cb9928a2a4c808932cc81a29727b2a659c6c599264e47346a6d6a27b01049ab4e7452670d21a2b56e434ad49ae51723)
(br 139
(k 7 10 0x3d9521c4870bb315a9ab3d09a4e4518e7453892a1ad1b1ed528d0a59ec48b555e46c6b4c54622c6b46c7b54af44cd13458d50df4595a3627a52e8b6b4fcd607ba5d163ead0499c4b71ec3d90ed59e8931ec3db555a039ab6969cd141c4e66ad751aa1)
(k 7 11 0x4cc356232b46c9586acad5a2a440ad60ab71419582ce7b1b0819ecad6a26e6aab622cf0a91426da68379167b1b44084d3d89524cbab59e84b916b723693568639ec4da4a21c9b458815ad4c21573415e9394dc0df314269b1b4684dad43d91aa112e424931bd36bd0fe4b86b18d2618cb33d90945ab5ab23))))))
(br 122
(br 99
(k 6 10 0x13908b50d051b0b10d554296a32527b54943391434146bfc5c95e1228e9f54224f4117250ccdfe93)
(br 124
(br 90
(k 6 9 0x12342c46c6ca388da19533fe96938a3ace368311e4c91b0126e24739486a6536370f0810b35322eb61f50f4d824a6b93d4e961423d2a4a5936408b226d53532ce371d)
(k 7 10 0x23490a626d0faa70fab31322cc4749e993e93d4352ac120229d2524a7bad81b533011258e899809ae96202992727d8590d081ad93645c761e47480a3b250959cb0e36a108f3fd322850d618b724253636c30ca82a648dc94fa01ae8b0198a42ff29d1aa9))
(br 134
(k 7 11 0x11d42c67a9685cbc87c8c378f649891aa4b322c60a0eaa0a9a4c8e1e33c45c8c2aa8d45bfc6788b469bcb390b309169356ccc4989112a54c3e4615b231531da59292dc5bcbc879222dd5b2345a9c1370f4292a4754242c8dc7497a465b92342c3d52c3)
(br 89
(k 7 11 0x23a8128e2451db584ad4cd5a5a1c82a428e8999ee36253331325aa3b1b12b214384ba4e474ad90a65ab231011e29ca3b134c91d404b0a550e0d54a952871825aa0449e3625d276aa66930b23a254995a89956840932b51224cab692cf0d50a192c6cfa12e48943252645ae5223e73a99aa78a2d5ab7)
(br 144
(k 7 10 0x57c6c3aa6c2d4fa2ceb546ce42e5368dc3c48c4ca6649bfe364fc9924659dfeb53dab42d47d3d88d9f56e1f44ac6d861397f9871b0c348cff9c9ed1a1b4829f47fa34204b7a9835d6e371d4c84cc8c9986b1ed32ff0834cadd5aa916a6a8b53687fad4a93e93916a71264d5468b52a5292e4d58e8354df230e69309648c53cbce64a4d589adc47d6e499324cd1f12635a3f4b46bfd5a8b)
(k 6 9 0x3c4b923a812968f1e2991027b11d438752445a9331d4088f2b53311e870ea56a3a9937c2c1ec379663a4952910237c74eac318624475226ad9783dd6d4b1463595b3dc6e3ab7))))))
(br 126
(br 94
(br 86
(k 7 9 0xff2dc918f125d6e7b2821fea4d151b0924645d0b258975b9175dc1950d92d8d2624c6321a75425177f9849585bcac9192ec62e4f123e26173393c55e46dfe6f11742de210b8698494a3ef12591721b2342cbe262f189884d1438a173921b2915d85cc5fe8b)
(br 74
(k 7 11 0xdf3349442b0c949179ca4a22d2506f63d04c3988f124b5586ac421c938b8978491b2472b3784bb5485a3d86af1233d91718f233790d15e1848b258bf2b11f01498b92568da168f61845ccc86c5d097fa8c0967b8ba161ab17378496726535646b3)
(k 6 11 0x9786591a6ca308ba1261a8d0a1fe9ba925946949515230d14628d1a23cd548c04125356469b598974555e890f2186834295e24a61c2c8b4b88e9e441bc5461fe91ccc91c942469342b0d36b9)))
(br 74
(br 149
(br 73
(k 7 10 0x534356d7291730515a2c4965dcbe262869bd5e23cd520ab961c2c9e8ad2e68628cad868639d4368e65d50c5c568ad3285895e7f1bd8e0c27f0c24150a5f1bd722964f1845ca15aa27aa0901a6b5453962c116224a4b509c446ab4e7230d514ea12c4ad398b12e5361cd4d6195f47)
(k 7 12 0x8b29c4595f0b0b1398b15784797313132af85d1c5195e539320e68b58c8c23eafa38af1aa990b93562620d5eb18585ca1aad0af6aa642c6a696745398b32bd8e4f5416a972b1919bc5791629ce62e4de1728305d1d49e2e4c68f162731be8e0be8b1bc5785d539ce46c3))
(br 139
(k 7 11 0x1432911350c943c431e16a192ce44a4b215e43c6e8642e3e52c5cc2e7283022d0b2e9aa871fe4e4ba6a9ed42495051253dbc5629116623485a1c8db0c3985d5c9ec930f6d550c0424b4b32873a092578afa1cc25e8a47e4a6521af13a8ff50c399ff1f27aa494b12f0ba2c351aad)
(k 7 12 0x5accf1aa2e8d54fcdf0b48c125589ee461330185901101a0a4a143012b70faec8d2647d397fb1c4e67a3566294850994504c39894130e7a732629eb56464c636142733c448d5325ea9d2ce6479e3550f15882d896399d5434729607b509ce4685ce64af91fe85878ac4a59fe2864685923aaa1caab0d224a422c9bb5cbc42a9aa1c8e1e0df2f0de3d8b345c8c4cd16ff15537830a351692c2d5b0d)))
(br 89
(k 6 12 0xb108e9066f257239892380a644050e406461f56ea10de9190b1bc3992586c8d6223c9924691678f11164b1e3130476965888b2512e509d4fe125b7cad4b97822a2491a29cd6ead)
(br 99
(k 6 8 0xff26c7fa64494b9284da2e61ab107d2bd3229ca0a4d0d58845a0253a4d42d50894358258822e172314e9322eff508a71268e8a741c5d728d)
(br 124
(k 5 8 0x21ab11162128b954730ca39a2e8aa11320e72b0f194a5687a2d42d5)
(k 7 11 0xb107d538a716e37a0d0142824cb2a746ae439816526b93fd018a9014293d52448cf64392b48d0b016aa845b926948650259668a8d5c9492c689c95e211f29733a4d15fead14e46887a1448d4e8d5c85cc54850b93caaad5588c321c42a2a8d10b919fed55088f8de49c5c1d56229d1b230e6b71268f94555666ff11a499457fc2d5b0d))))))
(br 124
(br 106
(k 7 12 0x37a1643acc49e1a2570d4aa9c3686d23602405312353d4a835a344da567d539270f224f0b4b9f56699012c87a38a2c9616955985561a494e29124612337d164a51d2b84885a1ca39be2e0f4479e5869557af45389b9292580ad48da4e92895c6c3ec3d290b748c969a2972507b48901a5c8c95bc40f723808b795c9e7a4ad1b43e1aa1)
(br 90
(k 7 10 0x44e3739095a3d1b0111e4e4732a6362642a63731555424c498a8a5d0a999f4b28b2732a66031d0bd47847aa4bd3282e88733a3cbd4a849eba6d02ea1d661945d4586199e8f0e693a4cb736c75421cca9a4e338ea8f0a126cda26d664a851edb3954c6cfb25)
(k 7 12 0x11b2529391f0f61a134d21e48c3c62e61a132ba2974aa89395c9443aaa0dea742ccf24e5629e1ec108f808a78691b11f011e249c579b51f25246938679272578cf42572761a2e6093f92c352b052025252955422586196134524e8ba1295868589c45b891d548faea245895231eba7d2aa1e51e95091a16a3a556625d6222c9b2dc8f549964abd)))
(br 120
(br 86
(br 106
(k 6 11 0x2c74b0f6378735b9fe52c5925a23450ea24ce25884b4cc848590b116ff909314962e950de3d84c9bc579ee4a1167b096998589722d6eb316e25291998918b9311294cd2671232b106d94a4516bd)
(k 7 12 0x9322654c89cbd5259adc8da561ec935788fadc932c4571265b9ac8f9ed2bb18a1162b389c5c495334596b116b7978634fc58e6698d94ac8de5656249a54b1c941ed33b593318e9624e57458b88b9162aa9537ac48b9174a89545a4e170d))
(k 7 10 0x24a33c939583da56b9ae9f463a573d0b195845a1c92cae5e1ec0deb124d0b2b8b8ac90e910ba42cae170d0639f54e0fa835984d92651c93929f495a4a2452b9ea556218e9124aa6a7b2b50b541f63215e59c5c7fcf52a30c45c8bb0ae48ca7a22e621fe4c6167d256aa8310b45d2a42d1710a47b0d732b8a895893aac2d2f12228c2e68a8595b0c2168a10b4595c5e1abd))
(br 127
(br 134
(k 7 10 0x2a685a8c254c722e66b10a142c54a2c216b12858e45d5666162953561291076425179b90926717418a2ccc8ba12953d8256ba234a1a6a8a54c83a4aaa638590b129a1a5f09075a28b8d2cca4a485514d5b483297c830ca95aaccd16ad)
(br 94
(k 7 11 0x1539ea2e4f53345ab44d835a5e2f1924e5745a9173d99c04568ada2c245caaa136712556a45c8bce48587154d6b193a845a2e4485f22d2b3d16aa3cc485aba0fa4aad6a71926612b535ad550609baaa2e4cd1615523ce29b5ad4e0315)
(k 7 12 0x4f10680d4c3a8b941a02a92162c50b418b93aa028b10611b1b80c5c5c88b4691908f9cd25554a816d46ae53d406668b0b59e9522873d27a7d4ac6e2e07b9eac4932aa5ca358f050fa5c858a0d2a131a2aaa28e99c4e7a8b5695d0a592ea1809233d0ad3d93d8da542b6422e4a12444f54301097a2ab6668b8b82467ab10999324cd273d80a858ed5)))
(br 106
(k 7 10 0x20acf1364594d49526828ad84c8d0b0fa1375d23a975c9131cc975684bac455646ad4ac843052624a7d2556250a16c7092a4d62475252022d52613cdf2320247572c34d88f2964964e3fa4c3da16972ee89a2d5abd)
(br 130
(k 6 9 0xb90c311685a3572a908f67acc19e3dd4d0b40895b3c93c2d1e0fb2112349a1623d9f2b5ca54498b13d8b94682ab239c89395a5616c7)
(k 7 11 0x94adccf16295c8d0b0e689853d5495c955242c84932cf25222e8ab759c744a8c342d5211ecf598b90b9458569730b9f86f33c94ade56a909923d9eb38ead45b84db1c5cac6462e5862b5474461626c126b5408a326d8e22d73230ad2e5165a9275752b92c2c2b68a2d6a622d72b710b9f92945aa622c9b5cb0e3abd)))))))))
(br 127
(br 134
(br 118
(k 7 11 0x3941f485588a5a7c0d74b4ed0ae55094d33c3eb9552b70690694bcde961ec699d89f22c9392e5b8ec9391f4cd0b4ba54478634b93f3744e5e0e6498cf41c9c419ac1cd3e4a5521dca941877898a94a9ec87a668ba1ab44d97626e794148d4f846a268b11a9ba7d5ac1)
(br 132
(br 86
(k 7 10 0x234d50c647c51a253f4d304cf0d5448d54b880c8c46d35ca6b0ee4f876133a6d2d3b418d5808932668fb0447e334d4a9ec11b1f4a96e1dcb7a6846a558210a3292a6accc2352b1f4ba2c9b9aa97846a5d16bb)
(k 7 13 0x2f4e505365e8550842a7d7ab709baec94a3e99a5e91a14a6a665365e91b9542246855e8a5be45196211ab13d937234abf44ed2e525f244a1e4cc51d2c8acee024cc22d134b22a7cced3e2ec9326c9119e7d2aa9558b540b1a4a44bb0a5a77491764dcdd129f6a84ceaa52499d561eb108d9da7d2ac1))
(br 139
(br 93
(k 5 9 0x11a67ab40a6a2a35621ed4228b2333d5afd11356b040cab14b8975693ed5)
(k 7 12 0x49d0fa1b3c6a92a6084292ed5306a230692214a925e2643cc14c456da687330cf6a8957e8fd89872ca5234544566b0fa183566260c4c60a2a43d0e668b1aa28dfa18250b549558d3e1fb23116c15681427b99b56024dc2e44f4f6957e9ab23455cb4b15a8890f11f4cd2a9f13e4cd2aad6089f22aa347c98ccc22a8b508e52b54622c794bb3dab3b))
(br 153
(br 69
(k 7 11 0x50a7dfa608bb27d016a84991ab913e3de1d5a97226394b92f62213e8525c50962bb7e8852ec98a1c5da02976a85d99c29a5d5a12e44d0aad08d2b6925ca26bb60d5c8aa221129f22ab12464b9018aa85aa2c49127d82c7041aa4b9728b92c5aa224975e8b94845ca02aad355ab7)
(br 62
(k 7 13 0x1464d92e28cc62858e2ec8aa6d3ed513efd15a2a5ca4fc445ea221313d90b3ba84b127dfa2c472a840f6e55098c50b1c3da7daa18c4fc2c44cee4f9ecbb56dc421d422dd4626c3da8d8e176b4d253f2f07b7e90b1eccf1372305b50cc5aa950ad3b8b143d8ec1)
(k 7 12 0x3d8a92ee62214bb609112b45db546a92ac193a7c2f6220f6b16a89f60b1c4f8a6b9442af622115858854da7c4aae45c92a234e52149598ac5fa2e498a542560222a4bc057a63a8c4a89598ac44492a9f6a84698ccf17a67a8c9ba4c25e8d31a4e7b137a68f69f2167729ab5a5e359764ec753da5d5a26cbb10a4690b26d2a9f07b4fab58261)))
(br 69
(br 174
(k 6 10 0xb942add1110689867a168d4a9134a4729772308d5dcbd72fd0855b89721d3644d494c4979f498a4697ae49558b544f86ad2446ae458c4d76c10ee226bb24c236270b4b92324d6ead)
(k 7 10 0x17233cb129a42ae5ca25c97a9b152157ab72ae4bc4a973214b9215bab44a8f543c1ac934b9772156b042ee6a9888752c91a5c4b90ebb96867a16971721f56256aee4244d0121e5dae55f0b9589b49da16838ab549192344d2e8a89312e5bc7e9645456a5e1648c97a464be1614997a36269708d5ca1d76fd))
(k 6 9 0x1772f3045b98227cbb6ac5445435a16972edaa60c844d8c79d9770f18e42d3e96a622167731c4da564627e5efd))))))
(br 122
(br 124
(br 90
(k 6 10 0x44c3d93645c3c8aa169f13e0ee52d0620cfb0b11b139ca8c4a895406a624cee25b395353e1dc9f519394c497a8698d3480cb5331b0a1ad94344d16a58831352d1f636b72260da9b8793ec1)
(k 7 12 0x87b546a9f45196ea912a28cfac122a9e835845c55432f0a2a5b0147a862ee6213ebb50c6d1a09f97cb51312d54c3c96c6c548b722739338ea4193b42d1b4fc54fa2d72d44c2630b5788d1b5770f05dcc51a96c6daa99))
(br 114
(k 7 11 0xfd22615ba0c556e4e5318d9137e9f426ca3378fd45ae48a88a8f67d8d96ea90ee4f93b43e8219e1dd273da3493087c9cf69f998b70f62435b5bc3d1345ab467849c8ccf2262268fd0cee47e4e7b56867a4222e630f5b84f6ce5bc8c4688d3b86715c9321cb7a993d5352d4fcc636b5)
(br 99
(k 5 9 0x1f4ed4b87d23662234b92862aa31165cbf4d510a0fa915193ec1)
(br 144
(k 7 12 0x1525ac6c468ed0ed51a35522624999ea32dd6b391da45513468752b70f22a1f6b69f9784fcc636990bb33c974581b6629f4cb541353243d6a3e8464b59c9f52a1b4ed4fb0448d2f2631b469314c84790f988c125e3e7b13147cef1b4a81267b989833b11f479831b4f91347c1c451264f6469aa51d1f1ae5f3104cd6d133d91a9785bd6c89bddab2330516ad)
(k 5 7 0x2b44bcda4bd5a9921e89a46ed15a988ad255822b4c18f8ad3b632306369f)))))
(br 128
(br 106
(br 94
(k 6 10 0x8aa7cc705196f53988af25ca32dcd6610a39d9318d8d71704d8a88f9ac248a89e9179c9ae4699889ccd0f11b1598a2c4689b38902b5)
(br 86
(k 6 10 0x23e612326d1164a93124699a2c959e87b22cbb9ac5c8f90952cd62132745c536971f44cf624c8f93327a357623ecf177310e33d2125dd36364c44a8b7adc8d16e5)
(k 7 9 0x21e2e45516a12462862e8da543c8a18b8a148dcab50815a899b1c4596e123333d88accd0f17509748295d578e55c96a6d11f4c53e204a2a2a8b508cf4c52a23c878bb177458dcc44f6964c916a109bc54b2b57c945117456668b0b238ad5ca8d)))
(br 114
(br 141
(k 6 8 0x12a2551aa92b44f98e27ca916e4fab4c3332722867a2f45dab6631727a07ba69b459e9a8d5082de9b4156c240e2ada28cf3e65a10e47b3e7a2b4bd15a38a3662b5)
(k 7 11 0x4cc9bc8c5e9314dd1b1717a22d1746c4c98a462359e3d82ed9e4ba349f08f379ee3e1ee26ad22e48c3dc7d6a4cd1748c1ed5b1f458b921248d1f45af49183da2e3eada6adc263170f73346829c5c8f88d98ccd7a2631723e22c9f17645a3663335687923456b3d6b11))
(k 7 10 0x8bc6c888549ae368d0651349f8891f11a5b88fa36222849509598a3637158b821d1f1b0991774f8dcb5f2b52b45a856a5c9188ba6adc2253f119a93345caa94647c4427e7625cf927eb6b716a7c93d4c62e2a6b547c6e2abd)))
(br 140
(br 94
(br 106
(k 6 10 0x1b4f113e8525c20d464d93f1512e35a1625e92454da42c6b78a2c9d9168784b90a23e6a894f84ba6a8956c241074d107538a854e2a9f38ad435a2691898d1d1f1ad2f17)
(k 7 10 0x1355ac6c5a83b50a8916b154fa3c2167215d3e1db39918951f52e12e2bcbc830575a9db3912a38a7e2aa313b0fb392454616b1512e46e2a7d2362151545a253eb70ea25c89262851124bd55da4241db37a59ad1b0973693e25c6d58a2e6aad))
(br 99
(k 4 6 0x304ed04f9f4955888797443e9e7d45d42d5)
(br 139
(k 6 9 0xcf13ec11464f8c14ac144a96e27c67a540e67b4a93145d0d5aed01b5769706d44a7c45a865a2549da969f2ee7a25c3da544ba8e5da2d5ad5)
(k 7 10 0x36b54268851829536ad452d6eed116a58b5426768dab476836a7c679154fa8c1b47d4fadc3692a1b53ec15a8b90da1b53eb509b0bf3d5a841ab617e7ab54f9f45195e4f87d22e7a956a8989829f0ea2d53e42c8b1ec8f1632f4abb49887b1c46dad87d4b81869b094a8858b7ad9eca69b44c67691a161b6b69745b555b21))))
(br 86
(k 6 8 0x7ea6a768fd4d516bd0d5889da2851f2ec919828b7ec5c6a9db21117419214ba3645d760bb988bb4ba34486624bac516484999da771da970cfb08fd4867a55d2198c5cf6e5)
(br 80
(k 6 12 0x750754ccd5fac70bb7ec5c4f5aa0ee3198f41051d464bd54ea5da64439ee1aa46ce6165da2d177ebe428c31e66d51336aa2ced8a83198e8722c1767b9ec5c21442a1e6a23421d16b198bb5fae5)
(br 92
(k 6 10 0x67aa51518e0f645ce4bb8bc148bb541164bac58efd0a925e2248c45cc5fa0a32de673508b7e9ab5d8aaf425f155188aa8c45a6daa08745a6c4bac5fae5)
(k 7 11 0x7691b72aa4235521caa95e8ed041b1d3258b5445a2e7cad48a863a8daa87af428d6a44552e53ecc4769392c458b560a4e43dcd5fa46c8a9f2a307b8b98efd1f258b545a9aa35562e59e858bf43c4b16a8c71f263ac5fa830aea2dfb0f0a35a8fd58b966295))))))))
(br 123
(br 122
(br 99
(k 5 6 0xc12663d90f9d93b60a7c5989f929fa6a8a327d830b)
(br 89
(k 6 8 0x20a99a7c4c9fa0ed94c4d5acf0ad91848ab4a10f156a2e26b70899f44c9da951e2ad9c9fa2b49f1da99206930b)
(k 7 10 0xd54cd192771f24a7e99e6093b1cd5a50c8b23f3b6ac3c21ead4f889a8d864143dc3c48e53135b913102919db0b09f1ee16ad11343d87252468288f2e61e2e4f189ade7ea90b9928b95b8b525582264956a85495a60d4c5b982b913e2468b56b561e3546ab0c354f64d91ecf08d9c9321ed6e1ee46a91aa15a975b8b915ad591a2e2721)))
(br 128
(br 106
(br 94
(k 6 9 0x7b22644c978e81ecb2a30de2d4b29b91d5425d2b5ba2e26cb38c39ba8e466b12b4f96e22ca692f092d6768f08d3d92e12c2d6767b4f89f30d371f)
(k 7 11 0x36c3c509462b4a337c8c5095acf0ad938286675b8e836cee3e2768f1428fa241b63b3126a848b52b4a18eb3e569f12a678a32462659e8b358569ec978f8958f69513b9f8216af5d4e6268b988a319e5b2d66b1864f91d67a2c2552210b3b10b132f85311713399ed431724645d2350b1c45d234688d5a82dc7b2ec5c8ba3542f9))
(br 126
(k 6 8 0x2143d93e61a544fb1c45c5bacce644d2b47ab44688d4298e45d2ab91534f96e618b98b85550ac70de4994630d36b991966bd)
(k 7 11 0x1728bc442e64a950818b937549663e47c89b4f96e23b2b6786d12a54b3cf99da3c61ae64ab516613754967118e85b93f4ad9ea90b75cc5c23d9e5bacc9da5611d93cac19f2b9bced1e9f92ab423cde618c318f238ca2e5688b2d447d1d2d6a68f2e56e23a61d5447ad48e9332d5173d88f4f9873588848d4625c895bae448d46c707349c7ca4e565b88f9b51d9da3e4abd)))
(br 140
(br 86
(k 7 11 0x789731710b5c8b93c64293098c4de2115723c4b990adc859da22eed11e76c2d2611e7b42d9e951da2449591a1624a4a9cc49e4a42cea8f6783991e7525245de247c956eb30e626a8b9cd161e317a588f3c4609ce563b423e4b6385a7c9592b54d3e1272b1259488f9a88f3c4b98edac4d51676d4d6e1733f25278ace2e2c47b28a4b9271d07545a4ab99187d11e8b2aa47bb51117247c9616bd)
(k 7 11 0xa30dac10b312a5993f2550bb4429661669f1f41ed3eb711d4fb050224ecf14b4ae4e4da7d1e30ccf126c15cad44f8b3859230b9164ea4292b0b12363973255181728561a6c6193f85a2e1e2911f4f6a324a2d4b3389129f88878972a324a5a90a598fa44a7d6ebd))
(br 106
(k 7 11 0x8ea84568ad3e8488f1569ed422722debb1d15af19887d2e49196e1f48f0b778cc4f6ad90a2c9295a0f717788b12850b26a33e73177ea545394629ca32862e1124aa8c147238e9faa185b1c26ca316e2450b45cf6ad9f845ab41bd5a4951d3ea8c13d8617251d551f37a6e46bd1324481bd465acc426d6a28d33253e93d272fd29d2a0eb5d2344e4ce48cf48589cc8cf64e5865bbf542f9)
(br 126
(k 6 7 0x33c2b57b0b1f223d2a5e85692ab367cdc48d174a88908f85a5caa8ad92c8d7ab914e5188b8b846a845e92a42a8e16c7)
(br 118
(k 6 9 0x8b19e0b34d6ab293dab42b566c1047ad478d555b1117a2cd522a59e858a12b4952a459af65215c569ec56ac45695259adc54b0de325)
(k 7 11 0x8ba6b394443d890bc56e8b1326796eb316e678b712acf04a9ed9e5bace52116b75c8889627b0f61632145894a3a8b9ed66b778c94067a3d5223d66ad8885cc463a3e4a92543e56e2a4f967a3cb992ad42e56e0aaa5e3ab98889da1688d54919661ee231d08f3d9295bcd55a3e47cc2c2b4955988f7cca43e546c7051b0cb79f91d91ae64abd)))))))
(br 133
(br 122
(br 99
(k 6 10 0x146234937ea2c24a935188713f4724dfa7d08b5089551ae45183ea3c3787b3ea7e4aa90ba7c88724cae927253e88724d16d508715d3ece52a2541f522d55193ec11279c88f92982ed)
(br 124
(br 106
(k 5 9 0xa305764eb33e91a0989b4e226abca3ace5a991398789ca4a7d2ba46a664e26ec328e9cc965aa1)
(k 7 11 0x454c30ba93a9208337d369e4e54d9bad404fc9cde7d5493709f37c9d6b25027c934793940ad64e30c61aa49287d0b28d296574b2819cad66ea312d9ba4e126514df270b50ea9347cde4a43d2709f46d1425a7543cc64fcde5e51d371314964e27e6e23492ad47d1378aa4aa116a3eace8f4d12792849cde670b39be4e77b5cb6369921a0874e64eb33e84fa1c5250243d1e4fc9c3e8b24fcdd6ac1))
(br 134
(k 6 11 0x27c10b379989f61c6c459862ed72fd09751893c7542d50499f495519372553ec109f9b8cf11e469bc9327d2f93846c8c2373730a4c4be4e6f99846cbd1609f97c9ddaad)
(k 7 12 0x23c2e64e7b102768819ba8c264adad88f2b6272f26e0218969fa79f427e4eb513756d494c63a9929a8eb0cee2149bd342e5371035b429331d43c6c519fa4bc4ac6d322268113e956092746cf124e4ba7c93b3d5a22c9722645a8456a544a92d117398991d80a65aa1aa87272548814bcbc8d9ab4712a2d4ad3048da644cb568e07537a6425a754cb564626496b04d540c9e92b3))))
(br 128
(br 126
(k 7 11 0x22d430d0c751c63c8d428521a15ec72cd3208b2eacc21d164cb1d0d50b5423d3e5993f33c974dc1bc93a2c5e1aad0929668f186b926ed59584bc7c92cde1a19e5099433e8a92ae42ce72d58b8b32e448d0e49a858e9513e1176aa354613791c955a28c6a98f5d22e63d2c639173d967394a80c25f9ba2ea327d0a22e7b1259ba2ea318688a3d2ebd)
(k 7 10 0x93a6eb512a23d1b0510d11e9582861c357a0b3a3cada664e9bcb56b1b052d4547c9e1a0368de8f93a6f2d5a89696a2d64e8f5ec945094d9889caf64a2bca32861a4c61e018ed6992d68a8d16abd24a30d2550c364ed5))
(br 118
(br 134
(k 7 10 0x5e92a9f0a9285378a89f2a44393ea19383aa7caaaf43aa85472515e5193e4944494675215531113144e4e077469264fd166e2aa9749d134dc8ca427895593a565e2633712f2114212a65286632792ab424d625193e1374fa355ac1)
(k 7 10 0x2862b4717656cfc265663f52a11e59bf5422ccbd1663f57a8f56cdc88858a54455664aa85fa0bd98bf51156bc42543a92aaf10a9f2d4a14785ea3c10a4acbd7af131d4626e9f10abd04b9667118412d2f2f4abc55b19))
(br 126
(br 134
(k 7 11 0x24a215871f08b2ccbb27e5e8712530e3e22c4aa7c3ea4a2474f44d16bb0ad92a4688d565e9714597a7e23f254fb1c4c54956a56aa95910e53928a127c92ab424ea32b2221f29549d54fb37151516562857627c952a233e92a2ab4de2e42fe8d9f92d67ab6b24cd4f15b372a2a2cad2717)
(k 7 9 0xf122b37043a566e254a16aacc4b8a30aeada38a34266ebd0a1789aa0d54ccc4234873e825d5532a19bbe4508458f659ab5e2285aa28c4aa857317125096954c83e6627d25c51cce955884aa64bd5186aa2c91a8e3a8969907d51885455168d1374fe4619c75a3a1d42c7))
(br 120
(k 7 10 0x11597a22bd23aad0599f27d4c92a1032d4754245c8b932b356b544c4b38b819cfb159784f987158d9458893345c2162f1d568a32544aac41f5661f58e0eb2d102206d71d8ba84131a792e7b12a6f8bab5ab191452057a454852563610ac3888b58df2f14599c4410a24d2b3f8dc5d5b0d)
(k 6 9 0x5a831e8e8f5ec945e95d4c845ca5a9327929f54628f1550b54143272f64a25497a4abd51849e564fa55822bc49d224552795a8c8da4e45c2bd872795a85ab0d))))))
(br 122
(br 91
(k 7 12 0x99132f9132a90a99cdca54c6abe50d508ed2d55b4f8b91735b549ec5a9724f88f4c8d50e66d1ed5a085869447b54a2c354b95682e51685244ad2861a21aa10d5434f6ad2d46aa1ac14f8b50a786972ad14e3da85ca2b4ed1063b51e6d0ae4e54d29b4f3b63e7b54cec1f4b57289296ae51395abe5422d5322b4993042b47d3090a394f939ad53e2621ae7e6d0faf908f9f64a47d6a619ed531b)
(br 103
(k 6 9 0x4d97919d4ec1040be53216af927d823955b372e427c22d2a22c9f42a9d821da53cecbb56c3422c45be54226a42a2d4e4cc50a2c4caeca389aa664e9b88b1cc8553ced3ed5)
(br 97
(k 6 10 0xe508190937549f29909539572fd12a3950a3944a9024e532f95a88512af9508f9030a65f2b54f87b4c44d9f51f10e0f73f48d312ba15531b14229d2a4f88d88b96a85f2d5)
(br 79
(k 7 11 0x354609f23f4c111e60aee6e3058e13560aedab43060cdd0d31d36436672f08f4d8d55d89398f4d3d876902993f62a14e8b26c4350a4d5aabb60d4c4744ccd4f6264b560a5e1529b09b5a84b26d32f913226d6ac1a3c6c4dd021f49f937185f242ad43d8bb7ca66361324594f3523693568ad234569b49398e7b1354cbe5aa0e2d503ca561aa710247ad429e6a86ab5833b)
(k 7 13 0x264d515a4c9aa15299579dc6ac9c9398f2f21a4cd52638a91425494eb5c4d160c15ca2c9f90d8a90d609f254d4c54886a1582c74d860ae4285f2d515e54942c7ad8af284a9264b58d886a843e96aa921a142e55cbf413536aa636991362e442c354ec191a1c31c5abe6863041368f5abe63649c15ab522d7222dab431aa304adb564e7b10e394f9a3c6e464dc569832729c50b1e7693)))))
(br 128
(br 126
(k 7 10 0x2dc8ab0ccf1166199f131865bcac2dccf728356668b10e48b0d7b110f65da2a19f258da571701ee1a638916aabd7a11aa711a2f449b1d0a9b08d1ecc34da5572126e512646ae46796e49893254f646c355a0c35ca548db943d88714f4d4689561c347287b4a8c322e7b45b546ab1d4323)
(br 114
(br 106
(k 6 9 0xa713146ad4959274889da32894faf42de6614c8b91a7629c8b46a84359163d88b26224e464ac6b6795b44cf661ae9355048dd1c5396f3b398cf16c499ac9da829a9ee4ead)
(k 7 9 0x2a686a4c9f2467b23c15250ae646276a1152bd19e3dab69ab726e4691e11e8d5a84f9373713ec723d7a56c445b93e2dc9f5688f2dc2456e4fab4e624ccf27c48d178687b27ca6a107b5b9264ec734fab50a33c1a4734fab430eae8b9ec8f061c7d5b3dadd531b))
(k 6 8 0x10d41421c4da665ab526e2a6365eadc5a85dcad31a69415344c94315468aecc5358689511595a7d7ad5)))
(br 124
(k 7 10 0x1052f4fd17a729fa265ab310992de3a729151163ed75aa22c7b1ab2330cb77ea84849865b9152de8aaf4478c345ca7398a745e2a957e884a2e24f4953a558213b49af4952bc4aa9c3f9162be4e30c95a9ce61263f87f53cec8b8aa85ab0d)
(br 126
(br 134
(br 145
(k 6 10 0xb126c5b926ad03ba150ea1087508c74dc4c5787b1874d08b42a1d422344398e854dae422a8d2b431e9aa14595e4d846a363dac4a126d0e9512a4555e4588d4d976a7)
(k 7 10 0x2dc6186d3056f2b1162b453a15535b88514e9512aa1618892144fab426e664598653a559f3514e29c4d87d255624bac9331822b59f0917245542c312a568c333d0aa79a9130db2b5bcbc5696e3da361ed1b4284aac439ab4bb678d52358254c5dd662b17))
(k 5 8 0x3d8b94d81ed1eb756af42e4f6136873564613653ae586254ad67b942469558845c8d42c7))
(k 6 10 0x67ab52519e0f68f33d5b19027d0ab11ca33d0aa114d3e8da6794948512a95b8b70e5256767b113254f7231ca4fb3d5a0b724c8742a9c8291a9f126235164fab5830d)))))))))
(br 115
(br 137
(br 81
(br 114
(br 123
(k 7 9 0xb329c9dc5c46cfa5c9422cd7b2524a9a9518e92591850a3446d431d0693dab66218d1767a144c4f98d81f4ea45cc622a90b31c57a22c54c051a5c81eceb1d2327ca3a8d50849916711168d19e3da155a0ee63c6c59a6c2a5f259a2cad9179d9ecfb39)
(br 124
(k 6 11 0x2047f9ec4ec7fcf62a0fa3f8ea8f3fe728b12a56aac45446ce5420867d5eb1c839822b461a2e7d9c82850209eb54798e7d2f424c6f47956ad92d2c2d662568b52f4ad23a56a864b1b)
(br 127
(k 6 8 0x24c4568e15b5d49a2c46d2113146b068e2434b46d26b50c64550730516a720a8887d908ad1f5821f41f67aa18a83e9d4a131c96a7a224d2183213ea2e6333)
(k 7 10 0x4e450973070b99cb048c939475431512f4e51d8a88b60b1c3058e2249522a454b33da85aa22a67a85560a19e8fa7b5cccc6196a2d48b478a92e4fa41c9ea131550a1b1b2728a97a2143d9672d08b83917354f659ce44d820cbd16434d59dc56ae16b1114e619235aa2f3926307a585ec550708d8aa0ea1223310bd6aace6701))))
(br 134
(k 7 13 0x1311f325125989ff211aa808d59883264acd0ea92ab47fb55122b56667cb47c8f9292a898635533013d8f933d563552585c9c4a90a49d356a8aaa6a52d2792ab5f309147489922648b4244ee1245af6022f45e9e3473264a51c22d424cc05ab1523a8a99e07d4cb3492af430ca4a6525a3a5492ab5f31b)
(br 94
(k 7 12 0x1ab0112d356024e4ad47480b55250951f5aa7b7bc8c11b3ec6445aba99cc5fe1175304322ea73921245b56031524a28e7fa2c1c50145a37538ac1c8a88b6a8455165aa3c8ba124592f4e56a811024ab560226b390ad94c95eeb3078ab4b58ea2a1e45a9f4a58758daaa951ee8dab64af9)
(br 86
(k 6 9 0x1011aa19e8f2e4d57b86a9ed0778c5c4783aa3d92495e226a4a9ecf16aacc8485ac6e6a16af146e3a23d1b3c43488b38aae4af9)
(br 102
(k 5 7 0xff09583883a55ff211aa4c50778c5c28450bfe2a08b46e2aff44b1c4543acc5124553d5552af9)
(br 106
(k 6 9 0x1ff3130460a54183053de724ccf1102f78e867a853180c5c424f1475014483de3a80a2445a3715508ff2547f9f582c70a18e8812644ca24574fa3aa3aa124e958284c902b51328ac7602b3)
(k 7 11 0x2365d5542ce6693c0445a128d9f460aa69b88da72a13058e045d1e5f154e52746df28d092c842967b9175d92be4fa484f10a18b967050788756088b8dc94faf99c899975172cc455f28d1672d80845973212027b9e3171e2b311b08b8dc94fa296f13dd1b50be63ab5)))))))
(br 123
(br 89
(br 86
(k 7 11 0x7b1569312530a3c494c21327724cca2dc92a64929851e4745b932499493e4953dc95e2424445353d8a4a0cce1ecb72555a444191e3c4f6a907b4c8f149818582932651eb50f6184a5c4496ac254e3339478715749494b5766a610c252dcb110559a9350caf99298a72ce5563151114712d62498f95b8f955c95e28b)
(k 6 10 0x47c94c1045aae222456e608326233d4b492a7288c7532c516a0c555a2c7d2d43e8a925652559ee2216a932ad82e50ea7296a2ad222ac628ab92a456ebd))
(br 85
(k 7 11 0x47c8f92af415b255e98ec5062a2d7a63b542b48f929aa88b942358a494d53352a548cd11d494dad56385392145b5445c442863a474da56c95cb311aa15a50c94c372b3c4d55a728ad2658a2b430d8b1d8d84ace536826a2cc78eb142456ebd05b1e27145ab64af924a6a899132c76288d12215a6147c944c55a62a9dcac1)
(k 7 11 0x60ad463b548bab49a9ca1ec394cd3daa6224051d1f2cd1f2c54c866aa42658af95bb0c47642959f222c495321e28b5bbe4c76292b08db156ef9132c76688e9f31b1163fcb9918917cadd7a4c45897af933c4c45ebe4cf9290b1b08b5496b117283153190a2c214730e72b0fa62a2e46bd0b595850c8c58cc516e5246574e598b1daa9b)))
(br 99
(br 89
(k 7 9 0xf122305394415114ab149791178911067aecbe0a22c45a5e9cbe44352d97c058a9911d628c524a22e7a9582b0424e9521a9936899a54a139872943331433925f15458831431d1334a9424c99de24cc45516a123a8689cc154136a6602d5)
(k 7 13 0x122d51156aa8414292c5454be51e262f146c46ce53e84e52f40a6a7fa1c8d45c55aa1f31b06acf48d3387532637152a5329b11b44872bfe2a0f14061a21b1b8aa548a9f2cd1018a8cd24cff7cb153213380cc43160a1172f80c55aa3544ad5d45932574997f8997cb1582ab))
(br 141
(br 69
(k 7 10 0x4452f47d47276a3c5496a6a728bd3962aff0a972862cac4f542e58a9830522a8ea0a26d7a1476a98b3d4764272c1c3954207d5ac7461b96620ea8ead447542e508f2dd3655af64a0995ba6ca117a4988d9c88d24e3a72aad8a18ab718a6691a998693504b9c91f78c955af9)
(k 7 10 0x20a2f5f32520e4161a434cd7ca645497a0cd33ce5f220b073e5cab51f25e84ac150718a4a97af9928a94c8394bd3fc1c498ce474bd264fef95acac8291541456be64a41478c346299a56be53239612ab05e9fc5ec561a254286562161aa91625a88554b960a23ab513255952cd20a728c58ea1a21a92ac4ab5e9fdf2c3))
(br 147
(k 6 10 0x24a9515b0d16e5490d4cb0c2f52a889aa20a7cc94d51f2c12de562226a982953dacc41460be64a2f6121caf930c40505868ad315f299424feab)
(k 7 11 0x18ab326b6f182e51ca444339073d13d4a91d1f542e559b5425eb34c55a2f56e1cab388a0e1155e897a85caab15a30a222d4bd2ba950c2aeab67a284bd2baad72acdab010c1334bd2b42b582e555bfc88a2e3552598a2a3546295a2b56b115986697a569846695b1109541a5656cf60ef1))))))
(br 133
(br 134
(br 146
(k 7 12 0xcf5dcb45da0e67c6c5199e2a2910996aaec4cabc4aa8d67270a5accbb4c8a35e95a0f69328c51b3c4a8514ce9935496ab57628a7b09530a3d5e2f546b393c04a38fe968b3a2943454b328628e8e51e8b2363880a2a9348cb3286454a6598b93daec59a462f4c94da8e9619250e8eaf123a3a6e3628e5da0c8aa4c67a8c146ad969452f49557ace4efd)
(br 139
(k 7 10 0x439273f27eaf126518a3678ad0ad15a9598a4c67a2aa378c6c49d662cca380b540a5ab526af28de22bc56cc42a2acabe6e2149598a8e37072868a880992c71aabb24eaf5989f95e50ec664ca52d49d4649d294b485254838af22c9559d14a2c5526fd)
(br 76
(br 174
(k 7 10 0x2bc788af8083c95e7fc9d2b1125a93898dae024b45d947271064dd77157fb5459890a55462b42cc939595a9557c1c455312bc59b1c25526255673f9584db1c64a8cbb20d011463555e1d50163a564612659875335473f15659946790b33a8a34aabe4efd)
(k 7 10 0x8b41c6c98a7e2a646c715a4598e931fa2569578878a54fd24ed563acc3d8fd1fa6ac06463f50150d262a498a2d064b4515e2ad28afd25a93b5566bb04ad0c48cdd362248d354919386ac8dfea30579472712af1888bb45480c9daa2cd2313f91a8c25646af145958428ea32d1662bb0d551c9dfb4f))
(k 6 11 0x33bf4a5a4e1fb31b1a7ea315a4a8953fc246ad7fcb5154fdaa0959fc8cb184a9ee7f2b7e883256952634b12b4acfe0e22ad5262a5891d14498ad59946959fbf69e8b))))
(br 128
(br 126
(k 7 11 0x5cc5c9395e55acc246bb22d1a3a851cfc8b42aa42bc59c9d1e2cd2b559175ca542cd5e458ab2e546bd11612aa38b84a9e457916a1598af10922e46a35eb54494da26e464994609ab35546522ea16a842c8ca35e83da4c3da8c48d2baea96548a393acd2ac7)
(br 106
(k 7 12 0x15f5d49c28a98a4a9523a8151c5c5d88cab51d9f86121c54d32bb15a4c9425752aaf28e6606d3da6415d556d6998e8509ed5aaf1321ed5aa393acc167252674d368928a399a841461b5676b93a663ac713355830a548b5994d4944fe467b12740acd46bd)
(k 7 10 0x45b145496651ad446c142e4654acb307b959672d5a92d15e45acc1669996b1d8b1111a1468d8cc1c2555e0af5a95647ace4e2cca30b357ab62e24e08159a665ac56392731c20e59d4e66102b393a8d7b25)))
(br 131
(br 81
(k 6 9 0x2b4952e4455254756a56acc468b94956a4959b21163234cd1258dc760a2925cd8c4aabdfb172328e87fa543ec662a45c7fa2c8ba548bae5fa2e64abd)
(k 7 11 0x13e3f4cd2d55212398ad4326a7255e89549c6ca9892d4d239091d1e2ad485260ad142569c456a56c6931aa2b5e23c4d5a4856bc4aeb552ab39f8a127c3c5faad0d52f4ad789392b50eb312b4a95aff99a2c235aa6698a18c830f1454fdb1cad2a54871494b55e86a98a56a2c82a2a4551a8b8f14548abf6563c4fd56a5526102c53541955a23d2a6abf47e8955e87e9bd5aa5bc566af))
(br 140
(br 123
(k 6 11 0x28c8518e4f8b1a7caf28cb34ab047890a45c4aeba52672b392ab44948b5588f30455ab566c509cacd5a272b35181173947946b31472392af48889f2555acd)
(k 7 12 0x90aec5ec6c6284aa8d9a6ab1c6284ac445e92aa36685d95e9fc5c51af45197657acd5a2f4ad284952bcbb28c568c7508b3a568b4a8952f54733056cfcc72ecaf5992d51c5daaf10cf214cd0851ed26c78d8c715d92a542858ecd518af2ec91176518bb4f91b3151624d8e8d12b57966235469560860a8c8b93395a2c42a5451899c547b30526c70459f6725dacdab05))
(k 5 8 0x354c1183215d892ace4e106bb8dc142ee862ed0635566f1)))))
(br 97
(br 131
(br 141
(br 74
(k 6 10 0xa92bc929257e9d47e91f869413e451c368e9122a2859a435520758fa3c932c4a93993324a869fb4722a9357cacc9)
(k 7 11 0x4754292ad450b148e8a12c2af6290d3e59a8115b10afd50892a1aa311286a64a1668929f4958f98ea856a26419d32b507148abc3e6b6a162a2c669fa8a91227b05292fd50846c144ad0afd5c88ea57050cf51d1a116652859b4586aa43c51e10a5ad1c8fa2d3628a42c34b95487521426a4a7d24a712e546bd))
(br 87
(k 7 11 0x4345e99b090ca86bf45e8f620c910818bc05173321a45d0d8a8a7ab90d3c67e31505334bd99cec4498a335054a945264ad92a8f8a89323450ca4a39268f0e624d1e957e8c5334bd7888108b4c8a73dc342f5224492645bc67e23c47c54f119a4c8cd2f4c53da9c5a92a3c51562a4ec62f4fd33451516335523352a73206672b)
(k 7 10 0xf1054942fd9492523e49a561a314a113250d1c5aa4de32b1422d4c53f56614224c599752b0595859a54a1948c52f502264a90ce48a85e33309522c8ea04c921278af433612f91025ca1b3f9d880a428b20264a42950f62550145aa41f4952e4ea488b980af666a3)))
(br 128
(br 145
(k 6 9 0x1fcd645ad45aadc8a8b57297aa315d92a3a6296e3941ac9b40af547371fa2d44ab94bd51ae44a8a3264fd5783dc44a5bf64f0d)
(k 7 10 0xc94c864c5464c953951c5c4ca7215f172ce4b271171ca5ea8e4a5bbdc8a93288945435fa2a47eaacb72225b84aacdfa7304d5fa88c34889fb6147abe4f2b16a4a95212ac5559721531f0ab59b144452f59ad532284a925447d2a728b308b9ac7d7aab2e5fa1ccb5032a2d52e55b8e52f44de2a98c5d4733))
(br 134
(br 141
(br 124
(k 5 7 0x2aca314741aa478a0a9912222492a451e51af42ad125088b4cb1426450a8e8e2665695)
(k 7 12 0x18b1d24e2550a255532b1492545194342ae4f6e515266849d950a19b49153518e8b7162850469feb2a4aa4a372cfc2a4255168595888aa5cacf13228e85508a1988a30cea1678af2ac57a4495a858a4dc7b5ebc491a2a24492c8d1533e8e4449a8a120c284f6b94292b4d4542152a5ccc656234a122aa4aa59210ab9292a696f9894727a7f50e4610a9567aa5cafd))
(k 6 10 0x1922be4a51c5c1fcaf28e4b271112dc7292afd08f1edfa5b9fe4e050d2df24cc9511135b1bf55f2b0af17aa392864a84428f6950b93dc9c5382ba44e54a972a316395abdfb23))
(k 7 10 0x14e508e67b46cab0814c956b316e1328339636f912b888b322d6e0a1265f21cd2b2b8dc1445c9518ab3146e501434d42cad2a27e7d72c6e0a2dc156c572c442cccd18ae588c8c21442aaca372c6def19))))
(br 93
(br 128
(br 145
(k 7 11 0x4e4a946a8c4088ebe4b3978f9394b351828d66812e622b50f62cc8e92f96b1c4b6224552d97c3532c5057c555214e4c95e45c561a099509530d0a14c916c74284351aa910d46a85cafd09690e84b95fe11ab5395723949abf44d5fa132a14b64a7f0a7438c5469332f86ab429e1a4351a4344db957228ce52cd6a08d84c34b312646b955a2bc8131ca49022f75b4bcdab311a554c70f246a2cb397c3532d5)
(br 153
(k 7 11 0x9da7c992b4d51fa6a8ad35512102c53f4ad132d559dac5689fa34ad15ae58894917335395fa17335132b331c56b95aa7b15a234d572899638d559cbc628b513746b954620a628c572a36221cab9568b92cc22d1b157e8a33144f9b42bcde15f5b9f9467b13e4dd464c95a8916a568814cacdab170235caad13ed58f8d531456846b1445ab4f62b512e5888a3314d51aac718a285466ab962aff)
(k 7 12 0x40d8cff46936455332f22264d5c8a8f62148ba35fa27cc513eb56a9cc4698a1f2c54c8990a9c547b8ba35fa11ac5265aa23f393f47ed5c4cc9d5a831112b4fd1aa88bfcf693086a658a5a95a2d493a65aab3)))
(br 134
(br 141
(k 7 11 0x246cd31441a4620e0a26c328aa4da0df28d26e354a3678b94dc2a3639bb3d157e8993149898aad7884cb34c52b421d326295a837cc5c9092149946112d52146da6858b559e26299314ad789310899ab3c64a62244992868b237e88729a50d0ead7cc943d83bcdd9e244a14954591892ab5f309)
(br 145
(br 126
(k 7 10 0x24442ac43093548ab45693d32a629915a428854551a4ca9c429cab924a4c92524a9ba64ce142b929cf60ea9b26f6349d467f2ae4ca125c854a646aabd4e10e589924cd664b2f02a859a1cca91568a110645ab4ea424b90f62867b57a9c2c445aa4b21d48b56972834696342429ec68491683428752142cceaad15a0c6a726283469953345)
(k 6 7 0x84ab4629154266e53a644594e8489b22c9929e5ed504952797b15324b5091328494f2f07f96c955af9))
(k 6 8 0x993544b55af90916293220c49532b30b357a4d5af11114c97253849be4515062be4a6aace2efd0891ee2249d316a87b4c42650653be5faff)))
(br 140
(k 7 12 0x5c90a2b69ba84b95186d214c51728d6089f0c172a9c2e622518c153c5daa3342ad8a2e51ac10de998e553a2ed5958c50932e4fa1733346846b058a2859a9f10a2c5aa28546c70519f5722348550b9637050b16a8cd424609530a760d8dab2b4f848d46cd31458b558eff)
(k 6 10 0x11513599c44889aa45532c72364ce22e513e53840a368918e1f5027b2cd3231c8d83d9f433a26669f132b36a8a72669f12540932b360c147f8559fe996095a22a9949636f9))))
(br 89
(br 145
(br 128
(br 106
(k 7 10 0x9b5089b4cb1c14b38ab5261cc9326d2a26c938811b6b67b4cabc2d50224e993589924e4ca542664f5b3d88aa6484af4b51fa84a5536a3095a589512c4a97c2f4ad99a12af30899a54e6264a19c844af449902b50f25aa64474ada7b332ea862a8b)
(k 7 10 0x28d2b1ee9b10715e9912da9a8d6a2dc4d88b26ea6a35ea042551617a4abf4990abd7656a5916ad578ad125409253aaf48484da64ae26c8b67a55470d023f2facc55274c82ea65fa728950754d92f3c91545a658ac7))
(k 7 10 0x57c1c518b72658a109a3a8d2a25aaf49d5b0d04ab94e66a873518a91cc24d2ad55782658e51a6c4c95a116ada2a0c545425e8a32bd5b2518e4d89924c49abe562b4cf27f1f45a561afd073888c524abd2b632f7))
(br 123
(k 6 9 0x4146296e60c648b8c511d62a644da2d6e16e4cb14bd0955151eb50b59389357956ad9291d1452551e63c5dfb01)
(br 131
(k 7 9 0xfd4a50d35438a4a47c934abc406f4aac44452a7b2dce73311240942489323248a88b78af43562a78a668e1cc8107b4c88b4ab566630480b5448b1480ad43c478c54ba869fa952667ea969c90d071a292b2578ab526af)
(k 7 11 0x2b288a4e996384ab044ab1caf18a5752a6aa2c639f633053f46384cb1d2a11e3c5327e9aac70f6264d61e2ad49abe2f0d1fa6a96a2ad0d0e733458fd3547e98a6aa658e3543987b6aa2c869fa62893a65aac70b52f51e2d5325689511ebd7e895102996aabe2f01))))
(br 85
(k 7 13 0x13e9598e4cbfc638c722c49cda39b053e264304e68b95c14a0a4af90732be6692872cf4cd0854a8c5254da66c9425695394ba254a106aa56c6c53693d46824e56a166a2e0a7f86d2428d13ed53344aaf419b5b9aab4e584c64255461268fbe5062b4e50a1cee8e56a3af11274a90a4ad1d3688ea4ca39f851a7d1d67c146297a1472756be64a13e569ca894fccf0b75e99a13f1f24d2a4953556be6130d)
(br 134
(br 146
(k 6 11 0x12333cf919e91cdc668af1cc9b4a8795ec1c9199e7cd0c6697b1d0a1c9df278ab44db9456814ec28a8791746998a55e2c9)
(k 7 12 0x9b9d4850cf789f2cd066cddf30520ad51f249c7c99e3da6cea4f992951724999e1e24aabd275688399f5119ef115a41be63a4dd3b728839f28a9fc4566e5c87b4552a93083a86b692c7b1cb154ab3ec664c5c9a9aa729234185ecd485354e59b87b247074a9351071512622a8da3a55f309))
(br 140
(k 6 9 0x2b4455fecd11a3fdaa2559b21099a851a6a92345450c159ac71157f9154960ebd02ea5450a344cd418a90a3996d5c9f60ae5)
(br 114
(k 7 10 0x139829418e87d4ce42b92428e895152399f68207d548e70599a13490a15a95a15305455094a89f22c9b4ec279528abfc498932793e733ecf4255163f5153e91515359ce6fd998732a51d12af95aa2f310a11f43e92a4289fa5bf4e62f53725)
(k 7 13 0x10516a2459a24d5a6482b6c6931fa2259a56d646692556b253e284b923ab527a92b35020b982ced524ec829fb632b4c94ac5c23c7d0fab94960a4c5252559b2119a5a905262fd4a8b54755a12a4749f3ead457ab64af903dd0c8f7e8f19e9094753d5691d5c91d2543ed048ac5c7ea2b339889b15e32537674c64abd))))))))))
(br 123
(br 97
(br 131
(br 124
(br 106
(k 6 10 0x91092a7d22bd10157a648d8972454e4c466a4e335173b23e37c6caac2d5e9509727e4a49602b508b24f0127e7a1173149dfaa1)
(k 7 12 0xe723059dae9b1b1161ed0b9492728f254c636fd0809b428e8e42d1b4f9f64a4dd23092a85014089932cec9293154c6e3ab512a8090b0f638a6e6523e49d671b92af4a28b5989375142460b1b808a29fb23102991028d945919c52acd0994b88b112247454acece609b9bc9426c8b9195314e4dd16771d409271132109f9dc95e207da0a73051464d9394593f251454593e4dc7636c5))
(br 144
(k 7 13 0x10b022d0a38cc4459f5731d0f13e91a2d664c6d2a1f4548b69c5168d146955cc144a8a3ad4b9368f148c91cf4fa2a48107145ae42730f51d165b5524fc6d1a1728b2cc5cc8c4c50a2cc7d4c5531b8ebd44592342ca2a6f1d4089f2268b42de2272878858ea2c64a549f8db141f56a1c4c54c88ea6d725c45c98b5b1731b4f8468daaf29c9f4ab541730b9285c92a8da7daa1aab90a740b163abd)
(br 94
(br 169
(k 6 8 0x172ed25243d395cbf46a92a22d7224678cf58b1107b1aa8b46e7b01038d159a1ec4fa1e9ca2ddb190a31ec2e68a8b918c524c5c88562c46762cc42b16371d)
(k 7 12 0x44492a332923224b194dd1ca3a222e4d58ec4c88a3a4758a2e46ad564b3b252354b98e8ed051a15025cc76330b12380a329481f4857897319078a2cb53884fa550b29769292e5fa16a712152951459c6c28e8a1f51f42ae63a2aa8f967231470b10228cfa388cb2912759c6c8ca3eb99289124701032a15722e52e2455e53c7423a939d8f18da7dab49))
(k 7 12 0x4a488a52a3c948ec4c8ea0a4a478c9494a3a92ae5da4945cc75297acec82a62948a34a43a90ab98ec2c3b4cd8c89f51e4a8988ea6498a3a8ca52718590519a7e89b76a27291023d43dbb6532325212b194948cc142d5da1ed2b29998cd0ed334ce811da2459a4a9ce476b049ce31d5a9ea7e8813c5db0b0398db053f52a4151d5a8a126c9f12224b2347505508674d9ec48cf69566c6e92b3))))
(br 137
(br 106
(br 124
(k 7 11 0x2444f5254481e9ed2a3c53248a9c5e90131532405551fa66a2d2a4d5254f41ed2a254891c57b5548aac1e3393e87d628a0aaa955ea8c1ca9b3ead4458ce4888b116670fa919e83ace4a490b9ca449ca2dfaa1)
(k 7 10 0xfab5156c5136b91565192350672aaa1e9514e5089ca3a7d28546202a34a90120242a7278a8ca145c5c405565388e8fea711243c38a44f6ab11d62a8e7e0f618a7b3fa9c488629ecfe31516ab2aa5ca023e8914750162a8e46bd112428895587d51842a9c214da9b28d7214b27a6d6ae5))
(br 126
(k 7 12 0x13554d52e50a972b3c7a92a256a6445ca284959aacc5088b5064a39662f90e5468729227b4a93f12a80af427b2308baacd52af98f8e51010f645c3e6a7c8b172a566208564cfc48be542125334e29126448a841c5164190139491a8216eaa913da5566ab21e2163a1019192e8b8b88b26d230aac750a975e88b9318ea5c215361c48545c8dcab9)
(br 141
(k 7 10 0x23ac510abd08554946e519a18b1d908b525aa90ab2a63a8510a1132d54a8dcb311522859a2a4a372b3c9a95372848b149a93554b356e4748eb140cb5b2acf18ebd532b30c5394bd9283e8f150ad4cd066a2cb34cb163af9)
(br 136
(k 7 9 0x9ad55010b9549671d05cc7552ed1e24c501548a92d476a5566cd044aacf14592d3c62e12e8b1224bcdc4caac26c7b48bc566c518a3c4f61f4c551859946813c43d91259aad221664d5567b80af44d8a9254bd24a659483d92ea32a41c52e4a87d51ad453b15021234fcf6bd12b312cc4594617a4c51a7b17a8942b1556e5)
(k 7 11 0x9f88d1f646a91e27cb144f52a3d4969f55262972e50f18c9721562ae03350e25cb96aa2331d0975cb94fa254f93c58abd08eacd8a6682ccf98ead4cd788c50f154bb4bd0fa6297b390ab5ea443d5527c97b1d0c555842a245ea5d72e551c944e58a7a854bd40cb394cb1516166cd166ed123548a1116a959bd652484f94747c92559b342855259bb44591d54966f522e599257cb15e21171d3b572b7)))))
(br 128
(br 141
(br 124
(k 6 10 0x24a96c7c4aacc4592ac52841432d5a86d1331d629aa24ad55e898b559a3723a18b4d2f64a3344cad65a4d0614756a1331d629aa3559a79)
(k 7 12 0x414b509a47532c512254b34fd29a292d5918d53f63e54c255564d89526d47236284abf566bd12a5e96614259cf6b6284928f5354334f6a19ec8ccf16e4cacc9a0a16acf4a5c74246a16ab34f2254a11254897a27b235052ab37ec5c9e8a4cf6461eca311aa9a68898f8b509523552fd9884a91aab2dc39a8d8a2f42827554bf454add66e5))
(br 145
(br 106
(k 7 11 0xa327a790a128cf6950a33f8a34a93d0713d4f35d3f45b942cdada2c5a8a19e99af91564d8aeaaa8d5ab9456d462248d5588d2444894e2355623547673584891b6b628a725c4891aab26c4d88d7e9ee3e1466b14e5192a29c978f8a3ad9ec9b0f625471488734491146aac9da1e56cab8ea2eaabd)
(k 7 11 0x2cc368f962aac2e56a629ca1526b3157a172e508d55b141c4b9358ab2e6aa62af672a319a18aa35e93711a0f68d629675542ca8d7aab72c443d8c52d4cd45972b723e0e76b19c7b599350f6955e8bd728bd39572fd))
(br 157
(k 7 10 0x315562d4c57ca2e4dcf9394bd28b1751c948b8b52e5cab70815a98a2d4c51453db362e057aa84a98b4d559ed7a0f68d2d425a7b46b142acf6bd72c448e8b53685552244c743dc7d7a43c1ed7b1f72827ed71f7c8cf315312844f5253ca6a2bca7889eca305d3352e98ade2ed5)
(k 7 9 0x28c6293131546394c516672d145e859d9dcaab3dc44518f624495599310715e91f4452ab355972fd1ca166c5335025cadcad88fd3425e3e8e88988d6d7a0f71f729310895196e14711204b73dd6e2ed5))))
(br 122
(br 126
(k 7 11 0x55b9535095559cb23296326b62a4394c9949aa395728b1292a5ca7b91c5c4a88ea1572598c910a51ae4d58bc2c14264a155225450e4a3267aa98b84aaa49e8a32a6872310a4a93510a4692b2354cc5ca524a9152e5255671b)
(k 7 12 0x1210b954c8c9ca3a28e7627e59ce647251724fe2e91adc25666264b9256468bb5445c95142a9918789529959c6c559213951723a92a62a188b2544b686a94cc8c4a9522a5ca8b9ee361ec8ebc42152eb90f6136e55cc8c98c6d6e284971325c9428b02e52f712ae768da7c4c62e0fb5d90a55ab0f077186369f88ea8c15fa8c750a475671b12d40b562f0b))
(br 140
(br 91
(k 6 9 0x3d9464bad425d6a62a428b17266866bc58a07d45ab6975a844b36369f19a46c9162acc46cfa46d8a52c4ba051b5a972e5)
(br 81
(k 6 9 0xc546c7689f5a9393248da7d8b21064c46b649617172229c83b52a516b69bc464612a3e91b3921636e523656c9b24a27d730b4b84bc940e6714ddcb1118a7284a98b3f85ce646bd)
(k 7 10 0x27e0b21246bd394668cd8b8ab728ada16ab46c4dab62e6169714e474e555c8d7a0fa6296a554ed192cd4aacc29d1a4a9562051b11aab62876a548146d6ae5048aae7e1569114e55b96b6156e559892a451d156e5918e58daf4f711)))
(k 7 13 0x87aac4f89adad235585aa0459aad3239454cb38e9ca91953aaa0441992ab3dc447c91d4f55588816b1d3350311a2adc87a2e2146d11d9da5d3e11d91c243d8ab91c457a4e49f1539dc3df2d512121f35166e58882dd2264ace0a19b350cd87c15f31b))))))
(br 89
(br 137
(br 85
(br 118
(k 6 10 0x508328c239ab66a23a89285ca11685cc4339553dcd441d052afd12a255cb110aaaa52a8e855552954183da55ca0aa0aa711ee9623a5578a2c7f1cd5b25)
(br 76
(k 6 9 0x9188b9c90680bf448c960e255279253088ea23257887e9943d90638cb445a46969e325292f548ab446d253c93d2731d5748884d9ccb516c5)
(br 69
(br 86
(k 7 11 0xf5394f9475352162aaf942ca99627ccd48c9ea62c769e0e558a56bb39028d764685a3a4fcb0abb5f9abf46292a72c4457e6a88832b9589918e50e6464c3350cf235880e232d2e6b5f0712894b32c8df20e678a240fcaa22a7aa114748ca8d7e7a88a463a334339861725)
(k 6 10 0x9aa3b47085a3ac51cabd2823163acda3c947283daf4cd4a8892558b1124a32952123255e88962adc40472a257a24a9aa859a48d410f7550f633d7d2afd))
(k 7 11 0x18ab7135888954d5facd04d4e29113547a559a2dc951c57a62889314957293524c952529f92342e92524a4d5458841b945b916ef199aa455b2512a24ab75e935126509821947324e2dce6452929a98523255684a95b25668bd123928f92c66aad03dcd42c4cf4191a55fb09))))
(br 91
(br 141
(k 6 10 0xfd19a11945ccd5b35135474f94891d23aa9668184458ccd4f914278c755b2515a25a909f63a233259abd44754792892cd52254d494d49aa3a89519014748c9f28edad3623b6b54d32c5)
(br 120
(k 6 10 0x116cd08b56bb41f28ba3a5519447465458a97691d45c8a7b56c948b88ea448e9b516f514654d174893622454e22911113dab516c5)
(k 7 11 0x25a1a6aa8cc94969199a8912b64abd28292a6acd3d4959924c9625692d54bb4aaa6a2658a314629ea7d152ed3d876ab47695556994265da3b5352331d569d45491956bd44655a4cb147a89962a051753045a96654664a1253ec644892e45ab57a0cb2508b3aa4aad66826ceaa11524b86545ab5da2a458896a2d527d0fa7687d1d46d45ab5eb29)))
(br 103
(br 141
(k 6 9 0x4d532474f94d49392ab49a8953e93592b349295a24c7b3eb944b51d4c8814444c92b353d9010f6e54741f29a96e4e1fe96ad33526b5)
(k 7 12 0x1db071da5a8957e8b54c88323a41d6a931fc735694737095265ea72892aa5da2449c9554b458c664b2b1523b4fe7b0957e84ccb5ea5554b92c2d5a4443e5024cc94ad0f6610f6a95a892aa43dab43da543dad59a8f1522559a2a56a334b50ed334f69588825552ed1421da7b4ab34959261db2b474f6b5838f5394729da95102b5518950fe9112595a4c2a51e1fc928459a9cb19488b54a9ed5b29))
(br 73
(br 86
(k 7 11 0x1074ac4b51d3b52e3fc2c1fcf61fe563d6162d41856a95057104f64960e7f1165a92eed32ca48ba1624b4b2971712530c2cfe22f2b22f4b42d6a8f0b107fa5be64a1fe3a23ab525290bd43d83fac65622c7fa5c962e2548ead496a0e4ce72f585bc4928f523a7cc94fa4c91d3e5164853547492be56b1b)
(k 7 11 0x1253944b9e2ed1da2c485a558e8dbf42f4ed2d4394cd4ac46528d9e27b0929ea7d588e53f43f4e5589fc8da4a3262ecd4a88cd1c929257c8aec9616955aa3c1e2957a864a5dda475015aa649583a9844751e4750b63a367d7a8589f2952a67c91b23cc78e8c7919f5ca12e7d76872a3a7d25672a556ac1))
(br 133
(br 61
(k 6 10 0x4752d1eb390bd326962d4ed3f91125afd0957e98a7ace42b64a7e9da4b5eb6145a3c116652d55a8e86115a4452a51af64a2b5eb2925a768c53d6723b60e254b531622f1)
(k 7 10 0x25af50fafd3b41827d7a9da810975682234b929f44bbb51e494c50f17692992a5546bd11d4955a272a5879aec7492a232d629254b4f17a890a62953d52576a64769ea628ed4a823cfaf509547bb56212e5aa3c1f64a629254aa8d7a23c8ead454c3c946c78eb14a99e2f511e2d66e78bb53263))
(k 7 10 0x264b51324a98288bb47a9168496a12aad1194892abd928ad066c1d2ac976ca4478a31827e9628f0b54792578a6656152ed0fd2ea227691140d4c24a955e91912245ac55b290f556a4a8888896aad15b2576bc4f717))))))
(br 133
(br 122
(br 164
(k 7 11 0x4f936b524e9524e12a7d2d6362a4b5127a3a564a8f1922d49540a8c0f6a964bf423ab54084f9926d3f52a4744667246e3a930c74ab24fac124a8ea5a1fa96c9c45a971d4951e55882d34fd14b26e7293c741853693cb636991e25588ca52951338ca524752d4c9b494a3675b69291191334b57a3cab05f22d2a3ebc4f61e2b126430a364cde29312593aad22ad)
(k 6 8 0x2529528f2501ede2ad2f9394c5231396095b190b556ca52b3f0ad9894b0f6f1949318d8569524aca52d7e84a9325692747d1e4b17))
(br 140
(br 86
(k 6 9 0x50e4a8d8953143dbb5e25f0c924cab4a84798b398e84ba54b576846d27292ac3492e2ac93292b130a3e4b4f0f622c4abb57a46c4abc42572530a3d26af)
(k 7 13 0x31d8225d1e6d15d25d1e7d0959b425681a789f4d9f64a46d1196860a4a888e28f204f18ead40da912551e11e5a9829b4f89530556c514631438ad62226e38c1c136715ac463a4442bc4bd3c9688a3c408814ba8e4abd0f112ac7838bd2d492a551e254b51022729578af546ed24a5a92a1069289b4a9ee0ecd))
(k 7 11 0x3e456c444a55a0caad988186521964e9306531e63234abf42ef494a85753249d2b3912b2162c142655a22c996289bb1438a6f3114249d5b495ac7418f49828c798a224dc4798f3113631d474dd5f498ebb431c63cdca48ad7cd2c2f4c7475792352d3317a76923af85e9db49a5ce4a4c74408578d8b53b4a5af51f470cda8a72a28ed1db55416672b4d849994a28cf9b91da5a3c314cd2f6c2a5a064f25)))
(br 141
(br 139
(k 7 10 0x4e48e8828f27b66945255fa5f16a2057a12abd2b4cd49abc4f88f254f61229f2967b1293d16b1d19a9ec144abf4b32712250827e97454955a4957a14566a0a7ea7d2a73152508a322d321e25b15a73488912c51d40448c9cf14984a8fb274f878a7c928512866a96ab493952a59e31d13d5493d9393da5c04f6f5)
(br 145
(br 128
(k 6 7 0xe753152e518a1368b72d04a08ad136bd7cc941edea7e8f95688ea5b6b1e58a9912617caf26cf6b5)
(k 7 11 0x24c7327a9b90b94a48729ee7b05012695a0cc5cafd0e5316824c5495ac74a096258d6b8e818536bd2b5f224c28495589cc3d96e16ac149a6dcb251ca6295a5e9052a7454d59a17ae5a08bd3356a1412c60f633964b190959e8b147507a489b24c526ce7e9492560e7b998a4a4d6a1371d0c2b14d4559263d8b5272a4c753658b964af5))
(br 103
(k 7 10 0x3341f682e512693ad47e87e9cc9b16b3d82a542b5265ae4e2b4e520a27d9a5694172dace60f6cd095a0942e54dc941cd164acfa2543ea85ca4955a4441f5230528335668e54154f25672c9d6b1919a4c849c7356be64a17c416d6a08a0dac96a3b533dc9d6b01)
(br 91
(k 7 13 0x153099b5c142b50515ae5316da282fd39505a4c1c4d59a62845ab4889f5ca314cd1ca669f60b1920a2931d293053e832a5b494d4b5c1532f51ca4154126d161f2c54cc046297a3e53593862be539404c224c9b252911368b23a949f5ca20e9319a39602aba3866c140ad30d8e0e41e3a31462a8e0b49485351418095a62be4399522a4388ca911629b3081ce83073eb96d725)
(k 7 11 0xe52d45ac14f517a5a8c123dca24abd23aad57c1c3c8992d51f011193d4795042b5832515a26d1eb5498b50ce6687d1032539c1c93925398994dc06d60fd7aa328087da09cc315013d5324148cc442b44099d9b015ac9ea69f0e514f45a5423cda66c163213295127afbf5ea22c3968f2524e4da6602ab)))))
(br 145
(br 85
(k 7 9 0xad92c25113d4398ad60856c2439937255b8ad08b3b4f69588c645e98a4a905116c54c854942cd04539522bd2820f29b212733da55fa19c7f22c2464a848f91ed16735692531419d221ca9139ab40e64dc94e548af56f01)
(br 99
(k 6 9 0x9980858bf44c9624abb45884aa6d82e583a4cb18cd31488a4a66a56320b172d24549ca66c94c5073769392ef2b3964a0e6ed66a560e132729fa951771e8ae8f63ac5336027b)
(br 64
(k 7 12 0x1472b17a3b5013d5323b4f560a4c769ea3d4cd3b60ecf19a40480a4b1d5e89b62adc888b531407a7392a5632183537a8c520c4259a1434576a0a5a9eb491222d4f918a15d6b2ba2c94938e666a560e45c8b18a992d6027b)
(k 7 12 0x4ca4d370713615a58b3c4d942465073d45ec952224afd232bd3252a7b12e5083d62e84861149569164a7b4891918b0919a5ec95362c4910289ecb148ab516b7a29cc1ed5a4a8cd2d4ad1553da545687d2b4953db9632244938c939a542b4e68b0ea19af948a6c126957e8b507b328e695768578ed2f4cd4d9942b56e7392cae0f29))))
(br 128
(k 7 12 0x23c8ec1c398cd0b5939368f1ce4a24e992d6a69f049e3aad24e4da3e4a475faab05ac760e26ab53345699a49cb591db192d6a8f19a233354755aab92b3c4ce6a84884b163a061558e644af492b3447932c5a0892af4c51459288f1ce6aad8c8c53360ab719a4658a828ad2f416c5e92e4eb516a668ad3351e39d14c7928648bd256828f31dfb17)
(br 131
(k 7 11 0x4742d4bd2b55e2d4bd3953678c941f4b582a3a1424a9cdda1da5a8c21db2566a6c3348eb1612122c5334ad9285092b25769ce8e9f20a28276c76a62d71d15a831558ea0a71a28fd0a1aabb4769965250493c143294251eaaa0d145699a2f6832992adc2b5ca829da1946696a768b556a3e3a18c5696a9304adad6a4b11e788f1bb94116a4ac16d72711d728a97691d66a6e4acf)
(k 6 10 0x266c284adc66a7278c5c475355685ac758215aab2dc56b3c6393e2b55626aad23d9e5156f1d9284fad44fb3493c5c2459acf076ce59ea30958b96ac10ab628479569166ade0b19)))))))
(br 133
(br 122
(br 99
(k 7 12 0xd5999da8d119ae8b93064a305da41cc199a7c6a8f62149160aac27efd5087e9aa4aac4f62344fa3ab923ab12baa1838579d45ca14369fa951227d60a4c2148d6484687d236832913f252831d3b44692a999dac98389ca340e3394692ac911a3e9294aa4aa93d84a9193ece582a3)
(k 7 10 0x990654cbf45c8be2052212b293da8c4a8f13688f2e5fa172fd4b847c94255e31b98893a3c56ae4479729523a81608fd0fd1db25b1a7c1ec9733e5a23cb93c632ad1fa153318d8f1292816ac743c6629488f7e8c18db254717))
(br 140
(br 81
(br 94
(k 7 9 0x7d12aed1da4ae4a851daf118a255da4ad5d928898bf2542c8c428854596a08163d746393e85928639e3330c72048f4a90b3976c1c8887d9c8be5c87d0f23fcfac52d65a1f440a54b9768aa8fa8123c4fae64a97)
(k 7 11 0x2d4ed0cf9c878ad42ad1ac51922e526559133d9fead90a2c629da4143e98a4855b2515a5a9395cbb6c62d4a1bb5fe9f13e6292b2e4ab0756092b6792e8f5685c9f44ba728d829254e49cc84429e217e732b76a544689ca7c951394ab25da2544a912429473e9fe9f10a1f4489bc2c92a7b9ca358ac7))
(br 73
(k 7 11 0xb52f442827e9a855a99a4957b1b0ed4944aad57b1108b1f5721428d6384fc956a325da1f49bad4998959cbb42e4ea4888558d3f255ec1c3e89f8e84f98e8d0b9a191e9582b0489945a1972496421da8523a5a90792d8c2434d5a9daff4f92b0d20a6cacc2c147c94262f13d9fe2d48595bb52a1164b9d49ca0f1d2aaed1239c92e246b942c957aad)
(k 7 11 0xcd3b45c8f12356a629db210ed4ccc641892ad4c560892a0e49582b53b6429f15e13383983238299a768cd3b5334fb1c42a264b9238d89996b3f888b516a22cb591c74a39119995d91c9410b334fbb60ebd092a555a2b4c560892982c53b47691392ab6423342559a62c4426c892358ac1638ed46c4798a215db11226244ad91c957aab)))
(br 131
(br 73
(br 146
(k 7 11 0x1425cad4ed15a2e4d53e955504ed4151e3f4ed50a543e87d5a9aa56c844f84f8a195a55fa25448ac4a16a87527c589732b76b1c388ca569494855d3e86516a752b4428f25aa7d1e0c25197293d06ce1d49f18e1f46527d252124e354c32baaaf4194a5a3dfa285aa25628c8f4f9f56a147550fa910fa49d1e9f5e94b26ea349d5af9)
(k 7 11 0x8b56af498be428af111345d555b2117a56c44142c76a85c9f57a2e44795a509729f2f56b1d1722c489a84b9638a1354ad7c92922cb95e831e6294d74aaccc2c6620eb1349d43414abf4918479b42d4a3b19f6422348ed249da4e95508379163e8c15a92b2b0b522d1a2c76d3ec85730520a49c858e88f2e5054a9115e9054443aa23314758eed))
(br 81
(br 118
(k 6 10 0x11d24e5492524b4124b054a905409274157278cac5c8b9888a2cae4abd2628e89cc8d3320aaacae4ac7)
(k 7 10 0x2144e6475d63b142e53e284ad2e5525ead45497a0df294a824e6f4ad051e142750c950a145064695638bd5cbf490a4631c8d3f410b4963c75420fab55c8953e42551e78c842468d90a3ac762c142d4ad5488f4a93211d95ad5024847e93756be53e13efd23a13b3ed753ec56384f94131d1d111021f58e2e4c731c8d7b25))
(br 118
(k 5 7 0x13f2529227e4a2e63ac72622c46391ea92864a2727123d732b)
(k 7 12 0x3e51105abe6525564288b544e5f22665950c789aa7d2e499b16421426298f5d1732191c1451e624ac95ccc172953566313378f931cb91f295cc646fd0cd2f4d52d4c589842ae4c52a462af445932c791c743f5f24acfa0d52e64263c1511999211fa5e9aaf915540b1c102bd33cd5aacae262e4c71fa2727b5ebe49c8c5184b919a6ab3d1619b451fa6697b39b1cae4725))))
(br 146
(k 7 10 0xd51ec8f1ab213e4354f633cf9304ed47cac2853214c8f5eb1c5e98e45c1faa13ab1e6215a9531d82122d52f46aad4aaa9652d1e0ee45d55aaad7ca4c4a95a7697a1531d2b4bd9492b246bd5c92145caa95556be47caf5aa26496b1428672aaa5ad51f2bd63a8c48cc12458e20c45ab6423b52d504cf304508a362c8e563f447af41dc8baaab5f2ab)
(br 126
(k 7 10 0xa11532d14296ae4479422e40f6ab9fa850a4a845ae44598e7ca85ab490f69c83292aab5484751e8b5e84d9565054645a84a0a1289639f35503d946edaaa822ea9515755548ff504aaa5450b55f20a33e942d524628cea951aa4aaaa8b10a146754ad058f31)
(k 7 10 0xc522e2a445af686ad0ad5e8ad5a8c72f58b1108bcc4a911ebd568bd0c151b1d8a2aa5489fa2d7aad17ab517a63b16231d121568bd88bb42ad8a4fd3133d5a2062e06724512a1156c56383f87f4987b51916ad5e9550f6c54c5170ab629235ad42c716ba4aaa246a362af63ad5))))))
(br 137
(br 85
(br 124
(br 146
(k 7 11 0xaf88b4105499ca3aa89150c8c11e6d50b9436b541e32b394da52d391363ac50b74488f315ca354b723c91a544e6aa7148af44593132a461226d22c1c5165184f488e7235089114648af4951393f94624ce677073448e212ce532a2eaa27a3ba7f5f12651cede2ad)
(br 126
(k 6 8 0x8f9a91f9e90924741aaa5484884d544c917358fab443daa21e18437aa6ab414a95b3108491735568aa8b19a99ca0a452a26a1967267245aa29dcaa1)
(k 7 11 0x559ccd4bd12a5548dcd55acd23a2b445c76364845ead72311a18c32b1d322848d45c74668328da8b56cd672c523656982e517a56aba2549108d24e893f889254e648a9c4993991a64234cd988b79493f4e6461ca950e22cab6428b9e8991b4849320aa4f2ba7345ab49887322c79aa95556b366ad5)))
(br 96
(k 6 10 0xf50fd98a4a7ab5429e3a449090ce4c4f31d4c888c244d95d41c751ac51fa4991a15b310b13568e354c28f08f8eb164a3f488ab42a67b44cc4c55388eaa646cc4b90f623d0a46ab5dae5)
(br 103
(k 7 9 0x1253b47a9aa76c84555314950a03dd566b254a8889fa951432566911095aa84a90a6750c95daa91fa6a87ea5451ab66246cd55085692b3126a6a895589528f26a589aa2146d8ea864a25a8f11ead2841ed5b1112a56bf5dae5)
(br 68
(br 106
(k 7 11 0x494fd0fe54d2b3992d23cc54588510a459227b0aaa9cfe45adc45a3e7e10aa749480a2ca595339c7c45b1646bd11f1468db15064b5110de5e98b1d2c846cdf1d2f522c72029292d22d2588852e6a8b478538df1d5085d1478ea23332223da9c56c9662e5)
(br 126
(k 7 10 0x13108e9beaa22e6a08a7b4a91aa908d50992c70f624aa0993235b84756f3f1168eaa7358f822e6a854951ebd14654c45c8cf6494a3935a9bb51e4d4326931d1da8d509233b456cd476a34afa8e5c9531d0a176d4e62e5)
(k 7 10 0x8b9a84d53142a2e3ac52629a898a2e3ae51da4d423d554593513f53d550b1d5e856cfd530c95ecb5350bd45c758a2b4a313f539da7b23c1db5322d5b3111d45b15cb1115a26aad7285b89122d1f3548d7a3b49a878c7d2aad15a44522bd2224c4c52867618b7d91b94f6254c72f4eda08ad31495a92ae91f316462328f9faf45454950822a468b628a198b963b25)))
(br 61
(br 159
(k 7 12 0xc51559290a9c91178ab4142fd18b25918233354455b25354ed90a54509da24aa1668fd4aaa45692a22daa9288b1fa6ac044d516ad123258f86a9fa88a544a96e48dfa8888523499a45ab010fe5188f4593348ab45689526a28e46889c52325aa8a715a8b116a323ad514645c452562af46aa2253850cd462c44aa895629433b0956284550c8e4a2b492a55dae5)
(br 152
(k 7 10 0xc52366aa4aad1da22ca0bb4ff0edb78edabc8dfa354ed90a542850a505534a8951432566aa44a95a444588ad30bfc354ad445173b998d51fefd4454e254a109528696254ad91895286768b92854dfaa108d3088b39ab5dae5)
(k 7 9 0x39432aa422ca780af422dfa3348b6a8e592a546697a568e5888e511666a5453af5aa591fa5255312a2c55a8b5ec7c1cc917e9aa0ed9abf43392295c955208a565494e6fa6ac95caa124a29d1111a4ab54a34957a728d515a64af44e59256c8492b9516c5)))
(br 54
(br 152
(k 6 9 0xaea4aad314d519a769aa4d5230cf417e876c94d590a544d49fc942c66a957eaa46291d3164a2a6a0a542c68f257e89512a80a65aac71fa22daa0aea1768952b48ea864ae5)
(k 7 12 0x11d18ab70ed2b4b75091d4eced17a912b48eb951e15b355058b250e528e5324a728e576a6a672dd42474649012b57b3521e76b951efd0bd3951e4d58ad5076cd5fa6a89131d354fe4a04c95cb19a9cafd1228e9622c5cb255084a88d45b558b23))
(k 7 10 0x2f472a8c1eb5d45ab415a858e9da629cb1113550842a84f55484597256d557a13150bb5cafd1ea668cd3158e15a48c7c42b157a31458a85cb2511a489ca2452511ac5048c754e92a858e2e47119a5696456cc472a8516d5)))))))
(br 77
(br 103
(k 7 11 0x354ed1db2b0a3285aa3559af91f22e67e4d51123c4aa659a4952108f92caddaa90fa3b51a11f2512aed0959a4635191e44494c94ed3d9f5523d41951f25589070fb1b2372524aed24a0c71d3eb5542e5)
(br 91
(k 7 11 0x474b11e28ead4c50b936b541f562ed08dc756a2d448b35aa3546a9f53d3351d62be4245aa46c48b54184ea14d227d0f994a36245aa719285910a5aa3c8d9fe8924295a7e7d8c84fcb2d50856ac7c1d5164b9225a90a8f8091d354496828e9aa4ba2422e3a4664a855c91d41cf91f2ff3c442839cad3f48b558abd)
(br 127
(k 7 13 0xe52f4314e598c6c5e8bd314071256bab546cc5cb11246988f52c5521428d2658e48d7a1daa12f450a340da8b98ac5cafd26a0b928541959cafd0bd28673010fa62c86461467ecac7ea428b0a34c942c711613d6ae598b54162468f7317e846bf58e02d6775d485aa7d0f658bf418cfa4c56a8d0b198bb5cac111b18ac172850ce5350e5a5899286733d6a8459324acd4265395092b3d1aa4acc5faf9)
(br 145
(br 106
(k 7 10 0x4e48494653cac5096a66be45187f23a80a8d4e1c5015aaf42964f5ab94336562d5f22547f5e8b5728851cc1f4fea163a4c62836a2c51caccd4a8ae9faa12d43f47d9ca8ccd7c87f1cc8b12a3e98aa35e89517250c94a5ad5ca6f)
(k 6 9 0x811ccfd07a9f552990fd959021f4c55ea8c5884abf5f25ea4c7a9da4f5255e83db96220dea1af5461dae560ca43b44abf6562145a9dac12c5ca214a35eae42157a669255c8fd26542c7))
(k 7 11 0x10f19a41dda4c47d6acac4788f6a8429ab2b83af48e97a66880ad5aaf90f64285550aa71f4b56a83c9da2556a46cc5551aa3556a7d60b94474bd839075c899072c760e7cb55425551d11d53b94f560b1c3f4d595842cac555ab3f5e88f2c43f51d42ae4d523a588c23eb040db4b6a88d11e13daa7d60ad5ca11ee51ca1f5aaa124a4c9820fb4b335aab57c88e91ac107d7e9320faf96aa858f47)))))
(br 61
(br 106
(br 120
(k 4 5 0x25b1715a2b64245d2b3115a2dc90bfe7af9)
(br 170
(k 6 8 0xc51fead0c148dfa234ad90a543e92b3988d116ad1251e9fa7d9cbe41bd2a568508f4fa1f4e63f50ae516e14e591f492ab42154e3eb14348a72ca5646bd)
(k 7 11 0x1ca952b4f51123955a4acc47a8f99ea3a304a23f5491f2576433d3d51a4f51d5a9f44688d4593d4a9595253911a4ad757ac51ca4a88a7aa844058a4051d42a7211aa13147d7c85949c2033b8b95d3f656732152a10a4a922c55ed045098a7a8ad90848b157a285cb2d)))
(br 120
(k 5 8 0x7691d5a8ff5698b210ed83af42de4a2d63af91da23ab52b64a7a98b17)
(br 127
(k 7 11 0x3d47a88576a2c9e9ea7692b7ea541d485255fa768a1c8deaa90aaa55faf9131284c596863aa8ad284c5b88c92d4aa96aad16a549f4c53489c9fb23272889fb554a859314aeaaa7d60811aa196bf5dae5)
(k 7 14 0x28650cd49687d8ead48c92a3e942ed2322d4edaa8fa11d464fb3950b946084f6472183853a34919f672f50e22f4ed1dacf0c97697b3b4a8953d49192b67ab4b22f4b51233257a729da950ed54bd439ab68608d729da9515239ab66225495a3ab509199f5592a32e53d4728f53962e2aaed23291b9656733e81530776cac7691d7ac5cf950ca47c97a7285aaa4bd5b85aaa4953959f1b))))
(br 69
(br 124
(k 6 10 0x254ad314a1555411fe3feaa710951f57a04ac8daa6f2dd8a611fe1f56ea91216a87d05da3ab64a2d63af1)
(k 7 12 0x789aa631323b4fd3953b468996abfc7f8b578856c85aa9307298a7aa351d9c846b14474c59caf58e1bc930d2851ea1a49990ce5aa11ae51845caa45085eb1cff80a14569421f4c242b54a3230bd11d9cb158e18456972853c52617ab917af15bc1c649fe3945c9e31d4985cbb478b156e2dc930b77e8b78ea142632d8bbc5aa89))
(br 141
(k 6 10 0x7298f0726a7298ec10bd3f682475e2f91fa9a952639ca608fd7cbfc548f95eadc2d5522d5ca49423a4b54ad4d510a54b9656cf)
(br 149
(br 37
(br 98
(k 4 7 0x8d9cb1c4ab546a9e3173fcb7)
(br 152
(k 5 7 0x2b448cff7ea54b51fa5488ba3672e5089235ca1327d6388d555413c52ad5)
(k 7 14 0x16b47046c65827cc5c282fd7cbfc4a95a5a8ad255aacf23a7e8fd4a96a2a4469f339728b919f2923ac73c64a3e4cf121ae8fd9cc8c5e8fd4ad04f16a9f47e8fd2827cce57a2e4ad272956a8f14e43087e9f26a9f673231fa494e517263bf43045faea4e78b54fa3c56b474987cc847cbf4608ad7cce5fe2a448af56e39492ad43e52a54ab44ab559f55)))
(k 7 12 0x949aa8d3247ea72262fd1aa5ece4c6ff15a6a83aa4a7cbf491a627c982d53087e95a64a0e9510ae57682b5f32512ac141d6a931ca9c8ed4a64a49d396ab3c408ed2d5523157ab70f17c840b54c63543f5aac10e52f6727ebe5fe0957ea733111d1e2ed39677071ca3963a1ca3ad75396ab047e8a16a96a0754abf4bda08d52f4ad1fa610fa5e95b39aa8d578be5261aa813959e5b))
(br 45
(k 6 10 0x769fe6a8ff35498bc62e9518a5689c9f4ad6abe425a76bfd920fa50a059e1aa3e4d53e9db5511d4bcb526e5132649ca6281f64296bfc4488e9f582936ab1c4760e15a4aa4df2bd)
(k 7 12 0x4091a4b526e52f4f92625e893729f259286314951ca8912ac1888c13e67335272648f53b552314d57c86496a5c9aa9311a5a9da3e98aff7288e9ab2341cf95e98c3e9ea478e525a8ea4abd5c840a9c9916e1e9f45e985ab3f25ab0862cb5fe5051d5c890a5a734e5aa4b5254746aa25313e5e31707d2548d728aac94955e84e51d4c87ace5827d255aa2544b672990e6475179ca358ac7))))))))
(br 85
(br 145
(br 128
(br 124
(k 6 7 0xcd314e50c54cc1462a831b13db589c8db05ae89ea34bd33682d51aa6286b3145bc7d7a394a32764b27aa59cd5b25)
(br 114
(k 7 11 0x46c2b5113f51b3da824c53712a4492367285aa18b4d0f71117a1ed52fd04f48ab448adc4a91a48b54c3331393f54262859272a10f6c54694d3d6a62dca6c6cfda087ea9b312bc238b24151b4e5433b6aa2c254ad31422a8430ddcf618a950daa12a43157a85a0844af4ad285ab25)
(br 94
(k 7 11 0x1411fa95146282855b91d2a68ec7dfb350651338ea156e09ba9d0b1d88847e675308b328a742c75417ed542dcc69fa565195547cf647e8253551504a6aa2a0de51f089329354fd0b558ec9422d0228d2508d9a5464dc750a07b254a91b15a51cb51ac508b1c52a0a3410de458c226ca355429410a355488a0d544594e84d341c45966abb3d46816f412c9cc1ccf6184a0a156f550b739c7d12d5)
(k 7 11 0x45c15250ce5188f9ccf6fd0379166d33866a6c379ccf642546d50f63691a2dd257a8aea849291755135554ca50d042648ba994223731286829508baa9ea8d7e81ed2afd2dc3da572566aa4aea4a494da23a4da84a0942957e85087b4abf488a159a2368528c99628929c459131a69554c4f6951fa8f8579371f36a64a6932c50593987321445bf4cd28a85aac7))))
(br 122
(k 6 11 0x92d751d3b49ba4afd24a7ea549c8aaa2d5a0b73551676964c55560a0c176964c511653cc61f210b70e6ad236ff262fd4585654150c3e4ae5)
(k 7 11 0x424428e71d609096a89bc7622c7056c961247622bd1096aa72474ad92be4628a312b51b14ed3343fd169292566ab52a254ed0c124a8510960a3506272a311ac12163ac509588b358e11a8b28d1b18ab718b2508508553b14aec963b115e91b2dcc13b4649259bc45cb19)))
(br 146
(k 6 10 0x3568f052bf1d0953160a80905405134d04fcd4e57ea773115a628c563862d1cfd72b04569ca1524aa8e02cf0d5314ad28c5ea4c628b75e93b569ce02f9)
(br 153
(k 6 9 0x14d90a6b1111260c1418b352f439936e5888e5234cd82c644d63e1ca90bfe621224cce463a1582f50e54ad4f628bd8f82f63aa6a1472aa5123fcc73966301)
(k 7 11 0x959ca7cc044487fc05f2831058c9ea4c496be6021cb01414569aa62a242de02f941d4c829ea2a48580a8c829060890da46b3d1666c1467982e58c8cd2f45e8a16acac98b946697af917aa98894c4cf3fe561ff31142cf728bd11ecd314a7a763999ad57ca2e03410cd7c9217a862d347fcc4cf1fa4c5aa62b1c6289895a936abe60299))))
(br 122
(k 7 11 0xad4f9aa45d1a12a72a349f3c9faff116548ff72895394a93562f23091b94c7498e55b893d4c72ced3f070b7325fa50cc54c53e24707908ff08525593390faa9639233fc7eaa454c94b572850880a564e3f553238b9ec9c9053fc7ecd53e3fc929cdca1847d3fd8e2547d1fa8ec9e2ec1)
(br 128
(br 84
(k 6 8 0x46b947296a5908d9ea5a2d63aa124a5a8a6c8ccf729343e4894f846b94b567a3c5b99e8b95329aa0b9646fd)
(k 7 13 0xc72f5170d54957a6f18a9916a262ff4a85aa0433d3148e7a7ea562e11ac50598ea5ab525aad7c92523cb55ec9c7f8cf3fd2a3f48119e9511a7e9662e2d4c57c8d5164c55e8c518abd639845e8bd3f52a2553e18abd3966639427d5a5ebe64a2b4bd0a16a8fd4a97a591054a8a12d9926f8b9cc2ca0a7f92a3f467c15238b91d3f58e23a92c8c92c1d7a45c8ca2c3169a5e9fb4113ea0c95ca85))
(br 140
(k 6 9 0xff4fad47f96e3fd3ec516a31cba19f2b31c6296a9f3e88b27cc746c1491891c960ebd0ad25491a34de48cfa41d234284f9f541494e6e5)
(k 7 11 0x919f2e5474fd292254e59e8acaa5fa27d8b0508f4f60a214a98ead417a54ad423d3ec58e88b31ccf11e51d8a9f2de0a2546092a4f9f42e4a13163a852a5ca1527d0c722dcaa119ea38e591a55fb411162a58e22e8e49c1f4ad2f5f272ced3e13e54ad4c528e9db94bd5b8f14152116a56be4284399f682e567863b945e8a9458bd63be64725)))))))))
(br 127
(br 99
(br 93
(br 106
(k 7 11 0x5194f0114653c341067b8690d44d1221a46d098ca0c8a9f3134687b22449c6ca488dad93156dea2261a43603334f825e5a48e124ccce8d53b144251522af953846cfb310678a88d7cb1626808832664c65aa3031a9e668987c9e5550f23a9132d51dc489885d1d6b18a3ed36665324626e021be260ce319f46f53cbe1a990499f63224c4b666977a91313341a273148e1ab1)
(br 126
(k 7 10 0x28c5c9ec2c5cb3142c549621068d0fa42a654e10a46cbd73232822a48bc5458cc636f51460f9518f933a35521c44c5267d588439268514e46d2f2146745a35722c410b4145aac458fa9314e378f9141339b5168d5093112e4c4da9a9f2a125e9a9154693542c353313)
(br 136
(k 6 7 0x2e4133539ee1ae520286b34404f6435134488344c99a26a7468a720c96c041067596c3498c4d32c5)
(br 141
(k 6 9 0x1191153e54228602e509f0faa38c8a380880c8c405471550b343e8a4a347d44c4890b015184d62a4d5f31325b014cb1499a2e98898a6aa4cce9a2144562e8d292988a98a9f546f5)
(k 7 12 0x6714c999f28aa12630c5a6831a6e4614c31c8d4f0d246137238691548e5b0114222aa11170d6692d4558b131da11aa166895a9d8a0e5a6ccc1d5372312307b62cad1a48d2b4ca9c3eae61a03cc3532c511242b36022472d071468abb34c59685098a8d72c56263b48a88d2163221602cd07d89bd42847d1428d89b9672a3)))))
(br 85
(br 137
(k 7 12 0x22b1b19a4c44690b4a943153e48945888b14e510d2265e4e4e546c5666a31314a88925433a86822548d3e4419ca64a254efd2468a915828a143444a14436462c50b9890f36912957e8a143450a1b153e59a236893e58a990f50a742c35ca3944ca66395130d468aea1a72a34a712633a658ac1)
(br 141
(k 6 10 0x25733132831424552a5e915668cda0905454cd84c6442842cc51510ac199bd431666455311434d12acd2f44ab15461b4f5394c522abd3350a3153301)
(k 7 12 0x80b1499c346698a254256633386c444a8a1a2deafd13323e93bb5ea11b0926486ccd8ac118a66898a55da10a62d243f6628aa561a255414cced7a92b80a8c3160232487992950f242a9c62c061a033c2d2b0d0e54352a2559a2557a2158a394cd2f673015187294f0d21e72b158208343d3247e12950858790664a9dfb23)))
(br 81
(br 137
(br 73
(k 7 11 0x7ec8c255fa82c1c3e8a3c2c4c942f92990d2e4c53491b1fb072252a7520e8aa5a41cf98dc042ca1a236cd3d4d53e94242d1b62a44538fa142f92984160e7d0fac5349152252ae51aa354f525ac53a8f531522314952342424f469f26a9f5cac1)
(br 133
(k 7 9 0x8a99a8d2f47e99a12a60c54524fa5092afd46d04629aa305ea11a6acc4c18692d1929ca2cc18accc4058a4c4c58a8aaa844e52a6a8a0d54a3aaa7d3acc5fa10132663334851518a225aa6091597cb61a99)
(br 153
(k 6 8 0xc12846a9cb311830d4d88b4c445c1cdf3b0bd728d598872a02d520272cbe2a3548d608c50ead51aa7d10a3eaf43d672648c172a353663)
(br 83
(k 7 10 0x305aa8119a629aa07d60c54629ab2d9d8d541c4b3065621a9508a99cfad511596b1536991153950a4a881258e54d88118d16bd22a969074e4954bdca1cb3141e561e4215fb512724ba2b2d04b4ab953626250ce441cf93e942cd12a97c546498d168d)
(k 7 11 0x13b4ac609ca9b2029c8f2609ca48e56316775d0a17c9823f4cd64857517153e57a4843e4869fac1454967d11b8a9f26f1f23f50d60a2a8b46921242d51f2cd4150d0d54d5f260822cc13ad2e62fd276435164c5828dc553347)))))
(br 133
(br 128
(k 4 7 0x9996b14d525abd2ceaa92d95b3496a670d)
(br 122
(k 6 8 0x149554509724a91a22c499f48d3b687392aa22a3064eedb388ad05190fb2da1a7c3b50a5251a3b52ac9)
(k 7 11 0x314628a111a57b14a088baea56ab150c13e9315552a0a195a5682fd0959885c92b318abb4668cda08d512acd8488a9c442af4b912f50d3e22b4364833d56729576c64075a1cb46acad3276896aaa9f4ae6624293a64629ab3310a3abb69227c839d43abb57232493a2a32696456aa2d7210ee3a8f2c991a642ab07938a1d562aed0a1d7d236491529a4284314d3307aaccd2b0d)))
(k 7 11 0x13390a12e5098a55924cd4172c54524cd4f48d5098b0527a9893111aa1358b92829527ce549bf42851a255aa5e84ac559a3351551c933e8d53148d1f491a2acda0905355150952249acd84c648a9820fac1498952628313e72898a2a8d649ac3153e20f4b455ca938b90730483ce446b9446915215ca4aa92c999bd4534857a8a1729aa2652d6293125ac55e84549a6b126a13159b01)))
(br 133
(br 73
(k 7 11 0x44e62fd3543d562c12221ea71133012c5aa7e9ec6a9331dab986899b5496b05ea24627431ea1e6031b0e21aa7a9c501202950fd4352a995781f64ef5162508b12852afda089caab1520230692aebd44f92a5cc36662e486cac99a56544c193a7ddb07)
(k 7 13 0x41c609fb412029920eed12d76a123d4d52e5164552d1f3391ea869da3065ac9a58f58788518a10d4ca144c9d5fa6aa8476ae4a743099868b9435fa26509213016a8952a460ae5db230a1458555fa8aa5aa14cc4c4e4c95562a76a26808aac546a9835d0b9839aa60d25ea2e446972854448aa225560e99172c108d50b561b33))
(k 7 12 0x2368508786b04305ea728c1868857e8855e8fd214c146843b548d50a2c3960e24c8d7e82250e67266e56a885549f42342aa8572af60e10abd0f241d163390a8d7e841cfa936084588572af441cfa4652d40b05aaa70857e8304fa4299daa21ac143c88a0f214b433c558a11b7ea1a9554846bf4c50f23e48933b554299)))))
(br 93
(br 114
(k 7 12 0x13720c469621068d2c6ae2c5377e9ab231525096256846ab4a4a6ea92c5fa26c46a8d822c4ad6accc047e8a8d8bab4b17e8b16085895afd1464db0666f5034c5d5a2d622126ad6a8ad15ad591823c95a4d6b2709356c5e3701019e8f2b998870d256a22975a8ad7689323c1b94b27a8c284348f6ad9c8ad7ea5e2f13)
(k 7 11 0x226970ed2d4d58c8d50d647b3602a325a2d451b3636a10a314626d728d6084152db8a3222e4d0fb3744d82a36ac342650e3552e55cd57a899099bf5eab12862e1eb4910a46ae51115711a42ae6462c42ac9b46ae666fd12b48d3358b561a8b1aa12d8dad4ad051c9e562b636d5809277a86aa3640a648dad51789be44456a569da1db5345dfa46cad2224ad178dad6024cc133a29d65a45bf61aa9))
(br 81
(br 141
(k 7 12 0x27b053f452542cd1177eab49e83f4713ecc45a91aa0ab6da15a3ed042154309a4b943f4a0c169239482cac41687179e899a2ea09f28ab9472bf66295256254f916ae58383eaa56f1319a334668d53364f2b4ac645a882c9c82c1d2a2548d2828aa7acd0b24092ad508123437cf54247c162e262d54545acb5f211a8b04269b0746a848bab43894247ad5cb01)
(br 137
(k 7 12 0x508a16acb47a95a8a89aab5faf9111669da6a9073062a7ea5476a2a7e935454b596aa412a371423e91a4a93ca9a5d6a25c1431598c1dda07d888959ccac635393d23c9ed0c96a862ee51ea3d542182d5869310c70d10d6aa224160f2b0a1505053dc5d2a22e951173dab4416567d22a7ecc42733d829daa12565688d255930d54853a0ea398ca387b3054e44450c160f2b03e9a4d52d8a1a964f3dc5dcb33)
(k 6 8 0x10dab99c4652a72d04669aa41e421378a9392b64ef525b017c84aa03674dc429554a8956acac08b4ad560e12ac92b44a9ab2b9bcce1b0b)))
(k 7 11 0xb716e2a5fa395830f099c34f97e886a558243dca9704366707458d51aa6099280c352f0b095394a7b3895318f50b7808fd30450dfa60ac61b23143339822a4f95b8e53e429dcb3107799c35fb13878334ad909f2729dd2b8d82ddea2dca1982b186c8c7287e99ca72de1b330e580c6d16ab))))
(br 133
(br 122
(br 124
(k 7 11 0x28cc12b4d512e8796630424e8ba3e5aad355764dc9bcb4479256ac9d465d1464fd175d8568995dacc839aa1228f132d5b5a8e4e6f06ab0d2e45d370834066e8bcb54625a9c850cb602a3938c13561e81)
(br 134
(k 6 10 0xc31928b0d58b8c97e88b9174ab262aa325e8ba0e6491d2b4419365688ac5c94c1d2ac951923204c94bccc25566304ad12ac951c9c968851f58225b1749d377e88bcb5274cc5665a91a65aabb)
(k 7 11 0x16745cccbb0f12048b99c1c40a46254992b5922b491264b596c9c1aa8b1aabb438ad3546aaec64939408996aa8e4f3f21e2851625d3e27c96a4a6ac3d0227e8b598a183eb253e49d6725047b253e2b49959bf459b55762544b5664f929455274aa3c22cfa4756a4abc4122751ed2a20256a54ded511a4a84fab48d2551e255e2c9115468c996a054717)))
(br 124
(br 64
(k 6 9 0x41450b5482c1c285aa46c3ea8cbb5ac9422ea346830d3251cb56a2d496a8d9a2d4a1495ab0114660820d468d976996691b1378d8c14964ea34a8b310193a8c2932d4caedab0d)
(br 55
(k 7 10 0xd54aacc0fead07b5064e2b4ff0159c6c404c383a2c938d508d91f2593ab56612756c9493bf456b5626bb2263f52535482a4a6ac048992595c364e354fd0d59595b0d25a2ce37019b8ad0fa46c1478b344a95afd4360ea3)
(br 46
(k 7 11 0x11e49e3701101a2b34fd14223ca380c1449d1b5a8bb46d5b250a12556624f0151b541fe4e355860d595c9d461ab1715b25265770d0b55085aa5b25568952b41424aad6031b2028b15abb59822d425aa3c25c8b50b55863f52545493b5492c1c495ab01061916d55095a494c34ac354759)
(k 6 9 0x3049ba0efd1864597651c348389551b34b517628e6e8d82ee4b2d86ab49fa1e9b84aace4e838b343825d865994737095519672741cead5))))
(br 120
(k 7 9 0x12ab309546d667f133828a16a99a7ea2c2560a7e99aa320e51a228e8b522295668b51164746759a84956ac644f8a321428e6e2ed0699668b31fc971119591b64a2c46d3e446561e43cc9c98a931b64a8d2b0d)
(br 134
(k 7 10 0x22c971523552aa3127aaa229f14624e6f48d3222c975c851a149fa36950de91a3449d866554c041fd661bd2351ab48ba4e494accbc92c9c89c5e5a4bd4f133279184c9546a86556859994d54ccb45988d3bc6cc19baec1947554932136bb22aa34687f25c3aa8d5ac9)
(k 7 11 0xad2e44c899558951d54645c05071aa929554a8a32ed5a83828ceaad2829535602404a90d5518ce8d8356668dc1d16950755197611ea32ecdead11b83b2692b306aa8cbb3799221e95928a308f519bcc95697222c46e4a46d5a2b59247a8e0e2a4c311e6aa8c5055a46d2a6aacc24a8f5183a8fead59b260317)))))
(br 97
(br 141
(k 7 10 0x5493e59c943ea7b054340fa9f5a91750b544588b9f482a4aa14f8494cea12456620aa186b34549254e516518a928e1a1f427d393ec943e88f50c756a0fab56a828d6a54c050d28a86a559af91664c9625c88bac4b310d589668b28d2a195012e48aa0a929f45990143d162450151a5552fd)
(br 135
(k 7 10 0x9b12a3c53f3b4287b2766754c344d8cd3d45093ed59dbe41aaf953866bc53e11242aa49f76cac828956a878a848aa4a38ae5da172f590895142d57c8d51fa76a6c276ed8a892bb50a1da8578a843d532215154aac448dfa4a88d1d49512a8576aa61a8b)
(k 7 12 0x3b61a355f33b102234cd9484fa73215c8b5284b36a84cd561a51529142548a1409732b08554c35da354b945c48eab0d7e85ac64888a16a99a2e45c8faa9285db2b1aa7a99a7ec5c3699b211da668b124aa12e50b0d78a2c91845b34fd3d5211370d998f50ea7a9e30d24ef99d8b510293a12cd14222cfa21a92d4482a228b66bc449450ca41d64af124f0d5488f4a50d4abb656a3)))
(br 89
(br 141
(br 126
(k 7 10 0x11e438f6c927c80a4a911014cb54929622472550492a827d54b9492941728a31ce8a12249994c9037d2437be64a72d04fead20a99a828b87b2934154c2025d39c5eb245ca0be501282e520272976d649898a4a24a75a0b964695)
(k 7 11 0x174459b4a913e4990e254e6b50d591a822d52312a48d04e6ad0e54956a35492c1492b94fa494509253ead63a2564fa561a1cd092d4a096ad507f24d6b1d0e70d0439bd520f637a554650434ad454ca4fe244a09fc224de9539c955a2b4954145692ab566be45ad2b1164dd4e7a27c596765256192b261a4f4a6a7a670fa9f5a88b27daa13f2514945e4a9110221d424fad40e6c992a559af1))
(br 81
(k 7 10 0x14b1caa0cec6692a1d5ca9b12a669ca9d8e51ea76a04669fa7a96a72a3e97130b5938cd849ca58c5550540a1b3326647b94284fa5a90d23d5b09769150a192b344595122c9b86894a23256688b76a54a3a220969576ad5e32b)
(k 6 11 0xd54ad130255627372856ac61a6aa26fd12b408b5256952b6522a4ad86bb4f11222d4a0c24e53f8f948c3f46acf44f5ab257ca467fa58399aae59d8ad086ab447b964a21aad848ad5abe45abc65727)))
(br 81
(br 141
(br 114
(k 6 8 0x284b521245d425aa342356a13cdead0a18e8a122ea0a551a4c42d4e7253e847c955af90ad2783eb0492a829511a1a491a0ab4e6429250e71711a5686f4a83796e733ed0552fd)
(k 7 9 0x12564925828c98bc3427cfa4ac9f9ead48690d4593e434a39923261b174ab3458d3e1cd52287634a9371932386bf44159a13f2556898bf47e93786c5c7e92b51e1b254a880c14899425685980c74508955688f257133ec956af9))
(k 6 10 0x1e4c1a5bd452e2e2048f95a5411f2b76aa44756a568b54159a84895495fa24a204f75324a4f60b2b93be49884b1ecfa50a661013d4a1468fa76d2d0224c6316a76d4d1ee5))
(k 5 8 0x8d35492a62fd335f224aa9285cb1b0fd16ecd182f57c8b1092bb50aa923a24a8576a85cb0f)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 112 (by decide) [95] [101, 113, 107, 119] (by decide) OMA.W315FirstRed.r_bits112 OMA.W315FirstRed.b_bits112
      OMA.W315FirstRed.closed112 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4) h3 h15
