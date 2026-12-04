import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H4.R1.H3`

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

def rootR113 : Nat := 0x21000080000000000000000000000
def rootB113 : Nat := 0x200000000000000000000000009e412400000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 108 ∨ x.val = 113 ∨ x.val ∈ ([91] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 < x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([106, 94, 100, 97, 115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 130
(br 82
(br 104
(br 142
(br 116
(k 7 12 0x27a4683e8db3d2345253d9fbfd178481f5971f0be1ac5fb18ab20e8fbcd232da6f3f72a5c839093963e0ef1f9981bc7720c7d72d2c1acb23283d964fa9703b9064d40912524ca424fb159fa8c47e2a25cff3c450e9315a585592f1f07755bfe661066b0de4187d2dcec224772063e175feab1ca5195641c2e7eaf25e32c9f89f25d967d8f9158385648d78cfc28c99a4c562ed3)
(br 146
(k 7 11 0xf347c4fc9779897156918fc248b8479cca311739d6c799fcd7b78acbe44ad3f3fb5e971b286a0a6650ea28d88996b8fd04598f315e77204b7519f837c6c6392e8dd462ef1151424d31573f8f869d2551978a1d44a8cfe2f03)
(br 76
(k 7 12 0x97097bc6a2c71430ff2fa8c0c638fe4bcfc4ba2a4be0678b4c7fa028a93f78abc1b52e2bce60ff478faaf34e2a1fe97d453f196d38182e9fc738dcf42366d1cd8e4fc41c6cfe19650d57152168dbc55e770af34e2a4cd1b3991f27a8f9fe06103659f4359b52ee50aa448378d6812249a12e5f0f32496cfa20c2facc8fa0e97a36798ec399dcca0e6418ec37acc2d9dcbaa3)
(br 166
(br 46
(k 7 10 0x1cc7f284172d33f94657a1c638e65085798ecb404c28f0da2c83e8d67f0faa30d63eb1cc28d26e35cde41a061fc95a3eab20d4657a24509662ccbe1cd4e3c6020e6a70e6a10c734cf63f8e6b320c9a4fc394e7332df1b1ff4b454418837fc0e7a91)
(k 7 14 0x6f1fc4f8959bcd31e9cc318be974085997d220c67f1cca34493431cd3398fe0b6379564f489034cc2f8b635cfce54b9d41ed034886f40503518a331ce640c9b972ff27f014b96447eb240e320de891033d94e959566992e8126919404fa610a341872a845192e9b14683268819fc30abca3448b915e3f92e4d3a863a6c8f103729179ea0cda34d0923684bccfa49))
(br 46
(k 7 11 0x788ab0feb932e071f048aaccb5793f6987f14e9181bfc9993d8a9e2524a1a7b5181cbc34d018ac1c0b73f6ba0e0b73d9787318e3f89145692f93c66f1b14723283851db5e73f949330ff8cd2c3fe6673112f111f97a8703a88b1c0c8fa03151018b9ae1fcd79bc6c46ce68ac1e8235d4f44c6bcad3722e81a3f4323e31e6e28e7ef323624485a6e3ccb6619fc1eb375)
(k 6 8 0xfe4b9d44b8c22827f7286f20d46812a25794689143554c20e681d45ca6d23e0d6659376b13f4b9edfe256a325cc712ea8cfde67d))))))
(br 150
(br 107
(k 7 11 0x52d150b34494d4693ef110e2368d2d9560c2f3ae88da7cb124af9a592f3e62a1742e8ee32a44a6a35e2a314b8386f52c588c2b1ad26d9282793e8922646d13b5a2e9d9fc8da265064a8fa45e2d3216418419bc5d488770ab3bcbc35a7cf942d12af)
(br 137
(k 4 6 0x4b8a331cba11b2f88c0483a3e47d624fe16f3)
(k 7 13 0x12b27ce50fe4f91ba0a5f010fa22457a82979224d2028d0c2504927db0880a248d2024d1e6809f69a1ee1ee0f013ce234511f9292527c92cadee24a49656f779c2426e8dd85254888dcdd254f9112c49ea4a9f0b69f6229eb94a6a4b2b7b89bb1c88cac7b92507faec460e9f0f7aea569fac49ba0f0b7983c6c31b161b39255867f072ce919439289f4bca988bde033b)))
(br 70
(br 166
(br 141
(k 6 9 0x1cc3faa42ca145490a13e8f944e7451e7091223c53e7291f79897a144fa7e1ac6f97a8c7307d9b9fe033b0b66983d97c4fcb64bc9e6b5185b1ac359446d11248974fed7)
(k 7 11 0x45d033fc7f98e4062e8f8406766bc5de23fc8fb5e073f11f8189ab5d2378b4c4dd3326f038b881d063e47cff40e22e52561bc959ac7f1cc85a2841c052347c91a3f119d91747cada5e8bc044ae3f4124697a7e514831073f95c6427e3f117fbdc3fe6e34c9f93ef731e462169127ce58b8771499da169f3963f09))
(br 158
(k 7 9 0x214e91543cd0a74cfc7fb4c223632a86bba46b9767e4ac8323ed769c0c4ae221224dd3f1f45dd2256c779c246b8d79b89fa3e5b07f889011076f42cdde71b0b64386b14e9127c8ba468dc0417c6b998a736bcc1ff23799638da0d0a27620ec69f23699a5f5b48e22f7)
(br 182
(k 7 11 0x4cd0312b3ce32f7079cde260b7013ce76252a0a6a7f28daf1b097ab7332173f8ba363cd0327e819aee527627daf1b12f7fbde3250e528511926b1744e7e44c72c5e661af2946606e91a641cff728d726e95a5ee58189796c79cde3650d334bc9990197bfc8ba5e83cedef11)
(k 7 11 0x23e899ff331ff0317289a321e71f48cb64ac9b1e674aae6e40d1385cfc256e9899fe48d131af1f788d74bd2b07b6bc7e06d311f2da6e8591f3fe66464a49ff1f1fe97c4606e509b1766e8891948c81cadfe1cb49444e98fc241072b428851ca79b2e3e257090839592b79bfe3225f3b13f1f12f7fc6622f7))))
(br 62
(br 158
(br 114
(k 6 8 0x11f3fc276cb8f91f35e365722e45d1e5de7e8f8973a5fe7b07fbcc9bc6d0a1071bb091f4ddd29f26e6596a3dd1b40cde1ff5b2e443b2da72f)
(k 7 11 0x16b2f16a4193e3dcfc4fbcc8088327cd78a89f8dabc256ff4181969774c7c95c5c418fe4ad2eff4f92b3fde70910627665c5d1b08498596ff4f89f146e93e50346daed311b48c8da47554ad064ec4eeb65f06b4bae49d88dd8e224ae9a834f93347d2346d2b3e5e610a830858ba5c37cbc7fa372b13e7fc8e02f7))
(br 166
(k 7 10 0x7bc648ca6e831a64de1225caf34dfe47c91c65ee9f10b5791f69a3681b5c58a3e3de328dbcc35e363fd5e35da620c6d465ef2b10a7b8518d74ecff1b24695abe2a0e64552b3fc6caf1524ad0af7418958ff91bdd2f01)
(br 174
(k 7 11 0x1065b1fc9728c4199625665a169f35e2aaf12b89a228c92b818830cb7fa7c2268aa0b5e2ad304bcadfe09765cac9f8f8833fc25d8ef33a66f0909da8acb8f8d325dfe1ff3320f2347c65cdd3e1fd07256ff1fe9dc7e8232cd31fcff197039791507f81b5c20e6f0985b949783dd16469592f25e25d3f4550497a82282e53ce8acb8f899a47114249788395bfe32f7)
(k 7 10 0x7fa764dc206e958cec42cbea3190f98d8e91ff11222b123225e229f998f9958f9404819ee44da71197d143dd039783fe23033de5646463c5c57c4e660b72b1ae2ea23032a406fa7bde563966e738dd0495a1625685c555e8d9194adef29))))
(br 158
(br 54
(k 7 11 0x4cd0312f81b94f320622f5b1fd033d92b3965ef70913963e7ba2e04dc7e06e53cd621231f45df3091e7130d33d87b559332667b2c5062bd09106f7959e64dc5068697c5458a5f2345dcaff04bdf31569a3634cf909b58ad606d7)
(br 46
(k 7 11 0x20c404e535e36979f27f15616c7ba36a13984be067ba36a723cde34c559a68f2367ba84f60ff819ecf941a441073b7b8d320dfe0b73f46dae3dcffbb895bdc1fdef3b1ee69bfc107018db5d3e4cd0304c9be031b1fe54676f713f9489f396a2d39788b9fc959070314269c4c69b5df285)
(br 66
(k 7 9 0x8dc0447e76f7206404837b9a6ff23e47de639441c0cd37fac48b9ee3ce3e6bbe450ca17b87726e3e14241bdcd37f820d471b11746d06d36b8f72366f34d669f266819037286b967018d8a71ac91a76a11426f7b8d729c9dacda72f)
(k 6 10 0x13e1cc50bdc3591b379a69f3f8d31ca799bc9f1ae83518d72ac729aea124a6b9d28357832d3e799caa11e648cb0c7dca9b0958f6ff74a0d2e810fe418f916650a7ce63b869acca69d2a120cf691))))
(br 54
(br 166
(k 7 12 0x96831ee46cf73d8f146d0385a447bcac8ca16f30f73d8f320d63112160e94190350c5d1fa087b2b681ac622e50cb8f8f7929371cb1f10679c95621e672cdd2585c2499a563952ba08d32ad2b3965eff15e454f16985d23292ad606d7)
(k 7 12 0x45442e7e24b1f69bc44ae5f03216f3043da64af70833cdef1118e8190b9f95e69c4c888d31a703488f7798f795bfc8f8f39b8f31224b446561231f28e95bde4a48c42e932b12b7bc968709097c94a1c55a616b3f07ba1b4e06d7))
(br 160
(k 6 11 0x69c5d1b3dd3e958f746d158085594e41a45cb3b11778a2a0fe48bc636244a381b5c819338b9038fa2aff)
(k 7 13 0x12b46d1f256ff2368fd6484895c0d1b6b84067e81b5c495199fc1c72a56f747e761ef234cc7bcadff890ff9990946e6e3fe5620c46d093fa248491b3de3235d0992a14a246d171ef1f0d78d9ee84c96b29f080c95199d878b4d1b6b87bc8d19203157fcbc40c92a331b23272c567646d036b820e6f1712272c7e130b))))))))
(br 99
(br 62
(br 128
(k 6 9 0x96a5c851152ec7337851cfd2e8113e3da16a922e48e9ee51ea32d1b4e5158983c9428526425e668dc963af9)
(br 80
(k 7 9 0x9f3992e8110b798f55d87a84d9ecdc4267acb4f9b4ad9394da366587f79846cd62368498537370631ae6e4267acb4fbe49ea324e54113e26df33d07346a164fc666e22b374ad1f23a7ca5e085318d7374fcf596272a0c750b0d639a7d72e5)
(br 88
(k 6 10 0x9bc74f30f73ccbe89a3c42bd425f5d1e6f92725dc0d0e10a6f4f879a1453da612cf33ca1d661cc8547c943f4b27993eb9)
(k 7 12 0x27cda3f44fc94b25c9ca29b0908e2d8b911ecb69bdc89a4a62bf492be45cb94c34125e8184c9facb8e897236262365862f5b11746eb65f1e6b0a73132c2a693d9cb2dea4249c9fa3dd1b4e5ea27e72d05179da125f1fa79977138c87313e5d9b43da74a325a1ed3a28e12979290b2344ed46234e69f09f84909798fd72a5d7281))))
(br 80
(br 76
(k 6 9 0x2ec80976f912f2025dbe67a5d26e95a7a42e76899b41f23b9e88d87ca5ee58f8ee9289bf4a49ca1ca871135d9fc76097494f4e58b9493e6031d)
(br 132
(k 6 10 0x4b48cc748d236799746592b47d1b45e7a13f85bce5a25af346d845c848976f5122f39b91747d974d23229262c2d1b9ba3e3ccbb8988d23c1fce68f8859ceae9fa5e56fd)
(br 139
(k 7 11 0x3e47c97444d1e44cfe6d0879b8428da8f2d9394bc74358e63fa348989723c85a1cba11f1336843cdc1b69a4fd4f9ca5e3a5312e3e4fe4ec9f2c4f99e8506769f08721491a6c2c9ebe4ba464e54f4f52726592f5dc4cda0f9309745255197880a935f3d636851023950a10ab1368910b2872ed348c95f1976b9ece63a2449f394cb10a6b27689aed1a6f)
(k 7 9 0x3b32c9cc4c5dac2a6a3489a0644df27b85dc4d0b1771b809744753b1d88cced964fe26fd27691a3e8c835a354d2887ccf4394d68d476b2174175f31d8091929a511139e8cb44d1a8ed642e53d2e949a6cb4428ba1f25d8ec04df33))))
(br 98
(k 7 14 0x7912e91078a1c92a44f22e50910248c5d2e5314d3dcda7e8fd3c8f13f47e9e47ec252e1748ed3481a27112230908da12bb474d71746984889e23f489bc4f223a7ca167ba5e8ba1c2136f0f71736a3c8ba823dd0988a34c20f79d9418edbc8e9e623c6b4f9775923a9792f9285cbdc97c2c5dc4e832d12e4e63a42d1d3a8cb1ad3e5dc5d024249cbd43da3d226f0bb4adfa1bd13978fd859f2176812463a99)
(br 92
(k 7 12 0x42c9b1ad2e791fa6989b4ba0459902117698b33ccbd0e1ad2e530818e91d3f4b223b3f1fc3fcbc3f4f29f3585d11758892a04e5a09e31d212fd8f9844293a468971cc7b11ab7a03552c821e375f2028d9e74f2168da7c27c8d79840c26173f1ca9289f3965a20535396032f1ca4cc9dcad2f40bdc4ed634f95d5356397abe164810b28da7c5cd645c8588da731d8b8e52370197a1c2c50142a75666f)
(br 122
(k 7 12 0x25e6f078c7d0930a6c4b86d475a625cb5a5685b4ca62025b20642d2b96a5e2e1229710b48b4c4b5a624492cad2e598488dc5c46e2e5f0c25888240cb20f6810f61ce56b126c941ae7e8bc4c7b9174087ba1562cb21695840a16370137a3c23e9112548c25a62748522e2f8f12373980a04deb3)
(k 6 13 0x79ccc7e89b1528f89a3b2545c37932474994d85b21625685cfd338ea5c8da5a4e81ceb6b58cb998858dbe425c9a810e64cd2e598e9bd1e0f1455322c9bd6701))))))
(br 98
(br 124
(k 7 13 0xfd0eb369fabb0f542d1a23e929f52e9f15e759fad722e0fa1fc9d8bcf6721f5fa35cbb4c89f20c7ea2e11b1775aec4e4fd578fd5db5e8222a3f576d7046c5d76235aeebb0a044251a35c75ccd09099abd094691741aec2ec8327e7a972e89ea3a6f1ee25e3a9ec5e7207f318ef1d4c844cd74c8308da7f848edfaa10a0a735937a4a8b837cbd2575831c4d1f282276731713a3089d3cc95aef1)
(br 89
(k 6 8 0x4ac9f0de7993e1bcfe81135519ee4be071107f4fbc4818a340e2e0b7257591f49537848399ee8197d3291)
(br 129
(br 79
(k 6 8 0x272f74ecff1221f427622f79d8836bc945083d9f45f4b885a769728d061d2f535c8ca925764a3a5119bcecdf171254885d50a2309)
(br 64
(k 7 10 0x912ed0b149c093da8c747f8f7468910debb9787fd453f3dc9d8eccc7b91f3de3a8585d85dd45d66f176ab97c94a49d24f551888d74ee9a09b9bdd6bb978d713b398583ba7b510de4b906659197bd34a8c9437ce63b17)
(k 7 10 0x1bc9ca12a124af125e2863b5110926484aed4245d25788832646b9d66f48d243c4ba2ec794693b350ff8885322e759bd225922e928972345dbc4c24bc8d25e2ecd7a6a7317425422723b9ec8589296c971bcf68f1ee4690985a0d226d)))
(br 79
(br 139
(k 6 9 0x15b4ecde41bdc1ae7620c8ca766b858888d6ff9982fcedee9704b96622789220d69730a8c9b94d2c33b7a86b137a6a844552da686b88a5dfebb)
(k 7 10 0x1fe4692e6117651937399062e43f68288bfca0bdd2e7d1465d9114944fe1741578f399925277417b9bc7e9d23f4c24f49d12eff888e94953748836d845d2c2a0abaa4bf54309088bfd253091524b3f4b53324a7abdcde1842ea84e9039cad064ba6f113de1335))
(k 6 10 0x47491122eb23a4888e91aeb6b9fc48906468834e4eb8582c9ecab079275d3330b2eb2329ca4af78ea5c32dd6445fe1562269bce4cb37bae5e0ded744cb0a9aeb22244682ff4691f24a9c9be3abb)))))
(br 105
(br 92
(k 7 11 0x1d49c90a4545974c744ba0c3a62a23a7f9c90ad7097a1c3ea5cb20fa97418539fdaf0325a1bd3a3e9412c6563c442a063a2ba6f12f27a1ca3141449fc78a141bc929ede29d6bacc1e30b2362e10e75978c20c34122e95c44faa907d117749363a1d2358a33ea1e5e14e3ecbc3ec2ec24f435ce9409341867a5d1d28ca0e7d1021d3173fd1f3ea5c3ea768245c7e9e48b94e850853a62e9711737a7562e5)
(br 116
(br 139
(k 7 11 0x9f2c4811524089d13985a5c87728972069d4fb2c4fa3a9d82349f9fcedae830d74e83ea765f5484091b0b08328ca9246774d24a9d4fa2420c9f9d6d709d27a7e398ff1d4093b2344e8fe399231d2c5ca32ceb4fa9c9ca56272b1424859fd221394897c6f1fdae4ac2769278884a44db3b24a53bad3e0e6b10a79ca4492bc63ab3)
(br 114
(k 6 10 0x75a3c42d967d29c2648f20c959f61646447cae06d722a1ae75a3cb329e5e244b18ea470712b42d1e1036ba130b1768aced0627684c445353d84a05971f)
(k 7 9 0x29c6bc2c20c3c92ecb849252d66b1f16a123134791311f2b3ea0e2ec9f112235062c4fb3f4ae3ea92164949924aeb9784a5236b89929e3b4983acc9488f958a0c6458c967e1132529cf508f54843aecfb139792516392a2485a0c5dc4c5065623c839ec24409122830b41b5e3f03)))
(br 122
(br 89
(k 6 10 0x24a8fa7496a3a2368f8a77ba7c29e36d79e91b25f4951a042253e46d2347daef127e4b50397a3e47e1224a8f4c91b3dc95a068dcbd4e91)
(k 7 14 0x23c3c64a890d78d8d791a9c9ca4624a8f1aea7488a6c7ca6a4a9cbde832b092a3d221f6a208f97c95e2a909fd049f8c89fa8e9da3c7d8e919475fe2822d499a4a4a8991d4969a8f13ea72827d9782cc2c92a367b16aab0f192881a0a263e2826124449522495e26d16a1ed123e90653a05af0313e0fa53a7d024948990392a3ca7488a725b0b40daef9))
(br 68
(k 6 9 0x42c9d1417e93b031133e93aa909dcbd4eb30a73e891204318df114e8835244e8c251a05fa9f1224e88f47c789749d1f5523ac75c44f125e75a129159941207113c5090634ebad3f25)
(k 7 12 0xd7162f71d71715d1662258acc8894127711368b1277112cc0c5888bc45d6a911e7593e6b92f25e5920c9f27281b5d62f90d745ca78188f54848c944bd2258a9d660c3412c4538a78890b35ca730840d2b36a0d629f09f58acc48d3b42cb395875976a78b94744e068113e4087fc0e2258aa4282d7309021d72fad86ba05064ad070eb4fc5d2f53b94fb19)))))
(br 101
(br 129
(br 127
(k 6 8 0xf742458a229d16b1d07b2d92f13b411431d559d49b8f795a0c509373c9069f10e1427b2d8879b9374ad06bb)
(br 143
(k 7 10 0x13d748da1f5ca8988ebdce530d04474fa23a732ed1205dcf683097487ea5c5052e7d5ca041ef1d3e82ed0236c25d25cac4475f27b919545497291d5353d8491d23ae55a9764249ec746d27c8eb952ea1)
(k 7 11 0x24a7d1caa13a43d49d2145593c978e8475433d1d71972a3c4cc9775a7c929ea2331d28e8bbd51ef709f3e84f07d74aee261253e97281172b10f9aaa92151428fae59ea863a141544fa1bcb25b162a08a9a8d34292b58dbe5ea3942d93a3a5ca8f0fa9f2a227a7d3c94910b3d26ee9729bdd72f)))
(br 114
(br 80
(k 7 10 0x47c4787d27cbc4789e25f3b1179ec750af708ecbc9ec5d1e22e45d3f1913227cfa4662f2f42bac29c9b9f475c5d3e11a8e93f190c64fd163e45ca711775a7e5ebb0eb4f92b7b88ea8b2b27e3e1f28e93eeb8ba5c1f616465ee5151d09fa0c6515838814aca2a1263282848c2504e93ea7e3eaf)
(k 7 10 0x475ee1fa9c9f52e08f9bc8ba3e7d7ba5e82b91d65051d0fa5490940abc4250228309475453eaee3e11a3c92e25e2225d02eb8bba44ee361f42dad46f0992d4ee3ec8dd653c972ec4cd233eabc4fa3627e661ac7d97bae0e4ec972ee2e4bd190de47a5f1b2332b12f9dc5def01))
(br 124
(br 128
(k 6 12 0x10b1d06f89aec96a3a4689c9154ac634c9bc9f3eabc8d831a3cb62bd1b3792b10e4f1553babc9f91bac44e662be370705d90b1d8dc5c4b4a925a638da2e12f31a163af7)
(k 7 9 0x25caf1d7411ee57ac43092d3f6828912d7594f2d6364b484bac96a3a5dc6e2ef512e41d1f4bd762ec9f25b2f7588d0ba6325e6d08d378c29f5784f9f446cf742c743dd0a8daa879a5c18de641abc8f9632be5ebb2c658d7645dd641d1f57a7e7aa1))
(br 139
(k 7 12 0x25f010f24e8b13a8858ebac3d8e6214733784050a8f1ecb64bc8d0b956d0b1d55906f72023a63a2351d7588d0a1a791947a3e2fc75ee972364652f759577faec809018d896bfd7625c8f75847aac3da5c46962837baa45349d9d835d451b236f515750bfd7606342a844691950c8c2133d46542119a6a8496bd5766f0c25087d35a5dd69f)
(k 7 9 0xc6ff0e98f9097faec998b93a612971120a6979bd4225c6d18cfa3a484bfd06af08d212a11e57614c7a9d6224e94563e6f578b94bcd4405322a2e91fe7bc056a4b496aec4ebac2d65f1b1323a50125c833eabc1ed2e5587fd04b141bde56a9)))))
(br 93
(br 80
(br 114
(br 155
(k 7 12 0x7f9b47f91b47c667d236fd07f1acda505230eb37ce4fa48d3945ca742cbc45c794b90a1bd0945d06b10f32147d3f6121bc852828b9b52d3f41d2b09bd02ac8fda09f67629c7d25a3ec7c3ec8d177fa7ca6a8222f5f9c85387f4c9b4a0bf69210aa7506320ac9d66f29d024d14e4c9b49cab247e827d74c7427c6d3f941465493992f3ccde47d1546d0945ec21cca49be9a1bca742945505fa8d)
(br 45
(k 6 8 0x16b3f48c4cd5e14f1d9fc1c53a0691cbc406669793d257498e94940646ff25e10aa720e7a236031710a3f88d1d94d212fd0f63eba5071f)
(k 7 13 0x4752323a9590191bfc41a031710a4687e91a5541c7c7f8e63f91b0b54fc1c8ebfc4288d1dc7e920558e85aa1255166be9dc7c8f874c7656ff45d063fd1b11b1780d8c5aa2e47c9791fa09b484a1484a341bd094286f469369227f0723a91a56ff132848969b56b1f45d061af2f3fc1b5d29ec749792f6bc6c97c5d4e50517236034d)))
(br 124
(k 6 10 0x1090838fabc4760e44d019784cd24d744c3f67a3f693098f89cc752d4062f631239791d838a19fd3f2c6759396bcbe2e45c4fd638bb5c7ec247ea0e3e5b23e4b62ef5)
(br 129
(k 7 11 0xeb979fe5acf43f54d214de8d09e273172a28dc7c899d72f27a4f56a9ccfcde25e4f62f3911325a7ab53f83f8a746954797f9b429a9b9eb179f89b35d138f847692eb26e55c4e5e771171794d8f874c249b22f3b21231bfe6e0637fcdd4e9f)
(k 7 14 0x12d1dc97a3a474b14bdd6272b17fcf41be923aec2428eb3fd01a6a344760275a3e4cc96ad43ca9ca4c25fe2665aa6f1f13d5a891cb53f5393d55499a5691d243a4fdb1cde12ff9a8ff3ac06f75936936304ad5bafa327f93692119759ff2353878a7e8dcecff80d34237019d9614e54d7fcdc96a128dbd62e9f))))
(br 68
(k 7 11 0x1064ecdf4d1564b4df2f11f4190947d561dc80984df1d21280a343c5418f9171eb3f47e3a4687d474eb3a65e5347ed052f11f92c74378fe8d40c0c3d63e2d5fe4945d3f47da0889a2e4b4fd30aac80a5ab59795129a7ed05110c2af3d4889330c317a6c051aa923a574fa2028f984770f59b917809ad1a3ac74a92929417ac7c7a90124af59d9d71737a7c97a2e4bd1f9292312596c5ca892da0c7deaf9)
(br 83
(k 7 10 0x6bc0c2329f8b92f13f19818fd214759af11729f435d1a8e837a347fa2e7d4f8471648bb5df22346b97b4fe0e27cd78b9334adfe7d72c043e93f22e9fbe5aef509f27e4f47d3ccbe0609f8ca3b071378ebfc4ccbdcae9)
(k 7 10 0x9b9418fa7ee927e36bd480be423a9974b943fc7f11b3f8087ccfd2d46deb170591b48da0606234b509ca1e6e41d0450532e92822362f01729f47f9ea748f53a47d23e3a65e162e936ad42123c9f66e9f8191f05a9348d97c05f223a23b39a0cfca0c7c9ba7c23a834085ac8c3796b1f58ba49f87d27e0e455237fc05ca9b))))
(k 7 10 0x8d22e24af19aa7c50a0229d3578acc27ca745e024e682e505396d3a16c3e85b4dd4e8bacc22f1b42d3e505ca833fc0c37a06598a71f5ca2cce514f25aaec5cde9f234fe10b3f8853c4deb30de35a06495e29f4ebac409664f84dd3f2b16210659a0c0c20e82e53e82cc8127e6e7911b4fa0c72aae2ea3)))))))
(br 98
(br 104
(br 72
(br 70
(k 6 10 0x35cff14d3a5361ff4d20640d46e93dcfc25b134258e534995d9097bc8c44e662264faec898e2a315944d46e9968a6b5e367bc1c424ff44dd2126ff23a9d9fe5b27e8f9ece21ff4d3a53697)
(br 76
(k 6 10 0x1ee7327ebb1333dd1b39977070792873f46c8f9369211b8ed2541899032edff150e68aa06b313d3f49f7f8ff026d25d31529b033f63a97)
(k 7 12 0x1152773f5d86f21697a3a798198e23b1f3fd2e535ee9b1ee4ba7c4349f48d762468a9e43dcda6f232974d90b0f726c64d741abc94a4a1414bbfe9a3a4fa1af254a61a4251b40c9f92e99ba63a27c4f93f8ea5c476b62069b9f93f838af9196627c89d0499a7f1d4bdfc81a369f8bb579ddfa75)))
(br 107
(br 87
(k 6 8 0x20e91a7c83841975f226e89a3a8123685a0dfaa107d5362a7891f4ac9fc4c46d3e9f8a395cddfa89)
(k 7 10 0x1e29b1e69f16a468504a2fd508734c9fc46a9a475fa3e5325349fa6d6b0322e4251a1068929a88a3536584479065d23b4d14125ef92a92d8ea12fd5091d40c97a5683bf495a06f94caec10e41975421f47e8fa5123a3e86746e9a5d44847e968da569fbf4475f3034c91d3c43e9e31b1f24767f0311f7cc251aa3))
(br 142
(br 87
(k 6 10 0x970f240be4454f9a69070baf925dfaa122a95874984774089f8eefd3a84195759524859575d14d7f9d34b282a4c544f9073baecba89)
(br 77
(k 6 8 0x25e8916a47c81a7eff4b9d425f1b5d874c7cff4ba043fd6a25a44e6644e7e9774a3440cf23fc639e48f9fe4546f9799c2f8cf3f5d91f4bd4699)
(k 7 12 0x11246c7c534998194d3f45091a9f27a46a657611b092564fccca6c0d2eff0c72ed1a2ed6a3e4891f23e4e24fd0974a354616aff27f070cf4d12d4251ae93f52e20cbb0c740c41cfcbe37a8ca5a368193d2ee7e8a9fc4fdfa9706717d7647d2eff4c9f41571f22a8392f7c9674b51855c7cff1ff4b4b8e929a25dfaa112e8aa658e2341f32f44a8c479fe0f3153f87997a657687)))
(br 132
(k 7 10 0x24c3d9f29b2523a65a12e7b04b9c53728a7e7a7d13744cfa1ee27dd27d968a32ec7f11f4ad3e7ca5c8f9f2ab7ea2436840df33d2e846646513e5faa113e445ee2769f07139cadfe2ec74a8c4add29726e7e136c70389cd3e972ee4615d5192e714d479cf5f28d)
(br 127
(k 7 11 0x9b0baa69faa112e992064ac7ba7d2e4fc4de4226e8999a7e671e576504509129f57d645a92b1129f578455424ccf44c94150bf5765516a1069f578892349b91a9f13f468f2995d89ba2e818999faec27e7b5a9322433f3dd1b2b2665789baec90cae7e7ba7d2e7d)
(k 7 10 0x85a0c7bcac50aec3dcd63e89ea05421f5129f18e7992f25c8d25e995d8fd40c51bcc8f85a91a44db65ebb4d827e897e9d52b0fd50aed5e1e62ecf34490727af91d33f46a8c2472f4fd764fde69b1411ec8d749fa971464b86f31e5627ec71f28da7e7f7988b9fc46c7d3f0df2f5da64fb13))))))
(br 124
(br 107
(br 76
(k 6 8 0x959ccb59fca088b9dc9f98e560e6774ebac8fa2e81a562125fcad3ea32da2433f8e92f1e4b6a3b510833fcfc95c24c6bb)
(k 7 10 0xbb2123eabc8e9634fcba84889afcfaa314622a7d5786112b579c6128d176234fd578eb28c8aa42b18a69567e20e72bb8b87595e6d0e28d256519765d10b95a262ee3efd84a843888d4f8909f43c4e240c943f542494e30957871212929ccf1758a12428e9c44e4f7171e21bc7d3885f8de7740c96069d))
(br 122
(k 7 12 0x468bb2ea73212420972ed05124851a610a325e2e1464852f171e625c28c9639c0d3f09468959e70911da8a43174e9c44e895bae8227c81a7490a5e2e3ad1b10617d3f030733acaf3bce56a8110b44e7253539102504aece626419756a2065d1e671848bb21e2ea105d9c881a7cbbb091f2ec89a2eeba081fca397a2f1d081ce52b338818e71b4fa764299)
(br 132
(br 80
(k 6 10 0x13d0da2ca341cc79abcda4e8732bd1a7111747e7a1d71d27cbba19e611d8f9ce065d1154ae3a26c639cd1a991ee1327f9ba3efd)
(k 7 12 0x3de56892669ba562571747ca62369f0e72b22ebb3ccfe992c29288323ecb2573709f3e93b254485744b944413ea7cbb4747591f39cad332109f2e8fda085d057a7e569e89f9bd851a161418bb3cd0e1064db1d1a7ed05326105d8e92b4744dc79cf6a212e9f3cc27d2e9ecaec27d4c846d4642d1b3995e9f3cd1a2168da7c0e7250e73db0cac39bcd3a71))
(br 117
(k 7 10 0x1345d45d4244d644c9f44853a4ba6a104551f4de1464853a7d2ccac485325a89eccd254adee4945089b1666f33a642da5d50ad65e2a32f4fc3e95b58e5e2744bea299284966f1464b93a4e542598bc7410313486da284928a15a9254ad32818e88d2645091d4c9562ebb)
(k 7 10 0x63bcc97a2ebb1394f41be82fd50821d76c74c8814e9544485d508f34e8579749d2358e4e4af15e8313af313646aed03592723f48318ef31fa61a084b99c2758e57bcd027d08a3e95e4e91a25c654c90316a4f136650974d9ed023dc5a9554ca2f3711a25a2e5b56a176654cc1e423dd1b18f332664e5ee8d91b8ac5c3096a0965d8ce6527e8f86797c55329b23e958409065d5aabd431d)))))
(br 99
(br 76
(k 6 9 0xa0c5447d3f4bdfa9b1027d08d74a4412e8726d0226d423dc8a9ef493a52290c744d84f8ff5d3983e8be7f5d91d234f38a86f23e37c0d661c4911f48e93ecb0fabb3f52f09)
(br 70
(k 7 11 0x418e989a44a689fd05d31d2263a63a226578bf3f7a89fa430725d155c889a440f6f7a689174c7425d96358f6b9999bc8e8e91d3134882ee5b4d0fe37835a5cbf3f7a89d25c27e6b4ba2a6f5cc5c227195850248cf59087ad347bd75152e8af44c4bbd4e215f5d23e89cb46120671115b892b26c8e9eeba9115e81749f44add209b4bba67e1262d85b39976f3136e9918712569d9369115e3fbce2b09)
(br 80
(k 5 7 0x11325c89c545cc1c4bc9f5ca3b3311d488977a91525d731712e3cc1b6bafd91a2b09)
(k 7 11 0x9b0fd37a7c4192d4fa5c1ed414854622a3da0d3e2129f4b9f479a3a1f4b9247094749e476060f6710a5d05725123a7aa04de474102f53e9729f4ba7445dea4fd495745ca12f70daf19289d2266d4362213e4d13e6d22e8189f1eeba424a6c56e27d7488488f2cc9b9291d749e45750d519bc44c3e8a38bbd65a23ae984a5cea13f172266d04bc951726c74818de9d08325e4a1069b13a7b749f50291))))
(br 89
(br 92
(k 7 11 0x3f45192e5d0f70f27bc740df1d8b837c763e672169f4ba0409697e1675a5e2e114889fa9784a444b84fa5e2e50497849213c44fa5c42d3b3ad2f172e84fa16973acde9d12228cde2129120453e56f725648bad2e7d)
(br 72
(k 7 11 0x1eebf25c4b50312e3cd473fae897409f45f8f74bc5c99a2a5f92f8d8737b95b3dd2e544972fe069904be93034c93b3c47ba7e96a5e2ef5085d24e68ba061374b24b037b91b3dc4453e1f533035f91f4ec8ea4a38cac9fa464763e9b27e81c2d2f090204f325a590745d2e5f8972fd090f13f92f17228bf1c445d2e5fc94fa12f8ed2441e9681c348b90745d1e971030872faea9286afd32eb)
(k 7 10 0xa326c8bbd44ba2e379253e84ba2e379c63aeb0711fb114b89709f5764a7d12efd28c244b8730e69f3ce120fa17e2e817a8810df2f0e249439ba5031d75a7426e421cc2567d81a8c8f90e484fa97849031cca30f7a0a42977a8a303ea8e427528297cac12e83a066f8690217e9792c9706f2fce2a390c75d699)))
(br 79
(br 75
(br 127
(k 7 10 0x4852d14145e9a7ebdc1f56b3f2861fb69a5ac626efd9fc2488a321fc84c66c622290c24990b98c9f6961430926442512af2c288a427d1111fa5d449214451a484fab9959ac424e24a53f274fa1f4a6d2471488811749d12b9fa06909f5727b089488338a5a249935cdcfa111909f4bebb)
(br 92
(k 6 9 0x197334943893a224ba46c2429f717ea06909f50711f495099d884a772b35bdc8493a7b8c653ca7881104bf0b0ba4093a7bcee7f17)
(k 7 12 0x206fd1393f5251c4f6f71111c63e7b91181a2e9087b2ec3d8fd51c2d220e27ea4281c7c485039d9253f656f739c2440e162136307d9fa067b08317e7e1cd0981c2cbb8f84caeca7a773f13b9f9769120611a51c2e7e5f8b845d41a6a733b7bbd45d996212bb32c41c2ee23d5098ca0e4ec9d93b35cadeeaf)))
(br 93
(k 7 13 0x5647d8fa24a12344c840e4b1f4dd174891a5a9431d26e2462a91a2f0913f48e6e264918bbd4998909f509a58849ac7d096102889f4ce2227d35a266e1cc3ea126b919372474948448ce69926f171fb095087d1025f0813ecdd6aff)
(br 87
(k 7 12 0x7d11d9282e9851584a2448d022053a0da99a6d2227491a17212969caba8acac8a941aebf44652f4dcfd126f27e8aa0e4542e986660ba7ec8c2ec5612a10e98aa4241d151074d883858e93ecfe824ec30a6c83b2e6626c48461b091b3892b42dd33f456128d0419373f46883095c56529fa34e220d4220e8aca4216f535cfd02b5)
(br 81
(k 7 10 0x13f4841853f41ae49d1039f8fd45d0d2766bcfd7e9111a52dfe6b9730710908384b5c7d2126b9c51a0fb3b425320fa38afc6f48c544253f6b890cdc22b414866f3f3e846e12d71fab941881a2aff1198aa07091fa9fb5d7e89)
(br 123
(k 6 8 0x11b0911a3fc6d419f495a0e2342e91a8344ae40e6bf7f839c8d5b7a88924639a35729d1063d8611447fa04fa284994dad448c7a8819d9bc7f8861ce564961abf3d92540d3691)
(k 7 11 0x4dcdd2226c3dbd56a0b53dbd57e2fc425425fa1a911ae4852b7aad4e6424b91328487b5a8833c62ef509fcdcb93592326517509230f14567e6b1ed6a246615051541b5cff1b06f488d74e91b1ae9d5a91b4247e9449d0de659067f4490b212468de5aa6c1bd224e8a12056a7b9f9170892650620d1a50c244d89b99a2e26ee92644da3612912d62b03))))))
(br 129
(br 64
(br 117
(k 6 8 0x4d9232f25f2511a5c85dcbd1d50c5c5d8fa42e1a4fd211ff518ea6494a4a97a3a474f215499176ab9fad49792f2c8ff8e8e92645fc95220f717495ae9d)
(k 7 10 0x9d7ba6c5abd4276665abfc4953a5ab5c6b8f53fc3db5d6a26d760f667136d74ea2426d3a1f51d5d8f51225dbfcd726cda172a126c1f43e9bd22495ae9d1aeb53dcfc5d88ea65222d5af1512247c8bcfd7242c41ad448c5dea16a7b1768d7f8fd4944ee9b171362e67292bdc4c92b4ce9a7ebfe3a97))
(br 54
(k 7 10 0xeb5593689216338389edae9d1fe25e55759ae25f3d4e54d07b6bc5dea1d6d742e12a1212495094d8419d6899ed174243ad1e424eb35d372528a4423e8dcf52978a4217e2e3acb09d288a9b174887326c4fceb50a22d72c21cdd288a46128d)
(br 117
(k 6 8 0x1190e31d4967ed711e2750b27a9aa342464b1d9fc5c486561c4992665a92b4cd363aff0918a93d5262e13a9192949133518e8a11f48d0ce9909995a76432f)
(k 7 11 0x515abd44893a2849d5ab5c4896aff0a15a8508e2d74e88d1152504f4690637d953924b0d48cfc848a8c7c4c96b2f4fdea11a4ecd52b0833dcfdae1963da7447491a887d35c4cc74914ed342d4833d9573f7fa243e89146a3a2431d1322228d84a45fe0833da249b1fa910baa1235af15))))
(br 134
(br 59
(k 7 12 0x237172d48d89fabc5dc7c4e65e14481265af1b5a8f12ee2ef513f4c823aafa5a7f215a84cc7666ff1220f191cfd6a4fd321234b13f4b529b693f8ead452d3f8e9334e5229916d4744764a919f9be0e4744cd3f8ea65fe28491142bb0ab4491d4c94248ce44e4bb35c919fbc62eeb)
(k 7 9 0x44d1d2569ca0eeb09b488d73de23250917b8912748d758eb28576474872452f170f73ace642c9f9ee4ec752e3ad769917625c4be36737a885a0d391ea4492f2b1ee1074d7fc755e1550b1768d09d9e85dd351b1d758f111a42c8d47badaeb5))
(k 7 12 0x7b4ebc5af1b09d245ea5c89d1227b8ebdc48933245fe1ed0b2442369a65bddea3fd3f11af75c83d9f49109096556b90872448fae5d33313b17c87244b9a6bde3a9713216a5cce5564e88ebfd2e156b525cea1393fa849d1721fe3a972c91d2349909ca7e8f55ad43d8929de829d6b922eb08d285ae1f4488fb412344ce9b1d7f84791aab11d2aa848ea65d6bb))))))))
(br 90
(br 104
(br 107
(br 68
(k 6 10 0x3a434cbb9791b40d36535470d24274937a69f48ea1a5093f40d367523a1f5424754d5382be9b1d1f546812066994d5d8d3558a6aed034d8e90f18b91d46e5681d35468d)
(br 70
(k 6 11 0x34d1b23e95c0c3e9464d8a33885da36671562068d97d4e5b2064fa68d30964dce92aa9c81a6cdb3f0f15393e26d7617c9f29da72301867e5f09fa59768d8ae9842dd2cbb9f9f54707)
(br 77
(k 5 9 0x11b1767d047ce29ba027d28c543c63647d3f819ec4fdfe57a360a258d343dcfe066d)
(br 71
(k 6 10 0x7fb4d1b40c90a2e698f18da063e84096c7b2acdb3f25a237018e86d09f8494d8e9767a216d33ec5507)
(k 7 11 0x58c368a848fa7b0f63686d1ee7a4dcfa15e5d27e3e9ec819037f8fe1ca9eaec7f9f95e6d41a841762a5bc91d5d021f491cf50a0e2359063ec547b3f92b42c83a466b078a2b3b52e0e835791b27652e0e45636832968da2a20cf67d5191b11b39a141de7a4750246d060a7c6e02513ec5442d1b41861162853e9eda69f)))))
(br 87
(k 7 11 0xf244934419263951e20d425d0f7b6a1213f535ff6d426563fd09729b4408973a8449d47c9425193e812a8f9ac87c9e4891124b9d68b0d0ea25c7c962831264492e759586f0a29b8083a52e574bd0b7285f4dd012027fc54395019da3685c1ca6be424ca220e8f944d6974f9f44553652d153c63650d4d4963e1a71b0ea1c52540c060e454891121c52e8ad0c49997070cb4087120c8f1f4a12ed35ff1d)
(br 77
(k 7 10 0x8d51c0448c854687d37aec5d8a6aec7899e363e6071d08d5d93f79874aeca6b961224b3f8ec7c3e4977993e496468fa06f723a18cce849ca242f31e6a6c748ea42e59f88d25c72a2b570c64fccc588a699c6d4694d3a4eb3f5d88ccfc8fd342367a80c8c8093f79a5dee534791193a91b3f286286719fa9b1d23a8fb9606ff)
(br 62
(br 127
(k 7 11 0xf734c2ee7e1765f1ca47d767b2e847cf65d3a51aa9113498f66587b9ed061fc3da0d76a1041a0216561214b1adb4cf622a83a7e45521ad97c90c04214e9534a22fcdd769f21241884ba54d4988ea048e9d44add28d2d8752c2a6a048d5d9035645d9ca338b6388c33f29a3893c999139fba4f697)
(k 7 11 0x834dccb14d5866ef91155188ab4d3e2352ee90734f92e27c9709f74a8e6e1f29765c7c25ce24644bcad062569765bdc499031fc9baed4221617641ba4f73f45458480a165ef91013ce5a42da64cdf28b837c04f33a67f07519174254f1d279c7c749e61ece29bcfd2f13))
(k 7 10 0xa4c752d959439bbe48596225d1a11ad34fba47c88ea254647481b952e23492be53f1f09ecae120e32b728a5c1c339cb4d13d4de9b0910950c5576242a907120e9a9f698a727a29c5da6a845091e9f21297998975343893d34e9b1d14e53495a6ee94bb9606ff)))))
(br 107
(br 114
(br 117
(k 6 10 0x734f93a810e68d10223495a3ce30d1398da470111a4ad1747ba44089ecbd2b22f2d4751ea10e22da714dca74093927271869421366111a71285d22731b48e027d)
(k 7 13 0xa111f1c5a647e06e90bb8690d1f45263aa1819032edd209cd6ce246e02748ff46d1f3eb4c404e947942bb0fa464e21f4712c5d250c0cf73f03d9c49d2b6808e94053a7d6989b0da268faa15dc8c9f89fa053a3a5322651e0e958a6c9910680a857707))
(br 79
(k 7 11 0x1032768d8429033f3da8c8d81c66a73919259588dc352ba388cc6c74a03359784f10a219ec81a8e7eeb0b181a568d8852168d9ce46237013a62a27e26c0440bd458ba4404f5908e93d52581858cfc8f869c480a1a18c30a3e422c51556e062426120230a04b19f9f4f64049ca1610a388fa7391c34092d84e258c8ce60fab131cac103192c29cc35253ec5dd6d3)
(br 129
(k 6 9 0x1a73f143151464e869cad0b4ca242fe7eeb1421c4a10b6699f67e2862a21abb44847cfcbf75a048e87d3d9121551a34c7b4e890a253204fcfa835887acfe3abb5091f3fc58cfd366d)
(k 7 11 0x13d509fca302663b014483bc753d508a74f4b08df013eaec20e8ac74539467d80b4c449425391eeb13625ea3448404f197a249b2893f1d68dc04f146878c6ceb4c91b137231a707091a6d773f588699767713f7fa0ea30e64293f5d8a327a7321451ce5eb1b04bc53cfe3a895dbc43c6360ee8f28e721ec4e9322fd464794f1d1465391eb19fbad030d))))
(br 95
(br 117
(br 62
(k 6 11 0xa08b223d632b11d4e50258c34234b19592f4fe3b032562849cac63af92562c63216194a7e812c4be46503102748a6a049fac6332b3894e14451a0481cbe4a9f161409614e61a585374be3248dd2e5)
(br 57
(k 7 10 0x11a4488150be49cc0c18d423a51ae5047db4d39584ec04404ee95a85f212b50a3dca474e5818a10aa4068a4a4b18e9c481bd53f2f0e94f847a7e0242447c04a1212e92a65609f84c651d819013a5ca23aa123ab12568ec061aff)
(k 6 10 0x15757e569ba5e631038ea4a495123e5037ad0c3950346ba4165024491d2c4817fc3413ef51650d146a1408f540454a06e94690d21aa940d1223695aa48ebfc8089cbe5ea2a626929038ecbd1e55)))
(br 122
(k 7 12 0x9691a34d1b4fc8c8d8f74b91b91c343d8a948e362769f25d237bc5c20d2e20e1a4e55211f519a67bcec69c2c519a71b4f95b0d328e1b3b11d4e61b1b2fcfc4f90647441c2ccb4bc0c8193940ca98d91f44cd340c4684e965021025d2726d50c6ce625c5352585961175258da7c8186f16637391518d94258c74faf9)
(k 7 11 0x50be48192372ba44367625672a1a74a027b9984fc6501435a623286ce4e513a84874b952f2b11d44b2e06ff04ba56e94f91d12e9f81881a0481ac5f240c40e7e91ba5ca28258c9626394426067b91d4bcac8ca423a48cbde5634ca6bde1a3a5ca7b1a681b2dfe7d)))
(br 101
(br 114
(k 7 9 0x1c47b9038f89ea10fa748a11364bba63f0908ecadee919017c8809f4a183abc2be3a46c5791f2b7b84b93225d426f0512832b7491d868a2ccc8d476328f8b88f11b478fb01126478fae9126232411548ca7b1d47a865eeb)
(br 84
(k 7 12 0x1d48d2c4f93cc838bb97c0480a1a8a8a12265a81886c05a6202749632d20321202d33dc69c0cfaff236534f997881d35fe34d03206ff2371720223d0d95bdcbe4e54b3cca69d28d11eb13ebd48b82c8d374942932028d11a7d9787bcac3daec95c05fe0fab11fe16e5f011fe8baed1eeb)
(br 124
(k 7 12 0x1d66d08f2362a91b25cbdd61b5361b4419755f1d23a144610ce579132bd2e811264bc8ec0d36b13ec948d9ee4bc7d898a1578a6a3c99a56f775c341772f3dd360993b8c72f12b31bdd5e4ac468a18e8fb2f75c044c87d4b8eba792b1772d47889184b1046c0d564d9642347d5789975c065ef5)
(br 129
(k 6 10 0x970e93ec2497a128ea6c17e5623a8f8b85997bd426c9d3887d409095092b474274f7958f58e9774d449192862aff1394751e27a792568ea765e26ebb13a86cac86c75feeb)
(k 7 10 0x2267d1a67bbfc534977bbd4232713d51e4ac92c75392ecfa4645dcf542eb0f77a87d09d388fad33ddfe4ac7ba5d075784ed338ea56f723a4751f172562ee5a23c939cbfdd644cf52bd1741c839a6ff23a83840cac38c75017fbacef0d)))))
(br 105
(br 68
(k 6 9 0xf53acaf07d435d61030d7f886bfdeb392823e61257843503610e92762f417594953539504494b27ba3f217acac7f9413fdeabb09d8b95e152f7759ea0faa925a9cc35ff01)
(br 83
(k 6 8 0x10124a80be4749ef092461618d9f5f248deef50a98093e2a48114d499f65623440c344767ee58382349f38c34a28b127e327d3a62eeb)
(k 7 11 0x3d9c61a80bfc7b85da02a9899030a93d9773f0713d82fa05770d0165527b13ebb9fc05fe7d0814f95204f30a7ca91026d0bb4f88d5497e7e1cc4f97d137cbd47c8ff3e485c1dcaaf040c363a1532f95840bd47124a0fb1997bdc86bfd3e434e923a7f88ec665e71728e513e54bdc8ebfe02eb)))
(br 77
(k 7 10 0x1631f4bc3a4a1758495d72f0a12c67eff36c0c14280cfe3a3d5038f90108d80a4aeb1431d97be41f51d9f8e98f8165630d162e9405fee50f24c9213a886c04246eba4a6e80a850a0c2f526e7a8b3014688d1d6b11ea74a4229d0186944fa9f)
(br 62
(br 79
(k 6 9 0x5172ba42464bced638bbd452cbe8083692f371e642c05424f50123442a72a69d25114d91a6e8153bfc92a021fe83c0542119436474d27f072be918517ac5d4eeb)
(k 7 11 0x5391eeb13f42632ff0a1758eb12d4fec29c8a7a6bfd030d049612814b8815391325eeb102ff50c0c7585f40a02090cfe0274bfc46bad4e0814bbfceb50b94469625349fac5ea101479744485b47a04a0a4280a34b17f8469627f8bf3f1014690258a3dd6a9))
(br 117
(k 7 9 0x80a1480a3405b95bfe024fcff1ca1b5532f7492b495ea8f152475013a48a4b51d2366e7a8ff86a24464f54f91e27e0e4dd2b434e57f89bc5cf909ae59790d27c97a24475fe4765e13d979bc5b8ba3caaa1)
(k 7 10 0x1f2a13a4869d23a5014784be5b0d21aa94494d21236cf4a92420d46d4f66e9f242a6c341360e5452356c8eadb4d36b9542ff0a9479420daa191846aa5122ce539427f27c95a5a8f141448a09fd431f7c827d62850da991524c9417ca24bef5)))))))))
(br 78
(br 99
(br 92
(k 7 11 0x23ea796c8fb2c9b0a11627d9c8871fd525106b3a4de3e87d27281ba62e1bc58a02852a67e2a5038f9ec0f6e98b8a12763dba4de244b11caae94472a42ae9ecfb070fea78931ec7f8ba12272a10f6512ee1eec69d87ba7ac4fa52d3923b4f22e99911a79628537acc83a9e9f93e4fc8e9623dd3c9f0d6458b8729e44f9e60ddca7184885acc2830b1e7139f93b8b9acde1cb4126692c04fa97)
(br 122
(k 6 9 0x122549ec54a849b1626590e0f73d3e9369711f28f2585848c96960e2809226f8d86b09657c2c84c6d42495094dbe421681a464a8491b4bca7ce501091145a7253e858c945897cdeb3)
(br 132
(k 5 7 0x92be43e943230f7598a17cc0c658749d4e54d832de73d09b7e99674b94fa97)
(k 7 12 0x1c4e928491892d748cb960e7d09120265a6465901289f60e2027d202a17cd143e51e22e975087b2960b325819253a50169acc8ba85220e9405328f202a157936204b11d2a112258a327497c9ea3274cdcae8d39ca067c9021a6b358c943a562508812852ecb1024292f013ec747c92635899a3af91f2af20e40d397ca44918da7c92e7d508405a64060e4b9f596202510a2f925d3713))))
(br 105
(br 83
(br 107
(k 6 9 0x156891564fc8c9f86f1fd3f8b86f29e9fc749d9ca9f0df2f8dacc4e62e818979bd56f9256599234f82050a789fe7e16ba790a789fc78cfe2eeb)
(br 117
(k 6 9 0x27c24a594fc8c4f95213e7391cac868b3808b38e93372c1c1bc7f95837cfc175664ee1a4fdd27f8e89fc641fd3f8ec34e9729113c4a29453c9cd3f17)
(k 7 12 0x40c1c2061a2ae02f92062024ad1b86be41025f9f94f4ecfeb38b8819b4f920655a96b37b84e61b1b83a444be460ab81a467e45e0e21a1f6564b10d48aadf313101548e97292f2760fe918e91d12b396c2a0a434f2c2a0a433b9797566b907d40c4e63681be4b34880be815991a25c6d3e11d9d86d95cfc9592b97acc59c8deef5)))
(br 62
(br 88
(k 6 10 0xff44c1cd3eeb12f22e9fc65039289f1ef5b75acc7f90d40e3a75886bad3ecb1d225a2ce734f86881ba6b6434f940e261ec6d40ca7a424fe06f992b5cb9)
(br 64
(k 7 11 0x1d67aafc21ae59c87b9fb5c3a57e41c2ce7b2f7588d87151cbdea7f91d3d41be729fc344e63a91a373d6bd6c3ad7e0f73928d3d6bc4c1dcb21ed3e474eb72b2c27ed78b92b1ff33bb84bcfc8ebfc39a7cb24e48bc44b324253d179cb5cdf01)
(br 40
(k 7 11 0x9135c48a02495aef907f489174fe0212325405ea4ac83c05d61f26f0de279edaeb30ff13f85bae1a5c875c1c3dbfc27f1b45e72d780b947f9d63acd7869ea1af0d1ff1911b9ebd6b6434f5658819f290bd47b8858bbac869f290b5e4a04f54d5750b3375bdc3d9d648596ff2361be7245d2542b5e029f)
(k 7 12 0x92a444e4de429254e4856bc0407b89c45521d647acc548978f9ec3fceb88a7ce240c40d0d3d886d2dd69f206e51032d95b2e525a58b98facd22750a940c65b95d224541485ea25ceb1b4222ebaeacc598898de9135cdb032a427dd62cdaf21075a7cd738922f99289f0d7728b3246d77c9be0299))))
(br 76
(k 7 11 0xf91f2b32bc0e69f47847a4566eb1f259b5c890ff358759ad7e27d121f2772a49f4789f925475eeeb5982451d7c9dc9f0de23691a3a5d1ae7eb36bc043963e40e26166959cb2f45dd607792acc91b942ce4b036b917196e50e64bdd66bace3ae920225c898188f9c475a3c31a253e23c8590b81b5df22443bb5c8ea3690d24399ae48c947bc0566f5)
(br 55
(br 92
(k 6 8 0x4744750b3acfe750eb9f91d8bc04448f1484909e3171e3413fb5c1d6b11ee0e8f90b2669cba474bae2e13d2e9d27924682e5)
(k 7 11 0x74839a7e031d0f93949f759ae7121a24b3f819ca1ea92964929c428c05f2910d73d64640486a441c64ad7236f57c87309f97a7ef175afc495018390d11d74d242aa3b258b82731d40ba48690da49c41e33b8bc040b1869f27142c95ae4bd1f7aacc2bceb809ae2023a53eeb2bc80b5e8a3e522227393a427cb328c95ea89))
(br 139
(br 92
(k 6 10 0x21cea1ec8d80aa43acfe41d0e4752e4f56150cf64f43dba562e50b125cbe21675974759d4feb30289e2750e625cd629e7f9ace93dc05522821acd73dc0448962e97283f0f12c50a3d97d6645)
(k 7 11 0x1f2bf1f21c5193a48f9622cc9439c0566911120f10ef3986be486afd23130910b23593386c05124749f2430165bfc8692f27dd227c74a1a914483a4858e8731e27f488e94fd241c63a13e7348c9566eb06d9f8717c8f10f18688127e1dd22b174d240ea713f93927f030eef148c9446d3b4f878cecfe0eef12167f0159878c34244f186d24114ee40c4c908778dc0512d7))
(k 7 13 0x9f0ea40cf948c4c808f907397acd22eb13e24471818710f7a5a3e2c8713aa45662447111e597c832acd631d1524f88923df2598a927c16522b37b848acc9f8fbd44793e3e4b13b83a9c42e8f63aa4566d707b5481d4ff4f23a588f73f11d3fcbd66b9))))))
(br 95
(br 117
(br 129
(k 6 12 0x3ec651d4941cc631bc589f418e833b42e329086bc2e4b372428e88f0cea30fa539cc6395bfc44e824f488a27413e91d3a5321f4408da4456159a4448946318de28c631ccfa9f048a6481a8c764b2f)
(br 84
(k 5 8 0xea40c043893e0ca38d14f580a643e4e54ac1655542a7ce6a723288a42428b227d627d)
(br 120
(k 4 6 0x92be46ba7c48941265aeb344c485330b)
(br 75
(k 5 8 0x2cc3a612e5141598892e47d4fa462e52526427e4a7d95bdc4adca2647d1cc4c98d3eff)
(br 66
(k 6 9 0xe72b4fe3aa727e203337f9dc1431d538fa4dc8cc8d2b3fe12e51fe55d3f0e23e9bd462122c4fb2b091cf4b2aaa9c3ebfce69f03793321445253292542656b3)
(k 7 13 0x53cac4ad337f9dc918b5a2691cdd2f3b8c629d09958409dc8098e4af92d69da469783a66f23848b5a4737266ff4bcee1f440a9cb0a2274c2446d5484a3e561ff0931b949792f9d9337bacc84a4a55e461f44ed02a711991c245ca9a38919436233307dada33257b8e9102a71d27d7f85c8e2929f65e9f))))))
(br 129
(br 124
(k 6 8 0x1231325709256d70878e9ae35d2f2ae273d25648a260fab1112918e82dd7c710e30b6bc9442e5e46d25237394884b42d3e50c97c6e3a47daef5)
(br 89
(k 6 9 0x45c990fb251370e99f97caaa2f3b4888bcece70904ccbc979ce9245d2f0998ecfcbe1347d12f4ec9a47a441f6773f92bd4266569289da167f8b840c9485d54fd9b819d3284a4b2b22e92cee7ed7)
(k 7 12 0x848435252da4e762ae269113e2765b48bd4958b6d7090a329f4adfe8e88135c8d1031d3991d44cd75190915608a46a3a7365bfc51b5e9a04b95c251d4ed1335cab9fa2423a7d2e43e97258a3b3b2da161f4b910e531cd9697)))
(br 123
(k 7 11 0x788e66d224435258dbe446de239acc4644f9f258c9656488a48f97e923162b33e64b2b32ce709202558a927d121f52eff07313e7d4b8a908d35a7e462ac4cc6d66f512b25651398959459d9ad122566b1f52e0e68d27d522c45125dcab9)
(br 141
(k 7 11 0x4fbd4d71ea932125c901172f16b8813982e5e29f51a2443901394fe395396b917212e549890a1a9f3944f9cad71ae27deb1739c8c495463c50e4050d16325398a30770ef0d53a4a3e9ce26515258489328c1754e84a4a175258b9cdeaf903fc5de2398738492507d92932917a858c952b0a34cce48e962919cc2652216489a0bc5aeb3)
(k 6 9 0x42c8fa16899f44686b1f53e45c7d72ae435d024f87ac5d137c93b44c3a6130b2762e4f5858f989ce435d66859fa8c4f909599092e4ff09f7f88d0fa2247d9da7d726b09f8f9018bb2d2f33)))))
(br 101
(br 117
(k 7 11 0x3e9432b47474a5c578538fb2b7f917256ff3bc344948ba4a889d4589323fc765e1320cc7b53a132b7fc0c578b91f4a11723ea5e46962599592b41c51656ff1332f80aa49588ecdd33838e921a9ea3e2e1d2991f65ee522e40c5390a81d143a5ff09117819e2b90c642a067d3c83e87d3d87d35c5d2e9f)
(k 7 12 0x388faf7055c7e1207d33a85ff0303e9727abdcaf548af4f8266562848d27e6eff21223a8d7fd3606890b93d5178d8264eea93941fe6b3ca7d5f2308e9727f8d85cb95ee27c7fa3a4fc343eb955f0711f3e88ec247d3d62e47e0640c264753eabcf522e3eae5524749090b8f94b3dd038e9f4819035cc5c748af95a068bc25ca20672a2e7a9f4388fa1f4484fb0735abc8fa2e40ce53eae53e97))
(br 89
(k 7 10 0x1ec8fd2c3e89f228a49754e1dc73109279ec7f508a77887b1fc73162448a0974fef137c6c42e6eaf892c5d3e1f63e474b127c932764996c425252d9ee7f030a7c2cfe9795f1494864b4b4f811349859cc58a144b62e8dbc4deeb)
(k 7 10 0x26a4f11b84a4a5b3dcfc9fbac57839c8e3624c919ac7b9f93f818733c478c5d03485d61ac759cd1a2466b3c483a467312b50636918e6af0909ede21f44d164e6eb37a7c578a5a8c45d4139c6e0e4fc2167e4fcb69190737c6c424b7033d87b27a3b9234f9e4399bdd6e5))))))
(br 70
(br 104
(br 92
(br 75
(br 143
(k 6 9 0x5597c55bfc2d8f73fcd6559644ce9a165fb1d14d3f55627efd535369109a3f54d1fb833fc534fd959ff231fa8ececd69f13e7b93b44c9b2ae7ef3)
(k 7 14 0x78c5c8b9ef5f11d4060e02f8b2ab69a5af18b92145c7ea9b2b7bd3c0166ab2b2f8d64dbde9a8381adee89cad1d7e86b2ac9b79cfc7b9961239592b9dbdc58511212969ef4d9dc5cd69f2122d8f62125b212819ec8188e91e66ab2028ea6e8602ccfd034d99c3f556650b623a90a333f40d36165565faa899a3b1721229aab999ef2b2769992347519a5a7c5853e46438c76864851daacfcd6ff))
(br 131
(k 6 9 0x851a63fa9c1fe6bd2c6bbc4fe14b85b1cf707117d231b39a7c27cb182ed36027f8d9633cd8e47cff1337f9219fc05a632deea9)
(br 145
(k 6 8 0x1361edae850fda7aa4730e6788a726d0a0d6ff54bdc6b87b9ae5b53835d1f3cbc5564bd1f3fd52d30aa97c3dc7d5227e97d548ec7d361229b21642c9b8f9cd3ec7)
(k 7 11 0x809ae81136594287f29f2f47d531b11f54b4c8fb1c09e911fe061571f35de229c8198e9b428ff31cd31fc16e5634e025d1016993d533f27e35c9e5381ee6ba591f78a7cab3f8ff296799f47988fd25fb3f2363fda617435cadee1a6678fd355289))))
(br 107
(br 93
(k 7 12 0x1f29b0f948e7a9692d46d231227fcfc97be413e5a8da7f072e9073e50a41d3d21248d253729c8527e47c7d20e8fc765a8d8ff47e125da69371fe4be368fd342c696a13498fbe44bc9f077ea849f87f4488dc5c3f91f3f8393f3f48fc0df208f9fcf4911498d903a887f23c9b9fc74da99)
(br 129
(k 6 8 0x11b50c7cafcac14d3fc6e6e2648fa8e56891064984f4d89328c9b44827d348da568f96c27ac4f73f15f0fd5363b3f958a12267b0f6a326e3ef9)
(k 7 12 0x3c44d8a13da142252341d1f23d424c9074f9cc41ce641cd620e731e27b509fc4ad1247df244d1f2268fbe44fc1e963c43c69a8913f078d874961465fa17ce95898447d137c84f8381e61ab12fd2c7c8f6859fa8c3684fe272b1131f7e891a14738d89fc4d1748d1f1231b7888527e7ca8d62d3)))
(br 127
(br 75
(k 6 8 0x1ee84cac8187195a028f1561ad76872442d8f6404d616cbb29620289cfde66b4c9f48e8e547606242e53cca1c767e9b)
(br 93
(k 7 10 0x9b2123e9221cc911f5521f67e7b09f1454dcfde626c7d9793334c4d8fb3f136e54269a07db393f5126f097ec8c28a674269a23b51425fa3f486a1c22301999f5521a67313f8e9b4908ba4399d32890a12788ed2d234f9370d3549328725e3966e7d908871547d2449f11e4f9424f998830a92e9132c4f34c9f67f07)
(k 7 11 0x41a561f69aa944841853506a93da467e2848726c26d327e89ba6a44ad8aa1ed2220cfaa991bdc4250a1cb4920d2214e418fa7bcace554850a4c831ca4363a9b08329a20cb6a1489ee7e1331d2a5130323a246732453223e9123e918834fe0ee50ab9987d9194d90c0552d3)))
(br 132
(k 7 11 0x7340dd3171763d8819ee931f1465d8bb3d9291ee41a267b488f71ef034dcfc7b88c9cd8e47d77231039b93f8983f9cd030e6bb27a858b9ee40cab21c9b2441fcab48cdd138fbe43e5238b9ee3dc3e9551f4e92fdc48b8f97bd169e25d1e0f62fa8c9b9f8732ec40cbb7ca8c5da6c4fd034da5e3eb1)
(br 137
(br 72
(k 6 8 0x45c3ea1a42c3fa15424749dcb5d33f1364990b1c4f62ecd391842a85f32f0f634e462ec9b4b93d7cc7c2ba969faa93e94b4cd2d4fdd231c63a365d93c9f9378d9fd4307)
(k 7 12 0x11731e9e40435a1abb9785dc8e3f451466998e21b2f47d768195425e0e1faf925e3e06b4caed0397c749f90118f1d246bb978a2bcc15682bb0f674c763e9b0970b3d2e5a59e367f8384f45c46cfd7c8973ce0ec7a78c734c8ec0c95a02a920e91aee5e09769c8c3f63af98f8419034c9fc2f89e20f1d216833ce9647606a32ec5da5ca59e6404be10196c2c5065af33faa67e7d))
(br 77
(k 6 8 0x3c6173f18e28de2434893e5015d91b112674fcf981cbc3e6064b897a06f9638638a3819764bd24a0cde7f1f)
(k 7 11 0x146399770710d3f93e2ac83a789f1fce6f917647cb69718e8384bc1c39c6d03aa883d461a25cf14cc4bcfdd24cd031dca32ae3e5f10397a3e4ec8ba3e7b9f8bb31e4618e8dd3c730e61cd3e5d14fa49498fbf5f24fc85b1c1fe960ff6f39c6ca6a367eaee0ea104caec3bb4e0e2647cb4c2edf232d2f338b897246799faa111f4bdf2996380cef925d971f0b13d8cb7ccbe0687)))))))
(br 92
(br 99
(k 7 12 0xaec7e467340c74c549f96f8fa5c4fd520d71f4b883508731ad3f1701fdd2831ad3e4b53f45c20c739688dac6838bc1d423a44f9e62769f8b9ad2e6f081575213989154842ce6246ba90a7c3ceba90abc48aa62a091579431d14b4552639a7c7b9294567e90bce0e10248aa4f627c8486b9fbcd2e7d)
(br 84
(k 7 11 0x4443cedb29137759217b8eb446523fe26267117ecac8f8f799c0c2c84b9ac838f92112341405a73f20217c831ad0a1e245602d3748809d2d38988510635943298fb4d12e2450169ba67f172364ac7f3acf61d6591f475ba5a6a7)
(br 79
(k 7 10 0x6b9ee8b91742606730f742484b5d0345ce6eb117398d622606505036592129c3c4d66f759fc1e62a243153ae822044559675d75213e91b42ceb84abc39895c452111118871909f49fc5cd647c41d1f909f43cc5d9697)
(k 7 10 0x53956d33ac6986ba9cff15142731ae1d67b508eb558759ed4e850654887b2c91f14c4fdd22297d569715610a3fcfceb508a104da45d33f3ae12284fa1fc75a454e454eb12f3f142245564bc5c5092e531f435d0a26c673ad224747b3fa9d0303))))
(br 84
(br 122
(k 7 11 0x19641c8480d34e920246d2165820d633f23701203215f848e92b13c48dc044057e3ec86d69925e4792f2461a50897c348f1f5320eb9fc8c19c5f23dee19c8f53e5f1ba69034fdd2a709781a367b89f0f6912768d9d2839f91b808f90fa3a47d41a3d8e46d2d2367b9d6b1545211ef0165885236990a4cb4e6438894b5fe658a11f54e80d357717)
(br 62
(br 117
(k 6 10 0x2a290a3280d348ca03111ca9fba4404baa694174889b4ccb1cabb88964748a75d94d4f450a2290c34e965d2c23cb28c847cadd2b1)
(k 7 11 0x20c74a02d309fbce02bb0e59790648425def2b2993d43501a2b2c18f417e8fd9ea1a18e9fbf6321fb410c74fde72d7488ba7e593ce0313081c7cf65155b40c90cbc8893f4454d90cac23cbb88b961a3dc9faee3240ccb748cb222bb222659115d9644dd335da569fbce02ff))
(br 117
(k 6 10 0x1012028929aa11ca81a569fba421abb449135088f1d25f1d25565c5c5f996809d29904acb272c3442c068a0b2e52ed0e0bb9ea8478a2227e430d13f1fe77a2c04e92a83fa325361a5928469ba522a7)
(k 7 11 0x45ca72022ed4e3a5014362e891233e58ea120217701434e95388b9fc29dfabf50a44809d2565454485d53489ba54223d32af1d2404a1a28a14887ea7aa11cae90d32eedaa28a148c048c94211f111234d809034fdd31730891123013a53232c4490d0fea148aed4eff))))
(br 80
(br 99
(br 132
(k 6 10 0x9b15e499194d8fd04da49d27f0fdb78e58fc64e6525195dc8c798730d639cec9da571913795c0dd31511b9ba260992aefd39cdd1b2ecfe1771f26e8fc6e06f9)
(br 122
(k 4 6 0xbb1071723642c96c7d13a091b2ee2ef9)
(br 137
(k 6 9 0x8ca0cde911fb2311d748af25b2f15f3f3788723a79abd323ec544c8f320d5e25a6f45d221768109b1cc8357d74fb072aa4be7a3785dd1467475322462e1fa4b0fef315e83244faf9)
(k 7 10 0x1cc1be2f49146394e65dcdc3f883a2e4b2374f4ecde8311b9ba3e52d1b32df28707ebe4fa23e6741cf91b5329b2464bc47dd2911d2396327d8a82d8e6419f60e0e68aa6485a0e41cf95193737256918e93fa32830a5d060e41d2f8ab2e3a5241f5fb15099a48e21f461419151cc6165c1c5ae0e26ccb919158d9070993f6ab3785be68aaf))))
(br 93
(br 79
(k 7 13 0x26e734ec4051f99907a0a6c9b88acde82276a2ccd418f89b9ce0eaf07f7ca463e62f0909f87391cec9fd8e2ef514e099a2e84d366e6726e26684cde9a6b449330e75b2828ba133b07d90d2e2a27f4107d358e7330e7178381d9cc80a2e5261226c734c9ae46ff08ca1b4b7f91926653c3521838a686f1cc6b8c9eb5f8b865c5c80cbe46eb)
(br 114
(k 6 11 0x11548c8f9cc1333f4263e9b0da4d87e9ecfaff1153e63e1b5fe2660eaf22e534f61f5095848522e84d362a45c426931f7c9178389991b5c9084ca1337918ff08b178693732c858c8a6bfc90c1e02eb)
(br 124
(k 7 10 0x4d95f1d09122c4c404de4cbac659322b33326626227417a87305da4a267784c7c4fe2657c1c44d325392344c338fe3bc7e12d721258d134890d25f3d7594525f632473f2870920e4ad6323ef5a6cb5af17)
(k 7 9 0x11b2033f0fe37bac2aa123acde7306f759617f9f4578999f5fe14f0708aa6c5dd644cf514d8bbacef0d13f7f9226b86f35c9b1ae77448ff0aad726c6b9de2a4ec8bc4c41bfc9b0555382a9234d8bb5cda2273f4dc8ca7b170cb36bfc4f62665cbdd703))))
(br 101
(k 6 8 0x19dff033dc3388ba3dca4fbac7f8f94ac97c0c97a5681b949f759fc11d36cadf222b1f4adca154990ce7d3c4729f2484f9949853eaf)
(k 7 11 0x21c358f63950eeb0f64bdd6730737c839c25ca7b812e3a729ce061cce508bc6ce7036b83984b35d32f910939c0c7ba5e2ac849ce6ee5759fc3e4849aee524c869ca45d097c9ce361fee53e5ee0fe558e539c5422e84c6ce655be606212f913380b944cdcaab21a505097c8714ddca7375a44338e62071d3e881c249fc5dae35c731af3f07d1ce127f87b6bc546bbe440e6e53656979032073f8ebadcaa3))))
(br 116
(k 6 11 0xa317e97048b4caf99a5a9f8af3bc34369d60e6bf4bc0c4892e22eeb539033ac26eeb84a5d7ee50734b996c7)
(k 7 13 0xbb12e2fc47b2cd775c0c1bd5e848fac712f13638d363a4887121ceb35c5da7e8d97e918b840e925f8e235caf3b98f1d292914c81e5d6e535c3ad461c43adca8725e9fb5d0b1d10e534839d7112ca454e34c6ba8c6babc2bdd6bb1a6579767707389b1cfb0d12e29d0a3dc33bacaf65853a15032bc3e6128baecee212f90e69732d8ef5))))))
(br 114
(br 92
(br 62
(br 75
(br 46
(k 6 9 0x1453ac9eac33f10280a421d7231971f4fa3a476174f27e4eccb3ad3e85a3b1720e4de2e2773f8f8abc5c83c7e7a10b4fe0f1747e5a1073ce329120e9f9863b41)
(k 7 12 0x7b3ad0b5b485cb4576529680f71fb89a3439e875a7d0bb09c44750ba788e934a1a173f8bce495a164f52d2e31d22e8fd049a42d1f23e85d3e5223a5b1ec8ec2e7ee913e4ee328f847ee34f8e89cd3e16fd2323465225b410de63c5e7223e9f9ec8f8cb9ba7d0b09fdb63f417491f23e4a6174f345fa51))
(br 79
(k 7 13 0x712787b3add291146759bc75afc748af28e0e3da0c1cc9085fa0d2ccb8394b40d6675839c1c7b3acde13d465d6915f87b10134461ac8579868307419743788a9ccaf418399466f18e579468383837a8c41b1cf60f651a12bf0a3a7a321c67a6f75a042ceba9e9191a32938832ceb8aa4685abc41a8c42cde7f9c88fc1c80c552322e91badd21cc424e6a12444ed4b8cb45fa51)
(br 81
(k 7 13 0x25e85944a089120521504d18e9410d14fe831d9d8454fca09a31d8d89fd3c24d8e4756d9fd04a0b4617071a234c754891b20f0b43acc4ad264653d228811a69306f8c9615067a4597896c1e16eb2be09f3f2d93f4188513c83cbca1bfd1f69842a733f51475cbcde3ac8fcfd7e7b)
(k 7 11 0x7fa3e7b0eb3dafc830730b64dc5b2ed05d620e97b4d66a71417592b27f0b41abc819ee7589fc1ceb6994b1449f98f0b2171511da593f85c1c8584f9792f4fd2ba0bad5e9309e758714e56609e5fa44f62bd021d2912824253950459caccb2b92d3f6167f25ea08fd85abca2a1))))
(br 66
(br 142
(k 6 10 0x2fc4dc7cb309f9ed464d85353f84d0d2e53a048ba120f71729c53c650940a8445c7b41cb329a4ad439f92e83a06db211460f7398b90335e1235d072cd4eb1)
(k 7 12 0x1074cc99d8c84d3428ca73d9d72f0f6539175191f425174b81bdaea748c6bc5dd6b11464b8425224cc4fd337f9af17808ff689ec5194e147333446ba9cf645dd629cd159cbe7a5d23235cb39e8a711f3dc25022cd1f23f0912f40c65a242562fd))
(k 7 11 0x8b8a968a4c379069f0d72cc27dae59c6d1fa0a444f848cbc74ac4b6a2a48a7c95a3e1069f26c32a460f4137883d8427c7bb09621d707a0ba62f2d09f18e9b2f89f26c1bd4717838830dea326d6218542107a08d448d078ca931f284b3159998d384ba52227c63a6c3d89b1a89f26e3e59a45a31d)))
(br 80
(br 62
(br 76
(k 7 11 0x283152cc7fa5c4ba0c48ce68a87ca0e3a2563e63e830733fcde12c70fe4b84bc5c3fa464b89e9fdf31f8491d4bd2b47d0748c83a3e97c555e1fc3fcbc31a7dd6cb1fe8e94e23f092831d1395b67aff8a9391ff5132c978ff4f946464bcd725eff1d24199653c7480a3a4750129dfe9f8391f2bc41a02ff4b9175b4a894174c74484fe3799680cbc8086383a7dd6bb)
(br 40
(k 7 11 0x41d234ad0b2ec8fa2a0d69f9183f4e935a7caec2e0f3b1552073d4650a22e5063f3f48dd20f98da473709f8c883a2c7dfb0912e5053720da24bc9f5041cd3f3713342c04a0a0c2429f429d2a75dbfc28e723a4de3a61225f1948429d3f39428af0de9713d978634fa159622e9f22e6f13ee925e465394853e855dbac4ae06282fd8d826cf5d610b371fa4fd374f50a83688379ec7ed041ee7a51a1576d7)
(br 64
(k 7 13 0xc641abc14f1d37a8c2edae7f93d18e5dba63a73115419964647ea7274c748ac258e10641d1f4fd371d10653b5c27e6e5050653bfd766d14624665c7cd711f41bfd767b0c740e126bbe425eaf6587fd04358ce4bcde91a7d76eb0add3c748c63a23e9fa6f191d303848bf2edd61069bb4415c679baedfe97)
(k 7 12 0x759af011361d6715f88fc24af25e8bbad973d0b31eda29090b1fe7bb08af3fc80bae724b43a6034510d3a63a21a7b7f90d75ce6e210b4ba0339091a7d0b29ea1a5620d0b9f8c71fe85cfe6f1d4b899bfc8ea173f3dba6b218e8cce48392d2966393742e7f1d4b865c75d6e91374652e206858738dcdd6646d1983bf68275))))
(br 54
(br 132
(k 7 11 0x4ba069b1174dcfe1fe9ba3f4d819cc3f91d2c5feaf12e146060ff1b08bd36764de37033993348d2b0b112e8139cddd6bf0e640c3e499d3606732be3e23225e7aeb8bb2c3981d31747ede47ca6c5ec6733f839a0632c71669f88a9667ccf426d0b13f1b9bd360648ca4cad377595ed7)
(br 142
(k 7 10 0x9b14d8fa0eaf1074dd96eb16246463a0c5793775b2cdf331764dc4b90acb7592240c9b906bb6bc5c0e6817582068bcf672816ba9c2969993647cff1970757d041ce9a7ed450225c9b106d70d741abd62d1137525764341fce74908f39b2dd63fcab40d3626e53aedae0bb3fd241ccbb3fcdca192f75b2d5e99)
(k 7 12 0x991fad111f9f8d12662b6d22e53915485a24848aabc9b91548da2539398b915b6aecaaff2362eccb99847b2e2e214b12054e25ecb1618baecaaeb2168d95e29c48e7ad145d762068ab444bd4e68a2ebbb6b5c6b868d247ed04ea20699bfc9994eeb35ca291)))
(br 58
(br 134
(k 5 9 0xf64bc5cd107b25e2e68a1c4c9a29b12eaf1764c87b25d2168bfc9ca0e13ecb4c84fb2e2eeb)
(k 7 11 0x5b60274bac75c5c65a920733ae73177494932da21a34d1d24fe1268a5c68acc4251765baeda097282eb1d7179cc647588fb1cd73ae120e6c73ac7598e978bba410e564e6c72ec4383dcfd229774b449b1d0a2c6441e831d35cde23e25cb38ed253223f4916683d04838b341daf1923e8385992f2b12f3741e8241c818e6b329626caf9fa5e931d688971af1b12e35d672b4645267e0fe971ee9b1f48e12fd))
(br 142
(k 6 12 0x1222568cb2d37759bc256d758a322fca1a36d723ecb9ec243e4eb32e120f665a1cd7196eb9c89741ea235ceb8c8eb86c5c8b87b7f922438f96b89fcf4b11399ea328175a9c1ff3948465bae1a99)
(k 7 12 0x1172468ab448d820aee2e1630368b5c8d8912336d9996d16d9793ecb8bbac4091747cff3991f6585da36733acd70f639a053e16675b5d621af1f2c3177cc2468a4629cd13d8993452e24295a66a72649cc5dd70d1a234646465ae2164fcf6d748c32cf67c841a7e7b3e5af1f12328c6612fd)))))
(br 88
(br 104
(k 6 9 0x48e8aff1364bc2425cd72be8b0d0e6578419ccaf4f9363f4872bc8fa6d2f1d2da8484fc250d6ba1440e3a31caf1af094984ad0339a7eff2bd2e1ae831ae7faec4fd098f88ea873f7f91d81a5d366d)
(k 7 10 0x244eb1fe7593f3adaf17063c749132a643ac839d622e9fbace31d42a9c25d7e22f0d7592d6b848b4cc72664caec858eb4ca2e978e8eb34c8328a973f61226ca70d78fa2f6d1264b86f4d93253c742fc9b4bc2445c9740ceb5f88ba06d353a44dae9))
(br 84
(k 7 10 0xd120e7c83e50ba5c1c2fc7da623ed11458fb2d2e7d0ba748a78681461ad312920e1a75688409ed110975fba469c042f93d47cf64194116ca59ac7b4bb44faff13d809d229e1a45c5066629e2e7f82330b47ba65ed32328893d434b242afcfaeb)
(br 142
(br 54
(k 7 11 0x1a64bbfcb2ca43b8973e93658c5d92e39db44fd2f5b2f93f3fd075390765d041038f98f1546ede1ff1546c8fc0ec635cb321c2ec734795e4bd0c9789783a4e9634d0325c47abc5db5c8a97681a6e7f490d33993f5d89ea1b3f8187122e8fa0e5f32d2f51)
(k 6 9 0x2ec5263e7491f3a4bf1506998e833997707103488e6b307a4895e972b69b99618e732a2bb1373997707283152f8c734d6616c5f20e6f31c2daa25066f1f1fe8f835bfe7ef31e681b2d2e7d))
(k 7 10 0xfd1b49b1237ba3e8388fc55073f90727b15979f48691f48c65977073ed1411e8ba3e913685dc1d1525cfa0d32ad226d2065d9a67d978bb25c5d9368509b97d76419a611f9da966b4b9f53eff073106bb838d35988d9673d0de48d070d13d8da3e83bf50a34cbb0e65dc1c819a6b33e86987d5dcbc81c2cdad7))))))
(br 66
(br 126
(br 104
(br 107
(k 7 11 0x1a72f1ec1a71f1033f3d91b34e5ea3232849354dd2f4fcce0cf490da27d663dc65092e9352133d7c8550aa671667ca7f094088fa7e25f458dd2427e369fc644dd358d8f995a7f0928a847c8d3978f90f237d2481d453f292d38f8539a6b3069cbd673d8d8b38890712242da6b31a6f95664a99)
(k 7 11 0x2849b02e9f32f508672a63e911622649fac68a1627cc7c48976265a72f9e9f41eca24acfe1967b8c8bb28c970fa9f58891c648ca3e083a29f656b17bc240da40cbb3d9742a895a7f1984a045153f7b93f3de922569fc6612515095144491a2a1f6229f4c91f2470944443834cf74193f3f3ec6562ff13f41c4acf71f5192b3cd662cca325c25eaa8f966913cd0220c27e5f41a4c2f9e641a5d62b9))
(br 92
(k 6 9 0xa726635d4e8114253aa43c63a589464bd4e1627d06797a9d2211b53a84f111b5391f4fe12816bacc1264bac64ac7)
(k 7 11 0x84acc424ff8c89fb4d6644d8e465133fe066d226f908da7eb12062c67ebf3e9fea90bf8989f3e4c23dcb1226a90c7899aef93e863a069ad4489be47c9fe6bcf419d8e5f8872fe3a7f91f1671b475af494c89fa067c90f1313e1ed154fe06ff1027cb5d4e26b234fc58cd795a92b313d27abb176ab8f91f6bbe612a1)))
(br 88
(br 62
(k 6 11 0x5f27c41aa42853ebb3dc27cc74663617e9f7b87ba7c4fcfe4213e7bafd527b21a2fe4254bac9292140ceb3dc47607255facc27dd61069f81833c0c928a1a7c6d8ef9)
(k 7 12 0x11f92a2e4946bc5ea3030d727e0675cfc4f98e265661666bd262f1b0bb8ba8a47e061d6bf6bc2429dd61bca89ee292b33ae3611e509666f9fc5c40d3f3d96675a9d0227f17166a7908eb22e8fa7e979970308f20ca18b8a197c6df31d1d63ae7e3aca37b8bf20ca88ee519be361033ad7e6bcfc6597e6b8bfa48772ce431b196f74c8eb1234fceb5f9af1b1d659bdd4f0d))
(br 92
(k 5 6 0x14f2f2168193f25d8e0df1729d665d11729e0625d8e12f170f740a9d671d)
(k 7 13 0xf70bba88bf78d353d1665fa645f84fcbda625ed34787ba372f59a9c7889f3e45f8f169cbd4f0d12f69921405327d10d45e367ba064ba4622f1b3dd6614e7b2168e9224f9f43db5e7e0fa29e3b2125f03435d64244191b36c5c8b890c5c3fcce8d8999f9b6071d212485234fc84d349fa471b3ae2e9f2468f884cf62ef95d8f90bb4892e4bd664752126f1b7cc5d8ea1))))
(br 88
(k 6 11 0x1033dceb1f2af0e67b8b37591b09dd764ab33ae06132f91333f1cd031253dbdc40d3f4893eeb54afc2363dd1b9faa5034196107b419c5257c92559b1c2853e0838ba3f4d0837488f27e4b3f3d9d6bb)
(br 84
(k 7 13 0xf324b1f27292b1c27f1b25f139c8a1948419c6425152d074a7e9f63a0e2e40521929d425739485a627d9619d4e12241b4e96085a8e7e7ba068da0c90b4e3e7987c91b3db4c3d9037ca0c69a5d8e8110b3e63e8091f3ce4299)
(k 7 13 0x3bc3406b38a0241cfceb4ba7cb313f5195e48d137587318484a2ea38dbe45186d45d09488760da4fa5ceb13f8ba12f9388759f2671d491899061d67ca454f0311f4fd1d3ac9fa3e7b1326d8184cc5c8b8ff4b8ff919d63b40417484a662ea74faec2ee6e89a024749f418899771747c8fa2685c248f9414762685cfd2e4fd1f4bd6652c8fa6c4de1296c2c9cc6df2c7))))))))))
(br 124
(br 90
(br 122
(br 95
(br 76
(k 6 7 0x47a04242ad3f89f19cee2353115b2130506690ee19d0222b1d40465a36ad3f893a074b10232c6d065f)
(br 139
(k 6 9 0x12d22a235528990b0e53e8d2cb4bcfc469422632585c9c25d97030be54a0625a7f28e4e27454dac2a53e50ca458a3ce71b)
(br 148
(k 6 10 0x12e2b51a11aad549443e83ea7d1a610e539875a069f3eac427c40c81c6d063ad1b4f9ca7db0841a8c39a069f1d685996972ca044f88d8d3a59763a569371d68da9cfaa1)
(k 7 10 0x812344e63692b9448dd608f929ce369f08d3992746cf6ad0e5a592f44da615a7292f4963b4b9392f4951d32e061014764e8f12e817598c8ea0685898d5453eaa3aed7378d885c0c418e71b8f88d2049288141a3e4e1a69f217251264690b9f856c951f27072d2ce71f0ad499252b51e19cd326e979cd3f1b2888ec0c1fe97a5c7c3951da588f75c9cc74d))))
(br 88
(k 6 10 0x598e84d1965a8f0af25b5f4788198d0618d178e91d24f2d799f4549329682ca35360ba8350aec978933bcce25a4d9f4a5a34995787d12d8bc75d620c265ff1d81845e629689b2ca3576cb)
(br 81
(k 7 10 0x26c96a1a46a244c8baa10419742ea654245cf33e8799f502c10833bcb2264ee26489a743cc41d34ba7d2368248450906468fae50fa4e4e54e96b2d6ff13f75c5e3a771214c8992347d30a7e6ec51292667e2855e226a129e5e12985a85fed3)
(br 137
(br 105
(k 6 9 0x4953910d9caac990faa715ea1202af90b1ecbba3a3c90a5223c50ca4999cbfc1565995894a863b2f)
(k 7 12 0x569e69cd044ca372104298c229b55a9c8ad4c85764e732bcbaa123a20e36157279c91b49de68108ecfd4575892cfe06454409333927f037f857ab44555f0197b2c3ccab266423cd424248089990cfe464e41124b0bb2736ab479a3682bb2727990145c52c9b93bccfa4e490c0449ce64b9213fbcd3a8694b1d68dcde3ac1))
(br 144
(br 46
(k 7 11 0x9d09f3e9844dd1f3fd273988da0d5ea10adb08cb2c84994e41b4cbb50ca423aa1958a3a3a638d8832b5961771f3fd03a08a123ce520cbb0479ccc6ada5857bbcff91a644ad5e8d9768f94b11a5094e47aee4ef32b640c7348d2d8d87340c48e9e976592d083508ad34c8d7717)
(k 7 11 0x2ec5daac3053693c0c4e95a2069b15b4b3e9391373752e3a0fa56b2e524749d13ac123a850d2ad55bfc5d89b93bcc628c540d56658ad1cd77171415d8bb2bdde47c60c9de61771f3be1226497a46ef24693bce0249d1b0e64bb2c2b68296aee2e6b))
(k 7 11 0x91c6ceb17c45517759178dcdc339d6ef0993f9017588f15a9957b2c8590d95a3a72826cfb2d1331d80b04508ce18e1a4ac4951e50b9616d323a4b60240d1b5381be2e8abac318eb4cc8c274ad1d6992f9df4b2367590346c31a52eb498af15eeb35cdd8a395030e547a94ad2bc405037295a9965840d0b929968f13e81a9c13f1b53a85a65d))))))
(br 142
(br 104
(br 137
(k 5 7 0xf31568b9e64507d468ff2acf3a5857aacf345de363133569828d8f32ae7337)
(br 88
(k 6 10 0x12e4d9b423662a18af9696da5974a59a622ea59b42962e79a04a59f6c620c65a36812364d9f66f390ba36929578f34d94b250da1b53608dc1eb697a055e15e4be373711b57d2c83a2e97b4cfb4d)
(k 7 12 0x4dcab3cca6a525587f34c1acfe2da6e69c5cab5286b24c4791b4998cab579253bd0126e40d56794dcbc4adde8fa4e9b879a4a83d7d1fa589594b83a0ca59278dcdcef3e87d1378da4e2ce832249c9f6c7171394491aab256329122373720f4b3ebcd4a0a14091b3eca48faad5e1f48d11a3eca493a6e8fbcd36a3)))
(br 98
(br 155
(k 7 11 0xeb44e7218e3646c4be2eeb3293322eeb279337fcc47fa5246e2e2bd561469b4cc8452d322653349dfe296930c64bd023fd2f4c9cdd618c994d8a6a04409755ea10971fe9b318631364c9dc82554ff2c820cbb6d509130e657cac4dc5692c1)
(k 7 11 0x3dc899ff0346c50982eb07960942142eb142af4089b097aed02eb4c90324e2be3e7711375a05562bc275d7032264d87957c7c4953a4c69af73183ebdc9ca4b0779863182ab20e9919641d3424265cbd3247c31cae9b6d29a4c8991ef4d4091360c3418d5a27e774c89f1dc184ba5f83e985ee63a6cc5ff4b075a65025093346e623053120e92bdcb63bd4944c79a8492a92c14e9434c4ab0f74da664323))
(br 86
(k 7 11 0x759ef5322e559322bcc62064b9a499aac85010eb3dd32f10851ed36578359b53215f532ea843492f44d421372f7889b9084dcbc7f9372131aec508554d321284fa49cf72aa1cd97037f84b91e6311e4fa65d6bf)
(br 80
(br 76
(k 7 10 0x524899139bdb436c34319133fcdb5511b22b2f77881899131372191889bae96bb0c2328732e88923c931fcda1ccaf40b2c4fafc4789f4bc89a42a5a021e4b1aabfce62267f52844cc239cc475d5483c055ed3)
(br 121
(k 5 6 0x226a51de89a029b12e26d76579eecb2da4fcaf8092b18eaac1)
(br 139
(k 6 9 0x4c50112769c342e98269894cbcc19b85d26ecb34e6234e1aeb0eb175019b8852c5a67d2627888510b316988525cd33066ea5)
(br 148
(k 5 8 0xb69b9754d0bac12bea39073fe86a59031769b3112f758cb4de862c69a60d549c9822c69b0d)
(k 7 11 0x14b86c9c26e2b1f0af69c1c28cbf408baff24e77a3e7f8f73bd6b8d82e97eff5250d9c931434778f7659a6850eb46e6e1849ba147d80b04a49234de025d97893c6c3acaf47cbc44d273de363dc80aec4dcfad397a145fa622fe1b3925e4e92f44e6ec1af92f05d7fcc477a3e818bf7fd5447d27588eb5fc369a63)))))
(br 128
(k 6 12 0xf726f2f4d94a850b23e97426e5e3eb0440cbb0819f536c197860a6c9d7b97f5f0fa46e6f170af408cb26d0a10a9b295821648192aac65982f317e11ed32fc2fdd6811a65f9dcca99)
(br 134
(k 7 12 0xfa27c75a5d7e699a49914d44996146899ee591f5a61f493a367329a4cbad7e8113a16c9d7589d4d8535d6bf05b4991a4eb4cb20b64e9a694a2f2513a69ce4a584169d34fab122e3189b09ba6ac4821ee8b8f75596c3acffa5d34538a723da69d2cb044e962408bf26d323acf72fcb22fd12f1)
(k 7 12 0x7f95f2122e559331310a4c8aa8c69b2be9af71ee1334b8189975afc18c31a6e42bb117698b1196698c232c97b4d63179c8d308ba06bf34c4d98cd2410ba18dee699848ba06b1a69f42fe6e4e8bf7895f45c7b917699847b95e26e0622f1b3dc4fc0d7e0c74d45da6b11374d93a3dc7ba5f03a6a52162d38bb04fb25)))))))
(br 134
(br 117
(k 7 15 0x2ecad494246992ae9e246999f91bafc4ca3a16afa8c57e5623d76b12722be8f25c9d31a5228d32bf27257e36495312ae162b439c0646ef18265880c9d2b51891a6485ca562203232032728a26529a1a732b5fbfca39424f893b4c93cb6021e489214994a656f71a6569769c84fb4cf1518d37b88f11e6597c9c9f563170a1958815d9171772758832d1f4b27c47ab5ee4951b15b270cb49696aacad7f4d)
(br 87
(k 7 11 0x2c4811ee1f5625b0933c91469a7483a4a3fe7256846bde564bd2d1a656c9e1729182344344c54091ac195889115979e4818081a6168922622546819caac9915a4fa56304f134c4acd220d023eb454610684a04699b44193e699f562554ad27c5898268cac93bc5ef4d)
(br 127
(k 7 12 0x266169f07b97ea732e8697cac5f94b7b8cb508f768ab42fc28cfac19686090a7d69c04838264b67997851c1c4ccbc519324539aec588c151851d2d275f87d0d255c2c9d69ce47790669868ab5550813450632cfb2b7b841b4c41865906f795d2d7f4d)
(k 7 11 0x4ac9d13993a2e69c2c52c92c6d3e568ad2d85696d1a13ed31ee3dd0747cbe93d2e9a0ef1f3bd4709d8da7c68ab4496be32e3e274659162f2b1464c88a24f4ba6aece7090a5a5a91aee0e2ec5dbbc9ca02535772f8d94b3c5ee097589465dc1c519631f04fa5bde124e4ef28c2b501afc6cbb28ef78991b53451962345e3391132892f44c4bd4ef768ab49195f4bd2368c0453431cbe962c52f91aee4e9b))))
(br 150
(br 104
(k 7 11 0x7d8a8b128e172709f25d398b892c5c42e7245e4a83a0d010fa8f925589eef393a941f4a5938a34be2a515274a60e15a949572785abc2ae4a1748d568579cc46a5c79a4b27136bb588bb30420cf3a592b3ce4e5d9744554b778f3609f54612b2f95e3cd369706b568f34d92595c9def09)
(br 128
(k 5 7 0xaf3acf72623de4e4bdd67f98c1648957893cbcf74d897c2d4aab2427ba4ef3)
(k 7 11 0x196597f84d41851bfc9b5dd345fce4588b2184b1418bf4f88bafc85a2eb19c9f442dd652a62424af90860c244092731a562fd3f4d0f775c5cf33ec9484a723cc451f497a95820ba60a9429582a2abc858c12724f976b18bbac3cc39aecba60c26920e7170eb14a7f8bce428ca25887d2ed3662a125e0695dc264212eff26c4daec3c8a97b8ff5d9466222eeb1f42ec245f8a242cff45d272ecc542ad)))
(br 146
(br 86
(k 7 11 0xf34992e2e9044e9317b8e6505314b94417e632acd24c852e9a692664268c2481879979ee3dd03346260f2d19386d262794c849d772112f8191f5d8ab11f31aee4e484f772cc497897b151f899eed134a6c136792892724e27cc4d20fa690d29726299659a2af11797855b16265f92f39489a165fc9c2ca6e91c5e620f2998091744c4cafde2eb)
(br 78
(k 6 10 0x4ac75c04113afa9a512c4fa40512d302067328ce5af9f6124054d75afc79921306121e2f34d834bc43cc93c2d13a09e2510f389a055e22e8129ac111740b95d6c5)
(br 62
(k 7 12 0x84a7c49e564f9362c458a6cb62069b9b98c4b889afcf7418589d6bf4fca46988334e26112409bdd71724e7ba264084867f13296af226a5bdd96f3202899132c4c113e72cc65234c69c4c27ce598982eb8b889b2de75d0ef18e12938b109b318635890309aa90b22eeb958297072430b62abc0e71b42d7f0917eeb4f87ba4258a4eaf425e74d)
(k 6 9 0x79abceb09f2ed3657cc4a5146448f72c4589ef31425362120ba9323d8a8112b3ce423cd097ba255e176850e52ea05d74d))))
(br 114
(br 128
(k 4 5 0x12314a4e5d71b1397fc5c2b47d7f8ad1f55f21)
(br 86
(k 6 10 0xeb1fe84a8407317e972ee3e0f2991766983d56125343997e5dd55ff211ee0e6515086311e469364f3c92f14b7f937215d87ba5f0341c75c5d961a4418f6ff3ad7f31)
(k 7 10 0xafa6eaec5c8d1378b974288759975d8bce4939fe29aff908197212fcdb4d8488dabb3945c4bcbf0f641ac4db4d98a84839ee909079892719690c1d5e050d352312f3798c5dd647cb0ca48b8a10d29bc5e9b3113220e9b217f84e9e4a126612c5)))
(br 138
(br 86
(k 7 11 0x97cfd1b1a2790851e49920921344d21e479cfd1b252d13ec4c9b97e26f210d23ec4e7e24355243614049bb44f2ff17e404f205d509e280cbc4cafe36eb0f23489913263658899f4979e413729899a5a2af09bc4cbf2e9a309)
(k 7 11 0xf322668a9475902848ba4bda2484bf17626e677595e5d62d3426c9bc4cbf268609354a3ac9b145a6982af1613055e2edfe75a26694258a8d139304f3528eb11f5fbfe9a25c9b0c640a0c89946f327e8488f9619b9755e9f6283bd3784a4ea313f2f2529cc4da225f5f12132dff173ce027d))
(k 7 11 0x4fc6c569e68fa6f2726e1eead98c0c9b9217791b1572f988834de4eaf049e62ad85bac9b937908536429f4ac3464e5553190ab616ff0bb1331b469394e92113657a8481a4e8dcc449e5e57d378db455a0da27c9cf729615a60d2dee3064eaf79c4c1df1b3cca23cc79975a220c4d827a6da2f36089f182f34e92715e39a8455c843c879c4cf734b455b09))))))))
(br 98
(br 120
(br 104
(k 7 12 0x176fd2343cd1aab1e6a103caad2e5093d46ab45090a48d1f46d2f568f3468f30f246ab64e284851314bcf2ad1e68d89a6c7991a56a9420cbb24f6d4c4ba089a06730d0aafd2b220e625d5094a1254c4a27956abc4da0615f89c0c81d2cfe2944351a6711a79518a323e45d13559368d1174791aad22a8ba26a15d8892970708955c4d5ed7)
(br 139
(k 6 9 0x9d2b456899aae730d11a4355abb05dc4c28cf779a7444d273cab64aa5125435762270d0b2428f252c955aeb1424e89d819461470d14a23c909bd3b257593f49451c3576d7)
(br 146
(k 7 12 0x19ca30899ee6936a6c534f32eabc2ad76eb04dc9cf224c579d69706f579d68912e10e55c9cd7379e6da3acaf0afa9a4e7111e25c9b174de7998ab449de63cc4f9e731578ad06737bce2640dd60f32dd2c43bacab0559e64f1de4e579d657e066f6ba7440893aad122050e3cc4eb5cada1856c4dd6a5)
(k 7 11 0x6d13191a4e2ae26fd07ecc45d3cab41af11438899ee9b28de68d089c9dfa262fd41d111fb1334a7447e222b62a2530b41c31c4dfaa5131a6851b5c43957137e86b85dcf5d65d509133ac8ab5d1a5741e7592f9de89bf54a2ecab15a799074366225f0315a5d93c6389a6c47d117e8f38aa26a520644d76d72263bcd78a8d786bacdf33))))
(br 95
(br 76
(br 107
(k 5 8 0x40c0fe3cc94ee558c6eb11747d2755871959037593ea3)
(k 7 12 0x49c47e825b16628d3f1b0a325d3f0b0aaa8e2a4de0627d2e2ce4f2b0f731c4c1670b4ba368713a27dee13e7d4b883085cde063f509a592b42cfa9f51bfc0cf034e855c0d1b3f82fa0cb32aaa0a7d4621c7d2b449d024fc2d2ef50fe26e7f31832a7481a4e7959925424a6ce47fa2b1d08a9f673412426091a40c59a263b5533881a6e7f25c5064e4dd2b217274bacd5aeb))
(br 132
(br 70
(k 6 10 0x30d24859d6558a156cdc85a3a1ce5656bbc1d65f1cc874b8e52529f519c44e8e52c238ca51751c6c44d468b8a5a5d0e28d5711039a85ae1aea12aceec1)
(k 7 11 0x7d95a1675a5c2adfa2e89f45cfaa3111504d245c714983ad2b319c4794bab421cd22ace218cf20b26bb06820e64f4fa591113f5253e92b46ce69f11b7ea224c64a3fd2b0fa39c6ceb38b9427d3da19fa40c4f27e4ad728a7412f290e257d824ad297e944e618ceb1ec9b89d474e3430859464efd6b8ad395270efa1bac72c6d0ea1))
(k 7 12 0x27c3d527858ff16d0ba58a6ab5d69710e4c489c44a29d085c9dea6b9391af0b08d72c55d642cd71ee42c3bd5b4b4b885a3e514a546ff3ac4ac634e81ecb29756c4cfb411d624c3e8872247975a5d5a44c3c890ab4e52890ba0bac1450b2ae4e2add614606d74ec944e92e5191b25d0e49cf740dfe2742369d285ca2855a7f14246a8c977a8a0a4ea340daf17)))
(br 145
(br 70
(br 123
(k 5 6 0x68c4c4ade7091fe41e8a57662e50fa3ce2e83868cc4a5c4e233d2224ad498484da7d331d)
(br 67
(k 7 12 0x23a97121444faaf21241d11a9a2e4bd07262a48ab26e6e38d9d1727b94528bb3acde15ef3394d78491b3ac972ee2e6d132394d775841c255e1bd76772aa24e792bd1b23709568cb798f330432e671146d098e91129f1b4bd1f22331729172628ea648fc2576c70bba88bb608bb15a8e8ff5dd4447576c193852d5a9731c7faee12d1)
(br 60
(k 6 10 0xf31e637ccc35cee9906b9d65dcf4d249d1552c5c28a42898639cc39926af38c2426e4e75a428ea2a484c14c5ca7d0e66b88d98ead35cbb3cd36d1)
(k 7 10 0x15a7d26f0913784aac3ec5c8e8c73455a2adae26de6345095dc4c7589915d94a5cfa1eb29398ae9f55e34439a665e0e70b24e7b32ceb1a28b932bb176f3899741ca6893c77938991ae9d305d63cc992ac27cfa52c6c6b89956bacfe2b490a129f3952e0e74914acb25e45cd19f98284c4d766b))))
(br 80
(br 76
(k 7 11 0x25cc73dc41aec3950e49d3d394e61c49e954fe22a426867598cf2ad084a1c7f31d5a4f8733d5770d09fa2a1217663c4cf74d8e5237310ee63c250e262898ed4afd1d6638e65d8a4af2d107f26c779cd2675dc475c862a2ecf73ae5624c93d0c97badff1d)
(br 104
(k 6 8 0x12f1374d9ae7909b4b89b63977130ef3990944d36f707eaad12475022735941abc608c14b88eb050963841bf49aa7aad7b8832b55e87)
(br 132
(k 6 12 0x2bcd71e655914a50a1bad1b318af3b91b15acb6394113c2b51d395fe8f98c579de96870d73953a1755a8ec84a4828bf506f71066b91556a0e31caf15a4e9fde624dfb13)
(k 7 10 0x226f5041c9cbb3d1ae72a0e4e6269d0c735ca53d62a25f1341e4ead2269894afd262262fd1973d52879c1c9ec56b227b1521b4521a3dc877ecc4a226e77c550d75ccc4e4fe3cc8aa4e9eab4568eb9eb950e3ac9eaedae2b42b4f220d827bcf54b17))))
(br 75
(br 60
(k 7 12 0x39c249e9f4a50f64d9d6304eb1ed0e495571d2128e8fa1f53222ec152a0c1cc87848cb2ccfa1bc7f95e37cc47ea2a929f4a23dd3349d4a3acc72cd324c49910eab68ab45794526693cc441e7a92a2aa520f1d0c73455b094384cab51d90aec758ff24aeb3e9258e9218492522e84ab662e5)
(br 123
(k 6 9 0x7d29422ea59e8512569921dfa8314a579fe9f13a4cb94558a2495311f509388870fa98945a2424ff166654cab44c87d206aa0fa75a64cb1d)
(br 67
(k 7 10 0x294a19faff1942661257877a9582831a21eb4118e994e865863759c4d1578888ba891c4aa925889254d4e23d84ab48f9fe1a2892055e2248f9fe63a6485848a510620d1332a6582bb0ff3ad313d5095693a4088fd2cf50bb32c74eb0bb52e0e7ebfd32e5)
(k 7 11 0x1d61293edc55e712941f4a29d14ac114a27c9d395fe99262395ea2663a28656bd43bdeb3da091d1f4ad0e53ea66ab2115e3e87d528ab8e840a948593f42477b04d69941855a2499102a55d9414443995e3e94457a1227a8aa4a513e9c429473a59d61967d63a6442428976af38b455b13))))
(k 7 11 0xd23950e9d1ea9915aa50f3474e53bd0e109aca2e7f10e1ade69d528ff2129293d36f710a4e89b26492a75ca264214f29d6b887214791327f56bac212933683ca0c889fa895281c6124c64a510fe3b91240d0484a3a425e6425256b9e53aaf0f27a8c11e4614243067a56c5d0e1024288b8a2ff3f9ac909e532bb))))
(br 85
(br 160
(br 70
(k 6 11 0x27a5d8a38a9a48aa945dbd47a9141655a146899a45192e5d946221ee9e9b5830922a4f6120f336c2445de6f710e7bb9622612648ba260f288a5f134f64ed1)
(br 78
(k 7 11 0x23ef715e52c9cff05f3c91f4848fa623f69228e6f27378a5abceb1124094a14a813cc9e4b0b2428f88912144cdc2897e4f090be3ae6e1aea59e9277a8d712eeb92c5ca592e25d5a49cf7799179c8eb0f7a5cac7bce4c61259392e594e4f335d0313)
(k 7 12 0x29a26c41909534a244cf534502af50844460c5e7abb529b47fa4e2be1684a260d768a8c89aec81057b5c89aecaa511fe2be1628cf335cbb89a12454489b35d3215ed71fe89aed4afd13245cb313234b454a44c2ca129cc5dd610943a2426e26265fe44d177592744d1798a12529e52e106a10fe990aa1a4da890d134892c5eca529e576ad)))
(br 104
(k 6 9 0x1e44494a166f32b50e7f1363c81fe6746c74424e2234f2ad43a5c555124747ec4d42112fd474f2af0d2509320fe3ba254a35c9915e13dae897e8a2c24446131d24e84b5d1aa3)
(br 76
(k 5 7 0x15a409fc4b9ac196ff8192e394ad475d6791d620d4aa3)
(br 55
(k 6 9 0x794bab44ba24424af4490220d823f4ad3ca94388891ca6b93c89a132b28911223173291726290c944c52192db452cacf29d1535351d1d6a58a90329a6b94d7284d1b672eb8b851bcc52bf612a1)
(k 7 11 0xa52744e87f36a84475424e9e41427f25d5a7ea3a890e260a343c88d274797591323a72a2a9cbacfe22aa12729d23546234872952f170849b51d4d84b946578f31d0a399a12fd4493d0873f95e60c7460a9a7e9454210f3d1aefd0875792e45d093f8fd3cc754a44c57c4472a3aff146579d648488cf4da72c2499a0675c5d1a61)))))
(br 104
(k 7 10 0x4251d35cf30af304798ebfc0bb09474f225e0ecfed72bd4625ea3146528e618d5e3b89cac07379b04d793857ab62a2bc8a93993a6284a1dfb0b1e6528832b4635355f1b21206760c7d8e2b4fd236798997fc74f22648547484a3a8d5187ece47ec744e60646e5ead3ce269b)
(br 76
(k 7 12 0x4dc0c3fcef3b8c64f9cc4bcff8ebac339d63fcef11d7f9de6339b04206964247944e561e60644c3f4ad35a94394c6878d8ad08189a5608a268ab2f8a94b4bdff1d759fc3289f2e8849d6630c6e54388352a5c89a1623b1b42c46e3a4f51d84b2d0e42c39b2d4a087338f31f27d36c7131425fa0bb093fceb8e88ec6d0b3ad0e0cafd4d88ea1c339ca8ea6d8ea3)
(br 55
(k 6 9 0x1fb131aea294a5363a535d71522a5652f8592f0ad3adeb391e6fd89d0483a5644d967586b974eb9491349d2b79c2425e9e4e62632d33439ae23a9c92f729ac72a8dd717)
(k 7 11 0x11518256cd53d4741063fc4cc63ad1b43d7c49cfef32668d9d644ca535ceb9c875cf60632ceb2952e1aef527aa518f1d8ac5c9e9fa44d3daf9e64569a1534395f31c54a18a321e9aff8e8e51973d1aea0a8efd1468986bc4cc61ca8ec6ccb23aeb43d7c4393e44d3d3fbce121960c71d8d8773946375a1c35a962e61))))))))
(br 86
(br 95
(br 114
(br 132
(k 7 11 0x24a8f21c22e738d91b48cab75893a6f5f12b46ce65ad972926e93aac65c5e069114181843c6c3195665c0ebe46d378b82cd0e8bc6ceb919fc3fd03a58731fe81ca5179589490f1f2071765895bfdd697)
(k 7 11 0x27c6c8d9567a92b6bc0c7ba4e758ff49ceb8a8874a63646ceb2063ae365f20ccba09f41eebe439560a31b0911f4a224683037a895c0dae48d110fe43c0c7d75c9414483097d24b2938d95615f4a4fb1b7a855c0dfe1cc7b2ac8da1dd6a712d404a0c96364b656165562b67312e39bdd037f8a1b2c3f957270fe4c597031371632d398ff1b7a95b2b67f40daf17))
(br 122
(br 75
(k 6 10 0x81a2ecb26eeb25a9f89f9ad323be120f635cfe2e8d13f4ca12929257589902c74f849b6824dd4996d3459c961727)
(k 7 12 0x2cc3d9065984f14e5125eef0fab312d93c5ce71b0a250909aa841c2ccb2a284aae821cd670310e14e8714e84a4eab368939cd66eb07d2843685b3ed060621dd610e8bc6c3190eeb1668b8c72739a74a58a710e59906998d8a5aaa8314e469ce0610ea710e46a65d6a91014e869548e22cc22aad2226e89c248dc5d4207593f65c0cc741093954454e28992cdaa14c88dc5d1a7f))
(br 146
(br 117
(k 7 9 0x10325eef1413685d115e2a913a63122a49e2b32623e8289b4d22d640cc6973893f46c3d8a7439b44250eb348d3421d3a2cca71093d9664548aac5592b49d533583f9ad524bd3e1413fcfc7924e9d246a3c24c62368727419d0e9121681a4e9711e439034b9e56699)
(br 107
(k 4 6 0x9313b1709d1be2e4c9fc1fc939583face1703)
(br 132
(k 5 7 0x7340c598c618d321c49d2648a7f12b319321674b2170343a5c5560640d562069925aaa9156691)
(k 7 10 0x28f1b40c506070b10b1ed631723e81aac1ee99a5a3e21d17398f6a9085d2c45a48ab7889719d32b30f19391f2accb818b38d855bdc399e293c6c47cca1ccf71571faa88746c47d0ecb08fcc48aab78c0c938ab8190305b4c956f7a59278dacd231d0a918e4e0978fb2e062a63624e2adef0d04b32e0655c7c2651e2654b86a3ea94887ba06910cb3f8cb81c7c39a06b113a632a4fb13))))
(br 138
(k 7 13 0xa72ad1722e539449914e4caa44cacc319664b8aa9e29910352d1b4cacd231d2068d90329c32d52994892712f65c0c4c8909fcc73f46cfb1304cd2d2e14ea099c859e606ff1413e87f8ba06d70a910e55a454e1fc438fa3f922671223fc6c9a93e598632ce82794cbac0aa939d699888439d663235424b887264524f238acd2309)
(k 7 10 0x11b3fcd71322448753bac156915386321cfa4c8f725dfe6bbf41ee8da0691539031fa75a7e81a5d331d1ae474819eeff1033fb5c988978ebad3246c8ec0c81bfc4e87f21c7386bad4e206870c64c9fc18d325087f06393a06874e84c8c669103319cc44dd693a06874b9161335)))))
(br 120
(br 146
(br 82
(k 6 11 0x31c83a06d122e0debb439572f22e75c4c44d2768bdc35a2631caf22f1b438c77ba6463a2449cf625e6ba1c44e3e6ba4576b11de81a2e54d0345c35e5e634391124e2662343262598d65dc5d8e79)
(br 142
(k 7 11 0x13e791062965b20da245cde910973c95b4bca592945e5f5d4893a650ab899ee0de871a2599c454e6279488a5a1c26cf22a703439b4b32262ee5e630794d8cb25ebb43b1cca990cb2ee5e29647ea665216062ed361545d8c622e6f63904659652208732a65aeb104395e7ba5ce213a8729d321eca744854e3f030ab8fd2c32cbb4390355cbc9caaa9885dc5c33aae3f1309365bdd2245)
(br 152
(k 7 11 0x11b2bf1f41c81cbc41d17afbdc9f917afc4c35c878f8d71fcaf839039090310e3cb5ceb20eaf978176c71f0cb29d1f489366bcfc22abe275308d9752210f134bc2a8daf74c826cab89d948d974f226d8f27)
(k 7 10 0xc72bc26e3e47c4ceb0d1a5a363453647d0d0a95da3c49932af0c74ca6e2622699758af11e0ca871e532bb6b9544d90310f4b10d55cbc7994d8bbdda224f4b22f2f75887156450ab43a3c4fed257cab45e9254c5d957179cc34558a22ee2e152bb0a99eb2cba1ec8baec3792ecb0ce7baac8b1f8992729689c0caf0de1bca9cb50e1bcab8986525a6f58899344633caedae91))))
(br 138
(k 7 11 0xeb35cc7063bcc43bbe7a4b4af9386718cc78988f98dae6f089b5c8d29576a715e4bdd60cb8fcbc23e635d98e27c3c98d5f3d8e84f65e77a7ebb18ca9039b2c9b57b1e269910a3ca5e1c4795787912f85a365d4894a079aacbd3d8e8874bd176b8509325508324cba9127b1d29626d1)
(k 7 12 0x266873ac89b5c89bf448831a454e206876891b20c4bd8e4bceb33a368713646d2f50d767596625e77d0ceb319e5331d055c4d226b9138b8eb25f13538273174894b4bd0f1335da224e6b85189b45fa244d70f7171eea78ea148f88d9b662898989e489a658e40c9798f131134c94e226c78bcc481a5e31c971fd3f2bd1b15e6b89b463aa5)))
(br 85
(br 104
(k 7 11 0x11d2263cc94849fe89c548e89bc55fe3fd094750e496260f3150798aa444748d3292d4948a870a143a821946b96a964e7f07f994f21fe8fa4e42527929148f9fe4b64e23f273fe96654388d10e6521a5063f2521a8fc56264244b4b28744d4a9726a1e62a4344364f2528697c551348835a348aa4a796b89ad4446c248987992a2b4123e1af258bcb50ebb)
(br 93
(br 150
(k 6 9 0x8bbacff35c7a9ae2854a6b125938809a4a77f9170d2a7759251bc1bd22a76b85b529e4979097fa3e494f529498b962e87)
(k 7 10 0x7ac84928d7388d7909e492893a267ac5cde21c529e54e05f38a42794c9b41e52e4691742542242794cb948986b1e434922529b62a2644490ea527e9124e759ae529e64a48463067899b5ea1ae265fe6b21c50c90a7b17849214bc92c5dd6485fe12b88bfc104a553a4b176b9e5cb41))
(k 7 11 0x52d3c86c4e7e4748bc4c12290c948a52c263e2970977a5c48472a1e124bd217a8674cd0945e2645d097f8a522ee523e72c2497bd47a87f978678fc4c7a9153d4feffa0c0c24a84d2d2221c9b2952ef7)))
(br 80
(br 145
(br 104
(k 6 8 0xd721a8518e4b89921d5ea510e3995e46cf72beb61ee872be5e2bdaf351274382bd0eff35e7a3fd271443ca6432d5e87978cb06b57c2c57a1e2715)
(br 99
(k 6 12 0xfa29532fd23637a2ee522a7288aa0f494dc9ea5f015295e4dc9c5d996554a510f153e9154cc745d8871fc3fcfcaf6583c8cea08672be2a994dc4c8a9ca1cacb298bb115151ee89a9490b94ff09)
(k 7 12 0x1217ac5c898f3282639384894a7ac9d138b95f979176b9bc1acfe20c3c9fcc6990978e84fd1b3ebf43ec743fc250a26c8491d4cabe6a2ec43abc9721289a6244e7afd529132367590b3bd5e7d45c2ec244b8fe13f0b3bd5e998a82be422bc7f43c248bbadcacb)))
(br 155
(br 104
(k 7 10 0x10e8d46d6524e8d865cc626216133512e8d8234e63f95449d1b398fe651e66a2bc36a5c84a5a939cc7f0e63fc6d4b1d24e9685d8485d1f55e1fe8ea64f226c7fb2c799e91b10e4dabe5e24c852da3e9462715)
(br 99
(k 7 12 0x39493a271524e7a9153d62741085d964e898b6a948dd563a2172710e94c4e2a46c79a1727728454d71b035c4e17417a9f43988da948dc563a89843c6deb170652964e29465898871e63a46d0b729212371d23657c4e2a992163d490b9489c570e44c9a9ca7aa2b1b12172a2acb3f91b4560709)
(k 7 9 0x1cc52bac7f0319cd4aaf06d329094b49e9b54a97087294b184a1489889a3b55294fa12ea584bf4438c64bd1337881ca49e976123fc84bae2e3fc8990f093ac4fa5c898ff9ea5e1ad3e3fd133acc6af4cc545063e4be3625c738b9171e44cc84818fe878489945dd6e5)))
(br 104
(k 6 9 0x6ba3a1ee7f1e6133512f21c43c2443a5f2710e97abc57976d72ec541234b8387325d6245e5e23e93a1c3fcbe2aa5)
(k 7 11 0x11f10f2f8a92f80c74d709125ea5939ae42deb4114a20d01939018e91f46c43c2dea474a523e7f8438bb1d3ae5f1523e75b95967d0878a9ea0c679aec7fa3ecb298c710e7a914a53f9af0925e9e9ca21749528837a84891b3d1d66bb9458bd4778fe3bd2e41a957610f093fceb394759ee21c736386f20d761d73d4ba959717))))
(br 75
(br 150
(br 104
(k 5 9 0x873de12711a421e1248c947b88f976a5a1e3a650d31522e32c44507a59650e7b83d9b562a5)
(br 101
(k 6 9 0xf745cf510e52c248f9ee3de521eeaf7993114b4f1deeb8b8ef1de8fb1d0e532627a91526248a9666474f53ae2e0f721d22a584dc41e4f73e8f579872c1c84c7d0e7f)
(k 7 11 0x589cc8e9ea2c6131f16290c5c529ea3d4b74b0a4a3e872c64e49d1747cef2c5ea0717aac6130b21210e7d34a6c49de624b273bc4889131a1b1f378488f258a940c6799c6420b29120e7fa3e7131d0e1c56245848eb1eb2112558a447a8eb3d64a8711f165223c92558a962ebb)))
(br 104
(k 6 9 0x4fe4e84a153514a49c58a2679cfccb1d0f73287ba2632cef439a50afd15e1e63a89879849317bc9484927474f21fe8e9e452abe7a0d6990fa5123f3715e84a1e2715)
(br 101
(k 7 10 0x7ac5c4750a52d445294b31e260a6ef759e47a892bcc63a651789cfc27cde2943addf153d4fa10e3ec94a53d416ddf154cabc898c743852a4a8aa651714ac7a98494f2a588c248f94b83a2e7a94b099aac861227dd6e5)
(k 7 11 0x3cc52525488e2909626324a4fd09485ea27a6972c5c2ca628686d18e3e21b2744e2e6f10e5788fa1ceb49c43a42ff1e9211fe8724279349211e4fe0ec4717c294fe6b36a6426dfa7293f4351522e404fae59393f2743d9e63a23e9faec9b8991322658c942ee2658a94908bb58b9612c7))))
(k 7 10 0x1fc4293eeb13e8aabc1fc8b9add657aa43d43f8f5418ff1ad0e9910ea754aec438fe0fee58b8b1065b966245e1a91379132945555d98b949090e89c54fa1631d1fa9fc4c8ecd4e52261231d4250f154cb1c398ff35c875d9094350a5291b1e643bdc56ce656d2f4db1c9fa3e7f84ca6c879793f4b5096baee6ad1))))))
(br 82
(br 105
(br 122
(k 7 13 0x50a662aff0af8581f52d92c2dae4245da3b254f64e4548aa3a7d7fa1c859fea309932cfa13229c538facb43c760629c5391e3e9324f9af411aec113253a862a1663ea4a8713a3692b35e4aab28250a66172f08d4494e2a42574197bad1e1831d182833e8419f54313)
(br 104
(k 7 13 0x7d27b1727a51a7c21e8622e9bcbd133e8a3968429f47fa1cab0fe42c5e7ad726e7fa5e4bc4bac4508fb13af91346cff0fe398d63dd0c4be0f2d9486b0fb130faa34c8911aea325c7d27a58a26a124ab324a9ba5b2b1471b12244d2ecb8b850c4ca3559073fd031532ce0e7fd2c0db437f92f81848ce5258baac4550397903839fe12f5f8bb2d0f1d)
(br 80
(br 126
(k 6 8 0x12384bfcf727a5253d8489e8ed32237314f54f6f11d46d4e84cb48a83db5e260c68327c43b96627d)
(br 114
(k 7 9 0x46d154b49692f5591d4b50e25f1d4cd243e95610a7d43842ac43eada8ecbe2f310997fa1215629c7d43a1450dfe998a81f50a872660e20ccb17142ac337106b112f6589929e7fa166e6b0a775830a668565a1e2f3d)
(br 142
(br 139
(k 6 11 0x9f3044c87309a631ad0b2f44c46d0a3dd2fa9cc421d961cd4e4193207b21c7b9fc31a7ebf2f50d0a0f643cbc7f608429f43f87f59853baccb43d7c1fd5621c7325c7f75cde733d)
(k 7 11 0x7fcdd1327e97a9c418ff46e6e899378490744d4f5f196898ff11363d3cfa226eb5393d84a1c9ba628993d44cf74bd4e4f613291377fa261fc44cff2f53a12ab10646cff41d0e3ae267b81f4fe791ac18cc725a1ca19d7494c65e4bcb8a72979f47fd0e7a99))
(k 5 7 0x874bc3ec4c8b8ff1ff175d8ff0bb174f842cbc3caac919fe3ae5e870ba4dc8342c5daf3d))))
(k 7 12 0x8531a0c8da7c186be25e4b12f8d996594385998e4b4c91b32e2f1d0f21966112f659e50e2367925e25e7943b2e2ee523a418f74f9132c5ae40c30a2251465cbd0358879165831d04f52e0e75a1681b5d0e444c10fe54a0c60b5d320c26088327d631d22260962d78bc94848f788a365647d898bb194f14c8b320c85a26d72ed0e2ccbb35d5611796c44f11220c69127cbb9891b41d1378bf64a89))))
(br 120
(k 7 12 0x4bd77170655dbf44f9e64742072f45e3a4bc97a271f7ea1d7725226aa8a7077aed0397a269922631e2f318e81769929e636f4b5faa125a1472d6b90317481d2c21c916390346cfe57cbc2629bcbd3950d258b92f4945662f373be36a32a231c7f25e7e52d3f57a3625cc74fd1b106af35c4e3ad1)
(br 85
(br 104
(k 6 7 0xd712e578912bcd736cf43592e21d5e112d751cb428497cb4fe0b28725a6b4b887272a125f2d578aaa24849828d1121df1146cb5471d)
(br 122
(k 6 9 0x97c0c8486b96abc4c9ca8486da092596aec2126d476aa24a9ca748fa468bcf4ca274425039e9b6822266d5090903d2746d2c8eb2ecca8728e5ac1)
(br 80
(k 7 9 0x12f44c60a341e5832d15e265395d86360cf43051a42d172168bb065a0db1509ba149a1965b1d63fcdcdb179eb945791350c4ccbd395d96313d2c8c28727a22f2f7595f3760c744bd3122a84cf6de23ef72ee5afd)
(k 6 11 0xaf2ec7b976fd12d7b9414752d57896a1d772508d09b3d8b88ba82e52bcc122260a362a13b3f044abcbb97ccca1983273dc29cb3378e8f74448a8ff3de233311121d767ba9c9791226c965b01))))
(br 80
(br 150
(br 96
(k 6 8 0x3da449793d94868c9c3fc25e66b1339b897d553d9488acf5e64f62e790f214e3d2c875a9c6b2e8809fc0ff278d9d6a7328d723675a9cef11b99c04c287)
(k 7 11 0x11f0e65d92f0710e798bb8bcc45dc044050e4065e1af1f176ff45cf39ec548d8b15dbd42bf2f18e4ba1e022edeb8901fe36f3638f5a094e3cc57a1d1568865a371d1627bcc5491ae759cb3d8bce48493329e5e2c447d1b65bdc589eef307d4258e87988cb176a711f5d87f79c267afd))
(br 145
(br 126
(k 5 7 0xf71ca7797621d976f15e1969f639f432c4fa0c41996e53e9273fe2a20e273d)
(br 142
(k 7 12 0x4045d982a7182d126684aba4f68a29d09ba909428d19c9133d5835f26668857b2c65b1cba3ad1b31d0a2370123675a9d093444b8b6308fe539f4c760a1c8a865a1dfe15ea1bfd079e8d726693a2b012ee5e25eeb899017ba64729824f4f232ca79df1b20f4b439624fe26305eef3)
(k 7 11 0x2bcc743d5435da23bd2f0f33ec4eab5d0995d8f3174d744c863c8873cc809769957863c4c5db5c1dc8779c9d833d1556094921231cf78bcc4c10cb989f6ba101999274e4c13e933071827987d43933151965d9d64e64f179eb9445caf3967a45539227352268b8579765d8acf582f5)))
(br 126
(k 6 7 0x10b46d092c449e133d0e5848d74c92f22a84cf6be4f5e76f1ca3cc9f3958e394f31ca79b1c8fb2e7a7d)
(br 142
(k 7 11 0x5798e3992f6b1d684a368727e4bd458da126310e7993d8b8873cd174b827a1c6345dd64cd1763a14579ca8d8c779a6646d4e31d3f3ac4c56d97c6e2e4fc65abcafa2e79c6da33912e57872a5caf6588d99446e5e89c558e9920e18dfe7992f9588722f2f15e838d8ff22f2f75897c549793c21d2f75bfd3654d291fe8498c266ff72906993ccd6c1)
(k 6 10 0x11b4249a875a571347d179eb044a4fa20cd743901031b05066b9f6260af4f9ae7d2365e32d390872655e75cbc659d7179ec5452c45d1b98a2b2f3e81850ec1468819ff151971f196214c175c5e7ae5)))))
(br 75
(k 7 11 0x60a6c21c8ebce6649e4b2d032b05362166091792ac43cd829b22ecb96bd4395014d841c950124a80cb5820c30906b898fd4567aaf2021064fcc5fa7909fc067ae52227a845dca21cf77993e61989073ccf780cb5967d0c19e9132c460a1e3a3cc8bce44ade7110ca45cf33ea8c77a3e65907a5a1c4387d51c565ad1)
(k 6 10 0xcb7eb1c5da222ec6397630bcdfa89088982779993344cf77987d45dca44d170d75da2242982878ac044295e2128ba1c45e7e84c4c84ac576f5060a1d8ed1))))))
(br 114
(br 80
(br 62
(br 95
(k 5 7 0x47d1d1398a8fd8490931d7c609fa305393f63a8727260884cf495a371d388b0c259717)
(br 105
(k 7 9 0x1fe979ac791475f18e2bcff0c663cbce22bb314f498a7b1d4291b475fa87040dae7a4f5396388db093147427e7b25e3f98c8b3d42c5c45e724551da591d9787fbd43fedb559087f9ac8bcac22e6b8eb2e7a99)
(br 101
(k 6 8 0x47c1fb0798abc9e88babf3d2293191c248da2a7b92f0de4dd0b3d8bbac428f345e724fd32919393f6631d)
(k 7 11 0x6b1ae759fea32029eaaaa7a3e8714eaa92f809148d087484837a9151ef173ac999e87bce443cb4759333d80c8c4386b28c3f9fa87b284d98c31aaa87229214f449c35cfc5798e7b1d4c95546cdc439073f517419274c41ae2ef538893c6d0b809314f420e9b9ea635b07993c064652c6089983a6ca7a4e265365184cc24fd4750f1b1ea84c2e6ec7))))
(br 70
(br 76
(k 5 8 0x11b45448cd358c749bc25011fe8a89bbae423fe8a256d31072307363cde135508728da6f5)
(k 7 12 0x27c843acafa69e6b11e655bdc2798e4c501478c7306aa7ea1c95a2a2fe8231d531fb231fb41438f7305e66f0bf48881a0e3dd274cd037ec75151e63dc6d0ea7026a1da611e8710ebf08dd7da610e4d9ba47311e6a6bd4e221cbf23e91843c6d7f557ec246b89118e479cc48ce6bb04da6887aea462674d1d69fd766e8598851afc1ce5a91aedeb17))
(br 78
(k 6 11 0x80a1caf26c2055e4d9174250f3709121e360e643c6d4e0319ce6f4d06d0738fa374928bf4318eb46e9a71848631cc4f54d399b51d8bafc10f3110f1d9b842b5e022043998c8b9d625e638da1d4ed3)
(br 54
(br 76
(k 6 8 0x1551a62427f9bdb434dfe8bcf4486aa0d6d30af35b2e7b0914b3c897b4d627b8ff0f33706b41d5e1e5aed39ec741fc97b4e6ef5)
(k 7 10 0x2447ecc42fe9aeb3d43de5a4567a4b4fd24258d3662196eb34c75cdc58cc63b331fe2fdea2fd2240daea70eb3ccab0fe799566b9e8a6b4e421cc2be9ad3588711aefd081b2e3e93a374d2ad7f0926e1d66bce65a26f2f1aebf1d62edaeb1a6896c844de9abf7a8ab3fc34d57271ea2edfe34e12424bb408bb589cc96a466093f0e72f698851224517639a0596eb24653483698d39bb5e7b17))
(k 7 11 0x454a71a69bc5c45da70921222a7fd24cb4c8994c47fa1231d3f8b865c5dd73d0eb46c75cfe2ef5058c5e624249f9d6bdc5e7a4d9b898bfc2ae7b090759ae439167b1722e5588bcbd0ea71ea21c8393720e2ed73fe7a9969c74264a77f91f6b86f29e6234d318e89e9fcab35e12fd)))))
(br 122
(k 7 10 0xb132c5884d8b33eb04cb91a5c4e89921582ab0873e90b08f929bcaf925439f4598909c50147a648da9d3ad3206538fa46ceb22e97589172368fa2e7d548ff0b192a3f0324e8f892bae47091090fe3e91f25398a4c250f1b12740d561cc494e7378dc5d3abf)
(br 128
(k 7 10 0x35e5e7b97e0bf7f9af1726a3422f3d699f41323e89b265af232fd1ac113d2bc3c96621d5f47bacff16b42e4a4f64628c55cf62e90b5da61fe57c92c8dd711098a9d2575c6c1648f399561274e4d239965fe6bc5d7e9d)
(k 7 11 0x9d26d2d0872bc36b5d6240d272bc2ce168bbac4ca0685a2ed74eb4c13ed7589692126bd7d174eafc475822bd1d12f9388785a2eeb2821330b45e42d72a5a645c6baa48b88dc24d7af9118ea757e08aa088745cf24451b14e8720e596375f1d71728b4c3ca82594959658d9d75f28afc8b91a45da645c20dff1f5faa6627d))))
(br 122
(br 78
(br 105
(k 7 12 0x97c2c9cc4c44ebe4750e7d2068ea026b8599ae21cfb030fb13af8b335d572524e8195f3acab8991313ebf24e25f272e98c80a1e36a717e5982ce4b0b11f1311e43a2646d1d5fc0d2246c5197f0b4f885a37312362268da3c318eebf3287746913a0c9cff808ff40c4be4e4bc81a4ebf92c2dae99)
(br 95
(br 141
(k 6 8 0x6b14e8489f4064a7321248c4b53a1c93a0611a969cd3e4c5258090349e3b1724e246d2469011669119cca99)
(k 7 9 0x14b13955a7e4950926696a3125474d7a588ea026327313558a0c5d391226b8db252026b88d4889135c59c06829985c9c495ae133258e94147d2509f404d7a0c5e1640492c745392147e833955c0c4364e292771ae739188591d81a6435e4709a1913203031f45064e81a2640e3a999790135d1d23a6baaca0881b5d012071d32a664aeb))
(k 7 11 0x22e858b124e91acc80a3a79a6d82970d64387d29c6f1ec3e9ac87af84dd133bebf0924e8d9d63be5a9bc5c57e6e4bd2243a9cba425170f344d1d3e8f38486d4762f3763a848486b5990d3ad03539033ad42ab)))
(br 70
(br 88
(k 6 9 0x23717424216c78484bb1c508e2bb8bcb48b8a97595e1af095dc8c8b903a69322641f4998d8e6831d6d75492ebf)
(br 84
(k 6 9 0x47d7f4d24628c876983ae2a1ec86a0e374d5fa9c29ccb9184be373122701485a640d1b48447d1b98a4448e7e69a37015fa648d9962accb1973f46d7e06b5dcfc4c90e5fc6e461e7211465fd365b17)
(k 7 10 0x8b8d65191b107173ccbaa6cb48094e3fc9b1feaf908af42627230a7bbcfa42e1224e832ee2e29b4115f8da9a79c241aca39fa27179bb1c6388f44c89cdcd7848818878dcbd4e19cbb35c579fe6b9dc97a7d32d31ae4c839c048bb5d463ad1b2064395628b1b8b9c4389178091b53d3522bf)))
(br 62
(br 105
(k 7 11 0x24e8dafc6314f1af2faa8c796a1c5344bc5148c6ceb53b0424e8dafc86cbc8da5f1325e5051d4be2663af8d74044bd4f1d1fe8320241a3b134388ec0c818eb9fc9c9fc2c5197e97c6e9aa110b44c89cf4ca42d134ac84a451d0c68320685b5c49cde7f86f3b967016091d4051311d7f8a79793947626851276bc254299)
(br 95
(k 7 10 0x44c672964350b75cb43f92e265473f1d64883ae6e716bc2428e3a4f8a6944a6c5d231b0a2c6c28c0e4a1d655636514b69a40d32b1099b192740cce194a118c4893e6bc5c19eaa999f8994e44a531456ab4d8d8a6a6e4864b1f236b196aa449cd7498a757c28e164b637174888b94f1d06f8ba4438b5d420fe4b841c0cb74b12e2ce4e4e6070b07f28d231b21689886a44d74764e81bad32c1)
(k 7 12 0x2d679a2e859972d16696b0435d0d1331d979273ac799331d9093f49c80bae7a0d64d92f3f08357d2c8095d9c9e727099339228ebae2611d79a2f210ba47532a310e4c9e62e94b3ad1b8ec4c46ceb4762646ceb438eb2bcd62570346ceb2bcba639b86b21c35880abd0e5191446ceb2bcc65d9690b56c52e3e8b8a7c5e36834048fa364a616ef29640d134253644ca6a52af85858c25178dcdd8ea1)))
(k 7 11 0x939094db044c91d29c29e4e5d8a775c8d82ab11393a36485d649c8bbae7a3ad278691b3ac53e3675a9e3a1833d23b1314e8986bcfcc19e9744fac57627e45cc6c110945cc663d34485822062eb067a4be9a6d2363ac992371760c766ea111b11f13089d7e4e97c354e212ab12f59a6489855c0d1b97a9d824bd3d1b47fa5f1d1ff131af0910e89855c0c21e3b1b97a9d42d3))))
(br 78
(br 134
(br 105
(br 146
(k 7 11 0x1172ea44a9a9aacabe57cafa46267595f2b0f77595f010ab57c5f9ef011c48b90e55a4443ac4ca29cbf2967d25e46ebe8745c59aacf24bc5590ef70eb488a738855d7cb31778c743c4598fa89d7ca254c7743843a9d5627e28da45ad3f58cb496a729fbc62ed7)
(br 139
(k 6 9 0x93a72910ab46ebf01272285011c448ce6bf1d12d97a72d708098e7d28a5a164894691d4054255053bad3e0faff80844d0e3ea847590e21c4fbaebea78e88d0691031d538513eda453bc5ae85)
(k 7 10 0x404af24459a9a13f4d225eeeb0a243956d70ff4f9138e9ae0d727ebe51050c758e870a231850c74d7ad8ff11dafa9af78096b4bc3b8c75f89cce8a7d2565595f4acab899d621c43aae3a6b83dd2755c74809278ebac89b5e6a2ac55c4c80a3a475eeeb35d0aa7)))
(br 95
(k 7 10 0x25b1711d4ae9709264778eb2ad4e35c8dc8e2e3ac489af4b4c9941aef144880bacd73287baad1b156548e678bad4e1332b24689b5e133525a1152d12251dd6f1448994743adae512566b8b18e9e435ebf2d3e842d4b2ae4e910f18d84c95691a5c74958f18ea02eb099a595652d46264f175b5ccb25)
(k 6 9 0x1010eb32b048490132a4a971227fa1275aac0caeb5592e3ac93cbc4768a9ac4c4d60214e638ea1d4211b48a843c90e9b63c8cf1)))
(k 7 11 0x4f922d31228eafc1e6970a7489aed309135ccabfa288493e8e9136bafc4f9aed31aef19aa2439887244de2c4fa1af411f44890e55a9cca17f1347489b5c43a9ca486bc4e7b099a8799ae8e9f48e9aea74250aa1091698915f9130ab8eafde223ac105b26522265ae8eafc246268e89104cd0606c16bb4cfb25))
(br 66
(br 80
(br 105
(k 7 9 0x4c94e8710f130266567321def090ab849554f4874c87321c43c549892243c4da2ff12f6892f8e9334bc6789b5c4bdae4f49bcbc4893f237f83fe8a5d0fe7fd962618c97a1c3fe6e89a5e9912f4ccc63a7d)
(k 7 11 0x89984476367d29c4b8ff0913610679c4d1d3eb1c35e3e10e3cbfc28cba28b5e2a136439e66707fb29f62644e36146439fc51b5c8dd1612d109b63865a171324463a6e7e3444bd373112f52e631d8d889b45ee0bb899ee7f2ac7bd1613230673089b4c94e6b91b47c4ccbc175232712243a8b1322a89b5da2f1))
(k 7 10 0x3c43fd3e869134764a476d23fd251fe29e5f31aaac42ee264ac6b2ecf77f9621133fe6a20c7ba6e6226c6ba2a651a42d1b25e3ce4e9b13646d2313226d77884993e7321c43c4cff122359394ac7f4bcfa20c89cc4419ac8aa267d7f91125f0b1fe97a17136ba65a6d1))
(br 138
(k 7 12 0x264959ae7d60c34267557f84bd23a0a67558985f9bdae2648713e5da6c37abc3794ed7a284397f558e85f9bc5590e79a9d2211d9ba8c57e6e4c8d743cbcbf1e64dd2f4cd0f131a70d0cb34dfe21e262fcd321dae79cf4faa1)
(br 50
(br 104
(k 7 9 0x730f32ee261426734e3a8704bda7135d869c4d1f51b5c19d32798ab7f8f70ab89a1aa348886a8c4ca6e558ab69c4dae49c7fc8c9bc7419de22ee46558ff177234bda71343d1447c13da70740d0e3dc34e3a8f89714ebb91a1dfe1a681a1c83a068fa8daf55)
(k 6 13 0x6b9553ecc41f58215548afcf14cc3444d766b8f32ecd7989498e82c71b42e525590e911fe89aed1d35e8a4744cbfc31de6488c734e171323e5f90b89b5c3b91d63a1eaaa1))
(br 154
(k 7 11 0x8915e439ae10f4137889aecbf34c44e8269b1c359ee5fa7d322aac11fc46d2763a1c51a4e34e26d717e57cbf8993d9b9de731fe899debb84a844753255a121e634d771342469aab1d4388e8995d889b05e7232ad36226d3305ae176a127c5dbfc50946d71361a71d216d750a1c26c87146d750bcc3986393e73226bb919e21135dbfc85a26d769a643f8d7518d7226875daacaad1)
(k 7 11 0xd398a1a609f446d1322691d551d212bb6382be375f27b292921acbf9ba653e1f44dd133bce65dc24eea114214735e2691a3aa14382ee26f123a0e67d89b4c4188998e875d93f234c8359464d8fb1310e4f8f74dc8de60a31fe6f1d48d0d1426b8bb86c4d56d1))))))))))))
(br 136
(br 98
(br 95
(br 132
(k 7 11 0xb345c9ea3a2ceab0325a2cbbc2cc9f42842acd5a2367b839d56069f304b34ecd4206b356877c6d0348c77acd3ae5033c0cf728c977783392f1d12ead2456640cf70819f5668aa8c4846b3ea5d3e9915645497132556768b9159bc0cf74f84fcd42977151c54c12561ae9697778ef1222769f398fe4dc7151c55232069d86ba5a5dca8d)
(br 127
(k 7 10 0x296ef1ee5194b4acaaced2ee50979082052f4b77813d834b296977293b7bd3c25a7b4f8632ac51c54519ecc172ccc5589f7b92b27c8ab954627d2b07b0fa6b46b952f17098d2d154f89f4b89d0eec181835a7dee99)
(k 6 11 0x1e240c344498240c0c819257b9fa1e32586acc2ce0620c7b0eab37bb9472842a65de8183eacc25c9f72a0677cec59a65ef1d206122f70fa60a8c3dcf685a5ddf1310d236e57e91522451b0606d7)))
(br 120
(br 139
(k 7 10 0xbb41c56e323de4a86907102869ec1dea396aee26910ab928871664d53ea33a427e4af79d89d176638bb40cb626a51ee27c910973687b9b53ea59687ba43254d53a2ac35a7d1ab920646cfe2957611b46a7d46d7)
(k 7 10 0x93acc5cc842b48d5794a1b5724b52189b1c6397214ac7898a57bbbc5998e818b308d2957289b1c25f3d899af03040bdd2225cada46266bc34df330a54083494a2ed031377893a266ba06062e427deea51ee79a766a27418e4fd155a75908979462cdee911023485dcbcf748abc244815da8f1311348b5e1b25))
(br 85
(br 104
(k 7 11 0x9b4694a4f08d899fa14a46a1dfe296067f08123a72a35fe0fd3ac74ad1ca424e577a350e1098ebfd4a9703fd0532468ad2260c139683177fa350e11aff6baec798ef7e9ae4c91f05f60c9c0e24f84bbcd746846849cfe8d96bcc8488308d79d2e5aef52a8c51a3e54c9bcae26087328eb1d12b7e8db417f83abf45052db1c75de08385cb4113418ebfd4aaf)
(br 76
(k 5 7 0x7f9d226deee510d35ca5519dc85a3a2ecf7a0a0426deeb3)
(br 132
(k 7 10 0x40e267b9b4779ca851ee3f976ad0af3ddde8192372a741671d3f4969b5123bcb3569d41ee7f598691844b93a59096a1d5e2b52e4b5ee6d77a940c22267bcb52e59043a2b4b57a067b9b5de26291985ca8d)
(k 7 12 0x799eee51762952e2e44ba95eeef12f869ca799ee296060f746b94528e57fc0cc3330e51365c94ab37b848e3af7056a5deea521a3692d5293aaf778f74bcb91eea581c9444ca308d52aede612e309278c9ec2b4e54b869295768c896a04e530a342e4ad3952e4548aa9421c6946b942951a815dd05fe1caff466061824ba04204e534bfc46ae427a6d27632a088108d7995a6196a95ef17))))
(br 75
(br 140
(k 6 9 0xd139449d13295d3031032cd1f999a2fd10327e2e3f50368bfc40cb327e669284b5064fa948d68903394b33448188ec95ca68a6c8193e495ca244a58b896a95a27bad892c0ce508152c5d96f7)
(br 150
(br 123
(k 7 11 0x1f477a2e9122e779a2a51ca77875598a9a948d688b8bbd0d39452b44d74b15b53d25728a5235a29b12754dca778a58bb2c8b92545dca15aa5235a22b43d8fa489728ea040b27b56a3aa51963d8d68d778a51093447d469724d4d1529ad3f3b)
(br 127
(k 6 10 0x121296ef09b1de95d2e9ee50a34853f332e23a66a9092b07595a76bb0d6234609d5462b50f4b77c2435946296560597284dd46594f9027d226910819e82c9148189a957717)
(k 7 12 0x31c9f11ad11a2e545c14f639a31393bf409f9d8ea732bc84a2eb90bb308b268a94d652c1d6132b075296c70b2565c96352c5d464ec58e130b27650646494aac26174b438a7b1c57d1795a76426175708d1d4d685d2c1d6ae9d92553cb1c2457b46be8baee26ef)))
(k 7 10 0x8ba429d4243455593b9443484a1a729a31f4384269ec718249d5ed189bf4305fa72a428986b15e345ca871fb13a5bbc23f3b44cb327e2e3f48328a26e3e57ab45295e9f688d150d1f2b68b88d68cc48ea2f25729454e54b11a8e8476df413583468aa53dceddef7)))
(br 70
(br 145
(k 6 10 0x44d36c7074a26c72ee2e10ec72eda22bc32d8ee972bcc688993458e52d5eef09f8b8b944d8e1cc9952d1777857937557287793e7318e42a6da2f7)
(k 7 12 0x31c1d3277991d49deee52063949f1bc638a54f9cb5f7b88ea8a25b3141cdec7136304de30546e579ccc49c89aede613ebb49dfe1cae91caa3818e527c244c752b2def1705d9fe3fe062061d93e27a15ef312063cdeec14d90304fcb60e1363ed7d1f60bcc89bdd460c728e5a8dbcc39c0c27b1379879a2e7f41bdd4ad1))
(k 6 10 0x3ddca86a443950331dee31d03749a29b1037489b2bcb97ba7c434c739522448e53aa8c4d5467b8f7496062ed0320665bde2e13ea340cff07f1b67a44d2796bdda2a5))))))
(br 114
(br 95
(br 86
(k 7 12 0x2291b3148cb322e46c044cece4cea6203238b93359bdc4b93310e55d05670326277865a5cb3818ef40d621378a92f032064bbbd1b0908369a5634cd6558d38a8a6d7c99bdc98a0226333adb4cf6256a59ac848d38b9ed2eff1fe454aface06d71967795fa7a4a3be1224a8098c43a749124a25a6180a3e662444addf0910ea75888494f3b2ac0fe7b5392b84d7c8091e13c9f3cccd1aeb)
(br 78
(k 7 11 0x1030f3171ee1be03231563eacc8da3277892acc97cc6062cdef1d20615f779f6622cdd30906e3c88d8494e1e4513e8959ad091d21ae627d4bbfc97881cbe6640cf78e8714952f24af73bcaf83c91f273de6701378e9848a3232a094124f199d9cc8ca82ab081ced460ca2cc9d568d53828c9492c654111d98a1a4ee4a69282246f7929d4faeb)
(k 7 12 0xab29e1a852028d03be628c9d43ae3298a35463ad4e7d0eb538d73fc40dae75c34fd3a87f9d63adaf011d647ba411f013a5fe1d303405af1707b7f88775a9d1a1ec2ce06d71d24b4519413d9374b5414b9d43da3662ff125435194082332948cccea5548746bacfaa9097819ee0eb53a34819fe779d6304eb539961a03dbde5a9125c3d8a7759094ba35d2b1)))
(br 105
(br 127
(k 7 11 0x52a1c2a4fb0d4044c9332641d69f998a52349f8489f4cd2cf2083aac7d0d1154c91a157554bcde4225227e630912d5666225d764c50d75c5c9958ab41f420e6283a350e1f43e90e35a5c3ea3a2ed0b4390b52cd7074c87113241d1b2109bc852e4ed3e4c5074689ac55074c9e55a08d418fa8752835a5c428e293262948718b9ec98ab67710b5293b869374cd17838851b4a50e68d98a0d62d1)
(br 128
(k 5 10 0x7d234478fa9d09f6b90757a8c24e8f4680f675d7d414795f274e8af26657d4193bad5ae9)
(br 126
(k 6 8 0xad344d70d78ca1a1f41f54aa7988d768cbc2761e4a398a94fa03ec269679046cc612b15686b9e4992c5a31f)
(br 129
(k 7 10 0x1524e865cc4d15289d26ed11a30dafa1c928d7868d74fac413f3b8b82948d98c5e1221686898a32a565a3e4e2649108d2655a1f54a7f2568f0568fb3785a7daee90cb98a0e163311073c96325262d18e865a1c3ea62ad117569373e8ab13f3b53836a9c989f596e927265b454b2f)
(k 7 12 0x1270a52a5a24cb5c54d4a14a2b69b532655f4b04cc9e82073a0c9da30b0a7528ad1f532bb0af568234b156cc62e15351d1711e59cbd3b250a7529174ec6423e4ea1a6626687549630d25e529661524ea824ccbd1e11f5345d4ee90e274962319254c927afa2e2669298c92a651797ab60eeb)))))
(br 85
(br 104
(k 7 11 0x4661a871fa3a48aa46599e63a23a86bfcd723a6b36a6402fccd4b98a1cd7548778ee43bfc9388781a6d828d1764d8afc9c5966eff4b80d69734bfcd74c9031234c50e6baec4d90e9746ab4579552a459a067f23a3695a970ef36abd0e1fe972bdd21de8d11d269dd46a5)
(k 7 12 0xf74891746b044e93240c992148d60c343294611ac1026ccca7969faa520657a765e099cb4b2a5305ef0107f9ef1d529033dd3ae912e9392f818a57b84f1fe6d1173bdd67fa5c7492f43a9429cf23acd7308ff4852f0f2ef2ca343a4fe294eb48cf214a7936a6576ad))
(br 75
(br 140
(k 6 10 0x9d11ea50ef23e4eddf4b09ba5bdd827d1ee5493b2514a2a674b2dd7170a59ee9b4695240c8ba067793640cfaa323a65a0e81ba49686b26e964b5961f52da294b26ccb93bdd4ad1)
(br 150
(k 7 12 0x4c60ead1073bd5a1dead0ef439eea5658ff10eef6087490ead10177880a94ad8395f14b5314b3b7bb2c4c5de80b069e7d15258893bccef2c55b25162748a56583dd4acb2420d2ff58aed5b1701ee69568afd6d3b3cd63274d80d74b26d3b7bab4b1578a5946ef1de4ad4658bcc48c53d97179889b32e4e32d6d2da65c1c3ec041f4d61a461164f6ef9dbdd4ad1)
(k 7 12 0xfd0fd65850536fd77d2cf703ebbe96589ef251277e8eb77c3426cca3e9ef010a531d3652d273ad96e92029092175843c7c4fc1c86a4aefa5874c049b0f258a9474c258e1f4990fa379e48f8f34b48475ac43e93284ba576ad09f47de61631f7e893c1c5291a56c25d226c98d2dde0f67d0f6ad15a5043ed2cd6af23e579451625151b3177a6deed1)))
(br 70
(br 145
(k 7 11 0x2ee5e74c044387bbbd823f43ebbc378faf78c8ef86a0274a6c4be32868a093299cbe022662664eeb74b2c4bcef7595e3cd0943458a5f31405760f65924e994250d1e67bcc44dba58ead0ef0de74c9ce61ec6b07377a0c4c5de9b7b83ba94439ee4c5de9b638d711f60a6d76d1)
(k 7 11 0x3aca6cb1224d93b45dd6a720e1971725ea59f4a775aa443865cbcf79994e8b849e2ef724e3ad278bc0dd245d4b4bcfaa507ba669b328af28c778efa59ee9b3eb04749ee3d8e93de0e35c819de3bd462be77cc5ee9b60863a0687206e90de39a5a3bd063bd36a30a22d8614384316461aea5a21d450e63fd752d93bdd4ad1))
(k 6 11 0x75074c1dae7d0f73e8eac11fa748a30f68ebdc778efa59d2bb3e8af09f35c9a40e3a3e8a5cb51d77a8c93a06e912796bdda2a5))))))
(br 82
(br 126
(br 140
(k 6 9 0x40cef226779ef5d0d78198e77994479666bc04698c11a6d73fe0612ebb779f4939ae89860b5e07330b14f8d70b26b8faff818f72eddea7)
(k 7 14 0x1096387b976ef2cca9559034d4959aeb313ec769812b3ce967bb2cbb77a5c978cb4bd3e14e9f3fe06d33ecc44f5a625cd39583fc36cbe62d3818f747c1e53e3fcdd66109a59ee972edde44c9dcf44b52e69cc444da69903c8b32d4b858cdd1369c258ead2121eeef0ad46b1e4612f2b12ec71564ac95c252eef9689ba3e959aeb30978fb1da629de2b918e778c73be461ef332cd030bba0bbd5701))
(br 142
(br 104
(k 7 12 0x28c93a06c10589d2ff93abc519de1858291851c9cc740d0e1fc3592d39b1c27cef96a8de68d20260a123fd011e681b063244c43bbc44e0e939def396a5c167359668740cfe1e67f9de81a1c96c4ce94b835e4e8fbcd033bd4610b8abbc23cb241874d047aff57aac5ee2a938ab2a73d1060d6b932e863ea1c43ac481c4dfed3)
(br 119
(k 6 10 0x1d610f5d20e0632def1909dc0cf78c8b91024d8b2799f50996a5c7b8a78c84cb1c7bc955a5cbc4819037b89a86b40a2576ab)
(br 99
(k 6 8 0x2e432d0f190b932e3284bcc4b55a5c9274cc99c8d2d80a5c32c47cec995693b5cb4c3dd1223c9b2067ba264a4dd1312f3debb25568859bd72f1)
(k 7 11 0x8d25cd31e23a5a6a9a161a6ff3dcc615af79d87bc64f179cd43c44965e8fbdda6b31467b853ae5fe18327037d7d8227cf30703ca0c2caad4eff15f3e99611e6f29d56f78c919495e20b37b8b111e98bdedea1ab44bd4eb924e97a2632c9e86d988aaa82b49b64b3b7b9f5a703))))
(br 138
(br 116
(k 6 9 0x3fa9cd1b1a13031d68ba13233c478835c4cab6aad1838d127d0713f1707d5d88d4f89f1b4d156cbe06d3)
(br 81
(k 5 8 0x8b9564689f1532569a24699012a47f9de80a065ab90ff699f44adde25b01559a6d1)
(k 7 12 0x345fe2be02ab056b45fed33c47781b5de6395268cb52e3cc8bbfcef15ed155835da2ff69cf413e8d448d315daaa3477cb43bc9f4b9a73d5c842cf377a2e9f1d68b9662bceb77c8c81b4cfa26e0a9cdd0ba5a5cdaef246788ff40da69f2cd5a791de1e7173be4a46877a5cd33e881a0c69a06d71e2f35c845d528d11b3addf2d8082129736bbcb30af78b1d5a12e818ef57aac4f5062833d6bb4da287)))
(k 7 11 0xc73bc7bb448b8359623cbcd8e3dca19e4308f35d10e899ee5977823d62f33bcf768cb45990940cf70f2bb7789768aac25a75c5c75a2eb326a32c7b0fe3d91f3baeb1c49ebe2ae5e0969f1b44fd5677030d6658f623c3da7e76d17bb4c8992f3de2e3ddde35e061af033bcb325e4b483cbc23cdaf79d86b89b1ebaf1))))
(br 86
(br 138
(br 70
(k 6 9 0xe6bf0735fcd40f2b94b8bf7595e23eff69c840e94cbc4d390b1c6991b1ff2d1d645dfed335853bc477a3657c8d0e22f2d0759ae8f998eb8bb4dd23fc819de8bc6c8087d265177fb4d7ea9)
(br 58
(k 7 11 0x77abc749a3090c7439d32d03caedde5984ba1ce94245d89b3fd2e7968aac45d523adde10b90abd8ef11523fda226e4dd1fa089ba3ed1aabfcf1908d712e47b44405d6b3101345fe45dd6345ae9f3c8c72a46b9d717166638794fc243c88f6bb45d2d30d7132eb598eb0ff759aed30ff75a5d3e1ae75a7c75a6552bf)
(k 7 12 0x1ded10ef68abc68c242128bba58e3bda32d2828ba123c853cf2bb779661764d88ebbcff4b9e5a2ab1663fd3e13eff6883ccd4a908f27dfed19789f13e4dd1f68bfe422ccc727c25c9383b45d2d31d61d6ef57a1232c5dbbcb3136d1558af45cef1d2c7788eb3fcb30a9c852f52d0b7fb4419685bfda259885996ff22eeb4f9e44f90b4055e27dd6e969842522b31d64ba7c69aa57e99)))
(br 146
(br 120
(k 7 10 0x1d66b95e45152868f72fc8a910eb7786bc8c43bad52246af44d8e17eeb4f954778f74bc979ee6d818551961b1d25e6b8d74f8bb7789925c65891c4eba5361a9112eb96381146586a4481c7469b5d66b11214362627d5e40dae0b2eb2bc1ed3626d5ec71d66b95ea9196699ae34cbf75a7e8a3dc57a1a7bb1c7ba5f0315e7ba06ef8e89f1a67593f17136c71d66bc0d7275)
(br 95
(k 6 9 0x1331672725e2655223a4cc9d66eb07b8b8b9246eb4f90d157093ad66f71d61ef3135ceb5490935ca091d2665eeb59c0c849137b82aa4584a26972ce06244970eb1d033c0d2f59a65d6ef)
(k 7 11 0x10913626cf6f7077a1d173ceca087779eed1228f75891727cbb212c708744cf7a2bbceb2d1ee3dc7ba5cbb0759690d3cbadde5985c8799de81c749b1df093aa5da2ab054e0eaf22f2f25eb325e8ba7dd62bf031a25998e26a9087b81ced3f0906d2a60618e59ac61a9112f54897a4da263ae41564ccbd660ea7b48d2f0f3174fbadeed3)))
(br 154
(br 105
(k 6 11 0x15e89c04f71325490945c994f899a3a7b0d28ea5da2ff11f1a2ff4b8ff4bc4cb1c264f258a7c132732c51a1a4b11ae51428513cb466259bf457ccb8494e23d323dd0159889c5e1aeb)
(k 7 11 0x1bd1723a57972d11a2515093fd624511d37a2e1fce9849d43ae821ee972ec3cbadde5992d2cc42662bb1fe8491d2e65a9768aac1cc86c0cf7448a59552cc252e50c99039d554e5907353c35d60e66bbf444c0c1edfef714b7ba5a1ce125ca5c18e121ed4e0d6794cbad3e35c46cf798bf41a54eeb5481e532eb35c23b5542c2566bf))
(br 162
(br 134
(br 104
(k 6 8 0xabb296257a5c4ba0e8d1132bdfb2315f4b875166fd6b89741c755782369a7b12646c1c58a9a4cc55c9ce290a5dfed3)
(k 7 11 0x48cf116648d8e651ee27da6a724612389b1ca7788ef21659c9cf713e599df1b07b7788da46ef27d4e2cd32eb5fd3c3dcff4ba463fd033ac52dfe29dd69f2cd7e3fc808ea632027b95ec71ee1edfe9f1ee38a02b3698899969127cb30c741a2648a644fa9de3330b131c3be26754ba463dc3491a4fbfc1e53eeb6995b08a43c4c44da6d71de69bade317))
(br 126
(k 7 9 0x3fd7f3117ea90d75facc89844e4669d753234c89c8d5d84b1c9b9134dd1f4b88d95e7b9f64659bbc5d828a149913255a35a60996bb4d6626e4dcb38fb4c89cb52e3dd1f18e872cc2be2626caf12e878fd4c26d8e8d9ee57bbe46d1)
(k 7 11 0x699e33d27a34dd3212021c53790acc84855c84b91564b9033dc9708d8494eeb5f966aa80bbc26509aa8e920277cb52e2769e9d3091d29969874ccc485d29978b1c639de2ed5648cb311e4c91a264f307699092bc7fb4c839de808ff69877aae6e3be467912d79903778ab7f9952ed1)))
(br 170
(br 134
(k 6 11 0x3bc8991b0f6eb77afc7e9de19493a5e910b332c75e22cc939fe971deeb5fa6477a0e3bca97580efbc9a47b2add6bf20e75b4d0aa724614ed725e4ed0665bfda6d1)
(br 126
(k 7 11 0x972fc849aed304ccc57e3c4d336c0c95a3e368b246cf791bbc5789b9de89c8c69cc53225a97113b8c8e12c713240c6bcacbe9b9deb315e7b8f74b9e212e819ae7529c995faa40ea97558f71ee5891a8523e9ba5c9b9aeb369877c6c8fc245cb4c21d7247cef4dbdc3dd2f3aabe46d1)
(k 7 11 0xff1feeb07b9d6bf26ed33ac847b9e221275265a61ee3ae5ebf4fc0c7b8f781881a649bc25a6b31e2484f74b875aacf15d87b2cc1ec979dbdc9d9670309990aba424a72cbad7eef1e68da4278a0646c799df2134c21d2e40d66f14c896a5cd384b1c84a363fcbb1ff2740d56485092a684a061573790bfda63bc4bbce5ad1)))
(br 58
(k 7 10 0x3bc90aba9918e81ccc49caf918588f2ff69b44a08c72cca980889b4c1e63a1a67d89c8da2fd1fe19733758d73ac75a747e97f1b0ef3f51aaf9187fa2f431d6535fe12e4fbfe3b336992f14d8eccde21debf11313eff3eccca3c5e5b0d)
(k 6 10 0xc73cd0317e699f477a9c40cb39989f40cef538d368bf43464e8d9d67e9de1d6ef2273345c46e4675a9d7e44c6f1ae75a9c7f9d71714b7f9aed169869b5c9145c8ea9de30d)))))))
(br 78
(br 134
(br 146
(k 7 12 0x4048a0facb3acb465aac3b83ac0566122ef898979df0309f2ce96f78e85548b010992ceaa264b3328b352cf31d1668e93ef70ea555234ca3aef75afc24475939130a59f6be1e6771d7b8f723a578b33ac9e023a4bf13ef723b0745dd6d308bbad3e10793cbc4797e4492747d673b24e3bc2c2772ce4ebf75d1d221d4eb29cb32464b9d6cb1122a72775afe3af1)
(br 83
(k 7 11 0x48c7f9ee819d6ab10727dd6f10ab7f8690b28d4749f0e655a26622ac7391855bfd1d60881039bfe5619602691461dd568d0870ca42a6493aacee156590732acb33540c743ea7dd6bf202083a34b240a1e3a23446d152223aa283cd7e6b01059c9d3380a3af723b0745c8ba7dd6d3)
(br 139
(k 5 7 0x8d80d14699e3132324cc80c9cf75f89f4047ba6283b2da6ff03e94538a7da613e9734d96eb)
(k 7 12 0x3bd2d1fe27dd6898f723b1b1554b53e3abaddebf0f7758891452d20e7bbac75afcbe1d4af26c7bbace22fe260eba285fd7deed38087f89f2c5d6898919d596bf2024f89f1ff01428759fe5f32d131073fcee4f8eb59d14ead33eccc559661deeb65865788ef1e2819ee2aa772aa80ace4e910ef3e87748c4c8e93e449823bc9f4b8c113e97aabfc78859d56022271d7b8cb0ef557f9554c53577bad7e99))))
(k 7 12 0x9942414e49d133fcfb192e6ca17e7d10ab915e2fd72a9aacac4c519406821727f99655afe670305fc0446ae41d65a46ca95f9f69e2fc892e612ef057a7da613e9921c4fc257e4c4b31673317e991a6a7808206c14c57e6991aa704492e9f5fc257335))
(br 66
(k 7 10 0x8c9e229d13132d75fc6c1f57ef710d21a7b212b35f8b3435a6b1059ac4fa4acb3059cbda65fc0c7ba36ef538d33be12b91722aab1848b97b8f74249b2367bae51a3dc3fdee830fa3dc7ba5dfeb112325cb33ca3625cb37bae6321464bc4cff12f3e83ecdd1320dfe09f51a241ac6797acdae9912e3dc43cbd4e47d2f51ae5a6d1)
(br 104
(k 7 11 0x35cbb4c9e73118e51936c10a32ee6249cbb60aac6098e3990d5dc8c7ba265c821d82bb5584cbfc979fe8735cb907fd2c732ee622645daad825569cd4558a925c3cd522e4d75593e263fc79ae5ee34c3ccd360b5d462ac9709769a64206d75187fa4ef355b050e650f27b88dc4c873dd522266bb4c8990eab608399ef3126cd3137230ef4da5d6275)
(k 7 13 0x3a94e15e773ec342ac5f9f46d988658ca022065d95e409f49a8da8ca2501778849328ca258e1dc32a643b9f61ac10d78088722ad74c51217f014c88aa445da1cd753848d122c59635d31113a39af0d2824c69f555f9d446d7f153eaa42fe2a455522a4f725c2c646af7785fcd4a940e664d6122a454cacef1ae988d38ac0d4eb9))))))))
(br 121
(br 142
(br 90
(br 104
(br 81
(k 7 11 0x40c049b9de296a6a4a4f9fc244688d1f612970d780853a57272564b8d70d795a024ad0b9b9f49f3f84b04778832244de567d8485d0fac10891f66f3f80a944ec52c2e7e2267d5d81f49e4f83e93e7ea8c269707)
(k 7 15 0x156499434b849fe1a484d2d122a34b838ab6094a109529833d09b91a0e3fd83210a6b954ab139c9c7783fc9c2c54a4ad3760a467384889304a580c6c478ff2349b918849377fc85134488f29c4b47da5a7e0ebb1178484f0d23be5626c9f091124d8faff90878cfe261362ec9b38bfc359763fd3f4dc256297))
(br 114
(k 6 10 0x479fe4d9c428e0e41e4a7d0713ebd45293d7f81fc7d4f9033d83a841ccf59087d7bb2c2647ba95422c427ea33ebfdeac10bb52c50a8c4dbde0e1fe2349ea33dd82c5)
(br 119
(k 6 10 0xf526e7f210a11024f9f962af22622b1357946c514244d3da093f908a0c4c07d9bbfe7f217a829542b114228492a327d5187d9ea0483c86121e4a326f211424482ea5c4ba8cfa52a0602bb)
(k 7 11 0x3ec642ae4e8dbd444d2e232a57bb2c899eec50891194ddfe9ea84e628c973e88fa26892027d226a152aec1c507519ee0f547839c64f50e73d5098a294971b4fb1720e26eff26c409372e9f6022462866eff7ac85769f))))
(br 120
(k 7 11 0x2cc50972c72625194f47d3f89b449d089a027520333494a79ee2173f0daf74887bb2d5e991314de1717638b312e652272512e8d07f9f91b4fcda4b9d5a2ad01aca140aee2e44d0b24b272273f3dc2857628d1385c5d8e0979fc4c9394f8da8c564e946cfe49d3744d8e14f8dc5ca7c9d1f51c2da2a5)
(br 85
(br 104
(k 7 14 0x12eff11f3bd771327e8f9dea31661b5764fc1d435a35419f93f2cd233c91396c04167233cbf4468e912b7fc8ceb094bab4848a3858bb172977fb942cd0e12746b047ea12895188922e8f9fe875db141761280901ac9199e852dfe8744c45e12e94b90142493c644ae1280cb546a5)
(k 7 11 0xa15d90199a5a4cd272b620d82f78ca945d8a5232c17bb14909152b3095192113d84b155e3d489a42ad102c50ee62a7a89a9576ef10962849dea9d4b81fe12c57bacc4ad235797618a7aa4b0b14262c264e1d262c262e14aa112121ca3508a35c8a774b04184812f874c5c51a6582c57f860967274cd2b1727493162bfdeee5))
(br 80
(br 140
(k 7 11 0x639a28d0bb779a2751337796663a14226ef45d76a593745d8e29cc71771793bd44f883a058e08d3fa3e7fb05a2c5212999664cdde32c65c9c3c96289aee2e1627489cba4ff270b13a612976889ea2717163096389f2cc45d961ce56c77ba94528a7425278384795f2711e4f95f07a58c125a0bba09d6722be97075191749d0b053aee72968bb938a52be9707749271833329c3e94f0745deee5)
(br 145
(br 104
(k 5 8 0xa512731c74a5d4a10f5962c2458a26fd12b26ee984893a5cc72ee0e27ea5a5c235363eaedfee5)
(k 7 10 0x3dc3c9d27bcd4176ff7ac843d582b3058a66cb57a36ef22a10e2bc874cab48a887a7a66a5809312623de029914f3bd0e32d5f417e8cb257212c41ce56f70454fe5b2ed5ae984b1c7e9271834b15b53dd27d03ecf4c5a09d299838504fa4cb041c49b87fa48ed321333d3a4fabb7f8ac92121d32256af3fd63490cb6383ea7d7629eaf96ccb14abb3fba612e5))
(br 155
(br 114
(k 7 13 0x4cd25410e95292e25c9f29865a5c74acc9e9d2a53fc249c8b30d13fa94c1938c18d89cb054634562122c127e9612e16652d75593fc9dd30b18e26c74c2d820e935b1c74aed3e16290b1c1f682bb7792124f3d27649e1629576e93fc1c518da5284ae4e73296a3609271a34b4b84c90273132468e9969b4264813ea5c4b93246b043a67296a9576ff)
(br 122
(k 5 7 0x1171637fc85769f04fdff215dbbc20602898b144d2149e822ec5dc845dc6e2ec7)
(k 7 12 0x3a60e59c9cfe0eb094bb444b8839fc9768aec23687808749fd3584b1c56868a8cc14684cb1c4492ed12ccca3bc1df4143b1c4389758a26d13a8ef31cb342bf477860ba64e13b4ac598e70b74b44fe3bc196e984b452e1018b9d29f3bd76226992668d8914385dcfe27010fe58865a1d230963a94182996391328c7f87fa669244e82c1688639a3070d13fa9451a7a3fca368b0612c5)))
(br 82
(k 6 9 0x49d1f24f07068b960e29cf34b047d7c83d2d8e3fd764bac48b917639a3131667293912b2d9cd8ef7)
(br 88
(k 4 5 0x1fa753d42ee2e539a2e5)
(br 64
(k 5 9 0x554aaa7440445513a7bbcfa8bbd44b9a214e2eeb70774b94899ee44e2a3460ec5)
(k 7 12 0x1213e9138bbd41f48705dc5e9e9f8e99394c53d0e7f63ab477909638ef8388752d1360b147f91783982283273fc98c1e9641cc1908a0c1dee3fca0a2f0774b9444ce9638d11d2c7454779a2c51d2e5838bb1ee3dce9579769f15e21c249ccde13f7ac84fac7345121eb131caf7039c5d09639a2e936862b1c578d1839fe3fe422830774b95828d)))))))
(br 75
(br 140
(k 7 9 0x3bc93b1cd118e202c7939278bbd4408712059645d413443de3e28cf73ea0572172599f483b451760b947283eaed337793312b35c2492a128f11e779f58e2e493a26749eecb8b826e4ec14b4e509b32d0e1f5465892b26ccb74c25a2a5)
(br 150
(k 7 10 0x59bd4e51eab10b30fa93b1c44d8e4fd97177aa74608cb7aa02a51215d8f5074d8ceb090a53c8e92a72134c04a5a2674a4429612b163ab422674901349626556858c1dca1ac658a31accb838a3778a395c2489c054ad1)
(k 7 11 0x1eab3021ecf0199bbc7e89fcae1205faf8e90fb019fab57622674cfd96c7172172c13e93292858ae42833f65ba612e513f898809fa791137ea033f0a29d4f25151b0956899a7f0116274c254a29693c1c1aca4a8674a7a9b9f87d1ae965dbfdcad1)))
(br 70
(br 140
(k 7 11 0xcb9397632deea515e212999854610951b15762943a4c26b26dee9f04ee1299a9576ef1ee7ea668b8205125ca94748a3216af60b1612c71963a4f72967b94174c1d8a3a54a2bc7ba6d82e5011796a130751ba45d95f47d46c1628296a383ba441d1f51b05ca107a5a8c28e12c729a1ac95a8d82424e574c9d4ad1)
(k 7 9 0x2033d3a45dc84398d64dbdc609ea748ff41c3fba4f762b9422acb57bbc314e98387bcc5fa484b15244ace68aae495b14398ad2dba612c7080a6c60936ff2024f9df1b39816dd3090ef4fe26fd63858a26fd3144db9576d1))
(k 6 8 0x588c760bd47ba6247c7d83826e3e57a0582e510245c8148884902c74488160b147284fc1da245cef2be660e960b946094627695ba4fed1938cb27c60b95eea5)))))))
(br 88
(br 126
(k 7 12 0x394ef172263093eb1c09b8dbbcff9894584b449288f24e77ace122264b612c756972515254b41373f262ff91c25a2970e53d682948a6ad825ca51b612c7344e5968af3bc77c4c7b8c73955e7fc2646a1092c4d8ef104ad4a3ec94235ea256a152c258e29c9714e31d064252ef521253a8451883639767d778bb25c91877c269a3dc418d6977fa15a319)
(br 122
(k 7 10 0x11b31c8491796a947798e7d10925b17528af10972aee468d042a7d761debb1194b62e1ce12c752966a10c742e4a047b1e5b0b12d56aee2e45c2763224e8f0834787111aad2fcfe5ac70a6ced2b8cbbe12970394e28d08f4f95285152779f576242ef39582b5)
(k 7 11 0x3443a53e20e730be16c7347c9c23e0ebb13647a5da3090a2b1cd196827c8f63c1de215242da2e907d778a526c52a3c51b5da3095ac9448d312bcb942c5044bc5d5a5c850c8c50aecb515a9768bfe424f4aed054d1a20f25f27cff568388d60e65f63ab42f9457fb451a18ead3fcaf50c8c749424f44d89f23ce74d68ad612e5)))
(br 82
(br 133
(k 7 12 0xe992b446894216b093a64a146d107f93ba5ca49c779ca63a84b57a8a326a93a5289a85fb371313d62e31c4dd8eef849a20af77c24d1a5877b04c50b584b45463d44baa414262c245792ef560bbc4793f569374fd1750b1c63a7e80b46272d051bbcc7848d18d8c13447793b35da34b44e5a23f1b1a32d948d122aef16a0811f582ef849a2a33a69b191023f489c5d8e18e51cb5a2f1)
(br 79
(br 123
(k 6 8 0x1252127ec8c20c80a4a6b26e132d09fc1d1792bc4284e62bca69cd068d87ecc4106c59ac2468bfcd610ad116a62cd53719)
(k 7 12 0x1ca92c242bd965dc54638c765bf431d961598aa85015d87f1ea6296a22f152e28c917424feff50aec689194dd42c71334b5199888bd5d3f29a9acce023fc3fe2e8cc254222f0968a5cd73d046d2b1f612d15a8b520c345065ac6c22eb9638616288b917a6c25a26b10962aee324d4d147d0745de2a31096588488bc25a3193c54632d5e12384b9576e9))
(br 70
(br 148
(k 7 11 0x7a9f4b514689891c6c99c65fa29dea1432d84bbc454fa48c509772d84b1c3de32455095690928dea74b94424f596a3278862c251523274b9444ce948942f53c6cb1708f29e4e2269e947093c58a425cad1)
(br 154
(k 7 10 0x12d8bbd47fc649694e2062e98a331514efd16a455de2a4818b9a3011767288c93d8094228502bb18ac17787bcaca325a306326b2625698a50aed8e14645c3fc9dd2e5077944616092d5187bc642e9d3373fb15a309)
(k 6 9 0x7d98a7afd404689ca1a2b58da2e1d2e591868a8cf796c2446cbb63884bd49e946fd77893b1496a12f53de2e3bcf71eec568c64305de638ef394c74389b102890c78c9f4c5518a9395d315)))
(br 52
(br 178
(k 6 10 0xef22e84b94d115a809a32d0ef212e53464618b09404d196aac63a2e779ca3bc425eb173952228cf74d6024b4e568c6407f0da839e8839692d3ec25a2b515218b2d3f58e4b5a2f1)
(k 7 12 0x8aad4f10d122ae5569014567a3944bbbdfb230ef212e53455a0d15ac25199e83cc8c77c64f17eca43bce53456a3dcef3463278d347e8a6c9e124542edde68c25130c756a0244cf768a5e5a494e9146f513d07d4bcb612d15a93d4b4659eefd1333de7a3465b3521225b17424b534546345d2314d17bd363222b4d2272d3f5e353))
(k 7 12 0x1ea7ea4b3722af10fd18e54bd6268a8c72cc409822acc150bbc4b8c593b46132d21224f09509155a884a8c80bde5a2663a64f151ef17788ff1fa2ecc784cf4e90ab3b8f1304d1112511065aa04d647d171a240c9cdea31faf78cd3416a608d155c9e122c280cb4f18a8849fb37212809a32d8984b626ef47c2056a849a2ff2267fbde3335)))))
(br 70
(br 160
(br 122
(k 7 10 0x1133a4908659fdd2e513f749212167fba5ca485132271510e89d2ddeaf2128a9157791572a8c2273f8b92177a5c8fa2e51899908a3099508974555b21729150972262e8fa8c8ac842b72d448969b62a2b52f1377aec3a49fc4d5a13f74c9d0b2165dc5c52cbb9fc4c89c554249ca6c24fd0af93c5632c7)
(br 114
(k 7 10 0x1073dc83907749ee455191faf748c9c1f5ee8a88aa8c3054256c8493ba6161f43e87d518cb7b93174c6432cfa2b68b2183abc07d60a84e91375d8970d23eaee0ed1908a12b4988fa51b162aff08c9198aa8d421494bc855a0fe8ca85d220e77a1ca312330ba58b09)
(br 126
(k 7 12 0x1ee4c52b4fe26a907d608c18d8ff8a8c1848409f4284a998aee26ef0ad2853137915464fa0af98a8498ab43be323bd3f8a9f626232892b444eaa3066aa184b1c1ee9b35e360f7a2c9c60b5c48d2b7bbfe320d66b8a7abea597693b04aa3fc8dbbc54cfe633503fccb7935860c6477a7f233e9ae4fcff3bc2aeef12e659363ecfef26b98d1626d1)
(k 7 11 0x1133fc68889b44fb01056aeddf09068cc5ee938d111396c2c1ae89b451796c1de22365da7e91cd4465825bd1b2ee46177070d2308dac19e9272ee5ac7262839131472d1573d60bbe12c50ef27ca93e8bb1763fc8db5c579ae2edff3551a7c89855c4d760da872133d44d5e51bbc2650e2bc8cc25461f428cfac126626c76293d484908cb24243aee26a927a28a93abe421de35c2d2189b1d5b15))))
(br 148
(br 122
(k 6 7 0x3a4b59f9b474a32424b5a5c548d8992d5095787fc8490b9490a26a95dc8c5a8c73be122b4b932e2e97)
(k 7 13 0x4fe4e5d93744d2ed107bc4da2e912d899d2909214f9210f1a7c4d52152ad3a56b151a299a4e1ae89c5c988e944e0ed1788c73be2a28cef27a96a46c700ec4f51cdd829192320ea344e5a4fca592b9bb067ad184b14485193a52785862c55fe2aa98ab491b1425e6e48646d184b947292d2c298c8cf1568c73bd0b137639df09455424244258f235c8e53bc72a9e32fd))
(br 154
(br 122
(k 6 11 0x4851b53c5da7e8dc5c3bca3484e9988d79f92f091092a280c4ce9485122a2909d3174bcb4177218b877cc49784c64808bb5392746c13e72a6642bb8b9213a61323)
(br 132
(br 145
(k 6 8 0x31c35da2b518e3fc9fc4c959314dbdda2fd15a15a4ddff216889731dd2e51fe748398851cd36f74f89316c2d9ccbb6389b31c7faeca79fe18ee94f9cda2c5)
(k 7 11 0x314c112e0e6a360b44688c18d8c789856a5dca49d1b0bb49d573108726c21d76ab24e8ba8da21cd8ec162cdc3456a1a2b53167e16ad14b8d112725da2b50c7519d217693a7ed131e26c5608e94062b2d040b04d15a9157286898e4dd3e27d0a74cc463b058b19))
(k 7 11 0xff3143458af123226eab26e98aedfee50ab011fe2422e4af27e0323569176289f1d2695ac541fe89b051548d4235c34c4e0248c9f2a4c70875da9e6229d7242c3c5721e2a36bc6c285824fcff988979689b13f4b98eb927f3718e3dc63d45328791c4da2fd)))
(k 0 0 0x0))))
(br 76
(br 160
(br 90
(k 6 8 0x9f1af2509f18aef9e9134249f2a55b15107579fe3a44eb148385d4bab612e5090aed3e1771315e5dc84a37790b27e91c25caf5)
(br 120
(k 5 10 0xd131e2641d1709745d3f6898f134864a08757b1e2aad)
(k 7 11 0x32d3af50d13eb94848e568915424f5658c70c745d0e114fae55dab4918d126ec78989f2cc8990ec78a915039c258e7788d87389cc5a2fd6283ea17273fc2ee7b153f42bcbb08a97569fa25d071d3233fc25ca0519f48aa26fd779cac106d2467d7286d22a74a427d4faedeaa10bb2cc7eb455a08abfd46ef03fc4dfad12cd8a454af3d47a8c52b62aff15a62c25caab)))
(br 154
(k 7 10 0xf53f477c24939470b10972844d766d2b5ea46d1327c51a270b7ea8427f2174a021ca4fcfcc1848ef3fe2ab527a24f0156901344849eaa17e83d4c584a7480ab4809a2fd34872976ff0cb56c245dbd415f15569097e874aedeaa10bb7fa12b54fc8c35dfaf1)
(k 7 11 0x3142b612e512ef50a185bf44555a2b4c53d4a17e8c53948a9093fdca454e5b2ab4fd34884b94f5090ab62a7e9eaa14fc8c3d55227b0945490bd53e2133d246ad72ad418f130af548af6393f15569faf1)))
(br 148
(br 58
(k 7 13 0x10908993e85cb58e7d50bd4688d1548ab5cb94608855590b45cd1789093d4306132d212fd50b143dcfa1fa7ad04c231c9f849090c3414865a688a0a2e3ea1291c54849eefd089c86828b8c71fcd784bd5422ecb309784b455615ec715e6ba7cd178ab428cfa6b95221325688ff425ca22aff18a68c253eb5)
(k 7 10 0xa12e425cfa5c8505de46d3e3be167d50bd41f4a093e3f632972ad721f4e934442e3242d56b960b941f55e45cd1789561fb411eb1734542c50d13153e3495e455ae3fc51c54fa27aa124a9e85da7e5ad1848971ac4b93e5d28deab5))
(k 7 12 0x304a10ab5c891b4459a470950bf4608ab11736a5d7222b094b491bf4579fe3f5727a9214f4e9849b542e50ab3c64a44c4bc26024254212384a85ca26cb3060967272be8285aaca17aa7445dea282ab8a9133fc7fae4f58c90b78b14454c13161680862c55fe455016b8608449a250c9c51bbe163453e73182af35e12b5)))))))
(br 127
(br 142
(br 104
(br 90
(br 88
(k 6 9 0x970cb6995f52cd3818714b85da072997845d26d325cbb83dd42be96698972945dc5c4787b4b90d4d9d5cb39)
(k 7 12 0x60d36964b9367d15625e9a89030526ab97a724269a0935697c4b9c696751363055634cbb52e0e424558ab38d2c52d3d389de9ba6a3483898c8c9ea634ba688f15ea5a4c9ba96632469ba974d4a422a81296964991aab979744550355894c560e435170974094aab9cc4c34d033d90345556224c10eeab29c71a589326c5693675080a051e4991a4daae5e304ad45e0e79))
(br 105
(br 82
(k 6 11 0x831ac359f481d0c4e4f645d5665854d3fa6d2ca1a7eab32cd73d14b358876586b1fd0355cbc439394bac498a8313)
(br 114
(k 6 10 0x24497025d0f39296fd3a91aa1035c87214bc398f34b838ab27a18e966b4b9072932f17635cf49ea6e21c6ba4d2cda991321ec6b4b87925ca1264da25d1ab1)
(k 7 13 0x27eab1321dc6bcfd57351311af3f559942c66e1633744e8244d2fa49d42c4993c9232528bc1d1a0e64ba34a19e66a1e493244972428d2c50111a1ad134cbf4ca1133f8f236cfc469272314b4992f47844c9e8b9cc6d5081a49e7346880a3cf307080d35079087b1cd623f626973a9214bc4bc4c15721aa90744e822ac9727cf2690ba11f36a84d625ebb2ad0b3ca662aad)))
(br 140
(k 6 10 0x2ad82589d444c40ba52e060d2d133a8bafd50843a5e89b04e946b14a594b4194b5584dd0f4b14b2ae6ee94b81fe9b092bc97956c10633f8a98c6835795b4ac9b4bba64e0ff3d2c606a5)
(br 145
(br 75
(br 114
(k 6 10 0x838bf5b1d2a9c9c9e846d364214a2fd253774cfc1d89c9d33d4c52b418a11fb2b27eb630450ce4595211c4eae920e74a8699a48a51f5734b)
(k 7 11 0x3bd4b2c45e67f130ca3066a9fba47e8fd3a68a8a8fd4544392b35a64a6a26a59453f6b2755791514d34a8aa59567584835945455769913644c4dba68a50caa9d34d349d43f4e946879349213a4eaab9fab44fcaf9e96289844cfac1296959570974a949e88708d359c6964260e235154869a3bd4b44dfa3f5212429994993b045291b09156287453f4ea16c5f4ccfdd2c5))
(k 7 9 0xea52b044d8809ac74a6d828d13250d8a1326b21cb17294b2c5090ef3599743528991023aa8450d42c51124190143a9556af13f2655a0ea9b20c7b07330476c5102264fa102589b506e5508a6c249f8f260a12c51322ae5e0e27321c90a6e9ae514e89899589315556f2aa3b0fa4f43bf51abb))
(br 85
(br 160
(k 7 10 0x5d8874bcd474d548a88f94393c54fe4fc34c55760d27529e791fa74cfd2ead13da18af08d4bccdd24cd270fe4bd2dfac52262be7a8083babdd2a50a19e6969085d0a5264912ed367a041d2ca1ce54aaf2ec5293f46a5dd2e5)
(k 7 10 0x8aab450b94c52945083f8ee89629013a4a1a8474d554aaf07f4c922438792858a20ca17287ea241c50ec146aec5c92121ce91323ad54749323a9e55a2b474a04996286544ce952872d2c72d344fd4b98bf42c98a44884cae962b4899fba51a97))
(k 7 11 0x1d4a51d2e5126485363a616c10f242d0e0daad182e50c685a95d22b5967f075368893058a1626d305ca1d2632132b1070b10652d2739b2d4aaf0fd629ca3f47294ae99580f2634fe8a7531460a94e54da5c1cc8a9b44c89b3aa5d5a4bc89bf58a132589b49713246b05cabb))))))
(br 114
(br 105
(br 92
(k 6 8 0x7b3a94aa1244294b198850ce67a4c442a9b3d0a59ed0d571716250d22508b1428a5d0cea1573d52c24a08a13a8974094a175392967a28ca5a96627d)
(k 7 12 0x2d4a505f1c4fa4256217e812c44e50258a0c5191e715ac343f6822974152932146830e28f2fd6af50a52c66229414b4f9ca827512e5290a873e8ab27aa6a870d1fa48446d669b49848a51d4368f67594a3ad356a4f4bb3ac9e9768313d75cde2e1ac9ca5ebb14aab06b4b8a3a0a42f512e1c43b215d65293d1e4a1a5eb136d2532a1))
(br 95
(br 117
(k 6 7 0x30474a743aa82a118a508a1a692b0e64bcddd3090c12c61a0e6872ad424dd2774a9c11e75075a59f6621434d868949c4c14bc1c52e47d358ab5)
(k 7 11 0x4f442cc499a46f71177bd6c48d3a518da142f70b5a6a8cf60f740ceaa10e6a70a139a06a360909127749297e9f4608c52869ab54bcac8a8a72d45396a5f4560614e4fcc45a9b5ee12275234b545546126b50e6a70ea489021ad1aa3609294ac5097341206958c7092721ea62a047a9c4a1a6ad52f4b0a798881628915c94240cf729d82ab))
(br 90
(br 98
(k 7 9 0x1234c44cbacc11313893760a8c52d46908bb8b94b1235dc84a34cc1c1c4c131a523ad322644c5372fb05572f071a58691d438a354626c7120dee3bc2ca0c38907234dc3b93d4c5433ace225d3141d2cbb4d)
(k 7 10 0x14b2972f05d308d33916220441a647d0be4b8753e8b1759c6970d14a4ca9af51314f62e4c8632665e1313a932a321ab19c81cd3d408eaa3a6a8429c9b3e83e92918ce22054f4b8684dcdc4d9c440a9deac1))
(br 85
(k 7 11 0x53ba42bcda5352f26ee97584c9029ccf52f3a54aa10a77a8a7749370f53a66f17115146f59ba643dce952a9d42c110a2054a28428cf7988a574c5c1fd4aa760ae44c50a508e929b3146941059a0a5b4d102308812e52ee98b825ceb46ba6121467bd34e912e3bdd74310625cbb2f9df230bb2f851921749ddd64b89b1765f60cdd32c5)
(br 80
(br 155
(k 7 11 0x1174b88bd35d6063a590e9724639bad32c512f3a4c61f50e45d1a4cd173a843946f51364393f49c5792f4b314d6519d7494cb047493123ee93ea12424979d2a521253a04c608151d35398b83187936cf436a82acba490831bae923aca09f5d37b20e97b1532bb)
(k 7 10 0xb9182e9183310fd4e4c13a4ea4c54f439f460976a727274c5c2edd29e8c12ed391eefd988988e9a0a947b941749d460a1cfa29b49176e9848eb21c588e9418589d37ba4aec608f721d2e524ef75b153323))
(k 6 10 0x1313a5827d264a689d1829b43874bacbb4cb145c8e9204751d3090f23dd4b0ca2faec9bbacc64846b2ed3e99628c1075205827e88d205d2c514fa5ae411b4d6288d204c174c5e5a97))))))
(br 79
(br 76
(k 7 11 0x1d236cfdea62aec970a6c841f642e93dd8a0d6eb2ec4b86b5d9eec546835abc4849c9d33f7aaecc550c8c4d8919cd4225c97aec12f4b38a8cf762ad418a892171551851c2c316663149a9a6966b4b8632b4b575afc3ac36bf542808bf1fab14841fe2acb3ad5a32dead3)
(br 139
(k 6 11 0x28cf72ec4accb418a6a427bb14e94bcb440cf7418a112b7b9d2c54bc6411ac50b152a84b55dcdc4b896a5cf68194d085a6cad5b7bafc1f4a121a714056a52931404b1569762b5d610aad29596d3)
(br 148
(k 7 12 0x2e4ad0c54b84dd774f0f540a434150862a8c2b4c5a587b99a5ca5bdceb5f9f406942afc86b4d5a27aa1528bf62c24214f5176a550875a157ea702067ef514369a3271818ad4f4c53d6421767591934cf685a0442a72b12961eceb699c61ab5)
(br 58
(k 7 12 0xb910169ab4c513340c5fd750d98a0217e69ab4c59089734cf72fc4b97e591a64b9425fa0462c86820f55da843a58a97027ab64251962d312e1fb333acce2b5a60d6973ad3abfb89f46283dce948b152e079a1ab5a625ca10f756b4e9b0907b38a021c501a1828ce2bb83869c36720e319284ad314988f728ce228d0250c369ab5)
(k 6 10 0x851e5a62157ead0f55fa74c518a4b9a6274c55fd342b4c23dcbf388c508362bdc758e2bfa6ad44b942698612856a25c30b4cb51d25a8f753880cbcf799a86e2a5)))))
(br 119
(br 93
(k 7 10 0x29ac5242ad242978c5408c61fb134852f96a845894d3f428e9b0952c643f51a212898f34125e89cb55a5352f6292f52aac2ad0789a5e2ae42589391214f52e272a32c5076b050a1aa3a6d4c6291eab408a6c844dd2d4dcbcc6b5)
(br 95
(k 6 10 0xa69fa971ac212ad102c54b9ec275325a84ca74b5368b54cd095062a2d51944810309a1c2d2f03286536662ac10b43849ec3a9cc4b932635688aa642ad1a4cc258a143319cc53486ce4ea4ca8d6aeb)
(k 7 10 0x264b5099272b5909633f2325ac0c4c89945c4566f095084d926b15abac75875c5d092654248c814f426eeb84c1c3ae7a90d341d48126626fd4b875a647ec2556484a6abd0329a5352e41c99536161dd56a31569783acdc5951bad6ac5)))
(br 129
(br 64
(br 140
(k 7 12 0xb156c2d5633f14a32d6a62bac5396a314b51882d4e25cc24a75d66ac114e7a841a8c538cb8b8faf75298a3042acc54188352865c5c932f8faf7296b4afd6b4d05f956a77a85f94689956c134d6b390832ad4efd)
(k 7 10 0x14aa12e429d82f527a628eb32c18cab2cb061a27ecb305ea32d3d0b213a5965bd682b50eb9a829d56c1aa93d29a609d70d5a875a647595715628506169716ac17aafc44c35cbb8acf56a44d4a13d84a957227e60ad61a47c295429914a559ae14b3941ad5ead3))
(br 54
(br 105
(k 6 7 0xb129517065d0d4b09047a954244c39d24cb569491c4a124298b2dea99262909315f8a599731978559c458b2e86b5)
(k 7 11 0x9d1fa28648b2e2aad0f750972a50f74c94b53bd45382c50aa77e860c4cf77a8284b641956a71ef170f7559970952c64a6a5e44ca0bdc8bc8486ac5961621329b24caba5c344d94a5054355932f560ad458942608539327ecd4754e8a7265090cb4cd54848998ad055a1971711aa7216244c155996997a89306096e863069b2b14d41c2c31bac2849947b2d6abf))
(k 7 11 0x7aa74295425c9eac11ea22e8d2ad3a212cb528a36294b44ca522e8d21253aad831913f98a420bb3f504a5c84b165889956f516289c6414e5b9f87506938a26ab27d2d82b50992d6ee21a992d6de314b58a84d4d24ca743e932c5212b5448754bd4d2aa992124cb1438942b57587e899628a6c356b2b21aeb212538674caad82bf1327a83abd5172653a11aab454589ec284f655b056ad3)))
(br 134
(br 59
(br 90
(k 7 12 0x13928c97a9a9fa0e6094d4bd5e304cb18283a8e134b09b2ad8252cc151ccc1c65e838a3a6883ac59609d4250250d357e0b14dc8d4b14d95afc51aad832704c9c4c1a594b51885304994e453d357eeb0a124ca6a729d408ab469132fca31d6a13a9071424e9273932d62d3)
(k 7 9 0x2bc5789975a343ad3a5089946b043051a5087f3ad32c5182284ab758c13ad4e2acc584c644e8a6cad823144ce629d0994e98ac15184c9d24ce9b6f099d55325354f27132c575afc4047529642d3539113429275599675c5d3ad3))
(br 90
(k 7 13 0x1834b4fc3d9573305f97cb63d9965587b2ad83271295897e51bac274939193352cc632cbb4c8d352cc194923296c120290cfd572f28645e7a4252123228ebf299fc1c5585d9574b388499432352d9652cd327e99a0c2ee96a7518a7314d310a69a96cb7b895c84c55fd342fdd61d73d1d660a8e96106930e29d0fa75a8441a8da739)
(k 6 10 0x2fca134c29e32c112e46884a8475a359632c2ad970911a3ad56a78c860c9c14eab60bdc9710a9abad7e32c75a847a9f5a69d1ee50e4e998971764b9424cca1c9ceb3cc8d32c5)))
(k 7 12 0x9b8ab69cf5421467baac55996d35c85dcde020cb9ec244069af78c89c9d64b851ce497a0aac559971974a944b9962fd4317ee99393f13f8ca5b4d7bbd44b9ee1d65da8496a86ab2fe2a12ef78c818556f7156eb26675899a7eaba0a3210e5caae5a9774b140bb176d38aa867a0bb3dea74d24f438c8ad90665bdc93d0dea41e02b5)))))))
(br 88
(br 114
(br 134
(k 7 11 0xea973ac9883aa0c714b87175983290ad4b9065387120cc15acb411a50c24aca64b55d945136578a15d9454c426cbf594bd6c25caf2ee8a2ec3aa5dd211b454c5fa8368c8c14e5aca6961222532b2534b39a9d82109a5a5e463a4b5043d6443ca4e6a775afc4c5293890610638ab2a12b6125a84993e56cee5f1c4087a5a1707ac93b90a2e94a0da2d3)
(br 132
(k 7 12 0x399d69d1a73d03da5ceb5f845d29429412ecf5a6b9094cf56a918b91c5a6d114248d2e25c7b3ad7e3ac8ba527b69ab49ea8a5a825d5ad115abb9185ccf44f62ead69c1c25d7e47da628a98c8d42252d35c85092f2334da2fd26a24e8bcf56a40c95a2e973ad7e10eeb22e68a5c56aee46e9)
(k 6 9 0xb542c40d7e5d8b52b652106e996c5c4c8aaa5ca14c5a2264d18f8d32464dd1f69b4616fd1a2137569239ece62e2753d0e32d22e45da6ad11769ae45d945398bb2469722ed356b460f21)))
(br 122
(k 7 10 0x8ca0ca11ee81afc469421524fbdd035fa9c25d7e176a927e46991030a93dbdc4f89f56a5d7e1aebf608f740d96091aa51acb5dc5c77820dee2960657b2e5640d3e13148583036b84fd1ea925a54ba576b5)
(br 126
(br 104
(k 7 12 0x8d12e6988fb4c568f79587321d772346cd4135556b23de624fe8a84c8d2e25da609b4b9455dc8cd30fa2ec97b2c651a750f7142bb035ab4bb43a5e463dcbb1770711e5c90e978c9310ea569764fc8c4fc7c9ba5e9dc65a685)
(k 7 11 0x2844bafc3ac64262ad698d32625097274c8e13352325f89aafdd2a926a216971d2c15f898c4d1f698c129452a9e330317e2be4627695a84bb29c5d9f632ef06d2355a48cbf34c659a7090975fa64ea2ed1926a8c90991afc247653eb4d0b0d))
(br 134
(br 90
(br 148
(k 7 10 0xaa88324e972b09f9f5d297aec40dd2d70d33925a306962ecc132e47211a60a33a9f448cfb7f5d827cfb2d182304fb4b9c93f073759834b1d7239590325aa5a46bb34dae711274fd031de72958d34f9af0b)
(k 7 13 0x20c96b4c9ca566bd7c3464e27dee4b5761dc9f6995f3dcc41d5a25da5c2ee4e32c3d8e6bf95bac3ae562bcd33ad3e6b89f25c9b20c995dc8c55d396b84093f41ce47592ebb182d72ae235d21a68525a7b9c946761094c49768a14979c5610eb7b8bb35e7e344cb84ba49f89b23dd7393a8759824be634b26684c8d324e449e569c9767312d48e563ae726935e2f35))
(k 7 12 0x46c8c919d6bf09f35e2ed30eb5f899b5da635c75848d30eb65cacd78bd942672b35d398ba133500a29d5373f425760d33f4252ed19188332c9aa5a9f1094bc8c2153e77bad7e0ea1d61210acb8ba7c1cd06246854f8919c50b498694bb45a6ad))
(k 4 6 0x175422ece29f2321d5099aa2e2ec974d552e9)))))
(br 82
(br 148
(br 114
(k 6 10 0x3a4d11ea27b415687d5c9d268a5c4c55a29d17425727492f4f4e968aacb513d4bd5a4f5a21030910b439844bd3d43b4572d3)
(br 122
(k 6 8 0x27e34d325aaa42971557a7e2eca796bbc42da611320d42d35a874cfcf7286d3a0c0c93881ba67e969ef17)
(k 7 12 0x11710681b4450c28ddf2d14268cf58b0922e314a1183130d34f85a9a72f36cc4304fb19818c52848327c5092e32d5ead11a51aedde1f4b9548ad0ab8195e69c2c40e6e5a89135cad5589f35cad69cbc35caf3ec4da3151d24254248d19958a134c74c64306327d81843ab48c91951cac8caedde2327d2e552fd)))
(br 160
(br 138
(br 137
(k 6 8 0x7ea04699b43c8bb609a67d0ab48855a5d5a3f47526496aad76ef1a64056a4c85aaec81b4cfaa91ae202af34e7a2bc3eb4d5ad1)
(br 151
(k 7 11 0x1de72c8d3b21c2edde306062163d87d35b041ad32bb7284f596af68a84548bb818bb779a2b507d1aeb9548508fa1b55acb2e6062b49ba84b97287f0ea7b1ac729ae8768b4c6b92d8093111b019f850a44bb14ead818a32edde27aa10dab92b5ca244e509135ce54069a5d1226b8e536847b950135cbb3d081d0d013fab5a2ab)
(br 158
(k 7 12 0x5c95a3ad43508fa1ec9b6bc0c2eebe4c91f31556ef0a15d95669b941754213ecb09f508fabbb08d32accb2ed324dd5a6bc5c4c93e3ac40aec6bb4e2e25c8340455aedde28428576ab29a55a2e4cb4dca25c4b90655abc569aed3689ac5d8d31a6cb81856a5c5594b58d96af7786b9f4b9548ab2845c8fad37281b52ee519655abc729aed368a1c4d8e534cfa27d7227d8aa3)
(k 7 10 0x26daf0315a1f576ef0d342d5ae51311831f819de0ba9135c57ab5a22e4d125af51a2ad14f7a8c134e627d72a1c3bce54d97227d8a102831524f9ca9734cfa224c51f42a4fa830891f66e41ad44b4a94497262aac27ca9448a9394fa0faa939572d3b39031123e972a9172e51ea5c931464fa62bbe96a3))))
(br 126
(k 6 9 0x42542e5256549de2127d4f469bd41427d5dba5cb2306d1dd3234cfa40c9712e55aedde2627d3a5531302c9f6060fabb7795319)
(k 7 10 0x13d1df0122e12e52d2b41bdda228cf71467bc5c4692ee90a3968ab9ebbe12c5176858a33dc3ea7abb8b8b910ead28c5694240cab47c508a1aad731769cf4535421f4b593850ab646e984b941471f177137784be5b0b728e907d609a71f1ee2745d9b5d20dae91d27bd349b8f765d0d6a34c25ebac13ec66060972ad4644d772d27a74c9c8ca3e3a66b0312b4050225d3e72bde2ef5)))
(br 154
(br 140
(k 7 9 0x3acbb060ba6067bbd417542609d20cb2d80ad4306565d9012034d7782858b432034d3a53f0912d40896a0501348f72ecd74051a18aa33dc25d8ae94fc5c7488d117a6a0dee27c83106d30af808856bcf62ad1)
(br 132
(k 6 10 0x1314053d04f9a280cf62a4f4a372d3434468ab4509a2e54062a27ce53de4743246fd0737296a27e2e27cd10ad4b8ad5db9646e9)
(k 7 10 0x14269c2ca70e591a5b171230a172b4d3253bf42857244da2314c11ca2ed4e48d2d99a2ea113d4b857ab53d508569ae4fcf5a6d1a48d715a45d766b8d1284ad72cdc8b8d708597ab5a2d398c548ba4e2353d2b62a046ba450bde2ee51134686b2855a1ac7293ea135e7b159185da26a7055cbe2a89ad65b01)))
(br 140
(k 7 11 0x27cbb176808bb8fa6e146bb7ebbc7788d20c609eae93de06a704fbdca130606182a377861548ef20c95bdd02b50418912053f2d0c181ba495a0220c974fbddeb1708195b7b9b5061064fa5caf34c3d9374e616870ab5789f172d769cbe2ad1)
(br 138
(k 7 12 0x34472a848095e728215ca9713eaf68c8c548a1728659eda2d325a15e83404e5508d169868b4cf626e9cb46165250146a1c284d3818a172857aacb507f1ed372e8d62b69b974fad36885d9caa1133729a2ab80cbc5c98a2e4c55596a2a49f395a611b334b602a3)
(k 6 9 0xb52070b1ca106e5939ef1714654cf78bcb42647d8f903699399193329e5afd099345ca0bb3a4f791b962f010bb7e8e90bb748e95ac7c2d5d3271461721ad433d8b93d93b4c25cbb74c8dcb09))))))
(br 76
(br 160
(br 114
(br 105
(k 6 11 0xda46a8446ab44847d688f52347d11b21424fd5087f1f48aa427913d4a515484fe6b56cdc3e82ec855a1ea3c8d6ad1f62a15b0915a4f4fb150ad1f5a32183a0c8b93d918ad1f62b01)
(br 85
(k 6 9 0x1014a411e9780c5c9e92b85c84568bb25c1ddd2eb62c24235420919e975a205d946f52f8d25d6287f1ac979e55b15)
(br 90
(k 5 8 0x14d6295a5084d97cbb74c8405d9ec1d8a136759765f20e4ba0dd30922e3a64701)
(k 7 11 0x23e93c243689741ceb568bb46c843d6429786d1f67b1514b3e8809ac7a8fa4d509aaa3e0ca369a47d74aed5a1eb4d3f47e84f8f25f4e9ac3c92213f4b3984543ab48aa3e849f58a2b490af222af54269274b14808970691f60ebb90b451a454759fcaf2ec10e97628e95dab44da2a8094b7a8e984d34315773d14b858e984bf54323))))
(br 122
(k 7 10 0x13f0bf4e92116b1569855a74b5608bf34cb52169d408b516acb142439d2bb11e5d91356b4c4889756afcdb0317640cbb33890aee7e2ed5e12e5f9f42ee2afd60bbc818858d398c0e3e32cf78b93f25d23908bb0a15d92e6b106a30cb90946d314669afe2a9f)
(br 126
(k 7 11 0xd10579a70b68c8c3053677c4d0913e17ee95494b26246c4da3450ad34616069ab5a30b919031761fc6d81a84e90e64b9ae48d311fc975db44988bb779521a7230bb43a5da2ad89cd43bc5fa7d4234cbf176ef27ca925e898d31e41a70b899ac2aa1e6ad156c548484b97715425de12e5dc4c5d94b4bc55a2c5)
(br 138
(k 7 11 0x9ea842e91b0105f91a910fa0fb3d40aedde0ba3eaeda20735096abb25c41a8c1f546bf4fb1497a7a2ad960d25d698d32630b5f8bf10f3517657c84578559e57625d7e6d7789709aa42a157b2c106cb3ca42d312e1add6bf4f88faecb52fc44d013e90620ca4a6280a34d6d3548bb0a236a46af07d1a4d69706b174d2ab05727d0b3c839cc447906691f4ba1a465a27210770b35b4da2ad)
(k 5 8 0x27c41e7a0509fe43072429712e25cbb91cd53f09)))))
(br 154
(br 105
(k 7 12 0x4fa85010d211e359cc34a0d524c50148c50a03372fc419e53e1744bed26b1e5a2ad04695b1527b095081e55b156891706b56c8c1e55b1515aeb80b9417685a7ce55089f10b4fcc55a48c9895b151ae3b95a35d1b1368bf440e6244e021969f2b642484e524690a7e9ef5)
(br 145
(br 70
(k 6 9 0x3ae566b88aa130d809dc4858a7a9d280b943f6623d4e9908693d602a90d23d5ee75839a5cf762886bad961e44bd421cd8a6b5da7c405ca86895bdc56a5ca8aedfad1)
(br 79
(k 5 8 0x3947956b441ace93dce6c506b348f57b8ad75afc4b8cb578c55da844d8a126d76b5)
(k 7 12 0x99ad475bbc5696aa918a748ad80b9425d5a2adfad10eb15a62aed0e3ad7e1ae5db14e5074aedca68ab54235c1dd96af1ca9b5a8d715a5aabc5796a9b2b87295ad11d6bf0c186ad4d3530c58a8bb868af7a8a9394d13497e176c52b4e550901266939770d5acbc142e5202345ca77398ef2a462b952e2d4ad39456b455e152ad12162b95d70b)))
(br 95
(k 6 13 0x832aa672123061af7155869fa15695a165f35ca9103aa90da5a7e628a8809a4d720582a321623477a070b43880c343d53e6b1521ad3f0b34a5c0a99bab62a27cad10260cac60d561aeb)
(k 7 11 0x89ba46292174c241a5099e92f2ee63151463c94f426a213e5da8c5d9e66260c34396122b4fd68881c4c2b6072118a56c565e314ad18ae51fad1858182c5729dca91fad14689f3444f8d127d5a84b144fe2ef509f42d2e155098a982e50e527e9e84843b05452273168bf5421215689fa7d8a1524fab663151215694250d8b094043949f84ba56b37))))
(br 148
(br 70
(k 7 13 0x3f45ac342fe06f50486aac58a9fa40d177a81fcafa5cac2fe06d7869dc1b417f555698b218a9fa48c6997e6d12e5f9a691c85ea1c44b9d628c97a5afcaa9ae3ae561ad772386a7c585315682fd5b317e890c8e1a17f61247211036ba57317aaa41764bb161ad10c51c56a14590b14e9918ad698a4b15821218689774c8da2e5)
(br 79
(k 7 9 0x1762ac53f41b5764852ef50e5688e91ca6b628f51764bb1543231423f515568f77a8971554ba2aa362afc3c9fa0f2ad72890ab4a17ab4c2125d9085fa42ad8a8c53a5ca15a36d3490a2a2ee465d7a87920c519c5232fe1ab5)
(br 133
(k 6 9 0x1a2c50ef344da54ab42d4ad81bd475a7e938c53b9272ab033ad7e2a451a045f9dd6b0d0d32046d81952fd0e962840b14d1558e95a836ab5a6e5)
(k 7 9 0xbf05fad61a7715a7a90d5a9b41eebf15ad37a90d5aaa42b4c50eee9558715a8f569b946286b21aab34dcad11fa7a9ca0fead8a856c54fd3d5424543c9433887965c343d60672cdd6a45460c3486a2a43583033ad7e1521fda2ad3f42b606f511556b95a72f))))
(br 90
(k 6 9 0xd3568a348d8a41d2374b94485d309069c7e068bbd4819de284c55197e0ad4f8d33d556431509f959ca12338cbc9f176cb748d727ce53044faed4614675bbc48d5534a6240a0c75b2d7f0d)
(br 105
(k 6 10 0x4f523556429f035c051aa90d6d111f10ea4c55a2fd206f511f5091f688ad8485190ea13462a10e51c5435c8e022aa7594936a842ec9d9cc97468dad107f20c8d35ab642e5)
(br 95
(k 6 10 0x6094246d14083214053a3050142d5429241c7e061d450a161afd0a919c9756c5407785c0dfa24409f9999eab218a8eb0f7419df4b86b141831551a4e22a6710b9cb060643480c8deef5)
(br 145
(br 70
(k 6 10 0xfd1d21766b21e8a3450a1af3f3443993ebb62c34869fa7bbd4aa8a95d98212f9faa60231643150d62ecd1439d284a2a28ac50f7399451cc9b1a5760d26b4bb4642e5)
(k 7 10 0x1a2fd15b150848d2bb56b943e87ecc52122b142b4e5688bb0e6455213e9ad8a9f090a7ce562c2c15a72a026b8a8af2ee1a0e5579ac629a3213a616ab18a2edea4f4e921dca1cb213a4ae3442b55e5dc342bcd643b965e1eaef3442167e688e97e95a36b96162bc39aec7a9ca2ec97629ac72ba53ea1))
(k 5 7 0x212e522ef5212344315a2425caa18fbf4234d63154611a85a1ca31ca68cbd4315))))))))
(br 70
(br 148
(br 114
(k 7 12 0x21aa71ea2fe627d25e48c389de4f908558ab8ac0c45ca798bdc184d63da5d7e1c49125e1ac8b9ed7e90985a6ad0e9a0848a5e468484b946bf11551cbc96a46e93eb147498a30852c9ebf2bc98a1a74a6cfac115a6290b29b177a9210fa29cb2811ee0bf4b34d46979c41e6963e8e2c18685fcdca71843e8a595b4bd45ea989c40fb0dada6ec174ad42468784838bdc4bba49089774c8c48487adb4e1ad1)
(br 104
(k 5 8 0x10327b0904255a972123050962aee461c5132665564e81ba41274b958c1aabdd6a196ad35da70d)
(br 90
(k 7 12 0x5d9c53ec51520c13ec0e321766bc0c408e29f62898aa55b15062c853ee90bb8b8a69d26d8186bc5d034096122e2fcf7818f795cc5522a52f3a642f515a3de9a6b8bb0ee4fd54a5a472b908d71ae771762ee569f3890327c3eaecb08759a4af629612662a95e7bd34b2314a33dce32b0bb28cd3b0b5d0235d830d)
(br 98
(k 6 8 0xd758c2ec48a5deb410ee25d024fc644bc8c3b8ab2fdde48c5192ebf4fc2424259778e957425a713a52f214f92b12ef518248c55027d)
(k 7 11 0xbb0bf53aa45f9a69f1a625cd35f84bafcd39085f9af614c45fa967d17e5da9d5315142568ad2e4ef1df0d848a90a186850c35194c5527513146606778d786c54fa4348ca1a652321ef232fd5a5c8bf50a14b19ae5dc554efd1215689f1769f9eea9a79633dcd732c50952bb8b85fc0c3693ef728c65aa454aed4ef5)))))
(br 160
(br 114
(br 139
(k 6 9 0x10115b0918a1cd5b150d38aa12404a1315462ecd190c1c7a9426290112e8f5f9ee23ed190d3428d8a34642c123e12ec57aa021cca325c30b1612e9)
(br 85
(k 5 9 0x1210e929a7ec9c5f9d323509234855a48c48cc2e962c24808c52b6122b54f15)
(br 67
(k 6 8 0x7e8d180c8d1f14b98a0e2fe3e284c529280ab4e991c2474a9a284c53460f211013e94d5098a1767d2a55a26e779f58315)
(k 7 11 0x48d1f1465f9d30915a60c5474c848f850afce98487aafe2a424c1182e90d33fab4c50d2d190d3474a3e2fe2a404d12028aa42ad30484bf490a3e31612e99d87aa032347c53c541cd5a7498a1a5a3210bf4854274c269a512027aa9a485823d4d17e85192e2b69b30b1490b0490b45d275))))
(br 126
(k 7 9 0x465151d42ac36cc6260a79aa862a1827d8cc0c91a2a28caf0f589aed42284409f582ef13589a2a21d4e23275454faa91079188713395aac6990e34c2a8cebb55cd6260873b21cab27e3c94b6092b7b9d632d1)
(br 122
(k 6 9 0x7bd347508722aab5354e20451102ab5ac0c9595a9f94644d21196a6c555e5357627eb581bbc9f9013a64e1d2a6cad0129a4add24fd2e9f7ba0627c4f9159ed357717)
(k 7 11 0xad3a442c752ad5277c044853e13ef7485a24845192e25e565dc5c5585dc860e60bbe12c50a96b89f2a4fa22e7d808bb117489170d23ed3434aad76ef29a28c34aee2e9f629494841f6434d17e909d425d7e90c5c5f881a434b47e764bd2111ebfa68a74393512121cb534d771f8baa55b15))))
(br 104
(k 7 12 0x12e5d9d30914580a12d302fa5e60c9c60cccf24cc11283aaa5727748cb20c9b7bad4136f78c891c9cf786826c874b8438e64dc8def430fe48ce64bba612c5131698a6c5e469b8d306b568aa286ad34c8e0210f4d0ab4bba612e5055b053f89855983099389fc4d2e098b5d4227f3156c4da6394f70931e4735693ed313721d5a4ad72971518990943aee46fd)
(br 90
(k 7 11 0x3144dd8a296609a6d798c544855a0e260d0d8b090d76088113e8b9a4e227c8162c64a69ae27d5a14f09314a6a25020d23dd972b13e4daecd7388c5146d760c3413f09a88394a309988ad18a9f18ae5908e560ba4549022b2751833b45eae28c8ca2ef7a18af15eab979315644fc25d301)
(br 83
(k 6 9 0x1030fd27d014e92b4055256b2c5582acce697b854ab490a0274b95d63ad46bf1fa728551a48754843aa55abb)
(br 139
(br 48
(k 5 9 0x2fc699d69f15a29aa11a6ad30602305d2e5176f50bb779021d298aadca0d6691464b2ed3ec5)
(k 7 13 0x232a130472c85014c4629830905d9c58a54942f51014b9a6b92022ed824fc7930501a187bc045dc869a13f54bd43ca7ee574944435014e896bd552304a17282ee062ee7f370f5909432d0e635e7e3c977234fd64628e62aa12315134fdea5ca04809ae12e9f568f749c1ae9d8cc0c972edea1eb4d304e912e5dc643f92f236285da845dab490a46c512362b049bba5ca53))
(k 7 13 0x11315a72c5474aaa629cb21069548d34f875afcd372c0480901608698ea9f568773bc27e6235d8343098a473b4fba58a08aa42d30f6bf17e21cbfaac8e9aa11314057e40642ad262c51210614bc8d8ae9728778ef2e4a33124e1d3372e646a1305fb09)))))))
(br 148
(br 58
(br 90
(k 7 11 0x48546c54f9d32d02fce29f0c13ec0e324c454a427d5085fcc45fa7c35e2698aa55a14b3ecdc3ec4c24c9f3e975a3151a274b94689211d2d1498e92fd2e394e91e490942bf3d85f32c344be1a6d165d3452d26519372111e1dd36519c65e52c81284d10a3b6c84395ee74946714f838c843acaa3ea845197f3109b27f0374b46170d)
(k 7 13 0x45572e50ef2a49f8aab45088f2855a152628ab5cb948a8bb25deaada085fb143dd7e69ab53f170d3728912ac4fa1a435faa16284b90b50bbc69a7d5b09072b152e2a44fbd5422b4c51464351721a9f296ef4b9d72d1522b4a97abdcc113e22aa35c93143552e55f9f4899132262be5f37508a12ec9755849cbc50c4da624e9fa129719689b4e1a2b42855e8cc358a43412341a6a1aab17286b4dcad1))
(br 90
(k 7 11 0x629a240c4fb143060719226d13ec54e50bf22f3f2969fa4e7bc8c9f8e527e465d9e8729765a4ac4193e6bc0c6b93f1722e85b969af51829c8f72869cafeee14e7b2eccb196939793e25c658e27b27d0b9a8c52844b8bb4f89fa59c495976cb0cb29c83959ca20d3ef709727d0b419961cc6753afc0870b4192f53a8e9b0d)
(k 7 11 0x5ca12a1040ccea15387bafc4f9aea13ebd42c25861abf3e8e9345824f4fd14335d56345364f8e94249eb452e6d13e548b0c55462fc8ba3e85cb52e7d5cb94508a125e822fca0a3296a5d3e0b94f8fd4b5ca973e874a5cab285a2c5)))
(br 90
(k 7 11 0xd2c5344688d71379f95e96a7d8a2ecd79ec542aa5a4ec049692da1919a684062b4314268d367b090c53995e216732023ad139cabc69946d7208bb27cd7304959af4d27e919d70129669869bac53b05461aec13ad7f392a8a594da8cac9f35ca59a634cd729c83518eb11229cb2c15fce4d2274c11c43ad96389a228d82808d11c53f430eb4f9766bd36130d)
(k 7 11 0x304a113e50c5c35d7242491a12d150bf445ca754896974fd12e6d5c92d212fd0e935c34e42b93d62e2fd3d17ee9849b542e520208a6917e9f868cb1aec17a850b2c8093ebf202e5142fd8487e9cc3d4ce809ae72aac4ad01759ea72afd4e9d09f8a92d2745ca84508f51d2b94b8e54ed045f92e9f8b919435a2c5))))))))
(br 76
(br 120
(br 122
(k 7 11 0x938b13a67ea913f57a3693c340da1b49f2e9d33197c0c46e5e58bbc48a02328875081dc83869a56a1034892e32d1b3f9b48d9319388724652a956826e659b66341101a090132cd425d3e3ad021c432e068dcc4e93688523d671d4eafc9782b5d34d4a480cd5525993125e8723ee924e15b31474da59afe06d3)
(br 134
(k 6 10 0x214b50c789997451462b46893a17f1556a464e4c527758639a2ad2d55f4d098a15a25a95e3bdd7351d248832bbdd615f3f49d963a425d8e3bd66369955a2fd6b1d)
(br 126
(k 6 10 0x2a43a5014891f295a6b31d2122bf9892780c0c14a439473144d422271d13744d0f315682b682a580b1c26e6a24f3124e98a27150da59a2b1d568911373144d0ad1)
(k 7 11 0x15568a9413190abceb4f8d359893a27613a412243afd17a0cc55244c989554c55e87638c71fc9babc94a82252e99bc9c74a83130afa9a4ea0cc5a2ad063a945fad662236ef0bf98a7c4c522759a6b30874868622e8fa1e62c7568bf14352b1e0222e3acd359ab4a5748598db5522649dd31515e818fe31cd3898478fed313793abdd253c3babd1f236ef51a95a31d))))
(br 105
(br 122
(br 114
(k 6 11 0x53d2728c8e90394a4a2852542535475290cb4795f419392914a568fa9289741d063ee90ad94902389154e54232c478d6ad24a7d22aa12ce832f)
(br 89
(k 6 9 0x4e52929e9fa5f3106797d044bc91aa8fd17f1d32823dd25fc9c819fa2b64f2fa0d24608479394757f2747ed20ad93d247e89d93cd683250a0c9d7f01)
(k 7 10 0x10928c4ba128aba43ac975f8424e6ad74cd44be2a5342fd5b299f89d1ae41a028d0834051aad9aaa44788f368734f92f4384de2a92cbc378cb5a436d051f271061af314266e35e4a15b2735e831f7482064e9723ac124a12c879ba3e50447ab4a0c764e6b9b57f03)))
(br 126
(br 104
(k 5 7 0x28c2ce96e921c7486d72abc39a2a4d50b1320e1e5664d51a0f2b37292f4d50ad7)
(k 7 11 0x8fc2451abcd705091e6d5285f93f3717e495d31f6bc0c3ba0e8f90e47e121695051f25528ad1359bcc42fd4256d249bba4569413ec95016bacc27e62505314491d4245794b3111d4388752d243a8af33c4d4244cb15691380b1c35ca09e4b15688fc2447e128ed254228442433c75421af29568fb370d74263e83167257490935e02e5))
(br 114
(k 7 9 0x474ad34447e128e858a7daf2523a4766e505094855a23c7d08f90ab64aeb0af9b92509f9ba4a14b4d8fc26063ad451ae75d3497a6f1508f59883a087120e7e2be6f1d83ba42b5d61d32735e4612e599f475a8c75a122bc3b9668f93ba68242490bac48dd290b5e9b01)
(k 6 9 0xd781ba50107959859afe02ad24a31c9f0792457eb31024fad6023acd112249d1eb308f5993f68a95d31d11d528b327ca915ed156859c749f1664fab5d715))))
(br 95
(br 117
(br 89
(k 7 9 0x12707d245de93d54938978e8186135526b4192877a13550971e66e1e5df418aab44895a8e9154766e454909231daa91d2b48ec2682c50d727f1d3294223a8dbbc94a2b2f49eaa20684982ef11533cbc8ecfc5187d609254ec9e82f5)
(k 7 12 0xb5809dc569ae2353550602a90f597a7c3a8978e8978093eef0ee27449d377a88f569b421b014e9de063d5523147777aac48a02405258e822a672463ac52aa50a8233922f5778911012464f55868b526e406822854b505def509177c35020faf52ab0d548b525ea0bd53ea3))
(br 122
(br 129
(k 7 11 0xad244235221fd5b2f47cd70b5a689ac9e7e1b4c1495fa4fd09949af372ba4f95247465cc4da4751f14d74c9d2e4fc33cbd1f21280c9d664dd2f8ad544ea2a25d3e25c5264e3ba749fa4a575de7d598609f417d1d9fa750232c94a2a84aaa4be723be3b3b27e8b8cb97d8c534fd56a720beada49639289acfd0965c9cdb41)
(br 141
(k 6 9 0xef27c35cee7790d3bd3f45552830ca50850935474ca850ee91aaacc869350b59caaa80cfd17549fc0cafd5489f204a5877d3eaaa98a98228450d5566a3)
(k 7 10 0x24612ef1de9b8b591859bf6aa27cb3a089f13efdb48549ad1b3f16612309779152451d13e202fd54cdc4563b551de4553e1f567419fa8c4252e3044e9de1a45c9d091a696143535748fd4e448d352e51cfd5223b4b1d2ad909a4a03552922764a80d0448942406822444897d01aaa8d6727)))
(k 7 13 0x2b51d059b5e369386bc6d2791c348a91d51859a44a38d81f62aa3115496969784bbc86880a463a24a087779b62aad23ac5848e9314932cdaf0309193884a8d3e46c26f314051aaa901a0cfc3e92e51c4d524fcaa85fa5a8d1b12e1f547092564048d99d0e0f2304792f8ce97141554ce29b55504eea348c9d662cc6d21c3152555456a4a2ce034148c9e06282b31fc629126092649d3759c0daefd)))
(br 145
(br 117
(k 5 8 0x13f404d71dca91424fc7762b949f21a285ca474911dc5592e3bb958aef)
(br 99
(k 7 9 0x4d8a12349b56a1b131218a90d242c53448aa362bd6290a85cb1d090ab49391352a863a8695d4350972c044396289858ab4d121a44e6244da29b46897cdc5564f012124763e14a775792619caf4dc4d42fd)
(k 7 11 0x7e9093d5cb1f22644deb3f1ea8982728772bd696ef0ee17d661fa7aacc3f4e92fcfd2e2d45a9dc3a5eaa91ea4d4508fb411de024fc7774b94ff271ca86a3a53cb11421630d5acbdea142e53142464e2c63ad17e8304e6f50e71d77c6c49e1a49d0921d21728e5345fa2d477162a9065cfc5a9de5e58b949f7a90d3d4e52963464289c55deaf)))
(br 90
(k 7 12 0x534ad92a3aef12f77c54e54048d9d64a4ba8989f3054658bd47a94a758da4f95272ba4758eb35e0635d02102eb7293e3d4eb7790339472bbd834b1ca40cef395ea23a8495eef227011cae90e9819caf565875b949f0a37a8e54748175bbd8b41)
(br 85
(k 7 11 0x11520675b94819a2fd0a53d6063d4e5455d72f1ea15ed17e9d71312723a72bad8a404e53f5a2a309707752c0c5990272bad8a40da2e903460274a963a23aef09777ab62a3ad8a40c939ae57b45fa09d97c9c4bacc51bbc74947037a8ef068abddf211ea404a53d6063d501578c575cbc295a23ad8aa32064b95e75ba5cb41)
(k 7 11 0x226a5809d31d0ef41868ba63a1d68ebbd8a15ee956c54568e949ceb8a8a515a469d341087206793a55b351d34d8486398a68bbce98eb948da06395d64b94660bd48187aa3ac17284fcc41cb3b97a944c65eaf15da5c741d4e558c242be828e8ad4066b136388ad34316264bd138ad04599833518a8a8c5a6893b5e6b311ca27d8e608e53f8e557c75a2fd)))))))
(br 88
(br 122
(br 90
(k 6 8 0x1527b40c8194d93a5c3bd3e3dbac52a365791d20c8e906a581b2c20c8f1ae35d1d47cec25d7e4751e23d071740847a05cac1)
(br 139
(k 7 11 0x2371d11d5248f91f251ca59b052f2d12e2344893e8ea5c4b91b096389f20c60c74d7819d719166234ad4b441a3b0312596c9d2ebf05ccfd274b82469289a5c27d1d52a8496a3ab92cc4b52e434f659ab58ef1)
(k 7 14 0x127988af94c8c4a5de4a5d6bf1d60814ebaca325d66778bf32e06166c17282e67e779137ea5c4fd272be9a7ea842e65a8e9fa468972cd5af163860c0c50b1c274c181afcfb41103778b33bc4ea5ac74b849e92b33bca924e77a5c4b8d724f1d59c0d7f250a32bc7d7791a07357b1d420eab309f8c84f8732ccea4fd5b4996b1d2e0ada4acc5550a4a5254b88ca529f75bbc1f53e569ae41c0d7f09)))
(br 126
(br 104
(k 5 7 0x1ccc70ea429090daaf72a84173354688fc24b92bdca12f49ae50ad3)
(k 7 11 0x4d4a5554e50ea40d4a72ba44f9667293b44c4bcc48763ab42be462cd7e47498acd0d6985998e548b31a6c7aa9d42b58e509a6a5a09f434e3e12ebf23ed359836825e2675aaa84b91a6262754bab58e26ea10a2c7da6b93a5cb09096ab4b963897c0c3e95a9f0595c89756b1c214919492f9d92f43acc4ed295cb95a624e9713e59b4c5c90e93c0d7f25))
(br 114
(k 7 11 0xd35056b2712e8b9a21d48710ed1052a5c9d9cc5da71d24221ad38b96a0975c91774cde12eb06bc346b94ad15a814ae93469b1f0d18fc744b91f4bd67250d16bc35a70322ea69a23463a4942be3ad19190d2122bca58eb456aef)
(k 7 11 0x9749632ef0d35991934e2e68ba474939284b9166e98bbc45993e31ceb24abf778d32ccd1749033bcb331d1778ab42fe061c53e4ec3e9a34d155a6a32929a31d77919789291d436952ae9f48b9493aa7423d4a4d95e06d4fa0c60a3daf4d74ad44b481afcd39292d1d6f18b8eb34c1a627dd74578c5d253455a35c6bc0c4f95ef10c14d8c157bbc4793e5f9ae77bad6b0d))))
(br 82
(br 116
(br 104
(k 7 10 0x811f50ed39c8394e657a8443b4e4f1d0e657835e9aaf8c8af5a8a4c9d1d4a5a71504fc9193d346995ead8a8564ea7f28c8f88327e7f24e9fa462ed32be3af10d78c9374bc6bca62a2ac49d0623daeb508f36b4e4b03)
(br 139
(k 7 11 0x24e609af033d449d0365b9475a06ab1097584f1fc6f1ae1b5ea1b5caa12d6073709723a65b967e23a8f394c5758d70c19ab141834d06d60cd68e6bbd4948c19ab96071927e8ca529c9638a8799abc46b931256569ae35d3f373c62a283090759ae7daec65ca10272ce41f66f090fe284834f9372848340bc63ad3)
(br 114
(k 6 12 0x145a67e9d7290873ad4224e6b9d487699571d13b9fa0675c6493c049488c8d38e9d48e9038ca1d29a09f48194d2864e5051d15f4d051a6c7da7091195092960a02b5)
(k 7 12 0x2bc535290a3417eb4c08f225fad392a125acd47ea2a698d392927262d35aaa492a124fcf149c93c74fd0d77e92325425a6b31a649c94cbc94956699966bc7cde7e8ab1063e89f2a47d1723e9b65e535419389f036d35063eb5e3ed39280915fe9a6d7ab4c4de9a92c7e120a3412850111e27e621f46d50b4c4951e41b041fc2a64a8f2528369b5d6b03))))
(br 137
(br 104
(k 5 7 0x4b443857a86522bd571508707f28e7eab96c0441d014e43fab65a1573f45e3af1)
(br 119
(k 6 9 0x2b682949571542456bc49289ac242bc9795cb5ea0ca629732d1f62ac112e928ad4962a2b5e225e12c7)
(k 7 13 0x979f9d63052d93bd44e58af12022bc5aa4ad37a84b9f5faa907545c475831f4b89fc543692e4bcdf2d25b090d7175091525e6088f2867256cb415f2d474ea7d23f2523f096980deada0a8456b4c212a156a1c84a3e04bce66f968fb415081cca34495a508813ed05a6757e89711e4bbf42bc977ea1c7e92f0923b178083aa24b9272c508a36ab47a91f4fcd38ec5de2c7)))
(br 81
(br 104
(k 7 10 0x1194248fc7416a55cc62a07da6c6420ce5a6ad44196a245572d848b50f6358ee45503a6a4aab8ebbc8e897cb51d10349e3b175a92d13f81a4f1d55c0441a2a2449f14d4e5223bd06c59691f3bcaf09f53cef8bc6c8fa2f39098a6e9f53e2e26f1b18f2d77d363af1)
(br 98
(k 6 8 0x5f1831f3f4525fa9f28284a4a4ad82ef08ed045977aac31c8fc245352260c5deb1912d6392d778c725b47083b1a7c31c9f96ce62ef1)
(k 7 10 0x156b945c4b572ef2027a877a5cab45c4752d4b9f572e52023f4ef405723947aa248089f22ee55ca5e321124744fcb5731778b1c7884c6772513b92b1dfa24aa924ac77a88ebc4fd061245fb2528284887244be10e9192bd5661ea7e8f53c63ab321212d3ad05ea78b1c789eaa90faa0b9572d3)))
(br 151
(br 120
(k 6 12 0xef07ea5b493bd8a5c86d1fa96d255a21e02c72d4314d34f863b16728084b5ea8ab1d5b170a0a522e662ad8a835a7c43ab50149e5ad1)
(br 126
(k 6 12 0x1314040f54c4959cb3b6393b818c73ecdc3941ad5e6f3a90f01a0a848190392aac5255a525ea3949bd05313e88f1f43ea7c9db1c958916bace4ad3)
(br 122
(k 7 12 0x43d0475c5c7787315e729ac31caf2e8fa7518a2bac757a1e824b5378ba842ccef758c1819039281765aeb1ca404e5a0c0e2eab1662e4da728c713ae5358b3172c740d0e0ea2bae543d04fa12da4acc1469a9a843cb692c74aca0c0e4ad313e8b9de2845351ecb305ca3bc50a7c47b94bab5)
(k 6 9 0x13b021cefaed04faeb1a215ad311769b9503759172d42ae630331ceb77c542ae4e818689279aad65a1f4d145c1d456a1e828ba841f6768bad43455e5060675aadcb01))))
(br 67
(br 172
(br 119
(k 6 11 0x115475252022030946dea46e3a2128ec6dcb37101396364962b230a1728c1758508c24098309212d157868a12a1638ad29b1d3952f2d22e4b5a2f1)
(k 7 11 0x3f423a24ad77ed25a6b324e9ba4a3d4f18fc0c809013c51d0d37aa0278abe6e24a56c8c50bd4f18fb1c92863a073780881a373718f2d7a91d4048eae4ad3d463b15e3171fa3f60e28284cdc9bc5dea49c8da2f370fda0857b1e132380b9424e81aae0231caf08fa6e7f2be721fcafa6c75e2d1))
(k 7 13 0x47b4daef53f4f112520f6f047692d77a9fb4f69acc182f58fc0c34c69bf64ac71ea8c94f4645ca33070b97ac7e8284b948f8c72bc2bd222bd5b150d3232af9b8af8fc75e2d11ea8a8af25d064947aa4a96d05223c509212d15687a87d8cd0509345caef))
(k 6 9 0x20663bc423a495aed35982ae3f258192563bf4608fd5087ed050956881d05095cb9472a2a929194967649556212ad39652ef))))))
(br 142
(br 58
(br 90
(k 7 11 0x28c4d9ae5797e25d022fd3e305a30111368844d12d157bc4395011a64fdcaaf27d4627f178990d40d7eeb089a5cfa44ca34d809f3f4b8692ada32111568c4d5e263375051312e1f4509034d51afdd6ef)
(br 104
(k 6 10 0x1a6e930440d5614b55c0d721497ed2d2105be9a739b841c1da6e950b943a51a1faaf5584e55eef3f542c50e91dec72bd42558fd12711e4fc55ae24c8f27ce6e96987f07b4550ec709f8aabde2ad)
(br 139
(br 86
(k 5 6 0x10123675a8412ebf7acb4778bf4f8bf34d664851363d04368b94f825eb28744d8ef1)
(k 7 11 0x13f0a35fc6c27ebfa683f90abf8d84bcfdd2a10519d2b34b95644ce9508b340d7ec10d3146ab5c9411eb59484939d669ba542e52028c84bafde234d1913969ba5ca26e969e35913f81a4e3c636bf44ce97aa74272ef758975f93f17f1b27e10951bbd42eb9b8779565352eeb030d35462fd2ef59683952ee940c74bae32c5))
(br 132
(k 6 11 0x494eb166fd09734dfa818c14058e3147ea85ca18ead0972add6c577a1c72848982558e550bf43ad42ef62a8c80825e5ac577c84698c5598939a675a85cae9)
(br 146
(k 7 11 0x40c464e5628e560a5c1faa5c9ceb59891305ca47e0677aac728839d68f1d2b314b72d0474c053a5684eacd82d30eb4f8d31af1b26eeb1414053a18a7950583275982769731504c149e06274eb40ddebf)
(br 62
(k 7 10 0x3bc2729774b944855e0e972c9d1b50874cfc74d2d2f231667a8a322b1b77afc7aa024853e59921027a5d42e972b4c90860a5c7aa42d32fd6623ebf8184b9a650bf451a26405135084b9831369bd58e18e5fd3463ce42fe72c51134852e5fab5de34cc50a151bd420ec151c64102d34e9726086092f3f50ba5cb41)
(k 7 11 0x1132bd8ea11d2f5069a8c915c8eb3d4909eb4d2067ab04fd0c1939d6e950b9416602748b331d425c8b9728b328481afc8198e59ce410327599cae97aa744e5de49c72d2cbf1ca7798f397a84b9d6e5748b3142e511350b1dfac51de3a4bf4f893a5cd359823ce7130a177a1d8ead)))))))
(br 70
(br 139
(k 7 12 0x4b5373c4d30c150b947a9e2c718a72b441ca63d65421d6ef27c6393f596285a98b4d305a2a3063ab5e32144c69a4e26e858d89749c409471b7a9de27ea0bd606bf1ea72a2a3d4e544d2e938e5232c575915395a6e9)
(br 104
(k 7 11 0x3bd36b51a6e90c54da8c78a0e7e9013c463bbe423f62618b4d202c1136329cafd51872a3278a8c4fd42569cad374cec779e218b273c5d32914231d5a1278390360a85ca62a1c3f4ef518fd6985190f1f3be06ab)
(br 90
(k 6 12 0x3bc77a8c75927819debf1ae5f91b404eb3c44797e6bc0d0272838a0275afd3e2249744c4b9d6bf77cec4fdd63ad3e49c5fc7e06434c53d5cb29090abdde0af868af77c869aab)
(br 132
(k 5 10 0x26eeb4044555a1d64bab57e0af55cfc1eca35f92155bad1b62bbc2e58e72bf48a98a315cae9)
(k 7 11 0x72c1c7298e5fbf4285cae91ca628c5518ef5f850b95d34d17e7488ab1c8aa7d5a3a5ea3bd8a315cb290c5182a1728f51375095afd6394d18ead77a1c8a863a85ea3a58a1ea62a7c7ab1cef182305d2e59d88a9ea62a7c7ab1c56bbc3a582e59487ab1c56bbc509193a582e54388a9ea62a7c9f9158dbbc60b969e7d)))))
(br 64
(br 90
(k 7 12 0xf515eef3ac419a2225dea30eb86927818eb77afc404ef9089734e26202d15181ae7f391de7d1deeb0d33ad3ed75f8809df2112e69c4c6992e75afc688eb5fa8c7f3b146788bf7a89f4fcbf75ca42027d34c47bae2625c4b9f4d75f83057ef5041afdea809de404ef899f4eb51c5c314ef23dd624b4b4851f2261cac590bbd5e34c47badaeab)
(br 98
(k 6 12 0x207199284fd1974d34134de3a4fb2929e3963e77a1e823d5198ba5c3bdd6a68c77e8c740c9712144cdeeb8b8871faaf68a844b917818ef495d6bf1d27ea4a40c479deeb8b8899d277abda2ab)
(br 78
(k 7 11 0xe517f2517e395a625cbf1d26f142e5a08a13a4bf849131d681a4ebf92cec8490a2827d7a877a06bf9288c9f4d30cb3bd2e75a85ca871ca40d2792a12ab2322fd35788d34648c9d2a1728ab284f126a9da828da4e504e99fafdeb17)
(k 7 11 0x2acd32846084dd139fa36a18b85fd0425e833b21c1034fd47194bc5c47da63bd1363a2ea13ebd4818749f52e558af28ca194b8f877a32a33e9d2971417487e9f546d329e9f9de35cdaab5c88cc241d737aca43171fa3be4228e2e272973f50e7d3442869bd3612535a21ae344e6d38b8a0cec47da7173eba542e5))))
(br 90
(k 7 11 0xef394304f1868eb77afc77c842253622546d1121729213c53e12ebf77877a4c896883cb94ef2423ad7e9f0894db447f3b2061829b19697729a22fcd14fca40c149afd3a1debf4b84bafd3e1ea62a7ce51d6ef345471711f819ca68844abc971a2a33addeab)
(br 86
(k 7 10 0x2769491f3bd0e84a2ec71d240468c4c929fa79282599a2e99d884b1c74acc74a7cd1948a0ba62ed31033adde1d2d3598fd122d30f30368aac3d682283030b2977790321484a2e974f842b4ceb0970325c7a92580c9d66bf)
(k 7 12 0x394558bf7aa141e3177a8485471713e34d46505213052e7d72ae481891081a1b1748a8d7e1fa74b443bda2a321556c51d250525699e2505094957e0b37a9cad31ea728c7394df4109f2cce5698b340cef5fc945fc267623e12ef5638d372d045f91f819ca77c9509438b339459a06729df2518b0955875a06ab1ea8d8a0bd64e1eb1981afc49d3f80a32282e972b4c5f8369671b27ee97abc62e9d))))))
(br 148
(br 70
(br 90
(k 7 11 0xd72323958a3046b9c61aeb15af10d7107578699c5d634dae9f8a881b461a3adcae91a64295a27ce2659031a69f1d6e52ea26315461d69f030cc552ad152d75f9032061c4613c67e9f0c249c9738b95d2f5)
(br 104
(k 4 5 0x74889a45e2c51ae3be12e5)
(br 132
(k 5 9 0x63bf4e5097454ad4ad55395dec51ca89872b154612e9f1374f8b9408a136c0c4f89756bbd7ef5)
(br 139
(k 6 11 0x1153c435dd63ac37a45e2c51ae2321f4ab9bb15d6e51ca4fe6e3ad038c9273ac7f142c728c63946a925e5a0a32c6e94fb142c98ead788549ae569fc4fa8c5052db1a5d7ef5)
(k 7 10 0x1726ba7c454eb77b142fd4256bf48193f40c62badde09f96b14a107b2cab58ef51d27a98a1d2f510e9156b948a84f98e2bd53313a5fa40cc73bc817a8c5464f5182e97282a55aef4342bd0d4f923172bf54bf44353e2bdde1de9fafd52f5182628c574b969e7d)))))
(br 58
(br 90
(k 5 8 0x35c40d3613e4dc0daee91a23455ef10d72fe065493e729312861aeb)
(br 86
(k 7 12 0x27ca925cef21212eb3559035fcc484c84454fd49d2e2e4e90d75998e54bf4f52885fc54e917efd0e9698599de975fbd4c3411fa2bc5f9b5ea1eaa93e8e935c31c9796bd62e3f481bbe12a11de63874bd53e0974f8973695244c8763bd62ef10d37489b25e4fabde2d1)
(k 7 10 0x12e25d06bf3e8bf34d7217e6d435091de639f542f51d2688f51f477b45523bcf524a849a3371de7ad0412249d05ead30f58bcb572e50ab5c86d394519366f1d2519ca7d22e68bc43f50d51afd222426d18f2d3f4489d617e6d4b5ea86c5c969fb0934542c5)))
(k 7 13 0x24a84833a5abf1ae27d8ea13ebd4688973e9520eb559b47acb448e4afd5cb94638b94b85ca5e4a18e9f284489729729675a067ec941ea244e5938e575d34da7ed04de0e9938fd4b5723a5ca973e8a1122f168b1427c9293ed73950d7585093e7132c86a571328c20d2e4f89f3e89f6bafdeab5)))
(br 70
(br 160
(br 126
(k 7 12 0x1af0331ce53d42b58e72cec2bcd73d66a3d4d7818e93d5ca28450bd58e750c1728f52b58e870f507589a844fe26ad63c2427c592060610ead6383da0ea1305ca1ae89afc5549f95e43cc626c7549f448d8e2ab311ca91938638c193a7e69cd62644cab34daed1)
(br 122
(br 116
(k 5 8 0x4bc5e129f06d5a89d8c89d2848fa2e9f1b49fa0613030629848128612e5)
(k 7 12 0x50d2f20672aac779ca8717e1cb3f3ad6a4fceb62c5c1ac31d4262a8c81afcea5586d3bcc73950e0eb9797e8f0b1a8c5ca5d7f3f12e75c4e2f610af25dde1ac4bafd3e4541ae7e8ac4c8992f988e58aa1d8ead1de728eb1fcd314256b1c639ca870ad314a19f8c72bc77ad51e5d9783bd8ea11de25a8acfd8e72b154628c9714b4554652d3f4bbbc3695a134832b4d75ac0d7f4d))
(k 7 10 0x5f9a254c042b496b05de748e913e8b9a21bcd1a68639a29156cb5e2c50fa22e9f3ac2bd3eef62843a26ef08bcd65e2e4eb9097e9f1e23ad1377aa55b152328482b48cb04fb2111562c25de2b41f5de3be4284b14136911367d60c65d628c3ad5b2f808348fa75c846b9d70114d3ad5a3ad4262c25d2e5)))
(br 104
(k 6 9 0xc1ab98e8dc243064e2e4d769c045cbc43064e639a6182305d32714663cc5364dc1fdd256983278491b26256982d36b8c734d72fd)
(br 90
(k 6 11 0xbf8c85fcdd1384bac7584251557b16421d657b16622250d1d60e67123c8357b1582ef04fabd8af12869795a60c0449e0657880983036b8c13c493c05d61b4e50e280a7e12e9)
(br 139
(k 7 10 0xe5434315d6394759d2c584a0240ceb46d3f7acdc212c57585fd34a112e4bcbf47a275112f617acb472889b1c5f96189cfd032062a42fb967ee97a8d739423d3772b15d7191ea2e4eb28ce9097519d231c975ca7d8af1)
(k 6 11 0x629dc811ea749fb2710e304af7489d2ad7ed70acd34e97a9fa6287ed3457ba5ae9f0e95095a484e962b9444dea14256c4dfac708dafdea4b4bf569824b427e1cdd72d90d0c438875fc6d8aef)))))
(br 90
(k 6 8 0x60bbc8689d436021cb21183090ab9cc4ddeaf12380b5c86a02404d74486bc944ec0428dde809af0d5f8898bf8690d77ce4d73958aeb)
(br 78
(k 7 12 0x31428cbfc190e559822fcab20663a1d139c92728d132ac918c193a1dfaf51ea2bcd73acf5558d7202eb282f55fc946b8c575889a5c93aacf10b0d067e1af4193afc50a5a8c925a09e24fd7e6f7ac5c44cb37a9ca558fd0da48d5ee55089f0ee93b5d7f09)
(k 7 10 0x78c5c6086d50c242266b8d784b45420ab2864669c04d75cbf422ef5548d322e68cb469956fd5c8849a2fd0f58ba126d50b942bdde1caab25a97758565a2af3ade222f2d5c89c9832d1823c50a4fce517f2d4bc5deac5))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [91] [106, 94, 100, 97, 115] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e6)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5) h3 h15
