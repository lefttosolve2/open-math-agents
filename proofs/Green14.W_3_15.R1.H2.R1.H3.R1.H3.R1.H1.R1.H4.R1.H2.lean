import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H1.R1.H4.R1.H2`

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

def rootR117 : Nat := 0x201000000000000000000000000000
def rootB117 : Nat := 0x20000000000000000000000001fe880880000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 108 ∨ x.val = 117 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 < x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([91, 103, 107, 95] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 87
(br 119
(br 106
(br 120
(br 98
(br 139
(k 7 12 0x1f25341c4888d20ca68388d3d91e1dc8324a5323d074a8494ba9c9ec59a3c3264b0743d2c968773e8834e869a467b21c3ba955a46c7b14c9ba9e53e627aa0c989f251e0ed346c844c68a4aca0ab64a29ea548cc99685ea5a569848d9cc4c1354b6434728e9ace6161dc5594246ce52b0fa52ab5f2131246c3471459bab491cadfea3)
(k 7 11 0x28f3d4988b55c3c24b3b49c1c147909479ea4cab87892d1e26f90bd95879568929ec3da9e2629c4b8eeab87c8c13a4bc84f644c51a267b11aab0ee2e913484fa4b521569134860f5d45c2c908f98a841c851548d4eff))
(br 101
(k 7 10 0x1922ce230707d2663e2767d888a3ace1e0fab307d59c460e9f1422655a13d3eab6221623c92a3dd1e1f23095a8c8ed0d2356821e8621d4b10f3d484faada084851f31a46485a6ad1213e92b314c83ba8c8ea32464ad8fa1d6aff)
(br 100
(k 7 12 0x1325aacc3fd0b90a2648e4a22e21c9327e0f254f5667d21644d0b2271759bd452cb24f48bc95f21f50f41c525164cc2c48d164cbfc0c64fc7d0647da61493ea7d67179081668e9327296c2c20c8b2968f31c5e260a65acf5133e41213ec1d1f44e8e43d0747e771114347cc641bfc0a6a2c7d061e46559c5d0ead)
(k 7 13 0x12624c51bfd4e227233fd3641c91c4489a1e9191b48dfea709f43d3248c8dbfd4e12b2cbe52d4d62f314a92304ad1f3ca7e2244d2644e4741216899138aa3a9925a8e8a37f8931ee46a703c92b1f418956989521d6612da49e54689c5d5abd))))
(br 138
(br 98
(k 7 12 0x8d282909e4958a783b4c0c74b21aa35087b234874343d8a12067295be5a629486a1e1f1714b22e45a865a4953124aa7a872187c2c20c2b50643446cdd471729d423e4a11431d28250542ad69bfc24c56a5c913c94624c4690228a0cad22effa088b98c8b94e7b5084743cab4f6972823ca4c4091d2b4f6a10ad3f8ada2a364323142284529430ba39178e88d28450a8214c8f909e414a53b08a59ea1e1eab)
(br 92
(k 7 10 0x1270f1424a5195894729d330ad4594f4390c8c9e8a15194928563170d3949294f8599e4b134e2f07122878795684b9ec87a4cfa0f7472b6662ad0f8b8a344d6b0b08c9f53e22ed3146b5b3897146b54588d1ec9c98c9f50828e2ea12668bb4c51ad4eaff)
(br 101
(k 7 11 0x839a615a4c9e4b187d1c2655a27d4251c458b14a4fa4ca7e1b230b35a89bac452a8f4b5085691d51d427b14287698d32d495a8488961444f248d1f2ce7a90946ad7c93124691246a128e91ac61b1722e9ea1a8c84f9525291a23e8d56c5c99698a31630d46443ab56a0c73748c43ad4242639ba0e4650f4127228ed38394b26e91c84919471f56c5d42ff)
(k 7 11 0x5095b172470d09f21d42f90f228d5a18ca32c44ce1a8ca1d42ff13e53891c4d3614783a1f4109b5a8f31128e8ba1634dff313e827ce2b50999691a1c448cfab15aa6c5aa462c61ea7868599e489888ac31722ea31fe4fa163da5cf32328227a7988c3c88b4d5abd))))
(br 122
(br 139
(br 100
(k 6 9 0x48d1311347aac5690e58a7a28443984a98991b23dee8312320cd6588a5a0d0e4f4b1162a59ef5331b2c4792e14130b2d0e25a612a6262a67ab3)
(k 7 13 0xc7370c13dc8c89889a863aab0b14650628ccb469214dca2c8c44e8e528a318a7b91d7542610b90c2cb4694715a9598c20e8e1f32d466567b508234a13dc8c479429ea1a21d8a65a0c32e4a1e4879aace1e2e42748d2850687b15574b0cb2ce1e32e32122ab156c511acb91aa4a59ee1ef2d999662447b918b30f7235c88eccc99a96b348d9697))
(br 133
(k 7 11 0x919ec871f496a1e11b234b68a285568b07b509234650f2ac9745ae44952d2ae8e0fb258787b21c7b8f651c96d650ea10f74caae72c12522b64a0ada2c952d0ae55ce492d1d078988b1f5624a48ea527d15694a2c4752d50a65eec9)
(k 7 13 0x83b4c8e8b387894aa53989b248c9a6252c98384cacccb25a32e42f987a7c878f71923163b4789aac29a255528b4968e2552e2634d17341495ee538f7304a3b2d321dc62a5c314a6f7558c907524b292668e284c1315ee23454a854e7b08eaa5392728ea6460c968e57499495eeab8982ad5228eabaea2ca3ccc65a646293365a5c4a4993da9e1b23)))
(br 124
(br 86
(k 7 10 0x14e3ec448bb2c90b149aa8245e2220e7247c8d54c3c48848cb6220a721629172424fc8d9697028e470d3fc92a5b1765a843fd1143ad44f61e3dd218589090e7bd544ad233ecf443c962224c878992d10e89a43250f2144fa20cb33487d38cf62ec9)
(br 98
(k 7 12 0x48cff42c1dd421254f4b20ef254f6971769d1c8b8830c2955591769855a2e4f64661304919dd1a1ec45cd3869dd43390a2a7b2334e2f2b1261435d142a912329a5d164f443a4d4e27298c349194b3d8bc3c45e9a22e8d10bae9f44c62f4d9088d11a8b9a8909f4298ee9d9287d1571303ec854a25d1a484814ec5e7ac9)
(br 80
(k 6 9 0x64c2c2d6461f59313098b24ee95c5c90865bfc87a2ec998d341fec1324ee48cff1eea5c5e5642d372d06099277192a693a96cae2e226c985c94599563d83d9fe44d4b91b04ee0f747183233fd370d)
(br 74
(k 7 10 0x14e6261083a5c3c52eaa246724b53143d398baac929312632d30951585318bb4c4b4c219c87a468b9fe53489171179ec3d2388a5c047d2e7b174189cc5d0d46b041fe4ae2e8d9189945e1e3fc51e4a8693310c6b9ec5da6cb)
(k 7 12 0xb369af4c904da34971134db4d7a44cf747c65d2c9b5a8b5244b32269b648cb2969189598d13a094b8888760ad44ae2212b52b2e2ed325691a268584452152922cb8bb264a7d091a34974c843d1aa71564b89125d1a9b5e8792ac8d608810ee444c14d9f56b0d)))))
(br 134
(br 90
(br 75
(k 4 5 0x4091765a1c8b8632872d88bdcb1)
(br 156
(k 7 12 0x8ba3d0245cff1fe88d2cfa56831bfd5950a1ca391f7f833b04815643b90f4b858ab18c1f582304a9a171940dd48886340cf41d42598469418c127cab3b8d64448131d2e2ea32162ae2f1313e1f526558439f62226e1610e41c7d197f8ff0a343a9c438c6cb065438c655a3e2eb1)
(k 7 11 0x27a9fc8c4fa6e91cc4518ff1fe8724c9f9ec647fa4624c8748d2d88947034cb52388ab51d27d7428cee4d8ab42d230d288a32ff032a8ca14395747419254d52387818e228d1fe87568b11ac91d0d0728c3fe32889853f4b)))
(br 139
(br 135
(k 6 7 0x52c96a7b1927a7bce41e5674702e4f2b3a5cd432d2a4f5623c89ea54b19889e9627b28ea5b2e5323)
(br 105
(k 7 12 0x17289cb465a7c4cd35b8a22ad0b111940cf6671d1964f9562e4cb319531aca70c71f123755189a94f94a442e54621d963d87d31a0511a5891091236a623491a5c442e49a31a067a09565c6562296a7cd62739)
(k 7 11 0x32c8118cff07751a36ab041ea2ff25347a5851d1cff9c9111474718a44d73395585c98c5ea0c5ca7ab34bcb42c63652d460f6a12ae8f2313d2c6661f444572ada594b10258a5c8d2ac508889f506c112e28d1a5088358b2e7319)))
(br 145
(k 7 13 0x3d87b5085092a7726d5725a58314cb3089e8d252304609dcf6a118a5caaeba156530ee7b32d534718246d33575213085724c8daad5337146508bd41856a3430952a13d8612a526a71434f86356a1e25253628a70b13d8a73313329d2a3ccb57a48492a664ca7d9697)
(k 7 12 0x223074bcb429ebb0f2671934c8c88d53d5d8787d29da62355d2a68e9320e9990747d2e4ce320b94992526566172932ae83acea7298793b4cc889f5a69f2262e6224a488a8f13ae932222953048eb164aab125ac9254ccc1438991272555933116a3d749c89b316baab1164cc995e972979687d4ce330b0d3ae84bcb49097a4e45ca0f2130b4e66ff))))
(br 92
(k 6 8 0x49a34d30b34f926971560fa9f07149ab52e8b0f734c97498977fa9c48d1a14c8f5584e4719ea45a61ad230d6d32cd2f17156205134f67215631a343196651a7e9615a4fbdd2eb5)
(br 86
(k 7 12 0x9f24c52d0e8b8b516a2971f8bb4dfe45deecb16625c4bbde461e452c9792a5449bde1e69af41b535a588b2772503e94ad32ce7a34ec31790845a6a5aa4b0b45e26296b545c52e8647d06ff43814b4391a2c4f926b513d41c5deec9)
(br 74
(k 6 8 0x43a2e27c8745e328315d45a2e8d09f9291943e2ecb1174b9250ab92bde4612653a2f3d14314d562ae962ccab4bc961ebd)
(k 7 12 0x152c9296156f74d8b553af422ecb529620da40cb4369031d5a864cf55222ecb13d4b885cb53da5ad4e31921e6988bb4d626088724c9f1b56a1646d14b439627bd759212691a1ea714b5a9a64ba6d7a34c3dd0f5a99245da75d13a6097a699172f441d0687a1c9f5a92164d2c5a9216497a9792843e969cb0436b26327d)))))))))
(br 100
(br 122
(br 139
(k 7 10 0xba54d4b3e83cd2d6a8f0a93c5661eea93c51f1b0936294b5986316a9347c1c968fa08f3190e7d59b0421c52e266324d1e20e8724b1378ab420cfa1f5661067d5889194c1f50247a0c4b8f954e96b343847d2d2312210294d2d0e4f8f747d4cc6cb)
(k 7 11 0x44cad25240c1c949078d8a9c3de29f0b58daac30416b5343c6d56f91422ac9b608808f6f712543a0210f2589bc55a2a443bc451de30f65c8c1f4ad92a0e1568f097318abcb5e2ad3040c64cbc65a0c2468fe5307898c141d622d459a64204b8a3e5a8e9321f49994c1c3eb043a9324249947ab5ef0b))
(br 98
(br 101
(k 6 10 0xf9078a1e032308fa98715843baa69eab50e27a8f11e877cc5c84823eada5c24f14750e4248ba131d90814b218bbe45293a48c267aff)
(br 86
(k 7 10 0x1268dc5c7b89790a364864b0b0a14388392ed390bfc8b890a764a1c4a12a636f92467f8ff1fe97145496167fd2cf24951d3fc7fa37234383dc8def011fe21cff0f245c2c18c9383a171796889c8c21c93a088723d2110e7f7cc5e4af1)
(k 6 11 0x8ebe49e96a4d62ef127b09087226ab7c890a26a9a96959215067af98b8ab1de172503ea4b21859fe4850b0699268d96c5de224c8e88d4b51d38c5c2849d174f60f73d69bfe1307)))
(br 86
(br 146
(k 7 11 0x45c972468b9118588f7cd2c27e2e48d177cbc4126f1888934467613a978590b3e478a7c4789f78acc3c53ed324e2f210f191883a3e1611e7898c78a4e2f1304ea37238088bd2ca90f64b91348d529d8888ba3d1b7c8f947452e2287a3a5047b89c8ca0c5c3a888c854a48cf60b311474ca7f09dc7e2215c938bd15e287)
(k 7 11 0x1010937bc447f88bd14265174390b45e26a57885551388a74424f98b888c4c88bde168f1f2202f943bfd6b2d14224cc28089c952871117bc2c9cc5d1e202b52a53a45cf74e4a2aa63625c4463e16a9784a1c45a128b94a4444c8f26113384a5eab217f890bfc2ca1c80880c851321d168bd148fa9443ad5e31d))
(br 94
(k 6 7 0x445233fc1ee2260a0e1f32320e60c2c22582ab92c4c9288ec0480a23254c84dc2c445014ca1c44a7d82b3)
(k 7 11 0xf113d46507438f785878c962e8f0f944e4a1ff0926434e128f83a84889124947fa4b09508b13de323fe02cb0f24462618c932ad072663a2643caae4a3e445c44e330b47c4421cc17c8f18b88f44e1725052c5c7b8f2931074962e87478ada25331d599192021f6227c87894180c8d17112f9928712251940480bc63a8711911fa5c04f943821e32b18ebfd96b5)))))
(br 94
(br 136
(br 86
(br 120
(k 6 9 0xfb1f6a514e43a3e10e558e89929c9dbee5b550a727c53bed17918a721b1715b8ba46fb96a3b450f250c4fa9f559694b9587da7c8fbfc0f6a73cc8e7b15)
(k 7 11 0x24cfb22ed310f34e72549948583dc4e2e5151714f0f6a745e8a979189f227176993b28a9289f2ee6b17053d14f651527237dc348a893878899ec934b8899ec25e5a9aa2a937d844e2e7b24da6b9126a18830713390e93126a37d88f9f64f51f8ba8da6ff))
(br 81
(br 120
(k 6 8 0x7f87da3a347dbe45a9f69f22e42d362d491a3a6553855d1d1723e91a2e83a7d2b0d13e7d84fcb5354e48acae2e24d4eb9)
(br 85
(k 5 8 0x3dc51d092d6161853e771f6b921623a4914b85c968e24a770aa7124ab39950e12a9f4e62ed1)
(k 7 11 0x10d3dc3fa8a8aa9c5389f8ba547f89f4aa1a21c81688ff12a68c2d0620286c2c47c3bc5d0786a7c538834abfe9614f011264d9f44fa543e93a1ad02d10a79f8a7a28834049fa5c3646b512d46d0d514c22e62a12a5c91568a7c3d9272b8b895a4c9f7fbec83917598651261dc8343a044fa75a21ec346729307d49c5572d3)))
(br 96
(k 6 9 0x7ba6c4a9a292895346524d6370f2460f2b34f9fefb053ce6360ca8729c9f8689f3fd361539ea3652e1a8727d66b51237b852a1da2ab)
(br 76
(k 7 9 0x86a4b23226bb24a4761a80a4c7ba269b125177134993e2d438c1c6991b4356a8923a6543acc7d87d3ec87a5a9d0fb293fd2e29432cd494c941f5631569b444a51b8788aa4c59a7c7faedf627c43d0e1e53eb3102935a88baec91a7de295)
(br 61
(k 7 11 0x5c5152474526309162899eefb0a2c8d2e69886d1c91bdd572522e24b53879457d844e8b177890d202a5454548a94bc947da629291d86d1646a71e2698f124669d2c95a1eaac54f21f653cd4499a63eca791c5562244aa917869d626b913a418a1a2645d133dea72d13a8aa8b234b8a52964bcd491c5421cf74fd15f624c9ca469727c4fa0223a4fd152e9d698891dc4f93b170754da5c4186544a1d56d1)
(k 5 7 0x10e4344eacd3f4b13e5c91786bc4496a654cf1438f124b534fc3c43858b4526d3))))))
(br 124
(br 96
(k 5 6 0x46c4a95aff1a2ab16a2949b55c9448e4a146ff48d2a52d390ee4dbfca5c8d6b0d)
(br 86
(k 6 7 0x2448bc3c919017dc944a92eff12d4551a26ea0c55f71b1a26290d4a9171a31d0a5518fb3452b2d14e9594948e829bc5636f1)
(k 7 11 0xb513634da289c54689e248e1a0f269b45018aa544a844acc91b452e202955a89569c9425556868d11a31d2629bc35e2515414dd2b2829b93755b462a254c50953162ed312a62bc4388309dd2aab09b3e8f14052ab516a314b57889555b467224d2b48ca389d9189513ad18bb4c26cfa4a89d68ad48093a20c774a852c2c9bc8c8ea731768aae4aa3)))
(br 127
(br 96
(k 5 7 0x2ed2a56cb428e462547d95626ca75aa8e5b0113655895296a37d853a8c91a6d6b0d)
(br 86
(k 6 9 0xfb24469b443ed230d13b7d9a60694749f3cb4da30912a14629d2a8d91821e7b1b7d9373ec1f71546a5a9569c04236a73ec8fc5e5a11a4fcb4a1c8cb8ab2758a88713953a8e3af1)
(k 7 12 0x80a0c2731786931404b5344758a8d18eb4c1d62af10b14993668880ad4fb10796a2af125a84a2a80b4d2a9908093627c8090133ad5239ed9c5c936758a853cf427e5a21ca79a88729e7afb257177889ba973123b0123a80a1a172752d62ad305c98b1796898c5cb58abc60e1e24051569a54296a9b4e1a788f15cc5c808a29949578a9c4c62a1dc9b29d178681de169580ad672a3)))
(br 133
(br 120
(k 7 10 0xa793226d6a4762e4b53545d376891726a5c98a7726c20d2a62a6a2d63ad19ca8c456828b841cb5a20d151887a1cb6964b445e5a8ece626ad22e11368ca42e933318a89bc5ca1906d1083688832ce2f4b0ba2b53221da28bc4e5b07)
(br 134
(k 6 8 0x80ab5070779c9820614aa8e4aab1822b4c13e93212aa325e4b2316612ea5acc49a6d324053941c9a902b32469b5188309fa5acc20e6a91a6d82b5)
(k 7 11 0x25a8dab44a95a2acb568844ca368aae5ac106291d68a8d56146c14756a10ec1286f787c94156c141e5a21c97182b52ae4a12d4742067221e97259ba36b51253096a46d3914ba394b9bc95a2ab51c0416b2531428d6ad140887ab572262953142f8aaa0c9192b455715)))
(br 120
(k 7 12 0x8994b0f6559271351c3415a95c5451a5656cb5f61269526e98a6a8ea72a32b61b1b049ae4ada294a262932624a5669f4a851d1c2273946a4c52da6899ed8a05d49862d2cf60fad1254b34fcb5290fa62caca38a3166952e927318a9472764f9393dd6426f593ca4e1b07)
(br 134
(k 7 12 0x87976fb05359a5c59ad44a87959c6c8aa3a2ac9f12a27d6b474764a254b915649ad446922588919a90249b4e72a31f66989ccb43daecac92e5d9e6a2ad1264744189f59d1c935a8409ec94a4da7072460f34d2af354a69613e59946b52ae722ad76c1)
(k 6 10 0xab2e51b17268a7229c95314d12ae4aa3172ad0a3262b35a939474628b16895a9315a7b69840a8e4ad26d35cc1c475a687a2a1ec931a2b522a17e563463ad3838b52ad8309)))))))
(br 124
(br 85
(k 7 10 0x9528c87a3c46c41a03253688db4c88ac63a2029d11e41888c7cef1d51b444794a21a47a5622bb139454f54693986884a1d133de3a10d3ace489aed0111369c764a3d50122b1d20218445e6e91b463b251f65a8938b88b8d191a863a21cf70499c46129c5d1b3951b141ef0125ad15a83692d50a95ea23c43cbb9ea9452a467aa1aa1087389065d9233ba358ac1)
(br 82
(br 101
(k 7 11 0x80c951146c43e528da7c4542929bc550f1b2b84bcb51d40c8c1f52e1f4f23d51a21e5a863469a6578d92d12b5ac945aa1ef513292c75021259ba1f1d47c5c4f49e95a23e8bab51a41c55f64554214643c04d15a88923ad118a8ecf5a6ff)
(k 7 11 0x45445d46d1115509e269868c54f1518a126ef156b1445c8708ea3c838ba8da234c21d1769841c5de2a30a122e7978ab58a22e0f220d2b1756bc577251120166798bc95e2ad5d8812748592d4750e8f68c443ee7a226a124ab5ae8c522ef510b45d422168ba3d6b25a58813fd76c1))
(br 88
(k 7 12 0xfb10e46b0413e48d0ed310e8d3c67a4db2d2b0d12a23acb50814d2a27cff48d36c11064db2e1a1f51d1370ce8b90f393e89cc8c9bc5e3aa310e4e5fe21e3acb68ad48a848e1ab560821b1746c8c23a8791ad596f5)
(k 7 11 0x45e1e186467db049d0d312a2a5032365982f5045df70d608a0a2b2308ba561e7d87b456470d11591bfc23f157f895c544aa5725a383e9a24cc552525646f165ab422b1b4a88da464c62e95518f146c91a2e4e48ba0636474951f5e23c53aa368845d679cc6cff2727b94615aa3a5c3582b5))))
(br 127
(br 88
(k 7 9 0x344508a1273196584395621da71168ad446420da6d12859628422cae2849543b2c27b392231d4788f22c832728ea1d96d15ac5441c99444699f6a965845e3269c1c195f6c12327da4627c84a728745da6cb4a8a33048f841d2d15a391f45e721a7398eb2d6b0d)
(br 82
(br 98
(k 7 11 0x11d69c1c509a6cb090cee7a46cd14866a34e3aad04a696a12ae5ac1123998977d88382b50f1f65d2e8248c91b047db2e6a48ca30a190ab63b010fb25717519554ae6a45e0e28ca0c855af10fb285961e307242cb29a8ea84ba236a1a1d4d504a0bc4a6a82d30fb3450e53c8c18c68a1e825354190a855b15)
(k 7 14 0x183190a3a3e8765c045d91948469aa4bb65c7468850ab5761168ba344f4953450110e90ab6462349f518445418fa1d06fb13d2660268ad44fa324a9414855a107212544f87da3a3a8768b4c3d82c8c691d05294392a23b3790a859715))
(k 5 10 0x2741d62a86a3a13315476362e6226890d60ad48088aa8e3a28cbb40582c5)))
(k 7 12 0x4ca2e22f193c60f0d0714a91a25532132f13ebd411b2ad4621d0747c456a01f69a8ea04ab5187d4751eb58a90f26f1d1414c51d5ac1dead1045d07392ee320659c8c68327c19cc64fa6d6a2ac2069a7d1475ac35eac1))))))
(br 131
(br 94
(br 98
(br 120
(br 106
(k 6 11 0x12f226f3097a626f1ee9e7d024d23059d91324e5e4151348616227154b5e68b1e6a70791be524ae2a4b5294ae0a24cbb0ea25d775b21ea790b0c1be5a2da89cb505a08ad12ebb90a523cc489be6317)
(br 121
(k 5 8 0x37ce6570507b1bc4a976624c62e95c5489939958a714f132543794a89a8e2f2d)
(br 133
(k 6 11 0x344c32cd13192a3116ad15d459861c449ab5a2471166189321ca3255a22562f390899ee9e15a4acc4bb1512264961174a79168bce4f627317126c31228b38c14204938b8ada4da21c5870d)
(k 7 13 0xa7504a09414392b37cec389261f48b3dcbc29eee14a691e491b090119c913792109ec3d272f38b0c5d95a3245d9ecc3a788709330e6e21c93698d1295134dcdea30de498949bd46959c85d8a9210bb2ed042947b30852a8cd238871488611c481bcce60a4b5314e42354634c46a8d0e4e414c5f38a352614ea3272d33d8a31c5875986c5c498d322a90a4d5a242fb24298a5317518911c586ff))))
(br 130
(br 128
(k 6 8 0x24ab93fc9092124861c6cb99c8c91be4aa324234c9792885986d38d8a7cb497c844bc9479a1697ce5727b0de499864ed0b30e3629cc31526f4e9fe71)
(br 144
(k 6 10 0xd506f459c461c3c5849b1bcc22e4d58a84a972d54b8498de710de81126b99c99c51e1a2343ca55aabb0be2043da764ac9)
(br 160
(k 6 9 0x2c2812742a4974ec94256a3c953948ae43093a5c83dcdeb948a8c9294e153254e92b2a69fc9572f307ba38973788d308672ec97bcd021ac9b136358be6f05dcb64a2fd84798de17c7d49ae522d5)
(k 7 13 0x25e22e1611653d4de7390de26c2fa5e619bdaa4343ecc32393fa7a1a6f3891730c619bc810c63d9263cd2f45cdeb99ca44649763888b30c22e2a714952224cd324af31022172545d72911e661895499172172530da60a312aa724ea697986671175ca44de21693649c67361))))
(br 100
(k 5 8 0x1ec710a39b8e2ff0933cd1d329254e831947377fc2424e6e24e36496167988728dff01)
(br 105
(k 7 11 0x11705f33c2c5852af30a39ca16505e6b92ceff03eab52e3cd3654d2b49b544ad1d2b62e505e63cc4766ead7f81e55a9724c52d5d90a34908c295096cbd2e49696916ac24246b28e88111d2fa4c2344b9e52221ca368d662e18668a4e161aa38c7498a426889338ab5ff0d040a3b3f2365c90321858b9255e60a592f2d3ac85ff01)
(k 7 13 0x1452e50d42c86c5c56449c2e1a4c521405fead030c933fd43909e48b9fe61246121fe612e2aca52912061ad51092ecb312986879246129325229e2a07994a5612c36a8505316ac25e70f17656b2e5c92b12d61aee1a2b456c54958619c6521768d11a7590c35fefb)))))
(br 105
(br 104
(br 127
(k 5 6 0x2722b65f6709524d5a7509324435926ad3ac7423b45499221d49124d5b0d)
(k 7 12 0x6125d154e50d256b3a42588a2a049d126b997820e8a81274a2a4b0d61c44a292b2b612255e2297474ae4a26f394ac51a0c9586b47e729525656bc43d85f49ae62a4444e50288926a3272b11392b68a4ad3992d661a2d515065acc363b170935a91f4a851cde3a4864a1732d1534e97325888498b551ce45c52624c8788d2e1a16641a9497a8e4c52643a550d7883aa0456bc412aad49ae62b0b))
(br 92
(br 121
(k 6 10 0x2631712ea2c841f68226c3ea4d621f54629a56a34f14a83d95a6aa5c9524cf31512f283214acfb0522228ca242501b493124d09297113c89b28c9340444c46822449322249d760b25)
(br 127
(k 6 8 0x1177890b80a544e4ad4ac343a9014e546254932126356c548b9f70510d3aa2e4bd2106f96d1e12d5)
(k 7 12 0x24a3ec45050898a887a264a2460a1367da57251f70505d959314db55272f08321a916a95320a78ce4788694ad1c915190d3c43fc44435aa92a0a9128a14b5064b454189129d1ca2a4a2c4a38a8914360b393d88aa1a754948aa0a2c61a4a67221b299597d2717105a39264944952e495227b1251071786a4cc2254a305f4092f889ec9fa2e4fd1741a4cfb0b)))
(br 86
(k 7 9 0x4744f5e226c6b6acbc17489c45aa4550d355e21950d21af149c5c444ca4c5116a9214461a27f2f28e5290d49c5c9978c2c4c8958b87d2662a175310bb211229885d90c241e62a26642f16abcc356122561a808d52130d11796bc50124897a5b0925e6aa4ece2130d21a6a8d538c44f1404eaff)
(k 6 10 0x9ea044ab5428e1a2229d2649792898a43251d4f13552a4c495494f1048d4e728ec344c92ad543c5c4a8fa2547d9283e8ef254c8f14c50d10278c04808ca51d116ac950f0b))))
(br 133
(br 104
(k 7 11 0x25a831ff4b26ea5849cde5a92c0426ea39c92d494b8cc44988151ce6970d0835189512a8138c541e44991c1f46b4996c834a8ad08b3b96c569468352889906a5132957694b075b2c861a25e89cdc90a265b07b3a8ad358a324cbe1e5674b07d43440a8cba48448ca4e248490a634b56a0e2af1)
(br 92
(br 120
(k 6 10 0xf32ec15150834f841c15113dd3c569468687b1c60a0f644d5a38d25214362a8b07b2cc869218aa0a83a390d2cc989058697d271702f9e43c93e835185192b0d263155683b96c9712db8a0cf6ed)
(k 7 12 0x831da9b226484c649ab418cb386916d50318f7491064bc844852e23a05164e5497684ba44236964ba7c146389ab4790889ce62e27d3f0c64fc8686833e89b2c44ba5225e729108b90a5235471998b14e62e9293976a0e1a0ba5c4e26aa0c92a426aa5d6705))
(br 86
(k 7 14 0x20290bfcd514790a230d1da8d8ed7fb24293451164ccc6422920a590a266122691aea2c5062625e4299146324d68f945598a327f13256631796845c844ed4f3e91348517491160bf134c94b4bd13a0cc62a445178690d0a9c56964dd470eb5389cc5daf1)
(br 120
(k 6 9 0x1153b4d51298b96a24d164b5da264a3b544cbb6629511b4860b0126e41821cca3ca55322d420e8f0525a90c44e30d)
(k 7 14 0x9d2644ab544957643431a4260c9696204244bbb08eda5c35010bb5754f4dd47b09e63047135697254184092290c9490c35014bc1482a2a6089d3566241511928f7414186923898224ced9887512a611940f3713090e7188d2e1a4749d46e02b51da1053ea041c5266592882a3a92a0602c9)))))
(br 161
(br 127
(k 7 10 0x16a30d1d82c044d909445013184cc55093b5921070d2631514641c45f61114aa5f2d11b151068a93253b55e2ad1aa7d84a8ed31cb515788234714592c519069f08b999da6382ae42c506455f625e61c55e2d1)
(br 121
(k 7 11 0x14790bc41c4959ea0225d3a20a956a915354349aa9528261c05e2b31214261e27a5d14798a56908990ba52a2e5f15088a2c8e22c992ecb44be62ed78ab420c8d14e798a88fa2ca73b5e24bc3c88b29e232b0f74584da5c83998469347953c860ab9)
(br 97
(k 5 7 0x9528b0d3b42ee1b050a582c04889115a939829e2b31457da3ad1)
(k 7 11 0xa4bb43ecb5389dad122a43dda2460ab91113b55a2226a9daf129280b241a60a325058e8f12d5aa715990f3ec4dd0f28de2ed689010e265354292ed788f112f116aab45a8f176b465e8720a0e268ad4ed1da2d4e3058684bb453a1115a9c487a0a95109878599070f88ab5aa21e7dc447dbb4a988b1f68e1e4713ec218fe319f62276c15729f))))
(br 84
(k 7 12 0x3da0c43e1a931453b505929254154586894c34ed416f6c30c33fc619e67d82c0424df67887d9e3111e2ed3d9153c5e624cf36a86324c499069f0434893e28e9f4182aa449da2e8386899a449f7d9ec94a2290b542db4729cf62bb251c506f382ae43c5da3ccfb3264a6a8f124aed2227686abc62e830f18bc4c6a99278bcef6ad)
(k 7 12 0x444355665cc145a9920deb3828ed3543562276d2c8694b389aa1c48d5cc1482a52f1a9a7c3ecc9889da2060a4f9056a8d556824e4afb354ed038a7df7055ccbc52ced355e28281d6574b7d89fe0c63518ad405113b4d51f70d10d5cc16661e2ad15549beea6ff1fe6a96a64892ae61e1726aace0a06f4fe272d48490a232b1aa4868288c7de2f3))))))
(br 106
(br 89
(br 133
(br 144
(k 6 13 0x25532618b925cdf053c451d2e2ee3230c4ba645092a6098a5c9be0a7887d6493c8c992788649bc991f51d2e60a650b9828ad8c91d132ad64c5449592324fa438c937932d3)
(br 134
(k 5 8 0x30d432d34c4993245c931bd2a1db19284d323a56ad50f4b142a3881284c18e883132653057705)
(br 164
(k 7 12 0x97982c9102d311316b4b8e82e96a64d2cbb14240a5e5a3244aaeca5a8632ed0fa2d4c9389192e50252c318c93790f1350c5461876c65314b6964c5294b626f113225ca9619726487a8973eb244aaec5d9e6b9409e23cd1d23a3eb254305)
(k 7 9 0x64cc44c5a6f519221da7112e29784a90eeda5c644b47695b594392d89931465294b4ed4abc43d5612e652192a92ee33050c998897325ea193318a8c92a6a7c4c2550250d2e321db191424acb494a620ee37d5d4b96c4de2584789bc2eaec8cc74264a1a8b260b17))))
(br 121
(br 140
(k 6 12 0x284a93c6526f25b4b25b4328a8aa973b050c544bd8d3b9ec7c9685ca4cc914240bb6972f12d89a7a4b49797876cbc5d84aa948153cb6971711727b41a5853d3541a18bb50456c565f21)
(k 7 13 0xa192b24bb142494f282bc451e1e5a9923262a29e0a2b495788a0a128a9e505284f114a50b24ff431925d83ebc4de16ac94ba6c92a52504a17682ec5642132ad3d4948a0a1c5d92bb5924a53115a2e92a3b6272515b217882ec841763aa105d50c9432e42f52e60aa92125d89520427952959be0a24ca51318aa0aa96489312549a7492a26a520a43aa42764a96a044ae4a8b92d2572537a55e2c5))
(br 97
(k 7 12 0x4ac445096a4452f0d12f05142f10a7509214e89f27697a2f1f29d2a20a97a862a2752178c64788874642847137c14ea204a38d68b0974a85d3b54222aa186a1e1e119bba2e43cf478a3321111879118ca544ce1b054189720c930da2ea1d92a91212a48ca1e954b838a541d4dea98289ea0b0f78849a9592c5)
(br 139
(br 105
(k 6 8 0x810fea53245c8c54e83ec9532243053c496a1a829e32b4a9bc5a895284ea264a521aa18e83e98aa524a992859287)
(k 7 11 0x324bb192f11da0cb419be0a788509bc56a1d92a90b9255020954ba1c8e8ea6f82843ab5e20c2cb1614f525a5a6e43a3c56a5d92c508325d2a284978e8a119683528a928497648a925cc9378a5284972a45492e78ab414a79a5895295062b52ebb030a94a16596ac9439335044f4951ca826123e973c44aaed3f19))
(br 79
(k 7 11 0x50464aec4a4fa76bc43b54282949648446130f2d48ab242e6968ac14e34308acbd21649158287d788b51114752149593531252b5925acbc5085096a7d9292a2d57305a5a6ca5a0a4143c67a7da494b1727d42488ad61a0e25c92a932ec82992768c95d9094cd2f492822b62b219783c8b95a992931db331264a666973c438876a85964a50f5cc56a719)
(br 73
(br 151
(k 6 12 0x15ac92d42b592a901fd927d192ad2a64a4152a324e20bb0f2d57351109879210e25ca5ca8982909be0a484811527164b143c9922e56a2ecc9a48c90bb3eae64319)
(k 7 10 0xc189b246487d5dc146486d1760aa90e24344b57321948548e3252e50d8884a8e325152f518254c360b511920b990a5cc90baf1948649c45385d3ed2c9b12a282755c9be0ac50f2829927890d41476bc4c954897324f12a2a098278c158a3c4889db4b21b3d1763063a64c16333b))
(br 151
(k 7 12 0x284bb142324b538d0c02ec96973f485151da56d0592a90ca8789756830a948aa8438a5c174ad929daa9648975dc64528a9828ad4b8a0aa4a564b144852a508b5454a9878a4a4aa528499142b58e8a52661c64aa924a54dea991323ea8592d3)
(k 6 9 0xed64aa4c520a325113b6971920a789294551d41686325520a98ea04a516a3ea7ac92964ce7aed8cd249ea0a2a28cd2c5dc15022846295250c16b22a5197688c9525ad2e230d))))))))
(br 134
(br 105
(k 6 9 0x94a84ac840a1e3a2544a926a92b29182b144cd724fd4b13f61c758a444932d55b0b12d4752b4080f34b48ae4ad88c5c29b1f12d5cc5d22244a1152c58e86312a7512b092d44ac5d5aff)
(br 97
(k 7 12 0x1da82aa44a505a18a3cb4acc1616204ed43d0554a84284958c86f27651e530f1fe88a43191fe8893354cdf0554b2c48851cff3a8de40cb5194a84a9d4bb176612049146428e714ac3d1a1bd152768ba529710e4887a2452b374644a68f0f5085da347fa442a4867fa841852a242755491d5093f489be0ac5)
(br 73
(k 7 11 0x20ac142c212958cab48589b42d6a12a2355329878a6bfc3b5770b09fa5909266849db4b4a88358cee32253111fe2eca9a3a6c9d9ff19125489770b82ae4476321524aca61e22c4ba9c4a952489be0ac5)
(br 65
(k 7 11 0x1db0f172b511525d722a61f2916d2a5965cc141db19658426a242632cb151969598785ac46324660ab94fcec5a846d2c972ee5a82832ea288c155232c2c50525b4bb1ae44387b21cb176902bb8cc5c20a5ad449fac69dc659645cb50632eea21d463a1cb418e9a14b96d8e2e2545dac67719096c46868cc1572ff043c655a296b51168b8f75acb490963192b2a38a937c15730b)
(k 7 11 0x1171969f2762a4c54662e2e616a119662936314de08d65a7e962e4911729f54c14568b94fad422d8a2a462a1c6f8b8c50f662d0dfe5315a22e7f89785cb4525fe85c144fc657245d0b14282bfd8a445093b42e622316ba76c2c628a125d055cbfe8628427e321fe8ba449f82ae4ac91920a8b23a6f85a2e267057fb147fa2e11550bb63245c9f82b2ea663)))))
(br 139
(br 98
(br 105
(k 6 9 0x2440e33d1dca713d649acba8728219c75324a8ac2918291548453adb2d465e28111a51e5a4ac918292b28a96bcde295)
(k 7 11 0x1525d8ec141ad5af13248288764b2c84a3218cbb828ad464c9414ba11640c14871bd97331425060a102590f74b789922a519414c93c4df1323232d92254459bc8c82d9de4a9692d494f74b78bcc649e210ec9828205528aa8416502f10a9438a93bb266e244c925a8cc7c4ac252ec3))
(br 105
(k 6 10 0x20cb5105488469e49e9747d4b8835088d20c89a0a7b549051bc414ba634aae45089d25ca18c91910546ae40d7113dab43da85521e74d2628fcb43ec152acb)
(br 140
(k 6 10 0xa4a434b1daa911a20c633cd2abb0c641882a429991f25ca9b1a0d3e3b5e625447a6e41a34205e69727d76b913a5695225ca912e419e6959884bb0cf38f84391a474f34092b4b25c8eaa542cb)
(k 7 9 0xbb3c432dea4c5215685dcbc8487988d2d215c8f50bb7acb5053c52a8d0f14158620d516483dc4c2dbcc52d3ec956846c157222a7ab24325ea4a89ea3b5150c1596a91066188311aa964841bc4c95688aad420d2e5acb4489762427d41c15730b))))
(br 144
(br 79
(k 7 11 0x152c326c464c2464f13e932ad2a6495e6618f5324619e70f0b12a5ea4a8bb3e8a92354305a888ab0c8494d61bfd051310fea1978a0984c38fbce32cb0de4bd11a19114a45487ad051546bce1e08d4595d3ed0e0a45493212ff11a454fa99c1498a82a189397a3e2b53d99bce32b9)
(br 84
(k 7 11 0x7983cd029d252829e68d50b0c7889964ab44665e859fe0bad3465e62360ab922aa086b69905324d30ea495926f15a8b859330ded37f8699923260b4f1e2829752634cf123a752ec21cd63bb2586c50c920c4cb4dfe21e8d1e28ca0a833258615aa69535364af112b50c142860b511063b8951ea8d3792547c7acccf6d31419987722c7f97c65e6cb)
(br 74
(br 120
(k 5 7 0x42d32ad1e6a709894e92bcda6cb0d3978d3859fec5)
(br 93
(k 5 7 0x212ff3ccc325e619e70f25e7fc64316164cdfe0fab90fac54994314e8d7983cb158705)
(k 7 11 0x11a628b9699d432dfe85a0cad23232da6f30b90c395b160a15b2f3fca3bcc56865cb5e6f5196629730569d74575864161630ccb8c81d587056290b0ea5654d56bfc5c8eb0506365bcc32cad978757f8a5b2de630c2858665bcdea3143eae60b5d69984315fe41482b4d190de47ca12592f8cb2de61e6d3232cb1093ab158697)))
(k 6 10 0x97454f11068d42d193044b8832b4294ad99bce32cb1267f9058591523446c144ce2a50d334bc65e6b91294b9e28289721f15282ad0714695a5ca4e5e41456bc6160b2a5147878598ea8586c5))))
(br 149
(br 84
(k 7 10 0x94c3cd318ac913e6189f0d34ab0e521932521ec3979e6f512a3255a254d35cc446288aab532a08f35393b1272f15a4a8cb314baf39281758b3d61bc44a92530ca75089f4bcf330dea5049e9757224a494baf11863d9260eacb37d058b05)
(k 7 10 0x2b43192d0fb0541ae425ef54459625b0945487a5b11415728d1155a8ad3d592142b98287d3d4ad78a6c0a161b4e52798c53cc97c3c61a5e79b4e1230c3192661c3e222235d25c49aec1e7335c987431e661b4c24c6faeb160a1fe799a6cb1fe22c6f79b1462c95e295))
(br 130
(k 6 7 0x8f1514a4c961a8437919444b6d051ab91513894224af33253a4a437d0464c64da464aec945d8c364cf424b51388c350c74bac5)
(k 7 11 0x102588ff4194261c64174b18ea4ac925228632b91860c3509631d1e697cc61e4bd2518665c7443ca5a649430d0f1d14258ca592f5145568872e47f986cb4189332c4aae61e2b5920bab969c443d4769873d9484bcff9eb0ced8c821e3ead889470c543cecc312a18b4189bcc3255a30c6f658489bd8a1267569cbe4af1)))))))
(br 118
(br 104
(br 140
(br 97
(k 6 9 0x14697c542a64a9d0cb4954232dee751964a49cb2dee4e56251a94319068a92e3fc7da0672519373ec9720d0f14d58aec18d2e41ce51e95)
(k 7 11 0x44cf73aae49d22a21cca52d1312e13b4b41accb93aab44188356834d2d769512f56a4a274ad2a87faa6cb3dc5c9962e5672f3a88ba0c37906a325e28d4ba9b2d2a9f1ee4dd1b226f156885a0d464ec244979489f475394093b2f23a4de73173fd96a505d8a849aec8311741b2d2a20d4ab1))
(k 7 11 0x10f0953d45899672fb09f87852d2658c5df6bb12a5d94689887528ad1724aaed264b45292b290b3a3a5e2cea7254fbc422aa13ecf1439fe3eca14fd0c27c4a497c953ac387897c448b8b19da83150832e4f64cca5f60c397c5497a26478ba4cca44aa2624e5e61c95e2a921a2c54b8e8bb2ccc392859a648f8a93752d152ee5a0994a8a344cc352cb417499968ad15389a666230cb0a631797c55e30b))
(br 134
(br 97
(k 6 9 0x4dd052a50b25254bec12b2921d054693b4a4f541552a716a41582b31f68287ba0b294b9e22743296a3aa0aa127e99a764f91126e9fd353b4893b9ca5632cb)
(k 7 12 0x18c78a0b0b092c1616b308ca3572598b97f88d8b84aab44a8b3a5bc4495730585a4c2cd42287055ca7c42d177a89dc648c91b175cac424c9f879f68289f16a82bfd361174fab45a87fca60ab946822e832ce96b50b99cc1616c1094cce0a7f8f126cb1133829e29f13e475fe4dcfb4162e8da884ac44ff27231c5c9fa9652d338b9291d494a669526705a9a7e32cb))
(br 139
(br 84
(k 5 9 0x58a0c5cc1449bec5c95a2b48392bc4a102464a9923cf13e94222aa13c55ac9)
(br 133
(k 6 8 0x27cbb324608f164ab4205422b48ca6295788b5415824151b1ea1f64a8122651a0a8f3c592b309541841a051e305663c5054f84aa3d62b9)
(k 7 13 0xfb26e828b3788a5a4df6bb0bb508f156b242ed427a8c93c55a12aad176a14c44b976f56587d9e345226b52c69ba547dbd5728d1662cc46a5423d2ab127d7225e20d263c51a95568b30d2951e62cc835d8438deb320e72811fe5c89d2e6965da7c1bd2ab10b327cb1418611624fd2c52de6bb5098c329722753e285024dc7fa1d2a8d6580b551994a140b2cad1222460a5aacd9319)))
(br 89
(br 164
(br 133
(k 5 8 0x971025ca848cbc416b2f4149547b0c4756ac108a87d92d4d0220482cec3ec944166e75479e2c9)
(k 7 11 0x22b431766495b191524dc28cca47b26331d2325d98228450c64a964cbc5491d8c8c94750f2a423c8164983511931997a4c2a53212f40b2d4a2648ca86464a9979154bc3ec96a68123c568faf164bcc949e232686304b93c5364a482a52b917678972f326664d4e329f0c24dc9d50895047a554a4bd3754d6b3912a974550278952c3))
(k 7 11 0x27c3cd2f3052628443ab592414c924af14fd444750e2ec9311e32d02c997865ca45aae41d4509e294a5597534f92f4149561c6447519508b9465370935cd2d6a3d440a72b94660a464c3788479e3131ea8cc15930b10b4bd267998624a9923c78ab592a9))
(k 6 9 0x1fe78ab44a9ea8288da33051f72517542c324a24a94a048f7a8f13d4979e6a084f9e67d78c955ac91064a51946879c153eb9)))))
(br 100
(br 89
(br 98
(k 7 11 0x1275308f49c7424b2147891408811218ea3d272f1024851e0a938994f10da226428f82b0c3e926618de12f47c96430b0e22b4809b4a9479254a480a532b20a8ad4d024b43f93d34c94498de2d49ec94d261cade2f304495a52a1c4151d38a4c9c91d3893d47596913284b9c44bb2d0222692925b0d2c174c69716a6194b8aa1337478c31a411e6930e4a7d0e251cb443ab5e317)
(br 86
(k 6 10 0x8bc544990f1d0938e8a923254a4e5e2a62e455257988a8a31e52192d4e168f12634e2e3d51585c6c4993e21c448f2f52a4d38b9154947f799151328bbd616f1)
(br 90
(k 6 9 0xf323a82b0c40a7c8e93e24de69b11d3283886d49c74c34791722b0512694aa71d40c644091da4832902878bb4c3c60a1154652936c16ba09336a3c7aa065a09347903191ea47b063b0b)
(k 7 12 0xf311e78d4479a6c8b9e625e9961aa4d31021064ba04ba1fd2f4793252d830b1427a850a3242d199bd75153d44562e829e73d119438929a68ca1d461a72f4cc74ca24af307f2a5e649cbc4662e2131949c7490b0c8aa3a525219292f7a94913292c86030b4792d1a72522e85bd5e2a5))))
(br 84
(br 98
(k 7 14 0x4bcee8778c9485a52f511324ad33d8de4990e61c7444d0105d409e24ec94f61e67d478698de7d9ec43b0c9338c141be26499fe09d828bb257992f0e265c15872b04a49d9983c49d82b2c4ec95a67b1f693979330bad31a6cb7f9054742760b258590149440b2d872104ec94ee10561a5c409e28720a8ea4ce224d5a1e68724d1e25d9717)
(k 7 12 0x494f661c1480a2a2027d23222e3c52120c94fa1f67b30d429d82b2c25ea99ad0224a9fca4f64a49790e8ba3d1a42c9cbcc9f4d84a4f13dcbc58a0ac33cc2448d328414b11aea27d40c5d96f508742cf30938b89327ea62e86b24c834391f1108724c9f8b87f1ed1321de61e67d97bc64a23cff0877fbec23c98bc4ff90a647f9e247c5e2a45c21cf397a2e8f3c5eaad))
(k 6 8 0x834688d85bd413ad3829eacb05d2f89724ce2296f311a5aa4cb091f4bb0d1e21c61a5d96c51e211af55088ca944ec1478bd59609792a7484a2e20d6a8abfc26e4a7f9258b890c54f585bc55a9f)))
(br 97
(br 98
(br 130
(br 134
(k 6 8 0x139244bb272958692366e2ec4ace4ba431223884a9c491b0a4c535222ed1da8a424aec2ff01e9c61e338a12e24a9c4ea14e4aa8c7f9334ecc69f9c5226f)
(k 7 11 0x1d4f111e910a547852cbde32111525cda1c49123c9dae88925a949c42d886798de690f24492371788932949d90acc29438a4e724e875234284acc84ba52ddc2ecba2454b613cd1e45c4de025dc85fe951e27f8388f6ff256879765dbb83fe3a711ff210ff3887565cacde49437cade6a9))
(br 142
(k 7 11 0xb546448b4c5aa2c23d2e5aacc21f2f4888f50b4432d2e485a6a91429096634d52484a368a944866e19638cdd2121f0d45a343cc7fa2a9c9bc37a5e5a087389be6e54c4dd15909a32f8789c8ba38cf437c84344be38cbda63de3281)
(br 148
(k 7 14 0xf11e2a91e2699ff2b25e51b444ba6e699f67888d12e699e27d91a930d38a9ea810f19ca4aa5978d151a7b171ea275e20db3952838cb4ea12440ce4849ea7146c84137509a68f4a9395187fa86422b27fa849112da38b1a56d33eeb21a7598583a8fb5da55fe714687123c871392ed0f38cf412b7dbfd4246c85030d)
(k 6 9 0x1192b629cf3151772140c5c9f94d908959a2406434d7f8f11e32b7985dcb490ab2a0c549b9a70946448448a8ec279bc62ea5))))
(br 104
(k 7 10 0x1ee0d3a2c748c9d5620878e9d41d6aab1549e29d09978887aa44c93ad38e899176b10bb4c8bb58cdc15d9bcbd32f112a4bd32d385bd47d92f78890d36320eb53097a3e4b1124a1acea41c5da634c2c50669a3ca385820e5a28da627280cbde30b7a825d631906b4788f909620fa8f51b4e3aa5)
(br 89
(k 7 11 0x11110d88ad44f50d2e90d1e29d88c148884e582799760a475110df054e84bcf740c750509d2e92a4b51d40a1b115a88fc544793b054754b191e209950c352a2045d2650d3c53a3c54a3d515027e52c12661af75a832832ce582951e6498f1434deb509678a744792178a960b0b099948fb889114753a1e2997a91146488becf1528444ca24d110e26f86a543ccca78a94499061e65d37a760aa9)
(br 101
(k 7 10 0x11d1398bc149087da062e9cbd4f10a35a9114a82cad562444ff8292e78c345a9338284ec16422744591d4a502b513b82929415fe25ca99059dce6229586c644662a21e8cc748cc4441ac4253197f8235071988a561a3ccfb3c5ea0837f87f9d48386a542ea227f837a844fc44ff86a347986b20dfe0d6891f48388a743e9ee106b135a960aa9)
(br 83
(k 7 9 0x1765a7d9e2f513a22ef54151b0d16288a0a3d45da1f0d176a1c151a2230d0bb86c16323d5172ee3789d90a2e86c15a69504aca42652b118690d2647fa57012549d828bb3cc0d658d4e1e69c742c4ca4fc7137c15eaa9)
(k 7 12 0x454ac88158c3469a9445e2a0bb4aca420c699ad2ab186bfc1770d4687fa7c9c9ee5da56320ea4e9c553051058682c62e82c344aa3d7612b9b9071778882a5443d378e89f11e4ea560b2143686204f34741f49d38c155212b94952f36982549712a2548158a0e5a20de24766e4760b171ee4fd5b3c4d32524c9a658cdc23e7e9b9a695ac92928a4a52b5982c3616f5))))))
(br 121
(br 98
(k 6 8 0x4149695392bc44a5258289485da6c95e2a912524a5b13a2cd026f828956989ca9c4e60a94c95e32b12a949fe8c9a64bd291025843791b394acb40ee6f34e5e1bcd394c95e317)
(br 105
(k 6 9 0x2d4b91055a91711f286527fc854a1fe78973151970558a54454f506395c14484958a9ea82a9420e2a82ac596a9)
(br 101
(k 7 10 0x1e321242b11e282a7c4c9e25296a21ea52c5ea0bb4f9f4a12ce0b5122a7a899455e22942c68e55452c965e4a4b9276672104b8de99ae89f2964a234b314a7db6cae0aa90ff4455a11a4ec8533829052d562040a865f0545c8e83dea71d408a94eacd4b19)
(k 6 10 0xfab9909669508ca8414ea194c149688ca7e4af159a9445d2e2a4b3828b14788d5cbd40b390a4a9978ab4528b34756a2e5ea17343173210815aace0ac1))))
(br 88
(br 130
(k 7 11 0x2168ba55eabb090a55eac10bb17717469164f846a4d2ab90ff4a9526984abfc1f65ea3863a98b9276669f909392ec8e8a52347da5672255771911a378f541aa44e9721d4834ab4e2e177191192a6669f2725d9392ee3220c6f54939445a71711a4593e276fb45d0669bfe1acb)
(br 133
(k 6 12 0x45c5092b0d3042561a7aae4509a610620d1e23ea71d11da5bd42634d14d38c46961c48f09f23cc2518934454d8c87d14b4f9271dada0e730d04593e81388711751729b0d4188347c556ad1)
(k 7 10 0xcb1a65a8d309ca0c938c88324da6b568c74658255965cb4e2e13969ad45a8b569c75a31511934ca9658c1232b91191fdf6cb12945d96d34a84d91611b5123b1941b2c23a4ee328338b44475961ec8ea749368b4d6b0d)))
(k 7 10 0x56aec2860ac120a2730515382c863220cfb107055490547490a0a9523a20e0aa969b2c3e8a9c2c41b4e9a56919075439061ed5ad365897c6485ad425e6b14252cd68765b4e3ad119669878901a68fb1768d82c840df0525af1348f12ed1b174a8cb5488eb4da2c5))))))))
(br 123
(br 84
(br 101
(br 97
(br 134
(k 7 12 0xf94746aca42c4814e891255aa5552e2731d1614952b29117a887194b54ca314952522982e9ec819eb55423546a9948bbd51b0f2529da7288bec8e959928ff9491d20d013b8832850106941c467a1633526e6f7ac144de0a26b0f4e62e13a83284a6a728d7f89d2562319)
(k 7 9 0x1014648e90f27ac97cb146494252d179ea4a49622d50485aa4866f0f8e829e838d9ab0f252c98bbd48b8834f63613b21444a19291b808c94749b8a17fa34324839a8c920e428ba763209d9aac50111a3788d274d541c85eb05))
(k 7 11 0x2023d5630518a7a87da569d82b24107055890d25631907056a8c53550526689aa6315316a9194d5294c4c6f564c5c0de8bc15aa314d564822d178ec650521a22f1982ac462a0ac922ed541bfc648a59288ca963a2270f6a846c851d12b4e89d5284ec85ab2504ba2c6f52992998c90dea595c660af3))
(br 106
(br 122
(k 7 11 0x48bb61aab1db0b243231178692345e430f129484ea4851b0521645e4610e8b0874ad07178787b22e8326e959be0a22d1755b1448c8bc3d054190d47d421070511d48535a9a2f0f53b0c8e9314f49ec4e2e2626d1318bc758a2168bcc55ac9)
(k 7 10 0x27aed1fe24c6f51c3bc2c509514a522ed5587f9298ba0c89aac959517692b94a4e1e2acff1bc7fa2e8f126a710ba18638da6c50e432b82c3448c479069eb262e30e1e2829eaac2b67aa11179eb2626828870c6c328e484aca863aab050c5c874188323d13558419947fa85870f10626d2b3192b204ff47c161ac5))
(br 86
(k 6 10 0x3ec4fc6492a3297284c52028689ac050d4685c8cb117daf408323c9d9ac85da4d6023fd171e7131e621e3b0162859906899f73545c80a168ba3deac9)
(br 121
(k 6 9 0xff2ccc92e60a11a50d2b82a9d7b0119215664cd61e282ab3262626aa52848e91311f4113a8ec666aab11e4eb26022931b47429e6d24a9d9ac645e88329b0164cae0ac5)
(k 7 9 0xed09d4360b0106541602bd08376b4414a58a0dda1f244e3a20c8ea02f992aad8a203052165262ef525e20dfe8593d4748b55a2ec564a3c80886bed664048bc3c7da0ab37a92520b015e8ed14994a023b636f5648fb06561bd497bb5a299)))))
(br 75
(br 101
(br 97
(k 7 11 0x95102b50f29d1534ec84d11023b4eb0d1ea4a48ecd51720a8e93594a230d5a90511734623191177a92a4450d0eb05598f568cd53a2229ac35aa7113a6a919192a690f325aaf58b820491a6934878773a8b248ca61a8d040ace3a4860a8688fb543bc35f235487a3281232c921e3e4f5649e44e8f56aa962ec5)
(k 6 9 0x15a8d768b36489520c8fbe44688b62c35aa8716a7a9aa19313468c93558b1716a82880ad59241420566b5296324d84660b21064cc51976c5c82be51a4148fbe5aaf3))
(br 106
(k 7 11 0x85a3c212637fa174322e18cc3123235e8c942461c3df223ec33fc9584195331cae5a7b2160791226396c25fe61d0c234818b88314dfe43d568f86b149192343ca191b05908a1c2e1a8b9176490d42ca761855c8c619570f2464be87050c320d031718645cc340c358af5)
(k 7 10 0xc51137caac8097a14a58ad448d36bd688434ed58b451f111865390124a64bd4829015a9927117a325eb0b598c3294ed166bd1ea7168a6426dda3e58a113809117da343da6c45d0b869fec55e8a1bfcf510b45d1e7fb1592ad04eacc11eb559b2429d1a4daf602f3)))
(br 156
(br 98
(br 100
(k 5 8 0x47c2c51917478915988ba85967a890a2ecb7dc1422de6618ab27ad58b8f328a6ac5c9eaae26f9)
(br 106
(k 7 11 0x186439570f02cc84c14c6262940a66198a361e0614a89b46c4d5647c2ac91bcd179e95b1350be4254916189b9f2c322630c519be6f0b10287c5d420c28d28e26c8337a85570d095409427a88d06145cc32566f3aa844acde9109b1bcc641a061b05)
(k 7 12 0x6591f0f11ea122e80c140b397cae0a20250a050f20295c15f2f3054d1e51c366e14a8b25486b05f6798f309b20d82505473705346823d16f38793b86a2f1f14f79a2e2828b45d1e30537137caac598ab7c90d1f252aac5091aa721a3462efb51826aa58dc14f91174689120a8d1f2a131c3596c32028689b8df010de913ce0a40423602f326d56bd)))
(br 94
(k 5 11 0xd52ac26ca32ce0a28c9b55c341ff3507fc8d2a3fe6a286ff14661c360aa72e51a55c04d1)
(br 104
(k 6 10 0x10d3d42958221a9f5688bc2cb1478ad1727516261a5485a6e7fa96324bc29491254cac345c9b0c34a8cb1971b5283aa4c9f5cc65f6ed)
(br 101
(br 100
(k 5 6 0x142d508d44bb46a9da355f2ad06d828ad76c649a986f5)
(br 70
(k 7 10 0xae9e7051da4660a7a9aa568f50f38cbb43ce33054ac8476a0a08358987051fe5cbb6331712b4662e45dfe20a54e331776843eba76bfc2860a87c5daa12a22c94d7cc2653d42851613731bfd174ac647761c3422679b561e4360af9)
(k 7 11 0x2548bac47aa944a8fed51da1daf345d4a21a76a548ba95871912a11644a948ca56aa544fa1aa99063589869586845cc34a8619fe8ba5632b11ea3fc47c5e32a541c144a859cbc52c5dda3b416283829da9529586fb086a32b1232c38295a0f336c154a3e44dc35aaa1)))
(br 92
(k 6 11 0xab22e031a6c7782a361aed22e48ca1c85ea24c9f21650ca7c2d0705117419293b52612222d370b1ff4382a3412d28e266f859177f91f1ff4326d3ea111a3d61642d1e3b8ed4daae1ad5)
(k 7 11 0x47d0b6ac3482a1afb14a12b0d7d8285ab0d7aa9c28532b31867687cc34529670580911048c35865290d46c142b61a59bb5f60a14744d4cb0559b0c23d053ed66ed086a6e0a43542d57ab04465664642cc9f90ab5da2b4828c34be3230ca52b66a0ed3ab0423e1e992b48d88f5295b3585acdeac9))))))
(br 48
(br 174
(br 98
(k 7 12 0x87b2d25196ff0fb23c80946f99284060b0d13726e3a80be582ab0b3414ff45c8ec345a942f965b0c7d91a4055656af4469f25e9663fd5a2cc52c144f63ef903e6c26347c5c7cbfd96c9053a34a5325138b8c95986489b55c057a26c64a3c26d1743e3e07146cf626ab7cbcc234ad899352ac8d4ad2a0ad89a357a82905141648ad50c5dea07787c7c46943137c89512b0528eab2628d0419beb2a3a861ad5)
(br 101
(k 7 12 0xff3cc256b130d2b051f63cd42ed1eac919286b548899248458c360a1ff0d6a9c4808d5569054a90595864c7c64bed318b9f212b7fd0e1a8d050e1ab17f90520b213e5e69b0637f8b318c90a35e623a87c5c22d4641bfc4590522eed4abcd62414284c646c5c18e2e79acd9223459ad446a94889fe414ed7990d87a558719)
(k 7 13 0x42d6aed0952d582c31f2828b5618ad648ad08296af350d4eff2ad7b01056c35da21ac1618ad649112349b2b57afb20a2cc85c35da11959876a0b4386b058622e4be16b364842d42c3325aaf51da414ad3cd7a20a20a8318e1a9f6aae4568c113ead76832936bd1824655aed7d843582ed50823e1b113fc27d3649616f913542c9b88af56ad1)))
(br 165
(br 101
(k 7 13 0x4660af312a7a8a511e8d0c61e72d3b56261a56323546aa0a8162c5c0a531831a3d8b176484ae32a5101629dac9798ed14a76c64c561acc4683b633170b544506ff58831d0cc56a8ff4a41d50f4ac6435522c51118b8c68d61c346189b12256c65dad10ff4d90d28443542d520a3ce7a8e8a192a9447e7a8eb258af9)
(br 106
(k 6 9 0x3b42b51e0c6ffa1c34186958b849ae450b0e1af503d91ef54262e5e861a84ab18655c261a0f34a93d43542832561fe838f9172acf389a3df2c5)
(br 96
(br 162
(k 6 11 0x27dda17a50dda27df2b559c341732b4f9667c8f94161b0110d8289b5e89b76bec435862cdda08f85acd92f51f26190d3ed7a3eddad11f226e89be556c5)
(br 132
(k 6 10 0x1054353512a568b186c64192b37ac2c4a8ab5ea6c7da3455b144742ae6abd809f66887ca561a2cc86b0cc97a8ff11320cf37caad8a6d)
(br 180
(k 7 10 0x80af426da2ed4145689a9a51d5e84d686c34ac3468a1af531456a0a2ad8a325ea2e47dacc3ed3e52b45da4057a11aed20a7daf43d88d28686c32ae1a550f31729f958fb3d62e32485a6aed599015e8c57c8f92f5a225634622929ec8f1562b5da13ed12cd7b5721661d0e1ab5)
(k 7 10 0x1573580af44d5a2ed1f70508926d7a5691a2f4c34ac344358664bd455b142029f958f53162e1eac926aed599015e8c57c8f924abd6883fe5629c85a6e222f64a7b1628f0b95590f2b49f7696213ed12cd7b5721618c589ecc37fd0e1ab5))))
(k 7 10 0x2ac6490d21a59c057a991254057a4345ab2423a4fad61abd598bd14a13f0d5889327c9b5e887ac51eb568c4427c9376842d1eb36488d09f45e22fb202c95eab42cc53966bd80895226bd092aae26f916a2028f64acd8af3))))
(br 162
(br 98
(k 6 10 0x32cf9232f31f2ab0f9659e6c31f6bd22e3d52b254bd2ae1225679c4df2d50799136a997091ab2145879ab5661e60a68d6ac4df24257ac9)
(k 7 11 0x11121b0510590b5482af45997ac90b52b6027a888af5a33515a43456af5f611764b55ea1ea82c8476a0a7ac5cf920a769870d65a3421ab57c9e63e50d32c56b45da2d488bed7a9b1da2b5058689f2c4c33544a566c97ac2c2acb160852bfd9632de61e6b332c9aab59319))
(br 144
(k 7 11 0x3d4618c51ead591a84ab1e676c647a97a434bd5c8a52f455a3cd56288323295bcd970517a314bd828d117aad76bec599963b4d55691d534a6b2cad3558ac90869ea993ccd56190511afb5e90526c82a34828ff24a9ea9af352c65962ccad20a6ab2d92324415864f592cb08f64ab455a0a64b558a6d)
(br 132
(k 6 10 0x64a0a6a856b266a711a226ac97ac2c569ea435da5ea6c7aa3426aad648ff3cc79ac48bb25962b50d08f64bd44f8f34ac1583191e632d865e8f35582467acb2b592414c92adaac5)
(br 180
(k 7 11 0x3d50d41468cd47a8f965a34345da1dafb5ea6c6a966435a2354c1325eb0b20a8699615aed68c645e9a2475f286b148690d7ca46558c53450d3b632434c12f48697ab921a20e56c50de41b2e0a31462c0494a6af5648bd17ac310d76a6d19064af60ac57d9544743cd2b0595a2e1664dc057a24ac57c8b1216bd689170bd9bc2c42e6ec3868305f2c51f25eb466ab5)
(k 6 8 0xf535468cd4325eb0b1ea568fb7697a9b1057d9ea3e461c35968d20a869da64c647ca323ce0a30df623af9558bd3e592c5)))))))
(br 165
(br 30
(br 101
(br 97
(k 7 11 0x464809ea2d4a58ca043ed0f3f9194951141a74628c59289d3148d7a8832545a8c97aa0633171259a850b558af91da88876a4652244de3145890295166465029d418928591c652810713ba644088187a556a3147f9db19509171ea632667fa2e7746c3494a6a889ea12548c65dad1)
(k 7 13 0xed354f90637c88ea228cb25672f0465070558868a65190c641a35da2d410248d3511869ea8d142c56a823503132cc35561629ea2ce326364c5c12b6ac346899319095b561a68d0cc63e4d1286b0a22b11f21ec5096a6386b5506ff14a589aa4660a234c54945a94262c662e18c6285aa3e32a51da3151ec9598ad414b531415b35142c589b55f2f3))
(br 104
(k 7 11 0x3b4a192a642d5f21ecfb5e92514b1976ab42d4c57c9864045ac947d8815ac357a3ec20e6a42c9b92c3ddac11da2f4ed878296324dbb41327b30c9327e6a4daf5f629427d064d91eb11362249b3daf56b11)
(br 98
(k 6 10 0x2ac10eb36490d5eab411a55d0647be556c1202828478c149557137c9135e8a523280b2566f320a245055e92505051af39aa7a2ae4b137c855a54a19828d117494c382a44a38c37fa861ad5)
(k 7 11 0xc3182235e656af4769921830d618c111786ab57afb050e1aa1325aa3546a8d54ac5c25562768a16ac3582f520250e1a798ad444889110ef2f809e6b52224d91156bed7a404ad3cc4056a569ea8f648325ea8116a7aa3c16b0b768859e44fa16b55e842e6a76a234361c3582b302356b0d5591714346c35da2b57a45c55a22bd22ef523e3fc8b94d7fa3ea220c9b23e16256830b59598d0ba1c35aab9))))
(br 98
(k 7 9 0xa11017caac7c8b3648ff5eab420df2434899138092341be556c120a7f840c5cff648f911f7cbfc509230d61b2c4a8c9599015e9131928f2adf2f30c914195c15098b9055e91f1423cd5623593137c840982832444ac832e32d8b986a12268eaae1ad5)
(br 101
(k 6 10 0x3cc86b0c12b31986ff86b5410679a547aa02a58290134479a5443495619aa715a9013d4ad64cd445cd17f8b3798952448312af35883b5e6b364868a1aed294689da911da869e69561c64355fe9b)
(k 7 11 0x1f216af964ab43255abd1da6490d61845e1aad5ebec6a840b0461992d58b825562619aa23a9b2b5dac186bd4192f53ccc194885b251e13e182b585af447d82c386acc3d446c355645c50d1b0d768ad5e8bd22ef51514193644c838589598d0ba1c35aab90ed3ed3209f5ebec41a0221b434f885ac51eb5888435f2b509f1ff015aaf4ed608f92f48cbb55ad1))))
(br 54
(k 7 13 0x166873ccab03b5830d59860a0da30b09910d41a6ec159972182836889514b196598c2c52a3255a196c31a2b108f59b256a2acfb5e864b2daa710ed3d505162559e6b5608ff3cd9632cb96a855c0456bed7a9b082b05f6304f321ad55ca3411ec9658831f2ab608c95692b10d41aad051f2c96a92544c559930915664c0464c648cc15e6c5)
(br 69
(br 90
(k 6 10 0xc920247c945c8b127cbd68c4464ab450e1ad511197883354c918cc58b886d0dfe1c4c522e86c6586cb10524b111022c4e3196598a2ac44df232657452e602f3)
(br 36
(k 7 11 0x953446a8fb5e95a7142c6a97a9b0c34a8cb528c956c642f5f6226d55ca34569962aca1324a1a57056a880a34c941440c65e6c50bd3248d4c8bd32622798bd3255a44c5c992f56a8ff324f314ac30ea6498c569aa7126d96192cb156f311a4090d50b558b2d)
(br 24
(k 7 11 0x68c44f30fb5e992ad1362b632cb21a325ea414c965b5430d964145cc05e64150d6ab146197a3ed19658ad3548cbcd8a42c80b1593451863ed7a3ec56c65962b455bccd56288d1aac5648d51f668cd49b42c6595b1923415671798c96595a6ab16af090d132532344bd32622798bd3255a192f56a86a9927126c56c659632c44d5682992d515664a324cd2b82bcd8a5b)
(k 6 10 0x7a9a29917268c44f3080a357a1eb1964ab455a262e4c97ab54414d5324e20f358a54408c6a52b6324db2c20a50b0c23cfb54e2ec96595a173011567120a8ca05e6234ad192812268294786a85aac5))))
(br 153
(k 6 10 0x3d41c5865e8c547c945e9925c880ad5a3111da3ed7a64ab423d43868b9325ea3e44a9030d62b54404f962bcc618f31324ab0ce24d882b54c91f24abcc4ab0d8acb)
(br 183
(br 168
(k 7 14 0x68a65111da3ed7a64ab462905325ead510191a322ce0a166f564880af4c3325f654c0eeab899f76b0a5629ec9d8ad3262e85a3c24cb330df72f246405114356a7da3282d0c922a6b594c899f67b22e85a3c3b5057dcbc80a2286a3282d0c7ac10c98b883325fe4044cb2586cb105465965c89b07d40a3c5ea358af3)
(br 144
(k 7 13 0x5e9a264a645c9a3113cc5e992ad10530dead50a1388a58c936cb0c3325962848119256a34956ab14344c94c8d1889e62f4c9568a1ae5aa1c49b4659608f55b5464986cb628c42f60a3266a354bd4da16326322e51a18664b2c4d9434688d285054ab558a490d52f60a3266a1aaa13ed368583ed6295294ad8c850b54ab628829aab920afb1566ab151ac1)
(br 132
(k 6 9 0x1053543d60a64cd47da6d0b0a565868a95823255b190d5434bd5ca3430cc9658bd2ae4a2f48d256956a88f2348ca55e6c5)
(br 96
(k 7 12 0x3ec7992b44cf3b6a6c86a2282d0c7a88d80cd46a9f2c542c559622cd92254b379c643cc95a2679db536435114168640482bd66a2ad8a3d6162c44f966f315ac98c8c486a0a1a27a98e6a20288a1ab53ed364048697afb468ab62a16166c913e59bce3249)
(br 36
(k 5 7 0x990b568c4464ab47ab5420cc97f8c561b2c415196598af3)
(k 7 12 0x26468c4464ab4f3354414e22b6324db2c325966a95a79b14928d1889e63255a6a93526c79c6596192cb35425602f3628ac4ca22798c9569aa1c49b4659635461992cb3cd8a4bcf31965ea6c7d9234460b4320a64cd50b19656c646a864c5d9612b0179b1456312223255a799aa15a6a9c452c649b65864b2c80bccd51f63554325628f434622569aa286ff30d9620a88a32cb3149aa57017987ab5))))))
(k 7 13 0x4f5013d4d1068ad6225e9aa3544ab0c9f2f60a414d52d468af4ad9a9c4285da43449acc5c9669f3456a1dad152858b0495b2c5c8b165bcd2a3b4c956c64899a30b0c132d2a1564fb04cb0faf35a8f35689f21ab91e6cb6a9013ed7a9b0bd568c17d8d53cd728d07caad82324c3659132272320b431054acadaa1029b1028f1f28d23282a55e6c5))))))))))
(br 139
(br 101
(br 105
(br 106
(br 134
(k 6 9 0x82a5c898f244cf62a5629109ca05462232b4e60a8d162489422c4911fea19ca1c3fd4221279568a12b63228450ac5da9f15a2a61e0b1539be5624429e0a814d4ed0d618d3b8fbfe7295)
(br 140
(k 6 8 0x81296958fbfc3154a2b53e15a4b65679d2d2a0794fab4a51e6954bc244e92a2a49d14e955989d2543791d53a058b05)
(k 7 11 0xf6ad12b0cf394a98b052723151a3160a284c5ae9da4e41dd1ac9142919ebe424299172a914790a560a242446daa513e79a6464a4427b4152b1421c9fa39e698922950fa9e83dd844f8f73da393d798791f656a17cc942969504fd2e42ad2971110646818c57a5ab53f157f8c52e495a544a861444a34fab6131f)))
(br 118
(k 7 17 0x1051291a31d32502f90c91929d828c914a577cc940c959942818484eace0a2726b7fc644a48e992818488928446962952724e4ad4642854a4acf6969f29652d3ed17fc7c1ee3e27d5a03daa67c99d024f89f92853a0632a52c419c812454a4f89f58a543fd3ead0951d4654c9620f71f2527f887409ad4ad19c8b31424e6328123e9f64bec2441250e31a56722c4a113ad10f24aab53f0d)
(br 100
(k 6 8 0x28519212ad1f2b51121fe9f0caa152827e3eff56c54246123fc817cb144e89f52854a764a2949d8c8873fc812758b05)
(k 7 14 0x15a7ca0a9f2328f810ed12549f9ea6f1513d9cc141aea69bc642733b0d14fd2e2a8ec7dfe4152d4748e9f73d13d9c82067b397db144ae2a8eb44688d12bc95f2a5232688475a2f95a852b4447dfe958a911272688d17cad49ea560d64ee3f397fa561a2e49e93e5cbec7dc64106a94e8a929d1a4ac21e6a7f94f394ac360ab1))))
(br 98
(br 100
(br 124
(k 7 10 0x18c8d0614595c7da6e8711a4f49ec7d0e14b3d15a46c7d46ff0754392e548439f492a7b2152887508b6c55133d51ad50fa8e8571767a4752f0ba7d88d89d15422731308d89d152e8106d2362a2263a4cc21e675f0c661d2c449469986961cde7a4151d25e2cdaa9c9e631cf6261dd2b145b0a42a0cf498c74798a9319f64a08d2a4e3515848ad0446cc5ea8f)
(k 7 12 0xff091618de4f46d2b50e46bec568465aa8752887585221aaad05694a6d9e82ea3cd5ae985151869745c24449195284951990a941b5864384663ad537a851613a8325e8d8631bdaa8b23d523544e9a44ad6689cbc4ce3b1940c144492e2951e4889110e28309466de611231525d1606f38a2c6aa448f5494b584d52269723a4762682aa502f5))
(br 106
(br 130
(k 6 8 0x12ea908354a741c50e950a2116f53087ad44e28d12a2a9720f637aa63aa110e3d8a72728d20cbb21853a66671424a9d4465424aa0c46aecde81)
(k 7 11 0x1769ca1a8aa8af90f9a58f95dbd42065a2944ad2b2384879255f2971154b61a4f53928b2b2b443545afc8df2a10206967911a235869586861a5c4f6428d1ac4d47a2cc97b0d2e5d9e5eb0f10223b4b5087911a612a414f4b87a05ea20c309213c8614aa5e1319))
(br 97
(k 7 11 0x6b4e54afb0815096a46887a36c204aca503397dc348e91952c24469215288ca5f0f40bd45052e22a9ec3cf20fa44a8c43502955a87f9034d10f7f9033d0529033d9bc741750e3a89ccf5030d50be45bca6cce821d5424942861a6b0955291aa78790d494ff14292a963a12a50c34aca346311a9aa3c3089550a967305)
(k 6 10 0x20afb4643d61e44d098cbcc9c9062052e2b43edfe40cf4f217679047bd6c26112a810fb9eb051a11a41a3cb08b310fb092b9ccdcde81828899e68f11d4f6724f51d92a0542f9))))
(br 84
(br 130
(k 7 13 0xfb9e87d4864a3ee3226f217aa9441888c34a1468834e88d319193d54ac30b6c85513e88f1f4a14e8494479c6a27d7ab2423e667a8a14461a1068f2cd0d19291a8486046a0cc94796719242f513d88c343a90220d1aa1a585c9ea4aacc49419667194f63a4651aa123217737a893d88c34ded509d254fb17341a3e321069d23420e7a4c88123e9a7d7a87aa568cae6832728ca34328fa468834a9be1ab1)
(br 122
(k 7 11 0x3e44352a90b5435662435628d1236a98614a4cb0c37b546186f6a8d590a352a11e4e84ecc5ab691e68d58c3c61887a552144daa43423e9a8d58c6446835c3d86fb266a99863542b9027d9e8474fa469aa6f08da298e2611e8d08f8e9f562c9)
(k 7 10 0x3e4c9474929f27f861a233d0c34a9a36d7d8f30837fb255b15061c65fe2540f64097489a367aa10839ea263264aad7cb540657da325091146a55861064ac647d8ff8ca356212a8d0ca2352a58c3c8992aa112a58c65ab0d)))
(br 140
(br 70
(br 93
(k 5 7 0x354919137dbb444daa64962f511e48df62549f50c1476876a3deaf3)
(br 75
(k 4 6 0x1f682c8c64c4c7a8a782b0c5389547a3ef3)
(k 7 12 0x142ed414285da8290f3edea810fb7aa5447ca7618ed356ae48cff3b6c24ae230d11f6a852e3eff0835892a1024abfd46fb76829d86951aa76a8c30d537f9dab18687da7c86ccc254cea782ce476a0a7a9aa4161a17cfb1ab1f14a89052bb505448ca7aa3c6a865829eaa740856942a515a50a1ad5242f54153e434f50a59c93f0520a7ab54ab88f4cd1f9cbb423dda7abcd2a61)))
(br 49
(br 93
(k 5 7 0xa106abd505598ff41542a50ed528835888f86159a0daa95)
(k 7 11 0x1866a9da64d2c1fe82a863a14b059c9093d50520b3964d4c589396a95357d93131622b4254a182ce5aa15a4ec25053d59227c166d5959e6b51164091ec92bdbc326a6619e643c324c37f9e73d08f3fdda3fcf36ac84c209d29430c25aa122f564acc6a9fe7a91186b0c4e8a52449530942354b547bce975b11d528b56484f992b3163237684a97251d2daa12ad51da272956ac8c2d495a5b0dfe445e71f))
(br 56
(k 7 11 0x27e0a444f513f051ea82a5d3a47499c142ec4452e1a3ce223d6523fe3a815ab0c4f8f513f054a8ff41461c3c52d02829ff1d10d828519871f7fce4479164abcd6ab10fb4e43d40882a052e56b245690d5092a0f35888356a7c4f9029d254474c927e0aa1a5861cbd2125491986f514e4ae670504092a8f84bcd2e2c4ad25576d5)
(br 93
(k 4 7 0xed12ab13243edda28afb13ea12ce0aa513ed5)
(k 7 12 0x6f20d3eed0a14f88356b542b4d590a8ac9242f311d1f682a3a9f7682853f05588828b52861b2b1ea86c3c7fc75862cc9f1864e8838e93e87a044093e7fa85aa142872249113a6a95a9f1f6829ea81648d5102b528487acde74b1aa222950a32e50220542d586814a68c8c58aaef38fbfc3fd4a1fe5ca0d3e58bedda35444ad4205aaa1081768b33286d20542a508376962618a54fa560b39)))))
(br 70
(br 122
(k 7 11 0x8f3ec619ab0d20a7da1f4121a21daa47847a0447ac4aef925a1aa813e8f343cc9479f630d6186d44204fa7d890a54799aa813251e584ed8683cd1e5715a79a9ede6101f4956ad7e4615aed3262621b331024aa9d8605d2551f3d19212ad587cc453c4de6974544c4488c258d85da4348f7c99204ac8531afc8c3e6c3136a87d12a8f0c9478956acc5e6bb)
(br 134
(k 7 12 0x8aab43ba7a8d94b415472ee2251cbbb09059c8a8c8c9aa72fb4dd5aed1fe2229c9bc9c98e0a1f6952568ea725dc14a617705254cab12464e546254ad1375186344d5b5f7c9114e44b8a19c9775182b549192b43ca5a57391dd2a4e5624e5f65849744453ce60ac3)
(k 7 10 0x4f5319187d4c65aed0c92b5da6abe4508a15d8bb5cc142b68a8a856a96254ad9cbb458647157f844ad5150a10a6959eb5448c9f2544a9392ecc64e5475f6aab5f31f056b244ab0e2a08327e7b390a52c67abb828c909f518612c52b3928a8a94226a9f449394acc4b90b988895516428a88994e2b977219aab5dafb)))
(br 49
(k 6 11 0x12502ecf2ad176952c5ab0d1aa12ad55dbd44f622222254d18ac7dfe848b10ad4c88151b548a877a5b0e1ab5087a56c32e64a2ccbb7a81c56ac32a288a725dac61b0515a23c5991f4b2edeac9)
(k 7 13 0xad21e43d32f52d448c95916a35a86f2e4fb13af52229cc360ab112e25d2a12e25d3b0d829053ec3ed3a977a843d1d9ea563ba22257050eefb9c8954152f0d5ab0c9e8849f67aa1c9f56b24848a597679077a5a5c266964bad61a1868f48d0d2a251d3d4b8955dc3c4896256b25ead5)))))))
(br 125
(br 86
(br 100
(k 7 11 0x23506ed14641c5429a2613924af1629dcbd51878b14bd11f91a72a94187698b3918b152a447d8a153253fbc56687051c54f53889d22a7abc51b41854a74548831dda6f192a7c48535274f1418f12a71b2722a53a2a5e252d9e4a1a654c84f5152f92627a8a992bc4789f23e54b159b892aa51e52c47aa5390a992bc62693)
(br 94
(k 7 10 0xffa59771104aa7cf3150b9888957894512688d461a24c5ca0e2a5050d12629d4689c466a8d0d65d8874193510f1b4bc32c952626b1126b0d49626a91fe7c8d10f28dd461a4bde2c50f61eca33b88689fc364a7b3589f1e27b8f8f120d26d3)
(k 6 12 0x8ab14469523fc0f6a11e64af162be4528932e4fe2229ca4d5213e8d6089190659a1c20c6892a2564a3449597994fe20d5220c8f0989867288a551a935d84fad5a6ed)))
(br 96
(k 7 9 0x30cb11865dc1458992f50f5344499627d5dbb426ebb8289520a4aaee1a21a82bb5728d192968c3222952344aac61a254a50b3a6b25ea4acc94e45d94ea510d61962951728d82c641269cd745d9033d7c8498775dc142848d9c8930ee8d5dbe556c5)
(br 81
(br 156
(k 7 12 0x8291aa111976942c90255727f76b440ea68b0d2a3454a14e2529bcb50d68be42526b40b0cc95a820d4ad176b4c3a92a3b88d106f111aab7c87ca2491294234ab284ea48a541954ad16187ccf478a3592c5)
(br 100
(k 6 8 0x23213f3d69ad4448d35abb4bd13a3d51546a84948eea2a427893d3c4469419e97b158d89d13af908955c544ebc64ac5)
(k 7 10 0x30c68af461c648d17230e4ad31864957ac517a5c89a8c28ac444a94a34df28891176dc5a29f00be935ab4da21e292be58a274950752352a434f545502a11e21fdea34e2ad10ba529222452a295a2c56194b2231517268bc486a228d03cae4d1379862545f0ea184f1454d6b949b4c11b0d308d18a92f78b157b2b)))
(br 76
(k 7 12 0x10f1255e892af626bb08daf66212a7f17aa9928970bb4a952651768da361a1530f2edeac311a64986a1092ad50d61892a369f30c5dcbd7a0deed21ac332552b30f56191525ef15e84be26ed1eac33f861c3447966ed54b440f14557a1f49576cc443d2b5e88aaf44fbb5932559892c5449592ed50878a2abd21e9cbb5a2d3)
(k 7 11 0x8d464a92f429c9344c95a3495aa4d35eae47684e9135293ed35a89334d7ad116a5282d67293588932cdda414f92344aac40feb90d2a9498955891aed5d854acd9221a829e29d20a88ad4444d11a2f14e9253d4d15287920a92951889952a7f16a1630d4152a1054e94a5aacc52a0a88a564b190f5415424aa35868f)))))
(br 104
(br 118
(k 7 12 0x227234b50f166f106091f3744d560c19ba0cb3878b31470d47d13789fc20cb387956508898b387c95e2a923e898b3162bb9b860c4c10f392c66e8f5588304ca864ab3878a30529724ace5471f44de30b111479254e49cbc5462168324af127ca556c640d69928c3c4d6ad8f8a3223472b6260d63c50f25223131324fab48ca4a8fa267c852ce52578a8d66d3)
(br 94
(k 7 10 0x5ac351f1061e56647d13559fc44c1dd471f558b31064e566a35ac2c418ff4b946c51118f91325625e88cae2aa323e95a26ad84851d394dd46b31472b13208324697251573951c4df2d31139789547489b4cc513996a3a16b1d89c2c5a83fcdc3fa9e6a629352d4c59cc354634cc525e42e3b130d38ec7c2458a2b2c58dc355af1)
(br 124
(k 7 11 0xf52ac52a1af122a0b3a395a294ab9cad64a26f2d176ab2d46190659c3dea47d372acf1089518a34f962b586c2c1370de41c9546b352820e6e1571d89841ac49f95a8d6ad3083508a5a728f87720e6f1d5183c9470d079126a39bc751e08ea72a19b9e3251a63c4a19582ea8672a361869c9495a3a6089ba3d5aa112b204ad92bc54ac5)
(k 7 10 0x8dbd4608d38a860a958a4442328334d6ab186bfc14ef1495114e8c124af11e28fa4b155290943486bc486c94a36290f0c52a54287899256a378c6c9a87f528a94c8b317687a3ca385c94294ab9a90f20cb385b05eac3))))
(br 122
(br 98
(br 106
(br 89
(k 6 8 0x309750d0ba4388f2ecf30f08154c1452952c912144d4a256814ebc43a90e13dabad697a7487ae50297)
(br 137
(k 6 8 0x324a0a34a5a8450864d155d309454b420d1a6f78a2c478f629de61bca1ae921464c248446cb5e2810c948929509297891d2b642a9)
(br 83
(k 6 9 0x1050973d94a4151a4dd0d439dc7891a5290e8b0f620d351bd0ea924648437c1486a1d062330f619e681)
(k 7 10 0x64aac6315a8e992a31028e97628450a0592c320ab593d478a98d8439dd46832467989ba3497a5d863c4915195112e78993490a14bd87370f340ae51e1ecf3246544f33d28c21a1255cdf0541cac23497a5d86245463cc3e592c328c518c961cdc79ae51e4345b682f921a872a2325237ccf42ec8486a8d071f))))
(k 7 11 0x256c3156f90c28a9e22ac37cac284892ecdcee59b242cc9322649bc592ad20a5088ea3d5645495bc495a8d860f1454a99ba3c418f156946b364c6c27a83829422ec8344c8e88f5dbe556c1038b251e3e4a34188c993454b45591564a46f98f887a048c840cf61ea55394b0409e54b0f2d45251e5690e2b54629241a3c812eb25664649e91611b2d40952ab12d479422e88d1f33d4b4e2184a956b2626f3))
(br 96
(br 93
(k 6 8 0x619aa95226798959a8a5354c98c9dc61891264956aa9c6a90b7c89ab0c934aa3c799057699225485a65aab3)
(br 48
(k 7 9 0x619aaa71aab3414c906aae464889be5aaa141864a0c569933719313478a08eda5ad50f047d2cf247d4f4954611f4b89b25670b1025290529453a0586254f3588a72cc58895d2d2a8312a86a85aa11ea10ad518d589acd9319)
(k 7 11 0x324631862e5e664c6489c2c86886b0c53b54285ab1d3ccc98c8831928f8590d2cc25562254814358610252a3c41a5486a85aa226479aab364c64284b941858992b530d1e30c47b244391ed559c2c7b4b)))
(br 106
(br 92
(k 7 12 0xab2ec5d84fa0d233cc2cd0d9698d2e44c4ac7c4aa3d5735040a0de620a834f90d2043cd028f21e7996255a569613e833cc436565990d8f98d2e162955dc64868b12051e0ba86d2c56a8cf38f823cba86a0c48aaca2a5aa189879a1e50d2c9759c2c1dd5605d13d4e81142954188f29d2e15748c348f5da342ad2a2aca1466262848d14e59c3e422360aa9)
(br 100
(k 6 11 0x78a8c548a978c4c2051e0fb19828968979ba061625e82c2df208da0a04f9898569ad0508da2c4d52a10f15284bc2d421424c8a5106a12529aa62991cc2c529427fa787f143194f91341552b3)
(k 7 11 0x85c74a5a828329678aa252e3248c8154cac436be8c95285c7c3f81474b50a04958c88112e79a551a21a82a0d0f3cd52a70951534ac6502308a5077a5c2d424d52e1029d242a5788a7c3cf141552b3095c8cf33b91e1ec870f7214181ee42a0a3454bc62614a7706d1e6439847146a542b5e23c52112a90cc51aa95388c84a9e5e2a52169920a78aa566bb)))
(br 100
(k 7 11 0x11311aa3156958ab41854a04ab89bcc899f226e92a270b1fd4a061a17152a66f1b0a3959064b626f346a3c548a51195296a632a64a28a23dda8da5f0b10597aa53252d1b4948d9e2a510249616b5518a91e44c94aa31323fa24309461e4a385ad456c2bc4e3213176a8c53e2a494c24bcbc76a5b1385975e6b31660c28a9f27f0b397937518a0986270b23489aa51e2cc89a3444e5f0b25e89aa5e2ad)
(k 7 11 0x5995a2e4a12ac992a51eed025542ab898ab12e509571347850a54a92954e28566f32564c92b4790b2a5660f154a9c5490f85acca30f15283c54b0f9a9052042561ea58c90f286168f9292b2168f22a1624366a8178952a709d295e23c4a94cace3646412f2d85a331f142206322a49587a9c294a9878a58c84c89d2e92b0b2a54228481185195aacde6c3)))))
(br 98
(br 137
(br 121
(k 6 10 0x4aa342ad82a5166c9156bd098a364612b458c99214646d2ca7a46612ee5ad509eaae82494272a16a8aea969c97d573d918a0c945da9652e733d64be44688d94a32324a55749d2b64a4e464a265af1)
(br 106
(br 120
(k 5 10 0x4648cab42b6732d17a468bd9583d8dea5a732b2569d10e52d46ad92be495a5a51e822467305)
(k 7 11 0x53c69ab448d1a69cacc9156bb0c907b53a04baa5a474a9508a794d226fa492f18c37d1e825061248c4191a813244087b538538a747a05834b09529d02106b91531d5084114ea794d226f9cc14509566494524b41143393093946864a474519246943399592b2468289b99c8350ce491aec528fa468a94eb267a12552a84272879eb255af9))
(k 7 14 0x13d9ca3a3c54af920a7cb242f4c9828c97c896b25e225448af4c915627592f912b7c992f192886af44187520d2a2cd923c4c92457b050f15ea1a083388c28d11aab23ea111ac99e8c92ad12f99ca8c32486bc57a32464c752543428c1e546a592bc5f2ad1094186717c13e725da3d02272a14144e4bb9eaadf2c1)))
(br 143
(br 121
(k 6 9 0x246a0d9c98a7aa0a843552a11b355062a1aa959684be333512a2ae83518a5325132d85bc45655613941cf49cc94a0c559245422a836a88355cf646292a0c55e2f9)
(br 106
(br 124
(k 7 9 0x28c9ca0c27b3952aac2a2839e90d4f52a234309428351c8c5193a21ca528d5a234a32ed2b16651a46ad8abc420e42294a110ead2362a14cad11e9795d909de4a13943ab49d2354648c518a5275868f15a1848752acc2347d26252976ba8a8a94ea0e7ac9)
(k 7 10 0x979dc3ba8c2ae51d14ba4849528e72832424392a3244ace546b31466988150949584a3919154842e92a41b4c4ac8c29c835ea8de2122d310630d1e45546a10a123ca79ea5b514661aff146106912d7214bc4896111b5d30a2aa35e8c9598d348d191a691a330d171959235dcb52b09))
(k 7 12 0x23a4091d528a12ed1d6188710eb32961f49d9089d9eb0d92f91922f45997ac98491d22ac97c878a3a2d48923c9d3c592f9928bd16a2359214c8914a9199277559e2f99ca8c07728e4af17c9091060f2875989ca2b375193a0b343863295472578be4ff6490d3fc5661a97bc57aad15614628cee4750d11a4e54b3d41aadf2c1)))
(br 134
(br 106
(k 7 10 0x23c47c6425a5346586a709aa34c623d872b106539664acf62044666e1e656ff47d2c48e624dc9b89561a3c1068147a9dff3d04dd1e34d4e8d3088d608d34893725652d399bbe542a31a68788d0de814192228c8d8a12454683106465fe8f9b88d91e81599194e65705)
(k 7 11 0x4143e64a9ca8c4e47fb060a46d2510249ce5f28f21e788468c2509233926e95bc60a2844ad434b3c448942256a12e8d30592848ce45a9424684a922d32d4a13bcac6985d5091aa751b0c6991a3c9e245482c941c49182ce42cd37a395a18735566569cbc546bd))
(k 7 11 0xc30ff96856d86812366a25485acca752bcc4b49d2b5662b5350a51e65653d361e12b2b12aa77fb548e95a26e8f15ab3649822e49529c1854a64acde612f30a5c0f3a7984c196a54a7acdab0923a959664d52161861a44b34ad922cd2b0b364c949b99255ce5461025da3a23440c7506ab608813fcc920c4081be9e81419762063aa706d0fabb4750264acc2067299cadab05))))
(br 92
(br 134
(br 106
(k 7 12 0x1393bd2c2c67319246519a62b49aa1f19a58632268d0c62ce97191234d656d3ab8d38dc2423ca30b1478d351ce66e2b457d514194691cf44195a0f74b3bb4c106a334e73198f85d919544f28312d08d2c6c73912b4d41a3c31a8e56ff02e8eaa95094b1bd02b89622a4244813bc2c2cd134ad0258b4e720d39ec4c4e5534f15212246cf53969cae220ff9b847cce56086811026f59ce63305)
(k 6 9 0x3051108d6084d51ac11a71189c1444d56415198891356827d6b3520b0b2268d60bb425495c1622b12264ad13829392230512b257114e4fef1272162f124e56d351879234d30f289bc55abd))
(k 7 12 0x4689ca351e58c145588f8895a41482a4b0b609233c459c65e6ed0838290910b9c9670520af1518499daf15688fc452548cf179af411ebb8c9e615b1934c15a952328da28ad11af39a8bc91e59cae5b4b12b2b491255a75d11abb848d30834689569cac4a97a911664683ba048d2f61606f4a83bd75227d2cda73911abb11a5eaa60ad5))
(br 106
(k 7 11 0xf21c66a54c3c52e16a10e244c51d2cad85ad41834b84c644f876a849ba8d0e2049f25c9a902955eb4c608609430b2a68e1dc9f176631768f1a60cb0b4645ab4e724790c5392e5d8952a63634d19519bd0216ad32a62305)
(k 7 10 0x4152a5ab04d3048bc4a110b78a655a2b5a614b85ad50560bb45a895416362d5821e3254444ba544ca223e52a3051182ad51ec30a346d3e6191b28de20819ca222ed83050ad27d46f13f851982b5032ce5462551b56bc43c53951c16160f29f2224951130a2a445e22b495204919ca8da6bd))))))))
(br 127
(br 101
(br 134
(br 97
(k 7 10 0x3ec4aad4132b523441aa657050955a8b12561f4712a2549932840ca49950843d2b290ee99468469dd0f06f2a61e50cae0aa70b53b92928c3aac63268919828954148ca564148d2d4ef4b14268c542852a5460aa9a68d511a46562b52be94a568ca54256953f8ee254548ee8d53c167337)
(br 106
(k 7 12 0x48c4ca0a205468d14e4a8bb90829e469520e1e0839da6f211521dd3253cac4dca7a8c8e0b5d03a8c7370953a9dca1a1d070905da2a90a36462549d90e8d2c429e968aa8632ed04c9de964e5198288b26d6218c8343829e728126c8d2de8fa6e6351ad49c8819b9053b90e0ea771633721e124e4770ea2848d31cdc9ba1ddad3)
(br 88
(k 7 12 0x10522254a742ae6f286464148741a549c9238284c90f53c8c4ad1d43d4e4648345c16ba4dc3e9226514f197d9192648ca1c9cc15da8d1061199c916a310621c8b51d0ce229c3892a28d4f191164a94d1a50d530ae53c8d36b509f3891f9c8574e66e2ae7113f61444b39a29bce50ed3)
(k 6 9 0x3ed231a67da541d529698754149aa8687056a1d1a185a682d5e460ad31a96b53ec90c1415a79284fe1dd3621c4aa9c7746c8d32ed))))
(br 104
(k 7 11 0x4e53669ad44bcb123e50906878c95213f1f69a944d8876987dcd55a1377daa41173d27d0f2e88356c6418c839b90ed352c5450de2242a52c44552133a7da62871509ca64ee163378ab4df61d431a54a134c4554269a1c52d3a52ca6c55394ab0c21e72b10ee4392322ac318d42419370554de728769a9632ed)
(br 124
(k 7 11 0x324a1078a566a26a4ac8d36ed08d6492a2a49b50b544ac89468630a798c8d36b51aa7696a1ab5f4d546272ed3545862a3556b3591ab4918f114f236a88aad427a56a1d470964864cf52b61b146984f52a1069f56cd4d38a8ad45456a2a8d22ad376856c545d95b3d30c43841cdc7722a879eb258afb12326afb3262a10e8d2a54a26a69c546188aa34d364a8c8ea2a9a9a6875a843bec56a3ac930d8b01)
(br 84
(k 7 11 0x11640532c90c980a943ed924650147586c512a6196234c9ebed011f630e6f19528fb0d38fd1c464fb529864ccdca790c544c98653823517370771166b2566ec3276a698611b2179a9e32d52929e8c30a53bc8c97c860230c45987371aa2548d61a9e3210679d049bb0c798a161a9e5705)
(br 144
(k 7 10 0x4648a91250a32ed1e615c4ca6d192331564ab42b48ac051a4e5151e6a78ca944554a3b54210ea1568f311aad53b54294ed34d12106fb56869ab4528c382c04ee22a76b4c698a561c068e9f0d5146ed3cde20d53193eed698aac1446bb4828ad76b4c5d986c57d8b135482b0c8295a1068718d76ed1622edda82837a34c308d829dab112b47de2d579a9e3295)
(k 7 9 0x61d0c9d0c382a94879a6ad10e22b0930c5c95aed3bc646a9162b53261856b4c43c6451c41a1d2a1d4f35cbc5db1f08914a4aa02770878aab6cefb14a465aa1f54782861b14788a78cb54618a153c152b2b))))))
(br 125
(br 86
(br 94
(k 7 11 0x25da66b0308e2951e51a8b084d0cd246a0c435361e44aa6e861e49a93786a354626c54cd6972029b9dda6571464192e9f21a9081c4ce9514ea3147218882b9f246a9e3625c2389ac84a6234c534e133797a4c86a2a101979966a286532ec1c54ea326a32a0d1a24c50e2a9aa0d524543e62a78c6c8493580cbd8a87)
(k 6 10 0x203354f43d9264188343b458aa50935c82a66f2146425633232332f5d92160bb47c92176841a1d3727699a7221e7a4f56d9bbe62ac9))
(br 96
(k 7 10 0x10f404bb4daf4187014652a2549ba36424857b051425c929485a2ed20a2f4b5414953b8c312a7f0ab5ca34588b55597a9b9b830ccb392eca1882c658695162b50a350cbb4daf54f0d20a3e4d11dd56c5)
(k 7 13 0x5cbb5a35729c618ed6992b40412b015eb0d4e46c61a4701236ed4550d68a641da77618ed648979014ae6ebd5c9371017c84a4ea953e58652992770f1454ce1c483438914043c52280cbceebd6288d2749ca547cb143c6563c51580af54ea312e5e8d31624d9a6b50ab0e2b15ac341de6a4d9a6bd6888289d1469586b0c405860594acac4aa2b0151af54f11)))
(br 104
(br 96
(k 6 9 0x1dac3186bb061cdca752a1a4dddaa111f3b9da5e91d4349b091c7e3a869dd8aab03bc057a07729e96790e2628ab4794e878e8872f61ab5)
(br 86
(k 6 9 0x26c11941a4e6e12f1f24d72ed14223e53c8c934b9a6465212573d41a948f8954d89bcbd8a26c50e1a95a0e1e3148ed0c1e63b2b2160871e5171da1c7de24dc12e6327c859553c53e953bc7da6bd)
(k 7 12 0x2ac69b0c6194a769622acd38fd5c528ed43cf1618b558a9c25f1f7892b47c698a747de2bd8e812a775594269c7c3c4d38faf62a0eed376a1a990b14ad0653a2a8688fb4d7a4ac4dc7c43562a710159e3a1d486c0469c763e14380a3e875284194f1d10642c7129e970d58a3d6b11)))
(br 98
(br 134
(k 7 11 0x8d438f30910219d36425333bb048f84bc16560c68f26290a0c19d366f9b84b9c45187743a441466126d7a21cee8d0ee4d8971e49da868d958972ec878ca5612095a551e9723e46505959dc232954794d3bcdd861ac9528c40d0c508a3256334d12e43cbb28d1abd08f50e1e8ca1c8c899ac3219588ed7533a1c154ed5)
(br 143
(k 7 10 0x79b0c535466090930e56a50d34b491cae12d514a648f14551d7995a0bb213c5aaa92ba8a9865388aa5a51c04f1799011a64d9070929d5a246485a7093c5aabd192618ab26c326125a9dc8ac6d463c478af448d362d54641b255a099c74eeab6084194ef12129989ea9a7761b248ac8daaf9)
(k 7 11 0x30e56a30c353bccc11865389729cc395b547995a4ddaa12b41b558610e2b54d9091d4ae0ad553aa4246f32b429d4612343a9d5abda18f92f47c848e5f0929d7aad055c75f2c19b83b94ef3212a32b4c10a9569e651b2451882a55e6c315a14ef114f2351af65701)))
(br 128
(br 83
(k 7 10 0x2227990560a942561a28613260c3c46a8656951e61dd2b4caa60ac30bb30cf14a8c382848c9346a54438f107145a352b43568287054dad58212b91a34b526af11234551d29687057992b50c4d9399aa86f112b50ce2b51232733745859272a5c36564e482a47439fa3546bd)
(k 7 12 0x2868f2360a18288c356aab1e2255a682869c2546bd05ab053e142c15284ba96f91469086b21d522d5f31d04dad5f31564850d35848a1ccc8e88d8ac266e830954b897212a3123469a67888498d2e95a18a190986a54a189799486a3613350c62866345c566e9b0535a64b98cbb96820e172d5288b21b43046a54c6d38a897cb491a34d39ac7d7aad))
(br 106
(br 83
(k 5 8 0x12311940a8c4595a2c48d2a656484458dab1102a38ccec4b91abd2322a5199592b4ce8705)
(br 59
(k 5 7 0x1023aa8d0511a5a8a1cae0b5d12bb8869dc451a434d3a897234d35ec24919464dcaac8cc6ed)
(k 7 12 0xd30c669a5c31a5616a5ec7d2e4643aa0a5ecfc8c92e8b0cf2b2862f52e25521414ce639ba0c4e5a62048b266519a6571a6184ea8285d9db192125acad0254a4c2d4ed9c8b534cae4e519242ad2398e6e2348334c95c14426868f8b542656634ba3c14d849da5ac7cce2d45ea0a6f20a47a86630de4257a67105469a65a95e6e26e8f909a198d052f52e9b)))
(k 5 9 0xed0d311a26e539e663435eab4257059994e5ac44133a1c156a23451ad411b4394c15dac1)))))))
(br 135
(br 83
(br 121
(br 122
(k 7 11 0x6a91a954144c91a6ac4c5898608d5d9ddaa2eea61ec32daa7754d52152cb45c844e890a0513a993518a1b49561ce6364e418b1b9cc142ed0e234d34acc469a4291cf411abb3bc7c9a88d31673136abe41f2c55293254c629531b619314b40da76ce553210a5a06264bcd5aab3)
(k 7 11 0x93598a123642d5054bb64a15c98d7e2a4960a414828f246c542a682ed9aaf4829214e852a2c52ace522b49530c8cac5e21e29511a07f9eace3e1bcd30eea9928b32768b8cc844f52a11aad11b3d89be5aacb2268288ca050511d8990592a324d5e2a510e78b55663c45c9aaa99154c5e3135e846cd421daa0f2bd21de33d1395e9414e535262ad6a8788deb322a51de28b9ec4df2c5))
(br 97
(br 89
(k 6 8 0x18b05092cd58a870f15ea0a255529920a768f53b4bd41672c11ea6294a254a512ac57ca221bc1a66a314953794b5f82b2c8c8f93c505628a926495284508a154c161a48499236a9a1c54c15ead5)
(br 149
(k 6 9 0x10d3d4c517a7ab044a94a62b2c264cb4a9a2255013457b111ea314f5908f932cf54ab54698cb3558a23c8d9aaf531412cdecb4a97a1ea990469bdead50fe4a50d3d92937b2d5305)
(br 159
(k 7 9 0x10523ef912a7890d23f3d7c86f82b54888a91f22ed2a8f305dafb095868a5354c57c895314d554b2c316725d88da1c34ca19cbe50234ced176f918234dab054a91b132cb11a1be0a43b5552f518a2f4a5788997a8951fcd3315f2494c176a22d1)
(k 6 9 0x80c1476a0b0d1326a8872058af90f54c90565843b14f56aaa4446024f58abd1f2415196a8c13e43b5524a97b117d8d50d5305f28120a3e532415822edaa95043cddaaa97a8f513276c94c1445a353))))
(br 145
(k 7 11 0x1ec8b86b2c658cb6991b304cb62841446ad652454a98689578b2d62f90c17a89968bb46083b5e2ad439011830d46d264342c536d1060c360b013daf4828b10a994c161a11a3fbe43f91b0d1e282aa4434953b88d2a4d30a669a56566f659052f44aa0acb2369362846902f915f3d962a915269a642c552256a931454b4cde3042a4a6c549c15ead5)
(k 6 9 0x4042ce030516669be468bb459a3234c2d4a19ea32b386b54314c17c9da4448dc04569830d1827ca1a444f980d1d7a1055cc344b93d7889497b137c892a729ec4e0ac50c110254b14b382bd5aa93))))
(br 75
(br 101
(k 7 11 0x6898b230f9899290f52b552f191b241be46d515220aa9419662a4b36489523e54a3283232b36aa7c6487aa4b4747c648bb47daab31768fa7e6a3d4d5172789aabb47c82852aa64a7a83bc9454bd5ab47908f113d6abd45a92a6ac7df2f31ea6883ec15524ad8a35495ca52a08d90bd50d08d7a8b33e58a7921a7aa568e314315f279b54465aa3e58a7922221aa90de408eac57c8d579a563ec3)
(br 106
(k 7 12 0x1232870517a4653e1c5192a5262862551f1f51d86b31f23cd2a216f91f295ab5921f25493e4ad2b1f61879a7c47de7212470d4ad72242f30255768fcd5e625586630b99ac2c369720ea9561aa566f52163d490c65861166307ac850da1aacc34782557647b0e5642cab1564252b231f21e49595b0e3e4252f29e4861292c2c7aa323d65e9307a9e497a053a4152f5483ca131f4ab0d66c5)
(k 7 12 0x2ce16c9042e8689b160a76aac20a7ac2d6668890c2c86c158ac31013d4619c461aa47ac2d662ccf916654bb5a299082a760209b7daf5722d4c3136bd0a97da32ed68c4427da262849a16b9434ad92a44cfb97bc57a42c9d11d42eb63d45e9f31397bc59243449accc912f7d8f186af42cd0e2cd3ed176ab415b15414849db3510554c957a14347d1e12ac32649d59d8459ae5eaf3)))
(br 67
(br 89
(br 106
(k 7 11 0x2b492a12a5254979e6282f93c50956c4c184952b61319143848b517634cc3091a650bb6762329ecdd864d45da0b4331450aa68f0d192608a5a730b2a542788f148460a54929da61a16a117685a64ca18679a5f2544c4bd4a509fc1dd539c8c25dc6452b168211397ce4768da85aa5a6f5)
(br 121
(k 6 10 0x2a48992ac1152c910b618a964a3c2d6ce60992489531b0912b59252854ecf391c4c108ca55865d40935294309093498647df2c9478929f53d2b5e2c5)
(br 71
(k 6 11 0x31485b4c869a21a2d39789bb4616ed18a18a568ad5abe6023142d4f53b6325492562a4c62aee5ec91da4a8ed4444f51131c7d0b5a90b1258fcd4933258ac3)
(k 7 10 0xb52f4ed11b3c56a46d7b0117a2d5870d1920fac9548a3c6da61871b3c616f514a26f2f24a78c2dda1e4653c57ad11da1f2c92a63646ced8686898af91f28eb24434fb4667685bb5e2ad0f5408f93b4a1b0e1a3b42f60a629a23b4c97aa048290d3d5da659c886af4ed32576c1))))
(br 104
(k 7 10 0x186ed08f768d33ed7a12a4750b7aa3cfb61a647888ebc489cbdf2434f12267daeddaad18618737157137c9da0c38fa26f92f485bb4c2106bd3e489bb576c11da17ab50a647aacc38f88334c76b0df711)
(br 98
(k 7 10 0xc324ac90f15aa122cf1f61be47890d3c4fb5e8f11167daa4bd08f899f6f964ab48684f627411238fa26ab7cb048f88f2b62630c61cf4559095051f137cbcc54a1a21b0921ac32127a8a3b0e1a839b8f30f3928bd3e42468f0d84a0c9c935868a1254ba4349ebe51ec38f8bd0fa568f306330cbdeaf9152829e72515a4a97b0922e26d5)
(k 7 11 0x89be423e6e24242df2f309f3087b54b563ec31aa226d57cb247c8f9354ed86b04698d330ddafb11b434f15e92323c789f3136489cbe43bbb4768242a0c4d1af36aaec1ab1323df23cc8f0f1929db1354b25ea0f188841bc5dabd1525e8a9898f92f43d65ea949b25f6ad))))
(br 59
(br 121
(br 122
(k 7 11 0x23eb932c47d72bb1da6a8a8c9476aa335828ed2e4cb4aaa45d9964c93e1751323d9242cc52a43ccd5aab30bb2649f324d5598958f89e895184bb96b55964e52f14a64d448f97611a8127465b568f3589be4152d55c9472e45486113a46aa68ed56584aaac1e51a235474ab557721)
(k 7 11 0x9abb42366a5749abb552d50ae416ae0e23dc55053b55110554941525318acd68ebd097a94c9598bd282f917a555f2958fb141218abc55a2b59220b475287ca6a5755c13315908f99ad1daa4d632152265e24be42570816a94a35592bb13a27490ab5e21214cab4828829f6429d648a931454a754a4d44c9a625553216ad1e4acb))
(br 133
(k 7 11 0x648f15eab4598f94863ed501e52192ab59215ac96289ba3678ab57a34cb317a9982c045686aa546ac155226464ab48fb55f22b43c5929925e82b5566f511f294ab96a2a25e997a8a52ac99768929e5214bd7ad1)
(br 85
(k 7 11 0x62be4ed069ae4c5828d176c947c9932f2643b4bd68c443b57226e8fbe58a226f93b5a21f31310d5c90d62c167211aed10d76ae4d131576c105d95321286a99a6256470d10d468a3b4d2a414ed54c4d7210d419a73708d2129591c7d8ad5)
(br 79
(br 163
(k 6 8 0x82c35011da3060af51a620cd33c8f91a6ed10669b552b1f0d57a8c93e47ab54f21826abd50182acc809ea435f24341a6953a932f56a87d0b34c9431aad33ebd42a46ab4e429ac9492c360acb)
(k 7 10 0x324304997a87ac85667dbb4242b37ab54304d57ac14415aa192ad8085c976c1355ea09576c7da23d468932abc34949253d5e2c91434360a1437a98c31b4cfe21b512523c5333534d2ad565c8c3d6567d87a9e23c5924d44c863a1bd5ab236585a9da8127476ae482a324e47f7ab55672f))
(k 7 10 0x44c7d8d189bb4137050f54159656aa626c91f6344b989af468996345da3c4f50b53d5e2cb648c922660a8486952b92862ee6a265523e50d69b2daa3457a26c34ca96aae40fa9d648a96a89986b2e0a3143465262b2c4cbb422260c7da262af41a70520b0d1a6f55c91f6284cc34951ea909f25461b4765b54df23)))))
(br 155
(br 97
(br 101
(k 6 9 0x90bc52f2424f52f35832c3519344f558c741a2a52ae4ae9a484d18aa566a0de50c34508a14ab54f55489da8f3d1294ed479ea558af91ea8681bd2a4ecf486a34fe2a49522caf05)
(k 7 11 0x4750b217050f5314f2588b382bc412ad176a1612ac52ce0b25082a558a404c55989a96252c2c94bb5a32f09342d662168f68a644a9f27d90510586ad449af4ed10d5a9015e90d7690d82ce566294bd0bb3cbb45ea55a2c1152509474a8a98294742c8f1adea276255058d8bd33a0c869f24aa3c8c89d33acd8ad5))
(br 133
(k 6 9 0x2f46495a6a9f25eb1423e0a4143051f5325ed37cbd420d4a54cd3558835e962d11aa4052a3545ec047697ad1978c92f60ab3)
(k 7 11 0x3d42ce5e324b34c8b32e4c560c14628bd4c8f511ec5608c5276c90fb78af55af90c1599f61137dab4b907f1825691ca97dace5eed232548ce4d4a9a394717b134157225e82ae5ea42459d1c06f7cd05093591e4150959cbd8ad5082c94ae12162c14f9978d14c83161a5ec1468bb46893962be5823e4b9212459064248b47b15aaab)))
(br 163
(br 51
(br 120
(k 7 11 0x1e66ab145c8f362af43cc49be58a3b5a31318630df2688d54a868d447ab0d3ecb14a3d66a858936284f58af3898809ea44a7c93052926c592bce0a12562bcc07add67a9d3fb0c3566a85a7c3164a933c81272562b5480af52ab3)
(br 138
(k 6 8 0x3145c87cb558a68c4c345561a2ed868bd3cc9f5ca6c4a9a2434b93553ecb085bd4929eaf3408cb3b61a5c89f26489a4daab3)
(br 156
(k 7 12 0xc52f4b10c5798c555a543e4ed20286af52a58a6c18a5caac62b561a0b549b15f268c4c3e469a7e0a3e4d14356220a9f1aaf34ab2c3e98a5c89327c44d01494ed8da9512434d518a355eaf3236265aa5ca021f62686c14821f2d120b1320b0d1e614248bcc30a663630e1a3cd7227c936abd4ba3d50d18a7abcc8089f3e61abd21aed2166289f69b552ab3)
(k 6 8 0x2c4bd0c56aa543d5623cd2a9b04ab5572629a3131f2688f34a84360b4330cd34fb2c2e50d142d52e85cbcc89a1a7ab552ab3))))
(br 101
(k 7 11 0x35420a929ea6aaa4f6f312ac31a22c4fe1a27a9f479ab53243456be51a4a85aac47cb2536630f935454b2646162a9255863e46ac544852af115a242ad6a9eaa979a2c82886b546890da8be6461ea79255861ea92c14f9355a69f)
(k 6 10 0x1f25497a7b2ac31a4c64a2c265da5e956d1095558f33545698d263cc4ab5516c5172808c17a85eab4c13cd2a344a198279bd5621dad1192c1192ad1921da8288b8aaf57262bce269b)))
(br 120
(k 7 13 0x235964351f44c559873d4ac8998d8af90f9226f3256d5628f365a542c5053cc82b0d969f0f326d7226d8a0ad49cbdf6bd1966290b5e8bd76897a3ccb61b446a8d54f86b618c5798d51aa9f232f342d2a24e26b3)
(br 138
(k 6 10 0x6ac345688f2559624c61a3cab23e95b558af90f33ec829e69b5c8d562af426e46445568588f32d86d1076b4479ae5362e4d565a7c409726a8c93552623cd5618d517ab979a16b3)
(br 156
(br 30
(k 6 10 0x94b0c56dea808d595868bb4f97dcbc79879956c57cc4c1272b2f58a2f5721729f65c143e5962d4ed68ac4314cb8295313d68ca44fc34ab7c8c53d5e642c9920a85c95aa95)
(br 48
(k 6 10 0x6aa52c315b7aa02356561a2ed3e5f72f1e67cc4c4ad8a6590232d3e5ec147690d3e5963b5a2b10cb0b5769aab34f86aacc82ae526314d13ed5644d191aaf5798c517a55b447697a6aace1695)
(br 90
(k 5 8 0xc32b6356567dcbc798f32adf313142435024f97b051a2b10c52cd264f911558b3859133d5e695)
(k 7 11 0x7dcbc3d5e66ac4c4093e5ec144359668ac4629015e996314cb6aa5456d2b3ee5e3ccd58996227c6ac2cf31a2ab4a85eae45eb160a910f5404fb978f3898f93b462bccd54a8cb3456217ab917ac532e0b2d06aaccfb97855be47cbce2632c8127cbd828cb3456216665a7c76a4c59c2c7a9daf318a68aad2a55))))
(k 6 9 0x498b3345868f0f96291168aac889e63e50565ca42f5e6b91f276c348690b13e4ab4c85acdea434f90954fb4d9623ef92f4b32558ad5))))))))))
(br 121
(br 128
(br 94
(k 7 10 0x173553252d22a9a94ef1192788b922af13b8b92b52e2d52d3c54f130b524a5ab4d36598f11a6b90b578accce32445572d314162a3a8a8999abc4ee22a628415566af153a8c4955625c26a678aa35720c3a392f2517315698ab0d3a3c6e5a29c4beb31515da38e25a93253cd5e295)
(k 7 13 0xa522ac94745a8a57885a98b413c59223b1354cfc534c98aa3a3245ca7d460c5a6a95114acac2b592192c5439193c47898a56b2425d925c8b9978649bd4623cf143ad56632c5a93ab92b456a1c5ca8d3e1e2a51a6991724c96a9f25ac30b97a96762a352b3514a12f99bd5923253a22ab515215ac58ab263621c9b246a0859c53919dd0ec555be425c97bc59230ccb324f11e264ab62a0c38c9a7353e5eb21))
(br 122
(k 6 10 0x30c55b246494155b144b4969bd6a649a612ad325c649566985cacd2f2f9a897b24175aa4a4ab186d59c9763552f2d7cc2c6aa3a3268254825d66c99aa4218aab1823558b232728ab25f313)
(k 7 13 0x91af5151235ebb4f10b5788ad14f3d6a84ed4756bc49ab562a0d34f9720f64cc84f927de2ad0ad78c746997208d90ab5e315027d5af190bb622cb08328e6f1aa87598775e897a4ac928e3b8ad43bc427a87558d59184e683352369cc959229c21c4eb24a5a394f2578c4c087a0b2636284a0b25aa24a5aa8245a1c91a82775592f24aae9462b50f3b4d54124a51d16538ad11a43b54fb3d78c55f2c5)))
(br 133
(br 104
(br 155
(k 7 13 0x34ca52c423a5d2558a768955294269b0c4d8bd10eed59869bb47ab0cbd3ba64899862d566c106988778acd4a18cb31663bb4d7aad1015a95618a529dd8658829672771665dc92c24eed323a2729798c5721e02b518a52a1a4e63a2032f9abc57aa3)
(br 163
(k 7 11 0x7c96276c3428e1a529622970d5ead4768674d889af4b5264629395e892a7ddaa33baac0fea319d7a14692a364961288af455890a5636ed3bb4c5e89aa361da8ea94b59caf4246a334d7aad095919a6993b876a94bd07d1dc8752ab44d57a28d1376a6566f1)
(k 7 11 0x91c945ead43b4bd9c91eab0ada191e2f5461da5ece566f11da58859a7c9cac4bd5a858ce5a623d56264ad04cbb4bd59a8de218430ad4f10ab5193961a3c2f56a2b5e2b34387ab0ced04aa8d3e11da5a8d7ab525a868a32b4997688ed2c4c95b235ebc4495323b5864e476a6af15eb4c898c34793224a89c743b52a5a97a9f51aacef57)))
(br 98
(br 106
(k 5 8 0xb33d4f912164c948696648ca1146c97cb0c698969a7471473bac3235e923325f212e52b256709)
(k 7 12 0x48cf111348d82116f51dd46ab12e90925869390ab3bc95f20911761a435f27751b0c25b2113af9928f10baa91068991331be423ca2a5cea0ba8f25cc6b356896bc42b66a92be4488569d4ae37acd46c90ca24ac94d884a02950a6a4a9c98602a5109a3b4c84b24ee139ae826e735d968833268a8b7890914669c6d0d051e832d45bc55abd))
(br 122
(br 124
(k 6 9 0xb396b54272a5a85aa0ed43a851e2b2772730151b0c30d1e1672d6a90d0ae43987375a8a0a6eed26d56c1051986494c7374789ba8e362cc28cee4e52d599d48998daa4dc7726d56c9)
(k 7 10 0xc322651b2419cdea3b5430586284f16aa1c56861a54b1186876aaa41dad55c8d5226c9568568ad2e6af590c94d9732f4f8265866aa5cf134c698d325e5e89b2567350872c4a3305862649cbb44b8aca1ca350b0dab0d))
(br 92
(k 6 9 0x3b434c76bc4ee4352e202769dc3bb4c9a87776bc54621a1da6389a5c1de12d3111868a2c35daf156af451d7a2a5da2333f16a8cce61ad5)
(k 7 13 0x1257c95212e9d3c53ec908b9a8d38d89734e1a295e2bd08f64892b255a222608774cb0c60a5e9287d2b68a8d9e2c95a89aa4ad33245192f28cc19ba36b50b55195af15e8b5182ed14246cc114b43a3d6ac315a2234b3049c8eda5a8d6a2d4ed6983292f111115aa8c515daad78af44b52e21cc35083ba222850647d2d130ea41a8cad5a89769b561ab3)))))
(br 124
(br 98
(br 97
(k 7 13 0x4aad4ab3244a93710287559015a97713a8764c9426f013262a1431d0a53bc041751e4eb264a05dd233ba547aab21aa121a80ad444942c99ca8c46e0206d64a3e2a8e883036c566ec99e8b5123958819ea861acb12a28225646775592b2470d5084f54a50c5592d5)
(br 85
(k 7 10 0x57c87115a6a1a929410a6c997ccc22e5f1308741886a02235068791897cdc8789b0484909436668988325c8aa124a9de46d508d9c8d522b2f4e464a2a9cbec45444ce6be831165a9a28f9b88311ed122d0e13b0113ac910d3ac8ceea3)
(k 7 12 0x9ca8ccb7d859ab5e2a51e2d50a3115548c659a3e4a2c28f3c5968d83194c56acc5688aab567096ab241ddf609789bc57a17b130eea364856becf12f415b1378b54479aa6587b15a8b8988b1dd4626e8f1ea4567a4255ad559b250f2f10e31a2a6089d3c5462059625e87092a962af1092c55e2a313d10f1578b2d9221a8abc44e91578a8d7a11346ca47510651af44b8419dc2ca9d46899edab23)))
(br 97
(k 6 8 0x2f50d23660bd4d509d7d8fb1aac9202b5598a53548092ab56589d12a9714a4e9114552aab68cd42ad323d5aa284a513d50b5596a9)
(br 85
(k 5 6 0x60bb426d920795aa6d82f515f44c4c983234d84798223c9551ad66ad1)
(br 145
(k 7 10 0x5a93abd17a4d5254eab44957a6088abc55afb18208d3da9c9530489b25aaf50ad5a98230488ac478a644e88acbde2bd4db447689aad49abb5023b45463a9aad44ac55e226c78cd49a92b27a874a895a3488a6d6ab10a8a6a871154695d5a4f4ad26d2a9f8682661b2b26aaf9ec6308d324ae4ba7daacb)
(br 79
(k 6 9 0xc93d41dc9b5ab44fb32c6a89d3c4d55690d20476bc443b5596830f17d9a208d6ab246a88aa355af165a8c6490d355e216a64d1d362d4c90b568a1af11e28dbee6ab3)
(k 7 11 0x3c4c916a24a5aab5930115a11578ab592fb0891e218daaad4685a95a2b5aac922afb112f19ab2c2d465bc66ad104db44cb5a8a332cf564889b45e20756497a777d856c04f5136d132c688bd7d99278c4d2e3d4146c980854b26262751b17a5dc4c5ea8df6ad0b53c66ad1050cf4893446aab5464d445a342b56a7898e26cb0d5648569a2b515ac916ad59a8569aac954acd0f2f))))))
(br 118
(br 134
(k 7 12 0xcb2d51912568825632b123596f10b326acb78a7c0ee9b608c1041bd49b1de6e8cb55723c5a2ab1826884fa8c4fab455b041ecab3b8ad31858c253ed55c8b10a2c450e55ca2c4448d84c610f434d532f123212b3d095abcd5e29f65c8c6a89da3b19658a330427f2950b55eac3)
(k 7 11 0x4844ed234be326984f95a6ac64d3a484fab4465aac990b2c688d13da463455630c27d872184bd4659a288859b2e32192a91a6d115abd0d1898d151864c64a959a1e5e2b49a9ec3d8ad54af43d9528cb46462f49cb455623210e94c656669cbc197358a8ad28c3c50ecb8cc8d3e28ccb4442cd1e27cd15182d50eb312e9f65c6586fb))
(br 106
(br 122
(k 6 9 0x12f0999fc8c324d34f8ad0b34b9a69f1926989761cae5e2e4ac8d3aea5647090aba38a3a84388719aa8e4b53751d4329618c32671915913255d865a2c652a6c26470d)
(k 7 12 0x34e762d51961826e1aab28e156c1143a59475128669a564d95553632b186c8d7211995c8c6181d4df2b91a545a9924bd5a4be322d4c923b1961acc10ead649a632490c644bd215692ad34ba7d96186b3122bd0e24881c52aaba3c3459869a457b1d25615a8734c2b50ec95983baad7b2f25a09161956958692f22aa312e9d5ec8d8b09))
(br 136
(br 94
(k 7 10 0xd30ab2d6461569b24a9f25da6d113e2ad230f68b29d72f10a326da2344558c34761b4b5a84bb444daac8aae4234b5a8c364664886c8c1de464945cc568ea369c04908ad5492f698ab34e2a2c4598f651a7c51aac2ccee44cd32cd2e2cd0f2f14e68b0e6afb)
(k 6 10 0x4f952a52d480880cd480a7d6ab312f3ed523c448d157daa478acd0e1013ee4a9d24af14fab434da208eacd6a4ecd42ad4ad18089a9a3157d859ad61ac3))
(br 100
(k 7 9 0x56a571d08759891ab57ac50ad2f62afb156284ad15aa991bd46195660862a6a8726a2b57aa392859a1c2b50ef165830d1eb31962f5664dd5b3514618b4561cae5e4d4ab15af119644c9a9e28756aa443a4a12f96a2af156af64701)
(k 7 11 0x5094ec132c608b50975ac35962f4a3166cb62869af4163372ac978c9a6a50d32e92551b15a30910d438869a28747868aad0d6092b3450d6588cacc59997354ac55b465e2f4232775298a69b44698c591c354701))))))))))))))
(br 119
(br 101
(br 106
(br 79
(br 92
(k 7 9 0x41c8bc3494a1a22e22434b38ba5c8ba061f6227a8971294bccc4ac5e1b230b383894a5e663fc81a5c81a670745866a2c66a840f2b328e1a978bc6410d45c0e524448b9d87d10d4f6068b9187aa544bace2f0f15a968b38b92945d2e224ad8a9112c61a4bd2716651c5e32fb)
(br 88
(br 122
(k 6 8 0x7da3a3249d478e92983bc48ba3a07da894745c7606c90990ea4c91741a3931505279184d4f2b3131504799ea0e2f0f)
(br 134
(k 6 9 0x11708b1e55a83a2f0f08b9488b1e41e542cd8bc648b83eab519459192b4f2fb1279991913b21dff277d8ad2de99aae43c662ed3)
(k 7 11 0x3ec7fb4c45da6505f6ad0ba1e59a1f683d24fa3ec45c5c91d255aa11a6575923ec4893a3ec48c5e7ac94a87915d9e916c934c649a71713d4550e4d53d8bbed5b11087ca4fa41c2aacd83ca448cfb154754243d07132ff24621dff150b27d93d3ec4469a1e9ec755af110e939291bc41a0699a2e0e0719ec9df628aad21e9ccf62f19)))
(br 89
(br 139
(k 7 13 0x10d26a88a5c07966a861b1909d35856c340a59ec86b6f5276a5c64f22952a282792859b0f146464ad3c93d2b5191c8a5284444f2ada089728c509414455a798abec4f5ea0f2f50793ebe52ec91425688912e9d13d3eab6222240ae793e92b3d7ca1ad3)
(br 125
(k 6 9 0x8689d8c847d5a9788cec879f22b61a28c9e95a798a80fa799ea949ea749d90ead88d1c21c56a5e232f)
(k 7 13 0x2944b8f2ad0cd3f8f93ca845694a4ab4c648f54a4f93c87920f2d4b856c35a733087b352e4350343e8e29428e954ce5297b360e6f0cd1e68228441e5279a38819ea28421e79a3a760f2921ef909d9e55b117890341c4be0e87bd49ebe4494f227a79a0c459221ef913d4495b11699f481a1a87897a5e0e99)))
(br 139
(k 6 10 0x3343e815e43453c92a25ca166c8c99a6a1e63e831413c91f9091f28e12f4b8f9e62286b4c1d4a09f441984888c2909e63ea3)
(br 125
(k 6 11 0x445190977ca6a49d194344bbe4106979dc46964644bc465e79254a0a22445e2a32328689390624ef151bfe2a4ec3f94681cbc51c7e2287)
(br 76
(k 6 9 0x4843fe4248e4a3363a40cff8fbc491a1ef9069cbc69bfc1f4ae4bc8cf22470f246a166c547fa1e3347925e470d)
(k 7 11 0x12f230f269cbc504f191a5f4d21a20e0f3b19a3cccc9d8a19790d284aa2854a3c478a070725cf251886a847fa0ef16683265f0343a2c4bd162952e2071111d446061fcc6f14388695f88b4c7fa22318ff4452130bc546284f166887a46f1206919ea4f5ff211417f8434954991c54546470d21a51d0f48e2af92428689dc849dd3e7a0d3a5a8b3b92c44f27d)))))))
(br 67
(br 86
(br 127
(k 6 9 0x11b78a8c888a18a9e4475191e250c566e8b26447d431720647d46434a149ad486a3249d378aa224451546555788584b31543497c468e3063318e3e0b5978598dc451546526fb)
(br 139
(k 6 7 0x54c9a8f9648f952ccc3c9422856a19a8abed162228b26a88992794bacc7d8f93ee3e13988bedeea3)
(k 7 12 0x11141c88bec464b5868a12d4fb7c8f120c2ce3e9712e7d1077892e8b04ec7cf74b88949ad425d66fb88cec12e90a32937888ea8e4851d64bc6062d44b5321e56a45c1c5096a5649378be62a27a79103649e21e4714ba2c28e966491f0f2b31927d4bc94a1a3e1474b4f4288f238d54fa52c9759ad6220b149c643c4971e23989e4bd4d261cc458f24f0f2975995f155ae9f22cbc5462aa7f81c45f72f)))
(br 90
(br 100
(k 5 8 0xff26a13426cf47d9889d1f64b110fa45e4af911d4b4db19)
(br 142
(k 6 9 0x1e23fd07989f441e628889ebfde2892065260ea10ca8182048949a3d1f285ff19139564b1329397f833ac4712d6498937fa863228c9b09358ab27ba85a70d)
(k 7 8 0x1a70d276f916647d46465431723226cfa4653d4490d46542ff10d88a5e43486c662e2850d143197f91522241e2b3122a45df22ba7d88c941954641d424dc368e7522224a869078cc46763e50d2327ccccd31f6889f286d1e2e23f3d22234e2a1f5f33123e49c642b833ce4a1cb63e2333b49c35fe83)))
(br 88
(k 7 10 0x1498ec1cff28e1963a7fa2f0d11786a3a45d071909151e0e27b1d41dea465fef10a13fe2a26d0788a32127333fc509471786b4c1f53d46622475177ab24045b24914acf6228a8a30cd4f4f2830ff45cca918688332632fb)
(k 7 12 0x10d3e51108b994d34a9324bc7c91986c5d433912d334ca86a222962a25499788f91257c8cd7d87f83c548b9f652d593aa0f0d50852942494895853d7cc5d07445a7470d3528d34c88b9a68cc34698a9cc62b0750c7427a34e5e2663a25e2f077a89e93d90a94a11a6977c93d4648b12e4653d45a5622c9))))
(br 73
(br 75
(k 7 12 0x15afb1e456b345699a242ad8aa1a991114350f5cca42e4b32b456bc60e244752b456be62a2aab52b52988cbc568b91e22d0f516933211f65ab347abde1e214f18385c9210a9aa9f6f7568389123ecf479485662d1725696b3588850b3433567291e61b3b)
(br 59
(k 7 13 0x324789928b0f183a1a48e1e6f10d94bec7d9a664a647d86121a7da5e554fb7bc44334fa335f6f13a8335f671121505a6649845199af1a689112232bec7dbc487b243fe427bb4d32ad2464a43cc8e1e4551121b2329a434eaff69ae423b375199a1f6ad97886d1c476aa98a3286bfcf721a4650d7fb345551941de24943e86156973558893741e2b2f3a89895af926240c345195af1a6898b34ad43532b5)
(br 71
(k 6 10 0x10f3ecff22a868578789cc3458c5419d154f56b1d7fcdc2d4f5878fb1a71d86a223ee5e08ca7b1d9b9a6b53edff271ea2d61a3ec274c95acee22f7)
(br 123
(k 5 7 0x28487bd4195f70d21a34cfb88ae46490d445a6242994943e9333b8789dc45f6ad)
(k 7 10 0x3ec7d87dab622494fb86c8c5688b4a56212a668cd4cab43ee764c90d94ac4af0f04c8ad92c8e1a0ad2e4af3b8785895b0d0b12b647157d8d33ec78c7519057568f3157fcdc8790d9d87fbc486c8d0f3e93212f56c647f879a3c544f4b1a3939535fe0a1a8ab6470d7dc9c648a11a4509927d598a128ed32770f5c8175a72f24a4ca555a4ec43cfb290da8e95a53478cec64ca4fb4114278a656307)))))
(br 127
(k 7 9 0x2e4458deb108334cae3c50d58a643e9725a9dc51cad2c4ce2d4314b9a39bceea31328b846546fb146468ea48b4d721e23363341264fb0a12431951c5d6222a8ecdd1722e570ce8b833632832b84dec6a30cecd31c7d6a8f)
(br 139
(k 7 13 0x40ad47d9724356a6f0b186806f9cac6330d3e54208d5199a95be428c66ac63206358c663b0d5a886a228cac44a99a58acdf63dc1bd4ab38787cad4b113d2a479255f27aacd928f13943c69a457219b2334c91a2219b0d4ccf79aa3e791a63e6668f9eea556851bdc48992d3272434f548a1eb90e63dd46b50cd3a90d8ea1e25a4f666f9266f564accde97)
(k 6 10 0x1323b8b510da3ac44e51d3f833c55110b18a8b53bc368ea3378289324a91543d0d6688b0cd8aa1a993cab457e7222e1e12a66ca522434669455ab91114350f5c8992065199a755a9bd2f23))))))
(br 100
(br 122
(br 139
(br 71
(k 7 10 0x106574cc5867a8cbdc49aec7b863a98f99992f4748d3e526b523624d2a7baa427685574a9379331ee4393f3b419093dcc6214214a92fa343e50a7d49ac427d2a588a9cc41f5622452b3d8492d4944b6a7310bb24d0a1bd2a52c2b927533ecf5f252c4aa3298d4deeb3)
(k 6 9 0x16a3dd5256a4c568459f5624a51b12a32a8211d227359a1c24d5a5988ea8248ace5211d50652b340a5c1f56259893b041f2476927d58a141f562a98d83eac425cfa1649542acd029f))
(k 7 12 0x9f15a5abdc8da0e25242a04f143c40c1d3eb124e78a361673b1621b4815ad4e0e204f181a1c9b92594843ad4a910f1b0875abc6024a40b28756962f181cbc069ad427ac427ab612878d89751c9f87be415a49d6a878d8ad11d43ad5e225c5895a870b178a7e0616a58bc61f23))
(br 98
(k 7 10 0x24a5696b0f3fc25ca99be5e20eb513a8dab50e1e27723a56a1c21d3a21de2979188ead4bb7fc040e64bab50e24c598851cc9756a1e5e2b425d3a1dd1f2d24215d9bc1d0f1d047a55665854a0e29356cf62e11ebb7fc2484a4612312f3b9ec3c15a6725e7709498ad16a1952f46d5b09439fe23c529527d2b4599a649a4223dee2b50f1d102438814a95a24c22cf7379268f54823ec26152cf62ef9)
(br 90
(br 142
(k 7 10 0x45c34d1e3790712f0149cbc4c51947898a33112770149bdc8cac44088f588e220f312933d3e892a6b113e51241c939ef3b13a1373d78a372311625d660e753136f127878a4c9b32cbc4dbfe0224c84a923c5f27d1fe1b4f978c7c9ba3678acd5a87)
(k 7 10 0x1cc40a5c4aaec8f976ff08f23e877fc048ba3624c1f5a68725d3a2028ccbc98a33174789523cbb7fc444392e126439052a23c9b21c97808ff56be41dc9797832cbc274ad97cd43c67613c6597a550e088a544aab6764450997a1df23c497078a562213b35206022b5f2879188f4d4a9131a9a8a9504bd2cfa444813052a56be62f25))
(br 86
(br 142
(k 7 12 0x3c64a52a7c1fc9726e405e29327c844cc26eaa9fe77092651749bdc42884a4e7622ca50f98d9fe555e2854fac43c64a3fd033c51624a99a12a29ff033c53a49481c247faba2235539a0624de28b109aaa4e8185978a74ca1267340c97528ff0932cd621ef5350c248d9ff0120680bc50a87)
(k 7 10 0x9327c97a1c4b8fb498954ec994f8fb13f3b2067dd4d2f43a742552612a4ecf2550c63c9f53e12b474ec3ecbd0ef110e27c9da1d2f788a9a1e36f90f149880a741f4f2f14f8f14b85666a8dc047d8f93ebc50f2307da4c69a7d3a24c43c6df317))
(k 5 9 0xf713d7c9ef1710a9f10341e4a9e9118c847a1602872527faec4588f41d0a28632b1)))))
(br 124
(br 79
(br 86
(k 7 11 0x24aa083fa1e2b231f63ecaf1722e265091271787892a2a790f621e2a8b116143153f92e9991884a14a9246999ec2c491d668e163598bc55f70d04c9a28745e464b4a383f98c8328d474389328e2f157dbfc13299d54d18e87dceca3ccc4f50a4ac8e1a0af1f4ad33043a8e3eff0633e93268c8ca589934646344499f52f2f8a82ad1c95a760f287919fc951233ea228ecbe4af1)
(k 7 11 0x69c5d0922efb9e936c11e24dac4508ff5d89ec5d6643c509a2d38ea9422f3b1175991758c6c5751722e7958c361e46c87a3686b05a6f511759a1a9181a28bbd4f2b10fa236798bace1e1330d2c43e92a86acde2cd))
(br 88
(br 67
(k 7 10 0x344445a31d09c9f5a22847fa2a34d379cb463ab508b89b99e2ab53eda2cd11b32853195f62848bb4c9ebec489f6f14a9474748bce4a3a2e19a6541d847f961446469b5ac348691521a8da2b1d5abd43fd0a194ff868653fe2a117154341a2658a8854561aa191855636194a37fc5491a3646c798ac35f64748d89591c344592324e660f33d7dc55e2ad)
(k 7 12 0x21b2343c56bc48784cab5e269856c34cd7d95c86878a9a4cc544d8652131556c3487bd487b352622aad10d49b35ff3719a86bdc3dc8a81959a7ac3c84c767737498b99464344cc7527377f91d434345f6cd23a98849cde1a0fb4d22acd26f1d68ad44ce3a2cc4aa562147919e6e9387bd62e8f))
(br 67
(k 7 11 0x929966f1d27a45e2a5850166bec18b3d0e632c962e45e3ad31a6c11a228b179285862ad13d428b15a3c95061124da84f524a889117fb463a28a8ea2b2f47d2312f8a99b1b11f969354bd2d8aa3aff80ad4928972865e4bc3ee772532850cbe2a284650a18ad8450983258b83992f8aa848a90166bee3622aa127a66828526678abedfead)
(k 7 10 0x31462a46126c58bc3c3fd1762862bfd5a4843999aad4989689390c5d76fb0731d4994988ea8c8aa3acd345fe344f58bad434c1a31d9bad4598cd3dd6b3b4988ecddfe1eab50d126ef55ac749b9ea0df3d59c3e2e8f0ad7d9a6102629bc5a95a5791897cdc994a526494585259bb44f5282c514248481629eabb1098aa3a96a5e92ab62e97))))
(br 88
(br 134
(k 7 10 0x1072b48e95b0945c21d322b62f231064ed078484a91a9308ea1d1aa309d4f89d43a0e2f1926e43883a1c9dab6120958c89a9e55a9f8bb4c9b89ca4e4e12727273174791905793ab53e1614650622e72cd2329514649ab50efb116338b0a331f419031199da0d764989ea4c9ba2f198e89334ca39d424f1f888d39c89aa046da3a0c2071948e3ea393949c750eb5)
(br 138
(k 7 10 0x3ed2741d370fb419a650dc42aad38384aa0c45b4cae9923226542265f6cd1f624e6e344990959e9a3175a93d4644dd06d166a3c1f53d7d8956991d508831427110615da6991420f33d0f250c85a7175683ab44a166a7c10ad36888ea15421f41f5a27509336a0c1a7111a73968c756a20e8ca8427cf245b459a22d190f24c916f10a0c8d1648c8324da2a106893c8b4985951bed5a87)
(k 6 8 0x3452946443a2e8ca533d2333504691169b4434d1942a854a47c8d25e9ba844c9174fb4c4593e27d325549922d0ef15689ba2f1910649b4450871286321a649d271168a1d6b1d)))
(br 138
(k 7 11 0x1168d07b15c66a4d5afb1262e24cc054666ad45c880a8c1074168a02cd5aa3c45d4227b1749df612a19d46fb29aa15c8d32847dc847d927699427508b468a37d868c9da650d3412b4d6994248c8f8aed390c5d5a9f1a24588b468299066722c7328244541a3a8ca0a4df63454d0ce399174124d4244519284a0941419118eb44b89a2224999ac056a87)
(k 7 9 0xbb1193a9065dc4493875264a3d2cee47d351271113549a3f2743c047d9a61432d14643bee02c50875a8a13ed5a46541344fba6b3410f1f2344250ea1146d3568892857626e8f049a3e321526f26602a311ecd23227b116882e93327214cd80a1d6b1d))))))
(br 105
(br 106
(br 127
(br 79
(k 7 9 0x11790a3a1167dcec9ec5e22ad2228c88c936b186b0421e322c4878692d4551d46443898a726758c35422327928d0d07d45d464d4f31156ad44350e3ed3145c4d93d8bbe41366799c352a2c458c3447c9ebeca6a927d8aa3af127a4d52d0cf2f7dc455abd)
(br 75
(k 7 11 0x2428e88fc5e22ad09ec859247c869be3a4348abc43d89d942a58b8634c8fb2156b145561a3e44895558c352a2451d628790f2b14541047d8a93d8ebc428a96cedf71156af49ea42588bd45e2a4bd2747d178889e963333ec4f673171f68bc45222323cac431c84588b145c541fd1f8b89345c455ab9)
(br 81
(k 7 12 0x2b45e98a4e572282909e2c51e2bd56c5c88a4245cc122ebd9c845e721668eb918a56af62a22ebd7882d63e631725aa4d1e6723a3c52124d5a2644755a935a856d341413ed262a4de1a7521a62c5d72173111230d60891c7d4718a5698ca796a222ad7da4d7a77182107114551d5a9128ca1a455194351d305423e5214550d4758a87)
(k 6 11 0x115a3ac4609155c8b15e99c5c97b070ae3c9821d5725aa3c6088b5c8995a8955e9dc4f6228e888a32c96091d1f70d5e810664a3a7d98c4420d1d98c549ca3a64c644cd279c9338ec356a87))))
(br 139
(br 134
(br 79
(k 6 10 0x2243cab44a4794892d98a54388559ddee1f5620e240cf49e9e4a359919508a5a7b1156ad421cb3224a106fb59639aa4695988a33eca709591a8522c1)
(br 83
(k 6 11 0x951464a9342d673131225a9728d10f5c8fa48ac42992a58a3a44d5a2af1322658b0522ab051ad4155123e942c1b59199d96b87889ad63a2d7352042996b94807b25286976b89b052287)
(k 7 13 0x4093937a541028d8609944f4cf195bc7fb5ce52a205428712a14c5ca1e8e95a777b848ae4a1226ad1631b3faac2858a1d572304bd48a3a568ab9b8b908d60942c516288ab51d3f8474feb30a19c8de2466ac543a8c409624f63a12258ce52a1e55a285312b47bc7456a458a2c437bdc2d688cf5299ca441e463a884d6a2795883cd2d3d88ab57297)))
(br 124
(br 98
(k 7 11 0x2a464a943fa46182f71fcde1ee6f9583b9bc41a1e8ea309eb254a4b84a946529fc87ad6a394a25ca564cf4de5848a8a5186ba5ea24294a3a3895295933d43acc9193d879310f7298ee9d4f592ab1458989cc4cfa5590e455254ac4550230cf54aa7)
(k 7 11 0x2267d22621d13310fac10898a7317b8fb0fa2d66f7da9c7d8faa307d5186f53c95820ef4727a1fd47989bc3064a3c6629f2ad7a9512d1564f94f256088729c7ba7d6aa10c925ea59688912a27d2d44af4a6a5ac99881f4df390f14a91258451a250e4fd1c3e89f0a687a3b264a21c22460a557b3943cb59113c98252a7c10437cc44f8834ccde7d4a88952b267ab3))
(br 120
(k 6 10 0x9789592ab44a84fc955ab312a27d5abd0ad978a507f569ec5e9bc87518649fc649bc2567264a1d664ac8753b14324ad6294e0979687f12a8792b256707)
(br 136
(k 7 12 0x871f421cab4489f3ec9410e8327e8a55cf51901b50f2510f3d4492510f3d3eb0444ca321d1212f43946899283c8b52f50e43cc952a242d67221e1e51d3e27d927d9e844ce452cb49d1399e9f6324953121c96a7a4bb260eb30711e49e9f53e25e0fa41cf5ee9f6483faac3e9f69703cd15f61e4fa9f5e89714a25f2528f3d3ea7d66ad1462248d244ab5389ebdd2b25a41e7a9107b7dab52eb9)
(k 6 9 0x15ab915ac509737899294a11431d43acc909623150ea710e3d82a4a543acc4b94ec59e8a14c4bd27295ae450b1429682ad51898a844bae49cab562fb)))))
(br 85
(br 134
(k 7 10 0x10e7bcec7bc4c474ee4bc8c48d2a4455a2b49b488916091d246ad62c94368b1428b1918f70dab1488b1073af88b2433b36c455a10e8d0d295246a1474474e2ad62894a46850b124ef7429129f13511311439114a56b2e8438fe6558a4582a71133de1e49d1f24e7ba7c1e4a39389d8e3277bab62221ca726c47926ad8e8499dc58a9e46b5)
(br 124
(k 6 9 0x1eec91933d193250a14fc545e8a72f5220ae7bcf593130f72849598a7a27aa7325ea1dc4f6828712398bdc8988d2754d989ea9ea9d8b0f)
(k 7 11 0x245361528f5a829d825a9933d1825ec951212e1fd224d89729c9447cee1e46d47ad55a43c56a629ea2c9092d4f4ad2c8daa706d56ad572f72462652517329a384586d53ae5220f729d8b235689913250d04a78e8a388b1b682871294768e776492149c29bdc509825c9213dd8a770c110a45b14a6a70712851611ef74c9133dc38c854e1533d44c47942f764c761ef5)))
(br 79
(br 134
(k 7 10 0xf73f93b48d2b252520fa959d89591ccc1ee959dbec12a50a9e4e878a749e221ef3322cfb0e215632448957aa9e7626c4aa9e46c10b110f3d87a4e7b91d4c47bc9e2210eb33044464e445eead11143963199d89b29e46b5)
(k 7 10 0x1f65ea11123eaf5f3150b311b53b05ea16a5ecc45e87d225673d043a9d82f57cc3c4f56a2f64a27a58acc1b44dbe6628cad49790fa388749536bd3e93d1257bb0425eb34c5f628e871e4f792af51213d9dbdc4ed2fa38a2a0d2f7bbec1f5463c8929d447cbe4186d3ecedeeb50979043c9f64a23e97a5c43d454bcf34725ef77daf55b11))
(br 145
(k 7 11 0xb5132182993b9ec7c8b58685ec45ee6f0c12f4ce3d456c45ee26488bdc2f5f28aa23471725e90d5aa4c5e886af52a628f75c9bceea30ad2e6222e42c66626e3abd0c66297aad86a5c435726290d6090d43e9a30451b16523d487a2ac54c88cc34b521e86b1526a7)
(br 151
(k 7 12 0x62c5417afb5682f4ad4bbed73111723c57a4456a2b41bd5256b1456a56b94bc1c304b5508f5475151ea8aa8d8a2728eaf4444ea047c95313886d2f4fb118ead41f4fb5896ac94d91544450a230724a89bd44c498a25614f5f24b47d7ace4928929c47d2856a7ac749ea4e4b51d4960e4f5f21133d2827dc643e87d52a3a2a60f2588b256687)
(k 7 10 0xbd31488a3a3e50d4661e2369391b41c347c9ea86c3d824f4f50538791d9e90f7ac358aa7044cc47d8c553cf4ae92729e82f58782a4a1ac974938852c63a8110f4acd61a4351b27b0f0539528f9ebee22b30bd7c8f14760e41c5c8a362ca45097a28d8af98a83e9f6bd13d3ead4a707d3ed7aad1f64c60eb98885c8ad7dc351121a3de22232b13e41f5621193ea0d0f115a8f921e4392b0d62a9e7693)))))))
(br 100
(br 122
(k 7 10 0x21c4c60f2f4dad41ef2f47883cbd3223c994facc3c65ead236049ad51e873de1e24a25c774c934428774c9415695e26ab10127d6a10e4fad48791d89aad320813ea1c80a7c368b54daad82055c7d2a7bc047894328292a5d571356c8c8984f897a7d1eb5097a3a8543acc1b4795a85ac750aab8d8872264be36b321e16a878da7c89aad82f9)
(br 98
(k 7 10 0x1ff0720ea92468b9214044f52f90c25fead20e23df241d1b3e41fc874b60e56bc62eb30534f50e424475f325479094c8928d27fa3b0113797a2e7b8ee484ff3dd1e12125a92d84c25c4e32f4bc255aab)
(br 86
(br 142
(k 7 12 0x1629314a4c8f258bfcb32028491e4053a7889d3c5263c62e2f4b10266aa5790962a57fa5c12f099789a97a25e5e90c2436a6a90c0480bc4f210a7fc25624242d49988a74445019da3dee9f078cbd21116b17f847ad521808979fc2aa58d74fe3c98490a5e730ae979628523e232a52152597a5e1210a7f25c8f4f50113208f9dc7e125ac45eeab)
(k 7 10 0x9f8d8428f30955c44304ff8491321242556f788917226977889f23c7fc048988f2adef115acb42560212f14a954fbee2e25c5ea464bd2e7b1e29325e8b91e52d13484ee4bd2eab28e264f19782ae1335156bd484f13ca7e2325))
(br 94
(k 7 9 0x1f7111f20715aa1e2331089b05f22ac6b13a55a1e23251fe41c5aa6a0fab59ec445587d91c950f010653c50e4f855cf4f94484393e55c444f95626c9f60be64a0858da7c928f742aae02b32629284c4e67fa7d827889108711343acc2762e8da7e4ac17c892c6c27e372309f60bfe0295)
(k 7 12 0x1191e22228f8cacc526363e64a2ce0ea1092a369f3fe0220325305f21ff013e423c7d43c4421c43a7cab8894d11e60a1cab7cc940f93ea1cab92823cfa2a4e2872ae3211e888a98da0e8780c75360a912f47cb50e25a87558711f53f1104ed2f43a3cfa0f744a3e5af913d4f81c50e55a6d3d07143c1e4a41c3dd3e0e2f755a3e321279e9ee9f1279e9eeab80c7566b5)))))
(br 94
(br 136
(br 86
(br 79
(k 7 12 0x52d844b9e33d4943992e46c218af45428733fcab8a8fb789454948fa4eb3a587323eab3fc92bec264e6b3979e445e1a14afb7885f55a8c1e4344fb2bd55fe558fb868fb5151578ac425ad12c8e2344f2425255583e879a2c5e1af7)
(k 7 11 0xf63fd0d3c4788cb1d49a8c3c88d7b89351aac1073de5e7b4d878cbd1722eff5183eaaa86ac43dcca554b94360e78a8d2623a97bdc89a3e4b479929ef0911d25e57a3b4486a36978da78c5d567f10d11f3ee8a5161b1711f5c9e32f3d8f748c28d453e9f686c5c3eaaa7dcbd2615d2f24a2985386c5c97a86455258fc248fb455624e4763ea323a938458fac45592622cbdfe97))
(br 104
(br 79
(k 7 13 0x4e97c7d212a5a4a3fe2a25efb25e338f71fa288da14214824cd2cee46c4ed2d0609eaab2f7fc549ea5f453e9e47d893a469b338fb3d8891c487a4e7713a7fa0e861fe55a6e5e871454e93616aff3eac41dcfa24e774e956a309926c7110a4d8e23ed14e629445e6a0b3352a9433ed1fa29dd3af7)
(k 7 11 0xb13dc7b9dc4bd024e9315545a8b5aacbdfe8711d9785cce4838b880a6440c75171013ea4cee2028ea0448e0241a750ea322e0f630536594384e91f46b048ea8ceeab13b48d530faaaa3f458e83aac67280895a02b92723fd06b14293209b4294a329453ea0424d2395a02b92ad4697))
(br 92
(k 6 9 0x424fb3da6c848489ecdeab095c5e0e45c7b0aa429171f5553a88b413ba8c2162e24c51c5e562aa3ee6a85489153ee0297)
(br 89
(k 7 9 0xa525c4bdee2262e4baac23a652ae6209197ca43dce2ab928b54ec51923178688da649296aab80a1c2c8b53888bc3421d0b1b3c4fa23651e4e97a1c1f65ef74d88708da167a92a1a7924a3ed1786bdd129f)
(k 7 10 0x13e43c24b510efb1152d50e06543c6c9fbfcfb3111d3d93e27e5248d2f4e844a1c3d8719784394c7b2ab2f2cbdd57251fe1ad310b57f9f48dbed0e46c9d1f621d6aff5192324a8faadef011265581c63a93bfd234392349cb13dd3e48e4a3fdf70d)))))
(br 124
(br 96
(k 7 9 0xb52cc8b91b80a5413a3fc5d46236954f88755b448b8fb42499c6d3e45c8723684a7cab6884ae5ea3c2455c4d361094f93d26c6543d1c0cb478b9bd67252467f9230e69e9047fa46774f89f1338b9bd6624b233fd370d)
(br 81
(br 104
(k 6 8 0x1134543c4ab988ab62c5c96a268487d3163a19c3ea7cab8acbc8489bcc62e44c488c52cc5d3a24c7f55c944ae2e28a45e9a7d20d3e26f1748cef1b)
(k 7 10 0x125202869471ee6f0b286865276028792c8c46e0286bfc494ca4f93d0fea3947439962eb32128b87fc062a48d170912def18bce61a27c4fcc4910559049991c064a9522e91939474ca474156611962f399e8789bc1f52e93958933fd23262a0923246ab80c9424b01918f18bce4eec5))
(k 7 9 0x531fc773144950d4050e9b06f2962e2950eb31622aa24e49a6b441e62e91c3491c952a9f101438877f9661015562a954f868c5468c741553ec55a29f9790134421e4697a6c0e60e36132d1d0eb31a24251b4aa7e4a99)))
(br 127
(br 81
(k 7 11 0xc504fbee368bcb51d0f11064fcc52a5248bce572628f116278c5cfb56c54245314a8915c84b90a916291b4749bc542e93f1f56c241f71b13ea6c7e5a47e6a10f1b4e484c1c629364dc9756a0e8d0e2a687d3ed5a9f8a8b5314ad8ec0426f1f849012543fab5822d45c95b179c84de3b0923a94c5e0f0d)
(br 86
(k 7 9 0x4bd1b2b91d83ac48b8953baac84a3a1a3093c486a3f014a88e9a3090758aa3af1978a1a131d0fbaa8f30d1a2525393ac556297115788d11830d42497a3af13c90926a8aa5b0122af14a91d0a19e4e3152aa3cc35629f)
(k 7 10 0x62a1c8e9dc4050e9b131424f10f1b3c052a0b14be4e536cf1568a7c4c50143896a2a954f88ab443463a9b136455a29f97a64345624c8136722d4b1aa85a9324d80c551d2662c56aaaa3b0d4dc1c3453e11b4fa544dcd60219c4e50743819d6b3958a6e1ac1)))
(br 134
(k 7 12 0xb313e791525884b9228759c1c41cc58e819562a9a1c9f11a12277a98f14fa5438871468429a5e248b141bcee1dcf658ae672a30de439394a53e4e4911625187948a1c4a83ccd5129f59b0444cfe1e5134b860bdc4e6267ba5c89a362c4f12148d519fd56544519eec12c49cbc4918b19a8b13c6b2794f8789fd26ad)
(br 132
(k 7 12 0x13548a568eb4455b1424e56b918a991666284f50eb31a29f4291551c6c629625c88aa3ad1126a3ae48e922c55181250f47475670713544843acc9f4a8872ac96a7da2c10a0a943e98ad14991b1672f1a2598d12963e971dd562ac59c6d3ead)
(k 7 10 0x18a68a646297268a8cad18a23a56a4da2345021fc95a4d72344ad1a262a0449a562c4d156ae52e28c9525c2c492315028759c1c27e3625e9f12715568ad1a25692a1fc9310e3dd1d8aa32cc25c4a98a939584bda29356c560ef1))))))
(br 124
(br 96
(k 7 11 0x26d0e4fa84a29570110e49c4ac6d3e21d56d110e12a9d4f893a367bc05572508ba1d664d89116a875390f40448a9c7b8a321ca724af780ad5560ee48d36b508249dfe26ca7918772d691cf62e954fc3495a4a9e887a1d4e1ee8688d2967b0f24a28c92bde1b0155b1443d0e13b0f0c2938954854e49c9d91a5f1b23693a470d4f87f1dc426364e6264e61e87068c3d012bc9c4864e919218d89189a9d56f5)
(br 98
(k 7 11 0x929254e890c6c59cbe3a990f12764a484d18ea8c12ab5438809a48ec4d4e46c4e4859a94b0f09ca1d6a688d1929d51e0779ac3c48637010773d64227297096a7899ef1d4c83dc938bc344e446cf4f5389233fcee1fe773d54224a9c965a31d0d1929fe496461dc878dc0546ab)
(br 90
(br 81
(k 6 8 0x11287113173d48e840c750ed114210e9b8682749c9950f1d68ac4475a2ab1151024ec5c559328b9dc91bd52a20c8b9dc8f29a8bc6cab11d93a75a29f)
(br 76
(k 6 9 0x11e25a8ec8e36873fc4750eb312a3dd1eab10e7b88f7a896a3aff5087ac54405319684d7ac6c8dc952a9f)
(k 7 11 0x12515701097bfd3ed109b202a75589b4fc344388ea1d622cc80a547721a8ea02a7558813445090268d347acbc435424a9a2b14fc6c7f83463b2543887092b450e564d14952a445ef3b25622a8ec9c873dda224f157acbd3e13e3d4d18e92749446c6e024e468c461e8720221e1e9544c4ee0292bdd568f)))
(k 0 0 0x0))))
(br 88
(k 6 8 0x464a134420ed10d18ea84509a29f5a91726c23aac558ab45a5d5b1520e41ca35a9071562aeaa4d4f297568b510e4649b4fa54559174fab5830d)
(br 82
(k 7 10 0x10725c8f07d8391e4ba8c2395647cfb4d8504d2a34791153488c852ead3042e6222848f14268a7e2a444a111197b463ab520e28d5a146c111e47c2860f214b91b4866aad84845cfe5048f5183469b2f4bab62a1099794628c4be129790ab63ac5)
(k 7 11 0x21a45cd122e4587968c5622ad11156b041dcb951982479154343051b43c051a14156c543bc053243421d1b012b4439a21e4a356a7e2221a8725e43b44126a33b93747ab63ab5096b0612034cd4ee992831b809011a290c2480a2a22f37486134121212f2f8aa655a10e56cef1b1433ba7a9791b90ab63ac5)))))))
(br 93
(br 100
(br 96
(k 6 11 0x2029f13eb308089b95d0792c2d173fcfe22f090771ce132922e84bfd3e95212558589f423d2b2d858a12cc9f2ac4aa3e2ef5)
(br 131
(k 7 11 0x96cec929eb0b04689f24d2b2d7ac5c2d4f2588b5126c50b149bd62e4745eb3445d2a4756266bd61737125509252cc92a12955e99a24c49c5d8a2c458a7c969334b6261f5625c44ca559b0b14d5899a848c52cca123e5b177aca4254cd14ac51321f49994bd6163144a8936299b2524a2cc2652a9f96bd62ef10212994793e955aa3a2859a13d8490947ccd8aff)
(br 136
(k 6 12 0x1667d2247f96627aab4b52a21227c5d9289f3fcab8e9c48ea247d0ba3e8992ae5a9547ad413e733c56621697a7a7b2cc4be4a9ea7c22f0925e33becaf8827dd153e733c44fbfc3b9093daad2abd)
(k 7 12 0x1124dc2e5b0117a02d52e53b0cb58b0921226f2b24e9ba6e031d1099783d52b372529b99c156c5849ea9785895078a7d2af58b855c4c549f4558a9aac9913e7d858932ac9f8ba544f9562133b2adf212b3b264ab858953e4f11e27d8bad44ecab7c88915677858f98bb144ee0213ef58bb351f25))))
(br 94
(br 136
(br 120
(k 7 8 0x27c499563ed3ea311f27d4e7b05ac2d3625a1566b17538fb09f5a94f1f0779a87b5850796c5d2b0d22e264a78e853aad2b1554c8fb2f8a8591330721b1712f7d90d8b9dc4d87d2ca5c254a37f89555a9e5aad)
(br 85
(k 7 10 0x14625a533da5c9692d8b92d1556a7d90f3ed2d849dc848a393a2e14a7921b1725a8791d8fc2489a8e8ba5efb3b90d4bd173ec97a2e7dcb48f9f7094bab4469464f87912d308f23da54408fb0fb2fcb52aa33b8a34bb44528e650d0da58a19cca1943969ed2a30496ab47128eafd0c969ee26a7)
(br 125
(k 6 11 0x28d2f1029728e978b328a4bc67a9a54d1286a739a1a9f1664a9a2344930b3254d14fd4ce6494953450213f314d4498a34fcb61b17095339463462e4249911796a5ead12a56a8d2e28d4eff)
(k 7 10 0x34442e8640566812162b4958bc341f440a554629f554355aff21633a122167d13e953454610b96a5451b450242c0829551a0e9f13e2553220e9f1370b0fb1751cb61a25ca714e8306f53a8c5184ba8d2b2d7fad44aa8625d661f429e06398972a6859074f9e64a1dc83a7d179ea5458b46530f))))
(br 127
(br 131
(k 7 9 0x2053115a42d470d095122c55195b0914d4750b51c046884acb6622c4499473186858c345892651cc4d1849151471d80ad43165209f4a95a0fea362c5e5a58cb9ac6930a73c85393f4b9689f29c1f52f2fb1a8c27c9796846a7a952c4ce29c9f3ccce2af1)
(k 7 10 0x4dc552a68bc4fb18a97084c052e22a970978f8978abc52a29e7d8b0cb612976283e8b596a5c4b52e25d6a0cf1f45de29525a45d1d78a9e72a310112ea39684ac5c51c75e222a8ebc48e83cbc62a0fb0123ef1968fb2c280cb6129797ab442453c35f6c1))
(br 133
(br 120
(k 7 12 0x26cd108bd8422ecd33898c5e5b394a9361398b9dd8a0f27f1066726e55848cb6727768a8c2561a1635184ccc52a5899c6289f689e62a1467d1614a98b1712a990fe4fb465b071458b8970f24b8ef2f8a89ca8cb18e849a8c68a543c92a519134bd261e5172654a7f11f52a5e5aad)
(k 7 11 0x9790d44d2f62a6486a0224b0143502a30a38089186ab48489f3c92e1254b602952c55a4052d4949f60c3c2549b9032526f010939bb4546254d123b018384da8c9696224e630786ad40f2534b90d40480c24ee1414b64a49612776281f32d26e4965b094a902776884fcd5821e451cdc11d471724a44d25968a34bc1e4a61843c94d4b4384a5c7c886ac317388c28089524da24bc97c0446926d1849dd5aab))
(br 139
(br 120
(k 7 9 0x34425496beda24b4f96288ea5ad13144a98a328953bc3672a323a25ef9969450f92aa561aad166166999e45652a6887749d8e2a0f333868a3056497314aacca5a66254ad316267b1a2568a3628b6ca5594c44c94b614aa4e5b07)
(k 7 11 0x952b455a8c4096b0718243c628a59e64afb0d17db0652262773149ca4a4e4b1c965ad10f28ea4a28cd196ab45692568b0556f9156264ad13768ad40eec16895a12a429dc3bab58aab97865204b583c243c87f13e95968551573712a315572d26e27df60f64fd64f996c9546122acaacfb21e7d8a724557512c55a24cb5838b307328d3efb0ee53aad830d))
(k 7 11 0x44cc125e60bec09592a7c929a262a272f7da1f2902152525a93a4a957db053f0d15a344c52b41e4996889756c565ef112e4bcee25e7762896c9da21e4979dc3ee5a4952f84a5c8994aa7568d129d82ab)))))
(br 124
(br 85
(br 86
(br 83
(k 6 9 0x39c44ff294528e615f3ca96872122e93852c3c73a1a5457e864781ccf34323c418e75f9a8a09e325121afd0d4a4749fa132557c92c5e2313)
(br 75
(k 6 10 0x50c47e869507dcbd439a8689f65acbc52c5cb20d13fd8d438fa8c52a229284854a537d8a544c634c89292f9ad3da27924a25b5f1139a94b77a18fb1f6892d65f09)
(k 7 10 0xb13ec58946d11139788888e5924ad151c5c5a8899e4da264fb2d52a16da206d1a5275312649623138ba3c0f325899250d12acb4929a2951a2929e6164b45288f6896a791a29593823cf24a92c369e223e3b110aa84a4c849f6a5978479e4969e2950f21a52a51c4428caa84a4c92a5a9e92d3ecf197a962e77)))
(k 7 13 0x898f2c510b3d4f2b527a86841a045aa4e5a9518a9088f424869e62625a8ba3c50ce689a9d2a2d48eb165e992025a9a21dca726423e9a1a28f96ad44b94e938fb3c52d8bc352b11011f3b91e811e2898e88346ad5a20ee45dea25d6b2d13e7f8adaa72d272f10559ca234b8bc352a22e7d9e30d11e4ba358aa3044d4ea57a88f4f4899470d106478793ba358ac1))
(br 79
(k 7 10 0x284990ee2ce1e18ca33fd177db047f9e22554660a948b92e5190d6090d87bd46893287868a8de2cd10d4a8b325ea1286978fb3c4ff33a553224a2652a66a5e730fb97a4cb3478869fe7893229b2b3d62e9522e42c7ac5d1e78b4546b5)
(br 88
(k 6 8 0xa322e8f21a2b460c362e223094b849c5d1f0f1fe3fd5a1fead6683064eff09560c5e1afb11145e1a19c4be2a9712efb22a86c5d5af1)
(k 7 10 0x4965b0b0fb4a94262859cb64b1724a254c5103258b8fb889834514292983291f631450a647dab52e608952b4b513d4492a56bee22ff0cd62932889130ee4bcbc8e8a396c5e4a0ee4bcbc9794f1d0fb9787988a2f2d07725e5e2552f4b4a7a8f21146598f2244a11e4ef4b8bc955af1))))
(br 127
(br 82
(br 136
(k 4 6 0x204faa30fb9e9551f64bab4eb1512e5395b1d)
(k 7 11 0x7896a7d99c455724a9413ec359292aca70962a5c424ab6291d50895a9ec54ba64265e2509567d9014651d45431915474a6790c64d8cd29cb4628532ec252ead212c120213390a5c2429796c249995a51bc58a05089762d364294bc4a6c659a11a7d0fa4cbc48ba124ca840baf13e9425aa7c998286667b41a9c29c952b6aa48442546753e8f13358a18d42978a8a71065392ead31409f84c84b149a863b07))
(br 88
(k 7 13 0x45cfb304425178cc1c2852e11e832849793747aac84a5da2132f11328ba84fb25eab10645de2559f60fb3a92c8ba4cab9ba3c6884de3ad13c888a5e751553aa5612978a824e2f1907547bee1aad1a2508fa1f4f21a31127b07848888e31928420e0ed18e9070994dc461ab511e4192e16a6711733bc445df70d465462b48cc565e2d451c64a2bc60ecd)
(k 7 11 0x991f64c94f1105c91a8ea3c975182a8f28ba3c4b52a9712aa788ad44788ea652e43582c50c151a5e4b901304d14794e12e2cc56820aa53a5484a2b2f4c82d4d14252f2f8e820d471722e8f05a9f6a39691d84a5c9da424aa9e22ad)))
(br 75
(k 6 9 0x434f52d44091e45e1b190cd5092a132cd869297a852c5d5af117213307669ea14a29c5c7a84b8aa6a86a2299569e423cb92864aaad5b09)
(k 7 11 0xa3304569829a8ad498de8f0cd97878cbc558ab9a90949a3d5a4644d51ef560c5c2b62a2b61a7a8ad30481434869ea8f8c89791988a3d6a0cd2d632869eaa321b111154dd324e62e45d1ead7899c0ff29475ea8a84f9a31509f99a2f0d8c88e8934461a8f5a89f0fa5a87f56c543387d12a5d94bd42664216a9f99c35e307))))))
(br 106
(br 79
(br 139
(br 100
(k 7 10 0x14b2d12a2554b3d24a19c7941e7a7d0a53f89e9f4f2ad1120fe4ac960e25b4919a4a921254cd3fc955af112a4944bcb4cd448528a59fcfb255682675737a54ad22290879a89f67af926a98a5a495314b6a69384bcb40a5a09865af99793147498c3d6243c1054b4125c999413ca368509a428bac19e8a112a2850a3925298895969317ca1f5711e7cd059af5)
(br 102
(k 7 10 0x79205351492062a1e43cd1c8186a8420e19ed6a186c6428496a0450c661a2b5f2b5102988a1113318689ad5e32282797ac3c4d44ad1e4a226624d632113312b5f24c52d03e9126f9894594dac4b63292a944b4ce3fd1e0ef1)
(br 96
(k 6 10 0xfb4949e93b190bd7d9133111996a7ab927af90464fb4a91944cf4b1988b512a1ccf34b5cc348c93d26a1bc799ea1447c9e1ef5)
(k 7 11 0x28cb112e5ac1cae8a59e4a32565a2d60f1112d237214f61ef516b508f212f2d43c1ad02b59e851d4423d022ac972d6232d11eb5919ab92d83851e5b57889e6970d16a505312363cac5f6545312c61a1c44c5f76b07928df65ad1df243c4554533a36fb4b441d3d3ead451d0f9ea1a27afb43cfa3ed0f5c9e6222543cab5e2bd))))
(br 151
(k 7 10 0x156494ad2be7d648ad5a8b58abe4889ea15b115a88ebd593031258a85cc452e19a7d19a6f07d66a5e3257d2d50492a8311648b92f4464f24665b155ac1c28e6725c4bd0451cce2e47d2b4894baf622fb)
(br 157
(br 136
(k 6 11 0x12d2f4c10a79e61e4b9e223a9ec6c4f61e6727a929e433a5d927d13d59ccefb29641c3e90740cf3570fabd9ead4304732e5561023e8c242cf56aa7)
(k 7 12 0x11b649f67a16b3d8ea330f1258c91916b3d8ec0c4c864cf4fb0707d8c94129e1e1473ebc4c90b13fc760ef50a7668a78c9510cd839f6a10a166c6433666878bd7d9e45e99b2d20e878a78c9477db06530d0c17d89eb249915ab511efb27a7a8b566a9e1ef9))
(br 163
(k 7 13 0x3c44f5e264a4f111292ae4e4b4a5c9d6b0d13d17aa39384f4f26724ea38a89e99e22fb1417a89ebc63a88c0c398669cd4e06143962f5444509922b56af90fe1125687d7ad04a8a2325439e6864343ed2a1e2bd1e4c93e96b3d111a98b549ab4494f266a24f533c3c98a5a9285e99a81c3e3a266cd324f1079284fe608608f30d24af14a94181c3e5307)
(k 7 11 0xde39a86a706f286735392f1f08321c4392a7353c6c18296c9e1a0951f67af1434a5a7a26af166c661e33499a5d0f0214dea712f3366bc44f4fa4a9eac9838465623267a4351966c3c4f61e50593078e87da1c5a93d7d9e2a712e4388d9e33d4654f0f21b270b54a4bd93c1e2353)))))
(br 85
(br 83
(k 7 12 0x43444a1b1110d88c6c888f511286c468f130c19c91e2c53d8dc5c86c7446c1550a5a9828f3788da14b5222c143860a1e7614a8ea234311d435128c9357ac6c9e9ea5c91160a3ebe1cc6f22343a38444a54a8a54394c909119ea5252c6c9092a5889529735444a59ea3e2f0f)
(br 67
(br 94
(k 6 9 0x43d0a2368526ce30d28278b14a0838ad4c1868937c83aa3a87ad49788a248790a9503ca5e2e1e5f6ad)
(br 100
(k 7 9 0xf915b1121e819f2254ad88c94818892b6222b5f2b52268d9f24f4b688b1e68aad12f56d1e22fb24a11692ab445a373d7d8fb117251168bcf5f23048b2ba3067b177a9941e46d56836a7a89112474da2d4f2ad8893d0ca2d48b3a852c44f2ad7c889a5e6f25e8b11e97c5deb41)
(k 6 9 0x296870f15af115a7c9e211678ab62b2514a2b50f4b4f18ac5c2b5f28a93d2b5e2fb1e222c3cc3dea0f2ad7cd04465254f5127c92545c89a2f412828bc3dea16a8bc3e1ac1)))
(br 75
(k 7 10 0x4acb44bd2162c741e52a1e5124d49aa5478a3a7a9e58a22ca09118b9e5730f1173ecf24844350bac886c74a0bd66a7962ab41eb2f81a1e2b458c76164452121655e2e959685067a92c3d0b12a4955b1112a56be487a163c5418bbd4f2c9)
(k 7 12 0x42c78c4d17430ad888b97a8ad7dcbc4961a1e5f23e65e4bdf7370f9206f59787946c8e95a64cbe4a7dc9c2849d3c89d28562474ad112c997c5c859f22253d2b4b9106c18690f2b4b9079929f6c9057978573cad4878f564b064e162c110d8cae48685c9764242d2a43562222528ba7f9ec3c545412e8f31d0f1459353cab40ff399e8890fe3cab5e212b3d0f2ad7c88910a5d7ab262e8f))))
(br 133
(br 75
(br 100
(k 6 9 0x1110fa95484b115a3e8b18edd43d62e0731726292a32b5a8b34484fa568b18e9431eb6966a2c495214455a4a525668f53163a7906f4a875224812859a1072235737a543aa84992d49f2d)
(k 7 12 0xbd17a43cd4336ae83a4c3e96b1105a9f245de224cb18cb348ca2a3c5198bdd4ce21a88a32b519b2517a5c99b1796ce4485e28c88b9c9254b421e5b15ac8872f4b19a92f484a9b34b149a22ad232093097174ce3224d5acd788bd2628cb365b1d16a4de4a8b8952c4498decdab84a9626f4783ca1e870f))
(br 67
(k 7 11 0x146c10c28b93254899608f54644cc94f30f26e8ca1e116ad4750f32841cb50f7a89cc6451e0f2d43e2a4356b5641965b4743d82a11065761e117155687aa32a11073323a5691d2b6663d62e6566841a54c52b57af1044cc5e2868712d6a18c81f6730d609193e449833d7d430d033c367287b04ca14d4e632a12b3318a8a5c348ea1e8928c88a6d7ab5)
(br 71
(k 7 11 0x45c0de79928b11e62f0f0ad998a58bbc41178ca8d0f60ad46295a4cc997aa324444a8fac19284a95b2d23a96bc66e16b2d11196c960e2b48ea5a4b55af1119306922c6a22b68a3c65a2c61e3052da5bd62ec9)
(k 7 11 0x4997b0743c83a845ebc483b24838ae49aba26e839bd428784195c839bde24dc6f15d928b0678786699d075084b54b88c1d932504a94a6f8785c91d669bd421bc81294bd7887a912a50de5899aa12559317))))
(br 139
(br 67
(br 100
(k 7 9 0x9aab452d4a22d2b3d0cd9293256822d9b254abc422c39a727f5699a11695116a59ebe4525518e8c122eba4c4a166860916959ebd44f54a54839a955a224495f6ad25a92c1de219a8908952cf41e51e24a795291b50ab5f2112f9107131324b94c429828f29699a272f12d608fe52d334bc1deb41)
(br 135
(k 6 11 0x222528f33b0799ed4c276a9912a5284fe2549e8a13ca049ea9511ad8a129452943152f68e6714a2d4c153a3c868cd4487f569537a86f4d5112967b1b)
(k 7 11 0x9518a44a8c22546b51ea83a84838f9435461f286a2ab53c4ce830cd508670a35e94ec15a8cd29e3206744ad46697af17c87cd04653c48c8455128ca84cecd7dce4465424f5195a9ea2f4329431986c747d91507951d1c3ca95e24f4fb14258c34f910d2c543150f17dd059a09788bec2e94588bc57aad)))
(br 55
(br 100
(k 7 10 0x13d24a0fe899ea94972ba2a48514a7f9e92d83a5496866a5a95a78cd44931079254fa28e9566c944b92b2d83bc444a4a2569a25e892565a12b3166933116a911144a943c8ca54531444c1aba567af90a0cf4b1528b13354241c33a5e83db52a47c22e267c8a966ccd1e12a58942cd096ccdf283d5c3594b3c99a58d052ef5)
(k 7 12 0x16a7d9137899c5a9e30728c25a66994897d9d43a8c1508c15a8a32c454ccecd8c8a11468993166ad46697af17c8813c4519622c54ec108b58ae43c5195092a435193ab35f73903fcdd425aa327a850c661b1d11e2544e9e44b4792a6f94452abd14162a967a0f2176c66714e8f46e424c488cf5190a39f5822af195cc349aa7a5cbd56217a4e9425299c44a524654aa70f229cce970a553a3d9b0f))
(k 7 14 0x19a79879f678a549d10f66a844a942b12647896a7d9373ec832855a3d5194943c96b3d27acd87a947ca7a90962669420fa1e4a683db52ac90b13361e304cd15a44582657d85894acd78852b356a2d4cd14a2d6264a8f13d5622b4f93d59a670a56696b2d039bd52ac164a3c43e6a888fb3c4b921a5ccd511588cd1638fcb483c750f408a5a7af512d7a95a9e8ad3d53d66be43d6663d4f296c1d9297)))
(br 73
(br 151
(k 7 10 0x7ab3496a3297282838b92b62244d112b5f2b5272569392b622fb099085a0a1e2625c8ed7d4112f2d83856a1df24a41f52d839bc13d9fa5ab583d7c3e8388fb5556a5c2b88c9f49ccf43f916548daad43bee22c9)
(br 163
(k 7 10 0x3ec571e264dac8690d445f63eed6871e27da1ea72264f61e44dea0f2bd3362a172fb2861a4350316aab8cd92c3e3a19afb0cd7dc349ea4266c3c7899266c4df210a3c9131e572fb3c4b524a43e7a22cb556b26226712d142494f30d8789e97a5d7899224a79284b5112c98e8f110f4392589ad43e96a2b478a54b510ea992b262307)
(k 7 12 0x1074343ee1b3920e339074b8214cf5f5390e10650a9d9a4647dcf5e30f0fa66b248c8892d67a325ea32419c878c8b59ebc6068391b2bb0f4644c4a166ad61b1d16a78a3619b392b5f66486696a8f19a6724266a5ca70ce2d479479378da1e1ef905aa9c973e8f13ecb5438fb0794b60f0f5c9270b547c1c4495a3ea5c929f68383e96b0f25b079ea1d9311)))
(br 151
(k 7 10 0x107445191ea7c88ac1d9aa10ad838a3c1cad888449d4ad7cad49c95a12ead88bec57d4b3286f25e824cc96c9492d060e506061f73d2b5f227a23e97568ad32ad415a3ec1e9641d2f2509ea9497449194f47cabe9b25cfa41d5f0fa9756d04464fa2a49da567a23f5f09e3995c6d56bee22c9)
(br 136
(k 6 8 0xa714f0f25cf10835395ab53ec106b5538530ad299e4671253ca5b074baf412b07928892b53d5a892ab53d7d822df6950f24f5f63ed165aa94ca1079ea94a920e41e7aad8978fab682c9)
(k 7 9 0x78c1cfb12e26f47508bd7dc3453a827d9073ee1b0f27a4960e41deac927a8c8c97a8ad4653d3d6063260e2bb0f14f191312848166ad61b1d06746d272b56a15a8f28e677d9922f45aa9c968b5339175d0f50a53ecf5934125a51cce47bee1ef9))))))))
(br 100
(br 136
(br 94
(k 7 12 0x14523a46e6a13ec1a2a2410f1b2ae5e1ccab4f897858732ae5a951ee8e8b5215570110951480a95559691b1f6ab9aab47b956254a58b8ab4b8ad1221cd829529497a3a850ae2ae5e8ead50e2b52f0734aca44750923af742aac9c8872af1723af742c6cf14fcf44393e12a870c14a8e256a7e8e22697a5e1612652d0e4bcbd0b13683a7e5221c4b9e50910e184fe4bab44f88943b055725)
(br 90
(br 142
(k 6 12 0x25cf70f747a4c979ee9f15a09383a4e7b8933de1f53478f78d9e24ed2f32a1c1528725d579e9197b919328970da871194f51ef74489f2269710936a8232a1c1b46543bdd5aab)
(k 7 9 0x14a2ecf422e5724d0b4787ca1c47a4c33a7de27d04baae1205743aa42e8d295a2ab48589f42d5a1ef278d8f725cc112e21c9aa5e8a0ea9784ab55621c8cc5c97a2e570da3ea724bd1393a4c4f8972ae5e2973d4662ef71ee4bc2d1f2d))
(br 86
(br 146
(k 7 11 0x12f0b0f24aa7c3ee8e8711f4384ed17a2a153e07dcbe7e84a1434aa5264bd0725e168f03c9fd4a45c3e54a4ad1d0e51c22cca872552621c95090a9495a39e53ef10a39e53e14b2f0f3270f3173f8c1424609cc97a127f0a6791e28b439454741d495abc252eab)
(k 6 9 0xc68f25c991e22a484a151e9311b9ea4225e124ca7c399e222d094284eee687c2478a2cca8710a21d4a4c840c733290a8725c2a70f9ebde12ab))
(k 5 7 0x4f90f453c42825943912ab26417487929453de32282873de028f))))
(br 124
(br 96
(k 7 9 0x10113626cfb250794f92746d0e23c3c87947aaca39275a92a9f2128988f1fc479d62e8792ab446d2a25446d2a9f2368487d2462e2ae268792af42b51e47d0f46c87c9d3e2d5565044acf44f92b2509127cf216a8f49d2b2d8b90925b0f13955c4c569231b12fa0a7a52e4a23c9196c5d0ef5)
(br 86
(br 85
(k 7 11 0xfb0f2b507545909254b13dd0a45c573dcf28f22e46df63151d8484b525474f3013c56a46d432267bcbd16871373de124bd257d91d27ac53d5258b9fc3c878c94929eb2d8b96a1d48e9c5164f4b123a929c61297)
(k 7 11 0x92c2c9297a4962e9311792a8624b1723a62c265e8711f0b543c3d099d89f26f1d44d09978f54b42547980c961624b212c62e8f0851fc3fc5cc645cf7075a68b59d9258ba3d2616acd0b1334c6851cc66d0492af53e2f54116a4962f273ed0f1b19a8e91796851d0e49887296793f8a54ac5e4af1))
(k 7 10 0x314abbd45a98a21d177ac748088744e4abd2027a8f54fb344756a08baad131d6288bcc4505124dc059a0c25aa128749c4cc9198c5dea10f010ca1f53627697a2e8744ad49e83e93da0c5d12c510b2e8b516aab3c9094b49115796c052a4248fa3701438a5a1c4b94a48974958bbd64a8f)))
(br 142
(br 86
(br 120
(k 5 9 0x7f43d0313d4961e81a4c4f52587a069f1474596a92aac9b93955d37339394bc2d17)
(k 7 11 0x25ca0a7ca1a5e8712f5050f010f749850a150e1428739883a5e8780cdc3191749839c249daa6afa825ec050e202612d45ab345e9cd3f1b08558843a7b2110ab18493723e4188fd066f3b06d439ee2144ed6a6d66a4c214cdafa7d0b80a3c1fd4222d6221ca1937aa88bc6e7b210ca4b855d2f30a7d0ab10a18cbde1209e4bcff371253cc9c4265e9706d849161e47125e8d9b56a8716a216128dbde02ab))
(br 131
(k 7 12 0x21d53252f4c512e4fad44989b2850e1bc52942872369f3994113eb503fd4cf7a0bd50940a1454d0e426063d44b5eb290c584cde5e9911905d21cf7428f75499b015288c87bd4e5f015a854cbc90c258a42c96c5c2c6168b9fc1275fa9cbdea8f)
(k 7 13 0x13d42c62c245e90e2d4bd4f9272825ea1c5abdd57010a4a462e4bcb109ec3d22f74f90109ec5e1e9143bd45296a27655a824d912a51362ae7ab58098a0f755ad42169221663177a84387955c0407d54a1e02a53142d4f22ae262ac55c050f43bd41128ccee02cd92a3c3c64a80897c057a2244bd13015a98a40c55c4c4f956f72be50a6212d939eeab80cbdea99)))
(br 133
(br 122
(br 86
(k 7 10 0x7f24a8f15620f2d7883a8f24b2329687992d4c2e8f2589ee6147db4788851e55654ce625af14b92d12a609627892c26a851cd82215635325a2e8f27b84fcd5626147d5c97841cf32d788975589725e5d13e45d56792c51f41)
(k 6 12 0x3041e260922952c4f7479f40f74093e7d488f75287d2943c9025d5a89122e8392d2a12a9794b3c62e83848d2dee8f25e974c88f07947ad420e8ba3c969560cb4928971bc9f9484728a9ad5e36cd))
(k 7 11 0x90a02ad0c1314ad84a02bd20e4055acd182286979cc1e6825ea5e9756856a0e9711b56b360212ac53346698b0712e5e8a566ab5e32d18a2d4fa3057a0c64fb04909e43ca5d5a4bc9504ac1e767d14b0fa9783b14157353c87303a933574792d2aad12e2ae5ebd15a839075eb360325))
(br 122
(br 131
(k 6 9 0x23ca5a36608972554b47cf415b4178c949e99a84a36335e3310b14be9a46e7a46d9b290615a92a8d8cd9484c95b410ad66a7de32d)
(k 7 10 0xf73342ac87112308fa9f48cf413e58c3e7a126505e2690fa3c59a570934fc3e4a8f12a8987ba7e362832d2ba0fa9796a970997a6446c1fd572f508a995719589e21e28f11e55cbe82ad0634a95609540d4cab1572f46d0e27a96a04ab10a399231b4f8586664bcb19894d52e3e1f4b1296959ec2456957130851f4959e90f9889aab54d8cbdd1ec1))
(k 7 11 0x23e0e255823054156a4ab504a8954fb067a13ec156a4abd27a4f50e12f2f4c852cf51e10a47cf60e5452111e2ac8f30d055ac53343142251ecd9281e48733682254a0b353e0cd3fd041fe424aa7df725568ad2a6c51133e92a21c971fc692558a0f2439fc95568692529f66c960ef1))))))
(br 94
(br 133
(br 75
(k 7 9 0x10122af121e3e8f75a82564b0f84c442248e94dee3150197849cb60e21f2540478a5b0d88a6486902244952227d20479788315336124a8e8951d6028103e96b07a1a5f1196a8c3094184884cd61e24448c3448c25011ee89a4e5a4551d4b5e24250f24a55a1b2d3c622ad)
(br 90
(k 7 12 0xc121a80a64a3131404c24048799d32608672ac78a370f889469b11b98a1a12c619291b80925436224350109ba29568792d80855c3e4a52e1b1160a24505318da224c5e24c4c10cd33bc4a5c461a4952d80c1c455119894b8686699cf7222991254350ac14d90118252e230d21a98bc60e9f)
(k 7 10 0x58ab49f06560a1c5691b494b9224ad4f92522488ab50e7922e223257b9114f8651ef254254121311438f723692a1242622870912c5118492d1e4b1222f7309fd5a4342b66b091ee222f74f86111256c450f2560aac0f3154b60e41c5291349ab62e46c9b22ead28a2565a1fe964eccd41c1d3e0aaa54cb1b10d32a644e4caa321a3c8a341c1c488f24c8911e49627296c5d4688ab50ef1)))
(br 139
(br 120
(k 7 10 0x37833a1ccb0d0a3628cd264a39893933421c79aca644393ea386c6c28e9f1354894c1f6726586c4419c8aa5a7fa390d12b2d9c80e2798aae44a66295115262953cc353f070878d88727cf225c3e9227f23633a1d1329aa29e61a5163a0ff1110e41d271313e3fa965aad)
(br 90
(k 7 11 0x8d9028513ec18489ca7c8dc3e233d0a321e9913743e6ac184897a64a37c8f94e43e87d1c67a9f2370f889154460f312622060e2a70f8891d264a330421d32897cc9410f11305f2264a30897c99c19d0ec19c8990de43b061e1129928d078e89928cb09c42973d20c442233d4ab0488c1d3f0d)
(br 125
(k 7 10 0x43c9f244a313548ab42161e568a32628526a794fc6c8796b51d3ec112a3c9465689f2b6371509f244a39290f1129f8d82553f0d4958224a969593cc3448a5e8da1c9756be4438339ee894f8a321ca09f267042a2a8933a7e8e4c4a9a528dcf42253da9c961e2ac52d453c9cc3288528b153ca1c3ca5a86857a2a5d5b11)
(br 135
(k 7 10 0x296793dc12e5355ab43e52a58935252253573ca167a2ae4b11095989093e67a928abaac27d0a4aa4a03ea9d0a4a9beae7986b045890e21526494ad13e1965252a155615a7f1cc9890d589ee13e49c25119ea147cb34f31b)
(k 7 10 0x5310962cbd1118b071539c8c58e8b94fa8c86a2289ab42c5f27b8f9a093d4950d8889ac247cc944893f0d608793e460865588f30903fa95226087f25d13296232d22625cf20859ea36979e51384d055aab)))))
(br 124
(br 85
(k 6 10 0x21c89a9cf703ece29b1950e932944b91b4250e2c51321f3d5392f7bc447b8f74450e25aa08f29144612276123418da5e8722297a5df6ad032c461a1e4f712f88a1e4ac1)
(k 7 11 0x19c96a4a3ee1a78ab44361ec121a4f4ad78c44888f278888a54895ac6c88891237012b5f64c5252256109b22637015acbc7890d0cab53ecf18d91b2c4868673ee4b470654056a4052f2f4c85552d86a5e9722289a36f156a4c21260c344495b1b878868a3a3c951146c49612516228dcbdf646c889830d2362553260a6d6a21b1146c47e228dab5e29f))
(br 85
(k 7 12 0x9f09f43d1d84a5c2c8fb2d4e2328f221a80bee3684a1c41a0210f3ca1221e373d4f9621e22261f3d8ea9c92a365891f49d1b4f9014352524b0f8e8fb2024893e8e86da09f72597bdc27d2f8085aa1c9e94792d052f0873de4a9f44b049791349d2f2b93e4b92f7b91d1ee972989f21c97a5c4be5af784829842d4e360f727a147397a1c4b54597a5df6ad)
(br 79
(k 7 11 0xad13256cbc2e65f070f241d3a15a793de365cc3c276678f82167aa73de36103a399c9ebdc2167a4495a9797bec1e4c14a897bece21073ca54714e8f722a4da7a950fa24f534dc063651c8fcf4939ee9b1ee0f27da5c1e1ab511f49d3b339468da0e20ea35c84dc9c1c4339f56b1f13b9ec6d078692d49d1b47c993ed5af1)
(k 7 13 0x8dc3c39a1a504cefb10d329014950d21ec144a7a4360e4948dcf501a08998ead43ec83a661a264fb56bc4568a592e4b637015a8892149125a8dc04398caad7dcbc7d9e2a0a3a2d4f14a88ec3c78c6c5a9e3079e91b41cfb21a56bc56224a4960f530ce262b142bec4ea1ab5093ac51341e1a2167a1fd5af1a39012e4ad0ce46e02b50811950a404ad4bbee5e93))))))
(br 124
(br 96
(k 7 13 0x3295a871e4fb22e22f0d43921434f2f510f136fb4a8a3a1afb5690d1173ca364ed178693b0f7a84dcb446e4aad25af508745c479472706956d5e964cd274d5ef0d5aa7c7b92d0f710e7bc3ccb0d5a89aa2f0d2d493a75ea01ea84a1e1f3542843c3d0244cf74cc349d62816b273ca3c7a87592a5a872a69e8fe93847ad5ee2868da5f090f2b543cd41945a9a61a49cf70b5348ea8792c455aab)
(br 102
(k 7 9 0x11711742bc486bec78a8c127177883f92e8ba4c32a5e8da1df6ad16a31421df62156b018d821e36fb25af156a9478840bd56a504a0ad449d1729e1af1428f1102b551845e1a8dc3cf111b4be0278ad55a9f)
(k 7 10 0x16a78a3c8da5e7d96a991f678a8c4991e438873c92e25e32a1a8da1df65a892a1de2ad21a29d014ea3a21e80c342961e2056a92c751e1ef3912f0f40429e029d25e15347cddef1d4c88bc4c45d4a793dc428751a49e194697b9013c43de97353ca3c3c471899ee4bc1ee99a5cd4f2972369791e4251b4bc202b53ca3e6a1a44beaa714987952a1d5aab)))
(k 7 10 0x9aab48ba563278c348c823cab569174ecd61ef514f519178395a28c42a2b0722ead869ea8788727c970853794b071394393e21c9d4192ea312e3293aad8c91913f0d1354fbd47aa1b0726a22f358d88522e659ca8c1964286843a2ca294b178eab5e2cd))))))))
(br 83
(br 97
(br 131
(br 105
(br 139
(k 5 8 0xd13cc1262150258c363b3f0a32561a0ee8d2644ba058a34495529ab1f)
(br 104
(k 6 8 0x49494899296b22828d29642f512b86c444b95221c8791a40bd53a0de8d27e8712e4cc858a030d7d1e732c54b1d)
(br 134
(k 7 9 0x10e9121e21d224ad0f49aa413fb59bd222a695a4e1e951423151a1294985d1bd0ed55489d304a12424fdee2450ec540c74438876ac44244de18a272c5a8a467e24e99a566f0a8b5506495233f06f6a90a58c3d5215137a449fa86958439749312935a566fa9c3d2b05)
(k 7 12 0x80a2a23d1f7a8f511f4bb5642f30a99be4a09d354d64794a315275f202629494e6a66f8784e95347c04f311e6a9274ec3e430522201967f39468a140bd490902c58e8914ad0f10f112421eb3f7bc741eb1f1eb0f90bcdaa49d4f4ac256a618a9354e570f1062f85c93a6abec8e922c5378b90dec587cfe0aa9))))
(br 98
(br 130
(br 55
(k 7 9 0x4946a8e30f21e9c8b313a87a566e1663fc9d4ac0667210ce479374ee3a1223891f5387c342f490a54f22e4f13fc5652a8f08f3fd2aa59693b4950f4ecac12a714e95212aa92747fa3aa32c8bd3382d9516a95351887b552b0d0e22a30d6aaa5233f)
(k 7 10 0x4351707da45264e49112a52aeec212254a4ca52ccfc174f24b85da343989652a84974aa3c5e89fc852a2f4a92552623c4c9e4bd1213991e9552c3c4c91a488474919fa4c9925d5222e9f97d7a1212f88baeea2792a297176808909665679a852aff))
(br 127
(k 7 11 0x1330d21afb0bb86cb44dcfb4c90d2652a548fb3c57aa32563eca1425198b88ea04d51426acb45d8818ec644a902255aafb868f15ecf49588d3563206746932bb7d88d294d50bebd788949330d11a5290d4caed0112945c999bc7543210d14688c9e2d152932cd)
(br 142
(k 7 11 0x1396897a6f2563362f1f0810e6994e5a224c6f0de8ba042664266b442067ea99ba840de81868d12959a12225c6f40c35ef1921a2a4a88f3a9a05478185451940c34bd7b8d16694705daf51b3f2cc214812844097a4c9e45e9028d2985e932611ed4c2847913a8da3c0e430f)
(k 7 11 0x21f0d10f8687dc34bbaca1c25a9106f48a861a95142789652561f210f5409aa254814788114a4a9035f21220484a1a918fa5e5a2ee324a52117648c346a9eb1f7d9213345e9025f1028f78c5c4f6066882548147cdc68919819bd42234811028f0bd9e9bde20de45529a3c0e1ef3))))
(br 84
(br 130
(br 159
(k 7 12 0x11a48bec5d93ea109d4191111aff518ff3d87b05d4754287a4c7d9071105b50bfdaa5907b46906b121e122fb43cca21eb9468b33ec48c351113e2b93aed3fd062ed0f13f593b43d93eff50a1443cb617a439224a93c4e92a5b3889f2444193e20c9127caa7b93c929424f90d0a08627cb6a115f4f9215461e48c342545b87acc489294953e95bedaa1fe5ca45466f)
(br 78
(k 6 9 0x1e68091d404f359a566f23a80a2e20d2995bfca191124e6faaa522645d10a949bd663b4949be570f222378851c6529f)
(k 7 12 0x1e64a52149ebe6f22e2ee1aff0ba4c8a16aa7c8ea1e202ff43c95909552441673b37c74bb071948995da7c2355337c3e1a8b9548784fbb4a9876d4c3890ab31432baf8b34ac6a8e242a7353878714f9beaa11da4a42959bc27aa195bfc2c8fa16c4f7d8d5215429f0713b4fa1bd6619a6f3b5430f94c6c43448529a9d7cde48529286b323a09537cde4294d4e1e10b0d3545e9324446f6a87342ca53ef7)))
(br 120
(k 6 9 0x11117610b214f962f511186af44464e94a2a1eca39290d28cb110f4967e28525436373d42bb47a90f57cff027d43294467e879e84e91aa13d642d5)
(br 125
(br 118
(k 7 10 0x10a6ac34a4a1a1445467ea192925a0892cfd0d88a1c4ae3e434869ea711ee8521ad5878aca4f0d464669ef259fcec8aa1a24f4192af410aa11424fcf73d438bb07137a452a10d2a8954967e91518356a70f10a6aa7c9292a7a8836acfdef29)
(k 7 11 0x3d450837cfd0f4ac349f8508489bd2b3f86cf42449f13737c3e1af71293546aa7e1a142469aa9f7ac5c25652335276a9214a45ec6e2aff0831ee9f09f9bd225da561a5147bc95435e90d4549fd144ece64e93f3290f8cc959a21a8721a9593aa8a1e16b8ca1e7f3d21e20e7ecd1259fbddab11))
(br 135
(k 7 11 0x19a21d21334aa7bc34428cd92a2a18750a330d6a88d0d543cf4439322149946c84469024fcdef711ab17ac742c5217abcc2759a2753f27ef76ac446a8d14689d508f34a8f514295236852362ab567a46d622745853a7b27ed5668888a123652950858ebd479c9492a5286b55eeed)
(k 7 11 0x3d47fa34378a2a75ff1d15f0cd3dc9586ca4f33790d7fb5425485354f3379feed1294451d8681952537c7494bfc2749fa292e4fd07116695327c4e99a50cfd1527e8d9629e879a0dee85176142d179a55da20cbb27d211064fb35ab19)))))
(br 70
(br 104
(k 7 12 0x1093c478c5d1121e2c54b1d147a294a242f1465fe26e7fc663a23c8ec3c23e4fa74ff13e8fa2c6622cd2224748cc468a444ff42c348e895a5e5a788cd2c466962a50cd94a14958789cbdccd1ee1ed9aa51e69521a4e6ca858cbb49c90d47d174b88691f179b871788f38792125a87bb496a1f1d047a5ccd9689f78c5ebef5)
(br 94
(k 7 10 0xa3354711aa3fe22891157f895335ab3120a27495a14bb9f87120a9d22e82a22bb4fa1e1628528cbb7fc3422ef143d0a10f9e9e44350ab18a888bddaa3cd2b1ff4316227e233b08586c3e0ab912a1febb8a84853b552ee0b01)
(br 74
(k 7 9 0x4fc44ff45c66a0a1ff058086f23de6a3081c450587a0211e4b11e530f6b1242d579a5c1f7297a8ff86879a85da3d519252ed444ff6681edfe47a860a22f3154487a0b212628891f2228690ea284bedaabb)
(br 79
(k 7 12 0x4ebd4215424ec347a893c34856a8f55c8bb21e7952878bd443c353b3d0a142bdc7a878a32a123287aedaa10b0d354819e2f54ec84809ea4445f43d7235471214bb508a1545198b84651e7fa846aa1e2e4a527eff50aec9d908d505b38ae43fd4285093d6d437daec488e2888de429e29d86c143c6628c86a99c90a2e5b5091d4444793a90c160248424298d7de3173b490c15eacd)
(k 7 12 0x143152324667ad510a0a325c7c8f4b9f678bd458a221ef3b10f4ec7511042a764251bfca24547dbd65228c7890a4bac62e245053fc949ee82ae40ed9f9ff05a1a32354379ff0548976a13bc3428476ae67a909373c59a202a527a43e4266bd48ea1a4f458c35db27369194550d27aed23a8b90f79bd50303)))))
(br 56
(br 140
(k 7 12 0x44440c749489788a548e84384bc35621bd3ab33444ba5622cd04fa84b1428a127492b34439ee6696285598910b392a7421d9a58a15a21bc2465279a8497043a44bb5092f0d3452aed1662753e23cff1bc59c0459bcc2d9429f4ac145088bc850241420a6f42a8490a0ac120a9d11d3788e9bd3acd59890a0aa120ac120a3cd17416429d4f8a122294c3c50bccbb0b379a5d2ad5)
(br 161
(k 7 11 0x7dc451d2229510f8e87da5622cd23a8882161a4a89fa2c45f628b113fde2bd1a25e85ebc43fc9f5ebee8a17afb4290f06528652252a186bed2aed166435420a160c74ed4461e12a5ec4427e524fe2225496b35ff0d7d90f3ccbd78b54335fe5993e1ec4296c4293a831e57a091478ed4f84fa570d7f842d661ea108a4c8f6792227fa5d2b05)
(br 130
(k 7 9 0xd53349f8c1334aea743050a4ec34deb321a10aa1305aa5750d4ea7c5caaa1bd667d8a321e4193f378834fa149d86af49589d9083e93b2150890cac90a7df612e8f1429f17a3c92e21e8090d3a6f598a10a14393b37a442d8c1274de9f2760df51a9c3e1a95)
(k 7 10 0x11121f1d16288a548e89543cf188b3425622555f633466d15e2bd1a25e8f121a4357afba28fb3c50a19b0327c879e2d12f64a2843cc3c86a52fb4abb412b2d868489299693b87c354202f6b295335fe43c428de9f94c35f63344ec85e2d5))))
(br 140
(k 7 12 0xcd19b0d14a8b88ea74d586a0412142a85aa475173dc2cc1479a2e82c854a242833c53a294829aaa166a7c82837c159a474908cd9f89fce62f05528b5a84c1274275e72109f509824ec142528e9bd4252b35aa2149d245dab30ed4e8f75289d28442a959ad122e79962948fb436223edda2ec7910127cf32ea844e89d1833f598a124e9da7e91869be0a95)
(br 130
(k 7 10 0x3ec944ec044eae4304da22a84404de13b0150a541826dac86d528a11bd2a3052513e304dea10deb911e4f8de959facc5299a0b937a76ca354853349d4f8a1202405429d4ac842544aa76022744fe7687a1572bd0854f83fd82fb328bd17a591661830f3fd7a3053e854185d24cff12a4292620cfb7fa7d42304608b29d0c260a549113a4a85355942acc9f6aa844293a48ae4df0d)
(k 7 10 0x3462a86bfc1bd2d6693752c745987fa3b3786b54868bd485e6344608cd355430d8e868c845e99a798884dcf2d176c3c244a18684c9aa3057b0d7f8bd40c60c35dafb0855e85997b3d09d50c85aa2c5da44468bfd9af1))))))))
(br 127
(br 98
(br 106
(k 7 12 0x11717b09142f91f217a2ee2f3d8a8bd848bb4ae0afb0915192a17648a8c95048cfe565da364620446c844b9314851af70bb46a561e07748a8c957d8f71ee972a4b58a39f9dc9550848a3b510ee4fe572182c345091722f214082ec844fd0aa34149d549053cd2b19)
(br 121
(k 6 11 0x3c496c7c548a99334d5373ba57055e9a3011220f34d0859ea0b374690308d2145d81cf4f7408558295027f46cd42ec152a415522747ba351d07ba350a2ecf5a319)
(br 101
(k 7 15 0xf921a4767e3c6564ae36122fb102a109186a36c3290a1244508f2484792551b0fb0c5c204f97d8f97888ea568521e9512aa52021f68511d42cf4ce815090d087c84f786845d0387a3b3d484f78ca049509e9ee66a46324749186a027746d344a9420e646a561e21a48602777da64958ee0ff0f4a895a54932655305)
(k 6 10 0x2ac215222161f1902aa993bbe59a45d224f61efb232414bd1a3433eea62f44b646829217da64ef0119a828f1175051f24ca0acd41905878a93e446af47ca14909014a921668cd82a65f72b))))
(br 104
(br 102
(k 7 10 0x1c48d4288d9abc51f404558a68aaed03f116be8d42c6413e998f81328d9acae1e26a8d0aba1a949509d0c234cf54a2ad2a8f10d4b91f4693d4a506858cc448aa6a444a6c044ad17af94d4a5178ec651a4342e91d9c90aa6c654214224428a1632ed29a4d48510b1994a349aa65e2cb)
(br 118
(k 7 11 0xf114a4ac6487895d7c8343c9ea9aa18ca1455b04428f72565229a42c654278b2c10a52c85e2207378f89d13a6504bbde9a1ee8125c7ba4672a50a190965588a1877b3a0c53285ee21ea52367ba867a8504bcaebe3dc55a48f71fc54e6ea1c3c97baa5632f3)
(k 6 11 0x46b2c4e9674194287bcc7888d3c603210f34bac447cfe32e3315050cd643dee8d658f788c3460a4608d1e622306028ea2b434361e04c9e63a90bcde2bd)))
(br 128
(br 94
(k 6 9 0xa1a570512a82c6c12a657d9e2194952a52e20a4a9115dcad1aa30f7254294ee95a5e5a454a3788a8c6c3b8998ecdc11a41a76cf2b2568aa3a2a27f52d0e0af3089558aaa8689256a19fe0ac1)
(br 102
(k 5 7 0x9f3e47c88daa60aa320a2a4952adf21530595c443e446aa69a0fe9f2461de4e95aa60acb)
(k 7 12 0x5349ab2d11060a229986a5432e427c88c9e2f33e63aa505d23ccb26ac11827f12b485e665a343ce6a4f52ba188f8c84ae6acb7891b257110f2399068788986d0e4e9d4f8f332c909765521a3cccb90bdd1b1e61a48d6592b4ca7552444f3183430a6a9582143530fa509dde64e4a9232fb8dc8493a2253d43265830d25a175114e90f1464ca8636575595146f1e45152d93a32a160cad2b05)))
(br 125
(br 140
(k 7 10 0x354c133432c659469d8684ae9aa30bb51c5daa8114a10b2132dda6a850a144ec4450b2c4eb04469824e886a1542d582a7c28dda66842c6ccb2569f9071182895a8ccd0bb5199b172725da57056aaa44fccb768c14461a1834d0a515d9b1118215e22d58b842bb4cd44556305390cb356929f2ec3051b1eece4e54d50cae0a95)
(br 84
(k 7 11 0x11543494bb44f4336468ba43499fc146693d828a320a4acae1b1121a445151330d66a0acb0bd45e7a27b178893d8a93909993a568bd444c89151837a44834ad9b3f8689ece44e61b271119fcae0ad519a3362a7692b829154a444af44fe7295c167b1b)
(br 70
(k 6 8 0xd51da6a8a182a7c356620cd889966d9ea5451889888889e33d12a51cc5aabd077658a5cd42cf053f92b2b888888bb246a30517aa321e5d88612f2b84a55ab0d)
(br 63
(k 6 9 0x354305da6a86aa229d8299a891aa4fae4415821aca322265c153a1114c9dd9a2042868982a7c4c9ddab0d0959961a3051b19a86c4432b562e4c88da7cb3cae0a95)
(br 56
(k 7 12 0xa322232d119e8c14449995a549a8c1909f232c42b061a46d2aed0889de1a236f927b114ab342574386842cf5313e4f18d94505892a853363619e8651cd622bd11b5e8959c83363619e86bd2565610b1b32c6093d8d84ac44c128657431426586d60c9d3f0513a5e90944450e570d2225ecf52a27af9444286bd9e8ee1514cd0e570d6692724e9f4ae0ad5)
(k 6 8 0xd53b427b354853e8bc545097a0b1286733d4ac14508a1658bd2543ba569cc158224432b044f8ee60a85ab0d))))))
(br 101
(br 140
(k 7 10 0x48b350d14223aa17694a24251a85aa810a514a6aa867a354a59083ca7424e5b42a860a20a890829758b99d0a3b4a4c14f2a166a7c21aa1d463a508a1143054e844a842730550a359a3c4af9e28d2364ea845199b3f6aaa4528cd9582da84cd4f90d878589aa46c362e3b5e63cc3cd44525e64fa860a95)
(k 7 13 0x4691593952a1060c3d2a21f374ad521ab515549f0b1369332b4744c93a588a94ac3c4f9518e9618789d95c151a43c4a90f4093f3d21e82cac5886099b0f4c86d27e0a2049f6a848a548127e7a3b4afb549913e36c16572712229867254489b49f9e88299c3392aa395a3423b3712b0f22ed54167a334953550595aa5430d))
(k 6 13 0xa12f482b0412b418be8d0834ad0abd82c442221dc912a4bba8a428d152a13584bcb429a870f7b854a85460ad99e3225a7fa1a7c9fa4e1ee96a0e8677111a19467baa60ad5))))))
(br 135
(br 101
(br 130
(br 122
(k 6 9 0x9f08dcf51e25e1a9513a4a858acc1e53a9f162959a9fc296a225d2a294cd242868f19aa753e8d2064e86f4687926566c50fa6a91a355ee2346f8d923133350999aa353aa9)
(k 7 9 0xb30c150a7c1b5824ea542753e2652a7f13a29499598a14ab144a4d57ba364444c8f64fbc4a14eaa46291b2569d5491b2741753a52d7d6646c66bc419a7f3c91a9d4fc04236762932352c59cec4a967433289ad2c8b86f5993f3b09527ecf231524a9664fd0e7a304a1b032309d234d266cd42148d508b327d3a548710dea14ad66570d))
(br 121
(k 6 8 0x22a9291d8ca941e5f22843cbc64a23413b3d9aa0632c51f24864a45c4a94246c8632d51522cd3a2752a23262cdc4f66a9d3c84666f0326ea5c5d1af5)
(br 139
(k 7 12 0x32c3419b352561a435aa25c797a9c425d352c52a274b17a89aac511668b328494bed4a1024aa5ca16ac646aa2a92a1a495357a8cd35632434f521a7a94b6abdd2e13f3d902d550aa446502205420fa992947aa324a9ee814b8950675992aa527af91ea813cb14113157da3246468bde1a25cd119aa9254344be344951b51e3d1612328540d025849aa14cd40da26701c53b61908f24a8d566a7dea8d)
(br 76
(k 6 11 0x21a7aaa4950f192a1a098a367ea92cdea13566bc446bd5a31d0953459b1103ccd59a1a2cd354953f8cd3d5521423cc848ea1af70f2cd62be4235ea11af5255aa3e4449a2f13d59a9f)
(br 148
(k 6 9 0x2a49d232a521a68a32344549a24ac66222a5f2cd2061523c92b3d335f2c5142669194f886c84cd2bef7548714b4488e2654648d1ee7ca852ad5)
(k 7 13 0x3d48688d7ac742cc953459a2cdab11037a559a3543cb34fe236cd19a6abdd5225ca162be41fca990a1a4246691a6a87ba058a33440b14d58c9a30d1aa66bc4628f75496240c58aa4d127d1af58e878b348cb562210a3d552cd0cd3dd52d509323a8150b15f251))))))
(br 121
(br 122
(br 155
(k 7 11 0x69be4a911e8c8736987f3144f63a25642d37c95134d52284c511a6998a3b68d4c2343f90ec5688a5a7a2651b354a83c92a35aa28d4644f50ac54089d2428d54c5c1b54a4f4814e81da5d909b51a275524144e9e43ca044e982951054eaa490a366a27b354158a2548fa063303)
(k 7 10 0x273531db4b0f2c52a43e60a4e469d064a1da58b4469be46291a4a8529fc8d58c5e5a22e8d27af915246ac4255f2d5988928813445293ab3a59e4274f28ca5a4653146a55059ad3c2a642314a97c879234d346da213a8daa44eb1490a6a26b3d1aa61a39fd66474f908db39579ecd446c853e4e446a729ed354113dabcd44f53a5cd1e071f))
(br 104
(br 118
(br 146
(k 6 10 0x1530953893a9f40cb30a18188759cdc9a9a71f17278887598b94f9211e45086b698f295a9d0c4a89d2a68509f4ec9caa1593ca54b0ab2a8a74e227552244a92744fa15a767)
(k 7 10 0x23b67214a1a4e69a949492788a54468f611a9f4acd45c9392a93a274ca3dc468ca4b8f748ce4a992e4ec454a0e65d2a73907950ea7114a92927278a6f650f711e95a991b350b39487914239bdc9bb4ea6284b320e3678cf50b19))
(k 6 8 0x13758c644e9631f07ba345c9e66a475f24d455d0c55aa654e8613f43849fe4abd04ecc4a59ea3a12abd12aa513a52bc64a20410e7bcd50a8d1224ea9632c5))
(k 6 9 0x3cc0c9a9357b8f712a50902529e41e56681a767af922e0791749d9ea04958182766ad513a8113a48a956719)))
(br 106
(br 122
(br 84
(k 7 11 0x8bcc53520a4ddef1d11a37a5466c64234a24fd0eed1053793b4387ba062e144669ee34c8d90a649b93737c148fa1ed6532a69597620b2b12a43c7c7ca2efb9f9ec3c490a362e3dc9511acd4c84191b370b61a4711b50646bed0e07b21e72a127a7bcc482bc4234a1aca7a41487aac850a4843350621d42f98f87dbdc44b349fa3a4fd537ca1c54e729fa6e95c14df1b)
(br 89
(k 6 10 0x20a789a481272c1294b919a2ac3490317478958dcd44d6be0cf5f19a839da3a26a8f12aa58bc6422e8f10e789571b90a0ac5)
(br 79
(k 7 10 0x1f2fb20a4f44acc62e2161a23d6b10a8fa571b908bba8a341e2fb8d82e63e255f6ab3c4e22044c984425767146cd48b9179099b192364ad350cf39609310a28f4e891a570510527298a7aa18d90547a550ad3)
(k 7 12 0x21c66899908a5a89fcc512d4ae0ad314235850c75ee3dd322850e18a4cc84a99f63ee36877c84d47d9fcc1a0935a8cf426a8ca3cc54b9421ec8f46d1b2108d9a9357dbde2e8115622e3d11ebb7d843be5351f717414fe14a40c5e3222e6120458642992562128f8ba5c23c90cb5093092304b47c5ce2bb4689915621df2828f5a695))))
(br 125
(br 140
(k 6 9 0x10d0a12949d4095317076c35424e894c34ed2748ba868d888cfcf73d54a1c21cab8888693f3dd2c609db5f9489494a7b04ed2e228f8ba549aa2e3b5424d5175289daa655e2f114a93b2835f45d52cd)
(br 158
(k 7 11 0x1ec509665e952f11352a64a2cca923650a56521432986bb49a9664d48d4a8873c552224254cd9aa86712a57b110c52a67e969a624ecd3384a9fc9faa4f60c1afc9c7f0874ab4d1e4ad272629396434e7698a4e854d686f92a2b0a8e194246a28d9a862cb4d38a83dd1ca57c9351025e92a8d236a90fe60b4e2317)
(k 7 9 0x55494a6a5e89ac4466bc62f250952f66a222cd8b8cd7ccc47c8a1599172a5ee3e59b6125284935565f2768a9236221da88a6a71234a966cac3e66245c54bb64a285173b61a3e42a623251da304f68dc352a4d492af49abb50d24a4d61b177b898c3492bb498be59a89)))
(k 7 14 0x11b2b46494a2ef710a4f89494ca12572154c144c9128c90e4a8a12a45098254cf45488338b35f2304609fc378671828f93a8671242a886f8daa60ab30bd4852b8488d95529a57213dc7b85094d3b3d7c882d0c3de3e3e505a194c26b177b85cc8c9302a54253b5a466f12637a460b4f09148e0a1435492a50cc5f33d046c252a1229382cae1a0818bbc632c5)))
(br 96
(br 122
(k 7 11 0x52a3c8e9f282ce44aaec40841aad054f886c152a215034e905274ed5353920a9c94d8ba3c9c8654150b1b3fcd44a935408815289ba3e818ec644f5f2256958289f09935a047d20a959c89f1a2ed12b051058d886c153d95be50ad3)
(br 104
(k 5 8 0x9d4847ba3a7cc3412af93882ae86404f79ac445292af93faf43c885388f73f87ba15a6ed)
(k 7 10 0x2c49abdc509128cc74274ca194714292af90650ca38a168627a659abb4194892361a51e719a84e99c8f93842bb6870503793e9d82ae40b18ca544293d4abe61a242854942764a52832c350a7f24286a4b271f22528586b4ddafb07f10ed34a87f157350fef95e85c91e9f25a34e361b51e0de9186a540de952cc9f93a74274e22ac9d3faf60b01)))
(br 136
(br 104
(k 7 11 0x4b4fe698998ea9411b2b3dc4acf7019a82647b19e6a8d12a9aa4a7124a8aa3a20d0a46d327fa1af4a189f49cd38f9292f6564a632ed092a744e90196a3e4e1332b11b8fbde6a23a1ef35495329d26b1b08d80aae8623ea1a551b4a435a863dd0a47d4e32cd)
(br 128
(k 6 8 0x9e92a7f2068d13a13a8f4f9662cca92369512a54a7657051034a89d549033e440e329547b349aaa6334fb8189d3344ea565620a9d46d32bd)
(k 7 11 0x7697a66c944b87b264669435e9c4f246a549da2e768b15eae46697a23c54bb4cd152bd3e85e9c43d91e2f4e2414acf45e8cd2a47b885a1952bd928bd5c8cd26a548bda1c948da86152593d88745d1f3d4a9943391e27e86698a9214d3768852365ccd48d2a57a8912a429529586746c8b8ca52a3ca91639fa76a189ca3ea68da559b19)))
(br 141
(br 66
(br 122
(k 7 10 0x2a454d34588ca3c9212c4cd7884093efb27b2b46cd45498a45c8baa66f1d0fb4a89521ab13f8952c5215484d556cd628a6a1a9569be49ca7a142813445890ea93d850a1c8c9a6ab4abb42c52a5991a69841d2446c849aa6e9ebc476a855305)
(k 7 12 0x7b88138be50512a584ca3c51238bb43c57a2a665588cd2c4f1414e3350f17693d82aa43dea71904f51abd0baa982ae45ea3a3347b8f166c35f2c513153469d642c4ca469e33586866b14669122b295336570d7c82852b2926a698bd21d532527a4f45ed64ca44c34ab84a93eab4a6a627c9aa04a910e94a56bf1976bec2c446cd61a334389a662a6b0d7c886cec95a3f292f5dad1))
(br 76
(k 7 10 0x2a412a66cd61a4344a952cd7cbec868d382c047c8b382a3e4343de1a20c7966be459c16c219af941656c509ab363a2f4a5254c50959a87962b35f2d11f28e8d31ee90a0b350874166af14e8415a6419cc82ce49abc4fe2549aa34c5668f919ab129b1f0ca1ee828fe9d3350620c7f46cd552f5)
(k 7 11 0x2c4c526a58bd4294f1688c54dcb17ac741fcd34a94a1627f12a4eb4dea2949d2558af909ad7df62cc9527c877a95f6889524672484f9434d178bb44a93a275720d248a558a14ac52bea9a569527c62ace02254598b14a9fc69a6a78a75eb051da1dafb3d455a2ed19a84abd4d18c89522ed1469353d51d41452be58acd)))
(br 76
(k 7 10 0xcd2565634d3544bec3459af1135688cd7889aa25f70d0f1668ab40d3a12a409e2fb3f8275e33554bd414366bc5a23dca934deb1d09d389521234f4ad8a434a92f495a1b231524f97a25a7934d2b538088f2cc7893aa934deb05)
(k 7 11 0xc529433493a1e063d52a3d53e255291a693a1da2485292423459a4aaaea6ed17209538cd44ab4dea34cab2cca18692964e2766a69a560226a52acc404d295628348a7d4e027aa56d70502566af531502254934d409f388d29d9abd4c5828f10cd78b446892a3c50234432a04f19abd4594957ac6478b154b17))))))))
(br 143
(br 105
(k 7 10 0x4adaa18b1d68c24768952e5aa34476b048ea8c4758ad57bc348884fc45176a891146465aaa91426a91994a7ddafb02770d6aaa5da08d205470d8e842c6c2addac121211e9586b553ef5223010a29254e93d495454296727d4aed8889a82366a956889ca3642f526a5488d13a46cd51d68b1602f3)
(br 140
(br 106
(k 6 9 0x121335062557612350b353ef514627ced90852a46bb4ac24274ed5352a285116684453566acc2750e66aa50615f46aa411aa323d2a66c5d76444ed27e9aa2f3d13a659358da553efb)
(br 136
(k 6 9 0x34441a3a4ac341fc41a1441aa5f614a4a52afb9588e92e55a36f36891d20e1aed10668996514a51224ecd4a2aa45da56957d8a2b4602cd)
(k 7 13 0xa57ab0486b2c102f520268a958212ea540462840bdd1b0d65c748690915641a770d12ba089d214a91524ab366afb8d895344476127dacc274a17da7d96ed03cc8490cd62a1470108d9abdd8a11b3511b2111d4086f0a3276828ea05354694a081a6a3a5d29563037a9daf3)))
(br 125
(br 136
(k 6 9 0xd522a6acac6689120daa650ca095a367a951532566854a2f251063e45d907173f89520d1b3d6ad449e8195533d2747b8839e9721b52a8d6a92b1949fa365ca8a891014acf65191d7a2559b35)
(k 7 10 0x3152518acb13e5d982f513e5452d5d92b19a96c5e2a09595a345eb1612d51019299a7a9aa12a65b348dbd4328cd44a7a7ab54fe3345ec94cb274669eb1b0f54f67e8ab55521764a672a319a1de027a93595c6c42576d532d8af90a327e4a19a4ecd52913a9f65925608958b99a9fc4fa344d52b8daa62aed))
(br 85
(br 98
(k 5 8 0x9e89968c74283017b87947be466a031b11d12abb848f712abb7cb540f24ed05f225602405eef3)
(k 7 11 0x4192246cd59e89abe4d5969c44788919582225aa7f10a769aab904ed544d5124aaed7a6686511232af4cd1032cd1240ccaa53f85ebcd1b0119a76927404f94c838be5012033513327888873b41fd1224e874eaf4a560826a958093588af49389d30606ed79b446a9e6688d58689f3ce2e20652bcc52b540b597683037990d6aa36a20c16a89f8dc3411a3fdcc2353a60d05e7031822428d79c066af5))
(br 80
(k 7 11 0x4ac4ddf276832b2cd591c347c99b0111d3e4ed8691d80c9c09d1b5e70357dea3ce0246c8e9dacb3561a8d21a7a88d7990143479bd63a4349bbd5f246cf3768f50953b67a7aa470d6aaa49290d425961a32532e3a1eb03798475ef0d6a8cb0ee7ac047aa2e81bcc7aa0c4750d275461470d4f5966ac8df2c5)
(k 7 11 0x1eaf922f0d4045ea1a76a2f251a23e4335f30d48a02cb08bb1612245290669c45ca057623d231786b54274a57aa2a242a5135909eebd80bcc6a89917aa38086aa72a37a83e50d95a0695658d52062761a80cd4808d52750986d0ce20d180bdd523dc5e9374a50d4ca8c808809e5f2cb02ed7a9924495849eed5628f54046890d80c448690d80b2c84a1a2550d7ab551b23))))))
(br 123
(br 79
(br 125
(k 7 13 0x4651708cc461a0e2469533d2bf192860a434505354e6bf197693529482aa49ca85eb1b11b4461a82854a6b1b7aa6423311869ea48c4ec9c91d0c9389d2f4e23fc6e0a2424161b270fe93c6ddac1155a1a1217b4388882a261a435113d62e434829394c53586a2445e228292786cf48b9529abd636d5)
(k 7 11 0xd5089ad844a7b5b8d86097283a1c14d318319079a75a623479bb632045d071142c64a181ce869d60b4e1ad1082bce4e24f058d8d31a7113cc2f58224e9d334f2235271063fb054b05a1c0469855e6b0520a918a58bc648eb4d8241482c5daa0ff052322735f1833582d6e36f5))
(br 159
(k 7 11 0x10512776c344ee1b1115286b544150901fd06d554c45f60fb65bb505166548cb66c46321f72945d1920a769276aa235586a4445cab2e4d50a991bd60a4c46acf62219b110852a573058c86a9eb291562ac6abed22418fb2d6ab3f8c504aa44f962a8cdf27156699960cacb28c316a6316c6677dc5e1b39059952cb8c8d31bd251a69bb548ca6eb301bd0254a3632cb8689d35469c35eb1d)
(br 167
(k 7 12 0xd344479c149cbd420cf36889c9e6b382a2f1920a3b5824ee220eeb96a888c641bd0a46c14d322f290ed45e3269b446088d888776a9a294a2e839c95f0b35595582c6c9ca371718218b6b6a829b15460ef051f2d18d9bd230d046c65a25e869b04315571b7c919484a99e6af8f337c9c13af92f6b24994a1dc5ea1a5ad535337c6e0a434bd1555ea1aab4640df535e92713346cee6f86c162301)
(k 7 10 0x21a91475011f64050d69b0449d3746e1ad521a62894c351d203055491b23b378cb2c4766e34632f321a3d63679886c1454a1a8dc659632c3b6327ac6c86b55f64f101659e635646404d13d486c64869dafb8d82022ec159641482c65e7271f2809ea3b6327d843bb43c974a582c6d663cd0d3d44f50d9cbee2e7f))))
(br 125
(br 79
(k 7 11 0x10513f82c447a8a510d8ca160ac109fc460ad51aa12652c144e94b25142d5938f5223052944293ad58c8894644eb551a8f2424552b4a8774d5610d3a9949b78850f29329535afcae0a0d382b042cb542730593895415a6851516a895868a92de216f73982cfe7a13142a346a8874150aa91214288d549e29fcd5eb1b20a8c9ea464a510a8c952d5508d520b3d4349f905afc642767e33bd51acb)
(br 71
(k 7 15 0x44c45151aa2266b0d19b190fe0a593a366aa2260c1452ac4244d24456252b35663d4d540925304d54448aa1a4d60a546228ca452b2b27a05d32a460a1b49e92a7f5282967a7f6a8194ba5894ab32559a1aa86a0495468b1354a51aa811824150d48a5633390d588a6a038bd5196acd49e88d8cc452a21a92a329eb5502bb)
(br 63
(k 7 11 0x4442960ac120a29459cfd9ad504099e727b0d540834903254449fce4b22646aa2254a34194b96aa0576a316210d4f58a6a9495853d82cfc829624aa7aa59c82960a852c441622591ea2148d4d4a582d7e561630d12a29452ce60b2520a86be5231b)
(k 7 11 0x9e8a97ac6ca332c4950d4659a62887584869dc7ccf5aa9124a608f5464cd0711750e41cf4676a8439026523546bb20a989053364a868c5356c20cd928cd98b550d10592a1ac53b8a92346092b05222cd0ab829f2c51022a440b14ee234ce2a506d59e905146c53344a902d58cce4469526288299ad58c9a65f))))
(br 122
(br 79
(k 6 10 0x8d4d419b355586aaeccd46cb419daa8d854c3597233c4608cd14285354cb4691b354cb5488f2b695c6c95b0446b2e6b0520a21a4a93a52c15822af05335aa098a76065499a8d6589ac85e719)
(br 121
(k 6 9 0xa7b149a98a2c69e7f18a46840a6a8d06768902c5479212c53110352cf2c53fcdc25d1e1035f3e43e6be973fcb418a7f23a46a9e84a3d02254909fd4b19)
(k 7 10 0x105464c52343c6367f0975988d3c5a22c4a1464f140a3c304d50f1909623e60b1b3f8b112559c151e8324a2a442bc636415aa4951b9b9961059fc9428cb1788852960b1b3f84698a9ab445290562a32b3156214d5495e22c6328147c743c4993f84acd51e4d5196083f9dc0c27f23d1a9510d9faa5aabb)))
(br 134
(br 130
(k 7 10 0x11146c671aa608b988a3a7f1aa888774ae36235969f0f6518a8aacd38da6e56431442d66375b8ecfc4de7e4faec2564e32d1a122956284aa85193148d20d26234bb1e32b29e0ce9723657399a846a7c9c89795ace228f)
(k 7 10 0x254c50958c98acb162132c550a46345a71b0ab234d34652a234d351b546284f51e51b1542254d51567f9685d90650b164628c518a362b45a6f905db151e5882064a0859c9fd7ad11f2177395eb15464d4c50aa8ec9448d0a156d19a98b1b0b147c459af1))
(k 7 11 0xa162be423ac5478a94fc143561208d25d2a8f0cd0e29d3c923294d550a7e0a09d9abcc799ab0926a4a88f17247ce546659ab0562c6469a323151119a23acd52bc48ec6606234d31a679b14799822958b1984879956335e27f14ad32363c5e60f33c833a3d433748c5187f79b4cf192b15f2d1)))))))))
(br 105
(br 121
(br 104
(br 98
(k 6 9 0x254871fdf31707aa351d3e67b0f14b8ea1e7c80df4b8ec1ca0a3b1f80a642969e9fc9ebe62e24b5911f1d8388e9f33d8788d11792be5eea5)
(k 7 11 0x11f21e4860e8fb044f8f14453221f5327d4a21e8fa7c83a1e8fa9443e421cd62cb8eab414b1d83881274ab13a9925a8ea4249d1d27e7aa58791f29572f522e0ca27d0a27d4ac10e6b18f8852949ea42f587bb488839a7e2e3dcb1838b1052c45631987a3e43d1f15a1ef4347cba9f04ebdd3ef90f74453e1114793af77ca964a0a54667a41d630f1631f8e90709ccb5f24dd3d8ec3deab5))
(br 98
(k 7 11 0x41484850c54f1839158fa9492a1282b541ef1d8092b41d0f82841526414df0743daaa90a5a0408d3fce502a53560e0fed5788474d58ca949584c5c11e55c76028b88f24e7935440916a523a9187793c161ef9)
(br 101
(k 7 10 0x11d5088ecf450c65023d5f2a5102549f2d507aa5532254f95287aa049d4fb042430f6a88b90f90b551a049b56430f0f13fa55321ccd552887b553ead045c3e428b86ac3c7690f6ac5e321e31107f6a91176c8488c5e3eb1)
(k 7 10 0x12d2729692d82d3c96a3ab3cddf2f50389024ecac888952766b1f4fc043e42760a13b1d8fa7e0223ed50d58f8295173987c84203218fa7c9c835c1493cf69e1b4a127293d9d3d273219bbe5eac10a5838b122a7aa963e22aa52ba51e2ad50ad235aaf58782c62aa5162d58b811b2187bd552b9))))
(br 106
(br 139
(br 79
(k 6 10 0x2c488c148695a3dd05a28989c49ea84ad76a3207376bdc952944950d7bdac828959ec6d82fb10d4650a0a938c651607d58a2d5a232b141482a7566cb)
(br 85
(k 6 10 0x951431d43c2447bc3c22e26ad86ae4234952861a8f87f8987722e3a27a8d284424c242a551987889a2d5ac5)
(br 67
(k 6 11 0x9eb1465c3462bec3152307051c4c4590286c1c14e1a83a458a7f11d839254f5053b4f94e5f643486a459641c9da0c102fb41e0a1f6839bc29a061a9162cfc3b452c651b23227b0d8db15f70f)
(br 98
(k 6 11 0x1091133ebe43e92b7da0e89c143dd05488fb4ad137c90f4aa347da0e2563209586a330f16483268839f8a4a822ce730520af107d9cbe626811663c52a44c40cf5f2a5)
(k 7 10 0x52a5452cacb5a0c2c61a27af94152a9112b0f119829624a8894952b4760e2544aac61ab321e4950f4c895528415668907186a356a2544b61a9158b2c848b38288316282a4495ace0e4b4a9162b345440c15f616b9ebdc89a9e95a1f05122a8a8c38a3448ac61ab9)))))
(br 79
(k 7 11 0x105a9919226770f0a126b3d21a4ee32b18790515a9ac441c4811f6569dc35ee10d58c3c8283bca4959133b86bdd82fb21a9087cd6c4b67691a541b64f2113986aae4e459a1a858d9534ed1f058792112b76c242863a286770d12b47895d4c40cee1b057bbd44a856a32fb21a9dc25622544ec148c919435f682ac61ecb)
(br 85
(k 7 12 0x1167cc4c22d1e3784aa3e4e22e270d0958691d59c7c5c9093d484a558a4f4509214151362bd5f24e421cee45a149195f45ae4468853b8454e230a343898285246a145850a152ac58687ca0ac5162509124a8879d8a122495afc3449df28e91b9a86723c9aa731ba9905484879d921a3bd5670f)
(br 73
(k 7 11 0x20af53ec7d99616a5c9828f95c3418aa9909210b9888b93160aa99fc1c4ec869f2877d90d3e48692a4844de36877c847be41b52a42c360af560841d521dd0786ca4838adcee1b055c87aa1a7ccf441d1641d532115208bada573b86a0f056289941482a542b61a9f862be4414aea910539a56563dc950ad86a32b121b0545cec829053d6427cd1d970f)
(k 7 10 0x18b1315223a4fd234d0b148ca61b1f0954c882c3572264a7c158a24462be482aa4257093d5324ae0a9565c3c7d93f8689ed65353b486a7a4f632fb11659bd47aa324d5f63ee7e43519040a6b438694d163d4fb59b161e87)))))
(br 118
(br 101
(k 7 11 0x10d27c4251113f95c3526f7092be48cc363a3444363a4355b3f498a51253453252b048fa628ca1ab50d14692a464d112b1a339afc34ce0fb9ea329512b0d48ac4de24a0f2ad15b2510a36a7f3d7dc6c8f85096260cf5f63ec42ace328115a82a74509056089507d3ccacd110b195887956c353f17)
(br 96
(br 104
(k 6 8 0x10e4f93955c3c21d1352891a1d0a49443a2685226a58bbe447d175291712345d0b0f439114352644494c348f8a195c5d3ef7)
(br 122
(k 6 10 0x13b87a1c40847a36f927242c361e931664363e0779391d9cc349cacc42859ced2343a4289be61eab055c8446eb68713986893a575347c161e43527087c16564364f5310595c8dee9f)
(k 7 9 0x11723e2863a47d2227a8724448ce61eab20a87a3e25643a8443ad495c162e9f16252886c3c2067e9595a2145a90b1b87c5d2643d050819e95a2848910b0d0f2ad3384e60b0d0a582c942056a5286d2a70d2050b3d8dc5d3efb)))
(k 7 13 0x87aac4f84fbdd3251c5c10e82a7c15986c3e2e0e2589295089ec5e62854fbec27a1265590e819ca161e2735304a8e33987a153ef58d91727c8ba3e13d8d967174fc362245c2548b38aac223177da7d5ab5)))
(br 124
(br 139
(k 7 11 0x60aac255829f04ac6d3e5184fc142753f250954fc3582fb14a6092506f8da8a4fc3443a8c2964a86b056ad10d19283ecde206733d0df2560892a640d30f8691d89b0556c5096a3ad15a8256568e9226f16a1bd2b0f8683ecb39e9a24ad8a3164a6f11518b3d7dc3d4a4949ea4b050774ac353ecb)
(br 135
(br 85
(k 6 9 0x29412a8118672262f542ad49c91d2753244d0ac54441a31d4f58a2d4c5808851a2b50819c9091a50ac586879204a7a429e9bc2054a226815ace48e939829239ea15eac1)
(k 7 9 0x1ea58b0443562cb0f55a98a3456211b7aa95828718a31501434f56081949586ac44161b231634765a4c12af534486895415ea851a3115a8236f59da9486ac5964044e88ea144296a1752b398dbd42f3057a834686415968591c35829f))
(k 6 9 0x31491a1c12b8ead5054359693040a6e89a4b1d62847c4491b1423d6a1fc6f23d8ac180aac48c88ad6020d188ad43464e95b061a9f)))
(k 7 12 0x8db0487b2c8793d8bc1c8ba0e27d97190fb28e2e45e0eb9095b2e1e9184767e9312b6592b5a92b2452a6f0959bd970f8b82452ac132d3f0d0c17a88889f93ace023152744427ecea789f9389f9db061a1823064250c42c6c90cec47a362e836cf6875359c04306a6628c113242a764e485a9c6d66f52025c8b53151e54440b1440a7462ce42d71d9ca15830d87843d7227c9d60c342734f4651360b162eab)))))
(br 101
(br 121
(br 135
(br 106
(k 7 10 0x13a1ea8d45967133dc275e29512a54846516a15889713ea1232549bd661268b093295169703b955524f8f5295168d56c848c8712a42b6424aa35eb1715a4b52a2b4c59e9ee2343e91ac511aad11a22d8b3d898569fca9314153215688b62a35eaf9)
(br 88
(k 6 10 0x88a2cf945c789192354a2071908b7fa6ed15ac7449d4229245e7ab52352a56894a94ff8cc545253d59a0f0508bc9d6a45d1a15c8cad48ba366ef5)
(k 7 13 0x92c143066e4693af50ae4e9fe1f31520690c95e2ad0958a9137a87ac0e0a167133d5f2c509b929ea1fe479b49d2b6326281a2b52ac6424a7a9e50581a6cf60c537accd145c4160690a2e68ca4ff8e837cdc37942c57c87abe4464f5314df0308f7ac5c8e9ead146a94285155289d24a14190c551af15688d11a9d7a8a5c847893b253d60a9f)))
(br 127
(br 90
(k 6 11 0x8c93d25a76c656223ab154cac142812567a628b13dc4a876a2d627bc7c8e94b12a45cf5daa1316331716223aa113d50ac6330324e47d2b52d27206a5c2562d1)
(br 130
(k 6 11 0x8d49e4254a84c509bc0c9f528a56084588b95a068d589274dc9ba2c9da4e9f052a15da8e8a560cac588b14748d52c0d4208160c0d8b190a53053f01)
(br 120
(k 6 10 0x23a247154c845c5562ad09568852e32d11321e48b46c855a48490c6562ed119232b1958234b14595293c1c1173156c6642d512ac5)
(k 7 13 0x23ad145407f22e3b215698b011030d69f2554a2a4956a89aa7c4566a8b254d1206968f34b0f24587922dda22dab210d176bdd5a29481c549588b8b89894a8568bb56262c643dcb18c88d207198a895454214954f885455627f22a42915459768d12a4853e254a54548b8a59094b4f5a28558c65da4544a93e45c65aa22b1740d8aa1))))
(br 143
(k 7 11 0xad3148a9dab122a6a95a0f2459aaf9628ed45563230d12a55a464ad52896a2af96aa5c8a84ddf2a56289bac5da2cc8cc54f96aa844d868cf6323451a233032cc89b463a1a28d7c8959a3113e488a3294c8c7ccdd62464a92cc7bbe5aab50a923a92b4495568445da1da7991ab53e21c94cac2cd2e37c8443a26f96a91d1114aa32ed354968f222aed22a8d45ab562f1)
(br 123
(k 7 10 0xad0f9629aa1a259c4c689670745ddaa118a26e4dd1eb176c646a8811527cb54de444889f2255db1311b0126e2cc46b454a26eed475631947ad408f59c9e02163212ce320508df37afc860e15225c963147e8f152294d5629be5705)
(br 139
(k 7 12 0x13ad11ab3131422d8a314de1aabb4fbd46a88d47a5c8a9da6a9093e58aa113d235aa1ea8d58850b54de3e476c4d250d15292726ea958bd51eb50a10c589a35aa3d450b55622d45091d5998aa50bb96a12d53784091ab509ea271d2356a62a942049784b5419d6f222d11a254d448b5a942b1478f5354ad27a425da6aa853f19)
(k 7 12 0x58b4435456ac5e2314255dab108759b55424ac3f21c20a7aac47e43cdc22e4295d7d1a57cd54b9fc40d6a264a559860c14a514b03628486a2a92be9098a548a13facdaa6f1a2356421218cb554207f59a049d23454a4e2a5aaa1081609be0a354ed1aa1e4938283cab62249ddb4b1bde29f))))))
(br 127
(br 88
(br 140
(br 86
(k 6 10 0x276953446888a99b3b2071715c7da1d1640d3e791151230d9d90d40d0e215038b8871fd2a21445d142a94aed475a28d)
(br 79
(k 5 9 0x3052a42c14215da669e4f110a2c28566a8423aa152816d0aa166c0c4a8951c50a334f23354293)
(br 72
(k 4 6 0x23476a1a3360654994869173c5da95)
(br 135
(k 5 8 0x16a8b1444b4cd2530d958b53544aa7f0d45838c34cd8ba4c8699b03)
(br 142
(k 6 10 0xe28d11aa116a2341ce1ab5a8885272b535451c5d0350a0440d0d5086aa8486ad481a34b28b2a27ba7e3349c916b5354b2a919a22d4a1c5394456ad1)
(k 7 11 0x86a2d3b12a43516142a581c1425498a1ab514a8d28468b36a681898bb4cd91c5c1da651daa10b53890950c35021da4159a3361aa14582850aed22e50a1a88b35a222eed22e94c344e543054a846c14d508d2852a6a894cc440916695ac344ed2a13b39a556a45bb4509522a4d1468792be1c6467b45b34b32b))))))
(br 134
(br 70
(k 6 10 0x2d50520a9b2467d26e50e461169b2067d8299c6893620b6126493133033ec3c918459c44da0e590ced15a8f70da54d449ca2e0b1d091a15a245c8708742d7d16ad2c227e657d95a91)
(k 7 11 0x48d031162b93e4cd0c9389fa1b348384fd52913289510e7f11538a4e9a9e55afb04593ecd3c8cd13e4a9fc9c9aa43d2a9b2a4df0519a5188793f3d1db2ba189f13e8513e68b34398a69512a4593ed53fa845184590e66c8d0328e6a13f4090f4a9173d0a228e0b2b34686355050f74792645c7445c3d524e5294144a4fb1d20a9199c19c8b9187b81c3d36b5))
(k 7 11 0x3547c952b51da212d53b5f61224cbb5e23e5174548ba56ed22e87cf56a3ee0a9522a33493a86ed95903286f94ae3a4f824d3f3d7d81da82a36be8b0ed24f0595a549f83a8445421cfe9546846c849094348df281c7de23b52d45421cca7f49c1fd2a22c9f3ccd4455168d7dab44e52b768872663a24ecd0feed509358791145447916409114688f22ce243c756ad1)))
(br 106
(br 90
(k 7 10 0xfb40c64177059ea628cc8c1f650c6502a3136f91423de6227e93569171164791a4fd26cd17695c1632a911a54902458a6a4dee1c4a114293668584aa5088d2c8fa8151881032a8c7140aec38ab50f0d)
(br 98
(k 6 10 0x2645190e91131428f748a3443c9f9ee8511a912ee1a811763de1e509e24f4a37dbe428c46646bb4690f2454278a549092a2ee0a1ee512645da57053994623c78cfd26a9)
(k 7 10 0xfb3c44093111b0d4653e46446c348ca1b0554882bc486917416328d4ac8c4acfb2361a0ae8d4a84161a6f21a4fc37956328d54a8c10e21ce36108796c461a126b09c5f2264935488f9f28712a99788454f14593f54a4c9aa1a1c5f25487f22c98a1aa99088b93331484f14ac8c7892a54a8d1aad)))
(br 82
(br 98
(k 6 8 0xbb242286128c8a9aee0a950cd13f46aee4687880a42cd7dbe4183051823c9214688d1767b50d363303)
(br 70
(k 6 8 0x11940419d0123a5966b4428482a567a27e021429f10250a56321052ca3e415431981aec689213448188b90c569a484ed9d845a4e2e1172340d0ead)
(k 7 11 0x12a4855a80bec455054f8c18ea84809a2b50b52423cab5164ac3daec8b87b3cab52a254a120ac12b456a4d3e09366ad5a24044a9429f0d150c74143534a8a14f8cd28606bb0145164fc85f6ad142919263360668ad4ab1910312aa189f80b060a3456a9b)))
(k 7 12 0x4db048183f9173d1e4872149546ab420268c8d1a78b348290d10586a041ed4295246d15d8d12546892af10734abed5a12a8e84acc4a1958f14c4a10fb40943178c8a112a7ba0a5905940ce450c761ab523222c90a333f7d8955a93b24268c5d1aad4984a8872651ad10858ca850321a50850c360ac124626422e468746ab53eed))))
(br 106
(br 139
(br 79
(k 5 8 0xa10bb8c9195491950898a1a8c905254cd7aaed1b23066a16323ec33c6542b3)
(br 55
(k 7 12 0x2ec7dacc1dcb386ad41661a4c50d0cd36bd5768d12a07344c84a8e3a87a056a4145894b2b151409625290550c742154b0f598435030929577191058e89fa36b3878f548886be446bd47a846cf5f63d48982d4576a90f950a328284ac3c9124282aee461f65099ca92445488d7caee262a482aec97598bb1f69120a509228723546c5)
(k 7 10 0x31439946ad23e47ea228c25ace7ebb1662ce3222c9128d8aa108ca6e814784487d995031909facdf6849c5761c55ab522651a34284afad4fb8992b16aad9185a9f7130a956977238f89a91976ad4459524b8a9213195ac742a56a4baed1e2561e7b)))
(br 79
(k 6 10 0x3e50d468957883fa355a3ec9158c8c4f5197dacc2c450c1526415190cd2dbc41c63216c2dd4d3b3fa85670720a4352111acd2c50515a7f1e25087aaed1a959185d93a711fc3fced670f)
(br 145
(k 7 12 0x1110df199faa50d12a2644c92b2b37be412e459c42d60a8d0b1459fe1a15f898f58299a8d1fdf22ec7f2352a2b4cd24a4ad3f56bc486c143c55a5dbd55225d27234929ea4aaa489899908a98292ac54989521b510b18692b3510d3d67ea909faa62614454a6642828f1265054ab14df0f)
(k 7 11 0x142f716b1f399470d0fb8fbe427e713147f8396a5dacc2a4b3378fb1bc52ca95a856aa5f73b9f8ad08d86ad45a95aa97b8a919a5498af912a5490d484956287112e42b148ea1a66aa5672924a7a91d494f5629137c88b2cc45c4e1b050b516a2849ea99f84698af9254414aa7baa6562d48c942b1242c518b05458cd18a97152a120ab559cee1e93))))
(br 118
(br 79
(k 7 10 0xfb13a306522c4ad78c0c9493a4648d86919232b178c8c948c18292721a94927a9bc6061624abc5051534aa843365282894cfd431959c1c2b44960649c9cf23d50d0c13c9c60a5090d3ec2128586a848695a9310942884a1542b38c845c8c4093f868fb81aed1b17)
(br 139
(br 70
(k 6 12 0x1ea8f49cac408e31d16a46516464518f54748cce5275f2064e52737273233390d06f4de321bdea8148ac43d5a2465028691ebb12386891c363ead)
(k 7 12 0xfb15a9316a7dac44996209386ad4498f658bee7e2c4f52725dc145dbed1f271422cd0d2848f0d24fc8f40ce423d0250c756a16b0d5688fa7244e3a812ecad25623c7d8a999e0a6f9c8a18eacd4a4dc1bce62fc34ae8a133537498b28f08f21ab533ce49ba1a2d48550c744a90d54cca912b56319))
(k 6 9 0xb58f9cc489764591968a8c7d85da1a9fc660eb318221d5a3450310e810fe5a91a8cc344c88ca4446516ad43bc563230b5414fb869053ece22b51116a56c351a1a28694b9fc6468a360e93)))
(br 124
(br 79
(k 7 11 0x2b52a8d86c8cfb0afc8d5a26b0308d4aa6b2366bc443446bc59a19a59c6dea4c859a1acd948f54360a2a4254cd3face7641446bd5291ea6688d13646a652a2548d1c4f582c344d59a1314aa661a4f60af191c3c344f5436468195a11af54155317)
(br 139
(k 7 11 0x23ad12ecad02cb456a8287da1ef58189ba46d16687b3d48292aa2c4c3d5452f85299a67244df2315a344dea3afac47a90d3d522a92564e67a8e840aecad9188e9825da043063a8f8284f502bb0bb9e95b1f7d89e8c17aa4e1ec5)
(k 7 11 0xb519a6295afb11a2b58a334c59490d2b45a99a4ac91869bc869e24890d22af156a1d632320a20286a34a949bdc1a28d0f2c5948b53343f9365487d3d51b0d15a26a9986bc44a8cd689ea1fca926c2667e8d869bd6225415c6d22d628d2a42b8b337b14949e286905436a24a58b2313646c7dca58a4150d3d46092b351eaa958d1d270f)))
(br 79
(k 6 9 0x26c5990d818b39d90d3c646f521a1c4a97a89505550a944a8852854a66a3c2692a66c3633170de1e4813c426d2b0d499191c412a66c3676254cda99fd6707)
(k 7 11 0x2ce3b0d4ac2cc54cacde9323a95bdc4a88f0a52351f1d8c80e66f1829ca4d1195a3e1a24c33466a850d8c8a14351a6f11a336322d48d2cc9549a3ccf170f19589ea6af17a8cd19a652069b12a45bd41f6566f8689bc0cb329259c362e123a4c4ca116a21561469162352a548a959bd4548a959a8e2a48b4ae463d4cd2a48d8bc35270f)))))))
(br 93
(br 127
(br 131
(k 7 11 0x78a0aa934462bcc468f38c878a3af3628468829ed8b333cd2aa510599951464c58b84d8f16291b3314b25e3278bcd2a0f38bd444c5194350541cfd52d508d35421d1b17080a367ecd0875aa0b3b4189b2a4c52343ee7e8711a4b18a2d50546ced460d14c5e28d315e6bd0a920b27998469427f1a220a8d20aa190c9de69f)
(br 121
(k 7 11 0x2462865b1740c2357a45daaf109529446b562e23446c143da548287b3052aa581c645ea2217a5abc63a1e42351e8f88d3cad446b144682aa352a21e938ce2634b49d392aa553eed8cb4482846c15526891d0d68d01ac33aa27d82c851d9bd4d7a16b1504acd646bd11a3456a2357a90c7d3f01)
(br 106
(br 125
(k 7 13 0x151232a8c345461a62af49f828bd66823467231cd2a670439194fd4ce641a3c1515ca7a25b63534878cc5cf927e2a255224a5a7f198ba564fd491272a91a4da334d29b5191c350222f5123258e1b3f1199fa1d52111958878be0c86a7e4f4ad8bdac62c8d7aa3)
(k 6 9 0x1192d50520a8d08ba34d64649daa254ad5462252b26c41c660a810b5416469f0a39184a84acb547177889528c5192a2551b2343c2436b4dac295c161a21c48d1b0520a43946a912e46a5632c5))
(br 136
(k 6 11 0x8d27c4b57a19a4aaacbd9f93e8f86683da560aa50a39681c65aa35a95328e0abd95c044549526a939038cad42363286a3ecd5585343d7ad106754ce61f2ab0ce4adf2bd4193f4ad46fb)
(k 7 11 0x68852c84a37dbb4254a326df6bd1015292b3ed2b051032560a464f940c9090ed155b144a8957d8953ed4a3e47da544d446c66c61db1923281c367ed1558ab3c486a3448cf1b1a7e2565b015e848c8aa0a54d4e6e8f8f14b5232f30595af546202869014351990aac28ddafb095af602435192549f7dc158339)))))
(br 121
(br 131
(br 79
(k 6 10 0x7159942789191728d8bcf50511a93c84908ed3550546882ae54257d272e4d55a88a9da3b64a2848d96c5de34b252788790a5a89833d818f53b5a22f4a52847a9028886b52a36430f)
(k 7 11 0x21e78b442a5da62acc879e3030c55083fbb5e31711f43d1a0fe87a048ec856612e9b8978c8c5789fe2e3c4234f143c3e06a516a828848af0f9b9214b411590a352f1f12e4d98a5f43de2bd0a510eb525d6617a408ee59a5c2134da581fe130fa3884c3cee8d9081fe97255442969ba04ed8c921243370ed8ca5b4ba8a3447ad41ae42a88958ca5e2ed5))
(br 143
(br 122
(k 7 12 0xf916a1bc6b46a3c9a8a0c3e42b90b54f9a212b0327a89cd427e832127a4d6425051d2733589b451a2b4247414d55a7f11e43b141e61e9691391a35f2ab1359b92e2549f315424b43792d9aa3d1a04f46b4413f2d46c844b66a46a5556990c1137a89833d252958187b1294aa349f9092d12d18250cf4da4aaadf2a5090a365a3e44aaae264b4c113d96be451e5a60c861ed5)
(br 128
(k 7 10 0xf10969ddf20ef35495a24448d3e52aab11a7c9594fad4132469138eb442351d91be556c5078a7e6a157594760622aad4752d7c8f11e3154b642a511d2d48d37896c843e49f96a55562832d47427d2a90cd5e2bd)
(k 7 12 0x35478896be42345d9e88d4d6271d5591d444f91f211b3d88a7d6a44c96a541cd6a1548d25557111452d63a9abc57ad117a6a88f2e44aaae06234a52f4d57881e4c143aac08d9e9e49ea5487559ab2306d438ab60852ca49aa3a1bd4d21e7aab3cc3c2345ea7a9533846cf4bd24aa53cbc5f2c5)))
(br 135
(br 122
(k 7 12 0x1353cd3c8d11a969271a3353cd4c4d44f66a8d11a9ebb69e9f0485da9aa352a11e8d23ac5689522554b37082a428d4fae45692a3451a5d5513e49f11a9512a079768799acdd1ad14789f3e4a5232950772ea35424149ea26f91320e28746b458aab08722490a34da488a92a85291b5b11990a549f2ce5a3149f2cc1c46146a56122ad82d5)
(k 7 10 0x10a6aacc4092a52887156956a81e509156c127be42047f0e26fa9af44389937ace26c50f19282549988c955647488a3a712268d0718e9114764a9f5a87c93721d138eaad8a1532366a96c24f10f24de13255e8ad214222794fa544b52a59c2acb93cd0cb39ac4c488da2a824556959688f25415e869ba64bd1214a90a9f3cc95dad1))
(br 122
(k 7 10 0xa14c8c5559ab13142628c5529aa4c8a94a4b91f2d546d3c2853752830a62549237ca35aa18a509b4508990ba8d62b45567f0a93e51a44c4dd2aa14c9373e410f3746b4444e4e3b6321c4d12851a9555a3c558d52ac5088d255574f968ed0d52aeb7218c89e9ae469f)
(k 6 8 0x26eed15649d6b110ab3c52362be44f96a255da11a2cc95529ab0962c64235da235aa3b4468ab3c4febd688469aa9534455af4788a7abf3d91be58b13)))))
(br 106
(br 139
(br 98
(k 7 10 0x2127ac8c7aa131911f0520e82896a5626f110f1fd665185e9f31328d1a44cb328de21e2206331f26a465028f43d06871ea43cf93ee7a2465496b59bd6424b48cc24f90995990d548f15ebed464647aa32fb24af18988caa2a91724351347a04309028d1f6306567aa6410dadd45523ed1340a460a6f043a26a57c843a357a48c47c4d2aab)
(br 125
(br 81
(k 6 11 0x232b91667aa64bd10d5ea342e446c64f59f8b93d6a2a908d105444f515240c66be8f956a22331f9683f892c450d19b19b1dae7e87)
(k 7 12 0xa94393e8f20c2a4862a9826688d08d4fa54204bd234de2353f0517a4ab34cf23232113515487f22240c653e4a88ca959a55c47847a0432a9632550b59e88f93810b3d8893f76ad632711fc0da8f47c43e1a76956a2434f521a92c14a9cf67ea943accaf8a94651f10d0e33d3d51a24b3f548812a6326fab8810f99faa44d456c64a93b67e1ea41aa5f2872ad1f13))
(br 122
(k 7 10 0x28c4492a52acc96a128789f21244e5a95559e3350a32ce5a132609be0a4353348c47c4d57271563050e29566214b92953e0e2971333b52344ce2ab4ac649fa5a336a244cee06db0a6489a46712266126a91bc52a12133466c7c78caccf234fa3421e321219fc8d1a0df518288392a51a0b510b38292389cfde2a9)
(k 7 10 0x96a06336111a5995305149465113060a2d44a8a343c642a6a226f514fe321fca988837c65830559c344cd13469131119faa34b26244e4af12a3055491320c41812d028f5aacc9988f899ec2beb559a7e3307))))
(br 131
(k 6 9 0x10d05aa1aa941cfc8c93f54840c6486a324fe22769c44167ea95aacc2d4e6105408466773d38ad5669f)
(br 135
(k 7 10 0x41bd40813b56a8f869eab31537d8fb7a94316a9da3d669f15b869f6414829f2c52227cbee863048d2129510962af44fdf24d4c55ed7c315f22432d28662c252a3157b5389aac2f4956293e10282c34234ee4f8559c48d4a8f154bd4f723)
(k 7 10 0xf52d47a9f69f13e0334e33588bed7a3d61a4cd13226f5113afb15f2ab15212b09212f9628951e2a97a89fbd50d0cd4c95f7a8a362be44fd9a235463c4849e2a362af4de0f566be43351a62af47a98a95558445194abec2ad2a66bd53f23))))
(br 118
(br 131
(k 6 10 0x434414b554a1a2f48cc35473f1294361f032325aacc3c4fe434519fc8f468142f1436967f2a5193dc5c68a1a2845a9c5663c4fb07b94c3e061420b538d2e32b340e2e9f)
(br 139
(br 96
(k 5 7 0x13ef53ec11e4fbd55682cd42ada21b4a50fe47aac82a7dea294bd0fe47aac81a7df727)
(k 7 12 0x29ef1415470d08f20651cfc23d2aab56bec2a5f643da23c54a3ec689f72712d43c4aa6af1689fc3d60a0aa4ab45e2a94c8938fed10fb879133ecfead07cbee06103274d51989a3d5620a1e4a14160691bd42a646d12cc40cb347bed3f25156415198684acb48d465a22b43b95a8d1252e49f9595a9eaa45588523ca34688f4fc65f711))
(k 7 12 0x59a870d099305a20495e3434c95246b44f53dc8c7a84abc5a21e47a9a2991eb054788f346222e50d34447bd5829f24a11aad8689f8aa4d42ac35193cd0d11226c113248c3cd4d5a50e072568844d1f250e23fb05ea13581a3c48519889822f49556d0df6ab)))
(br 94
(br 139
(k 7 12 0x20a78a8d1120ac11f24acad086a1e7ea354844833aad5a8d0fa27e1a4495a15a8751aa6224950543582fb12588855c9c6690d88a35f20a31573546c46120fea34d5e2d11f286887789050d23ebc5463ed0d0aba0be4959470592b14125461f53189878b459a1e282cfd522050d3ed050e244d4b2971f3dbc58b07)
(k 7 11 0xfb1433164a60c8c1a325306470d043ab646f10c552889d0e4629582ab13e4042d6a30d918a2d449f7d90d7888d27e6092a8999b01038d0e46d155c44084c8e1a8714aab56852aac4ac34434ab80c158220615a71a1aac3d8cd47cfb11246896a54cd38d0d570111f11a404e34355b46230f1295aa1a2cc62a1b3f828fb4147da0b0d3c53f07))
(br 124
(br 85
(br 139
(k 6 8 0x2b456913668c17a88f2b456b05f7270ad16ad188a343384c95a6915aa548e4a44d05132a521d82c5)
(k 7 11 0x30486a541e4872548992b4391ab49aa4688b343d54a44ca1c8d5a222a1ab59a7f2be25489d0e4612a8999b0119ad188a342875f24a3da87235694110f2360b14898c552a4625a3cc04468e2d1212106879fb15231213c58aa5a185a93d5692727e96d0d9b0114347d9ad1888809eaa51133fab44c90a0d26d2051e14b4343b15830f))
(k 6 9 0xc13c43d8c143c3c6095a469ea2b43ed02c162c5c284f14a94a5a8a98b9013442556a66c362223c82c3448d0f3ee1a952027aa95829f))
(k 6 9 0x8d4350113547982f5047c0d82c51ea1537dc0c4092b1347889a04996284693f23e32fb8889f294529322648f40b158317)))))))
(br 121
(br 98
(br 135
(br 106
(k 6 9 0x29428f3589a0a3052643a0c8c9ea2149d9e8f513af913af18987abe60a6f14a8284ebe45c9324e8852766260cd6264c49ebc478c652aab)
(br 124
(k 6 8 0x21e6af71475e8d152cf49ca528aa6a2744293abd2967a14b3d1324ec75a3130f24e89d5293d0859ea6a98a7556f5)
(k 7 11 0x1ea811ea78a9478af4990f19a89abd60a25b3541532344f526af11566890578d4d4a4250520af15e9a48a9ea2747aa060a45444d3af526b054c8b9226ab227093c44593a4cc157b411a2204933c8791ea68c4d05378812757a11e911ee37a2e92a04d152889a043453252c5aa1d13414f740df42d4af974d22645a9a6962d50e272f5899ef3510268a95571d)))
(br 143
(k 6 9 0x9d7c82046f42d04378a51be2af95e84094a43a0c899bdaaf10a516b1d256021aaa0bd6262331d7b84ec4c9512a4ecf48ea7a26a69a0bddf2ab)
(k 7 14 0x19d276aa3c7f0797c8a52f4d510b414b48ea7a4f682f98987924f1329f2d7a842c4c6ac2632ab089a3e3a7cad45e9aa44df2f10bd22e3fb55e25a8141a7c557a13b6513a4ad3daaf10f2283274e92595c14df0723a5a8bd1f2a58290514a40c748ebe44650246501529fd56f7)))
(br 104
(br 94
(k 6 8 0x42bc426a8b8f91d4456a475357892d474b54944fa3b35879c42949f8789d26a69154a555885295e27f)
(br 118
(k 7 9 0x14a54a84294fe8faac4943fc4e0ef123e2c49f08541a95ee162852967ba960f1911d23b13558f14f89a846e7aa18ca7d0a1253949488a3b4307ba467213e58ce4f1478a9c944789f46d433d42c654b0f)
(k 7 11 0x226f111e2e82ec3d164ec6457d0f4dd425591347d0f788b14788fa1eab2e9fc8b913938a50ab52c9e5a05d27d3a5889d09ca4f1d2eaad4a7f2a61ef51023c88ea063211e4463e21e1f1d3881763a810853481763b0f2228f85cc461f3d3dd03190f79a85d20e7b8f793cb62221e3a714f81a49f9691323c5d8ec654ab5)))
(br 94
(k 7 11 0x41478a0a4951541535879c435495829e21e43cc14b510543cd2255aaf1388d54b4b51731109d3549f1c64a13a6f5cc142a8e2828954e84ad265af193c1c3c4b52a8b53c53e13b053c4fe0a53faadee09bc74e2b52263dc95aa869224a53faac8e8959abc63f01)
(k 7 11 0xb522e7a2a5db0f2328f9192a61ef510f2d505388b110a4144bac4e3491164bc8632116ed4850554c1c4f813b274ad3f011274652a27d3b078284f8ff077681fdda82841a04931be33076a90144cb509d4c88faae3a589ab0f1023793913b354861f0513e589aa354b18f889c74b12429ab561f1901be4f054e96220e93c14a16a8852331710b1f10a4e8d52762727559fdeac1))))
(br 139
(br 106
(br 79
(k 7 10 0xce5cbec1126723d11828ab12a672e48685582b05f61421428555b34879f682b05eb2725a1bc814460a154b97d893ae478942cd1428292d415731b7a858bec37a7ea5c144b542cd24a98bc60e7f04b4bb4b8396a41c439624aa3c8e9f67adad820ab3386f2ad1eb5bd45a89fa15421bc27e597694aa13fc1d9b19)
(br 85
(k 7 10 0x53e1f0d13d87bec86823e0b0d8e83393547c3447bd61f27105334b97d8892861a29441c6c429726699dea7f21a23c5c94a335424a99df61823356250c363a29466d5c2c572434f5254a566a3e1f1922643d0e4c9052268790f829753a21a1e2698cc3d2a21e613c49d0ba439fd4ac5)
(br 67
(k 6 10 0x2729951b148c9271fd198281fcde2859b1983883285ea06f54c158b1d08f668cd9288f46e7a16a8f8c8669525ad5c9ec6c1c5828f86847b35ea46c42a3d8b0f)
(k 7 12 0x414f13ec9c9e28320f1d0b1869eb0f21a2e4cd1fdf64750f7acd408f8791d43d2b33c161a0a12248f82c7447c3dea304cd11e52cac6691f0f7dc9c3d61e3ed0543d72a911d82a260a39fc143b6272b43d721f73943c87b044363a1528f87b35622147f07f15b4f4cf0f7db354b192322561e106a37d887a54a37889d25487a3a9ca644b84e6fb5333a04204c19c860a649d8edae0ac5))))
(br 94
(br 98
(k 6 9 0x869a30f04f4d2438f949a161f1b095bec95a3b050b98287d78ce4dea30519bde227e6f828789be564163b07)
(br 147
(k 7 11 0x28c43df246de2d109ca8c3f8e21fd631b13e959518e895d7e72c11061fe561c53f11828ada566704fb350b1b11d378fea378812b3d2730533b061f0d12b10d087239c50a9f8d92b20a86a7c86c3d82fb)
(k 7 10 0x20d1d27e0a255e30d24ad111d82b040cf0d9c87d9be5687886a56fb1f62726786c141a31b86c3d6221f0d0a368bc63a43cb54144ae36f105c99e2227e858dbec5a9e2d14f87889558a3a438c1558f120ac14fc3478b44ff35)))
(br 118
(k 7 10 0x2c66a54becf50d28e93e5188f294ab1e2b127e23190414a59cc65620f142c653f0714a4b486bc66a1630f126f154827def2513f1113e2729f4288552c1e32d113e3d55610a96aac4e61a27deb0511d20a9f86ad66ac1)
(br 124
(k 7 9 0x82aa61a7ac6c3c4ab27e1b1112a7a89ea54b51564a96b0d13e27556f593b04878ab668cd1e247a94fed111e4163a33482c74428cd49c3e3643427b274e61b0f0ce3dcf58789d82c75821e3252654ac5)
(k 7 11 0x8ea3d1146c436728793f3521a7a90d8d91b3d4529228f92c9c4f89f4751147c647a84fc34f59a80ba9f9ebec4fa3a8896b0d13e4782ea1447c74fef593823d031d8cb043d61e2063a1a50f11940c764a27532133390d25051b7ac3c408814e9331d60b148e8fa21a7a9bd2a5286f071869eb1b12b8684fc352b8cc441bd11869522448e9bc9f8cc1d9ab1)))))
(br 85
(br 106
(br 135
(br 98
(k 6 9 0x4149a9194a94a8720a4a889a148f10a8ca54de0e2930f560cd48ca54a543d4c2749aa54a578869265ea4c44a93b35295f35f09512b0d8489578a3a1e2691c4f50e2950c186a660b47)
(k 7 10 0xa182c342151ef50a12e5f62e460a24a39daa1868852e4cd13a52a6b1b11252a3dea7f0f94d49aa2419ca9c6ccd888cd7ccf5f621c9f14c43a24a18f9939515866b53236a1d1c44d7e1a7106d0e2cd768cd8890d8e82c51e66becf59d82e5daf512986a6a0e33566beebf19))
(k 6 8 0x43486a724363b191192329f4761a3353d4644467a8ca7df6710b9272cd7d919224a18691b112269729f226215626699dea7f1094350612b397ca3ac5))
(br 136
(k 6 9 0x9f3342f66a8d9fc27e1a80c9c27d9b1913e668bd304fe8cd7c3e59a4044fbecf15e8ed1f2cd0893460278af4ff1f0cd10a44af6022747ca95a227ca9c049ea323e602cd344e30f)
(br 96
(k 7 12 0x434f509f868bd809c449d3a5e9fc4fa3a5a93b19132c513a5e93549ca1a6a93d4c93a36a1d1e1a1434fd1c5e8e3538086723c7f7a91d13a4c903530d24088ec0d3a2ca674cd1d8b0f04064e855e850e4e9d2f4fe27489c7489a024351dafbdc5a87b90943c351d4293b0f62be42c61a7ca6a434fb3f857ce27acd5ee16250d1d2c68ea9abf0d3ecd101626548c34f5429fe1eed)
(k 7 10 0xa186750ea61c434b151f0f066a3d47879eeed0f762be4214716698a2028520271334c587843452c064ebd11f43e1a809a2cd0cd9ca021335f7b849a6a9da1452a6b5f87b15f23ec66be47f19b1910a214fe4348cb34d138c3c0e31966bdddb1b))))
(br 79
(br 106
(br 131
(k 7 10 0x4741bd8251437b06a70523a142cd94a0a4f4b14145094acd9dc648c93a10ea11428cca4ed06fa9a8f05608444ed43cf444547a5c156a7104a99b29509e282894a0aa1a189395951e52154b916244b367f0512993a7e5ebc43363a51ca53b49f9e287b36523348182a86a614ab109fc4632cd27eaca230520a66a86767f)
(k 6 10 0x1e2334a18cbd405acc6225ccd4e23fa32fb18214282b0482ad4e2414a13fa3223c17335466a71b7d9192768d9fdeb0f))
(br 118
(k 6 10 0x2d5192327dc6c4c9823c4fb38c7c8d93221b4346d821a31b30410b1b5e8c1869a27119b19a9c3c182a154cfe25282b363307)
(k 7 13 0x10ad141c792d4fb3c4839073c85c9e50f3dd077d907788f713a78a967b90e2549d3de4f075a9c446d7a236bd6088daf4c18691b7a83ee22bd17ac17b886a541fd1942b3443582214c113b012e6a63c41553ac13f886a5486b04f1274b913a52d0f8697292d4c9dd0ce2bd83c14688d18d84a90a4ec3d8212b053447d8346771b87af4e2f9)))
(br 73
(k 7 13 0x5ca14c118271829bcc55e9da0b547cac0df0562d1c286325498a49ca95ac75ab071ea8386098b0720283c457a2f4c1315f22a48dc65da41d0d3d44b9f6839c41052aa3d1b8691b7aa0ea9019d9afb41ebe3ed0743c6410ac1419054bb15aa236838fb41e22bd1822a42157ac58dbe4236fb20aaba370d41ce241c434f566c6d5217a96c250d4748dbe41f53d9497af10971be0f0562b568f0f)
(br 135
(k 7 11 0x1073d43163660be411eb1839a260bb468a1a404a1c3582435018d87f0b182a3a713160ebd182508712a56a4f436907197d88310650b35ea01fddacd8c8ed445533f0a120cb5388fe549db0d83854a0d8ad5)
(k 7 10 0x609a2ed202445f682af47a841c35425a919425f6d5119233492230d66893ad47f11d8698a1c5013167e404ff055e8a91a3192327d942910cd5096b1d7688f8a99fa844fce254ad49f84459b0d07166cfe322233f54a0dab07)))))))))))
(br 79
(br 101
(br 131
(br 140
(br 118
(br 134
(k 6 12 0x2a7391530ab3922b3122f33568a99314e49cd34eaff45d7259d2c215664452945cd55c91112f173548556cf4319fe2ecd52162eb11622a73312a46ce57305)
(br 104
(k 7 11 0x5cc7c9ca7f5345c5192a508285e6955d8ff3c55a275662c66f22b1f12ef35ccbc1427f274989e446942bb7f8348aa952ccad7882e23498df6954942a8954e94d17c833c9d5734b1065097647d722449d13a8559b343c8ff5088bbfd06b1)
(k 7 12 0x14127a55d2a66ca454e0a214cd94ccc5c929355924249d0e2b94b90950cbc6682152612a6f324a13f98c509d41fc859e83fa859b29a98215aac9172215aaa197cfc4a879bfd422849d0e224c834abfc50906d5588b14c4ff097a5b555a10b3f2944fd334a99b2912e9d12e2557666b55663549547c2e32da5a72fb1e638a842454228d064bacd7317)))
(br 106
(br 97
(k 6 10 0x8510acd12d4252e66a54408814a92740cf12222ea5ce29d27a6690327a22c79979e7215092aa505985724d1f909e47124286a352eb927e142389ae7a0d68d4364211b212670d8283794a7fa259aa9)
(br 89
(k 6 11 0x9d2b42e49e954349784ea1a1c67b2913a86c14a4cbdf62c2afd044094a64d5e2e4519232542192ad0fea12a86d22f0d5c94a4453345d9a6110a27a86a15424151525d725293310a4bc5d9a6f)
(br 92
(k 6 9 0x4cde7212665dc5c3ce4281a2f1f0de335168ba848b91781bec9d8794444a4fe45ac5057d929083b190538cee66296834ce2f0d)
(k 7 10 0x46aa4469f6a519a334c27da5422ccd419092066f206c91168322e8693d81bece210a831bd2a45c7f22e7da668513d2a9334294a40d3366a2d42b112e25e2e4351722f037d9212a47913d86a42485525529441b34c240c549113fe1b3d22f2f1337992645cf3528f37fc844ed068191199b3516ad))))
(br 130
(k 7 11 0x2949d1722154a669bc2859a4eb0c4689ca948d336363348d5c93a05ca34a197a2c97850d6e4ec309354cc397a4efb7fc844e84699aa113ab35c9ff1724e8b842a0c9d3346f9988d0c14a93c93bfd870d)
(k 7 12 0x10d6693d28ccd52c741233d4a94a2944ea1a9566c442c51d17278a4c4f64b115688f976234d65893d45c59962d14ec7459c554af314b688d150858b4506296d10b18b9a2831a2a152868ac447d867d942458ad68a962a2545181e4ae752149390a9d0fe9541ac61a021652b168a0c45d1f23e832854ac366bfc0c34e9177fa963a30e2ac9))))
(br 84
(br 130
(k 7 12 0xc311613aa561c04f514a64c9438913551622944ec442193ac9619767d0ff32446a4d86a11aa469293fcfa4bd0f2527f9ab512a84497250b34509728d0b988a8e4a4b9529fe7d458b10a11f6be42b0e3649461bd438ae43cd2e649f53b210ff3247fa858646c9d5c8485518dbd48d93ab9528d55dc5c46c8b5c88b2747f9f4428fa6f58895d7d5124c93c444eea217250a347d13d27ad98c4cd27adca5870d)
(k 7 11 0x7a99b0d09d66c44668b98a9eaf3162948ad2e6221bc50a2d264a450cbe06242f57985c8e2455432111250b3435cbd86d51297aa222b50d7f87fc3456c445ca66619254f6067acbc20e7a86ac5aafb1fe12145c55e61251ad860c69f9555b2f046a85863cc9956c84b16abc45290123678ab64a1fe8dab62a28405535a6642ad6a892987291871b0949f4fb40c5c58b55eac9))
(br 147
(br 130
(br 134
(k 5 8 0x5c9424cacc24df6b113a58982ed0b1272c17693b5144eee6a37dbfc4e9823049d5c9fec3)
(k 7 13 0x18333266a10c12ed42990cd7893a6a94a648a11fd33589335c8d53fd767d0f558892965824e5411413c92e419f57250bb4274892547d528f13544aa756627418d3a7d2cd721266750b0c5c8b107f4ce9aa0ae4fa468ff0a16a8f35d9627d1e659962991fec3a887ad04b12e480972c34e8b3284fb1724eb0d8321))
(br 100
(k 6 11 0xf124a2372523ec352c747f91b3fd5b150b12cd02f5162153909f4fb49897c86661772f8184a4fa7f2e24f5114a8fb252889f4ff3b0a99fdea8acbd662cd86d50b1a99fe0f192cbe06ed)
(br 120
(k 7 10 0x889f490a642552188c955a266b10ad2e64b1166bcc3fa6625d2644606494b58f24ec85e61f4444fa7dab42653390a856230c92a04930cd5089e9f4cd4aca43ec4566d51467f888c0e5e0aa42cfc9d222790aad1798869d44a8eb5f24a8a8cd28ceb4d0cd19a7919a97a764a8abcd724451543562ed)
(k 7 9 0x4c986ff3cc61a1ad5095c7d86162d579bb4599da47d8613a6acac4ea52d179a5c86894a94cd888505ea9d1eab9798b340ca094190bcc4ee2286b0dab0f25e8a95907f3cac61a07f519aa61c35fe10a2867b292d72f129618c386bfddafb))))
(br 77
(br 100
(k 6 9 0x4c8d53fcf2ad15f3c4d549aec6a9ea2b43e976d584a66414a998ddab10fa3fd4a2edaa3fcd556c843d4ed9482b64aed78897ab43d4fa50ac5ab03)
(k 7 11 0xff86b54ed1156abcc454f5335730f0588b949622cd79845c4428532222ad2851648529444fab1132bb6a86685b4aae43ccf2ad2228aac415b5588897ab4b992c0c256bf0d76bc478a4a3348b0b641bb5724ccc119a4aac6aa1eab13e8d53cc5cbb542284809428b1e699aec1fca506f99b35427aac42951650ae64224c57d1b76963534ce1b05))
(br 70
(br 168
(k 7 11 0x3ea5c7ab243d5ab0f19a8bc148689cc360ac11da868ed789111eb2112f0d6aab43b4f37a9030f390a5daa0f37a921435aa9710d6a94b76c0c769eaf13c84bb5478bb52a3b488bc59ab90f564878b34f5415e61ea2073d88a0a3d50590a1a7d265aa1f6b94747a8d5648a340df682c5c8b9e282c35dabb)
(br 97
(k 5 10 0x10525212a35ca5390d587c85ea4760282a946a92d3c5da1174850d4ba4e0ab9)
(k 7 10 0x4350520a508fb68a1aed08b8f528606ed948f3414ed7889520a88a427d4c48b8799f642f56aaec7a9e27993943427b1f4ae1af17690d25686a07110f13d683216aab40eaf13c831bc52a3c59a24c418972ed27110719cc5c1fc8b306730d8284859a83222828978694141642932221167a92afb94a43036a876bc490c15e6b9)))
(br 106
(br 89
(k 6 10 0xf13243aa8466843e2276d2c94a5ccd5c9bcb59053c5e63c4fba9a764bc50a0a64c744fd2aa4a1b2910964c8706444589113cbed0524a2c652f1149588714ab26da24a6d17250c86827d)
(k 7 11 0xc92643c9430d0c992a42222fb3c4a1132c997c0c76a42f30f3414c93e99a414fb4b4cd86828efb86ca42227d789923d5f650cbe06b10b13e9e60fb470fa4acbe06bb12987849c3c96a52fb8684965e1db2f94bee06b9))
(k 7 11 0x20df678a54cd09ec45e24444a51192bc59a43deaf311146cf1929eac909d7d87dac4949e2c93e82a8fa176fb58a549d0a158b3642276a39fe7d3361b0504bc951b68a560b981cbc4bd2b292a615a5cc0e5f2528ea9c6df611b07dcbd772992a548dbd5921424455a5c9d44ae222ce529504aace8e2b5e62543e8aaad0eab997c95e24360aed)))))))
(br 139
(br 105
(br 86
(br 134
(k 6 10 0x9d3451f106688f2570429a6321c51a2352a05f42a8562184b101568b71566971f0fa2aa56573cbb48491f5192a22c3c9f562d5)
(k 7 10 0x578a842a4c23546428f25776bec549e649498a4a1a632fb76a7414552d05312628cbb4a59311629acf68e1b45707d318f74b8fc45f61854b0c222d636f090a5c4ba974d2c3153cc7e12d50aea96579e8670db3d4c44f54a931459e95e2a4c521768fb09d1d5da938c9094548495d1a3451a4958acec6a8d53d888b249cbb4468f2528b89e4a33eb551d31d2e3eff))
(br 88
(k 7 11 0x11f4ac769093b52b6acc46a9150ff42bb47db554245449c148ac7d2b3d0ff8a83c90a21502f93fc3c9394293afb76b442760a2845092aff12a9d768b3296fb212415673310b1f284956ac6482850a1505768a11f5aa2843ec152a35450bb438871254d2133a68ed9ec45393ec165628482945414e29d0da53557429113fc389b48543b544e90e48a563207d7ca3250a142af194290e3ea75a30d)
(k 7 12 0x4ac343ed12275a2ed08cbed2a11d8fa32ff50a94848475472b4f525435f2102c9040a267a92a32a52760a0577d8fb4164b1b09519250cf5f625afb68a328109796a324960a9d0c1829430d7687d1053ec9476a324951982a747c87ca264a47d098ca942149ea1a797ca848286f7da1a20b338c852993098fa55aab3)))
(br 140
(br 130
(br 93
(k 6 10 0x3248d4abfc4ab546a972b31aa182957f88d5cbec5c8ee3052b0d0556a99a163534cdda3b4d5162cd37895648ed46a3c154cd14ac123a8d14a46d85fe3b4cd2357240d1ea1)
(br 92
(k 6 9 0x434ed11a97166b8b344e5da272ed52837a3ca16693346a2c76c245289999c8b46b0455cff388ff8888325c88c36569d)
(k 7 11 0x8d14288c34508891c6a2d50e29d111254fb7f88b2748513a8d20d1e0ce8510aff50a948691a4e8950a89b5921b48d4aa3c1b59224dfea152b044e89d3892a254ff3549d7d89520c389e61a4343b5ea8529424ced7a8e29d1824ea548192637b351e272a508615666850f24cd0acd50ac447a1a6aa3a2159211ea535444a768223a8510aed3345290976a0460c3464b5458933888e224b6f49d064ba7656b3)))
(br 118
(br 125
(k 7 10 0x24ca31261d5469cd2c4a94a20ca36a89d24ed564842a2e72b124e48ca324c839f86a9727fa8c9faa68b9cab44294b4e4724e522b329e192951c4b9a58388ab4f0ef4b4988d1fe5ca443ca14294f2588ff4aa4ea62eb394845ad617f97548cfe4613f3a90a2adb496a4566bb)
(k 7 10 0x1515ccf459d2c58c34649424b8612849d2961c52ed55688f10a9d434534c2a5b55624f54b2843d4f2354e2975c84a9aac912a5290aa15dc249c8d54e51f286966689510a8319a1e73d42a856228c8b324a124293a7256e7e286968356836a545c9c46a92ac911a4294b4986d214a6a7a66923759192d79a8576ff))
(br 106
(br 132
(k 6 9 0x2ec96d6cc310a5dacc1469d598519855a0ad43696a35c8612e4a358a0c2952a1855a242791b48fa057210d2eae4e2971623885dcb461d352a1844b9c55ac9)
(br 122
(k 6 10 0x1354cc9099a2c5068f1629099ab30b91e6b11e661cc4ae1673b358cd5d9310cd4a89d4082ec8e79528b164aceb70f16266c3428c4e90a4baccc39785dcfc5d993514b562fb)
(k 7 10 0x30d3b4b162569722349d4789d59cf44a91acd1464d53d8184492ac92358623f4b0d68fab73d41bfca29355155a2073551487a4aa2d2d3a0952cea6bb96846aeca9162549c4588971e54a5da542a4aa25c7922d4aad9ebec52d725da46296b92c5062354628cada969faa5862c44294610a9ca2d633115a550889e52da5ae5f70d)))
(k 7 10 0x2846494345274509928f13d50bfc424fb6497223e83285fead0c3235fecd11121506126a12ca4e66a42a0d5a2859a284834a888cf4a31fe25e6a25e2295335870d0b98788d296422744091e5c93a8358860a529526a8ea74cd1215ca343ee5e2829d90a958611afb09559a04146c12cca99788558a3d92f5))))
(br 84
(br 130
(k 6 9 0x4593a8dcf4274fa5089d5cc941c5aa2c5114e8b10e24ec4656544ef0d11b19a3e93a2947d8dd25622e4d52748ec6e424346493a7149437a8e64b56a2f5)
(br 100
(k 6 7 0x50b5446e2a3e49d928f93edaaad21e30df63567a23a85234ad51847a148eb5447a9a46e3a949f562f5)
(k 7 10 0x494d545492be4355422b5f30d13a355211214c5aaa33351af506693af3928cd2c4d50cd6abe61a3346aac45c9f23346b619624c458d44a8ab7216a944262d59e8f346cd59099a8d7ac3c27b1b2b62a8688d1764091af97a8b949438cf4ad12556be40e33d8dc548d8a3adc349788d5189d58bd5aafb)))
(br 70
(br 122
(k 7 12 0x2430f0fb409a335207510c97d8a324ced3cc3ed46c947a1a2ce1566286c8c51a6281b244852a2555b79a070f41491a0651bedaabb1f24c592215512627dbb61a21b5126a30d0451cc5216aab448e1a22ac328290b561e25eed355f65060ab9)
(k 7 12 0x7fbb411ecd5d95af90ad81889344ad7f8ff3341933d44b54d130428daaad7cc7c3fc51b5576414c120a7687ca224451564a25aabb9e8ed12f055c8a32e44f6464988f51aeda23e4b909395d46ff22a4d5fe5cbb41f29acf5164c41553164c4546d556bec6887708728df6d15d8d5041a762226a7fc44ef055c84e5fe8abec4b946d50344ae8509728e62d5afbe55b0d))
(br 147
(br 125
(br 118
(k 6 9 0xc94e4971925525a418550d624b472bdccf22246abd4ad64a8c429354e5055c9391433d4855a59d392423fe7b6b5d9214f486d25314e5632314a355225098235562569254157303)
(k 7 10 0x2e4585ff2d1864f5931b14646d92ad0f2598b951962568c92c458a867ad518607958cf4ad6ac342cc9eaec3dab697a06b13c92f2373d13d6aaecc11aaad236948636aac592f50891564a8685094a4eacc50aecc112a15542b19e8324792756351505eb05))
(k 7 12 0x4461e354c981844a74bb11244656b311e20d3ac111e6aa84b90d532576598956094d4844ea0d7206d52b04bb509560b2513a3c8c31ab2d162568d15dc8d42176a13049cac44989596883608588635ca74971722e4cd1f5627988cac5984e92e3cc45721e5827782c344ea5a27aa0a74b917627b213cb561e282b9106c10714e921434f2b18282c4b36ac3c478b13ec1592f5))
(br 56
(k 7 11 0xd556972f51ab0d23e172ed355ea86cb41624ab561a2e4c3172588819e576d57ac3c1e55a869862e481ab42628b56c5456c3440d625dbd5aa3444192eb9176f50d55c92120751568b95d9e5dafb1720fb4293ab11572c2974eae5ea304b92723d50ab186c1441446df6ed4a824d331db313ed0ab111e59d3d6aaedea21e85454fb1ea7db555ac9)
(k 7 11 0x2b4b10b3b55ea162d5869e46091e2cd3a5c8599629d28e95a46334de41ae5ea304959eab186c14449ea6887aa74ed0f2d55984a912d55d8d53b476b445dbd5720f2d117635606f558858b5458a1481a7476a1a246ff43e2a819e55afb1da354ed7d89d8284ec151f1123567afb4a8d54248a93a455aafb56858c6c304b142a3c5da7a1e48558b55eac9)))))))
(br 127
(br 147
(br 125
(k 7 11 0x954067a4f4b96a8d32655a14d56b4e422c4d30b169ab5a3150a68bb42856d2cea2967552c6469c55a20d343a9b1990bb43bac2162d38c82b6c352c04b0ae66b0529a4a89d3060a2e41d48741932ad768bb2e4508f269ab5aa0994153a831192b6c2214d5414991aa3a9fe867913b499619ab4d630d)
(br 104
(k 7 11 0x52c7515099768b12ecc150c3480a3a8a8419327930e1b0f02e5e6ed3345694a66c751a1621e6855d95aed5084ea9476ae4275daad15a434ed428ed4eac45294d5c95a1523f9d48558b35071904aa2aed5c83f93b1d1067990a3ccf24ebb55af104e9749510d47dda7956856c5479a3eed13a42c3562d3)
(br 118
(k 7 11 0x58890a0d5ac91e65c8f356bc456b4c0ea830ea790c33ca869a7981874b50d359a2ecb129aa1828828a179ac43352a50aec454d52f8a550ab6431915a2b46a90a4d95a79305424a4a695a58a0c91a42244f2a18c94d2e48caa29cac446942c182882ac4508c1286e23aab5a70d)
(k 7 12 0xc91e681bc44555ad319a82c042b5e216245642ad6990522aad80879142b10798787991ab61a9908e9e6a50f352b349c8aa8719ea74304ee8d9a8a512611cfe8d07d529e44ea0c49a865705809151e22a542d50852363a4850647543050b24a91a4850608e7919d420b28fa0ca154b36322a48c8b982a748c8c146416552609de0a8d105548ce60a861ac3))))
(br 67
(br 86
(k 7 11 0x3cc22e2a68d0c8acd410681b24235f323a1915264d1182ed9ac7c3b41833576a36470d22202aa84c67f25b473462a0b1a3cb48ac8e1a07f0cf478aa8c428590b3478a98c454853185747d468d20e6afb11a648b132451a0e12117233cca3768a110a8d20da319)
(k 7 12 0x143191a6d11038cc1468bb50d143508d5142ed4d84568ed37d8414fb38d0c7dcd49b13a429aa4a8954db4e1a3ecd3688d30c14a9ab093b469b4632b1192788a5336022468d8690d19af168868a346898c294d544a8df60cd46b4632bb))
(br 59
(br 86
(k 7 10 0x264f2469e22651564c043449987c34649da214831e4cd68c6491a5a48e2a6883ecb61a454d5548691543394a2aa342662a429e66a4550d2a44452a51885454f335a3bec768993447d80935485f61e4fb3b61ad3)
(k 6 9 0xfb404469066488366c647da324663a4650d6a99a14b014360aa90c94e8554352a20b0120b1952b048690d878cd354949e6ed4363226acd0f38cbb5e24d47d15246b0c5493a66a07190c176c360ab9))
(br 51
(br 163
(k 7 10 0x18ced30c454ed8191580b2447d9a6a8b111f76ae66af11723b61b0515a8299a30cd186c3c5d95a15b3527a6895a634a864a24ad4345c91556cd54682bec829da345623eced23ad1141354ed8fc855ad3)
(br 143
(k 6 9 0x66cd57258bc4c926a86894ac4cd818b979c644351a648f943466b46a22e4d10ed4495a68a366a15a8d23a68a6a86ac44694594a9acd8cc8c1db0d3455a34494c3562d3)
(k 7 11 0x3255b153345d9870520a26ca1ab4d18788d20a58a6cd19184d9a2b12763549521646ad69c34648de6988b22b091834ee130d3b4509a6d158894c6c355725895b0f21b3b9e8950c6791aa2ecc62949521652a10d15c8d15da359a33484a1b3b27250e6a86c8e0b19)))
(k 7 10 0x669631d14a3c48ab24d35699a242b982c046a9da56876ae4ad7884c8d55064276ab456962d169c7c6a896c555a2ecb1082a262ab922228c389e62aad9a9291623c9a71568bec4d8a1a648d1e55a13ab126acd23490a6a79688d103cac65a1e66aad7d8a1cacfb3b60b0d)))))
(br 106
(br 147
(k 7 13 0x935cc1490bcc819e61670505c94a772b642f392879a3a2c60b031764b856d04f22b5a7217aa1a7d0ad788f1167053ce4a2b61a242589669d26aa0941909e459b4dea991e2818d386a5efb09382879c94285e33d4ac4b46750c34823c52b22282c0d1240d2143632c3)
(br 75
(br 84
(k 4 6 0x12120a2eb0c40cf335a0ab919a1c5869d)
(k 7 12 0x10d0f2459f68492f3eab44ca12bb22279a0a485052572f84ae44e92a265095d95a0c33cc0c849f72f5ccd44950d25a90bd4f2848c32847da4a175ea9d5992121a909e44cb355a2424961a30c7abee6a7912986a6b095c9fc224fb434908f396bd57643430e1a1174190bd5720d645c0c931e27ca427abcd5a8d1765c8b9499664d5211f64853584ace5e4d5217987f24c4a99a90c7d8719))
(br 59
(k 7 11 0x1ad0540c95132488d33e9fc1fe127aa0ab9242434f2829094aaec3c8a91fe4681854d34c94990324d722a4fb465761f64ccd4929927f2131959cbc5d952698cd2e4b32ec9a91a69d9dea8cbcc50cd33e87d2cd32868b919a335e282acc4360aa920ad3928698f94a576569e45da55f747)
(k 7 13 0x66accb12b4b9172619c4434f55c95a8d10d58b4c7996266c647d92119af998a4a20a951a67d0d32edf671172388b36999e7a27a669a6b32e505172574483fbe47ca65251f30d1f2499a633bed5a15af941459a0661cd45c9868d15ad30cd5687d20d625c8b9b68b12b490ae68214f81ac4bb38866a06b9246bb46925106cd2c5526995deb47))))
(br 130
(br 134
(k 5 7 0x2cca384ec8e4eb14947a83f91ab92a65625a9a8c149cae4ec3)
(br 122
(k 6 11 0x979dc7989aa66772716651d275881767a3891a1c5529761a744d9a659867589871b099598598fb4713327588a961bc438a4e49d2508d4ba4f217981fc714e89346a5d86b9)
(k 7 10 0x81aecb32e459d1c5d9525cc8c949e24e84ec9d6626d275cbcc274b93f83e9129d548c10fa1f6562836f44a74608834eae44ad3af193b0c7893a46df203fdbe567888d5ca5c2428d5c9e216647a9e44cd43f87d23d272b4ec9d8701)))
(br 121
(br 122
(k 6 9 0xbb1352829aa357619a7958c9c2a4ee2352e162d1938b1099346822666a37046d9e6aa0a5ede9d24254a3293a9a58866a4e7904752a5e6a18668cd456d6790d051ab9)
(k 7 11 0x9a935689f21f2954451d1722e5a33578b34264c36695a09546c4449e42a514a2551b355c9e3151e2058a428b5ca962b191a65c93513aa97891915a484cd4eaa52e444a507988ae45687b15a5c9a34125c9a9a27966a742651156848622ad4ebc64f25))
(br 124
(k 7 10 0x7dca51d11578ab42cd1230d2a3c55a808c316c1fe6ab368b341623454f3ecaf4716656952669de36f50796095251c3ec42a2a79a39f5624d44b88abee8e264d1919e4429f6b1568f52b426a79589430ff3556966d1152c3668ad1dc3b92f091431dcf525a98ab68efb30d2b0d)
(k 6 8 0x4ba946889d2a447a960278b34528a1232f16694725deb1d2468d87d48de242492bc63a246f18a88ec6c5d96249d5a4f4b18ebc5eac9))))))))
(br 89
(br 131
(br 133
(br 100
(br 120
(k 6 8 0x3b4a48b58a9daad15a2c50533506f520a0fea596c045b4fa5e9314a5ea5244ccc62a09125c9652d3b51c5e5a1468acc5da95)
(br 141
(k 6 10 0x30ca512ab514a5ac747aa2aad0692464abd24a24498c54854abb442b341eb59416929087aa0b4910b014963a4c5251318aa55da2024aa159a6f1577aa0a7697a4c48e97a56d262a214a34859a83)
(k 7 12 0x2547d23e8ba4a2565af513109151c652d4aa4aed131455ea4047d8293b45c99202464e2b58e9da3064a0e28092b053348cbb44164e8a9274e5018ebd45a8fa7699b2540d4c5084550538ad4cd8c83898296871284fa30d225ec1466a5b154a860af48bb364a24b4905d2665a66a55eb29)))
(br 75
(k 7 11 0xb9126b52c478a1a3c438ae65aed162262f1494b976b3420a7bad4cd948b5335e21332d19a4a90af78683dd6a715c8769e239243414eb0c484b927480972933b60a274162ad41a4a4452b0d2e65a1e52d434ad4043cae49692d2e8b58892d76a55e2bd)
(br 65
(br 120
(k 6 9 0x12110b05098a5aa376b4449e82a2a621c49d28e5a28c86a0ab59daf444494c1521345e610b3358842cfdda1f4d11a2a30f24ea157acd)
(k 7 12 0x15acd1dac11ee6684760288d147b99b29798a34a49d0991c4d10d2c10573c8c2125a29e4e311a5c357a3d51b11796ae4475830d76ad4274b510aa533586435150859988568b356210af7172295461cd3a42b44cd76c643893a2850a2d421a9521a8527b0c92bb5824a52124a5a9daa30b186a4285668a34a4389621fc796090b0d19a9d14638ae57b05))
(br 55
(k 7 9 0x434f5182ed10acd1da30c4fd72ed978d12e4eda5851a04444ed51a541ca159ab51da619212e4888a3215da9566bc44fd1e389494e89fa850a21427573412029292a5c8958693d82485252e440a8c80a159b05)
(k 7 12 0x5ca94668a5c957a454cd6191c668715e8cd17a12b176698466b0cd123bc42c59a5287121b25182b9768cd2e42e5626134466b0c8d902788c11fd72ed23a842f4222794a90219d0acd0672c94f7986742c1419cb2173052951123a9699a8179842c04711e288a557a105479d48712d79a04334ce8576d7c4750252a223c41e52a38c357a262f10e260c34b976d2c8eb5)))))
(br 140
(br 118
(br 92
(k 7 12 0x12f291295abdc38c144166652cf1252cd9f882ccc5a9e24a59b3fb884b98c75133339ee8da7f059c92519a7bca61f5319a3554225430a725d939b6a056a50ca98ea94c3c58ce69225da32f09ea0a66cfc1d471356972d4cee2584d5494669061d4811c56a4bdb40df2d66d5c4ba46c6294b512e5ad5c919cc5c4a56a4b92f5d9398b897c95a2f3)
(br 74
(br 139
(k 6 7 0x2d4a111e4fd096ab24478a16ab34a59424b86acb59a2a68f19a9eca4d564d5c5089fa72f166815ea68f0853367e99ca59291)
(k 7 10 0x4449988f1c421a8699a16921c4cd0b6afa167f2908525d4394bcc4e842b24bb3342eccd215936d94885334bb6a864a3c324e240899ad67350ca42c52e5b4cd648cd50b56932f07ba15423cc39a3c855a9334b8750b65a92e21543296682167e2c5152451f0521e66a2a1025087f48a1450922cd9fca59353))
(br 146
(k 6 8 0x912859a5908561992810a15d8a166c5c508a5275861f5920e66aa859b4909d4b851a945199a9d418ad1ee8533542d1)
(k 7 12 0x13a5290ad12b422ecd5892e1aab1649f464a2461886b0c52d2f5da056a2d529103532a22167ed564899a7285689174749eca52f284b113ad110a4e897a042aca56ac316aa987d2d6524b48722eb11819fa5b2f6ab26927107ba0a715a9054e886a52f74150a10b43345e64a458b5452b462e83))))
(br 106
(br 92
(k 7 11 0x11112b1722e1fc972d67a5d1625152a5c60a52c90c54b525c5a92ebba696b1764b96b119e9f44a427a2b2f1114b9771796890c54bba69b412e379f76b58899a5b4b12e5dac62e4cc4f828a1a97650fa5acf45b4f21f4b59e8fb45d635188c344152f0fe998971fec71737820c9b5a9e437a54319f622cd)
(br 74
(k 7 12 0x14d19a8bc34949e68b812f45b1c5e236d066ccd2530e52066cb53d1f677330cd9dc94c3888c12e252a22cd066c452ebb25a2167ac98bd5ca6992425e624c46cfac98296b294c91870d14a64b365219a64ccc4ed5366c94208fafb25a8687966b0e224f)
(br 146
(k 6 8 0x1f49d334529824459a6d27e3c9173ce7a45e5e0bb9fc747d82a049e8813065e82864a859b4922e19aa12b4508ad2752e649f65f21)
(k 7 11 0x9d2d456b246096a4bc5453f3eac49fc15926d1861f5924bd055aa048296a25d630d16a4e89d2d67a4f5124855a2c4b52b61a3344299b0527a669e70308520458a0a6d64c5c609624459b0db6a0c7d92e5a8c111758b34de2247d408b107d8bbc4b5528589f5920ad0aa7d9db2482a3a25cfa25cf14eb0c3256a4a4c961b3506174b113c5896abb1821756a475054eb0c13d1582b24e349))))
(br 100
(k 7 11 0x4951709592b342d4da13cf7244fa245013dd9b0522a45d9a20266a14928f780a943dce2b58e8668913ec941f50a5ac047116a2d4fa8a87d48a560a2031d1155ac1503530da3e90a8a8c31f52266c6c368912142467f5d3e842a0d252554a1053e892d4c6b8e9c56a4945260a23e4a7d1174949188a559b29)
(k 7 13 0x254c1042cccde2e62ecd14a3dc4ea527ba1a4047140ad441a02cd10aa58e810aa9a5dee952944a81767a7bd5ce2b514a428854ab36221829516a4ea4c2e96a4e99b1116a4e92248499d250aa582b0c22278b455a2e4f113a8f9eec323ad15282e92624b531a2a9c05031d27a7b9765c9a2a51a245e5a5064b115a8b522252b0e0af3))))
(br 77
(br 121
(k 6 9 0x12566b54408cd948cd3b5730f14205b5da05322ec5b2e5da0fecd12ac137c14444ed3351e19a795c87117276d0449c15aab504956b3f5d83f9bc5c92b0f5e837c94494b988ad42235f95bb59af1)
(br 100
(br 169
(br 118
(k 6 7 0x454b141494894c3e3a414cd8ad244e5318d9494c62a334388f1546930f94a544a97a60895336a325)
(k 7 11 0x10945424af13e87d4949566ca44a8954062a1f6956a87d2b4cd2f64b11102525256a880d0466ad6be1825ad244097a66c961f1d27a5a97a23a8799af50856aa848ea2a5e96a71a48fb2d45a8f1429227d2362d5e2bd4a842a648e87d09387a167ab5808b55b45ac742547fa8a5648478a547fb6895489f41bc67978d53fb348daf64b05))
(br 151
(k 7 10 0xcd92bb4214b549c145a97a414f5a487d334bd1053ed7416afb3e99b5192892af4cd0fa5e88149c142a2fb38bb52b2927a57662425154455a25aa5c74f524305a4879335051da8887d82d2c574fafb0fa40db44c92182c9e4a2123064a909058893c6690a39cad2ad5)
(k 7 9 0x1ea80d7cfb24a9e9f7050634aa4aed073509ea414e21da2f583053364a20476d7d0f27a24a7d8297a20438d45dafb4aca4889da828829db5f1da4560afba4894bb5050cd94a0b114a82db3f829db4b20a76bee4ad5)))
(br 106
(k 7 12 0x8acbc66bb4508bb4c92524abd12a23b4b12699d4cb6d1e4ac12665ca4acd37c14494ed66bc44a87f588c124a4357279888a1768b916d2e61a21b5192b060a0494f24f215261cd6d99b048893f4164a20a952e6527fa98f50f3091761e482a54bd60c9425582494ad2e4f31197bec569055088752d051da88cbc998d753388a290560d4c5091138cbe4a2528290d889e572b5)
(k 7 11 0x24a0e29586ad45c93316b3d4abc44c9821bd9a0c110da29c6a652926b51253f851e1a89609bd7b052a6669824ad0f0829c4fe42c6ccd78866983491055d99b252e54230460a64a108786905a99c4308bb388f142a5447ae56aed))))
(br 147
(br 121
(br 120
(k 6 9 0x4156a0d6716a8d54153ac30b92562a4f53a4167e2b5012565abd129444fe20d016196a2050514d414fea54464acd25a2964ad1)
(k 7 10 0x12922268a74388cd7ab54455aaa10cd409aa1c572968d11a2811a29d2e492b55ea3444ec94b988c3c4c9294085ed042068b1d8092d05dd2c9d296818ec042ee967bc44e2b51ea388b530d2a334810bd4c96a1c5869d80852b3454d9a8112a102916687f122715ea74156421fea2d59289d494a09f42eb0c2958624c2d8ce815a860a4cde551267b9c57305))
(br 130
(br 97
(k 7 12 0x9d254851425c92a42974274c1999bc999011aab912e95a9c44a524a80933122f74ab245089d5c8c14a8b92849512a8510a3052a6fac8b53544e90627602275724ab044aa1526243012e4952154a2544ac9501649542546b1824ecccde0f24eccc4aaa6f7888c112e48a749513a428cebd4985712695b542452b2ba559271)
(k 7 12 0xc9505116ac954317a1c52e50855648c94c86ac94b90b92a8e333378952e4c92f5f7210b5808c90f164c064a3ec5ea74274c992a54c15145ebc418d724a91138b56561c4fb252aca22d52c288ab2bd86cec5c8a8a6666c948699a25cfa5aae5aa0fa9996a9509d378715ac041bc973eae49992e404c13786f3f93338c957a1ea951325ac0438a663f9514063a1fd9a4cc38a4c6a9fcfa5ec959353))
(br 106
(k 7 10 0x54e4b0f172fb1412a69d9fe4ac912590a5b15066d25422430f5c87107d5e99a957884bd72fb13d4b4cd4ab25ea2a69dc3c9eab2fb86ca4618306774130d925a852d6b0d38a4b1d09525ab911f5ec961e19b257881f4959dc95924bd6b11)
(k 6 8 0x1010c186c3c808e2b50f77a90f9285aa0602292f5948f71fe36c90fe978b98790d2756a1c44ce1a9522ab97885e99b0f2d48697266bc58609392d4d290336769592bc59311))))
(br 63
(br 168
(br 106
(k 7 12 0x111324f114a5c888bc450c14fb250ad254b936905444fafb12a3e94254cf338bb4949053c4c9192609726f928b93261221b297d8b12e4a10c992a52969c5da4244bd73253b41732f9289594bec252958b8951f64a8489576b24948cd92bc4738304a9cc4492ac91124ab341e61e4bd1796ae4de2227910d444f2fb4144464a25652f1262a48714ab24fb6d27a90878a0a892864a4847d3b57341)
(k 7 11 0xcd12ac114a7a90124b116684459a7d8286884a5a2a54464acd78bcc669a24952b45d723cc6897297878b90ea7ab4441b05f612a7112556b44cd07539b04b95082864acd21a50b060a29495a548b881142f392b342b64a4a52552b45e2ed1da6688ea2ef5414255da82ce636334a50fb4960a07d1bdf6496a67176a54f59488ba0a1c44c5258bcadda9524a3d4228fb258b85576ab5e2c9))
(k 7 11 0xb92b50f10f848f568bcc1e62244452a22445730f84b5479895102399ab490c64fe52b950bb4202bd063144715e9aab98894a3cc60972a176c14505aa4a45692ad58485092f4aca4a4b54a491522b294ad4ddac9))
(br 130
(k 6 8 0x29641af499088ae5aa4457ab50974a8b52744ba5622c30c38697217a215870d2e56a16a39922b950bb46a84ab0cb517a7d9e8216368aa569222b5346e02c9)
(k 7 12 0xd5176ed10921281187116aa5c798bd88817a5c9e5871122225c79a3c25aa1aa5c976a176c3c97886a572d14b86af62229640c7425abba584aaecbd9e9ee5cc45e64a54b4bc1e573116a897ae44a5769510e445ee978bd2ed2b0f1aa5c8d52e5e74b76ad48a880ad63a54d1b2920912da56aa2548aa86bf2976949177291da9695b0925e968c31f67b110eda4c55aac9)))))))
(br 123
(br 125
(br 118
(br 105
(k 7 10 0x95c350f6088f43e23532929292b222524959cd4cce4a5250a4a4a7710a5fb5cfc4e52531cad4717222409251c45b5494297c959487312a3898c5b1a25f4e88cdac444996898c87a228cd4c87a3288ad42326898eb6466d6444a492b0fa996d1f2f)
(k 6 9 0x142c11a264ab45690597838af64a10a5aaf442b44215eac98dcd41571ba38b597a6c4e63615a7529499a925090685688a34bc5a92a5054d12b5342c6d9319))
(br 130
(k 7 10 0x28ebd24ec3136649a68bc44939174ac92a1b27bfb044f51988893464c98ba3c49656222bd3262ea30b527556464c1265861c45292a3e9fc448fe1228f368fb19648465ea23e7ac969888cf426e23012e44d4e2698ab4dc957b2f13a3d49cc356223293b044890d9384ad4e3285618912332b25648cf5922148092a3e8ee3187738c9c42a6d7b1b)
(k 7 10 0xb116a56cd468982494339468dcd4e269af44c98214d8d89ec6e532723656cd43692a2b65f1964bd434d6a8683bc044050a893449512a4290da2885489c4868c1236436be4965e8555a6c6892f9ea024a49d9291786b4d7b11)))
(br 104
(br 105
(k 7 9 0x2b430495c961a26b0d8589493b250a2a1482215452d4fb0d88af48897a11e9d22e94895c5d0b4eaf64a2f460ad61af924a252c111f2f0854793b258785290a2963d4ec96162524ec96222f48bab447d0b11142c14961aed)
(br 90
(k 7 9 0x42c868851f6021e64a28a851f4e3110a5c5e4a52e1a4b48dc94a5c345198223c9d97cd4c621e8f0ad6690b1b4353626aa1a0c154a521a6941c9616f923e8493d4d6222965542c87a97092165164f119292d2374123e0eb4193c448fcd602204a521e93c4488cb632f3)
(k 7 10 0x3cc7cab43cc3faf4ad929ea970cd41888b3586445e611b50e168b88da15e6830ea0919cc350a9776c6430442dea991071161885ab45690a9ac35f226a1072588b35e61e7351119aa1a4464a795e92b42d1b030c968e10e4cc9617430853353a2969d8cbcc4ae5e1731979a5c948a53d4858d89ec6e1a3cd174352992a85db0f)))
(br 122
(br 100
(k 7 10 0x42c4ab4c23c9516a5f6990b9ca8c85a2e34d1e22e8fcbd56ad1da45d5a134b521e9516a4ab4d022a70f14387c2c84a0a23b0fa9a16d3479334bc5ac9c55c10a7f26cbeb71747d56c1135769351da91135465db2b82824692ada573549e2e4d42f9354b45f16a8f87d26171b)
(k 7 11 0xad2324d48bc761ec111e6984ca0c496fe5062e4bd254e96aab60c1485a32828419564b9255a8ab2050d50c2d322322761f0b1530c63fc6d1f8789d206331d236a189d46d260f2959ac1582c316a4654246445d568f668495570b10a42cab9cc3c5c92b5a91746c4d68f255590b2174326a8bcad070560840cbc2aca4d4e1e2864ec8525828a4c961654d0b86b05a6ed))
(br 134
(br 105
(k 7 10 0x16b051174a83ec456af912b92917568224953096b3560925085389453ead413938a447db1a971788af410b45d0a8fad6222d5462235506988ad55a10f4aea7552568b917495130515342c92c5c92a872942a8423ce2408692847142ad582ed)
(br 94
(k 7 10 0x22317494929358bc3c2168ba8c8bab511968266871122ea1a56a382a5c829178883b9c4896088ba132d5683051bafbb52d8faac2660218c4ca6e2212742cf2956089a9db1b10ac104dc7d43a5c44e2b5)
(k 7 12 0x5aa2247c142b62e21511286888d2ad5abe42149545c14334ab49b4ae96b57c84ad2a9909e1034795ad60a154852ac42a8420c94a850b051433084dc3d0a50e96b576b0466a0a5a848c1420cab889da82c6636274b54c876d0c4ac648d8a1a1c148cad582c3)))
(br 130
(k 7 11 0x69af48db24f30d34e92b6491b5ea649294724e49e33538892b156bd17a8509b42b36364f464c64559729b27a4da33430a54da6a8ccae5e49d1b14528a60d664e4da329acade6b52862765e8d91b2d49d09122556bd609352a6295112e6872719a93c6de6c3)
(br 121
(k 6 10 0xc6bd0814452ecd12523f3526c4d63f2d5e8c366aad1908fd051117a56881514c195c764e49d1f4ae6a14166c6cb91358faad362560c3458fcd632b5)
(k 7 10 0x214cd2f4b555cbc2f52b93c6c24e8cad582c3132528ab2a655cd56a2ad9a61896d4c66b24b51679a89acbe4a618715aaac2d5562d6a6d35ec4412f42aad7a2ad9a0cd8db24d33e8bd4c98647426682afc6ca3a5e274ab9a92f9598c21eafb363617b1155a6c88b4d6af9)))))))
(br 139
(br 122
(br 140
(br 121
(k 5 7 0x4d490a946aaec5885f20c954084097c81a0ca68839aa55aac1090cd4da4e897c25dab9)
(br 106
(br 171
(k 6 7 0x18c9ac3c6088164a8c4197624e956485dcb4ed5cac4558634b8649735b87cbc378ab9a895648be9bd358683caee1ecd)
(k 7 10 0xbb2c4cd0e45892a4e8b125695608b1162b92557625458ae4588736b1e32566a3c3a8cd2c8ba3b437ac4aa2c68e9bc833247224a5c9bc5ca5c83102c9a092d49c82c9656a30c99386d4b8a12c50a668c121e7319327214cd1c90f12e5c99b630fa1855a66b268212f0912e66d46572f))
(k 7 9 0x973b42f9290ba814ab2421749254ab64ab4335da0a29d3c4cd618ab09fa529540a8c215023087d48a3d932525e8e92b103254be0a17c21461aba0c95589052c428d02b511ead0ba157a6975022b46d47a5592c1)))
(br 133
(br 146
(k 7 10 0x24e9d514c3132275f233502f319aab15a11ead5199ac90f3ac8f3528ab7c8ab17697768ab23ca333455cbc55c7d932d2364794f1da46ca4a6a8f64d9d2a544649735b978c966c3ca890f25cab1568f488bb25a8e93ac128c87a3e8305)
(br 96
(k 6 10 0x474b3864c9cbb238ab48cb42ce5dcb419c63b3cd43c99291a48589929198c3c798ab324b9978c951823e92ab15ac913a8358d045069f05)
(k 7 10 0x15aab23f2d414ad9730f08f204ba5250a4b52a1f4a2bb52d4c887a3cab56b244c885879e216a991e282a15860ab98a143c562ad6684c90a2152a911458ad3c519322163a10ab13c458c555b4964c6c2e59a0cd94d3c40a3b1f5a8cd1762ad9b1f96842b44b953c56d5619b5b4ecc61ef3)))
(br 147
(br 100
(k 7 11 0x25295156ad2be7d87d95d322ad5a5520a978ab0a099d9af15683fa04f151848d451f252a219ca3ad89554656545f624b412832f09a204f14aa8cfe131525256699c9fa5a1fea32f0de7da8caad510a3ed2a56896a55022ae9299c2b4ff2f5590f4acfb4791d262226925d1b4aba56956ab048aa3a24c7f2932f968a884898e932d4c59a4552f2b459cff3d7d8b087da8a460b1b)
(k 7 11 0x46c17c8325562c10996888f3464a1332d20acd8d895c3c27526a3bec51a5e8d9fc4361e28f25435f65f48dd1e0a5560be43f8932056a2d4ab4ae5a14b5387bcc1e679878b182847ad6b17d82c55650cb49092b98a830f28295a4b0515b4acbe51e4a4abc59a2ac95c149787921e4a4ac3ca0a56a3bed820a14acdf2d0794092f3fc3d0510228472958a3cb46da0bed72d5))
(br 154
(k 7 10 0x4bcb4c93c492957192918d91b3c435976d595c3c4bd3b928c9334b98d8ab26425d22a3125a0b06b61e3251622149978c6c92972c195c143c67e978f18d95b47c519624aaedaafb105608f112192d05aa3ecf1324649e295d346a90364a0a78c9546414c92b482992c125a64a1e7db565e354c91f696a0a649cc8292b64a1430cc9429aaf18d8cd4b466c3de67f)
(k 7 10 0xcd09d87974769f6829e224a958668bb2578a5592a311b3c592ad0f93b5f68288da5592192955db04509f6206879f72f649e23ec335032d41440b24668cd2aa8496a522564af1b68c920c14a81449432510f3ed0236ae682d5)))))
(br 104
(br 146
(k 7 10 0x11e51c644399aab25aa110e51b4c66869a8c9088f66c3ddaf114a0ff35668335e33514a4293a21c5d48c65da4652d19aab23696a861643c55c9c5c94b1988bcc52d6a0aaad2d428d6aa5968ad16751a7451a95e214625e8f968f328c2a94a8fa5ad616039a157a2156a791e2870594e85714a7f95a8da6f9)
(br 134
(k 7 12 0x21cb110e34d62830b57c83fbc4a2b4d7a464f115a3c50ad376a8c43876a14b59e8ed1a6bd1f2b551b043ecd35e9da34cb50711fd357888369af4272854d5e2ed5192d26afb15a42b4d623c59b1b0a2972bd7da3210afb47da711)
(br 125
(k 6 9 0x34c518d35a95b152367893d8a851bc4a2973119a91b1629ec54f11824f68a8fc45a6bd0ea46d2d3c66a2b452a8e320cf1130458c6ca4cbc1f49d2965a8c93514b3978a8da6ed)
(k 7 10 0x9aad41e6b59ac24a2a1e3cd1b25aa33356af908a99b277cbc456982519e2768222bd8a9e4768ed42ac44557a7694a20d6aa37cb4c9a8b51da1da669573579bc61625a78bb45ec25a71f0a51464ae122571196ad5e614a419a62acd356c2c4e89d3a8a120cf12750a27296a568352bcddb19))))
(br 134
(br 105
(k 7 12 0x47c565458faf4255da4460a4153d22458911829c49588599e9e955ec6c1848113185a3e717692b0ed389dd7aa30256b2f14457a2d4acbc40ea2b9c4615a9e2a32c5daad0c25ace24d5621f62252c87102a307d40c156ad50bd3b4d59e81c4815abb49296a56af4d55182fa146a9c5622f484b540cf4fb5be52a53c214919cbb44464a892560ac1)
(br 140
(k 6 9 0x48bec5ccaddaa305aa545aae5da11eb9668b5335871112b82b04414b13351e10288ae43eac5460c14a96266a3c722c5053343052a4e5115ca8e5616260d2eaed5)
(br 133
(k 6 7 0xf956b044495b2d0ed2f69e12abd568a7af44295acd8dbc42f636608bd11f251395ec6c284bd9cb069f05)
(br 147
(br 130
(k 7 10 0x2f45e87195c444e44a97311958a8a72715eb04a897a545395868e2f438cae22d52226a8cd30511488f13549ab051195a3c6aa22609393546354cee44a8c589826a98630455b3522214d5112c1037b052a5c9544991151c93a78933b9c57b1b)
(k 7 11 0x15127451b046a96a5589eb5511af89757e5652c304de23e96953344aac69f2d0952d5820fb5b52c98b35ab0f12a46cbb15a5a8914ab05f230424ce29ec6d7a154c117660a3cafa924c4a14acf4988fa5cac5aafb10a5a842c6c95c44ad4a88d92547b358619c4ad2a3899b1b28c46d0a46c794aab57af1))
(k 7 10 0x334829e2bd07cbed2a254bd82b047699a4b43cbc57aad096ac47da5ab9286da4b437a23055eb54608d5968a5b548dcae1e2d446d2a236955ab0c19e228daf42a8b12d66225a3cd2d72d57d8c311b236418f2a338af5e22ec1fe9f1117244b042acfb1c5223c45cb051195a3c9599a1dd7a4ad82a319a2b6775e8af8f247a4c444f141b0c6099a6395c6e0b35)))))
(br 140
(k 7 12 0xc90b960893444c90dac12ed1e1f45ca75470505a99c554a5461624aa3c5a8fa4a8b55ca8d761e2a369bb41727f2ed1f4a9621c9a65048293a6095c9e92a4e54d4f52d58c7c5a87d588b15c8394aaed1e12a4b95c9f92d5c8952e5867f2ec2c495768e45cd04544c19ccac21e969c42da5a953fa3ed3978a51255d9f49aab46498269a54969514fd2d76ae546d5)
(br 105
(br 86
(k 6 8 0x4953164c6c4c54658b541cd7a1e49d92898a7a8314697c95ab111452557a4c4956a92128c9592bc44bd3d88841ac662324f19086a96b313c52a1e2a32564aed)
(k 7 11 0x17b15163051da9928cc11da3c4f941452a252ad508a9e2955e85acbc8922a429f48da55da1f4b1222225f32f6acc40955ec543fc143fbb636236955184ac15822d4c92227ca0c19305a4a248a9f2a107f7c94782a55ab3d0775a851a943ead59220b1b0b79dce2305125747d7a1431b274f120a2ba3e993042ba524e9e2a3768889427d1473ecac3c90e5090528cfa772622a92f28cfa52a25ab25))
(br 154
(k 7 12 0x256b53b495b54244ed414eebd17a6a85ec446497b1b0a0a9622d59e8ed236bd3569246c9d14ad53b46aaf64a8910597a224c5aa17a64c4451d7a64c6cd59e9050c92f623290935e8bd3b5931b049af63692bc44c6224c5e2d595864bc43b5925ec6c78b5512951115a8bb829da16aed11f95af5461e4b116a0da7f4ae5a5ec44ed6aae412a7f28e4a46c5b4fed588898b551b8a8d52228ac6d7aad)
(br 147
(br 130
(k 6 8 0x17b1b3542f546609ab612722558217a6f51c3892a3eb25aa1c4831aaa1122a8a56373d11e2844897a713b8a50da912f51217664a3cd529aa3c6c46eb25cb065725)
(k 7 11 0x1f4ad64c949694b92b549898295898c6cc15e95a12b2b1564ea36bd0f146d921e55960ab64a12a08252a565b494c41f5921f4592554aa58ad97c94a38bdb594a305933d6abe4478bd9687f27a8f15a9887f529732d6a8c915a262952b4584ae499c57b59098a557a4c55ab10715e8569fc7164cf63715))
(k 6 7 0x9578b24f904ec9583051722543c52b25568a12e4ad60bb476a7a988ed92895284b922292ab6da0fb252e682d5))))))))
(br 147
(br 121
(k 6 12 0xa54d5113c4b90a58ec64478b5335565c8793353a13b35295e3250589e4b5669a223c23c5db09e4d116a4ab05022d45ab04d1558b50fa92b344764ad14e89519b256a8cd1ab5127468b0572f5)
(br 71
(k 7 11 0x92b2433466b0e03110f52d58288886b058626a52b442d61a4d4c97ab05119d85ac0449bd65ef9132304bb5a844a5693618c32d461c961a16ac1495eb050ad1e298a55f24ec2c526fb474306bef918269976304792d5270586897a647da55250deb97ab544bd2516792c16022c492c145a9a264cbdeb0b)
(br 151
(k 7 10 0x17a455f216ac10ee99828bd22a96be426643252227cb46b62746893aad0bd619a22e56ac10ad5593a99b3c042d5f26487cad425a5d4eb45821a70513af907955b25322b6990d3adacf256abd4305ea095208b5274d398be5aafb)
(br 51
(k 7 10 0x1eb0b1924e97a869eb0501eac955c9616192ab3c50d21655b45f2ad0b95e85ec96b22f4c382856aacb92759a19af968c442adea3d6168890134442d56f50c39ec35f22e49d0b5559254e972f516a61c360ac10997c849a8f4f82941264a9c95ea1f35f4edf6d5)
(k 6 8 0x7ac2cf90d17cab4162d368c44698997ab547c8c14060a5c8f94161a132f918269c14242d34cbd5aa4444c982192997a869b54c186c16a743)))))
(br 75
(br 121
(k 6 8 0xcd09ad04c64d59a9d23e256868c8fed51aab905dd9c88d0e4a1564e973358f9112d43a95a428b14ebb632d1)
(k 7 10 0x1013445e9e5090ed68a7495861a75127a897a75a225eb51dad1388bd3d616990f11db0d5e896ad525424f53c59221a55d0c55cbc1fd571125eed68ab412a4264a5ccd65e21357038d1e1343868c34ad3b12b434bc8498630d252e6821f695494b9979fdea0ed86d5c929439aa565c8bb177357dcbe32d5))
(br 67
(br 125
(k 6 10 0x23c569eb2f28f1b09aa1a789a7478d92946e5eed15a4ee3e5d85eaacd327a56c6e8f1125e17a718f92f5d8bb8c88d93d3d52512b1997d9cfe51da6d5)
(br 104
(k 7 10 0xc115a6082b556bd92c2c558ab28f0da185ac7cf5435824065ef910d3d582978304ad55c2cf192bb42d6521e4d32d51e2f4334eaad2d5571119a7690624a8cc456a24acd0f2f5232b5408ad23eb524a5263ecd558ed49492c7de2f3)
(br 122
(br 179
(k 7 11 0x3242c92ac119af30c134e1642cc9a9a3c609531356a51c6091f4376aac5a82faacb5768ab284b56195713276a4592142c32d42d51e2850aed6684c84d5ac145abe46093d42bb5a71b24a6191b82a16f124a494f247cbb8c92515392d04fe12a929fda6d5)
(k 7 11 0x1da798929e5aabb060c96b2214ad66c2c3b8649dd323255a12a816081de4ad36ad1c0d38da1469a64c14088dbe4ed8687c992b5182ed5584be825052f76c64429f2424ed60b4dab5b1e2618c11871b7c8a399261c6cc176856b3423cc2c1858631259e9fdaa3348f2ac318613fb55e71f))
(k 7 11 0x8d925a1c145a98626a61a54b560860c24b556be434cf917669d6484a4b35ab93507916abb38d0e8ed50224c2c18f9863543896a50b051b1aa40d825dd0e8eed19a2d4304ad92a6aab3c57a2d4ab4345a99a86c6df21a69ead44956a8f0bd3ba6461835cf56ac182864986176c9a9a3c5a8b530e0a2168cad59b1b18647c454bd389a7675aaae2301))))
(br 59
(br 163
(k 7 12 0x2030b34c435015e9013d5a71b0c93e932769a343092b24bd2d6027a9f72f099928979a6fb88856c0455856aae5ef5649110c186d0d2f46df234c9acbc52cb99a8f9a1c3469bd5aa79076af6861a6990699350a5593a5cb0469b55ea0b54957b1b1a69930603050ab338f24e929688f534476a6c7a92580c2e363c45a9a2f95683b525a1bd5aacd)
(br 171
(k 6 9 0x1dac1354f31ea80a226a880cd525858f5799e476a32325351aa64c642149d4c8ab64c2dea344b5132c92f6032f1aa1aaf5769199789abd5e60b92ebd48c9ea3464a80a1468ab616cd)
(br 121
(k 6 10 0x22a792ec242a176b34334d5309dab91e2135495e29d214bb2e9252f4f53c9251761e2792ae3f351317a855906ed0f31192c2d9ad1)
(br 151
(k 7 10 0x3e44e976ed1259a8798cb54185f27685abe45abb59a09985a3cab6485f19b256a860bb4668fed55cbd41824cbd5f276b4422485132b55e855b442b48585ad4997c80e2b5829328f17a4296a66aad9301)
(k 7 9 0x1252e5ead5035636797d88cb360311078b4450956f59088d9aaf566bb46a8d38d8c135572544355774309964cd4d392864b4c4d51e60ad49980c145e8ed17a796899a2f44050acd8d8cd406220c95e89d215da5d1325e9e4325327ac142f63656b364b0b)))))
(br 163
(br 104
(k 6 10 0x3045299a49466c04fb5ec4466838d0cc186a52788f53ecb133636f907f5590d2ac7f495423d52569bb4474ed5899a4d499305ea484cd8084cc84793364b0b)
(br 122
(k 6 11 0x20a7c8a176b349a94920b2548b245250164b4c8592f6483249aab12a2689564c6da6990f96684bc9a588fe3caac4e616f164ab44a93a103390b24152126a15565cb044beda255a6d5)
(k 7 10 0x3e4ed17a69a5413669af6222f4d57c89b224ad76cbc26c41642895e84daf53233478bb55a3b44e56a76a4b056094f47c5caa27f6ac3434e222d5822f4cd0fa2ad7a66c4486be460933054d88dbe4274b95ec44929330544935494559e2bd09533557111322756a7dbe55b01)))
(k 7 10 0x22276cf48cac4f31a21da6abd5a6404d18ccbc809a23cd3621ad51722d5a2f38c9ac0cd47b24f980a4c27a957684abb5ea3b5116889ab349aae4588559733566b45e71f0c266842ac4cd8c8cd928215926883eb2692b108f2b4409e29964881275829512d4d5e63255a92b35ea15ac92f44b5256497a95096a4ac956b36030b)))))))))
(br 105
(br 104
(br 125
(br 94
(k 7 10 0x262798abfc7f8950a521506ed4362ec121e1fe94c3dda2b5e284cbc51dda3c42565290bb4b3893a6b674a88358c55fe21a78849a8e2a710a4c54f149a54a492a7727a51cae2149d49a0e2f1b0b69c51b2768e0f33525e0e2798ad1c484ce97a5c998ce97a1dfe16a8a93da29c44c4a2cf68e27526838b87308bdb48fd14ee9d17f8bc35ef11)
(k 6 9 0xb1434ad08ba0c869c5631122210f117f8850872765a86a8e2ef904ebd42d62f0d7c927242ff08388a1af70ea4288352c5ddac121a7a8f728cc1768c128c76a3d4ac3))
(br 143
(br 77
(k 6 9 0x434f3242485fe295eeed222588b1868b18e9273dde6b511b7985693255493c54b538ac43ccee454f133a55fe1e711223294348694d4d60252e229191179bfdeebd)
(k 7 13 0x26476bcc4aa8c798f51567922e79bdca376b04b50992764a12186b04455ff1b08aa6affadc4488bcc445e7253c8789db0b2864548a8999abc636ff1fe8093578bcd2a424f15185153b112224961b172b6055a2c45014ebcc1da50e6a73609590e3454d6224051179bfdeebd10b3fc7fbddda1c501254f708d4a82a94b117bbcd6a0957689552c9d868f))
(br 149
(k 6 10 0x1f3271e2444c17c8305f2952c6364343c50d9d9822756af9518bd09d3c57a5abe42757a5ac45e7171095a886ad5f243d0d769294357af7)
(k 7 11 0xa53b49792779ad4c312a5290d60849e3b5b055c9c878ec0429733266c143c356aff1254350f76886be4296323e4514ab11222a592bcd6af70f57690d182f524a58bcd6a4050d5e80ae718ead41113050f1d5a91b48422a853050f435ec04439625e95a2ad2720287485830d7f892a2286bb4869114a5e64a5feb525280838a032786af5ee9b))))
(br 125
(br 86
(br 139
(k 7 12 0x648f12629ec450d5ed1476ad45e993151452233d3c9ee1ed62d509d46dda6a8bd3561a325e22f46ab24c1192f13ba54434f26a81e5db1b07928caf0d28298a22d55e89d0f25192ad50fa4849552bc4519dd932510d4c63688830a8c52d3b88bddaa237210aa2d52534c35823fc3b5152bc6c28caf0d098bb4958dbc413d3cc468a4ab557a26292bc41aa551a676a32224f62a92c6d9283)
(k 7 12 0x1332526abd10d5ebdc5e96216a4457a479789a97b090ea26a839d841cd5924957b117bb545e8f24a8d593892af458cd68e4645ec450d7bbb4769114066a49e1a608ed12a49e2b216484d53147d468340496a228aa6a6712f88a3e4be429712f909434d60327131445213c94320278a431b4a94749d1f519dd7aff))
(k 7 12 0x236ed3e4c11156a8a51ee21c86bdd52d5618993fc9792d435fe2662ef90ff13d3bd1d270f9a3a1d178dbb476a1a7c8f910f0d7f93d2c4f9262ed12f76c7e2e0bf1713145ddb0d7bb556a3b4869f2d509586bfc929aa86852a0c52d252576c5c45d0d76bdd82a1))
(br 122
(k 7 11 0x30c24a4aa9443bb51ec10f98d8ed868f925e4392f4abb51eb501e64f217696a0b53b4994aa3d92ad1da47d2a568ed236f93cc8d91e86c156a2ad1d23ef312a4750d5abe44795686c1421455a1a90c9cf24852b4360a2ad0d43bb5829b042e1aed608c1435aa434869564190942c9aa1b4d2ad1ec13544d63e23c84b5656c9568157094150d7690d6ab0536f7)
(k 6 10 0x8fc743dd1f353cc3dd364748fc461a12b8e84d8be4b51f1f9abdde6b5156868994aa222124ca54518994252b1f7f87fc7c7f8a1bfe1a9b7baf42ad114d892c2d1e2f5217f87fc7c4d52b8ea3deec9))))
(br 97
(br 104
(br 131
(br 140
(k 7 9 0x23a28e230d097d34ba28c41a16161ac8f11e4ba8e3aa523a2562212e770a141a144051a475113791141a3d4acd125214cd508f321442bfd2a09d929c4a31423b906855487524af728c2751e51a5572234a13dc9292a12a6f20d9a8f24a4189c9dc8366a1412f1f3188d23e9779a8d4aed)
(br 120
(k 6 9 0x13a93548994a616f513246b348aa4a10a7d3d64222b0b51824a6b79c9d0b66a9424266bfe4e0ee5b1e62659a42a0e16bd10a4a51508554c965e4a48512f54a17151532551841c9d0b4959aed)
(k 7 12 0x25447902cd10247bb420c9547a942e483528994684ebd49538a5c27454b3441af435a963a17a2759b2717a52a3a8d08366aa6222227921b2712f3dc7d274e242aa486a524a52a5ca35db0f08ba8cbd8a9291531108546af61a12a5caec4994aa97a87909d28cc1214256aa71286532726221e1a8889510af70bea394a3421a28652f74291528f0d11b2951aa5dafb)))
(br 125
(k 7 13 0x25a8da8c4d4f98d842bde230d1320711de2ea30957f8952a91a3889abfc3891b1741a163645c42c35820e2f70f22550a8784ca55ee0aa994685d954a29068538cd622bd236099469529acbc28c85468995488514a51bc428d1aa99ac6e2ef5049d06bd4298220d1b23c48490ce52f93b061e2a4bd0835497b1b2365ca1a25f6d2f622a322246d2786b05eeed)
(br 143
(k 7 11 0x2e8b987891bdd463dd0f4c88710f76a1af760a3443582a112750d35264f34b8469529908ec050d46b04a391828e3aa53345183890a4bbfde6ed8c8bd19a7a9743d485cb59a9908d5eb042559a5ea8d567721a769016684ac6542474a11e42551a878787aa3428dda950ea284aa49c88c652a3d50146b35568f)
(k 7 9 0x157190334f246aed0e2ac791da529ac4950d76aee4f0f085466360e22ec74175db197989d2f51b17a993061e3044ac6c7abce2e3b4cd19af111a3b466c464f0f142295e2294cd8c90d21ef546c5d1f2b))))
(br 92
(br 131
(br 130
(br 71
(k 7 12 0x3cd073307d3b49d254aa388b51e22d54248d346a86f5a9c443cde9d868c1276432717699a720ea38a84832726f868379a4d52949d90c6413cba4e54a274a5908b5868a53b4f341845a949d434df0b037c84f23987aa4c43255174356a21b2724286bc53a025bee42671cd768d)
(br 65
(k 6 11 0x5ea42792744acfa3c51a13c4cd0b30a2d7a2c234ae33f1da435ff294456a28686d6d19111466cea1d5d3a7112e4691525e322f449a3552d511a938598b89d9089d12a4e89d469be1ac1)
(br 59
(k 6 8 0x2eca1a8c9990d93a8667090a368623542244951768d8696c2e8a13898249d0b12a48c35466f02ea850d8c967256a14364e28c718585d444ff2ce50a968697)
(k 7 11 0x1bc1c52e4864e5712d2332f46c3064327b8a4ca1aec4b8790bd3896c4ea1a6f08ba42792e8e297858a13ec354fa4ec8437c363222c931166f0fa22c7d5aa8c3a912d5549112425d13a499c4252a9508ff24e4225c37aa622d51293988bd74954850d9cb051a5f))))
(br 106
(br 140
(k 6 8 0x1118bcbc5d90d4ba54235762362a12e4fd0771106757f89520c5da362e505450bb46d343ccf5e721)
(k 7 13 0x49c4451a54cbcf710d4452e445211ef0d45447e2e223439089586a5c4aa1a90aed1a4ac4ac364f2d12f3b5110f327388499772f0ea9490625e3e23c834997721131ae906f712e5da551a11a41c84869da3b506f754c3c949432a622071b6a3612081a8a34a97a88692e445768d4a812f2946a4f0d1ea1072986aa5eefb))
(br 118
(k 7 10 0x18c495422048f5a9d487a32f32f43051a3d4b538887cf527818715e9e43ed0f4651e950a125245ad4e25e84a51afb46494ad4c186bdc252958c885953410989d61b195a8319532b1153eaf423cdf0d7886716b610f223d6b1f2e28c85f549bdf6a3)
(k 7 14 0x1014541762e25e5d485e6f5025b0b5091a518858da8d60a561a10b4794715081519ef0d5a847a3428e1622e7146cb45647146bedeb290973c64a1f61064bc7c6f8cc352a23285d944a8a99e9ef4d27aaea9a8b8832168f799751505dc662f2d05f29a949dc81519ef0d5ac4488a2e464a942e4a12a8f25a486321f5e27da8e2a3cc23f2d8bc2deaa5216878a9222929c5f61163c9c4216798a87d52a8de2bd))))
(br 125
(br 106
(k 7 11 0x19d2f12a26a5f97a5c28ca95e9114351912f28e334d21288af495c152eff095c961e147354ae2a112ff8687fd2d2f8c94182c9c25644a8e1a28c47d2c4d52d38cbe2252ca6a8d2f8c93946561232ff2331182896a8d0512d528792366b2f7ac5c4162e4457a8688d25a94c3445e5286aa5eaf7)
(k 7 12 0x3b50510d26af54152620a52c645a8a54153b359290d12f5aa0b3503cad69656cbb2069d82c6623170869da82a3e4e3b4bd4b886a0a435db1910d76bd5ee4549ca230d1052f4f2435053c5115acac5293a8911129488a760a41478c456b191022ea6a4b54a4d6361749d92bd62ea310d7f8ed21b059384e91b05127829db0d7b91911a5a88d4ac34868890ae8f20e4e4349d234838cc14106a58cbd62ec1))
(br 143
(k 7 12 0xee8f304a39aad42ad46bd22e43dda12b198888d11a951172352a7bad47bbb582232952f44b52a9706b1dc8bcd5021acc1768690573b8d68188ad54623cc125a508c1468832ec9722ec18ca5521045cee35a056aa31064b51250c94cb4eef76ac348791943cba11a4d63292c5d1e25452a5c529dab551820e2ea53b5824b52325a86c644b91a86bdc908f34b9237bc3daaf5)
(k 7 10 0x49c28c2bad4c12764f0d082c364f0f11e609e63c57a19ca33048f8284b8889dd6aa316a1de0ac105a92ea33b84ce0b2747b561a3543b5ea829113b44e89c906c186c164e8f87811b3541c148db5478a8c4696a78838ad44ea0c8d82a3c608a16a8d54b905354f34193d26b050799a8f13551b0f47bd62f2b))))
(br 125
(br 106
(k 7 12 0x4350f41c3bbdc9289a4a8f98f9ee3587ca2b4920a7cc944990e358777bc34aa11741e92f1414f92563dc993ba0f0d38c9c7aa1a8d0ff8290e0ed83a2eb5359074989740d178fc644388ca4aed4f5058390520af5117979511ea82cfe0f3d1294160f0d2a8214ba4990d24e0f0510d4f68e3b4f98fa1e3612f41d1b2ecf48bbd4ed20a8b8245db0794c35eea9)
(br 131
(k 7 10 0x1150955d8c921552f516a4692b0d093c862a11a49d329586bfc49852977214ace6177591829386842906b51ac9308cb052a2faedfe24e38ad446aed1f051828c8855d8853051a4c4f524a8c89fa565286aece21eb294950546c4a61af70737ba1552ed)
(k 7 12 0x1530543d271531722a7aa1a76d1c49ddb1f22e4f60a083a0c65da2b30586bdc2d5259387c87f9547182ad42425592a946494b192362e8f0bb829ea4348aa0a3e65a3de1b275aa64292ed434ee43490a4a86bb41dc9986c164e0a53691b1928f9e91a23633053d41c5192360b0d8b89e9194f51b053b449d2976c35eec1)))
(k 7 11 0x87023d0d609aa79c64335aaa98bcac0ba812ade650c3bc2d321f276c3411d8c9dd0aab6088d46491a1e23b0f7baa5aa4648d42c9699211aab20cac94b2d326161c464a54838cc5d1f1f21a406565d8d5214868ee7891ebb4685f1ac8320441a3c41bc44a9827889520e0b0d858c921e810813b4c90e7052f8f741a14126834690d3b4ea3b4e20f1416b65f1ee8342b555307))))
(br 104
(br 131
(br 118
(k 7 11 0x3cc8aa228c8951d57226698d1e1a455197fbec1ff2743cf22044aae65a2e45192f2e4ff79a56329728a3b8c1388f511ecd5c894c3c3ce525ccb43fde7194aa34358a942c3350b192f8853364a1f687a32465e7290f30e6858cbfd2aa111a1e72f3350d1e638c64ea099389e4389732f28e2a1532f3364a52c4ac79d7e5a8d0a30e317a581f455a4cbc2aa5a1c65f4b79c643cd4b8c8478ac2d2af1)
(k 7 12 0xcd038c351d7fad428a52cfa2be93a8b4b47c465a2052928a8f05f1c696ff8e88d11a4b52958ad45cc3dea21ef505ca361e095469ac3fd1a8f5ac4494bc59af31f60eea31c56a3ed1742e1a07186bedfe049ad4ee0ed154ac2de2bd))
(br 127
(k 6 9 0x26a8ac8d111355eb047882e4959abc59af30b5304e62d52649c939e2cd79a3c4064676847ad62210aed12a87af5820b580a1e78af4ed79a6c76847ad42a649cbe6abd88824e8590bb582fb)
(br 139
(k 7 11 0x46b3488ad478a1eed17a28c8f19a7a96b5142df2222ab3c442de2cd17255bd4475f28899a49495173417aa3c7889aa32b5889ade71f1ea30428e6b115e84a88a9f4b9172789561551a959ca8c4788d548958cc44524ee478f53888d5cb05dafb)
(k 7 10 0x3e47dbb4142a1a6c85a3ddb250ee2f4994d839af4a1bb5f6334ed47c447a8ab5e92b0bd4d91e31d0c97885a1beddac125a9299a24e951275090b1c4908e3273cc95da4743cc9c3c8b946cd492a5a2428e9dcf21e64eed7a83890aed111669da5ec9476972f54d824a8f43c74254ee78af449d1e5c855d249aa5a957c93578b3412a775588d5cbd63ef3))))
(br 92
(br 131
(br 118
(br 139
(k 5 8 0x3c438c6482a328d2d4a8a3285a8485a329726224e5a8f07d5194b49846a4d1efb)
(br 134
(k 6 9 0x8d4a9467504d9e4b17d98c51a1f292663050fa1c1428c49cf2634a5f64a632272a69832782bfc14b3c946758c852cf258ccde24960b0b)
(k 7 13 0x7da4c633cc498864785d4943ea3de7051f6a3047a52b53c50f414e6518879d5290b528553053d83a915afbc50f3ec3053615553053fd263fc9705ba18fa30543051fe2d92eafbc43c84bd5f339e536fb31cac4c62a4451521e7d9d65e0b61e4e30f1461aa5aa4a7197bee5249c92bc4136799293f94c3de703)))
(br 106
(k 7 10 0x232a19338698444632909f450cf34361240c82a4cf33ec3ca68e2908afc860a126399e72187a3421b194b4c246612465053ea5c498c62551a24c7f98c97c0d170b126e5253453666637fa2f0d3c8889fe6307d236565354786a4e0afb0733894340c93888712054b45496a9640e7b110ff446970d3c8289f44694154a3281102468fa5761b1182881223192228d26d9ab5)
(k 6 10 0x4dc147a917669173ec5191e7d82ac43c50f3e8a5235ea44410ba2a4a7d88bc59a294cd11a2951918ca92668d909f60a5047aa3287ca427f4b929179ec4488b343ec156af3)))
(br 125
(k 7 13 0x8c9eaa330414a1366723d1b0560911414a52d546ff25e7f9032324164a938b90d0a5d364f1915238a5623c9296a7113f92852cb4552d673638c9eb175188690387c9c959eb1760bb4a191e4ad03978a321b2722286a324364e630674992f3191951d3454a324ac9cc364f057f84456182c8c3b65e82c0c1adda868a995912434ed4b44792a3ed36321d4891da790df2d7aa8e2ed5)
(k 7 14 0x9abcc2366a86bb47a9aa798f3435db270415ea8f0eec100f35178c3546435823d47ac3d1f17769fe20a5ac9c97088c15233bc5c8b90520b2345cef0f2464790520b2345c8ba3e1ef56acac76895415821dac118327798f314d414b56ac35fe9b0b50cd2d54711305fe4d49296a235234662ef57983bc8c53633171194b8a326d6aff212495e62672d48c9099b198bbd5ab1f)))
(br 122
(k 7 10 0x143768a9bb64e8f0ed3b87755849be4c93b51ec1125254ed0cd256d676c9d1ef30fb2567da3d2a3ec40df2335923edda8f928ab1193892a8f79c5c255257695f3ed171e7219483890b4abb61a7888092943d054abccc911742d2aed47c1c20a41499285db5347842bb41434376c358224a5a92525a3cc9ddb4379894a1b050fb1f7039490f86bb440d924a482c95f6d542c3b5454a56a4860a87bce0e9b)
(k 7 12 0x3e56a52a0a465db170ff5aa0a0bf2b26d2576a6445df27f88ca1b2711f17828435253bc3c97a4a47c5ddac1018d2b0d7f8731268f43431926ff828496568ba8a7f9e210a793061a6324a0cf25454792c4953892560a4c58a7a4aa2a0f123ed72f9289b86c0ddb07))))))))
(br 123
(br 89
(br 71
(br 121
(br 100
(k 7 11 0x11912f5ac141c626244b109734922958cbb48c99a5249927a8cad60a0cd4a9c551252a942c2c4fb1976c1c3192f38854a648ca36958fa4665e7cad60a2227ca5eb51534166c048ba5e245415765a2b456c666a07d48c660a1093695b351a49aa5a84cbc1169996d060214b80ab42828589cf5f2c5)
(br 85
(k 6 10 0x282ed0a0c4454c764a0ea9b5ac0452a0a43c98902102cda0c4df241412f45c64d3350a54d49f1d1366694b56be4408ba26481b086d23a5d8cd0602c5)
(k 7 12 0x11d628b142da2a511d52885588b142c5490b528a5215634f68bb444442d4a46562ed688d13b59a1a28e9f2a5628c5334f30f11123242bb5a2054e6b0f68bb5329720229454a642569d4cc04528b125ddb19659194048391d20e029962c1465892888c7632cb2e416cda256cd8e8a2b35f301096c661624a837cb454a113251130126a4bd4180a0a7c88115d9b88718c4b20697018eb1532b5)))
(br 133
(br 100
(k 7 12 0xad464314b516d8ca420ae95a49f60a46412e7d246330576c1c4e52f4a69ea193950c94c1d3545d062732d46483ca4232ad3b69ea1cd4988a5cbcc1a7c5d2a4749ccb42b6733545e261f4b53b469a9687a6460c5c25cfa0fa76ce4c1106a592e69ab4ea22c97a5cd34c95c7695a504fa932ae92f5)
(k 7 10 0xd11323d60a10d9bc750f5a88ba944dd0f0f6888c85721e4ad11136089cc95a29969bb49a8ea7a8f58e89aa0e1e1db0d106f5828ad14aed43da2b10ad869ea16a26ef93b55b0d21a2d63a568a9a153976bd5822b45d2327a833c161a87a3a812958aab))
(br 139
(br 100
(br 98
(k 5 8 0x10515a65c64a5906f53e50f14b1f361297536590f8d98c8c9eaab)
(br 122
(k 7 10 0xad4741273fb09133eeae1273fa9b2ca48fb4a9972f0855891b418409832f0cab14a949559fc5266a9387dc9c214c25ac659612b3523b270fa8ec6582630be43c912c52a5453125e58a3b498d8a8a626d1628e98d96a9)
(k 7 9 0xb5414ed26a0d2a99e84aaa456cd5da4d43483fa54a997cf60afb0959a8a5a98a52544a95e8a2c44a8fa66cbe0a15a4aac4c19272f7682a4ca1612b9b52b0512d2ba3ab516a1272f1262bd4cb14abb59719)))
(br 118
(k 6 9 0x20a255f6b119a9319aab19a5a8cd3461e3d4d1968c13348692b7aac60b351a2144b57d8f582aa4254cb9c8cb5a88e98d0633434a3a8311d65ad52625c8333441b2d622c55719)
(k 7 11 0x7aa1a47632850915c89186892972918c8545414d64a917ab34a090d879194963ac517213966d446099a9319b35273118689ad2493a6ac12569a952cb7a89d2548eb2c4e622cd8cac493856a22ab669052d59643c92ad5a24142063a82a1ea0aad8af9)))
(br 85
(br 151
(k 7 12 0x1353893d4652afb13d668b514a8b3363b013d48e99226491325ea4951d334915042da8eb15164c8b91931d5a88b2d54966d6e022d49e8fe3d55216a3494a489b632c9091293010e2c98cb35f70523a2d4c107524a791a55ac5116584ad5ab3602f9)
(k 7 12 0x226f54044756a1031d628255325abd50d16aa0c046493566bee370527a3055a0b566c6c5a8b556b061a3046694162c6e02f90245a69b93987c3513608f5435198dbb427aed13f8cb249a8569933f26b0f8cb35f634c82b361a294ad232939a6b51523ee3293b360311))
(br 73
(k 7 11 0xfb1f6cd0d11a266c056af907f465a20eb196685ca6ca922265c656aed1da668ed1da82bec82c04849da7dbd4fe3d47d87f3ec144a93743c2548e2c4e2fb42bb4415f6cd1023aad63220a76c1c12b1976834c64cd82bec3ecb5828b54159b011197d8ed87bd552c9)
(k 7 13 0x19b191f6f502259b010cd80b456a69be4589a26690f5a9193ec7dbd488a1ed169bb4849f64d56a2b4957690910a30ad6a63ec147198290f8ead47db347d8a38cbb4e20fa4ac147680b138db6a71982bec8e87ddb60b0121e255497dbd5524dd0f101486da48c1416aad80be58a20b0716a628fb23ab51f44a8b565d4e0a32ddb1907dc651db58cba9bd5a6c9))))))
(br 63
(br 85
(br 121
(k 6 10 0x9ed0502528a584c4c52c645757a2a434a275d6291f44d9a4749a9f22b5353e54ac513f9b84894a618faf64a31452d4a89af61219a5e98a2254b2f19a6294a14a895ecdc5e98a52c7d8701)
(br 96
(k 7 13 0x76c4c569015e98a76c7c4d942434f509d82bec435014eb0e4e1daad202bd314c21194161a7ac5c9f93f47ebb0911782bec0ca9d869eac3065414a18695344deaed4299c7c8f58b82453b057d8809ea2230d3d50a93a758626a9d1eab189ad7f028504150a91869537ace5db1b2023ed5a4244153ac35e98a1931712264bec80b0deb2f)
(k 7 12 0x8ec658664c7c64887c659a0c38ca0acd0e2bd86a022f4c35c99c494b9668fb80cbc41441bd62e0837ab25f617a2c531444ca48c345b53af5619190654ec3441bd4196bebd2327ab25db1b1ea4b51710152b15f23e44961646e2e496230d092c465b015e909045216130122ef513526b2f88bed9247c48c949bc6c7a8f58db25daad)))
(br 97
(br 101
(br 100
(k 5 8 0x4642364dea646df6958cbb4415524152ac523a8783060a952a636f5)
(k 7 11 0x62c250d25f1105493a40a5e3a12acd8889527458d4b8fa5ddb190930ea9d12940a5e3a4f49494b50e1acd07940b15f226b2988c3c2a49124a9aa749566813932c6ebf0d03aa54918f89197c65dafb21a336327a92e20c868cd9ba5297548afa0cf321b0f4a92f236879193d6423cc449eb0f24f019ad048da4e8e9e64d50d879953b05))
(br 96
(k 5 7 0xf51ea43632445f617a790f32ea0e0a4044f636f564a547a9118c88549e0a44420e4f053b5f69d)
(k 7 12 0x76a0c4e92f0f14f47d1741a0b0d21e414cd8b90519ac997bec8289d7688e9f276c3432bd47aa2221b5f76bec53494d3d5f76c643b6bea784a94a48d7df653cb17ac15063b4c5058d24ca5292af564c6c4f5923263205490a66bb47992a7426e9d76c648897a16d58e6f0f76a5da217a9529464a042f52e1752f82a7602f3)))
(br 121
(br 100
(k 5 8 0x4dd298cbb48d91b20632c502bca60a848810cd1954215d2b2976c1c4250301)
(k 7 12 0x8c89d2b52e25f1950b2c46ca92769e233374b87519b2523292c2d42d11da2848cc148c8a59950521542ed658ad285056691104ec650a2848ca5ccaed68ac482894a85da8090f09d80c158a194549114a59a42a4a9d0a5bb4ca4ec64669212369bc6442ca5daa168a9466866c960a25aed26f2513b0113a409352748187b452ebd))
(br 73
(k 7 13 0x30456b461a21ec17a8968cb87c35f24347a92ac10ce1ea7d3ecb241b2e0ab1032bed0b10746d060cb397da148588da0d174be324651113a32c5df6ad68882c2c0755ccbe96a1608912b45c91956a5c828929d4912b632a165bb460907048cb61aad4baf42f4ed4a982658465da3d4ed94c1c2531976b2cca09576c1c12b1976b2d021f7052b4bd056aa498a32857dbb4859f62b432a162e254cb76bd636c9)
(br 67
(k 7 11 0x14656b44509a6f91a234e1a3048c9eacb828f5111569ea83b347a99a56b46162b42b5a297097994cb56a849ba1ad376ac441c8698a6895380a8c9b888cb50b86ab52e4dd1340451a2f0d41da6bd1ea83a027d83b60e3b6327aca706415012024dd8b0907d232cd82bec4a632253197da0eedb58f50c53d597090c0921b6942cb82beea601950aa376a2256bec10a918dbd62ec9)
(k 7 10 0x3e4a31a28d9460654ec3482a544a93a76bd582b104c6bef58d8f55193d3b425636f560b246687698da220ecd0ed50946d121a20d0f7ab056230492c1d0f0ad86a0e970ae1a256a8e268692543468852d764b1183b4d7a0918292a4742067f1931bb4518ed83895608952b4c12bbd5930b))))))
(br 67
(br 135
(br 121
(k 6 8 0x768ed66a6c76c64152eda4a4a192ed8ca045a8b1294f96689125ca123214b194d66e6576b4426af9415323454a23a89be5023e49ac7c52c6556c5)
(br 96
(k 7 12 0x3d4c51ea8690d7c992b52022d61abd1324356aed1ea30e1a558b51ea5e98a5a92a812acc2414ed4a50d085c957a76876a6d6a62aac9f4b0a1618ed1dad3325021eac321abd0d34c936ed3286540492ab4c51eaed55ce4618d13142f56a64a5502434b132445e1abd09bb4d0b4c9424dbb4ca24b0545c57d3669bb42d60b0123e89bd440b155685)
(br 86
(k 6 8 0x8cd4cf925eed0bd3b5a30b0b1668fb3b47ac5d921e4c95ec6c6291345df276c343b49b42d7a40488a3b196485a94af93258aab)
(br 76
(k 7 11 0xbd344829f285b1462a167c8c58292f42cd1769945e9da24abd414ed8386525eed68ca4404c53d58623ac504d4065e44e3af564885c95015e8f525e85b45da8116a42c5aaa5ea414ed26af5649254057a3d4bd26af920a8eb258b1b1175e91b18a82c1d870d)
(br 66
(k 7 13 0x9b55b349792f2ae4abd24a8cbb43244db34bd55c044a57a76b443e5563ed6226af57689aa32ed1da48876a867a2c54332a330d0ed5092af5618ed4044d5db1922e1da959abd592485110e24dc342d537015e88e9f2c310155af48eb258b1b08092b531a7055e88291d4090594cbd921a32f76886a22ed41425ca127e94a55db19039cf5da414ed4456a414f564aa44bb158707)
(k 5 7 0x4465ebd20ac925eed20a8884bd8d1b236a90c288d0ddac3))))))
(br 143
(br 121
(k 6 10 0x8088098a99a0ad4668f9629dac916a629db191da334ed94a5c3258a4d4d176881264a50cda0b26033712556896cd51d5056a23aa6a82a926d9a4745a98735504a0be58aab)
(br 97
(k 7 10 0x1973916a2d4c5409019abe455919868b52a45ac6465932c5408c112e5ab2e6b1d14225e6a09fca5f707548a1252972548ead48e9228512a50850c3522cb8cbb4334a97d842b347699a958c8712a49aa1b015ac444063a41d9a048bee32cb2530776899305ea20f1d3e58ac9)
(k 7 11 0x1459abec4056af9232465425a8344cb3926a5e9a2ad7dbb4a4a6a1117da0335388ed41d013d55262b241a258beca90b165c65da3ecc55e9193147aca59317064b15f24350110d16a97a83014daf46691d80b26221113b4e24daf44448ea5f0138b242031d648a51165ab25f2c5568b5136bd136ed31582ab)))
(br 151
(br 47
(k 7 10 0x972d4f518664c041da42593437aca4809eb1b109465a21355aa3a82b0cbd23a90a32c980cdc66882ce50161905445015e89aa44464ca69ce5da20aa1404c511b82a1288cf410aed94c6445e524d44c90b498dbd592fb)
(br 39
(br 85
(k 6 11 0x4148290964cdc3060af5282568c32d5824d4c514b197982d5926697b3f24a5abe45697b3588860c1492be46099a62bce6f0119a5e905334bd2b622fb)
(k 7 12 0x8ec1ddaa1324325ea83b4c25622fb119658a12d4c90cd589da5e992971252557a254f564b4e0e414bd0d188a32ed27a1f63219719769eac97dca4414c980a320cabd065285865ec1456a42ed1da5260ac97dc6c14a68a02b5798c52948c9f6b10ca7da02bd828a1a9505216d1405f24d521062c16430723a31637010cb8296a29613196491923a94c1c90bec858f38cb45db37))
(br 131
(k 6 10 0x294485927688cd243160b2132cdc7a9e6524d176862a5cd35e862c8592810b58581227150bb468a94a4b2632334a12d438b25521eac906592af5a729)
(k 7 10 0x80d0cb5324325ea2a4a0b14bd80aac698928ab62c150b2164852582b4dea2842f502b53242f442d058aab80dfc92a02688ed325ea5685263692ac3056291134482bd5a641482a0262af4549392b632ed0851c622a291994b24eefb20a15226b1b4858b057d8f915a79c25a22445aaf48eaa45a9923255a68b16024746299b050cd82b25291e6658c980a9476b463337))))
(br 47
(k 7 10 0x1052330b3cc1a68588864bd58223ac914269bb5961a2ed31482c948e9930179a048c9ea1db1730df72911d34e2e304d38585a9f669c5c28da70b5e88ca0a32df6444c132da71720a5082aaed51c447692ac169c2d622d432e3aa119660a0d870d)
(k 7 12 0x11d8399660bb476992334c582bcc7a9f6609e63ec528a97699a8334c79ad48c9192a52ac98387d9113b4c983b0c4760f0b04a9a2b50c14ac160ef332ca4334c1858fb0c14456a69c2d7a0b5285830b769053b441e3ab51826588cac60e8309115311152ed83bed870d12a44c712561a2f6024448cbb55a26f0d40476c4d8219a62c05e6ab)))))
(br 135
(br 121
(k 6 10 0x2c5da4093ac3324bd08c9d6524c846652b5335021528cb0d3acb17a1870782892c4ddab919a11384cd57a0d33526e4daf442ac447e6a1d4858cb0ddad1)
(br 97
(k 7 11 0x1563b652466a6712327697ad128612aed416a662862d4d1112fa1911326a7050554d197a5319a9bb4e3072228389aad483c16026894341e1a13b4312f32aa5ea0f25334482c1c406c2839a2275eb2f62a6423a9d408ea2544466ab51f288b34a1c14e21f28e9179ac34f50f9414d2434eb55222d114b297054e91d4356a204409cd9b295490d13a86a6486a3a7ca058acb)
(k 6 9 0x41cd1324bd1a262a169915a7d9da6490b5e996931f25e992628c545d0b928a9c0622062a660a7cc04f53ee5eab)))
(br 143
(br 97
(k 7 11 0x16b1125e4754d4bd298cabeed12f57dda21a68cd4649c4559da8e89186c66228525a5e897c056a404c92a5ea4bcf920f1d62a6444494c756a3e511669291d5357687cb34474755aa330d54886c74f962b2c15341888f9324bd0419aad6024d5113b632f3)
(k 7 9 0x69922d108cb3622b1222c90ed1931d18af95690d45c5697a64dae223243255a192ad62be420256a6cd35ec465eab25a1a56a768ed688cd3b5622227cc055614580b348cbb5923444766a4e97301222204ab80a6d7af3))
(br 151
(br 47
(k 7 8 0x769ea68ac42c4c97ac2c4251968818d02bd32602f31024e865bb480af5720ed8cb2c65bd6523e48cbb488af5a29313513b19345e63143164301344549174758af54c85c9014753b1919a7a92982aa48e8ea40b1596c3)
(br 39
(k 6 9 0x345da992c479af46485ec94cb498c91928cb2cd1798cb1c5531db4961ca4414ed6183cd9a8558842d27051271112183bcd7ab90c92b5ea17af34148eb249ac448c9098ecde0219a5ec45f6ab)
(br 104
(k 5 8 0xbd04897292c6526ed1624dd7af302e67279c65da40622c3)
(br 148
(k 6 8 0xfb1863256a6697a76c1c222c33256a0eacb66848b2c65b24284eac376c6424dda475861526987d85d2592f5)
(k 7 11 0xbd324658cd388bd5ca4c5e9391ea62c74ca3d53a5cb0c7a8ad8caac5e992325e620e7da02711115a9da7aaa44753264b15863d48ec042a5f711559345e9622233517b2112183a32756190542c85a748cae526464ad1f71155d540c54cc14ed17a5cc45f613288b0c88a3a9b98abd80840586997a866ac423b052ea2276b0c62881125888fb30e0a855caf60e63)))))
(k 6 7 0x163053b468996f91f22331158c5c5897a4e511464f564c2c85a2e42c8cc5e22464548c962c5d96c3)))))))
(br 101
(br 75
(br 97
(br 84
(br 139
(k 6 9 0x20a8cce4c91ea8c9f72f28e354b0bd50d9d93d0fb88c9492bd45ca531924a9a9195865268c36970f232222446c29eb55931f)
(k 7 10 0x87c742332f8ec045a89546487b459a3ed29485ab11088a7ad54061ef912f8892587a6e46471949f249452d044a91d7aca45298a294fa46ae43160e7ab54466821e72f20e7ac3cf69d90c143e51d103191073786f94c16be475292d5198f88e86a9c652a1a764f252a1a2e1f0d))
(k 7 11 0x44487b544688d1bd2b0523e49d1f465da43e0a2349194c34276326291b171dad12329a92a3d43ed1f88c665247476a228ea031f143459298bc3e1a21f0d7cad47691f8b879a3eed688b91ea809f4951eb172023b6328ba2287b451a25f1d09d2e65e43d2b050f6464ee102f52971987a3f170d58fbe58aa5))
(br 121
(k 7 13 0x46452b4cc9254232a53b63ed10909a32f529928e91324295232d17690943df3370a90879a725889dad14c9929d069c851743e1245d0f7cb5424268cbc23ed18cbb40fa379172f23643055281032145da709243056aae42345092a47c8f40c662e4648ca2f1109aa94c94797301548d5135476023564aa92028d7c91107b2753646cb42a5193d9354265e7cc95a2b5)
(br 100
(k 6 9 0x11d3b4d52546abe4404c57cad48e9ea474a51f49d82a521ea445aaad49aa47a8a3479aa18a7a88f20632a32231303ea05ea935a89d3555b17)
(k 7 11 0x1532540446b44ad1019790534e2ec510d438832948d8b844a352611a8687f2228d465a2935c8d3119398a5254d169cbc2332f45a2e8708d46490b4d161fc888b98ccbda29356bb41093ed2a44516ad43843e1ab921e2232f69a1a7cab44d5213e61e277253ee222e60a1fe1aa94988f8f6ad15a8d10651b1420a7da8cdea914a2457256b4e2ed5))))
(br 71
(br 88
(br 121
(k 6 8 0xf923a2049576c4c43d11669dad10958b9a22d63a2a48b82885142b510a8b1498b85b4dc8345a54214a541b45db19)
(br 127
(k 7 12 0x20c45952a31dad10ed2d5264154620d2a22f0523ab5548a14143b5424d543828a35a9c450e0a5a92a8d139828d55aaa65621e5a9052d656934d855506b513541c3da30d20a4756a20dda3b4b5868284de1bd475345845d1b0529245d2622c49c5d070d2924151749906ed4a82d62f0d0718e99245c8b41c155212b4991145d070d3b5a319)
(br 139
(br 140
(k 7 10 0x14a469bc5099a93172294b94699b3915224d031d03196c6f2ca721424e503538e953489612673941bb40e7537a8857689d215132927dd4cc63d42850aed0ed3286543ad50211af5414b0aa6ed4a8216a646bd552c9)
(k 7 10 0x13107332c344abd4d11aa76a0a3ed0f20b2b86845a8cfb43c4a8a33ecc646b25ea68cd44e428e0b2b868419470514953656b510a5a8fb51b25ea3ec95c1482842a4c637ab252a68c9c829a23ed0f2929ca5705868fb2a220e93052624150f8eb25eaa9))
(k 6 11 0xa92c29ca3a8785abe5053b6570d0fb2a2b5829da3252a3ecc92570554bd43edda88b4428c9518e1a7a91168a1c1058cb24525431271982cad2a3d4474c98c85a8df1d43cc97ac15522d5f23b5a32f))))
(br 90
(br 121
(k 7 9 0xc54649ea4a6285365ea58ca0482a128ca22950c98c8ad92b2523b198893514a4fc38cadff1d32602a9142474c962881284a922e611366995311928438b74b14596a3a9932602f924a4962244449e232d8084ea5a7b236320d330cb49ab35f2d1)
(br 100
(k 6 9 0x8091d7a8d32022571d7aa4e5e23b01031cfe3b197faa43fd8a34ca523a82aa602f91f22567a1db27989ea0ae468818ea8ca58c840bd49d28d8a415192a294a321c63a98bd55317)
(k 7 12 0x11911d8c93d4753580aa44f602d112b1524bda71d9284d59b2b495a20632dcbc3365a8ebfc6687fcb51d47d13a5a1e02f9082a33172321070d4cbfc49c8d34c50c652a1ec8d8690d7ca4e560a540c6434d42f908134d3749c363aed24a43c38c76221ff2b25e50c3df23b42966534e3a870a6d4531958a326c88a62a91524d942d38e8a14c4d376bfe1a21b2721286cd482aa493892c15531d43e2ed5)))
(br 92
(k 7 11 0x46c344648d50a5427632d11196888d0839cc662e22e1bd2180c1411a50cacd120e32ed7f845cd18cbb44bc8d90c15e6a50d395a1a4351125f0554876c35fe42454c15e60de4152b31a84799f682aa62ed5)
(k 7 11 0x283018eb4c80c14829a60959be0b017f8d34640a9d36566f80c15e6a504cbfcf3878f369828cde41c5c20d32ff3ce0ad508cb4e0a1331d257057f9132270146422e3305798418c689cf434a3b051518ea620df538cbd62ec91a63e4956481b4d397c1482bfc929ea629054742b91ac98cc5c3ecd376b448799209b2365f01828ff43c1be5e8bc158a23a4765f2569be54ac1))))
(br 67
(br 97
(k 7 11 0x119325051f6838335428b0c93cdda958c88cbb5a245c82c744ab25ea0cb371064754245d114ac6412a919fbec4a8ff0586ac4315ea204f332632325f6232c98f862a046f050bb44ac46aa831424dc589422226540c667e0c540c663f1d4061a1131f21a8fb15f2b5)
(br 88
(br 104
(k 5 8 0x22e835a9a70d13f273174188bc6486bed5aed119769192d49cb4e1aff27e8f99a1177fc65daf3)
(br 124
(k 5 8 0x3b41e6b54d95b1f15a1fe9b5a9178284a51d7f84ace62e6526da70d)
(br 134
(k 7 9 0xb50fefb0ff051f669849e7efb0914767ed37688d34c519167f82cec8c8fb0be51c64254d59cb4e7e8fc5c5196a16b275088b946656985aa4c9ca86324d8d31399ba4d2a26cad137a9a87191378e89b9cb4d16ff)
(k 6 9 0x324d33d450a327a9f7050f3319193ee7eed1da414c94a883c144dbb5423cc235e6ed8c9ea324fb56a2c6992a3b66247c76bed5a44d311294c592fb7a83ed3a7fab428ce23b542810de7fa563317))))
(br 90
(k 7 12 0x698ff8ca863a2329356bb48e95ad50ff8cbcc98869cbdf623e8151b2456a3a0d39f9ff1d4981f50234cff3ba8c51d1d7fa6c28c8b7fab5ab0d1fed121a4050d698968ded331462877345a68551856a032f1139b9298f9aaf314b50e1a80bfd36f9)
(k 7 12 0x3248b88289bcbda72520b0120a69b15f211744da6ed68a947c87fc35aa3b50d10a39a26869fef99b844df246bb5a21a2ff12a2148d458ff68bb63211945cbd174343fa3e97b4486b55f623a768e6279fe8b0fb45c5c9b9fe629aa76be592ad))))
(br 97
(br 84
(k 7 12 0x66bfc66c444d6227a91d86a344659a7a9294ec7c9ab3f868f5314d523a6aa229d458195ab0d3d51b0f15f43e1a334d588bec2542ca4c4dd8a2375f43c9ca1f378693766a2cde3d47fc047aa033523a80a1f0d468869dc2229d879437fa2d0705202445aa4650182887c75eac9)
(k 6 11 0x3448c9ea7c8810f54661e9586876beda2030a72ed4ac64256330d21ef5232cd45ac4254f90ca7fc360a43476b45f63e592a3))
(br 73
(br 88
(k 7 14 0x354f511aad1ea56984769aa56ce47a8b39f555464f5192fb8286495afb44dda0fa84c1484a32829feed95a5419a7dc660a414fb7aaa487be43ec3fde719769ead10ed699f634c7db549ca3b05af90922cfb414f98790f08b94bec4aeba7dc168e43d111a682a1f672a73721e828d13b5059ccadff0d)
(k 7 11 0x1eac91a2ed14223482a72ff8688d3eda243d110838293969a1f21152508a922e1e21f251eafba38ed7fc35aab91420ead11e61a2f3419431921a23288b465efb07fc652a12b3b868ff2770d445a2d3768a93e4849330d06145a348891186bec4c846985161173b86b4c0cd9da2e1a7ca85aa1e6653544252176a22951ea6a888b55f6a93e592ad))
(k 6 10 0x3b5a6b105cb4daa1a25ac7b86b4d6210534e1ad50a98c8a920a6a9528b86ac43052a314ed7c8c53550554b2546ff1371a6ff569aa34c7c9053b656688d16995d62f3))))))
(br 97
(br 125
(br 104
(k 6 10 0x46c87bd43fa020a59a93587a5d7a26a83106a50839aaa59b110254b94bc3c215528388841ac488885948f52161aa9129549538c88d428b11194a6aaa938a5e0e608a523286a4546ed)
(br 98
(k 7 11 0xa919248535326361fc3f90f928a99ca649aa8e1b1717a325524b8a925e9710d275527f4c8809927f0971fc6f3e9014d46f86aa437a02bd07d549015e8809746f869dd470510f4b90f246121396493d495239faa437af60a0fe37ce49ca1e4b8813fc5e1ad5)
(br 92
(k 7 10 0x3d451c3488a0a415826a89cc5d0151a54889ea4e5112460a434ed51888bb47aa1e41917225230d6aaa48b97a868216524a61f0d2f60e43480af448c5d46445052230f054ca61f0d12d489258790682894d3e1a7ac5daa97)
(k 7 12 0x3b4649eb171da6a90520eed3567e46cd5085839aaed87c347aa1a3249fa1aa312264c1e0a10a8794786c6c9293a4fc9124b0f86c1dda12f46d0787cf4a390787c94878c98bbd48bc1445e7245d2922f391da8b82560e6f94a467e103170953b60f2987c35aaa922e414ed3561a21a1be0f0514724b0f83bb47a88b8911d6530f86b555297))))
(br 131
(br 104
(k 7 10 0x129041b4d199fc34f31256999a86c444189fa0d524dc79c6542254a123210638d56529292586aa61eed25a4b612668a1cb4d31538cb350d8881c4f393cb44a52554c3c4881dcdf539c84a90b538793723eb90812e45397a1f5379c65da97)
(br 98
(k 7 12 0x11d4148132434e3a6a90f1be0a13a6ac159226e4ec7437993051378e91d699922842f8a66f242c982b567e1a6d50354819fd6da68cc742a2aca729143cdf0586aa40de54c75a643c519be0abd1018e90b21e1aa9baa4bd97c74ac94a648b92c838a7432552d521eb937c164221e43cdf05152232a926c761a97)
(k 7 9 0x26f1d10664ca49285f1a65320e3ad511a698d34148eb55532123a2728ecfe0a0b242c75a62a454c148ebb61e42c1be0a4a5da43daaa934d2f0d054c3cf36a84ac041dca597bcc2551a1c45d54c3e0a40487a5b113b4203213e888cbc46c3e87055e894ce43b8ed3563e9120a1c41bd52d594c3e1ab9)))
(br 143
(br 104
(k 6 9 0x19a54bcc799a6a321a50a1c4b89921a76a8d2226418a96a652ea51a6a38084057a76a5c4457a76b4de677)
(k 7 12 0x25ddb212528ec3464c5c6090d21a5ec05461570d6a841c6480a8cf311720e1ad54bae4156f946d3242443ca154c349e94a1fd56f96a84956a4d489548adaacfef97984761245cff4761a17b23246f90bd4bbfe029912224b093fc37a4b0d8e9354349692d9aaf486c7491be60222e7caacff64a8c20ca6b25f245cf92f61225b171431d86b546997a101a0aacc97cbcceec5))
(k 6 9 0x609ab211826ac3435642304244ff549294bb561ab91f21dcf54353221682aa40ff1b548329fd570d6a9193e5e6c510d4c8a5608cd0a92861e2cf0f12eff8cbb5e6d1))))
(br 75
(br 92
(k 7 13 0x4350520a08f90c15e6a51074a8ad7f83ce428b0a38bbec88a0f0d82ac42fa1622e86a44a9c06224348692541c24d217dcbe0b2b24a3fe1a8892b3ec85c1e0a9123e829ff01518a54950121650dff0d2aa3ed4a86a4b115690747c83c15e6bd090c2c23e422bf2184bce0e44437a23177d84195a8388d82c85ea23eab20f0b04e69e6f7d9118fc5c4d86345d0647d174887d17b0922d1756bfe1ad5)
(br 98
(k 7 11 0x23e5e838859fea945d5ac9092c84f947936ab24a0918ba16346730d3fd4642cab40485c34ff5684ec150b83af490a16153177d8ad23a959225592103dc94f29156af612037c860a85aa5ea7c87fa448b9fea92167fab44daae1ad5)
(k 7 11 0x8f354ab4adeaad0f312549a17116aa1a212356232f7d88faac8fbcc8ebfe020899ecea80c45071f23ed1376a228089cc5e1aa30ff4453644525839114063ef311f888f39b91786876a1b1f7fab5a2bd)))
(br 71
(br 85
(k 6 10 0x64bd4828f541443dead59090506f48a1e828931be1688b561ab91aa41489b551620a47de7012021e7018fa271d548814750521622e3a43cad9a8ded58684dc749c8c18e90192c3464c4df2c5)
(k 7 10 0x688f95abb42a526d5049b55723558a3b5a2ff0979f3256888e94a6aaa58a35572f3182090c15e6b91f2c510b768b5315e6d15290d30490905548fb4ac37c2c4e502ff86ae454831c4e167990d7fb15aa1214a89354ab41e68b10eb554b1592a3))
(br 67
(k 7 10 0x192325f6a111376844dda9b528ff22241e1ab13cd6a1f3012027724a768fb88a1a435fe9b5eb447f9075e8a9295e6474ff3cdaa226f91f280af485a2f0d10779992245015ea742f5194366eff07fc366e15286c5df613f2fc5e26d5518d544d56c5)
(br 85
(k 6 8 0x4345eab4494854e54679b1427242a8d7a435aab9079c052544df22e43ccd5849011e66192b157a9b)
(br 77
(k 6 10 0xf33543ccd53e47f909464ed79b454ac12c45890d6aae489a3e48cf6434445aa435730749888b44b59270d15a51c05fe354329ff0108ebfe02c51f28092b8484968b1f88b45e6bd)
(br 66
(k 5 8 0x2b4c51aab910d3fe0244507435015c884d044dde67fc058a1178690788ab50120e8fbcda2bd)
(k 7 12 0xad15a295a2c11fe4460e0fa6568af47f886c7cfb0ad8bc4daac5083c157a2272145d0d6aae42b4d160886b457a20a86b558a08186b5486a0abd5c8c52024358a254811f4a568af41030d6a8ff42d054057ab91ea6287fc0486b143e94ad15e81be1ad521a80af57369968ad15a295a2c10ff809a2bd10d44daac517a22e7fc35aab9ae83550d6289512a40954a568af445c45d030d6a9071a2955eae47b39))))))))))
(br 127
(br 101
(br 67
(br 88
(br 104
(k 7 12 0x3e45dc34154cd2963a475da49e2a10a8d48e1aa111141e3a26e2a17654c714e66e91a6e1ab51da5a99a12abb4290d3362220d5a1e6ed2070d27240c3fa4d5aa1093338938e94b798cd43576b5bdc643349d419195687320c3c8ad84a4d76fb01f622935a87d4762a0959c90b197693913a4291d12788a72835aa4e1ad3)
(br 134
(br 69
(k 6 10 0x95284466be4dad44dd468d0938b8939bb4c3888d5093940d362cc7416b1f41ce240c69ce536752441f74319a3c90b19509034dcfb22a81c8d1aad)
(k 7 11 0x1a6931392ed6a414b581a6c26ca36a88c8e335355f60e2a32749b828851f6cd10aed08caa31d76b554210aed08ecfd2648b55a6284474fa50b4c23f1d2529fd1cbb519c56a81206245064989fa128306d9dad576304b512340d6abb388fe1f656a322333f418ad91a06bb468275db0515527849ce4ce1b47119d76b54d8d52443f9268bce5a695))
(br 140
(k 7 11 0xfb0bb9fbb44a9428393779895649413ec3c8cd455433756a2c8e99a335264e5425685a9aa8e8a33cdda8f0ed519c46aa3a215daa14085d906799a6d508d5dc14568f34783ee47515dbb52b1713a29438ad45aa863a2b49b3686ac24b54a86695b1f19a4a94256cdd1703)
(k 7 11 0x27a34e0e40d368b10a5abe476a7a34e2e1933d11581a6cfb1a64748a9aad33ce4307458fb2d44d9f6ed7ca8440de24d5f615f909f2a111d81891a07438ab247ca06f11e3072869abed16ad22a7685a9e30316abb9e95a0b53b646f922a22ca576c0d36177491226483891b175dcf46490646ab5f641469c2482bec4550569c5e0e95))))
(br 86
(br 100
(k 6 9 0xed1368ca2c8cc5c485da1b63a8a88b4744dd16d58cc0c2d48b8f87693745c7c8d9da246571fe2afba188ea3eb522a9ec24535418a9099ebed8a212769394b481cc56a632468b40536f9)
(br 106
(k 7 12 0xf10ed7896b4b1e250d6b3751be45a91d78c0d0704dcdd1625a794c45d9c4a15ac3449946818ed4a8790cd86a42a109350cdd171912718aa312748a548b8684dcff4323e4c6361dc8b59e23351358d878942a38ab15f2fb)
(k 7 10 0x1e31f40423ef18eb440bb46c36464c498c356a1171f7890d484d126af97d8182773e56b0d1a20a2d190a1a46df2fb0694a8fb2d4a145834bec48a0c3aa2aa168c6526ed206688c1345f28088fbe4d150824d428b21303143170399229350b46325051923246c4414319235172134426491328f24683ca03351433d62be5f6a5)))
(br 90
(br 104
(k 6 9 0x4d99c20f2f3a906d30185268f286321f493a3e0240cf324679a069b8fc747da324551147d014651ecd)
(br 134
(k 6 8 0x778e89b7ca0cb0a0e3e536bb1a64d84da64a5a863a930bba88832ece218c40b4c699f5461273e8f31128e5d9c5361268122d42d5)
(k 7 13 0x3244d5f68f98a1aa815092b3d0c94acc450838a8c449922ec655288f8caa36abec474d51aaed51a3cc51aaa14092b19049d2ac998a7a182195028f284c90669b48147a3e50b5633030a11176a9da899898a064a8c9546a242847d48d0398a6c51b163e1dc8907744a348ea6c34cc55192d4db2602f9)))
(k 7 10 0x40cf9234838d34161aed142235a2628c51a6d1838f93460208f69942d1314459378191d8bc1632a51361f6d544823512fb628ed09b3ee1a8cb55020d544c64c50891651f8cc0c649357d923242484819ebed8a11f9a98afb80be48b884b263e27b0912246bb6324d4c519b197da554abb))))
(br 139
(br 140
(br 88
(k 7 11 0x9c99aa111f5091c434a35a9034e9390df1d669c44754a2772d1271d0519c5870d5a9033cca36a84ecaea316a9324ef376a0486879a15da40cc324d9ad10de2b906415861870d10679bb6920e69d26e1cc694e91a19ce30d273051769c9e6ed49a543267a4f59a146335273f22c41a761a12a334e24312a8b2760aa9)
(k 7 14 0x46a848289d4aae450902b520a2354612b05509111d48d146815ab0c4a84a916b9508509073923eb5037ae502bb519033cd1f2ec28caa28d6a9f8f345a04879e6147515da3552d50b512abb5193d1164ec1552c90ed474c95190f16b1d0da409a2509726292af33267a354ed90868ad45a91ac366861d6c93183390c24094260c7415ea68e89561b260aa5))
(br 134
(k 7 10 0xfb17628e730519a2d54211d3597753548bb2d4a916a5da3546d506f518954985c8fa9328c952a649b451a27e45ad44f6a30554ac42c5061a2b14686b13a9312a68a3495b154219b2d4dc27d2c535272747411a93a9a97391265846291b4d4ac3d6ac3)
(k 7 10 0xed19a1e71d58ad4969523ccc362854b54b11763453d8ec0c9a8f94758ac32228abcd6a254a91154a9e622a9551b15931f0b9529aa3456209ea556a8ac3d86294c92c4d10bb2c67aed177059382d4b1878b564850a0458a55773d1f20b149aeddad14684f622d5237152921aabb162c99ec1552fb)))
(br 147
(br 104
(k 7 9 0x12621a8ca7572ed0752551a76a2ac310f4e8d36096a2d4fb34e2a0838c9f6c3305da1f68ca0c4ea34a10c62b91b19d26b566a944659a8a89d89d79c64fb76850a148c93f7d94224cf2cd2327da1e9d0ae49ad61ab1)
(br 84
(k 6 10 0x18ac91e269847592c5257058084ec161a9913d809194451d958a386879c745d94d49c6458c367e465012c4c98d9194050d69ad48096264869c35aafb)
(br 134
(k 7 10 0x3047da0ab9153a6ad44156a991f6142ed5c85d95149c14cd11f40a8d6ad51aa46460c15da24d6a1325ad4c2667e4e899b9a0c5ac0c7696a7da4d2ab11114a94609d4191a955884e98295205422549d12b1f1464dd4d3390f0c182cad2a4dc52ea34d3ba4d6ac3)
(k 6 9 0x20afb20a19241c15861e6b12eddb19024d4305619055a8a686a9874d6694d82c65db2b16a2c5e2414cd0f24eb544aac46a99a0f29582b0e3303))))
(br 155
(br 134
(k 7 11 0x9cae482846a5526b50a95d8fb26c7da8ca123476a4d722a305132cd11f40a8c3b51940a6250a4d6ad520a468ed116d52550550905234a1519514644194d87a543ba3ea313250902cd5ab0c152bba995320d032588347482aa7394988ca2c0ca953fce5864ed531034a9a24b272c316a4a93968a4cce152a30a926d464990f81d5c87d0c26d6a126b5af868936b59489b4ac45c652d82ce4aeb1)
(br 140
(br 104
(k 5 6 0xb14544e56229586cd19a5c820d9ac35285dcec5d50a9cbcd62ed)
(k 7 11 0xc913ac31aa3c53a4159ab1272879a64199219305619053b5e6a51aa668c309330d83394260a19a5da84829e6b176909176ed0c9619da63015ea6b176bcc235862eddb0590a545a82588b79c14cd58858a2c58c24a6a0a1e6819e99ab56a8a6c544e8a32569ad529acd27279c15870302bac5160ae81063519038289366b54c927a8e87166ac56aa9))
(k 7 13 0x42450bb433430526a5508cd2c56b1d0d5335f21425cc1642162f91a6a90cd529352a562d18abec58cd38a8b118ac9354458c7630638a9da6a992d3192c33ce422d4c50c7431925a94262b0df2455091e6ed18679ad46a8b176bc6060c68191d699e6a51e6b130da31f)))
(k 7 12 0x2967a66a0a20a76a049558c646484b58c7c2d6368a8b52960218e3ef90a108fa04a18c936b92d5aa414a19270f2349b16a2d52a23e6f45c65630d0699865acf44656acd5282e8e29c8c33aa531958b44414c92d416a63528b549c3c64b4e02256b534c5ac3e1a0a537c64a5a2a202b5354c9346322d4a97dcbc698c37d861b44f980c6c8c9724650d5a869aa59218d031f29352c3eae77)))))
(br 97
(br 71
(br 104
(br 82
(br 102
(k 6 10 0x3ec83bc43a86117523191218790f069a6a4632951e28884ba4e95c4632445f63c49f94d9cc660e831e2475198389cc748ebc5e73709da0a3a3ecf111fab8469646983c669a43d2729a55c662301)
(k 7 13 0x2028d2753d1193ecd39ca0240483a03210fb34eaa34d4295368b146c41a2c13383a6f3943e42107194ab4cfa1a7119ec546988a9e33708acdd5629aa8975e301978f113769c1d019093758c7443cfb5c8d34667a20e424e412f398cbcd6249c4e4918cc1c69a4225d4d0833f9166992f398cbcd2aed))
(k 7 11 0x3ca349a92aed08d254f3305da265192359a26f0762a8407560c8424e4bc65e6957690123f1b080a127946a7a1e63af362893c04256228dbec22c7f3ba2e22d2f1f10179cdd9aab08cc1e1a0854e633072ac2566e8e84ba544ba1632f3769211274d6570f1e683cdc15b8bcd62249d3586a2afb1174a60e20ca2a6b1726aab88c659ab1))
(br 98
(br 131
(k 6 11 0x1370f266a5c51a0a33505105389031d5a896a5d770d25a4b6128285d93d5652f2d26e28593154645da33058b834c6f25e0b0112ec91054dd424b5054252ebb90882a442d4a19b9094baee1a95)
(k 7 11 0x82cdc5c942d520690a044149795a364ad177983264212ebb30a8ca5285aa950ee4b487d35351e68dc1656454cd7cc041ab374246ac660627b293243ba0695a2ed51e664c544ba364d657014a8d57cc7c90a0a4a8959dc286565da55470d))
(br 92
(br 134
(br 106
(k 6 8 0x10a4588525c8b9086725c8b828970c68b4aa842a2fb409421dc630c7273792e1719b895939d41dd0b938778fa45a6a3)
(k 7 10 0xab25cd314269ca45092e69c144a4ea57cd34d502b51564bbb42551a76885274950853ba360ac120a20d053ec93aac2c516465054ea5d2a28d055ac443b43b4ea444ed40ad54658831a5c31a16a11dab50ed9c8755dc648d0759cb4d2a4cc2564f2b1461d48d508d345919234d34ace446aee0b07))
(k 7 10 0x6ac54829154162e354ed22e1fd2e2732193c16561da82a5c2732782c844e60b178ca5425c4465a4453b2782825c576333713b274ac1643010f3536322664eb4e0a285aa4544f5026aa0b198b91735445a2f153b43191a8b89f9824ec9c9ba7e236731905d23672d390c152b07))
(k 7 10 0x35446c547692729a4bc660a25e9cc9c9720b079082ed1a41d398cc162e951153b49eb564e454ed355a6f912a24c46aee6e093af9c48d8b84ca542648d3bc15823346b0a39ba4daa095589ac2564e254b59ca4c29aaca128d4aaee0f0d))))
(br 104
(k 7 10 0x17a66c5501202fb19a8ca3e434469a6bd14a3c8834eb35f7111da6688cbb4cd95869bb49bb363ef317a23aa51524c97a4054ac5908a52f4244f32ee32ed4a820d7b15083428ea5ec343ce32ed58886a2afb0a590bc41c63e5dc659b07)
(br 98
(br 131
(k 7 13 0x12d84a54648bb212c9948ea2ee0a10523f4d4f4eec94043bc742fa7553210b9908f1669214149d54842ca4c90ea5293d649ab091332cc152b1707790a3a4b6020fb01be8849dcea1763a98c28e027723b172faf484a5a42484a42fb4b505958d3414a287790a13378e84c9dc99c14cd17a82a552219a8112984a55770d)
(k 7 10 0x5ec04990a53264242606123094057a42429f2d5ec05331f08d84a0a20b012ee425492b48496c04404ef095e88283bcb602bd4cbec90a2e8690d15286a0e563e4b5c84426568ba545484aa4309192f9528968bd84a1a911f2c9519de3e17a4d452cf5f279212950ea4541dd7b09435222f4955da8c4897695c15f6d5))
(br 92
(br 131
(k 7 11 0x96a0a8d20aa91a6508f34589d2344693aa92025d8bb7d94295828bb41482bcdab2102989541b4c5892a8d8a879977216a919266d313aa982c5c0f245bc44a8f35887717d46d38a852b4d0b3565a27252642d33ec2bd0e0abd10a444ed5a88d25231a0c50a44468c6bb4a9216a8a6a5296a432b038a2c4692ad39488515cc7392ee0b0d)
(k 7 10 0x82cac5ea8c0ef2b82882cad1f5ebcc69819d6b2b10a4652a5aa0a8388818d4682a449093782a0dab0d21a549053b52a5e8952f4be22f151198b89d4b65654c142fa2f0d0d342af622424a902ee6e6351c35051114a8f22a60b172f5aafb))
(k 5 10 0x434cd3b505389a654a8c20a7134d2a24c254e2bb86953071f2868e26990d27552d5)))))
(br 93
(br 71
(br 104
(br 88
(k 7 11 0x4dc9ba2f1926e7d8558cd8c4d61a2550310a30a0e333f0fb4988acde072f1190ea8abed5a26b2b1179abec20e6aa2c659a40c95a0c938a94189745c872ace35b2556b11232107198e83ed264fd1741c661a3ec4fd07196684b22afb0fb4989f9949521507197684dd26445071d08517d264751149ca910e8d0879fc2d070d5ac1c4666e4dd6a41d9a0878ed0a4ac65daf3)
(k 7 10 0x137314cd12a668f33c98245d077884fc9e1a52aad8c93f41cc17d84dc750b23486c3c4691583bc49088d4a98283a5efb4cbb4858ed4751a9791d3b486a6681b15823342d4c580c7446bb5e6093a1d6a4051d629014448bc759af322a8e96a26f2f6292a23af366c0e3e027f1141a1d1b0d1f260bb49788ccfd1788b35f6ab))
(br 98
(k 7 9 0x1074049523a82aa411b037988eaa6022061a06d60c0c50446bc62e81bce3eab1522d45aaa54622a8cc5de61175a91751a548e8f39faa60ec910211a2352f0911b174a8873244f5e28c905869bc2430586a6552d5)
(br 92
(br 106
(k 6 11 0x7d87da5a8ca0ab106f82a6c1bd6a1849b4b9f6a386a0487a0a24df620f09102589e6ed12e2c47b41c5cfb8c91146a5443e2e5aa0a2d60e415f6a9)
(k 7 10 0xb53ec51c341e2ad7d91942c8d11b2b11b1783a547d8954160ea91522d476c2c4158288a361a056a352a54cfc8299a46c5df6ab11141d9a335077691111a3a90a2360b078688c91a45cfb88c348b89746441926a109333a361a3cd17769190ce8d82c1d2ab1))
(k 7 14 0x117669da41e1a8d21a41d2ab11daf9093bed563edaa234990ed5a8ed2d61608376ac484a2ed58c8b1119909098889978b540738bac63278bb51b070ab7c9620ca933f8ed3543aac6321aa691f21219bd4cea8b92c349828ba4c34aac54ce68746bed2a4048c9197889321df6ed13f7881b67e875a81b67e877db5552ad))))
(br 75
(br 131
(br 104
(k 4 5 0x264f2ed16abd0939391a12679c5e32b1)
(k 7 11 0x1055884dcac636a8529ab191aa838bae41aab98bb14354fb1ab093184255a632c61a41462cec2e51a4258a7b1da8499221a54622fb3b5096a98e560ad589aa51856b55e7191e61ad5a8d084d9546649aac58ba5490a121e5e221617d32485f68498c235263ed0931cad17968356564861a6324c1f6612665a424c63ed0986849965474c7099584b11a958ba8d8abd))
(br 125
(br 106
(k 7 10 0x14d4f535319c4258a38b83899c78a227926a8cc24c64248343a549a92d42536bd109444c618c82a061a2c48d18c41a062eb91054648cbc5094a891455053c44bd23095e89e9471514a792468fa5697c25f2c5)
(k 7 11 0x17ac5344319567c9054257a0cd96aa2b93e455a5672a308d528ed689175d5f22c4318b12ad2af9969191da2c4ed6897a7c9e45e91f7ccb413631cd480b157b0997ab44a8b12ac18c52956959abe43a88343e6abd568157353cb344bc9b19a8d9aaf5a311))
(k 7 11 0x12d56ac458c44518c62546312d8ca1681418425034d41536d514a7988fbe47892b26c97c7e5a26cf384af55b0109532440612bd17aad4d90343452a1b2b212426064261a9b09121d7a4f54a518bd40c7d17b094dc7daac504656297cac40d625ec7c5e9367904d646bd4dc255a2f46696a5ecad1f8885e8f166c7de6d1)))
(br 104
(k 7 11 0x4342361a6299c16a4699d2f56982315e69b080c8d5a7890318a5abcd371f17a2f4cd4bd323b4b10cf63083869db3f23e8b93347eaf111114066a31612465db2f56bec2f48cbb5e2232ed7d8469e2235f6ed5496a3cc6692a1da9556a0c4a9154750d41ad44989386842c651576bed6307)
(br 98
(k 7 11 0x28c569470d15211d79aa484af6023561a9b1e28c8bd5693d54854c5d462f5330bd568f94cc8cc110d51a66d53cd371f042a6d7a135848b38bf2182af4f94c8848654b602bd5689ebe47889ea6a714bdf2ad115414b0aa30d466ae4665ea910d548913c57aa36abec2128d324fb1aa46c5cb54a8d52d48b93d4767ec9548f1324fb0d57da4c849094d85f7da8d7b07)
(br 125
(k 7 14 0x26c91a7e8ba0c51a2297a0e4c833a0e834054a13671266836a98c768aaa1a78a036747df2888465e2836a848ece93be45aa6e5e1aa58c6458c84465aa465630d83a542d67e22e8323241cfdaaa926a549234688e43458c25012461c50151a35364d42c565908b186c1c426623e509446da21f119ab5506bd)
(k 6 9 0x10d2a42651a42506bd21a549f24d4ab132f15ec7c3ce2e5497a1db0d1aa43563171aaa92f5060d53b6331713f6aaa420d328b9dabd78821ad59faa56b07))))))
(br 75
(br 98
(br 106
(k 7 11 0x45c0c9379332154921266f1243095e94b1ec3da46a30bd3c92a4ec7b51a0e2f1f23a474254de4cb2426c8497d7aad9085495a6314c245526b8bc1c4557a7c82962a82a0c12b2d82a44ad8bbec84a2e1198baa63a45cfb09151c2484c855b0d)
(k 7 11 0x1526897b1f17afb1175487d91f3ee42a56891540468c34989a280c75531f72f5eab46891d2b62e05d379053e9014caa418c8e9ad5317648ad404788c90ee4dab642809243250d1928ec5d4603c98e132124297b4435927175697c242ad84a02068d1642ad869d57b07))
(br 92
(br 106
(k 7 10 0x98c548ac251117a8283eaf44b61258a2d5a42499a2de72101ed072d58879c567a1ec5d0538abcc98a3ead90a0b17232455115e81c5632d15a58c5453d4996c162efb1178f9057d86345c589215ed55063ec9b41c849dc849f6631f6838f31748818e3e8bdc44a9173ed473113d8b917110fa848934588d1e57b210710ae7945ac55b0d)
(br 94
(k 7 11 0x1210f34462a82911aa9a29b1462c468a6d5b0d1a23461a5193516288c344696211631c565ed156897b451579c7c16297a16224351509acbd171156bec88a0256888ab54a42c31ab4217314455a9ca161a15a63216771e7170679ca0248498c5de77d16297879906b1428952432f56a2e2a20288a2c7d3ec4ce730d45c3e9f679c860b07)
(k 7 10 0x22e222fb41da2b12224855a2b4f31337995a8b0f350c5e0e273070ab9091f3ee76ad68a94117111118bac5f61067d3ec79a2cb110658c5e0f050d14455a44482845a0a8bce52b0713b2775327317689172ab1f4d4acd0d1122f0745ab5630d)))
(br 94
(br 104
(k 7 9 0x41c405114748eac63e83bcc4850658a6417e5e17c8323a4be2b373c9090c641d2f34c552a21a45135849078a9074e61b375882c61b37162888ed7986b97c7c41a5efb14aa2aaa47cb18a84697c8386c1e42ad)
(br 125
(k 6 8 0x13b98c542c62b0914d1633798c3422ed541c4488c04254a28b145c543aab22c5064ac360e255353b65f21)
(k 7 14 0x42d1d2128e88b8aa6c25434a132131c7c3564254e2a86822a7986cc48abc511404a98933bc84fa4c9492430d1216a9dc8aa3a356429892186d4e1217c930792b926354f12c488c34ea8327a9894a6b8b94528a79254a487986ac4525318491578a232f08d8a88d1e61a1f53143446c7ebe25e7d4c498b55e21376b2965a4bc9522479264b1aac851707)))
(k 5 8 0x11f45cf90994262a265096aa0a0636ac252a1aa8aa0aa913d84a2a82a562f07))))
(br 71
(br 104
(k 7 10 0x36a1e6e5ca9450c3bc7c978f246cdd5a2227986875294236430d09bce52790bb5821b4ad22243c349b8a5cdd273c89f8ee79cdd0f1d5a8f34749bab422b375683b9e63b1f0297373cc755b0d11548479a431d9b90d2871d938c143c058aab)
(br 98
(k 6 11 0xd511997aac799e222ac9908d51f4b58c834c151d2648ea42c980864a03050c95ac745689915a8e984829f4a364c860ea916a60846c6ca1c7556f9046a0a7c9338e9dd8211f51c25ab0d)
(k 7 10 0x3b50d04cd0e4dc8743d26d58690f405f2b51f612aa53560e1dafb41d92354808b53544cc560ec9548d516aab86ab48288d1830508fa350b5ac461a11190c55050a0a8cad3cc79c16430752890c1c22d5a3a893ce60a4dd272ae9390b1f6639bce44ddf69351c35aab9)))
(k 7 11 0x3b50d3548ba1a26480a8df23e50d6aad410a2d53260c0487a026ac35362a4bd17a990f940438a1290cbd7aa31054548cb25521e248af546d57d8429324651d4850d6aaa44caf427a8eb255221a299c44762e8497d015ea8e0ec50868837da024044bd0afb5ec444058af311d528475565ecde1a16a2748d62aacbd80b0536d1))))))
(br 131
(br 71
(br 97
(br 104
(br 118
(br 88
(k 7 9 0x4351d4549b8f511aa5418bb4a95f49d2f2d12e435154450649d76fb0a50c69d2564e4450d4751b0f0c6418cd388cd8a843ea7155949cc350a4e53721e79ae49c90a8352831a0c214559faec4184f4bbcd2b19)
(k 7 9 0x1253d443e4a7a9744ae5a8790f3ce32950958589546a840758ca759ab324a46496a5c5349bce632914a94d4dc31a749ba3443ce647c8e1949b966731966a9449d2e1bc5da3e978c852a44bb0a58ca4af37895f4e45c8e29124e8c89546aedf6a3))
(br 82
(k 7 10 0x95404146f125e51b4de72512e21e97946d3888a111658a0c9cb4e171525a62887a344ea5aa692d94b4de626e9525ef1172518f34ab4e16f5096a4af179846cb4a6a8b1988b345899a20c8fa5e5a12e25e02a326e41ac4ad9624063ecd8c846a0e1e4dc46a0c4dcba494d72f28da71d)
(k 7 11 0x5d5c946f519a628c559a64484b36293a45426e8d5dbd52a0937aa35462044eacd9b2921a5644dcfbacaec25a8146bcc106bb4aa6f0b7aac4495376299a11f4bb144c8ba9d13acd59862a3546464acc3c1d632cd10f12e5dcdd1af558c74464fb34d3a0cab11630f162fb022f5b4b9074558c659b11)))
(br 89
(br 98
(k 7 11 0x2048ea4c52bc440887cbd32b50b9254cd40881485324849919a429018fa063a4bc0f299929732121e956aa5c26478a4c49a54f2202935a92e0e2890bab9071ae8718693725e712e642486029d1214e99aa50f21a60238a54df05026a460a2e880a2b2f0f29740882cdd0136845d05929094ca5e4227e84d742460a8ad344892e4fe4f2d1178489182cf52ac9)
(br 133
(br 75
(k 6 9 0x7ab24325ea3ccc976d24274b96ac84649011c56a1e52d5c8f34053b0521a7696a82a5a242f34053a06a9d6932d64a543d50d7688ed250d4e905274414eda4a2e86cb52ab1)
(k 7 13 0x2949511186895768a5116ed8aac411d3a3cd0124d2a10a93a745ca428ba949397260a022952208b76ce5629541842a948e8b91732179a029d0c19c9e680a54df051491065ca03210f35c9eab1528792c490bcd014ebc45c8ed79a021e6ed4a8a5254608e31d1ea3c692f31e24749f0182ad44bd6a4b480923054854a3b4f558905048c167e60d742784f5a90548cb49fbb52ac9))
(br 140
(br 73
(k 5 8 0x835290f3252a85111414c93b52ab504452ad53b61e1e4b10e2419650d8e91d416029d)
(br 143
(k 6 9 0xd52d4444ed354e2cd1aa3350d888a4b35da9d2425899aa50cd4559245d0d8890f3ccc96a8831bcb5037a14974093b58d2448c35da95)
(k 7 10 0x20c45d9ac9488cd3ca54355e24ee06474829aaf3938b123a6f9fa74255aa4ec58c5d9a4ea5c3362225e0a20c9776852c1441bb6aa0a52559b1112a3354b0512e12e959d8cd2e4b197bb6720df058084aad4528850c69125cfb050854ab5454d2aed037a1421a452a1bcb14bb359333)))
(br 147
(k 7 14 0x9386993291256a8324a5a6c959a808a492b2d8abcc2d61a33452b249799ab580c7464a1e12acd09d87992d525a9789566ad4e311256388c11b45bd22608e35d12f4e983219284b4daa50932c8da9d13b218089d05d4ed740e53b215c830511404c93c93a325224b95c95a033309d589828087919437cace2934a820d229512e48dbc37ccc4296a021e0e1e954ea4e1b05)
(k 6 6 0xc94143b53af10f36a89582a5c4bdda25cf18884720c4465e9782ccc474d54b91d3b46ac461e25d931f)))))
(br 98
(br 74
(br 130
(k 7 10 0xa5139528e36109dae887cfcb0cb51b9ca849b90f2b337928b0ced5f9688d9a7592967301122244b0a85762329ca445da84245764b8509b4970da919cd8593170b9879764890f244df0d2b227479498614e4acc050f378611e4aca857608b5090f309bd4b21)
(k 6 12 0x21ab5086a84d33aa1e7988d132434ea43502a15d8815aca48084de564ad16a122ad37990912e4266ea14662ea50915290f86b5416b157988ac2e422d49b92f3d14a50c562ec9))
(k 7 12 0x37c144150b2128fcbd2e4054242c50a031d1122e50130c14dea501b66ea10da476429752878a947899a1e6f1214bb3366ea103c59ab54292d4663e9740c5c205765a94a8c9e21b453443d3794b35428123287866c95e2a57990f464f121e5dc85aa20440c3e3b030a12d446a8e5243daa28440ad63a5649b9a693048a8c8b5c9be0b0d))
(br 92
(br 74
(br 105
(k 6 8 0x8da6c862af32420eb3986ca4296524252179b54608afa4e0286821a166f24c1bc399764e1bd2e9d0ba96a663ce1649a964305)
(br 70
(k 5 9 0x2563cc14b50ac974c1829da3682ea231758aec879e6809761e65dc256297)
(k 7 11 0x25b1125a28496ac66e495113cd0f4ebb44066e4e937274c60919ccdc9d8683ccab3f3043d92b3790131a76430521a7988b9745dc36226a93916225cba12ef34ec8425d11489770d8289743cbb097a6a721be229176c641d47914a2ea5a4ea0c4ea5a971be0a4b42c65b15093175761632d9cc162e176b10b196a5c588ed5d8d5232ed48a84b51629c86f48c161b0b)))
(k 7 12 0xa6a823cda685a94099a1631699f54a4650b1e24bb4d3b050d34654ad52223c5053cc355e719528b53d42c62a2c4f37aa3496a7a6ac650317040c66222362a3cdea0f343d1aa511aa16a911276285e72513a3c9628d76c0c94a220ea4690a2149137a84508ed4ea2e0a1bc45d6a814444990a37857da6859bd1705081af87520b2b08b82a44deed51843d154b90a8d23285a2d630d))
(k 7 11 0x1aa495db031198b8a32c5da2ec7182c341595dc35198b92940d0d76949494566564888d5dc3452992435225dc660a9520a7685d1aa82a54819090526eed86886893544bb81cdd01024ca4f31518695157e43051f64b5924ac47afc5d76954689b9068115996a0a798518e64bcb592951059b89fa6e82aed2b0d85852bcc12e9579a3b211378ec35a6f5)))))
(br 105
(br 121
(k 7 11 0xb51aa25c78a0a8b116d590ae42662a7a897a647d92882b24ad5a82352590c5490bd44e8bb0524282b557214d64c04f50a8a94c992c1482c746a9054754a25f2564cad8aa925e7a98a0c294bd5114756ad1)
(br 106
(k 6 9 0x324ad49aa43aa4a87821e0d5364acc494ad15b0d628ad5c8ad0734c8a4c1486a1d6a13252a1e4b1d0ad3e9295287d4c87d494b89824aa64c64fc3cd2525105aea4a125a49ce5a9537b25670b)
(k 7 12 0x7b9f88e9ed5a24d2b484496a6484f649c158aa923a629ea0869093da4c145264b1db584aa9292c151da9acc03ec152547642c50c64cab55218297a6424532c50fa4cab4b51ea82a421ea829d69228d2192a94494c2474f552462c8495414fa5c4c1255326312a828f509590921496bb053e8c51054a96a28d4b4916b3f968b5295258e9bd670b)))
(br 93
(br 121
(br 104
(k 6 11 0x952844b485cfd2af11662542565aed509110f22551aed878cd25a2a64aed78a64a28710e213c7b45d2b110e288c756a2d59a3344a96a4761e5d0955aa4dea0954bcb42565b0f10a4ac65dab1)
(br 89
(br 100
(k 7 10 0x859f4990a92c4fa42cb14abd496a127a8a920a96c2cfab524a5a93221c89a5216e4a573e95f24b4b2133722a958bb1445c26d0325202b5978d258b34255259b919495150fa58d445890b4acb6923d454a16954967eed2124a66e18b2d4c6262a64a264a98b8899f525908f516acd1623f936389f6921f43ea4c87232424e26292d2ad5)
(k 7 10 0xad2769fa16952265c8814aad487884ae52e12a81054cfe4a76a4de23b4930cd389252e552815ab54354c587885ab43ea4a1e55a2a52ad5788714b880a0b2d2a244e8280c744abb43c8ae9b29612ced4461e875aa645692a768cd355052124cc3cf21aa56c2420471a4bb52eb1))
(br 84
(k 7 10 0x1daf10ed97ad43b5115a84cc94b9315e250c5c7a9aa3544a52578942ed818b5172928b95abb45cb546ab145a992f58bd444756a628b57a899828f1172b56a83ec941f64b0511a3ebd5920b58e8a192ab45a9aa4a50546ae5db3f)
(k 7 10 0x1095891ab91624251a2228d4cab46a96a62876ae498bd48a8b9768a125ac97ac2c29a6ac25da0b184bb55b1913d3c51564b152b1704abc55a2556a26c8d25542284ad23a8118a954c8ed10f3c5da7aa55621daad15b1909b315194855af12d5ab03))))
(br 100
(br 139
(k 7 10 0xed084a350b4abd44a832ad4769aa4ec8e950ed4aa4e321ea3d5aa1aaa090d6b3f12a935487d354b53d43ea5a76a547692a3b4f53ea4e16b313f52d665189ba969d896b324254a8d0e284b30da34aa4858d24251546a5526c5)
(br 89
(k 7 10 0x10f3ec548994950962c842a60a1f6879c4a976d24354ed5486a9c49612a5a9da6aaa50616a6a858c65da7123a7693f6aaa6933b1da3163a1e45a8fb0514f3e91976a55aa12aed0fe7d588a4952b5112264e24a8713eb544da32548b13887f2a52aed0992d50987b165e9324a8e9aa5a9da1f49fbb4b58283d52a7d0fab53b4ea182969f49b4841da7d41cfd3212a5acb51d3b458a0a4e4b5419f5270b)
(k 5 8 0x1293141272b62cbd0b090b165e858c502d63a9362cec8e9054a4ed16b1d7ac2e7ea9)))
(br 106
(br 73
(br 133
(k 6 9 0xed2d67ea92662c5da2e60a5ac34928ed1e5e21f49fbb4f1173054185ca04f120b0d20a8988ca6261445065ccfd6ab3)
(k 7 10 0x16303076c64f156a5495a063c4b518b059faa4308fa4fdda4249fbb61a1da86c644c9e61e1f462a660a2c5050fb110474a962ed78843972a95aacc568c5958a898af11114255afb09b36972b5818651728d2569f972b554919153250b93064a4c85c92b257d9193161e79092c45364fc55548a95cad5672f))
(br 133
(k 6 9 0x4d962b940c34464f156a548b8ad16ab9a8876bc45cad42d5055ca0e7ea912e20a3cd2d6a3b5324444fc6158bb4205330522276bc44090d7690d88ad50eb3)
(k 7 10 0x2b49faa4768b520d0f88c0c3991976838887c358a993c9191c452ce239aa56a4644fddaa941acc569523b5110da54ad454c3c84a22fb818ed1497d9e4389114d93f54ad5672f0ca4c89fa0d522cc473b44aa344fd51889daa956878acd8a11a8296aa9095468953b632444899db19226f154ab440b14f717)))
(br 118
(br 73
(br 139
(k 7 11 0x4142352b192162350b25ab17893f4cc7aa34a982879254b18ca0c50905588b912aad0aa409a2b1468b116ab331713858a1226ad09e2a2b3344cab18c82d48d2c6a25554cdc2c63278854bd454a16955a9191524abc55a25a953c5a212a2a4b182a0c34481589528d11a54ad5722569515211a549752ab950d7c34961273192a65e1c4b9142284c1d448695468a116a4a9393292d95d4562fb)
(br 133
(k 6 8 0x82ae43b8839fc349b89521420e7eb18c9e2d113b2333f4a91310a40a54b95a841573374ed3312a58a2682cfd06b3)
(k 7 11 0x10f464588db031272348cac67e143272c45c95a58a36561e2b123606952062e67e445413c44151ab92aaa42a55f7892d12a435633f8cb44195623c4b5549050d295084d2442cfd0d41ac632b31e27d8a8ae51a2548789b5aae488a4afb818ad256788b50b5a8cad7255172508b95acfd522c454ad5663c495a07373eda32f)))
(k 7 12 0x10f40c87aa458b44344f1415625491312a838cc5c4a952464b5598fb3c451a35a2235031e2a908d7890d1069f91d4550d81c3d62d11521521f465256328358ace76276950b558aa47887320ca368a362e8712a549a209596ad48992af14156622e952a4434ad25506b326e21d0650b45630b))
(k 7 10 0x954ed66870fb4a8951f566931665c8b9888b9152436323d51a9549c5c4845a92643c34106b93d878a5af512d5cc1527174a86125cf111578ab40ba86a4de2f507d49c15664548cc344abd4968937aa22088c650e831273786ad5a30b)))))
(br 100
(br 133
(br 118
(k 7 11 0xa38dcc52d14658a0a928914b51b4ace45495a518549f4ad589254b531096914ad4412e2c6727d8ca2a928254b19c99ea22c4b50e6959692d495834923a25b13226837a91328c6aac6321231982848cb448c652b3f)
(br 150
(k 7 9 0xb520a46dea405055a8b56a9d43565f25266a59331ab4b27a832113797abe57d373f8978c76757d2e294d52546aa5e9644c7a95ab12325696a62a8c78a56af1718a09182cdc7aa0cfa18a914c8d5254a33782e8f2519844aa724debaa593d6b3f)
(k 7 14 0x9089524ab5a8890a14b59fc145a882c84fa1749512a101244ce5d254fb0512f2e946245394952af5a881bc914acc43ea2e2c2c5948408b5809227d8cc167e2542466292946f5415835d099506621631b8a85a933512431b1373ab064aad1ea294c53783d5aac14c82a3059fc6428e92c15a87ad441bd463d56282cee2e5264b1d)))
(br 121
(br 106
(k 7 11 0x8c92a24a9b22a7197a5c4be4a8cad43d4668d3259faa412a97848c53cdbc3162a494f5a884abd454bb67e26cc53c8972d65b1f212769524656a9319a308b1294a8b362e2b4b1256120e2a492ab112d4ab35da5243896278a542ec84fa7f)
(br 88
(k 5 6 0x1053d42a5eb170957ac242a4fa569192a50a1fd192a52aed)
(br 52
(k 6 13 0x14118a2a59a56824c7f4be42a525478b14ce314f32523224af162c5c4652aed15a4983b66ead3f86d2558b09)
(k 7 13 0x2b4957694a7f0a9314df1f0c5294da569da93122079939532553cfa2a43f952957a8549f4b7a5f09213153d55a28c4143ec967ea90ea1f64a91629052832d136f51370927a25a92c065e3c4f54b478a4f254a84d9533f1523ccae0a7d5a87f25292aa2a916a4a99c5696a4ac25da0b2a564a5ac9c568755aa6c2d5259786f0872f9faa59a57))))
(br 139
(br 98
(k 7 9 0x20b2f3551d0c6998fe10a871e52737146489020865d12234a8d522946a9f6432513d5492e2a29e9e509b792d4f6662a52713091829318a8b09230527a98c565e575254b51522a84cf4d2424f14f5aa95)
(br 140
(k 7 12 0x24aad25a8ead42b8d215c4a9a4da1fca919c6927239ac4fa8ec145695221d2215c25c73849a42ba452a214ba90942a5a9558bb4388fe2a4de0e2b5254a524416a71246a21526f9fd4cae19d37348549c452a463a0e25466f0558b34428fe568b14b843cfd521cc8525c9e9949ea5b574a818cce0ca71254873f1125492a4dd622a4e3514b59ad5)
(k 7 10 0xf51aaad16266a94950f5295624bcb12952a9320a4a5317a91d9d86312a355ea43668f11da4899a2d4fa43928f53363612aed13d4ab549ec1410d0e1ab1f319272503ea1cb1419294762618c87102cd1f64a4a5251ab314abd6a2a9)))
(br 73
(k 7 11 0x3ecda3ec1454bb48c98a548f282c744fd523ca0a0fb0529f11152ed4ab54389524151d07d8cbb69222b110fb05152ed4aac45a8ad0ed34a550a10ad53b4e21252131d5694976a14ae901a4ad536294ad15a292ed38ac43ea54fe1f4952148ead58a21c474ed9c81b50e435acfd532f)
(k 7 12 0x1f73347c6a8829ab2540536405252b495355523558b2107dcce0a26c5692a58c649faa5da19a428ce9b073769c410e7ea96ad24b784fd5216d829aa5b59b3f19d098cbee67530ad3546aa56323558a0c5349626aa3a311628e86d1c5aa4354876a3a214c16ac646aa3a3551d9fa36a9a491d0e26284190d52d51528e83ee7ea96ad263f3b)))))
(br 106
(br 121
(k 7 12 0x2044c92a5490305087415179b856a5b17898276ba93226a520421cdea992892cad2af10de499da20c40a5c4bbb6321744b9f60ab91da494ed878b12e440c960a49d6f2528bc7c4954a7f78b3454502495297892742d1920a66aa4a524d72b5)
(k 7 12 0x10f2324d899389528795ab521e7d87898a88ab4f214b1930476aa5062b5191c44195aa95acec8e8958783ec65065a8b51523c96b0f5c94b43cf162884ae484b143e9323152524b1d17219d8a54c3cdf0521e5cbec495368c854c3d72b597a4c18d1d2b5520cab130458830bc54aad8c84bc14f12941526f82c7478ab58b1715a25c4948324a6f60c14888f28990d82ad63b0b))
(br 88
(k 7 9 0x434f50f57dbb48b8858e29d86885a0dea126858918ba0c859bd2b0521a8a88c8ca8329420cb987bd5e6194969e69710e4b5198b90f10b19798a9272a52143190f1585a0ddad1137524549498ccedda25a973c50520aa90650cb392460b198b8ed1ead11a223a96a0ddb0f1db0522e5cbc5e6cd)
(k 7 12 0x3c4f5089a0341296898a5a06031d5a8812a20ba6f80aa49582b1433505089ca5055358a1fd9af13488cb45050a968ad63a25a9492d8bbc49692f5a9e2d185a948b9e64a83c6728ec5e323cc25a8385bc4fb0ae8585742d06870f378906cd68882c2c85a5ed14c88ccbc5aa0a44d0585b0526ed)))))))
(br 97
(br 135
(br 98
(k 7 10 0x17a792545c92b210a92e4b3909095e8a92f4908e2b3499772f15268a1a48479818a9206a9c94819a2549c4a624303658a9cbd0347c9787190a4d671d0a54a871598a508b2765686a4c2cd26712c848596952564043cae47159a4cdf05)
(br 84
(k 7 12 0x3b4d50e26aae488a3a76b44445054a9114156a2d479975da24daab31115a9aa294d5909114a85d21a9524e0acb12b769114152ac18950bb055c83362282964f3658d5068a55da86ca4669631d166438b3668f34ac947aa3a3d5e63552588c868e20aa12e458acd263cd1d24a255ab110d1669294abb63e9d)
(k 7 11 0xb12965a4eb44b31da658d51da6aa2c768d53b5e6955c91109d2548558bb48fa95a210aed3549359c6425642868f5819036590d2226a89d76c0d721ea3d485255dab1688b5334d53b44459a3361a445aa0b13355fa4ceddb1f0b17685c93a6f6aa4d66711625d89512ab56586ac843b5ea6a9e4388ed2fac4659aa798d53cd769512a5ec15728d)))
(br 143
(br 105
(k 7 9 0xf53550d064b56420bd9cc2d1d86840992a912aa58bb14869aa1aabd436223d42545d6ac84889412d32b4862abd79895454c5222454f2bd1211e50288b5435506a58bae486852bd5e625286a8cb18e844972bd43622d1)
(br 150
(k 7 13 0xc945c599eaf3216ed17a1625eaccd1798c50952e902f58b862acc52b463a345db450f590838bd4ad8a14a996389eac58b8c51c5660ee2ed2a628e2f524e29632ed68ca45e8b118abd106a58b92b76ae4244bb5c8a562879a94b94ac4254b174a97a284951cc2c71d4acde25592892864a45cc2dda710953a89564b1566d5166314b95e8b36a8d51a22548d58d662e2ccac81d6b6c5a3c5c59b56530d)
(k 7 11 0x2cc8d172a905da062ec5166628c5848c512a62acc62c25aa2a4c54eb249391535490ca58a151a3ca459a06d52571124eed4e8d525ec584bec2e62a1a3114a59a18a18a814456631465a95a3458e8b94a44eb45da3b49d33495324256131727b030f35c967216a92944457e72ed1631d13d8e85c89159ceddb090b18ea761b19)))
(br 151
(br 89
(k 7 10 0x1bca90de455091bdaac518a3165a4060a18b291522146f4258ad56490544494b2468bb496a12d58cccc0e22c5a2ed06f8ea7464b563235437a755207132cca4ec741c57305256494cb1c63a1b4849c592d562a4c1eb29355923d4ed0d564a02a2a73052f64c9aa3b4e32da492d1924e973051057983ec949564b56430b)
(br 104
(k 7 11 0x58a041e28cce666a50d38a9ea1c45f62a4c6698abb1013c65a14af16692d14ad37abcc2025dcb42fa4a4952d5cb4d7a1625dcb59b1114996a322f466a94b19b85e9ea5298b2d465024dc529632d4645897ccb4ec744b64e275522c4a907732de7331533790a58a4c508b958aee32ed)
(br 101
(k 7 10 0x52864ad4a58bc6445d035a9170f303255728d0173052c9054aa96422951d81893204c908ea2c9d2c87725612a58bb14378ea127050659b89394c74b21aa5d204a551de62224663a4cc2fa4e0a593cd3aa9)
(br 98
(k 7 12 0x10505934e2aa91aa355055c81bd73053552a0ba66c14d54743a9928eb4c4160217d929d54c842c8592542c90a812993924440aec96b2464a145c90252992591ab093b8409e32912949c7427552c92fc5c78892bc5922763a212c93ec2ee4af16ac0c82a12354b94b46ac24a0a721be43050915cbc478a5b012982e54a37c143cbc445d4a37cb45c9ab093b80fb015c8498de7d1e48578a8cbebd)
(k 7 12 0x42cd320a769aa698d54eaa45d9474acbb389a635552fb0d5415a63ccf50fa4e85946c14285e6d50f5798bb6a837c045094af32ee0a95908d322a2960b391aa91050b550252bcc4b52a25b0b3baee2e0f57da3606414912222760a769643550520a9d29bcd5205f58a344eaa420b3933922115486b65379b4c3ba021dc416425379c2d7ab9)))))
(br 55
(br 167
(k 6 11 0x334bd19b0d0b364c84346323451a54bb42f572688d1192b338953111524cda614d8a1924eaa4c549c65cce420b93ba461a1c4950c590b2567050808d5649dd8a314b98693920a3c8cd90b25670b)
(k 7 11 0x4ad3aa90ed416561aaf312b50c164213995c161ab90718e88521a7176b4419b0d2b72140d2b8e86ac36162730d15b9bc852b82b145a9214351a1031d08b90a57056291d24295c1552cb05d09595b55523251d12b6ac158a475053891d3b48ea42d5274485038eb168e35432d018e8b94060ac50c53563a2c5da434c94ae0a714981c65b5941419e7224e718ec344a97293c8616b3))
(k 7 11 0x1474e6523b576273292ed722ec66ca50562c34116c5a396b24cc982854ae62222c51af4808b264aa4b117a82ae617212329088cae6230319a464d3588a9465dad10852c4ea17a82962b9126335023ab142f5464a99a4550d58b4672152cb2523c92954b159317)))))
(br 105
(br 94
(br 151
(br 92
(k 7 10 0x6322282a4c22b110fa62967059c99c84a2224d116a88ba165f82849c1496c464a912160fa936a92526c4997e22ad03cc8498ad325848812943c5414ae3e6f102528de53161409265f8a848517430a67d4960af3)
(k 7 11 0xd5224222756a8fb252128281d4df096aa54208c9409aa47459a44c907537b56122744092329122d58282c2955299c6a9d44e62e9104aa8e2ec978b1451966958917886b2cd2b8a87d2ce3a514892ce22204f179b44475261093197435890a57092fa4c31927116a911226445223452d529ac79a6c325e63183ed6c8acacd14997de2ad))
(br 121
(k 6 10 0x90a2e8a8a54563ef11e28fb5426e6226629a2c6b2798b879a0c55258fae43591726f1d494fe173113c63ed1)
(br 133
(k 6 8 0x15f45c9ca02b91aa809e24851786ab4488872464a3e848c5ca392280c95721aa9910da5a9f25242588b1869154852d78c5d5a7f24a80896bc55a28b214058a22f2d495724461b1f)
(k 7 14 0x7f1a235468c34f15686aa250d0d3250d2589aa950d5a08a649513a288128e244b329672f13552ac522a2fa269292ad10679c922b9378649f46aa1c4990648ae48e90d3c4ea20442bc59248b143a92245458c367228c58a4e5621aa38eb440b2d11e25cc84344beb149ab4fe2544ab148ea4a4ab446aae46a94a2558a15b25255a23ec835c9ee3f17))))
(br 100
(k 7 12 0xf36aab456cac35492bc55b17125978ad7984be4a3cc996aab413ab683dbc4fb054765e2b47d47616c59088a9aaad1aa2062a35435cbc5378b162ea918a7a83e92a50b2d2524b496a8f11e2ad1050ff1d4086f78b1499a3e1424492a873f88912f65b14b58f27d29a1a65a9ea54ded58b8f523ec51e2ad05692b17349213eb54789ea1f58a2ba96a544a8fb496a9be16b3)
(br 106
(k 7 12 0x4bc046d8d5345cbd1f90bcc8f8df17082c74ad4c81d4a18ecbd0eb32421330906b0decb95aa432e3ab39791d2b456c361623a6f21c21e3a48aa4a50f21ecba52ab62ec50a9978910b186ab61616614a4f6231f31cac4b50d58a44444c63d94a22d62ad8b88a86f2a43e89356a2e4220450a962f2f125506428bc7de6b9)
(k 7 11 0x1e31f15268cbc9791f9088fc852a68a941e23c4a18b87d286431524268bd41f5252863ea2e430597815a4669b2f90a2f153d63eb90ad037c5d2a56c348b88b56bcc2428d2751645d2a5984692b1786c1572b1))))
(br 101
(br 121
(br 84
(k 6 9 0x4548ead4f5414cd19a82972a508d8299a174811666f0ad90a4ca59789b8ada3c861ed5192264d13f8c9474cd3563e3549925f251ab4112f92c0c52b461e9d)
(br 89
(k 6 11 0x264d515d1734997876a05922e481324a4bb424e430f1029092a5693a5c8ed42476c7d0e716ac645693a09576a04569daf16484e9f4465513c93b2513aed1928cc25aa7f)
(k 7 13 0x2947745c2354b03344294789aac99787f294c9282909e28ca12d53686a9213554b190d58ca06294f114a87b56428d4584e9e2c906b9087f43e628fb552a3c487c448e91aa5232465e2ed68ab4469a243d0523f1921e4663e8d5290f4144a9178f89522d43196aae4424de8f91f0816a897a04958fc662e25e40a744f51a8ca2c84a56064bccd235a2b5)))
(br 106
(k 7 12 0x21a116b507126cda45ab606084bb632868fe62c7c285923b55a4b64e4b50915b218c884aecad212c962cbd668715a2b61a0c92b6429d5484861ec51724853a24b054a4f27f21a87cec415154258a494a949c8497319a48a58c5466c70f07d5c92d4258abb0fac9212ad90cbd66930b317656a3459b165e18a8c9530318ab38f83251ab5314a92562a4c58e8c564accdf17)
(br 100
(k 7 11 0x8e9da8107d829daf159a4c958c5414935482d4ad4d98b090878e9da9d8190920a76a041da953d527464c543ca5672f11a548de0a8a352ab52cc28c935a966c52a6522cc8fad45aa34a923a2a4b37ab1502234a912f49b153b17)
(k 7 10 0x1e2ad4cc0c46a32d11162b5a21a2bb2b60659a1c47c6f528bb17c4655b1f1395c9bd1b170409724eacc5c95ad19785c9bc2b5a221c6f59cbce22b437ae48143456b451a12f5097256b444e88cc249d97accfe93))))
(br 89
(br 121
(br 106
(br 135
(k 5 7 0xb9949272a64a8cc0c3891620cb9a082f53b274664a50c64c661321)
(br 143
(k 6 9 0x1193c55d12f51e5a51de32523226266d265aed22aa0a325044ebb454c95e22544a9fc335da719697492a2a8c8cd7894996a244b4439929b19240c667a3c438cb59ab5)
(k 7 11 0x90b3433505448cd509ea4d20a9093d4c59a712428ca548a92745e321271990ae44864a768f14662e2f53a3261225b1714996bb6be7f2321c4955892d56881102715a90525b1720a9692d2430540c94b525aed66909121929254ac157a494909349522a711ea791591177adb69290cb44a9254d8e28cc25922d494a8228e859268b90c144092676c65732f)))
(br 94
(k 7 10 0x3444e9726f08092b2d4250245cd107d2b495afcb5e2202694e9fc5c9922e5da274ea4088fbb5093195f125769932f25a505e31f2b8814242e4f18f99cde9b1e20ad255e3173b65a3b53a2032d076a565af18f892a02812029d2e65f0b)
(br 100
(k 7 11 0xcd2d4859629516a668b51b4757a8ed3d438ad4fa2d5253b5094acbc4b5da494957ac7c9687d25a957a87d3d494ac29512a8599d097684a65f2510b96bb59a20a7699a87a2a7121e38cb5095aa04769214959a334ed8f8b52561e334f22b4334de216ed8fa565af1)
(k 6 9 0x1fc474b9a4c3c569524093a5ccbc3f85cc665ed10f18fa1e318e221f253d4ed68a642e5ea5688cc3ca49fdda10aed3d5a21eb2d3c496a2a5c8a4cb5eaed0ed878f596b459ab1))))
(br 106
(br 133
(k 7 12 0x96c844f22a8ca4288ab4829218c8f2524b92424f96aeca4a423c84f96b2486893909922f48751d2f3264a20490d1cc98b8bd4e8409931729212abb3265eed969fc485e21e5923152518a9905e9fe8e9296a5d1768ea048b9325ab245ca92ed96c7c828869c4c59691943525242c58e92125e20a909f6a34924a8e99a7912a9084a96a9ba4cb5926f)
(br 139
(k 7 11 0x15262b249998c224c662aec5484661a810f23c6a25d09544b258a324b10c98cb34c71f2224b5da08fabf2d42572bb4092d425923b547079889daad18a12d58bb541a8aec96a128ab250e7f1526285cb16560e3191378ca0ac58e89512d3f884a54c7192a41b5123eb15926f)
(br 73
(k 7 11 0x1c4b90f28491548496c35099485cb1492d460a0e2414fa25abb5cd3e767f058c64a93150e465060c586a1ce21fc869c5051e5721f471494b92a421d0538890c1572c5a3c3c0fb21628a11925ec9ca907d90c64c5928b13143ca12c93885d2d42e96a24a5d1214258abd3cc3c768fa4b64e486320fb2162aed732f)
(k 7 9 0x205093b61b0f1e218dda8485aa1276c3c5a9da84c661b1f125888ad50cc58493342484a22712aa5dc948c92564c7e42136444ed424e2bb1ea223514264ac98187697b1d2b48c84b4661249458c65dabb1338caa21c54196b26932f))))
(br 100
(br 120
(k 6 7 0x692c4829da9315a4a9521fc4b4ff4162c5c7a9da3d4eda7a3e484f5454f21c4ad18a45d2a6f149768957a89562c7e5b0b)
(br 148
(k 7 10 0x10f10a7f47d031d19ab10ed38921628f5242c53c87ad265a2d4f5316132f0e21c58a930ed4a8957a95233496ad6325043e9eb2f4741c4998495d8b1712a1ea95afa3e1f4bd3365e4151d2f4cd3c8b522e951fc8ba932f47e5b0b)
(k 7 10 0x3fbb4829db2f1093fc5c45e5a18cfe1e4df0b0939d9053b48c9523898a9397849c64c5152629bc428b14a98a7f8b84b5158b9da7f22a456926f8584551dafc2c8aa0a8eb150f1174a98a7923a2545a92b1976c26a681)))
(br 94
(k 7 11 0x86ab65a849fcc51a22d6a64b652254a9c060a2b5da2058b2f0fe1fe0a173059798a9320a4a50d3c63e15a5ca4cfe1398285cce5e35f20b1d37c5c22c4aa4a67274b913b0182925314b92b501969253c4ad12676a7480abe24d1156cb4fe129869db2d088d148bce521868c596856d152d76bc63f0b)
(k 7 11 0x2b4b997843c5c5696aa49732f8c82e65f2d8587f0ff1304eab4858ccbda293051d113f91937c5d9a23293292409732f12d3fc5c194e2428a910b198bb34969ea5484593a858cb45da05d8ba1af521aad3b403a9c4df0d45881172632260ce8ec34e25c9be2e3d4b976b3616b1)))))
(br 121
(k 7 11 0xa116247e526aa5476a06136a1c257a45d031da1f49945e5abd7883bc241db1935c5c8c919495e276a130308bcb5e284af5aaad24a2c48cb561247e2e3d48c91a0fd36a50a64d9154961eed21ed581ae46692d7a91d3344a9265cbd5624b50916a8109596bc57a3c52d1e249495968a12e4b18ccbc3c4b93cc3ddad1)
(br 139
(br 63
(k 7 10 0xd517268ac421aad2e56293162648c55e82c572ed32462af462a303da95721e2c55e8ad1ea4aa62b914aa158c4c40a1a222a55c8b21e2c55e8a36482e478ab63f036a820cd2d10d5408f568ae562791195c849b157a162b918b036a99309)
(k 6 11 0x789aaad0b10b1a2a35dad120a1030b0813449558a34499ddda18daab921214b617884b546f164878c0daac515a5c90b1e2c55e9924653340c20632818fb14b1931ae429aa2a7a6381b15ab1f))
(br 133
(k 6 8 0x1e2c912531b5453c18e5b1f6a92753ddb0d21a47c47e1a769e497a3f2d78830bc4789e4299254d8a38fcb48fc358abd)
(k 7 10 0x649032e5ab5102faf60a6ab143b43198a2b52ad58682d572ed17262b56063b4d512b82b157a25b294345888324cf2ed68cec649aa3b656092bc55a14c5a8ee935cbb48492a4997262b56063c42131181926d525224278a8e0a6ab157a16a96ca458a3240d0e284b917c7749bb5a32f)))))))))
(br 101
(br 97
(br 84
(k 7 10 0xb4aba314d5b1c54ae849b188cbc501a8ad4528a53e91a0e2d52ec843ccfa809ea8685d2350d49c148687a9f53d20b0d2b8f94363e951174758a485aa528f54452a3cc4c5216abd5016688b45ca19352564a88caca7a86809ea26b251734d4465783117928328e3359e9ea45d710732ccbe56932aa94a1a7a96622329959fe0a9d)
(br 89
(k 7 11 0x9d254cd19a2124e86f4a8f2d50f24453acd8f90507948632d513acd499c4424796a911668c920a79b54649d466a052a3d466c74255031112a4493548632205ead52223c5019a8b63a96753d2b1733749c153a7f079649091e42dcdcde274794084f4cd1bcf2f98f9155052f1f29523a7cb347a890bd5aa4f4cd7c9e68e19a264b92760b5520a66ca4414f93f8b9379e526c5)
(k 7 10 0xc54148c88162b54799166892a888931fc3fa560a9d1a245a2e40cd11e695468d50533ca0b03079819f28125e4bd0322f199090382a2c414ae3e63e9562a942048b819030b96291a8b82862ac68122e97cb59a434629053895c79c7d2ab5)))
(br 121
(br 106
(k 7 10 0x90acc9ea2b03112568b39ebe456840c8535598ad2755325172425171f2819fc45a355a13b254256657498a429d54bd426e930f2815993d8183791ac929450a053d13a84d2e2e13b2522d09056c249da59761bca5adc5e4319)
(k 7 11 0x7aacc2a5eab50ae07f92c4454bd53a554b54552578ab4153258293d15325213195a892a744590392bc55a22eb520656953377ab248b87c9a2b52ed3626e8cc5c6695ad1468d154888c95173444d882a75527b23222d0945dea22c2ec9d90a6ca9929a32f22e68a3572a5))
(br 106
(k 7 11 0xa91522e58312d8ab304161a8d5a87aa958a54c8c2e4bb3891a5489ebd5250ae5dc66062064aab43361ab513581ae45c8ad2e6064aa342e6067f2a6467b1094655a116ad2d61a2122666aad12f56b15f24bc56c8505105958f13d66a9d54893bd47da130d21a3ed0d9e8fb66a431924a3d4f9434f24d59a15262c9492c360b4718a959f21f29aa42797a862be5f64d519242c584cbd6693)
(k 7 10 0x1f689ca42a4c537c8c5498b17252548a11432962a4c11ec559822d6b431523c5f313092ab5e22b53b031035a8ad4e82a4fa4dad43eab5e3233d9173d42a5ea62be5050c582ca45690554a743e55a2b49d549131e53b59bc526c9))))
(br 89
(br 121
(br 122
(br 106
(k 6 10 0x4b4adcc5250875696230d2b1924e10264d0df256e2e2044ec9440a566a6316245d2a45c486b7413c8ad2c6123349a9021e48161d053a7f1314944ab0d3aa91624991940952b9)
(k 7 11 0x16a8103fa5502c915299132408ba568c34aac4589352a4b168892935a1c2c4d6df1f2a4409621767a7f61a74a196a5892a5495f24a5a8b176d24a915a7f648ed2d42e93a7f2a59a274a91fda2ab20a24cc3768cd2748517562b9))
(k 7 10 0xed2c4bd2225888fc4488c95561118ec7c8e9f3135a88124b1116af92228fb0cb16691107f3296b1d4b44bcad89cd49a87f3c87919b5388c957a2a53509d4b66b13186215631917a4c8d62ad0e6682f66acd4ec95dad1))
(br 106
(br 122
(br 98
(k 6 10 0x1bcab21a871095060a8594155e2e2052197845cf29d414308a0d0d032fb697c205862b6674250e49a0c8282ec85564981be2e7941502b9)
(k 7 14 0xed5dcec4949aae65e9330c849da204a1929724992527430a5440ae5870b0de559862429ac94fb25f1712f4ed0e559261bd734130cf22c44bcde49902b984849d0410679a0b0d3a7f0b11e6ae26b0ba192525efb0ce4ebb4409da2c7674ae6b1766884cecaba4aa1c2c2629ed5d41ad88f95c5d9225ea1a744d6870b12a106f9484954d53b1f6198c2b55523eba2631749420d9a4ab0d3aa9))
(br 134
(k 7 12 0x1432875d3ec4d58b093b4a79f67689b98c711f684b14ce18a5f19a3fab8c555e8e931098f9093f88917cb90ce17eae71499da1da7f1625c8b6dfd5738a4ea63e4edaf8c515262d5c2c60a84d0e8eab18aa887f2ed02768a3a6a794245899a3f2eeae1acce47c5c4791650c47a8695233218482658a38a4ccec3)
(br 125
(k 7 12 0xa91fd1926ac52aa318cd298872329ab34cea3a4c315f217c712e51f1fe6a4d5193147fa98a93168eab0ce8486d2f45cc4462be44498a5ccd4f20f9a3d5c8f1fd2a06738cd41c66b1966b0c1e68e23cfe334b10c6795dc5c45e322545eae66a2a492a625ccd44eaa29aa5b19368a92a3350b936c65da26b5515120cf4a8cc43eb15f215b35464465519ab16132f)
(k 5 8 0x55a16f12821e49d42cfa1f49ea629d61be4494c990c245c917788933245592643cd61319))))
(br 86
(br 85
(k 7 13 0x1f62030b6284ea1296a3f434bda24b45acbc4399a898fb4051397b152615f8fb4622f9079628c57c884c061626c92b441f691a9c0622bd1251621d50e4ec749168bb47885ac4df244d2584897cb43c99b2516af92623499b1180897d253524a899176687cc065e7716a3352f44cb196c9deac9)
(k 6 11 0x669a285ac480a1276a1a78af42c51e78a2ec91a24366a85a2227697b45da0c5a3be480c2ced1da8bc3462a2e859da88bc57a404809ea8bbc5928712f44d7a3e4ed868c517a6299de23353a93))
(br 136
(k 7 10 0x13a4796255b341c4a94656a7684e9c4a913a47c659ac32a6789724c936bd066aad922d42e84ccae0a9d0fecd6184593a4cd4d7b0108cbb56209b2126397ca443d4c995e8b5265563b43faf44eb3586d1)
(br 76
(k 7 10 0x23ac93b47688eb160aab0d1768a96497a4158b1728e3150e908c53d62e82b0c1564788f2aceec5274bd808c311ec97ac2c5e8a9768c320a9d216bd808ed68885b0c30d3aa97a8504adc84a0c05eb0512b809a22fe7da75eac310141535958f968af41f5094ae020baab7ab258b2f)
(k 6 9 0x19a6942c66bb4978f58b82460a4abd484b1616c9102648cd8e880d64274d3353260a4bdda8f83b5054ebd49a90242592c520a76ae616c3))))))
(br 97
(br 125
(k 7 10 0x16a8112aa53b43d5a20932fcbd8a7ca648192a5484ea556a15303768852a57a4b4254b99aaf4558f212aab968834b44192b354eb34254b912a5720e32ed68c441c5194092a4c4f53355213a84be5172064f5f25e9e43c93a7aa132f1f284a558a2a4bd1025e9e45da3e444f284a5572d5)
(br 71
(br 104
(k 6 8 0x3d440a6a528cd2963a2946692aab76c945d8b3bd6862a2a1a6af50b93c93aed8fbcc5888fa54b1668cd50c84c7c95a3f21528b105966a953b11)
(k 7 11 0x1771912a35476cde064c46acb5f30b0958283891af32ce45b546acac283377989522c6d6ac0c4094a798a5205ab177a90520ad586ae47a89d4248b40d1d11686a062d4c92965705040bc657179283d50d5594a6d2865297250e168b14a8109d7ca320e2ab86a55aac5))
(k 6 10 0xf945e6ef3095a7552d5117799172a482c35aab917a90a1a9b8868ff0595890a0a3fbd44092a54c642e6428292b2b02967af94ea131f6ab14938b90e254a8e3fa7622152571fde6d1)))
(br 132
(k 7 9 0x6497b25043c34ab7c9432267daaca1c357aad056a5255af5a31114348d2a48c9320cee063a9aac7c97b2f7d88324c86a0445cf655a5572286ab126418fb50cc6f9143318fb2472d43556951f6bd62b5426c63172559aa7745c89be5ea3d47aac44daf5a2f3)
(br 60
(br 121
(k 6 8 0x1b51e4d8769b57235490bb5174a89945df2f5088a664a4d52d669135e823a3c559372509ad9c9e3bc4dda23cb914347aadead1)
(k 7 12 0x4adf25eb146297a76b442058a689da648f517ac5345332505cac47daada311043becd121a9911368829535a98a5a194df6ab7c8559e2d14343e51155bed7a434fb44c3ee2e858246a6fb5590348d133ee5f7576ab4a186d818837c8ed45d2a22e26eab45ea66320c9a90e55c0c937d8950ab9295176a2f0d10355a2efb5c91723c45d4b2b24655c7c7c95614d038b8f997bed8ad5))
(k 7 10 0xbd629a2990b12ada31110d23e0c7537daadf276868a2e76c34f15eab44aa063e4ab4bd177d8fb12691c35035c88ba5efb62b541aa7ca065a91376a2e957a82c5ea4dcdc254cd559625ec7c55c4da2f3)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [] [91, 103, 107, 95] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4) h3 h15
