import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H4.R1.H1`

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

def rootR109 : Nat := 0x3100000000000000000000000000
def rootB109 : Nat := 0x2000000000000000000000000000004104000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val = 217 ∨ x.val ∈ ([86, 98, 92] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 90
(br 142
(br 121
(br 83
(k 9 14 0x19c2a34338a5c6f92e47d16cf0bb93c1c25d0245d1f175561bf1b3fd1a2356e4b5294dc52ea2ff1f2919671b93881c7d0769825d56948f98d9ac544ff99a0693c7c54a4eb334bd41e31f26eff459121ea88c7c88b7c9ba4e22e32ff40847deb391be7f9558fc451a2243fd1f40c6427d0244c9cd3137256ffb38ffaa845aacf18fa34be4a4cf22693a6edf2aa2a28312e7b22e86ff1124451a45c7cd2eb088b3e4e3adfe22477be4eb1d66fb3e863c46f893be5de22c7f34e0e811e28d0fe69a74d6146811f29d0ef519d6698eb93a063adfe5d5083fc5c5497675c1c5184de0f2d1e4bb275983d956eb28c3c5d64dc46aae661574381a2c18d123bd2732a74919f2938ab1ec559c5d69f0812a8a945a5a3e52724f113c838aad1abb8fa1c25c88c8cf97789d222eb1113c9e24ebe5be40c99a060ce8d6fd34aa88d6f81c6569ba3632eb7f9031fe81d3451911698f127607230da40cf14693af909d818717f893a7622eb8fa6c6989b3bd194b9e223eb734d19818699843fd2c9ec0c82b7cba0c63d835338678cbfc1fcd34acda5246a49c81a2cd31c71b9ec140b28d1b6aa24eff22e93b8cef9ec24a8a6e9495637d038d9fef5a691f23f0344c40cd383be48fa46236b79ba062dc8fb4e0e7fbd67212f332129cb4c8fbac77c6c978b7678d38fc0c2675146e0adf12e4489d34d0e37c6799d06237052a2f13fc9e4aa5)
(br 91
(k 9 16 0x8b102469373c59a970979f878a959e11af512e83ab64ad073fb34679c6a52c8df182732a4939ea41d9a9f0cd1ccea9723646cd33c67e12584a0b2b12d399a70738e4e4961ea535a0c3f91739887c4cef045a0c7d0e2228d548731becd1be505de43ccb212ef5589fc4de2719ac43d96718a983d546687791d0f434b8e317cef1c638e0f551de23478a6e692fc7d46554aabe55123e81a0e41cef84d3443e2622e0e43d378fce438d4327939564ca28c93a367f37e560e655c257b2552a240ce69902871fc3291f33c928b099bbc77a6ecf47d167352849d9e5dcdc67a0c42511a28f94466e33c44aee36ef5188f9dea5099c6d3777be4518fe5d90f39c1d3e3bc8499617ccb83a264249fa4689c45df45087a0c9f97e0e41d9637d0f89ca496a267c8679951388983374b87f1071552f9073f3be12a30bb83a7c41d3f3be1297719f46592b71a0e465de2242ea0c83a3e779030ff272fa05ea2134d0cf419743ab04fa0816992727cef43ce6832269490744d0278841c9dc67f0da38cfe1fd02304fa97529072722ebe41952e414f95193347ce669cdc28cd31fd0225a69be4cb290cf658f933cbaf143a843e4c13e8ea53cef37d0f1113e6673710391a1e9bc7ce62246b4ccef1de4944bbbeab0f12599b7c234896f83c9828939c7d56226df22692c3c4691245c7de21473f49dc69b)
(br 75
(k 9 15 0x10d0271304559024e95b33c956626c9bc65962cc7b11a3fb2c2ac9d358fa23281599c45993a1ad56c18989b46452ce5250cd26ece26d664f5193e9c43e88d1f67ac171c3c44c1f4e3374189d142388a949cfb293c4508e21c4a949cfb3765b3c2a5199b81c66e83899254ad134dd3621f192cf252333709d4987f40c4d66df07b1c43890f4fe261c66ecf4193750d3626e1f4be673048ca6e26e867171bfc978e3879fe0e32fa8c16681969263eb2c4e8cb3eb04fe28c166a2cb0a32f9967d4684fa8cb325239b2d5238c7193a6b0d63348765d554313e39893cfd024e8bb7f9c67d049cde7d2a2cd40882cfc650868143acce3072220ffa0b3c7fa0c9b13d33e123fcf925b09a6891a4f453fd37889f4ce21ef910249e324cd3f2ae1f0910e4d95324e87cdcfb116583e8e6409c7070fb110e33e8a2933719f633095184e66f073fc9b9564b5367f9373fcfb1124eb7a664ccfa27ee32ae1e1575550c7d96c24e2ef)
(k 9 15 0xbb1032aaeb8f8f54dda69b11f20e7f9391947e06cb1fe4d8ab22296cfca514655a1ef993a2e142bb1024e89fa827d71a8e0e24ecb1233e4389f27f93a1e69aac13a7d91a1226e7d2860e4fd2747d33223377ca8d0eef050435c3d0eef1fe24c479b843be5de83559174dc919f2ef51860aac77a3e6f23f372568f82ca4ca0c7e6e67092d0c4fdde92c7d56874d816392c9cfea507d939273388ba94fe9d12593a2e898a99ba4c9b89ba95e21fd569b59b7c598759fe718f8f977859d660bbb3ace4b0f3fc1372587c7c8894a43df2ef43877c4441888bbdf260833c65670f0832e8df60bfe6e304928f99b878c942347d7ccddbe2568fa3447d1b37608eb304e29b182a18a53e4c19b8c11d6ff95a0c2064a8892547e1eb322221e1cda7095290f223377cbbe4e43d273ac549d7670cd2a5468792d24e4e2a5272347175d54938ff75d0c28d061d6818c92520cfe3ace2b3232549de24a733064ea10be4de4e14727778bb3ad0f2a527176878a393bbc922343fa32832333717687bbc23277b8d464dcef5d919759293fd3793d34ba0ff8cd6c93a33370ff93976ef888672747317620e4e87ca4ad977371d64dd76ff38ce27d83a7c958b332e3e3fdde1424f8ff49946ef32c44926b30ce4f84ebbd4627566839387fbbccb2cc4f94627c93a8c8e839b8a322c52854a2c933eca44dc9ba243ea0d4628a9b9f53e52c49cfb37499cc418832cd4a1c4ef13e49c9cfa9d0fa508e628576ff83877a244f946830a344c7c4f9ac49d468f8712a4ff27493a1f3783a26658a34cc51c9dde7d182226eb40cba3c53e41cef51a845484de4ea33282a64b0f78acd0ecf))))
(br 96
(k 9 15 0x674e48ca6f4341c1f49b9b8bd075a1a5ce229596af1295b894956b78984950e9d5f81bce2a31424baddc641c4cc5553ed38fa26770ee1f4a11c55ee30389cd3e57afdfe3fcb309325ca3a19670713326767a88a11de831323e546273d1518d8772cca194c960ae717e27c9b7f8872166991a832cca30be41a7e0e33c2353a23536bf13e256a1a72710bd579bf374d88d4dd7eff17a518872357e2968ca04a594b9c9c441a353f078685f89f1ce839bc8fa0e774e90c5f9074f96c49936af15e4f97e45c4fc1e1a24dfe11a44c7d564f1fe1a71f41d3e678464e2469a69f26d7e7319e10e46a749b5fc0e12eb1021be9b4691b10f9493a9bc7c52e8650d1a2fc9719ea30feb39396e69c1ca191f5b8bf2dda64dc4cfa24eff05f95f272dc508fae78d89739d377fcac46c9d418870df2c9292750e83a18a535869a1d661663f9a69d0e33f96e9710e67a8cfb070a125c8d1ddce46c5b9a64dc54598b733d422c937399b8ab10ea111a3ea5c3e92e9d1564ea6e1f13b682dce78d8cb26e4ba6dff2b0873e8875b89f21e81aad1a17c43b2c88cdd371f0973e883a187d20c3fd0f514686d12e7d33c39a1d6e4a43fe96818e68769c1eaa25c13743c9d3e4bacc1a6873aa849b09f37d063a94b4dc415294fadd023d1a616e77528bf2bcb750881adcbf12981b7d366d26a0e643c1d3793843afda64da764a13e4186fccca2abb274d84dcdc83b891320ea27902fc9cd359869a7c973b8b713ed341a045f90e37d36544699cc8740a744994349d0e43d29127518df4d90f4bd44d224c9728cb7146d3409f41377faac970ff9ba7cee22687a5cfa1d693afc4e66eff43c65b7c879be4b1274cd0f9ba7d361be6921e679be6141a361af9)
(br 111
(br 122
(k 9 17 0x20a32ca77f93b4ae0e102a7898ff3c424d9641d0653c6d133f849c4c3b8873fb2c33ceb41ea27c8b32267fb3d07294f93fa0e8645d0314b135b8a0c4c9bc1dde2cc28689d45e29b9f427cfa6f10624cfa49d674b1262ad1a4e8939de9323493a76823fceb41c4991b0520e65d2ea259c497426cb25489ba4c7f156ef1fe9b3c82975122be45496ea8a951219659a4c7fa9c21d965454e2f9fc5f8be46d034194eb726e24ca0aa3534de0eef40896ca449c6c5b9373716e4d8b72ea0c3f9524db2c24d2f5c66e12d499234fc6c49a6224df33783bbcfa26f0740c3e8e62acbf1b20e81a6e5585f7fd040beff9f8b78dbc4a1a4e77853c6d373fcbaf92568387fcaca1c1d064351f53883a04869437fa0e5965d451b4d123039945573744859859418594d9b45487f0b29b4ea254a26c3fe829187fbc473236ab2da2420d4a25ca32f9133fd3632c9b20d56591564ddfea94681fe0f1b2a67fd04a69d67f83fa1e26f11de5bc8c21e0e89a860ff0726eff9388747cab7786727c975b904a18ab4684fc1c9ba86ff9395344c4fc1dde40d6e5b40ce454d3f48c54853bbcb74089b2ccaeaa31f52bc62621cef0d2a924e46e967f8389b95727040913518bbc42a54e29d3e0daa949c6e0a236a923eb708394a3627f298291fa0d0e072509b4f89f2e855a5c2aea28912e4d93e7d348578eb55a7491a2a7588783a8ca19433b84351a5c7f9d67783f9be0e9f4083fa749b13a975889192e731369d1de3fd96ab19e33e0e4b93e15d4e1d6a75596c22f517595144cff6795183cad1a71)
(br 124
(k 9 14 0xb726c9aa4f1126e26d9650c14d1a4cd3755286635382ebc53726e4b9367d2235541bfc82a5a938ab9c8892343ea6e6e6584daacf124e4e90e652235553c7c1cc812747d2e859aa6819c93920c5290ea7a183e975390ff4194f434687d1465f16651927370a52e87f32851975113ea0c3fa9e4f070b714b4190553846bac499f4af9bc9c8fa6620ca713a57cde4e9ba6859a0f4b23687a0c50dcea711acb1022ad124991a5b855a248d1d537379c88dcd49bc9e230d0938d94320e81a1cfe1d65fa3e2bd6621e0f4b0ee5393e2cca728cab448eb41927374164e2bc47e0aa55b89d04395743368594e8eb1f14347d564ec0d37252920f240d548da5a27de227c939b9f69a47e724c498a3f23165535453ecdc26c95a2a8faacf223eaf408938dd56221d45194ecd14596853d1646878381f50e9d1373397124a5c444fa4dc8741a7ca9a669b15553e461371fa9aae1eef)
(br 120
(k 9 15 0xab11a3e81ad1aeb1474de32779f4ce9707d0fa0874741badde9f041a7cab778772ae3e0fe8959a948989f2ac87166a592875afc75a629f1d6ab77a7499892c7cb30d3311138fbaea258c4c6a33324a8fd4cce494714ea6cba8499744b93f4d9c62623f3f1361a5124fcaf4088326c2255293936b347d4b410ba2055e1d53629c9b0bab347d4b5192c148f9194d82367e9b1372b4184eabc4690e9b658a6a7c44906b7077519314fbac4f8a344926af26228c9d32871aa9313ea1c3b93147d0e5356e9b77820d6ea50a53394357a7e930fe9d043cfce29ca6e270b13e4d875d8d4e26293658cb29c3a91a9ba18759c45588d4db2c50ca1bace21fc7b28681a6a9c2ac9f2e8cf2c6a1bace24c55512e2f9365913e4b9f69a839584fd4e27ea74b8354dd0c5792e4d9f41dd269ccc626ff12e27c44ca7448cf38d4444d2e4f99c9d4384b9c4558d28914342c85d8cce24c9f8d838a5ca30e22aa9ea28110627cab3894d0be350be8d8cf2aea27153a3492853aace29d7581563da88fa692a2a695119dd67519615453a6e6726f4d1567175a343ac713aa75360bd1a4e27d07134a2433a3238925918872ad0b27319759192dd0ba6a055f0d)
(k 8 14 0x44c5f94e0eb314dc3483a261c4a1cdd134d898c4489907a1a070d53bfc599565194e286ab4d81c69315898468b32e8e36d2869494d1c6927d8390726f4d8689325c5194e55a24838ee53a9493acc8690355a6e4b0523229ca1a6c26e867921610f4b39e869d86839cea8c9c427c9741cac0671c61aab2ed06157334dcdc8c88308d12471a5a334311a4090649cde1aa77f89f28caa93746e9250e7271043a7719a285553e8329dfe24b0b4ec445393e5184f9d4a5a869b94e818c84f94b51a0e1629c232546973950d0ea325c466729f3881c6a32b4dc2a2835195153ce51b0d83baca0a721f6224b539029a1eab3f4e8b78d9414e4aad144b87d4f9461cceb49cdc295261d53f1b13a514a2a750e2ab454dc3fa8a9d3ec460eef))))
(br 101
(br 119
(k 9 14 0x4443c68f0b1159bbfc514399f2ab9690b4566e22a67c2de215396c250b286102631d4ab9bbfd5f571e23fe86919c610f2326e5bb8d5e27483b8cab26ecf10b41e724259a224ab8aa1d4644471c249b93aa99c7074bcfc0e7530cf519273707328c939ba469d38e0e20ca19c6ab09ca229da98cf24cabb19cc8a8a99cce3448a1aad4aaf7f810292a4ea624c40a5dc71910271cb6132707da6a721367721c9babe1625c33d174bd14e384ccc1cd3a0e6a52856e2a4cf11533d4ab7458cf1dc3b9d4378a15f9cc9385f9cc7d839fc349373999a4dccf5299d260f9ab9dc408fa4554a1cc7d3fd351733d4613a4688d2dcd64988d2259e730a19ddfe7f558a52463e54245d465b8f948d4a1fc6b55a244554a3aa2d5f1b11585911b1a6614a731fc8b2be362bc971394da341d536b7788454eaaf2728ba5dc61cd23089579254bb8d570f)
(k 9 14 0x4540e2aba1a0e9ca9b27022557433f917031028a8ab4488b52abc7f88b878cf14f1f1464bc1cff12f0f3f9072fccf43c81a1eff468a7206bf21a9bc3c0eeafa5a0644e1eff4d825d1f828cf9bc4c48d5597a3f030a78da0638d3f40d2f0725255a1a28489a67394466f0f5bbe454a4e2a4338ff27052ca55252e4e978383fc6c4bc9c8d94b81cbc42d179b90b2830394891a06a78dcfd6e0b14e937271274e91b16f374492f1757881a6c1c4d29712e22d62a907f4ba044e61a29ca98da3440e7e42c81c9e462352e10f272c48d83a757e24f0d12e9f88d99c4ca589325aa311a58a764f070895788923546163274ec2c25cfa8695642c8d24ab14ec0d9e50ca9143a0a9612763274e72713a4995553c6c4e8875583f916874d94f030a1c9d3a4dabdfef520605f26e073f09fa5c3aa2e262a4cd26e072f24e9f8ce45c7d6e1f31f14326c50ade3f130879f847d128123e8793c2d5e454f90ea47d0f3f23657c2c49d2e5b8938973f43c0d7e09d43a8c5093aaf1124e83ea8659468538750b65d50cfc8b0ea9d43c0d9e04699d2ecd09d2ae9ca352e0e28d5ba6c55893a745ba32974085d11338d2e714e45fc94eaaf878931160ee50cce8d558398cf2749b3c58d439389d07f9f9169b81a1c89a4e224812868d24e361a48123606a70893e5423e450a1ccfa98a126e261ec8913acfa1abdfef1))
(br 91
(br 119
(k 9 17 0x4ae2af90e655c249b8a533c8978c2c54e0e446460871d4bd35bc4ab33e2624a83c25c633433e864464737212ab14d14b438593b2ae26f145888b3c45441c257a0cd85a0d0e8117ae3212ab51cfc7895622b371124db8c5283ad3512f18589593991c55137c8a1aace384abc4b851cdcf93c59a12e6911a7311aab11346bc5ea25c66d4c536a6732ac25cfae384aec21ca6a6de27c89712f531cca69ce4bb8e133313b4f9422667320d2e3e5631763e4e7534ce6e1129b26297285257889727a893e4a9a47252471155c3c57909398733a852a0e739d93b07d399d47a94aa141853906670a7668fabb0fa295062fa8c1a6622acee2acd63883c8e3093e9cd1a29c5054e55aec53449529420d7671eb31559cc49484d34a13986b55abc529414de2e3e4c66796f55a8d1219aa7294529d43ea5f4d1524f54a3354f3b0f152b3c5d99e53aad171b)
(br 122
(k 8 13 0xf146d4286a0c4350653a8c5f8bf1e2cf41d0c1e29cabd2734cee49c5193f37045a5b3751b3d0646c8b142d35f839c9d370b27e33c78cfd4e29ca125c9b5f83894e8b34e3f0325a818a119eab2e867a5c9b389032a2f1978d34fc5067ef192878a1b3b11f52ca4819a634e3eab14a46b3e72252225572f8dc4c52cbf9d90e25a17c879fa8c4399ebb067996969fa2c27d7633d2d939cc27e5fdc50ed39b896ac450ca1418a11f5473f15339946285072713f17e3ea2e830314a50b4e522972714f0314624e9ca0542d386841a8ca70895197c5194e34ca32fcfc5354f419a60a31cea317a582a4f6539a751829fc4694e50afc1fd061dc711f54649c7f39a7e3707)
(k 9 15 0xa53b94244c5f1c4fb0711a52a9c25cfa14e92c254ae314253afc558bf869c69b0bf1a71fad82069b38b8e7e29d130fb150af26e7d71cfe365050d14a3e9747183853a0f1b13d8faac46ada1368d9e91b12e5f1c4fae324e8195f0da6844b34af12740cea9b16714f438da6e2ba4ba074371a964b0511298841a94873291f1024a4a743c1eaa08a8921e1a26e294af1f5c7051424dcfb29142cf03ecde0e872e93708143c1c558ab438cf2ae6f1323e94889a3ea5558449430747d0e650af9b9071430f43c36721373726e86a1c419134b94ecf1374491320ca74091314f1f46aae2238c29d461ce662bc9b71c7c38d4b5563f0308dd559a55469c350e27c5f0922ea0cfb07a691f13e4bafc44ca6b8d1250abc93a062530336a6c5249ba3f598293747d56a520e2fc55c7e068792be426c4dafe162fc29c9b9fd0e06142bf10ea714e38a1681a1e9b86897a2f310a327e37372164fe069b038c3512af71833d3fa1cdc21e06a711240d0e5788d45536979c48193f11744abe6e112af26ce240d4f398f93f1122f5172f11245c6c5494a509749f8875395250d2e40d0d15f434d9c44487ca7e875390f2fccd08a3aabd2e3e53f2469f9f245ceaaf5089f86787a353611c57a1e6b2849b27e579171f52ce62628a549a444d0f27e8fc0d4222ea15788922681a1e97226818bf879ed36751035f93f3e63e25e1e27c976691338d5e8110e44cadaa3172a2a0c7e0a38ca726c71906539373f33d1f81898d8d1326d1f87a964af1)))
(br 81
(br 119
(k 8 13 0x1f6931b06a174f24480a29f1be6e33c7fa4c6cfb4d2868f94347d13390838b8af9b9434c4534fb1573848e869ba62f1286a4a63153b843a24cf24641a6eeb1031526e678f14dd0ef59c93746e4b0b025e334da993a1d6775581952e679d7191c6e79282259a0fb558ab9e37092168d88dd5446eab091558da6f0b2389baaaf913f49dcf098f9152751b032937671368b8acdc93a5a22b1b73c2447e7e2751ba1a6223e8146eaa2374d22a8733e6ef93ec441cdd60e68d2059a2127752881444f92a68dc2484b8cfa50cb19a7370e739a74e31377ac6c4ad5ba29418da6eeb8b8cd0de274ee1949d41bac0df4559d028d9c67d5e86f26e730e60df370df2393a7452c6d9e0df270fb3f4242054249d113ed144493e219311f4a137cdc39a724dd2393a750f07)
(k 9 14 0x11a439d61314697c7f4952f7a84389d81bc481bd4818d3868bd24e819290d88bae3ea70ada62a710238ace2e24b178292b45d3747e1624b1f1275392559c5dea23692c9df21a685acca70899ca2234e4a425113888926e87598bd4d87cce51153c7dd6af206858a542d66539f21e32540c4dd070b7a9274444961737232434f1274e25490d13786c6d1aa775b3c4183ec1433d062fd2ea219e7d14d3e97c4399e8310ea74687f29c59852c150617c834dcfa9f0fe23e7d4f94e8711ba59050df3713b4b43b3e4e6988d2a4388a11f553294341fea2699054a64e234be2a42ce7e9693b27296d343a9c598ee24e7d2f8a956c4a50d829fc21cba92c2d0621a8fc14e29f25a1fc71a59370d22e91a83151349c68613b2d8587c9e52d0a141ca42369a9caa30d14b2e8591c67292a764ecf7a85897a4697c949434093734cbe49c4093ad3378469bc46b4e3ea7119233253b8869f4be4a494c6486d2ce241a7dd7071360ff1b718f94463e21d1f1529f2727f83842d5e3fb8c4ccd349c85a4e69bae3e49c7f34d3e7709f9392e2bc85a95125150eb317a1a54a9b92856e06919d70d20a78856d02af4bc9f86acc8a92708b9cbad0b78a0b1f2164fc8ac6e0a1f49b81b8c17a77069d25514091a6f27dd627d29103a6aa29cc350f0738871a342363eeb11f46a6c40a127cabc4960a7c9114bc56de275c5c2868157c6e1a0759647137a341bd0ed310e7f8392d4ee7))
(k 9 15 0x26c89a5c7fa9c4399f35226d317e13f1f3b92b4b82fc9733e8695bfd062fd1f92a2647c21b4b5568647e32ff53bac26c89b4df244ca781869a6c435367144c27e86a77fb9c5d871a9c46d034454f4311b25d0353a348dc2c46a22a934dce224b325aa70e74148753d0c25d7e21d4e8d0730e643a857ed37c91b2274317e4b8972ed4e8d1392fe3627d770b1768194b7f846afc9f8daa421c46aa57ed37a89710b2a52610e21b4b3ac2c1f5fea941a7c4190b34d424b9134951123552bf0a543852e1b1950d1a3fd52a7758bf33c204fa758b1234cf7a8ef3ac67bd51659a74a18cd1a687738cd21dde27421da70d47dea204a59395ea2413d034097a8b0d32fa343fe1a8775a9c39ceb3d696286e7166a1bac8b8e671bbe121eabb1d6b3438f544d031cc3fcfae346866bbc39bd48190639bad62970829f67e2ec9750e962cc730e671bfdce2127321c2eca6418e6719f5de2ed1b2372312e832729392758a3e737a8aa90eff119a1ca48789cc2e970d035c3d4ba99cc8da522174b868812765e42ca74a43ac3632b375a7ce307)))))))
(br 121
(br 122
(br 130
(k 9 15 0x49cd3133a88969fc7c9666728e4e2825f69a045d8a0a7a4697da619e4eab0974fe82136539bc6594e7f141b39d25f469451f4a10a12fa0c9b29df212e7ccdc9b102a74f88da7e96d44a2c84409272369b9cd4a9f0cd4dc46aad134115193a360c2a796be63eb713e2dc9723ea334d022ec47d4ed39488716e4f9ce4208da2adc4b68a9f0539a71fa0925a8a0427e5a25c429029f66ca64f0716e214969f64e28c89a5c44e7f0911b3323f030a329d1a4faa67c879154a9ac24a99e824b6524b52984c9d022268fa6e8d2268fa6eb70a0d9cd644d373e89f8fc9ce6cf142428971f69f3e850937373ec5b9295064f1316e4dc7ce62dd4316e53c7c5396f132a2948b3a095123f2d53c9d0250cfb2cc49df65994f231124a92d0a7a8d351b1f558ab27c4dd06b70f693acc529f2112ab9e89397e9a05fa6c7d1aa78db7c24f5134e3e03fa96a2a78d85593e4d833c9d4f1fa088da7f3d13e50906cd9484dbec4b8d34f9f4418e28d12e25c9f83b3642ff)
(k 9 15 0x8114e9d12eab24e5d92e3993b0712e4e95647ca737ccf8189727c9d839071f44d94f1f13e5389b29d2ee97fc8413b212a637cf637ccf29c9797cb62623e69a364ec960616ecf10292bbe1241c2060f2514345d2f06b93bbd5625e93a9c93a96ef8dc269aa50e950626544730974ed060e49d1b14e37d1f5b99f0301ce4f4da892d27683079286f99f0313b1312e67bfc818ef33cdf4dc678714bbee2614e4b8e68d13e4bb344f92e9d83d945b9de29dbe4b99e8189733dfe11a7311aff2760f419088d1fc4fc1c0e707a285f29e36b707da289749d3acf14e46c9d2acfe2ad2eef84ac48992d839177d89f2268ba0e7fa18b6acf4d0b36f92e28c4eacd9e19a1c4bb074f96e4e29da621289b3d0722624f4d1472d83d0417d2783a7d6e1fc4dbfc1fe399fc758faa9073298951c4d61fd072783a7c899f644d36df29a41e5aa720ea184de0e9f25ca70be3ea0e4ecf07d4d8be44d2e4ac3ec0d13678939f428cfacd0a3418711f5164bcb60eb7588df212cf29c41e5a41d2ba1854e2683cb45193efb939fc7fa6c4f90753b4c13653c0e7a96820c5d399033d20640e9a7d0832ecb5624fadc419073fcfa44c9793f0796aa54b2914e14e5bc963e24ecf2dc4ec962613a66a9b2723e2dda614149a3e9d93c942ed278fa4b2d838a1ca52d0699f439a368a4953a14d7d9fc96adc53b4e53070b32532d93b3c34c9d929332df2796bbe12f9))
(br 102
(br 130
(k 8 13 0x10247d257884dc95c6b323e1e325137286831f59855bed077fa1c0e3af9fe5a2a471235219f88193894c1d2b0699f883b8cff257b893c1c19e52234a49c65b131965587b50851e4e549a567258785f20dfe9709b91a1e7f893a0c07f2ea0e4ef795893acc1fd064d89b0ff2759bde4a3e49397c3fa8449cce3e4f110ae37ba6c7b8a2bdd3693ace3e3fd214947fd0c38d2126e7fc44fa8d0a33e906a905f20d25409ff2783a7c5593e4d893a0425e1e24e4eab24f1b59851acc235569b8f84ba06264dcb3111968f99388d1c642ab7db7c4fa8627c559fc94a36f7958972ec7f0fb0f12e46b7e260ae7c8bb4f9f427cfb45051be4b6a7cfb2983856d3717d3e7d14a51a24207372066fd14e63e428d05e255a6e3eb7)
(k 9 14 0xbd23f3527c3ed2e52bfc52a26b709f878cb7f8b326dee5bca427c4fbdc4fadd4b2516e7b89f25dfe25cf771871ac41fe4f4d77849d294bb8cef879273fcef7d92744c93bec9f09f71bdc4f92794c1c89a0eb71c6ef9687b0e39389f7b96e46ce377d6477a3671ac4879ee779535baf42cc9b7b8a52049b5bca64a44d250a577c6c3ee1e44d2b5baac5291a1fdee25ca57784bbbc46bdd3ee30977189f25dde25df6ff9ac242cc3ed56ff438fb1f6a30eb55a6c49936b36f91341c23545839f47fd0ca1a6e3895207193cdcdf2b8df558711ef2740acc3f89bcd61e157356f9fefb4b859b7c4d88159c94255d63dc43e5255bad3626d671f286286939f4b39b83eaa44a9ff4349e8a92c1d3e2ac55a6c26c9fa18fa32c7ba6e3f2328637c96c9e564fcdf89a5c50d060ae5dcdc7bac3453ec1d6f1120e16e93c1e223bc6f9f626c958fc440feab7d8ab27c9b067558339a5374fa563f0f0879cc9726cab5bc4e6a3bc4a9362aca4a6e977d91b1033777c3c49d376f855a6edf7dc4488827d1a1f56f119b8408fa286814a9fc328fab794c1e5af9))
(br 130
(br 127
(k 9 14 0x29c3aa6c3a54e3053f4d8e947c67ca52a69252909194853653a94b691984890a6ca75288c9277dc2429c834fa94bb4d09b29c9a4a8839831909bb05364abec29d9e26d831fa2847e425118440cf78ca42a71d283528a1a6c29e3e26e864d2327d89b21c5f8fa5449e8649df70914e1f7210ce30c649aa5a687bcac2954e4dc654311b19625d4f278cba40c1a2c9e321a614a9f2ae7e8324e9f90e6f92e9b90beeda8d1562547d97c834b846a5d3625ca5276a295d51642294979a9a54ebd0875593608769a6c439ee9f29cf621ca7448fb1277d97c831be389d2a717a1f6a1c251a9b4b87da0ca111b1be4bd448b34a9d9e12e8326c2e8df429d2a711f46d4e7b0ab418874d9271278cd0d1f3a54e8d0850e68d0e7374d842927749a434975061fc6737d4e9f52cf42359e41ce35d8df0d34494a3da1d3638c46506cf4b8fb4ac47d2b7bd344f66e0fe6917506465454f67656c4dcdc93a0e5217d3720e9aa5038cfe5649c2f9073f7d921465c697046cdd761176d9f819ca6bb1cc8393c1d3e7d)
(k 9 15 0x11947c21e3f2d0d33d16e7b9f4305be0fa998c18fcdca79339b8c18fd156e7323e5386b50c39c7d6e1d460a7a3ed1f969a47c91f60a35beab16e6f92b4951f3392547deef109b7b8df4b90747cdf53883a1e9737c83a3e6fa9c87a3e7887f47dc64b48dc6502b74687f25cdf1bea77c8398831fcd22ecf4418fe2e9032d0e63dd0637ce353a341cce3268739b8f74187badcd32f9f53e13649566df08351926cf05f9b93626ecf418cf65a5c0ff2555902a720e7d86796e7d16e9b9b8cf2dd060812acbeb733d9641d19069d35571f3a54e8d26e53ada20d37968ab4b64af9107399020aa73126399f4b30e69b9b89b1e240ace4a24c3de5692bc47d9cc814188153a7e4ea527e3993f9686d4b48d1e23055671a6c5991a5e840ace7a3a4b3969a4a515194a5a7d8791b052a04ab3f9768dc9d4e08b2743c5165a871364b9f44a64e46d273ebe449d0f559e211f39c9d0f4d83fa3f2746d0f5288f9773746ce33ea356e2ec5292f0f0a7a9a827c8fa2354b2714e3ec6c968fa46c93528674b496983274b9cd9e25a2354a2347b3ea045b8674b52e23e8d4d9cc9f853936699e97a1ecfa29c4dd051af16fc4c29e1fe86ab469137c93e19659c942049691aab4bc4c2344d91b3d4bb8e1e26cb316d3ecac4cd538c85997c9f0714b8b34f9f656811665396e4ec5f4f94d0b387cf50a13d464fa5f21e9b4bb8dee16653c6c929279ea5a4f92b44c4bbed1a29cb34645da4f133ed0e3ec93cac234714bc4cfa8112716793a5e267d9cd9f09))
(br 146
(k 9 13 0x43c5352d2f5561d4b14ec444b4a196612b378fa7622f90969a62213b277c8b70e64e9f3271622dd7b0f1e2df4dc4c4f90226ca75e8a19a693d644f652166df559a426cd34e87ba6cd35ed162233c6f92d2759e2ac9c4e9ee445be9b34df2eb226a690344d3a47cb712e5b9d6274e393c3dd224f1f059a3e9d4b64f0713b137ca94539a638dee49c4dcfd6e29c93aace346dde1cc58a959e19ea715629d2771a9441e5255a1c83899a7cf9779ccba0e74b1570f29a444ba8116e43d2e67ac446dde7b8e393893bbda638c71bdc59b3c74a86efa58891c69b484871eeb387a967a0b71334bbbd27a9a0487893a95deab24e49df225c3e4ff2752b8e5a43ccf206399c45392e8190f438e67f27e97a06294b187a6c4f99e3e50e4d8cf27c97a9d4b270b14b8f94384fc44f939853d2c29e9687c9c33a5d4aef4e853a9425dde7314f1b14e779369d14e5b8d32969777d0c2ad6e14ea513a9777ba40ab93cbd4e4b88513a34c9d9e4dacd7b09)
(k 9 18 0x43c9b1d2ff44c14ea533c2c8e934a5dff191566792e11ac111f4de4e235ff454d829e3f4575c44113599f70f1f6ff4b89744c1cd2efb2cd9e0e6831569b5b851b04a5146cf112b7095234e62ac7d92a41bfcd2970735b8fb4ba6dde2ccef1fee91d3230ff2ccd31953c2412f4109d1f52ebd2c6262c5d60b3a7c652b0573dcfb3709d748faef0692352e17cb7938b333d766f84ba4eef166df4d88d12eb7176ef1374bb3c499364b96edf3ec4c12e6f93eb31ee50e4e8ba9e3213e4d8815995757d2753b7e5653c3e89320566df33e2650c4a53e7d14e4fd160eeb888ef20e9bc3c9ba3e0733ecde224dd1f1664187f53838d375b9f48360c1d4b270b30ab4f9be9b8fbadf233c71bdc71adc2f99627d0621d3a27dc70716e274ab43bbc458fe43881235d6a71198390f142a5c1d6e0fb07678b0a0e7cc3c83a2ed316e4460e16e8d8bd2dde7316695a262954e7796141c2c3074199629566cf11183a7c4d9463e4748d6872947d4fbbc3e50e52a9d3a3ec4d89b35adc23582529f2ef1f221da6a7558cf2aaa6a8658459db67f071a6b6bee52294529f2ef03f8be834688d4dadc234f93fa9dc72723295838c3df627e94a6b0f33e2619f2b3ec4a61e67c4c45d279f93e294b12361ee3238f74a45b91324efb87aac465ee2c48d87a4ee32f91749c55a2674cbccf539192dc2f94e39a3446888d864e9d16e50cb6cfe4f2908ca7c8d52871589f2e38385ea548d0bd3e4b27d14a5e9f26587d2358238a744a84a9a45946844d2788a34e2ab0609f57a45d27a69277c8418e2fb2a67d88a043893522e93d354a305f2e377a5c45d4e29cb7142cf89834eb7111cc508b73eca60e444679f2737782360e9f1627d71aee132d)))))
(br 93
(br 122
(k 9 14 0x272ab89a16b737c485ff0713e07f2a53e858389713e53d343b94e855b83da849310746d0a9f6f8bf37c53a1c448fab721a4350a42cff16f073ea7dd219ea317e7fba44990e42c399fd3f0713e50c732acfedf13e5389f3e91b11b2f8e68350adcba19ea323612a733fcf61f4cd42c1c5f9fe4b60ee919e598952a883a7cab3f8236b3499b47d54b7cd229cbf13f4dd068994e1073744d9e1dca78fadc47e5a908bf29239a7c39c86367f8a3c861b0716e5f94e4dca6a54a78fa263fca8a827383b7d1b0509f235de33c13e46d34ab8dbbd4642c509de698d23bcbf39a4c3c85d4a8cd4350a9f0d3216527f8892161a8713b414738da1a7fa360e434ff0baa1c6c558ff1271ba68a10ab8da565a20a91a2429e0a8586c9c8d956ef11b8287720ca786a35be21a8327c9719a86a9c5590d2ad0653a3428e3625c82a46a78694d4349ca35568925a4b63644e1a1065d39a856ef91de22a7cbbc236463bc7317e9abf8d88190d859febf74833e2e216cf9ba0c4f9424591b1f0835092f130f98dbbd6e21496a54ff11a33d2a1532949c4dbe22f37242ff21a4965af908d9b9ff4109f9199a2f93717e1a4351b217730fe4f9be6791746d275fd8c8595246d6e27c9593c8ce74d0713985f99e959682de6e851c61a2859a11641a843b906a307167a54518bf398572167349e469f0af944fe933eca60eb1)
(br 117
(k 9 12 0x3fc3fd0d4f90d539e47791f435fe671433bd2e3bd4f090956793e3fd134b89510e9f25a3fe12975f91f26a8cbfd4e7b10943488a82434f14690d7cc7d4e1f246c3537679373c44bd17a2898c5d57090559032d8892d3362a494f185be5dea308d4a65a11b1910b94c943988ca167d09f3e9c6532d88911334bd0a3778bf58cdc425261f483b1bfc8ca161467d09f3e9c65a84ca62a27d0b0714f9d48590b1c53f112f41c52e1c53eb10ff27cbfa69454b6228d86c1c4b83ec353e25b0713e733fc539deab13f0d88896a1b073bc7f90d4b60e77a5c4352d4bafd6225c939fea710b5194e4252eef5eba4888f144485be4859d2bd929454c44aa7a2557a691073bd3e7d0fa3fd7a798a8234818884993e7d94c1c29ddea2a523bd56f996859a7c4f8838591942e2281216bd21608193a8c9f2abe433c87418774f9565149aa225553a361adf)
(k 9 15 0x10d25a5ec1c5590f37e1b050bd11246c156e05491b3f4ac15bef120e29c8d11f53c356ef917a8888591b05789111be4a62a86ac44352ebd0975b8a16fc15d27d17e28d9e085494fe939a70d11a69cb60e20e8fa8c92a7c4965a41d1fa6a856e11f53adc4a65a27c46a8c469a6a786c1d0e12f49e3671d3454d4629aa38daf49391fa289722ea9a8e5a27c93a8e37111112f4f98d892af414b93d364af925a4c62f1151851af44553f1114d96be56e25af9839cdde09f779ccab10d3eac4216b727e3e4b410ab34f92f3d87c145389729cab5b9debd74c240d25e8bd3ec55de14f0d23e5553d3ebbe221627d12e49af469be45e94b868a913e46c860ae383850a0c8aa0a86a9dbe2241a512a708344cd2971074f87d4b8975e893c1d630d08713343a9cf644cbf21c17b2734a9d120698c99c89a567b4b84194149c9e0f0574bfc2f63227c8d82846c5c8f882a5e2623e82a354eb7788a70837f94f1128c96a1a25ca19669f2524ed0521e1aa33fa1614f453fd1b0722617d462ac49c5f51c1d133b90f1294bc1d0653423eab46c4c8da1b0753addf211b8a85ecbce322e5e8899ac6e12a31e213551c6e12b70a38a8a34257b07053cd63623e813c429ebe1dca7a6c6d46236a31cc8d98c8a841a9c4287344a8e374d5bbe5decd)))
(br 79
(br 130
(br 102
(k 8 14 0x1654e8d09b598ff4950d3d8959edcf111ee1071b24af7858a13f8ff0fa92b8d5220cb338c539068d21e938832cce37b9fd0b0711b0be41c9c4688d309522cc7d3490b46d2740bd60e1079bb8c839ddcea310f8690f8f96343c1ccfa4194ea2c6c25d061f547278389b20c4291b1ccfa2571b49d03077a93328c3b9367373829c1c9b29c4ae364ad021d4a1a061a837b9254351f78adc234a97b87cc3c9bbdd3603da0cf24690d42c6c86bfd4e46cf510d3f936f75983f91b2d21650cff2910b39b9c4695228cb320ca793bd4358a621d6349d061fd66f71373992941bfe0edf)
(br 122
(k 8 12 0x49c59bdc24eb37b820ca752966f70a752bfd0b1b13f46cd38f8a6a4af92964e48c5294d204be832469b1a60be8191a9deeb711b8f8a52cc94bee4e12f27041a967b1b7fba42ce4613638cce1a21b217f9330857cc9c3a51a54a4f23485f61f252a9c4b53d27b4f50c53c9cfeb38db7c3fe4e8d8518e72748493d34fa1fe39c9c39c851a2a495ae2549bf1b0b8a56a3938712368d49dbe8123e8d88da35be256b8a564e739680e34396b7c0e29bd45bf1b0234b7428e347908712a28594bdc3e94ea68349f4349e48d749295454d2a28d9ef454284ecd240a8c7338c9e1b07)
(br 127
(k 8 11 0x3e8f729d4b2b07d8a94b1f1a67d92e1f73d1a67b9f47b8d399c34f7110739087d235438d84667e7d0a39f67f2171c1c5f9f63dc4a9ef1f242fb468d32ae33926699371c6869b86b0447d2b8492b878c108d4358283a4c830fb33867528b1a568d17f0d608793060e739390723420ca752cf636e928650c464a541cddd225c9bb061a24e7311a3ea4c4a636838383dccc9388d1c49b999cc4652a931199fa4293a0df6df)
(k 9 15 0x10d3dc789ee11f39a868d7cadc3387dc8ce64a50d6990d59ba44690f8681a61f0d749f61a65ba870d7bb042da53c35f211a26f6339bec7b9f674c358204d3c90a38c347d9f566df069acc833a84ce3ee71f6df1be73c6c46c7374c3c8d90271bde7a1cec137c81968b737c7ba1e8316e749bea7468e328c7b91b3dd47072367191f41ce37badc7db7c9f9a66f93737e3621cdf4de1ee93e83ea5220e5b074948389ba0c125072b29e3629c8349502f70731be9b2ce6e46e4ae720e20d376fbec3e846b04d3399190671ce6e7d0a76fcf636e923e1f5d220cb392bc64ea50df7d8fb528691c637df6205665d9e8f73a52b1eee31ee6fbee5a2dc879eec110f39d6671868e339cf72364563e87ba4739ee3dd3771adc7db7cfa16e609be46dd24d23626e6f0d22a888e723e71bdd6e3edbe47dd27da287c9ee255d31f25a868f937ce93ea6c929020819e88186bdce760849cdd256f81361a7974accbf94626e8622a952c2716f87d26e7374bee4eaf21e8da3e7da4a43c28cd33e8889467d4095628c4d96f152667b16e2cc9560b4ce71f222fb7392b47c4bc944194e60a2292a05ee0719eb9c46dce7ba8c27b1b22b1f7389b2328fd35252567d7baddc616e69c7c1fc20cbf2cce6851c43f9a6389f67a1cd1b1b1ce2361eab038cf6362949b1ccaf8f84d91b3d87b8dd309))))
(br 134
(br 124
(k 9 15 0x34cb74e43c902c111137cc12dc8898221cdf92954f226eaf3ac7f252b727294b4c3ae4a2f906554089b99f113e866ce4870fecf0f55b8f5699372942df41826f89b2bd6e4d3c89b8b741835acc77578f5020f749dd67fb4c26a4e5b8ff699cc69a1c37d2726a6d0a37cb725e5b97c1eedf4d82fa8da615e93a8d3334d6f3720e7ba4e34cb740a0cfb4d0a304d4d89b5381ed0653a1cd2df29ab710e41b04f221c53bfc5994eeb29687a4e4ad2748ca724e7bcde8a84a6c4dd362dc7f53b347588316ea766ac416993c9536418b71654e6942cd4858929070b1fed3266739ee9b888cd059907093990e20e83669fc1eeeb598ff41b4c39dd61ced39394b4ddee9b428939f67d1ac772cc85a4e1547f669d6830ee52e4e51d0f3dd2b49d063dca1ac620e5727929393eca1a66ff0de58d3333906f79ba6dbe750ee4d91126d4e14ef5222ff2985f444835183dd3349e9a9b5b87fcdc6f8b737e6e9b0df33cd283069bd4eb1be9b2899e4ccd348d0ea7428269d62ac877f9dc95a5e2724dad8df16e6f9ccd30f7a2a72ff9ba6c24e698488575a0d828d)
(k 9 13 0x1ee749be60a6c6f85f1dc7160bfc749be2fd825189b3887bb04a30e2df1deb628c7141959424691fee90d2389197fb7d4eeb1be93a120e253906df7f893adc388851c417ccf4d93c1c49e0e1c5f6df7a834e12c112753b7c858e28cc1dd649449ccd83838bd4cd6f982450712dcfa34e122dc2fcbc7f7ad35ee24e66bdc8c90a23234acce2eb10793adc9399a2cd310e2af7d8fb1dc9b1434b8f6837f8a1a0c59855418e30775b7c24e9724f07106eb7fba4eb290a7758fb15e75bdd4649ceb0cd7b9fc7f8737a883759c4939ee1461c4e7277a88c9c5d74d8394d2bc5393141d06cd26c7ba5223723a6bd56e3fc939fe46ca6c9deb070718f8837f89b20e4e1a68553820ce32983badd2b106fabdf60eab313bb88fa468afa5e999eceb311f61ecee4d8389d566af05390b41d0cf62763aa0e0e2049b9d566cd7b9270731069793ba48c883858c193a66df0f64cc3d982d34dd365387b41bddfe34c698be9b1a634d367125693a0c99a4ea70671c5256987541869ccc419a743538215a73346c50d7f69c9d6628c52ce2b314e0d3713b8671ed363eb4e3ef7146204419d6324944b686838588cced3914b4b4d34338828e4e8fd153146c1dd711))
(br 102
(k 9 15 0x42c41ac45196650e1654ca4408815b85bc6dbe2048dac60eef0e350e5241dbeff20e0ff2904b60e8394addee1cc39d350709aa0e36b704092a3ed363625a98d353571a8ddf092327788d3bc4d92541ade1e47cb328c8f9deb785bc41fcb707720d6f0b0eb3dc4aa8c85858fe286831f56f0794877c244dc77c6e9a2de530b3fc9293707328c8e9a1f4418ba92a048594c1d62f50a7468418b3357783b8694ac7c8482547da6a062a0ee4a88a944fb4d8dbbd463c51b23673093cde160faef47c1f5de818a82148d3993328cfaef29c838dd3420d0229c833d51f428a6cad1f3eca56e2524c5df0b0834dd669688dcb5df0f0ffa18758ab93a0c9b9592307da68eb370ea204832547da6c6ddf156f8a6c6d3912791ca48d83eade534514d9b89ccec3e87328d1a4ad363605541a047d256532d83be48391b3fc938b39a946ab15ba2c1c0b342934959ac7df247c20e568fbfc5990b409192a50b3988ca86837fc1dd61fe92d0c4d9bf371251f5030747c40acdef11)
(br 122
(k 9 14 0x2472d1ff2116e20cb796c2c2751b849371ef1b26e4ed060e21c2cc8351b3c3bd6e928b725a2de2a2a327ad9ce6e0e669ade361f51578d3616485154ec8d8d341c4db7e2b4d7fa943dcfb24e5bc8e1212791a829d24e49d234092739d360e20e4dd02454839ce374d20e92893c1ce64eb3e16454ab7fac41befb8a87ba4ea32de120f741966a311f0eeafa68fab78587f2dc8d85fb1c9c49ce249d6e7d1be1c64e9d16e1f4e242c7f2dcdf2c7270b7392ecb60e07d57c9cdf0fb49d4648d6f093fc20d4645527748735bc2c1d66f9520ce81939f45b952939ce9a2547115220e4e7d1272ea04389d237cb8c9cba739687496538c9d3b07588df14620ca75bc248dbfc598b320d46236ff2db27748419f42ea732d5bc2c5b8fe49c49df6419fc93adca93e87d0b71fce65d969391fd3b0752ca47da3e24f291393b907378589ccdd090ba3e8e655c55de103150e61cc40cb420e9a7d94c2d6e3fc4b64e4dbec0fb4d9b956ef6f8b305d1f69aef08abbc2847d77b4e9a8507d948a317ed3115779ce9ab7041adc1cc9b9f69aef8ab7e362532d10a4b83eca5473f246df1399681f69b2913994cb5024a494cb4e67f8166732305d408f24a4cf2ca8d3b2709d1f48d3996d1bf2d9d8256732d949270ef6f9f4778fe2147d5b91a73a6c6e0ef9)
(br 150
(k 9 14 0x2531925307093a95de49c1293eba493b7d5eb120e6081364f296fa95f646c8594a294859f43e9c6530775c544ddf67b84e840c650b34cfa2049d2625d4a8699f66efb055a56624e827473a5936513ebbd5e287571def708149cef1468da286912742eb6a19f6530775c442358243ce30e7275b90f444a2a532722a8791aab6f8b747c408fb071f68fb04929826f894c9e0e8707d8393907f8dc95be26e7dc3c41c1d833b528e31befb12a528fb270b360c3c3b8fa4a96e46dbe252fb12a59c7c60cde4f0b11b4a8954e824d236f946ef3ec455e43d1f03ea8cdf77d152911f07d8abbd4639d2760853bbdbf1b75be429d07759077b911305077d9070e2fb3a4f74e8e7558b71f30771873899d5ddec123e2674d77adce90c13a4b78f843a8c535f2b7778ef3ec6096e74c7dce48c77c44679def911f7cb8e0f4b398268fa7f0a1c45f6445ee4a60e711c641cfb609463ed0738ce28d129838578bef741dc6b705b98274a366a495f214638a344ad027d88bbd2e07d88bbc83ca4445deab23e3e4a6addde4a60ee38a8b744430622ef0ef1df61518f910e2235339bbd8274a747d88d1f2a377aac534f78384a8e3070d2408e2c17dca64f09)
(k 9 16 0x11b7ca0e88cc441d1198baca5156718e327894a1c779a6eb38d0a2ae4e16e69be469bac2851f3a547a5bbce70921e236399c61de73c6c7bca4e342a9438caba5a4e679ee1de731de69a15d65d84cf42cdf22ccf73be2224e74c2c19c9393c1d4a3c4f90a2bbc712087149c77b7cab1175899b9cef0609dc7b252717595e42c71278eb1c659b9d0723e2c859608e274bbce74b0f6388a51cc4a99c7177a5c23f11295de3bcb339c2cd471b7c8a574c9e129d1f249df63e5d63e5fe3ec3be0e0eb297dc9c20dde2331b83bac41bfd4a3ec77c6c8f9f6732868fa321c4837dbfc42b8c50dde50dd674c943ae8674875ac4f98f8d34cc94c9caf21df69584829b1b779c6348c13a4df1d2e37d8df7fa942631127671a95f61df2f067956ef8d9c73511f699f625e8dd8ddf11848ef286699f621ddf110a57db7dfe5d9e9070e937e76fb3fc42dde7f877a2e0f41042e569bb7de27f87f8754d99c4ece2af7d92742420dbe1c47d8e28b71bfc8595250ce2eb8395d42c1fec622e7646e4e2bb1975c1c43cdf9d93619e4e39d3707352c9d5efb74ca44dce377a364a56e0a1ca5fe2156193becef6fbe43bce628afb3bd5e10b45c1cef75943216a1c1d1f3bdfe3bc2ebec3bd0eff9ec44959de0f977b7df60e9579a66fbecf99d92b1df070df579a6409e25884089b3a99caf94bec78a368f8af7d88da8c78a6edf77be64e3e447d33739d249e0efb24e14385ade660d71b97bbe1217ee911b69cac8d9f31f0f146e168892b3c499a5693c6df2ef097a2d024ee3646c8b42653077587d9df110a950c719c4ea24eeb24eef8885f4dc833bd4b0720e1cc9b20df6df7fd34fb15))))))
(br 135
(br 102
(k 8 13 0x13625d671110e445052f4f94bc1c52935445f67c8fb1f229446be5f6832cc7588ac45f610e7912b47ea6677ca6d56df0f73f94a1f2955590d1e2294b171bbc1474dec6677cb7d3607c9cddea51f240a543e5629b57886cd51111a4a4814196626aa54148d71bdc45dc6ef098cd50546bc42ad36157354b51a77be52ecb01de3ef1106f95587caad0521c7b91577887415f21ac82c4c92bbde2891ee7892d7c91b3dcf93c66283528f11f3070a9ca5054460e20f294dca39ef0d7c9e283133235117c87120de2cb1063e66e4d52578bbd2e40c91a1af73bc1f6521e499a2619e3e8d559612153986be442c7b3a9054690d9791311333cfcaf9c8504a2a592bc536b7)
(br 134
(k 9 15 0x836fbfc48dd26f8f960a1c106cf609beeb16207f34cf67511360be50e21237dd68126a829f287598cb578829f27d0f6273137ca1caf5ba846f9963a61237c771353e5beb30c146afdd63e8df11a305f2bf438bd10258b2d5e9d1f2748f9659053e6263a4df7f819caf8296217e6320cb35eba45e9f2c120acb938b11be3add2750ff74af63217af70d2f9069275d6df32e6a37cc11f61f62626b136fb3c60a6e30626bf32d1a3c460be4828c17c9f421df3091f2414f965abd6e971ce7f8fb3fceb39dbe658f75b8cb0e37f9eec14687d2461ec7f99dd7591eeb71257bb2d623ac94a4a4265ef724694913978e721c97252c1252eb7fba44bde27badd7a0af91b2c899ce7fb7c4f52d4b8bf2de4637c7b59ba412e6f88d939a6a27bb060a28f134dc2ae273926aaa89d2148d9cb044e45bcccb3ad8c111b399b898d6c98d1d06df0c22dcdf2147d1d4ee3fd312273946b2df29b)
(br 130
(k 8 14 0x11f23ec11f2cb0cb4a87ae90cb8f8b72ce0e15f292daaed045ba345990e579375bcf5d2a51be2dcb38392b15634d371f7389eabcdf15f2578897196af26c20d6e598a55786995ea5949cc2ce7a0d246cf4ce528b357bc5d32713765860aad1a16f292530746cfa12e46b2c4d94252adc11a7d4b8a12cd4a4f494a7a3d9f48d4db7de20fab70af2cd021acb355b045b9670714a13d236b6f14d89b59b7dce1a4b7252a0952789c6a515e1cf295b9f42555e4b844a956e1a4e31e271d05294daf421cb7399c612e9512e6955cb438cab4b8ab14af15b8e32ae5a8d74c4c65a3625665a5c6096e95a4a65a05ee1562949b5bc7c5b8972ad8313738cb718af12d7391a2352eab0a55788d4bb8dd3090f7658cb37e26718296575d2568d137290874d9569f8e30692347b5fd6d2e15ee326ccb52cf5d2ff)
(br 150
(k 8 12 0xcb10b4d54adf09726d7a55cb732cdf41d4aef09783bac1d70758893abc3ad2f075eba42ad377d8977b89726269bec4d8814b93aef5784b9364e956ef0d34e92e59c1dd711107779117488899683bbc88ba64e2dc77c44af8e993a6a4450732dde9d1117d8b732ddeab1f72920e748a565b8d2f091315b8af26c528ba7325d96295be32c46adc65abc4d96623556eb098a0c3facdbe0ee4dcdc835b8ab4ed96a59c8ab156a9a5c77bac3e93a4dd2aaf26e3bd3710699cc4cb11ab755a6e2221c9ba5c9babc9185ba9506598b726da7272a654cb33f9292ad5e4a4ab69877a4efb4ac94c1d2f0914a2ccab9389b2acb36fbad82f9)
(k 9 16 0x3bd1f52adc4c4fb4b966758b352b7c44c2be36ef2cd830909b2cdee20d1f75826d6e69cc5df110b71531dc419664d8eeeb52ba6521ef312acaf12e4d90255bae2215644502eb0811d6ab889630912984a967a10b759312bd62e90779ee9b9893175c44136973ae523dceb3bc9a95377a5d27888af1cd63091364b885b2dde758b3788672824bd5694bac3b92e579671774a953a262ef1a677a62eb052adcbf16e9b81ba425d664c51142dde1367b1cc599368516697758ef2964baad1b74c257b2507f8b3758772cd5e972543a6521d6ab3fe229b3487f8eb3ecef55c442bd2a2bd2e16f292acff4dac66241c7cb2c98b7d250ce2bdd6e9528989d67fc44579d61be95988cb37dfeb10df7d9fea59e9112c4b70df3acff588813a4cb57a546f9825b8759c4df32ce930474adcea3fe220c189addf2970b77c87fc44ea32ce90eb889d2731966fbfd629b1be5b83bd6e8b2e8839be5b9ccf13fd3f1965ba2cd342822d6e3ed5f29748af2dc9b09b94be53d60a94fa116eb2acaf16e608df2dcc1988ef2dcfa970f15b83ebfcef60a6c598f13bd6e2acb36f8971f6555fe7720c9b60a957b15)))))
(br 149
(br 65
(br 111
(k 7 12 0x7faacd226ceb1110d7599a7a877bae228111345dea0a329dd70d9a9133fceb336228d12e3ed9a4440aea329d1b0d758ab10d3499aa77faf47882de27292422a49b94bfca0a5b177a84b66afb1e30b8aa943356e5284b94ecd216a521a9b28eeb0594d5114354eff318bf26c973a82364f073fc2361a8abad9e1f626e5a86bd4cd06786bfd56f9)
(k 9 14 0x7fa23271965ea6c6087fa232765aac7c9075e88d2c4bd3d4258ba4b5253d4d2a58ba8c5989b162948ff335f282a4d960e33c4a982a9546f71824a50d45c3fc1596252a917a588949a54a7f838a50d240af44094a4d51111566be4eacb779fe971d6294fe2f5de17aa50eb5e94382b34a17f875bfcef889090d2f50de82bdc5ebbd4619af90a334cde294fef517aeb14a5ebbc8287cc9c46bae1aff83a9c38e124364e424828fea58384fd9b05033c4d562943fb348d885a29f50d82c9df21cc8ba8c4160ed309fc160e28a86c9d1b8b97c46e0a0f94a63686c160e4a4ab12d58c34295631b8b9fdea2132910271c1446c8138c66c360b4f1464d840a1b057a9bc829057a90d668a11951b20ae3529fdee3d4f942484b8c4257a42556a32123366a889f31b1c645dea7cbdddeb71157c82de4ef93c47cbbd3617b0721a8d96e83be48b8b75ebbe123a4839972720b1b7f85899c7b21a21b11839d43fe220ce3dc35d212a4ec460ebd75afc7f8ff7c9e220a58b2c55addea3fc3bd963e4f55b9f46596ea54b87ca8aef135849e2a52865b83c52da0c164e3e5de4dd5727292c9e161fc8d1024ed2ca0a0a274a6c35f32783bd546103050faff082a5d9642c8d1273e8beb124a12e86938bf055188110586a8c975bbd46086710a54c4f19e4eb3232976590b25b09103053c546425051054bca56ea57b82aa9c464f6971f28697ec122a2532584a222c4f91f28d86a8dd6cf))
(br 58
(k 9 13 0xcd2846f9ee3fa941fd4214a7f4eacc82915494cb20ab71ed4a0ef92b7c7b9e23dcf186b2d3aaf0fe4685b9ccaf44aac1ee7d0cd2faccfe0c13e9fc213254154af73ad9e5f8e70e74960a4969a3dcfb5e893be4fac157a4c8ca221dec12dce92ce12226f941c839de3bc7bacd7b09928eb2bd090fb44966bd1f62dcc15e8749befb948eb3be220e671a9aef7c9f62a3dcff16eaf0b757d341d2a1b04717fa34839d2425273dd96226e71cee35b9f60a3a4df2dc7c9ef090716f9c62f8e95fbfc37d661474699c7b5fbac166716f8716580fb4d495c6f75babe1a0ff0707cbbd5e26afb3dcf959b7c899ee77adc839e20e3190e30d7b8f977b2d9a970eb5f9fe7790d334759edce434455a64bbbc93a2a85a0a7fa1abf24e69b9dd22fcff109928cd8abbc848ff828932bc9786bdd9644427617250fb558af3c4fa39cab66c547c87fd34eb196f946c35be2c64b88ac4d5ee70ab84bbc1f4cd8284b9bf3386bdd6e9b)
(br 51
(br 77
(k 9 17 0x3d4f944484a227ca746f91a7cbc47cbfc7c9620ff9aa225f2dc1bf35998df968d39cbe51b0d1f21f27acdc7cbc61619b37889fe3fcdf2dcb10892156e4ccf6498eb0df7accc98c9c7f9bf4546be61b4d0b7868f513186a13351ff111ea23e32dfe5f9bf0d9ad44cd4691f1e2ef216df3fd4a21237dea9d1ef0d58885a232d1bf451826fa7492a2af13fc4ccb1af87badc3eac69a29cbf1963fd4edf46c35f2631fe5b8cd274434fab77c8952748699a4e9fc6f886bdd6e669f27d588428fa3fbdc859f6df3fd4b291fe588af39cb737df249cdf34cfe39cff1117d9fedf46aac3e446bc4e916e5fc2c5fbee4e29cb78f9272264348d2964ee905fac67393addce16f1f7b8498e932cc139c9c50d96f718217dd3337fc1478927085c9dd2bf7d8fb039c9dd305739097584ec24f10cd97c35ee425112229d22af17781ce4e7582fafc9799ba44de1a82b05febd)
(br 73
(k 8 11 0x22e84b35de22e8d3bccd65a5c3bc8d3494acf19a5e9a633492af5deaf19a738eb107239f62fbd59e2227cbbc8a9127cbec425f6c11622257ae957a5417c2f9fdee7399e13a414bd3c912e90f942502c157acc4360e928ef8d93f3bc8da22cf7587aa3488cf488c35fe1ef0d1fe698f111186bfd1aeb10720b1b469a6f52f87f9ec779e27fa154a25ef70a68ab7cc6e863ae1aff0f942bbd9a0f13d62e77a8d5ea7)
(br 75
(k 8 13 0x23254a9c1fe4734a5429c5bc347faf4d22f4b16694a8521a668e3434d2334eb17e53bfc88a12ef2dd7a8919a4450557859b04888f539c51b360a7193849d5e84becf721aff21aeb8c8cb2fd6e464335f3154251122a4b61288d0c8499afb77a045492938d6e4f4222ef7cb3c8c8f544d6f291fe83d348396f05408678f541596a90f989adc3994667bbd4a2dc42511399154450951bbd7a7d0e98285399f0552886905719f441d7e779ce12434f92947d17c4cd7e7338dfe2227ccb419ea3538631cd7f0d75845c6faacbeb10ff83a1b4d1178392d89d04f927e32d9e7fc15ea28d1338c2f94f2f22683a12ef3fc7c8fb88b7d9a8d)
(k 9 16 0xcd3d41fe0a46c699fd12a506fc4cfe14a7f4eacc1a7059e8d342e9a5e8859f2ef6f9963d4f91f273c156e2ccb73f87c9ceb73d88bc9477af494a223be4a3bdf23c4f53bd96810659f489859ec294b174996294cb939e27f4e8cb11f3bdf204777be5be1ff1142496be505609cc37df23a4f93fac43ec44ba48590573b04e6bd4aabc388fe46865abccf0cd7c8f97a9fedf4aaac1ea86a12889f2af12792a95020feb11fe75af4578d324669c7dea75a047a99a445d67b4a8b716e691254f62286a9a3d4af82a047f9d6bd1a64d4b73da951221acb37ca09f20f986c4c6fc8c46e0a55b4cbef5093bdcf13fe0a236839ff3147c838d38d9adeaa50be7ca0e274ff1ff0d8888990d919edbeeb06f98dfe32de237d5646dc6cd46a9c578889d63be127aabce224e77abd4e12778abcfe3e43bdf2cf19e77ac4679dea53e8719e23c5de17aef5b9271ea75c34f1679f43c4be3c59a3e4f523e67c3433e1af1335d6a7468f5102cd23e2f59a2349fa3e77af5d6a72528a88d78882bc4fa2f905156f99381f62af975b3c216ef3ed7a3d4eb222ef3ec2130b8f8e33ee4e2135f77be502af4a821a66be4d2b71d63350d1ea86b3c7a99b4d7c8f50faaf0cb38cfb57b360a811d619e5bc149cbe5ea3e48fc14b71f284bbd9a8d0d39296e3ec7dc5c66a4a659f7055792518c42e2b4d22a3a64b17778f124e7a9e30567a9512a3))))
(br 130
(k 8 13 0x32d36bf127508e939cf94dadc0c1152cb2fb3d264d8a11c6a526d6e3c4a511a3db340f6a565bfd4ef709b5f96e214b753b4c5583c4e346b354e19a811eab750836a847d49865c9ca73fce7196f74d9fc4d90d3c4817a825a7d2fb342248d2fbd4e31ee9b5b8cd5387bc2449d2d839073dca0a5b2765bd59ea30f65196e204ff838518e3071f2cb1ce7cadc7aba65a32ce93fe1229466a4f0713671adc25b0929af51c6a50b338cbecda78f52959ecb7b87ba6cff2958297)
(k 9 14 0x4252d0fb150f7578cb12e53b7dfe25ca31a6a775c34518cb50d272dcef4bb3433d2637c65b3d4628ccb5796e32c599fc7badd2ef50972ac89a6dea4244b8bf1466fa9dd612ee91eecb2dc4b8ff75b7d370d9aa341a65bcf4cd0e61de7fb350a252f713d8babc53bfcf7358490729aef0a31ec77a255e2bccf37cef4bbee2a08b9cd1228d263dabc29a89399293d8f74dadc5066e7f883a26b71be7fa6e52977aa941d64bc1c5792e156df4dbee2a3ecff20eeb3dc3dcfe26d1b351277b84b9263ebdd5e41dd74d86894abc679fc5196e8d1ee0bee957a4c5196e970af74886bdd9644dbe44d0d5ba6deab10af7d9fe928a30f746d0b35788a33c434dd70718225dbefb8a85ba5c3f9a65babc578eb2bd4616e5f4b9f43a5261d6df3a4b74bafc25dbe205e23dd9a7f817d464d5be8d75a9c39dd27d84bb05fe3ac4badc8cb05ee9b8689aa0e5f12d83a9c9a897216532504da5ca751982eb1466092d5ba4a4b6e2112b7112c1236859abbc5f826aef8b9cc2266b275796e1de7f8bf2d967354bba612bd2726f8eb24e4a4a48396f391831507f608ef24f0b41d4725b68af3ac2be162bcb78dbd424c9726dea0c142d5e3acaf77a4c9b25cfb15a683be4ec124f251253064e1f4cb7787d4b8ab4dc545f893b04cb579be5b89d67c2c25dea37d274de7667c1e5a2bcab1de5785f3bd6ea307b4483da6f1b236aacd52d46a9c538f7659156f9292ad6e9b2124e43d88177b7ccb8a8b789a5d9a1464d96e58545248899c9144e860a4cf233c5599eb74486693349cf737d36b733d0b350b77a9d624d5e15e65a4c970c63fa8c9b92eb73e8cb03fd0dbeab0fa65ac47badd374d0eb538b728adf4d8679a46594e5b9be9b42a361af9)))))
(br 65
(br 156
(k 9 14 0x41cf11a6ef10b779677d9e2df0c193a062dda6f908d2f5e24b50d7c8f112786be57e3c44451afb24ef96f88abe4454bd98c2dde9b1be25dd2515311be98af62a41ccb11a5e90758ba44097a1551a4a47dc9df2df86bfc216bd929e24b6222047f92d83ac46990b98af62a0ab8dcb442e5b257c853c1c1554eff0f649c93c2d362f443a354ebf085cdd463e582cf13617aa326e161023ac9d0b7c84447fcd54e26e67559114d4f9519551adf86bac26a4a616df7d8d346ccb13f7db7dfe1fd151294567eb741c4a465c2e4a8ab7cff749257881fd3a1fe5b073fc83a2a41c4ea530b92b7df2a51137c821b1153bac4b56ef98392915246c4420622fb23642d157d844a530b1fc8d83be5be0b708740a8e2b0b216898a78d851a0453c6e2af977886bac2f61b071de789f31b21a7cb7c7daac3ed0d2adbecb7fb342cc9733ca3226df0b228cdf07939a644c4b943075b8bf07321d46cf2de16204969651a44d0b07f94c1c549135b8a116e5920652df12981894ade264a60e0cea326e78a52b785b3c1d22c94321a085d29b411a67b42e52ff528a713785843c2ddea3051c2d9e42d1b7791b7fb2c44c50c2d0d93851c2c9bc4d9e42d1b77adc91a7e9684b5d67dc9e1a2dc5b94e6316f290a74094a46aae36df16e53502528b71a65ba0496a96522dca3046cb5467367886a52a306f51c9c7791adf40c1be4ed343c1df2f5)
(br 163
(br 111
(k 8 13 0x1273acff0a77fbc44d8ff33502156fb20e85bac3354eff5e8ef40c77c1cff24e988969a66a94bed4b150a99d6523ad1a135468bf85bac5594eff5ec34918e98b85bc0d071318a8e990bfc26e4352eca1ef3d4b68317528b710740e8216f0341ea6a594bd492a1a788ad91ba1a95d2295f6237191032512f0d2464364e8cbed9a43458e4efb25229e4e41e36e97f91b11b9ea5a92857286ab909a41d2699186d1764a90d94294fe4943fccea5548bf2164e295375322e93d042a30d93896d0d0d25ae98d8ab29c5bba64650ca8c36428d7ac144b50591829e0a2de52f58d9232872714393a46968b78dbd45292e335464dbee2a46c4990e4dc9c858bf28ca79396e42c498d23ac9d364914e91a5226c34a9e4e8508d75b061a21b0b20e4164ea51432ccb78dbd48d83ac9e1a85bae4af9)
(k 9 14 0x1d6cf059a94fe2959ef70a521275af61649d0942df2ef14a2267abfd4e21aeb11af55fc6c868275a686c9e2611b0d7591308d3e61aeb67886a5c529fccf7b8a542c8590b5e8a3234a5a4e9d38c8ba4eab9ac2444c93c264a28e2af977b0440919529194350e21acd162f53f88bbd57e22e24f0512f177b92781bd59e42c93a16589f315778455de4356338ce7271ea43c0c485ea14b4d8c9313e4cf86bdc7ac6dfecb0cf5299a1c610d829fe2612f0d5fc9ccf7c90315b50e0641626234a58b9fc46cfa868a985829b0d58a5e2ebf069294b14b839c9e2626286b2d4381b3dea1eb0307da690992b8c3c6763d6374f21a7a9fc52b3dee1e313078b361645e12a32161e2f58bbdddeb724a514e34a65a334a53fc2c469af57e4c5deeb8a82dccd94bdcff21646a52eb868852067f92d8b99e40d1b3fe9aa529a29c4bafc4bade2e246b73dd9eb112e698975b8d30fe67add4a19e7f14e5faa4528cd4352e1f45d50add63297a82dd9af727e69892a050d7b8a70feb7152bf8dbd60a17f1b17e77c8c869ea66881bd4cd5b9a729059bd63634e132512e0a15bd2c5ba5dea1cc978487f3bd9b2d7cc1c4394a1e2a53f8e344c415e271a530321285a2e4fc869e327899fd6e1eb2d14a7a8f558ca44851b7aa5a8285bbd6533f8383f92ef524e69c2c8b97a12eb12368d7ac1c46a122761683bad7e22aa544c8ac9c4d52d8b9a693c2485855cd612eb778730675297f1b1961a4a553c0c4a61aeb0ea1b46952929435625ea5dfee9))
(br 127
(k 8 12 0x77a959a46869294ef5ea9c46cd39489712f293885e8f5a0c9ca0c84389a72942c1c24294cde0643486c85197b90d1367111a52a14468f51ccf719d4b4d9387f2acbf8db2c234539571b7a84b94e8126ef90592164e9fa36a50a7428e285af62a09b94cdc46c9e1adf0fb6f8fb4c47da62bd1364b9f62a06981ca5210a737ccb7bc9e1b1124e4fc9737e4214aa78d846c8452ca5ea4a43a834a9d7a25ceb5881fc67449d6a746c9e1ae9)
(k 9 15 0x1fc85bc485bd442de27c92916ef91d28da4f0b7a91b09d74c2c0b1235d2a786a221254eba6172775afc7c9f612765c0c49e9a26ea349d970b7a8c124f1175b3c3e6461eaf98d9154444559b231298a91b277d88cbac5b91af50f51ea7595e6f2913f75c4446dea92be6062ce5ba941e2a57dc9c7cb341d4bd2357eeb85b7c93807da6baccd8d8eb33646f98a865982e30a566c6c42a2a66be61226e8abed273ac0fb152a63491b2d93c26222233f37c21d466f91b37d6ea51159f9158dc242f4875191529af910e5ea956ecd14629aa391a36f51e28d8a322ae99bbae16ef08d88da9652f53e6063ac948b778b3475c948da5a33e52f5858e33044a6164d43f99f2993b2c1f2e33699a216a52c53b25848669d6679093ad1b352765364e858df3a893b3d6329236f98682c6629d1a70d12e93842d0e9d92c242764a778cf86bae22f70306772d7c83a64f294ee2a33c67ac496843bdc2365aef4ec444ec2c65b277bca44a61a1cd0d38c77a5e5af98485ec550d11a28b2d4e83491a2fd632786c4417aa737838af4a56f896a1ab10e2bd5fca5d60b75ec2c5994e2956e37dd72925a1fca7ade52f96689887b90d93ac6474d24e8aa4341236f910b34cb71a65bd344e92e71408538854b9fcb724ebf0e27b89d93b3d620da429fc54b7ccf52ca5eb07))))
(br 156
(br 58
(k 8 12 0x29444d192fdd2ff04dac529136bd819e244d0715f0b1be9b0a5608af2169b6fa75f3251fe25c9b75907276fb20eeb13665bfd4a1d61dc9b7fa957b1509b5b996196ff09b6fbee22166df2268d86f95f1f236ef9ab2df213683bbc24d96ff23e32ddef919625c465354b9564d99c286713bd2e49936af6fbee2acd1357d9e2444df739f2284cb05374996bf12e558e95f8a165a1dfe2cc932ac599195f8bf45a5dd61f2d33a4cb1f69b925748f965afc15789b4cf63fdd2e705fb9e06b72624c4eb3e4aa1f289339314eb7d361cf131c4b709b7f885937117d8439272714249c2c9b7cb7c21c977d9e226e9b7cb2d5e2bc2cdbe5b8f9658b732d5e971ce6fa6d9b0d)
(br 122
(k 8 13 0x3fc32dfe28cdf7dc3448ccf659be5bc4c538a728ce229ca33f8a769c1c32d3a19ecb5191f4ac2c85896b3c67aae268d0ab33c5b99f2f2a63d8b797ca62637ccf4bc226b329cff29839154a48dd35fe16622596af13747e9a94adc8f8ee3c49d59b3e16a513a26ca5428559dc869fe55a6d1a2547fa1a8d3082de1b4d294838a78d8a786a35121a65b92d11f51b35df150fb2cccf26eef5196e46d970b16f1312ea68669fcd3948a32ccd343859c9cdf67c1c51956898ab25cbe4cd1b6595f1a6af53c3502f9)
(k 9 16 0x43477c443ee2286a344e84eafe1af91132f61a1625ecc5de0e798c45f63bc5b9bf0b2170d11f4dd258585ba245ba144ddbe3eeda6994e8d86c9c4685bc9cd386c4df29b08aac4bd9882057b0d7888694588a05f62168a9b442c47d631b989032d26e7da3e1ed119893144e4a9d05b9a7130772ce6e898972f94f2740c35f2af0cf3063e164718c8811633d0814a89598af62a08d65a4c4091aab081234ee5fa5c5fa1c3884b9dc7132c6fa9d02534bd44abc44828a1d0a588c1266e95e9331f260b4c889f2df46a6e1aff1159b9e247c409315ec55fe069a9c5f9a69558820546ef146d35ec560e44ca74a42a89b428a71ce9b44af42154e4dac429e3e678a76f8bf22ea7838772fc446b68fa6e9b2c64de664d8aaa77fa361a1b485887778b12ae3e42cef47d032d2344d88744853b4d0228c771fe6fa6c37cc14dafc3fd1f8891f519bea746c35f2eb2166989b29c4db9dfe1124db7df63fdd2788af39c4ec7c6fc2d07454136df8585390f2783cb5f2a51662c48d5388941cb110b51a05de37ccb23f1112e2c54f0d7f86fa94205bf117d8af0af2de3e3acbd77c2c65bfc29c59a057b0d7888d05153a14226b74287fa26a726c5398c89aad1a5912e499de41cef1befb47d2a37d668121a28c86adc8d22a3be368698ebe47c51a0e47ddf1ba6886c9c85a0f23166579471f43a25f2cd)))
(k 9 17 0x3fd9683ca4f91372fdfe3fe322dcbf78850d561cd6eef3ec599363ecff4bba6121e2b737c46df2cb66cd42dccb3e99a0ef5b87fbbd968b15e226c1182ef32c78add167703ebbce95ba246f9d2b3528598a5aad345f9667d9debd0df3bd96cd0ef6587cb055e7d49860c4d070ff23238b35be4a4f92f582fb0e64269ae94b8ef0f977b2c7c9fe0fb4d156cd7db7c37cef4a4fae94dc5430632136df41e529091946d2710e4b85b8e357c2c59b9d4a32cdf4d9369a42432ce90e23bb05564648ca12fb26ae94bbfc718ff658ff6f8ff74a6d1a3ec6facca19f6599c42dd1237d661c7433ecb34b8cb37d364d668711c61c72112f2973adc24cbe25c9326e6e1f659a5c9b38b7c7896d334f994b2c2356e498e72fcff37d3644d274252ee93ec1444cf713652b9e0a26c7595e4da85f20f139e0a7cabc83846d424dc2df2eb08d8b393b9e0a3ad1b24ee385a0ea51ce75893839de0eeaf718f7252e7598ab1275bb8d3709a6815e67bac57bbe9626c4b95eb373c242fcb36089b41dbef94e8af24c9b41cf70932adde3ac55926ef1de5bba4ee4d841e9691bdc4d92ee759c257b250893add23ac873887310e75acc3d8f13e596af109398f7438f73c55eb75085fba45f966df0f157b2d3a1d70705597df63ad665fb7c5997ee902f99f273ddfe66b2d26214710cd7d97e0717bb34eb59b7c389c64256611aeb5fba43c481ba6265f87babdc6b71e27c83dbdd5e1c59acb4b89284c65ee32fbdc4cdf225e7f0f6af1f2ff7bb2c8183fc0dce5f838a26973adfee91d63acff25e53d4373a6ef710a9b8e2fb94873b34ff167278291f49cb195f1526275a4f257cb7d370d)))))))))
(br 94
(br 82
(br 105
(k 9 16 0x11f1d11f60a0eff1466088725e0eeb08f83847a44c125247c1d2a4a44a65687a3e4af723626c9721c1d4518ca3d8214647c1c4d8ab4389acad2e4ad0f47b065a20d2b43c10f51caf534bec643d0e8f92846cfaa312541d2e39a3e3aef13641dde41c839f6ff1192aeca183272571739bbd2e41d6e3bc972dc25632f71ee25e0e77cb425dde5b92f7b8a7d4e0f2516e83c751ef30591ac7d89a0e41d1e11ec10834bc1dfe39cff10e2aaff4bc1dd63048f182928a323c9797cad1d22e47bec2bc8f8d982ff0ff205064787d20c8ea3d470777c5426c8f6084aca48f8383f90e9b2cc87a3e4a47d1312b4192b47b045790647c6c4d96620e364ac54e130f4751f250b78d91e7fc1dce1fe9b1257ba0e8f12547a0e4851d7fa5c4191eb779c141fc41a5c48839ace1eaf4c90b3ec598bef73bd4610f4dbdc25d06e73bd822730b23646d3985a06e73bcf724a4bd1b4e6770f4790b1ee81a1687a3c8289185acc8188f49e1687a0c959221fd0687c4d6e3bc8f25c43d0647adde6ed057c7cfb3bcce42c33bec479073951877966af11f738957f9de8f8d9033dc48a3b1f10544d22b311d9b939a7a0689a0d6e3ed1d26e465f69707fc7d194d91f4651ef711d8fadde6f1)
(br 85
(br 91
(k 8 12 0xe912e3f87f19eaa8cc7445936478b34c5393a506f1089cb41674f879bf2534887c663a46d1d13528c3c5192e5bd1739c649284ba04911acb5df091c61da74cdce341897102c14d879a2d4e1cf250c18eb8d1f0739d5db3747c0c8f889b052587889a45e243dd22b222c91226ee11fb58df47eb3251be4de3ec140bcc78a2e6f93d1de1e21eaf37d12e98e82cc94c115e56441d0cfe890df23d8223c47966a1a0cba912c247d136091f43dd20cf1d4ad0f92a05cf052264d51d8ba1e175398f878c74899038ec7de623b032bdc628c23e898d9cc47a5dde2671f44c4cd1e8f9670f07fa190947c0dcf01)
(k 9 15 0x206ed21e81b9c4b9154250f57bbc45d0f1018ebfde240c81ce44ad067f738af77c6c38e0a23ceb38e027d84191f3b86947c64809064250347d01479fdce1064663b090fe23eeb3b91d8d8eb274969864b0177a8c1a48ec5cfe2321fe3a8f11f0f4b87f91e9722c24f437f92740e3e23681c5c9ebfd1e414ba7f5390112d14da5a3cfe236939dd4629a8f4bc25def304b9a478c75fe0d2a739ca314e1d51e9707723c6740abc23c67739030ce815390351887a555e558c87f88f87a5d361e6a72064760b170f134a0a23d3d8ebfc2cc9b3391d4f4834951f0f08319d1d7f91f4fd1b4ad0f0e6812260a1074344e06e73f88ebc51b1ce1467325e33090ee1cd5e3f92f0f77ba4749f63b4fb4783f9a444dd27d91d79a05361278cc74408811850e9b08ac05c68f7f8ed3a480b8cfb20238dfe7da3d5e21c831024fd0f4188d91d1f191461d501899c644d434148dc250628c80b8d1e7f738f308cc9de67f21c09749e5b097987f25e1e146a1a1c97809dc49d1b399463aca3438969cf09405153fa0c87897848690ffaa9d62a8f77b04848e98289ba0ca77f8849d4837d8b329c59884a2a82974c141bee4e206798ff212f3959053c4f33fe868f11f828837fa0642493a3f0579a9c0d335475e224af384893bcce982accfe4c444907271d223de30f01fd1f354761e1fc951e68ea3c60a4a8396c25dedf))
(br 75
(br 91
(k 8 14 0x6b41c44cf64254640496c24e6ef1be749e621f2d45492a3a476321f65b0977873c141bee7818df82c4d07039c643ecb612efa29071138293f43e0ee9212ef94840bcc415be3a61f472021e71d82b3c87a0641d037490f7795e6e4c487ba491a1eef0818ea5a19532429d31378a0c749de21f253bdee1eecf0f39bc3c25b33849017ba1e43e6eef399012328ebcc8087d84bbc92a0a5163280bdc8191984a0ae94090f21e3592f33e87013bc988d71322687ba5e29b12d8490940484a0e2e3b4e729753838f11d29e8e76326f331da15dde0e6e780d4e1e21eef4048492180d0c22f4d8090121f63929cdee3c4212831da7bceea7070af378191926f0f2322cb2596c244de1e9e92d43ea667c75e68f)
(br 119
(k 8 12 0x21e4050f7ba3c1ccff8a87b43e124dc4ce2aff80b048484ce33098e91d87ba48a91d84b7c495191d6939ff158392537c96a2a84c1e5641cdf212e98e847c948493f23e4a23cff8aa5b078090124e0b365536131924e23d1d8089d92f4ce4a8f84cb5e6a7202455014c87fc544be570925a54e127fc0582465092131d74860c643054d8c9270e6c125e8f96c25e6cf0f125e749e719183157d9191e72d11f153de0e0f18ca2b2f48d1712f8aa46eb232164619693f4b66e26c7d78c76022568b9170fb1d408348ca7f47a532d2564cde68e8939cc4bd1d4099c494e9b19a42499a65a9c6612a3)
(k 9 15 0x3dc425ef0720e3eca9a3deea320e515f647b0484a2633df652d098387519c830a720e4f1d7f8cf87ba43dc20d021a50aff538979ff0949d0f0ff47bdc4dce67f902c167bcc7d81d5f6ff1d2af3b874bfc3cd82475d2cf418679fef310623b2340ba54e3dc799be3ce1e7f8ff1e70f3dd1f370853059e43cf747cac82a127f83dc05eea704759f2d415e624e6fc15d3131fe8799e42441b3dbefb9a833d0f7490f33cff60bec7fc1c33d0f748cf3fd0f7da0e770e97f8c167a0c33cff7990724e81bfdd2a71f681a0e1873715e1e3cce97f9451e7091e6a1bfdee8f8c98c21e9974982798f13fdbe37c4b5e317518c13a4232829ac879dde6464879bf0574b3e263a441ca60e4247bbcc7f9ee798df45d07232f751878c3d872b1ce40de649433e77017b9197f8ff61d0d1e41c50d321fef730d0347c043fd1741d1e1a5328313a45d074789da4e7fbde0a20421612ff3de3237c9d4b48cbdde2f3539fc879ce7b84960623e027db9c24b09958854e423e6f2580bdd4625b0908f908f70511e97c650f23a2163282bfc44d014644651f09979613b43991f251167b849e1247a9c14d223e3acf7990927303082a32f384a2644df6cf2264fe32828678ebfc89a4b0f7487da43292743e903371da43df60d3372128ca049d79b3c8e9050d23ec75e6ff1258792584887c960a2147d20632274ff80bdd829b)))
(br 65
(br 91
(k 8 14 0x4fc46e0eed206e92128d9099388f33c47c7606f310b39839c2471cfc556171b51bbc479554c484b7c425154291b928fa11f258c9cdde0ca13766c94e7552cc2b99a8f768df19c9ba2c7f26e7374c3c93a068d851c9e0e2271b11f25878f623e1620537102c179851c9c94a6f03113948459831d9bb7c33e4e4ddbe879cdd24fc42cff1b40dc7051be415031de207056fcdce611585bbc599d30f089cde0adf4087f3349ea4b09092ced0a50e130347889a0f0f1163f8e68f0a1c4e0adf1312630b39bbe3642c10a7f82c6d270fe47c0dc6e71013ce5a43d019a81671987a03354544ee3693d550a37d2711622e1f1d7485191345ce44751345ba5020cf519173706919546458fe81a1f31116518ff010df39885b7d16174853fc4d3243c49cfe679be3cd3926e89c6e1eb32068784b8da3d22f1)
(k 9 14 0xf12761e75b9ca38414a3bc4c667938f33a449dd305226f13fb7c3c6361098ca2e0e1db07878107a39c70f47c649b105425827489abfc42c15098d9fdcec32164243cc74c24d27f8c90b23626b1d2370985a3c7185d4c89da3c80a064fe16e341cd27f73874c1413b0773893ca5f63ed2b78c2c41e0a24f2b789fdbe0f18c8df8a8eb4760283821d0247c6493b9e1347202e30fb1318d9d2f12128dc64ee1cd1e464f143c2c494e946d0742cd20d30b788992028388ea128f859a5ce7f77a8c3bdd68190739c81a3c4164e137038cbfc75bbd0a2a68f39c3a5e2214f33a632ff45874a143a525818c322a7892c8c9e34f8da3c799d23a5ce891177191b30dfe2366978892c0c4f50b1b73a64fe424ff23a9abc41d32744cff056fa9c3b58274937798e913af35983cd370f40cdf7d881bcce9127495de11d96a130740d277990974a8c5192743dd279b06324941474341e4ec137c4da3217e4e3063af31466fa1e1fc730e6a393ba60a24f0b12d464d28ebcc08f27859f6df12b8589ba2e3a2871d1472782ba5e2cf))
(br 115
(k 9 16 0x71a24809ac10974bbc425017790171adc5b9d20e6e9778b73a5c67f44abc225d26f8b73bacc404fea70fa1d6853ba8c6186f9f55e37d4e1ac808f1899dca75ba2c4058624a9dc05462027314ee328e6a214599cc53a2c5989a9d51624a7539abca30e35790f40d862c701519fe3254c25aa72b3ec92a02e30e60e72557acc8e90980a8e1603ac548ad3487a131b23ae90e32761e80c94e6af24a58c9d1ce3aa377880abc1d6068b20a42d03424ea3be1e4943dd0392a9b3b809cd6e8f09d618e6719ee8192512d494ff011e29299d321039ca4b1d2767193b9c87f10a8f92c054619c81a1e7f22c33a8dd221240471c95ee23ef743d9a73092c0d133a88f80889bc61e8b28d6e9b16625477518af2cca704a92335578855188553a3c5388112ac123d5e1c67bc0546478c86fbec46d82e32564051d71a3c8092a3c4ee212914051d47a8e1643d0150c609d3131827490f12534a970147b8c748f1414e914360c05c6c31d2478992068f80a9cfe38c719dc4293717c979ee87c0522b329c415ee41d038e92254e1e3dd0f23b0380a3d6e5b2321cc8b21e809fd1e37ce92026b20a8ca02fb1356090f475d2e31019288090139a55821ec878898e9cdd2ef101a188db0ce312c7fa13533ee320972b3ec9891b4e63ae3858475d24763642501929cdde8f5791d07f41d1e4cc054e12787a1cdf216992168f07b23e169d5985991f0b0fe8cc1c21d6647892a1c8f77c742171f3b8eb41ce33f9de1de9d18647e767f47c054620277040505719cd5e38cfe8910343d01398769e28ec2c77c3c39c055e8f10f8fa0e5390f1d62680a2d6e65)
(k 9 15 0x30c4d5beb30f319b0177882bcdbea30ef6f9d249e0a232e9878c180abc19cef5196e2dde614626a98bccfe8f1e68b2e8df16653bccb705bc04a3117799352772d809fd1e4045396ef3459a6c214e59b7ca30a745adc22d4e42c53bcd1e44caf2cdbe4045991f0b51889cb48fc756e819c8216af2de1e79c144796e23e6e2de2628ddf1d7490f42c89adc2de024ac6796f0185cb4226af8590b5bc141ee56808771ee1e21c79a027751897c04479670f4e87dc3c47a3e5bc0517354c8c3085bedbea322633a0238d2f28c42df6df3a52a1f68989acbe029937c8eba4eeaf1ee1170e380bdcfe85d2c87937348a348a0335579010913ce333767a3c3b8fe7487f8b840ba64e23317233371e72767887cdc4292249c9c899fdbe46479a1e8ccdd017bacc1fc8595a3a12f3fa6602a710157949206879e7372869bc051e43c8e87f43e77015983f90b0153adcb6f1))))))
(br 74
(br 87
(br 128
(k 7 12 0x2251533c9791267a2afb23697840d052f918f1246fbb1a12671ce56512679d6455fe22aeb8d88abece7718348fb150decf07797a2a9abade2991e21c673ced098a99e4d4ef10b8fb4ce70ef8d897cd63ef175a8c39e76848619a6811ee778f745dfa694ba3c4b44bdc66f7d831cbcc33bd2e425151f63ece647cdc465139a9198abfc5666a969198ab8dcec1)
(br 93
(k 7 11 0x3bced1dae90a191347e8ac109389b3dd3050ff74889ba5fa3f431b048f77a5c24e8bbbdbe3fc84bbdd21d3130678aa46e322a505124bbbdfaab05051211f450d3318a87fa2e674bbf5ded3085cbd32113968ef44e2b0b415be1d70b4b5057491342d231319a93b44d454c4871511e9733dfaf1)
(k 9 15 0x26a8abc4858a2ba632888e310b39b7d118abec24f55888cd8cbfc2a7192fcd37792334dd626ae937df7090c125ccf7484bba4c173c14a2a126092e28a98c54c11413c9023fd1734a5ce61f7454c5090fba2a1281918bf34c425f65719a84c2c6944bf433531918a2c8e2a88945286cd8b8bf1fad33c440963197f8cd4c447e62d308918662bf85ce4889114b847c64ef0ef7f8ef84b9cfb6087dc4477892c64fb95c24559ce7f9de7d84d4d3611c5e3156f913225154c437e2637c6777834962ef38d57231be478ef216df9888d9318abbeaabf10977b4c958779c6672feaa37ce3a1858bbc58b7e620ef0e6f74bac51f1919e8aa624d4cd4c65e858a2aab1909748e573511f3134bc48ca2a91a1628b194c69a37d0b45c78c566a3353188bedfa751092171546c34e17395188cc24789fe42dde4d541534717dc5437ac20f12fc54cf38c15be0e30c671946ef7387905b91a048c8e3939bdf71528695a3e37df62568f0defb73c158234cbf2ac3bcce970df5fa260d22acaf53505df310f795878b7e2654d4177891bc5c66b182465174ba3c85899d3d233dc789c7278c8559c7238a8cf48c17d463c4e333c9c44e6adf24e9a9274dcde38d123c64715b189b23c2ace39199c719ee6f1869795bedfa911ee77898a5a73335f64dd291df1b76923828ef3ec733fce38a8cf07d4c62b2f789251c7112564463277a5d1e2fc91bbc42d2319e9978cc49b9c67888933ce633c5266b15388d338c38ccfa0a167333bec19d178a8691373493731cccc34ba3dfa2568993711e9739dde631f6c30fb8a9277eb8d8225c7ecc4cf15b4b99f5303f662679ccca19e733c95607d1a5366706931a3d2f3324a33e0b130fd60b8dd30f)))
(br 83
(k 8 12 0x22c8186f25dee1e30398a1222474a5d157fa6c5590744509223035f909919e2eb24628c779fb234b8fd55891bf5e225c8c9faab1faf19cb34458fe50d1f4d91b2668dc55fe10773a8c7ba5d8625a92a6a6908fafce792d65d628c9707fc652ef7246eb12547c8f5194323e0ee784871c8c23cff34a5cab07fbae367ebc59b01067c6531458fd3c5051d27ec652e28c9199e33d168d2ac8ca1249d9e2272d425de4147bc65fe974d88b07f222cf37e5a9723e6faac80bc5d6f31158c9078291578898bcc19e32e94b8749beab1be7fbc50e20eed023cd2978cbbc97a3648dfaf1668ed1fee923474a5d86146ef2228d1d26faac799d26fbc5d6bb)
(br 85
(k 8 14 0x3fd2748afc083438cefb66b7c2ecfd4551e34cbb28dde10f40e6220727425f6675f8e9739151de4bd41989157dbf505106799465d8ef1f6fd48c243f6328a919959157dbfc7988f4adfa25e91bf44d66f110e293a327ec55f6cd6f97c5f9fe798ef39dd2414ff17e7388d43c25be890799d30f035c65e61a5d2ff4d8748cd425fb0f06911c9aa9a88a35e6ff7d94628679c642488d464fd2f87523c248886b11c34931565095dcbe35c8dfacd1e651bbdbe3f47388cbcc82ba4fd34bfc444fd79b351e9704bc05de79884c7c43e12ef6f8ff37c87bbdd2eb)
(k 9 18 0x1fa1ee7f798eb1de849fefd232514ef3fe12f34b87ea3445a0c8c9193487e9e7134d92d455d69767877c54ed1fa9b1063be1f090977ebfc46cdf117078a896c1c87b7e124b44ba5b2b0837f88383d549392e83c3e22eb5f847c544252ee911e4b97efd17e34dce20ebf7588f4ba0c3f8eb5f873c547ec1d1e3ed0713afd2148f4bc3d8630cff232ef074c65fe75b3c75a1233cc37ea34d31fa0cee98c9094b5d623c7e9fee961a5d76b11be46507678df3b897545de0fd779f6731be679def12f8e7718204698ca5c3c5f625e223ee2a22297274455fa85bc662ef1154052ee721620c78c2cf725a889254ad3747e0af393b3d3611979a3c829a626d07252fb4b8c125d1ef709624883bccbba292728647cbea69489714d4b9e65352585a047989723c7ea9a738bd149ac6e3220c913cd297d825b4d4a52e8aa048f69bbc11b4505795a5ce61f48f232ef3ede65d9191f68fc1522df1be77894bed1f2a2ef12e60a3d2208f4b9835380b9e123b42bbec4b5da9711a4050911efd455f60ff0b3f523788fd0677ec5c4b50234c542028196c1ca9a53094bbbc216837791512f2342d1122a917d84dc977dc447dc25e6df0f146483c5522e76683f5765f17674a3c26e9780bdc7da0e20e6f8f9074784bdf6839bc7f1828ac7c45d1f60a0e8aa3e02e7618cf1ee33cdf959094442ee1317778e90fe77ca60e10167a6c80bbe4610177c566e9708fc25017b88dc2447e470177b4c4a60e41e2a47e1224b0724a1de6a8ac7e02e711f0771319c99ca1a0e5a8abbe1626b1f22a5663ecf1358fa2a45636ef80bc5d6a3))))
(br 130
(br 83
(br 66
(k 8 14 0x27e8dc049fa4e4ad277e8485173f49e0e41c898d90d22dbe830f74b9032a32746d0645bcc41de62333f41dd241ce96faec998f77f95f47d3f37d0922a83bfd768724e24efd10d93ba5fe3fce71fef7958ff3de0247c93b3c485093dd2eff79a6c41cff1fe7f8d83fce79fa129728c39e4a39dc71b9588f20ee938c7e85b4ddd2ff5db0c3f60e40d1b739077f850e3286bfdbe37ce711b73c1c6fa3649d1b83bfeaa28c39e7e97232b087b94bdc12f3f46dfe831fe3fe4e23cff8d85f26d27236ff7b99e564cd1b0ff8dbc4495119f93b9188f38e0ef78088d8b347c5c47c1c839077fb8d76cd)
(k 9 15 0x4547eaec74915389377ea2c23dfa749be9708b28e021d25b9be8b06f1be838392759a8e3a11eff0839546d7488f48dfb1d5da1c3ddfa749e627e833cd164b92b1cf1d3cc39e2a67955469b08f49439ce2df04d23e7ee908e454b33792e91bf63a1c47bc951180891b7c45d668f1237ea5d76af11b0baf337cfe388bb1fdd2177350e938c8bacaa31d7e8749fb1d1fa4750974aed0e0ff74aec39d1e749fd86474f31e7271fa79bdc7fa5c798e31d279bfd1d36a2d361ce7bc951137c3f9361265999e4e5dba437ce38e8e35dbf55e096711ee73c94908879f9ee3dce293c1c8d9ee1fdceb71252871d73b7c5da563fc545fee38e8df1671b2568f38e82fd66a241e5015d8419e72728d362ec9b2027993d418a8a0cf34b9271be71cd43ccff535d9a425d06e77f8e30d273c0438cfe45cff7e8ed93aed5e46c7394146de32b1464b91b3fc041e5fe1d27ebfde23fdc6bb6186fc348f21a83d541ff1b1fef749cf24b88dbfd072b1133fd1f7887ebfdc6bb66a649fa0e33d07458fd3a4df2424c8cef34b8f33f4df1c7075d841d4622dbe20edf38dfa4fd1338c789c6a322dd31d11145947011c67fa2241dfabb4381e31f79c8ccf10d3c64667a8c7e8cf3fde674a5d362227e9d33f0f191a0ea31ce1fe47ba63a3de02970ff11f0771aed8623a80a46f10e23d9c628dce91c6c4b5ef1123a48cff959c63fdeefd2468983fe26fd8eb7c23e3a11f2d46dce0fe7fd0c96a3dc67bc1d9a8d))
(br 87
(br 72
(k 8 13 0x67bc49b1ce7ba3c91b8c47d0d8991f23dee2568f7384ba6df63ed1326e4bbdc598714051ee7a1b04478b38991333c9d838cd61eb3788b308f49cf1388b333c47b066e791bdee26e8f7387b9e444b9c449bdc71b097599432fcb373838acc5d56654d83378693723a7118237bde3e24e550e79da4e717d8358e33524e6f1821ec6b59b9c23e5d8aa464b92759bc626df1fe5f8f74791b599c61c67bacc8c9c43dd674995855b8c8f07978a321e5c6b39b8770ee37c6a6b1be26f5326e77282a2c9de2b38987717c4d1be7ba2e8f12748dbeab38df6fd)
(k 9 14 0x4245f9669722e7fa1673a3c2fcb34b8fd09fb9ce2e94d871966711951e0cab324c59a5c84a3e8f33c74699c62dc47966fd4b8b71c67b96e3dc445992547bf49ba267bb041c4aa44c739c47ae94dc3c8f9c6738977b8719ee8f8d8cd166e339e4a1ef4188c045983d9dcb34b87e9c66d1a65997459c351ebb0e750d6e719a649ce31c71d1ef010b34dc49c8f1374aed2616689c3c3491e33cac4dd434add289c74d3226b74b8e712e93ba43dc86adc2ba3e4a3dce38888f4ad1338dfa23a711c7252b2a0c4dd30f1ce7ba2238d6e25d83011634ce6e869d23a5ce26e6f7199d36890f18b99a45e8a3a4fb93897305fe3fc6996f4524a8db349b89b92c9dce4dc47bf486a3f1b19a335db252363f51bacb8c59ba44ac8ab8dfe47d2b2469b182b39391f24a7eb8d9a6708dacce9a4aaa3f51b3a489a4f25348748e347cfc47b047ea4a8da22b3b684bafc608e3919dc91a6c8f1fa88a4a8daceb21dc3d9ce9b1c68f668f61e1547d186738811547b871c68d9a47887f9cee38a9fc23cff3498623dcec18088f9ac5b912e325642e6e718e93c4d38fa3c3f61e34e2e0d2f13b4df8987ec5e8a28a34a16e993acd7699))
(br 85
(k 9 16 0xdf2dc5b9bf270fb6f8f1166f35bb34609153051e5f84ddfe8f6f8e93f44d91eff37d2e691d223dfa1fa25de6cd1c63044bc5d0f74a1c3992e9b5b8e95f9151fa74a5c4d91ec17f8bf12e60a3c66acdbf1d1823051e23d2e12eb73a536e716e3edbe738e926e95bf4e71161e7013f8fb2028f4b9a5fe2dcff10f2edd273c245b8e938dfb1d438872dc74874a1dfe739fc4750f608e723a84c3d6e974da243cda65d9be2fc3ed06df05dcad9a4dadc2edfe242ff37d9a8f176899f8e94fc2fc7c74c3cbf23e4190e10efb66b7e4617c77030bf4e97fa1e1e73f43d6e9b1fa79a023fd0f4d8f366a3d2e39d1f37c8ea1e6f9372031f21f1373a1c53c81c7de619c9787a6c3ed2e4390f3ccee06b79a5d3626638a6f1d26e95c3cbb4051eff60a342328f73889846cd38996193accba23489a3e1a68daceb31d38bc4898b3a0bb42ccba224b338a36e75b8a191e224718f82fa3e1c45d3fc9d66b7798fb086afc8f3ecbe1fcb74487dc9d665d21a1158ea3e3e49cf323e5864ee759919454ff0ce1675573c9df6716f8bf17e6f9ac95a320d62a4b9128f022b412f913276fbec1fe4e5f849e832b0318e75b1fd6f13878a2c9c9ba4efb6facdfa44cf323e2cd1f8994307f93acc4d9671f79adc35bfc26f27599278f833c9df6df1f6257550fe6fd0c93bed0623e7d86793b7d664650147d0920646d03a19a6ff47b9d8291)
(br 81
(k 9 15 0x11759ba4e316647d82e737c30485c55ce2dc59907277486f38c41b7dfb071d21d2cf41d0671841dfa74b3cc147a3485860d3d1f7986f0de7f1e29bbcdee7388324a4b4852347d9bbcd9e1033f1e63a4c146c7c789274dde6cf29e9f8b34563ee78ea6c7985dc7cee176871e63ccdf5da1566234495ee738a9b3de6814d8f337cf739c799be256f37b97c3dce742c951e2561032b74b3c253477db7c23e8637df6e741c242f8ee2ed1e47c8d20e7d7b88f18283c05cec307f9685f20c1fd02b39f8f346cfd1fa811e68d478991668fbc459881839072ce3ef35b87111f252348a92e4b51b121aa919485f73f83a0dce20efd20e8d26e2048f838a1c1dce49c9395c21e4693d1df6831664852349df68fbcdbecd0be21a8321a9b1e6b338c4fdc7075b90742484a4e435363e9bdee0ae832cce323610d4195ce3839bdce1826f2cc3b9662f8e29b88397d1a1dc78acda624e7726c8e9c4deb722a1e5660e6776087183b9e3e2aa24ef1a1a0c24f1f799ee9b02fbcc93bc4f23f50949d06b36784bbec7b8977d87bc9e0e7728686a0e425277da0c78871071939dc8697cf21fb1d4242b96f274187e9352eb36f8a7b04f70715992edf23a3f59b071fa3f60ebb1e695a3e8eb3d1e91)
(k 9 16 0x839dcbf20e39e1a83041a361e05d398f24d46f2aa0d76808719fc973e81ccef1f12f0d097399c67d48c4c7b88323c4193747cfc95a2647a5de644de21e2838591f11f2430779a3cf146847c3c47a449591589a0e8373b34788851373797e9121a789c638d0d48846a3b0d6099e0611d79c7c7390679867bcd22106e902f8aedacdf1f9bbcd83270ce3c6463c62a44c914259f0f3981cd8223280d8c71489bc8f8609ce563cd0178a1a71a35ee44c8308fa5278c3e274121233d0f41c2c19f377989178c7444a2ae70479b937434f19190f60878c759e8d4590d3a49fbc44757e3c66f0324a898911f66e869e21f48d11b1374c3c226cfa29137893f43c3064e8eb3e6ef310f89b9c40666406861e7454a50d95bdd2e9b0f323ef15b9ce0f2739dc24cce7396e836f8e71fa8d9bef15f8d337cbb21e5da1c0e6d35b8d35f8772ddbe91898bf1cf0f21ef7618fd0a2a25d2b730443cca5b93f49cbb4050f4c90f2ed0a34c37dce79adcfb131be4788f428e93cc95a4af721ee740c2449d3b43e0e23293bdd0f798899fdbe49c798f189d051d22693b9d6e10fa98f74666e78c9c09b4178c4c4ddbe78c75fa91040cfd0f7e89bbcc405e6f707b9fea707429070d2464fd2bbdd1e3dc79c9c2050f799254052b7bd0479c756e4648ba468cbdc89bcc4892540844e8a8920e44e8a9ba063afd6fb3441d0f3dcc643cf73f895a1e9910f7891e917eb0d2e17e495cf270e63f8e97391112b78bf4339273fba57f0f3dc23d277b9ced31e63ed7e3a5ce214c12dcf312b84a3dee21ab723c39d6e810ce739097ba147bc449b86778bf4e91134950278a6ef387a5d36b3)))))
(br 138
(br 72
(br 85
(k 8 13 0xe73bc77a8c2633744c8492f89c05ce44dda13116727adc348ec042cd0d38c4de21191ac25deb711f7583391f377f88f9c4ff24e75c35e217c632a6739c5f60e247d8c93bed0977b7c7f9137689ba270324eff405ce15350536af14193b7c37e4ee77d8a988ba5caf37d0fa09cefb12f8cc2473bfddec126e7da921fee33ec91a5e4c63aefaa8691da48ddf5314644cef93cbe323bc2fb7cb70ef5ba6ca9a5e8eafc45d0f5b91d5f9beb326245e767fa5e8ea3de224eb33ec7d89b49dde550dfa18d624eb72fcdf598af3bcbf37df64d093b8d5e44ce35b97e6f86b26c8f778d682fd)
(br 81
(k 8 13 0x10733cdf0436691b848e393bbc10d8cc1dda7587d182305fa849cc8f77a5c0e393bf55e0f623e82fd7787b0e6498af411070b6fbec858e226f0b4065e16647d8c0ae7959c9dfa136eb42cfd6781370d97b8d1f5b8eb1d64ae167dd8c8b0eb8688f8590b1c5f6af6f92f474fb1068e88375c2c20c5f38e4e1163afd77bc43acee4d91e15ee32165bacc8f9636f9dc9b2682cce3939d70d40c75c1c9da4efb3887d9073ecae465313edc73f23c839f6df418f123c57a131916671a0e8fade020e68326c8f2121ce62475091ccfab71f683b344e6628096311f1d83b8ddee7)
(k 9 15 0x7723c3b61a831de972fc77841d4c879be7789a4ee70228aa2fc8626c3506116770df86a0e26f12024dce38191349cb1a270f789030fa86c3d0621a98c0cef10b44d1642d2f87bc57e40d13226f139c849317ebbd2e9b1136f96e525313ac0ef2744dbe1c43b935135bbc4679befb3c8b71f619f272dde2df418608f15ba0f0f3ac5bb7dce3f4e710f7ea3639d136fbc4434f14cbad7e10173b043b633071f678b7c899da45d0f44de2b70df3c887a2e7da3c91bc67e60bf52eb311e3b8ef2cc7723e3649c3dc5c49d378694d50477a6f45919dc2ea3dfa3bc899dc8f22e93acdbe38c8f5b86b3ecef0fb3bd825bb8cb3166525013bdc68f7386b26c80b8c93a3644dbe2270d21a9b5b8a0a1b1324686a6dfaf1232226499c5be43426e46f138dfafb378ef1ff2f06771bf423dfe11f1b77b9c478e2594598fb234353223c6f8cf9b95f1273748e4e87a2eb37ebc44348f859de166f124ee323cb8c35fa42d231cf3b534918b386cd4aad05befb3c87f9dedf1da7d88123cff77b04226f14d91e1f48f77adc1a93637d667f8fb44e1a44c89c8c9b2cde20fb999d51efd4b8eb1132e91386bc47581fd0b4cc35e277c6c2270b78893c2c789c5f614c45e169377b7c435be54d1324e5d2270d78bf57eaf)))
(br 76
(k 9 16 0x3bc0aaeba285598afc17f073fdd611e7fcc5ded310b3bd9a3bc2ac2e622bdfee70e73c64e3bc98a8a39dc6fb0fd4be62a290b4bce771bc55e39c71bc58615efb0ef5796ee7668e72fc51966d3053b7de30d75cac5f8bf25ee74d91e1ce4c5e29b03ca3dda26dce1cddecd5b84dbec3c4ef9ea3c869fe1f67f99dc64bde2479a43f5c61cc73b8c8f779117db34399e219dc61cc719b536434ff0cee3448f11c669bbd1f3112b38c71cde5e3ecef889f55e1e27eabc78c9c7e9e3131e2eb1d62bdc678cc5670f0e71ceffaa897cf47fd55e21a6e70e77189b23de2af1c612ea72bc9e91fa0adde3131ce46da615f2f78bacff3483fdde971de15e4bc4d6ee722615f1b759fed315e3bcaf97bc4fb0108730c739899a4c4fb11651b8c7f986790df2dd2e51bc49a28c5192e39cb437d46f11462fc8f5896e793e89712d759fc759e4ff28a2cca32dcd23ebc42dcfe51b8c4b9663bd461decd5b9cc8a1e3270f13fb0c39a1aeb3fc7d9ce3c4fb619d67fd14718df2dce67d428c317e6fbac3f99e6f86f3bcdf0cd719fdcea30f11ce6222c7f21a3bd013e9ce26086e766adc2144d9fe7591e7f1dea3738eb1fe759fde2a72aa0c719de598ef3fd1e3bc8f2cc3bd9ab7419131663fbac479feef4b811f313fd5eef699133fc5555e809d60d53d899fe691ff450c39b85946aaf778d33f50b5985b955063f54f310ff69913858af779f5e2bb)
(br 66
(k 8 15 0x3ecd3186bf10741886a0dd610986a0c7ea3d8639c7d1f6789fac30f269bac39cd375c2566970e710d3f51b37d0646cdf405ce2366fa0de2697f8bb1e27f12b78bf58639c435bef17591921a2dd1980b9e12a7083a02e710b3bd063be02f108fc05ce1e30177b4dd634c1cd064048369bbc41bec3bcfa7594d46602e784a8c7388b10d5bc3cd3898ef3ec5bbc64e7f9251e27f91649cff33982971de7f89fc9d4649d6e8334cd23c45bc3c698ff4bc0433d0f39ce33bd6e833e873adc5f9ce69ce47e9f72b0b7738fb679de7fa0e8a34cbf1f669a32ef24a4bd2580b9e129b)
(br 68
(k 8 14 0x1010df77afc515de4c5fa282ef47b4c0d2fb095d14e67fbbdfa3bd820eaef34d1e1ce8f37c4c51d57883a1e67282df66bf56610f89bb486b9c43ce6ef5ba5c5f9ce1a6ef21ee702bcdda64bc449387b23c2899d7e262ef3fd37698879de8f4bbf49ba4e3bd2ec157823d9a2629777c3c45931425debf20623d0d4b889c044c66f0345828bbc899c70157b9d6e9b0ff0ff3ed0171abc26e82ef1a677b9d8249c57bf4849f6475094bbbdbe10173c4c9892350e3a89a12ef084b9c98bbd2e21eef1cf0157a6d6e4dcef404474f2870e73bd2e9b07f98a124c5091fa12671d05df1d368719ff011fa77cc473c243f6ab1d3aabd1eab1be23c5dadc7f8ef75b7d561fb3115eef20eeb1273bdd6df5f84b95eef2ddcea7)
(br 88
(k 7 13 0x53bacfb0d34dbbc30c1fc8b5f9f52630c1a7553aa1aeb4bc1c2fcef2bd2604dda641d55feef1ed2e3bc19eaa754dbf429cef2fcfb4987594eab3fc810ee599d52edf0699ce9b2a8a720cf23ece73bcfaa3212668bf2ac878af3fe72e72a8c33fc73c24ef154f22fc87906fb39c106fb39d46ef3e84dd56cd2329babc3366e4dd2efb19a579194b936e70cd26d2e2ac9757bbcea8f)
(k 9 15 0x37cfd22e939de80bec2128ebbd1ed30fb3bdbebf15e60877c24cd475be39c699fa77c7437cfd304d2ff1ce3ed01348e71a5fe17e8a39e121a7013f4b1aca9cbbe3aaf1facd47aac478445dedf1deb71f62eddec119a8e8f60f6ef609be771fe778ff3f5863bda68f5788c9a67ea3c73b048c8cd7eb7c425ce78add669711915efd12eef6f8fd15eef478bb5b8f11de73c242dcfd4586f9e2fd4bc746a30c61aec3bdceaf1fe839be1d71117f071e2dfa196e1feab1fef17ea2caaa70739de8f1f67388777a0e1220d9a3c45d9663352e771ce4ba9c77877c66123bcd3758df3bd9a83268c33ac1de8f968e711eef8cc242cd2e78c746a0ce57bc4479ded31de971a638c9bc1dce788e734cf177c74778ef4baec25d0939e3239d6e3c4e723a7592f84a5dde20eeb39c849d6ef69c04778df33cd32dcef969e28ca0cfa20e77a029cb9c7d8af1bd6677b4cab14e59976791f653a2c3bda6405f633477c7497a730173a3c405ce719431c75577860b9c60a22ef8489cb9c505f6df1f6ef668a1b7cef75a0caaa312e0ef43d567f22cd31e2559a6af12e1a6ef0ee4bc3d5e7b7e8e722c6990f59a5c5f9470751b4af376989cbbd2e73abd1e1fe769f6af15eef608515094755e1f52eef0834051658cb34b891a270157b9c8e880a1e7ec4d1643d0157bc56e3ac5392eef11f78939738e725cd377c747599e778973f63a25e5e4e52573838a72e72ac047399e127aa954889f48499afb77a0d469b))))))
(br 146
(br 66
(k 9 14 0x10f14ebb206698145ee40ed30d7390d2ce1e21e77a8659cdc799cf451cee38c8ef43c3be3287a5c418b3879debf206e734e269b21e40c81afdd212f070aca3cb34bc3c8190349e0e2ce1ebf7690373869ce42b29759c3deec309726c80afc87a02d321e26e02e71ce4350769d142fd3621ef734d2e695984fcf780b9c4acf388a1a23ee73be02d351880bbc81a1a1370d419353be02bf2068687f26e02e753bac5b8f70a2cf4d8eb1de758ef3ae8e830b375c057e1fa4787bcd61a3de52b30eb3dd663dd869d1330799fea651599061d70d5fa6e1e2fc3dd66971063be0279a8c778f759a6da61669726c7790d216b375a0c2dd662cd3a145370f039897a3d375305197c36d301738f310143dce1cdde12f0f41c39bbc1370380a1ee747d4c39cef5194f1b8cc248ba0e29c4465eb37b8b721afd6f84093b017783b51f0737c23d4e5548f51bbc41dda4a49ca3dde12b59cdc59a3dee978c8b708f1fd669d26c4a49daa8c3478f7868eb1fa9bbcc4ebb42c8d28c8fd9ba1af759a5e1e21aa7086a6d6e6716e4dc3c85a068790f848eb86a0dcecd)
(br 78
(br 50
(k 8 13 0x1deab1eeb32fc5584750b7eace1e3f4ef2c57e28cbf2cdcf091a63a4fd9c87e9dec18790742c85d1c77c3c77c05d62acbf40437ddf0f8486fb9c748fd3bdbeab0d33d99ea38ea1c839012cdee0ed3f56697879a649c87a1a80a6481a0e7ebb57e4752912ba2bb4aca3b0124e28cff0973b0c37e1a7e80cebf76c2cfd9c8a2bf6561fa77a5c8f097c9c977ecc61e48ceb0f647a5e023ac80bbc698ab9b8bf34d0f9c8bf43e4e4b8a2afcab6fbf63a1fb232ac7787ec8e3a80afc3be3a80b9c0e64bbbcb3748ef1de7325d1f0f84abc37d5640d0973879aac25de70f39e4e146e7858e71094052e73abc83a8ddecd)
(k 9 15 0xb32fc81877aac49e22d379879c9c25de6eb87a6c19c3d87875d052f14647b9e02af0f73b44d96647bf61e143388fee734e02c30af26e1e21e9b79cc43dd013cd2e4057e2bc737385f9664da0426a859cc7f5987347839d4d36518784b9565f8608f70f3cd368196c242acbf288bf39d8639c80bbc6fbf55e21ef312725e1efd17e73c0d361cec32bc81a6c6f98633c4bc3cbf4dbf6831d10f7b90f799de1d68390743dda710ef3b55e89738f355b341ce77a0d9a15e9913641944da15e1ed3741186579363d06f1ed5e4d8ab2647b399451240c69c1d0b30c41d0b7598666877b9e13471863f55e2fe1237c7ba9c7baccef66cac98a1219a4babcab3b8eb424c3335061fb31127339be3dc24cd59c3c4b83facd9af31d254483c9c5fc2cd37587f34de644487c25de2fc7797e2adbe8730c6fabdfb1d3c91439e124d8e24741630f4ba069b073a3d2ec30fd4b9beaf049d0338c75366183be3a71578f6aa2fc39e12b31ce8f1a621e8323d2e7397ec30fd389662fcd339d1eaf0af33cbf0ef3da5dfa25de6475472fcd3212e747a6ca210e61a0c578f73f4e6b310e222ef578ed61a3cf275))
(br 76
(k 8 13 0x868f4f32ec75c0411e3d1a6bb3cd0136d644d95e34d7679cc423e1e869cecd15e6687907f75a5c578af75afc759864d9461fcb74b95e43c8366b9e1a16e831ee7990177a5c7b9ded3059c3c8386875accaf80b9ce62bc518f2578af1e59a74a02e771914698b387887ba4ed5d8e73bc679de831dea70972fe6a2fce793a1621e85bb5a6b3758878bf86bacf73a434ce751c0469a1e5fbf5862630b0bf9390b9cbf445dfa1defd69aec166eb7b8b13a4ed778690e337a6a434e32188f2cd77590de9acc5fb0f0d3738ef2fcd3146e79d85fcd50b3bcd375c055e65)
(br 68
(k 9 15 0xd310f66bf40e6cd7eb7c3dce71fb0f43986c11ce54e1e21eed3dd0e3dc9ba1b0f66adc8799a61a3c37dfa77884bbda61ee19d1d6fc8c8997e19d6654d1f0f34c37dfa26f0f34d1eb71439baa6919097492b2469bc75be1cd8226e735b87534d1eef4babc08b0d3f91e73833a1b0f5f8e711ef70fd86982475091eea39d51f0f4b8869821d51f0f10f3bdfa74afc23dde43c9891eef7eb4c8495338e1e74b9d5e4347b9de9b8f33bcf740a1a0a2e928e8f0cd769e7370d23dca30d87a5c38c42501289cd5e40d162064054784d4c80a06335ef0d4bb9c819da3a5de0e6556067545afd6e9b0ca18c693bdbe3bced405093a481a027ecdc579871b103768835549b759fb0d5f88da1a21ccd26e0684a0c84c74849d64592e1fcef57c05cea710f819235050f7e82de07013bc608df3cbf63a3a477a1eb71de73b4c5060625e1e2630f405dec14d8ef30450e06df14e6fbcdd623a7190f739d7011018d8bb89880cbc809a45dd062e49c7491f590e3978bfa0cc61e09ba9c3c9ba8291bbcdf13777a4e87b8e3afd5786f9d71d16e6fc8c30443a3dded316e2dc874789b13353d6eb31e68f11eef4bc3c8e8eb87887a06b72068f80b9e12ab)
(k 9 15 0xab668bf6195e9321a1e621eb37e9ccce518a337cf332a5c1ec9757885bb5861fc7bc6484bbd9a8f08f0df779fa286f73bd1eaf1fa74b0d2e21e970e7848ab7987bb4cbf26e977e8e71ce8b1ce2ce1e977494411e7f818671ec5fa3ce62ac3de527b1de516128f4bc653675075a071d4d8a726c498e94d91eaf5f83051eaf126eb16e475093f8fd4255e9b55889d443f6a7410f34d9be59c64759861ee3d222f34dd644d86d16e4d9df751669bbf6821faaf1fa79a6e331d1ce918df2ce1e9689b23cb38cc252e2bc1d6af077a1caf8cc7556930609beaf3b8f318657bf437cf77e817e5efd2de1e2ddce51479d4e330959884bdc39e12b31cec347a5c39e1217e73add1617e73a3c73add5e21f1d16673879c3ce73bcf78cc248c88cc265e7385728680c663ab74ba6cea10960abc5b8fd59b346195e1be83c74af1be79bad16a70872cc77bad562bd7e930ef848c11deeb558eb33466a12832065151984c74619d70173a8c334c3518df89851b3448d333dabdde1dea30ef66add062bcb75f88c9ec3dd86a31473711d7e9de75b7d4e2ac77a8c879193bc88a13437babc39e327eb0d1e3dc749ee79c9c799097bc6466adc4755e48d0f3dd9a3dd86fd59a5cca81)))))
(br 154
(br 66
(k 9 15 0x404fd21f0d8990d0ef41bc59a3c4e72fc73a2c809de79a2697084bbe5225cc1478cf23d1f788f186c3c878f138e46253193c50d4b92338d0173bdd36b717610d759fe8308375a757e47926069cddfa8321a43e1241bac77b34889d21d2752ecee2127fba5063fcfb3f51ec34bac45f82f90f42d0d41bc5130f16f887a16f14057eeb21e3f487bc57ec34c8f71befb39c6f86f212df73909404735fbac3ecf110f93a2efd5fb0c3cc86bedbecd4e90d44c0eb19478e743c2486a127b884aec958f39bbde1e21f093dcfe25f1169bac3f61e3ce2643c84b7cfd7d83abde323ac31bec7da329bbde1a43de2cd1ce3c61e4350f7b8f73f91343cf77eb0d2e1eeb7078c346190d97c65ee43513405ce1867389d4365e6309d4365e8c9d4799a61e9707b21b2f7b9ced31ce25e73c25d64350b4050f78afd36b30fb7e8831e2b3868f144425c7f7b99f0d4d98623ef111146441c35f6df21a7db9c8c9faef6690d1072b404d30b323def1939c48a02738f311e91216a3a0dbefb1f67388f46e32ef849091ce39d36598f19b84ade2df41c3447da63c59e73c0442501699e2ef75a8c46c6f977137ea024ad018486fbf4eb4061a33486c24668f33de13232cc778cd30dee212e9212f337c619e6f77fa5e32186fd0eb95c2425dd24251146dd6ff1d7015f875c3446dfe46e12831d70173848e56c346c12f170d259c6cf76188d99c836691f069336366fcac8d9be8375c348fc04749e637e32679172731b75bfde2a7)
(br 58
(br 78
(k 7 13 0xf177abcb333c19ab333dee33dde404ef1ded310e4d99a0f2ef1c55efb3dc44578c30ef699f63bde2af3d8fb3c59e2bc7d9a6f759937404ef09b779ec57986848578e6ef8ea3d2efd09759bcc3ad561c47d91d23b0b78bbd5e15e973ad7e3ec334917dc350912257a26fd59b7c6f9ce21cee1a6f737c80b9d66c1)
(k 9 15 0x39bf443e6ec110f669868f21e4399ab707badcdf3982b986fd1fa1ce5f7bade1a424425ee7ec35011e67d9ef1947a4443d0d1ee424f787a3d2e3cd22224f71e2434733c61e4346f7ba441cd7e738cf46840522cf78a2c89a3243e6e948f71de9bc3d1e39c39d66f78690d1230f78a5d6e9b09399afd7d9a619c7333488a1b69222475fa66d55363bc77a3c77b047b9ce39e2677add2e202779ec389dedf136b705b9bf0d1faef1825bc06aa0df5f966fd3c84dcfb59b7e321be5b9dc5ba6c717895c80912598df202f15f859bdcf13f47ebecef3c90f45c7e9a6fb1e3011a6ef4ba3d22af12f8892f7e84b91f0f12e579372f849097388f2dc304e97f9e63fcaf7ed563a22c266ff7488bcddfa3a4fd5b90144cef60a5cd23acf31d64bbc40eb6faccce3f4c123d2f2f07ed544b9d6f1ac8ef3c4789f7539495c809e2405191d6f13895512ef17e901609a4425015b884acdbe40582e74890f17e6f8df34c669456f231768903cce999bfd0f4d8879de9b5b8fd3a4798ef3fda69b1e6cd47a5c3bcbf74838a0dbeeb113226ef7e9138092b1cf133be1223f0137c80bbdd625c49c97349dc1df09404d28f7fb051aab1d26f9d62bc7dacd1e3bc69bdcb087398a1a1a69bbdcefaabf4738e745ba5363bc8f08f5988f9b89ba3ddefd1137e9377f8779fe9b2cc779ce7da3e12e91f64451907f59c26b6166fd9b8fb3fcfd8988f77b7d2eb1))
(br 50
(br 78
(k 8 14 0x53a0c7f0fe41c9c4cbc4598bf888a72fcc1849294c61adf073b05564047399e7797f1b19e879de5fc4422d0f86b7c95a3e89bcdd62267790f7dc4459bf4559cec1849cc25ccf23a80a1eeb888ab1ec9733dfa25c4463a87baccf6f8e71de405ceab60a1c609137e9fe2cdee212c17389908393a1efd5f851b9c7ea5c7e8fd71bc54ec3073b8e1a778a737c77a3c86a123ecf1b38fd0fd59bc5c667958f13bc789dea31e277b7c4dddf112262473119dde71bf63a1fa84a2444cfc1edfb2314625e22eb808f1404476722cc98a65e31b0cf7da6e808699eddf1108933cb39387b0feb3788599de6723c7b4bbf61eaf)
(k 9 14 0x3bc87a3adf1ee22970b333e363bdbe3dc3d92eef88a3c39dd2758c12dd0e618fd1097ec0480afc3be227eb4c43c87becef7e8b33bd8247869c047ec4c4dce6ef5ba5d5e1a622eef44d829712e5b9ce733ac424d37e87ec756e1a480b9d828711d2edd26096e1f67111743dfa8494143e3aef096889f70147abd561d6ab16e2bdfabf39d4e8902fccee937c61a3d2e3a44bb7c77b041fd124b8f34044baec3b9cd82ff0fe4492e10973c04ef21e39ce380976ff60a1c2fcef74886a0dbe11f80b9cdf202ef60bad561fac31e6435096fbac809fe0e278bcc20e1adf75a2c3f586970fd4398621a84b7dd6bb5382f99f0b2230122e71bf42fbbc33c87778c133c39d82734794f090e73dd4ec319e6f90b779112226fc354eeb51a34698b74ba0210d7eade1e21e679befd5d89712ea77f869a5c4352ebf10b1bf0d41a8c7b8f16f8975facc78886bc5764ba9dd6166f70789fab387a5c21efd59afc3ae0225dfa12f5dc5d1b78a9d8642c7fc7c5f8b33ade30d1f61456fbee1a2374523685cc5fa0b317e2e86b0d0b1ede32b1d677897bad7e69867a5f4b25df62dc5662efd1fe75cbde30126e8d91f2dafb1ef373be223ec89a6e71d65fa2376d788f14e44dcce19e7144d371ed661a24667bf49b9c7113043fd374b88f78cbe023bd0d12771bf4f198c3c778ed166fd878ef6989721e85acc7fa021ee1aa778aed5e99))
(br 72
(k 8 13 0x10d4191e23d0d21e7bbc536b71e29c89cbc5be0ef78c8c7db3dfa6085b982246f17e9bd360f2404ef699ec405cec14787e8d3789ec789beeb5fabc39c6f9dc833ed3a34cfb1a65b9ee4e5ce9b1be83868405cec11becf47a8c3cdbe435fa11afd91841b7dd637c464e7849faef16e9b1fa7fa3d82ab23639c84bdc80ce4df1a6bb478df101609bee72027eb4cbf4e8979befb0fb6fa0c7b8f75bb4c75afc5b8830f6b79c9396fb9e1a434f72dcf30e2df23a9d9e6435be5bce44385f43cf637cb741a6449d7e6f86787a2e45df645c61c3e0249d171870f24edf86bf5e21133fbf41fde6435e2b739c174fe4e47186a127d84de2e577eb7d56b3)
(k 9 15 0xfd3be3a879768f067add1643d822dc3996e3fd0f49ccefd3a420dbe0a2fd5bc8c749beeb0e37e9e6425de0fe771be5da3dfec1558988f31fe3fde2e937dd67f0f63ac749beff338eb0ce6fbfd0648ccf3ae0226e789beeb79a2c3bc78a1cdf3d8df75aed4e3bc39c2477b342adde33cdf86bac7399e39ccf868ef39dc69b0e73ae1a71a9c3dce7608e967a3d468d053b8dfa808b737ca7868e34342bcc36087e9dee33ce628f11e86a0c3ad06b38786fa8c0e67191efd4461e80abdf615e7fa6c5b95eb31668f698599d6af15e8f15eff5f887cc498b344c479a0230e1aeb3f8c33fc246df86bad76a72cc2687f389373bc218c33fa5e7187887a16b31fe1e61aa75d875cbc565fa3ad23979c602af78a645391e42c2fd66c3418fd1be518fd67964418c333486a02eb53a643b91e4db051a156f33ecfd4047d9fa24efb16675b9e1b6904599d0120df621a18291ce6026f2027b7387eacccf1beeb5f87fb04b321aeb55d547d9ce20c5395e7b9186f99a8f1fc835985fc44df75cb41be7f23d662bd9e4bc5991641b7c53bcdd6334af1ce7ba1ec314eeb3dbc4e29d)))))
(br 66
(br 134
(br 162
(k 9 15 0x22f331669c8e748977271fe818f7698b3739f72f0eb41e762dca32ce2e136fb39c7bb4e5e39c9b30c78bacffa6cac5193616688bdcff4b86fa5e460df7baccb7789f6222f73fda6246b71d26facdcf5b08f37d4623cbf06124cbe37d9ab32dcce11eb11263dcc33ad2eb316e9b3a89b12ea31ee73a3237cf724de2b3488759fe9734d773705ba5cb326cea2cd2225cd35dc4c3f869b0d1e3c56e41cf11a681a4eed24eeb5f9271e2eb6783ade317093becf112266bf56619afd49c8d519093c56f236f91b49c41cfe25d1e3ad7f3b0d3599471709b2dd7e2cc78a12b76fc8dce1ce8c9a6b17fa0c3fcc31272fbad7e334eb789071863dcd2971bf23123849e2eb06fbfe32334c33ade29199e5640d2737c7f87f2ddcecd0fd3fd079387f8db0c3488dce5374ac8d95f73ced2346869155233c64eeb1033ad7e7399e49ceb7fa6d06234618977fc6576a7)
(k 9 16 0x26cbf3ece734c75a134d1ce39d363dce75b9a73d087bb4f739d867f851b9cd37599b390d30b7818d384a0cbb16f0f94869b0c34d46eb0a373b3672650b7ac909a69e4739f629dee898fb25ee7848a77f848cf439d4e48ce5d68d1392456625c29e36b36192f2cd9a4ed4d4f45389151ce5d6f12021d67fcac29dbf272264d94f2f84887c8ca3a1f27788264aa1465393661848a329cd28d21e80bc64250cb734c6996f0f1a6bb948b317707084a3c8361897bdc97ab641c24838fd879eec359a5c20e0e12f7b97cdf59907618912ec739be8384a8c1eeb712f7b9fe9726ebfa38e71fef79592f8782fe4e87add069b1ee3f50341cf76188341dfe1a52b2ee12a78cd947399e0757dcbca317e73adcbe3c44b9a6f712f25eb72fb9eb639e6e2dd06107033dd4e05f7ba6c3de0e0bef74ba8c7d897b4dee7886fbddceb3488699f64bc1c3c66e3c506bf20646cd383b9c39c4bcbe9759bdc46e0e48cbf7e9e2739eea7618fd04bd4f194bbdc7b9befb14e2dd66f10832067ba6d6e24683518f712381a0d4ee7668479062ecd383887a0d9eb10694192e5f8f737dcea77f81a69733d064dc34a0d7eb10e73b880b3ce74d8cf37c3f9bee741a8c26f07698839eed388893a6ebf858df73acc4ad1b4193946dce918712b255252690fecda191148d3606941afcf193a9dd755))
(k 9 14 0x16f0f11afb1e625dde235f649d1b43dcf09071a9c977b85c54f1b77877ade1e212a37dc046f87b9fea78dc640eb7f8ef06975bfe031b5388dc05460f34d94f030f34bd3659c3c43e46246a721e9b44e5f015bbc4898f32de4214d81ade323dc2cd2ef304b965ef193ee234519a41dd68990f44de20a78fc0c679f713089db6821d6bf3ec7796ee732c1e8a17f1f42c26dd6b2c3c26e1e79bec41a565d8b7878cf29cb779c4e421a6c33ac879d61a6b7899f47db3483a7a5d8fb34de745888fb41c43e0ec31e649e0f138cbb409d38e47070539964612e7bace1ecd22eff08d838ef5f8b3878ef78c9c468a725c59c3cbf34cca0aa1659aa727e5fa1eb378c4e721ee9b1360f15f9a69b245671321e23e0e7b8a7788a771b0c47c242ed4e143848d2a74bbfe321e26989d3c489a0e59b4e2e4bd2b22644e5e95b4cfb84889b4cfb888a326ca741c20c61a9c6fbcde27f8ff30d1e971391bf2b8b9e6b38cdb41769599a61a3c46c7dc8d9a835192b3c4618c3a1c8c839233d8cd30d2f195388714e3db347b8bf95b0d6665a2874afc5664f0f04e9c7076190f66c8c77869bbd2b7f987111661c73f3dd36166bf41c25d66f720e7ba9d863c4e30ef78a374f23671bdc77877a9e3624ea771c8d9a0f334dde41a5c418834e60e30ccd1a52ea77fc66aafd))
(br 162
(br 58
(k 9 17 0x1ee12e8d16f23798df26df7110f369907738f38c84b9bf197788f37c47d36b77891920eeb12e09b9badd56698971a69b8cbcc5792e918d348eaa8cbbe22212465feab24e20eb320e7fac632425075b9092c5de9724e77a7425dfe2127fa5e3278a6dd31d0e92de0683879bed039088344c57bbc579372f1ee22ed1624e8eb3de223dc598e758c1c7bc451e1ee7dacc24de224632af1661d68d2988bbc4fb3fd1147aadbe20e20e7fc6562970973391eab2743c59e5f889a5dce9b748f11e2ab1d2769e21ceb37ba5c39d137888b17e4de5e97818f12b6e77ba6d6f0d11d6f91d438df3dd9a5548ec648ca2e8ea3d2261817d661a69bbfcee671ec4dcef8ca3d622cc69a24a18ce6f8df599173ecef4792b3ec95bbc6f96f131df1d4487726e8f58a5c38df63ec4c4cf2df232d92e37bc4ee4644bbecd35983dbc57e1f70947a455e15eb318637c8bcad5efb15e5991d47b4c4dcef3391e226af6fafd3a22417cb310e57a25be530ee5788d20c3c91a8977b04126cd23291598b35f99c15f23779662aa8cacd224ad131df5525e7797f312270d46adc9791d6f909166cd2be2e474830df9597c8b8b18c84ba363a88cddfe21c8ba3a9111d8493758abdde8f5589bc4c9b9f71116648c643bc91bdce611b233c519116bf5b9111c677c8c88becf109758c64ce4d12b4ddfe778cf3fc39a46ef8c87fa4e7bc64fb1f73715e399274bc33c8d2eef88d541e32f5b9135f99e26f2f7b8d312f197fc3536fd)
(br 50
(br 121
(k 7 11 0x5ba5c4b8d325aef5187db7c304973ed462348925d56ef39c244b94e1d2975583bc774b88947aac459093dd2ea77ebfc83911538972223fa9e861134b957113c64e25da6eb06fa8c46aac559134bade221de7d8ef23d1aa324648c7da269746aadfacd)
(br 93
(k 7 13 0x246156c1938c184bac23582ef20683bb467a0614e66c0d6e3fdbe43532f11e293821d464bc1c4bbfe3240c4bc1d6e15625b1d4bc24559194dd2eff77ba408f2ce2e77bc546246f1539235593720c57a9c7791d9ba3c83acd2e21ccd1de8f1be77aac7f9be9191748cf64ba9d1a34c3be12304d37f91338c8ebbd5eab4482cde295c5c8bb0cff14e59c4d32fd)
(k 9 14 0x61c1c579fe23cbf1868b2de6e4bc71ccc7fa0675cdc7f883a3ed388d6cbe1e2c311aeb53c34059a063227646a761844bfc40c8c48cb39b9df1757bf41ef1114efd4689bacd1f41cef408fd44b347ea1a8c83f4fe9d24c3d9825ba5e263c5194242255efd778891da3b61b3907b469120f6af30ccd4bbf54e1db073fc77a47090e734d23599471a72f1562cdce69a475b2f8df49c5f95ed32de6e1e28cce4b716e9953c347f9230fb8b87b91d943ecb78bd055e2ccbf22e769c6a7618b314e8d0af7da259afd33cac789a65b9de08d2760ee70a369bac7592e0eb33916a746bc6721075394647ca3939a6eb0a7274971d6a383a122dc9192748cfaa323eb68fbbe223c4ff41d1307fafd3a4b9472715651847bfd074bc6483adc1d69357847aac7fabcb74b83ec1d460972ca1c44abd3aef7489709777a3c918df4ba9c3f883a1d4645d074b95e12eaf6facc5b8ce47867bbd4611e970c26710e3360e1df2310e66c1d463352e5953a34258b30a76f9de972ca74226df3bd2e10eb31bea712377abd7e1dedf2dc38d5e8f55a25fb1d102519da1ce76c1c51bae1a2262fcd383bac2de0eed3ec21cff3acb14263aef888758a377c246f8df7dc3425e0eed6089728c37ccf51c9c519121cd3a7f07fbad5651bbc89addd21d6ed0df1beeb539461e47fa5c51a34519564e5bc35323bc46b7c37d3a4b923848971237788d2760ea38ea1c25cd255bfc2254e37d563bc37e4651d2383a3546cd17e1fc9753b0dfa83)))
(k 9 16 0x28c889fa8f0f34d9d27d15e59859aecaf272888838f367c65d220dfa19c78bcdd68b538fb3bc5d9dcb31666099e33dde8f27274a9c3f60e77843c1ccf39cef232df848d33bdd683518b73a4fd304444e93f646598a3759831d16e6087dbbccf51a0c7d85ba2c67a8d0655860bbcf769bcd368116e3dd820ce5bbf523088c35beeb1de738836f8f33ac9b26b05562ec7fa0e8b23a37dd70d1de7b9e65d84351f6f99c37d02869edd71120e3d883bfcb71ec6745841d867b5dbf54e1ee77a6c53bac759ce3de1ac10fb26de61be5d8e70911e399c69b778df3bca775c4438c8f0598ea0d0e61891bdccf0fb26bbd36fd51a34899de17e779cf1d3cd363ccee3ac759d2bf39d4e21ac11e6839de869f7111fe679be77a4ee907b7799e2cc876fbf50608386b048e9e6146eb2cc4421a7da049a2cbf51a9d14e14f0d4682ce2efd0df5f89b246a746897abde30d958fb16ed314ef1798a707ea9e2e45cc33ae1a2cc9e91aa789bc47891e59b4d76039adde7113c47da0e13675c0d0773bb444d3645d07619fefd1861bef113abf24e37b9dd61cea77f875b3c75b9cff4dc3506990b728d9e59a0e41dda147072e2b386883a26ed22e738739f678cbcbe3c6462de0e1eee73ec6fbc5670d4c91939c49df639e0eed1ee2bcdf7dc35821ecab05b33c3cc8cfb1fe3be46d32fc38e6e899bd5e24e6fbed467713a11d91b7cc1559314348ea46ef0f6df33d468315e15d462bcf61a68caed8228d9e8f2822fc86ade463bcf73d8a0a33276091944d9e9b15e49cf13c893b3c8b8672de468eb7d060f157c5d073dda649c45d063fb7d5615f170f6df5facdfa91)))
(br 58
(br 170
(br 142
(k 8 12 0x1010a4a02811833783bf43f66ef312734dd67f8ff798ff778ef4dc9b9beff7eac417c71788f138dfa1ce46cfd78a4497808fd17e9323c6fa2211eb17ea5ddeaf097749e62fcd326e977e84b9a6fd5981cd7e1ec8f4b9c6205e2fd578878fd489cc819e28b2bc878f1819e6203330e999c3dde975ba6c26e1e4b9a609749d3639ba439bf57e09777c443c4e277b7c718789ec4dc8c479369777bf55e3cc5f9cf010e64b9befd59a7416e4ba6ceb0e23a5def1878eb868bf38c8f9c45ba0e063cc41b7c4b9be4fc9747c444485fd0cef7589b3bd2ee90ee47b05fe04dcdd2e77bcc97a7e3ce6623e71cfe068dadc38d6e38dfe11f3307399c7c71c0dcec18089badcbf1d23a57e9b88f71c3c4797e7492725e5623cc1225c638c5d92ee99bbfc4c57ea18ff95a6edf0df4785b9ce621a68f4b8872bc57adc48b7c9791bbdfaab)
(k 9 14 0x4d9f4758df7f93b20eff3ae52911264d8f73ace94b83fdd29734841e5339488f49c86fbad5615eb73a536550c3839be26dd23fcaf1a65f9569dbae22444e90b357986444df759c4aa27307166df48a7425e0e3ec7dabc1c5f675aadbe1364bb9d6ecd23e166b71867595ec13a61e2760e2bc5ba0e918c83ad3b073a426e4eb78685bc9c55bac3047b42ddeaf88bb410f9d9fe913340e2bf2cd3a33d3612f0f668bf1670f42d232715e4d883d652220e972ad9b239c84ace34dcef93abc2abfe223fc4b8974dcbcc313649cff4bac42c48b162af4d9543fd2e24e4bac53669077a6c7f9de9758b34478bf1bd5e0be618971beab93cbc37d564bced664ec8116ecd4da463246c57936156579dc57a3c57acc87a6cce2ccab2c49b1dcdc12eb74d90f17f0b5790f091919132f5589726e8f5897c559364e87b0977fa3d628321e46c9b11e91559235788d8f6af4e847abc88a1e19e469b58bbe62fd))
(k 8 12 0x2ac972742169d749e477860aae0226c9d0ef8489bd0cef7faadd28d0af182ab26dce41cdf7785ba6c23d22ab2c5e6067c3ce69b25dd31912e678ab09d1be26af6f90f3bd134043791eaf0a1c2d0344c6a9b5b89d74bc41ac8f2cd2266891c4de22ac9d328bf2270f4dc8d15e30caf4e8af26e4dd1e970f39bacc7494380c8d5665035d66267489199eaf80bc63a09723d5e12eef33cb34dc74558ab26e86474ff478f32ace359a4438c1e74d93aad6617e9b0ce47a5d62061c5d1e971224bacd036d1564251d5799632fd1620f6831c53a0cd26e06e7136f711e558bf44ccd4b92f1038ed3536f15b8739f678abc7d8ff3ee6e418b338aac5991a2ce26418af38a75be2127f85fa35d6ab20678a6c4ac89ccc5bcdeea9710e2cc2366ebf759369d748cf3fd23256938bb20e122972f4dc4d9672748d35fb0d))
(br 142
(k 8 13 0xf341c839470b34c80adcef20e41c94b7dd641c33636ef09d83bac55bce02146b314b1be363adbe405e69d789c440e0e7f93b4ad1f17f010bf12ed34ec1dd60ff4b92753bade643c579472713a7595edf13b24667cdd3a7327e49d0f4dcffad851c9d0fb7a5ddf1121e85857c2d3a33de611aa32744b84190e85a4e9d5fbac4b88f51b0e0e12eaf097a1aac5f95617e7157a75fe25c7faac75a8c58abc558e6438eb25d0b43d5e9d77ba45194e28e0e2acc321e34e0e8721eaf5988f29c83acc77a0e3b94e5991d2e1065994e979193738c6f99e27e8db360e8f1be1c50e4c4977faac28c8b439861a4591bf2366a9d1a1be4397ea710eab21e4dd7e6f8ab71abd123bc67cdc378b28712e448a740449a464bbbcb243ce337abc958ff43d0771b0d3afd)
(k 9 16 0x10f42c0e70f7d9ef11223010fb21ef78890b788c15c4579ef1180b0c1de9978a0217f012530715e56c8d538a721e871cc4babd3a55bbe22eb1ce7890f7d8cf304b77b859d6c711673729cf7182fb9387d30441d26518f74ed0f4b91215f2742d323d0bb468f739d4624eaf1cea74c95441d114e5292a891a369ca0ee73deb29d61869a5c60aaca719e29d1934d2eaf08d5594e55106908cf2aa75fe3a442dbe83c842660e74841a8c4cbfe73591062fc559c9073de5b1105d9832717e41c2d3243c698df2aa0d3b2975c341372f9df318597611f190e95f8c17dc9c4bbbe1e41cf72bc748f78891983a5c83a9c5da8c24f0794860ce61a0e30f20e838890b2170798a75860998792724e9983ca43894e9584eafe0f110834e873956730d75bb44ae228ca468d9593bc2ca3c4bace1e2644651109959d04836d232690fb38cb387d664e1df111771b0892f8bb9bc2c858ef4e9372b2e344c3e6205fa7e4ba0f27acce4235561a52f2354f1908d55888cdc266a6ef5788d4bd4f317f8839ee2661e970b34b87fa1e434cabc2368f83a8c3ec83afc59a0e41eb30f38a0243d074190f20e629d24e2745db8e0e7f8977ba9d86fd0419dea38596580883ca519768789ce37e4e8596f612b290a32711664b9074e8e744ce61a24e15e9787a47392468c8df5587fc648ca372353a343ed5e53a25facd)))))))))))
(br 102
(br 91
(br 82
(br 120
(k 9 14 0x1ee830f747c0c9b89bc6d670f1518b9ee27de626cf320c419e68f8184c50647cdc4490a3dc93d6cfe09fb19ee732b67f28841d6cceb387c949b8a73584bdeea725e9ba1882c3d1712542c0c4762ef34788ba46f714192c3d670109fa2d03978773f8ab5792f28a92d1d391371d3cd0f9887f1164b8f33fcfc8ea02af23b0f3587f0fe1e71d282a4c152533c3d6713094c7626244988a6cc4ef47554a6c74266aa28cf7a1955a6a0e162372d534a0c9415f43238d64dc76020d619c8c9cd073526247c961eef08f8d894a6375265e6515559c9294164a0d427281a4833c3e4a2cc9b89aaeae44c9c90392c744960a9f1132ce361144d9126792c3c9c8772ae4a1568f3491301a084b51b2d9dc4592d46cf72da3c96a36515ee46d56b34888dc14f7123032724150a29e694151d92c054e20279891829418e87321c8ea24937528a9688917fa0a460b6109196887dd63a3de8b3914e4750e3cca0c051e3cd0f4151d21e809132cc93c151721ccf4144c94cb1f)
(br 115
(k 8 16 0x29a4cc2c4c8a947c0c838579cd0740e6e20e899aca0bbc24a9b9ce0e89873779dc81a9c0e6754fa1e28c7329a4cc2dde838d81ce370710f92c0d1e49556ed087bbd034788329c53a3c1deaa4d54d4751a1d4518e74d4ed06ef8d91355c2446e8223e678a90743e5a1070f266518e71f06b47cce1fe871355be49b8839591b43e0e495370f71ef1b4194f2b21e21e8329e3707083a4a734f9bf672c88dcac8dc1d133588322692a04538a337d071b10689aae8624e6f92737e8a43d562274743e36770e655a6c44d163fa9e3e26f1b07b96caf11aa4a6e738dcac879ee292738dc7c26e738da1f07083206a196e362bd039bc951f05)
(k 9 16 0x4fd160e68f0d23aa7e370720e859460ce39c2501075b18851d529aac2e36ef11e3b53513e47d363621652f70a39f87713ea38da4e23693c1df249de6226f36f92509fcad079488f8d92c2ccbf277bc1495a0e77865c947bcac4b5da7c9ef070ce10a249649d9ace6ef948731da7cac66712d2d8ce58ce6479b8851de9bdf47c9da7bd8c6b0733b8f73be7a478d896be47b9f3292331b9887b9391fdf276994812524de0a19d2d0ee9ec6dda46c8393da7ca5ee735986b29e9daa6f713d358752c5ee732a63de560b753599fd1f0f029c6b8dbbc29aef8dbde0226a44e8a8dbcdf211f768969ccf37ccdc3b8ed3cd071b10143a2e3e50979a3e1e5341ce76a6c6c8d91ef726e8dbb6321cc652c2428737687305f398cb1f79cdc106f71073f2fa1e0e6770e66b4f88344dbe1da799dc2fa9e3f1b21e819da46d0f7991b7ba3e0a8d0348cb2d83849e5b0726e98c3df221282c9c89b7c83a6e98c3de624687d553121298dbc879adde20a8cd143b61e4ae124960a41c91a56a1c9633297b8f921ef721eef1be1d5de1661e731e6425de24b0543dee814d90721ef92121ae5a05996c2501998358af6387bbc2360e8ba0a4261ef320a40482a024a64b63878a1c1458c5d2929b538cbdd1e9721e46887c94399971f818898aac764b0f0d2898df95c2492a4623e8da69374b63b010b228f2d4d4baa68a89754d2521952b40c963b05798959e71f136479070f2262272712782c7de61066711a3587d841031b809275053789847a4446d2d5991b4b4af8fa061f3906b879033cc65c3e3e0cf1f1ac458ff4389a65f2ab)))
(br 76
(br 120
(k 9 17 0xf541576a72861e7058fa6c44d1f4961e5d9e66b1ea282f32ee4a234c382a3caa90f08fa0bcc47aee4a0a74888f5dc5c3be36245370b7a86d0f39a91410b41a44ba11b3de06912ecdaf50734f88f5d9e64195479a264344dc2c47c6d1744d22752fcc445835a3e051469223abd617391310a2f585a1a9f1038fbcc8fa1a92c3d3626286a7d0f3bc0ab4198a1a5f4188fa1a9120c86a7c8686f8b9138faed4f232268690d43c3ac4d060c33a9e71711a3ac3d1e9722e3d6162063ce2e87c95da3bc77c5c98a3f0f2628fc2c4194f0d9a89aa8b1f44c21626fd07ba3ef32ee0611f1787c942ee0689a16f5a088ba1a29e3f350aa20d0f6189f43dcf2508ba3e4a9ba868693f8fc8445d1ea19ea8990344c9bbcc79d6e3f4182a2443e3e20e1a2630b43d1f136659070d2a90f47d1314e4185390f41cd64e43d39898f7a2c350a43d2721e798f393c7c0d72747e8294c4e0af9)
(br 85
(k 8 11 0x29c41cac8a89723f1582b9c81a1e82895897899158fc15ceed08f4ac98c4dfa0ab4109bcc5233aa36221ad1f23e8f48c9782bcc22a91ca4d2207552272d9785d8579766b47e4f13083a18839891e22e3f03a084bd171412fc7e0731113978a76fa3f2346bd495a3e11f33cf54150e262068dd55417a853a7e47e82672565d9e7438290f44c87a2611c8992c969163f05098c7e068d91f89bd51a11f879fc79a6c21e7f7987ac7d768f176434fe7390d0d63fcadbe25b0d87a0caaf9)
(br 115
(k 8 12 0x24af72aa25c49617312529690f92c1ce640c92c1d1eed04d94e9f0e68311baaca50af91461df5520731419030979f5de12e579f626117138fbe50244c35a3e89be50311f8da1e1fe070728242cea27298d4cd6ef3981e52d878738dc1c5547983c0d1f150ee4ad5541825cfa35c4c28e3687c1c3fa6643e2651c7d0213635cac454f93ec4c8da1f07115768fea2c7ce616187a372b23687c1c8d9ee87c7d1f050831d6aa878970ea92cc5ee11f4de4e4f5454e627151ee89a4ea2a15f210f89a5ca1893d0e5249d2ba2be45163687c1e0b0d)
(k 9 14 0x20e8fd14f70efaa8fafd26aa2be437e7290a0644c7bc1c89c7e8a13f070d6ef8dbd47b8df8987abde0e3d515779333dc44cef8a9f5023d483be61a22e8f1f241dde45c37c1d133cdea7d96a5c263351f276d55064d48fc94f70fa8dbf44a52d0aa8fc960eed27aaa895a266b4c51f9abe40fb137c841cac96c1d1347dda1f46b25a831e5df153992524af73f44a5df15035a0cadbbd1347e2af940896be420f557689aa63377e9d425ddb250f2779f31547832d2e41bdc20caa20c3cc4e2a20d0af986c3c519123587cc7d1341cee1ac5d9be7b9f489c0ced4184f92e40d06f5136659074ad06f706f4492e4952b1131f28a94c1d3ef301ad07279587d14f49d072983835c9e2622a44cf3a09be3ef94090f17687c1c9b87cc3c41bde5643cdf898bb0f296c3c76c6c20e52f7839f437d0f8990f106f79584adef45839ac27de67c84f9765f1e6cb10f3ce82891129b378919f3371123ccf72fd151b1f3989f11b83a0c9714330e0ef724e7b9698783fd0c1fd07470ff519690f0fe971ee839491b3dc20e8e959f68af98684b8db2b12e9fa568fbcc7ba06f508321e7bbce0e9f30c286bb8ba363de560fe39a263e25a8dbd496bdc4fe4217c9796bce0e8d21a46e0e53e3e1ac7f87be51f05))))
(br 88
(k 9 14 0x9f8d91f0709f8d8ca47bbc0e6754d87d0b339a1a94a14398b3869d53e166851667547bdc328799dc79acc59a3c3c8fa252f92529dbdcf342886bdcea834f9151ee751023cc754792f3de1a794dc3c41dda13542d0651c6dde46c8f7b88da0c8f26e1e3f4f53cc779ea8308dbbd06a328a7aa6c3d636a791a347c9ea799194b60e46446523a292d3d653072570d7b84c5ef290654c5e7371537bc361e43c2130faaa324287acfcf732ca4817787aa347a9e625319435ee43d19205de754d88c9e489a04ed25a3c894c3d0af910242a5af512d24a9bc3cca212df2232d15b92c3d02f3119444ea4acf5495022327523285948418e2754b425aa70f86bdd660ca42897a576f50c59c5ceaf707c9db073dc92a2e49622f332cb43e492bdc92bcc79bbcca0f995c2458cb325bdd0a1fa86accf310679bbceb0f47a5c29c8f0ca971157c9ee9b95820e71494ef4ba3c46a4a0e67d8aa6e1e04bc34da26ca33ec54518ef21af74b9948da06435ee41cf95188f12b7bc352e854188f107928ef8aa040831ce568fbe5073be2a7d14623ce623c4a5f30d41a153e40c77c244d8834bc344353623c57a6c9777c54eae7)
(br 84
(k 9 14 0x43bbcf31ee79c442284523e1eed23646eaa37c39c6cf70ca8aa2e32750479fa6579832bcc4951ef7888ef1de798514caf388cdc7b9073dc4fc9deb293a83aacc799f4aa83ac64fa3dc7bc3d66730f33d5ee3ea3dda970419d6524748f818419d62225ca70ea8314e4547541c6c7791b4b60e1d51245475419cc2a71b40e2a8f76b9c8f9ce44d0747cfa47c41b9cea28c89079accea970ea830ba1cf113aa2c41cfa1e6976590f4190f599ce6e0754b922b3073c44ea39cba7d04fc44ea83948a714e59a4423e610d653c9cde890449946d28893a229f3aa0e360de739b4879ee7994353507739751f051ce838fd4cdde2263e28c65a5c79a0a53a2c475057e821bce228320e4b8ef47d0f4490343d06739b81cca382c1c899de7b1133bcf6518a2bbce6890fd9a9ea23a98a6afd444ea1be77c8de62031125683bf60a8326a1fb45329ea3d4e737c37c7c41cde3d67e6fa3e6582a9e363f5033dc87bccf50f340c979b85b1ce370547a3422a693b4751fa8287ab7e463d6628d418f51158791f81bb48d92ef347882bd41a51e47449cfe474eb0548bcc236918f845505228ea9187bb566ab)
(br 85
(k 8 13 0x4148dbd5551fa979bf0d1054fde27ac7c7a8476069b3a8fd76cc4789da1bf1d29d0d23dfa2368bcc5ea43cdf47c95a868f8f347cfe0a6d1e67a9da27f1310d3ac3d362c687bcd1e9708f1d5ea0a344e3f057393f21e81a3c9c85da0c7ddb151365391e8fa0a415ea1070f44c26c6a8fc148da261c46fa6e3ef54688f28632e3f5522b4911e32e3f2d19647d4e47ce429e1a47bf4caf923a7881d63afd405e60ff2737d1b7a8878899fe4e5d3d417d1f1fe4e87bcc47de6df829170ba03fa0cbb41228aac74eb0f7692747d130ce96c3c39c6df2b3)
(k 9 17 0x3bc455de8588f0c71b4a4a3839eeed22a428ea2043a9e5370f03e88bd05ea3cdf323a290710f3ce62fd3b49fbd45389b43de6f99b841a8c8ba9e368d1158093f7a88d166817e8939771341df210a7ebe61a11d7ebbc23e0eed8c879cdcef04d90659cdd0d23dfa7923a799da252857cd8c26eed598b347cfe1e3cc2726583bb41673932be43e60e89a2ef59692945c7c8ed94c3c7688594c64119659d6524b5f30d7ba5c3a9020fb29838338fb298187bca61a29c428fb2929a1d6621f51f8aa0e7320e46cf740d4e651ee81a3dda41d1510a0caa78d845272652161a6321a3e90a29ccb297cb9c4194e1f30d5987e8d31d1faf93b422c2354ef79c9133bc3b567177ed14ca2cc89be487d8c2ccfe2cd2e29d1f10f76acccf3f11e225965991f3bc8facd463b4f953c6c8f8ed8ca020a743be61af74288fa1acb2367723c8ea6a10f98a5c9a11d8fc0c7b8f24bc3c4a6623cc2eaa86a6cea13153c5c4c51f85a2f3527ea692e5989b3aca5eaf11374347ba1e93bc48a49c49de71d10d4a5eec33a85050a3ddfb2740825a25e52f7398f7234a67d1f22ec9ba5a73839dc9b90730c2ee6ef337880974b68f03dcbe7526e232f72f8df4ee025d3c881095a4ef72f9d52eb34f86f4fc5f10d3787c914818f9dcaaa86869be8312d46e3e4dd1741d2e37d06b35188f86f9b8df8691444dfa3dd0a8114d8f9162031f7b8f13f4f249d0f23286bdd2e752268f8739b9431eb1f78a35361bc47c9f1be361f31f2cde22161a45166968b3a083e4e7a19965250c738df1f106b38d8f739c9aaa2f98690746d03206e710659bdd1e5d0dfa1a3e41cf91bf4320e7cc7e3650d1f78a354f05))))))
(br 87
(br 76
(br 93
(k 7 11 0x43ca710f414a17ea17131052ae3e0ab93c8d0f41626f90ab89a1624ea122e93aae3611350cdca094f237ebd446d0f1863f6871747d1e1fd0b27afd8983f4ab173fd4ef122a25e2243de208a559432320aff10e1f52f0f7eb8c1c70f4b8f53f5422248b9ec8dbe438e1e89a5de2ef)
(br 135
(k 8 15 0x99a4725152162737e9334dcdc7b861bc4f99a8f70cef97e8ab0cef11253f50d3c92578bdc91b9d372b13e85891cd5ee4d485c6df278c7c9292e829358684dd1f2aaab8ef0d96cd43cc2df242c9ab0d2378b2c1ee5e4359626b113f4a61f295217150be3e4e23e52b3526a85b2c98a2afd3987ca2acb22a9ac44fd61bec7688ac9c3b91b33cd5f249492c9de211c970fa770fa750829f47f9ac4d4f30d7c9e2677ec4c968738a9e24d41e66af9142ed8d88abb491bc64a23c9a9cc39cdc928959a9431b07f0e7479abc5faef0f725e6a9288d84bd659735495e24944b892bc4cf3586895021e466b23e832524628475255124bcd5fa4ad2510b2a64aa51fa92cfc4d6ae3f657238293507993b2d110959aa16fb3bc288f20fb374c53d888226627d934952a419cde7da0bf4555497ec162ae3)
(k 9 15 0xf90df8aa0a37d2f7a8fd25b11223150e6f94abec9b9f649495918ef28a2266b1729a3bdf31b14a4489ac6df3272dbc47f8f53edbe4464e49c7d7e93545c9a9f31577a5c3d4fd22a88bec8fbe52a24ce347aac3ee2a8691537d1b7c87dc5426df295888432229b82b9c9694145c0958ad05c6ff24625f139688f92393c4e82f512323f4189be55622f411eb2f0ff38a4ef91ea52a6a971363fd4142d1524e7fbe52a6f7d9250afbed363ee1626ddf151f27d91ea573823e37a24baf51f23d85b4495449e262269b9de16a50a0bee2e11341899fe10f231be160fb9396c77c6c7ec4df29578ce4659c61c7157791511371a46fd1fe8991744e46f5047cde56aabe556444fd23e7f90b9ba2f151f29ac3488a1a37e2b2b1377e9de3dc8699d36217110cef94a9e47c8e37ea4249d2313748dbef986858a1642cef7cb7e2b557d8ed444859397dc549ca8b0d2225161a26cef1f6859df2b8a9e43bc93a16fb8a8f986d55ce23e93a6c71a2665a5ca99ceab1969b8f74d8a4bf47bb2d2e1a4f9559cf2b8290d44c89c6c0e271c366a98bf498a1acb22685a1a4366a42d0524f0d65877a4f5524e77d344a8952d957358d87ccc44de365a64e2262e4bcd5fb2b1de4dcef26e7732c4d64e2aaf97fa544d9266f858fd8989723e49e263ed1349be61a3f50d8bce5e27507aa8492c1428e16f18f8769eaa13c448e6e86892a6f23829e2f72164450d91b9d360ed828436472778c2c3c586ff65898c2c82b9c888972572382bdc88a0a414e78abfdc64d4ff07bc8dfaa139c7a9ce32c26f354ac6de30b08dbe4ff73c55de9f)))
(br 82
(k 8 14 0x14e4abc47690f78935534a17b87fce50f1059b9d5cf1909bc15cea911573839c3d42ef12e559ce8e9ee4760a0cef10a3ab717789ef191eea91414a517398c671bbe1e152f70558ba3ef123a4bbbe03250ed4067242c80a17170fb3bc9c8282ce3b3985885c7c92bbe026578823e02f138c808819cbed5610b92c14fb1258e92aef23a8f73a8c80885a32ed9c8ed3ec34bdc7baa4919174acb0a4b0f3988ca1f09405c6ef4b90f41442d054661ef7073959198ea1eef13eed5088c9dc8ea1d013b4f955b2c80901828ab7c9137391522b2b217017d88aa1245e02970fb39a85dedf)
(br 88
(k 8 12 0x7b7e9373bcf738d969b1f28f1364788f8789b23ceafb07da2a7ca6dbe1e4751f71510f2a8eaf947b9c2748b3b8710cf0f23e87b2c7db7d3622ef521e5062efd0eafb0eaf947aac6583e8da8b0f545cba32a3e6232c659468119651a2e4613aef3dd171da779943bd3e5dbd4f6a10a77b84d9d5f621f250f710f31bbe4a6512b50dce9b9f63de3275478779c6670e3150e643d37718ee22677a6cf62569b9de4bd237dd5519388713ec554e31913b45e32ef4dd1e757e9150f7929137aa744665622a84ca49cc5dde8e9948c80c6f78ca3e5626e6e1cdf648dde3f4f522a3fe6afb899d5be97)
(br 80
(k 7 10 0x246f73bc92c2443d9692bc46f9464fbd42868ba1f2578925778b348c32dc648dde657ec7439e4a3c5967e8cb8783dbf576256f71ee26ef759b7c0baff71893975e2cb4fc144961e51925087416169f658ab22e65186195053dc3cbb19677a7dfaed)
(k 9 15 0x12ecb077b2d2e81043d2371bf55643c8ac046f8be81156156df2f84da16df8a9d5f61023abed0f27dce37ce71969f1ce7108ca3dfe27dee256df1ee23e1ee37e8514eb1925687bf5f6691fe23d437b94150c8f7e819c864bceafd26df6814bc44559133ecea3ecf1448f13ecd206f9cbed021d4bb0fd8a8c34bc3d1e1de7da049f5187d92e811563f5e23c4819c9d49f65bb4204ce4788118c756583ac3c8999c30e1e8f246df2261353acdc77ca61ecb4b833a4c25e728892f49d2b14642dbf01a6a04659be8719622b551e5be757d91b44495b7dce13e95a8c10f354b61689a1ecb00b67595cd63618c19e6a7521e1e20419e8a7589bf5e21466fc7c3cb2c3c4ea2aa789d6565da1e7121e0eb1547dbe9b09f6fc9c878cb1fe9390f9899e26fd55be42ace76f8973c59632c43cdf4bbbc77b9c12e7165bc63a09777c950d12ef50f549596f1097778970ef65c95e31d4089a89b1c52ef711e29cf61edeee728a9a81ed37450a23ccd4eafb888fb092bbdce7d87d8878fbc5970b21632c957dc4447c3dda1dee726a1d51f111e2558fb73a8c7792b4044d4e23c9d5f629d2b0ea95bedce3ec4ce228fa6d56df7ca74599961ceef1553a87555bf63a12eff04d5313ac3dc612a4dd0f3ab8d56fd21e4f88cb8ccb3abdc4551e38deee712a23c958791512b4580839d1f152e898c541a92b350b6cbdbe3d9ce4bc7b80d14eafb889133ec45d0f7d87525556fd1568f768f739cfb05d236929b5568f13e44e1e26e7527dee4acf71570f71bf44583e9a47b8f7719d52e4f956cb1962ace78e83fe7e9b8ca4b9d4ab808cb4fb7e0aa9)))))
(br 93
(br 119
(k 8 13 0x22a84a2e9540a5c859f28d92af111e1e27184b47c5d2e8d11b41c76a82a6bf63222ea322efd78a9c839c63e5e62147194679a552e1d4948fd7ca55e210f7cbf4519c70721ef346a7c1f2f338e1e42c7f9f22547d85a1e9f2627c8837f8ff8b925252f589a9de299041c1d1e2527f9c70707571bf4428ea8f4b8454f28f12579a7c7ea0e13171aa7097990947a5e1eb124a83925848651e3258e85362e8f212a341c9a9417abcc46c3dcd51d989091ea42c6e9a1960efd469073cc83a9a92c642a89bc1d4d42bf48d897798831e67783bd5621470b02052f3f87bcc9b91626f318dbf47992713f1b8c9254752987840a8c3cd3e46a3c24a8151a86899e67b96c1dda02ec965b0720f0f24af113141caa12b318dbf41751e42c4789f39c1e6e44d0b2371778bd532a1)
(br 83
(k 8 13 0x7caac851053c586a323282c1c788f17c917768ff82bf422e8f3ad561faab7c9da951273c4ff8d8f5839fa0854fc1ddaa10f546ce30de3fbc5468891b2ac378fef17e8ed3c4449faf5222eb478f920288bac45d0551bc63e11f3f3c4f911947c444151238d2e44df2fd7f847c443f4ca88b8c91be48d91eed08f3e65a91bd48d890bd51e7f89bbf490bfdc70583a340df277a88b9bdfa3b48ba0ef53e65a0fd7a9f30d38e463f40ff417ea36f50969c47f26a7aa35f31f25e12af93f471c54f5a0bfd5623eab10330e2e234fd83a3cff0fd7fb8e0a2972521a82d0c4be1b3520a8d11a494da4d5232abf44ae2e4d43f4da9fbd63689bfc8292d51525416a23e505a18ff9ac7de299)
(k 9 14 0x78cd5191624cc94599c71124a44e6af30ed132f192a2244de73f11e4c838c4ce379cb444cb30b13d91ee37e855c4c4694249d62e379c244c9621da87ac51a0da2aa64b1163191023b5054c85558bf4829064aa354211e6920423d029512f869c69911947a343e4e2428fd40acc769053ac93bb476bf50249c45bf532a111a918fd0599c5da659b8969fd1994887a0c979c43fa1eeb3d61a43cfd7187f3f43b50a0716196688baceb190e20ca4b9ba351eb14bc1c9ba320e242c1cfd1fa30ce38ca3d2e23ef325c7e8fd1fb2f3e5323f488c64f94a93526efd465623e4111404cef38fbac9746a3d5638d4d1fb370f57989ba25fb173ac8c9194151b07058c660e44de647482c25fa9750bfc2649a8f94b64ef38f8eb1d71926efd478fd1e6b11fa41493c95e6a15984de6a994044dd1af30a1598870f69784bf5c624ef31e67c9d68c88acddfa8f0f34b84de0a80bcd1146a3206795a3219e6e9712b157eb8dfe43476c64718ed3cce323d33050ed4a8f32cc4a932e33f87cc34ff23a82b8dfa971e67e8f30859189092794a166ef5588eb21693bd471bf5323f43fa4ef524ef38287ecdc929fa254858cc6c3fca5daa11f2769e648dea46ce33fe0a4148ca3afd11d4452182bcc3ccee47bb43b91ef59b877808f328c43e228f10f4dd1b9888dbe65a23cff38e22994aa360e9f)))
(br 89
(br 111
(k 9 14 0x3cc4a52e75079879f6f91ee282504f2fd879f68123625dee2b8713f4ca26c7da26fd40891a6e8cbf4974fc143d6521d4f31193abf63a1377e9e4388f37e995f21fc4dd013ad347d9273f97449e36799f67113749df6fd82aac3a9021d492a0488bcc93a6af9878514ea9ac44435ea4468a21b2749be5f624a8087f26e22f313588becf51374d8229e4759a8810ea409243c8ea3d502679383acd4e2f955a743de321d5f644c9ba4ef30969966efb26ef71e649cdf1b82832c447da027a88caab1d7e9d44889723c38a44d208ec9cce9313749cce9121e7da5ceb0555aa479a122267f26dea17491236f32ac8783f9ec7ba4e7e91f43cf7227273fd05e68110d42842bdc9bbf4e626c42c9c92bf50214e8546492a32fd2ea7e0aa11e64ddfa0ff254d53a3e49bbf451d3792bcd363d438952650f3389520be38a05fb231f21d5097ec3c11e757e865214a2a6e757bc652e07f92bcc48d074f92344de6f521e91a2e117a0c9502fd50826c49c9e4a24f2584bcc84a3649c4bcd61e26c9d8fbe492a564648f3a87522f2579833c947f22e8f1373a87584a5e1efd22a24ef3848fd8bbd55626a7122b37055a6c978a88f2ac2adf284a766b0f15626eab47884a23354e84453795bf4ab93795cd4b7c552e7512784a22215fa49d137abcdf6b11277984ec9c2764e7f7c90726e93bcc49e0e1fe4af782821f293fbcc1cd3e494fe1fde7055091d101414ce40493c14fef3067409063989cc9cfef955833aac4860aa91094143492315418399066722a7f55cd47c905a28f94166e2048aa0a8305d82a127f55c9df6a5)
(br 123
(k 9 13 0x1da88a74a51968722282858b2e327ea3c2d879be492bb53a20a43e2e5b13e4651f1b0b62025b45d0f3fbcd4af104d5fb0f7c84d8e2f31f613f2ba089f8cbf60a1e687be44d61f114e87523c4d5254e8f345d1e26a751257ebcd3f0f589e43cccb528a52c54e13a930cb8c90d41d1125632e6a92c3d3ab124e92a3282a5243de6a53f89d0738283dc6e323cde24ea144ad29415193c50a7f4f94301fceb0f5883fa4b0f46d4b353f4202a587892a960aa91524d483a3692c1483ca54a2144298c754a5631947a0c589da27c879fe521528329d25828b10caed0fe4fc15fa494a71da83a1c52a442c4fe831417e9358c90e24e3fc1e52236718e32892540bf4438ee3fa4e1fce70782a7d0a23f0512242bb48293616276a1495a4b057ea7c879fa24b0f7683dc95e22931f4960a7f79852a44488e6871191e68776879a1f2925679c150210d87d7d2921ef3589fd96a120a42894aa59609119e0afd11776a0acb22224b2782bcd2620aa907992d83c1522711da3e522cb0f910179a0e6948a150e0693fa153e1da829c482bcc3b632cb21e8c9198290d7cbf4939e665a229d1fa1c7051394d5c6595354be6f1138894c1596a93a88ba14658e343111495e69b10509f82c1d11428829fd972722e87a1a828a0c1542fd40832a1276c9476a5e2565f4dceafd25687886d54ea29b25232758392d1c725799c444543464ca45c4bd177ec3c88c64ea8f10979891c9e0e18c655062222efb48c95c3c8bd05fa4446513ee307593cea1d4968f8ca156297)
(k 9 13 0x3f852bc452aadd62948dc144291b82bd42ad1b7ea0aed091828fd7691b52bc4eb8ba9c8c8eb252f13b44052575c2e363e4428fe9d88892a6a82bc59638c3f91f38cce9b09d3c4fe24a9d8fc9de61dc670f23cd0b2532c38cf33c90b370aa1cc7f8283fc148dbb50aa123610e5d3c84de0a49d373a9e482880d9ce34dceaab33a45fa38c3ae4a3e66a76a743ec3aa6ae3588b192a3c2148f3c8452049ba6a750eab108611d3aac5c73f338554ea1d5c6b184bf4588ed3a8fd428ab9a9352a458bf49aa0a71162858987e9d47ea15350e3057183fa0455aa440a74275524264e10b417eac64af303aaa5563f5021057ea05e23f5f2cb4bc3c518912c4a5758912960a3d4ed3ad421631b15252894dc562eb14a54848cfc8129547050b1388a52c506fb1067e841a9441ac5530f47842bac4a5d6a51d60fe9d798eb3b6322c5fb0f10b518fe24e7f48c1421efd399273f88ca15d6a14f8850e3388e37e9d4948712161e1c4853fa1c3b471c15fa9f08f214fe55479415fa81196429864f8429967f3f50210b1927efd76a8425a813f87591d799ea810e25150af993a74828758e821ee3829c4cb61aa47e9461528c994399fa8c9d51e3b476bcc43dda79c941e52d75c548a8ebaaa3275388979c63ecff2724a9cbf4759db1942ac52f07)))
(br 88
(br 79
(k 9 14 0x3b43a90aeb023cea42c1dd6ff0a728e3641dd6ef0755491e20e7f42bdc1c68539871a6492bccee26efd0a0c95e6ef4790d48c3f66e929cc7bb8cf34d8cb133250cb0ff073ec544e8734d95554886c1cf313a86b2cfe750a9479962a47f79a9475883bac8e3ac839f43e60f0d3fa15070f077bcd4a48d193a83d4fd83a1a4361e754c834c1d461fb0f4643f61e8cc350a0fd87b8c7ea5a1c6858cc1c799c610ae38cbbcee9704dbcdbe0754dbe449e4af31c60ee79256756588323e6efd878538f9659fc8aaa4719159bbf438ceb197faac3b94e0faf97783ac8e8329e2238ca71cc759de434fe83838f90399fe0f0d075a2c4442c39c1dda86c944d8754191b236839ccfb154c83abdc8da1f151ee424ff8da9477be4779521ce1f0715220e2220e0eeb478f90a2478ee2a44e9fd07071f20fa514a61223c7d8abbd461f29b1f27fa9c8a90b50cee4651e53c1dbee70df22c739287b90779c9491a0efd2a88f20e991327d14175883c8d0b246ef4590739975ea3cc778efa68ef3ce4b095290707392c2c4852383bd4839c6779e649507738f53ce47090eb3fc344ed4d236e3779ee7590776c64a68ef38d2e4660e1cc868e671a64779ee399c6511c6f391bf50aa1)
(br 83
(k 8 13 0x8dbb4f73f4ff0f98dc8c435ee2360e20e77994e39188b994a522e21b17388a2858ca5c7e889a35feab0a10aa794787f12d32919529ec794b852be4fd468f722eff48c11b17479be4bcef252df9188d24a88994a51fe3fcd647a1a858ca5c3f87fc9d1b37cf2ab33cac528ff3acca2766538e464548d14349c75c660e7f9de6511923e0e6fa952e08f4de0eed14691bbc38caafd508f908cc45feeb32c7fbf43e4ff3f4f2df55c74236ed38e32142a33790d3f82a4ca5291b2d1da445d7194788988f4fe36f940c234a99f85491aeb25ca54788f08575c34ff077387ea22e312b41cff0d0ca39c75c650a2531952a3dee1fa50c6c46e1238c9da3d29839fb1913f8391542451be636e7778fd0e3222eb9d91120e8594c644c88abae0e3de36e70fd46df23f62a75aadfe83)
(br 75
(k 8 12 0x10f09b44c928eae38799c1d5fe24b1338e1e992aa7d9ea1c7551fa4dc961ef30757c9fa7a8f5454757d8f5495e6df22e8781d5fb0f0713f4eaff718711fe8794384994879d5e68f21a7a8f7928fb4ac4651e4649941bfc41bdc7d9250ca42c651f0f8887503ac65c62727120df6f713621b0919cf74191e2149ca628c9d5c70f7e9193f41d5ee770719f8ed1daa921a71bf44a4f63892942c661e3ec38c65fe8305912d1a7ea32465d60fba39c7193f61e8f83b0c7c93f7d92b10926e56f326e79bedbe1fc2fa14339e67711796832cb5198e83d62e8d3381647146cb5e68f06517e7e214654788ca14653fa0e0e38c39e0e8acfc408ca7199c71c25dea3)
(k 9 14 0xfb1193ed264649487586c3d36cb07ba0e323cdf61c7190f23ccff0f4d871c64233073ba849bbed46ef0468fe83428831d444e2a9283ae5711419fd323e493c543e50d3a889cbe2a929fd563e4ef11a9b042d3b9fc1c24a8acfe0e21465455f7393788dc2d073e5090cb15778ef10d93bec9f932455259d89d9d68519653073fa0d46e707cc3d363ed1d1117dbcd463ec24cce3f542cb0495e67f938f940dce11f8191f799fc958f98f91f7aa34ce9b55b7c81a2e798f37d87ec648bbedde17c7ecdc8b832a363a41c64419214b5e6fb8388dbe4eb1d652a0dce464fb1f671a6f0f1d69b8a37d91b40ca30a541bae321da295d7193f61f07076c6d03839154254a40c1db3538c6df21197f8852347183ce48891b7c88d83cadd623eeb3e48cc1d2587b9d86212a50df7f9093fdde11a418ea7b295ef191156f87b295ee3fcf7419e6fb079928ea2aa92bdc2a8793acc4f63be2a3bd350ea46a6df21ee7ccd47bc6433bbca952c3d961ea4ddf626c3abf5e6df0ff3ee2ae70ce0ea8b9b8468f20f3aaa2ceb376f895a1e5519437d1ba19d5cef90f38b88abe4f51be79bfe6e0758f8837fce50f73bad568f))))
(br 83
(k 9 14 0xeb3dc7ac6c839d6405ee4d5ea9d0fd4447ec05eee304e92a712a44e9c647a360e22286ce425f4388c05ee155434df271ea7ec5c8887691b554be0e4be02f791a5c1d64a48f4bc1cf7768eb1d6ff3dc7f9ee9752888bdc8dbb48f1fa889179a895214a5a69d6ff1fe165414d5117bb8d1b191d6282fd2944fa65ee3dc8da52474a99b88d2a65a4dd29065aac6e330776a842460638e2e11a9f13f434343791a8f06538c8f9fa5c9f88d8f8913791ea3838889332669fcadfa97236f57f846d0771a1a8506f83a361fe71a153e1c5070658cbf523550e38383fe9a8d25ca565c05ef0509182880a8c4fcca7abf51a20a855292f2464bbf442a4a3ae1b391fa86a453209923c9a90a8cd0cce4051975c6c7c88ca460649cfecb0f94893f25d1a46d134cbf5fe294f920a7c9c48d13927e3627c4fcbe1a9907cc352280b2deef111141d2e0fe8511a8f20e889edd60ff548eb15246a5e0e7b0fe234a54ba3c46e0a5087123e7f4e8164cb0720f0546a8e3a222f707fcae221c48d22aa983bac4c8b64fc9f1b4190d28c86a0a4688acc51f4353247882d0d471b0464df3f5186f8d9198190d45476a531975c1d22e7)
(k 9 17 0x414fb419429932ca305111c938c91a4d8472360e0ce87a6d3247d4626c8323a879072528cfee721e7f83dceefb26e5e518ff3dce31ee38e1242c648d8384be32f71197b919405c70f65a5c7191f38dfe2348308d82b8dee2328320a76a848d8394624e28636ed3e5969f08d1191fc9d92a5e1e23519105468f18cc6ccb7f8ed4144b88d20c8547dd60cf0f26eeb46ddb1983881a124750f82c94475098b88f8679bc6e0a8d20687a6c9c89dc3e0e40d0f92937534751229bc16371973a3c4190571888b8df63ed056582024ab8d1a43c3ee1e7b41c4487a46fd095888a19492921ee382c1d0e41ccb026495a76a2a6f05399f60e3f5c621e19e0ee365a34415ee4160e38cff43d968320aa14f87e9964e841597013f5c70f1d621eed9b851bb49f87d51bd6520e2ed4e894a2282c3dc7071064160e4441f4cefd7191122a4ae0a41a65f6ff09b10f3db8cfb888256224960ae37e8495da88a741d45941ca488894a4a5982b8e0e203172531944411b3588899b8d3782c3d96f74b8ff3ed051397da8c71a1e4a89d41487a653612eff1c67dbdc9941c442554620c8f9cc9d38d0e2222ca0c82a1ee34bc1dcea9)))))))
(br 82
(br 118
(br 91
(br 120
(k 8 12 0x29a98a3b0b1395988f0868da72b39bc3c3ce0a4ec53c9d177b84bccfa1942a71068e91d79a3e0614247cdc54a3ab387c9442d361cc675992d22c85abcee28cd30d381ce4f32f89f43c81a1e415a6f311339a484d99c9688f2ce367321e8ea8a4da2cd32be6e3dcf3091939398ec0d4e14193c1454de68ec0c93c3e4b1f12f2f931494a10fe4bd16579dc98966284b342a448da7e83a38a147c4da3f258e819cee4dc94a123a19c57ca27f2a64ab387892a3a5088927e7f59c3de713)
(br 85
(k 8 13 0x4552d34d1b2832723e475de4ac46dcf1d89be49388949e5648893a36cf47c526571724ef34692b073488d322c7f3aa4f1f15e49e3f1373c1420c3fa9c4b906cb9f8e713679cdd1e083a0c4d9e0e953996911ea7ca833910546bcc6088f69c763f0325610e44ab67726c8eace3e3cc60c9c272f38ea3c60a6c464e98eace6e1dc9b1033b8a940d1e4d8a959c764a24b4f24a475d3374ad060979e8979ba7ef377839cb41dc9b398a944c7c418eea78831dce64854144ba4398fe20c8954ace270f)
(br 71
(k 8 14 0xaf10b41ce71b183030f78387ba364191b9b9ce1608d474f779c1d2f2d0834585890a838d89babc26283a6c6e1625d397bc645789299642e6e738d84f9ccf37b88fa460627c8dbcd1a266f740c7bbcd2e22d0310b8bc6ca1a5610b4f8d88d9dbdd070510b99826277a4b5383a0a7307383a0ac38d925277057b883a63154844ee73250eb1d81b9c4e4e641c39cad064b4146724ba07599289716c8f9cc2a7294b60e304f79588523645bce32830850e6e98c896aca46962f390bbe76234971393a66e3cc79a360e831e68bc9422caf74a4a22c9779bbe3b0f0f70ea4893e235e71f8291d2628ed3cb0cac3acdc2449f968759ca3b1f8583de4b4324a2c9e73711d3991d4e49161c7e062772b046bce763ce3b37085ac8f38ec961ed3)
(br 141
(k 8 15 0x33cf32270f0a7429830507b4887b27d0f428899dc899ed5e0d659c94a5a9c87c4cfe2563ce3e2567f27e0f251271e71fafc4ccb10ba5bbc0ecb34f88957cdc77a270f39a841cd0718630d278f9de4a9b83d91635a2487a3e7389823a7d226268b28c859cdde22d03122c353b9c3cd12224879ae2645c8523e87c953721e3fc4d662064e4ca7f53b4c214a928c9228cae41d0534c42e4e7310b8c88ba567313d2c8da506568524a95aa60af7a7853d0c2832782cac9fc4c7aa6293839a731911b0512b92892a1af88cce67f071133ce4e6985890b078c895bdd0745e0b4f3f8699d52924f0507f28e0e41d059392439cf79591928505839279b9cd3e4952b14bb19422288ca4a3b9cd670720a1ce3a11c579dcdd1387842d47150a324aa49e91943cae8516f9b90b738f742e322ab3b879cdde83)
(k 9 15 0x127419fc24b2779a7cef4bc1c8187f47d0383b9c8f8f989b4c45e568388d24f4139e262449f2928d39c2f966d38fc141398799d06166749159c8ce8310f41c0c2329cc3d06d348885a1d5e32c87107618f3659f477892a735524ee987874c3d9e834b879912ef1e6819036190f899dc82b2c47e06a722a6787d2269dba61e834590721682ccc476262243aa3a96a8616af09f19e4fbce0a3ce2633e0e47c82a7caf85c9c3e62629a4fa0e16d340c5089991a7d285de226a116cee285361154752d83a722c64b5508592a846790b938bac84bac65159d90b3cccf8eba5060868599e8334d670f39cdc49dee20e286cf819077bd047bb0c4adee3ce4e9f8284e5d2911d27f22c58d37aa89122d037495c13b49e0e494e525aa899215394956622dd273878969ee5f0d6164f339c4c3a61e5190f8991343de6ef1e6504c327e0acb22e3ce0e89879bde3212783a274130c9f82854e7693a56779394966f5513789a4ee987a0c44d9e778e9879033dcef092cdeaa74c3cae9b4b8304ee9121eaf24e818f37b92525b13879fc3ccd63de0e2267b7787d1f2871ed9697096a5e2649e0e20c4b883a1507057b91f4de06136971fc77a268512e42a0e1e5715e9987a9e67cc4c4c9830793a064149da4f077b89f2c24c9ef0715ee915f25879cd420f63f8e71322e898a9a7b2b4de1e8313b8792f47d0f89acc4191f458fe42a9da729)))))
(br 96
(k 9 19 0x41c3c4b9255088521ecf28d07071ce5590f4bc4c829051470773857c5df639e2613f0739c2160af741d0c878419e7031566189789c3e4240d0f13e67881d263e1d69f1cc9d79c1e3a13f1b12e4fcdc87a3c418f743d1f3b10f4b887a5d9f1382a347387da8d1a3eccb4b81962fa1e1ce6f054fa344153e51b9c25a82de49d8387c9e74525e5793e879e7297d8f38990f18e6e9703e4e651c7dce3e4fb57aacee19e9325c41ce69f1133fabc44cfe6795eab50855946e70f341cfe9711b256f7828f3878590e6f32160e9f1ee44e061572b44c39cde0a0fe39a7c82a8e0ecf41c9c4190e7389b91b4de4f05093c1636a14f8fb0739ba855e41c8ecdc46e0f05139579eefb082cdd870f1d623b2551839cdd5ee747c2c4b89727d421174bbdc44d2ee721642dee1e73724efb87a7d060c359474eb08a93992c0e6e4150b95892c163ee71053ee428f90f40e4af747b4c7d8fb4093747833944594e8771843ccbe89a4a815586918626e6169a3c69906814f889a748a91387bec4ad0f0e6f393c159e23d1f1f70b13720e5212969bae4b0f013e7390cac65c7e8a0e7210e7419b887d049f13ec394c15ee9b24e90846d2750ca425c9f509cf251274f94620ca348cf34bcb60e0e64f94757a841cd5ee785841e5679a5c48abcab8989712f2112f2d10e5595e4a4ab4bc4c2ae422ac9f94a4b27878fb0a3738a385826669cde53555045195e55ce6657dcc4505f2194a6cdc25aa190a834fca451a86ab7dc9c698a3b9d5e12332d1487d052e51d433e54155c4e2aef)
(br 97
(k 8 13 0x2328316626ef741a7ce720a4151a3f91f69a9c50a0a7d81ce173729da61364dd1d69c0c81834ce72b82c6dce10573cad1f2329da0b371d6266514d84ba6cd38184ba6cd38293785c961e8f1277d89cbedee23c82c7cfb73a8c49c93bec1d67246d2750c2d5e41425c9157c65eecb1a6236939a70b082cdc4f92250ca64efb57833a7e57c5423e6e4889b2428f3ac0c8d89ba37194888f46e570573ba48d91a3a49d11a85538829533f1298c8f74093b2f10642c3d2e32c4a48da531917f8d8e70554a1428c8354a5c6590aa11d242a353e26eeb055a9a6f0f272509071b1d620e370b08dc66724648cc6d0f3190f82a351f07)
(k 9 17 0x10525e9c93efb1ee27c55ce5f7191f2464329564fc55f6ef2720639bd748e9cc39c9d430b0a322dde839ee29c8f468a727c83a2c85abd421197ba3caf27df6b10f745e0a89852c8514127d0a838dc160e08541c1c7888f75c942850a78c4e1e2ac44e36106857bc143cd4e67a2e7bbc68604ec94e973c3c87bdd360837583accef323e1f39039c5c6787ba421d138782ac1dd6850f38789da0d133ac8994e0ee8541c6e0e7f0236693f99e83839cea320a3a4cb7dabc419e212283146659c92539c5188f42a0dd6f78c81ce3675a0c75a1e1073990b1b50a7c32ce69c839a0df650841a8de211b98a5a92a72837a890847c3e4a28c858ca0dd6f721e4de7246de221e990e6cb50abc749ee2649ca5a3dc39a764a8f7580a28b966728f073338f64751ee9578f14944951e9f92575a0d46e78588ec5c92c3c929e6cf0695190f7d84a60a7f12582a3c4951e28c85a2e8f8cbadee8321eab08f5184dc8375a3e0e23c4751f0f10f39abdd2e7548a721e42c272eb85b9c13930d8616f7087095cbe52f775c3e4a8f085c951e24a8f7391f4bd4e44c47c949111f496173923e89a4b0f57a6421739494ce4e5258b91f08f85c95ce17c17e1617e2f3908f54a7278c95eea30914755e2728e93e4dd5e47c2dce26e8e894bee26af20ae787ba5a6b3))))
(br 142
(br 96
(br 115
(k 9 15 0x8ca1625da65b88746c4c7f9864ed6e1fd47071011d4875789fa97013f90107f80a8d1a5bb8c829563acd349dfe20b1b0438ff397c88781aac46bfe261fc9f3fc5b885c6ceb4f9ce0e0f93faac9712e3fadc49df2af71a844592e1c7174151a47c8db8cfe27473127074f89390740505a293b1f23e3fb8d4649c28d0e551277189d8f9fc145fe4bd0f202ff7194338e3e8d5587522628a8d399372350305071db4e946aad6e771051bf131a66f87312f432dcd337e1307a287f28c43cdf82adc8290b83a7e3616f3f10542d024e8d349d0b39a7c5bb7e6e4fc7f43c7ca0240656df5593f08da1693c267e7f43dc6830df0a255a7650a5a82c26869a88fa0333133398ff84bad0f40e323acdf4144152671abc4390120c7d8ba0aa38594d1d4808e381aac3987336c156e40d374ac82c7c81a0b3d1f282a0ea36990521701037e671780cd4819fe7193b8389dc1c99a06e380c2434cbe4166e4ccdf80c7d1a8f)
(br 121
(k 8 13 0x3490271adc2ddc665a5c0e6b70732fa5e0ed319e41c75a4f1f1bf3713b0f4f8899454de3e8138d6e3fccb44c8ca4f3712f43d9681274e34b88d0978c92744cfe20480a3e5146bfc878e98fadd56771be47ce333e4610539b3cff0e6df9b89d8786d1848d23e87adc8f9024391f3fb7d561c70f155408811851aff25689a6edf1134dce64eb3d2e23e9bbfda69b0fe38e1e2049d0fe24e7346c1d3e49d3f27c38e0e46505939fc408e955c3d6e1fc936f9272065164f071198092782cdc74a759e8304dbfd9e07f93bfc49e0e734f8d3093c7d1355927719fc93895c9d073f93741d3e40cd34de3e735b883a7cff1fe87b8d2ea1)
(k 9 15 0x55adc9f91a4fc96a3d2f0721e15ecb43d42073ada03194b84ba6c46a3caaa1252d33809dd56ff2561fe47a84ab0c24691ed38f8d38390711e4daac83b4e4a33c95b7c69c1d063fcdf11ecf039cdd9e6fa0c8f88d7f8df418ff47c7fcdd1e4dcdf26eff4daae02eb0d38f9be49c4dc3c4dd138ca5c4b87f1cc97938e344e1e11e22caf3bd2c759cc9715e4b8cb39c9e6ea109b6793526d193b833a6c4ccce7723d1aab7f82d8feb714649d0f5b83f9d53e0e72767c6423dd6938df918b787a3443d6e426329707f24e734f89b9cd0f5b9091f52ea126e8ba520bf4b4252e212830faa32351ed38383992f1312739c1c9392ecb0b7368731274ce323fa052e2dd5644c7fa1ecb24e87a3737469dc4fd6e0812b273a5c1d3e26eb716e9787887aac41e4e736790744c44d6f3709f2dd028d957436fa0c9991743d6e0cf369be838590769887c7d0946a3c25239c2d9e28b136f88f2ac4b8db298790f49c9737dfe9b82ba42de0e43c49c3eade0f2d4b841adc7f88f5b8f4878b78fcb55643cff0fa47c1da643cff37c1f48f30a1c0ef2f43d6e7f9be8f84ddbe691851eab46808f81add571f23f0f12e24c25d27a89650634d1f0711f4693741c83d0d0647d3623e8d47b7e0a49c4de26b711e5587d2ae270f07521c771cc3a8fa9749c38e4e69ce66eff01273739a7e4e23ce323681937939cd6e0e6b70ff39a5c8f69c1d42f9)))
(br 91
(br 116
(k 9 15 0x22a6fa7f3726ed30834891632d2e20ca909e33d528b19656d06979b883284d323e47eee20d9e20eb7373988311a8b196971fd020ff3f22c9bb4d1e22c0ff3f34c7b590fe4b9a7170ee4699c6986b9f8891d6a62251aa955c3c5093708393ca5a6234a139d0f77c2c25ce7778f310f79d4d022bc9739c77c3cd34780e64bd4e1eef5592771c244251a7392e28c79a1271a5e7e07f71a34a121297938a91cc7f0fe4bcfd0912e468ad99f371533eca5068b8792743c9387f47ce74525e12e7d0ae8329cbe87cdc25c733a90e1aca77991a8f21e51a4f2969c1c146698e66fb9e3e37e26838919e65f10653b4caf93841aa47314541b7c20d9e6fa8c93a3e6f8b8d8d5b8799c6f82466567a0d2e1f432a0d473f05387861a87150ca39d6519a5a2c23e961ce3eaf9b84594639cccd33cca2a2b1305f29c58eeb37a08519a6578e71fac93d849498ac5c92a9e4f5962b3233ccd38fa2658d133cc20d5257a2f41266898771d5e7599bc3d5642cdf1be85a0f1514b3f851cfd0641d2e5788369c9c1b483ab69fa043b91e59a261cd0691ac89b2269ba0cce22caf3ec3e5211f5192f0903e97c32c55464252f3f22a899158fabdc70523e15f1f6f89b47e7e47da624ef31434dc41d0697171a657a7e12f3326dbf1328a27e2255e6997e82226af34c8994e2bcd32fcfeb31f82850d06df1373bd1f51a4e20c9b6f99c44d063fcfc23e6e8988d77894a0a26d9f3f41a2c4148733cca30c7350abcad88722e5493e8323e6e236268fb4e1610692acc282a992c7c3cd1e19c432a5661528b067b190c67bcd073727e25c8b2bcd62cc79a0c771129b3388354c4c5088b418ee22caf8f8974dbbe1ef1)
(br 146
(k 9 16 0x2024bc8d0f34ce72067ad0455933779ce39c9399ef3a1c6457427dce20626dbf432cd5655408518fe831512aaad1305156237057c91b4650f34de60e6ef57877ca47ccdd454ba841fd173a8418cea2d0512113544d343966a110f59a242ad1250abc80881a1a2caa16c9891340c4d9670f9cdb54d0f3a18cf5d1e627e45c7e0680d14c20df3bd0f34a0c41a068954bc43c51e1be789a50650847b4c47a0aab1122bd1ef1284c211ef1548559e26726e719561171325e8fc0de343047c3de2a9ae82ad13050d3156679e6694788b4182bc8b2a682ab44bc47c91778a84aa5d0652acf14190334d1e0ef39a841cde222ef122e735091338c8ba027355a247a9f23bce3559a6415ce45d0f47de28f57849cef216df40a0c719ce20de21cc7755a25462cc8321e15159a0de27388da1e849acab94e9f95e84c7c9fa3687a12b355a2446c9fa3f0343d5646d0373847e073f2bd1b789531e26169a3c34de6206838cad37a9f20d3546074327294aa31778a84fe20243cef37e1281087cdc84ca4e33486fa1e672aaa1cfd0940a0c328799df0940a848795e69869206128f4b8f4718e32062be669fa4f1954433a87410a123e3759828ab19e999c69777871c648caac95a5ca111ed31278caa22671b4deb209b23e7e8b21e6f99e972a6530579840da623f0355d0411f94b4e068da844fe5211e9fd4637057a8d314269bcc47c8f8188fc0eaa50aaca186fc7c93cdc6fa8f1bacc15f228433e7e33e3669a3c5091e19d369723e1de8f9bf1323f03a1a2c49d0647aa5e26d)
(br 156
(k 8 13 0x28caf9b91727ecf8c867d6e3e2cc479673726f1f8789f99ea71319fb8c2f9a61fc8b19cd353c7e062848bc2c509670f0a18786b45a6c0cf0f3f9161dd5e2cca722c8d69c7c3092247ccef389bc48f91f398d34792d71835c4d1f7889716647b4c898af8f92d46cd383a1ea112f89a3ef13188f8cb0f20ed30658fbc48fa264dd0f34e0ea19482cccb4893732ccb0f08b56c509667f87c4c47e460fe979696d25a459961e10239a8446a3da7077989fc0c48896acccb32a068ac7c4b8fe57833c3c972bcd6235a71355be49ba3641d130cf8988f83cdd2e46c25d1b8391b89cb44fd134b91357cdd4242d030fe47c1c83c6c898f383824e91ad97e3f2905f3990742d065390b47cdda623f0325a6999e8fc4d564dd1f23e22e6ecf2868fc0c4d9be11adf2bc5994e4591ad38fc4de2f5)
(br 166
(k 9 15 0x2068314181aac8ba069707327f1b838938a79f91f0971839d1481b8c81aae0247d032027313339cdc50ca34ccd38faac538519660f1b2063f8891643ea3e61519034b89bc6d5ee382b9c20ce71be282598daac9780851aac8ba669712f190e68d89771956e784bbc38c38d1a1fce34bcb4a791ed3839de41d1715671c9e3211b38e468d10247a5c4646fcb502ab8088fa4f1912f0112e69a3c958d383a3e732566f8489a7458faac45a7e96cdc9ba571b11f5193f4bb8e0af326e8d841e5b374b877a6eaf26e13785cb6532726e578ff1b40d421e74949c0be4f8ff0732ca723d1a49cdf40c7f41c6e0a1664de3f0b23f0326e8d91e29d298f89ba0496ca49fa5a8f79c1da64042ec5d2745446a5a29e57c5cdf82c6c33d1e33d960cea734e3f0355bd49f95e29ca1a6f177a819f43418d326eb6f529620e7f1913e678a32bdc622d3622caf34eb615e69d2c69cfe3337142418a34dbbe160cf4194f4338e0615677a24a7122b30c226f1740bcc418832256637ca1cfd377997602f1)
(br 46
(k 9 14 0x4148abbc8294269bd4468af508df21f4982be482865698af50857a8441e4e81a2ad37a8a177ca434ce73291a252f92a257bd5421fd51296938a76fbd4a4aa2e782c6c52513a1a3623f4346e82818df80820ab36fc6c5054ba1a3f037a91b1be8dc050f2c651a870977aac8d847b9e062ac55a0ae73f8ab23e8da0f05519093e50557b8c465de575411ea8ccd66e8988dacd35809510ee59b7e3e38c50bbc3facc6f9de67a0c9b86fbd5074b2a2454f5aec7c8593f80cd686f121e3cda614241da6f508b6f88b548d34790f21e83284d339bce6e232a30f9296f339c3c3ce1f0337c1960e47dea20c8f79b4c399073d4f3698ef57a86524148d1f281a8444e52829e641dead315182b9e36206830a340d070515ea12065441fd1248d060ae77190311fa09138193f40cdf80b9c0e7418d9414b5be46d0f37e12ef22a3bdbe52e365054b1a71f81bd482a02848829a71f819056fa1e21e8d2032d23e87c64d223d6507f3b9469ea7f6b2c75394bcd561ac81a36e30d6ef122a110e43cfeb326e4c69e4c5be37c85a06cfa1a0c26f1b71867c2c98a330f778df80cd421f374790b4656671d2ca59a6818448eea30897aabc89c0c47b4e86146772cdbf1f21e4de027190f26e80d5c87994d38f90f0fedf89bcde375)
(k 8 12 0x7555a2c1d5568725c1de679d52e9b1ce3e4a8c14f1505568927a678cf23287cf4d646cf120e819e2a31ea799e2cf9889f146ef12e8190378b3e86831de204977988120de2a108b1ea20ea74dde68f6988b26c7c9ea8193d79a3d5640d0f3cc43cb2ef1ea778ef4dde68f4b8aabcc77d0c8789777d4c779ce87a333d1ea40de6cf419053bc40d064bbcc579a68d87334e06f5509b4212e39d919147418288da06a120e9ba068dc1482b4dea276e72844cd4333e12977791919f05106a11073bd1996a26972b69bb4de67d))))))
(br 97
(k 9 14 0x8b206a711a698f93d4e35887f9c71934e1297057bd60a4d5e214e1fd06f17fa1e4aca74dda64147ca0ae373825dd7191392c5094ba347c8f93d67246a3e53612d383857a8457a070543c82a0e87a5c8fa0e41dea7cb4c9aa1ef10fe43d364f5a6e792a3c3c55e25c4b8f53e5a68f8387710983a3e9291741c3f91b4d496028f06180a4a8fa6dcea310f2bdfe43c8792e9b7c88395e40dff0522e977ab2c4dd058590b11ed324e69c148287f69a9e3e0e38294b789fc82a129734c22b37828ada6f351234b78abe2e02fd2d41789c634caf8993f8d8a349cd38fc15ce14238d0546a7c8289b906eb8ca3c2a63651b9c19ce39389fc656228b1984a5c538754251f234a347b4e0e13e8b2bc11aa70ee83758419fcaf93c6423d163f95e548419cca714e7f2be4f050b89d42454f179a88f15ea7a5936f115e9388b11eaf289273a87f2bc3f95f2782b9c9f8ee4d9061646d5383aa2f350eb45e13194783b91e53a3453c9c3e8ea9b0a775a7e1d64f1933a5dfee9)
(br 89
(k 9 16 0x8799f1b32c7a9d650882a8dce23da7070a0c05562adce1fcab156e782841c9c2ae02a92568fa02899fde2df10f202cf8d996464a139c4dca747b4e0e1567f2a467bc48c8f13fc3de6122f1096c055620c75a6a8fa87012a313789fc8290178aa5bf75041cfe1fdbf1b2840fe54c6dbeab34dea1a6a308f69c1c4de02df75875a4f1928449cfe1523fc15beab7984055f1708f80b3c67bcc8b8a746c4dd524ee871780b7de20f63bc04548a9759a70720a8088fc14559e30154b7dcf4d1a60be41a8c33c9d1fde66fc3de20fe2ac7f6f9970f44c1070f3f88f69c1df241c6faac83b4c89bc5eb3907f2a5274660e49d9e1271133d8d9fdbe11e7f3ae1e2bd4211e7f33c3e64e4d819d07055490f1478da1e8b8a09764f053fb7d5624e0b28f83bd423e0ef9698698d357a3c0a2674db7c7c93352cdf8092738e0aa3738698eb2be031f0cf3f95f17232548fe45d3b0f22e1fd9e2a49d87bcc4e87b0ce835489488359e8f1b11749c82a26832ac5591f0f34903512262a61e9d3fb7c37ca5a8aa89071739e02117b1aa23d82a8de3251091473f83883cfc83c6c28d9f2714649cfe54b7e0a19d0b46433a169d23649d3a479fca98790f1278399e46ce3879fc42e9642d279b92787abd421fc2a63687b3c22e7f2368baa60adf55824acf07f6795f438b889a2ea926dbe52ca5c5cf393c1452c50cdd5e1fc5f143371468367c2c67a6e0a633abe4e1fc47abe322bc4c4fecf3cd524dc3de210eaf24e549370f10f24edf5488f42d462a451c2c9bc9d5f0511942ce351c1dce07f8290557c5c43843aac9f95e4fbc48f82b9c27c8f82c3c29ca347c1da6e9)
(k 8 11 0x2267aaa487884d3484c650f3994d9190943dc6ef0aec2c4b93f27039c669621c7393bfdd27c90f21287d744650f84a5c38d0f84c9ddea10719d51e3d64e21d013a63223d5224e87137504e648d4143a2458d0f71a3c0f51e4491748c8ac6c71c9d0f2c91b50e127777aac20d4625dbe28dde37dea11f1910941d4653a34a11fe3be12977988b28c4dd4609d41a8e468d119849fe9714b4595e4ba844b907419370f7486789d2a53e13b3d47c3c679be43c53bcdf219f0b3fc3cc79a751f0f74a344f99e3cd4e3a493bbcf957a8596b1)))))
(br 130
(br 96
(br 70
(k 9 15 0xdf1061e69b20e4e89b3c4190f4a883c651f9d90f41cf70f7a6c652d93a7c49de63cce7106f79586fc9e0e3cce737e262dc2fa7c5193ee73ce3e25c4bb3c8c8a32334d93a7c4fb7df64048bb2c8b89f7b9cf2b19e6fc4c49c91bdcd63dd43072024f89f738f734de71f23e39c51bdcfe49c26bdcf312193c1d3e6795f49dbefb39d1433cb730cee37d0625c79b3c41adc87a5a26c8393a7d0220e970f393adc3cd6f1f08f9d32779b3c999072428fcedee39cf341d1f11f3b85141ba4839e6fb93a7c44d2e203134d847de69b20d6e4847dc9d3edf39cdc419861fca3739be1e674a4d9e44c89a02799dc226a13f810c6d39a84812f9be835b84b4e69532c3984acc29532e4e6b1d2358f71d33725b0739a0c47c7f9389eba5be41d1f399dd3f1b1d225689c3d1f25689a1e44e3ef31038fa1ee95b88da1f136787f43c7727e46d273fa1e83738878678fa6c7da0dbeab22e4ac99c050f7389f0614fa54286f795a0e1223681b9c95bdc0d651399073dcd246d1930a7c958699bf1f196e99e8e796c3c4853343dce1b47f1cdbe22e4de373d485ef019da3c99a4e7b9220f7a0c7c939ef192ae8386fbed0734c853e23f35065937377ba4f1923e3ee6e4d85165c85e612b41d3e87d048091b4f89bbdc3ee8a9bc9de719136197014ad073587bcad01478a9a76f37d8fb4ac3cca29f50c86da3dc26a440d74340839a84ba464c22831f1f72124e8d88f7bc64a29f23e0a31f9089b1343bcdc309029524e21deecb8cbcc4dd3323e90a6c8f28c069aff)
(br 150
(k 7 12 0x13e8fa02df11e20c8f46e5649cdf8fc3c47d6e69839a844dcb28393c1c49cd383855c9c1ce4e9f28685c05befb0fb5793e1ad0747cfb3f84fc7da614661c7cfb44c99a8661a0e24626b73b8b734c34d2746e56839ac2053e49cfe156476fd0c3fbed0615e39adc47e9e47ce6d30e6858735b887d3c73699b51ee71be0734ba6d9e37cf623eb723e49df6df7c91f10669a047da0e8f9cd3ef3)
(k 9 15 0x77156a123292a3c7d8b78f883c2cd320e42d1374ade522dc2de4ee78ca442dda623c49c9d21738931ce339a68f26def2b026f0b93ba56e49d9e40c55c9dce252fb2172544c739297483faadf7276f883a567dca44dcdc54e569da3dee830cf4d96e8c87da6c7b90bcc4cc79c9d4224eb74192b12b47d3ef3256e78d941095c9d06e7558631967d9a6951ce39d56777f84ad1e40d279b9fee93cc5b93b479863fc92a3da6f70af2adf62acb73b91b07f93aad061a71f203334dc46e8e80c94998ff7ba372b47b9cdb4d0fb938cf81893a0dbe1dc3ba7c4294337df6837b91f1a6f73a61e0fea116e7b89f739ac771be39cf74f8f75ba0e36214911229712e69a54578915b93ea119e2468fd15377b9be9b051becfe738959fd6e39c959f6f74f874c9d9e16e3ed3f276fa0ce61e6fb2267d9dc33de687a6c4db4c3cc87ba56e50cfb2dca19f69f7b887c9c4fa4ef324ef767a0c4f893a7cee24e69a7c9badd06e740841c9c34ba46fbcc5790f2271f5b8836fbe437d06e75590f27cd30fb6f893bedee830ee69879a7c9badd4237c7dbdc27e4e49d6f37419cc738731ed4239cee1374fbdc9ba56e716edf41c6c749e62568373aacba1062ae3e44c838790343dd244c9bc7de6b724e79b3c5b89b879e624e9b1f2b74188fa4ef908393bed56df0b7489e60f99ba6c4ed271ce56b730d0620c43a6c95a3e9da3da6f711e23d5e26e835b88f13f43c7f939be8355b9cdb3d)))
(br 97
(k 9 15 0x4dc3fb8e36e70979f8d346d1f0719620e92cfd6e1c6b73fbdc242d3838e99387f10aa78dbfc23ca78f91f5b9273de0e4f5d24dd1b20e29e3647d6ee312746dd2ff4688bb8c23dce39caf23dc71b1174792745c45cef375788f08f8ccddfee912e4b51f07b1a443a5f63d45bb8cfb1a6e98f829d0af532c14ccb26e7d99e4e4f447e821745923e699aa3636e97f8a113738e7a8314e4f537465c68d28c46e323c64a8f88dc651f495c6b77b8f708b4192716ef74b9f44b952938f938ec72d0e3968ff9388cba63647c850e642b8dee8d83a7c2dd1a1fea74188f7390739c8d92783a7c39e36b7398e92dc4687a9d3171d2ff4192114e47d35cf1b3f89f2dd460f13a4fe47c5c39b9c96a7f0713f425d2ff4b91708f74adc53896bd51f070454fee9788419fca78d91b47b9da649d3734c4dd1ee70f19393d73c947a9c638dceb712ecb1271ce32e4e673e8d32841ae4e339f46da68a111e3ea5cd39eba55f2b19611f0723ee7518ff039c7d6ee7998e71cf4d23e7fb2c78c955e246f122e91b8c90a468fc1c45d5e8f9c67fb2c399460da9771834cb46d1fde3257b83f9c659bdcff0b73f85b9cca98393d7f8b72a47f7ba0c3de7a23f2d20ee33c6c227ca70f74f8e33fa3eb711f3fcfe8fa6a3637010e32cd5e0f771a7d0a44d372cd6e4dcf139ce3478e71ce3c4e35792e991ce78adc25ab373a3e4a216af08541adc206b79ba5c8d95e4952ef715e2352ee36588da4e94adcd34b434c8d47b9c9d88d4f92ef712d46b8e0f0f)
(br 91
(br 70
(k 9 16 0xce890be35a043ba4450853cb52265116518a39389128dbe23d2e590f7226f138e8244d1b9a84adcf3738cf1ae88fb9d3738c9b9be1b5eb1b9e840e6e8d9ee5454946495d05c67891f0e7374b51979cec6fa6e1fdc678c4c9086152c55b7c89a3ef196bd6ea2ac8f236e30ab23de671d74718f37a88f9fe774b0e34dd3e47922509cc46dc68f91f7a92d89bc4518a314e419fe363cd564b5e327b09743dcf31841e71f399368a39c909278cbce6e424f771881184718f343d026b2321ee578d9647a9e6789c63c4e39f8e37b84dd131ef2b2fddc3d87f41cfe36a11ee4de3646dea8fb686fa3e7322e3ccd38fa3c6f87323de73711e6594e418a12048f798a74dd1373883102a71a641a3c4fb2deb1b21223e9f96c8fa7f378d88fa365f58deee39ea1446dce7b8e78f891bdc41c5d1f7191b11780bc491a0e8f8e3958731fcf12b63fb8c8da2e8fd1602f725640e3220c8f27ce341e364cca334ce3202738fb9c48c71c6e02959be838a2bdc53c6cd38fbce764648f9cc5392b41c6c8f834cbe8395b9c47c8fc666e47d0928a9b947194091947d56f33c64e0f39392729f2d4ae2e52cdf49d038faac1e7519394181cdc4b6464062ef10df0b230a3d1f1fd0a29ccb14e659066d1066594e3cd0334d1e859e8a723c3dd274fa3e6fdc4479be17e3eab29e3cd4e186027f96c6deb4d2668483395139cde4e4ac4de270f10f27de327a091340c71c2419ebb278c88ba3e32e1eab23e1170f9d8a310620ec67393cdc8191f84b8e7ae9)
(br 62
(k 8 14 0x9bc3c9f9a693a2681bd494901a2a36f738c24f1340dea0af9bc3dd2404428852fa0dee5704652b41c25ee47d2908f37d071b7a88315f2b43dd27b0ea46da64652b21293ba4948cf1fe5af5146e341c2c4de4e838d38d87325c47b4c46d27a1a0e1ac5d0b22e9cc5351b4291b2497e56837b893a0c39a5c41b4de610948d2e48d2b41bddc626f0f1e669883948839bc9dd29f041ca6ba9e826f4591a524a43ce274593d7487a3e25c8393cf6c218491a068990f37cf7418593991f479c73d4290f4044b9a6f30fe834cbe41a71f9d9272432b41c4ee922fa031f0df39c4e8a28c41a266720689a2c89abe6e2564ee3f4912b399473725683a6e831bf138d91b23e8d91b8ca033b4243f87557c4dc6e7)
(br 150
(k 8 16 0x23ca76992e351e68094142c9f7ad349d9364f88f5789b518a1a0c79a3d2f250fe398f639cee29c770e63d9669a910634088329cca991e627c8313ef321e8092b1670f738f514630a4ef739d3e34c9779d844ad06809e61ee79c9d3f4d21e1cf3b8089728d0624f59798530835192f5b1fd3f25408719eca70e6b31dc538ef4d4888fbc4f70df7a8971e67f2be4ef9043cdf41c9cca405e30b0773288b0d6f740b9d324d11f156329133d8d32aca09f2653facc398fe699561fcca8f22638d1f41d1349ce6a10f11cdea89a7628473a9ab393a0d22226f11018fbd4939011fdeb0b07f20e4ef90fe3b91349d06e74c97471a2633e0e26e5391b59bd47ac1cad95669c7c7a8f5a69412ac1bf1b3c5427f92a0e8e42c20e3671bdc9288393be493b9e563e489a4ae78789911facc95e66d)
(k 9 14 0x46ce33c448de24d52b8dbd420e4e1073b8087bc9e57411c64dcf1939370d320e8e80c6c9bbc5eb0b11b3c64e3d52724e7b9eb1b106e324e9bbc4a23dcf523678c9e829f0b1c6e8646d3310b2571a3e41c579164194341d1f3f892a3c8339d1c47def011ef2b9d8b34ac95a0e4ee7026ee9a3b9e3242c9bb9e4220e33be42269120dd30b9491f23e9584b87cec47d224cc74cdd1f8790f95c4c948e72be6e42cf93dec24dc8374c9e8251c185ef2b1e30f13719d4379be47b9a634e563a61e4dd070b0611dd2720e8e958f187b9e4a1ee7aa4438def2b1ee719ea7b1274aca0a454269895bd49bc9d070b13f23747929374948ca3e9120e8da0c7bcae762cc914ac95a6e8393b9e9a6d081879037a9c615c53d071b38dee25680d1420e36f53a47bb8cf6102e923e1d30f12e69c9d02f323e10325948b329c2fa0e36f709720deee34f8d321eab0f3938ab8fa1e811c643c47cc6f323f4340a6447cfe4b857a0461ae9092ac9433a8625cd3409093dc6fa1e8334ce671a15f212b558418e72b8da2447e6e1dca722695a0e364048da7dc6851062871f0419ce6f1b4fa0246e1e817390f38c4195647e06f50e623da64a49da9f1b38d06f71ee163819ef2910b1b7a9c67b26e7a88f106737984ad071b1ea9da3dee3ddc69f081a14489cd423dd0f22727418730e6839b909479c6f921e8192b5055621f1f44c3fcae3643d0122693a0d322128f28641883b1a1e958df89c6c46cadbdd031fe7689b8d0ae72e84dec70f10695a2e81bd425cd31fe568788dc9d06f712b20dee1ef291071b7a9ec8791f6f9033dc679285924e6b21e6f8fea123d1f7987f24ef737c1fcdf55c7e86f924e37e3646e562271b87b9cdb3d))))
(br 89
(br 150
(k 7 12 0x93c1c31bcc23e0ed31be20d098584fa04910f332a1c2aa0e4e4d8e727da6a312246c2064aa337ccb9392532e163d52569abc23c3ecf18b9ee73abcf61b50e03d7ba3ce713224a9336b7d060b74d20279a64479be833eaa47a9ee45d0f212f7928834954647c4fa034b83884a4f2543c8fa269dc0424e83349029f6f92729c93bdc29edf3dde237d577720e7b9ec2e82ec9e4af91e24945d93a7de67f)
(k 9 14 0xa0a32f721e49dee29c8f69c1c4652b73a0e15f3707f83ca64e24f4119f2987ba4106f739e8e8789b22641aa47b9491313f3dd0727a0b7c87893ca5be49dee3dcf6f30f7418df5585792c773d87f43c49cfe2269399d52df2bcd3a98d311ef78588f38cd32bdcf2515e1fdbe41cdfa087f34d3e2a4d3738495eed32ac7b90b8bbc4859a61a6853fc6dea07f7b9e71b1ea9b87313e831067f9588913e8592bc41fdbe73aae4e3a4cb37c8ba0e6f91f45dea1fc2adbe911ee8393d046f9ee698548fe69c95ea7b08f1fdee0cb7ba0d9e34d5f0b1a6496122bce9106df93b9cdb4d1966f946698fe54a2a37c8d9beaf4c873b7c6712778c6cf734d0a0af93952f70fe49cce32c23d0a837b88f69c1c7393e226f139e1e1453fc9d06df24e2a494a4e7f878674dc1fccb276f9190cb277bbceba404f31be57a84e714637d5223678c9cfe831ea83b4e9a7d039a7e1e1e64fa15ee21ee91ee3e64ef33f893a1ee932d5e1cc398fa369fdbe0f393b3c7987f74c3c43d17848a91d245dea7f8d894a8a3f9cc2ba824fc6e4edf25611ea922e7f0df5494f3fc6dea32c39b7cf31416f8a31fd3f1b93bdd061fccf24e5486922e3ecf3939b4bb91b43e763ecf393974fedf558f9048abe2e073218fe9f87ba447bdda634c8f1ee69a1493a8c2bc9f9392787ba4514ab4187b9cd3654b7dcf3d))
(k 6 10 0x54d0b3e442c7b7b9f2558749eea94bcac42df20f6a942dd30f25a2a52e464a955c0471835b8d429f)))))
(br 122
(br 91
(br 120
(k 8 12 0x4dcbe3f031a66fa5f1322b0b09f9ef171de479671b80897cdc9b94e41a0317818ef12741a634708f9bce491a37010d3ad8819a68f9b9de4dcaaac7290fe77cc5066d85d3420e9a90a720478fe833bcdb4d858838993522ea6a16028d12326cb31de34d1e55494ce4a123ed359a44176529f19ea18cf9b851d35de8385885a3e4bcdf1a71fa08df26c69c7e53398991342c2395f1f12f8d91b85d34778694e4998fcd6032d)
(k 9 13 0x4252d2125353996b3c9388b81a7f3713996842c067a32cef9a9090be77c044054f2f26303a6c6c838f38b881a0c81cf48190919703a69f48b8f30ef91bdc41c9e0e4e6272d949031274f4cf36a0c15e4237e064f54d8a9f41f48f15e0e33e272d9ba5c10653c2503091898f781cf65240c4f922a710aa6bbe3620e89a5c20c7389b7c6f89125e7f03083819223e447c0ce71b21618c7389abe6e44c85cdc89a171b085ce50641d3939bdc92839c2e6e18c4f9cdde89abc8384be732989a5c41cca4f895c25077987d2523e6366d4186512ef320e267f96a848a9132031528e80c0e8228457c8c22e0691d348986725e8b47e07412e88dc4c6f89b8f94247c0c849397c88fc0c81be67a2a697c269b230b195f278982199e591231f81d04da44c3ce628989cd0642535758fc0c9a9f223d1f4069a406471b29b09468b320c22ca341bbc47dbe1472f0599cbe637010df286959fe4e47d2b77c24a6a5f17048abc47d5f411e69cca64e4a42bc8b1fe732f8dc4e5aab04fa9c4784fa56a794bde121257ba6e8f29c928be244f353c7e064a44bd1e25f4d8d92f4b652b312d9492929a96a3e4b1f29a3aa065349f41cde164a48dcfc3e8d6af07f8d86b25a7f5589ccb6532f14e1224c95694cb6731f89890cdc7d2352d26e2351f412629ca4a4951b96be42165f4be6e1d48ac2d1e12d3fc2e374d14229ca1489274184ad634e52742a84ba0fe5f2cca723caa91e3fa0e5b2925a10247a369a4952d7c8f994bce0ed3))
(k 9 16 0x44c8ba46ef12d9c91342d1754bec3ba4e225523e44552d46e470177aac6f8339369d679032343cd064da746f9e72d4b885107458f742cdc6f87f25de72d5088aba426e564fb7c4bbcc3dccf419e64fb2df6b11be7ba3657879889bcc836f9fe5a1ef0b10b6591741a3c49dbe20e7f7b8ca3dcaf0b69b4fedf5089cc2c9b20e7984193f274d5be7f15e478f33f8df41aa65b2919e0eb3925ea95790924f136f8f31bf491396fc4cfe1273fc1ccf196127949fe0ef712784a26df41a75f61e64562e939fc93b3c8491726d3a45d524550946c0ce96a9b2784bed173fb7d5637c48def0104cc9d5e2a441ca5bf131251ee7fa094d488f70fecf37d060fe0f73fd053b252825489d9ab7e0317083938837b853d06f78d893906cf74c2de209944ca3c94ce53897c4d0b28c8988121e16e993abc9287f17d2f12f47c9616f71293f8851fc978fe9d5392d49448a9c96a167ca0d1f0769acc4e851bdc7b94d8dc1d3e1ee3de0ea90f72760e8ba34152cb8b87d11e8d83cb52e27c4fbdc41d3e8b13697099036a5b2f9ba3e16af5082728d51c1c9f01072d94aa60e3a507455fe9711785952af09f5182151a54a7e0e2bd96f77d88d12546e027f14d4b65649602af113579354b90b33a022028f14d46a9c29c479fe9a9aa0e3646c9ac84a6ca5d2ff22e85a0227c9b518a72ce36f778847cdca712e33833a3e36ff21627d46f70be4a4ff4188510a835396d10a10a8d9c99c455294969a4e9d4428857d91a8347c1da6c3))
(br 150
(k 9 14 0x10f0144fb4d264ab5b83eadc59c3c16ea371c1e760fec12f243e3e598fab737e26e7073a1e8f12e4f94d4a50b146d347c1d861cea337c73c04518fe73851a3da70759bac10e55b9c54c43a8ccf41c2d2721f131c6558fa34c83408959aa5309608e71cf0b09783c4c0e328d35ce252831ac8f1f52e55c256eef0af61820ddf3144d6e39cdf30c4da3625e8f9be5d89ade02f113b73884a76939a6b311ec38389714d2664e20caf1fe6ab36f884a768f0589f5bf290ee419beab6586fc2d171dee71c7271a68ccec9d90b43c7d4ed1e1bf2712287bbd5649dc74115e8784fa872744dde3bc89a6d276fca582fb0fb47d0e39dc6949253055623d0f47c2bd325189b1567f6facdd6264a33041fe360ff3550df6df0df958cb37df626cd313669b066f0f9d86facc46cfa8fadc4f82ad676995c948f9f6698fb38d2e1fd361437d9c6972acee1c6ef37c46dde6b1df431befb4189b9c68dcad0f3eb064ef9)
(br 62
(k 9 16 0x77b4c3a4c18cb9cf11d2819fe304c32dc61bad03216ef3fd0630c77adcc11863bd6e3bd8297878a337c8b1beb31d2c31be74abc6f9de26cef4b8cf37c4da2693bbd06c17d874b0de3291e230c699e2af226739a6b74c8d31ce7d9a66560be437cc17d9ce698cb2dc44df2c14b8fb10712edf7d8df78ca6561075ba5c5b9d2d34f821c8f5496e5b1665b9fc8399623d6e9716e2ccb7328cb2dd2e671863bce75ba2c3c532659d2af20e74b4e1e10f77b2c6588b34e0ec31be39e0eb3044d1719949ce1170b2530977889cdd277cadc8c9ce23ce737c85b3df61078c9f729778e737c93bbdf2c141d7446dce16e9716ee7808e332df61cf1b32dfe2dc5b982971965b8779bf2349d82831de7f8598f65ed37ccf4186e91274fbae0e41c93b04b7779fe28cb330c679276fb05f640d013bc26d270ff28a82ef60986fb0672160e41ce33bd6e202ef60c652e42cef2cc80adc6093b1df095bd547f8ef3ee4e2dd3e30c9dade03411d283a36598ef047a7f3b41c0d015b983191de40480bbd5e2bc41a027f26d8642507107031034790971c056e517390712730e0ee920eeb3ecef1f683982ff69883404df101579ce7fb0de34d)
(k 9 16 0x4c5551ff193c410633becf134dd23c4fb495073a58634c34e0eeb20e6fbec6fbc56643c83b4c84bbc87bc56f291962dc50d6e8392be459a0e6f8f13bd6e2acfb6595516639d6f071de7fb2cdf418b31e277adc59c1c5b8f159b7cb78ab33952cb87d04748b72bd27778c32cdd630cc17f88f38c38cfe8ccec304b32be5271c9cff7d8b32dc7796e831062de034114e5991e28c80b0d2a2ccb724e3be3628dc6c111e8dac50719027ddf1b38d060fb47dfe405c67f2a58646ce310184a3d6e5173903404304eeff3ec2de0633d277d9d6405de7f875c04ff97c647d9fe80d048c9de3bd065991f40d095bb9d5613761a3c53a0ee90b383bacef1de47bec839f660bfda650ce93ec7fa3c1ac8da3e02b712b938af37df646ceb80acde21d6b31deb7206809de1deb78ca5c4b95e5987fa5caf61bec6f8fb282ef6596eab1d6578fb103479fe9b20283aa58611f032ab095bb9c7d9664d8fb47893c1cfb958839fec31ceb741b4c679be3fd861559ba32835bbc4db4d04fbbda6738779d6971d6ab0b79d9d6e78084bd6ee33ac4ee6e2ddc6e781839dc72719e305ce6fcedf61cec37f873bfc37e1257bec779ce809fe32df65111b778ef1de87b8c5b982e7808ab38ccb7d89f156cb7fc666a21f3b44ceb15623c57acc22cbab773a2639c73acdd7010e746d862ad96ff10f8b9ce10f57aac2bd57273fd960ce55accaf156c16fbee82132b3304619fcb71be2dcc1738c120247ade1e83071c9d433bd825b8cb11eb736a5c4dc8f3fe821833b1f647966991eb4c2871321f275b88360893a26b736aadf33d)))))))
(br 118
(br 78
(br 97
(k 9 13 0x103206d32263f5f608750c2c1d61686bed9612765c2cd3222fb8fabc26f398591d818fb0d39bc2d030fb958fb4fa16222bf2742c93a22fb09a9d52b93c4dfa12f2b12f1d09cc364efb1370591d50f2757c2c3a892c9e3b0365afc2ccea44506222a72cd3e1970b7aa3e15ecb304122a75187f0eaaf65bc428d4ed386832cc198a430b059a5e7f2bd970d06f1fd0621d3f117dbdc0a78ec96060eb16257be51f1b24a0e29153a8e1a3ecb6a8b371f32b1ee830ca43481c950f1d88b9c5389b8a9919062451d37a9c9ba3d421523ddfa23aa793c8c5488327d1d7e86f2c64f2d4b8831963d4e29f8de972068f054ca4757b8a993a7df611b9ca228ea343a8e220d0a20e221d63aa973889a3afd152475fa8b24a0e32554892aa68a96bac7e89299d521c4a93f63b032a629e8a21c9710ea72c59622294d549bc94e224b2b28a92ce50b275fc1c5991f1e246cdd1e2145563e5b5f6958889712e59bec7887521d7e4d49ac752f137e8f739c9a8fd3aa5d822c44fc9c49c974a8758e89d9234eeaab39cbf49684a9ec12f29474ea71aaaa60e3045fbac17f075482a6835f15329599544798217ea98388f3042fd53072522a4713aaccab5911e83a7241eb2438b33050794c764b0f)
(br 87
(k 8 13 0x23a1fb1d8b8fd3a61e15269a169922e87bf43ee8ae99b848c34f553887bf433deae912287a662639c39e2e39e1739089699e29f1426990b7388f3f5e31d15275899ac8e91e27b23e3b0f92acc4a9170759cc2c58c3e4a434329eb0b2160fe3c4ef13979173bc59c2e727510d26b139790b34e4b0f4c8fb42c77a2e859254d6267522e8988777c7423a67778972465991f1d92887266270f7e87ac2c8b8892ce171d1de1124b9671d92c3dd2bf0f749e1a44dfa859271fb1342de2157170815fc2c42d0e3d8f540bec45d0b5f92f24f0d45d0b7d9e2759c90d3f4ab29642e4e45e72fb21689bc52228a86bed0b4f89743426f1712377c9d5645d7e45c67c4d2e78bf49b92393891c9d7e21c7578c2e3acb)
(br 95
(k 9 16 0x1fa9510a4cd9449cd34c9fa41cfd95858bf63b450c13f5a641cfd42cf93a892b049abf507878fd26a3f4c13a6aa55086a0f3920e4350781c4596164a123c677e9d26521a329077488f698fd9a8fd20ec121e42d0793ba6aa7503599ccb23ca223de2073938a120e06cb1d23599c8a2a43f8e60e63fb2c8f8192e23da6a13a893a06ab19e4b90f40d2734c96a132c963a8721611a2c64a4a8eb398187cbbd0d21a92885255251d673030871d4fe2c4cf0b93834ceafd00eb3133bf4c11561d66267b2e4e214c169cae2612593bbc19c789d4d37ec4c9ba4f0b1f22464bb2cea19660c7ce71961574160c9e4b038e848d0e851666726a92b042145890e5599dfa748870ceab60c9c608fd3a4ea11e87182304ceab0eacf92c761e9b13e42c8ec0e4a16693c2c4bc0dd249d1744d0b27248ccf8ec0d96296970878e84fa3a874b8918748e293a9c749f39c9c9c8cb1c63b0383bd48592b8991387881a1687a1c9f21a8188327e162165587a664a24e49e075523f1d4ac9588f42e4b0f888899cc44c8323b35868b4c364b2724e4352542c2c92843e4e19d372555c0d822648ea1ab127c92a6243440eab11af8a72343f916b19d842d2fa8c9481cc5114c954476265048d476062a5068725aa0a564753146911475255488d2c49f939ce0eeb)
(k 9 14 0x1ee7789f83bd448dde9b10d4d486d54aa39c7cbbccf32867a84d323e83b9e3a3ecd324e85bbccf4d8a11eed310b8f92947485c960ee7758cb0f393a06234ee65c7c43dcf131e6ef09ac4c49dfa81b2d9e20cfb26b137387dc5c1fe6b0f0e69385721ce712d3fc9e6b1377a446789ab3ce78f881b3d06eb1258e892c9c929a71324e4ba4b0f7788ea5c49627273ad0f67a6d56c121e222d343dce1fb0f6790720ecf39c42dced3069cdd3e41d9f0f11b0f33f66b0f67c4d221a6e70aa928eaf721a25cea15679a5ccf9281d5fa4764a4d52579a5e270f4d90d45c42c4fc351169bdc29d430722624af78884791d8f93f258688ec444791d1553f258584965b0b23aa983b9c41d0d4748fa57113a90d428854bd1b3ce6a25c42d1e23dce52cf14f9543b9e24792e25d3f1d92c3dd6107519eecf0a983a5c8baac42e0e67842d070732deefb22624b0b7bb4deab3))))
(br 74
(br 97
(k 8 13 0x2bc971bcbb15e751ce1a71540e3e3f519838e715e9716307878e717e7390369c7c2ecb145c1c43a568f8fd83c3ec28f04bc3cf7419764f89f50c4f9f4fb13ea18a97d8939532546542858389f152e720ea7226859f6af7484ba9c4bafc7b89f1ce16af6590740d0f13b87ac469a9c82882a32852c60ebb0912ee1687abd1f371d64160669865c4c4fa7232c4b93ee993bed5e444579f681b2d7e444e928dce27ccb445ee564eb0f712e7391f3edee7b54c461e21e9389f23d76a112ea3075b9ca125d2228576a721e3790f4b93943c835f850a9c9fa1ee721e37a5c41afcaea983ca4464fd2354222cbb589ee23c47a0c839063faa5ce20a2154246c1d3e1054fa8c5dc4c69a1e73a3c3e542cb57869a3c839f23e5a63f5424ae0a6f1a682a7c23d2383aed4f1b)
(br 93
(k 9 13 0x1d2a721c20d46cf079c3dde0f321543291431b83a7c0cf3e65a27e36fd77aac2c5291427725dde1e2fd0b1398a194c1d7e20e79a36a167897156a707b5084bba556cf488789073c686bf04ccc57ea71e6ab43c4c26287898cde16bf4c84bc5d0f479d22fc262d38dbe44566e55a1e8b8f9262ab13798b4e36fd778789a4814d4b11f23c61626efd50d2f1f31b9a93758a64264872ae621624090ed32ae2a4b843cd455bf59ee989abc2fe2646546226f921e6788723d7f0302666e8f5fc2e4a464ab43c9495640d1ebf8891143c8799f13798a1a172d162538a14c57e1622c48d79c651f3723225cbf978bf232a14fca60eeb11374881a17370eb85a3d7e40c558ab749e7136794125b2b1e71326f0b7785f99f372ac8290b96a3c77bce2e44c57c5c988f9968f955850e2af969bbe3641450e164ee2f2d286989d2133310e7250ba4ccb5421e72d1e658a729fa07254551f3712e27d7e49c4fcb54329131247250997793e2c51f2d5088f1513c91a9f82c6e0ef5)
(k 8 13 0x2ac7aa0439a4e1cd42559171fb134b91342de23c489a5cab8a8ab115989eafb3c672751414a50b23d0e226974087ebed0b10e7ec4de23ec89913a0bf489be556910fd559377da167a81ad56fd0ab3c62afb42e4e9f0fb2adea1569f57ac410f92bc53219cab1f685bc5fa40d96196733c4ab9887e9f44b8f154956752227e87f25cd33ecac10ef12c43c4faa12adfa2c43ea860f0f898fb42c7d8b10d378a661731085bc5154c8f942d964551742c55c4dfa25efb3e423cf198c2e727515607f26e5e811f2ab12f89bc53247c3d5e15f1540c9b9e30b43c3c6268790f81850cde1643c43d53031ce9bc2d1f2515643e061ce8f85c441f4a19b8a921e41ac49f4783d8eaa12a49f94c1dd624a65ccd270cb578ab3cc54658a983a0c1e62a85839c9ceb83a7c8f9f60cf1f81834e3f3713757a3e1611aa983ce5eabf)))
(br 70
(br 122
(k 8 17 0x8509727e0ea92462848f798f3678f326234df31b778a113e50cdc4c5de4153f1b13e67c3496a3e0ebb0eb40c93aee1a4789cc0cbb5584590a08f96a4e429cd770708b8e8d34fba54211e55ba49c91d47c1d52bf23622c4fe430522620d318db4c4b91341d768dcb4ca44c32d2e83c148fb4ce62ec9711f81a16d347896a37172364852d93c4c8b99e1a7318fc0d560ab4dea3030e71b3dc2fb4c39cb4819a6e906d4c90334dd27f14e1cdde2366141a8c67a7e699130e7079686d4c4f91133be5a9bc1e36bb26e7b90d699073e63685508ab2269720a40c8dc151f3f20a0993a4fa730e62ede68f96c1d52b724e8b90345d9617f27748b73dcef8d93111e459465488f2fce72d8389889796c1c28c9796ade5617e2a2a0cee0e8b957750bf25e2e46e0ee98e847a464750d5f8bf22e4ca3e5b075d8b71459888f96c1de6b1)
(br 97
(k 8 15 0x2ed5f10774ac4c12228ca1a8508520eb720e8f4185b94e47c1d7621a83ce42de1ac1123838b789bf6bf45025ca2a15628f83883a5dee41c2274523d2e758a325e0eb12a5ce28a8ea5ca12a57e1ef5b0fd32cc42ec9132c1d4e6326e3061a788f11ee87c348390d60d14aa122a123cf1107489830d4290d122a132a1c43d1e41c8516e27c8f83aec9088f8eb054246c7dba45f9f6fd0fd3a63b071faf1549d446c5bbc48f9f848a9c39afe4643c912ec87a36939fa17737969223f4852ee8a7323e0e46c20c81afdd337106236e92166e46d1fa2c1c738b721efd89bc5521ee87a7c488f7a2adc5b946650cb518a0883a2c1d3e7320e87a3d8305)
(br 117
(k 7 10 0x799113cc8f8792f3cd9e29d4521f0d11d87a328f83aec43d0b47886d5486a1545888a126e869d48511d20d1e4289bc35334583afc0ea5dcdd0d5f90719f0d4f826d357b99f0d11f1f14573c1d4640c8e9e63ce6b1305f26c55678a299449d068994355e6e555fc3556c1)
(br 137
(k 9 14 0x9721e79a1c4ba4421c9779d15de4743e66a91739051973526d9ec11421829b4087ed148383a9f5faa910e9ba0e6587560a84e624e81b2cc18681d6664164e87a0641495d150343d36c155afc29d164b9312a4a115247543453990f8690f34c851e687a643cc839faa5e20d344aa479a1e8690d8291d3ce8ac15584352e50839c6d53051821fd3233d524b860a847eaa495a64f339d14fa26e55a1a78a5c20c7523e67bcce72723b0319e558a1788853a49ab061b0f4d8f146d0d21b6521e9392e43ce61d250bf556142fd156f98d91b1832743e1b35055b0415662997c83a8c13e4caa106539cc5fa1f2993061b4519e8f8679ce6e13f4b5d28fb044d90639b3d5622c83982831ec41d42738d8a125de221ec186c1522b70bf559522dcf341d4e33c98a1ab71dc429823b853037cfe0a83182775b91b0d6328eec167a848d96e798f945c7cbbdfa247450ff0583a9d2212d34d6e1ecb78885f99e7b1a6b77e8bf33d8233cbf4cd148399e41c79b3cb7508bf4cc14fabb)
(k 9 15 0xfd1fa51adc23e0e19f1f21eef41d6e0e99bbf41ee8b070ef3a5faab23d7ea9107a289f28d1e28e1a21f0d21e79a071f55b046790d4c497538cf0779b8e29f1058da1aa783843e5a33e36fd28b0720e7e9e71d7787b25cf911f87b3c55142751fa4fcd3749947c93f0ab9ba625f3e4cf41903287051fa0ca9986cc486be4146f382a06cf53855cc49733d964148d9949b88ccde0a4168a734360f275b81c50d4fc1c50bbc1058f9ccee20aa141adc0cb074168a0cb3bdfb4523f35416363ec8332e1aa31de6588bd153543467c1506ab07741ccb4f88332d4620ccb55c758291156508a147d452ac4b63ef10e63e4cfa8873be4cf7bc351d11f81a6a25c8b2ab031e2f73acc56e4c43cd03a29556224eef3dc7bc340aa8eaae1e2fc69bdc2ac3e1b3526ea289ba1eb786a1447cfba288fade6e28b1f55887d5d4321e27e872128b1186c15829b)))))
(br 66
(br 122
(k 8 13 0x9fa3642c9f7bc14d320a69aec3988fc547ca5f1342cca10739a7e0ab7032ce4ce2dc5bc3506435762430d103054fafc6187bb0c8fa1689a2ab7698bb0e61451f695f9073dc83aec27e0e46deec314e35966479290f64fc6c8f4184fa3f1b69adc23ce941d7641d3ebf82aa4939de3dcf31ee9f7d93f3ad27073939d69f12342dd211f2521b2783aed7eb1011b4fca553071074fbdd8614f1b34c27cd386a4a4a5258384fc1636f75984dccd273ad3f34c49e1683a7d7e129828f39bc9c82a6f030c327e7e13f518388320e56545535357c9ce6f1b12b3a929505222cd3e21a47d0d1b41d06f723e13e95c961646c81a4f298991b49c7bcae1ad35b91719f03039a7e0e27d9f2712e20eb73be533f17e2fcc6779e48390777a2c2dc9f939ded3029e5f7cb4d375b827e6f512472916e3f91e4dd234fc960e77c6d76a1)
(br 97
(k 9 15 0x4794f20e1b0f10720e86bdc4790d3188f2053643499a3d6e4348123cff0f4bacc1e61e43cf77d847adda643cf720ebb087a3737869458f8b3338839ee83a18b323eb2b782a7c465258397e14e9f7b92723c48bdc59b9c4392e47c3c87afcc620645afd0f3dd3610e4fa9c25d473a892c2d3e87afda64641d5a646e0e5c55924eacc1459a0f297ba7c8ca264791b3dc8f4193e20f29464a2ab32517e1ce367bc34eb4709bc2d07609074b94628e3642da72b26e81886a532f8992746d1908c9de361de4f3783aec6092f26f1b598598ec95a3222a0d13489053e51f252788838dc4d070f7978831379aa7ab38dc3447a0f25ac91b27b0d4a4fb0f5ba849191f8192320d1f7b8e713e832fc7ba860e1668fadc445f6e71f62ce6ef71423ad0343dce1eea121e835b9050bea120d3f071f68193787893a7c4e5d687a2e0ebf3980be9f3e9ce13e5f50c1c2856eb30a14160e43c284e65dc1d6e13f077b90773a0c20dce6987b2067e9ee6f5088f9432b27e0aa78d91308b27f277eafc8da06e71f6f71662fc8b7e83e942832ce370f78aa46988f738975f873a3c47a1a979588990d93a367db9c45a4e465d62dc50a9c31a3e37071079b8a18d8b71bc7f86bdd0609290d3ea0d6ea11064790d23eb29787869a6e1428323e1eb713743d42143374352e43ca6a771947c1d76b1)
(br 117
(k 8 14 0x3e5e28b85893e4b9431983846d429f25e1e2330710f83932672164660f3f7389f25c26e7d5892f192229288f2c632e721a5164a1f443a4632a17b87c92585b9c4a5254c91e46d3f0f10f94a328688587787a664a47d2588bdda6b32321e61e10785a327950aec859e221687a1c8188785a8416655878a98189cc353785a664a42c73c34b111ea98888a8b3929454e61a5529aa290b49e2a42d278689f8cac48ca84514aa2327345aa60ebf17e13224af74fb4c86a6e83afc495a624b0b4fb9d661fc9b42c3f93644da72909bc2eb240c1cd3e43c2edb2517e67929252d34fc3542c1)
(k 9 17 0x1a658cd378aa43aa1e4f8733c90d69a8447dce4de0a43e1a21f0d47de20e6791e24ae1af750adc1cd3e11f8297e7317e27e0a40e1f0d5bb0412e27d43071a623294a7d42ef037c6d424150d69a9d76142fd45429e370520b0708dc1d43190a326dce415194a5425147ccf515789a71f20a508f139c839f2a11f217d32838d87cbc51920f057b841c3c41a530560837a1e8329da70d5ba442dcbf2cc42cfd4957ed350841c41eb27550afc4a43ad6542b70495a63ad65421ec3e4e7268653599d32b387878adc0d29787acde64dd45434216bf34d6653a645faa57621ab70733c51b7e88a9e2bf28ae769849d1b739a6833cc94a1b0f20a69aed6e9919e4b8fe6997e34c3d3cc435a6835b84b8fe9910d609a6b75da845d8995f850c6c509cd6ea91ce1ce69a64a15b91524c509267322b0d5fac4fa09978aa434cea3f61ea10a10f15fa661e39d0f69acc0f30f20687b9ce622b0f78903078cbeb30f1e542b721e09740c3d6640cbf10d93c1410cab8f65786c3d6ec14d850869a054ebb1fa0f17ea64818793f46cd353846505409e2d318283c3dce2859eb31066992e4d43d907054a5424d541464508d343d672932859a0c8f966e7166d31823f5a62ce36a13994127e69d1434e3e508d32370f59cf5e246c8dc14132f98db9cf112f50b4c7c9824c9064d92f46d670f86add2313))))
(br 62
(br 88
(k 8 13 0x7d9ce24f3b3cd271117e4355e9909b3a4fd3991e1e69b265a620e9f738bb0833cd27111e628e0ee915e5b91369a64cb450bf20ce651832e6ebf1ce5fcac32cfe830e941d7ebb498af0fd206cb5f90f5b9cc6588343d6f0d4d8226bf5d8bb579940fed314989c3d6e2ed5e734c857c9ceb0739a73149c8fa0eeb39a653e26f0f08b5fa1e28dcec313b87abc878117374ee924b52b4dd3b41c1d7e44495a1e4fc1dceeb47c545791315f375b9de083a3d06f72bc9f7d90349c3890b49dd31d11675a7c8691e42c968931ce4f0774aed7ef5)
(br 84
(k 8 14 0x73c14f722c95a2677a5c25d6625c9f5f8e72fc971054b52e7161c1c839de33cf759bcc167052e8f74191620f0522681bd477a0a7abdc7abcd2eb726e2648b899de1ea53e26b727d062847391357b0c778fe1bcd33bcb3489161ed06b70ef509a641a7caf1b18620f274f96e4c89f265ea30c9f252b71069b8b7949d6321d27ed1425a7b839e630cbf748755bbd54241c20ee74cacc1ee2620ef54fafc2f9074195e2ccbf47c94c1c83cddea1bce71074123ea08b373ca443d064bcdc1bc45a086f47cf673d1626b71ce3ddf65f8e9122b78f8bf27c978384f97ee9166b79b84b9d506c3829cc4c9450efa0c748cbae2a828d30b74b90b6990b41d7f2d17e45d1f4dd6e0738593f2d83c15ea8f089d1489c553244c3dd32b330e36798b312ec333c7d88b9ec9989abc61a3214193c55f628296c14439331589afdfaf1)
(br 80
(k 9 13 0x17e5d90f57a6408793c1c939df0f94a1ac11072f91d9b9962bc5d96f1d77bf46996625d6e12eb77e8b710d5bb052207b265a62fdfa5bc4c5b9fa89c1c2dc7b7ebbd77451295b9962372943485a1aaf4c89388fade0611f1dadcef87ca58242c57c6c5bc643be3632de29bc75fa17e3ed5efd077b4d76e917e34d7624f0d46cfd57a6441cf77e83f6268e9fd7e24f0d1378ebf55ecb1214760640d1b1ccf78384b95ee73a61a46d1d7eadc1764bc1d1394a422ec94a3a612b857a26fb3f43e4e730e523f5271ce9bade3b0739b068a7509f5d8749fa915b8970fd3aafc398fe4badc264fd5f87f3cc7b679074fca08f6cf5baee26226b732cfd13744d6e9116e49d969f17e2de6e3a4fd19eb789aed5e13ecb15e5dba421e972ecaf9b883ba6523de1a28c91176838dadc788b341c89abc41ade36fd61c1420e830974cc4d6623a4f9df0710b8e93ee95f867ba4f313727e1644cff0710b4c9e60ba4a5332d1324fc6e0eef5d90720e8195f2911f69c3439886a53077b893c35a68da0c3992d40cfe4b52e5d896aed5e49d1f69c4c25cbb2be5a7b88352cbb8dbbc8192e0be67a0c975d8bb0bb89a5da61370b3bc489771357cdd6ef5)
(k 9 15 0x4545f889adc5b9a64c51d7e9d445d078e85bc1d0f61820682fd2de27154bacc5f9ce25cea29223e831587898a1a43c7dd1652651f67504d96f133bd2e217133bdce1ec931d426cef94923a0a05f71548abc4a60e39e3688a1a10e79144810b71de81489968a1cf1d1de2bca2bbdf624efb41d1f24e98bbdce918aa8c699ce33cef514eb32839d23278a9073bc8384b97f07758ef12e5fc1dea9f5d8d33dc488e7398bf698216651fb053c4cebf5d8f925ed34bc4c2fd3639c4852d5dafcf11ce5fc561648511455a6eb0bf859a6f55981d4e620ccb32885c1e0a1ce734dc9c2fc7cb4c4192240ceae7a28970caa4c3c4bec28fa3639b4c20e3625cca26353525450eb4739b9c3997685cb62a4343f87f3986f4bb9e0b132265f825ce69f8288fc0c97c549bc2c2ec739bc4c89c6da6f55b88a8cabf22ad321689a1ae726e42ce78989765c143f62642d96f1216868e79390d4b87cbec1962677b9e2a82889a2a85b2de29123e26f0b39c970f14de3ed3599de3ec97216f165a7c4a47d8fd5997c858eb370e64ba4eefaa8bf4351f4dc3d9cf13828fb47c94bbc34e765564f3724e7d9297789f9bd24968fda4c4e2b0f069c2e6e5984be1b0f26f0b5f83da5ed312f5fc2c34cf6194f1979374be166f899153d54b77aed5e99))))
(br 84
(k 9 18 0x22a3da1d7e598972445092e5f9ed87073cc2fcb3618d34dd057a91625ca114282bd506142b348adc418d30899a65f48a8469a0a835b8a10e97389f2856e8361848adccf12249932af59c6c828e734ca2a6f055b9360a2c9e0a8c82c68d9ef5349e0ec320af5aa84663a7acddd2b7418fb4dc449ec40c93c1d86415eab7082d15864dd078e851415eae95f888b9d0f12f0746c759864463b370fd1eab74b9445b93625d23190b710f8396f371ce39cf74546e266191b7ac156627c515a620e9f8dba430cb38d889b9cfd17e8dc1e8a7b11346529489372367eacc8dc1e3a5351b29a83cddea4148f97f033f48dc1e8ab7509cc419de0cf1d23acf10f74b9d66087116678ebf44450e40deae95f9132bc8abd487a063f63221eb333d431d0ef2cd22e75baac6188fbac8ac4c75c94a28adbed192068ba272534a3afd5f8c324a0a187c9586bf24a4895f1f28a23a97928838ac4d6ef1)
(br 80
(br 87
(k 8 14 0x78977373bc42c4bc3d860eb9bc3d1742d77250b39ba267784366289cd4868bb89d149ba26f59789721a8592e788f942e4e42e1ebf21e43dde3bd139392f8ba16bb92a641868f28927a188f1768eace2e227452264de17311e245d0b47c757efd176217434d90f0e70b2169b9b90b43c85a1f4923a24ec31ce1687cdc828d385a1f258f8631ce9ba1e45dfa73778fd10543e4b59137858f18ec5c9990593976225e34389adc4161626f0543df643c43d7efd1669b91f0b9290516f290fd9a8fb3f68a6523a3f90eab20a7397e5d8e74de3a738991714b2ee4b0b0c70f1ce43e6a43e4b1377b04989454c68646eb250e4e4951349c92d64868939fabf89a2f45078a6ef78689b9ccf185839c2c93c4dfb31a390b43493a523f63286d0d17488939e30b22e93bf63acb)
(k 9 16 0x1e63ddfa43cd3749961ccf51ee7b32cfe3d47bb2d2eb310e758733acf621727658eb4c865c9d031d23da1cf50e741d32eb3c83c4f6879f83bd0f74a0e21e8ea26f17e9ec3f5868f1fa44d3626c98bf5864fe3acb4b90b43c8ec0c9923a40d8640deae928a618789ec9ba3e3afd69afca2a3a5658643d0b145929fb1d24e9f90717e36495ee5f90b40d1369bd4fe06194ab2749fb1d092c4eb29890f40cfd1e63a4948ca1b317ba6c44d0743d7e40c93a7f07107929faf7988bf1fb0f17f0341e3ac320a49e5286a6e41461cde7e253257b897c4da6f54b8464f19a8f59888f17d071ea7b1138da1e7bace525d0cf22683a1a9720e7393a1e4a60649c87c75190cb93a1e32e07299f95b21e4a6073728b1369ba48ea32989354762efd48adc1cf6d94a623cd0f9a8ab928f939e8a34c8f1a63faac999a647cbf8193741e4e738e85b9fa1ceab33df3132064b90f40d6e3bc89ade4f292067ecc4a290341eab1d4882461e83ca483c7483d144795620e9f20ebf39c95d609f7b9cc879fa9712244d074b889a5cca25d034793726e8189182c7d0739add86c110b748f3679de4fd1b34d6e49c0c33747c6e0e11e79a36ef1de27e4f071078d9a6b739847c94f30e647c1c43d073fa16c17588f2cc5b91f0713e3059e1dd6e3f43ce3ab721ed347cdc3059e21625e6e5f1a6609dd6f130b79a9077492960893aad377ebbd2226e8f0c14f937464fd47c1c26e8f20e1625e2623c9713747b061e1dc9727e87a0c87a6e8f83add86bb))
(k 9 17 0x1cf05474eb1ee8391d23b5987a0ac305ba4f0f3ecd30b7a288facc158675a7c1fa798e9d6ab089b9cbf3ec8f9f705859052fd0f10f4bc4cfb7e91f20b135b887a5c9f13e7977abc34eaa1f6879a68f3c89b9dc8f1373bc9e0a1d6d310743eaa41d0f262a290f9ac4cca43c9fa1f1382a5d6612eb320a3ba04779f63bd2e8f129879ce828fd24e77ca5397d9955e11e7926a8a9ce4d5f26511f3be1e47ccb8190f455f755059b9e270555a4427c89a3ee775840dce9b2064dd277c91f44d0d40dceeb5f8ef1d6bf0d32fdea2fdd69f5d855b3c43dfa69a5c69a6c5d92e69bd425e1e0cf0b13785a0ebb25d7e4349b42dce1ee732448b9117ba5da6eb598699dc34cee25d6713073cc4f2559051ee8591f4bcbf43e26f145a6c22d7e08f97c0c97c4c8ac2da61cd0b82bd56e32c55c4c1fb1742e7287a6a8abec42e2a2ccbf2f93151535898fb27293afd970d15611f0b5f87ba168f05f23e16b373a1f2509bafe162ad0f39cbf1665fbecbe3ed963ed0b1157da1e85a3c77778fb166e71662cce642cef3ec85c7d1ed31f273aac53550cb8687c9ceab1cd361dee73ed0f1ded3479e47e97e699354961e43c779fb557d87dbf47d9eaef11f45d663bb4cf63f489c3c44dfabf26aaabec272b37db4e5e3bdce4c408f2ceb3394c47a7ec944dd7e698b332df7350fb226d30f54c68e9bafed3150bf32e4e34cbf4dce7758e709198cb39bafe6355859942ce1a24f557da922cc2fe4f1f10b60becf59b84d90d5fc9c8593e5dbd64a54c93c2c93a7d961948ba8e7b1770b17e4d966e789c1442e3e7d8699dc8f26c85a3ebf9b90f1dca1a3c9b1270f74334e2e87afe4a25e859dc92a3e25f2587afc86a62bb898fb11fa3c4c456630b65bc55e99))))))))
(br 122
(br 78
(br 88
(k 9 14 0x1fa86bdc419861be7359c5c26d9f1323a4748d61c1c89a3a3dccf41825e26cf79883a3c74883cac93c754644dbe44de6cf9ba8406f51a6d9e5783a48ec1ce63cccb146fd24ee94db3d1a1fadf26c6f8fd419de3a4f34db3c3ddfa83b0d2f2301ce2edf5983a506599171377ea4f1d659cc44d1765abc3add22bc89c9d96475be9b67aac41ce937cfd22e93b2e6219ecb37e6a23c2069fb0e0e9737e520df67cdc7b8fd41d2e579be7595861a5cff0c38b8949fcc3838b31667f65bdc4b9073f5ee3f606cf418cb37ce924efd19649dfb0d19e3f5ee93c2c6f8a3939214b4df49ce7074f883a7c9709789b7c399136f838a6c9fc4d2ecf79bec858b33ae3649d0b12eb2a83231d60e67593ca60e41c12e0e970fa4b8fd3a52539c9c1cd660e68d4a60e1cdf31b10b74a0eeb20e44c65c36662272949448d970d9387f0737ccd47ca47250f93fc36363fc459d64b8e7079090748d2519f3520f317e9d68e3e4b320e8b236748b383bac8d838c9e0e283277e9cd3e4dc40d062a49740c7338c1c39a061cd0367b2c32d418184b83b7c9392341e3641d2319647d0607251be3fd174ba0e1cc9740d9e137279fe752067faac4ba06cf98859aad1708f3992740cfacfa0bf4838ff2366f9d707a1820d9eff13ba4a83079384cd2767bfd1728239c1dfa46d333ac1fe832785ba63abf)
(br 95
(br 124
(k 8 12 0xeb4b8591d819038383995e4dca29327c1ced2a587134e6e75236368f059a83278992785a062bc970750b39aa46261dcb327e1727203039783f93e34cb39cc9d038389691a29d8657ce44d4f24d51a296b3b68b4cd433d153986857a448327e5b272fb038da642e82ac353224c872348d94e41c344b4fe7791b07a391f26e539f70d0933a9324688d398a143c1e721571b14b3fc1c91c0e3a11a77c6c3a91a9ac7e02df)
(k 9 15 0x45c9287f489174193f27103918fb25eb38982ea45018bbf440483898c383b4c9290159d2559c2c89a168ba0e41c81b2cdf2268bbf5224f90b08b285fb1323e50c1e7245c6fc7e028d1d619c9707593b3dfa33c89a5d9625c8491f80badbe37caf0c34062e0e24e4cac389a5ccf24e8991345c556f8776992f42d5e2268ba5d86b31be8984893f2f85857cbcdf80bad33351232cd5e2be16618df216e92cd0633c1667f2eb7c9793640d0769859bc616e948885ba4cb41d3e2bc42d07b2a6ac321659459cd586830cf3ad071fc174ff273bc83b4e5e85a4485897186a949e0e9f4c88bba4cb2268bb7d071be37e1a48ceb81a0f5327e4352e44d6644dd683cbc0e975cdc65c9c93c1eaa2cc5990f079cc2c7890b40e4a51d178d8976588da7240eaaa934e0ec32162a4047428e251aac9e0e9f3aca47596642c7592e67c0e4a34c718391b49c858a98da4e81c8d4b21683a07550ff40d9ef165859a4c779039196640dd6ab6f865d547890349eab3f1422ac6fa068728c8c898a5dc5fe4dd4b8b8f181a5c50c1c2adbeb30e64ba0640de2cf7e8eb22efd19eff0fe5494307155939523accf78c2dd20ef49d0391a0e3bc9b4bb2c4b9273be462a277c0503435d647e0e1d70141d132274326c9ca4b2759b7c759fe25243b4c3196650c9e0e0a1939e26d3acb385ba5023ac38c1c93a0640c973890b40d3f2072325c9dc1c38b3e72cb0eb558ab3892310343c1e72df23629d2f81881a1d179f8872e243944819beab918939a632cfe28606871bf178388f4b88b49c7325d0323d9efd1fe8b92e08b99a4eff42d9e5650b7593b10e23ce6a914ea183ba51b1d))
(k 9 13 0x21a89a5c7e95622697216cf78c746784fb3d562571719e4dc4d2e48c3be46ab0fd8b9de978ea047895644d2e42e8242c22e7b3a93efb2ac80a1a89a5e6a99097658d307132d2e3dd3efb83a3a41c4b93ecb46841d963ed073fd06971fe83a7d323f44fd9c3dd3f3b10745c83c751a41d1713597c8d32971467e9073f506a122e8e9fa46c8dbfc8d8977ec5d1a1fb173fc24b2b4062f354cbc4405320998fc05ee1332908f80be44090f1d83b4d4e3f44bb2c1d6f134cfb478f113994bed967524a34e36f911742c85ca48b90153997357884b9d47ba3e9f7d91f69a655ec31be30d2e09f93c1caf1060fec365bdc41d0d65a26df7d8f741da637c9734e3a1972d12742e46a119e32e4e6faac44d3641cf7858af0cb28a7e4e26c9793e44e83276fbec2bcdf8985799ee932e16f123e7b8a725e0ed30fd34c749fb2753927125216e93f5e3175784b8fed38381bc973fbc44da4e7eaadbf1d408fb3c49f03aabcdf8986fbee0ea909f939ee78c2c3de161ed2f83b4c8386f95e334962648c678f34bdbf13256798f180c5dfa4e56719e4fbc61614f1f09f85bdc97c1da74112f8b89f2272f22ec3918df27d562bcdf4351b057c94f62bd871719e4fc2de23dc3ab7c4799e57c5c33c9f7b8cb57c2c25f39578971ddbf137d889a0253c7c27e16f769cd53220444da621689cbdf69914f1f1567db3c7d92e8d820d3efb93847a65a70705d25c49d024caae5a49e4649c5864f0912315b51caa3fc9d070d7db7df2b3)))
(br 74
(br 93
(br 70
(k 8 14 0x3bd1f096a3c96bbe2e25aef33cff898a69b4f92033719e53c8cd327e1ce9b050cfa08a733e02828ab7ccb63ef30c29c88292791a7d321f496a8469a46174998bcc66e42452e821ccc3589e72d1433ce5a69a0b1f479057fc1c26b1f809353e491c1c47a46284afa46b139c5c20e67ac4e678c4e5a08f67cdd071e34320e3c6872312d4cc4c24e39cb532112ab2a2939ce9b1f8288b8f98fa46ab84b7c83a4630c6f9de5f84793f2d2c60e73a689f29c3bcbf399ee6a2473d20f2d18623edf2fd0739d344f91e5f88948d4e4060e998285fcd429c9f4ccb46993e7f882a47076f8ab13ed37797e737cc6c9891796a464245f9ff1b061a3c678f67396c5c37ccf2fce723a68509cc67c2c33d6248de713067aac1556234a3c5591ea196c5e823fc39bbc6f9177791b7f9ec89a2e9708f8b8ab89b3e6afd)
(br 88
(k 8 11 0x22e1fa8f83cb42bdd6679293e89741dfa49c67a0f0b15e6fbf6462652745c89b3c8b8731ec771fe26df0ba32885a4e5d24edf398611541ce165d47c1e5aa11de2848ad067a45ccf11edf968455fe7797c3a8e29722e89b3dfaab1be8387350850c6c50a82df9e8df46c4560f4d252a1504fa1f31b21289a2edf1521fcca174930ba83478cf2a52739c1e5a4c48da2e9187b9aa84858cf0e67b8bcb442e4e154738b8ab91d05fabf)
(k 9 15 0x1565f8f326e69a3c0e6d33d91f0750d34939077782f8da6791e1642ca0c1dfa0fd83a7caf07b7ea9e4615e5399f1342c42ce623e8249c4fbbc47c2e5307968af19e6927c5794e4fc8c33ea64fcb43cd0344e4e44c8bc55de3fcef19f1308f57c5dfb415583da4667bf41f69a790fd2370b98a6a1b47d94a8426b13a982599e8f85cb41b556479be25b0b3bc7fc9e0e12798bfcab23dfb415f80fe891b54f1f07b8dafc89a2aef2365062aff2167f8ffa0836a8425a4f2d94c1da61df1347c749fb0b14b7ec5c7fa1642e9640d2d8fca48da2e33e161df1b19f177ecd5e2991d25847491f512062fcdf8dd65293686f8cfa184f94655cb63f2513ee915624abf29c49dbeab8f8a9478d3749b4678bf548d34f9f4d248d4347c37cbf47e4683cb437cbf3d92d839f45388fa0f2d46d7e23e8da46bf17f4334e7a17e83ca45f95741939b5321eccf20e21c67a0e5fa7c9199eab2ac9c5f9fc23d5e0da3dc6d7e25a8f12750906e96789f0cf18639a3e5aa183c2c7497e1d2af08955a9e3e3cdfe23e0ed32ec141e483a362ea8483a161b4df93a3f415f8bf22a8dbbcff00ef1b4797543076990749c49d7e42cd383c6c368792fe3655c7e0a12789a06156df8ad0484a26a123e799bf059e9273cc534ab93837e4eab8abbc47c2c79885932a1286bf478ef28c43b7cf355c7c2acbf8f94729c4c93e20d57276f823da65fa7c53a645191f50ce24caaddf1b06b23c2e932a10f649d325fc7e521a68f05d50a4c5fa7c2fcd32587393946998dc1e5af9)))
(k 9 17 0x156f919e8292d4e5f28102ec4d0b67896aadf2911f23f47ec8cf9558f91fb397d9e223c7d11e3ecae0a751021e3154c88aa16fb7c88db7cff19e91c9e0a9f0af558419fcf30fe57a7df625c8abec5792f2311625afd4ba0c1eefb3f95e44d2f2b1564b8a1838a185a7c1fc8b509f625239cb52ef367ac41f7073f52e1fe4a505838f765a5d5234cfb20a7d91f69a3c82b2c7dbf55e0ff7ea5c7faa50625c83c144b83f9531b8289691b82a3c82c7da6a7096a64ff6988f1331b82abe0234c264519d305132d38f8a322ae93f5f665abd3ec30679f2cb20a7cb7cfd55898a355d1314961649cdf82a0e07c9b543250a950ca42bdf3058d8af1e62b4d083cc56244c3f95e4bc5d1b9abf44b439b7ccb3f50e408cb10982b7cfd55a447e90b659be4a4839be8dc143f4e6b13e854c1c69c2c3f5626fc5c589531b47a0e8e20ea110796a04548fd1b55e4187ebc447e2683cb45587ec555f411527b02f8872d3f46d57c2cce9915ea090749c81c7d1b508a19e85797423ccb57c2d0796be48d94e46d562268dcd5528d9c90710739c6c2161683bac928858d9157eb4c83a5d3e20e6fc143c839c6e0b4d1524d5be1fc42ceeaf07757b4c36ae2a94ccb42a65a4b636073a6aa60e26aa96fa34679d62365363e8d54885a0a4c9b4fd57a3e02bf))
(br 70
(br 88
(k 9 16 0x1314846588db2e970d0e64d9562ad161cd134852f370a8bf5099a89912ee932cfd98bec1cc65aae6244c4bc1e4226cbf2dc26d9e5fa5e1b230cf3bc67c1c1cc85838679cdfaf79187f1ee2fe0e7307383a16a90ef918399457e858d885adc07383a132342d9ea320e85aa4434ca2dcbf39a164e49c1ce4ebf24efb1078d8e932cb793cb4308bf33ce60fd91b3e068b24641ce9989317e90b45c1ce370796aa41d68dc357e5b91e46c7bc8d862dccf2fce685a3a0c5b94e2dcfe10d67a0c83842c359f3751817dbea70a69fa39c1e8a15796adccf86a8e467d8ff3bcdf1466fb3d561fe4b62e53b0c3a6262de1a9b4bcac2ad1b91a5a28c83a172d0df2070731a2e67afc658cf3e5beabba91b0a78dc8c9f8a72dcef8dcdc8d95641e6f750730ff1b838bf0e6cf85cb69a147370ff1fe51b3caa08b55bfeeb3326e7fa82147373fcab270ab20e7f21683aa57f1b16e4b9be678972b6731175fc6e0f2d748bf33c29e460cb39cc57f1b12e8b89767bfc45946678734b88b28c7325e6225e83371337f845afcdf9192e2265f26e899cd9eab7ec747794e1cc2f8899cc8d97cfe23d2f2d242938df81a7e2046fa3e73a28ef8dc8d6e4b47da3c0a383a267391d1493a27373fd9ef311e7588b1559e22683a3eb707389b7c868e6cf19e20e0e8f9688f0a0c4cdf679cd5623eb7051c34fa226b73cc90a5a20e8a43484d15470739b3c3bb7e4641c839be37c91bf4ae3f441927077f90306119e0e83479f47c875a47091d7136f8df1ec898e2cf7e87eaa4898e293839cd7ebb)
(br 91
(br 84
(k 8 12 0x40cbf1b1e21b51f0b041bc6620e76330e5b172024182f8a2833988355c8c8d8419e68f1564fe6ee90839bbc44fe47018b92d49c26e835f8bf65c6c17d0649d96f10e60a34d69a3e164b41967f370e649d572389cd441c48e26ab20e0e707a58cb42d0791c6c55a3e858f383cde722ac5fa6e788f14389f91ef111f378b93744d57597e8899278587322c79b4e0f372ac85845e7f5989bc5d31d1239e88f11e32e2e89a5c788830e66b1f63623ea1bc4ab46e5b23052ce71b9692d1cc34c7396a3e8b074c92d40c17e3f4525a8f11f81aac1ce6e4dcbe11e3ecb447a1692516031b0a7a6e6d538f765bc69a206226972a30796cdc29c838ba7a45e5a0bf3f8ebc5d305)
(br 80
(k 9 16 0x20ca71564f0789ee463c5061e28382a82f70f13d99e1ec8fa26cf48e0aa09091571b7cb7c539060eb0d3c4f655b4c7e8d374a129c869a071d9882e8725fa691b0f7a8c160e1b43dcba3290e8209bc1cef96975f2730f941c5f90ec68492341cf920e919377cd16361e63a9cc4193729c9ba0e3620ca784d3606106cf3e489a421cc3e4e7373c60a45e1a4307b9a8899067b8288310639cd5f31b145828a720c811ce47096f94114e48d1b41c15ee0bf91d044dca70e71391cd49ca5e17c9f93be5a685045d2739afe0647d07698ab79883b4c6988f9038b97d56f3538a286fc5d5645cf7868f917e372b11b4291e23669d34e707418868dfa287b8dc152d27ef10f19f9f283b4e267f1363c50d0e73721a1ce6f072f8651e31724e9c9e2328658ba441fcca40bcd4e19e8b8ab7c8aba0a44378e6f327e8dc75de21c33de2610cf789026f1127320ea7a6e7895645cb25f41a8c2467330d073b8734fccf478436163f4a6cb50946e2f2b10545dbe67cdc3999e47c1d064148dbe50714136c5c11b82a3e0e0da8f8bb0d4e05521345919f246cf19f9bc69a7e414d37c882c6e0e7f27e1ce46df33e261f31b0cf8ebc4ab1f48ba3a2174d3e49ba8b07969073e636849cddebb)
(k 9 15 0x103036cc5fa80a0f1b1454b60e20683cc5018dc8c8f8d31a71b98836a5f1b96836b4c5dcb51e091a1cb4419039b8916591b77cc5e30b0f70f1489771b988830a778a441cec69187f47c8f61aee5b171ee8d88b0c39cc6d7e14e41bdd170bf1b789450bb3690aa2c6e470d0f32ee42b69237e889b4c20e0e47e272306797621bf6c647da737398970368e6f3838bb4063ed34785dc7c50d1f5dc5c7e9430a32eddf1f96c2c8f9064886b47d771312d10a6b91a2e8fc05e226ea18a74063f03079cc4fd406c64acf396c5c156c6459a62eccf25e5b1355d043c67e7b82f912ef8d91b2acf11e29bba45d92e8f0aa3c5ee28641bc67f018b869c9c7323c6992f1ce471b13e5d91f4c4be3f5122868fa45012ed9ef1858df2ec971a67346c679a64b4d347e4e8daae2624e6f97617e912ed134b8832ed9f2d137988cb29e471b020d974723f3978bde1b352068388f85893aae2604bc8ca31cc83a59762ee172d8693511f818d385cc444d7e91c34699e647c5f9c8ab20c7f28e4e1fdbe2446f9de8329e8f5d86590c7f39cb636f90bb969073e6361be5d92f2d24e429be5da071b1472ee5a37e8a20cbb90c34ca48447c872d23f031479692341e430d23e25af925b073fc6c8991b2f895c6ccb8b8cb7b90d26c91c4dbe1bc3592b869fc3ea7e0e4043de0e5f8fd14e62369394390a244b62697096ba4be404de4f8a76fc8c0e6bb405125152d91c7de246c79d2cf140c7c92d8393736aec41e4240e2e9747844cfe5fc9c9192f172462fe2e2fca78db7c46d2d7cc7d5705)))
(br 93
(k 9 15 0x26e838f96fa0c42c7ec5de2ef08290d919ae0e0f98db4c8dbc5de3fd7e46d1f1a6ef4dc82c1d1e9f11b8b92e45cd346dde1d71722e3acf933b7c33b3d0646c3ae6f1f1fa798eb2ac5d1e25b1723e91a2edf1f31b5faac89880a26f38f896aacf123d0d3f62e4360e1e6819fe3ce0b1f1bf131fb171fa6fc349aa471bb393147c83c341be0b1b20e82bfc4c636ab23645d079691b41e0a47da68f9d8899751e72d8faacff20a9190796c344c65a47d0d0655fa5b3148c6df2a71318d88323e1620cbf29e462373117e5391f2d8b8fd0eb6fa0c8d91b7fa2e8f22646cf18b9fea71fa46cf675afe6a20ca70f16f9ac8f0ff3d9464dc9bc1cff6f869c1d2d4dd1f390677f88341dbe3c5de3c54e0ff4de0e6707d399fe7b5f89b9453b41d1efd8e88f08591afc4496791a9c4794ef311e14f1f10b133d91220ca791b7c37cbf9b89f10abf29e36485fe0e72d4851f0782aa44f8cf37cee3f5070de3b8e6df5f93f3accf479371093992b4b436cdcab0726e83b3c3fc9aa83179581ce0b1b16339c5c67bfe6e23c7ca0aa09ce0edf4187fc1c15cff10a7383afc679090ba42d460a22eff116969ce82df89823e6ef324f0942c3c5bf1309bcc63a1ec3d9ce9a25b277cc6ca0a621d6df3ce5a8484243dcc4e74d8dc5c4b4e62373114d4ee372d7c92111f2da087b28c8f8ec1dde20e79c743e6361fe85799073e4eb6f86f51a448da2e46dfe3fc9b9a68f83b0d4ea1)
(k 9 15 0x11747d1b2724193f0d12e69a3c4c6363f4834062ef110a40cf72367f7892eff10775875a0e9f7b9a622e7b1bd46a110732d2e41d1f2028ea0b1b53865bdc4746f4b89bc741f4838dc153f07399051d28dcd41fc3d8cf3f74c7429e3614f1b65bdde21326590583a7c748e97da0e9704ae37351d31d7891b41ce982a9dfea908342847df31b488f910a831d69f0973ad031d91b37df2918688540c977f87cc6c8dbac35906df23646e4e236836f8539074d44d2346d1f8199c46d174189cbae2645d2747e067f11326f1b9c883246fd818a3a3e676fa2d56227514fcd32271b24e8f9a68d9de1f2fb89ce437d1b8291b9aa42127399a68dcd67285039c6cf6479393f453ba5171d06f4c8d31d6839cd0a9f22e3bd39838d346c1ec738dc147ed050a23735474868eb8d8ab46d4e21469a064760e7594e6f71749091eca8a130515741272f96fa454222eab1a60bf398dbfc6f9278589fb2cdf27efd898730f66591e97202df8b867264cb2172328e8b94e7b3ae373508591839a148f2027ba689724e8dd359623cab2154d2268dc05be1949ba1432ce64788f4ccb60e23e91a4e157238dcf445d1ba3cb5d3051514b5964783ac6c9b956df127262a7297078d9fe9bb2c65a6e8f9c87322cdf14d8d9fe2af235599c1ce367b20e4b8e68f7e90720e34ceb19d064b834e0e53398eb47cdcab1963da4645e627589f4e47383c6c45a36ff74c7552bf))))
(br 66
(br 88
(k 9 13 0x3f449cfd8399e4256f0d0b729e1224f1340d1b9e8898733dd1b41adc94bbcfa0be85b3c9397620e068dade1a14e46c6f9ce6b090df27ce7417e9252072924e1771340d6f3d29a2de427d13e176cf3190733c515f31b5bc34a0bf66ea1039a848aa4a8f7e8898b32fa5c25c7f2f9273985f1fe36a1868479743991b47bf49393d26f4d8d9f475833c6c8b25d6e3fc3493894d363646c9a873a6c9e1a0739ac6d277ed550622a94c2c7fa17331fe41ce72722a918ff838aa94c93c8cb33387ea4f0739c6c77a160e74d83a1aeb4f83fc6c730e67f91548e373d2822471b94848c8f1ce53070be389de8484f9c4ef8ac6e9a7d20e0cf3724f07319070bf1b2362772983d54ff0d13d91a4a45d23a69232367f97c8b9fe2cd23509ce6a45c8f22affa0bf576bf116435424782570d9abf52e2528f3fc86883ca48ba3d964348f505faf712ecf41849e133d06fa4f29848df0e7278a9f43887993893c1def0d127869418abf53e49c9ec8449e53093f5e6fb)
(br 76
(br 95
(k 8 16 0x4866e7fc1494859a5f1b9c9294e5861166991d3626d2311b78ce4ce22e2de168d9a6f1488ff5d878c0459a724197634d23410ce48cbc418f1599430b1e22dc478d9a69f1e234d3e3fe72c32ed345089f829030b39490182c4de22ec2f99c4f9768b34dfe48c7fcd41ede20f148a032f27cbe61d34348f64f987058dcf414d93a7b05236b3236b74193e4141a72783bfca6c6d767d1422848b5da6a44c27e33ce64f0b0b380c5de244d1713e9c8bb2869fa0c55fe3fd013c44889f1552ce032f2f9873d13e918bb59cd636fd11b44d662731b5b88dd1c414eb1310b9cadc4d8f64d586a73383f937531e32f2363c50546e26b3236b748834c9d0b136a72064583fb0d0b8dadd0649ceb0b320d6e2690b49cb7218eb53c6d3e3f48d9fc7e9ec7ea7c948a19cc2d770d)
(k 9 15 0xf741a7c1ef0d789365484551b7fbc5fa1fb0747da6a71463f5be29e363f5ee3dc539ee86bf52e24e9f33c8a9157e893ca493be61adf1fa4bd0742e521432986bddf601560f0d4fc9c4fc6c46cbe8f87326d3ef71523dd3609f939370d348939f4939370da2b7e0a21a4fd417ec5c85b3c14e5b25d220d3272a5064d6024349b4f913283177eb7c4d6022365f47c2fa8e4f602df27e0a8590b12237d064f89f47e733586bdde207ca5f4d3f54f0725e8f90524b0b4fbdda6b30fd32a1a3f494cfc4fbdc7789f53c6c819fa282fd0ea41c0e7e4d441a1af98dcdd4214140a524a47fb1c9c9f9be3ce3f0312341e52f7083a68c39ec6c4ad8646df228b1b3dd3f0d828672443594250d0656d665d11b8289107f2ea0e2623e9119e838190344c82c6e033d10345837d074727d398d85f127485074711f5999e4be9b397bc34819176f889b7d033390b3bd134591713741c2d1322e85ace7e3bc599df358dbf5e241461bc444a2a7c92f598b328435966730e661c6c42d66f1a69743c64a4dcf1a08772cca6a9e526d0f95062a46e0a7d12324741839130d6a72ce5efd69adc7e883a7ccf8689f2dc45ca4678fd6f96e53c3453c6c42d9e236835b92e1ccef4f8b73f54f375088fa7eb737c49d6e49dbe7306f14f1f0de41d067f5b9074f83ed147f6fc6c0daa727e4e54bfc539fe13f2783820e367f6f88b1f31b5bc360a29c53c7c538733fc1c949293e636ef09750bfda6bb))
(k 9 16 0xdf1a6bb20e8d91b41da6bf0bf69b0c3d89ca6f0334e5e237070d39bc0d862ec7326e97b4e161a707163939764dc9585f9cd6da70b4bc4e563858f7032eadc839be4dcd35d9070eb9ba0ed35f86fa4eada0683cdc939be81c24f7107819ee9392797b4d6f0d0d30e6698d386a7d7e3cc9f02565f69c2cc33a941798839cd3f4d0f734cea3dd274fc356e2165f29d3d3cc29e0e859a644e7a5d1a62dcdf899273dca74fc3566811be2370d3fa821ee9b1fcf61eecf8587d127839276f87f29e370d4f85d21a750f346e7a41e1a41e163fa7d7624e6fd453f46c9105f3daec92a0e42e369f5f8bf3dc41d3e5fc2c9b61937236a0d343d9873d2529b89f20e367d252789ee4a5211bef13deb61873d11ba891f50e12a0d36065d24242e4e534cf81823e6e4194f511ec4193eb348c538ff078d84fa9c93ab64ad9e4a60e837bc356f05039c24d346c29e0e20ca76fc35662167787fa7da65d0a737e36919a70d5d849da614e92b4c9ccde374d073848ef4de367d137938a337e7e041cde9b0b44da612969cbe124e52521269937b18a720c41cde4f3d26f4d81883a0697b4c9aa73378d97453a26272a6817e6f4d4fa5f27698a744ca6a5ea2cde370d5bbe45b9e2698a15f9370ff338c37bc8428d3426cf64fcd33dc49c6d8637c61c6cd33d1fe13edf13f1b9e9f60aa9)))
(br 88
(k 8 13 0x27c83aec7b90b45d9e16e7383a0c4181fe52df33cb75dc4c4fa162bc9f7e93607383aed6e2be26146b71d25b946cf4187eabca377c8c37d9e13307132ef08b74932cf1fa77b7d7613e5da645db7d5e37caf1de41b3d461cc17de65d906a3216899de4dabd6f3708f1fca30fd3aabe564a41ec7eacdee8f1297b916cf4187ea26df33de619e83a2ca326eaf1218387f9e62adf0fe5794639c9c83a1af74fbec4d88f3f8df3f48f2655e4591b0e72d24e4f52d8d9fc8b20e8d91b4c91b49dfb554182be4e49d069312d535966f893c2dd23fd377ea6c4b5361fb5510ba9cb51ea98e87312d3387f9633ae167e9df152a60e46d6e8b4f8a120e9f073388ff0e7177e885a373722b2712930a4f07748389cdbe930f649841c2cef25aa932a64a191719f0741a3d76bf)
(br 76
(br 93
(k 8 12 0x5790b8dcc4a2a1a8dc8c47a1a0f23be370b98afc8389bc561646d157fb4c1067797e7f858d31a70b47cb49ba568da4633c6797f370ceef859433f4ef30c6797e77c2e2ef125a2168344c41a272d13e17c9f5b85bcb6173710b96bbd420f685abc778ef9ec6c0cb0785cb57e3fcdf50c1ed178dbbc45cef4de9b0b78ca4858939dea121677a4ebf0e647cb4d383850bbcd37988992140e6e41d1396a848391ed35b88f17e579a7370a32be2ef10af8abfdfb4117e49dfe22634d27a2abc6992d8592993afe367982267b2393e20d134de46a91063493f276f84bc4c6fa0ca1a3e8f5b93f34ca2c6c90a520e67fd76832716e3d8b78593e0e6a380cb60f05)
(k 9 15 0x9f12d10e0e4a4f17b9057fa5c6992e0fef134c535e32f3f4ea1eefb1a71f4f842d1e89bc48fb4e0212e32a9aa09f2fb21644d0ba091b48d0ba6bc442c85c342d9de93a17152172978893d160a7520a17c6f7892e9f65abc1133da5d520be7c91c6707b789dc975788da0f2920e8dc141964f0b25a41c33c6e520ca4382d1d062163dca48f11e78891d260a12689cbc7b42e5217cfd32e8223df2af488c33ac54b4c6190669886974fafc4bcf957879d052f1be5f95ef920e4f60a1be1a9f2a8fb1bf050df0d1e30115e415bf134d92f33c8f1948310775afc4f8f167a8c27cfb2fe5eaf8584b97e3dcdf419e6a6cb43dd966f85fc2e9af1127839ee202f16f9270bfa2a7a673de37055494920e7ba168ba0c858838bbc445de30122e25c73899273dea649c80c5de3417e9274bc8d90646e26bf3dca2a5e8990b3e50623e030769acca38d6679374a67e21a6b1cd5e7b8247017bc1c95a5e61c5d133ce5a25c4fabca09f23bd3e25c46c8a7f41cb44b89f57cdd421fc4892e20cff3f4b4969033299c20cff1b5f907455012368acbc50a2a1674920d374065b0b10742d139689f8a8f32031f398f320c8fc051f4124e8d9072369bc2e5a13f2f8abe5a62bcd31a657c9c80bdc34cdf9692125b29939ef5b1be698672bcd337d1b23632de689c9e8e46cdf49cd62449395e699ccc30e69f8f8c30be4191e1372b47d0739a7def4510b3e52247de7031f21f23b86865a269723ef91457ba363e4a5c2c9f96c1ce629280b4c8ba5c45e7a83479fe0ab7))
(k 9 13 0xe93f47e9e649cfd6f867a8c7eb7d061ec82b7e26b31a67e89f0af859a624f0b34eb71d748fd6f88eb4cfd37e2613e8ea2c973f4df77afc7987b7e84fd378590769d65d2534f337c5f8559bba65237ca327c749d474867ba4a337d264fc9c0539bb3c4fa370774c2e0abb1e625d3e4dd613a477a6f4d3a893a372305f93a36d315e93a367ecdc6987ebbd5e818e827ea3274fc48839c1d772d122f72466792e4d8bb17648a8c972bcbf370973a83997522545410ba910be975dc4c12967aec40a8c599ccba40d3f1135d9be3fcb50974a0e0a1028d8d32bd1b9b9df4d1e64195e15c7348975f2b70b7509475548da857e0f761b2de20e932afcd315974a8407bacbf4e932d7e45c7ea5d8632e4ef11375b8798e2b7698969c4fd5f8a317e59b7ccb3f5e2698e830aa693c743c51bacaa2a2ba47f9e2a2d3412f07618cb12e3db7d0709765a0ec3389a60aa9)))))))
(br 126
(br 74
(br 97
(k 8 12 0x414fb45ca085da3d6227c8f82c1c2273320f2715e4bcae0aff2261331b5f8bf071478754ea5c46d5e5fc4e1e25d0f0976982fcf69787c4dfe13f1b25c25d3f230bb4b94e2ec5d8eb2547b4c4b52e23d770f0c64393212f31494ea538989d562bf05da7ca78d88da7e5dc951f0583be47ca4632d2e26a757d92724e9726627e9795c15fe08347a2c3aa0a93a5c4688f2469f509234b92382aee0e1d43ac9d070c157a1c0eab19a87da1e222bca123e0a9787b8c4e9fe27c50d2e91c054e41482c3c45e8a8d9ff1965827d334121eb10831d4de4fa1ef9237058384fa3491a2227e0a97105579ac91a1e444b18c8972be0a7d04fc1e464150787a32a171843d6288a7448c97102c157d1487a324465e93848a02af91b8df6f7)
(br 87
(br 88
(k 7 12 0x12343df2a10da0ef0f0e66fa2a4561f377caac4c626778ef25a48c73aabe6562ac23d3255be61e4c5234549710b9891744eae95a2adf10f44d42073958f449aabe4eabf21e1c42046b1ce26674b88ba1e8c91743dd2cb08143dd3133ed56cf1de9192d7c8f94ac7cc4c555414662a7cbbce3559130ee8a9f2ef69855c548a9172ae46df0754b6625091ef95f8e32042ae267f92d465c67123d2ebb)
(k 9 16 0x1f629c87b8d7613144a2af15f88ac3c3fcab33afd363042fcce4f974de3fd1b0fba2945a0c5c7d9c67f8fb2fe630ba68f1131559e25f05b23685b4de28917e50d454c5e23c52323687a1689cc4be1de472fc5a5414c5ded322e7f917a28ff26f1b43d0b98bc512bb33c1c7272ed425fb066a990c171832dc69f1de465c66599e32c33996e34f9d4918bb21e95b2cfa0c6ef1ee7fb8e8638d1e814b8df3bc718e387d043fd0f71a7c22a4bd4c2266b41778971550950c8f71aed561d49f454425029710b3a93387899b7d374fb2df650c43cbb2e8ab3fd1b2ed334115643d0e2ed3210cbb1cc535bc2bc54eb53132808ab5d889cbc95a464adf689d4d0b3ab7d7f112464ccfb678759593348d2b22ae938e1e3ed7e0e6479d32b38d7638d131251d515938c17f8cb7bcac3edee2ad7e911d2899155fc3c9597e1358a99ee91155fb7e26424ff71aeea6304e315649d8291099b2dd23065619ee98991571c3c3a66e958ff718c1454cf0ba34cd626bba09371d278cacfb1c63a92237cf15dc4c5d90e40c261626c93a6efb1157fb8c519e224f0b3fd236f87fc549771b2d3f051138a847cad138281cdde71c9d421032b063409233abbc1ccea40c4c408eae34b895c4471c8d1313e44c6fc8ceaa11bf052461ff2b8589da7cff33e3689bc46f92326f1b778339e29bc4dfeab0ab958812ae66262f12ae464dc9ea72810d6ab89c3d960eb0b24e87a3626437e6293aae46ef1a648c339cd5649cac439323aa0a265410d22e89ba8ecb3a932f198892a721ce6a7550c4d7e42c4087334c93478935fcac7fb8c34cab4551195884cb64e3c4ab23e1e2fc3b94ed32ae36ef0876990559d09558992ac4cbc66250c4d76f9))
(br 88
(k 8 15 0x879a6235be25a8367aec3e4e64eafc7d89f5088f2757e2fc4fa048f1dee309f2fcdf23e8a71c1d7623cdf1be2848d34e0ebb1234ae8a18c93aadf2bf39c248a92b0691f50679b2ce38797e6993907539cc42fdf24bcd54210faccc42ec8b5fc4417f2b7c99e17e69ce60e19e65c3cd315667afe62734689a9a53f0d32fd325591379cc434cbf4ca2f071df1522622673558832623eaed7ecfa084baeca2c5c37e2a4baac3d8be4bbcc9b9be0a6730fa3499c8acf0bb37c55bccf7988694b8bb20cf367c4632ff1ee3ce1e46956226df29b370ea9d12e699f222d32ff2ad7e3ed2344c6f9fe3fdef1927c3a47f25e4e465ee8311a25b131ef194bbcc9b93a264ab2766225ca0a76264643f92f137fc3d9e9b)
(k 9 15 0x82c1c284fb23e0af73bc82b3c718fe4c9023cc9922281778f3232f71323bd024152279c9d9e9b03ecfe479c68d1f223e0a817b9353e43e4e68b8731c69779a35de3cd051f6829cd3f0904588ba2aa4a12ae26152677f8424e6a12ac2ae12df9a843e6a85bc429de255a6b130d322e6220c8b34ddeff4c90f0e72715695c4d0924e55636ff14e55b7e222ac9b494ff0753e943131f62ad2243e261f6ab84b7e0a1329b27c6990e9110e26a873a91346d0f7f88705d39a7e121cc9393589a1c3064e4d6267548a842464e0e691c3e124adfe10ecb1e29595787a72b799d4328626ab7cafc19e20e974fba60a2fc96a36ab23655a85f22ac33cf3468bf88850b7ccf829f437d1a3c57e37cbf5395687898e3045da6c11edde7311a3bc87b8d2e5f92f2249755c4427c27d2ee38792344dbf0505f9431b38d3e1de6fa9c4fc9d562fcdf10fa3896aac9aa9aa193bbc4ec93d347550c1ce643c7194f0743be6122848aafc98b4c8999e838899a6433ce6228a349ac8f1f421cc62a19e839541c6c123e960d29733cc179c64898a9c6d13778a7236ef44de73146d0495a26454c133caa236ef26f13226879891511b7891b44d565f91b44da73134898c4c448d32fd8244d9e46d13989cc19e6223d2e6946cd41312e88f34d05565f8aaa24973043995643de731468c137c60b8c850c14c51af38cc443bde25f9a655489bc54e24e8dbbc8d88f5561233cac33c4d561d45fa0e2fe4e7350be4438bf20c8d3e88f3491641cbf8d89723c44d2b359d247d044b9136791e8d558c125ca0c1d42107a8a1c7b234839a54e4dce323660cac499c7074fc15febb))))
(br 78
(br 97
(k 8 12 0x12326a38becff09f919f64752f0715e549232ce4e23e0e05391abcc14389aa64b126a599fc4c8eac14bc3c1d42ccab2509f2fd6653a153229c578ff539314b91b24e4bc3c80ab229d231759a666a20298cd42ce2f2509b32d2e21e4060632e26975f87b25d5e758ebc4429175392508325d6653d2c5994e854c8c129c7d94e15e4fbec4c52f0f59a666a32cb31094c506fb1f6af0839f739388b326e4a41c7f3fd0f41a5d6234c91a1ee326a34e8b010970f2b39a90f404833292f48d0afb88bdc0719aa4ae324b137891329c1069789b4dfe24a9724b2314ed37b81968a970b329d2e4fc8c4b91e133252154ed38393540c0ca999a8eb131063a88d9fe1681c944e6264d4a5d1656ff15b40e4a144b11d41d64a8f07558a668b075f87bacc9aafc5f93593884d95354bcac9c90b070978e8a19c90a2fc5f982979ac4e1ef9)
(br 87
(k 9 14 0xb29bc3387199cdf1117e88a3a132bf7c8bf58880c44b29bccb4521a2631d3289326e69a7c246ef44d0e0f2671c556bf7c878a24808f14ac44cef0143c9a7910f45c44c9de2551f689a5634c3bbed224c491879948da26858710ca774891380a1e244448e2557cafd3212e790fb6791e3d95563350ef43d1750835cfc6fc8d5610f78c5d6622ef134c3c4ab0f059c9e1e78afc6991743de2217315fcd5324ac69a7c67c7410b9ca64cebf7c887a46a12ac0f9939fc7933afc43d36cf58c9487a267d83dc47626df4bc8c3e52f4bc3c9a87d1bf094c40df2f80d1622fb34d6610f2311d33a5c4d65e8ebc48ba1644cb39a91358880d1491d56222cd313c55522677c8e3adf28a3891143d2346dde1cc97a5cf18982868f1342e4af95f84c61e4d5f691ac42aeaa514ca09749eab31514f3111de8789199498a1e49ce337e47555585112e6fd557e4dd2324e4bb8d4221e7b21e89a5ccf78c759675)
(br 95
(k 9 13 0x256ab1df458e8a137e6a8d13e1de89a4b2755be465a4a3a5063e444d1b35514aa33d0ab1033cca0ceabaac74ea4c4a10758eba51a25ccf5883391e8d1946786755cd433937479d5f2ff1134c88b99f1d0ff49d063fd3e85589110f9a2c4c32d4278aab1d3a9f453849e6ac155877c75454d59e33c19cca21a672281cede650e66f90d44cce459aaadf21ac6f0ff44df2650df8987786598a1af91be20cce1f287994eeb393cd5320ef44e8af9077c6df21f27337e2633c389de2862644e1af92ce4f350f90e2ab1d2cf0e66faccca0cb83a4c33927298ff49ce2ab1beb3aac74ea911458990f21f090a633c4c4bb7e6a21e8bbfc42a6b134c93f34c4fc9d0f37e2219412edf9a86f956aa2aca132a34658aaaa497749556f89733de2758e92321a43507a293729c339beef9ac9c6fa0f1d0d340c19e8f27a289749e6b13246899311ac8f2863b257ca1c515562ae4a1033390f6faac8a3e4df0f96f8671ccdf2acd4854691d19c3e50f338cf1c4ab350fe4199f2558889885a46979f7399390f3a485b7e62b121e4de1a2067899e2642d1392be49b9fe3bc95b7e6243d2b5564f110b39b84ba3d423c4fa37c9392e8190f4ddbe7912725d9647a84289f267bc64a43cff0ce49d964b99ef1246678cb4bbbc85a0640e6243d034b966dfaac74ea9b)
(k 9 15 0x8f156df0ab3b83acc50d0cb87ba506479314b5357db3c20d560e967aad96ff0f27d942226fb679f47b81fe630f48dde43c33aadbe10632d1387cd4558832ae1f251be3dc44d2ee99193126b137d886cd465d5428c961e7567a6c6788ec1d224d84963b073bd0e27c83936cf3bc424f97b9dea10ef3de22fb39a061064ed3665b3c9f3bc26e877c843be5dea13ee4e09b4bc3c12f35898898e3354d99640c65c9c4da5dc6ff11332cfb4892743d36cf10f444f943879a6d2e1d511142f926c4b4a39aa464e11744c4fc6d1a3acd44f898bcd01328eb1124696942f939bbd56c11561ee83588df4087ba7ccf0b1ad8a1a2956df9183a83abde6ab11ef117d91d23a81089aae6af90e2496b603dd06512866a85142753f8671c556b187891a1ef90fb42ac437d423ee8a246f71cc67c9c9723a20e46dfaa9d48790f678a29d4b1475bf133e841a2629c6fc4cca991a6f906faae4e33e2633cdf19e4fc3c679bf134ccd43dc9e20e7ba7c474cacf3989f9384de3a9a9f6791378e8655564eab285be754887983fcbd0a8124ab108eba65e750799fd0224b2b43c87bcd6212e69a3c699fceaf70ab79a1e3cd0f12f110ab92c75023ccfb26e7dc4c12e33aae4b0f5889a889a032f88bec3c94223a495632f4b86755c3ceadf0ea2c4757d881788df55b3d36b3))))
(br 70
(br 97
(k 9 15 0x3c45f8e37bc8ca093258c1c28c9f7bb0414e912ec29c53aedc71d50883bdc5ba1e88b8d5221ee34c91b44cbf41cff232f72567da02464fb7bc5c2a506182f780c44918bb83c768a6511b988bf8687fc644bc3438cff8c8ff1c67f9ee8332e635520e6582ed2b5bc8dc74558823c9f83c6c2c52e5fbfc44d6ef1087a5d6212f075bb8e3a75117a0a221177fd04ca45c8b9fe7b25c71c8e7a4f54d868ac85fc8e12b10b1c1e36465ff41083246a771c46aa14d53bfc7dbdc38c8f58a5c718a78b97e3edef2308329e460bb58c8dc707a2a1446cd37f887879ee2dd0f095bc54f170a771bde46226b70cb5bc3c2ed4eff23669895a1aa778c5c7d92343dc6f73d886c5cff09b32ca786bdc21aa78ba1ef11237b9fe2c61ee34b889adcff10f86996f70a15bb8d833513f153075f94e0a78dc1d1e12ea929dfe06f43c9f83c6cff7b8ff12e2465f12eff53cac4fcff5390f5bc4de2176a70a929e569710e4bc3c8d846506a92aaa791bdc2eca996c1dc705)
(br 96
(br 130
(k 7 12 0x3ec55afc5b9463ed568316e3b8cf2dd063a57f3719e5b89badc9f232cf2fce655a6c28ca121e0e33e3241c83a6f5921c9b74c742fe1ea18f78c845ce6b711755afc0e683a289b47bde563ddf7090874dce626c1fcbf39a856e1d2196e94bc3c938871233750afc505454f64ea191b1373f43dd2cf55c4c25693a664766e732ed4232d374ad1326e899419582fd23378c84bcad378eba556ff)
(k 9 16 0x7791967a8cab1073bc77c454608777c4557091415d88da33410ce4c5e71155bfc284958ff71aae3a079cc50955c445f8731e6ff4f83890e658879b9c70f21ef30e95fa5617dc6658a5ba4e33ce6eff55c76aa7511d518b71fe3bda6ab0e33bd1741c679373722e8727a8e960a127e3620cef7b8a127da6b70f37f8f346ddeab21241e3aa33987307350936b7014d3eef1de7fbcce6ab083488ef21acf4da8e4e285492128344c83b8c559c6f321289bbc34d1e5f88923d5627c8f50bfd7611e3988f7fa7c7c8e38ea84475fe475092221c7378ebfeaa11d9ba32ff26aacea19f1307ca456e22eef226f95da8408777bce263be120735fa452b1197190d7caec1de6e59d554c682f37faac9b99638ca1779f23bc48e0e77be612a332d148b8e37b99e157175f92746ca31176991b5fa848da2e93aadde2270d0bf32c93bbe3686a7c938cf41a8c868ea26e51bbc89adcbf32a849b99e65841adc41b3e2645d2721b135f91b1064b8e71722e1cd6e4bc4c41871359432777aad222fc27aa1aae2eef38d1d0a313d79946ab778ef43dc62fccb38e1b270ca71a1a1cc39afd420d650a1b0f21e5dafc939a62861eef55c4d0e236ef065236899d4e61c73744c8da2623e2eef5da8417c7132e5646c69c5dde1cc97898739b8cb236e926e43b8c0e6778dbbeaa1767f2564451777a2638cbb9ba5c71a2e3cd0f2ee26870f3778658cebf958753cc5faee267308ba26735fa44ca49c9f1c70f2ec5fa461aab7f93710191b8c71a8c1a6ff8e8d38986712e3bd2baa9ae1eab17e678d37f9ee1c6ab87c3419e1e518ab435a634ca3a58ef1de7fb4cf73985599c9b8ef559135f9cca3939553735))
(br 88
(k 8 13 0x214838fb679455fd6c21f233e4e32563ac1d6e5f87daad9e8327a2fcdf33e6a33cdfa2c4c41d1e21e1d6628f2ad9625c89996ab678cf26eab093a574586aaa23e6e751553aba57eff1133bd7637cef51822dfebf03f91669d1626b71133d9550ff23dde44d236fd160e67aecea7d0a3958ff11651bbcdf33e3a2dcdf26e91b3de62628499ea30ab95a1e9714643ce65599e559a90d4744356e4dcff5f815cdf8cbfd9e8b11144e8a38cef37e3a16f31071c8c338f71913133cdcf34526838c4d37868b70ce4792338ca238c8f2cbbc98847944598ecdc8ea1271aaa5cea9b)
(br 93
(k 9 14 0x2fc8329c9a9355165629eaa33c979ea0e6b12baa9354167a8f0e3236ef4f91b53cc417f45283058388f67aa438c7cc4d6e5f87ccad136f856c8344e8af9838512048b9ed070f62774583c741955b2ae6a44e8a43c4ee0e5bc6eaaf97793744cef27c8f20e19e624151938d1b47aa4479be8483d91f1d1c677c269a0cb414d6622fc5fc9df217ef91172aa63411171d51f1d24e71a3b0583a85fe7309baa63a3bc88877c1d42ffaa9111e7132821deb78ea8448d6e6f97e1ed9e22c475e25f99dfea9a28e325625dc683bfc17f2341d421be5fc8c6fc1c4b4fecf54c4e0a7d14e8b8f1434e326a831f4a78990720e465c6ff0e3539074c506448671ec71c14fb1354a1c418ca1e241cf98d91346dfea7358b71f2bf1234b5f2a7868e350489a0f053e8514e38399e651c7050654160e8b20e719de262b74197e41d4f1b5485f9bf0520a42d045f9052fcdf899de7b0a3a287571885a09273fc4f89d9fe267fb8e0b071273fdc65f89f2fe0e43cdf418df20b0720b273fd4e28a788a3aac7478c3c28c5d216c71b7787729cb720abf89be54291)
(br 91
(k 9 16 0x9f9a67525a6999438e0e5502c994e3839dea30e99b85088374cdc5f9deab3c4ea1d33741e0aa904d789c62148b3290143e1a23a3a4ab38e6a42935521f2a2a14a2a6234c699963a7f508719fc971e67306fa291b38e0a79a8471867c6cdf38c4b99ef3a2845cdd1b38e0aa93ec4c41a2671905518559c67f1c685439070879df3148ca33511391c1444cef37e8a2932b44e0a49d132ab2b24695d150af939c24839354146514ef138dd21dc28d31919f2a71352f8852f2457ca0e1a0f739c1c32a0a8338cfa1a7350ab9aba44b8832150f2fdf30d105399f6260ab8eba4458ef55cc49aaaa1c6aad060a24e8ba27350acc8ccb05748a2a3a44d1b3de6a6598a0caaa6a89a3a2ab41829d223a9a99662a70cfa08f30ea67cdc1cca3679e71b8e883cdc22e6e8dc4ce3829f55241c48d07a2839bbce3aa9d49191728a4b5c771839943a64e848d337e2634cf7988bf32c84a62ef236879a66fc4cf73512b4dce30f7139f8a8cdd2b0df2fd568d91b9b9c71921e1cdbf13918526369fa26e383c1428c7377865415c63dc98cace31c682c1e4e46c46ce6f338cdf89d047190a44cca23689cd5e60fe399955649ce31c6524e693c1c5fc4e0af950a447ba1a88935878ab3a4e30a3969ef0d9390d0df43e1a8522e2626a752122fe06879ee6fc14a2889be4aa435ee534879ef2324687be612850de7ba5e4adbe20b274766e77a8d429b)
(k 8 13 0x4da270d0914bbfc7c93623681bfc435f32744d22ab03e60a23e3a73848754750e10e7f88798a13350df8991384c149f1fe558a2c1d3739c751644c899ff4521e1cd3f09428839cc7b214658873dcd421d0b41039c164e7f8558e7231ec459a64dce7078eba42ae7e4d439c16262ae12df19614cca10ecb5585310d69a367b3a91337e0af948a844192d3989fb7d5626a82a0cab0cf339ce36106e91371d31b3a9cc26aac33867a2c45c6c9199eab749be651d237ce95591e878e81d4ce42d14df89899a2d1b10593a062568ec161e06599c751620f0526a738dba5fea9))))))
(br 88
(k 8 13 0x1a637d661e4d35b97e990b720c86aeecaa117e930bba28bf4994617e69d153e20cbb17e9328ca699e9190f7ca7e1a142b710f958f791a7dc63ed0f4651e2fc1ee837da8c699f65f833e4b0f256f741c8cc9d069f1458b9255164637d3d1bf457c91713e5fc9e9a43cdf16691bdcbf0df2fe4643d67179aa84e70922e3e8b2aec4f91e23d768325e3211ebb0e33cd969f26e899134ac67cdd06978783ebbda622e8cd6c8d94193c1c8db3caa9418399e2ec8327cfaef5fbfc1ee830bebb5b8f714583c3483b8d2e12f070714bbfc25e0e7fb8c3883fdc659a5cea45d233fd06f78c8970b6ce52e41bddf625f0d3fc46d06b724a7d906f7083a0e363dd1786a9da625c9911e3fd2e75123838a0c6e2e46d277fa0d7e086a0d6e5fa644197ea117e4196623234a0cb371a5c5641f32b86a4b094ba3e1ec3)
(br 76
(k 9 15 0x833c50738d0d0839f2a720e36bb2821c686bdd2e505f65151b26e8dd060a20ca719e6f93429dbe5522a8ba173f1c65399e4fc6de2b3216869055063633c8ba1681cfd1b21e8ba168dacde2bf159514f2678434f30f3edbe434e321afb13ea17b8f104d4347d9bc3c86a0c4952b85a1e7ba856e37c13f1543e6a40e0a1fc86b7c5999e16f15fa6c508a18d8a78687d29c50c15e22fc5fa0a69a9ca15d8d30d325cf943bc46f8f343a840cfa8cd5be788f143df30d1a62fcd3888d34dc8ac6e823e4df0e65dcdc7cc6ce3829f56e42cf91be7cd152f09fa452e19f538790f25f37245be81176879356fc345461e6783a9edbe730a0c9c2de833f4b97e1122dcd62fcb721d04f987819d3f48d05bef125e5f92f9b9e2d321e9797e678419a6b733cbf48c6d67131168d883878e329c49e830782850bbda65349733d1544c1f44fd062a2aabb46c9f2866a1f55588bbc2571b8291746e6ae95fbfc21eb37b88338c7b8f138cf787acd2e1c6b33fc434a2c9566f71422a507074f91311b829a70720e436270f21a43459c960ef71255989786b9f9a7391670f89bc4788f782b8d6e3dc4bc351b38c719554adff05206898912c692a27390ff2b8b8e97fbc48ba0e8d889a571778b4d4e106a927cb329d07434ff1391ee7e12241c5d0f44d2e29c9f5147d1f7418a885867218d70f59bc57ec3)
(k 9 14 0x3fc25ee6f90f4387d244718816f8e32a6817bc253e37cff0e337e127fa7d76282912ec511fe750e6849077fa7d7e5042b93f191be3c4df3da1646cdfa0c4c8d8f74ad1346ca2465131664dcad0248dc7095b8959775b40d4546495a4e919139aa33711078d90f27def411665f85b92f2b44d071ef19b89d427cb78d9fe43dc643c46ce359a7dee5161c1489875144811be41cef4f9ce127f88790d7b9229f09f7ba1d1312741cf7399c6246f743d0e21c7b9cc7bb8cea0fe979e648d3ef737d0f40c256651486a8a5121a911f4a2922414fb130fa14993a5e516576f40893905959fd2f22691a574528c256e4146f2569f24e9281d68a6f1418d8bba2a7e4624a8f69c1c91a369290d2468dc1c91b8d3ef714eff19649e0e2de5616e8789c3d86f9166618c37d861c6d7e17ef1081afcb778cfcf714e598b329c835b97f1b0f16fa3633d76092cfde2875f859bc4e3091789c73f14148c6c8b5bc4c4191641e3621c9f22c4fc6d7eff0f15f883a7dfe2560b789c3c9f33bc4e39f8ff41d1641cb724a958911d483a7dd2bf122554e334a9e362cc20e83073fc48d06e37bb0e0aa9))))))
(br 130
(br 74
(br 97
(k 8 14 0xfb1769394d2172d609961f4a11bd2d8d91b53c7c8d90347d96bf26e47842d5f3765a370f14e5da1e038a7e374d9384fa8c4b9a6a721e42d3e8f91ebb96c1c5160247cfb4f894c1c32dfe7f06f83996975490113ea327aaeb044a582fb0a98fb2d5e27ca29ff0153bdc3dc7bc0495a3f0f1065fc6c47da61066f8d91f87c1d521a70708f4b9a67bc054e43c7ca2b01095c6df28aa3c3fcd61d5f647b055e25b070c12be6e41d1e0dec123c23583458fc0546e70a929caf4884baa4af958fb07d4b55f1f41c3049757bfd3e0bb1324e3b90e53c7c0f31b4f8d347c1c41cfa47c53a0f27a6bfd76e90910ff017b847c052e1131b11af710787887c1dee871ce7ba9c839d265a5d5243ce725c39e2a928e78da64454ba4fba43fd3e87b2d5e45d0f14e4bbfc3fc8f46c1c25dfe83ba576e3)
(br 87
(k 8 12 0xd38dbe41f62a455ce23e78a4f1b7ca647391f7c8ab4891b42d1f28afb44e02df04bbfdc67c91b14521e3e7fb8c89a4e8dbe53242d2547c4b6171323ef96f90b21c42c69c7e9a892268786927e3e27c89b4e4f152269723e2166917626cf74aec33c85bc4e33e50212ef73c4a6be47883eb3dee535f32b3a80fa99789d3150fb2313344dd2cf13d4b6564f626f98791548d273a447e46f121e7d896c8ca38fbe45162a425f2879fee34fb2c7d8fb2fd2213f1f3ee123dc85a261d49193a12e71ee9392b8d9feac88748a134d36823e7d9753ef7089a12732e89b0bf8f9f72740be44f93227d0f40b9e7a26e9f0912ed0f4093ee911b92a6e4dd0f46e5628c1bd03098f89b42c9593f277dbe44ad01109a1a7df60d70f4049189b9e5ac1)
(k 9 14 0x1e64fa02f739d1b451541753e4f4679cf2d40a4413e8113e5d28a8d7b87da7c9173c247391f27a96b2cdf789f639d073041f31f3ed56df48883a36e70fa10f1f1f532f103c536df80922a72ac1f4ea41cdf30522a189865891608ab6fbe42ad224fb9e1243c8b1522447d8ac6c45873153158d8a983827d1a7360b9dfebf1826f8df8f821c9f60cb60e0774f8f953c7c3e8a19b88733c9f94c1de620450de629da69f748bf33cdf0f383a1e67854bc5be6b0f15f9563ccdf46c7c34cab2a65ae920e608a7152cf798f16f8a914e2a59f2d74a4446c8dbcd9e3ccf16f827b2378b7c235e6cf549f62614f1f43c234ab8fb7c71853c4dbef312d87855c7c53c4dbee9848ab21c3ccdf3a5529108f47de6749a43d9324ad090fe5055269a44bb4d12e14e998d9be4652734de73d19e4b8fe11e991a65f906870d34799e20d0e5f9ed521e62ac644b9fcd34f9f46f88f41dc649c11f454269a60c6441d1e41d3e5390f1f79a35febb)))
(br 96
(br 85
(k 9 14 0x1ce8308386a3e23f1973afc17c836f82fd34338bedf1c57efb10d878339334fb7df62328fadc8c8678fb7de69b06fba48da068fb9d7e43cdf1bee939c6fbcd062071f1be96a1ee917e9b8405be51d0e3ee7196282b737e3ef34384ba1ae923e8791f6fbcd371d21a7995174850a1b0f2025da3a48c7c46e3e87bcc99a064b61ee95b91b43c43c9d7e23687ba59e2fd1f23f1d43c4d50640d7e9173c4c236bf7388d90346e32bf0df40d7f4374841a1ee93ce564f4f90e6e710316ed3748d37397e3e33ce72468fb7c4f92219d7e1e65f25a836fc9df621ef307fa1b9c7399ee913373d14879e673cb48790f799cf3d89c249089127c679392b21248c6447d2b44e668dcd40df25e875912e39d06671d7491f4ac8ccdc48a071313588a3290c0442632405374ac55cdf99bee424dd012372b44e6b6d2024ad01398bf48d3489893c7cee46c4ace727287035f837e03334dd1f1d73893a7c23f2726eabccc11e6edf4d99c3ed1f939dc7d92744cee404a19ad369720265a261972726f038fa1de6ff)
(k 9 15 0x137224474c3839dc8f039c750947ceef31166f8df4d9273e489a6ee737c8e9d48d91b41e4e9f398df1f30d24e7c87373c6cff1f2749ce1cd037fd6c6f80ba93278a627c9b2739cdc818e622c9aa8a73738a2b9dbf134884188383a4467c4c8387f1be7789bcd76a10f795a3e1bf458992b47d3e0f332d150d23c3ce6e1e67389a850e3a48690d898839338f9cd09079c7ce7274f9dc8308da568fa0e732f8266bf939ce6e434734190d0fe8f97e6f9ce26a148937039c9e0e9f28a47ce61cd421cc8fa649747b9c4ee0e8d89f41c8386bdd86047ce72723e47ce6df7992b47d017bd148fa3a8991f1425151d8f9cde73711399a4e6fa1e49d1d12d87c4dd247c50e5650d23277bc3536b70733ecbe2dc74b3d06284868e65f32c6790e831f24ddce8f8e8e91cefb0837392b515ee8f8490d4b51b39c4fbdc7b9ce4fbec195eecb20e4dc4ce770173a3d863cc7c91d0e693d15e71f1277491f4dc8f896c7e6f2779b3c37a3e3991e286cf23e6e0cf959232786bdd36a3))
(br 97
(k 9 15 0x2430771aec1a72b405ce49c83c6dd20bf2b405e2122970ff1b21af71077faedc6a70999cd2740e6e4cc96c9d038682fc7d1b21f0d7b89709796a8a6511f839cc4ba3dce2ec91c0486c3de225cbb11ea28e747d3f3fc6c1fc9f80bddc6b713f5d89f7b8e7a68f111651b9c176a77888b28dcf3f0b729dc7238d8f13dd9646c53c0c81a2c53922a3748a8a5a878b78d9cc74a2c29d222371d73a8c49d224350af727ebb83a84839110df077b903106b720e9712ebf74893c1c0a11f4de8793f077b85f47c9f26681afdd3373988332c8b88383afca71964dd4d4b60ef727e47e0ee78d8851ee7d99c7ba1e7b0a773c6ccb237071064f833c9d1b9586717e53ccd1b8eba5fe44c95a265354f1b14d7f9572dc9787b2c4fe3a39cff4199622e7f9419fc754ee97887ba7c3dd0aa707d4b90a3dc7bbfd0f3dc4446cfe9f89fc6dce8f91b48d1947d017badc8794d7b8f72230f4bb2c25e7e1fe97998e78dba45d89f93f2147dee29c3e8e9b6a7e364dd418791f96c1dc6a9)
(br 93
(k 8 12 0x4194eb714edf28a1334586c1c3b90747d4ef30f938d6e0a78d8539073f71be60e6f87729c8708f29e3e71a0e5d79c748d9be1c68fadcdf398e379c241f60e37de229c7d79907143489e2b706f1223e9fd6e1dc2e9f59ef3122246773e87d175e2df5090707d5b9be53bcc5b94e4fc43c8c91a0ca76fbc40ff1f5ba0ee34cc4c67a9a50880a3ca74c847aa4a708fb1a12890d23ea5c5087d548a11f67f0771853c4dbe21d1341c4f88754b8c71a0e33d1341c8387b43b8d527d09f83a8441e021430747d191431d9ba3c4492e13b52ea32783a9de6ff)
(k 9 15 0x195132064bbfc3e4e937d22ab11b43d278388b658910738dc1dce212732127f10987a3a8b24e1851648d073992381a45d243c7d9d27c87dc8cf984a26916fa8446c2ac47d363a89b7c44dbe44e370773848ccf2330739cdc96c6c43d2d43956106df25c8b21e4b64e739b8919a66f8dc75d20733d99f1b0e70723e8ca3a45865919339ce4e2669599c8b8788c9cd078d90f81ba5fea908fbce6e256f73ce8a788f928e1a1cc8790679b7c86bdc1d255419e6a3508f90cf8d8977389b29c9733de7191e64f5e23cd9e5352d1569bcf5f31f05f7892e14ea8a65f30d26ea2a1a29ca0a32835150d7b91923f4579c1c9690233c918cf3d46483cb4e647c3cd1fb0cb433e3e87cf5e220ca7073a8a5a6997c9715943e5a69c1e1ae94888311ba6c0c3a65a38d078d9cc8d92d4fdd27f1c68390733de63e4cf41d223c48fb8c9b06f1cc6a91a689b9c73f19e38e0f2d74a8c26ef3196f12e883099afc83398ab23d0f370a743bc5d2a98e887c343c4df808f10ca39c9c458e6df79d143c61e7991d43cf33fa84558a1cf5e271aa4399c6458df50a6c74846c7cd14e640dc67f0e671a5d323cc45cdc33de71b27e8fb8d527d0fa20d0a1fc399c67d2467c9c71f1f30d4c839c9c799e30f19e7cc0c58cfe41ce71b1e678b7d424643c67e4dce399c753512e8684bcfde29da0e69cb5d2918984194f1b3dcf31463e50a4889153c7c3e4f733de72b1f279c4c48c48b3d56e92068da2e1fc732463e3de4626c13c7f44cf6919f83992289c7cf77cb8e12b7)))))
(br 134
(br 88
(k 8 16 0xba12b3fa4e83428a6a14e3071ee73c943ed0f7bb2c194754964ee919e21ecf7492734e0e33d96ff1d2478f7444e90fe34e8b07598106224de0e850d39bba57eeb2262fd0b146749fcd3418bf6587b888d15ceb32fca10e7388cf7f83897f071a65fc45d61fe93bdd97553a83ed1e3ed9e1a6eb5fa0c598cbb2c3c698e73fc38baeaa9f429f4598b343d9643cfb47845dfe8310f3fd069907159842b4d07071f64961e8f4b8419668528c1c5661a70741a5c419fc758eb3f8f93ae6a10f83c251a8f739070fe3e91b43d1ef91ce93a225160e2062368a42c1e6eeb5fb0c658971ee7db3c4bbacca49ca14b473a1ef79283eeaa990f9928e28f10f3edeecb3aabc3c99639cf91ce69859c25318792d43d9ef792843d0384b9c468fb3acf7aac4467ba4748cf19f0f7bb2cea9b)
(br 89
(k 9 16 0x494af1f673b0c619d6849099289b30d2588841d42e91d237d0f49dce4dce743c9b285d615f272ac579867f1466fa6de3258ea044454521e37d943e986850f73c58657c947b9f655938eb1d685496163c4f710f7b865122710de3d955f6276910894f8f65578abc7d84bc3d2d7b823c7187a448b8af9391b8783dabc9f7b955e2c317e0ab2546cdf878879be9113e27ca78d893a7dbe5578bae6a991824c8991332734cca4240de6f99e8327e4e4d9a74542873c749f1be5f9325593e859a6264ab24e69a7caaeb1ce7b8bf8589739cbf27c9993b0c19d02678554ca1669abc788ab3c87b946021e455944ce9b928c137c21ef739cc63ecf143d9e7b0f248a4c26cf24889160aac24c9f5786098d861296fa4c9f489748d9826f9560836faac215d69f398df24c7b4d9446195e27cdf2fc20d7ec307b78abcaa1be7914e5f8636f9943d9065548a666af923a4a5d67b8917c8d34243a63a9110188884c95f2af092b7ce98e873a6f1d88a6cf2061d15f727216eb0e734dee4250737dd7290515cef7578fb3dd3641d0b39cd375c444a6ca30ceb1ce69c9d09928fb13242c9c37ca29b10ad3a2be4388e743c38b7e120e738b7d222bd1132c5793627d22df7d834e4e910e2af1be38a6c25d96c37b873a1e8f26484b7dd735b4848ba48491137e02e724e49e6a49c4894784b7e5288bec1cedf32c37ccb7d9cf090971f67f65b0e5207173abe22f721e8da0e0e3077490124eab1277391f559c5be39ce90ff0721e83b7e524a5351cf0b4c91f41d2720e7b8e2d308f9c69693a8ae788baeaa1d661a14e90eb3f8f73ed369a8928ba42c9c92a6df2df1f62bd357bb2d4275)
(k 9 16 0x3c64a8112e7d9e23dc2a8cafb05598bc66a991ee12f294446f92e1433967cd5f648d0b2633521e9390f49d2e42c592b27167c75e2751f671822be481518f1155195ce4d5e2e31e24b9114d4cafb4c8eb3c4f91e20cb354ba643e5a6508eb3e5e24b9d51e26af11e226a757ba5d96020d0188a6a979690769bdc4c9424451a1ef1123b0769bac25240e3b252150241c9ca8c3ddc7111ee8d91175cd51a3dceb404914cb9c39c49697178e83acab354cbc4939a607f51914999a893a5c8db9c47b4cf19290942be54ec30f9698f97d8fb4f850bad9e11b4549493cd426e22fb09f619d61226f0ee9f93b4dee3eca2a6aff13e40c8326d9e23a46a6dbeeb06508d4d8653b8e3357f8419cc93a1e9b67849d22439d6830551c66a92a6dbef955b043c5862350b758f11e32724b0b578eb0fe53937091d2425d725186428853fa16991fe7d8c3494cb8384dc3c42d42e9142df10b34e4b07759d6523a4eb3c4839d237ca17582adbeeb78c946f869a4e6fb05d674a3433de20c31dccf50c95d625c43d36cf658f113626d56eb6f821e9b78b3c4193778bac69a4f07749d63a44c49c8d24e81d55fee924683b9c9288d1552b0469a74542a7d1d538859a72515f469a74580bae220df91b9c136cb678c34cbc44fa02156df3a880937a5a4ec1089c254edf468df3c46f88dbc435b7caaa70973c5863c4df85abd32eb9a90726edf2361d68d0ab274c8d314b468ab21d432711a6560824d0653c9c9b13651dd648d068094e8d6fd1424e0caa78da443c55e554c844c8346954650489dc7389a858209b9ba02ab1264ca02af1564c91f48d0ea76fcd4699d61d55e3ac0d7272aabd320e64764eeb60855bac23b5350d6393a168706324e4e85abc8fa169b6fc95f2bf)))
(k 0 0 0x0))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [104] [86, 98, 92] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
