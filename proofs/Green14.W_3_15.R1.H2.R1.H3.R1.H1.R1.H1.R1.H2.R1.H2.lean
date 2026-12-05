import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2`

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

def rootR109 : Nat := 0x3004000000000000000000000000
def rootB109 : Nat := 0x2000000000000000000000000000000004800000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val ∈ ([98] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val = 217 ∨ x.val ∈ ([86, 83] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 95
(br 84
(br 126
(br 97
(k 8 13 0x1cb27206e741c3d8913f92e42c50c5dea26c1d4e29703a9235b38a2e0e41c72c3c19e0f03107488674b52edf2b8255f72739c25d3172c3c48a5a45c1ce729122429364192e43c6491d74a5e5a3e47b1313a8989d4e23da5dcaff08b21cbda3887858fe0ea9112a8320e8b11641a7c1f2953f8ce1927cc1ce687b08254993f9171739c3f8e687a5883ca4748bd8ca4494992a13444adce72d048ca271142c6c598714b90111707739ea17a8ecc445c44f5252a09311c4ce64c1c1a6226488720d33016f9050a2672648714222ce3077ca748793311142c6c2cc459074798c3cce2cc91c4c4c94733cc50e2328b1161333d4ad3141c6dce09933a0c3a97a4c9fc46c9d2227cb94fe4a4f944439652889f31b398bd50420d2238a6329227113e4ce8793888ccc1edf23a8aaa82674cc9c88905338674cc3d2ee3)
(br 122
(k 7 11 0x37c46d333ed3e710ca9689f1ee329122e7d9bea110e20268a1e0e21e62116873d8e9284998559c5166fcc5011568db44eb1d11b45e5a19448ccb3194a6494a4612e45ca6168b88bc643ed1759a0f291fe53cfb2171794dc485a46217333ee528bd852242d1d10a3dc65295088dcb448e6e25e5e8b0733392e43ccc8ec5e02c9)
(k 9 16 0x394df21e40dce6fc441d64af908ab9e0622cdf31e164a5370a2c78786f916650fec783a6431c4593b2f87a1641dca40c8b73af4144e6559292f4f9989a237cab13791906c740e7e2ac929f66f932c71ce5a3e4ab2f4c94e9414a47cc3ca09417cc1c99c45ca26c839bc46d064ba64949413445ebee5a46448e3283b2448df6bd445ca34636732223ed7a4fca0c6d32e348c9c47873a4e839634cd1b779d4e61bf073bd9223c739de735e84b9668185ed052583b9441cfa45b9c21eab3a93120f015eba4df4d80e69999c8f37e1e37ce58bc64a090f42d1b98822e6e5d1d5a2e918e4e8c737e168da2f010dfa99ca3951e4c4a134491c053a0a172c94d139c1c49d333988b5590f37d431116fc8c93ccd3a0fa45a1636ef43c741453aa5e220c77ccc41be6238ce3112364eb4532116479bc4b9d4718df22c6f47af44786727e9771a65224444ce22c91318ea22bd0ea50556262a099c8b1063ab1d32f90ea20e8f262c74cb7d3631ce32826f9418bb2437e628ba1638e82bd14f6391b31cea0e6971ed163bc99a832731dc7111112853a4fd236393908933d053771c144ea3654c444759fb1c989a28789745a75be44499cc4a172c7464871aa9420a3252866223cc72748b46c274e3938898d8451766267a0be50f130448f6e388871c14bd3262a08772b8c4b90ebd98889906c71534ace641a26bb1de475d3333788f20c691ca3a69a8aa0e871d2969ca7b8b94123a7ccc425cbb3e6261130f2edc71102ed3371a1e227c8779114ba6283cb5193a871c4471d060a9f088bbd2e5060e7cb24fa3a4e311b779d28981f62a6771d04176837789d71c44283135da06506661f487a1c834e841b1e3620d1396cc53246c8dc748ea37050bb889418ebbda2ff)))
(br 116
(br 94
(k 8 10 0x28305247070979987b8dc04878c7939257d8c78388321621e5198c9606274ab24a4cb1c63a671d80a6c43ce52671dad89b1069923e62838fb26496911729f52eff1fe838aaa1e72c0e4a283073fe3a50450663352632528226e6545c7602475510538ea1e46d07410aa22e3b0182bac48ceb41936262670679bb948ec1446cce2051b8ec1c3ae6e8dc051641c72c0c88a163960656e0f4520e396062028ea2c6785cdc33a5a72bfd2ec3)
(k 9 16 0x4f90ea2c6e1637c8d8651cd71485319bb0ca283be8a73a9b460e45c96ccc758e54b52ec3236d17f8515d699a37552668dda52d808b8a323ac8777c2c8c8619946187d5766f19b884d90edf30d2d908394c72fd6c4593e8bcdc43bbe83072668b8630be75a666f45e8246ceb25a9761bfc4ec87a08619d68b26c7b1868ba5ccb0140c74968fb1027d275361be4593a37e36870e74d8276173346d0f010df4d93f0de45a044eb44a9b7d0f078e8ab24e8d8e547666870e5a69338e9072665d9ec71a6697969d4a69199e8a6957414ce3a41c71a5e5a817f87fb9480a2c3e9122067da691b43a7c394fa41c4bc065a4cd2d46c459a7073fe3a8161c444fd1b688e227c7b4889121e23c8ca0d22870c3496a2a0a7cda0d347956d14043e92729a4ea3b3346d0eff14123b0143bac3ea3a4751622c8927e7d4fb0cba1a240461cdd226d07fc469a7d12280855bfe232d1334deb2266c74dee24cd1b0ffacc9da246d334b6031d3a92d34c9fa5a20da6c727437d069b82f9ecfa911333393349d3a8da5aff2021f49d4d8d31a67d2029d37bac3e92724f39b8bd41a71737c8b1164cda64dd539f9f44b96626edf75a76e221f5346c4d8ec830fa2e97e8237c96a364b0a75380c75030510b4550520b01758816191b30e7a18f0520a83a6cc312e30e0eff20e41dfe1232f20e9f7a8fb09727d1f40c1cff619365a10b9294182bad3a3fc3284f987071335dbfe5b110ff96a4b4118656d037f9412049d07ba8a82c79394175c14fa99))
(br 111
(k 9 13 0xc32271d020d3a878e83d91707244324834ea1e26ef13a6392264bec2cd2218e918c8834dc59c7d078e91b1061c63b1f2b648a3b076193903aa1c9ba6c5ea46730713a24666968919cace2624448b1c96927948873253a21c9163c4df628248cdc6494d48c6c4951d40873a2e5225ce711e579b8e78d82bc3c50b251d4ec4c8e93f23e4a4964226c598c68f2428ea2e6e10c2ca2e52474a0a530f1413fc9d3a10e3dd443dd36370775c142730527488898b9d32274c7262e743cb62653440cb44b60e9d6184c99241502416374d0872a6c99a92582a75d61664b0ea43c4443bbc4090a1ce8b25c8f236872ebae3b01103a684b9c4a196871233134049b8878d98e758e91b18e404d33925a36a364798e711399488b21e361c539273014eb0e0a25a7507b4e65a81a0c91083404e24b69a53444ea72d276730529a1d71340e721c4a892d80d3539a99391c459c1e4f1d4090726b010bb968d125b21829f44191711b47ea70580a7532f5)
(br 131
(br 76
(k 7 11 0x13e5dc0c5dc0446e2622d87152365dc148a84ecb48da5315898bb34dfeef0fa4d90346c338711f53e9d61821d869d09f939f60a3fc40b0c0ca8b61a7444e1e30d034f9f67af9131648bd27682324a09f448992bd8a901282909f44888dce602bd20264a760aeb069a4661c069a9492993830ce2752449f7d89111ebb262c912246d925dc8c818672ec438da7cfa20b012fa82a7d3af5)
(br 61
(k 8 13 0x30c7f9863ac447f9864e5eb05324779d627c757a8fb1eac3648fb30c61bd446d87257c873c4cc3176ff25aa693d4b4e23ecc39cbd46191b92bae0a6d0f99e849da61cab5344e74d176939058d9a73d7f91b19251636f961892986c9038cf4d240541b6c15d65d1f6071969d5ea3d59213d4b626ef24e5d9a6ff888389d48d92393a7c8db2488a4ae57c91324b27226e712d2373d38bd42e929484e2324bb92bae0a7d1ca759163962e445a250c7fd6c42a23135a81d5a68dbd480bac1c4eaf9618873ad17344494888e2ff43ad43e5a675a36c31e91144c949fe8d9c43269a42a22ef1de75c94fa10e22d8689c6c618c34964ef912746d0eef125439137fb94143132a2714960a44c47c95ca30c5053f82847c950f5380bacbb1d113729de1a72530c415022830132a2dd6bd)
(k 9 14 0x812f43e8ff6185a9cc324e67d0c97ab0d0297075404e57a85ac75057590506982bac408eaf5069338eaf9618c30e53289182bad7a8b091298fb22c91818fb1f48b16a414faff244e611f8da044b65282a2c93a1e819124b92941516f961a7c5d9a6618b33f8f93d49ebae5222c4588b2988b3ad8625252e3a8b69d6c599fd02187113e47c9b4829f24c62a5d0adb0cd14949a34cbb1d398d311d3e5a6631ca8e9a24f52d7d9cdfe8729a3e87d96a9f186757a861c0c34dfeef069d05fee58892518675c5488b943ec8db0e52f56489b0a0b95d68b136c907545b0c5da362cc5a9cc8b15b88b4dde34c6196b1b49dea2d461ce445dc5211a645d05017592522c9d08b9c8e7372831b3fdca871de2368b91a0640c8d976ef16af524ae53989bc6d869f8e9173ecc32029d1d67d840c94fb72a6c282eb72a2d7a851ea495d6495ca888808fa92bae0a11d69c95f21ca7a9f27340d3e23aeb0638ea0b131d63ad1d8088ebacf989d04899ca2ece575c947a84663b1372c5d0211d72bac4b51b7a91372c5c44df220a691ca394df1d1f5d7256488e92522e267fb957a8f)))
(br 136
(k 8 13 0x39c4ebe41f49d8fa32394e3819f277c9c24681847a1e67017390f405f21ec2370142a1ddf1d023d7a8925c21c7b99a2f01728b30b399c0444c0dce12f3f7789734c63b9df639431d0e4ca7434cc93ea073d0fa9296b1d7cc4c44c8bc05ca49c4acf71b4048c93226517037389d38df646c53636e729b271c646ce33e86538e7a20d2b23e9f26b0f4053a997cb0c26d7a4f47d2031d2f62a10e41c6c77cb419d3654d0b1c6e7439061747d4fc544050e4e8fa4ad0f11343aee7af90e3418a29ac714392216133b8cfa974c826e7390f3345dca891413e90343c43aec80b4d32f90719f5024ca5d1e34ca89a73346c4a91b49c71ccd0e61d344cd4f45e632d26644d195a897619a31d0833bd131ce3619c325c72d3952e39482a2a7292b45d3353e5ae35d85dbbc4b626e5699f4f6ff)
(k 9 14 0x23a80b94476061f48710ec789be4878809caf94750520ac91caab9b88e889b95f31f13782c3d0eeb131899d60cee744c26e9f33b8dfe3fdde11330cff5ec547f9872d17a4ebae024f49b13aeb22687a2a7d7c9152cc204ff2f8ff3ed86970979693f4b481cc5927d15525b0b4f832cd6029d7a85ec543ebbc31cfa27481a4e262a0d1d8e7d898d340c3386771883226674ec9d86f920a0d347a1e023e50520a8f3e9054057a5050506b48d0f014ebae4a990e5818a09a3157f875af51d8084f9cac32d4689d5350fa30e7ac91862cea216a819088b80c75ea3941f62705404087639f626f905ec54fa6888a9f5ca7cbfc29a814143d966c929af93e82cd026710530a1cc79988ea0505166c98b9a2f50d1558f9415ce3244d51f30c948e9ca649f50eeb4783262677bfc18689a2b1f739d70508aaf41868264d350575c0451d8e8a91349cc7829311d72520aa2c0430c879adb53a20273bac4dcce21e3e80b0e9af924e0fe4390e2a24e8ba0c875991541464cc421ea693cb4aaa0a4c5933d3e87ca7d011f2674ebd5331b))))))
(br 80
(br 112
(br 111
(k 8 13 0xc34f421c732368fb0d139e9292365b0910230cda46d3723689a175396c0441c25e5b13a98c32352d9b843a4451d0e4f60e8b0da46953899fe37051862364625b0f26e99c04910f6bb828bb25b0185c344b51b49846c3d1b3991323439cb6121ed2311a266973d9771311a3d92d85a4c3da522347b91881234b71767b979ce1aef06d9284bc065a12d269cc4bc0509a289fc954d4f52d1264f59309949330aa3cc9c244c943c8c8092f87a5c95a4b0786bec969373be1a57489cb67224c8d9138ca350d48877c34918f7135d846c5c63a724687b25e5b1325a21d1741d1a13b499874d36c6e02f5)
(br 91
(k 7 11 0x6190710ef95a913226b53e64e3bc43be61e7323644c89c6dea44ce323a72c9c5a9330f7c9fc72a2643486c4e1e1cb1724f137a92d1750d8090d21b0f4b444d33399c70977a5c46525829010db05a688dc1472c1c3960f099e92b43d050c33992f019688124689a666f22646e0a1ce0eb5046ce6592060e80b0c3890a214bb098e849d0f3fc941e5f29905d2163b09109429094bb0e1aeb)
(k 9 14 0x4bc3cf90a639a2626f0b47d86eb0ab7d84bc052d7584798e5d7c83f9764b93349cbb3dbbc1e4bb93be442a4e4050f4b8975dbae1a22687be425cc747c298c661c3e9b010fb9ec243f98e5d901758809952f2d1163e58e3bc93be5760bb8997c80a1e3bcff5d98c7db0d2f0d97a643e4eb92839976f93ae122048918ef93ac7b4588b1d673618b50f99ca2c7c9013e67221ac9939fc49cf62f87f7c86e1163fbe58ebb4c8f5232ff404849138088ca34619b51d7acfc22e1a8088ec050d7ac8c24b01a688b10f0926f018e8a39dc849868786bad0b1b0eb409093991e6393723cc7829ea0971ce0b0f12e0e64b4589761c044bb24729053951627ce55a9194a5f6093a9c0493a369f2464f893be526e592823e0b0f49c49d254ac6d866da688b11b45c044790b1928b0908da2e62f510faea4e1fcc746c8b9cc151a1fe9731c3fe123f8e62658f270e67ac6c424c3488c312f0964bac425263fc4aa4a89c6cf60e289c252547b967a1ca9712e494e7270e53988b30cb540bac2d4e65151608a873fc6c21245d75d646d097c93744c1cc9b2572a3c1870f186ebb1894c3d1649c5aabaeb9fa120e737728a5a2c52d02439267f8d9c42351684839bad864dcc7b885a916ef16a4591961bad0250484873a0badca858e8eb212ef1d6939274bc9425d2a186eb3964a8f11b43d273f9164250f4ba647590f7da6e26509778eb21efb9290f3d492a6eeb61a161b07)))
(br 117
(br 76
(k 7 11 0xbb0f9a288f2ac050512e6497647d1b80bd4648fe4297682a34a993746cff48e622272f0bb25e1765a287f2edea2ed0b2ac4bbfd298486497683d65090fe5da360b2d0ab4287b0f7471372b3f8c34b88d29a8da72f912e45b0e1e25d373fc2ac8ce7414a291b98889a2e72f9808154fee725d770d)
(br 100
(k 7 14 0x153298e622c9d61c050510f0910e738e72024f51d84a1d0b1b07f399311022a64b93942a048f0de7372c74438de9d92847a341ce527b11a1ce3a878487aa1442a3c84a5d87070e68d88121d3a44c4eb0ca29ce5a13d4b4f72921e121fc5d0978598641d133d9b48588761a760adf)
(k 9 15 0x1071074796e6f8bb4e48572c0495976898c19691b41dcb09216899016f92144c9ca5b0b83bd4878df5d9ea3446fa1630e0e6d4b43452510ac3839252d4c35b83da16739e52d6fc34eb291560e7014356e20ee50970a67f5bc364a43425c8586add6a305a241c9711b86adc4892e23669c350a8f618a088784986850e6489161a27347839a2ce20e51650f0930c2ca2d0b070e62449d99877aae1246d0921a9127586b707380a1aa089ba0f0d4588c945a21ccb70e2ab10a41ce68784b051a39c4cca681987010f54050b1b22622c4bb0e02097a9934553964a344c30ba72c94b53d872c94c30974ead4e20a094dcb25034e7239d05ca8b10eb50973ab0d0b07202406660abced2f4fe0701206e59290d20e81b956a3d50161add031d12261a1221c8e87561cdc808eae7928b510246a2c2ec8b4091a8f07525cbb928a9c04914591d5a9ec4b8f6244489bd1ec38383ac950925c4391225c3d9ccea12e5940ad420e7126e83d35258e8c3495098789780a741be66848218e75b4051943586915b88f1ec3da444ea1c458611cd0e5d11d11e559b64a5a9d48088b8e90d0e686a2d2284a3582226872048d13a0e6812a896c4c3fc6deb011214a501b68c31cc3d91b1323701129a38c31ee730dac87b25dea7508f2a91abb0871ed822730d3a89d10e3fc6d0d46a45bf0529a2128d21ce61a261b9e7225c6190f1f1038fa173710335a3e204753fb9e4a4f4808bb86d1426e7368c7509113939ce1b475479163450946aac203454251a4053a2130f869254e434e4b2724e4966e8fa26738ea1d8244c1fc972760272c948e9ca0ff1387c2429b0d8785d2063a72ad410e9d25e3a8784392e9d80b0d6ef9)))
(br 122
(br 131
(k 9 17 0x3e4969161fe4e6fa06698bb4b4fd10b1d3290337d2739ca45d893c752169bfc22f1d42b1c949239689f9088b45c4fda6c38eb5493a46908fd9491b485291871daa91d23693a3b5519222c877ca3b4b10e458ff239891b23b4b54c49eab0334d2313e49b0e7a29a7eca5217d85da3a6512e459be69b544fb1c4f642ff23a84a723547594a446a9163552e122d56f8813fc8eb55a6872425a9be27af9849cc4851d4b92129a9eca49da471d819be21c4a5214b9d5a6c3ad9c41aa7912e4d9d4872066f9bc6f8c9429ccb208b4f99249e3ad511a3ca644d90e21d2e85358244e625a72a052eb70df4887920640cd3619be754b89145b5490903434b1bf469cf43448669c9e5222cb530e3a851034f9921e576992f88b09937d264597c871a66fb0c8e8b530e5237c72a3ad31866f8f6e21864cb4e5e48529819ac48499ae8d31cd6a6f89122c8724e2e4b521475875b38cdc4693a4e5fa3547c93246aece52124b8735db267a06fce4eb29177050754b8735db24d5968851414593755e2ec706aa6e87ae88d10ac3346e21867135642d32a60754b97645dc66e45d8e485ab3f10a619a31b0c32d6ab038ec4c5d89722e4613240a5c5da2e264743fc6c6fa344b9413fc9d261171d24ebb698689bf291a21c48546c743d926c9129459bed54893f46c21899355272703d9d6526ab7c9c8d18eb4d0e2964294b6a8df4110a7cad496a527c88d9ee3ad111a4a59309075948916ab7ce6ef12381845cc6364e4c9243052720a6c38dd34da10337e3e8b88bcc6374d4684e586f9040c97afb0d1790b5437e73054e8d57e834cbb37c9946d045db2446cbb226df46c165a0baa0a2c4693789a071708fa6e736992e81b0e3b01)
(br 124
(k 6 8 0x22cd321a972126889d4dd86404bb07f43a345dc35331b13a44c4ec0c5ac6ce61ca80c0cfe44c395023fc0d2eb711613ed3139459871b868a09f67f20628a878da2d1a2268da2c818878db0d3ad5)
(k 9 16 0x22c9f05761a3c22c8f64bf44d848a2c4e6269b46863cd5170c73aca45d9230549986df1224d93e6f8feb729a7e881add1a6488587f9788b8c94d66e8b2ec7f8da64244469fe06b71fa50532df117236df488436730b4591b45cfed52fcc49ea3a3266e77a021fcd3045d9280a2c7f2ecbf1b4c8c33448b87f7d9872910e21d164248b46c8d89f30d166d23aa0b950ac908b1fcbb8688b2eda2997e82764e8d9cc8d9fcd311b23727399a61f72745cfe4dc8da07174597daa26e9b212688245a3372131f81913939cc40eb68988bc0e027f5b844d6e7f0ea1cc8b4688b6aa441cd1abb6fc8c21c404916ac5c08622b550f3f458ef10b1727248d3f42a1c5b85f8b92338d13439fc3fcef438ef5b9ce36354779dc8d93f6aa1da61dd1722efd5d8931cb231fa6abec43b8cef1395b9fa4c9ab131aa212877e96e7313221a89bedaad3132324997eaee4e4351721b1b21aef44c8287346889c35aa911052f91777a26bb099b562e27296a7f058dc05be7b1096189f0bac98690b12338c8eb0e2e38c3ab0e164e51d89cfc859c625a7589c9c949322449f82840c5e3b035b8d10e23d86d10b0d61ca40eb2986a64618e67f88b25309368750da8b1de89c261a44c47c5dcac97e886b0cfb1f630e0618697cb6273920a9102ea4d0326ec38b84ea5b0589c05be05d81c744bd2d3a90a2ec3430e162de2e2e9fa1fec30c945987178ed6c2453185896b262e1357fb0c114c3a8a63178e861c7481a7e42711216184ce530d266619bf194860622c64a649f89c9965a69b0e1626661c74912069fb262f371338589945c97cccdf86bbc22c0f66681b0e3a24291b0cdf07961c5d3a7ec05aa97)))
(br 97
(k 9 14 0x515314252f0d44c2c8da4ac1c9489722e1a9921e41d1348c144b8da212978089d8984991e6d8392341c48875a287725e949b6129786b242c92a48d3186931808459ee2643448a8a59256989414c5229583b5421a976a88790d4bb55f62368ea0a24e7b6a9cc8b1134766626486a16d50b31d93931475190916aa561e977eb8c41d1e3f503083b25fa41e0b1b3989920e48c144ca0f01086c8d92fd4584588b94b2486a0e4c90764bf447d134349cc1d230528a21ac998848c14fd24a9d83c05bee710e2dc4991e9d8192710243adc2364c61e876a90f5b89bc048088764c6c5b90f0f47a74e640d2705121d3a405331b0ee43bf421e874eb544c8f61aa474e329264399d5262751e474790b2731aa9d43c1da646d0f23646d0f40dab370c98db9c4e63a1026aa7e7e516361ab31474958784ec748f0c65d27694b544fa6607074590d23c42e4e406064750387adc4364e8184ecc61ed52561e49d12b099384e91f1387bf4434fd21e93a5438927039887140e3a1ec9f21a34dfa754043d8bb1da287128b250ba9584c1d2ef9)
(br 77
(k 9 14 0x1331cc306da5f1aa64c94648c992c146090e11ac16392f130c718f3f41d1a434c74c993091258595342e6222691226758290f24e94c35134c90742c25e171321b09648436161660f2727296a6297a0b136abf4246d51ab05246fd1aa828fb7e9ce4e202991f682a02d50fb3a891bedaa2470d4cbf58e4948ca1afd123050a1aa66d264d57ecc44e60209d83ce60b136f8fd44d311169f2527e889c35aa82a444588b4c9316f9fac91fa5b4435135792a0f1d03fa66622af258ec0606e71071fe818ffa0b051a12e23e0e41d255b983030defd8e87d91d81c1c2127b918839cc977f85590e851ee3afd64b94354c17f8318da3ac960e4dce713f0720e3f43db0626979f884c1c7ec4c459f6d50e589a3a083a34e69f84b043aa658e226fd03cc358e4360e22c7f7ea644090939adc4e6261fc6d848798eb061e44d2521afd2649192610e55964e589b04d501e64a876087f4cb1c608f61ee26972261b64a7e89f3956e4944ebedaa1ece50fb41d1a9f609ce4e0aad51330923a908c13564eff1324e52760c3c7e88d609010e6756a8611fa754cc4c35502469013d83cc9c60a5c479850e23b253a8611d533076990719292c9c474f23ecd14251d46b044689f1d5fa9911d4260e1d4e58991d8084ec04e50f2204aa34cea4ec764a8f11a369024051d3c8814b9093949f39ade06f9)
(br 72
(k 9 13 0xdf0e3378e727c7b305f66f830576819bdfefd2027796e206e57e85bbbc77bf483982819197eb962e0735bbf5a31d1be0df3989324e734ea3ae7608ff233272262de12e3232848931ee26df7e883839c9d1d60b9c60bec719f668bf43062639d13869fadf3ac144267e426464e43963a851ca829c60e1a23be12735b90d1f64e6270520a77c25be1f677c241396f9fee780837ca30d05769c25df351ce1170372c74474939fe89c653973c15828d103729ce77872c5cfb11d428e24750d77c260e3bc3693b0509d44d097d9df0d6f8399c4394e67b27e4eb7c1bdde41dcb1d21a37a0629bfc24cda86891a1c49c5dca24c7b77c244b8de4990e1bc87458829b4f7137eb244b81ce269d13b1d7392711b137d837e6b1307328a7445e060e64bccddf1d809171166fb9c304de1ac49d334b9a67b8b91345860c4dbeef123252c1a492a4a523305de0c1a4c9d2d7fa26fb86893a7c7b2268711318241d13a09ce4e819bc34d0e44cd33dc5c839c61cdde2728789a2c4b8f61c4ef256523bc95a08c145d0ba4a26fb0f64350749891ce4439263dd045c4df3189b7dfad5)
(br 67
(k 9 15 0xef1cf0521af90d17cbf4355de829414c4d57e89aaaea3ce4fd1397e8a9ce61a9e9547e96b317cc3c48c7b6f9f682891a8245b7dfa11b6a9cc8b25df2c90c9355fa4cc60a62df7392141c459a61bcfb4ea1b3920a86c6df3010fd64907494c124afd7cb941c685608f91cac1638869fa729e4485f261107435f272c9c809ca856983d893bedf2d526668bf4404e569838b964f071f2434d120a86ccd3e808f972b04e613f0d3950524e90a1af9071c353238e2e21b274b5f6d524e969cb070c927d323e5a2fd4bbfc6f837e1eef6086fbecef1829f404e5a09350e3779fb411bf011c69f4c87eb8c9f828699c68b1c69723649e0e46d277e9cc8689d26251c60d2e6b0d8d8a3a629ec360e227272c669ca486a8298c8dfb0f20e9285bc8dfae57c83bcf67cc6c3f92e2153b070f6283237292748df2fd0fda091a0859ac4c7ec8cf6df64c244b897609091aa8b7e83894142c1c6392e2d4e646b048c8c7928de26eadc1c45c4d92fd7292740493bf46a8857e90540582c71331cafd42a2c12599a26c182933809237e8b54960e737383895349cd342c1c3990f4cd094badc37916d50de12ed5459a2fd778c724ad31cc849a2459255a8d3478d34244b8e68b38c1c24671c9cfe43d1b3992344ce34badc2b7073be121945d4587316e9749da2fd0e238c7322c5a9a2792e82f9fc46d07849cc1ccba8b4691320e1ce3693c9424a83c9ce6d13ab05f31d)
(k 9 13 0xf911d4148ebe56a0bb1d688d3214969c5f70718e939053266611b3dbe5a2fd05da026d4988da3a932e8512ac369354351d2ea4df20d18da42f94152d3f4808f9226e527d6a49d3724ee768c74ea1ca80cd52d17680a6b051a2a091b485f3454c43966649d3724e99b9da31d46b048291d7ea5a938c131c82a02e713186a5e6643c5645586a0b2720b2d7db541edbe182931be5d9ec9f2888f0973693ab70b62dd3afd1268e97623d3ec111e20a6d1ca9d499c4839078e8fd27707878c749c9ea4e49e77075d84152e7b23c3f52594a7623e0a714f90f24e87a5d6e5d7c8729deb737c2bf1b77b0460a0f1d16e3960e176ef60877a033b6fd050505d13d4767671838715b8511c50721a7d9038f9de4ee0e9f24e23b3b83aed82f94680f6ef4b84bc4df2fd2461ed2edf1fe97a821ec8f7c847a4c9f13e47a3676226ef94c1d9309))))))))
(br 85
(br 117
(br 76
(k 8 15 0x1766f20c7f20246d2549e0a4bcff0d289c1497da489a1f531eb27969274e87f26c9ba8e7f9a49b8bb93be61a47d1322684a027aa0a4150996a1a691354268e5f10f9090d21b1f60a6d1a67048d438aa2e3e4bcfe10d40666c112746d235068e979fcbe1d309405053d440582415013fcb447d47608ff0d20680a74d277236236264de1a3d4a3c35053a822e274756c0c6891c6267f8788d10d34a2c9d214899fe02b71fe7ca0a0ff39206bb86886c0d130fe9b226869a602e7)
(k 9 13 0x4047f88d809847a8bd1c2a0a349bc76028b113a088ea35c22f4c91c29520289a368f09115225164048b1c3094292f3e4e711f70a1494a0a979f2bb1137c8bb828829f33723a72b9e068992a3c848929094b65e61808097138ea1e8b448808e244cff091ea43dde4853189821ce6020d3013b8e28b4690321b3320b4142440c948190592842c4e130f21a2064ae50baa68e2204719291d212bd21341429331372581c053ab70ff4163a092b960250612855e849606346121a492a5b2f0d34180af43461221454d5d34879409ce0242533345ff1d1fe4261e81c153a4044d6068288fa1c98a3b3723ab780a2c3f90f26aa0b94c22871d38848cfe39d1c91ade03091350e71d849fe81b451ae91011fe8121280a1a698e88ec25c2474e14d884a1ae105d9ea1b051166885d84c751210124a80c24d31d2121a2518e86580be43fd378e8ff808838192593c153a0ea44d770508fd64699ac0443486a3b1f7c899cdd138287312f9a9a45ba268fd741a66a8ecce0220272a3b330cf1f81a2c1ce3a8184ddff1d868731c469039ccdfe8da5f1d8088f8bb4e6273528b0d08fb9c48ebb372791347eae1cdff1d7cb443e63e87889c3d1dab90f4044d6368323e4be266723e19c7797aee8e26b015bc251ac1))
(br 112
(k 8 12 0x11b46c248da1e7c9128b1133fd12bb091c3c45612ef1ca8a91584bfc44bee2248cf520221d1584916ef3fe368508b3bd12b713749ca48e2396f2c7898e321e5dc4e1210f2ee1a8521e4bd1b106398775dc9e128d77882a126d17631cbb27e670d12f0619ba7d0986a14828bb13733cc549868999c66710ebb84a35fe038a268fa34cf330ee29a9b12da48e221b5789a34cf0f0854f838e5e7f13e729cd1b277db044350a2264348aa35c6435f6435f2c1338ef1f23045f11af93b96f0f25e3261a227157a92f7d89593497a35f3273f8c13e43ecf9879dc779f2b74589691a3049797e1a4cce37f9ea0ca3cc343fa35f32702fc5489b05fe44c23627277c99d7625f0d0a1aae97aee1a0ff2f46c4c4351246e2a7c8a4c351360bfd8e99)
(br 122
(k 8 12 0x1f3091377cb4491a143f87f84903688f90d30345adc8191b40e468aba42ee2e404731fcbb0e28b919272ecfb0e28b7cb5445daa3f4e91cab72021fc5b9cca2d59187e9ab2722e68c6d664248b08b80b55f29d1172f82dd41419932320af91fa4bd93159384053af927211b178a87cc9c44e5e7cc54fe5f8d88691b3745c8b9fc3f88b96e979fcbf230ce234648ff2f2fc542027f469014ebe60624ef926e1fc799397d7699)
(br 77
(k 8 11 0xd52dc849f68509c9cb137c88d11ae57db04304997c9ce1f29935472b05f67f2220c285166677e89d213015b9253ed8209d68bf49913926489a34cec1212425134693ab77c8872dc21434a75662668d6099dd30f099354235cac193898bf5113a4444fb3a51ac10d14251a182fb3453af9338475a284a3484a744251a4eba4204218e68d99b956e3ec68a74728857d9a2405327f73c0c0f234a547da15fa22280bedaa40c84c8c84c547da25d210d46bfce91d27cc943e53a21f1310333ba51b090d54490a495134083e68a84d251346bed821fb310cf150fe469317eba424f0d226fd3c9013fbe532c7)
(br 127
(k 8 12 0x13b11222a09a2fd11d749417eb1c264e9818e96388923446a5a225fa995dcc4275fa21f0313e41a02c718e33a7a4f54119dfabb4cbe47c9d246d0a3a58e3e48510b110d27c88f44bf4e95da1c424fb226224cc7cc2444838be53ad17e8344e289749cc4cc4c91ee33393521a7ecc48fa1a9f11ae52271d8191321489a2438a268d09d21602936384fc747ea3a73a249911e44ce31c4ce8d5d93344ce31097199c0c28d274539990149a26c708549a26235c6bb4389f176728ea3463a891ce4fa0239e3a202872260a435054750223a8da1c817ca7488a0274863c45ca4ad2d2af332c7277d888a3b272af0309d9aa8a25689b9e3b1b6892b47501236ef1768ea56f984a34e6c1)
(k 9 13 0x10144408328a74952264efd2024051ab70952261e44c9d2564e0fd93a5447c89cbd8e4845d9c64e8d21e4ad0f3887193a75aa47c41c9c8f98e44e4e8d60844c4c7112b43e268d5bbe44491f0d22dd130f4e881c7c919130f46ba4749828d8c1a388d89793eb388a144e91ac1939011f30f23a87a356eef063917396083062f111aa306223058ee780845c3dde1018ab55f62ecc71aa63a546a8a26087344a74a0a22857e8d523c7e8d53f5769516e31cbb22ce5888298e28b6a8710bb93b45828d16e225aa195829d7c90f10b1b0a1c7c8ac4d821124ea04d1236879158bb05d3051131d28889d23583337388a88b42c6ddf011664e83062e6f1ded144bf45b9821829d9292709d60a227ec3da2f98e83053a4a91d4454144c3c8d880c5ce3223137eb9449dfa43daafb07321ebb4493a099c051663c5c60a470f46ba43051b31c4a8444cf4346d1abb8f8b709523576d53045bb964e2471f3ec4c535505aa7ec4e1ef90fd3064e3f4e911ac111ab787860a151511ab709f166c942983278dbbe1287))))))
(br 89
(br 78
(br 117
(k 8 14 0x10541c93b7c23c80b7e0a691016f90d212809fe76164e5436520d3290978994d8798c869ca46e0230c7d5361e517c89287130656809225110f49cfe449760ab72161a491869ea1296fc1c37cf25ac34429d2f516e4b90a29647c73a0a5b4d25e52d2d3fcedbf018e879203412562d63a43d1d93b05f221eb73a492c1c9703bad46f609255b86f74c9c488a9c6d0f24f1d74892c4d1b20292a270f24b27a0b7e0a81202141849ca506028583882a026f2022264a42c256e404839bd09345d21fc475df0d141289a248c243891d40923056faf41257c90b7a8c1828552461a6793873b7d1e20c828df86a4497a6a435f237e0b0f12d4161b013b90521ef942c4be1e80b0d2e99)
(br 97
(k 8 11 0x226b77c8729c46f1ca5d7e8fb41ce7270e54056e1746a96ef993a2e3e48510520c9f7cc9cce1274fbe449d377c9fa82b8ce71b2224bd277e9111fabd7285b9fc41939338b73f8f43e90606389a02b73f93c51cce2560e47c40d25374056e737cc3c6a84cc3dfa2f5ca1073887119daa2056e07db88e342e8a674cc9c7e9016a8711f4795b92a226b73fc3df20fa41a642034197a0e817aa5c418718e91349d33489112049913240ce488cce0241438a0e0f32f45e02d5107988e248af419e2622e838687980a65fa1073123a81041a648189a368bc05eadf)
(k 9 15 0xfb39437dcf0506faddaa20d0f4cbf48d8672dc978781c60a932dc418ce37a664ef91de72a0a43c9720a60c9df238cf921efb6a852d1387a4e4bbe4ef5b90520b270e21c60a38cfb6aa5d3e13eef04f49e1e13f2727b0f4bbe5324448f11ef91d27d8e993b5477847945f32921e93c14809de202fd276e96a8a4a62a0c3c6092352ce3297c8608e2f93a60ab71de2dcd5878ef1f677944d16f8df1aa68c9cde10a6a847cb5d30134af4e7090e98785baf4992024097b1da58d1133139c894c2484c143a4ef41612b72f48ea04e6414749f63a60a9f20a4448bc15d2812f47eadc5ba0e1053bba5a60e741c34749de9f33a664e1018e91d0fb38c9c38c4e0a93109445de7d9fabd0ef939018e9131ce20dd32782a04738d61070d3387e8fb47e0b273ba65be910429a60e3a4f93564e06982a3a6ac1ce76f86f25c7c8f934c3c09998e263cb5602226892460adf5b83eda687851414d52de4ef924a80ba43a60a415f64151d80b7d0212534c04e724a20602e90ce19d0afb5ea6c7c880c6c80b7c42a7c405beb734820adf809a5aa47449e82b720e8b92782ba4939132831d24f053e893c15f68bb54419016a841ba4d510196d060a20cef1aa41cb79cc4c6ac063adf408293273bcfa9f1be46cdf93a0c37d1e3bc044164e0ef27698671dd2f0ee696fa4532f5)))
(br 76
(br 75
(k 9 16 0x84af485a5f2d0794b6170d0f24b5023f5c649d176a87ca1a3e62685c9c859ab17a293d4b44f52d40ca47eb541e4a3cb4ea4f9930d97bd4849ea2726759c759eab743e167c87cd149693d4b68af54082e90a671f2790f9a2a042de16305097c9961a24e6710f7ec25c61c674c3d171254b61efb1257cc1c1ac65938a7a1a4d1962ef56aa1c54d2f1eb0b969134a5fa1dc5f1825b2f5020972f1ea41d2f75c2d1e10f48e122164593bf5c6222653043b8d69f0f23d4eb969830b077a16653383c93596bd43a8f24552d40bbcbe292f53bcd72f86a4420e80c548f22a85b8c4bdea7d913455f33d2e81e617330f9abc9c3cc540be791e8c90be79978c91e68a2230b0912fcbe5a7512f25e60c2c93a12f9a3893be52f5d9961ae11f2478e9405aa42d33869174ddc621e672027e9e43d4cb2d10d21ed538c9a38d1737c52dfb0f32c243a4f93f51e1f27ecc474a03096a8989c2670e13acb445cee32c261a3f5c63db88f51eb3d1aa3ec6abd49b2d1f675af445e526a9c6fdad84b0ca4326621e4b4cc4b6c294bae162f537434749ead52199c3c875c2cce1c4811e6024b4fd434ea10c4269675c2c96631fa9b9020ea64bd61a3ec4ce2ef56a97e5e133869d47d9ea7ecfc2670d3f62651e0e4fe16671ea7ca025e88bd2dfa790792049a3d4fd217011019a9c30d3a8fb3f4f532cb44350a0fb3ae5e4062e771e49a2448ba0ccb09a2b0c37d2f22e85a0dea1f3098994b425de1fa88a16ef18221be66e3e4f51077c896b85f6216677ad847a8f93d4962dd2d023ac8b8838590989bd44261ef947819e8af921efb0c11c5f709117a09071a693c2d179890790bd5aa10f88bed0524efd06793be48b9def513d4c4be3f53d388f99286b19c5b77c25c67d)
(br 93
(k 8 12 0x3547ebbc7191b38ddf0904fa1aef1264fbf64e1d28f839051c6fd1de8293f0d73a4451e264ec3ec4e3e214931fa869ec19e3686a0c34636719aa7d9390d38d1b106d506930a3e2e1ec779f4486268f83bd443411c9f8dbd486be64e1370f72d86bbc8688f20c7b8dbd62e1278dbd4aba369790d93be44f52d8d909719470df3786bbccee106739e5a0fa674089ba4e6710137caa48b9e1a3e50d20a12e17371299682599e5e25a6785c1d1eeb20a8391e40446e3ef97087923e6738dea20aeb1216abd4fa12733be48d8673ebd67a20e41e12e910b21687d4e0244d27829454a60eeb1074789ad16366abd65a12585892c1dceeb13b0f6e341e8af52d2424ca5a87a9c32739cce20f711c2c114b93a0f453cbe61a1943da36e344c85a3683a2ef51298d87cc34d538e4e14133be60e8bc25fa87)
(k 9 15 0x7acd47ecbc25a4d7ace4778e938e8a30d1397c5413596a0b0d2927d7a8e37790938dfb271de7c8f9619393bdc21c3151c3274e5eab5061bf5d244c3f6ab097787ed55ea851094298624c9f3a446cee47b8d223e41e61a2a64fc347eb8d23270305514c50f0d9a8869fa871f4b57cc4c7e9f2c321a7ea5a3f50d48aba13e305f30d354a390ee39384fc34d510d94a6ae342c24cf0f0f541433c54c1202854091e11b98a52828e18aa4484a14fa4a49cc6c812664be3e594e10eb3985a3c8093949e0ac125249c7721e36b596846e0f15425012457a0e7b099d2134473c0419d0243d3749d0720e3ab9e62b5105348797c877809354a50523e93be443c2d062164160295d74535058592b47df3390d28590f10232ce468cadf32733b04338654390b478ee4d54d8da0e4d493d9449e675310e24e675bc2d829186bac7da12355fa8683ac9ba3c34ea186fd21a6ac24a090d68bd50612f7ea6c86b0ceb1358da1a6ac261e1d70d808808a3c3480884d1e1ad533a6c435f6e120241d1382847a52829a61aeb6092d3ed05106f506744df66190539dd67ac356a4f43468242652fd20a3ed055ea041cf053d4fa5e889ccdfa8f05f4d875358a399ce7418b739c93328e74791b3043d9ce19e5e794169a0f63b9446092f338ee65135348f617c67979e460c16670d48b7c8486a9f626778416732d7591511b80bd48a9ea23df22128a90f93be4f56a9f475af4479aa23c94b550e43d36fd3c8873d53d1de759eb2d5a86ac2442e2a84a02eb1024a5a280bd50a0a99150b438f53bcb442d0efd20a1dca0a0a7d7aa0443d078492d415d644d1f7aa3d22d3)))
(br 74
(k 9 18 0x17a6abf487be4df0c1355f62f4d57e9113f43cb54354fa7e87986b05f221adf2221831737e1aef10d6f87541582fb129399c60e7438f67310e3db8d7afd48c9c30448a02df7382f502123052f61adf1bed57d86faf49392703e96502bb37cd596a37112226a8d5608c137d230d778871d5050e66faf44383aa6dbed57e8fb222608c17d8c15ac341bd0efd22a87860a041cc6760b564e21c591ab1f8d9f5f31327a0e6ef38e5a37e0a4f50d1555050543bf5f240486c6c8d8739489186c1c9e87396c45920aba8287878879393b415befb06186be41c47994a0a8b8891c4a09850efd6a89110d48bec21e36282fd444a3b7ce6ef5ec2441c354fd43a0f0f1f67c8917ec9ce6084c3daafb1aa8b85e8bd88b8e4efd10e87871bf487992d593be4fe2aed521efd1923f622e51fa47879425aaf94b90120a1228f25a48c357a1d4809c4a0a02796abf5bec30c32d51749cfe1df1b49ce622e92c550907f1f667408e51f31f24a395f27139c9c1ed6a125439ec86be4fe3e4425de435f27b39c6e0e1077cc6d1e20e434e71b06771a7a86c9c49d1b7c89f8489f86bbc27d2e1cc9eb8c489261cd3f0d93bed82425011013cc340cf454092786bedbee10c34090b4050e21242a1c405f2828b0c2496c05920f2f912f054089770c951e1030510280b2464a6280af4aaa0a4b91ee120a70ad46497b090e64252e3250a05d8ab24e11230547b0e0e1230521286a0a85b8486be486886ad5f21bcb582a05821094050d61b848092224a86a5b5325ae740c1486897da52d8489182af5beeb)
(br 75
(k 9 15 0x4750183b0c30daa6fbec3e88eb7dc2ef0d13387d5b896c1d056fbac8e9363e91d354779f4425d27da6c8690d8487d42616eb079425d60c2df395fa7db0d7a851be10ef9608754283ace3070e1779294748ec3505758670cf1d7ab7c7ca3a4f50b3ec4764ef970b0502b510f3bd7a2f4ef1f22dce63e51e3bcf940c4cfa21aef0e63251186bf45b9457ebe40eb37838d17e90f41df21aa7d2d5df1d0712ddf25e8e921e83be4fb6ac250e20a6ab7c204d585ba486a0e1d50b92be4fb0752f5fa23cb77cc4d3621c82877a4a7d7cadc7ca0a2d4df8e9a6811095b909345d243505425bebd7588ea13171aa3a97a8e8e30721a929928ea124350982bac1c5d249471425aafb028a0b2743d6e49d0f6a90f4254583be586187371d68f2262131d75884c75deb709f7db042131d83909779f6df70a24609263053e1fb29434e35b8c11f6839829327c868da41d3eb77088691f0709999ce68691efd6488537c39adc8f5e9053d5071d260becdf1f66f986fd10774a228286f8d368c75fa1872d1d31d1f66f8e561bf652650619a31d7486fcdc8ed1461a672f7e905404828df3463ae91bf1122297a3a4468a30e52fd5b8df3ed82732268b9173465e3f4f537cd18e87d8584b5d3051cb0122e6f9cafd61a3c7aa0a7d9333ecc37eb8c97a164bdf66898621697becd120ec326f19428d130d1e2232d139759fac33456e0fb9ca1f47187331297e9e5bf0d3a9070d130dd67aa3c30dd620ed145dea45ddeb70f22f444e52f52330525f0d1ea77c74cedf0f50838cc14da20ad1222c3968df20ed18eba441e3a4b5150e16fc35de4148885742e2a7d12f42ccb0d7db050291)
(k 9 15 0x1ded33847e9f2688d51f612182ef70aec474c9356123ed867aa1483830ce138c1c7c87370b0502434c311177c2440bd50ab50e93060a7e8e947c71838e920afd20a70b05f63f51130444653097781faefb18ef9dccc42a4e649c282c24d110b749c6c3212415a24063e16e9bbf5c64cc4ed9270c25de738d8b72048f0fd3aa0a648e9478ef4091d25282c25c6671097790974893a12c924e757e87eb9477c76e673878f53f4779ea3d48ea4e75415fa7d1fa073268a727829077ab443a483bbe3a3bd923a60a70c257620a24f0584ba493bd47a8e993bec8e88ec2622ef69a44758d508120e8f1fa479bf0d3564a23c5ebf4df1f2d5899fc10eeb8e9374360a3ad026a872badc2c1448d30e669c1ce90e1415d61f5f2c1030c7b86a260a70839c14fb3ab7d6a20272c3416eeb60a031d0fd88a3a752047eb243ed016fb5440447652e9879016992521b0121b0975af50a0ea3d4fb8690241c2fb9c838fd73a7c73adce7271821d5fa1d4bd838399d5015b8814a5d30f1fa7a9d219c74c9df683b4c5e9021f5095bbac434f647494a0b0d348932ddc20f54063a7e9011e47ea72a29961a673a9071132fadc8e886ce60ae740b7d229b)))))
(br 90
(br 76
(k 9 15 0x3ace13d4495f2107b0c550575877c550511f8abe5c213e41ce5ea8110524e46d0646d76f970870c14f524e20c93a2a739de36f961b8c9589321e1e12a875d83e4f569a1c46ceec34f870c448fa627ac6d06ff1ce848879764f88aa0ebb73a1dfe2044f906ff20a1c612e3619093ec4bbfc25dfebb7084fa044a60e20cbb27e2b717acf41c2ef182fb1065dbd4ca41d1543cd310e454e941bac3a51341d0e41aec3a506977fcb4759ea20dc220c10b1b41bac41a1e3e53ed313e4acd31f2899d30f4d8e90f95564e429558ac6d06670849c30f318889dc7161a5c23683348831f3131067a8f989c6d0743aedfe0bef522a17715978f511533976f98db84849094544f92f217a88ac6d0f25e0ac371a343e5ea414f93d420e9749cd69f2260ef35a5e130f1d21a72714589a5df27aa0d0e0d64b898c0d170f1413e4aa8375840a5c7a9f3391d67cc3c3d4e29f125445f237dea8361a747d898c3dde20d1b2ec60a630f7c89f113879075d90f60be61212697c3c83aedfe44c4c5be27e06e7256b1819e5e83cc4153338ec65b6a12c187be53612efb0106434d4c4eae70a2a123f99e4e095a8f617399e360fe30cc61ef9619310be8124298a0c3e6d62068194a7c19662bb7a851586879065d945a890b1eb29b8a047ca56116413a8f910e35b0e1e51ca3c2d0621d773106320a7cc4d3618c82c4e7215333a6c8b878829a482a34a3a3ef90ce3e50f0b41b05d70d)
(br 78
(k 9 13 0x234c31057a9d64151a474eb25282bd5868b1111eb29414e64a50561a7c394d21c60a414424e234c451ae908d01652e41bae3a8186830d0729081103079cc75ea24c475de7da1c41cd29b30e2211287c4420d86711f625c837a90f0e6972aea0a0dd68182b7c3adca236424144b8baa689f3964af928840dcb0708b1fcc643d0ef91d230d2544df244dde89888f53ac8d1cb111867489f48d0711a977a8e94add705388ef0889f5f313072c95137cb0c25e3a25c39c9d1b07394c0d3e2527172bd444e0a8690d20b2b29b1d2c9074352572bad02b70694a61a11375893a5697a367377cd6123fc438834091a21c8d84bae3a09f7fb9c4190f20c9f8489f7fbbe2223a7fb9c43dfe4f52584ba411333a35364950d1bf0f4388ea3506eb82851164929a449869468fa4e50f43c4c4390f86bfc1cd2711a97958870d2414b2734f844d0e34cd61f0911a21e1e2060e633d1d2b93a0506eb226418d1049d366e89966da10e6992841bac40a1c9b22644ca27da4c75f2c1)
(br 79
(k 9 14 0x8abbca6a3af507b455ea455fee11f63fdce42434c878abfc46e2ae1778f91c2fb0fa25d064a8535cebb34c9738bfcf71124a7f8e63d43eb852540839a0a810e6e14a91b47484bbcf51de7a9fe8db850a08b2ee523d482b86367f94c7ac0c94845a044a5030346deac31ea779ce3fe22102f5948e78291b24e8dca5c27338c1c888e3388399c67d7c8236369988d9d9cdde39c3990d46be536444712328fa048da52718a2a074d0fb2940be58638c30e0e0e71b71a048d87387bbdc22168138c2051f39c9c408f66188ab0d1641c7b1c268c54e71b071c14e208b94a0a7126e8fa0d03037aadc3fd09889033fc7287fb44e52b8e7110c215c4bbfce31cce246c849cc4bbfda3053e8f50689ce760e67143a0a619eb1b1056189fc15eae310f46ce6184511c6061ce0e344714bbfd1ae910743486a0e20e3e817c8f921aef083a35f20a286843a77558da35de73849033a441c69c351af94d83bda68708e975024748726f054691d11b05388f911b4ce227ca1c43503291278fc152a730d323a1349b94676829cd1a9b7f80be8da352639c1c24e934092739bec41a364cd1b39bbc49846a5b274cd1b39bfdc2c1)
(br 77
(k 8 13 0x11d23a69384476063860e7c9d43e4f55b8fb60888a2afb3d5be384751c2e583a347591d7a90306773c1419d1af56f87086782bac4990746be5823d43ea3af91c28188d39e0a3848d7a86d182289f48d7c9cd6f370ea0eb40d6e749be7d2ba9ea3a853481f283bad6e3edbee13c87c9f6e10f939481c74fa6960ca41864a428f939622111839d669272819137d9d67511d688674ad1d88a35be11d39606e708eb451af53ac44839a2479939d61e48d87be56e20a8d23a4751ae510e82889a6e41c750546bac21e4e21e1e4a869a27273ad3924e834741dc3d1af960c347586169890c74e14289706172b4c85888751ca87a3425a973a8871d66746a0dd243ce521a89879214f98e899bac9772a1c386664cdd61a6673ae3a21c971a618e668999e1e1cc19e6e4b98c47c88c366625e2687242e172a3582ff)
(k 9 15 0x254e50c34a85bc242c974fb0507338c5d23a8690e895b85b90e72a3a39492a6e8990f1d289f582f91ca718c17c8f94750e10a38a4e969cb0720a72a5ae911321e3a444f91ca7cc74fac17f8b7758f916e74c84611ca82a3a71619d4619be3d83ecdce35b8733fc0eb29839c6c32523bdc6b73891d1fe951f244cfb9488ebe5c61ca937f9f582e10e1184ce4b4709ea676f8d15b8829ea6720683b94e244d820fb33b7c849137c8e17db068a1a2b71a2df187111f223af943b061a176729c41cce30708299d2d4265619d094b505878adc84adc44889c5cae922643ce50e287319262672b47481b94e6c17f83d9f47330c388389cdfe7a882a1238cace561ba4475f24243abfce643dc2c171a347d92d395fe11a8eb850a161929f47f9d6619c2951c240c729ccc3b0a967108b759ea7084a5d67a99d868583913107a2a06c3226e123a70bbc4750d2c859968ef2171333bac4589cc4cce5854b2172740d06f51077a858652f52b6c381b956e47443dc2216e17790743505758837acb47088eb85de1c28ec1d0d20e4ce2705758adb0c97bed137a99dbe222394597c9f42267d7cc74728f93968a1c6738e8899c71d25247626e53ebfc1ce0e23b4922a8e966264e4a6a4a96c3dde11b390e318c9396c3c9088d1ee32e57d849c3c83a26e57fb858281)))))
(br 91
(br 78
(br 97
(k 8 13 0x11d869ca2568e9228941e0ae72921464a0a21b522df89bf40fa9f4c8e528828c8c9713f07408839078d9354a48fc16069f2062048d4bc7447606e538bd40b2909c4918289913331204a4a461a204e57abac24b278291d3c843d0e692662206b939fc730b2970fa44a7c4454d435319b8971fa7f89c3c92b94a224e87a069f3948e9e419e5646d274f913879cb4140898a270f2221d64f61e8f10f279fc7b691114c61e7a90f9a9313d5ca8e99472a3a790e69ca0623f032270f9e89f93c14e2f913139ce61fe0611d73c0e0e0e240bd42061ee54b9390879a9a4398691c4653f8f3310e71b0f24e4ca1966f037c840975251f2829c43291d47c0c55c4750539cace2972564d505474ca4750538b7dd701)
(br 77
(k 8 13 0xf90eba0c1c37d22f51be24f0d7589749d3324eeb37e1620aeb3a4f9878f91d27ab548d23a8181d2475a0640cf912739c1c75bd4fa394f920a86bacf5458fd3d5bf3720640d110eb3e4d2c12063a0bd34902e917a82bae1e22269205cb25087145aa829037385ec2423a7360c15d610337daa917a81ce4e495d72b1d681c747e8979fa8e9f5830f7cc4c899134ba661173117b0987869205330f32511b0981892a667307921df24088b1bd7b53034c8d7ae508540d1608534af6128d758c110e82831c7502227354151d46badbf01)
(br 57
(k 9 15 0x1aa73c146fbf47c92e1dedf44907608fd3bca0c1c40d0541d01739c66fb05231d107183051be99c05ce12237d8244c35de4cc3387d2c82f64f414cd22e30919192e35448af50544b7dfa43c8e8d5879f5f31320a1057cc6c82c0d1620e89c9e8248c4760689a5dbef5129748a08a6d052572c760e122bd0ef998916f8819288d60c761a282e52826fc75ea21e8b2274123a72c95f21f440c3c16502544e2165831d12941d13609d291828bd204479bc44c8643c2cc8cd64d440c743387148af473c16668b1139a840e76690d6488b2818ea0adf80baca097a3c8d2246839d67c9de591257587ec4df277c3c77a7c2f4f992b94a23548391d2f5d66980877a2489a03231ab073ad22444446768d083cedd227707203237ab5438d3e4ace37292f51d4b4acc648d4b12e496963ccae52f90e9919d655c9ea932b7cc14e220eeb38d1110144dd64d5de8d1c6d50e24f88d95913a0be489c158309)
(k 9 13 0x12320277ccc77a02df060bf64ee31ca265d2778ef718f93a4e538c87bbc25e470143c2448c7cb8e4e4b9bef51be72884a0a86c74e5406661ea869dedf4ac425d2929df0f212e512f0191bac819be7786fa067c9fe261ca7d25cdf7a82161289c3c4c88984a5c1fb1387877a24c18e91380b7d0e4350743c868c15061226602850f94ca5c869059283ca0b258e84b1de0272c0c4250520b1340e3a23b0d4244de2705878438ff1380b7dd663082a0ee93be726f838c1d0181885244973e437dd2c1438f924a414e2e92470112223666ef10520ee548c0e121f283d0ca093e7293f25e0213cdf48c8c7c91746899aaa0a9dc0dea4043e5828720a4b9827c8ef12e81be61e7d2663bc9fbd672266e7818f5414fd22477b05be91898a09650f21a83b9432a8221d1b0125c48e1212323828ef246161df23878a0c151d105aaa4626099414cb1380b7c3e480af48090d48a64ca2032317b1d0539194d8ea451a0fb0f2269182c0dd68b))))
(br 76
(br 113
(k 7 12 0x41a5f151454be2a8513e7a90d2f486a7315305230320a7e88510715aa8fd1c261be65621af99c9552274124648d29989825562211448af682fd0708fb691fb4195be64e272f50e78aa46067f081504e10fd93a1c2624264efd22a4424f0ba589f849f5063d4e13190b49c7ac5d8697)
(br 134
(k 8 13 0x9b4244888326c8b88c4c918654bb0c6f9034592744d2240c95898b7e027f1473a90680a2c8aa0e9161b9c06548a2e26ef07f25c87a2e2654c89a2d36272650694c4cb0f0839396d42531879fc408fe32a5d86f9106458836f90f3588b25c9f99927101458ff1b0fe8288b18297329313cc3df2e108b0be11b15419fc44d0b41a5e8e46c7ca2c96a0a7f0c345a5a979c8652069b06598a2a4ba0d22f5065459364c490a62673067218c4dc4cc395877c8c195164d88f3fc4d0312e458fe22c8535b0e1e23c37e4699a268199493a6e51cbe4ce269b11e32b0d221ad05081a3cf248cca82dfc4582990b89a2cca1946f19d364dc7939cd75309114c99c4d1651c9bc2c6fccd3635a340c685919378188b26e91619de02eb)
(k 9 15 0x405867f1d630cee44a2c619c20ff2312968c55ea1874d3f5f2830eb3390626ceb608f93ac41bd47c92d68b0d2e0f989a6c7eb0c5ebac969faf545887bf412ef596b45224048a9d6670f56f8f581a0c37c8a99c4066a4ce5aeb4d891a2a7eb7c234fd21c0d069122670936405052032d75b041c240dea45418f5384c627a4518c8091342deb2d61a5c7e84b522e727a7ebe626202e93e586207071474e50161a5c9fa06f97a9054049ac4c48c552111380a732d11340e02bd75a2e6e30c919038a903404fd3d50a60a0c618f9758f97a883bd67a41cc12423bd139abae5a5e8c37ea2e3665202455457c90175841c15c227280d05057a8f91d27cb0c82b844fbd67a26c80b0c749de9138483a0a24461b8602eb15345891404fe4bbd65a11520adf40d06910f51eb4b41a5cfa045c05cf131531cea0a0b5924602eb5ea046088398291818f51fa89304226e12024f61ec32e8c344dfaf9458f923641cf981bd47cb847c9153e5eb130ba4491b40c1074d1c63e808fd89c3df2c33f889b841d51645d0f4187acb50931b0d2e216f50fe60c1483a0641d860a72d89a448198689c3c8188b1e5864cca9c4c9ab0e5a1867f46c05d68f)))
(br 79
(k 8 13 0x4cc830e98ca0b034d90540c3560af9619c28b1c67090321a71be586972067493b779034d8c11867a9d486a12619037ac1516206719f43bce31ea719df3b414719c6127310b749037a9c6c34ba34738e308d39bbe1247cfd6188b49c398e361c6c9d8611c587037a839a6671bbdc2851c64b847a13034d87a9ab231377e93b26e02355df330ea828f5408f56ac0d1611f83c9c1dae71b10574a12474e1346e70f11d3d63e20b1f84c0c8da063be12e304769a43622e5818e726ee37e8e7386023f4e1425df333991d43488c64fd21622c39c9e0e56c47daa712e61ceb73781ba43551a44438c3dca70c058691)
(k 9 17 0x1f4d14b4808faeb206e520e73903728e50cb0175a2c47486c44ea5e9026a9c22f48110761b55d237d097586d1f5f243c7e9d47c9fb1d040c9669114558ea1e1ce74c0cfd3ac949ca0638486c948297b397589cc3df22f5fb131d240d05385f243d1321a6ac2dfa83458e911d8290f4750d70bad828921e8390b4ce0620eeb3a46abd6b63d50f11d7a9d272c0e921036fbac68be442d8668bd66e5150d4e5110d19cbd4f98987ab0cd137c6ac260247d070f988c4d0107ca0a7ace4c248c6917a82ce602394f98886713ce7371015e84f82a0420d023e5a2888f9272eb80c343d66e418f9898f925e02d54593313799c0ca9ba444e7e1ce4e20b134261e42606f910d3381cdbf3580880a270d4388ecde0aeb60a3430c5eb4672444818e89bc448eb05ca40cdf212e5808bd7e84b86781b0d093448f93547606df7a830a828d21a4251ac110372a043960e86a12bd21a899254251d286e583b8422d090e640a1adf46840a2c92a6e615ec05d6851ce7a91f41c355eb131d21d5eb0b4cd163d4619eb0b06abd61261c1d2e11d30cea30602e5252e9879051a261ca46189aa3612d51318582ba1a67618bd2730d47474c15a2e725247e3a4650d4051f4dd86848869144091b4d252234c388cde66e520a4148690546b56121d30568bd6061aa89c54a1a2a8591589c150310540a52e903a9b47b8fbd482894c34ea4cc80c2c22a9fcce0b136abf5be3848c9154760e7a8e12f60353135af880a343ac769a4057a405c22334d0816f91642d3337ce446846a3a736f93337b060b3720a415d237dea09a8b4260e4e482b0627291399b90b29b3345a1220b3320b0b6fc35d691))))
(br 79
(br 112
(k 7 11 0x10f1c638d1222a7cc251a434f5404ff08d476033f127779ff1542c6c42486a02448fa4350b337f87fd5d272128577c447783dbfcc799823636f921286bbc4b8ce8489bc565eff71a642361a4cc84c6499c35fe21b2721b3321a13397a368d849cddec1)
(br 122
(k 7 12 0x7c9841cca2439c43988b3450e85101478d138c1c283070d63ecdc39c04c22073310f0938b542899223484b250a4c52313148cd13ac7491b25fa1f4d11fe349a31d1a305749414243a88f8291ad18390947c475094ba47031338ea3e4c636ff123a092384c1daa9112d46c9bc0c8db4dfe247072067121294907a090798a427d6a83e5a6ff40c4ee0707479211373a642ff48c9bc7c9bc6dc699)
(k 9 15 0x4c982435414cdab051076abf4889aa82903414fd4c8298e70568ba47e8c12661aef1123f4fa41ce9689494dc609aa3560a292e37e86a8e28b838c108b91a0699b5602e7080a0e82935162367524e87a370524f0768ba4889d27e88522c748e2d183bbd231d1113243990e8d838399a68710e48c442931b0fac748c14415253e8829f522d52061f5aa0fb2340d8e99748d520a5d26412939c1dfa3261a9520e698d512a38c1ce68d7c8f910e489122463551198a1dfb0f03e92244c15d223438a641850e957cc7dc64ec990573eca50d28e87a36e320e24ec141e762548530507949cddf0910546922304e334d12224355ce9108ad5d27778ef405cec1098b9421dcae38888688982b8daa245317e8a6c4421d1b0110f0d41582619986a8e58eba423291a6848c7471b5662fd0f621d124b4e54bc44828b68a282c1ec6394e91fa88bbd261fa88bbda62567b3a482a428ab544492afd71d048d83dc45ca19d2d26ee522a2226782b548aa62fd7188abf5df333e864a146aa441f5aa890f96a9821f46090a389a460a0e7328a344286920ec94aca474a0e999a62768fb54fd3a5c6871fa276896a8ada25d3058488ec1cc113b1d6a62248d69c443abf44681c51a7349895235a6f91058391d215821748c9f47e9d444c1526e968860c7c9691b014343f6620ce5f8a982ef0971373ecc5d30304c5fa969a41ee227d77b4c439224b911454aa4344ddfa4ad3d435314de6711111414fb211053e87ecdd2fb1c54ce1313a4fda399c3e8f69784b8d32ff)))
(k 0 0 0x0))))))))
(br 91
(br 80
(br 126
(br 82
(k 8 15 0x101176638c72ec7f79c5c288595244c4daa4944476023ddc6475de89dc6661df490ab31e3a465ab718b8bb226719fc8b8ef43964b7a5a8b9b6825bcd57c98438d074ae52504659df6f45eba1273bdc741a48cb1972b44ce31c677ca4256e3658f5899df4136877dbdf3090ba3a9763f91b3bc5d9c72f42c1771b71a02e7a48732027f106971c677aed023bc49d37719df6f7ca6443e027b8f77190739c20e7ef505f8392540440c650f65bdc3a91e4fb8d2e1030744c8338d76c321e9b8399870121687a6c40a5242d176aa0e5628a26c839b8bb10185a6d8f411063fb5626246899ec949aa830d5898d5879cddedf)
(br 106
(k 7 12 0x3bd133e4910e39390116443a063a1cc87be626082bdd363bc71c1d0f1d12383bd448a1e3f8f563c4e826f1de898cb226ef489131375063a8097c899039b8b1ca54191a45eb17098c35194d894c0d2326f171238bbbdea46440d0441cfd231233189b7c45cf7226df3d9194055d1230d2264ea064624e879cc43d9680bde0e38c8786f9ea759687543def0d23a7aa052e48c89c3df2c3)
(k 9 17 0x7ab7c83a47091ea436132d212123779ec9bc2deb171ea83a2e38d0796b0ca09be256df38d861070b41d1726e419dedf106c37aa0438e5a80a2e38d860c373a6f0111e61a1e9bc5eba0f344d0f17097659ce25a9771b0e922332d1ea31d0383c5dca3bc6092f370979bc5da220e8710743c5c154e640c2c9cc249254053a974d84297c4ea2419677d064699a2671a5d0e6f0fe4bb44274bb3d8bb838658a9c060ef725ae34bb0d031d0e341e721e4551d66240423731406469f2020be9fce451cc66e1d65b0b7a84bcac80c1ce3619070f23acc41be9f86c241d65a27c7f25a9740bd425e56718bb4960ec39484c61639531838c737e269b0732e86fc4c39bbce3a490772c240fe811c64de0ee52a8d112e812ebd425e56898d1176818389771b0e829925241caa1061be519bc65074892520f2d45c71b463a1234147496b8cdf8992b44d070bb8391d7bb8d8632c9389b246737bcaca09bf1308344e7ee384c1432cefb7817cefb795477a165d4c889c8c2ec3c89894cf5415265705288d111d3cd0f2e893b8c87c1c87bbca30912e0ff27799095253d4c61f1343892a268e872d151d4b9bc7992e89a3ad10e341d0d4c44289b09b7a64416567987331d3e4361e3cc9ea830f8993f24687bdc87a766241612514d8e31cf2b43c43e56246f7236e7718bb838f743d976f09f20e4e20c89a0ebb10942a7e4620cbb7392b41c42b2d138794586f9)))
(br 134
(br 124
(k 8 14 0x44c91bbc8e986246ef7084bcde2648dd7331c21c30738ceb8e9065d83ae4a47d871d4e91d11f9591f8e848e16734fa6c5dbad83270b5ce4a7aedea4acbb405c2215d62629c976f53ad6a44c8997da24e44fd15871b0839388327c93b0ceb2669cc760a49ceb23ec373bdc4aca20e72b4c8559c31d14675cac49e529f20e41e5641deabb91c243553946e2648d3344d1d133314d9374ad134c44e531778ee4dad5d60eb8da65c229e89cd4b7d244ea6c8d913aba1c468534bcba4c81de928510e990ee839c4a2732264f656eb8489d09b23d3a20ccb3990a5de1ca69c27bdc5870f)
(br 117
(k 8 14 0x2eca31fd0f0e19190994b7c39cfe27a9ba9f054261e0d57aca49e976808f50eb599cc15be4250120a8591a245aa73d3c2460a94a025db7cbf130972ed864143dca5461ac949cb4f3792b45c739c4b920b253f85aa4b1d3850330e1f0720a7ba0e49c7bce50124439e732948c395330b1ce7b848c1460ca672728e7809be9e12582932e723492c761e226a392244e0287c144b4ea20675a3a5687ca5be9b1ee739538794b8b90345c7bcccde4761212e5dc2c3f8e539b9d322ece723a489375dc1c4ac70cb5095dc3d868f08d91a161236f9d44b6730b949231edc20a396ce4379be910736fc3daa2666f2d45aa270f48e3aef)
(k 9 15 0x20497a3e83a1e758eb9446a0a10541c4dbe43c49e0a97132c711382b7c428f22656a56d0b928796884ccc5bf034d882b1c83c0c2272981b7d7249d0f37c44dbf031056f88f81a751b61b9c2458684841a1f09608c398887a1c60a629b12ec34c8751398bc6461a2f0f13125d86e78e860ae49392f5c899c3e3a6f1225cc5c4c5cedf09787b0daa27c495371d13ec32443792224a9c9bcb58e87520c9127d869713e4889ca4446a6e3a4e572c123a5c91d43c9f2729161c1e0af710f94a3a37d0f21f0923691839a246aa5e1f1d4390910f8ba131d1098ea3444e2e6fb552245d091ee424e64c5230f737b55474f41c87a46246d510fa7ca4eedf5cbbc46e9a4de62212bb918df20c9f103688971edbe40d865861230c4bb7c4bd1c6fce65a75949271cb0329b1b3dc4bd0781a367bb0c2b3378db443de33178e88194639a0e13539aee6272cdc0febb838754bcb49584b64f294f90b27c41b0c8397d7672c8d3240d273dc9724e7bce420e068ba3e4e626df0c337e064dd194e6374d0df38e37230c72ec939392ee5a4e5ef5b2f895922a330ce25cc1e0a12b4bcb51b3dc8d9ee4bcf74752b518f74bb0c086892373125ed64b65289b7daaf5136659238490720f2f48d3212f0f80891a0e98c6d2d07f4be371712e5da0628cbb8db0c4ae5a51e061072b036b0c7b41aee3623696aee26df7a848e5a8d88ec8e66a311d99a5c96aec83889a257642499398a9d6d2f0f0972261e91b7ddee1)))
(br 142
(br 124
(k 8 14 0x21c68a12ab26e26c4e4ca8722bcc9b868a04aa5a84b4ec14898552760a23e9b21c8190e8110326e3e3849b719df6f5a90f14a4d90f3f14a3bce71b09b30b05a240c38e7e7ba3647d3b0513a89c3d863bc439233dc7c47e0a47e472b848ec82873a371311f4dc0e4a4149721c81a6da246c7787b83a1c40d3a9b17641d2e23f4b81b856a44c519770746d861c65d09d38e3f0520e8fc8e134328a8da0631c7b9ccbb137ab9dc4e8e1429944b93770cac91a6e9b9993340d1b23ef761c044065e47861c066e09ba3e4a61c06564a44eb9c225cf3309b87ad6264cc9296b2343ddeeb)
(br 112
(k 8 13 0x5dc04f23d4f742d049113346e027ba07311ee928f761a1242503a190f40c92bdc92cfd318ba2446e2e808e34bc5a8e584c7c17d1f23d398cc5e062668dc050977892cac48e8aa9c7cef272e37b9ec65a0222671c5dea22ee37b899c04f743d0977a5c1ca77a5d6a494244977bb0ca2abb0980852cfec707f72a8c970a2b955d8cc0e2f0704253f3dd1f2595a6e2572f4de0224a26d6b0f898849cd710ba4793b5d08f92843ad46f9bb949b87b9287b5a90f61a060e13380a0e6f07383ad412f4331946524e655c25deeb)
(br 130
(k 9 18 0x8ba3e8392748c63a4f072a838e069728c20e8722483518fe8195440d0271ad67e1767b176518ff070fe970fe38d465d98e8d969031fcc33443fad6362065d0b530e0f3910725e2e25d0316586d54ebd41a28d488d1174b50e69d448aea57254243fb454a43c3f8e65a9a32d8385adc4137339b85d2d60e5045c914618fd748d8399d6522ec969ce6ed160bcc1752e39922535071865d3c88338c4ba6cb92445d92ec39f86f18439b45820c2a5182d111f5db0caa25c9b5a8971cd032d48192ec34eb9c294379cc4ba66798c139a3c929aa9b9589712ea56582b2a098473abb04566ba40c948189d449519197157582d58f91b0979fa36d527a48d178cce5c628cf31aae32bb252d4245728d9c625daac383bdc45e0e13a30d222d49d3d83297d46354811ac44daa533fc1c41e5213c612d66e1226f6aa6e7e081a0bccc3141359374dc4e1e1d48493a5d9748d26e80a274920230e0f210555da051eeb)
(k 9 15 0x48e5e565174bd831f38d252770724617268cac8c8739588d3fb8d820ff2b5295d3447b8a53fcad4183bcc4b90f8392552bbc47a0e43c92a86ab77bac3ad0f7985aa2f19495ee46445d731f232e3818873ad090f3968b98c8bb3ae6f1708f75c960e40d093ac79a1226eeb8bc1d1a1254bbdd0324a5a8878bc1c4ae4a9b89bc5cb5079936832583bad02e525a7590294a9a3ae2625a7290a79a345d13ad5839130e7070bf0320e899deeb5a8bb3dd13139535293563f030f746e46355132e65a3ac5dcb51b12e5dcfe6f076191313f9bc1c91c0c3be462ae6f1b29a25e261fc972048d83cb5a217c830ba6ad043591e72a3618e44cc34b97651c1e4337089d442ed767e729ef190bb25e0e12e81061519768da687f274a325dab2d8bbd479847c1dd630485495ee1874d3044798e97969073bcab1823bcf7ae88fbccef3dd0ab913641de6c7918c313337986a313379b1c4cdde9726623d86eb9b90311e48891215733330dce1dea340d1b3dc3dd0e8b8ef39e9a7b26e5d8e7818c33be36215ef071e625e9b1bc8f0e6ef998ab8484edc48f61bac739ee4dde630a128bb051a156bb25c909378b8e73ad874d12339d37b8a124de2ec14954a40c61c6c1cc9799bbc818c71cc9799b9c063ae984ab9185292e14ce72b26dcef76a8f73acbb1cf030f78ca6f17103838f64b87ba1477a6f331de4fe6f25759bc26e067597613ae711eeb20ef74bb0d0301))))
(br 150
(br 130
(k 8 14 0x8799626c30e1e8dd3e02384b920268a965637d270c2399bea5213238f94714a708a55ccac61ce5c623448b0c48c9c9289161ae60ef72da898d144d2234489b7c689be3452593a7d4a25723294c184bcc838839cd7623e5f0bf07519092e21bd77173452211752cac3cd4a91c7ce3173071c7133f87f37c7b1467b98e13c7b98e399beb645cb53fc1c974e8712561ccbb37cc78f9414acfe505568309f39a2e619be13e5d9e71f18f072f92737cab38cc741d6c68847aed866f89f42cc3ad957370df38863cfc418fe3db7e731336bd437c8fa183fae65637cd530d0b9b94f23c61c3cdf8089125d392eca786f4d8f5244f32ecbf2711a6ac3c1fcbb7a8e10f6469aaf5358a64a4d54db7e2630430d768f22e7f0c39c8a52e602799234f0fe4e4ea809e608f2e6731730d221868f5dcfc469aa61c3e0eeb)
(k 9 16 0x2e44cbac0ae4fb85e623ea7b85ef190b916195b2c95c954a10739839b2c8352cad322471f0e2e370871b05070736086f97620ebb37ce6c1a0a341dc94c1ce6990e66f8734a445ec21d582e34b8839ccab38d76a51c6e17784795713156ef2261ccab778ef44d1a3bd1320ebb4cd04176a51d60f2910f37c55aee2621e7777b85d627c1cd3e11682990ef3b8fe4a53ea50fe21c771c67f24a9f52a4644dd6e10ef44d823bd13a0a35e70906db091a2e497bbd4a4d532187371ee93a7c47906534d5959277188338cc39bcfc718973ae6f2f0a59385f518a31cd8e4dc529325f20d771f0eb398d526546265174a52e1cd76ef8586392e9f26ebb3cc26e77b445dc5d1b4d11763939295721465da35df411e64c8651b54a0f70945cc33aca48b84fa5d86d58389725225d29709c44d4ea4d51a12ebb12e3fb445d8fe4a52edf528c31064b8753db7dc339264398fe6387f275bed589bd4799d692847bad8647c7b42cf36f88393695bac2edcaf54c84d98675934a990726dd625cbb1cdde2647aa50e63cdbe1eaf39c87f1cd328da08f52e5135345cc8c424b96fb043044adef23849ea990ef608733ce12618791de7b985320e7372e43cb1dbea59a863c8d390eb1ecde299867308f75946729debb1063d8f23f946df2124c9860fe3ba654a1fdd613661a273731d2e3d8f4a0a121ec973ad8620489a5c8da267b6fa75c301))
(br 78
(k 9 15 0x3ad0b41d0343cf3083a27417a8f511739cf621e26e26df60cd60244c6095639bbc958f3718f389c8c71a0e759137a9ca216023050144de74184a34a091737d2244cc326e0f6c391bd602d526e3cce583a263cc77cd4e58488114191a125062ee521e1fc851369722e849ecc391cd602e11133ae463cd0f23e838f3928d51e725899033950129b0f98a6c929de354f31e72589bac838eb3ce2680bd4838eb899ca4cc9ac4d238094d23e8990199cd61ee1378eb3d49a9133ae4af31c30f1ea47d0770a4ae55a838cef289cc92a6ca091349646f323e388439372392b9444e6a44e7b0f8489720e8f8e747c0422680b866a41c6ac4e7b0f61be42e4f50e64bbacde42439ca2b90e6eb3f8f91f246bac41dce235d6b90a0a929cc4df2e18787a9c3172661eeb93d4e19c8e14b8e66f08f2788d9d68f398794bb0c3b936df8091f4941fe4e39c4ca0a4aeb24e21c7f5abd4a08eb5051ab903fc9e263e64b090878989ba3536df7991f44c838f39b8d589c9c49ce13563e8991371ccc355ea40dd640dc71711360c243dd36479c6c3037c4c3d9831f4db7d2305)
(br 70
(br 130
(k 8 13 0x1cdce245861fd7246c48c65d62333f46dea44c8ba1e244737bcac3f9827cc7c426568f89189cd41fc9baedea1fc732070f2ee3e186bb1ce5721b6dd45d91f608f94246fa26c19a8e346cc72136106fbdcf38fa26c1a08c723e838838c91973a44689be37de6a5236c311b83bac8f8c738c418df8ca07379f93946636f5a68799d644ce39f8f33ae364e5ee1be831a26f9d73744d82a523e31e7e7b8c34e636f50eb608f7638838d91b3ddc6910e24fcc13e5063e5c689c267a6d18e7183d906bb1fe7e7b88faac79b1c0e727689bf3726f13608c10f78b9fd7231cd538c3cceb5c98e6a9c73f01be328fcde4e8988cc9d13738839bcdf75b05223ad431d679cac639437cc7d1312379b8e135d)
(k 9 14 0x9bbaca09224ddd7191be27e44d82df738e77b889936e70df5c8bb1fd4a4dcfc779ce26e8792b47d1373ae5bec111737d4a61bde6a21e91891a0badcb0111b398fe44c83a27450da39547314d84de034d4f44de03451ca5dcc5d62273521e89cf460b454af92261a30341d132066fc5c8f9411bf35899394c61624447aeca38bcfc346629093f207319a8d17cc6c90907a0883b1d033ac31d064392217d473f2ee2ee59b9214048b9be7187f838df77a031b1a241e4280bdc13f80d36828bb964637d3f46c37e36d527e729ef4120622e45e6f031bf019fa374d8cbd41e6c11ef3f1ea6f8df799434ace37b94479a0295a262ac46d0e5cb05df0f1e67aa024065618ef3898f371c8e6a1c689cd43ddc683a2745039bbd139aa7b0f7c94326291bcc9592379c0423c9b21c60b7de7131ee1cc3fa1de6e30a32ec7355bbc1f2732e8f9428ebb6bd4358be47d073985dc8ceb41cc241c8f256ab42b941175cd0d2b47ce341dee75887a26ab7c8a1c652b182e341c478fe879bf1379cf68309))
(br 158
(k 9 15 0x1eef313279a520e6f33ae823acf370c2425c419cd4a5c860ae460c25e6282f308f39a7c5192e2948fb052339a0dee10e2d5030710e4bc4c5da3dd70524645c6ac866e1ee389732327e356433783883a7e7592f370d59fc8e268485d93f272733f23e1cd06f742468954418830e69f40ad60af50bb898a32ee0e1869f81a1e0c3838bb89a1e9728c61841cddea850835d883519567e41c25d4a70c14619d70f7b9133ad8244d2747c83c3e12f920687841c0d0f9fa362450f56441d0487bacf32268d9ee84bd54a48d0744c98c5c24ae57591b22ee58183da0d257bc64418f33ae8220ceb394f38cc25c211744ea327117a8c0c48d1320e4e30e073f27f0913720d3e558833fc6c14d93d451b424488df84b068214a48c9c939be8dbd460c253ef31223cc9112b496b660a0e82136831c6913d88f90692b1c478a541c6c42506e34f841b8d86f709720cbb618a19872544c43d1b689866fa0d4ae713639c8f9b937958f30bb47b0e0e494c12367b39e26eb828f7182385277bc7c9286098e9b26f27176c38fc0c93893b864a2ecf761c1c273054de7e2958313262529375bd8675c3c93a3e3dd0344c89c9c1fcc740d071f8291387c25f26d)
(br 166
(k 9 13 0xf311b9ba0e81a1e41d0f709d6f9037e42e7a293537d7225c87a36f961839e4299204f97587c9870f2665761e8dc95c3012365b5ce7187987911e7320dcf3b08fa5673419e727528a0bcc39b9d7212b87a3e8dbe5c211b399025c91f0775c1481a0e49e2e40e3e0b594a04f92a84dceb85a0e20d3781ca491c0491a3e14c8fa6e839393738e07050c33a8c34f972808df40d07199f8478f641a8a514e6bb09cbbd124050e45cd141a8c68a024d66e8ca140bf399b9de3e506b58dbd443de6819ca46c8dca44667e72a370b26e1bf3717641c8dc220f231a26189f30e7f3794837d23371173da0e33037a87a987370b5709871f1ea619d61caf53ac8db0e6f0b24e46d86709377ac1c8fa6216b6f7098675c3df21be494c2e723646dce46dc6c321e8fa36e109fa6f1926a4dce39fc7e0620c37e6a37e72778dbd44dd3683861c1d191e65dc951eeb1a2619ce20c68a458240c4fc650226c7c9ce835588fb9c48bcc8bbd58e1c2489dc6b32c5063e1fe563863225739465ea838dc9e0a6d)
(k 8 12 0x4fc41bdc386325b53138d197990f77c2485a1287909778c38f870aecf389be4759594a4ef3cceb528f325683bdc799ee23c4be1eab75c25c21c29f0ab7594a70aecf37cc948190b40c85a2f3111370c667e4653522e8cb85ee56441d04f984bd45658626c8f758f3186759d612257414d49bc85ea4ad3513f1913e31e0f257089aa5275489073ac6192230cdf529c2791f275c24848c737e2675b049644cc33d447bac529d6c108f528837abdc47e823e5563ddc64958f09308e13d471a3ea18c795a4b0908f92a6eeb3b8f73cc6199620de76f45ca0d0c83bac839ea41c63957130c77aa0e7e7bce4398f95589fb9cf963c947593626e55a0d4a41d1308fb7ce7371cec748b064f05)))))))))
(br 85
(br 119
(br 117
(k 7 13 0x96c2424b23a591b1032d3de730d2827c9238688dd061248def1d053a983b28e7b94e4622c2b85f3d1948f08b1ce8e898988725c8e9f28f046e12699a9aaa09f225e3a8959c3c4b41dd0b418d8b38782648d298997a9c4266baa09942645291a8b2168e7791c0411a4494e1e2341eb4139a249e8a67aa3e26bb)
(k 9 14 0x1fa2e603230838aa3ef322a7e8833568296c4c9582826b95c2438647019fa5c1a3158f8fd4054a117012970d5c91143501709151634b62b577a9174ac5044bcb656e30e69fc7e12a31123d4d12830946879ad53a4247511a4e9417ea5af31c284c04505e680c7d321727aa131f518a53cc9fc04202a541dbc7a9139c91379852d06031f45c6c708832cc4752b8491b42602a50653991d8b87395a5e5a4248891f4ae128307092c18546871cd124254a4bc7442839cad2f01a087aa3afd02249743d05258ec441954a22d7213242d05257084b90b417ac0646f711a345f26a868be4b313a892a64f489346468983c9ee8959a5e3a1129d1e68d07ca2566971122251a25668941449ad2e26434a22a0a3a895993511b3d13a2767a46e1a225fa517c9ce12101849cc1dc4069a8aa0e464251d79a268b22607930a4a4cc8d130e649646d135a5d4a2348b8f32cc8d84a149191d798d589a2d7212f092d48481ea75f222e2a2263b6f030a151e26a894e83c9ac92a252e51132459234b87cc8d534ec044c8734e88ab04a0a95164bcb5c30f11225ac13e487a82894c8f9304609a26b1c47c982772b2b7a251a2827ca243488bbf6827ca648a9f216a68c6ca0c252d39a35ea12e5aa04504de30497849165aa143e43cedf1d87889c550f2c690a3a5ec268289202097a0c267a43e1a4bcc125e5a997087ea1e890fda0841c051a4bc5c14139bf5124b4fd41a643ccee22efd29ea188d9dc050f419411fb2d89a2c459414b47ea5a99418730f2309826b14f3c8e6609dd1a1324f6c27492f4c439cadfb4144c254abb))
(br 135
(br 137
(k 9 15 0x11e14b5125a33889294c34119a52b449c88f23572c13560a116bd12d2f49d52ce4d580b9c08da0cb6022cc4e8d5448893451a8717a4e91a9b2e4235a280a960a13a47512871321a4814ea6c4d85140612a57eba419a70ad509344fe5d8e127b2906093cbd84a2a46cd41673d8488f8a9fb4128866a2b470a5304fd9e8b58c89b2cda33715f8a93668c7cce304811369d0cd26e824d4d134a6450662424da1a26b26d828d1c2495099e8734d9258c83f9ada2a596bcc449094291a424b54e8cd43413acd2ec4a6124e9cde625ccd1ce5f3d2663f9763348d0e69d798732eccd8dcd44c93a345094c54144bf4a21fa10a6b66a64399669d2344e91a335322124c9ac8352cf41ad321ac835291ad110aad8505fa792148d999398fa6cce2649ca6252a34a79369d0de68b36022828911a4e94144a1c4491e235558488f45a95aaf913a4b8734c87325d1246451d5384a254f3f85acdd4f56d361173f53d5b1099ea9e7f0de8493254d2129aed1eeb)
(br 143
(k 8 13 0x2e4cd24a6697333026cc34d4c54a5cc044d86734468c754a305722e498a96020d582a3b3323a96c8e1281ba421270a244f612c1212a54187323c1b46094d0e378893989ca348533a6e6613b4769a7321c494f21ccae274de9b9193147454e222a7118ec2566f714d446a6998831664199673849034f509107270d19cc754a1330d139998e681a75c20e28088d2750199a06770a0a9e6f4eacc469328323d9a4cc0a6871de66c71962249d37906809cc88a062748d23a84a1666674dbe4414c2182670c18a9f2a52e64e2831509ea6a51a7c441469e68be59a068b36228d0e62659a5cd040ee33a659af998860a349d0d1468b34eb3445ae4988c13088f2cda2a525a2cca51a299b04ce9b8e89913acb1f24e92d4c9dca790e8f26619cf74b49d39a6dc2f3)
(k 9 15 0xa51333d14a3add28920292a6c3a4f9404fe4b982d11e6345f28092525f01759dc25cb92966225c7f8e99a21b1726423341475ef2575a3c1cceb798f73ae1a74839bcc919ee1cde72d073919e6eb92839d4c348e53a51a7cccc3e6222f466d064a11a9774c8e023cc4a4d5415d64145c6971d07375a65ee3444c5d6990d58499a759c4837cc344944963a88ae5ee3ac9b294474bd42ae5e71909d1d6529fde63ac6ac94b982ba5674f0b9334e10995dbae0614a5b1a2669c2bb22c5dbade63ccf90c1749e6b93344cb84405320fd40676e9458f968a95064047c892932689ce03531fa19d017cccc8096a929a2384f999c0c398ce304adbae32f34d8295fa7c8cd26ca5809844e897358e923a66be6666f14a4050d75a643e52e4d94a66b45673712799a46294f90f984a34709723e6128924a296029939839cf966ccd1e2647ba24f9202235eeb9132e10f746932234997cb34264336c7091d27cb44fe1d270a0290c2480a647cb44e642480a6576a541880a6480a74749f24053aa503fc0482bdd1eb914a7cb35661238098e20cb5384cf630d149442912577e8d17c88d24a6b809cc91935052d05fa535355064b01b1bdc4a51109b417e888a34989c34180819e1a4d1115359b017cccd372b0f94c8a7acd3a13ad5448fd3cc2052e44c747c91a4e8f73e56a3e533311ee798971fa8ea2666919f3094d94f23a18613192761cc83a7c048c91d98bccf908bc75024bba54a089232b37b91979a1572294929cc5294f1cd2e47ccc4e91e22240c969eb313a529414c8a79374140bcc80be59a12e9d40c448674b64af313386be5c2cb)))
(br 143
(br 123
(k 8 16 0x24a1cccda0c145a91b110f9355413699a46c247c8e73553319b1717266d062245d2d1c659b9e1b390cd2e61a08930572535c26149c378f53853273083a0b360a26c7099a399c4a089b23daab9112479363e4e6cb0f9ab8a31cdaa8384caca6a721cc5c90e399c6a2988a31ccd509b21cc2e34268226cb914639859204bd3096a878896f70847b34e1112444ca8716a4ea6df240c20d16811964d91e61528871c42969a55c5291b4143a0c8f087348de39871d04ce9b60843c5c1a475608e30914a6159c747c89b1338ec644689d408734d8bd22d720e69b0da8f66d0622102a09824d94b1d11a30682b9071a8a22132f92ce82cd82bcc5288d1ea9908b264e622d9aa5418c1116a54784c9cc875984959a790673c8de9d214609cd3701)
(br 121
(k 8 13 0xcd10e7a9c63bc54504ee96aec5d8d1668bb808a30ca44a1c479171326e2b3f08b3b91e23ca32f8a511e14a4b71aec3e5c6a3439111730519ccb3993733059d059a0b3a0b34f58285e8a51164cb865b5313268a348a96741808f5384456821035953e0acd7c92d4144d60af90cd264be4786759d06271b252a08689cc5d88d274e63347aa362b417c93f2742fccd191364c85c8d16697d1a2266f4ed06220cd4693228c99a0a0ccb24a60889688d14689d23499a0d541bd82b982c9c4ca66929a223a892645c9313459a7aa34be14a7a8cd4c96a2264a831324eb2ce61f282a64d120acb0c15aa4a839387927a46a9a8eb049d26692905474c16899d3703)
(k 9 15 0x4245ccac608a1972c1294e3848609847399959116813462b1d2264754abb11b5552b44c22c7399c74448c24ad214c9a327099a1a6671aed4a5c84cd1a4cc5426493c950217741484c21cda2a566b9c5c90589905848a511622d1ab99c85f44d7703084c8e7e13a8aa3a8799852aec47937338989aa348ba95238188a94ac7116599724dcfc2ec733b91e5cccdcf0123a4251571852a2ae3ab884b8c11b23224a584dbc919c614b2d89d5d7608aa3507176382957713939152ce3641498902a51234bd05aea648ead51724648d31a388d3557680c24535234c94a0be80d351a82a3ad181bd489a122363627e8dc4e2a4550916a4cc6d9a16a4f6126d13184a34849325ab3606282295165a9b47ac3498a267aa34cd0f510a46a6e0626468c4626226cd73820c4e82679c91b07f1cca341c9e564fd3308729546e30e3938a599b9c4d870d0c26e86c12674d4960a26e47038e889cfc8e89b22e273309922cca7a9a31b2ba68a627a93a6688d1067326e470380822d4a469dc4349e8714c5417a92795b35324243699a8b2654a1ea6918284a948746a0c438e14c884a1d1a184994254ae30997090e3d626424224da6691b13a0a3d76f9)))
(br 151
(k 9 13 0x50c2248f5dc4c3962e196e54ae1256d15232a08eb270d18ac6c234813a85aa063aeb89bd4425d611a5f4dc4e8f53451b4107f8dcac8d9d61c48917c8f99c74424d622a89264be4f4294d647a34cda0aee26f90b38b9c6214893444c83f9026b528a521536670c74d94a345ea719d4668810e33f8be8952aee26fd23a4351e1d6e51d6bb0d1a3a6e6e264b5136d111247aec1fd1222c75478b534536e7898f50b57ac74709722d5eae5658f53845d8e12e49b33cdc3463a5c936e771c0c4761a11f1922e4cc341cb2d868478feb98cd3d664351925a8cc745cb95962d44e936384b94284ec75126f2827094a5c9fc4d8a5384fe8f7191713658d4b190b973a330d2829188eae452b2e330995bdc2647a8e68d18e4b48d5d8e13d53f14b334b9ae260e13d4fe9914a9d2267b85f1cce2976587b9d67f07bbd4eb42a6466a667b9d697598638f91024291a9799c4c455259ba9e2348121626eb1ce0f2d19bc0c4ad4f3c9024451948d0a12e8137bdd361d62335b4adeeb308c937334b8f54588cccc849fdd63ad2b46577131a225c68a2cbb9bc0d1f01)
(br 71
(k 8 11 0x8b08ba7a3a53e02eb17266a2644dd71b0fe718e5998eb14b134591338d32474a1b349b68c0c2268b2269711a5cc0dd22e5ca2268b1fc42427c751266aede61fc475121138ec0d4a8b1ca9722a4c912bb7a8425662153f89c74e51133fbcc469aa798829ea5389aedd71708eacf01999410618cc762e46c80a333345d961258eacc808858cbcc59c6c8291d1cb2d869054451d8c85380cce9e4953b0878e91d84850613194754b331ea4151952c5dc606d2cd9a791351831d0c184b863245d011827c8f92f56709a0a14708f3528cd2962e52c2cd0a18cb330d8e12294e1335327f14a203334da5e56f7)
(br 159
(k 9 13 0x44cf26b52972e30f37b9131f27bb34874bb2c4bacc8191910b01212e32032b1338c85351d3ccce034f7ba6c3ad6640cf7659331017c92e6b106bb898f3105474e244bdcb971871c0ceb1125a8814053a2631d494a0c66ce20ae346501a7bdd366f17252903659662e42d63a8cbdd2771835906f91f2c7898f3080d05f225abb46de71308ed045291b2d84a0ae31ee25680a26f3256f7668415a2f92128ca02f752a0c22638b84a53ae1245e0a12579896d051d95c248cc5deeb3a79fc639010a5335a2f340d4640d7640d36294995984bc042358ef324a5aa33036582248d84bcc4691d2e60b1708ca4aa52e5ce2e62e58d170d1528b54db9e3b0371831d029b036be58e3f4f94ba2426cce21c89639761fa79a24fe3a4f94ba944b4fe07f79b344b8fefda083f8d15db35f29909731d0374841b1df226c7f758c711742512689c67f79a36265f)
(br 167
(k 9 15 0x17c7c8f94c899be4df1308526539246a0aec5d8ded58983f8c711a7f4186f0de6b2225f06f66d0577137c85dc4cf909b469ab05758a50e69b2827c8a32ee3a890cda08cd7ca6446d2d3060a28e220e71338e128d09d13b2d13b1d8882665b65112429334118244c76122de75d051d82866a6471a75f26f25a26682505f238ccb2cc9293a4cb844eb362214a832cc469f31311a4cb2e0a14a83129919063e4bf1325aa088d504be48d2d50506e3132cb11332c714eace127f79c9c2667ca029714a609f280b1c80bae26e71724ad1d848e580896a34b90992068246b35012828e8a32f92d167412833119a5ea5aa091346c8cff097982ed33411131d13ad50e351896c75013952e5f08d26496a12a541841d5c6ac9e26109a0a5abb212729aa968993554da0c9dc610b1b14da09ab27599fdea1fc970a0bccfeb375c5c4251a33532202455283e5328326242656f3658968f32c283a0c244b60a1ac712825114b2d84cac4b94a2960a134f5106a52e68317718494a579896a7492a96570909d2963a274a5a0c5d661ca8ea3225e03330894051999b2c86a224b63a434aac464e4147a973418bb8c10639a25ea20dc25c8f3101609cc974dcacdef7)
(k 8 15 0x10317a42513a08fd22671c0ceb226227099a8cd274429124ed962219a4ec445dc4e82f3348f56a8729e7374ac26e665dc4c2ed414c94d4356a3953ae37cc9c669ea75889204808997a9d669a084ebd4eb6ac5c99845d824464669272d524ef971bdc1e61e6997ab2d2b1f2264d17ea062822fbce12e3938449723a4809a2f552a0c748a524e9d7a88e93974c151975acc2ee1282a0625705505eae38b8233093bcac7a84cc25e6cb04c8bf15444349f246a5a1dc5fa0c25e6e30ea2826b798992350626aa0bd4a0be6ce3f4f53e4f32fc4c40dc63d5661fa96a952740e26758f33d4749ea75c4c819eae34687ea02b31277ab8c38d7675c4e823d42edea75c4c4b5eae36ac5c29480d062e2832765923212506cf2708d3554193c5dc6f70b971895be50189b9ebe7f))))))))
(br 90
(br 78
(br 77
(k 7 12 0x11b21092c860a2969fa4e90c95f2414a6be61e1277cc95e6511ce7b92544df22348ea4a89be5e643ce93dc33a1ef91ee7c851a1e0ee509e6f89ba1f354489ea4a6d396463960e495f2f334c4444de61359bbce3a1d30f47489a128ebcd1a26e8d8288f8b32b0b31d071c9d1d9ba2644d1d8fbcc8ea3e8687d89c3df2c12921f66e3e46d23a7d8990f1cb1122243d0f371d681939878f33d5bf13348f2e1)
(k 9 16 0x3cc2063a82bac758f987c4c70a22445053ac40bcc3ce3ae5206a590552e4ef9928f30ff0f899f42054d073a8bce3a186f7394f3888f33ac3ce4f231d70f948c324ef53ae0a1b4555394a53e810f5a9c843ad163d90f39b95c2711d67090d4743ad074692f090c679bd440b84e63ac8e8f347546870f5426563ac88c261e43cf5425e6205118e9cd120a392982f91f23ce2637c978ec444267a8e91d1e64fcf622e13ebbc8ea0a415ea474f50fe4bc15864741ed1f82a0e9f23a84bcdc23cd0723b1f3bc0c7398e8f9414f3474e6f512e3fb0d1212e810512268192982f91e64853e40c143063a3e51d79884a3a909c53ee13eb8c3ce0e1ec9891d4160e737a91d23b1f0e53d92ef725e3fbd5863cc7990f0929687b0c828f30673cd03398ebd5123cc20683b9622691de7a9e64451d72a04facb12f37dea1277a9277c9fca09c2df958f525ef93ac758eb609eadf8e8759d2a098270c1460895b8672f98783fc9c424f9206826091d70c3c444e1919823d51143b7de643c43d86f7226f3123729e6f565829f1d3949ef72727b90d1323063a3cdc30924a246f389be64e7f0739ce367ba7c3e9c2977187f12e3f87325ceb2cc743e90e24727399d64ddc2e50de088944811c4e12d95d91c9cfef30861f479b84fe30d160f9848a0b95c27f39870c4c7c9c2734bc3c494e624f233cc252714de4e737a893be493bdd862423ce1e711033770a7e0e10f799cd3910f289323e9c29708ecf43d8791b0e70f222df79a1c399ea4adc29f779ac879de41c32e2282ba460be443ce6ef84890a642665241e0a710e61ce4e6f87381a05ea0e29bc1c39873819277190f4de0ef92060e651c9d0383bd41f27387bbdc225e4a4e11ce1f0723a87bbdd677))
(br 77
(k 9 16 0x1f34f27c89a06e70f33969e4fc1c7486727df23e499385eb2f070b9606234e179899385eb1f0c18fa06385eadf0668898ebce221bef511d75919475116fbcc9e99b037087d11f43d0ecd08979875a15c31d7c827ce581b9c41dc213341384c182bac1f479708e18e84cd2728d04ada46d111a8eb060a25a6d394839be8f8df89b0444899c7d82d188bcc20685b451a14446b460a4c89970bd41834d42860a163a1e433a659a3044f944fa3948793e5113343d0379b448f91f89b051af939cdc799f228826ec14589bbacce57348cd304e10f9ae8f39e8c18e9a50a3a4693a87991347e0683b841caeb1bef323e87be5c2733c92d33533290f73a90f1e5f227d0f5351a4e46fcac9f1d619c39945f30f4c8f72347b94340dce3cc147a903739ee9990893be44cb941ce898e931265caf78883cc0c24e819bf0546bd441892a260a88bdc0e67993841cadee4e61ef96889910f2666a888348f28d8e91d82bdc958e5a79be1a4a9a6489a361eeb21299885d2e4e4ad1d7b9d63ac3b20c9cc4e1ef960c347a8469334134446b05e6132831a24dd82f3182e57c8305f3270e93a87572c1d2e3e52f0c184bcc394f32f896a347d37c1c7aa0a1f52f0fa84a3ac17cc7d464350927f053849aa527c84cb04e18fa0c8f8d13867e60c74266624fdc29f0ea4688d11b1d60b96060f360c25411ea48e1286a640fb2583a1286be41f60e4b491c961229a8524a7d8cb843a89e7987d2653f0524a0ea469869a24685708f30fae160c75eee3)
(br 79
(k 9 15 0xc37c92746dea1474f0f93d5021027b818f551c9c3a60646c4693309385f248dea731d2103037a89923681a05f2c38f9dc7a88dbe4c1799be3e61e46d0d7b8c10f9618f73e59a1f329708e13e5eb1b1eb0d0f51ea7cb351649e060da7cb0c81bd4369f2cd7ba04748e17992b1830d4a5f240c7ca631b7a9ce3e21a87be447d2b345f2cd119799f2e10611c4709a4ae1c4e1216d13984bc9d1b37c94a7e8ac0d02f59ba0c398c312743eb6144c19b9cd1a17c36b8439a4a46cf72fb347c9eec34083d4cd28be4e1186144e68d1464dd2d39a647c9c20e72740dea2ed86813b8f3146234ae17d0211ba6ca48dc1446cb4e6f50e625b3f4090d205ee74b0c30c733682fa5281a1b84e222c8198651c6c2fa6e394c21ca8d384e273206444e53cd764b91643c9bc9c8b46ce539a04fb0722a3cdf2474f91f423755608696888dcd4f338a345da1a9939879a828d1768688529a7d8dbe48da1a990737ca2a6f9237ba05ea1158da34289063cd1a29b1b3ebe445420c6b39be63686a642831b13279ddc4bd3279d8e2a0e745106456674d21a991618abcdf2816694523a8a87d5dc6c8790faa8f95da05c2ef077a35a241cef4c8ef41ce210677b441d4f38e81a3434bbde0a713e828c14f92141e6749f4731059f97cc238a34a08832464b9c4e61ee19e7e8d2fa641ec7f106949ce368184fcbf057ba05ea0715d9158dbd420cfef91770720a20e4bc750538861358f925d06f76183b9061c63a8520e7b8ee20e7b9ac8336a0446df27991b425de4fd1b8388dcde061ac7b2328512b7ca0c17c83c967e977b9f5c2e3)
(br 81
(k 9 15 0xf9415124cbd4979beeb109748997a9270ec4dd124c97df31f24a4747a9d7051d729388f93842526f759d4759f2bb10e4cb94ee1d468bcc7c932bb394889f2394f927ef38e875394bb39cdc3d642689f24b8e1484d13e50a4cca4829c223af59082363af5688cd475f22349972c6c75868a34759d63a3ac448f24cbe576265cb0d2fc1c1fde63d62e7b8f56f8e11153e4def51037ab7e6e3e47b90d7cc24889111038d985f2cd0a0a65053e4c24a51d414e2f58fa0c2428ab35f21a23ac1c439e6f94463a4444451d5dc1c4465a60c2c6087caee0e88870a5ebb47d33848891647785d14e63acf50e623683090bb9ec44429d63acf5468f33e8f30cf2b1e67d2565d9dc68a0d9af90f9999ee45441be576e10ba468ea3445dbccd22227c9950e0ee851768370c7636334eb10b3e5d7391ea3e59a234f975aec998878d9d691c761aef041b05e6435f24b60e4148e91af98f88da35413e51d779290c1799df1d24227e8d68c146091f419313064a77be4fa3e4850d2890a0c5c2fc14f330817e7f0538a34448bb1c4fe4c486c850617c9399ce53ba65ea13d418ee99083137979de778ea14838f67c85d1ec778b31d23af94b9f5c2e3)
(br 75
(k 9 14 0x38529182f90f56f9cc425317589944443b44c17c92f23adf7ac343d4f91f3454a50d9c8eb3e43865e6fbd63a1f32f5d97c434818e8891f4749d44dce13eb94e64a44cc34759ca815d87ac34709f294c4c728fe879ccd70707330c205f2cd878f56f84353240899205bef521a1f494a1b3987be62611d384cd1f61ef9040cfe2e819036fbd66e8311961881b0d09748cd44d0f23a0e6cd30c949f61e72c1df2106cd232c307161c35ee224f921a8d073435ca9920693a7e7b8ce4a4949f5ca41a05eacb0c622af942d06445070f966a3a70c3c7ac2c8e91a4751345398eb3847cb34f5085a226739cad0f2ec21c730e67da2c743847bc7485b368a83408eb11196c4c9a9f30f19abb2224448d389513dd031d86bbc7c82ed05323945368281a0d025348bb951a23b070e5408e54cbd447612ef3990341460be4728a220a59059a6c74899debb22ee54686720ce540bd43063a829f21a260c4c71182ef46c24fa2827c8591827b906818e97c9392720df24fdee475de7d7080e30541e5a41e1272d7c41e5a72d3c2fa0a125939ca7d7c8749d4414f92faee0f3f1257087111238d3438c963a7289fa465f41bdd86e3)
(k 9 15 0x32cbb21e65842e1eeb779cc3cc77c3ce65da245d85dcb4879ca5dc34ca37c4350987bbce641cef3d4729770d1e65db35026b0739cce22ec5dc8ce70f32ece539c1cbe17687be45dbd42a6cd3e502f3084aece5398f53845db350307358799ca39483912f9879cc618e57a8f366a05964e470bcc24f0991b9422e89c8dea8292f39df283aec5d8619eabb86a247a83cdc2819e8c3869c5c67f075668cd1d72919a7a9d70d3889b9ce672ecf325a235d70f0c33ae1e798eb1cdca485111c46199a815dc1cd63d4cd25e60c6c3ad139c8eb87913335770d7787a99af31f2e565a2c719de30e5630c77bacea10d7c9cc77b841cdde1de4247a7319df2cd20e77881a2c7386bae1e41cf930c81a0ee124e819f283bd486badca7728a989051de71be5c2454f97a9093d4e130c399c64097c84b067a3d47a9965a21244c717a9cc618732825f7ab8d1a17687be4609f30930c454e240bd61a5042067a959de1cc817ac548690289256889c2868484e18dbbd0f398ef53c40e3e779dcf54ac86a068940be59a83))))))
(br 115
(br 76
(br 117
(k 8 15 0x21ef914f4dcde123294dc144e43f9cd221fd76484a8a524de42752c295a362c35d0de4d8eebd94a44bb82839d042ce5e4969a2da41a0c85cb0729620e7f2aab22ed2b6689d9769583d9c9cb6d56495b36c21dc33652750febb3950243cbb20e9587146d344de0f2912bb68aa43d2b66977059087726c949d4bb9884e5314a60e770be4150b3bacc1ee5fa7a1e4150b6fa6c8da5642e524e52b82a3d230d12b53cd617c1fd02394e64e9ae0e1f44ec1d6613a39c1c6f895a761eb33b85b14c3b89e730ee50cca07d31bde561948d16d8431966399032070744d166f4790348cdf25e6f88da29cc495055e897a44df96a048f2be4c61e214a69ce9e6fc353701)
(br 102
(k 8 12 0x159859cd6344c1a32983a270311f7b87f2ee0f1117629e978783c97c510ee4dc1e0612ef71770788c3498a224a443653510a21d50f3ccc60e58c5dc1c94c3c5dc34a0c6ddefd2364fa1e23c9b959274ac978693350c9d93b4ad86a19fc998bb61844aed075b8f863a5c40830a068268a94a09a3158993f46c61a270f0e6bb83c1444d1e4ac939371f10f4dc4cef3390d0e71f2064dce70716346c8accce6ef4f92743d1b090d3d8e8d91b87c4cef07bc3d05a0a2b1f07321a6787905435ee216372b4189895320a86d0e4e8dc7c2376d2f90d38c1c8da1a4cd532376339bbd76f9)
(br 97
(k 8 11 0x22a96aec37e1a4787524445aee0e4351189c0c10672c7ce38885112247d0672c461af704bcac879eeb38687bc345d9067bc444c61aa4c6dc64c49143cbb83bf41fe261fc4f48dc36270f338f746c89a1b0f0f746cfe45c7d060ff2772886c7d0723e46c98c7cfee35dbe44acea08dcacff1f4190323e899fe1e11707111185071f0fe2b27f8fb8d7638d070e71f44c71a261fe3f4923e47ce6479c6d111e43d6643e0f0d48c144acfe0eeb321f0721887cac4bdee87acc87c1ec237c879be8b4d85dccc22d1e25668a3cff0f1163f8b339bdc0ef2d528814362a59b7e3f01)
(k 9 15 0x25e1a1ddfae302d8e32fa5c42cbe738690b0ca3bc344bb8dfa3a51f0a625eb70d82acc414fd749058f84b69e95bf459bdd05868428433045137bf5c6831f27ea4a0e6f98f8f719dc62075119c81b942f4bef7868e920b1f38c051195ee5f59c35220e58a9f27322a7c9dc8f9c68197d8e0bd81c544783ca5b0b3dce640dc6fd21e8187340dee194516fc34a990f91886cde063f4f94350621af980a2c1063cc3448d063cb8dfa20c7ba4f0d43df225e1464ae30df86a44869e6065052d0912f9948690d4b4bd1f4e6512a6309be3e6067980b1e629b071c0e4a41c42d7b038a94d18e486a72d0819ce6e26c8aa5a7763af60220e87cf5f21172320e177079b9cc85a1e8f1df1b0731dd2241976e331c80881a470163a6dfa107106e381c54176e3177078a841b8cef8d896bbe1efd04552550502fd13659cb4bd30826e5b0f25b2120f1547ea70122a909070fee38d901878b320cc10bb719fe3f059d84d9c72545447ce38abe495a6e1225d97ca09fdc6fd037d0737748b320e3f0593a944142767af9398399c697339053a846c544b98f2d8088d9bf1f09eb45f280a148aa0a80851e4ae34f5f2c741896c0443e7af91c7050e63e471c14fe46c4ec3cdf45c7c7c8bd4b60245b1d4a2828898f011079691a0f239b450713981b8d7b1511541cde8f91f718a7a3c8317a5322ae363c14819be918d138e2a17c630631958e42a0d2e43cdf59c35223e44e4a0c56027c8f9948f986c3c2189119dc70321e2831582931295158091f43d0121e677cb1c4360222b291018ab1d0d82b7d3713))))
(br 82
(br 130
(k 8 17 0x182b931c81839c7c4ac929831f39a3e666109d74ac21ef4d2671f41c464539990659a07259088f8e926e5cc1ec67324ab32364097283a094f4945991e8f98f33809f483847c7e6623e0623681cdd068b13780893ccc9b2368315b4eace3edf2861670f9d88fd24458734491f2512795a0e3637d0310681a2c938b1c6e3223c8360a06739bb448f88b8792521e8fc053a0e622c736f9771f40e6e23e7707f689228f059244d18ca0e364ad1f13980a7572c318247c8f06147a2c40cc141b7e6e0ff4108f45b04d1122244f634506df8d88f0c147936611f4878612451e8b1394db7d8f130c72ed0212b2ee76898972ed03413e889ccc9dc94a4a26910978e835a5d3e44d2247c8da3f3b5dd04c22ec5d98423e368987f8fa458640cf723a58cf740e76899fc8c92d9294b40e3a89a5da2e3)
(br 94
(k 7 10 0x9741c4185f1228f26e0e1e4911a26fa0e264c4d171c0c47445977218389ac844dd06479364e4bb71c9606e90a24084bbbc4dc94c24dc81c1d1620cb36fbf42448f25e6623c18e9b30a5c9d9289689b7e994832444dd1f9da263f4ca811364b4fd329851624a1cc8fa2d1e4ad070e71f3fa275310345cdda301)
(k 9 17 0x176fd1fb01202404bb3e9bed51158389d1a32d8090f46c399674b31c77b34599c72712b87a0e525074ae36c37ed0437e06274689bf2d80cd48aa020c248bf44887d30c065a122398c84bc1c48826d2e7d30c04448591b52223c4d9c69730bf68223a5d8b248c1c2f90677bf44b8531aa639dc6b45937354b94184ec3d034dc04f241c92c0c30e0e38e071509ba5620dc74113e41977313e9be20d86fd10f47dbe08f1de666125a7b9f4245064db7e621227726c90a6a8f7591f4dc3f9228f2e4479369d61c04a34d13727a3469b191764f4e341c96063acd10d14186fd6443e426fb562627c7f17c8f26e0e494609f4d171c0e2a0c248dc496a043489b3c8451b49ba4a77871c6e93413088b0fa458da8f2c2494b283608ef18683488df23a929e52d11b7190f7790f2ee0f4126612e419f6824764b19408fc46e62122c38c877cccdf6a91b41eb2177072669398e5dc643bc77d26c71b1df0fa0945fa09b3091e3a5029b8839368b37c47985aa37d731d125408791ecb4b093620cb226e8b1844db7d02fd0814b9160836aa2c972c8a288123e2a8b8f87e9aa974d9f41651f3e8f232839c3d0337d369d0d5469223f8610c3593e865408b49a9039293535525b69259686f92d68a3447a4483145689fc4686fa6d3a79119908c18aa5a242734e9f69a233492043e92e4196437d2e9b7e946033b10740e9a09768c1e3a30cdf051a28a7cccc34e44798e97083958ee4db7e5b4d1be3068a5c847cccd137c25e666fba6e25c4b9a6c76020c728cc498a02a4cb44dd1661c642033ba4871a6f19544819bf0140895a6701246c712d618fae3b8c75fa75)))
(br 78
(k 9 15 0xf94150f10260c74e50ef012220a3015e875acce382ae48ea2282b347ca0a20a89888819e6023dd2743c9720aeb20701395029b2023b9de1130571a264143bc05d64448897b0116640511ad91f2cd83055c87cc4cef66ccc1cc970738f9c7274d873395d63e59a4450711f99893a1e51305661ee89245c7055c81a4cd94be4668515c875a6c8f48c162612e9b07b2ce0a2cc7b5eae44292eeb80d047e83f67694b04137039dc0425e763f50394a063a394632269399a4ba82812264953d22a9a51889032271120e77bf49d93340e27016a84f62692913a098c609032927a3ae4a3ae9a517c90124e485d626681941939be26d51363f8b31670744e1e5051122749488b338d3e24aeb44e02510de19d2e38e0681829f440d12839331cd033b9070b24889780c8c92c0d362069b07726df31f20a44607071f2ef6693702f69f2340d37010e623b0181c1dd60eb19e3a87a026b07117a82a24c18ea0248a3c7c90175891496064049187a6e268b0cd4b90f75982256c120aeb809272e4cd3acee4144761a4464b030eb21e48d6e0b13206899134b91d2270575c05362228ec34435228ebf42c31f435223063a7589b1f44ccf69189c144d4d5899d63b88e9a44ee3a82a04d54dc0566df08d8681660e817e91f38cfd2270311f078881664dced031d166a6c46021e4206820d3013284dc04f26307940ca44b8fe33913879ca5152553602517c8eb49d1b47c7f1730f08d9ba4a11e8d5cc8420e8d5cc4423f0f4796656e0e09e8f25c359fe5612f2b09746c75c67108f28851174f24751a1ec7f3ad7301049e9b0d8889b46a460ac3)
(br 77
(br 72
(k 8 13 0xeb48c4be1a3ae330347c7593f9b8eb80c1c2f6028288d748eb40dab1320a4b4e5878fd415014b91321f01639d644439c05ee3ac3de3e87a0c335fa3ae03231398793975c4d174f23a20e80a2dfa3dc8ec048ca0e80bf50213f3e9ef011ee80a0efd6a8428f76ac043dc7bb8cdefd5e9111ee75a2693b54444d589a2c40519b1937356263ddc66f82d0482a0e415014b90d41d0521a7ea2301879130de33cde0638d1f7bb0c2f62a4e54d868235c74d8e82faf5ee47481a3abd80871a6f4d06d1d65271ba60ad110f23a454414ce234792fc666f03a388e9ab3b11a4553f6ad3439a1e8aa7f058f880b5412b39d3602754a439a3ea18a7ce627058588fc45012e42071d80b544acc6475351ab313a8b91e45123449ca2d5a691f2872782c35eedf)
(k 9 14 0x11524a6d28a24af7378f73e8f768a5c819014b9034062675925405ca2270f47d068b2823e92520c75c4c4b9d701458f7405a2851114146d929be1b4df638445eec31ee47602df42ae426f052046f905689d4e62f4339f438d0d7bb0c435ee21a517cb441d6221ee7ea1b116ab7d0a4dd131f2354811d466944bd7b8511e6072511d81b7d8e4bc668fa38e0a510de6fb543dcde435a2bd1ee41a048e8e382a6235505119495ef1d4088ec15a22628e8fb251eed10f798a26df889d52e41c444ea4fc0c444ea8297a48c88c0dab2510d262d585898c0e6e4163e83102444ea4ddf2207378289bc0ceb5e8df223036ac4d16890e53dce638d2e26e6120a8109f83a6e10e3f011063ae2648d3f4f4590126e8089ccee3a88a9b0314d86a0288bdc435170561880a269720b271f282a1b0f14543626414bd9b91d71c0c888a6b0d31869c6f76890d1d6446333744c8f94d86bdc1462a0519aa149ba1a5cd35d63551d4bc043ac8fa26cd9b9aa40d1363c15be8d))
(k 9 14 0x30441d01408df1f2829aa7d44bac435ee7c87bc34e382b0c869be37d7a0f78ea3ce30e38ea0a8894b949f4809c6868e3828fd94b0c8090f2532782b4480a5243d133de1adf3a83ec9c7ba02c31fb291078aa1a7eaf443d27689bf05232444c13e98641501689013ddbf1d40a444b85f0e66f16c8d21b11071bbe9e0a67d398d14ccbf713a8d1256839661bdc6fd20f032363f666ef9486a94c4cca6ef23c29897234e6e307ea052eb39d88f0b6609dc4bacc81a66718e325cfad50be2ccb640d3338cde7507171a360a1aa39c14868817e91f0e7371bf0d82ace4e0eb1d14d28be48190d20507050be4ad0720a733b81360a5b478fd77a447790341e224cc28a738db45f20831ce6f192671f41e0a8d6688111248c14445ee818912360223e4491ac12328f9c659a460b332be40e5241d019d8c1829030485c681ced273fc1513252065998e20236a0cfe222f711171c0c818f64b4e5289670125a72a068dc1c8396705399f43dd01418914ecf759b7d729f)))))
(br 75
(br 135
(br 119
(k 8 15 0x132831c47d09d8489966922132835286aa0c4ea5a252fd849cc94c4cfb2b1227094a2cdbe20cb3274fa38532650399f63a434288faf96690d7090d84a249ba52d119a529223e8991d6899f4399aa9111e3587ea5b0935506a50fa2949d6f932cd9587d2441863a89a9452b348690da7ac2e1328911f494c249983935454267639b8709cd3b1d19a8492270c35122443e532cd0e641a95a23d0cd29444b84d609d669c2529ae464a48ec36261334e9a31d354c62f541434d5032cb6023ad318ac2c4f9aa85ca51125a4fa82e103aa525e9f69ea0a6668c74e63f44e9026ac750d0d62191d7b8889f53b3d2166a8918e9945e9aa889111aa40ccd410d53ca83178ea25675b2521f5f227486a443e53a2ce527d8488f13b9993b91a266b29a4265a7e85d1f47c9967a835287d4b49d083a9c35c2c1)
(br 131
(k 8 13 0x424fe728d57b880c2438a02f7a99cc529c2495d703212425d27088b2edf3130bb7590927e4f66f037cb0c7ca26294e1818e50fef91aaf739844a06f93dd86cb0cd283091aa72cec4253a345014954a27a80a4b094cd4ce60a0a750e4ec395334139c2453df2cd1414eb8465884b560292a964611a4c94ae92a61c29d26652eb11d4f65e3f91d0fb3d60be6266b1257b9d27c95b27670a1301496a639437b2ca78e1a0a13011cb259188ea8294ba460be62628eeb1f3014960621af761a6c2f6128e8d13549b2444e9ab097492f1096a9326b101a0929474d5928d5849fdd63351d424990fa68a12425332f10e2273d474fac119a22428a74fa7f7c884be44c839a661261a74a5c34425f288a3a3ad0980d4deeb3)
(br 101
(k 7 11 0x232c3186814884c51a4ac654cb0c2749b91b860208d98b0d1d09b86a32e181b944c89944cfa475094887523a8120682a353649c8122c82a7a991ab0952ba48499a4c91952899213010e666acc4ee02c34e89123a4cb349b23a52efec386826b3b80a94a7b0daaf707d619c2668cd384c32361a0fd3c902a52348093d3ea6626f9)
(br 89
(k 8 15 0x6191331334911222f4e6409aa7911d4d98619d23514b44d87f61a74869014e9ab091225e8998690980b944e9320ca40c74d54381963a811029d4d885c143f5a23f44d40c7522e92264952b44cfe0f2890fa9919a4963a9d21a91ad86aa1a7120a948d5a7c94a98992f65f138481f48fa0a650512f4daf602eb2023ac205a2cd133094751e19a84cad3a3345ec2482b0c619031d86bdc4f4fd3e99a2644ace23fb0c134f238c244cb44c18683ecad31336022649d3f4275fa7f03ea74a2949332f1363eb0626f9)
(k 9 15 0x4e8e63e8c13454b0520a9488d8692555d2f26b0120270a83054ebac4c93752bf468887275fa3f84c9f44c9a2a509d44b865e2744eb84a523a9e9fa7d60be41fd323e886c2522424e50fef96184cbdc4cbe59a3e47cca47b9f21d2809e49184b554a18e94ba486a7231dfaf989870c0466a3a899cafd09894193a3a65040b04fb1912782b454ae91323554a8187d29582f99ba0c23ae95299a40cf9708731168b8991f4a592c0dd640480b9481be5862670120c80cec1f27d0e9b1a9506404a0a5e282bd85ba4979aaf73e4e70910168932405f2cd0e6eb0998082760a13a639ac05d6275092027f7cb0e5620222d2582a12eb25214b410e68d82a3ae9116133014e828a74e12569ea665e4dc98a75fa1f582f989a3c435ee758fd1f2d110584ba6921ee8c9830920aeb92885bf4f93dd0648c8313aa988d54d1e7326284cccc38082351dad9830d1d719246294e63ae3260c9442d536f9ee7ca0c9a911918e9909113841c32da9a474120a72c2c39a468dad8759c35331e321e48360c069e26b0142484ca440e4b0d12d5ea3a4748d8288ec1652e90bda98a0a053a415befd08698ce14a65e2347d0fa9d4e41f53afd60be62630ca9986e124b0308188a0a52a3a23b5340dcafd0bd384e68992941480c2cdf0bd85c9606eb1a2404c32033320ad18183ec4c99c743ea1ae160be66e9b)))))
(br 130
(br 111
(k 7 10 0x294e13d4c31eb0310d4743dcc6244bed5048b55d61231911b217acde063dce94050d05f94a323ae1a4cd2180d3e169b1237b8912049d0eb9bc74869014eb0c759ead58bacc1831d245394d93923a9ca5ae9122eba78a0a0d1d08d4dba4a792d475399fbd58e4cd012aea7ce41234f9cbd61a2cc2ca6a83112a08e13063a47501469ac30d1d599393f5361831d1d68d35cce6f13)
(br 123
(k 8 13 0x41c2c8ba16b32424062e42e334324a7ac0c85a86425060ea4cc25672b0a48e34332dea2b71d1669f839070df2b13b92a42958c38b861acc9b91d86029d20e264d130cfe1869b20c489864cacc4d906599e480a56d1a78c3266838cd95b453e2028ebac68932f5132cd1329147c34958379874f3d49186f95c05362249d659274843ec752550d231224fb0e0ed5090bd4e11c261ce4ea1c2439863e94b170ff234193b11e0f93fc969e732422434f39bd4a09a2a595830a3c524830c3254d822a8ca6a3430a94be112e11847161cfc909c24187d17c9ca4a6f0fa495398b9fcb34f8e8929ac832944c9a221268caece839cc3851d40c849c28ecceda233334ee825f13339906c34f91922f2d272689ea45cd11a2710fe839e8f5426324b69323139505ea354fd84cac2932da6871525aa4650d52672133adc65497ec7522e3)
(k 9 15 0x3d5099fb8c7ac0c469f23e52d3f69e0fae31065da02f93d42649d1f6821863a1ac9b46ba67f13083a782cccb6acac9f9833774859cad3719659d3dea1329f1379fa6c186e93d53ecb81861ba50d0d65dcdc8585f5d8d626c6b20d8f3f1397a8598d73731dd20c73fa0df34f898bb1ac4de660de912769e9b1221234f1fea21234f9687f4eacdd72706591e245671d12b6a812252a0ec72b47c242326b42e7e63c4c3463a2b6236176147889245aac37490d122474de434d53facc81831cad861131d0c374a1a91599392730d89a3dd617c9b98e6a8d53fa0ccb0809fd3a225aab312da6903122b344dd620737177431d3139fa3dea2949112d91a564f52d48c2440884dc5220814894b3f68c744e51d9fb0c4e8a6b1cbb96a128188317c61aeca69aa74c7450456c7fb1d865a919fbd5c7170244d18ed2c898d18e83e98668c751348cfdc60345232dada333f068b8e7e204d18a8d1202689fc26d0268b065b1d14f6389ba731d0bb404fa38d232d9fc4c89835a7d1d14689d04fa5050b27d3244cb323b296886aa249126d8727748689831d27f131c22649fb0c7f668c38ec8427cbb2f87d344d650c6b2ccfe2cc7094a6b26d83277c9270d53e929688891c6433f2742348f354c2274e21f459c5cd148cb4359324a5a22348b0cd519873f0de4fa7642136359bc1d501469322733f53d225f0c338a7e5b5b24e2cd139f83e933274e830d0489c5c5291ad113e23e8299969fdea059519867911335889a4490c069e6f13a4065a44c5d8dec3ad88b8ca3c51966434d553e5a475014e9fdd707)))
(br 140
(k 9 16 0x9689a5ed14689872711e34479304489032d394bf1d13f08168a2e918e88eb048b23ad15284885f5da3b3f49d873725a8ec4c235862f484a35362ec839c69f3e8812352249c355064251f1752888a525ea6c1f63a70c1d1772c0c81a1210740af5c30114f0fa32d872711383a2f1d4084898259226474c38ba054a144a53444d94a815e88ba069110745d22bd728a51094fd4b2718627d4a30d096a861304913444fade3447d086c39fa063b077184899a61acd0326e40848a06222457b136fbf44265e2028d1031d07e9854a46d0497a72e19f8a5385299392920448b84a0a3a8d6f884cfc6a92da6a532f8581aa2366f474db7e0611a2063a24f31504816a9c2891c63844752f93a0566910fd639964fdc638c4764e81418404c28b1230947a962ef510b45c81a1680a2c489612462f094790321229a8ea04e180cbc94a0685b7d361026ad2440c4c709ab0925f015984090970c74404818ea344d91d4051ea5252868a0c2d362027f599292c68ea0472a12e1212a547a460eeb0918889f26ccb4687f20e9f5286facd7a14b077091d23b0132c70a0ca08c661906658913950123a42d331ca8ecfd866897c83abe30e9e6f23adf4d87d38417e7e45e9e4f93f53d863e9234adbf1d1bebd59d150224499a3a66c441f49b8ea048d09aa3a61346e21067d20220d028b3469a4d5618ba9488a024891d1fa9140612bd20e2ce2e1cab354e5ee14789b32c6088f2352230c95b7d1740c7419672a3a9b469121be9b2cc8f20ccb48c448491d4d89b0beb348af61a1ea84cd49989193987110999d52220f3f6189fb0e9a438a6a44818bc74344c34969a4266a1fac31874d8e9098ba9427c246b71d2f9174183d9d48307d9fc749f92b85c6f7)
(br 150
(br 119
(k 9 18 0x32c74e12027d0e93e859a67173291e3f509718869c47d2c30994871c262214153d174cc999a3537e9d31d2828bc45024454121b331c7091ea1ed1d71c5dc207d83acd7a45daa912463d438d5484a22d1398446127d21222309689cdc6445171cd0d2227aa3ae322242d119b91d0d129f2b45e1311719f5468d102708e10a2328e2670e1424e29f2228e97a593990e4751122280b84fa9d202247014adee3accd385135d8505d689c1c405d665858949f4809137aa122ee1a8d1119590d3d64683a7c869377599a84c2ee244d1112345d137aa02889133d61a8d11e2ee534121a83a7c95901203077599a7ac2eb621b3525683c2486b85820bb86a44808318e6914060eeb21acd2021961ae10f72ee0f0907d1ceb60c27321aa38590d7bbd65e9912b22ee3262b19d6a5c1e2a2c24a4b30722e266830b44dea25723257172825dc4c2828b9be99a04b31d7e86b2169199442cca4307ad34bd8586fa66fd8e9644e91e21699304cb358086b344839a3291823ea747b8917a8f74cda28f282709a222f613f6e21f4611c25924ad1a287d1d485a2e5960b8e12a5)
(br 131
(k 9 18 0x4764280827dd2e33548f309a257c88cec7a9d71738a3423d2130a0268a94718bd1d4749c73f2f86a97a9b3787d252714f91d294d52f51147a443dd29388bb202f73e8bb47a6475a3a8897a30ccb1c5aa1aa71cfc8f0d57aa7d1a2447193e4798461c04d1528f73ad337113a186f594929475c645d110a571d04d50a53e9a31d09920576c30bd18e3a618f530e521470b5051d638c36a88ea44a571cfcbe1327519a7ac043a5c6404714ec744a50d31d466586abdd36355110b2689d31d71a44de2947a899749f47b9ea1bd86714f87344c8e94ae31d21bdd6c347d6c7188d505ca808cb1d31d23a91b950111d404e51c6594682f63a7d488c34c8c31cc379869b4097e9e166719f43e8e3529ac3a63a20602488bd72a6c3a63a8087d26dca22671a6d226f0913a8fd404e923ae53c874c4cc3408e330c638a571a8cfa5f9f8949cc751326b14a3f4e98e874a025121275888f53a65210b3dce65f1ad327d4f8859c6912ece51c62ed863949b5b2863ad663d4e961cdc72c9474c4c8e8e588c051f451aa164d18e911475ca0b311ae38bc75d2c11414c9295187365839a34354c268a02a513a27ce699358eb1ea729cc63c4d1e21c469f4911257ea95c6081398fa9d109889092063a5ea45667f086a44a50d188b351d23a50e03091a2909014e8911c5aa86b0dee1172763a8122ea0a349b92213e7320289a2d1730d0223da2a510230ce226c7148b544069a94872994399f444e028fa0a65ea1094dd0c48acc7aa0323047a6576c32522ed325ec4dd213284d0c9b9211c652a31760bb84a64bec31024c93748acc21329ae97a132f5426e3131712063a48571528e5485325ec05d72f)
(k 9 15 0x97a6d2b1292ee5e505bf131866f909187277182058648c348e986e926ed1122528df23d872b8b86892f4daf48e92752b8c4e4a0cacd14c8875e832a052b5284d984d114599a063adf89bf4136eb12b4db7e1626ce117a70d3c17aeb3869e2a6bd1535ebace14d9a32f1114d91a061144814dbf54a2133510e3ec453226dc2df89c0423aa0cfc94939294814a4e1266832715b1fd4a5053227280cd51d46b7c294754a4e1202993f8753850d4a6b72f898265672726a6aa822828d356e2a6884a46520bf454ccfc6a941a689118681948cb0e617d02535293eacc5990189a3d332f8592b10d4c94a216992966e8308d356461d4e51cb3f61b2c216a0cad324348e8b190e5e8123d22b30e24e8d548961534d552b8c74935506562363a5dc4e2ef510944488b464a23cd508f28b2b4c87119641a45ab09132408b332d3a4788ba44816ac2dea32d5b54c1714093a9b88d0c4787ec744093a47c453733167230a79be1bcdfa2d363b2b8087134453c8f32d22808b3688cd2465699099668a7acc8f48881186914dc4465a5642517136c348b5442491598379a2914daf61a1ab0d11a23acb4954a1844e9c41b50638a45aa70c2430dca4f93a2bf3349d172aa99a2f4f48c45c6f7)))
(br 119
(k 8 18 0x9122470a526a91d71cfc3365621aeb80a3a792224fa3a11d32cce029d1c2282d57a8bd3863af727e454fd434e33c9ee37c889f53a37c85a22949153f5c73f23a8a91d7ea1a791ea8ebdc86a3a1f6427086fc74e18888e9f6029d1edc48a9fa4e5150ea48bf5be434354f20cdb09e48ea74ca68c06661aa98c04cd384809c6505176abd40de3eb8cd5a0c75ef5b22a9f9d637eb637d3f3ae16404196029d3548ec366610139a742f63a7a9d6d57bcbc7a99a2f4f93e9213e43ebf54a204d11124e91a409a28729444b846fd0c44bac38c9d2050e42cf75e9f63a0889c268c75123f54a6510355121384d18e9e48d3a8f707d409a2cd0fd454faa54f8e10e6890fa42cf7408f768a95064fc868b37e9e47e8df88bdd23450833e922435be4044fa026b2028a8597ea0d4a22af9435c2c1)
(br 111
(k 5 8 0x61a129bbf4f71039bbd41cc3a9ac63a1252a0dfa1ac4a612837ac4c212738988493b137a9eeb3)
(br 151
(k 8 14 0x294734349d0f29fa123acf93d68a8697c3943c9cb039ba1a2ec632f5aa212a5070d050939bdc264e644cfa70c9cd7070c6a69095e8759eebd0cae18e83de22434f56ad7c4686f18c5f6ad34bd1eae14886aba49fa12f53dc8497a7497cea13537a7488b350d14a17d1b4d14a355221026f4e98c34522244de7523a31d3766a1a4eb847489d758d57baf6029b1f2244c317b0974839a65ea8387aa03578980e725839ea80a041864c97b258389597a7380a75eeb327a7c9097a9ca3d69a3a472a12f53a90930c81ba466be4434d6f54c8a5a4f0721a2750d80c0dc2cb)
(k 9 14 0x809ea3a5013d56617dc7171f2749ea728cb21c5f7e8f95064e2cccb40613070b338d1393871a3417dea75b562e24488b95ee0c39c9d4719ee911397bc047b90971b960e38c7e98638cf584c4cf70d559909394f771c5c7e9ea8091a395017c889a34d58b87b35470be64a1ca710f6cb1aa5f2025d9ae13073fd7c7c9fa0e54c5fa1cafd8682f996fd748a0b9465c25eb0b0a190d88aedf2287097a909445417ec4e4e1ca13b411c68d122d584bd47a89d31cd584c046a90113af539682fd8b8529ac72a125f1ca39602394e90e598a8301848849ca5f26dfac7196494cb8483e4bd9289165871c24bf1d7e838acc9b1c6cb1c6ada8a5f72d2c426aa708fd748b37a85f1c47c9d24e8e160cdccb8e88497d762cc9b13a50ce3090e13593d38a640f24c5fa6f9b9967d72c9e0f4f032c9b639c3017285d8bb1451fd328363c4df223b131862249b85868cdc9d17ac789bf465c0dd229ecb1321f6833710965c0c419763445da668b130949958629ecb44c7ecde8217ccb468b36ac5dea202b306f4dcadee44c4c87d2668289a1242484aece58bbd42666e0d1ac9d431d069989bf43f5431362fc9612f771cfc749f209da7acc948fa4cb2dea24e449097ab2e067184c9cc68932404f5408f54eacc144996188352498a865f0ea444a24cc9612e37b90923a0d6d1668b37a899849cc84891505fa212e581cec51491133417bb0c7b81fdd27b9c566334a53599630cd1adc9c20292bdd9a345ea3d4d1939271cc92a06a297e121d3032ece313d38922f761d7c8484cbe465bf69626e1f4e26b212176997297c355eacb93d3e0e9f))))))))
(br 130
(br 70
(br 77
(k 9 16 0x44cf52273f22679817c6f9b91d71cfd463d489ba4e36388f15f95a6e6f137519e62733789cfdd70717240c35bce6e31d0934431dd2799d74f2f90341cd51468190760be4245aae91724fc6b3066e99bcc4090b1733348899cdc79ae582eb37860cdc83a6e41ce90d19bbcd82731d2c74fc9c27307489398090788982196a7c6491c1d8e484484e6919870715d91c05aa4cd0727699a4f5f0b9474912f85ca452b474306670137d3e1a2231941c27ce72323b0371bdc89860cdde60f38aae53726e79ccd1649ce9084a1a913469693bd449e6ef313f8cb8d4624e89a3b5b2128eb04f51c689ba58e4ad1d38c95a76242a6d7c6f276662648ed34d51338ea12c1ae9cc4888cb8cc20c18ed349d3d4e74b0c33461a186999bdab2712320d194458ecd7b8910cd27df2749e68ed7471a6ed10f94f87cd363a79ccca189ed1dd26ac26071f061638cd44cce29a0642582405113048898283b1c688c14766661c35ee1722e63f6108f9ceb68186760cdde64243061240cc145ae489a46998834cd2344eb68190960b1dd24048491345ae423b5b79a2681cdc89a064cc35d70f20244c89ba58e404418917aa031f44daa08348c9c809831d3d42fa024e626eb868296428fc0c4e94a47e7e44d1d60bcc8791335a8e43448c650199bae6edf)
(br 81
(k 8 12 0x1c43d4eb38c34689f23e4d180848bdceb1a2f5868cd3d47b9f58e08631cf23ad82add3c9f4fe6e5f0f58b87d244a57b8cd424f51227ac34749f227dead5182849d27c8a0a44f97ab1e3e1a26fba48b9be689f256cc179c741d327689bea5044c7de6cd28256da217e2e45e0640dbef59ba0ca08836885069a7498471083d44e274a444b5d2d18e87cbdc3e881cf47bc64bf3f0892f827cbe39c0ce2454f941c7e1225a4fe426114a9107c9f490a5a5f9f9c5eae3)
(br 79
(k 9 18 0xd10e70720e68c9c46ce618e83292418e2738fc244dd1b14f5050220d0330d84d18f90f8087383b3414a609cc5c87f5299a50509344e68395884861236cd23273a0a0e3e0b9a09a2732869f8d5a087348b0e0ef70609a2739591b23b3726e93c1d2223e83a569be3c4e66f711a232cc377060cdee25d4241ae6e41997270df34502404d1304a33b52853ec288817d02488c3612268268c7c7b9be8da6f0118e56e6f0766891109294c195a3e839cc8ca3e83a2d72f30ee07349da26fcdd4a18f2b2071f84865a3e83a2c31c91c3cc1959038fc25721075c9ab2737c2463f0361ba424ef337c6fc0e6e0c741c9c1b47341bde5665861c0cbb06d5d8e68f0fe4598e838f82eda32318e2ee4ef324e2c727a09273dd1b689cc7b91b4fd76c383bd4398c322a8341cfe4cd0921273818c341c7acdd7647437ae4f5106246731233e4e6838fc258e0fe832823e6124794a425a2731418f8714e87148b0deee3)
(k 9 15 0x96bd4c118243a2c40cc141a44334eb0d196bd6b6106d144e063ad827311309141c7e06245823d4659067d0f541a3e8399620e26733fc6c83907139839ddd61fcbb272917ac342edd6848202eb969fdea40c20ef33ace63ad773723e3acf93ce0f6111b7c8f383b459a8f08fa5683748a0be42568374a462620c749832b44e121e70766b1c7b9761fe261cc9fa3ebb2464adf247d118a9fe127a85f2367b9fd0723e48cff1548b8c879018f8344e661c060e37c21e1e6b89830e3e5f0d147e963d62e7f18289b7d06658bb122609a2f31cc346068f874b461e83065ccd038f8f33ac609a240ba61e8b15b226245eb0311374b0506df9b8748838b8c184901619fc839ea8087f22683c3d1f40887a3ef360a2d720c260c4d0720e43d96f70fe6f8cb81a26f50fa459bef363840636758d1799ee61061399e6c707bb44e6c10c730a02236d1799033ccc344e1e419fd1e3dc30922c707720e3ebb0c24091730d2240cf7689fdc6a51163dceb378b93f88b878819ec731ee39a066f2262245330d727f71881a2c52c3c21ec3449fd9622c639ee759826f1c649e26196f30e666c060e7f1d250466c04c1898c3294cd83c3c7991d405d6205017ab7cd61c679b1d033ac75895bae2e2e4cb939fc66a06938e71f14a1831d424b9116a57491f25b077992b75c3c8e9ea79a02df3b87ba06759c4c10eb89a0626509399870f172212733890988bcc279d6668e661c051e9d))))
(br 65
(br 82
(k 8 13 0x3d616a340c7a9727f10b81a3c476065db8c5c99a3e48aba4f310948b8d463a474ca49fa5a84b8d7622d0930c3e4f5719fcc18d8e93d43d4e17ca6460c9517129a1a7e3d67b0981c7c30491819375189bba4f55d868bd4799f273a78990994089960be45d90248982e93ce3e11f849a2730b9226123e9a2a34f8f53e47cb4430e27292e4ff2712221270cac48c7ce61331f66895a7c8c9a28f11e1b4ff4f0709cd2733682405871f8d8c307f95a327d5c89cb84d11a29ca44a7a329189f95881384918f9cc8ba4a68c0dc6f70911cccd23e95c6c39ae5ee244c13449f7989923630e6f13256d11a27d405f207395c248e8c1a092b44da32911660ae42073b44d1622cc168cddd30f2028fa267a89f3f48ea4e89ba46890248bd652122f509fc7522e91875b40c4f8e98eb066edf)
(k 9 15 0x81c94df638f945982810da338f70ea40c3ce64dcd56f82f62a669ee4750923b2581c7d0f26e44daadf45a240e66f938e33454f29e6f7b879c9c71b1d031ea3344ee969399b41a6bde3e1418fbcc85ba428261d363e86bde1e4dc3de1a6394493ab68fa167ba04898f78fb55be911d27b9c61447b2ce3e4dc3463ae324e7bd3c9587ac5dc67f11d2e4f5868f52e4ba0baf966c7c66a3a344f7869093d5aadf4487ba2f434dc475192297ae31ea79917719277bd3c74a2e3a6123d4a79ee7d6a97b1f12745c3069ef79582c91d4ad192297b3f7187ed3d171d271c5470b066e42c1f4b23d4f740c8ad52f63e6f1d25e98e868519b847def1d246f56ab7d22a311628c7f22c51916f31464fd8ee30a31fd66f73e838da27e8619ead5186e33f4869c6d12a9fc708504bb3f5c89f984df11b2eb459aa326e869721373f3f5aa8b44a7c5198e31cf72f873618f524ee94f8e3448f3226e923e9fb8e2a22a84d5c3e99a44d8f3f0fb0f18e31e13271c266bddf23843de3ef51c663c4c7088b0d17b9cdea146f33dd9a9f1a248a263dd9a49cf77ac2c12d7ac7d76435be7bb0c31e2631e4e3e9277a83ec3c71bddc247c63c9d0f21af766be6b61ea70b8c8f8d14a4c7899c7151c64ad15398737a9c231d0d66a7c8aa1a46cf73991e02ea25768ac7cf771b0c435018f8e31fa7384886c9dea2025d435c22871f44c86cad9a30ce121e38e3e23684c3cf7959cc4a656cd09eb8e3f1512b8d98f273ebe4fe17b09334f5112749093862a9f19a70a2619a3ec7dea1c6e11a3138a8f5384caf98190d216911fa858a0bf43f9763998f3d7cc4d0910d7cb858299))
(br 55
(br 78
(br 96
(k 7 10 0x15909b9ba4424a80c1d0e2249ba4a814dc741cc9b92c244761a9295b4965611e4dc74919ba024749114679c9c48a3a7383bac8ea3e8691f41ce241c37e3a5051d83bae6ee112b47d077b92720e737590747de63adc2b9)
(br 129
(k 6 8 0xf53ac9b2b6474f5619273b88138474a45371f21e3ad223acf9385110d54467e75a4537130f53853e27e7b23e9fa263a45d1f4dc89cfd22e3)
(br 63
(k 7 10 0x2e44f9c50110f9d90fa7a4f231d693bcc93a7e87c4c878896fa4e6393907d79c9c3db360e6b0b98391712270973076390753c23b4b4e513490738491f61c944f94b4e512b97bb8c668e63362e1c480ae60e4747993f8ea0307758c32967d1cccd2e61e475012270f47dbe3d46199a3ec943350270c4c669864acfa711d270ae64eb3)
(k 9 15 0x38c1f5c643d073ad1e24675c2cd54d944388839c6711d713489ec9b873958738386b42c75cce261cdc689074c3d1e282f343c879bf013e874c3c95bac89b7d12b313626d1338c1dd23233d9f212b28a3c9b7585ccac4dc7c6f8e975cdc5cb8c88c4d12172399d68f0f33a61e75874cdd136fa25677123e838eb8988fd2d331ea7bc8d3e1237ba2ee341d139c871244c71ea70bdc92c9c39a4eeb95893a7c49d7289d0438be5e63847ca4e70c7c75973071c248511928e23a47bc1d734f0eb26673289c31387891a263ae575722675ccc7a9d63acdf89cfe0243525404172e987a02b321e7b9d626c9e13725166505d6b9938759c30f101a791ef739cac9390b7587bb3479bae4a21e730e76f42ca0912f75c87bcec51cfe030720e53d8e5bc99a574f7bb8c1ce1e638737593f6fc4f0e1d72b1bf1f38ca787bbd439bae56246f77187337e3f490eb3a4f5a78e93dc74bae563ddc6b90df8f8eb48d33a78879ce570121e6384dcfdbe29f2737dd713b894c8398e87861a9e9b7b82460ec743c478894dbde7228c999869b2ce4e05927e4e87acc164919991f43e829b028a7dee474e127c9187a3ce62261ec898fa6c759863e9c27aacdbe3dd2709fc1d4f7b8839671d49d133861e4f0f951844e7e9cc1d8e41dee44d0775b348f84f9234f47e4e13e8f1e648a034f13647c7dee3351d3844891e44ae483a3e899667d0d544966405f270cce1e731e68790f404f38f8355129b89b7ca60e23ba4428cfa3587b9f5c61f46aa45363ad1e5108f1dc749f471489ec40475a64fa3ad1eb30cd26c73878f544dbe41c9ca2292a6c8f24a88a72e37b9413852175a247b5b))))
(br 76
(k 8 14 0x4ccbb4a4c71768f22e839c289b8c2cc40bae52638bb245c6530f53ae523d4e1102eb9b8e13dcbb71d6c225c67f122849c275b043f47d435221ee8f31e1223e2049bb460ef312583bdd9a7081ce4e7bc1c39a1b23197037a8f7384f571a7c749ee759c6121849ee730c738cfaa324675a0e31e264fdc69112744dd241dd63de1a639c7872987d1d29107d434fd48c4c939eef5044e529b9f50d48bac7b91375b36b6334f53ae0609186bad830b0bb4045d89b33a02558990d75844de6871c6fd8485d435ea0671c6bba697493a1f0d7090d1e71f2730721a4798f131463ce07376687331ca318e47d23282f31ef2b719fcfaf9)
(k 9 15 0x799ef070f2b322ae322e45479b064e1732775881b54c1123949aa30572e93ce3e4dcb905cd05ef730a23a8c72bab92730d2287bae57b5b24e38875a4e659b8eb8692d3aca7a83275c893d3d8e7727e1c61a6385ecfd72538391f53c2c97a4e48b3f22e9ba3f150e27085067ef75cc1dc6911e67b83eb8c83b34719fc8b1e6c14083563e384cd30e6e19dc6bb065b0daa5c83e97261bddc67f0c34797230d968b4490f0b935546355771f1ee3cd039b90327e8abce3e8f11e1fb4f346461d4639ee7d5183ed04d1798e927ef761c1c1c47d9b92d2134b0be51cfd3340e3e4b43ecfcc78388fa469997c3eae4619a2717bb8d229f07322c759e6c140886972216679b90d2e5ee731724dcd536b0465a1a3ccf73ad720f381d645cbae6e1be7bc44c16aa2d12266f3182f73ac839d70d20e41dd614195ae5017bb5481b8c87a0e3545e99ab97b87bc1dc763080bdceb6a8808daf7868cd5c847d238ca06f771d3489ab683879a2727213038f93911f49e82d57bbd4a5a063ae0e1d7131d275ae64e172e9878d543466a1ab97bc2c8693f15f75a7f336a90d1ea80b563edf1e6458514549390b38e7f07518adbce1e11f79d6dbe4ccd130c6ab7e0610d6accc9c9ab0b75893a3af3266eb60cdd229b)))
(br 77
(k 9 14 0x242eb20ec710b475d2758b92673779c9c38c80a3b0d99a4ef70e312523ae5ee38cf73ad4b83861116b91d679c9e6e41c2664e4949966bad03202929aa71bdc4c8c244d9ac72fcfc3a9d61c70726f1340d8e1031d4ac8c86a9d65635475172818ed2dee8f0929831d267017c848d4b8e93aa322684a3ac72972740dd2474455473f0cd9bccc1827c9ce6f2723b03798929831d11d99a574d1e63999b414ec338f67c9aa4346d0c7a0b34bf5f2561c2a0983250c6b917e3b4b0709831d92a025c866c051d23a6aa44bf237bc7c86a0685899d5c6acfe2647452983013ce3e1e7254046ac4ebe0c748c648ec3442cf78ec9474c7e961aa8ec4c899aa8ebac4c8304e72740875182818ebce6edf0e13058e3ccf91e681a16eb9b8434ce751d6811d6948f33e4eb3866e63a1a99268c13f494ba4c30eb0e66fa4ee9948fd3066f411e6283377ebe6264844e87d4c89d31d4b4119a812c2e16589b8a5639f50d3347092566885badbe9d30602494f33a42754a33503410cd759d30b30d730f)
(br 78
(k 8 15 0x20f2721c518871dc7b9399a38c531dce61ec7781c7c999ee04f2e5ee75a44849d68ebce96166f720279bad9a23a92a3e4744f25972f7398f3246068f20647d13668771e6b3938f712d7bb3471a3f0320e1d2b9495663cd97272d849d66b93342e47d59bacc311e28e0e1c4b941d253a566494c371c74ad8e25ca4465883d454192bce961d67cb3440c741d76192bcc3dd9b011c622674c9d6649cee91919fc939721273360e6b24e7099a5c986cb18630d9a1865d5c866972529748193accfe0a2174511e9cc20e9ba028993df275848a3a849cccd5992c14cc32eae51e2964750939848ace4e81ba420f518ea82f30e233602f909959a9649cadd2ce64059a81bacef0f1013b88ebac8e9e71f13748ba5130eb3bc0566df)
(k 9 16 0x1c6404f383966870df599c623a70c3470b8ce237e6e4dd0d3544dc758e91d70c1c174758e9c2e32f88ec7ceb08f97682f35ca244dd668388cc25c6246948bd4365b0720e7305e9fb19434e9598d183c9e9e24eb323af30be3bba41f612354e98eb8e3e0579bacdbe9105d9e7072f8599fe2665841cbea39b8879f51d2f45ebacf35c84dcbea31fdc638c849863a513405beb31be37cc3809dd2223e83a02899971b4dc6f966810ee14e1e6f9cc8991f65b1c65966305e62832743dd2b918e7b892bdd173f8f34742ecff25266e98fb8d0e31c5061eb913787a0e6b0cd8f9076391d3366e1e71f5c9dc3e50387b2d16a50ee43ce63acc1328b33ac709d75b3066e639c61ac799d6772261ddd67099447cee73182c70912ecbe44cfee317639a126690170a3c663a46fc4c899d271a07093344dd0143d6617666a973f8392d2030d47bae1621e5d8639dc8f80b8487a4e155d62ed2743dc30d22684bf431e1e504d1798c7809f431ce221a7f3590f4acee3ac75a26bb23e89bcd1ecd7c877206948759c32d9b99465a0641c74c7e5237d1f9b9cc3ad2246ceb809375d8848fa1f602f93ae1e8f0fe5db8d8699))))))
(br 135
(br 70
(br 77
(k 8 12 0x2224ce626d41cc1183010ae97b1d899154460644c5130498982e52231580ba421301919016183063b0740480a3e30e0f115c9072671112388a0f0963860ccc83b0e1af71729ba0e13335808a0a9aa7c06461333726adf8184f612bd075a3d4c4d6033723b0d89bac4e98e8687da6831cc2809a33910680c448090689b050e44c731d6456269887366cdc19d9a84a628389c99e26c71d64e62684a630d4cbe45348ea2cdf8fa26478cb44d3a304339161831f6fc44609133ad1644dbf150c13ae324d6264451d83c2572183192628ebe456ce6476666fa3222e0e334c168c466ef3)
(k 9 15 0x60a1ceb30c3b99645506912023be2a8386b2027775913335f2730eb26aef848eb07775b960241cef44c3b9deeb335f31b0f38aa021f5f21137c8f94b4e5839ce1261840cc380a267f2128a8a7a57019a9137caedd641d111414d5df15242eb0fa75be59a8f08374907848f710683be59a22483c54e90834399a3ebe626c703066b137781adde3b8c147cd4359313b91f4d759394c43890f0921298badf30d1aa5d91623f2321a2663ef90f37cbbc778d580c1ce60a6ef0facb1d27792726e73799dd224550321245c1c20e3e11e7383bdc6f922458e6ef0734ec0dcda39d3e224666a3063a262ef1171f41e2af35c8425071f2030722aef20e848b92c6ef41e2af30e663839cce9a31c3b91b77a0e689cd3241c8dbbc39cdde6f96688ac0436a32448910d5809ae0ef761a7c1d279c9cee5c99a49cdf11d4260e424df7791d1d242c24df89a1c32dee75880a3b33778ef40626227090df77c45e6b920e88899bbd137ca02cd3590720e77a1c305de404f383c246588489ebce22c1778f383ae44760677bac3ccef609d67c8f32153940e0f134591f091459323ad1d425cb072121d70117311426aa224f2ef32c7793335997131121f2cd26280bad321f29910772946128f3982026b83bdc83bad869d1094790983843c262611f4d0c347cd60220c4ac61c1e9a4accb9ac05ee1828745c6f86fd365a45e2a10e530df6a9cc839ac048dac21073560c25de4048b88332e3284cf43bc836f88f4de2e0ff170cb3be2e8b6ac5468a2f1d74823cc268ce42631330a02d508f89906c17c822e3edc502205824dc8f68c74898c1475df0920e77a26489494658231e6220f273ac77cd6c31511e3e9023bd8218247c753568be5e6a5))
(br 65
(br 82
(k 8 14 0x9bd343466e4da2626d13929531829f9eca48ba26d5131a697b011026884deba1cc8196c65c20e647c2444ea715349153a474a2b194f874a444557240b044ddd2d18ebcc8d9726a892c2470c6496a6b0139868c059af71633562a3993d475be12d84a02690d2df2c689c5516122df1324899c8a894a172b133418494d809cd9a4250b47494c4c38491849354ee03535d884b7c9da26bb1e670a271560bbc3067a304d18e8993459a2c268c553d1039e8d18ab04fa8093d6abe41de735d92b44cfe5051b216618c336ca4d59884de3a93ba45da7666bbca8a831326e56e9e3ce265dc65021947323c3b9134eea681102d5809132832b4648ca5615ddf29119a78cd2eddf1b1198e9164c9295051d6fcdc8bac2475177987384a3c84a62898df77b552216c9bc9c3bd13409f31540c9b9f277aed82fd)
(k 9 14 0x30c64d107bc64da4647f2223ddc26a9b43dcfeb33eae47c87f1f2c7669723342159b55709aa890e93dd8e3a4f7398850e93ccfd409c2911fa79af62a0fd4b4c748c44146523cd728111f464b9799eee10b92233779891204c77eaf4da2f45ebf417a8edbd1647cadcdce6f31c28e91147492b858e86bdd124a4b931d1d0f33dcfd888fd3ccf78ea0414d8fa2de60fac77bb858231d0d033b366e23f096385186a25f29b0fd48911668ef3f6528d8ef8688897a9a9a42370944e0244dfb411369f638798f398a6ca98f3a0c4cc31a2799310e6d177b344c5363f463bce2623e89bcd9a3cd017090e2a38498a12bd0f38ab3489a6231e1210263d059afd0cd385de4d5ef0d448fd10139c24c3089c55e67b87384839cacd1808f742c85d6dfa1de7b9a47bb0e1a91598fd1ef0d1fa79c9c9a87998efda0c4c2ecf73f51e3dcdf6393586c243e91322a6f976ef9689693eef86b858238484cf489a1219662fd2628492b70c3495937204c7a0b344adc244ce14c61b010654288a9fa9e994ce44ca6c7d8e398d1084bf6571b23e95a268f3f9f5f299))
(br 77
(k 9 15 0x1e6759d20e72d19dfa9109d749e633461b2dfa25a66d04df13a66c95d6811014888f31e124249a3ac8f1cc60b1c759d272ca423cc780d34fa10775c559a0c798c04398f39b8433058f414a5fa4a4e526af725244d019abae1a991ee455e61025c93b4d25a4e99af78085cd3494a75d232c37d3a63861aa73b40c041376fc05021cc80b7d3a3dd8f4108165ca5faa51a226e89bf5225c88f31cb9609134dcb904ddfa6748acc89122eb3a8c12e4799d27ecb44ddbe2a29d92bad0231c3ccc1505fb371d27e931204c179c4c74ae54b1d196a6a0e44c89c0c97a8244d258ec1dd6131838bcd4e271522aa0c942826da6892d4e5b1926e89972929122e5831d7991912363c945352d8c9078eae5ee41c5129a54c9d9aa822053597bac92a9602e118297899a69fa688989f60e262535c24750d40a748386786a649a1827d21a4291d43582435332f13a8ea2af3133a889bc769231d15a093351c47d6e62fd898a69f44ca6acd282948a598bf50d6589d33497c34435324ed3602f9)
(k 9 14 0x1f4187291f27331ce27794c3f8facb1fa2a6eb86866c34813f9ac399023e489a62fd1d67cc34cab31667c83a566435f2738490710d77b04808fa21c7386be5c21e7070e6f9668cd101969944899a8107d4b602779cc1df234a477cd4d22cdf30d759dc89986334e140c96bcca097b1330e0e3847eb0ccd089c35c261c04729f5f21f31360877cd4f942c7c90d3366b1319a86c0c969f2f320ec37581f30d29bac5b26a61a167c9cd668f075c0522224b91aa20532354f3839ac5c9dc6a97248accfe0fa96c04358f39b87c9f4fd808f31d27994d73072421e75d4548abf4d7131123e87d6087eb04d62e4a60e72317239cccf33bbbc40cda9692d3e8c74a4d50ef4b1ab15263037eb2d16226d52e4475e641e02770f9329136a83b8a665226d50ee29ae516172530a64b51d35498a3afdad9dce6ef11242cf93b8ef29827cdc7ebbcca20317494992025340972405aab343a9484a9e6684cba492a3ef33e64e40442532e93e4e6122fd2829a9ab016f89287384c1c8e8d27cc3437d3301758c311273172ef1de37c4c5de3e47cc05335b20e4cdde53399dd0e207011d6770449d6df1f2cd24e6f8f366d3e2644c495e72723a7cb360e6b0771f479b35326a8f3709033dcfd61b2c3e6263e5861e6869d230df23da5883ba4fd22692bcc3ebe64e404898e280be59a44d4f3cc4c4a9d0626fd1ab016faccfe10a669ac3e49ec30f38ea261a6126181f63a849864fa585b428f966acc384a240483945f24485d1a475a64ee5e8425f251212bd1d6262f9618f93a61299599cd1e9d))))
(br 140
(br 70
(br 81
(k 8 13 0x40472a1a505176391b808f33ace59b97c21e123d479c24be0c2a53d66e49c93c0c83bcc88bdc3de82f523a8192724f11799eb373eb8c3acf36f8c1378eb1a2729bf033d4438ea5ebdcf32f8f527ea6887608c791bdc47dc6f3a48eb1bef5206182d1888eb6fbce6e1ea799d66fcdcd580a6c9da4e38e1272a02030c7dab092174127e9bb7c38c2fb54c248c5dea4454d1be306127510937e3e8708e97d8e445c7177b884bdc63d3c8b9093464ee30d193a07370a57b91781c7c9b90963b7de683)
(k 9 16 0x1bcf52228f9092830744441e8234622c137bcc7a8c179a2c44c6ac25eac726671a0e4788b17a4f9f89998735474ae9a34d133425cabd23a999a2f38fc0c1bde64741bd37a0bce0e29b0121280a3aa69aa7597bac214c19a87d346220d12448f42a73350b938c8f998cd68c44ea30460cd442883b9583410cd368c3429171143841d3c27922c3083869c6d118e7190128d069a29a8123c8888929ec18eae44ccd1888c184b8de621a9110217d2280c7491a0f0910745a12b95ebdc44dea1cc446b641c34889112269a23a8760ae5ee4040eab94de033526f1d14f80c2dd61d660a04405d61a31160cdc4d5d644440c7428cd582b979b7c26e6a98ee983a061eb2320e38def410df8189b38def3512737e06344df7bc44808e9839074d51181cec1232740dd240cc3206df7a84db7c66b4420e732e4e3a0b0def4d28835636819bef50cd26e56488913063a0df4da4622f712783a06e93a828251304e72b38d070a62f90937d273ba44938836fbd44de4e42606534e37b8c1183376fa6c6f88f38d073986fa6d223dc7ba0f090671b536df608f74dd1f41d16b979a7c09f39c9c9d871cd4d58bc0dd221c83c5c8991d45e0e7f07f306028f758810d596a9a5111684a1c368bb53ccb96c5dea4f460cd41cd03336034d0b98f880a3ce6475c6345068710330d9629ab94188371c5dee0fe47c5c80bdc7bc7c0e481609d31d20241d1f458f747c719fc8f8b83f91f0368d35e6a5))
(k 9 14 0x4c57a6aa3a708bd38613031fa21260d3d1f7991123f1d1a242522bd81c9c2f4d584a0623b038fb1c3cc751e61bc5fa6982818e863cfca79bc23a81a0c7e22186a0a131f70bdc7a9fa445293844a5ead523f1d81a164443063a81172e17b9114a53509ca126d709034108160c75e6df093c7cdf7991128295b85ee40486c448b9ee3ddbee11a21e6df849015c89bbccdf70af50a504c121a7ec4437dfad505d7985d7b8f323af76fb85121ef3f47c7b9e74f45c66b7c8b8c7799ee3dc9b98e71c5e7e21c74c5c81bce3e3dc819fb2926259c5c7bbcdbf1d22e7b8c7a7895bddbee11e63ce9e9f8e53ce3e4242bbf5bebd48a8c37cf324a6fc0c70a82f736839893c7d4645bcca6a22146b370bdcfa1ab091e6475eee14286a9c2f5109939bef3222335c2f72226abf5129f07a9c73f518fd5d8812e4d538c245c67f1161a269244fe8f818bb46cf327e534f38dc044a5d27a88eb062e3a4e184c0e3e07f8ba12f523e1a468c74fe4253ef30c18e8e3a0871d045e88a913f860bcd3efd938489fc7e9099a8c12463a4247d708f48e92524695bce122569f23e164ac08af395c744ad3f237e9cc304e13d91d1a34d48c0c48a02425c268b35eea5))
(br 77
(k 8 12 0x38d072228090183bdc1caf90b938e123a51328e22f3938799472710972b1e0f4f1ee3d5014dd46638a320271bdcde0d57a9c680bdc9f3f068c7474c257a4445f21b4d0c7848e37aa1a991eebd488eb3dc355ee75d3486a642e537275d62e4d57baf6023acf708b748a37a868bd5017b913405d66f3acbc2960e4587acdc61a13078181cd32f96385c9aaf515534622e32824449a22d73071163994d6ac05ee9f0328c2c1808f920288a2af39f8e9212f91a284bd427f413453388a02f3518f53948e931729317cd74988f35363b332028ea1ad11ca7ac260610e39532f9638f91a2a0bd4ad972999a31110e355eb09042c752d256b8d3460a9b5d5c899abb4d6ac05ef1f)
(br 79
(k 9 15 0x47612728d14adea23b09345d3071eee313380a1aef1f2336223bc88b8e663bcf56f911434e320e889cda247c4047b97ce635c1c41cf739b8e12206e91ee7a8f780b55861dec13a4689be84cd43d496ba61241d1b3a603411ea8aa1a3d5070359fc737bb8e123bcf580b5480a0641caab8dee37ddf119d81aac374c0c18668c1c55586e388bdc37d7266bbc9da9e335a21318fb9483bdd87010819ee8f9fca0a14bb619be215a2f5a69448090147c426aa68c1c88a12e37b8203333992b435beb9335de0d193c1d011870311d839c70974890a1a81a02c337d0923686b44939760bb83c8501619be68c7481a028690d84b55ea7520e47c80c1c39b8e121a31120ef93bd9a3a48391171bdd861763dd1b689cc3889a1aca29d176e37aa6493893d3c5dd04d18e9277c87abe483c760647c669ea93be62a1dc9f97d2714f41d166fae48393768b362241c77344a793aa520ea79a2cd13a8dbd44ed4f45ae6020d139972df0e6f72025cc1c0e2737bb8e12f3)
(br 81
(k 7 12 0xde3961a710de3e96f7bc0423ac71ea72c36b623a7946ce59b83969f1b8097c1fe2e1fdee3dcf56f88bbd4d11e67c9ea6f1eadf9b9411e74f37c8aa027ca947cb3440d8e8690b37dab090e686941405aaf58fa0c808398bebd0d12fbcc80a9446e9e46e822248694e662750d6f87368a1e3a115799a2f913a23ad18dc059a4c5214047b91552c5c399ab4137c17e3646cf739b45ea4343ec05d6ef)
(k 9 14 0xd68531c899de730e70126e869c63998ee50e32987739a441f26f71aec838f33d4f98986b32e361d63c9dc83a02729ae1a44ccb63911434c309a3ccbf09109aa9094567e5dbd449de60f54248a6b5dc4dc67f1de30ccd31d963ac6fa1cc31be779ccd640421c911ceaa68bd47291f80b0ceb3ba2c818f55d8f56f8939093d5bf130f593a06778f56fcdce60fe6fbd466bbe3611f5dbd4df3be1a49c1ea89bce4e7f3dc7caedc63343e63e1cd0d71c246f8df88871cfc84c7df31363a0c245ea1c6f73bcf38883fb2c4d516ef80827b0cdf1ca48c5c8b9bebd1ee19b01244f3778ef65a2ce214388a1c39bcd121d66f2264260e9590720ecb72838e4f13798425ef07809fc0e7017b9d64044067e99bcd16ef1093d5e6df358731deeb0df4050e7923a1e74f1dedf8890b504df7a88da1c77ae481bd4eb80901202872026fbce13553ba748a85f848ef80830d03013f8f5424354e37aaec8aa5a9aa9b010bb1fdea28709405ee404f777909242a6bd5be8328874c54759d3090810b9282d5289fd0642474a9a37daa834891b12da0a6290b54424fee35dbd48a8778fed52766a40cf53dc8abbc819ee7a9fe9b018b883ba4759d30910638d763a522f51763467260be4306364e9155cc050e4051503fc4c0ee41b04fee3848b980cd423701a78778ef01998e341e1211b77a2da2455096fc745d8fe45902808a7c7c41e127f3bd821de8b68be5e6a5))))))))))))
(br 79
(br 131
(br 90
(br 92
(br 112
(k 7 12 0x8c9ea22e2a8d14d909ea23693d04a6871aec8539828459f41c76346cce1e75d60a362a4d01ed2a67071438f6455174336819e9a24c7b19e72818e91127671916714e822de62984597d26c124e8a9be670b6459c51a07f59903459c459b7c459be819ec3cce5474be3cc8e3955d49cdf454de29aaec95f6a33ecfc79a7a1e74d1e67d8a89ba049d7a8aebce3b29)
(k 9 15 0x8abcc37dea749448a9e6c103aa8c26ceb03728750fa51936e57b8468819c8bb414ddea08b19d033914645a1f51054a2c2f99d02494fb41798729d48d20440e4687a96849c4389420a5d442ed04bee540bcd7646c9d19c5d93181b95cf1d09d9fc87a587f4d8df075519be49cdf86a2a4d09691b4b2890d276a5a5628dff2d3aaedde5344e8513e861a073f46cf41451a1bf212a4ea152755dcb5d214459a1c9ba764b49a1373743e7f57051d36c61f63b417b93f19c19cea3d8e32d073a793d98a3b0f07521e4659b7c3ac0dce40c4dbdc2f8e28b13449c40c9440c752643e3e49d1d283257bcfc3e91a1667112549e965322a43d3f9e8678e8676697d0224acd1259fd349f8cf3d4aaede711081b9cf39e8713044b5d243c4da8b037390f0fa4ab35e71134839e5b11434e93a87fa1ae71618aa1afb139584b0c8e3658d390cf6193a0649c91c6d033883f923ad9bc66d85bef5176304bb9392326e5f81824cce459831587bcd03291273de229688d4464219e72236939277ba5a951f493a368214460c5521102798f33a4fb338e9968711453a09339bcd8327040d85ea74c6c498e638d161f49574c3e52242ff05f4094630ca338bd423536254146827d518a923b1545bcc234599fc46a2d82254a9888950a28d1f682e913b49e229091d49c59b043ea8e82f79f84a8fa4093b167273391624e810b650ca492c4424e67408f6144fb419fbcc14428c44fae95d9112223fd027b484718719c4e70f08e9edc61215dbfd26584c123b2123b4139c6dcf05))
(br 74
(k 9 14 0x3de223e5830d0c2609cc3de1a3e52921a96a64e7310719c59210e9d8884ec9498c35f213d34932f33e6530912e4344ea831104ec9e83057b87d414266570d7c8994a51125a1f6370574b0c8a9927c833a5a734391511f2c3159388ad353d0e24093b34cb57711798a6a7b111119ec244f62219ce3a0a63150fb93c34a6915a090b2a22faee232d4c92d4544b8a38acfc71a7e8481a5e71196aec535377c83ea051179c9c7c91573c6e5247caeca4252a0bccaa13b295047dd44d21159fd84aeca42e9d34107174d44fb272824a54173c6c2ee221775110260ca4309026fd06db2d82bfc103738b0b9cb0bce2a81948969cc4cc0c3dbdc4246713234cb4e60695dcb5fe0f6d10f743c5f11593accce114f76140bce221273dec3114c42fb434c8a19666740c35f2cd125455c64453a115339a48a964848ff8a9c449cce455fe14725719f48ca12cd0518f66921e7188a76aa454518e64ec142d9156f87b51d0c28dfe43c30a34e64153a24af746c8ac3dc6672aaa690a46c33a367b946e3929f49a146f91861275999cfa444f966a04889274f60a9d20a8c96328e2a24c26cce1ed2e0d25f519f64ae3093cf612828cd4f6224f6320fe6fa4c234cd1f4a6a325ee38abfe7e0f387a372519a0457dcfd2e8d9093fc3ee12f393937109274f6fb81cf44fd1ba681a481338e70f79c5652e1)
(br 119
(k 8 12 0x812748db9c6f9464dc9bc3de6d121a4e864a743463ae33e9113243061af92be436964361ebb10f8eb44e7090991be3ce4e81a093746c4e9c49baec9c9399ba36d18e81a27328e6f2714691c6df225a7ba050d2a31b64bd423450a149ca063a1027bc7440d14484a3a2c6c4e55140c35f2cd18284a2a38e5a1fd5b282d124e4e39c938d885c45410cd4b5323e91d38d554625a99132265464552d475c611b2d799c48a96388909446760a396c44ea47493a6f11799f576ff1fe455c61c53a4dce30d63fce28d0e34c90a19c8b40b348e9029092138a747daa8f51c66691b38cfb25045b8c909cd1a38d0922d1b3ec549ae1)
(br 146
(k 8 12 0x548faf915387a6e1c49493f409ad52274813ebcc276223ce520e2509a2f38e90d09735a740baa1499cc444d24c4a27d7cc2487a064141f64ef928ae72ba549f329399111eef920a7ca843e529848f798a661a131476067b21498a65c69b21e4745153b40933110e39fc15ee242a0944474ee81152a113f4a4faa32363dd1b49e1a4ea65f2c30fa38e0a0d140c44408d171c15ee14268c146889b1f5531106154d278283d9f45f88a05e6cd2ba8d9c60c3a6c45291eecd408399213e5c6850e33cc5f0c39f927799acda66a04ce24e8114217d026d49879cfc3ddbe394e73703347340abb0f799f329051d2df31b2128796d1ee7e1473f7995d09752e7a424851edf651cfdee3dd1b1473f7cb8cfae1)
(br 155
(k 9 15 0x305c219d9a8123a66a141bc737187330419b2d39a64669297a9c28ea14bea109930c142734cb35162a4285e65d0f34eb041ea66974e61cd3a994383cc7aba4e66107328974a2a6218639cc5ea38d9a1cdc2991033cc7370b051a177611c27a99adf1ea7099af31c2c113f709ea668cd2e8f538481b353211d79a06e16097d026b074aeca0bdd8619d2d3987ba154628cc1498991c61c667618609a45139a34398a09f288d15863e4737a87344529668a31827370a149a0709cd828d0df46d86518e699186514e61ccc36f8ff38582810f53348eb854620451304e624e67102f723a709f31b61a147677111468384928d6f8b59fe4c4e139a358221a4c4ea8b2627f845c5521718e68d4c8df0e6c10f93cc8eb8e1e1cdbe6721671a2c8e8b1c451d86bdd0a9b161829194551d70839926ff0d64dbde2230dd20b368c147bb84669c23863a38632f3102618f759866c3d273dc7fa4e3fe7ebb79c44718e6235ea4a51161ba4ce145291ff1115268c1461966499213448139b7c8c833c9e5228acd888f727e5d9ef118ebccba4741d54d98be498a528ca3a8ab844860a0bf3f8e9212631d7ca523d51d68974908d182a52e9072aecbe19ce53993b1151890be43fe7a66c4490c748a871cfd1b1c6f78eb850a7d0b37b845a04737984383e9ca79aecbe45494c85c6a320a508adc9cbe25b1520b21719cdfe19288890db60a8ebdc1f60ae96181be6225e526b1864a4e6a10c3186811e67335a2c519e628cae3dcf308b94c0d02207292ece65f7a88d097379f4e310394bcc214ce1be67358f53dcb6c31e67b9c6b311a124fa4e91d1ff2171a8c9ca6238e4219cc121e9d949cdc271)
(br 56
(k 9 14 0x1a472a1b3130c9ec241ee8d2fbd420ac14693ae129a1a509384a6bd6520d2ff4244e91ae19e91b10e4b91aff11b0d276621c35d4a452e1b310e3709eb4d0f37f9ea3dd86275c2385c73dcd9443fdce7d8709eb0513a86bed46424e1598f51ef0521afb61909385c667098d34829c73d7f92906d94d3494c15ea46d293fe3aa9105456fa455054a6ba48440e52f50ce45c569a39c91bd4909218da524bdff554c63a25d5f27f0505f22dc27f9c74b090bd653231fee79e9f4435157f9ea0ff98c34f50e37fc259224e96c3471c547d9d2c3096cfdf679c24908618f3939be2748b81bed0228cc325a7340d92f594838d1a4ecae9a2f34ecb410ea32ec3ab8dfe096d4576ff1a2e379d2c30ce37b839c25e70f07338dfee78e88d8ff9691b3fce31c6d11c6e78ed44a188138c71bfe7f2102ba8cf325a737a89da8e73242548faa338dfe22d87298289fcf48ece43963b3127e1cd4b43d3a8d9fe1cd0f3eca5c15c7211f64761f2970db427b3f70939485ea344799873f8e91d09fd452182bd488a0ac30e58890f8e90f90b853a3ccc310f39c243f8e6485f6e11be4588b8184b99c8b424a689a3e92f2d39881a04972068b4ebd6523dc7bc24325054b51d7bb0c48d2d94894d85921464b4e727242f782bd61a3ccc31f6a59cdfe1772120a8eb0c4f52d8e83ac351d21f3d4b653091394fd3d9090f94b85c75b)
(k 9 13 0x3d54d334289f43e9432d109798e93d6523a4f33962248d0349df20a28d70d14608c34c84cbd428d32cd30cee21439cf788a6446b05361f27350c343a4c1398d17a98614437d0f43708f5286e13b8c9384fa9d1be798414ce7d1be776187d26c5164e7739bfc6190566929708cd3fcc325297b84ee10574d047f92984b44a68e994a0b2110ae13e87b9ec94a4619e42991f29494d909c2854db8c81923938c30f388927485f2cd27ee11f2a0a46f540845a06e11f22ede6cd3d448c9781842932f5182e9938f927af33a61e739488d214819ee5d9463d4e7831ce1ea8194c548190914240bd4e5938a37b9ee1a060c9d26971e620ae93ccfabb7f8cd3fc7bb842128ec3d1a48c19c7346c853222a8eb849fc850a9b252a0884ca51d688669fe8ea04d13869a10ae16494d2c329345051c2853a6427d7188e9d4309a2242ff38dd25191b23b0d14639bfd828d1921446994854d043dca230c84c18e88aa528e964719ff2170a1473a5225c93a8cbb7f8bb4a4e6213413847c8f743e1b311fea0a523847397c85c6990fb3cd1b3fce3688e14292911b7fc15d27d04a541a2d7e36818cd8787340c7aa4e4e1ec991f27990346dea5d10370b04d64a4f94148ea2af33ea06da5f)))))))
(br 80
(br 93
(k 9 14 0x1930910a10a47cdcead111e990fd6f8c12470d3f6123bc77b463a3cc38c751a38c7eb7d920ff49cfd3ab4493b7e0a91103299e60f37fb04719ee1209dc6cdac10ef719ed1618e7f8e7a194dbea51c638e3a24a68a0652405097985f4944a52579b460a1233ccbe7b1ea94896a5292bce0a6b4cb34499ca1ca537994112d3aca612276949e66d1c5166fae4879be1eb7368909264d11a21f26b17d8f5f0777c8389332d77d2c5291d779ca20adf10ad1265eb3739ec643cd12647c84cc9deb5b1a27711668a1222d09388f56f9611eacd425326b9191d0f5475a252ca7270a668a4a3d5332d063cb6764b64e1ff1da5a470925a84c3de614b2d1f282d649090566a644a9de9bb44a5a1e91a5a52d23acc25c67314a3fd928292594838bf5c61324785f42cdc4c91f012b64a6464766e10a571cc8f649c41b51e38ae5ea57d0f1023a8e69924a12a7791a1e8511baf9094351b38e464251d879c5f2c3)
(br 84
(k 8 14 0x25adf25afb33437e5a7505d30cdf4959a7a8fb136df196c33abf4819ee3dce5798852772340ca0bccde0de389544050e5d1fa79d047b458853dd860f7299cc9b2e4d11eec33ac743f5363f5fe4a5258e9ea02fa6f1d42bd48e8857abf586c91236f8716183897246cf79bb0e3a4642e8c33acc43d5f63d51626dbe48cfb32d87297eb547d8fb7a87314c0f65d8ea2cfb43892c7445a4afd24a6d4d881a3693a1f4d13f2ecf4175024dd1b3fce24dd0b1d02ea2d96fd61be45c55b30ce21be81668d10c38ebf4ea37ccb1be911beff0e26fbd43dde6197236fb3465b0cda4f49ebfc1ee533448b438f761c7431e7e8d9eeb9242949194869a0d6df24a8b1be7b9c88099692d4d27a8b34bb05)
(k 9 16 0x1ddbe23cd539a441c6cb3a8d53b8d539a5c479aa10f358bed523ce63d4505ea4f5f33b4a447ea6adc14da8b08d09520291be4a6354ff79984fe37c7f25cee1fa3f94c4798e933a85b1fe7f24a7db1c94a0224e0adf20a7994125b3920adf40e768b3683e64a2b292c9e0b5d1e63dc7dc9e0a25537127257ccf47c87c9e6d19ba4a80c747792779cb448e121b516505f6fd39b04469254b49b23481a3d8e4b44e6066fc343dd871d196608e28d1f661c147b90d81894c35bed548872b2cc124ed5126818e13dc4a606e729c9438a821832740ca594c24658d54d90f1ef3920a86d2c4a6472712986c0ca6fb1ce13729818a50ea1b4f72991b7cfe174d50f782b04738e523a6aa0aa0bdd1e26c335ee8f3787bbcc81b9ca72514b47a8221e969d653091eaa6909468f738460ca47bb561a182a54a65afb30c4054a39daa70860c3486d652d0c186b5652df3981f67bc349ad508f1cc39b547121a969ec9a810e6a518237c923992d21a90a3a96dac8e93982cfce28d1ea3cd1a534f34a4949e67b125808537ad054a4341ee871920325709b516b9)))
(br 100
(br 93
(k 8 13 0xf9394a9214448c2a513b6a91b242d58e9fe46d2928288bfdde25aff415c6111485c6ff7291d25b010e26acc43be37292c696937939cb417a9f4868e70e2a305f1ca7d9092f4dce54fe2ae37f86a90e7fa4639d9c1ac716a91e237011c4e73b14649d1b3991b91a065f7aa647ea0226efd11b8ebbd223f4ef528a37fb7c14443a42613e9011c430a023887171a1d1a21d0110e6912d7fa52439c52a2761c52ee321a94bd443e52ef4887fb941c46a8e65f91bd43987d2967359bbc4850d277257794b7fb8d330913b15f43e5291dc4e2808a0d6c98aa3370a994a624a51da89c423e5a8188f8dc05ea0d681294851fe24b2740daa8da241b636355099e90986a55f20679bc850922a82cfc256128dbe5c6c3)
(k 9 16 0x80a3c28a027d2241214492b054a4eea3059184ee242673dc33964fa9726e659151ef054aa4409af54c9be1aa6fa1c7a9be7ba05863ecdf30c7aa647d932619be87b087d8f7619be872c89130cde23646dca5337c829297ea3a9107335493a07297dbd4399c64f5f66fbfc93a3a24e6d474ce27af93d51d9f93d476363d65a2234d4f426cb44391b4dd0b1d7b87f8913d652672c280c6c6aa36f77eb0ce214b252644394a7fb7d1e494494fb269cc33872bf4e671c3c23292a0529405fb0323a24451e328123b017eb7d363dcdf1be4b83bc87279486b4e8359fe37232523d8f5359370309b989fee310346cce1bc4c9adee0e32940435bddbe4bb0c265298194738d314ec553961e939234dc4291f3b414997b8245fa3be532726e94c0c414999b91ef7378e3232808e51c72d494e33b1fa7aca471c142e8fd4b4e52fa652e733eaa4718ef3edaa32dea4d86d1f5c21f3271aa27e94a2a8738c24718e64087dc9d9621b2738b852a0f992c6c30b8c288a0bbd0130b554a0f9529c27da24849c2950e3438e6995181c325339c66a9f49f9eec30f749cfa10e71848f761a543e84a4e66a9f65e994b91d15d10e94cf4e24cc2440a02f524e3e61e3d636255377bb0d0a3dc7ba4f530f53ecef93ca461c6c212f72328ea06a61fb3f1f7279487d986f79b8f53f63751099869461fc810e273938ef8dcec8e8cb849f673840a1ac3425ee4748e886d4e530977c3c11d434e242b0c91a3b097b90f1c284a1af77d84a61e4752f0977b8d22b3))
(br 70
(br 93
(k 8 13 0xe2f51fe3fd46ef2761c5fee327e619a24ee127289399d2d3948b3443063a12b6349e830979c640758eb8dde7c8132cd96c44888b9a0c544fd2d8891668c7488843d04d5968b98ec25e70f0757a8737c8d1799090e233532f9072cdd014c91b434e24855b405aaf5099a28f5425aaf33592d3944a8e30907184be5c7231aa2766b1c516236f912171bfd321731d3fdbee719a405217f8f323a406766b4582e642f523a7a88b5c93b13229c9c4acb5fef304ccfd2d485fee3a0871860cdde71d1c6cd1c6ff11b8088f9bbd5a20ac99e4296cdd3f06d809a223cc28d8d52e45356e42f56191d3fc345219b9212871b80bd5bf05)
(k 9 16 0x1f6e11c43ecd24a909115485fe70bece35507d9c5fe3ed221c50e31c4ca12254717dbfcbf3f0e93ce3a1f279c7612d11c26891d386128f08f38c48b56e21646a98682455191d3014087a8738e974a0a3ae90b6404e6406464251940676d51ea48519233377486abde034d2889ca366fbd44de4e458918dba4f71d2e382839a47091099ea5a2062a3bd0146426dbf151be3a5a31d28cec27646123299849ba765139946870fb8c8ff8ab8484a32465099ea5a424fb8a88ca030910f35b463af30c231c79cdd364652122b3b242ff1e64994617c954dce7277d92d2371d23612d2f9ce6f272a28da42ff6889194c144ee9311e4d91b4547fcb52a736fc1582a50f36098e1fcfa0b6f340df614b236f881b7c47b1c1f7031f6f36099c7d8de21f093ecce6fa453631c6093a48c3c3f9f479888a3ae923af387c24454b60fb273f88ac4606fb4988f29a70a0a710e33390f3dd030b6dfb5871119415ee455c6679fa4586182388516a92d88a830930c4db7c7087126ca21c30d4552d60bec282c17b9e623aa0a9ae9098d763a8abce1e3d470c3460c5431dc72d7ddac7d89d749aa144e16f8df0a62fbed82a52827991b3de0a3a4f31533ce12f787a3c435f651c96c2dbee739838bdd0f1c61c4d539d2c3cd3b5061f1528a8e9193edc30326e91b7c7b8f7798c340cf323a96a2ae321a96a2a2187dac3484714cda182810e6818e18a9b4be1d26711570924faa5069298c33ccce1826d09e691c66f0ea6191f798f3414e17199c4b5f6534d87db846a983050206bb0f8e8fb8fbccbe4e43a63b5d40d1522290a5a8abecae8933ccc39ca2b0538cfd16b9))
(br 75
(br 89
(k 9 15 0x81264388d54a933090ea0e2fd0e2fb155388a2f96a93b49c969aca09219699c289cd32265291329d10991a0ad57a9f4354fa6890a7a92d10d44c75292aa28be44a9253ed1944b54388fa9984a1c3e4495a305448659f4d125a82b7d02cd111485259fa521c7254a49487190a76aa4a43ec8525a089d121494fb3f82833a023ea5632e1145408813e8f9414e14bce2282f74b424ef920af712da2c9482a5b01339f482a5a849c5320da84b543de5e9d10f7c9d27b8f79284ec74e2d11211ab11454889c32516df624ae38288eba46a9c72532e333f44871896174866f0f93868e7b96c6f9aa424e2734ab0c3edc2414fd4b496c24ea42480c74e12643463a3a46f986f71befd3460a7087d4ccdc7086092b051332db08ef84ca4e64651112743e3296ca4993847b8df4a92739c68bdce305868fd4043093441519339f437cc32d8df338c29507b9dd0a3851d6091d2547e9f4ce594088e99c4b61230c7ec26520e2c3345098e9d41c587050fa38b84a2a65c691)
(br 93
(k 8 12 0x3943e8e3090fa84891868f5425aa6b035a65ea6683ab5440b4499488729d28131c485ead53e90c05f3ab45225286a9dc429056a97cfa9308ca5a752961268852a328297c4b4ea82b1cfa1f43884845a7d415fe1f58e5f4ca8c464f53e8d526509488c723a8cc254b031fe1c4896a93b48c4ac15f23fc2163296a0490a5a84a4646606d574882be48ca5a81232828953d65a515414652d84b54eec31ca08696d3cd14887d0c28b5288b20ad1252888671acb197e0a99668489c4918719492d48c913a9325f11187a1c448ef3e8e2344d73b848416435b05da09a2485333707d42652345098c90996cedfe10590a5a47490c167e91a767d1dc505194151238a2d86e3)
(k 9 13 0x1c2951c2890fd474ea9112d408968e98c99c339167b84abf65a8c8ff38e0a611965189da53411ef19414ce593e9050e382bdc4090b1aaf738cc32d105204e37b9644a4d538d23093b8a30be7306121d2a34522344ea6b0c21fe5113a185ff05a584b4e681274b223296bfcd5276127760a9443831e3a753552222ca3668e327e51836cfdaa5f1034fdf2cb618a340c969ea730ff5192d71a1c445153f5aa8e871b54518e6999683d38e0a911aa4e8a24a4459eed5276aa1aa9338cf72749f9c67b93b5b829291ead54446f96b0ce21ee5f40c40996c319a4650561b8c32e4e818ff719ec266822665a2644cd044ccb41d5d3191ee8cc14be0ba4cd0488cb488c6463871a5c15c67325a265454a5052f85f7f90b6392d20acd20a4a5112965a8cbfdc6a33e8f91fe719d46fb547a99a48e5a990d13a8bb050e34387f99b113a941528ff19ae3829643e471a94d5439233ec6a8df948ff336232d2523fccd88c64ea4b533611222444eb3646246066f0cd244a528871cb4ea1cce382b1cd6a9)))
(br 115
(k 9 14 0x22444aa440d1e3553f1aac15d851602df59a44689be5dbfc47881ac622a88a565a995db34598be244e623a81119a6a3a969cc4b5beff3a94321e48dbe73438879bf23153346368792d23dbe7324a1aa598cc0c35576b39d91b1a2879beb19cc242df7fa4c6face0aa52465990f13b59aeca623a94a7653819197d8a69119e8b38ed045988921c64408e99184ed02bb59cb5beb909b3361e26dbe1aa94c74cd819664451d4ed2908194d049ea5a9289338c73a0c142ce5225a733ab7d726f126282acb44e6476061cc776f8930736887387a066fa3c344df7f9c471a064ddbe9b54852e4b1d1014894adf598749cd2512224d5223d3a274cd1ce4a1714669e27682733ec3c8e8d52771d44529929297dc0c398738d9291cc436521fe3a9b8181fd0bb19ccb396b7d722524863a354ff2e6233f071c4488ae4f638cb4e517227e5cb8cf623672ae4ba0b971cfdaa42d042f93f7197712d889f482a259a9920207739cdc6ac054a24dfe1cc5325ab35cb7d7651)
(br 130
(k 9 14 0x479a4992541c53ae10759ba024051e1fe86becd1388754aa444e8e14a89d0e9609c2953983fb04505f2c313acd8787d0e370a6493a55461c2c124e9d9fc709ea9d6facc49d15a6a421f487a2a90a2e6e296fb9684ebee723dc8b13b71cb41c67f28e5a951f47ba1e93a7682485151419d963a7a428ab1ca08733349da788b276ba2775d09daed3dd30f1f6a08ce21aaebed22122aeba65a3ed820a3413ed3b27948146ba869ea8aa435714f49b1c3989d22de70f2a69d8a312a7392873a0bdd1e09b2ccfe26ce345a0438cb33f8691854695030ceb2d1ea447b8fe1ff212c2a0a027bd749ea5a38491aec9c70a827dc55467d11da092a9091d4947f93eba2528ea4b3b112c39c89eacc59e82ae9f69294e4e9d23a8ca9e2064acd9fae42f936798fd618ff07497e7eb90a22e8fa8f5189b0fa71126b9096bf5365452d2f9cc3fcfa4b414d233f5ca8e4e334949aac313748a3a5cba44a5374d9253459a4e52913b415cbce1e1727f9ea711ea668cd489ac3f4e6127a8a8329125404d73f79891519f413af35c99a7aa3d8e246f533448cd6081219aca33e8e32707124526ff26c6a8ff9fa527eb0dbe354df1416ac9c919e63f479a471d6aa6c9b92380bd44ee4aa98799ac79a6c479ce6ecd051c9439d051eb9172282891fa916ab0deea9)
(k 8 14 0x3f4ea910869c53ae1095264e67a89d1f44ecfdc2274254d53f84f4e8c34289539c261e09a9b83e934d14e85186be430ce24aca41f4fe23e9539b543989586872a1a712553ae19384c9aa26653093d48693a94b85beb31157f838cfc96c9cfd0990e2759686389d819c4a2f5948f709fbce5aff8884eb0c24f299ebfc27b2738a42f57c8911e6ff0ea949eec307194bd5aaa913a268753cd4d9f8518aa1a534a594b37ed62ce7e75969450fb412a21f6824550d48d348ca8a204a922c7325e88dae5a4952d464ff4467e7508ad061ef36a9250fb1921e3049d93c35c24550d07aa2a911f5ab4122a4558e4fc86d8dbe0fb1513af52c70d939250fb154361e5122a2770f86c644e471c3c0feb36fd8d0221e91255aa37c71cfc9fa4f391bf631c70f3acb652b9))))))))
(br 119
(br 90
(br 112
(k 9 15 0x11b4b5ff110719bf0b8e8a34961243d0b0eeff88a5c719ea2831b38c13a7193bcc998492d1378e8f396d3c46de67bcf622b311b3de7a25a777f837d1b39cdc1ae5b2795895a744b8ab9fe95a764f2d09aa774b2769ac9d3a1cc8dc9d1b3d84b04419c65d8176cd9ac6d254c9254251d19aa5a6e5dc6d4624b270a64de3b0f7991b43c9d49582f91be50e4e38cc19b92b3cc79b8e1e132cd10f2e50e2e64e23660d05377fa3449d0f558c15c8f32629ba8dfe495314f43ce7b4b167378d90f46dc637b58339a48d9826f94677116f538c439093064e959c74b17271c3c3ccdf469332d12d519be58e360ee8d60cdc9a22d090e345a121365a9902f9666793bcc5c8ff9b92f0fb37719169692b49e12a31264dce65988196b7c12b93bcc95be4998eeff46b06aa1ac6fae4519e6719c425ce27d25a339be812567a9097191b3b8ff2831b38cfa850813588d38a657715)
(br 122
(k 7 9 0x90aa31d19a869518e9512843eb469af90439c4559a63a1a443985f2a321adf08749e2a214718e9270d30d3a0c9d03157cbcc4c6162ce122474d869611ff418a909116849a71543450a424dd5598c6df299)
(br 132
(k 8 14 0x7349e6ae92369789ac9dfe9925a2ee7a1ccdb111350e72f4c839a65d20a354ce67107139a6622970714691b236774ace334c8d8a271d05321a651a1c95bccab1e6438f37f893a1d56711274ade6b912b1365a9ea662315069d3ce33887d2e44e855c9e9e43c873de7a6988843c6ce364886a1d32b311d889422571151911285e638d152744ad158db341dca2879430d4cbe42acff0a2732e51a13a871cc8787994e4e17279c9c49d0e1cd27aac6e7a1cc1ce4eb995a366a2569d127a78269ccb995cb44563646ce60e68d5ccf6224ac43a57152749d927a78ef0d7cb044b9271a4938518d9cd828e8a30d349d0f150e6970289cd1a4eb062210e55a8c4392593bcc4eb05f2d1)
(k 9 15 0x7cc6c7ca8cdf1e646cf37c8e786d3c10aab205ee699111c4818a8d386cf46f8d313987be5e6d106f98279a362a2d6c1868df4563a37ca30a5a1cf71ef27518959d50d075968a3556fc8c1469a5590f150df25ae9a786fbde7ab321aa08f79e893bdcee95b049593d4761e0ce439773d8d8878a860d3d2b93bce22b90876f9314c8b0a04e379842c745091b1d6629986886a8cf3161486aea0a56081b0c55e64ac348a2775192b434a0c553229aa326ef368c6df2cd1321dd313061a2ec2fc6c4b4d32fc9c1dcd12764e0faa396a5c0d139c9d2d4a927172739a31b24f0d14353d2b2e531b7cb4eec18883bc8486a6426458cee95a8c3b9a2d393c441353bc9e1ac101cc85aa9dc73cac42b444c88368b366a8ec6df215643b4c9eac2689552ac87a0c6c6985590f414c6360eeab0be555f28788a8c3b9c64465a0eef96994119a19b552ecbf611552fcc63699132335020be2e4a28d19a810be999e9c64b48dcf622f311a4c5327c843851e62d355a3428cbe9926eaa90e1568d34be4ee68b062aff))))
(br 85
(br 112
(k 8 12 0x25a4ba564b496983159ba8c608991ff418a88d2665a3049784aec4f6129692d20284d050e176999bc6c4ad153b91646ce6306a632dc62240e73728915969dc92a3a96a2a8779c3c20c538da861cc9754d432cd3222a45541599fc8688984a5d964b4b325c84aec4364a45509a09f6494fb4265a7360884a2a4e91544495a7b09609cc30484a1499a09097d884b0499969fc9292d4c88527a8d84aede64352511a1fe1afb22a236134109a1c53a1c51b2d51c9c147251671b80896a8cb34944be7a92b0612424fb4945190a8709a731f6929c73b21292d5e22f7)
(k 9 15 0x13b0f46c2843f512a921682f715250b4c50a2c8a9fa0d379c449693afd938d323c1fc9d449f2f387b44608a31772f22a56446945f223450d052d60d5cee0a68510a46b0420895298dc4e92a46b44368a22648d8a846d6446945f22144ea5a992358277938b3264a315550656c116693a5e0a2f995bf5ee0e260895bf5294ccbca34b888bdc27a8da089d215931b11e799d216679d2d824d5293ccf91c629acd0a4bc3c518b34292d34d8223434ce2851829d2988528c2848d69b04ee22b1123a7cbf51225a69b0446a8da32743c2446cf395851a54a63cda22ae991e6d322a7ca123045168c6c8a9f258e824547ebe44291ac1848f37d8f311ac168c9cee1a3571a6b185bd1ac168c6dce132849a72f28d2e25af334c265063e4e64dca0a5b57518426af1f4dda677068c44fd6987cd04609f28aa3ad18db9c7998245469be486c444f4fd7ca2b414c8c1183157d8d30dc4c9e6304e669851519de12222f311ba0bf4c168c9cd23cc11a869fa96d84234e23e50a7ecf43e5fa8993c24182f3939113ccfd69b450eff1a67b94223ed33dc91c35151771b458f72ae2469d4b64e7bc344b64e69c549ba4e7bc6d324044ba46fd1fa3f533150ff988d3918998a88d275f31b688f33f51f1ef2f1931b11a42932648469c45992e999685091a85264fda0c9e12f5176879154464e10244c45ee237012470d1e671c3c225aaf74582358286c9c88bddf61768923a969d47987360a3612b9))
(br 92
(k 8 16 0x1331e70f37c30612252d58a8e137cc118244b561b27222445aaf71be1dd96111849be7739837a12772252612adf2949da4e9322a30460c05094566a505318e8df305c33329829cc489282459bf110c19aa3b09093b7d8245c55e60bb88a128abcdc637d211be79c2421b2729b0486a243990e1832779c55f6182f70fa7d9fc13a60c9c80a22f7978e98d888c9de67311b9b871439ee8b04ec44a24550d609150ee3cce23dca711aa91552b7e468d21211687c7509798719fc8b65845c0445c35aa1ec849eaa521b236f81de666fcd43bb5411b410733aca65b090730e6776ac3582a10969848d9a83f9830f6aa1a21ebb21680a1f413edd207b96aec1763f944fb413ee22e7)
(br 89
(k 9 15 0x3dc872945284f64f290c17cc340a2f993a76124947d2233d4b44f4b0cb64e9d037b064e123276fc35c2fb1f26a9094c9c223a949fa9113d22612225c2fb13a60909274c19e8fd4495771c3ca243d0922a24f097d8e955cdf87cf419e1ee33d6aa07d4c9cc8a9fa3de3a37d9a7aa04d538e822524e933092ae265230d19a13b094c9aa275151f711435c33d23a519aae30e1488df409aa49d230e6408fb2f4cbd65a9721a888888e399a463a1ccbb52b9c2463a354e913187a3afd24f155289da52fd4343a93252cb418274c9d2f11d43c6ce74f08f1d2915288f1fa731f5333d23686a26124349d08799a131b1298d881146973de46fd21a80b544be128a9278da65ead312e07338ca492a22870675d92e0fa977190d53c3e90b3d236e339a66123f484a3649d7621b2f4ba65ea21b1b22286c9c971768903ec443ec243392f2ac3576997088921e93b54bb528f519649d1d8dc243ed096582d9c46b19c5d955330d14f29e71c265a1ee8792f099ea3a86c4421e86a36532264e7a842d3e3a3d494cf50d84bf522c9)
(br 93
(k 9 15 0x2128f30452a1223d37435c2df073384ef1b38c1c3119b909222c193bcc459c60e29304acf53e8edfea30a57e91113788bfd46e396a5c4c4a5304ee23afd1ff094364e2951d264c14b87ac2c8e8df19a8ebcce13b91d37d1b7ac04a08d1204a58ebf4479c24c8e16f9830d9b88d8a56f9cc478a5385be930a57e8891f2d1938a53e4e1424eef31e626f1d7eb8e1ea11094364e09186c9cb64ec7ebfc84c9e661ea84ca487a365f12f3b1fa88a1a0fa9894b2984c9c8d88d11e7d88886c9dbee1499630a56f95c7c8a646dea671fa21ea56f9dce64251b12d7f90f84887a5dc31171b2425e3a1e70f21e0fb378dbf54a23e97860ced1e14b25304fd94d1c9711127b2f3988d13b469933d1f252c7636252c186c9e1210993bcc474fa49e1247446be5a2454f94cc6dea1f4235f2d121268c9c44889848289f43aa35a31108accd1b7a91546d121431d68899a766729bf48694725a46c9ca61d51207529a34fd68b042d91b4444466efd1f48e4bcfd07d6891f49d3744c451b1d87cc6c9e9fa96c45472123e62a88c9ca69913140498bd6368e8898891d1a3119b868a127a8ec98a2227b4b8a8992827d225ea5393bcdfed323614e1a102fd3a51b38e3a404e921e051a6d0471cee36fd5290d21a265f31b21a8787cd044ca8636fd6688abf4e93041c6511d6224b5d227619dc7417e9f440515608530de98c7428c55fb33236455fa3e515111969fac12560a3159ec6ce63f51146c8aa3646dfa8894da612b7ea2b1171a65fee7)
(br 84
(k 9 17 0x91cb464c6c7ec4494a226ac5464901698e90a6fd46c3f66669a3cd5738689d47eca4d54b90b3e44bc0473891bf4f9649a6531926992e445f33d14273a24225e67392e5090169b450f1d24e1d26a9e65334434a2cdf0d1799fe1e22a43d1b8eba4d523628bf5ce34496a3b0b1d26a8836f88338d970f0cb3565b154b88eba47d927798a315698d524a6591d6fc04087244a7418d91d80bf592a5132738f3878e70a10e61cc6771d05cf1b07319e367bc3dfa25d1d808cb3f42569941c3c12b7ed0636e77cb3435482445c61ab2d345424b428a5b157d81cccf271127191d7eccc3e8834c828c551d68c6dce49c4cc6c39ccce36482662a88cf48887d1462a8911b476221112ea3a518ab45a6ff2168a8ff454659330b968df1e6429fb1d236f925a7eb55423cc90a62d523b1b1f21f2f38ec044094a4c89928c55a61aa267017ec744b9ef0b080a14fa26e6721cf79993d4b4fd4cc6d92f5)
(k 9 13 0x1154444c9f70d21a9487c9325150d3451a25c288eb27949cdf608d43a3da709075264ee0ef2710d48a5c49ca644a35f624e4394c1a53a23f1110d93a364363ed54884d65a7e9a532772222362a869117ea25a6ff03fd1a25b274ec244b9377bc4425e661452d2364f0d7db844961e34d0b1aa9393a2ae9749e7b0f7c85108d9ce566fa844192e9d0c29086fc846fc3e6a8d1fe46ce64b9bf2d8087722c530fe45b9cd3061988f320c5393c3dfa1c2798f3969cd0f1ee6f868ca64e49c2766a3cd299e9292765adf87a0c43dfa37c4adbe939ce5aa11fe4ea528790b4ac9d4a44ebfe5a97129938fd24f2db087e8f3969ce5611e94cb5a211b39a0c1a251398c28f9eb4e124f41dc419a653a0bf434cc2348831064b9dc799c32b252d126cb41850e20c6b23687887384f39394e7a20c6b49c7d9f273958338e679bec3861edf3ba362aa5)))))))
(br 123
(br 89
(br 90
(k 8 12 0x1553448292579b8c6f9e63ce0a3ccdf7092188ae4184c17c85cb060a2ad0d1beb907b34b362222266c7c4fe4a2e4fa66c64e370a54799ea106b192b5064f055c98611f93b04691278f9c67170a746691d11f8ec2446622cd3d5562431d7184d99a30ccd19aab34c444dd1d30ccd3091139c66b44d2f986a148699a7aa3a49ccd11d6191f3459a858891908cd0482cae4eb92224ae0a8c9198eb858210f1d1722e60b2738438c9392792b460a4f492b4622cd79892a33111378ec34709ea4647ad064f056fa043d5563d5024150971838ce2e10e241b0d3a2627b26e84a14f530c87067559354be1248511205867adac444df98b9e1a99)
(br 100
(k 7 10 0x535055047aa14c312e448fb434e30fa84a3d2229ac34251d42c444894a7091138c7ac35f621612a31417a94a30d373d461c3440897d361a9bbed22fd1fa8693d3f497c34e38487347d011230d2222461ae36184d12e7d7091f46c80d9c4091e4be1a8d97c12e4d86b8dea99)
(br 85
(k 7 12 0x852021018ea15365c9c2c11114c44050b1d4d9726690170844b049d22246480a6e3a66a14a72512e384756092a1c2c14e84352b47d82692461d63f111418fbe50b091fa20b090fe40ae44493ae160bec20b2b7e886a12854d842c05ea2829691b82a75c299)
(k 9 15 0x4cc446fc14405bf1d1fa6fa9447505609116fae48e9324280fa8f9b88f266962664e9121a1f63a858888511938e3a17e4e917e88c9018e92786a4421a9188ae5be3f5191231d0df8e8fb82ae58251132618c326636479e611e79c2479b35a249499344df73870a7486a124054a708e188a8c4c9c286a22df7d837c99344e6c11be61a1a5c9fc7d90d1f64acfab99384c9a3270fa4cd043ecd1529093852a3f5332b3993721b276fa8c49df630d278f84c8e2a0c9cee37c4c9f66fc9cc34492526509146849c2fb958df7aa760a37c2e5be7f0fb23adf5c9c2c123a386561a461a08385f72718447572df44905424e14a9270a2709ccd152a8c8ea16328314a205ea14aa311d444f547a1a3d4390d3d44bdfa3e51147a1b0921a4ac7ec650d84a4b1d3a90d14b2521a8488693b254263ac12327c820633378ebf4489370814350a4eccd258e88f8489120448a4a68c349d93c44a213af512239c2424492a754612268c349d60c9e0a1cc82c9c2447347c2485a0282bd532d30d18c93a125a0a32c340828c24cd0a2c3718cd424244a243b0c4c53771848b8cea19c7d232c340c747190968be4424fb344c333c15fa414891c6869f68490d2128eb8e0a9107d71b85463450d4748693b093858230c8c92d66880cad374663a8111d4891d619d486a460d1466c6cd30e6f052664666ee16f85d222849f41f5a3371453f4a2c94a2c0586709ea810d6399051cdea708730d13d4fa4499d869d09a8483bbf44dccea185f97b4586415eb0d21e8493743c918882f89b1142682109338bf5b82b8d3297))))
(br 113
(k 9 16 0x11b43c20d2528c241fa88a3c889edfe6689899b113f5361fb0f0d591a4230c4c8f6cd92c143fd47190fa2325f099488993e8729f547377f8358be991ed9b114b86a93d20a7d2629988bfc0e3056a898cdc7d2da9ea627188b0c415318fa368cbd5920cd82bcc30e0a7ab547c8ff3360afd508d108fc45032228cbcd373106ac142666311ab89d9331141498bf636c31413448f928d113ba09a3257991b46495a4a8cc15fa2634123c4c6467b88b348c88f8c390b560af523e3d50530e42414f38c88f2629930c9bb4622ff41aa44ca727e841cc443532475e64653713b31889317ea2447c30933378889bc75faf97f933113251124bd046a9faf5146429e67ebfc2789514689308f94292f094391d4648ea323e5332f2324ae12f31355351d4492f1112e36c95c221484a22991fa88847aa64a6d1329766844b543e49a9911e6a85049a7f19d32a92120d24f448fd44479c26464dd25265097ca1536ab1377c85f7a8214bf19709212627cc3532414f905f4bb848684bc1509435867081dd2e3dc159a99928cd10ac38d91908ea327b7f9231ed9b050e192a4709212f979ad44c541728b57f8e18c838c76120cd91a34ab888399225109585d8fd05259fa24a5828889f4b509fc75568924a465c2a5518419560e72346c248e9712ac54b9e62152ab91c444888e925476833f23ae744c15aab9)
(br 125
(k 9 13 0x1050fd2469b82b5425b113f50219282bf4224a7114e8246470520a0e2919dc45aac313a232fd6484eb7e0a6abd430cf54250d4c886a129921a4e947053864a04093a7b82bd490a32e16f8439ec84a8a69b0c4d820e7a9d3db8622b51fa6a911354fd1fa26daa6d1aa890389dce697848135332f23e86a46d511991bf5ea25cb6c4444a8dc2ab09697e2224248a833f38511449093d4369131109b22ca644b85be14129c242869b96c441b448946128892d1460b2308d506124e54182a2239e1a896aae480a424068a4e9721c30b4045cc645cc16722a42e49d82c85013864a46446602c31ec5056185a1231e3280a8dfa20c84ae5be277010778f8a2489454953580c25aaa5033aae0a1aa4ec141be0b0d4892513b92a32fd0a38f94d37e4220ca09cc165069d93c154a1256ac051924f0d13621a4351a9b9dc444ac8951921a189fc85395044d853999398199c8c8a64d907431222750644a8e4f055c8c7027506a57ed0426441936ab9ec444ae822c2958ee4dc8e8a50d2f4ed0d14a9d92b5450e421438ca34b0a742acd595a32fda08ab2769f956fd07395a764a49d1f49492b1cab9ec161225e92c2446a7b1915612a9d2367b110ab36839947370ce51aac95a4e4e4cea1ae51a143a0a732729b1f277214ec15c2c1)
(br 143
(br 77
(k 9 14 0x39ca12ac82c0c52b4c13491c05563fc7cc356a34c63c14406467caacb592a6430cde24a7b41882cf43e85136d3428c75a65c8d32132327e14c7710146a826730ccc2244764aa969a3c234cd226663364699558999fe86be52313348d56992661334d698d34ce1a7b5ac4449c8328447622d39b88323a0df333469ad37f819d0b33111414e13691d44905505313851d7cc940cecd7ca655611a829bc50a2c5588b4699d72445231c27b111669c22163af95abcc245721fc84a1488972849b55623a92c0c2ae3b110c35063a30d2536c1552d50679ba4a509a634c478ce8d848414f339a35a206d46c2411f0599a46465114144051a5760b33799bd72224a11121bc771cc46c044dd1a6730ccc354da50905408a68c31d3850b25112354a1368d5428612ae5346c2409a6746826ccd0386a655629a1a63a8510e368ee34cce8d06f2868190c82b4c41519799a66746a3aff1094447999d1ab903b8f6612229aa3a8510f4dd0a67999054d51d8184dda28d69c356ac1)
(br 65
(k 8 15 0x4ec8cbcc989f2669ea990a8c151923af97988cbfca1b85230cdb0be6222233d4655922282ae48cb8582b50d53ce3a1ab011e711415724144c90547c444f62280a0af36688511280bccc170882b55ea474225724f59b110d595c0452a56334a6172612a4cd44c14f59d81569966972f314a3cd435c9c2c10b0bcd9a304a35cc464e2147ca641469a226761ee0a558774f4894cc445190554b5421512132a998bcdff41079ad622829c21ceb9334e129479a5b273b8b5246a914b2a62213ac182ae491b3482b841f60aa59e8a30f66a946a9384cd1c288a8239d3f82ae4a544c948e8d39d8989dc9f9f33d17289888449ea51ae5aa2830520b5d24a277552c32582a750d05dd3a5cd0e0a8887321d11a99439dcf49e9129289e9cc87abc7583091c23e63650d1b3e43e67a7aaa5323d46d2244ee22829eaa91011fa95aac3)
(k 9 14 0x13b2334d6a7b2ac2d5722d50ea3052a84d3929052acc1182a5849a27309d5191a7388d9e673508d5698a1182e728d7220a88d0d5340cd3262609f230572a35a879c44799a64151151a241352570882cad415cb041cca399a06415e6f955c9c344e65186f82873508689cdce265a65c87384a9bc5b39e66264c1819a67b1111372fa66624ddf225582a35a879946890e71ce22819031cd3251be45aa82848b934c671ce661cc39bcc39b4eb6c155bfc2047f9c31b7c8d31f27f2365b4c905284a56a86ab249190d7cad546c30a139ce616cd111d4f4e709698871fe68a124249137c14296767fb4d46334f53fc3546a8d188944e6e7146c90f939a849287b2963a4edea1e650d5b829ec7990117e0b41264444f6d17fb4d5228488b9c88c6484a94415ce848e71c319414dec128c295428b5c869cecff21240ca37f9c22a50140cf366be434e760c284a8d0e424a32a5fe891a68188c91a6711aa34397270b05568f)))
(br 149
(br 77
(k 8 11 0xf7053cc33937404809a32339a346fa0c534c2415a2d30e785a1e1f2a1808753ce3223cf331c79bfcd582aa446505798a53848e9c31921ae76f90943444c15aa21b3b232f323ae111a19c479cc39bccdf0560ae4414f97e8214a31d26719425e6425aa1f3011634bdf30d4c842b848ea0484a344c90a4cc8ec251b010d5979061cc465374699e66425a70d60aac494833e61a2328ebfd0d6f9e606f4651a8ebfcb907b214df20a9b99e664193729af94750569c3582b5)
(br 71
(k 7 11 0x4053b2023248334d4b1d20a1a30514b1941b34649a60df333460af51ce508f56490123679b460a20d053ce32ff0a37f892a15c21b59aab1aa708e73ccab28d121be4954237dce7328c8c8a3849be8352ae439c435057fccd721bea51beb9418708b9294c3050e130c654608d80b9c8e8a52369a235c3191a21bd72504d17f9c21be123850985c14e621268a95a6c1)
(k 9 16 0x1c319404abc2484b5428c8cdbd27a09a284bf48e83063b01848ff1fe5cc9e32f30cd20ab99fc942e6128c84258357398b99391d27ea6c65fedf17266a12424f53360a4648ca8266bd4d1b18c139c84923505eafd24a304d53ce126fa944154ad13990d42486d2d410fd3063a70c642e5462e4e160c143f632f3938df20af516a82b4447468d35e66f9fb197fdfc528c1708474c2c13548cb7d7247509436762334110535482b0572529c3251e66a8f35fd830921a30632df0c152b44e64250523a3cc50dc25cb060b1919a5cc364e37ca0a1239dbf010fd16b4d79828d349aa3af3385bf191055494ad17fd9c6996334e4a688c18d8f51ea3e4de354fd3ed04b5093b060a4054a70c94829ead1518476767fc041c2c12964e7fc65e61ff0114d7f9c3191197ea1b276fcdc70851b856a182e15584754d385be830a58ca0aa35c86688370ad46a90d464e16fae4419a6ab259251c27aa64369f248cf97ec2440505529c2156829c31984b046a8f305184b54df918d537d4a14246c750d24b0515682c2582b9399090b96ac142e63a1e6a52adfa29aa30815286f2adc24754d5cb060b19232828f5335565a8d515682b05730d938799cc6fc0482a8ca68e1419aa798a5415461cf1d4350560ae44c8830f929ccdfa105404a7336094d3f4973e4c15191979aac8d8973e546534f5232e16f89b9730d60ad5fe77)))
(br 155
(k 9 15 0x344988891a679a963a1cc37a8dff191426491d69bd4528898689fa85ea2227094a7328c4c51d5091af38cae48c9a64048291a529c319232d139852b4c92a326f23282b4546c11fe3fcb93361a0f3a0ae4cd146a0b84ff8c8997aaac3fd466f8b530c60b7f0a172c19e8fd4485cc948da3adf3fcc3808c311e4c8f337d6acd0c182860cecff80a95a22946f8dfa6b84929bf1d0f3304df988f337e3a37dc2384c11a2f31c2df9393c52986d319a708df304fd988c12727ea8cdf3ce3a6189ac6c7ec8ec61c252b04829faa31c28593d042c6a93f4d1478fd0751f52eb5518a9344b5798a919a5ccfc0ea42c75528920a70a5dbeff8c9412325063afd2828e8c350646d514a5a935415a31b13f2960a207214745360a70c65fe163abc1646df7aa0c2328d116465e60daa192a3c0a3115361a22632df10545b55721f2990ce48dfa405e64fd23080c7542a0be64a1dc8699d328555911414354df8e890b7e0af50fd8792548e0a0cd7ccec3a933318888f2163b0114a4cc55bcdfa4750a3d51d262692624963a511a6a54787523a20e225111e4090623d13056fc6552034b461a79a144bc97be61a99070cfe3286b7d6a24a6f9117e9234851a2142ba8d3090b3337e3b011024c4ff46839b454a0673ce665a8f36fa34379be818e8831bc1b46746b7c1251a42ad5c3191052864a6f8892048508ea34cf3328a19e629955833a1c8d2151d10b031be8322217133c9d2f7ca3ad35ac35829b)
(k 8 11 0xd5069b1cff8cb0439cd31056fa0e32264739a71163890c15aaa9070c64e76f90548c435bee76a814b1936a0c1b6328d60ae42227b3063237cc15c839d333124a1a47b26622f9099a5a0a44493be5051114164e90dc5a6c186ad46892d41642346361070513f82c85ea20ab9868548a982a84e7212d39288319241cc4f50d1698df41bfc1166d7088b5291a37dce425412826d21245a9506b914a3fd1a3a8ffa683a8a23fd1b098286d1be8d70b06328f)))))))
(br 115
(br 127
(k 9 15 0x40c3463a86a32d30a930632df0e987899639a640c8ccfd2d6f8c710d4c96b030d18cb4c8e92d868b98cb7e869b086a32d3a18499aa7eb4d03339190fa4c9a2d3478c11cc5291d60a4c3396a3980ea6754c66069b11d404226071954a0dbf372362253f2d4a5305be37c6f8c1182df3bc0666266ab1be4c4c174ad49b26637d828f39929183054cc7d3442e49b74ad526099968a97eb1d2711f0f13214a82aa5a31b0da466524c8336228ea3769069092cdb1c6480cb4ea2a49d14a7f0db292222c719548fe755cb7d072b1063a4d51054456ac13997620d8e060c156a479cc4f55210aa915299a0a0e3611a288c2adac18887cd54e58d9cc8f99852c142668268c5411ea98293255854a3e6609d22b1d47aa5a2133150a69f6b67b26d6b1107526705379325db544c94346da246d1145488a36735a84563ad147b05a71f27e2a4b96384b99c7b9983d92f2d20b2774919454b96a92d49c444da96ccc0eaa54ba4c4852d63a4e0be3b9051a3153dd3511999cd8208ccfe5a8321a0a73388ad49689686d2269b11999212323dcb506b9242a505ccb6224860ac10ee25a609cc935ac55befb07320e1e27a998185f4b84cc0c668be97559720b6c7d3d4dccf33256254b927a552632d999eca8858e2b372daa693717e7b3333a657626419e2afb21e81ae44551221d1511f3daaf059988aa333f2228a99cfa48490a630d27e4cd3147d3733c5532bb6a82774133a7e0a6338f67d2d65abb07d8ca7a4ae0a0cf3f8e8971732b262b596c3c8c93190c0dd21067d051398f641a644b9151fc974caac3d8714dc4ae1a88a66a22667b9682fccc2662b3733aedfae3)
(br 92
(k 9 14 0x1aa7d1aa60c949bb7c479aa5a8224ea4c653370a18ce7598a6dbf0d1be5a8df2d62253c9b92ba40da3e96a4ec95d2e301b4e681a958e43d0312553e4614666819ee2223f2d246c704ed3e4b0f40dd225a46cd51117630c745354a8e93b256093314195a76a7c3c928fb036a92d1824ce629dcac959369dacc13a8313a20d82739585490c734dc2c1d69e2351d4d91926e77036fc048da3e0b34ec7e4e40c9690f40d3b2524a52c6d1e4cd1b10371cfc33887b8e7e8da24378673eacdaa20671cfc404faa50b587acdd246449d671f07395847986320813d91e73095a3ce6618fccc4aa3a49d3b251661cc0f67393ace3eb560c145349d4b58e4fe0612d88a0ac7247037481ce0a1fe1b272228c86786c0daa23214c47e568c8a67382c9c8c8a7cb62224e5382b1c4851982c0d8224b0b13590c046093f3069e2ccc19dc6410f1926e7e9b93513b4d08799cb69f1124e4451229e93ac6552229d9186aa532759c35befb)
(br 102
(k 8 12 0x54957111565ac345a8999284c94417d32bb2ae22e31c62372b43446e2b1f23e2d4bb9293f45636e34c8a09a24c9561c6a9156d18a841b454b1b47881cddbf0521a21ab5266ab26686a2a9921e99a3e3e0935a9a32b11e0a94cd05071f8dbe48d8832368f548612a4a15584ad32ab8687d1069919c282834cc6c85a468da2c45a762648b19e6e2648b91a1e2644ca8636bb26213798a662a49417e629987aadc6fd)
(br 82
(k 9 15 0xc11aae3023e6f19459be3064ae9103909031ab278c831e9ac106b60b5433891505aa14c39a6e6a91940d8e6b0a66aa0d826fcee2afb23608d4ee2b1f13d9da2afb60be4609be43d03216df478c163895c3d236a8a2a2a4eba423e1e8ab7c2066fd352d7d88cc0d1e23c834eb0447d15b6851184309f44ad19609b69a4eb567623e9b8774e91e23d8ec13a43a8c14793626e06df0c21f4a24ce768fa06d58ec043561e26ca0a3cc785a361378dd06320a27d22d257185109d4ae1e8dd042571ba0c6458cc1a08609ccd531e321cc9d31e16fb9384dcfb191aa63a070138c80931404fa6f9449b91e37dd22048f31e02719d4a18c19b89b1372380863c8e3246c47c3dc6878e86f9448dd0443d034d90f37e5701136599254cd1f19206505258db8c26671d268280982304339828138c2048360b54c78cbee76fd1418f9c668a4a0e38dc64fb7e90f21f1f1a31b748464c2459a28f115185a6242d3399071f06b20d024e86b63bed822ccfb6f8fb0813e89ca4aa0a75f668ba48d98e47cc24dc2c73739c6da21cc9d31df6c113774873274c77db7e4e3f4404fa46ce34591b68ba46387718e8fa3cc2458958419ce6f1b68b04808282acb4582839bb7e3b05)
(k 9 14 0x1d49921f051aa60c7c415d2455aa355fafb0e937e2a8683ed0d444a24dc958ca044a5d286a6486b25fa3a48cbf47da3e9b9cd0d1327da747da321461adf82acc45446a1af94c88abedfa3edaa0fb05464d10fb4de0adf05f455f6d50c73560ae91373e9be415d248c33c55f6fd54874a2afb22b053e488aac8187b3e6226fc356a25a3ea22749aa245fa730992460ad310d355f6df5982664e87c444c90f5586d11e7d22236ba5526fc045a871cf4ab2d6221c6b57493d2d5bf0310f37cd34c843cfe995587c9ab4120240d0f71a64859c68b101889aadf54bf6629b0839b899b54e9286c1267010bb1cc8f20d82f98f8bb1aa972028510560ad56621ee946c48e228dbe446d7655942fd718e941501233030814351b202d5202df3b91135417dab05102a4a6efd71aec4de3243c33a5dc646474b44df8284091e4e9197e98333344df80acd221f2853446f8d337d22b3202207017e87541447da701748fd40daa40480c0dbea92066fad5371d)))))
(br 99
(br 125
(k 9 16 0x12b054344a88310638c7d1a235230911a0a6734a912ff1fa6a85350d82146831e6712743692e95284749f223f158893347d276aa243f4e24684ad4193bcd4247d1525d2a731d26a88d60a6e1209d80ccc2166639b04a1ba441b2c469064a82f9a512a311199860c2460c664e05f9e913338abcdfe26a49d1f6aa243cd1b1523e7999607184c9c4cce31f6abe5eaab27e969a60d374a73054895b0d58c84dcb465cf6223ce0b3f0fa44c54455aa4551f444cb9ebe5fe0659fb0b3a8cb3f5199f8fd8aca4749be147390838fba67f05232d5121659aaf97aaa44e8d61f4d53cda634c8ca344544154d93c65e66b1050e6df46a6c50cf39d9be3a884a32f3202df39849de66b1be7f8f39394cfea160a9422b5d1ea8a841b7cc18c9434d1be749832d1094364610936b7ccb508e52132d609d6520399c72d40912511233065a751333693af311536a1a20448dbe719d65a1453a8388832e5ae90e913f28bccfb1512d2764e1f49d9f84fdc67d0a29d419ec4189596a1a0a2834eb060a32c2468b369093d4424a72d39b7d4a1c71509db8e2a6720ac1036c9d1520b037ab2c136c18a8f504d9458315a08712943589b39915419466a3048725a8a87399a465188b7c82899b05238885d22c67306320e3091fe2566b9f99c8b2767fa4ec18abcd1ab9)
(br 113
(k 7 11 0x1330f4148884ee7f258290f24a1b6824cc6dfacd11b82bd47a8f581a1e971f2a11213e851cdd2220a9bbd4f924697a6e1ce1ef34690f4b87cc6c1333766bf49b93782a121c2849ce1ef350aec2824fe1221315468df05748a1415ea23446c2414241c6c425063dc8e7f0529e8a84597c7323a146228286d176834f418849b54253c339f44c62a8b13f338e30946c3de6b9)
(br 101
(k 8 13 0x244e13fc26df28c92e1e66d1be7550a944659a3e5ea494df1317cc3c82834b7e32ff091c1501798415331f7cb3482bd5060fa66be481ba482a16f54b866bcc1d4c2f950aa4246e9878c17f88ea52e9202e11419ea4af31ea2546d708709b5e719109212f3918749f62a3cd83054186f232df0c182ba48591640dbef522a7a91522e32f34684349fc64dadf394828da0db234ae02304609bc529c26d8cbcd42b91f24c51d426463e6662669b20d9a10a7cccdc24244db34e90998fb8484bd60649d33036c664f09212f51039b8379782152da7c661e0db254264ee113fa785f45470a0a415026d929eacd798a308cc3cd266bcc0d2e9384f9418de3e5033ccfe990e13e4fe106389367f4c8834e86d4a88fd051944c25feab)
(k 9 15 0x305e6448df182305c2183295cbce321bf031bf1b7a8f543c8d8d57a842aacb97490f253190ea9492d70ae5beff07a9fe849a4cd1fa96a124258273558df20a1f632ff20acd549230c19394d475be84c648da128a84e9ed159f90960c1572f39587cc6c84909749097ac0c3a5520698d9d27caad323a4b984bfe3e831039ea324850b7a85cbcc849c30f9585ccfd1b1eb0329e7ac7c26ef35c8929bf032369bbcd53190f9668f35cc3d0610f7cc7c41572e90e1424455be84ae5e719081b7d7282bd51a0db194dd051f27ac2c7e9f30f1097c9054ddeb031092965606137e37377a8f5424e10db310e636a9632f35087989ba17337aaa5a68f1d23fc384db0f6f8f50997fa1ee912b50e3281a1edf54848d3730be421e91c25d2464e93d5beb9468f9264fd3544147aae4da3d54adf06d7cb05421fe7a81f64b0374aa5a61014258219d010cf1f4cbe49bbf48ea12e910d405823a434c7346b06120ce39cccd30d33f83acb4d333d0d32ff0f94958211ac18483363ef91fae94cc0d569b))))
(br 111
(br 125
(br 92
(k 9 14 0x4d41ce2b4d4a422cc18cb84425353a9fe4d51911b159d9c24ecff94dfc456767f91c4365a306324352d4264643d0994d3c1668194859c65c225644c34448e160c644d677154699c99884a1a88c8c8c92d88cce9e4a43d94a44c943d9131916a14c7146c548ca2a86a1323a3851c54529130f11594a4a14a5396c2c445199f94a2d62b33b3a1c94a167a84088196ca42ce5ad50fa2ccce9f8b39692d60b86324b48d12346cd5290ea79a52244c146b56121f45acb4c1182a50fad51413f8674893b0a34d29aa0bcd828d8a8a89225082369a5160b5419c9da6935598830e68d60b844ea2a534d591881245664649b60ca61b271821fe2ce7670c061e246609672b2065992d2668d60a6c92933a6a26224d5111667506722cc16aa234d16620c39a3582e12564889b59840a6d8329869354449384db04a34d1031cd1b3b122305023eca62b37)
(k 9 16 0x849234a5252b94c474dc4550939c9c971372172739a6c4b6128a8ff49e0a24709414939ff151e70f469dc7f8ff24b2984877137939cc90bfe0aa113a6a8970da68d1e5243d2b4ddc221282a744a6125060a3ce2a7393a0c42c4b46727616fd1ab191e64da329b93a6ac164e13a90c1427efd949ab197a8414cf5d1199fcf488a7449c50a1c1a519419b420cfa979f94b2d7faa44b62a415821a31506982a52c186921465112229091199826cab0d939114667e7b0829dce61071123290c14fa97129868770ee7326e0ac10e61f44dcce9b9f96112a9bc465a1dc6926d83157f82861a46491c349fa5b1540ca4939194852e4867e28e93cb53f2c29d91c15ea3fc9b04dc466e6b2ce9f89f92996c664e7b07d948673983bc4441c85197f9114ea5c9292d4f66e1cd293fe3227490cdc8cbfe0ac170ad44ad2f20a27653472524bd2b4edaa435221227512b4ab549939a5e122322527526430b56122526a9f67e2764b1ce5e971a2b0883848d58ca2a1d55186d1dea4cc9f87397a5c4a63286d1c13a9325a3986f4ecce224852d86cddc24a4d5009b056aa55829b09d26bd404d1c6c29d84a321344ecd52f4a61ae1252275ea15c949fc82a754a4642766a94c35c28320a2661a08340ca5057a81f6531970ad64eb3))
(br 121
(k 7 11 0x4052549e0a266b9173278c85c9831987893a2a60c656a9b03051ab90b941c9e3224f1950893c456b2b09d9387a87d2e63327418828e11023eae6327ac9d6ab3033566b5888cd2960a14a8d9274e647057a91d46c29498b04eea1808830b941c8c28536419723fd768923a1cc3867a8eae5060a219c9a8d0ff1251ab54db04304e1418102673eae4e15aace3337)
(k 9 15 0x25a8327481b061eb90c19baec25a4ad3a83879770108ad8e6e25693a0cbb25aa35c83d81f52f2d9ba0c4de5a0cf379fa6d6a1035ca3423536b560c645090f4084b9930b43e02294cd43cff03a8fa34c65ff372164c4a5879fe8f12520e3243e021270f233039ba6c8c9234c5018592912681cdc4b88352a761e19267075419933f7fb2d5232464a1e22b377fa3d76068a764e294cd3ba0c465866689923295b56129759bf44d94a13a775c9275990925aff1ff27958ff9b8474ea43bfe3226e4761ea520691ae51a42430d970b094a948cb0d97030752943a94b3741bfd2e26c5ca6e25a7512d3acdd062228ccfc87a232d30536ff5a8b514acb21293acc24e8352cdc4d89d24ec165c2c23e130303bb05964244dd52c30d14268e32d439388924ed19ba95065ac6ca188ea24a50e681b044651d4b9124754a839b854a948da3ac165bfe0ae915226ab948d1a405190b9406332b5096a12741acc5994acb828bb48c8ca0c80a84b51129188352c166e26c4b88d25e3212ea982b2c508a14648ca43055480a3239a9c28d24652a8572097828cd94a0d6b37818834542963620d6a4352f2d0b92351e4d99627e8dd1c4aec6a1c9d0620d2f1913611b41a95970504b8cf5b26666cfe0a09941a5e1a2cf0512e758e84992941cfc5d91a5093f41a24204a941a5e3227670a3497106b58acddfef5)))
(br 127
(br 75
(k 9 13 0x2acb521f011faf52227e87d294c3908b52aca584861a943aad64e16a9387ba435499549193443a8bae95a87e9d27d1d2b51a2a53d8859f474ad43e96a84cad46830f59985f1dc73619a62547720c41b84a90d199aae220cf0f0cf27119222b5296868307d5a94a930a58490b20e7e46452c250593b0dd22228aa32a96a8174593ba941de4e344979de667334d821f4a510d4f4e221b274544f67e1f6ab2144921455ea3043a8fa9342e325f0a52528aa5b4712685cde964350944496a1ac19990925a84ba4d521ac1939dd46fb26e26e35a659a2347d9a337264be1468325643e629e94f969c44cd465f0999ae86134711f4ce1744d3343382fcce5a729f54737548969c49527625b335197c0be66881c14fa993384c97c4b4e52f9f547375d88e97c948ab33c3c27e672229d0e30995c14344953391d41613190a14151d153113a87b12a67408a352cb42ae860e67d264d110eab1a2414fa4caecce184339ca7d26547377e91907d4650584a5a07184a8e972b0f6528505293ec8438c769e2fcfc1f64298a5a0e6b52accf0f1fa72a5a2527d9091947686242994448cc1439ad4ab1861d481264fabb3385ac65114748e8ab469332151cddd2030e632d8884ea6433b0e424cc7ecdc41cfc9bcb62a30e32a90679b82423b33cdcfa4a8e25fd4f55c22a909f4cf373583e9864ccdc24337464faa32faedaae3)
(br 147
(br 125
(k 8 13 0x29452d3452b8486be4869122d4730eea308ed37ca642868324cc33f91941509454a551b2c5360a1a62e4f652d36320da7f2961229a94a0446a44145463f9525cd062af32327c86d1362a4547f22aa35c9154650952b547998641882ae482ad4f64486726a9ec249d52ba44cd26454a4cb4a4a334d79877077a1a4c958ee47e0a8c8a51748d8abccfe046c5505434cf4d4bc0d1469acce3bd8c9d8a4cb61225632255490bb4d2362af339870a3496a1a4352b2b0299bc70a352b1906946a244153a244a50de95968512d4e1869dd4609b9d8b5286530d2922828d8a8689c48fa329582bcda6c1)
(k 9 14 0x3a43fa0c42499304fe3ccc133aac2d52616ac186833d3485264d57ab4c449a27aa321eb0b518fd16a9935423ab569b04608c114360ad5f2355ea6705a99cd31a2c18cbcd373705cad5d2798e62e4c1234749e687879b066eb52acce3847b3f4709eb1b10f1a3055287b5aba4224a53fbcc529f2424b52ba8d0613760ad4146ab60b8451839946b560855c25e71908da65565abd44150f20d4a183055c8519ec1ce0ac15aba4ef2b1d2234a1608a15c88d9d2c30997c98274a6e732628a982255f23e4c19ba8d6a254912d5a6384f9266519a71126ea093340dc2c120a1bcc1a0882b042f99b154c8c168bcd562d4ab3947cb54559035a8264e681ad5cac110352c46b056ae9152608c1469424549bb056a1332d08d8887f82b0556f31aa60854d043049a3054b33182d10958a88d60ad5e6d34d87c8b570a14729ea157417ca64286b516aa37c9cb1115218684a960a46c5f1ed6ae925a699058a8b5a8c414fa4eae442932a9a08d313b69c556af341c7c28d0664864aa4454c1869e64c5157aaad323a4a13246090a0fec186a3e224851127f79aae1241586cb))
(br 155
(k 9 15 0x1d293186cb1524c9a27d8d18cbcc748e33f452ba49997868aa51e295e673046a444ccfb60c54cd5c8e91f244bec45511354cb71b25521fa60ccc99bcc0992fa05521f64cc550ae35583a4e6499dc8898279a6c799d2e35a99c8c8e30e355bf4414ced51058fbcc26e3ec1998831dc359063ba74ac9cc2162a1fa8893ae37c982670f945556828e33d592a94c8232677ab54e914220a8d324cecb6188cc4439662e93cc1e6734db056b0318238e7e32586454909298acfdf61154a8e2e322a7ca0d6a38c41a644549fc65067d121529217c8e58aa7efb22a3e51541ad50e3d4890c9999868f0c9619f6cb0454e28d559155ab8cce3e472c55030c18284cb055644593330b5ae8b58aa066718238d56186f964888cb447e22f93056b573ba8c2647ea84c907d8c9337a8d53a488bcc74b0e7e6d0c97a9cb151d21fad1284aa284c9729514fc79a328d0f561b24ce891194ccde1cd3268b051e11b312947e8b5519ab151124688d23237a24857991c25a8d79a1c1f438a3662132ab081254714cb24b503e92a38a662230c7d6aa362a1aa4562230e328d11d187156a8c30a29f6daa6a3b3388b25126771aec09b46a64d11f62a1a2c18e8a326cc334411d33ccd0f60ad61a444c32d44dc044548988c7dca0613462a671154ca3c1f4d126576fd1192671d548c326576d57a8528c180c7496c440ef3104dd74be3bc741123aa6cce2d4be3bc466681c7c5d8a9184a3529a25ac65e61f30f1830d4843e56a27af954c446a89b1dd82224f51827751c55f6d3)
(br 67
(k 8 11 0x38d0b22a7c9cb1f11911196c2df73f0ab47dc6bb1094b515a19f6d30e93cdf6465151e7291e73171c3c424b52ac838f9971b2663ece646d0607ca0e371f32c8ca2afb51855aec4c5d27ec3dc60a97cc042a6368a936f53eda747064b8d76284c92d6961c68f9923e56aa341851d0ccb1f28a9760b91c62aa399b8c7188351841ad63623d113cca31f2c199c7d5614a8a8888ab20dfa6ad2e62e38790d3d47aa6da757)
(k 9 15 0x5db8ce117634583051c70f109818e35d8cb0e6e387a8438e1238c3fb2c7e9972961b241d27f5c90308c9d4465eb29619a31b54946831ea5183a8a294cc5d260ad46a9821a31b45501153194788f14ad53963ed325e1fd96305a60d5a59f260a7f091832d45546fb0bb619d2719c22ec5b828cb38d9238d6a26264898ba56ae3878464f53463681d0c81a6ccb0ea40d1a36b8d56156fd3040d18daa5ea8f2366a89926dcb1f6983095319454868898accc849aa60b4c609aa749970f7d87ab4c1830d0a92ae66f569a3c87861bd59255b2c6496a3e49787147c5556068aacb58acf45596b3187b8c38d925a881946c920699c14de141455c695206519153e5c68f26d563d42a66688a02729017aa6da71fab99c96855bf42d4ff09959151d23a47fa6cb63e1e71f6985c8e1508b941c64344c35294241c143fa3e68aacd3262609f21f2c31ca7ca8c454f93fa0cd38fad6360fb399e66992f19dc6ab0f3a0882ba465b8cf384ae41c69997a3638dd260ad61e23e84aac7c9317492b47d82b516a38d5612960c35157dccc3e5c6748f538c559ab1f648749831f82909306330320a5087ccad6a2e48a91f7cad506146658e18fc5428c737491970b05571b1fa5a982d31961832d0e72f32df62d47371c3e8e206a58735091f3791b212a341c1451b24719030f94a9bc3e48a9f2738d9153e546838fad4106cb1e63e4f33388339c7e3638c889fa65b2460c160632c7c844cce2ae30c13e4a71f51aac206e96592d2d4345565a94b3d13a5c96b3171c3c2031d16a60c351ba18445cab520688a02c18fb4eae77)))))
(br 121
(br 155
(k 9 15 0x234cec12cc1b6227caa4988a92145496a6734df25984699c88b4d822ecc12cd23272321a7193e9f6689251f2fb13a60b464e3e44ce3271bf662a51aa94a828c82d47d8cd3c5a89faa4da20cb53e9274ec94468549b49d379f63056b3588860ba4e323f3b0b34e8b560c9e0ab9136504488c21ccfa77060984b65d916891565a82fb94e62d5166982248533ccd829b8f8659674f0de3e9dc379163ea25d22443eaec729165da24459a6a51112056ab30913788326d165ab06322445c8875da245596ab3142a5718549768916af92945a93a5dacc5d8915989d2950611a674db05a31d28282a224ccbb689613442ed1219d67410ab9884e9bd250ceb5345671109b2a5322ae825a85b1cda2f98f8ad848ca459d06c6670cefd1561bd671171b349a9f28e88ea6e664d4449831da08c13e56a214bb2d64a224c109d9abe5f62ed1d718bb05dd04dec12d632e1)
(k 9 17 0xcb1565aa1223662e3046d0470ad4b34dc7c558fb2d9a634c6a966bba78b9354385566734c46cb9288fa6a966bb2f9331c65ca34d34d8cd2366988d71aec1f63e4cc9194b0971ae4e60cb2e6634f1a284833a6c7398b8c689361c482cb47d354b9a7c7eae770c18c87f7483faac102d19285dae632b55991911660c143ec443a60a8a9110c1a0c145ac55733b09da04994a44496620e7741828288c341345f24945acf459d847726c9ea4ad188b342668220d156a8e5355f22a48d888274d5a0be4a091a505571111146ba446a6a234d5a0c56ce19af911b11abcc44e8e62e51a4a4d5116b95089d22c969824ce7a8c860ccd36610e9a48a992b45561565cacc305565ca6d6b1d172509060a296a324cd3661558185565ca6d6ae18f829662a9109828898e9c2144a90c2d519e821a31fab88bb3aac45838c74e11a2a48e331263095d84d663090e28b5ca348ea124494aa1718d523288a2ab925a49439ca6cf092520a69d9a87d92a5ae17da1c8c8b974841cf4bb2d45dc942056a5dc64748ab2e4d58cd3d66213191722e5424548accd5725658831065a977152944d906c11527c94a6084db056b291f2988928e24cc565a535a60fe33a6c41996e160aac2552252996d52622d5ca1964d9066108d4dad582b90cd385562ad9638488cc5069d125176b53466a16c7717226ccd2e4955596a67a082e4df41344b59dace3e4548abe44f5f30912d60b84296127e868cf5357ca7448870a74a913668ad5f225ae1608c15280ec5bb189da59fd67291220d6c152b544d6125754d8c848ca4469196ad04c18aae5f727))
(br 124
(k 9 16 0x30455bf51b23c59a5c186715991e6718620c731666766cdc34d8220d330c134536d3182b59b87723c4ddfa49d37608ce9b132cd0c199b84334e13baec19d324dd82b595895c24a7a6e424b53b93768c6c25709334a264bf456d0e25d86d516a0d34294442ad53615b42944b584b05670d1826a89b9889d23c59a571b09795b55861058da3d9a0c395c6dc3010e62d44699a734c84ca0cb50ceb34e909212991365999d561573319a4eaccc347855b345d8e67716a8309d436122159ab30a9215062851ec38d9332d459b44419670910d234ce848678ea6c47a3650906a513626e0641b858222b3b1f44189d435670903fb25661fc52a629d42506c36ac7c6990d84935435c2157098893d234698852548d33c350912f9ea944a69a86b85825ac4d53d9da94b6a1b096abec30cfe0c38faa5161c2668a96196c3ed4a0892baa50d61a2e6e424cd384669f763126294cd59cec23a98ccd569b0fb4353764b0cce33499b84b31c2c11667f3b84a58670bec61c352ecb)
(br 116
(k 9 15 0x40469bf4aea830527a6991a7d0739bb442266efb1c6a0a2294894c9492c04146521a451a0bf54b3120a34c348fab594859bf5110264754b8a2fb59ca4d529e4dcb368c152213a699f4698ced11296092969bed4b2724a494b5948b588846a6c4ad37a0cec9692d46d3e0244472ca432e532d039ace5a8acec6a85326e53277d93726f4123e9bad49694a2d56624c3bd2c6140d834f2464e9250feb56092b26c5aaccce274c165c9e0ab91c612e8b272c1a7a4a2347d22420cd35292e59a04274d244847a2c6f26d02c1106699844593a4bb8e8214a59a3c1ccd38f854982839bd5c71a6f1b688245a2b314a59956cb0fa4c5414488f2949112252b06322cda337156e37ec740e328bf54a12eab06110a517ea5ab34c8b3156978895d2752d6a811e7559d3ccb38e3a11e8ea4e8dacc5292659b2c5995732d2ee30c1444d15993d6591114ad171c94295a6918a571c7c3987f182612ec59891529ccee4f541938525413999ccb4bcae0b09)
(k 9 15 0x11d2664a38e2217270cdc5c9c31f6091d30ce11292758624a8c92f298eaa449e522aca18e91970ae5964d4a79662ce12990cb25cb361c446588f12ecb55b8602e50559829b9b864a6c4bb0c99a628ea12ab658c342444869a46331d0918cc4484a029911d4493732c9bc3522c9598294cd1aa117292666e1b4a543cc55283262668714dd7652a8403fa249d98a4a9ba1e3a24757214878493f1330905f4c5326766aac44662849371c63a4ac94a0b253346a8e5948c388cc4264d55995709ab9294451d424ce08b98a944a5119887d20c5f52b0d969771bf44fc9aa82e3849292e5826a8978884bc251115652bf4224a525e12d514f49d72c1b5852cdc325662cd3260c9c27a448eeb34cc265e192b34244a52e27566c312794ae59612eab12d15671c952f4ba64a6a3224e4a13a529729320e5a29ab5ca446cbe1ac112e304979984ecd50d8188921a9ba4ec15c841cb4458ceb952b2dc2fb)))))))))))
(br 99
(br 85
(br 125
(br 127
(k 8 11 0x1332029913387a02f92564cd2d809f2137293e486a2a1ce42504d28d72b04848e71468d90896c04969d47a8a384a352e1030520a8d60ba47a99a5290f3488aa0d0f469010cd46a530f7cb2c96a2aac84ad1e0a2228929496b06ca0958297466a044e92a2549d3d4cd408cd4c9144a89ea5a1dd9a958a9122758269a089fc140bf3f3064f0912d52983190cd9fc443894d608bc9442fa87274b533a08b6ac33388c551af3)
(k 9 16 0xe932cf347c11a50bccbe32c50bcdf23ce1e3e63f3d1e69fc6425af3918cb4b838bcccb0714693ad57cd3c14dd243daa65887a7f3d274fd79a24a08f9282fd4c87ca85aa50d0f2527cb95824fc8a9f223ef94fe22993f48aa1e8f8fd27442af48d9fba47e8f95093f8891f4fe02d50e5a78892347f9f87cce5018fa1ec189a6c0befd4c91a282469f26ac9ebe0e27cbcc7c91ac1095224c111a7179b54f7a78d519697038a35e66588d6abe61e5044ab54455d260a34f98f824f3f7ea6445491bf5325e93a46ba4256892762280b541fd324486aa0d3a0ce8343d1ac14d81433f79c147e8974a93b1108974af41ca5f47d0f7489385f8aa233f79a3414193bcd124b879a362ad511543d277988fa3487a75aaf943c243e4679ca021f3274242f61221e2b3f7987cce451cad018f8c10a0a4260ce626671fa1f313609ab0104e52d32a2b3f8986aa84455aa7cb064ef33f8fd3041dcce274a6d509aa3446cf5f2cb08725a4e982779383bb0612f387a943cdaa45479c9df24a4e924ed514193b2c8a9153e64ef33f94111a44ba44ace244ca53e542d52268b90622e8d3e5cacb05097d4a0de3f8469c613277cbce9e3e4e929a4e5f2d58fbd41418a99dce48c9721ef9077455ce104a79c5f29588fa7aa7be61e998884adce7f24673cfd0f7e88d2720ca88a2b399f888a03398fbe546234a53d44e5019f88d264418cf394063e0ee990ca3ba361ef96591121288a34109a7d04de11c88a134f3f8952644cd040cb3f88a128d2fc8c2052a445414c83f93d0e3612fcfd1b1514d8aa0a425421fe02a505f9f80e28d264be53d3d3fcfe460ee9903fdbec2416a27193be5e6cd))
(br 101
(br 76
(k 7 11 0x96a354143c5292d8ac0480a060e72d276122428492187a25fee9212202ff28287c25824250152bdc8988a92f0f709eee503fc9d0f4be5a2349e9a5fe12d3fc25254049691b1570882a2a809dd4a2943f97c2fc951566bcc3fce111f2f872a24ff13469011fe7090124d370f8684e63e8329e9e93d4183c97d363bc3c3fbcd9af9)
(k 9 14 0x4fd2f19af70892849579a023dd0166c3c0f260a4e963ce5e43e763843f5126995bfc1e5124fccd25ae13e5420da3862a66bcd2b1320223f05203417c91d404e98181131f43c744063aa523a21e02cd7b89fa1de614a7725c748677b880a04791cc7719df29b878f713f7cc4c44bd4214897ca06112f987880a8436a55e6e10937c8f5799eecd37ccc3e4f39f873202f33de5e3e466a3af78f9134c43ac741448179b3440a9428495225e6e1878f33e41f33f47d431d10f8e9ca7b88fc4c82a82f77ca6ccd0897c9e6e1080a3b1f7c88921de64bd1f26679c3deea530844bdc7cc4c21ea121e8aa55e6e101030fa0a8495799eecd37c947ea02729e6464f74047bd3d1f8e87491979a34609131d1468187e89d8ea24c17491912a2253b41235e6697f84a92629f014391af3668339013fd0ef3528a52248a887448a090e8952bfc395414491d3cce54697c4b9126f7ac5c8790f3cc47e1ef91e6e19e879a1ed521e92be5fa12f0f07325dd3410e913f43eb6fda098270c663a24660c743cd830508321e4623af344b847e91347c4d9d443d366daea061fb0f39be542087a08cd4b4ea19b4134c4443d2f05131225ee504439b5e6d513f455fe1b4cd79b852a33460c14445123a4f343d82690691e72798a461274dd050f4492ed501fd8313798c17fb853a22f0143c3b9c20c27779a548b8464ef2f798f3405fe0eb4f125a7a567787a4c8b9ee8f9fe23ef78e8ff79a1c465e62824ece6fd0ee9d87a254b09))
(br 77
(k 9 14 0x89be4ff3dc7b9ca7cc042930f8688ec7c878a1a1e3b137c826f1f4690a677b8ff7287ca3a8580b04878bd80887a360622282a344b90f44887a1d831d7fba44a8f74fd0f5290117afd1122032f91bdcf9428e53844bd1f89be42b31d43d01978cef76081a73f7c92f7ec4c808c17cc7c306022f5057488e881a0c4dfb0f21e23ad52d691b063ef729c9440495a2661528bd17a892748aa35d2112f53e49187397c044be030310112a6714e3ef76a81b5c2890697e87f21cdaa51ee4b820e270f93a069d21e418ff1ee7fcad1f1f31333a35830926e89885808ff44dca0f989b943e5cb01398ff1ff434183f6067bc044ae5f0f0c18694380bfc52883405f2405831f3b87ec4c203338f88792d3a8fd4b602730ea3f61e3f6027989dac3f4f941a021d489b94899fe81c04f3432f87c9d486848df2fd89b948fa2639cffa1891a272d25b0d1fa6197c04fe39d373dc8690d95bfc2a725708a5306570f0fd235d23fdce3a4739ca468fe5f3862a39d4a11ae560843cff2732f46ccc43d2f4ddfa66a4c97a7e7f7cc4c8a94a60843d1ac17b88aa35d22031520a80a95ce21e9cc3481a1e4c6728d272cd7cc7cce99)
(br 137
(k 9 13 0x7ca1d8220a873e5aa74c3c25c890ce8d609d2ff0f31c252be67e3e4f31e6e1978e91d30523afd19a70a2a528e144bce1f250f39f82827f79a1d124b87ab545443fc9e3296bcd4b170f38b8529f260bce9e3f4e91124e85d3051af39f8a525c950e260a34354e18c8f3a0a245093a3a4d507379b051a2ed01232f3529fe5e254971d28d0fd3ce7a8706ad0535798fd282d57ca246a9d215c8779d3e1f091f23d429be5fa23a34a25d23d443d3af96a81c48550842d053af90c23f93949d3a21e1c28549e829d34a25e66f1fa43de623e8d0e666a662a3f44fe12424e61fd16f31e67ab54da3fcf30de264fe691117f8ff7e8ff0af0f799cc1144f8d9e63cce21cca68744850cf487a249f8459c61ef31e6929168511f43d0ed521e8f87e9a5fe1bd1f11279c3ca0bfdc21bc4fd0f79cf59a997c91f0fd5093a8b8275f31f84a1c47d0f7cb8582830897c8a5254ce384415ce1fa877ca8439cf9438f945a94415ce729391171b1caa1d3c9c883a1cf5f28d6090514b0114f4f542282fd4490f4249fa1e8b46be4469414488922d4af56a85e9417ea24448fd8ca548c8617f919849157aa35d23e47c9cb3923f1146c505fefd0c1739d27c84465b0119af9a1820d9af98dd3c8d88dc3c7fa0dce11f4fccea1a0c82a82a1aedf23f4f972cf4468ff86887be5417ea2532232612243d5062369c9cb1d1f235682fd4494f0bb969ab0f17666cfd16a11161d34f17a70cfc2eccd848bd3351669b28204e187a7e670e64597682109a3cc5411418494b4f26280a833f6aa54889ea0d53064f4f135a78449ce8f0f0453f8c19e91544cfe1253ca3c3d3f45a3419a8b08a6a91a73a388127ea7a2c3fdfa895d89f88d505ff3d1fa4fc8abfe82893fa65e65f)
(k 9 14 0x232f319ca30de9fa1f250897e8c179c5c798f73ccde2651b3ce1ee129e87887d04519e74f808a38cb346a8a322de628c8bbccdef50202e137d3c2951b80a132f798384a5264256330939cbc425126084cc054b4f7b8e91eea50997bb3448c9980b861e182f328c14a60c0434ba4c3330e91c5123cc669e7015290160c2425cc186826b2d34b04a689796a9602997f8f743c37bd48492737860d3dee264f787b843ccfe3f61ecd1fa7985188cc25e6731323f8de6944bfd072b0e7809f2384cd7b9270f91830129a1c3063a28c8525602ff1c2668f752c94c21f2c10f9475826aa9443a747c91d38582748f53e5aa89234355ee48cbb74a561228c809f2c11eae945887ba4f9095406127389d7ca947386743df2cd21e8082769f017cb8428e5614b4118252b9cf980bfd323dc304d54384e91a877486089d6aa1df3090e70d2f94c90311d84a25d2ff0997384449d84a8c3ba9e53cff43e2253d419ca65f2cd24a60845682ff14328680c6ebef94cb84454893e5462068ac5d09749096abd5071f)))))
(br 84
(br 75
(k 9 15 0x10345c7a8f53e59b070e7809177a865c4df21ec8eb2e0646448c1465c4cf50f965a22cd7d87c9f47cb351d83d3c405d244c4dc05f27acbc24f078287d8c888ccdf6ff0fb668ff748cd829190fb057a8f58e87d474415f6cd80b7c2967a0b635b8c7ca0aa3132833e841b9c419363eba57a14643d96f93d418c9b20d0228d0e20ca33eba4df8e87c9f6cb1f2222f97da8c2f8e3318e341a6444435907057db7d9a1053ea942947b3ec747a8e33e64673888b3494a22fd7d8fd1f438a56cd20e89c760a751137e9f245dea3d4cd7d87d475fe3ec66c148e92b7f89989bf43563282bd5be8303ec15d217a66c143e97a66c55f614aa33a4cb355ea910e98987fa8d364160e4659611d40c648e99b056f8df3fc889254660a32df2cd7dc04873f101529074063a41dfe2565954141a3a21c998090e263f4478df4dc044c8a7c143aa0a4cc05bf13738fd71883c9c6f91743cfa1f60f1d111474ea1f43eb7e0a23d7a1952b41d331329e50dbe37c83958df266262271d17a4cc060eff748cb097c9d0232d4a7d20e4785f2954620daa4ac1d5471d65c5c32e2e4760e89b7dea0cd41b7c528cd6fd044c84e5ea5f3fd46658ff22282b35bf0b14320d3219a836fb9c244e320241e0a88b34f59f90546488b34f5a783ac4448e9f053d5be1d288d3d077f9ec4894a222750a32fa4448a0dfe22e9120dead57dcb4528df0811edbe9b23c1ed4a749eacb8e840b34a51be87099819c67d878355ea66bec66a644c9f4415117f8e98e9056691d355eadf41889a648719618d1347a94829f2cd3d407b31b7d4a5e86340a6e029d1118988f8088347428d364760f017c8355f620a9183c9c41c8f828e74bd33132268b9138287d83c75d241c89ccc839d26abedead3)
(br 105
(k 8 13 0x87a4474ae4f53fc3ccf5244df071ee8f9fe1226f1225e97e0e20f051074557ab9294829f26a94af51153e506ff7da8c8083d89bc450ef75188ec04438f7057491d3542163abd2941d47b82ba49fa5ef9928ff1f30703dc1502e93e8f9252829f3074448288fc1502e91333de7e41d1520ef58f9157fb55f643c3e5063e6024f20e8987bcc63e1f331878f91f70f405fe674ca6c7c9ea8090574919798a5202f5a68e7222f73d4f99e8a51f252a04a7a3e7b8e87b9e6b93d43a4f75cc1c26705749ea21e4ce22877cc4cde44c7b9f29b0f32e86f0def35eae47c9e6a5928811ec0bee941d023dc14475ee475e6bd1ea495e6a511b3cdea83887898a592be4fa3a4f720e8fc04f920a7ca947484181ecbe1f3d7cc4d328f)
(br 80
(k 7 11 0x41d724148941d9a8f06d82893c151d7c87eb55f620f2920f056fa6c7a88f13615e26df8286abd51206f3560a2e63af320af50ea7ab7e0e26df2931371befd6a8a33f46fc1646474283133edfad544879c4c8d9aa79ccc47e3a14c9b48e27253edf287)
(br 115
(k 8 13 0x889d26aa44225fedf20246d2b7fa64528fe829f27eb8c4165689848972e93f62e44c7cb353220244c4dbe43d0514a20cfe9971a4c4187320e0a3351d20df21be8dc1452bf44463a446621cd4af78c8b97488191529511828f746dfacd718fd0a6d3cf67c8fd52c745e8bd9894ab98085ecc4a51331511946e8252c1452c044cd0e2827d8d8cd1393393b3d4cbe6268f10271a02202bd7491544443e828886720c33c3e62fd1f282c7c4b6628aa0a7cc4c7f91582887cc5fae90fd308ff44d410bf4f3f623014c87b19a990834067e22280cfcfefd105408969fb2345532485190bf235eba48291948dfa888911fe838ab55f61138289980a942660623b013f6c63f44cc065b31080a4ccf3f1013f532202989d4813691f3d8812228e9d512832067d91d7491f10689d3e0a3a444c65317e945be9b)
(k 9 15 0x717ca4c4a85f488733d49fa4ea7ae435a4527071f222a693d43d4e2cd22a83ae526cb080c1c83ba5223ccf71e6145ef075c8799f30146479c1d9a3cce927f1511d7489379c1c41ea280be6264ad17216958d589cfc9b93389be4227514065a4767290c1dea8f1251414959a997b898b8c44dc7157989980866c041bf316a9318e92322491b7e8313028a66622644cd059ae37e8969024cc442e6a6bd1314c9312e57b413544d8fd3cd131d748356263ed0422a46e82cd8f8cd09b98bf53d89a65f23cc969fb171657eb7c7e9263dc745c85cd362e3f5be22e6fbd47abf6523ccf73fc7d0d23ebf6822243a4fd3ccfa7b8ea04226877e87ec4de645c4c5fadf7f89fa04a30a21ff4d40b7dead50fd3fdd228c378fa4c62e8f798f33f5bebd8c8464a8bd64ecb22ee31ee3d4f7478cb3ddff2b1c67a8f5475ef1f1be3cc4dba44899adf23e821ea8f23280b7cd2244ff3d5aa1ee53dff2b0df7a9ef1f1eae33dcfc08ec7dd21edee9b92874ae62e3353213748c7513335bf232329588ec5dd21f4cd2831371c543363e718d523c991c6267a84dc951329ecd3d602f982a0c968917b891224ce2025f3d87d0f6952027ba143e6021f3012fa1c289963547d334bd2fa44de19b110753d866c45393f4d30522a7f871c559a9912d0f73f455727faf47ab543fca3cfd1f66be50614a37d0217d330f07d4c8b93d99c414f9908fd3343fcb622750df889aa4b5329120a48d7a17d323fcf6132df3f54a445f3011be4c8bd20499a0833bf4df34848a83131031923e7fc45aa1c6a9c7cf614623ebd3f4cd3d9aa5f1fe463a4a3204bd2647f9ecd58a81f49d8fc9466c44d57ca0d36fb)))))
(br 82
(br 93
(k 7 10 0x39cf537c6f9aa7c887414d573c7c22d0f798f56f8f337c799be8b5092e20a9b88b87bcc21e1ed535c4c4b492cfde66f8354be8b3e61e37c35612f3226f94690922c3f5f299113458a094d2624c8587714e828b7eb7d42354a3116286124cbe52f0708d709423cc8391b0514f83a5c92b9cf625c7ea841fd430520a43c3fc6dfae74c89741546e3)
(br 96
(br 125
(k 8 13 0x10944c79984489138088d79c5482a0245d1979d3c5153d84a4a20a8cceca7a7a8cc4e7227f1312241de73b8a9fc84915489159ca031f084cf4fd494c23cd3b8ac3c2fa2644e0244c468cb3b8a87997c77141369013cceea114991a4242d3b3cd059699612df1094ecce1f3273b8809f479a2c24efd3ca540f65a9111979a34be19c25b01254fa4697c999f2777fa8c2270532905468425be67959153f54d0f233ca441e7af9878ff12144dbf0513af980a6c1f60241c84b8cea4069e3e438e2a91404fe1d491099d364296c05fe3e471c1ccb878ff0fa4dcec3fd13969230521e24a7395c24a69210eb2d7f91382c05be97)
(k 9 14 0x4b48ebe44dbdc45bcc8ea5679bf4df0e37e9be1dc7e8ff3e93c7c8a0b2dfb27125839c70337d263dcf928238e96132e393a06fd37d370f20a489138788cc14474918c89b91a1f097b882c7432d164d89b22a8b8989383c3df243c7ca0a650d69310949905455170711587b8c1de12144fa38d46115899fc8ac3d171979a3421f090c31d2028ea6dee11a8ec24df20e17d1d8992d47602849be8b798cb132e32124ca6c474e643d1d71a3c38de68b7e88d43d0122683a6e87a4c809378ea1e8f10744de61139ea3a6187a2df2a104b52237e1f137090b4ac53cb31d25219723a0931426161f44c4fb4f425258ec3dc6226fd1230c305899c60ff231170583c744153a20f2320f058ec044747d06b3ecf44bd27a487d9ebf6261f41f6266b0ee504fa9383c3df2971254750523b1923e4760f0947892c744cc14878878ec253613f2f91506735ce61e8b14987a722d23e9d69e0fb0f9ea3c4bd334947d8e87e9f49c99e1e9b0fd1173d87882a2d09253258ec1df207f2fa2de6d31fa8293337e0240480bfd260818ebf48ec142671939919a1837e1637e3a739591d43d1722e8ec0e9f014784ce3b0141423b0511d99c04e60909ce770569a3e3e1be7c84769edf80a2c3e87ca027d4b8671d4a7c3ca7c0487c15166b0e68c9324552d4d41f475a7c760237c6f9cc928755049ac05bf4f032a766a4082988f4f4ad190cf3d36ce60a4e487a021d63b4f0611f63a87cf5f28f8989723a8f0a0cc61e2629ba2d258ebf424a87142758ebe5c6e7))
(k 9 14 0x20e71bcc71bf43f5c69308fa8d077b8a323a87bf5c641c4963ae344de70520e43dfa7989140492a031f3fd461e648c249099441522a36fbec3b9414ad1d2630f838df7088aa132b242a0c3c1de12917da5c4760e06133bf448497c94ce994d88ea6c4dce5461fa92c7428923094789123284a63073ede6d313b44c33c960a808913fcfb1138dc144da5a92c05320a240a3c478ce8b13245b8cfb0c2246774c89b2068f8ec05fa08f82c4c82a2a90916fb6fb9c4591a22da67d9092024963aa111d92b4c22c6d0da84917075090769bd444d4f0a27d0e6485a6619285325a146667309da7c0e02e74784dc9492b8c2f9ff070ce9c9399085f80bec8e847986724e4617ab4d464ac3fe970124a458e349c3c22dee22dea8d039a3c4151d80a2deea121e5050151bed9611644c8b139899ce5af5028cace649439d3536e724250a6a92846c85418a92b143397a92d047cca874ecd412536a84794dd3602fb6f83fcf319414d31099791a8e94270c3c38c82b2c84a2afb2f9133ec4151d32a2acb87884a2a80bedbe8b05f7da8c849be5b48d4754223b09212f524a476130769a3de6b9)))
(br 92
(br 81
(k 9 15 0x3d486b4c4b50d3dbec1ee79c8c4069e71b05421374f2027ba7e3dd0b47cdda71d1376984e99b3f19a194836fc8d1513a86a25f7110ff3e8869d480c8d42e11967d8f73a448becbe8f87f89997e9efb38c71c7cf61c27d8a879939185ef3710d275eecb11d7bc7d830521a38c7f91e37c1c83cde3a475c20c193bcc60bfc8f182cb22a9fb8c7f848a3a80d2d5d23b2103db1a9e9dce425677151ea7494179c9cdf078283ce4ea7c1c4451d84bfc455e623b4f83a3da6932027f9372129bb7de604a9233937c1c23e5624a45527a09be0ef311f9193949ca09e60ee923e1064897e7e23a4e5230737b8e0a45c8ba17070912160eff07723e5653cff2b65f23e0ef313609137ce45049fc74be8583bdda65048088347c69a0a165f10e504df34871d04df1502fd05e6242857286348869244455e6729234137c1c2464e0852ea465f9f874a234549e3e1bc489e65fa78753cc8ca44836f9edf6bd)
(br 77
(k 9 14 0x1d260c14a1087c750574b4c509a60dae12f61e0794097b0f21f05748d348c1066d70a0a812f5ee0a311252814147490abd738e14143360a73a044fdce69af4c3251a650834e0ef520e88bdc474be34d1e43d9674c0441d967498305408839077bb4d7a41c43e2282b2cf520a879230cf0f83ba51a8b09d438f641c87a0acb444e93a83dba57a5051d1ef11033c7433c15eec1206246829ed2213181a0ed343d23288a0a6a5160ba51b090cd408655e85f19d1a133a69098ac7cff12366cfcf62f419e228d25296a5623672195ca7b8386d27496a22a6a041225f3fcf64fc82a2290c1d1533a348f84094c7b9f8a197e464b5212360ebd748e54b42765184a2a8886782a3582fb0ff4191323ae987874a271d21e8fa270173841c45f60ff4061e20df74d142445f6738879ce4b1d47d9fe738f68336cb425a657d9cecd1cf1d409191158994d86c3c8aa0ee908e88370c4c3384341bfe32f522681b9c849ea3062a212246333f123159a90318333099d7ca24f21c81903b7a3e0c6c10c74d4fe666788bed1adf)
(k 9 13 0x86a0ef73a4f520af30e93ce1f0937c7b9077a882d3df679879b050a23a79c1d9a3d489bcc3065a41d2d88bedbe8b1a60defb11b0742819c9184a5afb6f88d34ce729e7b0f3699ce8907bbce0a24af3395a70747af46590a6f8fb3d887bcd0560860c144050560b9c608fa1464ad347a1c3ce9e938f33a47732dfe69849cff82cac82b8dce212bd282e11163ce128d21e495411ee961be7249474853799be4f050ff3d94f47b4e0e3847493579a3440d0774b4c1bde6107379a48d74c141dc8bc46021fe93cad1382b9d8293065c0516404f54783ec8ec05968b918df0bb8b8de6fa3c369056688f0be858ea2e0e1ea83b7c658f56f9192325f7990527248bdc5dbd42fbce0e20af360a2c1b5e63ccc141cde20ef53cdbe8f468236328f32c6f8fb3cd972323a3cd1a23430b9cf382b050e1bc7a9c23ce0a710ff709ca43c234e66f79b2c2ee2e8488d475e623ae172a3c256e7424e58e838e6a8ebcd1a0732ed051d11937a3449c7395a26e782b0526a1)))
(br 93
(k 8 13 0x20e45cff17a4cc1ce396a5c48d072263a2027fa0dc2106896a87f9c2792457a3ccf5044c5dea45ce17fa0c7a88f79b8d1b1923e6f9fea4a6e1eb073e51e3d48fbe50620eff4a91f4ac2f99b0723e20d9a70b8d3223c7fcac48dd31f2828b9bf0722e8385f9fa3ee348c14839ea8e89741e0a213077c879a4a46d0b3690f7ca3c89b7dc220edf085c04f947892a3a7cc4ce3799bee120e20f0120f057986f1c683a2dfacd408ff3d4f923c7c91e71a8c4ddea22e84a3e26414f91f30971bcc488cd45838be6130712241dea226ff3d5c2df468f941c3cce39188091b418391338d077cc244b90142cbe71841c7c43e1a9ec4c86a0ae37cb8417d07799ce4149790f46dcefd71b3532a1)
(br 94
(k 8 13 0x425ee9b0b09d35b848f77085f4dc1c428f23fc71a6e6fbcd2211e419fe4d9444d9c64e4858388f3cb841bef31beff41a451b191367192b0e984c7c7ba6e4638e2a0de17e4e91202799beff83c148083892d80c1dfe1372305f48a13077b85f1232b28223cada4e8497d227fc1de6d310605f6fc8c2fc1c0f32341dbf0d27f15489073dc288fd2f89183d3c83a2b1f2468f8f32464e2648d0de918acfc7988a87d919843e945061353c97c49d2b8a888946468348b7e1220d0b20248b548ca34468913892b077fbec4d88bc05ca11f0940dd22330953c415193bcadfe4747fb9484a6c9107972b860e0e52f9010f2e52467e1d4830d5a387785a45bf091113a90672a02354464bf0b48bfdf697)
(k 9 16 0x1f5ee8d12334dee990f920a4cbed064149585f839c6f308d8aa1a2360afb48c9c8f90738ccb4987d17c798e38ba0d1a1f234d371f5ee3dce982a353626ef708d8c9c71707bc651e3dd363dc7bc65973f20223dfa719e613937cdc9cb4def4f046c65237b8284c2f782c7d0f1d1063dd3649c93d3c49cbf3f7d8fb8f848a5c3ccf939a8447b4d263dc8f1f2415eecb38c3e5431f43826dfa96a843e63f0506f83a3ed30832464e1e72724e6fa7820dfa96c9d150973e9be7e4a4f95053d2752d8fbed324648ec7d07047cac8ec7d07ae9cc82a330309ea0c415069b8fa0ef923e0bf1d83ba447632e323e3a893d3d3f0f917eaaa3882a77552bc7d0615ca493c6f21a5f48bec4fe0e1bc4b64e5f7d91749c7dd3c49cbf3f71bcd1b0906f83883be52e3cc23a7297c28a568f7b89ba0c9ba5ee379a36321330708f4689983bde0ae1072a65426984ac1482a66561c2951f282c045094c799ca8d0d34a92d80a660e132a12968d10e244e546a5c2363a80b4d3611b190a1439320df2b4751b0565896a548a8e5a693a2548ab965a21694b961a990911498aa3296a66f322a20f6d90b94be65a35f6ff)))))))
(br 75
(br 85
(br 119
(k 9 17 0x891014265e9917aa09019790946884cbd438eba44761ad50bb8690d3fe3a4bd238091784a8c4552d8092d4259234446933014e546324a5a82997e90145c64a132765864a650111264a03176abd474884c3cc94c9aa30464a648ea02eb10d6a889b25014cbd48e8c128299808174ee9964c265e256ff3d423657091ee4ae131d5190d4540e2c93e5571f28ebde564741dea6c99384a9124cd051d3e61f09659cc80a3a4051d20222cd14263a64bf4e21d6849eb01324388d71d429176a884c058245c2832764c24113099388bb8def1d658f50d146c046894f5a8b51c6d146917117344f27bcdc68c8d131d51a1c47686424f7978919925dd0c84a5a3d62a7b90944d0d649135dcbd321c65052d89aed8243c71aec4bc37a13578992d1e0b5388ef270bd2365e23647010e24492d978b591c754642449e1a1dce384b244fe47010f9504f24ed269188d71c3d96e10f22a671c3c24675c0484b24ef43192328ea07e93a18e5a7fa59237bc04c93bcbd323243bc3c3c8c24c845cef4ba1c05aa1095da032f084d4d2397891c0484aee86776087922a8488ba4f095d8494f33712d97c24a5a826ac5e020598ba12798e9dd4623a80c543de3a80c5c928fb0ee9949a4671c3c3c953399c61852a49c95a1f413e4809932f474ef096584862671c3c8ba120c27f51c0438e1e8e92545c8ec265a750754c91334ce330b251ea5)
(br 127
(br 71
(k 7 12 0x404c97c8c9204758e90f404888e990c751a9b11d609faa514b1722644e662ed3338c548e344a6ccd8e9131fa88b8c4d99a75ccdf26f066a8e5611b2d3251918301a188ea2474a228d1c446a55c7090a595870c0499c36863d43d51a7ccde06698d30cd7c9bc6685dcbd117ccd62639c72a35c69910903ac754ac19985dcde060718ea0343111808889fa758e9773769875222cd295c6d1)
(k 9 15 0x16a670ce8488d5aba45a8f984b047c8ce43e5e2132f80a644c8b5266a22d5f2a30a37e9d245c80c25823a496c0532a51fa444879ef2f4c8f951b3421e666884690a6108d9a8e142a64438c13a51a1d28d23b44ce21e96a647498208b354c9cc609a24ca965e3e4969ca3e4f5394de21e5dbe4f53966b2f0e2449a24c92f37bf48c92f3f5a21c32f44b0434472bd65e4b5ce182d18e919224f523ad146ba4bf131ca80a1a1f28497e1e43c86a5b01396263341dce11c266a166701099b35f30f8885288d3a8484bee723603330a546c3dd20be46cb489b943c8ea0b2933ba941dcceab897c06667360872cbc66be421af9236027297d46fb0e23e52a1f28e9c49b99dfa1131d235d22748d2868923a469c5821c54606b1dd32e71a28d474388810ee99a0a3afd6689921268a3ae923a1f24263a75164eec1528f91a272a345da3a2ece54c8d11cea0a64cefd0bb0cf0f738e54688d2963ae91ce5da3a1c28d3391d39686c112a44872bf5f23951a0c2a516a8d1fa3096a898ea8cbee31ee1c27c8f938e3b3733a1238c87a03337d91d325135a941424529414a9843c8ead1212857e8610b57383ab463a11338e426112b43d1d308b2d14699dd20fd4b467718fd89c3ce514a44dc32f12b4050a7e9132272b4053af913a4294a1bc2cb45031d28689881a272f8787dccc99d0e021f74372830c24212459988aa233771bec4de668987771ad48e92b26f1d7c83cc75c6d133a35829b))
(br 135
(br 101
(k 8 12 0x599253ba6497a827c8776aa543c8950f27792a747c8f92887ca56fd6aa244bd413e6264bcc90f75aa347e96a434fd99be6622144090a3a51b3303ab8d126f03ab8dee7cad63a25e8e9d4c93e6129b2128e9410613bb551d928359e4811ce662644f4fda09aa8ec25d23f53d474991fb090819ebedf2414f72828ebf48e8309ac5f3c9234ac30b551d3bc25c6a5071848991bc4c9032506b259361bce733081a0a3ab32220a240d05114db8dee44d332d44f6269913d389574f6270910990bedf2cd03ba66023344ca34469330113299c35f24b54f464890d71311a7ca4c4bcf99a92f86c0c49465b09418c89d449cdf6e1)
(br 71
(k 7 13 0x213132cc928f9186261f26497a89236623f4e90e9505126f07530c963a0f946cc47e8e346c75a22223e4a25ea243a6268d84a6c53e06304a7c962671b84426560d14dcde061fb251f27ea6a8b1fa9ea644c8c3098996323aa69d4c971a94848f959925212fd899253dc4c9a284bf5c6cd)
(k 9 14 0x7cb04fd109a0a3ae9084ba54a2659a772125299a708c17cbec8e9c2163929dd4a44443a26fd66b8c7e9f6848fd3e5829b0d519a84a26fd1aa89be5661cd130d58499ab37d8e919a70bec133096687752bf5c614a669c2fb1fa849f61f6e11d31d60a6c6a9f64c4929a31d1ab09335fa3ac354e709335f2b3182384e2137092261de12a51facd222e1a98e913684a4e89bf682294cd7383ba95aae31fd5c6a9537e9d27c874c254a1fa73668c13f494a828eba438582073849a2f97e9d26b8984985f1f27739c243a4c1344d61f3093ba947cb348884291b191dd82e17d87cbf47c9d28c854bf5a31d0d54a88ebf4e93e44a93ad539c24475d26abac7eb35662342fa221325f7eb341a2e93dcfd8e9c22228ebf64e8771870a128e98454888a827ca5484a14c221268be47ba94f2fd05acc5ce20b09468e344e3ae90f221a8eb850a4cd0344c8ea22e346b05366700c2d54a8f93a4e23f4e9809ce126687cbf4e91f23e5827e9d2a5384708e975884bf63214a66be4c11097cbf67a3e4c13f4e96897e261326ac948927a4497cadaa6770be9389d54e121a26b89a94cd04b4cb3321b03225324943b8bf0d2272d60b85f6254713a444a64224952747974b54264d1809ee3551384bac7c839bddfacd5987c992529e4294f244d1ae91258e9c25a8cd385f61667784a1442513528a58e909475ee4dd2b3ed010f23fc4df221a4693b1304699e1a44e5afb70b05372f)))
(k 9 15 0x14b2b26695acc4750ee304ccfb43acce307cbf47db54f24cd0338cfb4290338cde9b9f99c528871aaf5384a57d8a571a8c669364388ea6c8ea06475c63ecca28cb354ce3a0c9c5993639cacfe38ca79ea8e9cc4760629f333951d71a6c3991d71b34decb19a264388fd14a612660309398389ab2b1fb011326abd4465ca1ce02e10a33063224b2b8486b29e7780a94388733bb35f63041c61213b09609094c9cc115facd598452646f096a66028e99309202598e6cd10335880a12733ba95961f2529e41fb013096a8520237848e13017db54426564dc19e57198e88523602c1206cb4dcbc979259b8e366903207010c31d25e4748e9fb2f30c6446546819c717125719010fd4753b8092f929865709528a92227290338e3a8925e8c9c64366e65846c24294758e9f24451b3380880a56f903ab4cb3a78e32ce7e9bc744750159a0669cbe4a614da3c939763ec7db5466a643ed4ac1a18718344ce9b81880a943a87199dfacd7d97e7e38d130d54dd5c718cd7da262d4fb35537433f8b31ee1f230499809ae2645d19405137da94899113f5f6cd2067d8fb7e91d2d480bed0a6aa6e5e44c68a6c9591771880d0ce38191d14f60c144963a9cbe44cc0626a520a7b892a22f77189989b351ee7))))
(br 89
(br 111
(br 64
(k 9 15 0x3ec4b4eafd28b011f72928273c14445f621ee7829117e92d23296c16027d17a2f60a3ece74161a445051e5fa9125a25a1198bd1622e780919256203458cc5c4062291a331325a91939406330712d3fa5e2272f464fa13b8c99d230f7e9011392457b0d10d406b21178ca448cc068b117bb0c464794b62a3548ca44465232986a0225b0f25b0109b8990183d64809f444d07949334e6329182bac779fa1539d892a8a43d0119e5b3b978a7ce5014acaefb1079ca02f788877226671f6898b099c5d80d04246a6a09fe0acd25e4bc61d168244d2d0913368220d87230eb30e2e89c647ea5a20e9fd94ae4b50d44e5efb9487bc6441d1394d060a28295907191072311995a03176abd486865889294849dc660e8b896c66261ef2d24689a4b0525b0d1df1524a96c043ecf7919054062622a82ce4914060e57a9889bd4489199cbec4b52588bdc96a33019788cc1c89a46f50bd8ca02f761b8482a1e3c854646416723a4ef879653a3a44e9644ec065a0ef22679a891396bf491a5af522e96c065e13a969de4b5d30704dd053a30c9b96bf4176768b883a74a21fa74c4d0796c068a25b132269bbac4cdd705226f540494ade99842af45dcce91a887d2f65afd8c84da0ee960848cdd3348c3bc92c1c80cad370e19bc66c63beee25699a964650a913869e4b119959534de46466ee7321a80a0e10b3348d0d10b378cb0c9b9379988cc950195a6def1d)
(k 9 15 0x87bf44ec04406262331d2770183886a0333254b39fe1f0509bc750183884a54eb87b5475a02e1101a292d4066e4043d51248d4509869093d448d0f46522fd9488cc2487a0efd3d48cc05aa3d5c224270a036d1c2653a49b91994a1a918288ea02495014660b371122260a415230d7b9d4668fd6187db349107154923291230d1011c59a445011c5869d828cd414829fb1d0c3548cd3f47ec2523291861e441cfb94c25230d3a88ec1cfb1073ed232923a475230d10645e023063a9d70897a76fb3d4eb0891c63a808891c4fd87b0daa9303561e614a87dcad1d0a26ac3d12444d5119a29aa893a8fb1292b9aa7b9df093e90f41c434d587c2490c15d64842149583ba4829375149583bac84a3a276620e72b214c2fd1378e90d3abdd860ea8ebdc0eb0d12f3ac668efb709053ecfd1f7090677e8fd233093a9cc544f74ccce429263bd091868ea32f7212fd214eb0d1097e9de475ee0ae7bc64e73aa3d22bd2469482dc262644c94a4689c352225b092270520b0d75833a7489c35c221a80a0aeb22a89b8443eb67b929a3c24e6425013d44eb84212fd32a44405d6709ea43d014a61273a08eb3847ea124b5eb29135808759fb0f3ea741298487989995221f691405c30d080c35c24d62625b0d7a92b25b011d67ec3e1273978a2a5b0121a9111744d07829454b49d43602eb739012b6a392f4a5233ebec91a8220a7d90a02f512b86a0e2624a53584c361eeb6a8879095160eeb20a83ba445d0f86843d2b33a750d8987183bf445d061c32d3abd44ea1a1eb1741e0a87888c1e5b012464852383a024049186bdd8699))
(br 119
(br 76
(k 9 14 0x44473c3486a22e30f9444fa48c4c7ca166a9175060eeb2822edf2404e385c248592d3293a3e4bb25b0b868f9495152470d71b843e891738870877ec24f53843f61e7d7c88bbd5aa4447ea227d10d83bac435ce91098bf5f22232d85c244e93d455c625b0b86b847b7122a7e8e31951324e1965ae1889354a493a1f118487d2048f1fa84a247ea12652267ebd488a12425fae3a086538d0d44dce3ac96b849a888c3e5b0912d9cbd61613187c54a793187c3442d9280bd5ab5b22a7ea1a1c6fd738fd4b53d4344f6524ea1a8521b35898731f487a1c71d044ea5b0b086c3d0e27b0f3ebe6125544ece486aedc2c10f9177154041ce5b0975875404b0a02a0b244e8ba3a90d1759227602737a896d4c9ea2a96cdc9d1574cd921e5090cb2d5dc35c23f494c24386224a5ea0bd39ca612c91d6849eb013e826cb4bd0cb532227ea2b3727a4265a4557a425fb290f7424ca1ad922c2651ac93c1e5a4f49689af527228994852f8c939c338e6318d72d9dc35232f)
(br 67
(k 9 16 0x11788992325f238e3a4b4f932612749c45a902244ca425c6852124b50d70b042063a4251d329c62227c90964cf4a0a1e64a3a8923af521ee37e9111131d10947512bd10ba28329be3a817488127a4dd0d449c71110f84be4e16099c0bd969847d2d68a24e9d9cce32825aa052a5149528a8eba4ba1225ac3484b8c5a9096489ea1b1121329a986f21ab5277098e9f27f0ea84909888b5709f239cf964a54e217a65212e3096218de3e4c90e31d5aa050a2127527a2167596a1b11212f938583072128590988911334f540886a0e849097dd4d4113999c2dc2425333ddf24050d3d509212f96485acb486c245aa1240cfc27a44cdcce9690d84ccc16a81a2a1a2d66ef78eb2c7ca3a2a44263a85a44893983ac44bd3e4446167b8f7868fe22491a2c74ca1c2912131d71a8c86a164c47d87a0e45dea0fa7395b41e1e890a319d073088928c38c1cdea914130a163ad5)
(k 9 14 0xe125a868717e99691084a232d3f438d0738873a171747c3522611c2b51c638e5a49484c451e38483c24f56588f4a5fa6a9f47a8a9212951fa69a24e632c1c60e65ca47ea2242e0e7a91144a3c83b8c7ab54fa1094aa3c86912cb709bc3d5523e47c88970b2d9a38438df264a144eb2cd53e8fd4251d44483a222232d659117dc3488b8c3ed96e10e265888b8cfac948a4c3f48f44842a8c84ba44490f30b55d610b094042251f11354fa28dc20574be130d1cc8507539a8c0c70784a3d22bd15b254869ea8eb2c7ea1ac14892d708fd25aa0b2d9a5151d12d9792d8ba82f523a17a7ea3b4119647cb62e9112532d9296b84c23548f1ab0725a64a82f519641ccb64a5ae11fa23b258392d43d96cd378749831525f0d18313334869114350165b85f63d4429397c88ebe596cd23a0bb3960b856a2232d4bc37913888a5c1ce392a3c8388bbdd1e222879338ecec929f67525aa08f7225931733bf421ef966a3a4752d708fd7ab2c7ab542245dd4cf94a6263dcf94952d2ab1570b04fa81)))
(br 135
(br 71
(k 8 13 0x125759f41fb0b48c247c828a253610b3ea3b25758eb1c6126f01fb1d68a25363452220e92a2231bdc44ba612bd060be4fa3e4465ee3dc8cbf4fa68a44688f926692bdcc29b8e8d147468a444965a4952f7b9f5d63ac68bdcf966a040def93e8e93549120e7d04eba6166ad6c96880a7662488f924aa0b94fb2f758719d23f50d7c8e9859cc85a44728e37e9f43f52d147929f44c525749cceb858e93adab5b0f73e4fac11137c9ee3a431bdd221aae9226f939892a6a9d4b5d72f84a64838b0c048cbf6662644a4ea85bf5ca75828a16394ea8913a7287ea7a88a76624361299109308793a902951fdf22543a9024c9094abf5c6c3)
(br 101
(k 7 11 0x21a4ea641ca994e9aa072cbcde27a72a648194be6267d07dca48ec34ea4a47bc353240a448685ac7419d2af940b3410d488657eca4ea0e72f405324344ea1a9923a817b88919a8e9944cca442c3498a12d51127f21a425aa434ea40a55f2c3)
(br 131
(k 9 14 0x476a69dc645e9023248139cbc829f25e8cd40a541d4bd98922849093463ae90e361861a4c877c89108730c918eb8cea64830e3b372126890948c341bc9561a757a30c1fb4168986910f7888957cb341fe261fd1992c7502850cd7c85aa12878e9051ef1d0e7449230d23a82b8d861bc8724ae71f621e12f91ee71882b8cdec34a894a22c312239b243e9863e59a8197875c151110975ca43ad932f10d38d0e3dccd3ad031d19a4a50d43be4fe711f24892523a7d1f668a4502504e7068a4a75719131c47ec95031d0fa4090986be50ec113d7c8f986891b0dc621a7cc24759ee1c4791ce6213a711947384b0c7ba12454e5425d639ce51ca4267af9899f4409374a4ca86a465e2267d1c686a4582990fa9289d92af912f4c9cca3a964a6a69da1e122648ec943c87f2560a7d2529792f3892b09759311f484a544bce2a394784bac4ab8d86d5)
(k 9 15 0xc31f486a5271c2430d323ee524650115b25612fba995356dc7111c6409361c69923a814890ec112289a6275a1218268c163ae90f96195b759413e4a3a32eb0894394739ba612d52021f6809c6c34c83ed2b61a74949ce424cd7cc34959295064e8eb8dfa07326e66a995368c75d2262475c6c33ac7d8a8a82739592b71c25aa4244a61238e82fd0e37e84e9bcd11c70974c74889d27eb9c758873ac9fa82e384b56b6282738817cbf4e908910ee384b552a1f3092049b0e34c91d40a444747ec4d0223a84be61a6a9331fb1d425c68760dfc42dd684866a12fb12a10933656fb4053a1f51d334959bbe622424c321238d8711474c91a210f0d84be4476a23c87d30d3a4744e9c6c37289d434e384a14898e36181cdf30d222a0b8e12992027da2619a84be61a2534942531718e738eb61cce319a812f52a677e8913ac3f5325ec244889938e62e70e64e902275a284c75d212a988889f5f680b0c7d9d23a4fb434e280843ba4a0a6286baeb6274893f80fd86751bc7194144a1d2b096a9293e47cc741961a6a9c70926c8990971a027d9090934e86740c4df27d1c6434e34c9029160d5c24efd948fb4dc9d8888493acd1827d7c8488e329445860de2129186bf5923dc22484a15361a285618849867348bf44d861424e6e95e8cd474898f76684ddef1944e3afd0f9898f93de3ac1122136d18eba5023f47e8a0b462a13a729be7af910d7d886bf626911ca21ae57e8912527d7d9eec303ec4df2262770fa96a040cf413ea7602eb1f249439cf5f644c790e232b0c39a023e6267d4e838be4c32527ba461b094c825ae94c9cc4952b46612eb30dab2f))))
(br 115
(k 9 14 0x749826a885304d53a8fd20ae9354c1408c10eb86a1689d15323acf71aa7c9fa1330d38def43113699d6226f923afdab9bc7e1a6c939460a26304e31d1caeb83d3c24b079488cc150b40480a4b076a848e32fd3ed070fd8c8e98ea04265fa3f5078eb8d2241c8ea141124963b0737b55360818a9197494588bec929c638dd30522e4550528b117d88e8ce818c905475c6fd11d7191d0fd2cd164a4ac1d873f2021332713b337c8c92f47e90d21b131ee80c7486b450a4b4fd47582812261ee7d97d1386a65220fb7eaf43a82461a8ebdcd140a1483925809f6d54d839626f90d189c0440929649015e83e8e7150e7014c83ec95ab07759070488e3293a992122855e93327e999ee5f40bf441cfd2f6522f480c7502e91613e90a3190d3b886bdce61ca80a747ba970d278fd404729fb291ca215ef0d2fa65872f17a1ee3e9a28114b92a16495ee9b8e86f1f437922990f9414fb33898809f48087d42e0e6f1224963a379a24b4d51a696c1cf73ea0489a0e41e022461a997594b4cc46666fd404275f25be0b1341d868f)
(br 123
(k 9 14 0x8c891326228ecdc3f63245dc61f25e992fd30482a5a9986d0c2f4489930d85a3a2168ec34a08918eb8d0e0fae309186c2d32a31324448cc2d1d40b2c1c28ea1cea475116689392561a653a20ec371861c448e97a61c643060a34501888e18c8fd3063a2168ebf4aaa3a80c44466168eb2e8a810c1409094cb8cbf3f0c32444897a61c342460e61b8cea41c186cb9391d8bc34518f953e0ee3439012451d0cd3d48bb0e86fd3048e8f916b1d428cd38443c74e30711d5049193a56cb409fc869c232cfd1170717ec252261c359224e39a449b30c43463849c2405190fb1fb093ac3522a3091232c386a157a485111497d9961d670b964a1f60217b113f66e73256495ca30c731f6029d1ea49c731112132d3297d220ca5aa1432a45870d4c8cd3854f0fa4c8f5b09cceb1361c2fb39864a14cb6191d186cb0c285489fc445f6264cb7a9418091123b011c23063b199b939474d314547586bd0cb304858b8bd7d9a24b4f54ca461a5f40cbc21b2f84886c2e2e44517424fa47492c24959191226397b457a1414be2ef5122495371d384415ea4bd2d17b257090b4bd257584b52c9b8e9f47ab450205f96c2c64917a0a5b2f20a85a2e25af53e50197bac9087d8883ec960a4be5ae107d8b882cadf2496162032d12d3a8e6c997c25328f)
(br 151
(k 8 12 0x127245390c9226992f4fa0eac92f447a1a994889292786a029970b948091d1f684af5361a28112744e5a994889310b318df3f61ba434e8a32468932d39486a9bc32491409093a8969d5332704f245261aa7d2b87d3786a9bce74b65896a64c935602f5026642f53345a85b64292b9532e10ea498734cc26961cafb1cb41109869091f5aac99389914d3a90244d09226e54c9f4325021fac93aa6da6f9096b0e5270868b4c1bdd32d4646987196c74e14083a8df292126184b25b0b37a3c245410df15339a696a059220484b4c51cb57a1a67324239682424e5649f434d02bd12572a741c525406c21ca809f4de1c439c06132d4c884a32969d44b5865e91940c74bb06f2662a4b49584b25aaeb)
(br 63
(k 8 14 0x1051c638d0d8893f2d438a46527509121a94a7e7543b841d4bb246523acf5334918289170a043a65282af494a463ae4a5a871c8c75ca612c9122649ca27efb70864ca43ec15d60e291324e5202e124a3250538bac8b530489c687828911c687708f53ac8f38d9223d7a26c9112292a02eb1223249165a02f540d041c6870e343ba464bac305a28bc4c4b5024ec06de1bc870ea40b8c38d0e89ba465bd69e13ae514194bd44a50ee919292b8e7f1d0fa3783890992d3d131256089d38c9d2624e9b3847db35022d450523b7c24649f6426475723a9092524b1d84d2c42b4c474bb212c9394e23950a255052d5832743be4256124b5d64947d8e9250614ac24759f5763e4f511592a12eb64892a6cf542602d5)
(k 9 15 0x10b474ea24e75948e124e7571a447a9c23a9323d460a4a388ea579384ca76267d0f23ea6c35465499323ecc94650a3e88cc151d0e2d50e28cca4eac30c1828cd858e98e87532d251c43a9965240475494f56aa1c8587cb3480bd4809cae1a58a0a8b133d5a630c4d986f93d47c8f9669ea70ce40d33ec2ce37c9eac9282324e18583993b0b38df2e593880b0c45d92d51a62065a4dd2d64893a6ee172a030b75894b0c609a6f942c3ca12698e98c865be4e9a2875071939a6f93a5831d21a6a9c68c8849aaeb4ab24858997c90b324993983866e92c2e1a2f43868a994e90918221ce31d222214717c9924cc9dc6e5a78619c28e9d4cd0f58e993291d260871306de30c3a93661c7480bd4e133616812568e8e1808e172a744d885c75867ab548e9366690538474c74c961b8e7e6f1258c8891cb19254fa26cf53aca910b758e1928eb89a03191d670a54de20aa28e98c8e94a9d426e6f426de1e49d4b616eb6183eb94e95e8913d4cd10b37a96e1113404fa4064a9b1d2648fd8cb0c42cbb0fb13495018c8d525b0b25ac34abad02216eb1f3091f23ae162ec7a9d70b96d143e61270b05328f))))))))
(br 93
(br 82
(k 9 14 0x3d5aa30dd2ff1066a84ca12e91d684906d5878f5232465ead518684ba5ff2b1827481f5c2c10c24c83dd443daaf417abf4415354c85f61ba5ff13050cbf3f53e06212e914f60898b547d4b498a268b28292b06aefd8783d9467d1472d0f62446151c248a83ec56ae2644ac24519f5fac10fd476121eca33eba48b94d5ae3a4c5378aa321f4831933146612d57fb8c9198648c4cbe48ea46e92f8264bef523aa08c1205164c986e99b8e943c928eb4a84593220586e913261a4af92fd843f54217dea43dd709948c313b49e4613da66b1261f5a626646484e9242f96197d4b1013a4eb3e4d63a492bacf93b8791852b096a8408f2c3061618c1498e9519f48e9f3091adfe1ff050c38aba443d1660bf492be46094648d154c88ec3c8e97d16182fd3e64b4b0ff3d917495463f4f96096410f5d2f9413a626928d521f29504e925aff4a82848ea4a613fc8df30971c1c80897a660e40582475d228317475fa12d34ec234e1307142fd3a42c309968b0915fac10d32ca1219dfa748fd1f47ea7a83c25825794845ba43862a43d0745dfac10be41a65021a6518fa34ca384c1c277413e851cb4d38b8c984bf4e922e41c83cb61222617d472d34cfac10cd4b4fd318931ecfa18c83a5e7eb4cd6212fd41a65fe1930928c4c9f2324a3266130711328e5a43e12fd2522627d7f9f244d0f7e84a64e5060e518f72d84b05c6ef)
(br 90
(k 8 15 0xf9212e91d2e70897c8f91332f888c34bdd23852b0ce3dc4c5352d3a85f4cba506ff21e518414997fb0dd2e31c21fe71b843fe5ecd4c89974825e9966c344550d4c9d21f622ff51bbc8e87d254a110e619c47c9326594888b0ccd39466be44b505394beeb3bd02334c310a1c50e3a90230c7599ae73e5325f3be1a28c408ea4454647511499f42050a205324752f10e4c864a232f3e51d3ad2d3b5192f1032d425861d471264504f947642858997dfe23a810e28d1fe7b23a13790a5aff82b341f4711d25f9fa1e4552d0ce49cf75b7fb0dc707)
(k 9 15 0x10d0eb8cd3c70a0238632748997acdc232953a861c35193d51a1d2792457a095619d4618f53ea34bd95a3c10941a440fd9d916329ba250e2544ab55922444a872c446f9b9f51a20d3713d435373560a5f4cb8c6190520a992f4424c34a8912f49690a84a64cb290619d4c92f485a669e97c34be32472af5410ea7c9195e83aa55930912a1d50544b0ca09867ca161f34b1d92f1872db9a65fe0be913343fa1c0fa87264be2352aff71825497a45930925a428c984b0c394f53ac7a9d74b233093e8f51eb0961a351f071273ae52869fe7087f91e915e8e1111384faff22e3e99a650ff889c266a3c41c60bfc22f099394f45ce17fc44fae3468e125ecd20c7d19a708fa2f906ff1ea8490994a1a435fe654cbbc25aef5187fcb473c353223a64c244265a86a660e264475faef071498655047e90b96bfd33077a899226ff10f4b444832cb65f0d4c90d12f86cb546ef70868a128ec1c43546475faef183053844349307196a3a3d4ef86c260e0df2d34d097eb25220e31c68b3460e11d77a2dfa811fe738f50bee7838fd424969cf0d77873c1c45a12fd71a659a20a849d41d68f97a64a308f1a7137f9ce21223e5b0f25aff71bf4759050e24c8969fa653aca44c87569c34424ea3c90aff10d3ac34e8af942a04be3d4f92144a425686f93a87b22d33094788992af921244e1efd226ff71c1d86a1)))
(br 81
(br 119
(k 9 14 0x8b92d85bd41f6a7cb5ff110fb3a87d43be47b90b9690b1d6f93287acb47a9d665949c61072d7fa648a896c2c328fb15aa87cd0496c2c34e53150f6a0c5e5622f4125e1ea269cc65858997fcb602a527a3fc0f6651d62ef59691145dfad514a2846fa2f2d3a845e5aff142d54384b54b1721c3564645da637d17969d6ee266ff25a699948f0fd50b54df1d0e33562a354e38888d09a9986895a1a71a640ea71cb4e680888b8d228d84888a128d26444499969f410ea6a2e7d4690d1dc7d4cc043f47ec25151ab0d9985f85846886c5dab2d71a45fe0be71c543fe2a1ff2d84d5445dfa1f28bc9e2a4a4d3073859fe1d43dc5dc72d84cac3291e6a885cb5ff0152871cb50d0fa46d5446ce5c2c10ea42d3242cf91f30d08d435f2f521638c8d8aa1a345f2cd10745d0b71b86720753e87566be43fc50612e366a6442d1133982848a0c843e8e309445fe3e47371a3656384889c2222ff9fa5a7527e688444ea5f2227d1cd123fce31cce28d10b3de224dd0939a1a0e3550711dcfc3891241c45fe878ead438616386724a4a2a5a7321225a7388bfc4b612eb1177ea2a34d2d50612a59593721b0921686bac1de1ae112f8a92f07d88c2e5aff8093f0fa404ca6abdc329aa869e44394a23c88bfcd53eb4c0c2fd5291a40468c447fba4fb2d8e88ea5e7725e8e899a5b1d1f63ecbc76ff21a8aa122665e42d0d9c927424ff2132f48c96c75fa2827da172d257090633bbde22730ff0de3abde3a85a3c80a3a1ff114367a47501444479d6561443c8f728d44aa8a7c5e5a753bb5522bd)
(br 127
(br 113
(k 8 12 0x7b1d488b243a94a6484394a8305f969d5ab170859d4a51223ab565a72bec3f506991f24a5117294a4f515395054c9f484a5a11b371c63a4744acb50911a3a92a9b11ae164864933210e31d728959ca8d74ad47e89a8e1a49294ac265a11a6a97c949c2958c8991114252a75164265fa4ddaa7d10996a322ca965614946c548cbf4ae884a952a212a52348ab548cb86932d11a4cc352205f3a850cea5f5adb414393a1e121432fc662f4908d37a2e07687354fa0e28d5acde3a2d4910e27d21c3ea2e4851d5a8504fb217da341f41f5f2779ba65cac1)
(br 125
(k 8 14 0x53c4891124f0b4ce56305cb37222444b22f522244e1444ea72a544ce424652d14a5ec869e44439c55219bc043064e96860a547184911304f914a60c9c528e2590b6ad6a22965a256121f2a5609d65608bb865a6aa1ac10eabd48838a6430642e122af9242bd728990faf9354a6a5a66a94859aa97af6027712d82a1a304e18c9291c3198488aa230b222d51aa292e19694946a1ac1070c64b4c351197894c351512b19446166aaf52245c9baaa9fcb51514d74a5f211c31980874cb486ca460c5483893978795e88925a86a9a9923583217297c2a50e42c1f4ca42deaa94c8d5528e118496a2ad50ca8c921444e13ac2d7a83)
(br 131
(k 9 17 0x1294b45e9012451d49cdd2f0a52f4a90b58ea32979d4ae25ee54049786534e3a754986fa121d56a571fc1f47116a758e9374885adb5ca80a4c764bc8acc44697a64a0321087234755a97b1d0956494a2d51a5ecb496884cbca0cc41c6db2d6492f0e32d1bf318e92f23b312126f9325ecb6027f1f24892f4c52d7287d234bd17b2d809171827d37d092d63a93b9d2c80919a397339501498979f2a0a6446a831737c80a3264c247c87f649cab51dced0b1154b68e4fe161328b9be910dfa5ac71d49824ce2424b5978b53f8b560c742a4e2c911d5a860a349923a96a4cfae5b6815cf23ea94389ca8d22e6f8fd4b58625a57849d52a1beaea8270c548ec246fa124445ec769f2d80d0c42484ca5214b48aa424283acb44ab2612eb0eb4ba384a9323eaf464a02a53f88ed2c8e9cb431c42d4a13063a95870b04bd48cdc3e82ccb54a5ec0526193153945acb496cae167717a469be2f4956187d1f2c325a17cf2df10152870a5448c057b09a3839501468ea7d25adf14a214795ec24fe25ac325adf1bf2b85a3c6f96a1865a9d68637e7617ac9858751828d30c61a96759bf470fa234729d56a3e5870b9b81c3193ad1c2f51196a0b2b39448894c25c230cdf42622c94a8752943a94b1d14a7d1828d25a6191d4652d84af6029b)
(k 9 15 0x474951ca64891324c1a49063252b0d11a3aa3a3ad920df3868e753252a4ed07191d67ba164b5191826ac86760e93063b051823a63a88cb667010e18a8df30c46ad63a42d11475d211d439930937cc30c18e9ca64ad61a37c3aad4bd1220eaf7384dfa38e164a5417b0b848f7619bf498c83a94a46cb5151831d17b0925a3de327d12d8594f43666465eec303ac7552df808245bebd08e9849152bd417b338a8f50f59ac162e3d63a294bd0c14d9ea8d96c043f821296b857adfa38c337c5ec26162948d1bebd7bc651f430de6187d468c31ea8c984770e9619d4304ea304a9809f54a3841e5bec90ea911ef0111d3cba4708c30913cb7e8e85848a3adf7bc657a3046f37c48b0c8e9ca64ad41aa7ec2d923f43dd0b6adc52f8ebd44b61642cf78e8c11827ebdcdfa3c6460860cccde2947ba66bd3e94b42d33111a1bdd864cc52bddbf014d86a8fa87057242f76fa947b896c2dea9921a438f942d32b523a6a919232df2ba16bd41cdc8c8f7a790b444414c30d1ee1d4609643a9869f194a9193dc528a23a8f78286518473152649bd7b4f8083ea9488a767c9be8d0fa2f4f94ed1a6f1ee3f511999864456a21b333ddbe759b8f72d48b8f76f96a7510b3dd52990e6a79197ba94356764248cb7ceabd418e91d7191d337254a69514263a66a5b0120214ac925a8ca44ea435013240dfa6a45ef19a8af44c8c3334e20e9619d466a64939b92ab507d49896c0532464e93e54ac13b85d30c84a16414f999909465ee8d25a30cce244954061260882a5b01465eea507974848c65be0df48c65017baf51f2b))))
(br 111
(k 9 16 0x68c750142414b3714a8f3563a66a12434d523c4952b4665286b2d86fd13350d1e30e560ea2bb0c86c750165bd482a122628e9e4659014353628ac395cb480a565ec25fb0b1864646ac75ea2f4f284c0c4157a4150142e5a23c434d515d06bd84bac869054442e2573ac743891d3a48ebd4cb291ea8f9f83e8597eca4475fa435d6bd3c898a02a528a94a1a64a02c30b254c7441529405868eba4415293aa024a63af5075474c95a90d5ebae5a04a9868a94cb44ac8c3f61a3851d3249147af6130708325697a46124bc8d15e6e0eae112f7aaa428e68a0c4bce6918489170af652264889d4f512220c84a45c2bd8688cbd4418774ad23096abec809238383a91146522fb5e8a0923054047daf47a94a17b19445861d48d1faa52f63a659b845d053ea944663a2329184848c65c2bd4791d3d464b0c6492f4884dd1e918e89161af61a1eb374ac82a6c0ee9184bedaaf7)
(br 131
(br 71
(k 7 10 0x244c30f73e42f8e31d406121d438c74e570a3454986688d120b2124af93084051d609f4d1a5830b0d360fb1d404969d4c9256809018e9926112a7ea3a9184a9438448c25ca23ac3748e1474489c26f3448e9924b51d48c25eebd)
(br 113
(k 7 11 0x46992528469c5c23f5293e51d3ac9c9b1325292d4688d42cea729921d4b58e83ea648ba347ca3a4891d749d41c51a3ec70ad5093a95c70a123885061291474e53ea4e7e5f1253d9f22b90e8b8752d63a4248b96b1d7284d9c2b5649fc2648d48891708750eaa10fa38a363a0591c51b1d3942353670b256a6f)
(k 9 16 0x8ea94889d485a643a932244e5af88cced964d9bc72aa691872c8e9e3e4e5af9fc619323dce592875a9472a665a1ee60ce52b22291395f60ee4a8b2e51356b2f21620a8ebde8e498a54ec6492305122749d4ae24457521aa9154a8c68d2062e290d04917ba9460a4ca5a665e244265527d192950e11fa7bc74b242cf73e8e14ab2c38463608b564a6cde10b4451d3e5968726c75cbc5e92182a2241511488a925abd80899234bd728e917ae510e5ebde3a1f2a09870519a61c444465a3e93261c2c7a9cb170ea5e90e1d48d0e9b8ab34b2162f1d9f85a986752347b9f2a51ea759f272a64759cabd9797c468c3336220fac33060a1d41ee74b0ceaa98e83eb0c9fb345ac75f21dc9b5e9bccb3710b2c23249184a4e5e0fb1d11d49a169112ac932c969fa9b378c94747cc24c13f86f1fc4290e3a8df371c44387a9c47ea847cd1cea13252cbc54c2d2209137aa4a52f63a5f04c9bd523f4cd4251d7cb2cca0a597b2c1524adb454b4ce92f4ea2f5220619d552f512aeb6497c3852a1bd22429092d54f1f68496b3f2125a9fc2457a6f3aa6caf2911a8e8e12351d6083acf72b9d4795e83d6b6c93944887ccad86771295a986cb08d5a85ecdc46cedee9b11a488912c92a5e87ac74e5324913b85ebdd374f3791d394a9a3a424f77cad4475d670af4fe0f78e89b7ca34990fb46b843a9111eac9269a2132f594ad44a9360ae5f4890970af65f0d)))
(k 9 17 0x34632bda7a5f2b1928cb2c4647e97b0b4469e3851121280a42a521288af65efb0e617b3514a5e994ee132529cd9626446a6c85a22fb1117daf4445f72f07ac2cf91ea61c1461c767242d19475fa26d1d30e2230c40622fb97994be2a4bd32c4065e549114bc80c757a9b09182a223b88d222bd4d91d65994df370ea30d324683aa6d7a122bd32c244bd7d8752344451a3f522bd4dd3cde32c61bec4dcacfe1cc7a849ceebd4882550980922bd61bec7a92261b2c4ac47491404dec14688d34414602424fb1bcd12fa457a9b97c34244de4187d23a86a02c31229b90d9593741428af6026f4d8f54045286f22e8e9d5eaa965817d23270b897d2261ce430e731705e97d2261c1417c93cbd230d123111232a31754bd4304ea4189524e5f17b3f1962f4bf2f48c2417b2f6192384c05f6d521286854c860a10ea98892d2948d14a3a92264b5442491394fb418b846ad4458e88b8e1828c984a64485194251d60a344162e506328ea967e0fb465419ca3a2d593271c2474fa4391d3254b170fa45c8cc254b2b3f870bec4451a8e9c3191c21f59692ad4dee311d20b09232e14688ca547f1dc8ca3a750e18c91d405527d20a416328bb454a07580a442032b48c249bb8488891849c23850926f1d356027d3457a8f)))))
(br 90
(br 101
(k 9 15 0x12f98b243e937111371d81b9421e3a668b79270d38e1242472a3a335031323ac304ee4a7d7283f9827d8eb8e7e0fa84b24848e398b9494c7606f920a4687ca5261cfd022524a5f33f33894a1a4e9445d23452e5e81a063a4741ce8299102f972840cde730e24fd0340ca4389030d64bd44d91121a94cc5861294cc2494b0df64149b425d241446a6c988fa8eb0c9fb34204fa41e3a66ca44c586668284ea288ca99849830d7cc3c434434819cc1423475434e24096387c459a10f82c4cc37491326420e89cac81a0d03292062268d226819cc143893a4351a41d0340c75eadf087a3acd4089b8688688eb7d3a871ea2233f66a05061922fbd49b818c91930511b1d0511c6127d26a43e0a8eb3417c1be9b3f8e83069b1d87a6dc63e5111f28887521e3a8110f929ea0e31d83a74838a6c761ee31f23e5ca1f24cc34e38783d8e30d22e8ca1ee3649343253a41d0f718f944443c75035523a88911037d4e3b072228ec9488a3b192328ebd502495093d4339f63260f114e90921e2fc5c83c74f971cfd86f709fa254f859f21ce0e8681447171b243a9327323a434730e70764a1e1245c7338c9927295be438d1a4ed17408f92050d43c743991771a1ac97a88d020e83097190f86a6440c7439a1a4351d40be59aef)
(k 9 14 0xfb0fee31ca395c6f71f63edc70f0ff3d6261fe7b8f6399c49c8e18786521290bfdca5f21a848ff10994c35ca777dcbc0cef97f872a32ff1fef7418f73fc185197f9ed3640c81a6c324be7c9caff898f71ee831c2949fe4087099a834cc3df7111c68184fe56e3829094b44252d4ca0c1c51a4c8414ce8d0ce99718eb2b1214689ea5aa6c85325448997e22e57fba410270a52eb978711027197c70a6e7e0997cbfc46cfc7fbae56103739ef0d21274ca47b8f78693f40e4af927e9cc1482a4ae13a850a6c5090325097c94ee4bcff4d8751843aa843fcea591ee812fa141cee39f93f425fe81884bacf7979c63a2b6819c43da6c7a9d67b8f54dcbc7ba1a4d8255f33f0e2f7719bc21329758e37b87aca47b9f2e39f97c3887d3d838b8cbe1d4288c27b4d843509ad92a27a96c24e2e39391511d4b4e30975bfd9220a7b9f2385f60969ebacf91c2fb9487119ab6a12998697c7c9ee9b0e28c9054ab8e1f070a8a5b0d8ba164cd6311d4450d9990d75d449bcb5fe1022063af51314b53f8e992ff8984b6324b5d2ff12b8b8814adfe89bd429663868818cbdd06435053a4234e189bd426f1d86bdc64861145054683dd0b0d25ae93abfd360ea64cb450d5ba388d4452667126ad90c40a1af72569c8adcdc4a673430f5ad8a0d8e8b2b338a0a53431d43acad1d3265a475ee7711a19cea234c91c27521a1626f1d7ba6e0edf))
(br 84
(br 101
(br 123
(k 8 13 0xe396c443ed176a91940bf43788310753409ab1d06ac75029b0e38292d4153223b3738d924cd2110599c745453164871cb523176abd44951d444e641887c45c620c7305f82b8d32cd1026a9173e44b4fb8bbd50521e8b9f6a9c0447503194192f1eb0b25f1d4149092f8099a3f52598a3b0f26e23ea7193991d4643e6428ccdc7ab560620b171278bc65c6a52024851d83837c76322030532488a3a8ba04829ea1071780a94404ca994e8a5081889f644505928758cc3c82a22df23a495f213632cee22829be6e243050ff1127f1713382a230f7192544505087bed079687f9390f98bf48289b25e6f83c746483acc63a90bd5aac3)
(k 9 14 0x9f9d48ba44c90c3474c981861bec38cfa242d538d86c99fbe440a524e83a8fd48ca5f62948589197987294765a49e0a22e4fd8729649211f6932432307596992c32428ec0daaf50969f3133d43e8e681a962074f4dc750245c6f13a4bd03409c67d6483ec4cf54cb944d87d20d4a4a4d5619113ed2f6686f226999f466bec32a526a83eca53781b0cce1fa9ea62a530c1f67a7ec4c97a531d4588110589a644166e1fb414153aa510552c7452b55d2444d541444ccd4088b5293f2264a47598a2c52a2282a7586fd71871b247ca641f5134092938d134c8932063a9120638cea44d1d40a6ca6a227d9f23e44c4ea46502fd9488ea04994e9312051171b0dcb0f1177e87d1263f6666f45e3a25b0b0e3a5c1d1710642ce671c3c45c98a5b0f7e91780cec3ed2d8a92925b177ec9c80a2e2cc754a10199a2e810f64e916a513a9913394894d3d338e9aa41d0b4c8d54762f2d096cce1649e2ec97a88790b7a86f8ea0499a1e7dbe44051645df6a5216839c67a9f29966bbc4b51d33602414912940ca81888a7a0e9d4de0acd7d9050818ea444163a9b2428089d829058ea9481a0ac374888b2420447b2626911072028cc0d1340a6c94891a268b04190c67a2cfd02cd22e94a4648c94c2e62504579d887a1681d3d2b41c406069b8e8814753140440d0626a522648e0e2468c9d483a3317a2833a0445d023ac649fa5a1c47545c1e521026722f010a24447182a2f130f61f471204cf074eb0dfa22e27646a512d8b84ec4d3335091c1d174649cc4cf644e5e1952d1031961ca42e31940a531d08130d1d9b87b30d1d94c15eadf))
(br 105
(k 9 15 0x2fc4c4d51140505749aa9b2163a44f5331189a3c2223d65efb4c8f54951147823e430542c619ea88bedaaf71927d896bd6261368c9a28f07d264d147cdc4791d4f5f22249b72c4cfb888eb2428c8c38ebd48c922fb6abfc8087a8ff8acbd3245c28a758ec05d245c419d67fa3b156a94511268a1c8ea447da2e449a2ff88bbc3d42c8eac3979fe2946a9014c896b2496a2a889154b532e525b01b0bfc6a899324265ca1c592ff3e8ff355226f358870a2408d53a90e4c9ccad9ec4394a930893989917a7b3e8ec3d8d543911474752f4b221c8b34448a66c20c97f9f46aa44de6b7788e9d4a5061c74ea52cdc8e8859f68a81226619923d4c37c852d2640cbe3a0f561b244f65e9fa9f1d94896c04e5186c914d97a9e24e971d7f9c43791723a6f488242f93d6c2c306b97a4e24e7e6f64b54be22cd105d39a64398c92945e9f4913d8c74b0f56489913a4a875a264136b24e6404e525697b242e9ecfa15c51489bd1e036a749e4946b3dcde223132624465b017f9ec414bd3e872af4c9378bd2964a8f06f4899230d252f4749f67f9eb2d0e961a4b1d3ab553707)
(br 113
(k 8 12 0x1159f91744e0ae922217e46fd07d17e0a05f9f8f52464690c15aa465fa05f4c8f74f88bdc648494ea649f4489929b1c4408fd25ae93a87d6497e7f0712272992324e53e9064ace52623eb24f64644ea5a33cace57e8912324ae0b3f232257338299c408eb2d395d245c33c644de5a9125a488ce52d072b2228c87b26c8390a2a17c41cde5ac96a92d11993a5a9122a4b51593b260eff20a3343de62669c42d8be339f4929fe222ae33bfdaa132e51326a8fc9ea568996126e621023aca632677e92d4144a4e2fd4646aa560f0f)
(k 9 16 0x1291fb0f087a5ae59783e92d465026719296b95fa4fc8e99c33a032d395d2ff20a749fa7a89fc148ebd66e41419672f5948c943c475128c9ea4ce0b5120a64cfc4f6ca404c91d69f2d7fb7c338e24c84652d3a85e9fb194b4ce64d85023e5112223acf78e9947b89ea2a3de5a65b0a64475ea7b91140b7c82a224b4ea4b60225adf1033f8eba66e0fadf2643267a8889e11d4099c75329c652242674b4eb07519c718e9933f7f88ca5b611bc3a8df1d1317c9d64446f7bc3cb08954396140b25ab071fa749aa8388199d013944ea6e6abde5e4552d07574c9ce57f8f913a94bf47c99a1fcf73ea64d58793f4bc395fb2925ef725e7ec3c4fd024b5451399fca4ea4a61f0710143ce54c8e574bfc1d67e7b8a587b54befb1d227efb7e882bf440c4537105444f57db55ee4acfb494464cefd1f6d5879013dcd11ee7b0b2a5a26fd05f4de5a4b5ca49ccee90f77a8678c87acb5f61ea9d19e56d57f819e32ff21e8ba330122e7fbd43d60a88a32f72027a8fd25affa59d72b0a5339163d53a4e4e913b013fc9c94a4cbd66b136fa0c73a1e7b8adbdd074bc3ea070f4e8757f93f4bc4ed3c2769efd10188bdca794f3de22ff252404c94e9fe7bc1cf60a5a89194851d3a8bd29485a667533bfdd2222f720a41dfa7aca44963a0f701529929d1921ed4a5848c91d7aa034d23a2031d96ba4144a1969eefd3abfc464f594830c663a226959197fbf5924662253d032531341cf73da05be4bc37c0c3aa9e0da6723a7544cfc488811963a648893383d65b1925b2125a4b5d31d3abfc27e757f851ceb198391d40d077ab7c416428e88e9d49183848c15117dbddaa9b))))
(br 82
(br 97
(br 111
(k 9 15 0xff23a8b91d45cef012465862e50bd445c87cdec242d0fa78917488ea2a14ba3dc48aa67018ba07377aa3c42d4b10b96cd60206d80d94879ce1211d42ed243ea7011fe4b4a18bbd50639cff4244de2e7fbd44247ea72438ba17013bcac878ff29f0f7389bc746ac85ee23aff26e3fe3af77a84fe3aff415d29b103288591b54242d1743d0242d0f19317809094dd0512f8ea2f017b845d02fd415d212d94a6f1726f037ab2c7f85d25b4f26d398284793a5d13b3920a9b808809fee71370574841a7484a3c50aa29893d25b4f4ae82ff2765c5fe3fe1e4ee82282ff82a6dfa4048ea732907520e9e4060aff0e98ea0225e7520673377ac4c91a522865a2462a4dccb90a021847a85f90895984918acdccb406e22450125a1de426120a50c7fcdcee1351e670759ca021b5216497eb625a91bf495c5490c068a25afd24a1865b05455014a88ea8a8115b90bfc50ca4476a29ca82949ea4851d7bb2c4987fd0539516164dca2c8dee772c8ff0f23a99729036c068eada3c25b01a186abde467721e2843a9865a3564695848949e4969d43249263094a437140cf26742c8ebdd3707)
(br 131
(k 8 14 0x24a3548190bdc1f5961214652d409d4bf3f1ea49d15749d6061968811f643017bcbc9089140526404c90fa309014099e161932d71bfc658fb32dee71c3c329214552d3e8909f28f308cb11f394094d33440bf44aa4240cb4ea0ff969ee77254cb25a7e8fd4b63238e2a8f4882f9966d1ef210faf925a95648e323c3e676719f65f1ee7cb2c7ba561e2d102808813fcee0be404ff3b99dd21ee7738c71bfcf61ef2f09e2fcfc4edee3f5c70f659643fcbe71864a1ee3659291224b4c2d53fc4899287b8d2a57c991d729126245eed512d75bfcee22f011929521e649ea74d1d5b19287b8d1f091920f79793d0f252325aa1e475205c65f658c94bc69bfcf6242859ee79184355ef2f1ef0f1a6ff3383a87536a84464d34b4ea812264e6024dcd340dea7c90f719851e9b)
(k 9 13 0x4244b5024ec065efb38c808ce46440ce42049d97c05f641519475c6fd121475014d84e62efd42453e2f017d89145dc6d524238e3a8c91d32492a6b01192d538e2e3243c8ea40c648c8f5324fb6a9177197e7e474c90d564bd4909021953a45d1d485ab0197b2c4bdf689889be5057189b13afb0f6e37e88192f4fdf74522a4fd33829237eb8dd2267013f4829f31309d89c0d1ee720220a84cadd6718833ec75a3c82b8c27602899f72f4c89b44cfb20295a268f2e242c9d47b8dfa20d2b1012052a5553d4654f424be3e5012570946506fb1097d883255fae36a884bec6ac05191393ee523ee6e6abe44f52582a3213b2b4c4369033d2521860a95253197eb8d970f096a128f1dcfb80875325ea1ed434ac326923251d4d90620e56f5282958d398864d449989969d05eb1305f20e1e4652b10689c74f64251ee37e864a3c83404466564660225a8f26d9214481485171213c9031941bd4455f280bec4a83ca848141847c543b91f09488f9475192821b663152c28ca630964b8daa4049108f3a92241cfc7d9c6404ee07b90c053649ceb1ed067910546656267058988f1d6839b919485f6671a2488e34ae0a244689232727b217dc25d2ff)))
(k 9 14 0x82a267d83265f0977a643586120536778849ad32193153bcf711d7bc251f0720e7d87fc1dce2830710784c744193b3391f2b77bf44a62a8292b7e88f8485f26c8f8e819d3713094cf657092121fd360eb374a4be47c75f211f2b07d264d1a2c4c474d52f91f07739091361031d47c648292f23c48b56121f443c263b070d584bedee4dc9b1a21a31d7cc4c44ce635884c75f3073edfe1a283cb53d1f283a2a3e4ff25a3aca6135504a67a4ec4df245d137e9293e62a0fb2f2428f4a6132b77b049789bc0df229f1d3e5c61cc4de073f1f68ccbc82a328f11d45e32e37b87ebdce93e45353d216fd475d244c9ebedf3290fb3e6c6498fb3f4e93e6663860620a3eba4a491a1f67af93ee27371633edee1f4829648174a748e91774894d044964e84c2c408fa20484d24eb1d7eb8e1e20487a7487a024042b93b0f21c8c84a2a4b6563ee02730f93ee2a0af4127a7ebe61e45d2b3ec9493b0f84884cae168322a5541ee2f2b848a0bf485c261ee37788ec1443e1226b2d80bbc8a88d242e144e0a4bd290ee414b29d84bec4f51d879f6137131031d82ba5becb))
(k 0 0 0x0))))))))
(br 111
(br 89
(br 115
(br 71
(k 8 14 0x48ca51d123151722e65a264a58a8305734724e3ae913925b0f899d6272670d52ad452d8e889ce51d11d8fa2656e4a3ac7d474e288c3d3a27489a65820eb9bce50711926e73132270f27644c254e73b87c7c2aac34763e2251189ccd230514a23286a4586474c3878911869383bf44151d43522475521324190d28a4444e0a5463aa93388ea0a8126482a76a59686aa5486a64f2172d51d6996082e8a3111d62730761c1489b546887328a9475a264363e994ec04529115c8b926cbd12b80a963af7)
(k 9 15 0x8e8899d7171d7054a861c44a2c75054ea045c9d63f5054eaf482a1a47e26758f721586991f645dfa5052d13a51264d18091f44c68cdc47eb69d82a948090514a5cc063e3dc49586fd17261c0656232952744545ec650d48c9df62668fbec4352a435324d51f4e5334ec044e64e3566705899ec838ada6f194148ca1afb93883a76263f489c14d524e4150189a754a4650d26e4349d89c15012864943f4e329a9c1d8649d374649ec4c89c049f9639ba7a416a70775a4c1451d1ee27527053490d1eeb94a50513744cca933a901112510f2936a8511e54a3f488a0a445fa65202d529a4aeb2a29054456a48c35329b1d6405863ed015c90540486ae4eb08fa0e0a80b0d3a415013ad322029d1aa8e90d2831341e0a80bac948ea20e23a659baa489a0e9d82b0d262046710f4747382ad4144498f701829016a90f1fb1d2770111d8fc15029d4d9bc5a8b91050a31d7b8f281488fd1d28fc147da0a5154d7bc347e891868fb272879230d26886bdd0198a6c7ea0a4de0e2d44bd397ba461a43602c3048c360a25a7343602eb4c8e93f440c150108fa4f378287bd163a5148aa3b370f78ec05fa9152848c3443d4a43d22fd14a56d0f48c14b91717e8713060a0d371356031d10f41e0a204a52650580bad3a77))
(br 90
(k 8 13 0x839ea10d3ac75ee9b11d7b83f906e17aa74668f38a8384cd33becf707b3ea5a4ad9af38889cb84eb8284accf1130ceb0f741e3a82b848288394a3a38483c7444e823dc1672f54ea043acf33ec45d0649cfb79bd6520d240c95133bcf31a252d02f58e82050f66bec4d9252371308133cdd9af3888688ee3a4eb3d4af1b434669ea75a043ce2243cf30ff13474eb608f5077a0bad029d8284ec4c8c895274d240bcc45e26f513a408ea3acef8ec1c949021e7114ebedc29320a414fb41dc241d86106817a81cc828ef1b41b843bb0e7a4447aca43bc6e5a12b33becf73ccc30ee6183ba0dc30508299d02f54e89ba924a99c4be731312f95bdc2528299c77a9bac1f729414ce17d76f50ee7a9377bb0e1a99)
(br 125
(br 55
(k 8 12 0x41c82838a7460a55e727088cb572435c241d9a30439c7c2e6526a92d1aa75839fd36414253274dc4c41e5a1ec93d060acd1e649d07948f315b93ce60af5095cb62286a0a4ac96cbe02e14ea042e4445724650d70a554612d88ae44250679b853abd1522a6523849b8683cd8280a6daa101829016aa6cf524e13668cde22cd2524de261c539212f393b853a9322a7e9aa4ce1a0ce9b898a4a024d9dc4be5286860d55ab2712b078484e9dc908d297945276824e5416ac9d077a882a5b372030d13982a120ef3588a1a80a75c299)
(k 9 14 0xf351c849ea899c2991a260a223cd397099a9d10d97886b05aa52844a7270c7cf73da6c548a9275364849d529c226f05444e166833503412669bcbd229312221a92a253a28f0d14a709953249c70a24869ab1928f074a8496029d25a7e8fd949274cd374bc849c34786a6460884d1e02d54d852b550719a70cdc68c4c6694a4dd294352327080cdd478693a6aa6d26791110d12c7054090552b3415ce6bb85e93311b1b84529054485719a9368c4e6e10222a57529327322a87d8e8e17a4c8f570cd4434f7051473d8409a52617a70a74a52bd94a39451fa7a99a8127526514b90cd82a744159aa52bd064e8328e838f39383852a48c3428327828a0c9dc29d20e93b55263dc7ba6c708914e9073dd3679408691054268e425057bd4c348ba9486d2245d4e8515cd0480b541634eccf15067b0923749ab09a39092132f1064889d58ccf413564e13b414b60e1c3092a7057b99426dfa1c280cb480cd441a26928f780d053a21226d2d80cbd355c909454174fda08fd97c9c5cc1e520fd87d05016a9e54a7f057489aa4246a8d2f512d86b85321c2a0891948d2414912b9cc1ef0548a04d55293548c70c448fa6e938e32d26e8fa4f054e89b0be49a947a883848f71eef52826a8f397c250a24286a930925a86b858299132608e226a992f4cd888710e2f30e28370a744467a9a82667aa2c4499a7305127352be2bca6a60677ea943ddfa9924e93a0911222949c30d13252bf44d50d4c8cb52c265e9132882a5293202a521299132498e62949924a931c3014e8f53350341070c95290cd8aa4b4121a4053b35af9a4939c22457a49d260ba83245015295c42656425e64a50d17b098789a9330912d40b86032f052d042665f01848837ab54f277))
(br 130
(br 55
(k 8 14 0x9b47c7486ac64f5798e90d2619ea8c93d2ec60ce61a4e5193d5aaebad86a895a9bce3e21a6a89cca4a0b55529b21a505aa9509c9a652869aa99069334e11c2f59c9515061e54cd51ea44d05e69d89c9c709d68690f2271d4053a1014e9014cbd42657650626eb6ac5c26c54c6495899d22a49d09389a3a51a6c49d524e902cd798890d21830d6aa64951121f51d3367e4f440c64aaa921e50626475d280a75d73704999b378983fca67630ceb102cd102f5a995330cea22447926a9125a09c23a5829d8e840a6c4e92ac3334e91515053a4c921304a989da59c526204c14abae1e23c495d696a546aa649fa724e47396a760307)
(br 65
(k 9 14 0xf53ae863d69f1b47c0baa527586275262fe3acf33d69e932268fa94af271434f5d27aa1a0baa54e9ab1702eac31f4047a8d19ec6d4af7052bd6361d689a3e334eb7995e6e4251321261a26e927a24632eb0992a4912766a96943518d12467af58b8e11779abd4296862969f1f11dbb8e1424f5b1c5dee8f05f132c3a1a3e2553d052bae7b0f0737ac7e8e186892261eec3449a3531221e693669c261c44529c2294fd898a5758eb3dd873d9b84dd86893d489c443d63646d86898bd09149a74a575cf62e204488b2a831940a549e9ea8f9029d0919e8e94489d7a85768a94435a27a8f547cf661a644de26344911198db0dd244d19758afacb13465e617c9aac37f7aa4e4e67048c6d3711f489944051f15c7b9a66e7308fd6d22815290d3548f9cc8f91f435235b1c275b053249d1747cf71171232749891529fc8f8f73d64e424e13d4eb8bd6c49c99489d670b053a77)
(k 8 14 0x83a3e89a4e990f3afa7441e26939c29522e838464f5b3891838d579d7c92a1a5060f0f93953112b0a32748917e848d95e7279ba4c93a8e1269d4361e1c3531a4d5294c310d3f6a693a4e6e9b1226a9023552a23b1b528eb09126e5232c4dc96824750143e770709d8fbdea645cbd252a5518868f740a44949258da9414b41384ae86896d4c3f6a741409416aa540e3234891347de60e940d84799d35124b4187a764e7f2368788f8eb4d90f3cd1fa999c47ea65195e6e4852547c92a6e486029b838990f65e8eb344f54c92ca38b84da04405c284a651d7ba3c1fa915e879a3a4887a97682658474f53aca63d4bb4180a75020f3afc9d07203172030f0709d7014ecdd261fa7a9d29132c48891399024d492d4c928bb4105da5a6f1d4ec054a48d37554712825f10d75c3c8fbcc505c2759866ac053277)))
(k 9 14 0x3ccf70b9245e6bd1e67b8ea07d799ef111ef1d0673dd2261bf5023f5aaa9202444a09aa35587177e8e120415d2211f0970972bd212d579881385ee950eebb8329a329a38a0a3ae94650d8b877445178084c94b1714a1a4c14c994424cd295124713da391349ea6677792921266c4420484a65226687749c7f48d4b4114ad512993b0c49cfe8cc74294d584a3a2973d4aca5c6587177e84c849cff3152994a0a3ad114a4c9126891c47e4e7588934626670a54e9118f9dc2e6826a8813555319798a52646aaa70d14a4ec74474ea6a9071dc6aa4a675290d0ff070854e9dc4953a4999d7a0ee83cb4a3a2e29e779ac35330909b264ce264ee2741bd2f3ba666b0113a4b5320b980d349d52896c257a12644cb952c1e3ae90a52648e0a5a08a56ad848e9aa898b91d132a09ab6114a6aa24ce0ff291155ed0494b541fd4b1d83bbc8e9255293226468c957a6a8991414ca3cb911d137418f837d06268ca04d58abcc94848b0ccd09b30d3b1d408274ce479269130d7a1dc1dd23410674d880c24ef2f20ec34c84ea6c5066e32d3a93093c5e828e84ec065e77077a03534088094c6319c5d4e9fd4a2647d1178089da4e0ec311341e82b0a02a56abf4f30f)))))
(br 81
(br 125
(k 9 16 0xcd384b91018fa128aa944d972234c9448b926486a34c991a2a52c9c325122e64621248602b952bdc51c9b096ca56b651fe8d3a893a2a90bfd9307172152f52f8b98a823b85633cc246322f5734d1722457b230ff2e42ba7e584b095cd584a457b1593849d22bd0f56a84e9aa915e973237b8469d4949fe5c893a6e949725f5ea447f892a55c23fd52c9839bc1fe7b418cd3fce13a88abfc9e93ae1648a0cdd29274504528ab29274d582a328a92f1ee3cb561a9114a514d57992329592246512469d0a5398c993a0f294343c94928a2ad548c248386928aa5398c925a64c453a24683cac48d074a93ac986b84649223243ca12918a897c24e14854aff5e9dc106a55e911192424e141af488884a22835ed153a384424384f719938c983d9421270b2448a1270a0d7b411274e4ea106bd48c2e5242d231d4c90be48e1248d0770af61a2248592144cfc8590190a942230b41992324835ec5448915465414a52164c1dfe41511107193d48929448af5aa2730722480a94435c2888e1445064451579a026922223e99c45e62122f4f25f21a9b3a8bd4890d464435ea8cc8c8897b1f419ec799222750641dc20ba835288ca0d7b4112d708cd43470cb6722746546417b09a78ca384a92f63323454891c2a5418bd4889089b92a96030b13349e1a20e32405094442f4eb199f90d4494a404918ab557287)
(br 100
(k 9 14 0xc33cc9bbdceb3fc849867f9ef0d096a554b011d6295fe7b8f33fc70bdceb379273ccf73acff3b8f33dc8abfc8ab8481a02eb1e67b9c2528a53ddfe405d6779ba0c758a58b90d22e4c613197f9197b88ebacf711d328ee45489868893acf78cbfe6e3cc891eea521280bae568f08d799274ddd67ea1a4de029b09d3560a4d901528832470917a9130c6a89d23e0a11d6a9de02a57b82e97a1dd3a21cb0c5d1e23c8313a77255ab0910e4e88f1de6f0175c7c2a5fa3fd0d1fe89202a57bb2c3892a1c484a2a95115478ef375e96110192a741c49547d7c96a3a4e8712128ca5421c8f96a3b017fd2c1c4a90cabd9493f4ec8aa3a712328aa548ec05fe20a95495014e9bc196b64d9212328aa54a94787fa528bcb49d1fe82af42f57658d5349c74ef37758e147491a22285113860a8ea029d14a415c261a3a3851d478e12771d37cdc42cbe8ea1221d870d7b88f084a86527f91e12984a849186aec1965232c874b5fe3fc4b4f7a0a031d47aa40df29282276729b9dc94a3a4ee6e8f48af5fb07)
(br 90
(k 8 13 0x21a455e67fc9c4688ec35df1725679abe2250691bdc172e93dcef3a8b95d84ea348e3849991c1c819fe918ef3fe2a26c3451a83758ff2568fbccad90d95a3eeb11579879c7dd69b21aef938eb068a35d7371fe435d72b13a5c846bad1d86bbc7a9fecb8b9230f541886a6e567b7b8e121a2367275065965261c2689647f93a7146c760e6f12532cef1ea759c23acde3a1c2ef5d91d256e11d6385eabb04490b0d7592d7489ba25ee756184b52b759ef0d1c24150d45dea0f73dcadfe4b4f54150d75a0d32770f765848cfef53acf78383857286c8dde1ee7fa6c4450d7bb2c2530d7592d7488ec35ef070b98891d86bbcea1fe3fe9625af5918f5296eb3bc1d7623ef509d859354451d86bbc4761af71963a48ec348e94270c6686ff418152838889d82c7c4e91f5cbbde687)
(k 9 15 0x8697c4263e74a1a425ea8321a8e9d62743cc35c2ef32c2e51f8b8ee3f4e12243fcf313f8ebdd1222af33dcfab91fe2e4ff3a8fd6aaa50e3f42e63e212b99387097e6ef31220f24895cbb9b870cde2aff5e849d174ddd67fa0c4ddd626eeb96875c5d078488bbad2a8f0d5799fe478ff23a1d5c28f83af51b19030e0ef59687b26e96c1c91bbc85850d2ba5a6e7761bae1a1ed231870727e30e464b60ea97e90d20ef528309468eb22ef51177a9d6ef0bf074c80ea9b20e32fd1231de7b12b3d8969dceaeb86ae5aa0eb869d4838ea3dc041ee324364683a1c7f9ea45e02425de3fc3bbac96bbe1abb70a844054a21c52bdc55dd681919405fe24a7f8bb7aa24a58b9ee8fa18f7474cd384f5454194f546576eb26c49cff3ad7a0ae83529dc468ff8a80ef638baedd60e13d4eb3fd032b9ee8352a3e6e424bb187010a54793b1d2524791d6a83b906895d85d92247cdd0120d4af50f52b883438bd294cd3d4ee26c8393bcc475aa2128ec8d7a2748f20d4af78f861c8c3dcff80a9596484911219bc043a87d2443a9234e4fd48ca42e9228f0714de3a0bb378090165bfcdea924226ee968921388770eb8684de52797f97c474de8f48af412aeb478ff07f1dcaaeb202174bef55087f8ff4350e5f0a1bae1a294c314a34bd48bbae6e771d63d63e8f3caee0f05))))
(br 93
(br 80
(k 9 16 0x3d4be4f47aa1a7ec9d27132261c25749bbc7f882c4dfa26a70a0a94c4dea778eb3fc46a44425d67aae62e20286bfcfd0eb7fa021748d7a9fb4511a2350b193066e1fa829637fc6482c7c2e6027ecadce831fe7593215d4a22ef522e2bbfd1a2644694b013f5ce2345291746bd475a0ae78f8c11298492954e0af310546932f53f42e51a2945ca350717898529c30f05ccb61243d097e92952ca9c3e1b271e6a08e1294b996a1f17778c909494dfaa50534992927b05898a53f6467b10217ca189c9b5ea5352932324992042f86d2548129a95fb410eb242ff82849bae1a3fdfae704c9ccd63fce72270529a360e7f117385293cc96bbe1218675b2487a6e8d92b4dd1b514ba534f396a9445cf35c9863cdd68d10f46e9a5366e0f6ef172eb4de5ae18088fa0ec338450d3783bae0a0f6e10bb0513936845cdcbaa522e4d61248e0e4de0a8d7a85cbbc91bd47a9d63d5863ad03291dec918613749c1dd626e837ac14564c391a6e4ddde1ec84a3496a12c326e9375b861a10764c24f524694a0ec314540a6e21661c1e52a57e9dc3f41d586ff9590f778f51de79b848288fa872d85bac47dd6c33b8992267f870b26626095c4350575882badea0ee44e0a86a32eb708465c2eb305728d089113b89b5ea405053fdd6c39b90d3f43051ab913f8988d4351225b312273f36b848291385870ae51aeb07922c8920a4fe6e6d7a9fa21b092131f29a4660a7acddd6c38b88d1094c91a7310242532414f54251b1308d75905235ea4a42ed048d84a4c968c94a6124a61a26436a3494cddea4a484b25fa1fa913d51f82b0e0e8f)
(br 82
(k 9 13 0x3d53721e870939b8fd3fc7eb550ec919224dce11b05324277012e686e73f91d24249dd305324919861fce61fe8da873d49b9cbf0722679aa614d7244cf31178d972534693729609394caf53879fd92ef20e475e641dd2534eb8082b8e6937788b2047330c4a68630e6f07829073d450e0e22e6f051e68094d242809c25d305df0f46883848c240af0f48bf5df2920e20e73809fa2ecdc9b925849e64ddfa80b55921ccc33f46a9724ad233991b3548ecdd263a4fd415870726e47449c86864cc7325a45b0e3e30ca69ce5701739dc386c289891385ea2e4d51d2ff0ae8b97324f533bbbc4382e5d7353bc0445c48c9e123550e354eefd87843c4c45cb08e19e99c949de12ef3fcfd11d3f4ca959373bc059221ca9a87271478dbd494a2e1eb27339354e47fa247fcf4f543c4c236b6608c1182e19e91347d121a5ea1d661c5c80875c04ae5d05775b04ef3782895c7430636075b0a87271598db0e3f051fe9bbf48b885dcc6a97343028d368a5444ccb5861950f538f8ff24411a73a69449c8b961c5c9995c05ce83)
(k 8 14 0xff434f5082a1de638521435ea6b1d6618952050d4389ea5aff3acf51ce1d67aa1d870d2fc1c434be3fbbc758eb77844a2b132630d7f870a43053fd0d7aa0c10e459ac6aa243d5261fe5f43ad44583fcd535c650ec9898619d6930c6918c34590e50c44944654997c44c5cb0d0e2228e97d26b51d6488d53fc7f9aa951d66b438759fa5f49b260e24c489d6c9778225fe7a9d73703d6726d0fa899f93d26f3f75c4c25af33f47ec1e263cdfe475d6c9478369129b8bd2562266f1126e44c744097b1974bfc30e3e23e9bc748db0c43a3648e6f137488944dfe27a23e333708f9b843cfdab1375c141f4f6204c9414da41443c75d70111d1fed58c8aba2e93c4c479ab1f1333782bd44b6564492b282afc4c1be5b0f39e622268b91bf506a9)))
(br 97
(br 82
(k 9 13 0xc94dce720a73c1c3d47ac063e117809eb3733a0c3dd92cb1052b71780864c0c64c24f51930520a264e64149932973018f832c1441602a139e0e24280c14c9659dc829ea10f46d17329ea67808829fa809ea671929b83fbfdce5f898284c99b9ce77838809ea831927765a4c355162029d3fc7b9fe8323a909ef37106c91074053b0f20a13a938388ebfdd2474ff2e47ba7292a7602e733880a74ff2030f324749fa8291d2268fa7495bfc96a3a47e9ab980b9cfe9b13720e8d8088bd2d2b44dfa07f30c750f2722565a9a8c3012424d4998093747d228382887bf482c048793b4151780a2c82883c3dfa9150841a6f1712307036a766e83c0445e028986d83bf592123353fc47d23071228391d7fba44b51b8f839c7d254e889c3cc241e4222d4241c9ac4c99a371f48c140a2409432583bf48984dac32d8f8eb23a550a24ccb65622a8bbf51d4891341c2869a8e89996c7d1614445cd335272969179aa4a6d4ec05ce8f)
(br 84
(k 9 14 0xa1324ada0a80b9cbf132027e8809944c4d240c65ee415ea404f57585e8eb0544a0c45dfa415ea28505325eecb0d539c4767296865996524e9ab0537c1c8c91982a0246d177a8671064748ba0deb3f1fe3fdd2809fb31899051428291764bf45aa0af56588ebd465b24449432fb9c14248c14284712460b371933b9e8e7888fd3ac20b537e94e4e6f83a4c7e9ee2243ddfe5ccc5ce4c47ec9c4162613b058fb9c8e89b946226a93711d8fb560af710239d293a9aa22d373fc87a029d3560a25a4ebf593073790f0495117ba266e3de0e1ef3741c1443d1d7fad48990f83b240a3059b9d24c60209980cc626193194441731d3ad1c8e91d3293a9383b9cce9b0e985a1e1ab054045c9aa8d89d3560a275313ae021ab057aa0e3e39d01246284833253a20d316abf46aa3a106d58c8d5828a191bd6264043acf7a0a7ed51fa2450f6a929274d582a84408f55cad447e0a1c6522b6fd23b01409014753a475015cb9c27e9eb549d13b017591b2029d355ee2848caa6812825092d80a741c652d57eb260e87)
(k 9 13 0x4382351eeb87883a3c9120f1108d959d64760f01738f71023ddc241d1648a350f11127f1d7482891b4d868244a311476064c4438a3117b91d11a4e923118384e6971f4c50780b9d363d4759230d10d7aa0475a0222e83405ea40445e7e91bd66a8d09109183a2dd68090d22dead5087a3e1a7b84bd0775a2e024fd2341deae150ae47aa0e878f70813363ef54182562a82c1d0d6481d6530d3dc4e61a41c1470a0a89bd542131868838fbdc39cce21b5b2229564c1c41bd53a3ac74bfc8b899285fef520a748e77f937474837ac4c4c4997ab2c1026b1dd32414ea8e9132544a8beeb8789d39d93074991107f4ec3487a3a3390f4753b0504451a3ac1d72e908a9c2679ba0626ee14145ca6f1d83bd426b0da38889c29d08d1d5130d26283ae63af726e839ce7b91d324234758e992433b87704a9730d958991d626e723af73f839e1a50d138e99287dec4adce4ae1e4321e3d66f3333bfd36b5)))
(k 9 15 0xa10770ee8d13a8382ba44a67a83893a747321eff3bbec1069d4a44766ef73fe0a11a3ba74234ceff87a6c106ef11d46ba61e1064763e47602f727a0e73b44d1d46ba60a8f18240c731fe8352880b85420ce4dd4740cff7a90730460c74266676091619d23117ba34295eea108d436068984ea3aa520680a35d30f4dae4528a57e8f78c8671ee839be0a41cf7508672943f8df076484b51d7fba50114afd1fa7a8817fc64669177a9214054a4dc83bfcdf05094a233f10126f2132a94ce1be0efb20aa11f60cf070671be0e9b295fac94987fa022828ed2dfaa510319284669fe7a9124053d206f552c147e9ee4d917898105349b6328344dfe034a0def0122645e02fd52b251ea9086b35de1928726a1033982a22cd7d88ca2b4713788c3c445063061ee97f8811fe8ba0c54c75ea4452924249d2b88a1eff0c14e9ff051fe4c92141e0a10e690ffa090790a363af513218298cd61a88a0a0511869a41d0d8889d1849999d828d8ebdd36b5)))))
(br 115
(br 85
(br 71
(br 69
(k 7 11 0x26b0324a87be438e1efd103a7c047190124b039a84960a7ca03338fc74419ee7788aa0cd38fcec8c8466728130474983378286d475f24cd1980c4c80933818d37b8f91aa4f5f230501203338ea142a4950ea72a24d23050152cd62634c476664f50d47626f911d6088a94cd392c063eeb2263f503206eb226f91c689a963a29489be489bacea4dc8c9a31b20a7cc4c195f2758eb7bc7d06cd)
(k 9 15 0x3f4ef40471b054a5c99b0f101608c12cd7266bdc44e0aeb0ea4094b1a6a520a7ba0287a3eeb368d32e42e5a63950f405d74b45475b34f22270f1365cb4c609664d8c1202b35c99af710d8e90d475f247602eb42c94a19fa778e387852b8c5c94ab37b88eb0471a0260a948ab3606227051ca3063303758cd3948f8b93369e38d017fbdc237138e91372a02eb0b33c9ee33474ae48d8f960c4e1e14ac1808444c189bfceb23ab97296c5c8e32cd0e52875a3447d02a560859c747c91d60bfc2331d60ae489a3280bad0a671fa749053fe3e1831d1cb111524d583052ba21ca59e93527a858ebe6262b27f94f8ea1c96a3aeb20a6a8d53063ab980b4e6634d0f1821f240b04b342c74819a69b10f166f734e02818c182ae47186d6988ebe48121e809b582a50f752b344d61a828c17c8a141469982f98e8f7227058782828559bdcf97294f3dd0f0f2609a71f80bae4a61072a24869cb1513d46be4fe1c7153e55220a751faf93958244c69c7c3386741aa48da0638e763bce34ad011a71f7f869c7e267f5287e952d31c6405a64c5258192d436267f4d89b47c47d212732d6090f2831f1764b011370d75887bf426c33b8e1f152067e87f82a947ba363dc3fccf1b8f90f46e26f923e46d3986bad9a991a634c4961e4963b034d8d321e7f125879a68dc748da1ef940487a028e937035284ad4b0e94467aa9305c70f22a54c6c3f983031113063a8782671d46b0602d37f90f46c87a36ff10d8dbe48894a1e5378a9f3036690d272103929e4c18ea1ef911f1e64a12d36a948fa3447d1b1d60c05d6d1))
(br 63
(br 141
(k 7 12 0x8307c8e97fb4506a51065aae4a19a617252c94829f23e5d6287417fa65071f14a183053e56a4c9a23e5251124f63e993450629447e0a7ca2cb50f960b4434490a0b3d8fa64bf131f24f4898e81a66b50d768e85064e9995906fd529721fb2b1632f94a95912bb1113e6568ead44ca568eb45feef)
(k 9 17 0x2e4a589bbc1c59a52972e3099879214552549df6356269b16a3edfa1f63fdc681a26890a280a95d23e475a748997647d133ec879d693b4506a5608ff49cef0e61dcd320d4a20d9b2b13f48487cadfee344c9388389887976cd71c7c38d13879d669a6d32264d1115485259d8bb7fa4e3fd2787a56e32769588330481b964efb1aa608c13e50a1ca9917a8ea5ae935537130d2276bb4c9723a487a3afd52bbeae3f17252976334a5182b97188d264be0cd7c8b96094b273acee2d4d520272a65362d47dbf452ba47db5444872be5362ed9a2ed01528772029b75a647f43172399fe202eb8f88ba3afd404b91a6ff77866bdd2710152c0df640c8aa4eef10187951274e58189d265a66b1013adaa43c7cbad824c8d1224993897e2611d60ad460b445da64a0903688f70be92a270f2edaa1d4bb608f93f5154ca947e85f177154cb343edd2b9718f734c7cbecb513f80b5417dc68986125a7497cea2067bc3489cb602994dcbc2659a5c8991fed15287cb348b932a5132ff3b850dd6d30c23ad1624e7fa943fe22cd3ad32838f83451a4c94b03132184d12654ad319a5c8d147d4a304d575a0c355523a4d5528d53a5172d474b451a345325f898ff08fa662a445f2cd182b90f71fa60c9d063445352174cd606a57d8b50c146b44388ee990d62fa1c07dc9d3f21a3f154c810e2a997eb3460ae5c60ff889aa8a9f2207013a44650640e02fd52bec44df274ad45e93a52b444548fbac8fb4d139687ba4ef90f95361e81c548fa86eb86895bfd270e387871c3d0386cc5fa226f93aca69447511343e8214171a270f4e62a21a89d8e564566a653667))
(br 67
(k 8 14 0xfb26c8e8b53ece37fc5447cef8e8fb668d38984dad4fb7fbe44050f5c8b58eacc4cd257ca2623af977c6c5993642a027d88559c9386799b8e1e2edfe22c8577bf44fcbe528fd3fe36475133f501202ef69880c7cff5d8bb2d4474eaa910589a3b150ef44e3634ca6891314751333acc459a244d1f33844d1f829faa929a961ee92268f8e344e1e2ce02404bb2764a17c719d638def1f15271c3c69bbe2e21f0138c89bbd16295271018fbddf6d5089c164e1771b202d12ce7e0815c4d113d3093d505a2591a2a7cd60a53d1b05091b1d68ce5f3131277eb8e1e27444e1e5d899a276b50e3b0528643e2643dd650e3af9166142469848b14a0ef334694c4693ad1b58929a2eba1c063e1cca791234d6a0d71d26b0f68c4c5d9a2e37f939404116a5299138dc3ddec1)
(k 9 14 0x7ca630f1332f21ed31154c6063dcd38f8599f2993f4adc743a56b318799c3f482a1e9d4c91b21efd25e87c0c1e516bb21e5d8fd2670145c75d240c879defd0bb22e3b016a89ac0c8f840e2e8d9ac0443e82fd0819eee3978fd3dd258793343cf78fc742ecfb97a1e22af90e7058f9df2760a9414b015d8bb749112cd0a23a93a9f0f101879de1054063a9314f809018ea0a8d22c5c4148ea15426160859ba41271ce3f0546b056ab905ac463e7d88fa1ea51f68190587c544ae5e8fa1ef94c89b142529324949971c3dfacd206609aa4065e296416b6405826a8275330197ace1e3544350f4c982f904eccd4397846cd44588d68c7583018fbac34cf75a8b58d9fa10f39a2421f1d68a95d24ac8fa0c0f995c7d9a792363e4eb3a92b38e1e1d70d72ad4335f275841c850152a744062a7c880be5364050d758eb66a15322d485068c753a891c6475a24bdf6931ca23a7322247e3a9a9a447e0a8eae56a20287cd44cc39c9e3f1d68a3423f053f4ea879ca3dceb34c4ad3388a3e7380a6582ff))))
(br 89
(br 71
(k 9 16 0x8726cc34751311f89a777b2262e49930d26474c371d8c8f8961fb619893b415724652538c7cc7c7ebbe3a1fae3619393a52518280b562733132215269288120e994886f10554a041523eca62682a4d723a4fd20e7ecb4475d27ea443e8d29d5296c3e9a26192a324c32f47ea94524e57ea1a3f57a994891d1fa222b9474df3334437b247e8fa68a944065a3f52d9887ca0a72cf497cb62699548b93442891d68a948f91f89a6492a22255117c88eb8dfa4ad0780b0d3a73088a02734c88cbf54a2f5051023ec45721724d94a6113a11943c45524d9f63af71157c89d4b6023e479394f7132243137c91d2432b2970f828f9688c32949587368a66029d9288bc750f275aa1e48592667192e5075858e54551d1330d8fa444891d80899475caa901ec3e0a265ca414a50e69980a760e3e5051f282a748384ec4df24954d23f2d80869244730e69d82a6582eb0854d94a2e48725a8e8f6444a7a331d43aa47ea944292a52c94c22a44066641d524ebac4141b5524ea4b018fa6c8291f8082743d2a61f05256879398fc0682153051aa5e93a54c0666b937888c4d1f42c2232d456ce7cc1c83a16fd113a3a1654cc114ad54463f0f1fa47e22f7090c1df2829fb4f1115c94a75880b54415531189ccc809824e8c92f53652c94fa1075493b1d3ac83a95a21df0f47c7c9fa8a90f22292a731f222f74dcc4859f2217078aa0a43c52e4b0b1254ee9a496831f80bac96853c82cf5533329f0b378398cf474d888c15018fc4d32d3)
(br 55
(k 8 15 0xd53f4829fa969cb1120ac11d23edaa9b0ce1df1d394f69d1f2778e53da5e1fa75324e54da642a572274c32e60e1012050a6aa549d25e9892f89a64e60d141d32355074aa1c8393ac3060c14ef41d0e5e93a40454d5b93c1526b90e6869c61cdd2275fa9b33c3c405321ca994e880a75aa1cd072034520a80b5441d016aa550e18305105749aa83c0480a7572132f9404fd17292a7e35c1c475aa354399aa9980c7d36d31015c932bb0fa53c80c7ce62d4bb869014e91313b019791f4144e93301608a7a1a9594c676a885064a1502304e66aa54495013e886c3c8fb250113b86b950e9922a3995221ab51caa94ca6c6090d354b9428d52e4e554887c14a91ca8ea02854ea4e0eeb)
(k 9 16 0xf7273dca502158648c35ee1cb0d75a642950d7d8fd173075d85ea149d12227602a52020e34950a4950139b0e2207313e4e91065488652d50ac386a65ee09f071821cc9d495154cc05d72f2223dc40bad0a6a882a0f1d3dc1ee0a5ec9c5ebad3a3554a202434e521a9114588a1a852027361bdc09186c45ee45434c34e57c87520c88a460b2722a0ea7292307869f23052f29a1f683452050d27602eb4cc7c8392f939052f5723545ec1dd61a2758d12d4b93a8d140a15362742989d68ba4d5528911222754a674bc52871d6d070ce404e72f4dcc44a50d24e9d929aa978910d543696242a09f6a72513b0183bad330f09942c4b4c13dc9dfa354f93f5a61522652242c4440891869c6fd305ee11993a3a3f4c12168a81182b9202eb0c13a4d5828a57e854936b9136d580b4c80aec1d2a53284960ea56a88cc04f73ec69c1d724f9f8d51830522225582f920224410d364aa14a6a7a3948514593a729186a662226582f72023961a20299608a0c052912b0d839aaeb20e1aa832d52a2e41847980b554a3e5010652260b270a2c3486b960eeb4caee3e3f4749faa5192952721c6fd4352264a6444d2a22efd529014c8a51ac8edbe0ed3778851c6609fa6a9e47ea44869aad3202266226a94b4edfa73172405aa7188ec4438d32c13563e1aa890b996d84e37791358c9c85ace4689825496b3d93d6c5c9ab3f54c265aa2d5d24050d22eef7eceefe671c68690d7c89b21ad18084cca50129f0d24e56cc198b8dfb5723a758a0a148e9aaa91d689a64d2071aa4b533869ae50a9b1416a9a2a51d62ed1f9d8c3404ef98a2699b895344c5ccee32608bb0fa21467262734c87361b240e28f9ce521773b133318691141572b54ac1e1e87)))
(br 93
(br 82
(k 9 18 0x1df1b2e482a3e77b8c8d91b778ef71854d3339bbccefd11f829053c8829e4fa10728cbd1f6185e9c67920a5e99516e929a3be2e20282ae526099bbe2e651fa829cc8bb8d16c10831469a8bb5420282b0dd24b52124291a36485aa7f9215cd051749490a5a8a8931fe5cb4c9dc8e8234e2e3ac9dc8cd392d860e46cff2428a84cc5495bf637411fb1715339c948a915a0953276d3928d38bd85de1defd41460a8217cef98c5464c947e8e9828fd7cd85c620b1b14cc103e9725da08b91a6c192839c6c48526ff4c85d3b8eb3fc8bd0c496627fb4ca70722e9383f5158da648d98325398f924a8bbf427a997fc55a6ef125298ff3f5aa5052560892bf48dc144489ed05313ec5532e3a59173a460b8c8b9d2ef9a81131b419c69923671890c6d86e9132f90bfc86360a9526771b718836087fa76e374c143fcc3748b93fd821cc8b932836ac046aa4620a5f099a0bfda6264968a0cee2a952e52571c1e3e7f1327ea02202997f8c135420267202d5304fa25a939943060a7ccf532838f8608d68b2644c90f3b972931aa45874c8428cc47f9436a9734123a1fb4fa0b04fa12b1b48d1d3fcd6d3839411fe237410fdfad5122414fd309ec8e87d7f898a3b0f3fdfa495f2c1060bfe2a24b0746c9294198c3dfa41c83a36fd7c812b1b8fcecff82a65c687)
(k 9 15 0x254e6206811ccff66843e1ac30c31cd9a43543759ad0f07086a2a733f841cfeff4348d92f4e53186be59aef10d21af92428fc158620e7f434494ff0566b8c2e602264671edfe3fdfa6a844bfdd2404e99b87b13d7fa642e60a7fba4265fed58f8fd1fa888993a4fd41bfc22622b9778fd0ff61ba4990bd749aa30ceb0f98dbfd331f0be24dfe132e5758445050852fc756a935cc1c10b1b8e89924c27b114551b4ca0dfe083ad622935cbbc0ce997f97244447d3222b1f74c144c53d88be44c92a45bf586e33f9011ff190ff4c9ab1f1163fd32172931fed35a838ca494cfc28a0488a3a82ae58707172264e941cb98291f46d077c846e1ec37e8839f4989f20519b99e2a4860e997fb8d0ea911f435d6668c3245371fe66bbc45b8dfa1055ca0cef38d823bcf920a30d1a30cb90ef86a445c9d6619c5270719a41d86fd1d622e8d11b055cb04ee3e47f96311d82ad572669d633481bae4a23b1709490d3aa4dd7253892519ab53248d42c1c41d927f99afd11d838415731746b0441e1a3bce341dfa23e1ca5f83c35d62c7071de48dc683bf48f9c64960f0566a64fea1))
(br 97
(br 71
(k 8 14 0x3fa0e1fe06263014142f663030811d481a72bd48c1da61cc82bac272754760e80b4d422370504dc7da70107382a0689087a072582bac20a738789112b39a7301699d644607074eae483a061fa83d8c92cb61e47c47e0b378d9014948096371bf4808536030f47e4aeb26a486a303087c1503929d24adfad31fe7e9f220b2b1f31308382c7e423f5931b3f903282a6a3f071618792d69a369cc1425a8ebad0383c046991b34e3ae90a6c061e8d9a6fd4891b49483c8483a7291081c95a2f9122fd04f034ce656839ce1e20e737593549607014e8908c27513a23303236f9123059b883a747490383cde02651058e8fd48907474fd80a848da1e46e6a46cf94063e832268d88ac96027eb2516a5)
(k 9 15 0x394c94c84c97e26192828677ca64e9718a10ea509de0eb51d23e636838e93f51b41874c148dbe491a3687bf5c6a9041a751b3a626414e911d91a3687bf5c61058d9d31f11b8fc1c3a51b82a0e7eb8ceea511d0e30d4883fdc7113ad074e8850a13790b073a47d9c61ca5d103979fe3fc343ab34ee995a869cad131054a606fb0969fa713e438b2652474ea4fd0f82c1c9c9d68d8e92644cc54f9899273e42e62217dfb3f7d843e22ff27f05236f90446630f38906fd719fd521f640e0e2e60246ce37ecbc48bfc3fdf63fcf9415c63ece37e87ec6c41a36ff1058dc4c81bec8e9f67e8fd8db8dd27f52a4c7f885202999792f45820ab92d4f62e60f1f16a7ea0eff698fd123070e532622b50bd9ca9a4152944d1f88aa420a4860eb969ba4de172f71730310769a06ff097c4d2b54a0e3ed077e8b9749bcce1445a93a692043ee52828691444ab256a2045124e9fc15727b1017f9057187f90f3ddc711548396230d10f86b8d6a99202445230819fc55f6232f723327107231328ca630f718813ec2473187b8c87c054afd1c67f8e33fd4a3fd6a414529fe82c9c5ec0d72e93fa6c0f74287d933809ed3b1110169ba410a9b69a1f075c80f69b8887cb95331f22a13b1121e72a65f31319272a22fb3a41a70d5084093a4dcfcce27ed33ae3a3ad9226438973711a664a561f075a87cc7d1320a7cb8c8984c8f641c7dee2368313a8dc4df226e0246d0f11f64be4879064c592f7719237dc4447e36718e37d8d380ba4246f77d817e630f71bf40b94997d1f8d82b71d3267e5f6985f7584a9c42fa142553238c7c898538da4c44e0ae387c1d5287))
(k 8 14 0x3fd0d415010879cb034051f251254790a0cf15415014cc1c263074051621f31405324c64afd35441ce987844d014c91d43da311355fe273414443262a44e222031f83a644093ae91fe4ad1311da0c7e0a23f411933d20b1183b54de17b070c9379013a4fb4f10220b1f2b7072563263f01222415ab1337840993113ed041363e27b4747e262f489cb602991057490f4762280b451ea923a4e60a4e57a416222050113b0574905405aa20e8723a889d44a93b0512a3c8dad520aa52023093a0c30142af64ab910d44d0e648b94951f15f7ca0b133d8f94147ca22751422e69a928468eab92a6231d0871d63a3fdf22a46188b9444d3188911949318692d45521445fec9192869f244cff1531d88a160e2224462622ac93960eff4c8948b988c1c5cc15d2b5)))))
(br 119
(br 85
(br 67
(br 135
(k 9 17 0x10a2a4858ebf43463ae90709094554b354a6a6a0b04475667c8a91097ca15fa3f4889c24e5277ca74405099aa1a8d609294c5273ac7cc4c2948b7da2f3b1fb1d6a8e14749891252bf48a9fa34e3ae91fa253534e871a273546b04474eba988b8983f50d9dd8486d3da622698a2dc6d5b594c8484a54152a12fd2131d74853da659c5c4f6268b6a94d212fd1fb2d4f47090659d2c235d6899c3396087c909609ac1ef537588d609414254f7c94c2d526b342c6c7e9f21fad53e6623045051a22dab3105a9174f9e8b522d1b115c8d11aa2368315282fd1a28a9fa54e7af98989d4b48d10a2153af91c6a6a5a2d51b1570860a74214c1939318ba344ec9494a82fd282a395b8b8a5234f993cf4234e22952760cb6122846122c4587522552204894e8a9275aa5308d0de849aa8ba24fe1179ca253a4f56a458a1144891d2a5688a52ccd11a2a08fe8954974284fe1f34f4f4d1698308868d454f9459c422f3d8a94f4f5f259a163af311323ef338cb62247bceda627b13182e13ad1d92854c74eb8b88d24a7910db09c6182f79ea16121e48eaa5a28f)
(br 123
(k 8 12 0x6ac35090d5869f225b173ee233913a6a9fa2d63613c88aa51e445391cd961ab0d42511212f91fa3f61288d0546830f94f48f888f5425fa1c65291145d6709212f9659111c669c5daac90166cb5a93192cde1a8482d66e69be45a854a8e828924a5052551c8e22494a0c5c9dc25fb1d1824e54665a361471f2831b45c2163628292c7547233b896ae48d9411639b8a6f992bac28e4ae1426c2147170c1419471ba7891a368b42491c5deb01)
(br 147
(k 8 12 0x659ab0d1830925284bf428cd5869fa888fb7cce448c7ed045aa131b11a7cbad8258c7ea2244613536589cc7c426a6e31fa2361a3f6134751a0c719a61f26b282532ce361fc3e542a0a15fa434fd6a9090892961273658fd143a0c5c38cd37cc9448e1a7a9f2b52224465a4468309046be62238c4492dfad151c7423af916650bf412af9299671b42886c9469c5cfb6a8b31115a9f62ce127365b247a8fb505f21f2a0c4d1d7e8fb1f6f91f222683258a84ec9460ad44e88d60b4622454a53e4a0a5ac184884a84a09157db54505f24b612505fac12827d9663ec71d04d65d0d6304f950a1419542713f892c549296a13af968c444463e831418a88d3e612fb24a8b87cc45a223446d0612e351823683154745abe450e2e5aa4a475a31116b4687ca14d62d48525ac1a1c25a6f3)
(k 9 13 0x193431093f4ea48e02530e18a8538e85cc563e425f6304d517c4a91a4b5825294e26f30e13d5114345c9c27a9a301918f5282ff4244b68268a13018f90111a405822028d8abfc8a91580bd4304d2444f346c262e3fc80c551d1c23f4ae96fa79a3018ec8c808f90a5459a3018e91d84c7e7ea310d11a45683015c8f33f5ea21a4b602404d18aa8cf31417a8a168bf63a1e6474f368cddfe24afd1fa7cce43f68f1d2224247aa15fa61d6f4fdaac9898d51c4c121440474c24fda3891c04a589d21676fdb794c48e028ea8c4c51d23a50d4746bfe2a475fa26a96b04a1c5496cc612f38bb4c9fa2e8f91d4248ebe4474f98fc0423a7cc347cc063e8bce54628f0908da3c341a28d24a68be63e3464701608a094368c7428e8d9688da08a0c7ca0c5e3b0912d8e943a09fe91c05d225b0d24aa0c4c0c2608d350ce61b176abac888c986852cb48d3551d809377c889992f93f4a69fa2de429de3b01a091d1928ec34799928ebf4358e153ca61f2eb3851d3bc064a3e4869f33913d1c337888f57cbcc1b495709fe7aa1a215f2c922a4e5152a546454f90a99bc45e61acb30ff3e6de7742c756a3e5013cc9aa823f5f23e50ac9085a7c76120f328c8a4c4a5a78424fd4563a80d0686931093d5e613d849fb41355922134f4de3a34c6b80dbc51a860e242b4cf335893599fe2f1b))))
(br 59
(br 117
(k 8 13 0x2aa8d8d8b50a551b463a5dbe47ca2a0b55190b1b28268ba63aff0949c2694c869246e1608155421a4f53c890a8ceb236a893ca49b9a6f911a28daa355a7179c8f723c91917494b59ba8c4951750b563a0799ba5b25305770d24a748f95051da1896a828eba62e4b51d28217aa3304e996aec0e72d4cb265e085a0c76370923a8a8a09d260d0c274d28ea82a304e9a5464e686d38f8c11822754642c9460b445348d8a86986a664612d2765e992e64d62a8eba429446cd4f98fb048aa464bc5ed04f98f9253463aa31a228d2f286b9d063e49c6e6e18228e4b2312d5054691cbc3e51d53e4a48d32a0c6def010d3609d221234df2c13a41cc9334e1a4d529505317cb56ae48c6a9d3532988e9779bb4d1e55c7bd4c39a723845542a0e370f)
(br 82
(k 9 14 0x1fa84c9c84909a5898a134b0e33095723e2b63098d8e2a3548bc2696f38786310f24701319e61a25d1fe9941d2c80899419e6101a0c5ec620dff158d884984d11e6d51064550979b0496896aab1b418d5212a5bf61e212fd64864bf497bfde699939fc93a1e212688a70f748fb425963edaa3dd1b12f3cd1b484c32d236174692a6613e612fd2029384b47b018d869354f987a75321278a865c9d1b84a0c4b612f3125425ef01609cc3f5158e9e61274123e49cde0211b6a9cdee1aa7eb8d23030c96baa58e18abce1e8b08ec6d2d808f70c309ae880c6c3e6569787ea0d014768296c24e622eff0a0bfe2efd04ec84fd8bc042ca024bd1f45e5b09a587ca132b2128bbcc3450958e8e0ff638bc04798f980bfc419264066f1b069419e68e92b3e4e63cd1d7fd5e2a5047ca129321242498bf4d245509212fda09f28312d7ea127c9d47c8a4c5dfa1f2c18a85125f2d84bcc3fcfd4268268c764ea322e23737808fd4761e848809fa8b243097487ec5c49dfa3f65b095184b6027ca12425fa8b22a8b834a2c7384a3582bb)
(br 92
(k 8 12 0xb523c3a6120e6cb5aa344589697ae92364464e918e18aa8c80b552a1e70910f65ad443daa43c889c243ce31579a2d1a5f11e21ee13552a11179aec6a9e68b11165ad4a0a22455e709469b47b90922c8687ba471d88ad4ea11f1132c86b561e47487869c3c8ba0c5445c445ea3a888bd23683097991d1178dc3446c241a70d5a91b115da24509094786ac35160799a8a6d321abb22e8688dd3e0287a2c87ad424e7524ef369a1e45d275d93d4b6223cc1c88a1cca2bba0c251ac1)
(br 112
(k 8 12 0x79cbc4b62a4b6132b0c19692d116a0b0495d8e2a84aec455e68e85db0492c565a2ec3e602991f2b59bc6c4c90a51e2a48c2eca23065af3a78304bb96bcc47525a387f22e2b63258cb22a9bbccbe4dc7cc6c44a6451ec6cb1262665af339c3c3e53222280c8c8dbe50a24b0f608c1518a3a78405f29911d425f2a312b84b04e6f724622a7ca874148e3621488a2a7cc94fb11a215f309798799fc8921e275e6f94c8e313a7313a4688925b154c9fd9643486c8c4292a4cc54a090d474f25da248496a214bb8693af95181365a86a6441896c25e69d083212f33f8e65052d5da358327)
(k 9 14 0x3cc95a829791b11474929d243cbb8da520bd44d048d54e2246ca0a52a3c3c4c8c95052696c9de632464c065f3108d798bb9792b4751bab8bd23494a824b541235e69912f23696a0c464f1513a58c69022c9dfa49e5af325f014c82ee6b1b4bc8da4ef346b043248e91d325fad395a3e4ac7ebcd1d8d83f512511fa65932938791f19654dfb2b4bdee3f48510a4e91ac11417ea647e8c13cd1a4993be438d9620d32608a5c244cc544e91546b05e61018aa4c2d4d1469153e5328312d60a2af38d8256134b46c7ea3a891014a8f340532475131523a4ddfa4ebe44c9120ff4b49d3ac15191549d1b192fd08d2f9122548d264898abcc25a52d159aa36022749aa2a8d79b05a6099a08d27cd2c79b4c8a9f242515799153e63b1b1f23e4235418a9f3634187cad4d18e992444a09f715126968992362a60c25e72739bfc22a7f4c8659aa8d369151762d4d19bc6c6a933277c8699fc8b2ec7ec9c5191b69bfd12234a1264469aa6d11d3ce2a2661a8491d7e90d6aa248fa56344998d91b9b884bcc993564ef93988a8f38ba64bb0f36896ad308d4762a22c51b44b50f98aa666f1b0bb34c3e56a35682a34487ca8cd55090932cd546846d062472d425923f47cc24a0c55e67f1064b5e6a34cc9cbef5)))))
(br 71
(k 9 14 0x79c2464c4c2134189aec23f3b84864c2626d3112226120ff092268b52830c94799830970c3c23afd4550f5d91d4550f75851976e108e9770d44bae4a1ea70aed324549e95c44ae434caeeb282f54588ab4c4b5393f63a1131d3e63634ca323abb8abd446e0228e2a87a947f91b14a2ed1b1d808d387bada33703d4a54196679cb48e9927ea025c91d404c93cdff413f9012e4a5c24a5912297410d23acb54af51128a8895c8406827f034d04fe3a8dd4b6308aa345354b1d96869234a5a0bfd4622471c54c1096c74a1d062af525a22284d0512113638a91360ae5762c7094ec799c68b1e6b98784b5d31d1aaf512d4f61e648a4c6c96889a0ba63b0910f183394689ccde3a4750f6ac35d71711d5c87ea028e98471a2ca5c254a4451d0a97a9c29923a43d0170c948e9727ac5c4bc59c5cfe25e8bd2c71d04888c19ac3d1d308c11663742c26c61c2116a952a0c425c24254ae31095c830c254ad39d89ebe45065a9291b7ac042370f7c9258ec344ed1d9291d97c248e88eace1e64c5dd6f7)
(br 123
(k 8 13 0xcb2ccc118c519962748d60d54508f93253a504f94c8a0c7512fd10191912598990a0cc4b397c24e6f51965e844b2e3a0b565a362245c80a1afb22daab91250a341a1ec184846946514b62224a991f2a380b841fb413ed12425171fb272a506147012121ae032f12d80c6c928891ac83a0a0246e62224831acf984bf53222efd10709297016091d1317cc3d016aa944065e101a0a0cb38d88b92584c747a909504cb01109a0a0d46eb)
(br 139
(k 8 13 0x49c84a362665b311fa2663638d4619489099a0b8de7150f344b04225e6282fd3542665a91a82f3939152cd238d8895184cb545091a283154cbcc389aa48d154cc6c4565a11b01918a5bcd01a0a8cbef50c984843d3ab31093d6763d509a7a0e36424bb1ea2b7418e97c5da3a3b0d13d65aa0a0d46eb25e468919acb38d83acba5ea4c8a9d63ad158da35d20ea5d9434ae368d6092d2847aa1e46cd380a35aa113112f51d202d551ae4878b31a283a5941548fb2362a3252f20268c748d7987ec750f32422b0f98942f3405aa40480a34809faa1212505a249d1579a0d823f4595e72d13d3f686425013f63741071d052d34cd6325132f1ea808897eb55322128a9fa5da3a1fabba0a24809f6182653465a24a424fd229ea69a0a0d46a5)
(k 9 15 0x5c9d6709c47d89d234a584ba417c83529c2c107ac4d162e5f6d50ca689127a9091130f70bcc4756a7a9c2cb069418369faf932c295f2c11fa9287c9ab0d7d8f984a15420a51f2e1799092cacc32cc1354b2384609a4849a2a5799ac528304a339945f2834e8a33cc42506c132c8a8a312f899462ee86c127af384994518f384bd44258251b451a21a7e9a21d5ea5f0d12128a9fa4527491a82f5798a1d0422a26a18f579cb5766b0fd528f9505c63e4fd6882fa34f909a115fb417aa0d323cca31faa11417c8a17094b252c6719e63cce3a0838d2ba0bf54a444a0be464c352d709412751b0ff2f94a8aa832d7aa6411a7cc550d25711a58f91c6455e6ff3d68222a88bfd0d14617d32f596ad488888a8c88a2a7a9fa9922a889fac1a08fd96b444e959468fd54d1d648a12148d1fa9912b8da5e214997988aa36224f5fa5111a508f94293293a08993044ccbc468f511532f312b4c93a4bd1146a8c3253a256454cb2e5b0908d799fa4ac52bce2a3261a3f4c11252ca8ccb4bc3e5324484546bce12fb2384693a4482d47cbedc29d38bcc798e1928e15a8e17d8b922446c5424d4341876f984a14928b97db5429542222849d4bb20cf3468f30657094a834eb043d56a385f6284349923cc79acdc29d84b2caf27))))))
(br 81
(br 67
(br 90
(k 9 12 0x50535385111374fcd144be4435127090d888ff435f2752223fc9d708ff385112230d3489d115a3bfc9aa230d468c11ea68bac88994889c29d85865234cd21a1949d85ce490a4a344c18aa1249e1b477ca0c7a866bfc20dfe8d20ee18a83fd1b3f982112ff46cd224e8ba368946cd6124b49d1073465a13b353467a69084a266a68a362220c8919484a75f2f31335c90941cf78d822622ff11283ae4b612788a0eb920e88bfcde29a88bfd062e49d0838d9fe7120e68ce4839a311968a1042c1d117f8753e4a18d9949d11b445660eb3f83ae5a61e43c8f9444cb1b068a26229d216839212a622b94364617c712246913934c549ca620ea8590c34272428e32183b84329fe909c22368514270d35397a91b0cb3f10af7839a2f90713291b152f79e85f2ce9e56c54d543a89d2e4fa388cb3f8388ac6cf71159aa427c9533f448449949d68c466f1d)
(k 9 17 0x1074543463b112364ec0483c348a8eb80880bace17ca1ac10ff8e841cff9bc75f222e3791796bd422e368bbf5aa435090de41e6e3cd1b4e6471d2028683dc8ca0c1e3ae120286b55721fa4061a992128d1177e845d233786b5443480bfe6ef960a847987e9e7093e64e3366e22acd3844cd2784ca44251159912194a13d91a7c884ccd63222f785d14e60f289122651c2bd8693a6a93d22a52cb412280b562abd7f8809e480929849234b6224e459b561b4f0d58092d888d58a9948aa1a895cbec2f602266a7aa63a3b91d23480b04a64d52921311117424ea3f54b1d2728ebe41d652528918888493986a2b3521311469273fcd11ff3323693c25f2c121a84a223fceb80868c44758eaf4ca23a8491d4991d7bc1d1b0ff5e91a202ff7c879cdc9cbde3b33478809f2ff2227cc9c86a224963a3ad1d80af53a264fb22a3de3b330f38a93526a94ce51d86a232723a809013e6824ca4a1671d3d4ff99c6c4364e454a5202b38e9d60c1224a7470ca448a7331fdff176a915253094445297b4121a3cd4a0a9969d622425114057a7b09cc057a10754cb50d889a429a1f66317808f34062a40480c5c96bee2245c50ce50186b544ce62406468a845cdc2cd159bc5ee60f2355430d029c6d0a17e9a10a5f1d5d22675d215ab0114b09a791507d6a94a3d22284994454faa89467a504509fe808a58accdea294529013ed3c46e6f1722242834d8c498ff430fb5b2f8852951650d048a90a56e4f0983c7572d3))
(br 59
(k 9 14 0x24480a1ab905da4f1d3790d6a86f709011ab0d41c6abac7586f8e9c2bb9ba4c75a129921a21b277f90d21a52c732c250c9e530911124f0996869244a09aa7d3e62a1a46aa461aff1fe86b85321a4f9274d50f97f893c55aa790fd938ff4a494c9e121aa4f5f3273fe2a6552849dc32307384848b55ff1522a84a167f93a3fd253c90132a957afb23e7b893a45fe1230d758969faff1017592d455fe7d1fe9ca4e914c90d037ce52783a2b1d22a5064f1123e93875c7e2e0fb2745526d55c893c6c3a8d52fa1223a6ac364e911318b8911f493c5e220bf630f648d172fd3e022725f49e2a44488c543da828ec1e12b91228a83e9231d1294c4fe6983bfc505727f91d45c91868a0cad1d2461249434cd4ff5045050b1d80bad7ad309bcc4d18b883b4c90a63373a839a4e555fe69172bb04866f1d4b50d5c9d6224ad1d23b370bb2e87d28d347d8cd9b9d5f213a691e41ccf2454f93e9643e91541cf21f2799bc744ddd67c9d48d9729baedc249ceb3fc7d87588acd5f2e13d66e7311b8aa0e46df275b347c915434f96688abe535708859f337435d7391c67f87ac35f21ea849c245174e65050b0c2f96692d434759557cb34d2831072964e4d2eb869071fef91f30d669d532b5)
(k 9 16 0x8ebf43d5330d1c24c89960c24f71729898210d23476bb20dd71711d469293fd33071727a9324450d41c46cd5a0bdc8690d7099a7a90152c5d1b2322270879c1c5cc440fa50c760ee10e393be6824b496c1ca090d275f2f508b92745e2a83d05c64eb8445e824560e3e61acd1e6958693e69611204e5f3362b410cef941bfd320a0c5dea6692710993c548ac5d0770b8c88a1a2245184868a2495839cc304fa3cce11c3272831741915256f922a60c5c798df07a5bfd1ab51322cd7a3f48b8c30920e329ab15529073ddea45c8bb548a92b47612a521a8887d53c32a83178088584af57221286bdc84a2a4ac3457b3994a3b070b98a91b2e612296d54761b177591f46d4745430a2a58c2262b43a08f3406971705a91a42c76864348923ab51d92107d46c0446c74a7077fb4c4268eb184450d3aa034f334e18b8428e70911139b85ee4351119b0923f2113dabc544358290889113412349aa5ad58ac5dfe09d529aafd094a94ff1fef3a09293fdf2112c16ac547c9723849a9d48a982f37f8f394c247c91a3e4b32e4e13a8b99cc364efb0e1355d68391741cd19b917213070d145dd684b051a212bd22aa510d405723463a24dea11b68a4e0e23abd7b97c4e63e4050d9b9294760e212a51d5eeeb10d47666849478a837ccd5223a4697a294bda39270983bfda68f)))
(br 89
(br 67
(k 9 15 0x23c19c8f84888a7a7ea1a654ca446a86735512a91aa112213639e99d32c11f2408e61122ec74f9798671023997253748339f48ba4aa794daa12d2366ac36c283bac1ab0db08f7839c66710db0a9e71a0e734c9e43f5523a4fd489113f4d51322e55221a89418e93f4f23a511328a96a99c336827c8f9329722a5aaf38784887ea05e7413e43a8a579b5474a227c9e62543ca95ab0f3f8a5264869417ea244c9e4505fa1c3113f532657bbec426827c9093d9aa4247cbcc30bf43f50120261879f6d55291140438c24718f56aa650a23b170e687c244a5fafb265224946aa0f3d20f1d0eb2469b8df1d83c048990f46cf78ec44204d5141839cc679388e99e1e28a73141529227f8d91d7bbf43f4d5999323562ef554b2443de621f115c888bcc9ea3a858d84187f7981a67a96ae61f1108360833c6de6e1081a6881668c186be41ce127ca1ac94a8eb0f533a0433c6c4f636969cc46cf71f2eb419921a48da0ef987c3532b50fb4f6223a63a3dc7bc943d63a4753d7cccd1e4b48110d4050920284d060e0e67b505fabd23683b246089ec260e425fa2d50241c64cf51ef91fa0f50f3261a07a648fda0c4df245e02d54a82e88f92c1c2887323cc2475021ed1d48bf4455f64f6127e8484f248c263ae91f63e4fd648ae9f5073f63a224811fa7c9841fa8933a0e474fd299e45862a7caa61ed5528671098d9cc608674090946d0739d4c44488a3c7396848c25015e9a47b08f46cfa20c888732128583c3e7a12987c25faf922a10a7d7c89ca2f137ea0210664c4d017ab5532d3)
(k 9 14 0x5722e811edfac922e06f7ec9cf51aaeb64883a22b912779b356a19a5c9ab277da4c6a8bd28281102f9172d53c8b93845cb546692d93866bf50d3ca05f61fa2e60e405aabd0fb11596c5d721ab2d75a05a60fb43d731138487a1a6691570a056a1ec3dc444f6367183db8d221c47b39c248082165309839aaeb20e0e693c96124e4aac9c4964ee31ce221cc658f72786b8592950d27c9aa409095e85e90b176981e6f90f979b864e93222669c2817d8889c3272056a9d2121950974891799176a892a128bbcc4745cd062ee92824a4f3929018bb54f24248b92584bcc5051242522fd030d05214960e7ea021fa898bb559242423a94a46124f4618bbf44562e23a9184ba4a3849512c983830bf62ed569858612585f32710280917a084bde72794bf44bd17699095064ee91e622f0fa0a02d57da94a39ee264f7a0899132f78484cc24a523a349d2609aaeb8b9251d666a3b17141669bc5c8839a46f84af4669768991775a4c4896138c94a827cc1e121ee4ee2f6141dd6993c81bcce7b8899d60df078eaa6828107bccd723dd0784af441daa7e8f79985123a6192841e3a5121e8e984475d2475fa9184a9444c89aec4be12355eb1f339091ea51d2f84aee0e43c4bce7093d44265eeb7ba65a62230710780bac39b84399c24450d4887b1c45d9a67a214bb1cdc62f498c34388bb34cf45d8e72d83c240fb0789883c05d61bcf7236969ef177aaa44050f41e4a0e65184a2e22f4b14183a12d327684a3b0f30820e5b0910784a2efd488fd0fd3eccc3ce0f250ce3acf73fc5d52a5088bdc7aa1b0b1d60974b7b8f769cbd223f5133ac4b49a34cf73ebd5520e14265e385093d616671c219e5e3acf585c5c7e9d646c3acb5ea0e67b4be13075da65928f))
(br 93
(br 80
(k 9 13 0x4250f1f252bf4688fd4254ac10fd848fd19a7ec2438d330da588ebfd0923684bf6823d49287b38c243d94afd1fa3fe1286a648692f14af384b065a14a84bf4c11093465271bce1f2707b295e6295fa224878f6cd3ac7ea953220286a34969417ea9583171fa8e8fd476122351d132fda08c92048d1137fa646491a4c860a94799828d08d7fa648f739684c9ccf325ae3a58a0ca452be44988142c761e3449911a4b53309132f5244185fa4b4fd84894bf5824ca943d54a468712163ab969c1c1e67b1c2f93061243da2344474dec90f585a648d9828d282929a26095e6e3d4469c22368d36cc487a24c110649bae2e172335a2810f625612c9096a5612475a28d25a3f50d4b6124b509435d634d2d0f92a91a7f7a92f2359a9983a3c709d62347ad34e13e43d4e17ca163611a529cc426e69ba1e9311d0e32d84b8c5c9090f6f5948a691a86bd5f21ec8b9c4430f63a91b09116858eb4e0e22423e2e93bd487be48e937968f9296370128249e6a66a5a20ed32a6a7ab70f8ec25e6474813e4848869edeac911622cf6a57e853e2e86ae414f8ba4eb91ce6b0912d79a2e7ca1243d377ea958277)
(k 9 13 0x868cd719fe1c646dff414bcbf151fe8690f109719ff4166a24222837f9a63350d1bc71a0d0f0a2a1d2e4ef921a435ea66823622a6cb444d042232d799c74b25ad37fc1c4ca3602fc4572931ea995a9073f441cfd48883cb4fd4cbfc8da2e2660ef53ad9244c40932eb1ea7c8ff3e68e474f50d188bfe6e13d2832d7fa647faf60ed30fd3e507898fd0def90fa3f533077f9d60cf332650745deac947aa44690622c531259497aa6890a629994e3a797488d1168360880a1e4a4e384bcc2528b3289399ce6fd648e33a4534ae71b048bc6c7491d4b5e63ce9a23683c4e427910945d828d083a2e24a5d84d2d0f7991b41c7fc0441ce641c41cf5fe71c253220c8da2f4b1e70f7eb2445509609d23f43f5154cbfc5c8fd305ff09339211fe990ff4cd047c8a0bd6527fd8450515485ff4b0ff8abcc79a369488d4f51b7f91d4a57309839630c1a5bfc3fc96d85e63fd3212b8aa353d1732d60c249d8c9a58bbacb3d9689ebfe82fd8bb4cfea5))
(k 7 11 0x873ca9452bec3ecfea11922e4cd879277daa445864a64e624e732369fa2d0e0e38ec1c64a2a41c6c888998a9f72710d3e59a4448da771d5cc3cfeb50e6459ee22a8338e1e5c84cb342828bced1d329c6a51aa7ca843f501529177f87bc6c3de63177ab25528f)))))
(br 123
(br 71
(br 85
(br 69
(k 7 12 0x206e12226aae4809e6cd0834059a5c9eb3b1257085e8eb3b15b5ed3d72890e3404da083a7c04809e71f66be4a9ab64c440c95c6404519a6415015499b1f9d88ea5e79c6443d1d3ce4aad8e141c7c186b619a69174651b507011058ba3a92b8e9ea5266435a67991d202649f28ea8c3e51d3250129ccc34a5e4963ad302e8da66d051d8090f7cbce3eeb)
(br 76
(k 7 12 0x1363ae6e3fe0b0d1c238d014da34599d625f0d262809fa86bfc86bace160879bad9a7913638dc27594a1d6f309b8fb4c9e20c29656f32568fb4c4365e145fee3a58f5384928f380a9469bae7214b0581850503253e4eb669fc7f9ea669254043f4ca3fcce83106282e39292d3f6027f529d6a9)
(br 132
(k 8 15 0x4ac2ceb64be567f166719a6a9a56c1080c951f2568f93cf210152bcc3e4a595b4c4954ae32ccff4b1aa4764a2cdfa1d675071974d587a246aa342cce323ed32432b92a94235067991f69825a24a57183e64aa559d2cfe23aeb0958c8c94763e4764aa55191d11d3aa847e875404daa51363886921d0680a3582612229f8f3448f324b1d7c8f332cd511d30c954a234809b5830311a235f25990113530c954acd23e8c8e192892bcc751c213ca38e9ab5b44847d119e92b38e6a8d0c23849b1c6879aa431d10f4bd354690f6ac35824944d99b2b133879931f7c91f3248892f50602bd192172d3464ea494b90d3015ec7426e564353d475418f89b97be56625e4064b1d23286a4b4f11d97a4a43d1d6ac7dd685)
(br 55
(k 7 11 0x1a4356022a622b924ae133421cd51eac954cc49f8ff3d4889aab969a244490a5493610a54c44fd0a9889fb417f9257099af90a96982a632f328c79947259b86accc506027cbcc6ab4c4292a54a8e3eeb11d3a91240834e9681bfc8fa6eeb3846aae4da2023561aeb10d6aae4e11c69b8818c883a092b69c750ac1)
(k 9 17 0x80b0442982ff166f51126088559ae4405e659b344761a4363eeb0f2548c12cd0a1e4a918220285102a959c75364ac35511a79b46aa3ac120a8892ba0a5e4469e2163ab35c8a3202857086d18218280c750a23a691b552b311d8694134e031f7594d1c2eb0d27092f47480d0502b366c945491223e80aa56632d016083f552f9137404892cd0a205520679ba02d360c753613b9ea3a82c7c2a63b191821d5470152860c1486b545054642880aa54a43501598e52328160c75721fa88a2451be4137378ea56c10d226df25290d2568d26f1d60c043251252846c051d608c9475f31f0f9a48e23e52ae37f8f31d501294888852a63ab31522145b80be59a1a69aa0a728d3183378ec3482c6425a9ac7d190a9215371d7991f4651d60c05d61338f9c6c12cc3051a2244359680b04d2ff1015991960840b060a0db016aae43a9e644454c7566cd23e7e8cd47465bf63240c8cbccb3232a0a8e02a523eeb8b851a2434d0a40b044294146552b30a12a5f21115050a54a242826942902c1232808a0d651254ace3a9b2826090d3046d6a941152a08812a602b308142b063ab922282822f63a0a5f111031d59b343cc60b8e1e38e0a2ce02e10c11c741828694bc87d05fa3cdf220af98e90314d16e564748ca5b4f54bcc8c91d33536b329e8ca56a380a9497897a94e112f8cc74f95992f5051d1f28ec347ca3a33682475a7019b86a9f21a6a18ec34979f28e9a658683018fbae4a61)))))
(br 89
(k 9 15 0x1c29903dc961251d32438879b9cc5c8fd489024383989e911d6f31c275c05334b12540b341a6123ad1d335021fa86cbc3e65eeb09e41d2545c9acbc97094c82147d60c74f910d75a129943c3c7599a8e8a9438f922f010d23f52309528f91f2eb0d2434ca4d65639c25321f2992027ca95a2122a50f3808870fe3852b4f8f9ea7d11f7091f849ea9914a4d5ea24aa566b460a244609229511d23b1134aa4708eb0fb1d54a04334d2488a32a4fa46c66c94f368a96328323a2a4fa415a20fd8487d42485ae64b05068a4aa998a131110992be40fb37029c35733328d0a425222331141c9bc95531d43887a3afd1fa92c1483a4a3e50b475fa610fd28971309230920e4164ad1529114047d125444fb1d12590a224ad0f68a0223a54e5efd44495a5e889cca092f8ca1523095e887be47cc04bba5f110f9809074960aeb24a8fa0309202f54cb4c439ea21ceb3d5523f501528951d6a9041a96f5548fd23b01529862e415013843cebaa59faa510545c83a32878e93d47479c15d641441c5deaa93e84057a85061b0861245faa5222389071c25ecbc83c44e62f50a958487ec24f510546c82c35113d8f52970d8589b99c8784ba59d64f26a5ea1a7397a447581ce972f7aaa532c9)
(k 9 15 0x2131f18319ad90f475199b8a0944d108733b064aa51aa8e91d7c88fa4ad5828929024c9860224a80a1c14d8f9ecf980bfc438a2494f71d88aa41d4a5458529d48d848f3414bd29452c942151b092b91d0d2428ea1531d30c943690b094391d23a8135488a7239a344650d4451223aa983af4deb90831354751784b8e1e22e831863220c9911a818e6618288291a9b08d356624148d60a8443ca6a3b19415824648e8daa145a95723cc474b93d5aa8911f66be44147fa3b1919af9408f9415323e5012423d603052828ec654a83066a2d02a103d9f447519399bc1c7113da65fe2324662f3f07b3e8db317a8730e6990c23d6027d1ea54e3a0d3019da2d4ac954b2c304a90c16a91d7c984d19b8f94050d22f1d4251a08354c74e11c2459a2504511fa799a552a52f488941759fe4ad378e881c5e12254e5708e1203095ea3632080c9541ae9448927227291328ea0df394eb041be3a2e8833eaa48b8697f895a0e41c9b17e6e6f8e9197091984a34309a22070922cd10693eaa506a50a9378912a63a52af60a12d434bf09116a511743861528465fe7a97c415199e93741e3aeb37aa59228268cfd2d23a4251d4691d528d520f1d256799218ea95735d21a8e89b3acd1468d15288930492c1c2430530a957224437ae4a55ece420217e831d25ea0c257a8511d7591126f1d23b2503ec766f192227c8f99289bc963b0743841a3a799f54a474a55eaa5a6a3)))
(br 67
(br 89
(br 135
(k 8 13 0x7c992415115aa541f3312a70920f1d33bf45a8b55c875a120d3113e59ab54a909494d11f2689754a1a4669055cd04f916a55c75524247148bcc648bd187113e440879c7d2555a1a718f316b115cc75363e4849f2ab10933622b518684b252a850ab4348ea248eae475a3a810d27c871a1a5c9a4818ea15363e4d3102b54ab04278d13f4e63f4969fa7326a7cc34868fd3cb8e6210232cdc3e63e83c6c1a4f93cc35d64d43cb8e1299)
(k 9 14 0x11b1f664b8c3cd6a5494ab91321e6993c879a54995a90c3287d5c91b1230d2e4798288ec6c3ce821e63ab923b0d5a91b13248c3430a6ee3648888919cc3488b8c9ca22b97da8c4761a475fa6090211782ce430a4b1d10d82b0572d3105444a5668c105ea3b0134a1465a95561e4c123a5ea14912957214711147191ea80a32122fd32c7ea22857d9a650c8e8b588a32673ce6e8109b6996a34d82799964148e9ea1848c9f602d320a3d5258ead40d2e1233419287094b2d9c88588bed46b92fcfc7d84ac1511658719ec5ca8e46186fd3047b192a38b8ab09561b24869eab58d8b549c96a4e49e4b0527a2e56a28b5d92c8c71a4b411921cb255abe60e3ec8ec1c699117dd148391d41d6a23b0769883b8483c1466c45f6b91f6ab9f83ee232d0ea7cc851d1732514b5a865d2d9232df655c9c304a35c8c928e1a324fb71957171461874b6488c9eaa95a9571ba79fc72866d05119c8c1294a30e13d4e679a64728a2972cb80becf2111245963850560a5424596a52022a60a19cf9328e6991118e87cc6d0d2e44c9cc3eaa60a05da0ae5f6a3419110b94f44ab36223360a4ddf2f31c27ca22e510a3061a2228510ac15c8445532321a2a6233751c756a1118ea8c2a5862556a414ca7cc6c4a932812124c91d212f951c3452870a127112254c4461a12854a8428f2c34c888bed46e36490d33466be44ccce1199999ed71d46c808404d2858eb04444f96690152b2c2985485342d062282a2e19a8ec44f95abcd571f))
(br 85
(br 101
(k 8 13 0x60c45173e441511354f9142449831d9988eb062f4f14f5180f384b551260d3e4e7f22228cf38b9117d82993c88a3acd1f6a0c5e0211d27a0ca38ccfc7ca3a4447ca23090f984b2484c0428d6a1416aa2289296131da982224f4ec742aa858e99af920219e3ac1032a96020b22248aa58e9cc1431d6094a14122c7512a399884909274a38ea2488941213558eb0447612a50858e91d84be5c6334c129427682468b52825ab063a66c442a3339394a47499c9d83051058e90566be5e71f262435824c4888e37ea24c120a528a5809057991682404f3106465e6b54688bbcca31fae329a7ea9424e9bc65e645d274ddc6c18e91f40452e3e8eb8df2ff)
(k 9 18 0xf935424a80b4c92a033329b04428858cbcc18319799461466f929113fc21ee175bcc86b056a0db190ff1d67fc65e6850c12d6663f45aa4b0f6991d494988b57fc65e6674dcdc405826a8aa90f8dbe4d513387884a349d80b04a60a69d182428eb3047cd3d532996c336b61127595b7cc94a673101758cd215f252a2de60eb1d272c910a56dd64749d6094b01105354508eb1d609d652892c75f2f35187c9aa6099ca0a1e809016a92540582530a624a8094d83230da4e9333090f3e56a2987cad50a3acf91f2b510175901446b7251114168240460c151146941415aa404a53063a2a48ed6df33333bcd364247ca3aa0d6c21292e0e3a7c8829e6834b54c0f31d09b8ec8d53278e757109a999c7c96b1b0ce8d91d0cf09a9b545493a285824fd4f16d8e9aa4e5f2a0d6e4a8b9050cd21c44494cef95abcc2d47a3089d1bc612c92524b1d3cd39228a08d549511aa89a52c7552a341c7c9188929429c8dfa50432682891019288d23f419ca954620c3987e2a47329884a231f51a2487a1245e02a56abec0cf3732492d55f2474851fe5309bbfdf2677e898c3c549f25311f7c99daa13a46c45093f4848425aa9d236626d098b549e1ff05354fd548713fa24848fd4148b95245c649ea63092ea9447484c9e9e2671d4163ef97988f9fca69faff1c2354891dcc2a526e4ddfe495552963ef95184ec444453b1d246939274766efd10d4e90a43d1d1c4b930ccca784ed550d8f8d587c9488886a328d7f87fc65418e94b1711f41892941b5c7cff8e92748c235ff19798388a74b2929ea6a8587c2582e3))
(br 81
(br 127
(k 8 12 0x4152d105182d399c05190838c91980d0c1825ac761a0889826199c76021f479ad6321aa6111193ad416a3ec44fd8caa507370c150992394c95a8eb3e4c1378c1284c9192b59b860a34a107cc44c18ead46a9d67c91d185826f4d931294989d67c84530ad42694aa941c7c415124654a504c94747aa0a889928ea24f95a886ad480c147e8a18e86f46c6582cb172304de29a88c9c82a32a941911182304c23ec7460c666ee3)
(br 143
(k 8 15 0x21539444419cc41a749c8b923aa98888ec254a10d13771c748ac11c6444be83af51b1926a41c5caa44690991a6ec18e847583016a909183377ca84889ca444f97985f22488a7460a0e1062faa622b907cc44c19bc363ab50a5304ca6a92d20e60d75722bab979883a9a6acb4282b9a68b938e4a2e582305ab5d8e811512b9077309a24ca9411572848999dc3b9163ac13986f20c13a5cd0491a693760a4a6ac744dcb93b9374d906f3938f328441d726a9bc3563a2e4fa8354c141dc88c9c855a8849d68e9dd7a35441b8d52c91054466e24a7b2953a295c6404bd203052029cc457212264c1511405aafb)
(k 9 16 0x9bc7441a6f2120f2d0b2798e39b85941c6c1e7373291d718f313b839334dde634d4b1d5c92110669a6f1d6ad742360e554d16086522e8eb8cd5528fb10d45c8a6ab4c8e90d6a97a911c2474eaa10c2a55cce4344b59b9077d89ba1ac10b630914bd328c9719aa525211230d069a94c241cfa5923a419054450d14b1d2d90d489143c91d52af573270d57d90d222485c2b92424dcb98c8d38eaf60e8510620d07222fb5c8fb6a83ec14c971aa488a323f63a41d19476ba41cfb938f326e724284465a24a8886180cde3a5ea6c47632cb11d5a82f6ba792d60a3cc216171d69c1c42905404e53e84960a88aa43a94b39969055ebed724dccb12284a4a414f54062e88bedab3f11960888a72b97d8c17190b15311222328fd444a3233acf924eaa8837290d11b1921b059cb066e0c9829f3211cb251c239945328e55cc643e4e592cec9c8e64e8e55cc8c415722e4be34471af4a921a5eae6721c45f64c9e0e20a8ebd430953010bd5cc642e632aea4a308d554a0c30572cb101445395cbec2f4be49d82134799ca8ec95014e8e113996c4490a322a741939013ce4b0524a7082faa56a2165f6988cd74add049dc960b1d5cc1e7e0d54464e1aa919cae4889aaa923a4e89d24e8eb8d7a5492120a5ec653b12279c9c8e97a9d8a0c74f3939e470a2240492bce0a1525116a69a0a85a765f8ecfd73072025155d354e38e8e647486b4c8ea2f0511b199c90d21a9b1e62e63b0738e4ec1a79bc4064630527658c91529ca37051935f7189cc146489cc75258290d96cec4290510b1d5ccfc5a8b564d7c3264e14192a3b3ba784b5194163ab99f9bc5cc8c42a1a4e51d5cb4e0e272892940ca892967264c9c4e64292a4e4fe224967707088995415cc8df67f)))
(k 9 13 0x11926e7fc1411b4118242c7445c463241c445214494a671094953333b060ab904c93d0622282ae41831f828cd88cdc30632ff79ad426423aff8c90f4951d83b054a47441d829d0a7c1e3b0d1378e86091d42cde2279bfd6a3cc992748c8851ec7c8f70188bfc828f34760e88b55524dc8ec1c4047dcfe2227f1108097e9e87a7f1d83a142030d88925234236730d8285ae1a8094c80bcc405e63fccf371392161e1026f184599fc1e3ac1042c760214d371ff43869f624b013cc14e7e42c760ed55cb4c1fc6732c88a4648cfb34c32c3e0e85047d130565a741231d32c8ea1425a91828912163ad583a857210d0b987a153711192728c97d8e58690f13a86b964a19220dcb1f8da642149d26e3a0c21e99a99132435364352a8587887c349d64c1c869054457232486b95321d4428279d64b1d508508ff270a13da0e4f4eb2d6a20c80a1f3738c20a7cb25c71b1a22e45a933374d84e8734ca0e3e0f69d2e5f647c991f253cf698b25c71129e25a92a2291a75f643ca171bf44166e13d7c8c98891b1ce0a838f90f2848891f445f2c97188bbf48f92547e7f0523e34cc923e92a5a839fc45f6d5136354be20442a74b920a88a3ad5878415730f5a8b910a810ba3aa022e4e3051fa26e858ebe44893705f9fb4e3a504f94761ed55085088535a023888ccf52d4ac3c808fb3892b1f11d4090571856e3aa1255aa5f6484293738a0442a7443e2282ae482a223e51187896a430525b116485c9059bdc49b8c99fd6e3ad537c1d52c3))))
(br 85
(br 101
(k 8 13 0x7e9aa8919223e95945f2a112b43c505832f1b8893048a9d26444982235f207e9454244be612202c1202f94c8224799c6c14ec2418277468c14e8475c75944ad482a7a8687780a64d2ff1412aa7ecc4504fb426767e9cd1259bd447512474d5508c122260ad51ab911a24e958dc82a22fb59895a65f2cd0819c72f88a0a3cce341481a09096a92f106265c6415113f5e7410d240c74474f3a0b55123950113283232848692063af30998885aa74818eb8d8240531494a0cbc8ea1a669252650939cac3363e95bcc8fc0c828424db1fa0b8df29b)
(br 125
(k 8 11 0x4054a91d04669c248d3646933112465994a48ea632452a4699136598835299e82fd14a294e1ab8e11c73b085a0a6c2cce3a0c9ccec1088a1ab910392a3e326470923e91bd6ae26c93b0480a94ced51c60e2993f4d544880a6480b554a26c38bf484a02992223261280b564624f23172465c2e32b26a8b9426027360839a74429829b59cbc7e92f709723d4a0b84b944883404b92724165672b85822248c927929dc236422468f9cc22c9ca9a0a0c3b87353d3b32c054aa3)
(k 9 16 0xff1e651a94cd0b9495126110a3e64a324f9274a50e6a37e92514b017992511ab914a3cd1b0160c2434d8249c8551ad47a8e2928f5384ff14b978f3a787ecbce67fa9602990ce14a677e85299d82182612d47a9c252a6636212a5172708e160892c254b4f14a7c8f97ebfd4614a384cd14b336124ca96034f14a2124ca9602ff79a0c295e642479896a9602993983e656a33ce4e132a319a5290540532f37f94b1925e909406826989979d6dd6099399ff5716a3e4f51f2e13ac7ca82a54cc6c4250119341222ff1d6f5348eb3982ec74d55c851174a922c466424552a8c28269282f97582a8d34f203411f325708469b4eb2825a93d4cbe59a45c4b6027ca654af341c7c4c91f6a89f9f2919d680c24b521280b548091f406464351f0b32569b049292340e02999792b40c2648595b4cce09aeb3044665f0110a60899212d380cac4053a608a527485202d5928709f2853056a415331f79a6c3f4c11e63846960c241832770ad53a4048fc9425ea09864afd2321d4698483a90d34c456a85101978ce144809a612144869a56ac14daccb3a9e3348ba948e2d5664bd1712f8bc9c5a92b296a0cc532ff3b886b04b510f98a1a994d8c13cc79932609124b334848a9215e64750913a8eb8481609096a9329ba4888a64c1212d50e126df26099c7c9822232770881c251752a8c4148ba5709a79099388892d87d3c84c9dc249d9a4d88ed3c88a328ed6c429334b7fbcd062125a932ff0f35a8969279ebce123e532e11fa22de64cb34e222499088acd3a4cb3470830c25aa144e11854660887d0532a51326a91f3392320a88c7de64444ccc4e10d55ec74b19c28cbce5e9b92852a8c8493d23622495172d5098eb0488a0a48c46c3d1d84b5572e3)))
(br 89
(k 8 13 0x3aa0acb1051d5fa9b0f9384cb3aa543956a12311385f610f82b2cd29d22e7d9863d4c3718731ea75a15463ec8bbace10e70930c434738487338dc246ce32230d619ed2ac90eb2e50930d413852a30c910d30f4e884a559234511097c2497b45370d107495d69d20e4e480a1546b969af48e9fa1f6fd648911e665b3475b4c619c2b54e870986c91059399a7918649dc21e71166ad52a3f4b91e6609e468b4d36810e1415f6808d3928913250110f24efb4ea36677e90f1a2404d14ea0c71b25e60fa68a32831395c8ea808e11723f68b4141bec71b2464a3a9cb4d46a5)
(br 81
(k 9 15 0x991c6a540ca1132b50bd8c939829960fa4b1ccf3395c68d0e14260e449d638d4ac90e5719962648d509071433909b8fa0e425c6f3828385c6f311138606e55a8a52125ac1c61b2c1edea2f5c252b8d935f21a414c94e9720e24ab847d0c970af41f632c12e5c63d4b911f61be41cc7d46b0596132b520e41e7643507938ff9584aa027b13af93063f054d9bc9e8fa4e9fa86a5a3e4a91aa3f4e6c1828e121270c6438dc2224f97fad51a3e4f538475aa5921fe2a4d1958d171854c04c18fc14609a20e709344a99593923e731faa9a09ff1952a0c8ca0209b80a744197ab99583994a294eb3b8bd4da742863a415e61eaa94189b3d60264b544060a5297ab98f892c6c7a9c23254a4da745eae60f230c320e3e839361e71f7f90120daa11d4da944760e41e02bd5c8c3046af5d64d9870d1114063ed511d4463e13b075e830c154ab99c886a332f48c5ccac9f85eae646355454fd3975c7c869730742b4c4be1a6a83564e40480a34a0b54e6c184871a1ac9246d57a83d88360a748393960b8dc22229d29b0d222d56185122572272b91215c9d468a42709094151a2e4929fae324a7e9cd392a6826aa0c90b244e94d4b5726ac054afb)
(k 8 12 0x54c6c38a369d41a641929921ed55286aa22c91aa7e84ea64fd8da0d52e30649ca87a656a3e51911f7c8df0520a396224c4f987ad447cf638df2c954b2c19b251bd024c871c3c37c15723cc66a1a72a1ee35a83f63232e0aff13265882b2c9941b8c7a8831231d8f891c1491a77117db54415962464369afb6aae4405f6338ff38d3223f016aa943d81f4de8794488a0a6907cd3662756590d13148e1ee34cad5861823ccfd212c1a29191e71f7f91d3cdaaa50ea213075e9054744760aa56084094a511030522275a46839d48fa024860ebd6aae5a69b))))))
(br 127
(br 71
(br 85
(br 139
(k 9 15 0xba40ae440b344c5151e72d5e91b17a9e86196bcca8bf5922a32d1d620ce33f9465dcf60a46c96a1ac1146758a31fe9642ba66a2a4888e39f9b48ca0a8914607f79c0d0f3f6323f65aa521a96b04ebb2852cac749e62a488b35c70f1d24adc68d9fc6091220d013254aa308abcc455e671c44fd368f346c89bf51260aec3ce3e74bae826908fa02f33f47aaa4809ea71a162a1a27f038a9a872e5e67eaec648b929a8d1212d799fa46dd27f0a5ba4a630a8d4a46c499094b63ee9758a09375050a691d68197644919429d42ee0a8c97250475c650a811373b94b40cd1184ea40a95831d1e642901202c13a4f319a454c142b8e1e4548aa1487a3a4ddcac18185299ae31e6224a574c0c294b995c6cfe1ea3a63e304957194c449e64b53f30452a55c661518969128a84c5c6449a5cb111150f5a0a224397331368b91a28744bcc404d21a5c6c15d83a63a4752d2831579c7dd68d)
(br 67
(k 8 14 0x85224a918275a041462a38cbb34cda4491f608e947dd669069cf4cd889faf92261b4c18889e9fa66cde8244c748f3224c15d8e975947378e842953110d3899c6fd7c889c448fa26225c7411113062614b01798f3202c175840b0487a24a9749c71d113728a7c05e674888aeca3305c68d0a38f9c634e26304fd10d8ea02a39bbe4c3330bb4a91260871bccc13a51a3f45dba63a3e4eb3a451b8c20dd6324a1c75471fabc2419ca9718e9305d63f480b04a96987ecf471c4444c74f90eb79a3576d1)
(k 9 15 0x304234f999b9423ae930666305a2eb0858e911305f24c879aa5a2d30d20aa3ccdb41378fd47d155048d4c8f311d799543f51134b4c75b05a2bb0bb89915304f93ae3e1529328c42bac54902bb9b8369d6609a47ebe4349923063a325f31f0da759823acc18e8fd305f337136a1a56305c61825293d7cc4c75a3a649f31f12d504c934b8eae415115044295252c74609d6529368d152429fa60be66e61998e9404e51caf538417e2a60c3438e1e47d13968d32eceb9b860b848aa0286cd44054a4358305bb92b3d452cf4fd14a75b36826922a758e160a348992127b1338cf5a0a1e2a4c19bbe5324347ca3a14af964c7c609153051a7cb8c2ee620bb014348db851f8a8e13a54a384e360d1e124743061ee347c5e90f4654a132cd296822963a1c7631c48a94af53493129471b051b4711d4687cc0ceb6687e9e6694755234c1268d8ebac4351b0360860ba49fbcc454d28e91aeb5dcdda2671d655d46698a31a63e5475714a0eac1182a58e8e33a460c055732443d8337348c910d60cddf2619985ca247099a8fc54254b923a66c0546a517280b04658cb749c61d67cc744ab263f57848e309b0d0eb86c04206e16088d11b0d21acd7590f404d3335f27914a1c487b2c609d6728eb86c04d211565a02693351a43cd37c9fd3221ef91e67cb4c3cd9a8ebac1034cd1a7113375cde3a0e999cde1e26ed311aeb80b044750f3892f809fda277)))
(br 93
(k 9 14 0xbd0e3338e343870b062e304258ae1827d27bae6e1e65ec0479a560e8d09bbad071113846122e99d466e893051a5e8eb3046186946c1d2b0510e4dcea4493741d1720f0930d1a1c71510184c1d7a22e1d48d83c24c34ab24264d17493f4b5c6444810eb8bb54bd8c9172649ab4411975913379f89bbcce923295bacaa1b43f63a545aa89339be0a23e3e5ea71a1c839d7171e63cc88b8d073387b3ac9892d88c1dca7d0a33ce7e3d4a0be4ce1e71f22313729bc41dca355ea3d496c1de6395c6996487d043cf5f2506226f22a7a92f7ca651f1ea3d5193448ca25e73717a214f3438f622296b944867af94c9a30769aa47c9c65347abe47cbf58646ce368827f413793246487a7f1d68bcc504de68932fd0d146932c19b8e112d3da62f5081266823d884b344051936ae51a2063af3112fd11ac18b8c92045ca342e4c93a8f945d1a0eac90753cce630a352b090812366e2352ad108d28a969d43250575a542365a6d238eb9b88d25a9b9d494a7e1467af969b0c618e5898969cd2a44c42c899e68d96a54b6242859ccc33ce6e1cb4d2427ccf4fd1ca4acb44f5f2c369a660ea1)
(k 9 14 0x2270f115839a2bd182182610cf153792108579a1d0784ae47a8c9404113570f989a1e6647e82e5889aa0998f99c8ca0287044c44fa4c91d68cdde627f111e6d5080c7e9e7d26e8987b3e6029983aa43ba0611733a361e0a5829430322e295d214a6714a5b79c3d721266720a38d1b649f43e61e991923cc294b6e387919414749c70f20a6781c5d52cb10f101839cad31d68790769a7441da609186b55d6a15c87f26eeb0e98299c1231975a0c48a84524f98d83fc7d3741dd6c926e324ce4ddd671c3c3f4d57c9132753708ad1e26677a89183b4d4ac320e759aa708d520272a35826695223a908f9306666f1c23adaa46c5c75b0e6e474e10eb8bb5475b0c4744ab8c4766eeb0eae16089b944428f2e15ea345488ba13035e8a923470af62a75854c5d0952a0e32224c12948d17a21d06469f44557a5091512a759c2c146895bac34952a541c5c529823062e454a51d2c12d8bd41c2471854a569375890a2a93126a92f60e23533075ab9dc3851a95609bc2562567f0737899a06e9202eb9bb0e0a20283be4a5a2b370386963f51d42c1ca51c24b55f71c562e2948fc54428e14a92d80c1e12bd14a3ad0b2ae475d71f1f33337aa5920f980a1a1f4c37ad0c18284c54a9338eb304ef1f1e6475f2475153d45ea222963a469aa296831f2226a8f35297b193e83bd2c850bd33c55873720a484e58e95240480a42e55e8e53cc728e5859f2872948d172175526fa08f91291cb1d3a94ab90b9405cabd848f91728093c5ea151561c1da6a3)))
(br 93
(k 9 15 0xfd1ead514a4c9a2216995aba43951280a327a9153adaa3d5fa1d6b574a8c3e5323ac7b748676a852c24b5095648893e56a998d8d51d2a50d5648893a4335127cc6d6a99a98e53e4648897cc4496a6221b19759f2d51d6449535aba5471f16a3da2234cab1edfa1f49912a4cad6361a2ab1414cad5e63cc4c8a7cb5e6c91aad318246cf96a94134dfa7488ba35e6a50de3ce2e3cda2ab358112989f2671ed521f54afd3542247b5a9a2e91f2394f98892d749fa5047cad5358da6507131461e6a528c3cdaa996487c95b52cf9a0a12a56984334c42a4c24e96bcd13a09f2992960e54c511a5c766ea35a8f30f3528f34cb24729f24fc4c9a327798f352b4cd7071073048917e6e1133b2232741899a6e890911c27d264899bc549bc1e0a132379159b9c484a2e4c909265aa83648a68993f4d58ac14519ab191f23e932c9549170e935507091d2609aa4748cb548d79c3c23546425333d933052124c87b799154b44ac25aac952833bf452ba41a26b1c51ac1115a08c18e87130460912610714490947582d146bcc0be61999113062e2948d18298a2e3f64e8984a8d56e3)
(br 81
(br 125
(k 8 13 0x1214cd270cd96a663d47ac150d4664eb90c93964224305079469ab194364e8907297cba7090b17552445192436d2228cae56a26a9ec2517444234e93564f191cb2144cfc47e8246a164048ca028d7993348448c9dd26aa944643ce83054364e0bd5ca4454bce5a4f5379092d10a0e34d2f45eae6972172c1c90922808b5798b58892140511468914461608d41974888a920cb979a24cba082250d48b8dab150d5445064448ac7d2748592485ca2671548602f9)
(br 113
(k 8 11 0x22b052128bcb4306428acdc9688d8a9f24c51522a66d0498a2a8d3e612ab2423050710623b07829f68222b0532532435312cf1942c455aa5591d60c7c509930784d2c0fb376088895341425064249bb0542183191e63063b410a5a08f3469f20a1235827cd0e3b095589da87172647cc2593271376094d1e64766f15828c109d3f51272d042128a915e6455ca8d3e4185124552d38888a24a50c293b05724555d1f2609bc5054a7c91216582619bc755611d3e556710893562a7ccdd9333)
(k 9 15 0x3e4eb40444ba4939174494a7ca2af526252a2a9f9d7190fda58e975d1c265a63ae323d5193a56b0b1d279837bcd821ab311aa7991d729f2c15099226ef932416d8e9f2c1a5b956a3240eb33749e63cc84d0dd71d19280be5562d4184a15ac6408ab58d82748ab593a24799d2a51e6a59092d4a0aa63616ae993cc449cb5799cb15161394c9554aac456af9074d055623ae9356323e48cbcce95abad071f12d4647a9d3274188ec34f5405a6182e53a5192769f860b4e6701a7864a6493a2a2d5f27588d0f34eae501609bca0932848eb45475ba493c456a838f90b1a68c8d3609f486a161e672b063e991124054a8a8c97c90160ccc8ea3207d2a512e521af9888f329609f4b86b9582b59ba6c8484860305325322e63248fb9460c75271f2729533fa5ad41f60a648991dc5350c04508e1474f329670b956ab92d854ad4277278fb248296a608c13b905324b5299c48289b9da6214d469098ea834b4ed0b96c047091950490b9493a9609b27952e59fc756a1a44f52d306971d12750a774182ae4de2231d3943eaa44fde6c1242729f2296a1b24e53b91d54ad42d696a78a79f4b59f83e96b1da1872ad47cb04ee1825ac750b3e4a67129e0bebd2a6621534f96c045aa02424a0c9de605f98a5abd72ae5a634c7ca642869634ccd2863b17242939f250d050b25a3ae3a6487cd2d0b72ad442da642e7e10b699f6820eb69942938b89342d32297471e650e3a935a97ca78eb16b4ba384ca8472ad6169b9bc1c3256a16b1d0b2c94488eaad4a2d52711d55a2455a948e96a24f354751a46d2782b05d20eb0522ea1212ab3050b708ab212c90aac7d0647d07183378e90d2371f64ad5f2cb)))
(br 85
(k 9 19 0xfd09b889112e8e2137114051942bcce932c7488db2cdb3124e3f44ec467e197113a662891e674bac86a026589bc3dc6c120a5289d709153ac19a812562a449d70513ae1294ba46d962243ce2a44a04a57e8893ac43e7a1c689c3dfaa57491325a7eb8c8a9fa4dccb44cb98289d70bcce5608a90da66a549d16a549124f52a3ad3a5d07f71871a54cefd11275ba4889fa8db2c4d879a3665cf4fd8a9d685113968f37e8cb44d3ac134d04719d62d5111121cceb47c224fee3a697444cd1548eb509c47189b75a15e626ef50be1854a45d334488968c4c4e90a3fb8dfa0e63fa2444e1e398d154a944193350d36eb748f338d1b658399e6eb1128b96a68c4c465e6cb1e63cd1387901698f3266698d14cde73710d9390130d0dd69b1a296a820fef310a4e99e1ee360c7438e2a8d88cad48aa32e10b58a88abee7f1110111275b44519aa3a38cfb3869a0fe1ea84b8cdb311f68f9c7151133fa24eba085ae827d9c7151f73f0fe898897444cfb38cf225a9ac151d4248fc456a7110f38e2a75a15e626e71a2699c3c43d6a44984732149b9013cd1d8fbadd23cc4196b1b658809d2405d7333cc3ce02d30eb40666345e71f1e6cb0d38b89aa3a711e6891a69b5a9a3132126886713744cce612669394c86833a763ad187b8d828d21e44da68d813685999a31338dfa4dd0f03099e670126680c7c34d365a8d343da31338d822d596f9)
(k 8 14 0x7d9cd1b0a13fae43ede6112f3398838dad43cd6a1ca8ead4465297da121527cc756a8511372890a5aa980a642a63209e30ad4a98e91507d8aaa532465154748ca2a8eae48aa328ead50af311909ea14db0713783a26e521a4760e21626f95a85aa8307202455f65060ef322680a667dbe553113f4212f30fe42bed7241d13226992223ce2afb54b549ba1e808a193783888a0eb589c75017c91126e5cc74504b52fc543454a5cc650179b05a69b)))))
(br 105
(br 97
(k 7 11 0x4fcdf050869d652a120242a749ca2a8f8913249eca51d84a943a9921d4c923a9b9b88b8991d28ca52524a68e416724863a750818e93982c05720dac90eb1d06d3aca576f523a4683aca4da1d546146751fa8ea7a9152ba40c2a33a8610c2a33399213d90a3b434041dcea851430bb3dafc2576f9)
(k 9 16 0x7d908da7488d7c99c496a6bd1ea8eab63d42b9271d9b8bd898f9476023a4f923ae520a7ca3b01a788ebac455052731d75d6d3720a7c9d31310e475026488b3957b01a087a9f33711f3d9f30117a35c4d3223b03324416021847d64bac3090532602325013e48fc4662202691f5111863af317a23250a1c43b24bd8eb964aa903ac860a7a9d240d0f455e6729053a494a0af53948fbcc3a91f79a948f9cabd4589093b0509d548a5368851d46d5ebcce5928439e6d51293ccdaa510e3a9e68d2f612b90911d54a8483ea1268a3484a4268a963a1a28726c3ac25f20eb29043b451a4252552856d1f84d74eb1d24b05758494d18ebac3d60a7c83ed3c2eb440d2e59fc963a870eb042bae4b1d37b2429e68a4af33ea95524151d11d348e52ed043ae0a0a2e58e9f4888758ec244151d1d5d279892a125172a1c3a9ea1d5d679a957207d1be9eb92824464b1d4248a892a83155c817d4f5c9366f22a7d3463a25e8505197c5612f35ea8c8899209d4d9726f1f5095e897c253244c89a644de3ad111d529330974890a65090c92467a30d0435612b912d4c8813463a09939cb53982c05ea47c3a9096495c4249964b543e82a593252bc143a992212a53f92b3944252a92b263f2f0de84937405a21523fcfd1f92c746489932492344ea47501132e512f504fac992c2dd643cc913280a4a9b0872964a68c748da42f5087a6c92a14fa13b0b3789b1ca7ec2d331311221d2a1854a4f533097cacc10ef98482272f748a0a5efd7cc24949f23e602f54c87b102e90e93ccfa3cda2871d27ca8221d0b13105749053543dc75e6b90c93e9a24cbd5523cc44ca24ac952535b49be491040c75e6b9129648b9469014cbd542bb))
(br 100
(k 9 13 0x731f30f0734566e24d6187a3e848de2026d2553a42bac47d52428e33987ca94951ea70c04fe394395159885b8993d4b4851fe12f327a98872cc513a098684be61e24249602a51aa8aa544052a8502bc24c34a90b9ba4437a7a1be3a1f53d47636505251315064b1d72aa5d6b31f23e54a46e3a7094b7588eaa47c952a530848b9479a94e11014dd52f52424a89bc7552eb8b9014944ddca4fdf31d0bd799cae107ea5b4f54bd496a3a1378eb9552eb37886a547e9e6bd8489092a4866eeb27e8dbe586a30729f5d624416cfa7117a698482447d969caf30bd27a911f5e7093d4354fa16c61969caeb4c880bd48bbac0eb0d2f5224051a3e494bad2b090405159ba55d67cb0d46394728e54283ecb5e71307d4cbd44c87d475caeb54898a3b2d13792a3ae5132f52447c9d61d546718f9899013b8f33e44a4f6eb2452b090eb0daf5968f58d921434f91dc759f29584b0d42bb)
(br 80
(k 8 12 0x7a9cab91729bc747a875475d7053e4869cae11378e9013cc75079975521d5831d829c20c1929a3377ca1c3962e849a29ba02384cd4aa342028b1f3378d9378183ac14e1519092031f20a9c922416026f1164892b13982a441853937c057337758f924447dd67ca2c4365270a0a49ae61ec311f8285d06d2ebd468bcc84986f9498799d7253443acb943e3a7cc2487a6e3f4f5948eb3d60a43df2c33a9052968bc74d1105759051ca45c75e6b923a829a27183dc15e6cd113879d6475f2c3409050dab912ad11727c8f32e6830911d21e9fc15097595f4143690b377ab0d1a11a89889c2c8d9bbd43965a42e1a4251aeb1017aa0a9b8809fa7ccc47ea827cc261ec310f4de5230c8d82b3532bb)
(k 9 16 0x2948e976475d23ace11c309729e62ece93cc60b9470af49a3a4e51c2f34a8e91ca3463a5dbac7297a68bce6e2ecc123a84af484860c7541688de30c8eb466eeb212e580a8c2129319a0d266c94d175a04c30b943925344c33a9024ec74759e63acf34ab54282b9425e6bd098c4d12424cd30d3a4abe48a8912d84f18515759411c6c31d6d53e4e61aa86bac4be5a86c25769959852bacbb46c3c879d643c43ccd37bad3a1d26743ceb5281c27aa64e74b0f524ae180c7c24c873e9a21cd3238d86172a9334504a93a5726696c719ccdf0f049d2e4a095a5a4cfa6191542d3209933ce449a7473334505e61734180aa4deeb598b916668a1cc32f423aeb8b879c74f5335a2236e93ad868d07ec7521a783a65b1d3d63e2723ce5acd21a90bd4e11724b602242f53a62e5352d6885f2e501a0c76de1529342c90d3c9b92a1868e91b379088b11ac19cdbdd630d1d3d4f909d235824e61a24b014e446b052a40552ebab88d24490ae4708c1235d661a54749e6bd0f32e8f523aeb4997aa99f9bd463ad1f3cc496d299172255d62427d1ead14397a254bd61a8c79986668d103568c05ea4353722e9575a357705))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [98] [86, 83] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3) h3 h15
