import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1.H4.R1.H3`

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

def rootR112 : Nat := 0x11000000000000000000000000000
def rootB112 : Nat := 0x200000000000000000000000082e820800000000000000000000000

lemma r_bits112 : ∀ x : Fin 218, Bit rootR112 x.val → x.val = 108 ∨ x.val = 112 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits112 : ∀ x : Fin 218, Bit rootB112 x.val → (108 < x.val ∧ x.val < 112) ∨ x.val = 217 ∨ x.val ∈ ([101, 113, 107, 119, 95] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed112 : ClosedState 218 (rootR112, rootB112) :=
(br 125
(br 103
(br 86
(br 89
(br 123
(br 146
(k 7 13 0x2a4ee24cfe9b12f90a6aaf19a8715e26b55297194883d93d420f6955a93f52cca12a7b54ca4466529087b2be2e0a976a84b59ac6c0ba529b4950f7350ca7f22625ad4c222e652d59a0f6b51263d8d26554a3c3083da559a19c3dcfc19d9b3548890a6a186ba66a6c2c67f133faac27e6e85955978a2b4ca2a8ea5962658b8b14bc589952313394a367b202669334bcb148aae6a73)
(br 102
(k 7 11 0x2471b23623c73a2c5d091062c8454be7a5a859aa92f4a819d1785a568b192464f62efd25a164612454a19232cf52a2548f5a89d244308d238d7434a7e8ba568b1122e0f6c98da122ac586268b8c92d6367b4be2246c1ee2644e37534bc41ac63335)
(br 122
(k 5 7 0x11723285a2e4860e8325290a2e272758ca549a8a126a9114291a161321ed43539aa767313)
(k 7 11 0x11144c1d51e405326111b4990e2229947aa4256362562e899392733d0b58da5e2d67b0344e4224697a7f5529625f5551606650c21c46113a6981895a5952b588813d3a39cd4b512baea429aa0d1310646c9d3aa5632ed2461d49112a9d0caa988819467858f71148e264b44ace54514a4acf62e5544f9ce99a5f1127a80c5c3989bb267a2a6631b15619d1b12257a995159c4e9d4f611e23ce75558c4e6afd))))
(br 87
(br 102
(k 7 11 0x12b171074452a25682295255152d24b0910e49a2efd32cdc1cd4a2a6a0b244266aa1438349f33745d260d2b510e654ac6c3a8751bce22367ccdc32c5d261ec26a719f8ca8750883890d5519ab9bc4990e349952b0d26a45d2612a37cfc21a6f83d54ea9d)
(br 74
(k 7 12 0x1250b592c4421e5f191f30715583a5f0d092c5c246737ac1e82276322744bd0728b57439cd6a26f25328654bc4beab571a637a320c254d54cb0786c844e8a98686f1075706f8bd045062ed339897c35171674cceaa932bf48c8fd494f9a087f1bca99cda65442a61a752caa9a83253289321d6b1b)
(k 7 10 0x929dc529fc4e9227b08924c8313277ab892a24939b8753d4a29f22265f258381c4f641a749926e1962e2d46583a4cbb210a9c7c92cbe424bd07243411099a92f41e42659b8a52449ca84529cc5d94b9aa42659489bbb476c84f90e22eca9246739bcd49ca965491f23f57283379aa427cc96360ea50d7432932bb1423aaa61a87)))
(br 105
(br 74
(k 7 10 0x10d16739885a36484fda99ccd58f86ac0c92c6e8e670374e8e62748daae73378929fa73434d5338fd4e4929fa869aa611ab0307b239ccff171036a9217a84f4e7177e81cc9b3a96359256999bc54b261b07)
(k 7 13 0x2448f2767f122479cc26e0e264ac91196a7e6e085d5c55d771741d3739a643f87b41a741ce4a12f39c960e4be6e8f2ec849f87a88f46e6a6713d1333533b568e0ea8f0ea779b86713a7b0ff2f12d4492d4eb543d89d3f9aa418bc4c20d4a237372c3179a88301b6133741d367f2ba4251b45d199aa464a1139a9fc838da1ce6a83425aa26e9b0ea9aa761ab1))
(br 93
(br 67
(br 141
(k 7 10 0x21a92d1c9f925a3b54133353e5ab6d1627c9034348ccd4f96ad5c4fd215289944c7ecde6a3b48c9db353e411924d7ceb21929353e5ab412427c886d146a92735388931da86d1e2628297a13354844cc366e3e53f283371f276d1e4a651265486d0e35719532b5)
(k 7 9 0x2328f91196b548fa520cb4f125195335786880a4a2d46589cfca08f94d5331f6a99c8689119cca354655acbc1b63e1970e08319607473390b4bd1f40c33c84858b597cb6ae1aa85d5c2a4aa494db411aa1b64a652d67e8f))
(br 88
(k 6 10 0x434990ac8ef0d978fd355254363646d472128dcdcfe9b125329258da44a39353f43a92d32c366e01ce4a6aa0e5a5d0e66f0e648cd62e8f)
(k 7 9 0x1fc8f132489cc0e6839696a1fc734bc39c94ca26c9f210ee0f935526778d8194ae7551c7ea7e264a09d65b1747852a241968e8f1aa51d1e992363491b7c82d4658dd1daa9333c4c25b373f89ba26652d4834788d9356aa248da454a46c8d9a48dbe43b91b0e246e2667a384d4ef1b9bb5526cd)))
(br 129
(br 67
(k 7 9 0x47d2f11f48c80cbce7451072a865338917a851324657eca49e891388a3c652a4f6022529ab243f922657e907142911358992aa90e6b576c6c1d4955492f41cff0d23e97935132735a833cd433c450d5493520f294bcfed5)
(br 137
(k 7 11 0x11b2c28dcd4ed25ef5434479523d53d5541c52b194e832943290a15594b353fb544a65e4a5392524d52947b549a9ea86a664ccbc1ab199a9da86c6e8e7707e9566a7a96a19e521fc505fa4bdea674e93f2749a9fc9493f5767a1ee6a676ac5c9788f13a4f1194e99daae7)
(br 74
(k 7 12 0x11e4707b39858c6c6e7f0a09626a9f31b21a4a50d2a93b3b3f87b0fd3d65286d4437a7455d2398a7b1b21a27632d539c1c4eb9c2ae5e1336ad9c3d9572fbb91720e8f91fa89f33d24767b188dbf41a5194ebd50d032cf62286a32d5a79214a490a32f522efd06f83a5f0d111434ca8cb56761d47b24c34a0c1a68a8687b8d8a0c8c8ccd5aa6f23e8c90d4668eab1568d92f86b259a67)
(k 7 11 0x1fc1fc8f86c048b8aaa74b53884ec5c86c1d072111e22f3505d83bd411e738cb55063d5223548b90d3560e833fac43551b3b82ab07354fe9d244349f219daa933891f1236a8d58f99c2748f86919445ab074189ea94b52368fa5e8bd14295124991747b5602cd))))
(br 141
(br 57
(br 102
(k 6 10 0xf91932f1f2122ab2d66a194b53250197d5c84843b563221c8f8690d7cd1c10e6586843d04b148cab9a9f3371f30712212a92994b53251f17)
(k 7 14 0x404b113d769fa194a0b24b592a545887144c7ecdd0e254a38892a4912c4ab9bc4ea24dc9526f133a83562658d1d3745e4b3515712b1706932a83377691792c844d93e162653252a1d53a0ca950cb2f12ad522e839ed530d28e4a8956a89592825b4732c944ab540d2952269992ad4ba297370871bcb589d1e6af9))
(br 63
(k 7 11 0x494f9296326729520e2862eb124258830952ed3f50d4ad3c4dc48e6e1960f2558864cdc3f52932993074aa6c9ea4a7e9da23292d1d379a92d9093526e51e0f254b5f21f307142d59c83a924d554a1c5a92d3f488a5ea0bb4b24d423c777cc950d26a86bb68f13)
(k 7 10 0x44c8992ab507b53d2a0f94d6dab54387cc962739094a4aed43626504f912ac92847ca6ab51f286b550ea90931564986f164f695a7892c345051e5052648cd6262479116448a4a324b54a85ac450d3e6037727a929094666a869f34741d0ecd)))
(k 0 0 0x0)))))))
(br 84
(br 93
(br 67
(k 6 11 0x27e81a3c9fa0612576cfc7ec0e82495f31b226999339fa0644d1b7ca1ad517246d2f86899cfd03435aae71fa113279fe752161a44c7fc35aa8d09adb4d646cd53b846d2d7cd4c3fe273f40d1eb5)
(k 7 10 0x1254cc5c478d323637370992be2e9b83551a7f1174ca3cbb2f11e15e97c366e4357211747a645066e2d4658ba4e4b210fe4fc92cb51e264236060ca6a96a998ba3c8ba42933389b1aa869fa76a344d63690a4cef13))
(br 105
(k 7 12 0x242930935cb5424e6e12fa2c5d213989f3251e24daa06d4b9ec935c85a87323d92953de03250958ba1e89a3627c9323e220e69511e2349939ad64224c4de4224c9f8b9cc8f92bb41aa973d83d8eb214986aa5c429aaa746853cbc3b8ea9294f2144c8ba761dd361a48d53a55930d)
(br 77
(k 7 11 0x929ec32a4c32a1a24e6e4fe027525a12b1192895195fa3b4f7958379ce47d0f4ba548886f8da1e870d5439ce1259f9ed2f139a92d0d2659088521e8da1c3a94421daa3acb61ab907e8958687b4be6a9d878a2c04ed26e23e7f25758e7404ed27a44e6afd0a29d6024ac34a093e1d48f439214ac3f8e75383c96361947506592c84329013ab355ec9)
(br 73
(br 100
(k 7 10 0x46c32869236e7a2a6b110958d8a71ee4f637130b29594bb48d91b9a94e3dd2327b1b8091b09bd86363dcd626fd094a26738788f7595e55c43d1c4fd2b3493f3741c2828f11ce657c5e372512144e0620e89c0c9ac3d3a2270f19a89c0e7e28a9aa4acd14e92c855e0ea33603452b21cccd9ea8a952c2acc944392a89cd6370d)
(br 90
(k 7 10 0x49445d1b6692d4fd1b8996c8790f223139f899c450f22313968953349ac4e3626b010d59ac45ef37103889ce6a83567e83c949f907a9a5a43d37144859ac6df28705cc451b968732a31b768b90738dbe64b21)
(k 7 11 0x12d51602754947ca544b51b86b9c14e7b9f93f45dfa2370d739943291b3ac7391aaf9b8a59a491a3686b9c9692d86b550e1cf1b12d7e92d6a91b43ca0cfd179290440d673392e53cce263b4428ca8bbf4354de3286f95a2f257b86527c6925a28b0746c3642b9)))
(k 5 10 0xd5242ed09ac4d215cc343549aa2e88a268f5a8975c9932509d0ef1b3dd3e26ab52754e73)))))
(br 74
(br 105
(br 134
(k 7 10 0x4dd0745c9b090984734987346abc92a321fe379651a9711a5388d14f3b42d1737897235fe45c9f0c28d49b04838613b8774f839a154e0acc96aafd25f03276979ff211ff334bac44ec964d84993f3713f2f13e53c3c8bc6ce641c9f13a39a9e06c9)
(br 144
(k 7 10 0x45d1b12e308d28f12645c935792f2cb174bae4978479668256447a52935a8af24c81a32975c83392f392ce4ccea468935ac1dfef50aa4c4894e8591846927ca71063babc8f0ee24c9f9ba2e539cd6aed)
(k 7 13 0x5ae4b370b329399ab0f46c23cd52c839b54c31910b1726ac3dea42cd58086ad9c6a9dca70b94d92547bde332b12e80839972b50e6c9037d14e6216972bd726ac664a25e9cc6439c95da0a592a7a85852ac66f412349d1949aa4a4692657ae5fb1714724c3a94d162839da5e321a4539c438b25da0e32913ab11358fa2e49ae5fa1aa89ca42e67227c8f25e86276976ac65eb03)))
(br 85
(br 129
(k 6 9 0x3d8731ee663d4da9712e4e9194d5d65048d7e89d25cf750dea4340e6774ec65aab10f77a834c353a119399c41ec738c9a48ccd4399234d52f33c359ac914e0c3353b91b485117681dcd29d3ddeab5)
(br 75
(k 7 12 0x3e50d48443439c96a64868651c39d4c398a74344cce4ec3c486c64a50b4444d9ff0f085d8ca626a88a147b21c868611b3b1da66c86464848894192d8e273f12324b1390bdc888738c9133b4889724fc867bc94cd9087fbd535495f23fca8a7f5727e2773fb39ec3567e4eac61b33)
(k 7 13 0x13916a4959285096898f97f992cd28e1f24f27e6e484f9434aba6a7cad4ee731410fda9d5c91a893a8d8a1c8490a1a6496b512866aa754e55d2f50cf9126336873510b0d1355ac6c0f4e244a74ee06942b2494a32908a1c85ea143909cd1392ad41c66a4950d64b34cf0f20288a323b434a6ecd909257c84851b58a14cd86bac3390639887bd49aa370124a66c66562aa64a14496263083499c9342ad642f7)))
(br 73
(br 90
(k 7 12 0x1848d87fabd1b9087fd36326909d21e063dd0f46d032c90f21f373089589d819a6221cc399a4618c8399641cd1a6113a7f8e610b5143e366990bb450d07a5a662ba83c85ee3fd1920f218794d2869da8a41e732113a39cc47bca606f50eb2be6e1f28bbad1e10f0f08734bdc34abc8ca1e9bbad7222eeb1512be2f0f3993545c42889a646939be63725)
(br 100
(k 6 9 0x11b3b50312576a14cd0eb3dcd23dd1b66a3c8d8cd21eed9090f3dd1b8b91b252ed252f5819cc8c9651ee83a2f1976a746684ec3caca26c091766c6ce62367f0e6c113b37a76070d)
(k 7 13 0x11721a8b9a4e7236f920c435ce14d1b349942434b40cca504769fa6510383a34b240d3f232739aaf71ce484cb1b3088ba427e9950a1ee4f1cc2ea0c2ab29819fa654e88bd0421b3711990bdd1713394c1cc2831da7e9942370d30a96e70a5bd4b24349e4351739a355eb91123d50d30899a1e81bd4fd1ea9087386a2e1ce067b39c92a1af93781cce22ae7330c351ac1)))
(br 77
(br 100
(k 5 7 0x20276a4b1b27448dd67f0eb27a92a0f1b90883c6e1a73)
(k 7 13 0x65184991ee3ac46e1ad53f943354eb4e8949fe4e89da1bd4f921e50ceb4e889a475903a95cba99486233554ed0cd59fc352eb10654fd1b256f73f94321aeb4e81a4769853e832355e5551927e7bc4cac919a1bd44393343e321651b0d4bae43787b294ca1372cc4642236657c9fa3dd0f3e521287197a831a5c1ed2e25c6146d0c308ca46bae1ac1))
(br 65
(br 87
(k 6 11 0x27aaea0c84f92aea0c5c52ced3f62e19a6990994348959a59aff2741d46966c341852b45e1e21e3abd6424ad21436aa27c6121a6994935739174d5fab9)
(k 7 11 0x9d39c3c0e79d90e6d4e88ba74fe21d1741ce70321a435824ebac354da308fe5b4e6f710f90a064851740ec617469a88651753a2947ac0d217b8612163e517929a56a435030bb0f2aa7a9aa7ea747e89094752e2f258cbdd62484f91213e4baf50ca81bf458c358297))
(k 6 9 0x44442bb5033244291340d6aa726628699a74c62e50d89876a76069714745ced5a88bc95924ccb52325add4435722aa8cc35629d242f74b843582651da9a8f992ad54e73))))))
(br 79
(br 88
(br 82
(k 5 7 0xa09ccea4d521428b9212d536a0c2163629c8ba0c4666a8bc94e60838c9b5aad3)
(k 7 11 0x46e4af910a699eb212363548569c342067f24a2064b1ce1a855584a50b0d20645deef50c220696c64da4b61ad510d99a1e575177bc95064941b632d569d1c4dce643cf7418b91ee83818ab21e356969c94146606504e6834e8ab0da3a9ec1aaf7274e21098cb54da3aa0d2e1ee7311b3990f46e86ab3ad0a097929066d0b5a0ce67504b0a2737e87386a15a735))
(br 123
(br 154
(k 6 10 0x81aac20d321ece2730e6af13736a74398279cce28091145d068510181901495261dc8f699250c2d51116a888a32819c46194d0c30a3d06b5)
(k 7 13 0x354a385a9b484a334711936a9506096b56993b49c9441a1e34e161729b8cbd443e5292841d7632ed05c96423e4a6d499391aaa191f4b0da854184f4eda2a4a731fa9d355a7172122d6221721d56b11769197ac0c848559cc4cd4323e2252a0c99a2e9da4cd392869a948ba76937a83890642ad442b25db21))
(br 67
(k 6 10 0xc940c7c88d9c66a49592731218d8fe9b09a9ce1e4260611f27c0c9aa430f4e89d1f21b475908759aad52e0b94e4738f8b987cd44d573214355e83)
(br 53
(k 7 12 0x3ac75d0c7590d4d6a6731d7030e6304888838ba6a39ad5d624c83106735789aad52e0738d9dab581cf43acce46d6a3f87741c83a864b509b694eb53aca0c6ce624c835789320c55ad4888459a92652ae52e25c25deac12d60721)
(k 6 11 0x10a0e6d392c4441dea1ce4a930b2449068181ce2f4546bb44b6220ea96a0e6a23445e5a7549ae426650e1e81a0c5ca4c4b53ad39d89311741d72835788329ce6b526e5393786899aae4ac9)))))
(br 124
(br 49
(br 93
(k 7 11 0x8711b9a894a5e852373586867242c17a893212971098fa36876a9c45aa6a236932348da1dab0104d90f4386843c7d176a8672c72d25619e3e8bb55fe830932ae420ca9125c48a6d6250c426a699cbc47d3f51cca5ac6d0f25)
(k 7 11 0x3ad9a39a6c3f89bdad592074d378899d67f122739aaac968a1c4e6a4cd2d21e99cbe1a107437a8ab21a55cb4329570992a5c44c44d2e7142837aac8f26c1bd4732933428ea970d61d626939284d9570f11749c0c96a4a127373fe42977ab040d2834b92124a9ac4ccd5590f2971b12e399437a91792c844cd217a91b45c29ea68b88fa3cfe4b1333526b5))
(br 54
(br 146
(k 7 10 0x3f9822c513558851fc3ba2e73226c149c6c48513498935abac3990655913498419572d159329430958a5c26c9339abca99534be1625f334b61a2a649a1e3654d2f048aae6a49cfc9f832a3c328de778dd1e261aa972268f0e699142b111b90a4e2ebb)
(k 7 10 0x12f11f44c8989bad637619ab3420d622c5134284192f89a5ccd25a44d334b65e44e36bb9ac344d5564988784c99c9fa1e273511f44e6b0111321e6a96c3576d5094ad50e23c83a4cab917a1aec2e8837f9430a5cdecb0749ad64216d81a42b507f99c8f9c92948535a1aee26f5))
(br 102
(k 6 10 0x1072d10f4cd1b28a144352d328eb5521a25ea728649cdcab8785dd0d2f898932ae373509738912489261231f1132d41b544b449883236932ecd532b5)
(k 7 10 0x1132143a9563792725081aac93908932ae26f50af9789723d358984cc844bc4d064d4ff5583d525349354cc842666b1349ad44984b1bc938983acd46f3588f1aa8d24cba15f2f23c488e62d5271b43aec2acfe1570f13555c6ce68188325f3326641bd42ae67254b88325e8dc4c48494c4d2da1bd41233346cca10b1b5089196c9576b1))))
(br 129
(br 54
(br 85
(k 7 10 0x161979ce848932448f8ccd497a529a9358fa7a4e53d0ee4bcd626fd049ca6caa683dc4c3db352f2c49796266a26e79ac347b99a89a121cf133de022c4cd8c9194069a253132c4cd86b5455d434be424d54123c9a8c9979dc9789921465eef5)
(k 7 11 0x129143419a70d0424d341cd6322528386b546aad452a1a1a6a51edea12133a1c41ac424258ced0f4e9ec3d91958b4e6ab926a90889cd636335137e9212268f0f789ca5ea3d49a9ece7869356aa4c9a90e4d51e10eb9282978879aa3c236879a995fa2529ac4c43ae5ea2648712eb10cd21e6ae707534d2e4786543cbe1a04991ecd10f138c88744e03353d421e5226466a4c8f08e879ac35aabb))
(br 134
(k 6 9 0x2ec66a4c51d234d56266a0c66c044c6221634739e6a1ab4794843aee5f1325e4b897bd58212fa2a6ac94e90aa7)
(br 144
(k 5 7 0x274bb24c97aac5a8f714341c5d2f98bb4498a724d3a47887ce5434bd56f5)
(k 7 12 0x274d5043bf4cd4ea9c20daabb14e336024be26ab0ab52814e899a53aed5a9137a9016a92929c44dda9d12958891a0d76d52468c92f4a626ab22d74478d51eaab3888f1da7aaac3d55733898ab539644c8d51aabb438a70b555c065e202ab0d52590eb57b87baac7ea74264936aad455a5e6aaee2623c73aacd5156fd2366ac242ecab228ab3d91b738836ac659a0a2fd05555bd423cab6689d6ac656335))))
(br 102
(k 6 10 0x55a36731367f2a6a1a2650c9b44e7e25b35419354be669712509d4d9273587b2439906af1133a91358841a267511397ac536354b14781166a8506d9293542ac54246c9ab5526bb)
(br 88
(k 7 11 0x8344d367f0ab8d87faae1e7303a9aaff4d536d31360ba7f9cc899294dc8ccd6a6a1a0e1e4d4ff24b574bc7fd0e66096d666f0b12d9bcd51712d6abfda69710e21c9b136509b48dcce6e1311c4ca9b12f4da864a2864b53397a366534e2621c48eaea1a6d06bb)
(k 7 10 0x399264d9fc2793a24ce6d31a63d475ae88d21ce6af0469cc7aa4a970a2144f61c51a8590839aae5e25e732149724c278556229b429254b9ec42a3626c10ea0af9bc8d2f4688d15e5591b2f2e8af49446c04d623c9311a2e994d30ea4991a4f89832cbd572ae932250ebb)))))))))
(br 89
(br 106
(br 93
(br 76
(k 6 9 0x9ec048b8969ce5f0d24a45dea4b46d1f44b51e6586ac4434ae1ea8f8b87acb49e8209947986d1ccf132164c525404f58f92525a7e99c7ea5a69cbe261fb3d495018d9250f951ccb1b4be1a87)
(br 82
(br 102
(k 6 8 0x14745c97a1c0cf571372b40c0426a7f8b9573b92f26b1b4390946419633491fa8cc4c849e325149abc04ce89)
(k 7 11 0x8908924e361fa96a24cf1300be84cbe327da69132e4f59684d4be89c64f54067a7907d4d8b90f2494ba7d45ac48c9093f49fc665e1f53d172448cafd8d85a8f2329a72f17280a4a2267b1b2e88cae44b4f2f50d3978f54f6062336d1193cd067e7d23689a5e5063e47d19b3a4a8927a4d489a333f9684b5732f7e994ce87))
(k 7 10 0x3f421c79869d43c88f1fa96cbc4d52538c6d0e6d20a25e6d23288a1a7d3ca7c439014653d3c888a1c8892640c14fab526a8688dc34da1727acb4fd24648d4737c34ea4251b14c378f28f3e8a39f53eb1105458814785f1478dc4d2611f131164793705136875c87705d1b64a17573050778d8d34789333c4c23e672aea0c6cde69a1d12a9)))
(br 105
(br 128
(k 5 7 0x26c4d53d3ca644589ac0cf2a113d3c91947d17819177ea5445c21d3e4cc6e7ab5)
(br 79
(k 6 10 0x24aa511ba3a6e2327ea962e9526a4651752ac4033d1e9a7d8c895232889f67a869e450888c953d103053ead44151245ca7224409052c68e718c9197a81cca62fc5d2a9d)
(br 149
(k 6 11 0xbe47936a5829507033c67a7916a1ea754e8b917253a25530522e10313a9ebc4964d9be0e538f12a412cde9a8f14654a8b33a543b8a12329d4188cd5d2f41d16b1)
(k 7 10 0x26b5729cb52ae9d16a434f24ecdc78a069b89d2948799c1c88a32466122c65a1631913b11163177888ccd45086d4a93b2981933425111034ec6444d07426bb250f52e60a46562222a943cb4eb4714a4c94229c873e92a28495464f54e8b910ea52644f4baa116a25e8752892a3287509327d1193e8549742068e599e89ec5dfa953395d2327aa748c8416929b5c8a12649d7acb47abf4eb39))))
(br 129
(br 128
(k 7 12 0x26a894644ed128c8799ea949e9234be1aa1017d3b9ea849ea9486a7a993c91b13250cbd0e2252b4652a8b07d1425d0a524cb2164fa16535269e67ab509ea04a68799e9649ea56a0a254a504959179e9e44ed17a2c652a5150d25e25e7f8bcf542cd)
(br 79
(k 6 8 0x1294bc4d61a9ec6c12b3b94c1c3e8957e8959ec5c233053e81e4e67d9ead44f44ace3050e2b18c91920a58c5dea1fc839ce4f11f4f5193c99d2a9d)
(br 65
(k 7 11 0x8f07f13e462544f53ab121e530710d919098f89d0879aa76cd2773d8cd5c5288b4a84654b236690519a82a27193d4aeaaf3d4e99c294f24f56a29441e1a09dd5e46678ca559a0ce839129520af51ce2560e0ce95abc653b5504a943173f8a1254ce464284959ec5d162844ac6441513a3bd53b3910713cf21ce8393d3a10dabb9c9ea77074589527a17e0a9d0f24351926b114a9114653a52b34cf2b)
(br 58
(k 6 10 0x9d89cbd1b4251103ca559a55441d334ad153b190398953f8cd2c49545c8c329432fa4c345060a888416924aa74cd8ca1b2b14745c4ea84b98284aa76322269d7a9fb39)
(k 7 11 0x10528f134ebd446505a489d89a843eae48da2e8f8a3a2e6f252a19e91347dea284509fc40a76329515223d9a5744ad342f92b3d119444ee83b35162847aa7a791525253b0514d4f4b239d479a94f3790d548f923ef52829cc15112ee17ecf194ea544e94a435195090d1264d6af194ab34cf2b)))))
(br 141
(br 128
(k 6 11 0x86a6c39a941f672a10f21494acdb4d4344ccf68e1ce2e8b03fd2c4c9ce7ab50790ce812254a464ab1164f4ce794a83bd1d1727e4beae4352b5268e8b99d42cd)
(k 7 11 0x83d352d20e78cf43d95624a7752b3405f4acf5e217305255522245592552a2ca3a4c3d92695669254f45096d4ac645c8cd50850cf52b179c99ca48cd5152d8ca4a2544a9cc4fd13a48589365aa90de08b32d25524ab361a10596896c152f86aa44ab36564450520b2546672750875a87d20e952d4e64e4f127b4112a58c5ca59e30714f4649ea334b4e4730fa4abc6da465251e33da0d1cfe9f))
(k 7 12 0xab89d264a514a37a560e29c6712a5899b07105338cd4360e3c919739d68e42d11067979cf199c88299c8c9054f4aea7a9588b9c258594dc1e5616282911669dce721288a9c465113c52a24aa98294913d88bc45ac259a16a7d22e82a32a12e43d51937a56726719a2a4cd3b911435ce2c49525b4b0794ad741952f86aa42561a25632cda38f5466727510e45d237e90966c067e8b)))))
(br 126
(br 74
(br 128
(k 6 12 0x21a559ee4355e69a3622e97a3e6746c41bdc46cdeaf34d121ccaf3dcd34d8f44bd231ee9bc6c52c5d9a2e48da95122469abdd3679)
(br 156
(k 6 9 0x13713a57c1c99a264fe163d6826723e15f498b9179e8f77a91f40c9e96357c5e0e8327e19c8fbd60626deeab24a41c678f937898f10ceb9105a48296a6732be4b074f62ed3)
(k 7 13 0x23e8f20e7b1053c6a64d682672824d8a0a7e6732a0e1a70718620ea50ea67a09962f2507b8ba364d847a94f122e8fa3705838898a98fa361293f9cea52062e8f20aa091b45e6a6732d2444cce3c4529623dca458cd62ef511e44d1f445073d883c95114d4ce1ee8f1ee7b1357b9038f99c91a4b0741d545787319d560f133abc8bbdc88a2e19e3f0320f1b3c92547d1b12544c5da69f)))
(br 82
(br 51
(br 128
(k 6 9 0x33502478fa770f72eea61e6362068f2a61e6af1b2ccf48fa2e0b997d5d7628b177b8a93367e22e8fd16064bc915063689)
(k 7 11 0x969e33906543a26bb12f2e91b237070cb3f43c94898a744e7a334514f15dc7c64c6c5dc4e9210e66d049f22e5165ebb0f1439574fd1b66b264a89129648f140cf240d0e45dee324bb25ea99ef3989bd43c84be068744d05105b08b2f712f3eb4e7223f0544c34d1229e8732cbd76b9))
(k 7 10 0x32443aeca4839a1d7689156227392eea620e8778bd4578e61cd1b3ec0446e8210e7bd064a2c5ea40cf734d3e3dcd31ee69ae47b8f789bd67222e45e3621da725113699137bbd59211147d1764b3497a2f1b1129ec0c495139a8335933d8bbde028f))
(k 7 11 0x22445d499284fd93255489f5c9133dc86a6440cbb788bb86ac5ea7d0ea1c5762360ea8592f3d9961ac90c93ac055210619d1b649122ace24bc97c1517105504cf3f32c950148b349a9131031748c44cf72c62f357a8207139abd4898733c66a48cb144e1a4151381a0eaa21a750b15ccd429e065cc14589177bbd53e0b144e6a82ae40baa72a691a6af789bd6729d)))
(br 76
(br 122
(k 7 10 0x122f71ef0b09557851cca733c5ee484b15dc5c495ee5265a89839abc325da39bde2e2be1a28a8bcc476c84194794e83390e9564c36072f04acf4eda2845cad1778881be53a22ef19293340e1a2d50d2063989f538732470341a764307)
(br 118
(k 7 11 0xc94f6360f1339925a89f3267b1b4ac849882364ade2670ce39a7e7aaaad52b11064cbcba41d0e51cd311b32aee263c497994a17b8a13c4c91e264aa4af4ac94978f1324879f87527c0f69554b263615597b255e1d49528f1b41c5084aa2d932f81889d4c9f1253e94211e3999c8732cbd770d)
(k 7 12 0x3e51b1a67b9561365e2ec91a567c93637010772427bcad07389074a8f71139c976a19684ae23214d478a843990778a5421c95368f746cbb019ec943265e83901256670f6c98d8f1064aa6aea3ccc809774d59288c0c3aa0221d1764c6c2a6aa8d88381c1d160caa913ef15792f46c90890a5e89994eaa926af112faa8a712b73a0e833291144d2f3ac0d3b0d)))
(br 71
(br 141
(br 102
(br 128
(k 6 8 0x772260aa9152b50649cc679ea329509b19c4096c7397873a0a942ae0a5a9411932b4652a5054a37)
(k 7 11 0x2c45b1565292a8b0694a838a4cbe618a929438ad4a0a5672672329c88b2928692a73328953c96a75032c467a141769415260a659282949292aed7bcac2d945494ca558ab11d2b478ca443a86558aec2ae4a1c56a20e76c941cc6732c35520e6895288ba2c92a3232925465224668267119434d23d9cd2ac9))
(br 118
(k 7 12 0xf66f3264aa92423dd0544e3227e1a9d22698a322a48792a94274e2b50b543a261cd032a4bb8289f15627d6b2b7bae4125a3d04ce2a556125a3c14f1465a627492a44ca17cc319c39a7d6a4953146406f20dd47ba2e6d9e9473de32839cc86a4af12728690792aa59295)
(br 90
(k 7 10 0x2720ba952727d8c8bb5cd342072b5ca746489f38859204399b4a9809030fa2eaa44f8f6734acf49fa0a2562e2574b4e5f21c45da0a7b9f48399295a569a2047113e549f427cc9399e254a567b2512b0e69f4e4bb8c93927cbb13e5dc64829ef2b5c882cac2ebe6032d)
(k 7 10 0x9f2067526a3c6ee51c4d68f033aa0234d3e4653d41c9abc488a4a9aaa592950da819072c48ca7a4f4dac9398203250df3936cf464c35521b42ad161573d48c0c4f891588c924a91a99cc3e9010da3ecf65e58aa54a1268b9ef032a434d3e4f49a92b19489cd3b05))))
(br 146
(br 123
(k 7 11 0x36aa41e27d58bd4968612a4f12e878d74a93e8a90ca39a7245de2f536a944a8732568bce495a2ef1528d354bb44b54d2c89fd8c69d1d010be9acaeba4052b27c41a024fa56964ac9f789050db0154ad458c328812956a42556599584fd49978a5a09495899489aad222d45acad17808466eeb1cad06cd)
(k 7 9 0x2a42a56a529749c99229d1778a5452ac445c9651ca7193179d86f4db343c56276851ccab16682e90ea95aaec2a5da20e43aa56a2a4859749b9219784665a912a67e8752886d5d3716a529930725664aa483bc52ad3))
(br 136
(br 102
(k 6 9 0x13a5a9c4a707b78a55012ec4c52bb2901245860ea5dc344f56b0197c0c09564cbc4a9ee621ed2f8c93f45d3725a9ecbe02f7)
(k 7 12 0x3dc1cd7240552d30fa5caec25e732a5a61729d06d979374a9374e9cc5ca02a97b9762544ec644bd3f4ad3ab981c143a87569895a5e9fc1482a5e899d60613a19c80aa4df034ac348283dbc52a2d57610e2ee273f4850d6984153b0d22682ae432898a74de95819312729fc644fcf1bba5497ae5eeed))
(k 6 10 0x4ec844e642f51930d21290a327689545d290ba4e53b217a92f0619753a5899a1c458d352b2b86c0c13a529cced192cd8c86d0e69d09d97bd642f7))))
(br 131
(br 56
(br 102
(k 7 11 0xb12243aa6c1167ba37491033982840a1a830f62bc7f40cacc992a8425705408652667bc15064650d2424cd0386d54ea9d07f408813388ca4286d5446521aa994ea07986c0cf70ce494e71b64a545542568f458c8f746e0a3dca48c94ac6e4a91)
(br 118
(k 6 12 0x10521c5096a950b5438a4a7a326ab291930d4ac0c8692b1cc5a93b3982861a844953d4e5314a4fe39b240cf299ea62b54ac6c5c92a46495c95422055d254619398cd253a10ea12556af7)
(k 7 10 0x90a0c9f11755155819d440d26274de2675d28f033a9034f91b0ff0364a5427b1ba58819c8c939837ccc9ea323dd1ba495590d2ca29624893e73172246a7d24a78c8a11bd2b394ec140ce875088da1ca3902f74f89f1ee78a367d1925d4a8a111b3ea7c3f8ce8d91b39a54a394b9594b9ca760ab5)))
(br 102
(k 6 9 0x24448905509345092b4ea0c4e9424ad129992b32606a71524482e90276cac8db25422922862f1b48c948ca4a88919446064bc76c95117ba3695)
(br 118
(k 6 9 0x5095f330a10faa92569cae60a0a93c64b2b22f394ac6c5093a445294390d266b1a77291e23296b114ac0c4652b419294c5194452a13654cae4af7)
(br 122
(k 6 9 0x3dcb124a9110d818f7192f1928911ee81b24ba252a1326729509ca849f255024cd4b499251ee8192b2964ad4b087892981cacba24e729d)
(k 7 10 0x27697a23552227508b998c98d9550de58cacc9444509925d81a548690d17286a2e667b92b4945d27ac927b398d888ccc3dd1bb593388cac4a91746efa88ce53b0513950888ccd391929cc6d2a223330b2b0ce5721263dd3e7d0baa1126649f246d39236c92ea564ab5)))))
(br 90
(k 6 10 0x66a4c9d13a7106d205058c8a727ca99e8f1929f44b4409533d8dc043e94e3b47d4987d4f9391178ca574b3b5054eae49aa3e738c9405ee324ca4cc8bc0d1b101a59253c4cd9abde3295)
(br 102
(k 6 8 0x7d1926508329e569d0fa928ab80a441e4c9818678d88c99c44ccea79f880c0d1b122f18b91b24a809018cd1492bc5ee95)
(k 7 12 0xf7054cfd039ed147b93d54c6cb9033c6d5245ca940473b25170d25e89881a0cca46d030ce8ba0c9f4a84d606e73a89f4ad1329c83117a29178da54448ca3e8f728b0346d2b1927e4fc95a5e9fc0dce8bc349f9398b9332aab0c0dceb982a7422f1b22d2a173051d43395695548652725ca1b050ca19d4e4c5198b9317ba553aed))))))))
(br 92
(br 106
(br 134
(br 79
(k 7 10 0x4d481a363ac736081ecf3354ba5418cc39f89a9cc9ab0e1e30e361cc9b4444a8f3359992b059a3d253581cbc8194d5263646d1928f119995913351d37112365b0525a43d034b4f246c3a8da8b1e68e1033c9b66ab1)
(br 84
(k 6 9 0x11b40d1283a4c9f9169b1a6458ce4b60a97cac4b6b295843ca445cbe0f0f11e4d833a248f26e262b32d0754dd260a4a446e0a1b66a890da3aa6d0ebb)
(br 74
(k 6 9 0x1fc8b0fe45c0c87a1430c8387a5caa9ea8c91987ac475a368791b40d2b28e87bd4ce51d162330f4baac214979f88b1cc15d06852ce9799843c06369b)
(k 7 11 0x91a5e8d162970fe4290120d2e2568513382a5d4e1b434cea809cc95a14970750d3979b65a44d2f998e78d8b3cbdfabb4da0443d4e2ac9b3c842a9c80869cbd769b4389b40c8ca4aa4cfc51c4daee933309b5dcb60a08553c3c4ad07428da831d44d86d4baed628b))))
(br 129
(k 7 11 0x12b013d44ce32216824bd234aeba7d23245c22d2b197a91b12a40c6491ce60a8d25e14a8325cd314c8fa46f59c84f92eaa9ea44944554f55587b4f9e44050f4b97622cbb548aa9eb2f44d56659a865054a4e1e4fc1c16347419764fbd652fd)
(br 84
(k 7 12 0x8f5ac9417424c5da24ba1350f3f4ae6625c8923c9b44cf721cdb2d0878da2e46e564ae7211b2b257250bb2e94f26cea3283d8de35a345d974a29d419d566595d265b051262988da2e8d2367b9b53e11332a4cc312d449293294d1715544819e269322ccb35878aaa1d13067899945251232c5d76fd)
(br 139
(k 7 12 0x83284107057587325b13415a6a7087b0cd32ee5e34cbb20e0a34c92a5a837ba5c3c8fd588fd4b488a6b2f0da7ea027abdd0511936ac52e25a7e8ff46c1441ac54e8b09ca0d011eb0f09cd3d0687a0243deafd4ba544b897235762c6bb3acc615d3e9fa469c483d8c4d61e7bbd4e61fa3052a4b5630f20aeb0da44a564a52d7abdd0625af714b3f52a3d5ef47082d74fa7ea5b1106d3f4f24acd5869f)
(k 7 10 0x1b48b2143048f3691622e724050542d3426dee83a2222c3d5eeab87d7444505759ee4bc39d4775c14f75a83ec450f12d88a374720b0721e80a0af74591151c0fa9382b9d762021e4b6cb62243d3f46ca3d2c21e972d8c9b4254798889687b3ca248fa5ef5878798dbf66a9f)))))
(br 126
(br 79
(k 7 11 0xa525492c1c369034e92af520e4153a46935235ea27482a3449a248292b0725a9abd4ce27440e0e7a936956093c4960a47d17434934e83d4d63c91f170b11e60e7ac0d4a10341a0a3cb04674adb486879234939f89d304678788707952c1c3c91a4ebd606a713526af512688a6b054e8792ac7aa5d2a7b)
(br 129
(br 93
(k 6 9 0x3d489a0a8508b429eab111a20a6722c8742aa44b822e6a6721d1244cb116d33a36698ca87a79354a5eaa5)
(k 7 12 0xc313a4a9ecd30a7c15134989d619a65310e4ac1c15646a563e29e26f51ea25ef59c854a14a511283a566209383a9483a565213a61a4c33aac448c312a7b7a92f13a7b0674eb0cca970893d65e58a9e6b0f14a2750e4e5312a735899398283d9269d2ad2a2734f41c214959abd5628311326a44a9c4d626ab4288b4e48da3f450cb355282254f20d2e4511232a1d2b01))
(br 84
(k 7 10 0x44d172268b94d070876189330d3a2346545dee1948d45876c944593b3522e4ba0e953d83291a732ac4a91346a4c9a90a4d4cac333c3c27f2d5292a22c9312a7b45c1167b19d2b353292d5150d45d1b0108d1128ba94499162362e65339050e721ea68bc6c45e0a43a2d0abb)
(br 134
(k 7 10 0x25f0f7aa3453869cbc8d92f4d5a7131e5368509b4288d1013c91a14e7914e8da3956859783d507419768558a2c41e6669846a9eaf13f3da6e0222e6f4d43c55f070f19abd4409266083c91a4f3da6e1e95)
(k 7 11 0x930972bd1a43cd342a9c13b43cf29741976a504e60a97a148d53841c153a3d44a497cd50a7910b9c9770510a47bdd4a10a26a857aa0c529eabb58a2c1069d4988913941a034f13587bd52e08a3d49ca35064999d5e95)))))
(br 96
(br 134
(k 7 10 0x2144f92142bd42ed4745883a0c45936bb27c4197651d3f194689f4ec14698de578af3394712e2be0f211074d95e4bccc3dc0d0624caf1263791a9b11a3d98697878eb18499a367340c97236758e61e47320e064bd1d3e95)
(br 118
(k 7 10 0x222790eb5391b83c1443e520da839292582bdc27292a5d061ec82a35265d89cc1516126494f541bdc25629a348349673054fc5c14a5acc495a5f55889074aca508a44cf740d565246cb09ea4acf540ce60b03)
(br 122
(k 7 10 0x8b84d93ef78c8ab26c26e0f2b2ec7ba0e2962e9f9088cbde9a6d024c831b5ee9f0f740e5687a72958c86190f4e52695093294ce418ea8b27e429d14e4b83ca5ea512e20d5e818b825cbb8bc842ed4a4ec153f2d)
(br 130
(k 7 13 0x419393390320cbe8d06725c96c5c339074187fc6432a6d77214690314e1c67229c41a5eab214ea2c0794dc843c8ce41cad4a48439d0704913c537ba0e9b90a4c8ca0e40cbe20f21b6883a2c27a065f95a051a2224ad338cd744fd374bd1faac853a9f041abe5640c8da072b0a5d36571909b41829a4d3f210ce19cbf394683ace4338ea39d072b13e4ad033ad553a95)
(k 5 6 0x4648ca7c29c97458a592f194fc847b9162427b9b53e5352b25)))))
(br 131
(br 134
(k 7 13 0x851262153645c6c4792641c0c469e2485a620a9314e0c3052c4e242a2c22ca98292aaf9983c64aa690a950a2aa485acc1636222950954994e8581cac0e2af99854c1636254b181a7c7a84ea4c4d9861e4e74d1e3254a822c3cb4eb32f0a14aca50b0f)
(br 118
(k 6 9 0x41444445c952b0f032943254a89f24a8b2a53982c6c418a9498714dbdc08b9cc16371707bce49c9ec4ad0f499747a96a719481ee9f25662b508b25663650ea418794fd162303)
(k 7 12 0x2547b92b2b0bb2124a9c8af15223d2a295168d11620d2a9d13a9f908af04fd36361269f7b9f45490a0fe579174b11685908d33dd4d9ca349087bd753e5482ed352a9d95c1499a1e495ee4a47ba0b3915e3dcd32bcdb254aa2e0f29b27c4e52a2727108353926854593e8d10a1a6699c824aca24ea7394593e9d9085393e8d13991a74338a74193e24cc320c9c8e29f4eca606f5)))
(br 136
(br 118
(k 7 9 0x27e27e370d17629d3f1709f2ee5e53c0c16b03978a913e54aed0382cac4390f44854a9e564be1a10e9f43c0ca9d1654e4fcbe0616aa70835aa5c5aaa489a0a9d0834ea542d4f24a85792e8382a7e2e7b)
(br 134
(k 6 9 0x4bc45c1483049cad52459367520a9f10346d5641873a4c458ceab958830798dc053620c73aac9f26c4189f29a324da5cf63c503236819e25311b559523ade239e072b23681c651e95)
(k 7 11 0x8f9fa428b93e6d22f192424acac90842a969595d344b91611795d2c26cd53e2573312e6d548972ec8b0e65da7c4acdaa947cb42be5625647ad65a12a4f92d41c5c4592a4f9532b273033e85952f90d548f0a7959ec4784999c3da5681a0eaa950f633aa481903959552564be061cc9740e6b613da7d3b05)))
(br 141
(br 71
(k 7 11 0x14d0a39ee9f8ccb427d2ba4895a569a27c3eaa44f952a59684aedaa92544292a4ad525d8671cd3f4946846672536569514a30c739a87349a7d3b052924ac4166a9f4e90151d1928e24cc3739353693578cad2b0d2061ef0345e7225e272a98299c54a06f7958790e633a5481a1c9b90e8bc147887324e2e81bdd3e55d3745c81a1d76ed)
(k 6 10 0x2921648129e14c5f95aa521468672ec3dc6795a569a4ec1480976274ab44882a4c29e53414ceab9589a97680a8e872565db9d370d))
(k 6 11 0x95a548b885254a9959f40db211219f9ee96c5e320babb242d323282bac69926f795ad44a8f72547ba7c7b9771736bd44fdd70d1054597613f13e54ce62f0544c957592b0834fc5deeed)))))))
(br 80
(br 106
(br 97
(br 84
(k 6 8 0x13d22f2d49445d139ebe44f9239c8679589f24619e37390cf2b9e92b27295b364b05236818eb40c43c6d3e0cf1b40e5625c875445390f5f08794c1e1f0d)
(k 7 11 0x2749f25e6699c2573f869054888ca553aeb1f2788814e889be42561f0d42b4c87a028691747df20f5464f70f4aa5c43c8dc35d67b8f71134350a7781aac4052e4144392f1908725e7b018190324c8da3e9291b40e8e809354b61e8712d4960a977c9034b44b88533919699f53eb5))
(br 90
(k 7 11 0x10f24a4961e3343ec0e028b0fa3dd024044062f3d0fa414874ec660621c5d1f5f2831131f28375841a031716225a9598e5f0f27a9687166c651625a9ea050110f43be5a6a720a11b9ca570510f2f93d1dd0689c649ac06062971b26a96c3d0513b137ca4c107474d60626b033c9392a65a4f48bc950127a27703a6c6423f3d46607050879293982be4fa9f)
(k 7 10 0x12f0f15641c0c3d434cab87c350a4e8d313d434ba834ba544a86334d032b21a6a74292e81c361e27494a330345c51c7d8188517c7d87c35068b07596869a1469a067f20a8c9478b91981a2cfa22c3cb4c28e7d3cc0c971d60fa838192b4bd350bf474585f1de3626a7769a161a9f)))
(br 131
(br 97
(k 7 10 0x335094e4768852a60a66854c14ed256cd57c6c7a89586b4cf719a3e5ea7689d334a925e92843bb49594a161b0f087a563214e852544fad5da2a44f92b53a145150a4ea561a13e589c45aa5425694c350a4ea9deb03)
(k 7 14 0x999530d092b261a495161023dc3506cd1fe1069d9c90a1169545c2751687be420e53037a90366810a8327e668b19aaf34c25445a153f03206668a734c8b42c3e1ab1041503a692340e7a4959a7696656494ed8790549503058e7b2981bb53e0f13e9da9f45c82a4af91297a92976c0d0611ef91f281bd5a646d033dd0f46443df2f5237052768b8d37cc9526b5))
(br 141
(br 71
(k 7 11 0xa9214494f754bb50d0ce3dd16cd10a135416066766b0c22d9a3a93eb1036b0e2e44cc39b8819872f0ef1328e8b89344cc39bc15da085619dc2068a9aa0a1de8f031268186d2022164a8161c5d9abb2064b47c99e7220af90eb82b9c669da1dda633b0e564b461b360220705152819866989330cd336cf454cb478a06253033c67a8cbb53e40c4c525a6be41c4ef4713f3719a9e926102cd61c5d76b5)
(br 76
(k 6 9 0x1e2773e52b22f3d1772d05dc5e4a84b3444ccd22eaf13ebb92bb44299a1870f27d6221e39d92cd5792f44c2165e8995c136e740897a8e6745ce745b35770d)
(k 7 11 0x4ac5c1a6774fa574d11740e0245e4acd053459360ce4e99ac95584dce44dcac9f6185f1dc2f9133bd1c4fcdd1712b2563bbe69a66c947c8531de2f015dc142d4ab4f97619c4d8ee9f8339ef354fa56c30ee1dc9f9aa5627c778baee4aed07787825a8e531dd3e05387a1c87a6c82a7d8626c1de620ef2517c30eb3378287789bb44d85599c8b95c5f45838a0289aaca3936c33bb35770d)))
(br 146
(br 71
(k 7 12 0x3b50a669a62552ec31f24a9167bac42153e5480968325ac34bc5c296c34b9d669be495a02a92e861a5c4e62e25e4ac5e56eb10649bdcd336875cac95a031766ad427c8b88124e0a45e266d10942d137c8eb44c4b502c38b9756a4151345dda2b29acdd4703bcfd872f22625a8161c5d9abb)
(k 7 11 0x1099e9e2b53b42c4f73c56a7693719aab3c50b4acac11327d76ed40869bb4499864ad76cd78c5c4252d5abe427e5849b99cbd7630cf14a857cac57c3c57b249f91239d36546561b4a1a8e9fa6654559959548545aed9b0d))
(k 6 8 0x101202f9334ed10f16a6188d55c0e623e461c5e5af510313645c3d62192cd5785399d0f25c668cd87abd860da45a14514ea17d1342bb5770d)))))
(br 83
(br 96
(br 74
(br 134
(k 7 11 0x126af0c33289333bac9089399b4c3d8aac1cb3031170e747759170ce39a05a69f0f2205a637894b4c898811bda64952961994b2a9a79428328f32120f290cb2f81818c593da6c408de464f6c34bc3c33933398931cc3da2e06c9)
(k 7 12 0x95a1e649f47f840cac9bbac9cc0e7a3ad031a619e667597744e07194ec1440e3207ca060f2b13f2113f039e90343cfa27c908389bc8ca06cb0f4ebd48984960a8cb4e564444e65692c1427657197589d2327cd361ed5032c9452903496993e8789f1bc4fa929eca606fd))
(br 134
(k 7 10 0x10f40c4199245d238990f116c997962f50d32793241428e6141ac51651c9f3990f4bb5425c4593cca3b425b2f879065d7a896b4c9689f7589f176667325c9f92197c0e0a9d0eb9b903414b1a38b1458999070505f30cef03102d32065564258888ccc41c860a8b9583d8d72f136838ca4bdeb211aa3da4258a5e77093908ff58a2e1e40c768ed909e439ac499c153e85)
(br 122
(k 7 11 0x4ccd343c0d541a052e2055e22dfa2928b2061f171860ce41d065d1062948587bb48795741d069d4589d1da4ec3cd34fc84529194f887cc491a3f054655644d054e8a515755bb433906295164fa7642273052271912f769074bd3b2140c0c4b4815a90a0714090f20cbb2128e58502329214e4e3054e897c3cfaf9)
(k 7 12 0x295fb0311722303485da40e0a27a7e88182c5daa89096c1482bb4fd8b84ac9f0cb0f42bb6422261a7136a9f5f32509f40c710831434bccac94593f2120627ce2814e92d0792c65a25a5d276428b1030327d6a11396a1e8127dab19))))
(br 90
(br 106
(k 6 9 0x27c3361ef9087a2c69a7c4bd16759a6f93ec941f48d2c90f388eb43c1c53ad340840a2ceb34c99935879d6205a6714fc643361f01)
(br 131
(k 6 9 0xff20a929eb211ea92be41068b3892aaf0934aa42768f9485eb0f119419da040cee7a90a0c9d8851c53e8b7ac0c8c87d10e4999295928408e32119294c0c42be5ead3)
(k 7 11 0x7380840c5d06971f28b9192544162e8395bac4a9522547d7c88c9f53ed313e4b552256810c927e7e95aa44087d4f9c64a1c420ce28104eb24f7031da4e882a04fa9f8c9034b440952819f45160654b360213e7708b19d5629a6749cac27dd681a3c76881cc5013b8ed33499a2d03125999e2eb958f14cc8b9333c656eb40e7a226eb13e87bc466ccc33593038c9ed2b11)))
(br 88
(br 106
(k 6 10 0x22e2161a732a45490f4aa5c549194352aeb0b65587ac5d221c47d4f9190719abd50d8783ec5c99a3242c35068b0a53e84265e8ba327d4f952415193f52a2a441e1e25e4b95a161ad3)
(k 7 10 0xe6af4a93f0d12240d3ef50851f5ea5288b66c94579a63e5212bd0f13e4888d45c0dea20c8d10f579a69520620d160cb0f69a161a49410a8b418712648587c359b07069c5d033e83c61f3540c9ec5d2a13e26af187c5c43d5678a53037a88d1f43ebd445d168511a7a88b4287b3d5074ac3c4a88b40cd342a7e1afd))
(br 97
(br 84
(k 6 9 0x21e9d334448ca2570d78a14698ed12a42c360610b0d1da66c961f070ca43d2a66a644961e818334cb0f868a28af66996022752afd033cb50d698954444fe5705435d625497a564492f83c361ed5)
(br 78
(k 7 11 0x90bd5050f587b5425f3521e85869196a8af1fb03121839fa8320e12cb090a25c799a99e5f0f7aa04768214ca4dd474ecdf0d839177e8893d43d8e3196a840cdf071d641d1981a3c175a6d548a5497921838f51eb213388398c3d60e731073896c7a8f590a0a678190512ad575886a0b1109acbdeafd12f87a2e888718cb55a69f)
(k 6 11 0x10a81254eb1f24ab4c971034346a8f181a44ee41c7910a404e62ac8f48c0c48842922651e622245aaeb0869ecd587a5c435fa4cabd2acd)))
(k 6 11 0xa90f641c1c86bf443d2a990fd4e8956684e89d8689d29426a7b9fa559b113f51612a82a744d52acd1da2559a9913a809127abf6061329d1237ea347a9fa3f53a81078c35fa8b13a66aa55ec9)))))
(br 88
(k 7 11 0x1aa41a5caf1fa4c9830f1820eb2d6aaec3053a0c1356924d0ea5da1e71097a38fd356ae3c60e8386a2c9290f83890a5b0f2664b61e7d60be413b0f3893243dfa244999ef2b0974e89786c3d8225c7889d7bcadaa950879ee734a8d50f11ce1e7ba0cfa3554a9f)
(k 6 10 0x7b992ab07ec351aaf10d7e9aabb1561ee69a054a3ddaa3fc7bb547fabd2a1fe4ba0ea51da1b4811e54a9f07f9b54a9590836abcbb7c84bc3c2068649abc42aee1ac1)))))))
(br 105
(br 83
(br 97
(br 106
(br 139
(k 7 9 0x1130e53fa8c27e7a80a32305077ea54214694e85d2552e13a86cc42763286cfd1255ca375cd422444b053e4fcb909fa2a5e8954c447c8c141dfa4b483bf5728089f93f9aa744fd426093b2d8c897cb49fcd61a41c83c7c60a7c19519609d67c9fc4f8be3fcfe7a81)
(k 7 11 0x11113588a7c20a6f609197583f58275a55354f83dd1311415524bc8ca551329b0572c7c275ca26a9d256854a88d21a855490d2262765ee525ea921a954490d3dc86a3295758a69fa9512f4a52b0d6083d4bb2d2524d4a6a1b5995a542261a7ac4df30f21213187cbdfa82887cbd3d41448a1f3f54887255112564ae4f0510995cbc4a8a92065f0f86813a274df3d416564f5e72709598c3df307))
(br 114
(k 7 10 0x3eae409d82a133d448479748ba1e479f64a990c9869722e49d2bc2767a8ccfe7225c9a99240a265ea317258a6a2c61e23c9e9eb2f1724f53b174bbf40631752e9d8f91909d90cc49e93af98b89d2544a93a428b944cc47a94d4abe61ef3)
(br 74
(br 134
(k 7 11 0x8ba8c7aa2efd13e6488f149409932f87b0432873215424860a174811059389ec1656979bd2216b54d2614285acca46090ab784e9c4c106fb2a145db582054285accbe1e21293a8c97894cfcdec1073848732449d93a3c4787194c3d9307)
(k 7 11 0x3050723c649823260e9d182275e6182c97b881274c9839073042160e3e5e660cdc3260e7c9828f1218388160a761ef514643de6ed10f41e564f62e26a4ba0e60c7c2067a60a0f17a284b840c0d831f25707103839830f1e68394960c5e52fd))
(k 7 11 0x40d0d2a420f03434f9508f91f286a05821e6a325e7ca0e9954bd48689723e8b92f86c1dfa434b9828819531f1e70f19225e6732606252a326553077aa3427cf920ea912b43e0f0d7a860c0d0d20a78a1a435d6a976886a2e9710d45c8ba1b2f40c1dfa8520a43dea3f497a0e9a90742c3483894c1d0679bd50221a82c1c7aa6443deaf3549193f50d0c18b8993065e47c147e9e6414f760bd53e9d))))
(br 121
(br 139
(k 7 14 0xed39472c1c1cd2a979fa72a9413e46b94d5988733c48ca041fb2f9e95a8cb949f13d3591943b554a1133d27ad57caec928e52049f13e72902d58c81264094b3d90b960e4b41965b257cad42c4a5569aa2044bd02a57e852ab44394b193f5cab90a50e29f146818c896c65aa13d90ab5da294d5255fac1)
(br 131
(k 7 10 0x54b24b535492bd4295161cca9648931532ea2ca95a852cbc45902c111a54ae5eb2109d7a828a5d90bd44bcfb255abe43d4ad9085d153354ba871f26aa4e4a14b2f8c9372428ca4a57d4c9d648870a597c6456840ad479a6c8572e5)
(k 7 12 0xad94b951905ca244aa944ab065627cc90d59e85dccd2d97a95ca1829f0a69f52d3c65e588c14fa9476c46431f14a1763d572890bb2e5164fa94275272edeac19085352f35572890f55a890a328b5ca95ca394d50ba909215d92160bd5f30f)))
(br 139
(br 96
(br 79
(k 6 9 0xb53546aa743f44be7b054e82762240c15aa890e24150b0d081828736a84be7b054e82fa0b3d0ef257e8be90249a24a4c64c986a5424a71214e64853a4a864a561aad)
(k 7 12 0xf9102d51aa869da56ac4a09aa25562fd0569fd4a2ed322750d2059258cfc959761da912b562354954c9190fa4acf4495497ecac1fcca3eaecad52cbc4c8ed3f525528f7255aa435630f07ca548c8959ea760a204a2a52957e88176839a544e8a4c9d2ac9868913e458acc8ca1a274f728e7a8116b294aea1a7e9647e92e5620b3d494a4c35224361e956a9bc4a83e92a86b2486ab67e2b50d2561e93))
(br 92
(k 7 11 0x1d7054344e60a41443a7442c35cb070935a83ea1b0720e932c5caa3097cad4a2956625ea50ce8d44897a0b2b1164bd0540ce410542ac52f9c8b192b960efd1fa86842b9562242a908990962e549858a5efd1628ca42e552ab441d1a1fa8b11944b954a47c59cbca48bb395128ccfc72c1d0223259a2451a044350554a34de294b30813954a59c64978fe549468941d0ed5)
(br 90
(k 7 10 0xed040cf5cb071424bceb3e472c1d020e550a02874ea8c75ab4444f9469020fa4f50319528bb24a294389433f8cb948cc3c2327d4f67f0143875bdd0528b2b2d6a1cf4ad16652c649e8a52ce3256cbd3ed5)
(br 100
(k 7 9 0x2949d24ae504ac9566ed089728ed43566a30448e527e7a675289793d25e8933a9566fd20a25ea57e837a748d72c1c7e84fa7451c366a49c89946f11473f92897c35254a84ac960e0e6950f145bf54aad)
(k 7 11 0xfd1fa768f972a644b47c8f972cf4ed4c8a10ba43a25faa51ca4c839b954aad0870379767b4510d24f3d3790f2f4492d1672b07d599f33d1021f2729bc818292f43a25322266f25d5a1ac5991940c4c9e91227f3d27a7d8ca1d4ad5)))))
(br 79
(br 151
(k 7 12 0x22c9b1cc39a94889aa0631ccfa8f3554a7cad43b4d55a9f23554a3f443b5512bb13a294ce254a52748c9ea444fab54785d8e67d275321cd3b6aacc356321fa4f60a9d105445194eb55121024f53b05232d51038fa1efd4a8529fb3b0a53b4c72721e90a32811038fa327321e8c93d28a5a9d21e8cb55ea40c96c855a21431c9c42a6e1ac1)
(k 7 11 0x1112b4fd0b382b54204d58289da06fd4a8ad90b047e9824453b908929fac14a8bb1259393d444d53f676b3121256a63f5219db060a8f11e23d6a1037e89318e1ac14a8ad15a4ea1ac190843582d558c3c0fd39a955a4944651e56c4482a22d55a88f9214ec143d64288bb45296a6a8f54e9fa3d4fd56ced82f7))
(br 73
(k 6 9 0x279524aab488860ce4c92b642f712a728d54646a8ad549ca305f3259f919152728c17cc951f0707cad4c14a962304f715a3b4f543583211923055a7b8b512ac190a3e770f)
(k 7 11 0x4dd53214a323c7cb54428f96a92c519aa2a67d13d8cb560ee506ac1c89868fd8188910d6ac1d525987e8a5225ab0f21aac952414fd494378bb0d3e8fd10a2ec35ab0772ae43e4ed3f50d0898690d7cb561ebb146448e552895159a9b947aa1a82aa60e3b4fd43444dea769257ea1b59086c1d2aa911e869f566c9))))))
(br 87
(br 86
(br 74
(k 7 11 0xff0f53adfe8d1d659a7c8b9d63fc9292590c2c92c5e0e9324245dfa0deff8689fc9d171fe8bbac92846c35fe4fc92925accae16494fd8bc1d26b911a41cea2951741c770d23b917398733aa5de617252c9c9741c41ece3b86b9fbfc4494a4b8f10e678bf63f17378ff0ee2cc7739c2c25ce71f4f87fcdc42d4b271d71710d4692585c1d26bd)
(br 81
(k 7 10 0x7b0f70b11746972e51d64344353521a9ac951327135495124954b1764a7c10d93c2d17648830ae78a240af2544c9d3eb30ea3b94a3fc3dcbd0b8381dcae78a448d24e2e23286a448d4d52512f21697c960e599d43aa964ebd)
(br 144
(br 46
(k 7 10 0xc90ff1ed1a4984493d720714ba34a51fe8ba4d76e51925c85da4e4aa90a514a23d332585892b24f6b3092c2c83bcc93925839ed1e1e63da0cb921a8b91f39616113452e5e7254b88924e83a2e7b21e83a2f4128a41d1792c2d26bd)
(k 7 12 0x12ebb05daa45db951a23c2ee8a41eaa72a357aff11a64845d768d7283aa3c8d22441a5d7af312e938c92f4e583892c1e5e172a9395fe1731f8b9ec99859a247b1e68da0e3e9f26e2e45ca4abd9392517aff838969773141e2e930a524dca22e9321a92b255211e29497a1aaa9d512ff12f0b20e25e5e25e2e7b1fe8ba4d7a6b))
(k 6 9 0xe52a6bd0de15d262f4f71721a928bb294435768d1edca244398f69705ca4b3f3da3d7a4946f08f929ed66494bb294a910b448de2e44364e1950d83a2f253daf4d72f))))
(br 92
(br 94
(k 7 9 0x95a02a321f0725aa287b4be6b11083a4e5620e9323e1e28e0325216979018bbf41765e24b175194112585a5f198384bcbc4992f4bc5dfae52328889392f5519425e5e41d47197292f26a9745dfa4853f2569fc9c9fc5c25c8f2ea22224951e4de49c1e4af3)
(br 114
(k 7 10 0x3f52b0f09d255e727272485e6255fb1710b4a90b08f85a561a2328ba8c85a2f0509f214e9fb0709d8b84bc5dfa3f5e6534498f7050f649c343d926fd83ac41670b2e94613a36c3d1909d8cc5de629e9fc5dfa46521494368b590d344345aa834d90bfc3fcbc496a6435214667e2a4494bb5959c2c7ec5e0e87)
(k 7 10 0x25ef520e8bc14b520e1d62223c4793983a360a03ace4f621d0546c1c13983c851af37aaa496942b310b839663ac42e0a8694d95c1d2627485c3546266859260ff1760f2146bd5e621c933cc7996243819e730749c5dfa95)))
(br 89
(br 139
(k 6 9 0x495010952760a86895993255ec1c4e92a4949527b015a844c949576a6415c409432d3b441a02404954fa756a0e28095c4ae4b0b5ea8c4e85dc942ee7aa1528a31925dcbd254057a4052afd)
(br 133
(k 6 9 0x5295c729da7a92d3b64a9924276c448292afd10539494a5a64bd50d97852cb4a3192528a53257a8f1930d92c9c9c90e1428ca95ca0ce95c948cb957a2f44be4afd17b0d1bd9307)
(k 7 12 0x8d8ed13b05888957e85a9472593a7c4b8ce12a6725d322f49d4344ea664e13939492892c657a86b24af271ca3d426c14bd3f4714944957b0d64c1cf620f3920ee5107aa9cabd09a23c4364e65929191430d2d4bd38b247297a86aed0f2f)))
(br 80
(br 97
(k 6 10 0xbb2513e8bcd42e90246c8f45d0792be49a92728c23cba1c503074ac342561e3e440a1e64c360ef51074bd174093e45c4a52f40a2f0722e974abf428e1aed)
(br 90
(k 6 9 0x21e4a76c5c7fa5245d1b4bc8bbce5a3cc3bc2c79c1c3ccbb1792be451858c1dfe2c5e622f2f28cb13d8839e72715397c652510b8ca0292c5d0ee524a9ea5a768ff27a969db1727a9691976c9de69f)
(k 7 9 0x7694a72cbc39532ff1329f0a924b177694a72bcc2953e7a892c5dda25efd1fe24a89859273da8c3d854a350f07868ff125979ec868f38c847cbe4a4949ebf62e870f679a167f8929fa869d48d8ba8dcac9)))
(k 5 8 0x1e6394f97f87cbfd3212b074993eb511a2a47fb960ec9)))))
(br 79
(br 86
(br 123
(br 94
(k 7 12 0x42cdd2512a4664a0ee9724ac12ce6e13442c948ca54769262b9c68a7312d1464a43cfd25b090ea4ac850125a404a325ba892c9c852b93712d325199ac0485a5a8cc94da8f0a596a32214751c622f11254d6021c46d224308ee448fa973ae22d5)
(br 96
(k 6 8 0x9b8b31110ba29921c56b2113112b2995a2efd10f98a3290bd48b885a5e9bc848cc5ce621285a332b25e85c851f25)
(k 7 9 0x49492cfcb31da9a9350e2ed97875bb53588a745993b1d725499192123ae33259a87b3adda40d214d440d36990daa988a3c10349e7e6d9a89abae1224a4d6626d083308e2eb88b548ca16979194491912c73599197589fa5e94c2d0f11e50d2f39c65ea11e39acc9ca533f13b1ce6e80cd5fac9)))
(br 139
(br 74
(k 7 12 0x1d652a8c3c4c220e3e1ce16971d6b510d1e325449257594ac91257e8731930b24e1ac113a6a925789673990d1e2fd1214e54552d2739c9616494fd27492bc4d58f8f12031b3546a9e325a3acc449d64b8691b4eb5a8893ad924358277)
(k 7 11 0x394b5183370b5988ed60a0c3acc13988978c941c525758889da9aa0d661668342c388a578a4c599d65295d7a24e9fcd52528a92912b324aeb24aa56490d0977ea1b3721a3a8ed5a94a8321a4ed273acaf2560a8c49838cfceb458eb4283fcd2834b8fd21496836bf506a52764364e4b51939c9582b1))
(k 7 12 0x11249c9b60cdc7587309a9a61a9d6487309d939eceb5a92724ef53f49d27697c358295125369d63b44da4f2543582b10f34c48925c47e5ac19b893b04971dc435921272bbac30a5d7a8326a7299225d7b0119220c909f4a55e8889eb2143583375192729a4c498d35ca6d1caeb21ac91d6448831cc41a2486a5290a32754baf449a3e9993749c999de1ac14a893bac1cd2a286833aa5c1dc9586b0562ff)))
(br 89
(br 123
(k 7 12 0x8288f2524e97e3213b2717dea3b4f54ccbc518938ae9f6334742ca50b5254a584893c665e294ed85af51f25081a3c8095d929c446497d750347901409f56a07538c649ac0447c957b1112a102952324652a9d82847a13474457a24a89768649026d3b48f85f97a75eac11631cd2f8f93140622494494e72b858a12024a9cc4aa02812762efd)
(br 106
(k 7 10 0x812943f52f408a34be6a52e0c254e646501445355a94a7f27a82962295354ac7c4960a2c6d6404254b15ec9480cf636224951f547471321bcc14483e97b2543493a373d3c8494e23ead43ea6444a950e1f562bb)
(k 7 11 0x47c1424acf56a284950875d92b2576a648694a0813ecf43ecb4ed24e9ca756a28f1b44485849d22712bc957aa310d4153a4341c52246d13255e9255a8bd24a2049d28f1b9ec150d4ab04163253e93a21c792c458c350110e895e89ea844f546895288f94c496168fa252afd)))
(br 80
(k 7 12 0x3b5e61eaf76ab0c3cd1b45dca14b1b22ef3495da1fee50929b5ca99045e3725769fa17c973e48b9de1a8558aec4b5ea0953688c94a6d7ba3e4a1ca7ad352d0858cbb47a9da49d359e93d5887cc9c7aa7a769dd2a26a7ccb41ee6a72bb50eff27a76c5e364d49ac649fbd494a32ed3e44666a24f0972bfc529f317799194b44f6023e64a4f54d8c9f5aab5)
(k 6 9 0x10ebb0265f2578d89bc843e68f2f47ad4204f24ab042650e79887415aa3e40af3f90bcc4c5ca1c4959f9f31b5a852c8490a1a9560bfc09a24ca592a3d6a4dcd509a76ad582f7))))
(br 123
(br 89
(br 133
(k 7 11 0x7e9dab128e56af4769fa9f8bd4dd29146b997a1c44cc6324f63d4b53b4fd439fc989137a8ed2d64a1d52124e2fa4b2b529194b48ca4439a4f2b28e49e57255e83ebd4ed3f5922f5391255eab47a939769fa5265ec93d8a532476a423f4f59fc4c928c97ac9cae3d4fd0eab524a48af50e8f)
(k 7 11 0x25239b242228caf52249d111528ca5525568952a488a32731ea82c9d928f0b95184b4b98c883d764ab54787d3d4fd9c883c951948921444a9a531964a1c3243c45297ab9518b97e97d0e4e4f13f4c116a2e5fa871ecff17))
(br 92
(br 97
(k 6 8 0x3f5031aa51a547e8a96a8fd354da10f54b55122f5031217a9fb390f554842953255ec3e0e871ea6a9521fb174188bb560297)
(k 7 11 0x2547ea062ea31d62f9023d5253f4d54aa4c1532b15321528752b57a355210ea3c55b0b40ca3a16a910b5292583af5268f20649505444d521ebd48488c0e5e1019faa480af420d4a44c5d46872062a46ac0cbd4987aa425eab61620ad512afd14a6a94f7ea0c7e8a36ac04979aa514a528abd255fa1bc9392ab62e97))
(k 7 12 0x4950743d261528797ad45a8d541d0f54b0c4bc54a8cd55a86ac0c83813b3587bd5aaa907ab55529761a848183da55460f66ac0c58a166aa552613b4a952234d524b3b5ea4c0dec14a9520ea4295d7b0b47885894bf62e95212908f18c84ed1f3f928f12546ac95010b1ca4d592a026f8b83564a80cfd260ae8f85af52ead)))
(br 127
(br 75
(br 92
(br 114
(k 6 7 0x9d226ad15b2d15a45d1f6ac048b9aa83c1425ab1568a4c9e0e49d2d6ac3485a72798714e43887e2951f4d8392d25a32a2d5b21)
(k 7 11 0x15b2d14b56a5b1706acb44693b2145841e721ad83214a91141c96b55530515a9a9073044e8a946bcc4695225aa09b49323516ad90bd46a8d58081b65a58b55761aa0f637ac48d4acec4986b4692d4bcd541d628b56c342962221622e5ea55684cd0aad8683496222e5ead2324664297bce6a24f0d44519097c451956cb5aabd))
(br 94
(k 7 11 0x4250d4652121a8ba32908ec2965a90c4c6ac048092a418951264a90721a984ac05139f84195c938bcec58a0218c88c84969cb0b898999e284a42614aa2c133b2aab0d9491146497c368a232b14049f93f85c4c8892f25f11426c24be1a80cde5a44c572c444cae58a5f379a935083a2c342c43b44c8396d564275)
(k 6 7 0x354729e6a10b16a92f2c61a3d48344e4244cb124297a268b72ab45281268b7ac84588b144d162768d4ac355ac1)))
(br 71
(br 93
(k 6 10 0xe53e444daaa9036b561a46cd572846bd421e5ad54c44691141497cb497c35aa8954ae43d5f22368995dcaa115240493225ca4fc8926e89b057aad)
(k 7 14 0x4b5f2a515244c89c3df24dc469c513728ed1ea3d50196be489946e550ad4bd2422649372846c358248483a4e4dc359240410ac12bc4c49d8228a7520c85a54e583a8d7aad03ce7e83bd505434ad25ad5549054842ba0e43cfc4990e4f7285488742cfc4f5e844dca5ed1c90c1d1615b3f09d82849ab5eb2115a43856c9dab0d152435212b9312173f43827c860ee51e6728a39cb2f15a72c2d4a83af546b9))
(br 92
(k 7 9 0xa6a62e512f5ea1b1124272bcc27642485ea8692172c1c969015e91b728e586b5426cda528e57984fe5a435ca9b23272a944c65a829ea1372f86aa5aabb1aa4b4829eb214585a9ea3d5ab2d549018690712f96a957a45cf512f90a374d07b4d92146d172fcfc8ba423561b3120a8693990c1dcaa3)
(k 7 11 0x4fd522947b4c5cb1b13f90bcc8ca1ad50a98dbe5072368c8f31e73f1e7079091314d4fe7a98c6c3887190c1dca44c3bc6c90c1df2b5041c6501202a92027abe446d39809eae512d7c91b1ab1372a6d6aa1))))
(br 131
(br 75
(br 92
(br 114
(k 7 10 0x8c93f47e42f3039d1c58c7e4a2a24394d2fcfe424843ec143786f05d214be939fc364f0b1059c849c869e4c52112725216485265f9f8fd4942b54b214163f170929746f5e886a4a41588a14089ca4f050f282c84276bb195287f0bb5b166529213f4428bb0dacc2c92d1d0f2f)
(k 7 10 0x23c859871f25e85885c844693b17828598a54150219cc34ac5dfb3910d3d45497a2f53725978bd4840c65d47a5e37c3616254a2c342952a2da9594895a2bf42952a5882963f211e2b1b189375c962ead04aa94939088fab6aec857a2f5aa09347d1aa08a597c85eaf3))
(k 7 11 0x7e9aa4e616b322e24b177e9ea11b0b24e1aad051444d764ad5a39ca8b9110878ca6292d1c92b96164a5214344be1a751aa3cd1e83119798d54361612e2e1aa86c5cde9522e355e645cd58f87b26ca0c9d0b47837b550d3ac294f69b97c955abd1523d4fd43542c3))
(br 97
(k 6 9 0x7cad47aa067ca84518d53d47ac845093b2f81881a42f50b2fd07595c144152685a1f0d4a886a7479a8d7ab9)
(br 89
(k 7 9 0x2f4912b4e52924a92792b2423292c242a64b3f40e8e872728ca5290929484de14a4bd92fd1053954a64c84e62f46f1ea20c9186a049292551872ae60a414e54aa94828ad2f64a2b4524ea5264a9586b264e2f54716a7ece4436428c85ad14954bc6f92b950f0b)
(k 7 11 0x4983095249c85e63e492bcd0b13b2f1e73d50ad4bd1217982a642f31525ecbe4a24272893c957af31822a5925e89549464c364f0b51ab47e9525e9ca8290f2b4a3a1e5e17a7a9cb217988cb9418dcb2f25e5697a7a92172bcc929fa82952416422b61a49492bf57a10f252732172c2d46b9))))
(k 0 0 0x0)))))))
(br 97
(br 83
(br 131
(br 135
(br 134
(br 151
(br 163
(k 6 8 0x6f13a6098c2159a67212730892744fa7e855e9524249913a71304329425b632854a96c4298a2744e9c4853052b03)
(k 7 12 0x4aca44ed3a60d54548ce5953a60d2498a925d14d8c89d214166f63ea569213a7d9094930439c26de12a972a48512a9d306528117a08633a1428575429ab299f85ea14d50a1429534b922958484a52b5357d641cc816284e96c734ab24609ea928972bc9d13a7b13a714a8218b2a84cf3f2529d3050aed))
(k 7 11 0x4ac94f910a9385d6329524e8ca156266cec28e54d6b9fc0d0a2447b13f37a124b95e711491c4ca424134de4090d42854a82790e8d3144b91a64a564212e488f638982950712b2655e838994a14aa156329))
(br 122
(k 6 9 0x4bc4293a4ad2a51d2f549f3310979cd2a4bced54c945497d2ca9f2552f06f97a044a9753a0b910a81b6cbd1b21)
(br 146
(k 7 11 0x90b1426ec966866abc7e865324a11e5da4459a7395a54255fa6686f2146719b3f76aa4578655492128e97cfc5899a2047b4a831a047b97d4d2e26e9f4ac5ca522c6a3975afca4cb3f0cd33921609191961353428a0cac4a50a4b99b3f1214250a4beba66d4cf2bd)
(k 6 8 0x62a128caf44a99af901c432a1692959487112e94a54596a6858cbb42a4bd1425cc0d0a4a44fd524bd7b316a92f0a94ae62d51529589351e060f63060775a4ca52afd))))
(br 129
(br 79
(k 6 9 0x2f4888a17e850a1e1a8509d214c194885445da142851d664b048c9929d86a5413d2a142859489d2162e2e49d12939bdc3e53a4f8f8851f44bcde9d13a8d90bd48684f4fa6f234994e9213dd0ac5)
(br 100
(k 6 9 0x3b486b345349d3045565e2749e4ec94d6d473f86a5451851ca44ed365ec5078cc5290a99fc365e4a63ef5)
(br 72
(k 6 10 0xaacbc4bc8f29a609beaa50a542367a25e652161a4a4aa9430d4abf44a9452149586bb423f458c837a233f2ab2f86b348890908d97c467a10a9528ccd0dea6cbe1ac5)
(k 7 12 0xa30a946955544ca50a544352a1e4a142bf442bb44690ac51e290a1223c858687918a8d88b343290a7a8f531451d1762cf4f728e88b367e1da3f50d4e97a66d14769fa4eccd29aa186a14888a186b14234a186846d4642f51da13a46c85ea62ce65e67))))
(br 117
(br 79
(k 6 11 0x4850a27493b049fa4e50a152b0d21a2f64a27ef7428712152aed12a869274fe7a445eed5049d3f4ee1ac14a91a08d4993f37c9daa434d54292b49d3b05)
(br 72
(k 6 9 0x24aed2230520a19a76cfe4aa919a4ad270cd4793b3f8288c8cd92cfddab304467ecd9293982c5c928d50de959492b12a8f9392b49c1bd2a82cec629aa828959bd2aa1494aca8e4662237b367f0d)
(k 7 13 0x66acc274cd59890b14d53b50224e78cf5213357a304651528d2844a90aa2a4abd242c53544367e88c142a60aed1da2544aa3622cd2ccac3b44793acd19ad55990523ed55484eacc6aa0b2b13a40a3c4eabe1a14557c3521334428f257c957a83)))
(br 123
(k 7 10 0x3f464bd5051aa76a0b110653c4d54893f2513e496727a8c94a8ed3d4a14e9231932f6692f18a495da66a446293a9f1ea3d4ed4a98a66b267eb32521ab3f888858c88592af4235ea6288fa46f54183c50ac509d2365ef513b054f89d05f4eb159321)
(br 87
(br 147
(k 7 10 0x32a0b0d1da0cb553261a1066f21aa982a7443437a756609964c3552cd21a464aac34ca4acf392af45361a274fd3b49192576ab30d488ed79a5490890a75665e89520539094a567af37c838a444696640b261ac5)
(br 159
(k 6 11 0x3149d2344bd8a8127611246aa44491146af44957a7a98a81978574a986a5478af446b1425622cd2ccac195058693a0ed94a1afd4a90d62a446688bbd490b150233566495053d552c9)
(k 7 10 0x46b1462af4cd18a66ce411b3d0a937a5491b36560c966c94f5122958bbf45489586840895378952ea7454a35ea19cc9629253149566c8488a329284ae7ac519212b1149656cd84812b2366a0b2b1ea2564b177e88d037a0c8bbcdea9d256bd0ce64b14236562250664b364357)))
(br 147
(br 81
(k 7 9 0x64c8412a7764c3495881435220ef0d205933f10d31866c84f92aa979930d3b9253f50d3b505958bd2a48119a591024e9054bd3b86a446289d4352ac99f9bc429f23cd7a1430d33460c14435da913cc8299a1cc6f86b252a8f)
(k 7 11 0x11f19a908cd7c8cd9fce414192a0aa99f8d5335f20cd414df3b23e1a911aa76bcc2cc60c352279cbc354fd1254abb450a4b05958c9274c59089ec7c4acf39eb543067a6a98a4e53b057c83252ac10c164acc4aa0b2b065284aca0a911824eb252a8f13a3049d64cbe1a27ad51294abf4ed13d6abe431460a567a3065f0d18b212a221a95608ed21ac94ec153e73))
(k 7 10 0x12141454b343c962828a3a2259953256691f4952905d869ab094aa44495f295882cae4245c84cac95993214783c9429521a8d222cd11a2f4c2235522359a2a6726702052b257e88d284628954b90b0986a44669024e44246f86b352a12b0d54b267ea3)))))))
(br 135
(br 96
(br 74
(k 7 11 0x54d3732a141e9e49491e1643d40a5ce5095d3632d50d5a68be9aa6f2053af52621c432a5731526524fd2b3d5aafd089aa8f54b86aca416dab2f22ea3a52978c9434bc9293ba1df44c6765265e3acd594dac92840a5c85a193150cd597d1cca16c479498b9fd930d)
(br 94
(k 6 9 0xf24d8791029b3e8792564da14cb2507d1626525e854dc34a9858a5e85868a9a5285929292a694a05ca10b136ac64968ab2a719729196a8d58682ad0af706f559e64a89)
(k 7 13 0x16540a14fd24a136448f4c91944fa161aed02ec853a06f2165e4bdee9d4f87ba5c908f34be3244d2f9692d9ca74a692186a1502f513e25e81869f2d51fa8692d434ba09122499338993f89124c9927c9c2d886a329127d2c948f22924cc365f031262e9192e4931ea9927913484f740a5cfa4854d1364488132bb494a42589471bd692ea98a92652cb1997c350ae5)))
(br 124
(k 6 9 0x2f5124ab942269d9ab142c5213e9312a647d3722683214e8b105d9ba765af502ecb5425e886a24508e51cb5939cac4ebd52a1530d0e52766286a24f58984b61a80cac27467988959a90d96a259ad5)
(br 117
(k 7 10 0xc5394cd1ca4a99a8f1524a832913354944ba5415332a54ab92a157a494a9047d4e329566c445493149492a557a72a1a4c47b99b2d1ee4a99b2519a4ac35124351121a549114ab3656394849ca08fa5cd53a9533632d5)
(br 152
(br 106
(k 7 10 0x7ba747ba243f50d428669fc6687a979f9177b88bbd4388f72b2253a9521a8b88519a7b9f8669ee5622ef713a469555750b2f7a89d3352d43512a90bb19c1852a979f84ea543988533b36561c4cd113334e29d19b2d8c8cd2148999b2d20288a744659a6744af45c92a234955488d0ca959589d25e322f4a6a6a9d12f54c344ec6512e5)
(br 114
(k 7 11 0xb1254bd10a27c8d3385e9eb474789d2e52b3d65e0e233cec8992b472525ccbc0f26737a6c9d8b1a3a5ef54b8979ea9d4d48fa5e9a854996533f05bccb139da5f032964d65f2b3dbf45895214b38c6454a96f54e89b22e4fbd66e26cfd465722969d3f652f3)
(br 94
(k 6 10 0x2be5e8901ed3b4b9a8ab9289d1e4970f24e9ed2a25e89253192966522e9fc950b110215e3199a89592bcc4292a1c4348b238a15362e6959c485206336567b12a3c83da54794ea5ccafd)
(k 7 10 0xfd11a3dd0a4bc4be6af34ebd4494234ce2752e1ef353d9942760695897a7432a6af72fa15fa1354ecbc3da5efd13af37aaa42648c92e8f1567b88845d1f2512145d3af37a881a56ab2061ed361ee57297e8852bd250971ed367abf61a95))))
(br 159
(br 61
(k 7 11 0x78a5af526a4089564c345e8fe2f47aa552e0fae5254cd4cc945488ca559a1948712daa8f19ac64a9c957b111294be4a4bdca4a89aa5297c345e93b4a5cab921a954d854a8425d7a5493510f2972ae49aa2e97a530d04b9534994a1a953283de768b8f14365e8125a1ee659a9258b8f197aa4957abf42649d7292b225195e8669948910e4952d7bbd5521eaa91ea3d5192da147a9298ca5c449ea8c9fd2ad5)
(br 68
(k 7 11 0xf51ca4ac344f92a7299a394cd12f44c794b84b5d8a9bb59abd47c942ac8f9288576c44102bb4392e2ad19254869ca4b9232f378e52a492a32951ea3364a8c91986cbcfe2f48744c4bb351e1531325a3c4a992bdc54b34ced5)
(k 7 12 0x444aab542536d44d72fd0ed7297a3552b251da3561a7e866b5552434d512d979db251135cbf5cb611255e840cbc4a929729c41e572677ea6c4a87b99a675e832963163a3a528592af4769534a64a953951e33420575259ca956ac64868e52a4959292d12b3524b17152408a978a1b2f7e8f708197aa42332f25a55aaf5)))
(br 166
(br 68
(k 6 11 0xf5192e50c94a9ca3344bd2e4299a54cf2bd47c940ab92a32855ec447a92a2333512e4293554cf32523292a557a4941e5732172bcc4249d5e89d728bd24ae57b8b1c659a4950d07b4ec652ad5)
(k 7 12 0x394953f43cdca710694bd7a72a06850b19ee84a157a17af30bda9a0686a3d2a255ab1912a4b42ec95caf513a2e8fd3d6061ab2b3d5ca0855ca1a1e64a405ab2b13a9287d429ab195e9111fc6494329354949564e89786a6c9289787325caf5376888d4d9a8690d4adab192a68692b6abd52a7b))
(k 7 10 0xfd45c1aa5d97c34434cd3287d3cdea2250d3d5aaa921a1294bd3b197990d13532ae447e6a96bd5fa202f76ab948c842d543dccb353162212d4d572657e886a242259b196aaf44657a669da3948cbb4f57992921a94a6cf57e8893d49a81ecd61272c65aa95)))))))
(br 143
(br 121
(br 93
(k 6 9 0x1ea7ec5d211134665a7e91990af45c9124f5822241f4bd3793d40b06324b4974c4c189b944b5aa6284f513214b57af9)
(k 7 10 0x25a9084ba55fb4526a7a952394959c93d3d42ea55fa90a746288c9e57a2744aaf6422f4957e9cc17a72c6458c5e5a45dfa17a4ea248ba5519117469174ebd643631357e9da4d547728b31ca4ebe4fe3552b1fa5e93a98cd46aa4a96be6023b4c527ad5242174c10c13992ed59eb963327))
(br 71
(br 122
(k 5 9 0x3e44d5478987ea4a40c5e96e5064c5dcaaf0f93053ebb182305760398c6973068e9abf5cb03)
(br 140
(k 5 7 0x5152acd09d8284b65ebd72b04394e620c82b952e182e52f41cd12cd5d89f39495335d6d5)
(br 68
(k 6 9 0x405664fa7481bb459b345793e496020f24fd1732c9576bd1034267a45d056084bbb43992e2ecf2bd92b94728e620ae54b8cd7589f22682b94428cd39af576d5)
(br 50
(k 7 13 0x93a065daf47eb947e99235435566fd2227ecc65619a57acc3f5667c8d5608d575a447e8eb25daae53267a9511740dfa3e5aaa112a192953544892acd599f225caf22ebb5e858566972a6bb4249f9fa64c5dcb2519a7e9ca5e92e759f301)
(k 6 9 0x2f46a899275ca7d1aaa11d628282a5c7972992950c18195e22279235d650935354e5415723348519a769fa951667c9034ac1415e7b2cdfa25582e5142335d61f4815db54832b)))))
(br 61
(br 114
(k 7 11 0x40e6a64a745e92a1f4f5256523b432a54328659ac0494a6af54e84d4f30313b1e505b093f40d367aa5d72fd092a33534087d256525cb0423282dad2a44d0509532cf4fe1c4814152e12b19758b5c144ec05eed5)
(k 7 10 0xd5448c11aaeb49d2a731da7e98a7f2bc2f4d57583caf52e18a8118a7ea755e831114e8812744d53b116297a0ca1966a9d0654eaf43b936959564ea55fa1fc3f52a9717af76ac047e860a74b31fa7aaa5ee0fd4eaa55e18a9d3044ebf606c9))
(br 151
(br 129
(k 6 10 0x5992e5cb940fb3172945808972ce929d09d2e5ca4ba149e8bb3249d8290929b0172881274c9395ea669311664bd15fa991fa2560a4149e972fd72921544c9395eac1)
(br 123
(k 7 10 0x232829fa2666ab345c2a4b34c84baf5ab01166224b34c89560b244284eacc894c8896a87ea5490a2e9d35439af5829f0f54b96626a6527480a04b313a894c8328ee9729a82a25aa1ab3d1931746582e5)
(k 7 9 0x7ea33171ab011ea205822742fa05321bc89465aae504b4e84a97b453984adfb0113a66b2440992e54c8fd39472af582af0851ca977e8a9112e54c8bd2332d0972257b091122f4994bb95aa13ed51324490a264fae510a1cc6f44af582bb)))
(br 171
(br 106
(k 7 11 0x4890946506eb1173e4e538a5c729d64b8e51f44ba05765f1ca2ec12a8cdae0ae59f8bb3ae5621272a02973ac4b5124890abb7c9bc9f84acc62e22f3120b3f7296621296a242265a20a89195cb3d3d5f27f044906a9395ee22e91404e54b854a0c9126ae57592d33422280985124451942af43d60aa9395763f)
(k 7 10 0x254a910618b215daf4648bb325ea3e58a1925d1f4968fa657299a1929509759b14cd88a6410b35818bb1f8bd40ca3a6ae50b93893d4e8e57ac5d2e2f4ab2e4329569513d9aa744d53a9959bf4728b3395da5e82ed12bd55972c1))
(k 6 7 0x394cd12d6299aab1523acf75e87bb14cd4cc4425cbb12b03558971ca855cbf47297a12e4aaf65210abd55972c1))))))
(br 123
(br 151
(br 114
(k 5 9 0x449ea304ca215722033d4950227a4c5ea44a7444b566a4c49eb0593172522f58319)
(br 128
(k 6 9 0x9d1354eb144f606cd2a6bd1036288897297207235ea8c2cd3a2cd8a990b38bbf44951148d7a4c62ed5)
(k 7 11 0x354c5111629217ac0c7e8d548d7298881c8deaa90813e9354e8f54cacc8893d464c18b8c58193d24ac126566911fa6a899046d2c5b3c622d54493d3d499598fd1aa45d197aa74ed1114a8d544af5829f2322ae7a3044f582952a53a4151976882a2f3d7e8953f44aa659a40c7b132b3628a92547e98317465eac9)))
(br 79
(k 6 9 0x11918a9bc4427532224eb429176a909445191924e97a7ec5d834318a274ed2f4c5889fa44444513176a835512485ea9d0d544af58267)
(br 87
(k 5 8 0x111484274f63066e3164eb3222bd39409d809ee2250c809ca7b7e844af58232439b954717)
(br 159
(k 7 11 0x18a6f1324eacc3d60a88923496be20a7d1fa65206f537aa42e5fa6689ea05aa25a81628c58cc5c4e9da66819ccab37e84b967116288112a44aa5aa9113a2744ab34519224eb1622274ed3d5822cd171298bbd5fac90b90f6652246acb49cc843b5726ac94929fa6acd626494242819eb04929292529d7a972fd3562e4e428a818ba82a98bd94b0632e5)
(k 6 7 0x7e9ab132f52123289b9448c80c4d5246460c4dca3b50513589bf56649472b04808f19a90140b545153d91bf62e7f)))))
(br 115
(br 87
(br 140
(k 5 6 0xc518ab3146609e6951464acbb608a2c848ba5f2d79af45e84ece546243174bde612140af582e5)
(k 7 12 0x1ca9592c244ac4488c34435054e99a3cd015e98a4a88098a812749572c5c394bd48e1218ab388864bf4a587b19272a667f2f869392725d9e72d24a79982e51ca5987b9198219ac927ae59fbf62e650f34064a668958292112d988f39ea4b1772895242325cb2f0a94e92b1186a247289528b577e8c13f44ec860a274cd166c51fa95888a112197a642cca94e98a6692b110cd9fbf61b2b))
(br 159
(br 81
(k 6 8 0x812746692a4086f4ec3428499669194357abb0cd2748c9129586b2490898a4a891024ecf62e4bc64c961a17b294343e97ab927632e5)
(k 7 9 0x414649ca204e55dc3466881425ca334e525c409cabb86c94648c94a8bb828992a44887b64a559a12264c0c40aed8b111927296607f86b2486b94f64950d12f868b0c3432c944ecf62ee54bbf4256957e844aed7a2620f2813264a12e3fa067b171474a4fa5e897a05299ec65cac1))
(br 151
(k 7 10 0x45d0d12584bcc8b90986c04869618b892c5d0943512e517a9088986a2e33480af6ae4250d45c18d12276335772a8c4261a5492d3f448d024490b09112c15e85c93297232848b95193289232c172aec26464a761a4450d6693d20298c450d7e8912ee0a2149d20a86a658a4c4c118298c5c3269a98c35cb03)
(k 7 11 0x82905315f24b50925b113f61a183214944ec4dca414c5262cd3f606444fd304729ec66a0225592204c972a8c7e93d72bce2e1831722ea31ca39582ebaf9fc599ca1257ebcd0124ae58b90d2f4f92ae2266ee51928c91218319225cb1751895a550d3344966e2333912b258bb95d63347f305012328699a4adfa911827eb96068f))))
(br 139
(br 87
(br 126
(k 6 10 0x234ee959cb0d17a4693b0119a46a841ed52469ca2032f5e8a12a59a6525240494bccee2cd2316691c044bb9459982f39e8328f239acc32b06569512f4087120451c8d1a3cd2af5)
(k 7 12 0x3341e4f995a0272af44a89d3260a3259a325ea404f52b30d7285492acd92a64728813959217a335432b404e53264a31446b9672a309aa2465254a5a7e5492b054e8a92559a2ed015e82053a7b62c447292b3961a0f32525440aec46512e55eb044684a5029d9683ca74f962898a343d51990a75ca4d4a2c944497646525314f32d0f2468e54492b2126a62bc57af3))
(br 159
(br 100
(k 6 8 0x72aec3d60639576990cd59bf42edca4a9054eb04175ca3961a4358a31444b947ebd51a1130d668e50e540c6472a253aa3)
(br 114
(br 50
(k 7 10 0x25cbd13d2ee1a1f50d92a642c67a23e8e25f0d06713c7f2e97b3d40b04868f908f5d92e57cff7d9e81fe4b130fe12d1f3da3a6ad50c19e935204c13f826b13b0ae42e92b0d25a94a6af52a2b0c952efd)
(k 7 12 0xd50fb0d314988d58692d92a242f4c51827d274a21c4c51fa6098a28c9093c5d4c9f65a1f49d82cf49785d1f64a12a611c4479724e974817ebd4ba98b191ea2f4b90be9d9a9024b4bd1033d608814d45c9744666abd929252e44e97227492a5e52f57e9e451e327a90d4c84bbd5fa465aa8d))
(br 93
(k 6 10 0xc517a6299b2f18a6683ca3d7b2514512e44cd5255e99a0ee9762c44103255eb045e8bd25e9ea052e2a44790ebd12d89a5e3e67a813282f62617b193d5477d20a1fe1a7ad448cb351ad5)
(k 7 14 0xb94f52513d4ec1450a7a8cb345092f29305334ca2867a20632d51f22656613aa125c8d40b143e8e26294210278bf4cd43488946c511a519d628c348e2cd4bb54ee3f4c507e9ab3d18b612784b18d1e9709547bac3f692354fd3364a11f47868d5629fcca12b0d24acd28ed5448cd088acd9a8f19a4349d62a8c82b0632911827e88d6a862a0b113f60608d82c4525355d69f))))
(br 151
(br 96
(k 6 9 0xe53d45dc643f4fe81976651e44f45c995fa25a25dcb4b40deb592062f577111327a93d13d39c352a4153ac9)
(br 152
(k 6 8 0x404c917abb101669eb030f19a99a6a9eb511013264e3d6069d05ea3cb9434ba10a4492ebd2069d9a8f308946a8d92e5)
(k 7 10 0x12d324e50bd0fed5969cabb1355d935265ca10d4cb95932725a6a89d4b5ea14b7aa05fa2f4354c596a05760ca175eb4b49c2e4c53d6a33518a48532817290317a414fd9ed44205aa5ecb48088ccd5e69d1014f499408b99ab96d2970fd3d5e6334bd3148125a3cc9f4053b353264e4e50132606b3)))
(br 79
(k 6 9 0x11e205aa79be47e9aa79acc828fd2f4f24349d64b04799056a8857c8bd60aec41622305fb03085889aa2230539488b551eeb)
(br 71
(br 183
(br 122
(k 4 7 0x12a40bcce5192a32ed03)
(k 7 12 0x829cc285f260a8c2f582bb1aa8290d495caeb096af64a1929d8291125a60a05aa4049113af33252a304eb0fa4a899274952e8bd40a5c929e4c972cf42e9026486a97a305cb3d0c960c14e64f472d64304e59ea045e880af4817e90d1832572d2d2e2f47c982815d9113f606355052230d09592b95d66519a1014b976bd92a0a2f5110c14b546816a9213543e67af30ca2f4f264c95ca89))
(k 7 12 0x2052272cb4f10895e902bb0a35e9ca28a4a982bd1f260992e5ac859c94258a19ab559a1f2e5254b382c9c4959a6a9022452a24c8172bac41582416223d5fb03182272e5ab8bd2045ebe4354fd408815eb05763945e8e540a244e8cd354feb31aa3553a2f4a29748172be47297a2f492bf4f22544b204ca25592c193872ce440b55d75f))
(br 175
(k 7 10 0x8699a7297618a4a912c951c947aa1a0ca40cf50d72b044c91a27478a647b1c88d4e4609ca46c9cba4f49ea728d40b544f5f2234f16a89d7a88c89d9893d7cc9c4c91abb72bcc3d89d598992049d25582fd)
(k 7 11 0x12d274e5444fd25a72b547e982395722ece56a8fc8286aa248d2c87721a928d5989f2a91f260a050a670eb959113544e92afd808fd242a2a721667a81729ec2c8793f49d8086aa048d5d81e53246d1c817288d2549d1ea72cc48930592a30654a8f924a3f67a816a8893e47cc95ca3e58a08d40c842c68e274a340cb5eaf3)))))))
(k 7 12 0x6523c599467ea744153a668404f332c957a1f2f362880983374a52a4f52504acf53a94bcc4abf5cb090cd5982cd8aa29daf3304a2c957a09d59bcc252815eb05cb191010eec9448cd254e50b34e99a4a9ca8913a325597299532534b33e44a9467712e59932651525e92a8992865224328de9586f72a5582394648b39acac4699a4a9dc4393d4a99a404bb324e597995fb0d)))))))
(br 115
(br 98
(br 121
(k 5 7 0x1567f10e3f9f31b1ca7caec2062e8da022f4952ce322cc95a5622af)
(br 76
(k 7 9 0x43480901408c94a905495f223721495cab50954850d12f86b94ba40425cbb97c34f94093f2ed032069788aac7590d4be0640521495117b8eb1cd0e072c364b3f28a55a2283c7c82a42206027294786cbd2eb3)
(k 7 11 0x3fbe44a89d7297b1910e2ee5e136ab3fc342069b5c8975a90d22481a5d5640c81a7481a5c8192ab527e27e6740606ab1eeb310120d3a4b9218699a2447ba7566af3dc4426d6a43a0624cb375890bac4365f034b95b14248c94908f99c9c55f07)))
(br 92
(br 114
(br 71
(k 6 10 0x893044e9cc224ce137313045593a893fc6c989fa3f5830307d3f582a324a5888cc6d2f5588cc0d175188cc6d3aeb232174818b88bd2e3e484fd436a244d1717a2ec664a97)
(k 7 12 0x86a4c2fa7443482d34fe9b152598b321c7f4a923123a7a1cb34e9232365d9bd1f07b8f91b20a7b2066d9f9fd3604fa7c340652fcfec220c7b9265fa7c5c97859cbc7b329371f4bbf48d97645c8fc652ef312a11224e327d3f52ec110e27f1912f4f2791953c46e0a8683d97b2951e333f3788dcfc5490a9aa24214319f4959f93f3589d2548f1910d0f6fd9fa6cfea3))
(br 94
(k 6 9 0x1070ce3de4a8525ca3236f323611f0325e0e41c8f51c34495e64b44643acb65f3525b2551c0423e362028f819ee405075189abcc8b8f78fc052efd)
(br 126
(k 6 9 0x40c2573f41e0aa9032a0a973dd6621cf708dd24cf0554a744b939439462ee1a48c9741c339b60620c6d10e8d9767b97d0754a14398a93f89592b3fc6cf7418970ff0312e8f28e0212f1746de695)
(k 7 12 0x2a52b2ec59c041ef014a88f25d67251461d68388a0e0fa8f20e25c8360895bad0347a75663dcc11d614d8fc6d0311a4ebad1e3acc13fcac759ef014ac1483840e0241c44978eb40e57074e827e7b23dd640607111d681c1ca30fe47824d3a8f11e7f95c6d2b0d))))
(br 89
(br 87
(k 7 9 0x869829121aa924a8092f86a647ba028690d465ca41c389124bd2b80c460a9d2dead9ee2052e23c79a229d808439032550ad423d0d4491943522232f33f53a122c17baf4889820e7577e92513593bf5114791722f6f7984264e8bbf5ee23d1130495bf44150d95c1d2695)
(br 75
(br 114
(k 6 10 0x47c2760251e1b2f2462473f4be1a2763efd12597a268ca3ef309797b1994956c112540e8e46489a0a8cb04fd10da3c964e086976b29ad6c86a3221b4b92d1e5e3f5251fa4a50992a034b3ae3e8f)
(k 7 11 0xc123c47c341d48160a0227f1f79bf4978832560e4e42567af305d23d2b017e9272333911f0182a744fe4a11f253a8938819fc95e60819ea5a4ecbc93a5a2564a8f80ad44b48485892b0993d1d019290d12b017e8a3c64fd232839270959fc644ac268f256082badf274bd3f10193c7de6bd))
(k 7 15 0x4bc415822849d0729ecde957ec7c46492c368e12b0512b250654abf63e8f0c12f872d1e5e2750710720a674ebf43952ac1378bd11972b0420e979d495464889961a4e48c9d488a460a3f5ca9d1ca80ad51f0316a4e843c950524ae54353213a6f608c14349291960b948890725e95c460a72a744a91180838a6483a5639a564ab547bac4056a4950520292b9532132e56086512aa91ddfaf7)))
(br 134
(k 7 10 0x10332427d1c2927766aec57976991d611f2b57897a7ebb1764ad5f270bb9fbad9b251474add62569581c1c2568e64877978a33789d334a3a151e07b66b244a95d5e1b406d42cfceecd5dc6c5d9074e8bb0db35668af2ec9d0af2ee4acd3290752531514a4a6a25ea9a2a74ea2072b077588834b9474725ebb428479cca3041a768e971238086b95abd2afd)
(k 7 10 0x1ee75c041d73d4ae02952ba1262e97709a6be49293541c958cb342ee5e4fc479b63620613a937595f2b4a84e67b1b13d8dc1d5245d0711e4fd094ac945d92a4e4fb1b1398da75f305101a29019a89cb364a0aa32d1466cd52557849c6caf1230be4bcd55f174a89f9ef1f0819f8732055e27e5f4ec5c4a90512b82c1e921ef3598c6d5240447c5c2ecee1c45dd249537855d1cc92ecbe47c6e06fd)))))
(br 123
(br 89
(br 96
(br 79
(k 6 10 0x891da75092ae48d97240bd4da76ad420d724491b4bd1f7aa74324e6408e511b9ec14f5368f54e83ca4d117ea541e4939292544846cf239c952abd)
(k 7 12 0x76ce494b947a93a1db3941cea49495488791f4751729497dcb3f091b5953838ed1292e47f6b72c7c4e89517b25488a3af5053d4fd24a7a889a4bb4ea254891593c97c44a33251da3d519399d43b6525c9f5cb2f02e8da950b99c921aaa760a7e83aa5e98a4b470671d53b39325ea2749724a89d2521768930fa9ca6c3a92f3ea5c0ba7eae52695729fc2656a5e892a3291265ca2447ace449b952aaf))
(br 76
(k 7 11 0x192f506596b14398cae5101408c9092e519e36495e2b50c539414d8a72c7e4a3d50123ee57e91f838c53d46289d7ace42049d5a92d1f49d62c04275ea47e02484652ae4ae597a5c4e82767b015a898b25ea4049d7e925274fd72abc25d8a254f515678cf52d5a8957e8829ca3f5174451b9ec04890be398898d93d2262283b1417c839abd53a9f)
(br 126
(br 51
(k 6 11 0xcd50a443e8eaa913913a5cb967e4043e8eaa92f4408eaa11497a93550a029d2e65e970f55497217d48d357aaa53a7f0839f5725e9071029abd53a9f)
(k 7 11 0x254a912a911422863e730655492213989b95014e8729952a7f1524888ba0d014e8cd2029d50abc5089539865086ab0a18f9cd2209d3ace466a4497c04b589d2e65ee54b8b10ca950ea72a029d09b24dcab93f864a6a40a843a92640502951ca1ca9acf6029d5783eae4bd274a11421453b3d17a7726c4a93a5ec1d3e71))
(k 7 11 0xb5244488e69516a628c5245014e9013252a7f16a4884498a8ba0c47d2f9ac053aaf0cd3b5422a4734a8f5494488cd3b5434957847d9a91064b34ed50892b34954893c9c89fb3522315051e2cd2721d4919fbb49e97095093a4a760a6297a3259aaf28e1e25ac958a444c92760a24f255e892a7349223031e20eaa12552e4e96b3f76a7ce307))))
(br 92
(br 79
(br 96
(k 6 10 0xfd13692a06ed1da3f43a96aed408f520efd4a9553f4ed242f54e905485074651a4f1da3d53a1ea6d3f52a09b41e430546db4ac93a6a9212429d7a9ca395db41)
(k 7 13 0xb541427642f5222ed2f4394da0e2e52f52e4d86709d2352587a3e1c62e977a8bd83bf4929fa838751478ca0e7d2f91912a2d4c5394394ed9fc64fa9725eeb0ed81a4307b6862837c65ca7d12637a745492a1f49c92f1972bb6821253ec64949fa1f47992c1d7aa30444e27d4b917444da236889b5364151225b0f40d177a9038390712f01054c952d4494583c457ad5))
(br 75
(br 114
(k 7 13 0x4651710a314fb4105ec5e7f250ba14d410df6d3e90b465da17d195ecbc1f54f29896c3d1f12da392717b68851314b61e4a52da794c94a5af510a9b27894d3c42a6d7a2aa496fa82a148b89fcb5318799ccafd24282894a05fa7688ca82a33eb048f82e8cb2d8290f12a45d474f081549948fa6dfad5)
(k 6 10 0x1eb0f182519aa444653d5fa4b4c53544b61ef510a6a9ea51bf5031727e4054645c8313f969ea7ec3daaa91ea76a0303136839292144da0f257e894bf5aa24afd35602bd))
(br 63
(k 7 9 0x3d61e60946304d5182fd28e2e95146415016ac0c8ba7e1d739829ea25ab53d4ed5183288d24a7a9b61f3f7e89fcb446c1411b3f96bd443e7efd6aaa44169a25494a629d0651b67e9b7e8ab13f7ea6daa1fa46c9e9b608c12245f07a2ad0a42d1354cfd1723276a4644c0d46e5)
(k 7 10 0xf54142152b17107147397a9da41511405ab0320a7a9250bf2d3d4ed51819e1f3f7e9310ea14e1f3f1fb076aaa48c93f928891497e8a992c1e1e80af41366d1364e9525f7e8a927e9b6a88922e8188cc0c82a328b9fb239f97d46e5))))
(br 98
(br 94
(k 7 11 0x214879016aa5c3acde3c4be1ab09465251ab01394445aa3c488b54de914ba8c24a80c44f62342764e0e31178a44e551abc2333588901425214652512a3ec454624b1109ec44fa45c928c3113ba5c9aa4a2149aa5a92a5e22896a911222714945152588b560e9f)
(k 7 11 0x1ec9912a72a8c20cc94a92528dca8710188883a052a8184050225b0132a652572a5c233114b864c860e9f06d13ac91364d6470125e23ed580a5e063544d5468903553b35388d54a8d5445253ba5d3e1d71949446e4280a4a9912a254ee485190bb2544a8dcaab1435653e3d91711a13b3544a7c9188d9cb9546af))
(br 80
(br 79
(k 5 9 0x81bb44b56a9941c4f51f495560bf359892e83bf40fb3d4b56a09b2d13d829ea8d12e83bf552d5)
(br 129
(k 5 8 0x1391da4e4c97aa0b1b20a80b54768c97ac1c7a8f53b65e3b60e3d505405aa97)
(k 7 12 0x16a951fa6a880a1f25355029709ca55462024ba05faaf1ea768f523f0519a76c960e3b4414f53c4bf174fd4617d1710a3acc4428649ec2f99d3a0ee5d19d573f13b071014ea2eaf0959490127e9a99d3a977e8a3c5c3d52551cea22e89cf466c950748cfc4d5fa45c4ecd5eb0f1050ca2ea4482a0e759f8952725f20e2e25af5106fd87a5daaa9)))
(k 7 11 0x16a3053a55c3c898418ca858d84f25e1e4e50f1024ec1e42226d51aa3552e19ccb3912578c3e7ea91821f4655483b672a93ac0c5487f4c8819fd3f5182752eb10ca4fcf627443cf6654baa5fa46c3faad82e52061568520ed55489941d6a1da850ed55ad5829f)))))
(br 87
(br 98
(br 81
(k 7 10 0x3261a913b9ec24ac94f88cd35254352a8913a5083f8f32b27292a9a774a886c949f24a9abcd12f91f25092a255121d6911d69512a8935872a343f8f2951ca892f8bd0bd334af1b1930d1221e512f13bc5c1750d4489fb252222444a742135d2530d1272138a353e21a1c5e2911e25161a8d5e89d10d4f893959cd2b07)
(br 121
(k 7 10 0xf6a12748389ea75f20e32d4d5255e857204f125ab5878c5e6a9d599e4448818b88b9ec38a4a89728a1275f22043290278a45668722280925405427c90156c8b9fc8359b3440636879013e64e3e62e4960e1f2839348492588cfcba95)
(k 7 13 0x4baf480ab64ad3994a7f1703bb26b622497102a117a4161a919293d26e8dc141bd3a445051272539a542564a46c4ece60a2749566acc495e22364e92b059cc5cbd0cda289324e9f9e866a549d9cbe443d02234bd498931bd0f4e87543d2a2f4409269d1598f9268d4fc8424e56879925344fd149a2448592642cdf2b43c9eb267e49d214ad0f10f49d0ec994c34e307)))
(br 80
(br 131
(br 134
(k 6 10 0x774a93e494f5335935b054cfd2743e4a0f6a91ea814e8aca1e4fd93254159a24491927426b32b43d2a6b12b9f92f335fa5152525692c141c48faca564f0b)
(k 7 12 0x8122e5994d7c9745993e11f2ea3d1b4a92b27ca94688da46a4cad393253b0512a36878c5ca94690f247394ebd48b952105a4acc9ea0aa94e842e872b2a42bb2b4e503174abf408635a064a24b0554821c8138c7c92c2d6608192cacf30872064ac98bb349289b92a92cfd66ed))
(br 139
(br 126
(k 6 8 0x56c9527a66a0466b247a9256685d23d2a2ec799775b9aa5c4bd021c4799742b95739a37354a864a1c92a6a4aa059ab31ea8293a103254059a2ae8dc0446e029928d2b23)
(k 7 10 0xa2a6b1b10f14647cae4a23e369513a24f254e47c96691c6d2b0525664a1e928572ee361354e8739e9771b1032d79bd4798f54e92b1238dc05391eaf39e92f25623cda40c9423e333916612ef546502f396ad41770d4c8a39c90d415010eebb8d8811024aa6456d0264a3e4a46d2508192bc5e6cd))
(br 147
(k 7 10 0x1254148dbf44ad6a7688d255fa9f01959a8299c66a0a7b7eaa49688ccb5e60e695829093c59a414154654392540b344068a948578da55fab30da9e91b4e88d929405e72d139404ee4b657255abe4808954c84ecd44e92a570769326d82aee360ee8f256950c99f9764ed0512b3547b364a51459a74514cacd1664ba55fb0d)
(k 7 10 0x12b053d636f913e8092d12b1b828599f31b7a99a991da668f53b4cd4390b0b34bad454bb459b365af319a2472b26b012a52a09f9d4f6a9080ce4a94a8552546566acd0e2164066b571e73f4bbf44959a3d5f23347a99afd548ed1dab54f88f21c465297990d7ea5d2b0f))))
(br 74
(br 131
(k 6 11 0x712650e0b69721c334e26f408414de714e9392c693a7c669fb2b398769a48109e750cd3296a8747c7c5a8ca3cd0619a711fa86b04de4347ed5ce70b10d93927aa8831be561ea769fa591be7293)
(br 147
(k 7 14 0x14d3d4ac489ca652361bd3a3f4aab35024951913a8dbf4baf3093414e59e9fa86a641ca66a4a7ed06568292e334fd3c84097a2ecf492cad6a4950522e49ab2fd0acd55fa92c34ca204938ca3c464655e9ca5342449f8dcf60a4ac94a373d29292a7aaa995fa1bd1724e1ac1)
(k 7 10 0x194e547cf41e680b34e24f4654c86699472ad51e870669fa71798fd608751022027592ceb2f1593b4ea3b4cd3f5025747a5c6088299b39478bd2d43aa02cd2648297a86b06364ac65236bd13a2e85d8dbd446d1ecd7988f1e61ea75206ae9708f668f34b9e42229ad5d1b9589ad25259c88727e9779995fb17)))
(br 102
(k 5 8 0xca4bc350124a80a0e405e68908f80926b50fd25cca44aa480a2220e0e405e69d)
(br 78
(k 7 10 0x8891779c65010ca3cd015acf4fd0fd3ce2e83bd42d4e58c8e58688ba0e4bbcce57a89a96b1940440a6af53ccbc5a9ca86879b95121e71741deb212168f880c5c8ca03278d841a248f9c501889fa3d441a248c893869c60f05)
(k 7 12 0x20b073044360ea9086bf64e43482a258207186b2424b2f7ea1282a1a654c90d54b9432a1a087939952b3ce4a80897bcd014b90110e3c9c522040a5f2579a5c1960e870f3329119a88f9271b1cc8f929e512bd049c1dea3cd0127e5e09f929c50e0e65e9c47aa02933c8774ad071e67292795cb4218c98fcf42688d9367b0105f494ba46cf126bd532b5))))))
(br 131
(br 79
(br 81
(k 7 10 0x1e44fe4a4ad3f829f49fa4e3052e28efd3b4f2950ed3c882a4286a3c9537a74485262c2938293a223030bf2b76ad43b4ea1e52a4fd1b1e64abd12f88a3245d2f90911276afa4cc921b47948b913a94a4cc99384a8934291b0d0715a8de64a7412e7d888929f52615d829f4deb99f93d11a2d48d94a4c4ab2636c5)
(br 75
(br 92
(k 6 7 0x3b50512a82b549d20a40c59a39266711a2360a1fa814ab04485ea8297a1273f40cfd23292af5aa79)
(k 7 11 0x794e824f253cb557a891054c892cfc9b87992c9daa7d1054e843c95053b56a710f28485713d3a2f485a3efd4358249c4a51927f2584d1c81882be64f1f6aa547e875215da1fad53c90d24e7eb560a084acce2573552aa10fa274b338838c9e0a13b270712983eb557a4947159cfd0e0f94163e9d42486a148f8714e8bd84b552ac5))
(br 117
(k 7 10 0xd51826aaf482a7428e8f9c67a828bd25e7d92ad42790d9384e9c4435824f49876a1a1e5aa4fa384f2f48d91eed3563e951da10586aa5aa14797c946acf46ac142573d94a0aed5aa843548fbb4f221ac14a95b0b5279273c84f13a679fa4e0ab9)
(br 129
(k 7 11 0xd66712127ad4868b53545abd49a0f2bd0f2d52d4e2b312f215da7a93d6a8f53b53d5aa84274b59e8712141c49eb590b14354b5274889e51f97849a3460bd642b917a4097213af53f62e1fac1215264f519274b92aa8c8799eaf5aa4acb92cce61727928476ad45993a45d6a712645ea14869eac123e4250da3a224450dac8444f2b39eb549e95)
(k 7 11 0x3543b67a82ad494b147ea0a4adaa3049d85acca09211db0595ae421a4950d7ca5448a5705939052a6768c54f46a9da9ca568eb3126a392b3b5054863eb9278a10a9509723cd1c284b93c8a90a976ae60a9333c6c19d5235497c9425e8124e9a76ad54212f25f4d90c94438854aaf58a4bc39a547ac85730f)))))
(br 75
(br 135
(k 7 10 0x952a44ea1a76ac47c92ac504fa390d7c8b121a958189fc9552a116a4bdea1aafd3d525485524bc872c4a3a5408695a393e1a48479129434fd4a98a9d2524a53116325a384dc963f3f5e8953d43565212a6aca68f0d023cc1a3a54d594bf606b9)
(br 121
(k 6 10 0x1722f484a4acd21224b1f7cb556727096408ed3d45492a76c954228a769aa711aa769ea9517a51d9a194810868f212d54a83eadecd76c9566494ed0864ebd5733f)
(br 72
(k 7 9 0x12b0d4944fe4a4359a10d2a3f493c349e94786a4b3f6aa84314a3a565251e4a10386d1c86a4f0b979451da628bd3b583298f886a4abd1193a91f8296f27f1f51e4acd2de20a86c9e163f55319b458f903a3a551eb3)
(br 156
(k 7 12 0x4e89d7ea84c511e3f4769c45a99a8f9f8f50fd414de710829db498c9ea414692c52a8f4e82553af53b582b323e414ed60a0c548f91faa950892cfc9fbe58a494ed105494ed9f90547ad4485ea82a7413c6f38b149784e902714967e47b35664fca30fd314f581cbc9f9eb2109d2de7d59c157267)
(k 7 10 0x21a17b2543612eb23e8c86297c599c47ea56522a4a3142b1254b392cfc1c5665090d3154621af5589094a4286530d9784be124e9c48f90d97b54c107aca5191aa8cc35668f4ac0c0bd84a2e90bae3e83)))))
(br 92
(k 7 12 0x20b2b13ab328e24d1f093829db3951d2a12721414cf1b049bd50d1268fcad2a2757b0f082a756610b053b4868af93a9313b6f82905275db2b1da2761b0f4abac21d0a588f54e898bf490bd4ed3c8ed12afd0aca5f4742c3542242f53b56b031ea769033d4ed5a90d3f457d6f49c144e53a3b4f22733f4acde751daf34a878898bf5253ccac92bcd7aa3)
(br 89
(k 7 10 0x21a9d0de0757eb06b243592951055a9054e89d6688299a76c7c588ed4352a0ed92a329566d1ce71b03c99a9d338328e29d1e48cad4ea1da4655566995221e449ad41ccca3c9d47e8ed32a452b0316a6695519a4161b2b4e9051dab5334828ca3c9d42784f498d513aed3363e830a49b60a7687966b241945bc9f053b488b34ae27eed8fa452aeb)
(k 6 10 0xb10b258c0c275f27690264a8c28c9d2161a20a9d7c886c3d0321aeb1e68da1e7587581a752a3accd3d48da7305252ed08175a37171255193982be466a7a21e957a83aa1f2976c0d6aa1)))))
(br 79
(br 139
(br 89
(k 7 11 0x1351827ea4c3ae5648c446296ac904bae4a16a852daa976286aa5d7a1326a9e63d6376d222bd5aa1c223051fa26636f54e8f30959ce4aeb0611ce571b40d6a4f45a901464f54ecd5116a8f33044656b113f44467ad51d649ce63552f255e9e409360c6c27656276328f758609aa7ec0c47c9c9e89ad1deb1b3984f60a7aa1a7eb048d9473cb54fe135979e6d51fa978fd79b052e95)
(br 92
(k 7 12 0x14c9092d3f6b2f526a928bd2d622798b5519116acc43f8f31353cb557651a248292a4bc957a8e53d4fd1fa4e97b35445e60a628ee54a8833cd2c1b4792566b2f415aa2f42f9124152d3f4f1314e5299f546971269290510595ad6223949d24a88af4969114ead54651d3503ca3e961b52d979394b60b116abac275ea518f51ca7acb4fd3c84e91a9313a46c460a1fa86a04934447aa1a3d52b7ed1d2ac1)
(k 7 12 0x20a8512efd26aa3b54236799f5ea1929923c9a9928582aec798f3354fa23d1b3ccd59e836a3d1b354f34be5ab504b546f13546ad04bd5d8bb4444bd76d51aa889caa34b8f31e628d2f6d04f4d681799aa354244eea34b8f13554144aec4451a05f1de22d54baf67e2ec5d8bd42c6c20576d53cc3e93a46d0d2f49d49a8df2c5)))
(br 74
(k 7 11 0x99354c11322f50a60c6c8f0f50ff3f3687f448b52f46297a275eaf3355f21ca7a87f86ae5833725644935355f27590d60c9c4e8f53687f448f53ccd57c9d68710a0c2bd07f299353c91972ae5aa1e58297)
(br 67
(k 7 10 0x13242aa4989f2b51da215ea1fa816a8d54b4ed5aa84355ea4d84d5aabb4492f26a5ec442f4bb97b552e205357cb14629ea7293f7689726c4b936e53d5fa2ec2d5367a9b4894786d01eb2dac9b66a0fe5da5c8997a04b68895ec45aab9)
(k 7 12 0xc50896a88933982b90f527444b966210333ae5833716a9b84d64aed06d3ae5e76ad47eb554239444bb4fd1fa465ca8f0fd72b0444872c9c41a5e32d50c13f89aa264e204ed39444cd49b9fc3d481a6cda3d5e34733860b9444b546abd52f2f5c9e43e56a2d5822626d224eb49c4957a25dca25deaf316a13a977a92725dcac15c84ba658b21))))
(br 92
(br 114
(br 106
(k 5 10 0xa6418791b4831f465226b28706d44919858a92046d3fcbc86a3295)
(k 7 11 0x1627925eb521a5ea148c9127d1ea951ea4d8f526cfe449b4b0829cfe4a2f44e97a9b908a593c4ad046d485ea0a1a76d24f28f178cbcc4b6263c9294b53526a9889594a5a53a784be922a6c33525a10f61526533f02fd1e7e4bd290f33581cc4ca0f232cd52d7a92527647e6a254b121c79a3cc43c88732ca42c4db2d4dbf43e85d0ba7d5a87ea9a811752ac1))
(br 94
(k 7 10 0x25a2c67f1910a9b09b9292d4d4ca2752a2551e1949fc648c9e4338979953a3ccd50b1104ac4423e4f45d3b199a88fcfe4af3098d544a8f3354e8263034ea14aaa6a650651e53a95a792513a850694ea5536fd1129788ccfc8c9e52a21d52d5)
(k 7 12 0xca9d9a9357abf43cb547e92f6a84f608fd35449492bd67e13f259772f96982b58b897b5494a6a2ab35354f59fbf47e9214bdeac181a043b4f5798083899966a4d5ea9d7e8876aaa48888f25298c0d177e83d6a8869ea8f1eaf321a7aa32d50c53b62279832d647d45dfa565aa439f8f53b4d5206fd3c8ed3cc1e51e49d2929917419367a87b32bf53a3d44a606fd4358295)))
(k 7 15 0xe52556a3956227552f312a5d84ea55623949aa7552fd0b1729024352ac125a6a92d7a9fa4959a1354b53f26cf597bf4d58689a9eafd35606058cde5af5355f2274f309d7a9da86886bd5fab14a892bb4f50ea66889bd42ea553afd1257889541b5552a12064a9255e897956e525a4852f25e9d3356a484cd1132f55a05322f455a55aac5))))))))
(br 93
(br 115
(br 86
(br 102
(k 7 10 0xd52360df1b29a368891b66ad58c93d1ab358483f9b497bac2966a1c67ad588c0c15191a0cde12f9b99cfe24d0348c498af21e472529c55e468da0d1653ca1a3650d119b8ab1d69326a88a1e4a2228753cfc3695643cbcef0d11f8493d7f82ad4341d04b54b63614f2f25a41c6e1af9)
(br 88
(br 134
(k 7 13 0x6d9aa46871365c89b3886d3b84b4db352632343cbc9b83691672cc4b34197242456d6691cb5aa4646ac0e7e24af940c2e5372307d1d4651b50eb3979bc495ca24e96c95f255d1b2072f0e226d733f369d67f1094b4e59188339441a2daaff)
(k 7 11 0x379fe7511b3fe333509a9b441acc4392ebd10e3786d4183f9b49738a2e32d522e4d41dc6f1fce23fd07318d92747c50ce3291068fa373d84b94305238b903263352f4438de4c4a5304fee58d8e55588f91f439234c4de123969b4fee55cbf406584ca4d55989b27e59a1c8c9538492d49c3a90b099f896c263e972368491b356326f5e8509831b14b4fcca2846559c25ca14232c2421ccaab0653fc6df325))
(br 81
(br 127
(k 6 9 0x223351d70d21af906a8eb2d84853cfe3226e751274fcfa3a906d586af42ab0991841c8e1a3e636e5)
(k 7 11 0x1113ac86a368b87d24a7749877236891d48ca364b4b52e9c66a2a46aace2246c23c3646871ca5997a538a50a542aacee0f953966691d47709a944ee3550d5993d0f2f11920dca928e51278b92f49e324fe36bd2b85e9048317a5786821a8ccfd0ee55c8830849239fc057a72a5ca510e41acdaa6f21a2ac26c8792c6c2794f0d7c83ac34d55491b45c9b15f14f3f44a1c4be323550d8b94191badca7f))
(br 67
(br 151
(br 89
(k 6 9 0x2232923e4fc38cd4a58ca1222c9fd5622d51253e925448893a8aba5ce21beaa244a20a2aa9c4cb0d)
(k 7 13 0xff1fa8cc6d7a46df227b1b2e5ca09efd2bc3284f288ce1b231013f55242523109465aa8dcd48ca12ff5e8ff1133348dca1ff531677ec8e1a25a9ac6c918a79ac343150d3952d3890d8094eff7c98c4b94a3f55227a98c6c4494b0912e918b952c65ca26a96c6df2f3101425ca42475c45aa2e53148dfa264329b61b03))
(br 158
(k 7 12 0x23288a3eab3fc7fc3488a328f8b38bb54919237288fb5567251353fe324fc6aaa459c346ac0e2254c5989ac051181b562f570da3b94e1530d57d0c194d559893c248fc65ca2adf2f31fe47cff21a92cfcda152d5395254488b4954b1b)
(br 165
(k 6 7 0x86acd4327e394a9448ff7c8e51ca92be5271b1ca167094447ea5b17a78a91aab31258dbe484b967ef3)
(k 7 12 0x9fb54fd13584892d16524fc9ac7daab324a7e84494b358d91b3552526a6aa4a8984af4968b946e4a1666524b1b2e5fb1724680a4a15b48dfa92ae4f38b92524a8984a36e523e7f92d49636f927e49c7fcdd4f4fcce26b171faa2c8c5150659c9c5162e2ce6e45d37a8a1691cb6ae15236abe8626a6d0e25ccfe370d))))
(br 151
(br 46
(k 6 10 0x25a4b4e31b26a758a5264a2a35ca3e4b92ae5a40c798fe59c9e2f011f22447f95e8b24a975e88b2243f9169928a8d72c2481966355531128614eff49c53abe4625d2781857a65670d)
(k 7 10 0xeb4249a8db016a9234d48d972a57ec0c1ff53318234e280a6646266070d24a314ab0af53d27919fe9986be44493729c6f48c99bfd1a1d657c8c22ca799a46ff4c87f1237fc04a72e43f95f3752b943ad365392e25ca79194a24681a6cde1bca507586c8d5e15e18d2e0e32d53c8c29e1280ccdfebd))
(k 6 10 0x1170d3e436a1a2bc6f13657c8cff729f29911b356067c88cb54ff72a948f8f33f9feab0de2bd124684dbcd1615f433cd2ebd))))))
(br 98
(br 121
(k 6 10 0x1665ec7c92c5c4b566729275e8599ca5e97d252c660a9e7b19040cb62e9a88dcd421ca740a37179e8a566c4427b298ba36f9)
(br 106
(br 130
(k 7 10 0x12e1366324e7e1273f75c340ee8d25e8955c0c0fa5340d2e08d1b65a5324e99a06670ea3e8da46c6d1212b4093435a343b85f449b5829f25a25c9f3e89f9bc92a4e8fa5e970551f46d33a7d1208f99d2f3ea5b490671be7e97c3532b3)
(k 7 10 0x11f444968b393a370d0a645cb38885994c4fc6e1b4b0fa2068329d1a46c408ce87156795e82ea9481a362227e5587f9553e891fe91a6453a361b3d0235564dc4606232a75e89a84dcb5024b54a5ec64224a596c456640c49c2fc0d2e49c2fc0d12ab29c49d2d4b93626d124cace1b2f))
(br 96
(br 130
(k 6 9 0x244892cc22d4a4c92b1222cd03614f9344c912574f915e53a067a5d0a64dd125582ad16499dc378f957a0d4a232910be894f9b427cab3b89f1ac4f9de6e2ac459f2af41835a7d728d)
(k 7 11 0x8d465ca2ce5b2f0818b881a948d8c839a066b88cf44f919528fa08385a3415e7120c27ce2ff46d35ca1325593e57c2c8dbfca78ff53d3e26427eee7f8b9a7a249f1115d5950245d2645d2f529ff199689f2ac3e85f2ea648886b4f87109e8357a344468a445569b87f2bc9f8da967b21))
(br 76
(br 134
(k 6 10 0x16690a4e9f12b26e8649829c156691cfc4b52e4849f4489f90f2d29e9fc8567110b7a24f93f8f94fc6c4594e4d8a198c53c8c1ac85484bf034b84dd242faad1228b1b7c8399376f0654dc85672f)
(k 7 10 0x25b01096a062f05096a04ff82c8442dca7c893a0b3d0599360b2d33502394f955c944492108bcb4cd52a0418dfe9f828cd7cc6c16b3d33420b3f59844a1e2f2d408cd414a7cb45291248d1b2fa2c44a7c53d2f969375152f39ace4311))
(k 5 7 0x10d29a19c8b86c844352ecd14221c8910e3f9fef95593f1b)))))
(br 92
(br 126
(br 114
(k 6 10 0x97112ab2564b512a514a4bc510ce29e5f2d4491f4d84d94e8922e81a5cb332a1c29d124d9170fa4fa7a8c4194a06f50cad0ab11179c852c7e9305)
(k 7 12 0x1950504397e0610f1b54a144d891a6c8184bd3c898ba8d0248ca4a620de43d9e5a8920a4397d5212f82946812c447d2f3386d9686732a1d662367d22282a353ed5025f2d414cf25439461fc5f0be3f9b606414a311b81a2e875492d0ca51a5e2a626e931f8299d661f492a5a4b4fa36db4a718258cad3ea5))
(br 106
(br 134
(k 7 11 0x21c97aac112875496259a4c4647f7596626a7fa1d12a312fab9fe59c2c67e5f8c827b94810fa2f92d97ace9e972322365aa7152319664694f3fd2f3692f8d89b9fc8dcbe06204103194bcde752343f8b337962439b67e9b23294859cb6a22333f4b51bba882a0482a4d473fc8d8b1a39f48da48279fe8725a3cac4da9f)
(br 130
(k 6 9 0x40d2e23297728a324c93a5e49ce58fa5d662251929aaecad3e7d08cccd494f9528d08facd3629ca327c3c91219502b323ee5b089b1669311aa72662248da4a7e572d)
(k 7 11 0x267250879f9f48b92f81a345184ac5336d2ca34f844a1c4fd12a35489fa1ca7a7ea314f4493f4dcbd672d1174f83c90e6d1252267e4be567d59a061b4929f5cb01052cb5ca29a26ca596a1d6624a81166729d4729f54614d368299b65a9f09fd34da13e4b9366d96acd6319)))
(br 114
(k 7 13 0x82d34224fe2fc34a791226c4fa9427e9b2260a4e52f8c889929d65a53c92a243f93e2c7472669492375cfd4f16643cbcdf193e92525e27e9b929d43f8de539fe8586a8c1335190e48d3310f2fae9f632f30a51f5461fe9310a52d3405d4cd467d498890a642cff449d53e25f1952cb64213e52cb60ac1)
(k 6 9 0x8691b548a90deb311219c7f94caec64fa9f5184ce569f0531ad3e8d60c145993e2234f26e5a13e4da8e0ab5))))
(br 80
(br 126
(br 114
(k 7 11 0x4d5231378ba3e47e36a50da5591a2ad1b5292353caf9b8e248d4f21286abd932f0a6a0cbbcdd4a26e6d05f36a95321cc6706752c6e930509ebccfe97925077368be1dd0b318d9561b48586ac43f83e9dc18d4e892cce64d9234369ea3)
(k 7 10 0x25e51d14adc1425e2e4c6064d44cd34a69761a40d0d5192b4d4a8a570d58a0a85091c95024c6064bd3148d351459199498a6a8586b345886782847e92494cf0559a0611657974cd067b195f370d64949bd259a818b84f4bf031255260a58a7e36a5))
(br 121
(k 5 6 0x212b33e4cd051c9493a373d8495d2342acd73d0fa46a8e32e5)
(br 81
(k 6 9 0xeb22e8dbe48d8f992ad44160612e9fa472f11275c9492a5e7786b34203394c48da5f194689ec8d250df1b3fcfa4fc26e7f250ee378e67fcbe1ae5)
(k 7 11 0x4969ae529a26a7cd364b0513172c342326f81a1acd0a6c0449d1b84cf5ca14559c7c9ec5c6689b13e5f1f2afa68819b4a514a0ec5f36b967b1b828b31667cad485a2e8d93d4bcfae53364a46c4d95e414859782794e8925e9fa6c9f9d72b92b3441512918be15936ac64a27a1ae921b69a8920631a5c3f92e578852fc8c49ce6b397b961a99))))
(br 89
(br 106
(br 79
(k 6 9 0x1324084c934f30116a5e8b52f4f246562711462bb253c97a4f5090a39ec442064b055a88ba8c86a4a7910d494df054c88ccfc8ca4b091e5627d06f828929e54a1b58221d7a89)
(br 151
(k 7 11 0x4fc92c25626f17a8106529e1a404849cb25434a73ea64528de538a9232a5264be4369e1e4388f237ac5368b13624aa53b94e8916a1f41e44193936895e8379f53221a7158a5c4f6024d5624f50d549094443ec64466da445279ec054a07d5287d5ac444b54a2057b19102589524cc36aa87)
(br 143
(k 5 9 0x26c80a645ea5c4d880ad66f4cc144d8714bac41f49b136bd2a4ac902991199ea94ce465e687)
(k 7 14 0x22e8483ecf622146a90f251a64388793eac61a13651af441946a510638ac632444529494d5631913249c91d5d630d2fd3c25e9e24dd628b2513d3e953114650e24aa521a990ce26ed644501495195290d549014950d4ca1c29499808a521a993ea8c194519f61a494718cac4136495467d5890d5486d4050d1f533053788c8a929622294f33d0458fa538689b25e32b1032a661a2c4993ec14bf3f))))
(br 134
(k 6 10 0x3abf451ac44f6469288914e399f4539965e990439c4ea0871f67e7726e4a55c672c4a7a8c13671194af409220baaf44cbdfabd)
(br 94
(k 6 10 0x4641194f9c47d3988c9bd03251011472540bcc1cc65206327284654e4b93e792c4408faa392b044bce6588a34084966f2f44844cbc1765e51a0602fd)
(k 7 10 0x404338a72511280cbc27e6ea304dcbcfa448a71462255382c94339470140867131494ce870af9b974cafd0a52c497a8cc11252132f449254bcfa99398b13040fb0992a64cae509909fc444c9472f96a06020a79ea044bd0e650e232a6440814d029f3ea8e4ab5))))
(br 81
(k 7 10 0x649174cb94bd1195eca440525465ca12575cf56a3ac5ac2501183195ea048893f0fb2527f195e860c65ca4051911a7292d40a262ed511a25b17137234c8cd136bd1d60deeb91b567e0c9265128719a425aa10b0911a3e90242cfd7a9b97c3444602354e54485e9236aa6c9f8d531a261a2f632ff)
(br 121
(k 7 11 0x2127e852c909f2819ec5dca425aa89040a5cf95a89695f17528449cc38abc25e5e0bb211e513095ec947c806543a054b177e84d8bb2f5e884af452c5dab0104cc9ecbdaaa50a5968fac1728c13552f246205822ad4542c857b19)
(br 151
(k 7 10 0x10d44af482a1a4359a212bd39503435fa8503e9faa5409521948972a6422452c65ca4947fc644650939884a0473579fe895eb047f9321ff2d1323fd7b09449824b50917a54cfe862f4a54c4465ca5eb04e64f40c6e58fa2289466661095eb3484a3286bfe46d5)
(k 7 10 0xfd3042f5835319a7e9fe2661b2321a669fa6090d334c19fc0c669ca264b5434cd8892345c66c35fa2428caf58257c4666691cfdab570e519b0d4c8e52f58219a4398daa214829ca99304608e6d54f8bd06b7ea1a549ca993055f43)))))))))
(br 121
(br 127
(br 114
(br 132
(k 5 7 0x27aa113d43a4e21e46c526e2354e24e43cdca74492ead)
(k 7 11 0x22e89ae48ba26ad13e2947128e9697c3691216a9f2fb14ad2e50e29d3d10e5291a58ab428cb15694f3104fa65422b4a1388a53054f2d8b84688f25d62182a7a9cb626f5038d5d0e2c4a53062609f9ea240928d52982f553843d35724dca711b17117478abc4c3291b1743846c5d4e490892354e214579cc4f14a505ea56c719e9b50f671314392e5c8abcf54b8993152d1353a2d5b21))
(br 94
(k 7 11 0x3291b172033f11a425aa8907190abc90a228492d25a9ea6b2189896a2e029708d29433a253ec522e2a72d4d6223154906993cf61224f3509f22d3597913a9cb60252d0926b0f25e9ec9c54d2f52ca5a2cd6519531c4c13ccb63230485194891122d4e24d50a60c644288f25c8b112a5968859aab642a7)
(br 84
(k 6 10 0x4044fd5ad517256bb42e50e1632d8788729c53cc453cb62e11e53cb62610f1325b370429128723d1ab91534389bd151aad08d44a9e42f5)
(br 79
(k 6 10 0xa12322629ec5c4c52d8bc654226b195cbb45cb5451a7a13d4ccb47129c94a6ab98b93714a21582a707146ae642f51464484291138a1cda4d4529832d0e256d1228c6b29ca152cf62ec5)
(k 7 12 0x16713f439825287158d5c1b4e211f134bab44b91a4fc8fa5d5ab915a14b192b5da234a9a95eaa719a25b19769137a836a1c23a5c2327aa3e5a23e43134055a0a0ab642f515d5265298a6aed5c84ba345265a0c6ed292f54693d21daaa5538a7334509355cbb44f54ec513d2332d53b550317)))))
(br 87
(br 139
(br 83
(k 6 10 0x3f456bb4232810ca72865a2a257a528ad3b4a53942e4de22cbaf546c84528a52358a14b253157a791ca224f97a85d628399ca890f137a7af95692f3e4f1204469954a87)
(br 92
(k 4 4 0x3f447bb47e9ea8d1214690ead)
(br 89
(k 7 10 0xbd314fd24aed17a1c4a09e232c955a264a57ac84328a524d8a11f255e9e41fa891fa42dea42e4a655289e9c4529758a25c92bc4388ed0e321929955a8707ca4ac54490119492a254a204a55089323c3894192bc55acd)
(k 7 10 0x1da7914a72949495dab1052d25fa808a51948192b3438a4a12e499c44994a4bc964212e4994a8b668971ea8d12e528e53d51a5d112cd1222454a873b93511a43b9449942449f22f52f254051ead0f214a8b668f949480a4a14b259e9e4194f156a1c24af152b34eec5))))
(br 147
(k 7 10 0x15abd3947a88d2258a508439cd5af91ca394bd6285ec945ec055a395733f1ca12ebd334875685091af9629190f943ca54e771da58871629415ca7c173250569964b2185849b148c91992af4f20caa51723e4e22eb1432ab50e4048f0f949c6d9ab3)
(br 135
(k 6 9 0x15a629742948d56c8450ac4cd05ec94cd5697297044c95523d5f20e2f96289f1eaa95ca1c294ad909f2102573c57aa7)
(k 7 12 0x7297a8918a5ca3459b349a9212c6323360215b2111acd2c45698a728cd80cbc5e91a408911f28d789bc62aaeae7725e2f4b9092bc4b937ab6422e5622b5254447cc059a971199781957a528f5394a546c6642a70813c465528891959a2954e1fae55c832a945d091599f271628a52429aaa446e02f90712e6424b632e50717884b32acd5a87))))
(br 83
(br 135
(k 7 10 0x52a7c1e54a1e4c1938f53544c516204d596a950f17089928449cd273c8226a7254b4c126e789ab3189af49692556860c64ad4d42b52e2b54a4dcab44c957a2f4ad15aa5305da4c4c17ac845694d31444c45a1e6aad6a85650e98ab65a262ad1aa56cb51324ea9c85eaf9)
(br 143
(br 144
(k 7 11 0x55be492a7a8c95ab524a15725445124951114af156896ac7358caf4234f9a988918252aaf3d07ca250e4693252ab62e504b926220583538cb947c8ad559325291a2b5358c89f15a32a644c4f925a349ea962ef5)
(k 7 11 0x15b350ad3d65b1725af925a4b55a26abd26afd17a9a8a9ab5f32d808e54b6332f0c53556649d2d5e852a7c56a1c8110ed5729358880e2f93d65a7e8f53f6ae730f940852b94f96aa1e2f3d22e7c8f9235ca2cce52829a8d5394b39ebe64e27a35673170656acd4468989948d6ab95fa18a54d4a6aacc6a8d5292a5789352a5eb172924bd3514b53808ad78af4a991a6ab965b13))
(br 147
(k 7 12 0x204b91ca305463067ad51023966252881608a527a817c872cc4f937cbc3147cd265229262a349ebe5022028c9eb494c4f94947c87ca06a23e481609cb3d6a9fc9e912609da1ad4a1e5669f17a2a44391a4fb9492af6623d4d55992d395f28f)
(k 7 11 0xb34c4f947c852f1f23c85ea2642132a3133213f8f9478d52f44097a64b046a97af90dea5978bd0853ca943cb053e731254d5fa3d4ed396421aafd10278c843c5324f4f9408813e51a23339102929172d6adbcfe3f47cc842433d1ab2d448d5599397cdbd1e3949caaefd05ecf5197688caccc11aa894088b528f1abcb65f130894f8a51ca8912d5a98a6a8e54485cb946aa2d4a3952d7cd5e5e87))))
(br 79
(br 139
(k 7 10 0x1f53258b541f5e26aa941c47d4b6327aad43e9121f489a788ca022d64a8f0fad593af45a9ca528a5768ed2967a3d4729eb2d4f44954aed3c8b52941cb254c6daed58a84449f2528f92964e2248d9aa225e34f2366ac9d46444d5204893e43e902b308d6aa950ec5087629aa7a8894648cb94fa3d51a22446bd5fa0a5b6d3c5292e59c6492bd5dab9)
(k 5 8 0x87131294c190cdc7e9da12eed3c962a109abe50ec50971aa7e9da871da799a86d3d642b9))
(k 6 9 0x1eab90ed4d8f11e29b928f55c9353b626ad15a21c769fa815cc5c7a8f510ed51eb1356be458858a6e4a04129aac84a63373c626bd)))))
(br 127
(br 106
(k 7 12 0x13720c849093190d424835e9ca9722e8697a45df272899c366e25e6311abd11786b94e243d0d4651f25a72c5d06871097c88ba8d7a21a84af44263ef943b1428e1a22e93c35ca415524150d3952e11947a4c8ca1aa34fae404f647172670d4093f05112cd3389f20d1e49d2b17a40b06b5c5c435024250d5ec8d46a7)
(br 136
(k 5 8 0x9f13e54c150d33433946bd13e8684691e51a7e0ab910e0439d68a8d4bd7aad)
(k 7 14 0x14f23105395424143eb944fbb5731710522eed4fc6445c18e3e8bcb5f207320ca3439265891a5083fdb49ea0ca77cc5dcaad121998e59186310ee56285cc84394bd62c2519518629c496c04a90634b896c049ea030943af423c972029ea1e12e556cbc435ca047a360a9f08ba4d1e4353ee55c8aba4d8a10d315194097a4fa732121a7293f0528d4ec1)))
(br 139
(br 79
(k 7 11 0x2f49c932889f44656a7117b0d10d3e8894349a27a792c4e2d50bd0f2b5388828f2d516a8f0b53ba8cfa18252b546aaf5132520624ab530482b5566a7049a3e4aa120a4b5055a83e96a932ce4a20a929f4e52220d6ed92a941c5da4152d494fab551844b94a520a8d60882c0ca3095c14fa1346d9687986acdaab9)
(br 83
(k 7 13 0x314a50e58ca342a4b33953325086a14a54151b111ca4358a528895eb0427f0d1347d2648d132b38288cd5c8f89844af40678ca9512b36692b1dd1951b548c98a2a447b955a2249190639ab4548b559a3c464792d67ea3928a30b547cf45ea245a95366c648692d495e247ab6221192188fcb48fb9506598e757232418e62a48cad5668f09ed44e5af8464df6b9fa8daa87)
(k 6 9 0x568ad31d4c5c8b96a9e42cdda285ca1dab34c8bd14a4348149b1446ae58214c8306592a3c49876a5e929956624af1434929ca8f41a1d5aaf)))
(k 7 10 0x40c819f20896ac457aab1522b4c15e92518ac17c844b342257aab6ac8c8882b50eb39785e9cac11ca7c9e25cab646af0f9436ae298c51aa40d723e43bc255a972a66a9f219b1130606354c11aa8924243ab57aa75584c8b9608b96ad0c8f4f817a81b558a0c70956a5c40d5a870d55ca7e5f0f)))))
(br 115
(br 89
(br 98
(br 87
(k 7 11 0x12b13b3325a224914053a1932186d2ca287bcd5214ece42e44093aa79089d494465cab999882a233313b3917a4993324d3f2138c1c46440a1e5a42c2767b1993bcc4092d5c84aa5ab927a96a053ec112e4644de5a8c9944b92da5a4e49ce22b8cb0d439eead)
(br 75
(br 106
(k 7 10 0x4044cc86c9e9e27c38ab493c067e4063e8711f41899a4f194f91980a5437a5a1d64e25a93a727524f019f92d4cd2741d3e4450749ca39032d8fc14a497225a4b61a4657b473a849d2d4490d38a1d5a464ad0f30317a56c9e032f)
(k 7 11 0x12f51672435ca8727a1cd3d9085cc860a72a1a415214ea7c44482a032f96847dca20ce59e9768a202729755627c3393f2120272cbc82a43074e9211052f90e4fc9492c1c969221de0224ea5d1c2ea9dcb2f86a64a291317c834e890a0a5f01f572e59089d82cfd26274e555847e7a82a0e9d4fb0425255c7c55cbe2627c3baadee1f271088cd4f938aac41e7e97c350ead))
(br 129
(br 79
(k 6 8 0x8cc1c8693a274b59ec4409e9d8391160c844e8ce29b214644ec45822229d6ac1446582485334de22f7)
(k 7 11 0xd5829dc9084053b3f3d905395826a97c48899a489d22290a1a993889b1ca9d24486a64be0f30d808839828b1825353d435327353cbc21a9583883a5f0d4c95a1e455d074ac643dc1480a0b2f6a8484954fccf1104ad562219e322569c99e0ad52424ac1c82911aaa027295b2f4e890a64e50674ec1425632232952329d82b55826f))
(br 123
(k 6 9 0x732ac52d3e9d1172572182881202175ca4faae4a27f2d4f4398734ea7c9cc862299027a2d56405114e89d4fab44e890c444853b054c840c6413b3940c148fa9639c453ec1)
(br 117
(k 7 9 0x10255c7d0d105a693a4065b2f13a4350ead22609e274de938c85f4bc4e9be0ac125656a724acad97a1a5ac9f9394fcde6728f2f82b548290e4663e21a9923e64a1c8ca4294a4c9e264711aa9509549932c112172a74df07)
(k 7 12 0x86cbc4153ed502760a993791911f3dc153ec12226a8b52028895aab1824c9016a97c5395a4c93a6a8ad15b115593e5e265014448109e9d2de1113389d809ecad9caae3e111979cd291324444c95b2f41c9e9d26a8ca0a4e4ad4065ed5379051aa55a1c21e8a40511559016a86497c6f869842549cc1521a78ab434d54393e7e8b))))))
(br 94
(br 106
(br 75
(k 7 10 0x8710798a544f9e61e5cab9141196920e53ca24ad2564b0925aa5844cb65e41893d1d3e1d4834952d56c3481a5a40c4fccc2b4b5a7d2b3fb3849d2a9d15b4515a79cb444b967a4b49292b2712aad3cc5264ee597c649393349d3e2333342ca09678ca543a86f0df233e91940a8e7e52c186828ca563e13684d2c439474d9472f94f3f09b91c0c92a3e4d6333328e91c9e5f01)
(br 129
(k 6 10 0x24611e97c4e6a27489944b59ec0491a524a52f095958959495d170d27e14545a549e91219d2a9d0b5d1d2aa31124d9464cc574acfcde24f3d26b134784ecf53f19)
(k 7 9 0x8c9bc7295a29e032f0de538f32128cab48cc049f3f14f0e72f8490b12a439867e42497c666645c8bc04568ad92c243a93e4b55b0da5a8c1464ad1c448f2e59284fa8e1aeb0734a85892a734f89509f4ac6489a5e23d2f9ec053a0ad438ad4652a6f1331e5194aa7c8489f8693d808695690d1021d68f498ca3d4727)))
(br 126
(br 134
(k 7 10 0x1270cb032062b64e53a5412a979f92381a4ea30719292a40ceab12de9583a8e2a325caf5695512e93cb6022bc3895aa3112a764cbc4a606245012b453b251629c3a95a8f27c4f95a6f129494e256b25460eb012b52f4b)
(br 146
(k 7 11 0x954bc5892ac11012b507978ab13e7e0ca871bc8fa5a2c2b50e11e5cb94f241c3aab5621bd1f06783d5485a12f3283014aa5c99917939274cc41d2e39d9d2a4fd012b52b11256c2499c1e5eaf1024a95a8584064e772b62e17240cfc729934b83a8c48dca0e6af9588f13e55d4549d5f2b8ba1248d1750602f7)
(k 7 12 0x52d2f21223e7bcd62e2de93a970b98a543b90620e5a4488f8978ba3cea32893a072938aaa47d0b98ab4838a34a4958a572cb6164b42be57358bae497895a09379aa161414aabc4ea6f2f918af25e4aa9cf78b80a29d9abdc4bdca3de6a4aa5e3f01)))
(br 146
(br 147
(br 71
(k 7 12 0xdaa4a444894a19275254a58c87556a8c3c8da9a84495b2d076e52e8792247ba967508356a329525a5c8cab22b5921b54aaf077464ad5184abcd012b4e508972d246d4b9bc398430ee8cd2456a335d5183dedf49574798da6f0aba976196919ae95c2587937b952e7d1f25854925612156979de02b5)
(k 6 8 0x2e4f24a88cae43b8beab2ea5c558871dd0d4b90d57ab4489194a90b9b89727d56c115a27c81434eea3))
(br 75
(k 7 16 0x8143472ae486884a32a2a1a9512d869f4b9a392d2e6022e5cb2f266869729f0a2a563209f999ee2567f190fa4652b09a387d72b044268e8092f728868b093644a0e7584d1d0114789a0e51e16e5a5880cbd4b212858e589d1dee8f11342d172130747855c267ef32aa1cb3f8c8f7394ca424578ae3bcb61a4bd1f1b477558968cb0905d1be5b4b296a3bdd1ead)
(br 165
(k 6 10 0x2b472a0e79a9c7995a6f23c60bac0e65ac051ef710e2b507075a549b2bcfcde4f87347a8c7993383a1642e0212af311f01192254caad8492b40437ab484b261aaf)
(br 57
(k 6 9 0x64a02a742c9b851633579590944e8ef712a2c484a3295998957588f28e952449f112e57bb044065a15d47d1e124bdd610ba493f472e72f48dee10b4f9dd3d13e57c6666a3)
(k 7 10 0x2548c992ad08b56aac12b1951ae43a8d24392f42d5e51d2f7ba3c9f93305784cfcb9518609469f7b84ab0494972a3758812e55e1bc1bd373f15af722625a6f4da8c27d5a27d8227e7727c9f9bd46eb095329121c489244958384ac2484c355a3dc37902954dabede61)))))
(br 96
(k 5 7 0x24e5552f3cd2e595473cca3cbceb19055a26421c47b88f89a4455a2632e5)
(br 121
(k 6 8 0x12d37a7e4b42567b21a5a8c48e124665a2de8925472ae642af0ad84909112175732124319728894642d4bb012b65a9712d11f3d80a322334d0e58c93580d849a9ca1dd56ad4b8b0c251942d5f27)
(br 131
(k 6 9 0x4242749744832abca325d732127e2e6662b52e0714ecf607190c951885d2d5e4b94b0ea4a89556a5e124ad214a5d63256f08b1e68a23c6f22d2a25f452ab293ad1c64a9e070d)
(k 7 9 0x1d68e64c648cac22056a164b95289d29681cdc8cae66b012425c89ec4e020e67d1c44ba6ab98cb9484a9648e069392224f551613acb6021c42b94e9564c344d489cb440e6a2965aab80818602a54d432b961215e72c9c9a9ca978c84391eaf94b49caea328a1d65a405132ba5c25e5a93abe1aad)))))))
(br 100
(br 134
(k 7 11 0x3f497a648b1297e8a12a451e9253a665f032425bca12a4b794e9997abc909fa4fd4b92a52113a3c0c37dbca997a8c4451629c24ca745c445386f54c1e0627c8f12747c2c85a528884dc0d279790b9f91e5727e8c8732133b83a9d46950de13d03458438573793e7120649e4a890ae9508727841d5cde49d1e75518a928c1d546496961d48797c243aa4a4954697c9d5ead)
(br 126
(k 6 11 0xe6a1116578449cc8f51c9457887117439ee44cf497a8b01099a1d5e225472539851c94519174adef0147a944951623c939955e21caf1264393f291458b8759aa3dee1d43aa3d46ad)
(k 7 11 0x24e8f1274cce6951333ad274a974938c12128f759f45789fa5f3310ea31462134b43abe5226a147170849d49f2f256baeb135518752133557c9d1ead1079e879a4a1ce0f3d4a842c9e7ba3c7318283cf4fa24e28d2b3d12a1cc8f3ec9612116518a739a54609b460897bacf7479f632e5)))
(br 96
(br 106
(br 140
(k 7 11 0x4bb95120f6e54a825dca8912e81969744f92709fa3c0d2a6d0930939ca7e93a06b1a68f39e881a54a30eb49c37c0c979ea4dca7d10540a9244820d033d3e93302fd1c9f99a5c27cf34bc9c24d1e20f473785f4fc0d2a9d)
(k 7 11 0x88a8dfa45c4f8b272c144193f119ea2420e44d04658488f92b85a22fd98889a4e0ba978fc14819039583cbac378b3034fc467a9512b968112e5206c32d8289f13f031023e92a9713ea37eae4126459464bcfe8e9c92d107759b53e4cd2712a264499b4aca560aeb959cb25))
(br 114
(k 7 13 0x3ec1c127292ac8f56c4c53e5a9e839d342548924e9a96ae43ec9616095a0a473d83c8448c296734c8999cd6249c960e15aa4ca42548924d3e25c3aa5439ac439a8cde28c49bdd5f2585bf4898b5c7d2a25573050da5683e95a8f08f27e973eae52608f89ab55719)
(br 126
(k 6 10 0x40c14b911127c937b92558ab4818579bd535165679894a5c4ea526f23d623dd27256446ab032564250593abd264cc92c249492b92c2c25eb31f14192c5c3c91faac4420495c467a92c153e95)
(k 7 11 0x2bc4a9177ba3c5184b4adee9f0a325e5225cf749d1eb11624452b7baac4ad7244d5a1324acac1b57228f3d4aa7c3dc95478f74f956ad92ad440895a057213e24d1f2508f9588f8c9734d0de5786d4789354d459592541d111d67ba064964e8f07388a0e814fcf52a20c88a7c9591f41c81c453e892aa257115853eb92424bc53a7d121bc3aa7d723289312688a0e9f4ac653b05))))
(br 81
(k 7 11 0x8c8999f47588a1c19d2d4094e29a7ea1b013cc86a3252b950f2f12d8c83acb5362167d21a85a6c3a92a3ec667e2327d0eb2d1e6fd1070d12d0eb2986a32e5a79bc40cfa4650125e949d480c9e1a4451749dfa20ca4947869d65a24b0b44d1972a3c93893c3519a3896c66669f)
(k 7 12 0x21c395528f20a9f04acce72a3e1a5ac0c1e51e0fa9f1494e4fa8f82872c3552eb03cc448cd34da1614660288cfc93a7227e7e49527aec14fa4bc4fc9c80cfe1a1e73f23e47d2a23e2ea0499a1e5e4e60a671e64d602797e897a0a8120c2c4da9f96823e4e918a5a1cb18fbf44b63f0527e96c6428e9f9da4653d57938871e47d9f8b197c35ca97))))))
(br 87
(br 98
(br 121
(k 7 11 0x8da2c5e89d729171911627453cf57a1272545d1b7c9e44ce228c824f3d41a048b8b9334e52772852ce7251024ec5d1b7ca1c4044f483d74ba4f5831914d4f657119982367b11182b7c66364950129a60c664e951024a9f2cd)
(br 96
(br 114
(k 5 8 0x1171065584493d071079e9752617ca1a0d170e70746c845584acf42ea5b2149855906f72551b19)
(k 7 13 0x294f704b53d409ace60e26d4986f41c1426e8da973d888831fe27aa6c451ba5a4e0a95096a5617238a0673054982333d40bdc9512a4f4b1cb414e5db08df3940c15071710629d260b21d69693a4c1cd2795a0d2a2ac9325a751452aeae8da0d1620c22481499060e24a907054f44ac6507399b412a41d4346d124f499068d4fc8456883095a4c9f39c1e7a13e730719c8812ae568da4c55ac28da0e0af9))
(br 86
(k 7 11 0xf9434394bd91a6c4465e83a364f47cc6c25b2fae8874b8a166c36468b0f938925449163e44364a4960ee54388dbe59a932224b51b28727868ca0ff5e9cb1944496a4f0d17a86c6e7a1354ea7c8cb95ee3e59a83)
(k 7 11 0x12b2724b99a4e507170c9244be11a5921ac953a2c1130d1064d9b4484be4d5069da18419b4112832029c97e6a226429d99a7c82a2e13a9f9097a29c1272b27ce627d03257c8a1a367348c14f4b959929386897c645ca1b25089928435452ea054e2242fa757321729330e5408cd4e6468b08d4f9cc929051930d3e44fc8452e42e539811b4590b952e11b210da7c903059ca4ce307))))
(br 92
(br 94
(k 7 10 0xa30a38cab42667325e3335032c1e4241c4ce5e90bccad8cb945192b8392320c4a94b49ceaa356c3420c9b7287312a834789b0da4cd2a8356875a3355123204ea4ac044650740b954642d0724f01097a5e6693c65e7252623ce4a12b0d147173792f4b5291e69fa0f254082b64f0d15a79c6c28dca79c5eb21e42b35b419471746e6a12a58a0c4a9ee9b28e46fd)
(k 7 11 0x1070512b96ad41212f92129a4c8382851c955a2b52509314d1b055aa7c07595a4d5a12641a360a11a8290549cadfa95081518953f48c921799b4464dead418815582164f5b60a751057ea544a8958cab526e5))
(br 102
(br 86
(k 7 10 0x24b1b2224451920d4a2831b23652c44999458dc652611e32bf449c662e952168ba3609332a2f452c298cd622a908929d2619496a4e8d9d50629c19646195272520d16112832648c892a4f552371944a4d2b0d12384a2e4b63646c8dcb61af9)
(k 6 10 0x3d9cc5492524b195e891bf4498bd3dcae1a831125492524b195e849439a7efd44af4a986b2479a6a8c90b46d05549194ac24a8b7eb2492bce2e2649a89fa4683d25592468b92b261aa1))
(br 94
(br 86
(k 7 11 0x43485a32839fe8d86f0a63594e490534b9526591a2c4a9ee0caf791a6c16f8da2d2af32361c61a478ca266971132724a42e1a614a91946c4ac3449cd28f15218325939967a8311e1bd1a4a88f3a8495f31b11a41c7b379930da59011d63dc34c21bc871ac830d23aa3e4ea3)
(k 7 11 0x10252a0c649ca464a2c3490a672541c1c043c36027b918809930d398b141bf464889728396428912132c6506c121a8c883c3592465ca45d1980a8c929231534492b25848890959ea4b213f62e0608ba813293619506194f6972424be5a4f68a27545999ce32f3))
(br 100
(k 7 10 0x40952fd0a94ec3490a4a25e799468d09e9d8c8fd121419270708d8387344a8e1ae5107518a5458a54f8755485153551a761a4950b06d0e6a59ec5d0913d83899cf5e62724e49e9d51c64a590e1cd3f52d470d72a848d87514a36ce5fa237354953e3dd52236a59ac1067554916871122249aa4a7b4fa8e1aad)
(k 6 10 0x39cadfa950fd4a85067a5d9081cc908de38a4d2b3d8b8a58cb9420c933f52a494235254abf62e04aa4d1e8dc95f224b0b25212a9347c5c3dca39193e49842dee9347c65caad))))))
(br 98
(br 79
(br 123
(k 6 9 0x9a9ee672526a82b548c842c650544c6c47c9ca4a8182833d1e32c10c13993db19364cc4cd3f3d9124bd8e6a4f5334fc0e6c18dcde0711)
(br 129
(k 6 8 0x8dc351927f111193e6365343d89b9fcf62295044a6d4f889832113d14340c8440c658246c97305aa354c11ee2305)
(k 7 10 0xa7433cc85a328883d98244c4642304d54460a26b191832120a3047f93a36d3643114bccc3066641886a0ad52423e48fcae0ac1399e7271e63ccfe3987b4351121af9438799ecf91f2734a88fc444650aff27242cfcf91fec19093f0e64da6488b54419162b28123f212b2f939b060b1b)))
(br 63
(k 7 11 0x12b20c25e779392b2b6362b5d70d0c1829278684bd5b3949e2679819c9382cacf3093438a0c950d89ab636f925e4bd828684bdd6ad1194850ac18987caa67326a7fa0c2164293135759827cc4e3618293c65e6e521a085a3c3505256f91f2e58d89b8cd95d3426cce80cfe2244c9ac050d2371919a89c455a4f5054648c8a58da0c44e1a8cab44450d97c05ab03)
(br 75
(k 7 9 0x2272f4fd1f2424465e9fc0c8fbe42072f86903889193dd2727e97c3497c0dab0110386a269282fa272109797d1b1960b943e421dcb1944493a070d978e53e49799b0d44dfe25f0109ace52589be63ead)
(br 83
(k 6 9 0xa511372b042b626f9080be55a294c13e5e71f1aa60886b355b3f22289a3e52982f70e510d80c44c1116ad97c0c2b632466067f892c063eeb)
(br 67
(k 6 7 0xf914a23ef37c9cc24b015e9194fdcaf704f3fdca6a88cb9489a3ef91267fc355aeb20214c77728f97987721a7c9c55a8b)
(br 127
(k 5 10 0xc10f9958334f652cacbd3e4ce0c139c85cb1b086b355a608ad39636eb)
(k 7 12 0xcd49ceb242486230311640c8292a9ca0666a4cce22de646d1150c2563693049b54c18c8951ca5f8d85f88c0c8da22f327cfc465437585e9caf722c808e58cbae6649c6aa02a5236f91f272b0472a02eb39893c65e641501127a389b9fc3495c849f9831181cbc5e9f24ad012f5ee25f0175939404ad10a3e59a83458a514a75983212f495a7280be4e63e53f12a889f31b17a7cc9de71f)))))))
(br 92
(br 94
(k 7 10 0x40c52bdceb1d6a71ee81a3c799033adaa206873ddfaa914a1d6832553e47a8c15a7992972c2dfa0f7318d53993f79c7c96c4e0224e96c044691219d0aad8684fcf780c941b53ed51334be7e1b65a7bab4f31aa928f71473f97b963297)
(br 106
(k 7 11 0x11927f013f475a7f0d0eb478eb5193f2324655b034ba5441a562572d8291f23e833cd2b7e8eb40d1b4ae1aa914e4950d1471946d0e29a9712e224972e94a8797881a1c1e67e81a5cbe3dc8cbac86a3303479251fb1b44c4293656c342e95a3188736c64fee51058da1a3dc4651b46c143692a39a39273ad1b0a3266975684bd9cdb1913f818a31fe4e51c569fe370d9a879224951ee6d21a8190395a36229f)
(k 5 7 0xfd08314e0a56846c156a9f040a965a2328f36885569250a547c6dfae5)))
(br 96
(k 7 10 0x2d4bd1fa6a97a72a2427d3a6a82267a5d728ab85f79a5f331ca971caf740d7b190fd7ba0629452bf4488b13dd132591347c8f52c957a46c24d62518499c627257c8b1a4efd49492c2c92c4c49844cfe5d24d221473f91f133dc962168f0c27f52c65caad)
(br 94
(br 86
(br 75
(k 6 9 0x42d0920693c344d667191338ca3ea727a9aa1a858e52069f92f99cd6324b479cd63f0112d43436c665e27e168f9194fc84a329f2031f99c9479a4a859331ae5e4d52d8f9ff13)
(k 7 10 0x13597c0c7b8f981a3c9790d2273519e064948ccd48491392a32a57b9014250d23e44d099793f2575a144ce32898a521a8f92f89a9c9f30821a1c7f8da435d6b121280a32f724a868879a9fe47c4d0a1ee9f29c89a3e068b097bacba0ee4fbae6a46c4350af97f88199c7f9854aa3))
(k 5 9 0x9fa3e40e1afd27e2328fccce54b90944dee435d6d512584897a5e32f3))
(k 6 11 0x1ab191d70d254257313ae1aa10973ae2284a32038cd4f652c251906da69354f5d61b4712666311819031464394e28cff3f0a74967e9708b6aa36eb8691f10349d339ac4c96c6c93a5e8dc35f2ad)))))))
(br 87
(br 98
(br 96
(k 6 10 0x2e67251a3445e720a39cc5c72bdd1b23053906a58b9ec394954d88d51bfc28dca45d394a9175980e546c860e15b0d9bbfc20c9595921728819cc5c9e9327208d8cbddcaab)
(br 86
(k 7 9 0x13af72024e9e32f0bd29506434f151c5c51865598a37890d23ef121a165e2a321a47de2b38b93923ef191a1c838f9434868b392bc62e9305a92f354f5f228d212964ba1c9372821d1aa324c46a427ca0d7aff)
(k 7 12 0x648694bd0eb31fe8b886bc6a61fe8bc3486ca5214151a9317a869ca17a72cbc485caff999214348baf490b95267b1094665e2ae3646c72aae721e30d0f72f8384991a234932e8559869a951218384ae7af18daf43b88d4860ee57f886c943d88d83a361226f29427a4e4b2b20a2f64ac920e5152360e4a17286c9696e52369292d127259592564bc424ca5968f146ce62ea3)))
(br 96
(br 156
(k 6 9 0x2d4e52cc45d197289f0b39ec5cff82a549689512a4f84aa4e2e8d8289f11b17769054649572ae48b907092a551e25573174991722eb94f8ed0288e28d90b95fead)
(br 165
(k 7 12 0x72bdc3964b071720b39dc3424a90cfc79498e543676b983a7c1dab9102f759cbc21aad49886a3290a4e0e09386a5449af4378f6e553bfc53843656bd254e516a4a9cab914e2551ead498e52f43951e86ab4469074fae50613f0d172ed13eb524a86af447ab56717)
(br 48
(k 7 10 0x2ccf9166bd2565e9fe8bab4598ad8bbb45cc144a917419174f83fd174aa355b0d11721a8ca4b07499664bd079989b1ee838958ba0c465ee8ba0e932ce8ae523220a46a561a414e511b0d21a415729f21aff838b32f448d2f8cb95ee2941c526e512ab312a27d6a72ae486a4a2cab62f5d)
(k 6 9 0xb52cc8b824d3f0546895c5d6a2328122e8c9d5cab917a2569322e9f8289322e9f869191ff0d72a5424a90ced2349892a433b4bd237b8254e547a4e2e48c15d1aa32424aa4dfead))))
(br 100
(k 7 13 0x45c0ae9c46543cbd1792ad406d47c665e23e0ee509949512ed2f459a2e5493a22f051532576905038d4e0f1911f2572a848d935117418b39bc85da4ed230b32a51e21ca927de32f2725492f505e210651bc53e46c4fbc48f49c5e4aad)
(br 86
(k 7 11 0x8393f3b4bd231f23964a88c5c21c9332849995531b10745d0620e8bc844bcbcf62aa92c4448525a9c3c90a4b072431749ae413f3b8388d8bc34519261849b24c53a8d1a0da8b242934b890d94a29462aa614a90e8d3e483a869f41bfc516221847190832aca8da3eff28a52c5e5a4ed2345e1af1)
(k 7 10 0x92a249543501242879458ba5eb92cc7292a1964a4ed173fe1a5984ed17a2c343cc9419642e55c8b913eb30b98b9fee522e7f93b45cffa5c3427d66f138c1c4952a3fc7fa2f4b3c61a8084aa032f21a4aa5717599113dc495119592572c5c13e7986a4a72c1c45c86c1cea4abc572a3)))))
(br 123
(br 79
(k 7 11 0x13247946950e22648c92a8f3688125e8f3ead4ad09ec6e0a23ca38cb9412b3d46636095a9c65298385ac655aed117368ab445175682067a9527a24d118ca760a25f1911b9ec15ca24a8913a2056ab922292ab5dac124284a02425070ad84a0f2f45e4a4b425d5b3516a4acf40e2b522e799497255c9622bd)
(br 85
(k 7 11 0x88a3e24a326373519b113fab43b63e24aed3148db94fec12222b4ed8d889a368cb94ad6082554f2bc451b66a3c5a9ca12264c6501668e5202c54c8e56091f1214d4a592c24095aa91ecd9a8398fecd5289ab3593190975e8bd92836a3c7f0e24aa4b3566c455b2f)
(br 139
(k 6 9 0x25c5e98a3153247d5a8719246c93568829da93609fc828932c5da0fb1925f3d0ad254d22b4b52565eed649191194a919488a2a55920d29356c449592256c959a8f)
(k 7 11 0x4e4969da911024cc0482a321948f83b94484caad122465112333916b0147832c455acd1ca808c54054612e6556af44a52a52942254a9232e53b4888958cb351e394c50b58cbb480af546534ed4c8ed08fad92a9ba1211e958ca033556b242b472b04fe93))))
(br 131
(br 79
(br 94
(k 7 12 0x12af12e45c8714aca490b948484e92e951e44a8953ccf622d50a3252939e2444c12664ae8aa5a4e713cced2a2b4a3a8cea27a796ac34244389e46715da3a8cc2122244f2c12e43cb545c9ab5d27a4e28ea31124a8953cb552f25)
(br 100
(k 6 10 0x9e13d1e254ce7d16a8d8228aa7f147388b29578ab45a84956a4f16a811cea64ac914f6370525e8db944656a0e251ca52a4e51927a9cc6e0a2b49c88d9cb473994778a564aed)
(k 7 10 0x2555d12a589f51124a93a6627f25a3c1451d29588e54b894d1cf30d1294aa0a04f4ac15aa46ce507382b54408732052ab59e8952320de959ec153a4955a1621132582b5482a74ad092d2e22545258b8a8c14919d93d25292d54a8a4b0525227e98c969679a3a561a2c45ca1a92c1482ad5dac1)))
(k 7 12 0x1627f1ab1f1aa0caa52c59a146693b42967a1a64acd09534c15928f1da6a8b1669394b8d518a66ce46297a6acad4e335926f094d1daa18a1f4b9729aac10869e42e5ca6f609054ec54b95ab3f53815b0d0f2d54a8793b4d55886d2560a255052c62ec106982b251e932521fc92a8a2b5ab1f0b51a4b19c8cd414ed64a3e2e1d4913b4ad1163cb34bd0ca5eb948f87947d9a8f092c257a4455a72b565e87))
(br 139
(br 79
(br 106
(k 7 11 0xa551d454d51141419e0b5d1624bcb128e3251e0b2d1624ad470d1314653a09a36ae65a14e95879a3a567a2c453a569586b04b589ebe44a8f3251464b9293cc368e5850d9a89528c8692f52e4a207479e9e622bd)
(k 7 9 0x8f1231b9e88f3ec147892a2556a3c546ad16a4c88da4a9551815d472556bb48d85ca1a9ed1e2212a3b95e4a095494aea356af45a8b5768a5a369586844af45a97a20d5aa317a23c7356a564a0835ca749292b495195cad4929258684e51ea79ea560ac1))
(k 6 8 0x3145192b47c942568f66c445a90d628b5769622557a12a6723d26c108299a6728cde182669054f4cd339be72252a318266a3e56d5))
(k 5 6 0xbd3b582465aa9f0bd1f2b513a7cb15823e50913a66c4466c65aaab))))))))))
(br 98
(br 115
(br 131
(br 97
(br 87
(br 121
(k 5 8 0x133102a70a7409155991551c53a057b2f0a7409667ca1ccd21e0e65d99895a3e2a95)
(k 7 12 0x809f333509265f2562029d998bd759acb317a3252f1932140a9c3246b22e1a2848da56897cadc8d8f9484e61f3334845161a90bad2e2f450be5211667cc167212b4abe59a19a9ea04a291659c849e99a4ebe427b2b9fa369092b2468b0d122bd789c420ab1c549ca2a66c3e56334958d89543521758c94550f0ba66aae414cd87cac409662364221ef11231586bac868f))
(br 117
(br 89
(k 6 8 0x2649513a4bcbc2549943886a652f1f0869c52e21a714a84be3a90adc8ea42714e9bc4b9214e92a50ede2569d4989d2454e25c954e495c550d4863e8f)
(k 7 10 0x1014aa3d3a4345e92a80a752eb90de22ac9479252731512e47c742f91e9327a4ab262e12f45c543b8cd4f5031d81ad4038cf63a7913b2123a4eb36064141de0a9921e9d86adc9f8850cd9fa461a4f487825a363b214080df0d48cfc46a7a669e486a3290a752a21e799e490a757aa7))
(br 129
(br 83
(k 7 10 0x244cd0812352e434485031d42866c750d48d443350a254cd48cfc25e7317a810f63cd0f42ca48f8a8f39e88f1c440a141659a9090197d144850ab98e9e419a97a444ab261a4e5213344b89f2f8e89593e7a9d)
(k 7 12 0x8ea84445e686a3a9d4782763a7b0798ea6d2eb912a275164d8990718ea024ca2c9fa6cee274164be8b12a9b4b86d2029525c4e93c9e88125838c74ea8b47ad44c92e2783ce7a86a54255013d8e29d3796f256255164dd1c19e569347acc4e82ccf5160e29d2e4117478ea7b1327842a648b0f645a5c4852f8ea7a9d2e880a434d2a251e425be5f1d0499663a22de73d3c822d1e9d11345a6d9ab7))
(k 7 11 0x7c97a59bc43796e0b337bc6562cca1254f179a2c20b1f598b52e4a73d83c5013b8f93cd012fad4b709e2763e20295274deb345ccc0b94794f2b4352a25444d36b712e428f24ac8121a954ea9df20854e8ce9b5e844c9590ad48692b44e42b745c3c11e9d5c89523a87be433a3e7712a0ea8b19df28f5a83990545c3423e3a87be56f1b))))
(br 89
(br 117
(br 87
(k 7 11 0x18c4b916751165d06a9e52a449bc47b240f2d54591ea5092a3cc25a9161e49537848a2cd6254489ad4e810818e9258688e9c48aa3a869e67a4344364af11020f32547c552a4941b6731706d92a2b2b2570d21b1d828712943a8752eae43ca2a78a549d90a4ca096a4bd454f430cdc958b881356662948ea0491538ad15af10ba6095356478d14e28115ad526e9792fa5a3e4a87)
(br 71
(k 7 12 0x86a647d15ac12741cb2f25592b5192818c99091d4bdca972ae52c954ba1a0ba64c95ca394c990c2c5688bc0d3a4a5252071d4556a9310d489417290123a86a4427bcc45521a08a5ade3ae5afa9c4f672495e2123398294552e3a1e48b8a92f13d79ca440c76062b51d86822cc18e9d4c9909252832105ba9e6f1d1255b89764cbdcb6f145454f2439154a8791178aa565621cc97289925487868e5326431f)
(br 55
(k 7 11 0x21c9f9ca64a549323a990485ab1d4c95d20b3d4ab042256e225aa35490a0b0d4c8f10f39eb554a4a50d20a8cb546a89fcf5e6f14aa2c909131c4b92569e514b923ad59792f44c71404954588ec0c8ec850d3c8994344856eb972a5c90a1a82a3a4651d79881c7602475190975bc85ca9d)
(k 7 12 0x264910a5489dc6a9724951d21b054896a930952e93249921528ad415215ba2c4a94e394c9908c9296938ea5224ca53264a87192194c94c88b529334393320a2ed1d2e19422d4a0c992d7492a3ae548532772b2648d552a1c2e57aa89ca9727cbc4e89d908909454362a993c8911cc8b538354eabd11d6aa0428b2f72a1a1f49d43642994b9515154b1026a93d495e33f1932139492c350f1f))))
(br 129
(br 79
(k 5 8 0x1cc3392f3b29c1ee9e1ccd64dc8499899c44753e4e64d90d0b539c5460c667695)
(br 71
(k 6 10 0x11314f33cec9b0b644d164ddbc8c84b8aa3a4d89dd7516194a791d9d9e5325ad1c09e7d2653a52d2b26cf224252e264f5aa4c7989522d221cc3dc4dcaa7)
(k 7 11 0x4ac44a5c744d94e22c9b4b829d134c9ac4e9325a9ec29cf25aa9e89a2c9f2f2761e4954d82731d4e92f4b10d4c92a4753a4bcec8992a8b0f247626264d54aa6e9e0e6990e6950ce1ca809ece69d25c898e62d53a3552a40489a03335ba2c35499324b54a8f22968b35a6e5e6f)))
(br 87
(br 153
(k 5 6 0x2433d14a40c944e95a1e45ea55ab0113d9b93d5c92b4847b4e81beba95275ab05)
(k 7 13 0x275ca2763b2107164844c947156bc44a88b13e2e526b51aa4e55d1b50d49c9440a9e4214f3b0d580a2c3cc962a2d45a9c41e526b90d60792c974ad49c9448a9c49445a4a932f4e211692cf5aa9578cac8ea4a9c891a333d0ad1e449a569725788a7040a2d25a5a1c4952622f4b4ed2b539e41e69624c95af5e240a562af324a435e2494958aa0a21b2345472c7472c96962d48b496430b))
(k 7 9 0x4dc54254def10954050e2550137c2c408876a9251254f50e9578bcc274f18f96a13a6aa272f0ad78c7c9e15a72a74d513a6ac04274953395af137ccc809215c872a1c754ec8b4a9211722436f47c4c8fa4a8a8b990c2e9617a752b50120289d2c3793e3e63f3b13e20b3b202879fc2e6697))))
(br 87
(br 121
(br 114
(k 5 8 0x4e915479ec8b049697174bd1e1ec8b53a1c47849d2e4a43c4093a39cce321cc9d88846a3e2a95)
(k 7 12 0x22219b257894b1264da041c51a2ebc424e968f8aa546688e9159e9e4788b547b350213d4794e8123275a4a78847cf494a362a95498612024667b33046a9d0247ce4cd09ea9d021424bd3d46a9daa47c5425e25663154684fcff2566bc5171722a458f114e47c5423e4a53a2cf24548ac94465aa11738c55e28b4aaf429a5167a7392a1e14f3d27a27a93a5c95e2f9))
(br 117
(k 7 10 0x29c29d015e89d102a714dca17a72994485059c8729c62a810a097a918ab5517330f24092f1c45b86b26d032525516a1880af44eb94328912b5aa1ad028b9998c35846c748ea5648c354e11b054f49ec345391d23b3d448973c4a746c851622b0f12987c35172428290d07b25a588f8a8929c4d578cad2a45c92cac92d4d3323a4566623e4a8721a92a328aa544a89d09eb9379162548d53c85ca93)
(k 6 8 0x4940cdb1cacf66a9cc569216ac8c4360a2e525909171e30d10d3ac852a485ca41521394955a92111b051ca569ad1693)))
(br 117
(br 114
(k 7 11 0x454276831909d79c748e89d8ca2a28298c5447c951da59e42766623c8ea329d458a10b09762a92a3a9923a8ca74e60a139c948ea334313b3335cbc4991621a8ea4d0a215362827d07318e8649c7450cf30d4c863172930b9a09535392f999cd3b21)
(k 7 10 0x11329c53a271d14a5923a668e2899d44f4cd8ca42102369e42949648a2e2a14ecd14f2120224d6a4f52153a0435519ae9135a8cd4854e8b8ec0c4991d2a7214949119a829dd3243d431224d8f70324c4290548a054e15a87d4c38848b347953c0d170d1224b8a74e84b93a6b4d88ea4af326681cbc3ac843c68e48682a98ad9ec4d16bd))
(br 121
(k 5 7 0x8999b0f13666c0c26e7e29c72c943894f3d3c90366a268b)
(k 7 12 0x3e445c6c23af9485170f13223c5f5a8855389929cf24f446d031d89899a76cd0f25bc7d5a877999c45156a474f3010e55a82d4ba3e96642122650e2b56690d4f4e519aa5a44f2a714e4a52215a5393b5d46cd58e81f29d47ab67b13458b525c2b67a8b06ac4d01458e54756a22a86a3b3f0df0f539e444d1610c7922d6a1649127c8b53b353703))))))
(br 137
(br 89
(br 71
(br 123
(br 146
(k 6 10 0x4e5270897286d56d2c2b5199a8568811a51719a382056a3cd2e3b6f23a23aab2f52e2ad2b26d6ab91824ad2a26cb729632c712b52a222dca5a083ea94aba391114a55d1d5af1)
(k 7 10 0x4096f1d26a465824b45acd55b4319296a6a2e63a26b194758223a48a2c529929ac5c3263a9956ce45685aab5419693d16f4596b357c87d22c569852711629f2d4893b398c8610b7a78992b4c34b1224ece63a0c9204a58bcb5e2f325a3254e4b53526aad24281cf56a4f62e4748ba433d117352b62d48b5592178cb69f11))
(br 129
(k 7 12 0x444c108b3a9ca6f1164ea6c4d826e769aa7a8b6a93560dbc569aa4f5358888eb55111ab39a7d6c638d54d8608896ad75164ed4b26d325a84dce42ac9b339171161d1c3e9321aa88882a3b4f9c9f488b0c5695d95a653a23a511e499608e50fa368eac106d1d582ad5aa4c44506445224752f06fa7c45caa7)
(br 117
(k 7 10 0x1ab0b25a9395b5be5e4adaa04f9689393cae4a22cb53044da32919cc14494c195a3a306722d4c113a24e3a997284d56b271ca349833956be41329b978992d52f099728b59ace55b0114f5749e24445dbc4896a4f9c9e227a56ad49d9384bea60fb55a793db7a2c4da569ead62af3)
(k 7 12 0xb7ce4304ea568c172be44b55b010963d9111f325959253061620256aac56c2d2f2716e5284994a5b13d4b54a4ecad0b378305f292a4c82cec92a722de032b24a9b18292c2cfa28e8fadc404466baf38a95d4b5e2a545896c45151e64f4e5458e54dbe50127a8a92b93c1532c7))))
(br 151
(br 129
(k 6 9 0x1ec94a1a8b1324ace63d8c145a9c5ba528695a970ad4ba6c2ac9b4cb1c2249b2756e18f1d26e72cf4396d21d4e5aec35322d2aaa2daa25c6aa2d5a6f)
(k 7 11 0x9aaacb93542f5aa274d556c04274c19e95a2b652f921a559012ad2f271162048b255aa1568b6093d4ac8aa6d323548acac9b8089b3049e9ca2948155936997c8132529be2a8b79b1c5b92d4ad322755a3049badc4589d37b560a1568b2744eadc8e93a993045593a4589d4bab5f2eb))
(br 143
(br 86
(k 5 7 0x3c4559aa8688b245e2eb13a2728b558439572578bdc8896e94a1a286bd2dde208b439c55697)
(k 7 12 0x971ef3920ac120a8ea1b113544752d7b9d6f312d47539609054750d889aa1397ba2de641063a4e8382825c9d55916b70ab082c74c9394eb05f23c499099558f6c11391324ec7556b77b812da9bc516f714a4552a4ebade73d1564158225cc70ab8ea0ac120a475eeb7928f10b7459563dbde226a91512d78bdc438df2779a24455393dde624ac70f192bdd6e3dc9ca221e64ac74c882a024cb1daa9b))
(br 55
(k 6 10 0x25cc704593667818f71126693897788869e224d3b1181ab4136678198e4e51510b33bc43dc0d16d515a21a9712e45b1e0a11631c8b4ece5f2b708b275d624e9d22a78a2d8ef3)
(k 7 9 0xad304d51e627486a456eeb222608a5a1de61232d495e2f7129608f740c2b4f6f1889053ad036a8ab3dde68b1f240e3a7295a156c1948b72b61a156ad78a5c558951569d26c8b6a89b106ab156674c87c9e29726d6e2749921cab25a8a9e24e4f17ba2de6c7)))))
(br 99
(br 85
(br 76
(k 7 10 0x10d1ff3d079809ca45d3c1334f64296bfdca79a248093d9893d09e2fd3cff7c8475ee7cc7d0f09e3e5032fd3d8247488bdc87bccf912d8da22ff44a0c4b5fe3947f8a8e54490119d4a2368311a67395f29b)
(k 7 10 0x8710f6aa5443daa3fd828d182971aa235825f1aa46c7bb54878bec146a0c60879a1d4a394a54487bb548790653cbef34a83ca367badd3618305182f93cc99cbc8e8f93dd071f182224d578889305ee454a523a5ea25e70f29c943e4404f1a7b54a7bccbe8b))
(k 7 11 0x3dcde46d32b707ca3ca791e9d5b92f43d4f0c1a797c2d93a85a3d4a8b07547852a3c4d52552bcc3e879c753ac15c8479f48b23646d1e995ba4c14a368a530a3d724547b9f3391ee455fed510a9c8f76ad3c2427522a9113b01478850bd908974ece61e8b25e3de1e3e45761ef722898bdcf990c943087c99c821131d4b5ee47d0f66931484a524af93ca656e9b))
(br 97
(br 91
(k 7 9 0x9713a4bc9c26e1ef11e225f0f1e31b86a2c27297a6d2e46e2a23c435159793987a6cda43c4b9324ea3d170309b33887a64fe2069b4b84dbc5ee284434ce9b8d90f3cc38a0a9ece49ea564da048f83fcac9b8798d3a2429b27a4763686a64448d6215394da7516f9)
(br 121
(k 6 10 0xde3fbdc29c878feab7297a08f72aad17310a75e822516ab72c542649d13a8b23645a3c26a9ca2e1e23a7f8da6d6a43cf713d40a567f11e8b558474bd13d0a4ebdd4ef9)
(k 7 11 0x12f0d22d051ca93be4558be3e42d4bd7c86d20495819fd3617a45c350523a9a939474e5989378ac0c116894ad5622c274fe3349d33cad6af947c6c7ba0612e954e81ec8f81a6c22ce540d1e40d36975a8729fc8b08d0ce459ca8f81cc48688f81847c0dca975584a9ca9712a4c47b72bdc0f72f4bc0d4f111ee405ca25e0623a4dc6df2404f90f940bdd0353880c344ba02e511e9793188c0c8ebe55699)))
(br 85
(br 69
(br 71
(br 86
(k 5 7 0x3950d0f73533444974214c229478975121747b4c96c869cb0b)
(k 7 12 0x354759ab0d4b43acc1409421547ba065d4483551275bdcf942c74889aa2f50d4292b38c047c92d4f475c349ebe63e3dc95284444cd40a966a206972829ca6aeb3e4c14299c90939328759ef219e89511990a966a3e4a0a729abacc142a0c7b9314557a4ac7bd3d3d1c5f2f3202454eb799350a7a5a7b5f14e7bd3c88892a22897b9e680d1cb627b3523aa3a6a88bde424b4a38eba7ce616e5))
(br 47
(k 6 10 0x21a7cc7cce72a64104654f5f229e06c10892c9039ab544bd4f43d1b52df253c51f170f52d1b72bcc789ca21e8dbc61a16c9d21c498cd9a9c5f24d45b0899aa74446aa223559a9c606ad)
(k 7 10 0x53c879ef1f0a59a9e612192a249c90d7899aad8f9fc7c8592b606434f920c88c044e5f24d4f975bcc4347593599be4e2ad8f890a947995af915b0315a5b89cab63e79bacfe3ac92a9490a329a94ad5115395d64e5357cbcc4eb0438ab61ea7)))
(br 129
(k 7 9 0x608ad304be970e52f8e5a590a1fd369912f1825f26d2e2149917c808bead0ad36a6cfe0c140c750127a27a811e63ae507f728c136ab51eb51ca0f24ec3c808b32f5b8834c498b96222f43d8fe42b955a274ad2042048ca163a56b9582a7)
(br 149
(k 7 12 0x42a6d6b1b10733338ff39be4bd0a53e4c187a9c4c83348d49be56a2643e526b510a6096e1e033c95f28524a4753572b0460840c75257cad5ee8f115294f94d87bb943690252be51e1fe11e9299d02f911e2850a3e5e64db95323044e932474ad3351e15a929b536f95a8529f260c3d4e7f)
(br 169
(k 7 12 0x47c6c2b4f310ae547bac8a9d660c3c7290587a5c438fe2b4e54b898a2a1fdd6e51e672be51e6121a43ca525e8fadc66a1a9ea05f210a445e64d9fc9772a6453c1023cd3936bae9e8f2364553587a6c9aab5f21f2799367f1824052e758ad7ca3dcab50bd1e6e529456a5cc115af98784baf488982e5272f97b8f31e6811253cb943c90212e811ca8524a8c9e49e39c3c3967243e4a394bd799fdd6a7)
(br 179
(k 7 12 0x3dc6ac3c1fe1e4044c95b0f4b88d92a9921e56c95d70d182136449856e264c1878759eeb78083ad824f24a4d9fd061254d492bae9e4f7984792e4e52546cfe6356be44b84d9fc42cf756a5cc225c75a325693d4ebd0fe2b4991f275c952e4949911e0f992a234b4b879a4c8326a8f75d3c14e8514ec11114d54e8f7b88f1ee75a9de71911e46cfe4b93575ab49ee5)
(k 5 6 0xa78792575c3443cf753af44bdd646dfe16a1834792a3deee5))))))
(br 69
(br 129
(k 6 10 0x1533c672295ab0f13987a6ca988ad4e721f486c065ea7056ce456cbd4e2744c936752b56a4bc112631746925a7a9d2726ac86ba8f)
(k 7 10 0xf93c48291f4bdf31b092c850d78845274adc6c9093b397cc3c354de7c8f135642f709b8a9ee8d92d789353c44a62a2766b0f11f1b7cbcc56cbfd4e1e978f312525a56ce61f53a787893da79bc308f943547a9c3d361e2f3495391e432ad23c4c24b53549490ce6a70f5389ea750d29e3dcea64c851eeb))
(br 94
(k 5 6 0x10f46c4e8979ad2e53bac8189d8789d7592e49492a4453a7492a5dee9b)
(br 129
(k 6 9 0x2369923610236cacad47ad4a707b978b54793924d4eeb08ea7a794084bcf24ea054e3dc979e49e93a668f27b9b56a9b)
(k 7 11 0x4554e4cc3c9709b405322569153bac7ba56264938d89723c23d5a7b0fa43c56a3d6a9327a9594e25f1d4044e94f2b3d90f0c1a793c4e61f2b49a044989d25e5e26495a7a9d2b51e6375833a5619c7925e1a6729d31c3c25e633392b21e633c8f34bd3aeb21e164e64bccf1b1fe8ea4a9592524af127aff31bdd36f9))))))))
(br 143
(br 89
(br 123
(k 7 12 0x13918f1d2972513616a64c752d1d6919231f2eb3b937254c813a4bce5372323a4b6722664f2b5b893ad44d64aeb16e9d16a9985acd64aab56856d1423d372d1560b68f489174ece49289abad1e11f2b05b47ab56a4d53b2779c0414b13327b0adc39a4ec195c140e69d3d8a5a756e29c7b4944bc743998e266b74eb96462448ba748b061a74b555c9c9e8539169d9abc5e711)
(br 130
(k 7 12 0xb70809615ca756e2ddaa2e5832b1aa495830b22a78819ea71130455adcf199a2c4c9274cd6e49c90a7e93b041d67e4964ed585a5c96a4e6092512d40a65aa22cc1266b70f149d2ad50e626d3b12a738a8733064e9995b1c27b3324286c444cd2d4093363a1b2f4c9334b44ccdc4f94eb96089f26ca71f4293334b83e8db334fa244b52b4cd0249c4864f3325a5664f0b37a65aabb)
(br 128
(br 74
(k 5 8 0x75a4e3ad1e3ad372514d99895c364f110a2c55d693bcc2764ed5)
(k 7 10 0x24ef91d70d097a3a4637b948f0de3ad1e9b0de4b91e4db549fa66758799386aaec79a2ceb3b8f324a4cbad362ec86bad5a23c72a1b1135418e611ca869e5326aa6c478bb1aa55a5e86ada5a1c4d95a2644c9ab1515a79cb57626c4da652b6389925c5b9327716e6ac64ad9981e536529224ebcc585f29585d275ca9909d4b85132430ad497478ab43ab5d72f))
(k 7 12 0x11704b94b2d8bb545685da9d17888ad3ae4b0d1e25d8957584f5e29509fbc67abb88bcc3cdd62d5338e8eb23a5d95b4b92872bac91976758639d6e518ebb97a643cadc1e28b13d559e27975976f312e27b614c9274ab062a1325bc5492c9e1af9))))
(br 97
(br 121
(k 7 10 0x19b114547b9d629d771709d24e8aa560222c9b1d6a77baf48889b29c26d6e1ed4f117bb941769a49d3a14ebb1425387955c567a49d1b43c5a8759e54e55c552a2dca126ca713580aac4066a9d7b82aaa0c55324eadcb508f9a8998aaad9af9)
(br 124
(k 6 9 0x14e5aa045dc348eaac16ae575a3c21a775085d9028712a7f4d886a053213587aac669cab547c6c669ee176a129c9d998991fc50932bb2724ca2c5391643ca73fa76562eca11ca9d1ee34a6e36b7)
(k 7 11 0x4344eb9499a5487853b95d68f045977158b8eb2545dcbe1a1d6b50205772f8a9d6a772a6499adc1cb014c84d8a726c9d80b956e45c1ed3613a9b5b84e9ed4ee588bdc4ad2a4584a9171b4785da2c95116202b54ac453246c4d93a22448a749986a2d6f05)))
(br 93
(br 121
(k 6 10 0x14f1715af922e266a71e2559361e54f157ccf45e93310278c5c4cd174954a3c54e46d37157ccbc26e222949f8b88ba829f22aa511b8aa6df2cd)
(br 65
(k 7 11 0xc7202bd0ad91a8675a370d182f913318ed54444cc6dfe30499adc50d5a60a1df33d1aa5b899c44266c61e666d50e54cc6dfe31cab17a264a52eadc55b051b7cc840a791c356e1114cb1dfe0a1a665650e66b71331b7cb3431d32459635b9636a94145d82354c18588b1365094b2521a4558e5354949466d05f2998d8a6adcc11826ac5c25d32c7055d353d3356e60be66705)
(br 83
(k 7 10 0x22a3cc0460be42de96294f93061f532023060a0f2631cdf20cd86be50175d0c39472c45fe0e53da1c5346ac557a72cbe0222c40a6440916b713ed5116244814fb060a102793944090a294cd45adc72916ad27a56b05f3331011aa5bbfd7a25b2f12d97bfc29e4d9e56e21d5af18685696e60cf45bb34999638acbdf323)
(br 77
(k 6 11 0x529f3011f2b525e888996a822acd7c8d582973418d90520a1e4877cc6e4b5309f4c8992dcf20814cc1418d32f9668852b47ca650f430f94c865568f91f32f354869fe7ca02b73c85bbe59b23)
(k 7 10 0x6ac2c2b62e48e4b0d1155a8a52856e2ac9ea958221ccd5694327f2314a50cce4af90f66a95a22b6325b233ac639ca5b95b3397c042369f306a61423548d9ecc14fc951716eb5a1846aac9f09122d4a508814fadc24aab29b066705)))))
(br 85
(br 121
(k 7 11 0x10119b1119a45c547b88ab36222673d0b58d93a950b5888958ab343993649c2d536939b6020a72522c4ea9c53936b588bde6a9f0f212580bac39c3c78a0243e2a8b4a9194951d0c2294eb538eb45c05eebd16e66814c75a0d165a89d53bdccd9a89521c3ba7e9cbac92c9c5689ca9d3a2f4ad9289fdbca8c9e3af7809415343ad4f3d1362d51e871590ce75a7f3d45a541c51623c955a9554f5414cb362af9)
(br 117
(k 6 9 0x42cff2870f22a928f76a822d0e7bc055abd0773554e4c80f35980d0e4b0d08f29c56890cd61e809de86474ad12f3b88b0ff7b9dd5b01998459154cc6cc1101476662b51e7bc9506f9)
(br 133
(k 5 6 0x4149722c28f058dd0441642b518e51ca5306422f493c360325)
(k 7 11 0x12a87c14f9242868cd7c8f931c2567a336932b82a0c3e4275830541819b2b485070520af94cd0426d9a2b61a7b8ad7c8c120c50d370f82c9411533cad2a3dc9aa42ff22a3d87360c153e0959593673033a3d9a43d2b82a4b432b5f2b513526b117b90f4ae0a4142659b15495f219cad1e266cadfe26a88bdc63a56ff21e3fc7395c1482a2a92be50733))))
(k 6 10 0x9fa2280a1e8b1168789b1164dc55f2cd17a445ca46df21e2bd395110e70114e80be5161e288a03351e280af41b622e50f1a7a8292a02f94dbdcc7)))))
(br 128
(br 89
(br 151
(br 149
(k 6 9 0x354995d98e3ccd523d5f1522aeb14e0a786a2d9214f4d07353c34545331d3c91d5ac0c8ba4a2dcad125a5a3c39a663af7)
(br 86
(k 6 10 0x4752d11792a3a96af4f9232e52070d1e699845bcdee25d197597647537818fc475d611eb58188ba3c87578910fa5aa1d761d67513a6a9f46aa1d2f43)
(k 7 12 0x4541e62b4d2228acb43548f8aaf425c8b91a070d2461e60622cbb798972ec529324ea2cde45cf3086a2cbbb18bb93c8c4453a86c0ec223c99759dc2ed157985798e9bc54f7918b581a6c91a864784e92e4d917230f74893aeb5b84d97645c8daa17a4ecd52d1d663c5496c9de719)))
(br 123
(k 7 10 0x4c9dceb21c4e89d31d3212f192469b5b95a22c4c93a772b49b7997c8ba3a26a8ca751d888ad1274eade5611793a7449e2240ad5e69f13a45d270c714e9d3dcade656abc4951975852d5a618b89aad51945d1d818a713749de71d12779a731716a296a0c76fe204a557c96568f)
(br 130
(k 6 7 0x4ad0d2568f1224eadc9584e95f2b8884f89d2555f2b6ac5c3ac95c9d1e2742555f2b09d9cc9dab0b)
(k 7 10 0x2573f0b995a3c9293f9686f1728f1721c53a47abe56f31272069b3789d5792b47b547585d95af38b875a672521a2455b27858ad22256cfe464952345c96a1b2724a91a6c3964a2ac8f96a468b8559aaa1a5c1bcd2af93ab6968718e4644347295f5993cad1e2074d1930d888496568cc9d031d65798e466ce22cc72be57157985755f2b17b190798687995a33270f28cc0daa95))))
(br 83
(br 149
(br 123
(k 6 8 0x2dd572f8ec0c17aaf3d8a6d15175281cd03a2c75f2f308b2f55a798e513abd10fa99e68b14329a9cd4d57879cd6eeb)
(k 7 13 0x1d70d22c75b948aa3a45bcc6187b4360640c8aabde623c2be2af375a5479915048b94a69e4af8ac3d86294f9186235f229a5c569a788b1e4afacc8e1a5ec5430e2ae55d91113f2d2f9a2c745e91a9b8b8ad31d1168da2c54b485d1e4b78a93f52c728f245da4f70d81cbc7c84fd027ca647fadc8ab5576039d0ca19de1a45addd705))
(br 161
(k 7 13 0x57839532973e61e1f2992ddeec31177bbcc04c9aa5698e7e7ccce2e4364621a3557a7ccbd0587aec7b8790f23949d88aac154798e9354344b91ae588aee5f031fe12b0d918e54147bab472a1b2587a06eb)
(k 7 11 0x12f8aa22ff0998b87cbde66c315e444d52dc3557a0f29b4b61b2f5dc8c87a462a70f48e4aeb05dcbcf75e8f70bb2be5f157c854e5e1172f6aaec45bde2ef30ab2750d13f55bde2247455916953dde611a5e91e11672a34bd55c542ac8105d55a2e8b1d0bb22ed291c365f030f76193348d762ecf779879a54f70a69cb155590d0f272c5576435154dcbe0624647c94b73cdd737)))
(br 77
(br 123
(k 6 10 0x558394c68cd0c4fdca2e4ff95c8d6eeb11d5e9f24b5450e642c7656f305bad54f8ec0c7c8a7c4606c3)
(br 130
(k 4 6 0x9935495b0c102bb4c8a1c356eeb18e869ab0b)
(k 7 12 0x1d72b088b950d9fc8c88c0c31c57a564615ef395c54494bb24ac7858c79182953240cf7113552a2ac17e1ec71d631e168f354f34b1534344c9e61e4b45b9330d2f43e50d4ca1c869aa43532799185baec95c3d8622a8ebe45baf5d605eaee3aeb0af7c84aabe5715798264f31d262436461e62a4566ec315663837a2c3263b515d855c352a06f6aaed0d156638991bd771d3cd3e072f)))
(br 149
(br 71
(k 7 12 0x3dcf30e5318e539a0624c8b8282649d39b949c90a9aa3279a2deeeb049c95d60a593a2a9517a45a3a2962ef779abc8188aa552f0f652bdde6c714b4164e8791d7b8790da528f725a2c8aad606ab0929fe9682893be412b4b79c555e29a828ab2be97153e61e2229510d988a18acbe061e692ad4255e6af09d7290d82addd6c3)
(k 7 12 0x27cc718eab24e8aace6aabc18e5695d8b8d58ebcd5e0f9a7bcd6e14f8ebcd56f703798ebb4c8bb6a87c94a7faed6f051e6618a6c4422e06d53cd5607313a8b75adc2de06c302969e9923a8aad43db0e06ab0b530d56206b18e68b528b19d6ad50aee5e0c74c9aaab1aabb24e6189d15d4cc35d6b78281f31d79aadee77))
(k 7 11 0x10b2ac3955abb3ac4c9036a8ab79a545da1675c146184fbcd56f705aaae060f97ba06ab31de60f37c9ca81adc4c9035aaadd63cc2d4d622a7f55c0c9391981bad8643caf31c2d5570315e1ad0b15e1954a7b63bcc728e50e58594c99206b5558f91330d15a8c9197bb956eeb22e3e64e87886c9c72a6b0f75b0e868f)))))
(br 134
(br 89
(br 129
(k 7 11 0xada6e992562467ea73c893a451d15d29d3a9fcae0a4752115d8ea5705095c1522a7a1adc1ce56485059385f9f84ad3a9f0bf3f538339233f61847a7447a44a72424860a9912b4a92b82a428ba7c4425c892b495a784de428e87322e57050be4792b4dcde794cb543569e354458951e537475bc5692272897649ac3789ba4a6e1bcbebb4c8671326b5bd8627491122b71924885f5da654f2f)
(k 7 10 0x4bc578bb15e2be222bdab278285452b112b5e32b24e13aaf192b708b43ab5e3232220bb4cc844b533270bb4fd322652b2ee5a224952664ed582c2c4fc5da566f828e512782cad1e21d5a11e9d2442460a9914b3ca0b255b921474bb17717177274adaaeb))
(br 83
(br 129
(k 7 10 0x4ad9272d64455caab26c9f91572aec4e87b3ad9a12f431439f9cabb22e5ead09927491829191ff2343c3ba324dcdc3fcf62f4850ee9d75cacf20f29b14226cf227498b94a32b978851e44293a23cff3c9ec394e620a90c3cee3fcf647bae86b70fe2ed0a255ca458bb16e519189b1cd4f0feff29f232472f0954e8c313661cacfe458a1cbd05335773f3d81ed864dcfc979374f176394bb97d0d2f11)
(br 117
(k 7 11 0xcd17b233fc56e1e24cc3958852427722c789e64610a48cfc72bfc4152140891415213bc3e86b70ad4988f619352dcad1363ba562068650d2b4796f05878f191c942434f4ac399023bd0e1e0d72321f431773f2872b0d650d0ebd10a77255fed5)
(k 6 12 0x546870f7c8ada564b44feb2795b97b2f11a15e969ad02d504d90e8d5688128466a456ef114397897c3d5a22ccd0be4d9e56ef991aec829115797616ef191820b2b7cade1ec3)))
(br 77
(br 97
(k 6 7 0x2ed6ef11321f2cd4156f0f21e5d8bb668bb2545db35f22e487adc2446d5baee0b1b07f19a8f8d84aaac3d91eb98886d0679bb356f03)
(k 7 11 0x8381adc2b4d51d641ade46356074f11b236eb1aa1377f99e5e25e79a7c0d562428299aeb19a3cc0d6e21e8320631c87878f94f93f15b0f4bcbf4313f27e062ddfe9784fbfed73713e4bdf23352f81d3d769901d55af19192b2ec10e795dbe424e7e8789fb54995dc16362be1643c50e1eab0cd918a1c161eb70f93c92a43d2b82abdd725))
(br 71
(k 7 11 0x4ac8b5bc0c6a85324e4a4589594c72892cad269922d6eeb15e2b5d6418286f14287ccad5f1b3aca61070b0d5a7c0d1624e668937cc6c21697a1bac3952e256569bc0d32ab050cac78c455e3e47ccae1e394416870f1ca4161e15ea195c95d632451d5657d0c509729099b2b091a187b1b43fd6c5bbae570513a4766e33656f98d8670b995c6c19ce555c44274a195ade06c3)
(br 65
(k 7 12 0x2eceb2b4355d65dc5c46c44a2b0310aeb11581b1d5618f4f3fd769915e75848abe36c309f2656e1aaeb57881b5481d3c829f32509f1fc7b4560616e3dc0dfe7ca6556284ad22e1f30592abc4161e445fe995d84cc3caf10f82add872b)
(k 6 9 0xa122c66a0a9975adc24d9a2b4b720b2550882c44d512d4fe0b254faec25606112116939fc14f9928ff3e444a6f034caac2dd4204aa167f110f9428852ee5e3fc6d56c3))))))
(br 89
(br 123
(br 71
(k 6 10 0x1f64eeb0e62767224a7d93caca792d4e62e272f3445160c2af0e64b94351cc245dbc3955a90852986ba4b89117a81296734f92c2c53a2e14e45bcc3e94e3cd16a52ae9f03)
(k 7 13 0x274c73c42767e57c8d0b0be4fc0c31c3e97af118e7b488a5204419165d24e7b4ea5e0b6812753e21c8b24e859ed5ef31d623a97858892755622492a045c95624a8bd75026d2753ec122e45848bc4be3c4af22e9f4184f9f66e92ab42ae4a5c94e157252e4a7978911224bd6ceb24681a6cbe4cc5ccad3eb7))
(br 130
(k 7 10 0x2baaf93cac204b96089f6aaec123390df276093f30495a756e2549d09d40c5daaeb1d6133aea726d2669fc7499a729d6087d4741be669d6ac2c27d3f4e86d2b61bcc393a751e18653a3c4ea7c9b85f29d3a13e9d5ccfd6e0de2753f1713a4aa2c27d3aa76093720cb925420cf620d1616e53cf66f99812e9227eb67b8ba75ab03)
(br 129
(br 144
(k 5 8 0x13953429c959ea9a1bd354e89d4fb0427e2e2549da467d12b4d0f245af41073d3e88345a769ed5)
(k 7 11 0xde31c95a768b47bccc112ba6b5420ce527d3a156972748b56837a748b6a88b29c6f27d8222c53a7449d3a6f18249d3b4ea7de629d4d0de47b044e9721365f5d89d23d06d51364e8a737861a74a747bccf222c27d3a459ec1ed3b4fb0431c6f22e9e2753ed50d51d71730ca74e86f27d820d53791f4f45bcd2b3d))
(k 4 5 0xc72ed2708aa3dd613a83256430b))))
(br 83
(br 129
(br 96
(k 5 7 0x931ec82a2c90a0aeb0f24087d90a0abb1ca3ce7a8e91d4088ebdd0a11d7ba0a9ea053aab)
(k 7 12 0xcd0e555a3c4593a7289d828409ca8d275ee324e54a859669ec4e9ee1573513f4366ab43fd76728ff2760a2447911e8b11627cf69d6689b22d3348dee13b050c23fc164f33f3b94d88b349f9fef79584ec142753fa693ecd9b85da149f8f77f9ec1e576a51222750272bae86b71163adca26e7f14f23e9a2e9e48b0791754a918a7975d69d9e895a2e9ba7d6f53deef3))
(k 7 9 0x2665696e3060a16e6aaf5febb03db94b77bb0c3366a3562e3040e74372addee182102836ac5e0a7fbac5d857c5ce52566611731294c13ac156a55e9cb2f878e509d3d91717135528ab6084ea051775c3deef3))
(br 77
(k 7 12 0x35487bcc20672bcca7b5472ab5764f479485053dcf340d6e7d07bade063345bbdd05a49053dccd4192a42d231ab030af7b92af3a7a2c7583557666c6e0a3ac2958e75d0d237b90f0a7badca5ea565b891b94bd4ad5ef779c9479a0a3ccb77b866a3c5cc4410b377bbcc29b373c9ee66ade06c3)
(br 71
(k 7 11 0x93959ca0c28324e2e414f745bacae9ca5e8618b8f745bcc50dca799630cda4bae06b7117818f71424993d274f6b92dc308f745abc3de4a1ee7b8b851e4af745a95e6c720a858e5758579ef2b22a42dd6e57987bc6ceb1d657bcca623705106f70a57bbcca7c0d16ab10f7983ad154ac6e0a3aca12ac9513ab91d65087f19a6755cde06c3)
(br 65
(k 7 12 0x3ccc31aa799fe4f9033fd8eab1e6af0a6c3daa13ed58185b95e5db55ff210ad2de067fb342b4aea7278bcd5e5b8af27c87c945b9122dd4a8b55bdc55976578ab2ec8aabdaa08d4faac45a3a2e4ab31ebaaf6086f3fcaf27d6f0509f79840daa3dd0a3dd8240cf779a7d560ad3067a66c0c60c14295aaff5d8ff3dc3ae0ad518e42c4abacde3adeec15790540d6e3cd8737)
(k 7 10 0x2944a8f35ca4c24c414cda4a2e0679adc27daa56824d5a5bb360608b5b982a516e6a91d60a7e0abb19a82b0c214cd4f92a25ef31829fc14609e6f79294913f829ee79c9440daa79a5516223033cd86ab)))))))))))
(br 117
(br 91
(br 131
(br 114
(br 100
(k 7 13 0x11d12f8c91b3fe420c74340d1b8e97c9892f8489ca3d1b8e9c446e7a06b23e969ed4d410bd519672f8a8518b397d742ecf632266421335308fa99ccb309d3796a4bc7f4ca8e3b3710f1672f398284d64dd4ca8a7b1d4bd0245d2f27a97c751f25)
(br 90
(k 7 9 0x92cbca293746e7a4eca5cbe4b092ca494f60de57cf67613b5d26e2287923cbb3da088f2a67328c5195339a765f1911b9e9ee27ea9c94a2aa67ba9e3224b533de1e13c4994e812329d126494a71c49e8fa589791e7328e6f1d)
(k 7 11 0x23e0290d350d2831d29639a7449490d36a62768254c933dca9a064c5274b8ea9c29cf728298a4b4b8ea6c7b95340d213de3a2aa92d4d03125a9a06739793d28c4994717166575724dd5a1ccae98cb34ecbd1d8ca5c1ac7f46546534519168228c4f54f173d90f15a4ec665e2a725081a5a9c53a4a979ef0f27a1bd4b4bce613a6f264a751cde3aa1)))
(br 94
(k 7 10 0x2267ba6c53824b532e696530b9a08658ea9d26791229e838ab64222c54cf2f30e21c62e918a898c5e1af104ec4c4ecde120e24250aa31024490942a6e2a1bc4d9949d16d5752717051cdd0142c263a25ca31471b0af4da064ac9)
(br 134
(k 7 9 0x256c34749da2e4594e21261cdca78ec6424a99a45aa30d250df219593f0a39bebb212b62846f928a5d0d4f518ec1415e9f987254891756bc40f2a74963a038a64a73cc76422648ea9cc36680ef5153c746aa3a9330e0b0f)
(br 89
(k 7 13 0xad2131d15a8ec4c56c94b9404297413fa2e0ff270b246525476964f24acd9f87507f13b559bc76422451d165214b86ad74cd1826a93b1d15d5c93b01116475824053b2b37c1419a7f8b8a730c61c15259f91945466a7f257981b51e25cff2556bc49b8e225e4a4f525109aec752222a90d3425d3797c75321ee8f26e5763a3c521929fd5ac9)
(br 129
(k 7 9 0x1e656bc490a32d50da5a9174a445a76ad08f57cf2f38c879c652178cf4244f38c8f35a86d6483689b66853a04619b69a790b597a2e1f150911aa452526a9644e626818c92f4843fa52485134ea059208b9799a909c45a8792d517130818999a90a9e1f1d)
(k 7 11 0x6a86550519a997222b4d22653c74f30f2366a89d5cc141b49d8795af122a29c8f27489972978c86ac75395845925c5c9aa6f8282732566a444959af31133ce4aad7884b8c325c61a15431d186232c324e3a7507b24e0a78a44272a5c756a1873d8c8cd30de2f327a4f63a4744e92f3d61b250317))))))
(br 137
(br 135
(br 94
(k 6 8 0x2a67d1ee788a7d4d928b0aba09922b65a86c2410aab849ef2522a2149d0ca3895a8b558499254b5174f4acf2a7)
(br 124
(k 7 13 0x992848725c06d206a660ad67279a4c8e9354e95a294c28b22a5d95a1329321a5aaed024245acac25d328491d5aab4c610d4c9c52116a7892e9d132ad45a3c2d63a424992048bb48790694e90a3c97936ad44cc341953218d6b1d11715a99391f4cd079195325ac74c29b0bb8e90da7878d0d394da5643456aac79056a731da9ad516a7)
(k 7 9 0x14e8dc74d525a92a528d8796ac24f105350936545014c8d51e35323aa9a6d2b538568ad53aac42a2a7925c92a62f145c342a647d75164bc9aa3b5323d6a1199ad4ca19539cc748e9394a48ca7335a9a2d4f03)))
(br 151
(br 124
(k 6 9 0x5d87322d1b56aac3f856a85ab232124f4ad55846d331d2133d5089b23a6b5acdc809498e91d5589d6a8b32249b0ff2b0678aa129ccf66f0509b334bd1433d5d82ae7e45c955af1)
(k 7 14 0xf12ec78a2d0903fcdd294893a56956264ad648ad2a71909d8c93556aac56b26022ac972744d54955c6c149574fa4c93ca8aba9c9be8e0b27d4244493a6f3fcdc1bd365592b4eb560ab30ad96856cb48b55846d0a9b2b49d6489d15b2d12d56aac4e89aa153625d5ac984af4476520bd2b66a284b59ec266e05f23d565dcf4959362d5099ecde0a1165acf5e303))
(br 123
(k 7 14 0x123191726a8465235688f8eaac1575347b26428b23a8c88f6484e52546eca4243ccad4e51653c66a64fc92a734fa0cd4479394967f1d55acc08996bcc2b47196c0429e7f1d5591d64af46a822d4f3d0ad53cfc4f5e74155847bcd1b2371d0ad55c956af9)
(br 139
(k 7 10 0x9d379e250b5478bcc434d5848f11ec2756645b560a26ea12d492bc44de73057cd3c8e992918d52f88ca9cde2d45c8a16ac1444a3256bc64a4644dd42f9165329726ac1482bc67213d9bbe456bc5e73f10592a7221af134919414f38e84e943053c5aa16a78ab47889736aec78bcdf28f)
(k 7 10 0x2ed2b3c50127a9a9393560b030b59f89d24c97a789d0de49a845aab4be2d4bb1257896a4953d55bcd1e27b3925659066c1673010935a9e255bcc928b529e4624b0d3560abb40be4788f940c92cfcbe4fc9d3c54ebd24a6a8489e6a77899221c4c97c324f33ca3c3cd4e7f5592554d4115af94b93f4b47cc944eb5424af17cbccdeb3)))))
(br 134
(br 135
(k 7 12 0xcd1424d54d4cc142435340d3219a8112e508ca6d61884a4a9340d21334819870595890c24335058e8771cc637ca648e8d54760a8b12e50b0e868f1722e60a1e5210f2cd09a40cef054c9218484163b4348c9099b5392a6c7897a7294340ce52071d1254da57533c90350ca1bc4536a6137438e9e64248c4d9764ace74323b031728b246476062649d23a9123a4956bb29e68677828558993cd0d9aa7)
(br 127
(k 6 9 0x1376a90123cab0e535a8687090a1a992b257237ca643b92b39448d7648cee72d34d5509013943360272d0d56a7)
(br 139
(k 6 8 0x8cacc518c3478d553a848d95e4ccde30d1e47447cac48902bb53837caca5aa24b92537c7567050bb2b54e2b566f1)
(k 7 11 0x105105298f9286818ef054c81766d82a8472a5d868f1e22460a2ac4767e12f1d47c15320e547a5d8623a809ca9729a9d1013e51d82a64deb30a1a750e2759a395013c9231470327a9593f91be5422569918691050e02794c84c96c512464fd866f489dc2c8ab1e481a873f3383799d3a4893f23d7681828b09e53f27e7cab5e2a7))))
(br 128
(br 89
(k 6 8 0xa30ad27556cd09d7c864a3c6f9591d9fc1446d5647592828a0c9d2b57c649573f8cbdc4da569b8de26cad15a4ec652e2569911e4bab5922649d13a9b1921c65a46e82ad15a4ec65572f)
(br 149
(k 7 12 0x1bcbd1caff26e48df2424ad72847ab4465039aa74276469bc756a2049b9dc215364753abd648bb09d5a8f28b26a16b357c8c372a3c9b87cbc29c87a6c7c9028f5ab343952d5a9928c8a79182d4c7530f3231fe394b991a6c538f9479ce1ef71424d83cc551d3366e50cc3478cd49d3b05)
(br 83
(k 5 7 0x17aa33342acee4ec145e9caf713748cee7297aff092a3343729238299b0f)
(k 7 11 0x13726ecd23649e0a24f054d61e19a65143828b5669dc3e9254756aad9bbe443dee1ccc340c2ae2a8c89d116318e6ad87d0e5ee52328da460f791b94bd7f84751591be454e5a5588ac8d92bd9787baf4e50e57ba0a2d59af98788dc3d230a9c8e5e46d0f7baf446deee5a7892a2a4563b2f051cbcfa4ec1487902cd05dc8c64a8c928c984d4e5ebd39497c0e6e9b))))
(br 89
(k 7 11 0x25c55a4a9bcbc1873d336763365229e3a47456b562f032568d91d608534df2b4e92b52cd530c4ec74c99f8b90919b9733913ad58b88dd246a957251469ecdc3ea56b997c144b9563249d46cab2e60af7)
(br 114
(k 6 9 0x1862863a1659bab71d3ca9c23e5e47447cbe4a4bc9b0e6799868f9b92111f1753c244de7a51c0c54c318e72fa18f34d850c739ad4cc34754ef7)
(k 7 11 0x42417297a193653bdc1565295a8f26e4a26cf75c8f153c3c618c33cc7fa0a7ba04425334e60a779590f1fe7b8d54760a8153c5c7f909105336925ccac349aa61cdd1e3343c93784bfd3609d8e94d82a2f3f15a48866ab43ca469a4f5e6ff23a287354759b0f21e8b23a08b799767a1749d909392ed1d82a054f03)))))))
(br 87
(br 131
(br 120
(br 134
(k 5 8 0x9585392ced0b15a5988726e8d2566f5189114b3d88f46cacad49c5c4dc416766f95a1e28e8ec3)
(k 7 11 0x92bcc1c51a6aa4c0ea24cc387a3485926ad45c84798489e68b1264c5e6958a92b26e37ce60a4e95b170a506acad262045a8de95799873d2e8d51aa93242c33cd3a4844991743c955ab30c397a7a126619d4ad5347f92661d553d908910f62448d51d343cd2a5d14e40861cdd22d512f798f353897a6f618b9c62abd))
(br 75
(k 7 13 0x10da99aa8721a5e8389732f729ec0bd929170b3fe423fc8c93382c2e1a10b928439fe6b84d4dca4ce2e63035505a3a2e4220a8b869217285395b190a7058ba4c8b88eb54de4752f42cad3550e0e31d0e30b35526b312584884cdc40b244092b194162e0956aaa70f326424650f13b37c161ac3)
(br 138
(k 7 11 0x4348690247b948b861cde1a235caa112661a4211b3911a11a713567a9111e245aa14f3940c762f051474989cc146192611a9551cdc599034b8bad424236a3c4951e38a056626c92a3c2cd1e51cdc9b884a8ce2ff728a32057ac90e57988d14f533cc8f17ad54984ac85870f)
(br 165
(k 7 11 0x18c93122798a749c5c6a83ce2e86917485fe8d5191721b0f24a909479589ca362f0512595ad5269509d5187f8dea343c45d2719468519bc409fe7b146870694a8b92792547502935a93d12f47a6f1911a4ec849bc744751f2564b943551d4989ec249bc752564af4438499d44e9aa3551d868f4de10319103251031d102875a88110b45e6e80a3a574e592a3d92b3)
(br 156
(k 6 10 0x23ac9046a4cc97288123642484b937c642d65e2f4236328eb96163244690e37a8c23b3d5aa4e2e1665ec7587371218ec3c6189bb246f5988d90818c9330e7a8e89346cdc5c9be2f05)
(k 7 14 0x32490a7e2e65e2e6671906321c6f5190b598254df0532440ad5273704092b458ba1a72840acc8c966e55a851921435866f8288ea4ab30a38ea4abd0639bb959228c255aac31418b86a9d6421174bcf6619e68112aff8c86a91ec387a34465fe3fd1e1671940ad421290a1f2510b5998737479217fb26ba61))))))
(br 143
(br 121
(k 7 10 0x1170ab11a53bc62af90b3338c93c43c5f32326a7caacee1e2599be2f2f1e27f901598ff728ad26aab2028ac8d0f15a9ebc5f28713d8c90126b0f22ea6a7b199c87129b1926b0f8a86aa74bd24a7fcf5e2950954068a0d57cc3c468ab5ec0672f7)
(br 106
(k 7 13 0x4351a4b8bd255570929c4d957330ab26cf209b84af42b4f64dbe5ee14cab4ac8c84895c257a10e3fd234ac261a1e2ff0eeab12a7bc8df2274812f4b9232275f33d2322f5e3212322f51a3c51990a7a872468c8bd0c28d78a543e646f78ba0c4aca71dd7a43caa9dc87cad194a9177b843cf29512e9d2563b9390f3159ea85f2c314a1863790f094b91742de2b3)
(br 96
(k 5 8 0x43a0c4590642d66b510d45cff99917418e527af92965dc36468d09188741a35f2ab)
(k 7 12 0x1158498c7f9ee4250e830b543acc86a72434f98ab0c97a1614a64a7b1741864c2c7ca5e85a1d660e54066e96a1e814d43e5425aa1e5d32587250973d9661f317117418f159c2cff9094b28a9745d230e53d8f941bfdee202652eca1bc48f07b2ec38bc646a717a24af17c9233fdca23cf14962e831925a90d4b84596b0b78acd0ead))))
(br 134
(br 127
(k 6 8 0x4690f0911aa72ae95846c268653b0420a6720e6e11f2b8b9371064692f438484ac64256335b0c25dcac3d87741d0d4ed5)
(k 7 10 0xd521c4d9aa494a1cd51eab09591ed546e1211f539288292ad553a4c9285dcac4092a8f0974aa9daac321e4f54b46823ca749cae0a14691a84a595a51d2b2b546f112b518bb4750f2b32b47c164a1675723d3d08f87a544693750a8ca8aae2cd2bb0c15aa4144ad4315041a8e56187354789128cad59bc63717))
(br 128
(k 7 9 0x2ac8724c7284d52b054be56c31373e4e543ab42f48dcad4614ebd79825f0929e5abd246e556bfc5984957b1b0bd8d8bd91ce54626cf9236b312d8d8c92363211e27a063b2b7994b25d2324659a1c3e51e8dbcc72bfd5af7)
(br 89
(k 6 8 0xd525e4b51d53e96f30c956982798a56ac248e94647582275ab050878b8a514656b261620ca529242d06c979986f7)
(br 114
(k 6 7 0x9745c4ea8c8ba5ead08347a162754e21ca787bcc5698250d4b798a324640a6c469433cd0264a3e16f7)
(k 7 10 0x1e660a9a6a96a3554eff1fe79bdc92982569aa2b453b55e2858a77f841b0430cab23672a32162354656a2def211aa5187f92a8328c9ca4c4ab0d1e28c799aa95272609ab050f679bdc20d4a649051e6f74095d4aa3c9795d4e5ee146235835d829de56304ad3547bbcc5198243daa235e69511d60841bfc1549d41c15aa43c618f6f779a054f17)))))))
(br 89
(br 123
(br 85
(br 71
(k 7 10 0x8dc042b5f246d398ec4c4651b1f24d4818e899a0c7e022135319a6905d449334115a66be42d55d335031d89bcc8e8b50a52067256a2e322964b0b04a9728b26a8e9ca56c94cd8c91f0f236896cd63f6d14a4cd06032f)
(k 6 9 0x45c4de660a1c6089ba1d5a2b41c55a8711956a6e7780cbc5698232456c065e2728b14152535809417ca1de71f11b8992f92852cbe124258223a8ca9c52c94528a74e95b0114a89c25e67f))
(br 100
(k 6 10 0x810ad80890cde0f2f096cbd1d4c95a405e71f2128b98642501799fc56a0e9711952d6a52e1215a97c662e15b192424860a8ec1e1622c7d2d44596aad12d898ad8cc24a086d0d2ad9ac05e68f)
(k 7 11 0xc68f0a547c2c4794af330c85828cad2665f372050e4050761a5c14a8f8584892a53b0441a3d0112f074389961c1442c52e4a2133752e6a2065a505370974b8ebcd1e495076191f15a475326513229de681079cdc799258584397d2cba12b134648e8617cc7d170613366f2f9a88ca3a7c99af340a3d0eb5)))
(br 131
(br 75
(k 7 10 0x3242f67212f82a663a1f4bd50484aa31d649bc4c878c7c8f4085e9e44747547b959247490a1a990f2c908f64b94df0b1aa22ce5858d5193093f838c74d528a909258690d72c2e3e1cc64ca4459328123a56b5464c24e597a1ca089d8e89d396166a87d4251d11d84ab4d53fa4c2c947326124352123ad5378c98f88f9748123a809bc8483ec96424ab251ec3)
(br 83
(k 6 9 0x9330c0fe4e8f4cd8b89d619bc1272b126918b89d245864f49d2f48aa4a7913a6f79bc44784751ee5798792046091e7d0e53c91e40c7526b5)
(br 100
(k 6 10 0x829344c9745aa044dd139ea0a6d07f4bcc39b90b26f2f92c84929174652145448c96ba4bcc3a6892a12f30d3174bc1ce6e37b0e7a952c29b909455e647616e5)
(k 7 10 0x85a1cc31829304de1b0b3999a6f2826a866ce4912b62e244ad858931a4495274142c4e94a4092ad5798799bd86f1072c2d0e6192f1cb0b089b963a9925e829014ad2ac33789b85ba5c7479a0266a550223a794f43697280c14204e58ec4c3e8ba3cce536a5526b5))))
(k 7 11 0x4c9bd1912a519f210ea31768e92d958cd476328f82c94424f95a88f21c869be0ac1232788479464353217689a649db59be0ad51f27893d474479ab098cbcc619321f2ab608970a52549d7caac8b93af16a8b51199a89ec4c4f62739455f24648ca5606ab13d2f444e7a9d7cbc5e71f)))
(br 97
(br 83
(br 131
(k 7 10 0x9099b19242f127e234918c9e282c3486a2e45cf74863245cf378886a3b2187a048a89e9be5627e6f4ae1a8b886a2e9109ed34de8bbce324844b91a9dc361e12e48a3cd543437a760a951ee21d3a204f74b84989333c84f24acf343de2bd)
(k 7 12 0x4fce5819ef19095829197b90d21aa121a4a90d3baac7ca3e3e1563ca544b8f255b949090e4850227e2ac971e6a70545d2a8f87c944650501bcfe42d3d2b4652b0f86846a32951422561ef90f987bde3ed523211e818b90309d455f281aac06fa6a56067bc663e23a2549d9abe5032064d52a2742ea54274ba4dd0af772c661ef3))
(k 7 12 0x157253687933502217194a9351cb1943686206d58fa3c7c8f37284bad4ab11b4c8f9508d540556778fbdc21a81c3c2063a648813265228c4ea129581ad48787951af52e40c82a1e9543421f054aa744991541521434dea3115273056483353d8e9e247632811154152ac98b88b1379e9b480a5480887bcd018aa3a8181ad51f07))
(br 83
(br 127
(k 5 7 0x12b8295340e32812321ac872b695c161a21ca35eb544662e7297af3)
(k 7 11 0x6a846c34f943889a04bd3dc8c355233b843c05093557a57cf110e66c8df2246c181aac1e3151e2871e3137c86f48d371f2f181bcc2b50e54d233e5030f960a0421d5abd558f908d89af5e70f1e23e51951886c3c4351940c1582021d1f1340c1423e0a7893f30646f99292328c879e221d1913f37c4e0a810814b9094691378af5aa3c4f921c235ca40c644dd1a408f15ec4de717))
(k 6 9 0xad354205322071f6a9e4979aa7c855d0d2f3557b090ad4da3e4649b05d528f240d371f6a851c343561a9b2ce2b62e304d53cd371f438f31033e879ab62e3cd6a6d1826a88bc650179a051eff))))))
(br 121
(br 99
(br 131
(br 120
(br 146
(k 6 9 0x14a12a7b15ed513d57be5265d1164f88b5b8f714a95599b41ed4a4f83d9bd4e13f4987f3dd4a5b14a5189eb552a6f599f42cc378ce8b9ed4a2448ba7d6ecd)
(k 7 10 0x11904aa2c7ba9d1a14f195e851885a949559c5c4aa2d9b451464a42349551cccde17aa32ccfa2671116657c8d161f26f116254de3caf44654b4ad4614617ce32345953444948f3233da354f3d27617a9f12a89a4c2766f4aace7e0859bd269522e53a8d5e1ac3e91a2357aa30af2e94a2bc6f5e89ec44579c51a952821f48d1c45d14ad5aec4d1715))
(br 80
(k 7 12 0x52c9e9ac7ca3b130f24552a274a6b912a358f2a715b464de3fd235390b474a7499320de6b5ba8c4693314f3922715409264255d05d9ece4a6a7a2346d176bb155286ac7457d2d3342457ce64607ca9e5e4ad3444d2f424f54652553d74294da504ba12695a6c542049353c761e8b)
(br 70
(k 7 11 0x11d5ca2c4582ba66c26b67b2fabc898a2c243ec76b6a30f2578424df2b51888cf47b85917cf31d3d9454447cabb1d4248545a9c898a7a5898b94f50f75c94f1d22624ca50e2a74ac55170f11622cb94f8932ba44e2a8b5282f9727b0c11752a8b578379168ba54919fe7d27685a3c8893b7f8e5575826b518a3296395039d9ac207232fa9615e7fd2ca5b95039d9ec10b5d919138788897ca5a5a2d4f19)
(k 5 8 0x4951d1ea29e3b3b23292899494b92bca78ed2c8e8a529cc20f92971d49a9d0a8b))))
(br 137
(br 85
(br 83
(k 7 12 0xa4c643049d6acf44c91b2d1821eb5d938c19688d848414e5093d5f33711a45840a745994a7c9e43dd277ca14de4b4204a57bddc5994a275f26f51cff4f11a428bb13d021f28537885254e64647c8ca7a8a18cde52b12d4c8e54e904fe304276328a9e296a95172f2327888d8a89d2642fa365aff12d494f24288537906294c1454f94985e97946c544e91aa50814eb06320f2a53e44eb05eb0f)
(br 47
(k 7 11 0x13d12d448d52349ebe6133711b4b5321f246b34bb8488d26ad51829ad0435612928bb1fd32f993d3c45446cb532ff12a469094e88722cb611b1529445b06320f99ac246a9824cd048ea6a72c951226aa0a2deb0f11196a822048d13a4d52d8494192a1c309327f0fe5da2e9e4b55d246968f9aea65254267a44445c74968d58ed049e9272ee6a8a8a345488aee5b0923a8a97aa0c95133f)
(br 89
(k 6 9 0x224950895292a1fd3b090da24c895289ec94cd4a8354719399b094e9bc29495a7a951e2899f8276725762b1919a4ed052d97a2c0f94ecf49fa2b1d2569ed743ccb4de99)
(br 65
(k 6 11 0x1150d28909d939eef91099b8c13d45093a458f9305325511a448c12253269a79fc8a847535bca4df2608a0917153063221c4d52d1ce124c93c22c9d8ea5a6f4489d22deb0f132ff)
(k 7 9 0xbd42be4429aa890f91b54243d3f4a93f2547f2049ea1d4a0df4f4bc96a833f0e58ec3d132510e508871827f4e8a54a92d25b2b1f24454a60cf44bd4b194692f25e9fd041fc6f4be7b3743c87a5e1fc6f454bb9fcb51309)))))
(br 120
(k 7 11 0x4b53d229f2b724abb1728b1fe12da797e464952d4493d7c83ecb48b8aa8c0ba6ad75161771715d9fa5ea7a2e5a4bcd508ba7be64aa51254f4933552a257250fe23e166acb54ab30fa1aa7d498205ab2d5285dbe49888b52cb445c551a3e422e4652cb445c557aa7)
(br 80
(k 7 11 0x28c8322a8f21e8a90f23d4a8b1461ff2b087a24f94cc6d06114275123686d8ad0444a2b1d3e4d6b70529bd0f4588d3f8992124b51d335327f22cbe43c5063a36cfc8ccc42361f151eaf947aec28c7322c46aee4624c5da64958e22049cb95ea8d8a8bb4dc2ec8ba788d7ac3df22349192f96a1e8b25a46aed4aa7)
(br 135
(k 6 9 0x609f244a0c4750645a744590924c8f22d1aa508c97506182474f93ca4c8c9ea8d3585e94a790a58c9ea8d4587ca64a525a8c8f97aa3576a7)
(k 7 13 0x5062a355668f03ebdc8b2eaba499aa0d549acd3a10a37adc93a2abd5189324e8aaf54f4f0b72f54653bfc1fea3418ff24ca31fe499472b1153fa5e8b25a444f99e8fe45aed4e22c4994f4bc5f4591ea514a22c5722e4b2f4be9791522abd478aec548317dfea307ba2cbb918ff8a8aea5a8aa2c454cebb52a9e328d)))))
(br 140
(br 89
(k 7 10 0xa727440d3b3d10e5ba8c9288f3e94b46d0e29f036aa5445d1b5791e5bbdc9ea5a4f60645e162948b9ec52c2deef129e11245cbd3d57449cf74be4a25e7bd745fa79b54a15d978819be9e6d4a884c9c84a067bd3c93cbd3aab)
(br 83
(br 96
(k 5 6 0x10a8b1264fa0c25e7bc750a25e3fd4f7ba053aab)
(br 82
(k 7 10 0xf75d0f2458f63fc2e9ab0f55d344588d09d7f9ecf34b0ba0814e9ec84a2c939fe3fcf2bb4690349cff55cf4468f22128d1e4f6284338816aa34795d89e97a952ba96a349d55cbc3c9424693713a46cac2765e46975560f23fd2d46914ada869188d1e6574d274f6f7)
(k 7 11 0xf2bd2227f9168d2ac08346a8c9628d7611af755846a2cbb0d54aaacbf2314d7f846a2c43cff2e90aab4a8a1106bd1fe8d518a11fe8d11a40aac23576235565197c541eebd408f74285e8ff3dc79a6aad2a24653e224b5fe450f257a5e40dee4acaf4b4f71e5ff4d3d51a4d493c4452e22429aaff1ee7f9793fe4e3fe074d1023cc8d3a7b)))
(br 71
(k 7 11 0x9f1eeaf028d77372e69e42c50c3e4a45c8bc0c4dd77090a15dc3eb6890b78789f43c8ba789a85bd0ebb0fa0895a8c5c96ef78bcc4978832355e1746f25f0922d422f5471510f3de4a2f52d8b8651ef2b4587b8ba3de568b50895c5c30c251aa5)
(br 65
(k 7 11 0x274af27c4f95e9509d84bfc2229f9385d13a609bc4d53a951e69e5787b22450a54797fd2c04ba38c137aac37ade9e4f89f234b75794d7fbdc2f45e9bc44a7d461bc9f0fa0fb313793ea35b88d142919126f0e691c255616e9f0de1bd3ea313e475413788d84aad8337)
(k 6 8 0x8092b4f2bc157455752aff046abc9cabaa5458a55191546c8aabb0955cbc28c449824954aaba78ab7f88b1bc22d1a7b09a4aa0292aad5ef7)))))
(br 122
(k 6 8 0x4ac28e2aa7081a0cbb8b82ed4a7cc5d4f3713a2174195a6e2cd1640d2f25f1553aac5587911d8bcdd2f479374c455cbd4f0f)
(k 7 10 0x2468b2ee9ea711d335764194e1331b42cbb3bcdc8a85babc579dca79192d52cac2f88d97c81abb2319af9a7899328ff045c56c32f24688a3b370f71f32f8ea2a12f8e9e44ea56474f53846d273cd052d24e43cbc939ee13acd9f92d26493a765e77599254545a54e9f8af4fdef1d14e368cd29d4a24e7959cdc3de461ec6d3c8af3367e49d67410a71331d3c89d264295324f1cdee2743c902a566cb656ab)))))
(br 91
(br 137
(br 124
(br 135
(k 7 10 0x2ec94a6c3c51b359762ec674d84e99a56cd45ac75573f1298a828672818e879284b5136cd2745d95647c732ed366d9ad4c2d44495b3526af58d84e9e28d99c47ea6734d98c4e5298a854d6b394c44eca63a16a8d9571d10a5a956ad2766a8b)
(k 7 15 0xbb49c4ae4e1fe37371273dd1e0fe8fa582b577279491f455250fe3dd1f4b8d89ac9c9aa3b1b9bad49f859917418d84e95b3515b2506d274852b4992d4a79acdc5993d9fc8c7a847aeece1fd665ed064e11647cd422e6a9ea3e9fc8c22d3a2659a9294b9ed05eeab14656c9b2adee5d84e95af74fd168a8f706350cf49fa369388b7bab64af1))
(br 94
(br 85
(k 6 9 0x8923a8aa14274fe878a52cdee5da9c0f353878b34fdef25115a98225ee7f598bb1e4850349ac5f449fe7f090892948e925aca021947196acdee25a4fe3a54e2a892961e8b)
(k 7 9 0x3fc3f947272ca7fc6c0a5a9a2d4e54c233538aa2d070f13f9a9fe2ec4266b1b3fcd22ec8a9669fc6e8225a8abfc45c3c5188ac3d364593c3993f45516454a75da3ea6c914e3dd3f4584fdee8b5043f9461a519459771796a2af1))
(k 7 13 0x61bdc61a3abb1ee3056a4fd9241c56cfc98a7e5693f4494b2d78a2c2367f172a3938a7c6c8f7b82968f7ba368b25aa36484b54145c6c4e84ed942b61253d4c4ed04ff27099274ce14a0d3354ec244d53aa73f8ad57456c948ccf44d53fb2a824fc8cd7539a9cb4276722649d2b6bb1d2821e48196b3516f755896c5c3f9071a4ab45cfc504c313a2b51945c5e5a20c22e7eab92bdde2b3)))
(br 123
(br 131
(k 6 10 0x3e45391d49536e511d8191d7c91d72a848e891c45191031d818a2c75257c84392547a6c53a4a8b72ad45e91972b240a78cc0c29e32bd3e67a1fc1419fa469b28a8bb7be64af1)
(br 143
(br 85
(k 6 8 0x4051d14a215364954147af44d6028e91da790192a82b309b99856a2c9f8a745c761e4d52550602f9)
(k 7 12 0x3c51940c5093e60b9478a82f98d8819ca4fc6427d4b01246f995a0c30e36649e2b31f264881cfc89294f978878af4e53e61e13d78be54e1e29f22e81a244fa948793d78be50630c80a06c910ef159a2c818bd3949abe61e464e521ef940d423943063b03236f95a9412cc0da6696cb39aa7d0326a92be5e29b))
(k 7 10 0x9f29443d1252a2c48d7a305ca81a6c2f6462f48b27d4a156e527d82a713e23c9f8189b156a713e830a6a7d0627d4f2d7fcac93a3605b78836bc506494a755d3cfe16c8b1278488316cf18bd3d1e05c9f546834facc136bd9192d27d4a11d4dc8df223c47b241e51e3faad6701)))
(br 102
(k 7 11 0x9f4542949fa4ab31771778c450f23a78c0c2662a1368ec0c5850626537155a9414f5e22ec2ab414c84c8ed1eab15e19e36832828e8838aa6e1ef911f7c84ec9d664548a84d903378ebe56b011f226c4da7c496968b5a822e530345c9ebe427e246968b8bc95e307)
(br 81
(br 131
(k 7 11 0x9b0e64ac9198d3af91234653a24e3ae51034e84e9ad3e4747d275f24747d222ff05f1f4718880d74b2fcfe3a14b2f9a4798ca75cab51663fc91869888698ca75ca212852324667a9d5eb24495f22329d13345c557af1)
(k 7 9 0x7ca7c29632bd04ec657aa71928c941285f21f4b54f8c914b195ecac524bd8d89f5c8449331b649e2b30b37a86092b7ca9cb34e89f2bca15c8a713ab378c5c14f195e8bd3d44f87d0f2a75ec666e16a8bbd420d3e5ec6656ff))
(br 158
(br 131
(k 6 8 0x78be427e9691b949587cbc5667f26e0e25ca4cb623ef123b2304f8ccdd37031e25a9864dabc2748fa58e59294e494bd40c29e4692be5e28b)
(k 7 11 0xaba4acc53983030afa5a1281931182a75dc5c8b9170795da9d7a4dc5ea9e06ff15681829dcb157f846cfe4587ca9d766b8bbd42d57646d66455ca0daab7c855976bd39415eab1564dbc62af904da0c55936a78c9e23043ec8e3a2ad3709d53bc5f261c0cf31f))
(br 165
(k 7 12 0x4748b0c187b94b315e7f8e514abd40e6e0db033943fd0f4dd564eaf51e0c187b947fa1ebd1fe43d17035392740d667918645841c3c87a9dca45c2ad3747c3df259bd43c51622d662bc2064a8b72892916b53c5f221ee5078abe4af90b98195e40e1f1d11e3facc3c64a1cb0f53899af498c3d2514d4957b1914f1d5ca2cf307)
(k 6 9 0x2ec3c63e83a2c83916c31569391f8dacc5da2a8da0ee51234dcf18b8495355a89d55c05158fa0ef9)))))))
(br 97
(br 123
(br 131
(k 6 9 0x24af111626e1e78af4889e224e9bd3481446322333753c0c8e91d87827e6f1d4956a14e5793e2bca737c95e2f9)
(br 137
(k 7 9 0x17222226e4b3f55b942766a929414748123e87cd556f9032a649b5a9e222d56b30f113a3c536f95a84dcfc44b949e906448814dbe5561114ead427f119e936f108c97466c453aab599fc7284ebc43faad661370f26aab3c5f2a7)
(br 143
(k 7 10 0x394bd44c3c21455c0d1229cf71915681881aacc998c045596a27eab5ea2e20c53c3cc92d5cb1104dc05115a88113d4a9331b6491d099a4a0622c7f2743f9e66b010fe2767266c4556b30538ff3513a49535a0c0556203355a84d88155c744fa76a19aa5594e14e854dcd61ef9)
(k 7 10 0x27c5e9ca1133781a6c818c97293645c55c0cf6a708bd3cfe2755e2ae5e26e7f4bc55a7cce15e9508357a74bab320645d039884d89b8ecddf246c9ba6c3f91b4951d4d65eab3242e85d9b84eaad3e26a9d5789d324ab97c656701))))
(br 131
(br 87
(k 5 6 0x8f0de950b68bc64c917a564cd2d8bd3e4def11170f)
(k 7 11 0x1bc44d2537bc45a992a313d5a9f23e4bd51c9c4456a2e53717aa327a958c89b93788cf5e30312a7c97b0f14681a1e50845af48733488a8de227a9506147b344f6067cdf42066b22e5e40e7a4953743d9a81095519379e81ac671ce573743d9b115aa7c1099eb252a3c5f24244eb25171e2bd13a78be5464f4c93c42844dc667b37818274674dc0e1ea7))
(br 87
(k 7 10 0xa722ae504ac46972b14e4aa22b304a99b159585acadf212a4792b4ead4c959c045989d64847966b511ac97a841cc478a4e1744e94e7925696b38cc5c44a2a7a9153e54f0f059c065e1c5173946496ab321ef94386ac051511246d2759a2b191ca3e5ab0f4a880cb42248f7cc3d9b1f)
(k 7 11 0x78cc51516ab3066aed427883d51f1519af9206b35aa04989065988cacd6a78c444392a21c95449438a9354ddea2ac9b22a136ab9a8ab136b57cb363f0f0c93c459d2c46697033f87b4ad151e2f95187ac54f95d8324f65592b454f939c9c8c83da75922327955c0c8183cc0c3caf4e5988bd45d03192e58a9f2bb8f84453a952262ecf2bd2964d956e51762f4e53d6960fee589c542744d9fcbb89be61ea7))))
(br 83
(br 137
(k 7 11 0x1aa78c8cc125a78a949ea3a789119692d5298281046cf51778860c7456898b551a8b87be4649fe3e62ee5096a343e51e454f946c3c9e088cb6467ca362e3c478c7c9894a14b532362a7cc3d16bd149394fa4093d11f2d1eb1f649e2b3)
(br 143
(k 6 11 0x13525b173e44dd238b9ca3c5f239446af43da3a08fa6c64f11fe4dc8d1b0315678be4f33d1ca2ccbd808ab22b230bd8abc5f248c8a97a8e8f19e9e6072f)
(k 7 13 0x3c451cb69e5794b48d0e938a53048f356124f6071722e5e860c5c3562a52af65f0f25e51a7a8184dcce8d21d3e2344086746cf446a8c2a74d4690a795ebfc23291a2abd7f95f46411664d3e2b4b1aa7fc8c2f54a59cde2f01055992e57f9194b55f0b35182bd1af99ec8c599cb4b1ca4f607378ba1ef5)))
(br 87
(k 6 11 0xe5101a59e28c8f587c5c9b1012031764acc1572545df21bc55871495e23e6163e602770f1324b337c5e5e19278c5ce508d558ad78be48f0a564acd0e2cc8795678be4294f923c1954ab378c5d9b1f)
(k 7 11 0x43c643c4b55199a2d50f370b53c51e1153e56a8f1113e51ef166c7c668de335014f4495113ec64f55aacc26cf547d0e24a7726c4da64a690e9ba3d9b0f05f89936136649564a5115ac4dca2333716a8747d3e1373cc64f522a8c896a7a8aa862e8108bbd442513199b8b545c8ab363e9f09e9b66e2d63e08d9fa5b1145626e5096c666e84889ab4a38baf51eff))))))
(br 123
(br 97
(br 131
(br 129
(k 7 9 0x1190f645936b5122f109d3db2447632235010de9191833622917891d64a9c4642de22f1489016a880c8d217a8a723e810e247d4e406334510a2053623e7991ae45c97ad58ea5c90a368893d13a409731d8c8a3a5f214646a92109b9bcbe7b117888dc75929f)
(br 124
(k 6 10 0x1011252be8b1d27a09f9da9c80c8e3aa124a5143795e4fcde3ab51390af25dab258093b46e3a1aa6f15f8dadd3f05142378ea2b685c851b0fb254fbc446d2148e0a2a73b46e3b0f)
(k 7 13 0x25d131114651d4bc2c5391d579392a6858c89f29c9b878d528e89a1719029cf7234ee3b534b89f4f44fc65e2bd0a7468de42d2e16a5b9663555f5d2f4ea29c45abc5e83d9e459d565e2049d3555e9712e3549d2e51705172428b94b8af59ad63a21c46d7a9b1322e53a15ed54a85bbc51b12e5bae5368b8784ea9c4c92ab3648b53249786b45936f106f459370511d64c6c6486f3260a78c2d3f21)))
(br 137
(br 91
(k 6 8 0x29c5092e7b0f120c78a6e428b11b8c9922233d78c0c8e8839e93a4750f8d9aa4f5e2f904dae52e46d922744fe221fe5a92a45e2b3)
(br 106
(k 5 7 0xab156bd156f91460894daf49e9064dbe5567f12a21f235e84eaacf143df2a7)
(br 136
(k 7 12 0x3da75cab517aa30bd3967eab1562d532b30f12f966474e519c7b28cb30c919d3a7897e7e394b32e4ab8fa5c1be068b966474e51363da5cf113ac90ceab9f84da5cab13ac98fa9c2463da9d1a2e52e1671d26b011554eb956a2030325a80af44493ab31125988ca5a7b17aa39fb95562cc83245e27f)
(k 6 8 0x324973c429cb92ae7e6f1e23e5567f1667c9ca518bd0a74bb95723e5e3250e52f66a59935475f226b3109b5a956f92ccff1b))))
(br 143
(br 106
(k 7 10 0x11a4babc50c6c4155e246af2de2e4ed1b4f91b2849ea74b77ca0c17b233d89527c2c9067b9da9c0c29727f235e89d7c9012031b09f82a47033b89f0da415354f53af941aac244854f83f90aab202975e901415f24bc2456f051015591d5c86d5bc8e069b)
(br 91
(k 7 10 0xe512eb32325a8b3808a726e0619a4069a88a0ca7a9a04204e53d8a5a5d663e448a030312ee54da7427d4e27407d2dc74e5a5a5d6648487b9491a3a82c0d36b913e729057c887c84e540c8790382be536325671b)
(k 7 11 0x11a29cb38c841a5d6a8116a57c6c578bd3954e296b559a742549d599015eaac5c89708d5ec8c8b9cb1953864c844f919a6a7e23b3f91af5564d49ac3c2acb59a9cb1104dcd61ef98da1427c97a18971dd163d93640c7b19af98d8971923e6027712f4451b40d12405f29f5593b26c2053a7b1f2ab538b51169712e9d097b25014b9114bd034faac5a88b648c90b6b54fc6d6699)))
(br 122
(k 6 8 0x27cd521e354b74f887c6c87addca242d528e069b13e43dca26e91cbc7293eb781a9c116974e901558b527e3623b3f4bc4b9324ec8c4ec6d6eb3)
(br 128
(k 7 12 0xe53e48187b2ac354ca23b0345e9f3b4b8e52229bc0e6208d6aaf6461236acecab7ca9c3557a46d237290f16e6ac8c4dcfe4f94f5bc6df22334f236889320bd3fc8dab3781a6c6489d55841a755e2d4c92ac55a5c4d85a93b6126e369f4c84b9224ec644ba6d6eb3)
(k 7 12 0x72aacaf27e978953f84d5069d57acc56d2e40cbd3951a4a82ac6f4099c83324e54ea9c2adca4f9033953520672833aac9f5ec45362b717246bd12e558ce4893f030f64bb954e8507f819ca3c4975e8bd3945ec8c2e67e56cb953e230353a8c4f92372a0627ce55384ba7c1747d4bae41968a335e28da442449f7895b136b94ba7566b7))))))
(br 85
(br 137
(k 7 11 0x1ea265f21ad4a2749959adc4666a8e8b3458f921f1d4cc6c29d4a599354b48d41a02265ca132898ec44598a54fe763c68228cb314628ede898ea164f4bd3951d7cc94928a5282999e8a0ce50f135a09f2834e89b20caeb951a11a672de338a644c9443c2de829b33a64a78eb04202a527292a3ac11259ca02f91f26fa78a79f90923a9929c84a7691a0e3e112b70ce2a7358d96e8329e1ed5)
(br 143
(br 129
(k 6 9 0x9c9054069a9b1f28eb04a7b5420d82475ab0910a20d3aa72120ee4dd3602355018e8247599ea9b2b12fa4c760a99)
(k 7 12 0x30484a02b713914a7cc066643ccd4e4495f3014d89abe42234f428f966d4c3561f3b132ff419391330159c6c356120ee4da6466c2422481264854dc944690a2648525a9e3a25a99304d52de1e304d5222848af929ec3690a495424cadd0624a7b29a96a3a3d83cd351d4b65e9915e264e610b2f1ed36d511119a614dade0323))
(br 128
(k 6 9 0xa49337ca6c4451b9bc0c15e51a0c4bd0a4ca6e6f230979ff1b3d903528a6a3b2f15e7f906a307b4dadc398732bcee2bd062bd36d591cac26c8b2049d5b84ea3a96cbd32b3)
(k 7 11 0x3795e7f92392a8c92b0491857c8d4648d823fc919fea3112b713a46b06568324a24725429094956e13a2472f46c2426884c8cdb2560a6c9289d5b89d60acc91848e3a850ff81a7582a7083958832cd1612f27d1925f1d81b054ef5))))
(br 89
(k 7 11 0x18251c8cb7107494f645c85c1c8b87313e47014c84c8f4cd42c4894625f014cc8d0e46c8dc7d0709191c943884f1cccd9288f26d732b23633647015b91709523e998da1c4ad32b741c1424a913d911438a5092a5a8b8989b91a456ef1)
(br 81
(br 120
(k 6 7 0xa545c3fd3695c649196e4fc1c8ba6645d4a4adea2f60f0b12d8ba164952d21c418deb7a7848e7a96b55ff13)
(k 7 11 0x4ac891fe57a6c17ca757c1c7f9034f87fcac7fc4d6e445233fc48e731b1ca898ff358ff116af4d860c246f47c2c8b85f4f8a74adff0346c641bd233fd1a42d1343889a248ec1d2d1363fe261be0f235ba8427e6e95a0e18252c646083b9bd4b2b282159a0c84e61331d0de9fae891a344cd3aae9be730785841922c122ea5095a6e8d6092b52c660705))
(k 7 15 0xc15c8c1048a9de2d57f8cd4b46093b83c752507d4b43e4c142a7292c749da467cb361e832d691a124ca847c91621f2392bc56e3c44bd4f23132609aaff0832863211ac182911354a778a7c13f1914d8fc14a6bc66613d8fc1612b781843ae4233055284790960c6445c1d5e5ca342bc9f838af6abc484a4a429aa4ca86169b)))))
(br 99
(br 127
(br 93
(br 83
(k 7 11 0x9586f48e260f72b8ca3448c91d3e1a40c3e48281aad238f90f0f72395901435054c62699051cb6028c89ec163e234234f6a595846a5c96a962711105869ea11a4bc163e11a7b958829ec2568d2ecbc8c87b95a8e460de4fd1543d2d46cbe26d5)
(br 137
(k 6 10 0x119469bcab26c80a0a3eadc9915682841a8cfa4550f13d8ac1452a2b2d4cc6c4b9e211aa5828892962e4cc4426491912f10de21c994da348a9f24b646835183ea5af10fa3791548d194da354ad5)
(k 7 11 0x91adc5e91a3ea8c20cfad521225f234cc349690f998b73552f0fa34a8e47010a15b919415096a932264448ab3d9331b0a398c442327b4c52351b55072b0fa078a0a6143ccc3cc256e26687414790751f52e46c25aa11b2312f91c15321413e48d55a6455c441e4874d93d504f94154205da699b413e532b7355071f)))
(br 85
(br 83
(k 6 8 0x10d09d4352d80c8c87a0272c4c9584e9ee324bc8d89c4425e7986a324344f88133a760a25f0f9187c9cb430794c93a96cbe26c1)
(br 76
(k 7 10 0x10310f3cd0c1e65b0112a304ee1ed0607796a96032b14a609052553e4b496c6c4b65f2380866be51111582882cad0111321a09f31b41c7c4451b8088d11b2d728c112f8691b0f40442e5a0f32d46b953622b1b4448da228919a8dbe50713)
(k 7 10 0x30488885c46260bd42c0480cac8885ec056e4ad831f10120d462948aa24855b90588882a345251b0d60c4cc3331015b88d4358214a952248314ab744438b06560a1419233352f80adc4688d4fb063f09)))
(br 81
(br 137
(k 7 11 0x72a3695a4c99a830b1071834717a46b96768d8c18597c234fa0fa932d8e54b878af50711b11354de6b0f123460a5cfa090a2ae546c8d329b08a9f291b557a22a348f1455aa7cccd6e8320e889aa3967641e560f297106f15e92d083aaa028393695c15324448a8aec1cd64549748d369139427af183cad1aa7)
(k 6 10 0xf5213192324b63642647011478c9194152380d3c7aa32a708d8294278a46246a10def13b87b3054e0f19994e7b2373148d072b2422570548d1a265421e3330e54a89f3957280d061707))
(k 7 11 0xb72e42656e831825b9331323295866c64f621b0f12f1907b86c1582a72263c4395734114a7d2660f0b0f183982304fa04aa3632c1849322dc87a0ac11825b9f41e61a990b7828c18cc2482a1e466220f30f41582a7818c117ab708ac3d8215d6ac148310a60a5d6e7d0bd2360e0f30f21a83a4d8210a8d25648bc5aaa708390f979e43ca354e4b44bcf241c144be1b0f5ba66269b))))
(br 120
(k 7 11 0x3547b1aa83a7c5b9214649ec4d1f6a8599ec9321eb7838d512b2ce227a897a8cb789a0e6fa8ccc838f544d0751866a3cf51ab1f0d57ac4d76354839aa7d33567170bd1ee5e11733b349ec4c1ee4697c362228d170ce7b24c4da7e0ea7)
(br 122
(k 7 10 0x87a0a9327c9b89b9bd3a97a0e27cb311241966ab6a84da942ccde9327c87a5620e6eab60ccc27459b548e8a341b06322ec6aa0e1e354c1236608a49edaab382c5c9788ba4c2273b49c3e0e11e294918287d27283c761e9327c8f89d8781360a812153e20487aaa8597aad82a7)
(br 131
(k 4 7 0x27d1d0234f64da9e3b2309da9e3a2dd370f)
(br 128
(k 5 6 0xf29d2648993651a84668a7132b30f29b97c8c137133356e44dab0f)
(k 7 10 0x9f2ed1d8494eab0a78e8a75d86a9e4cd28d07230ab2dcd590a5e66c3c3d93e2656e2dcd5135b08839ea657629c4bd4e43cee41a6556424a70a5338cd8da64b72122754ec1266d54dc1426d6e29e9ece4bb4755623aab0aba7c6cd5060a4caba7ce45d9361ab4f099339ab3d1aa9b55cbe0a50ca7b541369929d826aaac559334dade1f13))))))
(k 0 0 0x0))))))
(br 122
(br 105
(br 89
(br 123
(br 133
(br 99
(k 5 9 0x12b44e72839137ea2c41e3a41cc13f6267d182ed15608fa3d750e14647cad4b25)
(br 44
(k 6 10 0xed2944e5255296a3ea8c2951e4e5253ea3b0712b52bf427d6a7688f3eb0494889a3cf6528899fc929da8f55892c9d3e16a8f2ad9ead)
(br 165
(k 6 10 0xad2ac990a4cbd3f60a1c2acc96087b2ad5a7f1fa6491d226c94c87b1cc5a9fd5acf093a2692a644593292a94ea204a548867974a55691315a49d2d475325a92724f2f3ed25928f)
(k 7 12 0x17c76a9e7f14a44c95558ea569132554964a3c1d60e4b5328e8955692941cfd64b3c2f92f1825f438ed3f889a6497952b525e9cbb51e1e27d2d478a659e1e27d23a92a6454a06b52a6edc690c2f84e5313ec9d29183194a9721fa56cb62624694a32ad2628cb06062e476b04992b41fa813e92d4cb269361))))
(br 103
(br 137
(k 6 8 0x264ed4a492a46274ad949a4928edb0852d5aed14b56ad6527b13a4c9298389d1f6722d47d3b64a2acc77ed044c87d265fa1f6722b44cad64b1d)
(k 7 11 0x24b2b8e8ad1731d91c043c65608131d4a22c7d4ece43ea4af15189588b97a941f6729d5bc142744753a7d264ed5b8b51da4bd6b211571d56c0c13b2147421cb3234582b6433315b234d856d242b693252062744ea66931da591d4943b92c54e3b271255295a4ca6e5707))
(br 91
(br 137
(k 6 10 0x157254a4ed0aece52d91822e729d9a876a74ad949a43b66a494ed949ec0f495cb4ed3f4a3a566d528fa08f459b436cd43e8b9459d42666b014ed04132f1132ab568813b49911e2a4ca8b4e8fb1d)
(br 129
(k 6 9 0x4fc5ccbc918ab23e3a47501b5a644a65e23a9793e734e91d48cb0cbcfaa70ba264da069174e6a722d3a29649ec29d25ec73ed049792b8ea3eed)
(k 7 11 0x13b1911e7e8a963834aad5a4ec765613b3f13b1f91c0497a3e484526c2a29732f1163dc7e860a4d84b9adcbd1f9185cc952313a5c8e66391e2748f8edac4e87d639721729da2cbe5705246b585765e3e95b250a75253a31d5325f493ec769623c7f12c47a5e8f9cc47c9e5707)))
(k 7 11 0xfd2f8e6c907364856a3b03107a5b251e494c963cbc7e89b839011e3139f8a291e6391d5cc15032d623ab94d91d2e6970797a1c56889a4ac123aa9bf63e1fa24f054764b2b24b13478608a74cc1429d330397aac80897a652513a558ed26e8628b2f54e56c18285aab417c7b4e8a755b06069f))))
(br 131
(br 103
(br 133
(br 153
(k 6 9 0x8b1e44ec141a5062449d3dc4c1faa52b4ce2949d2b6b221a7898e671bcfaa327272a1c3555e43464bc4d5272810f6c7338e543863a1ac91f248e933913a86b9445cacde95)
(k 7 10 0x504a28ad326bb2f2634b256f10a0b965e95c542d49792a995792343a9e49494d3e273912a4e84ea555a13b4909d9ca5423d4a4e95b413e8a10dead08f2b52ac90a0a5656a592895041d3502a30ae9752a52a3cad27256a756a079479f4d51393952a92d346aab49d4753327))
(br 149
(k 7 12 0x2749b03e8da332568297a944e95d1f448e729d2d5022d59216a99d4c5acbc89d042e915978fb2552a8c18e7d5095d25e93c943e8db41528a0ce53ab721a504b54793aad040a555e294f2474899064a9bca74e8953c4256067892c9b45b5493921455022465d2b68a2a72111381c753a2ba30c844ea3b2708b90a3b036a895495e299)
(br 165
(k 7 11 0x92a958e78a8c97a8a78a64ad11d5095a4cb542b94944d4a4392115b233786a95a6f99852a3c8eb546aab64a2422b4c992cbc789ab231216ac75329b153928d59089d495f24949122a92b965e172b78e89d3c429d3a5cadc72a3a80a641d63a40e02d591a2c276422d64a4cd2712218ec94ac944e53b21829154947295b5913a56adc31e4ac9978992742e53a50adc63b263a7b)
(k 7 10 0x11594d0c72a0219256ad65282c9c90a4e284998a8b5266072f25e4c8ad3953a49522394c931c7c9bd2b33272789553c6424be2a99878a1c4c9aa739182e9326ac844555581cbc21cc2788e58accc255fa378d26ac8ed68b2428e91548682475214c9472828acbe2612aa2bf5391aa568ad4cc86461d44a9bc78a64489ca649ecd51464aab6669b))))
(br 91
(br 141
(k 6 8 0x1472a6919fca3c4c1b5525087f528899fd5a15269304528e53e5427f3ec943e51d416de23c8e9f26fa3a3e99)
(br 149
(k 6 9 0x7f23b1f0de8f92c4ea3e09d3f9765e55435d0642829cc2d73d13b218e82253a6f23d1fa081524e9bd4f6b82c9c6388aa732f9489fa2c9fa9dab13)
(k 7 13 0x44cde9d25e89aa647e4622a29e434f4fc8983e8ea5693c6a9be82828e53594f2fb5a2c274de929253f9410a5244a12ec963e4755304e9aa1d5731d9fd1c3fc8ca38fe0ca913954f2f25e4860b1f458af89d8ea466f23a919fc8e94e2b4e592cbc21a7d2754e484e592c7cd74b)))
(br 133
(br 67
(k 5 6 0x11d23b49434a086d12a5d92b943e9394ab041f506808a92653f8e823cbb25475cab5)
(k 7 12 0x6a91d4ea64568957884a9be1ac91022728ea045d0f220327828e549d2a899bd322267f0e55ccbc95528309ca3b12a7b0e54aa5e7312f92a021bc98a4a7d0b2aea4aad4352b2727e474fda49cb1364a3c12e509f43e83ed044154b1e64f2537a559244c2748b254df3312a2e4959387f12f37a3e2741093d04de226fd9c81851f2711efd64c954ac712a52856a8d2f3d96a14a89274729aa953792f25532af))
(k 7 10 0x16b20a1aa5cc76d64a553435929b1fa4091e869aa474e55c9934b0fe2e63e494b957891266e563925095496968f1334a82a4fb3392b1d927b09d356025c9451fd2f92892a64808a5264242d54c92e56a714a40532af37945434b9172539bc405163d9367f1e23e6361cb252e4b53dabd0f23))))
(br 133
(br 99
(br 106
(k 6 8 0x4b6273f4bc49e0228c8b9593911d438a337cfc254de43b3e273307b24e6f4a91d10e7d147439754223a6f54896cad4b25)
(k 7 13 0x951521da9564832a1c6f23f3912737cacc952c9414a4e8a53ed0464a56ed9c81f6562747d89ce46487d4b54b259383ad643ea1c813b408b968fb139c896c4dca95a944a845c4c45912a59681ee769576b265ea314a978c91ca89a56a512b4aa272fa08a525404fa4a95932f92bf44e52a558899f43e8494fb2737a5592c1))
(br 103
(k 7 11 0x13f7ec4c9c9494947ea0653d1f9ca565e3bd5c4091e2e5fa11d3ea8499295aa2d55525247972264a56ace45a9324a54ae597a1c5a8956494a255130a5a68fa4e94944e5b2f4c8a4a1b553248289d89ce5255185582ead51f2528c9491e2ae4b1321a9187b1cc8f64cbd5a274a312a8f14a5092a6721c4e8a54392b4accc23d5a4a94252c94274ad98a4a52452c94a4c4e5a8ea65ab27)
(k 6 9 0xb95191e514954cc9437932d516a4c8996a89592c146a9325a8a93569f2f24a7e95a6a882c0525255331f)))
(br 103
(br 106
(k 7 10 0x448f2a515a951129d14a23a419e5424ad394a83db1d3a274a511f41a021ee26a12563da56827d11d4385bcad1d9791912a4ec8450c768e2944668e9513a509dc8ea1e9e8b12713b3909d5768e2b49d93cd6261e46d1069d2b64229280c9c404f28988b43d1e3a99)
(k 7 10 0x11329c23a7353a744a89d53d1498a2629e2b6107d3b5424c84ca724169b412de3b6532f52899173391279cc1482839a9cbb2f1321f499978991f673134eadc27499255292824c96b43908949dc558f6b749c9a8b594ce62619ca4886a535550626b797ab4918a744e3a23b4f8f84ab1c2550e5ba2ca2a64504c9398b7a64f2079a0a94ce31d0d3ea9e5efd))
(k 7 12 0x27c2049d60aac122c1355560fa53bf421cfa7694ec1089d04ded597b1c48455c4c20e0a9086f1568f89a6495956a79391d2ad2315a8287b15fa5aae2741141828ab0f71b89bb63e47c5491f5694a1753aed13a5694a4c89dcf44b8294343d241d60a27682b90b9828aea7b614c90d4a5da15a3ed845293a56ca40fa36a949d2b516d5a0c4c24556246520e63f9749f3953a117611164f6570d3ea9e5eb7)))))
(br 83
(br 131
(br 149
(br 97
(br 74
(k 6 10 0x8124c4c58e4c5aa5454d869bc1aa3d9e93a274d59191f82c047ca4a50bcc468414de9d3ea3e868a3274204d68512f879cd424b08f8a8c7548c723d03454f24550f398a922a879ce1ac9)
(k 7 11 0x81a74428857c88d1454fe0a85869dc4286f27a6b4e88509ccf5429d7c8a11827ea746093a21542214bb2f0c11753b21192a386a042b3058690d1e51a25e82a158212f25d6451a4c0cf159782f8d68d9492f8ea05420d75913d35921436b26f04b37a528ea053a3044e51551a3592c711a234851aa42c344c9f60a5188527464906338de7d4d89d214379025b932649f440926354de64a34d6a9))
(br 91
(k 7 12 0xf90e52a6a66ad2c9193d8ec7c4bdca7c92c20a855484eb94a9192813597c131729765e1bd1f9086aa3a2465ea97b91f0d547552f721f05c59cc9ea420e5204a935cf4f721a3e91f218e8a113b69505217c9451aaa914d515f30d82c9c2a66e1168f284a99488b14b35aa5ab13)
(br 103
(k 7 10 0x12f72abc23493728a51265f12d162d68d11e934a845c1490be450ca502b51164148b1aa42a061ab906aa95164850540882a3c9d20ad54a84ea3c7d7c81f4959e88582a4c6aaa27ca061ac10792546b176d60d75325282dad026486715e259ad2911e3ec154a11a3ea1b0547526c7)
(k 7 10 0x4a4a50968128a868b4a55aac108d86ae41f67e2a495478729f24aa3d5e21b0f0d686abe469326681a2a1fc8aa3a8f2be9612b271fc4a90240d728f1ca4ac7c7c92aaf9e8398c92e537030b931d1a2e42eb1d4a12a5d235931597846aa4a509d1f58e1f43eb565e3563ec123eb907d2a4de2587d5288f49ad642f3))))
(br 69
(br 91
(k 6 10 0x226ad0f94a52f8989191d844be262b646851ee436471f11f90bcc4c51f16a32c760610620daa7d0a254cd52eab6420b52e49d32cbdca48c56cbe1b4b)
(k 7 12 0x101394728e586ae423af93ea1a48b046095a2e61e2e442c3e46930fa2e8484e29d469214f54b4092943d263e52152887a5f0323d1f5c88aa3b2f47cf9087b54fa54e3f2160852d4b2f63bcc82a069091d8694b14b41c0c99be48f91da5b956a21f2f4748ec0c43d3a8ec84f921e8ea5e91c3582cf))
(br 77
(br 134
(k 6 9 0x21ec132487887a1c936088764c8c8795a64860c3ce52b4c999b3c046cbd029d2a44150a9587851a3438a5592c3)
(k 7 11 0x123186811825abe4e5186a909d2358667b1c205f2214b5274ad549ca23b3f33c205872f63de4919867c84e96af940d2a24cc923a1bd3ac3549ca30c9363cc4548932756a12387a5f032428ebe58243c78a7ea909d87a7ef9090a3a9d87c0d861338786092c670cec997b0c294c997b3d8e7d09ea0495192e50d55291b2179881484e5678c70fa4ec844a8812547a64c0d871f))
(br 53
(br 165
(k 7 9 0x48c97bcc979538eb044758264c3440de6126ad3cd8225f0d64a547992f3cd9225f534fd6ea925e798a9a1b2f6485096a2053a4fd531d10e3e8a92d49d408652850b2f5bb941932f1931d6791d14a64cbde6c7)
(k 7 13 0x3947ca1ac121ac915a13a86a1c7ca44ad60843d0f0d64c8c869f2728c181b3c0ee9d20df23255272adc4cdf2548a91528d0c186a5592c311d47d2f7284ab04b530c47d87539092118264c8c90c7e06f30c16793312f4a91ac96191d48487ccc4694a648c961cbde6c7))
(k 0 0 0x0)))))
(br 121
(br 135
(br 144
(k 6 9 0x152c331c54aec1ad565db0460965559515955d23d319dbe4275866a9538a93b22a5dd4cd560c7c6088724ca95c8c747d564dcb71aaa9b04439ca54ae4c7358ab152b913b46b55775b)
(k 7 11 0x8aa4a9685d2766235aac549f2bb12d7292d7cd6c186e5156adbe65b371aa4cd318a861b94adb1e4a2824f987038f87cad4c131c3550e8b26a304c39b93a9b22a7c931395921cb313e586295150d52f94b3163aaece952622acc139435b1eb72f))
(k 7 11 0xab4aa4303060cad1d818ab2966b56c3e92a6491a52835a945d50cae2b2f13d9585dbe49589d55b1e022573d4bc27e572181c9c22aa6915accae0218660a04618a55db94295ca48cb5304c3409ac515292e656117351328ea05572f17630d2e30e62272b58a95327d4a1db371554e88122cfb5360c84265565a89f6092b26c2f92eab61a56071f))
(br 123
(br 129
(k 7 10 0x55b24919234984faad92116ab1929f97ab41171f918245173f47c8fa7d4a11655c7e9a4851d0a99888b918993c54b1f97adc5ba7616f1f9198623eab0fa478b78fa0461b1e3a4dd192571d2a71f4f91f0fa2753e56c844c65627c818fc765ec1)
(br 99
(k 7 10 0x9db0c1569d93197c3daa2770f44dfa8902accf3b2572f44dfa13197c3daaa502163b2f12f5593f2b0429032f5593b4fc7e0a11e988fb3b14a4a8fa4892f4ece44c48f9d8c397a161e0852766a8eb0e26c1)
(k 7 11 0x2d4448d552adc9796a4bc4ae1ed5608c161a545a98647d82082a3d82535394956f1f13147e1f219d843e5ead2d427487b551220d4ab70ab2729d3548f878a9a04ab274d511d9d91d3b6a68f82b06569f24648d6a4bc428935686f44d0f6ac8d72226a311d89a1ed56182771f4ae0a534d52a6979ab2b878d589a24979aa8e887d6d2b3592f22687a3e5145c8d6ea9)))
(br 135
(br 151
(br 149
(br 134
(k 5 7 0x8a8c92debb3115a609ab211922accf5c84653142ced6e57046b5586af)
(k 7 12 0x9539472ab48d1861f24b394cf5b845b3d829d26a728b754ae46198214a67ab4204d63eb053630d254649cc550a48ccf304f99ad4c4c9523049940881aa8b530ccf3e87cdbc679f3519a8f956c27e4b51232556731542cdc15689295fa5247d60b1c4289f1bcb6246c3152b72e4e62accf2dc4a952c3358f92a4cf2e42159ec72b8cf07d9c90ac14c88d0cf35a055ed5))
(br 173
(k 7 11 0x26ea66ac844b49d5e46ad543799e7d609135bbe44c95a4296ee52926a95a1564fab5921ac8b1bc42aac10a9b4089b16d2a45a1c649da9f608e506b4ea049f0d6a90a9a4a2c2d8a93594945a156f0d14a294c967835aac31a7c9d9bd8205eab1226f27daac7)
(k 7 9 0x6b10d559869b25a989154298e0f2639522652b3119276c35373b27e3198e304cf31cb60fa952a45c95a2928160c3414a853059ec74d886b045c8b986add16142cf1024ac5450a2ae514246a3af91823e4cf50b1ca4c355713)))
(br 91
(k 7 11 0x7ca1a3e6b72308b8197626b539ca4a2b4a52a438a4e2067254a75ab21242939418f8f9434355174f47e462a5210fb5b09f356b70d1354369b1f9d81f28f14a679f6729d2e43e69b0d09121582215524e53ad595c1427e9ab561a2ad024750d4e4869214d5394eb55f21127cb555247cb91f3614347c90d429479ab551713)
(br 71
(k 7 10 0x2ecc309bd4d4760aac454c126a60be5571318290818e4ec1828950f990860c9e0b53558c10a9a55833512a274856abe47c89d255830561cac30cc18f83e586d515aa689f1be728ab065607d25672c118e528c77c9272ed82d590863be49087ca163a2750d3b65621a4ad363ec18288a9827caae273b)
(br 51
(k 7 11 0x1214f8a555864aacb99189089589aad9ead052aac91b0ccf89bf41fb2b4084fbf47eced8e27e1a0a6b3cd72b13e40d571f1f24f93542c360a13e5588b1869b2ae07571da2e55a3ece6424ec42b0c40a3e86aae26c115667852cc4cf9d891cac8fced820a963a3f3b48e4218263a3f3b1f210ab99199e23f2d435832b82860aac549827cb0c4a94151d3b63b3e26d5)
(k 7 12 0x2632144d562559ead226fd12b22d9e22d562ad761521bc851cd2b2b61b543955627c91aac27d259092acf5689d90d91d6429556919156199f137e8f9123acc0c4f89f3e59e2744ea55873710e67986b908b909f2ab02159e6bb5b1c27485534a296c358219f3b21a908cf4ac8c3052a2466f31e420952a4df2308595b3cd62567cb0c30ccf89b1d4227c10ac137c8ca8b0c4cd0acf86dadaa53)))))
(br 151
(k 7 11 0x5a8a9a6d829f15a5a8ad648912b4c920a3ca7c8ea0582ab192608e532532c311547d4a618a54f992214c91224e90aab2564da7d82c702047667559160ce8131cd615935d2c326b21ccceab8f895205412aa28ab223463a14951328133aae26474ad0b630cd6a29e29995b3c395560e68b102ab8f833a042467a2b5728b8984090d45c4c8e92147e8a86c14265ca1cc8eaad0219f1d4597656b7)
(br 91
(k 6 8 0x4152144c21b052d91d44d055dcfc4ae0a9f07d4fd1608193c165649e26cf10254976505162aca0a2c50673212e8c31174113e76a8261d360b1f)
(br 126
(k 5 8 0x2ac8aa7c4a91d558ab256460954b9833548d871f23a1174f91a2622c8eaac55b0e3ecf)
(k 7 13 0x9092aab27cb391f2e6422e48f23e47aae26cf18651cc3479154652149d3e08ea051e54c3b8429e4674588f19d031dabaacb0905504aba2ea69f12a6491d4347d5db0e3e127358c73ea1b6b24e8f99c93a56103052563e8f172638939ac639f6d617221557271571f339135a44f9f28ead51922695c151f390959d9860fb194851d4344fc7d1619c4151e86cac5660a3b51d434f2414cf1f55d5d9ec1))))))))
(br 77
(br 131
(br 97
(k 7 12 0x79a7437a54428c12163e0ea9d2346792e25c60b3e863546aa5e3e9590897a3e9707523502475268f819050854ab3c8da071d20a22d0e2152b0f8691f21a750758fa349590f978a38ea044851e6790d82832a74858ea4d8eb921e8180f26f24cb303121a392149be51eb521e43d1d9f86f81889a7e7d2744091f434ded54b9290ea51c752f07bc750587a4c27f054bcfa4bc89a5f1d42b258ea9)
(br 90
(k 7 11 0x12308ec8e06932065499215b21202f922623642e57f8e51532f28c7f91a2e5252654b217987ba431d242f310336a3aa90598285990be4262798da3a9285f494b990b95268f1fe4c88d498799fe6d0b28d12a937c8485fe8d08d909fe919bc516467f9ec1646d908994aa4dcaaf23a2e4a9909011731d81879be4368faa912179b951e0fac93cc4183ea2ca979c844850680be49187129b1b9893990b95fe87)
(br 92
(k 7 12 0x49b0467ab456b552b1aaa5a571f24695a3ee519e49872bfc63b3c63cbe8633e3e15acf8692b15aa93943ce563fcf35052f909cb1f2563fc72a1f233bc34df3312f568cf958f333e3e2b55214acf24d8e15a8ea4dcb2523e8684e4d52b64272a948698e8d7f92123de6141369fa1ab2146964819caa12670d4386a91a5911a4092b43d4ac7182479ab21105958591d6462930f99c359e8b)
(k 7 12 0x23546e521a44ca35490d21acf4aab47f88d19325678c907d64c9411f435927b3ebfd52c70c7678874e8cf19e6f4a86ab3c1ff5d368fa05967b5479bfd172140c8d83e9664223e4af90c97f90f0fac967b1d4a1164aa944aa4d5ac1))))
(br 123
(br 99
(k 7 11 0x2a44399e3d93ea518644dfe67a8c4744994b255c91f19f1361bf44155247d1313f89aa586d510a2ba6d528851ec9f24c4750aab0da7ea964a3fc33e561ee1ea53e89d0409663a8528c2161e23e858eae58603e8ca3ca96428ec0c2963f0512b4292152c3ddac1)
(br 96
(k 6 9 0xff89a0b391fead13b0f0d567cac8c8a52b63e15b39908479570f416569f08faadda1731d6191d438559b45a9da59244ad156979139dc751e354ff4646ac74618c3a8c7d3f03)
(k 7 11 0x8eb541b50f2519f2b0979fea5518cf4943fd4a8b568cf123294cf899bc50d9e23c6d7fa2dab2110f0310a90848e3ed581889b5489a3e8ec0d722024fe26a32468f88e93f1f81a26d554b0c4a452c952f4f87fcbd25908949fe9f0ad4fd2b87cbc2ac95a0b2f47c955247d1d0ff4f85cc747fa472197ab606b5)))
(br 127
(br 99
(k 6 8 0x28cc1113519390c24ce1e47d1364a95827d1fa28c2562a19cc989a3ea560a2c5483ab24a951852c543cc6c52c7d82ed)
(br 90
(k 7 11 0x3cc60c144a860a553e8991b12b1f44dca2369544df2671f23cca32b8ad264e53e55e4bcc13cc909294652179982791f24fd5a79982954fcdc28d1324721568e53e41ed2b1f1f3138d8f912a9f609dc3e90f3ccda14797c55191474f9929cc6e0609587d9df227a96cbc60c849ca5e60c0c91a36e51298da5e1f672f989896be47c9caa313f48e42f306d27e067cb066e87)
(br 96
(k 7 13 0x519f4ad0575289921cd589a2c25c5da1c56a1e649de66121569dddb0d26e89812737878aba39b4569de8219c77769130a5458a54ad0489bb52e22c4e8fa1219ba265cc3cdb4113744d4aed43c0c44cfa44d222961e5dbe49b90d10d3c91f82bb50a21c76cdd4a569332652a9f)
(k 7 12 0x72a644abb472abc898a0c4c8f91f44d2e9581887bb4679134bcce1aad0e511a8b4b88a9f25733c7290311a8b7ea5e2626419ead4694a33c23cf32795d32e51aa47aa4132d590a7e6e264799aa35626a51e66aaa50ebb15a6a9ca1fa6acfc568a32b55221dca2b61a6199828f412ba940e589bf415e26ad3554a4850d46a5ccf206868fd14ad589a1d16b9))))
(br 135
(br 99
(k 7 11 0x4f94a7d23b251055494aed2668f864a548fc14b4c4d521274d5cb0c1eca9a7c939292561a3c33d1612aab126b90ab97a964a274c911510acf8989a9ed2a33e5eb961bf49c9da16719f3797a0a89b0c82bb50a49486ccc99a863d902cf24c44e3a24e1a204934a83d92c348e2934eb0d721b4899f43eccc7ea0a1e48510a6d0f67d97c9425b4997925828651f47990bb54ac1)
(br 103
(k 6 9 0xbb0953baac2acc37284596761ae61afd076d0ce589a42049d04c2649dd2aad03b65f5330c579b85c93b0507b5ca54ee09521450d2ac386ae50ec1)
(k 7 12 0xab4bc790ef051e6568f311536a656a95092a3cad306a68d8a52641c51eb516ac19b879a36b530495a1a4ae4a2bcc314ac10e647ad66f2f3c95315347c945d9864fca528ef95ac6c3b52555a1a28640e3eab0e28f5a88f52b060a264ad30c9b8430ef1f55ad486b052a10a21552c315609a92d1d1eb516a23d4a4ab0486882b24ed47aec214a9618991928f5d8ab1764951ba3a3d6a2d4a9a949560cdd0e9f)))
(k 6 10 0xce5aa54cf25e4bc8f2ac4bd1f52b05da23cd513ec11fa6a95251d7226e506cf471acb960cbc1e495428c922ab97e8a96a8a8a14b960c7d86c7)))))
(br 92
(br 131
(br 69
(br 71
(k 6 9 0xe5485fe7988ab952b85a9452b3c97a261b47294390a7451e26ada084e92144d5b2f7883aa760ab71464a9214048316e379d53ac3)
(k 7 12 0x4f541529b425d5252a3443ce516f2b52bf424d2e5bab45182fa958e1fe5715a934b91d2b56e4ad216781caa5979fe9720672a42b714ac723d0c3fca5638859e641a944eb0d2e4156f1f08d3ba5625213a938e91f9189d97a5c948938eb3e0613a49a5dca234a511a9363a847e905475826a9465b95a1ca8718ec324643d153c542cf3fc41adef611d2b67e99c2c50b3c82adcff0e59e8e599c8cef0d))
(br 97
(k 7 10 0x10a872744ad0aa312610a7b438369ed1e2563da3d3a4fd234bd1f4bc0c21a819ec42cad9e2850d47d0b4b882c6d0b0f224d4642d432b47a540eb0b4796e2552617c1d6168f21a6f256798a197c8f8ea154616e7b0de3da5c93094c3526830932de562bf394749cc163685a3d3ac7094a3a85a4d8e0da4693a7b4b89311d4293b1b0a1428da0be754e9ed6ea9)
(br 90
(k 6 7 0x4ac2b6528ec0c42d1e23a2b6168f5484991d496168f72a8c33c47a4e5627f1d12585a3c4a91d40a4dcaaf)
(k 7 11 0x11e7b23e47cac59d1fa588ea3e1611eb795b944a91a52d2b14a1d4e54ec2d1ec719e31d4610221ad543a545689586a4d5e43454a1a7b4b89728c4855a9312b4a92f1f0d54a92b2b456aa51a4b9463fc3bc8c94a9252ea30b49c34df330f68f8f3478a106f49a3e562145796e6d1263c56ead548a1085a551e50a4cb70a129895cbc7b42d1ea5638af28c2ea3c7ea8456941479429328250addcb25))))
(br 71
(br 97
(k 7 11 0x1467e2266d50c0c3f61a4bc318853386d5dd1c11da3a85ab2b142a39012ed2f1f81b3c0db1b1ae2a678cf4e9030a195c55e623b3f27f2b12a3acdc3f45d1b52a4692f0db1533ceaa1096b04ea9d85b1c10360a2ce54e8750da46c540d228ce50360a758f0f)
(br 90
(k 6 8 0x216e5056c0d82f725e4fc9cc543395ac1908f32b4bb81836a95caff10b7b8ff9091d12a44cee7bab606cf)
(br 69
(br 91
(k 7 9 0x4152b97a3f0309d296422744ea960b0f0455cb2f3594b414909cb418fbfc4867681887a9490a74ada1856a244eb3c9da9656f715208194582754e8969b436a0c4ea5a755286aa06a50de1ee8fcec35a8f2f28cfd5b13)
(k 7 11 0xea72c4e16c70254df2b528898591aa15d5a2c9b656a555bdc0858ae42cc2ad8984855b418fa5d4a2b456a074115a7e836ab5831323f4355bfc9592b638ab12e811574712e3568ea5818a5156529ab2b7b90d13a7ec7dfecf))
(k 7 9 0x44c3dd9f2b16e25f0f95b9497a027984eade1e2729d2961613ab789b1c878ab42dee4ed2b42d9e2dc7b90f5b9b55215649c3c4561eb7728879e66d21e232a579cbc25cc133d0b1d21e7b2266792b498fd2566d52c2d8f25))))
(br 137
(br 59
(k 7 11 0x243233055628cc161bdc2249996a7b3050e28cfd2b4c1558ad116ab4bbfc5188d45844a8e1628d86c718623a1ecc1a089a9ed1d355530f1414e8852b4d554bfd16b71762b52e354b54346a9252d55a955596ecf)
(k 7 12 0x9551860b0d0ef7216033a95ca6095a8b7fa5c509035592e2ac974ab3c0e519dfe85a2cc37e8c30ff42d16a56087ec2cc351b1c1b51d2b4c354897c94c363843cda7ea944bd39304ea9d14a4bca24bab516b71867f83f516ff4b8c363863c94c314656836d047fb554a8b5b84ba550331d9e83))
(br 143
(br 65
(k 6 8 0x22dfe970f6355fe255e6af31c908ff22e1a638fd2d606cf18e7bb0c929861537bab47b86da0a9516b7)
(k 7 11 0xbb0a92d51a19ead19ed54aabc505fe5d879a3516354ad1ecf341616970f742cf34bb0c818c13560a1e697908799aaaf0c36a8b556b3d2a4adeeab0505169d82adc558354ad19d2aab678c32943fd0b52b058e1aa9557867957432167f9ec8e9214348b40d5a72cbca0916f34b854c94c30ad548752a679a466905172d04879e6c34e82b4e57fcbd2521e395ff4152a2d6e6b))
(k 7 11 0x43c4352eff1fe85abcc715acf079c3e422ddca43d8f2515e67ad47b88db1e1ec31e60a92960b0f5b8305865bc3cf363852addee2422de0b0f16f03143498a15bbdd9e2ad0b22af310587adc27e61a8e1612651cfcaf79b1c15657b55210af6a96f0587824e42ad186d581b3c4995615a9306aa550aab67bdcef2b)))))
(br 86
(br 131
(br 91
(br 69
(k 6 10 0x1ca6b0ba7289628f0f4bc92a831f3994b48e9e56d4b1c4837fc849095339896f7129818f10c2144eed5059adbfe4313)
(k 7 11 0x1de4220c8f1ee2648513242774c893274266428985b2e8f68f08f9753a47a26775ac0c51d1e2d52650d5b3d86320cada527b898a9a527b7b9534752f1aaa989723e5f2525e78a6494913133218ea5eb535aa44951e494f64c50d11f253589906b4cd047f8399ad3213c774e89947ad642e5))
(k 7 10 0x45885bfc42d5272a4d6a0de34aa50d64a3c22d264bc7f9ec8ec2c1ede3030ff42d2f99c3592971524ac399fe992ce23642931fe4947f8f7214c87fc8526e55aabc1ed6a354648935aa3e5614733868949b45ac845aa56061ec485fea313a7fa4dcacf))
(br 137
(br 91
(k 7 11 0xf71d10f67bb44a56a0ff5da5cab1428fa0c1ecbb9f935474d567a3e82504504f73f0d5a387f9ecaba18bb9fa56cf3bc0c9486178830c3daa2943b9ec52b55fe47c9f9dc879fe8f89ab552f4767e8f8184b123879fe48e7e7786a2c9a9aa9783dc7d2f3fc4e52d7f8ed81da52e237471ac9daec35a5c979aa4ba2c8e86abdc7ba3e764b5fe1ae5e7b9f8771254b92f459ae46a9)
(k 7 12 0x2ec1dd56c108f4a95230556f70ab6088f8d68ca530306b4ce5b0d15d0c3412343dc0cfd45845cd52d13245ce5cabb0ed81844aac8ca42a545b05fe970fd4b9762ac4bd35939ee8f1929707fd05354a4f63557616a4cce44cd0d567781886c9c24a8f35656f72068687b9ac8f2869c9dc338ee47cac3bc0d6aab25d2a11e50ceeab0977f877558ff3d91e4cdfa4a68692aedcacf))
(br 143
(br 123
(k 6 8 0x1163dbfe06c912a304b581aac7f8ff769251feed60880cec81aac2ae06ff5aa7c40d1640525242834f90124a809ec908eda9a5681a0c54e1e4ad53809ad52b7)
(k 7 10 0x5bb95030e518267c0d2e3956e6b049d829f13ecf1417295345845a0cad9174135ade1e09f2ac8f5ab3c76a82b781833cc12997c5b933558c18d87b2ac8bad9dc1dd6e40d764589e8326e4b88b608ed22d6e6b7fc845a8c94b88f3fc7fb044788f3d8775584864e7b7fad53e2169927d5e3fc3b52f0316b0b20640d2e485035aaad9e95))
(br 149
(br 123
(k 7 10 0xc137c651e54c2c6085ab051eab1aa16a77558ab21616a4e4df0b8ca3d2acf21643d0b3b861264ed4789fa9a8f2765f0ab3b90347b3d6a4744ea0c7696a8f60a7c43daa15387a7c3555387aa433e3a8cc0d1eb7)
(k 6 9 0x8f4be06b71ca49d2a97847d9c23e4e5b8bb6ac852f81b3c21b3716a609dc3066a1828f85d9d3e4353715f67678af052b94d6b7978499da60a7c869aa3bb3c356464fc92a24a54793b41ade430f))
(br 71
(k 7 12 0x4a852b959f0b23649e43031ca2dcd62769f90352adc40d3f5baecc190836ad4c14ac3c8ca1a06d5aaac4fd52bb9085aa8c3056a9585bfc24a5aa7e762d61621655ad606f7090cbc978ed2d642cf8186091b1ed6a9f06b5bcbc494b54fc835b983218792f0b581c64255db0d16a0f6b54ac6dfe27ca984966a7b54860cd48b4ed3f0f16e678b58cc0def43)
(k 5 7 0xd6ff216cf43427d9e7fa8c27c52adccf8786b1aabb7fc847fa1667894c2d3ef7))))))
(br 131
(br 97
(br 99
(k 6 9 0x2fa3592a324c21b594a89523e5e0ba95468a32529509535cbd02af25257a7e8fa5e24c17e7e89a7a979ae5628e36b7)
(k 7 12 0x898bf1d3ccc9216324533da5caf23a3d85f8dadc1469ea1e6b5b88124c49b3c566161cc960eb231748135abd2b2b15e21f234a51d438c90d65b9c495cde5e3248ea567112b42cdd46246af3250f4ac3444d9e0bad52469d5788b29a86cae1e2748523b1328c9c90a8f1464aabe36f90858e92e0594051649b3c4aa264991d80a3d6a1ec8da1cadbdc3dc4d6f03))
(br 90
(k 7 10 0x11d1751e930ff7c9ca87123409261ed1d81894a0492a3aa5a4df24951d24a47672a372b3c252816788129a6d1031d275f2474a523a8114b8ea1c4e9edcaaf06b1ee3a1271d9585b1138ec6cada2646d294188dc76027b8188ea4b2f10247636a313a46e3b137c84fcef1b52c8e880a4b231379fc767a4965e6b13f8e91d8da8dcab7)
(br 91
(br 76
(k 5 8 0x852046d11d4285b10a879ad1b3e91336be410b1b5183f92f3d24a6d25efd09b9b67a97c74d6e5)
(k 7 11 0x1e6a591d3cd2f95b1c6abe436b946aa5e8e92327aa5c752f8689ea971d4bdca4bd130e527d2c3f91d89c6df2113979131274b8e9ac418f9475263fc6d8e1b4ada9695be48ea023f5fe4752b9bb943955d8aa3e8e91d44e961461b5ef1d44e56c7a093f2966a87722651cfc7f8dbe43591d8db94504d619ea33dd138e94b46df20e54b8fe6b97b1e4a7d))
(k 3 5 0x4ad9e23b3749532af))))
(br 137
(br 91
(br 124
(k 5 7 0x1274fc5acbc3e9295ab3ca0a724c96aff1aa3e93a2767213ac39a86196a3ece63b0f)
(k 7 12 0x13a6aa1ec324a42bb43561f2b0f697a3a6a87d9291d5a87723a5f61817cfa369253ad85db3f23a25e8ea1477769870d2ba474da0fd36d0467c753225e949ed1d5a8b0cd48f99f295044a59e8dc7419e8f95a363dcbdda10b1f4bc8725caf9dc4292e2162a2b27536836c7cf65da3d87031411464546a8aecf41ced2f13f3692e1073b1ad9f1d3e84794641c6c4b1ad86c7))
(k 7 9 0x478f95a85060672bf576ff0d540d86f710a39546434f909c9ddab03618409f221dcaa35a976cf146479fe0ff519f50e454f910acf087c55fa6aa2d563544767e97a8c28e2a43df219c428eed567aad86c7))
(br 143
(k 7 12 0x19ee5156c70c7076ade1a0f6bb282b7728b73558e6b7f83cd3eb50d547b0c6798e6b81cf45a9865b881b0c72ad4e2206c3206ed9ba4a2bc9721a72adc42d8692b1cd72f19e33c7f82fc0dda9f5a887b3c4e4a9455e6679dc9761845aac7e8cf6a91ec363a54639255a82adaac76193b1db2b21e49602a924a2a68361b1c768ed41c0d6ef7)
(br 149
(k 7 13 0x479aa061a16b33749d4630e5ecf11e1399fd654622ac397b1c1ddaa11ec3638cf5bc0c3e4a35b8c324e4767f0140c4feb230e5f0b03ecfd4630d2a14b2530e5f1563bcc5a95e6783b56a9f30ccfb38cf0c3478a533dab59638ab2d4c311561b1c35ade5f0f1fa19eab6382964a9f5a8879c467c944ca3b010cf27cc78c93b87a0d6ef7)
(br 71
(k 7 12 0x7696a31e0327038cbd6e63c0c21a81bb56e25f030baf9464174ed2b84a9b45d1f34f3b5271b5abfc7696af70ed8da4a13e3dad463b0d2a1c47298f2518663a565e152b731def0f0ab46c5dbce1e31e16156e521e8194b46dcab70ff72aed3221a81adcbb7682728e974813258f0b1f231e5e4ac3c5bc0d8643cff42c7f8a585b9427296c3e3613e67cbc9d1fe6797616f90bb7f9ee5bc0d6b37)
(k 5 9 0x8db1c28d9f0b40c7988da7d865d8255871b6391b5bc3c2967d3b56e2dd763e56aff18ef7)))))))))))
(br 103
(br 129
(br 89
(br 106
(br 120
(k 7 13 0x176990ee9d1321165d1f54255c670f29f4e97c3ea564f9125889f4ed242e9163e853d2b378fa670fa7922e83a2d4a1165d102476ba7d50917475214c8991324accf4741ca5a0a10643174ea0c2ac8ba384669e8f99c37a748b9c87928c83a2c838fa45a765695)
(br 130
(k 7 10 0x30c8b08e9bc8b3a86f20c9f3e87f22d2ab112b33a5e2167d3f93f45c95a3a419f54622e830ca2a8832ec7516a123a24c9f3e8c76183d8ce950ea33987135086730d56141898c74aa932b47444e8e93ce4de12b379174745d069d)
(k 7 11 0x14f0fa7922c379160e69dd2d2144e2e9d085d3d179f83e8df3f5190d1f4f24351d20d1616733a541ed8624f6b4e4df134e8406ba4a9f5171173c92b4067ea31461bd06256674aa74ae81752a67ab867a3a2e4750183a2e46a104192b194e889254790f219d2a9da08a494749c3c99e27414c8284ce9d619015043292aa099cb70da8e84a99cb7918678cd1d16ab)))
(br 126
(k 7 10 0xce5b94e61c7c2562a8984c8df670f24ec4e4f4123a4754e47506245394a827cbb9ac5c9ac7d4a23e93a2e831358f9358ba448b8ab8fa7c36c753af10fa2ad0d21a7d4c92f26af112f33b1ca49472952844a8d5ac9)
(br 86
(k 7 9 0x11739447bdc9d25e898589ee830b73d8df134ea844a843ca5ca3dc9505b3de9699478a0c4c7b23a2ea643dcbe1fc379de264647ba0f4b4a9a53ab51124c92a0f6959489fa8e1ac90954e94112144e829d4c9133ddda3949d05d143899a53a773dd6aab)
(br 91
(k 7 9 0x132172a1769d4828a32442c5470d0b6c7508e510d3f94163a8499649f4a68c7508c7828a09b5e23b422491769395349936d041b45d459332f55a941dab91da37c4c3da9c2054f395084cc742e5164c94f397881751676890d05334905d50419cbb0597a9c12339539da4cc4d569d)
(br 131
(br 100
(k 5 9 0xc71bc76a3b4b12976a3a86cec991e24bc4acee1a036d069a2e93b76a544a8f27bad6527b)
(k 7 12 0x2561a23a751bcb14ea8c9583ca4ca51be7651859584256d64753a6f1424e52aed3d836a3a8f0ca8988e995069d4c89d1ca4750680a664623a76ae490a3a9d1023951d4ea8c729da394909f28ea0d3a9927697872a75f213ab98ea3e96b510613e7d5a94a4a9492553a284a51f4950ba9d9486d08345a76421872b13e1627d13a9941cee1af1))
(k 7 12 0x4ea92652849533a0214a6d12153a269da0aac51d3e7291d80ad40a74062b4d4755686b24528ed21a4ec8d422056148c5923a809cb4b5a8ed14a4aca4255dac71274c8a731d2b0d648f10c73b52ac90f131cba3c4c73ea84949164a5cab50939be0a5a85b0d23ec9de217429d1333a047550a7672a3))))))
(br 83
(br 85
(br 126
(k 6 8 0x8d32419d51979ac8692f9a9e443cf24d5e24695ab110f122f1589869526a8e955524a4c365e6482365e6b23e8313)
(br 96
(k 7 11 0x2333b48c0f933c150263c9c5293a8682ec56b32f1fea6a5e1e433cbe622144299d4d1224ccbcd63b4ad2ae97c751e23291c84b106917d3b0515b4d1554ccbe1b2b14a2453a2c5210ad90ce4a0cbca248d4126aa0841a6c14ad15590840d560a9d2a697a94ce16b3d242ed15590a0a9dacc7c2b4d6192772063e2051e4354103b9029d33c1486b265f13)
(k 6 9 0x44d0a673944f9ca9d12a4893e21a5d72ac4c90672764219c4ac7c8f899412d52312ec997ab408b95cbcba22c9d14d4293a674ae0a10a6708133833c7ca19ca7626b7)))
(br 69
(br 91
(k 5 8 0x4ea440fb055287ea1a85232829f5628311e43cff3e91f1628f031589f506b5087414fac9)
(k 7 12 0x3244188164ce4b12528ea1a879212470d78886c3c5291e86bc43ca723890d42a85721074b17278c3c2048d476020e30f4f891d2c388baa594658ced07975ac1c489064361e26a86a148d2548e9f5e20f24351b0f24647e6a48e1a8ebc572fd0ff4361e4ec8cb952e07340a7429f05a9972a52327d4185c8714e89d87a7c83a628f8814788ca04fa835a91f1f4769fa3ebfc1ed2f4ac3592c1))
(br 97
(k 7 12 0x94a842054248d3a809ca0978693b0f13ef14ccbc27de21e44a89f2a8b108197a26a1338409ec5092a409acf2850c724281254f69d87c1c31c2050d5251ab9296204f69d878b1275e2fd1720d6851fa95638c727c952760a0f70f11986b952ec1)
(br 81
(k 7 10 0x16f1da59928cb94c70632b4e55893f11d83a5ee55a84a903194144bd2ac9102b5609ac464c97292e14313a588091972ad4466625089ab061ac94a88cb043ea0272ad44696ac94081f506c13258e7b16a2d52a192b540aa2284b531d3a2327fad47fa1ac97290d16a648b5a6bfc64b1d832b)
(k 7 10 0xf6ff2968f324b90fa428e55aadc255053d93b52cd648d1d1fe63c642560b0dad9053fc828951f61ec79587d16a82a3c40ae45292a43cfac71134b8ad5abfe72c10b923ac12dc4a9eeb6234b712a7b18ec989bf44a9ca18f13649e22435b4ac4092b3b8787911d86b064608f3cad4c11828122e8eb9412ac960b1e9707)))))
(br 86
(br 85
(k 7 12 0xed23290ad41da4c99cb7908993b4b57b85892b272dc993b45b9eeb5478b12a2286b54e8ed2d583211ca5553a3949d5acbc428ed2d6468cbdcef2b0b75a899282ed0ed2de86b59084b93a772656213a7725c419327699d2b1f1927e9aa1dcb73545ba748f91e67a08b71dcc90359b4ce4ed053210a609414e9ddda25c479dc4eadc6496f2f08f4b96e232a09b4bb3bd0d6b13)
(br 93
(k 6 9 0x8f17239506479230b93569f193bac423f193388f11e9760c845951e2dceea188f354478977fa866a9b4e58c8ff2e4d526a768b53b5726a9de1f13)
(br 81
(k 5 8 0x107023e2e8360c64274ff8984f9847fa562362659478254de256969d83ad43fd0d898954360ec9)
(k 7 10 0x296b51925a8c10b750d3a60ad6421ab231295356b197bcac4749891a954861e3dd0d6488f4a498a3b4b0b98ea52f714b478694e8595cc856b0711d999217687d284ff354b9a08971064badc4792ec18c860c359250447c84a0aab2923a1ee422bea5a744bb943d8479ee96f794d0c1eea64e972296aaa74e59485bcac7b7fce56b13))))
(br 92
(br 131
(k 7 10 0x1e26111d87bb427d1d6091547478cad4b478792429d3dad427e1e13e47a75e25a89323c5b21e7b50b0c47906a58429aaa19182c91f212470d78941474242792353e52964418b14682fa7cf30d22a8ea861e8b)
(br 71
(k 7 11 0x1fa6aaec4189525d826a84bc342dd0b1d12e41a760a50c2963e8ebf5e22148294ac11473de56d53f5568b11347c60a732b82bb46a91a789422ed134b8ab99c970d54bc7c50626306574755b0c1b5563b50622d2b1db1f4f89f2aced24e3ab5)
(br 137
(k 5 8 0xc13f461182ed06ba18773da3ab51aac32867e9aabb04a942776a9da25d6aab)
(k 7 12 0xab20c43d3e5a8b5215561ac5a90576d0c5ba7a82c3506c1033aad863dcb710f5294228f0d559dd16d51424f8d53052e0c34bb544bb05761629743c26aa51ed2ef107b2952ec12dd1622c3c68661bf43cb54529865a9dac155819d2e8b30c4b85aa5d56c112e27d86d53582c50a2c4ce8b09d1faa5458ab76845aad6ac10c2d50a514ab145add071f))))
(br 131
(k 7 10 0x48c4a8a7a764b41a2c1ee7d3b4fe3b52244d3a3dce50be89a7546b70475ee5b5b89f4752b1f21b63b4b4788f23a9d3c4f64ad0112941a028123ae55187293e711ca87a54a0a969ea863ea0d0145ad445a264a88b13a47c749f07b4e9170f4056ac3)
(br 106
(k 6 8 0x418be9da0c4c4788f45895a2d2a22d1f0f745cad06264a389ac42ae261471320cfa8badc19ca3a2cee0eec78f8c70774299cf727626c3)
(k 7 12 0x20289ad44aa028991f44d92ab0954063e89b0c7b8c716a61ce4474ed23a809756b43478b52ac639763dd862756b3989a8c3b556414b19587bcacab2ec5d9c501479052c4a6962a89ca0fb417bcac4c8fa0f6f73946d5a9db434184e98f1d28c4753a1b56a519ec57e5208376c348f368419f58ebb0674293a2143ba75daab1572f1562ad3a574fa2ad321549d5ace626b7)))))))
(br 133
(br 89
(br 100
(br 86
(k 6 7 0x2544fd2a7f2bc39a1a838999cc9491f4b8b929434418de8f93a8c20c2d4ff4b47956264a5c5ce6f7)
(k 7 11 0x7396b1d4a5d2541ee639f5225a90d4ccf724ac74a89512ae51254ab1ca596af747c1c31d3924e2258f25528815aa3a2561aa3051c94a28f755cbe5a3c4ab8e94945d2715f0786a643e839a4e7bd150d14ba49b45da4e7b9947d4c84593244c96bdd1e6d0c792d7489a7214f7ba0e52e515623c8b638c78987518e89112459065951d254afd))
(br 145
(k 7 12 0x1ee939e29d13a7284acfc72c1d160f183a548696b2f579762d448889cb4458e725728ceab3c5ee99039d5dee1fcaf2ed421223fc9cf7558952649d5aab41868b9f8b105dd3d6253caf4a99eae15b338389527439a664ed5058bdc4ec1d0641de210d43d5c89a1b2709d9c9e2f713386c1d4221d273dc94902525e24ec1d6aa3)
(br 82
(k 7 10 0x15a95b5445d4620d5a4b5ab1924e1ee939258ba0c93a0e9c9bd470507f9394b7b8792749ca4a4e50680a05461cb2f54d32b5049d064acac25656a4ce60e2553922e83292bb6a9174e5faf10732268299e4e116d5638fd2b444e5a92a65eeab)
(br 55
(k 7 10 0xacd5d27252638b52549d44e4ea312a5a81768ab54c87d07d63a8493ad5462844aa5247ad4ab56c942764e0ce41a749578bf449d42297174fd338c85dcfd331424e52a4e53b278287d11741a8436a6445d069d08ba4e9d95a55e2d515a99a265193315b4523a7295b7da589ca849ca549ca74276569ccce0a434a4ce45c90626457974d54acade307)
(br 64
(k 6 10 0x13af11336a932518a340696a11161394a93ad557886a5a3ea8493a754620e7ea75ee830994eaac7ba9622c92bdd1e52c4065e7bcb53252c958a5c1d273dcfa4e92796a0d46b5)
(k 7 13 0x3e8c73aa8cad3544e60e928a141dab050a3509320f2fd2653a6a92b4e52af115a3c53228cad22e99a5ad41ec80a2c87508ab8d599a971720a57c1c52d6a7893982c9d0639494ab51704cc95caf71aa568a322cf731e722b4995d8a5a8cad2a6176e5a2a656a31c95889a65caf755cb4959769cc144a899419aa0daa1264959c8995dbc6b25d))))))
(br 77
(br 99
(k 7 12 0x14aa310f12a89b254ac1107a985cbc4a1324325829743e8620f4b51a2c5d8b9838bb6a842c3c4357252a5cab21a4b4fac960ccc1f54210aab08f368faa14094908f36a8442aad4a1831d11328d4afd2264a9767d64c9411eb93a82149d60aac2148f46ae502c3)
(br 114
(k 7 13 0x9192587ac487a1c43d1fa08fd27e8fb05862c50f92a5c58847ac5fa2662ec9792ac55a1862dc3c58abc64aec247679298697608fd404509827d0fd64a64aaa1a50856b065a324a14c8c13eccc2ed4215e7564c943052ec351cdc4b4a323d13253437e832d0c8f2864a2c4a361855c951d15a47a86294fb1960bdc869155099307)
(k 7 13 0x56ac45d98699cdc41667070fa569022b4c152bdc4595e2bc608faa39b8f11e2af1824595f33838274b94191a55ce43c8d5419575d214f17ba5435562608b15da0e48ca31e264abcbb4c86f48ca325c9faed8612ac94ac3fcc94bc4c7e84ab25826a8c91929551cdc78a462bd930799c3410757983339b93735486b045895f07828870b1304ad51cdc519aa1f5821bcff56a5e5a2b48a8971873796b061ef9)))
(br 86
(br 93
(k 6 7 0x25ab125b132862872d5894649cb589be441895a3d4620c91a5a77588a112550a0cac9fe8f12e5585d479de26e5)
(k 7 10 0x1f272a5c7283ba16570f095b949f5894132439ad52a3e49296ae589c9c19d2a2b291c9489ad5caf71561be5a5a9172d45ac1c5aa3c8ba562d66e4dca5c5e268398dca11741c6437a1a3dc734348f8bb2422f43418691ccab3588b9851eb54a838ad4a522e869294360e2d49b9066147b253ea3))
(br 92
(k 6 9 0x8b47bdc99c344191e4f8fd638116b144d1afd156d586aec3ba0e27c3f53e3f48f4ba062e13f073044f92d5093a8f6388f25c8392f3312e23d424fb1c6aaee1ac3)
(br 81
(k 7 12 0x815abe4e51ab171570fa6acce6e3562e27281938e5255ef2b04a98e5d928f93951724ac704a9764b2b37822e7ba0cbab14591731c57d8f2b1024a8f14b58f3761838a744a94325b2b7c9756a8f1018b84ead52a4944ece5f21572503ecdd7623b375ace5ca3951d0fa92aec37aac3de4a6aa72c363c4c4352a5552920d1a30d3a1070d3e48eb1c8ab95621027d2744a503171fe3e93af924a8eb956b07)
(k 7 9 0x495ca1ee89b959257a6437a4649e1a44d8ed50b1174564c972c4d1ebb25a3e5766389bbe4479031715e5752d8b8af86cbd3220cf731c3e49bb1e728a90d78abe0e10f95a2cf70dec71391e32b3b8f94352b418f183abdaac3))))))
(br 131
(br 97
(br 135
(br 77
(k 6 8 0x10ac109e9d1e24844ab045661a855ca2c3b4769e50a1024f4e84a9b424ced9ca744089993d268523a909e572c7)
(k 7 11 0x1154a91541a2c9d89545be49db1c3c47894d5461ab14589cc1445cbc9557cac4ad2a4ed2b2858e0ce20cf32b4f93321b3b21b43162508a13ccac7ea0d16b90f99992f6384abe49f0959c8c18ab1e762849f21ac11029d06f1e52aaf12a534675450a214f2608850de2ece53a2747976b1e56a7))
(br 120
(k 6 9 0x2bc21aa124286ae441acd173304fae4b390bdc5c8b99db1c90a0a588de14e45a854621aa116a4eacd5e5652f4f50525e82c342148d53842c3542b10f2534a6aa30d42ae58f2b)
(k 7 12 0x115040c5656af1368ab1cf714e3dd72434f750c8c246b3578f94ac91ae491ace66485eeb52465782c50637a148d1064e4de9d638b37b89b1428b1369f0b945841b1d37390af41850cdc578b9304a163a0eb204e9436f63a0c1dd8e57cdd260c222d0b6b03aa553a5c983593790d0795cb1ca376cae6705)))
(br 89
(br 145
(k 7 12 0xf11023f45ac853a1e4588ba34a75e34b1aa7e8992b478b564226497cac569329b9c85a93a4c95b21132a0bc412b2b78b5696af12f3555e524e52c676274e51322555a2b5aaaf4d85a9e2a30ca48936990a4a45e272ac455506d545ccc3c93a264ad3555e7293d23a9d1630d39677271e23c4b25885aa6422d3ae5a585b8fe45d2cb19589c9caa13c536f7)
(br 137
(k 6 9 0x4ac95c9cf71534ed1d3b546475ef4b2561ab2b6386ad05390d57ca573d2729d93c1412b93a3d29519297b84570ea5282951179e9fa8ed2d8ec9)
(br 120
(k 7 11 0xa0a950514a2549d3490d5884aa2d294ec82a97173d97427693a0ca73e96b4d12a284a5254ba07b2ea54a53688b14aa329641bdcfb2509da2cf741a4a27b3b22cf72bd2a99106174b1116952958e2755ed5)
(k 7 12 0x1333dd2715e3dddb4b2667b88b0956aabc4595e14ed54ec84f7a58c73dced06f4ec86720952e4d5276826f14541a025cad43555ea70fe7b8d557c964f0512aa88f272876a05291cb0d519294355e52dee4052528c29cba9c8e592a447b946a522a49d152ea72154e592a558ec9))))
(k 7 11 0x1294056aa11822dd4252c9ca856af924a8b9822b456be5171514093a478ff3b49ca75432b5aa545099224a90a3a24653c851d27d2d6ae51923947b9153dcfa4eadd42c7146879ee908275830f7c90f304c9729050792850a29c81295822856f0f0fd47429e3a7d60b258e9b)))
(br 123
(br 137
(br 89
(k 7 12 0x4c9daa13244a5426487b5aab4618c32654228cc76489955ce4528a55955d52d1e0f74b23d5a519392b4a32e41f69651b1d422643d8e63fab55623c4791d4caad6b2518e149a5c75232a7411394eb0d56fd)
(k 7 10 0x186a1182485255a98611b39354568ad87d0c6acad3628cd51414296a51c945064a23dab2155a54558b5050ac64a5aaad5a25afd1432521e8c83f4ca9955b042756230556c34db944ee72274a1618b71825bc3c08ed2cdb255b986a14d8c12dc5b842a8e4a4752527210b1dae88319e6ac36aa8556c7))
(k 7 12 0xe50955693915f25508579aaa12b4ee1825bb95372b18231daa20ad521ec128c8c89d39460ae61f434db0c52cc916a494b555c744756a29a41a04c751896a94419f56e22e832d4ab56c64294b57881f49d41ce42d4a592bc5460fb4d1572514a4e8fb395bc16562dcb916eab1361cc9d24af1489531429d3c656325174956f051418bbf646b3))
(br 93
(k 7 10 0x15ae510d8f93922e8fab5ca830439635728c47e8258addca9b117568a135445dcaad8f85322a86a8c869f27298f1f4dccc41946569362328f16f3d0d563c142858ea3a6887be4e514650972c79ccac569425a9aa324a112da7a662845f23d6aad26622f2d56bf5ca07d50a8cd53f58f13)
(k 7 13 0x10d3944a8ad16e9b72d04608879dc8b136e57eac41cb4316272bf4c12de1e4e476adc2c66672bf41ed4e7690d3e666c14b8324fa3254ec12964b90630592b763886ccc214733b92e608f95b85b982f99c92d2670d7ec3c60852e5aa77eb1d5615ab50b7508b512e5a992c153a0414f395a8b53249d8ea3d9f29760a544fd2e8b8c90d22c9420c74b53ad672325fae512d25ad5157395092d4e4fd53b1d4713))))))
(br 99
(br 121
(br 89
(br 100
(br 74
(k 7 10 0x1831745460c9c30e5e30e3649ca730e0629cc322b2583d344bd3f8aa3611e1bc35b0e7f4b899272724ecc38a86f93d7c8a94e8ba4b4b83cf49ca362970b1ecae8aa5d3064e45d2f18327819f408fa994f51cfe2a4a44bd4f51c6e06ed)
(k 7 10 0x912844bc61c4e5a7e895a2e4960ea312254cbdda75035c5d079e854c6c54c5d0e10ea910792a0285a5e5e1834b25e49696a0bf44fd4222ea4cbd3f4b88f54cb6267d0fe1257ec6c53c9c92c1cf6057d2e4f2514689c5e162274f2ba9e9139688b21c89a3dfb172ba8a94923ca4d2dfa0faa92174996c943c92d5255d22ae52ea9e5ea5))
(br 140
(k 7 10 0x952744a9067d1824ea9c92a830128e92947a7a831312e1bc7f2ec978989d44e4e9095f50ca5d3e07170fe43880a26810fa1754ea59ca4e0fa8112a5d08b368fa5355d2ea962a13a4a9bc4e974871dab1216814b850b5495115a6aba11696a4f2536a9430e024e52789a75572f)
(br 150
(br 80
(k 7 10 0x49d2f24a97a031b1252c4a30de579764e1f49f974494a72ea965f15052d875b4067e2bb2597c2c52d2f15ea39286b2ee7a1fcaf958a92ec3e9aa2ecbaf9a7c5c4f4d58b85d9566f16e7fa787d10e174812dd2f5b23a6f0de1bdaa5b9fe7e0ba9711653aac54a7e8a9be5f13)
(k 7 9 0x45480cbc9782c4bf3fadc2c4194e2fc5c25ec35893f4bc5baa4fa29647c5c56e8242d3d2164b61cfc1753561cbd3b1314f4f4a0c4cde14a4ec4d4e112d514e8085d4d48b89a7421c6f22e4a53a965eab))
(k 5 7 0x12a475134ea9c5092a2031d12b0b44d3a6f1136a8fd4a893c2c93c4d3b2f))))
(br 83
(br 135
(br 137
(k 7 12 0x3048d18296ac41f48daa9429325e1ca7d23445586431ce7623b07295152423f66a24e3ac1a59ac175421264e94a6b1827d11d8a9f2a1208839f2b11fa3eb06f21153e65eb147a2c3e542648f93554a4851d22aadcb51abb135a5a6e274a53064e4952d12d20a948ea5b153e542ab)
(br 173
(k 7 12 0x1f4988e51225492f2d0fac158a0c1f2a52748d3c88d588d54a85f10ab10e65d06f428ba7950aac468f2bb0852a51a4b4f22349d10a528a51ca54bfd1ab11fa134794ea56623049511ab13e9ec5064a9891911a6aa2f314952a1f21ca9399a771d2a27291d998e5a0c947e8833e8ff46cc4174e64b9532d588a0d2c27ce737292236f23948d98cee4210a4693a3e952ff2ae5e6b)
(br 131
(k 6 9 0x8a8e58ea0c304e54c62a2c63a1dab12343c9ca4843cc758293a59ac524b18e8c925446ac6621e49d2428e8c997a3c7293a7d08d5893a5299331a59ec98a4a1db4b8ea4214aa12365e8b)
(k 7 11 0x26ac123a46cc429b194954a465821168d2ac55916a18a830c8da59ac8b2ac1e53a7b98a54566664ce32182ab1ed330ed3dcee3a2831592838a3446a3c548c17c9f40fa8b8aa865a22c2ba85458f67910a52c7b22cfa8310aab0d65591652ca53fcf68d98ac42c5064bc595f254663211519894a2428ea4c4eb0d834b358a53e410a4193b04998b1b588d23a9da5cc4528529e44ea56627ca85564857737))))
(br 100
(k 7 11 0x29e60c0c49d2aff4bc5d83ed6d2e2548d9887d60835a352f52c5c1ca5d9788b9fea312b5185d3d9162a4d72f468e53052b1527a35a060f67d92847942951039d94b579ca8d8ac1c8a84b5572f52893b9460bf43fd832d3e852bf44b94b2d12f9691672c551b13)
(br 140
(k 7 11 0x14d12b1512745e9622c4eaae5ea522e1f450a345d9563ca9455a74c19b84aa84b10f2a50ab9894a9d3069f032962ae5e4552d9d92107d2348390cec55cbeb6294c109d9894a609ac7d25aa195bfc968b123d2f3fd2e2772108247cb549528979fe6b25e7f9067d6083fd423fd067d25a4b65e7fa362b13)
(br 85
(k 6 10 0xed98cdc609422766e97c742365e2c4174a550cbe5b1511a6092d529370f9294c193d3c7ea8296cbc4e91aa0915294c1a5bfcd64b47e84196a9496c5493be54313)
(k 7 12 0x11722f371174793b08f52a2e5e1f5ff130a51cb07958aea4e729f44d53d52e06295fb171fb1320e7cc74d614b1744d764bc28dca9386b22d5b97a57150528ba733f6b6458a595851a343e4baa55dc5c4b8bb52852cbc529caff8ac4e5aa1)))))
(br 80
(br 131
(k 7 10 0x44ca322e92a4c12a6f49ae440d27474fa24e7d92ac458946475251711fcfb2735adc256953793e81b0c4687d5b95e2dcaf61b244987d1272530cb64545bc7458872d6d6f2530cd629b25162294934a8951f45daec5449c75170f)
(br 137
(br 97
(k 6 10 0x8a97c7ca2a8f06f23e2b2f08d8a8977e8da9b844851c2cbb3b9bc1bd7625eb65f1768f96cfc969471ac8eaee7e2ac9cc75f25752f14f9cc745d8bb46cb62b0f)
(br 69
(k 6 9 0x25aff2727e91b8c87faec7fda65aa53e447562559194b5417fc5406d1754a46aee5b3f14a4762a25cf924a96a3b15588f90ae49c55562c4a53e48d475770f)
(k 7 10 0x283153e493a5b2f4fc3551d498a525a72c55562951d5dc3c4bd3f968d54761e2ec96a1f5b4545b88d5dcfc5d956f9a09bc4664e135a8cdc5b977417e835adc9f92ea90fe47aee5b1722a7c95224c43e2a7ca0c8a9157fa1e9f9f26b5b87fa1f5b4549ca4a4e5595065a0fe4badc938ecfd767d)))
(br 149
(k 7 12 0x4947eb0c7fcb427e979473780a071d15e28c51b0e7e30e5f0b0de579397f8a558852ce65f190c3af81b5566195f2f8ca5b1506d928b922aa3378a505d58c55163f50b40c4692b1561a3c8c92d465fe8b87f8baab0d63fcaf2ecf4a344896c5e2a83)
(k 7 11 0x36a1e1b62e9317245d0f929ad0b2ec1762a4be168b84aa949f0bab187a2c11a7c9722e62b0f359764bd3f11938a4a5c92b0f85b0c36a168d86d9297628c46aecde036d2e1e819ad1b0973e55d4ea3a36c2c36aed86465031fa4f60625cf9a5c5c40cbe3f5031531730d12274a352c42a06b17cc6c3e93a4a8c31f2391565ba469610af912f4158c3d0737))))
(k 7 11 0x11a2947fa5cd7131fe9ba2627caf3fe86830ed8a91730ced4690b2165dd0c61a828ac4d2e8f09f0ba97304d6486aa14abb097a94b28b14a49852a2cc34694123b254b9ac4752e548c34ea0e262343c91a8b01e63aed3d92f23521475174383876a271541c4a86d1ed4a16f41287194ea5c8391d1b4ed27507a08933b5073d9e444c90a768210790a2b6b51d8620f1d2731576a351f0f))))
(br 129
(br 83
(br 96
(br 85
(k 7 9 0x47c8796b51e3e97c744de628790f8fbb458a0a27682a7eae19e5f0d081339924bd1f48a9420b0f3d8ff2a698c3d1f339417e882a7c27ea619e8f1fab886a630f14a4c61f5512248513411024888133c165e9d)
(k 7 11 0x23c7d4989d4fa0c4a90a8e92b378934889b294951866f4f847a4c4ea7d07050f61e4a520e954f883c74ed4343f4f2a51073f4f295058a0ee27d49895a14428fa4d8f69706b25e9b8e921769354a8fa7961c3c7f9263d85f47d0f6187b978c30f68c9f44ed2f3d90f4ed265352f61c352a24d4ac9))
(br 126
(k 7 12 0xc34ecbb1174bde22c61e649ec10aab095234f70f588951568528d42649545d93e14b3b498b311da0ac41ff13a0a955622620ec31ee5e8d226a56481ed1a52aec97aac1ecab8fa5f6b28e1eca5979137fcade22148d156a520e52c4c83885234f652ac455a561e670a111f80a95562ac619ff2b0b17fa0c45e0e52a7de241cab26ab90f6b1262a587847e6aa5649e423b4155833aac11b2f83b0e1e9d)
(k 7 12 0x2fbde9ec311a7b93aff07b2ccf98287b788b321a7b0f68d64cbc10d1c53f3b45d264ad0111a42a7d8630c61cbd17788142552266723a799da4c2548d214aa2845883dac4a197a34ce2764c65f1d173213c9212a65c85d2851b2f4eb0e1e28c27d0f9d88ed450f979ec23e879eca34a8791ee979ec8ea5ea346b0d9307)))
(br 89
(br 100
(k 7 10 0x14a1d5274acbc1be2e0de1ec6f76a565ea307f23682a271f2272f15d50bdcfab712f50844e5f4108951c5d4afd14648847e2649d1397a5cfa4bd1722e49e1628c42ebb27979bc8f84bc7d2f25b0d2ac1)
(br 120
(k 5 6 0x22e61c1c8badc4a8fa619351431d8bbf43790b3e98606f52aec545521075150c762ed5)
(br 130
(k 7 10 0x41a4c8ec5c499173d8deed30c85a2e14a7d3b48992a6f97a8c93a2e0a0a0cfb4d8f8a9274a544c3f9dab997adc1065cbb4c3117419bd3a0939ca566f30d2ac107b5052a2565e254930ea33906a125e2dcb62dd2e42d2f379069d3e93312b2b1424acbd865049da368312e54436d25522927b5053a04b20eb751505431d2ee2ed5)
(k 6 9 0x33cbc2266f4eadc618dec123a13b139784e92b1f61b545187ba26a122ea51868ba756e45cc31138e847a4cb7419f41bd1e9d6091f4cd4f12ac30b10a3baa863a404834ec5dab19))))
(br 77
(br 118
(k 6 9 0x26e8552c1412b1554956c9192a309d438a5558a582992b71154a8f20f69528cb764c1c358a520d0e3c8529072b12152c7e0a3fc486870f2424fcdc3c93a4dd4b1f5584ad4387a3e5ba1592c1)
(br 97
(k 7 11 0x8da14d51fa4de36bb137339378d8899b5eeb720a3c60e519fa434a1127052428ebc5aaa91194163643dfa21a90bc44a8f30f83ae49b937979052acfd1f2d510e4ba0ab78fa0e4e42de56fd16f0787a748e9461f56e11a8acbc3cc7dfa1464aaa60ec921e1025bc3d2e26e1ad134de5e4de1e4763e852269ba3e26f2f87a755611311f89aae3a8525592c1)
(k 6 11 0x4fa1e7fbf47fb54405131773747d4264844df2a14e9eeb708590b3ca961e4bd1f2dd92c10f1325fe21e64cbc5ca7e0e6a90f3244fa54a50a6c3cc9529f58333)))
(br 92
(k 6 9 0x10708351b048da263051e8388ea5c4ea0c41e3aa151878bf577171828384989d41b060aed08fbf52e1431b8a89f11e976088da568f27c95bc4506569dc3e0ec3)
(br 97
(k 6 9 0x12f1fa2ac97156f96a96f1f0f96a9461bcee3f4d522aa32dcbf131fa8d83693b2b23e89a6f1b5b88dc4c46e1a36cdc46e6e89a35768f11dada264792f9584f91f378d90f27c4aa3c64a8cd707)
(k 7 12 0x12b1ff134bc55b55070bb20c28c6755cac19d57137e8a320c9725689aadaa0ba36a0c2f9072b13a7e97697c4d6e83d0443e0e6a96e21c95bfc7c9feb11077badd46162282ff89bf47fa8c4187fbf626b75d9f49b96e4548f26a8ec4dfa2dc8ea3e0e1f3131138ea3c8e894bf41ad0b1d64c1d4608aa628d23e6f1b0a54d66e518a59e8a589bf57717))))))
(br 123
(br 89
(br 85
(k 5 6 0x23685cbc929871f24a8d89d89adc2370542c61c4d3ac1)
(br 100
(k 6 10 0x11f4ab0429c83a569649a2e083549f56f2b054a96fd8b84ab05865bc4c8b9da27a956185ba2c5b9f44abb4c39c85b9f44787d7ec5c45d064abb45b8f6c354c6c478a129495af88f1224ab06970b)
(k 7 12 0x46d1728c4762e27586c12dc61a1651917202465064752f45d198d91d20e267d0a946636c35ba844a98210b479834b278e607d95add4212ac11261f56f2b03b51ea98b8a95b8a961c6d07052264752b8b9468396ef1)))
(br 97
(br 83
(k 7 11 0x2748d5492a7b87b544e51d4292a1f49d16b4bcd64d935395568587b044bd21788834e52547e0a648574fb2f87c1c13a8e8c98fb060a2628f9ec47cf6d50fa4de628fb061e0a98ec149c850d7476aa63b0f0a92ba549f63a8fb260f3b0f108d8eb250f8390f13aab3258313)
(br 77
(k 7 9 0x262ab13110f89cfd6ea10818796e2dd12b921e828ab1ec428f70f7e946226ab226f1415aaa90854f8a123eb9106a982892a429f788813b43b4e224d0ab909d21542b787c1c2768523a254853cae61e8288f84f87a744fa1e43e3e43d1f89a1556c1)
(k 7 10 0x16e8911b2768dc7ca1a3e9d41b048589f8d89f20e3e2349311f9da0c4a93a42a2e1e78c1c46daa262fd0ab44b544c506b78f8a32dc78b545b9aa368bf3f898226b7a09ac4761e8b08ece61f1b146504d615227d0b1d859173f10b928358b721e5d41ced0b8ed760ea1)))
(br 133
(k 7 10 0x3546aaaca314645a3c9f946295571324a24a6f519170708ba4a76a951e20a8f6092547492a5623e3b053c60e4ad0723af11418ea8546b9182468fa23452a0eb945824dcab92944092652a84305caab92887b042728f5ca344c52b60aadda9b)
(k 7 11 0x224a520b070b98299241d433911a3ea6e83850c1e0a64aa4495064052510a834494a3042950a2568fc3d0560bb536ab1927881be7ea15b864cfc8f294c18b8a5305fe11e529820a760c3e7693053c3d417e9aa60bfc43d82295e227e23b0fae9f542b74d82a63b2514ea0bf451d4137a3e5061ed506f6a9365049db554ea511f1faff53b055713))))
(br 137
(br 83
(k 7 10 0xab0ab5299c43c894543c51533a95572f07d295922827ca74fd10f428fd324ee72cbd56c1176d51923ec1c304d54981bd2241d067d589923952b464fd4bc4b672414899586b64aa43e48954aec8a87ecae0e7ca851aa3)
(k 7 13 0x3544cd418a81ae7a8d839f21f52e25cf94ace55896ea311a8d87d5b93927296a6a8b45c96a6b417eaec519357e8a322afd45aac12e52bf5761e25b2841e26b529bc969ca5da5c2562a83a0d46b908d5190a608d5043a5d46a9192c11fa6a8369f2a125ac95b89725ac960d04fa3f4d5082a360e51852bc5fab921e1caa54b87ea9592c1106434c1176a52752e64add169b))
(br 93
(k 6 9 0xfd2dc5b842c6cb714658bf6568314620dfab92663b4fd35452adc52a8e569b07b29446a8dfa41490a95aaa7)
(k 7 12 0x378fa41a0f0532422e99a0d121ac82cccbe11a5c4952a67b0583a8447e6676aac83a32829925588310a5492ac91269988310b339587925686ab76a6c225468fa0e41c83a8d72254a310e4a872a5cc9182af182b9a187899283d2d468b0c9519aa25b0f21ac960a563c60f3320e25aab43cc960854982c951bb5370b))))))
(br 97
(br 123
(br 89
(br 91
(k 6 9 0x48d2e26592192a9285da7502268b64aa422681d2d52a19481cd3220c9954b24a18d9f48993644e3609f132e4ea47e0244c9cc749f7888ca0f3f47d2f202728a49d4e5406832323e45c4d2e9d)
(br 96
(k 7 10 0x7e9d4a0ae441a3a2550b3aa743e88d9fc9f2165ca5d3b1912a1d4a5a168da0d3b0513e8e89f2047293e955c89f4e88e9cb4b05b4fc0e36b511d465020fa2f95e990e63fa544aa7e36c909f204995a87f27d3aab)
(k 7 13 0x12329c142b527646af22e8989d8589d9185d2168ba0433cd4579394bccf235082a4ce7f27c95059cff234e92ae55591b12e7d236a164bf45a882992952d68a44cada26a4a5f0b1ca29d019788b83c8c91853a029797c144ba0697ad53a25c53cbc8590140e3e9f5588ec4c90a4b0778847cfa4a89545b2452e5e8fad4809493c592af09d788b564a7e3699)))
(br 83
(br 129
(k 6 10 0x3c5234dc55a7ce523ec922623497284c99f93797a8c509e264adc3e8ab8e88faad3e2adca1f592c104691f4ec06467891d08f9ed1a4aca59307)
(br 114
(k 6 8 0x43ca33f41f455a161ec10c98b8989318fbf498a3e3eb061f3b24a17255a5dfa0a8a063b0f102c92ad8313)
(br 84
(k 7 11 0x4bcbc64a02a313f8e89fa2e7b87b548b99287bf44be1e4a5922730590c1c8b883326b68391716f534a487906d541c419935b3d8d541d0120f0f4dc8c838a9a7464ca49483ec764af123a4fe1ed53d87d2470f23af14dc4c45c9fc4e5a22e8313a8bc064620e9d11a42ae49c8658eb560a13ab711a5cbf44e973072628393f45d0744d1f3db561e3f494c1c949ed933b)
(k 6 10 0x25d193c52332443c7ec04f74b21e64cec2a69d83982246ab235aa8b891bf491b560228cc164a542ad0a83855a758210a8911f82a1ec141e769f))))
(br 77
(br 114
(k 7 10 0x91c2c3056a9f13e4c891ad4975191d40d8337013d72979f855a6e3eb051b16b3f3fc4c172977e89abf51d60840ae45ca7c5a8b94bade86264988fa2147d8eb066f0f1320819d89d9ac3c2756221573237e88ea46b9246b56085c93a9707d81ad56f1f)
(br 129
(k 7 9 0x35491c1c50a0a47c7f5c89d2e4a15b9230ed54cdd1333ce427ef16a9822e46a97237c8e0e17307172c12525cadc82a46d58fc748d8d5898b5038ad4df23838b526455b545aade3f011aa2ac8dad58226455b54b716ac18f85cad490bc60e9f)
(br 144
(k 6 10 0x2469faa54347c9f91d3b5829f0b9a18459524f96f3113ec18dc3c6a91b3f91d1e3399fa3e3061f1308fc6e0a7887723b2f91889a7454bc422e46b911a5c96f1b8785abc45a9e21f51d82c6d3f07)
(k 7 11 0x1072269193726e6ac4d075092382ce483a169f1aa859253f450b56261aa6f2273783c744c8b97ec3c5091f8091b828971466aa86261e27f0ca9911f558ca508a1194be3d87b4bbf61e47c3f50aa110f4150a6aaa455b053f35))))
(br 92
(k 7 13 0x27dcac116e08345adc354b728cb22dca3359fe4628cd5106b744848d2d72bf52e2ac9760c4c45c48d2ee57e8ab27e9f20641a5daa2ac819ca972768da061adda9f608509ac27c8b8b89772a0d6f1f12e789258791d85841adc87a542760a9f21e9193927c46c3e868fa2e422471f24627e528ea860707)
(k 7 11 0x43cf6496761399bc76170705f918fd1e2b73565a928fd28c78adc21e37dc4f6d58ec4c8d846dda7ea14d508d9edfa1ed1b5b90f6aaa63e3f446cbea3252296879ed3a8dadc91b56273503daa53b5b84bb2480c8dfa48daa3f4a3b547ea5c3d952b789c5c8d8ab6a96e2dd1b27ed58991b1390f637cf647011553a9924fca44a51b6486aa365f13a8d9ab0191c760f03)))))
(br 135
(br 83
(k 7 12 0x15390a269d0a7c542763a90c1c1ad3a3eb060610a3eb04a124289a75f28113a26cab9788d1569d90a7c324e63392d19e6e0cea142841e4281242b9468fd4b48d6a907226f908d35cc53aa9085234485f29d1834b3589dc4cf612f372e4485f213e629d4d89d0b142a3c4689d9bcc556e509d2a71541cf9304d62629aa743fd4c60b54f63b48112e9d4d87939413e629d25d5695)
(br 77
(br 91
(k 6 8 0x5c9b46093af90d6e509d22a7d7c89d72ac49aa3b131621b572394b94e812e613e87136a3c9b88b38a756b21)
(k 7 10 0x5cc0c40ced5883cc85728b08122a60ae44086d1c44ab05731f438c116a60c841fd0276a1c4296a5c976792566e1218fae60e9f0e5589212a4728e2b123e9525a9a9214d6df134e8f939503558f9394729525891f42d2b3f12a58a3290c0e6e2753f09d2786d2748d45c849da6a858fda389aa2d3f8fb941db598fc0d7297))
(k 7 11 0x1372dca5a2e2ac4ba545bac446d6e4bcddf28310a5d90b2ec4b9773712e8aa562e25498cde060e6872c458c7ca596337255f28f0958191d7cc1c4d42ed6f1d7cc4c3694212145c1c8b89aa431f45a0d2e27e9a89ab052a276431f117074f822c90aed3f3f22e5bc540db1f819133f46d2751623f0326f174a8fd282558f65d1b49d72a5c16a2d53b2145c1d1eb9)))
(br 131
(k 7 11 0x8ba5d030b35788f2dca32bc4d96623d2a48572979f8f927ca115e4ba544fae6662dc9f2844bacc4a52e95121a492f809473b52a8f13e174ed4bae60628d3305ba6e43039bad45195e12aa929caf99826c954b89525e8d53ca606c9)
(br 139
(k 7 11 0x4c43557685c7ca595b52d1385acc17640a9d1a0851f48d5da9c27606b34bc642de361768f29e060b72f91e4fc0e322a4972ec25d029f10623c58a0e3e20ca5b556613a6acacbb53abc5795b8d976b796a841ac3e53aaf106b750857c5481be49717681add1e0f21214b4f299a388ed2c4bcb50248447c54a5c6cbaaf59ad48f91e20c41c555e2a4972bd6618246a8caf1464dd4b819ac5489746aed4ec9)
(k 7 12 0x9a84552a779584389d58cb5f2254509dc3e53f85883466368713f85a5d6609d13ab14d972970f95d8a09b438ac606b50a925d66c915e3e5762a4b325af98d89bc6c5992eb181a856e1f3010b112b1932656af1f2325cabb060bb4305da468b34e89d4ad05562c4c1276322342ad2e9564c0d4f1f)))))
(br 121
(br 93
(br 83
(br 135
(k 7 12 0x791724fc5c4ce2a988a59ac0c5aaa42d4d5968ab56be49a9512bd534b06a9dc8ea2df3130af46860aac46ae446b54ee0b93554a469ac7d1f28f14a3e8ab5691b1f458a510ab51f45c9fe7694a8d4f823cff3565a57a355321)
(br 127
(k 7 11 0x2672322a2865b4b0469434b25e5b131239ec0c4cd5648c236934b89c845a9354549bc5e7a26eb508946aae429f192262c91334863f2d1124b921468a14fcde2e14214aa18fcb42e94b46b262a4b4304a59691b4b89b9496a62a4a8a81945909135092325b155a828d1b1544d92a9)
(br 143
(k 6 10 0x13514a6496b033e42e4ab819039a85ac0dca0d54ba4655a946a9562acd591a35f33d25a4d5664d552157157c85291b2d1394a51ac972c4c294b93552e294b3173153e56a08d2b52d45c4c56c0d5721)
(k 7 11 0x4647cc55034847cc4c27c8f9395e0e66a9fc9f2beb625b3d064cf64f5f17228dab230b91ae2a72896c5552325674ba78648e527d42fd064a24a53050f039b87cb9491a5aa91aab30a5599422866e22d2d6a9fc7c8c959a3e2717))))
(br 89
(k 5 8 0x791933d4842e4c943a431f08f2e4d58c85c87d4794b250ed47a656a354b928452b255f17)
(br 77
(br 135
(k 7 11 0xb916aa91fe478ed3f573033e43fcb92333781896c6df2b11258a9f2496367f843ad445a3423516975c8ed1dac12a44b4a55a85a9c485262993c8ed60a7e6f2108d5c8ad1b4a52dc971824cde5fe2c51e21d521e48b46df313)
(k 7 11 0x4844b92346ac42c6822c54264858c0c58b945886d43be56ab706096b038c85a85cd04b59e8592a5630309f509925a8972d562e508b4b915116975ac863e27eaba5c25a875aaa40da8725a975ab9626ff))
(br 71
(k 7 10 0x7cc95012be58a97171253e5630f11a5a896be4e558c7c1ff3f2c53e54858adc3f446cb62eff72cdc11b3f5488bcb5ca2d48ec3df3132424662e2a45abe4b11f321878f93944861f254063e1fea91fee59b8e516a3fd2e878a12d55272cfc49d6a2832112e50cd61ef989ab422e3e2d4978b88bcdc25d17190f64693d4dc4fcf646c4cdab57f85587fa5d628b11aa916a5888d90a7e1eb9)
(k 7 10 0x27c729f226eff4f9350ff3fb9455be56e6b1fe2dc9f81896c6cab7c93725aff72ac4549f20ef033e44bb9562022d57413bc3c5592eff90ab42353e28458a5c90a355e2a4ab1165aa2e909ca970da4650f5287fc851a2956a9f35ae44748d23ead5c9f212ead284a90b51162fa5d5a25b1750b95fe1527cad447d0f7caac8b8572371d9f92724e87aad1b7ca856f13)))))
(br 100
(k 6 9 0x3953f1671b20626dca2ad6639441d5222d4e59d2cd28713f4584bbb4a712e45ab55222c45a5255a5d67131077294e152ed14145dfa76a15423b566a3)
(br 89
(k 5 7 0x46c9d04b67e4b63f134ea5c0ff134e92740e3eab)
(br 83
(k 6 10 0x1030b945c3c1fe7d7286b4f8879ad0241cff47c25a41e4353394fa484e58fc3d16b51ca24289be498b961e3fc43c7e06ab)
(k 7 13 0xed072994819b92d8d9fe7d27445a2f1908b9c5134e88fc4dfe1ca4fd04ed45e6e970e54c91623e6d76aac8191b9f95e4f8e50b224c9b95cfb217f8b123b1308b89a869bc861e0e2b12429f08b8792d8dbe503162e58fad476a8223e8b45e323b443e26839418fa2d2e23e8b3b556b9)))))
(k 0 0 0x0))))))
(br 92
(br 131
(br 105
(br 114
(br 83
(br 91
(k 7 11 0x8ea5e16c42a4cbe4844e91f2f08f5ad3a49c14e613b059389d0fe82a5e8525cac4e92f414fa1f49d599194147e9e54a8b10f23e422148a85d909f43e9214e890cf4ba79a093f1627f8b89d22cb5a3c86895b9d413ea4e0aeb)
(k 7 10 0x8b23a82a42e704591f3d90bcc22d5a11747174759bd0ab1116759194849593942c15ce1f5190ba1756a534f32179a9421ef307d2ce8e408429f54b2f458a53cd0d4da1c8ca569092b21e47c0e3a15a42a6c27e799285d0ee9f9f642eb23a58a421c48521b0f82cadce087a0c649e95a43d413ec841f54b486571d798569193e87186bae2e93))
(br 91
(br 69
(k 7 12 0x21b231632517a368fa8091f45dfa1faa386da44e87ea424c63a9d439942c60614a6d1341fd467d8a83ea8e022949d2b4519f643410ad758b343897bad471906d12fa3a3eb34b86f1fc855188f8fe7f9fa8323e5062a4be32356427d529e49792fa190f1fc9c9dcb39185292c73958a0a2f2b08f4e88acf4fb2f7581f5fea32a47e92f3ea94144fa3892f32a766705)
(br 117
(k 7 11 0x51d050ff2f12e4e96613a792de9e9751e1461767b191264bd471504b9767b2125624e4e4ad21b69279ec14fb4113a17c7d49ccc25c7907f3ea8e8207d29966970f22ea3e5f2507f518484e67f4e87f4b8b28909f6825897d2717)
(br 141
(k 7 11 0x4f48aa429ebfc98c750513a13b05478485ff3d474b683f974d59ec14fb4105f9183ea8c3ea4c3ea760a1533d1465493b050a949985ff331262827d51943250de081a74851867e932f89d2854f03e94341516bea797c2869e833f939505310a1419263fcf5ff17)
(k 7 11 0x246533f87d4989316629a7429a866648d2f48482c7c2150e518a32760a0be9330ccc142fd91c96b647c9091f829f47e8c720c537fccc2863a97c9449a3e4e4537fc5e967b0a307f51a0d421053e94520b398b9fd3a4752114a4e8a53ec143f9523c94325478af1dc8297c8f11e28d05289052f9f5272b))))
(br 73
(br 71
(k 7 10 0x464959fd2d0b27e63c6d2b11d8d9d685875a3695a8e827d03ed05ce51c3c92a308a33ed04a5c75e61e4a1464308a33ed0617251fe8590b8c885cae0a27aff1368587b42e7e35656f3908a2a56f340e3ab5)
(br 87
(k 6 9 0x50420e9610717758a0cfd36506573112b4ce0b0d10d3a8b15e92a28699a56e72e842e3220e8295569844e88ea7a5d4085d2b52ab5)
(k 7 11 0x8597c868de5aa6c16aa0bfe362629095b92cfdd60ada09bc0ee871e63a56ad536e71fe45c484a7c5e72476827d12153c3fd04fa37c961649d2522a1e64a27a7d90c5dd648c48cbf4f242ff45a5c3d88b1bdfa8586f798f341936274a0c6c1f6830b22c286368326dfec7)))
(br 67
(br 77
(k 5 6 0x2d52511ef30de3fa1f2324648d1648c6acc5215a88b284339526ac3666ff)
(br 89
(k 5 8 0x14149457ccca58af99cbc57c8d1b22c1f51d9fa6653423ecf25809394cc50c95fb0b)
(k 7 12 0x1f5431725e91c941f68223aa14362e1fa3ea864b0b0bd2747da390d858a0c2dfe25f0b2fa2c99a5e91a9611e3fb9c4c5395aa821f4a1998feff8d9253f49296aa105d4756a16a5d92a3c8ba4b0d0fd9ca5e29f394bd33bb8794148e9ff412c9f6161dc85957a594d16a3020c5350ccc9296b5b3d892c3424a5d5aa3e16af)))
(br 82
(k 7 11 0x1066f20a5aa6ca095d8c8999ee0a7eacc8c8e782885c6485c151639c0faff51c54859ce7fc848591b7f8a5acd2b1667d73c168242cf327a79c847fa164f52123695a7b3973c156a8f0ff48ceb42c7f9150e7b3c85d6416167da082ba3f2f2424c5fb230dea0c2d1623e8b11f8c91f90bac8aa428cc2e2e9707da0828cfb418a84ea2c9b1f60a1431526685c65e60de98c8c45bfd0b0a19cc5dfac7)
(br 88
(k 7 13 0x2540a59bc7ea1a5d8ba0c379ed3a1dc2e9fe8310b6a9bd2aaf0ff418c71bd0aa3125799fe48cde1ab21495ce9b246859d6174869bc9ea0a1aa799093186baca89427b8b8286467b1430b0ba3d91f4dbce4a9725e24af31e72fa382b97e4648c1c5672f37898a72fd454a08f3217f817cf7232166f246f309d82a2a292712161a4c447e2f397ebfd8e8b)
(br 94
(k 7 10 0x1747b578e759a74379168f11e7fa269b07b259fe37919409171fe9788cce6168b496264f4fd4648ba8321242758979f4a93dc94ba1bc858deb33ca5c23c8b1f61615e7b8b82fb1caf23de61fc23d0b2511e3f9f5ce4c48a9f4988f28b7f875a5639cffa595c3ae2e7391b7f84ba6e467f1364092e3cd1e1d68dd044d90b2573d1c3e95e73cccdea3)
(k 6 9 0x1453ae2e45a5c25c9ea42958b96aaf089a3dce16aff16ae74d95e2b27383ec85fe486474126290c5c3cd0b3788bd2d3f504ba91c952e7b))))))))
(br 134
(br 86
(k 7 12 0x1d43aaf546116d55894411e35517217f8999170b116ff12a2de8b1775c640de53b54ba07f9251622d4e855883f4eb5792f1722d2a8d22e22e5e1cebd12f4cd174b88b5b94eb1428215471729c2c50a162b73aa2e8a39c97adca287f5164697ac64a1bc579cf232670b05d1bd2e1bc9357c5d2af1)
(br 135
(k 6 9 0x61a5424d59618855bac4355624cc4995e4dcc52b2314e284f6274a111aa745811a4bacc55254dcbc978c34a9aa2f4959289fd654982b9c5b8b109d47a55865260aeb)
(br 142
(k 4 7 0x7524cb74e9ab2118614f2f429ab03)
(br 120
(k 6 9 0x2bc39c8b82a9cac842d152591ac48baf4539364e92acf09d67842b3d3620a855386f519114151ec322a928ea28cb14292542ca2a4b174a94d4f4539174527492a560a93)
(k 7 10 0x204b59bd0b2d2c322e9312a6a89392897d158625e85162d5538aeb552557c8c91a522853197adc4984698c46a4d5e4144aa222560a8f618bd142d54156eeb0a7468ea1e453ac50a928af4942c5fa90a9daa24cc34952a0a961a4b1b4445b98692c860ae7)))))
(br 126
(br 139
(br 149
(k 6 9 0xdeb31461bd4a49b1c4996623ea524d162cc8297c3ea3e59a2c3f851cf65ea140a9c22682c74b13f82c942599fe5e27a79116b14163eb71124153a414a14685898c8f9666f4a926af)
(br 133
(k 6 9 0x16282a5c7d0b128ca63552589a842f52e4eacc8ea4a9484ac7c4a94ab3102174af4aa8672831625191f4aab428caca564b01)
(k 7 12 0x3f90549c74928a112a50ace7b0113a5184abfd2e4e4a8c9450967498e85b92ebd2555a1429728c4a942b380d2c47d2e518cf19e5f528a55088d2954e4cca5c94bdca489858adccf3fe973941892c4c9ca921428592d2e3a24ab108d8fa543c562b714a5891346a9d5a24b592473d2728ec4c8f9266394e24ca74399f4b80a2c2856e5795a20b498e850c94469aa2bca10f6b34acf6031b)))
(br 129
(k 7 10 0x1669ec8c25cf649c7448d0e498918f197a956e21f2920259c8d1d67a2c588a5adc45b3ce78e831cac9b10e318592b6d68b978ad0874bcb2850adae8b121cb219cad9ea9646a71158784ea3ca79588789b80a544ace44a9ab3d918978bd215624acac28f312862a6a8c721c8f4ac3e52274a726c356929ca63130fa42ac63ac3)
(br 99
(br 97
(k 6 11 0x48d0b226978b13dd2faf89cc964616e4993a4693f4bcfb4982c74285168d9054bc4950b234dc3c04b9ee629ea73234ac0442c9b12f4150aa724ed60fb0549492a1437a564628c932756f2b)
(k 7 12 0x2dccf24e3b1b20a91a5e4163a7b22687a024151516e67926858e92947419e858e8cf87cbc3dd052850a085184cf3943d4a19f3943d014ac8eba8b0a515e9310a4ad0f52d76464750512f4150a52d759ea7095d7e0a2147d2856b8e91da99536782850b1d03f92b5f58cac5197a4a96633d37539190f16f2b9794914a49cac4ac061725))
(br 94
(k 7 14 0x262519668708551adc9ca029709728c91a6e5226e3e3fd2398923599bc7f8246672b5fe1846585a5c28cee56906b7988858ad7fa5cb78f90b10680add66226b73fd0b47a2c19443c7fac986464e501272a3d261643d2b3cc9426ca37392523e8b25e8ea469b27f0b4b8808cea309541a751ec3)
(k 6 9 0x10b11e57a4c92b9c20a931434747b0c226a597a462961616f49142458a75b8829f692d58ea022bca72c4859cea508b53882a0c97a464be0a8b5284b4eade56b3)))))
(br 130
(br 89
(k 7 12 0x8195a94b387b21d169525675854a3d6a256834f54a2d495a03251d61ec661ee4b3d4a97433e660879fbdceb14b7b8e72ddd75d3a83d87b4594b47a94ae9ee75a56723545756e42ce747a9423dce12c8b67a565612ed519e95809f44b89b33c3ab9d6b1d037b9c39cdeb10f6cf41a023dce712b4792173b3cea12b47516739d67528a4ac1be56ebaec056e9d)
(br 99
(k 7 10 0xa5186215168d13d3dcff468c33fd014ec7c5b892cad9e47525858858c395a35e28f0854051d29633ca591ce51624c49b3c2f94ab79592b476160cea519e6192633d4d5754b2b7895d1166720c4ec05fe7d)
(br 84
(k 7 11 0x12b242958cf21d864ba349ea3a2dcc319e8dc5d3a12e53a346a13942c744992e2154e8d2cd0c30d3621ee753839e56a726daa404f61749ea756f1f080cfc53837a5485928935acacba4fd2b256b5256a74692b20d3a8f0e72150e27f014b94e19ea74790b17c7b13f37b0c3da160de7573a9546257411ff2f256e70ea80a756e7d)
(br 74
(k 6 9 0x15d6ad241d75d25cfb2528625cfa186eb16a61d252547ce430dd70f116789d61f49e8f61647d45bfc3ebae7228c3ea3e9d80c5c26dce24c42a6d9e47d5e12585a4ce713acf03aa1ee74eb0d1f2b)
(k 7 11 0x8d575390a38dcf45792e5387d51b9c25cfaeb23a12e3ad4e594693a2033313d99ce429e72eb24a9cbc4fa0e26aada1e27fdb63e8d0ea87a3e1d51e9d052966ba296724b8a5788b70a5ae9645bac5d60a55b92f397f9f6428b)))))
(br 138
(br 94
(br 121
(k 7 12 0x58a4ca0885256622629ebc4379274125f193ea8c6195b9292f17e162833d4955327a92a628fc5dd63fc9f94b4312b1f14a7d4592f06fa0cfd1f4da5c458f220c8c9f546b72624be7a4a87928c1aa549086aa6e7f413783da5ca324c51a562e24c8912679126504de9592abc2a4af26e4a619163c92a26c859f485a2c4da5685b0d468f)
(k 7 10 0x5191f3cc5c61aa628c678bce50121628c7b0be938babc89901518f2b722e4596e11f613a857c5c47b0e56f108523d16117172bb193a89724c8ca8c2c6a6469538ca2c1067da9cccb491b179c84da1c9514d34919a9a8e02ff))
(br 106
(k 6 10 0x4d917211171712f0116225c4b9f4619273d27a8d90853a2e1e24cc32de56eb0814b94e08f1f52e25e8c9f48d53a2e4216a45a6c4d88f24d169781820c8f26cda1164d46a1d52f3)
(br 82
(k 7 11 0x2164592b1722e85aba33e9b2b14e43d1e1f50f5ba5629cb78bbac1f445a3cc1908838b823d1a0ce418a0a5cb28b3ec84c708346846a0c7b9ec5e72ff25e31cf62061ed0b8ba5c3d89545b1c58adc3d92585a3cda2168f0933d93f45e1697162b7043cbcb116297c8516a714e24cf6535624fd4d85b1cfa0538ba5c4591ec70afa9a87a5e8b90a9d1af3)
(k 6 8 0x45c26e0628d5224d2a2844ac8f46a555e2428d24c43aa48e87946a054ef302bc9b46ce44d916f3908af07b3ea8e2eff))))
(br 142
(br 123
(k 7 10 0x2dc9345c0c92aa44796611e59a2cc3a29410c3458c34dc7c45a3d0a5143cd163cd373f11e598b33cd7447cae4abd09b5e90b0ea0eb413794e40c2c8eb3f61a6d5225ca74c4205e6678795ba3c2049381a8516d52623e89310e618852b5268b10e619269b8189311f0b1264398667a2c2848f4388f49a6d5252c81a469b33d66b5)
(k 7 11 0x8d2de2613a479367512e4d88f61a157a1264b9f5aa2743da84b329c2d98616b2e9654b3da3c1667a90a4c3c92324d0e9b5ac0c4855224c47adc5b94eb181851a4c51a14458b18f87547d1424d6228c933cc957a03e91ea790a2c204934788b53c0c4bd215392f0db2147aa56a10b4b91ebd43c47d2e0b59ea049347c0c579311f52e22d4e1e440a7ab547c85aaf3))
(br 106
(br 128
(k 6 9 0x9512aad15e5995d464873dd7b4d16611e57cad174a8aea54f75ec9457857a5443a2d1b8b9661fc1852aaf2ba939ee975e89724679a8491a6c4789567ace073d)
(k 7 13 0x22d4d90bfd0f1d63fe424bc45bfd174a9175ea06ad0ada2847c9311f2530e9a23c308deaf9ea544b91e8b90826c8b47cf60628a22d6248536972bd7af316a2ccfa568971e57a0ad9faa4aeaf5ee45c47c0c7baf4485d622cbd7bab68a1d63ae9721117030a90fe8b908bd08b46c85d62a45baf5ee22e06ad0930f34b75cae7b11))
(br 94
(k 6 10 0x87bac7b94628caf3cbcc23d4612b5332851cb79f8a3738531bd1e850fe4a8e79fdd683010f742861a5ef71264bd464bbceba16e97a16f724226c8587a4ef34794b25d394056719)
(k 7 11 0x1f5e721033ca0a168f2ea4d1780a547b836a3de610e4797602a910e679d680acc588a32c5e23ac23e32f304794ef35292658d4f44c47bad6ef1908932429b09378cc4579371f19e49885ad4f195a3d2a2bc909ee4acc412a90d05e685a3ccf11354c7b11f2f78add52ad)))))))))
(br 97
(br 115
(br 130
(k 6 10 0x972661333c6569d75acc9993f5189d4fc4e89333cae1e0a746cfc80a1e9d7590f28c519bc27ea1434de50d0d42a4cb78daa447d1e23dd6147338088fa4b0d27e75c8423e7347cae1e95)
(br 126
(k 6 8 0x40ca91529d12e51af52513343c4ae8b039788dc343392ebd5891b40d468510395891c0e0220695cc48d93695ca495c961e95)
(k 7 12 0x12b80a54255d6b321e8d84e9428719e6090a930799b53a8f0f69711ea30b7c8c93439469b81c7487a064b85383cd1d1f034288f236855189fa5c8da7ea392af428e7551851d14a3a8b0309bbac3c4b93651cfc51c6d0a1d64752b4bca3d9606751e240e5e4383acdea3d95455ea153a4ac4288f95bac8187b4ba4a2852542c3d2b0d)))
(br 117
(br 130
(br 79
(k 7 14 0x1e49d0868d09595a42434b343e7e254b0ad4278e65aa3493a751e930b512ed53e92b4e8431454f5aa594348f46c441e53ab704aacd0f9f92786816a3ca4d1e53c3c479828395bb48d82556a4eace7e2349ea749ca54518538864992b4d3c9114e9f44692a1c5daa10ed5a93ab39584a9aa7d276424cd3b4fca284ad66763553dafcae1a6f)
(k 7 10 0x4044aa1b0f09d08d37a1f3f548d50f280a7566a70435164e9be561be021273f22e1eb70ed037c365690a75162d441a029d59849c5c750eaac9da24c3093a7537888c5d5904f499db5f41cac2ccde4ec044852bb7895a429d49c3d2a8f))
(br 135
(k 6 9 0x485aa27ca75ec94116534f3216a92a27c1f5623ca9d7b1503da5ca6a3288a3d2a11e9525681ac62a2a44baf447a564aed0855882149d4ed4246a3ca39294ea5d2b0d)
(k 7 11 0x378b71594aa3e570d16e2551eed081a8e2a455da3dc8aa3e6eb5095478972d49576a0211547ad42cc954852e53b542552eed799174fd150c14ac345a92a86bb44b8974682dc933e89346c84f225d2ad54fc6442813a9f47a8d6a27c3c92e0faa34fc557a25c8197a7914e4b90d3791e1f4434de752d53ea312b8aac5daf1)))
(br 123
(br 130
(k 7 12 0x1394750f23e8ea6d0b1394761613f0b16e4fc6e92b3045c3d393e883092289f44767691d74a94e8a911d50a3f4904bd3b37c769214e32c8e72fd4288f943712a429e475d1393888ea46a12471f42d251a24c80a7240542a309326e1e854ab1c9ca4658d3948d36274639525b52b0f0b743d393e93a9f0fa59c763613f3e9671d1260e27d37a7e1721)
(br 106
(k 5 9 0xfa938ec0d2104fe3a9b5489b4f9433705092f038e89ec0e03231297e8975ea430f)
(br 126
(k 5 7 0x25c9ca02c70a13053909348d8f314a8a114748d7a9b46e4b0f)
(k 7 12 0xf313e2cde73f085a7e8e8784dacc59a5c9f79c84988fa4c4799f53e1f5310854dcfd5219e42d232052e46d3e7113ec15989b10a2e82cb048549d048f99f2381c7443cea11b46c3d1942826e1e8ca5e4abd0234758198e5ec8cf1a28a34a8a11424bc650f0fa59bc443cf145cfe4a11685879a5c25ce28b9facc4f9e68882e983418ec0d6aed))))
(br 121
(br 135
(k 7 10 0x11f23e065493eb5036a2c9b9082c4ce9b11f4b89547a2d7b2505754d47a2c8fa6e4214e7b0ce9b0fa6393e26ca3ac49547a2d7b151154767640d2145b548188b1ed191431168faec452a4fcc70952c52fb0c0e2a08f5ea2e4aed)
(br 120
(k 6 9 0xb323c9fa7c2ce7e11f3f45845b1c4588b899621bd113ca5c25c8b3e91ea35ec548c89f116c74ac58531459314bcfe2a2cc9faa42c4a33eb1e4aed)
(k 7 11 0x81bb44567e092a5eb73f90893a429f22a1764297b584f48d4bc568e13d81c751576885cfc3b6068f24a8ea2276a7e6eb52424f48a89f6ac840f29f28b1f4baf666047a5d7a7b93823e4a8aaf420d434aa4e8abb58e2d49e88fa5d7b1509b22d1e4fb560719)))
(br 103
(br 120
(k 7 10 0x10f45a1443d521ec6725679638959bc934584fc6c9c9398da2c22c99d261b0f4ec144fa2a246c78293a20c45a064ec8b26d8f0f42bf42370d0eb03438c73c895aa48683dc3e568b24695b1e0aed25e0f645aa49d9090f1663b53f1b08f3b63687a2e0ab5)
(k 7 10 0x8b26c8199426d8ea71162558e4ec4ab1cf21267b22c1067b4aa2ac71621527b22d2b0d46c3c20d1b8b9491234ece58f052468c819d072b82a4e0de1bccf0514227e0b0d8d90524c3ca7c4a9415253982a2c117498292b0d8788b23a7b3045ac8c438f25088b5a88b21d2b0f8180f29b2761e9509d27d161e5364e64627d398d84aa2ca91458691e9d27a7995c158eed))
(k 5 8 0x21545058a368a4a895a15e21631525691a5e9da561efd0b14692a0f22347947a561e1d5e2ed))))))
(br 103
(br 89
(br 90
(k 7 9 0x12b217211019e88f24c9d8ec0c256560a54fc6c1ed2b2b9290b46c19e3646c9d9395f2b82bc442d3e42e429591b42c5485b9389f38cae0a27c4f926548a9a5a3e3af714b7b89cc16360eb1b3c44393e7112a7891da59ee0612a89c0c0cf6189c6c8e89f38bde56ed)
(k 7 11 0x1528ac6c0e31da592595bdd0376a848e88b296859be72095a0d3a8b23685927959f5ee44c45ccc9c93f1b1063798e0b27f19ca08f66f8d8837bcaddb050ed8d93b22c4edfa255db031fb0b4187b1068895192c34284b19068b82a741f60aa513a4a94a52c4593b053dbb656254a51fa76a0a9d4fbc48689ca3a9d7e9aa0de95c149512b998957eb555ee7))
(br 129
(br 69
(k 7 10 0x4abf50d29c769aaa14642551a262a50a541a7c4ed0a4c52952a9cf229715284529e49576c3c4f60224c8f8e81654f4b27288c3ca590f10f4b539c4988a5cc50ec123ddab51654292a1d49509f9ec45da25425ea52561f3114a4ace5faf1)
(k 7 12 0x1cefd0a5255fa868e75698412ae73c5fa18223b413cb9daa8a9f40f30f39cf17ea9c4a9420f31509d3da561e1d4a512b47887a969d3da55e2ed1ee11e3ec44408b3019ea2a1652127ca913e0ed52f78e90f16c548ad4552a78a465261e432462531387d841cc479fc7bb18f72d96498a2a8ed2ddab5))
(k 6 9 0x3547bc14fd435160fd82942f721a2555ee7928d513b052b4fd1e30d998768ed98cac3b542a920a20a2151aa77eb1e269b)))
(br 99
(br 121
(br 118
(br 120
(k 6 8 0x1f69a792baf70ba0c2a527685a3e72950a33dd4a11f6d11e59cf52b112c2a68751f5464452b1507b0f29f0daa4ac4fa2c495bdd4a117671263dcc4588f649a3c529263dacd2b25)
(k 7 12 0x3fc7ba7a2bc57a7b114a8af4c68a8d2761e48aced062525362a1964a9524ab11e4f608d4aca51d08d58c54a08ca3cc95170f0a31e4a5bdcfa21e29c77ae9e4f75293349d3909f3d88d4584e9ed074312587a4e9c9f422e1e93a3cb34a84a91aaf1064687d519431f4b323d2a8b8a86323c4ed4642d1e9728229c38a7e8698927479e5cb19))
(br 114
(k 7 10 0x141475250b70fa498f745c8e3aa107d07badaf64a277315345892b412862a4ec3ea4a29e76930f27b0a1588a17b96f3ca2e3b0f23a22eba24a9311ea59ec5b87d4fa2c0fa9f3ca273b418934ec5061e92a767b113b79268b28223cb392c2d2e24c7b9265b1264f54a8b42d4319)
(k 7 11 0x608998fa97235215751611a7b14246a2e1e1673f242ae92a8b78c544668a0f2459ef1914f0f4285892a7b22c3795d1134192e7d2168f45c642547b9f88f234418de9557931254519624aa3c519f516f18a84590613b4bd169747c641e52656cad9e4f612e474f27d25eb79ee8f45c3e4abd)))
(br 129
(k 6 9 0x454a292b0d13b48d2611549c3d2f08d24e8a21e809ed4b235388fa03233c62efd23a2543da4d1a14347d0d3da5448d2a938789f09533ce497c3427e7a21a9fa2c45e2ed)
(br 89
(k 5 6 0x47450b945791d396169312b829da12f95c144dc8dcab7)
(br 81
(k 7 12 0x216257259190b073214df2372a84498a15b8a94f8506728e9595254172979959bc494de8f0de49a86170517a27ddaf10a17ea1a27a869faa172876a03158c895a16fd22aed7893b22cae8a59ecac2a48524cde41c6d0d1fa9e82c4a6938da860aff)
(k 6 11 0x43d2323ab720214f39256f17ea0a415caff091cadfa06f8e837cac9f92a3e0a1e28f7688f11ea17290d3c54121a8c919455e2ed7f905246e51cb331432513e9192e3dde282bb5370b)))))
(br 115
(br 89
(br 117
(k 7 10 0x12a4ad214ec141b53e2427d49b941e4504ba1f56e979087586897912e51caa32bc27e964b9e64abd09f3c89e9f52e07d5ad745acf6224f425e4281bcc5047d9eb963211195d2c2bd4b2a656729744993e4b9f60a09557c9457cac51cf257a7c92b961ad5)
(br 129
(k 6 8 0x9327cfd0f29f8954b8a74eaf413f3b8c824d83410932d8f6a7126b58eb944fa2e1214768213f339da5cfa11748e0227e233d12e204754793e27e4f49c756ad5)
(br 87
(k 6 12 0x4ad0b8ead44ed2b9ea3ae512b4abf4439252d4a7574a916b0b27a2d63af3908256573d99891a57330ca40a9dfad50a5c968e1e74b4ed2b53890925a5986163552524692bf666bd)
(k 7 12 0x1011265eb94354b590a4af344c5b9fa9f8d599cec6a8f32f64a5aa6c0d52f63a9cc5d257e8b5504608bd47c95ca20a728e57eb04909e68092172b567e356670b24a3c53f09f72cce760fae523a929214752572af6964142d47d8eb94fd13e9f87d72af616a3))))
(br 87
(br 117
(k 7 12 0x4fab44ac1420a61419212b526e5046c1446c853e0c33120c49a57252bb174a88d2433d13d46c155209525e7b190959ec85ca12e830297474aeba9582a4d1708d5488340a9e1ad50a0c85ca92851507174961abd)
(k 7 10 0x1fa952668ba4abd1aa72a1a354ad30890b956a394494c2bd5185ec94b54dc2c27d6a10f47c957a27b174650f0a74d94129cb58ec85aa2168728c97a1e4c4a199c641274323d2a2749326c4ea9cca42e3205d49d0c8f5ac85caf3))
(k 7 10 0x5e89772bcc7e9ca1aa72a4cfa2f48eb954f032062968d9f5ca0a781a7f3b0f33954f4b26c20e6692c6d7aa303c946a70f3255e83cc442f47d4fc85051051e64a1cd4f0d6a84ce37054345193382a5f191260c19e9f68224e66434bd2741e526519f54f210ba24c9b3c8bd51c95caeb)))
(br 117
(br 91
(k 7 13 0x869e5632b48b8b397b9424b13458f74d8f724ae522daa0a7988fb151212f69a2f64ad529a92b945e9caed14e9494b76c34f30f09f3963243c87ac61aa114a4e876a949d4f847a948572872974879ca0a71be66e54283cc948b28e51e666f3ac348788b1e4974f89f28497729f5ab05098a14798a875214879e61af1)
(br 89
(br 106
(k 7 12 0x14b42cde49c343c89f88ad49ea068a96a4b94d3693b45e1a4bc2c6770d06f444973e96b3db889e93d97a7c9da4dca1430933ea5e434d11e4f92e126af0a740926972ecf5e71912b42cde21aaf06f9f91e51c6f57cac22ca78688b23c93a5cfae5498b503c95d9fd1cde53c3449a221e53fa38794fd6a4b9f53f05)
(k 6 9 0x13b4aa7c8593ee512a4e8929bc4f4de9509537a753f051ca1e49d828817688c89508679a5c944f53b052522060aed4fad443495c562e8584591f4b95f15798791f47112a52a8d3ebd))
(br 94
(k 6 8 0x1253b4f29f08a9ab4798853a4a769e61a9322a504a09e64af310b29c47d314abb40f2a3a2c5e1a1e4950f27b12a3ca8c3c9c62af1)
(br 106
(k 7 10 0x82a2c7b099b94f65308d2b4e58c899bfc6f1338691a9f1422e93386b960a631ca465058690f4168e20a8cb961643482c85fe2d44f66625e424f50da5c6446a1b058ba0c4861e12b45394174ad418ad4b88b29d1b218cbcc5491972882cac3cc8f8cc851a4844f9164ac655a15d4aca44ed0b99c644ad4e23479216a39be660de752ba9592c161a93)
(k 5 10 0x9f08ba7d0f4a91b0d3b442c9f8cb942b53e7691972ad4090d74df0d4f820e2e8f121aec351b05)))))
(k 7 14 0x3b43b41f6823cc761e47443d164b9467d8cb9423e8b8e8a322a99a068b2421e696af29699a064947d28cf72d9331674b26623caf3fe972144cf74593323e99a86f74da5e321e416cf2832267ba6c3b48cc56261cb1d283257b9312b222753a0c94f28b878a507952c64578f2518851353d45c55e2bd)))))))
(br 137
(br 103
(br 126
(br 105
(k 7 12 0x14f0f42a6c26d0e266ad4052e9514e4cca79a9337f9012ec92ab616772165d83550b41aeca74087b24b0b4ac5c4bd1d4b826a833d8d69714abb8b895047d1ceeab2758610a46aac55a054f0312a4e94a11e5b11a6b5388529446a9c1a49aa050a46b0d36c7033aed4a42c7b4e5014a83da0d3ab3)
(k 7 11 0x26cc3548c32ed8e650c75da9430c61a6d8e186c745d7630c3fd8e9b2ed2f2310119e7e4ccff8693312af759a06ab10355811a932ae07498e8c71354f5393589723a9ca74f628eed29d57034184f62ea92ccc7272a48979ec0d770514e07776aacc39f87708526ceea78684db0d8e584ad176559dc0ee7b2ec4aaae6aed30c8e86b61846a044751aa93d8a52348ea5e9aa14236c28155a9e070f))
(br 118
(k 7 11 0x444c11113bc342232b47a545d91b27ebb4787d274755baa41765696ea98dbfc25d258b92547455adcad54854aacb50494ff4b2a54224b2b55add66f723a5b8a56095a4744ea5e8d91b8eab48a8778eb042555a3dc456a51cb0aec2ae5641adc9a875a0b0495a5e5bc460a4bd6123a10ebb97ab43684ecd52f3bb061f03)
(br 123
(k 7 9 0xad0956091e4ad6634c499a7174ac42e5a5a9a6a956c946989b24a4d91ed35484991ea916623d531112611eab11e93548ab59c6d6b1d0839e8a996869aa55a45c6996b038088f24c5585a9ad261431b4d82de82ab24a2b56ed347aa63ad5)
(br 127
(k 7 11 0x5385dc451e34cbb56aa41dd6a8198e26c54aad6e1767d2d5831515613669ce53a09d8189b6392b39608b713a16a4e9ee7b0307b5498f2d8889ec0ca90d33eadc4db1e37051366090315299c3c1de668bb4d5a2ac99a5b0512d5555ad388c344ccfa4f4ad1dd6a4d886a84a91529b698a506741936810b547aa576d5)
(br 117
(k 7 12 0x14f0d11e2dc8f528d522292cac6a98225cc14796f3953841b55420bb4db540eb114e8a1a7f254b45dd25aa778689d26c4ea3c4b93947c5c6a8758884292e9b92c352a2344796e6ab4c4951e5b8bb6acf488892a16364cd594f45dd25ab0d0b78da229d54c144461a1f49ead4a71069d0774eadc23d6a4e90d2754ec18291707711ee7499f44991720ae747ad5ab03)
(br 130
(k 7 12 0x18f2d18e4ad2ad321a40cc706199d422164b2b12d63a1a752065498f1d47c6c4ada640d1b9e90346e1a2a4c715259ad65a256b30b325453c0cf6831261ed664d9d53b110a76992a1028d2749ea5606095a3d869d63b0469a2e14ed38689b136d3548b508f5aaae0616b032665a87554b4d66d5)
(k 7 12 0xfa88cf49a94e29d562a52611ed315649b044b9264795d568933ac44479271b5a8ab07946d6a936ac741869588842a9d5a6ac340d3479672d40d6a49d0f0a786c0c8e8959a853d0e1ad3568ab2cd0f16a5593d59c0c254a159a1e11aab81b4dab01)))))))
(br 99
(br 121
(br 126
(br 120
(k 6 9 0x1873f22cbd08b8a845a5eaa09330e7f49053a2d2e36d464a8522e24c2ce56b1928b12f48d45a5423ca70927d22e724be924bca79884aac4a492ba8cbe4aa5)
(k 7 10 0x12a2ce5e6f0a597a9c53d2f10653a34de1ee8b11a5d8a123516a71ca8a88b46a0dff2323a2943bcc5350cb1d051234a1aec55164c5154d44b9822ed131d5389726ac109aa8e8329ccb3127298ac31561845a5c22d2e6514e7914e4bd1d12ac332a864b0f))
(k 7 12 0x43d0b3e8aec64465170f369250ce7d788aea2c5d92f45a9d1b151ce43e3228c8f0f71069d29d124fc45c3d2e858e8e723645c3e4a1fe46a2c1075d7f87fa0e371914112f5523410a53a0eaa1c6bb1945c3c5842429fa5eaa851c516f18aaf491825ca147c75ce29c9d05750841d557b1513a508499ac49a2d4f1d8781ce7d2751d4998625d7a52a3c4984ba74a5458a524d4e25ca761c3e32e5))
(br 127
(br 126
(br 83
(k 5 8 0x4c52b0973c57a4bd4a454852466746a6c25d7a25d62a3020a7899d2d37cbd4abb)
(k 7 12 0x24c78a8c5292ebb13d91a2a8320a919e234c52bc4ce2a619d1a9b8793914a850a6977288d295762dc2562a4bac44e62a8d418bb1392ed368d0831e4388ce8d4dc3c72931428b14a94a0ce9b20d1ad30608ce9b468c14a84be7a6b5293d2932f4acfb0512a0fa9899d4af1aea2c2ec97829e20a545b95a61059aa5a970a35dc8d0717))
(br 96
(k 5 8 0x8b87a3414199d553a1368b46c14879a626d1b0d03ea5ce751843c3536e5)
(br 91
(k 6 9 0xd6d322c9b09b4bc148a8215a64b9ad4621e8ab4d1641536a5083698e725c8aa0d4620c4053a52b4d1612e78a2d36bd)
(k 7 10 0x5554b051124bc345ec6c9192a8a91525e0a22420cfa1f542214951f5a7150774bcfa9772935394789334bc99ce5a71508aa5b399d8a726d0b8087d72a5d7a1cf010a79d5a71512f42da60fb39485cee527a276e73e87d22d3b05019e7272b4d169b08b3783acb5e23952e405050fae5739dd4aa3))))
(br 123
(k 7 10 0xb728cea136b70e737a8d4a2dc2dd3644a163a08f4d946e713b9fa4652b4e4abd0aa99586216a5095378b326cff2350923042c95265bc7491982c3878b730d2513644a14919258ba16305869512345d0b95a1ea569bf461849c74274a726dfa29d82c3878a322e8584d9fc6f91bf54247412a3eace4a8f0a5214bd47a8c518a352b05cee5)
(br 115
(k 7 11 0x30c5196f1d11b445870d0939294a0eb2f2dd7af1072ce4396728f17a4dcbd4630ca513a69936bd5bc044794626d6e23c2367d4951ed326c358276e5359f65e45c42e728d9f44b6732547a8d4a2b73912b2526696a733b14a0faa59d9372f12f4eadc4a94a4e895ce43392b253e89d61a3d6611e4eb4c2751ea32cc10e3f9ac8ea3c47a36834eb0d8305)
(k 7 11 0x4167288bc453823b254dc8d0e12f45a956e10ea1274a714728e8d25915305029b618a514ab311f4bd6223d4b2512f5184b94251cfcee164e547b0e16fd16e4461a2960a2ec4ed0f82a3a9328e1374787a9c4148eb4cd63c5055dc5c599822ed2e25de214e3055919d372f1371f6988f26c3c93a9709b69c544e89523a8aa3536c187b0dfb03)))))
(br 115
(br 89
(br 71
(br 90
(k 6 9 0x24a72bac828f13de4b2b24a6d04466b274e60a9d035692e54ae0a26d2b80cb449d033de561aa9cc15ca79836c449db56033d0811d4c151905698ab256c17b86d1754f2564dd9d3b2564d9d6071d)
(k 7 10 0x304699835d27a95c341f4a713981b0e0a9d13a5393940d2b3ea9440e5e2028ea6aa39c9e623a53bde4abd216799823054e23b036188e84b9f57af792b941f5214b52751853cb4394fb27405a60e54e4fb057591d182519f606d5))
(k 7 12 0x528fa873ac8e897729d72d26b331cb270975b8729f4a7519ab013cc4d93a4392e3054e2730520ae520a8e9643058621d6a53cd49f030e51cb056090134ceb6a90125a99a4f051255ebdd6e3943963af7092a5d7aeb79c7c27621cea2949592c144e51d396324d92d396032f5185284bcbd7b011394bd3b055b8eb12ad324e4f66626e5a4bdcaa314669c05aa28c5ebade66f))
(br 97
(br 96
(k 6 10 0xee51d3524d310fa4ed553d47c0c13b0f4ac1414f3d12e1267d53c75ee14e144b521d1f1d8184acf60ae5)
(k 7 10 0x1469516e88aa4518f18d87f11f1b8192b405a70d1ee809e6bd08da06a33f882b4d0347b943dc51c043b86d47c0d6a26d0308581a3cf3202a35e8476068f044cbe06a33cdcb311a65b90d272bd12f9cb95462f5e2395ef231ee8192d446024f49b7991723b0382888a749586885405251eef35e85e90a3ea5e92a8c8f84f87bcdca97))
(br 105
(br 83
(k 6 9 0x5b887d0d25568eb6ac34304475830382a1a3acf7404449d70d6aa04479464355a5b9053adaaa912d25aeb6a8ad3560229606e5)
(br 77
(k 6 8 0x14656af45e952d512356878c352a728774ad7b25082a42774ad521ab01415ca15a88c7472a9606b5)
(br 91
(k 5 7 0x354528fa1dd3b0520b030a36a8ad92c347ba0227497998a928c97294fa23e4abd)
(br 75
(k 5 8 0x4150d0851f672bd1355ea0686ab49c95ae51015e9ca8898225535294e556c5c2b52a5e9cb25)
(k 7 12 0x1dc26275a54ee17a7917a72a142952a729851f2511a4a8953b88ec8452cac3063a56c0c809fe42dd652b951eb514a3ad7a1aa9cd3d0214ae52b52a2d4951011ee78ab62e92af423a859cb94fe53c294df6710d758ff1741852aa475c34bd24a529d6e54786a9ca8930416aab4785aaac6a9be9eeb1561cb333d8d54e64660bfceea3)))))
(br 91
(k 7 11 0x404ff5192b43dd63dc7bbad5212623a77519f606d512e1033dd4e8925a92a943de4a97558f70f792a5d3640d012027b9ff2308326d0a92a5c4ce023dd0196a4aa5518998892154e29d3a25c9d96c0492c35d6bd)
(k 7 11 0x569467712d56a5c1dcff72b0487b548681b4ad60bddca43c8f10f72a5c4b94a75bdd7b25206224879ee86a141ff2d528f740d0a3dd0356b05ca10af70858788581cc440e6a929253fa94206e53dd5a494f721ee579a5c428f1494fe6a92579bad7aa71d640447bae063aca572843cee2b51f1d0474f2a713d2ea3a772b52623a3ba052e474812066d47b9582b5)))))
(br 105
(br 127
(br 91
(k 7 11 0xad1063baf42a42a4853d9dcad86915153058191b12e6b5e9f42f52e6a8fd404ad3d8bd404ad266a5b54d71715d87939418819f60a1950f4049a90a80c353a43c2c54a837e88310680d94878a5aacbd7a40444a0c5e88986aa4a78fd879154b5213f506a56a92f07596aab0d149528a4a62a52281aca232cd53afd1110cb2152b555a8b)
(br 75
(k 7 11 0x28cad549012ec4a8eead86841a8c429063b92137a76ad5eccc5ea1a2f4e50ad3da3e7e42c569ecee2ec3f57656a827b819f4829052161a2ed05435822168321abb14a5890e858871c6bae57e890cd481bf4124594292b0d14a5592d588514b6bae556a2c7297a4d43dc34e556822d4a46c16226084592a6b058a2e6a14a8b20672830f6234a522cd6ad09ca5a50aa2b13584f6a2b0c7cf6e52edfb17)
(br 71
(k 7 11 0x7ea1a8ac2cbb15240e0a21ea940dab410bd394a0a16ad558fd414e52f4d5242a5ab8fd2b41ca90d74aea5216295152baf4858a5908aed5a38a53f496a42d57ba2c96a7a56836c0443aecad9f8c14545d952d5908c111b15176d5818439ec3db55cab5)
(k 7 12 0x17aa312151b548bbf42f4a52d62222dfa608b5354bd4345aa1a5e9ab01034cccf64cd5622b3985b943ba2e83518428896aaa4819168b88bbf48ba06d541a957606d54b54454c13b8d5182395fa619fccc8888d176339ca6d1caa57e85d9caa51b5aa354fd16b469770d60a2c6086d6a8e550ad53687))))
(br 123
(br 126
(k 6 9 0x10b23a9184ae4a7f23e16b30de2cd6e2473915b2d1ab1d4592323a976190b48e4abd0fe272429fd463544e5aaa55b8d52941fd4a8b5389ea94950d645a17254b8529fd6717)
(br 106
(k 6 8 0x136750eb54a2e81a0c45cde23cbd40d5611e9fa2d6ead10314e51c5d130111615a55a3c47a6cda26d831d)
(k 7 10 0x59885ce54aa3156ad155348a5a0adc45cb311ea988ad44b9665b861d562217a6f0bd42aac22e854badd5a40c54a421667f23e07115ac7422e87282ab42cc314b26cab59855a3d531d5a847c2c85a2eb121642d2aab0b19091d54add5a10b4bab44752e758ad12e1d5671d3fa8ca088ba7e978e91d59adc12e59ade3a2cca585a3d7b25)))
(br 91
(k 7 12 0x2b4a51175e8a745d5b1d11d4ec144795a6183395a8b5388b30e3e27e599fc45c7e2e116d5142852744c54a14a8b539870315a5293abd87bf42a423c8b11e7d97acc29c53acca94492d0fb394cc54cbd1647b549d21b0f8290d2b4274de87af602eb)
(k 6 11 0x404295fb0355897bf58639422cbb829ca30e6a15a4bc6b9e98d4afd146235aaeb8b855b5443556eb085618c31128b9d88d354a19dc8b9188b9789a98252aacc38184d5aaab12d4c65ea572bf61ea7))))
(br 97
(br 123
(br 114
(k 7 12 0x8b6a947311473f37aac799aa47d82b513644a4660c3c518b343dfa2d44c512ab6a8a316a9b10a51aad827f21e2248555a9c1dca79293d0a73ec74ed608a1d4492a72bd0da328b329cfb2d2462766526e621c65a525318ec3dfa13d8ea4ab54644594e24292a3b3f4dc3de697)
(k 7 12 0x182599fe8e878b325de7252364b9462cc9fa5de640c4e87f4d9253cd2eb360c7423e14eaa9746e3a1118e87d92a5d4610a43e4a9779af45b8509564bc95e625cb524a3aadc4967ef35984952ef35e85ac7606ed05e9952e0672de3a6559892c75170ca92a02bd9191d2149549426d2ebd87bf41fd5226d7a0eeab019cfe5ac767e9b36813f3faf5038e90380aad0f449170ab8ec0d82d5))
(k 6 12 0x14b1e2a31cabb1177e9dab7076a2d523954e09b45c544d53a26d169faa423e9b9f822b21274d236a3d16bd156262fd4951514f1926c9e23e9b9f91f0c18fa6c8fa8e8f45b952f0f))
(br 117
(br 91
(k 7 11 0x10d3b4ab101a784ce5b0197853c0437bcc3b525aa966f7045c5445cb6032f5583fab4f34bde224c8b1e486bc4435161318abcc79c94f2455e2a71157888b3dd2e9b87af455a1e2f5ee25a1d67eb30fb032731706f23c4d91647cbe7a23cb396cac284aeab26f95c3486c3e0ad5)
(k 6 9 0xab42cf372855b04f376bdc558d58b8a09e31f7986aa34810ad354f6a9105469aa40d053dc5c569aa819caab16a5496672bcd76a7))
(br 121
(br 91
(br 94
(br 75
(k 6 8 0x2cc3b48fc95ee5051d3c67e6b1159f96643c59bde4a24a8927e479e5daab13a27f257ba6c4754110a32bc67e10b1d23e9fc95ee47c9b0573688534a3e1e8b)
(k 7 10 0x8b1ff1b092a15ee5191f23e47966f745aac76915939ee22aff518ff23f1b3dc0d3317ea2a2ae3b3f45bc44993626c559dc52a2b53398fd2aa36c752524a8ec8c8ecc492a94a09214c5e2125a994fa0a9ca53c814e79b1d049aa835d8cc55170f))
(k 2 2 0x3f4ed))
(k 7 11 0x2b51516b1d3f4ed16a569aa3b49abf62e3b446ab47696a9b22a7e9da8f548b523c3f62e5a8fd455da9772bfc2b446b561e2b4d57f846bf425f2552bc411afd529aa5aa062e1168aad47e9da8aa35522d4d50fd8fa95662845abfdcaa7))
(k 0 0 0x0))))))))
(br 128
(br 89
(br 123
(br 126
(k 5 8 0x22e61a84ab12f4758e679872311f29717798af52c2f64a9b9185e86723d4b1795b9c45d2ad3)
(k 7 11 0x4142ada6b51564756b1b1565e9d68d95d174e529420e2e33e3ab515669af6572508db945eb4d0e4f8af26ceb73a8c25cba1763a494ab0af25e4ae75ebcc0fa3ab4e7e34e2e39ca6a72d39584e50254cad4a2951d232759560fa977384ba25a7255e8e713a3e91b3ad2b97c642e8fa8f8c38dc14274959f58e23e9d61c8dcab7))
(br 115
(br 106
(br 129
(k 6 9 0x4f451c744388ca7a972f8a1a5c879791927b1d4fccc26a89a58bb9789f23c27cd69719ed30cf5287d1e53ebb9ec5c1f47927e69c5e7a21ca313d43b4c959699e9e63ab5)
(br 147
(k 6 9 0x12b2b1ca959f49a8af9ea562ec978fccc255a628cbb2bde61130d8584aabe57250a32bcf60f29f5d8af2eeb613ebb12aaf95c5c4acfa4ae3a11e3e92b40c5e7ab5)
(k 7 9 0x12ad324b0b15e1764b9e444a8c959fc8c8f92f27ea3918af34c225772f1125d92e21c9569d2c5d95e19e9569cf62efd25e1e48ca555e25c519bcaf8589717659e5e6f09e9e5769f12b40a7a2575d0ce29cf52aaf8b80ce3da1d4a2253ebb12a4bc9d99cb744a5e3f33)))
(br 126
(k 7 10 0x61cd42264abd04eb0e460f251c961626661cbe3ee510b1771f998bb18e51c2e4a1cc50b1c1b6a2284cebb07b639e44f4a23ca8e2ea5069c7d2b3394649442cd311f2b0cf39a067bb0c5c47b0cf20d32ec5c2ecad4295)
(br 81
(k 6 8 0x2168ba94496162bc9ca4a6f91b9491a2e2671727f2d8892d2667d92891a4e81cf49b8ead44651d3e94e25f1942e664e62e0a68c9d4a5117b0a7a4bc91cfe327d1278ca564abd)
(k 7 10 0x10518634e0a9d294578790da9f24d7669a06b504e987273ae0a256d33ac4f4f3035a90b2bc39616c7105858c72be57272162169593b4c1f4f25285d1e56a4ad2aeb92a3c0fa9ebac176071d5a84fe4a4aa5caf5ebcc6197a5287940c3cc8dca30ca514e25b254baf4819d61d67d4bb965e25c95b1c2569dd05334eb4c3e94a4ebae0ab7))))
(k 7 10 0xd503ea8cfd72b1ccf03562f3d5b830d432334d8e12ad367c0c8f946175254d45ea8c4e84b9f49d61c149a893a7497728ab5ecbd6eeb17a6a88b94e91bf4d5508b755863a944b95ebd15ed58c86726e93a32bb23ea72bd6af3)))
(br 83
(br 117
(k 7 11 0x19e739fead103738e77fc44699ceb717af3088a3606868e72ddca7908697b23739fea30b74445588573c957a39c5bb0dcaf714613aa913d1ff4d4693a2744693a8f4fcac7f93b0d8884f92329a88cad529d2669390f39cc395b956f05)
(br 121
(k 7 13 0x152ad08b8187bc0ca96988112f47e07235ac7409ea956a7393d91aec48d02d31a6f78bb542850345d764758e4ac52c5c8ba3b037388ea3f0345da60bb2be6a6ac5c475a6979554d48734e3f0312f52b1e46fd12f12ea33de3225c8b14142986f755897c0caf22e81a8c4b842c954a91bddcebd1863f448d0f032c691c5d762dca35e88caf58e10e5a89ea05aa21d1b1747da715)
(br 129
(k 7 13 0x12f28c33e224ac0beb54d67e21d9f434bd5b1d0852b65e2743ca16230d24688bdc22ab76985b947190bb56c5c8bcbdcee503dcbe1e14a7928e4622c4295aab0d65588745a349a90e2ae5f0f6791710f499565b9862359e7905f2262e67a1da626a97c346788d1e6571119e3d8a55dc5c4293d528359947914aa19ac8c32867d2d2f42c75cefd)
(br 105
(k 7 11 0x45ce541419e857e93d276a36a8fd21ed5105878569aabb9186ac165677868a312b8896f055485185dcfc876ac5d1f72b9c4996e2d4fd214d5438fd23a21e7ad54092522291ad451895a256f055498ef7)
(k 7 11 0xbb0fd146bd1235eb5444889146205aa979db9586f70d50a32b67ea91fa13d9fa05ab1705793f438b84bd12d52b63ee509f5a90a11a7b295fa3955a2049f395ab2b1632bdfa234ad102d58685aa1ca354c8d763f4829fa5ba741fc91a74973ddfa45d2351af423e4ae1e7b7e96e51b9586e7)))))
(br 77
(br 97
(k 7 12 0x957eb1d0569c3c11f918438f33587a741e61e9563c0cf3051cb44692f28d7a28d2a72bf64634c274e5255fa4796ec78f88f0e5256462f49539686c725e4a8cf82cae1e23a86cbd3912a5ac444be3a13b35394959189595bf606e724609f2de631b16f1f0b787a3f237291116ee523a919238fb5606f7)
(br 90
(k 6 8 0x40c13779a7ce57f843aa41b46a9e63b031aae573aec25a4fcda8723647daae57f88706d43c74799ab2b1ab037b821e7e95aa48fb94918f3444d58ec0dced3)
(br 69
(k 6 10 0x3dca32ec3ddd6b711b2dc82a1691a8dfec7086c6e0a4796e10f42c2dfa21b0b6ab3c21c23d7a4adaaf37b8f309528c87a9af48a8ad86a340f299a5c878a8a1c34f791b55fe1eefd3559ed3)
(br 146
(br 123
(k 6 12 0xcf48c91af412e42add7a6382872343926c7091a1e85aa91ea1a3ebd69cfc2ace775b94739a6828c733c6798e57b9cd3a18e71e6ab06f5eb4d1e394d5295432b)
(k 7 11 0x12a82b4c5bbcc2b451af55e5b8ad082c350a56a559eeb0bb1d6578ad3f5a6959587934cd52b47587ec8d0f415a695868255a62949585bf58e1470b3cc4a90b51bac28c9521c9fa566f9194b4fe3e87b4d7a06a9e449a5487a1da621d761bd472321e7595331e9651c2dcae7))
(k 7 10 0xf32b4699d679cd428c8aaddd627e87b9cf747da6bd0b7828e73dd7a1a6f76acac2edce2ddd646ce743d2b1ab1f69b9451842aadee5d87995aaf2ddd63cd0f15a6a8bd1ab0d4b8bd3950d3550eff15295bdda634c2f5fea32dd8f33)))))
(br 71
(br 149
(br 97
(k 6 7 0x63a1ed333c5a96e284d363bcc4e89526eb567827e0a72a756eeb0fd4a875c951d5a8e51ca7f2d55607372c3c891ca20b114abad3ae7)
(k 7 11 0x1e6758b555b9c1cef7799d6b7088ad5febb20a8190540dce14aa117a494a57eb9de6c702d63af7558d511654c157628492b9c3187d4952627c8b41c143184ad7d263dd06b57591939c475ce1271d7bad606cf095559262ad0b3cd6a42c1f48b2826f5ebcd8e22af33ad055b905678b7354829f4395566789575c94889aa758a92559eb573887bf4d521f251d667c14494d555a62494d567c75eed3))
(br 161
(br 97
(k 5 8 0x16abb8b91563bcc5193a34c9d8689d28d7a2f49d6391f72b9c1ce9523e9d86844a5ce72ddcaeb)
(br 105
(k 7 12 0xf731c8ac0c3fd265bb948e8ff3dd1b5e88fb9cff868e72ddca46d8e21e074f19e5ba1e2b4939d677738ad548e73dc7b94d7a21e8fb9dca3cc3db9d8f250cf1057bade3e09d82ade1e17a72cb5190f6a0c7dfe8b1157fa1e27a56bfe7e10ecf8188dbfdcab5)
(k 6 12 0x10f2bc9292551b1dce2ed9f0b05e849a16e7285fa8ac5d8e39c7bad59f0315e5b85ac5d7623a13a7b8ba16e708b5e92f8ac658ef31ca5a892c142d63f3540c39d2a82c359eeb)))
(br 143
(k 7 11 0x33c7faeceb18e67c0c5b8d523256ad576f30b7458de354bd448e522a7baf632568bd3942dcb62a4953d9067d1e65ba2e9e2a455a5433c30aad2a77152354bd55a24ad928ab1dcad40ce55ab4c558679d69f25d6a21aab2d52a0d236a5ceb4e85ebcc69c0c869caeb3b85eaac72a75124d46aa2abd13ae50eb4e97aa6a5632c3)
(k 7 15 0x2bc7e91725b254647e9ca8951b1dce2ed9f0b01e4a17ec5d8f0324a4961a72a06eb16e2d4ff5d885942fd09720e32bd63bcc4a9522558e42dca1ce85c34c70c721e16e5216bd2985b96c930c78ea8c75a369d9e6858da31e3a531ca6390b81a0c5ea2a6a8b772d0442ce75e90b216a9438bd31d265bc94fa43c4451d7b92d7fcfc8ac0c739fee55ab4c25e168190373834d8e4baf5e64950312f5bb95d6c3))))
(br 143
(br 65
(k 7 11 0xc72146399efd0976999ed510b40d9e15abb7390379a1c73845c0c2d55aeb6798e1022b4fd1f4f69707ea355a45ccf6aabda61e60b3ced2efd739ec67b5586950bb1aa5bb4dfe2ecd3354b773c1415ab7698d52dd86f7)
(br 53
(br 97
(k 5 8 0x952849d7398e7b0ab7b8f3112f74fb5450863b9c5492372bdd3ab7)
(br 105
(k 7 13 0x2ec21667ab467b552aaf1ce2b51a338569257baf5e63541ce85d3dfa6a865929174955a95414f6971aa2f55a25c799fae70ee56c952a23679a54de2556aab0729524bccc5494d72d051722d3a12e8b20456aa44e87ea152522ed54baf5eeb7)
(k 6 11 0x1252d59eab22e678852b4d57f8a52ac6aa7c86843ab4a11fa56a95cb2318e0f633b553e27dcb3373aec2d44f9034bab59e2d472ab576eb0f75e96a14a5a85acd5aa9f5d84baad6ef3)))
(k 7 13 0x40c618d53f50d5db9c2edcef31e61ecad2bdd616ae7236435d63f4b581b3d561d645836883593da5c354fd678b573aac7e91b4adaa3ad0b56abda625cd51ce7b61a5440d9e0fd2b4e599aedce15e73aede62ec16b3540d5acf2bdd6097739ec67b54b761cbc7386ab9d766188d27455a144bb540a7c34a9396b67b4eadda70518e092af5e6e7558972563f525355e6ab69848d0355b5586f7)))
(br 149
(br 65
(br 123
(k 5 6 0x79abcb7054a256ed30f348dfac712a5b845c0daacf)
(k 7 13 0x15a6aa4d0b17a2545e9ab318bbcda60eeff75abc43da61152957aa379adc818bb7f85195e8caf469bf5e6c715635576254a50b54aab5d6cf1862ddca529036a8529ab5f1a71715ea68ad3cd3b671aa798a55bcdcd61562bda6ad3cc57b5440cab2bc57b4d5a2bde634c699e6af6a879abdfb670af7e857c5e663f4f393a073d4a8bb2ac275865d9ecb70ab5db560ae7))
(br 123
(k 5 7 0x24de651b1c16aad24681b559eab0ad3552623afd354f355946d3)
(k 7 11 0xc30a32ad171470b06aa852af369abc285e6758bd3ac275e675cf50569adc28dfe295e628cb70950be9f95ea35ebcda6c7105558b5214b71a65aab5d6cf1564f9e62956e34c4faedaa2ac5ba845a98e9314a5ba74758d55da7cd633c7eb1c9f0b5818b587899a24859b4cf69aad2a11d30e06ab0d546942bb978ab10d5d9ec6989fa7d76d509d75ade0ae7)))
(k 7 13 0xa31d61e675c9556e708da8de6b714610343bf440c8bb950ead11772a06d50e545e9e7fa8dcebb043bfd460d5869ca5e8f33553b2ee2eff4b8e712a519aaff0955691525c956a94717578d51124bcf48ba8d6ed317a23691bddaa5bb0c0d3859d72530e1a2ec6a95a7e8fd4ab4e2ecf16e2edce46dee2f41a4e727e2efd8194f27c27cd68daf5e6c7)))))))
(br 117
(br 130
(br 106
(br 83
(k 7 10 0x2ec9fcac257339ea5a8c89faee93172461dc8d96841cdc5190620e9b2b90911137210bb88cae66ff0d3908b327a99b4cce3fd762353e2248510b212ab1972c9c378ad9be5a2348526ea19dcadcae430f)
(br 89
(k 5 7 0x72d7d251424bb0c4fccc46cde0de47cad6e06f88cad3f1724e1770b4ae4a27a96c462ee7)
(k 7 10 0x22eaf21e1de5a565191deaecf19e57bfc859ce7f92187a4e46492d5cff9ba3c0f25dc5d5e15c24cbba399d9e27c92abdce152cf142b70c3379069f22e2a51625430d74a92ecdeaf3b9255346788b5ba2e61d7c8b8d373a0c8babd1f2b26e9586725dfe1cc4ba548592b4ab9e4a07591d1c2bcb7958b799bfd169b)))
(br 136
(k 7 11 0x1476794773a0c49d9e4d9661338b8791bc8393a748d53a7c2354ea1aec13ac3379a64189d234b705dcb51aaf09da591a274bb3789d30d069f8b853aedfe1bc8313e7509b3789b2bd06950f627cf2379a61173b9ecc31279aa7d069d678af30c4fd0a2fa9c33cb38b94e61a7423cde2bd0661a55cf2b)
(br 96
(k 6 9 0x45bfc4f92a286834e8bb4db3c13e6f4eadc5956e6798620c9f4ea9c46a6613a1872b4ab3d0624e8ba5493a2e7fa353e45d7645dcb19)
(k 7 10 0x738e733d1e7509f1870f1862bdce4859f2b47a5467a14578958ee2544e90ae547b0dce21e9b0c25490a30ced78873cad3e8f67c6c30cea10a0ee858d885a6cac538a6c865629c9b4ad1650ce73bc3c9f4e859837a751ec321430ce230cea485493e84bb0d0b43121388a730cba256c342d35cab7))))
(br 127
(br 106
(k 7 10 0x24ca312651adc479464b93ebb11ed324628cb1968d30e591a6e9e10f20ceecf2de568b1034b52e2849710737578a125c4ba6d9e5b84ba0c9b69ccc23d5e5b97651919444cf16251aed0647da71711a49877419331ce20e3248d3346c8473c444595e4bd0cd61f485588972849b85da065a2846f9fb9d46a7)
(k 6 10 0x156ed4a962cf08b99b4c4855a07953c861e1333ca165672869a2ced0795e95a2b50a72a9e86b715a4850a14690aadca2342b49b46b3c56b4d2ac11064f97a4652d14ea3568d33a8e7428cf39d2b11))
(k 7 12 0xaf16e2559e1351db0f56b3c4d54ee719e3b61e73ade8630c618c387adc959358f8974ae4687b3ca4a42e76a853a32cf1662b54e61b9e230304fa56cf4a8af08f61b9c163351869f47b3e361da2ad4e4fc7c4f83aa7d464ac5c26b2b6192ae704f9e53a11f49cf6831638f91e9f0833d93e495cf2b4ab3e2217a9f1354e97b0f5b8a709f8f9258babc8b94e27c9592b9c29e4258add5af1)))
(br 115
(br 97
(br 126
(k 7 13 0x47ca3ac72349cd346ca59622768f4a8262a1c8d2f4d50e85255370f14e1a67729c4bda69b42aec539235981ed3a1ed2b4d2d25d8f84191e20d2f1f206b3206a7a7897c0d1b48cee1772d4db9431d034e828a75ca09acc5428514278a74aaa8a8d978e526236a15622848f11e6d1427b2cd2b2b)
(k 7 11 0x8792f29b3b50c42a9b2b72adc34c4ecb52795c4447e5625695256e5478bb254e53b8bb0e58f854ab31f9fa153621e9511e3792623eb2e54485650a9b23a8f67c6c8884d93541657112dc88acd3a46d7af12469f9234e9ca27f2b256e55b8e505453acf4794542cae3616611e4699e569d2562303))
(br 83
(br 129
(k 6 11 0x44478bf4147194eab488841977234ac5d9474f7e89d4bca3569544ea23050559dc4bda69b1056999f2b2c8fd41869bf5762c52f56a144295a2b65e0933cca5fae5)
(k 7 10 0x3f4235fa568ff167056aaec7e84291afd02e95f2f28d021ac20d02a37eb557723242355ca1762ee5ad51025bb963e12b4ed12d58784ae225ba742c646ad78891aed0f1132b22e4d61e2ee464f65677043aedaab3276448b78f8978bb95fad3))
(br 139
(k 7 11 0x3f418e899b844a3e16a31464287712e836a80f64bd1458c94eead78850c8c4bcb1959dc9e895c8ccf58946837eaec25e3e444a325612a978fab5e22ec418d672858a5d771f4adfad3096cae224453d1a627e572d6a84ac45e212f57849a558e69caca8851a048996aedfab3)
(br 146
(br 120
(k 4 7 0xd314324d564ad664ada69523695891a55a6ad)
(k 7 11 0x3949fa6267aac4b95e112a31ca9b6399f0b0895692b428fa1f4ad96837a147d50aec988cf8590f47872a5ca1156950b14b891a5d2aad8f81b49537c7c2566a97c3c2555a2143ca561e2c44572c8d360934dc8c91ca656d324627e165d828cfa4ac8c524fa1752a2547dacc2dca52d2f4a656b321633e364ad0f698a315f0b11b4acee4daec33c97a189b9f92b4ab4c1a7212572d85acdab05))
(k 7 10 0x10328c819fa10348d0efd728a3146fd13e51907036aaec2c4a34bd5a39425e3e95c156e242ff12f036a84b52e4796f1f042ade632b7eb4c355a649e167892b2ec698d35db54858699766f24c8791b95fa254e544488a4672bf40f29f5d89fac5462ec9090c1ae3b4b4bb5606b3)))))
(br 127
(br 105
(br 77
(k 6 10 0x4fc519dc60895395fa25c3a9dd5a610ae4399e33c879989731c678f83948d4bab410f0f46b045e8975885da5ccf43d1a215152ec96b950efd0e511abb4b8e543b569e8b)
(k 7 11 0x354206d5206fda7a3233d5a7d22a678d635577170e52b56e1ec72c2cbb19e8ba7a3c0f635ab52e0d6e55b8975d85d9cafd0952acaaa5ab12352ead11525dcab7458b72ec162977e8af25daa5ba0c2ddca770634b96e33c972dd061ecab3b895162b745ab6663f43f4d5a8b943f4d541aee2f1f))
(k 7 11 0x27ce54594e76a6c11ac14d8a31fa833e821e82a3536c176882c444184551a7b87bf4c153c0c1f48512b4194e4da35fabb1fa568852544292ead5884acad4dcce1621e82a226acac76aac8f90506755c44d51aab795a2c22cc182a222c50f7e8ab56a9e0609b46c151104da1d1a21562fd09741903479334db5576cf))
(br 129
(br 103
(k 7 10 0x1871f2cca70a74288b30d2a56aac30e3e2b54e8d14e12f1f5d8a756b4c56986224ad53c3c28e8b428856191f214a75b90514e851864ad4f3512b45a562214f3514e53d068507b27e9e957ebc44bc9556853b04ad878752543aadc4ac45e226af125e95adcc108316675a2c460aed)
(k 7 10 0x43dfa20b0f4bd1f7284bdca8f61adc2dd5a16e61c7c58846c565f0f7e82e95b2f1667e842cacad97addcaa70fa539865b8c388887a4c3d93f2f166498f72312f78a1e51c58c3d2643cf14fa9c47d4226d2b4692b788539372f6984aa5e9b25e9acae1ec37e8f11e282add1b095468957887b2ce0b1121e82b05dac7))
(br 105
(br 120
(k 4 6 0x8d95a4adfb171113f656c712a42a222edfacf)
(k 7 12 0x2b42b63e59a5717097a78872c5762555acf08f6191f2cc49cadcac708f26ea614f154684690a9b619aa09b61b1c3b95a30d36cf11e30e3e30d37594a89f99f350ee2b54e29d37231865b99e26ca79d8a714e9b91cc48b8774ad8e6788a99e675387729d6f2915a47cee0ab4ecf28522a8d2b54e29c4ab3d3759588c32b622d5a4545596e572bd2995a9c4dd9e30d8e102851315662a8d53a6e5f0f))
(k 6 12 0x2056b44559284136bb6acb519012eb15da0cb309592a6eae136bb8aa57234142e93a4a90a18685256222549f2edfaf1)))))))))
(br 89
(br 131
(br 103
(br 105
(br 126
(br 86
(k 7 10 0x5f5252c472a2e9909d2562e869d44d9224a89b254ea1ca771ca4a9cd33232261ca9d5889d1d5464e51748d292520ea738dd052a6f29644d3a1cab148adc524859cc9786b2562f4b40cca48c2c49539c952944ca49499292a89c6e82a5099978fe14b92a24a491e869d546c9)
(k 7 11 0x4940e6890e32f0e67d92a6486ac423b3123a91923a089ec8cf3014cb5472883396623961a9d141728f10fec9929255248d897d264ac911346e0a98b9512a5113406621bc81272754e837a475509d07ac73c6b249647392628fa365064a50439c94869aa8b91b956211e949e28b1164d9170b278d26173906a9172346e7a98b954a95))
(br 114
(br 128
(k 6 10 0x91ad48293248d6a5d1422473d4c9b423cde46d524c81bd115aa3c0f2999196ec70f21e5422856ad5ae863952b724a93a367b2642dd42246794cb567a7d272a0a225b823e82952729ec4d32ad)
(k 7 11 0xd590a7a9513306f38ce53b194344a95a22c8ea227b47889c442dc7b50c753a4551122622e931d08b9ec65aa08744d431d8d9111164ac8c14258dad172f86c0c0714e9be3616f1d5091d1593d8a3a82953796e9d23a7d98844a743d9034263a52e4e7d0fa274d5379322745d35642959e91d13d3288d9cd6a5d11b5484b236a5add422ba5d12a6f5a9f64af9))
(br 106
(k 7 10 0x274a928e4965695454459524e94b22cae9172b27aa94accca5895a64a18ac0413d25603234bd1644c5a8b121a954592e570321a494fa4952152c9b46e8e5344c9533d43440e7a9d958929f50327b2780be41174311643cced61113e93b55a5a160999ea2458858902a715e839ea845284d9f563250459f64a22caf26c3c9164b9ea5656f1)
(br 86
(k 5 8 0x1bd3a47c0d25434479321d4244ca39d16122743aa3d6a48d0b4a52110b4789b94cae4af7)
(br 90
(k 6 7 0x95475051324a93d4090347c04264a5958951528f2760a264549328f0a1a5a763af7202284174809bd1e7d9284051e4cd1e3af9)
(k 7 12 0x929bc3da7a23cc78097438ac4639394f43dc95e2c908f99c752c65622e48e4af164c34819550de2ea55063e4ea2dcf90f6830a7ce43a8964ccfa71a4838ce5cf190ea4cd2741c344f4ba2ba939d4e21ec7b9d42ea0c6f9ca560a9d0a125412b31496567d7889524a7d2721f64af11e24a9393ea4a4e52b47b9e0aa5))))))
(br 115
(br 129
(br 69
(k 7 11 0x95285194043a82ccf602b50a14056b1d1554052afd05d3293b4bcea51d2b4ac344652a4ad1e4251127b1d12b194e93d0651e4e6254962850f2f4ac5492a2552f5653258cee1ae51324e942232e52771d4ae924cd2b14a435633b4193b2228ca1b47232e52428895d86cad2a4f41e4b5398952850f2f0373c9114acac1e54a175421e5194acee02d5)
(br 149
(k 5 8 0xad434b50ce5ab5447480ad5aa86b94889ca12c1435d6ac4cc38e833b0e1a9d)
(k 7 10 0x3395a7296b311556a8a2c45cb330ada293a2861b2f1095a816d1356a763a1e48ea75fa2548f2464f63a9d728476269d1cc4755a4be025b6ad2c2748fa2851a3d6a294954a62a22a94a5494a3a9d7e91923a1f4a71454a9be329d72884a8c2a51248d32e5212174b13292f3a92372a741bd462795d4549933a561a1ec4265248e3a095ab9f6329d13e0f30147ad5ab3b)))
(br 87
(k 7 12 0xb52748696a4acec78a661fb5d0fd40ce4f1518fd3c52a434e53f47e9011fa99a56f6d5458952b44ab9478b553607980b569723125095408714e9256ac1666274d54364216a4aa1a810a5ad6021e50517542d58a89ead49d08aa4b3d50b5429692916d59e89986a55e32b10d0ada2c944a5257ea2a95aca422b4aa9ca952324e64a12ad52329d37c16661ab1d23a9d2b6970b)
(k 7 11 0x95bc44ac542568a29495788a2a33492548c92b9e9c53b052724e826507554abf43f52a2848887390a55194eb945550612e565253d464fd72b5445505474ad12a47b948ea769621c7e9caabcec9b1024e9e34b9182561af123a7e95a4753a4845a8fa47c95cb4b07d2aa9d8284eab4aaa55fa3f47d2329d72cce16a3)))
(br 120
(br 74
(br 149
(br 118
(k 5 8 0x519aca5a4637a2ca59ec2bea34fa824b18e81cec648de9b)
(k 7 12 0x252692227b3e414a8b2beba9ec5405d45d769246d3304b26d167b95f5d928a322c649ec638b14592c929169b2bea0a4b272be7b0508b2beba4e87911b33a741bcb24d8968b1063c916af9eb549c8e24467a22c539173d6a8518cf531469f192889eca50a54588357b564acd048d3288cf48a28d3b2bc41a2c4cc91d8cce4595f452e82be8aa109641a2e0a28f2109f66a0b615464b0d))
(br 100
(k 6 9 0x14121b030c749d3386c2c1ece6908b58283f95139c95da1173986f1ed2145d47256693d2b22667b3b33428c379ce920e6cdb0c961b1b)
(k 7 11 0x48c3db348d94142e46b507b7694120a769ee3629305266fd859bc3f6822bdaa2d68b067b59ec2661a7e9412527b76929465ab3b818fd19a4ce1a7e9ab5585a0c42c9ec6e0a14b192233d0a545e3725668a4a042c48b41974a4a95fa46d0376a444851145e96232d53f50d9d84cd273ec148bb3441bf49ba4e99c361621b1726466a1a76a8476ad6369f)))
(br 146
(k 7 13 0x26c8b0c72bd9b3b296334b52967228258a94067a2a72c74cd167bb352231ca3282af64c8c4f56a6694a28450a943888f294fab54f8a5119a4b352209f3ead4a5122cd64c6c1fcfa264414f7369452ea845196b7b8fe7d5a8c728a8b0baaf6a8449033748c28cfa48912690afa3a46284b54088952d14a883da84a5579237b9fd9a46c2a637050de50a8cf71ee19c7d51a943690252841a967b50b35db2b)
(br 134
(k 5 7 0x11541405da2c1542cd079334b13b5064cd0b27ca688b90cae0a9d)
(br 80
(k 7 12 0x518af9ead41b47d14f3fa769246d2b0c327c419ee56b59ec14a390628b235383dad54594812233d8e468dd260acd0af22e7a27aa2a2c7120a66a9cce1fccd4f92927b1546485a4622b3d0619767a66d1656af11551656c72764f4874ee530341b5440d0646d3e28cf72370507d51c5656ed)
(k 6 9 0x11b2232b4ec144f91195b546694a335aa1faa52d42a54a5ac544399ad53ecc429428c7ba749f38ad5da514b515532a959a2aaa52aa9d0cd07d1c6769d819478da7dab19)))))
(br 100
(br 118
(br 141
(k 7 12 0x19a91915a5cc4a5a473d27a4f6564c4488fe548e73d7290586cdc2b546818399533d4c5cb130f64e54b5649cc1454c4ea6a0844dca9113623e0a43a26a93e90d256a9568811531ecfaa966c9448c548719c8e7059e8cd1331598851a2a39a72e58c848952c7246671367f07b239cc26d463fcac518fe1a49f39c5e4a1cd312be9bd661a95)
(k 7 11 0x49532c710d31e3b3b15a8484ab1c3aa8dca9b2967bc4c252814355113386b9456c254624b511392b298c552ae54258e26f1d0ad8e92c8e89594c4def2b15a3dd3b2562826f9d9ed2a2768aa558e087aa9cb2f12f3aa8c57d239da561b03))
(br 126
(k 7 11 0x1253ea6c45d258da3c46e4a91085a7697a241fe364bd8e7d92891cf4526172f040e932f3eaa61ae523618e8dd24087a4aa63646d8e7d929171179ea4a264a3a0c6c8da3c4f6460a38d93723a089b97a16c780a941d5468d8f71515195e7bc2c10e7f92c6e922374910b4ecfe4ce5f258684ee930d46e06ad)
(k 7 11 0x89a628cc745192f1321a4df3b4ac3446d2b4aa1213f1b4ad6a03ea7c9394a3642d1b0ff4b47ad63a4cc85a37494ac4f656256364ad1eb58289912ab52968d839d76168881cebb190711ee373d8290b52d3729298c6cc78e9f5caf7)))
(br 90
(br 118
(k 7 13 0x1464f845ccca5bdd1b4e9c495a961032b8a83348738a2c20471aaa264ae52a3998a5c8c3dc4c89cadee1558ea7529818cd52c91a973d4dc72c4e36a12568a92b1ca959ec20e528b99889d2c94cadee1ee1ed064fca6064ac4a6628ca7c1cd398cb9636952561474b84851a269d1cd2999889d2c48e532b7b91d0754ece647d1444e569dca60621c439ef371cb132468ca5636ad)
(br 123
(br 165
(k 7 10 0x10ee54944cc744f9254753228e91a1c495f28ea4d5a3dc6c4ac95c047182891cae4a81105444227113dc65ca2849929241a26ad1c63a9d22251d014649787b98c45ca27b1b4ae0a0c2ad10e25d1c4c5cb118e83ea931b11172c2c25cae4a8f)
(k 7 9 0x1134cc41a0620281276468b0cdaa95a8e89ba3c9d72c2c51e3a1528f9292524e838285ae4f2523a23d9b099b9051650991cac809018e89514b2712652aa64a334e58c92511ea9292cd828e510247926599b8569ca8e966471b))
(br 124
(k 7 12 0x14b0bae5354069a68b5a6f4d2ecc5ca82a544c53a4e51b82844e97316a8654c5558ea8452e560e74b72a3a1173321252dcb2720a28c3952a8fa5c6cfb2512746e0a46d036a91b9290324a4c90524b4b3ec6e3a2050313e4151e4ac6d9b010d246c2bc73a99aa8dd2c89a433713189a435572844d271b2068dd2e3a2bd3326f270af6ad2c898a90d2734a8939b8a3126549427f0fe174e695a5c6e4aad)
(k 7 10 0x42d2328a42d1f4b1aaaf2162967b4ac504e70b47905226ad02ea4e473d6ac9c12339d2d13569411ec1ee4e5486f1ece73b48e7b1b2024a84aced5a28b114751e48d111431d089c44f6458519e4388f7619dc653a4042967b19203232271d8d889d24aac25112da4389da0c919c67a4ee271928aa09239ec05ab03))))
(br 80
(br 118
(k 7 12 0x7551c8ccd14920491b95474b4543d89d3943949d95c149d8e51d537235184a8e292cac61a0c86b95173324a4cd3723b4b1378eb962615a9b23a16d5b4b396462a42b4991c5259189913a669c66e9b0a594a4a8e9294766f1395bdcaaa8a8ea524bc979d497b9461a561b0321a72a0a27b054652a8984daa4cd19a3360b1720b0d09528d138cb964a1528a9fc8292a57c5d0d0fe54b966f1b)
(br 123
(k 7 11 0x4ac9e54ca47cc6c49509329094ec748e925174a58c861c7446e922c48195c9646cd026682504504fb5d63c8e0248e4a13a8b0c726e46859f632274c71c438a2c48e6e99236264b724d8f258eb9448c8b236c3394a59ea3a1cb1b31ca93e8e51c43dce48b23a48c7b9cb0d3a524872564ae4a81125409ed9b05)
(br 124
(k 7 10 0x12746c418713aa748da1a42ca32bc3fc6e4aad092d2d5e256af938a5c950d8db545195e23a9cc4d8e07f95a7615e3fc96166f2de4e5343796f1d8db94899136390d07d63b945791654b5486a729d9984ac942564aa90fa174814a8951867d4ece63628b3d4349e91b31cfae521a4ae7ad523a1ec4a8ff2b9ea764f05)
(k 7 11 0x91cf491a0a45946549f421d133f946ad0de528fa29505283239e94148d5a5724a2b4ae9f64e2947d458ad57b54093cf64699368576568dc149ca4e2643a93257504d5aec8c91a2693c2cfac727a27a899ed3a2561a22daa44cd58e858c245188b38c744f6028ec6c9788b58c34a488b868958c88b80b564703))))
(br 130
(br 65
(k 7 10 0x3e91676a8cf724699a56c710d669aa3dcfa31c8b3dd2ab1076a8c8fa587ba3e5649440916204faa324e7ba3e16a524e22e9613949df32b22c48d16a5891ce6163e657494a81cddb330a795c9e1a1163dccc1f4c385bde329d)
(br 55
(k 7 13 0x15252c942674985a541f433a25524ac516570d4e892c6d332373913d28b0d5493d4ecad2af92362666392544c61a5636a914586a7656ed03c9f48c9c411657cf69693a253a3f51b3550d5492342c76cac518fda28548e3494653a63a1a2bcc722dab330ca8aa66a087b282a976c6d2ae50176369511b3eb95525054b01)
(k 5 9 0xa592b93be4e52943966f1913729d3b0d1ca30dee49d4b435f20cefd52a5445d4b01)))
(k 7 10 0x10b15e51ab4568899ec8b4ea3a274d59190d354356260f6a73ca767703109217255688889d91d2d0b6684e9f452a2c22d3a52c2dcaf713b669ee12a5199b3b22e662a68ea74c71ee2823dccc728f6f74ec4e96ed))))))))
(br 105
(br 91
(br 117
(br 71
(k 6 10 0x4892b80c148289192a943ab54406821332f9284669280c16de274a53f8a50ba3ca754ee523a8990926e88a3284b942e9133ea12d52de2ec965e101a9c75eead)
(br 63
(k 7 10 0xb127a97a845883ac7421e7a97b9542d50891f52ebd122285caa513f8c92b86846cf19ec141f5630d48a0225dca9d12e3291725d3a22e8a14558c5e1a2224de3284cbdca27b17163310f10f53a4bc848c87190a132f6a8f71742ec5d6b09790d4c6acbe4aad)
(k 7 9 0xd53ba24195ca29daa870aea3a591d5aa56a2c5e95a21c73728a10a11f5ca1f55a97152528732267d1d47156a2dab2f07d549014c8972a5aa0c940512975e919113253954a0fb1d0fae5054cfe0a72c053a6f)))
(br 141
(k 6 9 0x7f80c14bd29480b545e9054899235453d133fc955af114189a3a648730fe39ac5135687380bf423c529427f7c88f47e4e28e8f12558a0a1f525af9fd1f3986f28e8f07d509fd0ee5)
(br 149
(br 37
(k 5 9 0x6aa248b1172f0e24a4c7355064160253a4f1f06aa951231d321c4729f482a253a6f)
(k 7 13 0x419171f2524e9fc7b9013dea68f0a5090cf54a5093ad57c813e5ea722e4f54b84c7c828a995aa5274d67f7e8264e29284f53cbc28612406831f23e1bc5d18d4e8f2422949d828a0a74d67f72880c147e92f92a94555458e92f92ab5ee7312f1fd4a25efd4153a27456ca4c71fa97c8d1615d4cc9e91a2dab1306f14513b01829257ba3ed623ea727))
(br 165
(br 69
(k 7 10 0x11948c150d0e22442792ccb1d23220e2a0ba891f64a4e5faa510d3a87ca95060eb0d49522bd147418fd8eb543c9521453a1f64a8c838a743eaa61ae512578a9e3c4f7258fd23ef11498ea4af7399174942473d78b5626ad)
(k 7 13 0xa17e8fd4e97b391aa44c712047f20a6a9193a9f53b1d32421a39a26fd4b8929256abc4fead0a192848cde1ce5e8fa5cfa4190ee515a1bce54e86f15a8f4189cc149cc749ca9486af482a2e8ebf4584fd3e8912861227666e51524eb543dd1e434fd474589bd174e8b148ab69289856a94278fea1078942a52b4fe91122548f756a3e4a7b))
(k 7 13 0x892744cd3a6f20a92a3c92a024fc394e32f81a267f0f939486c165e20a94a8e5a5059792e6615b2f898f92aafd40486a4a47d2556bc6a647c7c9ca7ecbc72a1c4867a97c4e464144eb545ec94a18bd162d5a3a66831fa3f4bd92a1a910464ea829c4654e8fd6ac74355054ec04999337e8928716ac846aa4ab11336aa4b137888c8cb1d11e78c95eead2422067f9181fe067149443606a79788799b96d68b)))))
(br 115
(br 87
(k 7 13 0x8594a8f145266d5809ec2473d476028124a12b25728e5081758650e28135696a18e891cf4514e31d80a1c3a91e868f110b92bf54a11f015a892bc50d56b242d5091e22736f4dc8c15b0919325a9bad2b14552509869154a8d5808569930d3564b4b358d52d4355d7091d725a38809fa8123280a74184754952ad599892d2c86a021ab4b9290d355254a9844aad616bd)
(br 71
(k 7 12 0x264a51cabda3dae268b22654e3e44d1f3dd2c4bc2d54689dbcae4252126e8092f92d2c49515486d71340e8e0c93cd2e3e9b06494aa78995747d372b097b956a4bd05474e51257297472c45322d502529254f5532b4b525e46525476de8fb9592eb1468294b4964241464a54e614ae5439154862615b3924a356634b12a90c7c72cddd70b)
(br 55
(br 159
(k 7 12 0x14b14f2b0b238858d255a1d48fab52a356028b26615a64c5c6aa4b411ab1da590d224609f4ad1824d132568753953a711ca9585d3c7893345895406168711d1c5014943261a789ad4712b1fa5a569b095949012a53a869e24749292a7516a54b95aaeb)
(br 151
(k 7 11 0x4e4e52b5231cb130e54e82f626d50d5899ac4e9ab3345dac4e856a2daa3261b4b2272b11db795a2b68a4ae522b44ab261a0e289a4b1d0cf2b0d6ad6aa6c4a8bd17a95948e54e92b0fb1d12e4ab95aaeb)
(k 7 12 0xc992d2c2b4d5929192b46aa2a9594c4c3549d1e2ad1aae53594f231214969aa3919254ad94923a5921395d7332622b49d9c8f12748eb56424151d3f692355ca86c2c28a9c89d436434f8581e29545897639587b0e2809174aa2c44a4a3c55a868f1434c93952b4fa58a0923565092d4e23c50d928729e60224b231ab414ad2d364950d1922757a52cf42757a6ac8486ac451d2b94a55d71f)))
(br 143
(k 7 13 0xbd48c258e72b0f1a7c2c90a0a58a6c1aa991aa72a7642eb0969182550d204d525d3c73a58415211053ad246ac9420d623a9029525d3e160ea40a54b14d82b492d1c816aaf5d69714a1034f22e9612c73959d6a7)
(k 7 12 0xb13b91d458f65d2943c52e3b8f6c914a2246aa64eeeb05494288b563a12a5d446020b5758b585b55ca1e2eb64a1c1cd13458bd4d85692a92af5d65ad4b11616ac94d9d61431d0615ea442956ae516a72a1ac935dbc5e9fa255026accc44d334591d324e513372b55d64f43840a2c8705293273959ca1cc876493d4f2f)))))
(br 133
(br 87
(k 7 11 0x354f1a3843c954abd3245295a434ad4044894b25101495aa955e9840e57ea952a146ad1faa5649bc50844864ab32f72bf64a20ad520a9d8095a4aa6441532438951424a8711949537880a0480a3a72a3c8c91d50b5696877585ea55f2b5)
(br 71
(br 146
(k 7 11 0x2d62225eb51ca794143f4c272a54de990c61cb1349cba88af4264bd2b5fa06f2552f729f4ad75b24ae97a15dee1925695c6f759134ac51b25faa51474a8955e87d1ca950ba25ee588d2c49d2f728e54bdd66f5a8bd51c5ece54a87)
(k 7 10 0x91649ec4750d3f4e5649bc52d7a15a4ac4d1952a9e8b17a4549539592464729fa951faad52d043f54a20daa4141b60ae5083989cafd4a95a354e52730580a647b9f2193053952a474649393954aeb8c95a10f1d273051113d8993792743b9602b5))
(br 99
(k 7 11 0xe67c939325fa1ec3d85b5fa89c95323f72cbc495fa3952593c7c4a94a22cb11aa72a96267f16254882c04388fa80b953212f929f472a254a1ca828a2c9dab014e86aa1af1272729254bca0a633f89bf52a6f)
(k 7 13 0x3f48ead492af4788fd414fa285055a9291ce4a7f21a4e95a6a89521aad6488fa5f255e93223ad524a265cac90fa4945686ad1cc992cbd1f758ad89af4ae146494f93f5822247d28e95405aabd438fd10d4ab24de97))))
(br 139
(br 87
(k 6 9 0xa53548ead44e94b8680f34b37a55aabd15a256954544ac357af1064c5464bc63613a225324a9be56fd0bd2544ab54de27a1963ab5078a54e2bd17a9e8a18eb550eeb)
(k 7 11 0x75a5ca71163992e53a5675c7c46d626494a355d6254f61aa458f74b46c6a97aeb439fc274c78292b405aa868259932b11d21aad404c9a5a5c4c93a11325529011aa5894112d4b2b4ab1dfa0b1294d563cac0fb255292ac92b5e243449656d513b1d12a64a5dd66f))
(br 145
(br 55
(k 7 12 0x294bd24ad51aaad13d828953545a9f48d8976aaf64a868b58ebe431d2a8e89d29525254294999287ca836f3552aaf0735893a12d4a13da8a55aaa795821a954daf4af56bf43555e2c44f54944a944ce4a990f6589aa9563b9407172af53a27b053958e2f4ad22627b33828f29d099c147963a069915e63a55ab01)
(k 7 12 0x1fb094944ea264dad49981d5251f9fa957b8a5354e50e54c94b250e54c93b0125439602394a5928324e59293d2a9b8f8a52744f4e592a54fec71aa788992d4e22f439532fd3c45e9fb2f929252d50518ee513a41532d580abc12b0523ab524abd7b85ed143892a92d4dfa728fd3961a3c464c34fd2943c4fa8087e9964abd0817ba02b5394fe3e4f11e2809ec4957a5ac6d5e87))
(k 7 11 0x11d3e4398e2e522a92bf47e9cb0d35486a967e8bd7b9ca8b0fa1f3255ea721033287547ad4d58e9929b192528a4a4a7522a1f64ac90a13888f92871284479f6931d5a832c957a1cc8f728bd2320de99929431d0fa5097ae56abac446c286849696c90eaa4a4aaf0e507372a5562528a514b2564b1dfa2451d3948690da5abc829ca52b1df220a5ab24325fa82864a3d6a710c7649fa950c7a5c95ee7b))))))
(br 115
(br 94
(br 117
(br 134
(k 7 10 0x952445691552d224e87928f09212ad4bc7c438ba4ad1d408419a451a0490a967514b92a1279a3abc8f94e29c569ab0914619d2a5154b3cc968e9f12a29ca3a555e12af140d3a22c976a91d14f3b29e84a4b47519bc1d4de244539e53eb7)
(k 7 11 0x8aca4f11364f92ed509d909378ea2a27b1d1163cc55aa8913145a7a22e528486f19281045cf4ba4f4e2f18aa546a8d58eab415eb59ca3a4753b010fa51d553252a224a510e9b15a33a54973291f1364a88aa7f3b27f4b518954b9bc255820b5a3a0295518a2ac264c54e2af4085a95e9b112438f29f0f2950d297909568e50f30921272cbd124aa5dab25))
(br 129
(br 71
(k 7 10 0x28c4eccf3d1413e96ae50f3404912d8a34d889d2d176f0964ac8b898b10e2a34d91d22a8e86ac769e8b4244aa02b59d89592c95858a6e7644d01255173d61d1c07b2967b1327b3b2d91622c7b4adcaa7)
(br 79
(k 5 7 0x3c422495258711ca89096959da742024b2dd3b99a8ed5)
(br 55
(k 7 11 0x394e2869129d26291a769523a22a72c651d9ddec9d8e50b64ba7491a2cd62c4a321a6aa568e9b12a10286cec8751901202951ca894e86aa246a9f486a026b4b8952b51628c9d22c4aa029716f51cc94a99d372f0459c5014e93b28e8b4a83894e7921a3c90151ced6e254519166b162434d54ad1d373f)
(k 6 11 0x4651d23b4b14f3b1161ca8b438448fa1d52a8b26d2e10d354fa3a8d6971ec61a268b0d545a1c9f2f))))
(br 87
(k 7 12 0x13d22a950f1459363593b2028b5389d3c46ac0480a9e9723072c640c28b4ac844aa03150956a8d5a5c968e22a7b1e2246a3c852f40a2c3c47920516404893dd2d4ef30792562a11695788809e34b35880a048aa2452e4a791e22043ca3e2a9553cac0a9d65394ae4a80bf5023f53a404ad256956accc788f1388f1103154a8b54948b9091d435011aa80c96970b)
(br 81
(k 7 10 0x12344ca3a269191e9b08f4ba7278a2a9f84e6029d204f199cec2029d43486bc4de4f851e13251314aa4a80c542d6629291d4954e4551d22b25b7c4d1f4b10e0953c93af14f886bc49088b988c13947992d2d1f0b)
(br 75
(k 7 10 0x9d8891f49b6aa02137211e3151ab254abcc4a46ac852b0b0d53e9124a8d5808d55684abf4d59d8d54049f85ccc8683ebcd4e434d511f0b0979f5aaf39284264a8a91d13934c94a3cc5ca8f899331ab094340d23aa2c494967947c542b646fd4a84252a476268f22a8592f91b56034b)
(k 6 8 0x14420602b50e54e9aa4f14e13d3a2b5e31f1190e3014e8d515af14a9bc184a25a9e242c78bcc9e4cc3552a809e32b09526daa22a9578bccdf3f))))))
(br 96
(br 86
(k 6 9 0x2068f27424c8775d14226934e93744d1eb52961966610e64887255268f75c940de64c2d46578a492a3264b0b4b84aca606fd0eb40d1ee5)
(br 74
(k 7 11 0x325150eb40d1ee53542068f7286f2568f4660a1d695c94929f5ab5d0eb8c8aeccceb82a748a8af206759cc75a3dca08b95c5406f39abe573304fccce64ad25a5bae0a15e2bd17210af95ccc396de416ba0794fc4696eb09f8893b0de8b8cc0dab3d2aa246760af3992ea5d541bcaf398af6ab964626294c5606073047d2e827592b96160e66f40c2046a9bce68aabe56fd)
(k 7 11 0x4c86f3a89ea64ca3f41cdd6819b51e891225186532475c953213249c0c4cbad1e7d13e40a3a3943ad1f1d2661ca871ca40a8dd7253ead482832ccceb8ca7425e3a1d64f6069d8c89713d4ec0c133318e89fa2c932767a12172a664aeb3e84565679cfc9f8fda48fd72a5c475199ec0c9e93d496ba0798ea7b4b24a4960b5d27905474a7274e681bad12d5)))
(br 100
(br 114
(k 7 10 0x3f49e8998ebac418eb43abc21303087278deeb979034f95e7312a1e74b42d4605d92cad0b5792523a8ca12908972df2f929f411f97cf6124f47d92a55d68f2469784c92343d2c37a8c27e76950958483892a5b1ec439ad324ec731ec8753cbe070d)
(br 90
(k 6 10 0x13f1e2519d73d1379ec0475a071d0e21e73f424fa568789033f4a87111ead1027883cd2d1e95518409c4ad578568fb5d07d78d248e89f3ea043caa2848f19fa55d725)
(k 7 10 0x14b4fe16a312e338a5cfc9e13253ced3e0793acbd3b378949d4949473b84c0c75925578eb2bc3ae7aa39b9e227aaf08f8094911e5992a8dfaa523a869d64349525e479e28693f4252b254b8fd1364a909479e32524a84c354625efd2130d061479e24bd4b86c955ead)))
(br 97
(br 90
(k 7 9 0x226a105791f3d79a5423e262bc2ea3e7b012264fceb2be5606f4eccc8abae03050953c44aa5de64bc80a64952029799879d344ce0279cf55e12e4994547cf44c91e40cbc809154fde69575c944b8a14055e2852528b01272b889ea0549a29c5d609d3789d89a844e94547c06071d)
(k 7 12 0x12f332bc47bac3791e4b92923e064ed2b57bf44b95e22c47a4606244991168f75c341473aac44ac9747a55d61c49796265242978e27504f1bce247a56065542674997a7a4ae1a2672f80d149e92b868a2cbe030312e4ad0181a55fa12b2b2573f037c66724652147eaa0deaf9588ca226f12f1f80ccc20c9357895c851e27f1d2429fa232b37bae0a9d))
(k 7 11 0x9d8095b2f22a54cfc4da96970b652c9e52c9b4b87b26cde0f258a7e6615a44e029d848389d4e5227012a444c4ce7a7980a941d4e586ac486899c65624be26ad45c0c22e1a3e94a03ecbe4ae55088b142869d4e55491d23aa11333894e425034fe3a2667129dcb194e884a4a970154ea3e8e24f97a2d5aeb)))))
(br 117
(br 100
(br 71
(br 114
(k 7 10 0x8eaa48893276a240ea32bb5225a94a2944f83acde16b51375b93e913ec643e9da1d469798368d243d44759795d1398cbb61695023a79a99f56e07d2bd4c1e4693ed05e652d6104b9f56e438df6f47e5e25e519374abb49ba82979f61725)
(br 102
(k 7 12 0x25537524a5c949fbb42a5da2a4ad92adc5a82c8f29527f5392925769152969bc944aa2a92bb65e08fa54ce254f32534bcc438de2c6a592cf30b64bd4cae11f4acf49eaba2b495a8c94d2494b52b63b17037cbe4a15a3ec94958b92b52d6145c3cd4d6a1da950fa3c9021bc5b4aad63e2a6b57ba7c21a3e1f4975a88aa4a889e4430f24bc7d2ac3)
(br 118
(k 6 9 0x2932524a829f44b8cab50ea15d8c9d56a92ab4219172771b9e92f27c8db0e5258cf746c1d53b9ccfe324f519848a9a37318a82462f1b1e21a46f54cfca9c564a95)
(br 86
(k 6 10 0x13e1826d49932b510e518549f44a42d2f08712e57a98974de5e859d6ba21675304a5a6f2f5a81cd6a991a52b25)
(k 7 11 0x18642cc32e8913ed74499494c849cf62e1273d619b45486f9793e2a46d8586d06f9793f3d8aa944f6024f54d4a8a4c0436830d0b9fd74fb1906f9789512a6d0de7d4f849a55873d8284f90e9512f09543bccae2558685974255e624ef39792f23e954f84ba5586576167d9295d25f010e232c648b86f859864f8c1499f63ab5)))))
(br 120
(k 6 12 0x3b5e647c79858ed03e96b3d829154a5da712653e951daad0f21fc3fab56e12643ab55e13d9d93da3a54b504b8ff5351c990911a68ea34abb44ab34114909f4fe28dda2761568e711da594aab53f25)
(br 141
(k 7 9 0x859da7f0ed829ca2849b102a3379252f44dd2550b9492ab4feb71394556a10b9bc957a17b257688324a931da8ea1d5aaf095768a4c7519729214664a5252524e27a959ccac528fa3b52a91828b529480af44c5da2f498a4aed51932958a84495f4aa8c8cab59a9f)
(br 148
(k 7 12 0x25c9f1947d5a94b191da66a8412e7125e4f9f56a27ea112e549f5da04faea728a9c57a4659b251da3b4fe4245d454bd146cd02a6757995c79a04408e28797986ed4b92524a848e31513f9e9424e5154fe4a1c48151bb53e95)
(br 155
(k 7 12 0x121216849ee72a5c0728cb1d485ef2f438ad3343eb948e8910f29b1ca99979956e4f19a5e96a22b0b4a84864a953c8bd2d497a561222a92c2dca25ccd1255192ebd07d4c942e55b9bc4a8952b612728f342439632ed7b8a928465334bd0ca1964aad12250b956e7f0715a88591238c957a09943b94bd3b44752643ab4caaf)
(k 5 8 0x4242564abd3348c92a92bb43e88aa4a95769256690112a9fc956a9f2320e2b52f64aaf))))))
(br 120
(br 102
(br 79
(k 7 11 0xde8912e379f43e87d47882a2494a229da8e7d6a8b556a0c1f50d8b96e2227d225aaa72424ad1f88876ce49ec45464ed1727a53c451e1855a0a733964611e488a8e9991153cf5aa9509727e829aab53e8ed242a5448ed22e5287fa3902d550895c5c9fbcd3b13fb9d1c8b91f9da3c8ba76a3a8d2a224419855b25)
(k 7 10 0x9590bcc45de64e9fca296a4352a5890b24af345dab1f06f61a9c1a4d521ab18b8690812964ad52c5e64ec829aa9d12541522a761a3c14b19434b794e296793f853a3c3c9fe7f25488435214ccca6aa2d170d54789116c973fc955ab7))
(br 94
(k 7 11 0x9f13e1464fce29f888f313b4f9c41fcb17983e9464ad3338c453f3d8a818517312764ed3e79cf5aa950fa24cb74581c5173d889daad15a0e2ad3289f1224f9c62a45c2b62e20c9785a2c45d5e0de714fced2b0d)
(k 7 10 0x27445a2e22c89951a59fe4aad152829622c4ed08f4890d4f90d28657054e84fd0e2ea848f13e769c5055a84653b2124b0513e28e5d579520a3abcbaa11494fd3e7d5a86f20c464e244a7cf34ecf5aac3)))
(br 130
(br 102
(br 79
(k 6 7 0x224275067d0fab514e9291b0de9d808a70f32586adc808b5928b57b86f1a47953a3c14937ac4fa4487d2926f20542d5)
(k 7 11 0x76ac48f0b14bc2c242a4947869c5625391d479bc8588bcdcfe42cd59f8a48b580d147bcdcd597848cfd390b57bcbd1e8714e4449d3552e1014ea9cde54d3b2741e53f4893aa747b0c6a94a4bcc34dd1b488b113b1d0b0a6ea79fa463206f5495152562274e2750a7478fe918688f24a53cfc99a5c4e91946d1da49be02b7))
(br 97
(br 106
(k 6 9 0x4cd2116e2d4834793720d5e2a48f4bc5bd7cdf2b14e2dc8f2c85754944a744fd12a925e9fa84df1d16a20c6f398a12d44e86d2752a6f93a2a1bd2e9f)
(k 7 12 0x11b3ea1aa909fc961a8d8b727e56a10de5793e27d320df3d0df0d608499628310d609bc9747a543b53e27ce61f4a4c04768831e5261da88cacde9547ad45bc4752b9b92b4a86d2560241c9d1e0b641c9d3e0718eac52e48493a7c2e8e25549ea25831d23a8dc044854e99ade0e253c34aeab2afc0447a564e54cacde9d))
(br 96
(k 7 12 0x40abad53940418df5109f279075d36a25aa5ac940a744c75aa21c9f5a82dc9f9e86faa9c4654ec641bd1e147959bdaa4e8b121c539626aa4c5a89da9c3564b2b37a7e7a95083a889911e1bd4e4fa25aa13ea71274fa0d3a1069321c23d063553b42dca6f14b53911929274195104f1ce8f252321ce233b37a7d2b0d)
(k 6 9 0x4fa1a790e538a5c1bd12a913e27c38b96329d04b8e88693a4b9bc5255d3ea1a7f3a90d22a4b9f53e097a49f43fa9dcaa1))))
(br 90
(br 97
(k 7 11 0x106a112e4bd43251324bd1f0112f378439ee9ea8497c0480a555e42c255273d3351f370d54b91e475014084b9c5da5255d4e881274609aa9315e5d202274e311142ed9e8971031d3b5ee0fa47a7d9a04e9bce2971daaf1da60a7c1764a6689bce53f76a3d2b19)
(br 102
(k 6 9 0x408a547bcc5391e6f079cdc6f9f90b3563e3554b216525ef37978ad15b1d2969bcbc475ee4766ef347a1c495154747bc451e0799295b116a8952b43e8ed4a8a712b113ca3c41a9253b56329f)
(k 7 13 0x9913d6a92a394a59ee89c7489ab472a16954789557a4c102a393653c74ed38853c749b8a3a5c946a90b47b94fa59488b952a4dc368ea8f56a1c8e84f63a818c8710ea8da0c47c955a4645f697254aa7c25c52e5e9f6a860a9c3546f348d597a5c6aa7c5794e4d8794f9c64a4a440c543cd5e24c871e6979bcaf9bc952a27c9d25e1bcafa5a0602bd)))
(br 140
(br 102
(k 7 11 0x28d1114ea59da7c3554e4f8911aa9d1118fa551ec306a9bd861cc569948eb550e24a1bd2a53b553ea106f3b62e0ada292a47c6f6ac5c445ab2f4384ac449cbb45893a4052a6f61876a54ad0ded54f8489e497a52f7113aa91d329496aa756e97)
(k 7 11 0x394554e25263a1c5ca9d22e9291629a92cbe121c5caad09da4a668b8ad25c793964a2751d8989d53a842544251e9722a3dcea12e714aa85da16e4bac4950b11e6954bbb53a47425ce24194f3d1e64fa545265e9084ba7c9388fa5e06f34aa75aac308f4993e0b147a4e3a194ad16214530ced3e61849ceeaa9586837c2c858ae47a4c1bd2a56a7dca0da9f1ca22e5d9e88b13f3b86a54538e681a75aac1))
(k 6 8 0x1bc29e3a4f2744be3a495ca97089d04a78e91d45525729fc2c4952bd3a11d4b9bcaf7684e91d4b9bc4be3a8aabdaac314a204fe6187bcbc92a2e19dda7f43917434d506ac762e474d561a9cdecd))))))
(br 99
(br 121
(br 100
(k 7 12 0x224de224953dd3457e5e57d4b3dcf49286f1a44ca4a5d25e90a3284a967a13315095a76959ec24da5744be7b0912e5067b212825be5e3da17253eb940e522547253a91939472c94fa0de4996c2a4675394f3f8929fe7e7b1ca9fc2c3a93f9281ec678aa9c9311e9fc2e764b22a92b0d2aed0c326f094a94a255da106a10c39fa1295187018a84a9ac7b15e95a762442aa54f67f137a8a9657c2e4acd)
(br 120
(k 7 11 0x14222d2a6d11616c859be7e7d041c95621ef191ee4ed63255293f10b379624b216af4abb404b4ac94da2c452c4acfedea8c949f9164c94258c54fa1267d2643f95ea10499f4f21bc7d12d164ac7b9f95e959eb545090b3b48b8791ee52d54a83da54528952da9d916a56a962294953d9fc588953dbde4acd)
(k 7 12 0x6a9014e92f72a765b11329e5e8b1ca2c5aa0c1394afa5b54ed4a94b276e513b81b553a3944a8813e89558b5420461a55216a8710e2b772a752f1902ea2caf8a81be4f090f942cdf2516f1d24a8482c517391ef252663b232168e94b5b90b52c65ca0f24653a5786f29c2d9f4ff2712b80a321be3b0315e394fb156a87f2166f1276ac8d9aa1)))
(br 123
(br 100
(k 6 10 0x97a1648d0b23685b0d2b0512f80bf43a88cd2c57439d54f72342c3db0d2aed14214e7b52891891a332f769ec3db0d2acd1124a8af12a7b9188c9fa8ea856e4847ea3aa10fa76c6616e5)
(k 7 13 0x9d1869516ee516ecd095578b1294b73f84a9372342c529265bcac29dca92a021ec934ad2c9e202a5254e614e91123251335b89d61c059a15f23236c341c1442d2a1872524aa50f685a55da42cc3122b766bc4528e54c8458e27f4992324c9d045a5646fd0af40b3586414a523a8d89b91b956ea1))
(k 7 12 0x202fd3b430dfa9523a80b551901367991c05aa22e930feb70c38f87d2dcfe27a9ca5430d2a5054a28293cf5ab012024b37c8dfaa111daa9018a901528990266ab2f3ac34499230a5cee1a84cbcf64bc6f0971be527161a55dac9095ac4c99196e619310b15053991a2e957e8a52221639eaea6791a2e9576822e895292a7b122b730d9a0a161cadaaf1)))
(br 121
(br 97
(k 7 12 0x2066f27c495ee81bb4d513d9d84aa3c4e895479016a9bed640480c547bc968e227292529576885a5c23aed4fbde6eb522a102bd12ad527642938814944baf49cbb5ee2f44f91eb513e2434747d2ed581c644a93f2be4a3dc2d525455029706550abc8f668af3dd0376b24a291976889ad4bd8a88b3dc4fd2e5789f7bad41173f4b8a15784bcfdeecd929314941c5259fa5c2f49d8cc0c8c8cd50abdaaf1)
(k 7 11 0x24abd24acd13ae509dc0c51d2c3dd3640e763948ac4c3951f2524b6fa5a5d7b192842455a3b52114545ab49f9ee2951222c0df3f459fd5b2566bc43c52e1e34b3dcfe23280a04f11091e4814b947255e9150454b87f51c959a24b3f28c94c0cf77687ba3dcac9))
(br 141
(k 6 10 0x1da832d45ab244199232466a0d6f051e28c8a9c7e0a49501105a49052d603610a16697a5a92a59919053e44a982599babc7899209164a54cd0f241a760a4dc8319c3896d6a9f)
(br 133
(k 7 10 0x3b5425acbc8c942899051daf120a669db19389294a8909c490a543b49d829fb494965e9712a2247ea55822d478a0af913a4951d5a97b4938abc82992254715a9420fb491da8296a711fa3f4ed38a549bc952e49460965069f)
(k 7 11 0xb541425652c93c42dd3a2763e3c4b53244e94f190b533692a14950157c8c5b92911d4052e9d3c47e0cd12aed5096b290e25ba7492bc49e465050ca2d50278c8d5e8b0652552e8296a4141c63a80a5d3a788b519a5abc53e9b)))))))))
(br 128
(br 115
(br 106
(br 137
(br 103
(k 6 9 0x2563943d93b479e67a0f69321c8f56c0c72a120f7354bc72a133b818ad2d49921a56c264ea30fa22a93cf53229c455279ea64ad5185595a8f27a56a656ad327a0ce7d45d420db411279e9e532c7)
(k 7 10 0xa11339e92f4cd5a8b2664ad3593845a3d2f81a742dc8f4e84bcde9d8193b08f9d9372f518348a0a26068f22a81a672f45af41324d4e54dad449d3ab78f89d08aa734745af48a95d52535938792b55681ad51ed31034e5274e88b11c5b1e44d9164e6176f4c84553345cf48ba664e51545a845261a8e89ca2a8b9eaaa9907d9ca765e27455a6493a2a890a0a662a84a6e3ec7))
(br 129
(br 151
(k 6 10 0x21c5aa222d63aab1324750ebb19e5bcec17b158493b8b89b5a89926c84a2e875dcdc5096a25c87265092d49ea082dcfa17d029723c875ed0c3ca821366f116cf23d6b2b)
(br 103
(k 6 10 0x27b1715a5085a932a34d6771d13d284993c88ca2d2a4ed4723109505120a1448794a91f170a0d0ca194cf29908f8bad67b271165a88b2949ea64174479f67ab53c8a09e48ca2d2b2b)
(k 7 13 0x225464b9273b9274645dcdc505118ca3b674385b85da664e4dcf413a4cd6e4e47491cdd36a32329517a5448bcdc8ed9d76873789d2649b13610b40a5d7a2d4a523a992b5768709ea7632952fcfc27b194a88c91940af54626e959bc993c89ec749ec9c55a172b5aa3c294995d96a4ac5286f4e87d5acf4f223ab50a52643ead67abb439194a81eeb7270d6ada6f3b0f2408fd4492726f3b3eaed469f)))
(br 133
(k 7 11 0xa523a92a248ea4a9b14a5e8972ed362ec8fa5c79448af25c8b568579a7374ccaea1a56c9c294a1638b55dc7eb2872322bc99b1c92b4eba42533398bd4b884c7d314969624a7924a4242847986c958f5993a543ba3249c439373759cde4253916b27478ad4655e4e5170fa7e8b52b613372468ea333f11256884a24ad9bc9d9ea313f09d25656af99895aaaa8c74284fa11f2b4ece4aea1a34caf95c964f05)
(br 121
(k 7 10 0x49e5e233091028fc9d2a9711984a4eaf27e1d47d21226caf8aa065e2be2e1ae4ea3256224a5cf52b8b84bcbe12232a515ea18a8a091d92a2f4b13f3c91d45d3a57cae4ec70799f84f54a9f15a3cabe2e09f4495b4b13e0beb59f95f3d938b52b63e27a8126aad12729c9b4484da8d02bd2461e4b540a64aa8a21b6324f56a3ca965ebb)
(br 145
(br 151
(k 7 10 0xbd12e892b42055e15e4bd6e4e6b4ac2676349d4a112bd4b8a49ca7d554b5256794caeca08798a851c5426495639cc2546b5ea5c408fa434f2bb84a6c31cbb3985ec645dab55e2128aa6c9997c5a9424a97a56abeb63f539456568b)
(k 7 10 0x52cd349c45e728aa969984ea064eaf23e3789b4ad5e50d9e1165f26c5293b190c74eabc8aa4e24d6a22a9394d4a4553f49d32cf9e9e407b9dd9e3220c4c94a5095a8b02fad9368ca055e4544d9d4b52b424f1944902a513d3f50272a1a9967a8c519164b8978f8408f5195792724e5f2564d916af0733d9094dc7d8e26c1e8f2fd06b51c9d9e95))
(br 149
(k 7 11 0x4792a11eb582b4c9987922a5654193c1532c709b5a8795287928a1ed2f5acdf054caec0f2a519e37a649f5d84aa7ccf6988b20a992744bdfa9ea958e16a50ccd2f12f408f74b1324e9430513a2ee7a7e8a12962a792ba7ea555e23c4f95e27d3a2bccf27c8f3ccf46399e23d5e9512a584b59bd3211ec74ec164f17)
(k 7 13 0x1e45ec6407d4b9166f27d6a4c87d1e54b3d02a8f33d3f54a27d7a89038a1d5e08757d9cdead16a529321cb051faa512ebd44888aa6529328756c7c22a30abece13e274952fccc93b3e8615f6713e27e21cf533435d84ab3c828b0abccf9ea042049519e799ecd6762bc3db3c4f93d4955e67d9c3590f37a584ea241ca53478de9b2661fb599d8a6d0696950e53e8da49c5bccd3a1dc9b5ac163ed3)))))))
(br 86
(br 134
(k 7 10 0x1453945162e5109585d97a657610eaf25ebb12740ceaa367a84226e5ae850e465c65e4be2735848a2aec2f4cf858cf91a8d2f92cb445d4645d2b47d2f4592711336c266a21252d458ba8c84c4c458adc266a40e8b2f3a9030711d52e45c252a52c69a5c43abc4bccf2be462b72785a8e4ac9)
(br 85
(k 6 9 0x7bc944d4b7348c3090e52561247c759dc8792a5c4be3225b2f89830a94958fa2c3de4a729254a83d9844f9c56ad309569844e6b09257257b84a9c56acf)
(br 78
(k 3 5 0x26422dee9a9cab7)
(br 105
(k 6 7 0x475250eb3726b27030c96163f63e9526a1d63a4ae4a4743aa07115abdc4aa6a475355a935445cb13)
(k 7 11 0x13912d28d2caf22628bdc518df2724e8b8f72563e2553539626256169712e489170324e25b5721296c9e162d45491d5acadee0b69121237a8c4bd2b49dcab581b3c4b6260b596c4c1493ad2e5b0b5195e44d0b12d49616a321695abe4e25e751b51d12b257591f117170b59ac4c8ebac515165acadeec9)))))
(br 94
(br 71
(br 123
(k 6 11 0x92c7c4b5398ca3a0b54da5e3e8b8b593bcc56e2e4d6328ec0c29c7d9c854d4b4589b5acd51d79c4c8b8af53828a2753458730a2af929034956b2b)
(k 7 11 0x115b08958bbcd0b25a204899ec4c4b5151372f1368cce62625b3952e16a31174ade652e16af084bf44252b25858a096b3989b4c4b9135189527685a5c9da16a33e84aabc255569761812a572ac2f79cf44acad6b2711d4d91213695a448a9fa89a09131ca52936a3288a38c9391e64d9c56b03))
(br 91
(k 6 8 0x25e9109f9bd461254bc7ea68114e24a894b9222272f245470d11f9290223e97a2418512a54588b213131258fbdd22ab1ca4886f40872a9ce20fd1be4e81a95129d)
(br 81
(k 7 12 0x10b12aaf12a48cbc75a06798bb919170f3968eb5ac548ac65130b5759362ed0324aeb37cde5e2171924a9b57a041026f22e6a48dca5a9193f52a1bc254e58ca9c9aa5a8ead4e29d246938958b845923151133b9367508b64a565e26c57a044d9f44da564b0d)
(br 121
(k 6 10 0x2ec4b8bb12f2e93f4a9ee978fd4c1bc8b9a96a0baa54481bd8653cd481a4e8ea5a22e7ab53884b917a59174660693cd52a9d075a9d3a5a82d5252e92a814b889cbc255d625d397bc7d16ab)
(k 7 10 0x451d5130d0a64da0485a3eab1165d89d246561024ec8c61c0d364ac9b93a21253abe1b2326e86c0d132f1170ab26e6b1f698810e244a76462ac57a049aa7656f70d319eaa4bc4dc7d2e434810e6715789d2ae8295)))))
(br 90
(br 121
(k 7 10 0x12e4b51d5591d4ecbc4add626def1f13aaf04abac8ec0e564d895abc4ad5f2726a93a56eb2b68ac0e7a8f06f2be560972fcfc8acbcaf9e83ae4e1762b3d27a3ac7d4d8af3acf795cb51ec902fcfc8ba7c4d64a8bcbe7abb)
(br 136
(k 7 12 0x1f49ea6495135394e24ad140bb9fd852b9689f15ec322a81b3c4b93e51aee7a33d2a33d533ea048f89f699031172b67826cf24c934226f740e7a953daac958f61ec57a65a69d21623e4d758af2a6eb958f742c9ec0d2b6792b2c295a3eeb1168e9cb036191323e0533ed864ee523b0324a9e9134153d2689f3ecada68f)
(br 146
(k 6 10 0x175ca7127a951239e8eb3b9532ec7bb3c97a0a7b9c49595a043dd9eab25e6499e2473d13f4bd767740a8c938eb34e3e23e97bacee1d72745e7a1a71f42d3604d64abc47592eb34c514ab69bde568f)
(k 7 12 0x7289a4dcb4558c94d94595c7445c434c5152e902918f712b8aa46731718aa059240c454bb61207096784560691a05773d045d3e7d40849d3e7d24e8f2268ba469d69891cf59e264b08eb40d239ea0448c5251e40c4e5a02c9767a818eb2423c91a26819eb3e5ea3))))
(br 78
(br 97
(k 7 11 0x12797adc3d92b112564bc4dbdc4d9e66a4bc7ba6cea11e2ec5c2e91f2748c9b12f2bd1f5092740cf32b4abf40978fccceb23ef723e3ad1f275b927256af15b939ee23d2b75cbc7b92b93c7e230513d9192b2564d54597822696c78f9ec899d64aca8bae4e81a3e224ad232571f7e84ae4e8f11e91a564e5278ccbc999278289b7bc7d6ee5)
(k 7 11 0x11381a9c95a464ae3efd27ae511d9589993a2628741222a6cce3f050aaa644cc4440d1384ade1a12b4ccbc2a53949e564be26b723e47e2622caea4e38a66571182820aaac4e5e9911325d164ac894cc4422c9b9188fce52795addca0be93a572d2067923b4124642e4f090f2509122a52795c5dfac7))
(br 82
(br 99
(br 126
(k 7 13 0x4abdeceada3e7b0791459e456b68fa2c8f9464f48997aec7ba5e1e48aa8d9e1ee3e9b1239289ec9e120de4795e8907d648f22ed433d8bbcc97a8250d371433d8bc0c928793e9170a1c2c943d9e69627f2345d270b3255193124f4113693a97254ac2c4a9ee97a829291f4f4b195f2f11e57bde2f2b)
(br 150
(k 6 10 0x16c553947297479a564be264ad138293426e2685a567d12344d6e226a3226b73ed048991f44d32116a326622227155bccc8991379c24919e648c47c2cf3a982c90305959f325)
(k 7 12 0xe512f45e73150f38ac944ae6616f1f12f4c9465bc8dca1325b94723213033ce2a4cc798af95c564b4d25649d3989923055a572f4cc4dca3e4899928b0de3e8ba36a841f53222cba22e999f672a31323e89922cbab722f1124e8b89984bce2a22b2b48c43a4e57bce4b3d)))
(br 93
(k 6 10 0x7d97a642468ba4acf1239ea5b2f9ba8c4ae5e28ca1a2bf44b41e953359423ccf53226f2d27e7d5188b92d928faa30999be7a47e5a9982857a8419d432f0ce8713e45d2567a8dfa81)
(k 7 10 0x25e9924aa325e818959668afd1e61119e9b45d495d62be5649cf742c7bcadfa8f15e89a568192d4bc44e5eab7290b3dc72c0d1e1f50b26e81a271525aa0a1247b9440a17255189b11754d46811165793f49d470b0f255c0dfacf)))
(br 74
(k 7 13 0x9912b63c942ac7b9ed864ad8f11222132ab2228f6784be569963b9429c9e93709648af33c50b1c28caca5689b1e2a1ee4e15c6b146a7256cf81b253222a93b1c3c9161a72b4792726d46c99295545c4ae4e81b3cc30f685a561e46725e95a2e06c988c3486956678958f7175544ae2e91d058e2bc4355f2b24e206699165d8ba461165d2649aaac9395b1d42fd)
(k 7 11 0x85c953626656c71fa4c92f92c344961a1e50544cf724695cbd8e0979ef234cb1dfa6d1fa6796e091cf57699494fd2de1a25e8724cfd0fd919764961695a5e9911f4be56b7639f45b8c37e8cf1fac386867a5e9925eb70a3678fd6189dcbc25e5ec312f96b3d324bd6f0d069a066f67a3cfaa9))))))))
(br 123
(br 105
(br 126
(k 7 12 0xab45c4acea47d1314139cae6ab70959ce2e0738bd14ea48d1792839891184f62748f3aadc47b3c39a7c184893248aab9aab45ba468b84fc2454d6e55a2d179a88e91d91aae4abd19e33c7b918679ec40a7e2e95)
(k 7 12 0x19e55c942ae224644fe872727f2345c4f854cfe9a45e732b28688a4f1f5ba744745d9592b6785d07b23d3699558cf0fa9f0eb4fa748190367a3c2653e3d89b38aae22b513a136b55589d4f87f27d460ab5ac4455c951e13a44cd447d2b11e8fa2557255baf413e55c456a27cab11e55af66a0b733cea27ccf0da38aad6b118e8cf2565b92b67a3c2dcb58ea4616e5ac76562541ecc2b59aaae4aad))
(br 99
(br 102
(k 7 12 0x8f0cf8d89b9189d29656b712a23cb782a0c27aa59193d123204939e8ee95c9422e5ea579a845091b25ef325e8f12b97889919ed4a13d3dc444251725ec39ebcd2ac912f33e561b55224d230ee95bcd4233c4eade0a24af308fa1c95a2cb2b70b27b5284ae5e2572f504711ee46fd12597bcd2aab)
(br 114
(k 6 9 0xb7529332f14b91c444cc6c465868316e46d134c92f4eaac3e87d67897a83237e91319f1b11b5293d3691b4bcfa4bdfb234c88ca3f2b12f3ec6d6ea1)
(br 130
(k 7 10 0x3dc448f8c31ed2f4c9472319e978ab1ee4b2b057cf5329c88f54c6c9794626d6e1dc9b4b4266cf3d1f4f60ee4da645b8f61372d7c9f6360f655836aae5e990fab795a945b91f88845cf4a315647cf7111864dade464bc2ae72b79589ea6488b0c5593d61ce450aa6369d)
(k 7 12 0x89a3e4bc3cc8d414a87923689d044ae124249929d2b979233d913a0a254a136619d4918932ae569524627e57c8d17a092346c5596f2b97a95420fb2308bc8d139aa2491a3648c8dcbe2f3d07b919099793d4d5418bcad92fd))))
(br 103
(br 85
(k 7 11 0x99729fa951414ca4a46c84a83137ea946185086d54cae4a0b795c945bc254a30d254ab34244a58484747288a294da7f8ca5b2b0e60e6918ec8e4aad15a30d0314b3dc4e2230c10238a3c9652cae4a2b4a08888ba792046e8f13d494da4ca944cb0e36b5)
(br 141
(k 7 12 0x14acd07cc955a494997299aa104ab36825151d13d52bf5058bb24a188bcf6961532d08154a073d475461cb4b0f94ac9b2d4753249d0333482a5a929258e86d1e47f22c409325296e7a4f495aa6a492acd8cd2c1663a66cdd1e10f6b44c9b87f1ec5ba5a3d5ab5)
(k 6 10 0x91a96831419bb241f4a5959fa2dd9a0af20c9995c95115aa0444c8bcad5a3360a19b2b64897d2c25a7b88c4c475379787f22c409325b1328ed148c99a5051da2a0c8e92758cb73792cad6a8f)))
(br 97
(br 126
(k 5 7 0x91a0422e4648d369d11b1369d91a84c913a1c57a275ca26b1f27d2aab)
(br 91
(k 5 8 0x20a54b3448dca50d3348d1b097a495b9a88d9e5cb2f2468dc7e0a9d)
(br 121
(k 7 11 0x2041273f92e8913e4ba464a27d2aab1425584b8fe9564b3446c9ac7e5a4d64a4d5114d88111f9aa5e13a40c9e8a9bc744d53a27c973e9432d496324dc3f9274453eab045af4e24c8ba9d15e3f9373ad3e2bcf6254af226975ea067ab5)
(k 6 9 0x274c92d44a96a275caab1ca5e89526c9d5ac7c2d53aaf08dcf4e65587d2228922e97a373d4e84eabc9f23a204ab9ecbc27d572525a4b4ee4753627caf9ec6d6a11f4ea370513e4ead44faadca99))))
(br 117
(br 102
(k 7 11 0x1c56aab15711192495564dc368f238902ab0812d88155a7d6b2f16a4988dad53e4944bce2b555ab44093a959f24152e415925051925f052672555adca088da848eaae4a4bc7ca831f23e9710256a7c1927da0a220eaad8ea3d6af3)
(k 7 9 0xab1548d8ab27d2f8894b05093c6d3e23c9f46d5646447cf4ad12b4091e9f27a1dc7156aae5e2bca992797a3c15d1e9779ad492aaa3ce26089a5d02f35a879cdc5ac6d9212f9ab2445a1292cb44f84bc94a53b88f9379f94b253fbcc24a893f94125b2597add56bd))
(k 5 9 0x1d44093a23d9207f4490247d3f48c94184fea555af484a4a9188fa46a094195c955651592cd))))))
(br 117
(br 91
(br 151
(k 7 10 0x1f482a748988aa1292cb44f49b226ad48893cd5250bb1544d0556bd08b7c8a9274f90a927627493790523c9d267134b8ad06f52a0b3315b2555b349aa4a515251253eaa59a4d5252364552555a241362a92a057ac9)
(k 6 10 0x699ca9d29469ab41234125a2449da0c4d5627c4e9bda625ca364af42569eaa4fa52888dfcbfb0d3b0524a27ec25293a112a9274de434494ad96a3c9d4b88123d922449d11ea52b556cd))
(k 6 8 0x1128f0d34f95661c445a8b512aab5ebcc5a8b58da1a4e82d5928709d5ab0d1e10e64ad4bd79825e8f64a1d5aaf))
(br 121
(br 99
(br 102
(br 100
(k 6 9 0x54d2f13d36d04c31021fcaf95c944acea4ae2a134959f64aa90da455454f62e2264aa522a07123e2e61c6ca68e3099e85324e9fa2493cae4a95)
(k 7 9 0x2ec3e8bb42ca99290930c61a24eb2d0c30a7254893a27e97965095289bc24c324a1be6e79037cbc2fcfcf3414aaac2e9aa4fc52cbe5a282d511d9fc966e24c8106f2ec542a68192a9493a6ed54489306d92aac97a948b8aba0b545794797b0e7a15ed525e3faac930fe57a9656a1))
(br 106
(k 7 10 0x9d1032968ba4e97a5d3b1909e9e52a24a849fc8c9b4929e54a4f4539fc9e92a4f5133fc9ca0cfc46612a086d2548ccd5872f4eaac1e53a4bcba44c8987f93a244be821165d8a94f3d11397a7e57cae464fd2f07f93a068929655a373d0be49cdf2b9b9270792764f5f1862764e1f62b2f2be32a1)
(k 7 9 0x4967eab1419189acdc9fa5f2395a844a8a0a5e61cd495509132826193f2fa55569d1f24b49910e4594e5d9792d4fc24a6d8ca5b2f5587b1172e9322564b2f6487f4dc84a4a4acfc84a4b2f15e48e7a44caf9592d07f9bcae16a11273d92d4961622484a4b2b22f3d97b25faa5)))
(br 91
(k 6 10 0xea92b2427497938454a593aac8b0ea49e2a97898c951af44b67e23c9d9381dc4ba6cad9fc948489792c9d5623ca9a0449cee23e56a928a92ab592cd)
(br 87
(k 7 10 0x4ad6acd19a12ebd8c845697172c2a5c9d6a335928f23227a586964ac9d6a9d0c3509254ad9227a4a99b2b5a91925ab532464b363e29695ad466b262f1b0c317717143278c8792373d256cd47c4ea7a4f50e256a166c9d6ad5)
(k 6 10 0x334bb1771907d49e969b9278c81034b2dc0c9ea231b61ad412ebd12ed5938bd818455020fa8f64af4a5a469b91d8c9198f89eaf45d1f51eb508c9f57a27a71093cf62e7d5ab5576a7))))
(br 129
(br 103
(br 114
(k 7 10 0x11ead3549da461333d2b6828688b15a48d1f3ed05aaa10da3f484879a0cf54a504a0c9ca74a9134bd412129156aac5055222c256793e893a467d9ea65aa06fa0a551356b4c256d5ae92f123938438ba99a3c6c44c87a387d93b567a28f1311e9786a9ac5d9e88f2ad2b2711e1cd3d8d897a3f4b6aa1d5ab5)
(k 6 10 0x1aacd2b48b824f3d3c9f532d314628acd47636568cd2b5aab514a568a71e52a226a524e950b39846d5292aada093d2264aab5a6063cd512a511b8b8aba0ab592fd))
(br 99
(k 7 12 0xcd04f4f2a0a755627497a2f3d5089ea648993d8ba75a6d50d5919235061642c2949d25682ab14ac928246e7b239393714269cf410f37448a134e7a7f23e2e1e4c929c44c5c4d4f264b0e3e1369d0cd2954e2743ca558604d99cf295a0aac4f62e35429c9955a9445557352de3fade822dc871bc6a92a42cbb37a6452849cbaa555a9c53a3ec391a844d9122247d52b265efd)
(k 5 7 0x1fa10e4abf4d54fc5c355174e87d2f4d54382762efd14222d174eb5626b7)))
(br 103
(br 126
(k 6 9 0x394e71b04a94a734484aa44cd56c9c4c941528790f3414ab1c3c89ba8c8ba555ad3026ea3a29d426c896687551c955a0fb2d15266c94a0cfc52e4aa0c5c44d27a0d254ac9)
(br 114
(k 7 13 0xb520a5586f0954bd599297496c456a2acb552a3c2d67e16a8f436ae2858e14325424528c7509f4b59ba8c698a6a5b1b2ba3686f2965ac72b249e470d5096a9914a49cae8256a39bd7672939f54213949d427d5ab54519761fcaf11b3f95e8710e37a8d42141398ff2755851d5c2bd333708f8987f2bc734ac9c26f4b49ce647d3728a5d8d893a5f4b4ddaa875a84249989cdc23e720479764ab54ac9da6ad)
(k 6 8 0x10534e4f0d051cae5ab53342ae4a9681334b2ec6c3a88f264bb2d5aab45a92f4de0a69857a84b51430513286b4e4ed5)))
(k 6 9 0x5e93aa32b4325464abf4729aa56ab23560a3f62e8fabc46e0a7e88727444e3e227390f3114ea65ca4cc40c5c459564fd0ea11464a8fd476262bd424951d3c92b82a65aac7)))))))
(br 115
(br 86
(br 129
(k 7 11 0x4452f2324be621932fa49d44393d4bd9ee513d4bd764fce551b543549517e7e9782f8bd37c8c9589e9be46d544513192525772fa7a2c21c6a9bc37ac4a4837d24be9bcbd7606f27d5416e5e16e26a916221e5ebb679134bc9716f97a2d929908caf4bb326862528cac433e32a344daa0cfa3a466506f1ed7667a844de8a9ab265f09)
(br 120
(k 6 10 0x439634f29f130ca21c21e468faed3252ceb2eca32c62f450e230a862c46116230d0e2e28cd322d929515e518a38984aa8c1beb64a95b5b95713116b16994528c918d38fac57725)
(br 126
(br 105
(k 6 10 0x1d5361130957cbc3a97a67a8c53d5b45ac45799e9524a1bd2a48c6f58c2c2ed4bac8adab32f8484bcbe9e0eb091761d52f2558818697254252b1f0c933d462b3251d5621952b17)
(k 7 12 0x12e116875787b15e755184beb68fa5ca32bd7a2548728d9f230bd4b95e0ea92b25470b25e5894352c47eb34528c67836b947537ac61626a9285f2b2459c4459224c99475a2a1c37a3e0ea9967ac467a8c2649aa8b09389099b8ae8cb3114baa887264cb5992cbe46bb))
(k 6 9 0x96af4bb08f9ac4ca38b121d771f0979690925b2575896c964e679170878fc2453c9996a132f12f1461965f4b91a4e56d1f29e1c6b32f96c9576f9))))
(br 106
(br 129
(br 132
(k 6 8 0x48d2f2c24851d389e491a3a97889ced2f67867c852f5d9940ee4d9c4f228697aecca16e91d25358cac49488f418898e8950f2894f85193e7d22576bd)
(br 76
(k 7 11 0x1e41b69f5109da474fa89d44ad3b47891ceca8cae9e137479799c93a569b80fb2737dfc3ea473720a5f9f8b1a7737978484fb55115484e2791212f9214f4de979969ebb25e91943908e5455510f2aac865625695292508f27dae889c75211032f0fa4ad2a1fc8e9ecf)
(k 6 10 0x3c9caa325c9db1ca1ababb11d395461e46763a844fd463caf49fa26959124a82fcad4239475194959ca950ce4ad2f7289541a84918ea293237290546656b10794647d58aec3a9762263a41af69e8b)))
(br 126
(k 7 10 0x4245dc5c5195e116c72bd2a28467a642bd262663e22d9e95728651524ca8c3eac45e9624b4654ccbd772308b14f93a5a91a65ca28c3eac5770b1322667a284999788b932c74a845b4c1d5424a9313eb1c3eaed632b)
(k 7 12 0x146bb07d5dac44a912bd143079a39033b4b8aca041950e585593ca64264ca3eac5771f17b13099859174add61e47122e0a772b4c53aed12a925625e959b427a6f8b97758c95d663e979957699968bb152d31162ecfa549330b9081d7514ad432515150a564f9771725606fb5c2d13728545595864aada5e655da664f05)))
(br 126
(br 74
(k 7 11 0x15ec323ed321634e3e25c4b95f2311f03618a7a7a85c9c33d0ba7c8c0f72363837902671eda71f41d5429ecf8191742c4f478d66768586fa5c7da69f0de699274a4c38192749492b1e1624cb127aa7a3e990f61d45d32b0c26c7a698f21165d32b3e46e511e819164bd5e40cd32bc57c5c2bd039799d7a142c3116a5a4c49a4688a644585d1bc933943e92cceaa891a6a6778ac58f2b)
(br 94
(k 7 10 0x12340c26d764892b3cd2c2748babe563244388792aed372f27e42cee4fd3614e5dc8d0342e9ea313a4d8d34f8d322e5622d76b10a2c8d035da963244daee5e1e53a650af06557aee46818c927c4b9176997687a59554ac4d92357a9253b2421d365388494f2357aee5e89)
(br 114
(k 7 12 0x174b7116c927a1424cb1e5e58cac509922dd62d313d95a220df494ad119784e962c394c0c24a4cb26964a464c954658c2c43a5e5794623f4b23f2f4f438c2425f254f4fb594c89890e519f5521d42eceb3107551a5f0950833cf34d28424b514c5427558884b1c4c92f45b3c3292f38b0d3b23)
(k 6 8 0x13520645da69f24e42cd38f851a0c425627591d541332f2c458a0c979d58e1c4a720ca5a072f1033aac5872b))))
(br 94
(k 6 10 0x25b1342caf22ad31a644d0b4b95f270a791a261930929e061273acee4d92d3e92af992a8c44e96455136990925725938a778925091a7c4dd644c89a2451a9e06b7)
(br 74
(br 136
(k 7 9 0x4fd2744c22e56f114e4aca7b955220c418eb2b25ee545c0c2569978a06c7122959133adca23c4bd3f3d91ee581b0c638ce9f86718f3f2f8794fe4a52c91a173f45898a6b4f4fc4c9d4728f2394a19e5325f12b9f8a797931484a3cbd35a7a2e06c9)
(k 6 10 0x1cb0309dd849b8494e17516c90c781822d9f03958c719f037283dcec750a70d66f9d936a30ea9db1c4adca8b64a6421747394ca3c6562bc57b3c9392b78b1d325183cb1c9722cd324689a8d9325))
(br 78
(br 91
(k 6 9 0x44c4c92789c149788ecbe13031130f71f8291f4588291f7892f81a449f12f81b954ed327e1ca95a270563882ced1307382cae4e16256e0a8f75849e3a4fe57053944ae7f1112ba38e553cbe06c3)
(k 7 11 0x10307d29c8b81b3c328ea7291330e0a29cc70ca3a8b09e55572b3e0699090c4d0b4c865414389d60624f2b44c4ae0af11462aa83226e5146899d53217d5b14682d3d1620a9f25e95b954f03679134d407ba8c4cca2ab2f72c0c2248b488478f7274bd1f7287b1f4a7a5e8fa7e8b95c158711))
(k 7 12 0x2dc2841b43eaa58669c7d6e1f623050a12c59e4259215645d1ca70ba4ae46cf0fa43a929b87d194be53aec1947d848890ee1cd12750f63594f5d9f4b799692c94c889a5e991124c4326634f30cfaa9888539f451a0a29e5ea12c451895a6445a9e5ec903ecbd5258b0d6f03)))))))
(br 117
(br 139
(br 130
(k 7 10 0x284c11829511e23a9127d6ecd04ea0d1e2756e27c4ad3e956091d4ac47a445ba569f66c6c2dc95609762dd9a0af41cad8634c378e65d88fa5cac95883609a69d122cd4fc449588f1be3a1bca916b1f4de995d8bb578a9292a10a93791f2b029c7f54cfe9214e890fe4ba86a31d5b92d11e3f8cea734c9696e88cad3ed5)
(k 7 10 0x5da257a5883f91eb756b544b496addaaa112a888ad26a950de5bac5ab190956a90e15aa3578ad0fe4ab54569aa1e5194ab053e1fd1d1aa519629f1aaad5bb4c27c4fadcad5e89595a9f4a99a2b466cd44ac95a3cad4f89f5ea5622254ad08f4f96e0c29f56b364af1))
(br 143
(k 6 7 0x6a9823c68e9f0f1305db0b0d54b8d550b0c4ca2230ce534c2257aab60869a7c4b542c30c1449424aaadaaa7)
(br 130
(k 7 15 0xa70a7496566f12b11c4fa3a85dfce213f3313f5b3ea4a4749f53b4cbb01c69a88a4a9120eaa50e3a09a57ce253a4a6f20e56c30549f4a7699822a41c4de9d61b9438a3627c91b089f2a44f986918886193eac89fb0a464acd14e29cde2255211e4993e7d5891d0be464de494fe750fa53b9453a7d424cb5495)
(k 6 13 0xbd334d520d1d394ad2852d0889be66334d55389d3349561c64d3142304bd334ad09f50b5456c965a1aa4aa7da6f923a2c53561832a9d7a13ac329c9f244b0c959a11d66c955af1))))
(br 129
(br 103
(br 120
(k 6 10 0x44642264a728c32ac66a0e29f09fa384fa56a793c44b782a745089f2dc9ac453acd13228eed2653e2429aa65921ed0b28e8324e5390655a7c5392748686958792426722e9ec98888fa7dfa95)
(br 114
(k 7 11 0x2c46a9629523621cb72b4a4a665e56458a3f496aa8427a83568b728cd550c647686f29d4610c6f06f3dc9c559273da9c44aa62207b379c43da5ea10ca3eaa453ac56e22c1bd12151939bd2aa9037a8cfa45a85ab050b73e8a3509130e65ba26538891d46513b549f6932f4c86f2468888b97a6453a8d2ac925e1da9508b91ac44aa5e87ab8d515b09938415da9d2856e274fd1424eadd4ed3)
(k 7 12 0x2b425f554e95ad314e5269e4c93312fa4a655ac915a0a322d324a90e53cbd424440e275aa8755491d10f2f50adc07f9fc4c1cd1247cbd6ead698952be2ec8b91cbc31e5e14e63cbd2aa3099978fab72ae256428989921c43a565ead648a128f1b0754493f31d474ec4427464cfcf6284c997ade0aed)))
(br 99
(k 7 12 0x1114c9872b2ec1be764edaa97a1661a848f91f4bc30e3e97a86565dc8c53b4c5392f285864cb24196227e90b0ce53d93114abc48d86f608c32c56e2dc82ac4c320b0b478c919282b0461962b78f81c53a4c92a488ea0fa995dc142456ed30a4c15325b8a3149aa87b5da64ea277550de4ecf6a34ab265eed)
(k 7 16 0x55b0497a3e2572f3c49d8732567d97b954e284ad2c51f16221c751f54256cbe12414b123b132361225b959163d8960e54e942489953d2248fab52b3990e23ca70fe53cac2c4fe47cde760a744b252b2aaad89cbddab7)))
(br 103
(br 120
(k 5 9 0x41420d371c60a889facd2564453e1fcc745c8b1618ba8c22eb290a6424e9999c8ba2c459295)
(k 7 14 0x4ea3c45d3a28493a2e63b4cc94aa8c1465dcdd233954264a649992d4cc51c9c2044492a6f54b4e5634d76d500debbaccb457927519773748d4225b275599269ab46693e31c63cdc274993284c9cd1327729273355a0d5a7a549d12a274955883a8fab19b86f8bab5a611e4da267d2260c727cdd271b47d196b224e6397449d8f1328e9299334899461132566ab592fd))
(k 7 9 0x4ab04d50c94a95a88bc4254ad6097a112bd2b592fd04aaf5463c5210e71b5690560bb43785e95af10a364bf62e1928f0979092aad45ddaaf01844b4aac41424ac9562e5325fa1928f13a589922c656a312264b05dac7)))))))
(br 128
(br 83
(br 117
(br 94
(br 85
(k 7 11 0x33450c950b2a1b361e7b9ec8684cdee4acd5114963e44c9a90f0f07b4b91342b9e86ad11f738989fc8a88b96c7e2616492a5aa484e4c23bb9e6b1f7bbcc8690fa189d1fe27f2587a159a2672549dee54c8b0fe45d3c9c91d4b6233f0b221c8927427a147321a8ba1c3e26b7)
(br 115
(k 7 11 0x14310e57a4b0d286ff040cfd4f2724ea1aaf91a264e42be6f157fa8c475024753a7fc1c1466f212969fc2a5ef1f9b91d26b1f4ebcc459024e816b3f4093b2341c2d646ff51813a73a1c3d1d7b86513a86d3c86c3e26b7)
(k 7 9 0x10d888ff79d547fc54618295ef1f798f328dfe15ef7113569e71f1e6ff91a5c30ea67f843c3488a86ff568c38396f0f123519e622aa37f8889e6ff5d9232270f12743ce29d081a7840c767e44c39b361f37102389233ebfd6eb5)))
(br 102
(k 7 10 0xa93e438952ad08f95c942a4ff958ab516071107fa1a81c453ebb095518952744c61f034362209d88c3d05088a563212a8f87c0e0ec31f24349d4f88f3fc9d1164f93b0d21a5287d194714ebe44961a9faa60a1fe879cc9b91f03145429453cbe445aa56a50c8b1644e8ff45c3422e26a688ea148ba1be556b7)
(br 97
(k 7 9 0x10d0f75191e8388f1ce93a8c829cf1186a544ae0a1f50d4c94639d6ee51ce256e78881fe56839531cf2b88aa443d275ba0e9f82869a0b2710f40c82a329f939192329f8f9051352074d3cc3c5352ae795c45ca9d)
(br 93
(k 7 11 0x24e43d139fa57111564093d415f23fc7fc153ea511f43c73c750211d5b8e747de639d1f92a05f223a23b3f3eadc79a35521cc9ec0c939fe8fbcd3eb5043c7df22dc4290eab146e78688d07d4391ab50a2a346586b9d52ad0a121e7a50e0a8f856c65112231f7380ff539ba668fce48f90595c45fee5)
(br 103
(k 7 12 0x1ff2b24695a071503e91aa92551e2347ca550340c4c1ecba40ce546c648ea3e23a5d2565623b2323a40cad472512b40e7a4ad03395ce8e84fc9d3f1532b40cff3ec447292a2549f09f3988d1edfee53889ac4d1f4444dc46d16871d11d47d1f2554ab4698829f5420fae5529194dd231ec3c9f32d11972a0644df27d2065153754c756a1a70d39469aa55ab7)
(k 7 12 0x4349e9527d24e43d27a19274f92b5155244c898a6cae0b0f1024151d444ee4fc9e1a46482c3c9e9412869f82c9dca9d0a29952554854c4e1a72ab4275073ccad738e73cc8f468ad0f3408a9c6456d1456a551e444f34ecad3e1074ad1f5320e5ba4a23d3f8ecdc4764e23b3f83a3f45548e74948e93a3eadc256f78ebcdf211f2eb9ca311373ab48f91f73c44414a2c45cf0720a4161e0fb0593addcab5))))))
(br 105
(br 90
(br 124
(k 6 9 0x26dcea321e7b9131ef258e8654e84167292cacfab723a5651d9392b8b823e5623cab0ca3ea069f1d7bbcc8987d82a4a137798a2cad6ef78ec1c8291733cab899ee4d53a1fcfad5)
(br 103
(k 6 10 0x89b545b88f2ad5b03282416a64ac409174b6a89cc151b07040a2c95a160e45d075195a4ac89a568ec0d1e0e2ad5589ea8a8127c568fa23f3946b95aae7)
(br 131
(k 7 12 0x3dde673a8a3cc82b9d2b2b1524549bc744f5ced540815f3d415ce89a04469269595839e8a812744693f4093d4cd4b43b551717087a58739767a3cd1a10e8b2a435916818ec0c4165611fa5a348724e2e4f42743eb5657055b91326c8b88d8f88792d2c9e8b728ad582cadcee5)
(k 7 9 0x6aa770f111494d59dbdc116f76ac5c11ead2de6e0e2ad2dd115587ba7c23626e56ab9c40881add3a558ad28cb773899b9d2d14f47e071d7989ea05ab2327a3e91751a4a17428d028d1f62245daa2064753d25656e747c1952b2a73d4094b10e4f87121d033d6ac5de715))))
(br 86
(k 6 9 0x45e0ee52a422ca99a842b9e1a6ac4c6a8a227422d12d54f92554bdc1c48d265ce2acb789aec22c39a7dee33c692466799422e267ba266a28e4a23ce71465492e92c352ac9)
(br 106
(br 93
(k 3 3 0x9f23ee521ef9)
(br 91
(k 6 8 0x102858989ebe43ea7dee51cac429f272aac4584ed1222656f74f841657077284f6571741c7ba0b0f0a19a8ab9ec4df29d)
(k 7 11 0x8399e79a548b88179a743f50a2e9324a848e27434e85093b237b8953dde6ab0f76388fa2ecf12e67995fa136c73949dbe42568282cacfa1238ba54e546833d223e4e69544c63a261cd2b0710e45d4647d074abcc9d956f7509272571f1fb170e598a4614c9acadf30f22e48d8e45c49e7b137cbdc638c73e4414de9595c1d3ac3)))
(br 78
(k 7 13 0x156fd0998b9e64f8879ee8994391bf48ea46f355b1c12e98b96223dc8fc0c4ac8c4a9ca977e88ba5de62569503e91ef995c160ec31164f93d11245c4e0644d0320651a26e78688bced2b21a43656e7153232570728689943559272144723d0d096b9e1a890d647a1a6521ab09393f9f656f98293b45cf923e28b0595c1dcab7)
(k 7 12 0x41d024fadcc722a44d760a1cf465a2c5d030ca44c73c8c28e7b178ac359282a3439d7603fc1d0328e569d9f56e20ae7146c31033eadd52e51ca23e1a41c95c7c8aa0f171464bc344acf2ab7e8c33950d0ab22a91a0f2b61bf58e4359295)))))
(br 121
(br 99
(br 94
(br 100
(k 6 9 0x25e898fa7ea9425f2332cd4518812247d0baa597c9423d2f1550222c45c4d131507b3894d3490992855c243888f34a2e2a95)
(k 7 12 0x95a8c1ff1545c4c57916428714e9134b12a23e260d69d25e4b5fe8ba5861cbc4652d979ff1314a24b2f96cdd769713a50c92aaa2ec8b8aa04852742ea965e224a521435a629d8989d155919137ca1405339cdd13aaa24448b2a57b898c4d094947f94f6a892d565f2322a4be27412263dc9daac652aab))
(k 7 10 0x9692f2eaed421192865f4d2264bcbb2d5584a97592a509da592f5d85dcdc459772305d5d93ea55082fa5448d2a4c497c8e6a9d12b4544f66e96c4e5ea555891cd41f45912332cd489d265ea564bf44b852a2c0df274e89557cad42465372468aa843dcca22a5d3dd431d12a26e655287b9945d50bf44bcf78e92f49e3252c378ff2789a7556d5))
(br 93
(br 94
(br 137
(k 5 8 0x23c325fa22e2a25ea54d44bd4e5b1f1fa48e1317131458326a646a2e2aff)
(k 7 13 0x49c64c5c55992ff11a4b88152cdc9192e3fd56355ce214d53fc8a246b52467fcb4e240c7fa4652c2452cb66e1c5253f4496a72d08d1c6a715648ff08f0be61a04ff8fcb44dd41116a4aa72d8faac9a909929236a8d58a855c7d3796b9c2a6a7c7e5a3e64a53e2a22c8f9ead445e4a10244d4e2ac92ecbc1c46ac8d6a0f6812359222e97b55ce0b54291b231177fa5e6ea3))
(k 7 12 0x2b41962ab50a15296a9f13d7f8e74081f48e9969e9ec556a2a55a14a64d144b8285ce46a054b377e92325c495430fd40cbc4595f3d52b9c9193e1951913750ea33d40ad5ab1712f559235a897a3eab27a2474f8b91d4f65e4763eb58a852b9c8faac4be3e216462ac8ba054b377ec0c73a5a23e93aace74b55a0cb1d2b42a71f2b65f2d5a856c8daaf9))
(br 97
(k 7 10 0x28a1931740e2a4a9034c48ba06974ebf42be2a41840a5a2553a7b26e47d3a9b4b9074544b94657a3c1f2f73f947370712251f9aa75ce2264aa5c9a91f49d2a9d2669ba3e24b1f4b8957cbdd56bd1ee24e9d17a275137cbdd5612aaf22e9d1465788fced4b4baf632d5)
(k 7 11 0x16a8122aa922e3de561ec8ba568f4e85922e95a46f712e83a55aa05f4a84ac7d2f3322b03135296328e8f98988b1cc99a5c7c94b398fbdd56bd26a56839d0254c556a3fc2ad6a4ec9c23e7355c4c408b54e9fea31f2919236487ca3c48cca44a75ce5049aa4a4ad3348d0a891254493a4750af92a611642c7e66a555bdd7ab7))))
(br 97
(br 115
(br 94
(k 6 10 0x87869024e92a254818652564683a74e2fd1033f88992b3b52d2e12b2b57a3c48c8192f89a6f1541d024dc8f434e54693a1ed153f47bc949291e4ec1d2aa3)
(br 78
(k 6 11 0x41c83c0c3dccaa904f4f72341e2e0f72341e0648d0795a544444bbf6964d4958782dca39a8a34ac8e070d10f8396e2564bc4495a1f074a8990f73da56b754c1413644c7c8190d87cae9a2ddf2e5)
(k 7 10 0x11540ca90ca2be2b0d10d54c14444a32261a264fd329110cf97a229910386a8c95adcfae521e11f2b579ee445ca22642646a3256af05495f2f4cc3c424e54c8e588c0e1a23e1ee5657c3420f3b8ba062be5625e1a55a85fa95)))
(br 123
(br 106
(k 7 11 0x1f283c3c7297a4f92e45c82b1cf74b1f29b18e4492e7caac4c62e11b1f4c48b93187a3e977289741c3d912ab5e882c7c9aa2f0f7ccec26af955898cd61f131134a87d27a2273d4aa74cd7c87b26ca1132175424a87b2253aab6384d9a440bf44e839c7d12ab1179ea357b23)
(br 85
(k 5 7 0xc766a54e52268faf47c9ca990975e98e4c5cafd)
(k 7 11 0x990f941e767e9ca3e4a90f6956697a7308ba2297a7697235ca28d074dc4dd467ea5d7a8110748ce53f52a088b252a7b6697ac710344cde3e50744e1e2a4669fa952f50323ea1b1e461ca2f505232e53dc449192e45ce531cf6fda5888af491a227ea54819f34513127b2317a4aa5dfb3513e8b88ea3e91c1df3052222de3e07ba6c445bcc61ee59d8bd1358792347e0af923ee52464452382b1c72c0d369d)))
(k 6 11 0xfd18ed51f263b34668bd15643d2350883c3c3da0f233ca542233141e1e64851cd450a56469d21e0f29555b3dfa235cb03)))
(br 93
(br 115
(br 129
(k 7 11 0x12f3f41465bcf45ba231d5a91945c8acbc28d2f3ec45ca2464de2aa35e846c54a5247377ea043f4b702fcfd6b119e8262ad72c445697a5ac745a9ca7e97b1597aac394bd246ad9e91d29f235188b16e518a342af442884d151a32ab44690e2dd424553256b965f0d)
(br 145
(k 7 11 0x13d5b946b509fa6725a78b1cbd6ebd0fd548b712f40a8d7b3727a2dd6a5692f08b1164090a6b97adca35ebfc978af8a8a92650a09b97adc10b4f3b8854da8d7a12d43cd42648732c955b0d14611b092661a2129995e1f48122cb4a82892ecbc9f8a1cfc59428611651a4244dcfc2cd8d3740a8d7ad5)
(br 149
(k 6 9 0x5a9cb110e650d5e16a6ac45ff3d1fa0f257c34d58790d28afd394d50998ad4cc63550d2c7152c6fd132176c6e539cbc468fa868ff3d8f90faa5222e54c8f9294869fee55b93f13f3eb949fad5ab05)
(k 7 10 0x1f2871ccaf27e4f8bd204a557b542994737056be4bd5591708943af5ab0f0e58885bb945b8bd979474f8abfc7287cd0c7f9562f4e56a9ed0e22aa904f5589aab5fe455aabd0e64084f3fc46b562a3fcd5a6b944b48d7297a1ca96bfd5af99788d1f4991cab708972b560b1f))))
(k 6 10 0x328a122682a5558669ed150ce3da959226e87a962e53ca310a5094acd91bf4284ba2567d82a1a25b1372842af546294bd0bd4294acd88828e469708a9467d4cc15aaff))
(br 129
(br 99
(k 7 11 0x2f453c3cd2d2b87bf45099212ac95ea8c4f843cf6c9978bd0c93dbf6469b21a15597af491a5ecd8882553f4322a5054a670a1d054acf0ce3dc8c5e94a4a8850696694295099204ca50a94ce19a951454a82ba866a4dd239ea94f226c264caa54ecbdfaab)
(k 7 12 0x9d4544ebf451451cd53a4ac3447a1a7b92f8984ecbcf74d8429074ecec97a6d4623230b944c6268ccd51d21a8aa3afd22a22b2f899eeb755af4254a3868e5152cd1caa314a64a2d6e14b83a3339455351239796e83cf47391a08b428e31d3344aab4e74524e4760e44472c1cb608d2d94b95b9546464e725e95a2a7d474cd45a3d6a1faa510a72ab43295a52b3447d4ac923a66842b356e424e556ad556cf))
(br 137
(k 7 13 0xc90ff355ee4541f62b2f0f97bbfd463dc7b9fc3968697a5c1c6728b05a91642cc445c561e7badc08544b961e11a44a2e2ad555af4434b78787c9ca97086ab5f272c3d561ca7384ab94205ab3f7fad546cf246678cd12e22a9564af5fe13a28c8c946973257aff33d3627496b944e452ccd2d97c448e9fa10f47e476b6abdd56c7)
(k 6 11 0x1055285d21b054e97a66b1c5e99a92809baaaf50b1d1ee2223e039d454d4ca96572f23e7b7e92f07f2165e9b21e97cac3d8448ff2f3984abf4bd274cd4dc7daaf7))))))))
(br 103
(br 90
(br 71
(br 84
(k 7 12 0x15f0874d51d7b9072dd2c3de56e74dc52dca2365a256e581892b947f8de46cb6161bd2d21615dfe4951d83d2c969ca8392b7bcde36a30a344dca44dfe10ee581aec8d9139f88fa265b25e8213593d4443cfc8f8a19cd139390ee53de9628c4d6268f94588b95ce1fe5bb9535217251439f9ee126858dc766eeb11b4a88d9fe85a0e7d519352b72d476264452506b9bc75eed3)
(br 114
(k 6 10 0x3acd32346b44c75bdc9517669926438c636a840fe7b92f135588710f0b5d841cad1f09f418e7431119687b1de6b137592f4ac9e9179ad2c47d0f418188fa4a9544da699)
(k 7 11 0xe797a267b90f3505b8999a43895a4cab7b8999e8f721e6a6d0eb10334e96f730864bacd327b0336893bdc95a3eeb146439ef039aa7c28c8dbae4a52d3746e3a2368fbad0b9690344cf71135da068707375a067727d32f90671cdd669a061a675c94c295)))
(br 137
(k 7 11 0x475350be2868dc74a1cd4eeab27a9a89aa4cdad50d63dceb3b9422ad1b8ebe45192655a54498e61762342fa1d462847ba6e6b49c752d8d83bcb5fea90e67f84dd06991fe8d15247d32875d88d284235fe71518bb21d1b0b64c942d54988d26a20c77a1a6556e5)
(k 7 10 0x1d6f921642da623446956637590b5db942bdfe255a65d8c912546dd7374988d2544bd3d3de06995587baac42e5a4a8a32edcaff21e819037bb55072b1324a8ff206734b8953351b4f8af6986aa5ccd13254a1d7640ccd0f992a55571f1aa13d1ae36e527ad5b59ce24a952a47fa36e551836a4cd52a4951263fc7fabd2a2548d51b95a707)))
(br 93
(br 114
(k 7 11 0x12345c8bc0c8b917918d38dbfc45e56e71094692e246a12343552f1f3582acbaeb40d1f2f08d9192326e838588347dd68186ac7dce870a13ace73fe6e1d7371fe9b2788ba84e754a8c91a6e13d1150e5a12f4ba1c9692d559a64dd429914269aa497a1635646699de9e26a25ca1979de1211b23464509321ff3946b4e2f13)
(k 6 10 0x96b364a49612eb25e43b9c2661a265564d51e6a8738bb2f21c34dfa869ab13334ef0326a47c89a2e44d330f6a92d10d47e5aeb39e4af926e8d9fa23517868e734e8a34e6a16eeb34e4aa9))
(br 100
(k 7 11 0x11b519a71708f75c947b823e2ea3858336372b758953dda69f0cd44d1b4d91b1fe479458dc5c83c95461331d25648c939f89b4ae364dd3f46d1f25758851133dd0a8f46c45d474509b1de7e9589547c95a6a911d3f6364d4853348fbf5570309728e2615e8da6c4f92aa385889a650981854a8c9ac4c92a55a70d)
(k 6 10 0x509470b206495d60852ae1aeb08589b4c758853355669c0cee157030c64788f27a7ba6d4255bac4c8e2d372889942eb20e436267bb4d52b7))))
(br 105
(br 123
(br 94
(k 7 11 0x358e62ba5ce711d848fa9327c0e727e869b47e6aff16737a124ae4a07712e42a6e67354963eab20e3b93644d070da9b3e825d07a79bc89bfc4e6262366e7f359255348d8fb548e93d475aa47d1d4652d26a8eb2516354534914b91335849194ac356574d25a8ccfc79c1e4a8f)
(k 7 13 0x951561078ea6a919dc6d6ac0c7f8ff2349347aa4356864ad37479113fc30cd63e2ac7f9e6889274ee4a137378ea3c92a6ad536855c9438a969388f30b56620a91866b1f26a4ecadd69f1522a50341e3a28a9727dfac923a6a83da3c47b56063548e81a63aeb95a6a8f4f81ee3e8388525696d4d1f1d49552b7))
(br 137
(br 91
(k 6 11 0x9abf4d512345c8bd941f5431d42875c266a245ab0d23a3fe6a4d5aa1aa710754bb261a8b11b8e875c75654d61aa911d4350a2c28f1124bbfc2869730cdc4b91ec99a8a0a45aabd)
(k 7 10 0x12d5e92d8688b2ec83ad5caff1fa728fd3957a26a26f3596af422d179c88b273175eb95fe971aa1fe46b9481b553607f98b955608f54a071d109519094bc359212eff11f45aac98a3c87946558c92ac99bfd2e1ca7d47d0c72c1c47a6240d36139378ff2351b557ae7))
(br 81
(k 7 9 0x45c9a9432473772bfc395d64db9c11a8f5488d72c1c0eeaf8b824695a1c35fe3fc8f1370d73892aa60ec90d51314fdaaaf8b81fe4a1a5aa9b23dce25c91b9c7391f431aa394fa11e973ae128bcddfe13146bfc7e91b465ca24ef342ce792a3e0ebd)
(br 74
(br 100
(k 4 5 0x43ce713e8388f73c944784bc95cf0d)
(k 7 11 0x8ba7c8ba468588f1ab171ab1f79885c35d6af26a9e93d4351a297354f632ff0854491749d5e1aaaf2ae561fe4261a6ac8c3550d91a1f254d850d2f0d26aff1754bb54458890ee614baae3e25c9147b9c579fe2321867a92a5c1ae2e2ba71379254f4c2af6a91f0715e4c4eb4f89327c8f256ab738858ff46abc3fe863fd1e8fa7c3ad233b91f3d88f92b9c1ce9911e8d57c1dcab5))
(k 7 11 0x8f79add1716e15c8d5e825e66bd6a91b45c8baf4b772bfc3544d91eb5818649dc6496e8b8684caec7fa46b7728308e29b1128f5eb9c246e5738935799246c8f3fc47a2e739fee514b49d334bb557a494d52a44cd276aaf47f88d93b411ecd51414e9be2e1327f10c1f53a6f91b956f07)))))
(br 93
(br 115
(br 81
(k 4 5 0x2f46f1ca5ebfc5e9aa1095ecddfe9b)
(br 67
(k 7 13 0x7d4343ad038699d4312d396466a891af491b95039b8d5a18abc8d031d655e4681cdc4d61f4326a4b64a426072f86a6c434e57f87ea5f53136e504961aa2d6686434e54cc72bae5e6324a7ea1aa2a0cf3328b522d5608399af499b95ab1f)
(k 7 12 0x1caab262d5434869fe4d52d435566ac7c6aa1a072c252d7fc8cf33ac459aa23496da54d25af955cce3e14a46c8cf3246799dc86be49692d7f896c8e1a48daabd21a48dab034d8b715e3bcac2f5e63544cc36464343f916d581a6e7a6b)))
(k 7 12 0x5151b3565e8999b1f0f98f9174de7a40c5abe59a25a4248b23d1f25b3f55af4f989adc6a95246447cf455a333512f8fcb57aff17a86935436120e523d0d8fa1d5e16a549ca8f21a66c3c2f53610f5aaa4e51cb0347cbc9a91e8690d50884af5564bcf92a56b135b847e5ab52a49a92d3e88fcb53584af4107239b89ba3cb7958878fb95feeb))
(br 91
(br 117
(k 7 9 0x9b41d1324a86c3c3dd361ad0d89cb441c91a6dfe86b9c43626ab26a7b91381847ad48991f3526623dee4fc8f89a141cc8f97c955244c506268526f3510e35c957ac909b44e1a08547a2d5628a854941368ba2c0c23e8a92aa5923244f91647c0cf91453aaa56acd)
(k 7 10 0x16aab20e8b26daa23c9b7bc0c40e1a2128f3fd0d212ab1fe294851c55686a2d7a16a4e97b0321a13a8f436068b6ac4c2249740d164b496bdd522368b20e93a7e9725a22d924248b55873212ab938ab326371311f23e5a22dce1168f64842a4a45c7c4590a8f55bdd7a324459456496b0327c22e5a24a976489fa5d6aa91565abe59af3))
(br 115
(br 100
(k 4 5 0x23d7aa31525ebac2f51ef3)
(br 85
(k 7 10 0x7291f7ba14711ee3f92e892263de3e28d0f49cf740d1e912564d8e5898671fc96a5c96a6af78f83fcac7ba6c7bc7e4a6114644d1f4b9251d64b227353fd0a47c8f2267f0eb8f8e54d6269744847bcca1a3eeb25a869439ac4c89c0d224344dd0c9aa5a86c4c495d689c7cc30921a1ef03478833ce3e25a3cd399ac7d0d0a52da1648a3e268b)
(k 5 7 0x20e47a8c3593314396c25fe4961aeb09b7b94626d0723daaf3)))
(k 6 14 0x34c248b2653913ca918519099a12ff72a34a10ff1097fcdd0712b1f3188fbfd4a47a5cb52964ba3a92a6a1ef3508f9790f255492546c50d1f52bfd7ac9)))))))
(br 105
(br 94
(br 91
(br 123
(k 5 8 0x12b22cf10f13d892a926b4b89597d2645b54848978d74b4ae4a44d168f)
(k 7 13 0x5b11e7b24a8b06111b3fcc26a9f5262067d224af2a51e3c4eb4b812daaf13ac38906ff45c842bd2647929434d53c41f5aaff22e79a12eb4b8eb1aaff45815530bfcf14954a8b0de2a5168f11d75a961f66e1f53321a7fd2c6abacbe1aaeb92a5e5e12e25d527d1c4464eb6aa267a6b1222524c5e27f9ad2e3c4d5458fd1f5251fb091093c67a90a2d1f13))
(br 87
(k 7 10 0x28c8f8d53c5e6830a5a4a4a7b0f64492a6b0d235522434ff448349121ed2c434d5998ff45e963550d75a5c6f09090a12ff72849c84489266b255aa0ee26ceaff42424d2b17868931cf1b4344bd2e4a926d512af3929844a9468d92f8689512a4dc85e63f4ad8e5a5891255aa6b27a978d51d6669b7f92b48491bf4418d67e89586c5de26f)
(br 75
(br 146
(k 7 11 0x8691537324519630b26e11e6b6486b4348f85d3c52d921be4648c97b25ce9b44c9192935445a3e16f71361ac5f0f685c9c7ba121a4a990a6d1e4853311e35d8c3d8d72712f8486f90a6daaf322e978a3a2e7f47c44536444d61acc72f6a91739e1aeb)
(br 69
(k 7 9 0x12323c759372f11943562354e590bfc909621ab210eab17fa0c729aa1bc729765e354e59090b24697b55ee0fd465fe48cff1de1a855897c2e9121e242dfefd22e26e468586f0be8d555ff0d30a543f5ff13)
(br 139
(k 6 8 0xfd3550d1fa86a3290bfc4a906899ec254d653c3f6531f41a261caa51fa86b24932fc2c359ca3567a3563a25498b9e1aeb)
(br 132
(k 7 11 0x3cc206d52fa26e712a25f495153d3184a8cca29d6a6ff25e355e6739195253d7fd2c8990d3a9ec3a90d354869be464a497a530373815e6e8f232d57984928a7527a999ddfe9b11f485fe47daa14590bfe1aeb)
(k 7 11 0x1e21d5fe3fe6294bf491a5e2548509b4be92757fc348987fc34b3b542c72f3fe1a3fdab6b252789036ad04d63c490b547fa46465216a83a92aff86ccd366f09e8ffaa9864226e6ac64185aa7fc85ca4dc909eed58e897a42753549fa5e8525e7fcce1a7d)))))
(br 71
(k 6 9 0x3cc73c9442e9e869ca3cce7929f449de67fc24319e644dce3c4852a6168b12251a260a3210ae49cdc7fc4cfa484e7292f345846bfc34bcc3d9e649c0c858487ba4ce710a3dd2154bce4a9b)
(k 7 11 0x24a61214f125e919e648c81a4693949aa3cde29b0614a845bc56225e9ec24324c3250b20f6598492524aa530a547ea1a3954552d0384a4ab13f88b1fc355226b1fa22e1a1e2d5a090384a4ab10f1434c21e292a1a613f8f148a54de192eb11699a12ff04dc9636324eb86894c25fe50517789fc8d94b8688dbf50d7f90d789bd46e7)))))
(br 114
(br 91
(br 88
(k 6 11 0xfe3da743d91775a5c4e9556a9557fa2c23f49a08d50d63b916ffaa8970959fc839ea4a6d215430924a9891b246928a18bcdce622e6b17d314e88ba373d4c5fefd1220da42a86122862e539170d)
(br 144
(k 7 9 0x24c8307613ab5ad9067b1068b0caaa82cd6e821847d1069922e966b07f24c0ecd28f24e9d9589925c8f0e29d296ff3594514b41bfd16f30d523c8b1fe9b9aa973e89d3485154d2ea4c9ca2c35a5ce225f2508f92d04478ee35d5532eb)
(k 7 12 0x6aa83170fa45932ff3cc8b9fe2367fa0c2491a2ea0bf438a468b94154de7190a79ea4a23e3286845c341e9430916aaa9530fe47916d54de323564a232972848f84bac4b91e195324e892a6e7d50bf4d72f)))
(k 7 11 0x22e84a1aff0a2aa9254c6824c51afd0771aa39a727f918610de30ce50d0c24cc8439c25fe9b21aa715e28c8f67871247492265183554f1328e631114e4784591f4d1464d917557fc851a3fc88b9c7fa5e9ea221cc8f3564a90abd322367f91e8ca541a63247a367fa8c47820c9eaf29daa23c17cd2254c20be45a54b3557fc8526b5))
(br 134
(br 91
(k 7 9 0xa911e499dc75a9c3acff3b94e8b0834594e92845bfdaa1253daa48b979743ea4a539251d67d1d6a7548730e6f10e2ff059426a63567aeb459ac0fa850fa3c62e9d1fe78a44ee1d7551214fdfe75c6442bc516b1)
(k 7 11 0xa7123399094cdfe9b04ba56162564612a539bd622c4956792511a954984fd4e937584da34a3136b1121469628b01ac8baa9bd2e4989723c30a6c358c28b46a55fec10d61ad4e216998831333ba5c9b7fc8484952a33a8859e273a8ca99290b45c8ba9c8b89197d2540d4e4a612e709b3aa2e0ea970de9b84bfd2ac9))
(br 126
(k 6 9 0x14a46a9caf42c52b9c29caf91a169314e1ff3d2c425f2578c4d6e27a92b052b170a59e99233c45a3a8bade262dca5059a294b315891739c9333d2b03)
(br 106
(br 91
(k 7 11 0xd684962eb1622c68af10972aa61a795539a262c430d74977595b4cc611c483297137f84b294184d62cac4278d67178c8484a323de3a27b1311d42522b13b9211e2b13dc4788f9ec4d17032365391345845cbe4a23c8b13d8b9ac92bde2208b9788b23e26eb12b4193f3d87324516f78e82966b41a5c5a94e931e275a3c7586539a2e42a9)
(k 5 9 0xa7908f7093425117b8889adce9b818a5a56f711d494da73a6c75a9d52b5))
(br 142
(k 7 12 0x5bbaca2875d541c5e675d156e11e39bcd6b2104c9268f2be4222ca28479ceb66b5b8a70f649a3c2be168b8a3738a99ee5ec922e14f375164211f1b898429ac194859296a8f97addd629c8508b09f9a49332a9eaa92adc4be5216e3dcbd1eb57baa42c53a4794e126a75a88b116b15b84dad4479372f04db24b7948b58dc4dce3241bc93538a3a4d1eb502fad656cf09d0f68f5a87b548479cd1345addef03)
(k 7 10 0xfe97c4cf7292b15bbc416f2f42d1e42d377b8b74dc1d693d4d6e8f7989791f11e8fbce7a1ad1f23d2f36adde3210f339e1290a2e45c95bdc64bace62d4c94ad1e29ce714e215cf2b14f1778a5425e8f6483991f531ad2f5b85ba3dd67b89315f531ec79aa63dd6c25e823da5415e6b26cde2bcf72f28a3dd21ad89fc4cadc868215f21a987b22c1bd124590a6b97adde2a9)))))))
(br 103
(br 81
(br 90
(k 7 9 0x22e81c64f90697cc9446e5646e06ed11d8191b0e723e37257c88f4a447c6dda9f1f27f9da23dee44ce70ba8f0be3e6263e51e73c74ed8daa4a591e06927d2d3a445217f8ff8591146495a3c2227b3888ca135534a760621c8d276a9c4ce712554a3e36e5)
(k 7 12 0x26d2b0d1fe11ba09ff317ea123f495c0e1ae51da20d2a72c6486a4a54881c35252070972a8472a6611f178590d3948ea1a4c5ca92be63652d3b27423cde8b91d4f4e584c6c8494f0d81b9c8ea1a46d03435fa21b1b929da1fa76a148d823e5686c6ddb255492543424b178da0604f8cab31b86bb52ac9))
(br 77
(k 6 9 0x64886a54b1324e71b2424a8f966abc99890a2292b96460fae58cbdc76a4254813b317ec3df246c8cbdc98a3292c3dcb13)
(br 90
(k 7 13 0x44c44d3a16c9f2a49547d2c15e3ba48a72365f9e92a2743fc6e26e73fc8983bc4c5492b294dcca44d5520c9f1dd3a14936843c4d524ad2d3747bdc4f45263b13739f2444524a5c4d3754c75eed52924f9292c8f72531b5487ba36308f746cb3294abb47ba2644e9648d2b28b3188893a373d84834a749eb5489c6e3290b9525)
(k 6 13 0x3f4ed395372750d3549d8e5a5c648d054d2d0e8991d495eea139c86a323f4ed434e50fd434c2954688ea744aa3a72a4b1b73b042a6264a899425ee92a1a153137e88ea52f744c4e92986a55dac9))))
(br 91
(br 117
(br 100
(k 6 10 0x4c8a3c84adc4c49c5caac250a46c44d26a940d6b1d0f74f949215525ebb49092133636788af4dc4790b1b13221d0af15484dc6d7b25)
(br 106
(br 90
(k 6 9 0x12b334e649a7c97845c4c10f4b9fa4e3a88aa422c49cfe924f6221334d9273f22e3244e130326252e4a24b2f84845a2f3d12539cbe32e5)
(k 7 10 0x2ab211171d435091ca84c944253e1c5160d6611367172c6427632207194348ca4ae53ea840e28b29e7a45e320e31729c8194e8984bd1497a67554f4e28b9084b9522672f45c8439a271792bc44583599b25424395173331866a5e8b818e5232b14988e91684c0e26e7))
(k 7 10 0x434136459963a86b9c1365943a2635a4221d2186bc48c8714953344d162a42748b8cc0c13b3da9c9da568b81c35ce39c8b9321ed4f030c24c94e4ccf31ce4a9f22e44cf39295f16c4be4a9ea5e421ce71266a72672586a2de246439a7c1ce3aa908e90c7b9f8f145c0d6acd)))
(br 121
(k 7 12 0x909ee8f3fc52cfe2427f72916579ef1911644cf74d86b24a8ca6c8b479fe97226e71263593647d194c52145bc42d5555497a25caf27e57aa64ac923a4f89b9e34b7c8f74260640c5ac2464bdc5aabe56242b53c45abe4998f75aa13034d88ea4292a52a29feb512981b9c5a8a4ca51710638c868a28b1792bc516cd)
(k 7 16 0x17a8b0a7355164d83e91e8b3245aa124d88f11f3d45b56264249b1335153d8ca1a8b5881ec86b54244ea9c9fade1aa8493b4fe3294d547d4c44dc348fa3a6627689a3c23cd5aea12833f814662f123d0d53a2d9b03)))
(br 117
(k 7 13 0x3c64a8ecac20c931ce5aa8e3a2d519126519e6e73c64b171e321041a1c8ba4c10f4588b9d1e7fb9424e1e14628c8b7f9268d22e7fa0c978c9e273c3476a361e6832aa98a4daa10eed1da938692547413d30c250652d470d7393d14e28a9eaaa830d693308499e75d45c49a9ce32125eed121859ce53a2e255db0d78af44ad6a106b52a4bd7685e9531b23c9ea5e0b31751861266421269954bc64ac9)
(k 7 9 0x24af939492a1a54b244950d7c9fa435e2bd22e5489f868b57cb346097aa5878af52a32478af5464ac4c95392c342561aa366c2c47492a8b09092c252ad53c57a12578cac495e24251f1711e78be59af3)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 112 (by decide) [] [101, 113, 107, 119, 95] (by decide) OMA.W315FirstRed.r_bits112 OMA.W315FirstRed.b_bits112
      OMA.W315FirstRed.closed112 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5) h3 h15
