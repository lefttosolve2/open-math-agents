import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` blue, the next red cell at `p` and all cells strictly between blue,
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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 ≤ x.val ∧ x.val < p) ∨ x.val = 217 ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = false) (hrp : r (Fin.ofNat 217 p) = true)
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hxp | hxm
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
      by_cases h108 : x = 108
      · subst h108; exact hr108
      · exact hmid ⟨x, by omega⟩ (by dsimp only; omega) hhi
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR113 : Nat := 0x1020010000000000000000000000000
def rootB113 : Nat := 0x200000000000000000000000005f040000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val ∈ ([100, 120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([102, 114] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 122
(br 139
(br 96
(br 94
(br 138
(br 123
(k 6 8 0x2ac931264cacc49d2b4bd2649d2f2a32b43a9c559495496e2dcbb25693a9c97a76a0a8c9da5e93aace28f141388b33f96e95)
(k 7 12 0x55d3331c54936a1c3c6790b49d4e33d362ed6e26c26d8f432deb29513ba187f2a50b9594d29b492862ae9ea488f3890f4193a6212acf071438a934a9c4aadc388d25b99e9bb38a919e9b2dc4d89b638955bd0eb2a3085a8d9e22c8f0fe45a1695638955b845957271565f126859cc8d91655a1d4e0de711a44c54e810a786a1c52851a056e1c481639748f8cf86a55372f))
(br 128
(k 7 9 0x3fb9c46d0f31e9b2f2b21fc63aa4294d297a6cb7a6a8c14e59b9d2a42c4ab9d4611e4ab9dee28d0b22c39a6c3dd4a3dcfaab97cd45b91e4ccc7438e71361c51ea5265462cc1fd0e4fd2f1fd267d147558fe5ba3dee14e5bc6c0fe6f6399e5bd0d2b1d)
(br 168
(k 7 10 0x19e53aa621dce85a8c26b0b4783e9a4714d8a52a6859e46953ba433cb72acef478811a47319e5d1deb54d8930fa690e234902a329e399e48753cbc3c9674a8c73bcb7898ad29c9323c3f96e957b83087da9c3990e55a3cf34903faad5a4a9665f1114f1cd4e14f87a9d0e1a429d5a79204568fb5391e7151863a6cb718e8f898a712b53a4c2ace28f7b92f50d2b1d)
(k 7 10 0x858b73bd66217491df4147477c44aca5e42dd33553829ca340d2442cefab90b3be5f412265e47d97c44b0ab31d4d984638ab28d1e10f42e9e39a8c28e9e39cbc85ba54e53545146899ef4126a2a4ef2debaa2cbe2275))))
(br 86
(br 119
(k 7 12 0x44d04f721c4583ca5eae0f29724e99a2ceba0ac44b8ada2e5e28a9758849d254ad1eb18788712d4465e21c792c6828f7588f4bdeeab1164da667b899a6d0e2c47f1254ad630f162eb47b0c0feb34a90b4b94145afc14593a5e95c4497a372d21e8dc94fa1bc43d6289c948da571124e9994595c251e22c9b0de8924e99ac61aa7)
(br 133
(k 7 10 0x24eb328c45946e724e1172797851cb496c6c8aa3ae921b2f0e91511e11e7397cb51d28a9c3f9494b496a8aa4cad1e8f84b91d47ac437a8e8623c294ae37a2c8a85752a6c4d94a37a8e5ec710d9790f12e4594715a18970fe8b28dd243d2f21ae9098a3b4f43516a73e856438d05469531d4abf)
(br 84
(k 6 8 0x6b94e9310f5388728d367595c4588b26d4e2c24da9d272f03aa1d4631e563dcbf10ea38d90129b151465f9d516e707d9fdee3ac73a2c87a6d0ec3)
(br 77
(k 6 10 0x95474434f2b107d588734cd0f1fc2ba8d023a4a889afb4aa9c438ae618871f4379e5662c453ba52f28d02544978a1d65518ec54b14ab5c748791d21765e8161838cbc869fd0ec7)
(br 147
(br 85
(k 4 6 0x3f91ef708122e5e22d62a70fe518452c516bf)
(k 7 13 0x8122c23a4c5192a58849cbcb18d858a04957d92f10e4bd276142487ac516a709523ce62aea8a047151858a1c4aa0c37a8c3f8aaa9aa89fd02474da938d84092a937d8630fe3787523cc6451260d78a9d35b3fb9cb145afc28dae5f81bdae952fe821bc80a1c938e9ce1d66358acc2591628c51cac47946fb22cde4ac8b3ad0e3ac0be80ac51743092ac5f6226b175a3cc6c7))
(k 7 10 0xab10ea70d773a8c22afc558f7499251b50eb30f75290ec7055c55ee43d461267330df68123a35ceba98bf258930e66f518790f7a9a5e739662245525475f69510e5582fb5d4622c4ecdea363957125a8d044390228c934a917155f8a3116870bf8ea4ce70967d916c312631d162af3b4ad47530c745c7c87aacff43))))))
(br 134
(br 74
(br 88
(k 6 11 0x55c18cb726cba1de4d976234508da5c7322e4e21e8db5c4b916cf4d8c72ec5aa5c97a5a9f96d6e165534905b22cbb778ef25ccf50d2f4d8c7136972ed6f410de3985dbbd711164d8ee67d84fb35)
(k 7 13 0x1365396e77a5f11a2885da66a50c9b2dc5196e24c871bcb74d48d9375f53cbc6784dd5d6e46d4f0ba489b1ae7bacc8889baba5ea713626d0249a8c7b98e26d4626d76b7a0a240ba55e5b0ba490b1eebed0c5b9434d8c785cbe8315))
(br 82
(k 6 9 0x17e5393626cbf77897d24e26112d478a9419163c849b1c42d4e8b0a745a6ca6aa445bbcfab1028d3647906692682fe8697d054d3294909b63d04e315)
(br 90
(k 7 12 0x1490710be61bdd031514e5b893a4d8e0c6379dea71324b926b730c5b92f77aadee1434da165bd05d249d0b0b28fadc9b51a248590f137337784b98e4cc55c9cee4da4844d0493a9b494090b3bc46d4e77a6cfab1)
(k 7 11 0x26dde3a4f744c7b8bb4bc47bdeaeef558ab21c49d33778ef4d98f132222aeae8d8ab3f8aa9b47f939def72825a66ae953a2431d26117451564590f8dcd54e2ae22ec249b1e1643d5710f45a9dde14f6117655d3443d4e8b548cf1168d91b87a9c5368a43e8217687ab7459abbd36b1))))
(br 142
(br 74
(k 7 11 0x8d9d251d133514f51d4e1ae4798c9b3a4a758d84859434d96e4fc51c6e0229f3f12e54d661767126d465a96f438ad645394631ca35b92726ca32de4a4cd0fa190b26cb724e99a1f43588c743e2b4107ddd68235c8f3ed4e958bf2eca30a3a7c549f93f5ba9c3fcae361fca329cb71624d96e21ed753a1e5e21e5b0e28f0b72d91f1518e67cae8751)
(br 90
(k 5 8 0x166a33dc711ee518a31ea244b9f47b9628122649c2254eb77b9010ab3fa165ba25466d)
(k 7 12 0xe90fef744aac12f46e4e859b427a1643a043f9d210f5197cd512a71163190f3ac85b1d262054e4dac42052618e9b4556e12ef722abf09a97d2e4dba474c947b97f015987bd441fdef2b1ef151d67b94f50e1ee955a144598e14e4d8fa8b0b125e7bc04fac79a84cc53c9ec2b4c045f87f7b8a32fc8f268a738d44daa5)))
(br 150
(br 74
(k 7 12 0x8fc4c8f9675713628d6ee914628e262ccb707d47e269b2eeae26cb328cb774d044d95233cd7519372fcef46c9b5389b5bcbc22cc729ca389b9c3ae4e17e3b96cc7548d733d362ec2da6c338deeb5bac447cbe33d1f19eb12dc8fa8cb32e8a92c48f29c58acc5991ea333ce609b5b9471f2cd130b)
(k 7 11 0x1d22af1377aac748c789a9c75863a9e6a24c55d8ea7858d7116cf4dac45f853a1c85afcea55c5396cc758aa4748eb0fa4d512c709a9758842cb15b8899630b63a3c8da1645afd5255c1f57e7f4cd03216779d2eb55855cbc55830bacc75bc4ce94da1477847bbcc738863c9c63c2c5fbbc8a1627d9a885afc5f91e23ddf130e277a172f36851a5ec70a34bd132c58e8f35c54ce72c6ae8aafd52a5))
(br 166
(br 62
(br 84
(k 6 10 0x97a9c8f0ea23e2640440d1b80d3e5e872a221f31444eabf04792e020c74792c97aaeab11ebb176a79895188bdc91887c066a1768da065b25f0f31e4a13644d2b4796622b1)
(br 154
(k 6 12 0xe91cebf036afcc75283bcda3fc6cbb5388111eef558b329dce236a761bdc3dd26618f746c9b1268b53901224408eef755cbc10680a3c5f8e963a4ca7318a77787329ccf0ce91bbd36b1)
(k 7 9 0x7baac5995638d0c55c9c282b34b92f25e47cac4b91f5755bbc438ef898a8a62b5748cf3bd629b0a529e623dc98afce9a18ab262a7938a508f7ba5eab0c37ba5ea7779b414f132fce910f77936b192877aac4da9e6281)))
(k 7 10 0x2045b9662fc95a2ab34b91322b2f4da145f88a91538d2536a50ef2fd663dc2dafd521ee8f2fc23dee8921c7bb0d560558e753bdc5ba8d13315a8e92264c4fb7b9d2a7043994809c662bf17e7b9d2a0849957319791b22dce61a3d4a6d))
(br 62
(k 7 11 0x29cea952fcf711e4d8bb3dcc7a1ac5412a22553654891a5f4577c443be865f8ef29e5e225d23bca71de5494e7510f01ac8a73be83312a24d92f0b663ac552778a93bce73a52fbea232517e7b89515673a16bf1525d95653d4ef73a8679ce95186f7808ab3a4f74487797e47aed33266185118d8bf23d7629cbf33e060ab47bbdee5b25645a16c70c23be2267bad6335)
(k 5 8 0x1414c47b97e748c21472f3a6a24052b350f75391e2669a95c8d9eee71463ed4e5bcbd2b11))))))))
(br 116
(br 99
(br 77
(k 7 12 0x19c33c8f286618c25f468fb4aacc155154fcc346adc4a8851d51546ae429cf2408ea0f3291844693f4b5ce754b87925430cff29185661e498a5a7523a61758850b230a34a18a1d367e969d450d16818aab43a830a7cb7758812f2948fe14e7da890c5b8fe5522d9ebd046c9531a88478ce4aa353113f46c35121f4ad0e20d74d2c92a8d1d6bd948ad25e9fc34b8895a89513396b50d2f45a362ab5)
(br 91
(k 7 12 0x33e5a0da9f2567e137219468d0314193ead26e958a859a34598a38aa5446ab4962b48aa54b73b1150feb34a84c4db511ef154f8bd13b7ba3546fb096a352e11546ae449a253e13f2d24c3f9121fe9eb34a8672633f13e4792e3fcb55aeb)
(br 70
(br 81
(k 6 9 0xb33c9157b8cf228a89e52d3dcdf2b1668a99e2cccf454c225ab31671537cec539122a26f598f78abec8a8254df4f5999e8b)
(k 7 12 0x61a5ca71ee9f09758845a5c855988b56d0c1863acd75f0795c96a61d453e538358e7513ad5b2f16212ab51865aa2ab94f856cbe9727e5b6a222e86955984487975a7c9704adaea2a1a2d5a089d46d68b538fc458937595a16a4b4b527e36c5572184893ad5b514f85f33c0da9acfd86fb5399c5996a968b33c8ad2cdee2d4b122a44ab42dace762c4ad15a5ac4dd62b493986a71d65999e8aa55f68f))
(k 7 11 0x12ab31622c55a8b16a5696633dd645a5ca711d588b129a4c4749a99e759f56223d6a1d6971f644dd644d4f45a3d5a63067af54612767af44c57afb538c329c9f5a9c425250e3a95598bd12ab94f84f986fb5393f4b431a2c39c44cbcde1ce95438fb4ac25cec971868925eeb4fd444bd0d5a7f))))
(br 81
(br 150
(k 7 12 0x2e47f26c758fe4d83f8de4fd6c9dc54cf0de4ee3a4fbad6e950454f94139e4e39d36ad0895b84ecda915f99ea08b333d622b440e9e43a76899b53ec508925ceb56845b3d6226c2549a89cec4f92aeb5b83fd243793b4fc0cac95ba4957a0c35668d)
(br 123
(k 7 11 0x52afd1d434bd0ad7d89aa4f5b258fb1167dd0d260d34f112875581b48eaf54abf9d9fc9aa622560c34942a1c98a6a9f59a34a0933a688d2f66a4ee2a09f1be9a6d98b142ae52166fb29e93d6e6a1024ac567604d9d9f66d23662b7)
(br 141
(k 7 10 0x10b0fe2b48d2f6a243485ab4bd2de5aa1a8da488ac2c2b4bd85cc69ea715a2cd1a2d48f43dced717a2766d294933f8a57389aa9452c749488b2062a98ab452af49ac3616bf1314dd3b5697a5451a2fcbd1fc545668d9a85f4d53b1718acde1617b310a55ecd58a9f)
(br 69
(k 7 12 0x4c5370c598856b5cbf26abca7ea3031434688d50cc542e563ad152966e23543115224be2f4ada48bf2b66e53c2cae86da086da6b16630f0b30db3515a53d7b31539ae434bd2b442d5b2e4de499b57e2342069a8e9b41bd351b69ebd2929ac359f2703fab5ae21e8d1fdce5f9560da8911a4dc359f33)
(br 60
(k 7 12 0x9f0c598d744969249682316630f0bf22497ad94922425cdf5b599d643440af59e2b4aaaeabd98c9c1bd66315564750d2f59f3325218b5d9888d156ad436931509d9fd0b5298a13350492a666bb6acd1a11546a544690e254deb311a1bc613fa7d5a2fc94a6ab33ac27e2282b3c2fc8720d4a46cc57b51)
(k 7 11 0x950e2a510e4f9134d16a0fe8921eb559859184879d6694fa345746d2d4e2348711a52a0da5acc51abd13b468ad75862cc529819314dc73d0e1e067baea74150c4788167cee4e33c3ed1e16c2057b0b67c9c2dce78f8ab47855a559e42cc54fc543ad1a4d98a14f3185c3ec61a4b526a950fe7592967af43f88727d12ad0ad22ab54a86d2d4eb33d7a4fa36a267))))))
(br 90
(br 134
(k 6 9 0x4fc55a5693bdc939368b13f1665396f2711a29d1647cce2a2548d24e46a3cb758d242c51622e1e1129b42cb79f9432ddef41)
(br 138
(k 7 10 0x5bcdc3f9322c87f1ee9f1ce5393e61a2cdb4d12a143949b44d8d650d2e95a890f13e67276f7186a18538fed68ba4951097619514f931495665908fcfc5bd0ea295be83f91eb31ee9f0ce7b9166da6a341365b8fe952e846cb230d251a23446a7c4491a36a2e9aad)
(br 148
(k 7 12 0x57df73f46c09738a2c8184b9c67e9f2ce920beb329c1c67e9f3689716e389ac38a7d2b6d12e448da598b32868b4cd03186f7166a48514a85b974db3fb6ab41ae8b2cc0fefb9fa7cb224e0fe9f9fbec4f96f0336d3423c46a7c7f5984f9c54e40cf711a4abad6ebd)
(k 6 13 0x4f9564d88d2cab692ae8da2dc348e2a75e8a70a72dcdb5d448a6d243689fa986d3bd758b310c32aca8a7c953e828f3f22c59833bad3f51a69642dd12a8a551b25))))
(br 75
(br 91
(k 6 9 0x27e8d598ad236064aa6c8eaac94a6211a812ea8a8aa9526aa89b64e0fead0aa8d25498a528e835a34959a9b67f0b0cf27cce25498ab4368952aa36a22c4c32b48d16213f5b29f6b37a565aeb)
(br 85
(k 6 10 0x2047d1dc3ed44869e52d15123a7922e1f430eb4ce6a2630f85896bac58ccca0a630f6294c2544a9f66a4d90f8592d10a3cab47d6299c4a9ee4ae1e1867129d13256668f)
(br 89
(br 70
(k 7 12 0x2b6990fec30fe87d0c8590f4d916758fc3dceba793e1e495a1645d0e1e530b64752d3692275a7e378693acfe25a869b49128e9abad3e292a8c961f1b0b0ab2a4863a89a4c38d84c54943636691ce164d9d68f)
(k 7 10 0x9b4d442c9b1d735ad8ff1d2822266a1fd279684d8feb9217278e83f937110b142e929ac9e1a9507310a3c8fe5f26eb627cb12164d89f3f9e69244442cde3ad0f274aab41e55a2b4be3ac4295a48d24429235b26873a1572c5))
(k 7 11 0x8f2148d1d6c52aea191e9b2167591d2a91a0ab434da544690f1b5163ac9b22c2362a4cceb5894d2ab912a0755685546ac5162548b2e42563a49e1ab1858b921e1452aad4da9c2b462a7c62ac51618ab106d62a7e3650c2e5174f13187a7e22e861174f8d97c8dc9e16bf04d47f42c9b40a354e23a8527e479d68d58847a2d4a18a5cc6c14a46c6d727f3ad3ec3))))
(k 6 7 0x4f88f27d62cf11d85aac468afa368d2630b4facc4d8ee1b48d33898a351d9f820536c50b127e92b0a565ab7)))))
(br 91
(br 141
(br 81
(br 151
(k 6 9 0x3f8be9527c408428db554a53f4d10a5491217b352a31d0c529c9b4d36cc40da85a785ec050da6896a3a5ed554d29a5ed466f151375e912628bd5c8d72528ebed2aeb)
(k 7 11 0x1314d4254c5225d66bcdc418895dcec292a1a54de22b3750e3a58d7c5366292a5a4b498a5af7cd89490ab3166bd2a294976958e85250a234deb35889da6f1d2b3314a6174f04a9765a2561a26a6d5e817d326d122bd252958eafc23485254be3ae6a20cbf17e622fc42d54bb9d82e8da5ed54bb9b897213154b45d8fe214916288544cc44b90d40712a890d2f6aa5dcee9e9f))
(br 90
(k 7 12 0xbd21a4de2a8d26275bec2028f4c83990729203154f88aa7cbd4d97427e4a405512263b0512f44a3a13f3b127aacbe2a4bc56b0e5213248a0c9314f1d14e488911ac932fa342f88f9da7c3eca93f93ec398bdc569375262a929592769fa87518e892a34a7a871d94a5410329a6881224978688112e75a563ab1)
(br 93
(k 5 10 0x2441b47f4c922bd047906778a4cd4a6cc54e6d245ee8d2c44749f36899474fe12d0d3ed2295)
(br 84
(k 7 11 0x8d30c4f10e235066715a2151e166b1469cc1cd1a9717a4bd5a4bd2d4352a21c8aa54a6ac51a12a8d17ec32c6d25b053a7c4293ec37b89f30e0a30d7e454539874d979b4568950d225afe16455113ee5e11e2fbdc7b90e4aa64a74692d04b3ecda59ab45994e7ba35867f0bf9692a5e8f74689543459a35629111e24b052228acbd5a2352aeb)
(k 7 12 0x5ea6c4f966628c55ec1452502b10fba48fb59a544a8fe1acc33682b53f0513e4d51d77ac4a4a55d62348115f0832e5874f3fbdc5690abf111234b93f943b493775a562a13f052fc2e486a7c35a348a9510a4692911a4ac955a56c9596a1ab1ab86d27c58cb43dcdb1d09f368b186b145c8f7599368d0b39696123e3a86a552297)))))
(br 123
(br 93
(k 7 11 0x13136a341b53e4b89720d22c5099244a98a92e21c2ad7a4fa3a9123a98952692629190e34a34da8f11f50e2a06d8fa1e46235114ba544d5318686d31c954686f31c5a86936bbc89a621acc7618911de6d62a7e9a4d46d13547d233691563a362289)
(br 125
(k 7 9 0x15b31043a1c548e8224bf4d9484793f3b50e2a12f2fa3c2b5028929e62b526a50cb313f4d94844a7cad98b1c49d3b3f90d474be31c8127e9a53c5f21d2949d662351d102a1c9ca1ca62a0a7439292fa344496631c9f2ccbe53d3662a3)
(br 85
(k 6 8 0x22531519315ad345c92a25546488449a56b411225c95a204bd51877a256b1d122534a3448a91533112a5cc7c51d3c5196a1133148d6e2b2f)
(k 7 14 0xde5f89522aad08aa7e9ab52625362aa9418832fc41cc441a25462628aa34892542f715418dead11227c7f3784c8989b5154fd350627c4c515a6a3646b517e97832a0cbf9888d9188d29a830febf8aaa4418bf988536aa8310abf8aa8c23491c449e47488a7e2a2d44f8da8d25682973589f91ead04550236a4d5a4552a1494c69a8d4bcb12451eb512a1b57ea31622c48d6295a1a481479114aa5cb73b))))
(br 132
(br 166
(k 7 9 0x1031629713ea313e61962eb1023493e82827cc347ca62658ad440d6a2c52e2269f2c440a6d8e4144fc4cb175ab44ed8e5d9d619e9b1d69d934bb518eb2ec51977012e56212e9b2ec919793592347bae268d)
(k 7 10 0x53e16950975892a455462ccc72048a9464ba5536254252919ad2b155da3428ce2778b1283154ac344156a2544aa350b05b4aac52e26c8712eb163ab4276c73ad5a25d2345463a6c4aa468aaec4a92989bad1b11))
(br 150
(br 151
(k 6 10 0x454207139d88110d4195757ad90b8a85393644a048f9ae868d69567a8c47885cfc86d6d1242e2a0d6a310635a549b67b1ca78adaa9134781ad128d314359ae95518d723c9531522eb)
(k 7 12 0x1767f33d1a3153ea313e67856bae92b12fc56830ab448b153e215623ac5cb1cbb61c145c9120eb4b98ead0a37589b5da34b22ecaba8c9fb1c184b94695aeb358972aebb0da53d2ec715a25d1aeb47827c81ab8ab369222c435a35d69706d4fa8c4f89136aed8b1311a2ad7e23e51a6cbb58847a3ec728d230ef4fd1a244c74793f8fa5c47bae261d6951d6ad15ab10eb42b0e0b25))
(br 159
(br 93
(k 5 8 0xa3a3a16a54a3c4aa5e4b1305452a898e88961c14448a94688ec952ab1)
(k 7 11 0xb12b4e70b07f27cb15fa17030b64d90d8996216c39c2c9b81ad46191d30d7e2352a2b459d356212b1d05b2d64a496aeb13590506f46902b1086a356a954d8954a51523a9185a5c21a8e91d4bc4d0523a8285b86ac67605d47cbc8691d4bc4c97987054d886a3ab14be16c726e8991d8288f1868ec164a1ac8e97a48a6c89d7e5eeb))
(br 168
(br 51
(br 117
(k 5 7 0x56a0425d5a8909f5196213662a8e5e27e268d08da793e2268d4764a1ae5adf6a31ae7dad65e95)
(k 7 11 0x899b44a51585a267da344565e9a840c2e5298af442d6289873548952c5135a8b52549da16455317da268d10ba799e97af547270b6414da27d521b48ea541b6624b99e8d16667af547030b34c5159d8ad224958585ac7c4a9132f4d88d29b597db1c0a91c5471525d1a21c8fc552a1466d2d444d3e8d24a88a5512bb))
(br 33
(k 7 13 0x8516a8125e29ca911334a8c759769fa69b45a9273ac5198f2f04bcbac78ad0d2b1d08aad5674a8639d68f12ecf5882691f5dcec9d97c8719e9b24a98bac94c9d4610298a4ea312a4791530cb54db1c4796a4c54623d52eb978a331c4ed1e8fa5c4fa5eeb89a344790e26c4bd36a34092f25f1309b4089b4d53b1372f358b598a8d1a10224a8c4be2a75ad52abd)
(k 7 12 0x1623fad4368b32dc0c469124a88716289a3446a5552eb2165890b5f94d8991d14da28fead0b68d29a6d10b2c55a26d1b578189522658ab494a268d75a5c8e96a5e849566b144d1a44c524d64fac4224eb4f9372f5692f0d74323a67a2b1f162fb25292acd2ac711208935a3f132c51a06b46a5d153ad2abb)))
(br 51
(br 177
(k 7 11 0x4a425e5298a3498a52bd1664496244cfba6b1c92a5e4be0aaaa260973ed2a8d25e4aaf652eb089254da5e889a244aa5c4f9deeb46aec9885dc14b12274d4f89712eb112f05678cf122eb97c0c3ed0b519622ae26036af5473197855a16a367c9c7585663ebb4a89f26c4692a255026f2b31f23a2051a47c6f26e9b5ecbd4715)
(k 7 11 0x13117494af494a628d12a12a8d43512bb08d2b50d449661f69567b1c0b188a5295469255684692b295ebac469365d8a315a4dcbc86a867da558e17aa32545e92b2f75c5428d124953e25c47676a367863a244a98ecf136254c551bae5f03131519132c42555685a8e9e12eb11024a8835ea8d9e3ed0b0bd51d6c51c54399468908151956cf0ad408fb4a8b55ebae5f27))
(k 7 11 0x2fc58ad45993e398891624ab3d6b0324a2c6522244692a5eca68a075a2a2a931dd5217c979dc6f45522eb2228289594a268a91f33cbf2828e91b251625fd344a55a44d1b578184dac4a0a9b13216bf93a5c828735888326e5e29b2f4140d74f47d2f130a69acb346892a529756ac68a44d2f93b1c378774f84a9b4bd09f47d1226d6225d2a8da28acc7e2abb))))))))
(br 81
(br 141
(br 79
(br 133
(k 4 7 0xc59ba5225e634f12f3b29e0f2972fe76b3)
(br 98
(k 7 9 0x56ca7a2b594a456e5a4de2b5116635eb73529e35d4fada6f3114f35eb6216622155f8ad242e889234c21fc833285d16a8d3488925c30a94e20be469c4599a50a5ac9321c5ca6e5f92c5fcec5a9f65fb5cdb4d)
(k 7 11 0xbb36a9452af44a9724ed665e8891119dacc4ed5ad7a89fc59a522ed120968929e9529eb3af8449c45917c75984b50d24392a47aec4045f12b5fb59759dacea28d0da2346d2f51e14d36a1aa50da8aaf57e3ac5f57c4b9d62fd455aa9)))
(br 115
(k 6 9 0x10d4a97a7f112369494792f4d61a15a8112ea916a569b41ccdabd98a9c1628d2a49e2349b50c52aa51e224a53f9314d54387b5c4ed271ccd7122399af313684d616bd25a5e89586aa54abf)
(br 95
(k 6 8 0x1b437a9437c548a94a0db434986d2cca50bd52a4cff1d10da1886d264e1225ecc4434df159d9374a4568ad4297b310914c4da52895599be9f0b)
(k 7 11 0x1668724d0b0bd2a4b5acd0ef7152368b35e91a25c469376b37857d2f8691f1506d4683f9b57b312583692ea90d2163490da1d5534d2fa352643447a1a974549aacc5e83a902adaacc616a708b10236d455a43d662c459a342f8eb97ab5524bc3ad6253d0d97aa58ad7))))
(br 136
(br 70
(k 7 11 0x410433cd24eb1ee92949546563de669dacc4f8bb29cda8908b528bd8a935117334ed6675dcc4f87baec849167bd354a2767baec639eebd8a93b44cd7758639bc54dd69990995a769f599ac7b8c74483ca2cb6a9a8ab1d4a1bd09125b09e4ad9f6f7598a692fa2b5dd6ad12b56ceb424f7c188fa1e871664a9bed62eceb1d65ddad3e498498dec7176598bb62a7e7697)
(br 94
(k 7 12 0xb30b926c9552b1c294b33c916bf07f2fe4e16655ab4548fe6b94a66f709b4558e2cc3cc557e4ec8b0d6544733f98a4dd9d7567951454ad8a59d9567f122c57bd04639ee14e7922c8794e63d44f78a9d611743544529fc9b3159f2f14a15a33c3cacd2b513f8eb0b315548a91ee38a941acfb22cf736a458a9f)
(br 86
(k 7 11 0x4bafc8b0a53790ec70c72fe8622dae86c9c599163acb31ae229ce8b938eb0e73ca9449a54b3097439d64ed666ba7ea27f0e74a8970f2a5638379e5669b1ae8a94a10a971167ba248a88b3de9a6d2953e21566c51262cceb4bce7438851e412e9a229b53ea9)
(k 7 11 0x136850854f88545b1450d125d8679ae4793f51528bb2127ba6a2ccb9a8a94fe39c9f4bd5227c1728b3dd4a7f0a7a99ee7393ea91354cc89d453e33c44e669f459274cc9f7bb169a6d0cf3a8cf1fc9b4496d505351524da2c9abdc36c9d4a2cccf1565994a2959e4d64e8b1225354a43a4e15b4fa2491a2bdd8b0d))))
(br 146
(br 70
(k 7 10 0x9710e514de96acccf116116cf14a27cf247c3ec62d4b11d6ada8a5b2f112678c733ca7988539bccf27d6619f514a4b16b86b2051d1d66718e4092a2ed3e790ad2cea28a8b358a2e1e0be9310ed70b337b1c9f7ddd425ceb47a3f13)
(k 7 12 0x10a40d443f873ad5368b28629516294f21fca1943a9a6e1e0f24d8e29aa941651240ad45d8eb13ebb3f93695a888512e952064f1d1ae13e5988aa520a953f889a94678de954d858935532d0bf7d8a56b8bf156972043790ec70be8ba18eb40c599d6671662acfb3ad3e790be528a581852a7dd61cf5b1af53938d7a1a2cfe18e598b240a1c5290f59b9d3625e8727d52ad))
(br 151
(br 103
(br 98
(k 6 9 0x12d0911c4ce1566d2165a9f22a11555d34da468834de5a2b65f24e8316a7186a2c0c26b2f93622c499067952922bd)
(k 7 11 0x5ad0e9a6d0a52555622d275ac748a94a49d6b0d1167586b2073ba188b3ae4ebd276116a555899a4e8b20aa688b2563b515a86b22ceb5e9fc23ca76392d40820ca745c9d515a89d9d65f27675d84915ea344588b5ea6c4691510298c9e1a11a42a0c4492aab2fe5a20c244e22e88fca53249ec279041ca68a879314364e5062a8b08f26c952e935b0d457b0b))
(br 117
(k 6 9 0x17b352a42565a5e95b0b13513152516c58782b6b68b9385296b4d47462a348e89b82a2aada8a5ad7)
(br 138
(k 7 12 0x11d234359564daf44d8bd255570f09b15ac5a0cb431e7631ce74d838b14629524ab5d5667093afe7643e564d92715a7f21aa91595061ac5559e450e6635c56e82c52ee27c8f2f90e2b48d6b8e75ad3751878d7131204ada8d6e4e8b0d25c8992b4be26c369bd4e53d0d43d7e19c93a2cada6f2d63c2ca1ab643d433165650ca99d88097226327ad9fc8092aa92b61b4bd5cb1556f7)
(br 82
(k 7 12 0xe35d13b2acdb4d18e4ac7420cd24a8b538af49aa0a50d270b64d957518e91d4355d05ed463a86ab505ad89f21a2a2bf5ec9ca88d727d512fa030f0e24493656b1e6279017d8a474ada8c3c4366256c9dae26d2724f0b63a2c86a6a469521bc22a4e5355262a3c348ba3b8a0b1527544da548b9276a7ab6715e9fd56f70629b4a99d8ad3142b58f0d2822795a82b5eb72d)
(br 68
(k 7 11 0xb51ae4290d62aac6b94ead2ba18e714c47bd05358682d4e242d463a18a712165a162a70a717e4ed707385b1d5b5b07398a8b5696a22cfb26d4e2349b63823d16d727c215ee7f0ba05789cb42fa2cd711ef736b15574d)
(k 7 10 0x1432bb0b3145fc9c8098a8590142cc5879551aeab2ab0b93d8c2d61e4754d348c52b4a7438e7510915588762873568a8cac49bed4ef716a56871628ad314a9157276b8ae8bda8a1e93a2c4358a568995e9e57e58c8b16a2d51a56d454e2b5ee5f))))))
(k 7 11 0x21c4aaac3786f4d893ced0ee71318790f23dce26c47bec87a2d0e1cc1163cdd4be8d1752f94a7137b1c3388719e1e2cc45a94e73f895479094150f21eab2fb5c528a57388f1fd5625486acd31454de4ecab14ae709552c2e12474b90724c52949cde4997d16bf14a18a5f294de22d0e21d1a589cef7)))))
(br 86
(br 99
(br 151
(k 7 12 0xa942c96a6c0bb514da4e176168b1511ad3e05539a7e161875b50d2710da095b94a0a98a2b0b459b44ecc32d84acff5150cd650d274584f9728b14e479cc5391ec385a2408da8a4e4b3993b30cb60ff5150cd61ac2353e479ce161fd4349c4790f2b90f4f8df0b4587f1cc174731aca21acc28b0471ae924a861869e536a505ea7c8f3f8874da4e0d69f23c4fa6ebe27e16eb)
(br 161
(k 7 12 0x970e7291664a536e70a545894a2a8d4b88d599bc86a664c61e2cca58487d99c46c248f88d87a2e2a870b34fc8793f2b30f2f9714349537a951613b2d8d645a34505166311b0b4b82d9494949535a34a4a4a49e026347ac43ed0e42d2e3ed0b1f685a551e54c6347431ac4b1c2d16bf10e13b3985f294d68d4788d30d16f7)
(k 7 10 0x45a949711e4aebeb30b37d917271f612a47bec47a2e4e27d52bf1d619c8f0614f987574d88730c75a7d53051522a51e12aeb1d6a91519fa6e3f1328a23d4593909544fb22d7e14599a6c2cd3747e6751828255171f25635aa44b91647c9c23d2e9b1338f86347bae263ec598ff3313e47cedef11)))
(br 75
(br 95
(k 6 11 0xa193355d0e50c848d75731a3a12a8718d6218b574fcec24e87d0d2624e3a24c47941a198d621de62dad3e8b42c49893858875882c5de62d5c42cc536c553f1b)
(br 85
(k 6 7 0x49c43d594a91d2e60a1d47910a2eb413cc3d634324e4d8545d6ef898abbbc4edeec54f87521477936759e56311)
(k 7 12 0xeb23a404ef46c6c93873154794692b4563627c8d11675a368709a9b88880a528a9158da36b2952570522a2349f8d89f10f47d1b4395bdc3990e448248aa6f1cd1a2565f12a87428809df3343c9289b88d1444692eb3cac42c5164d8b111e515de1628f87a2c86a6e2212d85c144b54986a544a88d3bc9b86ac636a7)))
(br 84
(br 89
(k 5 9 0x24c1fd1ad739c1fc73469ceaca1c75a67051ce3ec87a2d0e234236367db0cfef713222d0ebf)
(br 95
(k 6 7 0x29c7f27c5ea2c4793e46e624ec1cd3e12d871ba69b430dee30cfe1f61b6369f398bd10242d34619d51715)
(k 7 10 0x87b9c75cbc7587da2aeb97a7c16c4163697a2cbe1d43de625f12f3990e6db092b12a82c6e1213e6746c39a1f2f12f8692f9897d36a728639e5e1fd2f999314549fc1498a2b2f878a727c4c4be8aa5e874163613e3fcec4c5154f8259b4ff1b25298bec4c47f2f92f1fe2a8b7b84465e8720a5851597a7dd6c3)))
(k 7 12 0x504e75983faccab6bd0c27d6653c6c819d713166999d61d7512a262c6d3e1d751151878c39fd0d1b6b93f2a285c6d4f0508ab15163adde10b3167e6d13662c542c26ba8a2aeb4f88b117153ac75bbd5618a9f18a93aac27dd69b6b833a049f93f5460a6d09e8b27e8aa554f2f13e2931b4983ea4c9f458b90fe894555646c7d27c46cbe7f59881129a19438aa2cb322a8da7d86f7))))
(br 76
(br 141
(k 7 12 0x2a49527c1e48754a9c3ad1a5486b93eeb4a84b98c4b89722c9143a34a6a622d5de9aa7dee42e0ab30b329e0a50ca77b9050fef75a9053dc3eceb3e8a746a1d52c311a818fe564834a9310b93789547d0c47448a36629dbbc7794e41cd5ee30c92a6a9f82aec8a9264d48a94f1d14a53c36162cd864f86d254e727d7624a98a227d1ce22a6d4f87d61d343aa2b0d2528aaf552bf)
(br 151
(k 7 11 0xb908b204ef2e93eab0a70febf3e91a1fd0f2fd7a40d0f3dc5f8a761cfcda0a6a3deeab30c9fafd4a27c4da9c12b0d3f916bf156f78a85ea2a9f75aa43ad3e27d9e19e55c9c5587da4c4aaad9f0f19e859deeb33885b3c4fb0e7e33c3bcda8691546b0c6793f2f45eb3e0249d0b26e2a5d15649d0b3bd9e9545847c9cef28677b0deeb5)
(k 7 11 0xf245c3cb0cfcae9742ad2e4055243c5393f3f5d9f4778bb4684faee3e1274baaca91debb3e81d64a952bb46d151f130bb8e89f0d69716654aecfabf09f1fc45afc5fc9c2fe2b0f13eeb54877aac5593561c1445afd2e23c2a49b759129f3bc8794d778ef618894fc14868fabf5d86b08d59a2c4f986ab27699a6a1574d94aa49184fd1543948b311a4fa1e899aaedef11)))
(br 71
(br 136
(br 84
(k 7 11 0xe7055cbea2a522629cbb2adef4d09386d99d258b0d177528399ee86ac566516462c5d621c5fb9c89a562fcf79498a9f1062fa26538b31de89bacb2b1a69f48a8c728b23079228db154faf4a68bb31e922cc31e26eba887bd262a28ab328b23176538fb4d3ad628d)
(k 7 11 0x1deab1deb318653966434630da86c4c5293b3ebdcc35582563625666a2c35622cd1a971621514bd13619b4939ef0d5291329cb30979d8d67d89575ac51a22a9f0fe1f6f738a957ac70a2a7e1a3dca6c4cda27d220ef4fa442cc95baddeb13e877a7d7a1fc599d6ef4a861bbc9518e4b891a7dd62469f36c4c5393b4fbdd1abb))
(br 141
(br 93
(k 6 9 0x8d2c4599522352a8724a3893b2c5de1f491298549f4bd1128d2024edde6d34836a34ef4aa7c4f962c3)
(k 7 11 0x1de4aacc104c56184d98a46b0d622548d30d4e3144b51d42ac416286a3b2731a54b385b43ceb589ee8d59a5c3e8eb4f858bbc5350d4b5622151af75983dc259cd4ae70b68714a36a7d7e434535627d10e535628d14d36a2abd53aa43153e2349f7b91d29275a352a04b419272f414a694d97ac492a554e162a70952c505a898a9f6b862a7c4fc1440ac586b5))
(br 70
(k 5 8 0x9fa5cbb31d0f061c3ceb5a92b63cbc0d64da5c2a65a26ea2a52a253552eb638c725c54bad7713)
(br 62
(k 6 10 0x15661a265fa5c5f94e59845bed62c703adde9f4a859bbd62bb0a1cfd5182a2649c5dbbc8b589273bd0249c22e02ef23b514aad43ae5e105a8bad3e18ea524639acd62a9)
(k 7 10 0x2a463a946397682a54548ef1fca94a8973acc7528eb31e0a4d16225c0ff5d9fb1c8b5282c4e6a7c9c6397675d44599773f4a8449030544ca8a556b1d0ef588ef2cc9712da489b546bac75284baacbb1274b98c2cdd65dbbc599fd2a49caecfc408bb4ad444f916a89de40a0a89d356a5d)))))
(br 141
(k 7 12 0x953156a25ab154a7c2e4b12052e18a829157bad53e136e7096bdd8a9f09b43962d754b0c08d5498ca1a4c54b0cfe244f712287778c321e871bdae20a58d344ac748e962ef0b12369e2d64e1fcef498914387f61bdd2e2547b9862c495758ab9d65d12a7d0eb2ca36ea9707798a5f7b92ab54facc8e90e42d4a18b2d475622cd860da48c2c48bbcc54f845a7c4f916c322a93cb552bf)
(k 6 11 0x58b14a96189b2e58e2929731c77ab64d5f6f759a341438793ec32fc3153e58aac3ac3193f338297e56c77aadeeb34b84dae47bacc35cb346ac58e166b1036a7d562ad66f72fd534d)))))))))
(br 115
(br 134
(br 90
(br 141
(k 7 12 0x13d09f2f5d251ce451cc4117272dcef4c8acc54539ed7b2f0e95ea623a435c9b3592a9911e53877d6536bd9ec8c12ab70b78aa8cfe26c971964a9fc6592a8f318b116e959f91327eafd24954f86b055e7a8d224d67311e3f8954bb2c4aaeddf3b0d67b94658429cf6bd06b4787b28c654d92a999e829d473122651ce5131d1962256e44ccb09b1f44da667aef35893a2c9f7b8a732cb75888b27d474d)
(br 116
(k 7 9 0x10f3dc196f7a1a172b14a8a9592165bd067f1f296879162f45ba174114e2249bb68971367fa1d367f230f65992e2f53ba48b728ccb2cc91a5e8b3dee21541dd3616277659666708f25d9659bdc658cb97a2e9b27)
(br 151
(k 6 9 0x31c4da1e638775199c4c87f6596f3f19e1333f778a30ae3d92667962cb93a2c11e5b1154a9ac7b5b8b75388b24f3f0a24c89a62cc493c5596f7)
(k 7 12 0x47c9da122168945c9c31d12518a3a1ab48ea264fe3e1624fd2abb91858cfd09938a6c9deeb70f704ad0e7b0f8e88aa54b113ba1bde562121333d1634d45c3c4f5154a8468fa45d35633f91812e678f7619ea5445a8c67ac42767f23e9af70f728cb1a6c264ecb))))
(br 81
(k 7 13 0x12d29696c4c31da67bcbc4edee52d3b69c7c4dc3c4d61e5050b223538fa4e052ab5a67521cbd33e5e34c2f4cf69c7d0f2b621ccfa9c9c4bda71317a49d9f0ba7a2c0a1a6d970f9889b22b3b14b398f89b50cbf2a47bade5e42c5fa2e4e2dcbf22c9da7e369923a15a85cb62654c774d48b3dc22e2a69c4e5e1132f1351132f3a90e5e93c8b8da9c89a3e0db1b9a92747c9883faa4958a9154fc6e7709)
(br 99
(k 7 13 0x95a5ea507b52a2cc313b4bd2a49c4aced1384897c4d86b70b14a8b32c5162c4fa61ba44b52f699de85844d6cb8ab73b4bc08f44b4e2603ca6e731f1132d4bddf413e91f29f1325a8fbbc88c9c2248997e759cc2c44cb5ab6939d4bd6995b535df2f4591323e93cee1225b131ee899df2f4ad86ad)
(br 93
(k 7 11 0x5497d4f27c9a83e92a9f69ba41fe96132955b899099aba7c9d8992c4be4dcfd9612d34eae9f12d9a96e0fa53a55a74f1222c4bda288b29c994a8a5264a730cff3f74c8c255322954552ca59ee99888298fea51624d5164fd15515329574c7c4d6568e825d2a9b919231234dd0dd30f11177848b2c9aa56122a58627ed3095368fe87cd43dbbd4e1960db3d4ad0c17e4acfe3a1fc959dbbd331b)
(br 105
(k 7 11 0x9f2ccb712e3c913b4ab414a3a9127f25c1d52f4f569f414a4aba5665049cd3c889133a682752f493a4628b4f89d3417a3aa6e8b2f56a2c4ec9d87591a556e44ca689544ceb230973a88aa54f73fced5b090ab94f47c8dd23a491a5e4f636955b86d136791163f8f73a4db4d12346dd25049cd3e26631398d8f744e561df133a64626c7f152458db45979d55aa7)
(br 75
(k 7 11 0x30c9991a16b7246cb0a722c9933e461669933e16e904cace16458b732e132728613646acdd21274ae26ad65c3c95874cad666195b24f3b5b8a72b495a1e8887f9daa596f70e95696213b84ab5962c4952656e1364ad7cef046d351e56ac54e1526d1527f16254c3d871b)
(br 141
(k 7 10 0x4445fd342556e22b3d4c57e9906d2629116e5f9fe761c66b0926a4d44bd0e5fd34f60ea952965e692872c487cf6461347b97e752173d9889fc8d2f8aa9c2fcda14e872fcfe2b4990992f8ad3693d3da1e1ec3)
(k 7 10 0x13553646cb1322c488afd162dc458bf3fb2e1327056a9cc39781e5326194d8489953517230551e54e618bd2654d45cbd970f1270f64c9873b5b83da9c45a1ec397a2253497a6a4be9a7b21f310c397c5596f7))))))))
(br 94
(br 138
(k 7 11 0x56a6247a9c4c4f27b90b9fa6423495a8a7e4a5eeb512a29cb34c90b48cc716a91a172b47b042d64e1325391ef791843d27459a713054a3e5623e4ef7658a529c56a2c4ace23aa3c9960d349d93622ca705d87a6e7e28ca716e519ac7b9a651b2c89a4e6998a8b1325387f22d6a9ba98548d356b1ca795cbc2556a5397e2a4bb2529f12f54a9e5624685a9c4a94e4d93b534c147ad6931b)
(br 128
(k 7 11 0x5ac9c6584dcfe5e27ecb5d8cb2b5a621c2d6869560c8c5b8c1658b531ca397bdc24e956092949d470b12365a5e23d1d60c4c5189abdca3659234c4518a7438a750d2b35608cb0c19aa9c4c66aa318e5aa6e5f0f)
(br 137
(k 5 7 0x5fa8cd314f2b1a6ef1167b8cb2dda7231a663863b4ddf1d)
(br 135
(k 7 11 0x77a65664f54ec108f22d524f93553b2c29e362cc4ad1b9aa9d828718e26d963044daa54f2f13e4d862a2cb5a489b27d965450b53ba44bd0ba488b32c45a9e6aa312f4d89512abb2cc749969f262748faa727a12a3eaedd29b9f89ca8c4a93153d4ec19a91b32ddf1d)
(k 6 9 0x519d31f17e51a722d5d32713228d4e14ee928d6b1b1663a49fc6d4e236955a93d6984ab058e14f3551c74699460b35aa8e8615b4b2fc38966a39ca3626c4fcf64fd663ead5d329)))))
(br 119
(br 137
(br 96
(k 7 12 0x8f539b44c8b54794e0ea8f18e5bc7d2b3d0a73691154863ac434e22a92aa18c5b1cc6d204a9bca9e7a7d127a089723e72236a730c1f54ed307553516c788833b0c4792e539f463c7e4aad17e0fa7521d8e6182fd16619d55230cbf12f4587547b1d4a12a36a3c30a7a2af4bbc94b449f54f2d)
(k 7 10 0x117332dc27b09a6c6c8dc442b4994580da8ba6a3d4e5bad4265725382966646cda9f0893ea9d5ad30a6a5a9b5b88f5689da9a2574d88a3c4d94d29a3ea5b2f45ab54ac72364c8f64ad3306d94a3aa6c6d1e2228f0a618d1ead638a90a726622b90638d8a2c8d16255361f437292889b4f6ad6984b6af3b06916a959dc6d6e97))
(br 135
(br 88
(k 6 10 0x8b29ab330d1b0972cd2316b4d9287508d63a1c54d36228f29a11b2553512cb12e11e7d538bb22c4594e7d21d2a214539527da6b0449caecae2212a97196246a0a1d4d45b064aad)
(k 7 10 0x27c5d8c15983051eb561a645d96a9b11e53a7a29c8f0b3888a9659833daf95d1825d8ac9f4b0c45533d4c9e49a9254443db067a4f63a29c88982b319660aecc62bb11494c128aa0ab4659525387d29d833d3a9114745dc945a9762ed11598a717d833d4ca5408dc8e7b115485494b59c444469695ab58e30cb313d3ea9c1174b88ab58287))
(br 133
(k 7 10 0x33d82254b15b8a92d45a8fa9565a5c306124c44aa5c4ab04995b88b3057e0399f5833d4c54e13623c9b25d9653cf450d3d4ac756b1b0958491d5a87b4e55a0fa9723cb31ec8b608cf08d5895a8b27a94c2622c7)
(br 136
(k 7 11 0x10922cd32ec21d822549b21ed34b13d5395a29c528951f582bb08b23d4a11e8b56952c7a5cac2b453a5f450ad2a53623c9e9f54f4b69c8c22d8e2b4a94d8991169506745a1d6618ead978ad99e97116c7588cb15a0faa9ada2d7f271765f94d4f49c8c117748d527d9ed75320adae8da8f162183579e9f54e4d45f87f1b66f4d1574b8549f49560cf6131b)
(k 7 12 0x952d465ccc6595ad31972b0ad2ccbf929972713699a4e63cbc5884a89547ced6618eb104a9ed8ebf56858b1c4a962b3099294f645afd822d4ad152bf2c596276970873dab539176a58aed2c255673d9dc944a90e0d331cbb4acf459ab676c18f8162309f6bb252bb311622a57f4d03faa6622555d4b83eaa4b4ab29560cf4589a65d84f54e589f583351522fcf62c4954b8a6afcda534d312a9756ca63709)))))
(br 99
(br 133
(k 7 10 0x94c2425652b526294a5a849295aab404daea95462ba57612a313e47916bf10952c4d5b39047a944791652ab4529627da088f17e549627d1394b91ead08f9391fa1a561244c9ea2a8ea556ac119e33c4ad75164f494a6a8d0b394ab61311)
(br 137
(k 7 12 0x54a8c439262b5465b0a55185692b153056e6b12f568ad28e4e8b16a5b82d63eb716ae923e748b597ab62a15b2f52a6c5b9822dcc125e4b52fb3ab4b210f4bd3669ab4c129e97adcd6445290a52b5a68b25e9b24b3b479152d42d62a8d252969824ee2aad74d244bd5a2d49f25aad748ad30cb5478e92b48f9380c2458fa8f60a944b8534f93b0eaa51f51ead6984b93ead23d532b)
(br 135
(k 7 12 0xb3116524f6ad1664795a630b54a81868f36a945251eb5a68a53e8a312e51d0d5a7124a14943ab65e1671d748b8c942b4b3929850915a59a2c4ae9a43b0e228d0fa23e5e15ac388aa48484ac755a54c2e4b525686adcf44ad2e4a08d2b51661d2c30d1a54cf454d16958884695a8b1f498ad5d230c2563ab511a3edc44d64a1745aba6b74d33e5e9b)
(k 7 10 0x23da6c13a52b15a5bcbc1a6ad2d5d2294a9186ad97c543d8bf458c30ada5c565f1113b5a9d215a60d0c2b456cfe872914627a952356e0a93e92b5d609394955b3b84860abb4b08d2b446cd456d764a6113627a9ba9c241fc9b4a91d528b34685450f5315d4d944bf56a2e231f))))
(br 89
(br 135
(br 154
(k 6 8 0x9b08b29d523dcf625495a5d0b1108514b92a350e52d0b67a8c23a6323a874a84050ea920223d4e4a98cfac1)
(k 7 10 0x8ed0ca6845cf51d85b04989438eba41773d254ad15b2563ae94dc943a4c11d30b93822ca6ad62ae929ac1918a90f22a5ee6088733d17230c1378cf53517278889529a5d15fa5ab4749468d92d249282147d60d3552628c112ead3168227ac10be22e2ae98587922c2b47d85b04a68ada48c30fb5d9eaa6232b))
(br 133
(k 7 11 0x4ab04e91d216ae99fa2c4456253dd22124cadc214ad1f6ae5ab042662a8e945254a714e4aad652e99fa5c6083ec4429cfac19e88f4a82559e8b12b4aa64474da46a9dd2d3067d5e529da3e4a48092acf096a54ada096a67d264ea3)
(k 7 10 0x14b4cd2716e60cfc5bbdc60a4a24e95d344596a18749918992d656e97bc54305359387b92a42adc404fa4ab045b8b716eb1928f7a1cfe462dc4c8ad94d0c4d92e5dc963f09252a495b08f2fd174993845bdc4d90ed30ad69a7c5da4f4f33e46116f70cf45977338f854a4e8b24e970993063ebb19e47a7a74b4e5711)))
(br 84
(br 149
(br 136
(k 6 10 0x13d4bb2caea7abb1ae6594d0f6478b165d74fa1e49521d5a8b133948cb12a43aee7a990ad478ad2c5ae2c4713ea9c978fe15a3e98a872c61ec3)
(k 7 10 0x23e9a968a78788d4be2b1b1013e90f5d9860db3535c4b6268589ecd61e7d53b0444c9f6991b2268792f8ad2d4e44c4be2b0f61ab411e5a8ad948a711eb597bde2a0fe47a54b185891cb447a5f1522a2b53d4bca44bd4e4b8d34f89912e7d2d51f4d89860cf49ec8caea2a9ecbc8a9ee58d34429820faf7a6cd61ecb))
(br 159
(k 7 11 0x6b85aa474d16e32cc56194f2f7bc54286b72861f69acb938712b63e12ac112a535eead1273e84a9fe86cb918952c4a68a6ca55abf07f1b4b594cf63709060a9c244992d63eb72ce29c7f3eb2d2a2dccb14ec1588264ff1b22d7f0b12f4c83ea9d824bd5a247094d491a5f150539d49997cc5970f)
(k 7 9 0x32cfa46d4f0b131116618f73ed359613d65897a373d539f5830f21e53666ae8d72354e087368a746c6d860cb7ba5c9782dc6d7e57c93d35297b9ec23ca717653a1d6210fb89667ac13ec449188521e918f73ed35960da3e87da6c9c3dcda21c752c4fb236090b11a3ec9e2214659c9f5fd345f9627d0a728cb1a6a342ae87a16621ec4f9b69a13b21d7e7d60cf63709)))
(br 79
(k 7 11 0xe935c4698acb2c42671362a166bab474a36b51d246c87b2d1a21ee91d31162aec1b5011d3115d9130c23dd1635d453c8dc28b0b749ee1453eb2c88a9a8b899b49d9ae7f56b4c3148d659622346d5b87490b4252ab769832e468dc2427a749f46d8d9ef1113d3e8b113d3ea55970f5d89523aa510933d2a47d0f42c5fc6d4a6d1095da354735)
(k 7 12 0xb510b43d8222d620fa8eb056a970734791608bb3a5d5a1bccf1fc9da5242d9e9721e94a3a8aa3d6acb0abc2d156084043a69f1342cde9756b4c43d0b202d36083dd1b318a267ad443cc63fa16c113d33d82d347892a229ac3daea70c18087f0fa4cc7e2207d92d04a1c4460cd61ebb))))))))
(br 133
(br 99
(br 136
(br 94
(k 6 9 0x12a56b045192acf25e5fbad1508f87895978759c49ea563f5d11e2a49b9e915305465f88fb0427e6f1513ecf4abec3ec8f8a83ca559e1d49521a899e582a7)
(br 103
(k 5 7 0x2c4978c11de8f28e3a4be1aa51378ea4e43487d75162cd0d539370a233c7df695)
(k 7 11 0x12714e93d2c93afc86cbc9b91313d84bae3e4264e6325e254ad9389ea54899153ae7a8d1278aab6120a54ac7df622a9f3bc4355d52a2a2b5d72f61cec1d71f14f2f4a839a5497c54eb9e8a744d153ad1a116a586895845d765f39292a292f47ebac112f49d16eb25f15569d42ae8fa55d62cc8fa5411eeb2ceaeef29cfb14b77a5ec3468479b477acc9397e97c555b29)))
(br 96
(br 151
(k 7 11 0x86a6c86a3c1fd364550d47b0c5261aa708f5688f528a50e6aeab51615a52a2c933e85754a44d5a8f61893ab444e5a1cd5a8f25a1ce7a7d539d456886a548f528b12ba86a94fa2269b22a89a3d6a1378aa6c8aa268f61cec2548f52847a94fa2956a4b43d88f22d4b0d53b3c0fa3dab4aea95161263d9010d73d3e83dcf52a9b5a815e621f54b86a832744d4ebd)
(br 156
(k 7 10 0x2944d91ead0cf8ea9c2d45aaf53653cf48fa5a8e87d99e44c76961f44754ecf11d53af67a952127da3e43c4b52a56c7cea43c8f29d7a11653a544a91ea567a8c0fa514a94624e7d5391d49c1d54e7d568498f73b1264798c7552afc5689fcb51d47e7614e2b96f2d3a845c7c8ea3d7b13)
(k 7 12 0x25c8f27aaca1a7b0b12951e53946cf0fb4a9494f53513d525f70d4785aa7a8f434868a79e9f59f2719e5a83acf6131f0755693616289a951e1d45d0ea734a83da6c3da5c588c68f162cf3e81ed1e7511e3e86386d7c3e87d86b3d4e25c8f61cb422a86962511d4bd08b52946cf95a5a2ba7dd649b98caecec479464f52abd146478fb1f536574fb5052acf8e89333c2c59e8b067a563ab50759ec263f43)))
(br 91
(k 7 10 0x7797a2d59f1d1364a95a15b0930dde2b42449b4aad458b0e7f292764d856d649fcf6131f19e44d5a3ac9eacc89a0aad8484ac7c4ab3df6226ad61847c1423dd64b9131327e33e3e9493f4a51f3393d3ae12955ace44a95a28cea08f434f61a4d69508f39ab44362a4f44aab65221a7b8284891aeb1ed7a9b5a8890894688956ca44497227c8f56c55872f)
(br 86
(br 151
(br 97
(k 5 9 0xc28f4c44693b0f235ca53e1cc9496d4e8925a86a525250d82a94eb0b93588b23cbb15)
(br 83
(k 6 9 0x7d25a2c734c43e86f39a240d4ea22c9f5ec541b4de4d8793986d0239e57a1860a5745a941cd1e49e6225b5f2fe1a2fcfa7b)
(k 7 13 0x12d455313ac75a2b712f4528f64793744d290c280af53e08e3f9dea53ac75a2b7111e75a4e7b112369634f89fd8cf65246d52ca43c8a5454eb3086d0f2a53acae49ceb3daf5160a55196c1ec891466d3986d52ca444c39bbd1e455473b37d043987d3d91620a7b4d87b4c489973153ad3eb5)))
(br 156
(k 7 13 0x8b10d31916a70eb1fa6c8f11d4ad1f3ec9a1d71f3a85992c9fbee524a44dc7c599be9695094ade6f938bd87a3ea305398d3b0fabd8e87d3acb98f852a8cb318c3e90d7d93fa0a127b938a524eb32873f94afcad91f27c8f7589f25c4f9365399c4aa3e7f1314a9890d9f9314ac4767e4ae1e7b5a92921f2b84886a6c8b1de9fa3d8705)
(k 6 8 0x10f8acad312623c8c39f9519d85197e4aa2d7b1d212172eb17eefa08b161cb426c5fc24fb30e7e4248b1cc58b0ddf29)))
(k 6 9 0x12e1ec6f5999e9516624efb2bb095f893a2d0967a9443d4a6794ebd075529312952933c26d9e8aa62bd14a4dd75164541ed7b3133d4f2f)))))
(br 119
(br 75
(br 141
(k 7 11 0x264b92d4ab9220d6914caccb729c5a894d5c915996e538b5122b30913acea246525aadc0733e9d582a79ea54ab9220bb3d21a8ead56e4f486cd52953ac4b187509ea15229908ea152329a787b1324f612919d8b72124ca442666e266be0fb3da79edd6bf)
(br 136
(k 6 7 0x48c2871d55ac45de568f94f91cf4bf0bf3e8b7272bf4c8a0d0c1ee534f45859d3c2ae7b4316212b5d9ec7e12eb)
(br 101
(k 6 10 0x2d43ea1207307337ce59f1d5aa5494afc16b4316b3f8e94115b0994c0c177559e67a1e43e95a55e7b098285acf505918ad20ab52ae3b0f)
(k 7 10 0x1ecb30da86c14bf2e475858a35664a4b95fd0c2b6524c96a2641ce53092d60647446c252d7589e8b956a642e4959684a52b3f9e8eb2e55b0920a8991d09b4acfe7ab59cadc16d4e4f56aa18b55b8b5678b5818ad4f61e1f49eaaccf0ab9e89b67c7c5b83dc4d4e67cb6aec1))))
(br 96
(k 7 11 0x61a1e5f867a6cbf9b95c1528b262995f96643c87d5d1e264bd4d99c4d85d4c841a545e90d5aa6e0625a9509acf4994296a5ea6c4a84acf4da96a3dd6b71311f4ea67a062929ec452b8790d21b390995fcc45ecd40734a9d43ca64fa0e6955ecf426c95abcb636a7)
(br 90
(k 7 11 0xcf3ac3399f3f0b323e0a2cd134145999e7297889a252320b2f53ab44fe3a27226d054e67f2304a9ac8f9cc75d6b713f8e89fc753148e1ecb09b23d962243588f4abac3592a9913d4d8eb358eb4aaf56e4e53d2c54f1b)
(k 7 12 0xbf17e3b8b12cccf1109b5e956598675fa6426cb323cbf4c92d2048997e6d25296a5612b713e3ad7e1fc65b0c75afe6e27c8d9ecb313184b2cc3338253092fcc375c444261ecb3b898c0d1115a1ccda17a7326c952fcb13d9671b5393d0e6a70e699056ca5314b6130308d6184a91b2984bad6ea9))))
(br 103
(br 94
(k 7 11 0x17e992dc1cd2a2556e2dca765ad44bd3208f9792a995bb4c2556e4bd272dd360fa8b0ce49cfb43d1639a5422e4e87ba54ec11014d8e94e5d627220c7197cc4812ce3169e8894f74a73419390d47d292cc8fadc95cdc8091540a62116bf12ab3a7c9d3211ec10953499d6a116bf131263619399d4ea3)
(br 134
(k 7 13 0x12a5296ac10a76596e29d8303051562e9039936a74a95752b04b70e627a39a558223a39a5596b59fa5c9784196a6725aa70ce5ac7eaea31d2518a5608955b8748631cd2ac108b7496e29495609472f53b4c32ce94b84a9b582235462dc45ba42cdd2d30e92fcb15394a28ab1116585a6a74ab0423469a54ce2957ea3a789eb0419d47391464a8a745cbd6b27)
(k 7 14 0x3054e8b05520c435a88ead4a5609d21f4a52d4a7879110facb3a64e971560fac153b4c699825a94ea30e9172cb4b957519a61f475ba45cb2c889d2d326ea39aa7c4441b54e93ba5a643c4b4e940c9d46b305f92a62a5ca710929e5b2725a53cbd4604aad6871d17f271095196b1f16b2f5b93f1cd4f17f2710993a8cb1a529393f8ead5961f45194f2d14e29cda59c28d2e5bc7c5a96f434ac758303)))
(br 95
(br 75
(k 7 13 0x10a2556e6095a458ad4c8953e98607d30e7b1b15a1d5293eb2d533f1864aa5a186852563a4e4cb27a6184fc24993d94f1b061cfc61c6d3ee93688887b65aa48887b658eb74a7cfb3507d4c4ada7875ce65232d438785cd0c3ea3a309465cd3c51a8674bae3e2131b18c84ade4f030b79f88b4aa2651c3dd7c8a8c6af8b74cd3e4f0d)
(br 81
(k 7 11 0x46c8a91629e3622dd6bd16e53c34538be5298275c0c529d6236b33056f1f13284898af54f0f25a4f88da9453ab42730975cb6063ac75a06792071b29c2fa2a75a2d7b370be759829685295b29265664248dc74609562ccde52ab6061153a8a54cd3c60bee1a0be3dcbc4565f412622de9e99262a713574bed7b27)
(br 96
(k 6 10 0x539b40ff27659f4479f63e94e4c9173f1d65b83ea4c2f8fa99063264be3ea564eb31160fa36a2c144634a8fb29d4a4f4a51f5327f93c34418995389394e5b9b44bd4e5b498879d72729d1703)
(k 7 13 0xb75245bc0c4596e0ce9f2dd32bd0ad97a0604593261cded26707f4c986b712f988c39fa9e3629c3d9fc3da2c538a72656f1b17a86c443e8319fc7b5382b67e7f84b2e4e2644c4facb4442143394e998da224fc7d65cf44bd1b4c8a4a9622bd2622927b93ab61e13ebd46c618fa5ec449ba4ead15a5ea1261addd6a9))))
(br 91
(br 143
(k 7 11 0x11b166c1132971314f8abbed66a313e14f51ae5663ed2ad30fe305463eda6bd03f9464ab0532136c15ac344b85c8914aa5c3f8ad4baa6121fcd315259a5d3227a951fc828952b552975acfc569294a84897274a5cd328c5192ac14c860ac4428da46a8c4149a4167e1a637acc56a5e52958488312a74c9c5e81be52974aa6d6b03)
(br 151
(br 129
(k 6 11 0x911d6a33040fe51cc4518feeb3057aae84ab061a9910d6981b57aa398982a72528682ac9c1b4bd51c6e6217b2975844c3582b5)
(k 7 11 0x4ca8c3ecda469d629656a0a8f2ba56a64c311a265059e9294155ab59faa44fd6a41499304911324fa0ab58d92d46c8dcc42d5564cc544a956c1518fb27e5589582a9da70d1d616b314544d92ac13ac9e0ceb50911326d2d64e8aa8c2556aeb3b85187326d6b1b16aeb34d3e2a4c10fed3182a714b3994b3f89575ad67ebd))
(k 7 10 0x5a9f6a3182e9161468ab264952a61a54c305d27f5e84caf45ed54234ad54ca5674f11a3ed4f4a8d316ac15e8853a4a7a542f54e7dd25660e6c134cb53ec608a969d3e1a8f1395e90d09759a1b3909153a12272a4c348f5ac6d2a14e5ac6d6225ca70b34ba6494a1a2629b5ead5d33f)))
(br 135
(br 83
(k 7 11 0x6d234398bead182fb196609f49f0976591d608a3989d30320a4c8958889386d23662b574846a654623a95162255359e9f582b312a51a5e8288dacc8f2d67a2651a13288d7465a221d582304304ae794ccf465933053e9150752665e51cc50556aa48da2229e0fa8f23662e95a9460af4f1114be93276089944498a8c4f6624f4fa29e7d2cd2a4c546c19a898ad4c1262a3262518389033160ba536bd)
(br 75
(k 7 12 0xad2d432d119e9095055a4f4faab0c3889d22e4ad20ac365855c44628793e97261b2e6a9f222618b542495a8c6182acdb354ae120f627cd4444f284cacfb3d13d3e90995c1596a913156a3a3a5050f274c9c5193150e0b1d65c0c3a56a618c118256ac4608c15aa12951155aba4c6162c34245892a8f222ad15a2147d9eb0495a3ae95587d1726b28c4fcbe5cba53213d48c6cae93209b3d5aba60ab3)
(k 6 9 0x3aca314711146e932c17a794c96a32e124bc56ce447d673d09951cd44c9015aaf4cf570675992f27212ab39ec6c2ce7a98ba56a444ad32d53470989e5464d882aa58737)))
(k 0 0 0x0)))))))
(br 145
(br 119
(br 135
(br 96
(k 7 14 0x13d2b4b1019d374b0f658c6c3ca2d0eb309eac6361314354a3e97a1f50e431ef350fa9b15a1f61ab13da9c1dc4da9c4dcf4f222c9712f25899ee22c7d0ad1f4f6a743886ad4ad03cd051e23d4e7d58aac19d1e1ee7b23d4e1527d21a88ab50ec3)
(k 7 11 0x4baac4bacc2347d54a9c4398612e79558c319c790fa8b53a3c439566186729c4a84da9e0a979c88711ea70c29792ab44b830ca79eaa455a5cf223c6294d5888f9eaa428647d9d5697458ab29ca5b0def1116a27d2e5343e9333d09948a5d0e53c4a9629b27a8753c6c5886199d27099494f2459dd521fc4799c45956775a87b0f29f2ad2ecb))
(br 136
(br 117
(k 7 10 0x2b45bd2c58952608b10b14db059e2a4ad69893b04b3a4a59e7ad3559f42b44daf5a6609131574f93a3632c5c97acf07969aac60ade969917225d5a2a459cf2ad10eb1658b16783ed1d3949d568b2961527d2940da8f43ab582c3)
(br 105
(k 7 9 0xbd49d4b113add142ae4e2ae962b443c368a2aca911ea525e7bab6ba8b1520faa907da3acc97a26ada2c948d9139387f17acf16687a58a5d1c82a5c8da9627abd2965e870fef7aea648d87f1566da590d11e6d2349ca827d0fa3f94b36ab6d22b623e7a7d07986ab68aa7)
(k 7 10 0xa714e794b91328ab115653562a9458a6a2c256827f0b30faaba794f4560c9c4892e14f45a1c48a5d66304972456e4f54f1b097558ab4586b1825b2442a443b04da48acc89a4eab4c8244fb39524574fb3d0fb455389929411b3d3faa586f7)))
(br 134
(br 141
(k 6 9 0x19669a1c65843a7a7d69a5cac8bd9e95952d4f0e24c9833d4a8ad305621fcd325ea59621f67ac143a9c6092e4894e254b10e226cce39cf56ab7)
(k 7 11 0xf6a732c26c7b53997270ad2dccb9fad45a86721d2716aa75692724eb565a2c2d56e49d3f65a5c099a3b0ca733c504b1678f6979f89721c439634d087618870b16790e8b53cbe660feab1622ae5ea70b1a68a733e5f3303ea2cab58ad64ec10ab538a506152a2c5590e11287a68ab979f41f50e2968728aab97a9d822b456a2c27d5225c9f56ccd96d3))
(br 137
(k 7 10 0x12734c8ebac939d6698a72821f54e971564f92e53b4e72ad0a29ed2e25dd6145a3a3c53ab5a72507d4b87d2b5a607d43aadd608775aacc3061d2d1ea796b044c91d5a84aad536304912d5ee23c1ac8f9fa64359820ce4d9acc524a5363a8f9fad5d6b7)
(br 130
(k 7 12 0x29c6194ead097aa58615a9b5399626453ab4cb45ccc1ed4e678b55b84f99e538f72510e4f8ad3db2e669713225a9730d5a22c770ee23cceb51724b55a24d6a97658a2ad426c30e4a4963a9ea3d6b3f4b56eeb0a712d61aa4b55689129cc30be61ad56ef713ba394b558a5aac5c95653cbd3206775a7cf71339ca4a970a2ddd4f3e936a7568999d69f0a9759dc5c956871525c93356a5d96d3)
(k 7 11 0xcb1b47f49cf73ac65ccc4bd1632d2f938b12542deb32f9f8b77bad45991e3dd5a65b4c4b89e8f6871ee2f50ec125d661724aa5c4aa7c1f5524cd66876984aa656e2c456b4c536661ecfe4f54d36aa44f4da27a7d4db054e27c3197aa712f254bd8e82f4d6739eadd6b1b))))))
(br 134
(br 135
(br 96
(br 103
(k 5 6 0xa5162972ac32c1f5968b93a9c5297a4a84aac41627d65a9d169b)
(k 7 11 0x12a8714a3eaec1f45696a9b3db2c5a94a4f4faab0fac312646d2a6185a9345496a7113d3e96a4ca5536d712a1f562294951125891b9e9f50e424b112f3c962ab13d2c4facb14da3a5e43a2e4e1023eac4408fae91024ca542c53d1e4fa49d7c5253d8da1c5e843af49e4c4ee45cbd3621c4c90e9509b43af44be7a2c27d58cd41f50e58d3552a7))
(br 101
(k 6 9 0x6718a58a2c424eebb33c1628b9384aa6d7646c8b136849ec89a7c44d27a6ac482962c354a9c829d2156953a64e29c3dad54118aa0c262615b3f33cab4d88d08ba6aa454c158697)
(k 7 10 0x29c35d2ab50976196a30cd7388d74a85dcd443962a95385da5459a5cd71264f82686d9eaa50e4aa9d331b0956b92753861b5c3ca4e11a758da9d5224eab14f1b4bab45388da9c67a2d6226c950f22663645a3566558a0d0d7615f4d88b93a9c46d3655b5c4da7d6ae9)))
(br 103
(k 5 8 0xb732c0a745a6e6693b042558226c4dccdd2971d26096ed3)
(k 7 12 0x5492227d6a234956982c6362558211b4aa45a6a712a58a27090e6063a6ac636b508da1260a54fefb9389914326d2a0fe95608aca82e95aa12bb12ad38fadc444e9304fe29c9b2dc7f136619662c4955b8c51fd3eb516e4bd0e2dd1e30cfe314b10db351fd3ea98d84dba4a7854b0e7e133354fc6d2e0c14a9f44ac2416d2a0b659d3d0e4fa9da6d7)))
(br 94
(br 123
(br 91
(k 6 8 0x16c1fd5244d826b05f4fd1ebb039a3d8227e8f5da9c4555221d764554948bec3d85f3f94e0f62d9773f0f641515a4a451eb5)
(k 7 12 0x314a90609ed528f08b1d2b53d85aa924d1a6a1a549ac0449d6a9347846a64d32024ab050eb318a2a63e3065e2b4809f4b53f8d325f494d51eab0e9088d265e4787b2acfec1938c19a89a9ecfb2229a93597a3d52a713522274b157613553c6cad27a11efb29e93115483fa66ad0e22f88ba4c45a69f))
(k 7 12 0x65aa4b51d28d83cba43cb2ceebb060a1d522d4a4b064e12f60cf53113d4c56a4c582e94d91b2ec4a89b9794f25f012ae8da5f3143b066aa70b5938a92ec11d75cbe0226c953ae0ab59f854cbca73ec97ad6361d71314ea911f43a263ae5e991d621cfe956089f93e47cbd1f69adc6596e49c8794ecb2dd6a21e93a9475adc49e1ea7222808a787a6d824144fc45a6cf))
(br 89
(br 135
(br 96
(k 6 8 0xfa53d3c3d853ac5572726ca1831a54afa6c993db5c26c7f6b87d4b94ec320226b013e847a831d4a826d8645d255a87)
(br 86
(k 6 7 0x3dc338fe524951fd36d707f3d98643895a36876baa44f89f2c48d958d72369f21c7b9163caae9297)
(k 7 10 0x13f1e49526d350fa21c7946aa49a858a5d362c4589f5524249a90e7946a3c27a974698a5487b2145499c3d91e8b0855498a23c5d9ed1af7a4c444154d92a3a25ca70f6d79e882a9a2a67a46a3c4596a61a7a85a48a725c3148d25576871ae21ca72a52a991ae4ba166b1b2925893e8e92a6291b22d2b4fd1a26cc55d83d93e6d0fe629321ae7b27d0a36882a16933d1323dd1b31a356ae9)))
(br 123
(k 7 13 0x29cb530cfb0b7468f6182749ed0546d6a2150510a5691b1b619f74926250e0a0fac18089c98274a54a710e5351d60c065607e43c541f6b727aa94a95a21d1b11416928f042c6c74a0a88b14d32de9246e6a9f21288860a6a952e50e255af1f0c32dc2169a4c89961b045a9f612f4961ba62a50c995344ca9ac106ba5ade121093dd0cc321261ade0b3f)
(k 6 11 0xa7424fb21269c7c2dda6cf13f4b92525488a4b056982154f69a6a9f15d4a94d58846d351d0955389f3e96a4ccf6022d4d382cfe36d7)))
(br 84
(br 159
(br 91
(k 6 10 0x244a730c8aa26b51ee6188f9af5329d2b2d226254f784846cc34be7a995360a6d14e6187ba649ead60230c99496262652d1af4d84a343dc92cbce63dc7b96982d0d1f2f9ae286f735d86ad)
(k 7 11 0x9295a5343e9dd9614d8989f30e7acb4b89e9b48d0bead02c6274d92a6a2649ab2cc19e9f54f0f0c3568568faa730d82f710f3ed0929d8224b0f4255a080cf6368f264ad4f8c12b47bc244f47d6094d5693d4cc3d86d7))
(k 7 11 0x11f5b861c6c53986b77bc140eb5b982950c175ac5ae50c1f4fec17bc242adee11b099294314e62d34618c36b96753cf6360fb054f43ea9c4f4fa4248b62a7d9630ca712f538f7808a75889735ca79e9f5830f04253eeb6b8a715d9ec444b8ad53a2c0b13bb2d112b6bb09058a9e9a29e7ac18794d4f51514ead1093691526b093f94d87b05ef2b))
(br 79
(k 7 10 0x1965ac3c30ccb4b96aeb21e47996bb0569d265a5e1e16ae97b84b5eee932d76c511f35c74bdd563dd76030c150925f1575b5c1aea7424fef756b4c748629730f658424daf75b88f9ae3a5eeab11a1af094aadda604aadd0136bdc4a8952364a236954c88d1622c2799e9f4c565c3d7735)
(k 6 9 0xb1234cb0e2ab1353ea9c4d5d25583eb054ef716a60887a5d56d7087182d787846ad44bac5d6cf047a9c23dd297aadee22a2b612ab6b99ed3)))))))
(br 136
(br 119
(br 117
(br 97
(k 4 4 0x87a3c943b90e294a5ab58f2b)
(br 151
(k 7 9 0x5ba3452af4468d31855b2518227d52136c1678ad2a419d5a9f69895244a91529f5f87f0ef5729f27559f43685fa7cb75e9522fcab2dcbd6086711f2721da6991525699e2c4ad638a913ead698ae9527d141438f6ad5f96749d568b)
(br 91
(k 5 6 0x9511e8d84ca4a3c949d93915a4693d4acee131b)
(br 103
(k 5 7 0xa52c42ae7a17a9b2ae964247d58c7c4a8a55f96327)
(k 7 11 0x162cb0de2c495ab612c724a8dafca58bd52444c964e8dacc1331b4ba4e24ea9659a61bc478b18fc258e32c58966c7a3a4c55e56425572cf1f10e2fd3d4bc6e761ec1f5766999d2b09eb4eae34ccf1f0b32ee4b0fa3a7c21c4495a4a9661127721cfb479282127da3ca4254a9a3c962613284a5d3b05d916953b9093048b43d1e3e17b4115a304de34cc13e9322b51d45d1c928d34c892a9e7b3ed4e4eab)))))
(br 103
(k 6 10 0x1564be76a584249913e7dabaac3ea9e56d3052d2d1622c5292ab106d47a9e56c70fa5e8558c19dd054b4a834c91ada9c435a6ab9785394ac15f886a5c21a8ba1b1d6327)
(br 96
(br 97
(k 5 7 0xc715a14f3d152873ec3c0fa997bcbc3e88787847a9443ab58f2b)
(br 91
(k 5 7 0x4aa1a264da176995ec7c5393263cbc9e90a2657a264db1b)
(br 85
(k 7 10 0x7d15a51c44d4cfb0f10f0fb573b90e4b84cd4c4c87b3ecedef1f07d9e8a725d578985a68ed343d0e14f0f58cac2f682588d31963d9fea60fa6d28a21ca736b4c8ba3c9c2f444af30d3f92707f3ea1c1127d36a9da617a36a9c9928a2d8893695d1135b3f9f5ef2f)
(k 6 10 0x9518ead18ea507d549a493a367b9ec7b8ad63ac449cf76597e0bd3fc6c2af0d1f636adbdd4e1d53b2f58e32c8dafc52e8aa70ad45b1d0f2f))))
(br 89
(k 6 9 0x4f5430c32ae862ae972516e558c734c265eebba98f72de96212c709f4b98ed39dc7c0fa8f1ecd30f669d4d561b4c734c69c94568b1a6c26772709717e4aa64ae88725e7a4f4b1a6c26771b)
(br 75
(k 7 12 0x474515ef1347c58a272b22626aa6c2636b717649c93bdcf68d85594a1bd2b1d11b28af75b85ba54849ef4558a3437a4e49e122ad0569a361b4997bab41b55a0daad2a50e20a7bab4bf23aaeaed3e55d2708f2f27b8fa9ef7559f6d215686c752b1561ed7e2ad63272ae3689f3fc6e9a07b3e8cb6989fabcac58c9eb73b)
(br 82
(k 7 11 0x10f3e9ec849164bdeeab2567bb0c7b87b8f2a76182fe868fc3d1b21e94a3e8dbdcf6bb1273dcb4a1c849374ed2f7ba7c9387d23e5697a9cda18a9f1273dd568f11e86a9d221ec7bcec7b94e14f5dbbcbcfed30de1ee121ec699ee84ced2626c569268b13b939ee5e4a50f126224ad4594b47caca5cbd86c7)
(k 7 11 0x95c3c116b13dd565fc9c3f96f1b0fa1b4479f55246c46cfaf74c90f46cf746aec0da9fa3a362ae4ed328693a56c7053cae0a16c559b62643c4f9566d7b8a72269f06d95a4eab69830d6f132c4a712b61ab58e20a899ee7d07d7baac95b0c1b636b70f72b53e4ad2f49d5625f0d53b4eb689)))))))
(br 99
(br 103
(k 6 10 0x47a94b123a1368b4a85cb4c3053669c750d5282554634d3e172d352a2d7b1f0a731853af4e229453a543a54345af5370f23a9a93e5e8c12c54a1fcab8f62e6869b0ce9badd2afb)
(br 97
(k 7 10 0xe91515696e74a7c60cbc15a529fc74a7e6efb0ad4f852ca6260f6a527e662b4a93042e686a597bdc1c4a9a68710c19ea3a97a6c95936a942882a5e9b2a55a1494d52b589ef4d25e3d89b338b12ccada18ad54a1d1b0f)
(br 91
(k 6 9 0x1271d71311e748b31a7153063e304eb89c9475a4e2bea9a775d276ad22a8d8fc242968d4495a0e94fd4e2a608ad234a3aa69da54137370f74acf6a62b4a925423d2b5d9dc541d4bd4ab063efb)
(br 151
(k 7 10 0x47a1ad31af0f2ba22c539ee1af7056ceda615a8729ebd4589290e5ed4456aba5ea2e1e0ada18a52b4a7699535d7bc545750d5289e9d54e136a75e8a71d437cec23ca752936bd3d8a51bc569a62b5368b43b0421d5a09b5ea94b111e52536266d34fab4c22344991ea527cde294b114a34d3ebd2869394923c9f69ab516eb)
(br 79
(k 7 10 0xf6f71a65dc4c8fcac698f61a76b1ee8f1527b52bec3ec8b4263eeb0fb56899bdc56c3cf635c35c4d0f3ec22d462fcf71f528f71524f4e94dc3c4d8ad2fca94397b1f8a9d7530ad8495134ca89a6eb4543691a3ad5b098f8a6ccca688d2b62b097b87bccc7b88969da49b9ef4d2662b5a634def1504acf4e98fbadf73b)
(k 7 10 0x8f0a99ea543895247cf658ab412e8d5188d5888f50ceb11f3d8c62f4e2bf5298447a267b9bc4ccf7528ad11d69a96d22fe9a50c5295abf0f73d91aa98a85696254c7dd6fb24e14a46c7e4a152599b43de3e8d8488f2fc608b32a5d6182a52cd160eb549b48d84c7c2968623e8bb58b3152c1a5c3e8e93))))))
(br 134
(br 123
(br 151
(k 6 6 0xab27c458ee35d3ea31564f8ab30d5222c9d87bada7da6a527aa497a0f6a72dd2a1567f27aa4aa4eec1)
(br 147
(k 6 10 0x18259aa64c8990f67d51c2b5475355d3c1bc691523eac45f8faa6c74a69ed3b0911f4c129aa947d1c28cde3f8c15fd4d5733)
(k 7 11 0x9f449a7390559ac618552947d55a5c5f895224fec19a82cd22ab15a1227b3ea7da7331665f82ecdb354f8992444b94648d7c54cd56e1fcc50ff3518a5f93e608bf54ccd8603fb0d534d16e54b04a6a7e771b07d25c9528a9ec4c599835355859a656e2fc31a8abb2dc99a7e771f)))
(k 7 11 0x266314b709f3152e2fc9f54d1e36d70a935c4db3d1360860adc35c5eadd82fb518529825b99efb698b70d36ba94459ae5bb06372f16e2dd2f538a525c58b04608c14cade27271565b88d916505a6d75282771b6b96e95598899f4438fe2aa54162a541849aa48da5e9b4ab5c11351a365da652ab7608182a5162559369599a5c1c49599916a30fa52b4d9f1f))
(br 94
(br 103
(k 6 8 0xb7093cac93a6e8b8f86722c17c873f9e61ea310f11f2726d4a24e4dc3d4e1370f47d46c105cccc4f9472b8f89b2949f1364fcbdf6d3)
(br 91
(k 6 9 0x1464a922f73ac8d8f74bd827583ae9f2707f12abb60c7c8f98259bdea69918249c60cbdee304b38da9c9b85dc544ab063e3dc46891a791b4fbae5efb)
(br 123
(k 7 12 0x2cc468f73b282ab23699a7c54cbc14f1b4f83dcec8e93b49d1f3daac2aca745cbc2a4613d91e51a7d4a34cab598cb1965994e932ac55cbd83350c12a54e2a4a314e60cbd0e14653c542fd46a519653b04b3498609f4950ae1f4f68b266938fe9108f9ed4a29f2f29f2747e2a598a760a1d564a418ad33d86131546a502352abb8facc1a6fb9b8c59787daba71254b98fc553f53)
(k 7 9 0x25e9b14a468619a8a562a8c3e92f65aa455c4dcdea647c9ac6e8ebb1053a49aaad76549270f2ab24e1fca9439372f60a9c59956116ab939531d652cd4294eb979fc5288b46d22c5062cbcf655c9d461d622d572f12755927a988a89975d4c49dd68b979ec295158d9158782bcbc3e8e31f75a7d52bf))))
(br 149
(br 103
(k 6 9 0x6d28c7f05c9b47d87946c5156d311f69acc879d66086ba8ce21514b94675c764e2ccaea3a51b04fe95)
(br 107
(k 7 9 0x126a30b18795f4bcad47546ab0eba784b91a3fa563e87acc2b48aa9e5e4bc9eabb0f498b14bd5625f1b0c19ea5f0f61aa43ed4618a315869714a4baa6361055696697c6c9e9471f6991b28cd32c44b95224b2f69ab5d69f)
(k 6 11 0x95a08952a56218a3eaa5864bcfb1827d186b32a54e3ac21d47534bc54d3d5d8954bc97a24598b975cf4db351765198697abe8d10e1967d5d8c34bb1429ac58295d9788d1d67d9eaa53f0f)))
(br 154
(br 79
(br 54
(k 7 10 0xd74dc69cbc06b54cf4529533714a75cbdaf1b0d3598d36788309755976952e5d71f11f46d4647e0a33c2e63eeb0a72568f1b9e89ebae5f0f1465d91b26e8fcec35cc38dd6d2e3154a4cc5d92f1b0fb4ac7d6608357eb67da6e53c6e9af7)
(k 7 11 0x5599e3dd769519e3dd7669a946992f758978eb9ea6ed78d85587f8da5cbb19ed31526993d928bb4abae3e1a64b8b30f2979eccc529521d31b4b9fdee2949e94765bac758c38d8f665a5c51d1e4149bbdc75cf4f665aee1e7d1469984bd46d78d8a38f8b325c5293b4b966a37b8a518697146b3878d747c236632a661a1e7a97c3dd68d))
(br 89
(k 7 11 0x1531b0fa53e3a618b730e36f707d5f8b70faab7ba37270a73dd5227a9514e7d6082c4893ec94429831d5588d2368507b19cfa42a36a91ee29cfac16199f0f23610a4d1b47d5587d0c63fa557e46ceb1d69311669aadae28c7dc6cd35b895146d36781ed53548fb5ba55ef1f)
(k 7 12 0xfb8db5c8dadcc342bac4255624c871f6ab7b8fb24c9e9ee3ae5eab6b94f42423e5efb5b94e3dc53c3d2f619b4538bf0bf29d8275cbc5d94ef74383063e32e1e9392f49dd6bf21e2a245cbcb1759a6d724e8fa5ef75582fe36d7116305ae3153d4b8c15389ea5d970f0fe4f61e97bdd867d1ae538a735cf76189724e97bad6e8d)))
(k 7 10 0xd34f8a961bdc152c39d869a7cbfa389f2beb715227c42afe8ec37bc6c54d4733e660f661a145dcd74d97421c82b5ea6afa8ead087a3a364b0f0ab33d0a3a4f736893236b74693b21e5f9eeab2dd5b27)))))))
(br 130
(br 141
(br 91
(k 7 12 0x619b430cda9f25ebd18627d6a2ec912d4a3448c31329ac7d2f0d25e13253a8c97ad51216af726b1f4bc0c8498647455d2ead0bf35d32539b42867b568da8ead6062ec97244b4a7ab5868b521aa68994bc5fb0e7a6d2b55223ceb176a713697ad57b3f09f42922519294d4a730dee264b910a56c963eb3)
(br 97
(k 7 9 0x1a4bf15a52bdc5ab5c2d58a1ae74a942661ebb9aa7c57c990fe854b88527a4dad5ae2d5eeb315a628599b49e9f52e264ad5384f65e3aca59bcd50d1293e95a15d0b3f5f812d6921e3fcf4fa5345a5333d36cd4a4935b4c35eea9)
(k 7 13 0x2ccf713d54a9cbf12e40cb3438a92f5037b85fc0c69acdaf3b061529725e90f35cc61330f5d8539eceb0ad94a6b6917e658eb9acf552056aa4da48afc9ea6b0f35c599aeb56284b430bad5ad7698c50a39baa4316665abdc3152e518ad6996ad79da7c2d41ed16a36b84590ea95f8a515269a4c5a93f549ed4e2663f84494a8b62a8c4f49922ca33ad7e06d43cf67d2b54ea92a2315aeb534d3f2f)))
(br 143
(br 116
(k 6 10 0xab27c27ca55d92ebf15640c9922d462ac26e7e9f5a886aada6d70494f75324b3b9f8ad2d662c726209dd756b5da64b5a765acf6b59fadc3165616e958690d2f54627d0d698b92c4b708b5ea6d8ecf)
(br 146
(br 86
(k 5 8 0x27c204a9989ec18e9b4ed3e276c75bcfc4d8c7979565454b4fd6f031662de7e2dc63ceed2ef)
(k 7 10 0x12a42bbc10a5a9ed6f3f0ba28cb71e85d27d0a2ac639ec9f5aacc31d4613669bbcc7428ef5ab3c5b89b34c9fadd8e35c4d84da56a2a30b5a5a7eb7818a516e40ad44fd1e2d2a8cfd6e9577c742acbb7792f27d8e33d4640d3f19e9fa556f2d2c21deab27ed2156971aed313b51d3ebbae8459768799e43d3f350cf4b9a65d89f12eab33d6aef0aececf62c59e2bb3b4fb1d1e7d))
(k 6 9 0xf78496a931ae4baac3dcd359a7e0daef0ad949deb31233f848ef33c5acf68ecfd6ab7081a8ea228c991deb5988314d31375e9c516314b75aa8d9f2f)))
(br 135
(br 151
(k 7 12 0x2948697aa315623cab5a8d751d0c23d4616b5155986494c3759fc434bd5183daf4d714ea8a7d6a0b5adcfc794d45ad5b5a95b510f29aa0230cad2f6a2a533d8e9b0aea2d4633c67a7d6ac51131168f2a33f3d9495454a2a256c94bf7589ebdcc730ca749662a9)
(br 146
(k 7 11 0x31ca919675bbc599d219c7b3e87d2cd5a1963ad5aa90899f57632dd6efa3a7c5f93e1369f2a4ef4394e2cdae2e2a8aa45395a3ae7a1eca53aceeefa3aac256970995ab5d6623c0fe599bad5de2949aa142c66a7d2b58e5a49b94e4bb2c4fea6ad54b0c1667f26cba2949fa563a32cfacf)
(k 7 10 0x7f0a54fb1413ec59cab4e9a987113745a12c526a27c9762b2c29a8b62ba59e31ca913e4c54e27c628faa94bb2d872b146658cf1566199e12eab33e065e9c6863a4ab27ea188b51996cf21ac34d8970b55598739049ad68e61b2ddf1d)))
(br 137
(br 119
(k 7 10 0x4f90e53b4c2d4bd9cbac53d474f54d3e8a734cbb25c30d4ac7156eb47c945383ae8e9f698c3638ab27cab9ed2e25cc70b6558f6a718655a3e4a2d4eb0ce53b4c29586c797ab43d84dcfd6a1227b23a96a4a895d92f638a7a7f1d4b4a793b9fc952e4a52d06f2ad6b2f28e47c95d6b7)
(k 6 10 0x27e5193f5ac0c81a7ed327e27eb581bac6293f40c52a8c40d3f54bae5ebf27e6989f1868f929d23ac5a95a52a6c08fa898447a1d4a0c2ad75b4e5e4bc30e3a3a64a97cfd6ec7))
(br 129
(br 142
(k 7 11 0xf713ba793635cc769844acc2d5130d7789735e86ad13b33c5acfdae29c4b98ead77c942adde3bd9ecb19e0eb63d44fe495514d87b94eb531dde1728707f5593ef733c3699ea713ec769cbc19d252d5de2d5ee50c5d9d76b29c4292a489d7252629289312a7b26e86b59f8eb29ca8a632521a9893fa1ad65eb7)
(k 6 10 0x15a5bb1c9f85acfd6ed715327cfa658a6cec758f75350cb35692d0f659ab56eef27ecf0ad32dee28c69ba5ae28cc79785ab2d9f0d))
(k 7 11 0xcb0b5294ba51e5a8f09f2ad2e18f5d5289f758b132d9e7d2b44fc12b699fa3e4a12f539873f4b55a12f3365c7418a58d3d564f8d350d5a6585ab145195a28aad53b4e5e09f63a1ad318e42bbc699decb2dc638c75b85295b0d27ebd1722b67b5694ec7698a72ac3dab4256a98c27b56b1ca8a7eb577cbe3af7))))))
(br 142
(br 134
(br 90
(br 88
(k 5 11 0x67a354611acf6596f4d04f8c68f0c67b3be366596e32d9f6116e1367d256c2c1)
(br 68
(k 6 11 0xc118e55863679272ecafcfc77c6c8fd2d6f3912747d6e50d1f67a8c638c32ad1b77827e8dbbd1f49ce56f1313f49d6e0b777cc636f70b75391b7792710328cc71471b498ceb711e5bbbe732f)
(k 7 11 0x63bbc5398e46ddf131ae67a8c778c365a5ef723e7b8f753d3f8d84b99ecb2dc1acfa4a94b4fd6ec11965bbdebe16ea3035b3e1ecb13f46d6e43d3f67a56860cb7ba4c32d2f7baac8d9827badc4ab3e4e25e9f1ee33d2a9904ba6cbb9f8978dadc4a8932ac977bb2ddf3d)))
(br 96
(br 74
(k 6 10 0x1ee5fccc7f31c38939939270fe51bdcd731e769327a14f3d9ccbc224a38f9414c91327b1b49d2f5394113b4bd13397dadc40c9ec3ec21369fc7d032870fa08fb0fb53a2672cf)
(k 7 12 0x3dd5646d2f3a48da5e55bdc97a6c7baea3a43fa1ed32753a2414ea0c3d36b11463ed6e1370f146b7538cf2dd32bd14e35ca73889b5882acc712643956a79cc9d12ad18e23e9b23e7b9fc67a2c3eb1eba35c34e5ea717e5398624c69a0c8f26d94daa5))
(br 81
(k 7 11 0xd73dc4e5ee0f33954e4e69aac9387934d1b6b9390ad69d3469cc5ef3b15a469121b47b8ab6b8bd63d6d4a0ad7b98e2adaf5b32c2f6be69a9e632f25e9387dcbd1f49da649c5ecbe3646c59af4a7aa64bc9cceeb6957badc93869a94459a6959c89c9e493a2e0629449c9bad9e61ecf)
(br 99
(k 6 10 0x3bd12a1cec44a86c308d5883bd86a514e23c9fa6dde7b308ef44cbc29d1a1bc4fd3e7d9d8b1045a54f6ad11256cf6a79784bd1af76184aaccb111a4da9d9ee9089a358649df6b7)
(br 105
(k 6 10 0x1de7d48bdd5612aab53b2c7b96614b1f12a52bdd5667ba45392f6b8f70d74fcbcc2ad08da5ea725efb3f89ea54ad368fb29d22b7)
(k 7 11 0x2fc5291ac317e2356613346bdd860aaf727aa1c3d562ac2556255c3d9ee9186678f721e778553bdee9555b2c43d1a93858c9d5624ef716232cc2ef9dab481a26255ee3dd1b4c986b71352acc38790f30ccb09536ba5ee28ecb77889cfc48c6c0da954cc7c4a87da54da17b6f48bdd6ebb))))))
(br 129
(br 91
(br 90
(k 7 10 0x3bc58c9c9ca871f129a1a622c4956789b252772867b75cbc286959384bcedde44d3197c6c12b2767889a249b2869ca563e2249597b044d8ac9de5947e261de81588acd0c4d9771f0dad74acfc226aa4bc897da3e27697a2662f7)
(br 125
(k 6 7 0x3042452acf0bf9dbdc758fe28c42b057f27131a5860d7c43d1e731f0954883697b31305462549117a4ab05d72f)
(k 7 12 0x38a4444e9a28e868d18ead16b8f8c7a1a5428cd34a8ef2865fcfcf70a398cbd1f5e897b4ceb23e4ed2f47deea325e5f9ee91b587f24477a265fbac60a3e47deea327e8f91fa5a2647dee6da0a649fa5e535514092f28cbf2c66a28cb144c26d8e51cbd1a47c5934c8fa5ec7568a8cbc9facc978cf306971f18251b5d2b2524e0dac12ec919f851cc65ea7)))
(br 103
(k 7 12 0x2fc575de0953bd0cef49d6a29da72f0b56b8959384a97a793886ba4e8b928b52fc9513598a9e5ea30da5e8b129d2a1ec12eb14ad0cc605b1cd264ba94ab25ea70d74a89552a8ce231ca769b0458849cfa2c2a8c9d2aa76083bd569514ebf4b853cbc4a97b2751845a8c358fa25297a1a556acb)
(br 151
(k 7 11 0x1254c4cb0c13885ea94b53f83faad960b93faac9f69bdc24e7bad55627cb92b429ef73faada6ef19677a4e294eb1d72751982bf055a64ad3694d29aef5a836c9c9acc5464c49b0b5aa9f72734d82a71363ac9b34c1ad4a4d84d9f5d68712ba689b34e6216a30a6dd67b56853b4c2f4955a91f50cf61852543a6d82c7)
(br 85
(k 7 11 0x4d75a8c5184d36b064ebf12e538938b1a1a5d5a544892a2449fd46226a8a5d961127126c93afc7da8ea760c3c939a647d270fb52906449727f51853d3d1f146bf6094f03591212e6d3ed3ebe7f182bf65bdc25e261ed435687bad596ef)
(k 7 11 0x1fd2ab328e9ed70995d87f51bdc608ad46cc193afc598bf2cd323ac75acc50cfac756bbc8d9823ed466389f8c75fb04a36b85fa8dee2d45fa645a9a6ad7782352e7794e69ab453863638a769b068e9311f89863b4dee1ae7b9fd46226c718e6bcec5fa641e5aea39284896a970912d68ef71eea3b5e361634743d969f)))))
(br 135
(br 119
(k 5 9 0xeb16acb0eb132bb92a3665a7c89aa6a184f477a3d0c3cd4e4a65aac3f95656996c3)
(br 99
(k 7 11 0x24ec10a33a51a2543dba5369f0870e92b5163daf51a3a4c127c7b0b56088f2b53e14e5a944f75f1828714a608612d4a73daf5372f26a25e9b568568874087d9aa6d82c31361413ca7e8d172ae93f4a97a9b748a72545297a4aa6d82cf)
(k 7 12 0x46ccb09547a3665aec4c8eb2155667a8c4951b4f8d715f6b9ee53b05866782ad2e8f46c67a8c2fd5623c7b46d4e18655c950a4ab066ab3074aed3e0c14da9e5e32c1333197a8c599564bd4ec19a8bb0ad3faac272ab609d22a29e9d27db065ea7146bf0a3979d29fa98b516acb3a4a994a29cf2a316a5193553897a94a34db059ebd)))
(br 137
(k 7 10 0x13ed30a327c9fb4dee2ec97bac8a982f71d6488bb2beeb5acfd6ebd060c7c61cfd2f4d92f04965f3f56a7da64dc358955dd3c75cbd1f0595a9861b437a56762b4b55ecfd6ec72ce31cab44a3e51d1e1d6811d69fa54a3a7e8f9285590e27e6d53b4c69bac3acc356b1e5e12a9714f2f8d867236f713f36aec44b1c638992d5ee2d63612b3b9fa5c47a5a8d92517ab5095bc91e999fbad6eef)
(br 128
(k 7 11 0x1472509fc956eb316a6797ebd19e2c4b52b65e13f4aad56ec724e34dae2fca72646096abd5ba571b13b34d7a5b855ccc69cad968d92b2664d5463052b0936596f3f5aaf4538bd5696ec797bdc31c27eb5478972ecc758c94588972adeecb9585aaac758d39d8eb558256b54aa3d9f251565ab2e4e4cc67c9c7b94e6796f3f16a5b84097a7d23d5ac79782fcfe4aa5c4fad52f053a0453a54bd5aade36ef)
(k 7 9 0xc123eb719e236956bcac49d6e186ad24eb7a181a69f9bab49574b1c2ac9f16a69cbe5616ea9c9d2b46c4891f4ad4611ea732c9fadd6b2f5e8d32dc6996ee914e21cc356895ab55f468c35b83dab4a769cbd8ef7))))))
(k 6 11 0xb51321415ace2bd9ca8c4c9f65aadc1474b46a7b253a431d6e166d311ac774c543bd035b83bd0b3d26a779f42de7a589468d92855962ef25a3ec0d9709))))))))
(br 98
(br 81
(br 107
(br 139
(br 150
(br 79
(k 6 8 0x12f0a533e1b1141c3692598882cee2ad30d64c4cf0cf2964b5b45c0c8190a292aca076b2624362a83cecd31b)
(k 7 12 0x92c7c296da9592b75882a22a53ada67f29a15c699884552afc4150d928571a672cf0cf3ae122768da54388b234b460e22256e0f6744e1b41022d7252b4c91828ab09375b4e0e2951b244a0c545662ad386cbc989d6528eb295a22129507f8389b1231b67b456e8d19e21aa541cee41c42b3d52b1))
(br 129
(k 6 9 0xb109cd555f2953e9d2368884fcc6128d075cde422949d9a94d988849f2932369f2c6730509f4588da7cb1468295169f568911a53b25)
(br 136
(k 6 9 0x9f2a445545295528b04fb4c4fc6ca654cf927d166d13e45a348484388d4593f15a289f22d4aad1562accf998ab33c7c94a67ccd16292a6ccd39515a613e6d12acf29aa4d6e370d)
(br 143
(k 6 9 0x3e4a2c25351072e90a116872ac9f56c54a4ac20fe7256c3425f059892f4962a83b4c454aace5257c88acee0eeb)
(br 157
(k 7 14 0x939d6671528720a8a8ab10d0da42b45276f6990d8d8699225662b0d9397c4991541493c34434ce3b6a2f955a3c4e6de698691a28d5b8a91a6d1439fc4364e8d9f2bf22a1b4592148a9a5f227213a8f1fc67998a91b4958d9a61acf20e1a61a083869a6361f28520a8691b535258a9a486a4a771fda69f)
(k 7 11 0x43c697599f2511a4fc54a69a649c4fb4e4a2b62af91564e48545449cd37693b257c855c3c97a72eb8284e8eb76e0cab3cdf654d3325efb21f5b869dc7ca1a13ef9959397d92b4349aa1a3f8f95fbee4e56d2b14afb1128a87f069236d65f6794a8b87856a241e4697690536ce5d693))))))
(br 121
(br 104
(k 6 9 0x779dc1c46e7a49d2641ccf96c244ad1b9d91b4accf41c92cbe5b0d15693a37131f20eeab839415152544e1a4acf746e0b1f)
(k 7 11 0xa517e2fdf62ad1623d6b1533c8490996884c1dda12d84b3c97c5656a920e46d2f4adf623f07236cf768cf07b20cd31f5a9134ac97bec46d9eed0d2b55485fccd2b0912964a7d9db2f1db1f3b94753c8db3c524ee49cbc3492f267418a99f1f45c344450d21a4ec94ee49c33cbf95d5c4695b118492b49cbf0792761b2f7d815b278ad2467c440cf13929ee15b1599c7d16f9))
(br 124
(br 143
(k 7 12 0x13b27a4ea1aab0773c8770ee614ec9424a52eba99cbd0e04ea4c9fa5c960a2721a64a9d20a92ab44fc355643486ce499c4498c959e8b13b4392b4ed054993e26d4b5b90d0e23cab4568619ca4a9d55b444e5161a4f20ee798382ad172589bb42349d92a1a8287b4f87b21c4953b055b83892a4f9114589d3bd7c2b5119e89d92d4d5628271445390ea4291a4ec959f09)
(k 7 13 0x1572745467a5e49e1233e0e28e9f0ab929db2f89a1451c93cbdf60ab67c9e0e08b92a13470ab689172f89a4c4ac4fc9452879274ee34cbc68bde1a344f713efb8a8bf1a269a672f24a9f8989333d1319e274ee4fc960f3b24a8489f09f69c9443856cbd568b27b09899091274bd568b7b93b14769a7cbf28aa8a6613f4569cbdf71117e13b4d4156e485054953e345094959f03))
(br 136
(br 69
(k 6 9 0x2fd294148705152786a965e931152950e244a582a7c8684fa1e6da6856cbe2a4354aab0a91b53d87a060d2a92961acf)
(k 7 10 0x103055bde8a234d22352226b2d2369dc354a9f25a2961a4a893256cf0d24b54aab5488390733c83cee072d07b89b4d3f2515667851ccf9ec6d3e11a44cda8aa7c4f552cf95883a7ccf81c249e92f24cab5491b4ac48a8a46d4b2f868b78188545446e9a8adac534da56d54245a684ca44bda6277357ba953efb))
(br 118
(k 7 10 0x276679095590949c1c216369f12d47c4fc6e0a46d1f33e122ac1a52acf87cac09167a631f828411272f12a24d16cf87c8415b1f46e0a23eab33e1e0a9d2e4a9324a8dcec8dc7c4f8b39a4915b9572d83b448793116e43c1c8db3c779d91325e67c9c9790967c3c3ca13074989f2a628f093b93f070f284925458958db3e3f0d)
(br 130
(br 104
(k 6 9 0x2ecc420f2d3496e9523e8da064fa4444ad44363e87889cbe5aa512f438439171f5593e07b27e3e979c526ad)
(k 7 10 0x9d21e9114b8fa1ea540c9514a23d3a4889120640ceea530a7c55896a3f2b4f8b723698a7ccf81c2447cf60eeab1ec5592b679a52a12acf8182e93b1f12a1ed3b03226694fad443e5e46c34cbe5a24a97aac2963692a7c16e3692b3e3e086a94cf92c7ca990d97c3d2624aa3a7c4f9253489f1ec695ab3e068b))
(k 5 7 0x25ad109ca4a8b49c3c54891235a3091162361247e5a2364b03)))))))
(br 103
(br 117
(br 129
(k 6 9 0x3b50f4241db479090b938d187841cbc688915ece62f311164e91732c85a2f39968488e30932c33cbddb1f12e5b8d13e64e234911da46a2d2d2762f25)
(br 139
(k 7 10 0x1394b5091312f92f82939848492634d4e44ec95f293216495f222ca998a122a5228513a26e2349d92be505a6931495da4250b254d1969a44d66e26e629c838cc417d164552d35cdc52a8a45442d166274a72838582fa8b310699bc55397c8418df491163f8a597cdc38cc498ba40df375292b48ce60abd)
(k 7 11 0x4dc68a4b2708234c7c689377c8ed3440dacb9e93976a4af98fc243e66e256564dd164dced5ec14499962d448a56ed4a9092528b256495268fbb5522a646a1434bb5a210a82a2cd12528f88795bb57b0f15247df20a4cc50a96c9d164549b91b34cf52d6889389ccb66e4f07125e9ca0e6221e8d9d220e72579ba2d7b0b)))
(br 132
(br 101
(k 5 8 0x1230310d58a2c9f10747d2b1b67a1d46d96a1aa9)
(br 146
(k 6 9 0x2230f2cca913b3510f4291a24f2d79a0ad10931a68f0d10e3a8a94291a184591a53af909d8289ac6d4b10a469233b83a4f03)
(br 155
(k 6 10 0x294e29ca4c9aa34829119aa747c93b345353e50a3cd1b49a3e10e6d2a44ecd45493af988cf425711548f34d5664453926e2e10af34e5a32d)
(k 7 11 0x34c5d1e4daa4d11392166222e8f22e8d86acc8b93d08d96a06344a942cc64e444819f286ce63e2374721a4363688c9d170859aa5b07ad97c21e568f82db0383cd51a45c43cac4f91b7ca2e2529181c1c3e6722a6db1f76888cd44291ab312695a0e4ae22a90a98fbe449de68da3ed19e821e3679aa49d90e8d12679a961a71076a1b2781886ced2d40e2e1db171db03434f98f868c9de64f62283))))
(br 82
(br 147
(k 7 9 0x45c6d13b1111145a2e68c54819034693b2520e85925819038b89d9568dc1c8dc2da32d12f88836a2e1644439c2e5a4451b0e3318aaf49789d9292f458d32f5252341b6762fe372f0da45ac62e346170d)
(br 157
(k 7 11 0xd179c3468c2d0304a9be6640e4a24b2d46da3071579684716e3611b38af4acac29ccb6160de98cb42c65a4ec96064bc9c93a4e52507f1196d5c55c37564be378bd3f92ed30d24a8fe255499784b9c495acc6e1b17)
(k 7 11 0x13f578bc344ec7c8391f828d18589c9e47520e859258691a6908d2d837c34d34f26e2f2d1253452e8388d2742764a96d3e2f0314b8381e617374589ba0e6968845c2c8da724b0e24187120e1621f0b2f879122711bd8c4589ba2c6e3f87f20eaf4f26e2ebd)))
(br 77
(k 7 11 0x3cc3cd1711434769a30f06992a1b1715268a5c76896a1a8d1157ca1a696890b3e50d45a2f1b10a17434a448f90d3e485a1ed134a3442d0f689da855988710d45cd2d15483b485a1ed11daabc5d0a47d0f45c8b4e9a43aaa40d2d185a0e3446f87887a72691d5578ba457b31)
(k 6 10 0x40cf34457a6f16681c945ea1e4b4bd85a068b23642e5a40e4b172768d8bd87a064f49c88d8dcb616d11a22f61e2628b24b2d46e06ed)))))
(br 95
(br 117
(k 7 9 0x17af94140ee45d1e1e1153bbe4496af039790322613b2581be64eab1664157a12abd7c82249576c9c255da2564b2f81adc206ab244690d24dd273daf5164dc8fbe48fc0e1223e4b64f3925a458b78188b116695ecbddb0b)
(br 82
(br 139
(br 157
(k 7 11 0x9d43442cf99ca1a6d25a86a5446e1647df24348abd11e1a55216c5f4a88323c4348a7f5e886a3e9aa75091f24948b5d13a84a0b773baac4b606256664ccfe2b64e1b4bd2544192af97b9bc0c26b4486d418650f46d05f526725de2292984ee9f)
(k 7 12 0x272569155e9e420d7a2fa742ae06f721a0ab4e9de922b441a4a9d8f90d42e5a2448f17c8310b488ab42d06375ed8c9686f27e0623c4e9fc8da0d7b4f15a869398fa5a13e9d0daadbb94113581c2c40d1141a7e9f090bd259f640e164349ca1a6d21a9527286af52651c96a07312b456a62bd55c9c20de625a5ea3d56434bd2726d4987120d3e2068312a5ec9c8fa2296bdcdf13))
(k 7 10 0xa3c2d27222f707bcec7b8f79dc453e49c4351388bdd561eebd2767bc35e73323e8792f81881cdc8d93b1f9d8978987b10d4eaac2767655be64f2521a8f9ee2765ea4c86aad0b93bec888f94990d0daf911146e6e41496c45ee9f9d90324ef95590347c3ba7481ab493cb61625b3725a95bdde709))
(k 7 11 0x15a93a8ef92ae969353e62246c88bde769f2dc9587b8684acac4ecddf2f310d2f51b5b8f6504fb8586909d458da17d7a86a4c435032f6626f8b85b8bd0f7114fccc4153f250f682a168b20a27c8ba684fa7434c349c88ba69b4a6a72bd9892f178990b07b7bbcc27cb782931416170310b27e5b1716579c361291)))
(br 91
(br 92
(br 79
(k 6 9 0x7dcbc2747182c7c7dc5ca697a768fb8585ed3d3b8bdac445f6858ed2f63646cfb7b84ec143ee9ebd4ee3e53c5e93b3b8bd54a6a161274d7c903829037686b06d96a0e2e2457b13)
(br 94
(k 6 9 0x25f053e47c89d24533888772ce0a6f12f53e2247e2afb11b9792d9391b4b63eed25a3de2a14f83cb446e9e7bc568247e16274857c88a9e498c6c98a4e456361fc8575d3c244851bdd7393de5f17)
(k 7 12 0x3ed0b0ef0525ea7a264b83fced1b8386f0f74e9a62a42c4e9da1be5b2f75c5c1d7094a90b07f839d625eeb3bc5c9892f75c153a22f2d36892cbc98c7c22491969b44b525979078fa55db031da20642cbd1f10b133691725e8fdac8b90a97a3f134ebe4505534ee2e4952d46cf72232712d37c5ebe2152d25b1125a4b4d24b50b17a781e4de84cf41ee0a85cb43e6368493196bb63eb3)))
(br 117
(br 151
(k 7 10 0x3b496a2a3ee8a495153486f48c5c2785f8b917428ee45c8ba148b9de92f924a255da0ee4abb4f2415254e837a44ed1232596c0c40c3bc2d1b0df13769f646c4106f4dcfb35d14454d66905fa793a3b50b310fb8d8be20b4f37a462ebd)
(k 7 9 0x10342c45513afbe41a52d59896d7e06236ed5ec1c42495428912147da357a26a9cc0c4a8959ccb498a4e41e5a3e672bd1094292d4a874a0e8d5ed3cde5048197a8d262929032f66ef912d23566495f222b375e9a4ff17))
(br 132
(k 7 11 0x489de0f03076c1e068ba5483a0a4b48d8bb44236223b5454d52581be4445078b92d13c41d1b17688868da910f396a224de2e8d2220df1734a54859279a88d3b62e8559d3c11b294ee0e41c2346d388ef1748a7c45c4e9ddf26887ca2e8d5990d3e44a51746acc45d1ad110b819a2599057c8f941d158ba55362630b4a459a630516642cda2752d3b52b170718396641d398bc349890d8b86d82b45231f)
(br 137
(br 79
(k 5 7 0x83c950b042c6e06ed41446cf738af43390b2ecdf17)
(k 7 10 0x11124ebd4b488a5292a5b03122254bd4dc5c4886986848a5d078b8799078bcb48590b8ba15a222a2752d8393d175ed3c41e2e214937c85346f969a43b52d2792d8ba15a210b4d93c76d4c26c9137898c9cbf175e846cf6d123698af437a5a4ea369181cbc3e434a25a24c476a2ef95e90345c4491a1a52a1ed0ad1076a1662bd4d8ed2068ba5412d3dc16068bb448da728aaf5231f))
(br 77
(k 7 10 0x25ab323ef910b41d037686f8b84a91a6f5988fc3447d1b0368a5c3b6068b87dc7d663eced5e8851e486a443e515534be6968c6c4e9da5a88fa06790858fbb5661a49105f42bb57a40d0b0794683ca34df170852f62e8d82f4f634c6c7981cbc2e8ed4b50a4b66e3b52d92c7da331)
(k 6 9 0x25a8dbb4968859e61a7713a768ed8688dbb6061bc37c562e950fb8b9253ee3eb30ed8f898bb486becbe4c4debd07b97c6f9d886d1df63cd1f0bf2f8d8869da5ea5b310be8fc6e16d1))))))
(br 123
(br 121
(k 6 11 0x45d7a2b8de910964bc8897af955a940f74f49c116a92f69e2a4f92f64eab529fc848959bd0911e5d8df170de8ba12777c94f5485da5709598770858a9f2711114266e87acd164ac89aeda287)
(br 139
(k 7 12 0x97098b4c9789a7c5d81dcbd3893b0d34f419fc2f5119394112a5ecbc5ea1af99d92d89a3d564ac5dc7d112073125b1308317a5f69ced3ea514d1172d2f4fe29a4ec548aaf45292f2d37836d349d2f52d4fae40ee4ed7a7125a88a3e835284c65a0ab4edf30d8fce48ac46121f29d2f44ae9a444855353a53497a36855ec544fa3e27e632d5c87caf51f11f7cc44478692ae9e98cb62687)
(br 130
(k 6 8 0x21a8f91f81a2cd123e47cde4551f68cec5e9314589522c1dd0e45af5562d53eb911f7c92b47d564453f09)
(k 7 11 0x870bd15f55923334fc4c818ab09f7dcee6a116ab13f1317a3b93e13e83cb4de7dcee1aa512f54d7a40cbd558fb4fae426f2d4f851e0e9f81c244544ee3e1865f0d0fe5eae5560a9849a24ed7aa529a5593d9d97ab94f87721a27e273305765f155c95389a2c8aa26d1015b3d8fd4d562a47727c50e7a32e1b1f9dc250ef9))))
(br 79
(br 139
(br 92
(k 6 11 0x27684a0611534cec46e9e9da2711a69b43789552825f3b83aed1320688a94db2d12d495311b8a6a633912b25aa97689bb43b8fe2368752922bd14f44d3b3590e4ecee9d)
(br 82
(k 7 13 0x2172d2171b2d60691b47182d26568d8692f616d30e21de4a494debb1079685da17398f896a634f81830ab42ee9f2d88c242f4962f5162f6161bd771326e40cde7d8259fc6b1dc1b4613ba5c3b9bd7612f36a0c7f0be930da0c2711950e184710ca308ecfebd06d418bd0e24b3f9a5a73b)
(k 6 9 0x51441cf9388ed36af40ab4eda67198a142149d559a41bd3a2f5a69111a4e8ee3e50746d0a1768d2762210b36acc81c6c1dd770713a46c452309)))
(k 7 10 0x414ed08798a75764444ec14bd52ae4a3925a99db132ae24b0542e3e6590511a4ecd6230921624b1b0de40e4a1846968cb6761f26108598bb442b448186f25aed5e9a2911f2a5898bd4b4829da2233524af99daec9e89d92a423b6063b47b5ec4d72153889da8726a81aa72909d1f28543aac17647c7e7a1a51f8695713a429ee4a49496c0c4693b3588cee1307))
(br 131
(br 71
(k 7 10 0x10b212f326a769275e9314261a27693a9455c24769a2eb38855c2497a16eb4a9dc5c4ed3e4869f2699287594a9585892cc492c9c0b7259dc25e6b31629791a4ea362ac9b2768dc966215253d7b2d898bb56c48a55138488724c9d9bc0d315426762b49596aadd717)
(k 7 12 0x1a35b40c0fe1da4d8facd0f3b0ee818a93450e20b0d345031098fbe54a54c1b49576c0c4ecdaf95caac1225cc7dda1f2869da771d61e572b337c2c40d5603cae49dbad565f8f854d04f913b4b48aa09f2a52e4930eb4ee82468eb498f942a1cfe096c4d4a5caad0b26c81cec12a8d3b63e818b14e42690b4f96bacdf17))
(k 6 9 0x24aed7587952849606ed5c95314a43caced44612ab1314d8819e51b5288d9b4ed5c87488d929e51b7591184c5c75922207173b4f28d8a92ce130b))))))))
(br 75
(br 101
(br 92
(br 79
(k 7 15 0x9ac1c41d0943a76456b2952668a8ef47e1246e161f21b66a878389587cf45583eaaccfb1821f634b53f3eaaccfa7888c7d2346c308fb07438872ac1f5570f6191546d0b9dc848194124725123a69574f87ba42ecba3b52a42d472664cddf550ef9daecfa1f4c329e61c84144ce445252c8c230cbb3343d3b050953d8ed26636be5218381edf3337383ec161f13)
(br 119
(k 6 8 0xfaab21c6790e2167d55c849994f426227390985cb485a2242e1233d6a254446126d13f8586d889f5573d09311f84a9eab3e847e66849ed3b05)
(k 7 11 0x919870f21f0520acf06f859074388fa1f1113d87c2d5654d0b828e74145ac2d9e43c85a2287b9c8284ea7ab585b3c29e93c2d9e0f34187aae56951055b87d4150b20eed5592542d114842751147cf70567c0c3b52a1b4768ed92a7a958384ed2b0744dce30c10a88cf499a2695d34da4852b27b1f3eaadee4850522a9527b0b12582a430311a76c6d9ef9)))
(br 97
(k 7 11 0x9f1294161e44d050ee82bde1a20e3b626e7115a6a1a4151b44cfaf77cad41258994d4f642f99f92106f44ccd3e11341512414fa9f87889a66f97baac484ab9f890a0a7d4f84fe1a83c85137390d4842e82e9e4754d8a6c85354a5113ecf44343fcace213f113ec161e1273fc350f27e3fbe487c1455c45eea9)
(br 117
(k 6 9 0x282a991c3c2d4871ee0a0f621c7d5696b0591bbc3e52a1ed033bc8dbe60a485034248aa12f913a5aa4a4f612236751ecfb0554b3c839f281909206908b591c15deb7)
(br 132
(br 67
(k 5 8 0x1171f33e470d12b7b9535b89ec1c45bdd5af91275588da66f956bbc5d899bbd5a9f)
(br 72
(k 5 7 0x3da5444d2667aa440cef1bc754aadc4a53b4a8a92de269f)
(br 77
(k 5 5 0xa942c4a90d87aac8f8b51e4deb710b23687c1552cf)
(k 7 12 0x16a931520f6a927ab577c2c29f033e60a0d73d133829ed52cf10b8790743cf713d879ef2b2173f54888bdccf81889c1c8fa26f77c895a3e858bbc2e1e93cf4f725685869cee3e55e1f0577aac8da1e4ec43e7aab4a8a7837abaa406f2b47eae99bbc5692b29f354f5525dc3e0a40cf91b50f89a7c2a4498f65693d5abbe161df050f22e90f82aa59e20b03036c155a4ebbd6e73))))
(br 137
(k 7 11 0x55a5473a46ad8fc34839337b93322d5af909dccd2183a7c1bd56768b706f5bbb43d8e74f4deb54a8e7459529b06f4a84ee1a76a556a2061be1a76add3e1ceb554a445493f7c8ed3e6061572122225298a5aab76c0d3e2ac53d56f97b881c161e2363b666f924229a46ebe8b7cad44f53e3aaa5ce7d)
(k 7 10 0xf724c7bb9c85a42cf0ed435ce679d233c869ed2a7bad4768879ceb53b887b9d160ba5aaac55c3ce733d5243ced12383a1eb522c559162dcad768144f6955ac345ba17030b55590f27b4f2d61642d9e22cb573aa64e9b))))))
(br 91
(br 117
(k 7 11 0x2144a52785890cb60eb304a8f3498a8ab8990b67926f920a838b1235662352a415093e4cf49861cb45892b090eda799f0b22a496aef942c5c82a1645e124951741c5ac2c3e5299e90b45e5b094289693a4b51a4d448cb48b1715624b3b29c2489a0ab549bbc939371630712d46ba4749fe2e24a76c9d7e485171c48bc959e07b4de4b0542ddf03)
(br 92
(br 129
(k 6 8 0x4b50510b9684e92b2d82c249096274a0a27c8d96c5c26c7b4ec949a9474ee5a2772d4c63647d0524e49e3e959c93b13f1313e4ac164aed)
(br 119
(k 5 8 0x9da2616e0b3310b10b29a365b1722e0429b5573d8f888ced0b96a3709)
(k 7 12 0xf788a0a4fe166f1362748d8890b170ed11a76c6d262370742dce9f090cb60e4b6127391b424f78b94f22e73a349d9568d9b6222c4c31760a45c84a369fcf445cc39fa3f2d8593f45c84a0a85c7c499058fc6ddab313a2349e9da5d1c44ec963e27a6d2268d2168da762241d1311376c6dce12a9d2268d8ab8bd34679368590955cf50af9)))
(br 97
(k 7 11 0x2c57e3fc5cd112241cf746acc2fe2e8385fcee4e08317e7238cfe1627c82afc8b9fced8da4c0bf157ba0e1a307768bf0ff1b26e2e46ced7c896acd453b616850da4e90d21446e9e6d0f7a7a35662ed3f1111141d1b29eafc4df224e8dac5132768dbde1ae7)
(br 77
(br 129
(k 7 11 0x2529544c96a13172224250dac8a2923258b8ed2465b27099a8a489be4a0de955a8e7415a242d05848e93e437ac4338d12d4be16a48c94de8d8bcfc929a22b295769053a662236ed45e263e4b141482aa68b93985a56131f)
(k 7 12 0x10b55c5c449094e9453b50a1254ec7d02f91ce266f90b58dc363e10ab59f8854462e39c4ec4473be488c3488c5c3d8f921686b9cdeb51f2868f98bbb64e10a88c5c3b666215255a8f924b238695344488ac28d8bc7e1295112469da2ac85d14889ce6f938952228fa3446a1612b309fc4d0942876c4c26c1489c34429055691a2352b098f88da4e89c35ced1))
(br 72
(k 7 11 0x43476c0c6886896c4a8f6e78684aac44a9ee062c5673b22e6884abb60639cd105b58c5ced86c6c45d0245ced4a9670b1055a9056889f7687324e163bc82c0cd123e889265353b73c344fbb4f65dc4c4150b0f21345b40ebb3b5988da16b33bc9da167687182c0cda2369dbb48d977178688992d7bc8c4b51b17415a22233d4b44ecb68bc340e25b8f90a2732781bb52b09)
(k 7 10 0x3bd0b13e2b5a246dde9313e7c9df11058d5e361df05105569c4f685c0c2226f3b61a8b842d3cbf22e999768dc7df213355c7da24851b0853dccdde344ef1a23e5664a9deab22e23566235a22d26d4cddf3b11f4aaec2cdda1daf9215114ac6e1287))))))
(br 116
(br 97
(k 6 10 0x1233da4a230b08d8a89317258cb60a88c5c8b8b91f66a4867a27a9f49a222cc9f1a24fd6c599a23eaae5b070559de2a2ac9f96855cb62e45c8d9565facc9f88bdc8991b8ba0ee7)
(br 117
(k 6 9 0x344908cf2ada32304952955c3e070519e5688b5581271ba4c3d6681c2c2e4b196831a563e037d3d1b2d15aa691546c3d6623e172b196c1d5642c85aac96ac59f17)
(br 137
(k 6 8 0x12342c8595a2072d5888b4fc5c40e5a45d030fa8ab455a25a955cb9c47cf60da4e8fb114faec68a06243117b881c161e0f7a089b2e5624fcb62eab)
(br 92
(k 7 11 0x43ccf42c739a620f2d55905121a7c2d9e9511f82a161163ed3e2243d07216cf73a7c4b60e5361e0da46c3e22828b520b0f8582364b0f41d0b73acc53d3e55925111496bf3573a1627d3182c0c22e9e9393642c9b236456164da5440cda8b698588de4fcb443d161ce81c95155a887c9c4d52d42a0673d3ca68d5992d1354b485a79f55717)
(k 7 10 0x1352b63f8da45957170ab8b842c9f8b9b60a1b66b03156d1059c2e1e678b310a3ba16ab8b8d115b87acdce0b346c5c8b917a7a1ee781a6c4b62e3455a1631742d7e22ee742c8590f42dce9b04dc3dce875988bac59f27)))))
(br 86
(br 107
(br 115
(k 5 8 0x10743488a1e8d886c6cbe344f992cf47c86b4fac422e1a688999ac8b0d1434d71b0da5a9ed3f13)
(k 7 12 0x3e4d120a3e57e3e4a9346769307d24d520d33ae3e7b24da32320a889070f72305ac7cf705688b141c8393f89a1486905a1a0e1e44298c8b92c7c2bf139990922def117caac89a0e213232260fa7b83be50a24a459253da3705818ab084a147d55c4d07242828909ee26d3266f7082c249dc94f70310942c6e229f))
(br 95
(k 7 9 0xf945c8ba2c9dbb44393e16c853d87b2228b46d267d085277114f86d13e5922e82be5260ef9da4ce63e444656446371711b8b9de16c3fc6df33b43c24859f22070b1271736884a4c8dc0c81a366d2227d4fa947c88491f9c98c3e9f2779ee16eb)
(br 105
(k 7 10 0x13f032164fa145162e7786d819a2e70a2c5e26445ee45c93828f7126ef39c24a9a468b8a2c3486ac423e1e4df4568c4dce9b0da5890389882b460e22f0322e86c45ee45ca29ee89c44a18a49b533898d12226d9dc15de13b86bdc4583e925a22668bc44db1373a941631f8b88bc15deeb)
(br 85
(br 117
(k 6 8 0x12642e3f2123e92acc91b4492c0c20b25599413b5a3072168491715355e26f9928294f30b9692107b81c9484cb60aef)
(k 7 12 0x88c3cef111878958f6ab96ddf051f23bcf988bdc1ee06222f77c92127a88be49ea0a6d1413e64a445570b7079e965de2153e47d034b496c1da31320e13f117b8d18790f1ed077782cc42a7e6707226f70d18f92b88c3c95a5a2776993a1eef84a1c3c90a164851e56640c7d214a0a06d187a6c36a0644d0568885c161e11136a1f1327e84a77057787b22cef3e5eea5))
(k 6 8 0x10f48c87c2c49c8d98c5c49e7a58b9c85a76589ee1c47910f499f60a1ee4461f2b22f1b08d3b60e77ced0f090855884298e163bc55d3942c5d0e1fc8ba0b0f2168b87d82bbd26eb)))))
(br 131
(br 66
(br 85
(k 7 11 0x1631712aed092bb5f2d71f24c64a162eb8b9da22a9584a1c7c96a849033e5da9b1257c890c95661c438c4d3ec3092b0d6642dde494ef44df23dc871f281c4d3e17440c9f4fcf79a90327cef2c9ec859f2d34a9f41e4959a8b13bcf9a6891861cfe16b3222ef1ee26684c7cdaf99e861a16b340d173be5ab9)
(k 7 10 0x39c48d353ea7c7c93f46e427bb0c3bc95489177583da7dae27a495daf961ac41ceef10e26e7a26e4af92162c5d64dc5da65346bcf586b909e9db1b4384aced2245c2dcec9da9f0b5c8e71da874d84864b1b162ed618870b91732d3b5631713576b0c5c92d778969bd2a76c2dd6b3))
(br 61
(br 97
(k 4 7 0x1dc1c52610d9dc14ee485cf3f0b5738ee8f)
(br 85
(k 7 13 0x2522562a92cfc6b9729f14a5c9d6ef0872e5de29477ae5272429b242d73acef2d0435f2f74154a16a7693352c9c4d8b7090493b8b6d726a90bad2a0fb3d484529af05929210da3ebe5731f1de255366b84cdef0d3bd4a1b5722744ebe4ef848908f77c9dc9aa4299a7c899353de761ef5393bbcfb110fa5c8899f64a254a52e427d2d899f62226cb944ddb03)
(k 6 10 0x2d44a89d9dce720a739f56a39c1f53b9293b96c0d1b5ca7c818ee499ce2166f2470958829f35226a7c95cef91cf0311373bbd72d310e8982942d47d82ae4ee9f9d8631dc3ba7e4610e90ae5cebb)))
(br 71
(k 7 11 0x1362c5d65dc5c12aeb59c2c255de8b90d49458cb5116b8888ee5d2624d4d892c7c549274acb4175524ac441de7688be44b5d70b3e87b92b1f12d36a0a7b9dc3b9524a877bdd1336c454aab2c286875c14e24142d60a58cee4a3e4b388b0c07792a6dae0ee59a6d86e7)
(br 85
(br 62
(k 6 10 0x55d0b2264a9ef4125a9287cb5e0a172b6be5ee4b5254f5051f2f72dc7c4f5f24d5054f4da3dd134f552227410fd2b1126a7693e16992c4df30317293)
(k 7 11 0x13343d0920a12b0927681955da3b6824b4ed0ef9695616eb0d1768b586876b450da093323e99bb48f9b5f23dc3dcef334fb5c7b8f29684d4da8988b0c226ed44ae423f0526b4d36861aa443b448f8fe42dde6d9693b49d590c39f8f942eae69c144cdf261bde1aa5))
(k 7 12 0x2067bcec585351adcf1b1de7c873c6d0b3ad52d31ae35df20e78db5da21cf0d5a92d25a769af3f43d522370b4fb0c4393e49d26126ed61827d2a244953b50f0910e4f9262dae476b0e762e4c38589542c4a90eed25b0575acc3b50e2e443c244aa7a2d5ef3b13b81c4d3e1254acec43ae5ce09ac453f5b3b586bb)))))
(br 136
(br 71
(k 7 11 0x11ab32a4a2ac43e96658a445f9761de7d55c4c1deb3122bf8583791ab32ee2e3e52b3bcb16782e87b944369052a7d55c243dd097c92a548410db091f27d55b5c39da6414b16790921acf45d7e4b477c1477c4c86bdd56a51666b8b1738a528ab12fe2e4846d1f49d0fa46ace1ec3)
(br 61
(br 119
(k 6 10 0x10d0faa91a649d562acd3a29221a6a923e4294112d7bd3cb2ab3ec4c416068d87d7b9575152d898ab93a9427a829f69eb907d5f97614a6d2747ba4e44eae7d5587d2c41f52d95c140fb578dcf59f09)
(k 7 11 0x1132eca7b0c489095491f4354a4247ca1aa55d9092267d1278693512a38c363ea55587f61bdc5291f5890d3dc27af93e8952961b1f558851132373d849b44ed052069aa431b5c9f53ed71ae038cad0382c2552206d70db095886d29e4cd3f2b27af913a1b5172124253e0b035cb3c15252be4ba254911eea58687ca9430e367b93548496cae4e89aa4fabf))
(br 92
(k 7 10 0xf739df23de2e45dded31263191b43cf743896ac62e45d271ef4f73acc6b8b322dee21d1735c43a7a46e9ab387b0c4d85d22e849b48b58b3c1630f3de9a3dc90962cf2aea1bbe5a2163ddf2491ee5923e44dde878a7be4c37b9b459909779767aab)
(k 7 9 0xda4aa446793e379033e64a84b5c8795b8b9f2c309321d2224c9f13b4f9f49b0f79693b9ea1e121454267b0f10b4ae1e1f636bf236f761acc3e5ee779134d8f96b889bdc4864a9ec3d861ee89cb47c9864dcf61210f619af210d730e1e77cf435cc39ebdc8f93e34d5777c4cfaab))))
(br 141
(br 66
(k 7 11 0x9110373b5c909157bb0c6b86bbb4aa2072d20690bb52284ac43bd178488d25a3be7a76c2dd613b9ec249e9da45ddeeb4982fa773d4f875c3cf927a76c250e216bf27a3fc3c8abdc4f521abbb586b30e745cef6983de5b1729a8ba4c87a2e7ca1d6622e5361eb30fef96190940c9ec2ca6be59eb9)
(k 6 9 0x10b14a58b3c7787d16a912952a768319da9126ca567c7c8989b679ae0cf86b5c1170d0faf989b0d6a0cf86b5c869f2c358843562cf30d4ae7))
(k 7 12 0x4247cc4cfa4154a0b191a6c7d2961e43daeab1ae2cced87b0c868bf8492314a4dc7e0acf0b1488b1415134d889be5057591320acf2fd4a17e58c3c7761c5c0ed58a6e2e294b5898a29233b48461c4cd3868294b145b0c61ace1ee7))))))))
(br 93
(br 91
(br 77
(br 117
(k 6 8 0xcb7c9131bc89bb4fb5e8fb2426f81cbc9789d7ca5a2346f04ea04df2f81840cbc89a5e9c9bd7b17)
(br 132
(k 5 7 0x9d20e4f9a247df28d1a29113e4fc9f8391721b23454a0be63e95)
(k 7 11 0x5ab2cd1122bd40c2d5968197af91f22f4f9378955a83c97c6f1e66768c7c769035ac1c24aa6a360634a464cc1857a6b8391108d37907032f5f31721a1230d20a86a2315224f98b886a432d13a48c460e23691be5cec310d449073e481344619251a2b697c5d0330d3a20b1740c1de5e1bdce1de2f0d20a76af41be068fa2ed14887ca349089f9de1a68a4468a256b31)))
(br 78
(k 7 12 0x908db170953d89f2f488bbd1e3bc88af4de23e2e9113e7c9de11799a54998958fbe50e20a869dc1a4ee48c495df053da55230922e21c8f7c8e71131123dde25b1707b9a513114fb0c5e8f91f6bd24a37c0e5e08199608e37a8e97a44ee7b92c15de25e871de77149495233ba3e2eeb)
(k 7 10 0x2f5091da36a129513f23d1725a3ed7b2f24a8bbbd2aeb1113b43dcdf171dacb0da4a876a472d45ce2bd0e23b8388a2771a52b094886d22e7ba341b52d44888cec899ef17469a41d2914fe0e25b21123058b9dd869f)))
(br 115
(br 97
(k 5 7 0xf93a43e50e3e4ce3da74838869dc7ca1a8b799d2a512f43a0e10d979fc25f0d38a1de6a9)
(br 92
(k 6 10 0x43c889d210e74acc3ea564a10f0796a9424af943a744f56622f452d5f240dd216a76a22f965a6c4b5250fa76a1c43c860e1259d8369db354387d90c1d0f6587d14f3ec4441cfb2d13b81c95d29f)
(k 7 12 0x5d20e494b58197ae904fc8d2f868ed2d60e2f5211e4e987b2c4f84b1f4fe4384892d435254a9fc96a4a9f07d45cfe879d92f444f64951525e2cc775fc343e89b1fc38a1e2e10e5face4a4350f45cc5e613b81c95d2a5)))
(br 79
(br 101
(k 6 9 0x1054244157248e2684c3c245da1232520648e427d09236922ed8982760a6109d9a9214d6224849acce0a7d24a1ee2691bb5721f47f24421e1a2a49d9ac8e1307)
(br 116
(k 6 8 0x30c9687d5ec4c3b97b0f09ab0cd196c1c293253448197b1387896b0c5e986d183c1441cfa1f66d2747b935839f5728987d14b3506d2767d9ac1d8711)
(br 131
(br 56
(k 7 11 0x2353d0fa19d1a9ecec338fe11b1748cb46189521c918ff2d8488707f84a544d646f79d9dc26b2da59ee3dd7219c914bc9abdd863e517898951525d0fe7d23613111222e65e7b94d4b43dbb6270309110e7f9d85293d3e9b448ceda5a4626bd)
(k 7 11 0x4947d4c4929055a84d6770526677a0690c44fa76ae44ed230da5a964d224448c867d5ec4c3e85a9a52a4452348c249284e8fb1104ecd4d325276ef6191727b3b4b42452a771de43c8ba452b11849251f29b4252d0d3110912226d3eaf6268f))
(k 7 12 0x30c7cc4c8bc243b626bd212415de8790f3b8c31f2879a62f2511f848338fb570fa86d1d37898969dca7ae51326f097781f57b1312a3bd23097b891bdc26c7d24469a69f2136691f647170fa77921415138bb0c878f9779357b848a55138bc251f11))))
(br 95
(k 7 10 0x2ac84aa48d8a93be26849eea5109598a9978425524ea1e2e11744a227d424eb55a3c2cd4ae9043c5d3a21d521f4868f6911f23d95621e8759a547ca76123dc1124ad3cff1724a8ba129d9dc3b884acd0d3d91724b1f7ca1d4af3)
(br 119
(k 6 10 0x3ad2a3faac3ac3ae4b3b3b8773dcb944c4ec243b8ab7bb0e227b32c8b8839ef112230912d8b84acb60eeb5588b9dc96c1c4592d36c4441d1788a75868f)
(br 123
(k 7 12 0x47d171330d090be89848c252a21b113e4e3070719691b45e224550d45e5e45c7c8714362e68c4c275f2b98f8d14348f935889c61ef313a529e61169d2f44aace22e91134c51684b2c2d64622cb5798548fa48c462e2a488c8d1725a4b4cb4453a54bcc4a8a93eaae128f)
(k 7 10 0xb34ac240d3094a82f6272f0511a612954e8eb22f1313b3b83ecd6230954a1c16af925b17898b31dc6895259cb44aa2e275f31184bcc8b81dcfaa90ee95848979dc4bcee34c5dd6ab1f268a222aceec3)))))))
(br 105
(br 79
(br 107
(k 6 9 0x17487212b142c6c0fb214349a87dd34da24a7d4f5f285588849f66d024a673d7c9f42ae2622dee8f54c4416290c5c494fe45c160613a1ecfe36c152611713738ab45c84ac488bdd0aad)
(br 132
(k 6 12 0x113a3a76ef1de2a63e4f4ed42c6c82a5a1333e88da1cdaa92467a8b852c144f552870369f4919eac5de2272d1533d7bc4452a0a1b4b32221c4fea58b88525a4de06116a58bc45eead08746df2cb)
(k 7 11 0x11b86a06e71214155a74c5c739ee4148bbdd5a22f037487dbdc739ee8f04b26e0a1edeead1173f922e99da944391107d88ac4ad3381b65a55ba4444da0da85338854d94aad8b92d45c2b4ab8bba4548488fa7b5e95621a7b0f6a53e66622cab8bc45ee12396ba41167d7cb2c3e5da1c47d1f33345e221f27d65aa44550a4344f4faf965af42472d4953114d889b4fa2226d52ab5cf13)))
(br 85
(br 107
(k 6 9 0x10510b1321a25f174584e9171f24da2ad095478d121a958f91f24a689dc1bda2ad4e89323d5212d37c5c92be50b070979f67a29414b0d97be51627a97a1445a1227af73ea3d5311)
(br 103
(k 6 8 0x4142a60b090b11dea3cf612484b193c44858a5116b912d82bae2ee91664966211ea91fd2752849cf47f136855c8792c61307)
(k 7 11 0xef252669294b270859fc4c1f4d185bac2566a868aea1b237cc2419688cd4f944c84a0a7c90d44e22a547891c25132125ca271122244e2ee91097cb2d0ef719632d7210b1775856838d4d0983a9424e0eb911783bacfe42493a127b12f48e5a8882f497cb54a7f3886d1fceb42c1c84b2d0e1532524a7d2268382834593a2e22a520a83bac7c8a50faa988c251eef)))
(br 89
(br 103
(k 7 13 0x4250524e47e122e50926c7ca128742c6c2c477a1e1224e7b1093ed0e854d94b1112210e415154f52d0ff5f49cf6b94a87f2168f528951ce79244889fc90a0a8f24a0fe875c92a854dc1c39d2d5c8fb12d39d73074d845cdb1139d4ae9)
(k 6 11 0x84a550b14a20a8f8490e07f74a1e2ef714a20aa547a2e2131b1d645ceb5ec1c8493b5154b1143bbc7488788822e7956c3445dd303445074d9073a483a1c7b9d28f5291112a4dc1d72e7))
(br 77
(k 7 13 0x3ea5ea9226bd10723683a1d1e589051a32f48c294df1756b5c23e361234bca945c4d9622ea98888f11654b2c262a2b44f25483a8f3454588b9e4fead8685ca14e90262d13cd14de21a92a95313fab6061dcbd11e3f9f4255722457a6f83b9c0fb4e922bd26284aa60e1117daf413d178d9254f60ef927e8ba2283aa50a12741e4aa94780ba955cc5dd2cf)
(k 6 9 0x3ad093dc17a7cc4cfae704960aeb20ab916309778a92e5ce41d110fb3f9d68517a47a9423d4a27b1127b0720e8d94592a3e121da4251f1b75aa59e93)))))
(br 90
(br 91
(br 117
(k 7 12 0x47aac58a2682a4c4293b217493b90941474c552549a544153a4952a26c69227314250a24b1722692cfc44d568ba0a2ad17416932f20acf4991b20b1365be498a5292935262235d276ca48ba27051174695b259f93522e8299e1cc6f1de5f254e84d8ef1712b29496130304ac5e1220e81cbc55c4c27556959284f484c952a7713a65a3c89a462749192a4e0aef)
(br 123
(k 5 7 0x7b0f69d27c1967f4e81fcd641c5c7c8fb8ba153ec3)
(br 129
(k 7 12 0x27c9d2362c476a56122768bc95054ea442c4957c8e627445e4a86cfc9e34446a7c57e4a94a0a1be2e4165e4f8989fb447725e9fa7c2765e4a5174167e4f98882cc48fa2ef916245d294ac1e129b04a52a7b1624aa6dce26e2e27c9b236254aa8493133d3f4e9ee0ad7)
(k 7 12 0x45c35895869f6d70918292b0921a6b8f94358684873a74589dc5693a4dbe442d0d42536d139c9c33c4890533c67b5d2b3f3d817e7ec34989785d4163ed1115b3897c562e05f418f70d20b3d9fa55360d27389542a6c42b0d3e35c49cbccf033d27099f8c6f908f4fd36d1212ef22a86a46534ed4f4b14293144d094991321ad773a7ce620a4153ec313a1ad054f9594ab5c6893e4ac24ff1b))))
(br 107
(k 7 12 0x45e36e71dc568ad08f1bc4f1ad5b0d73a2c3592a22e1170d73c951e49473aa43da560e0d191a5e8ba150325ee756821b3f8d99c7f07f83aa486a0ad120a8b79a6c4790a23c4ed1f1715a23e0ed17581bc774a91f07019d2b0d8fbcdee3cc414414d31579c7d16ab0f739c8b87b82c0d5a0cf22cad86b9c4d606849ee858d89ac8c2433167a52e7242214e78d9fc4866a94a2f0307d1fc344f71f82bde0e9f)
(br 103
(k 6 10 0x254b121e27c9b9de938d99646cf31523bd3acb828939f4ab11e4f50a9f58c24255e6255056583dc1c45bcd6612acb5587b39d3eb9092c5d0b42445d270547877c1487a1282a4d96eb)
(br 79
(k 7 11 0x87c943de6a9ec1c7ba071310a15a858b87f40e0e9b07ba067d74ae4117ab8cf0f749214960e3a53d8d80e2ad82c944ed2a82a2f1b1174ed034ac1cf78493f39c46cf746ba572b30ad3a53312542a0a5253b74c6e2e494a69139492f8b9091f60aad07dc951b90a26858789dba50510a671053391342c3e0e117749dc4ed498a89aba44c5498ac6e2e455077ca15eec3)
(br 115
(k 7 11 0x43d150751ee7b47c340eaa6c347d47c4cb910f0ff0d4a898c3c3d8ea3fc35521fdf20c7213e458c35169b10343c2361ee912a234ad74c9d363a4f75cacc58a2a1e6495453b51e8b89a0e32c97bcc5684793cb165c9c22cb147c6e1a26c9792911a9ed359679a2c25ead0a99eb2d1632ca94d9fc275de59848c54b315b31163172427d45a3e1e0cb9089d2b62a32cad86a2deec3)
(k 7 12 0x54a6d091a20ee7d4262eeb10592839c2485a2eeb4aacc1d69340882c95663aceec310922a86a45e645c47bcd663cc7cb2d132e55621422e0a7cb2d86f70ad8b885c2485a2e82bad1e20aad1ee41cf78484bcf992a0a45e127d75a3d561dc93082bad1f0711321e75c1526ad6185c88dc2d05848f921e91c15d69321a7ca0a21f212c50549882a751ec31f23dc7f5c8f761aad96ef))))))
(br 84
(br 101
(br 97
(k 7 11 0xf945497a4f0d21f31105444f63ce2a7ca2c3ad26091be4eb0d1d67bc1516434939ef1104f66eeb1ee7b4590f49c14feef11107597c3516435ee44490c344f4f30f1278aa62f73fb9c84a0a4160e4dc9ea224c60a6741e1e9f)
(br 132
(k 7 9 0x1d655bbc858f922a7c87b98bcdee8f1f227b0b48e1e2449d9fe0e9f26a9685d23ef91370b1074de364a50b879ae7a12647937571264582ebe5373782819d229f1253ea6c1f4b6939d68f10f1de6e93a2d62cf)
(k 7 12 0x8b739ee7b33c92a4c7394d0f72b3e4739e67cbdcfa22c73833cf61e7d4fc4c11b43e7a5d41443ccf138387cc6d0f7391b43c42d1143e6a9fc9d9e22617b0f9889f8a91b44df2e710f9b83cc3dce2c50f4364ecf45a6c24a4960a93779031361dc5745c3c24b3723cfa07d2f4af3745c159eeb)))
(br 121
(br 95
(k 7 11 0xe74c486b5c88b0c9ba2f091869f8c3598e735c6ba3c30e56873988bc24223411a59e73b5c435224eb0cff1b11e4391184a2621d870f1311f2d744cfa2268acec3d8b11ecef2d44612266831fc8aa1a96a4586f7)
(br 103
(k 7 9 0x3ee5e73a94495378290d3e50f0921a93b5c968495629110d8d90d87a1e121fc39d272ea2d4ab3131828e735c495624ac9c424ee42c3ce64550d42486a1e8dcbc4de13053f931087c14bb3726e9796325255169b)
(k 7 12 0x84c3c1dd1147a262122622e9fcfa45a3d4a4c5132663f93187c250ef712a8792743dce23c8711e489153fc9c9a9114789bc44ff097bacc878851dc879354b623370ee4ce230d3f886a2c86cbc8aa1a25f0d87a1c889ee21c45bde1a7f73b0c839117ca361cf2f295160baa53f83dd0e45cbc4250da59ee7f61847a94444fa86be48f86d4392f47cee45886a233347bdd56d7)))
(br 86
(br 97
(br 79
(k 6 9 0x2130f1338487f9dbdc8b92141e36262811b61e931138b9ae43e0e41c3ee2f1b08b91a0e8ac3d0e22b0f22f1b5f9114b4a6c55ee85)
(br 95
(k 5 8 0x22e444e78a9f275a1c8588b96e5a1f47107d1c64e7b9ee22075869f31b445ce8b)
(k 7 11 0x88a2c22e87c260a933dc8a9363c9594c5eee70fe25ee745817cd70f49b5c1fe361372312b91a2e9327a8386d8ac461e22cf945c2ca921f47145c45ee1ef2f0f78aa221c61a7f11b2d89ea5e98d2433c4d364bd312cd170f7383e6965b05b39e4e999ec3e52316e86978a29c43f8b3878b67d88a2c43d0792a1282badde87)))
(k 7 10 0x938491775a3c22f117b93b20aeb7790f73a1c43d2f49897c6c91a5f0f25e8bbac75be50e1e48773884c450713397a2c45d0e1fdcf1b1f28ba27030d1424fb918fb22e22f74fb5c4791739d164c422d7af94f8e73dcf60fb1b43c4be2a3d9f28b43888a7c2ce768b9117ca1e1222ce70e78a9f287206399153e5169f6b87ca0a1155ebe50597a1dd6bf))
(br 131
(br 97
(k 6 8 0x126ef12643d36d70f73ae5e1da850e311136e78790f0919d956f73adde87055c461e44455cb5ee19c4853d88c3c7c9f655bdd0a9f)
(br 85
(k 7 11 0x11311f76a2309222d709d9389fa3e2623e88d05ae1da9aa149ec7c54cef9ec46125b19e0fb134fc0c4d51e8994a3ec215f20e3353be23094388727c4edf288a3daef705d988968ef7ba3c9390e445273edee715287106b27c5d3ecf452ce249dde8713d4b4fa25b1177bde127f10e24b053b876a15ae0fb3f20a1f67a794249f8f284bb51eeb)
(br 89
(k 7 12 0x1263d90e679fc4790e21c8f678cf495373108f3d9263bc3f9a27dc8d0e27a96a4a7d3459f270fe253230f73b45d1e236ef3dc388ef8890a7f43d0e1e43b4e60699d9c5111f2853f86987a1c42ac59f0910543876a1d1742d1eeb)
(k 7 10 0x24c979f28739c7692327e31ced1792a3c3ec76a6d0a0e78d9f673088a766b7b9fce29f08da0638cece63ec589ec87a066b848494718d9cdae2073b49c1ccf243d0f090fb87a06d7498ed10a7c9f5271ae9885d8488b9f6363b64e7f2424c5099ac3d36cf))))
(br 136
(br 71
(k 7 11 0x11746cf71de2fc52accab26e2e19e9107b9a55667a95163dc4b57e67cacef0ef5599f253ec9c3e445deea55fc4c46e2e1ee9f33cab4588b43d1b09dbe5134f956f73eb5c9aa7a1ef3516667c147bcb4878b3779ee1df1b67cf4e23e4ef22e7b9df2d0877791b3bd9e7ccf6c309)
(br 61
(k 7 11 0x10944c8fb3ce72262fc4dc43cacab90eef9eb3e124dc5fb9d871b19f0318612f45a950910eb308b2e9624350ec37787d26d0967886a5486a444b54d3e97a2461a8b5fc9c0f93bd0e3fc24438fea555890a673d424998fea50bd89a7673a457e10f2f09143bbc214be22ce248dde7f0fa48afd86f7)
(br 97
(k 6 9 0xd739c8bafc778b35fc9c6b843acd7f1b077b9e7a117212753d13abf8a8872fce759c3c536922766a96844ddf231667c9f5091de59a467af7)
(k 7 9 0x1ceb32fc22d1749536cf17f131de4b53d7b896a7a8712d43bbd6610eb35f92517e58db45f9632d0ab4ae1e4ae364dc8777cf59f0921e7b95627b1b3dd3e4bce71097ba7e2a1ee9f1160faab7bcf5f2236fb10f1354fc6e7b0913e4d9567d1252fc87a373d2e84fafd2f21f3d3ea2d9ed7))))
(br 141
(br 71
(k 7 9 0x10b25a86c5cf70f74f92f43a164ed0949e2e2951373afc769252fe2e45d3b2153e1a245c35ced7073c2c979370d9889ec2c3448b52c364e1a248516e76b90b415d621a21e7a7127aef0fa0d2bf7ca4682c9612cf)
(k 7 10 0x11777a1c338a4c8d0e5352d3ee2e43c8b9fc8a9157ca7dee22a7b9fd0f73b0c4bd0e7388b1174be2a9b6187dc5c84c8d3ed713e5352d619093ac4593ec38587d22cc373afc2164953d87cc53643cf90f99ba2e9b07d3b536571f676a1dd61da929f69b27dae09f3888777a173d03dcd49f9ebb612cf))
(k 6 9 0x84a268b9ae8b0bf2adf26784d916f98bc9c45d054255649d2f5f917425ae2ae5262f050bf8fc259eeb157526464be2e45d7e5993e3b4769091f4ed42d5c1e485988d73acd252d247687791c7d570f)))))))
(br 78
(br 91
(br 117
(br 139
(k 7 10 0x4bc488855ea830708783a274d07f2286f978a79fd1a81ba49092a4de5e25a3b9bdd31512a3ec42c1c61d36421574287f5ed3e5f3507f5e8ee24c8f1bc77859494c5f261c140fe6b0372f8cf2d8de9b408693e52a1e48f2428293f40dd34d3b83f9154130c44eae81be4c725)
(k 7 10 0xbd4241358dbbe130b206778ef40e5e25f030771232da44f6ef9292510392bbe1224d2548d8705077cce268490940e6a40cc34260a0779b87793d240d25cd366e97af62a1de9fc25131133193f18cef49915424ef571278aa274919e97c0e4af9))
(br 129
(k 7 12 0x45c45cee1ed2b25111414f65343dc450592a2f13091898f97d9311f22247b3e62698ccc86a4a89a629137a6c9aa0a4847f26e2e7d91f0e69f33c4d8f7330e639cee9119e5b083ced27299fe4ab924a19e2fe9b257ca0a26a90bec37a6e2ed7077679257ca6227c731dc7ca6c9aa0a7b9988d0e69320a7b368cf45c1ed2a67c442564a4959e98c15220f69533d1724af91257c8953dc14ff09)
(br 123
(k 7 10 0x7daf5172668b81ee233345d231315345d7a7c90545dde2f4f93f87f1cd3eb9087348f61a4854f917445de1ac7b12aab7cc2449c7b738fb1f67f8b91b063739ec4c6b6565274c6925c9fdf219491a965b222cb222919edde035cecfb8b8891fe22691122fa153ec3)
(br 63
(k 7 13 0x1050f929c1d17276fb0484f9929ae0e1ae1a8b8f97db5c2fc9532d2386a2e0d63bc94952e5f30922ec30fb6b85d1ec358d74aa7c82a6a9289a9452a41572f9848799ce8bc349f0b94462e73be5871b1f65e8fb424c3868b9172fb12646d2a3bc2427b0df246c8a9f2fb2ac16cfb40b0e2f27)
(k 7 12 0x17ec31dc8593623c7b42cda3bbe48891343666bd0d708521df2b99992235c9326e2e22f2735df63bc9f0f645e2a1ec47e1a877ca56122fd1727e5fbe445d059797e9f6189f35c7c8f977c4c7cc941a5f242d1177c242f97e23cbf7c905222bf4fb0ce71b)))))
(br 85
(br 117
(k 6 10 0x1172428589087792c14f6ef20e8b92d20a7b4390f1f2671414be2e6891f7c97dae20aef25f031258fbe57ead1150ef218590b21e85b441a50b4be2a4bc6943e4a25aa494c6782c5d9ee9)
(br 123
(k 7 11 0x1111df0712af30ef3fb2c889e63a49ec453f1309f3be22798e93ce2e27b1141ca7bcdf21f31112a7cbcc4a9df071decb84a1c2f5e63bc7f3da9445cf9428ef27e0e21b2d7987f2fc2fe268b2269f10e3f9074bcde48cf941d0a1fcf6ef888888feef65b0c4bdf20f69527c47cde47ccef983889a2af906d4ce1b2d1412d86d4582e95b0d99c7de6d7)
(br 135
(k 6 10 0x3459ee91a29b49c15a8b414f343c4c91a0aab89f839e6255174d4ef888ef20a9aa7d970913e41dde20e9f15a83bbe220812627d33a7d96c310545d5ad7)
(k 7 11 0x84a27691872112f45e421134163f6979b5c2fdf22fccf889e61ae50d2f5fab489bccda17e45daead90c9c30d7e678f910d8fbcdaf330c38b861c44f333c61a131714a32e1307998868c388a0e2b4cb84bbc3e55abf939fc6797e32e0a20e3e57e67899361ed4b03))))
(br 95
(br 86
(k 7 13 0x2066f39c82a167ca2e7b9ce9f1ce932368792f3e516870499b6164f89324e8710e797cc2422cde3e473a2d0e22c979ce6d1028192f20516f94984846d8ba0a8b1f2734fb5c499ce3dc989fe2e415112b2e710f408da44c5d161171723687a4c8da1e7b87bc85098ac453e4bc73a22897784396c7f08193845a1d178da4c7ba3622f2710e9dab31b3fb9df2c31863e50eeb)
(k 6 10 0x3dd0627298a4af92f4fe1dc499cf2527cbd748799279587f9dc943cdee46d25224fe75be473a1e7ba7c20d138baf51ea5))
(br 97
(br 86
(br 79
(k 6 9 0x41d0f07f9dbdc8387dc862e0fb8bc6c8ba230f438f90a32d10f1fe9b157ba1420b178d94d45d0587a4c8383fc161ecb)
(k 7 12 0x56c92b448899645cf922a45e5ad122265a2d0ef706d1137cccd1621dee3450d4be1e3dcd11598abe4206b30d3fb9c45c86b9c87a4d02089a2af743d0e8521e434fee724da222e8521e9308786a1ee745b5c89a1e43c8b3ad1e4347bc4517127053f8849fc3da468390d22c84a1a7f7cc9c41e5a22e2265bdc91a5645c3c83a1282bad0eef))
(k 7 10 0xac9fd16e71117b9ce22dae7b1a239e1a435113ac73a2e2e445de0da99a1ee78983be1f111d707116d782a3c21d966b8851fcd70fee77c8871ec43c1c3de22117373de0a1ef114150ecb77882c3d3eb9))
(br 101
(k 7 10 0x8b0eb779ce438416067d10f094fab406945af59e10f3ae4a485165eb3c42d0584bbd2639c3be662427d839231df05849fc7394f3fc3c888cf92833d3d099a93133e0b0322282899a12876786787a2d3eb9)
(br 103
(k 7 11 0x22dd222c74c9d1ea53ac7c884a0b3949481a4f113d85e90f45a1c34a54849e50a20aeb1f645c84459d7170eb82af5d245cf911782af42367f3adf23ed7a2368745a141fceb7c883cccfb5e9ed3624273c6c92c0c3ed0939e361f72141607111174863687ba53eb9)
(k 6 10 0x9dc9606e7206f9414f7073cc45ce740cde1e6f939d164bc7b26645dd681be486a0687b9da221d213e51721296a2a91bdc931138b87b46c84d5e0b031163fb9d3ead)))))))
(k 7 9 0x1da95196bd1ae679055f8cf65ac420eef6197ea517e17f0b45d1e7488722e859868f83acc8ba1622e7f768b327aef27a425179683dcb52176a55622cc1be5b1710b4bc4a91a6f96c0c5990306f9cc5d2aed117899173784ac55f64a442c4c97c85da0f6ed25e6f82af536b7))))))))
(br 118
(br 92
(br 91
(br 99
(br 143
(k 7 10 0x13512f4e4ca4ac7419f2f8188b9e60f25091418e23d8ea15b313cc144ec456774b8388b9324ac76161633b42e0b3f07581a0a41c4ac169640d051464a875254f3074d8519d45260e9585cb428cea82882a169dcfd074552b09)
(k 7 9 0x4b4fb4c44ac241552625e551e60633c752565b2509fcee1649c4ab3c98cbe071d13f4be1628c4956695838bd7dc544a84b52b594143ace6419314dcbe06047979d43f8f2954989f3e43ad01aa8799888aa547935cbc0554a8f26b9787998c157b17))
(br 81
(br 94
(k 6 9 0x5f1953b3120a9689f2fc4ecbe631326a2447920a9d989052565b17059a565a2ce0a9a93598c6c988a7bed319384ccc65e5244ccc60f151074c60a1d49596a2b1f)
(k 7 13 0x4251f1b42fe628f84be635536873c95f22649aa2a92c5c4993181881a3e659ac153e9d23642d131cf1b1f71511549455a772d1cf1b6bc1da21dc93aadf241ce7598b312f8ebee06475254547724a9ca4c8ea4a20e75becb39aa130320e1a64b2d8b90923645e1296acc14f3d923619692d2764b0706db089d92be48da123e51792c563e95))
(br 75
(k 7 10 0x46ceb0cb3ae4a45d1f82c0c1fceb44be4455053883fc951523f053cb444f446d66b19a8b38a93d23e4fc4e4a8d089c95f22fd1517e3ae27252061ee3f054fa7489a4e8b91726f038d8cb23a32e4f4124e8bd5ece45c678ff03928899138db9d173581fcb72d45c3fc0ce75994123a1a3410f3498aab482a3a17f414f6124fca7c1e5b6109fc760645e133920e246268291381c963e95)
(br 78
(br 129
(k 7 11 0x33ceb968cf9c9132fd2f9892f26636c74cb5523e9c94347e5a3e4cf8ea5416cf63991f9c83fafd33351d689a3e17f1747e6305089a54f60eef91f6954888f92f414bf989dc3da54b617f312764753ba59316596417e637c92afb3f83c85b4acbd0513f132fdd725)
(k 7 10 0x2272502465f0b98af424d354f9354c439ce62dc95f23e50141420b3f33eaa19662735ec6c7da36236938b893a2a98c2c93a370123e4ee37055e82ea548dc95f27f1318d9079284fa4c4be0a4164a778b915227257c88da27551614acb53511798c141dc6b4cc557aeb))
(k 5 6 0x2cd0324af925a45e7240ccb92a5426c95969133ed318a95522eb30738bcc60abd)))))
(br 81
(br 133
(k 7 13 0xb32548f91b26275ce62e4c48fa627944e0e9f25aa78f94541e51b5ea07313ee5e262d10febd2ce0e2ce1ea71174f89d116751b60632c5693b2f7c8a71d687d1c7ca2b17273275e8fb4aafc4a81372f9892f4e64ebd2731f4590f47e1211f2fd12752565a3ec2f55b3123f073cb1c47d2e83966194639d48dad662e7)
(br 77
(k 6 8 0x25413abd978d11dc1a53abd8ba9c4263e22a7cc7c8f9032f61e7b978bd8bb1c1d5f26883e63e7563907262f95e87cc7d2a24b0f25a84c7d66e7)
(br 63
(k 7 11 0x41d0f24e22ad12f61e2628fd4e0eab1033e64e8384a91f68a4daf3b098cd60e21e7d8f7032f54e22af921e8faf57f2f12a21e7dc0c7caf46f5383aa2c6d25482a2abd109a1a4ef95f8f91d6689f23e52a936b8652d46ba543689d3282ce567d95d2b354fc5c4269a4245a8eb039891f0ea5acc48b9a2d78385dc5c989af0722e9381ec3d924514ad0e3f0923e9287598c6df2e7)
(k 7 10 0x8b9a2d725ec724ae722e3e5ae6397c2f62e2ccf97392522e9dc558e6f08924d8e20b2f45d16415155eafc23f0315ac7a48bf2b45157546ceae77c86bc9449c55a20bf98c557b2720a328ea29c59b5ce727d6b35))))
(br 101
(br 103
(k 6 10 0x5fcd60623e8da7e0a469034aa5c1fc8d93193af48da4ed183846cfe75af45e8eb4fcd60a25c9ac7c4ac7441cfe7592e5fc9418d7f2781a744148ec0d2ab5)
(k 7 12 0x25a3e93f8fa544ac0c8992a82b44af93540c4389a9f69e7f11a46d2547e6aeb4e843a350b133439336190575cd52e2473511321d2f45443cd51b3115f96a4a8294f3ad1b48e6a7d5da7c85885af64e7589f42e0627d7647d2712a9389f81c2d2ebf09f8d85fc2d0941cfe3e56a226f9226d12361f51f83a1684a552e4243ea630713183be576e7))
(br 86
(br 99
(k 7 10 0x212871074b87f20a751e5370b12e27a82c249193d4bd053d9e5364d23e12ebf8b819c794dcbcf625f313e50e1375f22e41cf93ae5f5126297c2d3f03097a2c254fe3c8eb0e23ccc5170b8281ed364f9fc870fe95055388ea4aa2e2abd15112b091e50e1ed0b4f84a903979ec849fc80a4a989e53610f9ec952ee7)
(k 7 11 0x7cafc6b92743c93be57e9312f414fe878439267f1d70b5fc0c2563a17f031370f20e30df29797e7f92b9c3461e34495838689f3276b879c2d7e2fc9f2265f8bf8abe482b45262369f34495738b1414828a49a24ac3e4a4960eab12a92afe06970a7819f21131f35d2a20f0339d3eb5))
(br 121
(k 7 11 0xb547c67867cec9aa2a92c7d2e9511f9aa1e458235af3f20b1f2928fc3d2e24b0743d76b319e5d887c4c9f99f0113647cfb054bb448799e5faf45392a26482a2a84a16979d824ab13dc9c3e9c452e4a49e1e2c47184a3493a2a9c8bf2cce24cc2d262657ac7)
(br 76
(br 151
(k 7 11 0x27c40cbd4f8bd07f43c0d4e07f98a4a24f3f13eeb9ac0c829273ae6a42e2abd5fa7467822e6b9ac0d3eb517e0fe951d683d7c75a0e2fe63354f88ea4a9573aec85898c2e0a35d154945d24a8aafc8587d35d1f4c66b052a91743d0724b0317621c8aa55374312a26ceb5e87d17f3181a3f3533898af485c7d16c7)
(k 7 9 0x12e4e90f4158f1f1666892a10f3dc158e9318e8b84eb442a9769587b9c0aa956389f89855274955f91718e7b08b954989d69d9aa7e0b031052f53e539ae21c49a559e2ec4fad468c945da55cf1b24a1035d8d14ec948bc550e2d49f31cd118ebd8293919e6bcd53d1cebb09f47d364249fc9cfe0939fa1335297252ab1d2b07))
(br 56
(k 7 12 0x20a5ea7c25e2068787a354e12f9896725061ccd0f1b50f350e79a9f53ebb0d74562622f15438f94d447d2d9a9354f8abd85a3053ea5c29697a2e9dc94f21314daf41ed0b4b90b4f9f60ac72264d4b1d253f244c727e0ab5)
(k 7 11 0x6190317a9b67898b443faf421e6a92c0d4e3ac4d65e829fd0b4fa7489a0a1aeab33d2ab520a254859f5566b8b51f4d161a5c598c643d0e1668d254fe29c7fa1843be4d125c9d254b327e6abb09f24a494f29b9789f07e3783f3f99eb3096af4cf494aa4ba6d2a2768d13b46c944b5252aa5562254790fa3ccd48fc2e0ac7))))))))
(br 107
(br 86
(br 115
(br 135
(k 6 9 0x11513651c5c5192e454974d92f4589b25c4da8c4be2a28e9a8b93c3422d2a2469b4b88751acc4d88d49c46e7a9b4b88aa6c8d1ec598f68aa1d46d10950fe3aad54586845936b594822e1a95cbe2aa9)
(br 131
(k 5 7 0x4a8955a9527f11a5493697071438fe255152084f8ff4b46e6247d0d45e12a3)
(k 7 11 0x4cc9712792a8c999274ccfe4c52551c5c2672f4592e51c544b88a91654c4d175184ba2aa98d88f26c46d2a7f2264d97e5aa2c9704b9d9368d9163da8e4e0d69711b4a85f23eae5b2265492f4589f4e445cbcf34527a2b31b4a9fc9d92f4ee2622b3b1d49f8d9152ce2ea369c3491a1a49c8b25ca37c9438b86994748d4d2564f0d45e3709)))
(br 73
(br 105
(k 6 8 0x25690a7f3b45c4fe762265e2c48aa8e2e22a1fe47258fc3428c958fc244f88b0f6d12632509f22e8a98cbe3e2871f27eb11d69f4be2f05)
(k 7 12 0x5f92a45c8b908bf3fc9c3f9370f24e45d3622e97a7d6eeb12f358f34bd2a1cc3fa564e2565b2daa29448b91361895c4e5f1541c3f8ceb38784f92a43a8b2512345d3b92a0e97c550975aa45fa0a43c3cd2559ac51a54a4e9722e47d0f17e3e50d2fc9d16848f34ec2932b54d3b75c5cfe45c8b9e68b4251a45c759f28b42552a3))
(br 66
(br 164
(k 6 9 0x4845b93f151568ba5e50cb725e9b24697b4e0b4525e48e4a45c9dc1cf98a95412e7592f6389f1ed47251a2638a38bc560e13eeb31c55a5e4fa8c978794fb4e0b31)
(k 7 12 0x89c846196e5593e1f27d1f331838d12a52f87c94243459192597a631513e1a723638a334da3052369195227a952369f95827e273d455f30913913f82a13451137cc76c24244fc143e61282cdc8ea1295242689f3139e90748482cdc689f31398898c1c98c148ea62f992c7c47525759214c4d18a9312723ea63258382ccc7b6c84951464bc7b69b460a47449cfa31ca38ba2725455f33b))
(br 38
(k 6 9 0x1fc4387b12f3d9e536c71154256e10946acd0e2127ca1d36a92361a6639ee461e41552b2734d564545579a5c21295ae895cbcab3cc69a13178aa8c234822a8c79888d1ee12b5)
(k 7 11 0xb331ca19e68b2a4409527ca0a7111a514ea5a8a341cf38a8d3829452d43cd47151470538d243d9662a5162a53623454a1c799568b518751f48d4b8a912e51b44799563da2d3b2515615679a2d17518a94bc4c559e63e4f23f89d2a50e5550d5743da7475ad4aa91741cf3a4c548225f4948529282aaa931522e87a0f6d2a8698f94fd174ec95434be3a4ac51be4a1d1cb727317139b0c8e1295)))))
(br 91
(br 105
(br 74
(k 7 11 0x8e9f229282c95d622b0d9dc5c39df20ee9d1e4912167e1eceb97c4c25f4b22a9fcee0a4ed3f4561b1f0f98684e692eb8b9494962afb27e45447cfe1a4065a22ad145c9ea033f4293f4249dc363e2769fc35cf1b)
(k 6 8 0x898a4c5d1af920a44df28922e8d8855491b2368559c0424d5245c73c6c7c8f645d67254684ecb28f1dc45cee894ec3424d520f70d415221f71744d1b2763d9667cc951a2370122afb11b48c150ad1))
(br 81
(br 104
(k 7 10 0x25a8dcd48fa2e3c9132630745e5a47ce78dc943491345ce747cce44c8aa4b072771747cf2454f907b48c1e5a20e678b72d47c4fb9e36952268aa2e27d173c93107b839a483a0a919689f4c48b99e33d15549a48b93e3da463685)
(k 7 11 0x2cc1a62e42aa446be44d60e8290559889a15f28911346e428b8eb22ecf5488ba368559c044be969389f3c88f9c6121129f1ce8982ec4d12774e8e78dc34293157d9058f8f98984ea5b3525a92be60e49c2972f49eea792268f92f47e961de664953993a761a4948d2a32f4751f082454d34924b2d8b92506980c851719e8f84f27dcf0d8d87ccf473c3420f3d1f33986c7e1295))
(br 117
(k 6 9 0x13b4b45250aa91054e90a599137ca241dc2a8ea932268da428554c04909095496a474692ae9daa43e517969059da464a24aa924f354860241d1524241e2a92a74415158bad69295)
(k 7 12 0x1de1a9d2a483a1a2a6761f283aa43b8934aa75f623f0d079aa4d70702fcee4552a9d8689d0d6a983cec404954ebee667f0e786901448e71ce7f1158ba7e5b4a8e740447ce786a2e19e7b9f886b9cfe955a89123e23c8373c34348b342c04455061092467e59c7c8539cfe950aba14e739848a14953fb45531b))))
(br 81
(br 74
(br 85
(k 6 10 0x10492c750921a7983bb450d83a4b2720a8a8828e882c952284d0c12307a992511f48a131533c24ea63bc1e8224b0d7caa489a2e4348ac963ed3)
(k 7 12 0x277071098aa0ef310d4da3a2128514941c9734c7de62347f4f88ea1446952696784dc351511d8092786b3c56d1526acf86c6c2370d3491784c1dceb511b34d3e23e83d2d0f6787f10d8dc7de645d0f0cfa5a770773acc87a2a1a60a4d4f3808b6d5e4a21ecf39c84bccfe33c34bcd52bf))
(br 104
(k 6 10 0x20e8511b9a92d0cfa5c7c83a1ee792834e0b1f25a27da7171014fc6c4ec7b96a370711b679cf0f42acc47ceeab)
(br 68
(k 6 10 0x2fc0d33d9350ab30e78b90759ad4979ce4f88534c93a3669cec5ab9e2e2d48da15662158f0108b46c8fc9c87a3622e4ee75a8678f622d1b73ad4fe166b54d834a6307166f346d1a235a70d)
(k 7 10 0x24448aa422e9154a1441d0f73a345996a0f6b1132b54d9071ceb34689f3e492acda619e26a2673aa48f9ce8d11b9d8b341c34b3e3e26c9ca4f0924e33e5e8b0cf4593f1b73ad4e30d084aa4ea34cc72cca942884aa43d91b46acd6a212349cea92344f99e26a45e4a691279ac25528508ec5c9f42845b3d0773ad4e239ccf19e41dcf170b12d61a77033d6b2f73a2c41e6a69a7c58b1ccb01))))
(br 121
(br 99
(k 7 10 0x10a4fc9eaa63d9fd2a27e96a549fc350946acc4352e4050ab520e84a0207d92c1d094351ab122a0d72d4560e12a25f3b3ec1e4a24b07688fb8085b52b3f11e5fa5e2345f9d4959f89519c8f1c4d33b12f1239da573f4aa4e1aa9)
(br 84
(k 7 10 0x11a34c540b6971fe5a25e2b0722a1fe0f250951572d29655c960ed117e4590733e4e4fd09485134b92d166858dc0433d7e24c2cccf9fc7d16484cf2fd1f24299a4619e44d1a5b9d9260e2692c63f3f4b8b333c234b14bc7e370d)
(k 6 10 0x46936b12ac23e9fa549b1a226c554ac9d5624e955882ad2b3512a58a3411a859fa3f1b59a5c2370542419e4e458b39fd252a26cb38089b27e9705652b354b84ba2d1b4dc7e1ab5)))
(br 131
(br 84
(br 74
(k 5 10 0x8559a1c24697a529ac3d36e7042c6d66cf0b3879d605b9dc352363a4ca08b61dd2e2c5d6ab)
(k 7 12 0x1a4911d49f8872c66a27c872adf221c4b98ec31d6ab33e761668733c9f27a4fe96ab8f83fbe44fb1e5a7d1252d51e3e8e7494638e7439d4b538c344bc75a1cb19a89fced2d9284db9d6a31d091f4ab98f2d0d255cfb25246978739570f3ad0e1664f9567d58cd50b010eb21e6a8a913928c74d4348979876948c9497c550ad1))
(br 90
(k 7 10 0x9faccc708539d3e21442c156626c8563c0446a4e0eeb14148f23e73a653626c9fa361dd1f46d370538c345588f89773a4f0d1664f85555d24e21664b8ab6d4251a0f6b327cfe4ec524e24cc7c4fa144a61e8db9d3695)
(k 7 10 0x344276a9c9da24ebac49e1a7c9a2214424553b9c49b2823d93b54c3890b5f7cc9d2a9704aa6d3a4349391a4da552e12542a4c495014298c45d2a2769392a358eb124a4a84ca34809019ea0a40562850ebaf8b67389b0eb16d15afcd50a954b9050974291ab115f3f87f0fe7b9186f8ba558eb3)))
(br 141
(k 7 11 0x10158cb4688548954bc35622542256223acf4ac356ae704da55ce9912a09592a02d34f84d53e4da556a40480a7cc354891a2f2522ed1424698cf4889a8871ec9f69a567a68c145a87ba1846b3d5245d3f69c056685)
(k 7 12 0x27410b136984f9f269a1522ab04ed2246a552e2148ba358eb12026893a1a4914a887a450a4b4639d6898872accf86cecfaa924e91a261ec215671d2461e2ac9f24eae1d645d0569aacb39d867c3c344a975871255164152e485a6ab12e2347b63923878c727e90b4e0ab38f869acdce21e31ceb80849b1e1aa913e0eb3b9cf011cf0d4dad65e99)))))))
(br 97
(br 115
(br 135
(k 7 9 0x344275a231d625a88b59a3c43486a6d52598a968c1c0ea3ecd552163250a9236962d6570159b044d96a08fa6c9d16524b559925455a21d51528a8a8f27f10d1172ba2a2a875482532b46a3c48e864f4799291597a6d8ead)
(k 7 12 0x166c1274ad43c0480c240ff271622a52743b1d5a163270fe4bcfd970d24a2aa98be61215a549741fd5a54a1c92891328409168f5aac61b1b0c1080a1b2747ad499829ab547be423d6b0d93ab44357ea94587c9a286d3c2247d7c8246be5ac6e1a8f4bc4c47a7e15a8986358be4a9346363e497c357707))
(br 99
(br 86
(k 6 7 0x10512f4d91f0b13624a7d47c1c7da0a4dd3d8588f20a9f83d5c41531858a189b35929485665587882cc60f49)
(br 66
(k 6 8 0x16e41d673120a2a4b387897a6cb31223eaa4b183c948384fc1c4fc2d6e21687bcc3e87d82c1d52d1)
(k 7 11 0x60aa486854bce164c55983a34163274c60eb511a5890d5a907097c1d1ab720e20e60c365eb54d85b9e68392f305370d2160929de7f0d79841cbe0ed154cec405521e63cda30b11268c1d1a14e60c2c9aa0a4ed272a4f992c1cfb2d21e1399f8894165f0b5b81627d12f44ad6763ac2c202b5a4c3d824945a9532f11a4956e549e40c193cee1a4ee4ab10d1549015ac160e93)))
(br 131
(br 79
(k 6 10 0x971a2bb26a68bac113aba34b55d925759dc87913091acc16362a4b52b52f1524fd5b0575a4c569a22d50b16b35339351567dd24d1878d14b892cd456d24d175a1444d3320ab74b9d6cb)
(k 7 11 0x4ba4ccb16a4b884a3d3f5d9dc538b12d51e14e5ba7447ad6360b53ba3d761c45aa4a58a24559f52ef914924d5a4bc5690586cfc86c3d4ea914e4788529e1e2a49124a2d6928f7583ea1442ac4449491c50a3ec152eb30a74e88da1ea75484b51aa70a74951aa92757605bcfe623ec4c1dc7d54c152ed1))
(k 7 12 0x4143ad5aa917613e9332e370d09327e362268d5db4413b0d162226854e96a8913aad7c8a4c347d92f4fd26ad5483ee2a4baa5a32705bcfd333ac32e1a2dc458fead7cc9d3a4349d214f31d693ab552bf044e429ea7d5a12124675cd52eb311e59a7e4a10e4bacc59a24548b34fab6921d6a92cc9768859c948f16653b04599294153e434eb252438873a8849d60aa754ab5270f))))
(br 117
(br 91
(br 86
(br 94
(k 5 8 0x8d9151d48597a4c3c898a5e9327d0a42d173fb4c10f318b842a6c7da5642255494c62ac7)
(br 129
(k 6 10 0xfb90c9c82c5c0f698c4d052f895414ff3f20e4e521495318ba7c908952a64ebf03ecf649aa68a274c71ee3a13e4d89f3cb1e632f)
(k 7 11 0x48490b1c2c51d318f62b31743a5410190a1caa84aa444e7e495317c9251f3318bd5c4a9526393ea19075992520f152a8b31364790ec720e1e62e9f98d242033f549f212554cfe0e24a90aa4f9979251054f8b529a857ccc442d2f5488ed55254acec9796225616495314f842cc5f3498ba4ccb)))
(br 74
(br 146
(k 6 9 0x1279dc0ca393f9dc1c292fb90a27171053c9474e91345c59c1c83a2efb10745df645d67032adb43ee766589722e1f67b97956071d20e8b90740d662428bcec2ac0df691)
(br 128
(k 6 9 0x1548f25a0d6bd40e5f13216939051ac553ee5f2109fb3e431b2528dc2431e4e0a3679ee068d8cf21c156066510e679ee5f1d)
(k 7 11 0x4fd0925f1313993a5f0b13f8d8692465a2771b84c1c3f8e23c9434284bca2852169793e794d865cbd0e4a52120f150e25a9214e9154e4f36d2085fa5f0345d0b25f132724b515b3915a191559c1c485398b8378fe4fc1e2afb2a88b92f89cb43ed4381a172106f27c8f83c54d349)))
(br 128
(k 7 11 0x2744bd3a51a245a5575be629b1324dd2f4eafc12198c0d328282166292c0e0e9f1254696a1a50a2067524293a4a855faa442d1d4284f4a4a6b2f60a14b54d840e3b2f48512c708597f371534fe4a8dc1d0ab309386597a6cbf4e8554d5210ff314c8691365fcc413f318989f8d9c44f89aa757e4851b4d9950abd)
(br 68
(k 7 11 0x65c15070ee4995742c5c4162e28d0583acc4be1683b1c2d485898b52162ef9083c4d059f9170be65c859e13b37217275f86090a9d1364ecdc378a35fc4c4eb2e5f0303ba747da162e14682c5c4150b075991725f076392f25f1325a429494ec5df21f3314749151441d212632f639464ba345198e752262fcc69f9174f89f2268297e63bca760725)
(k 6 8 0x31c34922a91f227e0631cf9478a359a344bd8e4f9172929ac1d6633c4fcbcb325e89a3df21a441d61349f2b32fd5285)))))
(br 103
(br 81
(k 7 9 0x1172a447be50320a878b526ac11832581a248b8a9348a926c96a2a698f89723f0f9e881a4487a3e40e4ebf92a542f6360958197b4387847a54a90c14497e4ac0c87a36bd93c0411543e864d5158f9c480a1e8ba6d7ad1)
(k 7 9 0x10120234d2b1b20a80b2c18e8f32e0205581c7482a031b32d2ab51322fd0a4e86992734d228f4a849e06bf60aac51521808d18d88d93597a148f045a161ebf6083e86b6887d4a8552067d5fa6447cfa2067d5fb047da021f51782a3e4aa9))
(br 95
(br 133
(k 6 7 0x13118e10a4c57a8b9bab425546263270ab1f56ce44c81f58e7b0bd63a7d5a49c485275ecc440c42af6024a9a5472f)
(k 7 11 0xf9928952a6131f0f95688eab60680c9c28f0f47e4a6594715a3ec7d529f0f940d829281547d929dc0aa3ec966a0ee438fb2554d1e1e2b4a992a2b4a381856a75f21f553251f24044c47da9c9606c193aac4e863903a89fc7c98e226aaa760727568ad2862f66a262bd93a8cf6264bd4f84ed1f40cfb2528b0110a5ea06ad0fa43d054a85ec3d154155a10b45809ec40cfa808bd22b5f56a7d532f))
(br 99
(br 86
(br 94
(k 6 9 0x10545c8fa870b04ac5505404f643cbc82a2e47e1649d3d2d691a1c9ba46699ee5e9b03ccc616263178293145d1523e8a90191d7c98b4c47e7b0b979174560e9f)
(k 7 11 0x8aa12871094752b0b12f3d88f25c1ed6a4aa6e164951528709439345889b2c60a23e9b09b8f8fe202a4ac51e63859051218fc2c535054dcbcf648d1f0c147c5c8aa0282cbd0e22e97a1683cc4829318b91783a175711783890d24b1256171f4fa148b91f4b92f3d890c7c287373dcbd0e2a32521684a4b1f41c8ea164051daf93141cbd3f03))
(k 7 11 0x10354b4455d035490b475035a9311f57b0103e51e82c5d664044f87d97c0c40cfb0512f8a8f98ba0a8f54c9445c37a3e47c2d2a11a9508d4ac5c8292d47d2b0b59880a2b0b08f979ec809a247c8f4aa4d5212d8ba55015884ac0c10b253e88568aa44a494c7d2ab52c44b48fcd50b4aaf53f070875987510e7d2162067d23e5f0154824e91a3d2f49c0562c1))
(br 131
(br 79
(br 133
(k 5 9 0x4b62ad151949829c48a8a4a5e5a954041139faf6628f84aaf42a9223ea165aab)
(k 7 12 0x2748b89359a548188acbd96ad10324acb5d9292024aa4b4712a92c5d668d156598955e9292f50315a98c5d6a45d769b1a21033e90aab92aa4146d14e96a2752a1f43da56061464ea557a26c4a95480a4a7d42824a54254aaafa14214714aad4a9a8d660a38ba54979dc0e3174952b031a24541febf174aaf57646c68a74b112f92aed9735))
(k 7 12 0x23e9505062658a24ad0f63ea3e9555c0c4d8fe25616589771717644ca307b8fa5556d122a4d63e4549e9631f49856d04a9c14952c5561464aa34b18b91512a80c6d2d47e16b327624b3f558ad254b103eaa64a5252abb8b83bcbc46c5c51848c2d2aab688b1049a54d221d1a47d633b1059292a494954689558c5c4552da4a0247c80a7b1b1232d4ac2d668f))
(br 79
(br 139
(k 7 12 0x1a7392362cd473104aaec34d0b5ece54628c851a651af636d112a479462249528c54a3d0a4b5035d89923c47c144688569a8d672522634e4a34e6224244e5f454963e0abcc60ad3a4858a5c9893192868aaa4ace5258f82ca6305a4b4d262d4a34bd258189ca630b2a45251325f3182b4d7aad)
(k 6 8 0x344848fe47e169510e2547d5e8d13bcbc2f61668a031b23e42c4f6171b59ab426c8f428a30faa9274ee0a34ac0d761475751d6725))
(k 5 7 0x4ec948f842a3c2a68f1f92aac23f0b5688e91b179289ea030b24292a029ea4e36b3)))))))
(br 77
(br 152
(br 103
(k 7 11 0x65a5cd312125ca37c88ba348510aa36884be2e838554b64a8d121416c63ca5a8563adc1a30548892b1ca3469174050541cd31098f9098b9254060ea342acc205461172f20e8b99645a8e1a21a41c83a2f0142adc83a8d8ec111722c7f60886a031b305a625b0730445d0ab76388bc148a8a2995324ec34264ca3a88ba366542c0546bd)
(br 99
(br 151
(k 7 13 0x11f39d0b1322156e40c81be55a7904e5275696ef98b8792b4b78194b2f50117aa7859031258fd2d2783d8c1a2b7468992157a206433e55a2b56b5110540d5ad320210a5eade0e26517146bd858569543c994852d606c1)
(k 7 12 0x12313b11b2d2f60eb70c12b50e2b4b790a0b1714b4f4795696ee712342c43c5c48d27439253cb9d5a45d8210bafc160e7f0795ba161211475f9cc2dce404a34160e0f2429828716e56a0292c85058ba3c1ce81ab47da16b79b8568795bc845696f058b85690a791494292d5ec160e9f21291a2e15a7521490ad6721e44b6165ba8c1e55b058385b93e7cc1c5bc0c28cb71f2ad8bc845b8429ec9f56c164b1f))
(br 115
(k 7 14 0x598b346adc5151623f131e5a259ab447e422157a21479196b5a5e3592e4286f23c86cbc9f344f34521a8b92f819fd5ad3122234bd6585ea456e40c8aaf43fa5f0d0ca3aa2b214caec598772dcea2643aa457a1c42cd178aa048a9173e51622f15689e55a0ee81b44ad1a256af4b342a8c658b78189f8d8cb458cb41c459554f57b2f1f2ad2e85ba0ebb40d1b358bd11e8faccafa3e97a2d46b5)
(br 91
(br 143
(k 5 8 0x16a4ec0c54d0a5a842ab56621424b533cc0d0568a5c5997a11b8991b92a15a2a3)
(br 151
(k 7 9 0x858c18baf42d57a0cebd4fc6c868856889d24432a3668a157aa30912d4c18682ab2cb54f88d68886994b515432a1a9d1a2915eaec468bd3452210ad12f54610abd608328ea82c3428ccabd4e8c107b2158237af48da7c469124e8bd6093d6b03)
(k 6 9 0xf9146b313a4884f51af5031222ed035aa7c1a28d968f95e9211a2bb1a2a3176bda78971a25eaed1e16a46aed3f1717a21421546d122e43891404d151af69e48468a5d1f27)))
(br 131
(k 7 12 0x4ee5ebb0b79fd2f658b525ebb3bc3429e2e204b597c0c5184e9222a89142a5d56275765abe41014ea1d7627445d82829fcb522e11540b049d97a8d4ebd1352d67a2b437ad4855188fcce0a304852670511a428f92362e79a16a347acc8da061fc5ea4438ad5769f)
(k 7 10 0x4c8a789d2d65f032f55a44c8187f5e96b2f608b511a3acb4304ad2d6a62052f85c0c1a50ba787c9bebe20430502570c15d9bc195824ea1e5ebd518818bb97a645d8855e96b1b23646e060f32120ab369ab53f17))))))
(br 132
(br 134
(br 143
(k 6 10 0x3a96b390c13288b9c56b6d0a325d6f1316e588f91ce655144fc555a14658a2d6acb0b748e8615628c915b9742cab46596e5b60e71a084ed6b079e93b45c8b93e5bbe67295)
(k 7 12 0x6faf91eb733c0959ad7ccf12a6599f3b8d88190355cd44b96f5319656d554f52b3b0cb51b3e4e0fe4fa541fcc74989f65cd647070b19aa7218e31d6f4f2268f13acf9dc5c288c73d923838c75999e60c3c5189cc5d0f8e85189f5ace45a96e2c85ba54a9146b538cd63633c2d60e6596f53d0f56d0416a71838b52c5973591823d6acb0ee6392ab7286a694d3e67aad15a5ace64ee7))
(br 128
(k 7 10 0x1271670f21e6790f738bb1765a90b0f4f8919cf0f59c1c43d2748dce2552d83b1c739274b43ecd4469ce4fca60f0311a2aa59c0d3e73a3a1825918267aa68a41c9f0bb31e0e952c46099e41e864788559a8e6b17)
(k 7 12 0x7996e73acc39e370716e27c1e63eb783b1c146b78f92747e0ef916e858256a6b72730b2689cc7c2ce3f3d73883b9c2d539599828aa0e51539b0c7e2e05acdc5a947558da4ee705bccc73a8cc7aa8859ec7df246d2716658a0b170e7aac4c7c9ce4fc1c5aa72a28c12829cbe507aac7e06ad)))
(br 137
(br 91
(k 7 13 0x7c8856897aa312757d2e5193e978b520697568bb25da3670974a85916a958189d2d4a32457a22f3312b2512b2f7cd542ed7a0854bc9df28f10346dce182bd09d304e65192f5f939030ef3323681ad43caec2f53a8da8c5eb065f0d1f26090d2f48691b7ca54428852562ad15191b0acc6e1a46df28b94181a54a2a5a20b5912a918db452f1f)
(br 115
(k 6 9 0x9921e2470f4590f4bab44be1aa315a5e9454b8f911586ab47caf54605956be44be4e8dc356acb24a21a25e7d92be59610d7ca8c7cc6c28d217cb2d7a40c22e9da5d1551897c55230aa97a2c355ad3)
(k 7 11 0x34c56946435824b5e628c56be4928ada296ac197a9c0d1434eef33050355847aed3e12fa4ab4d117a819f4609e60ee9ebce4624cbd17a49b045ec9e5f0d53c3c7c853d0f92aae064bcb522e7ca06879f54e43cb521e4b62e91aed3e13abb25b173e51f07)))
(br 142
(br 134
(br 90
(k 5 7 0x97b1c97c0c418e22dd2b1f32c2dc4ccbc93b2c2debe4cc6d2a22ef92cd46e7)
(k 7 11 0x1830f31cb0a82a30a3458a3699823cd14638bb73a5e305627d25e9990339e1e33d469d0c74bd822eccb3044b9764bca5c958eb7468a719ecb2dd3a18e53d0ccb4bc8fa1e47d8e738d31cec797c955a551961772f46c6397651c951a1f267add3a18ef92cd5a650e7568f914663b3d6e2dc8fb2d220e74b90325ee763ab446d2eb7196bb2a8a715ae714f93a2e978978fadc5bb3d3a95))
(br 128
(k 6 9 0x1033452f25ec725e286b725ca1acc9aa5ec181c5c4b8bb2d4c7918c728c81c9566e70c19a8c128d1a31d354850a34cc728d2acf)
(k 7 12 0xe731c39e370f10b15d256171f39d8e39d1f8b91f0c7738aacce3f177c92f0a797d5427295b0860b1e5f1f81ab4658c75b9035684bd968fab62a1ce63a067ca1e67d0c3e5155690328cc75bc7c6788aa8cbb5bbed2ad11826788f947390a373d15f231c688c133d8f1f16650d2f8bb9e1e2dd0f28659b9c214954bc5c87897304b728e2eb10c15ba1e21eb373d2c5d96e568a731cb7b08b715ac760cbe0725)))
(br 134
(br 103
(k 6 10 0x274ab0796393ab71824bd214eaf4159389557a41d2f25f45494fa1ce993aaa454822b4934a8ac14693a1947509d34c6c2931534a057aa30a34e92541d52558a3236972756e95)
(br 115
(k 6 10 0x992d44584be93233e4f2ad0588f3450f6c756b4c28aad2d52e4bd1b8a87f0bd38a3d1f7ca8c1167f5696222c4b9dd6acb0f22d4918d84963e40e5e951dd3ab7)
(br 91
(k 6 9 0x1f2b525c4a9073e58e2347529e8fa552e79081a54bd518aaa556a2f49ca55231b0ee5e8692734f22a7c869273594bc7c2acbd2a9d0556393a2757a28d6ac1)
(k 7 10 0x1dc2b4c110e589034ac1d561ec8712aab65a5c58abe9194f858c117aa38b8c118256cbd51c5c568b160c8e1e24660af47b10232caa514550fea29f5827716a6095a5ebe49197a9c0bd97955320f679838752f54622e8d14e7d07d29e5e552d58225e85c0c28c958590b48c609a72f3daf55ac7))))
(br 128
(k 7 10 0x5bb1c242ad3e92124b1747a5c539ce25ead63c8c2dd7a25f0f81854c9425ea73e91f358b91742c5a9555e95a45d032f5353ecbd8ec111e23d3554ca35e8ab2dc3ecbe061525692b232aa478bd3ecbc4d4fa2d451cd51f0b63c1c215522157a10a154854ad64b231d2110a5ec5d1e2ac92a0e41e6a515358baa4facf)
(br 104
(k 6 8 0xb721f2323e2acf31572587a5c519e692b3c5195a2549ea148fa2f255bbe447d6e56a1615a55c961e42c2151b51addf715)
(br 146
(k 7 12 0x9733c33cfb070ab39ccf87c840798f91eb733c4d4fb2f8389333ca9b9e1ec715656860a9d623e91e73915162c17dc5c6791f23d6e23cad738cf16c559fc5ba44a31462dcf2c7838679f4fb39ca7abe484c719e73a8eb68f8bbe48b96e10f8ba9c8fadd621f24bc5cb7908ad3043eb1cb7978ad2ddcf03)
(k 7 9 0x32c87bcc272b77ca2b1f1155bbec28c96b1d9e4b44bd64b218f1514617b0b63cb63e16a712dcc77dc1c4852e7c867a8c67bce1e25ac711f4bbe60f3d18e2d4aad4c5bb1e0e8b8e74be0642d0f0c7919233e6173d908c745c87a3e28cc783d262aad)))))))))
(br 132
(br 86
(br 67
(k 7 11 0x24f1f2470f0b127d0a2344aac67622c46a5ca38f89ca2c98a871b73c5c8990747d0f49d2624727659432a425d972773c3416f1b22b272d88fadce732e6645d3b0b7aa8b74ac7c8f89783b2c65b9cfe21442c1d1f0a93a90a8ab9d46f91522a56e0ea42aded239d0d5151a43473d564e0a9aac1ce751c0c8aa722472b254b626f3b8192323e8ba4648e876b10da2a2a4acedcec7)
(k 7 12 0x2a44985393f132fe0609f3fc1c3fa4ebf6589d24e8b25ca90aad317e7f739030aae763d5412e4fafcb254d1442d2e0b34f92f176984fcf55240d8f05059c5d3e277175f893aa459c5cf95b907085cfd4e5b8974fc5c8ba1a4ad17435530f13b8b87cc5e4ebf49818c98c2e2ea712e42cd359a0e9f16285a0a45d074fb1c5887b13f31436264dd3182adc5564e50e2e5bafe062dd9673))
(br 128
(br 62
(k 7 11 0x21eb3206a733c4a8bb31c73a2e8198ea9aa88792eb31035492eab162c72768184a9c5cebb9ac1c255765994e678a92c58ef315240cb3162c7434a9aa8c72770d18e43d1767889c5dcea9a2840d4e2cca773a1c2cdce5384fd0f2aa4d8eb19ab0440d0e39d76207075593539d62cb)
(br 67
(k 7 10 0x3057e65a7417f2717e39d07658cb39d83354e9942dd3a30471549d48185bc0ca95f85162e33e56a9479034ac60947351cea9087cae7a5911b5490f9593566850b709387ace362fcc77989743cbb45c5b9561fd7659c0e0e95)
(k 7 12 0x4fadc4fad45a8cf42aa44356e16eb554c4c63952a310a32ac432854c4ca33a85199f03182e75aa9c8393f73881ad59ecb06788122e8d73a8d6a2c446d17678e787a8d0ab3079a2e738cac19a8a318279aa50abf16653a1e0a92c67e48e5ac779881c6cc725a45dcebb2468bace0e95)))
(br 134
(br 74
(br 156
(k 6 10 0x43d0722e2771b47e0e47d8e7120e166938b9fc6394e5f838c1d572722ed32368b90332e4e22e9dd563e23ef912e5dc1d0eb7)
(k 7 11 0x2771713a6396148c7c4f91740d4e26aa710e3f9a69aaedce24c8ac9c4e92f1f23e4edce915bc6c48d172470f49bcc15323b08a5c8ce216a548a9558915bc7d279e8a31765916a5da6431eb231d2656d27818a92d4a310ebb739c66b0713d4ec875b84ed534bade4e05a9c66b1b1a71f26a2c5a72316a9aa7b277387f09f5d96a7111f43adc3f93b9ec9e0ecb))
(br 62
(k 6 9 0x29ca9196d317e538b12ad97270a19a7179da3e18f3b79873b4d97451665f8c725cc1538cf0c158b1cbf9d8157275fb0443963078185dc1dce2ecab24ebf20e73ac59735)
(k 7 11 0xb73cc93b2d7e9d093ade26b514e39d962ae79afca724ecb8a82ed32a746833e0673996a73aa1c4696a589761828d5982ed0ec10fef35f88d11b67c0c146bb8388f11aa326636e75384eb9c2fd3a5a9fc33d4e58847b9ccf5ac9cd36599439d4e658cb20673a9d2213eb728c8a8bb43a9c33c4d67717519450978fc550eb3468e732c738e7538e765c4c33e06659172648d996cf73a8d6a71)))
(k 7 11 0x13565a7c206c143881b062610b8199679cd57e32e0aa719e13f134162e41c34e0acb818f341ccb9a8cb7caac4d485438c15fa0ab30e78d90f958f363825e1673b2c2c58ef311b58485b1e3eb79f831d398fadcf31e6498b78fc6d6623eb70b78fb2df207373aa54713b10ee78da4f3509728e3e12eab93be45b9e623d1f9db1e0e95))))
(br 137
(br 62
(br 105
(k 6 9 0x10355d0a5eab456897c952d60a9c10da295268ab52e12143451e4af965ac4a2a4aad4f87cc9492897c368aad22e4be067cb054ee7)
(br 84
(k 7 9 0x12540d2f0f12d40d2f071e64962e45c92c1d3ebb11783879d143ce1e83c157a086c3cf72f15a83a7e0641ca2b051b73a9c27e7b8682da1e7b5690d6084bc35e649c8fc3c3d87b79a5c47e1a21cab81b048f8c181be64abf)
(k 7 12 0x25cb112aa710f41d4e32c81c1d3ebb10d0d14bab5ce1033e64a86b044c64a869f2434f96092ead5f8cb3cc2b60665a742f50336a4a3e4cb2f68ac153883c0ccb196bf2062fd16c124a4952a41c40e4a4954586c3caa9755c9c3054e14ec1458c12b4798f983aad2f0b)))
(br 72
(br 91
(br 134
(k 7 12 0x14b49c798e745e4a0df312ee5e4bd4b49eea7911e6592a1cea313192a9b0344a749d94b98a2e5364e4963e0f655414a2cc65ed3093af84f91f5f73846a7a978f881cbe4f1b0ee0f61563da3c9a9734e3e20c4a9ec224a7254be4d17677818d12557a0be27c0c53c6c97498a7125539266524a1eec29505a97c7b25eb2499c5973f)
(k 7 10 0x9091f2433181842a3d1f16a28d0b317ca242c2979f9f21969fc0c518ab32d2e8dbe64a45c42e7a65cfc4967e8baec9f9f2d347a548b8a2ac68da8c8bb4e5e1dcab29e7e1dcbd0a344a153e112968898da8c215122ad1b0a6cb4aa5c4aa6212a92a0a7b9fb4e3ed1))
(k 6 9 0x12abb08f4a9a21a2207274aaae1e971963455241e1628da69f14658868a8c7c89586ac424e8f25e1ab565b9c224658d35db466227a9532ce74793f1e70f40ccb0d365b9e1aa7))
(br 105
(k 6 9 0x28c97b04434ab32ebe32d1e2ac7cd3e2e32c5dc5c6889d988a92761a4ac0e5eb70d1519011f2a3658a30957cb2d6225ea723d82e7)
(br 91
(k 7 10 0xcb1f2609254352154c6c658f94369e5f88dc34d11478dbe63e2ae2e971f2688b3b44f94365e2ae773447ca54255f2bd8baec5e92f868f94494f1772f47da2a31765184abe6aa86836c6c4e9eccb09d98a1a4aaec10ad1226622c46f86a8e5e12ecb5f8c108d9b512a30953d8955587caac7b65a5e3f03)
(br 84
(k 7 10 0x4f9034a91f0721e689013444b62e9583aec4bc8395a9f2c92739e1a49c255cf1b2928baed1e2b4c111548ce795a3c3a93a2a89d14556a2e463ce2a454a2955830d87a9c1f29592840eab014358210d3baede612c4b903609f25b24e879ec97a2d5abf)
(k 7 11 0x9f5190f20686a0e8ba1f5f4bab422d46a712a92982799033e4953460e40e1ebb12a39d5a21ac108b18ccb4e88b60ab57e32c4bd7a992b417a8f196bf39916c15388b10a3e55a4aa5c32d7e60868ab4954b955561f286b04409f268a3e32ce786ab44554e73af468a354727))))))
(br 142
(br 67
(br 129
(br 74
(k 6 9 0x236ad32c86a3eb710f45ce792a364951f5bacc235270c63fa755a14b97c951f5bbe4598639a7432ab0d09d86d1c1eccb929f631c9d86cbc4ec7d6ecf)
(k 7 13 0xa710d5393ab7097a9cfa2fc87a9e1a31e02c112f5f96e2dd9ecb2b45396629cb3518a746d2f067c354e4be029d5b8cf65897b1c9d569942ecb34c85894e5560865a96b72cc5da96a70b74494eb103c982c74494e47d1739d6668a8d1a1824bcd13e58e55569174bc5b97e518e787b0439e96f916e2fdce68b3d3b25073accbf9285bafc50e2e73ace0250c98a0498c842de9665be55a85))
(br 135
(k 6 7 0xc72870d15a2ccab17e2ce970d9281564b0d60c7c53935434a1a5576176a5c94c159892b1c63a2a59b4459c355ae7)
(br 134
(k 7 12 0xc734c39d46638a332c4b87951c7ce7a2a3416f1f32e662dd469d14e5989347d824ec4ec7d6e176e749d1f65899c7ce71824b9172714349dcec7569543c8e75d859a64a32dc49dcead638ad45873aec56c9c2eceeb74e8b739ccb6989332c56b9e366516e15b27658e75d8ad1fc56954b763856b9c9199ecb458bf39ccb0a75699663127569fc5dadd3a2dccb6989319ecb12e5db9e3695)
(k 6 11 0x47cd11a247ca1a36e75693b0d373d15271cf1b92c5c9b84964ebf2dca316ed314656b1e768fbec34e76242cf8d84f9434aaecb318ead738bf143598b34ec42a2cbb60b9e2f01))))
(k 7 11 0x4bcb3869a208555c9cd347c9412581c5d3e539ce2cd9f1b14e5990d3890b448b3275151ce5d995a233cab22e73956d34aa8c4342561ab57384964e5ac0d9ecb051a5f0325ef910b2125e8bc95123ec97c0c55cf52a059d2e07250ab40d0b8f867c0df6956889d25e552764ca2e6506558ad48fa4e25e93d6c12f3933cfe7632c495439fc7d5627f1f8ba561ab7))
(br 104
(k 7 13 0x8ab9ccf1e68389641e167daa44963e04d32d2a978390321acb5384ac1c256422560ecb67aac558ee1d54e46d0b1c483a072512ecb09cd552555a0e4b6168aa563e46c55c1c34d2b0b4795541c45e8b313e48dc55f611798c94bd0ee478e22a4972ae4a65903539d61ab7)
(br 134
(k 7 11 0x4a85ea3e0eab069a3d5223d621124ab4d46c71654c89981a9c1dd3a1d4b53883686d38c0d4e0bea3206a70ee9d2d5124f52512e11e6983a7e1633b2ab0b8f97a57d2f4fe07394aadc1c4955596a5892f538b17386d16a710da8a8ac9fe0e4ba556ecb)
(k 7 10 0x7cadc9f8f34b9f2c733c19ef390c3c31e5a156977cc1c429565a8b57c8fb310c7588b1408c71130f08f9f6b744c0e4220e47b1c8f9f60ee9d47adc18d12ab0fa2dd262de06a77c81ed8e3cd4e5599e7d5487b0f35390763996b12368b8f923e0e8189dc5ca0c0df6b71f619e858b823cb642be60e8792181aad2b25)))))))))))
(br 94
(br 92
(br 99
(br 138
(br 86
(k 7 11 0x25e9b27c51835a353e6f10e20c8591a6b4f90b34d4627d2f4dc5c4a90e308da34c9521cbf0b6f73fa645f8bf3dc9b3f90646a9c28d0a46821d44f743842d552afb095a4f558ba464dd278596b3e4b5a1c43c8c989d70ba19310493a8da38a1c46871236be9f1ec49eaa8989f98c2e5e095a7a268d2270b49de68b)
(br 76
(k 7 9 0x4bc28c87268594ad0c4292779bec106f32199e3dcf342c88a9e3de775da18b5c452f25f058fcf482a160aafb42e2212b277984591caed44d306f899565f550a3838670f73f20a85a2c89b4e5e08ba7a1e97a8c85afde731)
(k 7 11 0x22ca712afb22e7d867cbc872541ed2afb4da143ed362354e4c53d12a7b4fc1c1c48b1168d53bcc42885255f64c4fb0de7da34954fadc2172f458aacbe5a7b8698e28709b9786d88a2d4a3ec1f6f75bc452a45c23a9e8b25e45d2fa7b4c4bda65bbdd0aa3)))
(br 130
(k 7 11 0x1e68b29c2676322c83b4d3f98a6423f210ff314c93489a0e44eaa44dd241e3e19ee90eb89889bacd6748a727cfb39bc9844452f3cd5d4584bda65ba8c5ba7c34d0a19f2f45a6e6626d0b2623dc74cfe465f11648d1f6984dba4bf9f9ed322647d2167953cf442cef5688ba156e294eb0ce2acc5321f424c9b28d0b31838b742de627f2345c4fd32b714f9f93f8bcd5d301)
(br 154
(k 7 12 0x3cce90ebaaa62519315b91774c0c29531519e70f14645cfb5b84ccc4cf79c2c3c8859f8a36983e9d27596c1c2aa494294e51851a5f55528a512a27dd2cf0957d89b0f29f74baea209b42b3d073ae7b11045a95e65b94627c4d8aa957485199422d4a6117e34d46749b43e8f35f89fa5f17749553217ea529e48e663a62e19ee97da6c42d1669a8d0b01)
(br 142
(k 7 12 0x74984791034bd326d0614c885a5e50e473d569272dc4fd1330a6dd3451f67b95a184359173ed0e7497c5ba5e749033a532484e97d9ec5b90145e5e3edd2cf4d8d30ae5f216819f67b030c5e5ef951a144d9de85a021df01444e91013fab4b791911136e91327dadd9e950255167b8f769cbd3234d0b04d186736b17e7b10e0f2875fd0c81861809de698614dcbd5a445390c245a6ca7a3e97b4d46a5)
(k 7 13 0x296831327a2947ca8ceb1113e569f44be2629e89bde2207f2fceaad262a385a2c28c9b428eb4a821c8b26c7fb584394eae97ab498a3ea35288b1262b516a522274a6c5b9a685a8ceb1715a7491109326e0e89c8d1705fa2d5a51c2cea1ec45ab54aa7)))))
(br 105
(br 91
(br 76
(k 6 8 0x49915418a2c2cef1f22211b178a91f1b4b38e859c749f9d72f829bc3591d4a8fb23b0343b3c6792a2166b12380a566a1ef1f1ee4c54f859ae2a4c49da471f29f072628b93197bae0a7f)
(br 78
(k 7 10 0x25535475150b31110e47cee20e7b94c9c9dc3d9d66b37ccc4462a678a4aab05256361fe165548aa0b317588aa0b4f272978ff0b25e3fbacd71713328d0a4a9311ac958a8979ec4859e97a4c45e9e4c65e67a1e6afb)
(k 7 10 0x20ad120a7d897c54978f70568a155a9323a1bc68c7e0a22f052fa4468a3e5991f2ce720df1556875c5cfb3450a47cb3489171074563ed102ebae2eb33fa5445c59c7e0a0de68d8445e5a5d20e59ce52a13cb3286599bc47d2f9abec8a84f17c8a1fc2fcbcc237c5c7ca168b9019a91f45e0a42d1722f2f8ab450aa3)))
(br 103
(k 6 8 0x444fb1f68508ebed0aa522a3ee3a990874287da1c3d8ff074a8889ac9523a8aa0e47622874cacc3ec47602998d87da1499888951f69d2448aa64829327da160e9b)
(br 115
(k 5 8 0x32c2b5a24cc0c65c048ba6b072cc8b9078f9072163e5363e677173f8f9404a7a2e9ac1cdea3)
(k 7 12 0x53c3e49665cecb325e4be564759625f153e4cb9da4c32e3a164979971f1f6762469eab15683888a0a8bd0cb33ed4614f55be5961969588394b0511715a19f6a327a83aae5e8720e88a0a4bc8e9071de0a993446f1324e92f41c52a64d142a1c838ad44498c1e0b174d84ca0e22280c8d178da1d6621423acb4891742a1c83891c1cfa6889790583a1426e0aad8b9fd56ef))))
(br 81
(br 91
(br 138
(k 7 10 0x3cc85c9c9d93b79c7caeacf2f0858b8855f91746e3e45ceb46e5e472628b87cc9c8dc5d7e42c85d9c75a0298c5e5e7310b3ed3a47d2f25e8393ece1aea610a1be227959895222791d67d95735a748593197c6e2f4f20a98a3646d322ab110fe994e841d173ee22794aa7c8289e9c437a56364b52f0de5fcecd6558378bf1711f4762e4fcedf6f7)
(br 130
(k 6 9 0x46c839d659c8413b2f75c0c21c7b4ea9c2267727e0e0de857c82147937c7d67332627b898c851b83842be50712242ace3ed111b10af91d2eb309311669521602217073e426f2faa9d298bad3b17)
(k 7 12 0x10b45c7c87cd562e41d1720e98c2cf968a1483a227c81f27f1bdd68394e2e41da29516645d2f40c7b4e903206b32067c90359ccc599f24c606fb0a1a5e30d55f20de3fd5567174287f04d7d9e48b9f668be52b1d236274689037d85f8ba16620fb3ca5442cc280a156613a3c8ea42bec5fa6f0b12f9ba164bc9f7dc5dd61a24acb44c43da4293bef022228bd0d1f3ed313c9ce9d23e4fc6e0f35)))
(br 63
(br 115
(k 5 6 0x1f31708598c2d0714a98a0f3508ba1662254857c9172654b1d)
(br 123
(k 6 10 0x52c4517042d5455c7e5e5548da231f9dc548f91f10b557c9664ac185569dc7d4b1d04c8de68b2e2aa78f94562e45c68be677431a2126471be5e5548dc562e2955727)
(k 7 11 0x47459cd50b08aa9e75c2da30722a29515a88952766b170f613a45a56097158da1e2e26b0f85a9c3e64e117275590310f3e62b51262a79d73520298c9e5e24e9929e1655442a373541482a5a4ac6f2ad1b8e898c3d274b51b85a944e92dab93b8da4ef915749e5e556223e4938dc562ebf)))
(br 77
(k 6 8 0x116969d48a93141cca9906f8ba1e1bc839f2871ee5e9d23e29453cd61e44c4aa6b0749d1b14a9ac3cdee7)
(br 133
(k 7 11 0x3b846d318a8832565ad183896b45ce2024ec15154d62e9f0999788b24e1ea720a45ca7968a79e8a71168dcdc7dc9c93a37178a83ba44539354b5158ba0c0aea54562e85127b2a9e4fa2c720f611b49e2ea53ca4c45e2a9105f126a54562e8507b538f94562e22a930659ea2a7b93a2c8ebf)
(k 7 9 0x4543e597051158b90521e7bc565ea7042c3e3ae722210aa58e84d2960a3dcab4bc879ef178aafc7c9175f9177394e2145fa963a13197a9c7d8f94455697a2ebf8ac9c978a54f86d126a5057999f68ba157e215cf35)))))
(br 78
(br 91
(br 117
(k 6 9 0x2ab1721641cfb8b86f2646797e4f94f27e5efb88cd44c46b998979ad321ae2e13e952fdf71522274898cbd320e63fd249a92f23d553113e1be5e3f9ac3c86f3fba62f05)
(br 63
(k 5 8 0x10b1ee6b13346cf645c8a9f31b3dcd66f262415d2a70859ae6a0aa268a26b8a85123a8597e0a99)
(k 7 12 0x44d1514e26b01a7c2c8aa17171157c83be3a7b456023e4cf1ee0a45d3525e4fa2f1d7d8870ca6f2024168698867cbeab1720a4bcd69910543a9ce71b14e13367a1c7b22e4c5f633c7b26e66851f6958e88ea4219e738b8cf99d0d1f04bcf71d67bec0e69990cc66a4cc4c59e79117989cc16d4e7b82c0c4292a0be851f2958e9073e60a0a72dd0d1f12afb242369ae2af7)))
(br 101
(k 6 9 0x3bc4550567a6c678fe1d68321c67a16739fd7e22a829fd3e9926a7b89327d7e0638ec0c74c3c50dd30567a2c42d1d779ce2172d47485c559e4751507f839d687cd53ed1)
(br 95
(k 7 11 0x3ed1742ca51f6cf3ac1fc83529d624c8b67c6c42e2a4750b6790b27dd63bc41c2c45ccf8ea16739fe360b675bbc758471dd170b0cf24d0b9aa2a10e49ced4f3ae0a7f97a64f32221fe2e14b27085458853fc2e3a33d1721e53cfe75c2e0ae9)
(k 7 11 0x1272723ee227b236445d62370768881a1e75cd5f68522a8ea6443e3a82ba47d89abee224553242dd29f088a0f33344fb3d88b34443bed0a22e7d8f71d0c245a2f0574a6c459361e4f7469313ec82a1ef31de3bd0f1e505a192f7dc44f643cf717140c8a9df2f2d8978f68dbbce6164fe874c84d9ec3c8d2a507b4d87f2647b85c15d2a7))))
(k 6 10 0x2cdde5f99f1132c559664fc1c1d4958badc42e0e46ccb2169f6797e1f26f26498c5c27cf25f92afb5bc545583e89959c1d3e2ac995f99e4c4b31318ac5c19d3f98a656f05)))))
(br 117
(br 104
(br 103
(k 7 11 0x11b3a4b526c43d018ea2a2563643d9642dd29f12a9684de867126e8ba6d278a897c744de3b1b8089524e2352a50d1f38c76064d51d11d8f9d2951538ea2e9b878831163a52a3a5072709aba53941c5c262749fe2e27274a0c8e4b452a3b3946ce92bcde16a3)
(k 7 11 0x12f236275973511f5193d4c65e8d8957489ad1d971d09aa5b0b23e989f2d3518fb34c3588398a8c455a6ad978699473112a8aa6afb8d92d1f73574c5c27e8dba4a312a256bebb2766a12aa3095275573512a4887159c56170704acb4ad55896c1d7624c8723a4761e83a7d96ef))
(br 116
(br 130
(k 7 10 0x5aa6c5ac2c42c33a369b5ac1c3093b172169b90b4eafc859362173745d46cf091a2f354f84fc8d17568cf2272f04fad6a229e9f9fc8c9f8b5a8c5d36c70bb4092a4753a44c9fc8d1d4c897a6c4a6260bf3f1de46955a89526c8ea8cb523a4bd1d4da762eb7)
(br 142
(k 6 9 0x9b42c4ec5c27c8b8590b4eafc42cfb4053622f0b4e84d92b0f26f0b2171751b3c4ce5e4cc4ea664e2fc9d858958b82553a60cbd270954ec5df6b70b7569364f832a6419d32951365bab497a7e02c7)
(k 7 11 0x8fca53e1472933c5aadc1ad3e2dd36c77d84fca60f1711b5aa2e45cc113f4692ab55b85ba6c9b89ba2d1741a8d9e4dd2722d7f0b11fa28cf23e93afd4a25eb75d829f292aa549f63c4491897adcc70c73793e3ec1e2213ec706f12651cdd2ab709f638ad09f9493a955bc1e2f2d)))
(br 86
(br 99
(br 79
(k 6 9 0x11342d0740480a2c47e5f1722644c958f895889175b90344d0197c7414a61246899f65e1f60e202186272f41e660fa34c69a0eaa618bc144462e1c480a62992aa80a266197a0f15)
(k 7 12 0x44d013bcae7d0732b8fe99859214150b20a4153247430c14fb2f3da6c20a7f2032f3d898a22a19fc8e8959ec7c34caf2f1314cafe168b1327d9372228ac7cef9188ea2b1f8b889a0682a027d22a26cef82a6489a2a8292780a2e5e8706b3ed2a2627f4c845d0b1d414993ed36b7))
(k 7 12 0x7d1571747445da70511760a1c85a0e11f3fd450b8b90754905113309130832565efb8e897cc41fd2faa9860a255315262b1769a7c3f8ab93927859273e52f1170b1324588da6497a2d0f0554afc2968bcc5327d8998283fa64fb039cbd2624c734f90720b313fc5da6b7))
(br 128
(br 130
(k 7 11 0xbf04dc75310ee7d63887154a55fa642a50b5f8b51f59f1b10a1319fa368513f8ea3647686955a85563a98cbd32b70995b853cfa9f878a92d59e1325ac8d0f77b2c638c74f84dadc3e86142a7e6631c4aadc4292a2eb2946cfa9f5a84f966528bb31cfb2909f3ec846396e4f8fe97cc53307)
(br 142
(br 91
(k 7 11 0x28c8d27417e854f8bb304854d837a6cbf4eccc33d2713a54d0327d0b2f4d89d5fbec4bcd62ec42b04a34d8a3598358cacb28d7e9911306b4293f54c853888532cbd36b510a2d7434bc2145597a7c608d62ec4feba7fa1c8d3233d1b067155766093b2f7d848cbf3f33cef46c3b8f62a69f9ad3649d032aa48cd73f2fcbd6a95)
(k 6 8 0x1671b04ea1d3e5ab2c13e955a9375042564eb551b3c4c92724f2f519270ef4fa7596bf0aa7797e2d5362d4678b597a6d82c7))
(k 6 11 0xfb43d1b0cf31e2a13e4db3e361354db3cc7608ef1155496acf6581ae2a992d4455f64c96a9b22a4556a4d5f6955bc8c0cf31d8231c9f8396e6b16e67a8c4c96a13f073ea54154a54cafe6b0b)))
(br 74
(br 158
(k 7 12 0xbf2ac32c5dc44ce63877a16671fcc70cebb83a7c778cf1a6cb44448ade0a4bc5b93f1183ccc558a385893c2c859235d6798e8b0a367a0e12983a7c51b3c4f982c70cf272ef8eade1641c51b3c85b1cef0d62468ecfe86b782ad413660b3cb78da0e09d9ad1d070a338afc4eb3cc720e2cf231229f97ade22fb)
(k 7 11 0x4fc1c44d6e50cb383c145998e28d9e8b20e137aaace8fa8d9e13969a8d074f9054d43c93a27caa4d515349ac4facd6f1720e33ca1ade0a19f1b13f0706935ade2ab52368392f1ec732a24ea7e2233c388c74dc444fc1c45e368384fa469188ade2afb))
(k 6 10 0x13513e63c144fafc598ef167174f99e5fc6c6399ec1085b1c94a7e6a0d3549565aa6cc714f4ce529f82c1c20acf5489ac3d070a983c153ecb))))))
(br 82
(br 142
(br 116
(br 78
(k 6 8 0x43e2ebf2361a47987a9c29e3622ebf1cf4b5183bafc8f29e1f0b10b47834a3c7f28d7e11e6953c9c22d177394e9b)
(k 7 12 0x8da4e99855c050b3f87f27f0b73880cd4809fdee22c7f26ca9a2f2987a9c116a7858539b48b9fe0229c9b87b3c8789bc2d0f49c20c711fe2e45e4f1b5f84d405ce26b1b1018da1e7f11b80c9c8da2e9b101459a22031b8bc2d9e4d44066a7f7ba8c26d4e7b89b23e9fa367f1370f27e99c05cebb))
(br 86
(br 99
(k 7 13 0x871f4899de859f698863808fa28c9b4283692f98c5497c0516510fe3dcbf1de8736a6444d2f0bf434594e14653835cbd431cd848994e22c89b4d4731a89031df0b0832f10ba1cc652790f73d9462262fb4d3e25e7d1ec7f4d911217434bd0d0fe1ef114f913739138f93744e5f6109b97c051661)
(k 7 10 0x388c2809fc49cde4d893a1cfe1fdce0f331878731b43d9567f7ba9c8b84062e309fdee10e7107137d0dce10b171f7270f22c31b1e62e7f03f9e442c6e2f0b5fa8c4ed0b518a32563626cfb9788b9fdde23e95a1a4352b4ee2ea31568f0f68b8b097d134592f7da7dee10a21a953fa6c7b87f30a7c42e2e86a8dced3))
(br 104
(k 6 9 0x29cd3082b3cd347c6c20c869f68f9c5a61c48ba260ff398589d86b4dce1ac8f9c4348e29b09b87a173913640459cdcfe1613fd0d0d2028f38c6d9ea3)
(br 128
(k 7 11 0xfebf2d4739ee3dddebb12a3ea4e12a5388f7b9ecbb7795341536c704ad462e939ee4b447bdce20c2c733d36a317e5d8cf14e3bd1ef75a8f72162664ebf26e9384a91e7f10a479c49b8bb3d471b0711fd1e7381fcc21fce2872543d9568da6a1ec3eaac4a8fb1b3fbdd4e2068da1c95071a789b11e718ba8d9e1fc8b9f66d26c1fd1e10335cbd367d2558ec1)
(k 6 10 0x3cb1c679ce5458ed310a5d96b1b10f97a2625ecf31e52c10c746d326091b28cc1268439ee990e2a30bb31d32609469b0bb4c87160a9cc22228f13325f0f5397e991a61fd7e4da8d3b0d)))))
(br 152
(br 134
(br 81
(k 5 8 0xc104db3c3fafd3a65032b3d3ad10d31fcf2ad11b5a863bcc4f8c134e5f171a68db9e2a71)
(k 7 14 0x5aa9cd309d2d65ecf07d54afc5a94e5f8ef5d8bf1e58e2fc3fa9d3a39c97b3c3ca9cbf8da6440cbb122d30d3389fd0e16a3f9766395479206879769d18ed39789d82c1c22c8f6797e136cf0febf0bf3f87b87a9d3a0f2a75d87925a54a3cbf63bcc3f9163ed273c831d3e7969ab4858ef216c78981fd565dbbc2644ea2c7d4db3c0fe71439153ca9c29eca2d60221c698ab1e5ec1))
(br 130
(k 7 12 0x8b0e31714e5f8711166563a641fc478b54db1ca3388c7275330717e6784797e9963bcc1e58e31da631cd3838bb12380913a88a785b1de67d1a61a7070d2cf51b4422e1645ce23c9172972f246f326c4588b1e54e116578bc2d8e4bd0722e8391797b1da6ad13e1370f0d28b53899c7c4fc5c22e6967a2c79518a75d8bf29c67a6c2657e40d0f53c2d3ae9)
(br 138
(k 7 10 0x97a3c8b9f64cbcd8e31cc1182a36789b23c5d98e51a64c1739348390743cd3978cf0fe4f91ee721f2f1324284ca7441c6cfe23da70751b44116795389f07f42e2ebf24e85b9d460a383b9da61b48ba5e8521679a5e8b17e990fe28d0a439c58ead)
(br 150
(k 7 9 0x44d82a70f389869c5d071ce4f99f0b51b4434e4e42d01678bb34cc783885afc63c4de64044fcef53847c2ce763c4d827d113216939e54e6984fc2c8722e85afc739e61e68b27c8f85c4d8e20ef30d389b9c68c2c858e23c90b3ac5d46ad)
(k 7 11 0x10f42c4f8a385c6c609a251c1c4fc28d3f1b8389f29c67b04679174dd275fa8e16e9091d2d3f20e6797e19e5fa8dd327858bf3a46092fa8a8c19ec128dd27989b17efb17f0b2ae5f271324797e14e4fad5d33f8b89d41c67a9e8bb04bf13a45845cca9b60a8e1f01)))))
(br 137
(br 134
(k 7 12 0x48e1ea739c478991f57ea91470b11e43c87b0413d8242dd2b5538992a485a8d7f270c12785ab04bf3991107b53cbd76ef099a1d1777917445ee116ad1a222e6f27c45a3e7221c8b9166f97a8dced30e7938e722e9da8da628e16272a08bf2bc2c22da618434d165785a4ead10b69a8e5e15a611de515f234e5e29e16758889dbe443c8d171a649cbc4d87d499161f51f0b60896a3c968bf97c2de6c7)
(br 138
(k 6 7 0x11f073cc53b0442d8e39cc7698a3216c71ced3a4ab425ec735826aa4979e691c9d1f011ce34e3ed1)
(k 7 13 0xc118e51a53070a7478c728d2a2ec42d8279b1cfb0101ce5e9b3bc85a3d4e42c9b518a31ee73a3c8b87d30a7da608f22c7da88e742ceb6108f22ca785d2485c058ead01855a9f698e747d46d11a609f4bea27785391647d452985b1c45d3e42c30a7d8ed35691b12f63cb60211b28d3ed36885a93a85a9dd305)))
(br 147
(br 134
(br 116
(k 5 6 0xa2a8c0d31708f9ac2d4eb511e4d8995f83d9a54e9d)
(br 81
(k 6 10 0x5fd4c4ea672f19e08f8db3cab18e8797c5c12a38d15ee2b58e5fbe43ed8e5f99f0b22e688d116a719c8615684a8e31734636e7)
(br 95
(k 4 8 0x13a3eca98da3c0839796c7f4e87b63a64ad)
(k 7 12 0x31c91a16a720e2cccf29e3604db4cab778c163be4e7a5a1c839074458e216a711685b3cc710b5398f4b60a5445d337783f8d38b96aef55817d8247c5cd10d122d1e4c839a647d22d829b6788f0f2992d43883d9fc8b4a965454f2c15385a9179da3c45d270b0b547879539ec568554aa2c60832b054e4c8609fc7b21cc221d0b4596a9b63cbc2a4912d51e23cb55991116b2f1825ac5d4ef7))))
(br 138
(k 7 11 0x20e28e367118f1111b4591e31df6c10fb45dee42d7e21737638f731d4e39c47b1c8b98ebf29e92ad25e2cdee3dce7236cf51b447da8626c276a368d548f97a0e0a35991e4d1829579867c8c0e226a3e5ea0c5e3625ea71cea311e7db1d5b01)
(k 7 10 0x1f6a33048390b51b446797e17e7b0c15399e5fc2e52e918e1fd2a518fb1f630557170a35fc2e5e31ce71470b798c1254a315659bde0e216a70e223c7153ad485a8dd3010a7858a78394922283d3c8385fc2d8ea705198f5195c5d5a46c3f98e51c1c63a374f07f31d82a78088514e8f08783b4c47dce3cd0b8390141d0b67a8da32d)))
(br 134
(br 99
(k 6 11 0x524ef0fa5aa0a12f30c44f621d054c8678f6439df2f609469b09a1225a9d443946304d715389332d5de8f1461469b21ce2a4875185dead1454b4ea0de7d9c47dab42aa640df4138b062a95)
(br 123
(k 5 8 0x97c05528f0b547bbc9a89f77aec4a89327d5a345113ed1ed30a33f901549debf)
(br 115
(k 6 10 0xbf1d2275361fd7f1b043c5cb5389e61fc8da1d321fc4dad5d2bb03c8c27f56b4c4d4d38b89d34e3e2b44a8e256c5e5a11e7122e8aa544562e5ad2636a3)
(k 7 12 0x28ccf3bc27d2f67903222d312299c6dde870e967874a757e1d21df2f3a4fecf0e93f952bf8d89f5d90b15746cfe54afc20cbfab8a926c479c442d7e7f8db3d46097a4d2acf21c105309fd3ead15a4a91b67a8da71709a953332cc8d8e999b3cfe45c771de9f5d9151369d13e67c6c4a8e268cb43888f2168367b054707))))
(br 138
(k 7 11 0x14663c1c1c60e888a323d831722e839a60e6c163bec1e46126d0b518991848b9f69b1327dc2d8e11ef739c5191ec769873a2ea334c26cc2c7a4ab446d9e0bba8cbc4fc6e2e33cbb26a46e2ea38382673583a2ea31661fd2abb738ad25e8f2fdef012367b8cf39c0a27f4ec1c0ff0720317679cf1b3dd46236a325ead39c2b48f51bdda6d1)
(k 7 13 0x45c63bec83b447ba2e5d84fbdc5d8a32ed3f071465f99f0b94ba43dc7393f3391851ba4859cec18bc0488a1613685a8c37b4cc78b90bb08bb3dd0b1414cddf1b808cf22e39e36d31378b88d9fc1ac4a9fd9f0b83a8da32d22e41c4f89f85c5c23ea49853e1ec8f22e9f7bb4c4bd234a51f4c91f9995142c4fb4e2ec7568839ef2317f1b45e022744e9465dc1cbf74846e0e7ba8c778a37bb4da305)))))))
(br 137
(br 62
(br 130
(k 7 10 0x658f681a3645a9c479166591b5f84be7b0f40c87a2d4ea913e27e0e45c3da9c4fe029ec1d524444f53e344f70777aec4f67e10e9b20eab7795706156a23174fb4c859a621c9f9184793ed314e4f91f0b1de27e1627da72f5684fd45d229ca97991727a96a7c4a45d8d73d4faa4ef0b54993f0b34e0ec7)
(br 134
(k 7 10 0xbf26ceaa924463be4c10a75d92231e467c8aac053d60a545d9a64bd11548c231cbb17e9117e1ed5a29cbf31de629c45afd96a93a8ef31ca7185834508da1e7ba9cc7798a739c7394e63c8dd2027a2e463e5eea708b4d88b3dd4ee76588f12f2028f49b1c3e64e858ab77a9d82b5)
(k 7 11 0x698f363ab4e91a622d8e22d5622cbb18e859dec15383bd368731c22c9e41cc143a9c98afd527518e32c30536c72fd5222c77b4d564047b9ce8bb4c74a0ec74fa1414ebb31e4624448aec4fb1e0e05b97a6d0b3bd829509553860a6c478a73dbbd76304e908518345b591e48cef97ab58e11ec708f7baaca293d185014292a9f698a7098c3cf753b2c23d2f6392f43d0b53b056b1d)))
(br 77
(br 134
(br 96
(k 6 9 0x26445546b708bd151a2b4954589528a654cb1c4bd453284bd3179c3e2a50449d234be2b4522e97a1f1d4aa9c0f695538469cc97a3ea35b846a4c46add8eb5)
(br 138
(k 6 10 0x2748b79a9c47d2f51adc0c2d31164cc2e5ec713a11b5ac9c4ec3ce632d16344a6a751b22d4663897a2c51b45a6e7)
(br 124
(k 6 9 0x2eca916e9d1172dd7629d53451de34dce3456e9113a2756e4e54b46d2773a8c2b516c7063a3ccb28cea23c2ca9a9cadd3ab5)
(k 7 10 0x1e6550a3539a27512f539a231ca38bc14658bb1cc9d5bad42dd3a2dd7615aa7061a2a658e698a728a9f4585396e3a58f3f1e649e5e8b5a8a721e9d14e5baec514954cb1cd31ce414955388f63a2c5396e202b76388f176b74e8cb3cd16b52fc8c5a853a747396eb539813b3197a3eb723698b9d4639da67b))))
(br 116
(k 7 10 0xb73045ba0ebb20e305078b90773a8c9198227d2f53b1c8b9ce12aa739e1e0c3233058f1d22e28c4c94648d6a4ec3d4e27448e5e9faeca35b91714e5a93f3088f4bd17236385ba16a9a2ea316abb0aa96b1e0f05)
(br 104
(k 6 9 0xe70f95dadc1962ed6e51c75f24bc519a687b9cb78ad9c8b89d2d487a8d4e12f8aa8cd37389f9cc4565ebb28d6e176b777cc4698bb7787ca8cd37383792d2fa44429f28aa8d6f1f)
(br 128
(k 7 10 0x5b495414839ce4bd8f150c75bc745a9ce28cc719679a5ee78a8f314f2d1462648563c160e29d1709fad56e63c75835513a31d1625ec70a8cbd8f051537396e4bd8f154c87515397c542a93b055391b41c82a3a16f3f9ecbc31e3ac15acc44e839c55054c8e745a2e414639ce8bc756a8f)
(br 86
(k 7 10 0x639831d20a18e51a9e2b4916e22d8e6b1a61bc40a9d4621487638b731cd7550c745a3c18261638c75187cb9c3e5238890b97b1d171f0e718297b1d1634c4391639b1d323041c53e9790587aa43ce1e97a8d4f31)
(k 6 9 0x13b0518e3054f15474838c78289996b078a8ef39cc79e9ac39e2a3bce72ddf2244992d60e608a31bc639824e946a723ab52cd5431e0a1cf1b3ce2a18e51a6463a2c738a35b8c163ad67b1f))))))
(br 72
(k 7 11 0x4d156750c72dd33152d439cb73a8e72de2a39c8d87b7badd6acb045d1f29838c720ed3252b7828e73cc5f88b63c2c639465aade2a20ed31a66387ca8cd38fadc31e1669a2c859de1ef1f5bad67a2aca317e63c2c47bbc65946d30d318e5dad6eeb786a541dc95455ce7790b3bc3b92ad34f897a8c9f9de8322a34cee2eca34ac7c4f8979a69f97d0628cd33bc356ed1)
(br 104
(k 6 8 0xe92accb19683895117ab9ee995baec8a8f92151a10315414855ba8c558cb4f897a656e1f28ac3497cc546d3)
(br 74
(k 6 7 0x264c72ec69a2c2a9077788bc1da629d1720a8a8597cccd6e9d0c7568995b90f1c4552dc86bbd4ec1)
(br 86
(k 6 9 0x3de2a9922c45afc868459d68a2366d82873c6d452568d9172f8aa9c5151512f8aaa4ef53b0486a2a116e728a4be2aa74690d10d97c5497c1552a31f25185f48cf93062e4c92f49d16c7)
(br 116
(k 5 8 0xcb29c5154f2704e9462ed4f2d3a8bb1968a14e4caeca331e0ab7)
(k 7 12 0xa348c8516e2fc8f42c7443d4e18e992fc5494660a9c4ec9f69b2dce3dc7398ed318eb78ec544ca366996e2dcd383c1439ceaa28bb12f53a8c63adc73b2c28dce2660a7b989272ecc718f111a663adc5d9a6cb918a714e34ceaa307553aa49d7c8f916e28dcf1b1cecb09954838a9d4632ca331e4e4cc9d2eca331d6e31da72f8a84e9463bd45539947cc55830d))))))))
(br 77
(br 142
(br 116
(k 7 11 0x694ac3cf6a72dc97a42416663fa1ecf11747d6e21eb37381ea2c8d0e745883237018ba1493a36950de3090b43d0545cd29d67a8c5b8a292b2313f4ac050f73aec43437c04fb4a851a556e22c7f28d9e0594e99e9587b042b6b62a92a25445a0d1782842a2c41455216b69905582a9c958793148ccf305f629e85254fb065254856789560c5e02c7)
(br 74
(br 128
(k 6 10 0x30445d46b724659b9c5688722e7f60b1ccf0b528cc72ee2a16ebb132c79199e1bc5aadc51b3cc760cbc1bd824f87b2cc97b056e1ec5aacdde21a8ba8d9f1b)
(br 158
(br 141
(k 5 7 0x85a46a727e1ecc197adc4350f3da2ae716a538f62d566ef1213450d5190d3ed3acf)
(k 7 14 0x569962d65f0d1a613a5acbe1a88bbc459a211660d149d13f32dce639deb5868cf2dc2d6a2c782a231f13349e5e2dccf23e67b1e22fb19e9f867ce64e47c56cfc2d67e67ce477c448fa7ec163c2c7399e24673b1d5a48cb30d151b3e7248ca9c549d031cb2998a89fb1cf667ccc7395182ad433cfad13ee5e31cef276224e543222a1c8c2d4fa2ca1a7dcbcc733d830f))
(k 6 11 0x63bbeab371826394645c7cfb0f943ccfa18ad28c48cf9778f973b2c19d763e546b733e3e1155dadccf7db44a1869c8ccf3065e8d82cadc5396e67ce428d9f11037adc4090ea72cb053b0d)))
(br 81
(k 7 11 0x244992742dc9eb9d1a2dce74ead4a28b3409311ceb333d322dc7cb9c8ba22cf4e9943062e7386531c3db9c2f842becb53d982b79791512f32a6445847c6e2e8567c04858c18b8870c27b63915215cead2366993246d225693a45c97adccf8281a4591c5ce4c4f95ba356ad1)
(br 130
(k 6 9 0xef34c3ea9cc710d4062e5399f1b05a93aa78787f2ec9d2d5de67b2c868d18193a4041552240b45764058eb70610fa1450a23e7b30cbd8ead)
(k 7 10 0x1965bc34658cf5bc046596ed109f45cb70c32f63ab416ae738842d8ead9b91b1036889916eb586cbdde22ac708563adc42d8ec122e5bc6c7799e738b522a5aaed6e63cbe026b18243da2264658a760a761a2dccb18ec180891982ad13230c368a15ac7132599f2bb1965ba029d32843d76992745d93a6098f0118ead8a9373bccb2b48b9173fa423be660fb67adc67cbcc163c050a87)))))
(br 152
(br 130
(br 139
(k 6 10 0x2156e34cc71f2a356885097a64aac72d5d351051a6485978a32a48556c5431c6718e5dcfc214d2d38387d2a667b1ca3748c71767710aa318e51916cf97c0433d465b85397c408a734b3dd29d)
(br 135
(k 7 10 0x2054e68b3c918a77987d1524ea9cd1679a42a2c7276467987d13aa73459e7b0cb6781f499a8ce42eea35741e469f26e638f33a4671e651a2c74a754f0b18e116812644c954a8a7e4c95aa92754e2caa8c8d635e4bccf4a35a8a733da32f)
(k 7 12 0x16a51c0c4845396b0b97b1c3a4a331e16cf18e31c65b4e46ef1464893a25b23246d317648d8e1de67c8da7333e84865ec71214558e27d2f5dcfc77a5ed34c81553e48c9925ead54b1c4c92f3eaeca32754e31c27d2fb199c9d0851c47d639773f5ac1c275d2458e94c83fb2ccf13ebb20ed31d2c73e863c1c1f58ee95a93732c214b565bbda31f)))
(br 138
(br 86
(k 5 7 0x39c43a9cc134c43a5ec722e63897bcd0b53853a047114ea9215cea3)
(br 104
(k 5 6 0x1471742c87a16cb067c2ce751c6c146998b82156ea3858850a751a644c8e742b2e1f2f)
(br 128
(k 7 9 0xc14bd47070fe458a9c9d46cf1e6132bb28cd3838a71e68b0e2b50aa2c93f31c9a9997b9c4c90a608999081fc9a991525a9c4aaa14c15182aa6442b0418e5d954b5869c4389822a4bb31ca316eb54c9365f17)
(k 6 10 0x29d02c110e51a6446c3fc5d0e08f838a722d9f0b19e4790e43d771710fad88b3a96ae75189119e63887086a373a2c5d98e2dcc7518e72ec8728d96991163f8c10f546a716e638bb8b8a373ad65e71))))
(br 134
(br 90
(k 6 8 0x42c31d1b4f4e231d17132e78082356f1b779ac858a78b846c5c4693b2f5b91711f6322c0f6713ac6dcea3)
(k 7 11 0x1332f13a2ecb731e0218e7126460a1e9d22e63a1f0143cd47788b14e8bb040fe87a9d1760a750e2a42054e8bb0480a6453a4e10e57cdec18ba75464bc979f33da29946796e13a5dbecd122e5e196cf16ebba289d22c5b9debb31cd62b4bb053b9d5aa91a29d438c70de53c1d0f14e49d16cf11b538cf45b9c4e8cfa2c5d4675))
(br 154
(br 128
(k 7 11 0x1fcb531cd30fe5ac9c24ee95a98e29e678fb97c9d470b03dd3dd21f497a6451ba6161d2a710ab52660f210979f50a02a9f46591b050e42c45b9d470f08d6085b99e3ea14999085a97c63b3c93b065e0cf549c4991d4b505f33e5e8510f32b05460a72de4e39c9f81ad4a310a32843304cf3eb1dd317)
(k 6 9 0x214779ac81a1e2ecd38390f60a1c2d433d0aa38588728e1ed1039e3693ad4678852d5cea3858a709f94c5ce7818b54fc5ac6c5ab060ee9))
(k 6 8 0x20e81a16458e70cf39d470b6889d8ba147387c9f491a9e0e1de90b9e0619e8b29e1618e51ab481ba62e75)))))
(br 134
(br 90
(k 6 10 0x3062ea71d245c85a5582c7246274c1859f2b719674946e7031d825bc045ba752a31c608ea4eadc2f9233d966e7749544bd4e1f26728d6e246cb73c6c65982ef)
(br 74
(k 7 10 0x9d97b9c1cf0b51b3c609f4738b7608e748d8e9925e9198e2756e34c8b2759f330c117d8e28d9e2b4a3738c177c5c28d823053a48d0b63bec679231fcf645d0b3e4cf5187b1d2694e90b4bd394d480a7a7d51582a7)
(br 138
(k 6 9 0x1168bd64569a32109932c4e982a72c8c131c53aa4e2688c756a1c7d94e68887906cf0d10d35553869a4a1e2e2928bc6cad16e67b46162371723665b45cea3)
(k 7 13 0x183010b268a74e910e74897b04c34518e5494608321d2f1a59e5b1fc42d1734a8d3a3046791760a7463ba4409321a53aa39a860a1d2f13229c6394f0b39d5a4bddf3d18239d4661a2994918cf2de16739591f468a4483832cfaa967d5432d522667d9172356d165e08f2c9a29d0a7838f929ce756aa50e19e3d8d2a711739d5ac7749071174794e73be445cd2a2b3d4675))))
(br 138
(br 128
(k 6 10 0xfb554aacbc22cb529e867d8a3146b708b51b3de61e68da545723628c87a1a352f8b851bccaacbdcf5910a4bcba3444d39d1743847aaa7dbccaac5d462cc79bed2a69)
(k 7 11 0xa721f4316ab31435396b071e6889ce4596b1f16a45d23608c1638609178da8cc75bbec43ce7978519163fa9de626460a9c79bed023ee373d0a379a2e4bd2128cc73d8c728e16738519bc73a2c3052a51a9e923ecf339c7398ef91e6979ce85d167aad0e742d963ee363e65e39cfb25e12a429a636f911b34c2d46d1))
(br 154
(k 7 12 0xcf4596b1f14e5ac1cfb0c11a47d85a0f3d0b528e1633e1ed1246678fb0b531cfa7dc8c478facf97923146b333de60aa992148f16ab318e5a9a67d8390b083a1d2f91ccd1760c048393345e0210b60adc8dc1c59b9c83a02cf518fb0e733cc18bc04969822ac1d8e40c5b94f0b41c306b21175398ec13e95531cb739c3e8ff6d2ac056ae9)
(k 7 11 0x5144594e8bb1c7ca0e870eaa3123439470107c90167a8d0ad111751917638d145d0a40e8ae91017799e63859b9ccf4591114707379034450719e8b1f69e0c791c1c54eaa74c443eaab0b5390b68a2e95))))))
(br 142
(br 67
(br 74
(br 96
(k 6 8 0x1ce87acc7ba064ce3646cbb8b8594348dc0532b70f749d0f318cf22d0f3896e4050d1d23e92439e3687964fea7)
(k 7 12 0xf743c1553e1554f2f1d25f23665a231507153be487a2239d0f74acc7d8f71a31f8a88ba3ed17cadc3ed6e12f50cfead202b78a8b767b1c678fb21a7dc6ccb4f88badd5645cfb22e77899a14913ed9f1b59b4c689f616ee93ecd2444e92f8b74462a44422f613493d2caddf214e2dce943df65916e749a59e9d))
(br 86
(k 6 10 0xb3a2994850a74be2a8d1667c83e54e791ee4c517539b60a234539e468859539b62a429fc155321327dade621167f9188b3edf204d4ccdca1836a665f018ab1c2accb31d0a3dcc729e2ac1)
(br 104
(k 7 9 0xe987a9c25e834894e48c97c5532b70ef658911158b90397a656ed31762ed4e74849d9f0d4550365a7453df68f9964050f9787f34c8ba3eb711740d6e679360a10f53cc47d90f40e7243dd2b313af929a22e5e74865c0d324eb3ccaa3)
(br 116
(k 6 9 0x9907bcd576a72744d4b74c89f6388db3c3ee6eb3518cf4e99433e025f8f7658879f6808fea359a1467863c5d6f05)
(br 128
(k 7 11 0x819ee3fa9c3dd4ebb31c2347ba0a711ee679954ea314628d1a2ed3228d0a2ed2f53481afc3dcbb97a3d3ab713e1ee995d8b722aa722abf4e88bc548aa3c23c9f8ba0a42acc5391ecf51c6c4290339cef98827da6e71a6ef918e70a72665ef78a92f46c4cc9d9ecb12f5389d8a8ab2cd0ac1)
(k 7 11 0x2ecd313e5d90b1b0d382b2c53a1ec12ca14eb732c266f743d4ec14e82cccf519c47d0c72a8c791966992760a29c539665b98e991f20c2710c2a75989967a8c988a73d9f2028d4f2714f1baac4426a46ddf3343e5e29c93b2e069967a74cb0d))))))
(br 104
(k 7 11 0x69a7c1c4953bd3f1b1a67382370543ce3432372720a4ac2d9ea309577893a16a36789f22aa373b2c479153c87109f265772f1071b829311071b0ee4190d47ce3055182edde51d0cb0867c0d0b9cc7c33e868dbed2ab7)
(k 7 12 0xb546ccb03dd465b9c60a23cb71ce5b9eecb5ac341965bce5114e87f17e32d1b28d9e63c2c6399ed322227c7baac67ad596ef1463dcbf558d316aef4f824f3f3be36b512737a8d9e71088cce3e33e3642cf746d6a4451b7dade7a95)))
(br 134
(k 7 10 0x1463bd565f923659a2751465b99632c4c532b72cc65aac7392f988e723e36a338c542dcb332deeb51113da2e7d8cb1f70722e7dadd56598e722e7dadc41cea22f1b8a9c54641cab31c859cecb2dd6a95)
(k 7 10 0x2fc8b8a32ad172228da2c79a0e19eb38dad431de6286f746d6efb8a90b0e3159ea5416f0b1e685c1c47906cf19e95518b32ac4788323c956785d4954f59f1b38a8c42cfb217313dc4a9071b51ade2ad1))))))))
(br 90
(br 142
(br 101
(br 119
(br 123
(k 5 7 0x449f22aa594bae42661ab707f1019da5d7248aac24e1a449f24be62c3)
(br 130
(k 5 8 0x5b9873316e50c95aacb733d2f030ce3ba62918ab4bc3c40d0fb68918934bd9c49cdc9e25e56eb)
(br 88
(k 5 9 0x30c405d63ad8655c9c49d0f4993661903559dc435015da0610a40c05d6b7103489d6cf)
(br 74
(k 6 9 0x10b0ab4bc3c33c67c6e1625c992ae1e3ae133d0ab0374bb3e8633dd6286e72ae1e34616890eb498eb5b83ea5d5646d0d40d9e9d)
(k 7 10 0x2dc39cb93fa643e97219eb911b679f66a86884b3da29723e8589787aac48c55cfccf19e5bbac99a36132b7759ae020eeab136b781cbc3e95a5c8b72cea7a5e3639c1f67ac317298a64ab878ab2dc5cb3e060fa9b0b24da761a0991759e972ac4ca4ec32624b8ab27a6e0321)))))
(br 103
(k 6 10 0xf91461f5630d082a5cfad11f24a84a94e55c3d030959ca370b68a4487a4e43d0312b2755881c8487a421f60ad11034551a954bae412a9712ab7818b77c89511a2352a9710346a8da2eb)
(br 115
(k 7 12 0x22662136998089b2e52b2112a7b84acfc8987f7b92a972887ba5f3148c2dd3a4b9364acfe7609b3e87718d1b3d0a326ca21a4ee43c7b9fcc69da683dd866b28c954cc344da7a26d3a51a0207f9fc6e1612f3f097b389ec6d259fa54a384825cfa1373f3d94425d223e88d1ed372987b444d92f11a5bbdc22d2f4d96f13a681f62686a5ca31213dd2e519fc1bc7f4a8ee9b9d8bb2bf1b3dcc6f9)
(br 91
(k 7 9 0x10b44cf712a46e5e13a9709b4acfe3e27e97b0def0d0957582ed2a9b8f9eef912180a1a7b90d0ee4ad0c86a024aa6c56a62414f6eb9789512a9b8fc0c4a42563e97206ab4889504f81cbc2ea0a2247b4ac7d36d1)
(k 7 10 0xc3156950da13a94cc61703089a4e4612a9b55913415870d0a19c47f2469b55b44156959ea6249485cc60648c4a9154c54626e0b0b28650c44cc536ab68882cbc1166393937231624895f4daae1aa710d3e449e1a911f2b94992721a7c9fc86a443fae5561fc3fbe4af9564e93211a3f9f4714bc3586f7)))))
(br 115
(br 81
(br 77
(k 6 9 0x97a124ec0c44837a9d1b170973e6064262e950993387c976123e4a51ed3a7722a4054a53a2c85a0649d1e2730b4349ca4b098f886973392b6a5c961eb3)
(k 7 10 0x49481c042553a80c3457df259838a359ed121a21a7159822d9f353e4478713b8ff0d4490922c479014488fced0946ce2cf68a9427e6a225a21673922f1b8588d9cd271f281cecfeb912f49e2e20293c5e1247d27868869fc8d12525892c5ed68b2b6a19ee1e534cf0f667c244d52792a2c1c4959289567b060621ed128684c5c4f92567c0c6796e33c7b93c3636d7))
(br 91
(k 7 13 0x26c8189ba4a9b43636950978dc4cf710d40dae25cad619134d846e1a81c8457cf93be3681c4c44bdcc74d1a277a1a978d1436427b8d7037c35129b4a8892b426b094d9ae9512a2b4954e913236953dd130d3388d98e6b24e8da1684a0695a1877b0c9fa06d725e9b80cec5689b4a901908954049ca370b68850da298a446893f4aa6c495434ab5e072915a17626e7e8dc34d618ec37b88a86744a6d2a99)
(br 96
(k 6 10 0x2cc7d0c7899ee892061ee7d2258e3dd670118e6b8b3226c73e586ad18e53d3f5984fd6663cf4638286519f9ed6653c04fa0c63da9c40d0fa1acdae95)
(br 86
(k 7 10 0x7ca1677c4c89b1c859eeb311a3d87b4f8f753ae41033db1e5e22c7d31e2622c7b1fc50d2f3db1c3d8c725c67a1acd2a9b12f23687a067b4a87f22c8bc6d034f96608b68cbc8b828b451787a1a81a5536d721a13626e02c73bd0d97887bbc779164db1e2624c21b2f459fdeec3)
(br 141
(k 6 11 0xd6cf5ca5c9f1ae9b0d727d9e9521a35cf7448bb0d6499215dbbc359ae9f5c88aa6c49b3cd74aa6429d1727c67be44499eef9887cc4e4a1ae6b3de1a29c294d6cf68873244d709d86b3d2a8f)
(k 7 9 0x10f10d4049b6384db1c45c5e1f2f20287859d2e12952668789b276ef63c4c7790d898b318e5d966b9166d711219d663da6d2a172c71de7b9724050d47b0c4a972bb2062e463c064220277226809de8b86886c8c639ed154aa6e5e99))))))
(br 129
(br 91
(br 107
(k 6 9 0x45c404f6758eb8ba7c60d7c28da21ed2acf0f6305371f0f61ec9926c9d2628982901588830c63d96d2b3f)
(br 77
(k 7 13 0x58c34226aaa19314fc5c8690d5894320b318bcfc3444493a9496543182fb928eb06f4ab060209e8909ec1868651124f13a44aee632f1434e5f2988f98493a4967e2823da55831f10d4052e49531759310939fa5f0d47d12ef)
(k 7 11 0x10d344ad11b274f727e8d8634ec943ba8649c35121ec2ee7e8493b1f3ec4e92e50d130d4a8cf2ac9715625cab21cfc4ac244ac6da29127e77a5e4be024bcef414a3928fb0cf25e5f3dd0c4892f3d8b20ef2f7dc952a24c4f9de979cc979ed5aeb)))
(br 96
(k 7 11 0x136ab3dc97a1e404589474320292c9ca1a630b1255894624caa9bd2a9b8ba9c4aa3e879438ba163ac46a54a7125404d64a901254f69b97b1c255362554e51b5c5189aa4e7d538b11aea3448a314e51b5d2acf)
(br 86
(k 6 10 0xf70a3599ee9f13e4987b9eca30b94493a77d0d569722e3bc55c4cf73e89314331927170ef3dd12ab5c90b4bc4b9f3174da9c4f92f3da127bb1c3793ed7)
(k 7 10 0x12eef13ef713ed716615d2a6b8892e46ba552ecf1de35c63bbe0a212c735d2a3bc8b9ee9f0f74fb5c1ad724ab3e36156ef1315c9d69f06b5c83bc043be7eb94ab3c4d8b97bb1e5e9908092a4049d5cc5d3e04ea6cde49c5d4e434d109d68bac46ce2809122348920c7168a959e0afa2f2546e6a9f24aa19253453a346120fe344e34312a235a3278db3dae26a9f4bdeea3))))
(br 143
(br 146
(br 91
(k 6 9 0x4342ecab7ca245860ad11f21f2bb4e9233e61220a7b226ab0be318d22daee7e9510d34546d710d89a0a434f9122d110d919f2435174167e955d8d145d464bd1341491a558e9b)
(k 7 12 0x1a2ab1a2868a39a8bb8ba7c2561212f3b11e9b828995d88925475ab44fe0a113133ad1684a3d56ef027cab4ac250559855a8da25462e274b128e1ad720a12a4dc145a49b86cbcf622c4aa6d3e3ac82a12a522682a6c4d89b3ad2a9914a255d61f31313b35a5536c149b1c9e9096386bc3c58c9d5626ac77d8d13e482b1e964bc9575868b5c8bbad46cf))
(br 151
(k 6 10 0x33cd72dc3456e435aea31de2749b5baec3e59e6b9deeb1825680f6ada8a6cb73be0a09b4aa6489936c186b1c86855a2eb9a8855b5e6a5b8bb2addef7)
(br 161
(k 7 11 0xd733c19e7186826cf626d26c735ccf4ab0405ca5e0aab7784d8f695639172aca322e9fc15aead1a231cb1a7eab13f9e8d24eceebb4a8f90e30d3446388ab448ac5e127c8c12c49d2261a22b174fe0a954d9aeb7)
(k 7 10 0x9f25d369512e25d1377aac8593e3db1c45d0d4aa26d7226599176b8956789b224ad0931ed369563b0449c859df3d4a826e1684a551368852d124ea54368d219d1232ac45667e60c4e1ab71f22e5318b885a7cd72dccf688cf19e3056ed70775ba6e1aa3))))
(br 157
(br 73
(br 123
(k 5 8 0x5688f869deb70f95c91a4364e404915b848adcc711e5b77cbc5b8b74f9df1b)
(k 7 12 0x15aeb11f1b28c9084fc044b909409d6ad1d6958b858cfc4aa5f1b1625192b278690913648c6da2b716e9084696eeb4a9012244262e45e36d116e9551b3c12aad9388292a990ce23e0aad25e41512569250cb014aaddd6254cf10d978eb4aade36ef20a1129b338ef8484365e954c84149584b441ac95122b19fa130d5b8899f42968f89c341f49b86a5582c7))
(br 52
(k 7 13 0xcf19eb31ee9f24aa8a167b88d9ee9f6b8f92546b94b0d08925636d167a8c1370d6b99e2269726d8ec10c73bcf7495121df1b18e77d0c7dc952a1624ea543bd3a9b0fe3bd270ef4da2f3f4b8953be3625e77a6d8e44d463bdee898690b1f7514fc86c6c454cf5186b4ac25a2b7)
(br 66
(br 123
(k 5 8 0x61be456adc404619fea24064e5b8b7202ab77cbc7ca2e30cd74f9df1b)
(k 7 10 0x1254cceb28d1b095406424043ad02ad1154d922958badc75917486367d93f3042a2958b8b790c6e02d712f46e0221246e026ba8d662e5f21d68dc04809f68d9fc8dc2c4062eb74ab3c2ae4a2544aa45015b8b79986795701163099390b49c85d8c5596f3f1630975885a032113e950b32553e4bb3c4aade36ef25e1df05928898ef82c942449b4aadc82840a3cd63ed0b4aab4ce2c4ad12afb42d82c7))
(br 91
(k 6 11 0x31c51b441f695639de49d2f12a9d0b233ccab125e77a7e898699c1369563a4f4321a4364e44cd1518895dc5c93a4a183334fd2797c048090528d121df091df3d4052aeb)
(k 7 11 0x1274ea7ed722684b1c75977171d699a4eb191315705157019f93a31d2784bbc18eef828c7898cf19ec74a8d733c75bbc3be1ac718e6187f3bd56f797a642e4a53fa1627dae7ba8c3e98645c7b9470d6b84aa3c7f1133e912c31372f638eb31d9ec1)))))
(k 7 10 0x9f344495f268c9c928974855a0c14da9d2b0f0b77da1e484f91d6958db3c16ec35687dc865e3e636f72025c92a345011d6955b901136956092744c26d2b0f92b1c7b99e49d0f24eeb0735399f1b4786b1ee652247ba36b90cf32a553210585b1c49512227254abacf711233d2b1b5b88d91b16eeb85a1e9524a97a363ad1f131864da1e23dd7053dd5aef))))))
(br 134
(br 107
(br 115
(br 154
(br 116
(k 6 9 0x14b0f65992f2712e49d1f33d8c40c7f4d8839e633a6c799ed2f3f0671ec8fbce7e144631fc891467593a2c2b27128ca7689591f44694ea54585891253946694a89fc5c3fced3f1b)
(k 7 10 0xee45a6d3d21e27e3640c44c6d6eb12128d826d12711ee0e07b4bcfc538449c47b4dc6de640c338ff1b5ba549393b26c7bb18a74e452c953a52d39297253cd162a66795b3dc9e1223d494940fe69ac8cf8491798a9caca129511719e8b27e2a4c4a5449c636a3))
(br 147
(k 7 12 0x1091369d22c5892b1b11b4da6413d160fe9b4aab446ce625e9da54f625e954dadc14a44cbd161ed6e2b27104ec553f2929ec8e027725e8b2469787f9da553622c1ee469d99d66e913626d3a8d8278f67533d16424516b68b46e2e5351547ccf0e98a99ea6a748a89567c6e76a3)
(k 7 12 0x7f2569da5c97a12a3015ac32f99f0f4fe5e8b01fe770345d0f92a3e2547705787a2e5e41cf326479a54b120e879219d90f8b838cfe3e22b3f91ba48b93b8fa8eda9b0478ceb1255361629084cc85173f79843d468b978950e6b1276a38daa41ee26979098f83dcfc9fcee061fc9da7c1fd2b3f4bc3fa3e9fdee36b7)))
(br 129
(k 5 8 0x9d92a3735236cf2362c4274aa48a62ac9ee7eb7)
(br 143
(br 130
(k 6 10 0x125055296d2aca648d8ab27e7ee92b225ca35248dda5127103dba4ad1c69292879cfeda20e79cfcacc6e6a9b236b7)
(k 7 11 0x25ca92be13ee9b6a6cb7055ba67e25c9b60cd44bce9458e927d8e5255313a60cec5baad47171175188b3dcab0b1ac88d1a682a32824696297548b11475f02691a954b86923516505476d4d88d9fca35b92f0accf67e19f598da541a47b2352e1a48d2ad16e91669584b9a6668da8c4b96614a7155bde6af3))
(br 157
(k 7 11 0xb711e3f99ec13a433e6693c1c31c3ecfe0e7bc14306668285b9873374897adc9f51c5c7487f33d8216e7f166cf0fe9f8d83f88da6ccee907f2c536c112a3fadc678fe17ccf11541a7c419fe364547f0fe41b3e4ea38b8713a427cfea32369b8284ccf7af88d1ac7b9f99e9711a3f8cf1fd52a313346d46b711b378b30f6829d33f3fa6de669)
(k 6 10 0x41c26e5f0f44c0f66791e678393f5b89b2add227e8798c4a944cf60c8c74843d3397a6d8221e2c64f5b12a58bed1e49d6e13efb0a987aad4717)))))
(br 97
(br 115
(br 116
(k 7 9 0x7f33c9c4daec32d2e1fd373f24e2ee5e25d96f724e7bacc91ac60f63fa649726e7e4bdeec722e918a0c6c8d93f4551b2faf92b1123ac8c7ba7f171631b9a87713c15a75979bc56936659fc1d65e26475919390eb498ba3e4e8b)
(br 123
(k 6 7 0x2dc908b798a6490acc8d87f938639ec2fa4c3fa4e8b97ab448897ab4fe13c569fc97932774988dcd52f25e4bcff27459272428da4e7d07f939c52ecb)
(br 88
(k 6 9 0x3b92725e91a4f3f46d12b713624e7745b2c20eef8792e63887a6c97bbca687dad997274587c98c4f53693a2e368f)
(k 7 11 0x4b9f479acc458ef4ea3c3385ba5e9b638b732c47c6d2e26c49d1bad8ef49e5e8f08fafa5ecb08fad837c9e5ead45857e1e97116ad13a25ea693b2745a3c9f1325e5692b799236582969d77a3c849367f12f4c95a4f48d4d5e6235968b878a50fe990ef4c92f5ba6d764248d294b73cc4692f4dab58e6b))))
(br 101
(k 6 10 0x834d45c4c57d4789bcc1c5170520b0727e46e5e23c7f11e2667f0b93adc21e7f90a5e4be0a2dc7f7cbdc0ff23998671fd0587822d1eb1939eeef)
(br 157
(br 59
(k 6 10 0x8f3a4113175d8b193adc2c51e15b4967f054b89f0b7589d22de0b3f5dc1c2dc82c1d76ef0ef8293227e97a6c895b847ac49995b9fc160e09b9fc8dd22c477962f960b1c609d2f7)
(k 7 9 0x1d2f71d29f0c17b81c67f053de0e97136414e27983386711a5f9fa6dd2162971d21fc4f97a6d82c718e4b83bcea17cef44b1d36b71de27c58ade3620b074b89793e3e4fe4bddead7b882cfc84a3c4793f3dd12b726445ec67bba43e91222445c9a8d2261449e7d47b058e93))
(k 7 12 0xadb1c6387bbbd12b7093a764a2c50545e368f0c73de9a23cf744e2ec10f745d6614b1b31d1ee9087a37174f90f49dde46d6e415174bdeead10548dde8b882b1cf709795682cc4ce8f1ee718394b49c414bb4dcfd6e49c82b1c85c1c5b8ab47c5cf774813677a94a23bd57231d249d627bc5d8277))))
(br 82
(br 115
(k 7 11 0x5994f4d7b91314e59bdce2f3045b1e2622c93b3c45b1d6226af37ba3c2ecb37ba642771742c9889f9dc6c8d91727478774d849ce28f0e28d3dc8b59845b3c939fd12a30fe4d85dcfd6626d0b8984f43c6f23e4ee9)
(br 129
(k 4 6 0x3bc97bdcc71eea33a482927518a7609d30b)
(br 143
(k 6 10 0xab07151c5d2317620e9f33d461a2a34152e23c833bdee3dd0520a7b9c492a3c990b13d936c163cec558a33a6172711e0f942d1eab4b93e45c993058f13)
(br 157
(k 7 11 0x3dc3898251a5c83a7c22546cf1ee3dd053d9e660b1c25c9f839de1de8f7b88b912a36792f20b073dc2c64a849ee8f26418d62c163a4c5183a55651a3c9f838bb7799e44d2f4141c60b07264234ef58b058e156c14143bd8274c5dee77)
(k 7 10 0x10549d1309fa249d82a4f0728c48d368b90b93ba491889bbd5667855ba4b128e2ec118e23c998288f264c17b8895190f3bcc7256f728e123bc7b9dea7212779321f582c7898a712f60b1c1f58206147b058eb111b53ba4a39390731c3f93a49d138da3ca330493ba69293)))))
(br 77
(br 147
(br 115
(k 7 10 0xad12fa6b2c0ead11de9ab718e24a97b1d3219cc7276975b83be76971331565a544a8ee19c8b65ac4254779f8774e83fb442a9dc2643a946468b1353aa9a976589a8894067e550ea97a2d8e50c2a9ec8799c8f59ba4265664593a8d8288eb3545c8fcee12a3)
(k 7 11 0x156c12dc3a58e7796f3b1de3a44aab4c1538689cd6e14d308e6c163a4c3f9164b87712e958396e156b177b2c558b12756e0c1538ab5b98f2f4988f31c55bbe762ac9288da566ab78fbe45583b9c51e32c32e7e775388dc7d0312f3f0e93ab441d53a775b82b4992a9172f3058f0b0b160860a9dd25196e0be3badcef9d856982a71d223c9515750c8f3eba582c718e39add2717))
(br 137
(br 115
(k 6 10 0x4ba4697a36e912e45ab412f5f8d89892f414bd2387b2c3bd5f4bc971574bdde678d825ddf3b4be06b70771f91f5b84aa5cf9378f6a3276a69325693b7494f2ae55e77095b85696e4cbbe5ec7)
(br 119
(k 6 9 0x45cc72ac4bd8e9907ca9d26ad09755b0445d2e6384ebe4268eac73b87caec7ca4660b1c3a91a3e52345cd2978f91b49a06b7)
(k 7 11 0x1230691ec8d65bcc82a2e9f19632de640c97b2e0a27e99d262ea727e1de660c1ab9dcbb13f1b12703978772744a91a8d99c7c982a30d21ec8d6888927685df434c5d052352a978fadc11a7ca5e8f087d3646c149893246e94f92f07d97a3ec18583b9273f0d23ba172f24685a1260c7d6ec7)))
(br 132
(k 7 9 0x3bc52d1b9dc1c9dc7c928cb87bcc83a1e16f158f865c3e6a27c65c3d1f58c8c23f154682356f1f5185b8c177a033b47d63170b7266364f44f51538cd52a12ab721e8fa464f636cb5890745c1d4ff1b2364c62f0f075a0a2e1d48d9dc7d46e7)
(k 7 14 0x41cef11a9f93ab742c3b8bb5b98e05da1e4d3b93f232930b838c716ebb8b8639822356e4bcab264b7304ef3b18e9340dde132bb31d0f0e256897aed325bcfc97a2c1129ebbd325bc6dce6b20e1dd078583bd5e2e4bd0f45c8b11a549171b73a8c2072f6383ba06b716727aaecb778c713f3a93a770ce9325e4ccbb77b2e0e12665c8c29c31ec64e9ecef2f878a31573a8b74e9dc87a4e2f05))))
(br 132
(br 57
(k 7 12 0x163233cc8dc5cef1e62c49591b1c8b9deb7146cf09f83858c5d6e0695bc4c4fa2e79a54152651827d47ac58e2544abe5de22ea32c59f3b40c46d9e43de6cb0cb3be3623ca712746d1eb721e93b2e2614d91a4e92a368f0a723ccf8da4ecb58832e273121e8987f23677250cf1fd4e47c6c4796665c9d46515274949ea029291538cd52ae7)
(br 72
(k 7 9 0x8f23eb71de5bb2c8384acec5892b1f5b89712a58a9c4a962b765c8c0839dbdcb12556f1716653859926c712ab79d87f2470f09795bdd96f314e1ed6e236b749d961973149dee4a88f2dc8f93b92a4693b2d62e7)
(k 7 11 0xf73bccf1de67913639ef3b13e3dd5667c7c7787f2adee67b2c4eccb9a92731e2629a8f30467b2d63230b18387ba4d5a44cf718e538ef55ac583170cf4b87f18e67889962c79da352613d4bc1ccf26af765bcc52d132970746d1e29b234947b9254acd5e646d1323e93bdd5a13d4a867cd5631b2831f48c3dd1e3dd2f3b12e47c4c6785892b351ee58d351e3dc954bc9d96e7)))
(br 137
(br 72
(k 7 16 0x1053ce1e973dcef08ba3ddebb1ce4c9d223c47c2de6c71271cf0b7490b08d45b9de6a715f3cd4e08f54bcdee1ee1534d5061e7721654a3c85931afa9ca6a16938f746ebe9773b2c6392f9387b2ac6381469b230892ac1458c5d7677083858f6559a4689129311258c0c0e24aa5de63cc977cb2e7e32c3da0b030eebb4e94d3cc49c1493a061cd3e77b9e3624c08d4bd063ef3131658f6e7127a6be5eeb7)
(k 7 10 0x25cf70f725d5a23c42cf9aba5d82ef11777aec8d86342d827ba063cc7b274569d279a2cf70b14f55277c6dcea7276499ce40c1d46b45b9d5a116e77484ee169360873c2de6c7093c8cf353825c8f54bcdee21ea72467c8a9a6a3c85a4e11a49ceb45afa5dcecb))
(k 7 11 0x216e940c9324607f49ba62e41c53ba6160994792ee973acc3d9321edd222e155cee945b1c42cf983aac859269d9ce112952169da3e7399e7e0e677077a6a24a72553a224958d844a4c254f6e729af97badc4a8b7748e916f4d5891f20eb18587b9627712a274eeb70f6589323a8f72c69a8f12a255d27ba5dcecb)))))))
(br 130
(br 86
(br 101
(k 6 10 0x7cb0c5c9a226cb97c8b97b895a067b10995a070b87a5c43e1224281c3d36a71a226cc33adf226ceb81adc7c9233e44851f55a1691a5d722ddd643cf72dd86ef)
(br 129
(k 7 12 0x3dd564b9173bd0b5398e4f88593ec73bce7090a72dcf61f5f213f258488ba9cc713ab798a6c7793e63897cc44fd2f98c956eeb10b50cef4b818e2e24c7b97d0c9ca8a16431c5e630b25eef5387b63ae41853e3ac849ed6ed7)
(br 73
(k 7 10 0xef0a78587cc95de39c2419d663e44f9f3098da6c22c9b538164fa970faa777ae42a52e4f884a3cb3779313e474a929287c92e631724692bbd6eeb01b617370fe54c5c75c1d3e0f92ce868d9fdee09e965319faa436be56e21645a570f1234950947bac9dbdddec3)
(br 143
(k 7 11 0x9727c929deab31c63c4c1a24aaad2e778614f81eda21ed2a975b8b727ca28fe1ee5f3113f0963a6c1174342d2e4f92f77845c2c19d367b27d8eb91165994615c7b27cfe5b8c745c1ed8e4fd2492adb210f64950a3e8b34547b38b443f90a3da5536d7)
(k 7 12 0x13e511846389b5b8614fbac31d361d6614fb0c4d96ed710f3dd2e6b89b638ab77ae44f97245c9f4d892a267d12eb93adde13eeb2e43ad314f8f69b6384be62eb22e77c256e0f6c720e425de63a3c1f4a217c84bbcb2388593f8909f4c29f618619fc25e7b6898e9b2dc46cfe9f6bd5c5b93e2dc9f4d8c727d864bcc327dae1ec6b9ee77aac2c8f730a7cfa35cc709755bbd722dc61bdc92bbe133b)))))
(br 78
(br 116
(k 5 7 0x35c5389b6b90b4f84949f3bbad6f171364c6164f91742d4e6b9254c56f03)
(br 146
(k 7 12 0xc327ca70cb40e1275b3c40cf9196b998a7611ecf8498630c9f40dae7f11f23c819eccb4b90332d4e40c3da55ae9b0778b83bbe503448d711b2ee3e44cd781a452ab706f24c175d69f1d6cf30d1e2241771f48a556e2acb70ab4b86967c2434bac5bb0d96ef)
(k 7 11 0xcb1ee6b96f0314a61bbc3be9a0f68599f030c333e9aef658559869cb2e7a7d13249848dd623cb761bbd97010cf658f729ccf7c89932d1628c991464cc2d3e1263dd8667b2ddeb9292196ef9e83be7b1319667ae44d96e81b5e7295)))
(br 62
(br 101
(k 7 10 0x212ab1364f5527b0955ca130b152c30c3549f268c1c8990342481c4e1ea7054cae7a5c88dbe44baa586f70f93452e24c98a067c94d688d19ea5e1203dc3d1b4baa5d6cf093b6893ab84abdc3dd561219dbdd26975c8ab09ccf52f0b12ecf84867c9422d27237589b23d86ef)
(br 129
(k 5 7 0xcf21642d174f91b1ed4e26d8e2869b1168da7daee9)
(br 143
(br 116
(k 5 6 0x25cbb12e459355da7c4b9164d91b4fb5c4f89f2a29f9ed36c7)
(k 7 13 0x27d6627dae2e4d767cf414b54d664f87163a6e620ab27d0a27cff3d6b9350e28598e4fcf5730709726dae5c84bb44b333c236d14db5e7af31362ec544f3a98f67caad2e22684aadde1fc8b25c3fa36b3109478d2bb4f822d1ba7ae4479df096793b1f24ed6226d3e8f2122a69e4d93f426767b6383d94ab32ac9727c27d0a4fd1b276c73d91b79a6daf25))
(br 157
(br 99
(k 6 10 0x45c61bbc2db296896d98858861db6533f09b3d93e679281a53e673de7b071219ba56899729290b9ebcc4d53e45c4ac1d36e9)
(k 7 13 0xbb46c8dba459a662ce362cc3d9f285aac2a64ac39f9171f21d6ab30e2e672da405318b93189859a6ca992cfd1b47844ea2405299fa5c929518bbac153259fa2e2547b3a66a34aec498d31b4fc1c3389f8485b6629ed4430e4b3f0bb4f9866783bbc5d9073cd86f70f7559664b91b3dd3e46cc30858da7cfe0d19ec6d36d7))
(k 7 12 0xcf31c77952c31d2839ae679ee549311d72577aac218fe808c2589ee0eb9fc95291af351563fcc60e45c75a173f0eb42e7f3574a7c26c9f68831d36c327c4f9de7baae622a4618eb25d56ef31c21e63a6cd746ea235d629f92d346399e2a5862a483bbd5610f9abace90eb9f8c327eeb94a27070d185875b0c31b5e6b1b4fcf431d363dd1b42826e46c7256879d6ef3dc928cf9ec6d1e46dd293)))))
(br 158
(br 38
(br 119
(k 5 8 0x245091721732f61a642769548a625cc1c30ceb919318989526e3eb70b9339ee11f2b47e12cb)
(k 7 12 0x3dc8db5c1edae7f2163dc8391b85bac2e50a2148f839eec335e9223c8db5e76051a367b4d8fed71ee3dde642e36b98facc2e5321869938879b5cc33f84ca12b985909122955b87b30c3dcbc4ed1f3d87b26ac342ccf0727e4c65e4aa3eb74db1c18e694d91f5c83cd36696b85ba6c4b9464d96ed70d75187b4b936b94286bbcc539ee6b91b67d0c67c2c4fe626b82f8f69b8fadd22d1))
(br 54
(k 5 8 0x3bcd1041424599a52a74bac658c774b0c4a84fba479b44953f88db456ed7)
(br 101
(k 4 7 0xcf3dc5b99ed1068cc536255d66189b25d72ef)
(k 7 11 0xf735c799d2c712e4fbbc4a9d2618713a495758b76b97231cef0b777c2483bde76770d731dd24246399e5b90977bac31d3f4d96ed74a8518735bc245ba6c46d3646d6ed76886b99ed1136c73bd728507117cef2cda22dc6396f134a884aa4e91de63863c5612952367798e425315bb453611b31d365ba545b891a2a954db45ae31c2b33f598cf68d0c2cd2e6798f0b3bd731f))))
(br 54
(k 7 9 0x4d13ee9166478f73bd9641cc745dd2c316e32ce246c77b2e0225c9f31c8baddd2eb20250cb7688a4c5c8bc0c5193e5bc7dd2d71565196e41cef2dcf7618b733cef09dd0d3126a94529173ccfe25ea35bb5da22070f14f1713e6396eeb20e6388f8bb0c23c9f22ea39d8449171781b5dd34d)
(k 6 9 0x3a435d0248b4431d3632c4ba15de748d72dc5ba449898e7791b6ba6da24d149424ee35e061aea5165d227c9119e63a942456e2dc8f7790963a6c40c3d9d536d7688d725c5993e63a6d7325))))))
(br 138
(br 86
(br 115
(k 7 10 0x28c8f96695202e914697be48f90fb3897a2d8e1052f7cc4c28ce95992f3a58e18f2f548879d5a3311a23e6261fc4b98e8d4a88fbe51751c240fee945822d317b9fd523dd661168f26ef77c88d2dc7f1d28b1139888284a3c23e264065e74a6d8ec30b3146d145e620b3469ac7b14d496523a62e234a930e5e8b123599296892f8ba6e1e252d111b51c5e12d7)
(br 101
(k 5 9 0xc317226c952a5e643e167ca5c246859213453197c3d36a704c67ec35489b688eb425f2b7)
(br 73
(k 6 10 0x45c89adc4f92f213175bbac45d3e3a49512b2743d4e12b1b3ad6e9b12e0f7689d47ca354eb90909d3174f874c5cf95b894accb70e9a4833a34a99ba269f0fb5b8ff1707f9bbe5eec3)
(k 7 11 0x27c8593ec7226b712f5b92f4fbac1d29b638e94fb0c45c9f4beb2d70b731d862ad3b0b727d363a4f761d5e2f31068b5cf791a167c8f78b90722eb73de77090f94b9176b83d90b45a5c859864fcf69b63ae48b8b7212c70b34b96ef309f41dd6234a384c5c5bbe5361f29727c978e927e463a49f8bb1d7226cb70d14daac9f0b726c8b9096654bcc84c5daf1f))))
(br 78
(br 116
(k 6 9 0x9b24e6bbcc26e4e6bb9c73c2c9da464ede6244b98590b95a541fdae5b9ce1dc93226e785a7c4d89b738a714ae785b447593649ce75389b3ad6e2569f13f3b47c4f9464693f4db9daf17)
(br 104
(k 6 8 0x1071aee71cecb117518a3839071076b936a373826e12e765d341471721228daee73f8a735cf945c4259645ca36bb9d3725)
(k 7 10 0x13661c862e39cb77cc94799ce35cb739d3e26cd724c23d864d89d92546936a36bb9e2f010937989f518cf6592735d1727c53946f99289f4cae45b9074d907758b76b86bb9e0214ef339d1721232d7239dae7f1ae4edce7c8e728e2e9b0eb7c8918bade4a16e9b117739365bb5d8295)))
(br 70
(br 116
(br 99
(k 6 12 0xeb27e4fcce60b0c44d270f0b927d86f714947d360c316e7f6d9d91f7589f182851314dc7df624e1e4ecc37bc5c9d91349bcc61897cc536e7)
(k 7 11 0x186f7136e7216799cea7039e1e9b28dae1aee753c5c3cd3b45ceb35cd235d729521e6b8c326ad77b88d9d707858eb24a8d9365cb0cd78b88db5dce9f057cfe5253ec309fa4b5dee49ceb4ec939d70f8582e64e61bdc524fe17c7f1be6a1fe76d77988f1225c9867f27c930d24d97229c48a5e4e27c8f619af4911b4f9af3b8b89b14b3b30c25daec127e858d787a2c4b9315285f61bddceb3))
(br 74
(k 7 12 0x39c5b98e23ec11ce4fde68bc952e8d96747e261cf3d84a6c18f233e51792bac7391b41cf3a48679e68bc7c5b6921067ae76089dc8cf345c84a568bb9e4ad709779887bcccf6581ed176399f1f32d32b9)
(br 92
(k 6 9 0x45c2cd1f4bbcc29de64f8f36391f7cc4c23697b3d3233c4bb5c2152e49b1de633d966b11759a0e45d326591f29cd73e412742d251f4bacc49b1de6f7)
(k 7 10 0xe751acc2965e39cf389b1c40a1f17073cbcf78b9320c37bacc7ba26c7608f931c639f239d8721166a30a579879b1ce747df31392a24304828494a658529aea9109839ee6bacde630c4fa6cd71ae92851cee0e1af231ef2779acdce2cc2cc8b90a5e9b16d519eea511639e5e7bb0c24a79a76e751b5e2f01))))
(br 158
(br 46
(k 7 10 0x11b304e91828d9eeb70c760a362369f7bcec3a5d6304f76bc7c6796ecb18e27680b0d6607f938c75ba44504fe5bb5c5b9ae9b4abcc1d70759875d246790963ced2a31c4da12b73a5a219e2369147a549399ed165c2c18e8f2cca9618a30fe9513e28d2ab729aa96b9212a44250ad1276a0ab284a5536e7)
(k 7 12 0x751369973c04748c37b8c30b961a14359d27ba45e633c48a1ee9858992128573acc136e780842d26f35c89924c6b9d69730c25c935c922f339dd2c70e23dc74c2d222e467c2c28dae4db9d0ad105ca666a9507992b35738e91d30b7583ce124acd54d1ce5193ee96b8739ac4f8e72cccb4cba58646c4fba4cb0c74c92a31ce2f305998e3ce1e67a5d0a27c35b3cc74cc2d726d))
(br 166
(br 46
(k 7 12 0x89a3684cece71362949b04fd249b52c5cee6586193e63a3cb322683a6dcee909b339167b84259ea3075a3cd754a7c9b0a3849ae4dadd0a1d28396f3f1f31b11751c24479465b8a92dd3ef79d875b3d9611ea3146d7047c6d5291166424f747a9484a6dced1)
(k 6 9 0x51cec5591322e79bdd2e45d46850cf7cb2c7b897c5ce7838e73dd960de1fd2717212cf14a6bb9d46146d75bb442648f0ee9f9d8eb30d26658b7264d7053c5cd13fa95cee9))
(k 7 12 0x1cea52544a9319792f6b92f528a313ef75c9c43dd8625e224cb7bb0e6220e7bc7ccb5ca645ba1616e9ab9c2167b9de767399699618254fe5bb9dae1e7355c84f8e22769f1eec33fc5ce716645d4e73c2d4ae9))))))
(br 115
(br 132
(br 137
(k 6 7 0x47c45b5c458672dd36c716e57e530312a6189563bbcaf9e69d8ad1ad3123c49d36136c7779f69af9)
(k 7 11 0x7c8f39aa749da6a7ca528d2b44a61e4a493d34cfa5826b446793e43d674b1ae5286bc1d3e67a766a2753b1372933e061724d8d29d7ca8c26a9d4a860893658ef31d1f3508b6598ef93eac4409294a84a52af31164d89b8fd4d8e146b347c8fa3635de73f6883e9acd10e6957794b0d79f8b3a5c3d1b07d06b28cf64fb5e3635c28e96b383da48d92e1460e7999e3cd661ac956bd466b3d))
(br 137
(k 7 11 0x1ae46d6ed107d4ee36ef14d909a229a8b63879a52d115f5b6532b4851a1329552498b45214d83ed04988fb4d77c3c9391731d3629aa7778c11229d5bc0c31c49e369b23660bbcfa0fa8b0fac10b913e7da6c6d1a2628f07598a6c93ae449cef449f55a11f27186ef2dd3af9)
(br 135
(br 107
(k 7 9 0x1ed2a68a5c3da9c4d4fe468f68da8c9587319ca33dacc1d3172632f46867d2c51c5d2f9384e9ac3dada9511aa39aa2c48474a951641c7b25d2a2be236529712faf91b56e527b295a21d2519dc6f0ba3e94b5699d669b)
(br 147
(k 5 9 0xad0a5acd363bd9667304678d13bd969d04bba69a989661674d19e9d488d1529212c5868b)
(k 7 10 0x2a27f0e61cd2fa8a343a53d9f85da8a6c7494629c35a7ca8acd1a31c9f09d8fa545451a9eacca691a4eba5374f18e5988f3056223c63a6c8b2ce4248456860a351e1ad36c70c14795aef242b3a2b0c234e631d8631cd14d93511ac311ba6a6e420feb90fa9b14d0b268a07294da35d20898ba34b91176896645a6d4731)))
(br 131
(k 7 12 0xbb12a13e9b8f85da968d0ba9b59ae47796609fa369b8fa54a32cd722ec5d93eb113aa352cec234ad9f89b818c329681a369b908b91669b51cc40f635a7cb689d9da8cfe27ca5acc30467a5a36a346851b444ac0d6e2cc3fa7c9fa36489030ff3fb6a5536d7)
(k 7 11 0x8d3bc8d8a398a6c51ae44e88f58b0c4d9669092a23d6251c9c2b48da2898c85764c456d158e2943a5364bd76b925ed79f92b0b33391a5693a9b13a568d723ca3bd92f26ae9ad8e995a2e4f0116e5989d46c749163a4a38dcc536166a30b38bba54a4bce90e94b93e67a7693a7427c7f33e7693c6d723a427d362de7f33d473b1d25199f27046b3d4626ca313f1b74c5c3e83e9eccf4ec85af03)))))
(br 139
(br 129
(br 78
(k 6 9 0x12f44c49c4dc4d4e6bab435d6235e26c114e26c9f6bba4679aea327e47e2614d749de622544aba5d626dae3ac890de3b8fe2da5522b7)
(k 7 12 0x9b35c2dd3651b4435cb79f8d745ba49fa2627d1b428d729cc70759af354595f8da7dd24d52709aa9cd731dd24a8d758a6d827d09f4c8d73ac8992a749629b5b91322658c1ce90eb7489b0b6d758ade7e1ac951aee922652a8d1614aa31aeb129e4f8b3295aee98d82ddd3311462ddd2eb44ca51462365ba6ca3255d2d760a346b85393eb935e424c45bbac4fae65e31c4d89b2acfaa713ed711f2aade26ad))
(br 143
(k 5 7 0x6bc845d98e5289f31d7209f63ba5d6fb14a18e4dc85722dca30b74eaecc7898a93bdd6f9)
(br 157
(k 7 13 0x6730475a742a44bade2611f6d1f5633f1631b12f3a5d63a4b163bec58858a368f304fa063a6c52ac67e8da3c5892ac119ea3468ef31c77a255a11f2711eef4ebe423d866b9355286794b27978d727dd22dc9f13eb913ad712e4e9768db0e4301)
(br 164
(k 7 14 0x97a27292c448972851666b8bb46e6228cb949df228c93a626bcbc61973210b92523aa6e6214a8b939aee987813661aee5e5189f31dd33114658b5c9f94a2951f277d89b22c47aee268d1465b91e4845b936a33a487b5c558a37c8d72ddf72716e518b774bac7788f7cc4cee9d07ccbc459ae4d9d71328e6235d723acc325e518eb89cc42353e0b31353ae526ad)
(k 7 12 0x31c61c84b128c0fa4ecd54d9090f749473109d305362c63614658aacada6e1e28c52ac5f2304ad28c609f2b77dc9c879f62dd4613f0f74bac4d9de49cb73bdf3132265457244c61c3ceb19e619623ad3e671f67ca4231e262accf27cc758d34fa226519c43ad4689b444f98ee9089d458eb9468eb30c1d72f28c7598313a6cc47d2e55a85)))))
(br 124
(br 137
(k 7 14 0x1f5562be79a9c8f27d1a57c3b8799f596819bc40cfaa723c57e069f4d85593e7d2b55307136608c14695a11e932a41368f61c9e9a79b1c3cd1a4c48f4e9092be55cc55a2be9d2463eb7047a4cb74688f0ab8fadd3a31c3058ec312e305d6ab3e884a3c7d03a8fa9755c7d5aef)
(k 7 12 0xb74ec7c8fa8c77a3e053a2d96cf31cfab1060cbd8e25e46c9d48c9c58c24eb5b87d2e4eb0911f56251c9d9f031de548fa274a313b2ed03979469b98851a749092a8d0671d51a5693a9b5c865c858616e9d0ad3a8b74ea8c33c67c0cc73eac61211e671e73f0cf27a742b5122accf3ed1f23d3a9511e52a8c2551a23d3a29ccf31cfab10a5479f631e761567d16efb81cbe4f07))
(br 121
(br 143
(k 5 9 0x8d59a4e11ad12a62649d9f0f13d068a76a72193893d4d632a4d12cc1623f4bcfdaf07)
(k 7 11 0x5ca2cd12cd2e14a7b22d8f0f1666394f44d272a67e167272e4cf07053474a96930f13f7d93f15b49a5c1e4e18e67c9c4e91b0f0c74acfe1229cb70a546b1e26930b9679ae89828da259b3c89962c78494b16e5dcfc424a5479aed11279e946b30ce294b91f50949b1e0f3b0cf8492722649d2e2e59e8b0f644d2e67aa49190949d133a52e67b461e0fb270979f89733cfaa93460ecb))
(br 145
(br 137
(k 6 12 0x14e6b8568ab32d2e32d4f0f0ab4795a5bb5e7ea907708d65956971d2a78785d9529f839ae5bb4447e52a69071332f13f1f4fd494d89f24d524256ec718e2ac3ad1e9347e1eef)
(k 7 13 0x77b2c58a7a295df3b35c235d20d16793e6b11a31e9e951494f98ee95c87799c9731d863bc4d53e7799c5589a93a953a53e779dca39d2977593d07b68a74a695a5344aab6ae8516634468ba5363a5571f6bc3c58a5e09f31e3e59a55721766898e9518e77ac67613e6898f0f9890f46c99a369f12ab33444a962c76bc1c2753e4695a2569529aa931d6309))
(k 7 9 0x5491a65c3c97c0c4f60f3b09528cb7818d1254235464acd425d2a262771f596a987bac878488faa5c3e3e28cb181b5c1c47d9a84d1c4659f55227c5d23e81a35a2174388710b23897c7368a3546234549f56309))))))))))
(br 86
(br 130
(br 105
(br 107
(br 73
(k 7 12 0xeb23f1d2c453a4b2f21292a7c0fa9f8fc849588ea771f92c3427e8e1574fc967e4963f0308aa628b2165e51c92a3b3f8189d97c95071a492a455235cd0c22ab945cbc4591d4c53b3f8a54c50b258f92f27e3f87f90d4e0ed10de28c678f89b3acfe13b3694a759fd3f115a1c7e3a14b1f10a36cfd6223a989b445d148aa8b2b0db3b09522cbeeb97892bac9d87375cbc2f86d52a8d3f17)
(br 66
(k 7 12 0x10313ea1a5f1f1f44fc52d256613f919ec8993f8fa7d8e07ba9a769f81c944f858a7e07090b33796e13c4a8da6f559311c46388b2acda75947131d652c942f8e637a5498a8a1b47127675a364d9854b494fc5c2ba5e0a59fc8c519372f3d92b46c8b93b8d9fc4247d9e87f14aa3968a5929853ed1)
(k 7 12 0x8dadc3fc8c3f963171a21ed8e2ac899ed172f12a255662549d559464ecab4d92550c55cbd164841fd6663c95090993d8fe518308f27b4d87b4bb44519561fd371726c7c4965e2ae2e24b1f598979ed8e0fb25425174fc44539164d84c93a7f2124e9ed6e0ff1b22c8493b929ec4d81864b3b3d8fd3f03)))
(br 92
(br 99
(k 7 9 0x97a2c9507f3bd2f3cc4425e161fc975b88b1364d3d89726c8b2469d9ec7f1f08f9ed2f0308b272978582765f8ba8ca7a7685a5cde0de975b9234951f2548f92347e6641d1f92d249190b26d3b8fb44f685)
(k 7 10 0x10324c29c499fe2e24d2f47c55d3e42f712608537c5d2e24b1f213030834b8f23ad0a42ceb3fc5d6e9509315654cf7074b90325e935383d91f3fa541ee7693098cbc7b49a14388cb3c9131ed0a975bb4441d1f4d868c1c4b5453ae5f175583f88945aac9353890a3ed12563463e484d19daac2b8eb345263dc8c1bca2a5a9c98d0a1633b162eb49c5d2eef))
(br 82
(br 99
(k 7 10 0x4592d44496a228b25f3b37c5c5250a5250d8889b4ee3e13647ceceb979ec8190a3fa7e2151f83868a3c89a9c215a2a397c2c9589dc7e924ee1a26c7b8191312522b1747cae0bf1f58897a271f30d2430b450a9f)
(br 119
(k 7 9 0x9b1564ecf697086cecfe758a722e9f2767593b4b934db111564f855cbd4e27d2f0309b07bb44c33b3f96322f432570922e50d2f3b3690725dd69322e45ec226692a5c75c1c2c68a999d717a48146522772f30a7da285)
(k 7 14 0x499572f4591d42cfe2071d42c498df2f11649ac4da4ac9b3ac524ff3b12a47d3136c0c47ec274a62236574542ba24369d6b1186921fc6168a149d9d63ad25436364ad314eceb9787117d46934fc5c29d1368c1c13f1f4c62e4c60624d071438bac31f4a853cbd1713f3b8687b08f9d94f2f27da2f7)))
(br 117
(br 119
(k 6 8 0x91b1c9703ec960e48d2eab03ec960e931133e84f4f27d28e51d0b133391348c91b2d2e9f12f5596615685059aa8fa934b83ed5d2f12faaa4ca2a1213b33a5f553ec453f17)
(k 7 12 0x15259c1c1fc3f8854b9254c5265f5b90951489a4a7d1d292a9244e3a55513848459884462692dc4a93ea1428a8aade5faa897a0d4998897cc4979f64a934fc5c2dc7b47897a2d2511622cbe4d8614fc5c4fcf62c458cbd174f9f50a1d29f4be22c7))
(br 77
(k 6 10 0x14e276898d18f8cb91aad2eef030934858f9032153197897a150305723a6142c7d3ec70ab778639ecab18f2f98c1c5990344497a4d4e23a3f92a4d23a42aad2e639315151512631d0a5f2cd3f17)
(k 7 12 0x13f2b0a725e56988b3206abcc53f17059a7e768bbbc097309629f262a78b92b1571f1a32314e2ad2f1720688a7dee13d47d562ac8fa4e768ba5c27e3e4ee2eb377883bbc1ec8933842cabab86d33a162e9f2224585755a0e1edde971de54897c5c2dbbe224be0665a9c8b9629788f2161627a344c21b562854fb1e267d))))))
(br 84
(br 97
(br 73
(k 6 9 0xef2131b26227b3f839174bc92a7b3f5b9454245bcfddeeb27e4ad0e1d6839c46d083cf662854f89fcc5450db0953c3c1c6b232c32e1e97d2e6243e12f7)
(br 101
(k 6 9 0x3d9f275cdc4dd0f3dbdc7b899a62f745afc988f64d839c3cf721e7b9fd32a70fe4cadc48dde839078d9d60ce8522c98a12759fe1e9f)
(k 7 11 0x22e77a7e7f1de9b22c4bceac722e296870f29b878990f29b63879758bf3bd1610f599d6ef8484ec3c45a76f72a24ebac3ad7e43d4e5b3ec446397e1ed6e2cc43cf72fcc45fa1e7b8b33addf0902748b3ae7aef919ee7d439110da3f8ef75d5c24b2341e523ad254e91b48cf93ac8da1e639d7079e9f445d0f928439792f83cc53e85)))
(br 117
(k 7 11 0x2dc9f22c0ef31eaf3d4f9f427c9d9de875f84b1df3d5bc24459138b83bd3e24a8797afcfa256ef84c4427c4cd2597a1d7e13e8bc945450e4fcbd8e42497a2f311174be6226e9f9ee13255bc0c77a0e2632512f2c825a7663171df095ba4c0faef0ef84a4d2e5f898a4a848fb0f2aa0af4f555250af3d3ebbc484fb074f840e62994256ecb)
(br 132
(k 7 12 0x29c5398e31df2f308dcf57e5398e27a9765c2c43d2e4453d5f887b2d0353903639ec428a78891f12eef43d969f0cb7ba1e24e7e81892a233b7795128d3d7c898add0f27a65bbcc7858b724c92c0c38887c9481a2e77d54b3114f9cc45ccb7793e12665c3c88c5d4e27c4fc458e9b18e5987ba1e8fcacef1ee8f9df033d93b48c98c0c854f88bbbc8524c3f98e518f728e868dc7c92c0df287)
(k 7 12 0x41c87833c3d3ecb07f27d2f6589313f038b84fb2e1ea722e85a5e0727b3450a27ca8cbe06c714e49a062371f21493ac8f327c3462b2f2067ba28bf4bc689168524c43e4a97c0e6225c10f2f215a2c7093a48cbaa832e4697d161a24c4be1ecb98a9d3645d2f25f1140c53898cbd0e859e62762e42afc4be16798f94384da7d0ac710f4b83da5d7e266bf41c339164ea7b0f4fb2cfb13))))
(br 99
(br 66
(br 77
(k 7 11 0x5903d8e25791a1697b443587528b0c48cf64f87b27e6623ab714a9f8b8fa1f23dcbda226252d2498ac3210611d47b91b44f9619e45b897a47333d93e0c27b3e92316d3bd73490a3213e58613e5f10eb30c27b13e516899c474f9338f921e8f946578b8614f877a1f6b21e91a3d86858859de570ea42cae510ef4393eeb2965e8b)
(k 7 12 0x3dd17030b4676a51e6918d19da2ed71eec3025e2f3b8e86175891bac8f6187b058cecd64fd1f3da5d72b703ea563d916878e88b1f5d60688fb3b3da5d7225675a1c97a2c309ed4a1f52f14a2c51627aa4c8dd68f61bbc4f88f27dd6405612c298be423c8b9c87f2c4614fd254a0dea325e8b5c828e5a45a944b5464bd16b96884e6562476189a6214461a4a7a8f15730a7d870b))
(br 129
(k 7 10 0xeb0eb97a1c7b0f6425319d892cbdd69f22e45c614f8eb21a7c9d6790f21853e344eb184f75197a6c434f63ac529d67b97bbc95a6221f315381cc9b53cc62e2ef294ad31848a54c4eb97c2c4b93e0b15992f3b2127b4383bd1f3da5d721fc7b27c4cd2577a5c3fa65d61d48f9324bda27912f7598536b7)
(br 136
(k 7 11 0x1172928bb0ceb23e4de2f0911f3687911661a4a94458849fd324244fa2ce21d6a8d14a5424c2109918a53ae5e7b109919170c32375a7c5464683b0cf29b2125c88f07f9da658621248d86794d9334ec6187f4fc5c5ccbdd6b704bcb191a2d0e0f73b528a712d91a2d722949907b97a2dd612a7b2de1222c1d67f1ea648394a5988f759e44ad324251e12b75a3c8b529b586ef)
(br 143
(k 7 9 0x1ec184f6a52768713b3dbbc358f65cadc3f9730b1321f3090f63d16e919233dcb64a1e448cf32d97a6ca58879d89da1d2f7795713b48e4a2a31548e5e874d8a526d078584cae425496cbd453ca6d6e5b)
(k 7 10 0xa798723276a9c5c22a1e6a2878b9072a32f61a6c84847c5dd661861c5d2f4d8955cadc5b8759ecb9918eb26c3d9f4438fab997986ef09fcf531849864343fcc62e424c379917344c383852c5c5cb4445b0e5f0b)))))
(br 81
(br 77
(k 5 6 0x2ccd122f0712a21703879314449890f038ba9c22c3db465e46de622c3cb462ed7)
(br 133
(k 6 7 0x9f43c8485f23c426629f8bbac45d2e20e854f8f940c4ee3625613175fa940938ba2d7e21e8b53887a3f0934449c5d3eb9)
(br 63
(br 168
(k 7 10 0x40c4f9269dc5c40e1e14ef97b88b156d129e2e23e7c91f81bdc98a6e53c5e128720e3de06425f241cf76891b22c4594f1c5a2ab23a2fcf77c93f3b8ba948384c60649a7e2eeb08dcec8789d9ec9f8fd4da213b68c7df24953b819531a33b15375a364de769f0a5459314ed3775a4e2ed7)
(k 6 10 0x11f23621e06d741cf708fbe5ef090b9295ee2bef72067ba1daed105154f7ba2cd15c9d72f20eab09314e878487ca2c4bb457222d2f2071d22af952824d170346daf17))
(k 6 9 0x42440cb33461e10f52972ab8ba5c87a1234572a70a581855b444395717878b323ef9127030932ae1f172fb5c3acd7294b3959f2424ab818d72e44aa962ebf))))
(br 75
(br 119
(br 117
(k 7 11 0x4ac42a7ca1c2c9682ccb62e29f2d9189945c3cc95099d888a4296d3d092062948742c9686ab25a476069288523ca491d9da224765a598b93211f2d2772512581d0e12b7206909334265a4ee4a4ed2d25b118bacc4250e4ac2132baaced3e49490a3b335b821d174309f3c9f646cb)
(br 92
(k 7 10 0x10b2110a4ad23888ab839641ed7e215567d07b919038590b49849c5d0b2767b5f90b1a2999ed6e4b4426230f23a90a5b0355d0c2ae5fa181e5574355c7b5bc7c0b27c90b909f69e43d2d059aacac7cc7e124aca9c7d3b48da207b8edac8fd4c90a3f3b11f3dc8e66cb)
(br 132
(k 7 10 0x2ac9b24c7c8f71ccda494f724b3342cecab88726e66286f755d262173d1565ba16612dcb49da871f14355943858731a29b5bc0c4ee3e4ed2b8191723e8baae1f11137217438196b10f534ee6627b0b8793b26c50cda871339ebe63ecb)
(k 7 11 0x2667b0869ee06ab13609b1ee673b4292621c3d8b74d957258f855c945590f430d14dade062470f03d9656f332065ad3b54d2399a1d971d139b4a8a24a68aae1e1a2b79991f16c854d855c3d074454a40c93126214f6bf10a2da1e81aacfb13))))
(br 91
(br 92
(k 6 9 0x47e1237a142763e429259091f496061fc859e437a162e950eb1ee062752644d072071f65a7c4f46b0ff430ff1f388c240c47d3ecb3c93f236ab87f8abe48f9ed0ad1)
(k 7 10 0x36a5a65be4969179d996d12ae3dc0c819337c83dc7da240cd127af984859c7c59bdc9d899aae3f1722e4963f038ea1c8b83cacc4cd213ca54de3080f64d3c8ea09a794a90b1f68a6c81a0e3e47c9fc26d0a88a3c215262227939a7e2eeb))
(br 133
(k 7 10 0x11b2868dc0d4a4851b23f035c9d6bf1964c93f53c1c8188ec0d4e173491731f0794fb2c22c65a7d7303a7865cae130f14a25a81a9cbf4593e13f5709fabc4c81903a1aae83a9487a0e9b1d283baea641c18e06a71d21268ba18938dafd7317)
(br 77
(k 6 9 0x29d2a59c1c688d15989507b65b44b3798a74243ea12b3196d155c3c868b159a0648d1f40df246d0f1433cd1b26c7d0368b5c8888798e06598612744a9a27913a5b2155717)
(br 63
(k 7 13 0x658ab818f71ef3d599a221ed140d171969ebe4e632d1740cb315665b4422acb7bbe50f090f63e4955f841cdaf90da40d3b30b4556a512a21eab68ae483bac54d663cc81ceceb7c84454f2b3e503344f6d71ee8b881aac54c9f688f77cb2d3b2069d996732363e57e40d563dd96878487b1f2bf23e3dd1741c637c8a7a766168aad4a41c13f1159c5dd640cd127691be440e767593b8da7daf51)
(k 7 11 0x2e43457275c1c528d15cbdc43868ae59655c7c23e2f90f53848d15c9d647c184b955c0c68b2e3b0f20610f3ae57535983dc7d0f6893f1571f3adf2d70933cd66818933cc4f6126d7c91d0a536be62ebf))))))
(br 119
(br 117
(k 7 10 0xab459862061287040c24f643adc92a3a90d5424caac5d865f9572ab1741d3e1873d18665cad0e10e651099689f30e4b575b9648e88745e120f71d25a92c256e8f1574f90e27c8720e43a4d2d0879ec458618655d3e67222875f892aae4952183a7c9ea1d967d)
(k 7 10 0x3da9e064f525879f45f90353865ccd0f43865ccd0314f0f4dc745b881a9cb710e40d34f62aca74cc47e7af77cc24214cb10a659fe664852310d88901556427d4249c8594365e4cd971d7b949109564fe9344448cfecb87b0c538539236196ccb24648d868b7b87d4fe0616e6196c9b1868b2068f9ec9187d47cf6cb999032fca4b0c499864fb2e1eb9))
(br 91
(k 7 11 0x8bc24c31f2b91ae61865c34f925b178e86d3e61245c9f0d60932c9fe861fe3ef95cc6c8b8f9849171269f5c84990a9f61bdc494c34f86bc24c37c931524b91d2811728ea5442892a632349a7e2eeb1ae13f177593322eeb1d6618e835e7e7b0abc94b2f94c4988d792bae124fc3fcc4224e616cf63fbe43d8fe495314fbad7303)
(br 133
(k 5 8 0x83a128b83f90b171d70761a7c0933fc5d7245c8bc6c8bc3d864ddd6bf10f659090c64fae606a7)
(k 7 12 0x21e8184396940be6124bc45c5c8b926f95c82670397a1dd6bf20640d173e6125ca9c24df281916474f98b90353b5c7b888c5ca4a5a88996f711749b5d16c30bf818369f244afe2e47d0317e53c5e1222e9f0f943afdd61164453f176190f46ceb1d6f90875f92616492d4d3f036bd44434f92223e6071708ec35961ee070f5388bc3ceb40c8e94e40e12951e661a2dae9b)))))))))
(br 138
(br 115
(br 82
(br 105
(k 7 12 0xfea34bc20f1f35caca3ae98ba542628f9aea30dae98ba7c9d88f4c89f095519be2eb314988a4a97b1c0da8b9788d9d3234bc97a27413a92318f2fa684fc24254fe6387913e6151c967607facc6cf73a463cbc9393649e368586f1fe76a38bc348388b21a3da3683a5c9f899ee29a8b2144b8fe9974845a9c8993647b1e5e44c23cc33b08f97a169d9443793e1bd0a35c9b0bb3b3fc5d46d1)
(br 99
(k 7 10 0x799ec4592c458d698a1c308d73b06b809eec326245e9222cc3afa3459886ced4626495212a34bcbf3d925444f34bd1727123a586b89a220c24b55149da27f023da3273a8d68b97a6c213378888f2fd0d17f3144de70b)
(k 7 9 0x29c8b94e7f2163e5868b03ca2d1a8589fa553625499a369f10f4da2c93b45ae970da35d2a27c87a4e8b868939b49f2661fe4e8b7c88745d3b22e79837a36772711f43d2737a6c799278bc2d6626d0b11b6b9c5a2a3)))
(br 107
(br 105
(k 6 9 0x37acd1711e4992e51b443aa3a46e52a689bc6ca38bc241553a4bd16534da46d2345c7492b3b3f825c8b89c94e909b5487545cbe8a47d1b1172f4ec9dc5d470d)
(br 81
(k 7 9 0x10ed109da1e371712f4ee1a117131171f7c899a2d3b46e2e8d1e62353b869090ea79a2df224da210925d6d1b15986cee2f2714e688d19d84349717346361f252e1b2f44449e1b1b0ea98a9286bcd16a925e7c897c34f94590f598478ff2743e2e9b)
(br 75
(k 6 10 0x10f599f227c5998509256a721e8bafa34346568d87545aa4749e72712a748d18d868c8e1e4f4e923429b3d689ee7e9b)
(k 7 10 0x1d533236979b57e4da2c345174dc3c91a6e95a6646d3325887d7c46e128ed4487db67a43479be4d117f17939fc1fc9511a93a2e2e24e7f7c87990f46a2d66c1052d4e5b0d145e5e33a6e1e296959098db0c9b3f8bf0ea5fc6c93d14799274c45366f098d9fc4f63688a5e2bea7a5ea779ccc8893d2b30d0bb3197c3d16a9))))
(br 97
(br 99
(k 7 9 0x12f17d1a8b10d439317b87b0be8b749fc1ec7f4689d96c979ed0ea90e94588692780cbc0eb2780ba4fe15f869fc854692d4256e8f12328b0f4390d43c8f8988f1fdd22630f0fe46889d15313ac365e9b)
(k 7 11 0x12710d5bbdc1bc86afc8fb4a664bd368b21a4bd370f08f459f243c1e51f273dda24245fab249432cb34d84c9e1a7f0f73a4fe4bce9458aa91e7f7c966c127e4589fcc49fa5e6d7b8f71453aa2d7e2627526c7b12f86845bcd2f98a1e1e2369391c9bbdc4f5273291a17f3fa292784c347b845bdcbf7993f45d0d3de36116f726e809965d97cc4fea9))
(br 77
(br 99
(k 6 10 0x44d1d1454c65e21c953a4fe990f989a2249d3129f137488ea2698c3c53e4f0d2268ebe65e8b13126286c4e4a2528ec3dd251531113408c31d97b44252a6a77139291f4f62309)
(br 81
(k 7 11 0x262a74245392747e129512f53aa4a7a3687a3e93869cc52797a2c5391f4bd2745be41bc87a988f1fc6f21d16d12121bc7f988459024a9bda71714543a1e2051e10246c9c29f1793a1f5b0d1434e23cd143ca54deb3)
(br 105
(k 6 9 0x98a76e94bc37a54598e94bd136893b0959dc7c3a94e11e7545c8c5487545cbe1a8bd14246758486f18676276e92562e45da27f)
(k 7 11 0x8b23a0f2d1659fc68a4e45e3b0f145459310a99766299262d10f6282a9cf4ea0f65d4ac244f63698a9cfe045cbe1b1322629e5f3187aa4475318791d23a953a67e10d84a543ca26748bdc4e8a47d2ad15b8425133aaa493a764394589b443e4d18f91f4fd0f86a5596255570de468e993d142368a4ac3d6697))))
(k 7 11 0x45a9c68b2c7c9a2a30de689323d89545b1c4b9467c9a24ed8f0908b212b34b886a2cb35189912a24a6b89a2c57e765ed170963a34458a326286a2d4e3458e1473b13b639ec444f399a2c7ca1b1b84aa445cf96095224af914d54c351625c42676a31268b59821cad2d0f6c123e92a1b09095d3d531e74b2f8532fcea3fa2d8e4343f91f4b87f51b459727)))))
(br 101
(br 79
(k 5 8 0x3acd307cade5e85afc5bc7c2652f759362a58626c98b0e170f0997585c9fc9728e1707)
(br 95
(k 6 12 0x4bc7589921d2724e87d0cb78e9e628c9785a5485c344390b51823e874ac252e45be4799d61ee831313a9fc418166633f4acfe9922d86a9)
(k 7 12 0x859bc79aa4d11524a9a21a2ab4d8953457212a46a2c46ae5e685c3c7984ecfed11f2ab11a7cbcd72050e771f3fbe47c89779a2c1473b3fb450e2343cd167f07545aa586f7022de6f724f2f4390d21697aa422d0d798d185893c34a93448b97c3d361fcc112f878932344c91a7f4bdeea961a9c3acd68f89b8687bc24957c87bbe51d10b47572d368885cfc7ca5eeb0fe1ee7f9f87f2633f97b0d52b7)))
(br 73
(br 105
(k 7 11 0x23e97b457275adc3ae17070e91d297a550d25ed15289534572f71722554a0f768a9468ae4eb4b890cfd2f5389787f4aae44aa5eeb5b89b1467492aeb1d2978239c49d97d46a54fc5c9da5e909a24bd2188895a9c8489f7bb464608d83a5e9525e4fba48690d8f90d3f89d9fc5f4fa8e2ed7)
(br 81
(k 7 10 0x85bae2f07045a94b93fbdc22ca9438d15ca9c8b8f945c9f1ee8ba55720fb7b8491c62e9527d4abf03de564fbec7bb467629c90a1a49df28b3465e07dbe64e469532b23e97a2de657cfb4dc849168d212a915246c3c6889d429e6504bf84c9e2ed7)
(br 75
(k 7 11 0x5bc4cf71f2bf11f2fe122dcbf17e3ac25f221eab236bf236909f268ade3a8715642d7e2348797f0b9085b91b174f8bf2ac5f9fdf21ee7f215a2b908b7b9d222cd1558711b49f5fa9422f0f22e85c1d662cce927d6eeb2861f3251f27bb467643d3f44c8fa7e4fc24a723e4fb46460f759a3445a4e9fbe5e6d7)
(br 84
(k 7 10 0x3dc7badc4bd0f5392f212f95ba1c45d2f24297c9c60a621e70d89c3d4e9b0fb45d095bbac9b9218b90f3ae0e46c89c3d4e25eeb5b9073ecc10b27d94d29a7c8ba230f21a98cbcaca624de127f7bb0c8ba5e7988b11a959392f1134ad872316d88c5e1e2132313f1711747e12f91172f758d130c88bec97a2deed7)
(br 96
(k 7 9 0x4aa9cd71f28bafc2554e45d275fc6c47c4ac9dae42d7e8b11a22e710e2a74a8d730d66f711729484a1c3e50e2554b275f8bf0f345d2a1f3175fc9dae254f914b172ac6bacc2348559b0dee7f1ae524812562e22e1a1eec32468bb5d670f)
(k 7 11 0x1f2688fe4da1c22f0b4f8408b245cf9a19fdeec307bbe6121eef95c8f7102424db176191785890c7430e4286c2c849722126d61c5c8e8598482a9b4810fe596181d4fe595cbe64ebf097afd164752a1ee3acf79dbe461c8cf321e2fe4e75c5cfe3444762e954db5c3ec869f28bb5cc3408f9399173e495212619b45c9323e51727d867f8d91713e7cc24b91174086b3ed3ec37b8fb3e44ac5c8ba7dd6b7))))))
(br 66
(br 139
(br 142
(k 6 12 0x1374c42fc8dbdd2f26e811ee7da12953e6aa9886d29b2125602555d33b0f9ac8c70a322cab5cbde5e565d31f)
(br 82
(k 6 8 0x27751534939a771166216bf63885cb53f491d2286c734dee4bd0b057388a486f9db4cc29f51b4408b35b1e5e292a1aa2d72a285a7d4647d43555eef9)
(br 166
(k 6 10 0x404a91eed11d63e47cd25af5910e2dc6b25e3ed3e87758bf6b959059226425fc94909ee2a57f496195427d462fe6e1ee4fcee030912e28dae5f9494858e31cf70fea37c897a6c9728da2b9)
(k 7 10 0xa917f0b1ee5fb0c3dc5c9aea3a4be49fa8a2a4d198874b5ceb26e3e566761d2c31d2eb35e929f1d65c8c74d8b9978acbac63a6cb98585cb1c4d884d554951b5df256431d3647d5c4e8c74d91f49172a49310fe5f91f49accb5867510951881748c37b93b1ef4513e3a4a3408eb30d536dbd863ae5f21d7594243ad1663ae65a8d))))
(br 124
(br 107
(k 7 11 0x4948fd0c3edd6b72267bb0c4f92731cf73785195163a1c9f7d87bd0da2226c73dd873b0973acc7928accf5f610ec713ef761821d8e4b91f4368c8c7d94d524aa4cd13494459136394749528c728d7244492a7b2d84bcc26c5ccf51618eb99284da95a32f)
(k 7 9 0xb93ed0930c61aa447d7210e55c7e1268a5c97bac5588f9fcb71e649d565bcf6122dda22dc7f61bdc47d167d9131f6eb1364fb0caa10baaa9289292929c54a28c530d6439ee7f04da1d160d6871d54d68cbd7225e8b226c326e8fbee3ac7))
(br 104
(k 6 10 0x21e9b3db5c43d3625a9b9784db5cb9294f6c70a96b83a5f69b63b0c2a94a848a5534c235d5218ef769a7c1f7652a8975c94d84adc4f8d35b84a8b951c1cb296552cbd8f0b)
(br 99
(k 7 12 0x27dd22d6e92569ec454343c8d2f12f9391af305c8c307888e91d243d1f43a2e4635c08f0f5c9ae8b79ccc4fa5e1168744e464fd2d087c45726ba2de72514a8e8a517eb98588eadc35d3e47d0f231aef342ef6fb13690887c74f30e70b4852f217133589bbec54943444f3a4c3d0e4749f20e9b74890a928d2dc1ae55a493e98aa5eec3)
(br 144
(k 6 10 0x11148d2f0b9558b95fc2c1856e6b8f383ccc2ad072ddd66b97226cb925ed779c942adee2e4875f93e2e45cbdc88bad6e4749f48cf36bbec7b9ae3ed0b4f85b97e4f9ae550d72fcf779cc552c3)
(k 7 11 0x26c22de6d713e1ad6e0f74fc8dae27cf35fb0c1569727cb74d94a4243d93f233cdae3dc6b97e5baa5862945284f985af2314a1edaef342c43dae7b891b5cf72fd52c3a4acc3ad3e618c325e8792f431863ecab30e3b271093cd0e61aa427d4a61c2d7e3cc9da46fb08d79c25ee424fb152c30a1aad2f8f8fb9dc7455a5e2a58634d3f11051a34c35988d17ec354bcdaf2b))))))
(br 136
(br 45
(br 99
(br 82
(k 6 12 0x11f12b2b0f74bcda225f212f3cd17188f345c827f26d0b4ad54254f9a58f997c943048ba59173057f49)
(br 92
(k 6 8 0x49d1f4ad2f0f63a8a730d1a4250e53474d453d4c9344493226c8b3a92747c4ae172f36d543a64e3f97e2de3e63)
(k 7 11 0x3e50b1174591734e8a0fefb1a6990f6858c68b2abac23453c8c45bcd2f0df3b2a8f31f7231f73ba2b5c4483fba52f25e8b0fef74c8484a92adb4a4d151ac31321ee97a6506234979ee995387b06f2dcf77dcec3ddf68712342d167ba652b1d0ea23b3b42d2a3cd1742d7e7b93b4ac4c9525bc7e7b09)))
(br 124
(k 6 8 0x4245484752b1f4badc84a9647d2f8d8a92ad2f7585c94b4923e59c964ebf25e3f9275484864ef34b826d4b171171f51845d2384aa48b75b5c84916116d72e50930e7af7)
(k 7 11 0xa724e49e16bf0f32ad7261bdc6998679b5c848f729d4a4852f1468d6b987170aa7b89b518eb2e47dc753a29c5397f273dcd7458b912e42e4ebf24ea725e539094748d4b946d795851b5c2bc24938d74da9451a362e951866b8c35f897986d734c4bc8d6b92f2fd8717a28bf35d1784aa421307213172dd362ac83a2eb77584ad051d12a7b12b79a2e8d6b85faa58645c7bb4d4ab3)))
(br 31
(br 99
(br 82
(k 6 11 0xf90fe5188b7b9b48ba541374ecfef70fe69cbcda225f225e79a2e7f22e9b4ad5425496982f9a5893be65f251164ecc33ae964ed173057f49)
(br 92
(k 6 8 0x469cc4a9fc8b13612a7b4b84cba4f7132953f83aceae925ebf25516551d24b87dbdd121fcb74a8619fc7dadd0e2552f24e8fa5f5518d166d)
(k 7 12 0x12a255d25525e7487b9d255b6b0c53aaa1872b3ec38a6c3ecc39b8a73ccc3a1a767bb6b5c09f6b844c84e93f956daeb08ba5ed3759334943da9d1722efb6b92f30446bdd87451321868915590a666e26cc35393b1329b1163ddf6874ac7442c9f4a8951c57e4dd3b7b883ced3307f27df685cdc9dc7c4f9868fcae7b09)))
(br 124
(k 6 9 0x2dcd716e5f8d73f8bf45c9c52a2e1571f6b9212fe4e9714e49d7e45c84c7c8bc9daea30ab4bc1547545c9d7e5b92f45c84a5c1c612a96bbac8491627ca722cc39b8d7116b92770930e7af7)
(br 139
(k 6 10 0x43c8497252a8cbf08b5cc847597228c8b52cbc519161a6d7424eb599528d0bf458f7116bf54b0c7597234cd72e45191669a963e3acd34d8bf3de129f)
(k 7 12 0x61d1469a945b94e4d8bf5c8b935c53a6d2e5182dcf330dae69d1552186f734d661aea92169d3dc1e5aed34f830d524ba6f0f0aa5397f270d35c986f745c842e4eb152c38790b13b4750b4ac9c84aa57e11d55a5ca318269acc519a69f0c384aa5af2b))))
(br 99
(br 132
(k 5 7 0x25677550a923c959dbdc4ade6265259da16bf07f47ea68592b47ea33d)
(k 7 13 0xf353b5cc312a11a2fce94c955d621c79a767b1d28d6b82a51a4c955876d07ba5e8f21cda4c92a1fd121f34b12a7ccbe4a304d3a4a94469364392a5186f1327b4b89525c4ae2e6f1d6a794d545559dbec3da9c44b0c7b895a8a64fe254a728c7ca163da5c4c9867da1cdab90f661874a24c608f2fcf63796efb11ec39d8c312a7bbed0e1a67b9fc4a9a67b9b5331d))
(k 7 11 0x2fca70d7378d753a5c3ccab5ca8c5392f49d0b5f8ab23a46a5ca36bcac28c975c85195e1225ca35289728d1b170319fc43bad7e23a892e48b8c6eb5b85f89526dae7f6092109b8fa7ab714e55bdc46e1275afc26d2b7991f3dd56d74bbe446875b5d0e6182fd0e711ae21d7f2b1d621d467b8c35fc5e12a91d6618b73dc61b5e3a08d0fe875493d3dd2e51d3c28ca943a2f1f1f28bafe121e68ba8d4ab3))))
(br 143
(br 45
(br 124
(k 7 11 0x97aac116eb2764bc9c75a12a9438975289722d72bf0a5a7a8745c344fe60cee4a21d3b14a4dc5e863ac44cb9459a28797b1c1473b45d23928d11a32318e51c5c27a954b88b51aae8628c2a50e3d9568b18e9b9784cd414b9bc519594d9568b79b5c92a3a25cc74d9ae2549d31d72b7)
(k 7 12 0xa1aac59bdc5989d21c9b25da2d72126b97250cf74bd4a08d89c94345ee5ca13434bd0ec710e928c75c9aeb705991a972dd362fcb3528a325c8b5c86113a4b897599bc2a6828b6bbcc5293614684a6ca5116639216993b51b5ceba0831d3634d1621cab51b5ceb1a663a965e26c63a943a58eeb1363cd1651b5d1b1722e5b8c72ac45cc7b68b712343b1cacc5d2a35cd117ec75cc2686132c745e5f1d))
(br 124
(k 6 9 0x79a6dae7f0d75585c9fceb5f8f71ae5c9fd6e9d1ae23675a1d7e35d6ea916e424eb35ca52984d8b955a36b71253dd3379b5cde2acb768a5c276d12772543a2e5b84db465ec7)
(k 7 11 0x125425aeb309b6b96e21c879d67b4bb443ec92c250e35ceb4245ca93593db1c3f86f4b92b518d754892a5c4952ea3294d759bcc25ca3528c74d85cbde5e26c84a5c2e5f684a8c2adaed30d383bae8228cc735c4b9a614a61639473b3ec699461858e9b12faca82eb46c5c8b9a221cb76383db1cab1668b93d688afcf55963c268645c4cb1e5f1d)))
(br 99
(br 151
(k 6 10 0xc310e61a6c388869752a2266f29cc34691313646c34ab59059da28780c74448953d91a42c85be4ea43ae44a912808f99286d1c5a214e8d34d273461aa5)
(k 7 11 0x1133dc43be493a7e186e9213437bc8c24e46b5c7ca94de29489b5d163dc4792a45cfc14a953d9f3271168d848a561bcc23d2a5f8254bf849874314a61bce7e2e489a9c2952ad1136c383c2c86846c1d2a10e8f071529bd46494f342d7e186f37b86ba34c3475d317))
(br 139
(k 7 10 0x156d721c28dee2fc7ba5cd31a6a35293312ad36b9bc5997e1314eafd861527f22c46a8daef314a98931236ab94635e5ea5868951a64b1842552e8d262a383a6c5197ea685f9467bc3531798c309734d2a8d13b46a8e0f09)
(k 7 12 0x4a9f29d1094a9a2972a4254d14b909549fceb1f2689a654cbc3adf24ac22d0e619d6f921a97c2e4ebf0a730e1a23da230c28e1261c344694a61acde7070d12b25295784c36462dd234bdf211661a56a91162128d4b946b30a3468c3235525bc3449cfe4b9274bd1651be5e6d718629cab30cfe5b8849a3232868dbe4f34b8b32dcab69868cbc1ae8d84bcd46f7)))))))))
(br 146
(br 115
(br 81
(br 77
(k 7 9 0x45d0314e84be4529f281a2e951170a2954b82e8b29d7c86152b4481a1e43517698a723c329fd6d49df28b0a54c4f98f8f90eaa547815d16a528297a52309ee1ec713b81917938ab93b93c5d1e13b84cf486a134b8f9430f64f4df5b06fa9d2e1eb3)
(br 82
(k 7 10 0xd73449d8f6c710eb321e2ccde2557f4310d9d830b4430a2dae7f206869a23448b4388b24eb311396b1de610343ea21964e8b46e2e27cd10de41d1796a12b311760a5a84b1e768d09794497913638b5a5b13459d43c91231cea47d2d30cee1a44d1b4ee2ed3)
(k 7 11 0x434b313b84d0c3e6127f23e8690331cf92bf0d346622163a28659c0cd1286f9436128d17e1a287878972068b9f2bf93893be49722ec121e49df286909819ecfe13e97116c12067b0ea46d033d917608795992c6883ab05168746894a0ed145c5993b3d88b3ac35a6d718e7c9436890322e93be410a7b32d0e8bb44fe22ed131da6b9)))
(br 99
(br 77
(k 7 10 0x44412ab33e63f0928aad84cd0c7b4ac3c8887949c3f92b1f8681e54a9587843e627c9e6074b03cc753134d033d8d140c47c3c49c9245835a2cc23cc354a4fc86d2d031534593d3cc9df32f12e7c8b69a7233e63e40c93be66222c7918455d2f93896d0557778a527697699d61b13)
(br 97
(k 6 9 0x10e2cc7b3ca644bcfe1f26b4287c9ac42666979ecf28f21a878849fea20fef32b72f2263c9628f93895ac42cd114368b4b21b2f21a4bcc147c4dde8b)
(br 82
(k 6 11 0x1e50eb314b53c8744c27e0610f03a1ced1a23a84a1ca1cecfe44da66b09da3e7f3bc88a1286c9d7e7b10d43c47c9c43e4ef3a59513bc69d3ca9c9e5e2343e90d1f6d6ef11e22f0db5b4e268b)
(k 7 11 0x2c493afc3cd1629a8b7785912f0d69c4c2cc81903ba9ecf240c919672b1674ba888d609011de97c8c49e032b0c13e4ff4b4588b0f345c9c5ad16ef89853de63bed68b18249eae4f4f73b84a1c4a8359039d9fc40e767b5b84493b7c9ac9e9ed3e2128793b8fcf435c4d2eb9))))
(br 105
(br 137
(k 6 9 0x11e4d8593ebbc12e9b2ca6213e593e89f6bc0c4fa3e25c9f6bb444c4a50a558a2c91a7665962596ae9724845858a2cfa22d4aa712a45a6cb70d)
(k 7 12 0x4f4b110d425163fa5e12f2713e4bced62a516e45d2e2767f4f483cbda2b90b3a28a53f8a2acc84b467a0511d498a4ea2a961a8b1312961ad1978b30551f477a0645d2f48e1a75458591164fc3437accf345588970de5b123848b38183aa2c9786d14436764363a849fd2a9b0a5acc97b460e28a7911d52a0e7f0de4fac6060b39d9e44e9172f09f3cac61ad7))
(br 75
(k 7 11 0x951e5662cc9584a6ca511b40d6eb90c610fa2a12b34683cacc954db5c42527212ef21e84acd0e3e423e7584b4447465c263e9510993884a561eb34d8938cb99be48fb457221283a1e8d12a46d3e7f095879277c8a0a52a9a470f68a6daf3d21e43d3626c3d933514b27d77899a369f49dae1a27c90f86a3421b456890d4aa6d963e50326d6f13)
(br 96
(k 7 11 0xd71860b161c3d171711617f0927ac335c47c7d294d75fc9cfef9093117275fc0c5f90e254878786b90f0f22d1a10e8b93acc14d52c81a6755459f54e116a706345afc236a5a2d4e59996878488b2fd4a21c8f10f4250e7f22684858a268f87a2d86ef)
(k 7 11 0x3bc358f7031f2425de8b1279fa2e778c30557cafc29e268492f61bbc9f86b2c4957ca6d1610e7c9debf2de065b19644ccb30dde3449522e779a24a96c20495b694e8b20677c1c4a9ed370f1035c83bd0d61a2445d0d61be64e43477a1e4cd0f40e5e7b0bf4385fa970d61a2452d865fbe63a20eef0c399a4ef909d90ecb1024aa6e0e10e408f2c37cd2cbf8484dc1c9989b2fe0693be4879edae7f))))))
(br 136
(br 99
(br 66
(k 7 13 0x4fc4cbf1ae35e269513b30d13211363cc9f22ec1162b31f7232427b6b9232ccc16187575d142870f4ad034384f96e37cec28a1d2a57d134bd4b49df31d0ea58853d279095597964919e4f628d123e431964790b32144d2eb90d31ae265f9274bc4f987574ac4ee5e7b09f898eb4ee5ed3a48794b5f2a5)
(br 45
(br 82
(k 6 9 0x21a5f879c9c9b34d1e276878fc4c23e46619272544b64e7f79d2c8ba5a4d87f26ea247ceba183cced533ae4e1eda72f)
(k 7 13 0xf65b9864508775a5422dde54895246754d8c14bc7dbcc599833b136bdc8dae182656192f0f6614f48910e5b9d5d74521a1e52a23f4b1233e4f32faec7443de643d1f0878fced2b9e9233ccc389c243ad23458fe448c34bcf34ec4d92b233acf2b90879d92b22eeb28e8fcee4216e9b1e691ae41fd6eeb0c187b0e961bcef1366b1863797e112c377c34d713b43c7e263049dc749dae44cbae5e55))
(br 31
(br 117
(k 6 11 0x8f23e9f23e870e23a89dc7cef3ccf41ec9f308f250d3b52d12a289f5cc8445c9b34d3e51c8f5ba47130ef2a49f9dafc9187b5f9a72f)
(br 82
(k 6 10 0xc1096a1e761168708b0c29b8f9e64649de661d2c6997e49cd326d1e26c8b1168f7786b26c8b8fc4c4ecd71d93b35c8f3d93b1fcd3358614d86b26ca29a68b1ee3f2f)
(k 7 12 0x22661895c4d216b9544589198265252550b74ba46754d8d31ac60bec97a6c9d9e697a467b6b8609944be52588fb44955874521a1e52a0878fd2c3e4f260cbeba246618c12250f4b1168fc4c27ce6458f94d8f94ecf72f2ac741cde643907276ef21e60cac9ba0e8fbe67a4ed471f28f35c4edf31f89c24458fe4489b1363da5c90a5e7f22648e3e8b2a89d9ec9b21e89a5ea5c8cf2b9)))
(k 7 10 0x9726c26572529ec19d7e779512c62e97a1c4d861226aa4250f4dd1726e83cedf644c52c5c58cedae9f0ef758b93ae963be263ae5eb707b2dc4aa1dd66189b16e3ed0eeb30c2fce2d72a843c7cbf18248cf93ccbc3189543932558e8f323e1fc955b986254f979cf455e763bcf9479ae276878fc4e1208f21c95398f330cff4b23e4b51f130f623ce634d2d3fcbd4a4d))))
(br 119
(br 117
(br 95
(k 6 8 0x9d25c43aa42758655a2c51e56938558ea8b97d541f2874e92f15643d1d1619c974f89f21d527d14787826a1e4eb3)
(k 7 11 0xc34bc499664bd570745c59917558429e5868f0d319e8e4f444e123ea760e13b3b4bd138ba7c4f8f92555627d17909171578faae269711d3c87523d2a227095492144d2eb70b20794b93a593e92f51d1614384aa4975b88494baa96460a3c0ca594e89d5489f429f5861e42ca3e484fa9d0b24ab05961478f94787cf41cc8960d2d6687))
(br 135
(k 5 6 0xa5246558954ec744f89555c24a187f599230faab4e94b29679145a4ac582c3)
(k 7 14 0x931ed4e5f966545862fccb30d3a6081f5f3211667c96d162265b277214b8ab4841f287296768bafc3e4c14d94b2f0a5be53a554794bd82c33fc9c588c19785fa5e3a4344bd4e41cc125d567d89854c1c4ed7e1ec9f89a5c55b042c676b38487f52c0c908a72d9131ce121e43cac47522641e5e5b25e7f485364bcb113b979fd4ad3)))
(br 84
(br 132
(k 5 7 0xb349ceb2269e9d6d72464f5870f0bf4e8d716e4fc7e7af90d74f97f03)
(k 7 10 0xa744c5fa1ec311f4f89f5b8fb2771f5fbac25c75a1c8b5fa42d712e116755f85553843ceaa74d89198259c3d8640c32cf48ba07290f34b982756b85ba5f0325f174f421d7e25e936b9035b9d5d74525e29d0e21c69a7dd623c9f1172da9e2619660c3c45dd69f6192710e4fc0c59b0c6193e274752150eeb5f92f13e4bafc959a687cf44f53eeb27a40cd33ad3e8510e25c9b3a96dae7d))
(br 105
(k 6 10 0x58a9455a2e14549ceb0d21ac13ae5ed7212758eb5b8854f442a7a90c7daeb3113242eb8b89994675c4c28d4a75cbc2c4933ec85ae9f)
(br 81
(k 6 10 0x79a2e1d6fb38afc3cd174da9c499e655a2ed710e2e62e22eb95f92721d171f252bccab1d647d0f468fe936ba2c6b858b5ca58b90917ea535de6b30b3294eb43a0e6ba2e2942951696aa284b5d1a9f)
(br 75
(k 7 10 0x8ba5447be46bc0c2ad2a59c3c7589f3acd787895c3d6641c79a86d73adf33d09587909819d63cc5cc5cfe3ad6e254b313b7ca4c75adc7cc5e4ebf0b7868d7818658bf1e6d72da2c658f9435567990d23e2e959387cadd1f35dd71323e8ba1e758f36b91f43c81cecf314e59c5d3645d1f2868fae48bbad6e254b310a2ad8c658b9428872aa2c2548b8f8873e8f321e5fd0d1f5ca764f21)
(br 96
(k 6 8 0x2cc8187f9384da561ea712a45887a2d8625e8b246978b18ba553643c3f9d62554987cf566d71ae75a1e8b88745c599f28b9fc9d8f95587f8b98e4ebf)
(k 7 11 0x1174be062561e0b944cc64abe64ea718630e4e1722864798cb6156619e4ff277c86192a1f4c30c6ab7cc9dd6bf08987a2e8390745dd69f1722125c98df21e53e11e5f8793fbe64e534998b64253e3fc1c8ea12425f6f9818bf1f281a2e9525e44d2f8ba7dd6b7))))))))
(br 101
(br 124
(k 6 9 0x11f84a063acc354afc28d361464fc24c354c1c4491342899a7b13424eb3c8c33ad52b71d61d4b109741cfa54d3b8fcf612ef)
(br 121
(k 6 9 0x21293898b450d87a9cb700fb13459ee1e30d6e5faa45f90742483c4e7e11f4ac1d13938a909b2e67ed1226908b92829b4aa2e1e97)
(k 7 10 0x8f898a9c9787b442fe4e25e3e13a60a9c9787c3449d5621c60a9e5e07b1fd3a4bc7d2f5bc0c25e7b998893fa1e6989525e84a06870fabf75886afd2eef1094356e25cd326284c360e0eb97a261f67aa90a961854b4498a3a89c3536a71d626c3eaa626978790d43c86a1ec30fa87baddf23)))
(br 129
(br 139
(br 95
(k 6 9 0x23e2a6625150f13a7f1f6c78ea1c31d120e231a2c6b4b8a331c3fa75f2b913a5189d4593e0fe9d28df22a4a359887a2c9328d82d71463e58e25ca30fb438c6c7938a325aa8b1cfea5)
(br 137
(k 6 12 0x2da9cc71a69f1a634c979a6ab23a7c8fa9b538871bd8e2ac4ba6ceb5b83eaa44494ad34fd545396e31cb79789b2dca911655936d34fcc426d8e1574ba6d6f1f0c7379a6d7)
(br 151
(k 6 11 0xb728cc73047c8c18e84ebe460aacb731c69a7e629b1165596e4f87ca6d8eb9098a767db4d3e1a73b63a9427d8e2ac47157313ed6eeb)
(br 144
(k 7 10 0x15b162b30faf92027c8d34fcc421d8e4f89d1124ea7d6eeb20e7585bbacb3a08a30a726c7d3ca75f215269a753e3e4b358b5c6996e31d1a5888918e5bbac53ceb8fa5e8213a4badd3e0ba31a24639d431a75f2b9)
(k 7 11 0xc729c344f94750e9b3ac11a6f63a943f8599d6529f63eebe7f2a6a191b0f43b5c7585f6b8d71af5152a7c63a1e29d1a5b89716eb318221e8d2552e51c753629cb727d7229c3ed3b37b1c1f73b69a7d4a136c134c4fb1c4fa8daeb1)))))
(br 124
(k 7 13 0x57e0e1f43ed7ca70ce51abebf93aac5593e26f5f53c2c60e9f63812d1f60e7faf83ea6c63ac521a7a1c4ea7dae13a1fd273713a2133743aa45186ba7431a5ca3498fb14ab343c9d7f3b0ab3ed4e3aca91d67dc9d7e0ea9b27c1f6767587d4da1d8f2f0849735f8d9560de54e3eb14d9d635ceb54843c7d5f4bd8e4bd212125c9ae7f25e9f96c9fa4e0f2fb97bad3ab7)
(br 91
(k 6 9 0x25e7f07b99a7444e8a26e6626e7e21abf93a3e9717e9387b97bac9384489b59d2e3e10e7b3ae5ec7)
(k 7 11 0x146d721e26e3ec734c75bbc4a8811d6954398e27463ac4bf0b169a7c4f89f69cfc5fc9dae3acd316612a875fa5c3db1ddf3b09b25ca7878a7146bf9388729c44cf69777aac5f8ef2fd0e24ca1a4e4d9de7b13a60a1c609a677aad4e0d6a53ac9b34c16c6b26d4a60893afdd6871de132a521ed69d8ef4d883759ed8f2f))))
(br 73
(br 139
(br 81
(k 6 10 0x3ac21e7db048ebe64e305076987da1f2721ea934dd6d7093be49f344fe20ed169ae446c4a93f513f91a0e23fb5cbf938868fed713b7da7da6a5)
(br 105
(k 5 7 0x1ae52c34fb1f6eb0d783a03210ef27d4a27daeb1)
(k 7 12 0xa705b898a990b5c3e686bf1215c8b789a5c7c82fce60e6bf2d8abc84bf3fbe53a1cc7db5ca4951124e6bf0fb3e57e7f6091316677ac4869f2bf4bc9cab893a5c939868e96c61a3a7f5f898b0c5b9434bae6431b1722964e305864c45397e95c9c45ab630656d7a4c3c6b93e778812549f2a56e3bcb72a426dae778f95b93e9d90847d2eef35c4bade26eb)))
(br 124
(k 7 11 0x35cb70a2bf17ec125e77aa47796e60913485531b0bf93854b5cef90a2c304ab35e7e44cbf93821612b12128dafc2fe4e2addf13ab85c8fa3bd571320ed790a5c849de49dae09db5cb74a8a5d4d0f2783813b279dc257e7f11f6b9de25c77adc5bb5e26eb047e6284b5d5211e8fa5ed72fe4ea3)
(br 121
(k 5 7 0x2dcd710f5396e6baa42fc86b5e7e44d21938ab2a4b387a5c35e56868d76884bb5d52a3)
(k 7 11 0x47ceb4044bc3c14695939af2b0eb8fb446b84ba74d728c51afe4e30493a761e35c49cfe87a74971aea313b6bb4e3f0d09dc050d44d2e69855a5e1e4bc80a1e9544dd6ef0b144d2e2cc9f1fcef8d90d4242c613070952c61ad76984fd1f84b5cef75819dae35d2eb313a44d2f0d086c4d4e226a761929256874bd3d25675c4daea923a7591f89bbe1f23))))
(br 66
(br 139
(br 171
(k 6 9 0x9f172bf17275aac4f8a95fb0c3454a31d730110e5591a2ad62157131deeb4f8eb11e4db1d87070c390a5e30d7e25e8118f21a6bec49dd62ac7f618c727cfa163273bd4a0ab4badd72f9)
(k 7 12 0x11b3ac4be622adae75b4c1debf4bd4a5cc3c9fa363acc728e4ef923651861a6d8e1876d3bdd61d72f2c5a631cb935d313ac35e5f277ccb44feda77890b1c5bbac6b921638449fc439cca35fc9cd37d85b8a2c757f2714d5fc6c8da8cd3809431469789b2aca36bc9c599568d9d6ef7ccec485134b8f93ed8e2a4ef759a71f))
(br 124
(br 131
(k 7 11 0x2127f25cc7054e7a7f28e1298aa45b92e16f1b3f8a52e5095182e67aa5a5ed70fb3b25f3163d7c438a35588f618a5cb5e626c3faaea630c55a5cd731c37a8c47a1e7628c3db1e5f270fe6383fa1cb730cab8489ececc32ac618b19db1cfaef)
(k 7 10 0x11e7dd5c25d2a558ff1f0a379a4616e55946fb48eae123439574b1573d8fb5c2750e2ac4ee6675a1e7a58bbc2ae9710e4bbad5625ceb5b8ef47c8faca58994939df57638a31864faa4b71865b93955c9daf13))
(br 121
(k 6 9 0x16709152bf0d184b5c2dd5216e59aa4fe1ae93acd2e344439aeb351c1c4b97ea4c3c0fb3f9d92f162979234bcf6d725ec396a1e4b46b4ed2b22e26c7)
(k 7 12 0x55c7d0143c9db1c2564e6b98f2b0b33ad2a808d33ac12a9755c3e3eef27e425a20fe759132c69a96a3f096b869b460e08741d529f16697097599a22cc43b0d52d7878eb1560b2a4aacc3438a4aad2f0f14a4ecfb0777821d164d89b3d85c9ee930f262535716b8ef9dc1c4d89b83c4d8f23))))
(br 143
(br 45
(br 139
(k 5 8 0x1134d94a9728c21cb79d8f9485134d9f6c714a4d9234ed076bb4c3bdf297a26eb)
(k 7 11 0x4246b96ed116ec709d8789d89bbc31d0e5b8a334cb4a75570d18e12f3b28c458c64ed52bf2263049ec2676c74384d9ae63152236954b98e875b9070bf35e4e75a7490875277079ea269728d56f91a677841e7a89aad2e26c3452e69aacb36b92f046ad34b8689b8789b84a1d8e2a4971aed3095425724f4a5a552f4db1d6f2314624eab41d2e25d7e2e56e1214b9470712e51c35aef3))
(k 7 12 0x12318ef907f31df23e6269b055bbcc79188d3e62eeb1f2d70b3226972dc44e468ba5ec74d8a0c5cf97588bc852f0c746c3c44d2e4ebe5af3122e3f9177598e7d84bacc4db1c27a976889777aae1f1d0f96382a6873f98ef95b8d312eb32dc4db1e470912f6997e6390f2fc7c8ab778ab34da263c4d2e2ccc745d46a5))
(br 139
(k 7 10 0x89a6c59b5c63b0c34cc75897e2b6c7899f434c9d1d6273112e5198e31e4e35cc769a946ba262954629475c84638a36bc4d1a61863bac6995163a965f07063b0ceb35caa2c49b31cd749ceb3e88d28cbf98851a6c4bd8e51c9d4af9)
(k 7 12 0xc71134be1ad7226ef1a2599de44d4b4bd8f070a5939ae49dde03fb0cab93bbe120c69b0c6b7212ef304539095b986a927690a5ca307b97a464bd3d9db1e0ef916e16e599fc59a5c59a8e0e1f28b1f259a4e46aa42473d2367e93a5c868b383a12a36b852e46d714b2f2da23cfa61851cbd4b0724e9ec2425d5293c4d8ef3)))))))))
(br 134
(br 82
(br 105
(br 115
(br 58
(k 6 10 0x1d289a5c96a8a14f453ca541ec6b4b9466d096a4e8f4bcda3f92d5192324f3924693c449191e5194f2fa2a2c44d2f4d8614790945d4625f2703f97c4d16c7)
(k 7 9 0x7d14e7927288877b1c3c8daa797a2c588aa47455308d122c97a4e611274bd16b136d340da26cf26f588a3448478f6c725e7b9fc89ab6a330cec12ec727cf24bd1635d3b3f8a322c4192f459b4ae89ba0a9225e8da29e56222c7f116c713b3fa8d1317))
(br 73
(k 6 10 0x2470706d58bbc0a73ee5f4d1df3b14eab8ebdc9393b8f81d68a8b9792f18436ac63a91b5c5388ebdca4a8cc244897514a312e4754549d4e6b9b56317)
(k 7 10 0x1174bc7b0c727e5e49d3b7b87b94e8b1ae8ba7cc789984638d75144bcec4b98e2e1841f6768b9e53eb11de9393e2ae3a2ac9f156a731e5e85c0c858ab7b8ab42c254b196c5d4e222ab48c4d91f458599e48b378e93fc5dae48c4b53b37c5c41d2a1126f9792f458979bd4647c2d8e5b)))
(br 99
(br 115
(k 7 10 0x4b656f318645cbc8ba3e1c4954065e9b10e1ed2e4ed4625c9da8d1a0c33b30cfe1464a9d491a5e610c3014dd0c4ed464bcc3424f62271108e4787f328f72f4590108f8994f3465e7525e4be26614dc9c0f69945cf250cf39f913345179691316289ce498bcd170b03fcbd364bcf62272d24ea5cbd16ef)
(br 45
(k 7 12 0x97a771f0a74495447e763cd3b97d1429cc34492f3cd632d101439869b145979ee4be0625f2396891a2e958fd0c4ec7b9783dcb6464bd1161889a5e8b25f2d8bc9c30e4e22c3aa9c45a64c39792f8184ca2e95183138f8a730c58a265f98c28cde4584a9635f4bcbf5387f619d468bcc979134bd1258c5e5b0b)
(k 6 10 0x4753b25e8fa2f454b430a6c97a3a3de774326626e2e44cb161c9c458f6918999d9274b52f61bbc2347b2c49f9d8ada4ea187b77cee3a28c6b26ca1a4e779ee5e1ee1703)))
(br 81
(k 7 10 0xbeb322452499a5f451e72d6b9844bcf345dae0ea8b185ce9b20e7b91124e2e11a438614da76b373d0c4388b3e4404db1d559093452613658c442c5ae5fa4e2e277090de3fa362cd3645c5c30b45cf2712712749c5d7e45cd122dcf0b)
(br 96
(k 6 9 0x6322c6d58c9cef0950f36ba2d3629cbfa18bf8596c10ea79788b4755629e170307f17e40d4f0b103538e63fc9cda21ea735d1693)
(k 7 13 0x12a58c5d0b09b50e2e7b84d96317939df1140c879de40d457b9d224e779b5629310f4587ba18b1778e92c6162553622c9b42cef89b9c3096223ef323ee748d3624ce793b5c89a4e2163de4e5b216933a874d0cf38090b3bc4453b77bdcc2ab12a1f33b45e4e276931edde40c3087b939fc49a0693d1616bf)))))
(br 74
(br 107
(br 105
(k 6 8 0x2ad0324c53c8c2ae5e5891a2c52f25f558f94955460d14a28da3fcfd27170fe4bd164bc55d3f2dc8d4e48e124251d5162ee7)
(k 7 12 0x123223170b6f322279a4c2da361fd3646d16e70fe8191b40d52b7099cb5414e92d24c4b94687b9eb248d1f22e91a4d0339e1239c89a67111e688c7c18e459371160cbc44c5c304fe29d2e14e5b63c8e8a222c728c43a2e49b04979629b2dc9ca5e40d6e9d8ed7c9da3a9192f2c4f98b8aac7414e9755a468bd1622818c12729188b4e63afb2468ec242c582225464ec5d2625e8b14717425cf27))
(br 77
(br 142
(k 6 8 0x609bc8199673a9c80d7429d2e39d013c8c729d83451de9792628697b1c977395434ccb778d328dce5b8ef25f0332c28b9d4e9d)
(k 7 12 0x971964f52f4b5ce8b26497a46a718e5388b29d3a551654e90b25e4cb9c24ccb91a9cfb1ce96c5eb32710f3bce71e68b29c88c5d2e21ca76083ab1c63a6425cc734ceaa791860a9c4c89332d4f234443052688c5c9793228cd38bb9e4f452368393b93a3e7981d63f410f9939075163f3b73841cea58cb44e98269a4c96b9e2e0d3739fc73b1c29ccb4b98e7388b58d164709))
(br 67
(k 7 12 0x11712e43d1622d8f231524ebe44e8f911663c8eca551ce79a2e2358225cc719663a2e474520e11ac115707182938b8b341dce1ce7f31c739634591893cf454d55f30916e889698188b73996206155ceb308b73c8d8e31c5fa1e63d0c5f98e40d4e2fca765c9d8211f24ccb39ed35514e6598c7c89339e4e539967f07b5594e65bbc91add3b1d)
(k 5 10 0x2c45f94ef918c7b14e63c8cf340c3cd1748d1d5384764ec15fa4c5f90743de6cb))))
(br 162
(br 58
(br 75
(k 7 11 0x3bc7798f2308b2a62317152f30bf32d527798f0b0f3458a9658496998ee7123938bf5496e77a1c235262c51332e4624c87b2de627665a1dcf0922e779133be3e8188bb1c2dcb6ef8891f08b91c3cef6588bcb434e271f21e3a58e69c8c34e2e44ce968c9dce9b11347d2748e222468fd7de623f5f49c9191f88b4dced7)
(br 99
(k 7 9 0x21d0b034e469b246d7888fc30c9b859e649e2230c96a9c8b21c6190e344e921cbe9b9196c48d0e12f3da1c990da8f1de8b6194124e404ef979ec22e26212a922d0e5252f444f217c93a0d1374c8d36e7)
(k 7 10 0x42414e45c8dde2463fb448b73a6c0fee768824e5f1739d16d709b0979ee227993173b5d16a3049bcc43ca349c5c4388321c9308bcbcfe9b2fb9e6229c4590e61afcb70a3438d328d3649c97c3d86e73d834d3621e8761b9c32c69b9d3630c9e3bd0f39d0ea718643adc5393649b5e46a9)))
(br 50
(br 96
(k 5 8 0x6bbcc77a1c31d362347b6b8ef22f2f618ef4386b9868f1de871277798e9b1fc44459363bd0ecb)
(k 7 12 0x44cc325e89b5c65a4e91826cc3acd0c45cbdce88cf4939e68b84dcbd2773c045f9ee6b9ce1ae931ae4db9e6221cd70e2e759a8c919270e277acd23888b74bcb31671142e0624e77a1c1ed324251e3bd16c312f458c3424999e89fc9e021ecc29b73b1c91a2e10173a3c88913739969f24cfa18f3b18f2f14f2324e918a29db9d174d8e74ed234bc48d268891329dce9dcf446ac5aed3))
(br 68
(k 6 9 0x10ea71277ba4c7790b07d55bbcb7899276ba5c0ab4593f1145daed31ae4bcef618b74452f42e0635c8725e1ef1153b0cb6c7)
(br 128
(k 7 9 0x9763bcc25d6e97897b1e17031823bd274b8bf8585fb0489a5cd38b8f779a4c1de874b98230e16116f779b2c4ad2f8184dcbe1e93893a2e9b6981ee5e95a4e8724e97a6d8e44c9390f89a6c95a7665a1d2ee7)
(k 7 12 0x21c831ec619ae7f0d6899ee6b8c125e89aa50e6d1866b8993ccc37b8459ec9d9321ede6978985b32c65b441ed523cccb4bc4c1ed8e32d2ee743a34539961969734cc729e2631ce712373889a46e743c87cbc97c9cbea74d86b09735c4c25da24c92f4597c48d2f2d9cea76b9e44989332d2e4bcf30fd8e61)))))
(br 58
(br 170
(br 132
(k 6 9 0x55a5d074b4a087b9b5869307b49996f30a331d3641c3fa4ccb1966bc7d5224c558ab65a5cc777be451850451ced967f35e3e41c51be65a09b4fe769712e3dd364ee7)
(k 7 12 0x558c797d3d1720e29d8f0b0fae70e74598e0e745afc97a9d525b9214ccc718ef9778b745cef31c548e745885c85337798e554d8ef34c39cf95397ea9136859a605b889ce59778e740d529720625dcec73ec4c498f36585bcbd271fdce56c83926659cf2f1fd521f29b25e95a4ee763b0c458c32f849b0e2639c4598f2f5388b9f293ac8a931c548e769c4c49a062a6222a4d373a9cfad7))
(br 152
(k 7 11 0x54a9c4bccb39ebe93a2c31d1a31d525bb4479a0e2470f5396e40d8e21e3fa9c68a5c53a2c53916a311368b1dce9b1273dd0f498f72fd0f6585b8f37b88b5fb2c8d8fe4bc7ba367f87b9d521fc8993f97a4ee763b0c44de68189fbcd2612f93a36a928dced7)
(k 7 11 0x93b5c7b8fe8798ec3186cb14e688a7548d14b8a93bd274598e2a4d314e8b23e8791177a5c73a5ec714e688a7a6834597233e6b3274d877a4ccb39cad853c8ce797aa489a5e3f8a0cbdcec76192d50431e826898645d6c68888cce9a12e45d7cd3a0c4c8890f1ce49cfe4610e4d926a934c8b222c797a9dae55)))
(br 142
(k 6 10 0x13e49b5c9b1ec7389f26ddeb331ca317e5389327d965b90332ce61fc659cf2f61897a4dae236e73dc39d17273bc618cb30dee5396e7385b39cd36bcfcf69d)
(k 7 12 0x871074389b35c93a66c30c393b9e9a9d0c7939521e683a4ce74e83ce423fa74ab59216738e73dc3dd9673c6d331ce1b4609fe232731d8634d270d3888a934dcea76b8cb0f6d320673b1c4788729cc74db043cd1739e9a9d899f465a3e13a69946938b9e60cb3fc7c2cc7ba6c9dcf09))))))
(br 82
(br 104
(k 7 10 0xd70c2e70e98b9036b903739fc47c819cf431cf1b4a90f35cd346e2674a5c47d2a34e260fe36b9d0310b8fa061fdce95a191f0185de8b80b9d0397b1c8792f0da3dc7d03639173ed0f12650d0f036b8651c442cd3b28439c6a2809b440e9a40d019d88f1a67f8b985cea3)
(br 124
(k 7 12 0xd72fc9f0eb4e53350dae8717f3b236207432a258c6d4f1722644c8f9def7888d745c75bbe86ab2a235d361176b97f3b17e55c7c8b916e7b0b047da1239c7db5d0e5587f1363f9e495a62a1a3e712c447cf2898ba8c48e228187f26c459f71121273d0c45cbd0e23e5c9de89d44b2934b091a77ac43e9867da26761361ce9ba8a4f2f16d172638f8a72da8718e060d68973d0e2ec7)
(br 74
(br 99
(k 7 10 0x44d0b45c4d9a685a2e10f090993dc2e8697c7c8f880c5c7b09b8ba1e8647c6b07ba1c065f030de13e3fbec6f9d845ac4512250e1fc4d22533110894388b26c7f4c88fa65174065e1ec7f1ac0fe9945ea24d2244c87f8bc0686e7)
(k 7 11 0xf746c6bc4484c7ce723e73bbc6ba728d8bf2ae870323e8d8e7a19d3170e98b8849f72b0e6404ff175f8e740c85a0673c5d4ec10f73bca1c5e3e0ff174990b42450ea3177383fd0c3dce729e5f5581b4c948fb42676558f739c7db5cab81837a1293136404df0307bd86a244c7c50ea24494380b9e2ea3))
(br 54
(br 99
(k 7 9 0x11ed30fe1731f0a75fcc48f91f1385ce45569626ed3276ef7b8ef89831a76970c68b1de8758c4422e970ef8fa2c87588c30c6949330b10ee7a591723e8190b0b216e75fd0c80a4e23c8b7793140da72f)
(k 7 10 0x7b9ced32167ba3e49d0b25ed3405ce1470b0a2bee5ed34fc5c858479cf0b1fe2e35ce73dda6b30875f92742d4e217314451b17f434b8871ce4bc2c439314062e3dd567f518b11ae4c5cf1311388bdc106fb45d3e4c54f2f69c0c7b88f50cf75597e44c9b88f9d91f97bdda6ef))
(k 7 10 0x3dc699af1f11a4d9a628e16e70d37b9ce22eb96b94f031036b88d22f0b5186bc44e712f3dcff030a3738b14be071769a7c6b88f1567f7b8797386b9ef0313150e071739d46b317e4bcf769bbc50d2f8f8a72e4308f297bbe22087a1a5f55117a1a5f318193156d372e497bbdcec7)))))
(br 74
(br 117
(br 139
(k 5 7 0x10b4252b0fe2153e47bec69a26959d32d12f89c0c4b98e519a63bcd3979d31f)
(br 76
(k 4 5 0x2dcd711242c9a224369362227c979ee06c7)
(k 7 11 0x5f901639ae7b17e6598c9317e40d01aea1c12f1f50dde6baac27dae40d6e42c6989f4bbbcc707b77ade762fcd704d63c7d0f12ba9a8e2c44d31c9d9dbbd0e27a40e86ef10e4b9af1f55c2410f275f92f3e4d325f035b895c45036b84da7c4f96f3b1278184dc44e98fa1d8efb20665847e869734c4f89f4b90ecb778558872ac9b1f24c43c0dae2027b27d3b23e81a1d8ed1)))
(br 107
(k 7 11 0x11313b8ba1449ca334e2e3de2687a4c89891b461e1a3231569191748e8a2dc9fc5c7caaeab4384c7c28e2e4fd2345d1b84850d2e51b451787b9c93a561569dbdd337c93b2ad464ad820fe3ed36870e63eca70fe993d9372363c44898b78f8aacec9d96f132a23d9472b8889fc4c2fdcf2b8d85f90f3b2dc5fb9c3e4c17dc5e8703)
(br 77
(br 99
(k 6 8 0x39d1f16e29cf6970b77d943202e98b8339e532b32868f9f647ce74467a47ca70798fb448f8fe9926874b9e03230fb29cf645d0ec1)
(k 7 10 0x21ccb39c77a2e3e606b7073d0cfb7c877c44cb39e46a70b373a8c3f91722eb37794e40d231d2b373b4c1f7038bb049f903379a2283031f281c24d18f8a1a36f940ca19d33f7390929c68c8c8192368b9c40ccb379035391f32da2ab8791b32c8d997551a6424d14cd6e22c4f4e2d11bd971f1095b90b2de36b37791f46c739598fd0c50d3f73ba62e97))
(br 67
(br 96
(k 6 8 0x8bbdc81a1e45b9c7bb2c8792b2570345e4e25680c5cfebf0f627b09404fe46b1c44503206cb938f945cfea7)
(br 99
(k 6 9 0x8b1ecb71f63a5438b91a39c1ee061edcf432a91140c444da42bed6eb320239d11405ee4ae12689117d88d202ef1fd1723)
(k 7 12 0x14e5f9fc3d9165f95665bbc7b9de8ba06b714e4e54346c73a9cc622d1b0e78da9cab778591f6bf3f8ab46cfb5bbe43e4d18f943389111f287a07437787ca0677cec8dc5c8b5f884a1f1f40c84917113a48ba122ae662ad2b81a1f431013be063a52b42c6d663dd1b1de8fc0c4cd1b7791f81c2447d568d9d3173456e4acef15f3dd1f3be6668be4778d18fc0c4adee4ae4e1fc27606b71c63e77c259697)))
(br 92
(k 7 12 0x27c4f92622cc624cfebf13f9da2eb71ce8ba8c28dce13247e2e6d48d6ed32767393b7d91722f1f1063db9c8fa5e74cee7e2643fa7cb791b1c4f8de3d87b698e7236b72863e63ebf318b727c7b17e631ce13f84c2d8e46c69d0ccb7793f3e63e6f07b1bdde286e735a3ed19d837b4c93a7e3463eb7116658b732e3e24e8794c5fa1bbd561ceaac6ca2a068f9cf43080b4d0b73ba62e97)
(k 6 8 0x88996a72fc49881b1e1729091c458e9924e25dde3bcd332dee2aa9e9df110ef3dd0d8f3b15540e362fcc740e8717))))))
(br 66
(br 124
(br 170
(k 6 9 0x196871174b98ef71ae8ba8c1ce8ba5d0e45d4743045a8dce22f376b8fb30c3ed0e4d63a6c3dcab40e128b8fb08981c5d8eb710e8b83ae1299a1d173f91755897c4d8eef)
(k 7 10 0x40cc718ec31aefb0a3a18f7959279ec241df3b89a869587f3ac4193b4bc8989b1c4da86a398c5c73abe9d95631cb732cab4393b2adae39cd71438f9de32cd7226c7a7a1c77aad164dc77cf46b98f136190326e81b1c9989f81b5df765))
(br 144
(k 7 11 0x156ef166778558f6ef4fa5c87a7627e06c72464f89b49c2b93aef43a1642cef55a2c2acef89a0249cc735cf72dc4beaaef81ccc8590b4f943555de43d0b63b0c2fcab4593e2fcf735d4640c439373de776163bec4c44fba4fb1def75167644c42cb744cc497a87015148da5ea1d560717)
(br 64
(k 7 11 0x61c3d09404d30877b9ce6bcac27a9ba56c38584db0e2639e02c726643d863ae1221ceb80bbc2dcc7a19f650c9b21d6675a62262d716e77a1c99a127da6eab03074a02c7202a359887ba58275827c9b6998e5f09b6393751acc3f9a64db06ab17)
(br 54
(br 194
(k 7 11 0x35ce73ed0f45c28dae5fc0cc712b40d7e738a32fce98b858c5cc363c2c21e0663adc39c739ae9f9581f52989cccfb638b10fb4f92655bdc89962d78185897c37a8c6ba4c3ae5e35dd29f8bb4c8b95614f9eaacfa2fd17226ab5c823a0655a2c2ae7a7d438876388b956f71723eac5a6ef)
(k 6 9 0x2027da168bb1c639d63fa5e55bbc858a19a70942e5642d8e2cc971f74d2173f1277da12eb8b90b0f72fcfe34ceb55c25df55))
(k 7 11 0x3de12d342c859f621e85cf4fbad94342cd39b873956d342e56b31a65b8f78f8d373851d0cd33a5663a475adc519d30b226d34fc5c4ae124bed22269734e5222f1350c3dccc69cbc6b9ce42d3e5590f2bb09430fed398c0c40cf64f885a7ca244cc39490f3ed1322703318a1c3cfb40d0e286979d28d25e74a7ca1a1e2ec7)))))
(br 162
(br 50
(k 7 10 0x53bbc368d745dd61cf233acf29f11e3dcd72dd173facc8f89f29e0635c9b7386d35ceb498f739d968b21224e0650ceb80b446888ba2c4690e40dae8ba7c24daed17586897c710e2e759a8c749136886321c992ba266423f8886110ed104ccbdd7018193d57430d1e4c90e6d20650c5ccbd13a8884a3c9f234c280b45cec7)
(br 104
(k 6 8 0x14e5bc0c3a4f691966e71d6cb23e4be0644c91cbc4dba5cec710189880a1e86748871618fc4d9697)
(br 144
(k 7 14 0x4f9df1116677a4d0332c3bd03143459667796c9594e899de9313e77b2d124dca744ccb3bd63612222870f49966e90b33bd26818ef65c0474877a2c538ef45a2f61588a72dc9f3be02d32022c42ddf6859d68988897264a1a2425d6244ca73bd136125e26c87a1c0606c7)
(k 7 11 0x69a7c8f8e973acc6596e85a8669c0c85a268f88d264898884bcf6a78191373b1c80a561ef1f39e2e819de2172b1cf1711f5ba87032023ad62ef4b91f0ef44c4477a165bc0c74a02e763874c04888fa40ccb45926b1699b439d66819de16e65a7c8f87bc05ceb312b4057e7bc0c40c9b3ad624457e44443b2deeef4b88ba0677ac4e9206659cf016992f44497a3e1de898896c80b9d8f5d))))
(br 78
(k 7 11 0x147033bd210a381b4490a2e689de27cb713e4996ed70cb5ba1e0623665c243fc2c4f96f039f9b41fc6b96e85c853e0872c4f7849b5217787f28c739ae5b9ee979b46b9df218184bd4e6bc0da27b2165b9ae8b88ba4ccb4f8d768865c244396e93a4311778d712f43afc5fa5e4bd3e77ade06eb)
(br 99
(k 6 10 0x3fa1e1285d0d2f11e205364bd324d1662429f7593b4bdf22cc97bad33112b6978fe1f4870a3a19d35b1fd2f36b9c21e8621ceb14e9b97840a6c1ec8736a649a264c303)
(k 7 10 0x81c844f8e7479266d11e498d74fbac2aa66908cb24dd61ee9339ccb36a2c2ccc21de599f31140cf210f5d408889ce8f1ae75a7c7497e7ba4c87369fc21d1105c9ee539fd0e2e50b4fc0cf222e45ca1aa3032a2f9439fc5c89327d176bb4cdaa3)))))))))))
(br 82
(br 134
(br 96
(br 74
(br 138
(k 7 11 0x79b1d0745c22de64be2ed719e3f89728cde3d86b98f230d328cdf1717e22daef32dc7c29cd731e4609abf146d78b84bd7e63cec5f9ae4bd8f2d4d43ed176bd25e622c4ccfe63ced9e7706b9fccfa09491ae89d04f20a38ba4e22daecf31d1a93)
(br 88
(k 7 10 0x6f0e633cbb26cef172ea5c7794e49d0f0ef456783e8f624a3449b4d8e8b04b9dc7b19e8b2e89dafccf35cc718e3bd14ca18e5b3eaa411b1716f209de69a2d8e24e9322e43aa4ef5f88b124ef13f0a32f49b4d4e6d)
(k 7 11 0x4bd332133b26491a7667c9442d2333e77410a22fc99b3c368fe37b5cc79d885944cf93d2420e63ced27b0cb43cdae49484a668bcd43bd7667d1429e4649c46cd62f4912f79cb4ee14f0b818d724685b1c31ca322e8e0c63f9e4712289b1fd0b28d141f68bc9e9229e5a28685a4f1da290928f179a9b440cf743d4e49d0b5f8732367f6789aa4e29e5e4f639552701)))
(br 62
(br 88
(k 7 10 0xd32ec67a2c7785da6cee17e791cd5229ccf45ccc34d1b6786310ea95f8770d367a2d4e2a5ae5b08724d7e24c8899e77a2d4e6d0cf3ce3e81c3c43842e5a7347831a3ccf47d1645d3b49c31a2e5f91330d2753c2c8d03f53b4d26c7)
(br 78
(k 7 11 0x69b5cef0d36b845a6cd306d698feef082a943cbc25c8777888bbd4e34daf130c36b834e5f0353bdc25e34882773f84194f352a68e9f32742cc63e43f9772f42dde2164154afc5349d9e685db67222c7733e82e9)
(k 7 12 0x14e6b8d729c7cbbd0e14e87136770d36ba2c8fa061c4d39db1cef9783bc3cc711f4bd8f0b0976b98ed328aa0bbe2618e9a9fd0b10eef5f8439b493a2d03087698bf31897b5d166396c42cd336869b5d1663a4c3f8a744d3623cbf26cc71ee5f89b979fdde77bc9846b99e24f2f42d8e4743bbbccf0da12e45cfe77a2b5e7635ccf31d0b8190b35cc744c6b8873cccf63cbe5b01)))
(br 56
(k 7 13 0x28c3fb0c4bcc3548e90fe5d87f61bbc45e1e3f946d721e74b3cee08744e468591f8b93b21ccf45e5e61091a2e7f97b0d8e9b0f755a2e3dcc67787bbed520fe0618ecec16e77177baaccf1d2c309dc7449c9b1755a8cee18618d273b21d230c39d99f0b0de43861c2e2624def1763a3c3c9d249c8b9e7134b90e1e487968ab42ccf25e87818771d23988ea5e93d95ee4bda66d10f4bccf3cb1d26a7)
(br 116
(k 6 10 0x1371f6789b40c936b94e8b055c7c45cdad730c23b358b9873b3f8c34684ee2ebf29cc39388b45cc31624e8d46b99e619953677)
(br 50
(br 95
(k 6 8 0x42c679fc3199e798a785879a16a94ca0c6387d8b19d98e2e2a47f49d9e31e168f10f40d27318fe1fc9db1dde87)
(k 7 13 0x7999ea3117978c33b90e0eeb11274593343cef2f678771fc48e961467797c9430c6f588a922e5e83405ae246859874b18628d0f130f6438809de7b4c8cf458771fd872f63a6c6b9462c442d16a3678d71dd132c5861179da262266d888ee610f74beca4d0a30f7a19527744e7633d178fc55010c3a4abab163a3c438cf21cf2588873dc7928a3698eb1888cf42e06a7))
(k 7 10 0xa31b4a913b3f893264f314d9da93173b8771a484a2e6d41afc6783bcbdde25e776b84ccbd8e9b07bcc4da31d0b26317ab90b24e8ac5e9245cef1159988bafc55bdcfe45d467711742d467b9b6763bcc742e5a8f))))))
(br 81
(br 84
(br 104
(k 5 7 0x39c18f6196bcc4268a368c735ce733e5b012822ae5e41ccf31e161a72f46dcf15)
(br 74
(k 6 10 0xeeab42ce73cccf0849fdce47d0f6b814e5f5b25e85c1d8e3dcf95f9252648b679d44ec63a4e2e7992f7389922d9f011ce42449bece2116f328317928bf24d1f27697b9d3315)
(k 7 12 0xfb06979c248bc949923634d1b888cf9282273149dcf4d4961209327e768b897cede725445f639d160f64db1cd733c15cee2621fb9d063dafd326522e7388ba3ccf79839d0eb3298c735c49a3c9f7d83f98e9b10f439ce67acd3271)))
(br 105
(k 7 11 0xca34a7c9b05f33d8e1ce794fa2433cd744847b5da210745e3e9725e8bb5ccf4aaac23ed79d893a76c78588711a4a9bc1fcd29f8b93b22285c9c85c1c0e99d9bd1a184b1458fe44c5d9e42d27216679259dc7c53cde49e1612a6f9dc5dceb3)
(br 77
(k 7 10 0x37a74938a2c9dce8b01e5327f0c2777392f21e4ee3ee763aec42e368490b6391f21f173cdae10737c6d0923711236848f31f2b282cb59e3443892b0922c496769388f14392a3612495014598421e1e678359c495379e5ceb3)
(br 70
(k 7 9 0x8f2241853e27c14e4ae73cc12e584ff3b7393f174aaec43abe41cd79da1625ac73dc95a368fb5de623c6f25b59276e9222f78b92511722e93c2e375922ae967845e13352168bcc49294384cec98c9c8f94b4ee0e8894b92cb5ceb3)
(br 63
(k 7 10 0x7ba126d22c45a248388bd5d0f40c4ec9d9ed10894f846d2d426769573aec24ce71cf4d329d239c8ba12859277da4c45e764c64eab3b9152368491b4c9b47ca2a794aafc41d9e35de6236d7287079d8abcec79a77358b89db3e4e237172770749e16b3)
(k 7 11 0x18e45a2467aac6399e24f2d73acc97a5a8da4ebf19e24e8f24ed796847c1ccf84845d1e6d49dee43cc727c4b9ce4ed3e9518e39d2b435d880a546793e892128d90745ce79da3c43cc23694b2133b73873c0c87b5c9a8708f21e2e10e6f23dce46d9f4318e8b8991ed3b7391b67c9c988cf9389f0dec709f23e2ee7968cf8dc2d6671))))))
(br 116
(br 105
(k 7 11 0x14514e91014e2e954b94e6d0da224a748a7c5384ba4f1f678978a74573a2c3dcd729d1748847d22d7688f733c88a3ed745aac7b92f21c1f53f3b73aec6b92724f178890b8181a68a8b19e33e8a791166d13e47a45ceb3)
(k 7 11 0x46c0a72736a2c4db5c2352a4587b36a9c8f899b5e6a0693dcfc3b9e5364fe16ab26a9392785afc45d2342e7e46cf7498f788891a573f09b2567b9f8939d5158db44469368b73b0c93887a2d3626dae29c68a6c67c2d5643d1b0ef3b2070b039e2f2b0e73fced0b3bc9d7e9d21e83841cef3b738f70eebf0c33b9660deb3079a2a1e774d83cd86773fb9e862fd0723e9d91161bdc0e33f1fc8b61b9e6abb))
(br 76
(br 99
(br 136
(k 5 8 0x21ca725439a24389e444a2c4bcea268bb11f2fcab351fc97bbd12f7)
(br 115
(k 6 10 0x22c3bd667944c49d3b3f9debf28a48cfe44d2b10e8997f315493185bcc30cb6254f607761974951e53616c7b30c405523faec2a8f29ba18c31ec9b22e4e0e69b4fc7922ddf2f)
(k 7 12 0x1df134141e61682c1c5f8952ccbf1e61661bcc6182daa4794dcbc87a2697a464bde685891d04919ec254bf9f8f27bcbd0bab8bf3bc4492a49d7e550f209aa94a897c2cef5fcfc4ac244bd525f9def79da4ca0a3a45d7e45e262469d9ee0a504829ec4ac2e0e0f6155454d9435dd8c8b3de5f1f1273bccf8e85d936793de5e17e539e61703)))
(br 93
(k 7 10 0x12b352a4971098b83fa566a09a8bcbd52bf3bc4d497aa5ee2cc8b9eea95f8c34bc1ee5f1b77c44838a72fc88bbd5629c21c955397f352a429d5637bbe5f0312a3dcbf14543936b31362a7093fa56862543fa8a9792a870871fe7698afd524c44ee4a9524a8b93b8dafc48aae2369fc75313fcbddee7)
(br 75
(k 6 9 0x81a9cd135c938a9879df1320688879c7d114786d222a93ebdc35c8dc460a29c7d345eec31e68d8ef126799863da16771863daa4fabf)
(k 7 13 0xcf35c16e06a705f49e061de5d41493bdd12689fc6b91e296ef88849cba7b9fdcec30559e6859dcb622e97a228dbbc79877914bba126ba4e25e73a0b253be764d3e84ecc64d13b49e5e7997512773fafc84897a4e7f77881a1e2564f2f679ae1e688a3dee1cf151de6b88b1e48773d2d05222799cef7598ef3dcd708aa6dce39d117b9fd86444e70831ce878196c1347b4a91b13424b6118c9a9d3e9fd7ea9))))
(br 71
(br 99
(br 136
(k 6 10 0x1fc8d2a42a563230ea58c1c618ea710e289a4e778c385a243a92a44cb144a2c82952d3113a59167d8bf184779bc8ebee76f7)
(br 121
(k 7 10 0x1251aefb286c322c7ba129326a187151b6161f4d1548952c44aafd138488aaa5ef3b1139d9312a48bcd5ee45b9c1cc6d50ce21dccf3f84d186899246199e6d85861962494684d0f70934409a73258b63d9f5532d)
(k 7 13 0xc341489c8c8b0faa197e488cf54877c4e133b05497f155767617f3b849a62c5171f0fea286127691c4e1269a4c849a6e712f414e2589270f64d48845ccf2d9748b9343d8c66789a2c4b67d54cb44a8da454c322e85a55051221f552b1968b184905699ef07)))
(br 105
(k 6 8 0x1fc8fa4467aa467826a44859b64f0712229c5e5de7d3695235d273dc6ba4e8945c447390739d2a829eeb3)
(br 75
(k 7 11 0x3bd0b2352aa70359168d9252acf20e24f07446ce2772d2033f828939de612a42a61ef31de45c46260309c5f277cecf315251d17939df117baac11193b5c22e4ee743e2611b6ba0f2d20e774460ac31e6618953181f636cf0d23d8faf354861c444ac6e16bf)
(k 7 12 0x45b3c839ce93a1e3bc445df053f877c443f8b124f2f87b9d16c31ee4464e8586320235d274ee4a773fafc439075891713b115f8e74445896c9b42d9e33c79a2ebf35c3465a4a9115fc9cfe3ccd10f35fa74799cf09878cf22a58887a5a0ab3009b17739cc739fca6274fabf8d84462e7393179acc8b9ce3ee2279afc79a22ab7b82c59e445ceb30ba3eaad16a9))))
(br 121
(br 56
(k 7 13 0x186f71ee8733c212f7598f7619fc6b868b5e7e27f13878d77b90f21f050f65583fcd636f761a5c4a877538849dc97222a77b83dd6351484c3d4e14e61cbd36772a421e961dc877bacc92896a4b432d2878ff3584a55cebb0cf3e87b688d149846cb44fe0a97618979fc97a9c3da5e26b0973a557614f73a1c1fe5a9f8f942ce73cd2c80c148b8e795bdd66c7)
(br 61
(k 7 12 0x73b0c4db5c87a9c599867383ea1ce73dd7ea910f3dd562273f0ee3ebdc89c3d861f411b8fa7f3b9294e84a557e970a79791f4bd317b8a72fce73f8a73dc3dd124ab9c18c973087f44afe6a39c254fabf54aec829ee5f8651ee9facca7254979ee890e74ecc27da23433f84ae9a22622f705dc95124a94f2f46880b44bf255521a33f2fc53cbe16c7)
(br 133
(k 4 4 0x39c73a2c5fa5c9692e44d16c7)
(k 7 11 0x9708ba59eeb317631d6612abb0c73dd12c32cc96889a484b9dc8baccc79287bced2abf3fd0c35d163fa1e5147f21f2f255760809e4fa7722c954ba6c33d1625c871957e2ecc73dc3dc9a3dd1a7f1a2870ee3fa2d6625c68a1c1a2e7979fd3608b58c948790e4b97e63c4c25f457396196c04fa1567711a2fdf2425ce8717e679563ea5c1ee809f4fb9d8c72fce7849fc7399e6ba2d2aa9))))
(br 61
(br 136
(br 123
(k 6 10 0x47d8e54accbf046985761de614b93a125527d05f98ea93a8afa768d12e48bbca958a544392d5585d98ea723e93accc229cea711de22cef61877aada61de6123e9796c77a45764cd2f12a77ced8e89)
(k 7 13 0x35cc71766992763bbc55dde6b892a24951132d34d8e29c2551653b1cea34cbb0c245b1d0e20634e4eef35d572f0d36b89728a8da5abb112d377c4c2ecd38392d34c34d2d9dc0dde1bcc36391b31cd36bc142ecc7968ef25c3eaa636bf))
(k 7 13 0xbb34c9da163be46c721691858c8c57453d8f2d919d44257648d8f3b176699154baad2a1771f0bb3b83b96e5b2304ac2576e743d644ee4e4ee5a05b38aae3ef7103559522ada640c539dc98cd4d33bd762bf3b1264d927539d58f2f053a74ee1de5a3dcb30c23eaec3e9a2c79d858a5cc718e2ccc7929a2d36b89d46c1bd2e4fd8f3b0ef5d83b9bd2e25c9b63cb58705))
(k 7 11 0x559d47387f55c544d8d78d89ab5c82c6dee2064ad649fc144a92753bdd569719e378e7438d742c8733cfe29e971664a9525b10e6d0de4b90e1bdae91117849fd56d32468b92345e122ac8714b3de223ba7e763dd86136539fc9da1281a1c8a87545676951863be772f73aec49e1627c37a4e7648d0b45ccf4a867a6cc32ee5e30d3b7b93b13f1ee9fced264db0e0ac7))))))))
(br 142
(br 104
(br 81
(k 7 12 0x22c9725e872168f9f67f11f23ee74bd3624ce72272f0f71f69b1c9689f8d91f43cfb2a21953b2527673c6cfe4ec1fe2e930e23dc7ce769b5c1be2e85836c5dae216544fe69a5b1743c92c7d3e46d0910b406372d24b1f12735e37036790f40d0b3a44588d2461269c95ceb308ba067f2127167824f01979058fcb48fb4daeab)
(k 6 10 0x4050f20287cbd0546c39e1e35ce731e0613a75c3e2647c8fb4c5463e81b1e0a1ae67c0c43e26e78d833ca73f90377a7440d56d305d3f85d459273bcd336b1e5e9909d1aed39d82761e978f9cee9))
(br 116
(br 89
(k 6 9 0x93c2c7db4d9e34dae24e4044fc2e36a319e4f8fed38bcec6b8cf35d270c39bbde6b1121e21e49e167bc5d464551713228d9e8bc2da6e7)
(k 7 10 0x11f2ac8fb4c23ed355b5c6994634c9728e3e28e22cf10b4b9a640576e71868584aac5a63ec39d9f0b1a61b576518889cebb43a76f79aa7c858da27e44c2e6a2aca36b8d37b84fe6b01202c3738a334c519a71f39c28c73c6e16699b43dd1b51cd53e09367b046793ed308dc059ea31d62ad2e3054613e4bac515698d37bc7c8d9466984b9470160b9d2b17))
(br 146
(br 74
(br 81
(k 6 10 0x40c44ced8e7399e2ee2e8d1a635c3ee76c739c81b3c81c5d1a1829b34c9b5d18e73a2e678cf23f1735c45a36e73f8e74d9a63d)
(k 7 11 0xbb10f5d85faec3ed7ec7afa1c4b8ef5d8b163cec5d92eab0fe1173fafca71a677a1e1f48bc7cfee75d8771de699ec1f5de698aa730e7809e424c7b5f91f978698f71f829fd8e9908b0a2249fd8e33cab39d2e33ce71c527162ef0c78f9ced348a3ca890931d170cf35ca725ce303948639556219e5a62f3b1ae6798f030fe63b9e02c1))
(br 124
(k 7 13 0x44cbf1a675a4e162d36b92f6397f3b2262ec44b1e5e5fa1c6b97eab0ab2cdde73897962d36b88963a1489a5e39cd72fd3a35cbf276c7588e2c1063c4d05309052fd3a22c9db1d6217e973042149f6b9ced33885fa7447e2e1cf1745b1d128f17e2ccc221cb113e611ae7393e9d5c843a2ee72768bb1d12a3)
(br 154
(br 81
(k 6 10 0x276e735c5ca2c8b83d0e28567867c24d30f4699847973acc698e743880b5c80b9e761c59e43d038ba7c23512c7)
(k 7 11 0x39c1830f182e781a1c4450f40c809e5326091ec70ab30460aee0643c6794f034593e39c44c0c305ce306070163cbc8b8cf81881b5cef33e661ae8523cc18792f4ec853043e90a8f63ac46787d7793e43c59a65766088b98c225327f11e9f0eb40c2acfe759dd32ef4e8404f29923cc10ef449723ea158ebf))
(k 7 10 0x6bc44e70a334d058f8a373c5c222bf39d76444e76988fc5ce751acc848e78788988b1c2fe1e2cc8f47e0a17f0f88bbc9786bc145c8ab3b98f2f18e25cb331e8677afd321c5821945d1ce8918e8d12e8b94f47dae710b373a6d4703))))
(br 128
(br 96
(k 7 9 0xfaa1838afc438faa736c0c39d1e3e8e719f034be6ac712342d8e679179d87dafccf212c70cf399467bc5d2631d17053a5e2f43738bf35ccf19e638cf29cc73e9f72f02fa5e7b6393f538a767d0e0695)
(k 7 9 0x3fc0c22e662fdd6ef14e779ee73aec1b6a67585dbbc4aa6e06255cec72869390324e1c6a3170e73f936994a9333ec22ed65da07170c73de06999aa8c8b8857785f9aea38188b90b3dcbf35ccf81a8d2b1b))
(br 92
(br 81
(br 124
(k 5 10 0x17f1722ee709bbdce735c45c7cfb43957110d347e667d88509ba8a86938c712ae769d862f2f)
(k 7 11 0x8b91f50e0645d667f0b373a6c39d6663b4c25ed36389da5e738f7559fd0b81847e5e9390339e867f0e7c2a370b07da62f797b4e2e6d0f735e564e48fd862e11b8bb9c73b1d3635c97b1c4986b1bc7f73c5da69521e85842ec31b8b8bf31cd795831d328bc2d2f117118f91713ebf1164fb5c586768f90b88b1df640c6ba2e73c6e6335))
(br 76
(k 7 11 0x7bacc3fc0c7b8fe87bbc22c2e9fd2a255133dcdac72061fc8b7788b1033fa66ef5d82acfe4394f0322c39cfe9569877bdc4a8dad363cbc05d9a6875397e6d8188b22621d4e5d8bb5f9b5de2ed661034387f73aed2b1b)
(k 7 11 0xcf3bc6bacc19eef40d2e6d0c34bbe42ac739aed31f6cf818679569734dde18655a5c3edae77b4df21ac8b276c310e5f88ba1bed8e35d0f0da87bbc34c53aed0e55cbc34df212e6d77c4c7c9de3e487bbd76bf2567d90f47c428f21a684d0cdaefc1877a54851e57e97b1cf711)))
(k 7 10 0x3e4bb10f40e6a7cb1c7c97e598e75dc6c2fc9f22e0642d1b5998e3dd0f40c459671b9a88d8bf31e87177ca8c81976699032ecd3369352063ddde699b58e39d031ce3dcbf81cd47b9ce2fe062fcf77d9b4f98d89a93542cd326a85afcdb0306d94b1d827d))))))
(br 130
(br 78
(br 116
(k 6 9 0xa32ac55cbca4c2c3ad9eb10ae8b9a4c5e1669a7c0f685c3d4e6b853cbc8ba6c263175f94f0b3b853c2cd34f885afcdb03)
(br 92
(k 6 9 0x9aa1699216a319e30d321a6d75187b1ae9928e068b03f9d70735c194fea39aa7c9a84c90b35085a4cc60e0f68788bd55d7350f74988bbc518f3988c335d0a13635cfe69c1c99bcc4fa8e4af9)
(k 7 12 0x23c851f2f30da25e6d77897afd529907b8187f07b989870f3adde1ec879d68f4f8ef35c2d9d67b0d230a3df2132bf17e8f54c945191730c1ddde81a666a7c84bd7e67c0c11ec30f647bae6a69a7c23cd221e75aacf610775aed3e20e851d71161bbc2eca326cd38397e2ec8f77be64a8902160e4ee4b354f82ecee9a8c396c1d25778bf276969f55301)))
(br 150
(br 81
(k 7 12 0xb33e4a91f213e599fcd317ef992a246391692c043f91659a1631da62cc8fb1e6a13669c95f2b923e6b88fb1d3631cd769842d8e34dae8b136698e29cc5e9222e0229e41d1775a766b9fc6b99e9b0baa922e27c7b639aed392a54859e60d71397a4a06998a3ec72863f843cbda6d75c91733c22f2f47da6d755842e0e5d1124ecba3520e27ccf44c9427707136cf8593566d1)
(br 121
(k 7 9 0xbf2c50b0ee0ef313e9254abe44952a2fca759aec4957e1eebf61867c952a2fccf17e67cc47b99f013eaa47b99e47c9f93f6b9eec34bb44226a915154c94fa4952a1864d1f5350fa61aa461c2e02186a926e89c2da2c7)
(br 71
(k 7 10 0x33c3ac75a16c78b94f070f92a4fb311524cca70dac363a37011ee30d2e69861a167733d8e0d73eb0e36d105599e7f3e855be4b11a2c34b86bb44abbbc83be467a0eb36986bd0cd31f259986ef758809743892a4d1f2404b1549f58f25)
(br 66
(k 7 9 0x1f27d152113549f58e8dc043bc59b4cc79a84c5a663c1df2b90c34b84993e7d18685acd8e2cda607d61a5c59a7c13586d733e36d106bacda67598e35cef0b3839aed3172c77c8a8b1da213e6797e639f55325)
(br 61
(k 7 12 0xd731c25c9a3ebbc40dae638599fcc714351d2aeb77c944a85d1f5725d892b5da612e7d5489aaed3e34d6625c4967689aec5cb4c3e986eb77855986970d7558d759b4da2134599af0109325c9ab91ae952d69793135e46858d72ce76d109226d5224cda1dcb94b9f58f07)
(k 6 8 0x186a91ae266f9558d72a49f8ded11ae9f61a5c549a28582ccfeb90fed77cb4c8b93b4981f57293978b9344a7858b94f836a4c910f23692e4d9f586c7))))))
(br 62
(br 174
(k 7 11 0x1394d4779a7111a630e363cc24c9f63c1c4bc6e768185b1569720ed30d383b1e3ed107b4a93e136617c93b0f6bf7790947c5993f3b40cef5d891c241edae84c7c97c0c3be123ccf33b63888a3c99184796984bc7b63cec1de639e5099d9dd1154c9488a3e1ec3fa7d0b8189f25e4fc0d7640c45d164fc446793e1e46d6bc7da6e9)
(br 166
(k 7 11 0xe91d2458f46998e9291231d6231e02851a634d8e34e0e7989920eef3b8d37493b809b440d563dd1b618e946d076989d9a7073cd8ed10c741c63bce6231e4a58a0218ef341d1b40483a263dcef31496761ef3146d2581a22a9)
(k 7 13 0x345ee69a1418e69a167f1747c2ad2e5d891c058e15263cec549a2851531f7b868a268ba151f69cc45d8855484f98731639a24ed1f156857bca42a5ee27ec70d163bde762a63ef323e4a60640d7621e8b9af0345883a2e1aeb18fcd5a6e90ee818d327e4ee02588d31fcc71a663d5d03a8aa50b251351b5762c46d698c32c55311)))
(br 54
(br 166
(k 7 10 0x13526248d179ab1ca922eef1169fa374916630c32c5d5245ddf3b0bb9f8bb598bf29c4b94717819162cd0313b59c5da6e911b5995644c699d31748ea634cf735c91b1cef3d88f1a6ab9788d9fc2cd8ea93bd86d1)
(k 7 10 0x1c428e17394445184fa8d664450747bac389a6d711b0c728c5198f519dc1e2ab0863cec6ba0646c5198f079d92f35e3f294cb44618bf276bb30cfe2fcc317e58a8c4ee0e8faee6a30c1dd6681bae162c4eb22e58b5da6e9))
(k 6 9 0xe91664589f0aac722d362153f22ddf4914913261cee02a90d35c87731d8619f3f46c35e36a322ac7a490746cf71ae7ba8c779ee6bb4c153078ab1e7633cab31e06d1)))))
(br 150
(br 74
(br 96
(k 5 6 0x1d47918e8b9c442d1e8991722e79be5af490c735de631cd71adcf01)
(k 7 11 0xba38b45010e2859a280885d25013441c6931751c6c5251719e152a355b44ba0b3858d78bd250138c1c839ae89913389091c602f30d72db1726d47110b373a2e18f113d8cf2fc5fa5c488febb13b44d4f5493b49d661edaec779845d7e970bf2e8e246b1cd31566b92f3cd175f839c9d3b6781ae5e3d9748d63aa51e25e9dc1c939aef90ea678b39db9c739ae2a58ea4bcc9d93ba093b23d1f4bc5d4725))
(br 104
(k 6 11 0x12345d2f226186857bc6c18f0b898d3186eb0f635b1e5e7bc1c215660e736d348510b1ce8ba1707599565daa835d3b4c60f172768db9c638832159f0b4bc9a35ce745e4aa3)
(br 92
(k 6 7 0x859175daccc7063afe227b1ee3dd664458e15597b1c69bddf28521642c4fa166d8b888d54639ae8bc95f2a3)
(br 128
(k 6 8 0x63b0417ec7608a913b51ace0ee724a17f0930c9a186f71eebb28d664d4929c42a64a26abf1528f8488f619358ef3)
(k 7 10 0xa497e51acc45c5fbcc8aa4b1c91897b1de62fc31daf2f8b92345c5fa5ef32eaa42cdce63863a1dae22ec7166e727679a2ed75187394e6b98f4197859ceceb35c79d0d270d70fe4bc9ceba0a924d5fbe48b90b45e0e7989f0a383acc44d2f83b1c63875aec9db1e5e24ee731d463ac4798f275fbe64a89)))))
(br 78
(k 7 12 0x11e6bb9c519ee8925e7b946b929242d5657429947495cba428e6a42c5fc442ed4630d0b1722335449d21b4859ec85a8d729f09abcd176b88503bcbe76f35f88f0c161916d773aa423ca35f88549572f903fb9d1e33c73a0e35e267bb0d0a0d608f73b0cbb2f1cf1307f61bdd3222ed72ad4610f97c5c53c2dd2d1)
(br 70
(br 116
(k 6 10 0xd730c21e53a4ae457433c7b871bea8e766bc5d82950a661a7c4f90b1aef306f9db3c888fb1be77170de33d164ec7919e37a2cf78bb9d461af3b09f8bc4485933ac8a38bb9da6b3)
(br 146
(k 7 12 0x798d3a4accc72a423d0e799ae24dcef91522258e2921e6d739c4fc5df2711174f9ce8959a8c35caf9a7174f828d125cd758e5485cc5cf32868f9af5d7ccbc5258e548e747cd77cc4c7c93b7993b47e2e7383cd2b889f34b1ce799f313b69171ce8bcec88a46738a931de74b111a18c78f88b6bcbeba95)
(k 7 11 0x73a2e38c1c5d8e2f31466397645cc718ed7aec443cc6b35d16246d731df60bb3f9471731c7db5ebac14c4598978b8f7638f61ee8baec849317b8f6c779863db50ab909ac1dce79859bcd0a2eca31728b09dc5ce751acc5991661aa69a14647aa4738d78ba558301)))
(br 54
(br 166
(k 7 11 0x1945f8bf3dd1e28d6617ea3329fc3dc73a8d6639d8e712362cc73a3e1239d3261aa48d8a325e858b83dc8b63a154979863822e2e7f4fa8cf788ae47b9ce45ce78388daa469c1c4ed8e2a586f797b443ae2e17661bde6a0e77ba8c87a0e7b9cebb598f76893549c5993e61c44e74583799e5993f1139da6e9)
(k 7 12 0x839e671264759179dc453120e5243e52f1f79879a5f1f4c87b9461ee876392e7125e7b9323d89f35cf7519fc519ee97b4e22b90e77b819e51ced5269b9d0b83867a3c1de76a31268f9c43dd268f9ce9997b44889ce8b86b9671145c8bb9cfe35ccf45cf727ce70e761a5c3de2273aee6a2fc738e75fa8c9785845d671113b0f31759b9da6e9))
(k 7 11 0x2cc89404e904db0dd24f9664058f49029986f345e7621269a8cf71e68b986bf889ce45c8bd247b8c3798bf4bcf78bcec6b96647b9e02a90c791a2e22eb330d0a3dcc7177679d27b8ab978a934d3e3dd87179d897b1cd323683aa5ced1))))))))
(br 130
(br 78
(br 92
(br 119
(br 101
(k 7 12 0x25c81a1e75a7c1ec4f8f7117590f4bc95b3c4389f1ed2f23a7a2c43ceb21f4f9a895bad0f1d72347c87c76ba25eeb2033b16e438f76b10e5b84b9f53f4f90a644ba0e34e4623a876791d5b875c8cabced3e09f3ed6c47d9e21e4697a2cf73305553eeb33d3195899a1e9733e3a4c4cf8fc240f6870b27f91a0e13197913217b891a627f27e1e1fc9f2ddd6c3)
(k 7 12 0x23e8ed7455e633513e40cc32ecbe34cbb3dc842fc9f90bac1578ba5ceb5f897a2eeb678eb6184fa5d2324230c9f9abad3234c53d9f032130f2ae3b87d4bbacf7111864c8cf30ca72ee864b44c8c34287b3ae233d3e8c309b67986851269998c1c4c84da147b998972548fd2cab9adee44c1ee871d2ab2147c4854e4ccc6060ee819749a89390a643b8c332898c5eae3da14849558b92361c45d6b7))
(br 79
(br 91
(k 7 10 0xeb1d679236264c39d9d67f0fe3984bca7251aea73dc0c8193b1ed0b5192327f07135929354ccbc91c5dd6770aacee2225dd2554e97589ba3f11848359e5861ac27f3b819ec8fc6c51d3b4fe2e4bd3fc49074bcd79abae4a9314f30cfe1fc7941dd646ceb47e423ae06cb)
(k 6 8 0x47c75c1c88a3e45d1f3ae069918675b2c839ae49546206554c8eb06761c3d07659fc51887c2483a1ec36590321ecb4c90314998a728ec5dd30b))
(br 74
(k 7 11 0x79996bf1164b9d6cf07b24d9e32d7e28ccb1ae7b9a9fc1968b45d9e9b1175f825dd31767c2c8b8cb7b88ba8dae41c3ad2e26c938bba59ed323e7c89fc7c6b8774fe3ef90f93ae5f039288fc946ba3f0384858cec42cfe9311135d0b4ecfe6b26c83a3a859437ca8c4965e6b893214b274bae2eb7)
(br 69
(k 7 12 0x3da9c98903a79d628c998bafc49b5c65b3c4c996c318610f8ba8d4e21ccb67a6c3cc7b538a79d72f14717196c35f92f3cc818fe7b25e3d962cb679af350e95394f30ceb28c81a64a4a0675ba57e12e853a59f0b0f95189925e21e2ea310ecb7b8978938ba8dae3a59ed3)
(k 7 10 0xa72fc4d9a6871464b9d6931ae7b14f0b27e2130b2247b9884d5314c97f2f75adc7593147c7b42c1ee4aeb5b92565b3c539a65d90b22f074954619e9b798d34cceb146999d7130ba0f65b3ae4b3f5b84db3c67a3e30ccf42c1c5d9ee5f91b67892aee3ef30759dc45e63032e8759dc9322f03928591862c9fc30c0d0a1fc1bcfe85207258fadcc6f9)))))
(br 116
(br 91
(k 7 10 0x47c3b83bcfe3e9125e4cc4dcfe3f1d35c588d34884aa8cd3095559a6878e85b28d3608ec54899db4dae26c3b87724d1e9f1378aa4a244b127e5a2c33b8ea55d71707b0f64fa25221dc9b9887b6b91104ac453197c94978954fc5dd703)
(k 7 10 0xd73ac8b90f13f1775aac55a0e538cb47d9e47c49c3dae29cd78189512a672146b840a8d9eb18ba6c19e53a44818852630f40e2e9b1318bbad5645d0d3ad7f0b0eb678a713e2654f1319e42a6c4fa4a4d8cf27d2aeb13e67ac62e2548388b4963f0d23a17d1f27d2227d464fdd71713e2550327e4a13e911b44fbaca38bac5aed3))
(br 74
(br 107
(k 6 9 0xf31f31721e75843d03929ed629b24a4288ba142725f27e2ea355b4c8e8554750a2364eda70d9c94e47d1b8487740c46cfe519d63ae071d0eb7c8b0be4eb81c264ab7)
(br 117
(k 7 10 0x8ba8c8bc1ccb22e3be12b709f3bd9632d9e41d5632c67c6d7e45c77c256e8522e48895b3c84c3d072dc13e658f74f3e84fcae12ef9ec444f99e779a634c105de839ecfa27c5587d23c3eb2d3eef5d8cb12f54a3d7e27ca89a71d1de849ac0c6919dc5b48a3d6f25)
(br 132
(k 6 9 0xcb1f2b74e43bd565f8f93bc9b5ba147791f3de2b11091cd4a713654a5e1e3ccf95f8245f31f5b881adc5584dccd6e9711f5bbe5df25)
(k 7 11 0xa312e2ad9e19e5da1d164354ecb2c24e51729d0e47d0329d36b71a633ca74d899a1e4b99ecb779172969fac31f0cfb0c0c4ce3e7c9de8ba06870a38190353a6d6f250a98787d49469c5e0e20eab1253daedde11543aa4ef5f90d07b548a3699df251df11538a72b24e5258eccc4461a51a6c45e2247c8f17e3394e7792a456f13))))
(br 128
(br 107
(k 5 6 0xbf22e45cee45a6c21562d311d28e2e45cee46c4ed2392bad3eb7)
(br 97
(k 6 9 0xef3cc77a3c8396e11f072dddf2d16e4ca4c2dc75c1c262a73fc3d3e49483a1e7bcc4839ee6512e27c97838977b9f55220f0f20e5bbac1864216f2f8ebdddecb)
(k 7 10 0x34c1de2eb70f75b8b125ef71633365bbc698bf29c991765390f659f5525bc4c65a0e21ecb538518ef175b821e7b55c1c55b2cb716e4cd971d77a6c4f89f6588f176558659f5529f8389f42c65aa57e23c32afc4492597a7d6e09f5d9572509da7d762643dc95570711d4c8ab9dd1d92adc90a4a12f92a7d761f5620cb235bb2ddeeb)))
(br 134
(br 97
(k 6 9 0x3bcf323c479e65b86ba0e77c94fb2d11e4c91b23c9b5ba4c122b78ba0e4d43eaa4b77b917123071121ecab4ee0ef777c4446d6e77a0e0fe97aa44753197a66ef7b8970fa4fa9e1ecb)
(br 107
(k 5 8 0x1250a38b88f28e4a43d5653a6c1dd56478ab51b4c89a968d8a76992529e06b7)
(br 137
(k 6 11 0x47932659f57e26325264535967d87aa45397f0b34c5d94e13e3daed1e21e4b922ab09188aed32ef15740d32236abcbd03539462d31d4c66609a3bccca74d877099a2e453ba2522b7)
(k 7 11 0x7d3cccb1debb14633d2f43d96a720628d0353adc34cef5d94e1debf4c89b5187705dc7d033ba248f8ee1127747e0640dde4bccf53a1c8f8ef8194e9b5b8d313219e5953adc33e062c666ef055a5dde2ad9e5b90f53a6d971d))))
(br 68
(br 152
(k 7 14 0x32c44cc36590b51afc7c86987775c95de1d69f13675986ef4288b97e1ddde83bacc335d32798d3137030634d8f761bbd961aed351aac61851a9d361f307698c31ec9f41c9913ecb03e9ee0e1ed967777aec33c12d869f06355c7b75bbd0a30c6199eef6585fc5c4fc9497a3e35d3e44d7ea312245dd66bb3e061222adae4bdd71703d915222263c914550ef2990497a2e8f75c94eeb7)
(k 7 11 0x3e49f2acbf13ed309f1ed761f49155bbc47df2b717e459171770743c7f2dd3e11132d570f0699d91388aeddec3087a0e9f2fc9b11e1dcf66183d8d251d3b659f53eef5d91741c910d32d2ef428104ee43bbcf67d558479dd6eeb17e45c8b9f34355853c0cf94d8f91438b875d465e26c918fc0d6e0eb55c0d1f11f1d6775da3c27d76cb2668190375adddf1d))
(br 146
(br 84
(k 7 11 0xcb21e7b33c25cf95f84ba7c25eaeab2667b7788da3ccb10a3d91e3bd97336789714e7b0f642b3c29cf64b92b67b2e1f090bf2acbe4b8a73d89f25c779ee6632c40d967b1969787c4c5fa5a4290725e2213187a9c4fc1c8da0e87a5d96c319e3d843a157e33d1e3bc83a7c8390f4bb0c4fb3d96eb)
(k 7 11 0xab2ec43d9681a9c40d9e7cafc27e0e1973187b0c5fbac6189913ecb559fc23e2e1ee0633cd71e63daaca77ca6c6b8d732d5641d76d30975597e0eb3b92eab10944e22a73d91330d0312e75afd322c43d9861d6694faed1e41c81b3c21e972a697899a3bad3ebb19e879a621f1d4baad96ef))
(k 7 11 0x29c44e0675afc21e42bbd5625a3bbbd7653c1c7c8bf33c9954bcc9a8c39090b33e0621630e6b0f34c4bd7e7ba1e67c0ca7a120fef761bbd5640cef1a6425de9f5d867aac67a0e75a7c6793e7b14d879d613e97c3c4bd7f038992b61a6552cb))))))))
(br 142
(br 91
(br 72
(k 7 10 0x77c251721250da23adde225153ae2e770b0d0da245dd32d22ea38a79f84b912d125e9f9179cc968627ea727f2586c0c8b961688d105d2d8d12691742d64819a233e2f61a1809b599fb45177493f04d9fd756129652e065956917f5d9fca64b1f)
(br 81
(k 6 10 0x40c74c5c8d88a9f269b463e3ad1b4262e47d432bf2581b5c345121f2689fc771ec9240d1742881a2eb322f153cae48b9039792d19c4c9e42ec263e9b)
(br 99
(k 6 9 0x1d24ed669199eb1123456761d3155da649c917748ef4fc8bced0392bac4b89942849accf2b924a24a749e5a206759a2a85166749e5329b)
(k 7 11 0x10347cb308fa4e8a90b5c45d26eb206435ee8b8792657245dd640c9dc5c9dc7dae7f212928999f84fcb7258187f0fe36b5c8a966873ae2e8511740e5e22a998f8418ee492243a5a24c9e536264ef45dd6bb2069b9257789dc962e215393a48f9de47e07251338fa064f5df091d647c92ceed3171de8fb450e24aef47c514929d3338f99e134f26f23e32d9ed14d8819e422e378487937a157297))))
(br 101
(k 6 11 0xef33d36b919e0d1a8a129b879ee43cf777aac25cb910eb17784baac7c92eb97bb4c759362fcf75ca8c7794e3dd0e21e9b34c7c9d624b3b4bbbd3ebb)
(br 116
(k 7 10 0x2ac7f51b5c1fd46cf09729e1e46d0f47d9e47ca36b92d21e2e4ed1f63a6c4b94e28d9f0b12b969136389fc4c4fe763465b236b8b318eb118e4fc552d8b8cf1a22d946d72ec6b98eb9117679ae19e8b63ac63ed3)
(br 81
(k 6 9 0x40d6686c6c3ad9e206913ad7e1a2ab6bd0c8b867cdd177589723ebf3dd724944999f436b9fc858539be2e67a6c47d17679ee45d1f1a32f6b91722e6bc7d6647cf712f47d5649b5d72d3)
(k 7 11 0xef2ec14e9b3acd75587b45572d31de29e06166538b33da6c10f232469da4d66ef638c718f233ac6b90347d8eb3698972cca71fc5d8559771f27e2ecab3bceeba1d6b321e75aad0aef03adaeab18eb39d8b331e3ed347c9443d17598b317221c9f1365cc5c8bc2d66854b9761175996253b3c27d6227e1fe2e8559b5da71b)))))
(br 134
(br 107
(k 6 10 0x494348fe388aaa703f9ed6658b1c514fea31e643d565894e1ed8e51a6c25ea796a36b71170a796a8b231edd248c4b5d251c5d6623e2464a8bc1c2d92d47d22e922ea35584fe771712681a9d6ed3)
(k 7 10 0x29cbf31c28c91c3d4e63a6c4953f3e57e3cc996389fb1c9fafc92c3d4ea90b11dca728e2e63b4c34d562ad764c8bb31e22ef0491552e638f95185165ebb162c7099be4de974383bc95172062ecd33ba9d22b7))
(br 150
(br 107
(br 105
(k 7 11 0x24c11737ba50743853c9a84c8cf646ca34facc9292f45c7b7489f06f63c95091264fc5d0ab111347c42923177492325f25345178388fa0ed1044cbcbe4fc5d46ab22e3ae126890922ef923e91a2e8da7cfe4bc9f0f92eae48bc2546224b11dc539625b21217c6718c7f5383fa7e7b6893522b7)
(k 6 10 0xe9124850e9539b4928a9b1ca314743598459a2a3559c4424b95194e54c79be49f1e67b28d667f1563ccab2c52e1ed8e51a6c45cde0eb81a2e7cc243da9c33e0645e5e2865d7c835d2d1b4fb4546b7))
(br 117
(br 139
(k 6 9 0x8f166a30b14788aa7d67070aa488d32cadc8d837962b383946163372cc595bae45d88f5588f5b84f9de8959c946793e11269a7d6627c9b19e4fb4d561129f5b89b2dc126c72dd7267b4d62e9)
(k 7 12 0x4bc425470b172214cb1a6e9589253a556cf025e8625cab9f4f647aacb388996ef09b3be222cc89ac5d2c70d35889f5995613eb3928479deab18eb10c72ee0258a7cfb07097244ba2cc5cd0d0a4f622162c77488922683a5e3e52f29ae4749661df653e481cbe86919291349485cdc89859a873d85bbe12b7))
(br 137
(k 7 10 0x17669869ba54f1713f54afc28cbb0ab74b4e2e1f4e968c1c4bc97ba469a2a9fc7da21d33f818891229f1a70b12e69976b18badc5da2225d6e2aca7156d30f6bb83bbc3ccb79f854a3cf31a6e90915d8d14dade4616ef316ee98a86996e45e168f1a64dba4a8a1634d624f9f60ec7)
(br 132
(k 7 9 0x7996e88bdc27ef3638cb77c2c7c9971f11f518f71f2ef659152cd3d1df4307ca168648ec31f5bae48aa467ca1609b5bac31f659e6d112363891b1c177477c93f31e46b78f83dadc26acc54d562dcbb8fbe5df25)
(br 167
(k 7 10 0x7f0cb838cb67a6c3da0e1ac7d4452365bbc4cd1b11199934de47da2b713634497c5d6ea313641dde1a25b22291a2e8f934595bb1c7790745d2e21c7b6384b98e26cab83a142ccab26ba59e1f23e47a45c9a6f0d61572f8fb456ed3)
(k 6 9 0x1ee77c44e90cf6596e749742c5967d0fa91a3ed115b88c5c8385b9ac4f90777acc4fba62e494639255b8b3518a31a6c774c5cde3bc77aecd320ec73e9611466596f791f48396e77d0da33b))))))
(br 158
(br 107
(k 7 11 0x426226d1a284a147c9725387b222a309f3e8f384a15667f12e58833e4b0f133231461ed8f1f0a32166b1b59a6c4d4f923e27e36d151adc92892c1d260ab4be4b070ab27cb1929253465f131a3231662de5e4f90958c6d0a1255590958a1434556a317259a64495664fc9f68ade3ed3)
(br 117
(k 7 11 0x20e63c4433cef2de861de911a51e2ac932dd662e4ab122b72ccdf2510a498ab2fccf31c89a562acb1918a2aae5eef889968b18e24c4d53f1132e1e08585a4ab707ba38b723e260f647a7e571132ddf0918e0ab4fc1c6793f1b4291b0a93be4a8dc1e761665da7c2a65ebf25654b3d070853c8bb2ccce1ecb145947157130bb4fcae12ef8893524aef1deb91a6b117e12f1b67aa5967d)
(br 132
(k 7 10 0x1154fcf9152859f485acc27ef385b1c3ce56f712642c42e56ab4440e72b85b2d2e043bdcc70fe4da7ea71159c3c4ad962acb3888b71968783eaacb742a5cf92ce4aef18e4995634c5dbbd3e12f0b2169f8d84fb1c24d8e27ddeb3888859de36a7c77aac4faa7151764b9eef965827e2ad118e0b691174859352eef12213454a14f658a8e09a42a5e173f07b94685a18bb28ec292be56f1f)
(br 137
(k 7 11 0x31c88bbc5b98e41c4b98e5caddde6b1a657d0b18eb734cef48a3c24a8b2ddf2494b763848c95de25ca93bcc710e31c42a5cd35c84d48adda31f0c74d84b9770729c46d2f9f9f2bf20ec721e3e57ecb548162c742c9431d0b07445de25e8398e8518f1f32da67d)
(k 7 11 0x18e77a4a1debb1ded31078f966c74c8ef3dc5b98e8d8c722a91adda628def1f68cec32c7badca334cc7358851ee8dc45661a285264455a259a8c5bb1cd38fd3c18e993463e21442e0e25de631d6f1f9f82ed3265bbc3463eb77ba3632c41cb34c9a31f6997432cfe12ecb445de2373b0f731d3283c7c12f2377b2da67d)))))
(br 62
(br 174
(k 7 12 0x54c774bb2d1117e40c32d56972cdde19647ccb5d9ec88acc27e2265a5e1e2c49f23c9d93b8fa067b3cd8f250fe27707444cb7792f1ec65ac5a6b90f61fd3e2cc4f9fc9b6388faacb32c5a6d70a91528f92854c960e74858b1d260bf3bc9f92aec31d62e9818ef0779ec77a4556245662fc9f0f64fbbd761ed532517658ba62213ebb2a474ac596eb)
(k 7 15 0x27c7798e898c76b8cb75d4e4b510bb2cc6b8eb679deab2a8ab42814e7b3cd76598ef44cd71de83bad565516633c9719e77bad56852065d9d6cba9865a5cc7196bb166854f8bb1962ee0eab68840d3685a5c26d3ebb74ca46590742851522ef8883bd766998e7b0ef41da65db2c69a164a2ecc70c735e3e35ccf92b4dd2b1))
(k 7 11 0x2acb768a0274a1c8b916849322c4bb2dcd61163ba4509478a324c77c45668084facc6399e8bac4889078a8918baddd2eb0a1acc34501a1aace228c4f8f6b33f91b41c4bd569911758ba5a614e6888db452284a8c83909264d18fb4d6ed7)))))))
(br 134
(br 74
(br 107
(br 91
(br 105
(k 6 12 0x3e4a5a36e70ee499ce1d63e3da3647d572323e40d824b5f222a59cedce6f0e78da9c49d2f7cbec4bdf64bd3f1bc24469a7c6e5a8f8911d27f13e3fc8c34a4a1bc9f7486f97c567717)
(br 81
(k 7 10 0x22aab0bf2d8d619c7755ccc48a2256d1534c6c33eea8d8b3206cf3068a2cc8fa06cf22273c6ca0b063a9929673a9c8ba5e4544fc1c8bbe4f23e51d4e9118d897a2f4522f1d60bec8f855c7df24cd1b7993346e2e47d2746dcf09)
(k 7 12 0x919ce9b1ec598994194ea929645c999d84ea4df6060ace765b11160bec8490922f1d4e8f327e91a228ececfb609ae6645d1f05fc758248c4484a4a54b9e367f12524d9e2765b6090733c36aae2fe66c18893b46c9da75cf03)))
(br 84
(br 121
(k 7 13 0x34855a2cba9d03eafc2da3d8eb126629e469dc544b95618c3e8fc1f926f9126a795ce73f84458efb22c4b9ee25e7eab4787c92d609f473a657e1367f13655a5c3fa644e9418aa2e3e2469b0fb1b3ec8b67dec0ef57518bf7b83bafc358b625a3d8e2ac398b63f29c8b4b8e724c73a641ae967ba34ff5f15649860a7473c04fa30460c551619e97a4ce7538aca124d4053335)
(br 136
(k 6 10 0xfb2644c8f941c34b3d467507d5599e8d89948c9339c7baac1f469998698db3ef64cc8fd16bf3d0f73e84d9f582b1)
(k 7 11 0x18f254999e2c44b9a72555a3c31cee5384d9f4a7678fb21e1cd9ea749b041fcc78f8731fca094597b1d26991564bd4623ecf19e936084d99e49471559f434d2749bee0ef913243c49b1d1e4554631c8a99ea319e9910f34d0e51526c1978c7156d3838349632d8dc5c4c8a3266362660ee7)))
(br 105
(k 7 11 0x47676930fe2fc5c8b9034388ecbc97c5d26a724612e9fa0ee71264f94f2324683c5dd23e4475272f23f2306f4d8c725f4549c5d82b10f99d9071831f918c128c1bcd29dba62e0df07116538a38bba5ceb30f922b175190925f250e247c8c48947178393b44d1f0792446725e3e53c8c4bc679982fcfc8f99d2251c5dd2ab)
(br 77
(k 7 11 0x3cc67ba439ccf749e697091ba44cd1137c1c9fbcd2eab12339dd227a45cfde61332345d8e21ee733d46b30fe47d260939e9f49991a2e46de62644cbcccf519171124749b1140c63a1e935380df338b888ccd9e731e667a5c9199e8bc3d62c1)
(br 147
(k 7 11 0x117236e713245a36cf04ee3afb499531c48d3ee2e24c711168d67b04154f6818cf45c4598c33cf67d95526a70735392646c539ed2e31c9746ac49d93b608849ec99918a38b88d678a373acc2a638a470711e2a8e3114b884a3d46ab)
(br 154
(k 7 12 0x849b43da35622464ac8b73ba4212739b4e21fc92f35983de226d107222f7369c556970e923d622233b1d32307f74a0f1707b3f93f46bcd66c710922dce55845b9d1a3e445a36cf22eb33fa8c45d8e4b887a2ebf25cc60c63fc448b846cfc637996c8b91f43cce235161e70922d173fa4d660f647d0f45d267f13247a35460c71722e8dc450325691a2e878c640cc72570f2aa4d4ec1)
(k 6 9 0x14e7b23c479cc9708b749e644491a2ee922f0712e458fe4acdef3638993dc679ce8b0a779cb445c5d46b318e4b881cec4cc8d1707d3f92e4ad1f45bcd663cccf11545a4c49c5d46c1)))))))
(br 132
(br 115
(br 146
(k 7 11 0x23ea32261f35f3ce9624683d85719da448784f8e64d90ef916e799325fa5aec79a7608779932bb276a3a5acc47d271773b5985b9469d7c8b78aafc1cd7634d164b90f4e9231de4d9a61e65d1456ef9123a18632de8e9ddc522b1)
(br 76
(k 5 8 0x5496e598bb8382eca39dc6e2b1f22b270b76388ad0416e5f1fde6a1d157723)
(br 56
(k 6 9 0x871158fced9610f3526a9dc5443a773d839155143fcb43fa1f3579aec8f93b8a92d0bba5c8de6b327648d2d504ea1ac75122bb28c3ab1d36b7)
(k 7 10 0x5dc1c4d94512263cb552f311f3a9a64691f4da8c5d91f5198e2467548adc34cbb8388d26c5dcd5e62c491aed962349b519274ec3a94e9b5b88f8cb91aec47e7a48de6b30a74dadec24920e31de665863bcc46cd37c89b34e46cb5893b2461fcb0a4676cb0a926c7f91bcd7626c5fbe479a371541d4622b3b20e1ec7591d843a8c728cf6244a337a6d6e5d))))
(br 121
(br 101
(k 5 6 0x5496f3f1765b9fc4fe2626aa995bdc44c4ba6e470f)
(k 7 12 0x3d8d2a92c4b70c7918bb2dcc792c1c13554afe56f71522dd62176b71525ba2a46962c71622edf2bf8b82acb74f67e970b716e46a3cb64f4773faec3f91ea30a92deb29e962c78384baecab0f68a93b7cafc388fe2cd1a21d6e5b0e246863a3cbf548ab4ed6e697bcb42fe3651a0e1472d1561fd7f2b7b853c8d250bf4e983358788d162549cc8722a9f8a92c53f83ced8e93))
(br 139
(br 143
(k 5 10 0xb1a28a09c62a3e672b71621ee63cac5b96c8b0f7a1aed0e22ab74db042ed3a58a2b07)
(k 7 12 0x38c1c63a644dadca308da28b19a858cd63623536c10bf479462449aa832311a23637155b8b128cbb1462ae6358afcb708a9628f638b728d7e9360877ce51513e55cc758cd60f3b1462c41ce2a2dd3a0a34991a589cc5f96e2c656872d857234b14dd5d820eebb28c9d04693ebb2acb72e98213f59504e3152c60f2d))
(br 145
(k 7 12 0x236136936091349c558f64b93e9b65c3c898588e644d369308d34d628760b1c07f8dcd52d93825cc743936a089ba2d5c22a4dd14b0a457669965133152c58f430872ecd3a5891136c789c963eb7087598634ec63a6c5d92e875b8bb10f4baac699764b9364b5254889b63adcea2dc4b56e5d10ec116e4fc953a18e4b9833503992f579ac956307)
(br 124
(k 7 11 0xa72fca31de9f1522a4c128e4e236b32ec5f966c10878db2dde14643b041de69a1d62cb7b843952b113e1fd26b310ebb83cec5184b91e51ce425c913a9c428e77251365494638c7e0e14669c1c34e721de9121ce2f765aac4e63e23f534d831c7c89b2c4ce3e659469baf834c7ccb26d5649ca5a8f0724c4ce0ecb04e983537b863197533f91b54d2e5dc7d0eb7)
(k 6 8 0xb30bf398a743b048f9969f0cb2ee7e3dc34d62c76084bbbc30526c759cec4b94629cf71369765aac8d8489df3b2771f5995f13d4cc7c819411ee3e876082da74bb27655a5cc7196558719da467eb7))))))
(br 137
(br 62
(br 96
(k 6 10 0x17e4789731d1a25cbf3d8bf31c7743aa4698872edde42c8b9163d90eef282a95f891a1cf324d8eb110f4da163bc77c2cf30d358c5e5a216bf1e70f65a0645c85afc2cbbe22a7)
(k 7 10 0xcb45cf3236749971d17e7b94e29e16152bf799ec8890f6584e96c77a2d5614ee932da629d762c4993a4f363c8c77879afc739ee46d7ecb54873b2da6f90f648d173cd7632cf3548e907b4ec44445ee87b2c152f70552cbbe2222ed342dd34f4055697))
(br 77
(k 7 13 0xcb12eab206206938f39fc849fa369110347e3a88a2f334b84ebe546b71de7398e8b0e78a9523bd150f2b76389f02f98e7991add76146c718e4451d514ce51add829911142d23938938b79fa67490e94b8b79f8b73ce4660cb460863c8cc12a92f118b89f7388eb045d9826395469a662dd2239d46811cf1b97897bccafc745d9824bc8e1e2745da6481976b714588b05dea7)
(br 72
(k 7 12 0xab0f95f98ea91ced31762229755bbc47d2e2edde19c9dbbadc3bc65b4d6234c88bbd56216d31ec69a06ab32d6e6f14617eef196d3588bf21ce71cef3548f3444bf222ef55a2c77976445565484bb4c69aadd20eaa9798d32a546069c7d56695bc5c919ce42ca910b2ad2e31e46ef8888b9ced374825d5269c5d461d463c2de622e8da8c69a06ab1173bceebb5b8938a987c8c8dc548dbe455a5d96a7)
(k 7 10 0x1deab1e6a9153889e62ee2e266ab32cdeb70c746d52264a70f72ec978fadde71516e5492e132a92dd8e21ea7132b75d855c9ca93bd1631cb711653ba4cb69c8c4b97669893a36bf22ca754899a74d32ec8da2265a5d6ef908d18eef18e77b4d6222e3e4babf0934cb1d521ac7b0ce639035da656e50488997454754ec1))))
(br 142
(br 77
(br 83
(k 6 9 0x3044fd325b983032068d8305125523667a764e49d1b77c4412f1b6784baac4c9572312e4eb3e1ecb22e237234c96ee7)
(k 7 11 0x12731e2265b3c3bd961a687a746090f65a2c7491160a5d9eb11a607d8fba443d3acb4baac4b8ef33e4e47e2e28c3d90e49b04678551e63e77a658e116e90de67a3ea373acc32c994fa2e22c23e6728d43599129973aec24d039799e39c9fc0c16e06c123e938918d89fa3f4181a2e3bc4f5821353b1f23f1799a5c8b99ea33786727e4491f60aec608c13cb1c5999e47d4160a8d32b7))
(br 67
(br 96
(k 6 9 0x34c43d7e678c7468c733da6b120631c8b1fd26b32361fcf78892f0c6cf34e0649c69bdd96a711b4993314f1b888f731c6396c7b52cbb8f88d8b66f2642da9e06b7)
(k 7 10 0x33c32d9e3a52e46849646cb69ac4749963a477b2d2e32da6ab0cb39e4623c53b2df239d0f23e73a2ef9a1848dd2e769aec1558e34d1e8d858a2d1b0fa49bde224449308d6390f5d91649c93935a6e774acc3edee47cf95d90314f559964ee2ef746d2e14e9125c99a76f74bd1733da60fb46e224ce3ef9296539f7231968d8aaa8f037db3d3ab7))
(br 85
(k 6 10 0x45cef3dc699ee34cf7ada469fadc51869a5dd20df3f2aa8bbdc4fd3a45c9ad35bc7c24b3f5bc0c47d6e40dde29cef7b8bf0deb73bc5ba9e4f110bf939ee5b8929352e34c9749d4ecb)
(k 7 11 0x34d96b10f731cf64f9ceb31960a774b9d662367dddd4f49c539f7592064bd0d6e630e71de9f5d865bbcd35884bbbcc714674b9d6656d230b12767e6f16691bed6f3b0b37486f518f74fd6e3a4a32167c8bb9fade3e28dcf17))))
(br 77
(br 83
(k 7 12 0xab33cb724c7792f8dcb45b9d2608a93052616d799690f21f7965c8c1f491183455565e182c79f85ba0e60d25f6a7851b2d9f0b18e515822dcc1a48a2b04b70de42eaa268d2a396c5c8d9394b8fa488c71f44b9de91968f933d23112c119e973be8a265254cc45d82892a90b0fe7b0b2289f455a44519a53b11)
(k 7 12 0xc728acf1de264659f59e1ec3d9827d0fa4fc88b068a77901454aa9963aa448c8bb05de25dce48ce7658a910f3ea7460a5ca298248d968b67ac485a2e45d0b639112644cc8d17778e926434a8d9e09aa24b1a7ba422dd24c9472573acc32da6679212228593d274fb0732d2eab1039784893381a746093a1e4c126a8ba750245e36a322223f3b3e49693b1192848cb448c462e973782ab1c3c9cea2a8d32b7))
(br 139
(k 7 10 0x2c458acc34aac5f8b159b9c5f84ba46b153831ac56655c4425da612f5342c69ac44392e47b9d66e9097558bf1bdcea3115859f25890b05b8da9c8a97e2751e9fcecd21f2a310b9fb4cee2ac58c6e22b7)
(k 7 12 0xb317e3ed66f90a3222a95f863aa4a743cbc1113db1ccb589073a5115982da3ccb53c8c18e23d67077d8752226353c2c598d32cdd2518659a6b1063888518f64d11eb19dace4ae7029cec32d2e32d3b83c44a5a36f992816e462ce231b42c85a46cb53869be42b3074e6173b40df6b71078590707dcecd28fce441e3e97847bbe77257c853c8d961f4a3aca9986f2fcef92d0c5b8714ba9e22ab)))))))
(br 138
(br 97
(k 7 10 0x3044cd3eb71ae5ba6c8f16e225e61e65b96c79a0e97cce4a25f3360cb460936136655ba4c5d95226ca70f62eaa5e646d1e17ea94c83f922650fe534993691b17f2731a256ee724e29e1e07f5fc9e1625ef70a754c3de625e3faa5cecb)
(br 107
(k 7 10 0x739fc9290e0a68779aa45188fa6de645d0f22ed374aac43926538cf11a1dd36f323e9d8d34392646c5d46c11364087f28cee14ea9276499ce9f0de0d6699473b7d9dcca244e713e8b9ce34ca33b9741f6a33bb051227c799bca7276978ee4fc5dd2b7)
(br 77
(k 6 9 0x32e1ef310f51c5c53cbc519d2e708fa5d0f798cf29cd165897c3dd2ab216519134c61e21ce911749d16a3679174b44bd0ecb53b04093b9e4251a2493ba50225ebb04d37a8ceeb7)
(k 7 10 0x42ce714eab08929e36409252642aba4eeb70ab93897a64c114ef3549a63ccf91472f5b92742c5f91e1a4e71dd1232c8db9d4eb748c4c246798878baec3b9ceb74782a4b77bbcc5bb9d96043c9e46cb16ee7538c146c9f22ef3087608937983fb04b2f924e5b851cec438b31b3fb9d7f09))))
(br 146
(br 142
(br 81
(k 6 9 0x33cd739c7391f39daed30e75393e4bd1f52c73c9ceeb71ae8b90347d6e7388b67a6c2dd22234d32ddae450f96b9765f821df23d9dd6e2dd9e65)
(br 135
(k 6 9 0xab19e5d86317e7f3bc35dd29b55c7c5d893cbccf5f843afca735c97a6d830311e4bce95db9c4f92f7389f588e9186bf538b1678633bcbb9862fe4e7f14e3a52e3ba6d56cb)
(br 63
(k 6 8 0x7399660a1ce9077c9e5e74aac3291f448c321e5e0ef1f45dd2b71ce659034cc4498265c9d561023b93443986891956ebf)
(k 7 12 0x1dec31debf0cb9387b32da6ab1de73aec4fd4b9797e24e8174adc2adde1332f3a5ce1ce8f32ce95397e34c939ec8d903989f26511b2ed0331a256e91065ac5de29c58956e9678d31d2ab19e4f9571f40dae15633cab31c9cef5f9271131f44c19769408ee4c95667cbc3bba4678734486b4bafd6f33))))
(br 132
(k 7 12 0x21e5199448946830cf28cca9b19e6b8e7659f45b8a39a828d6e32ce79ac1de623ccb0ee32d3f0710e30e1ea713654a6ad709b5db9c998a73fade4635cc109f3bd768f136b711f6b9ce5ba8df34b27625c73b3de60cf609e651995f2bf13f39d0f798e72dc32c65d355229d314dc3e4625ca30bf939de931465bc7c51b9df313)
(br 107
(br 62
(k 5 7 0xab1fc1dc675583a9dd629b09f5883dba556d30874793247de6a9)
(br 72
(k 4 6 0x589569b0d17cc9cd30654f84d994eeb7)
(k 7 10 0x1212c4bf28cbc93b40ce7809943b8cf8b899a7e77798b72c5cee907755b445485b914ee22c9f1a65b8aa2acb73a9ddd239c438b7898e774946a716e3aa3cb2136b1152bf29c40e6623cb62fc9f1f6773fadc22de67c9cea307f5f8f30f6e780db4ca691522dcee28c51aac3f93b698a34dadc9094648d1789a06a72c869adca316f570bf3f9a62dc9f51ced033281dd324b5e651aada331)))
(br 97
(k 7 11 0x24eef2669391e4dadc5bafc77a0e8b8c13e64e3045fbccb72dcb45897e1fc9b2fd6e930ef90a9699889add071f2bf242488ab1834b3fbbe4f1120e09b4b89b53c4c5392ef387883982ef93b2c5fa26938779f4779a64249cfe44cbb11e3eac61e46c58c3c7796ebb0224c6f95bc9d22e7)
(br 137
(br 72
(k 5 7 0x73a6c5fc9c73b4c47bbc3d9231764dbe4ca34cef0d328cd29f176a69dd12b7)
(k 7 13 0x304879e68b9cf4d21f231826513b77a3e799ce1ecc1998a72fcb63ce1e550ef5593328d6e2dd1e6597e1f2609643da245b9de65539a48b8a73ce1e43d173e5df311de5b9ce328ab24679a2e73a9cb72a8b128c77aacb70b2448ea3bccaa73492319679a2ea73bc979deb798a6c538f95f8e7698bb2adde29ca91f32734cef3a840d1132e4ebf09b658a725de70f12681a22ef39e9a7d))
(k 7 9 0x1073bc7c9deb748479a1e67a2ea30bb77855c3ca3678a340c7999ecb5392155ccb28d035bcbc9794e749464bd1739c3490f3eb3d620fb11162c11decb55828d4e691f3315b8b741cef0b744c5c5bb9c5f89b18c895bbe52327))))))
(br 154
(br 107
(k 7 11 0x1630717e7ba361de66f309b3b9ce68a8c5390e478ee44adc5891b4788db9cab2fde6424ab2fd4612746e12e740d6f4d0d31fdee589e64794629c895bce45596e2adee2dd0e0fe8312681c057e2fc818eeb751a64225462256e206a35394f1fd0f16e53cbc53bdc1f50e46d6ebf2a8918a38b9dc28d071f40ccac1)
(br 97
(br 135
(k 4 6 0x29cf647b9c839ce23aa77b8e7588ab3cd7ecb)
(br 153
(k 5 7 0x2dddf391dec11832d12f8389f13ea77b8975fc447792f8385fc441652e60c75eecb)
(k 7 10 0xef05bc6d27979de870cb5596e3bd4ef71114c96e25d96bf12797897c6c7794e65c9d0e16ee72362ae4ecb5f84bd4e93c445bb9c4765e8d8bf93b2dee08f93a1cb116e658cb53bdc46d6e49d96bfbd9b422e73c6c5b8cb53c9d0e14e8b8f973c6c5b9961b4894cc9d7e32c0ab1d65a6449df224e8da96a71565bd6d131114e1f46565b05ee7f)))
(br 77
(k 7 11 0x20e1fe227b14e43ccf68b2c7388b9bc8747897a1d96bb0919270ef1d97a9c21e81cc4878ff27539950ec10de206875383791153c742cc2666b70fa3061223ccb109839822468765bbc8ea12b7111304ca65b3e6623cc123a39ccf84b2e1eb1262888b741c7b30445d833110e67a2ccaa3)
(br 132
(k 7 11 0x39d0ea72362fdce8f1765388db9d7ef3176538fea311e53adc1627d21dce93893a1e46cb17e3cccb3e9a33912619ebf818cf27c839acf72fc731765ba1d969907f24d7e28c5b9e6bf22903404ef29ccb4382ed0ebf40ccb3287ba9c439627bb2c4194e778ab33cf365afcfac1)
(k 6 10 0xbf176990cf539a233e66cb1765f899a1f031ee0b23bcbccf99b2d4ec117e3ed3344893a5f0320688ccd4eb70cb5f92f5d8a73e53926628cee196cf81a656e65)))))
(br 58
(br 170
(k 7 12 0x29cb744d0911e39d9639da2c31d25bb5c6b9de26cd77991346d2b22661cbd27738b73cc5d96ee79f9ec5b86596e16ee774a6e263cd1739d863cdae2dc5bb9c45d365b8f73fbce120bf85b2c54a163fbcc2eca92ae27113ea5c538a726e160ef58c5c96a3ee78486924c77a5ecb12f5da36e7618699525b97c93a0daf0711642d4e2dca33a62e2c4fa688419de3cd96b184873c9c74addaecf)
(br 116
(k 5 9 0x73b4cb704b99e595391668a6c539a2344f683a444d853aace76996ed7)
(k 7 14 0x5da3c85a8c478ef4d94eb71061375f2dd0b8994ef332c425ce29cafc4de621261c8d974d0d73b8f32dca373909262c3659745382dceef339dae21229cbf98b2c90b9d8648a6414e6924627110bb478bb29de651844d4e773bd6e30d09658c31e6bf0eeb721249c54c8d86cb2e9090b73ba0e914c853a4448c4e22651565d94e20cbb29e0e1aeab2eca77990912f53c4c55c9c8784dc3e4685cc596d1)))
(br 142
(k 7 10 0x3bc779aeb12fc39da64bddebb25e938cb99adc5f9764bd5b2669f5ba242ee9a2fd2f2ed3213e61877ac4f74d1765fa65967486198c8fc5c48a656f3f09b659d21fd4624f113a499b2ca3588cb29cd726c818cb999dc9993681bbd6ecf)
(br 166
(k 7 16 0x19e9b13e5f9de1de97a1c915bc4d0935c0875396e5f8f72fef66d2445b9fe4e99b0c99877a6e4e3048f1220cf398b68f26e663fadca31624f8c15f8c15d89f5193349d6e779d84dadca34984d89b5888f1fcbf61c9e23170a32ec8b4d8a72fccf424c335d5230d6ef31866b9031fc89a36d7908d730e561a6d71a71397816d1e65ac4a32de4ee7)
(k 7 12 0x6596e79cfc61c1ccf2126b986990b122eb76bba479b043062646c488ff2761c4446e7630e16485e620e91978b744dd249d821872788d941ce35de67b9f89b1dec311f348b72a5e6d709b282bf8bc25821e68bc2427d62548f345d6ed7266c38388b242d74259e5d))))))))
(br 104
(k 7 11 0x991074f9176ba14e71ae9b1cecb099738871ce7bd347ba6596a71d27ba0e23c9f1528726e3e45ca341ce93b84761f2365aec29e5e45ccf35d4642e0e12f27dd71721f1d02aa92cf75c2dd241c42d2229c976189b8ec3c20e4e2628ec3d36cf65aac1ec9327c8bc954608751bdcc308745d4661b5c4aa5e83b3d0a33c7b99f3b19e930fe97c7d3227c85b3d96b9)
(br 92
(br 124
(k 7 10 0x1f6438fb4ab3c6b834a548725c318fb4ac6d9e851865389711f31a1c4ba559e5f88d6bbcc4f897b4dee5f897b4daea311753461cf50a0f78f91fa4a7a4d0d67d84ba547d9fe3e6388897a2e8fa7c27cd625d2b3f0a357e3f1317e358eb49df625c7f8f98e4ab7)
(br 79
(k 7 10 0xe947487c4474c5c29e2e0c717299114c9968d087a0ecb4c865c3d0722e4cc7c28edafb88cd4918fb47e2223e991f68fc466a28cf712e2fd461d31f7b9ac889271b126fb1f684bae2eb70b741e7632d9e27aaac4441d46cb4c93b12f2b0ee49c5dd30b)
(br 74
(k 7 11 0x42c7dadc3ed6e870f7378bf2ba31addf73b04bc2d7e6b87b9bcfb5bbcc1d71142cde458932ddf63a43f9365bc46ba09b87a17114bb3c474f37b9ae4bcf342d7e34d0b25c4b8fb49a1453d2e7b21e85b2d9f2b047526cf74854d2f47526cf0c6bf4282157e6f0d73dcfe935191d1a49a90b3defa8ed0c26e3e3dceb359f7112424868297c9428ceb34a5e24e164b51f8eba56f17)
(k 7 10 0x7bc4410ee987c8c6b92734def2f12f5fc2c6594e7b9aef310b7491f798d33ad4f49c50d4f34a5e221370f65b3c19f2121cf70c685a36bf428f70c388afd3225a88a9c46a3a9794987a16cf25e85afdd21bc34dae22297b4dee870d37ba4d4717))))
(br 74
(br 132
(k 6 9 0x1351e64d5ce8593b0fe51bcc5196f577cb0416e2cde5f247e571120e0d3175b8ab26a8badd0a47435e6a8bb9d83010d791a5635cb72fc9d85b936e7afaa6b4cf5f325)
(br 142
(k 6 8 0x1f6b7304538fe4d96f112361f73b1ae4d90b175b983012766796e44cfb21f4355835da6ab95828da64da86ab169aa936968f78fade2ee9)
(br 107
(k 6 9 0x1ce7f2a44387f43d2613d3f88d96da6e7538f912640c5d46c120e24aa926de60a38bb4dd2ab1e69a94e0eb9093f237d8fb1f749123257c90149480cbc519269f3e62eb7)
(k 7 10 0x22ea719e53aac4b91f0d2e929cfb2d8fb1d27dc5d46b7125444cb55853ba52521691bec3ed1b92be4929d3175ba44549a65b85bbce42266c12dd257c8e939c90946b722ca74d823ef95bc9442d6ee948c4c4f8929d2971d2cf13f075589f3e50b5f833c6b23df32522224b277cbed6e13f0749485ba4bb24a1369174ade2eeb))))
(br 116
(k 7 10 0xe742ca70e74daec698bf29e16ab0fb5b853b4d0e2acb7898bf25eb7758b76ba7c4d8e7205ae26cd753822ca393a169135d7e20ca71a68713eeb35c428ba9b5588fc749da3ed73ac4b946525d69b1ae75a7d6f17)
(br 128
(br 139
(k 7 9 0x2dcc149cc316e5189f42982d709f5f897add362fd875708f4388f61897add3625e224d390adc3f93ea36b8b71824756e8709f51b5cc35fcec5d9822ecbf84936174538a95fa64c123d860bf45b0460a8daee7)
(k 7 12 0x979e661b2c5db9c30d967b8eb5b875addae4bc46d2f9dadccb8e883c244cc51ced6ed773a7c32e1e7b90f3deda14eb73045b86960db5ae2aef7848978fe0692d93f96aed1f0707f8483fb2d86f72fc9797e7b861cee420bb413ec8b9fb5de611f1330c45b5c7b97e6b8cb17e7ba3c9997ed79ac25cea9))
(k 7 12 0x1d66b9a479956914744888f43d2f2fc5fa2d862ddd7171072ecbf22eb77585b9a48532d866ba7c47946559173dce75d97e30ceb35c44cf7619ae759a430cd2738eb3ba451d5bbe4858cb4b5e60cb97a0f0b4f86b97ea32dc5b97f2523e991ee35d7e35d46c12145d8eb35d5661a2c5b932928991af07494ee2dcd716ec342a7e2f31)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [100, 120] [102, 114] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3) h3 h15
