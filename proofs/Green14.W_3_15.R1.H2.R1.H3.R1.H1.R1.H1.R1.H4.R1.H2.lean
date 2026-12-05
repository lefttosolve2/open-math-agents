import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H4.R1.H2`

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

def rootR109 : Nat := 0x103000000000000000000000000000
def rootB109 : Nat := 0x2000000000000000000000000000104104000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val ∈ ([116] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val = 217 ∨ x.val ∈ ([86, 98, 92, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 94
(br 77
(br 135
(br 90
(k 9 14 0x1132268d075a1c759dd567892386bbc989091c4fe3383c64e84a626759b9c84889d5c89cbc25a7f89bcd822633321298cacce224788ce24a5143612850449a61a2266921285558694eb056697034904b1339313892d4441f622eb0abc0e4b3194848e132113a48e1275ac61a415e22b619e633310e26333339c44392e5ccce837fafc1c47b9c898b8c4e58298db4ef308e6252eb1c73111259a627321a304897f88975a63391d6f13384c4c13ac7b2f16638d33989d66714794a1a789ecee54d131fee32423dacd313c5ce0cf21444aa9ce434f13dd347889299dc731071a1a7399d123c4890e29d3dacc979fe1f6523fc96bcdc6c1938a99e699a347fa1a891e67d0ff4351a448f33eb043e89d9289d899ed2eaf11344a224b481c958248511388ef22240e6271b78830e28d2128295b47c30a3e75a135392a255644d11072c0cfa610694e8fac120e4bd0b75a6240c733e9c6521ed233ac81a0f210d225e6944913468fac18684693a38d6d1f2831324675c35e2b7)
(br 146
(k 9 18 0x2464bac42dd3a57d04ad8974e68ec104e90a41296822fc972de5e3bcd2eb12fb28fd3ceb63ce3e0b730bce8e19c33a5c4eade47310af1fe9639c44adce61cf5b089204ca4bce73a963474b84bcbce742c24429522fce623e5fadd161bcbf166e757884acc42eae97b042186f29e394e67d2b884a3a65121899f4c27b04f0da6095cfa53d1345877cccde40c1f6fb5b4bcc2b74b8e7073a3a5c3f57e4cd0b4bc74328599cc85738f31667522442ccab14bc251e1279691f33e82829a496a0b0947414ce683040962573a8da414950a445904d230484beced2a2a08c184a3a6f2ca5c204692986793a3abf226758c13ac588ed60c9eb23ad011d6c15284bb040dd2eb1848b18e9953a25c7395e4b96e7316e21cb69de61a3926eb16e4b8c1829de504c17ec74578e72dce6428a7d1d2f0955d4c56d2333e0a4e461a09032b2975889caac5ba0c117593286534882d64c23ea5d821eca5226972cc610977eac4c18e8fb0c2fd17e5bc0c819fa266918e6ef0c24cbf46e651f6132bf81d566216f0315e5fa8e1852e4ad113056f0575ca46095e678735b9ce163591f52e33ca8a72c18285786960c164e183290691f6a22049d1f56f05758bf1629739c4badc0b3a5c06b256e9b2f8489720ac18ec34938de22556274ab10144966194fd98abdcee322297a82282889ec2648976a06b74bc32a0a97b06b24152f39cfa39d2f0db410a225ecf48e82195414bd83591f6829ce7d8987da07112476522671a463049d81d0448d035fcbc719fa81b9e62222919ec82a235339c44d2e5fcbe122049d13ac103d915122a4c20a74738c1950e4ed6d0256cadaa49d9889d60bf63ac7)
(br 114
(k 8 16 0x132988e331c3d88d39d6c7f2ae826108599612b111d4a4fac118e22cff31d7e21cc7558919e7094b8851d44291a61063957414c4c26096265a4846b1c37b8c99a12235f6abb697c90a52989512a73d525294743fd2957becde27719073579f48ca9e53e931d1035b911719fe63cc51a25a253039890341e762de9e8b24e94a067e89398f317fccc4c652fb5f9c416f4b98879c7d079d8b731d32083c752e17f1d4e8b739d4c9597e2656f292ace320ec7a0897274ff2ac4ad1f5bb1e1231df68311e0e6832359e0e626273a39dc8290594c9d5e05344982ab638609622152930d24416133f1297dd1d2f132228587ec8e8233cbf12384a5c48d2b4b5d684adea651c97212b7559c62830944505638b2d5447a344158f2b1f63291b210cfae8c73992e54cb5ff01)
(br 130
(k 9 17 0xa09bc8b075aae52851e68992715f1fa99c619c89a5c398891c47a33abc304af2f8e2898af2de026199844b044498439e4e7176951305010c1458c17695c5793d25313998c144dda7b1da78a02e712b7592b4b62615f133c64f4120d644a8af409522053a226cf08d55b045b8b712b27579be663ac40adc67aa51620ec71d641d8eb712975abc57acd3215e41e5220d8e3061b27057d4ce79485799f53a0c4dda550c760889a5cde25ceb1332759886c9c93a171f09f9d7514c927999c4506569523e42e57012a23ae524ce7249c4b8bc264ca49eaa1e2b3b68f68313579a412741a26c17682044141ca516a50571ece79e91349e821fe5a52894a2c89b1d6e25c33d1a4bc049f9d667579f415e6f998f31c51320d162bc4fe263ce9e8b11619cb7388c713a9789ccde225c868339bcab38a27336088129e3998420652788a5225c65f0c73ce3e54e0e71a0c22c6f10e61b69fa0971ceda811865223dc622c7d11f9f916872cc9d78c4e831d18288a3a938c70e74a907538f84aabc5052aa4a5c93bfc9392e56d2339b1e5654c9587393d062709)
(k 9 15 0x889024053a54a2c39a4e54a64ac96544662fb15e4e959204552751622caf4cc349c8af306824b6b227485aa449a64a7a667dd646095231cf124d3210ec738d1244c1ed52834ed0662fd292778ad9deaf0c12c6b29d939291832d89bb43395b38d13579134e87112f133be6620489078a74e24091344adc78aa5171d0ce4e9e23c5161fe77cc425e2677bc66612f4bc1d198480c28d466761cc5bd2c2fa2680a5e5f0907340d3a45884ac52e78cce1a4a45491644d1d4bcccfb0b18cc25fa22d39202308e72dd02589cc808c22dd0210d84d6c84c4d6297079cc66625ccf7daa65a262274678ea5c31e62808978991324698a5b01a7a2c49cc7398b14b9114bd5212f2d13a4589d4ba17317ebec939524081ece29d88bb6aa750ab8491908ca052e3292b48d5709b28ff5542ae83097e8ed12e469ce26691a5ceb1dec1b2c247694748c4bcbc9da7ae784ace1a182972ac7d19e8b1dea98ef868833bd57098ea1439d5e22ede9c89d1fcc7276aaabe4e1f6cf31c918f659b9ce60b230cc4809a47d24e73a8e9998e7f8e7b7c252e2bc4b64e7fde4638b357cac4b956226cf579a43c55e6383486730a5c7fa52af31e5612f3312e63beceb31097102afa9897a4697559fe5654d5058f097e8579162bcfb4f0af468c7558611f52f33083c8d2fa4820f474bd965a4669b098687399e4bc4c678e75992eaf0af25ea6868e725a975586163c25da951e2339821e31320e3c56e83458ab09d83a0c2ac9740bbe1209d83878a2d6e832321a662959f6ab101408a242c60ca5f6204692165145a5c204fe6092e19c977d93244ccf45995fa48412f41848818c8970ca5ba0e43532321ce812569eb061219642ab0832ac6560ca5daa5)))))
(br 114
(br 131
(k 8 13 0x8b13f53b8cd511242b1c5391623d4611245c458e40ccf23e0c3414259ec791a343065a9ca4e22c445fe1c63aa3a5a4647c63a6496a4e204611c672a72ca204619cd050629c8b2721531d9f838c7696a325693bacdf0503a93138a8d0347890a8d03538ff11aa763bec5b8de29e8a49c37a13233ed3a1fc17e474f2127d94f3f6a85397c7f638591f6849e68197d0144d1e14f2d21642e42fb7fa5c5053a6a8a714e84a0cb34b91d3fd1654c5968284a7442686ff7588ed948ece44663a89638aaa83278190349cc73ec4e84b98daa63c2646bf16282871908891c62206f799235fc9c5152d88bac88c0c262a2c451234962976a921206b7719092625564e96c443cd134b84bcfd4b51c85feb5)
(k 9 16 0x4bc65231065588f4bc1414e972163224697848af2149789bec8293f8090924705798f348c4b98f19084d8d2e3acaf13a9731e7f0589883226406129785b3c3051a0dec18281aa7182bad035a93f1094097c2465f85d3d2e3ed8e0c125de71928288ad43894e8581c6a33f30627050c78493b103414a6320f729898811f45156a7b0e67199e16fb57889c8c1cde7192863aeb65388312f433cc1fcde4b8e67b89c159e4447114e810a3a46494e6d531e12494c73548118e718cbec4a4e26aa86282b13386aad438a756f035fc9c424a7818a749c53c0c40d6e63c8d1a0c1638a331e7e93a06470af31e7e6099f4b18f230e2608c15b94e5152744d9e6f10345927398a511681a254e28d276798e83829090e260c1452d2782891861a0a533181adc1c53a414f36aa9d6a28c94c0c4150940498c4eae2752953894b8c94c4e4eaf10548cca424919830546b1df64754128b234043889fcccc3538c780bec9392384892ca66211f35212a2c15124a5d7035fc7c4852e0e23ec45215393107393c2428b27b5a5247c442293a29ce31d25214ed647c8416a61c9e23555f85f92e25cfe55c445592f1d27e609562047d23d2f139689711b334b496c7ca68af11260b1c9789860abc60a9a28e7e9785c84988b52369a1a446d345398e4bcfe4229a58a62b593c25f625a8fa3a9393a4751f19e4ba7f1343a04224b59395b958cf8f93f89c449692d8992d8fc048fa020af999dcc725c5aa1e26c112767982266cf16ac189896db47d888c18e9c60aff))
(br 121
(br 75
(k 8 13 0x7897d2544e7e5044ad342d5ab0912a4654592c44448491852a928812246153c14b78b54168e53c4d5f2712f78849687278884ecac9294f27828a9a8a309194b6424953b2b84931133979259fc25f64fd2724f4512da9859cb784cfe8b6324e3ee7f211054bdd642482a5afb9f92d14f0593a7626cf0a0941535ab278c89d4b6022465acfc16aaf5452da292d4ec9e221257d8b596cfc7da5a516333325a16b2d4ec9e12ef20a12b2d12db7a8eb325b21a281f68a28b093acb50540d1e4251d16e3eced3a92a242695acb475a4f054e8b5424425214b44ecf64ea76ac1c96896a362212a5a9ab278c8758e839cb51325b11266539171d4e9134645aa0e89cb44ccea4cd6a2273f9abee42ff)
(k 9 15 0x4fd030a37da070724e4241ff337d9dc91c1c378ff3556a44646355097dc9d46ef12383898bc47dbfc3c4fb98880bbe46a3998f10831be0e356463c54ab50d53c4fb9895520cfb4144ead60e27488bbe46a39382ad4b1f23282bfe0625a93c145a889d052d55838cd5112951378c7c909278e84ec9e0a96bfdd6a723a848398a523547278c8ff4253f06f7fccc4e9feeb0c1378419ccc1a290929dfe18227353389bd3b27828733fca74fdf611f5191f75a9c5389529e221bc28d3aa782c9de2cf20a405e22d50510514b018f90551626f19f891a3484ad467a3e9fc1452bc546414f10de5ac1dd62468c9e31f818679cc96a6a8d13b0513af123e4e91320de271ad64eb721229c5354ed59384248eff47c356263548f2782875c7c82a27270eb7f86ac863e1f64e47788ff10544e3e19dfe7890523e92c450927e60c4e4f5f5a86ac9c93a2244d197fad444dfe4cd3f8f8c12cc8fcfca99ab1393c149793f26a5a93a53bae3e16a4ac4459c1482c4e4ef13788d09c90539c7d6e8911944d572de1282b047f91144e3eeb5584adde908a2cfe3e3053189d5c3c6623c59ea728a5054daa9354961212ac113b3f828c11cca0a74f189c9df6af))
(br 128
(br 115
(k 8 13 0x8fa0e8338c38cf18e8d584c8c8e931474ff908ff4c51d9687330cb30d559c1d0b14353e1a4e87f6ac8e1226a6ac252510b41d06225671d29e05f21d3de229daa24a9d2862fb5613239fa5c484abc96161ff2d4860e4353513b4b20e7f3be464146aa0e5112d8ea621fe127b24aa58f892c2484a748f84bc2646d50184df1d83b8c8490790bfe7ea304fdc7217f91d9586a88d9ac8484c7428709a5c961604a9865b5b25a6a84acb4d5abcc626af1432432b7f884d353f1359f925a5cc63e4b4113099a89596cc6264c496c4c3c4fda0847ceaa961a4b1d0e64bc2646c7058e5f319a8d5212528a5224849166598cd6424c486b0c8686a94663d3e6b09918c34c44094d42ca242d3f32c264b03)
(br 130
(k 7 11 0x8b247133fc44e7f1f05b95e67cfc678b79fb1e26146e307d8eb1e0e226cf23ac1097a591363c1c1f62622d4f8ecfdff2d0ab25e2629c3c56e5798f138f84755e8923aa508d4755e438ab63b048e91d43a5dff3321a3c67e21b2b14399c75fe11d7fcb60eeb)
(k 9 14 0x11d1354458e2745b9d49597c4c618c744461cbcea4452b070a99a88498699a8cea44d2aff19e11f869169513a718ef86a14d5538aaa6aa321a4ebac8fc0c81b556e43492a7481b541ed8684853cbe26c70fd84884bae1a2dd8ecf2124253a08553cbc7f6394f30d03425ab072666a89d3548693f275ab338e89d75bbd2f23266194d55784ec8dd61254ed0606424a0a5a425414b65f136386a94181adc8189d215d6a71414b626c78f9232bc09d5bc94a791badde21cc725c7598e4bc24a77faac474c34252e51d5e212971aa1aa92cce16af779530a78e98684a5c8e88ea469784b548ea12c7838af2aa8492b54e5ac708f4ba5a08b4492f1daaccdfe28286a148f91f869ff3513fa98ef11da5c7e1b25029c95de29d563be1a28f0d8582263b337f92d3fe0f55758496623549fc961225c23e12c7a7cbc48c989d741929313ae6b1f41e06bf0a7818a75784ecc50912584b552e40c10aab92a6a6aa9c9aabe3e08f84a5caf6790b3549723eaf085839d4e5e9792c25de052a8c4fccaaf0ea429574fcca9790cd4539464d49512aa75793512b1107547c4d2f2d7f84966607b3552f238492d1533589cfc96891cc5099289fc4d319ac7c849219a9351133992e9596bfd8efb091cd40eab745c76161aa1d47d2163b13639354344c56f0b474aa94a6a8594ea4a90a9763c4e5e10d75c8c29f239f8b728c5ba5e9799c75de15e9fcd5130fa6192d4fcbe0614b98f3312e63b0cea4bca731d171d7f9131d70d08ba0863cfdaa22ca752c7440e622bcc7678af21ca7758af21c438853892aa72dcc79f86552cd63ef1)))
(br 142
(br 120
(k 8 12 0x28cc712f3fe260b7a29d48577a5c47e0a898a30ff898969d5de971d62de263547fa1a7577a76666f12d678a53f8832fdd63bd2e0a2c2ddf635198e35467579f47fa3e39cff338cf3fcb739ce216f0b3fc7396e63c7d0623e9fadc4bb1e268b18e58d3f1470d44dce106c729444e4285a5dfec309786943435d61de73c36461cf0d8f8c73ac82cfe2612e75d0ca1cfc6718e579d6518eb33d9c25e6650d333391341a2dfea7)
(k 9 16 0x53bfc1c66ac1cff5396e1aaef1c7073fd473f042a9ccf14e7f83884a1aa3778b11cca37fc9c1aaa922285838a74248b7fb1c3fd16127aa90b073bc41e969394eff518ff578102a37fa0d8e41c41d0aa721628e0e3ae1acf1464ebbc2152f47c60b3e0ec791a34678cf182c77e909212938c77ed3c49d8617e1253cbe0e4353f26653a75de19e63c4ca0a12ef0be458656a8a4cac41a93433bd133abfc6188b2dc909f49da2877a267d22251563090a99092f51562c33a86d1d458952656ac1e5a33cc70ce53a1a858810eab184bbc43a16ff12d3e88990b2fcfd8620d1342d163554e504b12c660a1cb384c1e329723e27ec77e91348d09212af3adde12e7544c4bc24a7213197faac2163e11fa2bad27859274cc274af93c34a3a7e2bc9799c2c96a83097784bc2453abc6394e8b2664e95e4cd175518e93c64445212c52e67877ccca775cb5fe14f4514ed508535612163636194e97042ced4ec704ed2c59a16122528510745a0bac20e9631e46354710d2831d486204711aab12a65a8b83afc41ca702f90e7e45b0dfa12742dab4921a3ed1612152ff0e230885a2d12194755494a92bf66238d2b44c29c2f94f4b4b837986712128329d470790851492b1ce39185f95f2585bf4619c64a5453552e0b237a9ca29c6833bd4707a0b9c15e6f9991f16f272bd3f5394f47caecfc7fccc5767e83458ff0be41c7d278490b41c39c978988344ce74510739d12d522683b1c73a0ee31ce93893a9485cfe3e12e3f9464e9bc38d3aa725a41a2e0e810e718ecf89843cfccf8f93f2bccf07da29c6e785841d1529146e331e0e61a090d226c73fc93a0e1c5fe6f23e7faac9299e7f8c3838c318626971864e91f5b98e1cd0d274c767a0d8305))
(br 65
(br 149
(k 8 13 0x216bf414e73fc73c34f116e730d517f098390713b09779fe41c83a2285cc51316e4e9ab0910a33bfe7e1fe85afccf28a86ade4e971278f90d17c4364e4b92930ade0e49d07679113f4f12232714742ce64ec25de49d0733c2f90b7d8d542e12977fa8c33e2614610991a8cbf1f33df64151f1fcbf33c4163e4159eb7838a1becc3424595f64fe12a37fb1c16b11425de424f14159e435050ce4bc245ac1d7eeb)
(br 163
(k 8 14 0x7da0b1304ebf612485299fc1ca5bfc1fa76c1e620cf91c1c85bbcaea7e33ca72dc5bb56971f8489fc644c458cfe3309038a9d3f8c94b8fcb483c85fea308fc25f60cf5bc1420ab767bf62646498cb48fc248fa27217fb1c48c91b9d4624aef0a329ddf191631ccb791c4dfa39c398e751bbe1239cbf858e723ec70732050951bbdf61cd4319c4d6127d8a55aa8dfe2dc8493b6124a9199f5123e5f8fb0c75bc4e7e2dc7367d048f98e3b59ec182c9c5f9252268592791ad61a12d5ac35fe24294cb60e4851f217250b1485ff2d19f2384891a26cf3fd0782bac24e98d0d131214c6870973921213234660e39d079f852905848a521305608c14256ab718289a6284b1e3e0678c95182a9cb520a90a3e1317394b438cc25ff03)
(k 9 17 0x42d13113afc0c91a2648dd6ef019ec791cc5fa2772907f98c8e0650c98c8e420eb88d0c0ff314bc8c574a963cee5b0712914b22297839d72da190725b571e252e5ac7263039dbfc3c4fb7e8838cf7dc465a146ff44c7fc0c40e6a1c703a08c741d0b7dcc4838977fcb63242c2d6170706aad60e19ca37dbfe4233c679fa82b1d0392831e26fd12e63bed0391cfc678b733d8e41cfb3bd4626463a1a713f8e741c8690b78afc48e1aef338ff17f0528b0d20a08a3c471429a61aa73ec1a61aed1ce434f15f891c35de21b437f99c89a2231dda2267d9ce0a0a3539dacf86956a23ed074450510719dfe1fdc63ed8e890fb639c7231e241cb771ad67e16aff26a94c4c4096278c3494a623fd2958c1c77863bb4c32d60e30c38ad5ff119687799e7b041449255899c2c8fb19eed2a8cf58a8c5396a2fccf768fb20e67bb43dad4aa206fb2d489a0683a16ed21725989c53a17cb731c41ddacf0b5838b586bbd83272160a65ba0ac78988c85f92a630344dce1d7131d70b7781c65ba9cc391c4c759130cf5198294d4d3b77c3429e7e0fc9294e672dd7f030cfa1834c0ca1bad7e0c753b3e270519e4957f0b938eb24e75c2c75a624d42c646a0c954e30430683131db311e2929daa55b93163c0e3e46473c7d13019e0663947199d852c64a1c164e1d652d0d038f829b1d0389a9c90a164b49f99cc220693a2485bace24c4eb21689a5d62b5089cfcc745b0dfe3fc5391314f27a0842e7e8b61bf43acff0d3295a8c761c342748b408b530d824a527a0c14819316390d4a4c74b49d20ac193bb60f39)))
(br 149
(br 51
(k 8 13 0x2fceb12e5fc1c25cbf99bfc61b9c8f87f97eeb849094cc789ce5fc9e162fc6f4ec2d4c2589d60e1febf24ee724e73bc47e8d52d643071e3051f61ce3e938eb31e47092fd2483863bed079d87391163bed07988fb10b789aabf20a86b9e4e3ed3f1ce2bdf7270fb579275f888a3446aac44afd8f337f83c60abf759c406185a8dfe20a9747c758c1379564bbfc223334ba3e51460bfcf193bed5e3c42228fabd1afb1feab638973f49fac6f10e659c9dce9515e759096384b9f6af28a6aa1abf9390b4fc85a1b2773c9498a4e2bd277d92724efb7fa0e3fd310e755e8af1859574fc96bac4b97f278882765a28b6327f0b8ca5c4e8e63fc9d51bec7f842d149d39afe12ef)
(k 9 17 0xf6bf1ce5fadc1bcc37896a167075f87fa1ac3739fc33df677a0e275fe42c73a0ec3186ff03ed04b596a4b139f90b44c232b785bbc2d53a85bfe662cc9d22286a0e41ec64fe167b20e7fb045150d27626b793847bbd071de7fc2c60a744b49583acc1cd258590b21a514b4a2a167d8984ea16b577ade12970f16792d414c32d4fb0cf91c260e16a7dc1c7702fa129585a5dfe2dd0720e4bbfc83a23270977d8ff5ac25dea30e707b5abc61639dfa25a1824bad6a3337f8514b54d5de49d2b1944442e8a93c95f61dcb716eab9cc7fd2c779fe496169724a9a9ab2784abc222829c4578a32fa54a2a4e84c95f617e7dc9c5f92f098384652d4ad344b5f66191143666717f88d25c78b9c84aae26c7028d6aff86a0e113a0a6692b3c38afc4fcc12764e2759eb78287fc145bad48396ebf25e839de7fa5e12eb07b5f96e20ebf0ff61b9cfe2dc5bc8c42496c1ddeb51277f92777bc416a7777bed4624efb33ce722285bbc3ed27858b590bfc484252a6bbdf67fc668a2527fb0c4c652fb7e8a2a52fb4451392cfc789255a881769257da7439d117d9de3be2626289c460e30c8f28dff2d25e858fb678fb48c356232d8389abed194b5fe3ec2c66a85c6454e232d77c252e17e5abfd070cf1de7fcb52e25c88add6b0975861bfc4b4ed4b97f072424c622fb0ff4b8ab25e46255257dc258e75))
(br 58
(k 9 15 0x3b64eef0fe459231872f4b8f148d8f131d63c478a5a9716619e66bf166e73adde25cf112e63b9e270d16a22cb578845bc59e3c4435d6b57782dd164fc92bbd2f313ac619da30de3275f9253b53f44c44d6a47cbf76c9dcf0b0e337a5e48cb53b5258f861bc58e4bd3f1d6989c49390b48e63255f8c3262ed14393a9e989c43494a98c94a7a5f1373c0c40e3231ce738a261df0d23e89bc6663c4bf26252b9c27f198595b908f14652d89a5d8604bcfe33354b412eb175c356aff113738972fce717f2309722d7e73c3425d6231e632d618aa921738739c6530d5a84ecc5db070679df3330e460c389bf50341c678ed838c37fc6453cc37f8ed30e0f2d4b877bf5033fd560b191bacfd3fc30ced4952e495d70b1d7075f9034b47ec9486a5a83886c8d077e91308f8cbf50d81b0c839075198e4345fc2e4e4a52112aa8cc51381bb5ce0a3a5c9ceb24217f278692321aeb77c2c8f83fc4dcf0321a436423ae5b0727e26a7112f13908eb2269786871262ef96bfd6a39c9fbfc153318cbbc85a4a4fc9fa664acc4ff8c84ebf626971fac70c7898ef0877f8b50ca8777a8c5f9fe978cc9c194b594847b9e33037d8a31036396567c8c3fc3fe4eef5198efb1fe77881c8d8eab127227035b9271463fd2cb177ad4978fb6387da5a52e332f10d354be3fc8e0e3ec7da33136792d18650e064ac65fe9716a4d52521a9aa4a899084d6e224a9744cc4a21661fe9751a5446c84c217191a43454952d409031de92a8c9385f91a264fe4a9758b9e1347)
(k 8 14 0x4fd2724eef1193c49693397a5297162bf1663b6b6e7778ef39ceb8fc343ae4f0527e9798e24ae37392f133388ed30eb63549d9289d53c9d7e262ab14ef1252495d698afe3f0312e2471f5b9311e25abadde1da92cc48fc9dce4943be1aeb061428ef44d14768d592cc57f0b24250e3239e3e4350512711b034495b50e7e52c654e0e78693f8cd4c9f95673b8c8cd0d6a38c909274fe335b24f43619212428fbc50599bfc918a29ff1948d2e50481bb4214e2c373898a8a650c238a157e1c44b8dec1829314853f0ef599867186f2169748d47273ad6b07)))))))))
(br 95
(br 87
(br 114
(k 8 12 0x202eb04e92f439f84988f6193799a3498aa6022a425e8692a6eb11c4897ec5c1c68faa60a0893992e8d26671aa60225c9d2628926671aa5fb0f08d14e2052f19979192628d262a98f8e30e27eca61e049c65c6485314253b2f0e220633294164e1cc93a4c94b0e2efb0714e89aa3a714687323c47aa4fd186349171270f1c699a1f119888b29c23e96c38e9c5122234305946888a42c3448fb5115b97a6e47517a1a2c1fb5b3992f49c3d2e234a91434694c54871a198c45833a9d1a4bb0dd6ff)
(br 128
(k 8 14 0x26288cb44c636fd1de26ec385c741ff2d1663d91738bc5321d6ff1868f27ee346897212989844b91623662a91091bc3da2e66498fb718adccd0961a2444a1a49917224a5cc497a3eeb6193171a64cb350974491b262c707ae34c9522042a47397a3a714e8a5a642883f9ec711ea24389122263aa92284ba247190b3be964352e99073449d64ba74978c338e2246cc338e8246e3aa932c948590b95a664ed1d598e32cd1d9f846a3aff2cc4491b46854a248d7fb0dd705032c252e7783083da59e331078cc61677acc4c5090ef2f85a5d3225c4261677acd3a135849ec61886ccd2b84a5c3291b45c84cd4d22c8c221f5d38cc51ad5)
(k 9 15 0x8d859c9dde75c3430cb311aeb8dc14234895a8759130d4166626e388d553a3482a2586ff063102b32b64a66e49e4ac34b8e31253b8e2631dab34ec2c1fa85cdcef0b3479568a22498a128d9a8ff42c4b93b094356a2167fa1293275aa0fd98cd5052ac59a3c105939fa779cd1218dd63f4415f72708193c2d669d04961aeb3185f08993c94eb6193124e897188dcd4fd20b2707b93c2d66991f61375ad45fe5240f2c31f5ab511865f213258588598c88a127377a5ccf2b1fe8588d24c977787ecdc25dbeef0f655a28888df23c869ed6238a366a1de7fa4c9d6a83bc619bf0b4ba044087fa0a8b38aa47fa161feeb1ec71a3c719a871a047182a3438837e86eb9d8a1a16eb929c642d669d1fa22830ce2ff1be988df38bf4ef328a737c7189ba5ca728d060a892580e7313ae6a3ae0a8d1059c885b7dd61c46fa05669d109779fe37cada4a9bb0e16971fa1bc7fb0c77b7cca0be5385f1c6a728d060a8933c742d4d5a68b53f4fb988fb3b44c4b17ec944ead4789ded5ad94d0650b27d4b9252d5135ba98938c7549ec778e22d49296b5b39a24162fd13aef18e55aa64a6acc416a829aa8d2a4ef39905262b51aa8f16288a6265164c697998ef29a98ad43be62d54985a88e9c5aa1c4a93f64a24c7ea64bf3116a3f64a82a25c60618592681077c95052d52e892123892649cef20a7d9c42d4fef1348ed40a7412c869aa7b938789aa8712f93a62772190b131928f69624ad584a65670f)))
(br 117
(br 78
(k 9 13 0x24e85a05667720a2063aa708549c1c60adf91a0610b090718ea0adf599fc3b8e20e2f116238b7ca98e8a980a2c6f9e242ca2a061a4b454cac849bf2349e0a37ca91c63a830f121442c054e4245bc05034b8b70a7819fc7755885a0272ccc4b90f6fc8c2de4a496021c4b772c0d1616e4c9256f9fc38a0e394df21e8ebc56e8b16a72872c0c72c264a37cb5778e580a5cc616e93901859dc425015b91d779092d6169710593885396121df1d4352521e93c15be7f599a455888bbce535835aa602164772245496e7288faa6026b9981535741cd6e5123728b742e4b0181881c3c77a1642cef868df2a453bc686222ef91c744450554b9485a1a42e0640c4c4d6a991c04a60cb251df231121df235bc747f909918a0c9606e520626ea0a4aa991c04c64748ebbc2871192c2c4ca344caa50687162298b14051a11b053890147505495522cc8320adf079889e2588e2b59381a4408d25380c943c51186b7c868a29e47188ad44ae5a4761f097784750f77c34879374964e38c149287172c0c43e4a77c241cb2f458811126f928e584c056e73)
(br 75
(k 8 14 0xef6f84090b0b6190542d32b311aa722229c46b0e1a14785b0c85b7e3ab12229283c4d24ae8a630b73eca60a1047d127789a48590b446aa2c70b31d161ab516a8290b42880a16406073720680cbc97a3aff9a9114344190b1d58a2c4154e16e77b7cc30ca99598614456a3fc30ccb0758cb41e30f21e8ec2c61c1d66790b73be562046521677a163a4745b96b2386842ac418e56b57fc2492a0253893c1497c0c3190653c1e8a16f010a7469521f56f0524b039b8612045396f039485390a8d2a5fee5)
(k 9 15 0x16e1dca3a0d0b09041c360620e121067f82b7c2f83bc7e6e4dc4d4cab78090640d01414e28b12b88a0237c55cfc619076fc6e3a3fc8340480aa3372021f443b7d071b82820e9a41d0f1110741830d066f050874dc7b2de63017283fe3a2161e3fc38a6f057283fd37829e27180a1c26ee58191d85a1e0cb3126a5547602b70c310a83329012031b8291f46d1d72c1d16a905f828a1c3482aa42f891c44b28520e82a1a215fec38e8a90675591d48c34c6eaa46cab9fa160215305084a02829a5567f855155b19a61a85109445fe1861ab541882cdc2990661c6cab09c8dd0a2d4ceff7290d21a80c8c40cfeab0ff237011fee55490d3fb0c559fe4691b3fd5210a82aacfe834490541c46bfc2dd35349352ac0c3c686204a948c971d0286ff34a35564150283091d860a2ae6a42c04829018f88183842a34a97f91f81b9516a7018e1ab11fc83aa449e1a41c677f90d78ad43fc8dc266a3c4589e285162515e2b586878ad4a91fe0a41486a370b92d1c214b52c61a154b507f42c3fc9cef348ab0d788b12a41ff5b888f12c61a4352585ad4cb55418428b13c56b0d1de8595208543c2d6640cb35bc94789525b8f12168559c161e40c813c440cb786905789fc77a6a26a92bbc43c2d668505547de29285582aa60299)))
(br 97
(k 9 16 0x24e41e363c5be8310b41e623fe4242d0d7885910742cce899c8ff20e85cfd2d1fe49449513454c47d8599c49513099587f24e3c5be3fe130b418948616abec1fc0c46bfdca9724e7890a41cfd21a788f17e90541d6a836f83fc1501132fd23245dfa524205ab2593bec7ec1ca88f2848794269619e4e272671d51d296839fc2d2eb3127418ff40dca2d47f16a41d163fa0d320d46526e216a22d4852fa4b2b046c2cca17d0b1d1fe838f12046552c83c9e16830ff40e3296a4a41d038689f8ce5f0fe8322e85c95fa42c969fa93c1c46bfe3a75129425f67f92526e8f81b952eb124683889112e5818f138c38dfa0fd4cc0646202d59888338c1cb3171c05131b1124d602205cb033f881063338ff46933050ce41a1441863212818e88d80b5425e8ba048ba4ed57d8818188bd0c31cbd032a3277fb952ea70e61013f68e859317199c1ecce998d88120f1b3c5be2031b0fd72a02e311b80a650e20a808fd3fca2a0b0733c6c4151a496020fe33a25cb03538415cf1b42c819fe828ff3f6633920a3c5fa1ce33a25ff1d1fa4c5fe21c8dc5c4c4be2c26744cde06e50aa1ee3a3947522e7399663010ca3a94525a7e9950637d1b8ea030745872c0d07075395f625ee5818b123a6583d1449e1624e969960e40456ccee581cdc195fa829177d88e9947d85a06f110147516968630eafd3383ec446772bfd2ea9)
(br 127
(k 8 14 0x389cd26b110941871206835aa742d50ea90e58198e2d43eb5481b9516a707289999d8e8d5583946799a068b53887ad53220c8721e4ccce8b5497c2429899d0e41845c3c81a3643d1b33a0d321cc39b1c56cd28b558414fb2d4ce63a1c4195640d331f51e731371f50b474ce475ce8b54898b948b20667106356620c6e53eb1d4e890b5418a708553952832029345854a0c2733b1f506a71ca58a4d8f070419cd3a1c4831cc9945849939286e599a2d4e18c21e668b13321c674591e7354b3c474d6418ea728484c689216835a88b26e1aeb653c0c81a660cf336a921267315a98c8b90b848d52154e26b0b10b9898d6a83348e51ca49906b520641aa4fa1353ecce7511a8ec1498a228ba3ae50e584867308ad93472cdd16b113d4dcef20eae4dc9a909445cb5b0eaef9795356c4d6b69b9df3333ad4e697)
(k 9 14 0xe345e4e878449cc97998f1404814588889778bbdbe9d11a5988d8de731fadf44aac838a6919c638e361c4853c5163c4fd2470510b076fa9c222a0a16360ea729c5fa08db7e4685085a08756fd14a988191b960e2ac41b7c44d060a22cc712e63ccc45a660ce4598f232990639c6e0210a3a9ec97266cf1013a8cf29d3c8d871999cde2a9024e1e24d0372906d55a83550a830479ab073f98e93588d531c2c61a216366388b21497127276ac744b8fb24f076a88324e36184970fb44c9d8e20606e5538c737c918d585a5c53d2313a6f92e898889d2142154edf1669740c74429336a844b556a21a216416aad4428d54bacd321aa6324c4ba0d3a234b3225570f206599121072710692c0d3a46c1851b035388ba4f0304d20d3a63c8d2ee50ab4598e2acb3428ab10aa72829d8186aacd2f014381961a3be8a6a85bb55021ca8d5885b9110c6516aa24b15aa5c464fd3bd1220c282a3bf430cc4ca5f1015ba251aab1fa24eb340962204879ca166d5939fb5b2682262240963273f421f11448f240ade4a11a40963273f5061ca235416aade0223a494f3114044ae8a4064a8177a74e709)))))
(br 83
(br 82
(br 120
(k 8 12 0x4595f190833b8419e66930e2e46cbb3cc22d0646de620d76698cbfc3ec7d9e6330303f95f1726f1f34c048f91f7f873c6c4066b17187230ef1f3f8408f3135b83fcdf47d06799de4f050698ba320d23541834c6c1a62f1380839cdf9186fc8cee6923691a0576fd0b74589d4b821a5c7e96e8ba788b13f1074b45bfe32236e713f3fc5d277187ed9c4eadc3bd5617d2f4f097067a9a2dff1911b73a2e93b8d021167fc64e31774f232719f4f31d)
(k 9 14 0x212b520ee711242917051034b883828839df1d738ef465f68f1198180feef8e93d5da2612ab07f8da2e7d91d83883176729fe06e3041a2c7eaedce1a55641c8ebbcfd4b881a2c20cab44aec3f51e978c8671be819033fd76695a84ba4f190bb8da3a1c71972c1c46e3aff125939253956e29e8fb9633031be52cdf25e3a72bf4f207f38d0679c0c3ece77f8e747879176504e73fa2557090e77fc7440cfe2ed034589ca3d2e1cb032ec931fe973c87f23a5da8a0fee3729e5131928cc423f3d818df7d8fb2d5fe3ec2253a7fad64e081d0512ab08bcf52781a0e7fad44f6067fa0ee73f8759be5daac558e72d67b0341d6e1cafb40c25d1e55bcc4586979bfc738833cc894784bbec8fc0d562721fd128309797bccbb7f94633211074764e7787741dfa2824f606b711d84bbc46c8ec5c5dc4e82fd5586fc9490b94ef3f5f63bc5b9df251c67f96e2eddf1d24a24b418ebf5ce1ec4bc754111b47d76e707ba788391d9b98d2e25cb0a3aa099c5541c9c2ae72495ce1cf1b1cb1712e41c9ca397725a082268f8b89783d063afd0df2ac798e8e353c8faac83a091f44dceb782872a2c5d9649504752551646795db9c3f8e53cc674586781845adc8519d76ab13b44e7e44cff818c339c82c7cef3fd76830e5b092779a121ec67b18f340c319ec22f099fa063ecf34e442682b0c8e4e67a68c32ec830fd89a0e81b94f31fe671fe639b8bb1173da5ef31e6e590a5e32810ef4e8495de977d88b2ec474a2146827f0a2206b73bcfda08eb25c518ea0440cff3beaa1354f62e7f0fefd17681adc4bbbe8269558e32dc84bbc0ff4bccddf1d266818851fd567f9c61fd133512540857a064b86955c5c71c7682fd738ff0c30d2ab8d9fc1c73f5dade0b01))
(br 97
(k 9 16 0x850a983a243fd0af11054490a971fa4d6061379fc5e0a0ee9ebc4788e244c1444c65fe4160e8d11938ca9839fe38c36966448829fae771c6cfe13f2a60e4e5ff051fef1758478ff1741c6a90aff4b871bf44651efb3fc4fe264fdf623d3f839ff550d59888cc1ca5bfc41d1b0534ce58e830e37e91b25ec783831e0e851072258e838c84662efd1ab073fd2e28c4850aff04ba1502fd7391727e75bfc46d132469fc650a25ceb8693127aeb7fd9c4698e5787f31d0ae37894f10a46aa4479aa71a240fed5449c66124e7e8fe548971feeb4693d11a48d534f2f831e7e8d71bc60b1d112829237887e90773a548b89bbadfe8f90583a35463ec3ebc44c92a44b9c8f9f63566220aff75a355e46ce335475c147f846cd62ef124644d5e81b9cfe38d233ad2518e838ff75c15521cf0d31c9c9173fe6696c14485fe8ba0ed50ff44e5a22e73c8d13849094492d25afd83a552f01085838ff4487ec4d033fd072063560e102d57fc652e0a989cfc57c9c918d520c7944c7c4b89aa4e9bc450144bfc4c9124fd524b8f3078292f082b8d331313d26b4f4c92eff7882ac0453e1a0fe9571bf427f4340c251f20a7ec6c2333f9b90d15319a7c0c9892e47c530699acbd1b44bfc25438a1632215055488492e95236857ec1dcebb101899138b92f286899ddfe0e240c4c4bc5c23e6e8f8814bc0e3208d25e7f1318f270fe504465aa638899b93771a3463a0e7e4ddd635429681a3d1b374bc5c1fd131f11a4dd2e2149926e3ba35d65450126e9ac4512ff8288f9fea310246abc38d199f81e6328d98b1c205524bc9391aff3b8791218ba5e818ca5c23c23642ff4b84c64284a35191057f9c7275788bc8446a4f0926b1963a25f6e5)
(br 87
(k 9 17 0x7f88933de6951e6d522e49c40c25e6e51ca80879b54e59e82228e98e86ff0d577bcc8685d4a9cb133b8ff1febb10924f45409fef323a7f8486b6a1bfde6d512779b9632971121d6ff47c499122334b59c9de6224e308993acceb5d8a33fc72977130897fb8c1771313a4087144bce4eb32020fa40912ff113137284a93a23a7144c9de6cf1174dcff9a829cdd1354bacde23244dcc7f94c8ea2e225ff430f6449cb1338c4dcff0f7137286120471798ff44d1b80b3c3fcdf4de364de2e3cc3562e9bb9626eb4686ac64599aa18d3b431271131147519a1bfc23b19a1c5c3acee0ba8eaa48d448ff13388a3c59a0633134bc144bd17868468b393c6e0a12e774f46a92b197f87d14324d1b3535425c93a184bd0cbe11b4345c14e38e8b347c4a9aa82c4cff5d84fe871f04694e7ea5c5c0de95678a1a6f0575917599c71b1313acee1ab313ad1b13808ff2223b9c68ca5453ce34c8cf1c7214684459e759c4b34acd453d138ba3e286977fb548f8a7b3ca7ace4f0579bc447e223bd315163244d1f45c5492b19969250c254956423fc8ca4aef8489523e4c62f35788931414bd0271acca28e3599453da264e22e6924b2f25e7738c4266a484fd4264a82a26021dce3464a28fd9787b8ca24449521295062e97a0632971c6093b8ce3318c88cc243dcc5128d72bec469023fce2234a6204718c9c616671c15123f471bfc899c6f12c8225c71d242fb046d0ca65188959c5c38e631380846512e30a6a1a6250d1271c6d76e712f45de2515271439fc5e0a1d68d25c897f82263e2ce4f050714e9c6fb0fa3ace244bfdca445091c649d3a1e52ab311aeb232970de458e322290bfd2624e9d3da25e6b5)
(br 117
(br 131
(k 7 11 0x3942fb54809e63fdca6aa3488a026abbc16ee5988bb968f32ec113454b576d52625164e96b96220ef41ac44b5771186ad425c889e65a20e522063a1fe6fa0ce21e646e828891380cb4a0a031d46841cfd390e520e8280c6d522a4710d24692988a833b17628e3a24dca28a57cfee57997e4e28c2764e469fc59a86406268ecfc51a0228dca799bd6f05)
(br 68
(k 7 11 0xef3544a9aa8d1033fe6a5b91a3cc6a8d53f91b1f11d84b7c80bbe461aa3ce2e6f9fcb708580bbe82ab282282ef84871868869fe6aaece51fef388ad40ded55d81fcd33927e2de271d26e54626e58b845c3445a049d6784952734a0c2064693aeca1a2644e831d6f939034aac83a1c6c1e5262a26941c9ca194380c75ff05)
(br 59
(k 8 13 0xf14347288d3fc148983faacf121244e0ae5a7c5c7888488580c8c4d52345e1af122e1e24094c459c66f0546891bc56ecf26a91893a163a849372ec8308d9bc6c47686a789caa28d11ab79bc8c1e63a1e57641c9e0adf26a6a90113a7f1e68d5596a40491a222ee6a515358ec35e31f0835a8f12ac41ad45a907270695a91d55d0ce22ad050f3a7bc42ac41c9e0a3551d78d0cfe46cf31e2a5c7c339be79cdc798a64191b4451d55d0d1aff23a16a1a6c288cb48ec8c419768ebc61a1772d2d6122ac8fbc4928abaac8e02ef)
(k 9 14 0x15512a82c0444d3782b941e5e25b8f154901395311cb094697c6aa0a33c82b7c96bfe862031f1e280bfca3b7e6a2d56e0b5215070d25a9ac05de691014a8d54c4e2414f15487b5b89acc5093cc98a12e546871404811ca790bb3d87b3ccf22149516e3fbcc6aaecdef1116b51261c4e545aac3c66a8285b4dc82935ca4152d445e68d2a822c852dbc44590aab1238688b9aa0a8d1165b91af31e2bb349092647fa5c4588f9fe8b5a84d4e28b5584e9ac7b24c46dfe8b82bcc3bd2e21557010de4596a5592ee520d3c4990610705206f138855d052d0ff6abc45b851a0c9793c150206abc4aa811e21e27f2c9a4355565a906714e82a5064bc14828ef6abc46f9277f9deb53e84fce2a916e811433893f37d52830aa36841955021551d1a47fb553a23a349c41a50743202a90838e91d7f91d48e02ef42bc42dd164e879c7cdf3fd43246ef42aac4e8713bd0ab51374b5fe1bf1b45e0a1023095481a122d5fe69418ef4244d5e2ff19e46dbe7fc163a48c91bbc46d374291b4760aff8083fbfc8f87f2d5ff1179a34a63bc4592e1c53a40480c8cef42aac237657f91b8088581bc422c9d3896e48c971bc48dbe8354c142ecf38887fbccbb1038bb960a176ef84ad4833d))))
(br 67
(k 9 14 0x1254e96b3f0894e60a4e89d5ab7c7e855cfe6a39c2360f1b3f93115646cfc4b50546c1d1701127828b524f05839162628d09d9f9ec82c7c28b118cc1e06e520a5a85ba62770f25a87b1255067ed582a263e24644c142329591bc5be504479be8307f4fdaab583aec4489ccfd2733d466f88b014d1b4341d16415473f0cf968890fe45c1ccf82c6e022d4889f611267aa52782d4c9093346e0241c8988a347d93f49e0ad57291916ad539c78a0a719052d63238daa739b48c8b527e8dc14d210705236b56a93f37d1b73a24355063556a38dcf075dbfc40c6a985466f8951f628c7f73b547d846a8dce852467d9254d5cf03808ab103a091240c6413589cfe2e28d038f8599fe4f0523e939fefb72848dbe7fc144a8d544aac8391f3fd07348b71fe83b5512b524646cd53d881598633f4818d5a19fd1210a6ac64fd83b9d770910113a8dc1ce3428729c4204a91be7951838dca6ac1cff5da0e3223e9fa2c225febb112df5584ebf50105d9be2f96681a295428d1b10271c8dfa7f82ca8ca1b7cbb839331fe55cfe02850a945946112ff5db55ce4cd4344c8348cb31763fa242c90637c1c67a0e1fc2273f6a9c6bb449191768911749d465dacc37d0628cdf0740d0455883cfd465d9232468b2ee663fccf2ec8399ea98dc060a33c48dbe50d235191348d765f11a45d1348d52414f23553ab7038a34ab259768b29e46ca19fe2e2867f93b8de31d)
(br 62
(k 9 15 0xb51ab05080b9cb58698e20ee741483ad5ab4316a4760a1f622ca325dcf0120ef36a89fa3f053edca8d08f3560a20cbb495051465db55ce1075db556ab712a495f640441d0a83236bb7396aef20a24ab51bf058d923176b58687dc94e527a28ce53ce9f0563879ad5053edab271aa728d54846ad04822828514f20e8bd8d1e2258ee524e42847bcd2e5db54a22066fa2c8399e8188d20e4e6fa8c6a8de4ed2741aec1b5aa72a5d0221423cd541c745abcd63191aa82a4a35505838c7718f110a6ac1c4b93f1531ba09e3058e8d51e2971e267c6c2a4f112e9596a4a8e89b87193b3e0ac77991d25a951e2d51529983faa4cf8d84690741a2c971fe7f05808d523211e40c65de9706a9fe4e8f85ba24e39f8d523c93cfe0e475bf050df3d92a829aaf110d249077185ba25aab55d818e9783cb48192e63bec23a8938e7e28a3fcb43547ba2c9e0e67c1481a7e2052e4c44690297639614c427ee398d743562222c9740d160e25d9f1972c4c4fd1b8392740dc63ecf11e2465114ba544bad424f07909e21464696b273c411681a6a8a978cb544b888ccd1b49d9e83c15e612f193c44a8813be1ae712e86ad44652e445514491183c14829e24f5070634492eb593888a24630909e2b59e9313c68a690de4192e818cb557609796a544cd21739e2d523625439c8d839fe5b05808f109fac63219f4578a148c85f13f8ca2c45a5de2d524e5492e80850d174f78c163a23451622908d54866e41c9796ad431c974695225e4efb0fe20e4492e57475522230712e88aa2899392d46c15caff)
(k 9 14 0x475214f44248d6a849d3d9b93d909050a26ef32ed2b1913a45a122328b28b09b0820b199ca4e833ccbba8842633350f32ec5d99e6ab590a2438c46c7446c05161fc5aa2c8f5d8e327a8c9c7391aa71ad50611d77cf423a41428a320daa20c8d5a8bb4ac652e17649e7305085205065dc644dcfb339772108d9a91b82c0473a324060b1d44cfc2366a234339dc79977190ce3ccbb8ca5c894a88d14663a4efb116518895db9c20279a34bef112d8ba3a48446cde32976a92d0d54692e35512830671c4d544aed6b311f6106a322cdf2edce474aabf4fb27290871486aa2c68b1942873bf47997680cb52a2365db9c30a4e5d890bcc834bcb49388da0d0a0c645bcc834b879a5d77196a844d439cbf51b14641c9c5d93f2ed279b841ce5bf611439c84bd0e5b0182846a8c45bcc28ce24692d46c58c9e7625b277187125d16830e2bb5ac1c7882365396a32f125a86a32974a8286778a74f8ebc50a1068b1161e68b9b9bf610854191b49de75108b8e91f49c4e517434191f46d2779bc44fd1b46c060acf)))))))
(br 89
(br 87
(br 75
(k 8 13 0x674be1e10924b059ea05e72701ac1417de6d526e3ccfb4264a47545899950243c6fc4d123ec98a130f3cd2b191058089d8e94f1328f11d1f7454097c4798dce4bc9b9f612b511025f49656679392541497a4aeb11e265ab314744794f6ac261f0b10f4392b1dc2ed0f989e2654c90b39d310a3094744ac3cf2144c14051212f87d6439d774522ea0a0a49d768083292b5387c240ce6f37e0a23c89b7ccb1d40bf411933a550e0d2951314261e79a3a653c91928a3ce129535442d7621b098788bcb52579a3a65408f34750f21e8ca5421aa299cf33090f404f34c91d6fc9419e1e79ad512ef)
(br 115
(k 8 12 0x1ecdf0e3939bc1c61e808ef42c859de411c57606585c3d0110d9387124a6585aecf6991fa515311fa82c9cce42d764c4999773b87882a167e886c9dc68c9cc8792b93a326f40a544a871c3dfa19e1621e80c951d14c8491d99a1e264b59399dde1054856a9d0674064a90a62993888ea74f68905523a6540877985273c50106585aed320bb409e26517679528f108933c9c71a16614045152785aed2a8708cbec2962efd42e5637e3a1c6fb0735291251808991654b216a5c261e8f)
(k 9 14 0x8bc345911786d2c3789912a6f93bf48e9aa38c612ec265c72792bcc195324e8fd23aa3aa72552819e4f534352a49d0b465ab09137938df424479134b8e84cc9c9ba262249593b7d760774cc9de649c93d2cf3216254d593c261e1fb0f1be2ee3687cdc3384c92afd1aa8e9c44052a7f1ec5c1c51211281222a89c53a282d5227450f3389a532256673cd2b2737c1442eae9b86112f7e9374261673879194048cbcd0f20287bf62e4b5253cc30843ccd0b399e665779196f8a2a6a92c2c4e90b4a895216829c5126725212533c2c4a94a1de4b2f71c3c828935bd3a12b1971bcc10e654c93a15b97a16472627144b964efb1aa3ecdf3286ad14464e2514b2550ef42e8a5151d619952637cfb1866fa0445cfb328fb439e54a1ab2703894c80a3a6f828791bdab1714afb0ef8eb7d3a1ec77045e6a794791749cf643886c9d0b3f4ee4d256718531a60a2571727b0f6a9c449d0b9b91342d7645d277986acf50b3bc94a62fd879953249c939fb0f10b405de4c61e12b53eab0f93a6477a1e42e4efb082c6d760693ccd656df08c95ce246502354fe0d26ac64de4648c94f9abcc7ea0a1a4739aa1b2b3c8fd42c3f6826aa172b26af31fb0f32c5d2af11de1c5270e2448f152c5e0a3bd37858fb08938a163fc5c4c92a16535859378290524b0b7dc9e5644c42ce34c8714ebedca2366a9e3171454252f355260ca2fa4cf61ed121e4891c69521288a74ff277988d9c68902aa67939a47b389de0d298a4e710ef9e87b38bc4fe9d1094387724b310e7098584bce638d0b33a24356167b93a641ed320b3273c8ef44a4c0cf273c88bbbc33a5f2742ce63c4869e288c5c18e1697c9cfe1a498a130b43a561eb5)))
(br 82
(k 9 14 0x51a0c850776f8736796e890495be77c6ce321e779beab449fc5190f2acfe8f0b587847d2d27518cf1fae75d8328f2fd6f8730ab6fa4c6f86f9dd762d4ab3fa24558df87884b9c6fbed468f28cc47696e43c1fd56df156b716ee78490f11ee7858df39c4c96ae5838cf26adf7dc843ed461d693c14849330f5b93f0837e9db0f127a988343e8285c14fb678bb0f30f0feab10f39946fb7782f9de1dd3b0f11d77a8c17e1621f097e9debb7391d23a928ef2dd5673c24fb025c762e4a51d079b6a4b418790f7d8bb22f3921f252df1d73bf48e88bd04e722e8987f83c75fa1074199c771fe4e21f4139d1d5bc15be810ef2dc8123c9d8784ec3c3fbbd562ace32129d07377a8c84aedcf010ef8b88d986939d6832ee164fceb1471780885a6443e4ee733c20c774de36287398ba1e1fcb70fe419767789b7e0a0cf39c87a1d76651ce4a5327d9862571743c9cc4dbe811136f8fb37c1fe829899495879e5fa17cef07f4e8a3479a41fd6e778932159e7930c8ba4e5b895c5cef44c24cca797e89b9dd4f87b7e3af1)
(br 97
(k 7 11 0x1132568f3f8c88ecfe1612a6f2724090b47cfdfa9712f25efb41c9f927b7843ad85f23c80c8e66fd4bb9c2d4415075aa0d321d482a0e8c9fa0c182c9c82a13173fa0d2a117829fc4262e426261d493109515373a92b4783c64999391e296cad1d8992b1e31d8b8851d49583bf52edf)
(br 117
(k 9 12 0x80cb4d27f24a4ad074c8f34bd6a434d50d29d13a6ab9444d45093f84264b574be170f0de78832cb417cf21965a6f096cbcbf091051e4de1ab0f84a252e109224e64bc3c1aaf18b8ab25e127f20a1fe1e938409130539905404809a52e14f4f61ed5789bd3a217053c4a7882a261e97a5d32b708941d2a4e932264f221e226032516e3fc5c438735bc255613a4a9bc23a855188eb553a4350f4ac5c997890b43475212434d583884c96168313242d2b0f5a888a1ab52168ba3af121a42c859a64a0de678ec3c4451786a02254a0a026983cb44765a4c52d87c252eef0ab25cae4b4b543cd28e8ef44d2b0ef8baac27a7f19c8ea5dde0ea975bc3e123bc4a89777c3cb58389ad4c8b9a44293b1d09d04992f3d77a163b0f788892868103bc9cab530a39384ec9c5f3f90f5b8a31069d29e83a64ab41083388a33f8990fe9d176a3939a441cfe5192e24a24e6e9d9387f12e8112e895bc760adf)
(k 9 15 0x2a70b24a4a96a72cbc858ab43437d4dfa6725e93892a9b2f29b318592f8cb548c9fa1aa72a4a4a9a4750ca9985a3c44d2e1aa978b89d26495a9e89a5e4e075414d544a5c990b24495622681829133ca761eb70fb4c83f4ca44cf21fa6741c3d3acf0958b8950b17ec4e5a0759a91d7ea5e4625c8ba4e958c893c6d13828991fa9288182a749293d82a5c282b17ea32958782de977e99f0f08f25633477db7c16e978e97625c24ac14bc75012ee5e42c8e9135be03334781064ac65f7472edbe0b5869aa991fa3561653c829aa895ba5c2dd0b4096280a7453dfa858b18ca561ee708c9f623dce8551893bec4091192c3c60a02e710f3fad53a06533bec92b9cb54c8fb25a9894fa0c3c339831911ee74a94142c9690b4be4b011193a8cb1d4bbbc236ef33c44a330f4a90f4c8953f8cf5d877a1ee72023a832cfe16b721e1dac14b6523f4ed0ed2646f3292b2d40c1d2e43c73893a66e73c5de39c82c1cef378f108f3bcf23567ee742a8c838ef328b716eef43d121de6541d0a0ea59194266ef3396e890ca8537a5e3a0e61de6521677ad61e991de80847a1ac12d4731fe1e9510729e32c2c6ac9c87a55cebb20e4159e106b53edde1016acfc8f3bdcea30753562e28a5590b6acfdce21a6a9fc6ac9c49cb7465ab3f83828cca42c75de42c83bf43291283bbcb716eab27a73a3b0d24e85a325b893d4e0ed587a5e1287)))))
(br 71
(br 82
(br 120
(k 8 14 0x4645798645dbf2b46c4e9461d4834051628d2a23287a2eb72324ee2e8da8c6fb0ccb4b0c394a1442c9cc5d1b9b86fb0cb71de26186fd1870b9590b0af859525bd063f050672bd461fe859e71f4dc53e3f014593320d2b28dbe09720e172b0e38bc047fa2e85a0337618970cea33bcdf0c338e0279abdf619c679b465548af0ee71a56a79348596e37d86404f3579953335089add166f88b2ac6f8faaf3b8ef22e8f8779ba2c53e16779f445d2b7ea1677b7d461467d2162dd199ba2c85b7d9e1ce8b37c6f9cec30b72ad166f8fa3f46fc2d876912e30d5e772c6a3408cf28c4293744cca8b19e95a9edf06746d46679f5531d)
(br 85
(k 8 12 0x3fc3f4ef4286754c3c7e8fd778697fa8c13cd216d12af21e5b845e32a3778a31ce77a14a7090ef0ea33b9d465788520477a327e9d52efb2423bd823bc1650a4087f2bd130fa087ea133322654a731b2270f40dceed089b94f38b9191378c91271bf4a9879353f479c649a9178c9134ddfa690e37e865548c18cc75fe3cd032071f08ec5c7ea3b013491fa99393bc4d6e20b1338c7ec748199c40871c0cd2832268196e3fcfb0c19ac0e327e9d440d6e5488eb8dfb0173a2c448ff3ed053066a495055488792ba0c25de45d0f1098789dd062f2b7e8ff11250656fd14184bbe3adf)
(br 115
(k 8 15 0xa93bc3fd0b3bc829fa859bf2b266fb2883e9bf2b6090b4acfb256195de7dcce027321e7dc4c8e87387892c3e02e310b38d13579090af95c2c4bc4c224991f4653991f44d164bc06661061cc8384a275387937495192333b4244c50184a6b1381adc909253b63640c42d1b92c24ff1098da4a8ca433b2364264a42e421353f582738c9d68e23705028b8e172507fa0d1676c648ba4afd9c88da13490a92687ea04a932a2c8c9374ce1621333779f47ea16df8e91f099bfd099aa4a4ce3b0b29699bbc32aa420f4b4ce3a0ff3b4cc4ee96999962efd80a8c8188fa56c18292140e024cc429079cc6d038c820c8ec04cb6323a8cd348e91795b7dfac3)
(k 9 14 0x1fa42ca97f8735050942dde6fa8c80a2e3bd3745cf31de859fb0f26a7790f26b177ec04e66f885cdc87913809e71754abc3fc42e730737c8b843c25de0d2470b0cee2e76ce60e0d28ec5d097fc643bcd23f4a937cefa086fc2490bfe16fb5191b09cc65170727a20f3960b7d860738f8609cc7f2268b8cc0c4dd524ed130caa9458fe42c69194e70f5ba0c77a56a990b3bd2b399e61dce5899033cc32bf53d394839e71d25709045d6c57a9c4d6e484df33c87a4a5053590aa490832c8509809da2570921e83c85ca33cdf43e4b0b21e18280c9612ef080c2d0f98860a0325848809954189895c1d86fd7d887cac95c4c83a574510b8e90789cdc8e91d44d6e4952b1bf1d44dfa20f1d424425474f109a0a731385a04152ff99a1f011418b895c261622cdf8e86316e8b898fd13983c2c7f61b060a3f47da269bb94a90ff9a907729532121e83873778efa28af30e6e16c9ac2caea8a9acde6228ae53b53590952511fe3cd13728635781b1f451d3e1233c136731345884c1cff61a04418e616481214757d88519e7545884c747da06e53e8338fd3abfd0761b063297))))
(br 87
(br 75
(k 8 14 0xff23a87bbc779fe4261e23aa2c2cff6fcac3bc7d37e562233745d0f7d851532164fb2b85895bfcfb1253bc849f4df95a6f0b28e4851d426170fa984aa0b0f20aff1fe1ab0987865808b73e9bf2b10f4266211a95608989947d80bbc739fe77882bfe023fc9587bee667323212a63466564cc99cacfd8b8a29aaf1414789cb37858e50e60d2738088126e7372c2df6c308cd45fe8b88cc3d177d90945d0f232879f73377bcc11a4493335808c32c95b0f6319173f7990f4b4c31dd762344d602799773f828c31f42cc3c3488d4b6122cc04f32223baed2a30cfb22c15e5a9c952ab87b1ae7f172b62351926498a3309a3c3dcb13)
(k 9 15 0x6537c49bec355ce1f67332a64329322c8d23c4789ce7d994799fa43cf324df71938a54355e2739f42ecca21e79a56991a52a791f645c39bec3f8e6659a8f11f631de6809e32d21efd4a8f1424f340445d521c4e70f6a839c3c4be6e1ce2efb72a341ca6ac3d1a11a3cd0f52cdf4c8935499446b95f640487c9480b54a9739051be61a346f952fb9f9b4779aa799ca072c5cb7138291747cef0d58bbcc2dc8d9fc4de2226d5262650d584a261fb25989e41ab314c905394fa1ce128d878e543c3f4f180a1e4d5e611a4fd533172c5c43e66404e58fb1df6266d520244d5331739ecaa88e88b98a27558783cd0f77c450122e44cf35ba2d563f50f4246193599c04849357f93338dfa24b3330ce344e0331738fd494aca26988859533192c3c908a963bcc849de548a5cc5334266a44d09227317ec05f64047922661a3417713888e21a48b80aae0a42cfd1c4a2a62a91fa84a0a23a486124269a989ce1e4652122680c24808a928cc5f68d11a54854c5d16ab72a24102657d881738a5a723b5766fa04899197284d5cb131f6e332a25563ecdf061c04cb352664766e89a127d91d2669cc0586475bf0526e898fa23e89a6f05619194c52d22e8cd2c8b9cdf6e54690f0e66fbec31863399bee72722b23ea12731c60287a352ac1))
(br 97
(k 8 13 0xbb37cc73ec4258e6fb9c3c4fb639ec39d163ece742c1c177074187eb1df641d0342422f2b39bf5cec1113739be1beff1bf133f84d65672c247fc751a44ce745d0722e4b49583d344262e8392d89b7dfa515252348b8ce85034cb509419075da548185d91b377f94540cbb8390341c95c25be758c91d3ed1911d78b7d0785a5c7f8ff7883951a3cb1df623317232ff42c3f47f2130b8b89f9a4b10e54690a4ad449a9fa7893f25632757fcaca39ce7f8578b90139616fb4b84dd1b0540c45d19a3872a363efb1359b82ee33374b88d4de0a4650523e85b95f6ff1f6819059c9053f63a47c8ea2e8fa3602e76089c9d50d4147dc2c1c50a5144ecbf653a91d2ec428ea474e339ad8969d42c4ea42d15059b8974e44baed2b19101234ca829190df9d91ba3b9cfb3a9294ad0a1c45db05014abf60ea3)
(br 127
(k 9 14 0x46cdf11d414e539a5c22de622d063ec3a9cb37464e6b120e679474dc95788fd23af14b420e13194b86fc64379be474fb05055414d53693523a95c144dce66567bc552bb2066f91a40c33ccc4ab7de22346752ca59533f37df63ed052726fa34aca024364245e728511942e9e10a82d2cbb37e1a7d2126f917424df4188ba9f3f08d38d2cdf828a942df65f83884a349ba564dd2b41b7c4263699a9623317959570fb3f37e6e22c9cc5c8eaa6df83c149591653cfa4748e9197e92b829a44760a7d8b89cc5d194752b6fbc59e2ca9a9551d1f495a6b0909d254de405372726f4251b05075405164744aa6b0184901474fae70779d6961ce7539a0a1cd0b72bed820ca8d26e2433342df61f7332170937e567519e1fb2b3be660752565b070852563282cae1247441a17070ea4acadbe3bd19042c066a72c2df66909596a32829053949a3bd761a434cacfe1fc9993396bbc8d3a9f52ea30ea728a31e52a37c7f075405ce8b449373bc236024a896bcddf090bb89a2c23666fb2667d8a395b7d2e0e33950a4151335044cde6644e2e84bf41d546ef146428a340e1225df64d5be8d608792a4891de28cfd4663a37dce424df46b050eab)
(k 9 14 0x1826f37c37d7623f1923687d3c8963885bc59e2ee0ea907d1bcdf8391b42d07679050fae760a8c5491243cdf60aac878555d8c70e70f4e90f2321b66244b1c1b632829e2bb33d522ec892065db05560928f3a2a3b196388399f193c576b123a39c96a5c8eb1c78aec7db3e8a464973ee4a25c8b31c2267e83aec5d8bb968c78db3e0a72aa4fb1310581842ec72b53d134b9055d837e32c720e8caed621f6738e583a344ad9e7d9cf0b18e608df39d174b885a5cdf67896a8a75214b18bee50df3a92d9d91da29cb5b1829583c64434ea17c839836313f4ce3a8ba16978c9f673bbd462069d044e3277a1582ab0df4159e40cbb60a8d0e101738971aa89878e541532b711737c2af2b85a66ef4b885c1477c659e47ccf2168fb9c42ce74a8950eb3546bbd82a308d11b0f23ea38f660bed8e0ea63b05ce37c254757e8653951a0d2958cb1d2e12f190ea3cd8efb67ac4e709)))))
(br 74
(br 87
(br 113
(k 6 9 0x8d24a829c480a4a829fa4950d232fdad9a54510b829fa43cab24ae78090b2167dcd487bf5e2a510d3cd6a1ff0d494fd8792d21e43d1b5dbf496c05ce21e515278ccb485a0287bf5f6c1)
(br 119
(k 9 15 0x1aa7d1e46a943789fc1e2bb6f88d3388baacd5799ce730a350e6e6a8df202a344d437894310fa3bcd5677232464e7257417e90f928e72ae024c5414a42ecf33578a940a68723e8d9de024ad6a24c4dd1749cac772a65387828e2e88a033511b45e6b0d1326fa2f2d78bac5d90937cf343d1a102a3202798f3404fd469cdf607384cb421e17254356a2969398cbb28c42e4a7e90b4257645e027373b046f8a0a4c86a361e22242545929177e9cc93a4d0f26a46c0421335514e6f37d892cac769270f1119aa4a49bcd6a0c257236404ae2027995e2e731f6a0a1e8701ec04bb2989cbb5e67755830976530ed8c90f928c19a8c18492b98933809cdce890e62ee26a18859415362e7318dbe24e43ea64650f406661fb17444a8bfc1a65a7ea6b3106fc652585d14a9c26567307fccc85d0cee633385066b094444088ba225f958ef2d176999ab2512bb7ab699c65e697)
(k 9 15 0x7e8ab84c5ceb14a14a67bc68a98a130b127968c18c86f8c18498cabb3888cb4849bf1919e45dd6f1a8bfc3c616bb1173fc9abae0a2631778c0424f094465a445e2183098c8ff14a4246f60c9e0a4652792bcc1fe7f2ec52a6355399090c71b21a8c9fa5399c3c1bcab9584666ef12ad763c4ab80852aac146f1859337fce44c4eb78956bb0a57f9312949abad564c4eb78c046790524eed99c3c4463219e75cd52d7893351460c9e0a4154d8792776bccef1f1e2738df4b852aac99a5ae714af125e0249c3f54af1112ab25e975d878cbc7e87edc5e2df1fa39ca63f4f11125997c3c559ce78889a1873cd4fd4b65e0739ba34234e230aacf1266e729c040f2579b9059392f4baec4b85592f2d3c62e2ad0f63878a4c6f1ab0f25e4ef32f89c9e31b1fa7894c494d5989d72f27296aae2ad053c63621e4bb3c84bac9aa5b311ec0478a5a24b47aa91b4b52776905609d62730525d0f67bcc26e53679823ce1e3ade21752e3ad56bb3bc4c4c5e284911146498e719968719289312f37e32858a58b9cdfa14c78885a264e9310b609e293a8c9a93337e324245158305938295e282a4b452af09858b1c5c49e630b1be85983097e9ccce1271915924e4e710898e6978ca4f2d09399e32ed098bc5260ef572aa2ccbc389317899c5339bf61e4b4f111f78cd4225093c66a30489b3e5a8d1fe87a124ac7778c2c44d0f26b173991378bf6024b433de33525a4248bbc66a8d13345c51512608a6c3d9ec7398ff11d2e52c67cb5e31909d9ce3e060dbce6c73c4be1fea2ccca29471f3bc9de6fb)))
(br 82
(k 9 15 0x37e0a1daef10b05593d060adf0f233b3d0637d5607f49e83051053f682a2c64514ff2573aec8ca4a3f8829ddbe232836787f24623e77aee830917647e4e3fc64338ff2573a8c3ecc34e5fa127a09e47d8fb95a0f3f8292742c3ba56fd3be4a3b4c31da618ff33d8c769457d9873f8c9252569187ec8ee3450515fadf9597654e1f4184a5c2edde17683678fd296204fea324a4266a2046538dfabb738e72128dbbd561fa814bc045d92e6f8a30df3390ebb4c88bbfcfb12b7799e3bd770b37cf21fe971762ecfee70a34191f44c1a479899dd76df21625cd247d2b3cb3e0a1be9712e6faac6791746dde42c77893a773595c5dbea319e3bce733d3210f3bc8d136faedfaf10fb21ebb7783f832a0c3c9dca0c1d77056f81be5dd050b829e423287aecae0df82a3283aee1683678938fea32123be4a1643be121fd86817e832a331f4ad071027782aedce424779ff1925689895c2d197d9374a484d15df250cf7d87fa1e79459be37c3f8eeff61c1477a0e33df620ebb4592b41c5da56ff61bf52ec1)
(br 97
(k 8 11 0x7da0ec112e444c16fa0c37d074392ebb0bb5a83fd078ca0cfb6388498283aedce4fcc72ecdf1be31e267f8e75d9dc3f5ce4ad3726e95cb442687197fa0c639094b5fefb2325148cc261a4250b37dfa56c6fd1c7fa0c2faee5b074bac40ea977f90b2d5be17680b9e3e25b01202e71fa17d1f424ea3f602c77d83fcee234be4e50137b1c1d5fe3f484a349f9771123285b05012fa5c7e87e9cf313a85a9ce775db7e0ea3)
(br 117
(k 8 12 0x2570d0df78887a5b094b87fa5c41a0e41d0e3bb7c3b8969a48498d2eef5aaec26e8d42c9b945859948bcad9e1a49b994849e32b6f90b091a2f0d78a0a85b7cee15f3fcdf4bcb48ba5a445bf058390742495c451721a80c8c848c18692b216bb88ad442d114066a16195c5d019685f1a5451398b94c2f8fa42cd28b9de1af177a8c1ddfe23e8d6f86f88894d0f5a85342a1c87a025da5c968752ee1a8792d46e0217680cb50f849dddeab)
(k 9 16 0x1e6c141d164bb1c6399e7892e37c3bde2971076fa1d6abb03f6025db1d161ccbb13ac74492eab060a0ee725d6210107739b063e4360ee71f6184813a84ba04a3885cad2e73419075db7c868e712b96a1aa2a5d021ce7b16a3b87f1027773b0493a568590199a5ce6ef518871165d97c4490f43bbc438872fb7c0ef0f8985f14d8c9fb0f24a8c9193f65687b7df611950492df28cf34050f21dde97558938be6f860c648d8f9271829f97c8ca4f1f12b418eadf7d91925a8d83a8c3b88d1befd21d1221e48df627f4189bf489a3e4d65640a34beab116232835d8973051f26a7ebec3ee4e48cfb43c4bb7dfb2b23e25cc18984954d87bcdf71939ac58f091163f52d1f50647d133ec7dc64e61f6c11f6cf1e641c650724c7e9192132b3ec4d4fd95b7ce697638e720e25a7d67a0c466129708925b073f9074392f20c2c507070d2ef4bad57639c19d165da1c7d8a640cfd2872d38b1c959197db7c0fd989ccee2128d11a69639191093f662e72350e890639982ed165f8984acce8d1be8794d79c65f650cbb23296bcdde97558b539ca2c146f90173cb4418bb3386fa0d013785a984b7a16df3b9a41073e9d4694188112d3a9f49988619d09859a4ee971de39cee465c611a4b897404bb73cb4fac101f4339a4def17791f1bf1925a7d11f4ad0782a326941b3c306320f1969fa82c5c63a6a82c7d1920260c3463a0e4bc451a424fb13598bc6160f14b4c3316a88c90923e85bc49fa13199a90b7e959233659685d9bf355acc478a0acf3497d46ff)))))
(k 8 14 0x10f2ec40505548a910e474fd20a7ed0481404fea55d87f0b53fa94879768755b9c30d52c71324645dc1481aad0e0e70327e414f2bb11f494834060639cb5939fd4ab70c37290147c9b91d99bfd562b224f4198bf51d1faa514a49de60bb8ebf557251520e7332651ae58791d18699cd42963a2966a92c048e89998a6a17d0152846d0f4054a73236bb1414cc9e4afd7389bb95190e73393987c3446493c961ef35a890a4ef3243011ce42e4e79a02156a90675061624c529de5f2787c948ca025040cb5597cc61efd1211fe49e5f3187925049d6e4f21858c749e32e57d82a4b79bddc8121e73c042dc92a02e73f8bb23ae745cfe0aaf)))))))
(br 90
(br 95
(br 122
(k 9 17 0x206e31caff072c0dc612e594848bb95fe611074b4d390a823c69a2e8e3468f18693a5348d276aa3fc81b8c86a1693bc4274e381a0e38c9d859ff410ba21681bc4e33693a49d0386ca53e38d0d20e86ca45054d93bfc3c69a86c2d7699025c9b61cf50d4293a2367146846ce42751a710d227493c3532f14191f49c309073ace24d24e5988da4ea191839c9e0e284611c4868714ec9dd7290fa1f469a148d8d93a25c8b7191f1531b78cfd3e12e498d34f9f4a9126a114227f1b47de2995dc1421aff13a42c5c45e5a94c1d2e0fe994a6364348693a4ca9b0b21b2975893a531b1d693c2c436461c51b49e5307236ffaa90d38c2a636146062148375cec4e89b86a6438ce240c869e2eb4fcfb4d09db884d89d1cce30742e9224eeb40e1b294f893a9a5d1ff2d13242c344f8ff1ff2721707499f5764b4a10738b886c8d2909fcc49fca4e227e578e73d494bb174b92920dd69d040dc74d98a5a2474d868a6cc439a4e548591c52f2d8ba35cab1083ca53642cc34b9524351a20e714e8349629737c6989d93c2c4ca468b89d4a67e1c5be2650d274589ce4f071279884695261252719cc0d0627454c94bece72709d93a3e43616d30f234e5247d2f12969cdc17da684c9ce616f212c4714ec0d3e2aed324221e2b4321b270879bc2c938438e7279b858c9e1a2847194c1d76ed)
(br 132
(br 114
(k 8 12 0x27ce24d912ff12534a740e66d50927127504a33d3e8694ec143fd1253822c671cc9a9f2b68692171a5c40dfe869c6a72889ac6c2636d9a9214c439a0ea1aab11a6bfc4fc7f98d174ba0ae338a3409a97468cb223254e87d0fa4d93b2113b113c8469454d13b114484fd3441d314fca224eff41d034d838d5f2753840e4e91d5498db450e4207a5198d352e8d098bfeaa4f90722e828c6975ba74e2d508b3893d5047fcd41cdc74d3684da2c40e4a7f1368325e4ed065362e4bd1720cc6714e9351c74d04bb8e6aa69c51ab1)
(br 93
(k 6 9 0x11b3fc3e91250c142861aed11241c894384491149ce2874b8d310a3e8b334d03439c53ed510a14d869f5264b8e34d4a6c3542b1077c35d613596bfc43d2149ddad512393c350e99)
(k 9 15 0x1055b8c149a749a9da2bcd36a87fc9e0a9b07798c4ec5dda274e33fe0a9707f31966234e60f2ed21a8d1d63fcd59398c7fc1536434769623bc719c51a630717fc152e21aaf26c4da141fc86a24619ed5e1dad5435364349d59c9c579aa868637f8ff71a5d326713a6089b21a97275da0d29712e716a8eb26c9d0eb4eb051a1db351c4938d5698ff4bc85321344993a4bc5c8d9a64b90d75a64869d6635881d6ff82a6c1cceb469629d1aa275622c4d53b4c63fe0a9723669896a1ac34b90d75a665620e93bb49d9fed52c48590d38e4e234d57f98c40d2776883a7f036a860a247146a1c869c646dde242d51aa58c360e4b50d7fa66aa830b116e77a5c46a2258c9ca692e93bfc58b8e5a5bc34ae32746c93a56ff2161c51ae38284da0cef10e1e443d54e76f7685b818cda8324c38a34b7a584990e588e26d07343a24b393a74536e229a92c9e42990a220d62063a6cc4e24b443a9a7112593a169990a5daa4bc609334acf6292c14684c97e5eed12e4cb544f483a474976ab21de929066d25e7da6ac61b0f21a235c630c819a67d6a83c93aed0d3398e3388e3434fab10fa3c893a747d38b5412f869f56246838a3449ce669941819f5aa51a681c4e64e90613538ce2734350a29a6d29b0d3eac438d0d28a344294d3e8a68fa513c925116468513ed352d38b56764d48d9fe4ec444e92386bb449d0390869d6e2222ca1a5c9a9279d9ccd326b0338b550e2351111a2353ac111b38cdaa111a1cdce0eb26cd5fe6a8734e90343ce71873f719c60a43c973ac348f3231061347161a06ff06b186d32690316669a0625d0335a1ca3a3e35b0ce2d516643a7461b8d329f)))
(br 127
(br 134
(k 8 13 0x7787d6aa84468ea2ecc24cc44061144fad526626e5e26e8a99908792647d0834ca5c127274ce5626576235ca89888729ec3d9d4458754b8f6d509b879769950d344b4e5889aa2529342c27ce5499ce4e1aa589328309b9f61677a4d77070c341477a654212e4f9a45da169923496a4eef13e46a9e2222c83234991d4236569687b1323aa0e4f590831a6aa5dcd420d372958bac24c9f08765a6cd21a5354684dca562c1)
(k 9 14 0x50983290c12a46d9d87543c838b8eb2ee6a24e5dc1ceb94ac44d883d04c14684b977074cc84538e23ac97418eb25c930934cd2e759a6563ac90a5ca98782649a831c4909527d5dc444d8c12b66091b98cd51a04b934eb2d13610ea91c4ba10ea9152389d44d9a65a7d1362c4e29d05116f56e6271aa84ad43a6d649a10343cc438cb4fa8d88b9411a4e87d4b927839272ec85c3e635d263350e210f38cc51a1c44c50e8941d3a11b0796b96224d42ec8d41c4da24b29acf52d098a34879e27d2c88d9a85451331206879f4db4d8c93d51457a1e5d9f418e7a3e89d1f68a27a959767da6a5c25c9b2884bcf4d21171d4e2971164f8bed6d2f4b94e514681c52e694e92b27c831c70f2ed33311260e275265061de738d8e530c499ce4e42d770790b540e29d236b2182695352d0d28d1a8991124cd34439354ccb421c8393a7429cc2608aa25ae54d4d28d2689b2a44690f4c93349d0f40c81a4e879775b4484caee0e235d65521e26e3526a4d164714ba0e2249d2228d30271759a67a224692642ca6a1c5525d071839d660cb44d92e46d0646d3e46d27728449431f465761a44c93e4995337879b48788fa36e543cc23890f09b8fb95828db68339d66312e4f9c42ec87a4e8da7ca218c87a6cd26d1363089f25ce212e4fc9c9b78964438a0a22bb4f827e234d4b4ea46aa449eb6505292c31b12da1c45d646c88a8327152bb83b94fb05))
(br 117
(k 9 14 0x152992221167d589331523622c4cd344dd627d7884ea664b0b10b06d87add3a29c9b1e2a90a92ea7c9d88843e9af110b116b78793e9d4c88d1112c4e68b8a92925e1f65210653c9c2b6755bc9438a4f434ec45cb03039a16b18a84c84f92d4d9f563159492909d4c91b2d14d21eb614f3108329e4f454eb962307142788c11379593e24e0c267a3955060f6555dbc66a28499948b7033a0eb2ef0839b8839389ca6e8b1ec9ba4e831f69b0b14e1e28329e4e106992366e2148d0998da4e8377cd422ca713683348b720e53a6cfb29588a7176df13250c155324f93af14184e9cb0353c9c50e4e9d84c93675a294b0d34320641ced4f071624c834cd2a70d393dbc5166b0b4f89f26576ef88c344d89b3e88d2843e83ecf67e9f0831caa746854cfd3e578d93726c45a5a0e25bcddca97099b94bb3d986a10b79487d07dadca4bb93838ca60e9f0e52a66e8d3985d8892354e6f94529e0f1111a2353ec116e618bb3d8851f53e2ed3221c8528a7b1453d9cceaa18691b0a98d84cc6e17372564955226616207255bc3c9e8fa2644c93e6986a7e2649f8dc9de2284c10ea87c2c4d90b34e1e729a442ceab70891a6771c61e41a6420d8238a34788836087d38a7d3b05)
(br 97
(k 9 15 0x978aa1a10ea126c86a6e9776c2c8c8d59289778919968b13c496a7e9734e2afb25269894cb50d3b5be51637070ed8385d2360a20b270b1368b18689fcddda46c2c94c1d2e076a248d6f86a9e35b93c2c6abec2c61b074d86aa3494a0a2c52983cb4484714b952ed06fc2c8f9130341d36184f120eb14b8b325ca2c1d430d3ace44ca3625c990ea6ad350d04bb2e1a0ce18e7e976abb6163b40fe4b9a67511a4c99e2b4915e698e30ced593c95f60e72712d93a7e972bc8bb4c59c6e0a24d1b10d4db7c1c5aa8690d28a7549b4c6a85ba173fa2a4e9783cac2662e1b47d12ed50975884bc9d330d12e25e1a6abb6161e239c9cd328a4fd531b24e8d8a98bce60a1531b0ed328e634c972646992eb186c9c88858dbe9b2a4c225a9726ca921ad358d14949119689746cd36a89b0e29776cc60e8309fc6e0a26f1b10d8dc9c69bb4368fa49e1af18593f0716a915414e7271156ab4df64b4ed0e245b544b46aa5a769e4e72712d949aa4fe0b1b838b712526271ab838a2d3f515315bc7c868989c5253692f2723622c436b2a28fad39184ca23451f62a0fb253b6622dd2f372524de220e329769118687d16f456ac1e069f0a98f871aa4938e39fa5e2e24e0e3274bb542c52e948714c5ab1727e93c15f60fa46d1aa911a48cfa26e7d8883ec448d98894cc4e29f16e21a6d93a6c0cb5b9ba521c446c45aa86a5e06e5)
(k 9 15 0x72c45052068389f82bb43690f1a660c0d070a13a8fb305074f9cdda0ea733eca442d629489740c25edb0f21e83ca5da41c83cac4ba0e96a4b0f06983b962228492b0450925608e37f82a7487a064fe2a1a49e9560a0ce2c66758c5433c14fa4153af10729c429cb24f43ed36e22da7172c644b43eb4d6278c55f625c678587334c9f0718295d4b622e58384ba74d305f494f269a7c829623889d88b9606d501ca7b27d422cde22a2949a5830587867414929634559658d0660b7e1625d230d2768cb46962c1818d53b529105276a1ca6da5f222609054443eca4c228a3ed352942d628309f3962258a9e0e48cb1982698d358d34589e260cd499a4615467b19a660bb51128e8793f4b77c3488883a067576885ac425e4e81bb495a1e14f0772c453a1d43a90f929ca7d2743ec1c2761e4f89d3a8b11d5cb0309f9392783a06ed9484c99c949d445a7e6993e959c46992f4ba7e0e2d31a73fa394d4a469dc4e593c6434d3f111160cf334fd2e1fc6793c2c242754fce54b89f3964e2532b222e569c1daa21e9914d1f49d85b55e3311da4e93b0c70b3ec8d8713064f054689906324daa3544cc35e30b049c556238d1a3c4e34cbec1a631c9d1a24b2751533059584d9f48b1163fa644d8e68d1053c6da8c9de3046a932b3b08638fa1c779e29326e0b1a6982ed77897b8c4c963297d94d12e27566d50b13ec540fb4d58c35e24544513a1c5aa6d0a131966235830d82c9c8a8936a91124b29132e37d82cd3ad578cc61e08d86a6e6ac5c24c8d0f6b33064f0f1175888d45c3d91b2782bedcaaf))))))
(br 101
(br 135
(k 9 15 0x992c44356224f233ba6c55a2a6aa948282c662608c182a1a937f877a4cab0ef49957151822ccc13bc154a24d130b1235e214a9d3c50d829fe26705a399c8587399860c1626274f19893129482b05fe774db7c7990d8288d9884dca434886d1ce3468fb05898ab1ca3be5a86a648593242dc655c141315051193a5e733f9314fd4d85896a622669a7338b56124150925ea08e38587d6a92911aab38cd528cc49ba2a728819e7276ac8438e4e1c67d0774d9de9d92a0a2ace372b0485a52232e5719aaa152a5c455e62760a0fe1fe4e9d21a6aa5c35512989114150d3552e738481a5cb112c50511aab0974e872c0d053eca4988b11168d8a86d82bc49487b8294d2132358c35360f393cdc44e07292529888b58c54e52521cd430509744e06d552adc4e85d4a89d5b84ea6c4487d8aade0a0713da74389422dcfa976a84b4535e31529b0d3ea6c3ccfe1e66d434f69d29a4358242d278aa55621e2415c74d07b829cb3d0da7989d5360a38c6d8a893a75ca2c52f1ee1b5910d82877c544ec1477c35661133d79c5c3d9669887b4ba2a4c5133cc3dace4f2d0e31ee4e22d2e4545747b313bb553249c44c733cce33ea5c1b69a16ee59e8b73ea2c8290b21715779154156e895293156c86bfc8c9ca8ac2c989aa3bd0b8a9cb1124e95c14445f643515294c182ccc789fe43478c560b1310d7fa0ae325a3562a4b46a9e327828f13fc7d88bcd1aaf)
(br 111
(k 8 14 0x49485c550521681a6c859373b50d81b0c989824660a86bfc4153185a060c18abed0318305528869e30b619194344494b057f90525c46682415e24922f510f182c9446d277691746ea37f14a2a52f37132769033fe42234993088d236997897dea40c98c2c85b0c81a16a522286a6252bfc5291a76bd6aa830952463889b60a74d23d4c312a44a2f0542dda1da9b3fd621dc8921a9b21a3060a5521a76860e0486c4e0a691da44e0af5468fb3fd0b1ec871054d8ff3ba343fced90a254a4347a986ed1867f9517aa34368d27691b9094242c1664f0560a95064547fcb4135fe44d366194b050c381a16ed09b899fe12ea161c34eb390aca65868984d986ed14d235366195e24e89a346195e9986bc616264a8bb4529324a55e4a53645c994a52e2cc973fc4dea2c490a954d27e12ab1266622c5832d13260c35ff2b)
(br 119
(k 8 13 0x49c9d0b216a507721e360ee4ba64a50feb11da8793c2417e6252bfc9991542d4a058b05060793a9fc6791c364e25a86a8dfe57d1c6a89786885a1cd512ab10ed3561686a355e09b0da8398846a8d12d57fce44d852d155e2833d07325d332d0ab398831d54649cfe5b89d282ab4bbb61212152a8caf15e12788a34993566260cb5ff2b1194b9155789728a2764eaf88852c8460cb5fe0a5398ab8aabc4454195896a762e13aa597a5c968997fc9e12f3)
(br 127
(k 8 13 0x8d946890c1225468d112d529482a5a4b66a869d42ab31296362344e91a89295461ec6d224a5356068311f11aab81bcc469622c48cb567e1ea989a63611b1b528a59ec4148da694b0379a9c4a9124c47b20a8911382a1ac1468164ee8d20a90a254a24e388fa3051b49cee8d0b160a54234a582a244e9aa52878a434d2632d4351a59959174bd2b3c44fd1a5287b232a56ac841ee7e2544aac48d60cb43f90e235120a726c7d3d51a355434d3d82560a8d6088923e7b1f6870f6a752c9de6af)
(br 87
(k 9 14 0x5290d60c1423846bd446bc5053b8899bc2c5291a3d616fb21642df71f1434ed5911a448ab60c4ca5828ed29455a35f717038de34d8594724a5bc2e0a1c7058f8b10713e9113047d1c51a1828d4a89d44c162e3550d14d5281c74d93c2c86a2a4ac5d62f52ccac50616282992962e304514c113b4195846913359bc2c939c60e6a152839c4c618e72760c7c89861284849c489a694a434ab60c5e0a08739c152909d4a616252993883baad1b171323060a4166e265054e8a50ca4ea6653277db944fd1516ef11e226b458a85bd16670514e4d478a351943bee3e4fc5594b464b794bd45b94125a7155896a32716ac262e2940ff41848892cd2d88889294b382a744c859a860ad522a3fb8c44982264b316cfe25b11414f114d82b54f75f111468a5235122346ac2446c44fe1425711aa73dd2c1cd323e8573550e41511468179ea7126c2ca9cf69714a242ed414b14e84c9ec454feb19485891b1578bee4ef3)
(k 8 12 0x4151f08d354fa356127a8f54149ba32a094303529052344490e4db5428606a58fb94425134b887274f58186aa5e4e49d038fbcc4fc72c5c274f19fbcd1644c7aa134f1e6396120e389bcca79862fb95eb3f18613f61a1275396161d6272f4b92f0892966e38cf3424a541c7c728d584835bcc4c9e650434bce12e31c70b9f8e597a5c3d4831eae3132395094bb0c8684cb94837ac8e161d41ccea978989d25c82bd45be82589c709799fe4e11a76cfc78a2698a2c4d94a9d0792324c62a76cfcbe12ec33fd1c141718f53fc9e7e13f98a95098fa0c9f9278484ec9d3f7abcc7a894a5c869aa4ec8e4e10f0910ef505f4bb0c6a897718a7278e3354ff279f8264ee9ec241952e19532c311a48c714cbd65e14b27142a0c244694b318fb9606b7))))))
(br 97
(br 89
(k 8 12 0x4acde10e418eb290713a906d50eae39f8849c442e1a6a8d542ce727067858e31b129436160d305212d538bad3f070fb112979584d49f4cc34264979593e4dc4c9ab1372c144f8e34a5ca1e26727ce5528508e32982bee4eaf10520e4fe0b2b1da869d52e2947da0b2b57b9c5344f85541cd53214a9492b76c4dea086c9cff1b04ac9ce6284951433d0959bbb63622e89a366d7888d8698ba26891427586ce60a252f50e20e2609b6730513982a2226e532d0e60ea9b9491912637aa636ed09f8291b7689b4c85526c949da713ac360edf)
(br 77
(k 8 12 0x3eca4754bc2c25e1727075395471f10d1173927c3061a6ab963f03146434d581871a52959bd2f10536a5a415c60be7520dab3f4b871b54869ab034fc1c838989c4952942560ac193a0611a7144c38846cccbe435052ccac4160e414b1294d5a5a0c90a0a227219692120c31907949c513869d494888d2e564ae421c64e40e26e54bbfc83a067192740e1a2070d7f88d4b4ed12e8187145897c0d0769c3482a1a38d0d839137f99e723fc86896d2dfe9721ad395b9c7aa5a4b5030ce3a90707768f51139cc150302f9d4832a927338418eb294465b07093ce60ac18692146444e730514790a660ce8920a469293aa5c958431d65307a8844e730560c34998c14668683a564ad3989cb5fe41420e2a1c48386c2c3e91a86c4de2df)
(br 80
(k 9 14 0x34c434ed3ba8c3b90749b7c34e1a76886c4c829db076fa1c0eea3448df47c86a0a7693f6ac1d0eb71be7f824dff2d3b45bc347f8716f9de264850d1b4a90e277839290a2aa4bf0725aff7d88290796cfc60a1286929514c196bfdc6970849c4a912948516163199689598c9aa0a7184bfd2e25c424f51aa94c1e3ed35b9074341c4b716e5586a64a514a1bd352ec1452843c6deaed6fa0c41886c9c96c65c63fd0b212718387712e82b8c34cef077388293776a0c86a163b42950649ca60e20c89a3e524954360e55829ddbe044dbf0d82a2471a5c829136f89912d869c7058f871c7e0e835baec4250b7d90941469bec829da4cc2e3e0436572785a0d6e41476a172b6f8a50ead521243616990ea3e84b95d1f38ce247d1b54c15fe43496a1a992945d9294b5be4648ca17297587d152ff12a734364e1c49faa6370525a8490914b190a59ea8aa0c163627aa2c6c84c9e1a1c4b749e52ed09740e325b885548359347193b560e9f)
(k 9 15 0x22c4c94abb0fe12f49e1a7f0fea55dadc0bf3f8b90d257057390d3550583829b2172a344d4add364e8cb549f8a8cce268cc144cc34c9ce260a430d7fa5c5290d4ca0a049df74d90a1a99415caaf0ed414fe6f82c61a37dda5f07b7fb8d2e43486ac55e1112e90d0bb2d58bfc416821a55588982df418a697471c141c4ee71a343d886a5a7194ac41470d8b85053258bd444983058f8b1416264c482b0488bac534eba8cad137f9294c43fd1ac10ee7fa52b17d8829c44bac4c171abdca05f769c494ac4414d24b562ff105718ed12f2d2a4d383b9c8692d8291310f0776821a871de27053fd078887758b7d761822527775c7c9b9824a4c193bec8ab8c95b7c968968bf313ad3212e3f91b111c67124e8c88fc24eec182bfc1be793060a49c61769411da86c44c18589692746e0b4126284c44c14692944446d0e50d2d94bb48d8f20ae5b25e7f0538c1d3e95))))
(br 93
(br 83
(k 9 14 0x3ac127839f5e6ff2ac79a0e107077fa1c3c5d67f83bd1f1f5e217556eb3fe7a3ac83a1cab0fa41d2aff969a41d70d448e33e86996e7d4f826a1a79214518f67d1ce28689bc4f68943807d83bfd531109f3e883bfd0e611d65ba84ba27c7ab8c4f43ec667e465d61fe0e1fd3eff222ab0da3ebc4d3051074f9562dcd2254a924e7a90d838827911b7384c67e426e31b4360e7143bb4435122260e20e872dcfa1ce8f9e61ec9f1ce69a1e0e7d84884c7c3cd125b888cfd0e4fc1dd623286a249095b232e3939f438cfa9f1523e93d22679c6479907073889fc651b1f48c9b493c3512877fb5483881a3689bfce38293d3b6120e33567643c1c7690e7195703232ff09bc5483bb469bd5163b469bd424eff3ea1cf23546a9f51251988ef16f032530727a76aac9387f9e9caff13d8383ccfe31cf5fed59088b1de7d24289788850f25d08fa4f2938e0683894a333d7f8f138c8ca7aff829b48ca4224f3d949299288fa36759fe93dc60a3fdca7d09ea0a6d8dbb542a5)
(br 89
(k 8 11 0x264ef0717384c9c60e3b49977a7c0fe734f92741c9f3b446d0d93a65bef510987886a65de3c50d10541d0d33a65be43d2741c83c2c434d587a0e7109986bbd3eeb0d579a12232f31aa86c253e42c2227184b54268769852a1ab0938a7e0e10776b544ee0f0d73a1c939a6839057390724f056f9de39d0b20a38e4b0f25271c1c232871de1e21c83839de6da687f34c1431b82b7ce70871fc9a37c9f242879b9294150707236ef9e8871be77cc44ddde73c84779be73a85daa5)
(k 9 14 0x4c90d7f882a4a7f52b9c20a4b9f612505057a87acc50952adc2129f1d696aace221d5220e779caeb3fc7789f1ce0e4dd1312eef0f34f8f343c1dff2d348871bef512e2f9c627c8783bfc41d523fc3ba5683cb4d311075a270b34bc60a20d0720a0f65586a0eeb24ef50ef25b0721a96a12e7399fc0779ce5b077f9077a8ef0e70775a7c39ca99be838f8869417ab7e263d5051ea849ff4d2623fe8222641bfe232d2230d83a1d3221adf0e7262ef13143a1b0738c2442c4dce6714f9312831308738c1dbef5768df1c61ce0e77839c1dce4bc2444ce34c4970714f92e252799f4ff079683ec1e1aff0734f8a0a5b070be977f83bc4c91a2a5343fcee5b076fbd41fe868e7073bd3e41cef4bbad629516e216b78292d43562083d361ab11c61c7235b9ce2ddde1ca86ac416e5186bb60e738483bce74cd348290d4b5325890d1df2d4253f0721a24f07232464a983a7e0a41d0d589f5fe25c589051525f12393952859cd3f0711f829fe264b18989f3b49907396ac60edf0fa2e878a1a1b5c67f20d324347d589130739689697e530776addea4b46f96e1dd074fc340e7074f8ef4b96e991371ddbe0be39c1d3e10d43cdf3dc4c39c1d6f0525a21a39c1d3e4b494c352e5bac5d625290c941de3e899c672c144a64a0c60a1e65bc65ca42cf10b775a27293d48f8b789a0e27cdf2de6e1d6777891371c14db5d16e6f90b20b0f3fe5639c7aadcff8f8ff252f53960e424f17793b3fc8f9fef5395c74d21239e0a43e6e39c4150939ade3e7f8b734c8d9fee509f8c8729ccff3f8e55bc160e2329727c838837f91f739fc47e0a84addc73d10b9091921e81c866e2326d1ce77c863640c95c3c5bc4c0cb133f96f0794bb54aa1)))
(br 105
(br 83
(k 9 15 0xef41c4350546abc58a0e82bac44d1b4351af51053ed073f91258a948b882a53398386aa942953a425136ac1cfe1aa3ed05529d7172222c458a96528288ba0b133adab079f88d10975ac40ae31a84b18d93a1d7073edaaa5136758d52847da0eb152ce63e08776c249d1da4451a58c348394a29483a1e26435d6d577a0c47daa2ae0605177c34455f6d593894c9d1511f49e524ec0d055286a93652c7c7695611143c5443a9636ef0d5918d52ae3e58443cf636e784826c5f7689d48e0a2754b1f7a9110cf2303ec44f586a0b270d2445367a8ab3551184c7dd69f0a520aeb2be4e2bc9b3d44696211a9b6acc482a22893ac4a5f64a60682a963e1aa7d156869ab0910d469626aabc235aa2acd5898d584bac7da0a81a962e22ea521ab113b1110d2764f0514a0fa8d1311f67e8788896c4c9fa32eb296a58b8468933e86143c9e0ad583b9441dea1631f7585890e234b1579eb1522e8fbac58a963645c52bbc11a5f2963ef529e8fbad561237a91f52c0d0708d2264f0511f27dd7114e849d4b190fe0fab193c55052322347d90921529291bc94c7dd7071438b92707d14a6da6cbd2d83c25aaf3)
(br 87
(k 8 13 0x469da86a25153ac7a8fb22b0f4c89f76cc422afb948eb829c4252fb988ef3ec42d3e879de2a75ac41eb130f594becf63cc99448b1355d61cb130e684bbc24e87948e6fb52a843acce19e72212eb4f8991f729415ca4168e27f05445157989f1aa8699c8abcdde2529cbac455da82a53470ab339293d9de1e4450521e88a0a9d1624990f3ed133dca4a6a5282c344251579b564e4352b20a424b31321a1df4d455da4ad3f4560b0f73a6c39443dda950e56aa850e21c0ce513990f7693a89528969157686d4552d41494a6eed3990520b274e86d3b53d1edab0f0e61f6859ccd520a888f69d93b95322546a9de7f084c6dde053b0a62849cc84b561e1351b4347aa1b0b142571ded593a1d3eb3)
(k 9 14 0x21286bac3cc84bb50eab10941c6ac3d4a43c424aea0a9456e1f1104a9a62651d0f84bb42861a838a587b550eb321e2ae1222ad53389d43479b560e454455ab3544455c242c48d1d64f0d1aa144991d623073b87692788a74769354451b0d09ca4f1926315445f6839e6d543a6c4255607787a644146ac1c559216ac261e8720a83876b561ea559890c4c1c5216ac24456261ab098f9de7722683a0a3bc4d5de82c4e1b3912744e0a4b419dab3183cac82889c1442c255641c4ec1445626ed94907226166a6cee12ed41491a0e4250733ac61b0f4db9c14d3bac4e67593d49c928ed949aafb21b092563bbad424c5270778dbac768ed8681c69e87085268fe77398d593c25660ee2b9b4528aeed131469daab252425da1832782c35360e6ed0e69508743d0b84acc3550d9190d354ab8f90d2223090938c7e0a494ab35491c344945f6aa1b4381a6dce455112ac8aa22d518226a97d3696918c19dc34142d5939278a93b4c61ea50b19a85c64e9b88bac88850c7dda14a4a966ed8d88d23eed2cc9555849e6a97ac493a5eed86c25de9f1d60e527ce7093d63e109768eb869d6261caa52c47aca43f9214a52d43ce543b560e3d481a1e89a127a8f5839cc3d5da58c340fa52c0d0789b5506b7)))
(br 96
(br 77
(k 9 13 0x2bde6e32424abfc7fb943be1211379addc644cdf0d2ef24e77c261a424849094fc35ff3511f81a1e839fe087adcdf949c67d8a90313e7db7c4e956ef15694c3e4aa502dde67d2964b879b8c4abfe4f0996929256879f442dde87a764a0b737cfb292ae2a3fcef2064261e515091f5df4d087adcfb2986ac42da348b737d4a6d948879be8d558294b30f2dc899062961edf4e90f28a9f1be8d0e589a3e0e24e626af1513ca7e1e27e0e10687c9c4a52741a4aeb44dbe698688d093a1ea53690f3951b6d11a4fc344f894c34d2469c48f91f21cdf2a90f27e129510d3483b92eaf46c4dff0522642c79c4d6e415be42c4fc25de24ef383841e4e3ce3e8990925b1387adcdf2168794b43e12ef4e8fb1bf131bf0316e6f839c9d3f070659386916e6589c3e52226af3bcdf1de5796e455294b521898b721496a569784c3d5652d0344caf039a7e4f0709f52c34a0e4e89b7c49d3e91bbc15440e7241cefa89a64e5442ad262613b4bca34925f3d12725ce34d84c3e1aed)
(k 8 13 0xd2ff9aa5cb72bc7f93e4b4eb5b87f90775a7c86a1221a8775adc4386d26e5d4fabe0a1ed0b07520d6e4f83abbc86adc49dde9f43c243bd135b9e64fabdda116418fe779b42367f36cf44a4779ce4eed09725327769c64f8ed7987d72abc3b61283a0a24e839b90b226972264f4ed93a0e5271add4aa10e675a121dc931f63ba7d5e0e6ef3ac869ca79a0aff1e643a0a415d621c9a8e7829cc829c6129f1fe38e1279909a089ac3439a1277256465fefb82abd1a43441e7679c2477a0eeb1177f831c35de3fc72ca5f639439a52ff718465297d92771cb477c55e6af58a5475824e9f43dcf090f393871838349272aa4c1a4e29f6fbac2564e24ef312a9f8d84247f93a7ce686abe0a28485a5c4f89f43dce2369f13f4cd2e51a1ddf090ef44abddab3))
(k 8 16 0x1070910620c9fa0f0f4383ca3e9f93f0324a3bd132268390c3c3eb954a44c87a949757887c4c898e58c872a1e4f9f61b0724a9690f27e1aef75a841cb275291549e121de9f24e83b95d6a70714ac9f20c93c4c92a26eb84825a9fce49fcac9f12338b95d62be272715f1f8287592e7539471a273f20aaf12b57b9c95a523acbc5195f1f85851e46eb133989d620d0e13f5192f312968a90d9cbaceb0b7789f22c939060e32fc9c71cfdca970754a4e61d626eb8382fcfc2fcbc9cc7c8fa0c71a0e8fb9447cfa47e1220c71369164944fcbe753ca7e069b)))))))
(br 82
(br 96
(br 80
(br 118
(k 8 14 0x47d2ba2a82658487eaad378e9071e48190349e268b996535d0e747d230ea8f23e9190f45c3aadcdf95aae12216e741c44d1741dfb3710f34cea8f1ce7e8fd87aae3a23afd17693c1c1cd6e6f9274fc0c3f4ca49e461169e4fc3e534927a47c879bf2b21f3d84a4a8e91f2baaac9c9da4f3d10b43eb3251fb1d9b89ba4f050cf2bc9f49cfd9b8fd65cf51d085c9c77a8c963640d070c38390743d6f3b21e83c742ecdf878b781c4c7da0e41a2621f4d555de41dbe9bc9e526d26e89865236368bb32924899de22677b9d0f4793d28a6555a36518484ba4f0f7d843dbe4fa344fb4c9b2269bade0621c95a3e779f67512b739f687a3ca1a3ea7c6e1721)
(br 126
(k 9 15 0x22f290e34a5767d2524a5766522e1fe7d17665496821d4298ef1707773b0c1dd0738d372ea2d2515e14583b9c57cdce612f4b26c83aedfe7d8e8839ded32164762f3724e92865458653fc6595cfb0f20e49e2e49e1efb94d245464a13f1b4de7a43d1724e479c61f5ff19a68ff38c9b9c75d8e8478779cd6e8325e9391d49e6e9ea4a9f20e3b8b73bd0638d3745aee8234c779fe7320e779febb0835b95e4fc9c3bd3e1f4c35bd2c43d6e3bc77a1f254fa6e526d08b8e632073194960a3bc32d2f0f1f66184ace65d84a7c3bcc64ad0782aee822bc8b45c83b0c43d5e7790c778ff4b8c34fd2e529520a3ed178c88b137a49f63a40c9741cff3ec57a7b1713738d6e21ee3579fe7da0b9434d2308371b9ca220c9f22e93cac32aee820af2edc624f3792b9cff13f23c7f5b8e74dd5f17299370bb8da26ef2025d91b7788daed1d71b9c3288f2bce6818654bc5d1638c7195f2745c2ec9795a26ff0ff46e5647480c8d1b71b9d8735)
(br 142
(k 8 15 0x2ac8f1567185baac57a1ee384bcc5b89f2dcaf1275799e30d6f291279ba171b1178c845b3e168f3691b2ac85a3e8791b2ac8f8ba2dcb050e333e464d471c2c1f51790ade6e2174524299a3c8ba1299aac85a66e373c042ed9e4f861c9d0f22ed308b67893c24c34fc6cae06369a5c8498608f9d47f18d15273eadc85a1242c85c9d869f39869c2436a2c4ddd61d5a6c347818e4e9711ec317630c9b9f64eb771c1c26aa4a429c9451a2e91b43d4b26e73ce49b9cebb3690b1dce326e6654c9350c839c6bb0be26b96822bc974d519197278b865a4232ce79a8839c6e7a494436885a492765d06124dca58eb9ba3c8c893c7d359babc2355ee724245c759a93697618c30cb38e9693abc3f9ca971194b91949cfebb26cfaff)
(k 9 15 0x37cfe6521424ecb1de6a49d190fb938fb8fd148cbfd2a093cdd013b8c337d0633cdf65cd67a5d24e8da0657a121ccaf6191733c8fa26e71e680bfd160a64d9cc6526e80a26776f8cb11ec30e6af08b13e739bd752a8d19632dfe45d0f16f034792946c2eceb6795e24e835bcdc8f9ce87a360cb93d35ff0916e57c5ca60799cd3f2740c3ce4eaf7d889a02ff13e2ed5e11aff67cdc5799f1711b4fc1c2366e85b9d163fc4693685a3c8da4e46c9ec9e0e9f22e7390b39a4e49d76af1279488f9dc8d2068f20e6eb76193916e5864e42d172164dc7d1e137277fd348f84fd05390ee41ade6e47c85c1c5dc4e535d16e20cc39384190f49c9cb79b88bcd51e32c20e867f09f41997278dcf5be6d03b9c60eecf9b87738dfe839451a13982a82ff13e678ff42d5f3727b0736882d7414d1a1cc7f9b6823fe02404ff90d342bcb736cf62e046a7b0593905485fe9f09ba2e137a6c164e734684864f4d4f4daaf7d92345c839ff210e62dcaf71c64fae5))))
(br 77
(k 9 16 0x11f27c76bbc7ea123f51d4eb3c89a5e1fe0e3f4ed7790110185a26fd3b43b626275e70967a5c4f8e56791e1e6b7718a5c75fe3cd0347c1cd294fc1c535293e893ca5faef0733e8738491f42d0745b3d063f51d1ca7ea2c838a6c75fec319e959e619e598e8cf729f52f1907f22dfa848e31317eca64a13b1d6f8909be652049d7690922c3fc8f8eb7c4e91eed4688b37ceb1da32ca444e3a7ebfce33c865164514748e86523dfa8b37c44d9e19c59a68812565238c43a16a6cccdf8a9ca20c7999f1332e3a7d04562665948cf3cc6524a959653a1945947bb52f0f21e3cca38af29779be41c7f1ccdf21697678cf27c4fa3ce346907202ff7292927610b3ca7e5307093c8e9a9d94727d0f94bbc458e68790143d2ecf7e90f09f8aa1eef12e44e1ecf76bec048d029787bf48f99e25dfe25e1f1d84887b3c43dfa977d87db3cef0653f8ce194594bc3dda11f81a1eed1337fa1f1d6faac9492547843c5168297c4ddb091dafb22687bf59e25e79c24fb145799f40cf478a91549e1e15c970513988732d148793e8f256ab84bb44f894d1c55a5e5621e1efd7783ecbd29252fd13a4785f23d0e22d0967c760ed3097a793e1cc39c9c61c0e3e16e1452f090b74e91e8b05bcad0692a26ed8789489f76a1c949f66192776c2c809da7da760e34c69c3c41a1eeb49c1e641d4cda42c85995022ac499d69d2cc2469bec8fa1e83a2c8793343e26252288d3a1a064eed678ab127a693afb0873c90727c87a1d1a4ba2c4bb0dfe25283087bfe4e43d018fa3420e522acb247d2544c9393f4340bb449d064090120c41c9c2ac9722693a0ea7252ca743688313a9723eab2cc75bf05)
(br 101
(k 9 14 0x93a2a76a8c3cdde7e8ed252fd4892aaf06fc14ed859de45d0f7ea3c5793e394ed09f778af67bf4ee5345793efd878af27c30d3efd0579bf273fcda7690f24e879fe9f7e9de0a7924e4248b7e846616a308ba8e0b2713e45c3d9e21245a2efd04fc542768e4fc9d46fb43dde47485bec196165849a8db3d93c15be8301f4657ea02a3679036f8ff11d7fb0c2bcff23dfb178c8f308bc655ee522e93bf445d3b47c55f6534818af93bf4479c71507d579be19cdf47c761e23645d0f9b893a2e87cdd2a266899871743d1eaf04dceeaf898ed93b3c30c79a028b9a8c34788da0693c644fa1f414e52aff23a1b48193885a6a6547893a3a50e728110132cd4ee20d0f27d2adf82a348e8fd478809dc479153ba8dde424ed07da34fd3bc3c47a8d9e266798f37d9da8d1f645cef76a3d5e4747791a8f6faac84929395f633d178290943e3a19e879bf051be32bb44a93a37e3a37c485be65768e61621f01117819f71922e6fa1e7dc543ecf390bb41f5e71d0cf2268eb7d0f3b88b9be87cdd2b054690b07372bece31864a53721c5c464999de3a859017d8951dc49e46a0a3a7d89b3c38cb24a90b24f297d857a9f2923a53e52e323a89cdd1644ca0a7449e832926681a2737216a6a821454d8e853dcb4194b8cfb0f7e8954f48d246879f449e2e91894ccd2387bf413749ceefb8aa1684bb5de97)
(br 71
(br 130
(k 9 14 0x13f11f44cee8cccc328b73f4ee282598388eccceb8ccdc9f9a6758ed0b24ac2499b0d2e4647db4d0a1db458acac42cb734cda19e8bc6467a0f0b23eb7728fd2165ba0242cb7489b4809014689dc5cff44c8bcddfb35328729194d6568d26e3fe5683bf4914a8ff10b3f5f6e72323fd077e90785b0c4763244d1d7e9354de16cf16f4de667591f81adc73a0e8fb4cb27311baf9175b87598761858ff0598ea2cc38c8eb11a8ca17173b4469ce7fb0e5639c9fb3c1fd6e4d55f17042c663a2dd3a8b2169ab7c46b0e2611d85a8c4761644d6e69a2ced37c3b4b24ab0e0e34c89c2c839ce7fc65f73920e8b8df858cf45dfa40d0b23292a3afd11d859faaf12b7eb0c898af6181666f3339addce22d030ca4a8b72c9cc76a8c729da1663a42dfac34b88ec6489add5611340c3d012729b9f661b94879029546885a3acf1098f87523626e72529ca3b0743da74f0c337ceb418eb8c93729681c949520dfa206835b84dd46810929546873cac30d3bb6a7a53e4a1cf6f19c9a4ac7da69f)
(br 118
(k 8 13 0x8140c7e8df81d0440d6e06395c254f2bc5bc4d2e1b49cabc9f4685910341474909028d55c3c14661c550327a8793f0946841a270f227035b88793b4f6361227399c25de1d49f0caaf20ea385825994512126d0ca8122a4cd2e13f3181965fae72068789ccee2a13183a1e8bc54738af8bc861644d0f21f2112b9894789c55de20489a2e87832a062b612c48a89f818c34b965fafb11f84a26859f644e1e1f6cf216486064251d89b9ca4a421448d3eca70fa788fc24fb1ce8fc0c9dc3e7a33c44dfa84bbc4f96f0f216e79590310f0b1fa7db3c84a0621e16e71137e94784bbc5bc3ccad3)
(k 9 15 0x77c5c77d6445c32c2df63bc4f676a6addce3ed074ad0f535a62064edf74d1f72929b2b43e327d22e1250f27c9d90f3be2e85a0445d3b4e5023ecd343c9f24a56b225f09206465f73ba68df2564fc249c93f034066a8d2067f845d6f3d16e7d24245e2a8d8788fadc46c5c8b839a0c973ec1e32485151154a4fa4851546c2c9487d4f62f197db942de027f82128383ade1e2dc38ed214d07282e35183ec5d1b0b738830ab7591387bfc4ddd6879ce10951cfc61bac22d3f0f41852e2ee54bc1e3214fa99466794f504cf3e8a31d48547d8623416692cf84c1da71d080995160ae658b917a091d3940e71d8387340e2e831caab20e7f9138b884bbcff45e5622e598e91341d1772a5e324247f22c9f0fa5793e8d14b45a12ab106474ff44d1642ca9a6671d961240c328d6e3a7a5e1e0ef39c6c9d9572514717075398164a273578754044ed334dca240919504b31d519f422b1b4188ed2c8bc5546505199985b9573b3fe060a2af2adc68b26695a2e4bd2b26a75236818e73b25717b188bcae9ac3738ef43ccf23a779038791d83a268b27689889d065687841d9e598e9f4878cf8994d21dde2571d83c24257414a42cc760ec3698164e64fc5440e771920e4adce67c2c5154f89887d6487d064a536332f2327793725e1e194b183ca4a791518655c0caba96819ce7689c5df6fd)))
(k 9 13 0xef39e12618e37dc643ba56839c60f34b8f233c418f33cbbebb2915e679ce205df4d8c9f489869c25de5654d7d867d660e15e4fcec406774d20680cd66e37ca333caf27e361fca325c79abdc68d02bd377d9c68d8a8493cc7ddb4839f694d7632e511f3ed5e24f0b679ce6f8df045c2d76cf0c6af27e6e39c4f9e5fe49d2b0c328dce69c7c93853858e78ccdc8118613e798f893c65f6ffa684fcd5195048ca830709f13f37a0bec33c9f9ba0c95a3241849e5741465ff4d26a8c84fc9e823946fa7e36464879ca30cdf4fd05fe7925627ca626e7fa4e9f2bdf62bc9f6fa051b0513e49d0f45d9e27c87abc30e0a4150f4bbfc5d93e6184bb0c82aeceee795830d2eff141878bb14cc382abc6985dc64fa2bcbb29b3e260fe51b9c9ba4e0ff05409371632987a7c9b92b1cf19a69158b9454de0a43cb194abc1dd198a90127caf399454dd2ecf7d8849f67310214ce6d321e4a5f6454959cdceaf08d20ce7939151297dc9ce732845d07193ece739a8c48d1780a1e22e409ff4d22f3795a5c253194b87573895d0494c6467995a6bb779154c48aa344f89b9fe9731a2e11622cb284aed0e1cc69aed9f410fb12b4b93ec3a28972ec4b93f2b49e83051764f88b4b9a625d8634c61a5d6329838918b19494187894c65fe971462334d5d84bc644b8ff353a95912784d053543b9c7d92725e1e4048cd3487a368773abdc6fd)))))
(br 97
(br 115
(br 130
(k 8 13 0x8f26c4291e4d91b34c972ccac224623689b34cb226d531d1a69392747dbe34c7f37ca98da0c3f8ee46d4ebb12e5787f91e6fa5cea22c9fa5c93a3e8db7d061dc4ac6441d2b7f9befd1c6b75da8420c6711a776f8b35784a9dc8329e3637d1f398770fe54a548ca368ea9dfe29d1f2322363aff126458d6af12a7f71899a56fd0fd46e563f66a7f2268fa6681adca6b4d1e9104795271c5d1316e47c7e6623e7308fa2d365b88d244899aa3c11b1357b8e2b0108f2869b9c7391524d51b010fe6995f2b8b9374ac7eb8e362726d2569ca36264ac3bd2c1fd4e34d0a3fd274d9b4579134daa63af1)
(k 9 16 0x839f73b45c4889b33a2e8d102246818088f13647ced1b3c4da177070cefb3c45bc04fa4042daba4067b3b106488e380c5d1b591f6719e20e38bc067a256489e2112226768f38e031746cd4838af7d9660fa1651ab116e8ca444d96e2891b014783fbec5d9162ecfe57c05c611a54c5de34d0a1a548371901928a2cbc4192adf095839454950271c264641c57acc19451aca0415f3b7d8df1a72f83a3cf115e2be4e8392f4fe46e38a8a916481125409527516649d06254a90a2819dd042c9521ff271c73f41859538b10e3a1a452b4d8c9071594887f11576e30a09fcaf4a89547cae361bf3b4cc57cad1b057acca7a9e722cc2bd4f4f8081cd5eb323e56f18bbf40ee3f8be33dc5374bc81a0e51613414084e55efb41d0922a92a430347883a9c44a728f8d88ccdc41e6e5125648857bed0740ca28fa69072cc81cdc3f8ce29c9b15e6fd4c57cdca28110620d4f1b08112b3ed079c944ce41cfd34d0616e69c24fd0cf1948a3e7611983cdc50c6c136972f8953f90924afd6fa048c9f6263154860613940c551946dfa14d554a34784a3ceaed1429b91e0daa1718a5937017886d1e4449223c89b50891224792bdc47e8fe1653654d05fe1c6fd09b789c68fc04479c7071422347f5391e28c2fb7c674dbfca23c4e346c50923090a19ec1c4ac893c48f38c9bb4a7a51c048fa3646dfa2127f3f49b8086f91b51a3e0e519d91f1427885f1fdc638e36fd08f9991f5194547dbf0112e69a366f88f518df46cef071422aa6d525212a426cee484fe47daca226c8f1363f91f6b27f654088f24e6fa6e9a2327ea3c51a4e4ad4328701273136fa6ee2ff3a854b7c579be54c04958a783c6ce3296234a59fe6a26aa0a3c4adbe57acca7a32a77ebc62f1d))
(br 111
(k 9 16 0x2dced1da205fa42c2c8b8ac2754a51740bf5961023d636cb468b710948616ed20e2c34549445ce50232d1741e52fd50c8c449360fe4d9e63a21683a6f1d4949b9972746d3e5d90947c42e3a0cf2746e7a46d277691a2edfa591fe8d8f26d0ed4f636a941883139769fa772522de6e15cb7418671dc93a2e7f226b732acc7ea164f4fe226fd42c7f4ba3d221338ba3e73139858fe44d0b4b93726e672bd1a8f23aff1371074dd533d41824e2ecb23d1b1b8085ba4493a7c44d0794aec2dcf641c9b3c8458f6bb32865c5d372165bc7c51539859fb0739891a369f2448fc047696e7eaecef491271fe774f4ba194731dd1a48d2545d137ecd4a285d9dcaa4691341dfa9522685a2e8f841adc57c9e6e27b39235277f90b20efd0834fa6c47d133b93641ade5242c8d8d9b543051177e846c14fd4184693936c149c8418ef3982bf6262353523b0b080a5c838589720e2efd28e475151358ba370546cdc1631d859054751a11c8313945a5dfb13478f50f58b841add2724e7f36c140f63f906a98294b4d6031d2460ff2b13989a4452cef011261e4fe838bbf5662031d10112f2b7e895a0cabc063b0b12b4e5ea2726d8285b9d44e4ea82a5c7fa0a837e83c9dcb72664fe8a978fe978ec4d36f1)
(br 127
(br 130
(k 8 15 0x23693a34a94fb2c9392e9b0e54dd1a418e31fd2e8f23a4187f4f883c9d761fc29a34e372a9c1174652f4d10638d2efd4a88c9fa27b173fa0c3fa5d1e23e8cd3450d0793bf49ca34938b31d03fa5e7a28683c9c3fc7d19a68974f5fa4f4729351b5125299b8d4e911d611e53c7c29c8f46c5c549371d9985396e370108344dfa468af1012251b3746e6a25c4bc4d3645c7ac6d1d53bc4464fd4889127a83458235d69112a3f52736aed4e22c9b2568d8cb41e4efd23645a353e23449cc629dfa46a447e91a9f24e1ed4ebb5788c86d93a7a8e98c9b23a50d0793a5644d072dbf52ea1)
(k 9 14 0x22caf9ec8423642f50af85a6a2ec9f0f29725231abe4f1d2362869a45d4d46828a2e8d1763ad0620cbb318838bcf41029717675a7e833e84ac8331a045483fa0ccb29e425146d35aa284831364794b4fd0653a5c9b9374b94223d062452945ca153bac8b881102a74182c65971a9d2e15e8150c9e3a0a3410cb28d3453c5c29d3e5d8af2ed2aa117614f298d85da9e4e83084c9c3fcfd065392a1c6950b2a72d87940c719364191e53cfdea977ec644f814e91a6c9e121359fa5caf7a88ba344869a8babc8993526b398ba1227e9b90a5c4f44a83fa24e353d36132772bec90a3212280844a3c18cd2a78ba366a4d49b25721063408a2204fb19a6890a328bd7420e2e8d0419dcda4ac838b840d76334d7a88da2e4fd2e8f256256978ca6c0bba6c651746e568309c9068fa0c4c41a6a1fcaf9c89153e364e626252818ca9dfa4dcaf12b46506214ee970af2390658d3f4b8978994b1470b15e75947351358ba366e8f24e226aba4e6709cc4e7e44eae939d52e9b2964d89b1d68d9dc8cc9e5225cada35271d693a971923649d4ba19fe2e20457a367729a8d2872731a9e3af1))
(br 131
(k 9 14 0x40c4fd071923e2ec832467f051d648c9fa0d76a10be1ab1f41b4c8291a2327da46061aa47e3b19415d60f30520a38d6e3b6324bdfaa15d836a3e2fc6c9c9fa7a91718e3a10b1d2fa0422ea18e88120d7647522d569a9c7e8d5818fd1aabb475a60d569a0c4763282a6c4a4d58ca0aa720a1b6524663a4847d1e494a3a81538b14a93714f475fb29355425f9f87727e475a63f5765f0f5454be2edaa9526c338c66993f1768eb4cbe4fc8cc248e87d204ce31b4daaa797a5c90a3a1fa4dd1b38ca6b54a28d1fa354fd8188d3f636474fd4264ea19187e8e38e9aa5110a6a8e646c8a90a54cfd1683212970e38491b768a7255fa215aaa18c94d1fb2928c1e6520a733ca5fa4dc29c9b3c94329768736ac9c454ed3f50229ca126e52285ab037d8fd16e9124ea112a3ad27509cc22e7ee314217642a85fa54893116e329d1b1b82a7c46ce64589ba2c19d1d9b91d4dd468d10a8a93d9c8458e6ed8d84f50ad50859fc75d6838c8a128c244854188546bac4dd0a244859fa854188546c6e0a244769fa19d1aa37d875c144e66e97a071920a4750b8ca2c4be33092428e82737d5548d8ac2c94a2efd7d8a12460a0d5a3a3a5d05933ce6333f4b92124285836cf652f527a468a6beca6a361627efb94c5448941858511ea85a04a12329194bf44ad3d1fb3948c143a9195067a46946212972154247d0923684cf4a348c75a68f)
(br 139
(k 9 13 0x75a0c7db9482c7478bf49b8f13960623dd68d10546478a3447bf6061e3192328d75a44719016a871c24fd40e322368315f80922e38288f3541e51972b8df63d45bd06fd08d828469073f7ece4234fd8dc048d94f50ca1c6c4192279a5c75e27f119478fe455054889fbec719e3059c93d1aa719fc8a9aa71a36023c471c1482a13198e89fa468c91d7aca4a888ebd67ef17e84fe32811ea82a328f3540fe8cbed059fb8dca970fb2321fc6ba7bf652414a7bf63622a8cbedaa414fd0fd4e4fe832441ac489fe9f1d78b4c3d52e14e35597031c640dab011424689772bd425d42fd918849d608f4bb967ef504ba3dcb03041a0441b9652fd8c839c7c48872cdd2e8f050cfd2ee3828fd1aaa76988aa0a911053d67e8307f23d03a39059ca034d0e38a9ea829354151580a3422d1e135468b6419fcd35387f59bf46984ba84832cca79f8a7978b31a6a73f858a5c58a968b47c75e2b714d4f48dc76023545752e143338e9caf5252fd8c842e5697143809222cccb2dc6c8ea7272942535158083b9948f48cde0a44c46dfaa7698652842c48172a34468ca5090195bf44144051b39485ca2768d12ad38acdc7e915958288ca50bf6723f44ab4dcb297d88d3f4b32242360a0d240a9dfb390fb8a89b94f354e60a23cb327313135a786920672a77ea441629acdc97479370ee479234b5987ea04912254f1d20a8a88f29d3526b054551a22aabcd44d51e225660f33553d2e3a475254e447966508cb357ec05e2af)
(k 9 14 0xe524448d1a424918cbac475038c9f6829fc50a0abb176728ed08f8ebae121396acbc7290a48a3df60c64ccbc244e531c6c48a3c4f9ca27ddb298188f2460ad31fa57c9734c46dda78bf414e3bcdcb34894278c16264a4d311d7191d59bc419d6613ea165c16161c74d276789c7354a48586526aa129de225e91718cb4544fc6652fd226859159b88ca7c8ca44a194bb44f88d5087714e508534aca523051059b9022547d9489542515465c6e57d85366f0b11d84876cde1647602a11ca29e1213772a3e16d30a75d93e7289523ca748846c6c46cde0229c8093e7323285aec1ed225d93f2750c142033520272a730bab894ce48ac043b9a6e59b89ac5469b949aa3269ce54e244519969f3964efb8fabc4cc5da847aa5c4ce3a115fa23b3f7abc43c5fa204a123af17ab4e2634c7ebc44da3223c9b4b89babc399373aa5cbb508e5698a11159ba028f12e9b78d34788d37eca6162530b0f28aa9c35646cb04d9eafd788893d5a7138183facc1fd225083f9b5e2a71233c5fa4dc57bc60b130fd919a6454fd475e215f2913f0fa79508cb57cdc89bc60b0b0f10e58ccdd4e25c1aa94c66fe415199ba7d97039387a9ab03216394d581c644250157976354bb81a847a88311a72a3e160fea713e27aed488f572a3e06d312740d429b8286172712250c0e524547309172c0d1e12250abc42542bb71c163eb7))))))
(br 93
(br 83
(br 126
(k 8 13 0x991cb4111319107133237386955c04839be46dce7f8979b459156691c620e4e1a5cf438ca445063691a3241dca5067a44c738339133b49e32ef0678cbfd064151929f2312f839ff374b91339cdf3bc898678cbfd56810d61669b9aca198d0215c979de7f98c94924fa4bc44c74839de7fa046b0ab2063a1be852b881739dcaa1fe8524e8e9c68d92346e527d2523fe0a7b10746d23948af718ef559dcba40d0744c1a65783ca49191d8392f898af93b8c92a0a8e907948b3a08e79ac6c93a7aff36a84439328189ac748ebbe3623adf1572f898a7c6c40c4dfef1)
(br 118
(k 7 12 0x11b354df1a612155bbc69cbe26232e7919191a6d5938df13b419415593b27b2169bbc3ba4277b9e37091ce44c8193c145591b2dc2067ad373c0c4b9421de8339c9da52319dea18d891a8484b9c829432724e27e364f489c9e7f1910673bbd020818ca5c9196e8cb9dab07)
(br 142
(k 9 13 0x559c68b214839ff311a63fd5721105739353bd2e55c0434d1625ceef111b38cfa1f43fdca419888dc1cff2ae423fc9a96ee31de5b87f2ddc647cb73bceeab808ff16e77789e477a0e7fa0a40521738ff4c4778ef7fc842dcef908ef18e6b0155877bfc5b9df211ff3578a243bd561ddce6988cbfd011fef1228559e30107f17c8b55829bc5e631bfe6a20b2718cef10741adc82a0ed336a449192e559ce123838df4192f059391f1cf091ce47d0618d2f072a69e84bb8e4eff8c90520a1dc6b2339c44dbe832268faad6e25c4bbc4ab39dde47c73a3e14ddf0925ea786d18c48a8a5fa5acb0769a043cd1b1deab38e1210278c7c47caf40c9e0a39c8fcd41e556409c6b711b3bbbe0239c31c9cd33bc778d39495c9b831c8ce749cd33be364ed1f2145f2968f98e8a8109793b44e7f19728632472f93b8e0e27a3cea719266319e6a9bbc418c60c737798838f6799b46371c9dfea1)
(k 9 14 0x119494e506ac1da64edce78c548d929838818f9136f9fe0aea11a68193c14409a6739e27a8d308194c65ca12f5060ed33c5aa3fce32848f9a6f116e69a060a1e289a0e7fbd441dce20e81355a678c544a60e1022dde2df899133c63e7f84fe0e69a048ca0eff93c14db5d14269a12839ca1ce71944424eb1df013d556798a873c7c9aa4eff246e38284664f05119409e222ae771c0c82a2a3d652395c639c4648793b4dab07099c163e9384fc9cf5106d58cbfcda08192779c650769a04e33c471893c65fe78bd48c8b7465ce78890a828ca4f0769b54918d38f9fe28427da68193c14fb4d081a0e7fbd54237c7aa8284c7cef282ff5584c440cee0680adc57bbc48490ade0e485fed5738811cf1b1ce27d418fc0c97a8294931555416ac1da63943963e4fd3b73c0c728971ca891a64192e816ac1c28a4225c8340bfe32236df236919a7071be8faac46dcee30819fe3e20c3cd3ea1938892444e4daa18cbfc8f9ce1cf3b3ac4fa72ff8c8919fc6d1549720e4e27ce75b91f41c8da3ee769a060b3d))))
(br 89
(k 9 14 0x24ea134c49c7787abc43de269bbc8da1e49d0b24f0f5087f69b3c5361e3be1682b9c879076990573850c3cd31a638cd587abc284d38db3c46e1e2372741da6ef29e97a0e7790b3bd026a92771b9e3a29a4187b43c3cef19e21eaf3bd432719e50897b3da7072469792748d2f247454083dc3dc6e77ec248490b41e7e0d56990554cf4718cafd878f11fad320a415a72724e4154d4f432bf50f0f10b8a92782892c2c71c3c3986541541409c72710293c25fae7578839ead321e85bc420ca086585a1da643d0b78bf59e99135789ea3c43f952252912043fa864e6d2460ae910daa1938a0c9c1b4fea18dcf60a0f2ef13726e912064e54c1454b9c1ce7b20c7f54a6a77bc63a26e4264e24f414760f0513789909878a2a13234a60ea11313395e0504ab2b48e0f45398672bc91a4b0940b9c1de1e1066720a7789bc5fadf1378c9193bd0743d9e46c83a6f132130f6f8ef19e226fd6f9dc6f99e1dd5f371498493d27c7723277b3e37075086aa1c43a6e87b3c8da6e84bbda6216919df0910991890a4b4f1de57a06162046fa0cef83d1427cdf91a0a1cc871dc672be162766783cdc20c91a563227f19838289028785b55ceed)
(br 80
(br 118
(k 8 12 0x21eb733cdf16e4fd0f7390949dbe49d9e43c3cc2c829fb1b1be67c24ef2b26e4dc770fe398f63bc9d5e1454a4a2c8cff27105bb90b49cfd919ddbe20c4251b3b92e46e4e7f12e7ab4d9e0fa970aeadca441aaca4a4234cda735bc4c8e83f50323848216832704fcfe4e7ec744ed1387a4e9fc666e43d2721e7ea2c5b8f393cfe5212a7f1293fb7c829194a52a9f22693a32cf8dc1c29a7b27e5292a42485378e8a0a531b44c9bc749ba9b197e83dc76162dd2715640c64408812ac8a214a277236a2996124642166f1d25e8990a23b0f79ca60eef)
(br 126
(k 8 13 0x9ba46b710584c3c4954949e36e713b49c49d6f37878977fa0c9b9fe14c9aa6493d6d5e26a9912fa2a6e7d5bc4c22ca6c249f1374bcfa80abe1e4dc9ba7c7291684a5dfe2bd2f5b8a0c6c992462371d9ba2c8d94d9189593c25cee312926e4aa93414f91d6984153f4172838d293fadc72a5d3226e7729e4be267fa5c2145d08e6d9ba029f45838e474d101a68e7a4c743b893b8cff4b901254e34f893b8d6f4184c1c1dcb7b1897c6527a68b89379dc743fcc64de774107b8c8d3103098ed3457a6f293e8266778ea334d1358da3a25255c74ef3745892d0529227354cbbc849093fd274190f779274a42f90941c8e0e15ca0c1c3f86d41adc4de6a41d23829de26df)
(br 142
(k 8 15 0x49e0a8088dc1616e71139f9a6b72261fc9f15677428dacf2bc738e383846cfe57c1471bfc5054b38cff079389f25c33ca68395d799e4af20ee58c83fd2e50d9e8311b7391b6795e7724e67a7e13e7733e36414cf72c1e1644c46d9f076990f41c47cf34520e7987f8d91b34eca851e67b778f320e47e0b450e64192e4155f370f33c90f44d5f2924e414f372b8d6e7d10b3b8e32bc978788991971a5dfe3fd1f678859a71f38dce1ec578ab7392e5d0329766ecf236998cf858ab879ddde464d31c69b92ee51054a6163cdde772424debaa5b3e0e8b1fe15e67956771433f8eee710255ade3e4eccf46cff838b725c799dc3b99e41da673d146993b73c6c4b9ceff05d3b8a19ddce256831dd6eab778e71cf351fe73a0f190f34b8f357c9c8f8a1c7d07a490780addc709)
(k 9 12 0xaf27ce72dc7396e6fa0c459bf070ff458e747e12e30df91875cae4a212b78f91f4ad0720eff9383d93e3bc9c4c9be84ade7a5d24e2be6e237278fa261c6971c6af0e34b8e33fadd3223ee71194fc1c83a3e8cbfd134581de4f1f16e3bc4c8588d9fc9e9564f076f9b45783dabccf1c69f11b38d3e57b9e3241c3995c8f85337e0e71a7c958e38f91f93b9cfe24ee737ccf44ca6aba7724f078588fd049f2bb0b10624f5d3c91357cdc44d0940d1484b8d6e7d19e5b90341da6a690344d0715e6796f051e30bae89ba0e7f92771a54283073fe433d13e49d1982a16789c75d3e92927c4c91622d3eff2163b90b133139391338dfeaf05385a2634d2183b3c718af94a4a1c67f4cadc83a268d96edf36bd47fa0e47d0710ae3848cf27b0723e405219bbfc5ba2648480cf60e2bcb771a64da4244dd1f5b90b679c61c73d839217fd0449d5e15d9e1fd3e33d078590747c47e833723ee35bc14fae5))))
(k 9 16 0x80c74991f4aea3a3fa7c43e3a1dd564147e87d8ec3de2af2120fa2063b1f8291d3f556265e2b710982854a76a6c5478a032514d05496e5f8fa335da0c14fa26a550a09e35d3e91650501849fc103053e90184ade3a236af2da32941204f13e97c4c612831024d5e32526a9da3a2830f84c05fae70e78aa0a6f8459bf15588ef39ccf0e34391567a647f91f739de3d59e8b03bc4c3bc7e0adf788488ff354f28b21e73a64415fedf1563d68223edf2646fa1291829769a1c7050679be633bd0617cef4b915067c1dca6ac6427e3e27e5683c15a6810f5679ce19ea6c6483b55a6b110f928899dc73b8e0a0f27738e2a49446616f512b8590b216ef94c548590f718ff37e262a50b34e560f27f0f673aa473b4e3f05aebc4fa25c0ef2f3290f37c87a36efa0aac20c84b8caba092349492a8b414d4506470932b9c67a5229a323fce741e0a1fe73c161220e89c15be9121e91884c95ce21e739df25425293294b5846992f84d363224a7d2647f9cf0922620e0edf8285787fa5a64418af4b84f90e67c65a67d1ce55b7c41c55c4e5e1be77a0c97938df34cab25e5639cdf91c26828112e38dce116971c6e725633e0ed3a08cf1de33e0ed31169729a534a6e78cac44b8979631338d5e11ba0c4dfe3fd9e11b9db8dce2274125643e6f29077133378dcd5de24695a0cef10e247053b963136fbc5fa1ce519514c4f220adf21d071b2ac8789f25e0e13f0f4dddf290e741e6243c49e1f0794b541bf091be73a1f27958e714173bf5192324194b3cd2f27127a08d58cc260e232fd2530710753632a0c9c51d3b5363246d2ba0c25de1ab194a434e5233c978cd84424fe3b8df1facf418cf21da63bd564bd06268113b8c84660ed54b832bbda61073b73ac5da95))))
(br 101
(br 87
(br 125
(k 8 14 0x1352527d145404b177a1643d278cd348b86520248aae6b3d10f3990f404f347848a03350e73b55a34469614093747c51967274f91f13e46943277988fc56030508ca051a8588ca2a9aa352222b3708d51967274f88d3fc90c5c94c9de6f50559433d8c87328616274829f55245519039cd5128cc7c79a860faa31ce7626b3f89915485eb17105399214153b2746b941e71790a2a2733f1e71f45e3222f3985879c84798f32468b157788d42c8ca529109d4a5469f1154168a4bc9f28652f393bb421e26455399b9157784f9624a52280c5448a03136f9410a2585030b21642e529114685a7c8990b468a0a167350b964e276810a185a4444e7e44e4ee50ab9ac062e45c938910fa81284b1998a159ca61efd)
(br 135
(k 8 12 0x1254e9cc8ca4b270e68588193c14409414a525122532824f9f64efd20a19e939f6527187d6ac541fa5723ab744881478812544cce37e88eadcef3f4a68922a3cdde993baac8e85ba171d3f67227a729f4ac8fb371e6859de27a72ccdfb17132b73983cdaa7b13249471b94fa7393a848e8b119d521fe71c7505938b18a8a7a82e522a82a3a4769e10b40c16823d398ff153052dc679c61ce667745877236b0a0a8094c144b17e8b0cee027309ec85aa49e2a3fe3af38ba348291641532404d5137858509f652fd010c7a7d9bc14204862cc746ac2666454fd4742648bb0a13058988aa0b6113e8e91d77a3329090902ef9e9098cb55e642c85a6482a52142fd8ea2c829524a5057e85140505859f5c697)
(k 9 13 0x3b4ff2168d8e58991d3962efd1214cd9e1bf1d7f8ed37c23522728a18ec5dfa1175b82048939c75df092423bc509be8d2a63aff13350d134ae2e224a12063a1033372bf446899a35ca52ca907344b7e3a37ca1a264f42deea6599c5dfb01a0aac29c93a7f174684bcfe3a858d54746aa3a8b079a35aa2863aa77f8719e69706ac5c4bc9de74d1cb3d24e49c93bfd17a595624ef34bc761244c49e3aef26e84850ce54eff11da1a269384de5672d051d4a667177e88aa4e9124e12e93d1d1d899391571d8bbf44fa3b092be8b94221d174bc2c25e4e4bd2784bcddb19039a5cce46cff23ee34f8e3729133fc4766684c7c729338ec5c79879a5cfa25d4f2713347e3a4fb7c4a52b7e8df45e724e4df27e3627c79a169714e6fa364f6111f6f93b25ced12ea721623626224658eb7cce24eed22cdf4f89b92e55c5dcb4140855c5c12f1d1ee4ef310b599e61adc69f0738f8ab25c999ce2e44cf318c234a63e9ce4ee5508a2a36234ab8ac7c4cd3a8d88d47557173fc1573b50d338b88aa36262e2558a68d8d94585b7e0305)))
(br 91
(k 9 14 0x1fa84c642059f0520222e89aa5fa3562a1177ecfe322031f45e0a8b2122033313284a66cf859331da3e8ed9fb3e2623a19e99c7646fd2670b13f4ce3309778999e671c74f52324fdc7090396470971d3c978736793746432a32fd232ed3d4e39fc4e2e22efd1da3949891d39682f5266470b07d1fa8e97dc68cc2428a7d408e50e53eb3c9f50c164e971428986a9c68323254aac949aa505c6972f9094c44bc4d1e0977ac8c38cbe53c64426468c89d82a7e4e1423d49b4bc8c275ea848a73d49ec25caab978a11aa76aac6a8a126a93a35cb1908d27c72d050250c163f0327a10650cf5ca49d3b8a88d42cb149dfa26e4ce32fd3ce3a0ee47c553223aab3561205b1ca739b9176aa0c8b932ab54882a964f099d05297ea0b271aa0fb297ea0a731254dc0c39a342129294c99448674d94f0e68994c19e476667340c2482a64eeab4e8e54f49d2acd510b399634749bc9d4f44c8219c792029d328728ce394af290e540521348b215d029d4d9f440d1342e0a27b2772a652e394fd4144c5ca8ea0a46a74729e67e93311a8cbce3a20d0523af39d8fd416273709f728489944babb198e88cb95138188ea060a1361cd063ccc53b7eca422b3b44e0281b55170f)
(k 9 14 0x4147328c4044762efd28493881404e7058d8ed1018bc1546cf04059eab24f193ece63f484bb442cd54393efb51bbc4762e33893c242dbed3e1137e9dc8d8fd20cfb4e88ebf5566711d3385051248bf4ee7367c3c7d9018289489f8abec1069d4094305939173d4fb067a0a03055490143c27e4efb7788ec5c8ba6e56e4e0ef414dc3b93f293cc3c40893a053e455134887987a02fb1237da1e2121ce77411262459f1d8baaca17eb7c1fa3f62e8b7f88b92776a12a322e8b778a322d9e33c1fe8baa67a4f99e7d0e3939de8c9aa27ccf7ec248aa3a4d877778e322e4fcf47733dfa4753b3fc1367b178ca2e1e29c0faa37eb3cdf0a322dde22d9e1ff032067fa2d4f1919e12a776fa2a23c4db7e3b0f4688a906a31167fa1e8f0ee45b3c3f5192a61e2764e3fc4ec9d4645a7ca721e8a91532b7df60738b9be8f05b938fd6fa7ca7232679190dafd4f88e9fa79a3e2e206f353a2d42b1)))
(br 91
(br 105
(br 83
(k 8 13 0x558e59b94b53e3b1714f0ff3d0fe48b562e4563e3564f0923a0ce35bae4e13b27454f18f8f1102205e31d8bc1423a8124e9111a8ebc60a09d8b99f39034ce51d8bbc5fa20c40c7478a4e917ac4c4bd17a181e663214566e8f88d89a4e47d053f5271fae58c91747c4265f6311597cec4093b279e92f13a8984a4f13f902912fc7deb030f3474891451e6a88329ee5408e511a8e88ed15ca811298a8a18e91572b54fe22a7e945505ca3cd1552d278ea04f220482a3af31213c91d0d72140b953a4651d06945dfb391fa7ac0c8e9aa41c9d2307)
(k 9 16 0xe543d0912e12eed3a9092328ea52ed4887f25c7ec3c33d2e7535c4c1aa39ab71d1ab133f8729aa4e6267f0e527a5cd612f1d07325e3b1723b092fc1c40dda474fd07d2f99e974089f0fd4760f0f20e45d097286d769eb1f39823e7d81c948ea0717206ed6a847e0647e27251137ec5de28321213282b9c7aa12cf858fd494ed16f42ce7098784c8eaa991a7281b5323e8eb45bd4245163ec759f0b1129e9157aa33031592627d7e890bb4768fb1d79c3e6e3b5150ed489431d0f17a898c85db0b099d15524ee2a3cc92c75e30522a1ea4494476a8426a929139c2476a12282e549448bb5091062fbd4e7038f872cc48ec843f505879194851f728731663b410cf396628e90545448c744769e4dd1f47682e52688fa827341a2c20e42829fa4c62a2832172a648e8878a1245cb2f08d409231da4c260e1d49d4244e9fa1663a8b112508a948bb4878fa20c5976a348a921244e6264399f52e54b3e268f12724ecf858fd879150cf8c87fa7c741fe3a1fe2b070f18ec1420d624e4f1898a10659c8e69107fa7bc63afd8b89120a811aa6d29e9588f2448383c744490745e9641c87cac45e57494951339bf612103073c44260ee52264a60e27616f508f85892a4f0f73c1423e5672889a62849ce1efd4c8b113748c75054244bce68a95212273454a967c4c2f93e2a491478752665e1aa7f8bc2c0e737489624dc39952839d8838484851273454a989c3ddab3))
(br 106
(k 9 15 0x40c85a02af0f23ea5c7591747e1244c475139f91d99c5c0f244c5e674180871c5c9ca031f11676cde06ab0da458ef3e83bc8ac05161374d848758eba6c248ac054e511392450153c5d1a425030a73f8f299a0701558939fc72a5c47e2e92c0d43230a99fa4e1338ebbd1726245e6690bb6161d641d351d10689bb6121da84a5c13b8acfd068b14245873285d645d094bb960e22e23f4d84a0c4dcfa9288fa0e129f1024f49e9f542e581c6444e02117138188322671c0ced8484863b2347d0716248c2471a4f0310141e6293838e068314e9112e8aa0701849469a0e623e739993f29c8fcce2b0104da8e3e89a0e93c2427d362750911328a2d1e13647907092032571c0e764fd33227092123b6270355b9c9f9338089d8182751e910a6c65133d6068308f20c4585c74a69254ea3b018b933077c75019993f41c2c3bc0c58c4c4065e4750177a6d1613b271228ebac45d1345c054ef1084c94ef14d84c049292b809311db3b77d8ce642422e6ef10e6ef23e2069a1667b0199822e6eeb8188bb945361654c83d8e3a4dc8ea2b079da2c39a0e1da971ce57094190915e4e9f4ae93a8ea2c5492258a42ed8983cabc41a5677c5c23b211078ed74f257841a033d475ca7d06511332c76ba113419e642ed508a91e455a7478925404fe1e49b8772264af14ec5c202794ec242255213f41943133fbb5670f)
(k 9 15 0x80a2d171fa8ea2b0937d371ea8e9fa9d080c55164ea9c4e8f54761644c812269d849093951d4de024dcef44dfa9708b53a6e47879395151ca849cc8acfc41d09518e7274189ca3a72c2c1cceb77c25131fa4e4e54747d858b107a1a8fa8184a6d2f190fd474ed41876c4d2e20c97948b13946fbf4ed4953a44c7ec046f891768fd4091d26efd122ed39a0d670f10623e6e1ce521d68f80851506df13aa723d2241c4b9071343c29c8fb0845a9e6e8d106106534644b9072912e7290680d1536425670b40c144d83cc054e4548ebf50977875ccc415d6a70405fb411231d6face2e10926d2f3f4cc828a78ebae2625c4f5053b6563f448c7419489404e73b9b87ea6448bb626b387aac419d620dbe23c9cc4c8990744e530f1073b653270ed59b7cfe23e879e6770d64e557135784d9de41ca40ae7d41a044ad1384a3d2ea109bbad165994e8c90f235362cd634e445a0dea1670f11e4189b459bf0b24629e2e8f89b29e4e8d828a940454c3c47889106494fe9a915671721642ec642e667984fd070b4050f4da2c2868385a1e2250f59b7c799d680a9e3a3d51d29c20d62156418ca911e4898eacc40536405670b08310e37d073759c3c29d338e91d8bbbdfaf1)))
(br 89
(br 118
(k 7 13 0xe63f93b0f2bc8ba3245ca0c4dbe122fd1fe1e830ef23afd41636415176f877085848cf4124248c761eab11d8d84bd3ea3a041967a8ca461223a8711d42a9c97890bd42448197a8309a399e260a94794733c6490c4c909474dd03157d8299378da1c90865488fb425134099e1e1094891940d9439889a1281244ff2f10948c762ed315e236849fdbe1df0922677c6c84b4d0aa1)
(br 142
(k 8 13 0x2ac8dbc485b4c559422246d14144aa5e30f14246c5b15f377884dd0af1879014147ec3d5614278a15a628d0f0732367f48b4c505fa80aac42a8443cfe41869a875d28e9622433946839a892cd4a1a6ea7ce41dd134142bc48b17292879065090710e48c6c839228f6988c9de69c5d570915628479bc55e1b44ea0c48942789e48290578a7a7aa0e8569a9c3293a1e4650f29d7e836c9cfd0e67926e2a8fe195fa54a45018289a90554840513417ec5d0f55854d0c4ae6a22687012962ac2fa0e869bbf4112a980c6c2a64a9bc3de2df)
(k 9 14 0x37e0f0f1294886540962fb12940962d321e69bc41bf537d9536990b78bd411f0b2a4d348894b4c85995021fcdf5091778c148c89da04f2204b16990b0fe8c9a73b788d372820edf14d020fe5378c9e0a204832848a9278592983b4c8ca2e34e16f17a83cbec789a68ca0f3b1a678c9c69a1ee506fbc64f0520a2bdf65591542d076991715e69a730b78bd4bb4d156204b1698fb8c87dcd52f2c4ca212f31a707728fb22a4bd2983b4dea1a6fb41c37ca748a02690fe0da7f508fb69a7c46d1784937036a7d431b93d060b3d0a0b4e0e848fb3c453a164860ed37a92734c84c2c226dfa18a7698a734c8393a1681041b7ca714154c964ef182a7445cdf91884c1d1326e94c5da64a52345cb17d89dbed1b09dd266a949354a56317788fb226df8286fc141313cc55befb1be37df6f1212859f6d34f8489631714e5191710782a83136fa0c45dbeab08119e261ac67838754bc89cdd0719df60fe53a14670e612a4499de33b8bb4e72414ab058a9e2625f095060ed37287912f89b7c9ba8213ba0c5dbeab24685a360ae898bbc602233414dc41929adc9c274812c8ca1b82ac83a0a0b3d4950b0911710a779789dca60e276989e224a813c68294914cefb10117e829b8813c5017d892bc64e4bd2598881157018494c9487912298994329de5e054996b2a6cc616081448cb3d13a398cb07a0a649489f13b414187f19d564dd2728331789495049dca425683313cb7e1efd)))
(k 8 13 0xd31e63f61e7888d7d839bf4fb69abc7785362a7ebd5f66fa5c6986b1b483c74fe1f46d23b074587f22c3c4a6775781b4ef45c752ea111d4587ea2a1ea7ec5d0946a8c474fd45a5e320fa45bd43e88b9a8974dd531d09b9de8b0faa98ebfc4761628e2e8d91977bf5e211999a124248b8a9137ea5df68f0ee2127f2744ebc44e89d84c8cd307f87b7c42632275e269a8e4e1cd0f21242632a321edf22a48d297e89d8eb4e0e1de8b226fb22a8ea264951387b7d2e9b11a24f1d7fa0e22c7ec6c42516a1212205fa979188310250881455068b11aaf10221313478419171d3d5fe978c8fd11b1507aa273f8a9fa84a5caf37df64543b8f31168336c7422e3a48833a5e8622c33a5e46097a1bfd2741bf5e220c83a140e5839fa6b42c6c0cf1920e8d8a9290a7370cf197ea0414f1f4db1d7ebc5a6a7)))))))
(br 78
(br 95
(br 122
(br 142
(k 8 14 0xb38d834e373747c53c9dd70d13f2ce364ccdf1be69c6c5c652a0c9dd70513fa1840d064e2cccf869410a12c4e63c4b1a1a66971221cd62b314948941588a0965e2cf7ec5c46d337e94b0d343067adccc938697e9f4a74b858d0c22dfa09a38a2e8733133164975894f2767bfc49cfe69927759414c441cfc4e5495064eb31a6cf0839b94193bacde3c4811a49fa665064e970a0a04b19b94993bac266eb58b3cfa021da6b79fbc4509624cd3f34a5c9b8b7a584bac43488358bc67e99b3c16ef116ea99fbad1645ca09414bc9ddb0b1422e905408cf34893ac43acd32cd0249d62509bc508a4cb53f58a2e8207d1ce9697083a1b1c598b3428e654c6e2e2a4b4aaa409529b8931fe92b16f82928d33e872d143277684892740a0c48440d064f2310221d161c4812456e2b68750b4d4f07)
(k 9 16 0x2c48290794962fb26440bb434c973ad323e8d325dda1cdbf371da83a2e41ceb9484b9bf073ae5a41e42710b1918b196a5245e62cb093b54b18b83695351828b324e973ae17250598972cdaaf1348ed236485da8d38829c7182cfd070e218d4e9714ecf21692acd024fc7dc8cb31bf071e250c2c22cdf9b9963890b92c1442e4a285f6d52424150b4084dc0d0b41ce2ed3ace434d020ea712060a40c40c1dda0eb93a644d9a681a08ed26459a06164847312d50505839d667a051a25c388d325d03072cdaa3b475927769cc67965759f43b64e48d1b1db2739d55628305bcc62e2ab0d3f64615d9892345e5b076a9332672306fc8d275999f4508d34e368f840a1ab8a34d59380da8d6fd86473d1518b951a3cb4859072ce3616edf91ce60a1fcd32dc6996e811366996e40ce2751a65b90db29a44fcb33ae368b91783a1b2f10341c78c5cfe41d3641d175bac48190314f2783b5433e2e838991e28b45d6e26e93ccc1d64efb206939275ba66aa3ee730b94a4485a364a4aabb60634c3b5259b853d553d93c0e46237051054a5a70b099a08f1948b749e0a43c0e7e27e4a64e978b791c0c0fb2f819299f8359a6499a47d93c2d2e34d1b20a4a50585c9d661a693c2d9e22c94a76c714e84c6c3b64648682282b794c0c918a70e2fb948b107338cc5da204a89c60a0fd81a9c39ade83278392d2470920e49617412065060e25d033c44c883a0c9e1729099504a74964f0575a7c848a7508b7206eb2cc489e440d2e7599e8194891a2d171338da467d8834de2f31131516468bc2525123848972bc3f5274b927679ce2f410cf7f941819f619efd8bca562e5))
(br 106
(k 9 16 0x10116e9cc143bd0b459a64390b4dbc45387da16d340d0e40d37270e393a070908d8088f8290593abc26e0a40480c163a0fe539372740c4956e7384c8c31dfe2129126cff1264051aaf278ff1965388d38c264e1deff24e5bc2501398ff2666993387adde3310a7908c743c8bd2c870a7639a69b10f77897a2d17699ce3a2c44ed4e43d0c9d90e8d18e81a6c8794d29b013985065e91c0606b7848531f4692147311a4db1dfe2443989150a4c3e8e69f0fb3b54287039c248ebb4e277a6c7293e31884a46462469169a9e4f070fb88a16839e214f050e58892529e0a9b938b710f5b90f77aac5b9569b083a666338e4e1fde221eef20f2739a1e3a56ccb1170107343c748d98e18e4ea77f8850c72713623481a6cb22349b72aac8787f93895a4699c3c92c9ce62830181ade12891123e90f1170b1db075090b0a790c1c5b9623ecea29d033edcb271278588b12393bb4a783c75360c608ea02819198e0e9b08b9c64e18d36b109990595c3d0709672a031739880c1d034d9414147120a813eade1222c204753963a21c75909f4388e64dac426cc618c45e026946932a77f81f6220c6a78e8a8a4f2b1cb4384bfc396869991d405a717099808264c73324a4fe12e333c2c38c932621c50149612634c8359270b3bcfa475253bddb0f57a5c4cc92869206030f5b8630e292c164e040c1e129734c83819e4b0b415f624b0584c9d361c4809e43b8e610ba2c04de7694312f0b49e128109749c98bc61e15597c2d1b80a655eb3)
(br 130
(br 117
(k 9 15 0x41c8492e1c48d1a47d2ddbf0f2864de068389b0fab734e1f2920e27cb73e9074350f4c9432de132b10a6f93e1cc789bf433f8a1906df1cd1a28a2346f2a8fb3d549472830729da71b1019b84b96f494045bcdc80a9e9e1522356f3799a121375b891a195c6914341891538a8a466e8d6fc8c3493e2a66e20dbe1bf4334c8093ea98d89f818204b74d9372dd51bb9f44dd6e428a3d4c8128e694dd650987c94276adc3d669993f10199cdcdf918a111684b041d50950a829714ea0aa48da825c443c6d0760b7c2ad9e21dbe26e8b29dfef1a1892c3c22c378fab7a094f0769c749b90110622682435551f454a2e67378e818c8b25e67379189fa1eb72369f9bf07122879338ecde5251c5455243e073792c2c37e6e92888a3478c749f538df0549d50e26ca38deb3408b34fc9423481a188d7286b4fa9c8e264a70df29d031d13243c2c4c8836f9114754e8d14e92a7c102df102a78e9258587d1a641a9d254fdf434d0e4f8318e733216b39b86f06f3fadc318e669a1c9b0fa9f928df419231ca4fc0c358692db4c33a822064a8353916ff27)
(br 87
(k 7 12 0x812861c49169c9c87a02205018eaa431b7c4c8711bd5613237cac84c3c999531f71819e4e810e28d3991743c928e327698a937c73956e328a93b4e7e890d23b4859f4699392742e8a2344051a40ddc40a6e3a1b485a0424e56e584a5c38884c3ca2c04914c84d06f93cdc878cf250ce6fc04349ce93a3a42d27849c502b3)
(br 127
(k 7 12 0xab23a95c3d270cb29e4e8fc0c33a2e3f4818e88ba2c678791f818439ce4f5b1f62a4a78d854a0c9363c1c408ea4744c92b49cf1419f5524cd0349c9910734a354e970ea53850a34a91fa4d23a710a633a9d1629c14e868b24c659ce36234fd2a61e1cc4ba84a793b3c20649ce68d075aaa4cda2361a08d99c3442a3622e07433f556c1)
(k 9 16 0x224859ce8724c5641fc9785b2d42389d4358de32ce629ccb20e8225d03266df858b373a04508a11c438a9eb28d0dfbf8819294e6905ba349f3985b93e265677f38840b7cada650610e5b9673306759a6441d2639d66df9b8b710616e4fc1d17299a61a48d0b69f819b44fa24cf53a444ce864ce1646d3314956d4f45c2c99a1efd0b38b94ed39c90b16667bf499a1eb70cf8bb4de22033322e16f3799bf42ce2ed3398752367f2350b16683bf460a4648ce61dc7f59addbe4cc31eb71703fa4cb759b7c419a6a7938a71f43ea5c5392750dbe46d0b10727a0a245b873458898b9be49cdf53a4431906698df49d0f0c641cfd1245d0b4b90b67bc422e89999076991b2473f4ce170123687a4e0c6719fc7344885a867f2168b6792ea11fa49499c056e21693c3542c1438a1b7d27116999334964e22497305bf0b101a08c749c34b4d4e42d436fc1cb89e2a08b74589741cb321ac16f8755041a666f13064b0f4dc74598b2234659a5ca45d1f0734f9cb27494a1a5672c44e223446c3c449034d8e6e55090f42c6923441a4a8711b7e85bcac9f939cd8238cc716671c3c8da6646d0f7e90f5b9cc91c0c2263e11a591b54991b7c598b3ad9060d2819b4cf53c9d224cc494e70f37c8fc0c25cdf40d6e40d375f22e99a3624a8924ac18192e26c910b38dc75bf431499984da5e5692c2c4499e4b9ca1124b99ecb5b9234cc4492f035387111d39d6d2559c9d0309))))
(br 114
(k 9 16 0xff3f41a47ea36a68cbb69666301117819174b83199e4d4090733c81bad231cd430924e246067d9fe40dd61d7031d667bfd032921e20431a34aba190f5b8a083992e54a2c349f6630f19e50a83177e88d10283109758348ea7d22d2e679c438c634b9d646a9c285279e8fd98c3c0c6a793825ceb39a855226731285fa14e8925c39b3c99bad1b3707333d1a0a7938632ae86eb40d05fe0d331284236420e64d0e28150c2450e6e69c5c26ceb20c6340845c8790a05a6a70e61175bcdcd218c7334d3720c319a6a740d060f1d0e21f4713a8a1a66ff2664064aeb40903165114d309aa8269a416e4dc24ff678af26c6a81a08872ac41e4e8e8adc1c87a7ea2a670175adc5590e5d01a6b2eb928eb3fc99a44a9a2a3a7532834c24ff3ac21d4f27029bad0740d4e494ea34a6c41d4e20ea775b4c4248494f278389781881c9440cdf01206a775adcf245c40d0e48a9c53c248ba1224e81a1c81a6d4e890e24251626d4e9705bd35418087fa0e8fced3120238cbd33458319c483848998d314e4e81a1cab53bad1b1113622d29116a0c45d63ac4586f4dc75178384761e83a6caf7e9071274de66eb1061cc9b99b3c4a52e25d3775a0e47433c3d1b4cd9e8b0578e71d46839c74e20e641b3dfb177f9294c49391757c95f61942dce6047d04a139bf425ccf39a36b64d0af0da73508cb2502946883a2e93bf4e61b433e4e654da0c8e8739781cd03a69b4b33ae7638cc614b838e34b9cc4babe2e1fe41e469b21e839737f859c9e3673679c612b1)
(br 118
(k 8 13 0x33c25d1760bf4879be938fd111304a1aac9e462152737e87070c1998c169941555255483292c4b9d5430b22243c6720e1a4a50d153113a8b121b2b10258a0c888cb858a18399e75a288121c818b11a61e20c6385a5c8586321e1ec133e4a0ca92aab030692c68a1c4eb07031ac68a928b33ac2e623f419d6691850963257ec3c87945939270b233ccd0e0cb93a1e973ac2c0e7279d99e0e2b7284b132850c9d0f42911284eb078ea6c4bd234f9078790750e3a12e6f93b2accf87a6c6f907879ce564752b48c4d90623b3377c3e1a2cc8d2c487b3c81a1eab21e9393311b3b779cc6094287aa90742c277076fa66ef19677cac859de9f10231d0358891b7d03438fd3bce61be812c53683a2c24496162aa92bbd17058994925091792c2e3a49c4bbbc449662c52e2644c8ce9793c961eaf)
(br 126
(k 8 12 0x4c5092143fcea3fc2a4f18792580abe829912557859c3d0b49c194a160a0eff3aca443c3ea1a21686a6eab2710796a629492d8b8cf86bfcea0e70d094c360e1d48367bfd0a07391c34868ea9b2be4ab1067a144b8cf5b994b21e4f13690937c6fa1cab10948b3c50a151a49467a15623c498a033312258b7c266f14dc943c55599a2e3e9552cdbe22cdf36dc48b8a13064b490ca3e8aaa4ab11e2cf4d8a143aa4eb1d)
(k 9 14 0x13e87aaa3ca0491404f10eb908eb809e3251fe48501244f1759d42464e7f9d64ad2320e9199f2784883a28266ef91bac26c91d0d0677c26ca21e77d945999e939ccff01f5df23b2bad0a26c43d9eff2ca53eb253c93a8f33a4bacea1e34d247092be4ab10489142cd07489d64e3050726687b3dfe2443f906b107d58a14a5a069383ea5a1f61e93bbe9e21737093a46aaef99891285be750859d5432575ca49583bd7f37ca78381d5de9959d552240480a5cb35789392753c1ccf7f84c92d0eb27488df4194e0eb2792d5492cac23691cb6aa42cef47e4a16e7fccd1fa2c05d71110929cd241c5bbac3be12b3285020b348a024043c59e55a2c245df09aa9a43ae0228491458a11569184901245be8d093851d333199f2777c26aab13288098208b53bade26912e6089b598539e453bc453a85d6810973ad026088726c7350a34328d3398a13c4fab142826caf58bbc30484ab32316e555374389bbbd56eb3493348c578ef26dbeb322e972969b937508f2eb40c0426d022c48745d2e21e9b5989c9a59e0a650cfe4cd4355a046975bc64a3c50119e3ebbc235fe658859ff5551602595451623accf2ccdf5577ccc58899a4e87bbd42809e31716226d4280834d39508d2cf7883cc0493a02a11275b94355bc5d72509bbbe2215575966ef4884dacc99a6eeb80933156eb78b7ceb1d)))))))
(br 96
(br 130
(k 9 12 0xfd0c737c89272819dd56cb0fb7392b858cf0e74face4e4ad25282a2c4d6e23445e0e898ab65bf4255f665c9dfe731071e713229132031d20e1a4a9010d32cc75090d38e88d34e26b747847d070926eff11a7eaad96871ce6399e4355628d2726e80839bb4df899dd6e31ccf0d37da7d2a34c752dd1e11369a4ee71a63b6268487f4264eb70ee44cfe45d135b85ba848393b7d669109bb3d064dcff45d1e22e8f8386fd0d560eadf41c8390f33e26505be772061cd1a8f5b89f11e3787f27c6f9392723c9f09f939bce6b709fa186f11d37906932b641a7e4e22494a44815bb7d66eb1fe1024251d46c7c46bfd8e2728731d0710676840a0c9537840a0e4b2767843d0307056e1e7dc9d0725d02df5984052eff0eb43cee44d0f4bb3c89a7e8f909879fec724a8e92587a3edf55885859a0c4c0cb136390123b1386a342c8f31662621e79c24879bf1d38a056e9b)
(k 8 14 0xa124a0cf43cff55907699a6aa5089b46c741de93c3e121274dbbceb156ff23a43cab33e4709aa841dd6136977fd965a424912129b46ac426c41dce55bfe521d41ce124dc944d89b4189b818cf34c7fa12e7399090b29b4ba5562504a111a52542751a64b95658943258ebf4869294356e28596142659d48f851c2d1e65a0e878e87399e43aac24b037392e122650e6819d5a61e6652168e9d412e39d14ea7d25a9490da2a4542b7069adce6435beb3898b332cef03bd1f3b3cd6267873558ab32d0e1ce87a3c6f8e73bce6b324e33cdf91b2ceb552461becb0caef5587550877aacb70a377a268f11339acdcf45849272530f16e67a5a2ac87ade531321e4a64f0d0c733e4649c95a4f414b61f090ef43458c1d0b24e6fc4ccb45012f2b87c251d55a1467a1a7da1620e0637c4a4cf34a5c1a52e58c9c679571d87c9536ed))
(br 99
(br 87
(k 8 13 0x16245dda46bec7a89b23c9e54b4c4694226da6494d523af50812354e2648d479370554cfc8fa1e738f569854bcc87b4df624a76838c9d392a60b0f13982bed363cc80917415ca45d2779bed4e1e70f08d9987f234a91da82c9de6fb659ec45dea39532127879a6e58887e8f5a0aac3ce4e54c3ce78e8d339c4aa4b0f0f34e62e87bedda890f30e53d417491a8c16731350854a55f620a69c4c2132b0a7138287b14ddb0f0a63dbed361417aa344d8f62851b051e6fb072a3b133ccee394f337b4d4ecf)
(br 88
(k 6 11 0x83c344bc9c33cee83bf444d561e671a272d4bbd43ccfb11d96c4d2e8f32c24f2d7e8ed3f420e2e8388f67bd5f6739a64943cdea43dfa86885107278ec1c28c837ab3d427d1a64787aa359691)
(k 9 16 0x14123b3123aff1ca7aa3a34dda34c84a073b44daa911a67e8d31dafd9c865bb48fb560623afd6fa1c6fa221fe8794ca70fd87b7e3a2071f1bf0f768fb425036aa6c819f629e2e4be263f43cdea3ce0aa77f8469137eb2d0e2273f11d8991d356132f05953bfc65c3c8e9f68790143e061018ed0cc6df4da5c7d9054746993e8ebd54e234df0d3828d37aa9d223fced286fb14e43dda7110220b133fd0f4750a1c47520a699c94c88a3a445f687b7d36cf07aa063a13efb76844e029923a678f6196571965b4ba0420dfe9f829110d5448d57da8423ad5448a17aa0ce31aa1ec82b3c898e9ea8f43834dea21f2537ceb1d25a1ee4a41c92a268eb3d4244d1d809595162237c49cf521f1d3699e531061256fc3c369271971f3da0e82476024119633ca612f0f404833d9f44192e21ed31fe833d9ce7140c14839258790f41e22204739c60a41dea12f078ebb434c20d03055390776889c9483a4705257117db5536a911d3949719e4b9d48388989b541fdc60cf3ac7467c14d53ba4443e3a6a99e1ea87c74d525ccf8984bc75c68750844c3c73a1e41da6911c638d2e81c24798d5508f340e0a11d3ce9f0769bd42467254a063d47391169b55124b83d63ad34159f13479051aaa120a415e6415c689a5c3d923206ab449134ba1c509561ece5206d587a4479a2655a0af5658a5c1c719114a46fc76269719e81aac33cea4692f33dfa7288fc0dab2311f8192327e475be97272939becf8989722ced83c1447893c163e4050540c82c4dbee70ea226949d5fa252fd40c8192841e4e23a8b15634c252f23728849c5257687b33c84a3a9723a25e132340c40cda474812352e4748d5059f1382c3d36b7)))
(br 101
(br 89
(k 8 12 0x12720a7db3c7dbbc3be5a829f6df058bf493c15be24e670a0a05fa7767819616994b886c94e5099a967707f4f40c144b9134ad4f3cb556f0f22625e4e23e2e22ea349c939cd9e3ec78c4c789f727162939177e9cdbef507e9e31b67878c75de1eaf13ee4e1df2745c475df090758e962fd0e693850c256ee58791309978c9d09212ed1621963afd094c4de27dbd5be91078994792860a76879285aa10943cdf0d327829aa79105354f2974f87e9ea6a90f45c424ef2724ea737e0a7910124ef32b893bcd4ea108bc15be1527ec5c82a3a79c9d4e97408d524f0507732bec49e0a49c938f30f6a9eaf10d5778e5496164142d8d2d587a5d32af)
(br 87
(k 9 15 0x1c4996a9f68d1623cdda72a1e3b4e51daf57dcfc929aa23e93a127920245dca47c76c9de6a18284067f133cc29e7e3ce4e5b0a73d5057f92779d2de22644a64a728a16a829b560b3316e11ad526663130fa7293d0a949d425311a776abce1e45c32bb48fa2e142f393c1446b944a50593893bce2ef57d9ec44d177a8e54c83ba2eab88887a84f10d24688a6faae3a23689a2eab24e1464cc9e1688a2efb7685582ac9d1b590798fd1443e4a43e3e1e672a864f0905d508a5a4ea737d1a3fc22c3d1737d571d82a24768a184d8e73389bd40b13bcb472d062efd1fa45dea37e3aff55839952fd3961e21f291faed0913ce264a6168bbd5f643d1d4348ec947f89985bd5e2112ab21e2dc4494e4a8fb277993e790aba88256a2ab348f5469c41ccf33b9361f6673cd0f4a8a09a46fd6493bd51a424ed37d568111d7fa1687853c9c49e4b0f79bc48e831a2727728469fc3b64e7b21de6a182b3c20305858d53d5058b9017d91d1032525484c1440b561e354ed1aa2170520afd0f52c9cb29409f485a2e0b6d58787dc9d0f72a64e60cb1d1faed252768818ebd44051d6fa4e2661e087a4e81b0a126767c1487884b3e0ae5898872644260a216e5355054cc3dc6222898cf4fd097a9ab2d3c477894c5dca15246c5deafb01a59e7d112388ca990711044d3da9e4f0524a889279492924ee38e90944c5b953258281c5c73102da64e33d6ac3de697)
(k 9 13 0x7f37c3fde29f1178783fc9c4261e9b77893bc53e3ec7aa343aa85be7b10f7f92524b1d788ff1223992724b0f4da0c4da344a887a2e73418849ccee4daadfa22e6faac6fbec37cb28692785bc5eacf0f344de219f0510d19ef38ea26f199844c7c4d91a78b3c10579b3cb641482a647aa0aa70e54154309919fe4e1aa7abc5051276a92f7aa0a7b0d53d5e2354ed55a0a890a121a729aa9114e46bd64e4bc84c7d3723818d519e33cfea109972a0a225aa1fd422853120a6aa24448f2cf39c249183c63b557e911424469431d7287d45d096aa4419e73408224e6a13e840c143aa8433ce6ab8488299e8d45a6e1e20af327e6792521e7e8f38e9d4ed21e1d48167c14fb131124b44f64e67c143a9ca4ae0a6a8d544c3ce625a750f387b94a687387b549999e2274f4ad3d9391387c14fb0908b21271919e24388f4bc899e6cf3984c89f1e6cf40d044c838e832733d032d19e0f367a064f053ebd43a91d1cb0f1d43be5a3961e8121f05354fa086cce3aef10344ceb2f23a4692f3a898b94d30f45849e26cf4bcef76a6d2eb7)))
(br 103
(br 89
(k 9 14 0x10b3b44086741d62fd0817e9ca7916e45dfa77aac87962fb16e938e2089d061efd42c41c9d030502de3af151825616f1938fb3c5be1e21be4f0b41c40c4da64cc8991341d177e96edf11d85827d413c8de41a060b2704cc9e1649e26204fb2660ed339bd48490f9484acb4f158a3a20e52cdf7e99443c515fad3399bf130df55a1f097691129c133071624c879839ce1f09728939be858d337e262caf137e2f291a6ed1be3b5a71d7a94929c7e90f5bb7c34e4685a2e48d176fbd4a589ec5cb7399bf090738d8ed8782046953ce5a623afd0f68eaddbf1307fb0a7a44e122269b9e4a1102836f89f20d4f2782a44105849fc6f93858c24ed20e25a6f93c141e66f93bc54614b849da7711d2c6127d8a59bc89a85db070de1314a9be0e1c4ee425253b56e7387837c144760b0722683bec2c5fa4955b28313828a11e476a3a829be0e495055b8a5a671d2628ec9476a0b133bc3dbe10f9391316295839bc7aa0afb14789a1eed69a6c7888b9a4e5888879e2fd1a645df6f5408329eafb24a7abc47a9cad34c8f343c650fb43cf6a12268ba1ed37683da4438911449223c4792447149893b4c794f9744d9a6194952264e34d270e537d44e234d2214e4ac9de26913e44d27338df34c4ace2799bc921e66f9292724f0987854a4ef350a060aaf)
(br 88
(k 8 13 0xff41c3bd561a5d63e95f0d039aadfe2267757bf444d2e558974190b217333f47ecb5f6f50ef20cf51eab73e87991d425ca7757a843cdea435d620d2b7f884bd62650895a3aeb3fc2dcfd8b91d85bd5e2089a168b9cd2ef57da3c15584c8d0f16596c4c37eaa368f154c74ea1077d9e30b0df96a8313141898d383c3d2a1071342c78c74a99e30f928889d475a4e83075c252e4264f23099c75392ab2777a0ed3125939258ebc41f51d99897107aa9961292c3e1a21286a0e25c8eb7e272d0b742d07a59414264e44c5b9e7094bc8c47616f124685894a5a9737e2683bedea07ac2c93c1e829989792883d2c5bbad2716e9784c8c3d96e1ce0e458898dc9392e1ce0e7129292ade130f1fa23b4183b4dca9b)
(k 9 16 0x28c43c3cd321e21da643cdf848ed37dea474e542d0f21287bcd5e4250537dd6414ed15e69ce48290f76b7e26771d676bbc20a7abc5161eb134b84263aa110b8e9e6f10394a70b99a567987389c15d623f0503ed3d230b0fb0708e921a09ce0e4a4244f1a7c747d2654149616f53ac7e9ea829da242734e4ea20a769cd231369a3c3cda61e31d3ce4a3cc1bf4f488519a6f343c7434c8d48c9c245a71312748d138e9e6eb828508d321af134c7429305918a323ad38388ea8e2e34e269111a5088ec9d2124f0569bcdea1d7051ea75b4dcaa70f37a9ca494f521ee594887956e58887a9ca970f589a1eab1de929eaf10df488a737dea10938c8d0f72a3449c42542a322c732662864a84a5e4644e1e10d99bbc4e54386c95e2758e824ef32ae22488ef41c6fc4d432d0753891d5652d25a7589a4b0f768758912061323049c87a4eeb869d5421e66f14cab40c949393349de675a9c434ea1ec37c2d0247d1d12350d338ec351a7127e1be721be4e7589ca830f11a37c9ce60ea811c4590ca388b26f073409f4508e22cbb52e2849147499a830f6fc4e0a9b)))
(br 106
(br 83
(k 7 10 0x89a46739135591744de28b0e71eaf18f87ac147abc62ea31075086f52d2328c5b789072cd2344c2c922a382c9c8b891122f5113018983e90f1d244e51ca0b66f48c9e0ed3212266899a71d3942b71d394de34d3f27828899bc8e9caa112772b4e0eeb)
(k 9 17 0x23481aac4752584b9c9991f496070510f579050ef1d20a80abcf58fa2640c9fbd5c61233ba270f7787187385a2687c7499a27010ef8ea45120fa8bb8d2e21e9389bc9d0f34d0f1d21e4890f40c82c9cfb13129484e240cd389bd60e4145061e1fcaf1bc3ec3cef131ca48487ca48e9cb413e8728d338a267f1be2f0724292a3a83855c961eef75a84388f282903738f57890f42d03206f508b9fc4c50627076982671744e0a789ceaf227031531e277cce3a4cc839ce121e47d1b43ec84a989c3ca79055783ac2dea1f4f58393f41e26d33d8819fc1cf018186f24a82c4c3c91b09879cc3990589a2c40488a4626d3448839cc85a0e81bd4959c6af4b842e1e7314982a6e859df3321e4150f54845cdc4fe3a6f079a0c3de3130a0c3e261e22460a8b9bc0c8787d24296a8282a2e0ed375a3c7887abc61611d78c4dd63acf148e0640c37a9e2066f92c14272f11d70537941426471393878a0a6f202a306d82abc495e28290991c0e3e20675a8475c140c7493a90572a02978388fa8c859214fe0e2030748e129725292a26af14d76a0a0e71f44e132710749492a470184a2703738a125c4bb9c4fc37cce3af11d70704bcce4609799c7492c8de30177a6c49cde2031741d2e5584769f3349dce4943ca57010f3138784164a37c9c69c1c788734b8959be4f170f1504ed69c4dea1e2829bc77a8c4ce1683882c2c808eb078490b41dda974d9051a70b07f78c3c4a60e858f111d4a5e3258791326627e4b270ab0f829bc3f905958891053c51e779ce3a0d21a64a1dc8998bc61f170de0f273879131c4895591724b0f4bc25d6b3))
(k 9 14 0xeb3d4579ea2bd0f759dc20f1d729ea474b19294c3b88b9e6e5839131eb1f41cea4351d495627d0f58f87524ef51de26ed0ed2461e8f8e5414f64b87d8384c9da829cb0b27254c3c1e725769ca2260b1f578fd069234cb1d2232521e48bb44b9d43692e1f4914489183c162644c1e30b40d139f9133d8f33b50544c7c1a49194a0a44e8244c3ce83214cc1dea1ca8291d415530f1ca0e5a09a4fa1ca691d5054592941452e42e54cc1dd68f105939058988ebf4089ce4ee9ec74ff058b88bc2c43e0b137692545c88842e429983b949693293849d22990e7258790f2441cc913c4ff1d8bc15d62161ce0e89a0482c948392f899294bc82c9e16993b5eab31ca27e0a39448c14b31059c8829be4e143a0a03052a6adb950f078e8fd3b51d1e32520e8e8fa2cc8941d2748c162620f1d11111a2ec760ee51ca8e88ecb60e3951d27e4f057584f9e68fc1493a3f031294752313046c85e63ce5211a918282a5e68d1e6811e6698ec1deaa7)))))))
(br 106
(br 88
(br 95
(k 9 16 0x1b436a4c97a4e318a0a5a4d8ba5c13b83aed26276714fa1441e3a25e93a764ac5c4532f49d3b83aed2610b0f20e29307b4828a827f93aed3214b43d034fd174d18e5d9161464e0db4d8c9c4b712f49e067d976d34f9f4498995d85da3a7d458418389b526c707d4b51d8da2c26526bb23610938a4e4e738390b106ef25a710e2734bbfc1234b8e72d839fe8d89196683a4e7f31c8690d3aa5e8e22c8516e7310a2dd19459f53e46c83b1c85927839fc7fa0e8b0ff96a6629e4e978e89722c22e3a42d07769072662329327e4e5f86a1496893c2d0776848d0b274b61a990ff8ca4e49d323fd2749827e4eed42541839f576f529a8e85f32c24d8ea79383ac750d19625b1741883a0c434a3234b54e5d10b3d50624f2d7d9170beab0a22fcee126522a8e8ca20c49e46a7289e27d3f825e2ef521222d4f0707d84c0d6e5748acf4ff12324e4f0d09dc6d4e8b8979990f554f145c75de40d0b444839de41d4f0d1de83c748b907418a6c1d76123839b483996ab0969a448499620e652c67d127659b606222fb40c8e8aad3613076988aa3a84c1c369ce83c0c4ed298e8289f5223edca2074f207250e5a6a5afb3ac9cfe2060a3634762a40d15839f47d8f1858e7819fe45503839b5163b4474c66d21a8e92d7d9d52e9b0993d848c344cbb62a1a71721a990ef8788185bb52e24c7b11d878ed57e16394d38ba5c1df0f4ba84858fe1edde69a44ba0d3489270b43c2c89322c678e8f1489761272729aaec2c49bbcd3879ec132bb85a1e12249c2c49c3dde45c49c3de3153e90f12e4990f4cc2c3192624c978e91586bbc4c89998bfcdaaf)
(br 101
(k 7 12 0x63bd49b18e45e7eff21223285cc5ff0f13f968ff778f53fd274f94e12d479171323296bfc3b8ca256330909fc65173dbd58efb07f539de09ecb4653f952913d58e0ef0e2f3479231557aac2dd367f8f30fb0f57a845b94e4d90b0fa45c3e3a26c21f1d4b522b725a49cfac78990331dea0da3ea7c8f116c729dfe2645097489a1e859f54d10b3ec555ef1)
(br 99
(k 9 14 0x3ecd34647d8d37987aa0c7b2d2123d5f6ed10d3ce261cd272ee13231317f913789136983cda640e3309232ff41879c644ae12426329f7d9b47f952788d38f8968774669b0925aff13f4fbd5f67b0f325a4669afb848711173ce5afb7f87fa2e830f396a123ce32fb7aa5c39a5a459091098c9fca941896bfc20cf396bd42ee5a1cd2d38a33094b81cc97968aaa4491a4e8fa5e73a6c25a70711612d465f6f54b88ea32ff23a86845a5c8692a7396bd60ea10fb84a26579193eca18390f39c8c87acb552fb1e6899f7151f62330941919798a189c1cbe4247abc49a81fd2b191daa97abecf641c4d483adc79c64e70921279a061e72d8380ff633ce5b170f396a7f197dbd52e8f23a7986d1e71513e79bec3ccee24ef38c9274760ed3848f33c48f9159ebec9392d4b91d5552d69c1d2211579b4cf15789712d84bec96a3af11e25092e1f5060fa8325de7197f83cdf67b1fe7d896bfd0979a5c79927509277dc1deaa7)
(k 9 17 0xab34c7584be1a17d114bc445232fd7c91d34f396c24969eaed838e3232f37fa5c21a465da10639c669a34e5b078489713b4249996c1dfee71a6738da758879fee34babc75879c252e212978389f255ceb30a23ad5646457cdc599dc257097595e978791908ecddd6f12164249ba2e32977f9092a484c6496a163ae329783a3c3a9ea7587505f8b8eaf50752f8e225b1742502eb4b875a2c73907699f4848eb24e96c1da678a454e0fa8b43c899037a95e24445d22651d5d6f10fe45a124555ee7057c5d023c5223bced10671c5c45dcaeb038d231796bd4af329170b3839ca45bac45e5af523241d1796c24ea974783bcdb3f2069f9dea323a41e5a769073bcda22d091093690986c6421b0983cb4ea970ea099a7f1d77a2d0336bc442dda14e49dda8185184a44da21a8b21b093a885abd0915f2728e4fc0cfae74d8831d67d0ea1d5d63e9fc3a8729bc41cd33963b177581070796974757aa5c85847bac77a5c7d87abd42b7))))
(br 84
(br 97
(br 127
(k 8 13 0xfb3c512cb0ea9b23683a0c4b51d3aa8426c839f89b20ce32ee0f051421427b65abc7d93f41e0a4744b53f0750913474419b536c71ca474838bb394a0c75125d28296a3a3d6726d82882c746d41875c744751223ac72631b112bb7a9b5e20bb3d4b4449465781ee0a5d75c75422444b5ea3d642535178cd1c534eb4c4f58c9193d60b393951aa705f1caa720e0a1e33d27b172570588a420bb3d14e8d8c82fc1c488eae313f71a0e9526c9ba0e831199c9caa79692d20c36856e7e9997c713aa6c2f917143052ea9e3a97)
(k 9 13 0x6984454144aee0a1caa310544a2ad37d83fa4446b9425c892867f1d13f11b319c8e327f3d489274fd2d2628d72bec20ca125e3af58ba9c8b966284509e2b308d78b2e161668ac4c4b91a8e8cb7281c47f9ea9d231703da9e7e8ac7e0aaf0a12367e0ea41a85a61660ea93d3596f110659bb61612253cda46a9c3f9970b1229691b131133f95e2cc3691aa79fc5c2354e1773f34d122bd431f828448489767a3d49f2851acb81adc1e31d1b453a367e23e8329c539361372d91a2b13828d344c76a6e0649c4651125b0537d3c3384dd3e5a7f22a4651522ad393a7c989156993196c7c2465a465054b5420ca7f47c8f8fe6d4d88d0de8308d3f8de9127688a322360a9f53cfdf6c7048c0c4fe3aeb23a48906d3508475429323e83075509061d46d0eb1d69a6d8e0eb34e564b63a6f1214752d3a9192452d4a92d5988ea5a754dcbc448598be4dd1cea09bc2cdeb305f3aa6e3a23a9b489073f4b91f48c8aa0a55488cfe5a910eb5085d4b8871bd2310e5d69c742148327e8769aed4e46c41a6c46c2e90b3f82836c6d064853f4b4eb20b1b46a9c9194d8c893cfd1b8282891b49ceb5518e45cfe5a06f8d9342826f2e93720ceb3f8ea853f07))
(br 99
(k 9 15 0x117828379434f46478a24d387a3c4c52a23246c541f7311f65dcfe326d479150677dd7479c751313107829074a8f122afb6588abec9ec1434e224b446d44d382c1d4e1e31541453a3411f2b53e0a5854f7d91183cb62645c8988f32e9ef311345d1e53c1453c1e3a912264188ba332d7d896bee0e4649fa0f055349f848a0c5190efb988bb2460f2d4a8224de931f69165883cb44f63af127a1e72d83c154eff24e9f88f25a97091539073f8b91947c36c946582ad351f173b6062848332c78a0a11d7895b82cccbea77f8f134c1e2699b48d4786d2354f3f898ed4641e72da384188f79cb62e9725a23479cb62f312a226a25a839da0a8d27620d0eed8c92d11e8d11287898b1a0c2366296a4423e5af38bcfdf611e4bcb50512d8291d69a9c79bb42c679c5e5afb83bd417d2a13382c5c4560b1323a899e30f06d89bcd1e44cf508f8ac143dbfc4688f8a8f6f36587aa3a6991589c143dbfc8a8f6f353abc7f80ff11388ca3acfc889113acc423e433883d994fe44d1f3ac8df63ec991f67583869a9e3a096c1cff4190769a9c22705455ce44d0341da699139829338890592869a7e2a1fe7b264751319ca1c419a69f96becda3ec485ce485a67ac0c4b4754bc1dda9b)
(br 91
(k 9 16 0x38e0a43e0f2d1566987550bb450883b4d062861e8d16644ac645877c64f103b632759f9ca3b5a6a1858a79bca7093ace9e08937acca79f91f171422833f44c7c448a7941ad9bd670f828830de9724e3b61ea10de47942142379754ed383c74658378ff3d17669c1d4e34c53a3429e0a1a65da9e0f2d222ed8991722c768ea1e31732c2c23e89ccd174786d53c14968ed879a65088b2ecd353c1e3a9105d7888b82846c4ca6916464f18b9db0b22243c8ec5e960db3f4563f0547812f178e9db0b11338e7f0550abc8e92122f1d8382193337c75de40ca0a2f0f15644e2e82c74838459773781848c5e0a44c4662f0b2264cd138bc148ba8269c1e3a5d15e2570f41da66d0e59990f3962e8d478751a62168f2ac3ce505585537a3c20e75508f1266b9c150737a1e7e72883a1e8720e8f69c7566112489bc48b4c4fcde27da66d1ca8d0d39e8d38e9194f5cb1714246846b949169c1d4eeb078a5a7513424f0b40d2e10369c7d1e6d928b323446b4d1f106245a634ceb46c4c48d1a4151d69c1d4e4c453cb420c4b9d65a25c8336844cbea132c8f29c29b194d67e8346d1c25caf96cac93a5a9088f29c2267eb344de31d8b815ea19f8b34852769c4c6988fb4d1f03049ceaa196c1ddaf5)
(k 8 14 0x6d1cc1fe8bbd65a22e79a5c8b887bcd2e7b12eab8e8ab4a87889107fcfe2e87c75427b2ac0718ba1f1d828989198ec3de6972e8951ea43e0a4644c5c64c51d8cc3de6973690545445d1e3fcf35395453a448b92a53cc4539fe3ce2ef546abc34ceb478ed0f54cb4e0e226232eb9b9370da8727a9922de28f13243a0dfe1326507187aac3cced87b4c21cda75a5469837a1e1eb35781c683cb5fe57a5425476c2d5eb373878bd444c9ea44af3d63e1b42263f1d73c144890e23e59906877384766e4769e415114767e8769c1c4393d3d44f4ba36a2436a0e0a1132d9066d788475133328c36a0c4c642e373bfd4ebb))))
(br 80
(br 97
(k 9 14 0xeb12d13e4b63b2707120e5a0e3274649bc2e3b3f83a5c13e41c1e361073787fc35065513e465071b758fb12975c348ec1da6247015191d4048b845d0231c760ed34b883907435d66f05d8385d4b98c4fd2d4b882a5b07022d644b60f2993c35d671096a370d838ff41dd68d2020bb1d2370d83b4d22a7216838894fc4d9972313786c1e0625a23e6f0721a23b274b60ea7759130f30322681c8c20e5a4b493c74f24dd030872d48c1d8e2168bd3d3f07940d122023cc0e469fc7d4624441dda41e1a75083c84fa41dda4150b24f078e9e471a061f4ed476161c71d0ba4dcfb2183cfc0eaf58b8a4941adc7491194639d6939d60f2d4b90125e47a3f0b07911e918fa270310624293c74f22b72d4750120d2e23f1d25e81a4f0d48c1da6b713e27a9ac0483c352248c48a030720f1b1664f88292d86a0eb71c523273989f40449e0f1d093c1e3a41e1a4fa1480891c0e1a4360e91698ff2473711d8087b235231708cc0d3e46d0348846c0e03074593f20e859949a90ba59a65d1a620e870e29fc14ba48439c9c2b9214a6e3033ea7c0bb3303d8bb4e3b012522ea5a1f46516e859a65d8e881b4e1a911da45d0796826c85839ff278e876c6452d079f9a71d1197fa0f2d4092d14585bb434d27838a5b4e171d9093340c31c9c7a89b7fa0f2d12f81a0ed3869d52ebf05ba168fbad1e3fc9ac5c7f881859952e3fc2560a7f92911e3b9971d43616971fe26e95c5e0a3fe1aeb489051c675bfd3e1a646c5c475217f91d1f62e972ce02af)
(br 91
(br 117
(k 8 13 0x82a7c46b94379039791d435df331054fcea729054f9039790b778699ca5792d3ad6434caf176ba72c7423c81578fe5587c942cc99a3c579be3a2ccef0fe55095a0e79a690d474aa3d4526b71d969bcea41dca113218fe41e9272cb495a0e4ccae8431fe931337c742e907a588a56d331fcdf0d48c5c41dca51838c34948de5d48a9c3bcf228e7e41da628c216ef5195483b4cea4351d105ae8792be1b294890541d0334d3e1413fc4c899a7070c639bbe1e26ca740c1ce329090334c4bcde2e1fe8253c1dca7d)
(k 9 16 0x10341c929daa30ea76882b94fa9710b41e521f44524648cfae58285fccd1729c43cbfa89cb03097a89a6ed1ca69937768d353c1e1a911de1464b98f050a325cd39987f28c5fa5e7f018b8b31ca2329bace7ea303091976ace7e72a5c45c9fbb566d385849472d6cfeb317e3b566266790876377a5e1e2fd0f34c38cde978390713f8590b4063e77a8c4ccea42c93c1dda4fce53ea5d361ce8bc144fcd399c04b18919c6971de22a8e7e565ca1dc8bafda70b17e9b9066591f435df0f12e69a5a3b61e38cd33b41dda6a793c1d231d0833e883c74ed1f5a624287a5b2341c3b61e3eb4ce6404839d43b60e3b5670f24e41e061e61e2bb0f40da61218095d8798c839f9f4fe34c968d38e9019acfc53a2f2323a07f7691a2ed765b0748c4c25c83a06912e842d0793a06ed3a841d13b19fc58e4ea320ec707f41923032a84898e48cb35192f170fe63c4c44cfe0e241d2d2e2c71763c1e5a22ec711d8ba168389120e263b6067f24a1d42e8eb1d8b903768fa9721681a8e7e0fb2523eed12776c2c1da753f8ed48c4c5063a07793a454f0769bd47a8699ce48ccc85c9c32e4f0f3e9171a70b1de65c3c1f523139f8999c66f21687bb426682c762e85854d33779971d87974779a6719f52eaf))
(k 9 16 0x93876c2e7e28e36ef22e93a1e49c93c3cfa42c8b94eff1e689c3e7e202ef102394e70b1024c88ea06670f38c494fa1f60a414206330f8ebcd2e14ef309b92e878ec5c4761a80bbc2664e4bc3d66af2067d8be27f4320251898fb4d89ca070d1e21fe024dc74819332362686bd51257b1c25cfa41e5a42d07768851e4d320f2d20677a0e5586876a1a3e9e4854f838c148292386c0c415f7077292d13f4b48a235cb0522ea69373bca74cd179184fa526b83c35220fe3c4854590b69cfc39a24216ed4291b49d0f3988bc6c299db0f0e582c9cfeb3049e66a1c162e464ef878ed22e16970a0ace368788b3bce62152e2a66f29ced939531ca8569c1c8090d7793f58c76a5c8b858699f44f9ca96a2c0bf634b64eed83a6c21aef8791b22c3f92e1ed1669bc6162668da2f4326653a2f2707b9fa364cd0f4fd170b82822dde69ccc77a7f1b8085d24e69a9c69c5e0e918e89121a102868f61e7d069c76162448bb960a80cfc1de319a71d8b85d1f6161f40c6ed859df1d87a5c869da728ed1bc7b26a49d0b37a1e3a21687021c750f0f2eacd5e22c244faaf0e62449aa1a7946c29e3ae563843cfb194348ba1e8d89199c75168905d9ea5a14f592461a174a78e88b5ace514d90899869e4fa97093a590a22c7298c9363893a4d2e232c71df1b1ca7dc9ce7077f873166af22c970e61ed5e20e43458ed29d2e5d10e3d8d34b9f441ce647486a15a663923243071da7d91d4b62e56e0e5f243253f93f34d2d1db2115134e66968d39bc352e7511dae845d2e919748d9a822e0f37094b4e0ea786a4483824ce29793829e4f07638b341e3649c2f8e307119484e2978192726e4bd2f0369a7deabf)))
(br 93
(k 9 15 0x13d1fe87d3c39cf127a1e6ff30d130553c7c8790d1b5cee30e357afc7592d1ce43647093ad4f070b31672d83878a9d8e1234be1a2cd0776a5b09739031693e9db095f8e71ce95055c14f18f891c25ce3ac972d296b9e0ea70fa7a95ebf3fd0c8690d4a9e23d4f1539136384b4539b63ef17f87ac0c90a3686bfd7f350af59857acc282f5368f3394faa782817c3f92197c8e0e1f4839ea6d82a9c82a0e0e32d2bc86c261eb34b84ab8cb3739230fa48c0c2132383884a1b3338dfea71eab30239b60a2626d7f897454b386abd7f2715e43cf147890a62ed08ac34ed328e26d13754c95c9d2624ae749cc67d5f8eb1ce5fabcf515e7ac3413732abd7e0caaf73bb5670b15e20a7a9b45791343c3d074784251e43c1c41d0e76b9c858ed7386d3b61eaf59876833c9cfb0909748cfa85a0ef50fa1b47d928ed20a7d101239b61eaf5f8579eb1f11b84b9c0fa893d63f1312148d1349cfa246b486b18e83091053e8dac3a8c1d4ed3)
(br 95
(k 9 14 0x7aa123d4c38da4e7f31c3fd0761a5c4350b55186425a626cff63a7c11b619fc24697c258697468c718e8dbfc438c74d90769c24455318d897a6691c252ec336c0420248e128acd493a366392f0d468aa9c438a5c4d926c72469db4cda46cd30f146e521871541d0913693c167f472524fe124262a39d2986d8cfa9122a0ca1ae9a38a3463846b1ce781a6e1246c48c0deaab0c386a1e424f521220dea85698d342d2721669bd445e6a10938bed079390143616c34bacc42e0a84aca8683e91a1b6530b0973e8db05135469313e9352aa96936cb36c2442cef3e99715117998cb17e4e4ba2b0d488974550d12f85a3e8da2a495214cc38e1299d3477a0b15659092668da12b31df15869b49090d999099f899c7c30c851b98845d2f98a13214b91b22e77b2c39e129dc362a8d808553bcd31a677cb48490990bb43fdc669a3432caecc64e7892e1e298922cb8a9f4829279292b213254c4505313092e8ac048e3bc76d2c77a5c82c9e9e09785a4ee3659b44b93313331a5d152ce4e26715276b377c361eaf)
(k 9 15 0x12f0f3bc79a0245d150ef2362e975591749c970e53ce4eb320315828ff11b0b27c26321468ff44cfb0124e7fbcde22628aa344c4f346c5c0faf11e28d98871d2d1342e2a772660711de428d9884691c3c47a3d8fe4f9f4a38f1899c611b4709b3d799de2a0ee7959c9c4f5e62cc82931599c66d858b32629ebcdde12198bcc82b8d1a9787abc5392a2544d4ca5392b0d3b47d8719592253a361222a91c24849318abec919018ac0c4fcbe4484493c9f97d1a4561b134d9171964dbfd0f1a64d94e43d961ce23da66120b2736cfc79853bcda6738e77f84db9c46d1736b4c3ebc6021a67715d69a3c46b2e1f3111a44cf30f39890589c3da634d4e43d0512f49de687bc5961016990173c4d371557b1c24e21b514fe17074b8ff31c3e9fc3f9d620e7d63a0c4889f1fe83a45d648cf11098f9feeb0e5829e222a77224e37dc9cfe4fc80c7c4abfd46434415094364683a44425f61b48a99e0e9f093c25157db958e8d084c5c86bfc25b0d46c1d22123849b4839638ba128d80838e1a90bfc3691a14192c9d053ec5dca9720a8089fc4c9dc55f608984a2afb14136c148a915468db018f89122a5060a84b9411a90c4cff018b880d460ed353853bfc4f9224560224a95c2c59997274b871a3e9f2a2a0b94914051b0525a2430132ca74690b202a732cfaf111747e022131f759011ca80c7d1e11747e0ae522f0153b4d5ec3))))))
(br 88
(br 114
(br 70
(br 95
(k 9 13 0x26f3375832cdd870313645d5e61bec4d84bcdd86758eb838751374bc5c75aadff110ff53825e4da684bb0e6f030eb539599ba92ff48c3445d5e45d354352221b1761867c6c96a829ac5d0d7f91b2367198bf487a5645caf9b88da1a22e6f1713675a9e0e22cc30a6506b660c5c608a775aac22ca61fa8b418269fa8b39b3dff1d0e63ec93a3691d54a4c34be0f6af5393557c1fc9e2bc559cc7f228932bc970c67310739916b65f073b1a0cca14c7fd6c451224591d4d52e25ccf39d8c9d8eb40e6625e5e1cd8e24e9771d349a25c3fd2ec326c7f93124e9771abc3ee6a1c74d2683fd1b98d2c97beeda46cffaa9cce3090af1cdc686896d05358f92d2cb3126275cd6364262a1fb030ab81ccc25e06c320efb21a71957091c655d06461564cd9eff073a0c1e3a1ec45cdca706e9f94d0f75126a0c458fe29c714dd2ec30fd29ea5c6d1650ce320d8e247072dd2e5f115638977fa6e4561aaf09a4c4e24ec8fd2d0626a988fda0bfce30f6c7ad8b730c2996ea923c4783b40d6e979b9ce2ef5)
(k 9 14 0x47d3741ceb2bc21b0775a9c3ccee719157d88b9f6af479073fc24eaf2de6645c3c23c85abe2afb4db048b88bbed5e47cff4d838deb171c6ff1fe151969fa8aabe2efb4784dd0d38deb1722eff07ed3e363ad1786b4c13547bd63e425fe137479fef538e2efb53b0c869fa5092b38c49e9224f55a0c1c47cee3f65647dc65253b50498a5e93d360e9512e4be0e534fd989f68f8487db8c4749a24ed386c1d223cca122a50bec849177da3ca707d9e6a79898229c23e6afb8a9dc879f6e357869a471338cff0958a92312b2b38e12fb6191d0e623c44d8648a9d2f2d1068991553aac8f847cd6260e611e73838a723d2f2d4c62e50c5391f4d11f178abedeac7262869d61fe3f662775789722644e5aaf7a831c8b28dea5f1ea4e4eeaf508c716e9b9372abac734781a6af89bf40eed3a7c249b8aa578eeff2128ec1c44d0d475274566e23a8fbfd0715f0d12f1396bd54e1eb154248f21eab1134765a87bfc7f8a4c26464cd0f8ec3536cf))
(br 74
(k 9 14 0x1d6578d36182ad5e61c447dbd45797648d2734d8f091e841ce70950d346795633cc7878eb1d6ff2bd2320e91b1c7a95ecf50845d2f84c1da70d2620c3426474daa884b1c45d5e6187ac5d8efb21e1770743cc618f0f9490f67863bd4426567ab0e2e9718e45d9eab20e4d90f45d5e22ec761b4e82424ff2bc4248bbd69ac750bf41fefb4f92745d5e26cff1f67f9e68babd2e47c22d417a92f07141838eb5592eff5d9371370f41cb1a6eff136286ff15e5dc4d5645c9bc4d2efd0fe44d1755891c347ec5c4fdfa94c4d2ef5678f50fb578977f883a2e89a5dea7f04ccad077f8977a845e821ec9794bd5f72712e41ce645c89a2f391432757844d9eab0738bbec8ba26977abf58e1eb131524ac63bd5fb17038d0d0d44e5223e2eff0719ff174b84bc5d5e22b4349c3d62efd63bed861170ee61c558efb097b3e268785792b4bb0e2efd13675c1da72d)
(br 54
(k 8 14 0x33c7d8913ada69f1097597661a5c45c71bfd861027f91545d8e1fcee71b0df64750d12e93cb484a1a83bac24c9163abc45dfa31df614440d0606c369a9c41cb767857b05f61fe4961e4956e38b3d2e0fd9490786b3da69b0713fc538e2eb4f8af2063f62ec311d38bfd263fc53a12eb109388fb69abc435fa0a73d8e271c5df629c7124a5b996061c5fec34b88ec35290ea38bfd361f7290ff1cdfa4d10d69894c356e4dc837e944475a64d96e6548afc18efb5788ba26af18e5fbfdfa15e45dd625a7f26dff598682be9b0d2367f94d86b3c9e8fda091715ee319eff9a8ad95ee3a6afc03f906fb93cf441d053512349dc68f9277d92783d34e6c7848418d329b1cbf17eff20e5397620ca767869a9cff28669c257eeb05f94e7b4b8639fecf1fabf45abc434ff5f8ff67a6e3aa1)
(br 66
(k 8 12 0x7aa13410cf84cd4619d67f87faac4b91763bec0978bcd4455272732afdea33c69a9ca0afe125d21e3d453bfd4319ea955883a9da629cab3d434e2e34e123ac93bd683072d212f4ba1839b3d521950f187375064eff5f87f19f0b2163cdff4120e41d7e639cc49d0b679073fc53c9d7e194ab2fda6eb50c7455867ace1e424839d6ff1077ab1c4ddd6cf5089328425d0f32893bad07aa82fbd453bad427f5f85fa44c314e5fbada70d1f6226c722ec34b913678970978b9a6c31a6cf5383990f55907245a6cf598a0bd4ff113283077ab1d4247445ccf27aa0c1ce7092468390346d17a79295064e18f1723b0726a8ba531b2f89f282a12cccf2830739bd453a1240e2e5041ce831783845ccc831cd9eff2361cce3939fe2463fd2f418bb0d7efd)
(k 9 15 0x911ea8e861c95fa30e1a9721e18efd7da3c455ea41e3a16e69b0e1a3fc94bd47abed2510d4bb0dfabf24a23c92afdea136ab2164dc3c838a926dfebf34e3a23c4bafc3ed1e3d57e7311e0ff8ba5d7ec317e87a6dfb6910930d2e1fe83a5d7e2fc5bc3d1e33d0f1fe83afcd34d89121e9723c879a69b07fa06c34b899d25254dafe1a65045d867ab1df63fcbb1fe3fc5dc4dfacf558ff1173ed137ab1c44dea7f9137eb3c7a9d6b7226759febb0fd4be2644c3fbec7aa5689bf62e38cbb2267f226fd7fb0d2e2dc7ab3cc3598226977fb0c89a9e99a4acf4d8f530c75a3c759fe928f57da7c3acff4582f8e6718e391bd62e20e152e38bbd5f61fb1712938e2efb11738bfd86970fe6987dd245b95337328d32dc41d164baa49a9121e22c61a5dfe8384b9c5257da6d7f2d0b72fe4e5187ea3a96a3c7f5d90d3fcbf26e969f6c74b823d46425173f8ff48d0945d2f0d14645cfe4ad174bc75d633c8ea5a9c891c364e5f9fc86886b3e127da5d3614583c248390925a84c1ceb5baec868f57e9178e8f592afc3edea3ee123ece320e463f496bd4a492fa6a8b0983b1ce6a1)))))
(br 118
(br 74
(k 9 16 0x194d31de8321a9720e2ac509a67d779bf1312d4b859c6cab6f83b91f19284d32ac977790d25cb37382ccfe47a0ca112f4ee330d83c249b91e4b52e2471325b072adbef50ab25e261a655cc41dcca2ae331512744d1979a5ddeaf09153855c25de26cf528448aadbe284fb1e67d9571557b2c4193f1e72d4b89da9afb435a62348ca0c95b4c419e687996083a6c64269ced38f8f329a8322e79a5e0e7311e55891a5ce73f9311ec9769a46121f6d33cc45c4fc65f61278cbede73121e19443e77197d8cb0ca49e32fb79c555e106f3096a44838b9e69715e2f92eab1274fe3212241cee2a1cc81a449fa5a838b896c5d1914747931564650be57a628d9fc55e6fb7ab1c6f9ce4184b97707206e74790720693b9e1a12e69a44bb638c718ed318e1946f2cdce69a441fdce831ce83aee7611e1162ee5b374352f0712edf2061165dc1e6e17636cc5151165dc1e3625e958fb152370786b9cc6c3)
(br 66
(k 8 13 0xbb08391ebb2763291ebf8686f9237384661aa183aeccb1ce83849ced178690f45ce755afce70920e4b98e19487c35356088c9a72753847bbc43e129721ae710f8e8e784935424cac12d28c83fbbccad3598a70639bf3b91aac8abec6f893bbcdf29cc72faa2156df1566fa9cc79dc65969105466f0d509be2348a92345556df6591922afb63893c1c84a4e81a0c9f10d9392381886c9e0ebb5fbd427f194798e6f90921b470c1479673573893a0d7e14f1b23cc7059a5ca723e0e19d7e51dcf0d12e638b321a8f738971195da8439d1986a3e0e4348f20e835f98ebe4648d8836988319e0ea7142df0fb0ce41c1d4ec711e22a86a0e46e329153b9c40d0733afe76c3)
(k 9 15 0x11e4dd052d1448e97679a564db4c8497642c24c8f9dc1e3abf16e659366985dc1c31a769b2657e2ed426513e9b8cb8d8fb6386d98899176f31a74546d0d0f330df6c73d843e1a9b9188f17e932065361e86a6d832511e5d8f3638bb31e1e06557b2c5395ec327e57986c77d8af2265f15ec12761468e95b0c4ed22a708fb19be9b738c70c779c649b6984f92639d367309daed2618ce74d93e810216af5da4c85a6cca2ee330d0bb4c9264f849c3d5ec72124595e28887a6d828f5fc543cd8e20ebb50857b2c27e2a22a835388ac651ec77d84590349d8e9f1be638c71ce4e49e1631d0d8bc748592d47439c8c4993f2783aed7ef509b9888dc1c9b13785abc83cecab15ef38e8778672bc97879be9b20e739bec320ec712e3990d2acce1cd06bf848c142cdf18e779becb48820dfb311865f8ef37d361de9b1175f9cd07090a73bd1784861a9cbf26dfa435372fc32cbf57c5e171d1de558c7538c715e5398e6faac37e466099596919a832abc20cf38c8fb23b3757b1c2c8e757d37319379db0c3cc9b9be91232af6390726aa3a6e41ebe630a326ec783ced86a712737cb729c53aacc7488df618770ca4ed2724f1779bec9d93b2ad2279c655ecb083638ab3990b2171d2929b8fa8ec3d5e20e81cdd0d21a4753b9b98d86bf0bf32c4753b87b051e4ed0f19661a447797e38c261a3bce711d60c3c84b7d569b8a82bd1f3746c4bc34538978388f6f98c5b91749c8b9e7155788c957156fb2c79a324b457c55f6186830ba9125a9892d839274ed2f8abcd4e13f938f38bbed03057a7ef37dc5596c70739398e8184362f0b0739b98e96a4f078eafdea8d)))
(br 122
(br 70
(br 103
(k 8 13 0x31c91927899fc4a8df1fefb21b094da5c3c4eb2c621626c728cbe4d92718f4739a0c898f14662e205499191721251e328122a8392717f638ba1749a69151278c8cb8a96424f558ca06e248d131277fafc85a262ae2ecb0c7849fe20c3bd8e2e2ac96b1e26a79aa4493a324fc65abe2a4267a1068115e4ba5432c8f8bd34408af25d2a44cb3412127fa273596858d3347956c72a296a12a312d519f4849094ba6c45e2a96abe1b2b15e4dcdf8a9133fe5a49c8f0cb5789b9f916f126650e7e4dc8332ca4a834396bfc99853936df96c4c658ff53a26fd9a8970be4dcaaa32fc918ff44e6644dbe9b0af9b95615f41788a0bc52737dfecb2c93386c74898ff8e8fb18f331ff278c84789563bee2a1418ca04455f6282818cb1e12f3)
(br 95
(k 9 15 0x30c3acc72fa14839fc48e0e7fa2c839fe731199793f3f6464c62e41c71c2c4261a55c8c6392d71891c561b17a68973ac20cae39957230c78b8868e7174b91707b638e72746e624ddd76b18f3f2368b8571cc9ba2eab91bf66a075868ca2cc8c839154350709b0991893b8e174d21a7d9fe3fe164c52314eeb8dcd6aa910e629d098683dccc93a36931ce6a1363dc34e34c87b10d7ea4c738b87f1cd5623286c9c9abf44ccdf338e71523286d448ca2b3f2328aa6b1b0971ce2e2468ba5c3acfe4bc344baa6b23ac979acb4ea1cc3ea122a586277073f91541ce71b09117c738bb1c8aa12455514b50986bad0747152868718eb4ce6f0b045dc5be50d8e86c1cc611733083c6cff54886c1cff4bb0cdf3a846d86145be49e83079d8eb3fd5626696a7e4c6367b0419fc8b214df2a47e9ce370714b8d88b2bc739bc5430ce39688f1ccff4355e45a5e2f1d)
(k 9 14 0x23c7f9c63fd36465154244d50d2562f2d47a5c0fea78d88ba9dd6830a38396e26c9a8eb8ca3dbe0eb4546747c5d5e2133510784c34868ff8c99c591fe9b1094b4ea954bcac28c78b7c6f9fe974d8eb1fc83a8ca6a2e454eb9babc8c95e44c71c5e5a974793b18c9b9194b9071753c74559094b52e30c25ac38ac344b9f673478c321a5f22a731ff5541878a331706728e2f4d12f35488af25c22a672f92e6faac868a31ce5aa10f64b90920ec39787d8a996cc484a5c8485197cc312a549ce5b0702c92ac3afc562e8f9594122e4b60e25e268f1131430731a7622686bc43d92f198b956a78e8fb46c12b277dc251d24e12a54a9c81a128f3d9094bc642325362efb3d92711e4a9cca983889a3ca74bcb4538a78c93f14eaf23df71579b1c46e2e18e93952ff8c863c6493c5df614f2715f170af8bbfc7995122caf4fe2ec71fedf232476262de164ac997fbc43fcdf1e6c78c879b1e2efb3d893a06b711d5385f55b7e4622eb712f999e68b89fbcdf6c705bcdcfb85893bede63ee2eaf12a5c54948a568eb7e2acb)))
(br 62
(br 95
(k 9 15 0x4bd1727e7ec8c8bc648aa1a8ca164347323298a5a838b88116e7391d3424ca732ceb20cfe0e633c9d074d9194b56f2905493703339372530746c94c9ce61d683a7f3b20683d345396e9b8a0c0e0f2933d163fd1b253076389b2dc8512242bac4890ac723618f2f849ccaea12a099c9188acbd1f4dc5065307819078d9154648f38e7e25efd63a2ee29f07319c94a1a7f4d88d9d6a912311796c1e36759fc0ff173fd26c7418a9236733ac7d9fec74f91748d191f683a162bc3d92641b1c869fc849ce2e1ccfd4fe474d08320e933f8a719d3621aeb37d6f2948d1c24eeb86893bae065060e5c5491330d20683aa64629254c6d0733dfe1224c907499066524a40c939b9068f85aec789fe26f3f1431b19f2d83a3248ccf3acff18e24dbe1fe830793898ad24c483a4f41b896483a2ea97e847aec7f10a489763fcfc9fa6667117548a9ac89f24c479fe931b23699a2a7894b4fd334dd1e8b26e9389124c8f8babe171d)
(k 9 14 0x14f1b3ac5baec3cd1722f1f3fc7fcfcf68ab1c26c8f3f9374fd162dc8f29d4611e33a557645d131fe27e8f899e69508b7f9e689a9d8ecf1465395e1e6af37c96bfd9607547cac91096c549fc66529f08cc567e4551696883cb5fe4fc2a51e51cb48b8ba0c8a84fc9e1249d1927eb79fca9968caf36384654e8b1224fb7c4d9224f9e6af00a647cb4fe7ea0d2a232833cd4ec767bec5789b6f87fc754e1f71523aff22649c8e9f6fd8ab7d964750b3fc1d71347b7d760a78ebfc48a3b170838bd34256fd4794e1531d8994d2e3297dc558e0a31fcfd47841bf54f17014f3f45c8dfa2be2e20c41d3632fb1fa8c84d9663aff25228caf9593e4dc9ba3d764dc9b14649d3757b2e3b0b67bc44756e6f95e07396a52831373ee529f21249e5af329649e6f1d638b71098684ac4dbf231136f96eeb14518f290e66f8f363cb52a4a4849094fc8c21693d3d3f3786c1d7628c4594649d2d4258e8307f31d0621a7f22e469f0af31d5d3090942840a8c89abc8990941b1e4ef321b1d078c2d13ae81fe5b1325b074a8833c494cb42de132325a579173786aed9ea1))
(br 74
(k 9 16 0x1be83b0ccf2ac638c7848c331e82fb127838bb858bb84a84578df618af49ceb678f322afb40d8f190ff247074b883a5d061be7f2bc48e0e45dfe9795894a2eaf37c6f9ecb36587b1fe8ba269712e41c1c7f85f29a948838b9ec8c8e31868f20e2e977dd1c4b9077f8a91869709a0fec347bec4bc9e2f2b14222a5f558a6c644f95f272a5f60baff2329f0baa722d2ef36382ae478f7357dc5d070979aa47131174652e08363c5cfe287197fa0f470899dd5e3c4a13ac8b85f2ea0cfe48cff44d2f2b00ba7f7db1c8ca2d062bd4246453c4d2ef36791f0949e69763859a46a16f8551fd9f130f64b99eff0fe1fc551be73938c34bc1d772d1064652d20f2b4b8af6582267f49d2f2d3c445d2f1963857a852311793a6675c64458833f9474ad2f2d08b91a1618c7f2bc57cae2ef16784a60e7593367a844b99f23127948ff33e6b2d1d6639fe67c647598e4cc3fc8c9bc2d9ef15dc3442437e0f2d4b84fd0929b2d3aa5e5641c97418df0f17f8f16f9ec3ed176facd9646d0711541e52fb1421fd063ec4197d5645d3f0838bcb48bc252f471c6788735088b8ea5f4184197d562533f26a30e2f2d22f094bcad8e13e45cc72be8eab053c5c3992d91bed13a3a5c3c4fe3ed2e13739c5c4b4e6fb6391683678df18e41dfe67a0c919665042f9872983a846f91367aac63913678c383889a2c41e5ac37fa5d76fd)
(k 9 13 0x1e25fc9ca91233ae0684cd49385f9f7099a97433d66538cf4184fd05295f8638ab65c64638b36591767bc4a14092554878b7c6faec2acf16fb2c4192ec70928e393c2c84c5d2e0e393c2d1b45d662448485f8d8e69f236bb91afc918bf26e65906f18584fec2918b85daae26cf9abf4aa9420fd4fcbd7e19f0b45de227ca7212cf1fabf918b341cbf33c558c329e321518caab335f99c5faaa1fa9f20699aed421febb8ca2e5214ec332c7194ec70e39383fa44838b8bb2068bd8c9ba4e8bc6d0991831cdd2775afc5f8ce143232675545839c8e124cceb10629ccf1778b3e6b0d14e6381bf331ff3f6193363c652e31ccf454678b36f916fd18f1b55883b1ccf11622e6625ca731e7e48e36c350811e53cfd2eff26a5489759b7c3fdbecb08b8a889a5d352a67ec713f2668b7f847a2e1686b3de2049c9e0edf1faa72163fd0b9990712ec337ec6671e25491730e161749f83cfc9aa320cf9ba2f330cf2ecfe1633c50d3367bfcb490717107a9aa5fa8b2167e8fe5490b9490b4353522ea9ac9694d5431074993e48ce353c9c8b98645cff0ba4c6d7f1d))))
(br 126
(br 74
(br 97
(k 8 14 0x23d8e57a343988da34fe37d1557b9c57b4c9aa5241e9a8ba5c838a16f88b8fefb34d8e1a6304e63fcadce22c7f84934cb4d30d3466262328f7d896bfcdf4d8ff7188f37e0f470a6cb4d3a28c14b6623fcdf84cad2e750b338c96886cd486d36aa6f7390712786b9c6fc8c2a483d0d17a6c64465234adce7f94d839474ae2f2d4b8af39c25b4d37c1da69111e25dfe0ff270de478ff1b20ed37388bc1c6f2368b9fc8da268391941e2e8f20eff63a0c11f077f86fc8c2f9be0ab2d47c1d4231c71a32ff23225f4d96c1d2e4bda63fc7712ee31be25f4d4bc1dcebb)
(k 9 14 0xa72ec6f17667a0c3ed829719e116752469dc3c4ca2e67d058e1a675282505a6cf5d89734cab20ecf196f110767cb46f99e96cd523130e625c735989712ed3127a7a0e734f8a08ab38d3f0f14255b7d9638ca6a5c59956df3bc2474d509a64bc1c8d94d8c96648c97a5b0d46e0e2830f20e25e469f71b9d762474d0ff2711a48e9adf10673aec1dd1989893a7c3ba334743df637c69a47173ec9788f8b93b2ad176fd065648d0f719451d52f1415091a41ced17839cd8f090978790d4a5de20cab24e2ae1eef37d9625d0f091b4e0e879cc9189787aac419e2125399bf2d3061e3052f270fe1fe1e6f92d0c2c125adf4b883a8e732ac97a1f0d69c4d9e9b1ce46556464e34b8e70faa121297839174c437cea8b9ed964244ad194189789cfc4b6262267787865907298ccc49492e4a633076381cd3e5db9c488ea8ba5d8227226e1e8d1191bf2d89a5c879438b9438da3231c9713396a3673232bb89aac1772d8992d26e1e27e2ec7333917418c87741d198ba0d9eff21ea19a6898d3116e30537d90f69cc4da43d1726b1308f878d314d3efb8a86345c7890f45d1a55c55960eed30eeab1be739191dd561dda7151c63b87fb8d16975d92945c8b8869c6634561e8d22e3ee3224c631f673958732edc6e71f67188690f71c24c63ee528ba5d822368baaca1bc42462e50dff1903b9573365c3c2627387bec1370f4685d9dd2e1393b99cbb24557131f61dc5343c910eebb89b4d9eaf))
(br 66
(k 9 16 0x1373ba0ecf1de8b8774661e2ac8ccfdbecb05999dbe37c8d33c4697e7e53c2a6b29ac5c71a9e36bf22e45d7e45d0753b4c3c478a9d9e27ca70cf53a34836585999c59a073f22a2ce6b1b1178d9cc86a3a94b8d7f270f16f847c3c91a0d1d6399e5d84ba0e8f37c14e8d27ef16fb2c4b9a614ed38391b34ceecf48c4c7392e13b86a860e20e87a5ce71be20e0e46487a9e97c95ce7359859bbc45d2355b7d9623c91b8c48cb3868b347923719569107122eb3559cd7e34cfb1f68790f8bcf4478fa34c8344ccb156fb399dc7d92f69c1c479568689aa4a9f39afd9f0918e21a9945c858e28b4257e2868991328c36a0e32a714e27ca736b2e7e0faa10bb50906c71162ed261b50d2a50645ce6bf83820e2e8dcf47743c9b8a3659394d445a871d46d4ef10ab22c4597653999373990f49d06bf67bfc5d9060de2ecbf2341d8e20ebb6f8ff09aa8b0934cea41d767721237e267d9454760e5f1fe834b8a10eef16593f08ba32839c73f4252ee71424adce2444962e6778b7d6639c20c8db9e1b072cc40907869392ed1d4585d45d0d84a5d1e34c9184762f194b84bc5de212f1725f076999c465ce16cb37891541d1a4b91721a94c1da6912c6436122cc33c1e3645c94c1da6835388f32cb3aa271a9c8d91e4592b22e9fd6d2543438a2c868e2d34b9d42cd3212785c947f97c714b93548cb18e3295399c7f88ba0e8b9f84d5c7099388bc348a967351324962ea98d878c544a61b0769a0d7ec3)
(k 9 14 0x2267f99e3fd7f2d474faa90c391a0e67909a685b97e6397c6397e7f987071365fa5ccf96c3498a1226c8b424df30e3a424c3165312126f8e331d8617ec32cc76e223a61afd5219630d7e910ff6198e67c261b55030cff1ce4e834ac38c3aafd2b61c6c41a563ecd34dc4e6211371a3c77a269b12334d361c4ef5f83ece68f1fe69a6ceb2b1274d8bf17ecf39a0e12186a71be9b2843d8bf6793437d966197e8b89b679644799631dc65f88f1fe6fb2ce32fd860e642d2e6fd5536758e83c55e7718645cab6591b1dd9ea719e1df2339cff19ef10eaab1aa6c578758687533dfe3987513556bf48cd444c6a1dc55a9d962ad275f8ab059789567723a2ca3c8b91932d228ea9c488e61f735989558eafd5e4348390689a3ccb12298a3a8b9079da9c8688dafcdf6588ec5c83ced4e356188f2ac678e33d0c323acf1de8786f43dbecb78857becdf558d4116618d5230d4d89593614ec38c8868a77899c4098f3f17e3bd0f4db04658cb958cb87abe4f4d0bf8686f987239e8978bf9395f0d0e73ee4e236a726cc391cf68e1972744e1f591cea3a1f310ef959131e343ac90f98c74fb15)))
(k 9 14 0x46b1c24f2d4caecd3093cb576eb1a69b12545e2a7590f3c59eaf20e6091967841d32bb1764594e3c423e6f1939b3dd612e459a6cf305360fe9929d5e31ce7182465d6ff0c7508bb7387525e634b875535a70761d14578d322c4590f1372d4bbfc14f1926d164b485a2ed32328b4bbac55a1e2866334de2af67883a32ff63845e321273ac1e5a9720e81b9c08394b1c97a169783b4d866918e33c3fe32c7418ff2bc7595ecf31cd34f863b0c2bcc7969ceff0af67bc6560f1579fecb15e7fb1c838f141d36cf87831d87190ef8aa0ee71d6f10af7592d3ac63b0e0e106ff3bd0767a845799ed35d9f4878ef5588db0dce2ad171cec332860a6c2ecb33f937079683be6645aeccb20641dfe49e2ec70a1936ff12f31c1d2e41dcec38c845bbc53b2c15f2744e2ec7788778b348de3132668b94f273ac25ca729a6f83b0da691083cb43ae332b7f859b9d0f4b5190d3a2a5b0797851c7598265d2e3269cb62e13e619556391934d77079190f39c3bd075db4c7f92791d5441d7687883cbda620ed349e46a1025d77079390769cb48390620e979584ee1f0763a36b22468cb1d1711731c33aecc11865dbae32ff17622ec12ee32ef0e3638e35d966e79a873c9c83c8c3b9c683a844b98e31d0687a3431ce720e9f919179aa4e12e69a449f43c4b9debb97c669b09)))))
(br 96
(br 118
(br 66
(k 8 12 0x41477b4c8588741612bf07b899221df274253e39d0761839a7c4350e49e0f1d13f095fa84699421ce5fc2c5f9a70f41d0e1029721e73a0e39d074ba1e264344350e9711b48d0e82a7e121029734c83a0adf08ea1c9f868d323a5254189a5d021fc8727c43a4d1f0f4d8e720e46c9f82b7d86b30ef39c679294d5ce91898cf37c970cb9ec5c4ba2eef26ae71be2fcd38b91373889a3e95d048db9dde730e7598d347848e86879c57e37d965050f77a1e1210969c4c63c7c84bbc81b7c3392e46a8248495a274112e8f86390cf6123ccd38ec3d36ab)
(br 70
(k 8 13 0x21b090eb1d1e68290910539cdc245099aa0b0d5084bc3c419de14989c561e82c344561e43e0ac74dadc778ef868cf31d9620e778ef698874ec9a9d5ce82c2447df621282c7dce1474edf673c550583b0d1e093bce12cf11d83a3c4160e6792377c3447e0a7d8cf24f0583b1d36a31ce4adbe07795cd5de47d231df2b5f931087afdfb1d0e78988ba3735778674791748d0f40d7f094391d0ef8490389cd4cb4885b9a663c7c43495a3f09455a6ef23e81b7c8a897416128ec3d36ab11b24f0f1e7138490f868bf21689a6c4dccb44e3a4f9e68921286a840ff1326ccb4889b799966a0ee44cdc3cd123bbec8e8932c31387a3c89893cedf6524ef44e1e9b0817da163f50b8e89ba1b3324e1ebf8a886c9c868f39ac7c43d1e5fcdc4891e24f53435371304dc9d3e79b2e0aaf)
(k 9 14 0x414a31ceab23a89a6e25d3e1fb1d558d321277b9c8fc15468716e37cb74f90739d46c30f22eda634cef1a673a3e77cd54644c3be128194f89cd55645d0b216ef3ec4f8fd8eaad961cc51a04511094fb4c7ea1683a128998620a899aa5c39d021be77c24779cf139aaac4e484d544b90b44dce6f90977d15021a655bbcdf1de37e26e79a995669104ed2f779ce83d1692226b739cef9088944c5556f2b9a81de9f1cc8f23a0e71394adeaa6d08b9be77cae124ad3793873aac82b3c1dcca479035590326edf49ce6b789cd5224d44a56e28f458594573c4ca2c248f8e77e945858978790b5f8478e75583c750e41449e0a49e6f0b23e24492d666f031fa12e5d8e72911f44e6b4582913819130d3a2c7e12e7084c7493ca6aaa290910b4ba4e23d7745a4c1c4266a44d0940d6e20b4585b7d86a11158790f3bd7e504e712e49a2b0f1157dbcc739f626e89c3ce73ee2a91578cb102ef1df2d10977b4c578af4090731d86fb0ef90902e7518839de89aec41a1e23b0f2ec8b2511310794b0c4b90b19f1341d765717e5b8fb1ce5bc2e4273a29d5427d)))
(br 114
(br 70
(br 142
(k 8 13 0x75a84839fea32bc31d0f4d84db3cc713647bfd5622444ce63da843890d2ae569b21e21d377fa3d5e0e65b98ea1196af11e4d996a337ccc226879dd5e2ac7fabd7e41cff4d84d9c65f87789bfc7e9fec717f070af9ba0e6396d428b17e3ad1e3ac47a269bbfd1232c26f07759fe8f5183bcdcc70ef0d26e7e9fe86afc31d373f4ff2693986a3d5e3fce32fc8f20acb051a3cb7758b731ce623cff10b3f4e7375793444c5796c2be168f9cc3543171d64d8639fe8f1057fa6d4610d82b2c3fcc747d3782a3d5ec310e679e61fc8b1fe7e9cc3990763add4221ec721ee30a0a84e647cdc63865d05c6f311e719369b8e3878a1c5d7eff57846447cde2efd1c64da6eff119143378b89b25a9bbf4a592f3fa789748c73a091947c1d467d)
(k 9 14 0x38cc717e7f98ea128c899137faac8f9fa858bf7fabc42d5e2fdd68988dafdfe8b12231d033ac479015fbfd563fd4623c4ddfacb202bf57c5c7f885a069b5b91957b0c7da0e12757986fb17e3ed42ff41eda3ed07107b6bfcfa30c49df6af09b0f345d5efb09b5b95703aecc4818af9388f4ddd67d8c83eadc42d1793abc8596e638af8bb0c5f89a2a84d348faff10743d363fd4643d5e26cff55cc5fb410a11468f142bf7f85bc1c9522695a0e26ea32ae2e8f0739993e55afdd649c3d8e7130537da541ce4e14d2acb26e14e264d50b95a3c8789b9362ebf5789598e44dff3324e31e26fb4d831d3624e8d9cdfe43499afdd6a11393ec47c5dfe45dd6ab22e23e8f26c47c5c8fbedfe2dc47d3747936c761a8c22f39506563ecbf3fd1330e6e2547da6c1f673a6a864e26f170958acac7d9968994d9bc9eb229639d0463a669bc644ddf661c5426cde2329514139a85f62258727b6abcaa136c71376784de2e8f83bac405378b9515063e10f1f4dbfc2fdd626b173ec9b099a2cc740e2e40636bf7faac9c89ac4d273b9394491313989bfc7d8fb22e26c72730d4d90f10d65a6f1747d7e1969b9354e62717151969fefb1137f9134de2e8fb0d1eaf3493722683a2c2acc78c9595865a4b51386c5c5791963bec7f880a264545889b1cff7d8ff31d869b0c7509155789bbacff458ab2be2e49cff7dafd2305))
(k 8 13 0x5b827e4e9130df67fcb431d862acb72fd22fd1562fc9b0fd3ed194797e4d05fcbd5657995220ff4b9f6a31366589b4b97eaf3e8639d63edfea31fa4b5193f5f6af4aa0416e915f8fa2cc7faad0a1464fa0c41cff1e6af232b73ea5c26dfebf2ad0224a61a7c42c8bc1cff4ba8c43d17245fa1fa8f2fdfeab12517e639f5177e8e331c2ddc69b98f178390b17e28cab21e6f3321e5fa6f177fa84eb1d07dc9c5fa4d5e1fefb30d3e2fc9b186b305fc9df6af4889f16eeb23a47abc4993e45d6e915087fbf51d30c4b85baad7e30d66911fa16f594e63a3f52d4762e49c96bfdf6a13a813eeb9ea1a1d4a0a7c4fd338ca4e878ea847d986b321e8b88bbacff8688bc649b8eaad0a186b307d9bc9748abc598a327dfe28cb327dd64887f98ea32cd86750fd26ceb5184bbec4ce1a4cdfa6f57a052b05))
(br 130
(br 74
(k 9 15 0xeb0e69312e6f8fd47b0c0a139923076f87ec1d861ce4b5a71f84a7c319d6848630fb93a12d34888f32c93a2e7398e531430c73747d227714349dfe49c3b847c7ca62fb4d8f2b0e231c8f69c1d8620e7d88f41d177fa129104bcadfe73884cad8e1dc4f8de47a460ec37e818e73d3cff7ec2483bac27df634c838e727df67fa12fd3a8c71a69f1fa8f9da446399e9b40847d277d936ff20eeb026e82f340447ce5fe75986550fb23dce45c9726c8cbec9593f1f7f91947c3fc96c7ce72b26d8f0946a8c26ceb24e4bc261e45c0fe914fbec7592d21b274bb0e0e3ed1314f3992510f34e9f2d40c244a48f4bb0dce086c9d02912a654d0241c48c9d3eeb11313f2786a6c96873a0e27e4f45244bac36facc7d8771098797630d223bc4c618deb324ecb438bb1bd26224771fc8f9be0c7299fdf6912867d92d8f92d18e39bf657094f9274652b0e78494f122770de1bd3e73cae4e1273792f094dcb48b89f245be0ce551369137c34245f61f6e725699a5e122169f43c28d2242e132b37bf50232c4789dcad0f65c5c4f89b80b7c47d3e8092d95beca0915ac9434ad134dcfb9c93947d1523eff436020c28bce424e5689d061e5b447c37c9edb411fe63863d364efb79954a19f68f825e5b1387893bec0e76f93c4de62de42ebb4118e7fcd443d1e1749f24e737f85b1f6379cd8f2d95c251aaf)
(br 70
(br 80
(k 8 12 0x4748ba2739aca448c9d68991f465134892b8491f45e3aab089bce124dd13465278e82fd6c8397e3bcdc4d8ef1348b1c49d338ea123fc8f1cd3775893a06ff2128eb1d361cc8b37c818e6ff0e2c70df4991737489090eb3984f9cd8737109226df4d88ec7c8ecdd130d64763e8361b1d6e1369cc4cc32128e9847fa364f922df13e2aa1222e73c6cff31d378e9cd5e6d04fabc8b93e45e02ff11737cea41c4cc3ac837d8e9bc9c32a364dd1f63b0cada6e80bfc5b8a62bcc74598618f5d6fc4d2218e7fa6c4fafc1e6c7adcac33c8bb1e56830af8d88324ef337d8f1384cd422e1cd8613c8da3e899ddbf514e6021d6df30d0610b3318699c6465a2632d132d90b4788f20c9f61ce63a45c12c3793b7cc3139579bf130aea727fa4ebf8b89f61893d445fce5136f945230d)
(k 9 17 0x61a3c619352726919e1bd0f1d13e43a25fe2720cb179a93386bfc4dd2b4762eeb2568093e41c8398e554761ac31173fe6b0947a8ca0a7223adf8690937e6a42443e2e6fc350e23b1710d43d1d8b9356fcddd618e47903439f64752d0d3356fbfd961cc43a2c418e243b7c819358da1e43eb695903244959cce20e68141c244ac93638458e7358d89aa2c4066a73999372873347e06ff202266ff43d37459434661243d1b48c246735b863114af376fbad7eab2024f90127e9e43e7a958accd486ce4d24dd3d0ff46d0b26e4bc9eb32b0df40c663a3cd0f0566669cc5d0f95a368a861a7e4e690cf9b8f399917959871d3b92746c30e6b6d0ff46e02878c34fd647f86f37d02226aac6c93a72ff4dc8b1d4492b54c33d0c0d3358087726a409c4cf331017f90286a5c3d880a6f3329a4444922935f87f9334ee2ecb4dd131132a8c342c61cd6b244e132b089309be3691747d3986c74869378ba130f034a3b172967fa6e8fb0c89b7e1a37cc3224ac9966b0147abc3491f44e1223c22d02cf21e23e93bcd0f4092742d9637d0f0cf15de648a0626afa99133ec2bdf684c7c12e8184c3c878818fb7d563ecdf2075b2127d9866f8ca8332c3ecdf9398647c9593efb43e127110f33996244849f667578915bc4d8e15f13226912b7092869594655933aac748ea72b68df6591d8083ee5a99d753937e266d11d6f88b37d962bcdf89939424849166fc74e2810adc263249d038f8df2ae27357f91d1fe2be2687ce47fa1f0107132c8fc055e4056e6f10f578eb3fd134887fcce3a8b20e7f91f227275bb0c96a3e32cb7939352453926ab78982acb780ccd398eb7e1a9b))
(k 0 0 0x0)))
(k 9 15 0x2ccaf16657c3c2bcdf30d223fcef1ff192bcfa84a5c3bd4645d0959b4c232af84a344f873a8dfe41ce731c83a7c7f8fb63847a9efb7382fa5c9f23c6f1f669b1e0ea3097839ceb3618699f61bdce4d83eb9dfe13f0731c1dc8f48976e761a8c3ed2225ce761acc3e86f878c331c6f7389f0c7a2cad0f7dabd020ff55c245589757c3c8311727dfe3fd178490945c9f06732e66718e34bc3d5e950da055c5d7e4dd24898c326e92818ac747fa3a24e3994422c7348c5c878488e90d38c89b1e12a12267791367a6d6e18622f377fa3c24f0d1cf1b84848a84e77fbbc619fecb18e237097392b10f1d7fb8c435de7fa6d460999338ebfd7e8b2264745fa45ff1703f8a5c05164ace6bf8b899a36bf38c146c72f8e32b7f8519a71712234ede2fce71b7788b34ccf2dc4db1c7325e2709558cb46d1345c8484dc25562268ba552e2849593cb42451d4591d8bcdc4751646c999c727848914062ebf1094a90923aa1255c623b17256c34788b24f0923a80c5d7ee757cd51afd))))
(br 84
(br 118
(br 97
(k 9 14 0x73c7c73acc41420d493acb54307082a7d422850a11f49e0683a84eabf1035b8fb2cdce0ea48d155553f035f84153e10d7f2740e0f3705157f0b40c5f95efb929072a7198a889c8483cb45f9bf197a88ca0f3b276bf26e37d0731bd51a27c69a6cb31427d841d773f73903455a6a7036cfd3ebf4288ca5aa122a8ea325865a9712d4652e4647aa0f2d50b7c8188ad15f64552d1434583b9c34e2a19d2737c4591d69cde164860649d1524f1906fbd6c32d83afcea811be738f51128f9239bc144fe0ae741841c156620682c7c23b3f7e844cfe0ae753896a327507341c14468aac654220c4f89f2ba860adf23a82848cb5414ab9c0671be767aa051a2728ecfdce47542244a182a9e0f1b11b7e895936e782869a6c08d4fcdd1f8289f69a9e061fc4fc9d1f083889154451948a5447c8c9eaafcfcc620c1be2a919d8911ea9388ca44f59fce49fa7e0aa77d81454e8d0958c8919d49596a5c506be139539bc9fa0e763abec41841c6c7d1228d5385dc444e52d46c9ccfcde914ac160ec7)
(k 9 15 0x47c7aa2a25e8f9d68b132267aacc89966ab21e798f38e9154162610b44e7e8aa35ea8f21e6990f34d360aeab0f682b4d221431b578d31193aaae3a08d89aac69a3d6ecf0a284fc16370750869a054e29ca11de7394f1941c46e0e599d4678e753885a1ee7598a720e0e871e683867b4d1e28b07509f63a12b1941c33cb75090f34c8ea85051be4794f1942867aad2a910cf4790520b0741847adccf69882a9cb733d427d89840c148aa0a8f0f333d0282a846994255a555e284a714e59848c14a189b7c5463613f1b13f2d47543077aaec42911484ea111a2cb4a2b4d020eaa122242a2a10249e8250a1475a2c1c4588569a8a154d347c2c0dfa2c1d022151e55a6e3a20a3eda64ca3c455058788ac2d768109b8fb1587888c563a8d57875097a4e9f3ac0d0708aa349f8188724e9f1428d83cdc42c9f42883cdc8346a3c999f623446c5606ab1154748ac9c1d64e54c2fcdd1b3927293c66e21d48d27c9b93f03909031568bc5427e0f2d14e4ce1719b0a05eabf12e418831bd2f20a69a7c416324543ec160e8d5390f3ec6f99f0520e82afc82b9c739f62fd19838839d441d06739560b512d67e84fa8283839417d848a55cf2d0a64954f47cf647dce13f157d92541482a2355286e781b4d3643ca7087a3685a0bf4215064545fa145fa5a754dc1e3a3cd1d07da25e6a72fc1e72521e79c55f614ef314e9ba460a7d0fb2867dbce2248a555e07b4794f1b11a4acf71717e11b2123e97c55a647c9782c0c90846c5d2e51c23ca346cec27ee2a8c143cd1b179f84aaac7b27c2fa2e9d9394893b90a362afb11d5f88ba7679a0458cf38bd465a05f9c93e4689117d071b82c1deac7))
(br 114
(br 70
(k 9 15 0x88a1ef31eb172167991f0fb27829f75306725e1e2961eb61999ce2eab0674491314c633e84b99f133785112a3ea5c829f64ce2e8907d82b3ce7371e68588ac163e3f44c52ef34161ee3045e6f078e883bacf553879a0f1d2564c51d83bac83a3ef5479071d6a7105405d68f67839cdce321e79c7482933878738588f7987d71abc8192d26b194c62ef565adc7e871d35078884cce737828a11569ba36911375091746d22fd1125091e1a6a18d821d23698e73714f1b48c1e3a133506021131f82c3c40556287053f66f170e39aa0afb57829e9b11098c6d4e4de831d26a8a88753623032a620ca78d891272a1544b6a3a174733ed066f0523629b1148843c454198c05d6263410918b87313455cc4509f682fd0e61ccca5b4aa48881d04fb052ba968890e681a5d079b88920e4d2b6819f50e0aa19d224da6c44a0a6225a9ca2ca726333318ab05f20e4d458fb5b3995b282eb41c75fe0e37dc651b122b0aa298c5c45e0e0a3317fc75eabf12747d4e40d7e2dc22a737d87320a971f682a2596af119819f67aa9c16f17809334fceb82915534891f4a6a828112e6581afe6e2067aa0a2254f3d62ea71418087f4544de2b6d8193f829014fd317eafe361ea4553f7d93f82a9c4b94eb70952263eaf119455f646dfa2831b45e0246ca087f25d233f82afdc641471882bece34ba54899c63d5f638e0aa70ceaf898a831d09b11a693724f5b40e0a25c3f6b67b8bafdfec3)
(k 9 14 0x1073d4ff96880cb52a40480cb480bf66a1747d9f42e8b72ec91b0cfb01186fda0a646598633ccb559a65f8c317661974166cf898bf4d88b87b99afdfe75968bb30c2bd963fd869720e1d68f5b986d31d6618a0bad0249c23287a2a82eb83843a6f4510e26e7521d2e8393767cb5febf3ec44578ff6189b30cea186954f46187faec3fd2747e22af23e25dfec34ad1412e952cc7f9c6a76189394e61cf57e912e89b107a0867d057eff2bcc30ff1d57e45cff61a45fa4542274540b3c28acb38d5e1a6a726e8f75adc7191511f40a9d0711ecf8992741dd625b010f64fa84959071119e83d05febb2a215c96a8a7b27e223fceba0951514eb12d88bfcea1ff1109bbac4fc9ee33d2323fd0747d3788d1433e4e17c4ba0d037f89b1bdd74140afc5fa3e1d6bf9b8bf8d825e7f1716e5fc7dc629c9ea2449d4e5fbac89a5dfec33ec145d97e61853aec43afcc3a085f8fb710fb411a65584f90f5b4dca70fa5386361bfd7f112e852d37509a6a730c26e53bae0a22d4130ca77f869c5c7582fce5a6a783afc17e0e414f34794e414b71e697658fd3fd8629c47a0c83b4c5796e3ccff5389f0c679a9e0ea15d83d92e75937b88eba0c149b8d35391b8b85fa0c1c88a82ff5f9f5021fb2510634d1783966b71071fe83b3cb750aec285193ccf55bb2c25c85acd6e7fb0c4ccc308b25e6e8dc5e0a24499cc45589bd6523177e8d346e0e2871722298ccc1d737b8a62c37fafceb1d))
(br 122
(br 70
(k 9 15 0x8988ec1d0b44d1f4f10744d1e44de2a720625a82a64a79392740c25e3a71cfc81a3e2e42c3fc479fefb9f8fb9892242de33508bcdcff8c8df558a7226df78c7493aa237d2778c155ecb1fe29de21fea716e3fcdf418e33fd3ea109f508ff37d063fd9645d4ef19a84396e37d063fce346d3ea13c60a2bc34e26b713f0709babe2e22e813c5be09fd34cef17fb2c34e0e8b83793f078d8a1415fe3fc52c8e44d1212f3fa7c5de2a78eb0c3ecce2a8a7698fb34e3e1bf031719fbee324c63613f7d97ccb112988fb9fa0c4fd9653ccb53a44478f17ecac0a2cb29dfe4fdf6f38b8d325a69a5c2264216e479be833cd4248cfe2613f8ba0c07f35844c5d06b79fc4c51a2e1064fcdd87071378b8d38392122e83a841be3ecfeb2f189a3c2ae663fd136f92d263198bb2c838a5bfd070f19fa6f133189b9a71341e7610750cdc98c6499a26f18b91934de6a78e92714e65c5d1f0df4191e0be48c6c8f1e26753878a9cf73f023ca78ba26f1969a69712d24e8dce54211b41cf52d2268da2e53a46a30782b1c2c2e38a90726693c2d17988c745c556464ddd7033fc27df68bcc4819fe1fb4798984ada6e11669a37234fa848b91746498c6e06859fe264ff2e31724698c6dfa919a893a7e46d279e86fc8d2746e72812669c9514652d4e6d648c63c9c75a0f1baa93726a0be45dc5519ec6c69906c72468ca5ae39fa449faa24de724e65a1cd1914f394893f49c30e7e47c6c47cb53ea182843b7d173fc3fe663fd865388da67378bcc434e0e559076f90790a04041cfe367e87ece60edf10639c5ee245c99a2e5394662910ffad9231d73320ec345e6e41cff53a863abf)
(k 9 15 0x819e296848afcd34b47fa0685bc4da4c45d97ef17e834c40afe0f2d0cb2fe168bbc69a99089bc5be1d68da7c6fbc4d361883a8413653ab3139fbc483b4d8e2aa78c6cd31a69f0df8399d7e34cbf0a383cb445d865f98e4f4ff44e42a118e2fc63bf527b8c643fd1761893c2d7e20c5399645c63adbfc8a92f1363bc4fa4dc34e0e7f9bebb12e69844d6e2160f3746cff5087fa6de2c3113789a63fc4293f29c4c30da645cb7b0e6f0750b1c2dcdf31d2e558c7226df1be37d8eff78b2c409225a44de1755565e21e263cfc9b8f1929871b20ed3509371227b23646c65bc61625dfe4b0f1a6881a4c9cfabf3ac746184fc53c6d7e6391b61a841be53c1d8e273275fa04639136f8bf9e8eb2cc639873facbc63a2ec27d4278b0c27e4e81976186e313ef19fafc488c7a886fb0cbf31de2670875f9869c8a11865fbc6b22ec9fb1c4890e4c82fa9d3ebf0ff37de250b0e7b1b0c38388146cf15f8539864fcfd8ed307b639864ca54da545453c4565e31d12e2fcbb3d879c7c89a5c4f98707a882ed475978cb491a3609796b0cbb78a6427d4e65848d194d87b8fd1c3ad1e464a7a7b719fa7c56de2b884fcebaec9e331d5f92b1a73349c69a5c3d91b4f889dee3a2367ba487b4749f8ccfc49ee30763a04fb05))
(br 126
(br 70
(k 9 14 0x12289a9c829160ea4ecab45ccf32c7522cb0ce12b314750e50483a5620f4189c143c62a232813c483a860b1d3eb1c82906399c608739c5ca74163611735215312370123663837c6ce645a84144cf458146668b39845c1466f3332a2cdf5594f19cb1a9e55a2c41ccfa493741eb24ce62738da463a43c7d0398ca8b8e94445a8531081c5d1b4c66a1168de060a917fafc3ec8791d8b9311f6267da3c8ea9c1e3153e85198b8d8e2765599e3c62b1d1e23ee621e28914237de2658e923351123c50f27cfa0ca8128433ccaf18ec159647445d1b488e31231b988559414062e658ecd43ee62267314063b150658e9423fc9b94ce348c157eaf095d051505798f2b50865cade3053e829dc7152261bef13fd963fd4e3fd7f350df2be265f8bf418e353c15220c73fd2b411fe639963fc89b8c9e9c71b5390b3fd1b5fcd66215e63c4c27e3663c1c6f9197fb2c8c882b1c5050a82c6e0ea7149489421d4519883ac1d1780882d05317fafe3ac3)
(k 9 14 0x3fd1b5fa0231c42d1740d1b489febf14e2457e41b0de22ec78936c72fc4197ec3a0a6463922075245e2bf338bb05f1d6b2bf8d848b3c22dbe67aec4fde233e828db1e2622d1b236c713246516282cf8dafdfe2fc38d7e911be5fbc44194238d224ac6fa7c91a562fd3e6778cfc78a2c598a713ebf788bb0a2d060e9f50841e92bf29d231b61c1437d7e3fc7397e27dbef161855b3c53aec40a0233de2c71be3aafc5f859b7cbf78b0c5599e1d43aa6c50de2875f89b63840d04599365397ef161cfcce122cf087378fa4154ebb31c67833e2e75489371432522e246b4a864a7543afc639053c54e738e709fa0a860e27c4f90ca71fc509d57ec38d8ff33c8720a5592324683d4d0e67afc6f9ce2860e20f413c57ec345c742ede20f13ab1cbb3e83aaed220eaa10ff1fee3b88ff37cea916190f1e23c473cc5fe10b78cd55ebb26a4d489cb6b28087da083ee6a91d4d2f0c3410498c30f4db9e62c7063c05ce202c741b0d3295))
(br 70
(br 97
(k 8 13 0xbf37e221bf1b50814eff41a867210625a835fc44f1106a195899c5d1f48c4cdfe7187fa9c53c1e376d8095478871d353709789a7f4115e8da5aa10ff65bc6560e737de229dfe3fcaf71ccc9ec6c57a2673c5437d07899cf2d809f48d95b1fdfe6394e1fe891373fd7e65288ff10b1fd7e53c6e022dcbf2bc41d169695e7311614eeb8cbfc5f9ce27e0f1b10653a4620e0ec75089fc4c25dbe7fb2c39cff9e93d50512a778c7437cc7358df2dcc7418af246c7718ff0a71b236e30d641b1e0e0a6a11f441ceb40d165792e650ca41c6c1946b80906ff27e4dd019991739e36e35f8970a18cbad0727af12368c95125a8da860ec724696a6622e83cf52d8db8d4e91)
(k 9 16 0x10744c22dd60a1c748ec8e7eeb78a9c3cdd68f1d623a8994f225d6a778b4c459c6226cf454998958bcac46e6671c3c9f08f4490f49cf14062a1e2671fe78bcd016795449e9a25b1367a2a7d0ca19499a4e4cd0f9b9fe8da26824dcff13ecf50832b3c8919f1b808299f46799489a25e31d57b2c41856d465f1396fa0e0e28c51a7e8dc647992334eaa4fe73075388ca0c8bc1c8ca3ccb1378da3283a9e3a2461be6b67a0e26ee353a4441c3cc9599d9e83d768227ea13c4698a167a0f418e84bbc4a1969f626226cf23295a54cb07d8ca9c27c8da0d4225a9ca454f077f8cf1f671a548ab2c2a8fa8ea3c24449e9af38c9c6a757b1c5386fa0ca78d8df1cc7b29c4c8f648dbe83638c718e48dbe831ce6e4dcc746c399168d98ea11a62ac85cde6620c9fccc99a830b22e83b4e37011564ccdf34d8e43cdf1564588b39cce6e48c8b94ecf8d8ab2469990f69b1c55841b7ec6398678866545cdc42d1737e9222c7d9b89fa14df4188b53c6ee234d1b80a463a18f0f4fc8792280c541ce6e31d3787923270be9b996538891468226e6548829cfd4246e031d578ada021d43da45018ba3e0cf41117018eccc3d8af3190607db1c64e72707d319562666722eb70f07367c6c3392f037f90f48c93a0e20f1d80d4c4063a22c8329e32ff1be43a0e1bf3d2826fc760211d1f60f4108ece60edf4191d21c474a641b7d4f1b11e3195650491b7d0639855cfc24633512188f2aca08576fa0c479ce361f48da2a4fe32912020b2194869128501b2c751614c6357cddd6bf))
(k 8 13 0x2eccb31c63c9c1cf1f5d90763bfceb107639fe718ff38edac31767592712779c645dc7d2b5792b142bb23f0161d1434c999ce6faad7620eff49d8e14eff14e83b1c4bb8d869118e57887264aa2ec71b1c5d9ec639d5221325527214eff20ec738e9a34cea91619b42464e28455a46262bd9633ce320eff1bea28554ca6c8a99eaf22e1ece77d855c44ba916394138c95a7e6788783bfc71abc1d4871ee6653a457612b38d0750aec47cba4b96610e4b9be63a3e379760f0118e58d2b12e53cff41d2b37c44ba9161cb426c2ba8273a1c25d227f9ec39c7b788ff44e0299638751115060e2bce720dc6870ff838e771857b8de2995d84b9d431e0e41c83285c6bb0a1638d34b52e57cac26c25dfe57b8e6622cd32be2a8d889b1cdf0c795b9c95a3eff1fee323e31c977f8c76f8df0796c05867d))))))
(br 118
(br 97
(k 9 13 0x46a44a323a489294fb4c235224f844b2c1ed77131054fbee4eaf086a4e754b93f5d8d312734ceb4510557825ceb2769c3422465a5e4f378589f4bc245a71f27e19647d64f51f52f3781adc94893a5cd312e69c2c42891a16524fc8b25e0b034f8939334dd2726f3f85a5c4b843a1418e5e9ba5e16d313f4dda64bc5bcdd2f033aafc2dcb34f885c645b967054884bc2c39a1ab712d4252e8daccea48d0b16e1de47135db7c25cd337d061458999486a149aa324fcb39491b86c14aca3294a552212f1309789c0c9f91384889c25beb31be81afcea4ac9f9058d9093f646a75db9c4b9ea29d0a1099fa5cdf4189712f05212952468da4e46e3a49d1b82853c9cfd94a153e2dc46c148d91b86a1496a5295489270b794c0c8ca524297edf04dd6f29818bf939299f8df49ca4ade5a21ab784a5c1ce9286a8cea4b47e9054644abf6361f440d15192de5b611ea27e0a2922de6e9f0812fa5cea089ca48196a5c8c9fa9f23246e5adf4a90c46cc613e5bc348123ceb0908c9fa972f8716f8fd4651e464939237eca5054fa157707)
(br 93
(k 9 16 0x2546f9ce5fc8c778ef2547573acc2fd025243f92f7796f0d3a9195052d4ac1c4a8ef33c4c99f078d83bd2e9541453a0e485df454089717f2310a39d23a2c1c28b238391977b3e1a4bc8cbcc7b0a0a52a2a050d4bbbc538a714e9991b7c82845a293210b3be8a9740c1c83832c352eb707920a4acb6522e2938d9023bcb734e1acf899f41ce7799e27e0f1b21687b4d0a42d0f2167ea1aef21b073a8838b34ac95bbd073ad6443ce741cb73be1a518485b99f2b16ea72128699eef10a4a9060fe9f8284261a755bc1e4e10d77a5d072ac84a0a1ee0ecf10d82894d541ceab714342ac8f9f99f353aade269127e4b90b44d0d3e891b4d2705f9bc2d7e29c1ed4f230feb31273d96f136f83d8e21eda65b9470e269cdc96adca0c9cbe12a5724e69c34fb136792d4a44fc6c6793e4a51b44cff43067bce528e893a08734fc9c476370b1294364e8486d96ade0ef51ea828a744c92bbcf6216d33cc829323d56f134b87b264816790b0af1327c97102b307789b3d2aaf)
(k 9 15 0xa323669a14519092128ec6c84a1ed342a1c4261e44d0f699be5186fa1f0921244e1ed342a6c87a129484643fc15bf13426362548da14df55a44a59beaf23a27eef37d1b1bf134889f33c4652e46d0eef25645d22df8490b0ca4aa449f24e2329584894c9e0af357b2c3f909819051e685a0640c47cfe264dd0d9388ca3d0d849d52e42d052449f3cd5e226753cc89b7d0f10787a1c7d0df20b2786a8c22687c35362130d3ea5c4a64e6fa0e1bf1349e0a25cab84894c161e910ab89882c4e1e4150f79abd9e23e7990352e1a7d21e799226521a22efd0911cd670b8e893c344ba4f451494b9379abf49fc0e2647c5999eab1134b99e8f25643d6633e270d849d447c86c9e160ea1f59e971064352948c9e2627d2f12948c7e06f569adc7a9163d52e5783dbbc43c2da622caf34d1a1371d4249b87b869294363b252130509bcfc43b4e3a10eab12734e924eddf0d84a161e1cc86b4c4592e4fd2710739c3c85a1ed342c748282f8c22ba6c69a0691a1c829cd0b092168391e4ba4e42da610b23253070e25b90a9781bd53e1022068a28a79869fc869029712341e521e61a27e8a7304fca60686b4c25286c9cfe24f0739891bf50727f0b21696a6d2e2147b3f44dd2e42c2da71d151839be819291cd0d37d033f8fb24f0742d03434819514fe17374b94724f0b1372f92f0369bd4eabf)))
(br 114
(br 70
(k 9 14 0x11d49c8b886c5d0f8e8e320a8bc364f4d20289a1e44e2e38e4e3f63b3f1e62730d2733744c4ce1b2782b3c799f61fe26849ea7f8a32f8991fea3449133d451bfd9e1facb0c68f1fe3d48c9277da27099a9173cc7ecdc47c3e3a891fe2662629d13798ff51b3d5ec712249d3f578f51eb3f21e8fc8c4794eeb039cdd0d23e3b076983ad56212d349ceb869fc3ac53bd6722970727a8c34e6e43536414f365abd9e10671c14f5107091053f63a0e6e384c8c419ea8792743d0979b3c489178e867cdd171069b87e9ce2f417a8a1a931d1233f83fc9c8c8fe7341d06130763adc0cb91a0ec721a6394d39a449fabe4e24e41ce72d15e2bcab397f899c9d2346c9ca4e4cce72d1279993353a6f1975893d5549536121fa4de0638df72711246d9eff1f633d231ce2e48e06f50f69199eac8b6bec7d9ff5b5448b9ff0128c266a31c938f6af20e67bfc1cdfe23e8ddb6024ad2726f1916d298e71b82bac24681bac93a06873f8eb21c7b4587b3ad5e17c83a6c479fe8da464fa1d0a14d45e0e75a3ce7092065862e8398e41dfe464639c6a7c5c7fc7c63c1d4e45d0341c81a3e6ef5a08999a663853956eb27a444791222f0d3fcf64dca775abc48943759073ae7241ceb24d2331c49c6ce3939fc6788dde60e19e531ec3287d26c930727a2c639a6414a0bf443c264643cff6791b31c8b13622d5b4dd0ed38389bccc83a6e8b1a6a1c2482a0ea775a144361e49dfe4362e1bd12415093f6461c4849ff5b1173775869c5ca3a76a4c243f8c7ada6f41839ce3abf)
(br 76
(k 8 13 0x2bcab43410f45d0dac905939171c727849b480a1285a0a7d57b2c849ea435d60cb39c2469bd420e84d35a6eb085a3da665abcda1464ba047338d053eadc43d133fd3620b071fa0e34fa5e7336923414fb095b815393a5f09a694b20a84c9e7e6d1e689b3d5ec718e5060e28282c1dfe41cff13786c2c40d133fc5bc2cdb3520e1fb0b0e70736d05ea10b92a42415073fe5a6d09723e162de4641cff82c35d647d272162570ba08ff21b0b25b13ac90b7a9b55e2dcc73fc7fa0c639273f5fea738c4267a424ff7e87ebfe5b071fe8398e41dfa2131f5b883a7c75a0f419390785c14fabb)
(br 130
(k 9 15 0x11b14f0d19e57b2cc71094faec4890d3f41ccb318e4e7ec750e0738e9c484bf53ebf2dc5b8848849c53ebf0c784adce62fc539d684add2218e32dc69f579b413ec767893997411fa4b86393c7433d078ea4c4fe327e945939ec38cc79f8638e7274ddfa9f5f90b1136797e5060e931077e8fe9ba169f5d90b50431d9eaf18e47d2371c2442c9f86bad6e7d0a71b442e8a7d6784652767abd8e22eaf14eeb07363c245152e1d6a325d9e48c0a69f36c9c730578ea5d8e7d5b82abad0906794f277f8a775c3418e4e20f27399364cc6b1fca775c7415493a6681a6dfe579332db4129dd61274fcf46790375927a6d061226c4d89b4292f4306f3f8759fca653c9c4d95e75c663a6d1194589f24caf93a062b638a6f1949ce6206b71c438cf73f4b9f57e12b0910b9b8bf44e4e5ba1223a474da5553bac232a736abc504aa18d4519e839d7418c9077e81de8acf2830785867a3f093ad6e7d5da044d9fa0a69b67884b3d6631c8399e38d2e28cc79989cb1e2f1d22eeb15649c976585263b2b63c256e07711385a3d9eeb11eff1fe3fd1f398ff7e8c7226cf1c6b73ec257622e7d9ec7da7c7e9333eea64f8732ec973dbfc4f87b99bac43d2e24f5926f399985ba4f5910f398bc757e75)
(k 9 13 0x1fa85c947e9ff3313741e429c8d3acc5cacc2420f0967acc3f9173cd2e1d6879fc9ca8c84a1a976783ec2c55bcd1712bacc243991e10e39cde2e1cc8f84c1da60cb38e46f312e67c5d0f26e56612123378bc1d8eb71fa19f1313f3783867cddfe19ef5216eb92826f137ab3c9bbfe6620ed30e331e0e2dce675c8e12bb20e7f8fd2b63892750e6eff99a4a25cd343cfd18e4dda7070e66392eff8bafc45cda4b90f79839bf47ec8c851fa7f93f22e8f36abd8e0f3579b5073ac45cf33ea5c21e0e3ac6d84817e0e973e94ed322e48e1213697878424da7326c518833695b4b9f60ec75b88fa4e53bad1743c29c97368e32ad0b09053bac38a5e860fa53a5ceb93bfc8ca8645da61f484917368c73e97c298c631cb749ce610f0969936b650cd351e6e24d4310ad353c1d7e1f4af16e57bcc14f1f84bac0be36a9dd60c77113e5396f3b0be4fbccfb0725a20ca7a08a73ce6e0fb07859377ebfd7681))))
(br 122
(br 70
(k 9 15 0xab226df10637e267f1564b5e2155091072d868553cd02a322679abc8993240d0744e8247c86c1ca321a9153890d0453a273584b4c45cf35c479a27051598bc7422e838991379d04be23a9cc4d364d47fa271d1c689c148ec5c7da26f357841a8c7994181847a7f371377ea7e838b94134c4d8833fcfe26b70a744de6af4490920b170f3969a628c739b8f389896bcd050c281909204e71741d060e20c911065391620dbeff2866fbed1321224e4850926f2db1a0e2e49d0724f097984d506df89adc8eae229d171a6fb273139a93e29cfb44de6af67b1c20e0e23b070ea41c4c41c5cda27e2730d2f837cfe6f075190746c82a369f11e41da71d0eb34d0631cd33ad3e8522ea3538b731d1707745d1275cdc7f94b8ba9c0c236cdd1275a7d5ec311730ca7578a73f8a70fd83a6e53ce5163ad07187373991b1bf0d214c726a7113927e30cab8d9a71d19f3542cdcea0e69f9b42f9d66389b6990739a14398a78193f4e4c229c309c46397d0a8b4f92d4e428c6446e737126e154a8a725153c344e6e31d246678a224669c9d0346c46e46fd0a78d98f3fb8cd522bf)
(br 58
(k 8 15 0xcf0a334c1fe2e89b7e1ab307ea5dbec327e96883ca51338d3f4b84b51d5192f0d67883cfc83cb49fa5b1d27e84a5b05638acc75a6b724a84884c8e1a12d9ba7c93b7c85b3c972de6a4349fb1c27e7e42d2eff12d5b839c8d374f87ec2c96a7d330709fa5dfe4fd8e27c13e47d461b370b0ab70d7e96f2d11ed383b0c49cb7869fe25b238984fc8c4fcde0edf9484c9be619b43fcb47d16e2a2cf999073fd8615c46e6e27e4f192368f94383a267f25ab76fc360a19f3312746d3386a427d0ada7f13638b727c8f1fac7838977fb0e3abb05f26f0d9a88ba3626f0b9f91b58647351a6758eb41c61b4e6f0d0fe51d2e489210a70d5d9f65223610b9998641dbe8bd4442e0e75c6e6f0d28f2d8289bc6c85c941ced210f3f16639c6eb3171079f90b75a3626f0b26e9cc1da6c31221c5253f92d13785a0ed34b9f63abf)
(k 9 13 0x4da7d7e5d96e13e5d96f5b40c81a3771619b46796e5f89f6189f30d770d09f6189120693a128d8c79fa7d7e31cf30c79fa7c4fd45b88c7a8a456e37d0b0cf41ca6930a78c8fe29a7c8994e29cc610d67c4e167b0e3aea1a40caea7b3f0aa57c9ee2b75d9f46188b25c9127d7e23a3d93f0d17e6789bd754583c2d760bb398977198f5d17696875cdce344d5f0d5b8c70a74193ec308b4251b26b3f4fafc6193e17c9f9389f2e24368acf85aed0a156c713ec319e33c7b27e4e13f0708b3db3e16bb4a9745b98e31c97255860d353b0c8d9a686afc434fd61a542168b5f96e16ec3579f53e2dc9690a368b73eb1de6214579e6b705bd05e616e7d4fb1c4590abf828f31131a7075bb1c4b8a3698d35b8ff47d5ec312e11996a7e8b4fafc1177e90769a9c34d4e9f6188b34c69a9d7e858ea045b8a725434d2e7d618c30da8682fa1b2926e53cd5fabf06fabcd361a5442d1f5788fabcd35b8d30d6975f9f53e1a6b779842d168d873699b427cc39a8bf2530725e170d12341e5237cff41e82fd15e6f99e50486b3c9f0feaf9387fa14790da759fc7b5394121669a4e8689f23dfb290734f847b4d8623c73a0cb60e951fe8589ba470324e678b749e470d0734f8b761c1c838af4fe6f0b9492111b83a1a1bf2341dfb29b89f57699)))
(br 130
(br 70
(k 9 15 0x11f43c80c5c8fa2e3cd0f3dbfc9993e79c9c3fd0f45c53c9cdb1d093bfc8ebc5e64fb3c24655939170db0f2668993e79c9d5e44d0910d89bac3c50d8e8a775a12a30a726de2424eb44d5691113489e6af67adc48a3a28c7da32df848ff44c9b678df1f48195437d0637d369122e283079689122e4d9b67f1d0ea4b63a13233dbe9b2a8869fcfa1c683c5cdf48c4c4d94944e461072b1231367c256e232612265193e4acfb44de6cf57b1c23c47a0c9f7591b096c35feeb4890d06f2ac0437a454623ae31064f9472308cc9d1b489274663b076384fe6e8fc0c838f153bac86b7c41cde29de21552d86a8c10eb64244f90c419b6464b456c8739083adc9e0ec75b853a671714f2721b1f0da4e533809274fa24368a74893f3f11e232ff53bad5ec308dbfd1d458554753f57861b7c7f9871b24615636eb127579fe10d6f9547d2bc8b75839b8e130f06d57884c8ce33f84fe8661ce5160c386954459b4e71d258ff272c3272eb086b0dd71d196839fe8eb1c428e6435d67f3a891c24eb21273109368e6c72e250c9ac6e123ac36ce47e9cc30c732686f1cc86858ea2d3e2069393f46d0b3d4752d1c6156ebacd7449dfe18f274264649cff67cd446d4e38d1b808df1cd073ae6e20e5b9cc39916ff38c24e0e6fb1eb637c73146324fd1b8190737ce346c39a3a758e31cd8737b89b499a4e49e464b461c6c9398e6f85345cdc93a36a7839274cc30d334396e6fc046195e5585345cdc4dc76a775c3522bf)
(k 9 14 0xc70a4c74ff3a91b23645c74ff0e39fa47094fafc898459bf077f86f9ce7fcd439d668184aec8ba7e27c8ea36bb8393f1be1d49f5fc8c73a2e6face6a2ec15c432eca246d3f3adc4418ea5dd6c489770336b0c14e175bf274889106fa7e8a37caa81578870f34093e24ef306d1e47f93a7d66102f307fa2a7d9eaf659193f48cb3c44cf32049f67abd8e27c6f8c741c7f20edf0ea4090b3db3cfb1306fc8c73acce627c739be7b25cfb090959c653d34f64b895a327d6792d0fb1909f6f87da0c9c488df504fafd83bfc38d320fa814b8991ce6f8a737e4e815988167abc4a44f9bf2d8387b20e9f938839ec9f8c89719e44dbe771bf0785bad7627cb8a443992e245beb312e37c73599d6197272cd3f3ad3eaf0ff7e8df8583d94c759dc3d92e75cae4e46d2d2468dbf49682acb6a29c87d156832783aec1d6af4f87337e021947398f2b38c938479547d7ec1d76991074b9be46d4d4346d4b47f9be23c96b7e0efd5d9d58695))
(k 9 14 0x57b1c404e757b0c8798643d5e75839d23a8d14af9384edcf1f4bd2748e12bb15e618b32ec49d7624ea2bc59eaf05db1cdf91b0d333515e19eaf6598e44c59932af03ea052e8387d67bfc1554e2bcfa1f4ea10f4fc1d32eb5d83aa5c9392796a32eb24675c0c31c8caecd396a060e269a444c9564f0761ca4639095d843c5c46d0e6f5f88d9a6bf1a74920e598972931b20ed35fdc5862cc7faec46d22a2a3a41dfebf0df91a0e34c9a8db3f1a6a2c8d075f90739c71a5cdf59b0e522ec2cd074f86fc8d075db0c63839d6683c257645c87212698e79188597c4fd0e0ebb02fcfd2e4facd871d408ff0ea8489f7fafc4a5357f883a053584aec4f841c1d760df91a0e9f0df9185f83aee522ccff37c4fafd099ab0d3207d5dbfc13e4331e0e25d66c308392e7d5d8bb176b357848c63c1d76579f58681083bfc9a8e303f93e7391c1e9b092bd764d4919660bb63d360e5520e948af20ec7a69f448c6face6a0df91a4f07a6c2586994a8918fa31cbf21437e46839869584d0422f270a71dda7135b91b3fd7e44c5f94f1b0f13fe2e8da267b22646d7e53c8d8644c4fcf646ce391b0c448df27d2b91b1c4f82ad1669c8e02bf84cd4638af6190a0755b8631d57e4ec851d58755368af1e22bc89b4d6e4dd1363869c4d8622f015fcfc6990929d8e38c71b9cc76189bb4c8b2029b9ccc72ad7f239ac751afd)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [116] [86, 98, 92, 104] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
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
