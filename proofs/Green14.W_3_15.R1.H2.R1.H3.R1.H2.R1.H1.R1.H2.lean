import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2`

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

def rootR113 : Nat := 0x21000400000000000000000000000
def rootB113 : Nat := 0x200000000000000000000000001e400000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 108 ∨ x.val = 113 ∨ x.val ∈ ([94] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 < x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 127
(br 96
(br 83
(br 100
(br 134
(k 7 12 0x51953136559772f439544c8ad4389b3e8bb22626d47332422654727156f708b1ce667b97629691aecab0eefb93cbccb4508a1c662264aa26c81224d3151167b89b296459a48151ad4081518ce9b2ecae1366f1365da1c3ece621d365ddb65e26651a6c28d37270919f7277c8871de6f979cc4bd0ebba2833917031f21f657979cc23d072b84d9de5797aecfa95)
(k 7 12 0xfb0110e0bb43a27011165dc64fa1fc8b56a940ce9b939331f3273981c4fb010fb195da541ef1915645936ad266939ef015287bc056b1d23a49c9b4444dc7512e525a2b9f254cf9a186728c79a0ebb1e6a19ce4e0e72707fa18a31ce4f4956889a5e569c66210e712642e90e890ac9c68628cbb0acd0e927393a5602224978671fea6478e7117537da563315))
(br 90
(br 134
(k 7 11 0x116d709bb89ae9882aa543eba4a32b87d2144d5d28b296a334d4c5785b2ad2b3397180834a2ca692a1ddee9b8787ba6c8b6bcbc3c8594a885349272dc6725a9cc04faf901cee28f38855c9d1948cce04b38a2c3ea6e1e26daeb11032d9d65591623c8924c99a6c5554f56d372f7b810fa192d16710b6338c29b588711f42d84091e4592ce20fe9d23c932cd2d471d)
(br 138
(k 6 8 0x10a43cfa9b2328b1013e897c65165d21e6b8d78c90f35da27907d8c84d9bc9380a8c16c8b3f9de1ae5b3ec8ca2cc625e50caf5905980be53695)
(k 7 10 0x35c40cae58c648784d9570f979333dc4bd170f73c0425258c65d21cc3e94b531713e85d52cbc308e6e73e6032d112588890ae7d7483ec9322e5e485f27d12149cae49cef4d65e8980b943c82dcf34b28cfa68a324cc4d8ab0631deaa9b97bdc26c933ea8e031d)))
(br 115
(k 7 12 0x3e44a90f44d4b010e625577190528a34aaee322bc45ccc16cab74bdc4588729485558a9cbd770f0aa1770f3dd4b1980cd4688999335da1ca3296216561575597bde02294850777b89fa14feab22c28e6abb74c74177493a452cc61e0f2ad112559165dba63a3dc51c0c5192abb8cbf415625576ef15a1bd2afdaa8779f4ad1de9596856d242ecfa56cc4f211651cfcd71170f25e51aee3315)
(br 85
(br 82
(k 6 11 0x6daab44ad1e44583cd0d2d3f91d455a208b1fe5a5d8090f2ee332f0858791e3f9353f51945880a328b5dc4c554fe2ab352ab1d80a32f7232233392ec690ee0b2778ca14428e55d9e63ae9)
(br 66
(k 7 12 0x4441372172843d562a0674dd563aad2d20d2f723a32a1eab012422ab219a9695554327e9b8eba41774575a4e2ed019985bccd278e92f08f22cd250d0e619c4618771463a7f05b978ce5acee9b8789b7dc34588f713186a2b0f2ed86176711ee819641dd3f7ba069b0e97bb0e3b19)
(k 7 11 0x101464438f26188b34c347b8f22ed0efd0f21e656976fd0b13395a5dc34cb450d13a45dc65023453a1e55a1768720221c7922e1a6907f21af72ed12c32c4cb3508c9fc694485da24ad438d117661a24ad3cc547491d4087f1764d8fec30f274c7512e5)))
(br 125
(k 7 11 0x12d146588632b50f3cc35152420e695968958689fa8e2a444e52422ee8a589470d32a6c16321aa861a54aaa8e2a5a44a9635586901434a32c4e922a4be1a80a565a404e514528cb1a1851cfc770953998e5f0d3280c75590b94568e212abb31c545192f5d90f155261ccbb31c34f3270a6abe4e24e9518658a5e858792f28c31a5576102a30e6b10671e64e293272bce618d76950e65da965a30c5dd4e2b19)
(k 7 10 0x25e931ca7e8d73954f1314665e454e5a1b0e965b286eb1ca4366a0d3557e89a8718ec650a434e54d4aa9ca58a6afd819494c4fd464688d3358aa2c464a58e893cbe1a1e618e5f278a8f32622a68786cbe6abb))))))
(br 74
(br 87
(br 90
(k 6 8 0xf31ef1911e43eb30111974a032d12711937ce4ce1f6023dc770ef390774dc9e1f0d2469b959879457983e9f6a1d660315)
(br 115
(k 6 10 0x236664648d6191928647995a30105dc65d23ec6f2947d80cb485a1e2565db0e32fd1a20bb3c9ac8fa486f0fa8d809012ecc320287b4632296ef2347e88b8c9beaa49d0b465f715)
(br 125
(k 7 11 0x42d113a493a0e294cb19127378399246146c043c91a4050f1013291b573b8ad2ee0e2a2a5cb41cc77469513c94d41cde5511a4a54d29b212ad54328bb4692f534df4593c340cf5541caabce4e3cd078c8b2ab23e4e3274648ca930b3c8a19e7672033741c51642ac81dc9d43b3919a999c525e6809dd1b15)
(k 6 10 0x2ec869a315080d2d2b41c4bceef72ed865642edfa5662b1f1862b4bba2c340ce83aee1a0c24cc56027d91843515999865510d8a9f61e8d))))
(br 93
(k 6 9 0x33b4c8d1f6235a69b0d74687c92946b5da6648a52648aa32c3739fc518464e68d58a3c7ea324d48fa32fd3292d45d1923245e1ab16999221a21b4538a2cd11fa8c87d86ac51a87)
(br 97
(k 6 8 0x20335454fd086ad427c3d3621a8aad516d71ce1e66ba6d6a7f10b5a88ccadce4550d7d8fe39d1616a3c90a8aa2e1e8f)
(k 7 14 0x41c86ac4839fc43e1a8710d4b51522e1e4351522b0f7d825a6f2363efd1f21bd1b1511a21c6f9986f7dc35a6445011167dc5445c359225b0107399a5aab894a5a4866691df4fb33939485298390f1dc5b61e5721e699be5f0d2b23b92f3795946c556ad712280886a0261454fe21a8abec21afb939078a9bd1e3f4525193793b3ec55cea3))))
(br 86
(br 85
(k 7 11 0xe98e91d2154586bde2e08d8ea2ae7689fc93903405ee39d1628c3f91b0f22677cb62e45496a2a93c05f603ac04d32107f46ba4909de7968a3c1d4434f25f216469947ca3a9a9fa2362a1951526685869c5162c499a1e81d0c588f786a03271d651bbc518ce17c6545885454a68d8b8551a46d19449e2a45cef479e44750daa9272ee8a21b0f0cf270fd328aabb9aa35a287)
(br 87
(k 7 9 0x1fa3cc1c8710f3313621d1668c3c454d65d88f6891d08d80cd4fd047d25313c91b1545b9c8a89123c38a4e4e194399167985838890b95159b9bd36404a2c34748732ed2790b94908536030d51c551afb)
(br 93
(k 7 12 0x9b0fd33886a0333526ae345492924d60333978809fa8b24e7eb460e870d14d50e49d1e22637a3c9791e8746c3c4dd3614d4851b0147bec4bcc62b8de2c49095322e5e6f4d879226d73f880c851311543501909bd1ed303a5faa54587d1fa8b4388abbc8d1fc3ea1d46e7)
(k 6 11 0x589d333344ce45c3c48516fb0859090322d0ec9097b45ee11b2144c26b0168bdd1e0e3211a27e87186bdc86ac5aed311622d173f8404ea37a2a8b3ed1ea3))))
(br 77
(br 90
(br 116
(k 6 9 0x87c3472adc9187d7290f969358c85b55f0f21e918b8d2c94a5f0fb6b5e1a7125a4b61e72c4c5c66290a1a1f65a24e6bc2c7bc4c2356e6bc8e6b01)
(br 128
(k 7 12 0x2348511e429945796e6b9f4235a623a9fa6e67578af5b91d0db0f1bdae8921e559a62b28d5789fabd6e21e636b9c4ab8af8385155c31abcee1dd6f131321bc8e9c51a26eb71bcfaa308d0fec329648d4b9f919434ef2f9a9234cd371af3f2961213ed54ee9fcbe3af7)
(k 7 14 0x2267d08393d5e6b834abcb73ec843e8d7389072de2626f1d51c5443c3ec744dcfad744e2ad122651c64589467b91d3256e2c42dd4623d627b8cf1d153339432972f7bc3c4756ec90ae83a3a4bdee4747d23d62d738838c74af1928eadc348e2d70879c55e23455e067d6bac40e32f8ebdeb6162d3325de43cc93dc64ade270d)))
(br 100
(k 6 9 0x44d6e7d0b73eb95151f71924e2dc91a1e6649c439af335287d969591135511a4c9362b010fa28d3222d3a1f44c9f693877cbd13226a3999968a1466f22cfb2662b0d)
(br 105
(k 7 12 0x1133bc893f43bcfb151216b90e589f71908d1950e6b8d721cfa1467b8a3458fa8f10aaaa3a22e1e5da1c58b5e6635df70d07d9a51a3e88d1f61a4286f22c999a8a38ac044d51523246a1d564544650f1d23a8ab5d4ad1)
(br 85
(k 6 8 0x6710d40912af0ce3b9013a56e21b0343984429d24053711a670b13a51a7757bec43cce3a433c65017bb0c4691927421e1e8d9a820719438ff1d5291d2025b90e8929489a462ad1)
(k 7 13 0xbb176d70398e5454cf3320286aecfa1770d1d65dc048090d40576873dd323a4f728a9aaeda2b70f780abc2ed15579ae2dda23dcbb61c645d874a1ab16b87b9d33357c3c5d846c0480c345dd148c9014689391b0151c5419438a3642235d224ee91573281dc9f5746c8602e5579212c5aefb)))))
(br 71
(br 85
(br 104
(k 7 10 0x42c3a922fd0e31d4550d0ce389157788ec9d15808fd47515434f32f1a652e1e1deaf05586b4e4e45d7614b1d434ef819558aa1c21a652d47544833c351a16b0d3886923a8d80c8487a065d85523a752d4e2e9)
(br 128
(k 6 11 0x49c48a3a34b4c2361e8cc5c2168e4662e2967529452cd515215ce8b0859088d5190b4b5d2fb24e4cd0f89827a364252d332edd2c30ea4c51d4684f266e9619354b5154743dcda429654ab5)
(br 116
(k 6 9 0x4351d5648ec5c9f8e7a58b528ce59c8b5818872dd765f176a28aa176c33a9191871d11643e2e61c350a4652d4356a711174588b2bcbb618754352d3956b13)
(k 7 11 0x1174741a913aa9172867926c54fd11721eb6778c389c448e96273a2e7d96a2ca7122f1312733a2ebb61c64618fb488fb30ce24bcc31a4891868b9f63ed1726a4487a362a22c2c6725dc5c908af97976fb272939175db0cca117331ee3de1f171225dbec43cce89b0d0a0ceb144c899de18d2d14649d626738abd6b0d))))
(br 81
(k 7 10 0x1bc7d1198bb241c4ef4049ca2a7bc64b61c4ef0ea38c0696b513945501458e91de1d517015ab9c3a50da48e9395151770d389191575ac2c5ac34e50e213d1b1580bec8ea2a1f4b53ee321f48b11564becb5868692347d04f3ea3a751173504f49e5a49e3ab508b3ec5602d3)
(br 87
(k 7 10 0x1272ec5d917153cc3c3a6be22674c049ca2a7bc64b6434750e31d1d2e522649dd27bc069622e1eb51d2294b51ee998b523696294b593c7493cd6021de7d464d114b3593545c062ae722a49c8d86915394e2435213a602fb)
(k 7 13 0x22e2674b9c959ce7d91642c8b87ac41c474c064e4551943501878e71ae80d2c8684f80c3d16b5099648859cc22b31435191cae9819ee5b5a83dcd6a522a80a65ce2030b0fa68a94456029969adc7290169962bb))))
(br 68
(br 85
(k 7 11 0x2748b349867706d1a22d5ef1d34880cd5150bb97a871d21a4d60272bdd8643515395227f21a475d234c434e95a8bb689fcd23447f48adc7b8d10e9348e930ad4fe11cb73ec554b52396ed14992f3a4e7458aaa1b1d1a48ea2286a4e8ab0cfb3babc236060bb5b8a62ee1a8d21b1d8b91d21a8ed5488a1a177558ed145d8af2eceb35455a287)
(k 7 11 0x3dc8a935454e622a875d9ce3f45dc55a6435156496ab704c9cce73248bb4cb55ba7430c9ba2e2a1e5f61191e51715738e701daed0e8d1eeb54c9152349ba023888a9e4e946bec7486d26a8ebdcaaba60241c8ca1647256b789ad526af))
(k 7 12 0x10d34c192b786a6430d164991d748b72ee02a510da28aab4c87976798a84750eb75288abec4c94a22c33a643ca462ae711322a8ec0526b55787394a0fd6bd2da6b71194593222afb48abc16e4755e872328b5288ea949a9a634e4e874e8eb03ac75a675a1e2d475cd47b4b10d3c90f2746aaceed1)))))))
(br 131
(br 105
(br 91
(br 104
(k 6 8 0x568854c887529ac90a1a4e5fa10ea52aa9927e978992b696938ac2c8289fa3d5a28afd08b9e63a97c54979219fc1532bb)
(k 7 12 0x14a5ca1c54a0ca3126518a33f9610e55ccc48aa5b0115251c849e28c89cb45d8d6529471d11a54947219f8bb11ead0d623cb641aa418d5388a94a3999f45295a2e449ab5d7170d72ec23577154488527a90b945d8989fc8544c544cd3f90a468ec16020f27f24c23a795da0c7e85dc8501728bb2bc7911a7f8a9ad5a99082a0c934489088398a030b13f234fa4caed1eb5))
(br 87
(br 125
(k 6 10 0x21a146813462b4d4448884b44519828612a438c9e1a912ec9689ec8446a173f08d9088d98d4e2a0308f26f90a54a990b9fa0e1aad1318a88908d38b1449846a0cdead0694d93f49ae642e5)
(br 104
(k 7 11 0x4e4e282893244ad2648f8e89523c992b62a6b15590898d2d3f4e61a12b397e93754c4991e4c95b4b1273f8ac2c908629c4992d6969c89c9c61a0ad97a4c1e55a952d2aa8f2998abac438874a827315a598c874c91ebb)
(br 90
(k 6 11 0x2421c61a988389ca8ecfe030b04ace61a98a02eb0869a4e79c9ca272096a9ce4e30d465620d258c642b6679c8ad9c63b0d908b10b138a0c3e93238c741a4b138b96621332148c13ce24cc76029b)
(k 7 10 0x1d65da1c5691e630c510f054892a25463569460ea4499d36611531c4ad35880a544360a91758b10ee4144ad5451a9a8c3b9159f9154149e88d5a662e5a99c4486a69fab5366f22a2ed124144860a8aaed2a1ac5dbf42355590b945564244e63155685348d556424853d91b9421d1b152b24fe42236468ec160299))))
(br 93
(k 7 12 0x14a630fa5684aab49605f97d6c9094a25e5f4855b3331a2c91a669b0e2255321f4448636292a99528319017391a8b1018aa42992471712a46b455a7f0e2117869c4854a8f908b3ac3515394c50fa855494a18a474f95298c5289558c5d328711d4c90d22c82a6490a02b5548791df2f44c4d932689f645c855a1f50e8f)
(br 81
(br 67
(k 7 12 0x294fa8b1654e6a652c8aa4353a7898ae4c5404aa9930d0c5434c23950120305203553e91152d4e669b115484fa458c5aec2c2431762bac8c84db248386888a43370c92465232622909c58a4151522a90b9572fb)
(k 7 12 0x127a9a666f16a086a3280ad4ee9b37d2c263538b9324991d3b86294b98c55114048bc34deeb20256843642202b58ad4d364850103ec85014dad4771010717ea1a80ab4d626280ad5366fa58b51de16e7153133379f41928ec351938838c742b8df5380ad53619c34c042455a244698095d162028b12652ad6164fc3249390a918695a5715a72a4df68f))
(br 90
(k 6 10 0xd2959cc344aa0b191f272cc444a2623ae721a4a46f2792ad738933212264a838932d72424b63a8f82c0406786b9c4fc33d14a98ef3986b5ce2b1)
(br 76
(k 5 8 0x22c4498a4a9fc455163fab42028f35cd622ac943890a470182aa472a0ab1)
(k 7 12 0x43aa421d528f2021fe42ad2029890143a1454d3f1ddae1ca829c4a994a85438416028f0649caf920282d4d1e20b012950a873e8ad274df3309c9ca5c95287388868b998a022e48ac06ba2e50d406668742890a02511bc82a4238a035347890b5c44e622271580b9cb156a2c324e5548e542890ab4868b18c8a990a2a716b87110544a1a38d251efb)))))))
(br 93
(br 115
(br 144
(k 7 12 0xcf3f16a21a852d5059f87d94e5a9c65a20a9957d2c1f448e8aa7869d21d3450fe338c345ad4a5a0305b6aa42649f16a9b1464f9367d0fa1f61a74a9e9627e66b71164bc2249514e85a6cfdf7191525784c9f73f4d828a8d3890afb2644684c90b37289f53ec5)
(br 138
(k 7 11 0x2971f4bc29df64bed73f18b3307d8687d8c98a4bc8692a6299b292662548911a713167f59b0a04628ef30c7dca61a4b4950f252d16ada489fbee32911331167ed2e921e4a728d199f8519e5592b251ccddf310a79da662d44d9f451dec235165a94f5f0aa9f54f199f94b16a53cbc3ea5e1ac7dacccddf01)
(k 7 13 0x25429e6258ab5f206a9529c5a94eb7162ad28ea7a961f69b29e8a464ef4a98a277295a9c61a26ca7146952333110d4da32b1748ad1c51948e032d1de4f89f264c333923262a730d3357831a1c4a98a9f10229662a730e5a266a5cc41c51da5a67492962634b91c3516fd)))
(br 100
(br 79
(k 7 10 0x12110b4b22221642fb11514e47cb60225b013eaa41fc858090d13f80c140f36da5b94fa297152030544adc72a664dc53d2e5aef2420fa38ad4a7242fb9f8388715ad2e5b19088a629927efb8a91796838ca48acc4969ca1ca7d33c4666184991f6214c29b0ce10b37729f642c5)
(br 83
(k 7 9 0x1e4988fa8690d4acb498b942551943896c64ce45498cb4ff1709533479939012948087988a565a23b3172bbc484478e319a588326ed61c4811318a9a4414b67d5b82d8ce8f276476967f25882a247123a99254c73f)
(k 7 10 0x12ab523a72a641f47cb15520717db154611d62c5c62b953287072a7ec51ca8720d3245c9fa6546242c509e4167e729f48ea5e72a647283ea02839fad536b70829caa93e89b2349546472aa5f61ca57234464e24051acd027cc4e23aa6d6a1e4908fb97a3b3f395328f)))
(br 90
(br 79
(k 7 10 0xef26ea59fc454e28b09fc650a1c438aa5163a5230ba3887129d2cfea7033c84fa8087d2328d2c4e239422c7f38cb40e28ba5c85d29b04687dcfd37193bcce3fa549087196868d343a8a9368f32109b2b898c548a84b96c6486a6280a331d2f9c6961c438aa40e34b9682b896719fc65f68f)
(br 91
(k 6 11 0xf21d2a72965a890a5969ca1a3634ce2e4cd4b7783e94652d94f914a4cdad3b9fa0c2d85b3e48d549328f09e779013a5ca1c4429053a5125f0e99896b9093b80a0e7e9b)
(br 71
(k 7 12 0x9b25a27f211c5014d882871a5c34e912f96c055210680b3480a6e4e28c38a3429c953ea044b5214192a4b494a3b3f45ce2b18c898c549891d80cb466963197795c2434b3ee7e08d8a9018ecfc96a6317af83e69a8ed2cfb93852d031d11d389218ba3417c671c67eb18c91512746a3a58c644c50146a3a7ccb5de4b136c3)
(k 7 11 0x10d103193448a93b96a3b01297311522a516264953f8749c44b56272923909193ee7e674db5c7d9d209892174a6e7e4c5de1d319459a43f8a320290a1a7da54cd33a349626c0d266a349b9f9de831d246a3254a2caea7))))
(br 125
(br 70
(br 79
(k 6 9 0x21a19d114a9a36d11528af9389a24ccaf4b6221c430c9b3395f451f642c512f4b696534851c67f19)
(k 7 13 0x26c2b4f2455164c5ca24222c6388ab65a15a44aa4ce31471062cb622869114862a485caad2792118e4e8725a45519137213ccc39f9150fa8cc843892b2d8ba3c4a906119435873f4785691948ce367438ad45abc1c61a22a718c8454d29191248e7aad116554fb0d20a33469a6c6642434b5abea5c5497912e59888cc3622a7))
(k 7 13 0x4649b116af2329888b18e42a710d909524364e48474cb6328f12d7ca1a4b48b3964218e4e14721628af1d32d8ca1c43871478ad29cc62bc8714658a3ca39214b696254719fa7c888e212a7131a9e3214a18e5e4f529147217ca1d8a7922a15a748ca4a8ad535ca82c8499c36da2c486be4c354896be4af4fc4550d3e4e55398e4e4852728ea5cb45949596ac4939639688510a204ce899fb0e3283))
(br 130
(br 65
(k 6 10 0xa72149928c265ca9f93f099a5c842be1b33b6a6c8089fc861a74aa4619a2908c39fc645888b4ccc3a493368bf43192d4762e3442447d80a4268a34a5899b5c767eb7)
(k 7 10 0x344a74842651e22e9f448990be9ba7da2225174fc9f53adc4a94a27f294853210f2151b143e98a29d0223ca4a556218b1714b96a670d888891f431a46a72543e90b1907d4a8a327e999bb16424dd3307d88cb44ce969bc848b90a2b31d0fb214ccfe0210eb714b18b3729642cfd3e21c8f53c84a4bf5a28d))
(br 70
(k 7 12 0x2bc38a7c0e23e9124a98b1196c5c8890148471444fa4548927d1e4566220c474e288d2e1aa711e4fd4e4dd3ec314e214fd4fb4421cc586886abe4e2328b2328698aaf9083e94e80adc4368a4052a629c49096212a8b29df280ab65a4c44a96298c3453b45fa0fa26c7d2658b2110a3895a2bd163ecc490c05cb23)
(k 6 9 0x633bcd145c689271174b214429d2a55395c29434a154e68c746b84acb50e68ac49f8715793f5393f29c4aac51ec3)))))))
(br 87
(br 125
(br 114
(k 6 11 0x24f3124705263150811c4568fa691869652c4f95a5ccbc185d2195733f859551949b8e21868a8d6288324c8f1942b2654d9262c54e3a4ad41d544d8e949ad4a28e92b50649a364f21)
(br 121
(k 6 9 0xcda6c851124688891d265a12fa4a7eb9466430525a9882d45552a8da6c864e6294d1c493c863315)
(br 86
(k 6 8 0xa2b144c52196be4236422a497b150b152f996c4488a422172d21721a595228c9b29c3794590a54909a29fa0e4f0d1a22350b8882ba8315541dc6970b9889fc2cc513f8598a7913f8594562a364315)
(br 79
(k 7 10 0x1d288cb44858a287334fc8fd8ce30525a82838cb62212a5a9c63226482c6416a7196c2c184de1851ac590d2c434e941506a92165c98a224954c8b9254d116190c2cc50d1a6a53191214c6964ec9ea5a98d2c4acfe321226f62dc4e315)
(k 7 10 0x10b4642550b3462a42c3494727868408d321454cd8cd35112164b6324864ee922244519828a59532d49e1a1194a9196897421c6f38a244b6168ca9aac8a3256530d8a849e1a2169528e2b4d44468a66aa91)))))
(br 90
(br 77
(br 128
(k 6 11 0x613ecb51d1133924e18642e91d227c6f11396a7a90a2a513e971988ada964f8e9c44860a8aa3a99)
(k 7 15 0x414e79cc348289f8ac644a41f6f22c94b39ce33986893ca5d21d3278cac4067348f327ce3158c899a965b9a46122427d2a991534154b39e7252e3a71868714b4e70c23493e264278b671184968fa6972d2dd3211ca4791d0d2e538915474e58989c9f4610de106a59a46f39e1a1bce7a3a3a729c499518e5246738991ce71476970d58921395d331))
(br 69
(k 7 9 0x259c63b4b48c6886d808e3150ba74873a3c8094b869c4e927838c3496c059a484714c4d18ac2c4f8f382a022034b96819546810ba27c9e710d1408d225a4b38ac6723a489404d12c48091d969c59a1028f1026897425a16809434bde64f9c62b19)
(br 117
(k 4 5 0x2543b8dea31de9321a7489bc75de83)
(br 133
(k 6 10 0x12a7723c809012428ab9d1ea30e92d8ef52d1e3a5124aa4c5199a68a6227f1934531908409628f202a39c8d12e90122b3119a5889fa5c34e20b8d2e430d395d283)
(k 7 11 0x2329523c8c90d93a2a9322a7790d3a64e434869d22c59b2d21a98c5632832324667e9984067f198a886d84d111a7cc064e07780a548f23274a024c5014648aa1a809f2ef2596e8324298a02203277c9013463a23b2723b19a98b79fa4e965b)))))
(br 115
(br 153
(k 5 7 0x359170515a62a024c498d55fb2316e62c84418d627d8a314accc5fa272809addf15)
(k 7 11 0x11942c4667e3be962333b1d21c60256d2d3615b4b45a9cc312242e6247454cc5322328ecfd4e61bf49c9056695218482aa53626420e8e255559fb46160d185c044c905315a29f1a275a5c849b9377ea163467642c8b1329b13668ceeae26c45d6c98a024c451c054e465a33b132335a30b9f84c55a4c5330b04fd6662ef15a4f98a12b214c61677b469715))
(br 130
(br 117
(k 5 9 0x13f3325e1c63a13e7108d4fa66434b21a74aa4b72224551d809153cd0cc5)
(br 165
(k 7 10 0x9f2a438891c051146d0c3882e4e29f90c644062a406429910d96a425489fc0488b96860ba8691f218ca9c418a1d2522136a1d25624f4c539441c362208fa4a3602395011329f2a4b73164333106474418834fadcc54662a404628f29f20e42d1)
(k 7 9 0x203150b6a708093e6f20e2ad10629bcb618a6f358b716268bf50733122468fd9182ea4448bf4de05d8ac6474bf50627cf327e9b8809c6468d089394917e9bef68b071469324544062a5ae328ed767e2032345490a469c8c58a9bc27ca9b68e97ea0e669b)))
(k 7 12 0x30c486ab3312a62be4aa81f4e256cb52b012624b6023149990b9415b55116e598bf4202718a9014a8889fa6525480c554e33466c851519a8b61827e9652e172d09e66952fd0a6d2d3e85c54549312c51114b889fb55328e952886d2d3b272388bb532362aa709fb351509558d6d1658d3f85b0ca599a49e1a22c9399b3b7e90b19b3b08fa694d2e8e34b8ab450719)))))
(br 81
(br 83
(br 125
(k 5 8 0x8ab948b8939fa3488a428aa6c96a0a72a2a3261aa913f8a8254eec986c9c93a7f19)
(br 117
(k 5 7 0x13f2435327e94cec8ed0c47458ca61a4a5d2454a1871a5c76620719fc7602b5)
(br 165
(k 7 13 0x1274653f1de1ceef968b572839cc92d4d24b1ce5a992771214b5194195c86a2a8e85ac751598a4220a8a92ca26f16a4697e7e9b1927289d19279396a623b3119272c84748fa4851554a869391d1f633019f84c4d3193945a9cf017796c3a50d46857418f3096838c8935a88aab5ce8b)
(k 7 12 0x3cce70612163a8ca4219273a0a8cc8482921405316493173a3315a98a9b24276a6b59392d26254e1ac90ce9faa70599a6c1e64e8b9314044b51580c148a91580a1a45662c922ae7131204b1419924555580c667f3b))))
(k 7 11 0x1e4728f2eb0f22d9073f39c9f84c521a593f4866ec56488095dce990e75c8e79d89fa3439532c94dccc4188eb144566ec975c5c9f89e1de52cf34ee7e7127e83214be25a833944ceaa4be86a9c04eeb5))
(br 117
(k 7 15 0x40454c144152142a2a54bec345318a8b111d38d2e1a809d258472c450104867f013e8475399f9c4672161a4a51d74a6c80883869d2a92524063b438289fa6c86aa4869d32711145488a2a90a6cce9f22a4b6222a642ad1318a88549e42e57da9c2e5ca8e94b4f8913944f9cb1113e72c8490a7f014689d27c9920a729224ea6d924c50120274a6d6ab7)
(br 69
(br 83
(br 159
(k 7 11 0x19a9f09f4294b13ecd2c51e86885295d28309f10a74c051a2328f0e2afa330d2d6e941c14232858ea029b9064542b91a58c648a8718ca7c828718ac044289f38c7696b5105256028c95352e6227e1a0952a6028c9f44fc350a10b1d20c429527ea329f7483cc751556b9c318638c9214648cc553e2430d4555afb)
(k 6 10 0x4341070d42c1472a222aa8586bec4696a1e7111e672c55f743088d1515395f67387dae50d2daa191f01106e98287499d6aa90e9829cefd))
(k 7 12 0x54bec2b5fae70e2909013444065a710e3194696a3f51941838c5490aa442c65f616b2115a38bf442c65cf3f0e9414b58e838ba6324048d414958a8fb04f2a6a6b590880a5494ba488a2a06b21ce36d869114abee669b074cdd3e23c3350a9f418713a53712d162834791320daf195a8fd20c389199b9069f106d782921083428cd4e56254c648ca2b5b738fd0d754ad41fb231bc834fc143a5ae7eb9e66c3))
(k 5 9 0x85936c93443a61649936b50f218d9a74845602406aa3461acd3a6761ca4ab2427e6974ad536a7)))))))
(br 116
(br 117
(br 130
(br 136
(k 7 11 0x4d453cfb0cea72dd3e3966687ca417263a187727ca713eb7a59772d0714f8b3abc458714fafcce3944e93d54afc50d867da7cee2ecab28680afc2a7454f976fb4385fa656f2f1331527757841a5b475f827d1ab92fd6f2b)
(br 128
(k 7 11 0x28eaf2fcb70af27cab0ce9b286a72ee5b0f18611b57338aba7c9d2a57e12d7d9324faed0e5449ca5aa49fc3f94c528ab9fd0c2ee6aa199d4e2d49927c4fe668d5bc8c53853ccd362ac9b0574e230cfd56a7a1853cfc5d8e64dccd6f1d)
(k 7 11 0x4193e55cb729c538c34f53f390a927d7e5bb9646187391374f54ee52729aa7e2e2bcbf2a6a725296a7aa1a7c5797f2f879c495853ca52f87935139539a64616f3313f5ba86a78e92b0b729d772308d5396f17b0a048b92b26e33c3c389071d5782bc8ba1aac8d13348d769b4384396b4a51743045aad0394a3428a8791aa57e1f50f0a1a153933c8c4f5ca39672878ce272a39fc5c22c42aac8da1c754eb1)))
(br 95
(br 142
(k 6 9 0x24e62a7410e4d59aab46831cd49bc2ca1a6e8daea2c214ee59d373384699c38a153ec315e518a39399a28c4687b944c69f42a6451872a36862aa3cd0e6a50ca39383ba8c3952d1e4ee4f9cd6ea7)
(br 134
(k 6 10 0x1d50f24296a7c215454c8a942d174908754535468a3549478585aa649d28e4e8312718d0a9a822cd28d2248524e99aa9715ac042d4a3a5a064295213e735b88311aa330e4ea7)
(k 7 9 0x18a9acdc628a726e8b9ad5449dca2658b0f123117559ac2c49e5a4b5312a5277295548d2785c0420c9fa292f2dd272a7459684fa567911a2b49f3cbeca1a0295cb414e8d264aa42d566a13e7d25e99877266f7a1a2c5492f4fb0c2048d969279892da1a9dcb11)))
(br 90
(k 7 10 0x20e9626d6e4b5232ec954f846a0cbb43c43e5296a469f539c44d87d20d5e2147112349d0a692527d53ac450ce23387157846ca420ccf2706741c8d4ed102256f239a8a74f52d879352dc53c9c2354e2de6b234b61b01)
(br 125
(k 7 10 0x2bca713e53ca419d3621d8a93d342ed8a72cbc11ae553851cd53f170a72bdca29caf2ee5b0114e172538af3352a8d1434aa8a2be5e5da6e5a234b125ebb25e2e495518a2a1422495a3aecce9f0809dece554bb11a871deaeaf11733a9e6b11)
(br 85
(br 150
(k 6 12 0x28c7f11a476868b04491ae52562220335112e53163a610ee1013ba249526e831fd860b78e9fd4f4b1161c4c32c61a8ece42341e4e29553b342dd4ebb)
(k 7 11 0x728539a26930c6290657a366b2111645cc3628234a6af21cb7448770ee1dc89aa8f287235a24d423516234ce3fd0c3f9763cadd4f1d26a545ca85a0245c26d0a4a99ca2a66870fe5d99a50d0aa714eb7868b713ec309d43b449a8792ed6e4e446cfe86a78ec8c5398a4452914f217293d11b2111b2986862c5c468671deaa528236ba8762b441ca8d10a79a1a9e3b0f))
(k 6 10 0x22e405ee2e4ce9f15586885808cd2163aa71ca868a78e872a6472a749aaa602b70689e50e394a921a72a64314798ea1ad15787299c9391da19e449d214a61a50e3a334a1c352a4c54372a354f0f))))))
(br 82
(br 128
(k 7 12 0x11743d272629e93d7d90f45d114f48883fa16852de47555593d5ab947b93f4cc61bde4615f277d9ce3dd331871727e2dc44abe4f0b5acd4a5a664cc61c9dcf1d25e91a2e48d179f88710e4795ea9085539234750e9b1ce2ee3ab799855976549234dcf48b9524dce61f05)
(br 136
(k 7 10 0x689131d1174fc0c9ea3a818e51194594f1d22e9bb0deeab0f2554ab2aa797294b4f53718a4dccc459767915d68aae3b0f26a2bca727e1efb1762dca716ee5978a726eaf618bb1ca29d772f16e45d0629d1737a7e064ac9f0539ce5e20c794fcf61f05)
(br 104
(k 7 9 0x2bc579a4ad8ab9b88b2ad4e30caf1570f40d073d13627c5bcadcf3515e73857adc6188357b9e4e29c4ea6c53a2c85916af1191a67a2bc8b23ceeab87c744d95e22c3faac22e7a94a6e1e232a72dc4d92945b5e0705)
(br 64
(k 7 9 0x43c9b89b2ecab878a1cfc8788f93d25cf1d26687853d0c2deba7d9489b15e7d0ab6b90f44dce8b1564dd7645a9e730510620cab6b953738f722c418f2bb17681aad4e27ea18b6a6bf5867dc64859ce2baab14361bf6323f48ca468bcfe0b61)
(k 7 10 0x15f3524673a1e30e32fd266266ab39d464fc73ccd761568511942a2c3eaee1f1d20620ca745cfb9a8c3216998d761aaca6c3c48c5b45a9a9ab9dfa1cb4b137558a373cfc73ccc2acfe5d8bb3c88f10ad710aa72ed162648f29c85916559dd5e72c3e3a51)))))
(br 68
(br 152
(br 114
(k 7 11 0x2daab2d5714d493c5c978c526c4d9ceca45c57bec579564dad4a7a6c3c25e9aaae2613e8b29c1451653d361efd0c34cd565656a49e2e554aedc5655361f010a5abd7e22c2366eaf14ebb55846a9c27cf27ea2c53a6c57916478c226d0aab87c7410e9babcbb968c311e45ccc57c9c9b9552354f035f8af26c469168baac97916559362ac9b46a9e1f11)
(br 126
(k 6 8 0x1368b16e22d5621ed1579944cd3f8ea15452a6738af8e8bb4c85d95eab68b142fc85b9d1622e9e539a335)
(br 142
(k 6 11 0x26a42aac13739cb7aad2cca34468cfd8aaf18a132c5738c596aec4d8bb5b89b97e73abd8b3308b5588b578bb3a88b27453976558d729d373f42868a2e429173faacaf12f23d0e73aed8b0f)
(k 7 10 0x42aacb539c1a54efb1ce186995a9574fdf6bb08b344ca55df612fa5d55015aabc5f880ad56e539764455f2717e29dce35d6a8888ba2e33032662ae1e55d0f4655e484619f7195d88b2ecb53169a31454d4eb515e4cc95abce62d4fb5dd94d2ac861994579774515399a2e2bcbb61b16232d))))
(br 159
(br 128
(k 7 10 0x3ecd3554e448d33aa96b0d2463ec148285dd945396e5796d5dc14fa594b566cb42d55e2d47f22cbb22691a6cafac8429773345cfb34cd41fcaf22c612ec8555832d55352aa8573835d368b26650ebaaf0615baee0b1d)
(br 144
(k 7 10 0x8ccd4e51e68797672ad42dd6a0cf557293716a8bc666a1174b0b75aaee5a6904d9135db165a729f414e8b2bc2dcd24caed6a1772d2a5562ecaf7dd145488b4f818d6a8b538a2994418f345ad55e27c8ca9c1fc6f18d4eb55db343161e16f3729dce39d5545c29cb75dcb5571d)
(k 7 9 0x1139a91728b2382882ce61a3342ed6b4541633510e71caab07d4d9392ed4f058e85598653c763243486cb5191765787dabcb705b0a0491a1e828bb2a2693342ee4745073d656b39868ab39c8d0fd459433f55e2dd77054e63ad1)))
(br 145
(br 93
(k 6 10 0x1059b8fd26735739193f45be421a6673553a2c9a935465fa24f450b75aa6533868a2b460b5114e436a21f68712ae735c5aadc9aa9e423346912bb4c76032d0b526dae4053ee5)
(k 7 10 0xe540552bf13580905475e633a9c2757e2745ac2c4b56a9b5b89b25e61a3a7353c9c14e6927c7d8294d908a733486a565ad665a11668aac42a9e3b0f15690a8a465fa4065a243190d3019a8ab29ca2a9a29eab212669ac063af7))
(br 173
(br 142
(k 7 10 0x23daeab20aa726c539ce5fc9c3c845aace7b190572aec2996e99a3254c1866793cac8b5f9334d4c573abc0c67ea328b5f88b405ce4cd371351cb2f45d2c72a433918473a6e44521aaa328555bdcaea6e99a4e7287ed5505689373141e54e9bb962218b37908d1416730f)
(br 144
(k 7 8 0x57ad4bf3ec9392716f33a6893b0caa869a6ad63225f6529ab587c344ae1e49df64cc62cdc938b53ee1669aa9373ee8ae517e22c57aacb59b88b3dcaf8c9372a7191275d95efba287d99c8c9533ed6a8b1f62d4fb8cabd9b35)
(k 7 11 0x43d352260f773c4d179ac0499a0616f339ca1e40434c0e2f05055bdcb7959012ee4e1ee2be732b1762ed87277395529ab5878b743ca8cce0b0d1ca207051ee57afe6aa2c441a56a4ad27a2a0a1f502207351f429e0693d162319)))
(br 90
(k 7 10 0x24e959ce87d44b6906539ced1127334bb34c6487a968f8418c86933457c34a5a1e2ec5db9e3e15e698cdb4e216e9914b8689926d140cebf4c95ecd0675f96e5592d4d9a50608fa566157b3426dae3cc4dcb467579a52a06d2ed9a2dc531f6671f6bb34c643e8b72766734c354f21)
(k 7 14 0xab2fe222acbf8eb9480a1a888729a4cd90a3b550f710b3f53e3f5563ed3654a2cea4758a4dd2b23a4766eab23a7e9524451d57afc90bedca510d18fa1a80a2210f3ed5ee51f4cd908578d14eb14878ab9bb963a8d12b47e4230d4518a7d1ca2acbb62c762243d1d80cb42ec20d3e1eec31a5568b3a85db0c8ea0d8a071579a40deaf38b352b19))))))
(br 145
(br 40
(br 93
(k 7 11 0xe754a323341c50a699aa9c242a96b8e73f8e720d6e515352a30553a642b65a9f82d4e32f458fe2428b3392d133429334199dae1f473cd44fdce850cf0510a4bcfab55389927e13e5a7d1ce815ba6c1f485628b71165b8b5214cee74d87d2644d55190a154e9f)
(br 69
(k 7 10 0x834045499d36e70e52d5ee9f072ae53eab0ce4c8e5548771531787826efd58c744f9631926a54c849ea3a9ac05eebf1522b43367e235ee6723a7bbce6a43cf340499c356a27254ccc5252da1838d0ce62067254c3e0a28b6b2ab2f096335573313d0fb3982a3b0f1019a9198ebdd0aa7)
(k 7 11 0x2dc49afc4296aa70774053616a9b539fc5492d0cf015a8935f84fc5c22e6896a6746885202b54db5d5641411b3f5450aab1520cf3f4287f13f4299d6a9b53c3c11a5b538959cc404d1469ad3e18610a5b53a34bf07d80ad5261c4a716a9311d3b919a88a8a160290a35562648ca42a914ea89a280829eab1d90a1480ad536f7)))
(br 54
(br 93
(k 6 10 0xe556a6441562978830de404ceb56b88ea5a80cbcaa8b19a96a67738e70693ead56e9b23a46445a32859a88b5a88ed24d154c3ca2c9796f3f82a9c4056a62896ad54e9f)
(k 7 11 0x16a9d5f8b55b8b55385aa9cff270735f94e4746710a2a4cf050e633ad419eaa0d19ec151d42b5d370f0995b8bf498b530c5f901469ad3e08d4296a5b5388eb0c2931d42a34b54dbdc39d361725abdd3e2b47ea74308a4c1562414fd42c3c7e89f8c856963354663af75f88c880cd4b4a924fcb5abf33aac751a8526a4059ab511a43ce62ab330fb0f42c154e8b))
(br 93
(k 6 9 0x10a6316f3f07f6b8b14394e9507997a3a194b51e5ce2de560a941b5c18b1d73adc3ca9e7e9912f2c6ae16a9b1faad738810e234ad4799e54e8b10a558672dc995a9192dcf29f)
(br 69
(k 7 11 0x45c45e72548fd234a999a1c8b8a973858c745ac04e51a25aa7deec321a72855c06a219c991cead9a8e5435fa13733c14ad26b01395522867e886ac5535728654c5e1e26b212e246a6b0126b1d23b197bafc4f879569052d48d80846c14cd2163a4845a91b014643c890a151b1d7b87906782984a9046d260a8e9fa8587842c749a9ce979352151b010f2ad1566708ea6a8546bce66a7)
(k 7 12 0x34517136b55b858a3a7353c9c5390510a8d2d53635ca71a25a8d12d59a45cb55499c2d54e7f55c3c5f89d0809fca94688d39a645aa4d6e12c1a29d2a51a3c9ad3e16d4e3445490ac313e4754e4ea344d6024cc9990ad536f7)))))
(br 152
(br 47
(br 114
(k 7 11 0x1e453a743ca2c99a068d054c5d462351623c795dcb4234a9459332671d2af1751816e794f85b94f4b14f5546c4606bf22e0fa469444d9a642b513f49e2efb09f1f64e96a930fd50d3e4e8aebf56254a2d7e0a939bec1e48d429432d48d589e68b1e69b5384793e7929681a744f96a8d0ea46aa5570f)
(br 150
(k 6 10 0x8b30c458e630a34474d258a745189b5d9197d9861cc45d4626e1ea91867daeeca7529a88d146190f5593311d27d5717518e730c9f5db14b2895c3cbb58a025345d9a642b5)
(br 126
(k 6 9 0x99c7d1327e999771d24e29c8b4ce3abf042a668b266bb8eb9c2aa85538bb618851629d68c64116ad17e5da649d0bb689d40828b5f9761272f1176b53a16aa1a2ab2ed8b0f)
(k 7 12 0x2ab0339c5dc642a48ba755639c9f5dc3c428fb54a961f73f52d462d51939c9fbed76938a7051a66aa45cf253c35e972145d16bf39c8bc642ecd7458694fe32b581cd422c795f853a14a5aedce314bb22c5594345afce79984eaacbf2ec2ad3a5d9d4216a1a2d7e23257d1a8b1ce9b539195da143449d55827dcf3f5db161f1d))))
(br 90
(k 5 8 0x232a729ae50d712fa5abc195363ed1ebb909019388f2fc5d916a726e0735)
(br 114
(k 6 9 0x2bc26d3e588f246a9c8782dc3d034e8c35788eccd03053dac4fa14b17ec3d16bf09791aa724e46abe1efb)
(k 7 11 0x4dc3c99a06116a787a343ee221772d1cf3f4cc4597623c67116854d8af2fe170f8e8d129c2c5762655e53c3c4d93e1953253b9c5791d10b0f45afdfb552068b9035388b94e27d4f45d17032baaf5f84d95b4f27e4652181a9cc373854a96af080d5d1e53aec5f94e5d95f277dcd42bda2344bb8789b27dce10f4faa49d2bd7ec5))))
(br 130
(k 6 10 0x11345d190a94d97694826ec32d89835d16a727cc38b84db5cbb27e336d09f4589f5d9014da268b89b27e327d136162308b142a9d164e55e26d771d)
(k 7 11 0x94c3c45e7a9691345e6b0103e9774b1370f047c9d5e5dbedca52c5b536bb2a65a22680d2c53cdce715557bee6b2108b2ed2d5a89f6288f16a7da6c25e714d885458af7d976a714ecd9ac6468842a2c7290a9b2ee1e14e2dc9b29e4226ca7809a3550c34d90153cd5cf1d)))))))
(br 126
(br 104
(br 105
(br 138
(k 7 10 0x33aac4aa7c4d92f0f933a555e25e790f28ca553f3710f0f29fa18389de4a9732f338558894fd0c2c98a679ba1c4d8829054aa2c4a91e79558874142b65e479e43ca553ed70ad4987720c3cab441d5532131859e4a4c153eb7)
(br 124
(k 6 9 0x35e869bd144d89b27cbe26ddf550c521446ade631315544e6213e5da1cb786c8c6b91e3a89d11aab3293326f4b01650e8d4dcbc4dceab1aa8559e58b1d)
(k 7 11 0x16e26d0b19087978b14292f6282c4ce8708d55b5c6b90e8f10e26e85588479e48597a7c21679568859e53eb72fcc45c9350f35510ec59895b15e4285dcd56f318984fbdc950c55565e2de27318fa241cc4a99c2567277579052547792a7723b37232f74f85d9314fa148ea4c4651d36d0c1ae32224b998a1a6743846922ab264ad27d6f23)))
(br 130
(k 7 11 0xa74595f490cd5789b29def1915102adae8b2be933f8ea22891768f8f72bcbb9ba3a06d5393ef728aaaabc33aee33231ae5d9459b8d7176950bb12aaf97d56322ec5dcd45588ea9cab27d16579773715e53906558ab4fcce9315)
(br 85
(br 140
(k 6 10 0x58d14c509f9e52f334b1aa98a6d14e1624ace41d4912565f273355e21ca72dc4a99d77231862e65e25f272e52213e9799d2b15)
(br 135
(k 6 9 0x9ca223163a9aa252310d50c66d56724769315022a7945b5c455033ca1d5a1451e1224691540cf32f05f9aac4cf31)
(k 7 13 0x9cc7489a6a21c798e88b23a97abe22890f2979626282e9fcbb27432a2c7925e5899cbe0f22ed5eb744cc4207554e63e4e62610e3c9fc8b24eaf888791ae35e8a52eaa8b2aaaf8ebe42bc67254cdaa8cd2893123ac514938b5cf3150ce4388a99b3f538a72ae6710e53835a356e33d457649c871439c9dc49922b710d419724a99d5f23)))
(br 135
(k 7 12 0x9ca229a8cd44e3a89273231139c851a4a3315042a75862ec9f42d0e1d48558cc4112216628aa463196c4d48598a8627e2a8b5383999a894555e4544f91e53cc5867909aa9cbb4490d9184f94e4bc671164d97759438a758d542c4d76189b22d4e5dcd6628d)
(k 6 8 0x4348ea1b3f53a2cf710e538aba1ca71133590eb714e8699ea2bb085458bb29cda0cd53a2c5bbdc53aee4644cb11629f9b4314669455e2dc675dc8c5389530d5e4fc550719)))))
(br 97
(br 92
(k 7 10 0x126d70a1cfd0aa709f988b14d9230a758cc656670d7899131e66216531156e70f24a94ad795895939fc4b53913f1f0ce4fc66462328552bdc7b843dcb316b82fe624154ad742826a428db0f5fcc426a8cd5d7e475ef231315fc54ce8b)
(br 98
(k 7 10 0x25215e5dd46463dcbf23ae77c9c4a492311f2d55852c7515738a58ca048987b8ef51466462fc9f2be2a10673a168f52a4446505418f95597f1108f55827d0a47aac5d95ee79782ad76d789819d3e23d570f07148abd7f31)
(k 7 11 0x44c792fcc42051ea51ce7b9270939cbdd7e2f9c43dcb187a4619b0f465060b133a6ca715e8f738912348f14e855f913116bf14f2317ef9328ab0ab6b94f0f21ee71ce2ed4f231ee21453bddcef938c348791f1860a44df211f82a462a39c4891b1505da3e5a5f895d544595e5d91f2d73be61a123150739569147a963295)))
(br 83
(br 152
(br 95
(k 7 11 0x419e49d81c744bd3b0f112e512f878b93388526aaa90a72a24e620c9312f498e68957897a3a85234aabe5472b10a33aac395151130d998630e29f11d5cb949b865a5879186aaad232678185891d27cb1568e542d0c9a8711b562670712156b13e6d5c91218c439948d56cbe1e8b)
(br 88
(k 5 7 0x12b15b350b65591622d5a19ca32468793f0bf0faaa2d728508505f45ab61ee5)
(br 81
(k 3 4 0x8d17c869334ee2ae7)
(br 60
(k 7 12 0x52c4990f979039d8e7085a189347c3e965b2662946116b97a1479ad649a87158785ac9342c3ce7818234ad27cbe448872e438a7e86225270f13e56b9e968b10a17cce25f270ca8a94b4b3f889cfd0f21e99a14a1a7e99c54528712b62a2948942d2d1624c728319372fd2d5b4319e06ab)
(k 6 10 0x1cb0f4647991e8c9f222c17516931772d5591b130af26c38a2c4796e97aed1a21e2b4a1c74e5819fc5688538a2c13e891c65abb5590f40cbb15a8b1165dabdce87)))))
(br 134
(k 6 10 0x95a1e5d9c487976810ce45ac4919ce43d1924697b9d031524e5d92b5f8712c646146254a34bd767b9c4b173be4918858c87b9a441976cd7390212a692475933481a89192fe2289)
(br 140
(k 6 11 0x2546d0da44a2b4322a8f010a4b234db059fa2ad7286aa93f6b82ab3f48ccb1d10a33a8610a8b6bae4a1a96ba8111e21495416562e49f0bf42c760620d43206d723d4b112aa27f055149555646b1)
(k 7 11 0x294529f3131031514335e2a2aa45c8cf9588bf4b497a3a4b5f2207378ad5622ad06d294b622b494d8448671168591a2a8108299c45a1646b122b11aa84b6a24e5630f051a06a248d631d20a5fc545fa0a4154a2fcaac162b11a195120b1311621471a8c3c94a0b151ee40e0a40d2b87c45aeb9))))
(br 76
(br 152
(br 95
(k 6 10 0x28c879ae8b2bc215a655516116654555e89106245a61ad5e0c28195453e6a22643c0c2f986aa651552a8419551b1545ab40aacacbac2cce838181447948d2d4652c20d3e51c2da6c5)
(k 7 11 0x15aaf08756aec2b4895788d5dc3c45881a1d361e56e26c8b0ad45856a2e5e18b2f33a1cb15d82ed122ed5a4dcbcb157946e70ca0cabb3585dc4515438aaadd0f2b2d70877ca5e46aee261c5371035be16454b7a59e4b11ae42d6f135691321c43a7c54cd68990ebb11d4390b4fa8d8ad3))
(k 7 11 0xa520a7c90552d44588459152255ebf34e2229515a4ab434c9110548c569220a919492343c414d34d8bf958e726691c15771da89050ce7b946bf0893e66e54cf999b4e22c52a2112af2a2bb8783c8a3153e4515f2b104a922bb8f8af2ee56448bb91d45ce117512931525652d4657916f90af88a257f0d))
(br 69
(br 153
(br 134
(k 6 11 0x15e6bc3c478ee0914c4b12fab50e25471225ee2349894b7ccb5aeab13e27c4fa25ee12a5f43898ab48a91219c8f7caac9688922a71a5a7daed304ad5e462462a5453144512bf)
(br 152
(k 7 10 0x35c8f1ae9f05aca6d723a8f55c4c39d5619d3ebf16257829546d32ad0e0f243aadae39455a14a30657291daaa2a675fae42c4556ae1466ebf3382fafd0e13e1f25f9baac8704394c8f55c4c468611c4514fafdae05d9565faca1cb108d8aafc8e8718aa8dcead)
(k 7 11 0x22a7122623ee78aa443e63e1f313455ae454455ce7cce439e2b4908d11ae78ad85221cef9588bf1378ab4d2d88ab4579155f8d31038aafcd648c88c563e19a44d1d44512529498aaac8ea228aafdaeb9)))
(br 174
(br 140
(k 7 11 0xa91369194a8105fa28af27cd715e3dd7f23829312442fd2298a7c4fb5e2a7114650c67829312fcd7428d727c27dae35cbf3383551a45318a94ab90bf23c27e0a52d45312882ae3a5cc14a54093115e8297e4fcac8294b2f88a242bcbf4bc5597ee7488a58896295)
(br 152
(br 92
(k 6 9 0x11544d1d1cab19baac1c50e2c55e21c9791a796bc3c519623694a11a871e5aed322a728f211485aa835d0f3886728c551a152e554c51c7454a34cabf)
(k 7 10 0xd30caab08f2aad7559a7131ae39c47686acb5d56579e4558aab5d3e1cf5757afc48d0f5f8588f2d32bcbd922bf9b8ab06d17e06bf0ab2fcf30f4383cc3c899433cb4c2fa264d5539b897a165f6991d2361ebf6b90f09a1e4be8701855648d2e3a1462b3717e51c2dcead))
(k 7 11 0x2951524611b2922b490f98ad552223af95888ad550f34e22ad113699154ad7e444338ab2fd131d23a2c67323456aa48d1147515a192314a8aa46ab34c91a2abf8f9114541b549979514463aab17e2931582a7daeb9)))
(br 95
(k 7 10 0x1f28a881be562103aabe435e6f15888f906f21eaa5251b1548ab4b0aa288957918234ce6bd85118aae421e1e5262a2b5f252551445130d0a499ca94495739c4550343ce2d721c34d0f40cce438bda16670a23694daf375688ab4d571ae2a49f2c4cf0f09f338676b85f15a6d43c0d7331)
(k 7 10 0x39c98c3c5697282a7c4a95a21cd7878162714d9130d2543792a08d38cc4914392310f3158ab5cebb11f489290de912c55a47452a1cd75c8952b440c5458be44fa261a10f4923c8335c8903ca7c4bca3389bdce6bab4389466bae662d3))))
(br 48
(br 81
(k 6 9 0x2e4ad222c504fcdd565f8ad738b739da7150e74a98af90f29f887968b9738ab5f843cec43a6c4f8ee43aada731)
(br 85
(k 7 11 0x1ac5d8f933c7c87a2ad708aa2337359498f888a14bb245aead11d45513358d35263e4fca5455aeb908aa7cf988b14224bf7b8ee3e5ae1a715224f9439231ae7bbe4cf0d0d34f869ade2639d622246994cb705f316b2674385bc0c4699d7f31)
(k 6 9 0x2b433aa48714a56adc2b56e18aa92950ebb0e643443cc5a639c339eebf358739a6891a6955da7c9896e21cd7878b78284aa7c6baecad0f74f90e8510e2c4f741462cbc7ca2a954f99da69b)))
(br 152
(k 6 10 0x35abc56aec7caac13e34d1e79559774b15e1f2ab47c4c215722ac9f568ab47ac45793a4f91e19caf55afc4890a4393e2ee5a51da61374faad7e1771d2765dc55cea3)
(br 134
(k 5 7 0x578af5dc3c488d728923338a32ee5aab09f13e21522f97b8ab0f248a7daed30ab8aa46bf)
(k 7 11 0xa515e6bc5452a04828af146559e473c162a910f98f85dc55ae2ace722a89ce496a1e2fc51b9e2b490bf39e2b614892311daabe56214a8a9e4bf23ed34b622ad1136995e51857c8c28e6f15aa891a2aaf1e6699ee33aac8aa8e3e10a45522ab6bae44f8855595e5189f2257614715b088eaac254ceaf40817e89aac752909f17657b9e2b494889bc0c2fe6f534ac69be622c5)))))))))
(br 121
(br 138
(br 87
(br 125
(k 7 10 0x13546454d3b8c84aa026912a809728d9ad9c8fa4612b014867e174c31124852aab18a7919aa6a22255321e4cd254e28dab9dc9093348cee52d3348d164b5214ed33a9a9c388f2484d25849ac04b2945a6c84a695a3893d1a11a98ae46194d46d244b4d215a38d951b019f89099a893145187990a9c46a32466429511e51895234e24cc04ef27)
(br 90
(k 6 9 0x4a8fa286691f4e228a8908f339c4459367d90c644093f448a70fab79c88f4c86693d8ea3c26e7a9da9622cada6e7e7d12a66d0ce301)
(k 7 12 0x29c990bb3ec84539330111a0fa8b49c38a354e29c5dc9d8719011a959e8389e6628ca2cee30c9926c266924aaee4e17488a34524c6a988c97471459e54f0f1764d82352a5ca0252d578ca2c9faae99a6cee314b9107012656e4f499a9701071a5c644d9163cd0d4f051721434a9729898a7749c224eeb799919254c519c44a024ac9d86ab)))
(br 93
(br 83
(k 7 10 0x3ec4ad2443e22909353bd274acf4978959388f3ec7d4087d9a4b19f6431912f6488c9277dd8cce1fc77d3c2d4ab77cbc0e69528e963be7b279694b26697b24ab23517010792355a43cfa49d0f4664223427e1e43cfa79388469c446a259331)
(k 7 10 0x4064655a7c0fb015a82ab015a949405f73f0a5c056aef47c9c40477a5428c9546b153e12aab18a80b244a87198c3c485524066a2564efb47c5c9199215b2140462c1444446cc58ac94c88090191a328d3e838881484fb1913f0bb2d3ec056ab7))
(br 81
(k 6 8 0x314999dc7d96b271492b4c596862a7df7170fa5c899445191494c532c92ad8ab71364586496a4687d4be328ba5846ccc469194f4d296c9df6a7)
(br 69
(k 7 9 0x1dc56a025c99a4ac5c5ca2ec30e2071a5c056a6489b27df62d4c92025c90146846c04e2ab11a4d93efb9fb5c0e2aba1a02988a9235f62433d07d4be43190ab324ba11a852b41f696a1a5e713ccc61ea7)
(k 7 9 0x2326496ab705aa5434986797da9c8b96a6189b5393d0cd80ad4c311e2b4f2a7559fc3ed3e0915c92a671310c5adcf62e8f5584a9fc6712a242ad4644f8ad3ccc4feab0f21e52a27a792329533bed4f0f)))))
(br 130
(br 145
(br 91
(k 6 10 0x9d29c99a6cbb0b57ba4c2d55e156a72d5ee26ca75da047b97699202909a21a253aed3314e68bdd02214a21acbb4ca34203335782026b4ca344dad5ee16b0131490b45769f)
(k 7 11 0x11687880a24c57b8c534480a32225354666e675da7c12f23643677d8993ec23e71459014c8c525446c05f7573b8b9202991165a8952e63e26cfa629c5eeaf0d1358d10e24c90ab54d89b55b5c9587145846951464fa7dc8576155809f4808a9a4bee665253d286d18794b1013454309719959cc39a6c3f8296a3014650aab11a1195c9a2851925891b432390128b19233213ea2deea7))
(br 82
(k 6 9 0x689493165b0f0c5346a31f0b799a1e3c8c518b531ee6ba6f353792b1a2adcd5871110a9a89f9b95310ad1978aea15454e657191199c922316a243da22a33f0832ad6f3316e27f517ba66031d)
(k 7 11 0x8ebdc47aec8e8fb90abc8ea42d70b78e8ab26cb790b4452626c508eccc13e7d9b833a7ca77dc85764861e256a730c1af0190a329b061a67218092f8c86bc8656ab7b896c4c61a72a88bb6889b1ee42aacaf13242adcbb80c745b9ae1a2b7958f726ebb0fa47abc578fa11a7d5dadc68b5e020cebb0eeaf7dc867e89)))
(br 128
(br 150
(k 7 9 0x3355e2adee752546b8b735d6a2b419ad738ad63b3f1468ea422ae27310d72b51a3dca68e2ab2d42ed6e539eead8ec8c3ed467b8a33de9a2dc7b9535da9cb530e26146ab1467bab63a116a72ecb712b3bd571d0a37da7c4ad567db0e22a5)
(br 142
(k 7 10 0x53aec3599b3315e5dc9c4c96e6b94ef71ef1926a4d64653485aa8b719b239988ca944295b23938d72661aeaaa154f23099a16aa892d22153faa8858ca95eeab0d79f8b735e4623cd71aecd28e66334a3938ab26c3e9364ca9422d4e2144fd0ad71f537231334fea223c559234db5e6a2ac9baaa25eeb5)
(k 6 9 0x45d0aab2d493a945788d4fc8c9fa4e7b8f722f3f2956a45c93a7f217d82556a9f12a898b70d2bb2be4226456944697ba364614d7dabc3ed5f231865a8559a6461873952bde3335)))
(br 136
(br 82
(k 6 10 0x1ee87cf4e515e0c68b2ed4e5bcb426e5d9e61e26b0f1472d7da7c9387bc643dd124a98b2d558f726279878af047c5e6a96c3df6c324e0a745898a9d76798789bcb53319b2743c187199abdd571d)
(k 7 9 0x4d4e518a3166687cf51325a72ac42ee5a39696314fb99a4e14b9a9caa726a9f1cab18797c8c9217d8b94c61e22d191353cc3e3a15e5d89f48a549b94e7794b89cc65a2273132498c3dca4d5172330f324267374f896b149ac65862aa62cdd198eaadee89))
(k 7 11 0x1513bcb755ae42ae1e1ee4cd4646c52662145bd2c2158b3355829679539c45587953a161f311927d8fb3253643cc95388bcc41564da9e630f13693bec5796f235693148c4dc3c49d4e57bed723ed271567dae449c3fc5d5643c2362ebb4f8fb5792724e236970f53cc51321)))))
(br 136
(br 117
(br 91
(k 7 12 0x56973170f25d9f28ea9c1f49593f3345c1f4675d8499e53ea78692f177332ae020f29f14b4f91a7d13f175cc147293380882c0512263155555ac913b398ef2e5460711346b10a633ea7cab99931434aac048695580a8d322141f51a408eea323a4ed3e7353afc49e0220289112869dc86a629f9993115b0d2e62ed3)
(br 81
(br 125
(k 6 10 0x1154bd1f1dc7c9a6468ee4052b34c4aa028d2bafc4a8ad26a9526a469a65dcb68e2e4958ba7c86896cd49aa0d5a4be028722e25656a7)
(k 7 11 0x1de859eebf11f5585cc7da634d0b216773dd7e8b12a41837cbe02649016991510b49d067788d4ac348aa0a4bd27aac057e992623bc95869924360a27cb969c5c20d2b5ca0252c6f106b112d95a361a3e48192b2b25a476ab272624acfa7b92d515034ad2786a357ea7))
(br 86
(br 95
(k 7 10 0x398737b84cd457da14ce9f0d34b4ae1f49933a0c4c8af4b5f6870af1e467418871de1e6869f39a9c9994353896c2c4ac7d331f687aaa96d0ca19559a95585cbd0e2350b34c69dac4d61e4d5f69698c2e4639a91f4bda685d54ce8b)
(k 7 10 0x468794c88368abc07139d0cf226a670b13dd174346a9c468f226c9a9522a6bb46a1d5e0f24a99d4efb3247b845bdc1c5164299d3e23e8b34427e6a4d87922c6746bed0e079234b19aa4e671163f887a5a8b1fc673cd0d4eab1ee0b99799d5e1df2f242215623c8b12624ce3f2fab99c1e4cf17068c34e226b3d434be80bdd3ed3))
(br 76
(br 134
(k 6 8 0x99a2e87106c3266af1762ecb627cbb379351fc6741a9c1355d99d3e1dd5e50c6699d4efb10e5386b4f9012551606f6b49c99a4f574190520693d54cebf)
(k 7 10 0x2bc5891543b4c5793569a247da9c42a8a13eef29e2a22c9aa749aa2aaf44afc2551a21d923dda608d4f95f2f0959ac55f60d613e637d92faacd43189a4bd27aac557e0a79ccac3ec4f90ebf9acbe0b0128627caf29e6204a99e6a9f1768aabdf62028e9018aabc20e6a2aa798aa7da6d1))
(br 83
(k 6 9 0x7b93e72d0c46a4f5512b80a7a4aeaa24e679888eaac5597268a349ea6279a1c3c5547d9ea025ac4ce6a67869291cb2ba1c1443e864d499d0ccefb)
(br 95
(k 7 11 0x8b067618828f7aaae51643a741f50e0e280a1d16a92628684ac350110baaae5164f45ccc44ac358621c777daac554fb9a9de6987bcce8651c69a6b573bc0ce7322ce2419de7d9887792b430634a99e1a34c97a2c97bee029f)
(k 7 9 0x1fc869a28730c26c9543aec3f8fb23eaaa1a7da550eab0d33ee1a4152f156f78094319c7d9a72f20a7bc043dda61a66750e0b0d448c926a2ae870528633bed2a26a9e9e4830674be6afb28a28a574ce8623f4513da2cccce97b4da29f)))))))
(br 124
(br 105
(br 104
(k 6 10 0x4cc4f931262c51762d29f42d16661774593c3424f0d4f5371564fb151a24f0d3caab1d27a4f49b9df55979550854fcf4f315)
(br 98
(k 6 11 0x4849ecbd3104b4f9373726228cab9bc5c8e86fa294b28e621ee6493e5d9c42ed0e4f9ae839e851a1c8f8989b2ac55a8e6f3309ea2a8728e662ecaaa8e42fb)
(k 7 10 0x23c226aa6516e51a965a23c458a34d9f5cb3108f13ed79992daa91708d988d7a6ccd272672d72811a9f999331d08f439467d8ac044282eca9aba3df60e24050e8f0ca9b0fb22c459f51e16e5dcf50635cb7089558854dbdeb61464796f5f89d16670d)))
(br 125
(k 7 11 0x2bcbb15e6b8d7254c512a53d161b3314e558234a980d5c4de1654ab55e043d2eaa8d101a5c2c9b14e4194aa9518752944da55772d136539435584ac7d2d1015486762ccd7614e9bab44ccce9bb15015182352a9dc7c9e98b3313d4855a42cc551cdd5f15)
(br 100
(k 7 12 0xad5f8f75588f5d8819ee96a2aad406ba8b0ad5f96e434ad254c5518939ef2d24e8193d7bd7d564f44acb577171464f89f26ca90cec547849c9b56a1a26ea362a1c8b9ee45a3d560ad9ba2c15a6723d169b18a45aadae2ecab085808a3629844f92d395367d5bccc2549da5673938ad8183faacafa6ea1a2dee394a50f2955d955454e50594da5546a7)
(br 95
(k 7 10 0x2868b52c8aa5a404ad2644b5158598ac3a5abc4062a52caf7290d25655a9cc396c9c4b52786822e8693cb52a29c8b2deaa16f55405ca4ed271473762bdc0b7a5b9662454959e917628991329122eab03)
(k 7 10 0x99b94b7254728af28e2b0107f28c792866ba2e2a53453d55caad10a33946214af13ea3309038b8f761b1440cfe4595ed11ee518ef5d8872de6229ca5a4e52dee8f28e0220c5d9c452ca3aa9944cc8b479d4579165d91751a561a1bc2aaa79e576a72962c68685a2d5b2d)))))
(br 138
(br 105
(br 104
(k 7 10 0x4150e9b03391532af1de80a3c2ecd63cadc3590e23c50d4b39a64f31d2620fab79bc2c0fea5264935b8b91273757856a4c8923d5635c82a1d372f07d35d212893d27a832670128a9e9c60a0772de9731077398fa6bcf44190c3ea24988b7a595b52c859e8979f467aa97cf29f)
(br 128
(k 6 8 0x2a49b28c4ca671d05fab47d3983ea3d594147dafd128d1374ed32147377d8a9cdcb72b25fb5e66564a9ab3311f6416765d9f62e9f)
(br 92
(k 5 8 0x25ea1b5c559365191628cb7a9ccc112ab46c5c5f90e2a5aefb)
(br 98
(k 6 8 0x21cef0514fcdc35cc63b937a98d70ab33947374fccc5d9462aca34693710eab0e2bb4fc5c4d90e5f95e0e34326e674f89ba7d46fb)
(k 7 10 0x22e13247a1c5fadeb64bca32a68bafe6e20c9f2ed17778b71369f11e5bd2c23d525b8fb22d3ebf1373bd332f44cc452d1a979dea182fd14468f27d14650d35514f2a59b877a6e991219bbeeaa45c2665e1c50b5fd6c5b9434fa5e1f63ea7d465fcde624cc28d3efb266b71f627e669bb5c0d77d956790fb4ecf2a54fc5e7aad)))))
(br 125
(k 7 13 0x29c5f94e6ba349aa869f09f39839a3e5a13e539ccf2121aaa7ac542c5ca6266cd49aa5b433384faac47a9c4d53e4d54346a16bf45c3c3391e538a723d8655ca99126722ed72a64c4afcf62e8f29d1a089254ce21ea745d1f35011b21a2cdccec54faec21e1626b3745d3ea30c5254899a9861dc56cde162160cebb46ab48fa98c50468f3674166f4304ad4cb1cd5219b99c18a519ba8d3eaf)
(br 100
(k 7 10 0x14f0328c81a2c5191650d2b3d079538e597885a2ca75f8ab29c28d4f2d053d4ebea1a168b56cc4a6872aa6a3989539e85b8a9cdd76672aae54c8bb4c53d8bb14136a73f8432954626493a9d7611f5f50d163353d4c62f01)
(br 95
(br 69
(k 7 12 0xad28c46847cc501bdaa440e6e35c8eab4b99e8569e4a590f52d728d9893325a82a3e033526e1e54e448d74a8af4cc5389ba1e794b4e29f12d38c74439ae8b94e4cd179ba355a4a45655d8e9036ba1e7955573432aa35c5547981cde630b)
(k 7 12 0x3150122ead276a714e8588f14e6199d570f20aaa8ab085a7ca73ecc453ae45b9de85ab4f25542466ec50834693e235522254e55cc5cb032aa4c5553c94b21917216439685ba6e7d29c1f4a79898a80cecab72a8c3bd120ef235474b53889255012028f618c554c54c4c98e966b2ae66af))
(br 130
(k 7 11 0x2dcaf35c26d465bd549aa8a6b89b13eb7aab4413ea32bcbbb08a32065d946672beaac515eaa98a2bcd71364aaeda31f1865b946345564d5762dcab28c2dcd650d569f1a2bb3c8a318abb96935157430ae6193ed11ae51ae51612a5ccd4559061f5762dd3ed157cf4a18b750c47a873d998a19f429d4347d4e5a20c8d10ab908b4f986214a323cde4ccc355a966b01)
(br 135
(br 60
(k 6 10 0x15668932286ab1570b56d541175d15759a18569a247aac2ae8623e169f08f68abc9a88f938d1a1a9e97310ab47827cb2ab2ec8f9a83455e27d4e6ba2c5c92a68aae873d)
(k 7 10 0x3142650e42d2b5524e9ac044fa173109b96cf49e887256aa3144b50f1d0d745c2c4b4fe21d169f5686894e870a296cf49a93e255870147aac133550e5a5943accc4acc044593611e9f5587d164711b5773d4384bf02acc045d8bb4f8bb39cf52a4059a8d))
(k 7 10 0x18ae51125d9e45da062899c1e5724aa2c33868c0cfe4bc53a35760f29aa7d0b0be8d45ab4469032ee2e538af1e5a2b7062a7e66163314be9f8ba8c4a8af6294b4cd278085da9d6e26a8b1228e8ef97aed5a22c4fc5d472d)))))))
(br 82
(br 91
(k 6 9 0x1767925a4fc5cd10d75c87d29cb91a215e762bcc6834fc144b6023dc7f2ed4e2bda20fe5d9eea711957b463a85aac42d5a0c620ea64fab4b999a2e1572f42c9f15340d0f1d415a2d3)
(br 81
(k 6 9 0xde2b93f0508ba1d8ac9262999012b477ae430b163a4e456a1e16ab0b9439ee4c85ca6f5327e6627e2ed303b8ad4050f0b0836295269a7e5afb)
(br 71
(k 7 13 0x14f032bc45896a56170f14e578834f90f61c142748b4b4cd8792f19b0f25e4aa5b0b2a55efb21e7b8731fc8b53b246887f539de5552d80a620a7959cb0f22c68abcf7ad8334fea710112faec65ee8b15ed18e913254fb3461649c35e1e8b24eaf61aac2b72f44dae4bc1453e5f44dee1ef1d42d32314a9cf489cc66643d2d7d86322d031ee9f20a833bda2d3)
(br 86
(k 7 11 0x2553d13e9a92f4f576859e415f358788b25e62abc62a5ebb96bec9a9ca3be5a07f539e48b12f5d9172d3de3a85aac42d164d87f558f71372d1368b53b244bc7f11d4bd16ab24c9b6b93d44c24e6f2f5789b88b978fb9e9e447d3745bdd3ed3)
(br 76
(k 6 10 0x2ecc31e45d95e31422dae5395f3587bec628bb29cafbb8bb40441b44c561c148192721d7615c3de031d0ef5d9372f53b2444835b5da20fe43aed8ad3)
(k 7 11 0x9b29c21d9221da63dc999ef016b87b9de79539f44f94e23aab324d38987da6735053d55562ad931d978c911729cc39ac65ee13e61b5ca726e53bdc4d61e999ef0182a240f2a730e1e25f0f7d8fb1172f1aec31167bc75560fb439af3569853cbcc382ae481a1e1870f7d89f13e8b3de0a21cd71ee26c8382a7da6d1))))))
(br 68
(br 152
(br 114
(k 7 10 0x10f1a68f186558bb34d3e0c33891b0f5382ecfa53a3d0f4b186649a713206648af08b2ac87aea9c2aca73cb0e1e69cbc35d3e49c22e5f0f1df03538c3558af34c8b11622da69f0ce3992b57a342bd172f56857b0c4fa2c8195e69c4c2bd8645c051ebf)
(k 7 10 0x15d43c999162fc89ccd034e95e324d72668569d146497e99a06879335793369b142aac35f8d1216bf4bda61ae4ca2ed3818af15e790afa5aae14eafaecbc459f608fa5aaea1d755ebf87cd41d51e5b8539de8f2dc99a16bf26713a293317717117479335bc4c45da657afd8b2d))
(br 173
(br 142
(k 7 11 0x5543455e871e442bdc3c986226a781822d1e42aadef1910a7298a12f42a9e330f1168caaa5587bd556e429ca2667badcab12f33aed8ac914e3961e1ca3393ac55551981861aadee4051913355314ef5783deba42d5442c6516bf)
(br 130
(k 7 12 0x9b0bb37a9c5da641f51e485332672b5b890a6e99d15768d0bb869452e66a0bb6299c4d976b71a6fb17669a670d90853a2f038c84d51e8b2ee569f26e4ddee3dc29d766723e66c30ab7b9a627d1621c8f29cb75d8aec855123269ce4fa488c54cd732f)
(k 7 10 0xa8a42c513a3ed0b551a67d864c5cc393a67451038c862abd7e22d33699273dc62afc2ec9f68b4cfb0c37bc668a464bf266fb0d7689217db4d73350792357e4dda611655a570f2fcd3aa8c94d461d541769930e6f456292f43cd31ae4bcc347afe02e5)))
(br 123
(k 6 10 0x11911e13f3330cd627e764d44d65aa911f1945afc4f93b5b94e27d16c906b5b91a3149aa2c4366668a6d3ed31554658608562cce3aab)
(k 7 10 0xbb9692d4d5a625afb579d442d1793886d2cc999a5ac523e4b602e521e9391a8c9922bcbb96a54254b962992878d38f89ad55f6274d3266fb86c842a5a64595e11685cb52a2aa99c0c99b4c5553a42cce42c87c65171d4281d48d86a334510ab99a8731f6674b481a7424c8f568fb4fb4c3ee8a47abd8a15ec315e45922ad1ae47c05cabf))))
(br 47
(br 114
(k 7 9 0xa343cd313e5b946bf17e21c69aecbf4f8791762de96c9116bf5390311d5bd2c9db4d467d1465d8ab2345fa7e6617e51a7e2e61b149792758822cf2a725e58aae1e11a4fc0c359cc53a2ea313e1e66a5493346a2d7e0b11e53f330b155c5da6ad)
(br 150
(k 6 9 0x1a64796e42cb151994ef266938b142ebe22cbb11a4fa16a3a39de44c2a557338bd144f98677846aae2ec5)
(br 105
(k 6 9 0x10325e93a663248bab4d732d1409f299af3309f99d161a850d74dd5a8b95711f43878a5b464f3513e27e2e234b48ab8ba7e66c5)
(k 7 10 0x86afc46bec7dd145fb142fe8a324ab0a786afd3b2711a29d3a27ca73c8d1464c5558a710b1d13ac564955135518a327d0a7928a2666aaa89945d8a9d2325148585853d2d579aa2d7f0308f1ae53a16062758a13e39a344f94e7911e296adb488dab8ca2347942a2c10b2f538995f87da96a747a766b0f))))
(k 7 12 0x43c51d4b81b4c23cb71a2d3a5820cb94394f03878d320cb944ca723c53ade5b5505cc5da634e4e5751921629ca5aaefb97a1c569727915a5c8a1a566753ac61f3510f4ce7a4ccd31debb22e87176698e71396b145396e6295a162ad9692f2aab1878ab29d922c44fccda6e5)))))))
(br 91
(br 156
(br 104
(k 7 11 0x40cbb14aaf09e33a32464fe224915d9151198aa448aa243baaa9e9f280a955eab0ab2649ea94fe22a5d8188a9747c90d448810a2992262a22715529ad5e065136857cc35eee71127c8f90ab27e8a21d21aaa261a0993589943d54264a52e89317699359444993e1ae41a054b198ab4c8e926224851f5360fa9b09b57a264229434c4f926af3ec54bab5)
(br 90
(br 128
(k 6 10 0xbf18475a0490a0a34d7e891f2759540a34293759388bf4c9211d6bf44cc411eaf8994608323d02591ce8982a944793e49828c853634c9327cba13ed314a4faec578bb9fa6c97bae0a26d467d)
(k 7 10 0x474bf0c27d7c826e6e2bcd38997e8909f28c51a6cfa718acc44f5659889b28cfa1367d82847926519f482946a540c6434d1214ea311369afe6217eeb0af89a0a3ad7e89408eb0ab4490b16c4faecab479153acaf8ab8ea25364f041a5a57a6e2a75a8ce30d))
(br 83
(br 130
(k 6 10 0x1467d9f840c7426cda7d295ef1910a0cef71fca33ad0235c7d3ae42b907d475ee5d85588538c75d70d0a548dee2249f9f44f9cea55d9d701)
(k 7 12 0x4850325abb28c8c91543486cb519978464eb8ba067f2320c31796aed0e2aaf940519435eeab041c66065d90d1f40e33f8684c4aa513ec554614a9ac04399f30d7bb9c0894e9ef458687f13144aec15662a38a9cac9256224f945447662e58184351273246857b88e9ca850fb153e5460e5429cc42a8dd6bf))
(br 139
(k 7 10 0x4ad3f0511e3e91d20a9d20a9f448429cc6b3ad5ac91198187306b4fc8cf97b8969ca9f475153e546bf11252844a2a52a0cd20e23ec548aa0a894f8832b4449f2991124390541a949f5d90d26290ab4b975b4c8aa3220e023ac71484388c3311125c95a4161a918e8911ca5290a32c0486a5a8910a48ab5f2ab)
(br 76
(k 7 11 0x2622250a1acf728ccb0d0bb056cf4a2af358711f547150ad8a844d5444c8ce545602d320228cf72aaeb868eb0faa315a3eb4e2abf098ab62a22438a7f1586b24484eb868eb24220e2a91a7c1ac7d8ab9e0305)
(k 7 12 0x20c96a7e518aa42518a37bb9c1cb4b8a9ee25a82a7dd6bf21a829cac92a67ca3e2949f90b4fc54f941851cfc9f2963ad30d32aa0cea35f9a6b909b4292241ab62a12127cd6b98285f9ce69c541cea527cd7058081deaf28c540a2eb4f828c5546bf11e519310a315436a628cee22a869453ed321ac90a53ad215ca1a39c699069f80c14fb33))))))
(br 166
(br 128
(br 138
(k 7 14 0x276999adce34556af01ad32538af4fcfb234688d29c48b45560d6991367d738a70ce2aa6592bb0d6264a7439561369964bac649561367d73a8c29c154d69975afc8b9a2235324ecd106b91a643595251ccc8645cd111a999a89934421d77170994397e51ccd0ad3)
(k 7 12 0x474e51358b88514a2468d0fac942cfe3a4d632f726a2473517e69a161a0b65d956a50bb27eab0fad32feaa2e51a3ac8964a163b331a2aa864c8d1925e9f8e72fcab43667554284c51b235548b9a3199a8262ad46c8dcb2105194a9b3e94f2d))
(br 134
(br 90
(k 6 9 0x8e8d32adae27d760bb91c75367111d3887d22a475d67111d75a054ea3069a0e621af5134ca2274d314eeb40afc26c81136d12f875a054e2ac9b3ace2f7)
(br 104
(k 6 9 0x2ec7b8af41c644552257aac5693239922818aac555e1fc22656732444d94e857bb9c244893a8ab2b49f8a87ba7d0ad3)
(k 7 11 0xeb4fc64bdca2a2a90b4c5495e20d76544f75f828d1515215a664ccc579d65d8aa97721358145766b28c62bddce28c51bacf75f93124e81976c505590c5592990eb2ec874697e3de32455922aceb2eda717232455922ec759768d464c9438e722ac9518216575106775a057e10a40afce7325eea7)))
(br 138
(k 7 13 0x31519099aaa7a28c519d6bfa4a32910af438ad31428e5b1729d564f4a3738ad07d438e551ae5a639d2d39456b4c2e5ca81146819d6915f96a176a78cd842d696aa823646aaab4699f446ae67a1067d0faa78cc845788c9fcbb2aa24632af5587f1364899c20c7d9ea32af73890cfcaf5a92f4845acf435d4a1065d4fc65a6d1)
(k 6 9 0x4c42fc4cb25d6c513253a2e26517629732118a689171378bb966208f2ee2f31968ad2aa73992c59081467d5acc473992ad10a1ce711ce614684f9367d18592c53463af9))))
(br 151
(br 104
(br 105
(k 6 7 0x15a4f97c890d61230355890a2577051ae5d93e8ebe44383eaed322b471478ad498449613eaed3f15)
(k 7 11 0x4642bcb62bcd6215034dc1410a8aa647ba94fe57843522f724e2b62aaf4db9c57880912af086a1602f74dad48ea0286a3221aad20b1d09b23c718ead48a95182a46060e31d405210b580c9c1c5225855580c555eab09f136672a2879189926e9f29c44a468d8288f0fa9f04297c5b9f83ec8c3e90b0533a6d6a10e8d11556a4480a3d56bb))
(br 90
(br 128
(k 7 10 0x939cca32661f5262fd465b0891ee8f5288957aac4551d828735fbac2154e1fd120719faad1ebb11a3a8fa44851cfc2099c90bdd0a1ee4693328c8c5d9ee891311f63aeb0fa9f95957c54e22bca324642bdd329b)
(k 7 11 0x4c91d728c935c69aec1c63a0b6779cf3f34d767d8acc410a891f6420fb15409211ae3e9373f136649ae0da7d5dc54e31903e97c89b08a30bb8a913613887d0bb4ca2444a9c5d8bb35e2a176a726e46719088910328cbb209a6851ae5d912990b635caf558af40d3623c9f2649b5d864a3a9b519c6630d))
(br 76
(br 130
(k 6 10 0x8990c34456c23dceb27ebb22703a887f28c0e64d9473764bac17e3a4dcfabb90b145d94a3dd339185b26c73a46bb9f83ec84bf759615562b01)
(br 105
(k 5 7 0xeb2ece51762ecc9448235559bc842366e89cc55b15)
(br 100
(k 6 8 0xf73ac5d82da15d75527e177234c68a176a5cc4399772362c3448e3ae521a4364226f0b07740d8a792973f98891d65554fe0315)
(k 7 11 0x3e4988f73acbb629cb1d243150bb38a6224f1d2ee430d09b2ed0e0bb99cd4e51771535c0445501759013ac62be4435221f4714fa031551afc176650ca450d63dd361e4c55dc8c2ed8a631ee5289b2eeab018e92124e4fe43551365db1490a62122f77cd161a13691136ad0d627ea34dc043e95528877a026b468c53caee2ae7))))
(br 83
(k 7 11 0x1f3030f973bdc52cc972905455720a595bde321ae649c61a10af722b3b8096c8191940480b9dee1cf01102c951a6c868b94c50d3392b40442c650d7b9194750d23a8ca0286bdc90a2a4c63a4761b033faac2250a4d515113050b72346872cc4f910d4053138c548a9054566e8921a8a85d82c8d921cc3c9fdce12d34a3c81a1d56bb)
(k 7 12 0x19d7f151ce434e564aec0a31cd3ebf8a862a032182bac758a9649cef722a90898c544fc84da8eb4c10b055c8b9314ad48856c56c22b4b99088d1124d82ae3a5942d54475574335e0222b1343469be439cd38a8a2be61b610324bf629c4858ea0b5105d97e1b2109b2ee46215921acbb73c04fb33)))))
(br 128
(k 7 11 0x1fc8a8a573abceb1f2234998a9d6d322a7588bc9d333ad563ad92224f93ac3e9a23ad331569a1c8e9a6968ab39d4a24e9b7c91d758b534cab8aa8c4fd239685594b1d9984fa5b2309b389320ab53d7455ccd0b1d7584dabc23a7157aac5a91a55bac13e853e871264858eb4e2b0509946a1a2473d4d62e13695c1452cd632f7)
(br 104
(k 7 10 0x206ab3c96a0d74b69c7452da60d37c9c4a793a06039cadce69be5ef0d0fe244f25784fd2d6a0989e63a6b1f33d69c54699124754a16c9b2469f0b627e4652cadee14e4dc748ea248ea960615e69a7c559a694c762b05)
(br 152
(br 138
(k 6 9 0x8b96ad311a2e47d6992d0ae1f53e7907129d5a1ac94bacfa8d5fb941d65d696794b57e11a710f2ad2967d265a61c56b1d16a27f4b1031fd8a9fcdc44b4d322ac9b28d4ec9)
(k 7 10 0x1330a31e4fa538a35ad2c5ac0c5f91a40c69957333acf21f59285042b962e147331334b0b5a5c0c518c92acd3156a39985ad2e06858ebe4758a32fc9929e0612b75a9e9e8b8476964ad1d51ad429d46c90858eb4c6494b8eafe670d))
(br 168
(k 6 10 0x2465c817e3ca6696c57cc7519091a3a81a65176291713e8e94f038cc1420a893ae3a39cd32d4558c529dce3ad6b2b14b0ab99c151234df2414b575c74e21141c60a429f45adce5fa65230d)
(k 7 11 0x5263b0511275c343dd4f191722e4d78a844b261a26eb50ce6b992a78c84fc8d17039b251216a9f4add70d14e5a92b1730382c6434c75afd3e40cd36b8d32fdcb150ab2fcd38a9454acc986be4e36122a8e886ccd193e499a33613e84b2c25b27a8ca1a4545cc16c2ab8b85fc5426ec9146bf8aa0ac50eb829927387c9d6a35fc353291))))))))
(br 86
(br 161
(br 128
(k 7 11 0x4d4459472d26a42e5aaf1154592a48dee51875c3c4390d4b52b23045a1e46071aca55f71557a347b8294ca6b5791d51b9c9688b5284d9fca59f6a3136a5a2e2ac911751873a555e4551d4791722f152468aa2e952468bbdd3ed30a721dd623da634c2950ea726a8ab44fe4549511a9690a2362a8745843a2c938878abec9388f9fc5d46ab)
(br 124
(k 7 13 0x1f6731f68b1ce64a6c93a2a648a3738998a996a4f0d0f3157da9c3f9375188aa1c4b51543a8df6162671fd4e10e14e8540d2d394f3311ae911554b4ce4b4e2b14588719c439153c9fc4de3a1ae798aa2da2ab262117439ccab24d2245453cc47da45463dd0339458cb44dcf248c5516bf)
(br 138
(br 104
(k 5 8 0x8b3ec43819d0f553f8951451613e8ed24f2ab12a1ae98a7cf2d3)
(br 152
(br 100
(k 5 7 0xa334c990bf1e45f9ae512f8472fc55a1c5fb5ce28b09b3f8871e48d518a99c516a7)
(k 7 10 0x6353a2c1c46353bec26c8b438d77da3435cc221ca37d9370f2d7075a352d38a1d1621c349d67953aac2f89f35ce21332f1f60fa5f14d3ea39bb4c9488742cf21e4994cc3cc5e6e4b4af25a46a2c46ca415d4635c7d4f93221cd7459e4e24a44f90e7913728a524dc8eb5c873ca2d7213728a2d291165591d759e54ebf))
(k 6 9 0x519172d34c4a65abf2527288b6ba348b8d74594e4cab213e4f949e4578919f6af468fb11d42c8d4390b235ae8b558993ec4a51a8b1168b93345e9aac823557330f245c5cfb94d857e91)))
(k 7 10 0x4588ba2d7e45da6324e703ca2d0b0f4b54e3eca7085538a745e930f1f668c9e462acaf28a34a9c7d956254ef5fa448b8d3ad94f314494f07ba7da62ac48962875fcccfb34428c730e28b1e5621f655cfc1f685389e66268a9dd70d))))
(br 151
(br 128
(k 7 12 0x2bc4d8f7459355da9c22d4e1d644a1d770f26a15e51a6c1948aa366a8b5384d65b1d06b968ef2886b46c540df1577843a9e6b0d5db9c46a1624f0d23e6619c93ac63de967f11a8b0d218e4e77aed4e22a7f2ec8b68aac399461ad0b579d629e21ca739e673521a96c2d16bf0efba8ef49e3a08b53a965a8ab242be4e0af46c2dca21b2742e5a49c579170f091a14919567e728eb57a34919d652cb66afb)
(br 124
(k 7 12 0x485273bc5f9f412d4350e6baac4de2abf85a2c49d762bc86a3a8aaedce2bc8b5fa6440e3a554e5908b17785dc8c86aae4ea72429692786bec15e5db161a24eab0c581a4ee78e89e9e44593655b9e2ad1)
(br 138
(br 104
(k 5 8 0xbb11622caf14536e71760ce9fd54fe4592724e8598b313caac1ac1ea56aa23c9f1374fcc4f2d3)
(k 7 12 0x4597622da65f9572d1768597e2648b699e44366645a3439dde948bb2ac858ab77afee21273bd76e72ac859de45afec2911ae1f4d7555a617699628c908b6bb4e3e2650b49c4cdaed310f5d956a786c84859ce698e71ce9b9e487a969ba345f88e8db5b52dae1c5ced30f2469930b4590b2ec42d0e8d3245db9c57916bf2265c431d4c27cbf46cd66ed34c8e72fcab1165da6e878aba5a3455c9d4f31))
(k 7 11 0x758629a68910eebaa8d398beca787115eb97dc2c45927648c51a3358793549dce18a89b45a614e7f14e732168b1312c4d19a93f93aec9989f68b4c34cbf3bcce1769b738bb09f99b4dae1ccbb22d4e51918559a67dd14116bf34cab999f6911765582568aaf7d8bf2acaf8594515e956985da64fb62c84a79f653cc5130d))))
(br 100
(k 6 9 0x262511c422cd398c34a4a1623cd76981c53e8b29c5594e5f9475f0bf28d170b1364f8891a4994787151b4e6315)
(br 105
(k 7 9 0x117246759947593244d5444c4fc5dca0958790b39e268b96c041467142d0a47d214b44fccc4fc5d123dc5793f330f74fb441a5464c4b13453f1775c343391e23d7e1163eccc9ba7623c8b99b9c80c5d462646b9ce61346aa35c45b9ca993e98c5e5b15)
(br 95
(k 6 9 0x10b0d1df1516280b9486a6a262a93be2a4850172944869ca918588c70d21b01758e57c9944364e1d70d77857a6486a2a8b85d54778731f2a38b8712a4a3539012c47c9aea942d172d)
(k 7 12 0x12d11f150879aa4f0d162a726268a023461aaf1ca2c4d140421dd70d246e53288092268a1c80bdca3038c75f2b1b48f914e689de34617151630daa88e9f2a32445d9473108f93ac443834a3cfea723a588b185a2e5aab1313463a07f2ad1644d4f2d808892aaf98681c5165144c0ced1aa8a796a1c246aa0c238a9e5a15277ccc4c50647916a728a8e2ae7))))))
(br 81
(br 156
(br 124
(k 7 10 0x12d1cabf25ad311d5890b474c2b50524e31796a543292a738c922ae75384ab244ab4e2e08b4795f4a94e710714788f554fa2aa914ab4e661ce9b29c7d14e3e9842c8fab15ac348b8aaa65175f9157382547d8acccb4c5da61524cc34434c29514a590af309f56b01)
(br 117
(k 7 12 0x16b1d2e43bd5e5f9a62fca19deb53249ba2ed34a91714ebf34d73151439ba2e9093729c3ec85175cc141fd4e4d8a745d0655838936af29610a71204de8e820ebea59c562a75a81dd275aa2e956984faa4ef1275ab4c93c2d7f0d14e5a97e938d326a69c164229c34cb5a9cdd2f8a8bf2d61701)
(br 138
(br 128
(k 7 10 0x10a591f632830ce0e2575389f1372f57ad4a59528c9debf16a998a1c162eab10e1a47d54e6e4ecab8bb4c34d322bc4ca6ca55a86916b592968f4c4156c69f95e595389fc6497bbc89851a5a76d33e9353bcbbb4e66e7)
(br 92
(k 5 8 0x9aa32830a9998514152d8baac50cef33855cde662054e2c696aae2ebf07d43855cde662ae2ed3)
(br 74
(k 5 10 0x5727d76b5216bf2ac8bb4c3ba2e3254e52a042bca78c91769c84338ef998c93be2e91)
(k 7 10 0x16a53a049117e478852045d9168f4c54e2d4649562ad6b5745c4c8af15e8f5ab9c1bc695a857e7e97cc5924ed3f73a9e1a7122e4bd4e42d7e1451769853cb4b524269945ce21652ddf2d27e858af77944096e777a16bf0bf20cc21dc4fb9ca2d313f2bcd330837a9c52dde858539a6bee738ad66213b4fd0627e83288e740a9e327d))))
(k 6 10 0xc907da6b4e8a11d3887158a3c8eafc2b8611c63a15238d2d62a75ac341f5a61a517808699f63ae517223a8bae5198281570b5aa0a73c4c42c5740c648c89f82c5e02a5))))
(br 138
(br 128
(k 7 11 0xe777d3c558aac9d7e3bdcf33077137531764dcfc8b6488b5f953464a58bb26e7eef73a9c06f3ebbd76559d60a739cfabb2ac73a6e7e1f44094b610ab66a3a719687d14e714584593f4d956759c55eb5)
(k 7 11 0xa79c4528fb19093afc77b9e1a8ca445f9a65d89bb4c858875597ceb04373a32bb172e5389431375fb1449d7e73c351948d848f85cd542fcd34ccdd8a10b5f90b49d92699ce9529e1a0814a8e2b529e33210ce3bdca7389f698d339c729927123a5f9a6b94588e9f439e3a715a8698af19c9ba7d7e7d0675f89f69b15321ce9b52ce50e2c90c9464e79faed4f31))
(br 124
(k 7 11 0xb516a7d9a6e513e5aa542d65a1573329c26d0a4cad63b0123a475a634e66485f6c50939bcbf39d4e3bc475de9b29c7794f3125b015a81c5925d8712552229d6a62a03277d8c924e62aacfb1622149548b4e670d)
(k 7 10 0x2fcfb296b514b5f96a7dcd527080beeae4654e29e06176b53ee4f0d23a90b945c8b93160a8c87dcd499a5b131021374d1cf3f49df7191565c8e74dc7602a513162a421f61f4fb5c8993ed8b218280de7d829f72116a24eb55fc7602eb))))
(br 128
(br 95
(k 6 9 0x42c5b0770ce6b4fbac42c86c9eaa42d1d5aa0a48c498d6893ae6a1ad358aabc246989d70f9a82d61f35858b521e75cd475c15522d426a362a8b)
(br 93
(k 7 12 0x24f0d0879a92727f358699432aaa24f558e84dd54ef8ab9c4d4d7919ce1123edd62264735394268fa44c550e4d4919cf154aa34ba8a58ea2ac910f454ba455354aad427f214d9534fc21ca735e7b234743486f234fa2363b21a88eb10e539af23454479ae14f237d9a46ba966b05)
(br 87
(k 7 10 0x12710b90a7a9aa1a651558ab9c1f6112fb9ab951543827d36459d7154aa34112614e4a99f83ecd252cd4459362a5f7519188d07a951f69b759358ac1442c85cd4823dd1e20a3ac899aa2a414d8759438ad652ab5)
(k 7 11 0x13f246f723a8291d16b059f85499c8b878b57ba6c10575a1e1d7057ba2a9f4692722c459ee9b7386ba2c7f0fe3ad3e950fb93845cc51587a3c4590d7ba6d6ac304db24fb93935414e513f2a93a72a565b0b64c4e6fb20a1fe7e33a6e1e32491c142c33f82a6deea7))))
(br 134
(br 124
(k 5 6 0x2bcbb176b51275784dc9d76e7029cc6bb93becbf)
(br 68
(k 6 11 0x3246697eb520a6496a4142ee8ac90bb66ad4e36134427ebb828af2ecd75a84d9f626d6a673249f88d57aee4e1fcbb6285f9aeb513eaf85c843f9763251629c45afd3a43d454555e22677afd6b31)
(k 7 10 0x12740c6296a514b5315ce16a9b4d431c9df6bb0c32ec58a6cbf5a8bf1f6a714ec3176d19a98b0f1764d4c52c61e1365794ebb93853cd4c51925dc9e621ccbb42c8799214f3f5dc9e43230e72fd222d4bf4f8a722c4392a9b878a764821cd129cf30f24eb50a793b2477b9d7715)))
(br 130
(k 7 13 0xbba885dd454a8a93f07da7cc91a6d72ee8b230d617669c85f6eb0bba89a6a5a4a54759861a6a94d82a473a887390c8c90c553e5248ad84479233ad0e4fd4423e9b9f6289f53f215db1427d1643cf708b91a2a9f6185b0ce3fa6d4e4fd23246cd4555e35caf2468aa7da61518e8fb34c7dcfe42891a715135314d3439ae53c8d76d1)
(k 7 12 0x5d8fb34cbb90b141a6c57285f9a65acc45d8af73832d54a569b4427da65f976c58ebe42eec21d6bf1374fb4cb0834d3f3790aed8a19c9f32477aec5fa2c5a91aaf155879924dd3e39c6721d76d32163c8ef7387599caf5f9373bc439debb26e9f699f43ad7e324e75d8c90fe4790ebb26e9f69b166210b4fcc45395ee71550eba999d5e4dd760f3374fb4da315)))))))))))))
(br 115
(br 82
(br 128
(br 142
(br 123
(br 91
(k 7 10 0x3d9573325e91923968852248f9988f2ce4f3505f4ec2f8d7332764dc8d0a1ecb326c6b7883d9365f53e4f3f08f99847c9d3b14e26cbf3f9285ac949d88f55d565f031199faa225e4796e061fc53cb68f938650cb2f08f93d3ce72b)
(k 7 11 0x1e697acc23e4a25b4d215e624e99a3d831914624aad358a33e9272a22aec61e35149eb629c1956a53aae972f478a0d2d27749fc1fe4e8194649d1e40c5a90392a8c9fa646396653ab65e49c93cd53f7983f853d550a51cfdd29b07f558e95392727ca75994f11f419a8af2aca70a79793e57acc194e693a3e56fd))
(br 81
(br 147
(k 7 11 0x7f23c688fa5991f3d0fa47a6629e8fa5d642ccc24cbf44f67e6095e4ec940fa5aa3e7a1a4650ca99184b51827dacd0c324991f67e1f62e1f465688b49ac37a6c8f25a7da784d984991827d3984ca6c929828f5acbc0ca99a48a7a647d9fa2ee9)
(k 7 11 0x44d0b216a5bf444ede25f3529efd26e97bbec6a5c54a5a261166116a106efa7aec68d2e0e296d12d65f2d18242d5a41c3f8fb0ba587d5d925194852174b7e89d93bbd9de7ec1d178acfc7e9135b9df330997ea5e4589f3bc8f31c5991e4dcbd3a1fa85a3d823bc3793e3fced4f0de3fa6e7f03))
(br 116
(k 6 8 0x4d4fd1162ec4d92353a2de33f1765bccc256b74e98213f4cadcc33f93f5d8b34fc4487d47cad5f27)
(br 67
(k 7 12 0x4e95f2713b0392a3c81826e970383a1499877cf6062bc26d8e5d95f2f93a643be2a31cbb96a6625e6d1548b81826c6b639769695f2f25b4393ab44cd0b49e6a49d3377847ced332d32f2b32781bf4a59762168f638fd99885d3d2f18e55a3e060fb2f50c55a3e4ec1)
(br 130
(k 4 7 0x1e683cfd330f39f93f15e9fade2a99a6525)
(br 137
(k 4 6 0x14f96a5ec716f330a8a6ca8ade5f03)
(k 7 12 0x2969fbcca5c1c778af2ed6f3311e4fcc10732d4fe63a75e60ff3f2bcc1132429829da1c9c22c63a751e50d5a2760e60c0c5d8af1e61faaf26e468b0b71329b5aaee7e13256aecaf132c315a2ee0e9b12b1dd7663bf6960af9abf4ef2de660febb2ac55a6e062ec578bb2bd122648515536450ad265365596e3e52d4795e5b17657acc31caf2ce962d3254d8852dcc155a764f2f)))))))
(br 138
(br 96
(k 6 11 0x44d270af2dd130b71fe76a368a0c1650ea70a39da4e534b0a9b2f1df550c742cf4b212fa69926b1dea326a3c64ab4359465d94d8c8a32edde44ca35b9f43be5a8c99295)
(br 87
(k 7 9 0x2329ace477c94fd06b7792506f4abcc9fcbe4e990e641506478bb3e840a3c7d24e26737534c28935adc938939bc939b50e22e2650489adc7dbf47ea5f2735ab49a8a4a7f194d4998959fbf6764d6261fb351572f0e69fcee4ea3)
(br 69
(k 6 9 0x1ec3fa647e9353f6b28f079aa69b978f32b66a1e2ad7ecc42a482a5f1983854ccde67eb5c35c26a3c619467d54a6a29c9ca3c853cc97a8e3313)
(br 150
(k 7 10 0x1fc77aec9ea4a3e8c72ec7f4a8891f449d761f4d73fa54baf30e614b92c9cfe44d2712f54e4f2563a3c44c93c95121fcbb226c73eadc49c9b639275d863c4c688fb273fab41192de7f073ee76344951f4ad898951f4ad4964ea3)
(k 7 12 0x26a97a9cb722697a3c599864d89b839fb0f09a4a9cc2554e1756e255867f06bcbe0a41c992b50e3bc7f4aaec1672f0b397c9cde3f859c9dde49d1ea318e1324d9b4851557649cfe0febb2ac7b1ae2ee4e6b0fe638995da6e5e1fcd7828bb0649edae7f4a8ef107350834f8fd378ff3b1a23255a5987720cb2505193e92f2ac9d473f)))))
(br 146
(br 147
(k 6 12 0x4ed4107f2eca39693a608fb9fcbc4ae82f714b4389d2bdd208fa5a1e6a2ecab25a4ea6c60cd4275570397c3c478c71ce5e518a323dee2eca37780d73d4eb0c3590e7baacbb28cff170af9a9d30b)
(br 107
(k 7 11 0x99a2c2dc919fe7eaf047a2cb32be1654c57917357e87b135a5a2cfe1329f9fc8b27e21d16854dc3c16f3f83a2e26c4d8fe4bdfb530ff171833587aec5d9363048b13a45a6c4c9fd0e18245bf52a26c7f0f64fc5c6093a45c2dd303)
(br 152
(k 6 9 0x43d0332bf49a8a647855bbd358795340e0f4b15127f078188727e81bf481a6e1f2f096d2dde7ea2e40c819df4b85a8c50455a1717878ab1417e9370f11660c2e06e9)
(k 7 11 0x18247c3c87a6c43ea6fd081a14a331d363dd6e3a45da6d874f133304a9cb441d6e41dfb3f518c12462f6ef16e3fcfe0f2d5d877adc4fcfe11f4b779055bcb43a6569fbf55e28ce904f77874a9cfe23d365184da8ce95ba74344b547976564ef5396ec1819ef3b))))
(br 150
(br 137
(k 7 9 0x14691bcc4be46b741c28cc75b9311ae3ed85e622ca38397431caf7992f49d07478f72ce95abcc75b88b05947ad47d07db3b4547390fa14b31e827f2dece50662ad068c9cb7b884191e472dc23d865395a1a5a24a9fe6ac1)
(k 6 10 0xbb0a5abddf3b1de1df0743cc42ee5e25e9eabc9e93f97aec25e83ce5a27da8e77190bb3ddfa6089b02edb65efd13545a1653d76c16ba630f1823046095b2f878f713f7dcbe3327))
(br 126
(k 6 9 0x26afb011375a0ba66214b4bcde255873593c3c938788cb7598828695a78a0a1e630f9ac8c5054d1762be7630cfb93d965e505ef19)
(br 130
(k 6 10 0x9b2dd2b9c883cbe1e28cc72bce923c4e98e57ade671315244e6a8390f749351d247aa50b9cc5c3cd0744d0a7b82a93a57cec22d1e57c4e7319)
(br 137
(k 7 11 0x852a454d4460c0d2708f1ec8badccc164c95550a54a9626e4ef310a5488fa58a72d6062d457b0e4e0ab4795ea92de66e918255443916e91be9e2b52308b99d6e5e1064590ec18790f21e7f28cc72746394ef718e28d6a31d86465175b0ca194a229cc315593a1eb52cb051e15a610c347c9c47a8d5f39)
(k 7 12 0x8f2bde62d5d32726226668cbe4e4c4d71865da722ee5f2760c3c214ab938b323e721fc6397649d465522c93bdd5a4cc9793f4a9472724ef779823d467b9a43dd4e47ad44794e51976c960933152276a714ed73fc0c61bdc599472774c5c609334fd46183339e8c14bdaf19))))))))
(br 120
(br 116
(br 142
(k 7 13 0x26c8fadc2eca32645da7e8b8f851e568329e36fd08f3f850d6650c4c9175b4dcfc1fd57172f92727f194193f3f44d89b3bd0ca388526e8626e7f1953c3c458d10be41a2d565b88f20d4626423c95a7e834088334b443ceba7d57c2c459865796e26cb73b8af45d47131ee29cb74e9461eea730cfeb9)
(k 7 12 0x458af6888b13f1729e073512787a3e1165dc7d1b43c14e692661f4d0ad22e164ae362648b0de8329e1f419890b14e16d871b9a88b106c329e32fd04ed073943e2e16d3710621d764dd3f3b8d84fd2b4d5773b177458f91f2bc57c3c5b8619fc8b2bd8a85ce62705))
(br 140
(k 7 13 0xa709799a7babda2539868f236173171139cb4616475eea30f75389f475034bd133dda2b71314ed461773b978b0a732d8983490b4d66c1c8b9a28392a4551d41e5e1f45d4e51521f1d899331454e63b137bbcc5c92a2559a14e479949511617cb961b165efd)
(br 152
(br 126
(k 6 12 0x439466f0be107aca5f530af41a8d16791164bcbe6105f20cf224ea9cdc8343a64a70298c23cd650e0f2489528b30e5ec511d5195929d0eb9)
(br 86
(k 6 9 0x1270d31fd470710e45cb951c2c578fe1a365506171322626e1e1e54325e28e869b2dc89b4e062731314f8187f8ba8e171d24e1165d9475f22e97b4e0e27c87057a2c3ca7d06a31073f90757c4e1715)
(k 7 14 0x89c1c20cef838ef85a26a3077a9d0a2269b42de60f33ca36774c8ef1df031398990677c2d471d2363be0e7991d428bb216f34cc545b89f519154d50a10b1311b41d060ef20e370b41d3e42d1379a8cd21670715659bcc859a677a3c478af419de69a8c51a26b74884192f87c543f91640c3fc2cef51c7532d12264bd134792f44de64bd135bb1427d461fc4fa8e0e1a68d8f28522e81a8e3ab9)))
(br 104
(br 142
(k 6 8 0x12b13629cfe43d2747bcc24626b70a7668732367f22cee3364e9907f22c85abd0e2727f2be26ad1052369cc2e6e3e50b2e4ef8f9394bd1f139699f626a3)
(k 7 10 0x8384ed4fa1a465e11e8327c2ea444d92241a663613e4193742c6c8d8a322c7f172858fbce6b0521642d13519135b88f226b71a677a8c34cde831465788dcecfe9f8388fc1493c2c51c1c8f8b762c4de642c0deaf9dc1c34cb78385ba458a8f8af3ec4d5b2d09124ead43e5e13f375252744e36514a0c4c578b751cee0f15))
(br 92
(k 7 10 0x10f47c30e3643d1ba4cd4106c38d85550b338f90f27c4fa8cb7a089f21c831467d11baaa16730520e20d6e41c3ea3e8323e47e0e9f518c714e47e2e7f21683a8d5b2d0795687f1e56e236874148d9e6f74286f216779f5462dc998faa307d518a73fab497a3621f2f3cd1bac8fa27f05a1a16ab1d)
(br 98
(k 7 12 0x4e5e648d175693b49d138583bd175d95f3b30c57c4e0f2d2824ce362ec8f8b9072923d91f1b618f303fb0cc72bde64796f3989c146188f22647de561838a49274aa2649d1e4902be8a95b0879256925d799335b8439e49da4f2f2b2a088da2e931356c548796152527999164ac82d2586fd)
(k 7 12 0x1770520a8a8d347c6c1fcba8a87f26cd396c1c938939fc9b9690b9abcc2873b8d85991f3b8a933938d322e3efd1498fa4e1170722f3b22f271223e8859a67d18f1f5264616e5791f4983c4e5a20e85ced2713b4cd4faca83132169593793a2761047dfa6f06f4a8fe619d8791864e1a66f2168b1228f47e27498a897a868721681a8cf725e79c4e3aad)))))))
(br 130
(br 104
(br 116
(k 7 10 0xf320d8a8b23aaf14e5195e136225867f6b88b1fd3e0fec326a5389f29cfed7428c327c4dd0b4193eaf39c6c4d89ba084950a9b09b92a567f6b8af09e7f16642d5e738ec3c1fd1341a1e26c852164da2c8c96e4d9fdaf03)
(br 146
(k 7 11 0xf740c5b95f2b2866290b0f21e5b8a19fd86f314e5796e5191b47c745b9034791b42b5c4d9035b8799fe8626cb78f89915eb762826d17036bcdc81869c0e3a26c4790ad387855936699170f137036ba1c16e47b5da627d1d15e4fb5e3608547b5e1e23d41546070b1465792b35da62dcd39994f7b8af1164f1cc858792b43c459471d35e06b3)
(br 76
(k 6 9 0x22e6b91387cbc1dd221f67341857b35af1b0fe1fd0f3990a46dae2dc7b9fc8d9cde73d01be931b4194987c54334fe398731378d9fc97a2cee20639c6cf39e8f320d471d)
(br 66
(k 6 9 0xd325689a6f1b2863dd6e69cf43cc799af2f06b96d4e1fc5941c6e7b511079f9073ccb799a064bd07698a71745c87f23d06539cc3fa6e53a7e3617779d15ef19)
(k 7 11 0x8f0fa4fa8c26eaf4487d4f903236af13e7f6badca88449032da4bcc0fed744d6e27c5784f185a6d783889a8de63cd177b8d32dca38a851cdc489e62dc8f6b96c0feb7799374f8455124f9fc8b6b92637611ae858b1a7c9151919236878d78ad0458616585a72d8380fe899da7c22a42e5a893fb5c3d96647906915b88fa27514f4a4ac32d465e65d)))))
(br 72
(br 98
(k 7 11 0x46c9998683ce45d8bb4ccf359c9469933495763ed661bc7f61bf49c8de3f489ce51631caf15e69acc2da2c639be4a13d1512b929cd3961a3c7ba264e6664cc9998f5d15f2b4fd030ee610f62d9766f92adc22e8f9545d93682496a24948dce515b0847c6f5d96e830de39a3c1fcd75d9ac5b873639ae619de9299)
(k 7 10 0x266798f39c9fa7b0c33f9a645cfb2f861ce6268f2aa852dc7e8bb46cf78c87b21461a3cfe44da64cd031bc615bc942e8f346e1646da61763247d430fb6b83f8de5d1cd872d465fa23c479fc05339cb51e51b4c59a7623c5d6bbf64a95))
(br 64
(br 116
(k 7 10 0x23629e32d71034ce6a1f457a9c51a2e7313028e7f5d4593f5393913f5db145dade671d07dabcbb2728bb5e37610a344c95a3689abd064fd0b14657ccc3f95f1b8e8b3136a72be1e46d0f23e8dced7614e7f14e37abc29d165793c4589b3fc0c9caedaf41)
(br 140
(k 7 10 0x8bd45ee4fe0725133a8903a0bf423e6641d0b9f93f8185ca8cb1a3e2f3924a494b6d05fa1468f1f4b78fa8b9bc398fe5d95ea79ccec81a2a1e72f14663a366990b45a3c47946af9cc4c8a90a282fd448539fcd310abb2bc4290b47a2e72d7)
(br 92
(k 5 6 0x1cca92dc929faa316e4950a1bd47390fe5b9254e54741)
(br 98
(k 7 11 0x7f79aac3f445c963a79accc7276bb1564e576d707d548fe57892a264b20cb09fa9288593e72d745a3c35cbba088e90689ce6663cc8315e81b5cbb92adc638c71fd6e418611fc9ed444fcbe27239cbcde2549c934ff3b5d8d322d0311221e6f9caedae99)
(k 6 10 0x11e2ed46798d726c5d9aed312f87a368ad253246d1535dfa952367b95e5d8fd4a8fa46d0f21e5d9ae7f1325191e9b15e5d92a6bbf44fd033eade8226c879e67f2ecb7256a325)))))
(br 160
(br 48
(k 7 11 0x27d8a8b18abb1124db4c699764748ed245dc958afd1761a6a18d38faec5d9a64db5d2a087a369b3f8c345b5c58dae46e7641d1b8eaed8a9913b0febb4a8d326c9f5ca8c24a7d4d9135241ce365791b5dcdc698fe57c2d12b7)
(br 116
(k 7 12 0x87a065d9fc878bb4488faeca34186bc0d0f3fd4499a1e1fe0647c4fc0d0f5d9e426c838189b8b68920d76518b729cc328cbb26d0b3fcfc3f87f4d9375386b9067f6194620c186771fd13375dc6c418b31532b4790f46d0b3ed12af0a38e8a2abcc34193e2368fd151d5d844ce48da1ebb23647c0dae8b)
(k 6 11 0x11b0fa44ce462bf40acc71f672399691f6064e44f2567323b0344c94479064e496c94fa27c835ca8c3e87d24a9ca0d724ac81b5cbb13b8cce4fd12b39a072544adc16e8335c45d0f47d1b3faed8a99)))
(k 0 0 0x0)))))
(br 126
(br 140
(br 96
(k 5 7 0x12f3dc45840e4a514790353ba44edf66182caec93d0e8295)
(br 64
(k 6 11 0x2cb2f25e0fbb8cbcde4bd87271d22565aa8a4b3b0e928d163a4f76194e3dc48ede14cc3a193f4adef5192c7428cfb1f6d7186254df279784ac9dee14ca9a768e9766b9bca714f4311661aa5d341)
(k 7 10 0xa7979d2690f21e512a18832248b54d04475463a51623d4d7d88f13f74a0cb961826dd2831ee2a5d28f05d9bd6e669ee15efb22c579766f74a2682511167d9279299a28327475ee2cc8f2dc6191e5bbdd8a4ed270f37d88f61d0d2a91)))
(br 152
(br 116
(k 7 11 0x15e459526523a2be867908b3491211ea3236afb78bb28cafa191b43d534115a1dd0353959458691951ec10a322cbb8fa464952387a161fc8b2ecb928e3a46c44d647da4b35125878c38dc76d22c69f91649d5f0b0de4586f41a4b0f46e8251)
(br 92
(k 4 6 0xd31e5132f09f216b2870fb4188521cc2a3)
(br 98
(k 7 10 0x2ac7f0c756a2c4889147887accc70ba308cabb4c91d2ecd72a6778f29124e2ee0e3be3661aca1c3082eda70746c2fc3e822a454a2c77a6e43984ca1fc8f24a6185d9fd326b288b32ac91166991568715a48a2cf32f)
(br 86
(k 7 11 0x35a7c53c762fa2ca70761223fd04651e68654e5a10f2d8be7918265aca1c504512f851225230514595eb39287f0a28b9b87d90393d0465438b32ac579530be8518515aca2c559167da9cf32f2b22bc21e369f0c27f1d8c125a911444f9e506a3)
(k 6 9 0x5593e53a1434e6653adc329257c8bb4c8911e46104b879ae5d996b28709921f4129eda0d72eeea61329410d387d0c879464b2f032986b226cc7116bb2bca24944799682cd)))))
(br 160
(br 116
(k 6 10 0x42d0f0ad9b8c34a94e2ec8f29cd799c6c11b37cdede0af2ccbb28cdf372887f2bcc329e871d0add263681982525032a70fac895c6d0343c3f90353b06862249b23c26e1e818bca325)
(br 146
(k 7 12 0x3dcc2b328efb23a5d84f8ff3b49cc2c5182d70a4cbcf76289dcbcf733512512463064e48d2756a726b869977570ad6baa74b40e0e314ad08fa4d1c27e92d78d8a4c6d038e8d715ba492744ace1f591f66b8a5b5d392ee0e52e16314d749e1f2d24e2b43993e9512b7b9645da762b2afab6878e8bb2bd9a898d86bd2c57912cd8581dc6143c744392ad70a72ecaf0c29b44b34b4c9e1f43)
(k 7 9 0xcd564479af279ac6c8da4e06f998d72ee4efbacc547da164dc1fcef30d0e3646d1510e2366f185471d06bc6d15378359fcc327a4ab487a3621c95bde3a3bd0b4743be0e9bc56f242c77c6c12a77cce0e9bc56c243c3ed0f9986b9df5993c5443c7692c5)))
(br 96
(k 7 10 0x35ec2f9106184655da1e53daf5921e8f8739293b4d5598a8d72167353c30cff2796d2452e5a35c28c74b0be4308ca25435e6e8b23e6ba1cf35992847a8c5392f28c879291c22d5e5383da541963e875d88ec1d0b25b1f51d3e92ad21629cc38d93b35c5d9af351766ba1f5992861828a3e4a53da63ae9)
(k 7 11 0x8ea724b6c24e58a21ca323646cac9e62a49e5a9525a2b2798a820d32798eb16921e52d2166b91b1125cc3eb214421d72791963b519286505b8d83cc6ec3352931d495d2810454f3495685463a79628c5146ad2168e9464a05db5c87b0d27a4a542a6d747527a4ac2ad24a42d1da4847b0d0fa8b165a91)))))
(br 124
(br 138
(k 7 11 0x896badc7796e1df254a925226b7292aa913a0bbd5a91079419ae0af2ecf33d0f2649fc57976ef19235d76d34a9495843e9fc93bbd5ac113b8d9234748e9af2faa94518a69cec8fa5ed712597c9e824bd135a857c4ca31de97a26b53e88d9fc77a8c4f89f51b4e2e2dcef27260a4ad315a92c9e5ad1)
(br 142
(k 7 9 0x4b55a911139985d906360f3039e87d132c530903184ad51cc428da620cd71656e2927f56b0434caf838ab26d3d819070cb03439031822256eb5898699de34cef83cb43bcfab516e20d0744da646d277799546d1)
(br 146
(br 137
(k 6 10 0x184214d230b44308d2c116e46d0349c61988ad608b70c547e73412d5a23b20630ca31ee69982ab93c5c8da4e326063cd4130841927959276b9934508f69ce5827d)
(k 7 13 0x1270fe4f88747cec778649acbb69a060c2878d8779a68d8d38183cb14c33123635da6d11dec11d8d321469c0c3ce62611de69b04fa15e51976b714b578c14c576ef0d16b8a398b4e5b071a28d9ee11e5692a9111e3e9aec10f355b464e276bb46c569663cd462cd7727778914c4c113e27d66d10fa3052ad76987985da6682611ee3fb458b17))
(k 7 10 0x1df0713243a8264893a065da64f31712740d5a3cd329cc4c3cda20f328cfe20da6d19c93b35cef26228da327569270d749d2b4924ed13bc35da2d36083bd5a911de698ef56b041f67256cc428dde4e4d769b460f2d))))
(br 138
(br 125
(k 7 12 0x122564793250b60a548d89179b14147358d982d10c1a49a24dd5a2bd07496161769941c4c91f25116ad1a21855a92a8d36548639769918e21c9ea0d5ead62d0445a7e8d8519f55249479a3692c5e4e2b66a15ecd1a220cfaa385cc46b8f312a68a8c57b067628d312046bb4435cfa4ab067a28c4890768a3d9b19)
(br 129
(br 152
(k 7 10 0x20cfa8721f1305bab4c2a9cbc898b723c64a6e5ec50c19dc64628a9a262dc9b53cbd5a60cd49299a0fa41cfc9b90647c6c3ec95470b08ea5e7d4291d2ec9fa8285c6c0f27d315772f4c8518c27d43e4a1465d9f582ef)
(k 7 13 0x15a62a4456b04226b53ea2ed125e42cef518a3899131824dcefaaa8da22ed0746c69b044d9137791b2772f6996ead11b6991d35d6ed19e81469b3bcd3aa9ac51a7287a3cb316e6993943e267d045a3d3627a8f6996ed792d044888da3c89adc44cfaa3a08cd44c5b91e51ceda223cd710f3ec4d8319))
(br 121
(k 7 11 0x62d249cc6485d8444d8a10b5192d89ab49512a89b16924cd3b4bc61c4e329124e8586f216952168b5686ba268b14e618fa958cb0428ca494ebbaf9138c8af07d3caedde33489b14334794cbbc9fcbc314f266c5c44d5b358792d29292a268b1529914717093a7e833bd46899f61731)
(k 7 11 0x6392d518b723c52eaaa357c9489a62c11498e8aaa3a474faa398c6c3055a23a6b68889b452f8c94b0d151c745786b0fe9b6991d2b54713a088e86b20e16af10f47536d313e2663a09f246831b1070b475a2a318a1e52f182a33eaee6307))))
(br 142
(k 7 13 0x51304d149c1fcbb4d8a722e928b842a2c4daec1773f4d8bb62a322be1651989822cca488b5989b53d5429e871968c3c61a2e42cc56890b3143f95e9fce4bba084c94f3f22c4d98a8ccc4c109f9fc8b4d8775dd045995e3f8c545b461f072724661e1168bce425d74479465118a4dc3e8223c4fcab8ca9d82f7)
(br 146
(br 129
(k 7 12 0x1275d9ae23c87a9c4194ed7288a7a7f3913b0f35c28e728788b1fdae514d8f72753f4e47b87d3c93b2b13f3f93a3cb5d6f4113e5d89b6b88b26d0b8791b4fc9f4e44da170f16e3f936d728cc49da162acb72be9fa0e722acb79584d9fc6288b85a4eb312f4da9e1e0f67f0feb708b0d27fa088f1fe169b6bb44276ab4782d92b39a3d6ec1)
(k 6 12 0x4c445b4457c6c0ff170c526cb32d2aec2ecaa69466256442d164eaacb368c3c9c9e624eaf9588c93f4db3495c4e1ef723610b95abcbb93a6242d82fb))
(k 7 11 0x20c9ba094434b4479931204c18384f91f5b29c4fe3693a0df611e4fcec4dd06073d0409a2af176144d1a2c6df6022d1e57ce502608af68c4dee3eca714f1335c8988b4fdaf411374588b46d3e0be9b94e2a5069f09f2ecd7aea267f3112a2dd1e1cd3f2ecd753b060735)))))))))
(br 91
(br 92
(br 130
(br 131
(k 6 11 0x2769f35c11b9fb5d2246d3e1d26f4dabc9988e96e961669106f48a7e922bd4f26e422167d4cca590ad10faaf21642cf74f085598853ecec244de9b9fa8c318835487b4e8770f73f2cd46d3)
(k 7 11 0x28aa32744ea42851a63fbc43a4faa912547e764d89d6bc6c5494f519a30b068c767a27e5629c42b463292c0c26cd71ae7f8d9ee2ada609da09fca0a7c9b8189d2a49d9ae7f09b2726b8da16af0a98f9aed309da7cd6558854dbdca0a3a1f6324ee4b039fa244e9361e53e06b3ca7c9b7b91f275a613f0327f0b0fa2448568c7d46b3))
(br 126
(k 7 9 0xaf27c1ee8580a7440907202b342a8c5f93e2368fa0e59a154661101839661ee894f8811ee854d83990b234e883a072f05359a8c2ce564667ef727e4fe3e6b91b40e62bf48c940858ea4b075185fc643c442cc4f31d8192b167197b878d54d70735f88551cc636a7)
(br 128
(k 7 13 0x31cfa2471341cde751034489d7489128d2734444897ccd213dcf1a69d3553a84e95651ccc9993f819231362fcfcb37ba9d0b1d08928d364e8b327c1acb31ed3a519be6610a215669fc0d4e34c44abc2cd0aa368cd40e630abcfa10757a05361fc7babd122670749d3f40c81cbc81afcf74892740c671364ed473f34c9196626cb38cbdd0a3dc7bc8d0707f7b87f27e7b81a9d3b25)
(k 6 12 0x42ca0941518a2a8e430709d92c0c11953cd42349d2167aa18689d41ed4e8598853a15671d818489d52d1473585826c8d26668a468a62cb60ef1))))
(br 107
(br 129
(br 95
(k 4 5 0x1f29d2369f2cc42d3283)
(br 79
(k 6 9 0x2624c61a730ad1f49624aad3dcf41ed3a8d88916a7d6987d2249e22443525259f4f3210b58687d0e2a78c8913e4389413ecfe4b05119829215a83da764ae9)
(k 7 11 0x4c8929c4894e89d2648a9f2a73c89982899275d22a4991129daf9fc4a43da164dc843067685c96ae1747c9e45a982e99382d9253dcf48d85b4e8a73c89f2127a92c1499a422247b3064e3064ae9b78a926c9915a4db443a5013d936b5afa3c4189d3d841a643d8551f4fea726e0a1328313a7b26dd33f)))
(br 130
(k 7 11 0x89be45a90b3e9a31501852283121308718aa6e7e1129f24a9ba5c1c4fd364c84955e9b13f90a660ebb24a2644890ad11232559a2a048c953eb345616456261212256a9d121858835da660ed327e086cfea2894c856d121c60f0d5a84cb143ea3289a087d2444893a7b0918684fd2e421324f9f67f079296f4bc2649b368f73f0854c8af4fc1c0e2af4d94e214914fc55a31b)
(br 128
(k 7 11 0xb54e846a4a5a9ad323a4908c12cdd30b39c9c2ae2613d4f93f49d372342c4cc4cd61831324f0b16b0774abc4ec4e9322d53f0b90855a3caf89b4c9793f26c474ca5aa664226c9fa65d21213fa6457a6e0ebb)
(br 126
(k 6 10 0x2652529c8698a9294e7313156a1a2b64ad30892b636466660f2ad3150d4c84795e5dc1e4a53cbc2664e0c34149441a6636bf099262af8584caee0ee9)
(k 7 11 0x10623c9b20e8a137215aabc4caec2d460c75259388eabe0e4f42be4a4ccb529d123ec8457c4e2af325a06ba5abc52d3ad32ee4a3145dc964249468c9e1a21a0e6c10e69d92c9c07d92a649d3592555abc2441c47d35a649d92b4e262b42bd8b3324e4ac9b579a67d29c3e8e2484c1428bf44d23251233ca5e89b462af9)))))
(br 87
(br 104
(br 77
(k 6 9 0x4c5130ea91a2a44c8997e1af12469394689c048d9462448a8a25a9f626f9101919137cbdc4be361374fc6e2a474808fa8c8e98ec2e7f05)
(k 7 10 0x47531203278587520e3be2a7956a3c3c9d241485ba480a1a1863a828a5c75318a9ad129f146868788cb0da28ad0e693c064a4049f8284f9f48f2027328c778ef224794f9133c55a0ab3b809ae2a990f289a0a51925217150c5456171313f83a168da57054183c6970b12545507134155691))
(br 90
(k 7 11 0x82c9441ce2455073a8b30d3a48587ca2a60cad0b398d62627120557010ef8d8e909705958829d32b226ef8582061b1d23a93c0499359012cf1d2b24066222b2b3be3a8f55a2422a77c04e23a90112d4860e40662e946890bcd053e490c3483ba489a1a839f3310a3013e9151ef0d41427f2520f2179ba4829d277c05129b)
(br 76
(k 7 11 0x98a2af311522b0595a1635c0474a0a416161058aa7cd6101909d325141144d715101484fa484614063b055da247e8e95d8869fa41d0d78d15252828088f78c54d6ad12780a1a3a5fa3a41c5e232c368a1d2809fb410f4899d27ea0251216869fa18527809964a2b43e8e6f34041f5764f95a44d2f809ac808faa38a89fc75250fb450891f5017ca0e203079fcbe0a9b)
(br 146
(k 7 11 0x40a749106f48883d4c36cfc828591960274985029b1568f1361e51e4bc41937133dd22ad12155841aacbb4886b2ed3e244730f24053a6b1214153ebb1152ed3ea9a6cde20abb2ac748809a5312031d359055da7c899d27ba0a9b30a2451883a0a54c28984d6894f882a0ca320a5196c97a0abb48849cce398c289216829b45d8c3071462165189877a7ea3798a380c54a08911865a45448c4ca282be5367d)
(br 62
(k 7 10 0x359472d1ee9090796c34534c10d651cb60211283c861b5520e7c8f986d1417721839137cb14a582dd05361371328e164c61a48477a32a31463bd3713798c52b4a0891282ad89a6df21366b1371328e03151222451e0c25dc1d153e5362026b1019daec9fa6d1305)
(k 7 10 0x13f40c0440ba491a2a1d60e0fd91a0e814e90544c8348b1444d22ad11b2450652d2b48d1b23a9d35901123055d88ca02f72330524e89ba536890e91ac80a0abb448449069f2458a45441c0420d1a48b148086b8a89f4749182a24c333))))))
(br 77
(br 81
(br 119
(k 7 9 0x1019fac7071159fc2c2b67b9fc0c4be1a0fb1568c6c434466827d3462a21a92c6df3130551854e6889f87d8da9cd14287d0b62892d0fa5137c948ab4522236850ca46ca3251412886f2a897944cf154c91d4044763680a141be0e7c9f56b31)
(k 7 11 0x988829f4d18a898a3ad123a7d7c9255983ebe4b31fc7c3e92240486c544ebe64e20a7ea031524a688f63f6622d5150fb2593be430a2a3d91998c1e7e4951d3e5150929f66251115808919884ed6e7a7b1254049d839f20fdb3cecf72f818818f340480c0e7e4343a8ab0193a049388ea033f819f5666f))
(br 123
(br 137
(k 4 6 0x31ca59e3231e618f4f07d63c7e7231e4af9)
(k 7 12 0x4648ca4b0304e6b65f689559293a1f44e497d6cbed112da386f17eab254896b0d015597c35a24664a8524a0a32586a4486ad4be3e44e90ab347c0440e7a29e3212242a64534be0ce8938ad43c65ea786886a1429d0a810c281d044fe0a2a23d8685f1be06919294d0c597e4b3f0b50852d67f252f8f9132b347c9c4969a31c5a64b034488540df259cbc16a14e5ad550a5f9f8b54fc8e031d))
(br 116
(k 6 8 0x435012d49f85ac9d254ec0c40492c0cfa2033148c829b532c7083c7c83cfd3240d073e90141c8390536cfd0212f80cb4404c33f2024fe0e49607311257e85aa4a5f818b580c9d12bb)
(br 130
(k 6 9 0x1251f29f4bc9799caf8ce24a679787d19e7f0311b40e5e4bcce205010814cb14464da7d12236901308ce899faec27f253e87cb15014cb1c6892f7ca061323ebe58f13)
(k 7 12 0x9d22a2443be8a7d7cc6c8ea1a808489931b8a9f3031153e5014c8505f31b3eb1c79a025989f10d5a8f968bbc9ea5e4f85ac353d7799e364f492c9c13292cbdf20b598cbddf0d13177bf43be3648421532214895a83bbbcfb319fc1c4fe469393f27f0749e420df3f3be5f015d8fd404869137c913809f58e6b)))))
(br 72
(br 137
(k 7 12 0x2b48f07d54862a3d32731f2314d18a8d3859031418a9f31b20ed311522a92be636c756818f330fb418dc548dc1552832367c8831dda2a3093a0725448f724b036287b9a67d549270ff030f9999a292bdc23d0d49606d3568779f27d1de3b915184fad1519ec568d340e4a28cd30d3969fda2ab)
(br 147
(k 7 11 0xf90b362bf43e8f968a4b0d1a2494ada4b157c9fa16655c352581859c56032f0e23e886a4af92cc47df280c55a2a322a868569bc62a6485a83257e886c541ee37257c898a3262bf50d26259a1a1bdf325819151325193b5993a55a172580afc8c85990b1d8087d14616d66d18682da3c2970d2dacc59a8c435013e55a7b2ae4af7)
(br 81
(k 6 10 0x132929c42c93305fc0e76858f72538acc27e5f9de5b26279599f49ca1a8181cdf2819164a09f8dc1c3ebe4928e2b3828771de8329637a3e779f62ad1)
(br 95
(k 6 9 0x4955a1f299418e71b02fa76994189d3989fc949655c0c4f89292d663f53946d3312b4ece7251e2ad3d956f7)
(k 7 12 0x10d206d11d41f66268c54819fac508f819fb250bb1ed5a2ed3255cbc4498a59862a034123280ccc3991b40cf65d90359c94494738d91b495a6d14f8399dcc51a2808e68f2027ca0e830d1405a6b32ed321669fa072509fc9606d155c140f659c158a1f63286823d3a732cc4796c2f98a479663e82289e8927281b153a569ec47aae4a0e659cac479665b11e59925569ec47aae02f7)))))
(k 7 10 0xd31fc69cc5010d30d3b093cf618d0b038c6df24b0e67b827c05a67b47aa48d83e6367b8ef6092ce63dc306067b964495f2819eec93da9c428da3c83c90a836988d8d38095a6b1033c927609a6414f98da0cfe48c69a3715236f910142e2ac1202c939a641a73941a0246de612c379de3cd2f3fb460e131344962636b1ded1419e71b7c8a2a3483608ef2024f262309a280a14f6a3))))))
(br 100
(br 107
(br 128
(k 6 10 0x1667322c1170f5393e19c8b48c93a067b0ce69916b34cc941ee062544fa144ab4d6613f92c0c4856ad34dc1c9394e59bcc69a4a24e929f4494e24fd0f69d652a0f70309d2566a8b14b879fd4ec1)
(k 7 12 0x7198a7c464c54f8a0a77254dc1cc10a744c4d48dc2d16bf98ab411e9b29c9f8d89f83892a2c4d8a7495173156982fb04fdf71b27e8b4d88b53bcc44927989212cc93cc64a13222642d355fa2e4a53cc55a0feb5136b31253fa7e0e4bd270f683c0c9789aa628f5397e4d53f1b7dc34798c599a4e18211b313063aad14e116c54f937258181079286f8ab052ab327da6f9))
(br 102
(br 134
(k 7 10 0x31c4c5f67b9e2a724a4a9033bca95f89549c789f69b01fe62b544bbd7646d231f7212364960646ddf311234abc54e99071129a1a767b818819ec4c9233c50338a6cfe12a9f1de2d495388ef4ca9c1c43fcfd1b1de674ca6d77070a7989e24845fcc5f64bd2524afb8a89b1323c53a4aa9e0ea3)
(k 6 9 0xbf35a6438a8c51c6428ce33126228e32838a728e4afb1760fb3da5546f310753843e7a7b0bb948a796c1d2af1))
(br 77
(br 81
(br 124
(k 6 8 0x3ee4f150f18aab44be2a2d63b0113f4c63649d31404955a897c9df70d28a44d0aa0a424fc34a3b278092740c38a16622552325)
(k 7 10 0x107103929134a87f2064d5034fdf73114ef156c54494fe27ea749438a4298d3cde0ca4aa644565ea711b8aa0e59ad5e22cc4967e47881a3671494a797cc5f70d098c0e5e49d1d9f893bcc89a4f2f8a84c96b1d23a34e626f23e0e3cd0711d12b2737cbc97875214b593a3d6701))
(br 137
(k 6 9 0x3cce70f0992b5524ec0c8790f56a2c4f60e4c8990ef839dc0ea417ca028f5a823c78cbe2a91a2d5ad308dc55320bf231171512f45be55ac7)
(br 74
(k 4 7 0x869a6435010d380c9566993ccad)
(br 67
(k 7 10 0x2a98b0d203151a6638fb40c42c05332510d78a064c463a63157d9257cc6c46d033f87145881a2d661f73109922e1af1247011f7151167dbe58ead10a3f9252148aa36995d892a144caa5a646c4293b0334c429014caee3b07)
(k 6 10 0x3cd0725f0301fd6b073890a40497c35154caec25e8b56b1c779f221486a2ab58381bea72f81891c1e02d311b78a1646df24be020fa1c56a2367f4caec26642d38386998e9d8ef3dcbe071d)))))
(br 137
(k 7 10 0x2647d080cc4f93051e22d0ead081c54f98d8c723c46d8e870a998a1a3c58a1f2f13ea2d5abf22a3e64a5f9154352a304495f260ab50ea30e646c8c9dec12d90f1823bbdc515354bd1b033d8c11ed464c41319a9c55b0d4585a9527b09954982730ad3cd528ca2cfaa7)
(br 142
(k 7 11 0x8698ab324a7b892a1a4358b1b5fa7c3e64aa321a8098a4e83e912868f962c6c81838a14c55dc1d3e22c435e28088b81afc50cef7888f2648b80b1d5a182404f13048b5695426a7ca2d5a2ee0e65539190f95385559c3438881c5582215e2ad0ca2155a4ed1e132551273de5e8559c054687)
(k 6 9 0xc58a89986afcbb10d3ed1e18b15115154399763db165f0d4cacc5151586859c345f982f99292511b305f7150717dc352aa3))))))
(br 145
(br 126
(br 97
(br 74
(k 7 10 0x10ab12b2c10b32bd8217eb33da4417d36539074650d57d1c639573351557cac52cb9a8a8293859c943d87ba8c36b30f12f3b91f43d0e4b4be46c3dcb4c1538196b28cb055ebb09ad9d5e22cbb31c39abe9e15f35939534544e95f0d1164e98257cd6b301)
(br 83
(k 6 10 0x5fcfe323dd720ff3f74c743f95e831254c5723342152538d6446d0b3186c3c21e1e5788d13b1d7bc04808328e3598690d9787166899215d2bb)
(br 77
(k 6 11 0x28a8eba67e8b2ec8ea3ef71ee4582fcbd7654c8b2ce1e870cd86a4a3de0217d0174842bdce95cb1c125435629d338309e2669c5161c5766f0f710680ba486b355221cf73a5727f)
(k 7 11 0x7110eb30de3c9e2c508dc3445ba506464e22448b808a2a627120c2fce291628875caa486883748af80887c34e917e57c056617e912ec830bf48acd8a991458ca1a2bc8b808af2fd0d0c1328bf2bce3250aca2d7f015992517e3f8959fd5e7120d8a46cb32a663a1d729d))))
(br 87
(br 76
(k 6 9 0x22abf15532cc4389e28a9454c4cb0d17e10d3eeb2872fe2b01131389121c45dcc4cda990d28abb17f15335f725066bee4a8087da4f592a2cd16278d161a95)
(br 125
(k 7 11 0x11505fc5683552e42fe52122408e3598ab142a741a293554eb3250bb12acda8c3466957334f7a293f93c642359a4ad0d978b93045fab6aa9288d49c55d5b4593f1b9acc4115aca54f79d92f2fe624bcf709586d664f01)
(br 83
(k 6 11 0x2e44a919404259365dc9686404b959935496622c480977594c45dd145a46a25b361a7111d06580d65314485992cbb1e65dd152ac1106254c6254de3c50117f3146831aec86a2d0ead)
(br 69
(k 7 10 0x43412260ab6aa232950bf8aa0ead59837a444566e4b64a839c58a1c61b450b3388bf8c87b9366b2fcb3808b3091b39670105fc5523555687162c744d45f8872fd52c52d2a9c94e219454cbc54afd5b31)
(k 7 11 0x2c47b99a89115259729112b46e8a2b2589cd159d99a950ca9a915196320bf48d545fcc55a122ad6291b315554652a25444922ad809191670141c2e6aa98c6c5ca026b2ee66162832566b25ebb0d6669629f0d639a7417cb33068a314acc34b39d99a9509558891568f72c4cd38a6e4a6f)))))
(br 102
(k 7 11 0x11b4187b929160f6f14a8955ca7c419323ed725048b2653e9b119494e208b46d199ba24954faec194989c474a1a98a9e834585c92a7304ad04c2c724af711b55d3f419128b4fafc2fcef1724aa7e364950d3a41ce373187887c9487ba48ec65ee27e831d29f4588d9844cbc4a19c576a7)
(br 92
(k 7 10 0x913895a339bc3d91b1ecc20f69539959144814d8548f739a7df6c70738d89d1ee6391b39a7e4a31c6391b39a7df6bf07b12a16d364ec961e23b253edee10f251014a9014e9bda6b30870f74f10e9b429ee47477c6c9292ba7a630f39898a36871e4bf3dc4193e929259fba4fea7)
(br 77
(br 152
(k 7 14 0x459bc45b4c69acc3f91622ca714e1964a712a28da644c916ad046cc299628ad264ca1950b590e24c8ad0ca62a64df2f5d88fbec56a2c2198a996381c576891168509f62a029969a1c3ed016384f92f53c6e6ae924a4c935494e206f6993587a2c43d1b37aed5ab1)
(k 6 11 0xbb18a74a1a80a644bd7663bec495a64049ac95760efa0c95191766998f014382cc6516651a893fa0c943794f19042a9eaa59c05ee27e8b14f80aec4fe4a4fe02c72367b8f1202859fa9dd31d))
(k 7 11 0x22c78b1c7caecb3274235164c88b26602788c530a7c9792524a9a90b313a63649442cc4e98792546497c05ee21e472cce95da9c7b8ad097a1d5a25563275d8990258f7257ba7c77a1c404c54c90f275987b88ca4a71315169f2367b8aaa031545ab43d8ef39898c6d061f67359c9d7e91))))))
(br 116
(br 77
(br 135
(k 6 10 0x48498b1489a621d493a5498ad6032d159789ae898b593c344c8d13a89fd3c0b755909e678a9d0a1e68b242990fe4cd04d162c744599a5da7e3353f7b93f4c42eea69fb5e0325)
(k 7 13 0xc727c1325f14571a289966aec46eb646c42cfd4f1d42c31cbb28b1b49e32fb066a3a8b908a2ab30d0fe5bccf219691d03f8c23396528d151d90a1a9f8dc1c214f15391d12b3511d45aa32123b2d03bd0e3b3f5d896a6b13135908c34d65a495359fc758e10e3baecc703dd3d8e5f1766f26a4b5864fd6a7f93c044fa2605554e699ac7602f7))
(br 79
(k 6 9 0x46c8598b0f202f721e2a4c57b9253143f8a93dc04fb63ae44aa6a28a958ca1e7b88caee0e85b344660ed7)
(br 83
(k 7 10 0x4b4669af0d21b4521e4960235c66bc61b510fe7b8669ae5b0855c99a6b9ee1e0cd90c1c6692d3c53f61c34669af0f5dd0c9f8d78d90d5d9ef190cd30c955d9f612d4fe3abb808ac842a363ac3335ef35)
(k 7 10 0x11333483878a4f0d2d53235c9ac0483a028b54b0c11954a2cad7d85ca745caa602bf20e808b14a82d4ff431aea92032731532bb20e7ba025c883aec85c3dae202c324e40576d74c8939bc49d0b87b5d3ab3))))
(br 121
(br 128
(k 7 10 0x5d8f749d669114e2558eb924e13e45c7427e3ab37b88ecfc5be3b2f484955da6cd711a2ec39bed1224efb41931458b52649b2a28c94b9aa2e2626b131164d88b59c75ee25a8abbd1929eaca273526a16a7d9c4ad0e637906c1166998ac9d2aaf)
(k 7 13 0x3e98aaf1319a84dae49acc4d18ec3c28662abe5b071de6285dabc9b9383ea9c628fa4d916af898af12abb12557a6d9a26cd724e27a08360d6693274652a095a2a4f1990abc57b35f71505692abb1ee93acd2204ac9e2abb4d9ae314a5bbc92c4c89a920c1acac2959e841c4c2ce7329eb3a0cb6950469c52a9b77c555ef9))
(br 131
(br 120
(k 7 10 0xbb132af17677a322ec4587d22d5aaf30d8b3d18a8d83ea6da6315762e457977450d157a545793e5db14e21762626f69a6c69ae450cb33be8a50cb34a88710eef62abd5b2d21e1370f14e26536bb66829e5ebb28662c3d8620c8b14e61aec98ab30f16a286bba2a645c4a71a6d1a2ab55f0d)
(br 124
(k 7 12 0x3bd3661c6c23b1b1366b9872da191b4858abb0909c58a26c689826b10620cb652cd73329618268d565a8694b988c1a2a3b1b77abc53ca9265ae25ed75985f0c26f16a7f13196bbd3628a92a44a9296952ec4b64a9b1768ea655ed3)
(k 7 10 0x14b2b4d313138aec4bc9f286a293251499ababd772111950d5e136a72bddf1b0a766866a9ca5abca5a6e630f1de3be1e554b516abb15e4db4e3a06b2429b57895136b55dd0c988631828b89c2c4d89b254ad57b4c599a6131a5a1c9557bbe5b01)))
(br 96
(k 7 10 0x1ae5389542c4ac9d5efb12712a7f6184ac95ae8982c2d757a541f69557ab425566d312b1ac4ac6d5eef8abe461845e4e875d849c9537b0c1ee1e4c86f4ab5c6b9de254de8759897aecf713587c4c2332f5d85dcd61e0f70f12abb3fb0c454aca5f352644d4ca955db5d4e4d4778de4d4ef34a2489a3a21cf792897c9cef8aa4442e4a3be2a9924e8ca6a3e4fa3e52211b3512f939df15aca555f01)
(br 86
(br 128
(k 7 14 0x1165f84ca2d8e166f71ee8b132c708d97aee3a872262542350e93cbd7659897c75275fa441fc4d52737cbd761fda61154b63b2f23ac721a96a6b0f26a2ee5b27438bb50d2a31cd3898598b397c75ee9b0fe7b97e20c7d8a93da7c7da6d8e3446f69ae497a1a8e878a4e96c352a2cc4a8d143d0c4d85145898a2cfb46cbe6a4d5130bb0d63e9669b93cbe2a22b3b2169acc47bc764aaf)
(br 124
(k 6 9 0x1255db5c9ca3a92c4c9f95e35caf9685da1c9b1372f93893aecbf23a8714e9b24a315a2af8dc3435caf628c744c8dabdde2ec4ca8268a6ca4c6e4f15)
(k 7 10 0xa5d164a8d9a2af1ae24f4157bec4391b2367b2cd2246d3607926e9621c9b455222376130c955e25f1b18e5fc9c4d92f5db5c97a368a89520e4eaf7dc3431493a270b9684d90b0f2270b8e90b8a82ccbb29e3a8717659a44a286998f2fa787f2ec8b538d368a6c21c939a72fa79431372f68abe1af1)))
(br 76
(br 146
(k 6 9 0x1130af85bec4c6360cd1374b98c3ddf0d061afe3646c8dabdde44da61ae9f2ed8af922a0ee87087254fe4db0c34d76858954db5e1e1fd174ec69c75ef01)
(k 7 12 0x3e415ed1315f3150fb5d829d7657bc6861369135c57aec4dbc457859abd76fb9384dc9ddf0d186579de0b29552aaf0b357ad64e2ec26d5f270f75396685296939ae49d5e2bcbb4dad63a31c1ac59a6c59aed5f278ac04989f23bc6898af90af93bee2a2fcaf15ec335c5f9861ccbb6b95f4517e57c9c15f276bcc426ce24192a3351d4c54ef10bb30cafa2853aee622fe3af913e5393657bbe1b1b))
(k 6 9 0x3353e4d898c754f0d3dc6b8bb29cbf27c5397e4fb5e1afb11d10e4dcc48e87796c9b66c354e09b26aa798c3c43d4f0d61bc427ca78e84a90f0d4d8869fd86f9))))))))
(br 154
(br 96
(br 87
(k 7 11 0x45829e62892b46ba562af31e656bdc47946262a7448a742dd21bc8aa2c5da2aa756895c3d1b514283494963687d652afd0969d465458d122d1e0ca5a92c3dd2b3786534a9d1222a93a267320c872326f2261846f5ad652a1868f1865aa24ad0c2aca551b01)
(br 97
(k 6 9 0x9515653bdc4e9d20e95894f1b43d2afd03fa2413e1e8f468184ff0f3dc87aed4e2ecb316643d6b594a85518e7b8b393c741fc8f5a91b5911a11f0f329a53b01)
(br 107
(k 6 10 0x10106f21e978de8b8090311643cdefd03dad6b3014aacc4f5190d22aa622d46392a32e98185b2067b0ca21d3a4292a8b10343c8b88787a5e654492abb808979455652a255d31b065439594ac3dfaa7)
(k 7 10 0x56c0c558ad539eee91163448b55874ab48f5188f3a443d0355cbd4f0118e4e9013dc45bf4815582cdeee9404d1103404de6885069efd3dd013aab54621efd1690ab5597a1e20256cf4a347c0c749035691942bdd4f1d))))
(br 89
(br 92
(k 6 10 0x27441512af0ce19d365390307b6183dcacdf0f4e830c94879bda64148121c78a555efd2062555ee91033ec308f30b0c26890137a6d02127809bc9f4a8f340469a1c3f50177a9c4bcfb809bd0aa3)
(br 87
(br 64
(k 6 10 0x4ed5949d1d0619f70d4a9274545dc3eb24063afd20214e8f8e9f635d1d85ba43ed3629d1643d1d21687bc45ac545ac9d1ef30b5346163cd0d1255a9a30b938f725ef311945a4a6888b74c2e3aa3)
(br 68
(k 6 9 0x3dcd10d3051317da4f011f68a88ecb54180ab44063a7d847c9e16e924e50493c063a1d46598bf4414e95a93e20a80d2d1549d1e115809d516475192031522b2b49c98c3cdef3)
(k 7 11 0x3c879688455f6710df011153cb450e25a711e516ad086a1f5923286d145fc74e2404d13a91921e78c35011f6c334a741be02216e97890d43d0b21cc221c35cf31d5165b21e86a427899447ad493a1e43de66f389151f6318f3379c52106f79bc4f295)))
(br 107
(k 6 10 0x8b21626ca714ebb2d4539368b81ba443ea20f7039f8c3254ce6986f25487a9d761c4414de8123b014e83dcfc6f2d6bf42c4cce240a631f0712050e82880d652b0f45bf4f3)
(br 97
(k 6 9 0xfd404809017ea74338d1aca0211eab26de626ca72029d073aca55fb0f12a0f33b8ce854d886a02fd4ebdc2b26987a023ddd20eb1f13138a025652b0f7e8f71153c4acd4d4b479594ac3de68b)
(br 77
(br 142
(k 6 9 0x1473f34cf71d25693a1012aa044050392a75466f21e11ef7b58a33a6164fd0f79a2c7993a42d46d1202202f7798379c546b5)
(k 7 11 0x34c809a4404f33a4be10ae913b0147bec1d51e3dce93cc97c04405e6f1428868811a6028f51b4428c44ba51eb51d2162fd4e856cbcf35d91512a20a9278c3425ea09a25540840d64694ac05466f1463f5162ec32885c0d1543cea8b56845bf440606e9448519d33f1fa80b4c2884b3490e8b146495197492180becb51e687b450b31))
(k 6 9 0x26280a144488580bf45d899aac8b7bba48097645ab480a067b916194715da16164859eee9206859ee7125f01428650e2689e55aa3))))))
(br 138
(br 86
(k 7 12 0x81c4cfb2362068da9dfa7dcc412f8ea2d1a4765b0114e1e546d110d539f6236a70a2fb0c2288a3539f68d98898a9c93bee022267525682404fb68a6c7e9e67d8a714ef324e9b8a74dd1afb9881be62fd1312da16f30a74de62fba091d1398985b799f74112f53931458f37da3602404fb68abc9691a21cbf17e510a77e9e62fdf68d9892f44c899f644ca798a2495a09a2d7)
(br 121
(br 98
(k 5 8 0x45a7c1a4857891340952c30a96197645a6c1bcfb4a87920440b0d1e23c98a24952e88b3ece2af)
(br 74
(k 6 10 0x2bca0b0ca0b5d5916a58682cd23e7d8816184f94e7f0e28b6b838a3c408e2d710238bed5e0fb7ea047166d245155e61c643086ba2c44a9eaf348c30e27dabc4587157b5eb301)
(k 7 11 0x11e989f6a71f69b14ed70459c454838a2d392d5028f57823d564cd3e53a2c2268b3888b47abdae1c46196a4d44c15eb551c9d37010a76b8af898bb30cab0c72ec8b66a7c3ecc38d8cd3391345a6c7e8e213f412eabca7988a929c29d16d71169b0718987182abe0289)))
(br 126
(k 7 11 0x2fccd288f28b1362fdae57bec668f22fc6aa70fb57986204acd05ae033a05f74166a54578956b99a0cd5655efb1aea711ac340835d1afb30c4488d38a9e622bc57a9c5fb0de30d0c35594e4d95e26c8f14e47bc415e89aca350e13e54b5cc30acbed1aaf5f8939f69b08d7dabd462bc553c4578c32bd1a78d652b01)
(k 7 12 0x35cc307dcc4d16ba7c3ed86414fb6ba9c3c5315a9862629f7d8d727da29b0cd206d7538cd5a8cd35df61f661abcb515e61919414fb6ba9d0231495a085496a22e7153c0c4485fb5ce2fb988af30de20956ba7c7792aaf0d782a9da28f086a6c955d83888b42886344f69b0e21c556af8081f65aa6d770d19a9534636334a7113335030d05514e479a6270119a80b4672a3))))
(br 152
(br 68
(br 126
(k 7 10 0xaf07f6695e9f26c19aaf4d91b1c48dd053e6f0ab2fe0626d8e47d761765faa49f13e8fa6e362b71b57bec4f87491b5faa4ab17e55d1b28a7dae1d4655781d48528b343a8cae94da2c4fc8b1e606868579e4cd21e1e0ba378f28517e4399636a7)
(k 7 10 0xafa589b2ae070f053b5c9f7d866a9c4d95eb57787d9de9b19a9f0d726df6a742c6c2bdf6ad18622cd34d92757829cab879a6b92bd5a06ba7c9b9f92557c85e70115627e8b57921465f626cc72ec5aabc57c9e021254f8832ed4ecd08b2ed524f9214654ed71f65396a144679290b44e0222c7d94f3f8ca6e06e9))
(br 61
(br 86
(k 5 8 0x26c53cf44dcbd1381c341d6820de9b9388787c045193e0dea314ee94d8e9116bf6b8a722d0efd)
(k 7 11 0x3a4749fa1a2cd0e981869a0ca78db5d3e16a4fc6cc734d360d12cb342ca6c80917345e2b951a146396a206e955843c34f30bf86bf48d8d781ba54e0d12c8e2cd0a7778de9b51a3486a023ec61bc636146b924e8986990c05e624e14f198dbec479365c8832ed4f0313f49e83017489b21a878a78db0c8fa1e8dae5faa9))
(br 54
(br 126
(k 6 9 0x30cab22c45a0622e1e1ce36a715235caf56a3c4bd0e66857c2d1f748ad2168799d6239a6c3884595f0b1552c64a2a28553c6dd25c8e915e5c9e55a9f)
(k 7 11 0x6194e8509f26d722ae16f304dc9c23d56539364f95f217988711e4590f4156c040cd45a7d7e22d5e13f85abcbb49c539364fc6df645c5d82d61689a355f2111e4dc9e0211ea917633447b5d16a71254191e22cbb5388d27e3c8a78da0d724fc2164a23d6b1b15a478e28b6ba7c2148f5a88da4b3f4f88f19d0ba7a6e06e9))
(br 126
(k 6 9 0x479d426ceaa90793794e45ab430d5242d0f57857ab51622cc326ce61170b47c66c3d3e15efb29cc386a3430c61a2d524d90b404fb20634daf254f9031365d84b45c3d4e85)
(k 7 11 0x5a957273ec35ce23cc0d0112f538859294108b2be5e8d80ab45595e3347114e858784595e8d1368580bcc4da4e26e9fa2d5e2ecaf49df645c4285aabd1b2115e4dc9e020d72ed16a908b53cb5468cd47aac35d16a710a10b1942cf222dae234795ca7c4667ea78ab97a6e06e9)))))
(br 68
(br 159
(br 116
(k 7 10 0x2164064eaf0f32ee0ac30bb82a022d606d711b23f051a30d08b8bc05ae1771f1ee5dc358657d6485885abc9b7e8a72bc93a169b80c747da1620c5fa2d5217c86ad47e9f685abd3620685d05213453e24a8cc0c5dbed4ecd)
(k 7 10 0x9b29d9b5134429c9b66959618fb30cd16bc147d9ae50cfb08b85abe02ad06923e68d65866b92566892abd721771d2e493a3aaf1164755ed780bcc92a3e21ad74748f9f692ae44955e4f94ecda8866c968235c87ae429caf35d7e7bc7602fd))
(br 173
(br 128
(k 6 9 0x3a552c316b271361fcbb619276b9190c29cc4d27579a49589d2d45aabe4e49cd78b84d92757ba4f389d642bd0e26dee56857936f7798d726c5da4eaf7e8ab27c9b08d99a4eaf74c747d8fb7e9e6b9)
(br 126
(k 6 7 0x105237592b25c99a82a043361a29cfb13653b36364963b512b214f1b6689b2bc57a3cad14e85ba63b41)
(k 7 13 0x40c68bdc7d86ba266925b5915e5396a40b36c21f6d730c77842a9c9f2bdef1d10a23d6acda8857bdda31b0d72bd1da8ab427d9a35c6bd444f9aed10d16b86b9c44f936d166a3e361ae61c6c66bdcbb79c1444e820c74dc4c1fd0d7b9f62ee0ac311b82b5c3dcfb8ca1aaf3490306bc0e2630e370523616ad78189b30caf7bc36b242c57c4cd15051913e5a94e2bdef0d668538a7a0bde3ae9)))
(k 6 9 0x24f5119b2119b1907dc855f0b05ac85ae0ce2d5172166c0c2b46bad6a216b510af7bb44d30d2b2436a2fd0d13ee168c8465e6749a58615e4a90a696b87dc2d172866bc3d7301)))
(br 61
(br 166
(k 7 10 0xb53ec1a2f708d74bc61a08d3891b78c35fa0695da54254d29d1e674aa602c3086bf481ba4e268887a065d9c44a90a6980b5c689fa3dc4ac5c20e421c4a746834c852b030bf4692b0b74b34858d10a7a1c3de2155879438dbc5fa0c77da4b0b0f1519a71729e6bc3e02b9)
(br 107
(k 6 9 0x3f47e9d25cc043a4669fd16a71a62d4fe9b0bb2d60a7e87186845aac81a9cbb80a544a8d14047da032142a7c8284fc6c45c05e6254b9405fa9d)
(br 97
(k 6 7 0x1a30521af103fa6c629729d82bcc6889b29de27d8a926c951c60ae910d495364354e4a91b43d72fd)
(br 102
(k 6 10 0x1c4d18c89b2747192c14544a89c4d151c340e2a786a4afd040cbe8d558b9518bf206832e53e31d363f42163af73ec2153e5d8e303538a32aca71e268a7c81aed2ae9)
(k 7 11 0x3ecb512f485a6638408e24ec94b515aa77b8539fcc77490b3f50321681c05471d0fb3449555868b4c7db1d362747ea0a809d27f5387f0c22fce9548e978b1d3e3ed0313e9d9393ce9f0510521681b0aa2fd2064291742e9e554e93ee76504fb93c0546b9)))))
(k 7 12 0x30c4960a9b2e4545361866bc158a31d722bc6b8bb3de3a9b2e602f30cda88d70857ba6e0221453ea32540572fd1ae4d97226e02ad02ed9a40d016ba2d4e11d45b5c1170353906cd10342cfb41ae53e23e8d8e3051af0342d0120685b3480a1681ae4a086f4be0285c7536e9)))))))
(br 64
(br 138
(br 172
(br 98
(k 6 9 0x3ec5dbf4f317e79c4c5fb5c839fa79b0c49d221e68b618f32ed36b30c31f6d77e8c335de6ab08b30c718388b11ec30cefb7e8950f2618fa8f25e416725d1c5e6af)
(br 128
(k 7 12 0x24e911ccbb0fe5da9c2832f93a8c0957e9e727598fd559275199c49d6625e2ede63ed4151c9d363f5af3f1361866bcbdfa8b125479e611e51c944ae4a2ecb34c8f1156b538bce4e3cd1d778a0c9c28c95a0ccc99a4f3b4bdfaaf0d728c99abe0ed3)
(br 74
(k 7 10 0x107304a4a5a3ce7e1fe36264f357a6c8d857d2457983250af60949a0c6df62bc57acc9292d1667915eb5a4bede7270bb35e3615ed783b4c839e61e4cd15f07166f39285dcbe1aef1f624e81aa7419290f05d246771b0ab2ce771f0b36b8fb57ccc19d563ed5e3c47959c9e92fd)
(k 7 11 0x46c8b2bde681a6c40d464d95e60bbc9690a3ccef5a9c45385faa4a7276af4793220c2bebe939de912ed46256af156539461f63f54f3b57a0c4bd365799b0f25e4ed5e66aec46df6839fad738c344c8af798cd2bdde2bdfa2ec4595ef34d8339ae3bcfd5dcbe1a89))))
(br 181
(br 142
(k 5 7 0x77899838ef14f07a49039cb444d8733c8fd578fd55b14778ef34e0e27a713bde625e8728dfb01)
(br 102
(k 5 6 0x869a3390fd9da0b4911242c92bbc6b8fb33bf52a1470b3bda341)
(br 137
(k 7 10 0x799af494e462d041af2f3ce7a466725848098b398289b28e8269046b1d521827304b8c9195050646a2d4e4f44d88345a3c99304959063bd364f53950516f357841507394044667a9ca763be8237bcd467d18e1a27f22d563bc3ea3d461868f136991dec121677a8d5e91)
(k 7 10 0x149464d11e69cb14304a324a80ce67e12af3959a47da0e465e67d2927e9e64fcb3839f69110709957c048c98efb2026292afd9db0c23280c16720c582ce54914e4d8d33f52b41c09194e49cc144dd04fa27624a8f306834b2828c89b80cbc19c8f57c1522d7))))
(br 190
(br 102
(k 4 5 0x1e7411fa9085abbe730d09ca8e1641dded1)
(br 72
(k 7 10 0xc13f5251a286c6c80bcc7e8f34064afb1f6799fa404fb9db0c47925405e631495405fa60b5ca0a4a2650d0a33ec943f51e519e701a58f31fb191de78c3423ca3266a6a0c065f271821868f1de993055e2327d345011ec68b054713)
(br 62
(k 7 12 0xfb272628c14e6330740462828e73538cbcc548f36290123290bce76c305da032f4c8bb25f01518fb608992549b28c9e92590abde72704690679a2d4e27280a3c993049084d9074177836a6c8ca2ea6f357925304a99a629660d4c7b7795355c77d3e173928297a77011de505398c8f660bcd47130714d8a90c645abd1e14e8b13b49d0b90abde629d82d7)
(k 7 11 0x51a7238c344be7a5d839927a7cf5e629e61cbd3b506aa4ed3d505ae9506bbcd5623d5e4db1487a72555414e5aed10de405f61466f2d49c97641e033b578af28c559370f14151c06263ec47c048092afd6188ca033d1013160b391363151f4118297aaa9c895a08839fa95338a78be05ae69))))
(br 142
(k 6 8 0x23cc10c534493c05661e70120e8db455e991e641cf3779faa725e3bde6505fa42c699df2f46da2a3)
(br 102
(k 5 7 0x42c77a0b491463e8a7bf52a1dea368ca41de9534636146ef929fb41)
(br 72
(k 7 9 0x12f1fb4112f2fd523f5564bc8da5f411e67e92585d3d5ed72ca46e522028f202a3a08ef14155c941f696a0c065f2720a2fc4c982af2aca3948d11e283ca45193305a489923663a3c618d11f53260abcab1a280a8e8313)
(k 7 12 0x12b2f10197a5228e826924a50636979e67d0fd203279788dbed0720f0112afda0b0c5394646d07579e62ab2f08cabe7b054a480d04d225e79aa430483404f345a9c282834051e6093220b3d79abc85a0279a8cfb131f668941599563cc9ba5efd5392f4142567f290fd4a8ab29caf47d04d21e6af28279aa479a9cfad7)))))))
(br 131
(br 142
(br 81
(k 7 10 0x12f50c80b4cbb28669a1721287030b5a0a931b1034d89b3cc344e9ae99b0b57cfc3bcf60f6ef5384b478d33bc819414967e9b379193f43a519ae9a29e9de4b57d1c749017e85797232bf64a3a44dc043cae50a23657e7e9b0b990d0c5c9a2d31d25cbf60b59)
(k 7 10 0xc314b8788781880b5da621e875dacc1bc6b9dd669d08540c81a2d661f48b26485698775da6c103439d29b3f8871d29b458829f461c341e50ae95da9c9f8415d242cef44a64c22366f23c8b09b6289b46e0b599c89923c4ca4a9b66832a0a9918af3074994a0a0290c15329b5d8909a2484d14c871524d147c142d49990c04478d11769923e0a62ba696af))
(br 130
(br 107
(k 6 8 0x851bda610a9b52e1eb31364caec9284c9f72927e5dc95fa277494fd292b2a0ce636092a6d9a7116a66a3c66a6642af)
(k 7 11 0x7d9a2549770d216629392edfb252ce554bb4e67f1b0a77e97629e73190d35994e1fd3f0fd136d337d3d461fb5d2a443ce43164a28e434f57ae446c9b518419f5161bc7f23c4c9169b698991475d24a448acc04913588b4796d42dd349094a4a9b18a8b87d4d5f1309cdc50687885c95e609986a6d76cd))
(br 126
(k 7 10 0x314a0c6c7d94f19202566725dc9457837ced462bdf653880a8caf92ae492a5e2bc4aaee520c578a72af09e57aee764b44a98b2915e8da1e4a4b1cbd770d23654e1e4e55e4357725acb0c9c861a56522be4acd25e9c94115e3ec8b4dcbe323142ea1a959482ec8bacacc66abe4ad7)
(br 134
(k 7 12 0x9c8a75dcb4f112f22cd13ecea42cfb4a8ef5a8ef9285aa543eeda94a769b25e8b8af94bbd76cd23608358e5a316733b2e23a53d8cc6d5e8789fa6c87a1c42a9ca19433165e9dabd76c32360b12cc9b9fca6065f442a4a62d66723ec2bdf72f42e42d7)
(k 7 11 0x3147499a25461b1652f12271940430cea30c5ca8caf3346199abb4a8bb2bd8a0cd51936e91d43cc915199a3a45d57a542ed861c479ba4aca273957b15e243d3b14e699414bd46504689165ac2d5f1380cb451877ced5e61857a6daf25)))))
(br 96
(k 6 9 0x15efb08cb0df628cab29c5994ed781a17250a310aa77bc7430cd71471d748913a52d1274889161c652a1762449993abc939ee4ed598d92787b0c329d24ab5c7b946275d22aca33ac764afd)
(br 89
(br 126
(br 142
(k 7 13 0x478399ec8b2be5ec525e8713229e321370f40caf929730515e26caf5261ee911e57bdc819727493350497c9602a323e779033bc819bede1771f4bc97a0677a8cce0ded30de8b136a39f90b5783f1728ca025f2bdef6b10f74a0240d8a3bc2f8f297c0e4b59)
(k 7 11 0x99129405f646682550a73ee3225525101979be4eaf04788f57c9e3213b273dc9da5eaf8696d87b0c415291d280a33412ab5c21ec325e7bc9d8a184fb15ec34a81ee518d64a49d2b4180a440df278c86995e49547199da1624440d2ad70c34a98a19e4b0f948a33ec39936519bca782ae41eec335e5e25f251764a522fb15ec3938c312a92b5d058f84352b29414405ae18629a55220ee2fa44af5cc961f59))
(br 116
(k 7 11 0x4650f21f2d1a30d0deacc94858953148590dacc964eaf20225e93bde1ac31598084e936698190b49c8ca5285c0e1a4e492a6cb6c2c4da164fe330382b5c3de4a8289b5790b51ae4939178289b1862764b278086190192c9d19315ee274af07b4ec9c2154f193142bc8b47845977053c6b617657d6de6a1a6e1e13b0f22ca305f7888b21e9fb460a49e4a62abe171d)
(br 121
(k 6 9 0x49d5f2d474578952d64e1ee2bcef51c9c7ba4f59928239275aa8c8c8af93bde3b0121e7b8f72f85d9170f0854c91ef74d8f71eea35c890a333b13f858f195a5f1d579af05)
(br 146
(br 128
(k 7 12 0x10b1765188f216a357cec0b67d5793226485abd461ee5a95e8f13677a8e83271ae578bb28c852d4f727447946af9390320b0f4d887abddf59057a1cbf16a97a8e4e21cbf17e3bc9b97a8e0628c8f10b1910347a6def1d)
(k 6 10 0x245eec31221df0f2ec7790a96a46b327216d7051b4451d460608f28d37517bc744e5721434d85da6eb70f40c26e1e26e062069b7b95e8f09b7b90b26e06a38e84da170f2164dc0daf05))
(k 7 11 0x4750116a2d64e2d63b0d10b4663a1bd730524e0ef49d32b522e3996a7ba163a15eb52067ba6cb48fbaa90135caf5ac9c5d85148b14ef0bb40468d54b59390316b013be3aa386834c9b87b5c43cf74d93d6985f19c37aed8b1d0af9d89cc644395ed31ee9b8ea8e0b2f)))))
(br 159
(br 61
(br 107
(k 6 9 0x24b030e9539f70d12774893ba63a176459c47f26e4b01176559361d27f53c1434c8b5588ea02ac9fd4efd)
(k 7 12 0x1a2a318a0fb4961a7ea8d2b271a6639013f50d51a4a344a710a27b3940e0a20281cf64a2152577a8e3a9b0fb34d360fee93f5565390b40c232858e91992c047d94e92bf458d0a4d8aa9f7579d8d323ea93f50ba7c1546b91ee518d12e4fe24a9b20aa3638e941451c357610b459470d1254c90d49547055fb347d85a9f678a64215e2e98690d3a5253144dae49511d3fa9dfac3))
(br 68
(k 7 11 0x2bd1d1761955e30caf5ac342edae6691d136cd11b4d9a6bb57c141aeab26cbb8e8bb24220e564760226cbb92abe0af30fb494994d845b5d562e4d75381ae76aca4e8ecbc43d0b9c9530513645b355efd082a9cc72ee3a40d1d14efd0ab45977056b98617e8b2ec9b668990cd96a543f676404fb3f6823f5018ec947eb14466da46eb2137415c4bb8ec155ee9)
(k 7 10 0x29c82a6c828710fa2be869b9292514e4d8a726e5f1d80a6415e559371d808d72bc6b83364a7157a6e0af31163142a507055792523a22daf05539294b4a1a02aac748e9e67da0281c948d838abc8da9e3a2bc7f6bc1536e915e2ac45abd8a2ad723bc8097c7f1f66188b30e4a711d2994d91b30cd72e41c60a7b89b46cf774c754efd)))
(k 7 11 0x314b514f0507f3dc8b5594e2570157c946195e49cf70b593cbe3a1fcbb24a32abc6195eb5868bb82a64296f78e91d15f139683fa9c7baacbb82bcc44e024b61a15e2be03591865799b419288b2ac8da72d78290f24a3a98af725a9997624aaf93c04878fe45977058eba44351949c19d2f86d655e435056b9254157221a23687d064aaf66845aac4cabc3287f22cbb82a9e3afd))))))
(br 163
(br 55
(br 126
(br 77
(k 7 12 0x585012027b12a435624e54622caf668a381c1c4891ba088fc950d58be44899a5188da4f0d7c85c99a30a8c5899a8b19a2972d4aa460e15e519d4c598dc46984c50d9fa970751bbc50491405ee0ce83a36af748892459a3a4ad589b45886736886a8c4961ab17c833b3438ba512bb)
(br 87
(k 6 9 0x2662727896e7f071ee78a4f2b131798733c61e1633918a4abc44ab360e8b0c530479a261ebb1458c8ad1f260a5489aa94141c4952ac16b878c1cc1176897480e2b17cc961b1b)
(k 7 13 0x1073bd5a4aa8c458f68d95a5187b1de7ca8e4ebf07c982a356aec236c74f8735393b2e2779ed46b911b236bf2ed3e3bc42ae41c63286a550751887a367313f83a8c46d12bb53b344591b26e3a5062747b22ce24aa0303236d34f8c109f0353841512a75db5c1f2734788fb05074585fa0c41e1a928734aa3d3a12b0f2ed4ec3)))
(br 130
(br 105
(k 6 9 0xd18e9ae8991351cbc23f3b9f90f5989b44df32515e26d72448d10a33e91f257cc6c52dae0f6b95186bc6d5e4b5214944ca96610fa58ce53707)
(k 7 12 0xcd1d2af1ae8d9e6f9044ba55e2cd460d157c6cb33993f23687c1d9a3a606123253a57617651c7492b348197640cbb8d8d12ede69cbe45da1e81acea29b1ee8197614f3b0fb1c59a4da8ce99f9035988b09fa15724d99aa30711f49d93689246720fa6b9c59aaf83c6435ce941d3e5d8bb2e5661ae48a2c83ba48c89d1c49192bcd5ec5))
(br 134
(br 131
(k 5 8 0x589473933494a63030cd5390f6187da6d4630cd157c6461845bc55ec509b81946ef)
(br 124
(k 6 9 0x51c4c51c9c629de344fb3142653626576b593cbc519ee5d98a7787918628d3657ad41cd1e3bc9b51cb64f2515e17e519769105898e8f4eb0caf9385794673185271222454558aed371b)
(k 7 11 0x12747c9426ca724eaf24e7798abb4c92756cbc5f9469393649c9b24aef669861dea315a49d193bd472f1277d91377c9662464c51472708ec0d469b0bb53b0c3a606d7a69ec23cbb2be4e3ece98c82bd2a206d72ed6a991035a95e5dba5361ee7dab58a0995dcbc639772577a242be4e78830e5f277d853d462565e2d5d29b81893a8ddeb3)))
(br 128
(k 7 13 0xa39d8f393c64988e993c3c1ee4e15ee94d8ef1aed38384d8b351c9e33250af28dee1275189b47bde4a15e3bd4e599865b166539ec56a328b119458ef3da8c7b8b31ed469b9793b52d2109b51c0e0e49dd31d)
(br 124
(k 7 10 0x27a98c7492962819de0b34c64aaf09526caf92b5c68c75a61868b34c90abd8b0709b2bd5a34c891322d546d110a4d8c777ab422caf56b163a0f32b55ec53bc2d5365789b18e779f546d30d3236c747895bcd1b5791b1ed4634caf4dc9e4b13)
(k 7 11 0x66c0c57c1c17662844abcb3112bb4dbce1f250c583c742ed3626dee46ca31451a29566abe0e0bba2b360628c44aec4d94e5db0c51b35f719029e32779ec97b143bc93cbd5a74c761e0ad48c74989198d853c65d2cd818c32bc51632cd13b5199a6188da771957cb60ef1))))))
(br 46
(br 130
(br 107
(k 6 11 0x4648cbf44fd4e0fa38c1c689f6891cd3f1b1fa5991948444c6d3f0314e62aec8d8b38f91e46d3ed31e63cd667c88f27262a327ea2c79a0e0eaf)
(k 7 12 0x2028f2fc34df2a3232a707ca8d1e5fa4444851a8b0b232f3598f30c592a8b1b11641841916c579c4df211242cbb3ea7c0fa632d8968f1224668a8b23242de68383abc4f94e1e6830a327cfa1d28da7df6538ab28c51a7ca79d9ee7e146a70e941abe0e1e657a248395e9121566b91138d91b43d4e5d8d1051c64fa14653c65f629c548e2a3869ec419165395e5da267e23321344bb0d14651641abe0ecd))
(br 146
(br 124
(k 7 11 0x4b4c786a368f07b86a36bf18a3bd270c58d8d14c64e798682dd2c41aec47b4c58a625dbf44787945b160eaf0bf21a8da3caf93883a74af628a708f38ac4a0a55fac312786862abc57b4e0ed70b530c8db1d1e5184a9064798d5e11e1e516af628c728c0e74b2dabdde0a341abda713)
(k 7 11 0x17655b3447912af226f719afb0892cd5f0b07b156b39398a35c85b34a8c9df68389114e5d92d51b343ca5aaf77c3448a82465512c428e4f419f84f95e91066a3d5e61972b11af418385c88b618a727dae1630f41d0b57df485d0662fd15650519232bf59839a7ca731c49e3285a8cd35c90731cf743c558274e68f59c9d8622c83b4daf01))
(br 134
(k 7 12 0x30e4f494847d841a748f245872d15a2bca383cc442cef328c378893c65210f629d273bd3283cc6ca8522625a41cf978d3d5e4852d6b8839fb2d24f1961a54242a730d311f63c5875918678d34f635ca7abc29d7657b0e0e3ecaf35cc359898cb420e8b57986f17cd14225a2176993ec57b45ae41c458f641a749511641a6457a3d86c5)
(br 126
(k 7 11 0x3a46b89161c642e4c335e32850bf6b8bf7d8bf23d865388f3284e93e8310398a0e8f7489109f1f6a341c1c429227b5cd146b9723a4619ae93d2493c065a17eb92bc48a4ea0a0e2bd82c38ca5408caa5164ccc445977416b8f146531579311524a8f14ec6586c5)
(k 7 12 0x83cc442d0790ba41edd283c648190f11f1308b57987077884eb0ce98c82be43070bf4591e1e6831e656a2d5f137ccf44a99a19af387857c660e22cd1042d1945abcc3a2845906af4ac1de230cd77c8b9116d730c619ae18251d964e952d6032d)))))
(br 37
(br 130
(br 131
(k 7 10 0xd36b91eb30ce2f87d19ab58791e9b28c4651628d723f51943c45a3d9a4fc4850a38c3d36a71462457628d723f5190fa48512bb66921344279c438cfdae9f03a50d34a8c2c4d28f4185999c59a8c46a3cf21a258a969f14b59a3c86a7685a0c272e92870d538cd5aa6c345192168cc368a235ae35d1966a2ce2af)
(br 124
(k 5 9 0x4d8af6291351c946888f4d8234fabf14e63a3e2625692a3d5f1b1ae57bcc4758a35e4afd)
(br 89
(k 5 8 0x40c5ca3b0b21e26dee1a55e42d47250929e490a56929c55e6bbcc5c9ae256879c4792255ee9)
(k 7 14 0x10313e22c489ed2b5fc6c8e94f0f21ebb1363354e27dae1ae35e4a717e8d77988ea0cd723a9b7486ba7c8c8539f719496a2a0bf42831b6b8af2ee3ae915ef3448a31fa749469b1362fd4647ce93f53e53ae41391c4fb193ec419192a54e38c363679853bedfa1467126e4acd0d34f94e1a69f1faa74eb5cf73f))))
(br 126
(br 97
(k 7 9 0x2743baac3361e47d0f2fa6c3361e468cd3a50aa70cd3a506af1311ed1a1ed220f638c6d16bf0714359a7487cc943a90ae920e1d5f30d58a3c2ed4e1770d839253dd071220e32d58c35f243c3a55e8ca3e733dd8295)
(br 83
(k 6 10 0x5dba4a321a236695197e255624fdd2af162215d251ae474b5c2148f1ee1e27e7b2a2a0a26362549fa160ecd)
(k 7 12 0x6ba7c5f94628c9f5c9ae2ec4a91273578a30852558e9b0a09ec8a38a0e7c8911a689216629f30c940f73367e33662c74d95621a669eeab19ac7478e90831ed8eb912ad74f84f9ec989cd7efb14646c9fc7cc55f847bdc1c45dc9563314d92524b0d1465fcc51d24a8ea1e177258dd647cbdd5e1129f11e47c57c6d0daca54a58a98dafdae2a4929c49517e2153e57a259a8b)))
(br 134
(br 131
(k 6 11 0xa308b2eca398a6c1deb54f89b12a4750b190715d946ef53b344da368789b29d76c327e27e065db5c1944a9c54e1d43bcb34794b33536459c56a46ce9236716188b1d447916792168368a4aaf)
(br 116
(k 6 8 0x1a253b3481b5cc31036b9874d1a22bdee29c6bad4c316a92abe028908568844a3d6a16a711e489579036b986b3)
(br 86
(k 6 8 0x1131ee3de8a7d29c7b94551b447b97e4d95f431a2448d17cc6c6b95e136f98d84db1cbb1f277a8cacabe4e3142cd1e57a6def25)
(k 7 10 0xa5c2cc743c4a8b37d859ad5de1a258a7458abdf3271363458a2bcab2ce4ef714e35d3e3ed1e27cfb13ef7186f13d8c729c9f14e489362c4d1578951454e936514e2b161a3df31b16a6894e3be4a1a253d1485a4eb51ee77c95662d42bd6a68c6c47d367788f2bcef15e4b5de9b93c95f2a3))))
(br 124
(k 7 13 0x44c27caf90c1c1464ac7c2bda72183cb40bb589473f15f4b46c8d9761e55ec50478f34b57bbc28d5ed383863a3c22d5abf29c77a8c8f9de47a6e2725023e4f257b84da3c9f202a3818a711e538c74dab45f9dea3898316424f1034794b578ef4f9e45396a928af68a8e0f1d)
(br 128
(k 7 11 0x304e91ee5f90b49d46749d4304e9988e928cfab5276166f3304e993a540ef579a695232699dea3838e9878a32fd0f14f5c8d36b88526ca398c86160bf4aaccab106af1ee74a6c989821ccf70d23aabd668f0bf2be16a393c9428c47bdd436092709126e7e17eb32328f95bde4a08527c842164281a8e0e136639467549423c9f9090b9fa15d31d)
(br 120
(k 7 11 0x3ccad3a48d9e614ecd30dd2334519d25f89f66c2c669d30fa69ec23c9f748ad2bc9f28e1611e4fba4a381cc487857bce5a40cad10ae98eacc61877ca427cafa2c659a28ccd11ec30b33bd1e555313a5064c4328ea4ac64c545abe5b07)
(k 7 10 0x42d0713181a0f3d15e61840cf683d159b19186668f38793f1362ee322bd8b2183cb45994e55859a3d5e112af15e3baed3615e558cd4dc3dee24ec3335f628c44abe1725242608539873f18b2115e51b460f1d)))))))
(br 96
(k 6 9 0x4aa2cbb11ea3232858f728e3ab32ac5696623d1912afd53b5c7c8b52560208b809a2752d63a29c8ca55faaf11e20f2d4a9f226455a3493a5a9580874a3ca725a4a439d664a8ca55fac3)
(br 124
(br 97
(k 6 10 0x62bf40ea8322d3a4d92d21afd0af5dc1d2a7123e8510d9389d3f5164d9210d20489a32796a54c69d04ec343296b2531ac6368f)
(br 49
(k 6 8 0x116a715a5d9664fa44819a614e955d883a7ca92265fab516d70f3314adae8f341cfd2264aab66646da2af11e42858ab6ba236f32b5a221b2746df62b493a5435e4e2b576b13de4a9b)
(br 79
(k 6 9 0xaf11b929a246d5e4dc7481a0ed70c58da624951f6b8a32fc8d87983abc5fb5c9b8edac07368c6d5e6b881ab51b12558c1d373b)
(br 43
(k 7 11 0x22c598d117f2551a445988b53b5c47916af25a29c7d3287d29cfb10a51c94d18296a9b1ae26e262bca31469b8e826c8b86ab46bc1cfda988f2bca712a9b15ea39d91b48482c4de68d11643525488ad23d3644d0d57857bccad23daeb1)
(k 7 10 0x11ed711e262fd45abca99e65192d4aa6c539462edae2547d29cb507156a2d5e1c48e9a2a305d9c467839e656ac5368d1253454629cbb6b88323c839fa18b1379a2d5e23cad3cc6395f1314e57a544064a234b568a8d3669)))))
(br 89
(br 130
(k 6 8 0x42cee9928c688e928cd23dd0f21e4bdee8f4ca6c3a490bcc90a8cd248442e9628d371d4cabc4890ab910a54c774ca06d7)
(k 7 13 0x83c85192162e61e10ab9116c31a6d72aa3dc55a14a38c87d5ac9e0325051c2d035685189b7bc948394622d32b51363dcc635c9b4fa160241cc342c68a6c858f780a15d31d07da74799389b49dee0f25fc9cf71697b903a189b30d8a4042d5ee9b2ec30ce6fb939df2f4c81f64e57a3c214af7ba6c85a2d5a137031366baec61a2caf8385a9861c47957a3c3de4a40dae61a15d30d))
(br 131
(br 79
(k 5 6 0x22c8e89b2559abb07e9e4cd45b5c5d87d2d5362b4629c51643d5d4cc85b4506af)
(br 97
(k 6 8 0x4dc3c5893613c2548574cfd4ebb09e1c43f5ae992f88c9fab147a2c17719162fd4184a98a7118a7ea3d16af)
(k 7 11 0x2068f09919c8f82b4ca31254d892ac418d165f6baec46516274a35c8458c6bb669030e2bb0ad4597c19abb86bbc45898c94c70f4da9c0cd82a643351ab51d47d4d90b26c1c60a34a9cd14185a98a710e299106314b5389a485aa6799d51622c859064d92946521475175d11b2ed06414fd45cccc6af)))
(br 152
(k 7 12 0x42e3a80ab480bcc8e881a6c9f1ccbb2beaa62ba422c3b906338cd47a7c479ceaa22cc362bf442dfa31cd322ce92fe0325057a348f7488b132737e8c32ac910fb74a7c74a6c688c7619f68f3a8e915b0d2165361afda282bd1378ab4f321681ba4619162fd32fd628730fb4f8e94db1c3ee1abb0b17e90d7da2e4a5f)
(k 7 10 0x1013f5250994dc14465fa808fd15ef321445a660ad703e97285318798fa42c15254d8e90c374bf442c14405732541cec495014d8e93f52541c9c5d88d98d3e274a72b49f41899202fd1aead458992b50110b80ba5371d)))))))))
(br 55
(br 172
(br 126
(br 141
(br 146
(k 6 9 0x1df3321a262891af0710e619aec1a492721c9b30df34b21a27dae2bcef938d7b78ef8fcec6b9de2449b2bdf337)
(k 7 14 0xaf23d1f08948879abd82fb20e3889f488af60b5c93824489306ab1d439413ed361e25066f553ed5e455aead23e4fdf644861b5c94bee0eb91120fe9b2bca0b5cc38386ba5582e9132448b914e8942877a7c77a5e9fa9c48a7ead8acc435c98a9c4d8bb538914ab0e760895d922cd35cfb17648b0e5f0d))
(br 138
(br 86
(k 6 10 0x1de7dc9c51aec2ec8fa2e3a871274fd4619d7647d0f4bd1669a6c989534fcadccc506c699cee0e21e1e9393313b86a7f277dabc234539e6622bc8b488956087925682d7)
(k 7 12 0x26caf1468d08d49c46cce3a2bc879da5e13657cbc5995e990a32be7628caf93bec9da5ea786885929c426d322fc41d273ece2af48b1423e93a5e6720a8b4d8bb26ccd08b99b5d3e1ae791aec15393b13b839f73321a2eca798a032f25e79c9d5e891e66b92735e822bde21e687b0cd76084fc35cce0e87a4e4cd277dabd221866bccc2be832710d619ae57cbe0295))
(br 143
(k 7 10 0xd71f235cb93dafc27572276d304ac1e968b6bacc25522669071719d9ecfb5ca8c458b92b495518a5c3dae0ad35d1d83d2c92ceda69b10f5893921a938b99ccec5991e6b92260d2d3a2968b4db0c5acb33064a0996bacc6b986f986a0abb)
(br 135
(k 6 10 0x568d75c92d2971d74c1d010c397c344c90b312a6ad849e935b54e5e30cb315e59a2c4488960966bb998bb08f29cf22b5173141c3c8d726d3a47516b3122116b32edae2749561b069725)
(k 7 10 0xad404d709d619460b1a9ce4cd57ccc2b536578a5cbdaed319a6bc0c618c37d81af0383c967625448b145697652dae2ce03259787b4a452e5e9dc94c30af449012ed66fb93c3408b2cd0b3f978854964e0af30dd22bd8b3f0b36988726c4b51d2e0e2142449b9785dcbd2744c949989197c0498b16071d)))))
(br 119
(br 134
(k 7 11 0xad10656a8c5f91b5396651a1c23646cf6ad5f93e25ead5d815b2fa7a2f15254a7aa6a5c95469108392d4565ea3a787f2ec8da5e9fa8d4e046962bb97a642ed0197a3aa35a91b43cb30914795ad32ec40e5e93a8e4a9b18e0a7225772f0953d9131b4c8712449795b4fc718d9ed461e27f28e0ecd)
(k 7 12 0x5a9a31d43c136d31134aa8e5b0724a4960e245078e846d4e5195b1d13a47e3628da72589be426e4e2d48188799c963b0114e3c531518a728d0e2fcbb27c928fa226939ec89a4f1b24ebb5692aa34881c66283a9c4c4fa4aa8d9a202989fcb31322247166aec2d4fa4bd124a95ad31221222460f313e8f34a8389233941d5a0ce9fcbc2a9a72780a8d3715))
(br 98
(k 7 11 0x2cd15819ee8286ba2f033dc82a06b347c948b8912bc9b979157d85789b3dc35ee1c4459372f0af288e268c95f2ad1f68186195f3f2ce0ae901372757be6263dc57ccd131665dc7e0a1ae9f176b322612b2b9f89b978a78ba38a564eaf8abcc35c99b0d1622cb38184895a9b6989fba50d0f992ccc4fc842455a3ece31513e489157991356bc55f07)
(br 105
(br 131
(k 7 11 0x266954580e3254053a25a4b4aa2e96d710e0fa7b8988f967055ca8c404d7244ada59331724acfe36af1128095a4c8f14368a3c50d4a896d2c48a02f12025cce60a2647d15e891ae95089cbde2a0ab62a56c8aa074f2021c4616b9034895b4b25e87d4e4a9b)
(k 7 11 0x11309126e1af71138ac04829171c61a1a2f98988ac4d2780a8c7c89fa2e7bc7602c1095436060489367b56c3426d5b1578886a26a37ccbc3461a435157889b2e51513657a260a23c5791d89b442163b310955a89f26caf68c35f31b09f2cd1e26c4f92ad78a8897b835e2e23e1eb38284f9373b3dc5191f2727627ca3a7c5c95931b59333d91f0f80825566c109dd3d3e8f25e4750193a8df325))
(br 147
(br 138
(k 7 12 0x48c3486ab461c6c2558243495518469c486a4a9121a8dbc447d76579666bb055af90a34a8a3568a3146c12be4a12a911323889560abc5f9766b9364ad3f57ab636fb08f5994628d5e176ad0aaa34fc51976c10ada970d2ccc65698251abe5f0118e5d966224ad2646b8837d966955787d122ad202525011c5f6955187124a28caf4fe027d0cd5da2451ab43ed5e2bca359a5536f3)
(br 134
(k 7 12 0x514a28bb5aa8c2255e26c895d85ac056610a2cd2a5ac04912ed461ac7b26cbb0b357bed5b2f1f6186f1176715a895176b54485d98685186950956195e5dad5f31b17626cbb5a8952d5124044dc0d66e911e2bc2bd324daed12264a33d85d95efb15f015982ccc331c734e8734da3c96ab45da8df325)
(k 7 11 0xb32ecf73ec5d966518b34dc0d1d1033d966f10b34aa3a1866b9669d0915f9665dab456abc4a89ca3ac138a8c81a6e4af90851827cad5e6146598a35da14b5978bb15f3113a57be45190a5a89925f1d4e95eb31764bc7d8e68f5995e194b551b064b01)))
(br 168
(br 77
(k 6 9 0x40ce9226f907197c044a5d24ec8927ef98dc34868389130d132d18d9010b34cb45e643c9fc6d1f74c14818f646cf72a70f0ff0321e8d90f97a06bb4492f20b1f1e70f40d6725)
(k 7 11 0x10110f98856c75f24fc38ad6032f172619f21aed1828579c4d10e2618ad1c5227b20a5aa261b1b21a82ba4788d74ee1a4960221ef140c81a1f01988cd2e4c39f8f740c9292581c348b85acbe3a21f3192c04748e99fc151223b0160840ce295097abe268f9aed11af014c4518c3186d18dc35f27f))
(br 130
(k 6 10 0x1471f3dd031670f3cc87ba44ddf31b13b66a1e1fca322c48532485251af2d38922afa5c1c4c8710e2f13360e124991c4cd2ede6112b307f2d5e2819c5d33f)
(k 7 10 0x1011014c8f156c74978b18388928e7246d3f1e3074cc340e92b47178c1e5a103838c38dcec52dae28d0348cbe1a950f187a06475f22072f8091f252e9276475392edf31b1ee52e0240606265772f86ad454e1e25f0f808fb3dd078691b3dc7ba36732edf253d0f122339161aef94053b0723a809225dcbe0725))))))))
(br 181
(br 142
(br 77
(br 159
(k 7 12 0xbb3f42b5f27ec6cf31161853d5784b48d2d4e34b69c1c698bb33857878a2d66f3388af116b318a3ea02bb4cc1469bdc3bce225a544a271799322bc677eb345391646cbcc3c66c1d5e11278c3d0540576e91158f90543486be636a3)
(k 7 12 0x15f0711541cf9578f97bd3c9c9391fb31a5c3c1fb31879f222caf34e0f1b1ee4c4f715a74aeca3a5c7c5791f0e93355f073dd3e1471f5991b77cec3f5763e49099b07578449f2fd3be36264fd18a7ebe5ef372362ecee1847ea03311fa80c542b4c266c1c244bb388af2ed322ecf756946f9458bb0ce3c5153eb4dde2ecd32bd672f))
(br 119
(k 6 10 0x2363d9324eafc9f0669ecfea71a6b3086a7ca766aec09b92d22f98d87ca45762073f2074f07d7cc4cf6a3)
(br 105
(k 6 9 0x10145ab4bb12f2e53a40d0740497b5d32b30917e95a2ec6b2cd32af2367ea421ecc57ba7c2cc7753e2e3e50d8d9153e626a3)
(br 98
(k 6 10 0x1223dc98923035f96621c7ea4576ad10359a7481a4240c81bf57e3f4f97b9d29f1ee748f7274917e8e92741c5165da45e6091a59ac4865a56a2e0eaf)
(br 126
(br 63
(k 6 9 0x9f2fc334d74f8731ac8b256bb57a242753e51986b912228d0e454f12ed5e6bab48d93e4c5f235e0612c669ecc39f81cc892cafe56a7)
(k 7 13 0x8d1c53e296713053a18497a628d1dd322ecaf17e9f48d244492f2fcf756be42be0a749ef2b1513889f07144abcb3182a7166a38c86ba2c60a0e873dc9ba3ea356859d4459bc57227e59bc451b05d23a4458d6f780dec4f8712bca35f88d10b31202d711a4c90ae9538af29c48a7ca35c8a317e911ee1e4c174abc4f8bf45b5d5a2b))
(k 7 11 0x414207314cc045195af91ee7890d2260a2b4af7cc6c98a0a4fe0215ed77cbcc146b580b044c95a2e44065e2e4c39fa9c6bab4f62b4f725f0113305448688a797a6453bcca310aad7c87bc05827f18227e81acc799d2af4e860cac428e61d2f740cfe7b1d260aed4e41cf31ee87ba53e27f0140cf72cc999ee81b054719))))))
(br 130
(br 77
(k 7 10 0x10743c8dcdc3e5158988b87d3c43e9f1f20e2be262ee3e4b53987d4c5790747d673b2365d96748489d4e2a404a4c3cd3838bb17657b5df21aeaf2ed672f08399d165c91947c8abcc839ef014e48da3ebb9d8f32ee8a273191e72d28290a4a8c9f59b3f)
(k 7 15 0x6199b3f15e6bbe430caf9f897c4cd77c9fc20ec34e88b1ae81a75661ccf70c32e4d78d9ee9f9fc42aed4e35cf30bb9fba55e2c6cd15f152cd47190911e2388714e922f326687a5a4eba55ec50b3798414ad065d8c5489193a68a0e262a7443d62950af4aa458641cb35c889146b9668579c446d324ed044555e916bbf4518a35c8838952665eb36b86bc6c35c1d5ed3))
(br 124
(k 7 10 0x1a7070bb588ef0e6fd51c6c7e8d33164224a22662fd8d895bccd325efd8aabc41d1b4d9076284e9230d3148a848cb61a957eb0c99a061672f69a1a2ee3e12581976c512f264955993ed38b89f50469cf4799fa69a5469cbe2ad71e626caf568c722c8fa8d2f1a6638a77794597c6e1a2bc63bbc28e5ed38a83ccad57b145198eef13651b4e4b13)
(br 160
(br 126
(k 7 10 0x6bd2d0318a66860c95ae13643c944f936c598c3c182d7928ad226631b2569fa8a2729d2544a98a9161848d14c5988c118a89245ae2541ae7d99d368966c646692f989312634b28a6b88998cbc2a69fa6d12cdb78fb30cd70919789151cc60315)
(k 7 13 0x43d0304fdef0f92a6c89a0ec505789f242af629a70796bc43dcfb40e4a40cfb66c646989b34e264c42ee7e9b20ed33be4b0107d57913518a72ccaf28cf315ec14a89f29ca33f879a2451a453615f0720efb0af2cd2a89bcd8a15ead1af03405a6264a314e51c4c5d94679b35df15))
(br 166
(k 7 11 0xfb3c5011decd2067d8d380b5c4d826e630f929077894523687cc63226325808c335ccd8a8b930cd733487947317ebcc7891b3ec13b2566c0e32464779038cc96022bc45e02d31075794666c662a1d23c63683b0c81b5e1a21b1f20619a852554e47d3f61c6478a3280c55fb3b)
(br 139
(k 5 9 0x14e2b58e3bd4628da73141c788d380ae480a1a62892c0cbb8c9a6d724a8685dc35decd)
(br 151
(br 184
(k 6 8 0xf118b1922701272598d33bcc5988d383c3425b3baa89162a8a55545132c598bf48398a699194e53109b98c05fa28c5387d51c4c5db35df15)
(k 7 12 0xaf2029b5690151c543584e922c34587124537071a23ed0790a02b31fa404fd618fd405aec11ae22c1adfaaf48844c64ef5385cbf53a1facd22aaf206808ef8ac4d4610d89a628b1fa9d2423be6228c732ee027d2027e9d23f59a778e95da24569fa3dc51c064a914d94443e4a3be027e85dcfd072cc629df31869012622b626d30339767d98bbe2a991e23ed078c8459a7071df3186939465fab1))
(k 7 9 0x11913189a4b0124a3be32fd08db367e5991b98c34404a3335fb150b38189fa9cfe3f525454456931957c1c909074b63241e022cd312070786898c6c9fc6455632316631f7e8f30fe4295f070af839e6c534c4050e518692452a66bf62b71))))))))
(br 157
(br 126
(br 128
(k 4 7 0x9792b1910383c944a826582b3978915195f15)
(k 7 12 0x6695f311365998649d5e7120eb115ec10669ecb37888cacd62494c59886bc658211b98a24538f74f9ec4555ec11a63cd5eb31ddbc61a2a26cf11254dac456a44da13e4d9844d972f11464fa44f60af86bed252a3052648da323362b41448579af1909551c55824644c96213287388d74a9548f8b192871186b18cd142bd32749621329b51cc48f8b18cae566671253ee328d8914c61b2d))
(br 130
(k 7 11 0x133176929558d9d222e8da2525147199c89b315e73f20209134632a3978555a3198d8c579c5440d193148bb4e4a09b80a8e5e233037488aabde6b319a46de216268c6c589a280a8c68a02af8c878abd8b07)
(br 138
(k 6 9 0x29aaac6c57c1c13ed726da646d0727ea33063303232314d79284fe32af83bec90838abc57b046095f218c82e8e2af62bcc5d9825195e15ea34bcf3938af23cc128da701)
(br 134
(k 7 11 0x4946995f2f0ad23c4d9df1b3485a95f27202f71df1b4ca243be4e30c51b367e0ef4c9472f4951b9884f94e5196a691036ba669a7b15e2647b23e4a1370374857becef40e5e14f4fe064be029b51acc334d7819193354646d393c55f07)
(k 6 10 0x13f49e32fb098a327b66819d665da6c609363064ed792c0c8d8cd81c1c44c3db360631457c64464c557cb60ef11078991341d2a5a8d326c9389f2cca369c5c99a4e81c6481c1e4b01)))))
(br 151
(br 93
(k 7 12 0x71304809fa3f53149e1aad07ea2a82a2493acd5e66886be50118b0511b4355a4150d40566fd6ba6486a2a66a8c7ea8a4647ea358621a9920a7ea259a4644491afd6ba9c5688b4c8829d24560299202ad3687108ac9e02990651561aad7c8e921e80a1aad0ce41515435012a88aa1a80cc5169915a2d4e24050d415327d59866bf4e91c44c62a48432cc61a8288296a4180a65129b)
(br 77
(br 128
(k 5 6 0x12154d033ec2ccd7878f954c51d264f5b0b6c3dae15f25456622ccf94564f4b)
(br 51
(k 6 9 0xef20e454892ce1f5340ca9bec989127ca7e3e5033bec71b1faa7a624c5e243482c6d0f6694f1fa77cc62a13d7cc550f1de59c364f5b)
(k 7 12 0x1663d9330f0cd4cbcc3f532d711992a44929312461aad0fd3e51534525388f31f27ea1ad74c8fd49422e630d568ec488e92ce1e22c5b6b6a9abdae2bc57be5e63cc66c3c38b5c914795b3ccd7244f624459bcd4620efd1230d3e486a26f156cb438857946713a889264518fe579c5e6162730b3154e2af6b8f943462bc55a132af21aad28d227d)))
(br 125
(k 5 7 0x7ea8ccd1eec311b7ea32af0a78d87ea328b57b5c5693a619662cd5e2b48c9f2f318259c054727)
(br 141
(k 6 11 0x2fc4aa1aa320a98879a8ca78a8434d151a44ad7cc4c538489e67b51b343f54ed70c18c898be42b48998bf6824647cb4da2af21a0f644c660a26286a9dfac3)
(k 7 11 0x10d4550f2e451b348aa1f310fd8790f455a6d721f1315a405662445cc0547270ad2462622b016199a2033315d7e95f0f6ba2c30cfe35c53966c37e9de0a32be4a2bca380c5457986519670d938af30cd73583895ac53347e922c318a698ad7eb5d174b)))))
(br 139
(k 6 8 0xbf28c79a0e29c3da8eb713202828c73dd277dae4539071df1b4f9070e28dce5467991b1e6895db344cd3e40d2718a8bad883a7d277d89f8d8c12b4495f24960282a6576d7)
(br 148
(br 61
(k 6 9 0x3e50d9c9417e91b3f487ba6b72719a5f927778c320ab93361f3307ba464e2b6fd414fb5c88dddc9b49c7ed8d9a26d873f24e335053a61e49df617266c3e663e50715a87d6e274f)
(br 97
(k 5 8 0xfd7c8af8396646d0743d829510f4fe365da9c8387e9d33f33887a2d1e9b)
(k 7 14 0x52cb1ab69999c3361e898c193a3c3064ea30569b4c13e6971b26e43cd3a7c1c4789fabe0e4947da069fba43391f49d1efd10f3f4ef98ab69389b49e7f1b0fb4194f4fd37073693f2bcb935c4e4fd51c9d6628c8a91b7eabc7d8e9255fad760e0c898bb4fd3326e8787dba64f5b3383a6274b15a3f6b7274789b3ec6bd6e0e15e6ba4f5b03bcfb31368af7c9834b1362bd273ecfe3663)))
(br 160
(br 126
(k 7 10 0x14b0fb98a6e19b5b2ec669aefb99c643ee6e19a893146ba56671515392892d2dae66866d6c3064a80d2e630f13f8ca2a28ce95d9634fd157d915a5c9c4dd9a292fb554e99393749c5fc0dae132e926e4393ead06bafe929fa26631b)
(br 138
(k 7 11 0x29c9f0fe9b116698d349cef8d889a246b9e49192a3c1672719c794a9134c4cd4482eabd22f309b3e8809e7271e7133352a20279c643ea367991392bbd22a314630cd71ae799f7274ab0457901898808faa31e6cd07f5394713778555f72546c4492af31e7019398a99)
(k 6 10 0x3a51911962cf441d361de2b5a644d8b07788d37c898a0f1380cb48c9531773f4d95b4fd53629ee49df616653cf69b818d749c34cc5579866bc1c122ef3157e104913ec4df21df0f49e0325)))
(br 166
(k 7 11 0xcdc6c51521839458dabc8f8af838fd8db0c818d11c4b14860e8fb5c1af254f4a38a8a5a3c5aa8e1a4945d92ac324af78dc9c24b0f20ef126e93c6498a368cbf48ca4b01090a549b2464e6b99b151c86b95f0746c8f93d93c55f2f3)
(k 7 10 0xfd132f3099798e93cccd9f9b419dfa7491e0bb3e99a9979a2435e3e136b935e1eb304955ec534e962bc33b0ccd272d740516232af7d89f99c4fe42789f487c05370711e49d135186bc0c6bc7d1309b4783ea430151c9e4a21b271866b9315dc7dfa23f0524f151164dc4de6133a2abc7ea7e57b0cd74846bc7c57c4e0ef9)))))))))
(br 172
(br 46
(br 130
(br 131
(k 7 12 0xa30d74e63690abc5c9ae4851b579fc6191f6b821e914ab0c2965b488af38b5e4a30ca0b5dd224a7d986913c572fd13e5d89d1e69557b147988b6195e22444b0d76a903fa8d7217645a96b36b8a1a7f3913fa093268b5c6bd2c4caed5ed3)
(br 89
(k 5 10 0xc335c7340cf728c87abc749e6c50d792b4c0891c4b948c961e244928e2d727e78ae63efd)
(br 124
(k 6 9 0xa720279922a30a39287dcac69a8e3624b1b7e9252369288322e26c579abc24a689fc8f8d9fa11b3fa9c4a91b494389e32b62abde6c30d329e06799fad7)
(k 7 12 0x69c4c81a67170fd544d1538b9272d755c3c8797e43cbf669ae23c7f61c6c8d93e35e1ebb08b2edae6195e153214291f7e854976c3236af74845a7c6baac8da42af18657aede6122ab2063f8fd63a7c3fa9ca19f68fa8c28df668a1acd1d247d0f7e89d79b0c749e647dfad73dcfc9ea0227caf3f46189f6b92b57bcd8b15))))
(br 138
(br 98
(k 6 9 0x15a4c9e4568a96b9e61fad72b4599564f89557bccc22b49f264a34115a41c4abcc5692f79a2d5e2a586f1)
(br 119
(k 7 10 0x56afcbb07b5f91e43a8c5dacc1e64aab14e558a3418a77988f28c639563054687568bf10ea32ad231324e8d8c123e560fa3055a793c6522970749489254839768dab682304598fb4111b3ecc5e6af0a798840d4652e0e79cc4fa4bd3114e1ad5e5dd0512cd)
(br 105
(k 5 6 0x202a32b4255fa1f483a5483ab5e2af0b52ad1e3f5014f89ea03412d52ad7)
(br 126
(k 5 7 0x10622d1e3c566910913c84caccaf789c415e53cc4f214957c9682891ae93a4a35e022bde295)
(k 7 13 0xf129c2fde23ed073ce627d2067da0e2ade689044cb6f33ee821171378ab48da1e45d0f568a911b3055e95176a30f14792551ab5f223ca32bc1ae8f549461c55f1b0b54ab046391e5f9ae10692d055ead7d89924428caf929f4495768908f598d72ccfb3c4835795635c398e23fabd6a9508f1fd226b87f20d5ead7982ed325aa7f2f0b53fa7ef30a35ab060327)))))
(br 126
(br 146
(k 7 11 0xcd2e487a1aaf12f49e1a23ca72e61e1c4a327cb9214f62aca72bd13311012bc2be7697a441e6768fb5e1a1e4245ae5c95b0f245d2e632f18657889255234187acc1e71b57879c6d866bbe4a08c30912c676af9c92f5061e8084593a21c8b4aaccaf0fe1c51657a7daf07)
(k 7 10 0x7dae4c309531516d718abb12d4ac3c6b8d77d81ecf91866bc1cc1a4a565a0d74fb16631b252978989e32f167294c8bb3348db5d4e4bc489af297d84892b271ae1fc8f93a3f3b20208b6b976c5988c578cbd870d))
(br 134
(k 7 11 0x4ee0e30df234cef41e1e214cd0b329e76d7818628f4cd1071aef92cd6229da285be9944292b2630f35e4a1f283b5d8a791667ca0e236f941d2a34d272ccfb1df3113b77c1c49da212a8f34d62f992cb441cad8b859a6438a458645ca29f4d112741b0d0a4bcf9227174a841cad68abc4eb0d8af1)
(br 146
(k 7 13 0x17657cc4b30892ce1ef718a166f393bec44939988d759c0c0fec34482160687a4e7799c8b22ed398887d0434daeb5598d383c048d8bf2ec47acc77a8e2e24453bcc628a393ab6263dd1b01cd1f2b3cd014ec9cc56193924462ab446dde12a4ed058af302dd2de65da726993962c1d5e40c568b34e8ad3cc6357c9c4f90757b142ccaf83b4daef9)
(k 6 8 0xe920e22e2be26ad27df33d05c8af568af2ec5db4d2b0778895182255e6c3059bccd34ab5c1aed34ac1df32d))))))
(br 96
(br 126
(k 6 9 0x23aad0ad4c6368f99444857a8c8756c5435c3ca1d5a1953a10f1e566712b5221dea9abd132511543d1b49d5e46d150e725236f31671f6b87b266526368f9cd8695)
(br 138
(k 6 12 0x950fa7dab45595f0107d16653cc35796a95146ad7c8b32ac4492aaf7d8511468d15e51ad60327087599560ff0151b4c2cca33e83ea8c44aac3e4f33ea9e26404ad2245aa555eef)
(k 7 12 0x1af031ee83c744f51f4a834e9e958384696ad18e91b1af031ee7f07d2d6265791f1a261a3caf3888f35c5596b133fc9c488d73fb4c578951569189bbe4af924e9d82d51ea18fec30b54a8d34eb5e2e11f031a73349c5391a8508f939e62bca3a1ad63b01)))
(br 131
(br 79
(k 7 11 0x2e48e9c47789d7ec9448c54748af3888b24a911767d4d8897ec14488fe5d88957b145191d4153626cfd6687f1fa8b6ba141c5160aa7157830a243ed5e7119a1c5ae857e838abdde830852561a296718290d0f19691786a547ca3b250952b4c23ec55de35c6b91235d5a8b08b6b91557bedfa7911d335161fc56882cfd3338a2dae0e25687162a2c1c62afb57889254a32143155e40531214c58e9c5768d)
(br 87
(br 70
(k 6 10 0x832243f90d3489fbf54311e98bbc5da3b0d38a9c0e2fd41bec47b0c334e23a4952b48e9318aa1a717e8869c58a8b)
(k 7 12 0xc550c8aa4b533bc358ef479e4689fc12afd9f891255de8318a4e50d7ea2c1fa699df2d4a98a54d213364a19a718289fbf4ef8aa244892a23cad4189126c4a9864ed4b68a3c7e98a8b3889125462a2cf2631221de833884a9c4514e25155a79598d30fd928d38ad4c1f280d2e4a8abbd1287))
(br 83
(k 7 11 0x14b26c4351a1dd3620298cfdfa8508e99a714789fa6d4b09b335061f48d8ec6ddea308e9c56d23a989394753142c3d3613f7490f1d335fa8b12a214897e90f05b4be8534cfd360e242c3d1a112cd77aec069418a27d2748ba7e859c828cd29b0d24753b38b361a0f69b2e48710587976cd4490d22a66a251a7f)
(k 7 12 0x21cd756aec699162e4d73b869a550e52cc347acca5a0611e6921d1643c7dcfd1b2747f0fe47a2dae17d1b11e33c3d8610e851fc21d0a3f9f42b5628b69824a67589dc8f81964a7187a1c7f5da6c5987d2cdde0d230a6ccd11d8da969cae4fe26d1ea3))))
(br 138
(br 126
(k 7 10 0x28c5f9469110a17e9f24eaf48b14428c23488b15e5fbed2222c57becf2ad05593e5f0e63caccc24951b13ea7ccd1f07b619411e5f72748a544ee4a999f624efb24f25a08579af3315f27808cd08d3391e870a766867184579567943cce62891565193e1449d9e64a26292c3d1b47c8099a5788d6b8d78fccd164fc3bd3f98c6d4e0af99a4e9fca435c9f8198e4055f3b415f671)
(br 121
(k 7 12 0x43d1b4fc335133e9173895aa902290b2510147ad4e20fe5da6ca33e85da6c3f8f2ab0e292abd1211e7928d5a28cb32bc57a0c5788f599e41c69e44aac23cc63f8d72bce2b54ac9c548bb4d8bb5986ba2c7f5587108f22d5a7924a53ce29557b143e85a9f53644ccd448559674115f014a855c5c5995628c7957c94599f522ef)
(br 141
(k 7 11 0x1ae61a3c9f2bc4fa3e9fb4c4aa62788a92bd224c448a5546224c5254f14c50a1e248be4fb5687dd2427e067cc9478c353138d7c31445cc348c345fab5f210a38aa4af11e5f95ead7dc9c5049f3e96a5790d538911f47ca548bc354624a7d4355aef)
(k 6 10 0x20622e7122e9177c350122ea08911c5f244e02ad1f28187da3c7ccb41c4ad7dabe4e2828b1e4af15efb1af03629a61f4b524479256af1014a8af48a8c89ab5df25))))
(br 124
(br 126
(k 6 8 0x30c496071d0d7928d74584eb142ee1a9561c7c262af9990d10b315388917e910a7b7a3e9b1223c927449272ece2af9284eb1486a55871b)
(br 121
(k 7 12 0x16b2724ef70bb2ae4a0feab1dea38e89d29ca9095968a7929a4254e25498a478793dcfeab619276bc5c2d48da6cef3163a46cf71464d89d3dd572792c4c68a864fcf723e9fc6d36548951869d26c99a368f0718dabd8b05)
(br 86
(k 6 10 0x44d2d12b1a31f18b179ca5a0fb173ec62b464e49d131a2af8dc3411b3cb458a3c42eca38bd0c1c54f1b42c7496889a6cc57b877c4caf10a9b8d8d10f35d2367ba148bcb64f25)
(br 141
(k 7 10 0x1535f41923550b58994e2c58657cac2764a628692441ea245395e619c6fa13a653158f3909d2d54e52d5e4d98f1d16a123172d61a122711228e9f64a494348c2389230d4a81c63a9b24486abda2a309526d130fe2c51e53b0e1a2ec5ddbc2c5868f1771f27e4a0824489f29ce30d14657d3e50c1c54643d7d4f313163a85)
(k 6 9 0x869c493a262d5318e9f449d0ad10c53be6650c8eb15ee35c6bb149b8189b1eeab06961a744b4689e4b586abe4e09b81c74699df130916895b4ece25da3a274af80c9d4725)))))
(br 89
(br 126
(k 7 11 0xd74a4123297d98727080a2c93c96071d20a4a53142886ca52d4a8214619e556214915dd0c0e29147a86214b15dccc3da1a2bea624e91a4d6c3b865428f71869d22ce22c44393e711868f3cd2e4b0f12a9289dc94c38686bd2c1cd86913c60b1f)
(br 116
(k 6 9 0x3dd030af928858ec3c4b468c742151e15e89216872587a6c40e2ec5057c961e4063a2742764a5aa242f8b530d1e8520278a561b27)
(k 7 11 0x2d64e2462f0d0b981a2f0520223af73bcd13ec21e4e6bc5e1aad0af939272571d7b89d8c549c9b8ea3e062770327727778af1ee8195ec508587a069b13647da6a3828af3bc9b0955793a26c4d9c56b2724ea30af93ab426c8ba3b2747a1e8580c944c50a4a8297252164f1d80857cac7b9771f24a909254dc3e0af3)))
(br 68
(br 126
(k 6 9 0x46c4c4a73ee1a13f2521a98a7ea78dcec40d5392821cc73140d3f8dd044fe368fc14578ab2665da7cc243d1b20a2ad0b3f263034591b3bc429ee8dcfd4f1d)
(br 130
(k 7 9 0x4d99af740c4dc3c24a7292861c3496a43490cd5395ed13892515f86ce49c8a923e7da6e433f42c6c1fe367b97654e1e26cab2ec3ece2af9fbcc4ac61c5e3699a0614f1325ad7879394b45d8fec321e8dabc4dc767ee9)
(k 7 11 0x8bbdc7ba4efb137031ef1d1d21764da14899eeb579826dd30f1ee81c74176c321e7bd0d273f927779a71792c04879277d8af7791d4edee2ae060e26899477b1440cef8ead44f8a77b89f7da163611796bbc93bec42bdd5a16a713450323a2d4af93c05d30d)))
(br 61
(br 166
(k 7 11 0x10f40c8e8f32e4e987bc44cc6b9370343e4b0110a05f93e91a49df1b62848ca52afd0e249c53e06778fb2d64f3b061929a2539035ac75362544f94e852d44a93a5a9c5ae12a215eea72a5861ee5f92b1b3f45d846bdd8e1ee7dc9d7ead13e5fa8d230d)
(br 152
(k 7 9 0xfb40c214f3136e98ea06f1133749e65448b34e4b0109b3e90a22ef13ed5a2a48bab423c9b38ad44fa2622ef153a163649d4f13e27d0a4dd0c819df3b92c3423b3f429494342fc8a9121a28c9f81a164a186a926c8f85fa44855063699a7d8afd)
(k 7 11 0xe2689230d4042871d35e1aad23a345171e277c761a2e42452a689728523a7182c6c28c9b808a926e0af304dad4a7345291e2619af1786853936f10854dc3c26d0b018e8a926c9d09d22dae6187f4d9c60ae9252939018e9433ed0d8d8fb152c38f84759aa730e66fd)))
(k 6 8 0x57bbc55c0c42c0480ab4429f613f8ea160213e4dc9606e90858784da1602f30c21e41c48a919298a13f034350afd)))))))))
(br 130
(br 107
(k 7 10 0xab2068da9c9f966839f29d0b39ca645c8952e457c2e922acaf8c88aabc7e9a6ab176579a6b3b0a449693d8c85594f0f46c46d32afa4b4442e1e69c0440d222ce16254917e845abc8793f95a36a73f81852aaf2758a3f48f1760fb4b59a65a741)
(br 137
(k 6 8 0x1528b149506367f34c404a39788f20c918d919315e71515222d4e43cf357c1c246364055262848a8c41abda6f9)
(br 102
(k 5 9 0x29cbb24a29da2152912749c976a33d85da9c2ed3279abd133f12268c545797707)
(br 97
(k 7 11 0x3dd0f17212349545414abf443c79aad164bd2b57b143d90e2fd16a90838d883454c795a0229c8323c359fde618a9910730a557631c7f5c84555f193f45caa4558c25c9fd233b10d2e6428a874bf474972a98d88dcacf322a598af83a463345)
(k 6 9 0x8a9072b132bb0953985992d1e2ecfe25506f324a344fb8ca448a81c4917ec5692748913ce33450ab0915594e4e501519ee7e3cca78389d24448b4c43a8c79abd66b9)))))
(br 124
(k 7 11 0x9c88b56afca728a8aa4a4e5de405a6a31254794646ca3147255fa444ccc57985db164207d62c949298b451fb318d84ada63cd8b25898c54f4f33ec3e8d34a89562d141adde1ada662c4e2aaf18e5d8fe4045397e83c355215f2b2ec92a268abcd8a17f0d13246d3ac528247d0d96a55fac31762ecfe4b5155491349492c0c3ccada0c558a27caf4bd0d4544c5165dc7dfa15f0713f1744da6d7)
(br 160
(br 138
(k 7 13 0x1fa62c1c7e95262bec41cfb628fd3bc90bce4a8cd147d88c952fb3f485a36efb1a1e3153d28de7311a6459523bcd3518809e6a93bd4e40d0108f549de9155885ab442d06558d6ef216778ab5498af357c4c488fe2255212a4cbcd8a255fac30c534d5a548f31527dcc5120ce80bf4c534d2a2a4fd1fa54bed22d714e3ccfd3f952233033cc2ee4a4c5e6ef3e851bbda2cd)
(k 7 11 0x10b107a2aa4c50a9a2c647b8cd35cb9819132630f62c9441e7a22698c2c22c83578af3f9522bcb969c1e5af10f36b93141e264ed4f146d330c5d60669b5e4b011d28c82a4cb19a29194a85483bc6d3331629075153113a48a6259a0ec309f29d12cd09d3da0e2649159b5e4afd))
(br 166
(br 157
(k 6 12 0x22a7ecb440cfe8aad43f6361decd8b91b868c52be2af11863cd4e24aab29c334e92c53e0fe9f418835fb5e060d64550707079a54918abed5e404fb22acd2bd46206d145da719)
(k 7 11 0x20286cc478d3c92a2a8c9e2cd21a8ca02d724a8ca423f66228b2d12d80c95721123f5454552541abc8ca4abf66880cb440dd224b0346d7f192d5af0b2028aa167e8d711595abe321214f62aaf78866c3d01454fd22af1186579af19558cd494f14556a49492c8495c643f68a62a4b3124ab91fa8ab347ea0246e32d71e2809fa46cf743e32314a98ab0ca2f3))
(br 133
(k 7 12 0x454a2ae416a688faaf8ac4c5f89d578f13453e51b345264a456724065ad74c43348ab5d314f88acdc8ace42be0e60cb44555e2fc831e53e3054731438e44fc56cc57e35d662448aa3c3f4e925a2d5e454b9262cd22aaf519214c452e5a92ae43a67290a62cd1a280892ba662d74f9449c8cd908d744e4a19481a7f0d0d792a2ab515e51bc66299)
(br 151
(br 88
(k 4 6 0xf126283c643bcd3838ef98c3486a3292972fd)
(br 76
(k 5 8 0x5d9ae80c9422c90aee0e194c527e87d0cef98c3492bf433531779a715)
(br 40
(k 6 9 0x1ae579f68f15e8b1723f55ea3059bf53ac30b930d522246ba154e334852454643cb93349135d3a7b0cd35c669af4b458d7479312e51215b15232a5c95221e27eb0c80b5d0aab)
(k 7 13 0x8aabca7122b316a3ca2c59982a30fc5d966455463330c2cc89304ca11556a2c8a9e2bb3ca1c35ccd0a380ae531328d72e45ca9c9d28cf22a56a7b1fa78a023f50125b0f21e80c850d9f982988ef3f47715e66a8e2aab08f22aa39d860a549123c8b618609942451645576794386bacd313045692a34cef478ee51c555639))))
(k 7 11 0x4ccc480845a9c9f28e327d21a8aa449694f4064ab907f3be4a4b5e20bb77cc61a8ab3440cfe5498a69a2a4c61a50cd38090f40e32d71f681898b164a788fb41e321a713232779a72580849492944f73f2cc3c4ef8dcc4619ae3bd7707868a72651b12258a032509f2bdd22448358c65fa28cfb14657c648ca02fd1194c4fd405ae578af51b4e2b3b))))))))))))))))
(br 121
(br 87
(br 125
(br 147
(br 154
(k 7 10 0x4c50b2624fe42e90a50953a5023cace16f124a8f8f14c61e2632f85bf4909314855a11aa3628cd071499e4a35c8c342d41167564e29ebc5214ac54484e929f2f989214bce99f84c88d5686938a543a8991d45ca0682468954b5410de8d34a8e2b01)
(br 145
(k 7 11 0x1075572c84242959ebe4fd07166c047e8b3485cb191f2404526ce8d18e59a7e1660ceb9a69becf41060d9e929ebe52a04ca54b9a08e3490e3016682aa544ab044aa64ad0ad4d86f4c955594aaa334d4a9a4f9071304ad27873638953ba364315)
(br 172
(k 7 11 0x14a59c94126505370772c849694b1bc7992be4928e5989414bd3f8dbf49ea4b010fa494e23c4c13c8f12d480901494df3b348c5224478de3069a956192514a48a8c969e25aa54a4a4a797c879242890c53c906950fd4a8399069560956810f29f9669308356925083a49552a2558a5d132488ad314f2134599e67a244895d9be8315)
(br 82
(k 6 9 0x4f5651bc3a4e61718c974dec329296a4a9ebe480931495f2669d30b262335e2304a38c9d34d232236809be7e17c809bd661e32d1f325044976931927e7cc04ef2f)
(br 73
(br 124
(k 5 8 0x27aa7a972b25e4aacc52d3d92a36858406ce954853d8acfc8a8713164a79)
(k 7 12 0x27a9099b15232909193f5664067f2f078a032f96a428ac2c166572c63228c9fd2ccd232a4a4b218a91905b90acc78a373f9788ad2c7293b52e2a454e59fc8617651e2112b5166f108d3895a44972e59088f8c895a7ea3334585558592b23c4a9733f46c862a4552f7ed342562a1e69639562405156688cb95d20fae51731590890a2b67236264ad2d85b478cd7eacc7891b7e9252e4958acfefb41))
(br 64
(k 7 10 0x25f3d232232e597cb405d61a0c9ea92731be77150235d25cb964225525314b58c8832acb51214a99a51a34465214ab0e2b4d121465159d8fd232e59792d0c18cb9462bf49fc949f946669252e64315a09250e9224b972c84fd0b3bf52a9298b191194a99a1c466a249511ab990c569b7d)
(k 7 10 0x30c7ea7f6513d3a6328a87122642245874d14d8c94d9085d224ee12a4c9f4895992146e7f2f11a4482262b21269151dcb35d859cbccd7e872c84fd12b159fd044953f13d8ad352a1124ad36421f48946e5ef9)))))))
(br 107
(br 138
(k 7 13 0x2344cdfa85d2408d1c52b33afa16f9246236673503c9c58a22279335725252b2b14342e921364f9274390c1c388712028da684996e46535252b44ab045d0aca47494052a2359a24749829c6be1c4f915a2ed058a5044688925682cd415fa40498d066b3f)
(k 7 11 0x5498b25153212430b26a9f92a2952f141235064dcfd0b66c0466a36254b13365a15325334ae99b2d266556872183c44808e213662c1d3f92a220b9a1c1c3088316293669373f90838d3ca50e226a71419373f8dc144ae22306368289894b19131292c139c6e5e262528a0a5f3144c6d9afd))
(br 131
(br 140
(k 6 9 0x22296d2cf11025292624d3e2cf6352cdf151218a9234bc74d05cb31091c855226260a94938a9e224ca548ca9c453e14b9da4626e677f1115066691dbcdf45)
(br 98
(k 5 8 0x4b420493174568ba6fa0c549ea8a9194599a5b112227c93f3e4f325)
(k 7 11 0x10528297a1f2d05dcfdf32527ea9a5e2d73f4be8a28a8d4152f66c84a2a7699c444b6224c44152688d14a28932edca829c44bc9fa28954bd9a9b908b513d4c4d21e53e7113149931486228d8ad0c7291114590ab490a22e9969213a60a20a66a362a0e2b13350501fd4d21889964aa913112f7cc947cc465a4fc2ab2f4fd27450ca419273190921494a58b5a0cb99fcc62b0b)))
(br 99
(k 7 11 0x710e2831532120a14582a0d5224a98a02fd66c6c4d5170b06f16d2a414514de5151a953351615a4abf4c51319aa3546292a2a628d0dec528251949829414059aaca62fd27a9893146cd5071512522a956184a94a4952d48512731fa9aa0d9a444f12c43f5120e2c347906cd0de88ba6630f)
(br 135
(k 6 10 0x1591fa88896a6a90a54b98ab3459cc4748529e4e94483f51295494e90fd44cc59a7724a02bd5e6a7924a72ba4929cab124a1bc8d7285d9acbe62a7)
(k 7 12 0x9b20c62905455724aaac91a6b2f18a4492a45491234895c895398b92553508d5c92b114d95ca492a22a956684ac548ad6444cd43162a828c18ca944aa6711a289520a8aa242947ea252acd246749193f5114558a484c53a549449114d45d2228cc8c90a2289222a522a88b052b4513548d114d8cd22b4944cc6ae77))))))
(br 85
(br 107
(br 90
(k 6 9 0x42c8cc548a93f929d20e3154a88aa73193a5130504dc748d27e4612738b362a23d4a16e8916e8112f48d9a29691c8440c14cd8e9c67f01)
(br 69
(k 7 10 0x22457515335fa45616205111031562869195528f1417ea22504953162a1112062ac582885a9489456325d20288913446629f9257c9593352f44e2a04d4965f158c921494979494069f1520292be60a71)
(k 7 10 0x48c4885d4ac544abe422ac52e889a43275ba242447498a891f295888894d4a5256022443ca42892562e8e2958a89518a4b4e94f52b1109aa34a58e89512a718ac04c33307149836aa51e4152344d4b2473341838a549b0e24167e9314785a7e3e64e2471199a0cc22441c5ef232a66292aa512a9593f1518a4a882a44951227938be4df25)))
(br 123
(br 71
(k 5 7 0x7713ca916e62952f9092a032f5290144c8fa27117ca2c4063a939193c48ec054a24f25405f2b5)
(k 7 12 0x11118226aa2c4d124ac642966a24e898ec04609724a87f0b26f12680b05135516a3e64a20aa29865a9c488a9290882a5a717cc95123f51129493be52a15937c8d731f1824cd2b23f1143c2a66fadc4d12e926627c9b2564a45848e271d14189c64a0bf50523e4d64a1bd2322e2711449250de9512a929dd4a23a712831324a38c45f2c5))
(br 147
(br 90
(k 5 7 0x1191f289a428ca247ca54669134492a295152248e91d8a9c51f01)
(k 7 12 0x12a1dd125cc551122aaac044998a1b5153e5360bb1518af94a92d1418897489add132526222b3d4c61e256021a52f4763225498bf5113e58a1fa8a85bc4e6280a2448912b923e950f94a91144d3ac5a08b9254892228ac7c5c92144cc42068287a22c508931682f9929bc1bc17626831dd121f22e9dd2a3e5192263e4f2c51f29512590a26891127c9218a90b52c051ec3))
(br 91
(k 6 10 0x224b982cfc464c5282e92e622224bb1726182ccc416664167f252327493945512b52965191552d3f899154056aef)
(br 163
(k 7 11 0x14af1444113412d454c967f0518a48d724fe4a2c71961bf488a163f6265abbc5c91344845ae49b1168f111394ba3c9d28998889608cd0fd4967f31338a51fa82d044494b253342e912394fd9988b23c4bd212e8f2395d28992cc4ef0f)
(k 7 10 0x20a88d04b1b0c465fa3151948e2229454a260b331124a91517262a32225d31d112224c331998b9464e91724498a295d31d1234694a3a4b154cc5170f111414cd18a445235cd749aa46414ba5153144e2341246529d2162b9506630f45871071242bb829138aa24233152e8e2956184aad461c3ccf57))))))
(br 90
(br 128
(br 107
(k 7 10 0x2cd238dc14225236694b2d0959394a1c59b150c144845936f7334e31d0b751e5a454a3c1e0a20485d1c93d669613a4c8994dc749f91c84938a5bdd0b10b2369713ad84dcbca5c9e2a13a4688d4a96c27eb23de3a9b91cd44751b4189523a46a0cb61c4608e315335164d52f47466d048dc144552a8287166c8d373f)
(br 147
(br 77
(k 7 11 0x7d41c8eb0447be47c88d1f5826311e23eb248d9aef112334b2a184c8e35f47897a7a8e9252524671304fa5653574cfc1d5121c49922b872d86d1f4711d6be1c4c126646182389fcaca3a66a24aa9f4deb3)
(br 133
(k 5 6 0x1553a43ea5474a0c36a0e7c92f3a54a8f2be49696b3)
(br 141
(k 6 9 0x4492b5514e33526518c14a9f49fba49f9f247449ab25bc54a53e4b68f05191e8124c6fa08749467f12637a564ab3)
(k 7 11 0x74a643347d83a544cacc41e8222b3f2ce5e7c8712663a1671d0da38c54ae8f1124aa86749152971d3e51e11f4b102a3598cd3a47c84099d060fb3f2fa541331d529f22de0e2662a8f13a2052a389321032f3e51d0e24095d1e23a8151accb73b1f2295258c8a3335358a847966a33363b2b))))
(k 7 12 0x216566362dd4651d9aef030a66a58ef9fc942dd4b159d9152165052f42d162dd0b9fcb62625e6f24743246ef24b0b668cd48477c546082d9063ea6cc226e2a42c8b26d9b3f0b638a3285d2e3b070f91363ec8c91c8441d23aea97259d860a47358989b04f22eaa89126458c14d9f422e968f071918c126471a5ace3a2968f1234d9c59af7)))
(br 116
(k 7 12 0x4da2452e6ac1041adcf18f889304b3939356b8a2c7c60b5e3235c5294159c9e4b0b0282613365a9b24e5bd2c112478fa41d2dcb0b9094d11390982b888d1a682e58cc1c09ba6c9ccd9084db365a2167bb3442d672792c3c184f12963e8781c636b3162186373f6b84fe1696c4ca09e31f4660f05)
(br 140
(br 120
(k 4 5 0x3ea94b321e93c544a902534e307)
(k 7 11 0xfab30828911e12645c1cfa3dd12812465984f44d27585711471d839c449e422768ec1d4626dee136f747626c1038c7c4db5e460e2d714b38bdd6614590a66711629088b4cd2138d2c378d25891d22d0b4ed033983c1448cb723e1674583a4e9534887a4e932dd12254a51079da4e899f50241d27242d744c2de26235ae939f48290749e43453881be0e951530b789bbe827d2958315))
(br 146
(k 7 11 0xb393c2c93c3c5ba1642c9b93a3b07296334839599396f5324e5bcfc335134d83eade16efa092720e93c2c93c3e431524230890c1e1648d360c2d75b9072cd2a20e4859a9b2dd120b141b5c3e8a8a6e3e26daf2316e2972185c1c3eab21f5ae246d78e99ab338c145990b3bc49ab3270f7a2a4eb74488913e4d9265b984fa41c83c2c24d12a5c9c49cda49cfab7908731de939f562f9)
(k 7 10 0x20ef91237b8673de3e47c48e8b4323f0b838b32430710290963236bc143e53548e4e49d0b83871305ae47cd70f1305f327ac99b151278392713b939df078a8f735c538816bc5435d023dde2b31e2a1c1e0b3d)))))
(br 120
(br 97
(k 6 9 0xbb15226a522a4e94a29507479213dd671911a4c92741d1e49c8da4ef759c048388394593a656611f2752ba41e4e911f139389f23c23c7189a2e0e13a44d165d236839277c9c5eec5)
(br 83
(k 7 12 0x14a2b6468b2320df1d9589ac74a53e6363e6261673d1c47cc45191354ae028cc742b5171391bdc255667c94a14625d3e2a3e4a50793a495a0ace362424aa6b234544abe5372711a51d060ada2d0e46153939bd234d846c84516868cc8d770710525f15899159388acf49a94b193a63a474a50f3154d6630f)
(br 76
(k 7 12 0x14b1d21e89c5498865226a53de3a0f33d20f5b0b749ec22dc5d98c4e2aad0b316e89a963a1670b9a9072ce0ae920e2cd462948ec14294b393cd5d2167051662ce47357bc0405b48c6f93d862a43d111457b98f052ae50d8e93c548f923a1a4f070f7afa4ef921e7b94383a4eb39e893c4447e8b054d5d22469abdc90a2b0726a2574f8ac9e0295)
(br 69
(br 131
(k 6 9 0x42c96b142b45698a5d8acc48f87920c8d8598b452868589fcb485cbe2610637c7c456863a6172f12fa1c8e8a50c596173f232a1c8c8acbe635d1113167a1bd2f48e0a8a9112a437abac550e5b4f)
(k 7 10 0x48eba6f04a9bebb0f163ae95d3786292af92ba1f4722a31501918fd246a09317cb16262e247858ad1725692b1510b89a9ea518af9978c529489c5414afd3c9d33187b1c515055c92a4755a628e923b01314445194aa275d52888a1f4f247451d25ca028cc756644df2f7))
(br 62
(br 167
(k 6 12 0x4a94649d072b296518f93988ac9c98c1d070b1025286e839ee48d1a1f327217071f2f74a8b32b871246959f2c52448d3796cbb0939be0e14137c1e7e44c2565a82c1c27a7137bddf29b)
(k 7 10 0x1671d111598f92cc809d30796a5447e2208324e4f31858e983d144ae2242c639ef132269fc1e5ac521e18b2b7b9f24ec4faec89a6c3a4bb0b83c1437a461731f41d2788883a7d2356846e4f3d23e0b69593a26c54c4bb15))
(k 7 9 0x13120ee9127418b726d220ce3520ae946ae4aa898c4d07a288fadc488914dc9e2aad22a3ddf28391b0f93395a9b8f92774a54226fd44646415f231c5ca764dc9e2a1269d96c49ea69fa6e0ec50f24050212d62c1c88a027e86787c9d2ab3))))))
(br 130
(br 55
(br 107
(k 6 10 0x13538ac71f4bc48515b1866a2b638f89991a6c1c44052538a6dee2cc41e7266a2a9bb1cec7bcac91a0e41c2dc8dee17480a32718a92f41e434b097d054f8a838d3e4628f41071a4d3d671b)
(br 131
(k 7 10 0x167192261d244d063ac5089235064e5158c9614444691341184aece438a231562cec8f933749662448aa5a246727162a2c38a669f84a8955cc7c99a1ee9282c53094f2333b27e87dee7227288b141c6c7198a92527e99c859a9b)
(k 7 12 0x4c88b12338a6eba66844975762569dcfc4fd72cd092a24cebba392b1731b2467c9198aa6c8c9d2628a49152144aed6f1f176668715067a5062609b92b34a0a4713a387d3a4b353c3c5c89c99a8ac6c5b3e9d243c2271538a2d3b27e8acad8ac712a6286288fa6d3f3b12b3e838a6e3f4509b3e84d9c63e1c58b1d9182dc9b809f44ac7c38b15f2f7)))
(br 65
(br 107
(k 6 12 0x1153e53f25a91a3e858718dd3c85a360bb1f25a529217cd1ca0cfcc627e714fa2c91a36a724605b8ba38d1e16f948d07a594f29636163615442dcc25b18a9d0db211f2204b136951919c67f25)
(br 131
(k 7 9 0x4ece91253892d74a2c319253a4e248427e3e749c6da9b172749459d81d34530ccd36b71362268ece521a5a760e28b26c7485b3ecee671923e4fd1e749154852d2baa7ce4fa4b53b4fd8623c909f64b0b)
(k 7 11 0x2028f27a4e47180a4a7d08ec94b645b14e909b22cc31161121852a5d1c587573b863a38a2a6d250f9309524662a7d5bc7c388ce18a718982058b394443164652e2a719e92329491a9c4ab1e4a295d30f)))
(br 70
(br 145
(k 6 8 0x31416ec22de222a29326ce27d0cd5c92a44d8a8b11d5157635c9b115514fa8b38a9c445494a8f735e0299)
(k 7 11 0x136e90e289b14409266b8bb5ba245c98a46535978abcd5110fa5c8e2b78f891204fd14e8c93f4d6027123f116b838d25214461f1518a8083f3891f25880bdc8a9018eb5d26266c54056ef90938597651d1614f97a769351ca7a4250519456761de66b7277112d822e32516434707144e5a3a4718ea429314196a6690adca295d96a4311a58b110249d05214461f07))
(br 135
(k 6 10 0x11e4992a7124a74a0e7f2a249682c51139a9515058a294e65259b1b089389d2628b9224c5294e6524b93162a8b0b392c2ca4a4a7498abb)
(br 145
(k 6 10 0x599af250838b37b9ae93929324b0a8a4cfa12a731ee839ae93929325b1072de4a20e954c94ebb12544972172713e8839ee4b598499c58a8b)
(br 165
(k 7 9 0x2e4e93143154a7ccbc465661c62a314e996919908a53e48c92d4861624ce2b392b5c4d52b9284966b1b23a8ccad66495f2f725e45413e71a2c666652488ba4c59685d9f4d74650b282c592919116b94964307)
(k 7 11 0x11f07196a42613353b25a9085cc1e2b0b2265c94ea7a4b1b12583aec18c495f2732ce3631cd78597642c7bacc2831b92be444e822ee4b3f0c51c4b98f8a70e28b6bc548f5f18e4fc8dd3c7ca7f250713099a53e2a8b6b82572566acc958c592be5ee18a61334669118acec929498a8952e6430b1121fd2a47aee0e5b)))))))
(br 135
(br 60
(br 138
(k 7 10 0x990953887d1bd5a2b4954cc9c3787d41927072268e87d23cc5b588ed24b9464a0b160e262631439095d4e8b0956088b38a4a4bc62c744749f77d6511838568e2912548f06f15d5a23c734aa664e304a9ab495222452cc8ea622b8de71135ac857a1c854ebb090c964f0b)
(k 7 12 0x5dbbd4b3d14339a9629d769385692a98a2d271274aaee5b5511959927608a7116b998cd438a429aaa67795d4d48c9cd16166cd14a59c9e16296ef0a70df2759d4d215dc94335414465a217310da24d122172733567410b3296a7119289924c4995388c9449b149894388982a58eba42165f9894a93925133449733142d9afd))
(br 70
(k 7 11 0x8c92d4d5fb1318a2932356ce6394c5a5c748ea625c9fa72ac4a4a32103413052109990923465827d2e62a1f48c9153ec9cb988a541c692266624c5fa254b988b344a927728c514198b96323142b69b0c2538e28b98b962224cadc441ced61cd4b49d2618ca5a3e22e50614090788b163ae9)
(br 116
(k 6 10 0x111988a0a6d0b93b946289f54a2666a4f2d133448aea6d0b52c44c9dca26689628a752c742744faa4a3cfcda52c98ab6a3c848e99b5318f3f448a749d4b25)
(k 7 12 0x22b3118624a989f617271218a9fa8c88ac8519a9860cd5863f682485535048d916c32ec4c31682506264d4efac8a0d2e4e85891504c17e83158f4f242a9a9685c9e229511e609274a8954664a17325255fa242929fab972ac492986a086f1c536859251725050b44cc5fa4f5312164dc9622cd))))
(br 140
(br 65
(br 131
(k 7 11 0x13d3a54b28e222652954e14745a775749d864c5454ed1199cb4a581f6a66bc46661df4b93a4325111a583f1be261f50b24f419089da9c88ccc2a66693d05d2e502dd2e82858899ae8fd2489d4ca093e37d9e7715)
(k 7 11 0x1fa8dc4c485170b10142d153e93d2234b2c40e331454c14dc4d4eef11d514a2ba53d998a08a961cd63622c60b0dfa22c74b0e171f2424451d959214d91d928e93f491a7521a0891a3474c74a2a4ab11821df418ac04fa2831529489bf444d671568a929ca52c454e11388a240f3112ea94535214ab058727))
(br 97
(k 5 7 0x111939ee8923e93c542232731cf74ab042ec8b2d8df07)
(br 83
(k 5 8 0x4448da9639536226ef5da244aa8a7289b394df072227ec8c5192a44d2f7e891a54e315)
(k 7 12 0x389829528c6b8c17ba0e1d2e5445013f64e1c4a34862a9b2ec2e52324e7ba2622224957e9214bd1f8a85b11393a2a9b839273dd074548ab5e023a48aa249560d045143be2280c9e3a48c74c1c77b05ca1474d1234aa2677b062a26cbb404a29cb110e260c56667d0c1454b923a4663828d15137b9450c5aecb4609d238b944be27158388a9c48ab05ae8b))))
(br 128
(k 6 8 0x49cd720e93c84306aa1a42c8996bc766af70fa1f6aa0cf2735e2acd0bb5391624e6729cb224e60cb41c4993064f153e8389832d0e260c543893260cd5ae95)
(k 7 12 0x93a63212431328a2b5ca4a98a3945698b1d89be42dcc735c89bbc9e89b89c9d5a62835e8a711aec14ac547ba265c8cd24f1398bf4236ef22689396624b527514e514583c84a28a73be2a7908b538a72bb459ebdd5a3dcfd0b64587d909df4523e6b92735d9b155c88f9af451fa19e2ab925a4868a0cf155cd548f9ee35cf7af91b77cf52a2544cd3645bdd8b11)))))))))
(br 107
(br 99
(br 100
(k 7 11 0x12f8c9bc3052a7f0de4048922a953fa2c809314948d9167bc647d90a33517013191124a4ca2f013fa3c22a1f5f325464296964c8fa3e4cd7dc051ea91311532192892a27314862a1bcfb88931294f924297a264ac5516ad2260e6950956094a98cd43c8795292b258881f27d9092b250f7358088944d2f071399163fa562a1158087b4acd452c660aa7)
(br 125
(k 7 12 0x294255213e4fd4555a0699bbf4f9529bc8a8f24560aa7236485158b8f94564e2548ca17050fd80b354a494fd455110c721568ad12d85c9499a362b49596c448cc156207392be48324ab1202cd54a3c488c53f52a9092341c91cde0a4448da7f054544464a4d642a909aa4688c6e0ac512d83c644167e9bbf50610788c151a42c1ce5b112330523288bf4f29f)
(br 130
(k 7 14 0x1bc8b24a4650b47ac425e7b3e4de1fc5c85be72614558a6f459193f4c547a9492a5a90a32119486c73b0c52e47145d2e5e4954f919111ef23456564bd371fb4f8d8929c4859238c9f4950e290a36859fab93c88aa829312723247114689fc8c48d359fc6d069f2321ed1b379f20f7af92d1b08ca4a717ba5ea79ee462372f20c8888b38a362aa7)
(k 5 7 0x96a3af94545393f11162548793dce94f89ac44fd4554e14e7f2628aa0e8f13b52e0e8da7d0719))))
(br 123
(br 85
(br 130
(k 6 9 0x12526d1d077a58914054b1918a8ccac29e5e378808858cad462c953f2309fb15161c44aad43c902254c23e4e28bae843071aca2c389494a97267428a89173f2e59b1f)
(br 136
(k 6 9 0x15310a4cd16f914a315f254cf993d3c466668f26e8c93d495f23152591a7c218f63b83e52a4fa147ca44de12a610f94a9226f3389ada4b58852a4cda9d349293962be5171f)
(k 7 11 0x7106f29cc5a0a2447d02b317253a4a48a949188f9f8a5089a0cfdfa475257cc4c4b4de478850853f65eb348c3ba6a1ec85379274bd3347a963219c4f9359793c7e9254d4e246a2c928b348c48d373f38ad44fce213c225fa6f27e6e09b27cbc6f13646a7e4609fa5c8d3749d2f14b338ca163b01)))
(br 130
(br 77
(k 7 10 0x9793c8f27c5883d91b23389071eca513e14a9f3fc8cc212c80a941ecfe13d3f2342838c7c91c04a4a6a919239fc959ab509f9183889f22cb530c1c308b639c8eba3e449677070914fc8e7223691c045289f91b459a6f)
(br 83
(k 5 6 0x8b0a58ccac4d54a1fd671b15f10a9f39842ad439cbc39d7cf723)
(k 7 11 0xde9d12f4dcdea50ee2447b22c9e05b919ec52e5e8fa2cbe2245ac04d12742d4c3a48ae48ebe953facc496760fe38c9519a5818d671b1ac2e5fa8b9b83f95138c948cb464648c83a4711468711673507f68a941327f234d6344711f4953dc8d6a2368fa569ba9490842cee3ef909cb16764669645c1c5a848b14ae9c64a11ab52448526a62abe7368c8cde9f)))
(k 7 12 0x1114044b53510b1d808d188a7c10b1d80a22a7045a970748d3e21442c8d4f1908b5389b28f198389b1073789b23e8e26c9f9185d52cb4566429fc9429e273508b14a7f5988b538919c53e48c27e47350e21bd1260a474907f27e6e27c7f91cfd371d80ad42648b1167f8888b05ac9d2a7f8084a87f528af9ee6b1116a0c27b529239ac054ec9)))
(br 141
(br 63
(k 7 10 0x4a9d30113e538a526cb729c9f41c6416652cd5d2247174fd2d22e52820d2b27acc544fd364fd6e4fc7602b511727b21888b70b392c8459a7e4f62e85a5602c914e4f92591868a7d4a5248527242cf511598a522c8aa4652a7c29491b48d19eacc5291159a2b2ba7825483a4c563e294bb9155aa6c26c9d2547e2bacc5aa4a3f5352e8d14054a9f035a658a0d699808a56885a91a6b0d699202a53eade7f05)
(br 69
(k 7 10 0x44982529056196622b0532460bed4e4f10114ab52d9064850515c80cbca77da3c52897bf566505193f497a43013ec8ac15366f2829a8e98891a22b015a9350de88a6b150a8a2268cdeeea5828fd4147ea0b594d5110f282a943f69e295359fc55f69f)
(br 51
(k 7 11 0xb7149a7864c44fd415158f84556b350b580842b460b233265e246b50f68a99ac93f47e8cd8abec2356e5653945492b356b059fa6c8b8918b574c04fd29295c169e11337115829bc26e0b231357ea0afb97a9c5383da64952749b3789913248a6ca76489510197a9c8f90537a6d6ab3)
(k 7 10 0x18212afb569bc8fadc8b87e8f2fb3247d86090afb27a2e6f97a9c5a8a77d8c92d45b94f05202fb44880b2497bee620b795d3d2f1f7178aa3c20c7ea229abee6216e4690637c1438a02b51fa8bbee2a53c6291a8cc4423ab5a8a33010629466e0e349a7c16469f))))
(br 147
(br 63
(k 7 11 0x29c5b94e3a5361d2a91d2a746c6449536538b322aa72e85994f2544453c54f2111404fa504f94450137acc8a91780a22a74a9010afc96224951780acd9ac9029567258584fe4266a6c59982958a874a16b729c58c5b52d0b4a94b42d1d4eacc4fc959e86f48d3f909d258ca9cb53f66a6e02b5)
(k 6 11 0x54becb51f209693a8f7cb24b59588f2d616b70455f2c99582756392be43f65f190956091747c55f6a7222808838c8888a78aa55925a919455f69b))
(br 153
(k 7 10 0x2a49e9d2a510774a6ca713d485069f22a8c897c651726aacc551d80ad4809213362253b2420e97c84cd478cd454de5393efb0ad254a0b15f24bdfa1d266c7519808e919a23d86a50a9748a927c8d66cc4314fd4aa42f98885ca62a946454a3211238c065e5d2327e94b4bce25052f629e47ca5e9a91a1c4a091b11629fa951524a9724051d4bc8d38b362aab)
(br 125
(k 5 7 0x45c4d9522a6024d449a6a9f0576693e9b82c8426a566864f558791272141490cd53f15)
(k 7 11 0x4544552d5484ac551b01054a732d05d2f91f4189bf4494958a889cb40e34b2799b1d09fa5c5602b5062aae2a45d1380b242e53a18a913454a47c19a8aad63f6b4d87ec7495c849e97280c551f5988314a41c7c46838c552183d2c90a6e5c8e22e5fa5a91546cad3e22a368818ed0c748e22e5011c62a8d0811c62ac505f23e2613f5d494d18fbf55705)))))))
(br 99
(br 97
(br 83
(k 7 11 0xaf92c83aecaf9073dcde7b07b479074fa0c3e66e202a5978234de7b2ee0f0522a52837cbd170f32b3d898a34793a576f1046d34c14c6363c44aa3423e0e989e5770f26e3a480a2a959388c91b172328a873428da4e8f93cc9d1e0892565b1146d1741d3e4947ea54349074548929632609154ac9c232e50da5298238bf5113c8e558cc61efb)
(br 79
(k 7 10 0x12a12b0f44cd43ed2afd21e22e0e245722952a44c64859d21ace22965dc6452c9aaecc6fb44842e23072952a1125d1ca9aa0a715c9e47e8b92562a484fd46515be8950be38ae4899a88920a8aae483a56228d11e2250a3a505388fd464ba1157dcfc7dc5c113597d8cd98c3e6a119989f3371338cc1c8ca367dc3e2283)
(k 6 11 0x2352a1194150ab94e85c91c40573050379ad0af152a2c20a2167ed6df725464e920e4191a955884064e7e9058c880a747332bec117138c822c55b18fb52e166580bc54a8f)))
(br 102
(br 92
(k 6 10 0x4849a9bdf613537bee0a9d0e987a0a54878a0a7b58a4c37893a2a7ea7e5f24e1edfa6f7d8fd29e97cc50778a8c4587e8f27b8788321679234859f60a4d4fd42de29f)
(br 74
(k 6 11 0x11a8584964e85c1c4052553e4e85c55923f47e8fd42e033f27e49ca0bf48da7c54484f193a1688c1df6a31fa485114690b48c85c1de29f037c05f6444778ff01648553ed013f5e2a5)
(k 7 10 0x162fb222c941408d54bee2a41e0a7d1075488ea2ea57889d1257791734a941ee4a3eaa5921a49d2943488ba226524ec93daa5f70115278883a8c46935494f6a97dba41ece92344091afb548c93f49688b0fe779ed0b9288ba3df7015291510646c3d3e89)))
(br 92
(br 125
(k 7 12 0x1053da968a6f1630f0a52f882a94405fa9537d3c829d22c4464f72787a9c4d4fd88a2a4152526b214567e53c99a6a9da622428acee7e1fb15a797193d9441d1562d04dea30de45c909e27ecdc1e51641c3c9acfcbe1d23cc3c48cdce622c7b2be8b888bf52126af19b9213c5159f97c41646529218b9ce8a4149ac447e8956290646c569e1fb1120b2112520b1999a2b0710590905254a38acfe769f)
(br 120
(br 69
(k 7 11 0x1cd130fa4a95a3a4b12464d662792268d538951e54b0f22620e8ab169e3f55a46498bf43db154a6f14a568ad23aa59f8a729474cc61e1a42c4f74168a4aa3498a462c656fd3169e5f12345d2f2630f14b37399152329ba945294b8ccc41e4aa3e9313151b452f83c9d282a3498bf446b169e9f)
(k 7 10 0x548b10c537a962e930f78b83d9f65e20e793dc3f4f72f08552a6283a2b4f37a8cb1a9e415159d820d8a7b0a582a228a9ae664551d4ed0b23a8ad3cfa4d54f22a6b26a629ed0b8ba7c4692641c469053cc3c3ccacf6a7))
(br 130
(k 7 11 0x6107b5383e9cd3f2316e62c1c88a940e6b74f85f2749f4590720e8aa2c879ed4e8d13a28c9d9f88b29e496773f0a99dc1d3e314fd0a9aa8fa62d3c15d171387a0c4991622e0e314f61353f4a0b165f1508acfc44e835d62c1d46121516467358c4f62a2232591a0f3b07e9ce462447d234b0a22718ad3d3e4550711a7e9ed4e4445bc054a6f)
(k 7 12 0x47408553917553168b1145488a621df1110a58cc54efd0b14584acccf73f5154f9350f6fd4554e1faa32628ba0e9f41c641cc613d91b4191307ea14e94684c6c6a7a147349cf27b53837d04294f32514f44d1252c6c3cc2cad8fd4684753d271fa92cc4e93c9ed261317eac4e912a748b1255317ea2a8d0e2749fa444fd294389d2889fb313983da9c9891942e22a5429e5170f))))
(br 82
(br 100
(k 7 11 0x12f8ca1626489c95de9311989a2c8088b8c84f17e16778fe9510b4287f44d16ad1124a9f6254995d91b3e5264c5161df114c43c87f4ac9cf6a72269292a22614689c2d5b15226f9989053dc95112f92264ac2e222b489cc5e23bc7f24b2f28c1f55285c4c256be1534f4cc2dc96967dc9e028f)
(br 120
(br 98
(k 6 9 0x4541ec8aa8cde1be33330de4fbec1e54645cfb0fb969bc794ac9c3c91508b2f88b9bc5d473111e2eca324c85a3e2e1fc8f1023496c969e44b6a6349317c9bd1713)
(k 7 11 0x3dc29e5e29c8b8991d7ba3c8e8fb2d88ec5c8b3ec9aa3a993288f1ee9953c0416d0b8994e4b493c54428f74cc760211d5191d899ee8f8c9f4459352163edfb4911e7dc64aa3f50b24f010f3193fa5444e62255132268b8a8fb22c37a465a1fd0b2173716f1311648933010a723c8b89889d4cf251cc63aad))
(k 7 12 0x3ec6450e9229e32628c52b4a798bf4287254489bd5543568a79384f94ead98c442de024642ee27015389dc64fd42d2a5c43fd8439977510a4ce5251165f409374888cd855113f119d951446266f62c14222c5464de539194451e46411337968ad254f3114f82b53e27d0f539e44650b2a51ea3988f9202952328086942c914aa3c6291e464b2c04f937a8e4efb)))
(br 72
(br 137
(k 6 9 0xa908c9de6f51a545d9168791d4c445a171578ab4878831be0a22e979f2710fa5692b0b788a32a5928f222878a38c915274a90de1be2aa382808ba79be0e8aa8c18c389319b9be5a8aab5e2c5)
(k 7 10 0x274a925e216c5395253cab41bd5a950fb464f147ac449515314de255920c53791f2d7886497c8f2027c94f11f1b4fc9fb062a6f7da8c8c905146f18089f4491543c87a2a98a02f1568f713e51c650f26e418a305937a764a20c91a2b494cc158b1d))
(k 7 12 0x4144184297645c1c78be51eb10fe48422a5b9398a52e16f11e2c947ab42dd1a4185b234c9082be4968347aa45062a3bd0605b47a4cb718a6f106314df1518af982845d1e49896b14df0706fa7917151ee938ad3165ef978a8c3061e4184191a7f0f9a8a4f4f43c8788d8c992ef2588d11546cc99788541cc14561f1945834b2491a344561e5708d9190f988ef8a9bd76a7))))))
(br 91
(br 92
(br 123
(k 6 9 0x809cd3e53c748f8c54fc64519264f8a70d64d8e69f46835a7c48a6cdf0504fc8c11a9ba2c7e0a2349114e8ba163af122619e3e2149114e48a24deab)
(k 7 10 0x4da3f1929e3463ef11de13e733c84868268c7c9ea26ef8c8a714a9ab45170de68c7de223459a2a9f06f4f94a7382c6c8b93e19c7d45e3e494e52228086f8ca9424683155589f4853310623b3b2828ea6cdf3f1a23e93e41c3ec54a2cfd0622a9fd049f379571f8288e923171662ccde838912162f4f08ac6e2e9f14a34517429072cc8d9571548c7de2a3))
(br 82
(br 123
(k 7 10 0x1253443fc0449519408c54893f80c742263e64a80a2416e028f358c13449393f27d0b014dad44066a40489b14ad122d1969134644fe26e91239a842a6e7f018ebc48ca4a0d27c9bc569667f23e0208a4f5257c9bc9aaa6495f27f89851c7c539362451109d2167f01449bc489015aa3c3c62e0c311928a7c9d3f80834a3ce9539fe3aab)
(br 81
(k 6 9 0x4067f051d2f108cb04fab511d37874c5de2b306f489562460a20c245071778b1496a369395612d7c9d2831f28e9f56a0de55c7e0a49d1f03fcde3b1b08348cb5e2d1)
(k 7 14 0x779e477c4c85c143a63a22e68c4ce97887cc4ce95ac9c9ea2653cb5494d1828892b4c51f45a8b5809f33d22ea98689ad0b78892be50b10b809a26b5a9012b4495114c4f28ca24d11a2c555c4c8e88ebc616e9939fc378e90f313448f93a425a1fe7e8926e2674c056a1362455a62c4c8eba5e227e2249b8fc74838791bd3b9ba7e0abb)))
(br 77
(br 123
(k 7 10 0x4053f46483a324d602f1232928c13e53f80ad48c86f23e02ab0c6282f1282b50b596a6a8d16a78be49e344ab2027cad4f19fc4c27a7e202851cd3e29d3327e3227d3f122449be0a44c89ba519167017884894f449826f47c22480a44c137cfd561e260c642669f0e242cfcbe2669f93d122247d60c056b1d)
(br 81
(k 7 12 0x59896c5496c1c3ebe46488a9f56ac1102b337c9c3ea4a49437c04379f63a4c48ab1493a63016492d0de7d07d80c748a860d547d809d3275acfc324b57c88324e3244890af1989dc5aa0b3f2893922a5160a2356b3f2f8c90d1468fab5608f1088d164ac959c7c2166223699cc496c4d1a4547cc756aef)
(k 7 12 0x1211925a8b59692324af94e983131013796a60ba4778c180a42454c124a47be51f192ef89a0b1b24e324c1192ef88927808f1324b583880ad51f23a2d53e91c1e421df1927ef107cb1501a79154b4c1a09153e64ac925a4fe02495f2b58990712d83ad5d20b58ecfc5067e12268a6f3f8ec7e0abb)))
(br 72
(br 137
(k 6 11 0x8f0f147c2c495f28a91e8f87cb25df1b2161a23e60b1f8d92524ad1559fc4691e49956f724a8285f1bc77a7e3be2a8362a8c4158a5495a41437b15464fc7f23e3fab55622eab125415154cb251ebb)
(k 7 11 0x1e31b0ef88a0ebb024b634dd3e55c7d770510568883c158aa318a23c51b14b3829012b5e21fcad14f3facc47d3f92a2e8f55bdc8c8fa293153955a68915232fd628c9166ab9293b2ec72a4a156ad8abe67a32492b443c5192fb15463445f2228cb2451566478b362bc41fd6647aadef27))
(k 7 10 0x1f2ef2329190b8a8b57c9832712d4551a5a8b5416367f2464c8c9398b549bdc222828ad8aa355245d4f22e8f22e8d22aef538c907f9fc1532bb1073051546915779015051d23ac1454f95a868cfe0aa3)))))
(br 83
(br 92
(br 135
(br 69
(k 7 13 0x4195627c7b24cf27103cd0c8e59bf448d152fa344bc8e74a6c5591a3f47112f565fa3894b8897c1ee227e87b389ccf24944d952e57487ec943cb95633120a3c9d23f491c141c4f31db8923295353f5150fa59c14e9349152628aa35574f1fa485418a9193e8ab2343f471499e472ac66247505495d313)
(k 7 14 0x24cab10a9b079b1a9e7e9de4694f30e361872f7d88ed8c91a35562242249f053dcaaba53630c49bec9b1d27b548c3106fb04b46883224de9b04142952415e27b4e99c5287d4488522493988f124298a2e7793a793d8f11623a53e834d892a6a7294a8ac9c9a935232e54562e4fcc5f673))
(k 7 10 0x97bec4d515788979cdf61632377c6c979d23ee364bc468f27da7e0e8b1e27d87da4e4d9be0e20ef12ae9392783bee5e77a8c2a48528a8b918b3295e24ac839665288b26e472f11a9f2327e9366f828671d26f22d56f7))
(br 97
(br 135
(br 152
(k 6 10 0x3f4394feab135428c18a8851f489235cb2108f2149d0e28d27c4c72ac40859abc6364d559233471739acbdf609f429c48d558fd1ec7e8e538bece614af11ec329ca2254aab3f842c84429c57679)
(k 7 11 0xa530483c14969213c98315107828889e4c18acf41c438a1438aec7f3787f418b31ecfb07f88a4238aecf226c90917889fc444fd599c557250f21f5825d88ad048a92b4d40872accc1a394b8883f97679528529648f1767d898429829b14a6083fa2566ab0c13caee3b1920a0f3353f58213e47aee0e1e227b59474f31b0348ab35295053faad66d1))
(k 7 10 0x2551947bec809d24bc38952737dc6c17479558e98d9fc78888a7c3ca42226627f1e211b31968898ca3d5627c93a3df6bb09f23d054688d11a7978897cb497c85277dc1c3da0e1fc7b10788a344047f2c8fa6f8283facca511a274de7b06f4e90a294f93fa6de21dc6708c9d28533a7c19e32306aa305d26f20213a32c644e94b0110193a256644d17749fd56f7))
(br 82
(br 123
(br 142
(k 7 9 0xfe4dc049295a7487b30632792326084d8613fa143eb0602b50c10b28523e3223dfa215361118ca2488ab42cc8fa58b323e4f0122e34ba4feab0f223c4591147879429f632214992b6021023cc649bcd5d2f1)
(k 7 10 0x10132488a4a1533e96a649fe022d5a3050fd4d4d22d50f2729ac64c90fef13d9253f5f31311e56a6a1f28c87cc9535809fd6a44460c64174ad3f87b9ac059210a2c9bc8f12588888996322cc8f809fd5727))
(br 135
(k 7 11 0xbb1ec3f9113c87b60a54465567d9772f03cc464ae9037aec8ca2ea62333d2a73918268cd4f6544c1232f11d2d197c4c3c6267491110a7d2b44d8f2465cae94f8288b2945d260b943cc949a9371515a328ad3cbf65f31131276be478d1464f126e559e33126ebb20859c94d18291107e9de859892588a24458995d9f44466ead3c85f2227913d3d9564e6262227939c65271ca458ab6086f4ea6dd31d)
(k 7 11 0x202b504ac04e6c977c6c8ca36254e92872f7d8b509580b25de14b9891eab0d25a87b648466032f559742ac7b4495a20cfa7911140592953a4ff2709b0f2639793e2d498b24f112d49e46f9192e53f8954bd1305537c9c3c87d8992a7f8b91325480ad422493a562224e9580b25debb)))
(br 77
(br 135
(br 152
(k 6 10 0x49a14388d142cd51513e8ea8ee51ca789925d8c1096690d2c9459153948d1fa8a9caad192c115646a149f131cab10bbaf8af885276b62149da3a0c4eaae4a4444e9bc44aac45a35cae9)
(br 142
(k 7 11 0x464d10f72c4c1569a244d053dd122b4c14143055a21512f72c4b3551a222491b460a30563431e28a9823c5159e9052d64a41cc18c9f4729394e90a5d83db969a22cbb8384597642d252191899aac37b9582e9)
(k 7 11 0x27515112e52f67d8fa68b043f88941c97c54ce1fb41345119691148d074e818d6a1f47f37c54fd60a549296a60ac441c8cb05ca54c5a9ee4ae9121305122823066afd415151199a935aa9a4b20c18cb95052b23067222cc1a0c54fa247251ca8394991c15d313)))
(br 123
(k 7 12 0x1fd2f1f27e9238c88d3e62218e0e6f0ab3f83e89da9f2d74c1d232aa3ebe4df1327a27e3210a7cc0478ab46090a890fe2027cc8d3597828d1b012b460a24de2153e59aa845a34f11273c4de494306032191ad4fa48c91bc499aadd31d)
(k 7 10 0x105059aa8fa9516ae908cc8d3e8b0be0d2832d4c93f88ea5a555823bc9cdea30c93f87da04234c7233265e444b54faec838c960888c66ce20e6f2d5463f519445623f5151fa8ac648d97651d56260f95aa8e3a0c15ac55111470126628cb193c645a911106c18c8bb64c4cfa10664c6cbb2c48d87b46a8e62ef)))
(k 7 11 0x12f0e5989830f0f95a992ef11b3f8f743c7cbbce64ac7cc5c7ca32ef5192c3be1e57d0f7b92f1ee939bc38a2a21506ef519ec9688c91a49d2e0e11b237b93148c98a344152583a628aaa498846d1c8130497a8e64cc5ca8ac661e8b0c91118ca628d728c92232d3c53748c1932798a466f8b88ad051d182495198ad4e1e444b50c1a0c3c3952588b25debb)))))
(br 79
(br 97
(br 123
(k 7 14 0x11b2361a2889fc71928a58cd2c7c94a1fd663e4a52234b359173709bace6a8cbc426e671fd6623a7d45c3c52ca941e228d03e8e2851fe362cca54d9354aad44650514d123f5f20ff0518af10a58cd2cd60f1839c438ae4296c582a25164dcf90fb072242460a5a907789c5366f18a4049513788b15f2038c95013fd644e92a484f142cd49b83fd8e3f11598429bc23f598297499a6e4e5338fc4512ab)
(br 131
(k 6 11 0xacc14cd444978baaca22fb12142e0a2172117315788829214bd058c824471acc158a6f20a549058ca0e662222ec84791121bc715c9a21bd8b0587a2c6294a22f1922e90a3622bb)
(br 139
(k 7 11 0xb53c4398f922576fb0a98ac3c3c63680873112bb7d8f14561e3a4629d2f11f68c8c517de21165f87cc44a97280c548d8feb31ccd45c9f61f4b92561e236e94196aa523223cc55582a53539bee363c49092a464f2fb18a448774aaad761563fa32793348aa561f11)
(k 7 10 0x224b946426c5c8e2ab172799aa233111d9aab2888e54448b448889e4cd988790e5989750b26c3c862a9472cc4ba8b10544aec8e2e4c50f266cc466a0a89131446163eec62d48c95958e6a798dacccf37))))
(br 93
(k 7 11 0x21f3745c88871222c546c1c5a888cdd318791d12a82a43112d60e9b03c9d2111448fa7998c3e6e464ef2d60e224c52562ea526e3a52526259b444d4fda78e622237a65373787949495313c42352a68c447891146c062e3bc77890c8d36b52020fad188a360ecd)
(br 85
(k 7 12 0x43d173dc19c214b115242ba4cf318790121e99c444650123f25489bc1c602b57ba6c31622162f13a67e2828c9e2989019f8b1cd5118ac5d460fd234be4da441d2a93169e26a88a63371ca8ac5cbe8b8789b7bae49984ac55463444d89b235723c4fd0c249537114a858dfa4451a5f12a48a6da26787874a4a8288ec8e0288a6deecd)
(k 7 12 0x20acd1fc2e5f6a311b6693741d370f03fbc62e22ea51f678ae546071495264f5258894b1d29e8d9f6b90ef8d833d3e16cd878f10f6464bf1d0d17eb35ee790713461e1c49ba47017b8e93448ba0ea309b80bdd4a3bc77a8c4a925485d21fc9b68c3c202614dbdd9ab5))))
(br 119
(br 93
(br 71
(k 6 10 0x4450f22ab5222c90b188a3a25aa08f968c9c8ca1e8a91396c5d5644cf964a443e9a28786886f80a1f2741d6a44d929b083a0445517378a5c9c49d6683a8d03015a92726d1b45d92cd)
(k 7 11 0x6f444888ad8e8ad4699249d172b5569126a147273789564a6c80a2228e3a2acc9059a8c5d80ad64e4444b64ac92d60e1124ab2444aac4ac3e2ea508928295879fa4751523a83cb496a2ec980b3446843e2ea50f992a6d922248ba555677))
(br 85
(k 7 12 0xd19391d8ba44689727711752a264053d44c4495a1ac97974799284795b3d44e2e304898f2f968a448ca7a898ba25e893c9011f280cf496a33138b9015a86b175a2a5939fc3e4d193896c5cb1a268b9a277222808c211f198b888cb5196888f5ac9d4a24f1734572a3)
(k 6 9 0xcd04dc9c2831b47602cd51ad466c3c22e7b5299a20e8ba948894a20e6f4dc9c26e4a8bb35921019ba8c8a9f20df3d23b5980c9c49e02a51023884551d4da972780b356a7f)))
(br 123
(br 71
(br 85
(k 7 11 0x27e59c063a89ad407187d6511929193f49b809019387ea0292cfc78a82f989a444464a2d60211948a232522e938fe4dc063a28c3c4b664a2c4760278ad626a50b3828fd4a91314a59c45d21362d4e24cdfa2d64f1d0da52c4ca88a9a0c5e02cd)
(k 6 9 0x8d96c444a52dd2c2234b404fac924a12f2dd2e0240536b513d3a519405e224b0126d6b1d0fd929011f517202d17891124f0164826e4b0525aa5c056a4d4fd26e1ecd))
(br 97
(br 85
(k 7 10 0xf9183190c1aac049fba44d60a24479888814dc9aa22718c9d226a4d4b54094b2f80acc47d2745e223691749c3ba2e8514aa98c88ba7f137493545c8ecbcaac9e02891051669a9f2296a7119b88ba748126a49df28bc464a1178ca3a7c91788a26261e288a74e2c5)
(k 7 10 0x11d12a9095344c5829015a89ba26c578a943e46891374a3280a95e225a9ad3c52c9d0f1f28b1f2789d247e0a4961f3f5aa6c444952969666888d2ccd294958788c94b2972780a74415019a90295202a55a887a02811119b9a28c85d24f3580a74236d13a5199b93580a95e2b3))
(br 85
(k 7 11 0x53c92c9d1324b1f23a92a3ead29e101444c32593acc74927809174955a2a6bb9257cc4c45e32749514464a15b270a230a16031d44893c944591144c4d8aa527e23aaea4f3f1412bb114063a4fe26619283051238893a5eb30e33f80c75135aa6c9f92304d166ab3f8088992380cfdd244488ba44fd3693c0566cd)
(k 7 9 0xf114f788f14056aa50fa464f12469789348e7f015aa6c80a9e202a58b89b295a245c8ba959224c3d8951f5270108bbe64a50e02a55ac9c4448ebc5d232444ad6024051122e93bc5a2414809a2f14e8fd24f0113d78993114a8878d18291d80ad536cd))))
(br 93
(k 7 12 0x2c4a943c41488cb55262bc49090225b1788a342a502b512d222e554b248ba7e2065a1c5190a389b147dc9cf24549fc9454c4d92911134159213245bc44cb2464ad6be44c5ac745acb45aa2e1e32472896ba69225ec992cc5f69b132588fb3244760225f0164ad64e22ea34687d2642c4cafb2d415e5ec90e280a3536cd0f24451a11a474e29926d6ac3)
(k 7 11 0xa51257da6c3ed36cd19a32480ad48aa4afb4d8858c546496a533696a31f60974b8e99a1c52516b1d1f65aa4acd4dc3c4c9a2095a79f499202d17889b146cd12a808e51367f929f49964864902a324a28e02a51d27893b52e02cd5a8729a4b1123414bc19a71a4890922574a8f992a8df72713a414cd24ab14d885c1485906f118a202a58c90733105429193162a3151978c3d16c3))))))))))
(br 133
(br 91
(br 90
(br 117
(k 7 13 0x1d280a7c296ef8a8a993e40e5e28d13779f64a1238e9c4af27c1e31d89bbe1a04f9fc4c14f91b5d3e9fc142347791a0a969039289fc152d3ecbe0224689c1491a4f0d24e0fb3f91c0440e5f2574a6c80a0a405d23a40829b2966a92a5b01978a991d0c3019f9ac979ae4be024bd567757880cbc3ea6286c4dde8925e9f8fa3d83c48177c34e9103011318e9f546bf)
(br 107
(k 7 10 0x1cb4b9084e95f0d9388f1ec9b0a53c9ca60a0e06e911313f2f96827e47579092d0779c9579ac85a623c9f21a96cbc5791e4f94b0508598afe364c50709b57c8c4353557c4c929362966ae90ab26d5e48ce72f1123dafe4e55493a4a20e6ee92fe0701)
(br 87
(k 7 13 0x93a0c2967120e42e541444c0d321305372509f92cc4fa22644e4f414844bcce5353941cc51252d2f49d1368be441ce21c48f869d268bc4829059c9139693126e4226289cb45c4c31d9f8a54acaa9573f25b1313f9acc65e1ac264d67721a4be6b1309b91830937070c227a26ab21282224a59aba64f011f26091d68820ce5609e34507d24a7941cc69609b0fb4b8a9e275068a62611762a78a0e26ef)
(k 7 10 0x7334c8e8d3809065fa8c4181e269519d2834f9013bc749053a6027f44901203051a278a02405d3272023460a25f2520292cc4495072774c0c345f2d347a943265e274d178a02405d227c4fbc50108a99e62ef23b058d880c9d0511f98a4ee9818428fb4b0fb370851ec8d80cbc3c498a4ef93b83e4c198a0e071f12d4190145441a963a4b51d23a80cdc3ed2c6093f3b8ce8398bbd469b))))
(br 104
(br 105
(br 120
(k 6 9 0x1331d10d42aaa82a444789f56835c54989dc8f4c88fc1522af0af499015195511fa0a5b0548ae420a9127d6644d5a27caf0a79fe2e93a7e6b4192f49d1ea5)
(k 7 11 0x25b1d49c132d723b27aaa4a35e6b2113f9ac4c10b1b6b92d1724895e42cfe0f050af96811f2548d2c48cbe4e89823e9697a07250a5a5cb41e53e44c42cbd4b1512596c15aef90a321e96244a4c7e0a25a918981dd2313414358914786b56cbd5e25e9320a9125e8f9224050aa35c89285124e627915f1305f2e442a3e565993f2f1221132f47d564d4818b339d053247d254fc15aefd))
(br 120
(br 87
(k 7 10 0x24c8724289a5e7513e7910620eda4563a8108f328ad40456cc4a59d277c74b69921aaa91341d8a1de1dd463cd2c4fcb655cbc56927138a9153e41dcb641c1e0a910a59de6b438734787723cb62028f5582b62a8ea5b4b44d053a506a5)
(k 7 11 0x47c8f1665c852e2a5d22a794891d4fc194ad404bb2d3a54a7f07f5c91f1014760a7f52852e2a7907f9da3b0548c6c8294a4364e4bd0d989058ec0c4c5150cab38e88d0b380a153613e4c5df154144b62625a5f93b15224b515106855c90120c3bd071b08348cb54aa3))
(br 85
(k 7 10 0x1e64a912942357252d22fd17225b2f4894b011055c8873a5055289b23aa56088acc47ea2b4107998a3b4b41523032022363a5c8835288a97c4951577a0d22a312f0a596cfc6092f4851252c9e024c435e2a82a448aa0a35e5aa57c844e473912397c9c939728e9056bc548f92f939056ba244dd418a91582a45fa47513111989234b12212331a595789c55deaf)
(k 7 10 0x1464855f0127f032628993122b135791314a42cc546ef0d7484779e6368183be5b13475468d020d3e7f5c87f8e89b13e730834c94a7f6b89b91e8fb5e062e4a5c4c9ba960fa1f6970746c747489f4fe0e835188fc7444a7c911234f8993994b49b5c9fa9614a9f6ba0d5f05))))
(br 76
(br 95
(br 117
(k 7 12 0x929f480877978679b8677793f4f8e94c501494aed55290d23e9dd3f3f9ac428d6314d74044bd2721a444bc86794384964e9d24a62a4480a14eeb3102314e224a8ad54fa0ce7d3f91d24ac90812167f0127c4fa3a21602ef35862a14691f41f5279298a86a44eea3)
(k 7 10 0x3a63a56a021fe3645cef1671f8190169a1c18b15518f16988545d1f818d389856bf442c3410c6756a1b152025a5417cc943ca82c593a44919fa7c88910ab310a35967018d8f926e215124948f99df2832ce060fb25112fd1f220a854483ba448559c05a6d7))
(br 105
(k 7 12 0xd797a26fd22a7d1052ccb4a0a4153148696d77c9d613eaf1924fbad122cc3fa0aeb0e53c89f07939b5e9627d0a1ca8f63be4fb251ae1fdd6262d70b6398d72f0d611ec739c4dfa4dd1f14a758af90a5f311173f91f1378ab4494e527e938654d5af559093f18e42bf45791f358984767f072362447d9cb5e0b01)
(br 120
(k 7 11 0x75acc98a6c8315e598912d6a34d9c444ca32632f3294a41d3f1d652cbe0a479670114a578a53ad662024fabd3629506e90af8e859c0cc70a22473f2fabc1e51386bac639d6579968a26e8720d13404e910e3c9d31d5281b50e3cd549381add72f9ba276125e9b92f89cc62aad)
(br 100
(k 7 11 0x97acc8eb1489bbc44d0525ea34d882c6d036bc04297319a8839fc83a7c1f6072f3be4a296b324252e5e7d242c5728b32243fab42453197b162a1139b86b91cd490c9602166912427d27e2529ba47614865ec52429fc060aeb)
(k 7 10 0x2b4c50fe8d95e4bdd611256bf58e474af3ac98a3b1b77a1c6b8e53f43fa7e97c064e3949f25f010ceef759ac3f89fb95d6e90fa1aeeb868eb1af0374890c7475a4475a06d76286bbac245d6c527e75a06e91d626e7e4744d8e6d78dc051a1fc448ce3fb5c9f9078e90152a8c8e874a94f96bc0d0705)))))
(br 139
(br 105
(br 62
(k 6 8 0x4652522a8690d28227ec242c960aeb14a10ad74f84fb5d138684fc948529662f90a33f851c74e54167e35d3f01)
(br 48
(k 6 8 0xa327ca920a91096cc5f289089a95e2ad1ae728295aeeb8293924ca523e9178ae417f253950548935415722fc82a7daf01)
(k 7 11 0x9f03fb5d3a5290d49480c1522b30495f29d6b90549522bf082c05ae528f94150d75a2414a9178ab4394275ae48c15d648472cfe022943fa74406c2a687f56a3482a45e2b9115434166919297305758a512252accd70bf92cc41829d6b8bf48c35f21d648c343f90a2fd134894aad0a6cc63ab978842a4abf1724e5af0523a82c4e0245)))
(br 95
(k 6 9 0x1010ad43522f111d1af0580856a44b978c6c3f93a2031d4884e8fe931d2835c8791f29d0f9455528313ab36bc0c3c4b34545f44d27489013c4779ec78c5572a3)
(br 85
(k 7 11 0x89c0456972f11f2529013bc968f2f15ca8c8f892cbc92c15221ca788f180cbd053a54a10e4f0e55197c9f8e9729fd73030775c8d74fd124851311248c143951d46912e90e978844b24e52460b4f0892b4c57c8d73a448ae4c5828c52b5e32f2f856cc492a0ab320b0d20a474ad78ba4fe3148a8c52b5e32f0c578c4ddeeb)
(br 65
(k 6 9 0x74bc42960b1b23278931304e515252b5cf174844ae4a914174a4aa582c0c414fa3c4ef48848bc54a20274c143f93e8fbc572a3)
(k 7 11 0x1030d78188191a9f75c1463a0627dd6c91722e6062e58e27cef75bc414652922c523e0a274ad28d9214aad7896c818c746c27daf030d7246c2315253a682a8bac629ae5c8a8ba5d68d828d70ad2a3053f905498b0b1546eb648e914a274215929ca8dd6c512212252b1d0e3a48722a8e9d27f75ab446cfe2727f7589363830c6c56922eb25a3cb1ce64b48525a8ea7496a3a7951ae5e337)))))
(br 62
(br 146
(br 105
(k 6 10 0x47d2f0a33f821cd649d2d5e9792182bac838c790a0b010c1528d74f89328c9f079888c260a94b235d0529f132064fcbd0a25eaf25f2744c1cb2f4864e89a3d8ef9)
(k 7 10 0x10740c18248d155e22aaf89bbc90921758eb26ed78187cc6c6babd0341c143947944df23e4ef8d8979137c9de9b6386ba7c9b8186091377a6c9184bcef398d679a5a7dd6c92362a49f2cc938187b07b4890a9f758ef3e419d4b4887942bad46bf))
(br 167
(k 7 11 0xa926c3960277c6c137157c8e580abc4d98aeb10d15542a97155191b7c87b28c9f09f28ddf0d75afc46e0220277c6e1a49dca75b24499414c62a4861a28a42a2b0d7c842c74e580b4c35d8a4e4e513f2113f9ca42c51294e5af0d75811a5fa7e52eb7491b0611cd5e519524d8a33ad3f42c84484d769ce60305)
(k 7 11 0x26ca59898aef1de4194af925e27ed38994b0111b3ad0377913809d31d15e809de1829fd2c6bba606315013a4889d240d8319469921d72f484b94650169b94262d32fdd67c89888389c6498afddf151ae8998a26ea5891b0bad7246cd33ac69cfc9b31e0215f3f1726bc0c4fce59493f8ebadd305)))
(br 48
(br 95
(k 6 7 0x2153eeb1a61a6854fb5c8da066993e4049f51ae47587cc9ceb969033e4ef8d949404fd262599ae38be5a691)
(br 105
(k 6 9 0x15aeb26256abc56b5c5790397ae440572a30ad44a943f95e2bd1f5186bbe626166f90a5d0566fd40e5e1732f47cd782a442b55e2b54a2b4b3758712b5ae9f)
(k 7 10 0x28c9f09fa0a9481851a06b94f8d757a0c225f2809461132f091339831f10e3c946ef8194f25a729663948981cbc608ad3c9caef7581ddaeeb18a4ad12f92424864f01062936eb898e5a5bbd5eab1262b4894f89f6b8c124289a0a85102a34d87cc7cd72cc89a2482946c539522c9)))
(br 117
(k 6 10 0xc934d07059b24d33fd3c2a49d2255664848b244eaac44922d35984e922c981cbc4565e2b62618a87a5862a4592ef0a3206871014766e7f4e9390fe9bc0c3167258e2a81d843fd2d22bf)
(k 7 10 0x41a94b90bf315220f296b154a41d734b13e778a54741e54a4eb5e0a23ed76482766297ae44ea3ed75fc0c5c992c7083c14bf0777ec4d222b488be54a53c81afc48a072f5c854a3c5f871202b93f898994e5077a3c051e9d1ca1dce52e5fa2fd1f81a45aed3))))))))
(br 99
(br 125
(br 79
(br 152
(k 6 10 0x1357e94323e228d2227e8fd1aeada191e4460e79026a02a5568f15ca8c1af25969fab126a648c992a0f2122a1127b7e87b1e28b5694651daebf)
(k 7 10 0xfd0e711a3a0f2d20f2120e15a88be50796a436d064c55219283492a5ccfc255e2a57e8b91eca525af909551c562203ccb6971122ac983cec9087ca2b4b2fd219292524a6127e8aa467118a4a8a31ed72f17e852c7d378884ac44918d72e622214f1529e60f45))
(br 87
(k 7 10 0x294398ce950cd4d9161f48922a52a54e6990954583e6af2139ab422c734a84a9cc9b90b0452982444a5989311844d68a98c54cd9f8ad1030193a8c3f4c11dd2a49c406234b0ca6b24e879cd1ec31fa52d5a395113f63e14a90a3c52a8c35946fd93823cad11f11989b4929fa52e22892961e87)
(br 71
(k 7 12 0x41d2564c8422525438c99082fc7943c95232702752d329a687a589182a9444507909013f44c47d31c957e4c436893be5155f8c92a479266432522a60a555a1945b4154a1744d64f0d13125af992a224b511609cd62d72028284e9230d0cb2524a7e90f88a6b3125562c3)
(br 95
(k 6 8 0xad33456b5c669ae43e2233527152d77e8fd3c51521e7e90f8ab5d2756a1c1119da4e7b5c93f27e939ed9aa3)
(k 7 11 0x21e9912afd043a744148742a9443ab57220e7ec7d9a087a5a95ae8b0c9828c966880b35fa608ad1fa7295a652428299ac98f92124e95096a4a7b2bb31889254c5facd87a6c262c94d9055285d5c8c96689a93164a6c4aa944ab34405fab92b864a6ca507522291394beb9056993314d8c52b49552852a559a0ba529032d5c95c445f22e4ad15a6552a1e3ea3)))))
(br 97
(k 6 9 0x7d22418252c3d2a2c44fc3d72fd1455252a1632321e4f9c5728d1524350a43c9f3890d4053209f8394b1915e58c343f54b01479071074d87952a1572f1)
(br 139
(br 120
(k 7 10 0x1224f9930d22652c048999a4557212a9f23d4a3145f91e62cc48698af911e628b913ec569a9672a311e2724fb14404c92d9a6955289f6689ca2c9f2721e53e935cc1c2270d4768e6489bc752d1e4d326e4c62b2f12f458fe43c4d4aad)
(k 7 10 0x9f23cc56b89f13f0d12f5293e8914a35d3ec569913162548934c92d22d5ad75f851c4c44a944793ed708aa7dae27d4aad64be45294635ccd12a4491ea5498cd236d74f841d729328c46dae9f6989f1ae54a3c1edae9910e5cab49397266a8d7f01))
(br 146
(br 95
(br 124
(k 6 9 0xad15a7d07b1469393a441f53218d1e358912b516518518e29140526af054d1c8b16224d5e7d4788f24e7d1479ca2c48e72939ec93a4d321e48f2643da448aa2d5ad7)
(k 7 12 0x11d49c438a36684593ead28d7228c8f0e23293549cda9957cc44f89f479329191b4bcf6d710e5062a504458d74c89d2650d2250e0e2d74fcd4328cd35ce25c8af44a4e622b458c74cd2261264fcd662b9126454cd45abe46fd0a90f6992b50e22a9957946ef))
(br 105
(br 124
(k 6 10 0x25e9f1554cabc5293e57b141cb2f5792f51e26394912942bc3da44ba4994a295927d93a3c4153e14b2f22c196222e94a9947889a5e4394a8f0a5479271cd320e69923d26af2429b92197a7cfad7)
(k 7 10 0x1ca8e91f1268f113315784591e4fab5ae54451cc44590e49ac572224569134491328c9acbe625113e27d464984fab4c515a4ab5e82612628992f6b91e35d2ac152bf44855e8e84aabd21938a911e4cabc9b91e4aa7daf01))
(k 7 12 0x19aef0a5304b18e8a0a95ae2bcb90eea50ad52d2c5cac6624c54166bf46697235cb93154a1033eb5df30511d12f43e4251cc451a3a2072f93a944152f52907475314fb5c4d8855288e88998a153e51b36022b447a441ee5e89851a769f5692744d1ea50c260883c84a3988a39391f4be269b15a49852cbd3652d1e1c43cab4909f53ed77c866a4c4aa2666a6ddec9)))
(br 76
(br 160
(k 7 11 0x1152266697e891ae9508ac75de2fdf21ae1e6630f13157a26255aed315e0cb316bafdfa4551d24e89d849792f529374397e41d2f89cc5e2ad1ae8990f14a255ae89b4c24c7b6bafdfa43cbf77b14b6848d7efd89865254bf1fa97a4623cc952cd4e59386bafc32a944394615e6b9957f35988568ca69a1ca34142bcd732afe3b01)
(br 174
(k 7 11 0x17f1d778bf7c85891388d55fa2aa9da271514b1d78ab48a9f234cbf0b11e61e226a56986508b32abc9ab5d7ead7e91512f2bc8752ab5e3311f2047a95a648cd75fcc5fa35e0ac50d33c505479053e8bf3264e4e5214d4bf325056b8f10a5c44cabf1e22bcd75fcd662194c93c435dfabf4163b01)
(k 7 12 0x192254ef5fb344144ab4c88afdfa26abf80b5c69a428a90d41462b4c3e5aebf7e89cc35e3130bf7e852cdde22469fbc61a43cd3414bf62851b244151ed326e9fafe031d0ad7e8fd0c57e9e61e10f27d8afd047996ab016990d3e423a65aac041ae2fd555a44845926d73281951649b5d8afd5f85f9470164871194bf23c5197e7d28a2bd4a1948d439455fab5e331)))
(br 69
(br 174
(k 7 12 0x56b5c5f98b1314b3114a4750f226295aed323a579116bafd5a2951d62835ca53cc3c1e4c52254ad30d74f8d756afe62fd0a5519151075199447a963233448c4d2a2445187952cc424547136282fcc315192244519847ea5e7952cc45f92312f3ca965a295238ac4c14643d0d4a1375193989a96631d56bc426e28cad96a470715a47b4cbf8982fdfb3f41e3a19ac90af7eafe620fd5fa7daf01)
(k 7 11 0x8895ad74c417ead8ac4c6997e4a93107998c3c899131e4956bb4c22a616bafd5a09f6bb4c35cc2bf62bf423cbf8993144d1d3f4c23987eafd9b010a51f60244d2a28c518797ecc451c4d8a0ea3c939a1a8d7241d3722ab917e3c87e9e50f3125e4fd2383923295fa41d2f8ac4c8a91352c755af1))
(k 6 10 0x232ef4044f90526280bc48e9cac9101499015494ad347c1c0af49afdde315f24e452a2a27e0eb94c5e241c5296c8ea4ed380a8c2fcc97c821e46c5172a514b1d14a91c55e22951d39602ad1f2c1)))))))
(br 107
(br 87
(br 125
(k 7 14 0x52c1ce1e1ac569fa4858273ab9154850fa18cd33887a4e5b242829cd1e2aefd13598c3e5f2b0471fa5f43c569834b97890a2b4b83a2c87a2a939212630f456222871549d0513133b3445cbdfaab22a4869611560d2e6e135a1c5453e2abf18211e6d92d2c4ac33cc5facd8780db2147c94fd938989cccd1320f990a64ad10252b05174b133279795c4855a7e87303cc855b4b9781c62a90d2e0e9f)
(br 126
(k 7 11 0x38cbc5065e8f2ba44ce9a0d5c2ad1e22b5726a9f2ac9aa4ce3051314566a25f412e92f49a36bf17e126e9398bf2632f8a89aafce954c3c19b3519a79878b328e256229a98c335279aa4d7e2551316619512bf24b05112809014a9cda6990cd3c873334a4c547ca6a838283a6724be4e8909588be4a1895339414151f155589aaac40a6a8898c9f22a931354a8774cc4c3e4e608f95d25358ac15a6d1)
(br 124
(k 7 12 0xd30714e60a69c1cc10935fab428e499c60a8b1064789309393a3d7e0fa93091444a5319268f69957252224b48f698ae871a5c1e0ad109089393c957e4842fe720e63ed047993a422547d5889f1de972569897a4b2124a48c935fce60a99)
(br 128
(k 7 12 0x484cd2344f91b050939289524da2d303910635c8e96b50e5414fa43c97a6b054592541498cd4a55aba424da60e99acc5072956a1572f48505688b52fc9c8a5a58a52a61eab45a3c484d131916468631492973547a956ac11238288b14b49e6a40acc35a944c4eb9a89591a7c879361d297c9d0f9a98d6a4d44d4c71325448e729ac15a62cc43d2759a4ca38eb43d279a98d7e99)
(k 7 12 0xa5c343e895689324bd5349b4ca394b20d3e4842da2ca5c95264bd1b484bf2d4792369cc3417e719c87130c95330509cb95166894b0ba835a8813441c44ca04d18da1eb32529cc1c475294969627c930e28b0e258ad6721f4992528dd842e9020ca3eca51d4952646e6b4130bae0ae9)))))
(br 117
(br 95
(br 76
(k 7 10 0x1fc671627b20a80a4ad320a8096b5485a9ed6b748d307986ac622404778da0c214c61e4444ce8543acc1fe8633867978f64050543480a1a82d1c4be0282cd4328f25495b1143a2c40425a6b2524b1105fa1a364165e8bb791b4bc6e9f)
(k 7 9 0x54a1c2aab580a7c2549f9291d57c9f1564fa15171113e111438f69127e4a26b434351109bc0e4a96a2af945ab44153e2aa3ca141dd5343a764a0f641a7d6a4950515255a051112f4f94f4dd2f54cd516e9))
(br 79
(br 105
(k 5 10 0x4052534497892a03058da1452d2f0979cc853e94b38c164a48490a0b1b80a64ad)
(br 85
(k 5 7 0x2144bd1238a2cd12b45a9350308e3455ac8e0ae9)
(br 90
(k 6 8 0x52466a5e82c04389013d87293c9ca6285162829c5070712a2c54b237238691b48c954be029913582a964949494755e4b05419252c439a629cc0646e9)
(k 7 11 0x10ad12029914b838a0ca52374885264499c523928852649aa46e9468a7c04237470e3574cc94a0a4a46e2ee913a4e5214950a215164990152c1d0705088a2e622368b808919ec2554b4150646e468592891c9420d2392c149a92352e4a82c053225e4ac45154955ac9))))
(br 85
(k 6 11 0x30a4448e5e87a145c9153352a4bd0f42a2c25f0f45b448b9a245ab426ab549410a3bad48ba4c165e8f9210446a685339ca4e91145c94428a55a88545c161ee9)
(k 7 10 0x829054c982889254c482a4b4174c3c279113a50187a344c895338455252ba5480b3426603053fb248fa5e41482ba51f4bcc612582c3c7492780cbe6a203056490d3a4405d30f1057493580cbceeb510a4c8a59fdd2074c954a871d21648552e4a93878879268524a21f254ab0449857458953fab443e0217d0f82a65921930f25e1d299879dd6a1dc4a8ae7f1824be0e5290f4ca1da6b3))))
(br 105
(br 79
(br 126
(k 7 11 0x2147124425e859884abe5222554a610f20f2890ba1e526889c65e122c5828ad24a3e531ae9c4895fa2c4494a0ad226df2f98a2afb0f90ad3ca5e5fcc68e4066a18a42afe229925a4951d127313c9154a898a742e926911268516f98a22499e65e45492be60ad1)
(k 7 9 0x2231922a58c94485159292f4851588bec7292d484b49cb4f1f672a43471215acba91a664a495371a298a1a23ca29c496a8a7d92cbe22f90bf819354c64212198898cb5217cd1d1e88844a9e98a3c92921728c948e0a9911d4957e2473982a163701))
(br 95
(k 7 10 0x8ac942155a4c5528ac44548b345cb523e3622c8f8892523a92ad482a2292acd330128e28e9185d48d661ec8724e9358c9532132b10c551d2747aa622f90952624c5019aa22995989928e88a3c4bd4798a2a4d5113da2c29e6d9888b8aa4d5afd)
(k 7 12 0xad4943044ac1cfe0be7b14a8797be48293243d2b0113a4a94a4bc47d2f5295c87459a243c26335444cf2f4cbf44451e2148b34453ca7a2e4a445a28f7c92f43c5282fa5513568a56292f98a035d04ecc66a13130cbd2643c4887b3097c8f52c941dcaea727b19e3e22c45a4c870954592267979054bc4c68f4b47b45faab)))
(br 129
(br 95
(br 69
(k 7 10 0x13798aa43e63e45498be66ead0495fa17dd343599174dc599f23f47cc94b92390f45cbf4356a4c5486d56888ab62a445f21fa9524a40531b59699aa644949546e9e254999bc4566871266493788a6a3f5170db4f12523735749fb379885cc44a7a63378a84c55a47c949ba3efd2869bc45f29f)
(k 6 10 0x11b13a4dd32671d29f0f9928992d6028f0f94789f7e8214b598a7c98a75d2222f94ca0c26a0f34f88a650e4facc568f94e84ca2ead274fe93))
(br 79
(k 6 8 0x3a492a22222a522f3174a0c2964a2cca5748e9468fd14ae949507050cd889321172556b2419b1b8088326e4d47b41cc44e9ca3cacc20e624953580a95d2b5)
(k 7 11 0x47d05058c4493338673dc3c4151e4d51187a341ec992b4fec913209980a95d243cf652c92c3c24a9ac05d2a51d23a6034747ad43f4be34452ba4fe22343071254ce930a52664a4466e988a0a9511a1a1e1e43c4597c334958895a7f6482e85752ba56ab3)))
(br 135
(br 126
(br 95
(k 6 9 0x116a91664acb645430a2b4b2024be628545a4c6185696755315324c4b9315162cc59a2ea7110a0d255a92972808ad264418c38daa42e5864ca74389125c8851855a17c8954a2e6335)
(k 7 10 0x33474867668991ed4a83234548791163f91e9552b0c4c92a2562230ca095d98a2d4a1dc671fd26b30631dd3511f2b52986275a22cc59a053512a4c59afb166c31418aa72889319ab44ce2229aa249292f809d2a52929ac549c94b215268894b4e488a154b6d14343a0a74c742e91e1123c9632894b574ca5d978a574cc516ab))
(br 128
(k 7 10 0x4a93982a944196a22d4a9912a2554ac1097cd6623a48f4e892a6a831128b54afc41912193310e9338ef2325a2566ac15a823c999a9dc66a0b5311e3a50542a2d4a9b06722e6212a2160a8b528d13943ed0a4899a6726a4bd0a8b888214ce48ca54ec94b511210b2552a628b74aac4291625e92a628b7489b254919319aa6474931295327712a529fd6a0a592a14c120a99648853a49a93145a657eb3)
(k 7 10 0x1414e44d8b53455723015a2c9ba08b52ada2a5172529254a6da2c452927413463ab324a608bf13654c843264228298d0d7ead3062a1528723c47982338e621d169b0cd8aa621528acd44a9128545aac2155a54898aacce1333145afe22fb)))
(br 141
(br 126
(k 6 8 0x2949b09e3facc22d4a4d51a08b83d04d141a7c22e6212a6159a8e51c9894f59c461a25e9bcc426e8b98d044f9672522a2649559b0e6abf)
(k 7 12 0x30c72a7d071912172a1ab51234c88f52891ad4204d13fa953619c4094a7f598419673508568a94a7846d3cd139c8d3e48c27d0ab35fc144c982458a48eeb54d8c9598b516a9b192b33f88b30c52a0d1e24652c1429699214829ca429327391a340ff074c4ba528a7cc51d23a2a69e7f91ad442a4a828854a8a54c5164944288591c7442cc4e6c94f87f22c9d24a30c8b44aa498a7c49d2a2148b4cacd7f01))
(k 6 11 0x4f17df72f0c92d46089efb97a6cb309ab0d6a19260c852f25e60892be562c37da3c18252891c84cd3a5363a567015a8951174aacc598a54a8b366c05923f47e9f28f45d7e7f)))))))
(br 95
(br 147
(br 81
(k 7 10 0xeb3e4789f3171258a9f2fb22e2e4917d8774c8f13e8b545c4cbf492bee2a0e23eabc8aa4a917ca4c203554c866c056a19c773a448bf5f60c511e9ef10c548a025549ad04ce5543366a64d04ee9910166ad4809fa74972434fd48beee27b)
(br 71
(k 7 12 0x990f9899f47c869c95f64452519315315329122aa790d0c7250b6494c71124a937c825acc808e925501a0941404f99298ca09f278a02934c893056a028759cd5f64349ac047cc9492a6ae924a1d602935aabc589475a9564453a3a498c04f9126b3222ab3f88ac94e9135988958a91159bf46284ad8a713a566f126a4d52b4489323674a4b474445ee8ead91118e973559c044968e495153149588be55ec3)
(br 61
(k 7 11 0x122f1698fead3a42e5261f2505fb25489847896224a19de2915690d315253c5527d1d24d4937e833a45a6fb2d42cc495a6770fd435254065e67488789d2b566877758673acd3055548ff35139809d2434e975a3669c8c055569fc80a1a92baea28d9314950169c450e99)
(br 141
(k 7 11 0x10d3a49680a64b31d2259667f0ce3c50a19dd21d67719d328324a48c41a024d64a770899ac0d321fc80932d38b8671d2428f9405325b61833a5494a65668715a368ad59857ab5f215e9923a92a160215e9930dfa15b3548c8919a57acdd293)
(br 151
(k 7 10 0x2d66b014cbac405323a448a029961abc9296a4c859bf4599d24cc05867f0af071619fc23586677e95aab1d659861a065999dfa275d215e48acd5a44487a0256cd46312215f3548d5a555250af989d735809ac1d679339a624a80c453557acd3287117488f24e9314352581861bf4e926448972ad3f899122ad698992b4808e9a5acd5e93)
(k 7 10 0x990fa83166cd1fa265d2af28e1e280a66221fdfa20c2bc83a3a65d2c315a3ec8698ac37eaac4d5321f24066a99928c30c68183cbe4f14056699888a488948e83672cdfa2ce31a062bd66992467da75d287))))))
(br 139
(br 141
(k 7 10 0x1151465693186bc406e9342c041670142a2a81931454b378a1c569634c546809151268aa6b317892541413ef198cd5d2b90b64c443c0442a6ae94582bacc7b51b3451d3210a9acc41fd070d788b30b378a3e024748ecd4549fdd2c3)
(k 7 11 0xc3097a4de223af14552240450e3a8abc572ad26a23a4fcd59a23af161ba4489155c88ea9b013a59aa3080b0ccd4c8f11e28b1e31d56845bc445a0ab924acd74c3c80a4a3c49a9e28aa2c78a2aa30da829510db3f9aba57212580a8c80a6ae966c0c51a4a146f1146f989901126f11e28aa8d72d3))
(br 155
(br 67
(br 117
(k 6 10 0x125115988f94158a80843e6b051222468ef908559c064a990f9454a3bc44c62a8d22b41459534d5154c880d4e4aad129474a2c8e0a2150392880a8a8da666ae9)
(k 7 11 0x4048a943445e2ad1fa2ce4a3f62a222ad1fa74a243c516b38e91124b013c4e91664c94f5056b4d516fd98c3c3c532262629668b0899898a18b1d59a65fad31fa1d26d92912214ad8a8e9116748e94ccd44ca2a59c459b0305698b15a7878ab5013a63a0fd5895a9348c458ad4c987359887d15e9930d1249449a22c37c888a2c56d047ca6b25222988f9a2a6a514ef1e3358ea644ca02748677cb0d671b))
(br 51
(br 97
(k 6 9 0x1661f4c54fc6ceb09898b1b7c925315d643d1b80a644f8891353691259a649aa7e361019aa65d6e9)
(k 7 11 0x22aa31faab23634ca4c6e9e9f20626459946558854fc942cd4628cb34fc6e762cc78845a7dfb310a33f6aa27cab98c0448d114d53e40d56e9a7b343a4a33e8f93a56a27e59a8c3b98d32af07d15b5ae7280cbc574c848acc4c98c3091a832ac3e901455568b5688ab1501202b512a48c948090547515628c592aad46214f140d4515c92a744c902a320a8e89d92aadd2eb))
(br 59
(k 7 11 0x21e69a64a32e47e85b8793f51b3416a2ecc5d22ad4626b0f26b01514488c646c971d4cabc4c9153e5461a658cc498a65fb13047532e957898891a649f8eba4f98db0c2a5863244758a4d6631b087cd60a245f32511d59a624c65e8dc0532404f924a6292264925476029911d80ad4326724e51d404c992aad46132258b223781515070524b0113a225234c93951c75d2eb)
(k 7 10 0xc309366c0ca79863a4992e60630e367f1225cb4c1df25569d222b69234429354caa446ab6363a492ab48da64feeb07d56895b0c634c8a5a36e921e1f5224bd1b80a64809323c4faad49abc4557246d9a5789fb1474b342ce02af4c8f92cccd5a84a9fc81a0c6493510562a02c935892c0d06991d280901494e941ad5d6a3))))
(br 163
(br 51
(br 117
(k 7 11 0x10d16b0110510559c065e9919a4b50d18a98a032f789013bc255e31f9ca8c8689a98485808a323e8ea1a8b28a86a65e2ad25a8f8ef98896cd6021454cbc478a54ef86c442ba8533486a0aa2a6af14c89f619054056ae9146247451467d22296a44c2122ad101a0a0a9928e723a499072a315551bbd9a2230f2435527290c150b25)
(k 7 11 0x10afd3bc569464590d405314cbc43f50a4c5e28d9a6871463bc988a392be459946f13e87c98c405059c84b1dca2a1de2b328d321f280a64a33a459bc56aaf0f1579018d898bc44c66b0110110ac598bf61ec31d27e8a31e251ba49894657bf67e434fd1e2e9406364c52510b0120298bf45052192ba61ecd))
(br 67
(k 7 12 0x3c4cd47478a026d2ccf91013bcb643525404952148698a80a6426aa2d055278ab516eb17275b4c66a3a2e51d3351209d9abf44cbbe62698789fab922278c74809e23c4850855ccd5fb31459054444591b4cc0441532e9099215662160a215d21e6232575c3c7495a3bc8b21e3091d4c5e2b34c89910d2b5d67ca2c4cace363c42024abc566991f278b0d1eaf)
(br 59
(br 117
(k 7 9 0x24aa91059292588a1462a02404c51224f9f682435015a9013e4af0fa48c7ca0aaa96bbe4aa318a4466225f354749acc60213a3c95f1146e1a18c9f13e77dbc80922af0632ce024d48582c3e4a991864056a43c9f20c4d65f014c91b1e4af2764ae9)
(k 6 10 0x34c1627b78a2ca314674874c3d6392ae44587ecfd46cd1fa519a7131013e636c32ba748b318c8b1f278ad51e2d4ab5190124a9118c5153147a364b4c91b3a4991f278a3d86af))
(k 7 13 0xcd30c7ca362e45a9f6cd9fa8c568f127f13488932a4a35cb4c15325568794c84f4fc92b4d0a152e9086992b4435014950a214995a95a495531b418852d47490d4d6224050d8d8ef92aa4ab3d85a93d3f51bac569321124aa650228c4aa64f221ea58b3829e29930ce21e2ad3e90f3f4369864c56b0116af124a41495495324056a61be51eaf))))
(br 67
(br 179
(k 7 12 0x809e236a2c45a02cd1fa788b380b0c809730334c22a719892d1554ca5b3580bac4c91661a063a4a2aaa26b554ac45d71f0eb568888ff1d23b031159191b9a90d4d498c5622eb4cbbc809357e8888459edfb355c919404e96691b444fd3a63a202992b4e90b99abf4456068089977c46624c44065e992469aab4e9202455351df5598c45d70f)
(k 7 11 0x224f91399289aa65e2eb2724087ea0b2513156a666b030ad4596619cb91fa912cda6122993a488ab44ca6b0120325759012232524a80b345564a4c5118aae6072f0ad92932495d622a9957bbc26525a988e91f25a5911a78993ec669d7252322ce4a7d91f4b2222e525405fb4f9a84583c5728b3d8f147d3c22e227e892acd1f4b9883f692818fb9acc43a51192bae5f0f))
(k 5 7 0x2e4749237e880cbe36c31354ca2274a3e172f122b313a4968992d4c39ac065eeb))))))
(br 87
(br 131
(br 79
(br 90
(k 6 9 0xfa1e43e9a4a541b44184591a5067da5448d2a9907f599363ed2a17506e910622d3752c9c8eb3a501a59e283a3898d2e4671)
(br 70
(k 6 11 0x52c4aa6461c6422e9646e6e2b506f11d228c38c148dba66e41856879389f696930c545452d8a86d15e311021c79a59e28b30ce222d5a334334f1a2a553323146456c616b2f9c48ac4696fb)
(br 65
(k 7 11 0x3948ca3e94c147485151588d8c4464a8a9cb4b7d84364274d1490c55e22c468d2c929a34723a4368b23829c43ea4a255a21f5253ecd11f695888d152a8c2a63e28a98c8490a6288cb6961849b0a50f23ed15d31f15d3e9a27d9315161a344fb1f5318ad2de2ad)
(k 7 11 0x28e8fa24d12e41c4d17e9d258cdc495d6504d174d2d231a2569721d34112d56a2ca3926d126288a66960faaac552d2521f62b4f233454c66e22d3112a56d1646f11265292d14af114a2cc56c615aa52e29325a8ac4696fb))))
(br 67
(br 105
(k 7 10 0x26ea7a8ea30fa689f6830c22553218475ce49ca8ef16898c518a33e9f623ca368901395327712124ae53c4fa4c8fd3c5a27d899105a3c94909e28ab45d7530a5518fa395f623a80a0496a4e78a4419546a5688911a31d3944ac0532b3)
(br 125
(k 6 10 0xa999ca30a514b4ac451e519321064aa9496c46c69108fa96f12971545896d2c436966559ab4233159d838d2c41aa4614868a2ce4ee5)
(br 120
(k 7 12 0xd130c234e28b0ce254b3294cb390a2accc5234e2315864c8599e5a29114a478e27e896a47491d659c860b010b3a792f514b916d3748c5762686a2a4550da2d2d1643477a269b90d4c697154c923294254a596994599e5a2ad1de45456d14952969e618489a51911e74a544785d8ca95a283)
(k 6 10 0x304b144541a5bbcc30efa599a8ab44445862b47eb0c4c8fd39501334e256a2e468d1d6a584f2a655693154884b462cdce28b0e24cc8d1a2a67d30c96a2aa5b450705))))
(br 97
(k 7 10 0x414f14dcfb0b53c5d62d4a3a3a7933acc414e22d4f13a9230cd46d86022342470538bc5228b097a0a913383ca44a3901919f6953881e2d148a032f16a78d1d327716a82947789f68f1193c4cd2628eba4b211f551d31d5887111a31a7e591554752625622b11f8f12729ba77051dc48e728bbb8cd232e919a74c7c5a92d78ac68e83)
(br 73
(br 151
(k 6 10 0x28ad316a2b5e22d8b53c5d64542e5222e5ca3c55b454c6968b0f212b393941ae97015aacc07148c14568712b5a2435154cbc4b5a5891394ad2642e662d12d5a61fa86ab42e6428cb95f73f)
(br 163
(k 7 11 0x22c90a96395d2458e968c64489161234b3c8479f4d141c144b51d49672908614e60a1f56249498b44989d663a5b4c226749649b1ca74847a633f80d2cb652cb13a480a1a74b05063a47491d90d742028f25502448e941ce4ceb50d18c90d1a32d2e24ac85d689a6222c992d68af1)
(br 187
(k 6 9 0x3c49c9e2b11f2788b524a98bec91a62f14587959d2c8c925297015a86898da628a98ab4e57d9311434c55b1578c843956a1070d789f6e9)
(k 7 11 0x48513968aecb49fc860a92c0474906829f669b94699f63c4b5899d25909e788e97d8c15aa6c48925729278eac420e721d6a7c1602242d37288d0ad68bc454d82b51e25a9f6e92c88d132f11330506b60a42829d2b52a6fb4d939474748fb5cb95622b492a5b011323a5015a9f65516a44de255506809193a5ca3a55a7d1ca3ed5a74ae4928ad8acc6963f))))
(br 105
(k 6 10 0x2542030514a959c8ba8f0979c4ad489234a844df34747c94435554189298a829c4ad4888abad274a897c9d1ed11454a90128ed1254ee494d12b456a54a5c051e99)
(k 7 13 0x1834b40472ba474a2ca5a0274b44334c11cae9458ad0f26692a394956095a8b15a4aa66468d13228e7126522095809ca3154748a2c4aa651a3a41f51e2ed0455d4b47c94d141c14478a54555a28a98a3c4fd4b89a6254d3fa2ab428b472469631539389d223c9580897cc4a5d144be2aeb56d751624474a1a8aab44860b014c8912647f2968f0194792e696ad989d68b10291a8e5289d2ca0da2f1))))))
(br 147
(br 125
(br 116
(k 6 10 0x2aa94b942ccc1a0c948093130656494b51e5669314d4bdfa9492b92a949f8a323c8309559a6267958fd568a2a2424d6ab3295ca12b1dd1e97cc444cfcb30ca5aa960335)
(br 151
(k 7 9 0xfd434254ce434aead11ee505195d02528b2c34adcb52652c49d6e6b010e64983cab449b9452a6b012b90d3949a9e4729950eb321a3f61e10325728992468114649532a515756dfa518391caa54ccd60277)
(k 7 11 0x22a8691540480c36af4b0ada296a525578a90172c849a94a43ce5404ad304869f280a8c39452c04ee5550f3950159a3e965045694618251d95413c8a0cacb347a4c989ca405673590c9419d0151962fd)))
(br 120
(br 97
(k 6 8 0x2cc4bd8a599c446c404ef2f68a644852f988f92ce1a8087c94afd446268f2aa9a8f219d014c88086941a3d4ae9)
(k 7 11 0x1134c5010b94c50143a8c3165aa29138aab4e90a55691e2a6a52cd0f4f25e4bd614c55a21e56a949bacdd2474978b374cd6023e43e95a4ac5447a9474acc3a56687a7a64405323e4a52cd4613335295d2b521a909355184c9dc29532cd8d898c542049348cbe7cc34519014ccd65e1f25062a3e51551c4ca39319195b405319acbdfa1266296a0ce999aacc4dc838ea95d2d1))
(br 124
(br 90
(k 6 11 0x1010e597962396960b669cbc1d4f34b2c68e4054b251ca12652c96029921a4e5a24360224c68a964aa325a26ea5a4c95928a5d1d23868a3a3c44d267d294956890d0339f65f2d0fa52c9602c1)
(k 7 12 0xad264518c106292b4188a3d865052f1834b1832322a6292b1124a96a95a2ab14a53c89a031112fa08f25152f8894a49c9452926a33e9014bc86a2a20c791dc4894a8792a8da22623e8e552d1e2034b59c9532d3))
(br 126
(k 6 10 0x15b31434c30ce2e44792ad1588c3135988d1a49e65e1667928ed174c3c26286a032f44d1e13598a46b11471309899e7e1629aa467543d013bcbda2ab)
(k 7 10 0x8f08f11f4192ba44d5234c8c161a34113318894a22495295a2345461352951ec312252b4582ab0b34864a2548f28da24d488b952525492a42b34cb4c4a859a6321929251024aacd4646c90c949286314a770eeb39acbd324852f21a4be5a8e8932964b4b24aab92314b4792a6312ab397cd58224ca5031cbe622648952cd5d2b5)))))
(br 119
(br 90
(k 6 10 0x1130f9396974726286a022c4cd2564a99075cd4a5558ce4751925a25a83069219574b75c968e2629f4748ec04a390249ce47c94a5988324dd7259ba8c338aec1)
(br 76
(k 5 6 0x66c6c66892d2d153cc3c8894a868954048db466a4dd4b44e2af1)
(k 7 13 0x9bbacc551aac52e2219c47982454a322ac18ca1d0621a728878ab044794643e9f11468223374f93722b4f43a8c2966e3ad0e28a87a589ca1e26ad789f42c4cd088a36a510f155188744d83194191110e89b044c5013e498a3a89d7480875a628327e234b26e47531a3ce65a21c98a3b378aa8d5626a14a9f9b8951d6c54d672a308775a2644e3a1473721d138aab5e2d1)))
(br 135
(br 67
(k 7 11 0x264e90ab15a834f83895b15294c14591107966bf474c148aa6a4d4caf159d3c2728ac149cba468b35fa1723a4992b66eb3295e31d097856d2e6f35889d24942a68e23e9611e8d97cd6024553578849a8e23c995287da965f491472d737978b966cd5fb310773e8795998222af1568ae984a914a82bc5d2eb)
(br 155
(k 7 12 0x11d163311352c66266bec8e99ad113166858cc44ab35a2671117d901494fa598b316266966335e2d18e90111d3b89b3e87759c15d646cd11362cc449766b2f1fa78b347eac662991d61118ebc4f25743ccd4eb97ab426b31978eb4a962c124a52636494ce04cd2cb194c15257586294afd9884ca051108b27e86a50aea4a4ca3a224999e3ae9)
(br 163
(k 7 11 0x4d8cd44882a4aeb4aa644aab4c10814d92f4851d4943ca4331498234b598a7ce6e91fa8083ccc5e28f0b5344495d698975d24948087992bad1d0fd4d65f314c8e949478a0331479dc92a6a1532f7e87ecc51d7489293974bae0a23274c74569d2eb24274cc5e2089688d198bf492ba59a67)
(k 6 10 0x11588a02455e3211fab11327ec14e912512ad13387dc95324a44996652c95d2cd20a495d207d92c1492ba4eeeb))))
(br 163
(br 120
(k 7 14 0xa53ad06e925e21e8aad0f91724abaca54fa8c0ab20d8aa52ccf908e418c555bad462ad1e25e4be8a4a875cbcf2570eb32a1d5a8b09792aad4591e3ad0e28c56c8c98be451bacb33c83ba8c8f6983bbacfd12ae914a8f55b442543892a572ac20d3e55ce54674ad4869d21a482a6b2f688a511e3390f45568a2c8d2a99)
(k 6 11 0x558ee33cfc8284ac944a8aea32641f4952bb056af9062d74cd30c22633c8d2d9c99ad1558732a4cd2648e99ad18284492a7327239b45a6fd))
(br 155
(k 7 9 0x41a25cb3f74c1414a56cc65a828c511aad72be423b052728eaaeba234338e6d34c898d54544c1a2b95f6445131a73115669c75a2fd111519321a32d1a2fd9c89acc4919115994b454f868a645c9a2a31d652ba63a4444a54b2d0a352c755af1)
(k 7 12 0x1053ec254835296612a9926ad175bc44489928d4a3f47dacc3ed6711186928f14cc8c749117e848a8c8f265e2a5a28265fb231397e9caf9898a31a286a6a4d5d24cbc5d61f6b33042cdf7111257e8fd82c8c2ae724b5352c52f26ae978bac444e97d9e23ec4ab45facd3384967296aac0cf4544e46fd0ce529f30512344488acca5a2bec3e9a24c95a4e5f2345d631535514ad15a6559bc50f57)))))))
(br 119
(br 85
(br 117
(k 7 10 0xad24a954bc20d47170d197841a3ad15183c55b2f09ccb5413c55aa38b9fc4d92a688969cb3912d3958b252d49aa2a809159284095672131a3cb622d1519dc4358221b391e2c55188aab65e2a487a14889caad141a3830d0e961865ec10a61858aa39288a88d444fead26a4464ac123a0ca81246723145298a61969357892d18a798aa8da287)
(k 6 10 0x163312231d1a22224c62a8eb450f0311e25a8f1a2314d1b1a3a23ad1899dd4a23a8a9dc4b5e28ac5d7222681c94789318a91514b1d81b450ea3))
(k 7 13 0x3051b1d666c9424a4ca1e3a24a8775c442b62e4c91e15a51cb48e95b1b23a2ce516d6a343dd66699d0e21c4f90f1b0ce46d0343ceb43c44519d7071d615b1d8da1f1723a4c53521a8775a64f2f10793991e11740d4b2f20e953f90715a49cbc2230792a2e950479792a9f7592545c758ff0766b2443e624a94611e3fcbca3528a3255d60398cf018da7c42a8d9ab5))
(br 79
(br 131
(k 7 12 0x66a0a74a0c3f9e23343fa6d9212a748cd19b2333a6d6a224b923c669d247ad43c4e28d1e228b238299a4c51d24652d15d28320a415d2344f11e25160a475d22259a8d20a6694574ad6466761c6c3c5115c83ebc4fb5284c5d268a02a55a8404fb9da94cd64a8c7883ca643cc959224ab32e48d07161bc459ad42155a5aa4ac92390520a7126482a1506eb)
(br 139
(br 105
(k 7 9 0x11b2c4a312598925598c510a4cace6a870688d192a62f90836285f20cfa4abc54606117d4697bc55aa51a24755a3451b4bc51a5ead9887d344832545192b1b12aad8683e92a68a8c13361214fa28c8559c164aeb)
(br 117
(k 6 11 0x46ba4b51a25c842a1ab32e5d256bc4c9105216364d486bc5d28312f2b5e2748b30853cba64b0f21a3950d56a4a4143974895282ad20a2cc832e49578ba66a25e92ab592ab)
(k 7 12 0x23b1b40c818b920a9aa3b378dbc4fb11d789050e64994b1d74c3c1f6d1405462373b7484aa8c4de361e44781a1ee966ad40e71b14f4ee6e7da8d4a12aa366b242629fa8d7224ab92545992ae96687493145546b9059c0dd2cd9a992ab020e6af174839c043c498c066a99878b53e47490a9a885106e952c1426b3187842acc7d314294b39aba66e4d452c149a94ae941bc636c3)))
(br 117
(k 6 11 0xd124268c9492c0468a4a6990119a978c9a3c950b111014a88292b016989292ac92d4929e4494f28716a3c9dd669925e3c92a1e279222952c4ce444ab43ab4928929dd6a4151d49492c4492d1d56e9)
(br 142
(k 6 10 0x4de62889314dd5af10cd1724690606768c455687988c334466cc455c968e34c88aae6efd125a38879b86744556e9)
(br 152
(k 7 12 0x61c6ce9088a1e6b0109b2e5a217262b0c41972d143bf4a58c3484699214692192a5a87336027887919dd210e8b1a2cd26c1e65e66b0cd37ed1c52e2230c9288d9aa1ccd808992b5e22c440e222acb99a94a8713268b35fa0f255c0c52bf5d337)
(k 6 10 0x24b1111162bc421c951f6465291f011a2629063c8c53460a21d2afd22a21c7f5681ed66797e822c7992aadd2b91257e9d24044a8d159bf40f2ab92ba69ecd))))))
(k 7 12 0x49c16a64cfd463c4b532636146b593d7c788929314752780a956a16aa364d2c29487518c993bec3c44c93f4454a4e4f158a0d16c30408ee7d14f3e9a31d2024cacd0e0f14448145c4c7dc9c87097933113264eb34888fa7e831f51d1e27cc9c4596a3ec4c428b53a8fa931a2394fa8715a49e4a4aacd4ad3))))))))
(br 139
(br 91
(br 117
(br 130
(br 92
(k 7 11 0x7d1227912249cfc4993a489fc28cab489bc4ac91122275af3f2f92334c72aacfe1ae9d1ae91379ec1cc7b24c5194a49cdcf2294a31ae7b1ca959ae9369885394d70592f8fe915586ba7455a44df2f0fa62899c44c53a6561d341445ae8d1e222b2b1d240ec288cf6be444f191857e7b111e283d84839e2e946835966892346ba44de9f)
(br 98
(k 7 10 0x46a8c9111d51859585225f146122a32f88e9924888d2449ea39b8a517d572f139488a5474593c878a749ba3a996488eba448a651a11a61559fc12543aed4a35cc924a9787d46aed324f4f14e878a74990718ea344e4e27d5187b0ee3ea8d226f)
(br 116
(k 6 10 0x891672b156156593f93f57cde07f9fa9de31d25a9c8378ff419e855d066ee511a4c87923499294fe4eb5c584fa0be358e28d206792c27daf87f35e462cc389f44ea24de9f)
(k 7 11 0x13e475ae4744fa44294fe4fa25663249109164a7c24e7e3f854b4e5e0736bb4d3e592c290a22850fe5d94a519413e532488bb29c42acc42922d74f9bcfb251124e4bb222d7538bb0a726622d746837957390999cb5c9cbc42ac6f9ca45f20a30fe712467351272f18e8f11f42ee228912278acc0f2735386f276d3598850f2736b9c53f0d))))
(br 120
(k 7 10 0x161089a163a8acc4378a3a294a9a8912b62ab926a8eba49b8ef26f2f1fc28d760bea364d84245466f0a35d86f6495b15839f2c5122292ad29cfe314ad7781e4b35f11d4291d32acc9c9764e46f48b1546474c50e63c9224e4fe34d0aad8989f474b32b5d30d)
(br 105
(k 7 9 0x97a945155397c9456972e50fa35d1235d7256c545689cd4d470d12f1669f9289d0fe9127c4fa2448a22ad86bdc2429f2429992827d0a48c3424499388993ec956607f9587f1566f489921f4b34fc949c9ae4fc3512f9)
(br 100
(k 6 11 0x14731147391764e9472140c25f37988892b44dd414c84c66ea09414c6be6f51b160f150fa20f25448930f27f0f29f56c4427cfa515254484966285568930a29d0989c51a1c4612635f42a8d8af9)
(k 7 12 0xa2d1cf709ec555a21d138698af922a12339122bb9693d226455125ccc44496725226728e592ba44c446b162a1cb2574cde0627a49567111393951da08b94e65ae92730d7b8b335c96c34868a0a44a0a5abb92a244690e3bc454887921a891c4593f87f0ff3742ab46b9ca9c846984429126f9b89d23489a0b15f2ab0d70e5839f3312726b9761c53e91c3486ba54e12f98be4779ef0d20686ba512b5)))))
(br 107
(br 124
(k 7 12 0x7344d9205996cac548e54953a735f9572713f92c0c1c4f234489528894e844d059ca2a7f0f23460a9f2728aa4ebf9589d24448b44828853d88797915414be4549cc14de8955b4c8990e1bd1f0f2224911e62a14a792464a23c8d72d04868a71c55a6889192cb55606f4c94a8325a8a94a896988d2444692f4e512a710144a944e525818c590a660abb)
(br 128
(br 93
(k 6 10 0x9921d1311a234e55394b1911a22697a254e4bd4a22444cdc3fc8d32b50ce244a0a3e7e23dcaab0449fd32d312244844cfd4e46d2311b3fc1c1f4893f91f3f4c93f4744551b37cbd4b05)
(br 105
(k 7 10 0x27c3f89d13c90a0a4c9fe7e274a913a5b1ed7e4fc9f8858ac14448f6bf4fcec13f359fc44966bf4c8416de7f13d10b053fcfc4494159afd3a0e64fcf6bf0f68a966455a210a8310a7b9fc153f1b0ee468415129d20a912f8deab)
(k 7 12 0x14a4845056ae90b34e8e99fafe7655c9c4fc9f4196a27d921127f13a5b5f8832d4f70322a43839cbc2b29f91847cf6826b5a81f4b39e9fc3fcfc8f0d69f16a8acbd9211d2cd3a225327f11207172a44852d53e283234e9cd7e26459a7448d3248d3e52883a469915991a7c8ea950627d661bc9fc8cbf3d9fc29e9f918bf5988f29e9f8a9ce0b1b)))
(k 6 10 0x4ecbb8c87d2e4ad27c3e972876984652641a373109f9dc557e14e7b294528833dae60a06d2ce4abf0bf499061a48d2dc64418b7050830de41cee3224b5b14a4f93b3f829edd303)))
(br 92
(br 85
(k 7 12 0x8a91d3954aa311f2cd22d30f13393d484867289290a52d44e510b3f5189128c1cb31489bc4762a10b15789fc468fe42859c152251cfda7011d21225f2028e9fd6624b014744d5e32f1d31f20292a3abf988d38a9052265197f013a67e05f22a6f3f0be62c543a67e5065e1225f5fcc5cb03091236464950531512078a3a6b429bc475127f101228e947c858ea1d4a244ef2028e9fd66f7)
(br 130
(br 61
(k 6 10 0x9789f1666f2fce650cb33c4ff1b17e4cdd20ca41a1ca1a3f5778a8c53d0647de227ea92729d74b1ca192f8f9190b34e9fe02d30e5af9a647d0703)
(br 53
(k 6 8 0x69cbc44d3f80a349192b40437c75669d08559a8c9d892a37411a641dac41cee3aa51237b859d8c979e34f8d86f2cc8d98f1517e41cfc7b8f73fc8e769f)
(k 7 12 0x17e8717e9311283122449bc51a0e449661669d20e59a8cde2fd260f27f20d4b1d22a83a3431c81cdcf25f8a32ccde1d2791d33f41a7c2cd155198e2cda648ca52cdef2b20e20d4a126890ff070834fa94fa21c27da29fa4c6894a73a18836288e9fc9f1bd671b)))
(br 120
(k 7 12 0x6993f18e9f89d69cd469c560225e47e271d818c714a4292f28cbf3a66a8ac0503ad9ec146c78389d2b49f8f659a154510e428e941a963a4fc98a6e9f23a4fafc9097e27485519d3019a8519a7018acec294c583a6a2b22b68229e979ae9b018a89f9519797f310918a94a1ecb30c2a542c063b1b)
(k 7 11 0x3dc46e2b0109f92772a0e021ca83819ef1901bcc63614e7b07b72a2a39515476631b3f93f46424b3fa0cc4a0c554626ae94541e46d98a2ae508307da09ce2b1b818a091a4fc8ca324c2749f919adeebf04ecc57e8d84be62873d9ee2fc2f8f67f1ca9107b9f97ea911db59419f8b32d69fa267b9a94127e7b72a74495352831534893c9515232858e9193da8e02d3))))
(br 82
(br 130
(br 142
(k 6 12 0x7bc9407b2ae4a9cbdd0319139495eec53c431c6f8d89dc6cc711b259bd320aba8a87332a2f7089309512cc6d0b0110392837a8c378fed34cb4447e66e9)
(br 157
(br 79
(k 6 10 0x428fb3711279112d30e93c4d1b1a6e8324a2a3019c9d2ac9634dc9d2cc3c8c5496c63153a40cd359e5559888792447b9a65da26826f)
(br 151
(k 7 13 0x7318a404bb449fc1ee8155a3c5d8999eeab808e972a1c7288f2d87bc04e5112bb0f7809ca5d885562cda627b0139444aecde16c81976405eeab34c5460272976224c5489bc2d90139462a44bb379a783888c711e4896c80966539122ecf7ad9018a903112bb18af7ca8bb3dd151ee9fa2b952eaac44b4c164bb4488948901394bb247062e9be827b)
(k 5 8 0x6389f3f166628d3449fc404912d9012455641a3c4091e2ed12315226f1cb1f)))
(k 5 7 0x9faac51976819a67b0809ee5e40e7a9290131672f9)))
(br 120
(k 7 9 0x9f20d8a276832769f74c0c9f89f9d855cbe4f0101aa45a213ea32ecf76287c93e7925e1ee267ba455b2d0bb6292f5682ac7347cbc2373149e5ead80c540b37ba6447996024bd131222458e42c055a20669cbc69c4c34d1b5986b41a8da249c2d8de29c8f55bddd31d)
(br 105
(k 6 10 0x1311135684953ed11254fab676f724a44427cbb4ae5e7ba27254482fa36832369f06f96cac5a88796c75a2f9)
(br 90
(k 6 11 0x3952574c0c44d2574bdc989273dd1508393cb49bc75a2f911e46ca0a367bcec1bc3dd1e5b27683279289bcbca38a923081479134102051e44d04f72f27e6a3dc47a6492847c95ee60c648dcde3b01)
(br 85
(br 123
(k 6 10 0x11124f0124af918a49513475d24d44e8fee92cc2d8fea723e03411f224a89c455a62cb44494e478c52cca71ca396028f93842c063b19)
(k 7 11 0x9992f44e7ebb26a9e8e54763228d3f24a5994e9d39683270ad3c92f44d3da08ad9689ea1d13072ab4494c2c543d044388744cb57620ca0b1546f922a3a4d21fc9d9bc5f2265e44df213d72ab4d109d53a8613a8929cb259913244a947c0472925898a720c9cc9676e9a0872cf447c4c72ba63303))
(k 5 6 0xbb23a4753d939cb011358989ccf5ca24a3066a72cedd303))))))
(br 137
(br 72
(k 7 11 0xf74050526283bc460b4c182d341602305237b85fc9c91bdc5fa8c4292792b4d057ccac7c9e2404f13f8f14160615af107d58e4a3c55abf7b9053147cafd464e4f11f2bf0f94057ea920a9d202435e2ad699ec3c5054198a1f305478649a7254155241483b15460f64358af156aec3c61a40d391e30d4284c55af13e4919de7b8bb3dcd378c368a3dc91992a0be64a23d2322442a4a1a70d9cbe60aab)
(br 62
(k 7 13 0x82b1c9f9822fd27032067ba62609cc2033f83982a334c304d3808928afb24bf39c9ca313212d46d37c8c13e5237bcac31d523dcd34c9071a6f9519ac2d55210193ad45faa4ad398c520c8ea0237906b50b23793f41c147cafd4628da67b21a2d49fc1602bb)
(k 7 11 0x19280a3474c74698d381cc50723269b047b9ac4064e48cf17b905819053c50120d4628c9d699ec3e4c17b88e9fc92a0af926ac1818f9305461f280a25a6ab2624160e2143d954d308f9ab060249446c8c9298ac918af1132d32069c8991e4d399c15f2bb)))
(br 142
(br 72
(br 130
(k 7 11 0x1ec6f21a62ce40b323e72737b84b81c944963e47d0d22a7c9f57e6283c9a67b2fd66a30731124b8d8d1494928d1564e26f34c8dafcf60b36997e56cdf250f1258bb37b26769f1337ca2a16639dac931265b21a3e91e6292e362031541c5f8b669ace760b636a3d76990809a286be4e21664791285a191913f38c367205959bde4aab)
(br 123
(k 6 11 0x7298ac90de9290a404a0c94e62267624cf90b6b38d84669a92c9d39202853dafc1f27d9295a4b5194ad66d321a2ce02565454055af110d10b015991e21512202f156844d0459c664aab)
(k 7 11 0x1033c42ada28a8d3929caf91033e592699011670d1061ee76203155da36ad7883c52d5d9a6f924a99a2b0113daf88ccf51e3c65e8fc0d5687202869923c5016988cc95156898aa30d34fd1b78886a4b2721a92c6c72a4ad37c93349c92b4c9390a8a8b3455e31b80880a4b411cb1923298bc49ea4a2cc8f166031b2324fd15808e592aae06bf)))
(br 85
(k 7 9 0x26259bc50509d232c19388910ac15d9a701286969e241493b4546224f11130515b2d5d9a6f927a15af198a324d4a0c545f91e8580823d0a4e91cafce48992c0c5691e2b6539fd121fc85598c521521266f110b017c8216328f11992a2582f7)
(br 93
(k 5 8 0x7898aa30afbe42ac05922160a4c50d2b5e2a71371835f809a641c8925e8fbe60a45486be5e299)
(k 7 12 0x40e0a7897e7f53842c143460a7890669dad46414f134d3a7b0649e22757f01939014141bd66f151905639053c44c4b6bf81882a24c17b8bf2cda73b1ee28c937c89d1549babe47c545991e85808132713fbe44c93a42c057e0995fc05a63147cc343e4b33983798e998a8bf0b2b323d0b0182885042cc4f62156701042a9cf659c35e31b))))
(k 7 11 0x34cbf17f1907b28c3dafc156712b62b2f86bc4111adb1455b963208f55c464a1a6c10bf34e56b317e698ad789ec38a4aab86bdc688d110e51a0cbf86868bc50a1a33d156649e25fc362a1414c57ead728f71127bd04448fac9156688bed308f958f64c50d55afe4af911a1bcbf6988dcc5e22825a5412f97ed31564197f199284fe82ab14623e5ef104d2cc8f8da7ebf8a88f26247afdcb01)))))))
(br 79
(br 117
(br 105
(br 86
(k 6 11 0x4d53d14a598793ec94243258a84f68a8307919c73a296b1f4a5979214bdaf2588bec1e6b2a8a6258883495a2494778f768877a14f34588c348a9064a91128ab113b4fd39aca561af1)
(br 81
(k 7 10 0x3bc3e505489114150a474fb252229486f444fb0d1f6928854e61a49492a143b88559886a14e2283452d4fb397c89787d95be4a2bee2a22b2b25efb2730d78b447889585996d248aa733d091599f7257c88da72309233d24248c960a16b24d594a67271272911359cbc61a95)
(k 7 12 0x166712c29c961928c9989f482a242c60a24c9fa44b1868fb435e29521a255f2d10a2a4ab33892507b82897a0a7b92b5cfa1df2f28a414791562165ea2904a2a0cf725145215ee2160b0d4488a9e49286b9e67a2d345589259781c61b45495ee8568c444be0a22a7d9891d25f15688979f4892543e92a0fbb59bd1197be47d941444fa44566f70389cd661bc9510a7d6bc164a99)))
(br 119
(k 7 11 0x41c98a831513d495561772d3dd921672587c442b46895a4c6232d48d56146d15a992f911d8d851b448aab5f22e62225e0fb6398c54295726895a5852b2d83bc428d1155888aae461e4ad2621e56259c6e1e334518669466f111a29e4fab31453cab40f3519aa0e1772d4d6221546746cbb9ca55e30d)
(br 84
(k 7 12 0x7da0a5aa9c1e2850558296a7153c347896a2d491a2283869050e2b53264a7d2424690d4955682a248290d21e0f7317da832528305559ae3ec9abc50520a9aa34a68729cc8b38ad54ee90ab3d9113c5053ed461f7351417d957250e25591b0574ae41353f7d89090efb0e588a372346915788f945592ad)
(br 70
(br 154
(k 6 10 0xd12e4ad1a29ea62415153c5f63445392af186c6c3dd05868a3254b58f2ad1f6d12a99a25efb989731111b2e4429cb217d8871c4b98290d25461ae41a51d86a9de2e9)
(k 7 11 0x434a32b45ca7a2545dc161b1116a7293d82ba44a9325690520a8abec7d9f33108b26468a628553c3636454d115b410713262b310689c4ad96a1a29e62f183835aec86a642c8c26891f458e5454f2ad1a21153ccc43c9ef4556a144c55a4aa8e2210a12b2d78c3472c4496a8240e7a9fc15d35f))
(br 154
(br 56
(br 120
(k 6 8 0x1f6d107dc6e92950a78292a256222cc5da55470d03ca369facc8daae435319fa9d0a2ac28d565a9a52ae9)
(k 7 12 0x325230b586c3c12f88cc61f0310a3c9768a84a8512d4539e6be9fc6e1a434d12a32f3dc9e95197ad2511772d10a4ab242daad4368a5152a455032ecaa798889fa14429167296a5b4b93cc0dd2fb0fb978798d8a8c6c3cc467a3ec9589d9ec45721621e539a8c6cc08553cc461a28c5a9065594e6b90451921429a4b9928acd4440cf25cc45d305))
(k 6 9 0x4f4c2ad3a44464a4be630f11192b2422488ab55644592f71114a9115c8b335e4a0bb448f3118687918452c45d3051d21070d689722cd1f3a43cc352af1))
(k 6 10 0x20679111929caab125889f2c914a4b52a0de3ca561af10591c62206f389e31b27a20e760e2539bc839cc461a21a6ba64a3928418de3c64669106379f43c8a278a95d305))))))
(br 107
(br 129
(br 125
(k 7 11 0x13d13d98c543262b210da0e669dadf20ded3314f628290c543c95262be55a0e645d0c9a9173f116a947c945045fcc62a18a7b829151a7251653694a254f73d80c6c22cc592a2a8ca43070853987cd458e22a7313d629ee360f725235193c9252e4ad252c518a6f14392a621e67a851053dcd5161f4891129924a8aa627111639ab458a42828839e9eda711)
(k 7 11 0xb31054651e83a0c1fc6d1e4858895ad31d21d31947874c660e6b12515f1bcfee98281c5d2b520e8884e9c5d2838c853e766f2b49e88cdfe7711699ec484478e3357497e6492508f9aba60a0712b64a80b4c8393d88841cc5d319b5a2c4d5d210152ba66e2249faa44566a1e623375f838953256487d224ad2627113f428f701698889353891146ba60b1b))
(br 105
(k 7 11 0x2b45286894b6f3d87390c44428e60859fc3498c44f71b1a2566624953d314d113b929ee222433717e90c9468a555b1507b908712247d4cc688f71588861166732a42fc953990615982992839f90568a14414c20a8c8d599fc150a27705889ee37011621e67a4965e24a1e67b154842447d9294a68cb4f60fa4ee432512572c4532f9)
(br 99
(k 7 11 0x8372c64968719f8854d6370515b46e0a2a51946d7e22a8b28654c6d9301026642c5828e522c56a34a90f64e51545b157e15a6b1254555a8b64be490a2a17e8508f54cb450df226a71314f72115262c564a314234b79c4e60aa52a3d532d29e45c5622495191532d18a20d53212f645c560e1059fcd422c8386a34c52621ecc9a193f50d1a56d6108b38d658b15080a3cad35aa636fb)
(br 141
(k 7 10 0x919162228b4681e46f38d44aca6a52b449197252c44ff051921b48b468a0afc918a545ad445b25523a48510a3791b0526e9194a216a229552b504ad450a29552c93fc0472a0a324b51e62a4566a4546d4690117f1510d91a2a51548c550d3f26a629ed16fb)
(k 6 10 0x10515a428c592a0e11556afc56b2505a1be419255d0d3582a328ac0454a6a23262a14a990925127078abec316b21c4c58888a94aad222c5648648894557f110e58cc1e0333)))))
(br 97
(br 116
(k 7 14 0x10541c8ca024fe0a215351239fc15e226b6339478883235cb3f047a34e654cb5f6c70b58091d4d4839670d7881063c92cfe45a244688d429524dd27072cc5443cae4a89a67613d38cfcd1acc8c5482e8a2214d23ccdcfea58284d51a62a149faa49a91a549cc54b1df71b13b9188ed6d3b24659c6d7e11942acc548fe40442c96b28ea2556125428894fca554d65f6f7)
(br 131
(k 6 10 0x414b52028d2a4c518a11b1b808c578a2c4155219af1242fb8c866a0af146b1c8c8955a81de3618b05256c6fb1e3471e280c8c8c98a809637dc451abb)
(br 76
(br 136
(k 6 9 0x202f71152551a7bc3c4d60228a8b7bafc3c97e2368322a8d80c1438bc44d4ce0959a9ce1e1a2791cdee112670e29a9e5760f9a29c4892558efb)
(k 7 10 0xbb87c048796a2b68b5fbdc2a6b22a4e67b8a963976fb2021ccbb7d9e217e4acbb5ac0468bc41e4e61cdee4fd76fb9acbc405e27d90118b053ed123ecf12e8fb404f115262be68e31c98a1a7f22a4f60a3c61a12abb80a342fcfaa91f27ba0ac5918b34340e6b382a1a3462afb0b368bc66b1b))
(br 71
(k 6 9 0x3998e5d8399770f809f2713146285da2a8d8088d105434e2c57884b0e69317678cd424cda2ed128d7dc6c8c8bb469f2465e211a671354648d39c3c2266a8c86d46aec8c91546b1df711)
(k 7 10 0x434224b33c94a235a30524a2a268c35065abe4829f20b3acc166a2fc89548d14688aa358afb038cfe1a235a220d8af10f29b90f1a262a341c4c522516bf21a629458caadee21e8d9eec578818b6333c8438a324492ac70f29788d0be449667933c3c879434d6c658e8af720a9a9524688d62c6df711)))))
(br 102
(br 119
(k 6 10 0x2fe4af717ea30bf3d87b16a6487d2e49578accce3c46482ce4ac947c049197e23d670d398bf21af151c6c1e52d788c93c61a0859bad4f10afa1636c98082160286c6e1ebb)
(br 116
(k 7 13 0x18e87bc411735b189ad8e77030f6214a50f2954d5e21ec8b2b695a76b35a8a72e442acd567f03591651d5948d113dbdc36c0e4a40e6a55880afc36a9d6aa9080a0f1d429074a9074052d5a82e66244c0e6a8d)
(k 7 12 0x153250a99291259c34234b92567a43cab2a64a2ae1a2c6ab06f2aec67b8cc444c4fa4a9075c886a8d07688b923683b451a1670d10331c52aee9b0712a166959a87d20e3fa568b118cbc44148555992838c92ac649e3515190705185f42cfd4323e072517617ea3999258191d53447947259fcee3211b87a3cb5115494b54787551afc5186d47aad522371522aa320a23e2b1108f5d8bb68a151b01)))
(br 92
(br 116
(k 7 10 0x3cc94e5223054d440cf255935222a58285994b35789fc4a89fbc5039a9071e291cfe0a8d1f6185398288d4160631c63cfc81cd422e7f0578b14315254d50526a416773f63905468879ef231173124a7288d22cfb40e6a1ee0b3f5f92321e81cc49aa0a4b478cd4ea46cfd56a9)
(br 81
(k 7 10 0x119989ee22a9fd051980aac456065051980afc405118aa0e529670526a7289fcd60a0a3358a87b9cc88a6249677038c925444bf24a52a22835490725a9f95990c1490a83151638ac458afb1f646d8a4b5454d4c598a0e135889e56641c31479b1c449ac6e2a3bc629de6f20d4af1)
(br 86
(k 6 9 0x17f0312588bdc1fd562a57e4d41567f9f8514fd171546c0450e2a4551a4549aa2a8d63883088c8506c718e3d88d3991544516bf54bec3dc63c1e8a4a8ef528a58e8c717ea93be2af1)
(k 7 10 0x8c91b82c048a98a54839cd5150bf9aaa61e1cca918b1563bec2a48b20c45525389e5f70310343e6a629354550518ec595a3e8cbc43c4678d8f10cefb81898bc4395052c4e2fb45845bc439506fb105395f62a4416c6c5789ed8f07))))
(br 82
(br 157
(br 105
(k 6 9 0x1f477903414f792a24415523ca0c3dd054490568a147c9e23e4f11f6830837c9e27d6883e8692a506f90fa1a506f1629051259cbe4b0a72f14aa8c3ee2a27b031de92bde2228c7b92a611e5e2ad)
(k 7 12 0x23240dd244488d44e91763a43fc4607190b351976c537907052628c8b38091b28cf7689d2b511b8085dc14f7448f7478b3254c5518f70791eeef31622f927e8d9ef0156b242a474a5b193bcfa1d27f3bd2a3bd5a0fea30ad6397631cf72ed466f20d8af10c5519190f651b158efb))
(br 142
(k 6 11 0x11923262c143ddde62a3c64a1e828f78c9e21df1b80a1477a322d4599bc83809a24147bb258aa3077c0592236ef78ab446e0a8783c9fde2e901f5f2d11f2c55195ad3)
(k 7 12 0x10a56b24569e4206779ee22d31f6808ef315018388311ec9106d31e62234d5b3d08945a36112c943d767d87ca25a6236c93c4fb478f11a2b50ef88b4cf6324f13147d9e2d356cbc818c91066292b46cfad37c8c98091534483b14ad788a90fa56b4df6a32363ecf187a06e9)))
(br 67
(br 100
(k 6 9 0x22c80aec34c38aed660e2f962a8c81c9440cf79d86d3e516454c521556ad10a4062a21442c049aab4da2ed1257cc53bcd31014166e5f9a73b59c6c2cca38d97707)
(k 7 11 0x1e2ef20c8d8895da3463a068dafc5195a3ddd2ab24a31636d31666988d2fcd3458f93c4d35d874c64ef20c83a768d9768d21e63afc92903569d2ab18a98892ced1b7c88559b4c97470f140d168da765d85f95a8b2ecda4062a2fcd3599391ee81c94819e31b3a45f9a678a649735))
(br 100
(k 6 8 0x41c991de8f232559191f3255f90549482a4b1f1465f9ee85599c47b881a0b4338a324948577a247788dacdeec5)
(k 7 13 0x1df0f3c451a0f1934c7ca02818d33be724350134cef8d83eb4d1992afc779eec51a6778495468397ce2478ef448bb146d36890334d0562871344c5103828ef8787b3e4b369c94234c5829e2698779f4891c481a2ac55fc6c8d9770725d643c61a34df24660a6281c556314b369bdc82c3e4a234c51013e98a59b4e3683d1c5997e838c521a34d193bcfa1019f97c92be4e262afd4693)))))))))
(br 95
(br 116
(br 107
(k 6 8 0x116b52829391a9d08d45aac87a366190f55aa41669d8d826d0e1e116ab9fc144e96624a9a9b4892cd0e22445acd2703)
(br 97
(k 6 9 0xb31173f0b32a6363948ea2e7f051523964efb26a02acd6a27f3964e29ca98dc0449a3a2a4ab11944a9dca264548b54c93602f7)
(k 7 13 0x2cc5990b0f07f59c1493c044582149d3f9354695301043aa64a22ca39a9272a5cafb10636878a7f019a89372c0e622028b0fe93a74a92b63f8e593a4c23552ab91849d3f9a89faa64a28d272a5cafb13f3f89fcd51a1419acfd53011522a67f053dae43dd5613f51a060f6ab7bcd50d3aa3a2cc63a4c2d4855392524af7549ec4650aab878891e28516b2714e518a35aa345056a48cc792aa602cd)))
(br 81
(br 92
(k 6 11 0x156e50ab9b925a09e30120210a5772bec2cf4d28278cc60225a929ca9aa22445193c69a10ae54067f577d9ec8193f26a77a4e69d9c3a90b318089315c2053549ca9ab9edf715)
(br 102
(k 7 10 0x435660fe46ddf0d98bc43d88d9ee224553143440e23193a9114650d2330510538a332511b154896b4fc93acd1564bec48877a4e934291a27e8dc9cef8a899ac6214959fc64ef09527676495f68dc9d6649d391052d66693d4489a2c7789b1b0a949df6a09258ccfcf701)
(br 72
(k 7 10 0x1a70d0e262a33030c546672414d34664af70c99f8ad469a6f923269c0486837c6df24e5eeef1257d8fb49925558f721afb404f61e277c35011df11598f12370111a515265584ac6cf6fb8a81661b45272a485534e1a9527a8693f46e031515624d8e1f6713bcdf257cc9c8092d3c4465cb031cb019881a74578c3505222e524e0de7d69c95f313)
(k 5 7 0x931397b9ec44438ce4961ef3949e561d4ad39478911629652624b414148e8d34c4c5a2bc4f6f9))))
(br 86
(br 107
(k 7 10 0x88a1ca0a4c49cd34983dc961a1353dc3d1b0f6d340e2210e4592647d0488a3493a6a43d273998e3151624da67b8abec9c9522ac938a89312648d113d9fe4e23c4951e7b22a8b6388f2868722c45a4e06f9)
(br 92
(k 7 11 0x24c88bdc24a46cd39aa2487a36699ee2215c8d11a879619393f459272a48d63893699ee2afb0d33da3a0d33dbec69a4d118abc4918932348b9f83fcfc504fe54b9424cfe5491546c6c5494127e8d9aa2c3d87b4589a9cb6b49b4e621a72527f150e53998e459a69fcd5f701)
(br 72
(br 142
(k 6 9 0x3c47bc7c3e5013c4f6c71f278d1c24e69c9515809f21a685455e26f1ee7c9272152f10b1b80869a4e85455e293)
(k 7 11 0x4a46286b7ca3c23e7616df648ca0a24394e6394d6f90e635ace3687086ab65b1012dbee5e3c5013e6363ec629ca8a9f31b94a4c446067b8f740437be48abc4feab07331eb212afb0efa8bde1a1f715435e243515494928c798b95f222a929cb3f0de8f808f124a72be50121a92bde227b08f98b237ba1a2630d78878c360249446b95f313))
(k 7 11 0x1ce4e4563681be440d161fcc7216370124e7790346cfef110d22ce5809277c847be43c87f5591672cc606022cf72388bdd030f643662f10639ee81cf58a4fcf79287324c7b728e51ee8198ec545be4fb13))))
(br 76
(br 97
(k 6 9 0x1011353898a2a4f62a50efb222586364550d7888f0aa4953b2711f1b809fc314a98d9e23c48d2a44c48f87cd6028b0c58d87b1fc8b87838c9444566c5489054d454c9459c6e02f7)
(k 7 13 0xd39ca0cc918e6988b64931436023250110193a072510d788939e3477ca031b8ea1c8a8498f6d32a469acc8287d9f27bc9d6671928a92ce1a4547b12593ace021ee829ec7da0649deeb362a449e8fb3c66216a21e7b54bec87bdc5488e922f738c164a2a4f73bc98bc61acd10d2a516152d307b6383dc95a7270d322e4b037c8548f71b31c21e7b9a91a54a2c2d4f60f6b38db4e02d7))
(br 71
(br 136
(k 6 8 0x31d273dcf112593be48a90a24ef7488f940480c3cfe3e4cd21ed720287b0d16ab0c57c9122246bbe55644c7b88b80b34f6a907f2668da450f0e7016181edee166027f119879e249e027b9c59ab3)
(k 7 11 0x202cd21a245f280b0c66926438f121a62be50161a747ca6286ac43ee2a44a027c82d602cd3daa41168dc058605738c059a037c059a24f0161acc186719398af94e86b89d93be5623e46bc052707f80c3c0de459c459c65224059b032325de4e2444896636c059af7558456b264882a44c9669aefb0466267b488489ed9af71ae31d9b010fa244e5326266bbe55325))
(br 66
(br 141
(k 6 9 0x1669d29c29cda334d759a1c334b95383e9b5623356693172334d71aeb14a87888782ae55222223602cd131808e57dae54e7b10e538712549d2a4a739872c8c3facdee22ab914f0d1164eb15e2c3)
(k 7 11 0x7dcc4891f6126fb98ac41ac89a2cbe3dd86a90938cd87a4e567d8e51ca87a1d163ed86a70f761846ae4c38a8729726bcbcc344aac49cf74bd9a34dae18af107f48bdd86b311380872c064e29ca9638c32e4d722ce51e2779e61e35c4057289aa5a61231321e315cac31012555659b35ee7b))
(k 7 11 0x1de7319a6b98a8b13b488f7669fc1f52231c7db4dae3ecf15c89122d2ab10c33f8f1415013950f0712559a899014352593bdd224043c5726bc3c394916199af745aac404f1618791fc456028b5c84ac3c22d1b0166a9c9298a7288d9da8a4059a3dccd1253898a9123687ae65218a968f972c9c40662314e57cb4c809ca394c548bde26a9)))))))
(br 99
(br 97
(br 125
(k 7 12 0x4a88d4e85c91144a3474a0d528711a3a5ca2a51b11a44a3211a7b4ac448ca4e41b061ea720243582748485023990a4d4f2a710f88a74a58c880a2266a0a0e67b3c9051cae941a9c3d8c1399312147341935444f2b1388609cc60a548aa1a8390d889d2a726a88a751a8f)
(k 6 10 0x4048c88f46e030f23a48d0f7ba343a4fe3a6320f94ca9c74cd474a0f1920274aa5060d79188db5ce553952e946c1441ce95488b529193a443e3226602a54788690d88cac19b0d4c91147aed4ef1))
(br 73
(br 71
(k 6 8 0x2343051aa32c48720680901878f9648f91f2b182b5c325ee22515809014560a78b3421f013e5924649523b01315e2a5)
(br 135
(k 6 11 0xa51d2b935c5c9ae19a5cc04e929c34e02d73ddac9298a608b908d2a572235ae7b74d6c0f6e95c8f13a59a6b92f2247b20262a64c152cac1d2cd2e5ee1a6b9336031b)
(k 7 12 0x1ee1ef193143e6266ba360a334a52543e8f611d4ab9315e214a95089669ae52a9d920f14aa94d712b78a0eb969cbc808d33a60e0f17c90e48b143d8d383ae5463a469905749f46ba54272f183ae5624bd0720264b34989d2b91f282b5d4e1ee4e53f49cd78089178c644492a5cb4c5064a829e2c5529bc414f63a60e20cb95484c9827d2026ba554a7f)))
(br 67
(br 71
(k 7 9 0xf740411a7b7b92722aa980c3c86a3214aa98085195a8d2a5f2c904754654b15f252c145288e9925696c8a8ad315f2839d931454f95dbc41ca793267a2b525ac8989f2b1222ad1f22362aa96b88aa8c98ac445592a966864aa54afb)
(k 7 11 0x1a62fa144aac469899304d34a8d35c89962a944061e3e59221446c55f6131a9ad6a19fc3d9f250e2a8d315e2ad08954885528809f41fd4a95224c54c8d743c43dae52bec7c88d8e9433154af156aec789726287c98283378b91827ca0c3d9f252bee3e314d311a628c569dac2e60a11a62dade2699ec819053c63f3b11f1ca316234f5cbecbea3))
(br 61
(br 107
(k 7 10 0x101414e9079255f6ad20a315f620afb69a9452aec8782751ab12960a12ab1242ad4647113a39826cf55a8d7da3c878e9466027c857e4a57e22749fc9fc6448dd28d828b14443c96266a4211f118c9543067e8789ac946d479c44163623d0f88a35f6a7)
(br 102
(k 7 11 0x29c1c54ef7043d4ee97ba34539254650147c1411a912f8809bc8d0deb95182326f9fc04444e93992d0e254c9488cd6c63a64f0f5387491946d1588cac2a64a748e9254b1c66230f0e254a4493888c654a222a0c95530147bec5184888ea35c88ca02a5478a526a26ae9939541770d4c959445354a9c44e60e43622255d27f2624463274a354ef1)
(br 92
(k 7 9 0x415011154aa0a589d2fb08aa555a4154af11196989faa488b14d38291f2c681d3c2390669d5de21e3634ec8da2a81d3c174a529f112fd5df6a32064660211ae982846ac442a8d0520ae9789451d32711a8ca4e146e52fcfc74c3df6a7)
(k 7 11 0x1e28d4647ba0ac50f14055ad320243c1bc799e8b12a6b2fb25ef1478101a7bee7a6f0378f262bee7a5f51c9c7b88f1394963ac5829011ca40ce59da4f1910147aa40de9151b15f640480a9c938fe9514d3fab4458f74785b4ab15e20f1568f14aa8da6a5))))
(br 81
(k 7 11 0x3c43c6770718a315e269be444c958c8f13ec95698d33e4f113d6089eb062a4f64afb9387dc544ede27dc1d8a91046dadf611b9391afb8a87da7664c660ecd0d318a69bc62a1e2c534e0e445250e693a9e9dc544fe77077dae42e483a724063a8f8c8952e531172fb698f917648c1448bec7c95a14d225dbc58aa5)
(br 83
(k 6 8 0x11b3ec789d27dae47d8e941636d70fe8c9ee2648f78882a332f2328f9d84ee328f7d9cc97901242fb3e44cc15ae2654a1128f24a78a659abb)
(k 7 11 0x11241a64295e241ab41d2404b142ae43ece95cb353a34c8390769ae4951f27da0ac5528d331483c4c3eda63e4f162a943c6627487bd15f6b9090d4df67cb5d5a8b03e4e97d9e327107304f96b99a8d20e60c65623ecf10c16ba347b9e2c55684051634c6478b154a8f)))))))
(br 83
(br 119
(br 117
(k 7 11 0x9330456982ab07ca622ee1a6f519822ec86ab486b05572d088cad390faad7c9113043cab61b23125888792b43c8cd4ccc42d4858dac44a9291e50e58b061b0f12d7c898be6368883e92a56cb60e2d68357c12b35878a3214959cc6c5d89521673111065dc1c4a9234b479a2ab61af1)
(br 102
(k 6 8 0x23a5d8bb2bf1b64c3446e463dd1b1768d9bd6a49cf72ec47c6d930107b51976214598c991c36360c986c6cbb83bc4434f65d91d10b011669188598c36370f)
(k 7 14 0xf71ee8db2440442c3636f1059a16370f0ad879eeab24e182ab1e264c35ee1fc3c4f6a30e66094628cb63c4f6f70f183aecfb132563d88ebc492b2464c06361ec5685d80aac3e5016488778c6cfe2ac7b2363d9ce1e46c202c93c636479bcb30f14650a931e27b1661fc78a151eab7b855cbc839e31325576a51ee1ee1e24ca314615a7328d0e295271b146879ede215b0f3dd56b9)))
(br 63
(br 85
(br 116
(k 6 10 0x17266c0414378c754a4157214af166c3c3955182bac52972668b9202cda491378919294a09e3358ebdc6694a3aca541880cd5e303)
(br 86
(k 6 9 0x80a0678cc50d0c997a871d222444f110a72be66225af73c61aeb2224fc9fd0e02789eeb9282809f27882ec04f93c65e404f93c68617478bdd1ea5)
(k 7 12 0x40c04cd105334f780a944c5866694a2945297266c04f7af843cc4809a2cd294b9368b9435e221c789eec33348c9ee1860aa51e27bae50a404f110244a9442b351f111d64394a2748a90a878c92764e8709ac9ccaa58086194b1914b0108ec658643c35eec1)))
(br 97
(k 7 10 0x17701464435d62228d80c3c276f72eceb4c8992144ca0323294434c2389a3358d90f46cf724a86bae2248c7924644842cdd4a830a0aa33772badd3052565d8790d13ca648690e858d87b4645dc362223a80c6c8ebadd2f1)
(br 61
(br 135
(k 7 12 0xf243b944c5d71116a529ca92ba43a5d6143465d2d11d71166bdc748e95c99a254e929474b356b011116697210b594942353580c441bd112953f48ea2a1ba5ae0b988cf49ac950d141a7a7ee975c149a9311438eba54a4d479414e95c88cc4452a1ae966821e370d3a5d6f1)
(br 145
(k 7 10 0x2b475aec12aeb88b5c46dae4557266c047b9f246c74a94939ee83b3602b519a75911958eb5d88d9ee89a94b9336021d35f2a31b23674cfdaf051d695866c357612aa52e4cd808e94542547944ce975c355af1)
(br 120
(k 6 10 0x4e59b3107bd3e3ae9115568ad1d3058e935296037312a5c99a236d12e48d90f0d20a4e53586ba63a11374bdd2706552c6e0214588bacb90f2a55684aa94eb20e88b35775f)
(k 7 11 0x1071ef111ca6bba47c8f9404e9a090141e3211972c0c1d2a5a0c06e63e45299b01afad4474296370111d74881a7ee9528e95cb944042391d2dcf6363a67ed70e57493d6bbaee62367bc747ba37012265cb948999abb27ed713d6b91d41d3912d6bc461a74baebf05))))
(br 55
(br 93
(k 6 10 0x43d1912521b1175c144be2611b91a64c16b91b0993ecbd4a66c047595a4048a94b3143532f1098d7d23439ae2b54af9)
(k 7 11 0x7ba8c8192797a0e5b24e28def2b0961e36112393c04808c97c9e3311068eba424b01475d2b352846c05052464c496f15c82465994b5174c1452c05af1b1113a4f78790735ca8a230d20eb313986a8c3966a50438b5d39396a2e982895a0eb313951cc423a9ccfd0a4c91d51c344361e4dc4d61b5b8eba5e2eb))
(k 7 10 0x74b94bb040d5b35459770f06514a79569012b44d4cab926e25c763643c0cb0da9ab5d628c3450d3ca6475a3a52ab576f124648d355684b26a569caeb5188511275cd43ac89308db11236428f93ad5b235da345186095b1d09998a9452acc4066ea38d8c11ae40d154d63aad45880a647cb0576c9)))))
(br 84
(br 135
(k 7 11 0x8b46d0a7d9d29320a415d27b0b1498889d28d1d2b53db3446cbb80842cc5150b19291588a4df6d704c66af18d872ca42d90d8da4b3f455f6264855db0c41490a164a4f441c942c60731888429630d3c41e28586c16363950524c819edd2eb)
(br 71
(k 6 10 0x831ee404e5839d2b53c5051066490520af15da1c236c9809f22c458c0c877db5c4056a40592454d712698a2b010e649b25f6cd)
(k 7 12 0x1e3271163dbdc458f7031ca5a8ad78bac1b55a6682b51afb5c8759f6853a5863c4fb334d715aeb1d6c3143829e22d4f1afa46334495d6e57d9ecbf3f135809ee27e89c0461b94bb828b911382a2a2e66b012b461aede2202cd35d6a404d72361f2ad4597687648cd2026489fc04e55c9276ba4c35ce52ed1a64a1c404e58d89fb95ee214995db0df72f)))
(br 70
(br 135
(k 7 11 0xcd35cc326a37aec61882a6ac35d9054059a20acd20abb4c880b34b92621ed3186b0c80b5c9a887989055c90d68bad0b1b04d517155c898a2afb6b9d6ad10a405763ee6217621d0b016b93141453d17155c882a2b01203233dd9a1a32b07b9eebf3d13581cc5d71110a0f74f5c88539448d0b05117036b83da3a85123558f6b56689ba62e527a9bc14378ce3dad4476620f75f9ea15d6e9)
(br 71
(k 7 12 0x2dba478883a4cb6a30de88a0ebb11d2d9ee4648ec151b3ed463e4206e5989f31112dafc1c7c91b8096f78c75768708c96c444b6fb819013e488c148da22fb5db5c1d2857d888c149a90d8a91182bc419c27a0c4b8d84b8384499e22fb5db0c6186ba027b202fb2ae0623a809ecab7b8404c98dc1c45602fb5193125b070de4559245623011114062a8390144bed76cd)
(br 151
(br 55
(k 6 9 0x5cc6c7da0a5c99a202cd819ee7b202569ca24f3b3ed0e1f6c92367dc059aa3101448f921b1d1f727438988fb013ed9a22b013e5aebb)
(k 7 11 0x19a6b9ec4996c3d99a1ecf943a8c899723259a8b19a6b986bb0c38dcdc5c8569928b28cbb439ae3dc88aed86fb1f23e54628cad5d85c90f11558bb61880b3456ae4c34993c7d8fb3d8ad558c31ec3d8e561bedee394819ef1113580913729aee91e240d56ad4588e9f63ed9287262809017db35465f))
(br 159
(k 7 10 0x78a2a8b35c1f55a42972669053ed863ec2edf680b344363a72bacdf1b0ebaf9f628cb920a869e2eb498eb2ed863348e9caeb37c1c6b88294c6775855a14e510d75a0d8628c8b3acfb0cd809af231ca395d6c31f682a062026bcd516ab2f8b920251b3486a0a8e90372bacdee9)
(k 7 11 0x1eeb924e2ae061edee10d78ab4e575c4475c1c7b88b2ae062153512d82b95d6e91ee2e481b5c404f6cd1262e4f7278d9054351141c829cae97587ba36871d264a02cd21a95881ba5caeb518cd0d11f5d64059a6bc45761ec4059a5cc6c3d886a163641482c74d7395d22145ac74e583bac3ed0e6690543498a1a256232b21a415d31d395d6a313175901669ae202cd8daeebe6f)))))
(br 56
(br 135
(br 154
(k 7 12 0x60bdcf11e2116b10e72f7dae4688ab1ee2216297cc41ce63117d92f10d4c91b4452a7b78b3410e4aa0a7b1562d5772f8092527f1b242669ec8088f57d6b2ee6219a931ee7f2f0852d662b17db5c6b89ec45f62b4c18687bc951b8e8c120a1a48786c6c98c4562eb2222adee182bb808214ca8c8f325041a161b1b0cdb18957588598c45f6274435318da1497a65e2c3)
(br 147
(k 6 11 0x12575ba44c5d6e519a274c113acd559770109090166d94c30f272ac64a262e5978933ac929cac3608e52d5d2fb1d28ea2af1)
(k 7 11 0xbb4391544490c14f6cd14d808fb4062a08f9cc04e982b5c265e2415d31d20ac30e53c96a3351d82ac47d9165d86ba3a8b3c93123af119a8e8fb6b9e52609643b3415cb54560282b5d5613186a22fb3c5868524a2548511eb5a682149d669cb01182fb6b8b5396620c360bdc78ba63b19)))
(br 71
(br 125
(k 7 11 0x60886b067b2b24a9ac04979d2e520a41a027287933c6c9290a3e4c14a9ca0f2899aaec7b9318d91b889074549abc497987115d8653c5052d434a144296a214b5acc9c82a231980907225532364064f2f64b347c8cd3d8485873f5d9112869dade9fc96064fc9787b9fcd636404c10e6b11ca0e65adf64b21236cd0933986f5dcbe4ed7)
(k 7 12 0x55bdc8884fd1b66aec8b8085dd7c957cb2440dae3259a618d72375f2ae870510a4b6261ec26a8b2ecf75f1766f2ad9a46cbb61bc482895b34c34744459a4462661aede22aca32229a93f6b98666a3abb0cd92866c963b27808474d7729ec3d9766f10e1ec72b05ae831014759aab81843860a15571d06d222b355b35ef19))
(br 55
(br 147
(k 7 11 0x2ac78bac4343e5f7251f6e975cfc7b8fb3c4729e4b5759ec3d9567dcbc9199227e850e5404f67ca7416d263d9e5f611d74bacb91663db35e31b07dcbdae4399a0cd8da5efb4caec8c8cd648eb21de2176cd15a649775f1925dcbdf6a3)
(k 6 10 0xbb0fb51ae43ed468191d325ee5db343ed76d70e9339763ed4621af141472bdc518fb729773f3d8b53ec4fe365188574c15621d2f18ebac788cd40466bee7e1d2cd818519f4e9474b9335ee28d7719))
(br 151
(k 7 12 0x4748c9d2e535c2043dd9b35afad408e934585187322e0256d7cf619a93236c32d9355dbc449dae668bb43b24568a31467b24dca0939fc04bb26a49cf743b259a127272edae202728e59ac6c4d5caf70b639aed86fb1863e4c140cbb43860a1c99b5d1635d010e96bcfc4597266c0cbeab)
(k 7 12 0x39480ad461816c794a964889d3353dbc423b3545b244146781aac1f2d7a198220ad73add2618a311d75916f111651b2475b0c80901af872d7c8b26a5b82856a2de222e460eb51b94d77d9ec60835d1d9a9628b74aacbf3f)))))
(br 140
(br 42
(br 116
(k 6 9 0x13526a93a94c326a618c341ce483a0a4fd4d2adef1d07b30c7bb050a40d3f49c8191d7bb054a0fb132947bb0d02e507b4fe06d70f1428429ef1d528a5669af0f)
(k 7 10 0xbb1ee5dcbc529ca4c66b0f1767b89ea965e1f73127aa587a149888152a3c9f8cd11372a3e062142150e3ed868f5dc1c26693cbc5c86f66cfe0229b1d2cdee20ce517664a2283b35f6a31ae1273d3e823e262edae61cd43ec760249c4998652a8ae57d81caab47c4c43ce555b0c2acb23ec75eec1))
(br 135
(k 6 9 0x19a528cd263351eea5394f60a6d8cf6cd1f6d742c442964e10a52986fb988f78eb043c54a294b5669161cd2716a42b35f6e9)
(k 7 11 0xf72ec7ba8c988d21067db04fa1ef391ef253a63a2032523ae94459a1273d9e25363af752878aec8093d494e97dc9ebe8f0cd7d9e2404529ae3059272bee4e15b558e57dc9cadc75ef2f08ebdd4a085559f701669013347dae5461f6d71eea56091d414e51eea523acd35dd33f)))
(br 125
(k 7 10 0x43c8f098c54348f70d13d9fc04de15a9ec5478c3430d3f9e9598ac051f1b202214731e4a32562a43c1ed2ad730e1ac10ad788e50caa510252926b527f358085a67f013c44c8bb35d0b31192c186cbc535ca968ad3945ac066ae9)
(k 7 11 0x2ac729d30f21a3a56a0ab60c3592f70a33a4c15a81bd2b1509597cd5930110d25e12b0d23b0137c6d0a0c38691580c6d1e23675c3430e36d10958dc05321eceb29452c744a90f155690f23a0f659c366b1b0b52561a87badd2f1))))))))
(br 107
(br 85
(br 116
(k 5 8 0xa9234a0cfc38c142d4e52151a2d4e5224a554939112852360b0f15197a7e5451aeb)
(br 86
(k 6 8 0x8a9114561e8b21e43d112232f33bac4bcde47aec325416288d0e2454f2c59f8439164f0c54597dd612a671114698a4f18a6f072c451a1bd1162a3d76f9)
(br 136
(k 7 10 0x17675be434c7dbac9f2f07dbae5e588c525ed37c9bc31462d3c9aa25f61539c9132f236030f08d089a0b15015d844d132f24f016987da0a7120ad31314f50d2fa35d60e246bec22d1a415a701879ec97a82618c57c90520b153ec4698a7d92524a712565af95d8712244151614b2f335524c4cd10ae546c061e8f)
(k 6 9 0x2ec4550f4597671036a14b53389aab30f27f195d93f25e4aa0b0f459213348ca82bb0934d4da52c3d530118a5492d282c52a576f9))))
(br 97
(k 7 10 0x11946c23c7f0fe99296370523287874aa51a12a529fc26ac187a2c1fd32bb20a8c8bbaf8a587a3d6b01176f904866a99182b1478852a4808c12d4e22c482a751a8f8d8731526713a54a1c9aab24c5115894a8f878870e29a860a34609f27158a3d76fb)
(br 93
(br 55
(k 6 11 0x9aa4a72a1afb1f669be5051050e32520b0169acc2cc90a0b1b1672f80ad47c8c522c8f7dab48798a69a323160a2b4c108769c6c62cbdf634c34d054c95ac57c91907b88a36609fe02a5)
(k 7 11 0xfeb5202305013fb4cb10838088382a4647c256027f69a1e990e54b5157ca1e69ab48c98a12b05032a2602b50957cb4cfea503fc45077ca028c846c061e2c4a511b43d1a99829214b51b1f2569153e48d54a3c455115694b0f7d83fb0430c04b10fe4061e9908987aa47d8952252f7ca95a687))
(br 105
(k 7 10 0x4ac351512a8712a4391121d0a07137c9533050fe9091b82921414de21c6f4c883a366f1592f9592d4fe379ed2b0107b2f84f4ba48d2a529ecfe214c124aa52061ed2f4ac97bac8aa5a4e5154b67b6b60a548092f829394852792a64def9)
(k 7 10 0x2026f1f280b250f2068081bd2b0112af96491b40c4bcdeeb8283dba474c1501879c43794a0be8790337a7481a95d3190529edd226a4e94b031d23a54a15fac9ed2b015a88d9534ac04938ad75be59221c7b445072221c4812a9721bd3a1ed1d23aa0ce4444f61ee830352ba60a7f)))))
(br 119
(br 85
(br 71
(k 7 12 0x25af93050f18228e3af713958c3065b135d9153044e6cea09e2f920286aec608f14b5f2d1939592b6a1cf4b124b1d878c124af91257c983130f99ca4b1d7ba441f32751a1e304a33c4852022770192ad5eea5)
(br 67
(k 7 12 0x1ee7594c698a57b864a55d72f1137b852a26891cac52e4d16993143486a54d1759ec4052d3c65e23a5b8783c522537b83cc44969ef3922285139295f288a1a7b08fb465a3c9ef2f75ab486966568a5878ad2cdee2028aa1a892cda61a214b2d56be43dc35d6c10f96297223aa1ab42951568c04c50f9304f156c364e24b1d4e452a224e63ead15a34e72c527256c35d62e44465a4468278b15eea3)
(k 7 11 0x2ec7b8d13164ea3146b9089548e54e887ae50a6084e58af943546eb1ee11291294b9978394bb44a94899ee59a44b93d87b892a1af7449a2912958224469879939d72f282788969e29186c4c5c825e6188a254a11196c9c96ce4f148bdd5a12d5064a9cb147ca224b4f186ab46295aa50f180ae5467f)))
(br 93
(k 7 9 0x28c913344452252a0c3ad2a5899b0f0eb5190f3f896c4c4cb351ef1047511569fd222249552b4c49d1348858a44eb33532080acd9a75ad48999a435d6f151869a5a5698af906b2ce5e668f151c054a6f)
(br 89
(br 117
(k 7 11 0xcd87a7478a1e3e5929523a475e2a30f96490d335e2930a325451b1443d2a48932245470d21a444f2ad78892a7b1115a60be59221a78c1c2461ac129462915988f992a643e64a23a9cbe58a07d196735386a8da687)
(k 7 10 0x3dc405721ee4c94a878eb4c888515225cc45e35b064a1c445e21ee467f93860852be44ac04f68769cec49880b4c4a9eef15c8a32b4931593dde27b528f119278a94435015a9921461be4f0d0de42a3b0178b351e434294fe5190d26286c74ca43c8aa1aad26286c74f2f121a5ca1e2963a28c9580b4c3e54a2b4992163a66b250f1b))
(br 117
(k 7 12 0x10d21af19cd3c2b63a72899256735315a18495a3ad12f8569ca2c91cfa931caa98f94468e222b91f286b141f63a48b4526771111a3151a3393c4fa454b9989392c7153c58a7b84ae2ad12d6afac731272c57c91d12254d2b39869bc1de62273153e9411ca9cc549cbc48e8f19cbe4a9c358a87)
(k 6 10 0x22a83ae47ca36a522a5293111568a627d14ac57ca366f14a5c8f121a77899311734f173278d9ec62a0286852a1a7cc748e9ca80ae63687)))))
(br 123
(br 97
(k 7 10 0x952649d166f10b3315324e9e4255621d28954a348fa1e3ac8ec7dd260aac878a946852ae48d9d2b378887a542960243d018dacd6a245011ca8090f42a24b931486a328092240487c3512c114a2e51a3950144ba5567f)
(br 85
(br 71
(br 102
(k 7 11 0x4bd0ab3388b34aa27190e30d127599192333d52c04244fe22cb5388b516480995521c438a9b0136843ce33549c80824d0b012c51138c6566232165530152c94b18e22d495a684292b190f12d4e335599192a54ae9)
(k 7 11 0x3042cd0a0aa1c50142c65831d206898c1085a3c949f983138c8e54955212a551824465a789c486901728b1d24e50a9a0c064afb93a443a6264764a4760249478ba487c066a4b4f14f5254064e10eb1c9492983010914a8b52b66d4f456e4b1d80c9c749821a51d1d33f238ff138c8e912325069444a0ba66a49e7a3ec36cee4b01548444f189a2d8aa5))
(br 63
(k 7 11 0x214e29129449d22c114f669d6e90809ed4a43c8548872a1c7291942a45821358089ac051972a3aa574a24444a3898649c48eba5d63a4a352b14969e24850130459bc63a3e44e61b511237c9d32124a4e50f86b042ac45d62149690b253944e63a434b3a2bc5221f2913044b50f3e64a89c448ebc48799278c054aad0a52236747d5a2cc46bac97a3aa5748e511f1ae9a43a9546b9)
(k 7 10 0x31447501529d6e9304868eb7d8a562ab4608ce304a52e452b1546112609c460c64d31d652b165e6f0c18e8c57584f5d6e923ac13b8e9334b9a7c3c516324b4f1172a94644590a33946c59c846582892e4c58e8c528cc16490d474919824d6223e5e28d22278b155b1f)))
(br 89
(br 67
(k 7 10 0xad4751b0cd8792756bec6691b236afc963a7889398a912b5f61d21fcc58dc7452b343f98aeb879e428cad3351624e66c3493c0636222cd7d94910a5287f4acf4c575b2429e45a8c998e92f7d85192b3d43497c95d6d3)
(k 7 9 0x495f7270465e280bee4ea503c96b1987888925b1c6480c9df621f2b24f1b0b664a323250193bed26cd12393880ad4788e9879a71d5284093a3c54ae91e311668406368ea9478ae424687ba656cd03e52b3d64bad267f))
(k 6 12 0x12a0c3393c58a3c55aa52e497a4a7ca22324d14450a435051725698a4a8b9256d32d17262d74434afbe52a3d21672eb0a505f9dbe417e5eeb6291d3ed7287))))
(k 6 10 0x3c58a25416e77018ca94789f605b51a073b0a340e8e64bee32cd088aa632828a93150578862bc522415191e29688dc14c98ed7cfb438264a32c5e35f23246bed9abb11611a8cac576c3)))))))))
(br 124
(br 91
(br 117
(br 146
(br 95
(k 7 11 0x11d1a6021a58a2066f388c543a743be4620aaad84f65593e27d1d4048092740c88d2e3a634ea2418d3a4bd2315a8086a629a435b5cfe274b3202599aed34383395a6b9fc4f91533a8cfa990731fd5a2ccd73891228cfa1e47f1cc2ce22712243b8fe7da5855b5c55a24519f4de91)
(br 105
(k 6 8 0x2a4a52228293f89a643ca0a9f03ea7d2b7ba4e26410b114f9327d97acca384fd1c80a23237b84fc8449d231313f1512b2cd22648f74fc465e89)
(br 85
(k 7 10 0xa0d3ca0cfddf133dc44e9e44e7f27113122799f94b4fcc57b84490a48cfc8710a2b6968a9e45698af777c8c4883093c779650a19285244d7388f75989d0c2856287ba455a2b43f8f24eb24bb2224b4af3dcc244481cc4de9125a4e95e7bc05132f)
(br 100
(k 7 14 0x1fc89cfc4e890a27534d9bc54922082c8d0a48cfd364e83ec8d3ed70de166794569613a54d366f1361e49b2b4891f44993ac52fd2c49cde062762627cc591cbc43a5e48c96a963ecbe22274306963ea6e26ef)
(k 7 10 0x48d2d23282b09215992162cbc91a5a81a42d71474fcc5918a7c8dae0fb21404448a5a069b3e9ae91979bc8098220298a147b9f5261ec4be028509f394c244c40e3b2f98891cbe023dd2f44d827d4d87bc044065e82cdd12b5)))))
(br 134
(k 7 10 0x44c4f95ed3122bf2566bc1477a268291348d27788919fc8da476b5fa643c87921c438f2ab919554557e2d71b0853cc8c8e95b277889ca56f782a9c778f75584e9226f15f51e26ef7887ba245493e7d6988ec043e8de9182ccc404a751939898995f8bf0f18ec4d23778891f485305eeb5)
(br 128
(br 130
(k 7 9 0x518d659c6c8e8a71f543919232bc7f2aa6f28224672bf8dbdc2645ad333991b5c55891059aaa15362246ba4459cccde1ae9b2466b9666f11d35966bf4c88eadaa1a256a26c42952c91394dad44c95f9c94f5562a13355429bcfb2f)
(k 7 13 0x2228917e9929413f90d0d372467bccd5626c7ba7d922cda6850bb4483f8df2752cb4486aa969274bd2148d5635da624446a9d7ee5176899de264569367d978af6b92725a26cad0de89a0cbd56214449bd922cc7d04fccd1253d2744cfad769889264915fc5449e5a17e5565e8912d979f62a28c428faf72fd4310a2649ba14ca5f8a884140eaac13e8aaa6e8526e9944cbe3ab5))
(k 7 11 0x1928510397ad63a12d77c454521489ad417f2f88b94fb3114a14a2acf142a9e3a0a75fc45ca554f12fc26e6e77a265553d5f9f41e5ae778ef559e20e63cd0c7d5fa9e2aad2424bc275922fd331d898bf25e44e4617e999bc844be261139ca5e6f9b8bb77d0421666f18a8274a5979bcb0a72389f433837c4d7648d216ba660ac5))))
(br 107
(br 129
(k 6 9 0x404c529c62a03152428989ba5c9444e62132bb809212a644ebe7108744ebe7d929250ff13226a568b4c4858a122a0d7e4a2be1ee7f2b4944dc7da30503955b4111e16d2249c9656bf)
(br 137
(k 7 10 0x92a5ec924abf03f58a8ad05255f9fc1ae0a2028920262ccc2758a38c941e54141512d155abc494d111a2bd121ec6f48915494f341558914044bdfad182aec43455c0666294fa22482c05322741bd3a2fd32711525293f0e642cad327d92848aac214d64fd76991053ea95a2d3)
(k 7 10 0x50499133255f9fc224928a09a2898a9e5561a32b0fa2ada292d2e0aaf22a22b4112325122d155890a644c9232513258d22d182aec495920714852524ad1a5c155e264d11224fd32265a3055d89d2146893b5b133868a5688a50c2990e29d92d2c448a92964a1e5056888f4caeda707)))
(br 137
(br 62
(br 105
(k 6 8 0x92d7d234bc3f8a35f92c5ad065193f57d2f3193f1fcbf25c6c1470120e9fa0da26b083528bf4bd467b)
(br 100
(k 6 11 0x27e97a6c3dbdc26e5e16a92b064e2d5252fc82931a284693d2b40eab2f21a92bbe3629dee7315a21482a8a550a5a468592b0536c7)
(br 90
(k 6 10 0x131344c14dc868c19288dcc4d13063a592728684d9465798428cafaac864a24c9b28d0d6088523ac126f3968a0c2bcf79193905f2f8288ec6c60a6e6f01)
(k 7 11 0x18e579ef4515ec54545198e818c70f6a39f86b3c82726f4da4483578689644548537c043451a26ca337a443f94f4fd8e8fa0e370524e398929cdee4954627ea312548bdcf624c4550d494964ded6499fc24a9154893c9515569ccaf90d496d6505253da8e36bf))))
(br 104
(k 7 12 0x4fe8abb3dc47cc512247e07413f8a52454618a8d2457612279115495134157aac448895288e9535dd2d234da6eb507f4c8bb4751a2b50a2bd1f262216730d4884c8bb4690a9b28848bf4469360e2518f74da15230d16a52c76b226c8aa445a98aaf49bc4519761470121a911221bd36bb978a313655a444c93648aee3e14683132bb23e9157c145185dabd324c497c352206baca0d4ad3)
(br 98
(k 6 10 0x24e136518aab5114e43c9124e97efd061325364452f4145dbc4c91062254a10ac94d8a32ecaf55986b3330af28cbba0a0a26ca314639a75925fc944d9760fe63a0c14682bb8297e99)
(br 86
(k 6 9 0x2643c5221ef23136f153a147b8fe505764c51d78a946492f78880a948f246821acf12fd320d30d53c5446c46cf722a457e31c8d9cd9325)
(br 128
(k 7 11 0x2648d3241fcbb2954e2fd322acc934d0b551372bf3f8393309baac0e5eb51a64bd394ceaa2249b5ac341ae6e46e4e11a64cf44d91b2bd13551364795544d065f1505551238abd3f9790717626cbb378af55cbe6641c2fc7faacdc428bba88c0a1a852ee9229437a46720bf1bd2355a0cbe3705)
(br 134
(k 7 11 0x10548a6c275125f869a0a8957864a753641497b4cbf0516988964a0a5f9bd23250918286b2ec1553938a6de25fa64558c9414bf8d854cbd760f14151aa327478a1536a711220cbb236939e260b2536b5)
(k 7 13 0x48afc26d0a23d22c9207051925f8af5a829cfe57976ab2fc99932d37e82bd56699643be36938fe639a626cab57a0c828a569aec4453a2147318e9d4db2440cbb3de821447923d55698ab5f91f82837a6c5d9a6ab64a464a89)))))))
(br 142
(br 77
(br 130
(k 6 10 0x4050301be731b86a021f49fc064af724227ebb80c1c689252bd5681c7c0a738bc61a928af46c4496b03688bb055d555142bdc5253211b5542c6e032f)
(br 90
(k 6 9 0x60c34d11765554f525378dc042bcbb1f60e266032118247c77cbde225e59809312628098492a02c13e860a3497a3e77a6e7d68a8c0852cbc61a089216aa494c13ec8e02f7)
(k 7 12 0x304611c4a7404bb236405766b06163862cbd1f5da1c62a02f720628aa5c94429559993f92c052d7baac3e9315383ea160210199cbc202c13eb1c42837cbd12bb3592f12597c0c12342c04c2c70629851242aed0e4044293b2511aa751b2421cf74c89127428cf732a645184fce2857ba9e1a14715295a2f1)))
(br 87
(k 7 11 0x7934c9cc14202890c2c5559a631412f37a26370182ccc5d883a370182882c05a62b5e29907ba26aa3c91b1e5a64060b2510d404b24840c32f358617bc0512b5043a263e968f24bc266aa52cf20fb2d52c1da623f15295e2202890faa3182929e56a52c449bc52d458dc1c959762249155c7e0ad1)
(br 67
(br 85
(k 6 9 0x80bdc5197633c7c2032f8183c50b3d25e99c0493a670d7ba9c0cf338f8c19392f11f52d66405df237b860c7c7b90544cbe07250914e489979de2067f28c92aee3ed1)
(br 93
(k 5 9 0x29cd314ec90479be02435014c94e81cbc414d34c9235390568c1c929053c532415a31f)
(k 7 12 0x1070a7af9a65fc9c1eea76497e69cbc699250fe77a9dee63c8c628f7a7a662fe4a6885f9e27f1a2d315ac70e2a4a4af735d2c529053c4599de80cbc4b20a9308d80a925998e10a6731ddf234c9271fc4993c42bbcb3538f714e2a2aac1447aaac980cbc8090164842c35e2ef9988f05386337d7c8f3beb2a5b2480c1440e6280afe4b1b)))
(br 82
(k 6 10 0x788d1177015acbc34e6244455cc51240c98bc55a629e46281f48383b4cb53c5a2a30f15698a182d311eb592844ad602f71e20c2545331b1554f55142bde0220618637250fe51a65a305)
(k 7 11 0x22abf21a80c145fab49888920a7d868ab1e255bdd5a155979ef0580ccc2b5e23c47b88f8dc060a23680c55055fa6411ef7059c0cfa79698712369391b1ee8fd2cab819e57e2247d28c1f606bf6482ccb27d0bb8dc060b2513255a4a25eab5262a05f83b4c8fbc54653c224bf031a609f25d2e3658d7707206519762cc8f55c7e0ad1)))))
(br 147
(br 82
(k 6 11 0x345251417e8d1a28f79290196c4428da31511217617707a59117b881aee5e89928448e636d05151072d68b4c688991e468cb4585323cc555af124a688979ef2d45602b5)
(br 72
(k 7 10 0x1070bf3e86f1f6670d05da72d33c61ad11a20fa68b4c68bc61a850de5fa7a17e7d1e29986a0250428d2f8dbc5a31517e2ac20d498d9413eafd5a34cab2fe02e512d504229e4a38f82cc448fd05ee0f45787d729e468a8c47bdc818bb83cbda61366f25e891f5924350310d23c7b3786fa3c6c8d86f55c7d7f25)
(k 7 11 0x10aad404bb2623de02e5242276822b4e513a42c05eeab0d14289d62868a155af107d92872a4a62a7485065314614490abb4384fd8a8d21546c9202495019084b65f0111f4fd068088d6488d5dc354624a86c05eeb522a2027d72883b94bb628444c2c510144c94d15588d9f44062a8924a28e2ad1698ad15ac515ad17884d91325344304d1959070d1213dd1228c7b9254b65e9b3ec056aaf)))
(br 152
(br 87
(k 6 8 0x88c8c55c7c4952f699e25ac6c4d9763951b11268aeda62b4c51768db45e20fa91c852f1471b06143430c950672d2d6b07)
(k 7 10 0x3bcd31a648c69c969616a6990f235dc1c639465da220a392aae071f24a778b541907394f1438b551a5f1b0c92ae3e06178992247215aaec4cca713a42c95924347d5aa8e0e324f123e41e472123e2d5dea31927890128d6a085aabc5fb2f8d85ac1d3f24a2d5471f1fa176b5146c992cbe069b))
(k 7 10 0x1f5a227d8a888b586c8c48d258889288d2d53f4b11196ccc8296b2b86bdc53cef25ed30e305106b58698a29428d2f8aad41f4e286a6f0568c6c246d1418f12d42d64a91a0ce535862bdd050278c3253ead4f14d851e96b52470d314a3a72d18d85ae4a8931491891a1c996989982b457707)))))))
(br 97
(br 131
(br 120
(k 6 12 0x3882bd0637ac437bdc1c65a0e35f9cc163627c38aee4616b3993c34478f728aaf93913415fad10bb4787123d5e4fcaf3dd3ec5)
(k 7 15 0x45a7cd71ae4a88568bf46b976c509f4598e5d822cc72bc89aaa3f25435015482bd769511657976d17ea0c245ee086c6e7271458d709f35dee57a5442b45fa0c21c6728b13e33abd8a6f09b1064faa454c858e095a39c4a950c4492a62c857604fc150a9b3145793ea9047995365498abb8d8af35c2bd4a91aee4efb101478bb2427ba7d363dd52b5))
(br 126
(br 95
(k 7 10 0x1ec716b89f0e2a9262870c549553478d88f28f1b57c7c8d857a449d0f14e9961a11148cf138a74996294b46c7f1418dabd2b2716b0f6918f872a3a1671b48d05b09c64a0e245a744593e9924688a558a264951554aa461af7)
(k 6 11 0xd712d3891e6bc7c9284763f1162837a227186bdc1ae951aec512a489aed18f84f8df1b1228ec8c8e9ae06fa4a4437b5d2a4758a35c92a9237a45a31f7bc143444991ec58998ef1))
(br 96
(k 6 9 0x68c7c27491065294fe9b80bdc435010acc6e02959389543424b273fc05eeb51ae0952c61ad7051d1eb186a02c712a808b586abe4efb)
(br 136
(k 7 11 0x14193c7c2831f5db5c86a465f44fc8c4f88ec7c9f9bd558a1fca0c7cf6f711f638c76bbec1363f9941be3693a15ee13ef762bc47291f3dd2a46c494e2f7a18e50fa448891c522f722a3acf792a65521ca9bc6c5486ba3a8b1169f4cbdd8a51515314438fe7b95e33c944a9322ad22494e531487549ec274e63f94b44d1b57a3e4ebf)
(br 141
(k 7 10 0x162b51622c6b2fb1e2224955aa647d8b54cc7c1bc6511eb18692180838aa4564e25663f0d4060ac70fe628de4950d0ff0113e855a83f93e37c35e2f714762812a274b5809ceb35f0734e84b57d1e4e0f7919fca390d91c9c51c719294748c65869550e232d2e02a9091a0d5228e670ce8b4fb1532bf)
(k 7 10 0x11f0d762bdc4a8e527c3fc05eeb5054cfd1f49d8e57bec89a2a5791f75822d3ec527248a02a390144e46a97b87f1ee578cf4793afc156d789855abcc78f889ad42be26bf121245018a82c68f2d274af86bee4e8f))))))
(br 85
(br 107
(br 126
(k 6 11 0x6f38c94bb17e82a228b2b2888af2ee0ad110537905689760a5298f647cfc888f647d7c8f8de42cbd162b33f111429591a36f37cbda71323e9292524b41898969c4918685391737282c543622f7)
(br 86
(k 7 8 0x49e2ad114e445f68518a92892a461a4944dd4e3164a8588bdc2164a3ee2a10a8ac451a1c51127eafa5f130e31562a2c1be3e7d8a712ad191837a4727868c524f238992f47c4565e8fa34919f6c514137c9e22bb)
(br 136
(k 7 10 0x8abec4dc945f8df2724af71ee8b246938d124a912268b97b4c25493a8269c4e5e08b62d063ebb14199941938978a999abc4b53397aedf6272495533310d40672495532f49dee8f26e57e265d89544d271273c92572c8dd611d9eb14476029e8a93164b232021bc8b629273164b377b84be1a9b88f898f780ccc0719ba7d5f0e32f7bc95a621b2f0c54352197aec97badf685)
(k 5 6 0x43486c9c4598a9386f69c4c6995293849cdf0d09169c165ef7))))
(br 123
(br 146
(br 82
(k 5 9 0x15a47a44c1112478c58e893cdd2d56c444a95a0851ed36c128eaa598939de54ced1f01)
(br 72
(k 7 12 0x2b48f57c15f0d97a4c14741898ad14713aa8892b63e304ad1ed5f4bc77a8c96c9e1a414a0c4d27479bc3bd2a568871bd1260847b4c14c8fa5bbc1bc8fa687b28c8fa0c9cb311182445d634cef3f63a47cd30adaabbc5f8ad3f9ee2723)
(k 7 10 0x14115a72c8c97926406463bcc518a47b4e231d23e77859c04256aa3bcd359c465e23aef316461de629bd2334bac1fb1d9196b57c99a4e9dc448984f18488a163b233d84464f0120215a9348d820ca9d2aa8588c765e2022263ab547a6c82962608c527293a55462568ea4c8ec451eaf)))
(br 136
(k 7 12 0x3150d21b0111d62c7c8089b6290d405d69f18aaf1ca9e84793689d1475a561a21a47a6cd38084ec749b146a52bd8a1225294624e9147c045794ac5a09bc3154a2b4c54387157897c050d47dd647c8f2670d0714395ec589a2c47a1a435d63942ca0286a163a4f448d3711280cbd0b5508ea8b2f42c35360b2ad0852cc054aa7)
(k 7 10 0x93c042be1a9511d82a1ac521a4cd2a21aaf3aca0c4ca562ce44d98a202a50e262a1c86bad134585550a52c744750b0d53ab429e3a484554a72d65f1d80847501a5ad4c986b044758a2aaad314aa98b1d89a1afd)))
(br 119
(br 147
(br 151
(k 6 11 0x4f55a80c5421c8ea6c9188842a254a214c1648ad2ecc911286c051d37c94325118e901324ad4d901528895da9c12652d0523899238a9154944d94b2d25b1d88b44528a551852c0582b5)
(k 7 12 0x43445496c354e455a2ad1013462a86b0444d5968bf41a260a02a508f86b26962031526248a0258c36b2324579834189c9421cf621d4623ca311e4354725378870611e4fe5da954e2b4c11a657a3c5293943a8da31104795996c961a01e5a68f929bc10f2d47b444350e52a9e233b05698287688a518256bad4e14a3043f8b6ad75a9cf723))
(k 7 10 0x8fabceb1d64956a68c4c0d152c75463048aa3ea3578345471575cdc699d62bcd322a4565e9bbae4a44c89a46af11d7e9824e626d31398992d8884bd223cab4a38abada2870c10fe4282965a7f1e55a15b114050d60c8dd6a7))
(br 95
(k 7 11 0x4c4fead23c4787107f64ab65f1d0fd0e553ab4ff27146495132271f4de06203113f45191f0ce5191f0337c94fb93a44939278888fa6ec524a7dc9d4622c93c95faaf2ae4963e29e4e1dc314953bc7c50672272c592cdc7d8952464b2751850d0e8b18a31462c9481bed0f2f091c551737246a711153c9d5aeb)
(k 7 11 0x21d4a888953444a9254e6b222b395289523622c55190d3458221a4a91d4c51162ccc19e464c6ae1c4a33066f25091c74ee1e359444388cf2343939123159bb45fa0ced1126528a55a9592951168a3c3ecb58688d2d48f80891a449791ea568b048096a1398fc94b53ed2a4e44a8c333494fb62820c9189d6497a4a9ca951168a8e4eaf)))))
(br 145
(br 79
(br 107
(k 7 13 0x75c34273011c5a63149da3ad37b8296399bd36f7136d306f23602eb97c141e4e2909a218b2586ab425efb5789b3ed8e3144caa435873215368d0f610a7d62b25ee1335704c90a8d438e51a315263453887d64d7c80d443f9362fc8d1253eb24e7437589eb14d1404215363dc943de022d72f1321ee7d42d5e4aeb69c443ec9b578629ec99bec90a6d8e0d14858a6f0c53eb242a4d64da35ef07)
(br 117
(k 7 11 0xd32a480a4a991438a92554ab486854afd5a2b4a89c46712abf88c7c2fe2217f113b834e4a7d0d388b44868505493c880d051b678aa650e0fe33ab42d5625f8a4c545a92b0db3c6c214f25897e27af14ac454eef24a0d3929258ea6464ab60234432485aac044292b3d1de548590e27d69c9622f7)
(br 142
(br 131
(k 6 9 0x929015a9fc529a226c8742a9c5a91b22c5aa6d4ef711a77939345faaf1fa628316428d32536c7053b248d449a2394c9389fa2358abb)
(k 7 11 0x7ecdc56830933376288586887137052fc4c8fad38090192b1c7e87d54478ab45698a929a2fd5782fd1262a642668b88ab45698afd1fb2563c7c19278a1cb10e6bf8d84d9a2b124abf236444f64da1da6ef0fd568fd08d4cc458a0d32fdfab107d315a7119289908d2d50b1b14a216ab1116a69c9602f7))
(br 87
(k 7 12 0x51446b1478bbc779a61de7b9f49588a36838598faf741e8a49662990ef31c46bde2243486a3636839252367db1c929ca62c1e62ad09c9e30724af73790d4c8f720b07688c520f0d23658a0e7bb468a22cd12c492cbe62fd)
(k 7 11 0xb18d88516ab169bbc3248da350ec71fa4845899c7f8d8729c453b24b55d98f0704394f1b778ad6392509ea4ad33dc4462bf4ad7b8f12d4a73dc56b1c628f25396abb8383f63610f1169bbc224c58895ac70fd459013157663c1e62a5)))))
(br 67
(br 131
(br 87
(k 7 11 0x224929caad08d56b146095a21a95394c55d83461a3465aad78871159868b39eab438b95f7270b33898a68854c34ad22c18238d161abb468d122c56c6c5698a68aede2fd14b1a262ce48d8d1a5ab5e2ef0951e2d120272a64d62662564a711664aa66364944ab44224712550159a6576d3)
(k 7 13 0xf71258e8a793dae4f5554750123a2cc9480cc50d15247442982c9529f5ded3192325ee1927bd2c3c68292c6cfe458428c2d71de9923645a94458c11c4f114f495ae613f87f064cc51d32bbd0a9b69acc809e264852a3aef0a564ace3623701236ad4583ea34ad3244288d3bcfa59c75eea7133469f629f2d29f33264d16984e54550cfdb7a4f2f25a609161e4c9599fd4ebb))
(br 119
(br 141
(k 7 10 0x13113657c342958e57c048a9318694922b558ea6480a1a4358e474d33256613256a355f330ad80817eeb4cc04ad8a9fb4122aaaa923f66218355182a54551d808aa99464a5480a3a8586a9c26d8e0c3372e68eb1d7e0fac72fca71859325)
(k 7 12 0xceaf0ced30a7399ee69d0c1834b19d5e5b0f734d6619d5e6b032501474fea7938c944d1d222b37b847532b36998e7b0a7649ee234c91924699c64cbd8e24b1d404c924a7e93d4c541494d18899c3aa3a64cbda69b0d1214998898224aad304929a21e34733c455e0faad24a2be2a995f90d1829282d8fe8d889ec42a023c48d10a86a2a7956d0d4eeb))
(br 95
(k 7 11 0x62aa4a722a639a69391522b1110135d52628d769c95d6404eb07986c9c8a862c350193a4b1d8da6421a62c4d1628253cc48ec9636fd1f6a5889a2c8abed8e4c48aa4b1d8d845c5472d4426e8fc551743116c521a92897a6e8b8a9caa97585998ea0c6c435154c94eeb10d8dbee4ead)
(br 87
(k 7 11 0x46d1b5f2024a8759770597a37510fb9790d8dc9c46e4ed312a3c55223697bc58a0cf1f18aaabdd1b1554597620289b96a32f469111f72f11aa09f71b93ab48a87d7291f4352ac127613156a351608d33c7d764c50d49636fd)
(br 99
(k 6 9 0x224549111ae5da654ac50c93f8a18f71124afd3063e2ec8e9aed32344950a1f582c997a6c44cd747cf14c94346c6491b2f1e2994d91f08d8fc7446a5f134591b47df6ad)
(k 7 10 0x25e4948e9e2ad1052151b011824755ac95391b23e19269c467a34e0225ed392c7566f70a71114bd4ec9415ee222445931f085338c127cbca77586091588a0b1f20a2a4a71d672a648a91d96ab456b051b2f5d8b353c214c1279764950559cbda6d7))))))
(br 55
(br 107
(br 131
(k 6 10 0x15ec507f4d966038a56529b106242c14a8e5514e2fb57c9c5283f8f69d255661ad5e2bd4f0ff253055d12d494e2608b3296ba610244c325afce4274c126a5252c9d36d3)
(k 7 11 0xad6283dd7d4f69c943ad5e5d9363dcf60bb46ccc388ce29cf6eb2025fbdea23dd8a2fc8997e7b9389b2fcaf69c442ed5e11546a0aaf3dd361ee96856a02af72a34405d67bc16a2136af6285794e435154d9768d3ee4e24c9b30492a0a89a65a72f))
(br 87
(br 131
(k 7 12 0x39512689051ae024a86b24aa292b1b23a98a5289a6ce2d313649852c041a2fb0f2b34a8952cd4aad96895868d1294c51a24cad63a264ad4ec89a6cfb72c9c449a26295a136d39c90d93868ce44aab5e2fd)
(k 7 13 0x18e7bc4426d22729772f10d4051b1b1ca404e51a252c738097705979010f780c750d8dd441ca8963b4c3ecbb979012031d17e8a96a4ac36372714e6388da35ee22244e5ee5a88f76285d9f72f0a580a3a2561a4050d13facbee2b1b93ab43dd1a1ef01436a24f44b637013ec25efb4a96b0d93b0422d8e9385d9dc255365d99e3e494d13152f7b9553452524f0d25e93cc636fd))
(k 7 11 0x404264c13b9017b8591d491838ce15aa511d4db4c5696b2759bbc1f4952367b9153964ead48824e835aa65d6bf03eac49baa2778bb93ab5222628b3ecad15a4992f5db154ac707b7b8f7236838ad404ff2718e7ba36ef3f54a09583c9c279012c5df1b2ec8e8733045a9f60256bdd361fc6088dc06bef7237270fe4363653c9d2162260bbdd6a7)))
(br 73
(br 87
(br 126
(k 5 9 0xb12fc3c60e7b88963a2c2246b2ce4a86925224ad98a6486a62a710709b9792b27789a6d1)
(k 7 13 0xa2b44539a27dc9c789a63452551636ef0f120286a3b1b0e5404d782a3b2fa884a9a2f111d8dafcb593895236bf112b5778711ae9514a98a24638e5839ae7d69a6441e4e1eeef22a1f54e21b1b4bda27dc9c14b2d93c1de241d2f3dc954687ba7297a37513bc8d9f7275fab41f4ad1ae9546831a6c2540fd367d808b386ad497a0e8dbee4ec1))
(k 7 11 0x7e9362d64eb316a8d89b7b8839fa4c5327769bbc44d053f40b5aac75372f7b8794bc5894b1b0b54d94af7019e8a79888718dbaddea702fbdc82bacd3978952ccfed70c50fa62a94fe19234d1262a94d71a6192c13e932234c953a6e5e1a664a947ba6ddec713256863a647bab52212569a643fab5aebf))
(br 95
(k 6 10 0x34c888a992bdc4c849552f7898fb2664e9115218a459eea90ceb14c9272ba92bdd5a2035f28671235273bc4c6024555aa953bac56869acd32d7)
(br 83
(k 7 10 0x18f071ee6b88aa355a7ecfc404ad2ec98bf54a31d3611af711b276bcbc5a9927587ec1c568b580bdd4a1924451b5f6b9fc7b863a341fc734ab2536098cbd273f91d7b8793dd8ec9528792c49ea1a9507d88a35d6ef)
(k 7 12 0xb514a202b54d90193acc254f724a68ac4ee34d273dd66ef0415116893dee19c6493dd6698fe192f70fe2546892a9917e5ed35982f88d34cfe995db5c2245698a8b52882a65ae11d6991af714f4be0292c1536c7)))))))
(br 79
(br 157
(br 131
(br 100
(k 6 12 0x639f4b50fe42a1c4065a8f85d98f2d8888d9fcbb31ca392a94139214fac728c53aeca5c0e62297033de2246cf740c8da96bb80c740793fc96067b9054958ed7)
(k 7 11 0x3dd1b2ec928af68bf45dab21a31d49a34638929c4d157a0c0e28d9fc24b4b38abd362444a8d738c9457b45fa15e7115ed11858a6f13329654cb58e25b4b06199b1441aa55e15262c9606fb0952b4c53454a3ec869f47d94aad071379de7e9f69511f7eb4412a38c7cdec557bc4599761fc4abbd5e4c454c0477b454ab5))
(br 107
(k 7 10 0x1a7250d392c14495a664c3437a6e5f90d4dd01079ae95242c95a711111638495d6639ef11648929a2fd82c7c455927e8792427bb24404c54cb4e2220c6f0c75489d62afc3db244c9314051142837a3d360fa38c453f1628aa434f3db4e4b0325e206c715aaf09fc851547b4e4a10a54bac96b1c97abc9688aa166e4b486a4b3397b4e22fb)
(br 123
(k 7 12 0x2964a68bf47e9268d25e92868a344351f57a6e36344c54951f7e9bc5698a31486a648d86f86b455ef11a280a1a26e4ab50a553b241532511a779531b0958fc45d6bf0fa86828e4a7d16980a3cc58e9013444ce3ac50514d8c51f4274de8f5282fa24bf75c9622d3)
(br 143
(k 7 10 0x86c6c75b24b52ec28c670ce8775afc12a41c45e218a46c45f62227ebc48d9fb05a384c8b59294b1522a0fac5455e3110f168bf48aa0a2d64b1b9babc628c92fe4a15af12fd114c892c14fa24a62c45f6c7)
(k 7 12 0x6998b3724a53c0c698495331143bac8a89962a6220a9907d69ccca7868a526c7d414bf136c90c582a2b37928a709b64864a6da72511146c69c954b3781882890c566f251122955a62c45f6c7062abc96b4c96bae220855992aeb1e2bf1a634d256485fc44435a733b3a1c255920e6eb5fa9c928d37e899504d188cde36ef)))))
(br 151
(br 117
(k 7 12 0xd31a6808b534cfa24a7d4057e20afb0bf779a7254a91568a8c92a2a34e0a2fcd33bcf720ad737a643dcd764896b5df602ca244cacc4d885599f5ee1224c90a7d6bc94928856b89b22a429f5ded169872cc4951f645533010fa4a91d3d83eaa4ef34d33255fc4435d9235df622a4551a8b111728e592aa57ead)
(br 107
(k 7 10 0x2bc5f89b1ed92c715e638c722e961ec30a6d93070d17e91a23a3dd6c495fb4b37888a34a911145b1592f724a122588c32512b7e90ad18681c5164dc9431525398de31442c344c92d3890b254590d494f75b88b4c92a1a13c7928a8d8890d9f90d485115790d06399c45a6fb)
(br 142
(k 7 12 0x1fa29cd146a4c34480d444cb1468bf4c626cc51a2fd499bc29e1a31c295eea7569a221af71a2bb77bc44d8297312970183a6c7bbbcfa3bd0768ad42cca70f152ab4fe21d1a3dd8a46c37aedde177070f61f5254050a1f48556b1d36c914663845a1e0621e36bf18a31e1a688c7818454fa8d9373721dde26c4dc44479114dc3414a556235b3d842933114db15eed3)
(k 6 10 0x20a888b586bdc31697072665494b4cc38a228d62bec1fb4b40e3e0a931606c934e223f6363c492b2486ad48d9ded34d883bc4d33ed5f31))))
(br 107
(k 6 10 0x12588b4c6288f215a67e8fd86cac99869cb40f2b131cce22fb1fa08b5fb1c64bae22116929a2fd82c7c7d9fa0c595b4cfb88c0c5789fd6d4b458f76488893f92a2df707)
(br 117
(k 6 9 0x4151192b4c2a41f4a382b4e4b2b092aa57f1b02fc929a2a32565b1195bbca59e24957e818f13ec4c5ca92afc92a56231f)
(k 7 12 0x3dc90a4b07106389a25a9a71b1f68187ec0e3e18abb1767da8c25a58bed762d6069b2be0f311a640426da7251a67ecadee31cbb0f1889fb4b8f8569cc8718a86a4a32423d0ad380b1c9996a2fe4af78d8a3082a6c87339471b3dcaf1a25a992344c92d696bb83856bc426d5a8098ac9202b534e071d)))))
(br 73
(br 151
(br 95
(k 7 11 0x9915a15b25a5c0c4c95b1b056d3e3631e064351515ae51f72593a441fcc78d8fd315162c4728aabbcc52ca8c45ab4fa1f449cc73ea8c72ab523130f13144c94efd958c518efd458d33f4c50b5479014c8c549d5b4f18a8091556d063634c24b0186c9df6af05b578ad07163bf51634c629a693abdf6d7)
(br 105
(k 7 11 0xfb12524b31649252d63a9b23a255d611f1d43421c8f1c63b034dbdc4386288768c55d641c929a3114549296b0d4dbbc4943264a893154a264648c18ec9536c70c543486b46367d8489ca8ed2c495221f4718ea6c4492572bee0eaf058c9511435ee7d87111e296b13ec94434e24a95310a47b1e4a9b838496b618e6ba5c1c27f21838389a28f8692d88bed5ed7)
(br 125
(k 5 8 0x14f0349c728e56290d3945283a8fab586c064eaf09d3064e758568e6c52a40f33f86c9d5ed7)
(br 90
(k 6 11 0x2069b04964e8ec0536f70a58d9d6ef11b325de3bd4a1ee850fa475eec14da9c23b01a88928951f52d869154b6033b23a4b6029b2628692d80c6c1a30d4963a7284c96c6b18c1f582b380d2e4eaf)
(k 7 11 0x439d6f71eea71ca489fa0c537cec48a6c7298b4b83abc808a55393662b1c31dfa31ca5abe0e7589b24afd7bb5c3f5274a8fd49d5a628fd20e17e1a89c9da23158e19c868af68c7489a622163a49e2a52ab54ef10eb49dee2831b222eb7787bacdae494891f446c92b04fa9b6386ba346baa411139a36a563bbc1c58e60a6d4ec9)))))
(br 163
(br 95
(k 7 12 0x2bc52cfd8ebdcfb0a5c94fb8694531496c9492bde2327116315463bc63b1527888c72aaef0e6518638e65796a8f28e972792847c949928c519ec399255195f2b125aa955988ad6ba2dfb130c76291d49d0e1a7251fb132021c64b27488d33f4c51fa62a4f4f1fa62d046294193c955f1b)
(br 119
(k 6 8 0xf71e30d1e2495a618aaf1273ad46d395c443c55e1371d69c1c4d9d6648a3222eb05a964b6af31de313)
(br 87
(k 7 11 0x1fa4943461af193bdc09ba5c964e3f60a49c62c44fd78c4c3e98a28b2569838a45013c44dad5ee404a5c94a5c34f10958089592b4e4f1b0b144cf746c60d2c4c892d2ce3054d894a428dbc58a4746bc951b236f17e81c67f254854b0d1a2c6da707)
(k 7 10 0x1930311b3ed373f0fb8194624a40e02486629b69a3c1e24956b2747820e41d8325207014da3da6f72268d91b24a7ea37139f9030a0c9e0226c64a964b1b11b939364960a3f5e31347b1c1a682c76063dc81b4cfb93a0e3ee7e3ecf71f70320ac7107928f78892554b4d1ed7))))
(br 119
(k 7 10 0x2031b1ee4dd2d57c1c7586728292a1e363dd4e4349ea272563b2475a363f44cc444356a68c6c344b52d896b463707578c563bc4868f78992d31c57c9c92bde221228ea643e83e9655e48ab636bf21a1a292c9e222fc3468ab110143a5636d3)
(br 95
(k 7 9 0x49447539579231b20621c56a443155eb38dcdc2c9927295a28c992b5254891146d5ef718a206b1698b12be2222250499496067f2267dabd5ad72028695a43428cde35e1afb40e4a2034110f258d872c050d10e7bc962327)
(br 87
(k 7 8 0xf118a27f2569c6c7e869c95117db5c245018d91b4956a34468ab5e2f71255a94616b010f778c342cd6b258d83c91e51c941e6ae2d47992c35f7270d17e90e0c59cbf4de1834b20292a1b275a8a58ad54cb4564d786c9df6434d11fb5521a6898b39132314fd689f649c86bf4c537ab5e307)
(k 7 12 0x10304951d2f8dec93ee06a711e9b89b3786f82887294939bd921fc475014da3da6f70a7314de193251827d0f152b14fe1a7391e2495a71d14e226a53eb251ec704da3e061a3037ea0e1fc3f98f2529c2a262d3e067ba0e23e4e6f6484fd2792a3c4fd4e673adf611d3f43dc96066f0254f725346067f0164b7252a6067da3da6d7))))))
(br 67
(br 157
(br 100
(br 83
(k 6 9 0xd7052cb5762eca98d854c960611f254343fcf472cbe4f0727a4755a29505808164519bcca4ad7e1af70a59387f2543fa9636474952228ea95eeef)
(k 7 12 0x9b09b2a61a62c7c59bbc6397620eef598c7518a530462a8c7797e6b98eada09bc8d9036b889a1aad6397e21a8890d8dbbc8189b3fc1d667d17615f83c0c69acdae244ad23ea95f927146610c14d94a11f1b549f58e0c1938c152c618d9117584a94b2769accbf0c15691346d4ac777c946b8ad5f851c9492ab58efb))
(br 136
(br 95
(k 6 9 0x7d8faa929c3e92713b03928af7da3c49cef488a93e8eb49d03928af53854bacaf7dab4a292a0f3270f24e90135da703928c724ed346d8a494c507934d1b97a3f5524e69c062a99)
(k 7 10 0x22a1de579f46387957a66aaad18e2555e3de670d061a08c799b14539ae47c2a50347b5d8e4548083ad555aa90a956b155efb040454d564b034d881a6cb36b89b089b142d953254c9f68f639275788098b4125a57b4426dee51d2f136c193c95ded3))
(br 82
(k 7 9 0xc52447ba0f011ee83b4492a3e12d93abe0efb23a4a9393f58a3f4fb20e454fa7d9e47ea2a995682b65e83abda2f1060c94d181862b1c60b5e2a344c524aa90d73965e18e6b9dec1929f62624a62b1c8ebbe36d3)
(br 163
(k 7 14 0x31c2ce0e40dae8f0fd1af2563c7c92a3647dfa1a2fd83abc0c73dd1e51b164a47dfa31e3628caf839bc7797631489a06ad63846d2a9922649dfa83b455ef108f6b892a3d8e46d5e1fa92c4dded31ae8f90383bec44d2792843552c71455492759c9636bf)
(br 55
(k 7 10 0x15f1f0af2ee3e6720677a3e7b886ce4fd1a72593a3c2be4e1f6b38f9037ba8c43451c4da612aaf22648a8cbb226ad78893c35f72f1667b8952b4b3578ad63859ab57e53c6c1fca35991b3ed4e1fb0512a2555a62bc55f07)
(k 7 11 0x206d70af8dbdc3f55e5d9af1f0fd57c1c31cfa1fb1f15f0768bc47b95e1371b77b4c2bd5a2be0efb1279291f0c750e2a3ee1b2724a63c6d5abf176729ae29caf4182b55e7d11347d5ed178847aa46bacca32268dabda649444d1b49e4a53ab57e23ea3057c9e2a8fab40f32757c1df65d))))))
(br 100
(br 61
(k 6 10 0x35c494ef2db1c14ab324a9b308c74583bd529b2ccfad315a44d52bf0fe9392746dde35c77a96c23bc7f2c845c6d7e4da9c538eb5f9aefb)
(br 169
(k 6 11 0x8aab4710c734d363dd165dd3c1a6b37b9016389b6b91d77ccc31cd61a6c7458d31a6ef12169b5c0faa560912c74d859bbcbf758895dc947b92740d365da9c3ac88b4daefb)
(k 7 13 0x304a32b4214c152966569463046b936ada09bc1ded34d89b3ad667d146358d73bcc74d8ef75977251aefb176a716634d3631cd72fd161a6d72fc75bbe4a35df624e953949b5384d9466116635c6b88577b4d367d29c5397e6bbec6783)))
(br 82
(k 7 11 0x314488d76889b80880a644ca6cc53f4c66f127579aefb18e489762ab150efaac743f4ef37a441f4eb3ed5e5d94e7956bc426c60bac30982750f72ce223dcc760b5e4a3f43ec7b4897725448912ec89a2ad74a892c451d2ec308fb2ee22d762849e5a89a4452e0e77c7459b5da2d3)
(br 136
(br 95
(k 7 13 0x1324ec74af3590345d2c93a26396631b1aefb1f650d162aa80c543bcd32ec9532eb125359167d8fb4941764a9975d4c476961018a94b92a65d624aad35df66324e7d8a0c4c4c94f1d8d892a44a1a2cb12a5d67b)
(k 7 13 0xbb044d8e7b9de53c74ebaaab4579763dd1b2ed4f0d15e44c6f5db143155e15399aeceb6bbec297253463a2ee2643448c945984285932c95371d09b1224cace4aeb7b8689eceb132265d6b30d18e875c94d13aa6dde0ea8ea6d8e2cc7b9f69b1534d8715daa5ae1767d9d72511b2ec7d47c4c394c5318fba99c55ed3))
(br 55
(br 169
(k 6 10 0x599051e307579ac579662bde26997e8b1ae78886a3aef35da69b1ae898a7789a6bb11534cf11ef054c8f751bac41d5e6b9d6fb)
(k 7 11 0x3ac4d9d65db4c2be364d9d65dbc4868af8da06fb1d62bc75a8da6474912364dab4bb7892740d1b7dd648d91b9885db4cbf3ee4e4ccfb6b85794f1b26e261ae5f9053955e99758ad13a57b4c2bd225d91b24f4b56bc4539aefbac8eb15e8d9d65dbc489a36d32366b89b8988b2ec5da6e3a1ae62a65d70517e6bbee8e63))
(br 46
(k 7 10 0xd73f4c51763f445b144a96d5ef10bb6bbec7d9d61ee36bf0b32be0e8d878a0aa90c6af28e26d304a9155696d5e16d7635caf7d91b15efb20657862aa4af4594efd2264552575a3646df6ad5f8eb35c9d17e5daa4489caa317672907a9abda759)
(k 6 14 0x22cd15794e5dbc445afc3e9079291368b4c5f9aefb1d65d8539467ea2c9b2ed1a29cb63ac6295a53aede222ceb5f9076985dc35f75311e29cd17e8af2eca77885dc945db45a63ad7e2fc86b5df663)))))))
(br 95
(k 7 11 0xd30c953a2c9faae9388aab4e553a8c29f1ba398e46c555419fa8cd31463bd5e26262869f48aa652506f3261afb93a44589522a51522b57568c512a48877889935711a49552699de50464a3b0562d1c8aa4a5ac9d46eb162046c45d618aeb8aa2d5ad7)
(br 107
(k 6 8 0x2946298e26dee759bc598eb4d846bdd4ec91117594efb11e2957641c92c44a492a09e6d92a953624b114347ba5a5dc1d66d3)
(br 99
(k 6 12 0x3c4c911ed3048a3b256995f0fa3be4ad364a6c808488f2ad78824f0149512112a722d5a7f2a4222a78e899cecbb92bbc9b64864c9420ec992a243ab15a6a5)
(k 7 11 0x12709113a5491d4c56ac94db4c69aec1a280a956a0fe62a95922cc223258ea6c16681c75368f69bdc528eb49d073dcde1273dd4a4dacd9228cb326c49d4a2443e92792b25368f69bbc146ef22aad788609cc8b648473ec1cc7f2c95a23aef339bc3ed468181ce4e9577b2536345011360598ec05eeb515af120249e0e4d84ee4b271fc1845988a3af72eddec93ed4aa7)))))))))))
(br 130
(br 91
(br 117
(br 151
(br 146
(br 129
(k 6 9 0x31561504abac627cb90fa52956893c8b92249f4ec444d98a27c26e86673e9732114a2228931522224399124f9c63a1364f89f4899c4f9e4fb51)
(k 7 12 0xa198a59a4444cbb48cb44f86294b59d463af720227def35166b0a832b16662842ace5212348b142ccc5489c46b88594902b91f6c252c5c8faa90fabba0981102475123e8ab1f43dd8a6f4893c3eaa426cfabba88a8c8e033f09f44936628d72ecc903797e69d54da5da7cfa404d727d7321))
(br 92
(k 7 9 0x10142a6c9f1239eaaaa198a9109eaaa9d809222453e204339ae2cc95d553e891363c53e8d13f1a83557d6d6b98a91a09bc51852daeaf498aeada1be732b15f3322688a9637d0522445214cc4ad21a5d04a58e62434b35a34207112cac2bf1239f87345656909bd3e7d)
(br 98
(k 6 10 0x26ca517e9114a4889d0e291999bc4894a1c4915186f242493a5367d090c1e9640e6e4fe462ec5d9228d11d4869640c779b91d91b24fe28d7e40c90c1cb0a821f56d90cac54606545419fc4cde99)
(br 116
(k 6 9 0xe3034744d935257454753226c895a92b4fcfb2305494a4e9645aa72d716a4caed122922767f010de91aed3713)
(k 7 13 0x11a44859a044ea254a35d2248cab1bc5493a4f55548afc27e9aa16aa214d6554de9b2ce6613e9f8a8c74a5448555f9ac469213797ed70855f915274851ccdeb34c89f1ac4fb5c4fd0a23a854d53f38a6c8d89d09f375295110b498ea256a27e9b17627b3f4850a54b249584f926428714dd7d239fad49595513f4f0bba885d906aa9990885136bb9f9bcfb01)))))
(br 131
(br 79
(k 6 11 0x9f9f4b523a90a4a21b2d4746b8ff259dd2c52eda09138913491b42169286cf6766f21a11ab9224b51122e4e9434f21c4fea720245682889f65a07974d0446cde9687f2ec859fc063a2e438c36535f)
(br 159
(k 7 11 0x40491928df3b25a94d7c94a428d09ebc5398d8f1948809776b908d74843e93b42c042f8fe3d89b1ecfa314de9192d942ec69b5e4a0df259d859a6f1b4841367d2cd226b89b5dc96da404d72ec3e98a80c6ebf410e9a094b56cd79289116b011328088974d06be272c51d217d8a3a4c537d041fd0a2ccdf019d8792d48513642cdc18d36434a0c952624b41484ff4b166d30b326e96314c2434b3429bed71d)
(k 7 10 0x23459880c74c924426e82630e5a09018eacebe6f1254848d1131d9b967091a0ace9e264a711d4cd9c46e82202a78eacebe7f1360fa4dcb45cc86ce26d473b86293737037a6c936bd1c44cee3a59c25921b59dd1aaf)))
(br 123
(k 7 12 0x2428ec044744286f48a7e722b6a2a7e230d0913da3a4352156d3f250af2d94913f0daf892a9e4fd544fc34de0a7398f7672cc3ea028695b92a7d7f1b088a7d720b511d39a9c995fd9c1fe873f0fe9f80848cfc9fc749f92c8c9087d31453c36721bcd32b6474913fafe4a4841cc7b5fc6c5789fa59a61ecb90f6c537839a7c489ec8e93f5b5fc968e2d480a9c5fa3a4fc96472b)
(br 107
(br 145
(k 7 11 0x276574f0b529ecb3f17e5792b9b874a232ba78e99fa344ca4a5f9393a501af901202404e29c87f74a9ca8a02990811c6a3259fc749ca7e1cd3f5387107d9c8859fc056a039c454e444e30d0e2e90613d8d639ae4454489843ea14f63593539c069e44551085acac2ae9c45c8fa38d3c649690b53089f610c227d748538cfe4a9f)
(k 7 12 0x24295a7c8ecfca0a43371515067f2507f40cbbaf8bf08d4e4eeafa395d4e4234990f69d74d042bd262fcf7259fc4c2fd660f7259f81bd3eb3086a247d4f9ac4e9494f9ee9e03d90a39c05254fb4c9287ba789b579bc12548925429ec5c925389253e9cd3ebfa38698b337d3c4cafc319363dcfed71b))
(k 6 8 0xb922451a643ea4a9111219d3244c629731b4e8519671b48d04146916285c9ae021573f74a343a5254e874a04809d2892ad4e4c862c6d471d)))))
(br 107
(br 129
(k 7 12 0x2274128268a731d068c754a8f08cd063695a7c4191a0394fa6f52a2a7faf91b454a0acd7e45426e764f0967f4fcdc3d936544d109d1e5d34152a2b1f1d2476d6297195ad4e1c4e95a81ed736107dafd464a2727d2e5250b64d89d3d976e9a089926c418f64dba5a33f)
(br 141
(br 128
(k 7 12 0x4ec2644cacd7e45441a955e22aaf1cd3f3713a24a68a153e16abf39830c1c892955f470fe57a2a274999194a1ac919cc9b13a7b2787b22b3b22a0a35150ce7234fd3c5d813c9f42d3e468a85aaed4a26541345672f0631ad125289f244f6132529fcaf2fc24532d30fa52ad67229c4d9a2af2444f94a4dad62a0d14d94e4f2fc9ba3a16e761326b14a5b919fc4c87b4fb4d0a2644cc842648946cdd773f)
(k 6 8 0x27ea4a64409115ca9c14a6162973252569ba5e4de7e2829927e0e112a71069b15e429229f8a839a249925e4fa1469a4566d1))
(k 7 10 0x14130cfcfd4540b59ca96ab9f824da2fd8ac4c9c89f8a84696c9ca2a839f88322b634d91d4bc0fa44d1a61a089368cb6970713f27290a7f5b83841d73251321ed1513b48ace3e83b45fad3123978a57e92f8a855cbce99f93f3f63e3444fe4a5aa94929015aa6c504d17ea42405219fa660ebb)))
(br 137
(br 131
(k 7 10 0x15f2aa57dd2a31124b60274a5ebb2021230147972d31727886b23c3591e9b8089b2edd2af11b519676987d2452f5d86b2ed5ed125e2bd2f1d2994d8e95c91d1ac2bd069b25ebbaeb1c92823cf6d32ee3a28cd309ba091a3daeebe20c8d2031d27278a3a476029d0f19c87b15e8d80a3a711468eb267614701324519a67b2029b2ee5f3f)
(br 151
(br 138
(k 5 8 0xa0b14d118a314bb68bc415f3d958af06f2ac8d57d8e6a2e48f11a2c66f5d9f41bcfa64d567f01)
(k 7 12 0x2e47d244ff1b122d326637891559a6bb18e48854ba4c51f57618f332571b808a346c3788931556bb11e3eb4c69b1eb6a52a2689e2958b906f2d4ab4ea941c4a551966020e21bd3a7b0a337a6c808b940682929a2ab48844a6c91112699f414a44c04de69957635d9012447d64cfc4889b638d13c5a625b574fd7723))
(k 7 9 0x2371d0d63e8fd62c5463c8c3e98a26c7d294629727887d74cec235372363cfc51891698d15d9294d515818912ecc99f868a44629a2bb468e917268a446889bcfdd2bba0827ec5a89e25255968bf4918a0984acbc4bb9fba63b1f)))
(br 142
(br 123
(br 146
(k 7 11 0x5fb1441d8a265667113f838f610abf599f4166a32c855936b348c5acfce223e8dacd2313359c342d9564dcfc2ac5fd7e662ae5e2fc5f26e7f0348d448396623f072ce960da910fa619f87311e59d2e560fa59d7d1f122244fa5c9373f81d049993395826ea2859f855923102ab4dcfebb01)
(br 131
(k 5 9 0x8da964da9c912b6629732114b8c93b07b26d3b37d6d8a5cd049185b9d93f0999dd74c24fd0b01)
(k 7 13 0x892e444c043d98a5c90d4d8a731646485514051229d66710e244838d45213e9194354e224a5242b35c813655d56673f07d9f9675180a145458a1675180a642cd72166b99e88726c3c53253ace1a29c3992342a242da945face031b05f489034fce23c572172488599f4e33313626d02a78c95b23644a64226b73316644a9e1b392929597250459a9e32fd)))
(br 131
(br 128
(k 7 9 0x28cd331c26d5e69984bb0c72bc9b3090a09957d0d3f5dc8423c7d9f9a609b9faec5dabcd3a182bca34c90b3f9dc543789147871216e226c26eaa3e9bc5da7c429768fad9230b39b94f21ebe0de999dc54bb10e4fe9e9da14ff1b)
(k 6 10 0x4fcc52e4910af4484ee7e6f62d0421c9fa3691518916989913e915d91b2ed5ed117631c519369dcfc9f98e57d2c2bd3f41aec5d98e0b74b5789b2be7e61a08a5abc57aeda2e9))
(k 7 15 0x22b01202224b35fcdc167496885467ad1435e22a27d224399128a966710294892ccdf555466627f5514b49167515382ca956a8509b294b3a481de46a50e6b3a8a66032f13d4342244db46a32597c0c505720812658a5253f2669fc0e4b511669f93fa8ab234c69c5457cfe92d17e85dccc1867f4113f5784dcfd76d1748b32b2979c47e90a528deb90912bc9b38972978b97eb442ecaf9fba5e31f)))
(br 92
(br 167
(br 123
(k 6 7 0x18b2b2833f23e958e50b655cae5ea511fa085b34c53aae5eb30de1fc6f8d8b34fd01394b61ca59d3f489bd3707)
(k 7 10 0x2bf1548c4f8591acde1ecfac71e272a5624355089294e6344591f4f6294d76780cbc88859a4446a7da22663ecace57489127c5553f2377148d3e6f16616691a448d4fb45e31f18e1a6611bcd10c74fcde68bc5222763c6367f06f8d936af0c53a4de3eb1d3e46c27cfb210fac70f69dcfe0216c378834fc6c2049137a6dcb07))
(br 157
(br 131
(k 6 11 0xc74fc1846fa49251f48f89b628fa6f9f93f25eaf68a4427f25576c28884e4def7a0933788a32bcf768a7c3dcafae919167259fc041ee8da7f0153879272749be82e5)
(k 7 10 0x59880c551a4fcdc4fd22504aab453e728456aad1484aacfe032f0a74953e9f92b4944fa95694fc9ec565f030aabc52225ef14f9ca4bc9f928e5a08ac83facd3f78a4451889578fe9f68c7c959228093e4043e8f2468689ad11449392023893b2528a7e4620247dcb2f1123ca7d4af7))
(k 7 10 0x10723e83bdc8f91b47c4895f2b237077b83090f1f749f447d22137071231f78848d0af1055bc5418fa44c23a4749851109f7ba44fb3309587b26d3e72cbe0628e0e3949f14a919672b7ba9c0f69184d7ea441bd22469e29f8f83d95e9114657a7e0e294af13659a4416679a5879918a541c1f55f2337a7deed1)))
(br 87
(br 162
(k 6 10 0x1c60f0d1f42ec38a6c8383ba41770774837a7dee890bb1fa911223ea465289b34c9baed129f8f81c53f237b891132bb0e2918899da3652d065da7e0ed1)
(k 7 9 0x8a8719f9772ab1514a44cfe032f07d7491291872cbc3f5129f528d18ac7c9289f4be020c524a80a24d64da7e46f71223e89f9f4fe06f4da44e51a24fcf2bb978e523262a44478fa455199fc051a2ec46b141c4de1bcfa9b0d13591a4dc97a329b37a241f4d18ca0d3f07))
(br 79
(k 6 8 0x3dc929ee891e28195b495ee41b141e606e913f3791b14659cfe0e1bdef0113f47d468d9a658deed1)
(k 7 12 0x1463f98e2cc1e6323f96e7f0724a2ae02f727e41a5672c7c2ccbb101396367f31c78a0228c479225b2026f20e833f838c534440c8f48c94919233f957017b8e50de5a9a34927e5dc945da0e3e7b1ee1ee81c94c5345221bcb50f2558dec5061a092b88a2474a9d7610353ba5ca17651cfc689672cc6fa4a7f1b3de032f))))))))
(br 131
(br 97
(br 126
(br 104
(k 6 9 0xa723c9f0a723c9f8dc3c6b9221e48d9f6854fbdc588831e2429c53e8b14e4faec474bb4c8bb4a923246499e4830f1389bd22af)
(br 164
(k 6 7 0x1525dba44f92a611594f89d24a856b9c42bd2635e4a0de9f5c857a0c459ee579bd2a9109f8d91b43d72f1)
(k 7 11 0x4ecf11d24ad044f82e4ce9b0f11c58a5ca2e1e3148ca54216529cae5ee46427c4fa0e8a9cba458a54a28852748b9cae58e1c4e912221f294753938b142727148a555f530afa766f9c80de9f2be5361126b8c6522122950af3c847a44dec50c254ba68220d1921e7da72b915b4ee726f5885793ec53a5e33f)))
(br 98
(k 7 9 0x2a44588b879768f037a2dee5db5c889ee0e2f14e8919e271459115d8f715b749374cd3f1597ba7f5b38a2cde9f0955d8f11bd3e479111bc37a7c7886f75c3c3acdf1d048cec26e9fd6522eb37ce4e2af)
(br 140
(k 7 10 0xde8f11ebb266c713e4ec9cd7d1f1b1334ec91c6ce2af22a639762be91d149fb5e36fb15e9c911295761c49c9ae5dac44f976d18dba44fe724bc37cfd9a5484d93ad74749fce4a927248e3acd38891091344a9c468a9f13958c744594a498fb4f92525ea1a7e714db5d0af7)
(br 84
(k 6 10 0x21a851f45da026527e8f86987901afa0d36c71064be023a4c74fd7631c435e29b10dafc6cbb27eeb87a9c3e8833888d20dd2202e944abc498892e62224d6a2649188b2bcc7889c4889d645a15069f)
(br 77
(br 175
(k 6 9 0x1c48535c48a0240491a36f14f9ae8b2364291e494f114ae99faec24452d063624c7174838c8e024b52378b1c4e9222445f2469f4c84f27c9308093c5aa7e9323122434d7459bce224486bc50af7)
(k 7 11 0x27c4899a6f26666894a6621b6b8d99de30f0e21c5ae48843c3c87b5c9f42bdc1bd0f388e930887c450a4059a27e8da7c43c3de28b1213dcc22444dd0f7bc4521429016690126e90a7c90c3de2c70855292188aec918d70b58099e1e12f8799c48ce210f0f35d0a4f16a9f7b84fcdc809e30f0f72d53f234593f3c44f91f0113e9fba57743))
(br 70
(k 7 13 0x42a9c47a3eaf2428f85db450a9f022d62f71170f2ed0e2ed4e3dd1b22c42aed3e2550112a809c55f230bb43c9d4391e2ed4e10af722a6690aeb1155ca2c80aed3e095225770d3a50157c4435c9f7ba1e459012c55e9311e2154e13f4c90abb0859fbac3450a38c6d3e11e9d1d63a47163a9c2154e1e2711a2854fd64de1c50f08b4c84fb450af7122589e2c711b4caee463dc4fbac8b0b9429e274b1d275f)
(k 6 10 0x29c3ca7c4fbac24d0a35d0f0d14f50a9f3c96a6710143d4e5b11e6b89ea14b54fa2c8e90147eba4750166a72404246d12da45e2af)))))))
(br 79
(br 145
(br 107
(k 6 8 0x11b10668d2ce2af0648e325265367db1c2d536202b53ec13ce2d1a189c9c44da163248448b458af7)
(k 7 12 0x1fc8d9cabb12a62b1c3389d936a73f8fb3a474d3d163f43a5167d97c9b2ba72cec3d8e5388f17ed3d8eb90d1a1936629fa3f61e2d48c9fa4da9dee1fab9242c512d80a429b63857e37015dc7480868bdc4e525548aa8fa9b42c06be1a31b11abb1a2f7a18a4c6c4dbde3218e59ae42ee32d17eb344e44e4fa7dd151d8c8b51f679a18688bb2d603434c8fb264b13c4a28839c952789c42568a78b45faaf))
(br 157
(br 55
(br 126
(k 6 8 0xe922a504f18dd244cd2258a83190b15c99a48c94518fe1223888568b5dee20c91234489a2892728a9e2715794c2bdd22458a6d)
(k 7 12 0xf70b988b1c4e90a38baca307119dee3c4948db5f1124c8aec44e2f73f85651140696669e2992c28083d8888ea4b0144696789c55e9b14642a72122a32bd018a85cb1caf15f01998d10fe5189f9a27157c0637190e9a58af99a7231caf8a9112ba6115d4fe4b397b87f26e5cb1c4a8e2469153eabde2c5))
(br 100
(k 5 7 0x3ac455197da44315ee75c441f58af11ee3dc99c6e92153151771d17654c9492c667f01)
(br 65
(k 6 8 0x68b5c42a94a3093a0a028891154bac2e6827883e9d2b935d262e622c71fa548ba2945d444fd518a93f45a9a3195647e8d18ca4c8cc44e2af)
(br 90
(k 5 7 0x2cc8f10a2bce29b1d63adf67b0589f479579d6931d278a021fda2a5)
(k 7 12 0x14112a5ca6e4c8eb53c44335eed11117b9d68da2a7114e68933455f71913253863d2d157d88f95d92d6457a4da2fd15e518d15d880c543c8d638a7e868a31fcbb68c6c3a6822ede22eda27dc7eb211b74d0475a9cd11d6fb498c72ec68a5af714eeb1767591c254b98f95d4365e3950d3465a8cd2c8a9cb37038a6c935790d75bee228d)))))
(br 169
(br 117
(k 6 12 0x44415e2bce242c841c55f25a5842ca457a7f2511642c85f6222444e32927e4595f2520290a232f879294bebe9b09353aa488a3a22a792d4c928a8abee521731110a793264343)
(br 107
(k 5 8 0x2e44991a7120d21038a2dfaa58a5c85f6af119316427eb1c0e245c7e960e32923262c85f6f7)
(k 7 10 0x1d28b18efb18e9b09b22e1e3ec9b63d3c458f70c94894b4b2594b294c9438713a474c3c4994a64b1d371d1192a4f61bc3de327e92c87458f14048099c8b2220fb0164b1d36cd18a295111fa74a0c1c5724498a6f1d28c98b4b458b51bc3bab28884abc4fd37a648896a418f1464fd379c53615321454266424a51f486b2528598a27188d15f6af)))
(br 163
(br 117
(k 6 11 0xf7293249e9e41c5219f916578935a89127a80a4a8512a92aed92043476613353235c4f12557d2ce36d37a6c94a4221b2924343259293ed3348445a827da67111bcc61c55f49a344a5255a906a9)
(k 7 10 0x236670fa1c5f68b28c4d9161fa8ba583da1c4590a9b8d8fd5dc741ec4b8d88d3f51646c8b3dd361a2fd5db340df334d8795d8809bc8e9c4a931424a68c74e274c66963f4459321f54f49a344dad41a2e98c91f3a4d17ea0c66a32335fa6f8dabc7d8831bc389a2fd3ec469fa184857dcfca590a37bdd1646c8cd2d5ed7))
(k 7 11 0x52cfb0f64dae426536cd1eea5b5c92a4229721b6bac7d81e6974f5c831eb69b8e94b1f6af27e7da968b6b842d2d5f2a5d6931fa464e9404d15a95b3ec9b3acdea50e92ec8d3ee863ec3dd3d722ec37a6c379ed9a042a2df6f76b81f6b6e914b334de2a43cd2c3cd0d732175c44405361764dc063a31dae2023d9c496899c05259f8ce9b2a5d6c9)))))
(br 73
(br 151
(br 117
(k 6 8 0x34c4d9a6d71ae488911ae489c696548379f6670fbb0b5c4a53938a458a494952e49f925319c5a6af)
(br 107
(k 5 8 0x9b136f722cd3162464fd1370152b1c34d3616e760d138c65013a6960a5d0ce269985f6af)
(k 7 10 0xfb43936f723ad323a898a59f6b951845c4e1e0e5a7a76b9276215371d7ba9c4891312a62ced4a0c5379a74f18b1323a72ced724ed13234899e2c934d36c711d4d8a5d2438a32a1cfe025151d1012d901b1cecfb3394b11240541444b73b232fb728469c45151d38d2c314de0fab92ccd12dcec389329b3ed22af)))
(br 157
(k 7 11 0xfe75b5c24a8ecfdee21c9fae5464fca975a9c1f4990fa12aa54cd7cfe0c9529af5f478d711d394d7af91d3167eb918aa537b1c3f64a106c726c78a968718a245fa4fe326f09135d8a21c6f112917e9168251cc72334b14b4c8e262a3215d62a44d17e9be3a474a9454f115278a9747146464e2314fdae8718a9e26f468713c4a950cfd0fd548fd9cc6562af)
(br 145
(k 7 10 0x4dc7454c6722c3f517132867ec761ea707f1fa6f5c843dfa62a2e2623b5f43d36c715f638929a2f753da652c4293292a6e1ed7145a19294e5457e8a7a26a29c51a44c4c9fb455884e63646543a59c47ea663aaf)
(k 7 9 0x11b26c40536d38ea3c8991327eb95194f44c7ec763622d1d0e554917138790d0e33f16d9f8b15aa6c728fb4367ea975a9c69b5c758eb908d33f64a34d431368dbf68218aeb09e9b0d7628d7698e91c6334b8e91b0f175a366f0c29b11196a428cd2d1a34d4b22c3e87ea0d1e869d31b1520fab969bad62af))))
(br 145
(br 61
(k 7 11 0x1254399ab321e2f66f20290ad5ee405a646c8c8fef713a428b549672d359869ad4a526576d705c921293018e9fe36202cd101afc75ee57c66a272f5d858a2c54d36a7b347ec742d97645c4e1ea70a2a94475014299a9d1fa8ea034f5c8d75d8fd2327ea8a9d8fda7ae4a49554368a1fe763f69ecd5384ceee8ec3c7ed3c53a3625b3d23b39515a75f4bd36c7)
(br 67
(k 7 10 0x4744050ad70690f345475ee24a4cc744c89b42b5da6b31f634d32bb0854d89b46cfe23a852cdee0e946c04748e9898718ec3d1626446a1576a71f66884052a6b091378913c848a03431228eb151a8b152fb3882ed2a68a0343202d33f532af)
(k 7 9 0x878997b8b5265a6d72362545aa6c99215a6b3066a757252b1c5c99a4747db353b44e327e84e932f72a64c9fc674da9c6b8952448e9e29911d8088ec05329b6991d08d476034b15334963390834e93646b36321c4d124468b344c8ce45a773918a68bc5faaf)))
(br 67
(br 157
(k 7 12 0x3dc3949e7590d40497b94c97b8d11d6475ef533fa9c3f87d29c51b449ebb04649ba59f68f1bd46758315923ca3d761f46f3444063675a9cfeb30fd465065d8991a2bb1d23ecd17e88d2c5411cafb3463283b38629bc6292a1d286a654ebb2327ea0cc606f35a451d232e511252939456322661c45db1becacb45fa83a994b1e2759197d94b8e91931576790d18ea02729bd66af)
(br 169
(k 6 10 0x6bb4ca304d9fa8b878c93edee215150fb4b3eda6242c524ad375acc22e6644e1e475eea70d611a379c4e5458a2b95f621e7dd0c0ce48acd2ad31393387148b15d6af)
(br 49
(k 6 11 0x7b8389d27db9516a7296b31f6d30e5091389331da5abc3a55e6b8812963abb1761e46f34d661a6953155eeb)
(k 7 11 0x9b2ec5d937671365de3c3acf252da6b30bb28cca3c8d11f668acda6a51765194e3acfb59b243b885324d71aed34d8a29d7675d8bb0e5539e462a968786bbdd0d88a342455e6f1ae5db4d162967dabc3c91d64aec3c992f713662bac5c94934442bddae8e92524a42d25d6d359dac538fb598b369887a9cbb2cc59b4e22194445667911659b4d4a1dc7dacd927b))))
(k 7 11 0x23a26c4da02cd5988899313335768f06f69911324f71f63256a54cdeeb0ce2d49ed34d89929576d706492a62ced4a4059a2d688a74a5276a35c834d4a8f6b88d34c80b2536c717631cbb9d8e52773f31d0f5c8bb0c97bd3c47501325ee404c99fced9a1ca64cfcbb1527ec3e2606f51cfcc71f637bdcc943d36a7))))))
(br 107
(br 116
(br 145
(br 93
(k 5 9 0x18c9f9fc5a887a7e7b53986a525e9f8c33fa549f90f4fc61d44fe9911f61897c6c9799cde9b)
(br 117
(k 6 8 0x9a9cd3e9909d559514f88527537250de398a1c3c8da7c4f8f73f4284f4fc4d4e69fa7cfea714e1c48d558a184f25e73a89c53e19c3bc3c388f64f2bea7a5e6f07d588acc04c246ce538a7d36b5)
(k 7 12 0x9b4b42cc8ca9c5aa6e5e18f4f378c31660853da9cb3292c3a8d3cfe10e9d5f93f0e2428710a238a16a34f2724950a496329ab1c53dca688a4d3cd1a8a329a9cd3f1b14e10f1b10a9c9ecaba883da9c5aa96b310aa5a4c42aae8615637d2c8ea4a5ace480846d651da1834c045124a71a888768a15370f)))
(br 117
(k 6 9 0x5fc6c5786f1fe0687a4c95a4a214418715fd1e369f1379aa7e2522164a9b04450a9b92a3b4387aac57a362ac116ab89cd4e216aab27d1a2021bcb5a48a99bcb592c3d372f)
(br 89
(k 7 11 0xaf17e1e47f4fcec4f9a2504d17e96a2657e34463464a09a2fd10d80a6cdf2f0857e8689bd1122268a94fe1cc8b13e4a94a7f9b8792fe7e10a6f2fe5ec30ce344fe1bcbf438850e2791fd3e27c8da326fa3c0c4951d429434594924d111022068268bf456d4b37a6e5f0f)
(br 82
(k 6 11 0xaf4fc5792f5dbf43f55e5dc7c2ee5e4dd1140442b453e1fc45888a0268ddcff3716d871b045d05fa16a9b97c3c5d8fe22c7f345414988b27e8d9fc9b8de4dc7f3cc453f03)
(k 7 10 0x25efd09f9786f25f3529c4e5353fa7d871b40c4754e47536475570f106a598e4593551e0626e4ed0441b4420e8e6d8d8d12ec97a2c105165dc7caca3b0f558a1a2cbb44c2325d0e33544c6d862ed1340c5d156810809858e26aa72ac9f45a0671081a0d3e55a74f73f)))))
(br 126
(br 104
(br 89
(k 6 8 0x69c7c2ec42b4e3e24479216373b1ee8d89987b0ca09022649f889262ec429331b1364cc3cde222990de9b12242a7da72f04952daca461eab)
(k 7 10 0x2762ec8b97a9c2ee2606f5dcb61eab14e1ee81a9caf498a76191f2771b11b7d90647cfb46da67b4f87b2264d61e19e3f5d1136988f45d2c5791347d16cd55cfc0f2c311b22cf32f5392f5783892ad315e69bec4d4aac467697c6d3e2445248f578699ee3f3b2828ccbd5715))
(br 146
(k 7 10 0x40922c52a68ea5e6189108b8ea05562453e7113e55902102aba0961474912e53a1164fafc9326a4090349d44e27b05d9ec953085d8bb3d9ef2f1165d95e18a7b23deeab408438b627a068f09f3d89f30d0347b1522a50879732f0b97baad0221f531a647d0f55ae52224c27cc38f85fb0e37612a643d1b6189abdd0f97d44e2b3)
(br 140
(k 7 12 0x97a6e89a95151130b3296a71f5591f444a3a22714f8a50e2f715652c4e5e294652569b96d44e5e89a0a2c5c92b40d124ecab1418d9ef2f40897acc44d0349cfce2a714795a7615f3b19a42aac4889338a7e7e5b55d04f88549db4e33f97bec498918a85c93f38c6c97bdd660f31110647a454ac3)
(br 98
(k 6 10 0x4bd167daac4991f3ed3e2e51d227413ed5624d873f045cbcfb578fb4f8fb5598715116618558b95263e89a2c8d9eec322afb3d8bb18e1bd772f18e81a4c3f9165db0d32a5)
(k 7 10 0x237410de9121e8d8712467e7b25e8d8991bc48b0e3eb325e7d86f11e2eb0cfb488d330a943ee7621e1bd6b8da45871516644d1f3ed5613f4919c89a3e7b22afb166c3488454e29f23eab0a3a7e36112711ee26a722afb236166718fb0ec214b2f25eab27c8192f8992f2ac8da7e56a714a8abec5991b8ab0e22b9)))))
(br 136
(br 117
(br 76
(k 6 8 0x879fc7d8f787a469b13e9790ad310fa9a5e40d3e7115e9d945919574ad2346d3f0d09f8d84fce64654c21e9b52cd65f01)
(k 7 11 0xb191a1c468d358a4c4952387aac599261f692cd492b4d56286a9a43254dcbc55e564352513980a4b439189ad1d4f8d88d9f7014965e9f14a24b234bd360388854dd4e4b0f0b97d89125442a6e4a1c48d172d345cbd56206af9bc4ae470f2464aebe7f5392508b388ff2b0fb34e8f1b27a0f2a73ed25a1880a4a9124a7fa89a7231f64d57226d35808711ee9b0fad392cbd3e7b))
(br 145
(k 7 10 0x6889f15e4fd469f1b068b4e7a54c265a64698759a1c3c4b58e4bcbf2bc42a7e36fb05392ac728a529feba314a79c92513ed1669010d380ce46195d4f8d1a29cc68b35324e5250fa5c9a33d23e5f94334d1b4fcec3eeaa9e9538c859d7c8c9a69f68d150af7)
(br 138
(k 4 6 0x26d35978d38dc0481a3618e8da7e6efb)
(br 89
(k 6 9 0x13f4721a4dcbc61871067a9a6e5f0f40c878c32ae3e17ec38d8632361ec8bad9c49b2b6ab068a1499adb4e5ef7)
(br 82
(br 61
(k 6 9 0x3ec1be5e27d2f7dc6c97c3c53e76062a2cd37dd1d3f0309b3143eaded392a1e14f37b0e361a69f30cab8f8d331ca1a2c22e6a22eba46501a9da44d8d16988b62d6e5ef7)
(k 7 11 0x11b2563dd0343ea69318a46cf74d9a72f10f5db0c7ba1e1370f2b6f797826e5ef70fb8c93b92c0c2024498d2f7d93768c6d3e09b9789f29c7f26eeef761a147d8c38d92f8791b27240519668c71a69f22eee1a6851568badcbdee24c69a7e068f))
(k 5 7 0x24e0630deea712f87842cbdeeab1392163646c4891634d0b2f7b91b4ae069f))))))
(br 141
(br 97
(k 7 9 0xfb4fc9790f15202a5135598d1528d11a33d495199188d22a52a6c52cbc26c44a7ea28cc8c27eb25fcd5f6851122ccc52e87d8bb68a24b39a85d8fc8f2027f528d11a33d13f2517e1cd3efb1762ed1a27cfe0e69fa1c064699)
(br 145
(br 76
(k 7 11 0x2cca70ee5994e2cc7f0f0f7809fcbf0c534d01979251a701878b35fa1c639474dd0f53c3ad01a4a432f4d9013450d4693743cd126eb14be6a405a66f29e0e67118a1c66af7928737d86690a4d4e6f76883fa14689cc9c87f428d139d0c6888527a73a781dc82859fb4e029f)
(k 7 11 0xf79296a68acc2d4fe20325202b53461e4065e9b232878fea709ac3cbf928bf7d88d11a4f2cd4e87041a757e5994f235354654e6f21a34e028c81c4fe3987f16a7b1ce8607d3dcfda701a7844d4535465f634d510614d9a61e441cfce24115938a6af79294f082d3159a4bdda29f))
(br 151
(k 6 9 0x7da02a514a538a57da144054a5990175a6434d128a8fb34d4a116892cc7da02eb4c8325373b0a57d98d0a9f0de16d80a6d35878995f9a61cc53936cd0d34f94e14b014da15f67b)
(br 157
(k 6 9 0x29475c94a714a8f0c77ba022ecd3599d6992029fa2a06169c04b326a50d3534e7266bad321a63fc0480d3c34dd7253450a9f)
(k 7 10 0x45a2442a9439bac22c9913669a15121a285528254e6d31a6857592c22d123254a22439acc26b2537925698737dbad32242a4c045990152838a02d375c9452b443454a449d6fb4298c4da3226aeb4181864a713157e26a852529ac0df61d673203391f7030fb4aa4a4960268a15a67b)))))
(br 146
(br 71
(k 6 10 0x40cfb30c48a423dd35174e23ec8ebdd02ab0ab7b8cd7da4c5584f156cd7b83898e2ad16cd7d838a7e067b07f08b276a69b8780b6d10c7019a869a746996e7f2f0ab4092268cadee34448a7e06a5)
(br 117
(k 7 10 0x2bc7da073b0e26993b81a7c80aa22a73954487349474fd018e854e0217753a8c3c38cfcf65443f93f4d83dcfda7010911b67211daeb4cc23dce6714fc8c405214a83499b353884fb2438ad457891abe1e19b352a35d485ee6f4d8bb6281bce34913f38d8427ce7515043ec85a72f)
(k 7 12 0xbb34e5e34cf6fb037acc5aa95366187f34c30c87a89513395e1eda69b1a6bb91c3c9fc0c34d621f4714f8716190343c22cbe4fbec6289f38afc09d34cd53e2fd26d33d834cf73b1a65753f4dcbc3ba7242b0d4a07b22e86710e29b08727e5ed35992b26a4ae7216735a89ec59b0c4d602574e21cc8568a7c9f81ed3ed39ccec6985fa7e71a893f80c7646f7)))
(k 7 12 0x4fc469162468d5d837acca548d370f12307b4597669cfe42fb1018e835b24c324c10b217d9353261e699ee7e34ca0a72c5345015287126c9eb4d66544d350d3d13ec51a6d12a30191bdc58a1e89837a6cd390843cdebb629394fd2143d13091a7c49abe6a710bb9aa34a9a7e19c771bc9f0eeaf9aa3a15efb90a6e02eb))))))
(br 123
(br 117
(br 81
(k 6 9 0xd351e4a15269c953f2b2762869dabe468711f552bf4fc6c34c9f598b380848abc559f669a7d2a2acd35c8870de9caa31d10e558de64c858b2f)
(br 76
(k 7 10 0x7da7c6489f69c8421c9f59c3c5983990a9f7dc6c5997e4e50f47586c504aca53e0f29f23a4fa1ec38dc3417e7f10a8d2a44fa469b8d846a7ca18a94acfa4d5217dabc64ace5f0111d5792b2bcbf9d89f9bc43d4e5f9ec6998b1d91848abc34d0eb39785fa451d21a3e96662c3c548b5152bf9ac0586143a5a6a7112a2cce2b514e4bd366f19a38952bf12a4d9f64bd664ec5490b472c29fabb233eb4d3f25)
(br 136
(k 7 10 0x50d4e5fc8c5fa4687aac729434f61ec3125404fb558c324a2ae028759cbc0d3c0ccc4cea6aece5358087dc6e1a21f350d3a399c90d0c6694a90cbe4a9f0fb5590f539333ed3e2442fc69d7e669f868187439ac3c2fe6691a7634e5e9f928c327c999559792a4bd4f4daac3f953878ab4fa9c53891558954fafe027b)
(k 6 9 0x97a1c5a9f69f0954fb0c0b1a4c3e462430f6193b24a1c6929094980c8d3ea70f606f38963351728d2a5860faa92be949c53ebf))))
(br 145
(br 126
(k 7 11 0x7127c92ae4d10916289aa7da243c913464ac32667d94e0bf4aa44e56192b3955e4fd2b0e6729223ed3333c6430d221049cccccf555c86695561a7c3c922af68d1495aaa27d8a15f2b1222e5629f92888a7da33b01c5573f0891c67f51928892e4a715653855afca710e49acca62a6aeaa2b3979c46197e4fe4a2c54e7b0ab2ce4a10eb322417cb358ae5164d8a9cbc38cfd86204b15399e331d)
(br 76
(k 7 10 0x5f9ec9f09f57b446290f929432344fa6c26ca5a18fa7f80b0c0ff015397e4055e618d14046199b250d6344fa62c6d3f3b061a7cc99e92b28669a7da345059d442ce931b8089b16640536d39294909faec949bc858b1d)
(k 7 11 0x2e46390143d4e5f859b453ecd20292c743788e9647d2ccfe2b3492b33d8791d24c8b12ab35f8a4a5490c6423b4938c943791ad14fb0c4f93d5454361830ea71923248ae4d1a28b11cac320234da29f9d853a7c8f81fe03511e343316b24668ac3064a9ea692a0229c9f68b34f711)))
(br 82
(br 97
(k 6 9 0xfe9531497c04e511f2ccff0f18afd1254488ebc5722366f68a14494c58e8c53461e7292f46e0299)
(br 157
(k 7 10 0x1693f4132c54065e7ec7410347d063a11e51d04d14fa032511f519014788fa8c81a028f2b853a0211eabadd4cb4c0e5e12a9292f80aacc70809fd92a73d8b929c53b243d8c7479466f017df75b62842d6da20f647c0e4ad34fc44808819ed4e314b9639252d4d10c947a9d3f1b)
(k 7 11 0x111256928b38d94647d047b24a8d9fb1d0d16683da572546c62bf63a2451d4445cbf6a69f23a23c47c764a23c7b1462033347d1e404f75388862a4b1d7eaac558e5518d109f51ae68a5451910a54c37cfd1f0115e2145a9ed66d16687ec649118a40e4b513c41569b4ad1e09b9fd5429c55a6e7f51429514cc063b2f)))
(br 89
(br 97
(k 7 11 0xe50aca7cc6344fe5d24c2bf358790f56eb28e8c524c3968b358d84da4c4fa1e72a033597a645265e9a89a8d1acc3c49c764a17e9111d97a4e323942593e27da21ec5d48d6427da3358fbf44cd7e2fe9e2bcbf9b8e58f880afd4f4dd0f0f25f866e15571fa98af101254913dafc578fb4fc6ca5a370f1f65fc7eee0e527ce6266964289f669e4a28ce80aae5f11)
(br 102
(k 7 10 0xfb2aca1a04559f61c5369321f35093388778c9361c556465f74713626d3e3451916a9b97c6c43d6226c9313a539367b97892a328f23353119439372f5587b2147f26d3f1125608da22d14f9267997833922929c42051197ae556fd)
(k 6 10 0x2568d92f3f5f65aa7c3c9a629efd498689f6fd4f8fd55ae48d8ad8d39592626d5747928ab7e8d313622c99132d34389b3f556810994d8b9495fa93132116a32149943b265f1d)))
(br 159
(k 7 11 0xbf18a809fa07b69d1e4a9f2726497ea311e24a47bf512ab0d32069316aab9289324aab7e8699568114e92a026f10d4c8991628f92a4e5e9b0714f88e9c55668ae4136a78689aa9c5397e9309ba3a769f26a4ec9d9b4e2ab928a717e4ed4e931a29f09d8f72538972ab7eb347d848a4e1a19a9f4e43dc3d1d928fb314d11223963e23e49c64c58e8d1879edfac3)
(k 6 11 0x23a2e44d4f619cde1ed92cd97a9cbf0bf3263a344bf66a7c4d847a45fa25e855caac5f93e978429fc9aafc6f0791f66f42a7e361ca48cbc406668dafc4ed2f42a7e22c3))))))
(br 99
(br 145
(br 116
(k 7 11 0x1fab131478a6c5385dcbd371309d2a487a6d0e55d3e21e928a9a7a4c3e91a9f288c526c4ce3f3b23f450a727c9b30858bf50a445015489f78d3cf6b90bb588fd24c7ea7c0cf2f4993ea95c91b11d8d9772f078a363a3ed3e5dcfd4e2345d9cb1f04fce4e538cfd36c3)
(br 126
(k 6 11 0xa51f6669c430cb230e3e55c4ace538d15f7190b114e61c46aa078a34714f94553cf68b16226ce2474e520cf6c38f87b0de1be8e446aa833949f7dae452a2624c9f09fa79ed722663ac5)
(k 7 9 0x69d543d93e7d4344db3414e591f428c35371d09b668a7a7d86fb0a786913808b127cc37d8406a28cb0ccd21e62a3e7dae4f71109acbe1a12b1b07166a37257d98a43c8dd3c13f4d9f486cd65f13086a6cd38dc760299)))
(br 82
(k 7 11 0x24a7ec4d1b43c40525879ec7e8c5406371d03ec7d464787ecfd0323b1b4987dc7cf73b0a0a8c87c064a43d1f3ec12aa323df73b888791e2b910f37b15fa202c91e45391e6f1257ecee369f0a723292a5488ae41649f6985dc4cdec57e8b911f9da26c578826e9f1b04cb252611f1937c4e032f11b43d1e7884291f1b7d878ae5fac3)
(br 138
(k 6 8 0x1731112a5cbf4314b9888952e47d932c57ecec89a321e313628933f447d197e9ed720de0de8f9ac4e032f0952e5018d9010fb42ae62223e78ae5fac3)
(k 7 11 0x80b344059b1b0993e90126c80b347d4798b1311b74901136e98e823e370166a7c389f611b4fcd5d2c3074c3cc94d897a768529e9daa47e89f74c3ca3a771f030a0d52fb5c8b94344dc0426e027ec3cfb668e520c6f47c254b97ec3c549d27e8ba9a8959caa737bed867b))))
(br 95
(br 117
(br 151
(br 116
(k 6 8 0x47442c8d110f627f35808b32d4af33a6418a671dd5622280a34c543a741645264640622e53b8b6c04446da3eb950ea905150b1111642cd4e248d354451a4d443c8c38972544e53ec45529f)
(k 7 12 0x173433ed16ab0e269a7c9297230c8b08babbed5580aa4698c34e9521a695153014f8599012e45cd0d56495014f99c4e952274e55589ea4aaacd5434f9dc34e4a2a53580a1e228521e7d86719a9f1fc3366a4d68671090cd68621df613e433eaa4338b30fa9f43b4e4a234a90d33510a1dd52fb0aab38089aa1c48acd8a991a6628c94d4c53b9531f6ab2863e9117d84cb2464a458a7ba3a6ea3))
(br 155
(k 7 10 0x59a1c29c959a91a55552c303f8c654c94c59185498b231629a98b1b61a642558a92a8c8d84950e45885a3c3d562349aa644ace59aaa586162852744587f1ccde61a9c185164e90aab0ee5583eb954543aa646e9)
(k 7 10 0x2d490c944953e4950f23043d0e469ab0c50d561a6a1c953e2373d24b436188b12543aa4a1aac3ea7c3e8a3aa6aa5ad55a1a9cf7110d318e4a10a9ac968e10a7d10a669530d3164613591a868721aa761a64496864453e0e68d2a492aae8e2a4ab0b1544e254a7c54556234a94fa9c2a6a2214b1a1a1e46e9)))
(br 145
(br 116
(k 6 9 0xfd58c6d0f080aa666116a727c9d10e4faa6362c4fd1fb4f87ae439666474a2d5ca70853389f4589f3981853e7322c6754cde36c3)
(k 7 12 0x27c8711a29df6cd1525394f7dae4339cac31868da1e698cd47ca7c6cd343cf7111165788734d132360ce45cd61ec311d97abe02990c310e57a7f1d0a78ea8ecda88a8c756225421455c7cb33eea271488c313738abc9bc7469c4e321231303bd45231d6291b34c46abc9c9718cac29104a9ece69c90f34d0ab115e69a1e43cd395c4572fd))
(br 138
(k 7 10 0x10fa7ae480b36222268733444abc47c43a7d167dae5fb5314f21caaa7c59933418d9118fcec214c54061e4445c98b0f7ea36c3226226918c8c3475136289aa8c95a1f111e288bf57228caba3d0f113334c38cc6e032f)
(br 89
(k 6 9 0x2373751c4047ecde363a51b1faab87a06871f63ee7643d26af097c65f646d0f80824e4a91225facd088a6b690cd38a02778d87ea367126639636878f855dde1e256566230f09974c6e6ec3)
(br 159
(k 7 11 0x116b93345c88b668fd57a4c7e9723ec4765ee91f68f57aac22d3e28efd5587eaae26264fd1faab578af1f6a710145a7c232717eaad9a6d11ba38a334c7d0a3978fa7729e261137ed5c7d90a45878bf4e95482bc4c54c7cfb51d1c9da2653d1387a9d7228d1b10151993131fb0f669ec4d63687827dfb1f1cafb0e248471abc6cee054a2636e99b8fb07b7ec3c748e9448789d27f3dc6d4ec3)
(k 6 9 0x11713226d31fa8e88729e2621c9f22c4399d9a474444cf5729d871b1726685389aa1c6754ba58633607371d215687898fd5c99b0f))))))
(br 135
(br 83
(br 117
(br 116
(k 7 10 0x40c216528d24aa90ce3d91da18b5286712528d2a68e9f23a4689d11192a52854d84a50a9b25a1c63b43a3aac9e90d163492721a47f9e939272a9a49eebe14f5893e7113d4694c7899c4693f3f87d549eea2565651e31d25a8eac438aca469628eaac3c63a8708d80a2258a7e8723)
(k 7 10 0x26c86962a923486a0292a7c929438084fd0d5f4d61b23286436d6436bec30a09f4b380854ce53526b2311a5466ac38684d953470fe5487d0e69f38a032330e4a992461fd864ad2346c388b254d032be595c846a55033e9ee7a09b3794355d4c33a7ca195238b0ca3a863e9ee4a234236a69f13e4f4bb46c8c9ab0c21471a1aae0311))
(br 137
(k 7 11 0xf10a91cc7f3d9360f73f5dc052503260249cfe5e61c6c1e27b5c83c52685093aa9ecb24951efd1565065e17272cbd4a1f43e9525dd1ca513652aae7e1165dd242d9564588526577510874594c4e5527e85b1cc42a2cbba89ee46e9)
(br 142
(k 7 11 0x286d1434265a210e619367b2ce1b1b4941ee461e491a343f94a1c50eaba192f504d10e2979573f10a3da94292718d8f6344f1a1c8d36e91a20b3379565ca04479667110a5ca06b10ab30e7e599432ce46d192852a7f470a5ada7f2f1e268c8dd2fd)
(k 7 10 0x34491c35112361c6230112368bf459a4629480acc42868a161a26e03238d823c71a58de4dc06227eb0c91923286ab12b48de27b888a51ed237e8b328e7b13f4b686ab143a9a9323749111238d9232ae230112591bf59a2463d91548e031109d2cebe10b0d406471b0671fd724552368868c8cb392bf5874f))))
(br 87
(br 116
(k 7 12 0x2ee8f1d28251eb23463aab2a64bcee204f13463aa513e4bd478eacc26cc2315e25489589b92d5d4325a26e4a338a98da87474f89bcb44d98b291362a6a288c9426cc52a64b475588b1366709522cba9c9414496a771393c4ce9312550ce22a6a1a6cce2a54326cee9f2864496610c6f62a1e5eeb)
(k 7 12 0x2d63692d1c8d9768724aab30c23a89cbda21152ecde4dcbc8aa46c3808771a624c9f4d8d311146d2c6f0ce3ba6e027d05acbe020ee439c49b34e4ab324661827ce24d9534792c35d6991860ef2314a95047aae725d93fa0a244be6eb392858c9421e868b23a9793eb35c889a3a8b256339bcc362855b3497986b32222ad13a0833aacc3a4c5489859d648eab3434389b47455a4b5933c8da2fd))
(br 117
(k 7 11 0x405491014368f4f0b3202909de8f2530c30cb99e88b1f4c38093534c69cbc6999ca3d0ca38ab34c6da18fa7b92c441dc06fa39dda67d088a6c224eed313a71a3ace4a14721c49539a39dda67d2868d8871367797ace020b3a38ef2586a643b90e1ec4464a4964757111b6cbc16a9b3388b438ef435583bad566e9)
(k 7 12 0x2a68eab3f43f9163c91a48d56e91924363692937116b90a9cdd660ee911854a1c458a1e472508b2468e49646d17e89b1e434646ab1234394abb74c7468826e368523e022ccb908f489761fc912149b9e566d17eb34166712e5378d88a846a1e4699808b91568a8b91a32591a1dfac3))))
(br 116
(k 7 11 0x41d1d372acc321c125298ce83a3a6e147a2a7c68c749baed5623a729c48e8475d91172cdd8643a241e31d23a9f0d1b1b0cee30c2a4f1346369f0bb345873f9b827ce59d9cca92364caec5d93e8ebc50ea5)
(br 126
(br 67
(k 6 8 0x1f62a5565da244492a62a9462a32204913c6923ec891bc23d224a912ab68c5448c4f9238ecec4fc6c618714fbecf20d14caecdeb3)
(br 97
(k 3 4 0x48b44598732a64671)
(k 7 11 0xd1a2a3a770e24764a4492a628fb5c945475a2672223ec991668aa46674a889146916291548c7d99d723ed3b51cb32a6526771528a3ed7262a4b233893b03ca543ca77499a94588c54176891e66eb31371c51d3b879244699768933c8da29f1f64fe4a1528929488c54ae0a938a228929438c544963b233b8fb12a5cc8c2e44f9c5f715338bb2449f2243b895244cf2311d28e6e5151d33c55a2ab)))
(k 7 9 0x2e8e2c32aab1c944f9561cb2f52a2aa318630c9f928b348d1597a646193e30e3630d66918872acc3236339469f8ac448a868c544a8d35a55168c8d32132b32940d34cced6652a7e3627c1a67d2653eb31566283ea7d731548e22f1))))))))))
(br 136
(br 97
(br 125
(br 135
(br 154
(br 152
(k 7 12 0x1ccabafc5398ecd0c64f871224851bc8d1947963d2c21d66296874f89d2bc675f8b94dd4f52d8e6bddc5f885668ab0a56393f633c831d1f4b0e2cd4ed1c6b82653a652154e0ce9d35cbf448b3578a74dcb4d1d3f2f)
(k 7 9 0x29cc7398b37ba542949557b445d8b942a2a10af752b5c809122746ba1572314cd2e566344cd0ce42ae62a2bc4ab1cd70f6f752d3c5f8851254299d3e495010aa66a550e1132514b0109f5799a42a55ee112a1aac154cd38a554eeb))
(br 169
(k 6 11 0xa1a32951368ca945487599a7b3052a464a952cb42e6aa2cc6bb052a2e43de5b0152bf441e7a968bb6bb1418f4f566867e85f99d8b151525d841e32cdb1857aa5d60e2428cd33a6c41c8933aa6b325)
(k 7 12 0x4b41374396a2a7e89891f4b07998d0c4b52a9288f52d1d8f5d1434f52a8a8eb1824deee97a6c4bdd6a992819e2a1be0e9f10a33accd762c84668fd6091917231cd74abf5253169a564cd8a86697efd456620f26693e5f99c8c8957eb1c3991ed7bb82955598bf475c965f2b)))
(br 123
(k 7 11 0x336327ea547eae43797e57b148d8b32be5f0d096c6c255faaec8d35579355f859c3475cd65f0123610a6f1824f0ab42952771524298b53978ab5fb5c47d2f18b2324a62a8b07388952344491ac512ac714aa974862a6a8d26a794c883967532ab211a2fd15590c942ce5f0d0aacbdd652cd50a9f)
(br 99
(k 6 10 0x4b44fc6c918852a5158dd3c439214d8de2248522a9525a9aba53e0a992a6a8aa249557cdc13f3b4dc5d93f439689f1ae4fd0e4212b438ac1c9a88d41cc1908b98a89da5426c9d255064fae5fb1f)
(br 87
(k 6 9 0x5391b3accf2b26b011063f4eb4a88312a46aec91ab88aa44b19d68da7c4793e456a6bb4385d93f3526b154866f1f12d455224b5214548a952eb4f897a5b0d15262c857707)
(k 7 11 0x131aaa8a9a98a29c9f26a2748562accce27e3ebf14e2fd524d43f53597a9c5faa442a2a4d4da9f39b5c23c8aa5a90a7e0e29453e568f15396860cb6ae435354ae372f6baec23492aa427ccf3509f9ac7d7e1152151a54a7e0eeb)))))
(br 120
(br 98
(k 6 8 0x113236bf08f909152cd0e0fa48acd7f0f0389bd0f2ed3e1f4bb23c8790f2ee422ee1a7157c1c2e53a4d61e166711ec3d9670d4888d1359ba140de8b839c53ef7)
(k 7 14 0x14b2702376d438cd538cb35598cd52c3c43c5f8b69c61f355990f2fcf6f70afa2c1c8a98e24659a14a5059d5656fd085aa94a10b5550dd62149f59cd4958c70f2859ec561e2943facdee4560eb909bcd4855994a4d49ba953e13f454b60ee912317eb313a1fc9d53bae4e0c7a7a9cbf17e8d8bf93acdee24e830bb5389f2bd0615e8332d146391e5393e4cd2741a160f0d))
(br 123
(br 95
(br 117
(k 6 11 0x4acf4aac0487c941227727c7f4c89f429279687b1531b49eab0d152388a980846a9c9f29a92aa5d2e521e23a4fa9c958689522450e1e719289929c5494ee527dd2224554760335)
(br 89
(k 6 10 0x4cd3eab428953d98c428669227b4a9fc4f50a4aa4a3a5ca06574da480cb66a23a4ad1427d0a4acd44eb9632711ca4a848a561a12748b949580bf42ad0a4a88b4c855a153e27c991ed22c5)
(k 7 13 0x22c388faa91224648b2452aab23699a764cea6a7101286e5579523383fd2c8b4c9251214d64a2ae3e2ae4f5511d4595719428a9122ab3d8579dc54a2c9f8d89f031a14549edca314635166b5711972a6a3a51913ec58edc6b68908518a5319d56514c550ca299d1623b5514f4510a66a5454b14f63a4879ae4f48ecdd3ec5908e91d289aa4af08d748913d8851ed12ab2022a5d22a4a29c48562a7dcb23)))
(br 85
(br 151
(k 7 13 0x4d41535580d4c3d8e2435194dcaac06a61c696b30d7968918c89a984a97491d4d5194289d25485244428fc9f065394858e8b9629fd6626a8ca14495013165a29e327b52d6c869122749b2a686a2444922b380b044063a7e8fd49eaaa28fd35d2727b4526e4f4e31d62919232890859bb15ca90c8c8092a5ca3e1fd662a427d664acd5d2eb)
(k 7 13 0x4286338a7c878e9729fc89a6e8789f10ad78f8a2a7cd71d262b96461163f952891e49b91f599d6254c5919c423ab38f8549fe6e1af1f0fe1fcee38a7e462e4c587a145388d44b06d63f0b331459c7d0e3b895225193f4c5378378ee895788910b234f94c3f842acc464a8ba50b234f8b935c2a71942acc54d0ac58799c44cfe1fc86a4445b5e3e0b26bd4d233ac29e67190b399a47251666bc061e7b))
(br 70
(k 7 12 0x2bc7b09557b04aa98a27e8b071ae15e53d4e3a0a7a9c6438ae44fb468a3a44fb442ab2f47e3ab94282659a9f35d2a2964750a9f628af13ee907d4f95f0110a57b15cb230f66084f54ed120e75ae50a172fd1d6cd4a84db0429da280bae6a1ae3ec05ca41d8b0f)
(k 6 11 0x8c9aea7071b7844a94952644a9ca71ae89f14ad742a2c7e94aaa9ca19ab39ac6c7e8a75289a9c4fd598952cc9a9caa760d2c24325a18713442ccc638c966aeb))))
(br 126
(br 135
(br 128
(k 6 10 0xa735c98982297319a8ab2362a304b311b3172a1c3047bb391e29cc7ac8c72be4e14b4f157436ba5423d4a46caf4ab3472838b964622c9599e2a0e691264951ca7159898cd4f6bf)
(k 7 13 0x638f7551275f83d9623cd554e4bc95638b34bcbf6bcac4a97e1ae9524eb6afe56c50959c8b99a9272468aa9c4ab5e56d110a1e43ccd51511a13e2b3ca154e21c4194b4ace2bf628b38639164293a659aa1c5598eb125e5881650aa731e967922a328549164e9966abf5ccc42fccd4a83c994c514e14f4b38b966214b3c994296bf38b94c524e95598e5255821e4cd08f93a554b19))
(k 7 9 0x11f4aabc44ca713295868428f71f5cb1c29448e26af938e5978af182528a233552838fc644798225ebb6b8529823149591abe3eab15e1ca8735c31438c66aeaf8f8729ec4aace4e4544a9674ad4e49c5c89162d1c72a572f549ec6ba4e232712547292b0197ace36bf))
(br 128
(br 95
(k 6 12 0xaf1caeb10d4aa2a0f6a972c6c464a94ae4a8a8a92328f72855b5c3dbac1166523e97319ac3c7284ed4c9549535395128a8ab2664caa4f62647b1cb1b598a9155549ec46d520cb5525f354ea65d727)
(k 7 12 0x1832724f0724612a8a9cb1b6b84acb51583a344788b6baac2249d2627f539536b9531ae8c95635c3055665a9c942b28d15727a9c54468306973114eeb32915304eb2acd4a588935c7d23c3e91f594683f9ae7b23d56e5438c115e7d1363047b9ab5c9a94b93a3c38aac9a8c10e68f35e2a8d4a82cea6958a92558e7b14a0e31915eab9288d8aa3d9b0f))
(k 5 8 0x93a5ac704595f45868bb15b8e976af938c706528e9541abcbb96c649384fa548a9e686eb))))))
(br 91
(br 123
(br 117
(br 95
(k 6 10 0xa92aa72a8c808b9226aa748e53ed042355a555358093e405ca0f33d10a44d55138ea9ca28899566a9903eaa472a44f626b3d28b0d4fccc48901244e5a08ef8e94748d3f25)
(k 7 11 0x28b3d0ef53d5480b9426dd259874d0474a1a892e4de4744d92144d04b3246ef048ab5de1226159cbe4a2be5051d93a467f10115542c7646ef53aac4d44cd0ab38087d2655ac904fccd5a09f99cd6021bd7286859cbc97a7e4ad3))
(br 85
(br 83
(k 6 11 0x11286a06598894e982304404b2b342c744751291891bbd0a4bd1d60a6c48c97acd0ab90308b3012b4f6494e513a42c065e1023c9129d2aa7885b16632851d2809fe3aa5)
(k 7 10 0x4f460c4c5295e5fc0452891294f614a9b59cbf18c5fc0e3a47462bbc44a471311e4d92244877a068923d4b0115531512224ef52ae6826f103488911646152913242729672708f9dc0e820809be06a51675b48e5e11f30d7d3b48c5fa9e8fa5e47cc2b30855455d91bbc14a4d9bebe97c0e3b25))
(br 157
(br 95
(k 5 7 0x7b1532321a80a4a24a7b9191d24c86a4a7b44a442ab1d49512b9)
(k 7 12 0x3144fb4480b944747d2e6ba404c5a09a2ef09d244994d82963a9b74844e674525a4ca955a1228992d52ccd8a41c96a9572f10f613289032d56020cb5f52e1aa71323290aad1464cb163a2b4a713254983133e88ea3e28e0e1bc9f23eb61edde28e26c548b248090d4043063a23a2da3e0725488478fa7b8981033da7d13251339ea264d44f91f0392ab4569254fb454a48c40cfa68a9572d3))
(br 77
(k 6 9 0x15f99d14e51353969640e666f1ca41d0aa7344346aa729414f626574d1a293315b77d04808a7aad763b230ad46891a093e2cca58e8b95148ea965e5148cc7646f1)
(br 141
(k 6 9 0xb91f4a7344474b9598c52e54af107794f0d4063a1ecc189b240efa0a668923ab3488935cafc57a4e17277cf63b23)
(k 7 13 0x569a2539df233c4c90b327e4a68b4cbf125345a6a5069accbf5193e4e8afa46c95394118a8ca1a80ccd254884955a3eb4d4b1d0314de917887d1bd923be4623da61de915fc4c244a510d49522b3938a72fc5155591a35720fac148c3260e496469329e6497eb38e8af23e99a5e2bce2294bf92c74648f1326a647446ab4c991c4c13d4963b3349e9a2b43995e9f91ae4d74b))))))
(br 131
(br 105
(k 6 7 0x4cd253448695b4b089a8e8f4be06bb2821014cd0cfe49456b945ca4b535792515a5cce48a95392a265eeb)
(br 120
(k 6 8 0xaf3a48aae44b5466384fc855ec518e3c886b153a314a52e42e53eeb96ccc3c95e1941955f4586a6452d7228d365d849d333c87996c35d6a7)
(k 7 10 0x72ba4af31cbb18e5d868ba64e81903a29036289b1f4a7728af4b415e9fa58a59e606ef25a57ba440e9629d3374b95071910e4d851a4b274b46bc5422a92a6e5e89c0e0226c4dc4cc708726e3a89c0dde28296d542655a1be031539490897a434f2d89b13e7d0f289a42893781df2f3ed3c40c3cd4e5e77a242cd2209e3f9e4fa9fa5c95d6c9)))
(br 129
(br 151
(br 117
(k 6 9 0x2244c525449bc4c8fa4d5155555a4d51580848acc4c8f2ad079a5a2427cde1e6967d92b24f11d29893d9989d45477a02e5a0856891519415553a731665593a890e244873488489cc633ea7e4abf)
(k 7 12 0x92afcc934c2a325aa9a649492d55931d2e4448e978889ab4b93452569a9468935226aac34475364889b3ec959269b041e4d12fcd35c93d14e68d563b1503ca264a176896888d0ea4897689a084384fa3b4b55572a7296274e555c9455a3622b1b80a5672d057e24c9111d9281cc89aac754e46cbb4ca1cae86f26515a08c192a6d920fa2b6265cd0525345a731))
(br 119
(k 7 12 0x7d8c9e2a51a2b91e2eb0a0cde620d1559eca0a36767588c9e33b8ea1c20e628e95678a8c0f289989350bb20d4e68cc41e4e6a514e688fac18c8c53ade21319ad04a087dafc9593130b32267629d724c6261472b0e5aea8213a7392cedd6bf)
(br 147
(k 7 10 0xeb295591d7211e2e924221a72ba63244d41264a77890d4851369a3c34e0292a1a21af118a86d9d461a6609d6730de7ea4a8918275c36263c5d35f025ced1b2ad12135122e59b89180a4b5f0999dc756629ca9a832510da28a79aa4b5126a2aaa78694192a749c94139b95d6bf)
(k 6 8 0x14a60c4c793a4c92563451e4853ed30a51cc89a08468fed7af8a9cc513091a0889548b322532d75f8237315fae49b04b3c9d21e51b5fb5d3f37))))
(br 128
(br 119
(k 6 9 0xeb28c75afc324538afa091a64a1c3962a96afdd72304c9a22bd4143c8d1a474eb648852442151553ae445532a0bad7f1b)
(br 137
(k 7 13 0x75afcd332413a60a5b2714f96baea649ceb0ab609d74f86d54428e63f95e4b496bad330a73465b2755a945797e699371772f9680298c28955abcbbad9832f998274c92fe661be5b2f7592d09d75d041ce62609d6c92624b49d75afca0b4e4f35)
(k 7 10 0x21ce91521a6854f932bf1438aa4a95855ab424666bf72cbc8695669946274e5748969ca37aac9286f9ab265e49492a744ca4ad33944c98c274de5390d0ca225a7534cd557f2726e29ed71a6e543868c9d46077439a30d4546bb94c99788aae4eb122758996bc347589f6bb957f1b)))
(br 126
(br 137
(k 7 13 0x528c714abb17693abcd32fe628915535eb691869afe62ad13148e4e958c728dde28d7ec525e3154a2fe6214a98ab4c530ccc35cbb698f12fe1a0af34eab232955a62a6446d7e0a595c9cfe3bcbf305464acef5da9c3bd2346846aeca3112af558d728c224c16ba65a6d1)
(k 7 12 0x26e95ab4529af1917e4365f3318a25ed32fe623c4bf86a646b8f197895ae57ea71461ae5cb4e5ed11e22b48969878a328728cbf41923112568bb2fca362d4e6e0f2d319c4fa56a313e5593a69946bf5c8ad15af134c6bafd3215687136a31a6b968c7c639192b6362bc86bc4bf4c84d91952898afcf15cc6d4e172a30a355abda2ef))
(k 6 9 0x9b245133ac26e8a49d6675a6426e4e28aad0f31d75a9c31c3069e97aee267892f25ec9166f115e214f18ec8e3649496afc96bc478c6c5543c8fb45a7813e792a68abf92c8dd6ef))))))
(br 85
(br 123
(br 83
(br 151
(k 7 12 0x3944fa6c42b5c42ae4428855c92721d9a22c435fa856bacc196aa92880964e92cd0a475362ab2713693a157249d9a145a9a15af2307f2c8aa4351d4db042c81b6027f24a166322a66518459809ec24a5980b043c916184feadb4893c6493872c9e335302cc6445ab431ba63a1ec856bcd447632efad88cc9c8ebbe46a5)
(br 145
(k 5 9 0x759ae669ec9ea3aa2d4435e3aa2c652724f211d60858ebaca626ca5030c043090aadaabacf6ef)
(k 7 10 0x8cc742966a608a7cd4ef75c4c215ae4d59a8ecdc758cd17eeb35d4f9a8b93348735e333312d14b554650d3d88535c8c87f80a9480b351f271163ae969b8cd11637bacd7999371ae435d73308b75c4eae113529364e4857585932486a7d9b33059434b33fc9cf75f07b27d366b9721fc8ea144d9ae4f525669ee9a11e404fe779ed4a23c8ea6c23e3a0b27b80a958211a9f3bdd73b)))
(br 125
(k 7 11 0x81a3c8093e27e8aaf085a694a4bc9f5994591ae4809194aa4a0914aa4a80a3d4a2fc9ac3c2e6a71f0fd439372f5994591b3426e850612a65a4353597d6d122b72f10a3f5192a51e1172f3dd4d4a152c50c54668b5391b5c868bf6685ae4b2f43536495521c4951d3452948f8552954597897c950187a143883da254aa91d2494e24bc97a1e7b4ab366aeb)
(br 69
(br 117
(k 6 10 0xbf9aa824d6a64a45499aa2cd52dafc4c4d57e1d2869eebe27d1f69ccc8f8a974c8c2b4b92544acd67a3942a54b35809214d64b2f)
(br 145
(k 5 8 0x5cd14194715998a4dd1f56c74af11f2995d5691a5884495a7f2fcf713)
(k 7 11 0x23e873348fb5c315135c91d047c765f5b578479374fa828eccc478f68e9014365f5b6ba245191e214a32b48fa9811f195052d9ac4cf61dc8910e44d3747cfead1338091349501a3a3e3a254ad15262d3c47abc9a95a406a6d70c58e847c755e2a49aba49ab169e030b167b531535d125aecd5af5b97a949792f6689bc3d1f03f576b72f8e852871669727f3169e43c336a71f086bf4d3adcbdaeb3)))
(br 55
(br 146
(k 7 11 0x23c44b044788f14aa33b862d3c295475f819df1d15a23c9b60ac44788524467919d69f08ea04ad304729038ea7536434ef40d221c44cebe87a469b6687740ca3a76ef529ec2bcb94f95b3bc5691f0352881a4456a94af1123290352a6d829184fc844fcd44a8c14dbbdd72f)
(k 7 12 0x304eb18275cbcb5862d6cb94065e3054624489a02a511980b051f1d1d6b119a528d31c5224d9ec2bc4650ad72e51226cd710ac5919d69f1824787b0a53da6c48a3e023ac52a3c4093a9b7491311e32d1460cd43da945291f0115e3fba5120ef52a8d722946b99a4d9ed2a146a514a6b9ed8b41))
(br 48
(br 146
(br 151
(k 7 11 0x9b15aa52bc475366b99a40d221129b2bd823bc809465690143c0d4b691ae244338912949e8719a8e922529fd662bcd7334a53b91d35ccd4fd6d230d321e9b9089b1aea09dc3f90e52acc5554b8e99a9f9a8ad254a5c7c244fe43acddeeb)
(k 7 12 0x2549b30475a8c1c47f34cef498879de93298ad2443f90e9b339471d049b5c9b3349159982b110f40c3b8c543bbd4a1666bc3cef1de91903af9fd36435033bd227b059912872bca3a6e3a6b821536b3668899d84d4ee77c3c224958fcedd626cc515d8e87b75bbe469f))
(k 6 10 0x2165eb312a771d219d2a28ca9628c54061e21a629c4951ca474eb2966b0197a1c668729ed22bf12a1dd122258231546af11d1ae2163b37628c52567a19ab312aeb86872a6aeb33442c76029f))
(k 6 13 0x13b1d35cb9232778e2af1d64e97213e8923c44b055e1827593e47bbd234b1820d33bcb238ace3a23c9f464ef489722cd236b84bd1d43bbdd6850eb868eb77972a926acd))))))
(br 119
(br 83
(br 117
(k 6 10 0x476867f08ebc62621af19388ecf5254c4928898ed0e1e23a9d91a142268258b04a1898c3c5f92b278082b9628ed0c7298210e593cd04a1bc60649c91a6c4b626918aa92b79939561a7b)
(k 7 10 0x2e48e8f687192176022b5e220286a1c798ecbc2d9365288a9ec2a8f2855cc3c3d959608ad1ec9d22a164f60f25959a163a10b313053610b3112f3cc557230541474325832f15a3d91344847d04ba394f13265e7f52c0c9792abb))
(br 104
(k 7 10 0xa523b150c12bd0eeb1d70f04d94ac1978eb12b1523a2765ea551c9c6987f28e4e0891132f939fc3aa2ad34d8454fed324ea35c8952264a9474111e51c7451a7cb157bf4304a5478d311e7591d8a9e443cf69d24a8ab050f03)
(k 7 11 0x97c0d0f2265d913699d68187b10e40cbb98a3e1f4720651cdc4c5821133fa6c95244f61e49891580a451e4044894aad2e49531547270af2465765aeb17e27c5f90e7b75c3e8e43c3065e1825752c0e6e2bc3b95e570f651a1d3b10e8e962518bf21cf7470892949126cfe3b8e534c7b28c4d912c143cbc48a3a588eb2c54622691294aca27474ecf622a60a4460a945a6a6eb14144a9f031830d979be4f25)))
(br 107
(br 125
(k 7 11 0x2fe63472ae2fccd47d7c52cbc0e35399a2a4cd2197846b3426b3138cbdfaaf14a23e8251d2b2bd1a58822662fd2472d1136f14a5654591cce5ebb15e4585791545a54cd2c66a23c66a347b0f6b195842a2c48ab2890cd2b8f6a5a9896a2444cc65f0f0cd2ee5a54c3da7e9e11a4fa166605c8e36d96a4b5387838d1410a672bd36544e32519a56945494e32d09b92c8414a612ed5a14a8b42cd65eeb)
(br 126
(k 7 11 0x464d31a619b3719a5fd7d2f99a2c255765791569b44089379a32f50576345415783791668cbda608b5051e3948b97aec47abc226823448b97b4e63131a24a8a750457b459a404669bc23f594a97e8b12a66b46a64aca1a568913950656396035b454a194353895a268331081256724d5014ad3144b465f0f)
(k 7 9 0x27c429ec1ed3f4f2a2689cb2f19a5f92d166e597c9c25f2d5d8af08d97a2e6669896cbdd614e7b93c4c2448b4788523d1a14e68d0c9aa2cf69184688b54b94a1a6250dd735978a5116e90389bd224d5167b0eb9a9354bdca15c489160c2674d9a67b92a16a70f)))
(br 95
(br 117
(k 7 10 0x2a446952e54d41bc74a2d2543c0ca289995ea99286751c21d5a64d5e6afb04a972a38aaa54b9abcd5f71f20611da1c0c5c9d2f1458389732d49455e6b2f24a4c455334b99ad1df60fba3cd44760678d0d4f0f0ad405ca2c4a31ecde4350140d4f27)
(k 7 13 0x116598af0a7a7a4e97ae62b0f131998e593931262af3343354f2787c042e5162468accd5e1168702a8ca8b98ae4cd262af8786f29e4e0af9994e4dd173148e26fd11d8a898ae48ea620e28b8aa1c2349d2f8ad1c4555fab93362aa797845a2ab922a4bd66cd9b8910c597cc497ace4f0329e51a06878a7cbca315798c0c21cce19e9f0f6682632f95d5c98c3d5efb))
(br 135
(br 83
(br 117
(k 6 9 0x58a9f3598d1c1c44fa6e4a7491da3d0c56943287234a93d74bc4428e21fe820fe428e3434f82cb346688574a6c4a99a713d8e93351b0124a1ee6a4b427d3725121448854fcd686fb)
(br 102
(k 6 9 0x1152949509b0b27d94f27e6259d8cce850a527b23789f613eb912ad17e9e41c6027d8a50e23cc95d29d)
(k 7 10 0x14322a74a32f10e58c8ad1c48998bf4588b240ce98e874b9458bf4fb10a3049d97c0e629b20615a797e9d2113352069b0651e512fd978a9d0c428fe8f12a7b089465fa78885274bb0ba7f80cbe4e50d193c4448898cbf4e98ea944395a788156632f7e9d2162fb1154d50e58bf4e94588c91b013ec91859cf49aa2b43a7bc4439622628b1666797bf50ab9)))
(br 87
(k 6 9 0x19a19ad197a3c225cae93c41134198898cbd8a31458cc5162c4aca5e58c9c979633112acd68bf43b822662774ad5312b1de632faba6efb)
(k 7 10 0x6f3450126ea3c0c33bec26c3151568a1dfa2b4e978c743f8e90e287459031668aa474f0c57e9f622e073133ae40fd33a54de4064a0f2fd68b340bead22a9aae51626a5f10a771170392887335a24b4344aa5ccd4428851dc5492a552e66b2f1769284da15310bb4a954b99ad1df6eb)))
(k 7 13 0x33c8d3704aa8b19ab93148d3799a2c455a644c9512a871454a99e4648c4ac54c19bb45fa4cc5cc544fa2aeb115488113454c6a6871622551a775d85795d5c2edfa908a38acddf6232a09371831368bf468c064eaf))))))
(br 79
(br 145
(br 117
(k 7 11 0x72953011f71f0a79e88a9ca8d324396a2bf34e030f086c6d52578af132bf13242a34c910a5fb4e02d70e580a3e08d68d7c1e52b519ea4a1c4a283ec05ca8d32472a4abfa193d4044294b2569bdc1f4995f8bf3b88095a929f486a64d1438bf12af10bf1e68a14f3cd149578c354e07d9ea86a715ed1059132d12242cab497885a29f5a65fc95eeef)
(br 107
(k 7 10 0x63a6634c69c345f9a6e58dc043164253d198686b26c54a2b1b57883cb53314786c6d8efb0e6429193c92512242c6442b14a95f93d404a2d0ca928b1910a39b159254c26d0b5d0d64db951a4052508568a021fc851e64a7b24268a6da6f7)
(br 123
(br 142
(k 7 12 0x1663ec04699de2ba8b2cc244f6429f632465d3450b90f674d04ea29d0b550fd464ef3c9193bc77ab59269a94388bf3e9d2e509b3267a4f5199981cdde7b0c239a6682c51de1ecef5f8854ec42a6c4dd75a725)
(k 6 11 0x49422e721e48d0a2bf399e21720f69529e3274d4cd1668c527aaabec568fd7d9e42e4c5458ad26536555f68d57d143c9013151a18af128a346aa62a34bf5c8f114ec924a68b4d4a23e953459b3b))
(br 131
(k 6 11 0xa2c647792d3953608d42c75170f09552862bc4fb5c8e92e43da559a1218ea8a66a2c335167dcb420dd2e54db1c66880cb592464f272aec4cdf6788418d64dd2ddeaf)
(br 119
(k 6 11 0x133672e57e6710a529724d89b338bf29f710f25ca622fe3b67434e6a70ce5389b9888d936872c4bf8ec3c2669634636af10e1326892d5e2c49bafc344f6878e925264d12c536d3)
(k 7 11 0x8dbec436022433b4c5457db1c19d5e638c72be2a28b0d788b934c6692aa184aa64d1ab8952e498a8a71978869a2712e43351a9533abc668cd3c55d5c9313353212a8aa8ab97db1dfb1f17e749250e94db96624946491b5f10a46d0d9a22a3352a62cf5e2256b917e53d9b0110129cb9aa94a628c70834397f0172cc5fb0f))))))
(br 157
(br 125
(br 123
(k 6 10 0x214911524890d4bd0a578fd5ca242a65a928d70deaf62c1c9a8639ec9aa8d8a7e8fd3c99225b5b15b3726a1127b0e6ad23e072569a9452d0d4695243490c95a628a4ac7e6aeb)
(br 107
(k 6 8 0x20e7910a54bac41ec64546d11e83aa65a11e3dc0c81c1cf2c715214e2a8384dc1e661ac8375abc9993d8192114e6e4b452ccc92bae5ed3)
(k 7 11 0xeb09a99dd6106891e27ea94b311a339471526aeb2423f4d32aa6999c90a6aa38acdd5f1f26215e5c99c6292a5ca8e2a15a5c92aa35287eae53111e519e27ea9428d5e146af295a7158fb1c19e062a5d613a968f2a520696a2ab9638f12ba7583cc36972d1533308d62c555f07)))
(br 131
(k 7 12 0x34533282999cb0303be96d15798e9989d396068318a1debb23214b75cb5de7912d77a32833e886d15154c857a6c63c6475bbc6394157b14def1096bbce55d98e0871f6be3bca93154a4dcbc529374b336062942655a80c5495494e5095969ca1772d07d3fd2e4aef75866a5453a94e507f37b15eec9)
(br 123
(k 7 10 0xc53c462a4a8f92547daed31a66b99abf135214c56b8d72e57e56d37405a6890629bc7d1de1fd5a3da9d9215b9eab41edde47e66c511e0de7b448b4a5a615684291e3dc0cfb2526a4de5a224ada164ad169a94808ad28a67155429cc389de549ec92a8d7e0f70d4043da5e8fb440be851cd5a50d0d47d123bd213ec95a6eb)
(k 7 13 0x10d3465ed36bbf47290d0bf69b95af0112a20c7111a43a55d6344f126635da2d37ec7c5d858bf4a51fb1f6991f7589b17e3f9a6872bc86bac339d664875c35e34f26f4134429506176a5648eb5fa9e36ef08775892cc5153366e45498a2a52cdd8e324bf34c132eb5fd5c475a747236396821a6a592cdc1374b64839bad7ea77793d11b395063cba490b244298e75afc808158a7259bb4daf03))))
(br 151
(br 117
(br 105
(k 6 9 0x1ae2266a0fabf099214fa22c7b1cc8556b5e4afb07dd544ccfb9acf55a15b2f94347ddf356887d2243d1a238912214fa510a5568a544cd43ec864af7)
(br 95
(k 7 12 0x2e438c966a1c49514331c950f032862a64a1d292867319053112a552e66afb22a728a9a07252aae5548a98f64d08522d9296887325521cd1b6b172548ab550aa4293a0e28735d16639ac041f48aa4a9921e06ef)
(k 7 10 0xd1494e34316603197d67257bcd45c92a3a53d7b8e54d515808215a3075da341c55a41d0f27a8d1bd2a5cbc40e36d4d8955151a0bbb5a97210af6bd4c7b9ae429e64a1e4bb10eaf0e2154f246bdc42827a1d1ad79abec3ed0e3b9de4943be4a72a24929327da560e4d47b9fc80a4a12a6783a6ca59079293210b0737bbd663dd012035f0f74288b92bedaec9)))
(br 152
(br 125
(k 5 6 0xd352c83c0c2be6a28b0d063adcd5af1b2aa5d55d5294334e4a52ca74dcb4d1e6b0f)
(k 7 11 0x23669bbc10e39d7cef8d8295df1b64915394234bfa5cd61f0105cb1c3990e53d416bc6d7e1a31b136ef699012021c4b9aea2c8098a990b917c5c9cc3d916873c85da1c9b46a9c2bc9b9b83ca1c9b53972d187bf422e6a10ea71728b7e8bb116a0a6d1a2ec9b0a73d9764dc3cc71764dbbd921ac9b94e17d0e8b5f863a945d9168708777a6da703))
(br 131
(k 7 12 0x2eca19165dc7418a72d2e3a15a5c98a68874d75365dc761e8d1150c73d86f4dd157226d1966bc454a325d92d19d3628cc7155819ec2f90e3daec9b8e8f76bb240a9b15437b84dd4e67455789b2144dabc4289b5788d2a48545bddaefb)
(br 138
(k 5 9 0x18a68c748d9a6d721e5fae6aafd14e669730311b11acd2371d35d7e2071d35d9301)
(br 82
(k 7 10 0x314610fe63ae42a6f73f55e10af72bdaefb05f3da067e95b7887ed14d77d9e480862a4b0311b77c047798af78e8fb08b62bddaec90ef40c459254dbde3a1163d81a2519aa2c929eeb6f71255695242bedaed3)
(k 6 10 0x778c97bc747d8fb21ad37bb5c7e9033f63a206ef10a31522f73347bb5d9240d0f1facd35d7e1de496064943e95d92d6c266d69b7bc74346361a22464b5b05142a6deed7699531faf734c3cae5f6b3))))))
(br 169
(br 131
(k 7 12 0x52d031ca394579126fa2ccc8190199a0c8a89b66810b193c8e946a2c779d23a51a9b8e9290455673d929e5d70f099c557221a4ce8a9b03c9161e4fb33a2c659a4cdd6f129628cf7146a59ee9114b29dee878e8549258c9ed9a0cecd242e54d9ae485294c5331df2575b248198e0f2c718f155c84f09f0331c99bddae4cc45c54459532575899c348c98a54c944ce8aa1c555efb)
(br 135
(br 117
(k 7 9 0x4052512a12a779590392d5c26a959ea4a34c4acd44ad5e56672aa14e7926a959ea4a12a770f23fa9e567b14e11a3ca9e4208e08e7b539e64a25a8d19ac9809352b3250bbb6cb5f60554acd49acb5ef43)
(k 7 9 0x14ca50e31513645d0c7e88b11a9b8a966670bf339033c54e25b15639ec1e5d247868bf62a26c68bf5662e4d114f1925ae92561fe5b0112d80c94f6cd1ee23d4a3f62a1a65899afd11533bc5363c46898afd3a48f5d83ca9c33632fd0c79ea32f1099d6e7a224711f4a78cbdcf71d))
(br 143
(k 6 10 0x99bc420d16688b918a5cc5437acde231c45572335336ba2d7e266a526c68abcd769bf452966578d72951635cf6f71125296624a892ccce1663dd145783dd158f155c857bf419d5e34caf63c5662fb)
(k 7 11 0x4dcc48a99abf09b1128b9bb5c8a94b2c4e998896b1cd33ac47ccc57890a158e3f52d485a64f52181cddaefb0bb14ad32bc2557eeb95bbc35d1d2cc669ee1a2cc6999a7b9e852a2c5290e2fd9a7b8c9f621a4d67abf0f6fb0e21c61a4d602d375856464a9516295f6d74766ef7))))
(br 117
(br 135
(k 7 10 0x12d3947d9df250a596866b45012e66a3a50172dc45691d4292d52869a0f219293115269c95cb5b10a10b318e853cc5ca404b9121aaa02989260e2793da9e6b0303ed36d10f6ef9689b1923cbbe4a27a80a9cd14941550a5dbee6a95)
(k 7 11 0xbf0bf72b4d031334b6863d854c3454cd636fb0959687d32606ef1f61523d8855149531afe1a26a790f631952bf34e4a0e54d682bf07110a959abee36f7145132957882e68b357dc7c25a9539525649254b5f707))
(br 131
(k 6 9 0xaf2067ba2cbb15e831365db24506965c8a2c659af10f7192672bd3639472a34792023ddca78abd16206474af779e5770f21e819722064952d45bddaefb)
(br 152
(k 7 10 0x52c6992d95bbc668b1172bf458cd4d97626a8b136e5a584594d5b80c3c22dae778ef648d73bda631c67394d30f269a2c3caec8e8b1335fa3366a3a5ca7b87c0c1532d34c5897f3340dae10a1e54aba89d1e4549368fa5cd61efb)
(br 82
(k 7 11 0xd72331f3bc3a4c934daf0311b9b86bc6d9224b3369bdc3c83c9ed013a4d1668a1c6440d1b3c9eead119495ee8f3a4789254f4f2669d2465257b9ee3b0f0a31e58e0f2c734c11e63999358d836916428f73581bddaefb)
(br 89
(k 6 8 0xf77d8c578ae48f9de464464f7038783db24bf0854db4def1d101878bf26deecd2367b88dbdd7e2068dc05a6d7)
(k 7 11 0x1065f8fd3bd2b2d3c61f4f0d32fdee214e54961f1d1354651b4ad7e255354961ecd2067b880c6cf75f99246d0369822c918193542c6df6d707ec3cbf17e63bed7240cef2070f11a64bdc22dfa779eebf8e91b1cb0126e8c9360963dafe36f7045bdd92485a70318e69a06254bf8d9334d52d7bbedae89))))))))))
(br 145
(br 61
(br 95
(br 83
(k 6 10 0x87a367f22c1928ea2def1313346d0f49e027e893b1c39c3c8a90b1b77ae44290d4a91b7d92b435fa50c89d4deecd04ad564e28651495afcf48ed55257b84319cf72a4154858e9fddeeb)
(k 7 12 0x24e7bb34d71fa45893a4480b5da6991fa7d88ec646bc95ee434779ef254c8eb1d66bbecf708b5cbf52ab124e758216a277a1c4cc9c5cb1e0249c45ae48d9132e516877e91b1fac710eeb1d663b5df63acd72667d8c53be4a917bab418499758b963899ae4759dc495d61f448b1626f7458eb0b945bf4929164cc045ca366390d75bed0ea9))
(br 83
(br 119
(k 7 10 0x474b921af113652b2486992730c95283cbc572c723a98a4e21458ae4b60f31d39c3c294b946487cc5fa0fe872560221458a6e1b1b07d326260c2428e7554963a0864753b39b254af70f221b45184a915a86a8a854551a2542c479a2c35e2eb)
(k 7 11 0x11a63c1c11b013c64e1aec71d7537b9bc7598e193013c64e1e290aec668b65dc9e0e35c4f50175d4dee7f089a8af14cd275d8fb6b85299b013f486bc58e0aaa7a8ca1ea71d23a80992cd2a6d77bcbc93892b3492bac57e7a92c75ee3a4cd24e26d2766b248aa360215f4ab341f52aeb27ae9788cd0872c6aa52cc466cadfb0f))
(br 99
(k 7 10 0x4aac45c92aa5054c3e02779ef25095529016ba64255fa255e280aec44901568955299a0ce5693187bf50121e8fa9ef123efb5ca2c326023247bb4e4a3c4fd2547bc94749a664c047b92aef4c89292a3a4955cc7df69b)
(k 7 10 0x87b441e4c9668d324b0f47e3a494feb30d67b9133dc3468a72a4ab13b880a62991eea3c94d1438c912f64c9c43c3c132791fe3af70a524e989013163a9943b4d66ef0f2469a680812a92cbdd6fb10a3fc041cc4f468d169bdd3609969c0426592202993452569bdd66d7))))
(br 73
(br 88
(k 7 12 0x43cd308ca4b1d25ead7b8951fb554961ea712f7b90787b5c41cde1aea7254b987b1c7d8f73ecf14c895a55fa1f435df69560abc15b553a519495ee35df6bf09b7b98e26507578b934472a4a9b698e510e53ace3614586a9dd6ef)
(br 70
(k 7 11 0x7bb5c459f63dcd756afc45b1c4ae0241dde2249514b838fd37ab47b92ac1a09073048385cd55eead4588a88aa55d6d728a12aadaabddf6af03dcef30abca9568710eb1d6ef57916ada28eb15aaf3352a2e41f6bf57ab62a17c3a6367ba6c3ee8acd1eed72be1ef4577bad0aa7)
(br 142
(k 7 11 0x132a5439557bbbc08527a1e3632445a4a7f136ef7bacc759eed7136224c111262a654ac70c70f1639eec9978f73c4fd87852a648d92743d1b28aeb3c89ebc5ee8577a9c7e9de13656bbcfd418712b477a02996990d78abc1df1b8084295a8b11b22d0aa70658095a62a65fa0d634caabf51945dac778e9a0c6deebf)
(br 151
(k 7 11 0xf73acfd14e2a2eb6b890945a9bdcd757bec4352a4557262889b150d5689922c9b638a299c898af1ee8ba2ab54ef124e10f1b778eb6b9273dcef53846dde4aa943bd4aa7132869e277a6d8ec903a9928777877a94d70f792a6cb9638fd57b4c31c4cc6c8b1274cabe0229c4899a46d5e990b3668a72b57243d571cac757a2dfa1cc629fa8dabdf6bf)
(br 160
(k 7 12 0x6b98f4f1ee34e0eaf1277e9eebf1ee789512a52734c395329b808a734dd618e53cc5fb0f08d9a69b11b639a6a521e809caaf24aeb4c8d33ad5aef0d731e9e24e7ea9c133013dd36d70c54c9d249d2a60874a6daec7879013dc62bc435d5262bec879eefd57893ab4993ec4cbdc8095afd5f89517e69889254d15791bb08d34d8953158e9914e27af1579a65fab5de45)
(k 6 9 0x1d669b5cafa9ec70cd2e58e49d4e26ceb6bc3c1929b63843a6da629dd6ef0fd226f7459f6bf1de14545afdee44d3143487a2cd17e91351477bade235ca2bddf6af))))))
(br 67
(br 88
(k 7 12 0x13d14e77c342cdfa1af0d3bcfdbaa542b44d94f1d7b8ad2143ad4f8dc35de0bb56cb5f6344ad0a75ca1444cafac8bf48972957ed5431caf41de208b3063ec718f5317e63c35fa1af190855395f5523274966f109b68b4dee15b411d6a7345df4502fe8e6bccdf63ecd37b90f77c947b8fd3bcbf569d2e5)
(br 70
(br 83
(k 6 10 0x325162ed3208b868eba99de5556d1428a3259a714584850d54cc2715da545c9d67e9f6808eb77c54979ae3bdee35dd625f010be4bce2ad23a98c3d161dc7dd4d7685)
(k 7 12 0x35c1e25f5683f5728b2648fbed36c70b91cae90b97da14748fa995484c98e8088377c6c7ea2c63bec779f6eb56afc808a9cbdf608956bf48fbed8ebb12a31df61165d9f6c521e8097695388bb0e28b1222c91538bec54cc77da24404714591f7d9deeb569011d6ad22a72976890aa8791580976954c9012ecad05dd161a404bb3ea5582af))
(br 142
(k 7 12 0x18a45a4a7130422de23bd7ead15e9d0c90ef3eb4d0a3dc8dbbd5a5d8779e2ad5785d8fd31516ad63a9434c3c55ac75d8d321e8fbdc69bbd661c4ef21af1202404ef68b4d5e34d2720222d8afd23675bbd7e9918e3bc2b442ae5164cb1de218eef6487ea02c70c590bdc42932ef69a6c1e61e32493afe0210a74c3de2233537b9fa26c26d3214b3d5550d56886bc4bf42c6c8695a3c47942baddea7)
(br 151
(br 34
(k 6 9 0x3dc53bf46694e0f2bb6b9012b4bb57bec2e4c51d65854aad578a2ab54e2bca75dbc43ad5e2948b598b335d763dc4c532214eaef4db4c264d6166fd458af7d8a91522a5ca77c05d6bf)
(k 7 13 0x7ec6cfb132264ef56bac2647735abc7da9c50457a64fb8d9a6b310f788d71014cb1d9243cc91eed769a6c6995e5387d9e4d33256629cd7a98f163aec2fcd6758a92943bd92495a69b3083255a3c5013f4c552b1c21aad78abc8c8b37eafd161de9b68829445d155a5dbc486892a6c8b2ed0d809ee77b24bf538a71365db5c8dafc988ada2abc26dae5f8a957badf621))
(br 160
(br 34
(k 7 11 0xb31f63ecd34d84cb4d66d71151e475d45273f61ea729e23262952fb8f8939a7013c4fd87b1c2b4c5788c57d9016992743cf77eabc569154c8d77d8e520244967537eafc34d8214ef12fd5a14b59936d323675afd32ef)
(k 7 11 0xb329ca907da555e5493a670e57b90f7e8a526c64a9ddec110f8091f7da0e2fc53c3dfa52c9b46ceb77ab4295d26892a92846e4f018a8f7628c73dcbf43dfa3147bc94e9405ca34c5b1013955e6b18e395a69b2631b0bf2bc7d80a4a72badde99))
(k 7 15 0x1ded310f7e9d6bf05da553253bc4fb04293a548ef35d32d3116bf808d32fdfa34dee2cc8b3acbb788c735c2be8af77d8fc3c90f3bd4e14a75bc42a55afb578fb3ad7e2bc3dd0f3c97e8b5994c1a67da6d8e5d97e3acfb578fb2fc3dcef4cb4d66670ef6988b538fb0ca3ca2c3bd36d35988b34c62a1aa2bc462bed5f07))))))
(br 83
(br 70
(k 5 9 0xfe63ae4d72367db347e9077dabc77bac255151fa67264ad57a6c3ecf22159abb)
(k 7 13 0x93c3cfb20cbb1de7d8af83a6c7b9368c90f7e860badde49cef15e9b83841e4e8c9de295fa892329392b7e9de951f677a6c8b4117266a4e6b898bf4f12d8732bcd77d87ea65763dcbb176f14dcbc7b8aac0507939073c4f78c95d4adfa10a52c6c1e50aeb778ef41c52bc5371d28a42a4a7e9de35caf4a833abc35ceb7db0536b1))
(br 87
(br 126
(k 7 10 0x11635bdc3b8a2bed8e7b94d1b1f6668b9588fb2cd1f29f0f21b274a99c2275323b2b6295d8c92b808a9d14e5316620c7a7d161a40493a543dd224aab42e53a4d94549d2a6715a728bf49cca4aa66ab2f)
(k 7 10 0x86a64939322fe3a978e546c049b915515513158e14546d44c518b371768c98a545333ad372f6bbeca088b8e91a299218d8e54944a936c10c545936ad97bdc3ed1a3c5a639466becf73c6321665b0e5809e26b10d78a0272a6e4f07))
(k 7 10 0x12f11d19d2f7b8c158856a949b59bbc54e0259901080b951af712f8d9d67bbed36d715a5287b90789ab4cd058a147db353a544d33f55ab9062c1ea62e4ad3163a464fd15a5cb4c78b165ea545b1c2351d7b9fa3f5061df1b49c2e636c718e7b8c73dd728b568fd22d6235d66bf))))))
(br 151
(br 61
(br 95
(br 117
(k 5 8 0x26a857d9de24a9abec9ac0516ad1257d892b9602494f10ef0145aa4338ee4b454d93553ee02a3)
(k 7 12 0x46c5cbc48e8ad489ae554d75c848c9ccd1324ab5d6608dbbd222b5ae5cd562a3bc38a2643d728b0ce44d1b5688aab469b1522668d36ba648d99a49d0f29f1b5ca9e62fd0a74749993a26116b9334d7878b34c45ca1b551226bb94a7a83158dc043390f26b1b9882e66b1b0fd51acd9a2630f13156b4daefb))
(br 105
(k 7 11 0xa51f69b0bb81c4c5c91326ceb8381f6264dc1c494fa4c5254cc9d1e1d72511262a649cb450eef0ef928ad84cd6d0eb38e8ad3bc8ca4a46525ada4eb3528adc75030a59d8d1adbbd3624aad26dd6f7113568f71c47dc953643d41344990d143427935529224d55d4cc96b6f759b5c6b89da9421d8a5693699778479cc8726cd71698191d35def3b92892c553141d72c7)
(br 125
(k 6 11 0x712550e4dbdc1037e82e8f2739ac3cf75289281e4e7579ac3d7240c4953598c3c80992f766a9c12a989ce361ddee25501495d61fa4aa8a9a9cc85262cd18210afd1173598c3c45bdd4ed7)
(br 135
(k 7 11 0x9299af719abb11a3dd0128268bf5663dc7332536d70955292514a956687b9fa95495016b87e9e28b5c925192994db1c928f1ad9763f4f113dadbdc749ef078e89ac652b1ef251ef5b41d1566892d6c506da8cbf5016b8a18879aa4e4dc0c9a91b0113a728d70d772a2b4314a6b90343a24529477293a733cbf662a7)
(br 100
(k 7 12 0x39a068dbbcd710377a9c809dec71ee779ae13b81c1c5299af71033dd1b43bbd4e35ccd1197ba02a56396c77843c74cd7b9ae22c778a535e02996390d0cd8dc044363663bbc4d5ae6693d4051952849e322ccfe9aa94d726acd2dbdd4f5f051c9d03539ae3c43fa4e23d9a6bc058e46c41d4b030e68d84aa6c3fa9606a714e52aec46c98c0d4ac73adde1dea528c405de8c99a6ba9dee6f)
(k 6 9 0x18efd05dc6d2753bbc3bd7629e4e99c1c8e99a6bbdc66891294eb77816c6f52a5452bbc83ae58e3bcf72ed1519a5c8ef4550d568cd5dc1d4ef1))))))
(br 73
(br 125
(k 7 14 0x103206d31d60c947b34324799abad66f704dc3cf752887c1d724c4f766a9c14f0398966bf1ee8690d4d47b9211ee78d160e26af775d4c7b87ba6cc5a5acc96907a2a3675d9d5a80854e4a9abaca591731879354dc26b0f98a9e56af0cd256737ea424d460cac9a95242a2c15e45cd662738782a60e8b7b856c9496a943f662609cc850b14b52157aa5a61dd530719a87154abdd6d7)
(br 95
(k 7 10 0x1170f49c10b0f45bf493bbc29dca4e8a745c0c488e546ce6699163951b31c8b53887cad1b07139a2c4d4e30157a2422c95c6dfa2bc8b46e0229f1b77843ab41fa8b46d7266a9e0715116244cd21aaf8d85b256af1ae8b46e0277846e4e9133606b3)
(br 105
(k 7 11 0x712e58f3125645b5e1efd40c789252ced11162e525a9b5dd7070d19b97240e4a137256089292581a6e0e75bdc4897246c6b52898a6483a628ac948a9122b5eed14d88aa8a346727f0d19ea4a344adaabddd6ef)
(br 100
(k 7 11 0x8183389e878d84e52d839fdd6ef08b2463a1fc8b5299a26a77cf50175bdc2cc59c05d67bb5c5493624a4c937011360f739a65de891de3be4a45865155329552b1c49c3398245c0c66c3c8ac6e0241d0d78846c8f52b1dde22cd733477a95eea7)
(k 7 12 0x6b8a772bf4ef3dc29d0d9391d35dee628a3116af07b96d5ea772c1c116a735dca29e061c4951ae6694a1ae57a2662a70a5256b353ae5fa4951b1668b334d77b8f726aaf7581d6f745abc2bd2a5c916c70fd579eea746c3c87a0e31483a56ad5284aa6b3d41dd61365cc1c62a958e434569731515e45a954ef1)))))
(br 169
(br 117
(k 6 10 0xe94f483b445dc0525107929013bdee26daec9083a555ef126241c8e936ef6882eacc4d9668992b4c5d9ee25469c955efb05564aa924a49516ad8185495b2524aaaa660249492a6a5d26a54a25f6bf)
(br 125
(k 6 9 0xb9435a6538ad43d5f071250d357d160e40e628921e6988b53869b5d7643cbb57a945d9a62b50f2ed5e51464b35eeb3)
(k 7 13 0x1071925f8f769cec649a622a52bc55e34d66206892cd7e6b1073291a6488aa0ef13790735e1e5f9073dda643d0315a59bdc8c945789a707a58404fd6bc3c4751a8c9a614ec934d4a474850478eb24d359bdeb68b18283a1e29d1515b077884964e99a070724a669af0f20ef118259a0663bbd9240d071124364a4e5a2ef69a6c69896982669af0f808749828ac3e0629f3729c87c55e2bb)))
(br 157
(k 7 11 0x83c34e53bc5dd8e77a2a839d6f1083a9e063dd8e304a51034da9c436361ac9b8189975acddec909b132c77ea0621a9b7783bd4a4346bc95829b3adeed306996c69c56063bc27469d764a72a2b0344826637011de398fe69c0d66132ef0e55493a56901495330375afc5f9ae10199abcd33aece41ceb34c3155a80abd6629cf712575afe06fb)
(br 49
(br 95
(k 6 8 0x892626b21e8188fbf50140e2a8b10398bec4a8e51ca9d748469e28b1f6955689299cd7206ad0899ac0532eb)
(k 7 12 0x1317ec6c2b47ea073135d4e8b2ec5992557bac448af609274cc72d2cbb8388b26c44aec57bae1e8d15a578cd5d8ad2e446d5aa72bcbb8a8910991e58ead15abb5284aabdd6f10851e5ee5d841d76cd0fd4d61f315391b14a8b3dc548f742bac4c61e7b90f29516a721e8da0e4c512529d6bb6bbec26636458fb24a1df254cbad6646c52bed763f468bad5ed3))
(br 181
(br 95
(k 6 10 0x23b6d2aafd13b3581a2c7d84e9330335a240d74a932fd1cb018d8cd81869abdf6b312a34d324e516112a908d2a5f645ab4e6eb)
(br 105
(k 6 9 0x294af0f7528f73bd32b30af59bec5c9ae0658e9aeb37ba2c6baec4761a6b8f163813c3d59c74598c12147127b5dee21aa921a7d77a6c24af70f73ebbd36051547aec95130704cd748592bdd66eb)
(br 100
(k 6 9 0x3acbb0a37d8a34d887c0d762630f45a9c226024062a3dd033bc4d9df01528ef26d82c707daed033ae0e3adae19a3edd7351d67f066c57b84de3b1b24a4c93937baddeb3)
(k 7 10 0x6b22c9b41ceb14e518a5224eb57857ab566fb0a32cce22ecaf2cdfa2bcd7628bb4d8ef41c639df153ade26f1d62bc6ba9d165d88aa2c8a94abb3ade214aaf28c40ce2bb0bb38acdf6790e57e9de2ee0e474d77b8bb23a31d73153ade23ac8b1d644aec639357ba6e1e177071762255e81cc457badf68d))))
(br 25
(k 7 12 0x15e5188f202996384054ac72bcd74b0d344982528d35795b5f8c151c6c5198e295e24048d98eef648639ee77c7477b24d769a6c22478a02a520278a658e14af114ec934e06bb0b3649e2698b35f83eb0480a8c395d2324bf80a64819de2fcef4cab6822cc77b24bf1ee58dded39283dd6677b4da2eb20e1ae7740d4a1a70398903759450ce579a7313ad66fb)
(k 7 12 0x53b5d01878d37b8c934d375b081a2d7e698c71ac5395e8b1a69b3690318e579ac69a6d1215e8d0c74db24d360d2c3c501878b38390f81aec17f033bd1240d831b20e40e6234d66fb0bb2ce1e2cc9b7d8890a3265672513659b45a62a481952e910345ab480a0677a657eeb))))))))
(br 73
(br 163
(br 95
(k 7 12 0x5191626a8b87bf4ef3ec3de4e49d1b085539170f3ed72669ae4b5131ca77c9cad9f70f989ec7b9726b87dc6c7db4cf7488d74590f23b1b31c7d9fa8b5385ae1e3962647a37013dc2d8e645a36fd57a24474cd8788dc9c93b34d77b90f404ef2968dbdd5eb3)
(br 135
(br 87
(k 6 11 0x4048ec1c4a8929ca77c1cc15899a9b2027e9e28b060c766b1b0ef968a54d4469e2959e92d4d602395359894b2a64aeb)
(br 99
(k 6 8 0x47448895669727b1364069626cb59ee0731136c12866291e315313048fa0889236b93148f8e89ea4a5920292a3c66cc4f6a5)
(k 7 12 0x225de872c43bdd6f70f21e5624663a4c492c74cd478428f2eb77acc8c9d292a9616c7322c58a6e624d458a2c3c925a991a4c4b341d62855c8789fa77d6ca5937190f64dc0c465e24c5fa8b2327eb063a4f5193f5010e6fb03db24e63c87dcd4cf036684c63a9ac0cef098ac66afb1359ebc41317dcd4e223b3d779e4aa8e972a6a44a35d6a7)))
(br 119
(k 6 10 0x93abcd12065192757a9c4d94a63883c4d5e831ee538819eea563b245295e2bd6644c52cad4e2cc44e1aa775bc47b899047c75ee58a6e0628e5626e0e3dd2b41dd6d3)
(k 7 12 0x75c9c69c0cf73da0ed703db5e063a50d8db1c6b846e4f01639ee35df74f10152852b24f14c87b2954e192a51f6b334dee1f7031f6a334e0e09596d4f033dc53b1cc905b81bec7bb4dae8f0b1235fa8390722dee4050769856bdcb33ac86c1de2af))))
(br 119
(k 6 10 0x1a2af31c63a06578c720eaf41a9c8398e15a6f5990d2b532f111b9e94e29c448991ed2aa563b2440c27aa53ae831b438eb5884764aa53adeed30ad132af44903236af598c73dcf6bf)
(k 7 12 0x649f67594f81a9c2b4de14a2959b4f12760d7d9223a4764a8f69bdc23c7f819033ac81bdd9211e23ccf033adf63dda6d71a678853a3ca094e92862a8e6ea79be06254b912a538a55c9bc4c90d53a4a8f7b8af9bcc9132f183b1c44dfa24e72ba60e49da649cf741de234ceb3dc59aa7077dabc46d2780915224b314159c9c58966d7819f611aaf1edeebf)))
(br 95
(k 6 11 0x992563eeb0b31ee4e474989ecb38d84747b92c9dd6ef0b38d821a9929ece26566eb938eb1327b2831b77c049ba2a2643ca3672ab512244951de69a6566274e52aa670ceef75c0c31c3dbae3efb)
(br 125
(k 6 11 0x7bc1c083325365f35d8f4f206295ee40c34cf74b54a235524c562c76ba3c4c464a951563c7c449ee112fd454eb08fa9a4431566a08893ad1aad8f8b1234b30c5465222a4c556d4e0eaf)
(br 105
(k 6 10 0x81b1c7ea06d7136404d10f68ec951ef711b11e93a3689294eb5783da948190193a6566404304fb4124e818c17bc9447b4536ef)
(k 7 11 0x639136b8d731cd18fbf457daf030af2ec3954e2eda3274cdd2234a73960707083c9483b455e404e5052b060646c478e22ea1b0757a0d4eef1767b8a0c6c264f237c0c4cbadde11a58c1c4560e77d045992a2cceb23aa54555a99578ef08fa655a5c98aa54558ef118e2bf036b8819d6b32ec93a06a78382655ac70c15195f3da9dee23a40cf6992368191d75acca0a3a9394b8187b7ba9ddec9)))))))))))
(br 142
(br 97
(br 126
(br 95
(br 145
(k 6 9 0x579dcb946c4c5730f21e2655e33d1c8da1ea720327113629d2264910e274ac541928299c41c51667085589227b8c95511a4ccd602f7)
(k 7 11 0x53cfc45b5c35c6bcfd1623c991c55f1f26aa3878d55013a48a9ca32a6b31538589ed1525eb3938405669d2628092d38a7daf1b1ae51cd7988d75987b0b3a5a4e3251d8a27c728ab22e6a4d4ce24d0b31454499ed730f1ae5ad7274848aaca73d880cd41c5018da4d66f7))
(br 135
(br 98
(k 5 6 0x40aac2aca56bc4c578a56b9e4528a0c8ca5598811c556f7)
(br 92
(k 6 10 0x2ac791af3506bcc4f2e50d711a9f2ac9b43925395ee0c798b95626710e3c9622747921dae2c58e7b1071ca8dcc49e1e4b19f8ab59931136f109d2fac58e21c399e4ab6b8b32345286759aadee85)
(k 7 9 0xc110ed71ee1455348ed2ab11e6ba4e1af31729e44994a2947bacd02304a9c1cb320e23cd760967250f660966e538c645d8b323655a3d5e33487177074f822d023c8b34eaadae264455065588732a042ae4e791319aa354ed1)))
(br 120
(k 3 4 0x66b44e90b99791ec7)
(br 85
(k 6 9 0x4651f1f096cbc8f9f8714fe3e47d76d71d25c8409eca56289114e8107f8facc49ce2c110248982a51225885c94f3f4bccf238c84bd02b348ca50a74094a2056660cd602f7)
(k 7 9 0x11f42bdc63cc4d118e2e4d14f898a154ee9053cd5ef0118e2bc9f8f8c17b8f72147b95ecd0f749c9c40aee0e0b16393eb9042a7dee2e58e9b10a32a9e4609d2967ed711e304e96b88148d8f1f0a54793e44c52ba452b355e3a51320523638af5dc1d0719)))))
(br 131
(k 7 9 0x7ba4f011ee29c4850a9f8d89b29c53b1e4ee912711553a3457b15d70f0bb19aaf938af31cbb1762b6932955f2774856e4e6689b42a35ef19136136c11c63275847a351911f2723627d761bc9f7ba6e02b5)
(br 123
(br 116
(k 7 8 0x854086714e8560aac5994e90875a3562bf1352154e0ca812668da1566f127e29e46224a514e4db043f9167b5589b13723295e31314e4f859cd49aa95e20fe9b061448eb3051a52cd55649c29d021ec67448f14ccd57f01)
(k 7 10 0x4698b0f3c429c892cceb878892ccaabad7e09f38acde30d1e23161e0658dafc22636978892cceb87ad45397e59bc61a2fc97bc41fe4e52c9b8d8b397ad6029904dc961e26cab4e4a59572f8c84bc674d88d9a825f6b53a1632ab1660c289498389bc1f5267f4dad61a153434b397aac27a4e2bc7f8d89b0ee27b5c18d364c926b397ad602c1))
(k 7 13 0xb35f8e975c9cc70bb5384d6464d662a71c61a136263355da9da207f42a9c4381d655334e3350b3328b23acb338a154f0d052d9c528f6378ff3f2cd4eb904ccd4a553b46370f13574860ccc63ba6261672f3a64e3045ab34e931c5ab5c6b9552d5154dcd7468b314ee922a5aace959669993afe3701))))
(br 128
(br 151
(br 146
(k 6 9 0x14b1ae2ed6f231df330bf9faa62ccbf2ecab3adde10e75d4c75cfcefb4c9c29c5a4fe4da7c5f94a872dc863bc4d89d43add5703)
(br 90
(k 7 11 0xbb1033d97630536a7176214711f49b8183890a9b75a7c2ecab4789f2ad0a4cbbc3d94a1ed8213e4ca94eb59956f70a712375a6cf610a4c8e2eb08b38bdd3e55b5c264ab758eb6b9034fc7795312342cfdd61c499225766b057e7eeb40d0a0faeb40ce240d824f09f9c51a42a8d36b7)
(br 153
(br 154
(k 7 9 0x46912bb2742dd3652a8c7b89b155759bd6e850c22954e14e55bdcdec107ba2eb2167593080d6f7429175f48ef2ad15f4d9d63ad3e52caa8f7a58ccafa97534387bd7c75afcf62fcb71ae9f2b25d8328ab55c094f554bbbca1e4699)
(k 7 10 0x779365ba6435d3654d0309f235b88727c4f9367b13e4dc8dde28c9f2349189f2adae9b13eef091a6cb22469b27cfa1845f9144f44adeaa8524e48ca9b5d3618f230bb1cd325690a6f77a94a99ae46a869387328ca6a7aaaa156f15))
(br 167
(k 7 11 0x23681a4e991363dcd726d1644c93adc8da7cfa1df1b3dc6397e7793703ba89b1274d93e7daaa14919833509b5d9355f84ca6d8e6b91b5ba4f1514e24e96b1c5388f55bdcfe127a9a6ac70990f6609f58f034d88518e9918e55ab5dea5)
(k 7 12 0x35cb326c891de5b9f41f41848a895b9de195377529613e63966b73be362fe07550d7758b731cbf818b33acd77bcd4638bb779eea518e2373757c35c8d555bc544fd034c903132bb9a8939ee991eead5285196e81234991c4ad8a88da0699206304d77bcd48d9ee31c3fbdd5a46d033dd82a51323895f50c8f56c56d6a7)))))
(br 131
(k 7 11 0x14b3ad1b49cf72bf03166ef206759a67b94627ab32067ba9ca39da4c3dc939eecd14e873f88d9a6872365398ecd0875993b53bdddf231768aa421fc42bac4ec0cbb438b50611fd123bd3b2513f818b58d91b44a159a465461aeb57ba7c28d321fc505374ca8e2a21ca39289b27c4393f51c946b912484f73ea650a3ac3acd6d715f2ee7e8da4227ebb0df03898a9a773f51a6d6ab7)
(br 141
(k 7 11 0x9b52b1c93afc26d8e7b8a526469a15ae9f24e3345290a87778a52fdee29cb31a64c90a9f6bcec2cca76b82b50e7f638cd0e63350ad72a2f74f853bdccd0ad2cd0a877783bd3e851d66ba657f2313227c20546569bc6ba9c9ba4e998a8d71ae651f43dc4f9ae7b136c13ed3c5fa7e7b891a1cbf3ddde0d65fcfdaf334288728c3ad3a35d0abf9289b042a2b3f35b5d6ab7)
(k 6 10 0x52a06d7146539564654af70ef0d73be67030fa2cc7d23d5599bdd0ab7146639ae08556a1ccd77d0c6693f2fc2fccd9fbbdd635c4c93abf1d65f99aef9389da7ed717e66bbc668b75fc9e0725))))
(br 120
(k 7 13 0x5acbc132ef29e5f0310aaa94a166870c729e4655a5e9b3ac29e871517e2954e25e9b63cc61e46c77d0c0a73d93655a94eb77cbc5f92f5392f638855bcc606ad01767197a9cb31321c54eb70a72f863a1c9b3d966ad2a8a728c21e3610ea726e5e99024c7b97a9d362cd0ead07b2cc9b5389b2cd32b73289928c2c87b38add6b0d)
(br 123
(k 6 10 0x272838a32ccab0faa760c6421d322931b283074f90751956099a0c1d6ec516e28cb7629072dc69a4ead18b0f9083e83ea4c8c897d25199aa1d4e552d5830d)
(br 129
(k 7 10 0x41c97adc9088b98ab4262995bb1413e5594e5a9c4992de630d1de5f94e0e29f08738a9e0e4bcbf5b843bbcbf13f070e24d93b1832f3ea9c2ce5e4bd1fa58915f88fd2d2f0eb48afcfab7928519312cd7eb714e262a78989b27ca751c1e3213183a7cbf04ca4a9151859c94eb5fadd8ae5)
(k 7 11 0x930a0a429fb15325aa4ab715a92a7c9892734e4a62931132b3057c9e9b989f452e4a4e682c55bb9421d193168213a1134dad4e339089a6c9f3ea144faee6216e33466a6cbb2ad07878873345aa3cafa46990b516b5f39976b78dcc61aef))))))
(br 128
(br 91
(k 7 11 0x1de97c6c97c9c136bb97c4c9a84ccbe2a4be4a494438fe9956846eb3250d699013cd698cbe26b54d8854948aa657e16a9b494faeb1a629c991363fcfc9f14e4fcbc4cafe364d5251524d93e5ac55d6d7)
(br 131
(k 7 11 0x2cca71766391b14d46bdc9d539ec4a96a46d333dd0a9f0ef2ccbb13649b1cfa35d6a44c18e4ed4f77a54f6cd07b77a954e2943e96acd0fe63b5d3f2d09f6690fa992f18ea523619d6653c3ea629b63b35df25)
(br 96
(k 7 11 0x4f97a6c3d8bb97c9c26d3597c4c0f6a553bdc21d663dc7721d5623731052a6a7b14aab97c9d4eef0ac8fa7b4a90e53d3397a6210f275284dcbe26c707f07b4a90f0f0eb3b98e2d49e4990f2f4d8b516a952656609b43cbc878f73f9ed4ed7)
(k 7 11 0x494fe59b5c52936c72fc2fe2a92a1c31cd7998d75a9f635e2a31c54b5cef92a7c234a5438d74f8bf8a8639dea51de5fbac8d867214bf21c7b87b5e4a2949a97f133ac3ad362950d93b5c24f136397e31cf73adae9321e8da4e31e263dcc76b8bb2fdd6870f76b91575a7e5e9910e1f487758eb21dde7b92710f237273dcfea513545c4d4e045cd525989f6eb5f92f29446d0f2744d8ead))))
(br 120
(k 7 11 0x1132624c853c555b0f01ed4e4fa559a0c752ab453d1349d4e9503faccb777b165b070a7778c71458993566a9e5e3bc89a9c27e89cbd36c7568b5166638b553c9c0fe4b5de9396a7b538ef4fb360e1324bd275aa6c6397669c4d6f0d)
(k 7 11 0x17e60bec13f314d821d36ef1339ecec7b8b377c9d138cc1c3ad7e1832724acd63827e42ad305af15038aed3e5f86697e7b27d8e3045f93f1b17e46d3ec76b91b4bc6093254a1d131665a94e56961245314c81f49943acc8994543a9cab60c9c4950e4f83d9c54e12aa763846e62a72364392725f3317598c6cf6c74cb35df0d))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [94] [106] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
