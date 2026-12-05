import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H2.R1.H4`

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

def rootR118 : Nat := 0x401000000000000000000000000000
def rootB118 : Nat := 0x2000000000000000000000000bfe820000000000000000000000000

lemma r_bits118 : ∀ x : Fin 218, Bit rootR118 x.val → x.val = 108 ∨ x.val = 118 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits118 : ∀ x : Fin 218, Bit rootB118 x.val → (108 < x.val ∧ x.val < 118) ∨ x.val = 217 ∨ x.val ∈ ([107, 119, 101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed118 : ClosedState 218 (rootR118, rootB118) :=
(br 125
(br 95
(br 92
(br 86
(br 69
(k 9 15 0x87a2b351564457a4d626fd21e7b91f4388c9fb1f232f79190f246f78584e61a2c4791c66b157f826b0f3dd4486b04b12468794342e2b4120dd4aba7e638878193b17a54c4c8bcc5ee0731273b1ab13888a34349327e62f70f788c0d1221c5060663c7c8893f0c651d8e6317262a096263bfe2a24a8ac5cc740c46c35835f11a1447f0a28d8b887d0487a2b191233da5efd12e8a8c30b5eabc3fd562f53b1571321a4d62affa382361ab12f4434bd97a4c3fd7a9f1194353b17b13979357f98d2e0de9320642d12ab27dee4ecff1bc63216bd119234e64a5157fa7d8e2353150446a17112c481a6a2361a549574be46511fe3fcce2a511ab85166a549c486c4416e6a86ac65e972228c85ec567e2a27111ab19a851869527b43ccc979ee8b94122f0b559453fd3e2c447cb197a1c9f0b597a4d2e1fe87cac9293b8885acee3289cfc2631942e5f0d2762333f47e167fb1c4c52a1c4935a89fc4452e870da28a992c5cf62870b4ec9dc3c5593f1f18eff2564ee4a98c5e2af10b12f4de266ff046b1ea6734f899c8d0e48c46c5c456629cc2c246c74cd3e26317589cc4bd2386891a5e2e87252456629cbfcc6254d50def73d4869aa5e90f450434c6b1b195e0f631d157a2729fa670d43c2c8a92943666ff218399ec399bc870ff959251473f8b8469cc98a667898e1a9f24a8a8631ce2e1648c9847a9318a98e1ab10ff5188c90b98c547fccc8ca62f131af68f07)
(k 8 13 0xea3fc3ac9d2a3c4f66088b9f4948578b89531a6a794b91f45c8bd3c1d62aff075989253068278c9d129f0ea216758a90b10b3cc1c4562221679789ed2a1f44f84a8cb0b319e49f90b3c9274fe4a0f2f1a89ed2ebd09743819471439253ca5c4fd0e9558843a341d51e3f89fc450e9567aec338e61ee47e4e49e6a89518795e8730e6cf07b9cd1222ef13da8d2aab0234718b99e9707193a8e7e0e6cf25d3a224751c439a34ae8b286c9d821c43891a73060d7cf18bc9dee0f63f8f149cde5892b40c95a072721c1c5d8751ed4633d2745c858319d90f073fcfc3c4ea398f12c4fe43c504ff0367a74938379547f2360e2262eaf24e4a47598a760df314487f67bdd2a27e7bc2c839ee8922e1c64e127456167d24e839d4939c67e42c717ba8c7e83acfe16127a2a2a7d2aa8aa6a752aabd7a93))
(br 93
(br 106
(k 8 13 0x60a349726c3fc873888398244485b066681a35360b198e2e8d5386084721ce3175587d58a2c49e1629b2749849ee2a898c5386351893d45374d7f89b438546669b6790712e8733e0618c25b633fc4bc9cc63988b30626a706f608634ba8e2e811354344dc444b8dab13c9173fc4d50da6a2f2713545e5a8c9c48386d93a6d02117a79ff1910795a2efd2821e4e2465021e563273e81b497b199e8111645ce633896c1d314fcda4a48745c43cd52e4a53126b1926315679c49190d45ec643d1525298c5ce2c146a7c8c88b2173f4b6624351907fc652e8391967a2f2d4085b42c8719e83a6e221b4368ff3f043984691fe6d8ca2c25d079589710e6d8bcb56295)
(k 9 15 0x26c8707fa351654936cf08dc18ea6788b236860ff49e2a7d1614462a7aa34c63452b2c717398ff28a7a8f5b1cb468c9e46262b5514f52864fd318bc543ac96069f10220606454458e67aa34754f8f52c5a2930cf458b124c2930733e4a20e8b8aa7cfa0db350db2d19e48ccf41cca45c98c1e2a8b468ab22a4bcb1c1d2712383a4f033ea7c246d183898cd55640c89b459e8d33bf422f3192840e2e9fc95562acb110b409274f9b44f88ba556249d1746bf442e1e2c49f2a4a988da1abe2f118a92e0e68d0e643a5426cea3fd273692d49ce649c8745e069f0af26d273fd0223475688a8c2c2c9634d216434aa4e0e11a971119fa564350397d5c99a274720689913153639294f55c46d8dfb1709b1ce864ad260e69f2a49b256939988781c1d9e8f086cbcff4b9273fe0e20e4b8ae7122b0b8b89697d1712f4ad17a58ff49c87074a84be4e42d2f839158b9f485a5e8b885c9e0e95688810be955587506319e4e19dfe7d0c7938637fa544b64e18e7d18e939e52a5f092a22633c9053ea5d3ea31033448b55927092c2d031724ed14983fe0e8bc2c1cd264950542c7140c9d3e42c93c0c42d031710b11785a8e2ad133cfa262a1852686651b48a9c6c2ab14323d568113703142559370d039c5d2711343e8e5162f6155b448691729f113a9270c70740cb085dd6349ce63793693172524a60e9cc362a1bc7326cff0df2782a7d1ac1))
(br 79
(br 81
(k 9 17 0x4443798e9ac8c3e8eb0b28e6389fc650b8390b7bcc44447ac665e31e0e1fa464fd989eb237b85713fb8a4c51656f78bddc17b774d65e4ce8e2c3470eb4b247038389d304969824ed2e2e47d1751d8e1831714398d1c7ea627ac8dee731398589aa322f6169723230616c78f88cc8c0eb31306563f41f4812547595ce646224971493ab064b0b7b87b0be6312a1a25ebf4bf231315e93f3ac2e0e544811fa5e93ad10ea4e96ac113f96a2af52168a8974e5ef311253a9394b5253e92598bc62f6311252c5ecd418cf31f4b92356d1f102455053e8ea10339454a93787ac2e3f3f83883d0c94a4a1e47d2f8949f52e44cfc859525ec8c4a92e44c7deec3099ca5050f2bd07d828951f57b1f4b81d6222f5fb236387ed8c96a2a3f5834b0751c4892b8932fcfc989159cc0c9693af18bd3c60820686c18a831a16549d4959c898c65170eb0703cc660ef1020e7545e5a45a06726a90b60c56961830d21a1aa679ac544e5529720a3c485cc57a86c1c8592954875276722167560b1e66ff07912538a7475478713c4d10e268a4cfa12d689e27d171319e4789d52a0ce7540896b444ebc46a9e4388f7107689e32d3ea4cbe0bd969f4951073565a18f1945ea222ed592a04f6204184f249502951fa8a8d1829aa45d51504f1929f52e4c5192832320a2549a9d67371119a093398b5512115a485504f96a0a71409d447d02b50754790544a758327)
(br 96
(k 8 12 0x28f1541d0f098ad62a81c5c8abfc5a8ea1d5ff0b3f48fa2e838974567e1cd4348d8e17c8398e739992f267470e22fc1d1731e6231d0f11594a0b337fa3440c81c9d120e7273a83dd2739c7d1aab0ff4e8973de16275fa40c5a93a970555a8ea4e9ce4e0be7f8ff83a2c388791c6969721a4cd0383a2e4ad2345dee939cd1a93055c9e061b443e5286a06795a90743c4150d39c9c82929416564ad2786bdc4164f0322a29e7382b1d1a9b)
(br 106
(k 8 11 0x435170cf9a90d45d3539c3c24e7e4544dca5113cc0c23586435114dbdc3c879318a7a4e67cfc33e565d21f3538841e569a9c51a43483c44a5a7f192528f8791c656fd2968fc9c36833b3d02284f206767c3ce33561a5c4667e879ee45488a2b31839fe263473dc87c64286628d86886cbc979ff331338ca2b3f0db0f9a86796331cfc7ac3c11a73a1bde2e4bc92a46f71ee928a1a4c5c88c1c91a0e8bbd6068b)
(k 9 17 0x1472071706d4ec9c26cda464a926d9ef70e61b536c7116638a7c0cf76787892f3f22a9f9e2c70e649c3c0fa3aa2d0e0fa8753d2e2249529e7563cccf7111ee26753638338f3538185b1cd2613b036188cd4c8590f40ea69b11f28f154e4c6ff07d318e68192d163450348ca29ea6305ecfcc611a6381a1c2293a454f5469cc41672a58bd415290bd8a98e66ff22a0bdb1c54f750cc6272f791895bdc46b1ce62d48d8192c3dcc639899a2d7a2f422cc639a358e2d4f549488a4a1168d2d47994d4c92c8e069b04b11a733fd161cc8ac9cff4ba4c94a0a1a30549473939253d61e20a7ab4492af5ee16a7aca45ac442a5423cc9606c3389251ff150a97fc1485952b521a54961689d485952bd0a942d4343943464968c70bb1cfc2d493a5885a1c54bfe66971530f2320eaff858968f34b0f148e3e3c6176305519cea3cccd36c7091b1c9396c9cf707222438fa7b883a4d3a2248aa0e8d6394f49d2f41d1524a82b0d2e52467d5469274aa92e47d17678d183955525078aa345548a2aaf47b93f3de864fd039785ec9485a8f1583cc5163dc67883c0d869d11ac70e6456c64d4cf5153a33c891b57a8b478871148d15240d12bd20a22278914fa2257a48c509a30744488c551a44535494114fa33d1b1598a2c9388d6790336aac3451a0db2713578c0d3a1e48d097896cf818e67d19f354bb0cce25a458daa918e45a2427f1511127ef122d15167d08963a54f6fd))))
(br 135
(k 9 16 0xbd15e4552a1c49b2c57a9308b3a8755e92a22f5307b0b36aac3692a162975eb0c499865aa4a12ac34b88baac8ba4d0b0cec38a8af18e2be2e2f42569aaba99cc2c292cfd5226d7a217156898f3313b25d7a254f111a3fabe2e9317a25da254b0cf7111164bcf628468aa48a9ea712a6958e29b678b53d45d24e7ac0c38a2c2c962978589370d3da5493af52612a25d7a275a319058a5d2a25da28d21a5ea069b1ea9297a689c47a89726c87929254b458ccf2934453a3f3f3daa5870710e0b14aaf4f626c899ed9e08736aa444af433e6a22c88aa62a8d1132341ec8aa6d4cce95558839173da54398953d89d38af5264952908d6790f3510e26a874e91aa913a8a8cf2766ad11520ca8723d3abd20e2f52e0cf9fa5cf65453914329444b29561bf497a4a3f9fa469362068f22c1fa678186722e2a8d5588d0f5a4c5c46c345788b1fcaf3a91a2348b9fd0b5aa0526c1060a3556206972a2266972a30781a4d020cf41cfe932c439aad2a1268992919e50cd51a14e8111aa12c6330d1193d4e71707f9d88741d266791755c0d16d5)
(br 149
(k 9 15 0x12ecf10b30d2e63c54454f119e85ccd2e2f58e7b11546915588bd4d89761868ada93c142c4fb154985e99e9b12a5a8cf15f9dc0d273fa4c274b581b0d1e1fe24e7e8b0952d6a21ff3385a5c25562c70bd498ff1cd87273dc1c23c8b5889518ebd3d8973dc6897b071ef17115839ef3112e7bd3c8bc9d2620e47c0c3daa2254bd3c88f4ea5d86fd0fe4d89d10b40ad52655b047b89326cab8184a88d126fd509370729c8ba1a85bdd16d519e5488b33cc34d88b1a27f498c70c74dc1cf60ff2709b67bdcc718f110818d139a4cc34e90331d3707479033dc4da2daa40c68a4c40e4e7baad8212b0b29693c5c2c30b4090b127859fd2b07123a08810c278a5616f7054bde8227260c9c60bde16ab18e93a7e988f791a2a247411524da4e7b0932f8af0b83af43dc858c131c5d0211798a9b271ef0b26d2ad524e40cbd2164da54a983b0d46751337f93f24eff3d8a91fa9b136a31334d831a4e96c1d46ff0969fb234d9073f52f519ed7a1fe631412a4ea2a505349aa22b0746c0d9e4cc60c9c7e9aa60bdc408fd26291a2b63115938ab4d4aa8c3068228a98a4efd0fd2ab318fb051a1ee8b24667a55ab035586ac6451e0ea91525ebf42a60e112a99fa8c7e9aa494d5868fd3562a125415525ea9e0f27026e227121a4c4cf88a765e3564e0ea8f25ca30f2468ea9b83c0d8667)
(k 9 15 0x3dc23dee0db0b4458e9b0c1938c17baac1e2f7678f1558ab266cf2664cd527b888a93dc3fd0b3893f1c55223cf74daf60e1158baad82454f7434679ee8aa6daa8b0609ef0b4094142d2a3c50b50485c455226c91a2a8122c1fd2a5248a95d03176a8f727e839ee8120ea9618378bf2312a4d9eca0a23150f6858a4a630b455fe1533f6190d3dd37075ea8c10e7faa51640c8c9ea8ab45264d8c73449526ca91172a5162a55e63c44f63dc7ba6c207070f711b0383b453a2051722ed157a4c24e83a7606c315e3dd16ab4791708157a0649d172bda29311749da2ab60860c0c7b8f78ba2c45a069b6a89a9566ac5c45cf7859566ac347ba2a42cc3839272ac2529195deec38188a8b1c55570b1824669a4548ab0616d58ba0430e0e216ab216d58b9ee4bc839ee8bc2cd51eec33f881b0d369508ac5cf78588927f073dd86a931d460871ee669b04ccc6817fa8d0309d9988d688f708d68a6b335483f63e8d81b3c3a9024d50333c57127519ecd54a860c343fd1f99a4ed11116a91f49dfa22a7160c0d1aab1564d52e519273dc28e43a5e0e7e87d1d5473f54883c9cf713aa36889b29c46a5ca31fa48da29d08d7e8752360ea981b0ccf39))))))
(br 122
(br 86
(br 146
(k 8 13 0x19f0309f33e82610c740d921930310ec7a89c481a7e40cc7a893f0873fc0e8210f3f45e32b111625c39b3e061cc45e526aa5ccf4f9035044c561479aa610ab4290f544734eac42bceea159897166ab45c5887b38a1caf63cd450aa410f1f9a8a154885a3c8baac38b1e2a31c45e62a0b54ab93be443e5e166871ee939d89f0ea8c87f24cbba989927e8a8f146499669d2324fb1e2e226d3119599a69d0b32889d8c9cd9e276f70a2508f3170f9afc9c49df259a1d5721)
(br 137
(k 7 12 0x2c4ab081a4ef99a9358c85162f0319ef71f32794b5493a2a8c8f99a886c9d1522e126f781b3c81a4ef9948939ee9307f28cbb24df223cf71710e938f93062eab0bb8b846a4c7b7bb3e43430e65460693a1a2a43566a19f3587ace321f3271517c8d367c0e532f)
(k 9 17 0x49c60c54819a630ca427c4bb1d631912f45d3e2328b13ed37f821e869f638851e49904cc3d17a1a35572121e0e64b8f7314a64e8a9314a494c551622e48d174e957311aaa187383ca6064c493a724bc649cc5498c1c10f338c83da5c9f13e7321e635d6384b99f0310f7f89711743dee733d99e9f1165192ec79a899a5cc924645cf683ca5155488b0ff4c93e33c9f8c81cd9e9f0f7398877fa2c55b1d1b390733d8679cda67fcbc1ee60a7c4fb3ce633d3a117175588aaac9f63d0e425852743c8b8235475f26431d4649c1e4f310870e64f81ca431c94db686117a193e062ae1e7fc8412e45946ff11ac79c92108bb0ca687157c9c450d07949274ccc710f3f18e9733e324544b89359c6469a32cfa0834ad4458553fb2421927454f634d9e7913241d264b9195991934c99a067b9a67367984639f20aecccf6c78c8c78387b3de2e18f078190313f64b1e2a7198833da6690b2c9cd334ad41767b9a6cf34c643482acce45a1c733883dce6cf30a343d9f2599a61c4614987b2ccd34c87321a4bb4d9f2f10f558870e23caadf24a50d31c99aacf634cbb087977534a62e235ee7321d9f43908a1c85511160e63dd0d072acc49a88198e7ba142a9ee7f22e62c924e8194390845d0e2b4107308799a2cf625f334b887cbd671958a54698ab21b4d938679a4909044664218e45c850d3e662511a634b0487863a343da7c81946f98f8ab3fc4f956c78c9c672051c9e631709f9c52a9ac644c92758c35aa19f210a393c5c499a70f09722caf30526518c169c344ca1a3e4cf39c0e5e4a445ea225f0331c1ac7d318e2f993cc60ea7)))
(br 106
(br 135
(k 8 12 0x950e29d26425c738fa4e4ea842853934e5e0a760ce450d464f0d14e42c89cd5662ce2e274c114e25d073892ab163830cd353a04a89c4274bec112e6994f2cc45d0c30a4ed32f8d325d8650c2bb4ce6a17ccb45053a14258a830345d02067a84b181a2f5109330c8733cfe69d052a2829d0aa4eac40cf2ccca971e99a2cccf4ea866b250d324d4e25486827e6a853367ea111642ac4f60bb438f64fccc86a4c4fb0d2e2748ba1aa167892a268110a494fab1266ada4a21c42cd626a110e25f334087f4bc5065f7525f335082ee2f5710f2f58a556719)
(k 9 14 0x69be47ba1a3058eab0fe27e95286328590b69913434a4a624b98f0b13a50c64d399acc408c73e42ce161719f99eb38ca053a16686cc442d662cd0d9899d320a3938ab639670b08555c358339033c9750ca4e24e52a284d34e64a31cf740c63927278388184d9a65f99a8523182589291a6951a6a750c9e1a31c2f871234e6f70a19a8a11433546c0c8183dac4c13989930547278b850b4cc70a169a5c6990e1632f33d2e63ccc34ce240897508c725d63278ca7c45ce242d071561865b179891740cf91277c831c9cb3859278693f24685cb62f314c827e4f0d246819318b8196172d7c836c9e1a99608ff24b071518bc0c4b98e17d074f881a148ca833f4ac9c42c91c1c0feb3438e7174acb562bb10b1424bd3f4ac6485c1d661426099c7f9768741e1a42c27e7f196385d93151c5c509624093e3c8bb262a39fc341c57651853aeca34689fa8d42f914e1e556205462ad62c718e7c84cd244c87d53cc436ce61ac1938559461cc29cda2f84fd0ce68b0852fa8e631703fa8652276c12ac1ee6260a8e4f0d7b850c7c305399395741c60c9e470d0ab388b3059a54ff0750ca441ea24d53228c9f9fc8b508b30794daa30758849c9c3e9029b60c9606c9))
(br 96
(k 9 16 0xa7093c34f667845a6cd37f85196af9344a3a0e7bace16992827ca16085bdd6647c28c958e9b42aac0c6973dcd359863c9d560b3246f983a169d33c0cb2717c2fbfdf242d5e20e7bc2d669924e3dcc785aae72750638596640cb318d3654c93c3493c5c1366996749968b392c2c1a24599ca74d896be52169bfd3207b50d0c4e88153b4c8693a40a6d9e44ca71c4142718ba3c859537ca2e45e4a4ed174be429d03894f2d7ca42ff09b34e5e524a74eca4cbca4c5e4f0d4987ca4e85a649c8811fe4e205369d1ee8187b3dd8e4ed274ce1a8555c3c22f0d1a283bfc3e5077f883be4e6752152649c8f215562cc4d9a6d11a45988b86896d25a30b242928ab3fe5af94c84c52d486a7172168bc34ff1563fe422165f86a1562bb1039388126249515a4ace1624af95090324f171f245d034098f250b34c93612f49d37498984d85549c9d4f0d3e8ab09b55c0c41d173de1641d36b300ff27a4aad36c742b2422d3a45d0a2748baac8bb1cbe41d1708198f1742c54e60858ab1d0f7f85f264b50b29d24a348be850815a82ca4d3a2ac68a1abb4295410abb28dfe639561268510545d469d3488ba0a9d22a85399c64e176428f6a79314e64e7f9c45598e40859a048b4e8bb24cb34297e1623e25e9d909c49392797a9c49d3b2528ea994793927979cc859337f89d20a2169aff9384e90f4350b279797da61a645bfc83a4e7313238a3c93a424e448e0731484e224e9796431e8e83a4297a462ac55a664e4d1078a9c69228f274bd231c54e103030e34915382a5f2192a15369f)
(br 131
(br 100
(k 8 12 0x1392731504cabe720854dc0ea325057c56923dd2a254f90afa8933216c2a992a3c7cbfc6189b0f661aa5664fe2e204518811b4fe17c409c50aa10bb28ce22a32f54cfe4da54a194e21c9b5d9468d0de438734f9512a29fa0586a981ca422a98a64b1a49271318a89da8e728d538a307f2a652a1292b116224e85a657615547314ac344d91e23cde137394944da52ff3d838a153e24a8f13e8558818c7338a7c4a4e29b1294090b22b3b4a51738a8d1a1312626f51c2c4d8989bd46ff13651a7c49dfe27305859ed2ac7)
(k 9 15 0xa72741c459a06810e2d14e8439c43e8d60c7611054e38a0446b4552c30ff548a925e858f97fa8cb340851be5032ce623fc85a8cb368a641c4f76183f936a1186951369959961116d103dca5257bb0d52204d11a299186599322886192aa3408c331c49986f9389a29d105409a227e7ba067107125652d161aa672752a686892cbd0d43892d442849d92c0cf924f0d49892a750d678276714ecb4819532561c3c26c4da35420234c234cc52ab509b929030e67fbe4e2a149836c0cf91fea907fa54d2287174684dd0c7fc9df23fd0d85cc42350b8ba062350b8692742cff2bc9b7ca844b62e85a1a24ef910e8d949337fb453242c92a5b17216c70874c52785a2e526470d246099a4c3666ff58aec9185adb47b949fe1a32931cff8a82853f94a83032468fce49fc545d88b11ebb2c8714298f431a2508c7879038bd451a48c4ea2b3f03a9330d7f90d2ecb343ccc68a4af7031ccd6227546c785899115a1a4616250c3666bb2a686c3cf7123af892a841c51622e52b5a9c0cc74d8990e67f9f4455a24090a1f49b4cd241ee520ea7b9c915143294289d204ff4c97c3e9394a50a4ca9c45c7323c61a748bb1c63bfe5a4e48b917639437fcb62a454c7146439873f16a50a47332a29f8a18ac0c39986f7949c445e5a275624b463c16a22a69fd85455443a9cc8f50c9552126414b526546811cc51a741f2a31a27c9cc5054628da29d91ca4589a2184812c692184812c4a14a8b12854f0d13a2a4b2905a0a7546c713a274509761a1494e541b1885a8aeda221d2916a5493b390ea43963949c45096b4d146997cbfe4e9f))
(br 81
(k 9 13 0x14347df2ff31c6190331c63be4e240a74274be579fe42c7b3e64e4b9ee9910225dfe3e5561fe9727e91bdd86a908d5485f24e7fbe4811fe7ca744a8d146aa5562670d136939293dc8c1ecf993aac3464e345ef0b1159091f06393c2ca77cbfd32672061c4992d52e13a712664e47cff21a30da64a63e7fa5c8f9337fb1c4cd3f859411ee46f70e25a8b51d4994b8469c485a3e957c83e52338a7442aa44b5564e9fe992fc9e72204852c61ef2945ce647917639f44bc9ac9e168b8a0bdd17919170e3277c88159a764a9f055c8c1961a2a58f0b9389f31c99a4695121919f2a97f845450be557271522ad424cc5e4abb21a204a1255664c5292630d8190d21a7fa54a910a9f27e13331869ec7f8a186be64e20531116998819faa2a908b8e3315464e4bd3f45e524ed1724f0b63a5481a7e3e64e1ccaf8ba864a166814342467ca2a713a88a9c50aa9063934f940885a2ac728a8fa2af938a34869fe6384c51585b1c8a9f2ff3890d31cf721b3f21a7fbe442deeb340a5672c9)
(k 9 16 0x2ac5599cbb0cf9c8c38793e9d1f21ed153e53ea91f254c8aaac1b606c3878ab33d76484810f667a545d8f9699d451dee49da661867bdd366d4fa8449a166190e5584598e7b1ee4eacd3e2550521cab0b33e8af3e44a8fab3a9c5d76b10f95085899f1722af915322d62b307b5891520566c74a82669fac4fa4aaccf945552c9048d528b99a062670d40d0b5985ac850b6984bacc68b4c3fd1625da640c97242d3599214c4d157ce4ea0be10d9ca1c7fa5e668b11653c0c26327858b541642d34f89cbfd610b33e5622cc34e7e59aa6c21666993f490b369ce5a32d2929cc344996633da63e4cfa18932cccf86c861e1673f0be898e28b27e91966af08b81a84436073164891c1459c2c3de164c4598d37ca868e750af26ec233e422cd4742d1712685a2f53478b10b38b99f214e8a12c48bc85570f0ab5486720642952f722e8b13a97b188b43a4e2847940c8b26a4164281bdd36127908e29d69a7c8b89f42ccf15249d3f1747857c5c5893e1d5f32755aec15e26c7f22e06810f659aa6c242c8595e93c5c26d3e9791749d570398b264a99))))))
(br 102
(br 100
(k 9 14 0x48449d0f2162ae1ef16a893c1e2a1159c8ff4bd334990a54166ab8983dd1755ace92117a4acdaa3f60a06d1166555bf43f8b33382e8cb1745b562a1370520a9990a844aa06071638c74ac2c7c88d8ac5c284a2994959089578cbd4655478a5412b0b63c560e22e950674a8894ec9c50c55ab31061aa4e22ac8b956c722aff4a84aa74ff978a90e2bd21e7ba544aa74ff0892142f4f695234e2c7838a91c44162ea10a0a0a6d21542ab0e2c77e828e7e9986787acc22d235393ac7019d5631c97ace675138839c3d42956ac6431c8127453831d3247abd36bd0c70f68f3088f40aa4fa26a8b146811236a8f6263239a8a340b1c45a7e2151598842aac4090aa3a8af44591e1ccab27ec723c42d8f07a8aa4e20f18b8a329e428b061c0d1751a043d94e1030b1ed46c72cc639663f44795331cf69b57af51208598d12a341ccf12740903544e2ab08b1ec8799d5623ea3c550f0e71747a0f530989c5562ad233d898a46ab2cc544e2408bb90a8e16c7166206939c6a298b549799e2cc93aae262accf87893cbd3b8384ca9cab2cca314655966d58bbc52a2bc90a066724249e064790383a744cd0f1573f548c31532f42e4241e07612167e92b2a2a0cfd522771324f0b90893b0c90952265032f8187f2a45195f0b8bd144a8af19d02156b32a5fa33c33d534745d1e2a28183d4c22e2e43d6650d3549c1fd563193f4386393d041fe0f5181b554325)
(br 93
(k 9 14 0x10e4692659b541f3170fd3c62eb3479170f98bbfd46040c1cfd78acd9e10b234818a9177ca8c63c446790f45c78c2c8a99e8d38bf5561317c98485a2e7ca040c71738888a2e7143a9c067a7c65312059e49883a1e85c9492a5a98c5c444c234a831943acc9292333e3244d1721c93a7f0b988f1444919f30b3c842e4e8bcc488c8c4c64ef921ea384592c738bb3ce2ab6aa5412e82cbcff45d4622dfa25a8aa4a3fd1b07678a342c3464e48e2efd55a84789516a9164096326c8724e51c2c2acda4c646d5638811236aa1611a18dab1742e62c73e92d4bd2514944d258ba2c4d9fa4682d5e26d24a8197c0d420a13c5fa11738d44f17c87c96c8720e7c99e639c622446433d19e1179688bcb4e3517c8a9a862a4be43490a715e89c5c4db3ea642d8e6a90733de32507ca17272a7175590742c8592f9ac5de224f0b41c4d5e296c5daa2ad0b63cc52a3e43acbc97d4c8ba3c4bd0785898a5a9aa562ef106f8b85f25616c718e12caf44e2e3f64eab20a83bfda299)
(br 135
(k 9 14 0x3c5073f4d50fda0855b5455bf5e29087ede44d9661cd569d9c44399e4ec59d4d56671862a49995f43559662241c5588ba4ccf0e69caade2fda4a5490823d8715839aa078c5d263c58628e8b867a9c5557497ea8413ab3678b30479c5665ed4cf16185598f41059c549555a8419e49957534bd2af17e8b522e638931ecaba9830d567b0ceb3a7a562230ca10e6ab07b4ab1c26a714e96d0679a9c49ac4d421123f9ec8713a4b8e64b1d43d9634d50e674aacdab19063c5532275662545092a78bf4a4942548714e9534ac1d861524cc54a1a167c8673da549ca6a4e52a5987523c9aa82a1272a4aaa9913539a72958abf556d11e2136c38384abc4c73d8a12cc4ab0c0814b95ec3a9af4ab479533c4c713a78a4c4aaad321021cd2aa112aab14241d3ab36a86391e23d56a905eb0d1e6aa74206a67898e49854bdc6a9fcc755a643d8ab30d1e40d322cc3fa05aaa11e8b31ed0b1356a9424eb3c10ea15989d54840d4d7ac309d18e859aa9938867c0c85aa6a3acd4244d39040acc7b33ea64d4a090288d4e8e734aaaccf25)
(br 149
(k 9 14 0x1327e936598c7354f151a241f2992f5354547c97b55518f13556a71152448b311713a7715d46bd2a4e31913a54871099639ec45a3d56d115618eb38387b873638c788aacf61fa8cacd1e1ee1ed8e44516ab4c87b88b1ec7363cc5192164c5fa25e32b36a8fd4552120ef111f558ab12d5553217d570b63917445aa4e4aaa64fd355e3311567f9e2185ab1951a544d9313d88a89d3c6628b6784164e8aa5d036189b25c5b4e29d2a4a70f1679860f6c755a56221197b9ec4aacc23e0623c50bc52ec37e846516a7055a2c55b1e329d1113d83da2c42cf6c759896c6422c738c9037cbc48187b63c4556950fd0e633d1745c569222e8b9888b8ca85aa5913a789aa18d362f56613a78898a55ab2717a928c74a95d4624aa90c791a9cb3102216f14aa8c216a3788a7216a363a64838fd7b925098c9d4659a5616d53d890a323e47cb5431c1e4ea37f93f18c234d55088f54c0c889aa284952a60641deeb3679112a488a748d354506063dd6640daaa122a11b1f11b277ea22d113f49e1613998c2c28e7e93c65aa10398c7cb196685bdc51a07277e93f0b39fb1d0388a5458d3b9f91942dee28d034564f25558789ab193f50b1153c60e08183d867ea31a283850bc5fa6a841e8abd92c9c8891149478a9e5e938a128c9b11aa783c0d8667)
(k 9 14 0x83cb4a0c5441cd54e93218e992f5462f4839aaf91aab326a45d0b44df2a3448d50c77e8f727e99b1e22ab1564458e3e513445176a90b45de2a34acc46a956518d5107266d538a7566274ab0852aa9d38a8d7a41cfd445523c5070f755bf4559e31112d5193f27f2d59b552b1908abfd16619330c34ec1d6631d3324e4c5271cc4ac8d8efd55b44216a36396618e5f4489098e235557ca8caaaccb5388710679869d38acc0fe45946ab38aa63222e8aa052107ca8e2ef11f231cf985857946ab15685b1e2a45dab311fe30d6622d5611145aacf60973dce2b347854aac90bfcf1518b36ac652a0af83b0c638459173daa5faab07b24d5e2bc8b1f29191a18c53a1b1d5699688638fd18e5f29d120c32ad46f91565aacc8a956c738cc4071619aa9d5998e485110ff619c5531924241d020719192185b1d3242c9fb3cab10738b0d5325246217236391642cf1242ff51827ec785a8c31e16b36a8d5232f13dc6a9eeb367890863a7f3185a644451a7c87eb1c63a4ea3859c48155a54a1a4622b2309fa558f0b5190728c7faa5861469548cff14648ca34ac7c859472755b44cf39)))))
(br 97
(br 100
(k 8 13 0x215627f1f29d12a59c3caf21a7c9524f88cacc86a4a9d0874a64aa98784a50ab3435ee1e239c9498840a6c949e24d93ea992a16063e4b32a55f07041de27d548b32a632094a4a9d549f4292b37b8b3578852749299e074550bf45990f2528ac0c4fbdd421ee43d66953f887a7c87be44a44dc9543034eb5441d1a10aa9389312064864e49de3251dc2a90d355254e84bd4f0d24f25a2a04464be469aa49e4a9f4490708993b5444a7481a1a4fd0d113036a90a7722a455aa3e50d13f274af93c968a8110a46aa54255d3f252869fea74544a5319f894cbd4f0314121a92c8492cc51221a4ec94d57c83c93a411293567e3c93b311567fa1a55a4c9c90a5286a622630d6abdc3fd29435025090d2530398c1d2aa3)
(br 79
(k 9 14 0x10f13b270719392750b4c818b5698f140ca3b4c2569f0f10ba2a62f742c444c64a3c43a94924ebd8c931929c53a0cef112e3c519679c552232a4a628525c49c4ba4e7bcc4e29d4a8939561f48578aa4214be514e29d255a2167451ee3dc6d69cc43a82b9f42b9d652214929d5e29750bf413178c2c8d142fd4292925282a74f1388a92d49d0b5274344f97fc7ce22f4318b6a12750a97938a69c4a7434b1ca48f9524a4f11a250c350b598783c9e28509b19e6742a844a93138ad4204971cce222aa14343990233d0b2533aa444a1a49ca92264a49d2a24f251557e92993cc4e29d8189d183509051d5525144a8eb314e9315a89d3c57a710d128652928a4c8d1f14325a292940c928b394cfc4a67e4a68f0d12ad19890d93a15ef070448e3279293f2db0f34d278c888b4c939a67b9c66243d1924a3ec5441d278186787935435ee0c6891474c62a4be1acf69a144fd1f4be6a2d71f93883c9c9fc64e2255fa4ad2747c8ca1b2f69a5d424c4938f74d845692cf1ee9797da6a10d327e9ac3d278c9c56ad51f241cf71e4be5e87897c4bd393f52f491294092778c95521d4bd1ee2f60e1e298ad52f1920e49df21d48554894a8b075ec94e2107399568d2143dcbe41ce2bd1f2214be9d6894712991bdc52dfe42c889a315a38d52174993be41fb1f434ff356921fe694c4ae97038cfe623dd1f938612061a7fc1d2a1278290724a98bdd2731a743c6b61d50520b074e6923c4ab92aa512a3)
(br 135
(k 9 14 0x284b312e2b2a13aa545593a34d5e2bc9758af42d63210b6d68857db4a9c652a0bd8c9c4216dad11293d9214a495c64b295a78950af5ec944292ad1acc4414e7395894b4494c3486a56a22a6bd27e25ea6d112a42c341d4673e8754aace3215e26d0abd21a0754b8e6958ca748c9514a8e2b50fa6892a252b53889542aa6da0a1274a992bc47c838a5606215a32925e2d4af12a9da689d0a79dd450b0d9382be4e1e2854daf4929e22348586ac44a8b3254d113646c350aa11a25092a3890a2552522a92a161a1431513f50a15e2a9acc1c2c5662c442c657a13a78c944953a13b25789f55213f428873c5293eaa44a50e4a4fab3509255245e8ea678509d458af51f530aaacaac888a9388871d47b11a3a9f543294a895127b6a7425d524e5354e8754d542f10874b6b293aada2fd01026778a0f6d598b392838a5d6a43467a54f90ceb35644fc9d4087ea5c3f52e754a8859fa97599f542d5)
(br 149
(k 9 14 0x13ad514e435054ec1c7f1315392726221542a77e886c9daa2d449894a15361c49547a744a9424e9527383c0c988bd2c49d2b9e23c478d447922282868d1418d0b319791e9d7e8a921a98c2c98bf418d0a16b31514e3031ff2783a5c29c8aa85fa4c43ba844ea9daad312e4e893b4c42c4d9a70da2a5d4234c549a250854b444be92a1a28950e29d2064aa8662971315593a2a5e3277e89d10d93c0c868429dd42d30e2224715a9251fa9524af123212a8f4be174950a5daa2f495292388789c5255e889548d31a749495424b498cfcd34a9dc4a8a11c486a55f2448b5284f10863fcf6285f227e5a95513493bc9c495425e9314a8bd1fea92069291912b0b6a8952a5faa1a488aa3349127a29532578a5d4611e9d13a274a939c0c13143542958587b548a1282ff93897c7c5781a5c495420e29d0e2a1408929c57a1f4949fb4543440873509e325548ff2a30d2528686f17c4f15d3b314aa8e0e7512e345461a2a383850be4b32f483a22d127e3564f19127858d1888d34fd278c8d183db4e220b2140c5489d68ce42a43462a34616a193bf45a92734c1f64f0b2cd0350b544b83f62aa12a6060b54550550aa4bd22ad151c1e9225cab0e2a31460891c537078186d204bd93a7449d3a26d0a1e29b129a399e973e8f112f070f13aa8d12a92069f83e9473f34e8e3f4a31367ec0e0e0de4d9d485274869aa3e47bb6904435367d93a864a1276abe47e892a060f0314641cd51ab0d9390d698fd81a844951541546454409e3250692064a71839fa4650d4551112740e1b073f51a3f53a1298399f0334d0aa91fa93821537073f6061f48151af54e67)
(k 9 13 0x10b4352e69a844a869889cc52ea16884e93f78a5c8c9a2f754bf449c93a4ad350849deea18691559b54464fd508715a87b24a715482cd0a54a6c2a30d94a32284acaa64a2ccd198a5def071e241cab9f91510738847cfcfb1922a9a9079fcc4204fa98a6a54438d85319fc957a226a12542aa9596a630720e8a94113f1ddaaa2a864e78c95f24fcf10a19289d2633f1de9278c9c0c654ca60e204f12864af786a8c5790d08f1964ab30a33ea044794628d02950a30f192c1df21024ac1e0625e973dc2927ccc52f07599c449ce22be0ed14e84c692890a3938a341cbf0d206715a8a2b441fe97388af25da3070e27b834d13451027da48892547183a8d5221a42c4490238c1e4af905f102a7868891c46d08920e7193a064b0315e41e060e3073f5eeb30a32f891d14ab05132a8ce2d10b344851d032727e5f868e2b5083a16221ff3d147490aa42a9c909032544840cfc4550228e42a70a340c94fa1274e93f49d567fc647e834a7429ec242a060f253888508d2a8a2bf4ea21d0a5f04bc1cea7168aa4cf39)))))
(br 127
(br 106
(k 9 14 0xa11498385dc2cc71a71798a5422c26b4d3150899a1d5a34c0f6a18fa9f69d242eda7318b84f94328d92632ec14338cc51669ab58f1512e878d3438878a393d349898c519762eccf8784989898d474d93a565615a588691f4da4d54378c3c25d6a5895a49cf12632d4aaec262950d23ea064e4c5e2a30d65d99e28c97408974c53e2ec5dcc4cf4ab4e2e08b318734aa9ca309b3193151a741c498a54e691897246955d81ed0e9f69ac444845516518c6a73e90e1167114f0f9a86921d2aad63c644a86985191739c9cd3a4cb407d93b4d3e182a322d931543d421c52726b155691322ed30bb698952ee172d0974986313a9525a2a93b17518955d9a72798be42c4a19a823546c72ec50cbe50d4e2ee268b0be89b4e62304b1285312632b09f609621a69f5093526c60962bb32647492462ec91a2cd398a5445850d5743a2e631399829d6a8128450982286a28d0c60aaa7398a749c644bd3350a2619ea12c52ad38787ca8c28caa0fa635096363131102555196a0874aaed6219d43510599c8bb1926398826c8d0c71dd125551b249f0c64faee9231c9f324348671b4fa6314d9c844b2662326925553b0427d825893324c9f5084fac4a1a4856977314ab4e4f0d)
(br 131
(k 9 15 0x1f295b24a68e2429829f042af6569712a7c8a73e4bd64abc9590d3a97a214710893890abd3053e0a791c9c988c1a1c543892b3364b1c2529dc55528c8992731910b14e38d2e6315a98569154fb1e8612ac7918aaa5627d23a49a3054a42b58e27e9202f8e27d4faa41f53f0b68c545483997f438aa3ea7c9a246858c69f2f85a95b3128456ac52b0d99a2c608ea56886b053e22a7122a2561b0b4585095a6313e6895a8d0ea22b4b4f95a714b8216612168cbc52aad57a4c638b57c86506393c14b513146c561a3e4998a69ee4e5565b2b4a87d26678a4e955e8bd04caaaf92f6628c9c4389822054231c7ca8450c35325ed248b9f212738a76563c44b69b315e8a4aab2d45532953a8f90c2788e29512a389e2bd5687c90d21a65638815ed5485050c364f051525e846abc4c51ac163c541c4a94648227662104a893b314d886a328aa0493a2b312a84ae4f313c4d295648274b1a16a93ed2417a7d989294555a25b17296a1b1e327108f92631c645547998c2e9642ca8c366621a47df2691f4869f25593a553ea325a11a639589f13e6393863c2c2850a4692b0cf274a8953e50d4c98c17cfa52ca5ac7274aa7d4622f4b4ac12b0d7c9a23e4d13053e12b0d95c9d2615287182265a2515f2632c6255f2095526a2856890d60a7c4c93e2a4ad262993183890a4aa7ce6c7131525420e24cd25314acb64612342d2a56b1c2a6520f22a9829f0c6a905493258a1c7da4c2e2ad1031a7c9b42d325a95221d622a4b1182589944da16a1142609622a29f2c55221c6098c6097e167da48b114258d444f9624696553617314ac3666bb)
(br 96
(k 9 13 0x14510b21e657ccb45d90b4293f2111a34c9b235f226c39d0d3e21ef93ec54389a62d52b14ec911a24cb13eaee4224f2145d3e1564f90b648fb2113e42c1c5475750d923ec558f311291a693cc62e053cc4b31563913146c718f0b0d225e99a7ce289b4c8a96a4556222e9f3494e89cc64211346a4e578933ec55f2ad0bb44c9393669c3e525949c8d34f827cab39a3455c4d77459092710a49e565dc860a34caf0994d809a99b6a6d3e8504d9a69924d427d8ab449da5224c31d1aa3176d39089325ed38789712e630ab33a2c7708da3a7c5593ec7998a310a410ab3b98e2d4854fccc559764987d51a664e146c927cbb02ad1a551f64e2ac93b2448d2745d1abba299428d924f8735d9572ee6255c5190f55976652a90f2ecfb1511a858ab1f61e28455a6d3e34d271474fa6c7d5da16922ae42d2e8b192771925dc844853126eaf1525e94c3e2650d311a47d10a44976518af28d26551924f8855d98e247438a93b4a52b16a42cbd43878a30a3318c96393f4393a6d4f0d)
(br 86
(k 9 15 0x318ee19c8745cc6270d2330f2324c4a7869f327232256627cbc439855638951c48d26a791547d5183193e3ea8ec6104f12264a8e286ccc4a8e2c7123538bd3e4e27d18e4a5f28745878a548b9c47d6991315246a9c78a629557c5426a5ec3c5ebc6320ea53cc61a25c42e1a28e334d0af4597619215cd257a54a751cc427cbd51933458995d89557c8c9385ad6c264ce9544834a552ed3909212422bc318ae579ce6b0f1315ac9df32f0f95d98e5788abe48cc851631c4f95e34c85a611a98c5426359469623e885ccd0f210974548ab4e2e46439c566a22e8b28c45a5c5aa2ad390a7caea6a10a32a2c9d34e4208d466428b242d38ab1c909199199e1ec9f8aaa421e8baa88b274ca554aa2342c517558abe4e231c5d9476327443e865192126b152091978a2c0f6552351663952af5380ae8d2a883213c4154d38a8557cac4554e2116f9434821212c62a7ca2c7caecaa870f9266423e5e2af0bb192919f2a319ed390923589a43c632859271e258c644b98f0b4e8bb21a49df28ba4d5e0d3214341a4c62c5771769cc52b39)
(k 9 14 0x1f26710d87a5caf21a3255e4342bda2751056889786a7c86b26664345a8f19aa24434d2970d2a18974990d4d626f987a2c24e9386a260c70d21e86a26d14b8a4a54d11054aa6268c84516430d91821d2a9348c4353587c4df2bb10f5e9a2254d113f319082543ed253f2744c4d5a20c25499c3095218d76874ac3df2d31f253498c9e1a3e493cc57a9589515243433a55f2995d8484f12f9f425c5ec9e32710f9a394b4cc90b4d2e4d5212630d21af993a553e2470d3c43b882d5d2a53c84434f93b87ca553f276492122e4558e14e42d8e4fa74b5908388ea32a74b57ccc48a83ec8c894e84853534a7d6a0fb234555319132648993e846c549d08d8a89d2348998b26922ec46b254f0d22a7ca6248d31454869515355798aaaf91f2ab339153e57611f3499c7c9547cb4c9188998898bc5f29d4f9192327b232908d323242458b1c84ab15082348aaf91368ca16a893b3164a5672a3)))))
(br 87
(br 86
(k 9 14 0x31cb308f1dd669907ba3d6651af463863cc492d1646898f122d7669883c2d6611a45a8c459123facc41cc759c2d9222c891e29513151517235e9bc8687ba2e52263256388f31e16434599f286d3459925515532997883acc0fd4e42ca992b1e760869e255928973dc4b9e31789a2c22f13479e2a910b22ed392885bdc78c5e26b30d39094e2ccd326293c2c98c8e4ac74c93f45c1968a63c8c5391e29c869e2b0a63134c9544bd170fa3abc626a91279792f45e2612f2f1314bc5e4ad35e9ec25f0d31e66514a2cbc2a95246cece62429294f459192f45c8ba5f2943427e7b8ba5e85bc626434f122c955d945152276f13f50b4c9311534550c948888cc34c79890b78a54ab9454a50d978fd24af18bc4d6687065869e242cfd98832c2c85c868a2248d53897c3c91a1af70ca5d9e31789890c650b0658587bc2e43451ee7e869184ff310f18b9214d5ee17678c5cf73fc4d6612f7ea1687a4f2511749cfa24e7b1bd320f6995395493b4d7a194891a4329121ccd3112525661a6106f3291220f53167290b59cc35173491707b9fd672916b0d30cc42a8751be621173faccc20df3144bc52a93)
(br 100
(k 8 16 0x24259a8449cf15e96731113177451dc8b1b4b35089196653d164207ba2c4de211659d1478cd6630d21642d174688d243234c44cace5e4ec98c8c31dee93c2c4694f1728a2af214c51329e1a78cbd124843a91b4549d42a31424e51522aa742c94db61a415158c8f904cd5485c569253c3428e16c7938598a742d8f550b331d1742d331598c1c2c6321f45481ccea32d25674550bf46390524e8994531e1622e3ab1e2b3144894accf95090b0f6498931ec63c2d325509797d1317632a2717a292318e83c2c1bd4649c5e2a8d86b0478a624d831cab2125e8bbc44da17311663f50b63b0512147451dcb326ca950840952a10a340855a8d8e894e890a6c11f213f6b224e9b3f68a22a9b98a257a1662ee166f0a959a1c5e90b45cbd2cd3211793a0483acd8293063a64aa2f4b3246c74d863c2c59cbd23549ecfb25)
(k 9 16 0x32c547c9173da5f4568a64608c1558b307d85b1c8b93f858932ce5f0d1237c87b41e1628ab397b45325f02a4d38bd4c8bbe490a630b4c823d666392631d570b60c9469a4e989a2558ab518979f23c616d11e3314ca5459868a8cd322286ace5e254a2a62b328ad11253468a1fb0798b1e4606f4fd6707077254d1519a72726224a7d19495839252563ec785893c344eb444c6161f3318f8919470b10b51be64e955599c10b639668f0a93e4d11f32931da64ed0b59a650e45c0fe8b2a61a6897a444e60c785a6566445a73b0bd2a6949e22ce1a9997c4cf626a89d4cf122e5987d5ec648b9665ec942f4b19d95317b2547878c5c7f26d3244d2723449d178a9f5830d20e0bd8cc1ea63c5664562e45493ca48a91793c343abc5329549913226990734ac4418e58d0e2e89bf42868d8a8c745e4ec155c3c68845d274aaac45cfa1f28710749c2cab14358cb1a871586931a9c5d2ab14784bd171258ba1d52599f48b892a048b22e83ace1655a842ccf98b885a462c4938bc34ab9392f41c435631798a54a290b2f92f8990b2ac859665f22e97c4cea10f2f49c24d1e3f90f1741d2ad14c92745c689171bcfb0b2c486a340b32064b171328bc34fa1d5a2931172172768889c5c4c62ea146aad82bb)))
(br 137
(br 62
(br 86
(k 9 15 0x28afd07ba2bc423cf12c824697c468afd131a2a4af18bacc678872528aa4c276228aa52cf2cc0c9892e6083dc8d0b10b4991a588f61ede3174591744442cd33c62f2559c849f88f598456163dbc53212569a748f67aa48b9ee5487b939a628c971e48b90f40e5e8b3de5222b251a7311a648616a9944aa90ba2c4442a2ab14795516134d2e5992f98d151578af44a497bc6aa45c0ff17afc0c54bc52792878a534325278c962af90f645d2642c45a1c518f745d167b10b7b878c9e2e93266949033dd1598b3e8633c3de535513185a2e67d1622263652be939a694d5451d038883dcfcd378d165e126630b3588f749d26679fc324de3e469438f13d8a167aa451555565519388b266a5acdef0b08f25e1622c9d5884b9ed2f67b4e4b0d1152c878a2e2e2cccf8188b19e81a67111ee49caa8acc61a4fd0f22f0314645c544e8f151c9df2d5)
(k 9 13 0x1aa78c95f2d31e27e932a91aa67a2a2644cc44c17bacc454f17c91586a2e5e84561b0b22a78be4bd0777c9668bb54de3c478c3478af449df2868f18bb54f6a31325e8a919d6607cb4cb34ccbcfd2067c90d3e51622c4bd427f34d66d54390d3544b97a16629c7a2cceb258193f3061a304d57ccbd261a30d151869039484dd46a7251258690d53b04a0bf4498f95389d59b559f0f1174c88288f8bac42aeb3978929aa6d2ce2e993783f525435668f2064962e24a7ec5d0b25226d0b86cbd66991172632f5984960686cbd1758b550e146434d585c9c9892e608b13061a6893f1626a9824cd5c9759cbc11aa33f54249562146abd1442c9f2560c5d2625e34cce990b39784991b0d60a84235fa1dc879794745d1ea967aec2ce064c450a6278c357622c45acc5999ea925e858a98b99ebb04bccea9598b38190b152cf0559792f33a16b35da664a0f72ee8b2120690cc493885aecf749e8b0d14e4cc86c3d034d8bb85885c351793c958249424c97a2e4b0311e7889d9199ea911911754c951e78acdfa3dcf909d50c0c81a6c819038b90d7b898c5d623e5173c54e8b22ebb25e42e8e13f97aec3f65e8b4387eaed038bacdaac9))
(br 77
(k 7 12 0x345faf754c4c5237ba2c4b9326a956678991a6a13562a4d4989430d13186c45eeb3043a2c26662355f23e4c149c0c4c9262c49920699898d250dabb550eb39799ebb0a340e3e55c0f6674d460c356733045b54f94c50f039783e4c197c0e4ec925a554b59485999c8b868265672f05519ea651d66ab2a6cf92819ea659aac5e96668b3dfa24c18e1a68b3c14786a14f75986781aad830f)
(k 9 15 0xd32ae7e2ce671108b55bf413359b4d42d50aaa54d19483d19cb315278a2e1a0fe4b8a9459a699132b327e55854a6567471a6cf928cf27e5e935455a2ab1a24967e1273f97bc5fa143191324a9433525233e4b0319e53da70d01ecd43f8cf4ed596990542f96ac3c59850a63033c4819e30d4588cacc9393255a74a922e4a2a4b30ab27543030ab3c4e2515428b7e87ea32b31f2286069d21aa387eaccf93c50397a2e8b6ab2421a78a55522cc86a5562214b12d433d1e9588868ac468aa44bd1778a55fa10b2365f0d11740cf94c65e4bd114c61a45d2f4c5e2951fa254a29965ed14c82170d49ac43686d598b11173186a64678611a671598194d397acd622ac8b88b4fc46562d397acccfb6846566b13489fa5eabacc8bac662956aaec40d0a24eabbe4fe4b92f40cb507178a5c3c52a7f9f849e623f8aaf94e8731fc7cc0d56434234f2f933c0e2671e2557c92e4fd9e950f9338d23e4e24fd9ea95d881cbc48d2f4b9231ec6acbcff3f22e979518792f3f8fd49491d5c86aa32f5d9544be662824a6a32f819414ec92d1ca0aa32f8790b16a54d84ab43485bc43f976d59f99d66132972ec4468afd0b0c95f26aa52a2a63031259f898a4b3f3d9254c498be686f12524364a0f17cd0e770f0f978878cfe8a1f281bc6620f981ca4999f281b56da28a9720687be53b2f25e4be52132f94e93f1fb57559253f52f78c7d16ad)))
(br 152
(br 74
(k 8 13 0x21a31e17271e25590b63c7cf712729d0b78a1b2f0c238a4a4bd0b4c84564abd3a97624e63c2c869e32f64a8c639034ea5a18e9f7bc445d899d1d273dce619cf72b88599c754e8cf1538ccbc93c2de223f033dd562ac34e8e91a7c1d546939ef0b63bf44ac45af666938bb27c27d23b1aa2c98189f7b865087339761e4f74fad44f976b10555d9463cb261a27c9593e5da644b90b339164faf4216995d94628cbbb1897c96a2c978893214670e2519d451b253a24ea8b242f4991ed930b133338f25ea7d8f0710d4c8b33a81e2a385a64ab13a75156592c6564f8f14b5234343c52d83a4f0b10d9388b4b60eb15d86722d0b43478a1431e1683a7592d5)
(br 83
(k 7 10 0x7b18e99206ab0c74c9074bd7a558ab2d455b046aac4225fa3f50abd2ccac3e4c74caec839165e9271aaab638bd28c9930606c90c1428bd1aab517a2f50b253881b58ebd1565ea1448d8e7b9a6d54484298ebd2c46992563a6431cf734d3258b54fa9f)
(br 146
(k 8 14 0x4eaac1ef0b599562ccf9435aa991165998e2cc651473dd07599c53a18c99a2a42deeb35088922a9394648d8e715e9d443438a158221a6a9f56228e83a2c4b515a3b4c1a62146d19c61b1c7c9687b69d1d12c75e881c1c85c9c2072342d0af724e4d43e8ea42c35ee69d1d429f026691accf9839c451c3069286c1d66639f5322421e61a7d5884fc0d2143449d074fa14318cf5987ca1b272927ca1b074f9d542bb20610f038fa8e30485a245e9c58e2f440d0a9f0c1275560fa328e33385b1e4e1123e8ca42d5138acc4c8f64fb1c15479304fa4ec344ebe44eaf60ec9)
(k 9 16 0xf731cd5858fd3562a83a24d10fd18ed585863c1cfd8a875455a35512f50863c9cf785a2a22cbd40cc7839944bd320c722cca9928e85838852d483a8f1560842e0f153dc649762348910aa14fc9dab0d13a3551a13f0749c81cbc4f967474292b1161324e9625ec2ccf95c1c2f44e546c785c9c274ab638bb45967470bb458b1265672f328214fd3553f272563f4d54fbdc8c89f81842a2c9f1ab2740e1b2f5081651a550c74c9d49388599e4fc368e272a3c365e8568db425c599f290aec4f97a88b4d03978bd1aa60a2a454d55d9a69f0d58c8d528e16c718297c0e4e444274ab3c5662ac99638f131d3f0b7b8d524c7316a2edaa42e2a32acc6493ec707f2746d499154fc0c4593a63af4aa8ca49daaf9838979fb1f23ea38d50ea4fbf58e27c7eb1e4e1fab3132c727def0b1aa4e4fd8f89f93c546a96a18f0b8a84b5aaa2c7d2318e31e17151291f2d5918c78adfd5532891b54274ea2ccb16ad549d99e31e1628ebb31c8b4fc54fb07a48a3a4e83a748599e8b08725c6ad1e3e10f0397903524f9838a3aaccf28f0b7bacc4e4f785956c728e97907b28c93996abd1039798e22ad331e8e17afd232d51aac1939111830b7b8b12d4f9116bd83a7eda71))))
(br 146
(k 8 12 0x27526f9142d53a8551e49d0aa3c93af91f2c164cec2f44e9830d878d54357618cf11829321abb20e355f23e4c149b26072f1923253a3261a176f96a89317aa313a5497b45242a88bb498a151c34146c17c92ad5959513044c97a30592324f6a363c2c638bd27475325124850d095284cf2b31e2a31c8199c4eb25f23e46486d326bf0328e0e28527592c760aac8198e31cf1355a60c285b1ca3b4cf642c354354fa69a8692a0d1e2a40c63c2e0e1aa552172d126254e6819e42c4a18aa1ad37c85252140d5657d4786a15829f)
(k 9 17 0x20e6a9824110a7e9aa21582594648684ae1ad57c8d58183e61ad521ac14fa8410b157e8559549d1474bd3e8560b4421499354428ab27caa2acc727e8ac11212c5326a8319770b18eab609961a0c927de28528c90a6478bf478b5418eab27e1ac1448609aaf920e609ab0d107355f32b1827e9ab0320e609fa0eb6d6aa7d4222afd22ac1688c90c78590b4a50d97a649c88aa8427e8a8a96b0d4c8c927d0b071a2978d185bf417658992638698e5148555839c54858a18aa1439a1ab54fb04318b5285f22ae06324858c955b058e21ab121ac11827b8ce1ec4291ac13992f69a853ed526d2483a1e20e9f40c6abe46a885a0ef940c455aa7e90b60885a46399360e9fa28819f24fd144fc54d53ed254220ebd1aa9f1564f9aac78c8416064fcbc4664627cb18abf44f956c1689c460a427887eaf49f1564fb1c63b56322c4b54e485192a325e4bc9096349328f144a644f99258b5418cc73d8890da42965265245922556156852253ec186a9c78a1a264752ec63a4697b254607181ca481903979034fa16f12164fb1c4bd0b788f7265630d838ab2c43a9562469f63b4452616f17e83c653070b196c2c4f956918812c6571906d58c35aa95))))))))))
(br 103
(br 92
(br 126
(br 104
(k 9 15 0xad889e44fa3688a2ef72631312e1ecad223594389313a56a1c8ca22979791112fa7c65ee0ce91226bb11b7ba5e89cc41ed3a25de62769356c468a650ad639594c65e11b598789312659cbe2e2b48d8f34b85519d765261e8d073558734e95e2a255a35763ccad08f0f4b996273513e1f4f65684d93ead3c8a3cc6271512e4f9221225dabc8a92d26715418618d64cd063dd9c8b4ba7cfa3cc4f9771744c4cd3f0bf55a7c651b052228da3e18621f2d45539464f69118e4b91e8322225cc78cbcc9c8a998f558cab67611e798c725d3ec313e26a65569e6931150c234c655a9b0ce3291b45c43c651abb1119184fcb41ed3f358b9338c86930c9f8aa0e9e22e3397626e7326e972ee6b512a319055c3cce4bd7625cbb79d26261e64193e7b2a69da22ad1378dd641e6978fa8e11aad9bc4c4451b13b03aacbc4f8ce56bde6295)
(br 129
(k 8 15 0xa2c153a8309d82a5c3c55228e8bc153e8d14e26b134b916234599752225d76040cd53146a0a1224699d9aab11a27689a048d41867174c348a9c4d51189a0a9db09942cd225d8a51113da750645444d3a8311a4baec4388725c8d9791182a7ca62949d07b4ea5c59a445466a98aeccb4f20a4162e879e23c64a11782d849792af19c9398882297a4aa44a3a0c46eb288a7e6289065276f192871244a4a4b2f2565222a3c54a872567227c296b28714a92cbc48b343c9869598c1ca8a222f44ba54a1a0e8724e9655488d3d3111b43aee5e44412b4741cc626ad)
(br 99
(k 8 13 0x8fa0e9b2b441d3e569cc838ad3da0c8da1ec31318da32f30ca26ca938846c544e994f62234313541bcd5a2b48d11b1ecad4d99427e22a5aca1c13e599ec91a3e41e776740820cf3a79ec4652d455069f08faaa32c3888b6aaa69234599ec3ccf617667b3d3c2ce3e96d65e22b488a3683d66629511a8793e11b4348d36599252629511a654183890f0f12a8323283a7d86f723620e9f8f89b846a7e3e9b11fa4983070799953a3e883936714684f97c4189f919e68b40d868a30c9f13e4693a17d020f6952762260a0c09f9fa0e464466ef3a7c1420646125a8a7281a984ac45194e4d22550f21e833ccf627691a6a9b1234da048cbc40e2bb4dcc51acd)
(k 9 16 0x1614c4793c4ac82b4af43a34799884ad65e31b43cb888aa7e8da36c3050adb88cd10f46c4ec246d0f29e957891b2b46a90548c6496891468c33dccd07ba395a48c4e336106d6a8d513a368673cd2a532b6aa55461d3caac4e33110a7c56b24665e53d2af19faa4979064f9133c42ae95334ce815793711944d032f5d819d86254f73b4be1e4651325f0f7b91f1e31515e25e655dc4c668654394e27e6f1b25a2891325487328cd78c3e6a2325594f32a544a956244cacd0f32b9054f88b6acdc25f0f8988b828af0ca8b2249166a9c4447f22daa2bd060f6af22c669869132a1c338e219d062ba4bd9a6732bde7eb31861e53ea989abc525334ce044accce10eb339cecaea921365994e73a8c4c5994e4db361e12353cfc59936911193386553bcc979130f106465073ca7d1627ea993e22481599534199c44922244a943878cbc4d65f0f4fd4e19b0f839ec256220de3cd4d22ad5789f88c99ea69322c9b082ca519a9a449f126ad7b937186478f73f2a66184dcccf74707b4da444494f8ca7c9791122497c6696277199990522265222899fbcc3d9114493f08f53123138c9370f2263c8c21152220e22ad4baf4a4820d3e9ca2c97091b1a72af06540aec96a72f7b09052c641672af20abb838f75688324c8790f499672f08d5794b41919489494661e4455a9529292bde763dc12a4fd8e0a7babc09594bdd5a12aaf122f79ca4c13e48c144bd024fa555e7bacc399265991127296a6af11aa9ad452abba794f3dc2552659abc1ec89598f149c3c465561956691046a548157aed9a2969724a8ca445464aad1519a82991f6196a4a8caee2717))))
(br 140
(br 106
(k 8 13 0x1fc4e4f33d66687a2c12b4fd5129b0e1e20c79cecf599a5c969e629f2d40aec22d1b28661cfd524d48dcfd6625c8ba7cf22ec8b1662cc477a9ff0f1319aa0f1b083458834b9315dcb52b4b054cec4f952c30e62853b3face1e53e36267393cc839663cd4f0f14f3104fa1e6627cb329e1ef54587992661c3c548f33d5164dccd2e2cc195672d46d315dcbc29e3621d7621ca7878ad0c3438931ed4f0f2ee7e1e71b0fe08933d854154815267b3a1c54a9e6b0f1354fd0ebb59a2f13087a852a46c459d44ad3f49c3d524ec8720f3312b33c6c2a52627e674452a2a47f50c3c20e834aaed66cd)
(br 86
(k 8 14 0x13f2bca0a444fd0ed1139688f3a0824cc3417ac3c4e8d12450e22297136c79d89b245eb3318e115a68e2835e8bb12e53d3e8326da208d94682282939faa4bd28679b1c595359990750e2ad14383f94343aec8b84eb460e930439a46f548c741e8649a6c639e683868c1d2641ca78617fb1e868ba0d2b4b1525e9a24f90d2f4d19d9ea17a932569b0c24abd61e2bc9589b86d3e372f097ccca0c3c53c6ca092f4952e22471538875dcfd1754853c3c43a2eaf21e8aa5d7a43c51ecf6514387a373510e8dc55a3130b5869172ac30a4c95a6d2a2a29b6388f50d070692391a9312b3aa6da24cc99cac39aac8b98e11ab2ccd5368a0c2ca4452faa995a24bd7a93a789b184952861234341b1dea4949f936a92f4b2b4626f7)
(k 9 15 0xb51e443c97aa827e8754967555acbc08f3f45e1e30cb3ccd2e2cd6763a5497cc4638873a8a908745e969f5a91b04f91c9b99a5c6193341966c74a88731c9ccce0b4f1522d53153d661666729c99a5e5643e2e41424666599069563b3451e7e8bc4c4166621b1ba3826abd1b12a82b1c20d2ad19c9534361e3447921f2f09b5e90f2ed6663b34998ff9cc144cd669ca62f738c1c898bd255862cd05272cd4584896641d06cd638639411a566cd4bc8bc4d76414cd226bb17a6692a9720ac71764149517acd4b9254158f11139828a9b1d9b07998872725d868b0de3311398389317ac31529caccce30d8e256a94e4bb7fc14126675489326d7a0a3d3ea6672ed661ec8d63b342ce8e5dc4e362ac254a995a4c55a722d4ea2ad22b320e8309ca95a20694193e48c452b3127e8b85f26e56f5092ace825e923137ba3c5d92f20e2f65eafa587122cbb105aba96af8a847d2e83a7c438afa7aa49d9075792ebd04fd3d764ed2ed1999393d44b94e45966345fe7a868a2c4f9e4e229cb326aff3d4bb4b155a98b37acbc4e85d1c57a13b356888715d97a7651e6a6759c4e1e4d495d3c7fc144d5671311354aae872623fe5612554c4e6aa78d845a344191622cf7152727ac3c1ee9e1edeb3313a1251a3d4f22cc9d2a52a26a7a9e4e24ecff49443d3af51a257a36952ed2c0f73346e9e0a74e5171b7fc158ef3)))
(br 84
(br 86
(k 7 11 0x2347b89ac6e27511a20a268a1ca19e621ca78dc4e831511309b1ee2651a889513f40ca2871538da1e2ee5da1ca79f92f13a0c945464a245aa455131e64aa266fa0845c97899ec4948a176916aa1ca21c56a10e7b94e1275f35a44237139a8694ab451b291ee2367bb54afaa93f15e63a5513a088992b4122a4aabd2e0a2aa30d99a4d6b11)
(br 106
(k 8 13 0x9dc3c4bc0c19e9f1b11bb6887a0ea192a1a27e95ad6225d1151130f9a892c3c14ec315075b092d2375549513119f91113f46e9e83c55258190f2231b2232f86a1c2832521e8ba0f2d4890d0b33392f2b10f86c1d420de4bd044aeab2d88a5421e1e23d762066722e504ce43aee9e27e818a787d0440d23114481b64a86c6d3713079a0440ce6c24dd4f26e8210350d8483d442a90f46cdb419293f40c5a9334bcae22cd11743eda48a5644c83c0d172772b9292d5552506da094c2ae4a14eab0345e2209b9cc4494a76a786f958754dd461af7)
(k 9 14 0x95335130b58692faad3c5a92a66cac12e953365686a6c334958b96b4320626c97b455e1370512ad1999e36d2a21eed1a0951151959a3292e95120a3dd6a2d4f7aaca4e22943dd4a4ad6b2922666c56c23448aa1a8721b2f3dc45a1b050812462acd9c8cd44c4893e89176639ee9b25e828a1669411a53b7bcae4a53c97b4482903978972d59b2b25626e5e0bb05254553da44348b597aec2d65e829ee9f88a3c669ee20a4a9ee932cc3de825a89546ce4ce4bd2218f053dd3e21ca2a4b2f11b055d93340cb508d8a96a871118ab3496a2a12bacbc61a9c90f2d6229509fa088dca4ba091b6cce229cc148292a7889527250b36a3253d88aa4af10cd8a887334a4bdc66d464aa109194a929c9393dd8650c144f8878aa52456924547bca6da86ad4e30723620eb525468d544acd61e28f351a216a7b2366b0f899491a2a0c7c0c721e9f6da08a7b1e731b829495049fce4789c407d1d4a73f0eb35ac85096a46cd44392f3f8982052eb528440a344392e63d059b618a86692b07091abd0e46d1219b410a6f110e44ad6c33f04bd052a82b446396a4b863d3e0a115b6a5d9b2b88843d3f89d449fc4461a2305063d4d3f4ae3633444c4e1f410a0a249b87a5c4399a8993695a0ea12669fa9697bc64af3)))
(br 77
(k 9 16 0x7a9e4788f24c51af71257ba0a1d4acd259ab3105459257baf43d5257b88124b532359a5660ac71163c8c746e0a2f48d0c2757bc348a8bd20ad1998d11165993f3587845af4878dbcc434336672b3cd2e0cd5ea1b0757827e6b1517b2517a0ca78a565625694a5e7986c1c4b9a311878a70536629595a1b078d92d234653c486a523c65a389e499c1492b3453d594a99a3347519a9d566da25a788ca950e6789e420c7995b368711639ec2db078285ec1d9a24a88b352e25a4951199c152f44c8d3357627c5dc345ea1a66c1c4fa1a878d879222cd12516d434f311998cd23637056389f2a32b0a594a4a3360b1b44c4fc4492a722569ccbcea2f53f0d7ba3c21ea5454f583a0a414a57b88989f7b84f9173982a361a1e50520a5714a971054689f4ad4af76890f2571109f529594b53946c141e54a43d054351af763b048883cc1d1b1512baec2b30fa8a5c98bde560f28d9fc9aabc2347986bdd3e3dc20e834a922af21e579ee975e897c344a8753cc4486c6c25652868468f30d9ac3c3c87925c87a588746e271521e8888d1d61af768888a1e2362b4321e8a87928888a2a8321c43e2279a1d2c4444191a32c3d1511b1b4a868c4486c3c9aa1b1b3cd6443e529295d8894313e790e68d86bdd8ead0f246c1318d8f54c65a9583aec99a5c2799af79590746c88a264392d4ae0ebb59844c952268d222a89e5764bd2f330f21e5764c65e89c6c9589f2768b3992e1828d9cbde1ad5)
(br 154
(k 9 15 0x22733097979634e63e1ed2f20a9f8bc0c4e89f50843a7d1a19aa71d45396655a44819e211b0382a7d1231d374bc0ea4e96a41b09867fc14538ce6384a99cc746b36561872f0e65dc15a31b23e89841516a731c3c53a4f9425399e361022ec9f50d862a1a30f44c18f6134637052829cac3154688aa1e9f22ac711b43d139790f12f054fa4c5391b2ec8b50843c548dc153f5938bcc879418a84fc6c2868d6393f150d1878bb8da2a95ac868bcd2545d1b141688f346e6315a583461a93262235a2bb97951237315041e52ebd11b4989524d764b87325c8daed1ad189ab4106970917aaee2e19a971565993e56aee2a13e8743486aec4392f86a5e662848b2544bdea9f10219542b30f5458a740897bd53e8d10e89892d2d2fa89c61e28298a2459895334ce53cacad8d855942cd0ab2862666d1c1e4b51228d4f87ac3c7a8ce4591a3fd1d4256a1c07b3fa85665592f4fc5c2563e2b4714951545e9697a5e06d5)
(br 70
(k 9 15 0x68c6d1e31c89c0c1771b4fb45821fec11024ac6e73050d1979054bd820f52b50e7bc0daa43c5148e4ac0e0e41495176c70652b6ab0321e30516d18dca43ccc18288b23cad4a8ad047d2ba4b34ce43b5433b049ca530781827ce3071398299a478e2f3304ad63c5440c98c6c43d1594a62718387ba368acc55a4bd4922b316084a52f81d247b917316a8ad29caf11e5690560b1e730d04ac1cd131e5a2668190740c27d82d18dd048d9070ff2bd02c18bce60a3dc2b5ef1312a6390768c6c1826a95af7a2c5c2b68a20e68d1636142bb2b6270394883c1456a546692b1710e262cd2728710e116a7669c60e2927113e876a95a52d830315a2b52a66b1e2a20c7b8d545cac98a52bb1a2ad078c1e921ef5d356629c964252f7838f73455a60b1e1b4304a85dc5deb0730420cbb8bb565a262f715a7996a4a903255ab0f095638956882b5ee63d16071b1e65155a304ad81c4c5a87bb0468ab68a7a8458e681cbc27e9236bdc956ac5e523452b4e48d9394a92b0e3297bc1c3887bd15a2ad0b57bb044a5ee254f737b561b51)
(br 63
(k 9 16 0x3dd072b6063dcc113789ab5a34106534636879425595e43ca12be0e569ec2ae1a1ef254a606d51263d98613a55a2c4c493568f66aa562e2aca11ee2860e7aa2c7887b3554295868d521cad1aa21e9cc1d3a56a4c389ea569aaab818ab1869d0ca55ab5a2495294e515092a0def630837bcc481a374f4f9647b89cc14293154e60a9f09cc14f711d6a2ecca50a062e27494a2a478f66aa841227b8895a6aaac829ee9f81861a74ad14a568a582aac56a5a4b60a252c1444ad7ba0da36120e20e938183dc1c4f88383841a4c9f7bb04455263c8f741ab5a225e6aaec4ad392b4f697a4c524d141929a7a7e2f4b0cd889865d95a27cbb0a588b0cf2254a0a74c30f75687aa4a3abdd829f41b1c3a92a274b51d495298a7a1e9512a670b34a9d4ca17649566a10f252d6a9f09f29a0640cd11e487a06954988733443d0394a55667b8383360f032271b0ab2bbdc8d9253d60649511668f5898b32ac697b9648190389888c0d9a2d4757bd844eb1d1e45d0f2aa5ac6c3d62e3d5a32f0f568c4c5092e4fbdd82444594344389f7bb1c1069d2d43188922950ea28a6525652d15687ac3c4a8f752d3e1429533567172aab09491b4aa9ea95948812543dec6a192c0c948a12b5ee142f737c35ab51)
(k 8 13 0x3987b97a9d0caad33a4c43d7a1ec8113abd24e06a71a219d05334d581aac4790e0cd33a850210ead68aec7b8668f72fa4c6aa1d4233556244f3585032f466841c969679a2440e5e2931540cff828d566cac19b158190586c1d4e8b10311687509030f541d168da1a875a88790d1755561b29446072f0d12d4aab56224a5318ad2cf221cd110e83ccc22f4b458e71b1177a939a7c0e0a1cc4ec145162215b453d652989e49590d839297aa849890e45986b57ba7c19a8b4e8989ed293354e2227a9e53ec7))))))))
(br 86
(br 137
(br 89
(k 9 14 0xa0c3d3f0aba0bf49fc449fb545d92957bcc87a0643d034e9ab2f04ccbcf3a890f40d3a6989b24448a66361327d2e9330a99284e9ec7397c3c3f9530312911e94c4488b5606d311e1bc7b508d34c919528991427b26aab48c6ccf470a0c54fe1fca8a369b1a29abf57626c97a367f578fd26aa0c6c3fb552f6992f21ef307d24532559271b1a657974ef3711e0f6a9578929a47b69848aa44952fa89fc928f6979aad381868a7b11465fb171763f87e9e697aec1cc7f97c0c1ce5f0fa8897aec3f92f355527ec0c9aa5e86854a8454d05ab0f338465768f0fe88a5f0d1195d91128552194b5284fed59f8979fca94dd5e2444da143f4ca5aaec2d4a124450d047b338a127aa42a6222d54190a1a2ca852a5157c8195427f1cc44922508f93998e6b3721a35428652f92aa92d04818a17cdb5524a5250d30da88a89c43f94533a84919a848cd633478da1c8ca624d43b8a53fca6361f48727426d56529fc9a9317ed4cae19c4368e8f0d3338d347c442a34786a42a9c6cd2119a9ca4a9850ca519a3cd45453f2534b9a94b8b886a6c7f34ca9a3c94245319abf49484296b3316b29a884dcc4ea4649b2a49fa8ed392c44f6f7)
(br 94
(k 8 13 0x25caf03066efd4b8910e6fd57a0c489154655e1cc97318911cce22821f27164a1c4ba443d922448eaaf54a4c4991e438770651f279a187997a1ce215f3103bd4e6e8b9cc43c6c48a3dfa21c349f28f54aec3e42149f53538ee06542c348d838d4521538ee738783e9064f21c25e71329820c2658d9dd761153ea9c4c92a19497c34ffb38654bd1b9b9dd5e43c1949e184914aabc1949ec14b8b2994486ca777ba6c26aa08f67745d5e3dc0d30da190d8d8f6774d8f74785724a69137484d24dcaf6b0d28f13f45e4a496427b4bd2ed3)
(k 9 16 0x4cd1b9ba2e93286456364d606a725c29ce64ba6c9090e20c7e91a9314aab6084ea4cab6491b23cab2529ab55760ab24ce6439767112646d56578935d9fc546626495e21c50abd760fa57d848560a344bd478d87b7b9518790f64897ccd0f46d769b04dd0d1b468a1a9e9b2529aa228babcf6d38690325c87a36ab26a3fa4caf0af99a1e1cd25456369b10e1ab431271b488933f88bd0c57cbd1b469434bd1b4daedf27723621c7babd2f1f31b988872bc216a2acc6c5392ef3908af4662226cd309d2150e18c8d399a60eed34dc844d8731368540ea2716491b286979378dcc44dc4426e22488972224452fa88a899479236367738be47a8ee4b88f434d511b1b43c0c21e713b843d0cf3b3953151565ea98a3541444a0c6c389361dd1af39bc84a89197e8a52bcd31a72544643175da5446e4207cc6cf390a2293438d309d3b94e235a6af2868d9039794121e7ba3721349434bc20c6df21ee8b94c6b57a4c1ce1e07b909dda61dd5e9b6488f1215787d2451f170939989ba355e772423cd1b23e8228f1b7c93f1231b6a89fc65210e66aa451a5451128679a37215aa1d76a91fa3f55e244a55587b9fcfd28a52a3526484f70ee4b88d7bd144b9eea50a1a3677a0c553608a8307d3f9434184693d37371357ec5c7e90d9793f79a5c4a446c3537a1832c365e4fde6870650f28724c4a545328e686a34aba1894a1b0f9788795de61c4559264351b378d9dd76d1)))
(br 122
(br 144
(k 9 15 0x1032bc34c644a94f2f10f4fbcc3988726e7312af74990f55841a7c185269557d0c7f839a9c14e7397abd2a1ee9bd0cf30e72f4fb4c3993615e7f34c1e61a9b3b8730abb195e399fc508f29b079a0b4d3ec11fe8b90d43c23687370d23995f173b846a333f2bca086746b4d2511e86a1e1e48aa3487d066e2d48d1e43c9ccaf8bd0c465fe34e6ef34aaec2d492a84fe21c953dd360d29d1ee830695a956434c2958c84352b5725ef769acc1e53669830912254d20c29520cead310640dee1ec835782ec5d9a4af21d075f338af23c4d90f3995f5913b3995e6769a345041855e34d4c1a506598a569cecce09d41d0469cec539075328c66720fe4d861225a741061a09414ed5328a2f19928d30f2289a620d1b0f2764ee1f197989b34c34c44a0e1f412829d9560e643a24712766941c645289523c9f3985293ed31ed5e23287a06832ed0e4349ac3d367904a9cd1e0f2389cd560f2735d89faed0e4650f267374d83d8f29b5791726c45cc2af136bb15e8741a3686c7)
(k 8 13 0x1438c90f9ab1c45576287154dbe46390f1437f98f157ca1a1670321e50e2af90244719ac961e50e2a50e32c7a5a1c86892accf914260c361e29c53b4cb381cbc545153f8638c7acc55a626cb5206136c78aa351908d8aa32d31662071f43c26d1a235a7151a62cd5e50d363cc6995f43a5c658f413091917663c550306491ac78aa06d321a25cbb167a3b1e324d439c944d8e71987855b2607513888f9a7030ab1a6c792c3ca1c548787cd0e2a791568b91734cab5983dd0c1eda6798d32ae876763c65229510392a1e12a18e83a1cc42c838d452b29097b248d3995f358b84189b4acc44ecd241c31cf283255375128628683a8c5c6988328883254c224c9b34c6993683508b5156215390f7334db1ce329868831421cce29f0c248a54478614a8b09433592acc2352a0f69b698871ed06123359c85dd233592b1e32f7))
(br 127
(k 9 14 0x4ac345e7291a31911e31ce243d4f1b0a126a7cd04429e6d1878d18d850c7320cf387c6498a32bd106a08838cb44389154dd3650d06f9a59e48a8918c85dc55199f97a26b0f048cd50715175454d53890f4fd07196390f1e719143348f7156890f4ccd58690f12620d3799a87150e229d3649c6df28722a5345354ac78c8a0c3c8dd54aabe515041b1cbbb3a360d33cd8f4187c652243463a2e3a85ace4bb07149d2df31b1439f95e1564db1e3622e639c5a61935310679a8669b1e97159889ac6c3ce1e2ac650691c5768d8dca42be8679857d2d758dc6420e1ee86836391b283075d855906c723283aeecf1568a544988792699db5361264baf43494a4db1da6069104c149c3c4a90e349829714e4a926254d141abc234e2609195048d688672bd520d33f2321851aaf4aaec304e610f3f5d9594d841095af8958c9a506c726e0ee47cdc715488f16a6715e7725c2628d5d88d57c5d2a12a692944188d4aabcaca6d8ed39c8469ccc711e43aecd310e5587721d2621c4ccd3acb1d36710ab24cbb1768f16a4d9768721e77ab93534e2e15291a6c2a536d363a54918af4984a93d549f35339a9e361fc972bc2347987a62bb12ed3127190af25d3625caf8c82555e772329769af4608fe4d5194b93727e875db44648972362aa1ca75a9a28caa45da6a548976982347b5790e550a94a9a4a58cb1de721)
(br 87
(br 162
(k 8 12 0xc72f488b444566a0a248c55116391568888c6e1a871298da2e2f4a91fa69953170d2244ca3cb1c20cf2d18890714f1b86cf445cd17e8d113654a9e2222ea9928a786cbcae9065e9a292a36106fd4962e3f457506c7048cea791a4651ed06d18892f20c25e65285372586bdc9283a94465083689e53624a51549370a232c95a624a34c8d63c7c499669193b24b6b6993b0831cd8e8d27e87378a83c9439dcdc55d1b50e6e4fd4f231764d879698bb34e4a2a54f2f868b3167252868310663a342cc939b94e2864aa9272a198e2c31118f430fe469271b4be6e0c91e51246b1d4e13e44b24a192b4e2f21)
(k 9 14 0x8bcdc4864a9d24a53c347e8e6454398f32169933485154fc32921399ef53948f74548ac861abd09b9b8874dcf745c8cc1d06d12228aa4234e2e54d3f484d19493a25e468d2acc861a9524a13b2545c92aae1cc7f97cde421cc549fb371530d438654351913a3f9193f4e654c4494a1a8c98432a452ab312314e1332192850e428d4a9cd36192244ca872821fcca9559853c449508d398fe3dc85a61ee90a743a8d29b0456865590a34a08909851a4545528679c84aaa3261286d134a544a9174666a928a194346a1e2a9141b1c26abb8d8c78a88aa36bd344aea2ac77e91118f1926a7cc6c5989b9cd7a2869acdda220d8f15a591718e831f25e89abf58ea79e8b32f4d122e0b35dcd66e126bd3e54f1b978a731c5a92f92c3463925127373f91b31d1a50d2f2731b0c992a74c769c5c09f92b4d3550e6e1d443a358f159087eacc3f5664d13e6394b285672522e9a96645c8cc1da24d5251e4d1869554d52563a0dee1a7170f246935a5c5492a2250d2f8b9218a9944d53f7e9177b94b8aca4484d18c8f734e2e9d27e7ba0e4d6861847f235260c3195993645d2f6992f46479235770d0fd3287f5a91a1cc654d93745da6464d3087489943fad5660693b9947c9e48d5dc6c438fe464de1d41a475399e5363f48aa1c3f515a09d41d4f230a7c8a8f3575158c939455fa6941837d048ca2a8b9a49f69820e6139a6c22b433cc7bc1cc28346b1d2b31))
(k 9 16 0x266bb22ac7166434f95d886a733763c6c5d9aa4ea3646d8e26ed13e4839077ea36c73cd2c3e63e3e60e0f963c1d0646d4f3d26a1f286cdca78dcbc41d766985449d1e6a70763825707434ca468f2bb34c88a1a0ab51286ac9e492a760ec7998bb31c9b92563b4e2a0914bd4b7ccdc7cc1c329372567cc1d927f26ed308d11b0d9b8468f2f983aec6a88acceb2c78da542ecd346e5e25f1b25c97aec97b4d159b9234d4f91a71547d8f2108d41a4a10692c353e21a8368935232868ea41d42710ca9505119494a861b255988ca4286a6a9d8ea710f6466864360e8303a9ed230f246cee86950b79ee1a90c94888496667386b558ef7206508d11a6bd978c12ecd331e4227cc72f4f207f599773f12946dfb0311b455219b92192b1d0e0e68cacc122658d9fc9708d3f6c6235199f8771227f21cab1e430a3636bb12146a322aca0acdfa0ff1b242794db1c206c78da328b92f45e42121399964ad34a84d91769a7c41936d123249536495a6c712a929fa0e71769a32b37b9432864dbdc0f29712a979ee937e93626c9b9ee4aa5c7ba3da6bd0957e8195fa8ca54fe245a6b322a90845282957e9211e63212a12a8d909ce860e63fa545052afd59873484c104788da1c84e6f714e4a943909e53608d15cb290a9c88936f71364c487a3291484e69569b1e76a5)))))
(br 104
(br 96
(k 8 13 0x27c48aac0fb13508c35585da8483132499f55e4847991e27d427bcdc55c4c44e2a90a1e1cc9484190a15ee83528909217fa26a11ea618bb46e26ab10623697a26bb3eabea27f0fa7f90d41482a3c47a858620a911459094382b0d5643c4bc4c3fe1e43eae4b98f2122643d1361889d0d0630c8390bdc46e8290850cdc8da425f61a2641c154a8d11a42a2a275ea1ff0f10fa4a5c2961ec73588daecf5454853c92b4bc3fcee63ccc7120c4684f90248abd7a31d4b378283ce368795e13d7737176242a53d5152a30d879dc43e5e79a5e2617aaf242486564189da0e22106a1c861e43e26a57ba6c1474de824daae262748289789aad86081a0c5440c1440932651768a9f4988c324cbe0eebb89931419d55efd)
(br 97
(k 9 14 0x1150e2790e2638bb9bc143f9474dd7663a542f53e5083b91e8d5283dd134e943355985da845d9dc5090f908bd13ea186bdc3cb1d362cca397c434f1a39dc284f19aa0a2b3354e61af711ac754a142154a43d3a18eab2bc4195ebd0c75595e9d0f742a968627495296322545da15531113a2bc63a3c4e9c63210aa118e08394bdd0542a951a1034397c21b0343e5e46e0a4e424c9f2fca5ee85119aaa8a829c4489769554c1c0e7378792e2849d14211333cd52219d3b0f242899fc8cb1d662368f20a8512163d0c9b089c6ccf195286713a4d5e2870b33392141513254ef1b10e89a0a2752a972325244e9c443cde421c60a21e974ab1d524648da148c937908798788d8da5446d3e468854da844890e21d053e9131751a0ef210ef1b4292aa95dbcc27d0a27c3b906af4881f55f2f08357891a0d66f720642c4d3a1d485232234858f84e98f1f3ed241f51a26a9d46d0a5f2323c50a46e6a2ad1b829c41f53a2349155c4d5225c87a364baec468974e89763aa4af0bb3b88f4c52e2368fd653163aad2afd)
(k 9 13 0x20a712549b0a53fd32255faab08cc450644552274957e84abf44aaac1e2793a89f4aa6d32af10e638a17b87bdb4a90837ba77195289d2a43dd3afd152195fa9957841c1c4861ef37a8819ef110a1429354c93513652a161e0ca9948c6c338f6a0897a649aa761efd12f1a50a2e8a1a38852a4ce2944d4ca9124294a14a910a548ce9d87bce26b30912756612a419fe8b43cf725d3612e7ba3c4b91b428f71068b4ca6d4a4444191527c4ac3d329b2ce838f625c40c544abc52212e3c907454f9373c425cf71387bf55ebd26e29697cdc75455324451526f1b428639e52a2544bdfa4852f4d845d2f909d426cf243937979f68a156fd26d2a995786397c711f21cc9b4690a51d1747a54235425048292a8d54c1c3fa324d84aa0a7d46895465051362350e34c8552f37f850877548469dd371b0d27c846cde3610a9a9fc9721c9b97a642648d8b899132af40832abe6e8d89155bf421d322149ba5a7d10e3387739a355246c4ccb49126d42f389831cfe951428d20a137372564213250c861e25a4d8671dd1aa189bcdeabb)))
(br 80
(br 96
(k 8 12 0x9313e8b2ec7d0bb8b898bd606495f2911ee3e50d10b215db0c21a4f9f2bb7a92127d4a4850d0bb299e641a7d5e1763e95f0d27ea27f113488bb40c5d8f7988d548a7d8641482a2b4311598c84f90775da0a44e2b0d579053dd17252a48f798c0c0ef0327cd67bc854a8d21e839ee2628d29455882a2a579b8857ba7e421ee83116c91153e9eb0f15e7ba7c4f8fa0ef4522a4852f44ccb3146aee1a1eb0f21e8a92f869e43d66e4bc8423687c34ef137ca6c7f8a5908a522a45642c33d53e2448983ca7e62a516a7b8a5908d54c62a3de4ac324a4bc9d90bd60643d213fc9ea4b1322624b138a8bb13ac326e42f57c84993f2f1134bd767d11a9b242978a7879764bcf74fb0e1ad3)
(br 106
(k 9 14 0x10d10d3e454a4e1e79c4c22e3227da6a520624d522a632cd0fe45843cfe29679a1e7f4ac648aa32878879fd2ad352826a94d1c878185f24a87879fca5a1a8184294e951253f90a8787b4dea40c8cc6c1dc92a1cea2331540d1b1f4a533b4c3f842b4cfa5288516133aa49bac27a9678c9fc18c7b3f8b0905524f4a0bd50ad343c3c26e6a3d4a94661ef38987f03b87153c667e2a60646454c0c8cc6ccf2b0678dbcc338e23d5253f95216a5499c899fe330f66acc256562a67e868cd8a92b43453cd44399a71234106264950d4f50e4659aa98d8b32550d21a9715729cce12aa74bcd4244cd1f2f59a84aa5ccd8c9c486a341ac7b3354e4f5193e50d4fd0e4b93d16d4965e14e859e93f8990450632cd33aa61e1227721c5999c9718c5590e4f93a48a343360e2369f43d0e2552e24b2f24a8744c4ad0f92b34cea981843c9194844c3c89cfe4aa913e2a64b032528d8715a89f085acc3d530d7b8672544f92f0313e0f542c3df21eb0f25e1aa720622687a1df223279115a2ab298a1cf74fad43d9134090f27ef34384f92543976b227d2ba290f0ef1310f44cbb2548aa5a6c3)
(br 121
(k 9 13 0x837fb34295fe3fc2360b377a92f3fc1760b3766aec529197f8716687150d191375db4deab519a25b1922ad36184b9a6f533425c7752846bfcf51dd9abb081265760eebb4683baeda6af2325789ba36775d8a7176772b29769b0e429521e9f91522b216990724247bd576102f55784de42bb2bc789eb0f14f1b23678a3e8a8f587b4d869f0775d9fe58422cbba497413a7b89c955e0fb150954165a8aa42ff21e21e2af1087a3713b090f1e27fb4c9ac6cba38c6469a7e27e9d0779fc6e26acc95860ff57c146195e479ff1502761e7741c274ef3f3d89727e40abc43c6d872566aa47aa2a41c9b46492a32a91532122694c542771983bc55e44c97a2683ca490cdc66bc576275293c4a50875788733b0c174b5948b50b0d4e2a7d295024ec4c3f9364ebd407aa266a674dd020cf214e89a9ed2578b361e1526710e4652b3124a5493790851e32414c421cba919ac4c21cce21c773887128f254d87754b3636b3)
(br 131
(k 8 14 0x3e55121cfef529481b348789f494994d89b41abc21e854aa4a578205ef2566886a143dd32a8d24668cd8d90d7b8f74c8f73c4991ee85336a325125435ee0f7a4c959a714d81035192b355210f3db3632b321a7c90533552578b322a5664aa93e40cea92beb27ac361e21e852a519125878b53889f43d5246d292369f059d66530f42c35ee21b5112aa2a2a1294ad0a8ad6433d161a19c4ed464aa981b0c2cc97c348da4af94d87ca6c8d57815e9546c5c8b8a891a95818657cca48b9f2256068f07c97caf4a89f236a30d7a92d234a91052551b172670d3e5fe09581a348d87946d3654a141e61e1e551818aca563671618c32628d15140acc46c5c2631546c0d9abb)
(k 9 16 0x3d513879fcd321a34e1eaf0899eb0f4d881c849599287ca5a6b31a64d826c65a2c355e2564dc859a40cf91370d89aec22d9a09f22dee9b14a7aa26d3598c910d648cd87a6c8b99287b4d5e3348995e48d9a27dea7f07f57b4c66a269b5d88b2322ae6781848a549f206a569b0c4bca3c4d361a65d1a69f7a86726c2e89ba7d0d3ab4d8645c8b9759abb47c94255134888b66827e3269a9431926cd5a9131138693e9b103204ae4d92b45d0326d1acd5d85a99b352345a99a710b50ea792565628eb54f922d30d34f8ce26a950e34709f9aa4286cdceebb619130e2cd26c669a6b50f74d89e8699ecfa52c3cc907f55a445661e4350e1ed21435ee9b8987b8ee3390e631ee9aa429b66acc9093613540cf94368e77898919a7177f9210ce8b8ee6307790a349b66aec4684394f4710e27aa953c3cb643481a4426caca1d6690859d661b0f0a94f4a64d89b2da7dee2cc77147869f251d3d4ae6a7127a8693e8d21e5168e9590f089899ef474ae4a10420aac3e922f19eaa4ce19c7724a87a1c3b8b6a76984da7c4793d4f99c929212b298c366e227254368e775db0d0a043c4da62147bc4d36b30a53fcfe69ad4698cd878495a74b454cd64abc8995e5299a44ca50a6469a6af3349b2baed331b)))))
(br 89
(br 122
(k 8 11 0x81464c90c7272f78c92113e43985a6a52722e9194d5ee9d10319af79a863b34f74d8bb07b66b1c9c8ab66bde3225e7bc643e68e7bc4da69110f979ee4c44ec84908812a7218792d246272f69a644e9220ca1ef2964a4494a4a43d6a21466c94ca37a052a2647b8f9b6866a76a32509932887d4592954dc1c18f214e818d3a2758f0f9a8bb13b0f4d9212432f11ebb0b52e833abd2a11327c853b0f09587b1e32f31760cd40c3d3a4b49d544fe4b50d44d3621e610bb9f91610e1fd2a8196a9444ccd2891340a76322042061e4ca1c21e87a093225e814ec4c10e63d04c20e689cb43993b1940a55a6d5)
(br 102
(br 140
(k 8 14 0x7d48c14b51e229e674ae3629f3f63a545492520d3a20d2224434a22f14a81ec694abc4548649ec6f4ab1c9ca1e27669aaa74e3070559927154878ce431e8278c3cc944852bc43dca72771738aad222ec639bc3aaac2729da6371a991b31e826721e489ed2afd054e7264c5ca79da6613548883d4d92730c312b4fa993f51e26678d84990ea0aa634a55761b465224488a7c6d927b14a46d114a9119d9a43390648b0d8e0ca5f12b244c98296a9a9c495a6a830ab54cae1d4833242ca44f62a6c734a5452a6a3f5113252b311475064a7ea23137ba3c99a36879551a48952820e6243c838f68378a2499a364d61e714e846e562761e715491b0f64ed6d45cad0f0739886927e87a7aec8d863a36679ca1e6f071458676387b1ce1eab043c9dcfccef13493f0879f99d0730a0d2ad5)
(k 9 15 0x44d0a6a8c938a6cfd098aa2bd11b545932b09d40d25362045454140922c9548458e67ba6c5e9053c4c99aa44908bd21f491e687c853621e932c70521e8bbc48790f78b566a9d102348a2256ab8289323683d4592a938c948d91342879c8505388839e6649c4486368f929aa1416ac95522153d1e2648c947c940f1a3a6f258d8639e24ec961ef3081a1f4121ef192b566a3c44099248864c6c7bc4c8d8ce3dc3e825047b295e3251393ccd55288b2bd1b5ecc5fa892266a92b1222d4e23c4b33d888525026acb51112264865325032583878cac398ce2250a3c4b527a98b24e31b040c5440c3cce9b844d044f4cec92d63643d8e78bcc24a61206829691743de2d59a883c949ec4488b546aaac88ad441e4ac9548799945447cc6e0ec90f390a229295618e3e50f1b64a1441e1e8d9ee41c32c458e7b1e296a2606538cc4f18d92b2ee22d54d8619bcab11b98b5418e8dcdde68795653c8941d045047b3561e46de622491c1d0643c9b55bc49e8f111341928d50fe7ba064fd5333a44a09aa46e5ebb033c6eae22d1b9b98ef398995fa95))
(br 137
(k 9 15 0x2450515248b244c8914e99454932325233d21e43c9d34c7cc6e8e2a50e195ee9b0fe325522649169830922d31fa69b243f89169996c23f44c8bd3e522d311b23da623d92a99e92f43c7c951a4d1c699f28728e47bdd3613afd14a4e83265ebd122f94cb4c8d8d53f4f3a491b7c9ee9b989f435438a3d6a3245a8fa64a3d5221f1b4453a16a444c93eaa5323dc15242c6d2f4cc3c46d0a355522a71b4caec46d32c94dc34546366aa224448235432bf4f3a48fd3cc7ea0c54922ab042d047b8d9fa505aad31214c636889e6b5090aa4a08f6d38d9e6c90f3236c9236bb3891b488fe26248cbc98b55a610323d2245d76a57e9967a11b428bb325320aebb79869aedab3711b354c95d91b355a687222122658dbdd369521e4dc878d9ee141879231b1231135492bcd521232504cd661e21592153251928548c6c14f258d9212461ef315987b566a13a1529aa067ca44c947c940c7371f2a764a1e49448be68f1b106152819f28f1524e9ed23110a541892d061ed5698c902450a529ab0f9e90f12243a1f672969fbde4b41444a9937a08a5a069d356aa79cc5fa8928e28ed312abb151a3bdc69854cfdee5dc443dc9f8a99ad1d220faa927e9a9ee91649535dc6d1e16729d233f3dc274a923667a089d97c3c8baec2bd0211e7d5492f0ce47d055345d22c97e816a4e95248cd68f1b16a12a48cd63619c710e2872544a9225a9525d4084893ca94ec3de6052c55a68dd1ca3bcc0e36150552152a7152879ac3c27e87528612048322ed34aaedab19)
(br 97
(k 8 13 0x131246329d2d42a426e4a26af3496329d2d4e22329d1e6a944c844944e9530d3f89d244a9538712460e152a7819192a479a24915784347d22283d14e29d07f388fa4daa49163c14488fd5788521ed53cd5227ca95aa1c87a624d64a26cb527487a72a98684350a9b1125aaa5198884e9c432a144e89d38c64a9838529527d09acc53a717ebdc0f6a9639073547e9661e31d0723cd53a8af1fa4ad0752552274a98cb1de61fc31e0efd1ee638c76ac650640c7ebdc2a62220dfa50454cb5196ab1d5631c3f98e839fa6a9d47b9fa832227e9aa1c6b30f1196395ef310a47a44ca27c8cc4487953072b257bcd6a95)
(k 9 16 0xfd1037e9414bcd569c946391e34d3f6ac64639aa504a0c44929e6f11aaab548f110383d04888398cf0fa0cf43cc6778d25fa31c9f9534be1e63bf49998e8f07f3095231c8b78b5632464991194888c99e8278bf4106738c919a091978b55a6951e64c846512f30c99296b2f2e9113f4445a67ea0f2514a798913dc644cc350e0e6810ca9110229307a0bc43c5a65a90734c652d4f187a647ea324e8fd4665250483195196390f15334c648cc1de2f34a829c8388b4c5491152bf4648d31a664aa50e7b888b4c48a8278bf51325069c453a1d4c95489b4cc368aaf1ee46d394452a18e95798890fe3c4e65d8c2956a8891aa979940cb0333883a5e6ace4f34593741cfe25e655d8339e65dd4c5db558e952ba31d2af77e823e7f1127e90c6c1667ea4b548ca432f2224864af72729292f4c94127d2f7e8bb1e230c65176aa55a63cc53a2248490a9697a55e71904fc447d13e5da5532d314a17665979ee1e23c5221965e672652afd5789d2141946aa2d321fd4a236bd21ad33250a870be92875389212149952bdc41d3a18e7ba74f61950a3cc9f10732aed32454f3132428992166e63c6c63aa2049d4ce27f2447ca1637076489ba0f1b31c21636bb232d36aa553731)))))
(br 83
(br 122
(k 8 15 0x40c13b217989d019c714fc853af308ca7502d58790781b0c09dc661f2179ad44d93222de6af066b0c428e29b83843d86950712461ecd6a89bc85152430f27652d2187c65e6c7038a7d3a4c90f22b2b13a4e48f0f2585025d2b2715ac849b8954861ec77988144c4bd3b0f6ab4c5790d0f31e69d278f33cc861e43c794144fa1f216384c6a661c0c81c4c96c3d151059590f97c347991343e5a1e697a056a31c652066d25e8118e7952c85a6c1)
(br 140
(k 9 15 0x47af46ab1c6984461ebd222b51fac93d80f6454ba81a9af44a94a2953b2112a254a590b1de6af10f242f32452a21e22aa5d4de6af14b799fa975e95352c7ecfc1cd2b0f34c4ad3f879a6d55492d14a54c3c1e4f66a9e74b21e4e47352d111c5e623d2295095295e72163b0c839564790f6a88330c3dc4438c1c19d2a30ce2fd10f38b558ecd24219d7a4858e31c6392e1e68b12ac738af5361aa5e92a9d0fd3cd7a4aa5c5292ad326a528488f2a59e86ad2d2a90b1d8617a649ec1171b5e98ef3578b52bc6498657a547e8c30e2c98daf447907234e2324833d8449ec48a3c7161833b0c836ab1d9b310cd33873648c924d7a618648c94e4e2c783819ce2b50a99cca5a2e4225d8657a544144ba558648487242695aaa44a93d52c4ac84922bca89171b2430f2e8c31cc34a2c909170f38af490a0a4a89d254f6414951869112b212e84ec842a6370511b61a54e2c779854b344a8cd54b0c0e6c33cd2a10f10633cfce2c366b1daaff0f33252a0b58d95ef30e25a91b7e8c36ac3c8db25523f48db247f95e54c3dabe36f309d46cfd3d88d93af338c3d7b13)
(br 134
(k 8 13 0x30422d82c934c64a7a90b1c51e0612126d0b1b2d421536c18784c9371b0f943cd34db0593131826384db061eff0c95490f0551e2654db253222487939649f582af15e4b90343c87c6c87a369b428c740c78b4c389e22275111a4dc853125ef142c6c4ada64dc45074e8414e35148443bc49584ae0ad33c50b11087256068d8215e35987c1c87b555231c4158e2267d0d689a161e9b0ca8291313f2f4150a20a5d44b4d82c3)
(br 74
(k 9 14 0x242f3242a5083bf61e8a8e22bc7934ca590b0c192c7838af0718aa42c725a90c3de6ff0c37e99248426e430f242af79c4c3f5e290b343f58e43c88863c3e42f35785792ef31e6b5121799218db262631cd521e0559a9370f90bcc5a93645d3516a64c84e60e221536bd78878ad4c954c6dfe2a5211faf11c478a4226cab889648888d4464221e9311163aace26724426642c96682a58e7b24240a14329c4152c725e2246e421c5210650e2799dc461e592229f07925ca590bcc0fd66c6cd342881bf4d347869a3705222cd3890f18f2d06f63c6cd36aa45873d0f35799225c5792ef315248b262622238a5cab0e2650673895ef11569111341ce21c606a088f909e2c9668710e2651a64ba0a215113296431c9720ad390bcc9f11e3f52e6985d1a68f9691b40d1382840ce68f3547132a4587250f18d9221871b799aa19a818c945af43363683ad47988da866aaad9ac706509e63a0e669e636c3389073ccd54680651e60e9181b0c46de6bd13e79986c77e83257a45c6caf20e3f4668e70746e4646c9f24586c74d8f32d4216367e9e66ab0da731)
(k 9 14 0x3049f1a6898335224fbf44e982d361c0c14a590fd83a374b3c9153f59ac710a2269d6abe41e4f13268a8a84c9832d22666c547c99b1b4daf461864c4ccd13a6088148b0e063358e15e183133361e18266b252b8daf444e36f920a2929966b1d3632482a92f33344d9931306740863a145d48848bf4f34b9e2c354863abc818f94e922244f13cd52c30f96184c992f989b05a631c63af440c64be58240c1cd370f5ec4c7c90f1950542878c8481c4d054e820cca9d28643cca3ce0a855e9511e6879444dd0763c149fa0683bc552c30a9618d50da991aa91192a92429a9524d522c36388195563a0d0f026e375154b257acd38c943f506488fd6492179840da67ec447994b219d883be45798e40ca9295a71128a52c842a6362f4a9a2c15860a98dc15217f869b248da1ebd21ea91223f61f032226abe6263e49593587993213f59a1fa9086997487a2abc54854c6d03829032f4798d36aaa50ec309d21e69b555209969c0d8240c57a36f31218dc3d7a3e44e91b39af4488fd34d3b0364c4c1ec9ab0d8e21e64c857a48541282d554b364a31c5e88549642354857c8f946c6c4846196af913e64af6365791b484cd638cd23607430c93ce420c966c96061928b2272513a5a992f90b515592cd8dcd48d9033e6228b9179091b192f989b4c294cd6391327cf35ebf66289)))))
(k 7 12 0x4842160e6ab1c879ee6388cb1daaab10d04ec956d99929a1b1e0e4347cb3532af12179852a143c8c74a9c60e26e7f91721434f927c869f3074c90d4b5aabb20a2ae1e43d057b832a1e3ca0aa503ca966e14b057ba7e4212f0f1aaf72bc27d32bb8684bc3caf2edf21ec8790f276424ac58d3342c3dee82aac4e60a414794f8f70f32187a958ec1)))))))
(br 99
(br 92
(br 97
(br 81
(k 8 13 0x8a9533f1e2ff13a1bd4a2048732ce492895479fe05d92af4954b8409253190f1f3fcca1ac2aa7486a2a8292b2be83cfe4a7d17134616305074e9944b8969ef190a6a942e0e9537a4442e5624a8a982910d74f11bac90782a3e4e2a28ac9c9a94f1b7f82fc442fc6c32c5423e4e1125f8ac2e7ef311e4a4a723c8ca165f9f9fe23e0e1f4a6a22792052a1374d445252229506f4b9f48152aec2443cd4a811a278a0e1254a7d379050814a9193f438c1c2f92541ca70b3ecb4c14b8c10bd91a8642c52aee4e8f91c4451260a4a6b1056893a4a9113c4fd42d4a12e78c65075e97cf29f0ff4485f23c1e3354498c0be47aee0e78a4a9b3c88f89e2f98c2f9c425b398f96113a2f8cf397fa6cca45491a2a8daa48da1a8a983272724fe2a9287fa7f3930656455eb0b1224a8be2569fa1b0b47c1cde75)
(br 96
(k 7 10 0x4a52587a6c8da2287a9c26d4a3a8959d64a9f0892454e2944e6528f92987a35364a4859d4a18ea830ea790ea2949ca868db450794a353ef709710b3aa3d4a0de8f24e7b21a7f1252530d93a0d3a27483a5c359064360e06b93ca4359273ad05a29f0ce1e53e41a6d1b05)
(k 9 14 0x1227f0b153d0c549e3192331f14a929154394314b19588b6a869b0d6a909748907194ac3c3d52e13a3d51a27e6f48a1ea70be87a6c3a8f11e64a235ea9f7b837a444ea0c4893946a6c9f93a2465a971274e51a2752e9f82854c44831d44b8de911063a9235911a2361e2549d41922b11259389b49e5614f279cc14f70711a444929e53622b0b0fe46c6d2514a46a17114a9194b4a53d44ee5b1514a7a88d8ac6c05537c2c4192f1910e8d4a94b1104ea0c4a8aa919d91b12a5ecb4551e6b3255893f083a0c9c4553f468792093f47d1949d06294589a2488959cc56bf1b2331111511b39af9398c8b783caee929fcb6161cc910710eb4d495236324b2b075a6a4abb11b2761b3993c1e0a8f1364f92e1950e588494da5992583a0c92a7dee25c4ba345992e13c6f83a0c2360e9f828a512eb114f4d966951364fd2f0527e25683a742634b4153a9b8fa0c4953a52841a5d622c458af52a25a4ece49a8b14aa2b4f1364a9650f0f3d8839a29522a9289d13a971e468d661e255065dac44e9395893f88883a344fa55a305478549370f1a208354c44d19fc144e84d93f53c8e7211b074f8b3494a587bdccefd10b3fd0f4b9191132526a929c53e4444f8f17fc643d4f70f5393f0ea1d51546a7c93a9e879153d43ad667ea92322a64a43cf69d43846e832523692c448dc6417e7e7f8b32a61e7b0aa8d8f28f4a84ea0c4551aa721e9fa1c0e359929154964e455197f911495159fa5c98a2249e321e43cd664a25c8d46e2a8f589294942172b9fc54466be4188720d525393f5dc6c5483d91e9d2889ca9b19495222321f4959ca3d6225ca568c9e0af3)))
(br 79
(br 81
(k 9 14 0x22cd2a51123da540bf594b616549d442c85abe7ea78968f695092929f64e2468598242d4a8129892c9cb3bfc2a5fe93a9449e16c135854a1639879aa4fda791b274a3a172d93a9445e4e49e16c1478752748b1272a88292792914555e8acc3496a2f3526b0b2a4ea912164442a8c3193c62e3f445d230b96a54344712a892465073cd392168ca4f25489f4be6f11260881a4f712ecd61fa41c79c669b270c23990793c2c39a06414d193c8c1234d93892c9e16bb2f907274ad083954bebd3897124a60a44ff282788a58c9491227fc360e7a9a220a92c9c78a07075e97cc62670b048d7e8b230c242d773f02fa4b4591c7c5c4bf170f1b8976267197984abc4bb91d3ca89078590514b19798a55d84aa6b674164727239e42256ba6a4a4966220e82d3479aa325409a21d49d608792467fcb47f8f14b63e4b4f144cd4799824a5253c9e220e7520ebd9687b3060b273888920e44e0c20a7ac7e2e1568e7b17a254309f49d82873455272ac8c2764e49cfa8bbce3222a872f460c14c18be1e461154f621d1260c5c8a94f8282fc7d7b2327e3064ef37e92341d151112832544ab4bd20e0c22dca63617c892a9ee54441cc341155a7c467e7554a0c92911aa9254452782a321fa41d254461695107495527e92b3f52541e167d96899a4f233cd0b1c4359075e9514955a6327e47d474fe8a17a5f4964ea7bf4f21e440a958297)
(br 121
(k 8 13 0x9a94e85cc49595b292aa5155598c447f8f18b9552b54b1922e8390798871174566665386d859ecbb93c948c91956845cf69d12ead9288b20cad2362a07b22552831e456a34ea12e3c9ed4a0859f516971ea3c62a578aaa82a98da0c79aca1c3c9e243d4f49c2a9ae3225c793c5fa3c455274939e61624a8ad04f115e4ccff13aa6c9c4c69a4ed2cab1915e8d29e939272bbf5061e43391e8d5da5411729a748ca2d2e1fb3146493bd42edea564bb93c94f246429b192b30793c9449d317e8ff46caf8cc5425d158cbd506b11fa4b8fd52894bf5824ac91a36d10a98dbd47e8a941d3e7e2db114950b46423333a7c560e525414e48d94f8acd41066b29cbb8dc65fe41c68a4a5d12e17c972ea0c3d49ca9b1929aacc95227b0c2a748d41b064f05)
(k 9 15 0x51482bfca70389fab14152e53162828fd2b50e1e44b4f683a5c2c60ef1b190721c60c15fe6316223e0a2c5054b911222a1ab4c121638c1c1ed4a2955afd3c8ad30507469cc7b8ad4a81ec6792c1c3c5033dc4491829f113a9cd033da54788f149478bf481c44f61846320a7340d82a529a91839a06789d60e60898a22592069552ab4f240d5348c8aa0a266a9a4705839c451dee82a3c1e54aad23646e5240c637b927216a99cd0348e0ac146a6c5888d08d4a9078299dfa08d4a9b4b120f0547aec50d539f82c57b539892528af7918554db1b2c62a828bd2c43abdc8b87da987fce4a949e462752f05839251198fa5431ac44ce3293c144957a3a89d159549d50e275620aabd21d174c49b4a91982c444957a2471f1123e93b47439155885ea468bc7c4dd1d2a162689f4952760afd3d9593dc45c541d4f249cf54153a7b1ea4ad193d5ee6d0bd45d621b5ee0e654d4e0b074783fd114c6868ba5494a46f70c6b10ea1fabd22278c5d2a2754311588c6d0e45c877ba244e92a1a4715888ba560e970f21527527445e6a928989e32726cea79a582a9e52a27479589ed5a1d48ba4a51450eab11494ea45deaf713a1a31b2470746c158283)))
(br 88
(br 121
(k 8 13 0x1254540a791ce60a0af91cec479392bcf74f287318888f07a97cff4595f438aa3488a622bc25c8b21c732927b7ac3e4a1eb0f10f3f0f647abe2b0b13982847d34ad46c41abe2a15195a928f1762f5464151f3f0f6af92c9c53e46958b0cae2a53cd109728d0b23e7f2b9c8ad24f2b92857a7f0b155a7c6c12b552367f1598bf42448ba1d4629f3345c46c9ca9a9d2faa213b5d82c9d1e4cd1511e4090e3e906234f72745d5e4cca08a525e66f52ab3b097274af4194745c7a94a4a8ab4d3dc9e1e25c9da56a091598ab45d24e8a9c43d82d9ed1a22c9d38ce5ff19)
(k 9 16 0x8b1fe273073788ba0d669d21e235764190f20cbb83a5c3984a93b0b599170cb0b14f37bf40fd59cee7e3f63e415fe8b25c3f5670f2c891a17254e4b30974ac452250c9f90547e462562f1915e09d9cc648d8b9057fc1c4b83ec153a27487a5d2afd419ec7a8fd4aa2a245662442326f87922b32ec273053e91a3d493a069cc153a1848a91a8705d4e9ed2a838b8829cc14d454de95294e70f09537a444a82ca55164e887a752eb32ee168f22e13a276764ed27919bc415153ea1c8aa0e4543e93b059cbfce213b1710513f68c54fa877e8494fa414ca6f07bcfc32ce4df1711524b274d4de550ca47c27f199da624e64e6f91892c650726a6524af58b98c8392e256839ea9d1f4de12e59a053532c2d2249c294df170328fa913791f0b093d7c8ad3d3f3e85f52a1c1c50eff5da8c5189fa1e8f9ed15418439fc0e68b21dee1ec22a4729e7ea341e762951514e2449d419464e1fa3f4faa3236bba79be46039944df771334b91f43ce678d8c0f2734791526a73379333c447c54c73b21c1fcc643aec11c9acfcde26a6347a8e1615348d1641d0624f2513a27cec9da2d466f0e64964e25c4b91ea326a7888d8aa2e766308b8a8834b88b52a1c23cf252d3a2753f5448fc95460df191e49ca0e8d24a47bc5167b8b89cc34237234589722c875192341d07191430fe48c6d0646d462346112a469bc7145c55fead))
(br 94
(k 9 14 0x14e8b1fe9b1161bc8709537d4d06fd11941a2e85a3c22dfe2961620d2311941936ff0ae1cd370b4a92342dee11578d94549234dd044dc2d0ead11f43dfa47c4dc3e2223caf43d1f56821f198895a2b5fa73056a5aa9438a7152afa588cc460a838b91f0837e92213641bf623051474d94e3795ecd918752229119b0f10f2be96ad859ec3f53f47d06465224451547d5a23f411064c55a20ea927e4e94e7bc66826f127418be20c5f29e7e49cfd26d5e8f9ee46262ad0ea56a1c04ebf4de8310eadb295c53d19419190f18c953074891f9593f47caf569ee2e20cad107418f122b3156d95fe24a6526c2f91f2b232839114952e911317e9e27f87b5791ead85a8c539193f52e15e4ec644ba62fd4a8a91fa54abd9a13b1944441d528c8319764f418290b1c4378d20d3317ea169510b9f9197fc1457b351625ca72bc4793f8588f2a93121e9fa9ef17ea5423d5222247aa55ecd054abe6613a57d064e49d0b2229d092d051147aa454a16af9fc14f61fb31262a6c64788f18ca6245d151064c4973cc64af6508e2f9273f55e20c472bc5f9f9ec4fd528c856c54a791e29d5e4ec664f411112e83d97d5e47c2d46f3)
(k 9 15 0x5d895599bc1764dbc51a871ee46836a350e1d43461e445399fa1c41cd1398819cc144fd179ca1e1ce56f785a3c7fa163f49cc2e0a4db044a5fe858bb26c45936ff10b39878bfe466f4a89dc8c55cde47c2c9b7b87bd950b0a1d74a34128221e479451a85c4422c8a22c9b4abc4445190ca46d0c59e2b0b45b450ead0ea42c9b8795a1433f6761d6171123285b442b62e3abc4a78fd0eb0b8fa1e2b5fe9b26221efd2a50b889e2b34a84d953110ca2b265234cf390677e93b42e230f079889e268ab50e4441830b3984d8b2fd91cac858ea444fd33ce60a7b0a9a08a93a95a26c2b633410bba08753d97c9da7ea7888d3d5215b3f7e8bb1a24aab64e6f918bb15a7b06f9c86b23d5a21d77658b8ad15a550872057656c640cf4d959766095d56881103410ce4b9ee729b2c246e821ad419caa5fe2a4870812a67243bfc5492a5f23c409526f0de22a939bda2ad06f21e7e18d397faee16a313f43cff4588597c9721ea73d82167b234be464fd15b0b37811b3978c65fe8b0de43cff3da5c6889f9170b78a3d2a4651134449eb2f11e26885f23e228d1494e61e08978c5511115accc67f0b4388f09cbfd1617cff6091e8d11f0b24ea78fd49d0b9f92729a68a73197f9ee0a263271e2a7a62fd08b3791e7fc647e847938fd49cbe13b35c65fe7b24e9f888a629ccfcbe4ad3f47c2d46f3)))))
(br 104
(br 97
(br 74
(k 8 13 0x11f55c6442e7e57c548c8d38aa7c42d159faec408ea5894d129308db39529761c48f1ec7b9bc8aa7cbb519291770542c6c5795610f5590f549ec8f4188faac4691ea54f89f23caca622f8ab66cfd0f5dc445793e0f29f5d8478af1fc64839d84895e5dc644b97641aa44f952519768d94838ca5153a84ed4657a4454a0c9392742e2a96a7c4f82fcfd4649d1ebb82c1c49c4b67e8ac3c348fa5495f052ad062ad3e23687d0466ce41ed9a98aac98a2aaf3a91b43c3a94182c1d76fd2622960a19b430aad64cd9fc2c4c656fd888b3a762ee0e5354b278c84494b2716527e0a22447a96173f24eff908a323c378be2951f4715c3d94a549fc36aee362a47ea164b4975888725d5225d773f232549295dc1c464d32228ca430b47a961ef3)
(br 65
(k 7 12 0xab222799196690724687bf5ee1eaf311b445e6cd5587bc1d113f55e9d1e63d8889fa790f369a152e41cf3263114d43e8fd28890b347d4c5e68520e4d636f54eac43368e7b87abdc4a5ea3dcea27e0a718383ec5449d2b4b4fa1ed1b051d5fa0899099a552427510f90bd4358ff057991b3cc6b27679ac41fcbb8d9e627e0f052467e9238d9394a52327e0ef742aa411b2111b055595ec1)
(k 9 17 0x8913e851762253f073f42acb32bd224fb0441e32908ff27e36f30852248d8588d3397622418c8d34ca94fa141635f469a68f8d8518a54fc2c4e53e8d11242976234979caa60e152752edfa08f28c8d859a73913122a898591f225a69f60885c851927f1b798839e73b1073f6321523dd1b07949390a521616f390cfc14a42cec1f54a4291ac113f52bce422945291ac128e2a4b39da16530f07f1f53a176a30de3ca7d0a468519828d1ee5da8e854d9391fcbb51d1f1b1e6609153061e25c79a7c4f976afa8c3f92eb30cd4e88dbcd6234c9cc2d4a8f9f89f15246a16a30b185a3e0f2bb697c8c8a58a919454ce5d8a3093a328f6683e9129f51a9447882a3d76b112e1764fa8d1a1129f42aa60e07d4fc7d0f0da468cd3a8f74287523e95c14faa97e89fa8c8f21e8ca5c9f96627c1eb2d4160e8d25cfa43c87c8512a902244793e8d9fc86163fd278c88f3346b87a95e63dcaf09d23642ab13a1951aa30469464227c85bcd46a560d2459827dee82a94a94d8b329a8285f1febe9b1ee3c8a582a7e3625c7ba7e0e0b366a741ce168da2220b1b2871166a948391121c8da0e6387976b14784baa4a512e2953e7d0873355255a248591b153113facc0fe93b354a26290bd49724293a36a558a3de6234579e4216b326d2246885a3c9b52c14879665789b4fbdd83371074b9195195610546aac46a8d82194f51ee0cb113cd9ab313e154f59099aab4e87aa5c4e883bd51e41d2f0f13f11f07518794b52ebb24241e32aa896a5e0a4b5217abcd6243c7e8ff79d6c20af34893e5183aa0afd20af34bcfc216368889d25dfb2301f60a42a8c9f378cd07521a5b054bc1d5271)))
(br 82
(br 74
(k 8 11 0x558ab4ed531123c859363fda626ca92aa33c2d56991398b9398593f15246a171f0818595246ce5562ac5055606b578652faae17394890b272d34fa8c2d8aa4b52e24e5d5399da3da619a9390b9d9bd46085cb4e65489d9ff194b9ec9cb4d620557f88dbfe327b21e19dfe43e228d12166a4e4fd27378f549e1f0b55bcc46d360abaa9564e1e70f46d176983ce7658dfe6146885984550c2554ab3b88869a4ef33fc3289978c2c859fe3fde677037c2c8d30aae421272aa444b9294ed171a6f3399a491a164a5fe5d5439d8d38b8d31fe8b798ff1dc859bd56618c8a32bc9d9fe8b10b26c85aadfe6745c3fca3328ff55d0c9d87b7fa36a1b4e2aad)
(k 9 14 0x4fa8c858a34f9e6d309f51a244588b51898c2d1943ab4608578df0b3fe724f86f25c9f798ab2629cc2c2ad2245c6422dfe4e616d31073793e8d569ac7f8ff2aca3a38ab0de57c2c468cd55bfe7223633521a1aae1e43de6771e64e61610f0b69acc2be46858f98b91524f2342c939f3174f91942cb1216b321624e44c8d0b4fa8e0e43c42ca3212164fa8d824844fc1c6991a4f9631713e4ed631913f909ea9d92193c2c28d82588cd28d122173f12146516ff0b17f90b3dc3cee24298a5b0b59935e74922a48d3b8c855cfc7aa4e9f2422367e67858ab1468d1567fc642ac9f51c9cd38d842d2249d0b4fa8e0e2aca349c51c2c147398593ed3609314847fc6443d174fe5a4fe430b162d37991710e7ac2c8ca1649e2e9f03dc2c9f51b042c6161279187d2248d85a7d47070c1908c12c64e2c5a60ff459a6b18c8f510f90a333b0c190a5b2785bce92277191219fa4f0b0d342c8d33c5c599467f8cd28d5611aa334d3f1b2162731713f0b51c1c42c47c5e7245e56216b312b4ccf6ab0f621d1f3b8793f11136559057f921157330f747b4c9c9224fa8e16c113f85921216a3415824c5394851110b1934d6227e2433f9cc2d66f3b697c21d3b56a86444c1262ad8590510b56a1c569829f4d8a910e16331334df0b598b110b60a222b5629f10a0eb3b47a1da6136cd30448ab55615b0f4449f04cd665a88c2c54a4e85c14599a6b111e42d5625b0b59b35e737))
(br 85
(br 102
(k 8 12 0x8291a7522a43df29b1f21fe7b829554fc2ad3cff8aa0c17d1a8aa54b69061d441cfc42e7e8ac3d2a2da7521e1f285cdcea9b20a5b62a831234fcaf97d1a13f2faec47ec69899e16954cc445d93f47c3891b3914123e2fc2e729127ebb4a87cc6c2ea725f2bc91a2a2be3617e233f41a8c38906115339066d22a918f64b9d441a35522067523e22b1f3aa1e9b05f9fa1e43c2a8bf3f8aa0d32046c7ec7392060cf1f3989f95e8fd5646750af17e7e832ec8a93f9c8e70f4abf49f882cfc9fbfe428894f3fe3629e8d12796a5e1e3fc9fa422a34f3fe470508da7c449ac3d060e245cfe85a748ba1687a456611aff07b379fe4d4fd27298a34bf1705f9fc444d490d0cfd3d84867e969c52f0f036a1c4466256e725f9fc2d2af3)
(k 9 15 0x2f8894e8a68e25f1194fa17394aa8c44a8a43d1942d2a29a9582bcc4fcf34b91b455f2ad032a1b454554682b04878954f84ac6d3225cf9454955691523e4fc15824f46088acdd5b2109bbf51146d3e0cefd13e33a64ad8fa56629b1067e83bc153226505608993f4196721fa8393a8d3a24e9f2630b09f9389f19e62fd12741939039358392fc2d221e449cd6894fa8d2aaf0be3890541854a2a9b4a88d11a871f2a2a2a9107b3e51599a468d88c9e27b058ce66af9456867122a244677c8f68d8155227b0ca3a8aaf945686832364cce650de24b82a923438aa555a216892744dab4a2a342373346c158221e8710f78a824c51a9512743d1b4ac645693a08746d14ca234874d4ea51498ab7352a83d90531112554ac841525520d1a49d1b0ab214ac15e6ff0af12a5491a5f8b90b13a42d2b1f9c8b30b111a952a5ff1b42c9395126a85a4e5f968892cc4a91a5f90c5c2a4714b9662a444a34b390c3de64149383fd049b90a7582f5))
(br 88
(k 8 13 0xd320a8b8fd28d0e274f6830d320d053e92a9f13e34cbb22a454fa834c89f13e4152abb1324a90d42a2a2a2a0a143e9c60a838381450a8a9c44560e43a544b8874aaec455164bb4ca1a0e46c8ac1cd2215153e90e8356897041c9eca852369ca62950be464a93d92e464d31a67b26234a5d2b21083429214a923484fb0579bfc1522a4f631a0cbb478bb519fe0bea30a93d8be834f87fa0c7faec4c52d10b275185d9467d11e38a14f24b91710b0541a7e0e08f1ecb325e2e1665d1514b9c61f2d22e1fc8d27e3731054cfcf643c236a3174b9672179bd4274978788523c1be160e26f23e2e11f1721691cfd0ea30fe4391e995d88ac4482a2afd27e1331b41c46e9e9fa8cde28d5f231321331583bfd06216a188d909fa8508f8ba1e46e6227e7b2cc8ba5e42f511ba093712eff11a54a473f9095142d2796c15e6cd)
(k 9 13 0x12ead07cab50e3ce0abb08d4b9f22f90b3e48597d7620d173cd0b60a8c4555a2ed1f918ad304519ee4acc6169b11a07538c152e25482a444abcd464d9150be10c7b37c8c8390f3dbcd063cd0b0be419bc858df3f5db34244ad1526f0be54a927b91854acc9ca6e4ab4e2e22a9c9d41965a8aa44ad1472724255515489554555a3dceb310ea87b34329158795a4d9461133969a5616af041c15e612a7b4d88ab4c4382aa2a8738a2c7ca2a9b0f67c91525c26cf27b9090e830553d898bc62a95568ad2544aa6c3d95a4ab4d5e26c83a0c25cf9454e222a7cc6d074188341d2aad5dbfc1ee832555a042c6d392f982a303ce0a3c9f4be1e6974aaec2471b54879569829b938d32428aa0a8341c2244b912839086b20e0af3017d330508d1e4e6958390525c8297c4ba55e6bb11910e8b09cc5642d31f260a6ce249d2346d1511979a0e970f21d454915a1954d67b419434641a52e830f639b4c535a69b4aab5fe14643c96c9de6970419eca38d87d20c8921e82a5de62351711b293dc418ea4a48342c160ea91e68bb05ea2b456891a64c112aad3ca6c0be6f3e95a0de3c97d2308e1226f1e4bf0b4aa8c0f651a751228cfd3e8a33f52a56b4c267113f4ea154753d53a113172754608a48d0e1a4611e62e262f73a9ed5a3f449ceaad60a0d5e9f)))))
(br 86
(br 127
(br 74
(k 9 14 0x6507b3cca48a9124b90b558a1d75532a77152c6434e7e8388d3243494ad38a879a5c55687152aa9cc1c21d7648d39459a6a58cac48391b528a5489ea1a4f5156a511246c3999d4a9114ab18c90b2c42c4872ae16910ab42cb15290b21d23192a649e0e465e669a86f58ad0419d433561a28cf3274af13ed31e60c35d5793a759393f1065d90e5592442a2c49cbbac8d350e978d233398d8d32868b11a859a622c9db4c54d1707b796d1175da1d2c559621330750e16439534fcaf08b388a385c1d4310f1b272d34691b1e6a1a2c26e7645b4d93598acc44f555839271e669ca48592734de6234571ec87a1cc62a554f327aaac1c42d5607ba1d5562914c49d92ba1a6294834e2e5598672a58cbc4ac88c9934d4fd2323315232d3348af4fc8bb4c519165789945da7159888aa35ea0a68b28c2350b45aad17047859361851a6734d4a26cd3214a908d9aa32549a68923269a96360aa348978b8afa34d352cf449c3c8eed3ac93f8bcc4989ea348f21a57652c65e721)
(br 83
(k 8 12 0x32452a443d92e7c9c487a32f11f23e60e79a1e21636465e221a3c6330713531c6c304a53c4c63dd0c948a58cbce96790f5214670f67307b8cd4c8cc8e722ec449357ca0c9aa33238d81e66a93cc4939179a94b3d0f2152551a66a49d4b4ee2a27dea52c65e72110746d164e50711545d0ce61e493a2b070919f93f8ad0c42a2b1b41898c5443cf28d91b45517191199da82116a59ec85e6b10a27888aa44f1468a91bc8b0631564e8ca24909e28d64898982216426903895d0a50e2af95e9194552108b8ca869a9c43786f3ea3562a3)
(br 65
(k 9 15 0x244355227b0918ca2422d3e5ea5c4cd2783917a1be47c9aa3e6821f32746c435325e93e49d4346df34b988f917a6ac65e2790e6465524b919a0915464043a1d662a8d504d505499e720559ad563645686f9489331f33f46c27f438a9153e637591e6a191b6a91b7cd2e624a42be87150a96ac65e287054c6c9794a3226b1b7c95517b1921a8d2aaf98a88caac8aa344362ad521a454f5a1a7a456aaf94885485dd55f31b1358dc64465527cc5682504b28e2ae91586b248ca2a27669b2af49aa1a8d23221a469d64e1c68669a7c8c843c566a34e1ad52862bea1ce54b8d87adae4ef99885560f291ab191527cc55e2a31271eb1b0878dcd5f24d4698f52b30793cc469ce61a24486a15353543cd2ef58c88710e912323126a245f31b1ea38a2c98992d38aac41367bb6a324c45dc66ca08d44d7d2734e8a4666a2648d22c3488d464fa51cfc5493e46abc4685d2d699a8d3e4c562d38a8753e47c912ab7a9192be8c8f94dd9411a89af9a74527a1a6321235da3663350ab449357cbd6360aa214d2a28fb3d1128a88b8a28d9a8759388b4eda7312ea1a66a52d3b8a94152d3b7ac65e721)
(k 9 14 0x7aca5192173108d359193e52243c6ac65e33d1f28590b564a21e68d42c46e62f948a1c46c8dbe66248cf31cc4bb4c9eaaaaea6a8b8cac48591a1827311a43aec3c6168c891a1c589cd1a8b9c821cc68d2a6361ec52a5c224a69f22da613f192a43d8ab3b8ab27cd68d0f64b93ed379c84698e64593e26a7b3e47ca7d364648dcc43ce3650d17152c2988f14c686f943893a368acc421515458e6455a7395890718283ca483c64a297a194753d6ba46e6a49e1b310f555652594f510b8fa37559c92747caac6e6af91f24e6162c4c921a555f28d358bd3e53715518a2a348a9830b0cf3522ad322a60c35191567c845b4e2a49cd3a288bbce6b3112e4f919558f346bd434e2a4c54f7c8f560a6e4211aab1169f1aa9709f9890f49df213e73a59e41a47334cf34b8aca8b0b2642666b9c9e68d55853116609cc1d6728db4c35bcd3f21132182698f2734f87b1824eda6734b890a729a9cd16b1099a873945833a37333591b50c4a515a1ccc1325556251324659ca2ca646d292371546445d1a8cc85e687ad8798f62167a51ca42b9e215cf14b851962853560f192364d4a9a18f146ca5ace8b7985d917355888d2a5471509b9a83d465439e221e2a8b24e8aa523ca6e8649c58ccb39454e626b27065236731b139aa9394a6871551be44b9f20aba3517159993f3e49fc55461d4f511b156989909b69ce4a914b51be6362ac9f13e9b2ae8d608d32328b1165588abc53e7b3041cc8e4cc589ccee9779c86da71))))
(br 122
(br 85
(k 8 16 0x4847cc6d0b2431723285bdc518a31f31b588a33ce432721a8b895236b14864e2c491122718cd3c45d1546c57d4e41c9d6250d53206304ce456868dd7cf349c19e763ce6e1ce8646d43a7c5e421ccb30ce6a9318bc0dee7f0973e48990886a168ca634710f1749c3f8f28925c939438bbe4e245d4f49c970aa9c479a1be5621e486a2a858798b9c4388f29b60a7c998712324cd03a0a452a282859aa7ca448ba162ab397c9c4c151898a332724b032331b23715589170a9cc60735465ee29ea0be460d4d154651790c7c266f91437cd44e225c911432a937414a8999cc891664d63254c85ace7291305ee1f3354542cc85d052a2ce6b25122399063cd2e8a96719589271e46322a7c943439c4a19e61f28ad0cf34394a8d2761c4511e6a6a1a6e430f)
(k 9 15 0x49d434642888d23e879ec47d46f938b248c890c0d274550fa1ac43dd3f49e1a8c92713558c661ed52424864e486324c45188f2be872146812e871ec1e52e53cf691a8d2c52aa298bddaa11ea30c17b871305466f06aa8d127c8d559a1d924c4144733de6335018d06979a8bb40cf749e622a29adfd43909e49388f318b343b2420d3714a3da2b439088308741c6c8ac1e628d14628c83318459cca318d4a50c8fa1e7323e9fa8c4fe4a833d92559c6563171314deba4c43cc95f25643a90f414a87ccd53949421ce3191462450e11e51235ef316a8f707b1be629511e254713788bc955ea36488f1334b8fc2551f3b11f1721e3f87ca6b254798c49e624647bcc5aa24f3109598c560e22a93be44a9f243e6a733de4a6f16623292c3d15a18f724a8f24b0f99a1d630b1a62563228c46a566242d1913185a0e25633270b3a8a3298c6c21e82256330f6a8871313064e4c4c18b8870c2af9fa8c46d271a69fc5662956491746c87a4e5052b2513f2352a43d2724f3fa0c5423e4e50425c8399d761f195889dc6487b4cb2861b0a342367e2868f4fe2e4ec41c9c93a1c8a9ce1eb190bcc4187b4cc09ea98da0c8da2a3cbcce211aa0984455a671097505a7674a88cc9d072328aa0e8f860d454193c2c454c24c44bd44e249d831751892a7245d3f41e5221d4d8c91271044a0c8cb4ea64acd38591942c41c5c47907473dcc485a2ec17b8a326a46e6292a32398839398c12e7141a16870f912f350691cd2721d07313c8454e6c164820cf70f49e331724e92a2a2670f107278cbcd625c4206892951530682754a49f87b28cf21068d8d8439e47c94a8aa36871724e8c81ccd653d061e0f653974a1c644b94a8d8bbce429f))
(br 87
(br 79
(k 8 12 0x24a7911252a5492a8c456869283cc95e60ea2aa0d253d885c95f321044a55464e5234188aa0de6f124a4947541b04908c128685a468b34e6e3cc1e6a2184793c4ea7b117788f345e421e6551a6549d6228910d2a293c84aa484eac1418358eaa926454936859844d923484aa790a934e2224ef342c3cb4e423f4a934de2891e2484f269a9420c9b3cb064b450f38588b8a9a614c7ca2a9b34e6e484f73cc3c912a30f29b0c990b4e4a14a7922491a6c184fe14d12d34a8bd2668abcd170f2309ec7e8d33f57a3de4626715286acc9cacc1de634c939e28a9562e892868ba4a4862a52cf7484eac13e50731)
(k 9 14 0x28c939fa469224cd522a4fd2351247d33034c864f438a88d24a88aa5f2830c95491f7eacc9088d7b92a255661fa95418950d2939fabd2354649493a9c4185ebf49b929272f54ea309cc9d061534521a8cc9d4f2110626b311e34553a4af73d8468a24d2547e91a3f64aa30ca2a592b324e23493aa6662a4fd8f9ee8343c8c14a955196641c3e5467bb25062344492127a98a554ad311aa353846a4aa30a97ca0c2a5f2b3438fd4648d12254a3e831a634d32464d352c943c90651a9cf71722a10ea511b45908a38c83ba8c91a2ef71466f14659a1e620a5a1966879b8f91173291e1bd1222cf32108f9ee424ec8f889939d51751b244d9460f7484ca9b11ed33daf42cc79908399e5ee991461326559a1e4a41c51a2478acc5064a909113c5218ca94698a551c9c5997a22ea35282e3598a9a659a64de09932acd0f314ac2c399462350b438468b32946531216698a54c54546c84f641d1746451c544664e8bc84244691ed460f634a3ca990af50643c3dc9c93a2e5ea8c9ea6287919454a52327b93c854e0f6c9294859a6bd0915ea8c45d0f49e6a1ed0b54a1c42d318b87f0f6a99f89917a4ca242249d23d924c9eca593c864a20e5562a59c44aca7af1107469158589fc2d176990b59cc43c6b242e0e262fd12298b4d12bd2322350b8892578a423c451c864e3f4d320e8bd4c20e8ba18a78ba349fa2f0b98a952af3))
(br 82
(br 147
(k 8 14 0x78d547ccc5192068b8b128df32512a5389b28c8f8feab92c8490883a068bca5191e7214a94341c98a3290bcd4e28c4c5f245e427f10b90c3c9f2431f929e42564612a92cc44c5254552af11154aa4b217993941d21119a0a6290a54a0a432551cfc7c8a32ad23a09230f2438ab2ed2af306f4aa8e62254f958c6c1f30f11b21559217985e9f32524a3cd4f213c9624848ba164fc9546c112e2428d9bd4e25c4652a1ee428f095484de4861ea77980df2590a3e163044abc44aac4539194c4b13c52a254b192d1d3ed3)
(br 157
(k 9 15 0x4848750c9886f087b0a3e430b22a1ec6f90b4c878bd5196222cb10dea321c219a68f90c64819fa27afd29a9ec3d4b23f4588843c3e52262b18a81bc8f1fe2279d7c4788aaacff4334e433713f908f9484ab21ca32ce162f5fa6994342c21c43d0cd39b9ee163199fc84fe3e443c841ccb3339470b1625ebf45e90b1ee42d38f8b11a6f71464390b7baf485be469843c7cf785a332147c9481a1e40c8cc3cf21faab34dee1fa8c98c87bccd35890f07f559e75f1173fa1f4310f79b4c558d33cd631990a9c356521fb114867a26d071e6478c87321c43ada6aa6c58bf43c8613c4ce8b9ab1934e3e1a6730589ccaa489ec589228747858bf4488f319166166f169c5c698af0b13659a1c9f9fa11b3f8aa42f33f8f309999d318aa42454553de4b0b1e62cca39f9153c455984ce5d62f191238893f2c4f1928a0984f12c6324fc39946f798bf44661628c78acca78bb4cde95)
(k 8 13 0x2427cd7c23f2345d17191e6d324221e7e485ee4863f0b06f11ef327d627b879a2eb1156f70d38bc86c63dcfd1e6d3a7915484f9115afa3448d62fd27f0b43869c5c4d91a2b33f85a1c859a6b10d34f8d555a16f726cdc1374727ef342e9634d0b7b83c5a71728650dee194d38fc2e432509f699232ac8d9fa90bcc79a2ed3b18f327c3f490b4d3e791e63cda6b12465591913ed38bbdce61571f090be4f29f4da9c4d892b4e2e4391526d190599366133bf4d555899a364fdfa469a6f3122244e64cd2158c79cfcf72590f0b47919162fd21c6988d43c5c4c82a9ce2e26cae47c59cfd0f0b0aca2e4baf8879f91b3f515a7bccfe1e68b041e476f35490a7f1745c644dea6798f791bf40ab258bb4c41ec6698a37b8879fc2cde1e68c9477e878d8e16a31033ca6c47cc21cc923c47992b4d3e95)))
(k 9 14 0x42c7b24a8abe486a4a8a925455f2870f39e8699bd0b1a642d1e7b4a8970f623d3fa1a3683439191ec4ad050b3e48b9e685c9546bd13f23e4a48d0b26292bcc859e6875d8479eda60ae2ea4a7b27e8fa1d46d5048d174191753cd4d51a695869238c8a1a0cf31f31b262c18a89d1473f1466990e14623d06c125cc623cf71706f519a70b0479ee2e0f6419fe7ef392ac49aa2a1ab0d2831546421cd6164f613d0627683378ff2509e1c4434f68a9827ca0cdea308925cae1c50e43cf62328aa176f21ad537a56ce49487b549d94d8791f4fe4a7b11ba09aa8921e86a4ac124a29c71071a8955aaf99e8929f23047cc6e2a28c8386860ce4a898325859bca1925799153e5067f236496171f1f225c9abe6a260c3eb2ab132324d53d891a1737438859aaf75587bc2d1e3e4d53dc919f23ddaa8712a1aa95a59392544cc96430b11b6a91546eb224b0b909eeab8f8792541e54e1d52a85bdc34c254f2752b290c963e1e68e50d0b103bfd1dee7b042c6d03216f143a424cd2110b1b28f033cbe43ca422ac55c95eec14f89d20c7925d1507186be42547c9c4f143c8c1ed213c90f48d0e18221d1f255188ac3c919fd2b0b22a4b87b488793e4c10f93061f432a23ca368fb567a1f30f12550e1f5146cc1ac828c94494a2515253cb043e4ff4390aac3c84192b4712a90aac51d061c5575146cd30a7919510ea92cc68e793d88724b211ab510e31b11b98a6a21ab69c5aa42c7b929e5f2121a28f94864a7960a7e4e9b)))))
(br 89
(br 122
(k 9 18 0x47c17c2f994409be7e8f82f92b3f47d930b1053de164ed4734c9ca1e7bc2d0e45d0b64813a639a83d91c969ccf754818ec63990f0f3de33170912ee5a9988713b5f879337bc2d6219a811924650b87ac58647c8fc2c2ec9185832a44bb589931751c942156208342ac442b24fe4845d88f13d2fa1506b11254794f21d0ac95491921e9b2a5170a9a790f4dd4c4399af929e43ac556274b1025507531ee53d7c4a963478c84094a58d7c58d1cc93f89d254c94d895a1f2119241ac5528561c6c4b5623249e87392a5ab1548f724aa32544e5464a9bc1be565dac4519362be4a27e7b1399f9bd2ac985925254a884ed92b142aa44a99212d47a56570b61c1c1054ec6d861ee91324244c942ac62e3dc828a3c3deeab4d9a63dc43deeab1ee4948951b2464a1e0bf2b43d3a1bcc93eac616c110e4e87f1930b34d2a152cd28834d0ea523269a82953090f23e8d843aa61e8cb0c5192d4959a4b52b0b2a29a866d465a8cc5d0211f9c9930b6091f43c4661eab15192a6207f4ab266a4d4a9968832ec538f70f8cc5c21e32928bb969194961f0b58b5414a619627f1392caa6364b4c98a82c6932b14a4399a5892b318590b1622bc57b24cd2c4589926195e9585c560e3348725ab11aa64cd412b4f94a2a354b19692d90aa421caf96c2ca596290c662e27421ccd2c64a334b19692d90aa4163499684a99a2925d58d1c4e95f4b92c2c5292a2749da964252d634b4176433b58c661ef3)
(br 102
(br 140
(k 9 13 0x276a788ba76959f99c83078c5d2a4ec3c45d2a12b3f42c2567e87cecf6c91631fe7e0e23ea8c4ec1cbb378a341c4eb5428c9738cee1611ec913a479bc274912768f9299423e1e64976718bac44488f42c19e2e22292c5e1e7b3284ed12a70591a62e952ec1852a42d130f37a9424a6111e91328a311e44525519942ed464b9c5622a42768b99546b12559213f4182567f1f648712561f3b12a5494f5d88f87993176aa1c51e1e2944e9527111e958889510e828a529c95afa1423f05a991fafa8e4aa3e361f4a50faa908343a55fa54c988af47e73232a6afcfc8aa1e9f891112a5b8871548c913a42ac692244c94acee0e10f38a744193b21ce2a90691ee76236c943a55aac3061cfca52c92a0394acfc4ac3cf62541c49533a163623626d52710a0984ce957e8a513f0679faab0f4e9c46484399d1b8f89c99c30a0c38b267e10f1b0e27b87a55aaab)
(k 9 14 0xc311b45586910a33561628dfab1216618c348881122c954847c5cf3146fd1470b0de4ac9dc1d06a95885655664cd44ad0f3cd021026ad8487a7f2b23e87a6d564144dc84811aa82cd5869d1224e9361e72d20f052564da0e5161841ca35110f88aa32d6a89fd4592a90ee4fd0f95841cecf3839071e69daa495a0f0b969073cc418c317e7e47cae0a3cd0b32840a8c4ed1ea964ac4e3251529a9fa2169a9d485a6ac9354354f31e737858f37ea966215987cd50b2a443e16f31020c3af90f79d0552d50c3242a0aa6be45cf37e9212426f85a94c992a24445524c5113c5417e9311e6989be161bc1d46f98c2c42cfd3286f0fd1fcce7b78c5c19622878389fa658b89fcc6168704fe37317e90f3f50b78bcdaa23731236889fa43daa42c46e9e95bf5e741122418d53a93526237c2de72d043c44d54d8839aa79cc61621c356627521688a1ef37e9958615285c447895285bcc2a622d5078cf52b9f81d4e33113933bc63e2574127a1ee56f187bf55610b38cc485a362a50b79c84879073f9075488fa1e872ad362046f85c959295))
(br 97
(k 9 14 0x3dc64a443a8f74d87548aa479992b116226d07195ee2460a9d0b1429253cc419e698ac442a4af729e48c153a0917b87b2148f58a747b88f58a94cb1912e3dd0f4d88da3d620fe8535552107649d446d623dcafc158265488418fe8cbdc8392ba792ba29230521e8289aa631b495ee654ec3421e9d296367990b26d82232869c4a50f341ce2a919291828f343898a74a53245494a152834ec1c5295264bf44e936c17b83f8f330492bf4319fa8541a7446d0a6086520c799fe4a9108386931859317e9511e682d3c78a7239892994c921cee328f589f45482ac953a1596aaa50e0a53fd7cc914f0f1254e91943d251ed4b1113a5494b07305ee8907142e561635932a320ca7f10719065488348dea941a163656496a6c47c2c43c48a3e5b191224189120cf6a98887b8834893b87c645651e4b8df0b10642c831d4dea983854854cfe0a6f256989d42c4fe07d8cac458cc63e29f1b7b8378aeb183a0c8c87ba1e9e2c6b30f7e86f2ac1952da8a82989d42a636831528589d12c838cc3daa21e9089fcad0792aa488a3629e1efd043378ca4848795f25ac8a5a433f98c2c0dea742d4f87c65e60da8a91923e9ed643fcc50b1b0a927f193d8a942cde42d1f072422a4486630b9f8a98dbcc87a7e565318db559295)
(k 9 17 0x4391f85a6442d4642d2a254d543b24264c190925305ee354649ab1f4aaac699fa0cb393cc47d3f57d527e895ce5a685a8c479e6b11fa859a647896c2cfd13f47b4d0e899296d2ac7993920f25378d555841e4a6f1aaabafaa441e82195414b496c3cf39e9410ab339e6f1a4bf422a9ca428f3289ccac8941cde21f414846a9fa485e6f1a4c2c42d3d7e90f6a84ae17212c4f12464ad34a8b10b63799c58c3c484def3048a3e4a51a243391e489e63f48f354f34387b1e23562a3992d276728f58890ce4913cd46651aa47853bf5111fa888879ca3c43956d58791125ad5156fd1fa88c3c1fcf6204f12a4613790b1950e2a557393388f28d222430f79a56322455b08f58a9c799aa4fdfa4c8de22f5f53da647d193f42f8df0b22ed351869c5c496430b7b8bb3cd627d1193f5568582b91f0b3cd460fd1ee9fc2c7cb4ccf3922292a4485bcd0e891fa79843a2e0677bc5e226a94f79c6421e46355e6fd07b9f9210e69ccb443cfcf74786aa1cf33fc2cca24485922876991942c859fa6ac7d560619c99cf3055969110ff399fc2c4fe5679bf414f33ce62ed337a5662a507d0fd3ed15312464612aa91124ab4e2e1251214c4ea6f3e8ca4ace50f8587d254a913b928909f49598c2de62229ca1ed30a38c919515317ec8c4a878c949543dfa0653dce50f8c887254a369c5c9292a28c32a1c4394683cec23c9099d0e22547310a39dc648ca0e08f439946f98a56722329587c2c4a9113c5317e84e643174ee3224a486333b22e21c959fcc616f35290b2a4910c1514919289293f909ef0b98a244953212185a64de3f47b92582c2cf6264a9415e634ca9439f592af))))
(br 83
(br 122
(br 121
(k 8 14 0xc146c58a7614b8ca94c10c158cee42232b18a93126260d4411331a584ad344aa435f9c8952c68f1924298cd4a98dbfc548a98ac1c9488d14abb988a5304a90fa46857d2e3254ac65a2a62a2a4c12629ea6eb117642a32a590c5c485055595211551a344c63669a55921aa910f23552b3110b215284c67b174550507b5289d2953f2160860a2b4920d5f07d3190651cf68f07946d0a2328d9edaa505214c54960bfc3dabc25485559069f58c9c52982294c13c9394642949f8ca44469a68cd052a4b44b44294b25a4c9c93a7719588ab2a4b115f469a6a50b19dc54a08a569b06430f)
(k 9 15 0x9d94d0fa32c94c131a8d2228c93b047b15e83a34608f68541ac42c64a11a83838f9122b113b2766383a354660b245d90f2ece60891ed52f70f639ac5060c646a44bb127408f9102c137b2546d50418f6c907121506b18387360848b34464f6a99cc43ca8c6d1966883cb51b58a0daa49c82c6c2a6768da4460a324c4c1244bb8b898c5c4898e36d5122204896a86f1ed2a45494c6cd50c73946b2546ff041c5ec6818529cea6699031054288558a0c82b4e3649d171628340c3dcb10634dc155353838b111764aa6731628334daa1cd27020d0b5382a6c3188dd4e0ad360a7c4d8b14191b10622b1f2430fa98a3c7c90c3e069b08bc3c8ba7e07276087bc5c66c6d0f0f78b9198f8389ed53879cc3061e3dcb133636836aaac7f8bb3267e0f6952363e0519084fcfe0a9d2948aa1e64ac45d91f64a8e4a14b210c994a5452c1418d0538b343cac4548a95d840a548d64a8c253310a2f94e84c539afc854a1ef29415522ad4d0a27ca0d62858d91b4a44c6360cd254e240c6e722c62b5f10a4083c99a262794ab247f93b87a74e29b0a39484f993297b892d7c969933b1ee968a225593290833249f8dc14e211ac958aa60e1ff1907186bdc2ed2a26aff4fd9a4086497695336631b04ad44e2276f740c3daa4344e90b1b11546ebe3263e7f87b8f282a153e215213dc96a427987a6c8d9218791509d216730faf91f46d0fa69152430f9d841a748582b4d82c3))
(br 127
(br 140
(k 9 14 0xab13128912bd10526ac4294bd3c85497e0a4a85f295622948966b0c294b19c93e33461a542556305648f12c491083588cd27f0561ce4414cd91866c9c66cfd86bb4290520a2ed2a66b2422d3e5d90533506bd022e0a429f4aa97a4e53f82b3506b1054b24bd4a96217a956686695f93ce4648679ccfe0ac338c1c20b394e84aaa5762349714483a729d20a4553531939534a2cd48846d766913f46d76c35e87d0fa20b0745523669c419672915885ec6d390e3050896691b1522a5d54d8d89f9bc7b30e729564a8c3283cc850a1c47d8290508551a0ac354851c544893b05648a311222b5330d025d1311566a8a88b829c44c576121b29f4f2855e849d1b8288b8a9c41f4f2855891525cf11923483391c1e64255409234d162268c95185db24cf390c92a6425892215691949743c57a5491b58a143ea627885522d6225ac3948f22f498b2576714a82569a416728108321242f1242b1078ce4239234d4a9398284aa574d054d028d4ace53b9099c3ca0a909628552bcc528bb22e7330c3892d2ed0225abb78bcd2a08945502c92a5462a42468d5d8a6d4586713c59a03ecfe2e8328c4ba5a1c6aa52bcd62d5)
(k 9 13 0x2f449de7210bb216362654b8391b24f21799e46a8f94c8c35ea8c83939216369094311af38aac426af39089d264c90c9318aad512115515649aa8d51843daa4b4324f251c9e0ef92362f4a579c867a891aa45d0f0e315089296be93c85e6079b55e2588b154559334e32d0b6648a33cce31583828cc38d9e6192911c493bc60f2903254661c9e0e7987150458ce45d9461c48561d4637050bb30ca38d88bcd52779c867a354355762ecc9518bb3544da15871b0334d9762c499398c95187161c1c8ba4222c83d2e2a57e36354851c48aa42490e24ea365f93bce62951f22628aa35923252b6187d1956220b231124296249e0ac3246958c312244b264ea30c95186558d0d8228c325464a89f829c455495414e2429054ca4410ac382b043892a8290ab1098922c9234c3519631583864a4661a544c4a88ab274882a9932760a8c64883c550651ac5ab0d))
(br 97
(br 74
(k 9 15 0x55c6446d078ca449287b1be372117a27e71558712f4ab9293f47c38af43d8e2ab8cc444b4af888a58d86aa232b20a1527ec442ad29414da719ec6e7e2243363640d1592a4482a2ac98f837c6c7b09b7eaf49e91148512f38784a4dea92c454936a1c4432652287115e9e646e0a7183d6494a0a46438af436c148297664a8e4a1bc8f294892bc3791e589054a4e26d8d87d2945293b410b2b17e88ca1e43522ab233296a864ac443cbb27e82bd10f9eca48682a6be6f928c95892513f434de6493f5138c160e4549484b9f4a5a6c649292953632912328aa0e22b1920f2548d049290f2be3241d1945692b11121f6325354a34e2b2179c9c14b191a71593857c9e0e4a52125290cf43494b19878b14849fc442c63e9fbf4d52828293f4689d328f23f47127ea937c1c23e327e9aa2a4710bb19162888e2bd83c3c2950793a2a4661e90bccb241c96837c1e1f1120e2ac8aa0e652e8712b91124f0737c94444d53286f83c34478971bd4614b0f798731e49721e5551543e1a4167e6f83c65224548c8379032192a8c4661e8abcc8cb5427f193491a1ac734085f23c588fcf624aa921a92c9c93a1e9fc64df0764cec19a3f10a3caf5fa3f48d11a3c9c60e335aa20e710de8f10737a8ca1a1a1946f83b552211a8f2375f0e33f5d88da148ca3c4683caf4e30725255b553e2531b115466729286f1a69aa311a4ed2938c1c336324a60e435ee1b4cd8db559209319243154dc27e5a4b51546c1de731)
(br 68
(k 8 12 0xbd32442c6c879a711304938c14561ef310f92a2210b1b3ce3208583cc4f120642842d0d7b113067a2f426d0f42c6c92c445e90ac10a593a1ef3909e4afa1e1199ca1e858893143454c951983886a1e850c618e8669c95824950f13e0cf3b69c449dc35aaf71824e92241de64641ee7281a4f2528eaf9399d9e68d27e2b3158fb5592a30bd1222f55f879926328e4a054d7cbda0a43250bd4294a93c645e88d18ebf318d9254648ca44929398cbc42f4e229492a2ac93193b46cc60e0e250d273191b3112223535326631509dcb5f226a28d7e4b0f13f3393f419634ee1e64c65aacd)
(br 134
(k 8 14 0x1fc8f8289dbddaa912223dcb14160e3ddaa8d20e5e841e2251de3455485123693a5705608f741482b05228509cc1582469111ee5160ac14e88d5884ee728893aa313b69a1491a8e9da0ac12be28cf79d87bcc498ced92d54899420ef74644edee650d24892b41e8a4ac4893f0793c153a4fd1b44449e4646d399fc14a29272c60b074685e963251627b9232772b34c32d0d199fc447b94643d631b093ce60ac11825189f43dee43d6282c1d0a304608912360f0f11a2770748bddaa7108da0e715e847946510a249c93c1e0a714e832505839c4f15487b893c9464cee0b073541749d37a8d2224521083c9d22a3252f71eec960892925455829103fcfd228513b8aa0a42a3d627d)
(k 9 15 0xc113efd23e4fdfb1b13d11a64bde523544fa6c717c8c128cf7334b17ec1c1fb3b588f39087eac59b151e61924fc7e06122c12a49ca5679c84cd12b478f949ca948ac62a14b21054a148f36a4447ac60a5342a5225881ed36511224d98cbd60d648a9825e92b26e9a485e7278785460b3f3e47989d9dd24276925518232562fd122648cd57e1e3253e9b0f62d92e1e6912c4519eef12569f963053784d9ed92a983894cfc4dd1e4dd274f83ca7cc98fc0c669623e521479211e53e7ba3e19b43276a99fc44909ee8f8549a72b9f8c1ac9510f660c864f0507b9f95960c3c1ee82a15823dccd4153a334971e6855889da7e21692fd13f275e8a33dd052525460b1b0832892b5253f82992cd54c1ce3251565e93fa08d52968e1fa6aaac42af64614a3c49151885295623c59b470cd8a8b12460e20a8f529ab4114620b3f429ab239388d11166a7488a945e94a810cd4694a43d0ab11114e51e455467993f83a4676274911e41e54b3d12d8890ab11fa3f6aa8a9aacd13a52a6a42bde6229a5ec945ea14d513a5e857de6a3408a308f669748548879122a3335e209fd3522a320a7b192154a5a6a3c54a156257ca309d0f2a5a6bce432714a2c5fa335212f50a6acc42428f27251cfe4a2044199223c859fac5fa24315162a51218ac3de619b0f1274e50f32563490cd416733f838816acecfa24a9a85d6acfd0720e28c7b3567e3f63f232723561e35466946274f7390a9334f651c8e7e43c416733f83cec918974293f27f3b17a6693b4d9293f0a8cfd9a5e8f3909f483aa60a335ab2710a0bf439a8cd6acc4e319))))
(br 102
(k 8 11 0x125329122f441c9d3b8ccfc4189f9fb1920a92c1d92af132232aac9c9ea333f4888dcf47e8fd92c1c839aa891466a97b19418714c5270d593c65766f0ce1aa23cd58cb24c640c734641ab194694a1f43ecf532635d81bcfa44a6457a34232464de7d58a44464debb11a4a84a91a6f38912c951c5c4289714436a66a60da993d897265622749aa45aa1ec418e68535417a36a1622286b17e8879239fa75aa718c91f04468e7ba1c3c489aa9f8738fc8c4c6367e9151fa496227b87c0d2aab)
(k 9 17 0x41cd521a8c92a2627d58898c35aaa31466090d494469f33d4c88f26449506c1031c95313e9258ca8d620ca44a8c112c95181f4899ca1e6369cf5ab172366a905838c11826a98da69f0b19886f146d527c8392ab1928954149f115254ba4291eb18cbcc162654c88912a3890b197990d225821123ce1e86cf5aaab1193f4f78f84ea1e64bf43ca64d51214164a2870f86b04908d57b8d50c1a9c846abdca98969ef236aa563f315590712a7b20a46d7a852420e30d829234aa644ab54a39120f3433561ac1051e1ac13c892a64c190835646c17b848e068aa36839aac910a1567b39af52b314fa6c4d9a61a6b1799214947e9e6794489b2864c9aa7eaacd30a4c3dfa69bcd2a21e589ecd321e7e9aaab12187bce320f269a7c58bcc3d9e6890d5559a64a549244b116334e92f10aa69c85e69511e2c5aa0793c5212c4f6479ab63398d5919a612a828f24e9ecd52444abc42a93a69c84909a6b179c664e2331f0c6305a6133212557717112909197b8fd26439922d54aaac5d8794d8d530458d1c6a9831769a7c5893741c469253c9a7274f8a59e4464898bc8423576559a6951a6b1afbce62a50831621951a91518b12a49896252ce4329123e834c34891f64e4950da2858c9cf798b24f6304194894cb4c0ca8d4889122a8d64a8c5894a46458c9e1e7b8b81a72144cf42f4992948d90946294992352a0e665465633108acc51a0b13dc9552454a5cc6330708b4a89514b212c6330f162528bd23447ac506234379f45ea544c91a89518b10aa54c943251a242654e9212c54b19192294f21547929642893dc9de6af)))))
(k 8 15 0x54a7c52b0c1c6a6618f9294254f96487cb250554a7c0c943be5523dd4ac30c97c8f761844d4c98b0cf98f93e29490be61e26661a549aa427ca0dfeab42c6c326161398daec3e5523e636c97f88dbfc494952a67264c7d86a30a924aaf648bb08d5788aa72949ed52c97f8bb0f2a513320ca8a375382aa53e2527125421e793dd1b30879254a33dd02a50a3334f7408f71933943c8dbfc82a7ce2a961c1c1229f14aff5d842d1b4084199287334e2f92167f92d3267627e5307549271318dbdc8d93d939ee9f0cd488917c8cd3de631f55b5423686bfcf628d92325864f882cac47d0595b0c4152133bfc49496d25213c9ef0f20a414f29f5286ac351f236a18674b5433594b0f1fe5ae8243cf221f6b4e90f21e7952c84579337f8594863f0524a4ee4210a9cd1e368f861a668587bdd56c1))))))
(br 105
(br 127
(br 104
(k 8 12 0x20a9f13f0f20a10f0f44df24baec12b154c490a0a892953e2f4a515e52a3d862542152a15cbe9f147a98f94fa3d771b24e4f85895b8fc84788a58f8a593c652e415210b190893a163297097295e249ca510a978c88c89990a5e0a9f5e89f236908a99f890a62b1439b449e322562e975dbcc44c95578418e6af27d4a465210833c5218cbcd2e2649323c90a268a886a432f5e92658a5d76ad25249e1a43cad07550aee428288a9e4186755d8bd5694b212428ac4d054b929434f512f869494c62a7915a5291a0e62f9d5421d4bd2b4f32117151cee176adc9d332f92938c153ec1)
(k 9 16 0x4f89754b0c7c8954f854c9952c85e626289be493c35aabb2621164fa2b3922af39088dcc44c9379cc85f2b520a87976798bb4c851a0a778685d93c90a2c7725df213321243054fb04519aa3553e3d47ca2f1b3cd5e11e4fc6c4b93ed50774b88fa5d521278fcd449c2ea5e3f214fbcd8610717136f923c2a6366ac3c7aa1e133271f34713117e6a908854c5f28727b178d88bc6421e630d10e21e62f96aa7c439199a820d4b198b9592944fd0e4fd3ef590bcd6a2625292f2126287a26f90994f82566a90a7c485137abe51f1b01eb272f85f4ba7e6a05d93a7c4a84a94d3e979084a89552a7c29a5e2ef35d84bc8489a2a177217a852aec89bd52ef921e649764bc3498a1a2530d978209d4f52627aad47aa96429f60a842ee7e2943cd7664aa4648f652a56422ecc93061a1138acc4f10a352c8415e264be524de42c15e8891ec49889c5592a90f35d8f14c53224d1224d1752a54988839092a4a51922f3111e419268bc854a22b3112a1d4a5a2a2b2144af55e4dc7d4341e73744d4b2103098c79c5d4a58a5426e89a96422c61ac105561b2f94a323ce2a27f19455e21e49b92b2f2629e9314a82b9f4a51a66e277318a8a5a0e32f390af52e28486a2f3115b949e64c8f30eb4d93841a4d1f8bc8486a42484909318a9aa4ac5d12c92621f4af9092104ac6642f34b820cf2f14854abd1318b87122f394a61a23e6716a45ce64d9c4948ea14e2e9789b1cde73790b053ead))
(br 123
(k 9 14 0x1aaa7011f5192a5d5abd0ad09f3564aa78b84fc15a2344a12168f126a71a250a7e1ac117a40c4e65f0d21a9f6088720643497c0d6a93068c450d3558211e86cbcd55aa7e629b1aa21ad55a97a344ad30428582092a44f6bd56a5c608c1262d564a9c24a91588f63f4c943ace2e2b4c109115d7a970913f89295a991925692548af51e444fd43ace17131aa13ed55085095b032424864a42d179892945d2756a7c4bc41c5d2e2229342d1e45c2868382c9d3ed160888a5e972168ca1e21f2160a228f1829f0949bc9b95cf19791924b11484932228c85790c2d1e464f14fab57a0d188a7c1ecfe3c50e17cf10bf112b5254fc5c19c7b28cad3f8874f91f0b15a1fc56a3e171359a943d886932949ed3e11ec921e435928712f64c2c0be438e6c997a4a9f5989f13e10eb36492143cc91314d9669f4c859a7d5b2f5a84cacd0d056cbe068788f0c96aa9c568909b54f2f86a4c6888f325670b03a9332f909494861e4961629b270c72f868a9c7c4ec9440d391cea72182a7d82f509f6087e83261a1ee1ea96acfc9710d6a9212530d60a7d4213f0327e4be724fc34fd12264a8c21e226233f54888a24445127acfc87a844486d98b261ad50f54e80fcda913244093a9f81864cbc4a67eaf9dc93a52276a2994f597a043d53a4150a9f86b054e08541ac4a90ce1ed0617c834fa9425d222f495224a523e274f19797d3ea316227c974ebf420c41a5d4a245460895ec445ec3486a53054fb05a2c3)
(br 87
(br 139
(k 8 13 0x12af3049662f34a8954caec204ca264fa2644653d44c33ced4540a8d12c90245124aaf4c97e89f23ebd1222d512c951949139489e361078c959229515495773121e3f4a2c85921e2c99288aa4ac998a244f9e22ee62954cacc22a876490f09294d3ebb0b3a289f92a2ac94c84f85d9d5668ab25fa13252ca4296533d16a52c652524a0ee5d2652b3179a8441a26122bd17a7b7e89143c9c89f216879ba26b30fa21d13598f94aaed3209d296e29f1320cf4920d4b3951b444b9264c412e62f124d4a1269527d6a098c953e8964893051c56224fd15908a54891598c941cd124b9313dc4c4ba2a25c9f39879a5cca25d150f2a578a0c25297296421cd19196624c479a5de2955e88da7d371925dc944fa4b2f13e92a8c9292f378f13dc4c4fa5566ad)
(k 9 14 0xbd3449c90544d92b30770979095d7a1ecad689370f53467224b212555a991fa0aef156af451525909e29bb25670b05694f15548791e2a2c84951069292a775ebcc8a92e5485d2a54e27225dfa9168b0c1a2992b636414f6519257a9862f5e6444fd17aad42cc30996895b2f15af34b8bd34412ab385a6425c226b23eace5ead9ba7c3390e15379a554e23cfd68856cdc4c95a454a979a9c549a2264ad53cfc3d850ca5213444dda3112529b9a2fd43ace76099598d12ccf72f1fac38986488759cbc7c92a68b0c4fab43461624268ce464aa65e990955493f14ec32ee42f37ac3c5d87b64850c34f929a9cb4586324bd0951dd42c3929391424ab0c27689538ee3d4a6a4aa17cb24bd0254a561d35229cb44449152945283bc6d2ac3a6a729f51890a7ca713ea1023e7ebb1129f97b45324f48abd4f10f18a892c54ee9faa42422d4ba4cca4f150a7cbd7984345dcfd2695024af390c5592a9126d11419292527e7b97892c849fc6cf179886cbc929de16bd1291e2bd8c8958692f21b258588d9e2bd79a7d5b27))
(br 83
(br 139
(k 8 12 0x9f9dc9f98c9f98b544c95a2b44a92f3d6aaec8683cc353e1624fc360a0def921ab113a9f9293d06f3b902a321ab16ab0435522568652b44bd0ed55d8c10a39fbf43c4a39fb547c8ad979fa245aa6f1467e893cbc78cfdaa8764c4c43a2649e5609f93bcc50a14204a12b9f2991314ab567a2144a902d58c895568f308744879a1c43a2449e32812328550b556a1f279116b14c418c573e449e7a9f3ca843c8794fab582a5)
(k 9 14 0x3cab583531832f0ad355829b1832715a6a8a9c6d2f5a92f48493a430560bd4455367a8f51ea27e42a55a8f51ea1ea9f52c8582f3115799fa3d5310a539a863612f196a851b243d4e612f538ca2af3908a121450bf4c1036a3e4a1b5fa495829109d60b26064fd15192a32327a9121cc818abcc4ee7e8ab555221450b045292a8f3540893d6429d4792f6a98c429aa4a8da3554a2858329089324a5478f560c142947ab06ce455422a493a866a274a9294c190bcd3ec307ca1daa79982162d521ac121c6aa7c40d4a355f2484f90da4f89f4dc35832f0a590bce4e10d3e56a59b548ca1a4494a0a15ab55f223c852647c8f9a08f9436c22aa6d4d632d559cbe2612160a4c4c890a4e9921d1e51c7ca429921e369f047836aa5aa87598930f954a1c852b56a4849d932f924e486770d10d93a7d832f1152ec979262049d4fb0642f37a89d21486b546aa5428444e069d2065da551e4a525434f52250a10e9f10d3d4da950e23790d3d4daa96acfc245aa4f88512a8f81a9412a7ea851e153136a89491f2179c5442939484857aa220898992b0d2569691b43a26f50a1324baa55222be5d19d5249d2942cf5aaf91aa7a8589949cb26769488f25f0d4a44ed2f869217aa06064f4215630d24244d214088f2729d31bd5f208550d6427642979e6f54fb05870f))
(k 8 13 0x2b24842533d494f24ad666e0d57c913594385290a889e61e5833721da249429652f325216b2f86b0415d86d51e64852f29582d1129435823054aad9386aa36bb2d4c13cc23cd5a69322d4c19b8b53064f2f16a5d95a54d2f26e9398d824c8bb305e7210d5598a8a1490ab490a64f35a8429331b3ccd55da541c479a856a2648f34576434ad881a3c6c8ca5a92a5ed559a1dea0891e65f5e982d10b16a97646d8221458b54a3598951e2a311b3c546b310ab1305a22f492a8cb12555a2ec4f506c110a20d4620d82d11a2909e223694a0d82ad93a962e9f)))))
(br 97
(br 123
(br 104
(k 9 14 0x2cc21652a9152fd09fc660e971827f0a97e8fd445074b8295671b3f854abc710972a4af3dc4441d2e12eb911b82aa4ce13aaf3dbf44b9664454a57b06aa8311a0fe9d5988d2144b90746bd55212e5f528a50ca7a94a7f1ea875c883aa42a4fd9fa5c536367e8a5609fc60abd062cca510d5488ca948c87b86aa52e57c1c4bd2e579674fd5354bf457b04eb391665550510b0d548b92cdfa1ec8951886ce4c10850de719392d4143ac35524e4a69c478a1a858cc1c2cd02255055cbf52e2cc46d1359bf41d4654156652b04fe236fd28c94a0a86b055e9113d256522944b9069509759a16222e45793a5ca5c96a5e12f530ff1b9aacdfa284b3071256aa4b5eaa91fa20d52af095129aa8f5969c5522a69512a71216324b5fa97838b329448abc908a594929a89fa9760c3c2f51217c83528830671e3599a936a159882a9426e8abd8883aa0a2529d7aae44b9294b5ea12e7582aa4bd2722f885a4e8cd050628519599275e84e6364f2529ca827354a160e215451c49517a5f0714ea5c1418d90285508834eacc2cc5f25e0ab97e85c92b4110abd11a891053e9724a8851f4955ea5c5ca945c93f13a5ccbd1bb6885a94a9152b9a097a5f5184690a4854a6311a4289b06b46ae449e0e832854b29050c9d0f94a422751b7e9d441d0d9392e3caf493890c9e1a1225ecf5418d87110750d4a839488d88d284e74121a39a4438936bd9b82454b46ca459d1a46c41c9ceb415cc15829f)
(br 89
(k 9 17 0x10d4e41948fa866a86a4423f3d3d66a47c4ac8632c90afa864a44e32324a17a895284f54dd4f4bc8c9eb5f9092f51d5f5361b0f1192a6724661ea7126284c9ac864d667a13d50913594c4f5318ab2d418cce78902a14d8a9cd539139afcc6329f1297aa4a989254c4244b1afaa6a3a63190835889564bd66a262a78f55588c9eb5f41ce43d6bf0f12ac9909534bc4652298878cd61e9cd7c7894fa6d1e1a7f1362a4912d43fa56a225f0d14e24a9d294b5254ff3f8c90512b254344fa4227e1a9b24a20e1aa924a86c2c2741ee1e4f8ceab20c92bc67e2732f86c650b11095494a725ea4abd5228439a54a721a58d52af8c9254643a8659c9932f139325524e6331f12912986a1d522549729e330f12a204f1434509ce16102a14da7d0a27ea112fac929a78679faa454a9c17351334759c9198f88ca535387a5c41842922879a44c53a4be1a754b8f10ea64a1f2940c4e54597c342d662859533f4393c4b93a5e8855092d5a8a113a751429514264a1443a5ab598826e1a912f485aca7ce30712a389724a498c4c508969c45150aa143cc994c7c27433ae672879932fa48ab2749b4146510f4a69e98a544a4a72be3e237314f93d6488db361ea19a93d46450d14529521952a12a6121e972a487a1543291222444895319388a921e4fa154221c9f25d2aab0a590a651319c90a54c64fe205454c52e1f498c1d194fa744385b2753e414654b905194fe21e9714aa920a52ce4ceb99fbf425cfa2268dbd4246be4153e1f68f0d42848cbc97c3c4892f21a90d7e1e7f10a5096a9f4d8a49eb231119fa1b3121e9c89f28f3986c948799253e7321858a4ca4b90a1554eb3112e12f0fa4c95fac1)
(br 92
(k 9 13 0x4a57196bd50549483a0a27425cfa4523283c14a533bf42e2f596941087a0c4ca0c1e4a19c530a0922534396341c1e520db61095aaa4a8924b0788b543e85f1fcea1bc974888941c6b17d3ea304896c794f82a67e87102972443889748a7dfa04aa5d233f23217e0e9f51af41d4b5548a92450f53883244949ea92c3d2e1e282c947a96b2920a5ac9ca3c6d3e1d44fc9737a442460e1f4be9f51821f075493c448a983a449fa627f1ea43d392a51221e9183a9c419298789b20ca79366d2a2878a92848d9fc1d22971227a88d4492f4948dcc4489425a95d46ca52783a7daa1aa9704d945aaa7046ce5318da4a4bd47534ab4164e11a5a8b593a6e529f60c34839296a931246d53f8a31aa7f12e538594692f4d84b97d5227e91b54fe679c8d51ab0706d60a0ea71824960e4bc94c7daa9712e7f488f52247a97c929eb1f0a0c951144850ca5ea253234db54938828c72f0c71b19d36c105916b29298f53551f4689c8d52d6530d0f1504a650c9552071306521e64b5f2221c653474dc1d3f03)
(br 80
(k 9 14 0x245aa3f487b552e1eac991a4225221453c16323d50f2824a541409e36392c1c2528cdb53a27a244cd8c9ed56fd25a92a1608648ca4545eab1c960e4b5294944952933a9c96a5292a5e1ed59faa43050731854c1e7e5782a49f070a96a8f125292922a983cfc6a82a67f2983848ca65e97a38548ef2f1528da4e2a49fa9ce3071464a494c1d52d511ac16484a5524bb549289290a6aaa653073061f0d1079491b41c25e52d586842c6d073045492ad541446c94c1cdf0d10e1c49b20ea937c95220bf1b21ad541c3d65e83982a764c0c7aa62253313691226c506325053721528564919283993deaa92d4928f5948a0c944d87354ca6062b383414c194f2986a160e28a46e63357e8294b59eca5050ab4dc944bc82d0ce65055626e372112746d2f5a9562372749464c860a10750e628594c35821297ac1c3d61f35060cf63624f3d839292454192c0c93897a0f2710a5ac6e6216b3107554a5c4291ac194c35aa9f)
(k 9 14 0x146839aaa91466083bb04fe979073061f0d20e2a5aa3049186f83aa4a59cc0c12983ad4a542840aa5aa2d42466742aad829f1fa3c47aa760e4fc89252f56a84e87154c1c4a5ead524e94b061a15f072c441ebec107aabcf648d0713b3f4290d6aaa4afa5e9f92f1dd8227486b04529832f8183d64683d7c35442c1e1a41deb2f1194e8552161a6a92528cd57acfd52679c8971e26aa2422458e0f256acfc9c9466084964ec1369e20db3125429a953893654c960f0308954946274a92544e9c412a6f54a160e25c8908d256ab076a86f5444bd2932a04af893d565e7760c35222143c4b1839aa0cb3b25ef560c347e8893d5aa225193f44ed12545ead59f92522294a4ad525af52530d83aa49fa4a8c89b2333f42925465fa0a99faa67b09d669527125292a1a8ca160e10b0d1fa13d372560af61e4d446bd44693a3888d518a293b27608c120e916ac348396141daa252d57aaa45490d3884c64281c6c97a7e4c4712f90383ca41be9a9fa621be0f0d51841d2298c35aa956490d0811cd0641592a90f5256525e92582a742626d41ce2fd10d8391248c890f594a0b0754888a24889e3075e9051e294a0b212f54a85111449ea1eb0f9a86f1128d1524088948b261ad50bd3ca0a50c40e4a82c9d1209182c9c13b27829c4326863250593a261a10a9b7ab053ea7)))))
(br 131
(br 83
(br 129
(k 8 16 0x1731110e43e770d0a1429ea25ca34aca42aa64a74c186a3e4f47a97b2f0e24293a9524acd87879214c14f833aa725252129a9cbe4b0f1829fa8a6c4961e97842c3e52434a2a528517315081504fa3892e1c4a27887d19a9d64c944291af509d9d8c994a56da4343265f2510a7a8879ec85438553d4855190d24b2f2b30f4aca6a2a90c6534e21433d10f9e871aaa56524bc60ab258860d565e6518258a8a851225899250a561a43cbd1622a8e23249fbbd345e951274bdb5cbc33939489933b92c9c4e8cda28c12c62a13e792c54a46c2ec9198ca52a28a52cf44bccd2c8635292946d2b3127694c55424bca517a94a77155c9230f24ea7f2f25ea0af49f95997ca49493fa0929504a0a52b0a85393392f4fd2264cee4afd)
(br 134
(k 8 14 0xa1c542bd2fa2a2abb119588a9ac85eaec5da1cb178cfc2ecafac850d652a0a92f6b34748d4626249522a32bd6227c60aed192a20e359182f5afce60b1b1424685daa50a2ed7a1928f1925dcfc9f2bd0e2ecc913b64a443249ea14a85097a18cbd60994389e25494260a14d5192324e248871214d550a567a10a9111f1b1473f304af589391829f042af582bb12a304952764a6ab265e2bc38c942be72b129a94a8428652c113b50d225d854ce4bb9f8bb3b8591c4a13053f5182c9c304852a6763548594849d2254b5450a1426c71355524889113e54a850b59439592043287164a3291122939ea11a549bc85aca852a1524e9c4429aa912322a6b2939eaa108593bc47a842d255593b065e214a913ba8982972bd630f)
(br 124
(k 8 13 0x96a541ff4d4a88fa44cd6acc4528794a84b63e91305ab3d0794f4c128cb1af8d59dc949f97605d93f654292a6acc63687817b6527e62851762ec9f98a5421e624c59a324a10912ee5a953067ad529a47c8f27eb325939c412b3d10a335ab3123e4fc964e176952c48fb348f8d54fc945d99af58d825c79274e242a54f587a6c49d0f1fe9511205d96993272ed0f4ab567a17b2f464839a852b5facc6c0a142a1ca305d50a568327928b14a4588d521e71a8cb5eaa9)
(k 9 16 0x14a2860b1b20a3f61e28418d4305939cc4948d648529f4f52e4f21fa46ca463508c923446a860abb1fa3f6362767f93a633cc799fb3d24a27543059384e8634a6a30f0f34166e3cdaa7fc9c94894a62916abf52e19a236fd50a444a5058db25460c61fe7146b34519296a9254a4e2c911a4a5fa164c6a15da5413f2513b059392f1444aca450c15760ce4ec946aa229798c254d5334e73b1424aca61e283251eaac9fea098c50839a854729162515422bea99bc9b93aa1a0c16361fea3115465fe245aa951197f9116ab3427244b34ce5d9154944ace48951892b24a35f0bb889592b2bb172a3a389d1eab910af11195db565e8724a7a8c910f38a22cd4e81bd22a35c8951132f11944b35ab3b1aa1c52a192f5255464943254638bd67219c42aed3f292928c9ea284ba428e2444a112e714e87b28c4f88325e724e9c573059faa40b1428cd274c6334e33b8784ed9b0f20a274f13559a4a4d54aa5c66abe7e00f59cd4cdf059fc6c43a0a4fd9a79abc252734aa2a4f5aa3559a252a4c9446e4a85254215424492ad5ac925525397ac3d524bd3b0b912b299dc3c0b939cee1f2b2528290f9788797494973399dcfdfab32321725d7e8b1bcc5064a3c59b2b93882a2a92ae43047917492cae4ef35191922493bcd5e4fc98833c65319fb343ca7c5060a6692551cae361c44d95227c3ccad3f38c949387110a9f9fc64889021e4e2955d850e224a692952e41532b54eb258d4993c943c65e17297588b146cf166c661ebd))))
(br 87
(k 8 12 0x7727c829eaa2887414ba60a344364e96be4828f5495e619a82a0c1514ec14cd9fc94f6a927e204a1a492a4988299a834942063ef3548911318fa4aa49f447e92a111f48a55fa2849533450a5e2442ea8486b060a20d9a23d2b3f85acc20c94a5672415821624e91f52d248323ea99469513a4891e418832ec4fa8d2a558c893ac4911425892d49d2abb25e4a88358ce43c53ea325e26f4182b061617c94a5a276229ca0d522ce9f97c9783abc55219b1541498a8a755093b4924e2859a5886f2c60a8311b23f5347a55fad1)
(br 75
(br 104
(k 8 13 0x1051630d1764b5630f09ccfd0f0f59cd44f61e2455055c9f4955181d61a4a53b553c50521ea8cb4e2a91e25d8b925505272a91c67e4a42e676b14bc9c9e2cd87c6441905295724a84aa8c16f79a565a3353a8f318cd2c42e54aa31624e946959c8791635112a9d0ee8d428a326e41973056088710aa333442ac494a542a41d48560b069f9493b1224fcfe330538c9c439465159a28a87334ea19a671e49d4287914d3c85dd348796ae4989729d4a83cac42768f9fb362a1768f2e60afd)
(br 92
(k 9 15 0x43c7987d5296aa32c67e94193c1443d3627679c9492c164e27f15276176d528cc65654982cb61643d2725f317ea548290f4a867518f316a43cf36a9ea0ce7d3d48a84d96b56b2871154948379a5495a8e21d294f895489e6a325613a714f87d2552247d062f68379c167ea923e9792a8280ca872c50538cb458a0b15858b1416324946aa1cb12724fa542e2713ec15fa3f4389aa7ea1c464fd8fa548c9fab187acc4b428e5a4162b0b05f518612451182aa4494ba176564fbf67e12a8ad3495bf4163497994195c964e2a44952d58a5f1912278962fd87af42851910b5091b5911ab1162f19f8244de4fa546a946086a14ad652f24a5652ab104aa44b19f93a60c164e3d4d525e8706aca53ba8a54a8ac61f0d1aa3f6c24d89f2463e2445926c23c48b56531f4a89f2f44faa49b13f1f5187aa4b51048cee4b272628a93b92bf562152a8c44fd2f42c90f4dca446952495fa932529c9397ec7c159bdace9b94aee5f03)
(k 9 15 0x7caec4e9527c8b14be1b0f1511d65e87894d1e3f030bb3c8fd828ff354711373fcd596a2b0b09d35662fd4a91522a8ccfd0f182588a32b2952c44fc157727868519632d2622561a27e4a214c1355254d84aa9452a1eb11febb318bb24ab138c9df2435250bb4c42d4e33d9486a9c61a4ec8f9766326e4b27262296921b452a064a4abf60640d0f13f92bcc8a9ea1fb031073f3a8f55a9253d53a244f52069f8bb596aa1c868ff1e69d9fc1479840a1a7f9c49fc949f97cea3d56aa30438693f7f8544eaf523e92a1a916a8f54ea547eaa2103152a32513a6ac667ecd54a8466a623552a1229519af1389314dc115aca850e8288acc4f558d248c9c49ba1a4c5aa958587892b2509493d3a789c420cf3439114559a1d4834ab5552334a4a8519277251594ed318fa16957e91f03ab565e8faa4508872c64a47cd54abf6062529684799b534364b470cd4ec7c929ea7893a254b5494e22b27aa1c95222cd6aaa45244ea5676fd10e588a99ab1f4a93b0954e9e2255ab4766c661eb3)))
(br 79
(k 9 16 0xd59ea0aa913d7ca94c112f4161ab90a9294a0b060ad123e4290e252a10a143c367a17250c7c489270d08d2a526d18282ba1c0e2b3122b921a54a8442b45270533c6c21a54a922a6a992a844694ad135926284b9166122d5152f50f2a550cf4498a1344d72f0e26a9274e90a952d8a123eb923e42a54598d6285272f16a21d5259cf4e70f08faa5422363cc7d722d4c12cc524f5948a2aa4c1868c10cea992a8439894b549e338bd136794986abf63eb9978a92d4b30ce608fd3c89e1aa7919ca93185b16a4f43a867a17a49a1448b547e8b9939cc285665c926284bd2e6b2274b96a93d2b0311e3248dad4e221e8da0a856083fcf1205254d885319e426e4a4f27e4a60640d273061a28aa8c0d271533f92cbc9fa5a2625f1dd598d91e143566367eca42f94324f598d98d0a79a54428674fc92c9c4a8fd2a64b1b958c146e1b05508495425a9d4f309b819e46a85f5a88daca1c4784d9e5aa9511b47a1a23e7e23583055c88d2144687917cc13a87942cbc6097223c7d1273195285508b90ee47972c146c14465290ab272532d7987fa367942a55a2bb0ea3891217196a563061b270fa2f91f3f37893cac2ecbf3f1598fc0cf20f240a3c952a4439c56a1e48d08da386f0e24aa3652254715ea0b1b2322145cc15fa2e5523f48aae51b3c827a3d1b46cfc86a0a294429c452ae42365295b3aa2214a5252957cc9da2a3)
(k 9 16 0x285f25e84659aa56885aa1c8cb35664f4868712457a295a30517a233475988ca72a568b3636415592e492a525cc3c415731b0b187a36274772b282c6c8d93b0f50c34878634f64ef9060a37052328db354a3f48312b419e7270f54ed3a436b22334966c3d62d11537e89ea544ea5a68b34a492b1f13b8fbf61eb3398b90a12e4a2b50f25aac44a88d589425a9822e4b1284f249d251727a8b993cbccd4ec3c1268fae4cd4e8b5509d45989b2c57250a444a8a13a897a848689592ac64e162a112ab325e58ae5fa731365c8cd528b95099e0625646a543c90a4685f46c96a36650c28d4ab442c6067c836c0d729b1053b8754a6067c866a0afd1068d6892d3f4869292530d9f893122754a6562b275819c41b486929959cc868d4aa85763e45dc0c495021828d9c47aa061a10d429ea7107118e4e85c95f208690ce246aed2aa10b5818489bc1be4e3f6372b40d2a4fd2b256819e57ab908d294b99c860c1452a5437ae5224e4cd0e24a9055cc9de62c438af4a111928abd389942a9191e4e285236508f29507a93ce23cd2a8d5db45468f)))))
(br 127
(br 83
(k 9 16 0x94a052117620b2164a549fa0aa9131233213c576bd27e8a8ee1dc4e98df22ec4c5233e64e50e7ec94a882c8cf94548ca2a5260b3f54ce43d4f2908bb828bb14d4c4e64c5772b1926686d5dc852a2e48911271052b34e657977195e8328bb4acc4668fef57c898a42c92428a8bb22a38a443d53d4ab267ea908125576bd0632f45da56622ecc97abe5464d450a5428657050a9508a14ac841fc9b4a8b10952c6567126df21f32b26d7b31142529292ac4acbe44d7d2a1464aca42f94305548512944f64298a257b190a11fc9b7c89512aa12ac23543054f84ad3f20e32468a227d432927295c1552f542c6c09750c664e4c47f1ce362ec5da6c3d5433507f43caf2ec57a5cfa0ba972ee5b1923227b4d3c9314e95f279091529452935484ce3fc6c0cf19529218ac3c8a94abb4f9210679ac6c8c9ea9712a25485508af47d2790c555245426a899ec848dcc425a98a427d254858a867262af4484bd21a699c3ea154a0c651824a052b4d24e87974854bc657af321e7a927828a110a20a85a8bd64210f2731b4dbd5f246d155e84ae1f431764bcb187a6c2e8a19086518c772f54617a65588bd1b60b2786b04335f24652d1771b4a86b27e95a8c518a3939dc898775199af9051cfe3243ca386aa4a219a5d8bb4b8c92853139c644aa7c25c5199a4a8cd28d3dafcfe3249cb919b198aaa426af54f61e0a19abd636f9033a84953061e1ac9510264844d7d2250a8c97b064f0d31850c5444a2a9f0a3938988e6958dcade6d5)
(k 9 13 0x44e36f91216084ad1e36354c15da7c0bb79c86ae2ec7cb54c1a592112b7cb061e971465d893a1ed524ec1868519764364ec1077388719389b7ac6df23544161aa4b0479849e426760c3c959f21f3273b8389ccae1f2369c4cf1b04f4da8f9389894b21262a494b27799372932760aed3e28c3b81763e7754bcc46b055e4352b12abb1214bd3e49c28d21a6c2df2c121627e3e216f9232a9434ea146f94369ad524e4ae3223f27177194f9150ef1924f1f54bcd2ea1052c164e1830f1832786882c6c93a8d7a354c12368a85ec54aea312d455aa6088ab54c15dcdc19cbb7992b1e2895186d1d4f36a882c3583274f827e932d3c42452a5485f4fce40cf194f89393587c657a24e4347d52f320a28d0586b0449e32868a312d8ca1a95a691579b552eb9095a38a59385c99d0f2ec589761c4ee1e45594acd33d1c414da7c90552850d349d4a915415723e4e3274788cc6c4a67f0f20a4489d1064a9fc6752c9c43d1220b2752a7c0e244cfc5da4e14a7f2a4589c67f059083fcfc4aca61e2ecf113a338e22548342c9d0f8ca5de62ec49d3787846a85772112b93890cdd275dc142364215e361153ccde1e10a3a94b050a590a2b4993a7c3d4858785dc86a293893c542849b5dc84f2971124151e44c4e4ef373f8a4c9d372428f85abd82d1))
(br 135
(br 83
(br 122
(k 8 13 0x162b30b3409534aa43190a1368974a93e0aab159cd459a1a90947536325344e8b166ace6a13a12a7166cd5f2166872ac2c61a4ad341e4a19abe50b1b0669764bc652a0975088525d03195981ed2f438a8c96be466773f548bb1129f0871b444d7d3b9faa44e92a1cd0e0419753a6350ace6a534a892f8ca042a6364be32a18692d2a4274c612b513884e98d43357cb54216424ee1a2729d215f24f836c0c9c9398dbe49f4db0412a812c4af25ca9162858c94d13a54942b39a9352c33b4544fb0642f3)
(br 140
(k 8 12 0x2235315e95c6cd52362249fd7daaa9033bc68e889fa57d478d88f25c4499d2b067508e3356aacc24b53888f17e84a966529134d8daf43354a214cd2f4a99f8cd0cda6a52959593f4acb08ba95a92b37e88aaa4456a6bd26aa488f27642b3798950cd8a92f08933b367ea912a9a82a67e86cbc33b36be0cecd41acdab3b2421c497bc52b7e897bc478c85e6254a8c35ab272367991508d975fa0ce896acfd5210b1b3f4a9885799fb155e95351c4bc94d4c2a521a08672266b5f42c6c9da5efd152528afc84f14e89d4b52e2a68d9755e4d4a4cbd3b2374733bcc1533d15296d8454d04ba2be9d99c9d9fd121524e90a810cea19ab556713)
(br 68
(k 8 12 0xb32f4909f31b031bc56613fafc95527cb544be1a908f9434354e72b12a8a94b21a18d59acec7988da1cf36a92b4843065690c94479ab0daf89b1560f2715ea1490bce862f46690b1b1428aa42f3054a1ccd13d8da552221ccd50b566b5912f6a92f79879c8402d8cf416acfd5325af90d1e660c84f9a182f50b1b14b485668abcc2375f21c4b4cef3549f2d59ac4c4857a13b4d8193e45478cd43193f217989ea7d2b43496a1af96a8a4af5030ab92c8497c358327)
(k 9 17 0x294c11fab32f42f52ea90a92f67e609c42f50a1c527608a90ba49d0ac16ac343364a1830d3e4b32a50a3f4cd528599f25d08559b35aaa10a99f9032f54a6085492d5ecfc5eb04e24d4a53544294a0ce94a14d559bf42531b4293f25af96aaa54254c3fc843cc0ca524279a226a894a85fab3236889fa1fca96acfc4b5aaf94a9043c5fa1cdaa354fd2b8a0bf525356be544216a34d4545e9667c94a1f2a69cccd2ed2a42c6c2f4ab4a973111725099a2349a8972eea23e53f559c52a11aa12552954b5450972c1ac84fabf4d3f412e3da569a7cb54afb064e12948bf44bb54585297e94d3e5aaa10aabf562b910a4bc956ac36772b276948fd4462a49c5cc442e4952726d9f9293c49d23c4099d4a252a12e62afd0817eb06061725892aacc945664a254a12e5e6284b96acd44fe4a95a6a949e65665e252a4a8443ae676fd599110977eae444cc17e84eb04e3255e91125ad513d6083998daaa17c95910a78ab2599f31b0f948818df29150b549d92f2573ba18a1cf4b4cbe4ec1869945e89f5c827cf2b97e925254f9388a92f44ba5481ae50d3d94917a9c93f251f30d42881129408cb2f27c13e2658af41e606b9094a5f134e94d4a4bd103153e9130da5ecbc4ecfab13285109e6542c35829b))))
(br 75
(br 104
(k 7 11 0x25290a75062544ea16ea57db43354a23d2a42c644f86716266a749a9eb2d5993513a3d48ca565b392328523311b48833c49aa3426f2d9a9fc274fe8faa67ef313a2e4f26692f1e433a72cd3a8789c54913b1307932ae66a4fc9d428794b4af2749c8fe23c9f4e63f3f4a87b23c2e50e7926a6699c8fa4eaf8abf44a62a868854544ebd64215f371eaab2e4f2c1)
(k 9 15 0x9d54bcc1e4b140b04274e20ea92a7486b04fa13a8cbccfd21ac189819454a2627251830d25e3f42768ef389c64ba4643e97afd0f13e878c656af315944a3254b550e1830d1231958897a6a8592d1f6328f0af48bf4ac8fd9ea9227632f33552a1aa7e8fda4a545487110238bccd5112f19a8d5859fb251fa47c78d1d1e20c4ebc5ab19668a393ab11562af214ebcc92a5a90a5e2149d2c53624ab185b044e95260b55eab32060c74d4a52a21a6326c90c2d824644dcc6f507d21c8ca54a67aa7c96a3e194e213b1f4d8f147e324dcf185acc454fa66878974958c9ea19a813c459a7e9d92aa5e6119335667104ac663e2ccf98598c4659a78aa5aa033a050e89acc44e4a8aaa4a99aa16695d3e5295166549aa4a4d54aa444aa940939f99c78abd66cd7ea84598b15e8ac9fcf50bb194a8174959faa45494f4daf4a8937030bd58895c2d194aa3e2249459a6a5e832cd4bb130672764a1368999e2a274bd2ccca871662757ab109b53cda4653e22a52c64531957a791223c93a2f52b1671947a55fa5644e892a24f59faa49aa2a1528926e4a4bd358caf41fa7d218714e92f44cceb3798f306d8190d40d3f54829cfc674f86d20c6759a1c46497bd53e791764ac654895925694a3375125a8a2207f2eea3758c8c67e1118ccfca6cae5a11b2b253033ca55aa24a868fd59c4c4acf54f9e582b9))
(k 9 15 0x24a5c99c8d885689722ed1e09b94a6aa4a4aa1344b9339e41f31b42829ae5aa1254a6b2bb47a5415c675c8f3688d525296bcd2a444f346e7a444c190852966f30953f848a2572d51aa798d53cd723e4a56895c509722e512688d52e4d63e4a5112b9344f26712948490c95425c9a2c1ac94d1155da3ca6942d51365365e18c3faae42c126a30642f37acdc7c912224f96894b4544d515799aa895c91b0e71f42c254b95a9fd6647c3fb2442c7f4aad4166858d8b3798b3225aaa11aa19c4d9b62a26c7f599110fed544ae42a5e67c88559b46b2142b30a3be63646d768f1128a87f59bcc449f259b55ea871fa6a8f33f4d55c85cbcc50572d54493d7c8fd1a2f312a5cb554a494296924de4a2161abb0a5a4a4a4852f8699caaa6e454a5a48a541b444950d3465eb960c9c3f52a11ac14f8670cf3f27efd548524874de7e8f07b4388749e2afd097c2e6e1069f93b05a224d491eb2511e4893a49c4c49b34978958590b60cdc47c5e96b0b4787f1e30b7989123695284d17ea1d66af)))
(br 87
(k 8 13 0x135464f911979af4648893d444a325d79aa47998227d1a7e844c124fb059fb247ea3617642237358a88724a4e8ee5d9fbcd52a1152324254a78dc650b478a713a45521b19398dc644e91f0b10e28453a743ba331b2eaa5e6608911225498219a81306927d047c65021944ba3d229503dcf51922666cc67e3ce92a17eacc7e9824649ca8cc110e4ba72fd488873053ed117a7c86528c328eef34a846cf13bbccc1448a917679af632204912c525089488891dd92a30bd32912c18680ef0d60a34fd13f929494f444d15a4a7a4147b8ccfdfaa9508254ff4d4e4a684ad353e13e959ca8c274489dc4e8a966a0c8aa0a44ceaa13384167e832551efd0912ee2a2ec9f1138a88382a457a42c27e43150ee41c15133a905037a0e0b554e4509069f52b05a327)
(k 9 16 0x304d54645992f95bf43566a8c82452b397ecfc908899f93e09d1ccf6a92f423d4a9f7e89faa4f927daa4944ace6bd27d824ac9f0c15ea4295a5c9a9199089d3046aa86567379c9c9ca564d4428837ac6498a6a891024aa423566b39598449ea9d2e4a51313685b599c485242c11159ab553e464f549492cd44ec849ac54a98f5a38f52565282cfd521231313650513274c4f57c866915548a13344659a9159859c944e9524a97ca14fcd44653e09598c65e72113e45482c9c6a8e31912f296a6a5662fd22aa9509154c4354ab4a8835ec64a90bd98bf59b2b058aa64a989eaf939c6c49c1cd27455431b9584ae3715548b91724e983272ce95c6d7a1aa972244b912143159589dce5232267ea91276a9318dbe5224a42862a90c6cd50cd12bafa563649d156abe405d50cfdaa4fcf98daa592a32c69c8652264e4f89f125369f23e4b3224336b26d9aa444d66249ca9508f90ca9cc941ce4ea14883e4a1939527316d3e858d89d0f9938899a95c27295948958d8892553ac9518913253927c5364a27c6d82c9d8210258982b94c44169294a84609390cd4ad64949f4ae3042b2733890a2ec6c496525c8fca3a3cda911222cc989b4e246d4260a7c50b25fb03))))))
(br 127
(br 104
(k 8 11 0x49d170a990a324164e4f42ae43658b9b507162549324655a22d36232b12f84a88f46aac151a4c167ea923282ac4da20aa92cf274660e871379aa324844cc14254e242c64216333193882d451715582c9ca58951547993c660e4a44dc844de4f0560a7c45c4fe1e11e2e8744c4693e959488d26c2567a2565327828c111e8d0ab4a9420f26956cd40fa9fa8a7e17d832718258a6e4209f4a9425c99c1a47d45e4210a9f93a1e7924287a2e3297)
(k 9 16 0x7aa9c455368c9ea95136488954566225e322369513f2f92f057aa847aa1e8d8978c89b2ce8da1f198aae454d4a4dd622329750931464971364bc4c25e6b3756850b247a8595693654ca9a972f8ca954e4dc2963248ca512742b05eaa726e2967a22b494dd3649c91a4ea72a6183510fe46cfe0b377a82f94aa70afa6c9e32a14f93105f294ce938b127d2e4d52753cf40be4ba866a2bd3f93bd449e624b843a347f52ab49b95f25ca59e8970ce4ca969205fabc6e629b1574389f2be4e54c6322d274b82fa7c234811a4cec92722069a56a954f194ac8409719502b510a6aa9632324a5192488e28d0715a94a60a7dea54c3fac48d0fa4559a2354a8126aa7a0e214b52967a5453501f4db519bc85ea14aa59e5212c6329f50814ea59ea632104bcc51a6acd44c643195683d51b2924f151aa2b51a355024fcd4938b19cc657215a7ac841b51b4794f3125a0a550ca49fc867a2b4569d47aa866327262143219e95a2842853e46a5deb3527251d57988a593e58ce52d8389f15a87081a6a72569aaa752857d6d071aa58e3490a5aa328e4c6a6f14bc652b1704fa85ea28b21524a10f52731943ae443ab47a890d063224f19242f5a4a9e461429b0d543936b912911b35486c2ad1425885cd84a12c67ea493f90bd42349f354ad4388d28e8727d4e19ca749e43198a9375243550eb95282828d4391eb913f8a8a196c5e0ea924e25a9abc419d362967b2105f93cc52a03391e694c4814ad3425498996428510a4a82fa54c64bc3c6468aa0e694589512a5f4f9c6324c41cc850ca8b1e54e1169b4bc84838850fa3494a790a252a2d4e244489a41e6432f578909e48b4bc655abd))
(br 131
(k 8 14 0x949aa4bcd53193f27284ad3d4b92320a15799a7ad450b4665a8aa1eb30af548af15ea95684a5ea8715225616af5980ca38a1e2b0b23527082c9d3e25e7527d5e4a494927a0c552543aa5733f06aa54fe2853e4952925e42d2af115b455789512a2be4b0b11e78a859a11f31287290b127ea21624aa3e172d7a92504ad0e5227c8d095479594fc2e63155cc5c949e24151e26f05033a5e5278a553e414b112a58a0a8f0ea29f1949d2a0ba60c9e0a9f5c9112228f6684793f274c44f91710b4c88d19563492165f117589c45355945e169547cb44fd274fca5ead1)
(br 135
(k 8 13 0xb115d171152cd2aaf22e26a2fc54a54f9668708dacd4f509724b5a209e9fc96d3e2e59a84b957b345e9a25c891334b9344f23465a2e55e0d553973174854a1729f1432d04fa84ad94972af8a8b92f44d94a56c84d160c9c2e4ad8a982455259f9275e9153046094aad908254b92b68297a1d664843c57a233350694a8fa56d06431517ac11aa294d5b09353f67a2f4a5172d58cacd4e162a116aad2e44b5569523256af44c8813c4b9498fd465352f48a1e29b464d246562b312a9a935238f12aecad14bc4c8c88cb552e52a2a6095228e9fc942c51e6acb44c90e4faa621d7227e366acd56626e5992a53cb44b9672514e5cd244b52a1672d58c662e11e5c88d55a5da22825395e6522e45d374f8c153c6c6093e568c1688c153aac4b96622f4322f3f8aa3e42f5)
(k 9 15 0x12946cb92528da9e9e9ea5c95b3f12f326528d956770ab454a53b88aab67ea912a8c9154652146d5abd18222b210958a91917e0b2905f9ac6d4220a3d4bb355ca7c254b3305a20f1454fda78c146e4ea1528939566aa5ca530490852a4f294ac54286528d91b1e4a19089596982d11624a8b5284b12569e43acdea22b3149c2cca5304a64a527162538ad3c9a8ea4ab449ca6225e4f190489b6528c8a5304b19392549d298abd5722552f11e4f919979cc97a1c978a956a32b9262928973044a92f27d42a59e92114a5ecc4c15686d172971aaa58cc9c5998252aa6254bd324a5348a5468fd49cc14b5aa29422d4a6914a8d1294953178a5a60b54fe25cb34784f632a8982fd142182fd9ea332d0ad60c9e5f130a9a98c93491a6a8a52ac4c9a4988ca55a3498a4e4c4c196b54fe49d1e14a60c84871495292160c9d3ef5539130f1324ee42c7f32c9421d4a478cb1914a5496246bd43c531a78fd2367a2aca7bc493a3e324c5212c5ea950a51622c69f3122a469facda4894957350eea524294bd62623ca9928468fe5308d338a52ccff4f11a4f88d5588d25cba7712e13258d3ca78b14a686f58aa3d2aa1166484795e8194f143acc5ea964a24f2923c11b454b925598bd2cc7752bc62611b2122a456528dcc442c8d98bc52aad152468973049cc56ce11a9f0da95a784aa7d662acb11ea36a344a88d669631547ae42b4955e94aa9931464b92b432a54d2194ad3245692abd24e7e8ad8ca965e45412d2a56a948aa62918baf546a9d5f17)))))))))
(br 95
(br 105
(br 137
(br 86
(k 9 15 0x1171668b9ec598c611628567453562eb108f3788f25cf6bd097458a0c557a3546925ca159adc0f68f5e87b1a566cf050a1a7b1473dacdaa2162770d4a4f6a91474be2a8b242354c250acd6e1760f74323e47b56420f66ac861a9516e2522864a7b7bacd9ef50bb6790b45c3dadc3d976cf868b11aa42d2f8687bb562e7b09d4b87ba5ca09aa8981897454d5908512c61ab7459172160c6858b885c5d3ab1078a749790a645d8d54c90d3db3c4969242e4240c85c851e22c7b117030ee88c2e8a40c7ea2b0b9b88b08b81a75aa25c9895588a24b1216a186add660f685bc48587b42d1ea290342e6e0f6a186adc3d9515044e91f1181b3d5225c42d2f3719e3d9151ee93c94a2aab1185a3c3496245d23554f622e5e545314bc12f27aac46170d0f69784bd544bcbe16f15e9f46a97a254b30f15488f18c6f1dc8b9ed669911e4b89722a788fd4466e8f2b92712f0d12e4cbc4f6bd85abc578e2909ea4561625c90c2c67aec1de42484f14c62e7b4a84ed2945cf6b71173db3d5212e3bc2d7a234262f73d921434868d590ced17588b15e87ea5c7ecc44bd2f1512e52e62f75b9cc1ef210f17bc5cf622b0d1ab2145d624c517435215b92f5e9f516ff)
(br 93
(k 8 15 0x25c8692e8503da55e2262873e498c0c12a7b50c5dfefd21a434ff4db042ccd18792591808698a54549f60604ba49f4328c22049695598819f4b368a1e5e254409254c5e27d8b84b9f4345fa1a2194d159a1e5f372621f487b0a4e222879ba3c888d14c65ef18586887ca2a4b8aea116b3181cbc207314a84b9163da84819173168bf5fe9907aa656a49511548819f43bb052550b3c5396a20621c98d5e1aff5883e46d43acc409213c531599f428ecf59bd53213111df225e2398455d2f308ce4b59a1c7b10e33b3c50d2f4348bcc48590b2923692e5eb34393b3fc7fa1d173dac52ad5)
(br 135
(k 9 13 0x84ad440881a88ff58a547c966f510e3e4cf9b867c0c254b543be65240dfea10fa509663d89b1ec8b7fb442cc949ed234c88aa858667c946791e30ccf4e84a87c87d8aa2da2b12064d49ac75f2a17fbf44a56608b7c9a2a115b978619dacd0e3e43450e4590310a36b448b4da85fe0874e87b20659a1d370d5889d2843b90e40a9c40a6d9ec113213250c0d9e9f982598234a18687f4e9f48a9f2c39583ec3492831a767db0a3c7c88ab44f97f8f910ab39489798c7727e19e851f5673b86a84f621ab121ac111e344897fa649d9329b925346520851f5a3430fa893e5fe2c48291ad186aa486921448f559838bd5f23d492a1a7d60a7516b7043cfd2a27e31a9c29cb0a6a8731a85f23d49d25419e5b43a86061424ca1cb75987d33cc39583b8575eb214a44eeb27acd5f2a110a58a5407f50a1e7610a952868e26443a859e21a855baccf62767b21c6190e1eb035ba74454fa434f943a9c276b343a641ec992427cbddfe40cf93fd4727e8aa06242997cced0e51c909f2f761a8516d5)
(br 142
(k 9 15 0x435ee7b21c4e89d24b1740c92be4fa2154222aff68bf424a9d3ea1ac11030f9509293c552f792886a143e90aa92464b9f29d2d62207538be47cac4318ea439f2a10ff508a34eb45fac30929c56652cb3519115a87d206f51370d6092f10d3aa0725509251033ea1b1154b3c1b4f90854e9e2b30f72a48b99f030b152deef94e9031eea91eef978c94fa0fa4dbe4b340c7b8ff81a1497ad41f259897819f4ca5a92c3c5464b90b579032cd3675508a1484819f29b8f940dfec17a89d3c5171154466e78c2c3a88b9785515e6509b509d5faff68a64274a13dc5087f21d3acf8190d30e561663e4d10f933e97177fa84868cf45d2f7faa4f629c3ec5c61c7c1c53a869ea2c4faf7182436667b87c96997aa47c9829d266b6ff4584e9e243a847f9e2d1152142f786c9459952689374fe1b1185adc102539034dc356a10d45a0659a6d624944c62e5985bb045bacc5bb3e067d2863996681bd53a40c819f459a06f54c89fa2e8107b7b84d7fa1a1ecc321a872c88bc2c968b0876099f0322e6796e16e4cd21339f43dabc268fe3f50a3f4ce8785acd42d5)
(k 9 14 0xc1354fd1fa6ac5c4c9827e9aa8b0c10a12a4f6264a945adcd57a92516c3556e8b0952f4a913278be64a3c450d16427b3e8a90ee484faa3078c94fd1f2d53da85863fcc308f4459eb34dbdc3460a274f18c834532a1132b38a8a113a1f53550b45fa2f4d1888b33e4bd1827c8992dd669d9289545c2764a1f52149542f9232888a18aa42b36ac2c3c4f61fa929f5626a83ebe4b52cd9e16654bd46a9f56e2c49d222a961931224f91f2516631708a9f23e662b145bf5fe3d4585671907d598997c92a10eb345ed73117a515f28c9a3111a22c4991324eb4444af662fd16649d7a3d4f75488bcc42c4fab34e9172cdab25858f92cc7aaa46a8f144552494b524aa97cb0c59b3c14e7bced6e1ef3b67c0c3e5037e8f940daaff13a9a9f2868b52a4bd3e49ba7e93c3622112bd7e82666eb36ac2eaa831aa112a710a46a856e1fa608a728dab1714647a2297833a85aa4452f3044ea8cd525b3c4bd4e45d3b355ee1aacf13a8689d6abdc96b7031a3d525184ebf4c15893725ef1097598f1519d498878b45fa2ce4a834c83ba6441916b1116a12beaa9ee8b9191e29937a8daa13a86a5c869aaa312e4c9528313a20b0d54a2d6f0b3e8fd3543a91e28daacf4d91114efd0cf50b5453adc889fa13745a85aa25c929ab27518d12a47521b055bc2d872b)))))
(br 122
(br 133
(k 9 17 0x2b4a487d2d48141a6e9924620c718f88f0ad47a1a831c64e26e93a0c989c50e1433715a3fd43272fa7c549425687ca64a12a4609424ca7c49d3e54916ad1274fb45fe292a9142750691b47d1d66e38a7c3453225a71345528326e2a64ead47adc27d8e1c4a9465237b9531314fa744c53ec713e68d3e4e0e29712ac78f84dcc30d10f1276397c75308973fc98a32c738a7c2ce6299568a32b421b27418e215b0d9b94f49d372f89d1c50e9f11d1a3274c51f41824ed1518873dd667da487cad66e99608f90266ab3123e0659a1aad0b3434f91667ca66624c4f938a7447c8f38aa49ba3e86886a149d4f89927566c1075235520fb373fd32d15bce42a56e262f940c9bb44b34c868952b712da4a642dd5222aa93e4b311a9bb453218ea32cd83393a82756e584ff4cd2454942142f94c89960cde1e102478f94ec9c274e2414754ab1c4e9422760ab71313888750b0421d27478714ea6e11e3e942f922a93cc5fe994f89bc0c4364e434c70c23898250bfc86c9e9a21b4f22aff49cea9f21a49e92b70b398a655b2f04c55ed14c8f9508991665494210e9f60cd41766d4c8854f85113ec15689b9b487508a154c0c21ca921e4f90ea142830c8721c547b4ab444e66e2ec549429f93be51e18299262609433524659899988a124f4916e4f9b5830313e4c5399b89f93be48e9864c8b34fb453a0a93e8569527d9390e9f63c9425a4ee32b3408b320e6204aabc832ee62f914996a62b34c84752e25d8e710a25989506193a358f315696907d0974724a8759a6492892aced22ce5a9d6090f043c3cbf3f12e459378ec348ec0c0bb2d87be542d5)
(br 129
(k 9 15 0x2a4475365d99e43d8626d3ea11768e8a11375d95c9d9188ea859e26c8f2753e24a8725c43848543159bc3c284b39d89ba1c1b542ff4d99c4b936599427505a9425729d369f97a6425dfe49c8f0778ad0c25d172f4989d2b6ff11f399fe97a5d3e52ca19673b09720dfe49d1ebb67ab44e89d17737438bb7f92726e1c483496768f05ac866e7b825a1e4e15b27475ff4309390e9d13b0f1d54249d3729d6a56cbd2611649d069d1168693aa71164350e126459f43a9fe86a1e3aa12b456aed9e25ea710f47d3a9b91f4ddff5b0993c91e4344dd3243bfc38a3d6a9b12323c9188f93bfd0abb4fb0419f431f6422872748c47a6582087a665e871769f043d0f214cb3d6627c5113b26642498614fa5cb32962ce761dc9749d76cf569214949ba4a9b1264f99ead1162b7219dc3c9d867d5c67d0eb63053f296cf19f292869ec84e292c7542d501c4c187a749911ea10754c91d50b444c93ab321a2862a59aa4284d13f8879c525345262a5062b44c9531525e6e4b9d93f22a455873706798353399871f098c843ec566e5053118267ce63eff12fa493254cff419530c17fc7c389321c51a5acbe3a4bc731371f51f4bbfd5b4b0cf908cf9286ac947bc767e1c4cf29e5f6b03fd822359f2111b159c829d82678d559c861e344389a2609763a0e28d2cc5156ced16b7)
(br 127
(k 9 14 0x43d6a16b1516735c8d521426725d17210a13a86d2a45498c50a2e3a2861ef91153a8579535322e3a0469ad5349272f94561ed116b1435b3d93124268c8d1522a87a46f94da7c4a4998e93121acf0e286be41a445a66628f8679a4818683b903437cad44ba4625cc78a838d0df2a99ca8c2b67b4f8459845112acf2669f13e67a861a26212798ca6867b6383da548b2529f22a5aa6411a34aec2d4d27b4ab3c9d848cf6a927c8b4ccbe42ad0f9549a23e49f344346b6a93d8988c2831c48a932d14588fab42b632909398aaa4549430d09913a7125ea18ebe422e3a5091547552d1a584c91556d5b21272a69218aaa48794254b4676b710e4c8a104cc74bb4593f31045ced5a5088b43d33231422b4bb43d2acf9084849dcc4f6ad638968af93a85f22344a9a4510a2236769185da559f211272669da5c7cd2e6e1f267c3d2aa186b542b49923a5697731ada3e13ab72643a976cf9b856d2c998ada483b9ba2c818684c8ea5dc542849997a4619e3ad2e6e2967722e871d132137274e87122b3750c3df223a4ca8443d1d4cadda2638f721b3326620a7117e868b087414e22f83aab44d5332fa84f75b0d14350a4144ddf2995aa6c508d143426d432342aed3ec1)
(k 9 17 0x6385358e7b5689b21c81274c76082850e7b24260aedaa4544dacc6395a6a9ec2ee4e135054db06a69f1aa22cc749815d3218e2ba15829b4f893d4d0d15ac73dcbc5087ca85aac30b3398b33e53a3e5aa2a42b4a941c34d53d8ad11e86aa438a7443a6516b7056c34398ad24e9fb5b54f610d5093ac1142d51aa4eadd163053609f60c34485274c893a555ad55db3c1426893a63c9431cf65d89aa3cc74db041427b43b5423d763d850a3ca6a0ac14dd4d3e0c14da7c4c8b36a88b26d82870a943927a9a1a2b58e7b978d56183d976d505da1daab3045a85aa22c50aec9b60c359f33127ada4a4e95a29c9b1362ec42a6d4f0d1369d60856d422852a2bd327b1325694233cee142cf53a2c256426089394f214caedab231379087b6896624c59b3d5a09d7c8a1689668708f275f249c7ccdca78698e9313a264a12049d7c89d28440a9e1acf6089d09d60c3423e4221b3f36961434f6a922a5093211e9928582d10990c2ad4793ab35b8509ec6d176cf0a167a725da2c22d5a29c67a5443a6e53a2d430d07d4354e18643d74539cd2750be4c7099678992850e274a15bacdab3b0b333e429389d9189d2a49927e4a13f1f4ed6e13b3949c4fc7c4fc8d8204dc8d826aa7c91923599234ec1328b9199ed59098ead8485b89b67c9c17c8b1829b678d561ccc474a6c9d6f4b19e153395b9aa4e51d60854adccf56cee1a0c7354f626d821aa7b306a69f0733dadc6ab0c3d936039c85aa869ec186a16aa2c9ba1b3c2b4c14e9216ac8c31cf6678434f6a93456e0a167a2c50c34c76a85bb44c760cee1ef7))))
(br 134
(br 127
(k 9 15 0x1f485a5450c744e97a184fa2d51227440af6921f4cf2627c8813eaf50622a1a59f2104da16615acc43d92e8a93b679f2814ace42256a4e9526896250e3a0a1a6d2c5ec2d3e2748aa9aa929a2169f43d0aa127242ac69243c45d0c42da287d34112b59888aaa5a23e51558ce66e085a15a29f2724fad41f69a07d9cc554d68aa43c90a549054f84c5a28522a7c9f672b141adc5783b9445e96e4f9e48d2f84294434ce49da964ed0d0619e791165da16614a842cd2458ee9304194516b70d64592f0c33985af485a7e6e24667d14236731516a67a2a24c9f116bd97cdc678859d48d8a915232750d2b5a6a0c458f65d99e5790b1ecd2959094d2bc4987550d0b4f94b4ed0b5b97c117434990b5b90b4fcdd424dc8326a2ed0a5f2d63d97695137a19434ac8c1e69622c959d9761173720cfb1558ab44d85ad2c2850a5ad0e3a28649a861e2c57642c49d0f4b2ae2d69a176874169f33050a14b543a0b434f88912f50e3a9d2b413643d0d1a43cad162bb3ec5427d3a27d5a5509d26e1e2c5762c55a650a18e8a126e1e24c8b568b15d894d2c9b142874fa169216210e855089b2856b1d126285162769333d370f03ba4d16ad07d4995a21d62bb0a13e5160a1a6a7287858a15d85dad6874da7e6ec11764f93623aa327d822ec9f588b5d0c4fccc18d0e45ced4223aa31129f05da5c9b3289b27cfab10774293310e9b07b3a8c74b4fa84a5a765793b42cbb2868b2fab69227c98a6c26d3ec11762ed2e4d93eb1116216459de6258ab413f27486b22b49f3e8a5a7e6249c971834b8ea866e09f9898444a049d86926679a699e27c9ba34891a662ad0f23ea62b1418534d3230d2cf0859851b3122e4e51910e8caee62b1073a587b3e4cf87a852ad5)
(br 133
(k 8 13 0x13f10a5ab051116249d42d5068942c193c94589a22c4a192832d648f2de222c4a16a925297110fa5a91b3960cdc2f42d4891459caf66f114789caf54649d171279084a9a47998937888751e49578af55a26e8ba0c4b8c72564e3c84ac9c46cc4c2ad0bb4aac4989668ea85aaaf0974e95224ebd4f8448a29d34422a779b88a92e7c9d49f93a844e96b114789712a0eaa192c9c92bdd4608b3e4b22253e9d10a474da4b93ab120a1f489a689ba2ad19c868cde568e8d1277110fa449a33906d688d19c869aad3506a907d2147506d1de6f2ba691d27c4ae2a7592a856e28ca88fa26e75aca6217c978ea85aac3)
(k 9 16 0x691b53e2d5f2c115a0b3438f6a16aabc2d5831d092b44b114d95be56e20457916a16ab0c4f858cecf61ec9f59853a4c3da569f09aa14be5392ab19199e4ecb116a4ed0aa15b850a3455d9e652764dad4498a129d0e25291a7ca68a7abb3d3685608c113eb114d33e4227d62ad17648cc133e561264399e812c443b0676a729a3094d48d62956ac249294e33e864794b19f3b5b8b10a5cbd3b5999ea16a89f2749da0c274b13ec9453cfaa72969d8b52154e2768592a8582061284694988b2853e12e599cd632f33c1127324269568ad5882cce72b50adc4385dcdd264f824ebf2b26f3b5b895d5d9e33ca70b550c7495a7c4dca7498a74f99ead0b1454fabb97b044f8cf5a841a4c9f255621a4cf246a699e610f2b156b561226e2ee5e9313197a4e9f1254993e8f0651e4bb43927277370a78e87d1b5772f499052848d2d53ec124612abb9786096221d432f8e848d429f93b553612b53cbc95c9c3393f3708913e1ac9b3aa864a8f11533c5265e7d13b4ad9f5911f4bc7542d5036a74a19d91f4dd1624c5496224d43250b112e398daa149cdc4ea9e56b761c0c448f65993e224a69064a9ecb38b8f92cc569634d5b87d09f20e9695c5ccf14256895d15553eced8233c98c5c56cec12b3b5884b8f7174eccf569cdaa24a8f0b5286627cb54878d11ed0617c8324ea72cb041aa60a7e4e43c889aa1b5829f1826ac766649d394750f9d87c8a192a8cd513ec195b3d364dc589528327c9d99f1d1065a89da0d1d549ec1d51d27e660414a9d492c7676a3125092c3e867bb58929148ea742a4b541d369613b394c454a7287d3676b713e26d4b08b9dc3d1d50b5586f7)))
(br 140
(br 127
(k 9 15 0x2f51d0e22f4fa42d2a9f18620a894f88167845ce2815a8cf0e2c3216a19861d59e7d548cf19e694c4206922149f42d067d5e83d9f44ba969dc7c19c3da7cfb2317a63c54618fa19c8334b3c63a2e106695ecc52b391622c5214e9170ea429624e96b4b1430b4f89da146914367c7467915909f55216a6913f3126208367ad4d2711521c48ac2d3e7d5e90b09f42ac44288ac2cfaa90ea52d0b43d0aa168adc988bd3e9352a4bd0b541c84d227c30d0447a3a989445eabc9081c62b0b5e9f412b318b98e5e8752d41773133d0695909a42157a0d3314aac6720ea9f16e1d53e162951628b9dc8494962c71620c6454d721579312623ec55e2bd97898a2a3aa7c284b14c53e2629f2c51633c789ed2b17049d15949ed3ec712624cd63c48aac516bda1ab45694248d621ec91a7ccf2c52a2b4a5ab626291a1d174aac58e2c44acc427cad459372311510aa322a98a7ce219ef12c52a3c4b14c46956d2d7a14258c542c52a7b1424e850c5531428bb25e989ed2b4b05da15624e875508bb4ac8da2fd29652d420f74343824cfab1274a12623eab4569423a8589f4a143a469f050d6d1f4b9392ee464ecb898c87162bb9899e959085b47d52d0635a7487a3aa10a399e7120d3a1acbb568ad475428b11623e7ba59769f2863da624ec4b9ee3e28cad679315da562e112a312645d3e27ce24c52ab1034ced2e45d3e07d9da5c953dab58ed5)
(k 8 12 0x12b10a28443ac5662759f1d19e214b55b8957e8a6ad4952ccbd4783d93ead63867a7c890bb59ac44496667ab45891221d1759a55ab0913a928a931cd18888ba74a16a85e90e8f15ac72420ee63a4d621769543b56121374457a8f09545cc75ea8c223371154792ac73c57aad1422b443a85662743cab58e26e43acd09117588bb43cc52ad5578a31524fadc2554245488a5d7a8f0bd34511478b5274a93456f370d15b86922a7d09f4e97b3197bc45092ad561c2c2dc9bab4e6254a69625eab58e444fd09f988c78489f8ec8c0a94fccd2b4791d4ad46cf4d8bd13ad125226285a7d3a29f0b78a8c4ebf42753e0f72942d52214f168add86f7))
(k 9 14 0x479825888b19c9d92cbb4c96f030c123d3b0b23e9383ac745da3b3b48d0e047be64b2709292a42aee624963b2f4992324b052624984ccc53f117b82a7118aa4618e85609f29f24b1d87a6c9281d6924d4759ba64951312cd322cca34e88fa621d566996385da548791549cea5da6493af51f2585abc5544ec96221d51f08f4e892a3cb78fc749388f8888fa5ca77e93711f39aa447cea26e9325a856f2b819250a13a93f1f24e8f8449f32710a51bde4a9d3c45493e1314754325478a688592a84a95bcde161eca73f4b71fa4a454943153e56f2b2568e850a3d298aa472587b0c9087d8a8a1293157e98226c454eaaf10b4c89725562fd304455521f52eb79c95b4541d5325254212f3758bf4c108f509320e63ea735b4bade3a18e7b0d2972b64dcc74dc5426d124b89b11d3aa8692455314abf41f62a45696858890fb150fa7badadc16e6e52ce64db053eff)))))
(br 123
(br 97
(br 131
(br 133
(k 8 12 0x8109710258ce4969d3c447502285e2445191171d4e8f511d8c91d7aa748cbc420e5a3d63ab954cfc064a864f499689d071509d4b509f28d3a950b5418a164b56620a1a2a044c545a38652ce729d3564af9031a754624a496728b3a8a90b324a8ca23553893942a7506085a6919495273aa742164ef10b23ea62b94fb444dc832550a10b4520aaaccc9dce64a4e46ab243a9462850514241a92f142a7e4e49c50962988eb3f0b113e286b3830c66542cdc519521426545cee3b0d1124292e515162047d51899c652d10b2505ca2ce24287d2e478c3547393a8f124610a7192d147888586c9d3ebd)
(br 157
(k 9 15 0x2744e8c94aa8c50a2c5187545af422d3a53946d10a329cb107551ae47c97a5ca1a68a74949724161a959c840a74b12e4a115f40c34929625a942f98e86aa8427ad57ca543d92a6ac35932719229ca31425ca2e3a27225351878974a9ec3d8ca8b868830f642c3c5894e51ce5a28d13a475255091d4585c9628b86845ac42161ea168adc338ea163553c45e96a4e90f4293c589425b9aa4e8a14284a97a755198c788a32dc33a14ca8b868b1a5c2852e4944f4e9c4d51621ec895a86a98d4267095142633aa8c14265389aa8b7c8632f4b12e4255469397a5c9d4a8a4e4a492a750d2e4d5afc76069b14e215063254649428c6792be442c34aaa1a338751c4858ec0d362dc5552d435253ad1c689727a8b992a1b391ea2d5054b4e2b4c3caba822e50da890d2e471b6c75163d44a961495421067510695215251c5a2272aa906d17aca4509a21d64af1041ca51d7a8956489cc14f118c34f6a9)
(k 9 15 0xf111250be4bd13a2a454e469d9cb44475470311a28289788f117a71246d14e875409aa9f28e689297c85e9a24a9520fa713454329a992d12b2959929344bd152b391850c950d0ac9eaa1688951fa975e84a9432907d4bbc50d54c3c5092a54a1ac999896a0a92bc43c5522a5424abe478af44650278b46b67b21e10d42c3caac66a619e1ee523aacc8c83389e8594b44234b72a5062a4eb0d13e495193aaf68e24af91f254ca50f898710d5275faf928a8c8a29c5112151a2e5fad12322e5fabd068ca5eaa99192526e1aa428e24f1526794a4b130b95e8b1252929d5a225a92aa5ea848f59192d4a43eaf6270f119445251ea42ca5a25b61a2323ea14715e85c8e329496063f45cc24f591a7c2a5f21d529142f98993f81c76d63e4b6a82a90a29d647471054b63e8c903928ab9c48d2a4388715caf6469f1a2818275a2fd3d647391f22bf4181c76b68b23aa389bd1c3a93e67ca6660eb1d0ea1d50a3ddee460cf0f10a3c4e29f23292d1c1c48587c4c1c53a14675408715cc8d7a24a98d1d0f26f1d09d388ea24a9d5e87b28c71948756ac8df22731110fbb8850612850a9fb5ca4aaa32575392a45e94287a328594d1e1a1d52917a948eb232828888faf75f94885204b9356469f139ada4e274b93547591c76069b)))
(br 106
(k 8 12 0x8793164a84574ea87992950788b7a0a75125c8b733d42285930303eb25254e95543c4c55649d46c94a8a326c45c3c4492a4095e4c53a4c516c950be40e33184891aae1e12350d3f0944c67c3c91a2648c9ba2622e86cf87a864227e0e2ab9199e9d11f4f89b8eae4c91369aa160e25ba4b1d4b842c759ea181bd490a6214721146814a819d2e51a0467c44289434451b315c8a311d409314451220572971065c93144a6c40a7d6a23b6b102224815a90f42cd44fd0c2159e1927b19e8ba1a34b713e9b121494ee8e898a8c90a2c9764c2d430d)
(br 91
(k 9 14 0x14f293fc8789f828eab9087a865240d0f7889f116a95cc944e8ada5c4e972894f844a2c789ed523c4b9688549f48510af10e24464a9d5989f2a43aaccb91314296a27ca9344eaf1044cd6862a4d1a6bfe17191a22a4d187838a74474b99faa49ca4ab3346162631d23a2e45c95250ca67f251252e52e0da712e516475394dc7e06f50834f92e21492a849d5985aa7d4d13ab335892a84b3166a6aa4f6494588ff54a0c4c53a1d69ab9458b327c9ca9b4929a58a0c28c855093b2514d4c53a534eab94d8a69673324b3f26c9c9924fd118e8752bf1d929255363f4b81864963490c954a0c589a2a71eab91055554f1106d589524e91d50c942e4f59c993310a91d5e23c6720b13ea0c689d6aa14f218783eaa4b694e9d64d367604e952752f8a9418755cce51109f2d428aa4b1a48a9418755cd34284ea0fa36d3475aaa0b2585c347ea4a3f5921729b0f192c741f4894eb2422432911448e28b4e878d6c8e9933142dc4c60a14950d3daa487b442e5521e25ca1b118ea1e64a2e7649464cc44953af90855088b4eace522843fcf1434f6a9097549213d49b1ea971e24bc3d42d10f15493a4352149512345254b8b9276628b050c355226c328e28b4eacceb13)
(k 9 14 0x254bd2a4818ab3c567254c492a631d1564e93e2ad2a42c8b2ad5243c9f5ec644b936538b32c442d6747418cf2ce1e136b342d3ed1098a6cab42e6e538ab20b3b42c26ca942d19338892cccfa1d1d0616331156b333e3a26c5597b0b4fc34988bd2a64a12aa9152f92f6aa2d492aa63a25443e52788852349555aa487af632152830952a6530f68812a46a156225431a6c25677555a9134ed528310a215522256b1d869ec5a9525ca3222653a24b52a4b98693148d0b2471f2665ea170d4f82a4f13e8b9988a92524e9e2f950c4c509e30d0813a9f21d49b42e1a4357226a40c0cf94e9293c4852821ed42789d5531d20a86a468185ed6c4350b4385a7e4a2869893e5cc2c152a1c860a48c4da5c3e92acf8193148cd185bd42e60a17a68a745492a5eaacb9069254b91f57aff9185492aff3c47fc84bd3445e9562f5733f85c64b58978f8ab9f94d07b3e92acf07544a6267aac4e97a2544ab3c5cd35313aa6e662a4b91053eaf45497a4a9727508d3294e4c52ac99d94d4c4989dc5ecfc494b9256627cd0e170d9ca8c2e61e075acacc338eb312e61620a9f2b248d730f8f8b923aab0ab2e67e1c59ebd13133d72d10711164299ea6494850e23da56520834e8bd429c43da5556b30a94e97224a5caa459a55561fe7113eb95e8b90459363dd9d064fbfda3238c845cfccf23a4d4c667871136a13aacc508509d51d988a10cfa5c764af921ebd1f250ca26788b3a89aa6c428ce8b87b4407550cd41d5421d52b317c9195e81d5173143da2ff0cf43da25eae4067368f6a19f97a5544d61e95285f2092a2d52525194e9c4194ce26ac915f9aa926742a849559aae26fd))))
(br 133
(br 122
(k 9 15 0x23d631921b27152599a32d0abaa8710fa4655a5aa0d1e68cc41ec4eace322a4d113ab3969179889fa661ed671926b23028cf25f7f8639fe8548d4b3dcc55b430b315581bfc8c8ab5998e7b9889f2a493c0c2e65ad10a92629d186328eacd6e18f3153c3b96643440ace862cc4098e7b2e4639725f9fc6454a1a4b8d198c9c2a686205662e5a32351ce49aa622b4207719ba7e4e3454913e599a3319189aa631716668c8e861562acdb0326286a7cd10ab206064dd3e13737638a3d244e9035b0ea4c9574f59c741465c9d53e0eb49599a3239cb049692748ca4a731d8192d1831d63851a9a7b2728b8a18ea5c49d928e9279cb061a4dc4d946951331d1471723ac798b5448d5614693a744cd2330536ab24f374f8a92b44e95a58cc4559434d52651b058e28d43081285469713e52c51d4502c14c62e2dc48e6b391330f0c7988f6275829f6892350c98ab4918c7988b9182aba0c74918d19894126ca32ad833981882a7299d1c4ce1e266734f1428188109932b04b1a492d43c9ace5a209999d1c68c3c40832a65a339b0a7440d144cc47c0d494daac1f58255962c759c9496a3a11e4e92d2a71d8989d304ad324a1aa6a5a8e99579230819c93f2547537495989f1262fa6e08f5ca4ca39dc758e10a9f0994e8651329d28e4f310b927499419274fcb4638995989fb3c95a22669f1929c84f1ed3e93192549a2408c9318851ed3ea309328d519d864b067212659d2c839882c5314e49e284ca939bc761b07)
(br 131
(k 9 17 0x14b2666292be4d115abd15a5b896a04f14c878d84ad5ea8c3249f95512f1da4a4ebe12ba2cc52d474a4c9532465254b57ab30c9319f26897a474ad23a98b258e2b456a33530fa0ea325aa7d256629293122d5af90832b64a93a3b0d04c48f4364a759cb444aa4a465924de3ac74984e983390f6b8ab492a8e24a7b56a64568ada2af496a62c91371253dd2d331d59abc5793e8e82764e9f6891d125254759c8b51d4d58edb61a254d521a7525a78ceca0a5a0eb0d2d5e34d21a9d9395664f059589d0fe4e8eb2b0fa17ce223c751f47193a7c0cb4588a320fe7528b11465e2ad5e863c74ad15a254eb2b0459d552b720a414869d4be1d4609be4e9f11128af13e8f1478f18684ae8af15687d49d3ebd51ae44192a5784ab2492af626cd13e4a91d8c83a93f3128a1d4999bc745c83aae53e264a90fac12e63ac7119494ea1e3274faf6924b4588479e263a64d53a8f1116d541875254b54fcc4354bd17b393a8d52744e9aa7d419274fc95f218c172b54f9d44c53b17251967473a8790c739555064c53f250608f14290d3f270a5ace6e9d89f10a6328cb3a3c761a1f444ccd968fd354a29ab498ea8496aaa28af94e98e142f96a85aa7cd5265e2354f14acc4aaa5a668a9256a2a0838a043ea3c33a74d55889928a7c9527527d422650560c9449eaa8294d4c5e30d0c11c4b20ea82a4a9f5083acb5054951e0ea9f2566230505146f186ae6569b)
(br 134
(k 9 16 0x7b8ec44c126260b54a111da5adc958f61e27b4ad16444f95eab4aa992485315681d4854cc76222f44c8ea8e8bd1ed5b4b92acc6a97a445e2a30835b9aa25c8b2723469ab710ac116256b55263e498a731951858b544b88caaa68d356e15b37608b52c4ad6aa4c2429cc669a7c84ab542d5064ac666260a8cd2ff1926a8895698232464b045eab5662244955341a26f93044489ca2292cddf213c56bfd0560a4c3c63a5683ace51d2b526649455eacd1e11a8329222e813450692a4c9ca2292acc5989341854a0caaab64b431315691d888f94c5aa1d45493250c74ad929253542b64a93c46aa445e3133d85e95a7b1a24acc4c117ab310656992305319c859c853178d0caa9e31351abc9292a59a863fc1bc6a98d6255cc66e1053da64bd08b31cb34c8a344d275ec444c566b718ed50f6519fe25e4e4943446592a649598ce4ea26498b54c12ce7b1aaa3098b46061333145add0618288852e8e790c2a192cc4928893e47b888b510521a1583274f83e64e8f2728ca0ab71f23e6aad52a29c9514e4ce4e60ac11f278a0a8ca8e562c4a30599956213225d6f6928d43250b149662d512544d375989cd1d4f0f2898b544cf74b98c444c888d9d133d84f966992ad6e272672229ca3e6ec18ea6c24cab27e622f52e156459d49f25e222327885ad35fe5ea4cab5684a9d49f1563fd3e8913e26d7a97519310d13c69a989d41d69a9cc142852e3449f22e63255b8ab224418b12063a4e6569708b9c86da5cc5aa13e4f4ac0d29d2b5265593f25117444939374d4fad45589b28d02d513e46c1582b9)
(br 140
(k 8 13 0x4d8fb1d0919c49aa253a2147d5487d5e87d0bd3ec8d314abfc27d2a22e81262952a4bd3aae43d97a262952f572057d4d1e9307d4c656a37f83d97b1318e5eabc9888b255265eae44f97a10abd49bfe86ad13a89859a74f14d9131c4f1669312f5fe4157216678956cd15b4c4eaff131368bd82ae67227cb33445e8a30e2b34e957090ad2d53e5497a68bfc4996624ce241b344ad313aae69ab715618e54966ab4d9172f45e8bd0fab759a7457aae2644c5b9474125651c8c28e2e5ea5d722e59b251559f84ab1c255365cb46628e8ab1a2b718e29e95559ec9296a1ed2ab366866accd119aaaa4a56af62711)
(k 9 17 0xf930460a74f10b14e98e78cc4a69f226a93608aa9239aa629b7ebfc6396ecd051cc5fa2dca33060ab909f478bd4e8509d4c703199d629d9888309b98f434c8f62ccbd1319ca4d1e75578b32744fb1d9a12636a3c0da9b44adc0ea9d49b04a35cc94172b74185196731648599235e8c19ac247c857994f159cc49193117a7d78c855a0cdb0c244b676669e3312c21f6923c54398c5c9193622cfa1f52a11723568c91f478ab43c55b431921365197c7b7889b1ee869598c842866a9087526466aac4ade250a6c515e2a30f1519374398be5aa4247d135648a92ce3a10a6a92d3acac59c7536166991d4c9354fa1aa6498c1666766aac2ad663e55e3e9d6aaa11665e854967498e8af9aab45e8a8cae5a8eae43fe6ad1162354ea4c8b933556264ab132264ab4aa0c3355624caf26d427511655ab5f24d5a22c4b723a56a64ab59cc5fa2c4992accd2ca6a899a2855ac6aaf917ab928259662d12427c9455557a485550a25a8ca55cc566ad88831a846a97a7d2e45e8992dcbd45a6c3055e5caac5b87d5e956b30f9918aba08992ad66167353e6aa830f93051e5052d25b6f51566264ab3544e85b559aaa29d5422cd9a52445e5aaa92d5551f611420a340a64bd91d14d53e923305732b142293452ad668bc742acee4591e2a4bd2968b3e8af50891af4f9aa94b23c4c97aaf59ab64b13)))))
(br 129
(br 77
(k 9 15 0x86ad4b925292883c9c949aa5cc7dea47d2752e1a9f11f4364e0fa86c9ca0c7deb3910d2e4ea41c8689d1d5671349933139a0c7c8985cc1c92be63e41e1b4b31c74227113e4849728e955898857ab04ce08fb05eb391424e9257c95711b4160c756eab11e2aa8ecc4f9889aa3d415d6a53d5447cac47c7582304948b11d64b3921a1aa92b0485a0925355e21c4c1aacac284b9a88b92848526471afc760e1f2672627ca3c15586a748ea148d3392b2ab1d47b05561aab91ea86ad488a347a9258393141e1b3910d344d2183094351a305aa24b07a0a0b2b1134ba0e21a1f5eac14e4435e260a63252be14329356830736c756f3b01330d95cc4f90858f9317aa1b390aa9a49f869a34d5b8a1585434344754d86a5cf96a82ac9990bd46a96246c3424c8f2dc236aa8299e1a11b0568cac4de422af372534308594d2e1a9f1ea2ae3e555414c6269cc7582ff24a1429f474a30932ae72264214ceab8e850a153ec113e1429f298a092aab0e25894260a7cce51b55ea125608d558942354c15cd442e45c982f59c93d1ab49143252e63b5f13111af59c909958292b1afa763a475aa6f1ea98a8a3a8a10f2994091d255254c58e2f5722845063a889d484a3a996a898dec17331a88a12f64f632aa2f7175f94a7e0f23)
(br 85
(k 8 11 0x28cb726a5b91ac1135234b7608956ac2488846d55354958219ead08960c35ab1308d33cb3568a10e2cf6a8cf142b35b8929427108122692a16d620c8151c9c2cd0ab760bd42aaf9222cf23aa16a8d5050d059f2b2aa788cf50c764a24f25355eacd0a947941519254450d5b85064ab723a86b54da444b7988d591854c94ad071285ea0fea14461ad524a5488d3561a2848b7aadd9e3d44fab444b54b71aa86a3582b9)
(br 69
(k 9 15 0x33c9d95f26267cece6b72a2678d55b8ad33cb79d81273b56a344e93b56adce7070a892b9dc1d261ab1d4c494a3a54647074f9252764ac9f474e30721ad5679294c52524a82c7c556524968282cac98925445294760e730758692b83ced6eb916e4744ea56284a98eb3c959318eadc5c952173113c56e9f83b344a51d838a30e6ad142d5918d58b86acd490a2f436788ea4b3f0ca4e9415cc7c54e3e52e2e735b8474b192a0e6f20e41e8693142284d59aa86cf1318ba4a506422749927292a5c208e2cf162a0c1e3ab79dbd43542e6a3078e8f96489aa86712222e55f83a868d568f13540f9a1bc526ad0f9469434d5aac98b894d4c08b2554cec1f325356aaa0cac788f144857e22494d557e829d24a6aac4fa0d5a0ac5ea1c4989621d5e3252760b263328eb11355731d0f5aa9e20a2b11ea8d3549886a91b3b57e23553e889184712626523a6a9d498a3572ad1293e8f19887d869ea225aac95bc4c9899e286cf7a898a34f51124d5317cd0d5a08d3e6731f26250d318b8a5a5e3ef5068d363e192b0a0cb953555416570d0ad7cc4d6e2dcf92462de3af529a1432b67c35aaff)
(k 9 15 0x91c1cb906a9be4654d2311b414f8a0a0493902d567bd44343891af5344956796e234d517a24b074356eb9098a36466a96e3449567bd67210737af4549555eb3d5a1ea9933c7aa0eb78e8952aa50883a5663130989a48d355ff0d0de25cc17f96e2559ef564cec554f19d87ca3a6a92c494d525d059e1aa86adc839aacf48e120d19da8282add72081678632dc8d608cf172c182c35ff2b07aa0f4b054c1d9b2b678992743d51d4b9f44fe8250505282829ce1224a9d66cad6eb324a89a0e0f956c4cf53fe864748ebd4b18f5a1c948ec1d6e1ff0d117a1bd448deb07358833342f55a30460b55928e8469aa58ce42352aad7f83053b3917aad475730d0cf26ac1478951031d2b44ab25461926d5b941127aaa82cf1fe48682c1a1bd4554bd5693111a6aca4aac9d9229c354fb498e939544aaadc2b4968d12964a72282c984c9c2ab2993c8c56c94589412d4a1192a73689ca832716250d45031d7a82353a750b15eab427b5140c7573071826a96e1c43e6aabd5693520e2c6a2264b15ba6a4b8e8c12622b51b070a39a91ad51578697ab764c4e761436090d6a8a0a6f511ab2783c24cd046c34d1608a89094964f4183ae46aa0e49ca8c1cd5898a13559a11daaa8282b04d50b52747fa0c1d72cf04a873569428d16f0e365988cf3fae60f2311d4a6aa13a58b56823541aa7da08ad2d4d5aac1c0fac1aac3612494d16683053194a3b551a34141572b71aa26f0d34582182a6a0b0d518608cf1295cb06aa3060b0da189c982a694d82aab0d14d86a82aaa0ad15bbfe5693))))
(br 137
(br 85
(k 9 16 0x4a51d43415a8d39be44d90d3e4c243423542f92cce7450b7868a093d8eacd368508586827a858ea6d66f50a1578284c2b34d93548454cfc142852a4614dace8225454a3c588f678c3466acc5987b2c61a255f3554188f1414e97a7cadc599f2c107523e8258ae423ca12cea23d8b333cb7a0b365607b66cfc23d3666acc19d66c10cd9ac8c26ccd3db3c6786097a9b334f62f47a99ab3a0ade1e03fc5d5e3e4b339a84b90a35785bacd369d1661416083399f4943542b34da141d5422cca1a8a822e5e2a915259b363a142b312a5e8b786ae55b2519a5c8959896626cb986846c34ea1825cc34f927451a543e55e4357275aa8b948492be452d1a548654d9730d8e8bd254f92cd5508b8692a5eae55b1115a648cd4783366ac9508a12b4478cd5082c4ce6d136669ee632b4a89b155a0a228925413fa0a92758ea845052a50b344452ab95491111f4104792a7b66cfc3da3f235e89aa7b1f0714e92a1dcab87b2de968b56cc411a67116ad324ca4a9354c4eaa11310632a4eaa195a6c9889aa4a989d5424aabc47aaa48c308e35598b35f22b442a849aa828ba5404a90b6333c8e5615275142858ea6c5481d4ce610f9aa9c52a0858e99c42b2542cd59bf452e6a4c4c1938f10fd64a84334b95ba6b310af508af98c842bcb998c35162e52324e9a8677ecc47aa622853149c98bf59a4ad367b1365ca245c92b66b3d2a2549a87198ab45092aaf08d2849d95a6c47e7a3c6aa1fb2b0e2c998b35f2d5)
(br 77
(k 9 14 0x24ccf1234985ebf5fe4a49da52d10f6bd5b890b047cc1c91a6afd67c3c0f6c18689b9ab232dccf1826a96f5f7c8d143441c98b456e1317ecd5214359e75a38496532317a3e582ff09712942b05a24a5f2b707b7e9822f4f94356ecf8783f51149492a850d1d59ea98e98c838ce5191d4c9215551d6a8475f2990eabd262869f2d57f824286a3490d04d53ad1c2f6822f4fd4ba0f0f1112973186c7443e864769625292dad4ba3be56e8b03aaf65209da5c7526146509ec949214e892a43454a5434113286a530f10a1f4435e285af892a1aa13a838c94c10eaa1948853c5331d5b85196e47d047b24af920e252852756f0f038c94fd4453a5481d53a86c95431d67acc6a8f9345825460e0a194a6410a930ca2850299a8c1c94926c1126274ea4c89d2e57afd262508997eb564614225662992f44aa1a3c54b7c83acc4f97eb55fe0a5a74a5a86524cbe498a527f97243e1ad12c27fa0e435257caf43a8bd282754e92d0a13ad04aa925a0d1e8a5561a274929424c9949289728d424c9d487a3241e828594acd6e204c1167310b23aa845565298a5438982b916e3d84e9f48f13ab32ab0d258306ab0d4184296e51a74b917a59a3d0d3ac9414327335f24ab559f2b)
(k 9 16 0x254d12f48e83c5f3436498c3ea3a225921434d62f4726b1d21a7ab25023c46ad5446ab44b9e2c94a9a22b4c95e85cc44aaa3b255492c989428689913277254bd24a3c6aaa93e83ea04953447a8faa9418f11dc3566a8ca043c494adccf3eaa63a3548699e555aa78a54a90fa8caaa78af55a0f94097a6ac8c40b3c909f23fcf93ba3e3e54211ac13c61b6b10d409354a97a54ced927b11a6a97a2e4ea2f6aa1ecbd23446b555a3fcf93559216e3ac7449ab434b250a16ef516eb93fd5241cf923a24d5a6a993171aaff0f998972b778a2c25662869fa1024ab24b72f48695a3f52ad505098c50aa4952f5faff39927464fd20ebd24ed51525eadd72554a89262a59e12c75153554b56f0708caa3235e9234983d9f2a0c9c40c6440894a04f6a9678bd2525caa56f251f2304f95b932fd141939e2d53ecac0a17ed15925e9352a53219a951355092a41d52c90e254a66524748ea647eb24928992c5fb2b12a52d193c55a2548c895a59e2ad58857d2cfd0afa5a5aa93c5327b8b84ebf4cd03a95a7f949ec4660e888712755a0ea9d7ea2c7e81f686f1568fd6495707d32917430fe789ec7eb241ee4a7ec769608f3c63266c944799afd95c5d263f450932474ad2827cbf53b072325499a83cac41c42c95ea1cc851254461a94aa4fa1fa88a544ae52a1669ed9e1524eb344fd4717b53434ab8cb29aa8972c4669632d5043f52f4ba28949f2a0d8439d2cb1929f4494949f4f55492628278a15460a99d5172d6a5ca50a7314b2161a0ce85949f5427b13a568990ca9d11d2c53a2c55a737a8c90ca0cb534b86147ab4b125a868f521447c9652a9096498a226290a235350438a231d3aa74fa252a92564963a9d66a2d6eb3)))
(k 9 14 0x12a50a628ebfd0920a4c52ab933498a3a84972ad4945c87b66866a2e95988c78ec44256628b931958c72f4a096250a2e95a56122a4bd284955785e92a468bd2a484a6295284cf2b4d8bd17a95a5572152711252153ea112b33895cc4a13da559afd0e21430f92898c25aa1c424aa142a6d8249552304d590893b049aa4ed58bbd42561a41d9e0a167c94fd10a5a926265295b838a74a967c1e3a0bf352dc4662e10b0d5bd0c21458a562efd050a153612939a156e10ab713a5050a9b67c1e1204ea7e2ed1142688a1255562844fb462efd13a548c227512275533890f41482a1441652a968adc509364c52515354b456e038add3a4a92c1e29f92a3a9b67c1d9a4944195a20cad3dc1c52d26324993d82147568c44639624ad261d59e1cd3f074dcc41569b7e89915f10a7549860875509cd3e31d3267a6e0f1d1266784a93e73a1899254f92bc679cdfa4c433c99a8d24954d89f2c4bd26e63c1c4e8fa2ad0a2f450a7c55ac52afd8cc244d9522551d8c84993e21556a11562ad3e31cab3da542257ad17e812e52952f44db3c7e8e614273205369f83b344087b2ad5a27d39026d6250cd5570f9283d9573510fa4a4a9b608a909fa2a529b83bd646b3)))))
(br 103
(br 129
(br 122
(br 91
(k 8 12 0x1671214961e4762f5b1a2a30993ea3e831321432517d3ab31325053a50886a64aaa829d23aa12591d28da21fc8f1469921a6aa8432a1eaa913496821f5429d59cec508cd4c8b9284938b99cb44a30e2689cd1a428992158249d1f2b49d846bfe962aa7139c7450ce239c3d3aab08d2663e4844348d9dc1d3f2428acbc3e48da5861a0c7e723443996a71305410714e932194595c91a096711656b4b8e8389a2b90c186ad486a6429cb9495829089fd0d5547ce29d87838a3438a65928b)
(br 147
(k 8 11 0x172c13544298343183071394956b0c92b6832fb3856954354b29d3068614279304278f9a0a7464c260f3b0c118355183394089f2aa816a8c908d2d672434a164a044e55541b4676a316a569420a8ca60e60a84da0bea16887ca3ca30b9a0ab4a097286c1c90a82d54a850a82951c41c60e60ae4215822e682d54faec4a8714e92123eaa9c49085f154b9a0d0d5a0955693211e952b6a2550714a9320da7f50895264a14299ca09429d9288d274569324ac8492aaea1943556a27112aa16a879284811069d21419c6d5c89d214e67104e99d064789d4089f4295582ab)
(k 9 14 0x12f050b54538755cb051614e5cc7d5610ead182a15dd5c518c91e4a1568731438ebfc45976b9608792041e48555a85ab171aa9799223cc18286aa64117576088b979aa9d14e4b8bb43ab6aa2e48720aa5a4687c9455d865590f45b545192327d172f508aaa8c23caa992813fd466b1553254643c43b254211d25a64875a86aa1c82c5d074fa2c2148ed55052770f05f3fcce458951fe9d399deae27499284ad0732bb2464c14458e70f8baac8386ac74284ad2d65307aa856ae492a42d587aee86711461469754676434a1ab44c91e2b57325282d55d82aeae2ae86ad0ceab89dd5e86d5878a1264ad28c28cada8cec142d543a2e5e19299142879922657725097d2ea22ad4ba1ab4a18ad13a55c3ea22a31d1570f50b562e274a31ac42a620b27994aec2ee522829d284b98ea2c45d760b30e28b4e9731d13a5694325a5864966950a32cc8b8ea744c52aad26294a3a86a867751839fc253754847745d5621d175d8972ac5ca1e19dfebb13a4586930e7e4fcab22e3ea39c87330c688d1a494ea30c953832d0d328b978a12b48ba8c5c89f50a2c0e633c7eae2b50f8baac8b88790aedaa30c3250268a8c2e4a18e8a3284b9a1a2c988b944c87949419988b165099d90991aee0e8d)))
(br 131
(k 9 15 0x52c21aa76093a6d1424eb442b4a13f8ad0fea12d839a743564e7e96cfb1324e2629d356961431d14286b243fab67616e9d1aa274d55b96c4e95a509fe57090ad23a9d3f85a8d14ec9c43d3a68adc5b9fb4b2d8b509e9d141568954e9fe56b9050952679d811ea92d9f45b8fd2da762655438ab4a110a4eade122a4554e24ee4a9d256950d53fa859ab323a5144a90351aa89d50656276964ac989531d1fa54d54b643446ab425a3a4f846d155a2cc8127eaa7d8488ecf44ed2c9292a8e89d3c4495024aca5933b1427889552c85a892984931192509e3255553b2b66a8c9c8fd2a646494d12864e29c4092a68a8c495554e942284d6712344389d3994628c8533aa676214b504792cce9d12a848aa925a092d3aa316a4e871275468d13e19d46a995b0c4e8d53889d688a78690d27438b554228429e1a4349f21d428d0b241ade124a498c8c8aa4b3b13a4a4f9aa89791b51918b7285aa1fde32b11250a7c494e22266227452e92a8b55431d668950ce3553e8e871256a2a11e28691d1e36d1426892b8697d0a13ea19292a284b50e64ed544452595bc4e2a90929c4d14e878b455243d2afd6192343c878a93f49f236720cab73543453a54942718ed2c6a8931d42fa34c338cac4a6a2a18f17e93116b29b88f11525bd04234a1a8c8e562a44eadc1c62a8d3c4b59c93b87d85728b11a4988324d02479aa284990819da268d49e12254b52526aab494aa42d4653550d345325688f1a30d548a92b50d42c744c95b0943827cfa9924a2473144446a0652445aa4ec88d0c92bf5e29512a45909455254093e12b2923d1aa16688711e408714987f22d1aa111a1e27d235fa48c6087d6ad064e9f08d4f88a8ea4a99d0e154a090d1e28291a776145aa572bb)
(br 134
(k 9 14 0xbb12b60a9c4384eb046090250b5573570874c95a6a89db561e08b50b545da6421d76ad97909151569aab9172c3b38bb4244e84ec455a142876aae6ae7f2125d8c304ab25ff39518b91ac5caacbb568abc24526ae4bbfca48ad5da1c8fa121769706755867458671b47721d77579aae5822ecab4245d916b90c15ca5c3498684c841730f4585cc3d76876aa341a278c96ae50d163457614ea32ac4465ebb898a37f89f2acbb444ad5c8a74bc9594ea361aa4848ad35572518d5618569542a4cec3212a3358c10aa4b28e8615a609aa16d1e7d15a25c9d609aab91aa6086b16d093ea8c14325478b5285aa4e511414f151b0e562b4c11ab0913a47850a7495519aac30fe8895a6a8d50e68d1b582b95588d304d52220e4509826597c4c6ac244a93e1a29923d5256a1c82a22222955688d1b5824444fb04816aae577272262e5e2424ff2f43c982d144eaa0db13878bd3c5555184feaa87c4d09598aaa4c44d3a30489a74aac252644d0551849906ff2d9f42d8aaa0a774eae656494aa992a71930923e9d8a720e8621eaa9a656ff11a2347554888d55053c53ab9458c90c9a18c13451aff045c74ea285aa46ae556b7)
(k 9 15 0x1e2a92849d0a5c753a4750f4588f25556021a1d1ea95dae4156a5bf527152479d63a1164e956fd87b0c29d6e255565047ea3446aad72156fd61925156c3878a31474b11aa185494eff2e56e0f13aaa443a74a711ab97ea2c608a36188d5caae3b1f0b2aaa3ea2d6e24e8f0a92221429d92c9ccea3618a91529749c4693a4b94ec11394688d5492620a8d55add732b0fe6095a5496650cb36a83eaa52e23aa38b8a12f450b443463a64a8c399aa13f3ec750f4eacd6e2ab250ad97a2e7f15551aa425dfa3f464a9c6aa3a64c5d474b2d897a4c7fa8c4953a445726aa1e979fe4bcff5186aa8c24a6acfd0f3ea7566b706761a8a5c861d5461ae62224a88a4c5085b3e94142511aaa8dab2795867444fd10f2227e99d9a13afd304ad39d0c3f8e64754682c5c3550f619112844e84090aa1254cf25668609aa56d0c2da3c3551e4a8d526afd4699d73270c132512235a215584a4c8d0ee444d52c9669d568991aa9d66850a4c8f0ea6aa24338fe15268d8c7139a3572b7558d51ab4313256952152ad5c8a0ab5ab2f12f2e4fe2e51a3fcb97ea5c7e8b99a8b9978b992c5c5aa86111495467d24aa1408ad1527d12a49542cd47833a555610e956a82a683114943565210f77a0d0c509414788d4b90e2b46a98256d05272f5cc9d7713))))
(br 131
(br 93
(k 9 15 0x1432d3d4455194b52a50b348cc248c9192b4e608b1b8e68d7a89f2641b9373548ca62f139a54a166931544a127ca95c9310fa5ca84fd116a97fc5c1f51a5489f1428d7a845aa44f8a14695122d52595c89f2aa204a1a8a344696a5694319848a928446ae446a8c8525e469094fa6446572d508d5c9164dd252347a9b53ec14dc3422a8b5482153f2714650a35ea49c47a54a2a4e7d24e8d0ce2353e0f655479052547523516a95cb447a86aa54a16686acb5363546a995198493b1fb633d47aa629dac6b90d5466763f6c709095519428c9fa54bfe2e2a51923226299356a260a6c137518e9eb0f131544c1318c1182b94fc9c4c90250972102d58c89f93c261a21aa90a121a9f93bd422d52ff0c11c53eb968c8c235524c87b509f226487843839aa4fb333383090295284991329b10e398f62967b3eaa65a2849923281132d584d244c52f7e8a184be56612d3f52a8312d4a942548a12a495239ec4b52a409528f12658d1e3710952cf61f495265061fa15a7d2851b4b4993ca89821434b968a114281849fe2f1324e989a2254a95684a8931eca368a3468c9c5447b47aa4968a8c364e22c5265a82a1aa354bfc27d1a1aa9f93c24fa2648a929354b1a5af1a192d0fef1a89514c51193a548489523a71a18a89154a8dd1a93a859a26363544204953f87f0ce8b46a843189318e4e9f0f6469274f85096a714583dc4d1ea95c827c45a5aa8acd323c4409e27d54c9424a5466e7d4c83c64a7d549830d102434f10c68151896a051121b3119a98bc5324a4ff262f1389273c52d6aa547c8ea13f09428a927cf18a8853060a2161a45466cb5271029399a8ed464aa10ea254a191e86a05aa43431a358211531a34a938ae5372b)
(br 97
(k 9 15 0x434d111938acc1f4b98688d68aa41c48caf4d14353a4d82047159d248a92546672d1139689e30d549d44d8712867e8718caf50d0b242b453a83033a851a1425c964754d8ff071379d44497238942215a2a0a5a496aa6754cac449724c4e223c8f9c454a15a22a5191aa2850a9b8683c97c284b96a8e24f1526795a7c3e4d14e8a75493f270bd2b6d1998f92a4494e2bd9d93146409daac65253881369d8cd4d2b3924ef9054a2ca3a6e670d3a8a93463a0e333054b46675b4f88d2a5054242a68a12a9b4ecb44b46754bc425482c34d14690d4d892a1a7508d508b0a2cfa22292d85126754ccc2f50d1fe86a54ea20545434f14f850a048921a68a34ce12a4b0953a8714f98c1d99d3b2795a8c10a635085099d13548a92cd3321a854d846a9c9b09326d3a548a9398cf5309d8c93619d52b39d82356a42a7c428d127d1aa10e241a744f87d1051e2a0c96c689234f6a99587117a3f44cd4368a56715ca7c5ca6c4cd2b2533b15534677393887c9a271398fd3450a2333b78a743892b429e21aa4750a8aa3471a193b8ca840ea8a90b7ba491f215a220a71216568e85a97c5aae4952aa5a9c45092a68a1a859daa5170f)
(k 8 12 0x18353648a1182b995c9c275525057a254f511d7aa85f30f07b3e9310fa4dc9ea64947f86313d3a84cc424b5364c9df26887b11d2b4fa152ad3251d50d2e2e0d13ea74ff4550912a6896e0ff3e9ed521d4aa9ed3733092be505a9c9e56a3073a59099d875325360789c4a99d84b3c6c6cd13a788969d496a12c9aba6e562b484a047e92b4765a9d8982a4ce7b13e3d8ad39c24f50c99da56cd13a868de47896d241ed9a4a66284cac84c35929b212549fa1aa6f4d8988ea9b95a2e661ea8b0fe475533b09da484aa161a9b10d13ad55b8854d8b72a4409e24ea6d9b2b1026a941475254e8a91fc56942276325496c3d93a739d87f142cd9587f0853fa043a95273031a850a1263a9fce29d4dc4e1eb3)))
(k 8 14 0x10f22c21e8ea2da2fd05ca361a47433a1e8d68b044a9ea8690d938f58ba8c12b5e9a2b7a589d214c117a7c8b750da2fd05495a733b83bb44f97eaae1e1051ee2f3308cc5d022324dc852ad5012e5ba0cada9cc57a15a4ecc5f22ac2a4953ed2e2efd51c4c5e92a999ea13645a561a0e24ac9c93c3656038d2d2e2a61f1321e13a9712e8b8f90f89b45fa142f5226878518a393a1f1995a5443e26f92564585ccaca35a893cac8b50c35aac322e285a2135318b9468b94dd36c103ca54c64dd1a4dd36d586822c6768bf44092ad50d54a89b68bd49b84da6a8d5c8a31729b6ac36464641f55249d2a4655586a8c2357226da2c117256834ab4a34a856ae49b86b5656434f945c7c9a21828f8bbf626bb)))
(br 127
(br 97
(br 131
(k 9 14 0x89be4344a93d8830fd3ac4d160ea4b5068b85abc285f227caf6884aa52f93d90d3e4a34d96706ab2662f93442bcc70d0b1c34ea2d6b3cc57a9f858214c70b10a2a4e24c4b934485c34ce2a4f64323e0c6a13463a2f61210950aa33d4e61a82d8c7c9a25489d2a45389d8fa84c64b4aac369a12d2692aa1344aa8939bc34ea829cc5489f2f6622aa81868812a5424157223ec92f4aaa1a754152aa395c9c8a845a6e6219a830af0c6a3858a34d9d4388ba4c4b9339313c4ea8b10b989e29fa493907b3adec9c915414f75327c44e622a43ac2c54d34bd8a83aaa4712dc5b952859482162a8fa7e0a8b68864a5c14275326f6546a62a6a39d4c951a6c15e2849551d54c628d3f0b0b55e8a1a68612e454865344a146a14b79490b918b52845e8ea41996aa4e60a8b8685466f0d424689424ec146897a78a8247cbd96847172b59489d47e0a4a4bd849094a5554161a971720fab90ea33a85525e894a0ac9129aaa5a829d52a142954161aa312d505fa848b5948a1554a0c7e0a4a484aa294cdd0586a2e5733)
(br 106
(k 8 13 0xcf5f5085195f314ac843a96eab8951fa64a855e2861ef916e116a18a833916a17cc0c146892b68fa5c2852e750c61429898c519d52e29e1e0a131a5e4e95958318a11f69a9748c3e9132b69ba267d29acd50a2c28cf61472b0eb0b4ba564319242274a5a852113a2172d50c3df21422b6a190a5c4d5394e942f981bd4988ea13131a8c8b4a8810a20958f69b5140a5ca893398a2d720eb31184b925645a244b84bc2cea1729731a056a0ee511378190b9389f999d4859379998c26e9a22b3325cc68b063a589785abd430d)
(k 9 15 0x5ec4c8aa623392f0d1154c6531d093c36961212061b4d12ebd85a7c2164bbd60622b291430513a26d2b4d86b2429c9781cac102b91c57a25e162e49529c3e9724aa5c538e25c92a98c9e56153230a791c8454a16f91f24bc0dea2a209d2d5125f112a72168c9524d8c92aa56434d21653c5493be44a97a2551a13a4a97253d2cc73186ce425e323c62a49c959930398868c3495d6c3d4b51928581cc49088b13e856894b86c565208b68a1b3322b034ae0a4ac8aaa4849164242e5173349e630d10a2161e16254c5516d121a32626938f587be68612e87a7ca924e49e632b08aa4298cdc192712e5164c53b1f81bd4549122e445ad431a76624550558c348a8754f92e22a8b5891d21a7aa5c11f3a9451945c5552d19c89f1170f0ea9092e2a64e25c5ca2c44942a987cac5490f7c91f81bd420d6a64895ad4c9988a90c998a74a22564ae1e8542440e1e29cb995a75430d1522672b4b84299ca9818454eb332664ce7241656a945b469ab71233e4e25883c535456064a92b8297a975c83d9170f29691cac3192b829352ab1d3a8c98ac0c194758ebe5422663aa5c12f4b4e81d52f4b4abe45093a19d560259752e5ba74eb03091d552abd9893112f2310a4aa4e878b910a3aa84a92f42c4f61c5468781d5434993a552f2b8c84e92f272bc2848d274c6558972062dd16579034bd24274af9ca54ea22c974fc7c19d16296972ae99a2c7ca2a98c0e3a2469b08d284ce579ec8289d50a5ca3a2e1f1305153523df32729ab73987cc3c415314691e4c50b03338a69f2b74582e56e3d9e42f6623e99c16f278cd34a68ea2c4f22c4ce23ea920ab1459c49790a214bd142753391943d1e9d4bcada2fd)))
(br 129
(k 8 12 0x4dc8d312568e9571f0234959c99d561234d906990f24ea4c91a624c4ceab95bf408d439d446cad56c109512a539f5762629524268a9d362469cc844ea47315189f2468d42c4f9924694b85cc4ab1324c51a58aed5a254454a492b2390992a311a23576ad2c5aa1054eae44c8c61e47d85894a76c907dafd251aa309d4390a21c2254935a165f46aac3451a235430c946a8e92059499564fa154e0ce8d5ca6d830d1521559ca76623252e2a49ca75f22630b262c92ec3e4e21c4468e2f94c686ab568589e49d15af96a88121643d5513ab9a1a4c50c874e94342aac204874e8ab21e9f42a6d82f5)
(br 133
(k 9 16 0xf5464988e25cc1c2a4c1268e2458a68785ea14d5264c12327126253a584f9c41c53efd305734323268826485839826ad2e9222d4b4a838bf4c15cc8c35464972c1868c94b498a924f93164aab151830d83ccc265fa356327a891a54ad162d58689b23286a62952e45562a26c9f9887d26cb986cce0ebb091c34f5609317e8299c4954ac8a821a350ead04e51b158692d5a5eac1a1aac4c45c9edfa6083890eb18c898ac44bcd63e89f4e66213ab9a1b05ea162d51274e5155cb061a1762f53e7121a3a93e132b15da544563a5c4bd4f8951c5764750d177153aae60e930bd3e8c91824c97a7d388710fb490fa324f92f4bf315692d0fb1517627c990d23caf5fa2be2b314a8951764f97b155c8ad1f46a95a2f4fa5f15a5e856c850a1ac7d13e6495b438a9c45e89f2f62ab90bb6a9316483889740d54795e866d0d56958c8a687d60c9c97c544a9aa60cc43eaaa193491f5558aa3a192712566307262968b99cc7c608989f260ce4408e22e5829f9686109f969c44fa04c18ad0dea247211121928ea6d1a3eb042f4ad24e9ca7662908790fa46d2d825f1231923cc9d159893145426e6295c8e4295056c9d394566260ae61aa3)
(k 9 15 0x53b04a191d98bf41f29b60898ac49cc7423475274a79abe5fb1f1a24a91d15558c255a1131f11a4291223498ac4e256d6c50d31334e268a9ca1a3e84858d552b9888327d9a957ec64538a1a344689a9b136a760c3491a6253531098a342353355a8c8dfa3f449946d50953d95a6a8ad13e499f5474d07b4a95a24daa2b4498f655a5547310fa0ce97ac55a0b298a342c46728e0a7d2c6a8a628508d1a4b1aa8338f6b1b38692c662957e83eac41fa2e9512e1c43ec851a4aab5ab238c8476aa98b55ea266919527d0d191a6c4a9729ca8c91a329092346562ad1314a8872355a2633324e48537234c962d58688d1a286a7c0bf273da0c4f8a949d0d3da8c4c8fd095849c5621c57293127aa8c9545279889b2a4549635186ccc2b61266858a542a4f7055c8d10f66a962334e2344b123a5458ab6aa4642a4fd95ae4308b9264a9409924b5274251938899415634909f9388b545fad13e9510b1a8c9c23563098683e9a2354e2990e2b128a14538a35aaad095ac4e2071ae94d2ac252d64a54b998c8e0ebb))))
(br 122
(k 8 13 0x274a906f21d76b122a7ca7c2e63a5d95625cf94f838d4427d2e59a543e65e8d64a8c989660bea38590b588a1aed0e42d3e22a235f27108f9c5f21c42f9e66259c944a885d049888d90be4f2234144f946a1d6211a43be51538d0d56ad1762ec46a8d920e21c51ac907146ae44690a474c9143879e5099d8214aa494f33b5dac4938711728d273279d9369d498a0a8cbb172428b932464cbce29b4fc1c8394621e64acd2a3e4b31411c51743aed0b0e246966ab56815aab2890223ea1aace2f941cb34e90b2ec9390d494a8c767645d770711d49616b358b54439274f9270e34b1465894e1413eac44eae4a7318a738ced2608521e3e10a7321e86711024990a50d3a51c9d5621c43aac40a8c92a6e3889ca6f413e81d6829d5ca4e160a74993e13f2547d2704fc2d53a1c3d568512623b5510638902d155a7536c1)
(k 9 15 0x15651c7c4ec9405592a748d55b044964624b1d4c65e4948fa4b1d1665dcc6160f2992748aa0a92b052623e469254e92a256626708e9d68633a64112408f3258e91ac155a6c222929e428e469d10b3a9051d656c149ae42762225f2b7e8a92764a24697a1653a6c8ea56a303ccc64abb4c89d13a4c51f4a99c988678f83ccc64a99125a89254ea8d56cd15698888c96462da3464aa959859ced0b2ad822f495a3a9d17a8f13e4ed238e91f49e16889231671d24a53cc65e9923e93a8c8e92764b544bd4e4f8850c96a93e5550d5610b6490b4fcdc4f92564cbe6221c9327c4fa9c57e8623485abaae3ac14d8af90eab08d2f89b9188d08724ca72aeab279db04235820b149957379d92b2ecab03c995324a88360a6e46d5032527379d8875d898a64d5192c14dcbe1225e85cc51511543ab449d264c52342d3ea310b4d8156564e60a8aa3526c15cc342569f518a8a4f2b12757d5541a3a64ced26086a633b58a4c93a7d76038a4cfa6aac40a349ced929513ead398c92ec599bc4a91223493a55769f6689585f0c7275da7c1d63a2523a92c948ea7307fa89317ec8e5624a790ea92a74a324a496c27111ac19d89dac47110993a8d76935c88488ea158210238c953a2745d993094aacc12a4c9e5921314ed2764c944c50d94a1582a72a2848f2222754e88d0ea5ecbc1d52598c8ce260ae466866a9c539f45e9c6628683c541b1aa4c12f64a24b513353119b094a85e9633aa3c3a9c4c15c84459a950f12aa952259b25036a659a4957a60cc4494754787938982b9a991d24a38a821c46798d8c7921a5c83c8e2992e66351098a652a6ac24c191a7d3707))))))
(br 104
(br 105
(br 127
(br 137
(k 9 14 0x38a5c8735aed1b12f1ec3baf55e0d69baf52ead10e5581ce62ad4b8569dd5e1569712eaf619671f317097d9d17359151ec993e89926c55cce3da56628708b1ac989423e97e461f4abcc4a123a5d76fd15a2944893540c52c561e11a9b14a3d4eaa18eaacbb4389111a3a81d4fa6b11681a6d4b1d1578fa1a35835cbd7a4854aad0ab5689950aed2ec10fa4a5353f54225c8d8a510e7526a8d6088d1d5faa18e83a8754889f9fc732067b42a857618c9da2e949ec558a53da34528fe2528ba94f6911035da5d5a08d44aa42366a3ea644be86a50f521d0a8a9152167ea10fd4b86512e8d4c8fd0ea9922a528ea871828d50c744c83d5327d0e63e9ea8d08a7aa1542bb26222e2a2148d22d4a3f52ead3588ba7e6b0753d47aa1542215525287127645569ec3e4894c95a4ed4a8b11217c890a190a3b4f9f89daee060c246aeecf1b042e6a99358973e82363a992b66226a7517685a1542fd418751528d2441d6ea194757e8f510e7560a84236f57c8a13d5822927d8aa641b490a2515549351354563b431f53226af50874a4f685455430f08b244f610aa1216998aab4eeb7)
(br 143
(br 74
(k 7 11 0xab1124c91e0d6a556abc2ad221a4b11372f5692f0f146536692c5e697112528798588f55882a24a517d369f052a449f479390ab4ba444ba7dfa0a54fbdc2ae62771534d84e4ee7b0be9bada5de6c3057956751569f4c8b1262ab156750ea55a7dfa03ca3662ab13e55a5c1213c8e2ab2622aa65367b1624f95698c54348ab35a955ac7)
(k 9 16 0x1368a9129f11e2c52ec315a2b4b18ab1c4f84f91b2155b0490a322660a2ab396088b23c6b8aadc5788b5b842885228af1a4a590ab4608bd7996e7d4b856aac5496211a34c855a97132af04baf5e6569213dd0560a7c8e96227e0ab73b8bd121414ce7bb04af1e6568a160a5c27d3213ea56092f3dc3dc855ac74d860aac2f5125542ea7794c15829f105558a961962971624e4915593e2ac6b1564fa6d5ac71324b9454a533163393b87bd15554544f92948c151eb73885ebdc214793cd7a4849088dcd533829dc82c9c5060af760a7c79882a42f325ead5e8f358845a9479916c327c27e0aab60a5c7e84fa6c90a0aab6087b3dc9f10da2852a3642ab08d55ac55ac7094956c74688eb1d2e1ee9398ca0a73034788907955a34913b9210f2632423c97b0b0589dca14291a5b29a94933829ed3eb72fd6c57885a7d7a286793dc4ba86b156890aad8222c8296241586ab798f32b49f414133398aac56e282c114af31568589f6098627d6e7917a27d6f050754ec829f56ef7478972acaf2dc2655e558a550c3e94b0b5b99c7e83aaad8242c8ad2d6f1d0b14b96e2dcc312e5ba9556f316e4b95e2bc42d16c708a85add4a2dc97388c708d25e9685adc2dcc746aacbead35854b1c5789f5ebf42ac9f0f7484ea7b45490a958ead1525894a14a4bc157af30a54b98e3c85693f15909eec14dd245588b2ad5a186ab7988b1573ce42ab608265eb393cc449828a9e48aac56e09f5e96e61a2c81a730b1393ce42ab478295e627deebd1e611aab15a9f3c8a51e6c327deec1097568a579ac53737))
(k 9 13 0x4ac6c38b047b91b4751538882c6d06b7156122ab2a56e0f68aadd070d04aa7e2a20c9392779a54f75287b295864148515a7b20b150429ad053dd06a55bc643889f14ac313ebd13ebb4284a9629f17a589dc873dde60ce9513ebd0953391538ac5fa12e7baf44ec515293b46d56c756855b1c90a5e7b90f8292f0c7558bd4f97733b6b061a1ec3cd3e47a94368a390efd12a58ab62a1eef32b54abd13e529fa12aab1ee4aa955ac708ab1ce212982a7c439ee4a60a7160c343cd861ee82a9582f5a1a6c85a8625d7652c98ac4bb7e88b2c49f09729632c379899284f31431f55a214755082ece74b50e1a7905494b412367623576284a52a55985a1c273314294a3e51522a42ce61ab15b81f5435e84baf61aad0b1439155ebf4133215d89f12a568f742cc4215865ea5c4295aa58cbcc7b850c8452c541854b1d4384f9e45693ef711d5593e5da1e1ac14d829642ab2428eaec87a2a42d0e4ecbb90adc8a92f8e887cec9b2acbb90b045591525d7a1565da16870ad8acbc23673215b845956235762848d4dc844fbdd830d10a0d2bb4a8b7368bd2dc5e956f34b854adc2dcbb9792aad8a8f72dc574c34a8c3909eef352c651f37)))
(br 123
(br 97
(k 7 10 0xa9286a53048789f85bcc799258289f8889d31c63bd61e4dc7898f4f8c89f122a309151b061a9b1e64960a27cf3889231e6a58c83793f2713e9ccbc41cee1a3cd230c186cee1ea709cc35464f9e62dcd628a40d3af31834b10d43d3948ced4e17a9f13a63bf4a325281a0a879052f53ec111140d0229c8b24b034ebcd371f0fd14ab73785296e833f8a730486ade1f13)
(br 122
(k 8 13 0x21e7b27d0b21a85a8c87887859132730b5190542ca34f887cbc4960a9f27292c2d32b312f53a2682897a9e1e12547ace1629d260874daa621d8f211234ed4e4dc3c21e8313090ced534792b26ca763c142572547c2d4a4e497c345994348ca54d8c754c31d4b2195c1486a6e2633747847a1a85275670b4fb040a9a454f298f9430a5948a563cac29e822532f9593f1f8296b1832b14a60cec2247b2cd522cd2552b1e1e14b25087a734f928a92955395a3e160a938a3c27d0a489520755494248cacbeb310f49e86536568321e43d059591aa7868972cc4ae82c113587c3451d2b59ca626b7)
(k 9 16 0x4f92585a3c8b895a9e0a14e9327e1a26e9f85b0453492a9b3f1be1a21b2b21b0b479170f18fc15190c129a929b6570d53adc91a5e0b18fa5de6435233e53e09f92c4495a53051264fc358212f3da469f09f8888d4bc9f86b0497886a153eb32c6629b14359cc7414569e7034d84be068bb0439add4e1e70315a79c450b478a31467f20a87a168f0f35386f4150f42d1ec705f1fc6f82a1e25ca3419175390b47b0485a1e42e4a23d2941894c3d4eb795892adc4150f3d9111830579a6c1cd6ea78f87990e4fa6c92925829254de221024fce52585a3c4d917a290b9b847c2d0595853bce3ec108b9ccf14654e4148f9589296c4ace6a72a6829ae3eb79383c5465bcac79a9e4ae5e8b87b04ca6cf72f45c22d4e92adc5396ef38fc0c26d3e2b453bcc4da7e3e0e6a725ea18f38fa3d6e2768f09f56a6c27cf3a58f39da9d8e56c8ba0c56d6ead2969f59c445b827e4ac10f353506b74788f53c29e5f5196e2648747ce49bcbd1110e4794f23ce72559c2e62a500f156a94fe7b4ae2e1fe1621f230ad8589143acc7e878a467b56a5c4952e434f156a8d7a056af48ba952e7b42c3f87fa383b94e59a161e876081ed6695d3c4ed5b1f21e4c43db0453942f911647d0f3dacd2211aad07b5992595d3c56c7d0f52ca44b87b42d2295842953354ee1f0d092a950613f8b8b3a3c95221ec3dc944a4f61ee4aa556bc56f13)))
(br 135
(br 137
(k 8 13 0x59cbcad22a1dd76fd12f3f455d434bd4ac1438ad12259bf452a3a295f27eb05561f25593afd08124e835290ac161a9c5d8b39d88eacc3ec55fa1fab314e3fcac52966818a52662a8b0992862a4d582bb3288a94a7ca844c94224a8b52903488e6b3948771326b20c4889dbd5427b10a54a244183bbd54253b0454a940f542a866af9135488af9f2634ec4a5427b4293b2643dc1552b38d8f511a5911b1f08726a8d7aa84468a1d954aa711246889529ac4c8a943854c9492a2c9916115325a09f289529292531d05d449032cd04f948acd562344f54246cec9d9054ecda0859da848ea456628583511055491a508b348ca44891a3d47d2528550be61ab7)
(br 122
(k 9 14 0x136bb20ab313e4ec9541586a720a4f8a761b1c638b32ed3e2ed561769ca9c90a72a50a796be58621c41616c71155d89d59a7c4a8a559aac4e887509412562a0ce5398f5f2ac63c154ac392a3c217154789f1f2a78d83dc952f42c9087782a7c92a1c558ab27e3621e5ea759a645290553853d56a75d84aa6e1ad4ea563bcc4850524250e0abb4785f21d660bb26f0b47a1c50d1e1dc8759c150a2048310e4948382a3d4a24f2121d3a13aab10521c82a169d97d1e1566b13b9ba1cada4b054da958e08730e072113e4398681a4f2f1e6438873cd054f92f21a47c148761a1436895b0d231239ebcc619e72f358338ab36c9ca0a160a1e6ab1e73743a954ec12b631e8614af342e6e53c478fb379682ee868f28685ace4a56c47d0c4794e475673b0ab4aebe2346311aab1f299a98c1156a5799ae7a21c8b4ec4c8d72b1f243cdc15286d6d0eb313221a859d90ea79789f29c2ccfaa911b17641a3f373ea643b8875991e9b88aa3c599cd0620cfaa10992724caa67e8d12b25ea0d0d1e21d662366b4193b46cf32cd1f53a96422644ca2431c759291b4cacc2cd224c899282a742b044ad1e31d1b236af8c79794f85c956646d062ad1b53a960ab7)
(k 9 15 0x23e9bacc58a56830872f8ad4a91f4d85ba3e4d2228d97d66c7082accb18895a415822c49791a58c156e182798b15bc163e10ab18ca9c4796e56897c55fa2de1a4dca711e2c4f6c70f282ade3eaf1055ba462ddf210a97c3455a2e9788785c9447842d1ebb4f85064a8f5592b4354f0560855b04919118a9f221490bcc538679588592a524bd4386c15829f11f2b482b0556c74d892c2c92aac4564a992b48a9f2b75789b12b23e9bc2d3e55a3c419362ad1f20b2b53b04206a990595c951e10b58cdd064ed2b122ab53adc1ac8f88714139c148f9ae4b0b4792b1ac79aad4e3044960a9f18256aad36c752c9c5991114e4798e26ca758bcd4a2bc870ab264b121d4f230d64d881a750ec1079a3d8e29c4fd0347adca790b47b1d0e1e6a726d62a50af26e5e28429ec781a950e16ea558ace4a2b44fb04235f259ade1a2acb7182f318e79a944c9363cd4ab18fc743058e2956e30458adc608b752bcc49d826388aaa494a8458a0aa55bcad064151b156fd3cc43a0a428855e94ac1042c45522154a11f494d64951f82a9582c74d81e6b3371565da6e8731c9290ab704766f2f50863bf52b1512a5ba1af904dcea4f5274dd7a791565d95985a1c4697a5dc153e414494ea5650aa15bb043ce7a23ec74dc8329e93c964218e41cac242c7a790b93c960a24b371e69c8651564ac74aa951e2acf30ab11e8781847c163679d3c55923304a5829e7430a7a77392154b1913a428829b5153e56e10e50e0a8560c34798a5246fd304f355852c149f983598d9112dcc127e63bf4f39dc7c435113f676153211435650a549c60a414952962a304fd918a52c4429fa957ccad4ec3)))
(br 121
(k 9 17 0x85a9421e626094a2228190a27e0a9b08da7e0af52428892f82a9458858a7a85296369092b2ac1cd2b2114d95a772715259d822154b1b8289d2146d0e69ca5cc17e9314e4304a52a4d72b0859898230531398b49b4494ba17d2a82a2442a94c11dc6c4084697d254ea6c2569a176624e54a60aae06c38fa9c8889f859211219bc4452c2c4494b05478a514b0314b0553888a173720b1b0a5888a582a9c296422454d216a582a3e5626260c7413139ac61642e5649d0353a962e216a3141928c153c14539422864208553c6d460ca8d0a129e628525d622368925c56cee53b060ac30ee2f8c18184bca44492e9915b3b94ec182bd449c7897d25858894948d9e30b51842a06a75891b24e78a2430e9227e4a8f18658a9e0aa58fadc4463a619ea41482bd41633f8893f82b0e5624b0b4744150b54bd4c3125819471ac90a5492c4449d3f909464fc90c9d2b0b27e494a6a564e49d3f61c16561394ac6d1125e9f925277194ac2e6ea54792518230657052428e91d2c52f928939ac9593eb18888c847d36572782a944ac4fcde222432b24a11f4d95c9e0a4bca79311ae5f2b81b0c9b91da784c5871b14a6b978a5242c114b2782bd54ec7)
(br 129
(br 99
(k 8 13 0xb302dcad59a62a530cf59b9fc30cab338529eaab0fec38d8246a737c6e4e1561bd4aa70b152ace2f4f1263d56e1525bbd61629586139528a554a4c295522955b0b060c15224850512a82c954ac321648452c1656b793a3c3d55224a7b1398d93985cdc5b8c14983b2546b61cad4a2955a10b2b0b3250679b86b92b04266569b87b23a9347aa4ad4d91d26e2c48742e4aa516ef559830526910d695a94295829b23a488c10a5829642960a6729a415826b95b0d4f2f0ad475365890b22e5245f22e97c95660959cc2d1e24b2f4d9ed4a3045692b310ea1e64b1d12a2b4c19389ec963a9112a17d2529d824843da555aa50754490548bd55641454bd458a956e29c2244ace48e90b48c954a8f162fd05f495362726b4151e24a9b1dd562454ec12dd871f)
(k 9 13 0x2cd32475569110521d82a50c155897a1cab5dc4c295828b85295a296822963ac155882b04fd1fa60c742ac3694a82c6d1e24a6d7e89495725415829161c7c27ea723a58acd4a1f2599fcbb03f9ec92aede249452c75573f8990d0fa86c4c41537418bb2ae262b4498bb4397c244899291b2ae626f18644c37c15222acbb43c354f3f10b2ee1a24a7a94b1d1ea42c367a3d485a56a59084894b431861cd4b2b82a3e4e08748bd45d94ac31169d977431ea1222ebd4a59d875214a561cac6188da45ea24445a968605f4ed1af5276a510546b0e56a708b23e569889491ea521e3a1d49121a4b12b429054897c8691e877aacc1f4a10faad3f8910f6a15d894a37470a5244f6295167f598bb0ae8b53c4e5e0a74963a79217050459cc45a9d62a508d4c9421c453cac97a829182bd482942244909d4a54790547416e0a9153b0c2e85d599054bc3dca4176524a4175674182d1d2225e8b0e6789ec52aad5a0a556d2246ca419652869e28b0f52bf254894aab8ec4e3eb7))
(br 99
(k 8 16 0x23a7aaa43e55392a94ad2764c55e295864e5eb2f0c35795a0eb2552a543053e5b8a920ab77a892c849da8c1bd5a950a0c964f05529052549d0a282a8c28ca2254ea49e0aa561cac93854addea0ab2dca39c97c5b9cc494959cbd40bea39cc7416f392254727528b7122a36189122456a555e2dcf512a5888ec95322456eaf16e51b0cee2dc5bbd4494f61d4ad5babc17d259089f518929cc93a7e0a4aa94414a36083aa543ac844893f0552b0d1f1f122568ad2464a2b48da429cc7c8290e9c88728d2256c9422d6e4786f51cad4a2b44be6e8f84394725488b10be92a8d5a2c445cbea34be56a5988b128c21d223ac35254ac4c94a58c7c5493252963378e84e54947c43cbd52b72728d9395265e4e52f92a95eab3)
(k 9 14 0xa50c152cad1f08dac4a3a790e24a52a8c92a1e3ab30bd2955a478ad17a56c34569464cc942650f37598912643c50d15d7aad24a49532568b37ec5e2611748917569ac8982fa5525989dc9890593a3c254913b89ba4e256733f47b0c478915188f5688f2b451a26915e8fd2b492a8d3e3c482d2478c4c8b8ee47a3725227374cace3eaf090a0b278680eaa1295872f478262ad244a15793f2b2af4388aabc2a6732362ea558a0c278ee1de4a14252b0c8da2af597a3e6e4dc56a724548f97c952b04dd3eb13993746e5f3114653d224950d3c4ac8ff3743c748aa1a8dbd566214bb1cc929faab434f1222123254fc2455aaf869e32716696a2a4561a28452ab5e32f8987924e598b392a8ca0c144152228d050ea6b4484955b214151eaf0ea414ee4143aa851ec30d613e266731b2ad4682bd417d37147258d85f415e25252547839a4ead47478ce44e5564e5e34924e8ea732535a94598ee458fd3991d2b496a4e9155a1a78c4e3eb7)))))))
(br 103
(br 121
(br 130
(br 122
(k 7 11 0x2151aa108b10f9ea151a4da94a593640d42b312740c75216825285096c529ac9b22d1ab713e4d892c1c2153647cdc969fe49e531350aec4694a4d8b78185b91b41878bb26d2993ae4968a9c9ca9cb62649ca113626d6e1372753a16821423fd3647d4e8514e418ff4da9642c1)
(br 137
(k 8 12 0x60a5a9706b5b9722cd473f1865c9450a7285832912eb935860a04b995828c732aaf4b70f2b90a34097254ce6c14dc9c618a9598b92dcc3172b335854a5c4b8e65ca9c54accf60b7399545c9e42d8b3aa657204b94bb05370f0fa0ff2e51a6b10f469dd524b47910a59d1ac14d8ff4a5370853066e94c9c174fb2d508a925aa159aec5d94e21495a356e26ca313646adcfa1411835339a6c2f4ae5ba8e3e28c51b0c2447d51adc9f9373baed422ec8511249aa43e9760fb415655142a85671b)
(k 9 15 0x3044ad1f51af44792b5392b41adc4ad1e23c92a8c5450a4fa0d7a5b895a0d82a504fc666e4dc47d9e0ebb2824694a08548cdd764452511fa287120e6e7895478bdc54cdf1b5e8732232b60a6c26e3626711838a910ef11373308d54c6c54c0c1f4f629536978f859bc4a91cc2354e54c0c23552599254ad36f707b83853a4c8395846cdea959b1e9e236a741c2a4d225d3e46cac25cc195a0c27e6e23246a7e0ebb0974ac38c64f247cbb8d81c523674944bcadee2871f295829b93ae48782148b599370f1429ac6e6e11e0dea95989b50c6e9e1425da3c96a36a70f778a369b938f74cd1b15346d3620e861729b2368f9bc9e3214b4b93f4598e31c599fe373728654854cde374509b2ccfe339192a58f4f08db1d4a5094646d3625b250678da854e14a5ca5c53b1d07279584dd0a0ef1b2e5528b11b53a8c529465491b539cd031527e8b94d89ba2a5c5c8b94d89b29e37278f82ecc754cb497a6ef708b9b8a5285073308b54c3c1429f1428f5dc9e0ec312746d3649c638e6a7c6d4e2ec5dc9c458714dbde6e2445ba944b84bb0d7a5c9523dd1b22d6e8f24e2de3625c469c4bd10a4852eb70a190b05ee9b054c858e93860c86060de6722e36a795933177278390314ec31829b09b3c899a6d82970975489b5c84da356e2f4b92dca78d8a52e4a92dca781a2e3eff)))
(br 120
(k 8 14 0xa72cc16f354d827c95accd5731f0c32e53a136a93a859a764a136bd2ec9ba3e4dae52b19172538a7294c70bab98e846d16b923645ade3e29629e365e94b4ecd47508dadcc331e42a512e46d7a63976951062e4b7478bd2e4b74dbde32ff1275385c986f75991d14abd11d52acc494711763ab90b311aa78e8a990b0e560f63587b53ae445adc28c878eace3f0316e1c42e4e22956f434d8a526a4e54a4abfd2753852ced661ac5d84cace968709d4dc9e4a14ea514a9b136bd23ab326a4a89f29c9b2567ab98fc3c7f8b75298624ea530e5a09d2a586750bb7f9755ca543dca3a58a39d8a688d9ccecff45a96321660d2a32cef75ba942a445a9422ece9d438a94a92b13a8313b47a2c45a56b37bae4285522a546276a97bb0e4b07)
(br 135
(k 9 15 0x2853b14a50a2c5289d568953e942274459ee419273cae445856cd5eeffa1a6c8e8ad31e764eca1bfcaa242ff2e4c3328872426b528a1b0d2aa7172106ad4e54a0bb2f21e3ab3172619424588749c3da36c35389acdc4e87ba5d73671734307ba1586a14d845ae49d2843590f1d59c94468c12764e0734dadcb38e82a88d52cf412ead4da55720ae9b1661829b5ca1c2548539a9c2044aa74b94da5d871f08d4596618f4b12a92aee4e255255c88b13e50aec21c54a5454bde528cced864a49d053b1cd68d1e45d8a1458a5948c34e8a55ca1e3b0713626d4e26e8313a7fa6c13a974da9d821c4544ba14e7b22c6b9ca341e4e26089792a6d7218e4dcb6871ac20d4a53a2c1ae7a90a6d6e284485fe5ca6d7631c874844ea8566f514a5e9722f43988e54ae4f61ac609727b5381734b1cea69f9ad6e1ec6b2a4529429707b4ba9d86119274b9a1ded1b1427f0856097a122a0c7ca08792a66b675c96c7b8856083bbdc9ab05fe14ac14087a8f59ab048faf53a1512963a92a6b670f54d5831f5ca5c3e92e54c389dd7209e48a349710a795b9cd364b52912a13f439ac7746ab427eff46cb9358732e4eea92ce20460ae42a9ccee21cb7172773ca6c2e4d64a52d3ea5c3f8949f52e4d88123694a447d3d4eea15d8196baa5a448510a1fe969d10a1ecfe5d894a14bb408850ba90a7f2510a4d923358d83f936850faa94ea856713)
(k 9 14 0x3fc14aa38ec1c8189b7f87ba948e92924e8352a8e0e0a57ba6ca2a8e26c108b8e8f7898c728af722e0e11d4c60e930d641d16a7819137eae4474f51ea3d6527f9ae0e28c27a6c7789aec9ea421532b1fa54c7e064dc9d972619361869593cac7ec7e220a37e96c5155a3d546529ac9a9ea52a6c4d89b7eaf41654d6ce9b938a5515113f4b3c95eeb92ce4d8fd3baec4e92b9b9272746096e5dcde628fcb6269709746cc304bcde42c12ee3a24aa9819033dc609864a5374957727166618f75b892b0d52304c3939772d8389b0c17ac9d1b1354993613652c85662372161bdc0ef217aaec939357b84d952f7599215dc8c2a5464b87f2a5661ef2914b1b5b849d3af56084dccaf55dcb626a104ab1e6618e31d3b4b938a52baa7ae4c30b94dc9dee47d2d256276cf273dd2e0a74eb0c14e97979eeb90bb25e5e7b9d49b8b93dc4ec9d072509726e4baed3647c53a4ec746d861ee4ba6c4d8bb47cdc4bc7d72957e8bb14a4bd86c71162dcc79d96512a45a0d7220d873325e59d5325a4eb1d462dcb9106c7a589512a92a85772708b5c931618b993bde0e2747ea6e972424de5abb12e4e96e4a49d618975c861a76562e492a75365dc9cba9431b14a3e8499371b5b88d93aa92958612b46a4c9b2564d94b54d2b35a5d72244a5a9413e969d24a244a33092554a8566f789853d2c89a6e63976950953494a5d852cad8f2105694f4baa86730d392754a26cbb1864da752b272ea52aaa2e4c7136b718e45952a79a8c3226bb50c6c11a9325e262dc2e65697478bd2e4ad1164badd360a6cad4ab714b4e84592445a573952ae44da5604595ade96ad41bddff19))))
(br 129
(br 130
(k 9 13 0x2caa0aec87a9c5594e59ae48790f59b0c609862acb311aa75cc342dcc155841957275d8c121ab75380f70f92a5eb759bd45596606b60ae4157415bbd47eb0e1e2dcfd24f2524a3fc55c9e361ed2f5b8a1bfd2760ca442855c9e4a4956e2ac8d14655add834148c7c6096e252a0b0441add56156b759894a0c88a36b31fa11248d04a52367ea356e0eb410ea41a3582aba38fd1427eacc4888d5c8912948d5b8a1a248d60aae1e14246d52850fa4a942468852547d5491b284a0c948d97e4ea311ac12361f54650d5659bf44882ae8691418a93e9630778d9f492bd542b75dc4c4794628cb910690a958230419d5653ae460bfe862cc63bfc2349711aab47ae46394e2ac97888a751b0d520a5154f747d046192529a8f1865d94e85a0c6c31d4a5057210aa714a55a3d87110c3296421ac51956929728f29c5ca0e82c1938949c441d8445922284a54188314a5cacec62ac41bdcc114a55d8cbef511a2ac55a9c5598e5ca0e8327252252912954211ab9868a320cfa0b93d9566709155cfc244f71b59c4c4a54d3d823ca78dca51a2244b9568f116a729a83a0bfd6f2b)
(br 120
(k 8 11 0x24455a94c72ecb916e5c8852372713afd61a9c878f74e8a321e8eaa4439467badd4ab316e5d966146a7619250eab75cc3452841a3aa5518a52ec5594ac32e4a39eeb3172296856188552a9e36166a51ee97ae44792751b0e4b2b00ce6553bf57221c4bbfcb9294a75b8b711b93a445bc75462549129452adc2b2fd4aae5562e4505525b8877ec75671f0aaa557a1471b5b828e4ebd2cc519eeb716628c59906f75bc954a4344e832a2cbb438837b92b255c829e4e215532910aa28a79392b54c3498bf451851a75fa2eca128c4ecdef754c958707)
(k 9 13 0x1212554f271825b88fa1bd43d5822955a112a39284aa3c3c92aa78d89530c51a96222dcc10ea4ab0c5195a235825ba96432b182474f52e68612a2464aa30f25cab4aa9ea1126b28e4ac193895186a354853972795bc7c51c275864899dfa12abb51848acc4964e24686b95687a91f92c9c48a4afd6084948a91091278b3399d447e8a7aa349292751d1f398a344a956f130a3172ad3065622cab28e3e24c63a8cbb1473928a7aca42e5ee8685c98f4b0a720d8ea38ed460e20c558c746ab485182f506095a8d498c12b48531ca15188728c41a8577079390d142b30b930d4f2b1471f0a38ea1a24ac350c1d522e4c32acb30b94598629ca30675ca2d1a3fd1d30d571f1558e8a72e663077ec8c1faa7608fd11a235faa75c84385ca1e3e3c9dc830ff4351a3fcf2a75b8fd44c5482da7542142a945c1c8ea1a4ae4e04296d3a46c1d521ad0747dfaa7619272dc23a873d5325492a3d543071063fc3b92e43ae50d5695241cc11153d4fab750c4d7624f250c13398e1e56e1ff430cf272dd4f2b0b77a88ebf44ac9d4e24ead17261bf47ea4ec135c7c4757222a91242a55b8a5608ad30450a52a0ade4a24a6b47dfb135584747f9dd0c89bf4174879dadc2dc5bbd4c390856d0cfd11d3f52548ade26ab10d8984ec4c8783856c74c3549132260ce7b43c34ab5ba85670f)))
(br 123
(k 9 14 0xf1294828f15e9056090516ef1528a13c55f0725656a6c245425e8a126a8d2f646294bd2b632304b716e7508d285824656e911f21fa8d918771fe4e973678cab44652d4ba1a50821682a593560a86372b1fa11aad5c8a53d45690d468ad2149d50cd43d897a087b50c958250c50dfe8698d2b5bc3d37130ad989ea3f5190496329d3dd2e2620e4656eb920e4156ef516e8c8b783c4e562364ae0e5bae49589aa4a9d214a58dcc5e204c95aaf26e37310a526e4a2dcbe91bd40ae9b2524d61e7b568a0cb5294660e1f34b12252cac8ca1e15e48ca49da59ec8693a9b9293512215a7fa99f212325123353dd2c92aa4123530919abe43e9ee1e858dc4d42b307fc64549ec8884de1ea1436368508da869f829252373787b04a34d84fc349b887c353654a8511232fd59828d37230837ec643c94226d66142af25c4852552a6d822bca92cdfb0f8982868a4e54578c8c898de4650612550abe1e7b10a2da1e13a7121506234fd4c4f591a2c495e2284f148842a94a14184ebf43d916a987cec4e68a2e662879558c95578943829f21464f93a54bc4549464153e8d8688d2a542152a159c6e0ec3)
(br 131
(br 93
(k 9 15 0x8f5184dd1f274faf423c7d4fae48da3218ea3939278887aa7d0a9515a2b52a49d1d44cf54c84c9f47aa54b94fc3c9497229687253135691d3d48ea53134c8b92bd2a0b93fc794883dd2c3fe969389ab421d5a31d22a30a31ee9663a563203eadca1a667b4892aaf07b899eaa382a0c2455e1f48abfd3215e619f5522449f07543a0aa95c898c8c47ae4ff4abc441a2610f1d246f51ea4a899a368f82ae49788f11eb98291b1c52ac34f848e8a42a1d131fe6187d8987723d73050fa7f9860a623d0d724dcff47a555246cb2c4c5c96589c3c51495419131fe5cd2d0d21a7f9736743c8d5a10563a0c31e471d20b1311e31d2ac312943646f551a3424c4298e4e5b9051070d20b3708582823a4d234a893a1445d2d06ff0fe2dc8d498b70f596a8a8d1322c32d43cf65794902297157fa37133e93746c828b73291ef512327e524ac9f8d91f2724649906ff12624c775b8499dd1a2dc3d50651a343d54396a367b2b89320dff134882f98c832472f1661027f9674b99a4641c143d93240c4c95578a320c23cea46d2b1912a22c4f8ef1b42aa47a91b43ca323ec2195056090d11f0542a3586a1)
(k 9 14 0xa75bbc45ba845e892d0657050b750c74828952dde2a51274889127de250abc14ba9a0e322443ecae0a46c95c9c82a340ca918dadd431304753a52d2d461eb0f1eaa3152af15f1b508af2362dca920e7609192c6d5ea37891b11631e561be36b9022d6e42cae1e99bd60a1530f0465029688ea953b4b51813a7b2b69719276fd57842a949910a959512be969110a49519a5a5609f4b214f69d87a0c23315579192be660f67f2bc3fa04429192a4f69d87842c1515152af15342a945690a2dca94664a918da8626b318e18f2f44c6384aa049d31ece89a8c8d98e25463a36a551c651a464a9454af0a354ccc8c84aa4a42c4ca354c6c4ed1b24b1d11b37cad47275085793927c54cad8f2f11b52845a4b2324b3b46d2246d3e1c48d14a42aa656a37884fc9cc72667b0a9969fa58c9f10a8399a2c284951c525aa92316c5091b0d4fc6c8d93314178c6d1a06f78a8c37a5ac708b9b94137c6d5206b4f94e2951e41b1c508dea393cae0a10a8321c54d4e578855988d2558e6b0830e25491a6b10a389524699d4e20c2e4f2674fcac10a46c14955383c91a4dd432cd0b054fc6c59dfa4694208589a75661cc8513a4ab1d4e2449d13afd578257255091b2f09d92c4c37846d0b595091b05255527b0a12cd3b1fa54a56b21f50d285234ec54cac549acb39780ae8554cac2cdfa54ccc42d0cf582a2e1ec3))
(k 9 15 0x56abc0c63bab55e82ccc1dd5e1e43cabd6e474524f31560c3c2e4ad304b74cd2e5781ee6b671f4608b93c91b4387bf44ae0a1dca1a9c3cadc5ba861f1b0c746a3a12ac7a18c718e8ec7dfa4748e89b46c848fa5705608638912b526a718e4788b31d4f4311aa092a18e4aa824ccf11cd1a9182856cce42255f31f0a7498ad2967a18e53a964219c8ca82c74a8a0bc449adc36b060b2b8d80ef4b8eb04ad11d5bccc474a0c55824651d5bc3c15a8eb05331233f4b96309badceb1d57891853d0cb79a9ae1efd01ce6ac13b8735384895b410469cc89879dc53857c74ef3f126234a154cad6f1b89aac91a363f482a46c12dc5356e831214161a8f9b92343c4fd2b192320fb332a60a48672b709b9089b82b04255562ae0a43cf110b054dc6e5608d3588d4d828293af97d4f50adc16f539aa2e0b79bd4c8cc5cfa0835bcdd231568288726d1b35b384a9234b95646dfd1b98bf626bb0f1285363c5052850f539213c42ed2a1769590c641c6325da57054787a89b1dca7a1a371d14f1526e8f8972ac8d28657210a78790f8dc4c1373346eaa8994344e1e44d7624e8f24e4b98e9b08da158e4ba9e5705608a714f1b27a8292b4313d122958ca0b1f10f0ceaba38af033d0e6b0f5391f247314bc4dfac3)))))
(br 121
(br 99
(br 131
(br 120
(k 7 14 0x1acad2dc13e958ca0aff13e24e9f1414edeeb79285bc960ab908d254b94f894a5a27e4a9125a0aa9f92a656ecd1465985dade4a4957246487c144890b2554b0c0a73d8d659954548c34699cf722e5245d2796859859b0cd6a9276458c335adc958d727928c31546722c0ab633d93b3fd169513b358ce0bf4b25b3b45a8c29b4b98bde3214993cb44dcb97b92a2552f9dc6616a5)
(k 9 16 0xbb479321ad831d27666c44529622c4a5668358be2654f1d46d448e851962734edea1cc35ced9a1ed86a907d2c5ea1ad4a0e2f5475110b132c959ab710619ab70a31cd1eb195895b34b62a49f2dc7aac4a5358b124acd16224a714fa5577270b65d8751f4cd2745299b2d548953dc2aaa941b3449d3b4a94e3dc93a9f655157229e4fa0d9b110a79794617cff5884fa0d9b1d46c8ca5a764b89f12e41a3d7225c53d62836183fd3a6b186275272f0912e4f224c529ad3b4b1675451a4944fa54f2bb9384bd2ac312a23d4642d175889da562225f5b06b8ea4f4b4ed2ea5968aec2c5bd2ca594aa7ae49c90aa7906c37bc644b4795d9258e911464479275896f255c845ac497a76939ac539164a52d49c5393958c74d68d5288ea2c106b1254d611a6b10ab12554e10653ca5ef3b16246438a327925296a352abb618b31865996c9285496e838e846aa4b7949ac2ab294744acb44bc95527b25a49447a87113c91d4b51abb669410b1a083daa48d97cb41751a2a28d3c88d495631d7ac3c4f952529415c906097619fe7704faa4b7669867fa0eaa25c8ca0cd615323187193e892aa412ec392add0b4651e4a42527d23e76a2ae4236528c9331533f92b0c888998832ce7eb706d41aa64acd7b9290b90f6cd176c3948398a51cea2f50f6cd30e4aa9035d3cc39f85db34c314a59cee52b7879792cca883e8d6a55b87d54a16c315224aa9878b385bd43e8bb5451e2a45ba44a559b365a1628f20ca70a52e52617293a596c968590b62965a8f88cac928589729305cb0d1e3ea7c3ea8e830b2aa59cfa29b2d13eaaa32792a36726e13f415464b3f47aec38a4a1552a1c48329c54aa725a882a6a3259f888cad25968a7609ae4f05))
(br 89
(k 9 14 0x10f13f5582ad52751961e0ca9978a1c85843e3a85a1d0555851c74f74150f78a942c4a5878a58290578ae45881b526a910a9dac485a960a4450515b5bc3d2e2440d70f5ba95e2081174873fcdc54a2282cfc4b93a2a50b48c3c1c55224d4a40d0f4e90316e38c3d234f55b3442d56788a911642a9455a169182813a837b94f4b1ee0f6851bd4f1b1227e94754aac2248b245570b87b0c818b1335fa4465a242a51624450b9fb0c9698644422cbf0b9f911a7b355619a618ab1bd4b0b788f14b53f16e3a847aa54ab913f3dd1e3dc5894b3f2f82dd2e41cfe7628cb129488a4caba7b343791b207653fa9e25e5e1fa97294a99fb0e0b2b0ad438fd14f8dc1425d629d5c854a1458a5e23ab18790f7ba75860852a69f1b0be9b9ee484f787bc485a0aa788787aad4b1900df4f54c6d0b0fe5452154a172f8280cd4e9232555c2c42866cb6720a74192ec309d244893daacb192aa4418a522491559214952d4bade1ef5)
(br 149
(k 9 13 0x78c5c91a6319262cd30c09f4acc63253cc112b31125255573f618a09432a52596cfc9fc8d9b111313f8f11eaaba7c0c27e9a2e6462e4c31867aa7d8213ecd14f49d3eb91524fb0c2f854d3d274f99a7a987559fc14aaa62274f58ea422a455972fd2427ba36464746692aab23aad242a9788f713ab10ad7bcd42427badd5a4c5628507d91834aa4ab2e69a2b4ab2c662958c859e36a928290cfc9fa5c558fd4656254c8e0aff232263196192748c61a3af18189f23498b0c93a321175f49d1aa5888c114591ae460bd4a6982c313b8c8c193a960a1eb1d484909527e8a5a071d14b2146c8c15b452963a29642f12367b8f713b55329431633142833cc449c49d2e626b4a8f74854d1ee5913a908972ae9a6b52c6449d4a4a452c6452c84b20974a94b4d304d7057fa9c12ac315293a962207e9ee46a557331034a55623f5869712d3de164b52ea58c8c345c618a58ec0c4d57223a96a8c9527f213dd4b0b788b12a445a5a970a793ea97a8fd49c3d92ea90dab76697229eb161cfc2d8de4cd1642e5a0de2dd3e3646e4e16e5b1bc42d273791146a7e7e42d197ba960a8f)
(k 9 15 0x5893eb913e58956cd30c1eea9618a92c59a25d725916e589273f466c0d573109f5c87d4b89598c6490a625560a4b5414e44713ac11122ad834312e609f61ef50f61ef0b5283d94b030f752c65e22e44387b5c99a2ed8642c2350e61aedeb3f1721ee4a1397a9ed1aa5878206f558a5ca5082a95265b20a1b50620aa561c6c7a97220a8d3c54a274b1073588969ce0aa561c2c2253e56921414cd5b89758919233053c54a8b1529887a8cd3d412d1ac3b28b933672b14baee6e8f15682a1e27cb15c855c45034150f6190550c1ae0a3c51143d0555c9d4a4142965dbf51b9195509cde52e6bad8ab095349ee860f255ab455a544a90ab198bfc5893a4d50546ae456d2e0fd4e9947ea5450cfe46a1662c3042b0e3612d408852ca34f108d165fe23e1f5b21e43de3433d93121e3c5ff4345842a3496a1f3b15a4293b4b0ff43c7fa1f4b46d0c234429bc977f94f286ff4ee1f5b35853d2711b4335c3c90833a052aff41556a58c89bc0c6082151a93a9442b06370508d5286b608a9adc3deaa7))))
(br 91
(br 135
(br 131
(k 8 14 0x852aa7aa6497252ac8f73ea5a1ce86a5122529eaa111f4bacc2530533496bdd0633566173194951d24a8eace965b24a3dc8ea4acda98cd14a2858625d673b948c32524a5eea509994b35e26b078c151a58894c15720598d6a52a6530520a2945295248c16522965a54e4b59618b90ca5cd2c25c8d52ac63a2e492a5ab124a4de5b057a9650a79bc74a3854d05e3254b41e33b59ca6268b1553b8fa29cf229cca1dc4f9cd4223a7aac4619eb0511d494f25265acd478285870544c27e8f4cb365241492c4c92b35e2bb)
(br 89
(k 9 14 0x20b3b328a18db0c25e229494a9a89da2c9125e0ab91525c894a94528ca91788a90ce3fa455626c4a6aa82a5b5b20a9ad8d3b4bb345092e1d4a55589714a8b32a7a5882947548aac529959b1d10a23683528915c8751628510645a949e962b99d852a2c52cf432ac63b1910e3a8f754822d4a650528daa94192eb91225488d8a57bbc50b4f61819d560cf59548acaacfe0eaab4b852bc4ac99516870cab18e8a917247a0c26d221fc9152bc4a5889215369708f25d5220c33a1ca7ac67f48aad9b25058a2d0624aa1139a7a0e36045c96168ea1c90a7a968a7d2e72a514148b3556474438cd488b1415164bc9572f50a7505062947d508a592e8b0f7a592e0fa9745ca4294a13f92245891264a14299b1b3288b1524883a8faa945a0c5e8fa975c83489b26e53b0c4593669b2c852924230e52244998ea94a0a5305296282852444894a7f8d891505362a4549a448ab4196869fa9517257887f25c3a9120fe5d1d523411226691f1227f3a8449fc8b52c755713)
(k 9 16 0x5c99aab0cd2e5566b0469ad5650c4c44d521231311d485fef550a0c8e8bb2ad9a618c38f83fe92bb08d5daa4a17aa3c22c7a942839b87a97261a2cab8f842952245428308354a2cab898549ac1cdeaa12264b5eaab0f242847d2566bc492ae4ce0f2850bd1d4de46b34e69bada241e5762e43a8f2cd559160865899a5b22d06284792c4cd23a7a89e3d6075b4d866aac8b19a7a89da2d726b24a488a9c96b22a725669ea474f5ad8b91e6061eab945a6e3e0f18fa6c8f9294b426e3f35496d3530f515a32ae63e8b1161e25c91c55c7cd73f89a5c7b8b90ce4845b2ae5a458ff7ba0e8610b4193645a1c4d865116ff41ac66e4b4874dc9d962a593b459ef4356d4e0854dd3c4599a81a7e1870521c41ac455b351e21c41936b150cdc21cb13350632885916834788b5c8619ac8b26de242c5650e66c755743928c327d0b216870659290ab12362c496c16165590545841cb53f20a8ba1a3ca1885ada6c4de4a96885ada9dea2c4cd0eeab12e9b10e7a905335561e21dd5749358669cc82af5364d11e23c653c5164d866c2c5650e66c7557250d61ad2e11d439dc9b2ae574ca6b45ae4558f545a9e3e3dc634fc285071b0ee1fc7325ea69f9ac13de213ccd3992e9b1528e8cd19c508d67f25ea648435a3f1d9faac8ea52969251572d1063295678cfe8611b210c22c4e654d2492a3af18fa2e26a51432860a42cab438ab0a190a0b374d86b0ca9090aa1538b929c5c94e8b1ee82846a95729b14a283055c87527aa58e9eaab8f8509ac35a368310a172792792e9b14e48529428571126b47d2e8b0a7a18fa1363e9ea6b0fa7750aec2e4913a89b09e4bae491468754fc9fa360a475ea52aae26c1)))
(br 120
(br 131
(k 8 12 0x25d3f4ec89aec89a2c9dbdc52a263fc429e427d4a7fa2e961868529644d162a6aecc616a57bc64244c33299a27f3b13b4fdee6b13f89a2c4581fc8b89cfdee24e9f47d470b52cb41ae7e116b98f84597628e9e2ec8b25e7f139693b22cbb94c145285ccfd2630ca33342e526294a161bdcaa89328c41a7e6250848b35674b2d93f152c30fe2a43f95294cfdeea513f7b932cd3593b276f727c282f7a28699dae42a6b39fc4c4c8992768988fb1a94d24fb344f835a9489aa67ec345843cfc54b0c4cb357725)
(k 9 15 0x334b30b38d89723647cfc4fa964f050cd8d94e4d88299b1b47a8624ea72cdef03166668a71a4538cd59c7607170a58589aacc4d8a7a948559cc5ee49c2154f1b0a742bdc9724246d3911741d0deea57fc64295319384d92535a5c90a4a2865aa512e53892ced362b4a73f9172fcc445a36b37b896bdc4948baa72d7ba942368314b2d11b3f91b41c95eeb3a7824c85a0c529ac448a12f90b52aacfe4bc9c285862da32a0c359068b5289908b3588b59906a59684294a9d8a9a09ac9da828b92bde7e1ee972423de52a523a12e13379529ac52a86433f09b7b88b2ec5955356bde8a4fd1b16530cd64d88748516f752cc5ff1308f669728984c91ecd2e556132559033dd372512110a2459b358da062069aa44857b881a448d9fd56234855197e62334336bea32268294166941282cd819ee5181418199d9a505ee75216629b0fe5187f28e8a8288b3aaad120cd55a3c7f99a4946511b055c9ac3ddfe1417b9d43c9ee85818912148d82a6d2e1366925296a34157450a7459366994953928a33363b0311db190345a3626deeff10a4dd495155924b294fc1424493a267f55898c0c5ca273f45877225470b5284399a2e60a8982259a5c93f054bcfc2e5fa82852a14414b655a459a89c6c5050b988a38e8912259b0319a1ac9b429133f916334b92d821683134bbdd671f))
(br 130
(br 131
(k 8 12 0x5268a7310b4584b916c3948668a561a2d1f3f1ea899294dd3e1967e24b3f47aec4784bca422cbb4fcdc5d8bb22d2e8f61888cdc8f0974fca59a11e8fa5ca18834f89747a3e8b5c9ff3311e23d293fd061f47f97cb930c506564fa0c7f9ad2e0d69f4ed0b26e2e5113c8539434160cace64ad29141958fab951817e7e4fcdc9f93f293fc26e794face13e2ecdd259fa3d772708b8fa5628aa508b88b351e13ea513ecd27e4fe76c39489dc7c85c9c418b645a9216c8b9fc9445ca44ec2dc9e8294cad72f7)
(br 143
(k 9 14 0x5c91a8b0f5334c12963640d72a30ff23dee2cca59288d5c96c27d7210ac32e5821ee60bfc4ed868c8c12ce831b50890a924f54588a94a29fe26c81a2d72c146d7c46cfe59866846a2606674d8858794dc0c819218da9442d1b4f846a6e06c1398abae53f14e4d9225cb044fd4a26d828d45cdc529829a89ea92a5306be4fc66bdc4dc9c529ea564a957d7266c6d3e0cd398f513ecd152b926d168902a8da734d9ea5cb043363681ace822831b16644d1640ce73723693ae6160e62a516890a945accad94e1fc8b1ce6e5cb043dcdaa49033dc29e431bafa95866f1425c85cc0d27488b954893966915e859a459a27f133d424682cd0a6a245c922c1a0c9e1628c53c8f669733f13388a949b8a2ca5417f927899035cb051aab030ce28b47861a249f1eb033dd6629439d144693f29226ff35848bdc668915e8ea22d1a589cc969451c5ee8f2064588d6094926aa0d6deeff4d8368ca4cd273aa443d5128d5580cf4144af4a511e19d3613f274cd3f35a341fb3f599274cd3f359f57297)
(k 8 13 0x2844d9bc832acf51729682e6bf418dcac4188f4d92d95a26971861073744c8dcacfe1628597e9e46c9bd8d1e26c8350c4dcdd2b4fa9446d3ea085093f37908284e7370a5a68912be9ba0c6c5383d50741a7aac4688d88ae65659ca1286509fe26c110b282ab0f52e93ebb1560fa5099c7f8d94185a0e6e0cd286831b14aab222b9052aacfe4b8a52da3e562eca1942ab2e51b89cfc30ccd294b38d8a750c972948dacd72236b314b278c89b29420e36cd28285859d3e32b995bdc22cbb0ce60a866e53e3613e4685f27cb6a53041065cd351229d83411364187b91767358833e94d15b4bcfd1e2944b8f51f4a541cfc53b043ed3543219592b14d93a364adeea58c89fcac08546ca54a4d450d05829fc6e26ff)))
(br 140
(k 8 14 0x2e47526e49dfe3fdee8523e7f9ee3a8f79a8ff1577fc6c256a5a0dfef74297c4ae4e8f9274dd1f7e8b2c9e2623eb944dee2274b05f20e97211064d8aa9e6568fc9cada260e2751361f46924506baa14a5cd656f77fa5c518c32e6360a18db0c1fc9aa9e838dc4cb97bacc2e6660aa9e5ff4b0be4793e948797faee4e2e5ef071fe156a39688f0a355c7c45c1e662ac4acb1a42ab7f99c58946838738988d55cb64e28cb12430b44c558854188329e4215b3995f52e728d090ace95d2e72835888589bfe3642d2724e6194b89ca426c8fad94e50859a174f4189ed3e271b11627c89a2c44e56a9419134bae41ac8b26d1a4ad134b8a5c5c4289cd4e9f1b29693d0c0d2ad2167b1328645c48d96722469b2b41bfdeea5)
(k 9 13 0x49e6e14b3795c442ee6e22cbb9f83d4a539a6e3f1306b8b87d0fa9f47e562947d2266696233566659b8cd16665106a59487a835976b13288b52b346692552bdd1f0724a1ef1b42d0744cca2371309fa8d1394c1dea49d0b11394c1c85a52f712789c6d4a13661c943fe971d14b14b2dc9e0e4960624b0385a1c4958652860975ea1065b2072b26cbb7fc843fd31428970677fc854a20ec307f1ce0e81a964a42d1b40c819318da144fd2d83aec42a5deab127e4d90b26c859ce4e13139cd4f58d9652629fcd48398217e7ef55dc4e6ea1066d06560cd9fcac3368290cde0612d46a94a08893c8cd2965a2e4a5099296cacd9fc96221829fa5b2b08f4384dcc59b37858c112da991a4dc45a0cc4444f560d3c3fa1616546d162214b1114b0b9693511345496833f898494f2b9474f50971fd66cd1762ee7f1312249d0b5299a33485a96264745292e8d42deb2d8b87a893c463a40d2785a1c529eb2107393a3713166399118e8911668b8591b4fc9fa5c88a951acd07aa36264749b24489bd493a428987751a9452966cd85cb44d8a35c8a96693f09166c6c2e67e60c9e161473f1829fc9c46c6e2613f92ae49f9831d33460bd43050e5181964a9166cc607418f84d5fb172beb294a7a8ad3042ea666b210f590a2e89ca422e620cd99a2d4a142871d489a35821fc5dc4e7f1d060a345d19a609d460bd63a4f521336361833329a989830346e3e4844588d336433f26211ac12266b1b89d05feab)))))
(br 97
(br 123
(k 9 15 0x4ed5293c1c57cfd4e824a22a53e93f5988b1ee3f1309712e5f12a9294a6f8984a94b2983826d83131314fe27210a72cd524da0e40c98a4e9f85c966ea126a9f936538a1a969d2e45293b4f15266a849b959a5a5d6625c505354e9729b14e59c6c3f50e4b9353f49ab054f3b8f8a51294eacc5c9526096687042cd58228566a725a136a107d52a76422545493b51d36a5167359482a6972927eb992a5e262872d14e29425ca73d9175554ca4285172583c3c25d525094a12eb94d89b99450c6cb95390b0cb2929f1b12eb9598a326cb3152598b35ca1c2e4ff0b62a5729bad95f1825296c60a6c42ace369f0aea8a8540c60c9cca235721ec42942c1294e6a707bad93b2d648535adbfc608e2b94da5e3e22c4593e2871f49e8a7302baa5162a454a5ca79dca44b892aa51685ae60f050b92953649c93a954e59897a9c3face0629c4f92e4d85293a7fa7ace1e14659d149f885cfd6694a628512e3d94642e5a1fc974b405f459a4ff314a4924a53142a944e8975c897548a3c854a10f0f1fd6614a7f276a99fc962627ca74b41ed532909da2c4b9ed532583bc429e8f9bc83538850833fa544fae41ecca4a8f11067b42a9e6208b1ede2a913145ae43da9c9f839131e29b1319ba9e42a0c5086b8393711a3fd42854d8a1bfd069f08d4e91b4889d3d826a7a8d14b46e6252e868311b1da850aa7528af9ff1320e8f8a5bfe267b0529070f262ff89a2c8f8f126f0f8985366f6b56dfe9b4b89d2362a4a514e9da5c3c2750a9f07f4888d9fd3b4f152152a727d0aa10a58993e274859fe9e1fc52ca4274fe43d3e1ef110a26c216970f89a5d6719)
(br 131
(k 8 13 0x12540c2da1627c8f5dc9c23e1654885a3d4624a9f2168f5d89bc964f2d09f23d7614241a7e6623c2851e2544aa853ebb93c6423d4627c8f5d8255762ed722ee6e4fd069f142464a12357642d068f998a728285a7c5381c4f32b42d1ea30b91728d252a14f8b391c27ca19fcdd1ebb93c1423292a848299aa50852963249e4aa347895a8d0311abb5388cccca32323364abb10585c9d3ef105287b589ce76465164b4a15d83c4b93c8a908f9bc9d422544a8d4c146aed3e096a5359414e73b0953c9424b51d44c3193f0546aed4f0f20a8e91343d1f29c43d1ebb96894c3c5d96289c74304fa1767147cb6a225a789414460b2b21e7f8714786692a534faee4e2cd1f12d4968e998f10fa4ac14e28b1fe27f7b9692d495e225a3367288cee1e7b5489d08f99a1e7b12589a668b11649cce27cfa09f9491e9596aee3297)
(k 9 15 0x96c140e658d254baae221e4518e6c182c9c232fd50873558652acafa8c12b4d294c137850c9d567382c6c254a5304a0c95561b51b0dac1829fb030839b8878f88fc9c19d373752821507371722f440a94854dc7d8203f9d556872163c466aacff37598ab08e9faec1c53a60831a74c19d8b4c65168317a818f52a681c96d22747d60a6c2acb1a6e8e28f257aa32136559fd199bacc3d8b1459561173b5988f1e4459672d095b49129d10a3ca4282b05371f106495362a4ab3884d9f4a160860a6d125a426d4ac1238713046091c92a4296925548cd9aa2567134b835a744ecec112a5274feab09e2e87f789520f71342c6c13703929ea4b49d8f885899190feab46c4665aa192e4e9ec929ea9ba86287258999c4dcaa4e9678da154a2147b2743dcec27489a94feab1223f50a2155210b13227353fc6d67690853f9054b84ba750511b4a60a8523a96a42a5898b323e9b12e46d0b357ab054f0f176242ab236f12568f91f8dc150f4488d9dc87a6e675293743c959278fc158223f0324214b1b78a1e06752c6d0f8cd1c41482a248ca0aa5959052ae3f272061fd3640c486067f5588ecfd0343d164851d46577374782ed1e143034dc84609631d21ea595322c45a3d77191e23c51e28493a3e0a27e60cdc3c99af18e87f1214151f278ccac81927157039b8ab26c8b3060a8cc7c9f8a9248e26086712471262fd21ec123882bc4559832144c4d2e44c30543210c11831f8292b12b3386b42a96332713749e3289aec10a52bc656294c10a97aa85319b8f18e9058fc0c44cca4a94f143130be29a5299d432b127508ff1f828a529a989e51378850a14950ca4a90b310b133a96331b1ea10aa58c9054d48ea422166af560c3d4eff)))
(br 131
(k 9 15 0x8c8b926e5cac64e8f0bd93a9c5c9fe05547cdc1f632ff24a50c7d8cae64e9f24e5e8cd3d562538f519aa8a5a60c9d3e23238a7d730f1674fe4e82a323347d1c466a542559a8120a415ea21e7d25295669cc5153238a322660a4c5194abfc8ca1e174c182ae53e194913d452d054fbfc82ae54e13eff12ab925a27c9529cb993c145c894a5a8ea7d9a2932d7ac3d1e8d1fe096a4e879cd2a42cbef51622551acd4783048f82896a56532725a9283a97c829ce6e94bd442c8d103279b84ad0c4a8bf2794b343345f3064eff4fa845488ca4ab911acd478bd2354e232951318c9e482a3482823672958cbfc2be354689585b353ef121e24acd78845d624fb365a4c51d08f7a99a132f189cb466a5a829ea4b50f8e86543c82bc62751468bd1fe5cac423cb93fd6271096a6ecd2e5624dcb9499dc9b887a35730314e9b92f94972415fe6319a1f68a1f496a56521ac50c75057f87d5ca7e4e3c4949e28722e4f89f9491e78a4412a9f93bfc23c9f4aae63297)
(k 8 15 0x8c8f51facd508cd78acc49d3140d22235723c4bd0feab8989891391a35eaa71726693607943c74b9538cd49c93a9c5ea6d2e10e58c74215424bb356649c8ed6cb38c87b304b30545628f9ba5c1e4a12553e49d5629f2346a9dea07a90e5ca34a254d9c2e49122d574328455b04b317213f35aaeca1325895c874a449532f12e48e244cd1f4b91faf10d6ab91a5e270f2428e921242a1988ab0e2b12728d4b821e79254b18b916978c8243054fb049726e54442a7e464bc65364d50511b9aab48506b2864698a5442833943234c52a9f0d225662bd142829052853e5595b4c44d55f2a6ce266aa46e6250c8d1af5538b11faad1173045695287a0b3f4693f789313042a52a1446d3051b3f559aca88f1989829b08b4d8710fd91a2cbe22d174fc7d1e27ecc44c91926cfd58a848e971238b855b06ce2648d5091b98a9e26ff)))))
(br 99
(br 129
(br 85
(k 9 15 0x86bfc485823061a54c305ea66c2e4b0f182568ad30454d233da870f92d3c92925a8882c6e4e334a53fc294cd92c3e86a707fa79ea2669187b2a69e21e861ed8616ea52449d66c942456ef587acc7a99a335662a2ad182671064d8832a4df1ba784d94a66a6466966b703ca6e6252ab4fe2cccd3d4669eb430a1bd50d4d966b787cdc15b41988b39b94d3043d4cd4196737af8c1444afc6c8da6260c9e9e0549ed4a66c442354aad1862cd9afd13633566b704d9ed861365bd050542deac187848d31294ce8d8a5a1ab43ca0a4c506b70792c48da5662fd2428294ec17fcac48943568f915a989edfa21c335f2b35b84abfcf51324692acd11a2352aa50cd4c91d568995291a4552a9b13610e3e52252d0c9b56824a8752932474cd41522b35b88712a9b11a4c52acd7ed8cce07b4da6426536b72860d6911f285a469b92ab4a299a8e833a5491ab662fd3c8cd09192a8c48898a5536ad155516728e8518cf2398bf53a2630b51c4d94656d04959152cd23058d931137439d42455b152aaaca820d72748849e828710e3cab5361469d61c94137414ebd4468b7234ee4849b92392a1d3653a9424a9b29d4a14f4148c15831f)
(br 120
(k 9 14 0x66bf45495a2b54b2f4348785db362e176cd30c9b136a597c942659b07016d36a5978997e8b7868cd26cb3136b711759a9454b0e4a092a6576cd30e0e037c959a7faec43acc9292f5688bc950759a947e8cd83b0c2ed1e3fd0611e87c94294f71f5990f19b1f4dadec655126294ad46897c74ff30d5219a7faec669fe9312b54b0dfa14a8f858c324b0f2171f1864954a2b4a546cbd3626c21c48b35371f5b8f92cc5bae44c84dc7d6ecd3fc4ad0754b0c4ae1e26e6e1473941c4dc947fcacb642c85cacdea5ba830cb33d8b90a74cb34c35d92f09991a0d37251fe334ff4c986334a352cac25e935c99a2a494a358707a899c3349b3fcc3538a313195986fd41d720a8cbe467c90b3fc4acbe621ee4a9b5683357656a3c87a5e15159499989f32f43e4a9b1254c492be5371f056ae4cd92c1d6e791724ed4a2cd322e492b0d4617293152c383897a160f7457fa6c859664da955a01ed5b2f92a6c92acc4ee4b0715f12f56a72ff4dc7d6ef7)
(k 9 15 0x2ec5dc1c2c4954eaa47f859cac8e8eb1f17697c1d86fd09d172797e9461f5823054a9b0ff4bd364bcff5382645c9d5372f099978a77ebfe5610653926619bc4997653cbe0e3f453a8c23b2f56982133314e5fa9b8fa341072b469f22b5253f4b74b8b1162b78388f21a92a0e9924a3360eb73c8cd2944c9ec549fa8742c4844396351306763052eb759891c943590ec111f60a34439fe2b4c1469253e4a73ca643051a4dc60a5ca18c186a3e8d4392b4947cd0c8f91f33a359a47d0d183253cadd362dc4abf48391f495fa9d0fa3a8852cd0ec1123888a747dfa26c47cd6a56086692a4351d58a3c5550d9d89594a9e0e8d07c92583ac51e2ab110755c96f254d84760f3b539e5870f061a6e1e29d762dc6096e5289312a3a94ac3a7a6c4994a29586a7aa88593761a44858c161c3cbb47848b0c5d89321eb741b356649423e4a5ba5c53d1ea514e29536c123645cbb16e85c3e4a97acdea2ec5ba0c25d525c85b9728d60a6c5892661853e372346a9c9797224586b38683c92eb72cc46c93a16c16184da34975ba445b8c1619fb0f8f89b19a7faecb307b5c85991e7b669feb113642d66a524e48d0b7b8a51faa72cc9b97852c6cfd7fa4c4788f1fa8d33858d3444537233c82954e599be36c329a8a94a1ff4d45506454a54d86746cf759adc7f8f53fcb926d262158626459861264934da156e1229b28c1ae521ae82b9468469418596e8f0ff3392e9b52b065705)))
(br 123
(k 9 14 0x8598c648394a106b91073790741bd5530504954a3c5732b14a989eb374793b2bc78a0ab9256f58392b2767a895bd60a2e5e307518c115a609325bc3c296322b656f1056cc4ff8c9ea13147982b909f98ab66e20aa51e24ccc52320ac195a35370b0f51eb051eb2b8b827b4f5497266c147ac3c2a4b93360a3361f2b5b8cd2be462949313252c8c04399e72a52b49998c2de2b3097a3f390ea9f83846d0a7ea673114f2315f9c84d94e9f88a9429d0a5285398d224c53f07028bf6462cc4ea4a53cff429463656c428c613b550de8528c6e0e838c83dc8ca799a4dc59d3d531b1524ac1c599462cd6e137552cd0d11b1f6084ed1b3783dced06a916653b3410635aa4a337841aa55f6383a448f91f5282b29b46c7d8220d230a73c94129d1a41c6c9ba7ea08b92546b3c9411ad1b0b83a7e0a21a59adc4193e1ee4624449552839d8912469f85c1de2304b71827e8a55bcec8304dd1a85528a55b8852868fa344351ab9295829b2364edfa494f52947ace482a8620a794da1582a703d96f4b129415222be634a4753d53b1b41acc234f54585399a79234a08c6504ea54c4ad3e525060a838d84492aaf14a8b13a1c485286aaa1a7b54a0c7e83da0d5219a6b2149c952669ed1aa79dc1e1ec3)
(k 9 14 0x256321c4b90ea9578c1c16e529345696e712545bae686236ad3050f0872555a5cc8d1a12a2728ed2e86256471f09f48ca556cade29b10d8e8ad8c8c13f6563044abf4668a556982255fb438f885cad1f14e9fd0c19b43538cd20a4c52a9b28698895264a1a359aa7958b14149b0679899a951f24f9628e833a359aa78fbf482879485054d9214154ec191829495a1c6466852d0d5a7aa9c49ca53354e505052a666254489822354a2959aa74993d06d66cfca0a248ccc5072b14e8c92122a951530599c7e36ab0fd91a361330d0ab8cc6d4e25c7ea9c3d88294d8c9ec8ccc6362321ee0b4d163317e91d27f0f0ad244ca33498ac50b19091a6c156e831362c52f5682c4cd414ce8320a5c895414cd46a9dfb2395858a0c0ba838d8b72345ba5c4a61a8399c148a88324e564a45bc5666f1054a925cc1482a553e58882a643c92a8299a8d5384a99a2a5272360a9910d4292a5160ab141c8e0ebb08fa9c2a4633d8a2838c83ca6ca7878a710620cfb2b47e0a1e23cd0c46e0b1f1360a942945062152e52a1e136a50a941d360b2b5b9052542ca62415554c63618caba1a9c1d4ab91a0b1f2327884ea0c9b28878aa4ea2a4cd06746906b12324c487cf4f6955585c91b4ad348c87153cfd2382cadfa26ca723e2948d90aac1e5ea1e4ab9592b53c3c29e1a2668d2463e1214694a9b12742a9e57056088ea34954bcaa91a8ea52cd0955d8b1334957ea1619a4ad54aa88ace5556692a838dc64454b92969a948a566bc493a8a22c6b2aa830d641aee6629c468de9f246bb0fa2c6aa838d823671548835bca42ec41aa63620e4f4195c160ec3)))
(br 97
(br 123
(br 135
(k 9 14 0xf913a3289d41acc9b8f98f93720c4f4c6a159a7c4a535afa46277357ca9c2ce328f852a0c25d4a9b083a1a9c4bacd0b1103a90b1b598aca365cace4a07baca74b9048cd53a5ccec7cc6e3e1728729c5c887a0c8c2989b3389d3fcf69711b53942f912e25d3a5c850cd636b389bf4a788da1b3b50d4e15222d4ab921a5ca6c1fb3f9da9e3e494234835486b5093b53cfc948a19abe450e4292a9626122508a5284cb250a92864b0d2321425494b4f92bc426e9eb924a78c2cac8837a8a78f892a44529228313d41a4aa1a7c6c9286594892d2c975c92128294c95e20af98c42ca4755492d4f52952a0c4886742a86371359adc46d4e2845cd0c1731bb3d3d3612e9b46c50c2c8d93a52c975cd65660975bacc92a6c82c6c2dcb94d93750d4f3b8691b050a1636a721627c9d28636b309f24aa11e68618c9f9ba6dea29c2cd6e27e86495fb4b1294e4afa154f1b03dcd4fd53cec8d9662343ca153e9b8f89aa6c2748d0eaa113a50bf4578fe43d0e6a0a721c9e9d1e431a5243a864b4b10e0ff16643ca4d641a84869297fa6d6e0a194d2d4e850a50f69d2f5363fc9d495fa9789b0412a89a35522a52e094c4cc6a157894c4d6e53841572fd0b32c52e4f9c45cadc92a14918a948e0af526e5065a2e4f1928b71c5251425496e8594c4d162449d284fd1422735341aa4c1125508a52730d1558ca7294d4d06b715f59939a9a9c10b394b420c71aaca4a0c145ca1b25ac846ce5ea9f8d8b1284111bda0c86a34f645aa412a445067b548b97ea5c50906275537eabc1ec82a5286a151a214556522361a7b548b97ea9c8888d86a5a0831c6aaa929c3e90aa1153aa8d6a594ade7707)
(br 79
(k 9 13 0xc114a172c182a3460a84d71f10646452e0ac123e8cbf4488f142adcb6b310d829e24150610a971ac1d5052956e5c50a8345c1c465fa2848fbfc82ae4f15b80b6b94351a143b8c350b0560a6c2e4ff7e83fe32fd11aa59294db060a11b2912e46a1cbd0a739973058884151b4514538bc43f68a2a5ea8b83c8c295055b98214250d06c19b84ea14c1172b7182a159886a1486a3442a1aa11275c91986c148c891906859890521a8593bc60f0b1661f47524e989fe85528a321442a943ac8c55567948a50e3558cc1d1a304839660c2b39ba14609072cc86cdd0b711072cd6e41d25141839671910754967374292512585cdd827510a608c12160f295090d05ec350ab3059af61b3701d506b752841acc7d4c50d428a0c9e4b07788a726e538b72b2a2a82a6a163e8910a2154e5c66e29ca32163ea508529e8611b0d9b8711fc8d10aa711a42a6e3ec110a304a52fe2869b9cd828541839b044a5ea1149e976b2506c68550acca6a8a5350d54cd249ca8cb44690b45b89254b6b22cf45107439486f10a83a0c1e0b1b)
(k 9 14 0xa714ea541c4a54f2316e14ab75987f88586c6d4e236a783bc44656624707232b3ad91940c888b93c6327fc8d36971424b87b5791b3c56e304ee2dd362dcaf25d661e2a91663da8450adc858f678abc4343bc95e23f64644c579ee32978384660ea92dc2ce0e41e329716e2be0ef19c9d48195e1fde28586f1fc29636a729eb3167638284db04608c12ce3658e4a2cc1b5634db0653050a75b8b7928348da7ca9cb38dbc61a266970858da9c46d0b5b92346dfab38c897206869faa116e294b38d8b325dfb191663d8a5136975185ca5c52a9cb35b893ceca99671b40c93943a592781ca58228c2e56e9b12eb3b1c163e3041be4a7e95f23236284b39284da5dfb1923616eb392bc62629c8b13b538a75b96c1ee76970b681892a6ea18696e4ed4e24af12330d07b86ced2f2f125255425b88c91b8296c9dc8d4e56c4a60b3b4bc7c20b0d5494209554ced2e4ed0b5b9193c50514282a1a414d73b131435e212b5550a0b1b539bc9393a1f43064e658287b4b91942c929527b2dde2af83a441f54a2949d14a4ed7cf141566276afc350523298942ff5384b94a46d664a67f194148293f14aaf8c9ee221665cc144e9723a90e57c4c599721ec216beb38d8972467b7fc65fa42c57c6c898de42d5f2321a48c294fe2955f1baac158210b075a7c6e1af10938b353e370d1623a9334fd4b25aac143d92e031a45ff1b42d4a53c14a7fa7c6c1fe9f0b59c648d972152508b352c95e3135b94756c2527b548b14394f3b15258c2c16f3b16f0b9f97c9d8b12a4b78593b54c7ea635f2de3644d3b1e286cfca5459bc2aa3646c9d7e896bc478cec414927893b1b54885c8c37c158214b1921624f559dc145099a23294d4d4af15babe0e83)))
(br 91
(k 9 14 0x790f289b042427995a5c53657030759992729b1585abc8a8793182ec569a94879183133aaec9f8bb52c89cfcf6838a6d2d3f44c579135da862a4e5272bd4a0797ed2d2714a47cfc7ec4d2e20e52d7c4acbb2f82da14a553a26a10b14d4ca3a8a68a6cfd767b429132c458b362a2c419d4e85b354a838dc64484a514f3f08558942f99588dc862612ea911342a841ea9b5093744d0ac125628626a53184dd0c2948f66cdc284a52428f9fcac22aa912ea129506295154dc4cea0a5142c1358a566cac869431394c3c26cea4299a215213354a1d485334a58d83ac2cbb0a58ca52cd838a511529497ba9fa750a54568622a754a5430f1522c23f68a7550aee26f11078d91f2370723e1831f818a50e31f41e37554889b41c5788d4592f1f20e47e96294f541d071b4f8a1c3414a8b0f2a898245a6e5e113358d87194c4e1e46c436073711e41a1a8dc1c4188d35a1a2c44fd06a93e92f3d460cdd43135d8672265c9068b14e4d9071b1fa14e4dd2c5094a838dd6c8792e43e8623c3da9c90842ca5ea22c6738a0e367ecfc539722367319c52cf6bb508459773f0732ed42549731b41890d6451122754b88311f458ce9752d3422c94a5e66938830e61ccbb41d06370710a52a4e5c9132e5634dd1a25c9b89b38a36522944d94a8d90b065705)
(br 96
(k 8 12 0x29e961769b29e4217afd89a5c9091f41c9ba48fd0757eabe265390326a8ea2a794845788d5dc4e6ea11155384fc7c4ba4f2b24ea711b379085da9c98898c8dfa9789aac95a6e4ac794b92b0f595c851e3d43ccad4e14214aa143536971367e915a18852f66aa789c3c50893cad0f52895c9c81977375584dcdd1f41c509771313549cfd478bd295363f60f2b4b87744d5e094c9e870d1334dcdc11b41999278dc7c87a669392f2b0a11c493a365da36524ad1ba0c1d3e43c49e5687922a511b49e561fc9b5d895c6d4387a154f05)
(br 131
(k 8 13 0x21a851762be1715162668bb42c9c4a59a2ed4e113254eafd579272262ab3966bf52f2312e42c3a92a89bf55e9382152afd11f0b10a7ec4d7616253d543354e27cbb4aa26a12264a53f2e22bca339669552f562838dc642173f49d3e5392b4b90b57976256972bc07b3aa855e53aee2629caf11a42ca429c75aa8479bc8552c659af11334b899a0d5e10d0e37147c41a153f334589fa9c7eabc47c8f5794e911554fe320de29c952d93f41a14429527194a829f8d8a71534108323ca78d9cc46cfd4fa2c999fa93a5e562844b9f48d10627e8d53895bf52e7b0fd5083f4bea14f88daa48d4354e8524e958838da3d7705)
(k 9 14 0x143051e51333a6c93a0c8fa26771e24f60a416267a89ea963213566bc50f41452c6686464f198a3e5341eb2366ca48792b5dc142e92a43c19e9b2b0a2f582aa542a70cd7c8a790a2a2165c8e27722b270fe57a9e3e7a9550f23e59b3519aa57882e4ab3394a287357c93553bd61e29d21073539c41c64f1f1514d54ef582885255050ea4aa0a2bcee41495539ec508de55927418953354f1514e067669bc66aac2ca0e9a29c9ea0d0a0b14868e8319aab10655a9e72a58ca3c8d87ba18bb56d431313d85f1ee7f1b53855be43351b7893f8c895414335e22761ef993a3c589194a91948e0a2c4a5c650f4150613b0f1622159a4ac644fe330547a5c335e216246b355626a4299af18d8a69767b10a4aa5e3217b230ab9abe61e5352346c368fe534714bcfe0aa795857a9c5793a03ca6cea953d84ece4e2970ab27ca78d87b5792f191154f8af538a49172b4bc163e19c4887550a8e7720a22aab414ce3c5058195e0a1829ec2d90533c8c9abe49fc561e0cf2b5da9c578f21f4ce15e7b262414755099cb6106752143ea62674e8754151f38a5e26fd)))))
(k 0 0 0x0))))))
(br 122
(br 105
(br 89
(br 123
(k 9 14 0x42c99a5689a0644c55c0d4acf21e486261369f0a7258e643d0ec924284a1ecf97a64648409230526456d0ec99789d4342060a86cad3e4acc949443a9f39858a516b0d44c8694189a144894312a41c6523408989a441a0440b261b3967a8c4c91942c6391e94b24993d92112b26e52612853e4845124448c955648549142908ab0c2289429b9989520d5595c346392139886a434348d36558c72ae570f21a909254be3a1ce470326a908489427b9480f7358ca452115690a864b1367ab421c41a4a89a3e161ec2050d3f98e44d1f0b6490d1054e92f86d6ca2a1a9b2128794d869452430d51d2354e0b2b2569290e4acbf0b4f887833a6c734f90fa493421e8520a739588719e46a709f91923829394ad2387847d3e17252164868243c9e9fc42a3e3a52447c2c16549428da3ad064b1355b0490a125255b869094369621b5b21b4b8f821a7b54ce643d6e1e1ed1d29690a4b2f0f655c7e0621e4f99e8309186a9c20a7db590fa992529c8325d8c43d0d2683e90b5353852b3c86d4d074f29e21286a7ed64143060a4d29e5e2b4993050d141a6c3ea6731224793a869454a456952215825083a92d230d978829f48689716cea39a4446509a0a16d65f95852483a7ce443c8717c4ea1a55d3e731d099a4cb486a9f2f14f3990d28a86d35064e460c142461b4d2fcac978beb388f958594d4558514e86147d269f258592147422c7b9a89da082759e7b94d0c21e9da08679ee8e858508594ed050ba294123a22682c114a43a8495a6a91558a150440d2b48942cf94c9626b7)
(br 135
(br 91
(k 8 13 0x992840c32ba087350a941aca79588f12250a9c509ace626486a9e772f15b2a72bb192b1531ba78a12646315f569524ca3c27b1b4ad4e4bc53d4cd6a5398528fa2a49d112c1264d26aa9c5089d3554e5d9dc8495a4a2944fa6497aa642609391cc95a361619ecbe76a7216832062766a54c95230528e236284a96aa0c8e83692daaa79d8d5524a4c96160a535676831aa48636304912855725a1814e8548a42a926425f1b318d59fa84908f94863612290c958e28430c85aaa5ada1c15a549ee7622c4bcea8299e7b119484d226a90904cf3dced3a1f290d0c506432509aa84913d9f3615593b23a9a850c7677431224f4cf50cbe1a21a5466a4d5f28514225e851f48714e91a8850d1d3b264ad90aa6361031135d30a949d06122d4a5753a4b553211034eb0408273448734187f2a50e15f43cd51926b4142a85ab13)
(k 9 13 0x1326a9ec415326ac2c136b63064249492b060a2ac18d0b1b1538d95685a3cd54aa7c4855628448aad5a22690a9490a64978a59087b89a8491a569d92159d1f15713a3a55aacf1aa2ac7f2ec479214c9392ec41a4a4dd1d83054f8142aba183da744caae42ad0a115e39a6642242990f6a1a8626d5679dc42c55a1725478912d448aec12ac94884d2550250a149a92f44df22b7390c2bb90a66360858d9764954f85a3cab6081ed2f8d95612a615da7c40cc240829d0d3b9084fe26a1a77214c88522c42ced42cf6aa1c3e50e21d3e55829f538da7c64922ab4792127695cbc5593f1b4c89d46c2163687105a997621e369f13a42aad82242990bb485329f11625a3627abb12e768707350982ab10e9088b10b2b1133990b3b4084be268550b3daaa70d626c912548f648d529448848c954b051aa958588da768f21649485ce442e727ca1636a530413b9ea435b4954a2433b42d2ad54389514e43a4490ab4d5085225360ce3dc152243b05560a5a18f7410913dcbc448691ed2b2112f4849da1d4a4853a276a09849d8f6814ab559ec7))
(k 9 14 0x60a369f182ab0ae1853d3f90523a87a485720a439219d9fe4a0919dcf54e292a88a194d5454583052526ad0626284bbd041ecbe25cbc52977425224bd82276830504e8514887f1754329414f63551d05091248d7e974155c4e3eb715a609aa18341356be4156e494954144ab24294956a9928708f2967643848975054ec8792ade5ec7105488c72893b2ad4a144c9284554ce3249549513438913254f2f4c894c4c2ae832113b3991f2f15f5068615743899dca084ad06420c94a9ee5ec75691d48413a7b94c4c8ea1a8292589cfc828ab89c7c2655a10ec7528a1c842927b569453a29c2e90f2509d3dc4d220be246267b08586a1d432f5b816e9d89889a949530d048f94189a044c93a2ed4b48c5da64ca08740a949d256832124a1dc672de262269099d4a25e9092b5725eb72f92144c45c750ea16ab3c0eaa344d924e532a3892a3cd54b8285aa4ea1a5f0a14190d2f9d4991392a6373b0ab4349ac6d254887313a4250a5f60c144e95684c4c868511d489a1daa25a9d2928ac34288ea2850ed5bf91321c21eb71b05d9d8ea43b54c24d4f918250c349d0ea64b55472f5b82047541657490324913dcec752fa0a24417e72a5354c143d6c56837c6d924c5194adaa951464e952568752b52b6a8870569be764e50e57d6c9d86f25cad4a2540f64d23e7657a8d932f12a96892a8c959d8ad4e42729120546c912ad557c7d8f0b)))
(br 83
(br 121
(k 9 12 0x1274bc1872f67cac16a14b3760a2d9f211219ba3656c90cec52873569832b46c98aba95c565e4846089598a6b1b4ec28c67c855a485832b93b1c486564842b721529216786b48582c79781ad82c714a6398231d9f2b938c112224eb5a092760cac4b94a27445ad59e29583218fc14508bb9199e2851f608459f48f27a8a93d608c133e6e4dd2fad9ad8e49cbb33c2ed2a1cd8e22a52b1cc113e6aaecfa2a40ba734faed435b01869555d062a22d9e22a8b60c7e430f20a27c3067a82d3c30c9f8da433729e304c327a739591b11b2b35cbd8e24282c9c509824853ac314260a8e8b0c7958c7939ad9e31c27a4aa846b55835aad774f14a0c33e8c327d42c190cde1e234a1504a0c144e50217ca5508a11b4812568229445b3e42b515622c9b97a0ac913e8e91b9788b26c9d2ae0a27cab2a6a590b044a854d144292a50ca49ca8a6b958a93044e98c5093a6092a7306d256621e498ad25d5086d608ee361314e9c4358f2c14d8a50dac141452c844494a4b8a1324da9555b0e3f03)
(br 123
(k 8 13 0x10d4bd264f90d55ab44ae122ae264ec9f112508989b522ab86b542a59227d5ab513b43daa2a72b4f88ea9486a1ed555b1c2a63a64850a3f0d2770f1234fd53136ab0c978236572f2d956324911212433ba98c9a084861b3b979aa891224251f90a951612943498a7453522d536899415124a4d552cad3e1230d12186891949216acac869ac2770fa9921869aa8954adc224a16aa3a61820cc96acec9d884cbe5693151525398eaac8ea5ec34084751e9323f2311fa089da3d1f8eaaca0a3aa9adcc310d9590d48835c3592325032f8192b23a4ae1a4e61f3b2564ee1e8faac32486c765e3263e87b0d8e21e50a42ab25e47d57032a69190f13197c369a285324250f21e50c8d564352324f5382cad3ec1)
(br 135
(br 96
(k 9 13 0x46c9791f036b0ca0a7327a9a3e0b2b25e4d497a3a5860a6d4788ec4c33e6b2f2824be6b054e91d52482a27351138e941929b55644d2f2829cc15030312b4ecce47a36292c318d3b061cacd6cf9788da5e47a748f92f33c8e8582b1c5599e4f8b730ccf48cd64ed23438c3356262772713e27e3624c9f30e57398282050b3d042b0d3b9584f99e9b1173b21eb73912721eb621c67a06274997c349d92d4e5371de3624e96ced23061a3c4299e61d5c42adcd72b9e93b09b22cfa508d64eccf24e8786d6ca69360ca9b4ca762153b26d9f2b97893a4697cf438c74a0c5450cd45b87d4c825cbd0e1372f6791c5a8fac989be42046552847c14d54e91f24d6a18f413e86796d20b65a98939dcac102cf959ac24e1a6393e9b0f23688133a4a9c8876aaae4e1e465284ad272b50ee408b721d16639f62a5ad474ec558a15292f47ca12a68f4ed644365e1b51e9315623d1f2854a67047a4c3cb0cb79d89b438674c9f60610e4586d1e542a5354618869b48b5b9f57721)
(k 9 14 0x13f27e5593f0d3e43e5564faec4f956c71524a90221c9550b0c5d8a5284bb618a5558b50b54993ea913ebb09f649864858e8908563a944bc5aced262d4bb4392110aa16184ace556f98da3c24250a7c4f91325b217cc6d76990c94984cc853e4349144c8a91b44915295764558f215588fa552125e4be430d0ce2569d99e4226c469ae5ec767ab486a7e27c4aaae4621c5089e9946d48aadf21218d8cf486569f1214e88550be49c91b47d2b39867a850a952424a93f3e50e48d4d9590d47c215f2a148676a9618485871b12161cec4aa42ab2428fa5e255211872f95b3d8e25461c4c4aa9523089905222a2b0cf4e2f914a06d4ca3df291c8576d511e8f89d7c8678db0312fb09128aaa44bec244a2a2748b67c3446d0e5865e2a245cbe26f9388f940c8dc347cab60da7ca3e562b68786cbc2a65647e0686c1422552868d51aa8f23a7d435f313488a940c818cf869f33d1039d8f90d62a50f0dad8f921242976572f21a0db3f455521ac9ac6c1dc2e98e6ad57cc4d42274992a44fcf94e9aa7d1761aab09b55222ca98a913099a9cadf28f0a98a8ad2759e4e53b256adcbd130d09d264ee414994f9160db3f455531f14a1b4a99f9255862a678b0a6b1b0fe39952d57ca8642b7))
(k 9 13 0x31a0a54d1e4855a9f15aab0ab56b241372f264494b64d93d54d17054f8ad324324672b8c936d043ca821b64a9cc7498a424960a9f55b044a542284ab4783caac42c158264b0c559864153e4c54a082a9636c34784dcbc47e9647e42ab56837a3eab30c9095347e0a9f0c38d93630e56244c930cd64acc39d84da7c9382cbd82c7086aed13283059f8bb257054f831d1d29504459571311b4494a46d8261c163e18c469533b30c3e87d48926256649b4a920a9f39817522649b4771b26e9d882a36565b16a6482e9ce528284f48d2ecae76438911928d89a2e5eb71324bc39956c9282a5a4216c6b97b1d5a4ec123059596c8986d8faac20b1f4892f47d928b5b897c34c725e63897c341f65ec79596c43656435538fa2c25e5063e81a989fdac67324ad2572f868b5c9c30e572f639ac8992113f0506d82cad13938a0a725108f1e53f5924282a26678faad82cf))))
(br 77
(br 99
(k 9 14 0x4948faac2ac9f30e3e21d1ea925e8f91f9092f0f69525e875482463686a43370f2325414ac7d56d526e17cafc94798f93751c495571f2428e8c321e6e4764b2f20a9f52b048f847e4a1e4eb2f4f8988914aa431f55ab4449f23e55211941672815284153e1c52543aa454a4aa547864d341c69a9f242ab0f60c341a19251c6b226a3592a612a2712465e4bd2b0831ec35a34c3431e642cf56827e7a869e505032ce64282a744f92167956ad12b50cbe12f679ac790ca2ca1e6e105a09652192867a5e6b27616465a1a1c929e692a560c3c08148606d552823b1f61a8c90a1ad554852897c0e629f14aab12f9584ee5f370e2aaa332b8692b2c2a8a434387b3d5a25f211571f0a581a3f091864f93713f2b6791f55c342959e4f8ab27e3f051492575142895aac90a96730f60bdc4a88725552528a922a8ca3aa51151349554b25462bc96a1a8ea32a96a919454cf04a9ef1967a4433e3a8c8958ad04294cf519197b91b434f2455194acc55a1928ea8c4759e4f956ad23628e2a292794bca38ea9582272a511d5481d672a96494aa31524c52152b543c9ee1aa79909311ee9108d1e6b7212f867a8c98bdc67c85064a41ee7ba6c64cf4541ee7b27ee2aecc45599f213893111590a628d3243d94b1912233cc3414aab41e6629084ea8c484f2ad15a98a7290a94be2b467a0a55d547938b063eff)
(br 123
(k 8 11 0x1394344e61a7faa41531390828942a9868b4871aa9424faa44fa9606d512321aff4987f9ed234f854a2d0d4ac56c0c4ae624c5324c51e9f97ad443d2b4755630c475feafaaca1a2635656cf3b87b23a93113a3aac8ea1c21cb223d56810ff06ac4e8e8f559de064dcad0a17fa0a9190f41687211562731d9b8b5a1c3461a464c9255584ca84565566ac963e24b2f3fe870306ac250d6788f2466721286b55562d50d82cad3ec1)
(k 9 16 0x1772147c13ebb15a52b0642306562ec90b060acf156798992acf33b88292aab2b4528a12951e26ea9295e6c307147886cbc55c855a43421d42f90871c673218d9371418fa6f2179ad44148723c998d9e6bb1e64ca4e26e8f43490a64f308699d0a90aacf2256ab4345591e86ad446cb2a5828f9484a4a4a38a3cab0479c56b0d08f435760e28f5a94b3743b053e0bb90bcc9093e4352aad13a20a90aad3e143938eeab7c87710abb0f244ceead86b059f0f10a4a89544df2798d53e55e1461d48b1de26a11433c9154cd2b3112f255134bc0d5a14252a3c9c992a31378186725c4bc0d4a1218fa5d52f31374f92e7c879c86061218fa5d52d5619311331f09ba271547aa44c95a47de68b12356a364542854b3779a7c648932ac3c92a9f56c34564f24a895a1890a64f39b88aa627109f3ccdd1347890cdd131431b142f343c0c2150e4aa2625450cdc21d43134c88744d46f95a89924ccf2a495091868a92469913e43a94cf90b5481852a1c29606972ce45b3c9894a9f90bcc23c4ca1df23e50310e67c85ab135d84c90e16452aed9f3705db550f132ce3254625ccf0a389a1d161271431d1c50e82d0c23aab9090f3250f372669ac4cef0d23e9ba764c852986498bb4c957379091f82867176571de2622c529573725f134b8a51c4192b53c94a5dcdc90a3a97c4d0f031271c50e23a979e42accf21272528a533992879b8ab51ccf25c9b91b19315486ce11cb5818a345a1c26f1d266c9559de26f91e6132295e737049cce3bcdde67990850d645a9c443486a42a15a92152cdd0e46d2707986ad4a516a4854b1f82a7d82ff)))
(br 86
(br 137
(k 8 11 0x1925d83baad824fd032423248eaae06c14bbfc609924b8c155bdc6492a09f9ed42c954abc3557635494a6b435582357643d3755d0e1a2ad1f23c578389dd562826721a775dd0c4792f2f0ce3bb552acf112504a1287218a93f0f611a4c9cd5743142284bad567890a24389431508aca521a1b3e1a3fcd51dc23f4128a3c145230d23e7f88d276519f88fd0e2a232612354b214588d9ab1926a9d9ff212d297a5c5c53b8c84b84f509d46321a51a89470898dbfd3b90cfc4c9295094390c5552b7)
(br 143
(k 9 13 0xab15650e0621e81aad2acf15620cf643d9e1cc1a6429d1ee79cac7f9e71b2acbe9f06aa5e06206a92bc7fa7e5e42c38bfd4633c4b99e714a8ff08b4ec3dc0dfe9712395a7cab7bb244799e55881a42ff458a320623c7733d27879417fc8495956f74fb042a4d6133030898d9293da7c41a2c115a5bfd52294f3296ff459ae421c4296a6832b695a7c4589da0cf654cd6a97badc9d9565059e46c8dd7cafadd3b14aab0f655a569db3e4208dd4d0697a7c90adc2827b4ae421ec83a5b3c9892a1e48d0bf4190aae062a69f2be20ea649490a62839dadc489aa468ee0e66ba9a76ab7b860a434b46c45956710f73d846d1b2155d6c55a5446e424652919e46c84e225e3da5c8b242b72822463a46aaeb61eccf2ad2a6b1162826ac84f6234cf242b71213a9215b9ee960a3255213db3cb7242d59d8894544acc498c8636837f892d053108d35cbc156914c4a0b04be9285f27cab38a8cb0a8227cab98a5616c7)
(k 9 14 0x31c6399e31e62262ff2369f33e1a95060c6d3e282b0c54a54ed6e12abb4ed9e2769485f5dade0616e67c3de616ebb12e6788b1ad6ed506b5bbcdff212166399e3fd0b4fbdc13ef3638c70a3b1e43036785b90d354c767c861e24cc70c185a7c879524f93b63adc2f92a16f3b63b3dee10953d3f798a385b1c2552181b3c6399e23660a7cb7246ab33e430f0c93052605f98942c90eac14f8c7305562d64352655d3d9ef73bcac04ac9d9f2112a19e7b6387b22d6f2f818b72763db1c5b98e5d822d06b731e2a1569f60c841227b63a561e24f0d1172f236938c248a55fe2529aa424a5526397c87c9448a544f96e7fa2c87cedee152f32072f09dcbe1624f0b13fa0922952128acbd2179b1c4bc93c858e16c6b13e638c7a0c840d2792d642184c7a0a5606cf149638177538a94ab72ae4231c48a952b0f18267a1684a1a24c50a7c4369ab72ac2561acf8c94d2944fb061ef7958ff206b716a42dfe4556e6099e9f22aa92764ee0646de60a531abe16c721e24f31455fe2941e4989ce169f6399e950b727ca563849e56c76789dcbd1513b5bb1e062942653b5b95715156c1878608611456e8b1e660aac4c9521aa34b3d2abb7fc844992b2630b29a1353c9d616c14f95618f092722fa4e9d9570d67bde6e8f)))
(br 137
(k 9 17 0xf92d410b477ca06c31f2bb8d9032a5aa2ec558c923a6a9dd0f0d0752ac61aed1e4bc0c5d8bb309462acee2952e22c274eeab23aa343be582ff0d561855c0d82f705db0e7e2ae1768eff7ca4a0ee1d5f2c951846d76f94c93f43487a4ef913f549212429ac3df2c36aabc08f5dc0c49d76f9928ab15630c7b15d273dd1e2acef0307b47927558c62ad253bbe5823e443d2b4a9f20673baae06c36ab3c67a6a7fa16456524ad1b2ec8d81d6b2a0a532f33e565d9fc468feab1153f9ee678638d91d294915584bd3f23747aca86752c30f27e67a86913d85f30d768f03ac35298e91a3fc8f3da4a47c2ebfe368327e1ec39aae3e1ecab3561e0ab33c7c559fdfe0ff9aa527b2aca0a3b2509aa7485244f655b559e778183faac3d9568597619ec919ebbac8ab2ee868f25223d9e831294bd21252474bb9ac6dfe4bc67cfc978fb2b879ac87a365065e11e1ad0b0f32446d0a83ac91b338cf0fe2ba0c52c97a15fe6b3e841b3c90bfca085d27e9d106859ac3daa631762832585929354929ab3f6783d9574323a2166b1b2425ad5f51c429166ad58781ee07294844750f9ac6dfe777c90d40c3fc9597daa496422744ac9d929d52f5b1039492949643152369791d28e9da3b1b2a32f3891b11d8d86b97d450a2367fa8e85a5e7528e97a168711e2fceec29281d6427b6acfc479258583dca65e10b1d26abb7f890d84851aa15c6b5850b3587be552b7)
(br 143
(k 8 12 0xcf3dc5189f33d2a5f0a312ed586abc3cd9e12f11e95a6890bfe522bd331b05f2e92b4a88dcdd2790bcd3eb5121799aa15d9e106d55792111b8691b90a073747827dff1b1217fa06d505d2a4adc855ef33b8a321681b5485a06f34b8d57bb0c7fa1a25c1dd56cf8190f4bc1d51e1cd6a1e54b2107323d56f74fb0451890a534b7fa1618629a67a465e8f0e6619dc41bde0640c3ce568dc841075395bdd3e2760bf3f949ecab07d41890bfd0b2fa8c9faa69aa5e4be9a4acff9488aa7ef3909ad52b7)
(k 9 16 0x1265da424948ecee5e13e8e9e6b52dc484bebb67c0c928ee548c34a830cae8b08761c6c9ea424d521928c34aaac909219287349d2abb4f90d3e46190f2109f90a0c548d546e43255bc3c304b781a1a4551b2eb1d7c821d6f031820f6871ad6f0d182618875bbe4e22074749cb7418f909f8d90379ad48db0d2aff092a7d8240c819c5254ed6ef723611b2bccf8794b485fe7bb0daa3e50d4f5210bb90b3c4fbdd822d4c13fc24eb590b3de62161fe2b2d585cfd5227f0b7c8a5a16ff81a1c27f1b2ee1e152f37f8874a4a52ee07215b92104fcbd6f0b236859762ee4246cab42d0f0307ca2aab61897c2c485f31b5a92114a428ea558f985a1d8230d150eac15d88a9f2ab42d5e216f92a486a067ccf486a062bc877ccbc2bd568d8c12c3155dc856f0f206354f39e8f34a90f10b7cc5485c0e5e2765db04d516a558cf1cc4592a4f97d76f390bfc40c49e169f60bdd1f3704ccbe1623c618859cc36b0cbb2f8189f0c3929e66a890a5f0d21a90b55824856f03678455764dd862ecc38da3c5a9769908361b544852f9b921938eec1077609aacf0da7c8619c4399dc8390897a423893d41be497aa4d6b78784359e558ab4fb04548e62a4be2a64a40d0d1ab2541addef2b)))))))
(br 103
(br 121
(br 89
(k 8 12 0x13f28e28f4b3d936af023d6b21a3aec2bcc764945524c796c1c297135a92b0bb9ac4d9228646485130a3a598f2f8cc242dc83a04a151883d2c9b5791341d766393f4ad2329663cbe1218f2b02567f9fc948550cbd1f90c1410f1d4856a51cc78285460f291154ab1d924fd1f18ec95bc0c0f6af22e3241cfe26485335074d94b1353d98c3ba0e7f142b726d3a2265dcd49b11648add72081a589d296431900c335579174b8c81ee8f1324b073fa85aa24427696255931913a48add8f0f)
(k 9 16 0x5384b5338ca5ca350b0c829155091524f050d58f91e50c652eb9096c9e8222a99a4f1950ad40cd50aee6e136af136c109b99a4eb90a19baee0a29c47d9a53a6e4148d2845698279335729b26ebb879271374fd164b94628ccd93c2424ea15a9824cc9749d730595a7c106c39586195f0543e3e232b52ee6e4dc142bb9bbfc6096e57850cdd77051762758247d435bc3d36296b5304af08ad4e3f0f53893cac5098224ea15a847a85773727e9ba4e6098657976142bb3053653c142bd3723ed5508c14dd36136305171f56d4f0f4f84ba1e9b0ee4b95e296972bc274d58f9430f53b0c7f887a866e49c879ae3e465054786715e872563dc9c359193da5e262965786b87c64358f695c9d4eb521e23d050993cc3e6e1dc4fcd63b91e8d0d647a5cb527e9b8a523c9b9dea6a189aed2b211821024a50928721419214a52b275a89392aa0a4647c1d7620c0ceff41976775b850e42b50ff87992770a18e329287215a99295569051099389f25e461dc4e8e246a5d272de0b2b0a0c150615938a5cd627c414e246a5cf625d432dd171f08146a96177279184f942710f2287418aa3445ade1f075c90f23e8791f43d4223f0543d8222c6b43c4588b4ec15722b593350f6305093245c8831b5830595c9c414c923f0f45add4f032863588ea34468f28ed0e0e0839588f83c9e0a286831ac24f2b82a3e320a395a3c909fe8312b8489528e0ec914b484d64bc2ee829583c3d5a3250507135c3c82896a6a909ae1e8d19226e12149b06970f414d60a49f531a5c1cf6212c91830595c9c1ae964867608e4bc24ff0f61ccd70fad835c844b94690c2438a4e276430595c654ec7))
(br 129
(br 91
(k 9 13 0x1dc3bad4c911387aec2874195a3e7b8a1a4428873389de26ab0ee459061068b8283b8f74151f2b12266c7c282674891e1fcc13bc4d56b910f192a32ae26174874181ff4b8997c8f060a3e26bb089498fe3dca0c151eab08691ebb0ceab8983e9ec17d574182895aad4341dee83368276960dac12744899e1f131fe1aac1125a5a7626424fe43ccf2b1430672f94d7fcae0a2149d296849fc436866789aac829210ab33ca5070bb2589aeceea10cd64a0a1b696284215830d8794633455ce6414cd338670ceff958a1899dc12260c1448b36561430f899b556296b510647d230510521e3e484c186c3c6692221a714692b3eb2516a70508894eb56263363e23a95c4dee14b41484911131aaa59085464b1348aac1fd721fe1a44c856a9210932595619c4f3dc4d3aa187852c84b90f64ad391351b697252a247e834355a44908b92764a28620d259fddd479491347d0f3dd4d21f25a094b0b9a0a422448594cae5ea1828ab25e990f742a1a55a844952f898398ae6d94883638f724acd24b1355a4592b3)
(br 70
(k 8 12 0x14ea314619d210cea33de568f8245732b19287c4c6498ea3978b5192f706b20c41b1d92a30872e4c787aec90a2e3385514154696909e4ee11f3cd2c0f25fa0c858eaba1ab48fa2604ad063eab24243e26bb568849ee4264f1347c0ceab8fc8d0f5cb5443d4228d6a0f798ad4a5a826493163a8d5a48c91a965b24687b0c2263ca4e1e7b21a43e868b5c8d531c4750d87a46b919a20c95918c38691e22d235ca857707)
(br 147
(k 8 14 0x2161a4bd8f0f414d620a64954f6a720e0aaa760ad4878909ee9f282955a90d64ab456913154b511387831e829ca0e0a7b21e4e60b2b609aa48c506562d47909da8a84f70f83ae427c86a54c7649050c756b2582084a04c164a9c5052a3e53ead5aa8c31d5a5c8a1056a55074389856955094151e2e44a8f284ad4c911323cb91a84352a5723cb941a860ebb0a0c855a4a8c1282d55c94117c5c8b9608a097d5b43172284ad608a8a82a12fc96260c15ca3f390a099d421f2a0a862628c5c99e3f250638c7a0c855a283134845cc158343418b5050a8d4331a26c123e35612b924a16ab960c151e105324ce2e4c92a93b252823e50da68d647d230ab4190a264d53d23ea8d352510636d0453d273982b054eab)
(k 9 13 0xd52ec17e5622e7baae26c112b2ae0a28e4bcac55c4d82284ab6aae4829462ac89a843fcc395c1582a723e53a1e305434855664860aacc989ab4619aa5d88f1ee5f0eec3105485571f157136089d142107054eb04d55c897a3e2ec9789c3c2ae26c9568ab12160a8415644d3aa160c3c10e8b2ac9f30c4f8833d9869d60c14226ab56b254e1169d0bb89a423cab45da84305730515f43d7620e7b9cc20d8e0d6c7af88710ec7a5a8d5ac9056d2d461730f5dad44c4f91164797d8219267106c70b54e8f244ce677568338c13bc3d055caae8671117559252e44b9ee192f72ec909eeab3b8c963ab6562ec82850686ab6aae40f3435d83bd0d564a5215056aad898d521a544f2b9125a89514590d48d76a112a8690d31d5ac908343cafa1f2b1734b4990f458a12e576b5838ad242d5414434ad276d587a844090a52d0f3d88352d462750f52d5ab51294a89520443a8546184a156b2422e914855a285216aaac82840b242f90ea151848aac55a8450b255a2ac21e1ea78ab89a85ab35125898912ac86a84435430705f21d3b50b561e142a3828a125450a8cad64d45667f))))
(br 131
(k 9 14 0x28c16b2d4ac5c93a3a84840c259224eaf2664964ec90af408c14ea3b0f4dbe4526963551625a4952da8d2e262e421a8587d44638b987cec7b83d90a9d2e61f1395887a04546565c84e902a307b4e9730f3dcf989a8412a89a150d8790d24a94d45094b54644d5e21e96a558ec94d8c70b950992f70d52e49da0922274d52e5430f0c97b850a74d587c4d6eb316a31d3a3dc45c3d422842e5170f28c7b8b92861f0d10f95972c746895a842850a389830528c86bdc41a56c7040a743cae58e18e9d21a1e58eb93889d18ea52850a3e43cb1d830f4db0c31d0d8786124486b060a33438ca4951fef91234ac34418954988d5187110d46a8e66c76482561a23a7963c3c297314352ab55690f2d48d09b50e82a891e9545c23479a1a0ac70c187a0b0d5c8952446aa9405d4acb4c2b5122c912a4ca6d6617c49e6e8f10f49e0a50d2366ae44d972b325a4a68643ea224a42d064e9522a3fc46c4c9bc241b4a5a551b33a896f171335666e2575987a462a3332532782c344b4a0a972743e5643ca5906518af4ac9e6649d0f89be542bb)
(k 9 14 0x6728d432352aad1218eb046a96e478952670d4d84dbe443d36b70954855a243194db54232c713f8ca555a11951d4451cb482b05373995aec1572b6394e242712e495a9c95897414a399882cad8e5d863cac63d0e1e9b608a121b230bb4a8539432b90c642865619a4a9192358e214c7334cf2b53c3daac304d9573303baac9b6096f0f86855a8c4753526d5a5bc3df214b509214dabc285024aa8c4b632bb16b539770f6ac4c2b519958c148460cad3650c2430fa1b544250d6a850e1ec7435829b6184d8ab43dab0d1362e4c39280f72187b0c24ea194a8290aadaa9589827284c649b5189b56c8c5186492550a8c6490d87ab4fe14f17ca532672a329e43464b1cbead8c882c944c89d4355a5ca4aa14d84969694a1a5f0feb9122434bec924a43672414c722ca317263a449623250c3448943052fa0c2830f489211370f436722825060a910da3f890c150aa192aad6f2b23243c94d2d424a59226c14329a5935879ed5a07b2de962e6571907b3f935485362529ad2d6ea108ca455a122cd478489cc2836348b344e9355086d45d3548d2d6eab92c4d66f7))))
(br 99
(br 121
(br 89
(k 9 13 0xb727e0c33bcbc4a8bf3fadc2c335aa2a562244cd2c56e12b0b61c1c42484cbd2f19232ab16e256361624acc51b0de2c6aa256bf2b85853c6c22a4ba56330909125d4926a4a0de47a8d2b0b9785d22484d3e2e16f2d15e2c5520cd2c676835bc545796e5844be5b5154c940de959f98225c956195e276a5c9425a565b0b83b2430d6d9096530d521fc6192158adc4e492d45212c972a98da162e44ac43d6d532115285a04c1172465622c4c161a5c8d952859098cb265e16248adca8aa50b83c14225820c3a5d0d3a56891225922b4b92943252240a5464cbc318ab5694b2102774b4ea0c4beb62b4859da5cc62444192e5da54979219da148eb18c949293350a8a466a30e832512a24c96a5497a48b11564be04a592d6c1dd0e61857a449564d0e1609d5cd042152e4eb044950b8290b24b4166a442150620e5a5264ab11562c497274a5adc856e10e03e9ee5a1359339669251733982a044b94f558539772d46d256492f24b05a88af15664a552f8ca44a4a5e2a34322a1eea33f9283e9438c87da4dec248811f64a6ad3e5ab12928c89cc152d2762be7319ad861a24aba1c85530f)
(br 83
(k 9 14 0x12b22e97cd495c9c3e88d98a3aff14a58858cad1746835b0423e56b19395307236263358182366f318b9370a53067a4de4309939312a31b0a59691b2b090b04d698c9dfeab095a3c2b49758cc62e254b14864e13b1ccc39587b1aeb6979788aac426b1bad8a54569e11a7114a8124e8aac6aa242939212ae72a523655c56ce6b22a4550625a90cad2e7d04e95b4b3c94646c46d2d2a59452d74a5d6e4249d1b2968da0c952972158cc5ff1907d24f31968a89832b4a4369274acc6362555b08d518975891b4b52b318c81231b8c9ad318a81b65f310fa98c5d158184a962256974551b170ad9a915468970da8f8ccbc9788d2b54611e3ea056223c1eece4acbf314ac9e122c42ee120e2bb9694b4ad2f4c62a8d06b9682c6a27d92a2aa90d54692a12d58cac979ecbb4792b1627b2ecfb2783b242a2a92c6369392b061c865e0fb217fd6d2e0afa06722153990a344dd3b4ae42242850ab40a43398dc640fa7b409624e6432752842cd52109327c4f849c85ff2b0bf4f35c9d822a4546a72783c142b4c13c89da5e939527b22cada356223497a77191528a89360d3c5053d4e549469394b553070794d58224e79588634089aab483a74e220c975482b7393d9aa812c48a9c51b5523a296428a842b066a2149753c9ca5eff14ac38c91525d522954d45424e9615556c193d9cd625b071215d93952c38aee0e2ee2b5f1628a92f25427d5a52c841cc853dac6b7191820e2a4c1c2434b49b04d60821cc8558c1cf6324a55dc9c2352a25ca8c1e0a908469ed62a93e8b127693858c64589c458aa69f4d13b58c549793b5484b1ecbb93c1d1f0f)
(k 9 14 0x1fe8b1096a9fe9727e7f8ff45893c249fc2cff51b243564e4269e4748da43197faac49d217f84fd462c52b0904ac6e62ff648b14848da42ff8c86092eb11126092f21131a593190c0c2835b9091d1f52e4d44fc85830f9ba0c456569b8484955296e58cad2e12ab12568ac850612f2f2668dcde162546122ab122a5555f9f915a1a6f0b64941484a512a25562909ec2c59241c544b9065dcde1e8f15192823563498e89f1494b906b12dc23a93ac52fa492a8da089524a8aac44c4731f52e2548aac51e7b25228285953154a5253591e45d2722a8bc2e62a364c1c8a8ff4b858bfc7fd0d0625d1b1174ad2f0925e418b195c551e27c56e82893048ed545da16235125288b42cbb4b858c5413e58954713da7e7927e20541292b18aa36868f152468bb058d051b150a4ac51a3cc768623a8aa4c3c91a499ec8b0f21631d46aed1f0787849d3ac112e294c1498973050629e8324e85cfc4688d58a5ca509f93a165bb04d72b1864692546562528235533f25ca595a3c1ec4ea529c982939390b43c2467223424caa952163da76832747c1e0ab9)))
(br 129
(br 100
(k 9 13 0x1ee8323e9707b25d6238a544fa1697931305fe1c498a829522e831068728242e621c50b6097e3e45c8ba7e0ea320e518ff47c8f89533522d55584a99b071aa254cd8399c9c9393e5223e44fc1ec31b1377c8a1bfd464951b475aa27c94cbe0f515486690f47d0e7123e82883d4497a3f1b66a456e3fc43cbc41e5e1ed4661156519511317fc6c3fe6279a587b3e421e7b83d441ee0f31979c55a25e8fa8c7d10f47c8741556851562767927e5e5188fa6f2f43ab5829b11a549624bc49ced171254a55246b0ce222420a712058623f2923f053da543fd2f948aacbcff9da2e8d518ff12f3d93e9b0f24492726d2aab568832243ca6c1372f939f582a709312b1b429aa568306be61c7c6195a60c3c1ec9321d82928a34acbd36214d525ea310a45d2f51a44428a3214d5a4ac48389a8bb92d3e2e15f4164a770dea3978569ab1d4961f51548c14bc878de25ed528c4db06924d081215364b8c14897c4ba3e5dc946a91f1bd46958588f9ee26e5e47d4612f4bdad0ac111f1350ab11398781f52e55c7cbe4ecb1c7d06139b1c7d2992a456eb3)
(br 130
(k 8 10 0x15227c3ea0d62a714613ab95ba5c8f82cc847fa3ea30c2b74d94e12f4d47a9420d522ad022ad221528358858a0c409220b2a942d63254783792b85ac5461d47d2e4216561ee8541ac44955647d06915bacc8f89d2951e2364ea7cb74188f15623d869d0850de6d20d2620c208e29155c9d4e1732b47c37a3c25c8f429252e53ab7598b32dc2b32b87a3eab0872c96e559069d13e27c496829ca432b09fa0a431f2ca9536c1)
(k 9 15 0xb13048318241bfc305fe27c5694960bfe869b24e4ac95c9d82a72cc144916a8830b29cc95823044f522b759860c843e4c190a968318203ca6e96598ec955a0ce469473cab52a0a52ae794db054f1f10b30ca6be63e4f852c847c9c4335f2916a96e294339e442a7d822c4f921a9f14b1f24e49e3e24e4d9e53ec1538a1c84b10f99096220cdf5f0589fc8d338f949c17d068d8dd3c608a19e64258a7c46d4e0ce3e5ab5f42d1b10ba591754e4343358910f7aa8f9469c460a42989e536242a5d0d1b2dd071f56cdc2a49f8395a6a96e3e42b4b18ec1d1a50c59b54b7558b715aab23441d721c42891b21568631c4b7235629712f569aa911726d136539061214dab5f2354b71aa5baad660b18ea360e55a88a935454ac459936b709dc1d72618cd41c97a42ad4da34245666a846ac446c855aab3389b24aa511e555aa5bacc908e259855d055a2cdaaf91254746193741af85394958c7677074e8b105dd256205947cb4d0d5725a085293e55c952fa892f054e3eab7cd0e42ad2a223e420f98fa874148556d513e276b92c5262e492a6d87073c838a9cc307d1d4875bacc528ff1ecd625e8fa950e9b1264f90e5882c676b35b8874da0c388ee4850649d4e598a512b3d921a19ac24a5952a1d36ab11f50d5a10a4bcda55c9d4e0aba18c34ee0f1d15f61897d353e224a1a7d0e1ec4493f4355c942aea30d14a50d57214d9e5830f)))
(br 123
(k 9 14 0x4bc8308741bfc41ca514e41b067220e6f20d53051073fca79c90754b2451aa63b91947c891ff3126ac14189cb548510a216a29cb0449a94cd538891ff3129490844ce482a16b2215aa2bf3749b0536ab01ec6387aa6363051b498a99265486345d222450f0f1630527e948ad2c62e23c751514898223d631787842ac60b2b5b9192a49311e488912f848ca4754142c69b1741adc2bc4aa4c879784298c24c87a8aa62e53c5185f43c8348d6d6f1b648c115387887d350692adc21ca5a7a3e23285152294915bd3c5b88554a1c4963a9b87c6d56b320e608c159887c1c8fb543c8a52160a47d0f55b053620c41c1c47e0a16e428a92e4e30715652972c187a6c41c20e0f398290d1831f11f4367247d53076492f136c113946858c752d54c1e1ea79d88327287c1c4f8ff418c13fd562949cc1cc1828a515307055a767247c792b29baad0ac187a6c3061a27c838c860ce42a30d389829f8282c50b4d2724e61b072422166ac18785460e9892a60ce4cd038ca5394360ea964a9c16e42aa451c60d7d3a63878a910ab13060a16254c3c26e1ec1558a929c1fd0a9564ace36c314655846a94c128d1e08d9cc3428e56236728f1313a91d4c6bec98385cc1c95b045694960c3c528b72b66283a34568af6a83c99c9cc6d8229487adcd5126c195aad3615e9115aa5abe3043dab61f49056c3d1e182af4897c4fc8f23a541499cd6d2b25619ece2b4ef2587aad670b)
(k 9 15 0x354b18fa0e8343c988ee26258a0e3e09516283afcc54183b2447ca4a722974906fafa5662256830764c2c4856e2dcb18ca0ebb1062427ca0e3611b99871519dc908a5c6541a6850e331b98a0e56ab14614a60c149761858adc146321766b82c6d0620a8aa0c9708325d6e60b0e3e30c25a86cad1b61893c35770583ae42956e32428a43196a864a0b338382951556976a320d0f14a4e60e60c14204a923ef911298905a99f28322a47e0e2ee629551b244849f3e63e224a53052626a909217cc7e6618215a71305f2871f27915a95a1aae361e49514b56a1c8aa8c8381d6568fcb5469704392aad15a4d58279a1c3c5b82634ba19e55a056a1f4ba19e5822b52aab1339d8c111da4a8298ab4f22b4ab4a812d54c1d0260d24234ad319154b50d3a9c45da2a2ee0e47d2e9551b26162ac792550f12ac94144ad2e8287c9c48d2668aa369564a8c2892e828714e9055c8a32372964adc97a5628c7199886a8c1c48551aa44b4e29564838c6e0b07131958958f89546c95c863225454ccc4ac6d92d5079879924855647c4854b2b82b05869b1460f68311a64a8daa11ac9838d515266aa30720ac11826ac840f29b60c3d8641498a34c90cd46866a359283176319062c5073060a1f28d256a7aa5191f24acc44a915409397c871205531f64a8c2eebe484b10a244b35062567d87894a3494a541c63ea9648a9294b10a92a339839c4c182b0c2c55a2953114ac14984153a4c50ac161aae36a7))))
(br 97
(br 123
(br 89
(k 8 11 0x12327247d062acb50c286a853f1910614ea14fc14254fe4fb243096254542102589fc9f29e1a12a7f29c50cf450986430f10f8d90f3d8970a14292f0f27d36246a125c5a99250a7e1707049a15622e52152890c6c51e3685c65055492f47c274b992c4c4e9625cc2d2e1292e64a7512585a5c4963a237132969fc961e9d11b8289aa7b1b87a154210ab10fa4b92911320e6b1b42a8592b71424e892a7d562870f10b058d84e8875092f0f3262650c5ac4c4d626ab13a5596a6489d126a194341a160b1b3f8c924a64c4c428854854227c838288926a8564c6d6e06321d6a46d1f55c7448d562156a9f14928eafc4e1a226974e9495c9255251f14b3f92f1355c3d363244393e08331a866b1b1068287d64c341d52e27d6a8789ac960a9d14953d133f91b14992d9d3eab13e8e88312e9ca0a7f4e8a13aae616c1)
(br 83
(k 8 11 0x2ac828d555942c19a93112342a848799282942c12624154a5090560c86369f1aa83864c1c50a1e64b56263550727305129839136ab245ca9a838a89433523f216ac3e76354419c464c7c4a646a120a91c8636a920a41d0647d4d11f9fb548fb044a95154c1e1e41cc14d49516e21f6183894d85aa1c672a964854b2626414ab1431d0a93053982a0c409624e60e60c3c43d1920f0538885508ab2850560a7c8c8953067254b26370d0a93060a559238e88da845096e46c9b60c1426d3760aad3e46c9ca369523646d0d161508e32954c1cc10a93e92946add9303)
(k 9 14 0x8d91b21b0b4fb0490a167f91b86b54286a54f854c9454b2546286772869f6089f4349ac0c12f0394aa5aa4fc9aa7d035bc7c15325325464fc91abdaa4d464c0d82046cd52fc7483326b63567ea95bc4c3563a92892cee524a44fc8ed455223b515bcec878a99b93798c6c27f378ec2e1a26e6491b4f8f647537a8aa42365f64ade07071135b8545070f285aa2870f23e832a2a123b0b83897226b7142d509727d6a4eb045a92e4f93982845cec9cc6e1f07868285aaa92dc5063b1304fa866e21c9f142a991c1e06b9156508a15191f25ca16a882aa498a84d52dc2368faad0ac14f85494a60c143f850b563b131138e91b183239cbfc5b9830f16a0c305528a1a956e295236a842a84b5236ab415829f9083f8ee4faac8793eb5272a31137fa3e8793eb7097a5d42d50773793e4e4389429f828631393890a8b4cc13cb93890a9cc6e1f070511961e28452e3ab5414ee2144dd0ab54fb061a2dc91942d506f50c1c3fd525291a3060a3fd1f55ce46091b305075a939304d52bf0791c7448daa2d56e172b5414ab608a129450b54215565a86d214a550b066e24a94a46a1252b583a7e069b)))
(br 127
(br 83
(k 9 13 0xee54890b550630592334c114d64a8e5625c4b95f2111525e421429795aa5e74b12f8e99229ad5046aa592a3919192a4142a9968a918e32142a9828a946592a395cfc5294248483c8cf34f90707164b544de42f34a87d2546a9e72120e79a8552bb052cc6d58983248d54ce4f908550d34548f919b4d31b5410a5d9b4637c8852ed3ec19592179c3c4c5e61e431a85761cc7f43cc913521542bb9590f4144a99b1921e9191f8288910aa58cc8447d314e99a20a19e46852ed421e50560cd53e234c908338c15191632b1059f90591c84829931f105ada4648e4219c878cf4d25a82c1e5609f48d0abb10a4a96c2160a6699c64a56a39fa85522c5352a454c8c96aac968ab9c831cd62695c3c668cd1f5522a32d4c52ac97cc6c4e4bb828a8aa4a891b39649352721c442a853e10aa15dc14c98d84f95236c1433a3643e9aa111ac95b8c90ceab0db0508999d5627c449426d82cd4a68339766d82992b7608359772123e11b219baac98a3e4bd1f8ab2430656294c19b8609432b53e361836d4d63f0543de703)
(br 92
(k 8 12 0x1392ed0712d839e6285aa970a3354c2414a39c8ab13b056097647d2e28c99a1f4120e4b89738d443cc8cb54b74b976a10972ae5a16f0f26a5bce60ac195a7c41ce26a91f41d464ac839354fde66aa852e54443e56146752367ea15baa45898228c82b04508c15d9392ee0a8f105839aa415829799897055c4d0547936c108b25cc195ade1f0d1e6285aa26d056081e5054db04958306b29b2a63ef33552e57cf31830522a60aac3562695c3c476563063e26ac189a1e47e0a9711341583374782c51a8f2564a66ea1097284c19590f899418fc156f03)
(br 77
(k 9 15 0x1131773711360c3c519761165dcde1f0d1372acce326361399bb061ef90c1558c1829138785a9fc67354829055d890c144e4eeab33b066f0316a2d4e21e4950ef0542957052c8576878892960737798b541482c6c1c52a82aee0e40ca9192bb6a85abcc26ea12d5e60fe7755c843c8998af3741d0a26f2152c15829f099c7de66a8c135426e8faa4c64ccee2633347d1345bce420b12a30599c1c99b54a58b128e6689b061a26e89b04d5051ca667077c8d512b072a223f2d9c939609216ad2ca8894cdc94d052d16250c160e4151d20b21798a3485aa20b0d14a5596251be5833314d7cc3e560479422c663219b8792729d8fbcc8e8a190b5457d47388b1416b61e4b128e920f25f1052c939649c63e246a50ee40ac66e4851d4be26c181a5c52838cad134b82cc4c989c56a0e2b141858a5c58aec89c3e1a4ac82c6c5290560c3d3e1925d92b4bd2c5a8a32c5931b1434aebea6c3df20e2b5284508e21dd830520a2ed425a92f64c4c898978fa8c22cfa608b538ac606b7)
(k 9 13 0x1dc43d032ee6ef31e64dd52d50559dce29bb041e6953b94709faa5e66092d1e7216a9de261063b99a54b566eaf22695885c4d8242d034ac8fa1695a0daa44c44e420af2195c644ae3e4d53f2669fcad06a979a5c2555e254831e713459764348dbe48d91b5da072b23286a064d48ac2df313338a32162547cc4e375f0958da06ab3b8459771321e356332b1aa2565e306270b4b85d9c489c2c4fd1681890c0d76f310b4ba06d59ba3c4dd168d93e27c5dc351a0a6a5d2b2d1378ac3446e62162bb96be6164fc27e7182c6cbb1293e4a8cae6612b7b20b5125b0b9fa5c3d9aaaf54c1c42d4b57841cacaf43cbb042c15071b4f852d3f95a6e7720a96a6f0705dcac19e5641e7f1b82a0c24e360926aa0d5e4b87517c3aa5d4624c83a0d771354829a8387cacad91f2c5071b10f46cc62ed1b94c4df21c48daa29f926a59dc829824792f1f10b3391f370978f91b4991b5dc4e06b7))))
(k 9 15 0x1529088b09759c2c25cb390c167e060cae0a9f0a350aa464921334a982ace364ac82c844d439c8490aa60b1b53842d13968a98d94f3525a2da8dcfca782c8482935153058d93f46e16b35790532482992a913a60890c6c60aae6e284c18286d64cd446e4226e9b5a89fa852102fa84b99f89d2e5834182845ca44d94f1b64ade071f0a53066e5b93516e4bc841824bcd455a37214fcdd0613a972dc5792ea98985b89716ebb9f8b744d438ac845b85bc95219bc0d1e1159fa0c4dd1f9fa5c4dcb747c0c25e6a2073747903045d067e2752e41583358fa7d72204a15a4275828a88f93c60a2a8b4bc84559395c96e1b492a42979bc0c5094a47e2a2e45cc7c214bb90cdd829f4d8215524ad3442976c12268f854d4c9dc7e2b2115292852d45219b860db460cd63f03538548a966d1d0b156a49729f2163f81854254c6c42d4212a6154b555e8712517319a393517325858908a99ad1c4d9567f8989f9730b1aa5ccee3e97142284ca08b3e90ab1478b12844bc4d3a1524151675097449169d5cadc4e5354e9191aa5caa47f3d820ea69d354b91ee7613a4d582589fd56106a906d5490aa110ac127b218da9d670f16224b0fa883dc951522b295090b1054584b516975481aa5b91e8396a2c44d4996a5e173f16e274b91395c9aaa99d86b4dc3d6625b1f0de54a9c9f20a26f0b2a45ca6e9f508b95182269d2e566b726e6a8d5599730b0b159942a94bcfc8590b2a52e2d41730b4b93766a8450c153f33959510cda8aa4b708ed7d3647ca15b952b5152204d54d897ca537539295bb24978b7479334e52f5c80f29b53d4cd50799e87158a5eb98e88b08750aa499aa64cef69b92c3e0707)))
(br 121
(br 91
(k 9 15 0x8cc4cb1162c90b55d8c1455923061ea721eb91197f9158785056ac1414263375dbfc23d438a94313b1f60c3d362d4a523e87b054f211625d85cb347f851d063ec1558a5284b13342aca18e96226ca190b061e28cab29ca12944ad4393a1e43c50bfe4208955937418fb060a26cc14a4879cc5091260aac546628a8a726d82ff6484ddfe1830519a58b263e2743264ab14152187a6c5063e8791f82ae42831f8291f8790f1829ac7d92a7458a7284538a097d42c116a1567fa430f6088f91f87b04c9538ab5ca1c55976478c1418ff137878577fa3ec14d8285fe8fb054f0508f41ca0a0a5056b1f24233c3d36cd36c0c2c458c0c428e3215a8484d238ad54e0833a94b055c88d92b26dff21095c85fe1d5724d5218dc15422428d242b51824696aa70a58b81f607375892949453cd60a43c43d1f431825285d39931478a5305373790a857641cb520e44c3c4684ba460ab966a7c43e265a8b58391364890ad5070b121e6b2ee0ec95390f08f9cc157213f85c149f8e62ad5e4bc4c4291aa309fc4e2a4b49fca60ebb50aa444d2e8d91347d562071f8289123c83a269d1418faaca08b190a0f05668a31132c50b22e89a2d1f3f23e94c0c4390ba7866c2c42952b18fc6d9226a9099425e269d20a5550e909212a62964b9763b3589aac45a1615325525624148726b135592d4f4489632529c1a66b138db244b52158936246362829155890c4d3acd26aa5a0a89889cd53a2c492a729166ae61eb3)
(br 131
(k 7 10 0x5aae44fa846a972a88b92272d8586a9432520b2954858a6d0b2d496a52264956ab2692b310b478ff4a53e2344a9fc9f84823c9f84cdd6a2bc94c5423d2b09648a1c26465444696aa911e1ab0b4b96ab311352c8da889f54889a3e16a196c5c5387f0cd50a7e5228291a7c928872c63b0f5c85c93626d66976a8b10a992a7c94836c7436c9e82b5141928369e4d5152b18ec3d1f03)
(k 9 15 0x10526ca72a648cee9fc4c9f0b929e0a243231433f89aa44851a8c9722528493790a5a775083dc644bc4d37478b52852d0d52e6131923212b1b2e5423350b35592af598af1274de7a4de429f0e2488973266253d3750a549a8d58cacc4c535a784f86d2951a879bc0c9ba321427f11aaf9182952250a548cace12484a12a64e354649827d23c6aacc07b329fd4a5591aa196c4d4f1713725d425c92a2e4a154881972971829ba7d3640c1e4b55c9424ac5c8b95221d3e2a62627c17e6e89a84db3f16140d170589524ad4d5f21a18a3a7f2189c543c89b4581a63293ac49fa352a22e2697479230b92864660a7c48cc19a8a548cc11435b9e850a94c19bc5c45852cf505a892720b3560c0c2a4fa27d424788c942a523491a54a98984fc646aa346a9f42bd1aa12a6b721538b52844d50e4d62e6527c90a6aa704aad53e4c821e6a8ba459258a3c26aa145d3e5390e2c52eb907f42c90963194bb55670f232242a14f92a549192428189327c4f9c4a92367ea1368712348b16246a552e20b2743c4b8a554858565286624c52f5743d162853110a6a88550a943c942c14fc8422cc1918a14c4a508b589aa9710e4fb0643034d846858a2a8f508874dd23162974dc842851911e8d10e4ba6e42952465c94248c874d92121e9fc551ea9898a106ad9cb39c6469890f46d4260a7c4d8509b51a354a131850a96a62aca52344654a23b312851b3745846943235484694323142988a1528a160cdd3f21242234d614a609432d89890c8c9a95b9ec3d374f92d24491935466b62966f214c44b632938a546a852a2d4c928553170469b6a2143059a9522626d4d4a9a79052624c4a1528a9a4e6d27d83219bc0d4eff)))
(k 0 0 0x0))))))
(br 92
(br 131
(br 103
(br 93
(k 9 17 0x1136aa9418632952a220632388612047125552b510f54447525a591387aa49d887a6696d84a5c9627193d913334e2a10f61ed1633919495e691bc4247194a895136cd4691915a52c3cf214a793348c9197985999e4695788b1c8d2711999a3cb3828206329521e7907b1748f40923454e28d11a4666691c144551999925465e62347191bc692c711a4794a2468d56843d1ac324e23491a1e7161848d0f52b04d54d9e4305361645a91a8f1f4a193c142d4a1938d54db353e25b434141fc9b879e4f111e78a3447a8698ad424c879ecfe0da5d1068791f6146a852a4ec5ac4c102cd509c450a6d66414788ee47a34389e224d050f695a189524f052c2a8c4d1e11f1325566b504a55fb0c5491c96262472d45491c952a53419e925d4960aa154cac788a9182af2669f4687f5091b50c3995f33127133b8a113eb5116d55987f2cc2352a66a0b1b14224c734698f331421532d4256b1347850ccc46c8f4316a4687b50c4c1fd2a2a478a556a0cd92d4482a4aa91e292c647150ace9652d09262954146a90946c4c4f9aab3919432971914a508529ab193f567131fa2bca146c146a8a13c51a52c9da27338c878a34d57ea5507172264191a4264e21c8aa55522a44a90ea514a4acc493a122556698ad42e9824f4cd388a992a86462548d28443a2c21cfe468a127ce27908d5288d4f942c1878a509591cc44a93d54c445092a255fa10e5b54c95e30311a5084fad44f936d510f465274f8b550915355372f3c89b20c26ce260a34468a926ceaf1152b5438c3266d521e7921e8d10288ad449d3346e6e918a6ced2787a844691110e59d64f6f14a92724e54936284f146ccc509e31b24e878a924e5931e668d9ec49d394db060b0d)
(br 89
(k 9 15 0x48cf311387a6c28313878af22de74b087a735319a7b40867a0c6c22c1c49e9d4d88da1f13116c354cac13b13388a55b8356474b12a6acedfa0e2799868b1fa5bd2c44d6f2b828578f761a2c4e66644e1e66cec7b9aa2bcc7798d50e26a96c27492a455e7b89d2e328322a32903528549035252b4ec944ad1e24af320d6ea57b84dccc86c6c45cac22e4648de62a65745063bce963cd3627c918dd3e0a2443e8b74e9034ac9b27cda26e932512579a3626e570566879a1e7b21e26e562bde66f047cec7b8c87b7ea0d2af103e92a8b549362568ed2c526270f21f511258795e9b12a08f133a9e252cf315f3346e0a2270515925b13b0a1b152272587aa4a5a2615f4799a36334950fe8aa4b1387c64f60549751587c4c8a91b40cea8708b13b138788b244a9276370512b8d87b8788aa1c7b81b34275263f90e464b60ca87458812743f952754dbdce21134ec0c818b2cac874150d8d9fc438fe2d936f75b833c3c21ccf1b07b81896a56367f2068692a46d2d4652366a2c8d8cda8936115a4a1a755488da54cd44e32af6aa844f93a2269d8189d27c4399e3627d2b7b89d21e40a9c19d42874586aa2c27ce244dab1b2362369f4752ba5895e0513879eca587b899133de5652d393c637513f86a8e244cf74b0f3578712527b4361f3b24679a2c27d1f1b8c894c0c09512a679dca4a8c4cf70f3dc2548f2c8873a8a8a730d16189caccf1b0ea798389d4f3a28711d47986933a54444ea79b36761d4718ea2d52b5)
(br 97
(k 9 14 0x43aa4fa1f54333c3c0e29d2a5264f936f70838787b2ba54a72712368f829311527d23de28b13a0e246c3d3e4144f926142a73dc3d52454f143c9ba363561e952ba20e727891a46c71305361bd0f46d530545cac5096a788b52852a2532b4e60a20a7b93878d649515978831a748b30673058d85093a1ed1b549364f88d26d1687159549162b2a922de260c1408350a2daa958784e86a98d5249860a3454a84b54fc6c828a95a8ee4a53b418549430f6aa2c8c9251d5e22a49d829aa60a6def0d11e9388722c7b5489288b6aaa427c8722d52b5033a1cf78d8f721cb6212d52127745a364614293142874ac274a943879539ec255527ea2e1e1458887ba764b27145868873de4aa904ea1e4afd78c0c4ad3d3c8c1273317b92a3dc9509d4aa0e323dc609e41223ca6c88a74f695878a294a7911649536f77888b21e21a8343ce24358247a6c4e5fa24445a349d1e49cb053723116f321e23e7286c6c8a9e222e721828d20c789e53623c86a747993886a4c8d54cae0ac7)
(k 9 15 0x4c43dd42a915e4787f0f62dcad4c6a6af41af48d9060b247d7d1a9391b3dd5247447686476628d0f72863a88aa69616d6112b848a58ed9c939fa4acc43c92b0d24eb50a992a864628494ad4a5a1c5a86727542950fa47686456924767a1833b52551869e4a4a3a234793e88d27a792d4b2475154954313878952473127691c3423e764bd273d85493a9595c445492b4e90e276834adee2843fa0d2b25788a730486b54b089598bf46a8336c725a8a8420c6a98238871888718ed2e861d49f2831d54ad488a2a1fa8aa34793e942284951e61a08d52a8427daa468d57e86aa7ce223ea55b9e63b0f0ea5a92a1fca92de22276a927287906b79288d8a525647310ca4a99b257ebc5170315e16c2dd192dabd0627c4144e98e323c552af3d8f7125899138c87b8287b78abd3652c22ab73cc3c3e91f0522a8c88fa631512a7bc66a6f1458b512a66bc423f454d9ff050789592dc9d3e2344756a255e22829d82c9cb72a5260be8d2a4b7458668a950c8cf124f054dbde5611f3b12782847aa5e32b13a3e8cd1e66211af7334959d8cd3c45b847a764f0595a0c2752a1e61e494cd2548c9e5e224a8ca4e7d23e0a7b0f14156e107430f27d23e320e278bdd05254829e2cd46a2d8e24c8b02e8f25b4991d42452cc5168d050ced06152a10a994a348a9e4f6254468a55b9e5170f02da34a94987149ca93d86094b38d0c585418aa228eaa516b524e16c7b2764ed16b70b6a992bc606f3))))
(br 99
(br 130
(k 9 14 0xb72a45bacc59a1a59c8f2cc236730d488278fe16d1e931266f95847a1aa321a9b4fc2c434de21b452168dd8d3e2669b46c2a48d5390d4190d4dcee1e26d231493f4fa86cec57e1b1b2920de9186c2e72c306f959064f48309fa0cae3e47c9cc343c9161fa83b189b1167d9cc8c5053e119339f6731b0830fd9cc8cfa0b196d2420cbb418fa1b2b618831067b10625c58a0cf62565b25c83519f458c3576ff12e5d90b0f3271dd2613e14d2f3f1e50b222a0aa4f642cb7458b71fe4fcb63daa43d8e22d9824ec9d0649454ca51927249c7194a33712328591942d022dc51906f7454e3610a7c95524552b5b9338c9254561613a7b4ac2ee4b3f93d04a487146892a56b749d1941ac445656283255492b1ee4e2931585bc4fa11525711b685b2ec7b92aa49989fc96764ccf795adc12e41a93339dc644ce4a4cd3f8ac2c16c9d95825ca39f95f41496160f246cfd77274783d8eb6d2943db0c4ee2b190c34b8df0b27e27f25a5a169d86f95add66f3)
(br 120
(k 9 14 0x1152542b54a3f4ad4aa6c4c5fa1d452cae5a8aa8c09b91a1658ce40faa396a632b52a2ac304aa2e7d96895988954c632263338aaec43c87a6c989314dc8c136a59ca1f3b6188c94586a4488a3298a1a9f14551ab40a33ad161b2b85bdc294953381e57b239885991a4da55654f44d92fa192f45d1e59d162248c56d7c56cec7b8f2bd14624cb727cf24bc97cedee7509b5e8bd91847a4e76958689b0f71e536b71762953626e4e9312b2ee5e7bb0c5889726c8f6192f079afa3d261e4f75bcec58cf62a32f5dc5e4b0307b8f34d5282365693db447a873d4a82be872349e8a5748b0dab12624c6ba297311f69a7908b1b662f70f24597657893d251e4ed669884723cb39e87b13ebb12645bfd31aea56322921f57a8b2169794993abc4c4b65994949c579855655b3185a544a92f4aec28c87d11f0b2ce92b18a8479ec4aaec479673b0932d9635bca727aa5a4cf72727619a651d432a829dd247b9b516b71864985299d462952a7baa64af3)
(k 9 15 0x13330c456928f86194ab117aa3256630b0bd3c9465899a0fd4eac44d9fa793ce4a4749f2ec9593ec1176ad3cc5d9e63ccbb56ac43c89b8f8a93ea8d4a30c9f136419224f9767b21a9889f81ab4f34a8ff26c8f93e26d2b0f67f27d27031ee4f4f72c54a4a860bdc953ab0c86858cc50d3f93e162a5255febb0b15289ec452a183494a4a2c24fa14e4e95e7b13ebb3dc66927334bba4c26862969783895a8b7b99a58d142ed5a6088b7b8ff58a944f95e1ecbbb29629598bcd1b2316e4f9155e8b75991511e4da361646d0b27241bdd8620c46c234839cc8d0b4acc427c8d2c52b0d5d83c977273dc4ed06939ee8f2cc50c4cd27b28bbaecc4f2177274e48f0da47a5d6222deea52225888b2f84f91d294182c51a5f20c3d8ce2ee2e1ef4b2eeba479895b14c58a34833e85d92e41ccc9d9770908d5dc9d1e425669511e598bd41824d1e832352a1c48f27645a5c4ed1e8358c55e7190b70e291a6c54c6c52ced862c44e93b4aa4ca0a7cb709d58858a752a9710d1372928647c452a3062a8d024d373d8883da34fd2dc2771da1a3e9b528b730c9316e30c9f4dca47e96ebd929e6062a49488b23d4388a340f6473c88d5d94d3e87b22c46aed1e24cbb59c643c9292927b94958c751a444f7111a19e44589d534b33dac632a505349966297192a4f652c589eeb7459271e5772515229a8f2ce32287114685b8e2832356220c7b2ecb0a928d66c55e70f)))
(br 97
(br 123
(k 9 13 0x4744b8a147e1f3b44c899e6771e68ea262de768325a3563a476330b0977e83a8f35aa1ce20ca4f5b84b51d4649e8316196a3a2d4958ca5e163f42d50e16a3aa1c9e711053e89d328eab721e4fa6c20c79a5c9e3c4a12d45064a1c60a1f5e6974fc2e92b30a724e9f11b4f8519527d9c848916fd26e1e799be0a20a87166216793ea7de22cca31278294992a32f34baf409f4dbce4a08fca50ef315226d2f1d222948a926e829f5a89b47c4c51a285369f918913cc9f2724f84fa5e9b0da54cede72578c0c3a98229c4da45aa23685c74306da26e529f5a84ba54236871474da168da7ce2b58c8952a4b327685a5c58d3685a369f14e5e84d92f2f27c4d95f8d8acd7e762b2634fe166f48ce60a24b3f1467507597885a748b9fce412e3bc2c8b26e5e494551367537a444bd368185ac648296b278584e60a638da7de20c194a6c5b9362d4b7355173b0d51aaa9a8905495e29cc6e1f0d)
(k 9 14 0x41c64b53c412a838c9e27d1648a915898b55192aa122644d164e6365dc144a45a9ab3d3c92d3c4b551896c4c789295aa8d521765aa3c23e5098e5a3f652974a83f52f1f49c2c9071b047a44a15197649c50bf52e950f13e92d4f54249e3e16e33a0c539be36a982cac23d3f45895a8c47ce24553947a2e0a23c4cd1b47a2c1f53e1bd1ea37884cd1e8b12d4667f0b20b2b4baf41165da852a58858cfe3213f3314627d77279192b2ec3065222cb111ac19ccce0b0d24a5a87b25513176538784b90f150a625e27257892950c8aa851f0f1a1a3f6d07b4b9165d89720e3e5054325828f142c5a8b742e0a2de5288754c95e28b04aca525a393612b2916e16d2f1f29e770f5988f10b4784191f3345c144788f11947ccd16f11153c51620a8b4f8549ed4f0f115162a4c94f113a49ccf054d9154943d85d8f87b22cfb055491507d1e693058588493a7b2124953a9b2668b0fa455021f50b3cd2632975e82552e4fc9c2866693cdc2dca316658616979f88b17a8f1169f23e13ea123d1fac9fe979989f07d2848f37a8c2764a609679c84ec96229793c144153e42c9f20a47ccd162f48f27d461524550585cfc416162da92c15533320a9297a4fc9d2ef1958938b14bea32508ed7d1e49ca94ba6eb509783ca3ebe4bd24979b4a992bc4142a72ccf62dd162349f0f6a71aa3c86d27a7946a3d7625493c445896b1d09528479aca5f1506721c954b8875089f15999decf3254dc3e06f3))
(k 9 15 0x27d0352a2a1494f63b0308744d1659c561e2667b9cc9b3fd270f795ace0a09d24a794dc0c92acc8b836a2d490da9dc0c3686932c5e4af116249e22257115488b252f72161632545cfc4b9ef2b59c159a226af24e20d312ce9649e269726693871244971e62aa33dc3c8798a83cc4454d3f45d064b0f1ee0acc9657394892b888770b326c8b4491f489bc12795966977b95e185167d15e42d2b4991f519114951679a0c14479061e526263150f27bc64b60ea3ca4c5193157a0e162743aabc3abdd364640e2f71e68a8a84fcfe0b1f13f28c798acc516f15e84fa5d0507194ad41c56a09f38d464627c38ad4388ca4a8fa978cc24929625788cc8d3ef105a9544f962718c8b12869f4d9512bd530f06694a4abc61611143c543b828d051147c144be2a27e4af102e92a7b2c26d1c51eb51054fa85533f03da7ca70cd13e2051b0947cdd6a4264627caf09729a9f529652b54d4a847a056a12f2f4cd316ac26320ff2629f528af4cd310ffb2ce52a23d6b1908f27c9798c549c9532578c5c93a522c419d3693a7e4a1c5274a51112f8aa3a2128f27e4f415a85f09b4696a4744dc95429f9192325e1d46d478af99d3e54c95e249c1aa8f336da4f64f290f24f56a6ac743c85250f4346879305361168754c54544f209f479e536285532587c0d76f3))))
(br 137
(br 103
(br 129
(k 9 15 0x4568e7bd8454a6a8f8a7d8d2b0ea89939277bc9454a4e113272a51f11075b0875152a588836a2420c8f36bde4ab70c61b56e1dc3bd0d1ac126a5ba864aab41433511a254a12366a67a387711e44acc2cd133f09133c7d6e19cb77b88916c1ecae2a49533d8c448b68f93b54b08a949c7ba4e54a3e224d52750c8d976a95684394e4bcd5276085da3c47bdc548ab23cb6599dc598a98e95a418a95da1daa0eaa908729e6a0ab3b94f1da1b042568d2cc933b846d671d20d0ed526a548772aca7a1ab696b50b730511558609ac608fd4e92e7b07f5b852add27889fa1c48d60aad0620c5b89396e833dd540eb35609fac305db087e9ed06b32227e935b0a7a1d4952a649e8241d8e4aab48927494075496828f93c4429c979a8ab93b04a59064b87f222a9558ab59ade5649ca9127928a988a3c88bf43bb05770516a8ea2a9a8b5aaa1a2a2775d9511528ad06861fc54a5cbb2ae4a2f48684945d50a74f67712b16133892d853a7b50acc3394e5051d598a8c74ee2442cd225099e4aab5b8ab0e2a71562ad4e6d0a15d844d0d5626abb2ad1a0ba4351a9d2ad6e77608770ee59adc60c745b8b7558e7250773c83baacb33383baac50acd6e0ab9a96e7760ca5aa4148d0f63c8b32c2ab33a04538a529d02234bb2aceec1032d563a1567392d45fb0f)
(k 9 15 0xa95598216b1556abc1dd5217a86a6d5a26d830f21e12d4a953195db5423c5465a8ca557643c2ae7f1954856a5ca8c3cc35ebf443d051562ed6a87d84559422ed1f1908f8ccfc2848f5bcad5221ec35ec6c8697a11aad3544691135447bf52b171aa304d52de1f0d12b11b9b8e2776a835682891fa6aa356e50458e8325354496826aa44a0a225a9ab1d47aa5560712b6328e8a9464c12dc96a328f92850aa5ab2b1820eaa16a8c128695c961f0d4d88dad447511495523351146e32ab10f4743292a9155bf429254c9542294cd14a24ceaa9125329253aa4556b759bdc13b274b8275264dc65ee2c235542af3f45d937271412360a29d6a0cf191dd431b11b1ac7b5387125ca14d94125c5d9558daa28d24a2ed2aa13bc3c2764e57e362a3554945251aa0c64a5aa31d26def2b282155569ad2e11b8aa0b414695111f41113115a8a4c546ac741d49da0c954225d8624aaf15f0f0ee4ae0a2b56a973d8ad20a8f1424960a775dcfd522bc9a84dd4e4e26c3b94b539ed5f051265053613a9b16c24b51a9a82af41c3c3de561192ea0c8f2d9370ba5690995c9ca0a0b3f3dcd627efd0a995c9c54c3c5793b193d8466a641488a76f6426572743c40a56f74da5d7a19a285530519a415524d632b522a0a9a59ee0a4248cc6d424656aaf26e46c38c254226e8ca3c54a1d6abb1022a4b7a089d232af4188a9aaa92dc5bcf45ba6c5390e2bca92ec65421c44395e4ed1b33c656b0f04ecae324a51d12b54c649f8a995c954211f2b5abdd66f3))
(br 121
(k 9 14 0x4fc2aca14561e222ab28505125354ee43c3e7eaf2360d65051e8729e2a22a8f9fbfc6a828516fd3554e464710bab14bacc4254e14a8d0a523d424bbf66e3f5093fc424fd3b966af918142a55392e48cb357bf45296635502254d52cd5f098c847a5f194c4528a957c95e31724e8d89a952b313a455169f9253f45d5e8175fa6513549552890ba3894f1923e9b59a5e1e1e28da1ebd17aa708ad2d0f4fd5246498bf57a977f84492e3bc745592f2508b26c92aa4a709594a4a9787885916a12aca926292a5e7eb311f4649fc952ebd7bb0c8c89fc95e243c43e4a505194ae0a972945690fb0a571511d44488a4a8ad05560ea52c74b0c54a891b2ac8ba0c961e2aa92d0511829270ee44c744b9172578cfd5224af104195678a2c0fb0544a5e7e26b053c6371f0ea8c852cc4a48659fc95e2f711f82a7a8a93d8e8a3d8551044a5cda0da8954d064a0ab33aa41acfa971154b8c12a4ea3c54a8ba488b12e9d097a094148b366b0f59842e7e8b26288a12970972bc88a4b3f4564e25659a7f257bd047f93157a36294b37b8af08f98a964e4c42be62a0c9e2a24e7b9acb31ee8f1ee93a2aaf22aff4bc6493a1646d3f27f27a0c1424b51a9859c1456c54a988b8aa7e12230a2d6725a0c3c27a25c9ea2e7f1f49e2224ea58c84ba7e42e93278a89fd844595e42d2ead08b28a91a9a16fd98bc57ab7)
(k 9 13 0x454f12ec6a9768a8c187c3451d0f8a8fd78af4ab9e25a8f123871304fd558d50cefd8789b4d4d59bc0c10f82bf44694287b55521fb0f28d7a30487a0afd81a9c4acbb8297a455050b58ea2a82a6d35435821434f23c20aa143e928caa418ca57881c61e5dd260b03041a751ebd7ea5c234978788ebc4608a53049795c143d93626d170f8188a92ea13c4419424bcac3f8f641852cac7f1128b35c3d52b70bd156339825bace7e1aaab222f181855b044464af186821e22d51e242e32b71821d52947d6eb31aa2d5830d418d5304971dcb70ee5e8d5869bcff206098aadaa609d4ee16a78c35062d478add667fa38b703abc56f253f455942d50ce0feb5608a11fa92a5cf15bacc6a8c1152d55a83aadde30d1826a8d55a87f1feb778c0e3a24abd0ceb3125295523f426d42752948681d6bf4ba4c9566b7021cb71fe4a5ad2c9759b0486b561ef7)))
(br 123
(k 8 13 0x10520a28c958b798a6de30b04a5392dd368d608b71265bcc5e303082a331b499055b8932dde2b31aa47449e3278cad1e4749f1532b27254b55361425b98224aab78cae06152ab2a288ad4546568dbc45590509b959d54278add66cf0b53c5124b84aa5d36236f14154e12eb30a159897136a192c3c26e4a3abc44188d20e227892e53c8924448906878a7a44b19c9f4245427559c156e4944a5370f14342d06449394d89f18e4fa0c3b897d2d434dca43fc4f8ee914dce51b0511b49c4fd0e3e50d0b59811a7797a371d43ca1a363692f46d4346a7d36b56087707f4492e27d829b0cf13ec1468549d4951828db688313e9b4894e0ce4fb04cf2164da5d421161d4ee26d3f6d0c14c536ff5acdca1a361228913ec18f860cf48953c3daac3)
(k 9 14 0x8898355146444c197962511264f96e7915a1d44d95a47a562230c9b455828d16256859d4459a2ab15b826cb7438b726e5e971e49784da1e2a8d60c3c25d465b8b3167395894f2ce2208393ca46194f499073903b9072b9c9860d641cad3e26ea7c449da9f394da35830511e5189f568b35b91113ead2dcaa44497a8c3d93ead16647d2f4dadcce25ea313197ab44794e4dc444c536b73cbc4819762f4b1465055184da0b035b89326ca31368d043a34794dc3c2729b46c158231ca72c53124e53a84b50ce84a5c8a92e23ca59dc95a5d6a4cd434ae0b39075456321d5152c61e20cb113aa108d276569782adc455425186727d6a1369d2668d50c26c1752e37cad3a14f50e669b18e3bcad1b3982b0421e8d284d628428519a6a5d2a23e95c6491a844488f408773aad546d561bfc609aa3041369595b5576063cae730521e2ed0f4ab55864f48f94e59cbc5a92b29e5ec10ab8f966d512f495425682ae5bcf5662a4b795a8428567516a943286b524e8fb552f60c3ca7a569ea5e53d1f28e24f2b9aa545a92b3d4942c98f1123e57c9795cbd1e1172f0ab3d5bbc4495424d493ce455a4f25788772cd2b0ea2ae4ef15b84720ca3aac4ac8fa7aa49589d4194f0834e84eb1e732b47c9c95ade224a49388ba1ce40f72b20e729d25607720e6a63cae728d60c1606cf))))
(br 89
(br 131
(br 103
(br 80
(br 140
(k 7 12 0x334879ee274d5a5c743354b9193779c247b8ad252a30714093b0f24af74d93721e8ea743cd1d57b56971326e6a8f3848f3788cd22caf999153348a9528111d2a62666a74f187cec4ce7612acd22a498f67d2962619a719b93b78aec42496c4e960f71399933424f15dc5c3544a61ec39d91b3de623de3a45451aee130d)
(br 91
(k 7 10 0x1092129d89d3562621a871221b54a21c92a45f3138d9fc46c9d1fca524626122494ff1b43c0c2751b8994b46d0e2743dc6d2222678d2c193257ca1b1b4da8c495225291b43895d2495c95362067cc6c4884f4da7626f7)
(br 84
(k 8 14 0x750ea4e9aa9b1258d91b40daa870f623a92be6361768115a92a74d54d8752b52240cf710e3d8f90c9379ec92ab4af1b06782a2a1767b94633d7e4a8102d92527c3cf69d3ec4c7884ec4c27627253d89d568755142368744ceb1d6aabc48824a89a765a789ec8eb555e15f8299c89be433c363609145929494cf233c60624af320a92a445a93b1d7b90d4f42d9231321a4548aa15e221aa4c15254e88512a7b6ad6422dab1d87b0c45d530f69d1e695a064a1ec54e2a3cd2b1e664a1f5f92a0692103494944392540a8c3252a92895879ee5247481bcc43c3daacd)
(k 9 14 0x3da742baec91a8c4291b51887a966aa2c2161a7cc6e3a870ca4e93d8d9293dc7cc6c81a76269122a4551d4c4f64743563b4943b348d91b7b91b21a8ec3d16c30d546d0e25443a7749529291154acc41ee7622c7b3550f496690d116a59764a4f1355e749578d52047b07b57a5abb0a2cc47d245f31b899492449292a2ed1ba7a76a5042577230bb92c0e9e4b51d4a4849e2bb23a91c0e76cd08b9191b86929254a5a372581a1c3546ab346abc4bb9182ee1b2525636af109a591d1ec48e529bcadee2148ed2c52cac7b879090ae4252643cf729205760913dca6062547d295038dc4ea27f22a87a5a48dee28c4769691a1e8b0ad329e2335aaaf262a2bde862bcbb1ee43636524416367bc3686a8a1457a3643865274857bab4434cd8d95ed59b8a34152343c1ef09a8cdc8787f214a38d8f17bbe44f5058da1e2743a93e857b9770d14b2132351819647093c576424cd878f34752b2128ec8def493892d2ec8e99b0f246f719a86831bddf31b0f752cbb9192352c36992cd0aebb9987babe9ba46cd95882c6cf743cf12ee1b51928a0c3d2d085a0a631b0ad5d8712b4fe1d5461c4ad4e9314291b2744297648d9a8192d445d9ee2bc6690af707f2bd5a3890b37328bb0e27f22a3e896c959aa3212495ee85408af4cc24a853a95af704f334e25687b42c3d3a6ad242ec858d8992b4857b88587be6269b))))
(br 100
(k 9 14 0x95246a314b31d2af125686c54246c7246f14ad4492851bc491b1d2b2d0ad2150e1537cc95462ca91c3446697532a2af81952351a5be52b1b09b2a4f1868b52a45aa2444a8c918c854923190fa19522fd92941568ad2249115a2d51248c64495469b98abc479258d8ada081f31b21b032a91b2be2aad11b38a145250d38ad6621f32526292a15231d10a4acb786821ce2b50e2918c8b71845196e28d3640c63a52a31cc852d6a27156c247ea125791912257c961e7b89b4ec999198489596aec95bdd1e256f726226d5aaf23211f2d4aaee6e26c3d9522b536af057a6e9295c3c95bdc26c9694987aa4fa43d093890f4b52abb2be0e6852456e2b49da825aea32554c0e524652522a42cc43dd5207da8c94b7488ad2544710a894dcac07d2a4b748d064a12242ade6303038a54b515fb2a16621365493148d7c9d8fa11291a0bf64af98dc4c2044d8b71c57a91122246a218e8187b2569b21c95aa68f8dd44e2a992826c8f38aa463892914758d9170f6c73e8ca918c88c9036124a46cc78ca44f1065aaa4a4656b31448851ee8a891d8e5a7f1c496bc47890f256f746c813c6533d12d2a71baf84fd7de2194638fe810fef103db1cbb99a0654e3671a8c949286548923389152268da2a71a18f131c48de3511e263cb415c9f1bea61cdf31b4dcc47ba36544f72261d46f1ee7698c6ce245cc748c652acd)
(br 90
(k 8 13 0x13129286c744353a3dd0f4ab0c12b78a63114ab3444949434e21f298a5626292a32370d26288ab4889028989f98a555e107315254a4c41c50e3d891ca4257638aa5b4940a559a0a327626ad2262ec9da272b66a54475094350e669c6a27f2228e8f32ecc3222cd4a87b92b1d4e24ab0e1a524a89c440d2946e8288c4d5aa9089a746114e518d55298635612296f31ab0f2ee26813291d21f3b19a46d1f370d552a0c8da9c519ee355559987b3561e8dc4d1208930abc30953135692f0c27888e694c457c4c458f68db0c888349ede2cd4a840c4c2ed02a3226204d51770d84a1c5195246d0f2ed2acd2aa12a8b8788b7b87b92b0d8db0ce319)
(k 9 16 0x46cfe5195e232692574152887a36a89fb252668dc653a3cd0f22223689a0cad531322225711548bda5663a1e12a5461b398da748798e8daa4e2c314b46d0252d1b38a32cd0bb4398666a2619b3b25b130899c4915692a52d44fe424398876aa9439c4ccd5b848e274b226bb091103494a91d50494a455b3b7e852d4657857d2d4a048c94f6fd4e8955dc4c43d3a7eb0ca8a9295b360a1cc8e9e66aabc4264699b0c4e99a335176b095668274e7133361e21aad146a508e9512a52ce5152a6cd99cec57913528296264895ead9b94f4ed1d3cc24481a99531c4f32b4ae0ea718e898d4cf7134e84093a5692aaf6a83d9aa56abccd63d2c578bd488cd4a8a5c4ca58694a922af12309568a4b554abb8ca0c10a3ce4af74e88722cbb0caa35e92b3cc458fe6aaec799bd2a044d7d521f4657ea8c54ca9a0c32d2547191364ac79aa6be7e8fd2a692177171a55307f22e9641b56329520620c44d25467b843aec9107ed0576799aa7f1bc518fe459767ba0d2b315289da748caf47e8fd92a32a5149a089f264a9bf662950834c52ad50fd2a64a54cd50ce6f4a88baf50d3e45d8de9598c6c4c40df3b4ac6525a988ca944da329512aa9a4bcd5e10a21444b55533d24a1c49d21ea986c148c91926d3a52952f7618bd354428d510a6abe6628916e7e8b74e8fd294da2567ea24714082be8138a76932518ea489d929aa2448952c64889294c46acb4103255dd44fe4447111140be47b1e65db55361f292a2e91aed0f7e90f2ee3227691bf491a77194191b2068303dcec7cc6dfa8cc3c57a1ef337a559af1))))
(br 121
(br 99
(k 8 12 0xcd2be3b4b15a4acec568b784925254b1085c967687add9a1314ac2d86970b11c4244e2a9618b7204b103daa58625d62716683da9285b0d2b052167b92a08954c942aa56762b46aa5425676a92630b579252c4a507b42daa956683dd532561bc45687f4a8a914b92c2d5e12215551216a89f553252243d87b5da1625a559a22a8907d24553251154955285a5586c90a7d2d3b4184aa2b3b0c94aaee1202aa5676f152895354255e2a515ac95788788aa1e6b5254f3b15e97c2d8719)
(br 93
(k 9 13 0x11927e9712e0e258c650f0f0c113631ac489a12934b861125a8a333d439fc43884c646691984a5466a84fe0958499ab519a4da853e19b2da2a040fe87a854a254849f497a459244cc90a49d492a065e9b12d97a1f194b8c925489a4a4aa8426536324ad8c9955e0cd4aad45791543d034da853f2912509544e5b0b123195e9193349b588ad23a1c6131926ccd5a9410fa9899a3362f2d0fa5799b0f12d89a6207d89aa64b3f0714a8b58cc25928f19a85858c8d365244da12b18c81c61213d439c693195a8589532512d2be9319043cb6266693f466129564b544f94a10f4f24a948a596dbc4090e22a96d3cfa8f0ad4387b2c4fa52c3c969314952d47c5c3e9318590b2a44c5254a95a9124a494ba7d47cfe264fc136b1928d54aa3c137255092a9f6681f4a154c946686ac6452cfe54c9627170a5285020c9549ec4bc2cd51429f3ed24284973e919408d50616a994a13fa555ef1)
(k 8 14 0x652750f41426e524ea848789b08f3ea3287c4d2e1259fa1f1382898a6c7b95aa578af410b78cfc78a8c78c3c94bde2621e7ba3e12c91154893a5899210b329933125af144858a3c9fa744dc3c7b838a749f2c67ea4c1447b244e8daa4bc64acd216494294a992bc56e4ac95257250e2898f1356924a83ebc46aa564a8b12d958a91f466a2516b722a8e84152d3ec551da48444e32d08a974858999af198c2d2e24a356932d13f92bc4354f1a4c64325050d54acb41ab1398bc67f0b5784a6928ca4b4723ea4a6c8c91923a2bc978ca044a858a2e328f0811c52a29d432906b8cbc6933b8781424b9e3498c84b9432510278d255224a9d1259fbc56e8b10f25cca4092927de29b26e465e213a78cc67f0b7b85a929495e29f16a8f23e7ba5c949554551d50864a9c8f9ee9792aa45086690f296489fa772578ade06c3)))
(k 9 16 0x4a962c30b78e8b7668b11114ea55870f1172dc2c64a3f47f16c6f4aced4a2a27f1bd172dd9a15f4ee4ab1122cd61bc45b9254c47b28c97a55361625bc344dab44da5612094cbd3b3d8a95bc9424a94cbcf6956684352548a6c4885d5464aa907ec950ab112249536cd2a28d8974da5586c92126695e42532152a5abd263356e03fcad4b3114acd2dc6695f0b78898a32850ad3a8879ec3dc8d2b0915248894cbd0b4ab340a9a49ee462627541616af64897b246484ab251d8f8fd2a55f23119a3a3a474f18991d97854c8d5e2852542484c8c2dd3a78821ce242aa4b794c4e1e232b515e3f47150a445895213ce212e715a8fd10e7150c76d68b2be4cd2e918949251c5e286a1cb731c7892e63c8c1432924af143c4e1e246850ea608496533348c8142a8440d0d3c4e2b54fa6c4167a988950a942a0a4aa0c428e25aaf6321255096a5ba7e064b46089538ca46495e1fa42a84b54fcc40e642a7ebe78c95f2414c910554abc464b72150618cbd5ae6e1595155142cdc609e264ce46496b31afa7c9295f16f5310f47aa81c6a739ac8afaa7398ec3e1b1b1e2419192331d26221632f123b0d4b8465230d2d423339a48752329186a5c24c9563a1ac9978c92441f69286a5c3aa855e0e2b5073988f1a483387739a166ea126210b379284acc44ac667e5149bc769210b3728b2f23b3f2633386a5c274e224a756089fc744e8e7312c86912c869e2436364f20a3a9cd0a834fc2d86f7)))
(br 123
(br 97
(k 9 14 0x17a6546458c14328a89961e2a43893d48d660a8caac33d4b8e92154454b3c90aa27f8787115938af53eb51228e9534f61e4750f5383b8ab4167a8c9c43ba7a9b15946531b68a8cdd194898d3e13f372a250d37acc3d9ea1055a448326e274bd9c8f9495235f3f89ec4c27491a793d899fcafa9e1e274a9284285568799d9e4650b26c6316a5e942244bd31cdd3ef1054a550613a53d1f54a0e0a46d3309b4ec944953a65788835a819cfe679944193e4749f9bad44193e1fc9b2a5230511d4d89bc2c48c6c8ec4cfe50c8eaa42ae3b0b9f8836789bc2d3ef10f148894d3d064f88713eab27ea7c2e3b1942c442449789846e7a3ba154227c89c3d124bd0f2534f47c5a8a8a460a64c0d130a7878891dd3d4fc6c0c2878785ac6d3f43388b52ac4e8ca55a0a24c9f5a9931b3f89f2842853eb511f4893f0513e4e4ce4b95f476360ce8725e270f4d82150e5793ea123ab514f9cc14489264b96ac985b0410a3ac6d5226d134b88d89789b048dac4ca2c4912227129f0b10a23a7554a0e321f499a1691090a2248d3d5210ba79f562838288ecfd4f43ca929e318a2829124948798d0532a75e24947d23a253258799444d1b879d49788fa1427d0a32d7c879d6375311b3c5050a744e370f42cf542535292724a5826513d8da3e47e8a2849ca469f05071488a2cbc71509d592b7)
(k 9 17 0x638da13172aa32a5684adc5bc650516e2bcad8ad9bc7616f105f858b715a5492b1b4384892639cbc56add03848932a4519821f42fa6e654c89956c2d5ec904650a3a8992dcca0ba32adc92a6e7f56a4457e3e51e1e9b8ea12ab0ad8c9427884dc9ba15421959257d0f4dd6b1b13a1d5521595450b0f5089ba7de2094ab66ea13c6569b8e8991e2b5284c919250ab55e13743d429b40e124445096a2ad5b1b0ab10a3e8ab26e3aa1928852a4a8ad40fb473d9597c84dd3dac87d28e9ba8a163aa18dc3c3d8b715f35242a98db2626cf05aa7e5e12999a56ad678569831742cc908ba52a160a7c2158225c929fc8f56aac23eab08597e3275ad9554bd2595825cac4d4851fe7292c2c7b038ce5252eaac5c63228d4275a7adc5b84665e67d6cf633cb74584d143250c14450a71558b74be061423eb04a7ade9610ab116250c94429521c56b11142c185a1c2d53e26e92ab433b05560ea712843aaa45490aad4ad9e9b8e8b10738ba7c47d0f488734f94f2ac42caca7a3e47d3f4b8bb042166647e96216561f448ab4489427523285a1adc4b89f428509d44656252c39cad42855b8bd17a650f64396e4fa1427cc943ad5822f52931c5ea3ca4adc14285254e60c2bd4a5369f07128536cf56cbe1212256c4448842a6c8fa44cec1064a1cbe2f46089156aacff1710e47860a1c2b6967f17a8f9289ba3c56cfe230b28a43d0a45e864750f2169121687a244feaa87cac244f645d5f10b1ecbe9125ab64a2529fa7b552be57c851566548ab622b7136274a92b454898c755a9b0f64383dab536a1928a9274ad26e5495a9b88b3e26d3))
(br 105
(k 9 14 0x4c636715a9828714f29f3f8b8494cb1758878aa432ac4a78d59fa850eb71175b9560bf3f2771f05696e5f9fa3e655893743b1c324f18f9554565f13040ce4bb20a9109192a5ec9478c928abd31c5e88924aa164c5d4645c51492a5e427883aa3d8e28d138bb2448a263c68a245138baf55a2a41ed8e4bab49510e64a85aaaf1094f9564243e91d48c4c3aa76438b121e1208750c7448912c910553cac3da3ead89cbd6e21c58a131f0414f6915889b648915b91d3250f2f63853ce2a90855b92913d94ab33f6aa842a45567e9d23a97a856e46d113544a94f325432f43c4c2b443a865f0967c0c15943a85aa0b7508852b49b60cbd21085355523556a2147d608c10773a8ada772f42adc67a7697b5542870b7329190a15ba1d0a2775b6aac63a10f2f2b41ed42d50c125ed543842922c135556a709ea1d42a895a25443a85aacf18244962225520fe651d48e8afc74ee29f5920a15422c4274a9286bf1d15ba4cbc2b6a290982275621ed433b3e842a6af90829ec568cab19ecec4167b2f48ade2610f3b0875a97b2f13729d17142872c53e2d443a859e851922ac5552ab163845ce230a5442ac53e0e29b2261ec7597a859ead13e5d88727d0ac1048ab4509d4e624489b04b100fe8fcecc6735892f2cb3b8993b43a850ab7038912875385da1d3e112876084fc855a15a10e3baecfa9f588aaac443aec5746d39976c94ab56130f)
(k 9 14 0xc947c15a6ad8c4a94f1b0fac164cbd0f1562c4c111235492b04b73e95b2f6487d10692ab5e224cab25e5468660a1c5888960855d0d2f49522b72423050e2ae8697860a1e4a9b87c746a96e97a4626c7f2dc255369196f1f0e2255362b49b5bcbd93090655565e8f858adcd516e4db061e444c13551f136549ab0f5588f8b7958ea879c490a22a923e95a1eb12229121e1c53a48b060a43c338fab17888d9f4952424ab544bd214489b3eb0592c311b78a0a878af90655bc505121569ab0fa184195687d0cfe2845a845b55430f414c92222ed1f4fe36f154833a364ea850524250b245e93af15b841a1c4fd0655adc46d0e1f56f5f2369787f2a6222a4c90834bcfaa15bc14324a19781422a9ee8697a1d5a21daa133512742149d8e87b6a92f3542a2853384f4e9ecfaa15bc3e260a143cd45093256b2489ade120c7829e29d1e26aa846aa8eb50f131d3a5a9fc8294778878a0a67888a109599d430f6aaa586cf))))
(br 103
(k 9 15 0x10ac1878af2aa928a9c9c4dd4b57cc71b989cd92f92528c898abd92bd1334544dc9c7fd2d924ac26e62c94a9513dc7fb255254c989fe213313051ec95e84c54e5492ac743438a1b19284869f2434e215f314a850bfd52b512a578a9255364c4af1821d48598a6d7a17a4c52a54a6e56425254c62e42457937318688ea735518226d2750c9493aaa21c319cd132723990a9baf892b1ca19ac39a6e97317cb2636a306a93a60c9c439831d0e64e9ab138783dca0c6d52875a854ca50d46c5a8a939854529504e7550851ce97318d94116f312853b13113aac259246d0d0e2294b6c728446d52b50a99491d4c63686863d545564f0d84b25470312a99893a54a951892a3aa97b852dfea32bd0f136478af12798a8dfec95e8878a95ac743561ea512964c260628c4c5465b0849c4f64242564e2562b3b1431f531579234b41c643e8d6424164f2af3dc3c8a8832627b578a345612c963bcc4ad495491b3560627b292a2a0951a4c7451a9309106525464acc58e4c43889b5192b518681c4954da130d1e6354f21c54626c4c536714ab1c2561a2bd095e88d2133363a0e322f4f917a7cca44a9097cb542452a84b1d0d091425f2639131f263a44214d57c98e4a9c6a2236f90ef0d60a348984ab560646d7a5551b22284b55f212748a0c99895526469b6389b254c1869e61e1364cd2357c348da1af92262271b4893657aa54208dcc52aff12a3b8a91ddf25053181a1d6abb)
(br 99
(br 121
(k 9 14 0xff1aa3ec24a91764c47d41c9c574a9166a2182a514360abc589ee7da48a30c193cf457bde520b10f6f75392aa512aaf88852c0c3d9772703da9d4a50d5ef79885292a3ddab5d06aa86f7ae8a0b55434ad543dcbba19823543de8a7d3894558d26128d22a2dca59485295e7b0f2bb9393d4a45b91b410f757d747baa43c9ee2c54b498e893d7446a543deba2828d49d2b551622c52a52d26130f0a5a4aba10aaec745255d39c2516111aea957621e1ae4e1acb145a94ff14a454fa254a4ac5ab094b8a5c9c5295ef72ab09454a91fe529418491745662950af424c2389153fc9ba16a558d24117317f95e4883dca33103cd2d4e4ac449152d751a1ccaf1fe254bd354b184d6c4cd3d5e9aa3fc6aa2b0958cec1a51d0c27d24531579157fd2d07190229ab5d0e258a54e6464519aa25c57662734ac240c1a5a8cd64c44ac24f7157f87bcc47ba0c4788ad2d0b98a8d5ec90b7086a5a0e7e11749444a4ca52512a22c79a4c641552a3c9472708b27d2517ca73c9192350b5193f22c49d0bac9552a216957bcc54a1e48b0d62c4953d9762dc0e28da59074345c541224ed4352a634b3c94314997a634b45c65fe20c46898a3498a7d065b25292a623dd6e4c53b8c8539e446a545bbde868b14617cfe53925465ee7b25e88a3298c2d5ef1)
(k 9 15 0x266f148c8694b788d518d4346e32464f94349390d99d2646790267498aa628c9cde24648dacea5cc646950a4c744fcc64646498c8de2f71520a77ccc5fe0912aa8aac57aff8c84aa322f4f9256aa10abd136aabe4389369598bfd92136793042fa342be3192f157fc64a2a6207c97c955289748d7b3111612b4b57c54294a20f34b4557b197fbc42566210a3aa6c1a4d64d9c4506aa47523a49159897c17c6b26e62957fb2616a3097518912c506122b1212296829888358a5c5554e4a8a728c95988911f5628d9192b0aaa2e2b3306a9f6321e6632378aec5284368aaac24a54684c51a1e5faa5788955559212f1e4a587843e872f789ec0ee52c9cf24c5e2b75d84a8ff4f03c92b317ec7c9e92b0f11a1e61e24a4acc4bd125308f2a57891d4241e69691cc5932f21a989ee4a81f4f32f0f31d87891cc4426a260892be6632f6486a9e4a88d53ccbc5ee6ea58a5c96a607ca9ec6793de473178a7c435259790d9d9258e84c64b2f6483567697c9c97a3f317893b7badd3703))
(k 8 14 0x4193645c0c7b83dd070b1ee6b22e26a92267b84595e48ccd2744cf7113a08f788c3c98b251e15e45cc50924f197f84dc9c15e45d2627150f27b92319057a2cf225c8b05d85abe273178af42530f4651a4b8ff5091d3fd095a8ff0a192c4d317888f3fc84a7e4651e7fa5c2963216e791ff334be2a089ade63159fbc57a4247f89584ad412a8d84c8c2d49ba62ff356131912a5b94e25c92a627f0b792cfc92a7e8f8992916f31465fe247294642dca989c948997a4acc55ef18b83064e8ec3c444b193a62234b116b2f84cdc4a51d8791d4256a8f16a4750916349212954bb549289b98bc606bb)))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 118 (by decide) [] [107, 119, 101] (by decide) OMA.W315FirstRed.r_bits118 OMA.W315FirstRed.b_bits118
      OMA.W315FirstRed.closed118 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
