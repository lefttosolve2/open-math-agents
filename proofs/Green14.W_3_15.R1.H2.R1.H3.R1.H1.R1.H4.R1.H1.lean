import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1.H1`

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

def rootR112 : Nat := 0x11020000000000000000000000000
def rootB112 : Nat := 0x200000000000000000000000000e000000000000000000000000000

lemma r_bits112 : ∀ x : Fin 218, Bit rootR112 x.val → x.val = 108 ∨ x.val = 112 ∨ x.val ∈ ([101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits112 : ∀ x : Fin 218, Bit rootB112 x.val → (108 < x.val ∧ x.val < 112) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed112 : ClosedState 218 (rootR112, rootB112) :=
(br 119
(br 102
(br 95
(br 80
(br 73
(k 7 11 0x4d48d98e6d26231e7e9189fa1a87c749f9a9548ea0243d1d426aa474ed1db23929255161a651fe2a846d765725c919fe4fe16c7369252661b151157fa164d4c78786f18e8b8085f1ec2e8ca9786b5451c8b9cc36b1e1e95)
(br 79
(k 6 9 0x3c43d8ded52343b4f7271d60858691945d157fd4d76632128d9160892acd4849fe8522e4ddff155d92e43c8abfdd6e3)
(br 67
(k 6 10 0x25caf19c7da2c91a4e22e85d0c8aa4f235790b23a80c8d8e40486c8c86a2aff7598c42686999177d91b45ea67318e8d9fe25c8ebae1a4d493c761245d0922e02e3)
(k 7 10 0x37c7437c0427e7d4b95e3ed167b12e28d123d8553f83f8f6e3878971fc6aa2d5a2161ee1a3fe2b532167fa8c8487b869173fe2ae35da64195315550b8e86f45ced1aafb0bb37c2c338de578bb45bfe3245c18e6f518c71da674d8993b55f0b2aa5dbfe2a4cc6abec918ff83a2c57883d151545c5e028d))))
(br 86
(br 134
(k 7 10 0x27e9727e96a44579234b88b48a1c27e1d553334b875ccd22b7045a0ca30df33839f20c3254cdd69f21622e46236f9212970ee5192f3f349274b51b06ac2cef3f1aa8b48a4c2bdaa1272748e6a2466918455aa923246eb0ab3511b15ea24d692b09d44fcead59685bd2c5d9166f12f92d85e299)
(k 7 13 0x10743de284d2491a1e48c91c941ee5e9da473383890c944acce1638c93bfe1242c37c1c48c6acce0e8b1fe5bc24b35516e7f91d4961621e8da65177c8499fe95494499fe505c7351268596e7fd56134306ac852583a1e85887d549eb55f225f25849f44b8ff08b96b54f14c857a3642d239994c7598c99a368b9cd0e217211aa494db011fe42de28d86d097448e3356ac6449dff0910f96a428dbe526fb))
(br 84
(k 7 10 0xe331e171522445d2318f0b3fe2a9528a8a90baac0486955929552173f8a8719ff152ab0d4aa648a91209b45455558084ce5a758687d92a7c44a4a154751943a8cb558083ae6691266972aa9924699a2e1ab7)
(br 74
(k 7 10 0x354c70c7171aa58d8e31c2c555f24353222a674651aff22a8ca1a931fe41c7fa4e75c36a23fd0742cce434ff4a636466129f21e10f4c98e1612741cfb8ca34997f84c525859f21660e2661b471fe859f27dce50eaf)
(k 7 11 0x929530872f4742cb56670d21a434a6498ff40492c35c69f06386a966028d3788b3ec7c9c492a1a7d498592244947ca2ad5869f53ea30f135485c5485a1225b0b425465bc94fa18e2edff151fed518e42de28788b2bed64745bc3e7e4d5155dcc47d9093ec3fc3e5a78c951221e97246eb13fa3875aa84d4fa8c8591742c8adc53e2629f97aee1a99)))))
(br 125
(br 87
(br 121
(k 5 7 0x12524b170a527b458bbe4a29fe45d233fd1a2172d4954b010ff9089d0f6a68bb52bfe4e2064b09)
(k 7 9 0x1231128c9da732b276a469913715b4539a943e44ac6491c051a13745df2734c8f92a6a524e45c8caeff14314b33266978593f14a86c9e46295012173943e2e7b21a7f89bcce1645c62a4b0b14242d174ac667247caac348fc5c1ceb654d233e63eff26621ab328e7f0b5684094b1b2670b0598dc8c46e4648ca593bfe0287))
(br 93
(k 7 10 0x759666f11a4c8a3294ee1e240a8cb31065995d2f0b09ba64fe142814b8b147bcc465423ad624c919264b147bfc2b4f986a321419bc25e606db9c9dfe0da86c643b93f53d2f210e6bbc96162cc569624dd1b529dc405254092786a5e2e93)
(br 89
(br 67
(br 86
(k 6 9 0x4248491742e8a73146458e68b89191c6c496022549fc2c93c5c8bcd632d513f85bc428c973483f9bca324c973882acd4d51f492a8a655085d0e735195230d)
(k 7 11 0x8c9d546b123249519a39e62041ab192c9e4a0a2602a523219422dab19a386512e3391b418e2354b3199c90979a54494d580884bccca1cd391256ac0632a11f25153d80a1a43452945554cb6146c4a8a2c8c933b4cb398c84acf48d9e28908f5292b1928e868eb46e2e859964a91))
(k 7 9 0x10b4ec378ae588eb49d1c379e649cdc202d53cd2f3d88095d233cd4749c9c46c8cbad2649de61e4758f2891d7191d6658ba3c86a02404ad48c93a4a79c249197748dab190de2b5091be670b13975c5d2697))
(br 86
(br 75
(k 6 10 0x1175553f1aa42de28493f86a6479a161e685c26d62670d3cd2342eaa1470b1e28694723212f39fa1c42d0d0e234c2445c66aa1e33b5dc879fa4c9b8328db01465aaa5)
(k 7 10 0x3fdf23fd4a6f26a759f2528f92248cd1dfe8b919135589f30d0a25291d179186acfe16870ff9f93b8792343c86cddd61b4eb0da3561b239384854a73090a9636ff0cb2721a4651b7fa2eeb3b87ca1a8b0f348d173349c919437c8ff9f87319d4b1b058c8d358693f3fe328bbad0e93))
(k 6 9 0x11621248e1b273ac9da4e75c3cfe0e2508a11c6328721a4352242d0677518869dc9288bbae1a6512643d033d94a21d1775c651eb1)))))
(br 120
(br 146
(k 7 11 0x1d69f2dc2ccad15a9f93cec439662b5d698c7498cbc5885b95e589968e143518e8b74bcb11ed1d56c8c758ad3ad2650c9fccc49a8eeb5b8af1264c936b791c3c166819d89f2b65e1423e8eb0cea322d5a3ad664ed2b57a7e8e11b48a1c3d91b43ab4348993dabc26ca33794d43ac646264166eb3566621a44112b38c848b54eba28998e6eb97ab56f07)
(br 76
(k 6 8 0x1aa4acf42561643d0b5d90f40d6f3101bdff3d6a90b96887a167cd563aad0b7266ad968b79890a21e4da66b707b71a866a0de9192149ab52b0d)
(br 69
(k 7 11 0xad4fd1c1224aacc9eab50f2323262897c8459ca42cc7baa8d59ec755ab7048b142dc5b92e9f9ed8aad9182b646870ad91a4c56a7c3b88ea74e21dd0a0f67118a9156ade670d10d0ba26759354dead97a762072f4ec46529b591943677335b8ad18a3155a338b32b5ab451223155b3d1222dc871ed5b0d91c1c6a92a509071ab2d1aa47e7a40eab21568a31ac91a0651a842b4ea4ad7632ff)
(k 7 13 0xb163a4c58a1c5897656a7c465226287340d0f56adc42d2a43d8a11b8fc2d0f0898f967035684fb14868c585a844f90d41ca2c2c85b55424e49f23291a16d54aacc464c543522b721a4741e5ab1943542b12929088dc352615451c6daa25e9da470d96ab6666f21627e0e58955103a4ca55a1aaad2ec5687fa47216ac0c4f890b555a35563079e8ad0ad62c2e5a2143aab61a7d))))
(br 135
(br 91
(br 75
(k 6 10 0x849532927679b1c3d9558ec343eb54628c58aa123560245c4d5ab338c9431332386da431d0d07d6aa1b6b45e66a19011330d14b199d9e64b)
(k 7 12 0x62a628cc7454c545698a6acb4435198d8a92465a48d03247634b51ba09bc136678a8a92b65a7d20e1337994cee4748abcc4dc8cc2296332523621af996a644489983842ab4499124cb15f20e6ad404504e6c54654b0922a0a5a0c244d54a4d532f962894c264a244356c63569aa5276021d67726c4d9033bac41a8eb3ba744da0e36a661a27c4793649ac44d512a526a8ba763279))
(br 87
(k 7 11 0x3550d0c3250a186a644d92a4dc3db1d1a1064b8972564aa58489512a8d15a9723a38cc78aa85330b08095a50b542b6870d3d89511ea1234c7172122548d040c2e1283a1889204a10ee8d13a3548130a0c2362e539992526429612455330b71a7c2363a8a8d58b83691f152348aa54ad1351c66d255558aa853214aad14a9aa8452b1612224a52544c8a52052a970a527d2a7920e0fe4ccf6d593a864af3)
(br 93
(br 79
(k 6 9 0x1f4409c6c546c86925408f371871b14a584a5c2964a3e8a58083eac499869e49288f8a9178682a8fa933ce5a28679da4999e72784a364254726a9bc5dc6a1)
(k 7 11 0x50c63ccc2127f2b8814b90d2131963cec9b8ad2629b0de848732047992a94ee24d292052e0895291950a4c4c91549899c954a9b63c2c5696206f71a851e0ad86a4ca78a53db8d2f17047a858e284ad4952e2b438c9ab1e2aa19692938cf93c89711dad8813fa8612f3))
(br 88
(k 7 9 0x4552513a86c8c8aa4af324a495e6771c622aa10f250c95e68f0771bcce2648a9f5091e691c94496470d3f90d1234ee1a7121a7d09dc64daa163a4c1fe124e81aa7f929f4f20ce3cd1c3386ac54f24d6136910d3e90d3c8a584c9d429f)
(k 7 12 0x4ea5c6f10149471cfc9d4bc2c50a4a2752ef312a5091b48d3321b3b1434f379322844494c9592a4c0d5435f251dd67f0da93a852609da3bac4e93584889968d5a09fc3ea1a1fc8b99dc61f5aa434d593a853e135295c64050d919ec4ca12f324c21b233d9e62a5262753f69126274a1b5616274d5799dc25ad5212a53d8f32953e2468b9e72d1329d22e4a5e70949c9d2ead)))))
(br 140
(br 80
(br 55
(k 7 12 0x4dd29434d54bccc4f9271b0d54fc0c499aaa3042a7e0623c42a7dd613f033f8ff45d072351624c919fe836387fa2e8f35420d0ac751ac47592e638568ce651cd0d0731e6663ae2ed5080cce4642616c7b489551acc84a0645dfe31e1623ca50e3528aa38d0a9f2589b98eff28e2763991e6e4b98f0b1c699c5ed2214935189ba2e63c2c45682455da8bbfd1abb)
(k 7 11 0x2cc42aec51a1c21d665da5c8b90e25e8b92d3e27cb17f833ced2f45c20c41b8d5e20d76ff52812e4b4f8ad43cd42b4bb4fbfc2ccce5d98e38d2ea522c2440dfe3fd4a26a52c5cff3d8851b53e3fd261233fce28724d462bd0312357c1c31d155d8e348d5eff46a2c45d6245d7626b1b4f8870f6af236b127e0e2ec9d13e5dc6e1624ca312751d4a4fabc1b62a20c9f52aedfeed))
(br 70
(k 6 9 0x8f22dff451ff5510b24d8e28dff150c7aa91e6512f45d4a81830a4c329bced11232a961628c9f112a57faec9d87b9192327dda8b91748e0229a6aa544e52aed8589545c2ab394abb5feaf)
(br 75
(k 7 11 0x3b53e9521680a94859358b9da18f0b4993e354859949f4e8d54350942c7693a6aa7d2ab313e25e8bc050b52aec83a12354458094a48d17032ccd670743522b71aa294d58f86f0deb383852c5c8f9666f8584ed0baaa76124b491a2c4ea525dc5c2ee2e45d262dc939dc261aad)
(br 91
(k 6 9 0x19445b549f0655d90963a4c8688da066558a4491a0e48e3e22d078688b59ab4355163555e3b5fe13b54e362a6a6c7dfe898485980823657919fe6aa2c7fc2606a5)
(br 88
(k 6 10 0x6a9d63acc7498c791ccca38639be47031252435511b7699cd5918eb354ed4fc1c0655994a1958e939dc242aa1bcce9b08733a945da4cca4e9ab0b083ab51641e12454aa995daff)
(k 7 9 0x27ced1aa9513e84a02113092aaa3bb5fe1472cbb616a503bc2d4abb09f4e8c72070b27c84a4ca392383a0685b552a0de4fc1c9dc2501121a3c2d4ab3123859097f8a53fcd58386a94a75a7e3e3ac3acd54fc1e1a24e9321c28ed530a7d66ad))))))
(br 80
(br 145
(k 7 11 0x4951b83a06b31fe79abcaa8af18f1b92876c6e0e27420e6fa4b542ce9298a1c37b1e071d057a54a9aa8c72be4b152163d9325893340daaa3832926b3488a322c57a663a0c694a1c579ec1fe4a6a9f40fa9d3fd0e8b12e3fd466f12e57a655b0d06aa4c6290d92a1ca55691b31d1518ea524a8aa4e1ee0e56b55661ec872343fcd546a2d5f01)
(br 155
(br 132
(k 7 10 0x20eff42c979feaaab42b8de216c720526bb16223d4a1fc85b1d272b1173791710276c2c45caa32acd0e204b31b5271d04baed322ed0a40c672568e9b55a12e579b4224e35d91d579ac5d9158199ea6505154aca0a573b15a3f92681bfe4e9f09aaee2e10232d54c58e896c5c62c746397725a989f24ab10fe2ba82494cab31262b8894faee4ef3)
(k 7 11 0x83c941b53214599cfd1b3792576857a648d9bc8dbb60f1d0872be2e20cb338d3e0ed33a5e19ea69f8188718e589f45da64ed25a2a44daed1a12a38ed73f519bc1b5321cddaaf85876abc8b932c57fc548b86f21c939282646f85ccc8a9d651c9536106b1264519bc2c46f59a1c2be66818339f46f59a7e0e10e4f9f4990b3519bd5b0d))
(br 134
(k 5 7 0x2cc4b8debb15e5da6c57976e310e9392f42d174b89f24c8b86f32b556627cff45dd6ad)
(k 7 11 0xaac543793116437aa62a4942064abb24aaf76c2c2064a8a93b23ef311f46d4b2f22aff45899c7c7198f0b46ca7bfcdf010c51148ab8c12f49799950e4f9010ca49dc624a8185bcd2b52840a4c8a9129f45c4491549b1c4988a628ca9724e22ee34b8ff42c4b8df2f63a95761bc933fc22cd41ceb697a955a24a32a0452b1d6709))))
(br 75
(br 145
(k 7 10 0x2be7af325aad18e6a91d62c540f36acf5f23b63a0f632cf51d90c1c5995e266b3132af928af6291d4955b0b1169293226563029c9526b307535666b748848ccc48c94998e93322f2706f999324942d2658ecccf73f56c342756e5789d2ccaf0fa1f4ea32aa6aa31c81274d52bc9ea4a8689d96a2ab73c86aab4434d599adc719aa6f1aa454d59e91a8b15a54c967e164c52b54b01)
(br 133
(k 6 10 0x112328fab30fa628cabb2525d9334267ead2022a61a202869d4d55690d166569bc8162df4153153e87d92832accaf132bb86844902b321abb62884d55251769fc355b5924a425634058a56a94ed)
(k 7 11 0x25e8e92f12552bcca99539292f0fb5399ade3f010a53b63e5b862acc52aecad11256a7e7615380adc4c94abb2b65e4949d294529254d4a593ab5e7091094d4b7a99092b32524a9f9d89aab4b797c3479a62294d55685db1452ab6122b44c89356aee1b17)))
(k 5 9 0x22495404b1054c563e98845dff15117355f3314a83298e871ec8b1e717628d520e8b45e02af))))))))
(br 118
(br 95
(br 86
(br 153
(k 7 11 0x26a1eccf21d2a21dcab91422e632114950e61951657966530704ac65730b10b33c499ce6e94c244597620e4ba4cb724e39b3c9e1821d5534ba7cb70ea45e0e9317651884a4ce6cfab893126bb2bc21e468b09321d0a24cb721e8a973288ba0e5bcec4fd55348b99390e970ea8e9ca41d27aa9cc45e765364ebb1421651a4cabcf70d)
(k 7 12 0x27f1927e92a330709791c344a4ab7d860bec60aec91abdfe3ec9fc2c5792f2386c8458d062ed264de162ec50a8e562ec5195e89306870905cb3c678971cd273b03f946631ed7323838498e6cf155a1ca49daae12465f62bd210bb3389557c649a8af1cca3aac25fe0cf4b92a41c85469cc33d2a8319e5d8e63952e93182fb1761768d6087328c8567d0ca48f61ed5e4b89351c8e1b27))
(br 80
(br 132
(k 6 9 0x9f86c540f6bb49e8623b0d0c93d9ce6651a1441d159592725d9295127498a395849c9e8609f21c7b42c3666e5)
(br 138
(k 6 8 0x4bd4745c97a2f3348c2e5462bc45cac9f0935c92f1275339b9667071464f976ff12e518994755e18ca325a9fa4d770b)
(br 147
(k 6 11 0x12a4bdca92c642ca858cbfc5563a39632151a9a047392c1c1ee8629a7b9981b4975d93e7919e4f99c4b8753dabc1ecda52e4a42b96a612e57b245594d49b949f0d)
(k 7 12 0x12f41c25e470d0bb8b919232bb7f89fa5c9f8ca92aee172d2ae1cc87a3945554b2828d02399d6aa214aa9cdcb1919e518c9398979cdcb258384a90b190a340c961628c98a0e7312a2c725264ea9708b1466790e3a8509785a2e17c9b67aec5188ba5e92c1c8b9ece65d891a765f2469b1cc8742b961b33))))
(br 92
(br 114
(k 5 6 0x4f89f3a92b1908aa56623ec1c26ea23a8fa13b3cd352b0d)
(k 7 11 0xa38bbfc1d6228bbec578a36393f27d2e1824ba35770b086d1483a1af54688ea0ea31469f3a81d5f7194344fa73074452b2709f3a833ce52a4c60e2bc4fa8c9709746aee160bb7aa3495123ba9d61b3309f988d62ecaf13f0726250d311aa726d262b0899c1eba590a5cc5830d4689f13f0d3e84e646671469f052e62aa9e62228caf9c9d52b15))
(br 88
(k 7 10 0xbb3d431d0d5da4c5da7c638af22cbb10e4558e4555e45576658688b1565798e45c747f9173fca1c2e2abb7aa345d88b89b22a9332aee1a22abb7f8bb10a8aa0c429ea9288b8a90b3fd7693639f41568357820f399199c86a121ff558a95583a0d8e95)
(k 7 9 0x21a7d1fe4b99e8d2dc848feab10b7a865869192167fbd425cb22429932c351aaf21a32442dea991153961a8d57842d0d63a148a810e8f272465264ee586a35561fe3ed0b92a247f90d3fc85b1d327d1fe3fd0b638e50c7859ff15448e586a3546c1)))))
(br 125
(br 140
(br 88
(k 6 9 0xbb0af2edff1715e27e935db5c6b92733093438bb5bdaf1b15e4e83da751b4292a10aa6a4c8328caf52a4b27)
(br 86
(k 6 10 0x9993349c86a6a72c6e7aa5a1c45d2e9f86724e668d91719c9393a549192f9f88735e369389f2169399a8ca693b86867b5e3627ed749d564d4459ec2bd3f9aa245db3c5790e51a95ff21)
(br 92
(k 6 9 0x12327c96a670b05db5e3693a2e49c52b5c59881519d452aec1d53e52b965b2f15e678a36b9170999ed4af333d2e35d271472d1e65989751c5d3e2949514ad70af599335ad4675146a3a2ee53cd0f4b)
(k 7 12 0x7315339c6c4e899a36a399d174a88d94252a2d0e08b984dea5518953949092a9d4bacca591a3949c87b21e96654e892c844f9ae799cb3d1e61ee2e7fd2c6b9e621c43bce96909954a1fe3962e21de74b50815d2ef32ae3fcf39399c9cc5d2aaf14a15ccf27ca30752344f92ea596cbd42bb))))
(br 134
(br 86
(k 7 10 0x579472324694ccc0f62554588a1e4628e2759e8794c0c25f3745ca5a1d6627d8210a9521d9f1b14621c9f4bd2e4bd5922e91d44f660c9c25dca19e9325d0a5950b2c4ca25ccf214e50cf25cd2214e22cd151a13e4cc949508b4a9659321)
(k 7 11 0x2c460992589c44bd2e5589712e951163f92e875989513292a1d5e126bb588b312f52d668717681ac6c2651764849d2555e1564fc84a36084f9ae5dc949524e5d8796ba14609226b97665589dc0bb72a65665595e156650fae560962116b315e45ac52b3d))
(br 136
(k 6 11 0xf6a514a0d73cd5ea59ea242bcbb032abde66b9772152c944949ec6d5e9514a4a84f946751033da9481a54a64492d5b421e075532ae42c92a0cf43ca44f52a43c8c4acbe060ab3da346549642ad)
(br 144
(k 7 10 0x855d8c94a864a74ff19295a790314a64accaf1cac144cc4528af3040f2f357a95123244595eb14acf42ed4a6096214a55a2617250a524889458329572312ecf818ab8f67319448d5eff057579162c48d5dc6e2e14b0b09732cdcab18267c6e4aad)
(k 7 9 0x2e53d12a2ee8b274b0b950ead0b32e49eab50e4f64e2e44aab5af1b1461e7494f696584ad4c419e9510ee556cf6364bc60d2456cf64f1715a14252abc50aee5a2b64e2cc51942bb1262b99ead1762cd229f2c63615e5dcb42b4e640cce1725)))))
(br 100
(br 74
(k 7 11 0x9f05983a1a8da4c818cf8da143d90d679129d1128b212554e6554388953f86890a3248517869a53a9710e678cf938909dc86a62448f6870e6cf8190b26286a3f034baac4e4fe46c6bc35161538c93b9e8a9c5ccf86a0e85c6ce62044393f2927e27e670d2a2204ab9fc2c5593d464e256c252e4843950e6793e97873bbca43f92342d2e10ecf45c3606b3)
(br 144
(k 6 8 0x5b93557a745b9ca929f44955e26eb72ae0646c9bc0cab2bdfe8905d9f5ca4685b95e609953b0d11a40d1240e6a40d191fe33d1f8193d0a24e4b89399e554cc364aad)
(br 67
(br 129
(k 6 10 0x23a9911d4291d72a848e8652aacf07d97b961a9d0e5508750912860ee513265869eab31420ca9d869eaab0599499e50c8ed253508b3049da48f594c365ead)
(k 7 10 0xaf13a578af79c9c2aa9d8ca4a4be5333123578729cd6e3d448b95671b0f55788c9eaaf93856956f58dbfc558ca4e87521410b4b8cb95422aa5924e8dcd55b0927e396960f6af1562874b57c8e4e25c4bacc25e754bab441e2e91abe6615aaca5e7315a55c9c2ce2e9788d91d2e370d))
(k 7 10 0x24489086a5d661fe995d9f48d24a41cab7a81ed36af2ac4c5364960eb78683956e7d15e8d9e9e48690d9295d2baa2c35ea21b3320e1f61a9719e41d0d99867c3636730ad45872c352e09d4dc34f3035b8194a12b61a8b09f2dd230307ac34fa4a4ea49499a06f511240d0d3eb94ba9759925464468e51367d16e654cc342dcca45e320ca86d15252ea85772f))))
(br 85
(br 129
(br 145
(k 6 10 0xfe428c73c93af30b186942911114367e1953aad27ae514a588e55c8a321d421dc90a5d5a510e52b47995a5b28d0e28d313b8f339490ab45c942513f9312558f6f)
(k 7 13 0x25c572344ba7c284892b53e4a51a1ea449429d1ea72a3494a22a5aca1c5290d46cf44552959967a1852b1c88a168fa5eb250a54a39e64f8a52b44495ac146c8442c2b50f1f485662b490bd5820ee4dc34f52e43fa862ab114a1e43cac490b05ea07972a948d915608f28d5c8469fca3162855087911572d9c90d4495a852a27b1b24e8f91fa1c2458946a1c740b28560c855b41))
(br 133
(k 7 10 0xe52b4aca545051956c84588394ad9fa4d0e35c275af2139c6c4b5e646c8aa4b414a91b4e45c9392c9421dd2b1558852a4a892544e8d752c6642af12515b194b6ae0ada1c6c285ca56cfd0e1ca56cfd2ea31255290d224e5518396329d0e635e4692885494658ca96421158c994456327122af558850e2b3149446d3992c8c98835e2aa51e64b4123e598e549c652ac7)
(br 127
(br 141
(k 6 9 0x28428daea51395798e20dae9510e4a8fe51ab48c8c795921256721fd5a28dae8d22a144938c88cce4ad35e46b12864c4c112b1535d469f)
(k 7 12 0x771e6870469633bb1939918f52c4ad285e67f1274182563e93c24a5962555474e5414ac568645527245399188a8a18cc9c254a59391910e958ac7de6af12a86a1224e6bc665615b27162d791a8ca184ec65e64650d256461226ba946ba568212779a9491c35154688aa5435e1b2309d2f9399dc6562c7))
(br 132
(k 7 10 0xd72324652ac704ad0d5e2aa9563c7c50d4ba992108952cf4b118e4ba544bab67612aad0971fd5b4914335d5b3d05f2869b1979c9c15b3b58a3a056ced2b3da08599ae7313da9a82589442b682244ad58a4e331b)
(br 134
(k 7 10 0xb150d15126568e52b5821cd9e53490a4e3233e872708e9cd9e4743f90ab107f67a346b9ca799d8ad0a3a9b5ce51ca938cc6c22ad715a979f8b163a4e2e4ad1ca8aa8c58b1c58a232711b1b2892723a1ddcaaf147469221edca8e8a3a0c9158b1e8618e2352e8acfc438b163a2b1b1218e8c728d1a5343ba8c6b922c758c9d2723)
(k 6 9 0x48d4b0b92546b9ec5cc7646af0a5454e5485124a92125656c72325c95a49452c644bae4ada5a422cf554648cc952b27))))))
(br 80
(br 140
(br 165
(k 7 12 0x20c9123693ab456b96468727c39636b724e72c5c439534f846d0e6bacc4be6e2cca38daed9e25e7302ecd553394e71b5b893a744b977377985d9472b39496a6af38bc2467a467995551cad1475050ee512e2c55ef328a2f0716e2b4b13f916254732c651ee68322b2322e9388796a2af35788b8a5969e47314a58a0c294f245562f35d8bb2bcb111a1d55acf21d46ff)
(k 7 10 0x67cd5ff1b23641e668ac8c51851a166610651dbe361ff1b4257613e499fc7fa2ca31e62669bb5e164ddfebb8a89989f35e3685236bb107a99fe798d791c56eab1042a2aa32ee7e4d54d8d8bb162a3938518b73997617679d252f33213278b90b2dc25e16b308d295fe1469785aee5b2f))
(br 150
(k 6 9 0x1e6af0ea32aeca510e51d545196e0f33294b4b147155791746d155dbfc5192e1fc21e7e9728d66455255792528d770b)
(br 145
(k 7 12 0x10d10d4bcbc46d254a60e859357f84750e4f3fe1aa312e25e523963612f3346e160e543d2c72a5e1a4362a25ccf091679151d54615b0d72a1e06b3127137033f915458f34750b43472c1d2e4543aa2a72a1d46b921a49e0e49d155190708728d1b0da5abc8191b92832c74519273fab61a4962ab1)
(br 88
(k 6 9 0x6ba3a99abc8490b1b1fe1fc41abe0f27125858b38686529612bb24e41e1b0309f81835e171b13f033f9250da1e48d9b537314257620d5f15)
(k 7 10 0x13f24a858e584ccc72c6c79c9c5c8b939567030cf5d95e43531494575b886aec528c6af22ab94f8f3084bcd2e2b47557a7c3fd5e8d43d2c8189f86a2a4b84ba06652528a87f25e4b07599093fd0b2528a8e592c1d5e951e642ce510d45697095d83f976b38d9290b356a0f0d12e27ce55989120e43b956e5dc56072f)))))
(br 75
(br 145
(br 92
(k 7 11 0x12a42dca872948582b53943c760655545256226512a529ca396162942b4e594a3a8781d041caa53590335ce53c8a290b40eaa6513a56bd4799aea524e9fa06a5b950e20f271e656ccd034a9ec0f32f468e5529460f59c867b0d9c9ca2d2b15)
(k 7 9 0x329ea932428691221c7b7a92a4f521216f51022ba554aaf0729f6620a372c2e4a216811669d7a846a4423546e586b044392a9092115c15d2a93c1c514e543c0e5240c9327e8710e9092a7b4e8871469314b43a42484950991453a879f9ee1aad))
(k 7 12 0x494b94243a8fa4e94a1f44dcc75da964a2cd2f18ea37a8e51672f14aa35cc2c859e627cf3a58e511333296f35b921255662228593d485e66521642de69552843b5cb310ee51cc49e0f2922e9793542e429d24245ccf4a9218585d0ea871ea4292f0cf1d8e7573aa8c8593b2ab0b339298ba56670d568938a32552f99c344f94a8a9cb070a5266952ce0ef30959986b9cb2d97c2d7319))
(br 140
(br 70
(br 88
(k 7 9 0x24e5d50b2318e8d91b126c742a722773f2428da95770b15a48e72798a55d9232946d256364e4850fe4795f3b1265197e4eff10a556721fea324e4f071461950a486721fcc728c4e61679abcbe1e62aac791bfd1715)
(k 6 9 0xe544d2cb094b88a9432aec4e52a4454a13e7f31c26c9f8aa2c6793652aee5e2ec5da6c1d50e3cd2aaf26622de69fa5ae4296af22d0e22caa91f52912af4a8d71fe3fd27838ff67c3546ad))
(br 88
(k 7 10 0x1169509527c938da1414a6724e36236a55d8a5579948da4e8a94a10ba6aa71b42a3c1e51b4988715e84bccff24d2ac702fa0e52ccca6c6d0a255552468dbfd079c8c735ca31395794717a585f4ee4e9d)
(k 7 11 0x9333ca68f64fc844eccf3d93f4b09f90a96b32424a94b8d91748c4fc6d0b5189e879a5872d2d533987fd055333c6d6e1e684cf44547385c843fd3e274ff3dd2d5e28d2119576a52365785991f28abe9621b3321b271271b15f4b4a8b34364211b83a2eb310e4fc3546ad)))
(k 7 13 0xc71164e88fa1a8b03a8b28b19d0f03116338f24ab1d36b90ce254fe21d16ad22a8693681898c1cff43498a1b1b3f886c54164ad19d0f034591d45442a2a2151549c358eb11157f8e54558e39512454e58687f9aef522b0d589614349092786bfd5aa315a4a9ea2aa871ee0e254f5555fe21c589ee1a2e483a22ad0ada29cb0d15a436969cbd47a3d44454a7aa24950ff4aab4c215d0d1394aae62aaf))))))))
(br 86
(br 95
(br 134
(br 153
(br 61
(k 7 12 0x10e5bbac9d9d643a2c4bce616e8b0b2308d2979d845addd620f235793b4bd2393d544388b25e6784991c535ba5e762ddd621d5f3f13e4590e33c49c5cb73985ba2c608c99aa5e76424c13964e1aa46c8cc957ca44b8cf2666a3791749d26bb)
(k 7 11 0x25c4c8339d5464d5233252ecf1d6458972769383722dd6859a841a5c8b64a7c45845d1c25d9f3519ec915e4b91723328eb48d22871575197620f0bb18c133ce61176088d27cb183a2e7622d0e6f097439533984252e831cc5ca2e761cc8e9628b75adc0bf2309f074590722e679cc1dea284c9d4633d7606d1d66b2d10f3f2468ba2c28a658ec252e93))
(br 125
(k 6 9 0x1fe33e7610f2d46ea67310a5d8bb45875d1ccf2ece74313e55a8c5d94712f3b87a3612e879f86d25e4e930871266790e979fa3612e8751dd610e7f12e51a4e4f23)
(br 132
(k 7 12 0x67c9d561fcbb33cc90ae679776341867c9c8e8d241cf9879cc8b1f2bb1ca369161a6c69749cec9da5e08b9da4e7e24d771b23646d171928e9623dc9e76e30875790a3fede2dcff45dc61ed7649d3f22e973e52743)
(br 139
(k 6 9 0x123a3d2d1b24650dc625c7349c3c609c649891a8c48e529767c9c2969dcb5f21194b50b4de8a8d6092d46d9ebb)
(br 146
(k 7 13 0x2de76eb1824f80e77788d0d9e33c50d0e4fbae8e1834738e5e0c13faac25506cf0834ba7c2ec979f9ca96a4e772704fbae8f0f19e24cbba9871a7ccf2dd3f2ee771b049aee5a2ee370b0871ed2e57843d2c5bec33f968878d83baacaf878b712e42a1c4fd0e5b9edd723)
(k 7 11 0x20e4b5ff3b4bc2de967589da4cb7878eb2de7f231d6579161847513b4bd2330a2c7f8249d46191abeaa4b496bd57623b2f4b4319c62ed27270873f8d51ed2e5789545c8e7e12ef50fe4bb5449cfe4b97735091c9cfe5d9544ee429790f91a2ed699))))))
(br 125
(k 7 10 0x88cbc67c5c99a1f2919e91849be62f1b1461263f9b64eab126a3a1e25c4fbae22f12462bc578b91b0e73345c5ca3723438a39351be66b915d3e233290718cae48ba471b4988dc8c8da1e7328d56e5087be4cf39849c3c91c9cfe3fc88a368745c45e73234583ba2e4664e892368bbe54645c92a5b0b0e5919331266d9ac6478c452ed5)
(br 80
(br 146
(k 7 11 0x51a4667c2c48ca324c738d8e55592324f3506f4492332b95ab010da4bdca146ab4be7e4bdd62369328d9f09073319161161fcfad5ae92748c2bea66328c8a134399271b0b797bc4da48c7328d521cc4993f1b1163e8ded572c1c85917a1a464e483cfd2d1271ba988da4d9e0fe932ad46f9)
(k 7 10 0x49c3c8511b38e133520e1948584d1483a13190de4cceb459560a937d1491a16360df454d491a15c7011265ba4643d3385887a4e651ce0e4dd2907387a4eab21693b8e135525a42c93c1e3a1466f20e8b8c9195151d21f358091b21f3521e52e2f2d7cb54355163551b378d546c6ac8c99899b5646505238d9bc83a361bdab17808b724ca2c5c378971cd6f2f26e49d568dcd612e5))
(br 62
(br 122
(k 7 10 0x52d1b0f94991b5b8b71aa8da4e76354e38b82fa4ee324ad591c3c25b0f7190f6a92d12624d2f3f788a307749a46370b1aa8d891b54f1908f11416a9e3799292707328cb213e43549173324b1b94c1c96907908a7ca636ff)
(br 146
(k 6 9 0x12d46d0f192505aa326521fd2f7889346ca0b544ecfe28d3397bc6f2114e5354395aa2767f2672f78d26ab07096c44c18786f4a4bb8dc2c498970da7ca4cca396523263642dc709)
(k 7 12 0x14923683a1e43e9285111276932dd238784bccc24d2f0f0a925d72718165269778cfe1643d274fc87a4f29839290b2e384d543fd079088bcf5f21e28b4fd1b8887892f0b0e64b92324e4f078eb54aaa2212f8da533d55612e5)))
(br 161
(k 7 10 0x12944451c96a3ab7458f94749d88b2be46f54ca4b0f1ea1dc85928bb2bc974cc2c7f86a9c70f18267aec9199f297a86ac3c5dc6df3170c9a290a15425ceb49d928521665aa89da1632d545bcb442b264a2829309739adc51aadcb09)
(br 170
(br 44
(k 6 10 0x2ec24cd51be16394d51be0f330a3a4c49c8c3c473ada32b7879117f87fa8c8e91d95a4c7f90f6ac8c728f148472c65ab3383a2c2ac7338d224a425d93372ace34284987399adc94b3c67aadcb09)
(k 7 13 0x789c71d21687cb491abc2dd238788ea769348e0e8b246256b1a472111637c75198381be7f1d8589338c24cb745c8e1f4124625e163d422dab2108b6ac660f330bb266972be162526a93b4cde22649322ccb49073488690e6614ac660f25049c1e7642c93ced3394927559fe21693c95c709))
(k 6 9 0x45d3323b0722e84d8445df27288b21e8dc5c71a8b098ed242ec28e3a19c9794cce16878506468b4ce0e2668dc742ee823fc9348d1b211ca48e37290cf3e4979487fa34935dcb62ef5)))))))
(br 81
(br 85
(k 7 11 0x25a12e42b967f0b050c65cb0311d42c6c3960230467c6c0d28735d2323869210ee378e72d0ee4e48543c6e17250c23e4e224d43348cf508c508550b968212f0b406320ee6bcac528c54bc2c6294b2796c2442d4726e97a8e732368690d7cbfcee2174f286979cd2e181449297c94b1b0629c4af98a692c8a510af9224ef3f43843886b14ef3f0e63bc6dae126871267725e305fe919fe4efb)
(br 120
(br 127
(k 5 7 0xc23ecc68d1bc21d0b919d72d06ba346f9188d1bca7ca60ef51113e8de44443c65f6d5)
(k 7 11 0xf921a92c1c83a22434599d70321a4a64b07a3a7cac8f941e8e41ceb8887d51c839bd114fcbc19d622c51d3e49ba9ea58b13e51d9993c9288b19c9d99a443d52583d050e22c6f0de6312583a3693ca527231ea55491bd63a06f62cb4aa9237a9232ccdf1da0831483bd4fa9f1aa7a8f9aaa1c8687ac1cf9338f53563648cb31aaf9969be661ccaf21cabc348c88796b55f70b))
(br 125
(br 127
(k 6 8 0x379430905996a6b110de46c849ebe41433acb5f218a8d608584ce48d0e8d75c3425aa53ae2224e96bae1a57c75a46838c92d46df2d5)
(k 7 12 0x394d51ab1143425ceb35eda356823550d23286d1c4b94250486a3675e0d8a7f1667c92f3343cbc75a4e234399bd763e4eb4344854a75d7c8693ac549c5c35c6aa5d2637858a74b92ba818b1275230d43c8c484e626693286b186f99a964a0973790eb910e49933529cdca10e91868399bc9705999a1dab0b))
(br 80
(br 55
(k 6 9 0x48c23632e510b25042a1c9f0d11b4ce5e24e2e25af925a72a5cb3859cc86bfc4263a45c9796b8c3fd1967a469b899c2c7fc6c8cc0d0e48d2e3e4cf25e2ed5)
(k 7 10 0x86bfcb110a21ad5494fa1f51a25c8bbfc9aa4686a7425e2ed53ab3c48c7f0e584b5c973ea4c859f2869fe0eb351f24ce5e67974ff11742eb21249d38e6a435fe458487fc3486c943fe1ad521ae53e82ecbc42c5cff20240481a0f1d4e9172461a7fc8d1687))
(br 75
(k 7 11 0x109054e670d266d581b3d2f0752ec9386c5c999726a96645e1b0b1096790997859be41264fb15c7091770d8b93f176999099fa4c8ba6e5564a45e1b59444244ee266912e4e32ca96172d1261f4cf0fa6f6a88ea4c4987d37b552221c41dca9309fc050337b568323)
(k 7 10 0xcf27c9d3544f887216cf3993a48d0b20285c5daab319e212754388bcd475bfd3f0d2168390342daa355fe3fdae1bc40dfe8b20e6793775c5e1a1aee5434504ce5064e8bb548398a24253e5af5434fa4587aa1acf8bbfe468d))))))
(br 88
(br 134
(br 120
(k 7 11 0x4f96f033ac7da4b1b0eb4f9261f29f24e4a6716e3ed258d89fa4cb709dd26372533a4410e5b96d3251c9348ceb7da7424e7e49c167274867691badf619c49a473f12627f5191c6e4a7f0489de16494f5498992456ebb0ac9be5e21c91a39071dc468c61ec919fa1e463d4752156e8b)
(br 125
(k 7 10 0x13e43c0c27493a6a854f827a448543bac3ad2741a0620693b55563ac8da06870aba3a47275993b28e9bbad1b0da4d5d651d661b49d14232d451b91c9d267f1d68b8ee2675d2150343a2c3fcfe458eb1672724e7726636b5d26bb)
(k 7 12 0x46d0310e20cab27d0a46c93c9493a07093f8eb2cc424fecf5da8419c7f22d1a0faeb1071b2ac8ba748da4a7f22d43230cf27d06206672ecde1069d304bb8b903276eb2067598c4edd75513648aec1666524cfe5d90aa12ae1213e850ff30a6c91284499fe8d45c6437a2e15d4267657525919fcd74989d98422eeb4e9832710aa14f89b2856e1aa7f27e9198325425570f)))
(br 122
(k 7 12 0x48422daa4ed0c7ca4a3549d909f43fd16275671910a3f903459211fe3fdaf195da3435e1e81aac4585bc3cff10f0b9f89284381a36912423ea74475254899c6b9fc40d0e1656e8b9183f9bc7d2468b13a40c9348cfe1647d45c843ec960e16f1d1163fc8c379239087f92c1c3fc2d66f1)
(br 146
(k 7 11 0x254919fcc11aa2365d99445b55671921e4663646d2722daa1274fd1b499fc3f8d749aeccafb09f8d91721d1643c2cd9f1b16649c9cfe1fc1fcb735e132907f679f31b5da843b92742c93c2479a470f3faac9f966918498d75bcfc6b83fb5cef238789116e9e8ee8b08dced265990f919fe0ef1)
(br 106
(k 6 9 0x1f69d206878591be0e7d9fc83a1e8b132264fe20e7fd547fcf517212161fc22d432381927879031d70f78c7421df61430310e93becfe3c4b32848b8ee3c50343bed1719)
(k 7 9 0x10f1093f916a10fe81aacf11d687a0649cf140d3a43c8794581d0481c24fe213193c4759f236c3d76651095d8819fc8b9188b1069d8c8f327c3796ebb2748b87891c3d0b3e5e2751092ad2322e45a6b0fa4907157092122acee156f93ad3e45c3eaa207351e2559b63285)))))
(br 74
(br 134
(br 100
(k 7 10 0x19c730f683881a7c39a4df68ba7443cf66791b27e674986f59aa48193654cfb389252cd5226509246fb46d0f499fc10f2f5988735cf68b19e9da5e2accf19f290694f99f3b4bd0b25317ab89da2c4598238e7f2524e1c65224f43979439dc24f697)
(br 120
(k 7 11 0x873dc8d2f0fe45aba42d2faa88b2be7a9928e42ca937875a1e461bc91a2d273307b9d8919d73b4feb2a89234bc59a4675cecf99e90b27f2f057a367624c87458af3ac8e8a49c4cd034bcbeaafb28e2ac9f88a5e122872ae4620e75ced233e52725)
(br 140
(k 7 10 0xcf27c931aa499bc9a9fe13f3b49c2452c8d7583fe968d5789f8784d53b3321f294bc5c4295e13f2713eeb13eaf28aa687b2467a3ac9fb56aa979d85792f45d2f4b3a8a3a7cab24e1efb12345cff468eb23497a469743887235268b)
(br 70
(k 6 9 0x15e2a443abc97998af25e2e15ea940c9745c8c9d91794c3c27f232471b49eb240d1b888872469712e6f52e420b27b3fe52fb)
(br 125
(br 50
(k 7 11 0x5643e52f9eda452c4595e43d2f59948678ab24d0b6910e67d666a22e8a564f907b24d163adf3699e84bb3ca592f8192f48d2e93a1c4baac42a4e93aa9c424c4395649cdc5592658d2743d0ea22ac679274852375a1c43a4eaa59)
(k 6 10 0x117091156719a8559c6536711b49e2e91a5248df33d1f32f077242832e4c206f3da5cab3883da5cab2c93340c308734a52349cea83091ccc999c42766669246418ae753da5c398574baac5355))
(k 6 8 0x20693a661967e494759ab33aa9ec22e973d87f4984ecc35525d3f0f0f949636818778790f216e510fa1c252eab))))))
(br 146
(br 120
(k 6 8 0x1471d69fa4c21e8f2315e2ac931ae7b9f9234bc4fd1dd7110971dcd791c3c4f92627c9313e2226f49d9cb215e1fd273b10e57c8d6707)
(br 100
(k 7 12 0x4252f3311f4d9af0f0cf42d233f91622469429531b0eb1d6934295224ca93f90943c7dc6d166510941d0e4f88bc9c75a4ea1c452e13e1652f098fb8c0d3094baac50cd78790f46e1655437a528dace0e3ac679d61351234c65f6276a9a1625c43bae5e591d64b9a61273)
(br 85
(k 5 6 0x35c878b33e4cf8d9cc8791143d0b7281a461aad0e1297)
(br 125
(k 7 12 0x8cccd0f46c3089114893222858f34bd0b5299e972c8b324c8dbe682216971d68712ecf24e3273097106eb88a8220c8b14a394d244a5e32d5242ac8cf1454ba945cd4322367be897b690b426aa871ae3f90e0ff3746e42932c885a5c8b9d68733cd524e3265)
(k 7 9 0x1cc57b5415cd54fc7c398616a88b0af348c26519e730af30b556719088d55c6505aa4cd3f27f113293f394164f62b839c2d4130a946a91171a7e1e43c759cc528d2d50e64a4ae8593e41d0b6aace3297)))))
(br 122
(k 6 10 0x55c3c4cd664ce3640c648972cde33385897236c98bca43560638c4bd0cd78790f55891d3d1722e578fe45d0487d0d1a2470343c7fa46499670778c8410e8b81a2f19)
(br 114
(br 140
(k 6 9 0x9321e6f424498d52ca2c4593322d09aa9099ec7c1bd099d916b307f2bc9186152a5e7645d1648ca3d2d2faa9174beba1ccaf0fe578d52952f3b05746d4a498616aa2e7afb)
(k 7 10 0x4bc8c1164bb56ab07034897294c34115699aac3c24ca5a085295c939e8f315e27ea1c3d2f0baabec09946d361e12ed51ab0f266ab1109fa6a8209794a7c9304bc2ce6a5aa852d04651262167352d55f640c6bc3c4449e974a5a1a5d5709))
(k 7 10 0x25cfb87cd42bd35252fb87d5422caf8bcf446a1e8b891a5e87a075509f21c8381a373d7dc4490897c1c758979c52efb88848e430312359c1c27e8910eb311f43bac81a7e977dc467af1085abe6625c6120e5945887ccc25d5f178f84bccc4e95f17038cf60e81a2d6624f3b43c448d29d08919e97a7a694e8cf4bd3d9fa5c3b86f15d2e1267143a2df719)))))
(br 67
(br 165
(br 69
(k 7 11 0x434e5109979e63ce2e971e63fe0621b1740c88a66f34b8a387352b95431911b45dea8688bc24ff18b0d9e92f45c71c948ba3681c3622c91f28893f3e4999c707979037fbc4529662cd0343459c5cff3d903319174cde6fb12f869014342ab0d4965f11648f90ae3953a5c977869ec5cd052e494c52e462a4b11788514ff249033fe72f52068db944b9178fc351b23)
(br 75
(br 114
(k 5 8 0xf348c93a5e8b884cd49b87d92c45e64a646572a659a06436471f10191a06cf)
(k 7 13 0xf940c7aa4b0712d4963e8bc048ba4a09d9ab55f7191328b9f613a96bedaa1c6af3047d89b95ce379cb64b112d64cd253eea64b5252b64ebec4ecce5e26496c96464a62f0d25e93a2e54d179e917129598e72f9683f8aef307dbe545798451d465296a62965e731920aef37dca447e4eab1538f8a9bce4ee39292716e4fca4f92531716b7dcbc4ce6a6290a3a9353152225f3532d4e1b09))
(br 87
(k 7 11 0x122f132486815cc63d1cd1a314f543592059d14c70d50c5c86a3e26b27395424944e942c5295930910139525435421ea32c359241d11435e29926e99a3e2a67320dfe14a7320c294aeb38b92745de6fb)
(k 7 11 0x7a84d72a14789aa55a4433e7e9d055b950a156e5355223d450956e51f6d54e93c1e271c945091b0d3950a425253c478acd22212a1324f13ec50992445e220df6374ebac508f148884a1ac92853a14278892a9497c24e57da4566494167292963693c2556732a6818f54964640c18dfe8d0f62d8ff31a8446e4a819c6c94f862b2480a0e54d238d89ab2612424fb8686f6aa8566024a4562bcce393c25567f))))
(br 144
(br 75
(br 160
(k 5 10 0x8bbec49de658e46354f599c1c3290a4f5273eca1aace3629cb0926647455972e59fc2c3d51303)
(k 7 11 0x4bdf73f20e7dccc7ac0c4b4fb79a463ecaaa327dbce4e2cce325f4348dd61ea6ac1c8ea5f0d1c64ec26663d478c74d58193c40e124bd1714399a7f0b969032072f1330b788999e72f45c92c2e322074f4cd179191742c97a16e521697c3497a17257d99471a461c4649e27d9666650ca1a4727246648d552cccae40c79cfcfe3c52d19251232919f6690d232a653a7b))
(br 120
(k 6 10 0x246eb40d3f092cfe9aac8e32ce9f1b2747d92535532af11f4e92641d03a3835607074fc7dbae5e3ed037f88d3145c91af591a2ca090d3d666929f613ab73fd2324d1685)
(k 7 12 0x44abc9d1034586722caf91a340fef3849250a539c263642606ab03aeaa858384bd232acfe4ed56062146f4f4ff085294b3096284fa5f091c68dc1e4a11d4be12276666524f251274cb161ac920640ceb4f873125a09f2eb4989f24e7340ceb4e87ca4c91acc97a4624e6eeb0f3465ca86855bce4b2740cfe1cc8b9ff391268525f0345879a167310b48dca62ce4232f372a1a92c9d5efb)))
(br 158
(br 75
(br 114
(k 5 7 0x84cbd17212f31e62a6eb978eb8bbec4a633031f680a1b23)
(k 7 13 0x4ccf3968ce7d18a4ccf6710a0c9d339a9a42264a1094b4f1229c47d0f978a825d629034cd2d0fb6d505aa4652d213491197da064dcab84cd48ba130d266f932acc0f148e3a48cfb9aa1a9d12f7893f40e464365a99328c11e296ae4fa25e4b62e20ee343646c538a2c81a66939199f93349d3f32909156719e36b10778cfe4a44493a670d0c9b5c2497a473f6291f3ecf335cab38c84b154a6d))
(br 120
(k 5 10 0xd524a57622514d53ecff8f8de4512283911629b483be448897a47330defb328919f637a458b0d)
(k 7 11 0x64a2c3255f33192eb0917591a559921166f232369ca7cc7df739031612c9126fb75883a1286b248ca1afb9988321a528ff62b245bca584aac5591f33c9328bee36732129290d4690126b0918b0d6482ccc5799c63cd4339c255613a579247995e1e68ba5e65354ab48c95f72709d1168d8c8e514a3f9c709558650653f93b3525e4f87f55b948688b88b55f703)))
(br 172
(br 120
(k 5 6 0x11112e36c2c4a61624622d52168dbd40ff3f9193249d3f1bdf70d)
(br 75
(k 7 12 0x8fa172d042e6f093ee524448690921b1159c2e5a8f872c4472c36473f13748e1a45d259c90d9691f45c59cbe12eb2464b61642d177c91748c7dc96020da97cb43e65a0da73195f72584ccc79925396020ab36c947db96124b4fb48e1b27)
(br 147
(k 6 9 0x9a956918e523f35495f701079cd479b966e26b256492f3fdf61ca92bcce31534be4a7355c24758ff9b81cd4248c25562bd922642bd3335918af166919fdf70d)
(k 7 9 0x1231927da46eb080b262f33123998911928b1f6649fe361f2fb57848bedd620e3ee033319245df6eb0e580892a85f31b27ce41f70b96884b244d62e8fa12fb75909212c9212fb998869cb3721242682ab1fe80a126061ac91353952525f0dc0bee3673))))
(br 75
(k 7 11 0x4064619309799fccf24659c2c91909405e63ec7da1b23ad99f27111406461f684d4ce65147da0e3ee22d559bac8ca3a2e485b5485bc65a40507246b928a8cbed164b4b93e51960880cb491bd51d1194fe03354e929848f125b3525a78adc314753db243dc8e1b33045bee2225309445ca7a88b2aa9d324f18e8849d467a161e31d99cfc116849d5927dca61b03)
(br 69
(k 6 8 0x3ac7dccc73236324fb999339fa144ce326484f9186aacdf73911a48d553d4446aa91c3592404d5435f70320e8d891bd4a6a8b0d819339f92324b113edd6f1)
(k 7 12 0xfa7d8a1326128524443592789f69d072a850a2acf13ed220fa48d375561ac93c4fb4e93c3c53a42832536424e550a147d8b350a449e236719e2851e2911427d9e29d2dbac4ca127d8cf1f6b315b7da12ab1e242556378d8a12ccfb758fb2ae4e731e655a467d87348ce32ce36554aac34e5192f50f539646435f70110778911435f6d58193748c6a9e2818a159bedd67f)))))))
(br 144
(br 39
(br 75
(br 61
(k 7 12 0x13b1aa6792749d0c314f54e9726a9077892f1ea6acee1b33078ccd6e67886b24f197c0c83a7650c3ecb62ee30c94e9195c92735d56325c64650f6abcc7a98a274e3aa90f0d5556670d9f8711f6e543483a2ef509b389033eb56523554b23)
(k 7 11 0x15c9d096d51aaa50c9355e63546aa96466f041c34d54c86aa0d4acf05d38859bd47186f78b15120ae8b42925434d51e69195cbb24696b8cfab71ca3d4a7a4ec5396d61c6c53967e49491a06fb0a5a1c250a3cd2340cfeab07da87170e34a4d587a6723a78fb45c7a9aaa19f686c3e7614b3b48c84b3c5065317938a539487cd48521a71c25d693))
(br 85
(k 6 8 0x224449f62dc39a067707749e06cf4ca748d8d728649ade1e24ecf81a1479a061f69d24c79a4681a666e3ec931e6354e591a664e7f)
(k 7 12 0x435524e891a64fe93089529271906baecaf4c919075cecae4fceb3b8329a59f650b972d0462be526fb1360459bdeb231aaff4c8573fc3093323246771fe6f4988924c4e92340d3324d0a8b11644a656ef10b74e8b30f6af4c87745c79b5c29f232bab643666b74585b9f491b5c41de72526692c35361e33f295551f48dacc67bec8b94191b1433c4fcd33bb2c34554c5848850fec58389dc253386c7526c9)))
(br 75
(br 61
(k 7 12 0x494f5172e5314464f1999353d4c53560643dc63718a729ea24c9d184ee16e499c4a4a1a41dea435aa6107d9cce29d458d554ca438dea1950d38c85a2eb9968b778aec314f54d4d59987da1f3b42d2642cfb436462acd579886a133b49dc73f0b92c87d1dcc2a5)
(k 7 15 0xa2c64859aa9696b45c62c263b491f248cf18e9176acf491a169792342caccbdf68492f42c85b94d5516d70d1494cc94528729aa2ba35e63c4e30a29726abcc6e22cbe39a34c92061b48b91a94de1ea729aaa1c3c515cb0920f230b34a53f838f5394d587bcc515ca92c2c2e54a3d4e594c5d2643d03425290eea515f87a16316133f558830b37a86d62a24629aa929ea848f59690f729f56f41))
(k 7 11 0x2bc3255e5b8731fcfb55a742bcee418c91f678aecab3fa643ecfe5d84cc2cff23f1714347e2e4c9f6f357a3439925355523ec6106387d74419415591b271f6a90fb1f4b224b1b37bc4fe0fe8d25a3e4ca3951a39525a0bec629eaf15da4c3ecc9798c95286a9eaff0fe50d1f3ed5ef34686ba64a537854a346bb24f62a46f1f2d70d554a343b8de2666f6bbc52608ec0d8ac90ee314d59ebc56e8b)))
(br 75
(br 82
(k 6 9 0x729f47725a7292740d56232e55c9ec79a064cc576aa2c40cd5515163d5821933d23264c9612465ca45c5bc24a69f30b4465a73)
(k 7 13 0xeb07f5599f2724a8ea32849193c61b330a2b24f18e8f186c0c1930b3c4b9354de3c4b913a495e2c93d8929014263a2ccd58c93b86ccd6e48c869f7032067b2327d94d9e18a72a6481bec435439a9ca62c242ccf33fc95573f0fb398b7599e64950d39492bce123ce7e2accf3ce4e2b2cf075929ea1ee1ac921ab799864b1445b5445bd47db9607290869ca8d33df6194999670d2e65a16e62c0de2bb))
(k 6 8 0xa92ec9292578a44f6b70de3b849dae19f035ba44e6ab0629f68d5d9030c58489d7d93327559fc3b8789f6bb6b899c347aa3a86c0c99a06948a921286a07339fb256e8b))))))))
(br 98
(br 81
(br 85
(br 125
(k 6 10 0x21c859114368e772063fe363fe4e9f2364b8529664e4b4a5274ef0110d40e5e8d84a90a468f2972261613c8dd0646e505d93a2224f23869112deff24ea50695048d35c8e36d7)
(br 132
(k 5 8 0xe51cb0d0c14f9ae445ca9d0372e93a50c746b9ca2163b41112528730d7a9a5e4fc9d3b2d)
(k 7 14 0x27b4b4fe471520272a5a8ec2c908e58889f3962a24e9f394d78690b236f98e87285f49eaa3fd1549c5f3c9dc72a5c21a798087717dca41b1c4760286b5e4605f91c349793eff18f0b12f48e0227dff4f96825a7731c96a369f8abfc7c9ca8e8f98dc043b92d4752e4758f0ba0a6447452cb6022467912a4b5327738e1a165010f2e54351d0a53c8a544cb61725)))
(br 120
(k 7 10 0x959bd8e57c2c16488a2ad731d76ff1154e486a44d79187dd1dfe1f4fb4ce168708abfd07a0a161125d1f68d1fe31c97859f576931123ed2521459a461a25b0b11142d2ebb10b96a2ab93e88a9f26725caf4687fa2259bed3a9f)
(br 125
(k 7 11 0x2744cc3414a833a89f38cb445d0b9693a24c87869e44b602888910bb96a4eff86a345c93a276162471b45e022169d3fe124d421f064989791cb6234f1fe3e93a354992744e9aa7fa16a59684ccb45112679869dc394ff908ff8486b9772d888859ccd592a2440e2211b88a1a9f97848c441bd230d9189d3544c893ab89348c362e11a4faedff3d)
(k 7 11 0x4fcbc38e122448d86c5caca221bd110e35ca4cfa4451a1dc2cbd4e352c2c4750d4391d24e1231d322344ce1ab93791710e4c8df0b1324562e84bfe5aa107d6a8c16383ec054a26480a1a23a8985b1c3952d8587d8a8792167da0ae50e1bc42dca42d072c9f52622a6f08ec1d72872654235c4b25c871bc4392d0e23ec1cdec70878b88745abd1b23))))
(br 74
(br 85
(k 7 11 0x42c85b1c6ac3c445150f70d63a644b95957a222bc72c6e160a11e69a6d878f1324879e2649dc43d5ee386c94649ca878529f27739885b5ce5206a1c3d2e287214452543450e1a3ce233d57bec2864a554112af25cbb411e4c99e85d071aa993350f264cf53a126e535d0f1434bb261b09)
(br 87
(k 7 10 0x11710b8a87925ca13ee9a1e6fb9ea94aaa8222485a5df6274919c70d5087fa16fb78a1c185aa2750d4b886a5df6435421f70d78a7c918057a1c8e2af345823e2a86c3c2969cbe67a2e4ff8aa1b238b90d1fe79cf5f68d)
(br 89
(k 7 10 0x2167c9ca86a1c3c884a229f4b872a5c7920909445254486f25c84d04799ebec18f0b438834989d2369d9fc4553d3ea1a2053a974fbc441e4a24b093c6ba1164b8e711a68495e3072371112e25d1e39c267a22f4b0979d89745c8745cf44950e494fe425174bc1e1ac9)
(k 6 12 0x8d4793f0f3ec45e7a554d791885d348d87a5c4550d3952e0b6a9b1585a5c9322a4ecfe22f154352e9f8783f92345a349192345a2f0d5089f11a4bc450d7d88724c1f7113f9114ba7de2b9))))
(br 67
(br 85
(k 7 12 0x40472c2c406464b51d85b1c368c72bd2d2962247d2748e022861a0e544b1e1640430c2e37250d71ae729e73d0972ea831d0db2d44865214639754232424a88d2d5e63cb418f2d799926d528799c7372144b5131109ec9de6c14ec244466e3c5399193d8f8d70b385b9479abe7e25a3cca59e92f4ec24b18b339c364e214599fc224a564a029cabe36fb)
(br 87
(br 125
(k 7 11 0x10b26a929b458522495425291136cb48fa348491b3c53f49ec30d11247d1a4954a45d235453b212221128314dfe23e830a52bace2e4951145de74b22212311918c924441a7dfe324e523f398b909445e73d)
(k 7 11 0x489394ec5c31ca58aa2c84893c26a68b8e321359859074050d1c640c94235297289d80c5c46a2e469721a4365a2023961b2345879cb61220f0d046c04f9436468b1e672c2696a1122528974689cc8c1a6234b4e90d9290d08f4694b1720e80a1b25309010b38b89791c351623c6520ea105d9ea941a67a8e8f388a7612c920e2461a08d48c8d16f1))
(br 89
(k 7 14 0x1e6728791954a8b10b399113293d1961a913c43f81961a8b4c91112f8da2d4ac909932884a2292c744251142d1d32885cb58e86a4484a1686a3a991e88ea241f6798090d0f2c73edca64a64ba40442eb61c65e91212649093edca89368e51e4648c73563b3f0729966e6a90142d8e9911d396168094b83ae4fa97)
(br 91
(k 7 10 0x244d7084c75d61ec399171b20227ab0d2c3ba1612eb4eb2425e4b20ee5758ff40471c350963a842253d8f8934bca9c5dd62131f2a7177190123b0d13a71c249690d64c5c4bd93079990d1ea498a73f21a31cb9809e48b0c780a0e2661ae510d41dca2666580a764697)
(k 6 10 0xe384863b5e1620c85b5e4697045a7de20fe9f7d91727e8ba670b3c4858e649bec8892d8086535c45b953b234b8a598e23a86a5e666f3ec48e028692383a2d42b9)))))
(br 144
(br 85
(br 76
(k 7 11 0x5ba74879e4274eec913e64860c0c9396f23060d1ceee38796c8ea6e81a1e3fe4e394c940c529f30f5b8893e5ae730899b8ff0e73751cee24c3fd233bb8e4e7f13a4691d35ce5328a7c3c32b9481b24d727886a16e520685a1ac913a86b5cf21ea71c3c7da4685b9485a82d728243616c92ea5c9e91d0ca38a76aa1968225d4b286739691d4f42f8e68d0738588984d04ba3e50f07b86b5c85b94f2c7)
(k 7 10 0x8ec2c85b1c24d721e54a535130f04bc2d4a43ca083cd361e96c2d13250a0cf4a0c741b55e6392f42d2f2d448c94f45798e43d2f2d5291127f2d07325e5a7125e793244fb053b0912d11b3d246893f8831cd5e27444a344e9233fd1aaf27e4e106819267f21e304f99ba4e7313a46abcee13a4f512af6b885c3c97a4684a1e24cb1c8c7385b94498f942d6391b5d2efb))
(br 82
(k 7 14 0x4bd764fc250b116578819ec81a226f6b888a169741c8c3692521691a835d2834d3e8654e90b1eb239695d2834d2747a89f2d41923172932baf922e5b926d50b91bd2e49c2cf24ac8593e0f28b49d3c1e5263061691d04355eb1746c3c859fe42c938791742cff5d8af2ec5ca5d3e2ec91a5e85a5c796bbec42d2f928bb25c8b2da9296442cff57a2622c9)
(br 87
(k 6 9 0x3ec919ec8b8879f23263a5d44adc1926d44a7c27d9227c444f64fb2612216919ec9f7da743252e3ee167fa2e42d173fcf28d)
(br 79
(k 6 8 0x9d25c4bacc1fc8b3051a0e32ca352eb90c94c8973251217271a5cf10ff44b24fa22a7d1377192c71bfd1abb)
(k 7 10 0x2ec7512b714f85a0e11d2eae4729928e9f5129311d2ea0418f2d1375d90d42dca6f23a1e61a1e463d04ba31cfa934b886a5d92236f91e47283eb1d0d878c74365a97206869093fe824b44bc365e10b1b12ee312f0d8eb256e991161f48b1ca6bbed2612e991ec85a467d88378a4d660b98791d0f72372a5c1edaef108b4cc83c24f63ac972068b10799a1273978eb25c83a0681206898eb256e9d)))))
(br 151
(br 60
(br 85
(k 7 12 0x84adcd711524b0d424ef27084d44e33b864c256f031092644c9de063ec71a647996709939fc2661a1ce12296929277dc350b16639c25ca434a1c250b6b891d2c86c9e023ed0921ac91f70181a5c25b011af0d4c90d9282267b414b612c7)
(k 7 13 0x3da5c10b3ecc999a0640515919bc29a96c05727b4ba9453e5a38e1a3ec3e62e8aa124ce1681a5d4abb084a1a8f64903204c905d1f5320bb0d649bd2eb312d167091670d2759231d0338c4b5d65d9ed4222b033e491a5b0109d6488914e5b0910348cbe19333398b325b339dc352eb7))
(br 46
(k 7 12 0x8b08b64acc0e626691c350345b256e9d1f622284aed92a51095d93a16e730da3993284b1c40ce336aed1e324fb45a843260640cb35d899a0691a945d88964accde24664a94f62024fdcb233c44ce0e2531d8191d4f6121cca12761ac95ba5c23d0a4e87716f0308d3bc9ce61f64cc0c276122029d7d933273f9090853b8fe39a658e24b0d1cb0b24f01202435cafb42480909252fb7290964c0d2eab)
(br 85
(k 6 11 0x2149d1ae81877939cc1ab039b8799c6990509324ebce5b0920679bee4e7f1aeb190da58b32127dd0c7dc8e4e32486becb49930981a5c2264a0d796a2612c7)
(k 7 11 0x3f849d1abb4fbec2ed3ef1084bad3a1fd6627ca55db2427e9e7192713f1731d762471d274369c6bb31c735ba842650981896a0691a943550d4caccde096c04c999a4632606a53d82e4f15d8d52754b3326a88992b31117d90d649e3034f90958d432cc96886b260f3322a8690d9f84ec050d9990175c8d6e97))))
(br 158
(br 60
(k 7 13 0x93109434f94b864c24f14eadc42448a1a8ac8c64c5d26394c95b87da12932dd3a12272c8c8bbec86b2532b3084a1a7b648848713561a912129d5b9072463e4c7171f6ff3cd1aaf057b24978ba2a1fe79becc9849153edf2a520615f25103799ca998a8e524693a36d73247299225daefb8686d2825d0f94d47a2ea6479992a52521cb291933b4d6ee47d1ba9a7612ab)
(br 85
(k 6 10 0x212af21263bfc8684cb5e7e14a892755f2309d0e69986863a0ce527cff0fe4c94a4ebce132707f4c857c8c6bbfdf626e64a74a50d7a0a26131b12e4566e13a9f8492349df703)
(k 7 11 0x8485dc35098b87b2bc4fd26b31226ba9472ade46970ff22e869fe9f5d8295069f57bec18e935995e2756e40c83ced3349c6b90d41e763edff1b4fbc44c83ae3b074448d8d799c347592f094e87f27691a2e975989ba36ff12e59871d3c84cecff4f9114254b175d84fa441ee1a888974451d8b8999ee129d07dc6e223fd1784a955ec9)))
(br 85
(k 7 10 0x454719e612e6bc8cf3a6c3c25693cd60223701968572dc978a9271ae35dea71c8c31cd7918971fe4f6b86a6453c9398f2b808a09b61e2769938e1b2524e92852abc9714a9392e6d9689d8e39aa661a21b292a693cb49392ba9cd53b09)
(k 7 14 0x1fc8f0e6af13a4cbcc43cff6390f424ff11b175798c0b9298f9029d069b010a6a5b015cbd646975288b8e591a65666f12d8486f8a80df015ca5cb32028392586abe462ecaf7f896a1a8a92d509f6af04e97323809ca978b9ec4e8879fe894ad073944b9f52d1424b9b62a24a94d749aa74274a29aea125ea72d849251f4455075089987d35f20f7530d548a5c848dea127411f39a5ea643cd77ca661ab7))))))))
(br 106
(br 95
(br 80
(br 134
(k 7 11 0x2ac9c87893938a325caf1e64609f2345d749385bd0d533990b43d1b0fb27498cf46c8ac2d461ec7f21e4f21e9712facc5647250e5a58a31ce3612e879392338e1f170878d893879431ed239392712691b950f4bbec5b93e438e6474f619e8124cb719e4b8f68a89ee225c5190e4bbec5190a399bcb18a5c5c8ad1d0e8b8c89f24c4fa5c9da4e7b1cacf4a88a99ea31224f8a33aa5c5b9ce5f33)
(br 142
(k 6 10 0x24d431265bccc5d428cde459766618f238d89993c045792e1fc8ba8cc7378a32bc970ca3ab1d3224a99abac73ec2c6395e398394fa7f1cc972368b4990f49e4707)
(k 7 12 0x8782c92372a14730ff48d0a8b2368bce60228c4cce66f0f691a0e41ce68b8c85198f3326497a2e2666fa39267f939918ffb6a2e2a8d2168791b43df228e67d750f236f93964a21e9489f4ad3958df272c9443eba72cc62a7d119233157f845d46639bc78a661642c49916225464bc65f609a2ec54918498dec7929f70b15e49547170733188baac3df32d)))
(br 88
(br 134
(k 7 12 0x246c72bc27e9642c6c123b19e483d5442c651621c43a4d8e48d5f331324fa2e5b87d98e1b5173b4983da6451cfe932ac32a56470f03fceaaf4c855c8d2219d3e3ec4ee4a99b1d272727e2bc8b3c899ca5222328b4f91748e1f15)
(k 7 10 0x2328a895839f73d08b8aa4a42d0f21efb8c9b441e4a42c94a4a2467b0715d9289f8fe45d76630f7a9254c62a7d07f4985ca7c934583c4f6f54c83e98e93099d74f17aa443f95e63a661646c98c5449c9e0f1d))
(br 92
(k 7 12 0x878fefb04356f2316e16e91cc60e21c3aade1b3345a6c1f4c224d0f21b338aa7c1273ea4c87b8c2346db0a6b334fa5c0e64ba562e21cff45abc25d0a4a827ce596bed1225c8ea22869418a92e9321a8aa7cfaa3)
(k 7 11 0x7751e1e1eb0f0db014364e7f2168094324c4a8cb2386b1c7ca2a8e92a42c8ba36f91e31d2627f9f3153e8ff23a96c2dea236024b51518e405478a8488eb239397c9712e2564ecf86a8c06d98be52a2352d24483c74859390f6558d6470f7a91d11b3109a1e541369ae0213348c99a47158093471a4648e2e1ed239999445d2387a561aaf))))
(br 88
(br 125
(k 6 10 0x12513e254fe21e81d1d162567a26aa10ff43a553b19093accfe21d4645891c0d1b41881a4e770ca43879194ef3f06543bad221672724f03232eb22c8cc6d3e3ad1928e8b9de1f0d)
(br 120
(k 7 10 0x116638fe879f423251d1703119aa8fa27d67079e89ec1e4a951073ea2a8c90f4663a41e4aa110341d0612a48c0d072e833d2381a0e4853587a2d3a2861de470f1433d85923d9e27567038e90712ba6c2c48e0648e1e13f3d83c8487c942cccf243238192387c74faf5)
(br 135
(k 7 12 0x142f33f86722e627d095379161428b4ec644841e95d42cc4fa22f5d2acaa85f2467d45cf3214653af51c692a3248485a660f4f62de475d40c276622746590aa5ea1271edea99558594d5431d18e5b83b8792bc968310645adc38e4aab26675a4e8e1269920e0dac74996f339d8ab24a930793f8796383c9dcc7558771427b57a64126773c9428b918a113e792328b14241abe2f0d)
(k 7 10 0x28c8521b1b117869e436a1a9ca2a0ff9ea1a9530abc7fa0642881a54ba254da0da429478acce1a8b20e7f9333ae2e9d095d74fa0ff40d169d8c8cf455190ce63c8c8a92393c1c3e9324588b8cc0e3a22a9b0f23f90b07115a38855763b2310a2151545a2f1986a8446e4a1228ec9d1b10648c8c19479369478a8b1c564725868f51431d0a0c75ea1232386a6606ab))))
(br 92
(br 125
(k 7 9 0x2341e53e22d0e4b9472d14d9791749ca6c6d0e1127d51c050d04fa2e721667f93899a7cf313f86b952e1ca79a84508f34a8a52850eb324e21d169f2027288d0a66d4f94d79a5e961ca3948ba04eb2d2960ea954f95751d4b72c354719)
(br 139
(k 7 11 0x27c4f84ac3c4ac8d5e8d1154b483c369622e5e1c6454b33aa1d46a113e8e93d0799e947238095d11921e668b5449ea46af79886c648094b86c8dca455353d50d1ea86a543d6bb218789f216e543e5a97)
(br 153
(k 7 9 0x22caf27c4d84561a87a2d3e57a3422b0b518fa12b4713b48d2f86c1c21b078ca1d16a124646491c0c3ea430b8e90708d8ca5b0d4f881a2b2323a9ec65e62353d0ba51836d750d3cc8e024d479c544fc3486a561e97)
(br 160
(k 7 11 0x23aa105bc3d2336a5c40c9322a81bfe3224e1e12b4741c80a5e468d0eb28e328a847d234bd2c51cfc5bc6e0246ceb23aa125e79a469783893156e312e9092b2308d908f54abce1e6f1014b872c55424861e7d)
(k 6 9 0x454509462068ac048ea2ae54bc8c4f8954852f0f0b312da5a5ea18c84ad1c81c1c21a4ac0e0ea12064f54f8a88ac04e53c8e54aa5e4629e6b23494a6a909354a44fc86ba7908d4352679a561e8b)))))
(br 91
(k 7 10 0x5343c92e40d573d11243deb2d20272898c861e7d1567885d9e86d4750f20e8da2e1b61e6b7a83950f32a5c48aae1aa906b4cce243d0116691a67192252e1122333343e0243dea978b8e540cf50f3011ea3cc3cfa9d21a3e92d1cb0d08bb961a6f1318a8599e4e5869f69621c4b666971038e84b49733059a1e66e5869bc455d68da064950d22a8ea1a41dca97919f65ea1)
(br 89
(br 80
(k 7 11 0x3e5152071d22a12f1712efb07f9287f25e5f0b96a3a24c9ba967da1d1d091c9443beeb2e58699445df242c5d1f62a8e86387d4b91d93c8c4ebee028908767a2e087a394b2d1f69d1478bc369628c96a5c3f92efb0fe5191d3984f9cb0d1752e6f10e8b97c640fe7d9289f8687d43486d2d0e0e53ec951924a3964627ce5a5c352a1cb150e5378e545c6493c8e5f07)
(br 78
(k 6 10 0x67a2c4c87d4993e971ea31e02ab0558f667c0c4593307418444fb031113ec1d3ef10a38588903ca54894183c9f47b4fcf6221e43ca2445cf33d80851dcb3d09f5187b9ea243392e1ecab39a5632fb)
(k 7 12 0x729f48ea1a650f37a87d809013961a79032bd61621697a2e729961b2d0f207986b94ca0e586a02790e586a558eab25a4f60221c43a8c9e891a5ee532a5e1afb0950f27d419074fbc445d4633d161b4809e480a655645c1f602870a0c050e2667d4fa8df6a5099559f60e54764aab28c3c63b3d44886a3a652172d09996aac42e3af17a881a36435caab27a86bec36bc52aa9)))
(br 87
(br 76
(k 7 12 0x10f2ac1951d93a3e8d83b9e4a391a1f0111a4b90b78887a1a7914a1ae466555bd4558ab3c4d64d48790f79c849aa7b010acc064648e1f0d3c90e7121a26286a361e12536c3c879f291c355678a545548bbcdf21d61a23a869943cdfe8d4380c74b75c352a2347f9d546a1)
(k 7 12 0x2948ca1a950973d93e5590d0ee5d4a8830ca0618cbcc79c3d2a9710f4a887a54c2ab529432512e4686b21e4f647010d6f54e89d4f50f096bcd2e2b72187bd42353d30c654a1ea4e4f39ea1a8d11a27cf34bc644e8f546a1b0f4a89690786d2ca350c5c4a90f24687bd4234b223ccb19059468798ca1e955284ab94388f345c9ca5aff43a3443a8d428b))
(k 7 11 0x24c43d268325c14a9779896a5cf13d90f1e25349c942666b7a84ccf3969ad12509112627aa4a3fd239ebc50d4a8f51e29511595a85466f21e4aa64404895292a4754210f3ccba8921a8da5407987a54da122879e68996a944a8ba21c957285d51a864a22451a849513a4f4f30114621638a5c87be450893494cb233c8e54ac3532ab)))))))
(br 114
(br 95
(br 80
(br 134
(k 7 10 0x3ec7da344986f1ec93999277d9b44592610f2f3e898a321cc43cbec33313f97a46fb22a4c57633d31456c317469244ed2f848a3cbdf6127a3cc62e27c872044c62e21e5e6f0f61ece6b799828cde45ccd1710e2ae9afb91a141ece620e939ed2624c7b0fa22d4e2e0fe55914a5a66759ee4649d0f27f314cc9987d91d463a2ec2de2a7328ca5ac72316ea4cce5f25)
(k 7 10 0x39873998979cd168ba349988d8bc5463a360ff313e92345a2e26e39d1e4b1d0933692f45d2346bec12691c9431d5646d2618eab91d34da46c48e366f246879238dbec0e739a2c5d1b0119e496761565b9ce5e525253e89b9f48510b190bb99c963b09))
(br 84
(br 134
(k 7 11 0xab116b7116cf26e5259323328aaa46cf11b679233db252a2dc4b4ea5b93f3713e3d91b6787b91b24fb25115a19461ed76678a2a3647171564f99232646fb075c8d1a17657c5ca6c8c97b24f614d9191764a2c83a6d9e09a8525e33d927d4f875a7c3da7675a2d6f33)
(k 6 11 0xb70ab98cec98c5c55c8c3d51a4c49ba36f52e63a494758a36796e4fcdc9ea7f1b2e4fb070ba2368b23697a47332631746c0446d1748d1afb))
(k 7 11 0x11b839f50d10d5da7c3d41ee670d3ed1746abc7da1a43d2aab21a11b0d10d46c5c8389545e1a875791708d839177da1a9f07d2328aa360e06f99a468ba361acf5190d1278c88d2161afb55b04499334f91d0da8ecc40f2a0c551d4f9f60e13e6d141a6a160248c31d365b88ca14a34994d0614ab053f3318242c5e1a11b48e5b0109f1b65b191262555653451d2ac14fc35f6b9)))
(br 81
(br 85
(k 6 9 0xb92850a4ac2c4ac944a86b35d1250a644f54a285194ec248d854c6d039792f2348cd064625290d3c7724a892aea3c6616fb)
(br 125
(k 6 10 0xb94352e6b90d29490a1a43452cb632b943cbc8089d2363286c8c868436095e1025cd3cd717229450a363286bad7717025c87a7ae642808c19287786896a941bd1ac12e459a76330b)
(br 80
(k 7 8 0x21a3e9075ccbc4e90943576cf1334390d41d7213775c35771711d5c88dc760e2647d2748d8089112f45a2f190918e91a9b86c8c4091a45d0e33c9321cfa2ccaf15996a46c74c84d89b96a32bb12a21b073eacc4ce1a3eae4df0b)
(k 6 9 0xb9a0a4a8bc2c4c83ec950d4098e4b51545c438851f527415c8af2624561ac146c8c15e9f4e88ba7d0b5287510d8bae445cb92ea952e45c8baec8692a43503458a2a970d8bb051b19))))
(br 74
(br 85
(k 7 9 0x46cc715303063a4e9b0f0a6bce1e536162bca10cf3992ec986c9443e2a88a4a40c732bcc786a643685d12ec99e82ecf5194e93b193432769386c248c893a1e773990d4652e159294e73b3cc296430b21a8cc8d5efb)
(br 92
(k 6 9 0x4ea4c60a7ca0a165053e14a8b10f79c5e3217427b412ea9aa591a5c8c8854661aa10934e90ba6a1a0ba4f9269d13e49c3632fb)
(br 89
(k 7 11 0x31d0d12e4f94a4ec644be0e29612212494de4cc1c4949983c8e1a43632a113d84852cf49d8c8870f221c9332cf449c661afb20e3d6ba20e7da4a7ac6c8f10997907679ce9a23c571223fc9c732421ce4a48e370707349c979792779c267a22c27697b3d0b8d9cc6793e1172f43c0c3ecfe4992f439252659e4fc9c4393e85a5e1ac9)
(k 7 12 0x20ec708d9ce0e22e06c918f0f3ec4ba0e8acf44c5418791b64bd44092f3088f3eefa186ba40c4792efb9ec64a921642d0e4f85709d7990b4349d91a1c4ea7d2e22e79a168727df627485a470d50883863bce1f311314861ef50f34594b8bc6442d239990f48e2f0d0f352e3286bed1aaf))))
(br 67
(br 92
(k 6 9 0x45d2d08b4e9073e8a5c5c3ed04ba2947d96c8c8690d3790d2469d4591d22a869238ec1cfaa1236ab09fa5e162948d917b094c968f6891354ea5a658083694b2d2ba9c897428ba9d8c94b2161afb)
(br 85
(k 5 8 0xa52840db0b4358250c94528d7434894e90d275430924e919015283693b19435922bd42fb)
(br 89
(k 6 9 0x42c8698f233ea5c1b43a89b0d19522474f52064b9f43282ba5cfb0d4cb242248dc05197d9194447d3d592a5119808a585a3a20f251be1a25a45c6c52e0f0d23a9788985b1cfaa1)
(br 87
(k 7 10 0x84a74528894ea5c0a58b88bc45e74b8c89d1330d91a344d5233290109319449094650152bec45e329289d83879c661214b469233cc894ec65f622f33065489324ec8e1ac90c78aa1248e1a1e68bbec3ee328d2129d26692a0e91c3696a1)
(k 7 10 0x12d18e410c981863a5dea7d0f51f440d114e4fa9d4b840dea22d0325e1a99103869032964b899446070d3ea759218e7d2129d2470d09aa761225c7592e3dc8e1b4b10d4b93a6389d31cc63ac1be3283ccce64351d23b0781cbd42b7)))))
(br 144
(br 92
(k 6 10 0x3ea4e82a50fa79a7c83a16216a50a527e16839f68223af341d0b8ba5c2161eab0974e8792168ca5d4a29486a1486a5d565048913b19182a69e53efb)
(br 82
(k 5 8 0x18307182fb20e1edf62752d8c864c1c55bee7a8912e0939da474f1831715663d061ef5)
(k 7 12 0x4badcb316655a24a484b966bb3ec3457a340f342d2e7d4c8435929921a8d578852353e10b251ea2d66586a64214978687327b2725d12fb55b043cd2e4f8fb0f679a5d1a4344c88593df6896483ea7c8ea1a1f49945dea22e4cbd47d91897c2447c5e3297099c1c99c34fac95b90b20eb71ea86a16990932de131921625d264fbed663d431c9732c343263a9da5e2163244c2425e324d49ac653d44bed569d)))
(br 151
(br 60
(br 85
(k 6 9 0x286127d9cc679091e6fb264ff270ca325125c90d426960b386bec8ca0286c252593a5c2864a435014c8a184b1c7d9321fc7d8654c95c4c9f697b3893c050d509092656f03)
(k 7 10 0x3d52e7d11f0f66b2468195c8aa5b0b4b8f31f7034fae48ca1a435921f4fb5c863a247dae498a5a3267a7d5287d0fb8ca032d2330d50aec5282bc9d3e0faa521a63a654210724e5786a64a56486f2ae81850c95e64dcc70fb0d37a642861a5c9114ea7d2eb3084c653a4050d40d7249425cbb40c3e9cd324ec359240c96c048cc2448e0e8cc3542b7))
(br 46
(k 7 12 0xb31665da945da3419e3dc34a55d87f0a92b8fb93a3d6613b45c3422cbb86a6486a756ec90f51ea18ef596a7a7d529524b5195c84654aa59d67320286c8c3e97264c0d6e50479a172d20623de61f50d37b244c93a11f86b24fab759a5c3ece61dc4ca12232f32cdf67f9382ccca424fb495125ccfc86a4a84859c35f7274b8a527499132b324a84a258e1017aa1a9942486bee06ab)
(br 85
(k 6 9 0xa5286127d9cc919e6495093ece72721a8488c994b92127da267e495091e691bee4e970f5435012853228612435f7030a527612c7)
(k 7 10 0x52aec2349f29576fb03dc34a527d761fd075990d0bb86a649d5bb24455194f8fb4dc3cd1f175d84cc9c22e1a4ec1d666384e875c250142c65075ba845488ea1a465e6a1295762747d0da3ea95722522461a7513a13f3e9be1a990649f61a5c93a9f59884bac8391984d8d432cc83a1a4367e75c8d6e97))))
(br 158
(br 60
(k 7 9 0x2122661ab309986adcab132434fb4f90d2330355b042dc9f3e956b904ba4c9aa7df65c88dbec25e7644c25560978bc3491c041c633095ba745d9665589f31c63aec63aad1220e81d05172ad723ec8aa5c35d03ba9323d5834127cfaa5)
(k 7 10 0x9d05d44a941265ba74a58c85baa43eae45b8f69d0fa1b572a591a5c549194054afb21a5c8fb4254a43444c2491bed3aab21247446d6e4bcec5b92e57c8c5d95f178685487d4eadc8684fa4636b32764ce2e91abe0ec9))
(k 7 11 0x4bc551918e4bbd4103016781ce02cf3cd4a18c8cbcd3ebb1363cc8b9ed2e43c6340cf34fae43792731c4ca5de608b2ba94a12329d6784650d938c983bacbb13b869724453a974facc4ea4a40c92c254209f3ec3c83a5d7221e4d6129d8c8a12749913a4c8b31ec3dbad422530945c96a652f5321e43e0e276329f86adc8c89743dea29485808a1928f52230d405324342b9ae5b9194ba7612ab))))))))
(br 122
(br 62
(br 95
(br 88
(k 7 10 0x2467f96e911e29f12624b230f18ea4e367f1173fdc626649c1cff78a2c5b92648c938d91748e1a42c9da4de242c9f24c24d172371c3c24d3b8790d8b90d1378abc61638c9ec6dfebb21620dfe42c9dc3c859ff1521ef9092c9cf19dc1d26c7)
(k 7 12 0x8bb8c78c2c8ba36ff1330d0998da1eb721610b969d4bb7f896a050d25a2664eff67b0412e5dc551a1fc972ed322ec5da8c46d06204f131d470b0fe51c8cde1473926445b248aaedfe4b48b10799b244a44b9170d919c73f21638dfebb3d8831764b84315de240ccc22b0b7890b2edfea32665da362150b87b8d3e43c4a5071b38d6ea9))
(br 100
(k 7 9 0x12740d0f46c87c9485cb446c27e2eff13346d3f0d9eaec40e5e43adc8ba0e8593342d0394825e4b0742de248d2f47485cb42460f3d8d845a5442eae9712a431578d9174be666f0c14a91712f2f4cd2e1ab3)
(br 120
(k 7 14 0x4ba9699176a68d742c485febb4c8a34faa45183f8ce3b9af234d840d1b3f9bd3e19e8b10d4755d2c715858aec55fe1171567a8c41eeaa6a2a1e6ba932e94107b13e519bd5286d3446e9a5361b494280aaa90519bc9e177472d8fe318e8419af232cc3fc1e43794c92314915259a6c1e4ab1)
(br 135
(k 7 11 0x1e44552a90a5ca9046aa48d98ea590aec4b8c712f2d5293ab70ce608ca4748f196365548f22e658688ba8e93cc49f71893639232baaa8a293cc491c8449a471d4e87cd347c9314e9c61f29363d749d89391a2f0d3c88f152e331ca0c848d9c663c750d216499178690b262f363c551ab1)
(k 6 9 0x7f22c8a903454d77fa8c4be2a868bb182f38b831d4b2f0a560a8e164a49d1c680891868e34349da584eb3e06b70918690d598455ae79cdce352b064697)))))
(br 76
(br 78
(k 7 11 0x152af0f23d8b71e681c851d1af0d3290b96a5c81a1a0b5b5e1b2746c3f8ee4b96f039190b11b80d3e5aab09da468bb5c5b95ef327c8d90846c8d354743c87b46cc43285f3c91b2158c3c43e6a43d07919fe8590d41d1b24243c0c4fc3d6e4ed1b23a6bc8c90a46484a38ec0c91c1d0b5992f48c99cd51d48562f1)
(br 70
(k 7 10 0x8b9acbf21a52cf34350e3fc99c357eaf090bfd7651837be4869c6559fe5f1164b87f9ed76655f845afc7f87535e4679abd2aa92368790f90a3a2631b22d0a176651528f262952a8af15e45a545d84a9855e459c62ab1)
(br 82
(k 6 9 0x918aabcc9080c55c615f1546d568790f46d254bd3d64974455270f30346d0f5582be4e8dcf44388d9cc8b4acc5926d1762ec43a5f1b43d0b6491742c87a17374b848d0b35abc9728d572d)
(k 7 10 0x5f9567885d2364d64d3422d1b5f8b17891b2ac458a499636bf64c745d898a7cd743d565f82c61e558bb5fd24ca0cf9ad853178c34789922ac87afcf1166c92e85793e87afc46d6646d56c93690f13e2467b878cf2cdaef115622e8b59b261a95))))
(br 69
(br 70
(br 139
(k 6 10 0x21eb1043531999bd52bf286b90d73255e28a4ac556221e96a95765d1620de3daa57e152bf43d728515e4b50f2bd724648ac8d0f5893a71)
(br 160
(k 5 8 0x2bc455fe5da944a90305978c1e8a2467fa0c958a90ab1246a18d612e4994a59248529650ab9)
(k 7 13 0x2c45790f589c47898e9515e21e5fa7d724650f4552d5287fafd5246420dfef1071cc5e70f15278a068ac8d625910397849c3d079d858c3de62c4b99188c9e6c7247077f9ac4ee368ca1ed717e2c4bf49840d071930d35ed7294759e10778a336b152529927b979071624fc3e7622a989af1912a1271d455630f7983daa423b672c88735a1ab921a1230da3a0eb10ae3d8b3c550d43abe4733)))
(br 78
(k 6 9 0xcf27c206cf21f178cac445d2f8c879a032f27f1d1727b9185b9264fae61e9710e4988733cea25d3e35c83b3d660ff839756243c4fe464752f0ea48c8e0687d756ef1)
(k 7 13 0x5fc343c90d43899c357e3c546b908eadde264821add0d5faa42fc548cf81bc63a2fc24d7e28d07190ce4193ef186ac4495e23245f88aa0e9178ac4ba1e264accda48c0ff45ccf41ac68f192769794791bc449c3c08791a2f3d33d66c986a5427cda9690348c38cb991a2f2d4b8b118e7912a1dcb93c9b4639732d87897c650f25a9ec6c43e2e40dfe3d9039797592a5)))
(br 139
(br 135
(k 7 10 0x2fc27d7ea923624e1ab11722fc2e9435fae55e2629690abf5492310a5497693246af58a345488daa260c35620834fc348d57a54479c65c8f346e5a1e51b08f9b931b0abc5dcb51aa512e359ae4a8972bcf29d)
(br 100
(k 6 9 0xb309e9cd66216c1528952fd531b0b3938e32a4b399a5c25a8dafca946835cf54abb25a10e4495c9f9e90d11f4b236998969650da5a1c98a0e4bafd1aaf)
(k 7 13 0x2bc9f28cb124252e5aa516257a74236d724f19518baa5aa55d93129435e1a5865a08a712026b8d786d864e06bd861ab12e62a254a53087b255532357a341f2a59e91a4e89eae4999352ce969d8085c95e6093b3348632176b91e69d08f79a965a9711b8e851195271e4c113e5dc6e1a25c5dabc57ac41bd465da5a2ec5dd855ea94691b0591830d57d1d2abf)))
(br 146
(k 7 10 0x24c9728c788ab609b428c7899232afd522fd1943cf158c7464843de2a936855c8c78992152f12521bde28db2567079ea541630fae87912e958a82cd93070a0abc7955c567a1c7150af8aa36ab4643c87b27d0b5052b0f368ab24618e6d5584bcbe324ed238dc04578e64b81dd2ec79785da5c95aad470b43e5aa5)
(br 55
(br 153
(br 82
(k 6 10 0x31cb91921633187d3464cf443d8e5d92143d1517263a4d013c88a919909642558f3122a9489363b5cce4ec8ca2aa6c2c51c8e368d2363e62a0b94bcbc4098e20572a385a1f2d)
(k 7 10 0x28c2fd3e1ae63c742e48735d8f0d49ac46497e3c546a921e5f9922a464a32b3368a90f148e6259c1c91c567a43cc910f5c8d758a4c31d6230546bf10f49992a986a54434448869e52e9f5c896a5cc72ec43d8e4e52e9528c918a331e16bf548cf2ab2326c9514759176bf1760aa48cecd763a4c31d2651aa5628d))
(k 7 12 0xbb12b0343c1e57643d3e09199e731508f33c3d2a43c8ea8d0ab91221ae950a39f92387a071d4290711d85a0ef114691c5458cbb49c3cac89533c0d1ab120e27f0b48e2a2ec6d0b33c901324bbba9748522a1c73f8c8ab91d360623c2c4ce3ca349894b95a474d8784ad465dc2d0f96a945290f2fd2a40d159e8485570343cda43e5ac1))
(k 7 10 0x1e224d2e5f946b9041c353e29a4fc3526b115e2fd82262bf1264fa630fa68498d758c8e7a33c15ebfa3a1c43cf12fe8e9f1e28797e9386a542c8d66ba1a164d717f0d578c728c91a544f939192593dafd525644190f47136518438f7750712b8f74d57c8c6b8951c58e9358a344f480a1f4d1825ccb52e5353d21687cb59228c8712a5d2149189587d351aa5)))))))
(br 134
(br 74
(br 100
(br 89
(k 7 12 0x43c0c46d333790e679cc4382bcbd9e8b24a7f21224e738b867c6c97a97279291133d1628f034cc4ed23acc9c4b90e2a64e27e2f4b29d8433c6704fc9e127f09994d3e979d92345c8ba465710f2f1ed173d03392f3b848677d8cf19c934593349e2f1909d9be6646e2e0eb2f45c4a53d3f92f3b848679cc939fcb7a6685a5e4b07)
(k 6 7 0x1327f0f667a2c2b8ce4cccf42cba9721e9fa3619f3f4b87b12945e66cf45aa41eccf398871dc849ec4cb3e061c64f4e3a1c252eab))
(br 135
(k 7 13 0x38e7f291c649a8735122338fb4e8675f9724cd25578a1c945fbec3397f33608bf2e499936939d6b14987d9b557471f24ba861fc9d2bcc12fd4320e5fccd3e2e44d90922e324cd0983ac4132a12c4fe4586d1ed8ebf49cec1567b4ca4a1ec2667ea1a6715468ab7c86f1ec3d8c73048bb5a645f8de49ccc2b2653c4ef2558c8c2348ca7d5e077579266526649c64e358845ac4589729d9ec9f24d7f17)
(br 107
(k 7 9 0x1254242a48dc95560cb3315f1746c8c304f246893a5ec116271aa83fac4af3289f08d194fe57ac458b067afb15e495663ec33d2392d856226b1b4cd2f266b0a4b233b961444578b333d52999e82bd320fe57ac32392ac536f1)
(br 79
(k 7 12 0x10350c4ba4e1fd625c9172655ea10589726712eeb37875ced824bcff12e75cecc18484b94757ccd2727aa5bae2f1915e13542ac4b9998af23657ac64af11823c5622447fa22af1e2b115e3d922c19e852e227512e45d5e75cec51c97c9e9aa1093bae76c18cbec718a3a767186350a1499a4ec1759073ac3fe2a204ff3088193b0546222b93052ebf)
(br 72
(k 7 11 0x42d3338c284c1a99f23ed3385abc2ab2558497c650750acc9d9164edd68b8651d7197d8999d64d9bc60a1c2468b639c7191234cd8e3286f24e8771d557e26a7b12392a1c3389b23e3628e5d459bde2b12865f8970f95790e4ba8f3d464bf7d891d849b38cbf12e42d8e38e4f550b3939598ad1e4aab)
(br 65
(br 170
(k 7 12 0x1f6ab2040931ec4d929234cc1d6657a8463a163d891b1d2649c57c94fb55aa43fd233e84db3d161524593b4d26434a15d651c465664ce0f3b3fc928691bc7b21e6723638849f74d4955eb107dbac46a8d9e3e47b1468d043b1caf99861195d6264fb93ac646c1)
(k 7 11 0xc740c75a065895ea1117494ca26c2ad5e60d84798ac8c99a4293875a4e22caf99ac446962c1948f2bf0b124c58afe66304af183278bc6491863a4f6b4c858b3c639bc871e66618e4595eb192bc475a0693888a9ab330632fb))
(k 7 10 0x2e4b0abe2b2322e4ca4a28c4cabe0e24a6515f1591a32a1126589724955ef107321d6625e88ace32fb0bacc457c1c54946cf99851b3e4e4cd2748c67c95d60b12eccc57c5c9919e28ccf5088b246af58c962abf)))))))
(br 66
(k 7 12 0xc110f8490f7daac2468724e664650f8b849b5df6b921e4f9ae2776527691b5c9f1e31d908ab12399a06973c65eb714208b509571d0fa830eed7918eb1066b93f091068b8c80ca932deaa9accde224c24cb73ea644993e5ba2c5bc248c9c69189f608e375c5e1e1dc8c8ee8307f49c3c9f23248cff0cb353bb5df6b1)
(br 154
(br 125
(k 6 11 0x1274bc1933d3d91b49ca355836994a1438519c53eaf0559263d9949f9e94625c809ce5eb307527e9635c9f97ae40e281c64f1284ea16193a0678a0c49a4475c3c49b5ccab1)
(k 7 11 0xb764c0c1955664c9c195630f12349d6620687adce2f105bbc4c99e8f15185c8ea32a5cf1979621e27115e12f2f5b875bc562654cccc25eab38822d354221eb116649c67c6d2f55a6424e833250f55b04cb090b1a5a1e52cb0c9d42246af64871a84b910e5990f5b9952f17))
(br 58
(k 7 10 0x1427b27cb313eb90a1a9a225cadc22f115b9172234b3ed728708b31c9b5c83995581b2419516f126641c9b81a5d6e1115ba5c4f92efb59cbc7da46508a15981fe9fa5bed72a30f63ecf167881c3cf15b849e2e84c64fb7f88d28446a2c266664cd277dd5646b1)
(br 50
(k 7 12 0x2331d4048c956d719e60b242dcaf8ca464b8c1648c91926bade9658c5c2c5fe4992f474ff558af305930912740c9755848d927b21d5e59bec297234be0648d1d8786392eab2cc58c764e524710ee4390b4b92363a0c81b264221c3d90e58c8cc916658a4c8e9161631d4cade6624eab12740d56c90c155bfe1224e1927721e064baac559113fd233d90eaf0f2b30c12bc2b90eeb419ae87ac5f755)
(k 5 7 0x8d2ac97a84c91724694b5099317142649570906baace25c942fb))))))
(br 82
(br 70
(br 139
(k 5 9 0x3acbb2bd43370799aec112a6babcb99e857cf6032301cc8f579829598a030f)
(k 7 11 0x4a942b11122c542bb12671a46b917219d2ac10af4492329b0f4a831d2a50ac44be021e51215585ac542bb0ce4b8f21530b2490ab9087d652ac137ccc5d8c721ebb2e901a6887a0e9721ebb88841d2eb910b87cc5827d1072032f2524a499ae4c7a3a5ef312a90a9641bfe3212a93098a42b988bce1e3cc832847fc64879e6b91465cc06468b))
(br 150
(k 7 11 0x7985796f097fd2c7fcf6328318e3cd2f42d01328c7182e30e385cc471c04fa1b436c2d7297026d0e979b64a21c912649a4243c8af43c04ca1524cb1c21e4a2a4f99eabc4946b639aea34486d5caac25ea6a08f354ccf2ae12535377f9252adf242c2ae4af926a24ef38488b22e4cabdfe7cd2d0e1b4459244594f38e025d1f231cb31377180a649b9560f3359b4f963c965ea1)
(br 62
(k 6 9 0x12fae92a7cd544bd0742ebb3102ee132fae92a7cc94758ce639161e6b90c76b8c779c946b8b979cf463973014bc8c5c8b90f342d2ec14a93118f255893116e8ba173738c858a6abb114fae4f30f)
(br 158
(k 6 11 0xc10b3304af22cca22c45accaf44822e074715ef34a9742c52a6d23211979abc799aec14a8799af115ca5c406363e48d8f257c064a15e892561215e3c891abd1ba0c0532ab)
(k 7 11 0xa08f30f042cd73ca82af55a240a326d055687c0420c6394657aad121e69716260916834ac6448e5e1bc9799e8b8c90743c79c9ccf92907117194aa8415e795588b8c785c3e621c647a0c972ae3221e8ca5cab5c89b91742e1f3129697c648c8b14be6f25508ab15679157012e411e59c944b9068b4ac6412a6f12a31d623ae5e8b8c8b119e9515622d8f2f92a869a6d)))))
(k 0 0 0x0))))))))))
(br 127
(br 99
(br 118
(br 140
(br 82
(k 7 10 0xbb4ac90b5caa8936b9bc2e6c21650a0cda4a426504936902b90afa46673088b2bcb2959ca343c8da4299a2769512a8114d9099b2b3389cd0c9ccfd2b4892125690a35e64f50514944a8c9c90b216baac3ccd74bd3d485121e657d3422cc248ce52ad3)
(br 102
(k 6 10 0x1358aaac1e5553397624ca341ac482aaa9d149aa95549955489554e9948aaaa8914650d3e234a1a7d5e11a236868f9b4aa883a19ed5695)
(br 78
(k 6 9 0x1054b479a5691c847aaaa34d6e0e305a68d71ae55c8498cb49f4b105418f541497a0b55388832ac1c50705a6c9c07169cfdea4d55541c2ae6aaacfcca5553f4ace4388d39f96e127419ec90a255685)
(k 7 11 0x3d49c99423693a7323829ea2469d99c8b1af3f2ee2a7109a13591a0e792461b662bb0d751926558d769cfce24fca71769fa4cca8527283884a4e9cc1c9d91715aa89c9e255c8c5586d9593e9313ed39fa5410e5fc55054f8aea1b15091a1cbf45ce53629b273c51513f8a8f636ce52ab9))))
(br 134
(k 7 12 0x12b0b10a1952ab1032b0483aa9762ee422eca2cae0635e2a8d20e8a915aa8954ac49aee46535155c8852349f60afc838c148ea206535d2b58c8cc19092b0b15dc8c95b06070509f93a0622a9f09590a2ad7588a308d38a7d82d3)
(br 122
(k 7 11 0x42c42d4b1b1435798296c5481939256c190828c93146499bcab9ca944f89ca4cb2c18dc1450c958a9072aa5dc55621d4a1a7d82bf27e42c6bc6e622522567235e631b089439464e52b154854a4c450e7298c6c1f54b1507d52c8582d3)
(br 92
(k 6 10 0x1faa52069512b1512a3f60e2549f41e2abf12383891a563e1e70726a4ac7e2af11399183f92345ce42468b28c9d9c9f48da2a46d239cb5e0e13d83a2a8348c20d36454c14fc0e3f05)
(k 7 11 0xab0d34169a13ed35290991c7c4257e4a5e282c1c2ac90b4d4a3c48daac505564e6471f093a727eac60a0d79188348dfab1788919f42c5064fc7d7f074acf42155610a9f115519d57e11b6ba42ab13e6bb4d3a1216baac3c9216bb4d4a0bf58c5427da6a53e87eac485915a0aac5888d5588ad05554f91b454b16bb4caa8d341dfabf3c52b31)))))
(br 132
(br 134
(br 145
(k 7 9 0xca9328c1e4e29913558a8407b3caad324bd42c5121156cd3d8b72849aaae5e1d41dcca50cd5629d0cd558ab3d8a121c50aae5e464a122a308fd3064f5558a541465dafd322643c9763e8771b4e29314932a4412327aaa5562d5)
(k 7 11 0x11524e9d12b4cb34157438a9f2a11aa4892f1624fb354224e6694d81aac834e8334f6ab22a83a0d2b1909320e76274b10f660a544d5267cb36870f22a4c8b1276a1a65aa3045560e5562a232a360cec2662a13f1910e3dd5583434aafc20eb113b589554fb052ad3))
(br 128
(k 6 9 0x1232ac0a391a5e9d9a8ab246a396b14879a65fb543553a53440aad4a18a113492054b2d14136c5542cd)
(br 140
(k 7 11 0xc10aaa0cd7919829d12f7985353d4abcda62553d508bb82a942249555a0a20ac14e92f3065a1e65d9eb1418a69cb54a4b54d13f90d550320d3ad50e22aa629e54a1c42c4d538a0d3a26aa53151221eab1c44d483a47555fb552a1564994b2b43c22d4abb163368a9a246d24a7d42cd)
(k 7 11 0x4148294225a9ea2556c514a246cd091b36aabf1aa7eb4c528a54567b054a840d4a54e47050d3529f291bf452576296561024ac8c4fa96aacd5091519b232a68192d9192341c145559a3e67a50d2396aad8b1f123334aab557e3f493b55a707))))
(br 139
(br 130
(br 131
(k 6 8 0x2867b0111b9ea76d709da58a1a084ea7a938dcac09d49ae44ec04fa2c4458834e8d327526b96b89327b23146418d649c6d4339)
(br 96
(k 5 7 0x11f08d6bc64f51264f8932665a4e91946b1428cd34fa1e2365b0d)
(br 82
(k 7 13 0x9d1351766bcf5fa10ebb29627a875db5e5a0fa024d251a8b6bae49ea8673132260d727dfb3d8182ed1b61918d727da71f1414e59a4d53a35c9ca867b0109f888d393a4211a4e9a6d7286731925a35d0a46d274b6c2f5)
(k 6 11 0x27a35e5a5846bcf67313046942bb9e9fa176d796c7c585766ba4e1425891b6187c349cc641ab1b9e8369aaa135e730125ab088d20d8a284951236ba348309f4ab4e7a142cd4f60315))))
(br 105
(k 7 11 0x652253d15e4f56135d162553f1f13da5c1c6b90193a1e454a5b5c24e870f4ac34254246875ca9672182a3116a56b895246a135e0e08b5ca9445a843da54455424aa7e3e23f4b2870f35e1afd1424c68e83895294a38ba102a52265aa1262508f335a763208917e571ae7aa1035cf56e9d808bf1ac50e1eb12a61a12a3dabc2862a83044d4d618aa7e3ed5)
(br 95
(br 122
(k 6 10 0xa1a7c2153e2623ec6d264b531a9a2624c9f12a2153e3f5270fa1ac44fa5a51d2d131a1c3d1aa912d4883e94e9387886a553ec1)
(k 7 10 0x1233051508d91a870f146509238694522ab92b627307a2a8450e1e95c351a143070ea4193e91c7c60a1e91c352afd0957e91525441e2aa19e89aa8483a56320878aa86020f67ca6451a869f21e1acd1464650d4a85d8fb31455011238a94387a5b0d4c9192868988322e470d58840abc31a7ca1a26871fa48d9a2035348e2a8b25a4595e439cc80a8d42d5))
(br 80
(k 7 13 0xd59ec046688b9e8529ab3d80c5425445a94d520c459072b3ccbb9ebf4958d580c348a9fa48c49d0c98cae1b0f02ee7b238f8d50d743a962647e2a14a6ac7df248d131aa91cae1b2d0bac0e7a5865a2149f9b52341e1a28a9d4347989d81cf421d4b2d6a935514808715dd5c22caf52a473941d9b19)
(br 135
(k 7 10 0x4644ebd44f95257a54195198689d26296c5496be5eab118a50d9a4665a7e9192a2a5cac254b1b0c8c183699aa33438684a8fa62a9c5c89d90a7c3ce42a51162747d498f941ac5ea791fa8c895a8691a5432ac61a25424e368195b0a9276cb3179c844b5e6435312ed2643479cb4fd126bb41ac5ea8d)
(k 7 11 0x9e9aec518a22caf2ecd79ec548a84e60e7d0959c9771f9ebf48392d95c342eaa781911585272ee5a112a513d4aabc3cc4ec9e7a3165aa76a8af30453a749da972d86898c0c5d9e721296585772d7a85dd152d107a29aa71224950bba2a5ac5668b125413a46ac662f512a4eb544853a5191f57b150719))))))
(br 83
(br 95
(br 102
(k 6 10 0x11313f1f22a13f1f22b5583a549187344e2a1fa8aa349f83a848a84891b1541c9a8676aa2542287152249185919e867b4ac648a8997c8991223e92b5d91c3445465488d54490b01)
(br 106
(k 6 8 0x4f43ecc50107d1ecaa1dc7b57a5b0d10a3e9213f4a5c360e4362a2148b24646b1202236327ca1a20f2b2731310b237e88d1264fa2c46abe2a44d233e439a265aa1)
(k 7 11 0x839832b44c60c8c27d8327454153233d89f1ec9360c3c4ae0e8990f9189395187c3582455074ad1325a19e725da1f2346c144356227d4214586aa43e50d91a26a14691348c3d91a20ac12830758cac98a1b0f182a1a7d2afd05da8d1a41c7358828e1a95093489f5824a52f4b47c90748ac44852d3eb0626f5)))
(br 85
(br 102
(k 6 9 0x115254c50a5455424ad8b1303da16c24f9234f5220f72395c344e4ce3c5220e2913162a18a8d2744f92333a54f612b4118a50a3446964af859a4a454b1914a48d3a272f9287151f2a54892748d0b01)
(br 98
(k 7 10 0x7b20a90d047aa3280cbc455e66bcf41fc6b9e532226c148c1e6468cd750a119959ae7b4ac344082427b1e9e5332d08ca2a5d44de644d0a48ca52423d6629690d91c3c44d2378a5ad72267aa32f33ca34a19e64850a20323060d7632f39390526233c3c8cbcc60a7e069d)
(k 7 10 0x86b04fd105869153e5ea50a344493f8aa544c846a8496c060a226d72829513d7c833c4e82a17e83c92d4f48d489ac2064bc8d79c3cf3310f2959e6d77aa941124ad04a0d262644c9390a4ac8c91c0e1a09552e630f1216084ac3e63030813592f60c4dea204c121a5290d60c0c6b93952d2780c8e0a9d)))
(br 120
(br 102
(k 5 6 0x11f20e95135449054a60ea12261472b27e0ec50915886aa25424a84acbb91a358b19)
(k 7 11 0x10706bcf6462860e951053e96216251898c562682a35421132bc8799d1aa923e83ac52afd0fa2630327a96c4d1a1ae8d20e43e2a7d58bd4087cc5fa9ea54f554841dfa951ea7d58898a2b071317e9634fe7a96c4c9691b1950b5424691968d51aa953e841de627b3f4b6266b0f357a5448d7648dae0cf0795a8c464f64f519918a8cacf3838d77c9e51ac5))
(br 80
(br 140
(k 7 9 0x2bc9d0671ad1ac51021aca346b5446a1a48e6acd0cd5893f40d492050d4697c24c9f669aa8922a82881c151a12a22c739ac545d4cf039e8819686b2067922691a066f095339273cd0439a4e81de59aa5)
(k 7 13 0x33416d4a0b6a57ec4c7cc348093d53ce235c4c91b132dc54354cd80819e72798a55dc4c16657077e9550ce4587d2ecd72d8f938cf445c7c294ba66c062a2ec95a34b186c8c7e89687d2259a46c547c9aa5891afd8984ea5ac53544493e2a526cd808d52c48d3e52b86c3c9582dc0e3e4e52d8989ec4c9aa5a9ec062a35c9aa72a4a7b134349689d2bc679ccac979ab019189ccac8fc5491c9e0f05))
(br 70
(br 145
(k 7 11 0x45441e727993943cd7828f335e2a9502a65681a55fb3115e2ecd7829aa48471254a79649cd0d1f66c6443d3a1496a9649093a65257050faa3065879ae955484a9214b60b2b2aa3b8ca5260b0f105b0b5d630d1ae878f30f39ec0d218c893c6435e073d07f959af2d82896a072b0de3b8499e5370f10a96a06d71224daee1a43cbb35c2dcb479abe2ac5)
(k 7 12 0xf541c839472b09b4f63e95c0c9ca5a83a2b1320a868891c49566888a4481b5c8aa4e81bcd8a414f50ca44b341ecf2295314851533a5ac55d8f324266aec1ee5644ca35d92d79b15ab1921a8c890bd50d4ac7a98ad54991922a2ecf70d07b5ad4d9889d9c8b1a0a5ef5818d50b14be9215fb5cc642f5798f51497aa947abe43788b1532d2b933150b129495225fa6acc48c9aa988f57c92d8ab16270f))
(br 130
(k 7 11 0x81b14486570721a13e49c352a12d6ba658ac123243ca6c865620327256839ea8cc86a626b0f0bb7acb626314f50c5a6c6606a505da64b18682ecd731a646b9ec93628c5335032ecd78c896a6496a960323242486325190725aa512a8698ac128e561832b8190712a58a5ea58986a9629312d4f5ae35cbb86896b14d580a6490a069c9ae15d544ef0d87a56466f)
(k 6 8 0x226a52c49aa02cd0912659a4e84c93ec14ac3419aa58ca024be5a86b144347d215823e58a26b4b25b134844e8fa96cbd4a1262b9f562f5)))))))
(br 76
(br 134
(br 181
(k 7 12 0x177594c4f91b427c7b0f28d62aac5496220c6526d7612d8fa0cd712d62c05561aa7ca0d010bebb50c8c4a9aa50cb71434a8776aac4862ac9f12a9b15677a393b0794dc8d035dc3c354959ae87ac487a5a6d08335d01559ec4d8be194f6bb91a0e4b583051074c45dc8ea260a1e4c5070655dc8c4ab06422ec7cb3450b565abf)
(k 7 11 0x1dc9b41d550b181cacd72ec35d8a1e4d74a83cb165aab12d6292a257550cda1cb506314b115e95468aaa14953541ddf2c53cc3c97a5635d2b60841c9e0e41c41e432b29aa4c3c58956d725b010fa4daee47051050f966cb4485aa79304fa4ad1348c306aa555233cc9caac548ac3d2abf))
(br 98
(k 7 10 0x2ec809018a8a526b1596a84898969e6030f19a8881127f79c4e2a2741ecf32d80aac1bc7b5298213eb71826b92d41aaca9a0641a46bb8f89791b4b682a5454c18989aa944ec8c1ee472d26b15809154860f05)
(br 128
(k 6 9 0x448cb2d1f42e90ea10559b435d567b9183ec9e0e26ca10d7328fa50436d4d42570d71f6467b52c1427a71195a6509055d8a11b57ed5)
(k 7 11 0x3c483a229528441e7a41d139883ecc443d7ea17cb548389517e699f4458a55da843e8f350c1c2fd760da9f13566aed424ac7e7a34c9ea845f8d33e93550b566315123899232963e1525893e6bc860e09f3ec1c8a93f1f11b48d62d79e8a50ab819038a81e6068acf42ee932d91c7c5d92d4f6468ac4c4551b4ae7aa4c1d4305))))
(br 69
(br 174
(br 82
(k 7 11 0xfd41d150958ac641fab989a32262612edeb0f0798992143d0705935d1a25b2f25496b5cdf135c86b164d78c837c8489c3deb050891b62a22482a2a9525a7e8d78aae62648515838428ba36c56320d53065b1321f192820fac19883eb065b150ba6a87d60c85ead3)
(k 7 12 0x8ca1aa311957a544143e92b154688d57b045550d4d93e4ac2fe631511a82946857e8a37a87ea4c8d4aae45c823662fd4549ea2a60c152a226166468d3363220a8d2565f8ee34c933890534cbf3eb5482b347ea1e235198aa561a10520e1a851e23c4f660a547889dc55135f849afc7922a98a0e1e7d7aac448d62434434d782ae51a10d58a15a69d))
(br 160
(br 102
(k 5 8 0x54e2aa10aac5543130a53292a41444d4ca34f42e95336c55431917e294294bb4905d8a9b54301)
(br 126
(k 6 10 0x10a34cbf6aa2ab11a6a514a8911b48e0e2942fe62b189a5448e0e1b4592fcbb89a84295a6898954b489cae1ef5)
(br 122
(k 6 10 0xa53065b130d35285c9ac2160e529651a41ca5304fa20cd34ec84528da2fc52b4cfa0b2b110a24ae51b150a5368fa0fab12e4898b969a965a24296ac4248a542ae51a4853b0f)
(k 7 12 0x6d05d80a632d091aecbb3d09589a3e839530bb32c86328d1722346d4a93141cfa174d79eb4c8c89513a52ae63e29a69c7d199d890c1ca323e808b92c60e609071430147cd752d4e361424ec1cc12424850fb181bd431b173212030f498591f546a59584693b0710f4292d9c93d8a85ccb53d5da94c189c148a9124152a16295276322760244d054044693b1911a1f420e6a5d9ec5542d5))))
(br 102
(k 6 9 0x255011762756e528bb20d63191fa48d0782a2a19c9f22a838c91514a91c049194a4f8714994946c657646482a3280c8c27e6a36c557ea1)
(br 122
(k 7 10 0x17e82890c54d6b9182a30c169887b4d0a9d041c551a8285dc6d1314349a2641c557e4d42368679cc52d25b158784a8a320cfb1578ac43cd1337a9644c6f0b26bd2e0a07d428f35d9e44aa2679a361e2270f2732128e0b2674992f234f935c55a6a5)
(br 106
(k 5 7 0x1192561e69a944a89f2749ea5632b11fa78a0e3c52d4f6324f47d8a8f921489bc478c557ea1)
(br 126
(k 7 10 0x1621f54b3111552841e2a8d4148fbc5629521e4165646d238385dcb4789767d27296966262fc5dc8c589054fa0c3db4e3eb914a44c9c907a4c1478a551a3c482c553e2349f5f89aaaa98a141b4f989a0ef120e20c9f8fc556244d76a1)
(k 7 11 0x80a326d0711745c9b5a6789391c4378ae6d1f25d50cf44051954cda0ca5849b194066a7ccb443d23509e23e478c85a65f9f450907227215c953486622475310689a47218ca345882ba6c49a7d724554211ab911a4e67ab14a8c1119406464860e60a153a11ab91f4a108d5c9423ea148ca029ea1e1f642611394a86bc65012866a41d1990c554b05)))))))
(br 62
(br 160
(br 122
(k 6 10 0x1265fb0445546bb03fc4d214eadc90849976798791348490a4c21649cb4b26ba8c4fadda6a520e1fb0727e4eccf157889322a9f5f88326290a5a60a4e1eb1)
(br 130
(k 6 11 0x4ac81c7c90827ca3a9895d355b49c6e021769b1768724e260b70334e3ea5087968295364b50f1340c5cb4e3e1431b34e031524e1274fa73538d89d0fd41946275271b95828c9395ae64307)
(k 7 12 0x33420ec54f64234d0f80b548793d8993d2aaa183891d545fcac5da1643cd31aabfa3c4e62fd0d31e2698b15fcc469ae45493d208d319cae2949336a8428c60a6d1ac5898a926cf10a596a844d9434fafc2429b27d4ad38f8a31633f2fc12651b5d4ad3838369f22a59a6aa849eb4e0315)))
(br 130
(k 6 9 0x81c7c8fa369c93990c1c47c5c953019690335d019ec8c4bda61529b12d419a69f8f84ace62680c541ec574d9462344adaeb14989dc3c4ad3b909bc46d217ab4d3ea5)
(br 138
(k 7 11 0x3e44f576628bb50896a863e80c8c89a022ec837ac3c4f94227d7228c7aa7d521ab3d146f558bc42c49f4189b21c93898485534193ea910649ac5eabf23e1628d9893d3e4b16a8a3a1d1f41c4fa0f31528a51465b88d4faa5ead3)
(k 7 9 0x13ef14b4485e24065acd10f80878cf642d50832fc3db4e3e41e5247c5254b139682ee461ecb727da71f98bf4588f954a2611b2d13d9c8a52a65b1b14a54c85a644de21062c53e294b149cc4aaabb2109f24d4a588b15d88354cb61ef5))))
(br 98
(k 7 12 0x55c4c46489bd54d414da3d5054699b0f2262567610144d566d1135d9468d14680a26cd9f85092a5751af32032357883a3583150ab4a895d354a2248544d9a2ec9f28c518a6cad0691abd1b2110b143238085295651ced0b7a92195a272d)
(br 102
(k 6 9 0x254829558aa8427691abd2a22457a54d62471b15b8da4735093469473f0bb8d8bb91c0d431912d35844e5b3f12da4c8d4301)
(br 126
(k 6 9 0x2a48993135e7aa508d5891321e89a254af50f5b3aaa2ac55aa5ae277151af1b48c519625f957131624f8f55595f0f98a5487a36958a51b45596ca4c2c2fe928789889cac2be569cc8e0ea1)
(br 122
(k 6 10 0xf24992244a941acd74a9151132d17680a1e6b043e9b2b4989092a9eaada6d7529744b44acc54a6d0594a9125d92d48481a2a44e5a59255620f26b113968d38a965728d)
(k 7 11 0x651435541c4acc436833a552140d5d46c650108928492156255a6d717657a84bb3d095a4e0225a935c836a4d4220e958a9126a589ae48389341e56a1468a530450c648ac4c8da5635c8d90c1d2b05202234a9449052aea3a7e87c652a25a8acf441e2a8ca3542d5))))))))))))
(br 134
(br 125
(br 147
(br 79
(k 7 10 0x795895f07176354ad758589e45699e0e9304e96e626087b57842afcad09d58858a755a8375d0c3e91a429aa2c53a2761e527732764ed4985d8e0e52c2b51a173073cdcc3589da3d0dd63243fab4c52543f838b16c28d60a8c5d8d5588429aab10ce41ab456abcf6214ad176d5162b09aa24d5b3f095579762155b4d368b09aab112628caead7583ba144690aad25582d3)
(br 59
(k 7 11 0x758b1a5a5151ab46992341d46b118258a3c5495a558c9182ab2167598299518d3182a349afc28ec63547b192c11323dbae861aa6315a31602eb0d580992a391a9c46962438468734c92c3990669a168729a4caacda132264ab3253a404829635546c8c286a6a748dada168314d4e95ad33d89508658a3582af)
(br 84
(k 6 9 0x95354650bb32662f50734c95a194f52b4f683abc20e8d265463ad1e558f6bf0bb1fe4615a64c8cf64982b4f69915a64c1cc6a7)
(k 7 10 0xbb14628e7eab0f55c9828f1265590719d46bf08734e7e45d3f3d850906c98388d60abc17ec13ae86404c90f6af3ac469aabb918eb41cd530546a70b92c51e2b54e1ccd35f88f126bf132a695aaf36847ac48ca9cad2fdd629c43abe0e16319162f516246abc1cc399ed92a728e8587b18d4e49afd8295))))
(br 135
(br 161
(k 7 10 0x4794f2f14e5f8953545387355a14ee15212a8daeac44a9522b4953050abf8bcc4a599a11a4a88d3549f42afca5845e0ebab19888b29e5f190a3afc3b94f2f1aab1308bf1163bac4e64bd523ac2b54e5fbe59b2d)
(br 105
(k 5 8 0x15e58952770b149b5c2fe2e2a44aab4b16bcec588af27dea27d5b370ad4f9af2f)
(k 7 10 0x5fa52f925290b3c4b529a38ad27e6e830bb9b88bbac5f8c2429528b9d92117e3e55ab0ca45853e9b94e6bcc696077589c498a5af514796842a54d5988b11629d9ad5c0ada3a565227e434db9a4c988b2cfcb29832d0ad428ad116bf4a8bf6acc6ae4fca3ca42350a45828517476acc6c223c182b14795677176d71f2525556097b9fa9e5f13)))
(br 117
(br 145
(k 7 12 0xaf0a95788d2c46f28c66d554e5fa4411a775794e5fc04538a33b90e48424cb12354e43a2c5bcc2429deaa234d52fc66a1cc619e1fd1aaf19a8710a669522a51aa79fab415b57438a32bc4ca1c6293d6aa9d021fc46d1552bb)
(k 7 10 0x2a485468952153f211222153f2912617e2fd5a9f4a68e4049095223516ad27d4e0b19f8954fca60f3b13f838af2a4ee12646ab64337053b5535a58a709527526419469fa384f98c51a6b3f162a588766cb55a4b48708727e96a326214e811aa9f96d4d7717))
(br 132
(k 7 11 0x14e83cec5797651883a54d569cbc2b52624d4633cc12a64fc1e6e0a74ab2429e9aad9d8bb20ea312ad397c8410ead35c539aec110b3f518608f74b578f941cc10d727d8283ab5a6315772915a21480b34404d72b50a4059b3f51848b14aaa544593a6292b6f0ad45a7ecd578870a76aa0453a2d7723)
(br 144
(br 93
(k 5 8 0xa951531abc8c4988f469574388d27d4e6bcfc5f95a27f23538ad6bcbc7a95b37)
(k 7 11 0x93172d732444d235390735d26ad1ae35c3155a649af57918d71926b9cc5392f6bd2d824dc3153e18e5f4b10bb195510e8d568856b9933f83a8c1dd3a4a8a5c1d3e14b54a7446b15924f53b13f3712f11723aad5c668c92355251cfc608f627c7b1075383d2d5aaf0951af4b6095e12ad75c89f1ae9558846b24d75487713f370954f9374fd26d7054abd1a4fd2645c1d5ad3))
(br 93
(k 7 12 0x13e4719cd71325895a870ea7a84c95221d626d6acc415af51325488756b562e97be458499469aa0fe49aa55acf11a56846a7d8ac114e43906b7a5e1ae43cbc18a46a64b12b50e539af619f86a8f546962cf06099d16bf15ad713256a1eaf23)
(k 7 14 0x1eab91aa4f8eab110e6b94ead0ea7a9476a8cd29cd71620eeb12fcad3099a54d5e462c4cd3543999a548419f841a1cd7a5ab5f20d73e8a59bcab56bd42968d4fb1582a314baaa024fd2333d3a48cc1628f96694b0979d5f26099f550cd21e46235473f56abc7a9aa2746bae46aac41b5aea915e6bab67e7c84eb5c9f2b582d3)))))))
(br 118
(br 129
(br 100
(k 6 10 0x13aa70ca1b47b33d2aab105509053d43da354e4dc7d4faec3f86921c754e9463d53e246a70f64bc8d91a1d1622c1a546cf4aab427d2f4c88b5693f28b312aa82b3d3ab7)
(k 7 9 0x2e427d625b9b4235225694b19d3ec11d61768aa7c5da56b736a842aca346848aac45ab4bb43846aec46ab54f2313e5349f4e895bad6233c91d257213eeb2e495a4e91a8576095d353f2160c144f850a0a9f5883d53e9d2856e13eb113e25e6d5ba857624e7b30414258d24833dadd5ad3))
(br 117
(br 105
(k 5 6 0xb116e58a44a5a3e2fcb13064e9f090a357e2448b5b91f14642c9d3ead)
(k 7 11 0x15e58a54408873d915255625552b242ad2ed1b2317221c90a9693a7d5a27c8b588b911545ac448d2752eaaad468752968509f58a5450d3f1550c649189d2ee562329d177513064e4ae4305041d16b14185150aa107321516b19588d2e4a15d860c9c60d0c830c193a8d3e26485030a35461950a950634292b49d469f2460ea32cac43c8e8a90a2d5abf))
(br 147
(br 105
(k 6 8 0x176214bf4fa84232854fac44a8b73889d23e95a6b244797e3b8852fc774fb0424caf162b73b88d274850a14295e7b11a42b053ead)
(br 145
(k 6 9 0x15a1dc9564a9c488716484190b33afccf4a855ab484b24eea30993052220ca720aa111a3a9dd923248d11a9556abc2fd465394521542bb)
(br 161
(k 6 9 0x3ba74b70eeb12fc67ab42aca72b57ec104fa12bf8a8bf678ab2fd82a308d64867a569a2fc10ceec94c982284c919e832fd5aaf)
(k 7 12 0x14227e0a2fce70713e398ad57a0c4298246a5e534993057e858a12ac3ca9cbf95856a4caf10733d5a2fd07959cd2a20a5fd350b4fd8c588af4a8ad2c4a129a838c8b119ebb2bc5d93ec18284c93a56c8460c14956484faecc111a1b52aaf5fd4c8a92b67846afd82212a5b246788d95a16215024fafe0ea3))))
(br 138
(k 7 11 0x48cc91ae1164fa14b98c8a5a7d7e1828d0795fa5592a3098b24bf4c91948ca1a467717250a7c3b9314c982c946943284aaafc9f94d9d8a397687190ce266ab234aabc5f85fa34b18c8a5afe262e4a12c49fa8a8d9192f4dd3ebb05851a9f60846aecd72323ea7d620fa3a88d2f8b12fcda9f508bf2bc6bac52ad3)
(br 132
(k 7 10 0xc9075255928c85fcac64b06961f49aab47525458a1646a315a25e756488fa327b306861835517ead32696145649d41947545ab4aaa5646af0cf5f99233e3233cc19583ab2442a84979628b91aec2154212b1f4bd5a2545da84254f6ad0ee4aac64615a4fa1582d3)
(k 7 11 0xad3245697e64842b5cc927e215164aab646246234c99fab59e3250560a8c195922fcc912b2356abc1168d919237a91914b48d82bf42827cb246b060abb16232452d6e58b5d3a35cc94a8a327cbb608650ee8d0b74593e1dd1af52555ad3))))))
(br 132
(br 74
(br 100
(k 6 9 0x1ed071467190334cf60ee71d3469cf4daab21e4589941d46bf13f27a93d34fe458da27aa383ab43897e34d034f83382bd54e7272864cc0d4e26ea195c9da7d46c1)
(br 80
(k 6 8 0x10f21c9f0eb95a1ea70eb29e563ac7f34d3e49e1eb122a45e9620f4b49c93c3cda2c4991329f455d6af13e49c2154eeb958eb14d3dc9e1ebf)
(br 140
(k 7 10 0x1853e29666b555e1d683d54214d575a3d62830aaabc4d5d660a7d6218223f1775a7d5ad313e10e33926692c429b3fa1a7cda11f33d5c4f8cf270cea73daac8aa0e22c8575851917230a39dc1c5893b4fbad5a24c56a565561eb128634ca39da7d8241d9abf)
(br 170
(k 7 10 0x75ab4215f275ac4252617586aac646af049dc70f3d8ad334a31c691abdf2ab06a9faaf1f28a9829f35c9bc1d6209391b5c759829f56b4c69916a6a2a15e519172315e51cae0e48c7194b91abcd328df20cf0f1624fb4c438e63babc49d0f34d6265608ad26456a7c3292330ac5d6bf)
(k 6 10 0xb10d75895ed30eb2be56132a72c61e4f54556afc0ef0f34cf61dcd37caac5783e55e4f99c369dca735d5615e87b357e79)))))
(br 106
(k 7 10 0x1947738d32af0e34f92333ceeb10ee458eb4f866d542c4874d82abad3e715689913e66ab43bac61e8307d458913b83ebad3e1dc48a2c465354b5d69f56b4c24490891b4cbba49f5621e41dd465d9f448d5e22d76654c845a64aa92f5da455abf)
(br 98
(k 7 10 0x878a34295aab08751a6e4be1ea109e90397a856e083a5a855e11f03559b4568a724c50cf2b7878ad07b38923349829d0f67c8a340e5e99558af28c9ea744f53a41d46ad21e8194699649dc0e260a74819468790328e3285265562ecaf2448720e43d3736b354215e5da066b21c83a8d929f)
(br 86
(br 154
(k 7 10 0x33ccd122348bb588eb4fc641dd6266a4e27d4613e6750e06ab25e5183a90a7722d622153ed308ba5897c8e4e21d762ed322c48b27d0abf06521442a7cf648c4f96f3f3683aabca321e73146852edf240d9ea1)
(k 7 10 0xbb9190f97a841bc83a48632ee9b1905f059a69eccf50ca43997613221d3a453b88713243be47b4591f465211074f89f9ba8729081aad0e5189f5fd350a0d358946771928b14269a7ceb550755784cafdd6215a64ad234be0634cc10eab11075f907698a1326472f10e2bc32d2d036492f2c5a62645d932652157e7b458eb107518a120dd74b1d7031a6509218ca14699d53f45))
(k 7 12 0x10f34cbb28c4fafc1c63bc3cd33889f50ac44993e0ee855b8735783b93e459c47599f0f13eaf41848e024be1e81adc45ac5421166528c3aadcaf6492f28d031dc9f13e852061eccf42a8421460c9c64c0cee6555a748395e5587921eab176bf4c83b9c438d3e20ce350cef0f042994ee4faad621948515e6d176aa895abcbf2ee6b2341c5d84dcda994fc5542cd)))))
(br 139
(br 135
(br 161
(k 7 10 0xe6952cac1938f54142bc8b4aa34f912a7aa0ab191d244793e2b54e27cae8f58a915baa355e15af52baa8a2a953544f845ab6ca6aa157e215755748aa8424e7e2551e8d1e5633119e354cdb4a024fc2fe96c111639952cfb28aca562b35)
(br 113
(k 4 6 0x12b08b29e474916260a634719a11a94d6d633f)
(k 7 11 0x52c5b8bf2dce63f4cf57cec588b12b53e22a54d855eeb131ad8569627120a9a9629db989d15b5b9d8a92b44a875a0a8d589c49399e2a51af5b0865292ad162f50c1a8cadfa9315b2fe6225a46be44aac6b29f84a6cf35a58951fa11a254eeb1b096c1de0a469629da88b12dc5695b3babc5fd16bf12a7c85dc151a4d422d0a5dc14f558d8693230952fe9241427d5a8cac43548d27d7649afe76d3)))
(br 117
(br 105
(k 5 7 0x2bc4652a464e36aac4c10b15b9274b496ced3f52d3ead)
(k 7 11 0xbb296ad0d54f92ab127a2ee8a9592d14643d1443a8abb28b2b91a345698a10671a7c9594c29a5652d5a335c7716a8a2ac45dcf46a93ecd0c53565a95d2e3215e538a751927079b94525a9fa8aad18a29cafa2aee46a115e2bd060a76095f6105ca765b11958b0cac5cd265188ca229d41c9c3b85cc4656719832d4f84cb144795e53a344cb547195ea925671a7d7705))
(br 147
(br 105
(k 5 8 0x142d51055b95e9d15e5bab45b95ec90bf54aec608569c49d499769f)
(k 7 11 0x454cf0a367cace327aa59431834b469071928612aaf50d062bca31469f11abb60c14578a5a0aafa194b18305a9860a1dc62971512ac109541b3d46c915e5d92a6a9c6a192d8a8bb0c94ae5aa367853d0c489922555a732ec5692a46a8d82bf0993548297e8d8088321c5f90e8d6488d11a6ac045399e46b25463344394ec515e53a342fd4653b545b95e5fe8aadaa57723))
(br 126
(k 7 11 0x24689b242b54251c7ca4c7c951839829f5f91511ac164822c8d56b267ea317e648cd4ac46b2646af04adf2235834b5f860a35922b4d533cc196850d4421caf46d145388b514c15fd2c4695a509355157f5791aec608932bcb727d5a15ac115f15648951074eadc51ae424c8d2549fa5ab5ae27c5fa8460ab576d3)
(br 138
(k 6 9 0xa32bcab9454fec2bb1464dd2357976a11315c67628abb9194709ab555f012c2bba5afc2455e1329f518bb2bc4a696a3468a5a8d2ac91425d94b4f8d73252ad3)
(br 105
(k 4 7 0x1926ba740e27b3068a9aab427d76d5)
(k 7 13 0x113056b3c830577c98267afe76306263264635c2355a62b267e29cbf35c2b9624688d2b4c54fb042e2bf6abe696a314633d0627c8d649613e6561aa46d2c23446c7d935791abc4194671a4633d3f1834b888c90833686d9199e60cec36882a35834b0d789cfec21466f1f267a0c1edea6a8992b5f23d59e60afc7c8ad35456be4c15fb8c9897e2fd83131ea8f8f5678c95b899234ad4394515ac15fc8eaebb)))))))
(br 83
(br 174
(br 100
(k 7 11 0x414a9931718bb22e464c60621ca5a4648cfa8b56bd4a1a0e49c3dabc46aee4622a93a1f4312f8784357947233b93e07b3ca64910f61e4be8d24648d4b3da7606c522a246a39f8a33040c6c1518cf0c63db04e73b0f628d82e39394313f71893a2a671cc8ba19ec39916cf8781a53a459eccf08b38cae4cb060695)
(br 95
(br 74
(k 6 11 0x4851530441d2390a2aaf20e54d8215a11b5195c1ccf3054641cc157c9c3391627d2b8c92b828911624f91a5913e46984518e6939a6aaeb1161e662264a922c79a68998a87322d9e38d2350dd70f)
(k 7 10 0xd50b28d019c8b46aa4c12ca1496a1e938d595899116b1b888aaec5d93f2704f8c6993c9170f97893976f5609f44b4fa4885d25a7d45893a34519772d08d3babc46a5a87a2daa1a4511dc9f3043091a28a2d0aad))
(br 85
(k 7 10 0x38c30656314ada19cc1dd0a6692333c774e89d2444e93e855684ad1350ce67b16239b3d2a12b1525f230f266be58b0f09f3050a668214ee4f9c53a4a82ca149556833b0426d1b0f13a60ab46690a17d3a60a7d8b03)
(br 70
(br 135
(k 6 9 0x355050eb71a4695082b8d52bb22a11723828671fc4da2c26ce31de46af4aac445875abd2a4bd134b42a4ce4595f216aab41aa63a1897c54244deeb818f98981fe564da0457936951de46c5)
(k 7 14 0x1d645ab422d5a952861ec5f8192b75b1450e4e33e0618a57cad01152bb75c146a895958d54160208b1faaf4a9032be0b2b35d623ac7595e7704aa52597589181cac408ef0135d8a214255d61aa5d2c49521a5a7f1524aa5aa30d65892a2a495519d68199c5482caa4759852aaf0617594b4fceb6a9033ad3f42a2d5a0829647d71aa40d6a922daaad0910c69b40b157723))
(k 6 8 0x91aec608c15dcb4254c595bac578a996c3c6288560c0c6095e5d8c113f0718343177239389d26467ac49792ac11ae35d32c58189f0ee853345b93e9d2542de5e7cb161e79)))))
(br 188
(br 135
(br 145
(k 6 8 0x4bc97d5551095356973112a2b5626a84ed565f35046a54bf6a94b56e5f4d048ab457a5418a815da34a595281a74414c246a2e5f49)
(k 7 11 0x22d2b2c639916759353f454d3656932422548d08b46b566251c3bcfc46a8f3127e60d265f1304e91a6ad1c4f9aa4551b4b9894d9393104ab05fb350d55f92b4d958ad2349d0cd2ee7ea69ec6691a4ac544e92ac197b8c2c52a0c94acc68e51c4892a3cbf66a4146493e95a694d192254c5274f33118a3252b1509d1eede3eb065f03))
(br 100
(k 7 12 0x4ac9fc8c4ed3715e4f9174b15e3b8af45c8d1a13245cfd2b151154a8bf22a839834b18a568c14e93b33c525619db052a73a9833d1a304cf40ced46176c527451a0aa907f9da54519de462b49d0f625f4960a55c72714b98827f2fa4a8a654e8a313a4c9172f5684c4f29924493a5e98a469d628719167b33c9892fa4b052b03)
(br 95
(k 7 10 0x2350122a9111aad0cd12341d1aad9088d1aa46a462aaf1224ac5491723468d515a6ac8cc19088d0c64fa662abb28a25699668438ee1dc8b46d155a4851f4dd2b12154a968ac8d2aeb13e176518ce57aa51a13e912659a41cc10f63babd5a28c4ac9fa8bac1edc6524e626546c108760abd2b27)
(br 85
(k 5 6 0x2567320256c8ce309f4e86099c4653a9f6284a99d5b03)
(br 130
(k 6 9 0x35c9f08d91aec274cd15e5da36569182368a88cae42eb19a4a93a1d69f4c86ba658a254cd132c504dccf514ab04df0313a3052a40d3e2ec95a8c1eaa95dc8d1b27)
(k 7 12 0x22abb24c8aa8c6291622d46eb1625db8c1fb4b15a7eaa44067f15518ad52c56895cfdfaa90a91dc8b9eaaa80c555e2542b68a611aa2b68aa9455d61dca92c4c540458cfe28aa9254ce5195ead9393f043a2a048b0ca8a890a92656a88b4fca37aaa57723))))))
(br 98
(br 129
(k 6 10 0x13f4c44691fa593f378851e49d13ecd305571924e276567598305262254cd4f898c54eb468c197c3c4c9022acc93489927464a54f60951dd93599784890c98a7a958eba29e43ba751b23)
(k 7 11 0xc94fd2b1929516e559dc9f192558ab408838f6c94a9cc2551a0ef1564a8c95aa6518468d52365a93a0646bb20a0ff0111abb9192a203233bbac16c6a9f273a18cd2342149b4acfe4ad76812564da54524fe2d9de4625e6a9517c9154698e270f))
(br 76
(k 7 11 0x956484aa34c956c8c15b435592f12b4354d92731422559249d7ea31924dcbfa987c9aa631f32b518bf719154fc811921bc7b4697ea991aec8292d49d7e0e32b51a5faa49515a7791bac9391597931a58eb3060a1eabb35c4693a4ab243fab6470310a3049890390dd52a183211c61e6073128f2d7a8a88bb96c8c96bacc1828791f45da34cd2c240c7998982958a93f0bb5fd44588bb5fcb5ab0f)
(br 131
(k 5 8 0x12b284c926e2557f53398ad326472713f415c6eb)
(br 164
(br 135
(k 7 10 0x9d334b11768d0bf5496222c915693a22c91aa458c0cbb46bd44bd3a46c14a1858ca52f81860cbdc6262771313da2e262849d2a47716e3d96215a2c9ed1a8b91a149889fc0d1338e52978cf3acc1909290a946d464695)
(k 7 10 0x96c8c64b0409554b26460ad54c8ca111ac951cfc4fd4652cbf7196315a469aa3d4d5b1cb53f91aec4652d177235088509ba474542ab4955fbac145569eb31306968ca0a1765155b3d1af3f0bb9ecbe4703))
(k 6 8 0x10f49d2b1473f0c1879d649e561fceb38c46992a39fa54649626a87f19ea33ad1aa919219a96a8b23758c99fa1e8b)))))))
(br 76
(br 181
(br 91
(k 6 11 0x3344591596ac407798be58a792062a47791836c3d0397913335f2ab0f927d8aa121e75afc2759e0e61b4fe1cc3c93a21c0cee1b51645978f53153ec90fe5d8871de064f516839073ad6305)
(br 107
(k 5 7 0x20a7a8c162a8c54a0abb0bb91c0c5590325a73588414c641c8d770f)
(br 67
(k 5 7 0x4893eb120675916ad066cb52775afc20d2312390b8d7e648eb48e0abb)
(k 7 11 0x2ac2ad2a43cab21e96a0a831ea4ab25528f0cf305463ad06bf1769b9031fd5611f0315a58a0e1e25438a8d922ec96bacc15fa7c4f847d06eb5fc1c4a98a5481fd3f0f3255a2269188ac4c609318ac0ce34783fcb4819c6794fc3d621c651cb639c3c3fc9c4e94360846cc4c90ad58c8d9f0355860c8460c9ca38ad2a5170f2469b84393bad7e77))))
(br 100
(k 6 9 0x1f60a9d15e22d7ead16e27d7610397cfd5af513e1fd5627c7343c9f8f3035b94627d76c5146454cf2acf2459432fd8295)
(br 130
(k 7 11 0x4bc6bcac5797727081ac5ae5f8b15b90157875134c525a7d5dc8c57827cf2b72fcaf93c1c28e4228e4e81895235036b976c11624b43bcad235788f27c875d84f91eb12ed0648c1c69557cac438ef2d3787d25693a557eeb)
(br 95
(k 6 9 0xd51820ea9557d5460887a555e21e9524287ab5168d17612aaf26ebb8a84f976d53d495938d53d495879e48a8a32ec5788b5dab5ea17645ab5ab2d)
(k 7 13 0xb12b46ba8c40daebb03bb54e256875ab52aaf0ad19ab709d4f8ee45ac6aa354cd07d7a88b1dcea19e3b9d5aab1968ad18a5d039d0c8a9d6e30ef2357a5412371abd2ab1468d53d4e313e2627c99e91bd43699ed53bac47a8716a92aaf03bbe58ab73cc3c8a94d50e4e15a6d13ec1819012b4a32bd039182bd2b551ea4a8f9629e456895314ee6ba361e15af50fe51b165aab)))))
(br 100
(k 5 8 0x2a491a2a8d1055ba743d92b16e43c8c8187d1d46d9fcbdeaad18254894a5643c0d5a95)
(br 95
(k 7 11 0xd510ac11aa1d487a15ea1fa6ad64fab10f53a905428829651aa905dc1498c551a26ca34650506721d3654a350a22687cc52321f2b11a27cdb2d0ea8793e5dcbdaab924641e561270720e42465558a92311a555632b758cf152589de1e9508d9192b2af237e919030c1daa8d909471267706b97a32b78782e861468ea36b5497982a3bd65aad)
(br 105
(k 6 8 0x27c7741c5c83565e9f588235729b04dcbdaab15da1c11aa360842a75724ec9f2355ad70d55882cb555235cb10d78c8a2854e8b10b248c641d5622ccb44bdea4b5210d72f6a913429455ab7)
(k 7 12 0xaf080c555e771762155a870d53f55f07103215155c903206853ad5a2b52a16f2b20e5bc8d071913a568ad6a92a28eb933ca38cfa19dc91a76a1add62254d510a1ddaab13c8951d6ad19c588b10a991a555e7715ad746c3c37906918234835c9625bcad2f81a1e41c758af83d1c608bb918b19c69f83cbc3396e305af3b908b72ec958b9a1b3c43d2b58972eb3065b05))))))))))
(br 124
(br 122
(br 125
(br 150
(k 6 10 0xaba6eaf34c2ae8791aec5788328c31a4615ab1418bf23d47575dc5c53d432a53e2fcaf21e7250c1fe9f295682c692a7c5c875d8a52a4ad292a1ac68f1b0d3978c117639ab4a95f8a1a4ca1a0d630f)
(k 7 13 0xad2bb310af2ae9a27c54d1ca2aec5dcc5394685da34548d24889f3884597e9310a9f2882997643d351b2917e8984993e44d0f6928cd55b1b14a176a53167a1630f34c58cf4fa20c9c95242a7c2bca9b6c3c5b53dab94e8baed1a1274b4fc1e860a8c8b2bc9e22c9babce61b57642d0424cfe24ce64fd465d889579132470745d545487a28cbb2bc2160e8baaa355b21))
(br 105
(k 7 10 0x21c9f35cb3a0eaf12ac108d5492d09cc85aebb05d9e90f96add4a8b1399690a27c96add5210e0f32129f2d6ba95827d05db56428a88aa94ba21e8aa4341368a3152bf28232adcfa2ecaf115485315faa51a16e43d3c4fcdc60d0ca1a422dd3b50d7f0f10e5bc6c439ae51854d9d375fc2e5a99)
(br 95
(k 7 10 0x234908c18a9f4a5a5aad0ad90a2a8babc91a1608d90a2e2609895b5746c8423c56cc6af2d8baec21d761525696e49cb5161768d26294ab423d7615abba4a632d8bc6c3692a226bb2c4b6a5a22ca7a6aa51a049b065ab129a42d3153d4396aa4fa27ca711a4cabc20c938b94ebb12d8b94e7326a968aac8d1350cee1552d46a2d5b0f)
(br 85
(k 6 11 0x4e44490ac510f36b0435e1e2269099e06ad060c0c369821ce5b0f21eaf25b1b3b91b0d72d5b896c3dae990739588d4b646898488ce8d12133ab606a7)
(k 7 10 0x51916ad132458b0a94ad8baec0939fc5d4627f175db5c6b95a6293f4e52d18b155d8bb176c52b606a7115a0862c554e1525dcc48ab162eaf0775292d1f5521dc4cb3d5a2b52a22c55642ad15a19e8b3ecb5620d752aec1f58262a9c4192d91abc4be4248e620e2608931cd32419f65ab13c9152147909f8b9ae44d4ebb09598853d56421ae5aad2464565e283233c9154aabc4588b90a2a1168396ac51b0f)))))
(br 98
(br 158
(k 7 9 0x53aac4f96e4dc6bc8d4e27c84ab5567f14e1fd5aeb1e228481a2a8d6b95616338c848b9f73f15650c255aa32128a909559172b64641c56a9de211a28d3ead7dabc45d0e4fdae47c81538d715f170f240a9d42081c7d1346a9de222f212a697c25f6bb)
(k 7 11 0x10f48446d2146891bc501176fb66d1429e1e424da212a107f89a360fe42a9e0651aad5a14e2dca755c4d9a29caf0fe27d762255e6d052a24955794ecd21212721878398cd5588532942878dab5f7350af4f8a68af246bba0a345d956cd8f8b70c6a714ed72ee2646c29ca1d065f0f0af4688d66c8e0315))
(br 106
(br 86
(k 7 10 0x20298851977317dc6c4257e2a6bb7dc7c5fa3e19caf22e561165dafcf198c849f84588b9fc4de2818a92ecaf14e4c8af20e8b38bc44595ebf90cf45084c87745c3c36c6d095f80ca38a9d170f46df7350a12fe2e14eeb1175097e45d1aaf0a72a51a45c9929d7ebb8f885a8c22d76bf23e3361f5517651cf5f72d)
(br 80
(k 7 10 0x9e9c64b63e236fd83d044062a87a9c7ea5a48cd39ec5c3acaf34e7a43d4e46c44e62fd20645da73d08327cd39ec54fab713d1f64b53d8ba45a62368ad048dbeca71fa96c5d464543aa648aa1ea71fa96a7b175784e5fb1325b171fa9894d80c6c7ea5b0f091a5e8d80c5516bf)
(k 7 13 0x2fc699e23c491cb63e2d7177daec2367d5195e4f52d13e36a1c96a9d76011b26bed0f2d14e4fa357689528831f65b93d8b94ebb54cc4989fa0c2834e67a87898c1da62629ec1de20fa9e88dbed9aa30a9a7b1f66abd7e9514e5b8a35f828d3e5390e8d21e4f5a6af0af3694543c9791e8fc551abf4c8fb0329134166c3d4b01)))
(br 102
(br 128
(k 6 9 0x2bdf71b4f4578b72be1e5588b45ca70ca23d1f46aa57f1511e8f8fa0ad8fafd162acbf046c8d7675c7c2ab2337c3d4e21ea72aca92b44494e5788956a95f72d)
(k 7 11 0x23e53aecf10ca44e2abf04391629cc6a55dbec4f646789553c60e1073d7d88f89ca8f1b43df7352262be3efd1f63ec83579d73d5fa549e84d50333a9d564d445d557e554948959ebc60e4f44f95e45a5a4b4eb5527a1538dd066a132af0959eaa68baaafc33909264a781aae3e43c5f94743c6c5fa1229caf87d544588b3acb414b1715e51c1e4241c5d9171f84cf5f6ad))
(br 126
(br 86
(k 7 12 0xa32ec83a2c5192aaf1769fa06a72270f2268da0610a8728c8990e6fa08d724687458a311657ce52d2065d95f3d8b8b14f4a384a8444dae47c2626789c3d4e28e12ab12357a366b93135e2628cfa2071f10e98c4d16033a56071f27e4593f98c4d4ef1252968af2ec89a1e8baa8f111f94a7a29c549e28b98dd414f395790f45a13554a91b04899e1ea706729cb721e268b4266abf)
(br 74
(k 7 10 0x22cbf1a64550757d04879074ad1f57a9c8fc24509a687a7278953234a35f88dade45e96bf26a41e52d360d2478845a84f18190945c9f69891a2e45d62d35f9232131f24669c5d5f3d1a65f87323687aa48dabe82247030bf89c3d4f31)
(k 7 11 0x15644da6a50bf43cd35880bb6bc4da68b22687a9c21eb7699f54b31116539078b82fe4689d04a7087afcca8baa88b47c5d9c62ec5fa2caf8fcf62a44c21cfa067b1a7ea789adc458d31c648e0e8baaac50a2c498c4c22e0627c8badda6036c8e2f394555e2471f1238fc5d135dcf54aa1)))
(k 6 11 0x4ccb48d0af4495635da60d736aecaf15e6b917106b735ca71ae8b5d9742dca75da65433d0d729c875d95e2bc57cf45391729dae57a364644e1e2bd5701))))))
(br 129
(br 122
(br 118
(br 130
(k 6 9 0x4fb066a2dc2ad1e43b06731b04dd4360a7e6b1707d5d99e1ac9b94795a3d8321272648b15d8a32ad9e32446aed4f23)
(k 7 12 0xb1116ad16714a6d43aec5d92156a9c1e44fb06421e45899cc18a9134540da8f60c86822aa2b6636f11a2f83692b412350b2c6ce6791aac7992147885a1d5646d154853e2420994e6427d43a95765691544c1954152c856ed319e114559b4592562a11a4fa1c5bcbc608835255aa32ba3d99e34d1b2175155a5662c9))
(br 83
(br 70
(k 7 10 0x33ab43ea62b120ac510e82a7c52a2e35e324c61e2b6468b18a568c54f8b1246ad45c8429a6762a04569462b5169512187a0a485128a9395353d27b49272a4a9a2c2bb9e9f4d79189792a58c3c2b5164ec8e62a9)
(k 7 11 0x255fac11357eac4c518262833a7a7d14abb314c137c144d5623f52a1fab13e88f4c4d74e89f6293f1626756bc4529826289112af31829f4e8c1568b1294950d698a7489a424aab44093ec533aac6288ca2ac14a8d77e90f12a82d74fd3e8731fca31463f93133a5494a62a92528b86bd26324c61e0fb414bc7b91a2d5ac9))
(br 139
(k 7 10 0x2946d43aec54946d714a2ec8b568b1314d71628b4e845ac445ab435d164853ebb46c644d45693b31588459f4ad13e9d9084ea3c98a7c9511eb14688f0c19087d26afd58a7cf30f041d0e4e9b8a51829f0993053e6ba766a14a9f35c4f94a678a922e46bb9ec145b8a5234ad0aed712956b3d461c6ad263594153ec9)
(br 76
(br 138
(k 5 9 0xa527a1e4c9aea424a97469956535926d0f213e43aecb7699f4589528d)
(k 7 11 0x5da1cd729a27e5f270d33c4c9438d33c42a577236bc6c27cb79786bab52a1175d1e48d58c3c176a5ae8b7a693929b41938c189a362ecb727ad791c141dc8735caaa0a4396f6b106799ae3053f7d4e9470f24189f55dbcd50ab34d6e355766d1823c8b7699f6ba07b6b96ed31e3311e2cf16e798b75d8b12a5af239e9412aca0b4c91a62f110e67a355b21))
(br 69
(br 160
(k 7 12 0x8aac4609629f11e28c87ac59e414bb14a4f91ab92b45298220d9eb1a399c13b0f5899e7705da94b969a428c8a5193151a6c18995b0f35c9622343ea957656d9e46872329088ab25464857643d2156b5c5c8851f56235c479aed35292317244b4d3a44cc920d5ab7)
(k 7 11 0x9aae61e8f21e69a4633c9fa399c2c4d3479dc698bb12146ab646871a65197646469c855ad720a34e2a2e4b72b45293a56d5435c529bc8395c149899ef19092f4553519f21078a756e4bd5a1e563318784f89f23cb720ad7529b4588a9adc144eab9698b141a741633150d6e1bdaead8c86aa94b3ac4ad85c95b2f2c6ce8713a294b21a69d2966213ad3414c93eade475d))
(br 62
(k 7 12 0x324cf242d71ae484b28f28c6b91533cc1478f10f17e9829b28cee08552c3c41c553eb1242439464bcd343d214fab424e98a1d4a4852b49c4152152cdd3ebb0a52463ce429d69adc54841cc5213c50558898a4264a942c5216baa57635c4499ef1415461a682c6c21da7151a62c4ad87c853f4f)
(k 6 8 0x9514abb0fd11e6d52830a3ca34ab04215fa4693e2142188f4c4cefd3052ab1036c850e12b3112398a5233e436733895485aead)))))))
(br 140
(br 102
(k 7 12 0x509234fc9a94b0955ab422d5abb0a15d8a514a3da2d628f0a29530db3f9aa15622128ba249b842d1d164de128ba857619c4de6a26aa6aacce6ac248b45d5a9f09f0791aa8952a0cab8488fcacf111f52a0d16b715a2c4ad2c8b11e291142bb2b516214a68a4d153542a8421556ad4f83dbc52a24448a343ad1a3d91152a544e92a488670ce4ea951a5353542a7d8aa7)
(br 106
(k 7 11 0x4f8671b50ead082a7d7628c2353ebb9e846942a356834d3ead09f44942272a129add3b1713a4849526f4d10e5bcd4d356c2419ea113a11ef320d2a50cf56234ca11211ad3e50a35722949d5b8b721c2350e34c835bd0c6b2855a8b)
(br 130
(br 78
(k 7 11 0xd71829f1ae4fadc6b96e29462b053e5310a33d561dc50b241b477a699ed727d6e18aab60c2428dae19c67a0c41a7c6099ed75c86720c9f588c9071a699ed75ba2c6093e33cc16b8892ac44b059257440b24a6982d727d8aa7)
(k 7 9 0x13e8113e41a5451942538c116e8509eb5d6e8b52884aaca74a9740c984aad2a2843053f09062b053f1712a509ae8b529b419d42254a1588956089f28c529424faec519394fb062e142bb3154e28cb913943ac44393650aec5ca7c166725da9c509822849f5cb5d168d))
(k 7 12 0x16e8b14e9510608941a2c4aac4bb3d0c14a8571dc2ba1cd74585753a3427aa15d85bcf6122262c68e671dc5ca1c57572d710632add166d0ab274ad9a83c856d4cdab715a9f9e8b70a35693a9f146478835b89d235112b53f3d8b8ad1025593e9d0c94a891d744aa434d46c544e9224a8a11ae5d40855a753e534812ec7f28c5d9225199c79a9a790f33b93e9d46cf54ec5))))
(br 137
(br 138
(k 7 11 0xd72ecab0a95d8a5255aed307d52854aec5da9d1a558ed10e5b912a51ae95698ed64cc40bb38e82fd04d9b576ed9889135c36952bb9ea845488f879422dc8f698fd4f48d14a7e91b0f14a4396e295aed34589b28ca12eddab91324f54ec5)
(br 130
(k 6 10 0x264a76283dbf693351734103ed1d733927221ca75d86d1728b6bcf423516505da62b0446e829c89d09d5cbb66a1625b94ed715250aee7acf)
(k 7 10 0x29de33d0c578b340a55c95ad388b549a90a4d55a2b52a15aab608953259e19c4dc9556aac56b4d4a1e22aead64cc642ed14123ea533e7214e76aac22d4a4a88714a8b5c8d756b4c22ed222e7a45e7ea19a8d33c456942143352361e78a9c508a3aeda6255e2ed27a1d4851a655a9434c8d5696219d5695a3d0662fd)))
(br 113
(br 130
(k 7 11 0x698d35dc545d8953153f170eb29452a7e2e16ec518aeb90827a79a0a12a10469413ca7c833eae44253ec58acdca08ee5383eae453532c59084eb162227b1184cac5581ec8d33a84c55d884a84c55b8a0a128ba7c872122e682b7528bb1728727a2ed8a2827d22d729f1213e95236ade2b1f)
(k 7 13 0xad15a69b544d61e64b144f852ab5562b5aa27a9f2acc962c242347d5c8324bb4394e8d0a71e61e2dc87699f6622ac5b93e2dc3ea1d76d39e813e7d9b85db4e7ab96a8a1668425429f04ccdd174fc3c5bb258b15115a0831a7d415391529d5626f150b14fc7da61633107d95852ac6629f08d304cda481654ab198a9e1efd))
(br 143
(br 130
(br 158
(k 7 10 0x14a33d628f2aca724655adc2a48b5c8cf588872127699d5622ca95ba0c5c88334ca13169a11a7f22ca98aa7c5353a1b495589155c8a0a2c0f6a1a6a469d13ec55bb5c8b94e13f171528b5c87b0db1548ccf5085caa5aa1b4a0a1250d3427ea25254efd0f699528a711a9f1b58abb)
(k 7 12 0xed29c67ac43b49d5b82253ecd235761da7ecd444d345d90a2144f94ebba991aa50cd3b66b2309d3b66acfa4a841a641d5cfd9a9493e84ecd62e256449f433d0a60a76821153053e22d2a4ecd44589f60d05dab90979836d13ecd5364245e6ac5))
(br 126
(k 7 10 0x69ce47889f35da73d0d34f8f143cc4648c93c4ce4c4a132498bc50e09f9eb4c98bc5ae8b12a5084f562a1236462b59215a54cc444a4667a553578a9c34d72246a2949a5ca469ce55a4545b94e21ca746c8c2c56e4fb4e7b170a122a9aae4469314fab50e091a1d16ad1a6a59e99a3c434e625927a6d06d509e3355889f1fc8b272296a1989239eac4699230cf3178ab52aed)
(br 138
(k 6 9 0x3b4cd254468588895bb4c2dd124ab25db3104da2d1a22ca12addab9109368c92352a66b14548b729c8b28284cdd42334c555858a7c4d93e45b5c2248b2e932b705d9627d4fb55a73d)
(k 7 11 0x75a567aa7053bae429ea6acd15a67b542ad9a6ac245088b156c1274a54d57211a649e287292274c134e5e4d4a59ea7d5a14255ae4649a67894a3259ead4a93529416ed352cf455a5433cc1a088d2dda626275917456493113eeb78ab6420b7aaa84699573d192294ab162d3242c94f8c94aab612ed))))
(k 7 11 0x44521424518f118252c3d2a13ef19ebf45289eac52a33c67c3d232473d508a528c9f2727ea743e9fa13f49484aec3d3a4450f46a2d720bb60a644853a60a9c4ea7b0962c1434cc9142448c14aa344585da0cf429d1ac58a88dab44a9156989587a2c7889587a9dfb31))))))
(br 84
(br 122
(br 139
(br 95
(k 6 9 0xa321e193297ea2c5151aaf13256a8b2d242247298dc1c255fa22cfa4a487a5448e3650d5f4546a5b1508db24fa2665a14657c9d1b43c3d92d2caed1a43c46abd1b4b55b31)
(k 7 11 0x28c35aec2c5764b546d72622c85729d2aaf16527cd54b6423f4988fa6bcb5622a2a4bcd1b0d796ac456ada98a2a9546c3c569aa214d52b4a2484ca4f42edaf1b12a588d751cc45da1e0af9fdb54579c851a354378f6b11765194e2c55e3d0d651d1426562d796bec6a976242852654a1626aadc6aabe462dc9f4860f0527a28e621b4a53f515147310af23cda52cb6a62546ba8d1a4fd1b41456a8d3ec9))
(br 125
(k 7 14 0x11314b98c3c5f93e1a4d527cce27428ab4ee13ab12b5af1b046b5c649af3d8d89ca8e2b5af1b948588671dd470b2162ed4f1396cfc5793e43c82a7e4e234f309f5da14095b6a7b3f48d1b3933857a348da7cf312d236629fc3cee12346ce448d1af3538a503fc8e36b16b8930d39f8799a70f98a7ca29451ee7e1776598a468d56857a342355ef335c215e28289328cf346a7c27e9fbe82be474546ab60f21)
(br 83
(k 7 10 0x829e7070f115a8d90880993270fabb82c8c3ea0e11a7d5d92d25af125ac99fc4c788af15ebb468d71766ba26f11464ab267f1525638c90a5b139f92d485124852d4d490a6b790f646a424bcb1969f4d791858a35218a92311af311a64a547eac491afe630f)
(br 76
(k 7 11 0x10b2630f454878699f62a0fb3190bc469906478da3ec1425ea526913226859acbf56869cbc419927f3e90b6bcb447896aeca35f93f17f1b0b645c3c91a628aa42d33ba0e2ec5f9561f5071b43c3493e978ad1f642d35b898a5b1b43c9690778c85af4f1676992d91858cb61e4b44a8fa69bc4369464ab242c51e8d8a86bcb52726296c3e561e65261e7715ab71e7070d34f8d35b9f48aa3c7890746cc6436b)
(br 69
(k 7 11 0x2430f1a64861e3c4d343d1e48c7b5f99c3ce1e6987b5f9dd0720a48c83788ad649130fa56c85a65fadc485a687b5c1a65fcb6263c4c98a92d1aaf11073ec1642295210c25c93148d7e671123e890a5ead17e419f4c225a979ad72b70ad288c9528e33d9dc97b5e1f5d)
(k 6 10 0xbb0b741c6c719070f2462fc9f2dd0648ce320e1e2fcd720e9f518f1235760bb3dadc56a7da72113e5b8b735d764552d4845da3c9f699473f))))))
(br 130
(br 128
(k 7 11 0x44e826f3ec15efb29cca9d1078d95e43d1b2bd4a2bc29637470eb66adc8dc1d1627491cb53223c41a7cbb19241adcfa1772d2bc9692357b34939238788f75a754f2b0c99e8994e419e8b2be7a4515e5b4691b49c5f95f39668879a6b724641d239eabd3b17)
(br 158
(k 7 13 0x1fa8b3ec45ae42e53e9d1f6951a65788f2bc3eb4c6f5c9422bc57a0e71ce5063f438d1ab913946a844ea6e7d4f8a523e8d0fd4f888bec889fb1f4684b51b46bec69c7daa891fa9ca844b4d32d92d9b9f57664c5c0afa5c5c93a9e3e041d2e2f1f5c88f0a793a371f4a841e366f1d693a9c93a5a8d9456a88dc1dfa1be73175089f2c61fe5abb3ad2720e5b8a38bc6cfb2b)
(br 164
(k 7 11 0x10725a7d20e8b07344d23a59d610a46b8e1ea73eca5a1e759073ae8aadc5c9688fcacd344d1a4ad070ca9d256fd458d510a52bf48d2762e1769cc849d1234693a6acb5f62731744c4497f1f2723f53f0727247e9a56c7f7ecacfab91d63ec698db179c8838677dce47591f57cac759a6c9908a533d133ed170a195a73078d83ad4f2b44e1e45d1f46dfa95)
(k 5 9 0x4b66f1707d2ee3e26ebb7d8319f60f210de21e8dd05214b4fd4592124287a37414b4fb2b))))
(br 126
(br 139
(k 6 8 0x11f25a9fc4c4595e51a26455355fae48f8cf4fe262fcc983d242b54e5d91f579152545b95ed550883a353545457a36955f915295933d)
(k 7 10 0x41c8d8ad9fc4c9888d95f312860e177136bcac4492a43cc95292322671c3c4d93e5b9fca39f9f4879c68fa2643ce31923256e15b416bc4c8da27079f91314b1b236879dc64adc44de244e1ed72368f945355e291c1e568b058a5422cf64fab57e27a9bb8d0f47c4e917135085fa253127a98c4c3d94944885254d598c3c4c57e5092a6ac1e560b187b8d0715a11a8b7894264c4e7ea7))
(br 138
(k 7 12 0x8ba346488b45d1a950b7699f4559a634dae648ab08bc7d762828b45daed34484f9aed33ecf443e26839ae06f9eb5c8d4586bb4cfa12a8d141235aed38bae415f4155871a2651d04a0a344588f4ca7ac99f88d0999eb262f011e22dda6468bb9e85d11a9ecfc9ec5d4244d074f446a2c22d1a2364251c5d72d515613341234895f82be73175092311aa12ac8788d5fc5e02cd)
(k 7 13 0x1d6bf3ec41ceb5f8937dab45f8fb4b54a22ebf22efba2c048f8a714e5b94256cfe264c495cf40a6cbcd68b29c37cf60e11346a9c999889929e3ead909310b789a0e4c42bd1a5c9133d8bb4c112a79ebc4968a745e7a4f52d2623c67b3f13f35568988a39f99f2d5cbee22d5)))))
(br 139
(br 74
(br 87
(br 140
(k 7 11 0x52c79cf433d3a19e711065f9855a2732115b4b9a8d33cd271e60f4619cbae7ad51f67987593820ebb43262f387bd43aea6a192795927a39431d6284db3d1427da868d20e67a76730528e175e60a533ce63aca530c84398c34b49d5a4fd2341cb29652aa9446b3c3790647d1a47da6eb9cbb443e864489f83852d0f31d0c9ea8a9cd4d4a4e646cd)
(br 122
(k 5 8 0x98a2af308ad0e8ebf257051215684f91a11a73b39172179bec9a8f39088d0f35d9893150e2b0f)
(k 7 11 0x173619cc547e93d8aa84769fa48c31d2e2abf0a5c568e95c1411b3976a0a4e5237e89c9e654d4b4fcf4588a5cf53e3cca5ce51b618ab4c7e8eb8a88ad2d7e3f6460a19ec544e646fd6993913e95c7c39a2a3f44ad4b41a473d9ca8427b1b4fb160b0705693f79cf59a4e42a691a9298a36724fc4fcee448a532d253179c85da30483867a0c9f9ece60afb)))
(br 81
(k 7 11 0x1931511aeb1d65288ab4c69a95ae1dafb0754191541cf3054fae4528cf4188ca7da648414efb90bb4679a6fd27e8da9693bd51a2eacf3d592ad20a1fa9f69992464fd4551ac10b27da62192f58a8933eca134c3d4fd334ae3d5271b0ad498fb27aa122b312bd5e0e12756bd43d6824f91afd608fd15a3d62b57047b25eb2720a7ec6d9ebf)
(br 105
(k 6 11 0x3f4ed79ac43f5724156256b5c7e8fd1faa14146a9db19588ed3f55a9f1053f60e3f5828a9053b4fd9c8fd878fd45542454c14f898bb48fbf55abf)
(br 117
(k 6 8 0x232ad23282ac45c95acf08d2849d5c8ed0f376c644e6324e5c70558a3c87849bb5f615aed33632274b9046a4e32c182a7c45542879f610a56bb4cd13d79b16320ce87a2cc53060aa7)
(br 69
(k 6 10 0x28456c64799ae29d5afb3240ce479af055c87abec9ca57055895a33c7aa0a7eac47e926ad5fc6c8ca0a7ea2a29c4eae47e91ab11315fab5eb0f)
(k 7 10 0x19e831eb053ecad0a7648f57db043d6a2848fd2c44c5437aab582bf1f658856bed3e20e58c1456bed260cf24e0ab12b483849c1cc133d623f55abf39c6c5c95a2c5ae182a51828aac51e1ea933cce34f8c122ac5538455e671ac420d62bf0c12c6862c5e69f1823d6463d5c6a72d9052a267bd49d3f43d4c94254ead115509093f56256afce70f))))))
(br 79
(br 105
(k 7 11 0x3542bcbb82935484f2a50a52ee0afb0e33e8bf0bf2c62a7d6a88a9f5db311c64d46d9e93d6a88acf4bf7e852cf41b54a4c50ab12fddaa10c11d6714e845a7aa11129d6a82c5d68513d50a95db190712fc3eaec2357ea116e9d6ac045fa123ed352964227451a94758c8bf7e91f11945ac4bf08094b8ca24ae4b52171a8daaad)
(br 81
(br 125
(k 7 11 0xc13544d4a55c8b960bb4ad24ec510583862b065a50c314f56098e3650c9da94c1939192e4d51125cbb4485daad7595c4fd123160e26a96907446434b17256ce4a1c9d4a1633d2e4ed354ad759ac468b94e89a8b941cc1829c5217694346ca4c9dea4fc60a358a930eb225aa294c17a81bcfaa53058a4647ab043ea95dabb)
(br 95
(k 5 8 0x2e493ab446d2756bd4ed0cd8094346deb151fa8d931abc1c4651a3d55ac1)
(k 7 11 0x304a5ab426210f4b609d46f96a42c524e50d4b2772752a0e15ad575a0c8ca027a86f4dc835c883ac41be0e41ae4fa2c4b93051e15e469193d506a53068620e41ae4c16b88da4e832351541c4851ac162c148a9054e889428fd4054a1768d17660a95ea28a7ea14a524e359c6f556896a44892748d1122951546aec44884909486973d838a5a254a71ab58ac9)))
(br 113
(k 7 12 0x11915a414f5588bf485050fa2b57207daeb54ad309211625fcc5352350af515b50d731545c3c8c99256e0a3246288ace59aa19b86acb43c8da8286d96c557e19a98cac11b217a9490c7378289bc559b5b87aec43c589392ee7b196a851543196684eae450cf455d1e50c660aeb)
(br 121
(k 7 10 0xa5abc588b12e5aa47c9d2148b56bac759da3ae5a2bcd5176c59e856b54f590a3410a6ac65d633449e7aa5c655e4dc12d52d2ddb195da84485da485ea49d21314f55792d27a8cb544654aed13d9fa4e294c190bd576fb0d58c91909d1e6bb311072d27e1e48dadc85eb0f)
(br 73
(k 7 10 0x464f50c18299b2b3ec7aa0a66d0c3d507828f5879f71b20a8c9052869648460c1421636f57d8ad3f4cd3d57e13b0520b432363f656215f621515a1bd61e8b07d2757250856c8427573057d93d48442ac47691a4ec1450b3632eb20a6688d142ed336323acc10faa50a53e8c12957250bb5f609bd6cda23583053358a11b0f14ab091b60c14294c18dbec5c88560afdeabb)
(br 65
(k 7 11 0x2c48d3f49d0ad2c5f62027aa960a262404f58a9b45c95a8924282962a5a99314561e8b17256bac454d5988ed49d155098a4ec83d2cd60b258d1c8c9ea46e0e6b115a5c7ea63b4f524f311059c93d4164e56d1fa5a9446a3e7ac5686af)
(br 161
(k 6 8 0x17e3ec56c0519a5a2c8c860bd57e8291966c3c38a1e22a38c151a294c53d47ac5505648ad3351f46542af)
(k 7 12 0xfa44aec4ddeac1107a5a6eb91d63aced31696908c56688b2bc4654a6094b4dd12bb3ae0a8d0cd8c85792b5d96e0a15f071770127e839d719a5882aee6ea127a8298a2bee69b8ed4541f577051155db1696c90f5908829ea8b27a90ab4c18d811b3982ae4ad759214b43ac891e67ad5232ed27a609d64b51305089294c196a42f55dbec132d54544552d6a99a7ea247ab0576bf))))))))
(br 64
(br 106
(k 7 10 0xeb11622d424fceb08352a1d46b90839cc4f4cd80a2d420fa4650150b3d46bf08cb4d4a21e80b144f602d34e92d4f505272fd40542b708917eb951882a5a4fc48cb51ac553838cfb43ae4c527b010a718a879688b106b70fb26a1ca79ec654abb0fd508a18384ecd5050a51a69d3591e50cf60243c91cb491c15ea11f5294b50cb4116653154a40437ce493bcd433d27632af)
(br 70
(k 7 12 0xed3f4cd12d2333967c15763b445977055fa84418fd107056b91ea51424787ea95ae60883983053d57ea3019e4675c147e91354ce382a95763ac4665abb62a9c7699a14280b354a12795a725dc64b91199ca84888a548e73018288c9e414f235dc1479a02cd6287d9cc87a4219ec93ce5b4b146308f353c9deaaf)
(br 61
(k 7 13 0xbb62a9c2ec857685dafcaf66866a5abb2bd8aa1082a8482b4d6e33480c14359f6f53155e9d083578a15d9a64b42ed0669c66422ec5bb4e26284b93f44eb1443d5ef53c880bec4055ea166845a3c93976a71013d4c5224a120e46a19a6af050a9d7620c2263ebb57d4e0aa5)
(br 52
(k 5 5 0x4f462a9c4299aa31ea29d8a405a615f05315929d)
(br 43
(k 7 11 0xa319a7e88567a8457a747e99a20cfb1fa66a84d331883284d39da94508a16689ea5a8ca84b9768b917657a0e49c852c242aed9ea10a157a760a182a313aaf7a83054ebb1e63ad92af6281fa96a0c6bb4d46b927234daec112d8c8a1958669faa19cabc628439173d11643cb5f6698cf1fad7418ed2133d1094ccb4fd50aed4b53)
(k 6 9 0x57a7457b34f524e3d6429cbb4a4bf4809eb451ea4153a668eb2bc4394ebb62821d7657becd319aa152cf44e94a0cf5dc15428c8c11f6a57a853aec8f9e641abd8b2d))))))
(br 122
(br 135
(k 6 9 0x46452cd43548d919c611b494c5e72112d4d64671935a1c142354e4c81ed773107b52d26c156afc177314855a7e92115a56e823ccc450d5b19ae8ad286fd9a88ac8ce3292a7bce5ab1)
(br 141
(k 7 10 0x3543eac48d252ad01f526b160cb415a15c8752cb6a6234304af5351b248389d608c12ec830de41ac45d9ae8d52c141838351943318bb2b4b10c12355abf4985dcf424d832d0b127aa55dcc6a6fb13d808af15ab76485151aad0f246ac4b727a46abc2148d1f5623548d56afd7723)
(br 159
(k 6 9 0x1fa3ea87232624c5619683ecb4fd2b682348ad286af46b246b8b12bde65852344c5295e47bcd762ec4988f5dbce42fb)
(br 165
(k 6 12 0x2fcc907d9e8c9a1a53150f34783054a4caec525768d17656afc9194615ea65251ac9b38678a9d8582bb0af60bcdf6182a33cdaf2d052d5d762fc8d3ed07569ae23483bede721)
(k 7 10 0x17f430c28a861454b32325afb0fb2b9c667a026482c91ec99682cb262aa30f3586467d9233ec30646294c133e77610a77dbce5a1c68311a2824b692a53e92198c8c4c5321832d56afc2a6cf21d4a19e9917ead19e48d0ea596beeaebb)))))
(br 86
(br 106
(k 6 10 0x83afc8997ed328a9a88796bed090a1a2a6b0127241ceb1e637cc6422b63ce6321a2869dbc23642bb10e36bec5f8eb43a865a1626690e4e9b47116e5fa2443a866b19)
(k 7 10 0x4b4528b19aa8b1925a5243d94b21a29944d6324d448c96d4e32a557a8428b572031b91a0e2aebb3dafc1a6b14f49acfe3225634e7a9aa84c926b19849752fc46b4c47e8a46b24649655151a1547599446a967afb0ebb282a8fb42ac66a20c52eca8d1954b1990bb448c3254b2d17e275a7358989ac8c236474b0b15b97ed38f91348c0715fd14d79cb4e0efd))
(br 106
(k 7 10 0xb714abb17e454fb3112d95a1e3accf9c9077ea2aa11078a9137e92d3ed0e90887519393f483c5542b917e66a7298887d051513a50ce60a4145092b66afe8a15315e5b97723a4c6e7a1a6175433d2766b01023489268cb2d1e696a433d528b74e866ce50f0e666cb54319)
(br 102
(k 6 9 0x3ce127e8672ee0a4e48aa4457bcc8a9237eaee7aa10eb958b72bcbf0eb3397e57a867228450a957719272a28a10af46a960a15f2301651b3950afe2b01)
(br 118
(k 7 10 0x6997e4559229469c54fb311e64ac9690a34e2af358846b257e25b134ad3120a3f54b3d5da8410f2d5289d9a9232fe2a4d452cbb96d242960e2967a41ceba4ce60ab916e58890a729d8289d3a8a113f50ac50a58490aec850874152132ce54b19)
(br 126
(k 6 11 0x82b24d305db5da650592a517e2957606bc14d38394a7311b150da52aee7aa10d75194222aa1468d30d79cc14854e8d31a6451069d1a6799768703d91b4b82a1e47c9685d9ee7b1369b5d4ab9)
(br 130
(k 7 10 0x2e8a136cf42e5ae7d0b93e890ae65a1b4b9292284d736aee7b5325a2e4bb12169b5cfa404d70651f50ebb9e9ec4f5424e4fab11d62be024ad3943c4063687afc41abc4e67a4552d22aed422424f49cd250ea50d796a84af5ca342de7a2c46bb4c64bae328086bcb480c6d0f1019a8c14796e6790f26ad36bce420c65a4a15729d)
(k 5 9 0x41c43ca1468d796843b4cbf3ecc45097e69992838b92fdc6282d36bcf49e91b01)))))))))))
(br 79
(br 144
(br 122
(br 131
(k 5 8 0x24e8dc1458d1620e36f10499e68b28e7e0b17890b538d8a33ce4efb)
(br 138
(k 4 7 0x116699b4789a67d17262a3462b8c69a1ef3)
(br 96
(k 6 9 0x5dbecbf06d5f8ed3ee369320a8d91b49df6a31277d9271e44ea5afb87bcc0d23eced38ab4348e29d9ca4e1e576d3)
(k 7 11 0x1e69d3148515e628fa9903ebccaf22e1e8d8f149da6ad2362728daee0a2bd1b7d87d3ec8da4cf38787d2b42c8fad569a9429e76719e238c5051af38789314aa33cdf63ec3e94a4cadc3554abb2aa8c9e23ee4ead69cfc4e8a3b4d5a14a46aed4e4ed277d8f37684ea4c7db4c46a56e315b4c8792354e4ddf6f38789328c78d4c78976d315afb1f669bb63731))))
(br 98
(k 7 12 0x1414657657a348495e52d375db243f90a60976fb08d9f74d4c5153f90915a9e927a6bed5e831f64248395afb3f8469bc93bed76930ab9588d214cd42632324859be0e4b48d10baaa7a215ae4f64f4d11a49e9aa50e24492746b049b94b58e7b077da8c225314566e2acce4c49bc55075186d23456a248393f41d13095784cb2419d120fb378aa3576e3)
(br 86
(k 7 10 0x75a0ebf1d65160ef126a8f8ebaac64649e269820e8ac926275bc478a6a4a88d52b4e3e1d6529af3d7d8851129fcd49abac4690669a9632ed2625f91f698eb0f33f837a655e0c641d4c9fa7af345c1de20fe41984849166d08b419a67114e28e53a0e6145a3632d5)
(br 92
(k 7 11 0x8b0fb0f09338c8f91f83a2d1a234834e94d1bc8a8eb95b8c71c7c18cfe5754652d17073e8839f49b93983a4e5da3446d4a52d12609d64e60e93a75f7050da1765911541dc6794688aa3283a35162fc3adc683c14fad5)
(br 74
(k 7 11 0x3042fcafa6897bedd61f6af8386994d849f653cec5361253b8e330520a27aeb789a61b49923309579075fb54215f6162eb13ad317ea32327d9199cabc66ed21e788671db39212d58c8eb1d7191d683a8d7ecd)
(k 7 11 0x34c082bb34d4a8abb45f9a678b5422a42b04a5768ed17ecd9ea242f8a7759aa46875a1429cfb838a334d8229d5575c148494ed54e80fb519a6c11d68582a7420dda20cd31daaf2ee9aa514a42b351319))))))
(br 154
(br 125
(br 86
(k 6 10 0x3ad0f06bc26361466a8f52d88851d1ca735e334b13f3694a75ce4878ed0a28cbd6368510f8093d56e1327)
(k 7 10 0x57976a535423eaf2258a29d4715e51c9c2bca3628f48c9ea28c792230544aed4b2d0af2ed4a15e5da95ea1eabb2c43cd76b96a90f1727f2963ce4eaf0898290ebb629b44a91947c80c9d5e1478cc6d275c9196a93f25f0f2624488552c6dea28c87a4e3c4a6c9d5e8323693887bce7e49d46ab62a744b496d2d3f3ae32274850d78c8b97a9b449cf15ca24465625cbae36ed))
(br 118
(k 7 13 0xd3042b4c5cbc6631b0c182bd48a8b9798f39382e60a78a5a838d8b9172f1758a122a952b5a71f06bcad4652d393343a83528d2b1523ef3578b91e6a15d83a82fcb1a1c553f2865fd2d0aa12b5a60ea4e8bb2c50a5697c4a93a1e50a668d72155a891062c5a62ac83162d3a182c5a6b7499b63629612ab923eb1378ad6991f5fd5ca709d214f25f8ad69addd719)
(br 132
(k 7 11 0x12918b159b8c52230f95b8c1a6d593896b162b0127a0c14a9b43ace26088f35d0a9d8292d2c4a58b141a75aa35485156c1628a31169e9474b2155a2dca9a9d571472b2aeadc6c4dd124dd4223c87a84c5abb8c5a4778785f906ad4584338c6a95a8b578bf51d0d9b19)
(br 83
(k 6 9 0x3c4455e7270fd4154a3cd8a0a18cb8d9abb06f719e23357eeb15a668ad33656458ad7584e89d2147966c66863d5e614a4abf442ab49d1420cea18cb35c70f)
(br 76
(k 6 11 0x4141831f82c6c305314dc98adc3690a789dd277a89d079959dd2780c3c8092a6698b1109b9c6a1668af34ce34aa6238d8a3160315)
(k 7 13 0x29638e570f27a66a024fdc66ba3e2be6f150ad336326bc6c2b505172f18893d4c452c062a29441b542e62a6a9ea6d1a62c5069d29675ab45d97e3ad5a20d6ecd8c871a0a2fcf1339153c56eb987866c647a85fab49d5cc3c2e452cf60a13a36b54a98eba1b36331b2027e99a0f236a967b15a086ac04ad203150f52b5a62b57e15ad36b8f117eb735e57192324adea2fd5a8884bdeaa5274ad5cc3eba8b))))))
(br 130
(br 117
(k 6 8 0x5053d8d9f449a845c8a4a9e1ee30da2e4bb468a76693a5749d12671adc96aecfb011da50e4e334a138d4f19)
(br 131
(k 6 9 0x2234b1264195e51c9c78837906b99c8579731f2841d4fe6b98aa31821f49d5c8af215426298c22d4262a4e831b)
(k 7 12 0x132539db270fa809c70f2124251193829dc7418787735c49adc5baee364b488a334b11f4c94e13b1976c9c668b735e822dddb1b2c69695d286b729e0225b3725aa771c3e9a8912d29262c25765050957884a4caf212a39388486d7698c3b47da387d629aea308e1eb4737a4ca39164255e838d9390ee53b8c38e9a38e830187a94424849b63246d0f7a887d050906d1668284cb58ac1)))
(br 118
(k 7 10 0xbb28dfa3d65b0b085254f5648f59693d78c6c2557e1d695648eb2ec9ec9d430912746d0a46c66a8d2a27eb17a8334c6499071b0cd24d42bb17649d06a35294d594bf0bfa6b3479a9c668f25faddd719)
(br 122
(k 5 6 0x146f11622c533271e31b25f1909394f314a841cc441cb5630f)
(br 126
(k 7 11 0xb9050abd4b3d0f18da2209ed055af1838ad84a8c9895641de22944b53d529b542b10a322d5a107519453050745ab4ea1430710f46d5a50cc50a2e487a373141daabf045afcab569073548b21ea713d52c2542cd15628d7e2373114f077883695f4129453d361e95)
(k 7 10 0x193094b4849114645594a60c265aa3096b16225050f14a62cb602295452dc3f8f22ec71bae8a62a9e322fc20ca152cb612cd0368f266c3e023c45fcb62284816266a0cbf5ba2c568b1334bf96c242ed7e53477085509e27b66a9e32d5)))))))
(br 74
(br 144
(br 118
(br 86
(k 7 10 0x39b3cd723eeb34c6ba8c1851a0ee6152abc3acd34e8fe4c4fb156d751941234f157d9c8d8a7758a70938d9d6cf4e8eb06b8cb3c46992a735d463ac46992cf3f87da3e8d57cec0cafb5291a1eceb5f8a53ad0e08d75afcc91f6449d6f1538f1325ae8b)
(k 7 11 0x33c6c4f5aed319ea31d65183adf61547998a8d92bf12b27ef320cfe24667262d78d898a7ad7698d33ed2b11e438f353c65d6091c64bf34e726728e831a6f345ac4a6811f3158afceb27a7a94755d2354c23e81529633b33632679c83ae722c4a59d8eb45c65e6af))
(br 102
(k 7 10 0x6743c19d1a55a1ea70698c8eb7d95614a6511f1bdaaf12ad4ead1d6126738788ac3d561078d9cceb126265d68b5694d454554fb46c1c41cfb14f1946bad46bf24615646cf62a4563e11aaaafc53932f18394914a83d5448d07418992955a55d2719c46c1de73d7d88308348df6ad2ac41c53c54539f7239c88b0ce2ca9ca990687bee9a8d06133a721bc8356a9452b5632af)
(br 122
(br 86
(k 7 9 0xa334caf17e4685fc1de28b11a41de214f0f06953c66f26b14e14643d5ea70c28b4695d595e331045c1da62366f132d378b5c34eb6596262bc1b526d30d3ada2e0e19f6f19ebf21e57a9cb2c9e32504b11ec559074997444956438f641d63657883d13f4488b8399e5514a2bc8b8399f6d10751883d9d5e0c30745d151afb)
(k 7 12 0x7d15ea70d3235722357e8b10733d72528a560bec33c379573946d1e2c4fa574b32b1322fcfa15e8dd1d07459f6831f6558c15391611eb92ada648cd3464459412360efb57bcc459f611b1514a8aac4c147860916b15f88d11a8b11a9915b33d1afb5788b1e43dafc57a349d53c3c28df6126a3698fb0c1126fb4ec3d62d7))
(br 106
(k 7 13 0x28d0f1a6ae83cc8345bc4d39eac443cfe699464f55d45ae429d3a06d95c141b4de43e1212b43cf330a354f19a68eb2aa98c1eba1e6185071934c3cd4e6788b83bc67aaf0cf41d31ae919a68cf0af83a0e7abf0a728c07f53c64c2af0c28b4686d28c83a2d7e20e8b2bda62bc1646183a2c2bd4e4c81ccc30745cf5e2ad)
(br 130
(k 7 10 0x41c51cace323e3ae56146d7839f435e3e35e0e8b20e41d066bbec578e38f8af14ec935df683824e1e51b5ca6a12af29aae93aa795b1448e1e535230b13693aeb7184ad5e69d363e17f3917ec90b18d9a6d77d92b4e4d72fc4593ab12824e5f63ecceaf83d24758a9ce5f619ca6c24fb27228d92a79d8af424a771846a566714741c8558a0c53b251719)
(k 7 11 0x464558de4c95e53c3c78b5c558c93ad4e29c55b5d461d68357cf407d29ccf0f132d360883324d75193d14f1957889c3c6bb4cc902bcb28d9c8b12e98319458ab1926ba8c38e1eaf046a8d9287a9d8b15))))))
(br 83
(br 135
(k 6 10 0x919d6cd222274cd18a57d3632d5139a68af316ba273494ec14306728c8aec8e62f515e1aeab15e8d08d569ecc118257a96822bdaa2bb311e260d5562fd)
(k 7 11 0x11a50c1cc11054460e67bc48398309246414d511146b360e6791f445fa414cd84abc918c98482c9ec89a32b12bde33f039d0e0a3f505888a52ac6093d83afc519dac9416123d453542ed0afa68a533d43050f6cd8cc9c2861219b117883c5622857eed1262fcf63151acd8c88cd148cc9c60ce445982849660aeb))
(br 87
(k 6 9 0x43d1951c9188d78a0b0711ba39053f60e3c4f50a18da1f0521e555312860efd37d043c50f7a95d43e0a9920a2ac9ec14d53f452b366e27aab0c555a2482a7aa53064e3547ea860f09)
(br 95
(k 6 11 0xeb9ec451920f0908b8c92341e12d521e8da1260877237074593942433a0f1b49d47051078d84c61e8d982b1182a33e8c1162499470784824e370745bf44260e14256963097588c9cc84a8e4eed)
(k 7 10 0x13f1eca53ac414fa45878c6ceb2332776ae43b64e3f48cbb4f19f88b52893c15d6b1093946c97a9fa3ad0f49e0ac108b8c9271170f7a8a31627d16283a2e0a1d63c5078d8831427f93ae48dab5dacf0ad7891344478956fd15709518a5bb4609362e516305470509ebb4f556962f10cf5194133aae3613aab15d588a0a4c49a2d730515658846a2d5af515a116935c90955bf61ed7)))))
(br 86
(br 122
(k 7 12 0x2468715e51c1cd706d438f348c9914a87ab923839aefb12305dbf8eea7cc5075ba0c83883a5e6f1f46d529321ed0725aa520e3b8c2515bb4c2147d5389321e7b2c6622369310ab16091b838fb4c44c4c27dc1d32bf0fb538a71ee620923d8a2870f1214e25152d30a9e461f691a1c48cfb43cc2a7528612148dafcd30aab6923a2bc454e7e27e9c954fe5956d97857c8c87a2bee0e8d)
(br 106
(k 6 11 0x3c6aa9187f98c4c514093a39c499a2cc44ad2f388fb5507f98871358389fcfb3d78c1c27aa7919d60e33d8383d9d64bd3f839c42c82fa9cc28daa85ad4b3ccc28d0da2fc8334ce20c36546d3e6319)
(k 7 11 0x41d6735aaa2dca78fa94aaa8af12ae2960e214a51950e55493294b153bec48d073ac8a5196e1ed264cafc2a679b24f134e3e14a8735df61e27dcc5352622ca8d1af3d7d9a6a5898ada6275d943ac7b0aabf20ce224d1208724ebebf20d0b351060b28729d1a32a9632ed)))
(br 122
(br 107
(k 6 7 0x20c98a7e83b4c87883d4d5b698831f753272d35da94878a310a5da95f627413cbba98bb7da95a6c1)
(k 7 11 0x2949d13157a34d30b13054efb069a95821a67da944e5e29d1368d5c8f12fc3e91b0f5899c0cf4da357217e789f48a9e28d588d515b21d1ab921e7d9a6c115d879f6af272b7529642948d5c85733d622942347d8a94a67ac68e14aaf838a55ba0c235721822dd267d1368d58846e62359f6872dd321233eeaecf2268288d9181647dabc4da60fb577da1c1aa7d225a6b71234693f27f537da9d4abb))
(br 92
(k 7 11 0x8ca82ae9b41e441cf35d505a65f9e27d2322ecbf89a3e83a3441c7da5634e0ed73e88ca568390ea520e20cbb8fa6d1a1948d0ae5891a8310647da6d74ec144648ca94da1a6a528cfa29444eaa98a6d1ad5)
(k 7 9 0x832ed32cd08f9ae76adda664a942aad343cf13e8c9274a522a34d4a7d7688d3c5ab3118220c828a742bb4d50bb46906cd588a72c469882b25121dad71dac932add3a14e6bd34174cda6abc6986697506b7115334ba4145bbb4cd9c8832dcbb6a915609954b19))))))))))))
(br 131
(br 95
(br 114
(br 92
(br 73
(k 7 10 0x2b45683ccce1af50a9cce0a0d33198f251428b9198b21c9ec349c92aa18bbf43554d8684bc8dfa2ee9d9a43ed05461f41f676a325d3e21ca5a367324f232333b56bec10cad3f8ad27d1627c1c696ad4b89cc5c1d62a99869476964767f3b13995879a0c8d462625361a951f58eed)
(br 79
(k 6 10 0x1163e9daeb31cada3e831f6ad8ed434ad1da7da5418dd6219f68ea318e458862333b5191911663d2c63c9ca9b58c70faa9276a39f9171393ec15fa1466f2dc5048651bb4f333)
(k 7 11 0x5792f17142578d34b842a849b13d7ea5e467b1da458398a7332672f06322e5ea0c8d5e44d170a0d2e2e45c8d2e25cd3131434d28ea828b4d84ce1afb266ed13345839ccd5e4b88ed1da7170a5a5e2e34cc6215172350a1c3f4ca568fa1f5d658c75d4c75b4c3f62e45c8d2e4cc48c7eccd16854d8751b44bc5c759bc1ec9721dfa7d3b542b7)))
(br 86
(br 106
(k 6 9 0x2973b4cc52d27b5d9ca08a727c52ce28b46cc44892f1f12e37849d2c999bd16a124622cafa58a0c6c49c3ce624d234bbe421ce669a4613f4ce4a93cec93c8d26fb)
(br 134
(br 70
(k 6 8 0x9da9c49a5e8884c5fa8b91ccc9ba624ddfb1725e8b822e62fd2a645d546391bec25755999534ac9f0fe4292f3998e4e0fe6313ea324e7eed)
(k 7 11 0x1338b8aacce5e2bc8b25e468708b549530e67b246970c639a1d4234c65075d4d4e7348adc8b9339d87f0b27325c85a9849e469d9fc4fd4b9da5c9da2c49d4b43d559d9ccf645caaa2ef512e465318b9199dbec3992e51bb4d2930d21332fa147d28897a144ed2fa49f6aa2163210b3324d429f))
(br 141
(k 6 11 0x48c8bb3c91a1c119a99f23f682734881cd23413e516b70fd8b8572153345cfba988b3ed1746843cfc43bf6821f48b0fa3f917392829894d959cdf2930fd4189d9bd475187d22d269f)
(k 7 12 0xfb2e9da652865e0a157cce2e8728e1a53349e764cc48696d38ba4c4b91f0f7194591948942b70de2432f4449345921465f6445da1ea8c9fb3334e2e8d1224b91a15e425d66343898943172a68ba1c5552250adce737))))
(br 80
(br 106
(k 7 9 0x1170e66f0e68b2662bcd353a2e2675d12673455168d13f988d348e4a469139ebe43e93f98893cf60a8c88bb4ca3a773324c4bc8e1afb09fa384b917474991b14e8bb4d335b87d8fa7b24c5790a6f08525cf649a2e46fd)
(br 99
(k 6 8 0x13945c1b6669f2468b8a0c8e9a2628ea4b3b0da9c93d38c8df20e317019b186f1b69a4e53d38c8dfa93)
(br 134
(k 7 15 0x1b44392673116325262a451d3b99a4697d544f9e4439273f20a455da21e5f613e95522a634fc4bd277d873455db61469249789da47333d9334f834e3ab727dd62bca3051d2eb31515f27246972668e8b79794b25f333d9cddb250a734d335b91748c51e669f2664ce8e91a1df61cc67a8d23046b3c928869f21d160f6b722e87399473376a149e88da289312e87075989ec54c8b98a3646fd)
(br 141
(k 6 10 0x33cb712b2ba4c49a7c9da2e0fa9321ea645c8b21c1e4da93a093f3d1413ee9a8d16e8b93d84869adc5489339be64b1d11722d0e54d3e34c735b88b49c1fc7da391622ea68b9cd26fd)
(br 64
(k 7 11 0x53a2f0122691a3e99a033d1179cc744fdda0af53a351d9c9399ec6414c45534da1473f3e951113bcc64f98e899d849fa4f5176c948c92f92a3a4251d0d38bce4a5a729fc95f24652576cdc1467cc963a25dda4043f9175191639c651b45)
(k 6 9 0xcf06f578fe8d12e34cfeb727e8b8d324e54dd67f2bcc6870a5a67174392b092bb4fd3ad4c538fe635b822e932ddfa495da751da3b4c6233333b4934587ecccd38ba368a73))))))
(br 84
(br 134
(k 6 12 0x5195e8d0a334c99abc16f7aa2cbe3f55f23469bc999f6164f58b8f53f6463ec57ccc99c8d927b08d91b3c1fcfa53891aa67d4b846e76f5266eb45adc9988328c82a23334bcfa9f)
(k 7 10 0x2027ac5ccf1eab70fd236aa33cb72366233c4badc146752359e25d6e733ecdc1927d9291d7a89ca8a8d80a0411aa39da4644c3e93624a9ea632345bf59e039d04fe7d1fa3ea2d6e3d446a249e875a767aa8e7e7e9f53f1b))
(br 96
(k 7 11 0x10d13163a1b2337a344352248d0d4aa1c0e6816787d0fa8112a73039d4e670d43825cfa810fa4ac344352a4ed1d3e4fac749a9c0df0d4a87d2550d26286c5d1a2243ed128d21a235021eb3b48d8e7d07d4098e4ee1a1f63ea1b3b07d9ea1b1739a55260e6409f43e8737e88186a548ca6286a359ea30499e61a1270d428890ed3ed1286a349889d9be1a46d0d7da55469f)
(k 7 10 0x9e735b93e7d1464fc6c7aa32810ca29c9f3ec341f64ecfbaaa051b8c853a2f3746dea25c524ca48d172cabc45cfb2ca8e1a8d12e9b8879cc97868aa9f6812621cdf71b12f9293633ce625ccf9dc354695))))))
(br 99
(br 118
(k 7 12 0xaf216a3085a2b31435461d442a9d26c10fa10b3ea1aa33a9069912342e722670b4d87910d3aa8d26b912346810b2386a0d320da7d13b1e48586849d6392a767d36a0c1e4962a89dc54f53e965260f72307b3993f5448b49cac4e4aac9e468ba0d2ab1127a98b94983ed6c9351892d8d2712b17327b1a4cb183eae446b064ea38588cc2c8585ca1a3caaa7b97c9c36892a54753ca6e669f)
(br 122
(k 7 9 0x29c999bc40c5d528d0953dab2244deb1035ab6831024347daca8e7612a468faa3858aacecaa9253ea06669f23a27d2a1227d5388d046a7e668bc35721942ab3386a1443e1a95266539161ce2e8d09fd053385a2e27c86a4498a1b0f1f28d9171d27a5063ac19d9f56293)
(br 126
(k 7 12 0x2347b256578a1899bc5884b9471746850a8cdf0b0fa4692a58cde9f14245a4a0a1959cd138b8952e445d254a9253eac43796349c3ac4cfaa185a4c06f9ca7b5b057a547d5489c9bd4341273172622c6675482be726f50a9d1a14e8d10a45a842aa9cac683378f6955884aae4388d5494fa125b1a0d0f4aac4368fe4588b6a8a0c3c34cfe458db394aa852723)
(k 7 9 0x3eaa49ca844f8516473143532cd08990f91a9d3210d48d270f50b548587d285264f93327c4f93749cec4989f24e670b8687d12a4f449c94fab1048a167d49893277334fa85aa02461aa34cc2c509065186f12b1199a7d9af1))))
(br 124
(br 106
(br 86
(k 6 11 0x49a47092120a9bc64a90a4c78c4d173f2428493d0f70991abc679135b87d9fc732770922d2625caf22e470f0872bd062773f22d261169316e49c95e2668cf2dca9a5645a4ce71b)
(k 7 10 0x29c30e1e45c878811e6aac357a54245a60d698b4c47d02c31ea4f4e24ac8d5e9927a05d45cfcaf16ed39288b18691abc9188b95b4dfa1a649c3498a4af110230c93459ce364a43e891a9c8b30dfb311867d93bae8a59fc8b25c6196e7398c361ea1))
(br 102
(k 6 9 0x2647d9e2ad0c37e8ad8685b986a92b4cb552028685b986a932d142661b0526222e7d91b37a4731a28651867315e813c67a28c3ed0956a1c45d4691a649fa365554787b0e1a95)
(br 86
(k 7 12 0x46c6523694865256f1aa884a7b1f0f146e83311e3554abf44b8e6788fb09321323878b725295a4d2345996aa0e691c3c8dc5c8dbecaac252b0d1093993f9494b1f66794709868276a9a2d26286273f126a32bde220c930954993ea3282329433913e5baa428d3e54d6e28d26f119e244a915245d4d6e54cfb22c1a61a7da5526738dc943ed4b39891c361e13e49944548e624c737da3636f5)
(br 122
(k 6 8 0x519a67d09f54a344ec8ec4cfa11b3b29298c8e1b0f1464f848c93a594739a55621698ea9a7d13e1ccaf8ba35531b)
(br 74
(k 7 13 0x495a6f143c50a260e67d92c6c284a313661aa63619e46d86a908b25d0e25d86a132846d434149449636cf1254c636c3049a85a62863717399135044f99f2578bf49f8a31cc9330cd3958d39185190f2351d17a5824e76958a32be8f257893b1064fd2c39a972b0a321e97238488730c9f1f609378d8478d264b4719e1cd2661cae3627c7db3c95a529313284c8c284e648d2e54b0e1f0d)
(k 5 7 0xa1142654348686508b8b9cd43450a17e849a56526470d879392a63705))))))
(br 134
(br 74
(br 117
(k 7 13 0x33d1cc60af3312f474193b0414df5792915769f74751a7c9993757d53ac887937aac94350219bd0f27e7e85b589f10b2b7689f5544fa1eaac7c4b946570f6424e6a79d853ced372b32b13f33829554ae2212594abc9fa36fb1163188594c3c1bc879f865458831d46f57d568ec3)
(br 118
(k 7 12 0x49cfc518ad146c99d94b91c2425e9dc2d5e3252b1470b9f84da8c64cee97150ce9594220d620b27b21d5a08730d92a11869f2763986943ab52e0af0b24ccf0de4999f3b1263259e7306f6499e9b0ea1d47364b0d4630c832b55f330518e69321c4b90a7b33d5a1b4a70b22aab4439869719ea3648c31622a29385951679fc6199ea39590b28d3f27)
(br 120
(k 7 10 0x13d67a8f2b1264959211687a3ccc1173367c44519f613e794fc43a2e6624a8769cbc4593325ca3a66a34f8831627306fb1a2c9593e49592a36783267e8d9fca31ea8b49cec21c4f992972363249f204ce27cf2a312643b4e6627e21e671948432662a4949aac9df70b)
(br 125
(br 100
(k 5 6 0x9399ca912724ead499fc43d4e731099d98624c48a7e4e24c8db0ce6a3)
(br 135
(k 5 5 0x30c25d874709728e7361cbc33ce61cd863d5273b)
(k 7 12 0xa30933990f3346c555623d84fd2f0b0dea7618b12850e912523367a1ec87988ca34c471949095d948af21d27a8964308d33d0c23488e21cd312e459ecb3314686792661126439a49f91c948c69f96433c93308d218469238a334c4399e7324cb37f093308b1ceccd34843a4449984669a4773d8c8399849f9a442ccf24cc228caf348ec4ce4624637927338c837927339493f4be4224e4e59aaab4245469f)))
(br 122
(k 7 12 0x48c46e0a9f27e1fb23578c38d857c5c9f12e7510e49d2c0ea835792e1d49145c8d0599d1c46e2e91822c73498d33788b91ccc3dc5d1aad0cf19e4fccc45a4cc39d83ccc424c7b22e674991c3c51a964c52926294a8e6626452676a79391730e360f64fa633330e1ec9)
(k 7 11 0x13e61d1c4987922d9e0e64b95e45d1d870f1872b25621e9651c2a294a4ce657cae6f1725615f33a38a4c9d254ceaa12c37abc8769c2caa8f22c443ab4a94689b43c849fc61a5c61a8cae26747163566a667c953d15a284ba468c33ad14ca2b445c3c929872b5c895cdc57d1c1d543310af4187b48cf5ab23))))))
(br 79
(br 117
(k 6 10 0x13d0d653cec95d1caaccc42982214a3ccc42b0d422a7330a3a587d7892e8ad1d72ed0854890544488a0b713e84090ac350b3454e2218c2ba0e7622ca320c1f64a4acea4298e8ead)
(br 81
(k 6 9 0x214b08455eac92ca34cd2e412511205525c9f47a897bd4fa24f2b1e276d5cea1bd4712734bb50aad)
(br 75
(k 6 9 0xf51db0b27624eedb1a4c84a1e0eaa1163859f67ec30b25c876a1475508d524cf13f4f51724cbb4fa0ed49d5c219ed5b33)
(k 7 11 0x1d485948912048597ccc46cfb2850ac305326e8e9d86aa44549428561864891214a70b1eb3b0f59f87d285fac38d99ca39369d9260ed78cad864ecc38787eb0c9fa7661a4e3651d1124cfd0a16693b56bc4b5902304ad4992120a8511a4a6aa82aa5153c68ef510e3c478d4d36214b961bb6668b))))
(br 84
(br 122
(k 7 12 0x26c5192e8ba349913f2bd322be2e6311721f334684cd1746abcd321e99a2e4615f2312997ccd927b26615e51cce162bcd30a2cccfd46899a355a8b918a388d56a2ca31925168e2355aaf8b9bc8d8a9ced1669adc26c8b8d8c99991d3267e22e5e2668b23b1b1170f429334744592e5552357d1d0f21e2be668d92f9fb251ac3)
(k 7 13 0x21e43c328ea9161b34234de194a282191657c8eaa8d11ac93d99ead2160f73b039a2e6669cbd6ef123a556a622c4598d3314e45b4d5a1bc95c441d52241899c1516cd61bac4596e6182368b474acc98b864a6f2511a4dceb45918aa88da2ccc5183aa5d873f13626c8361c6c0ca6f106c346abe16fd))
(br 69
(br 86
(k 7 10 0x1a63d6662ae5f11aaf919bca99a63d5112c6aabb66634d338b9331ea5f2be467b2a62d72f9988da667eb349791a1c91a5645e66a38f59d87ac8ca68f17acec9e1ea1fa97a39cc7a91b4fde33b12e78a1ea69313343832ccdda555ea25f331333d9233b7886334c78a32aaccdd6b7)
(k 7 11 0x78ccc1966691899bad6ea728c21c93428a346b042dcca990834289146891133a2a2a8326cea1fa51c933b62a8d2c88dbd4ed2aa43d1b4cdea24df6d51daf13eac44690a4b8851d4c35186a9d451d863c59e1d7474cd6e851237e887ccdea455da8d4dae44687b33c7e9dac321d0a6a8879ec871dacf1e27e833d0b2b76b0cce0619750ecd24621c937db5522a1))
(k 6 10 0x78a8c3d51ac91da215eac115e6a9da15f49514f1107217aa64186f5266ed4dae43561e64895b0de2035c7586cd7586732457c1465097518ce494f22646321d0b30d5e751274263a1cca395a15daa1)))))
(br 139
(br 122
(k 7 11 0x454989f6af12545a2a0d54595ead90d2c15a4bb54fa9892915b217dcfc1ce62152569f53115a2b4fa98a5c98abe8e4c44a95257ca5922e4a91aa6b1ab3180ccc235462643ea3ab12b51628d154f8af27cad3252a1473b16e7308d39916c308b1cd1a37abd531b)
(br 118
(k 7 10 0x15344c589422e53e4a4b956ccc39902255155c8b920440c4e7e2845c88292ab943a7c08a65a293e4aab6669713e1cc4fae52a2850940a8c4a55a2b57227264ccd0221d0b2662c62a830b141ce439ab52aaf)
(br 126
(br 74
(k 6 9 0x94a72b927349137399aa10e8327d727d0875c8c34b923578732e4d569c7c4fe5212ec31a64ba1e4a0af34d0eb99cbec0e7253a834ce6759c88993d61a2ca324c398deaf9593ea1)
(k 7 11 0x304b111a11a65488429cc4388746994b227a9126637a461be7b016aa841467d41849c7442ca424d1b392cae421c938d972162a117239a345b92665a2ab435666438b961843ccc99b0d2e51a7c6194630c416667308d22ae5162a6731061f4a145b0e362b4809728286fa2a355ea9))
(k 4 5 0x2e51b334d51394f63705))))
(br 144
(br 122
(k 7 10 0x1625ca144c9b4126d5589f41cd6248c933ed728d0b730e3a1332315341adc829e28db0cfa15e459291f6b93dc8c4c9471bd6d8db0d1aa908d9190648e1e952aa28ea69788da383ebc4b97d882a3b5351e369f09f679415b83ea9c44d174134e8e0f73308b5bb4e5e234b39f69508d5c837abd136aa2e46ad)
(k 7 11 0x13eb92aa46c4fae4fa9504396e732e65e13245adc9f8eab42b456aa56e4a51b4f844aa48ca5586cd12522cd32176d3e87d264956a89527c578e622e66518b769cbc8593e0c2932dd2f0e31145b555a10544a7c1ec99cbc89b556e1168324a6accca34fab413f2597a169566bc4192f197a1627cc91525c91b116b94fa360a2550f08b78a1691ab59afb))
(br 149
(br 74
(br 118
(k 7 9 0x16250b0c204aabc449ae6161e2a12e59e7f14224ccf7888a9e33147c33a85728b0fe12578a153e2ab294dcb961bacaa94222b312121e62a66d54848ae398578aa86520f3310cea15c84f88b1e48f5522b3119e85a85e2a3)
(k 7 10 0x51d8688b343053e192a1555870508da233d0fa4f543256a9414941268b34cfb5d0d322cfa22e3e27d433d8290b11192a7d9af101cd43474990f146458506668b2bed70561865126172a32bcdf331432517257b0e1628c498af61994498a192986b9116141589bda657b5646fd))
(br 84
(k 7 13 0x88d542de8a073aa942b708889fd1d11326b628e5e7d4fbc64aad0814f873065aaa2d6e16f5541586cd0a311aaf8588b11a5cabe460e71b073b1a268b5b88d0c98d9f478925416360ca39a348da148d95e75a2a845191646ae586fd)
(k 7 12 0x455054f5112c5167d2ba8882fa2c1152f3ea8e4aad0a392912116c35091156b343389b0d55083ec1572c345856bc4b951bf45c89b172c31873f78878ab42b5e27d0ea3c5053eae546ed021511325e32556850a042154210b2556bc4504f12864a8a8a11f60ab97691b14281091929120850866d76c95055091156bc59aeb)))
(k 7 11 0x5b93f010f618d3e44c0d68b978f6d35bbc414e655bc744f9555b84599511619f6cd0a9973135b87d194b9192509721726f4aca5861927b27c899466f0655092a5cb0e16fd07d409136484a44c8faf1649ec698c9519be162b4999f4b925251a053e22c25c8b3ec4c44e5e22ca78eb4d6e065aaa623c4fb1507d78993250fd3a8789f53e0ca8d1f49564ca432432a34b2204d64dc519171b3ec7586f5))))))))
(br 79
(br 100
(br 113
(k 6 9 0x51aa55b254548dc144855a24aad40d8a254c51325398a12f3f9f49592ab61af1097851cbe428bc955aeb)
(br 120
(br 98
(k 6 8 0x9ea543f95e2b49d51cad0311a2760a08d57a67119e8850b33f92e7d92c842546b4e8a32369111aaf1869d31830e5e6b21c53a567f0d)
(k 7 10 0x115415250714693b0d046e7a82accfa28c51abd1af527a9289292e7d82882c941e5464952e0ab253fcee1a4351511b38ca43f9461a5222ac95da9512a7e84ecce712761fd265986828e1697cc428e7697c34518fb8dca5ea12f90a24978ce4bd2e11490954fe7d214166893f849855599fc59a5cb29512a42a8e4aad))
(br 78
(k 6 11 0x41412e75a06e54156e7d1da2964bcf52b4860a264ed296fb72a247e9daad0911f70560834bb55a950579868bc8490b9429e43052124845195f3da5c35f6c5)
(br 134
(k 7 13 0x1664155ea110308772a0a48accfe39440d3b72897a45eab34b905395527d0af768a3146af7a949297314ecaf72a345790325ca34c94b4cd034f47da1ca34887da8d1ac52424394621caf28d8a4cd0321c1bce2a37aab4183151832733823693beced49ab4276fb93accfe1033f4cc3b5af4b4547d9db2751860ccc4cd6661bb52e5650f01fcfb2f59a860695)
(br 64
(k 7 11 0x3ac75accfd10a1463fa0627f19494819d7294bacd2aed23a28e568ba0624b3325e4e60b2740ea64748bcf47927a8ecfc9ebf6361468d21459a5652f515e11aaf9994646606254368fab72bea60fa48ade36e52063f96e1fc97598b330d5ec5)
(k 7 12 0x4aced1217dc9d0f04bab4a97a8a37e84aa8ddb3309576bac528a97a98a07159bb52b031d62b49e254a53c882adc4aa42ad429051e449a42ad1423ac87568ad4f4568fb2522a81bb52ab33f9210fd3ec1552112a522a8d0791a48ab04c39e9da953143ee4a45dea12a42cadda2a5491af2b7eab5463f44690aed06d1f67a7ea94769fa2a52192ab4c50a9215424f4b32a4fa62b94931b))))))
(br 120
(br 118
(br 134
(br 60
(k 6 8 0x2744293ab710a494fab129a88951928819d651cacee16b99a571128aa6c2c862bceb4cc3e93375a0c1d68b0312a3ea8e8eb9)
(k 7 12 0x2c4468c72750695093ac4fa12533ac4af4a8833ad0325ca30aa8b12a3aabd5a4ed544a8a12e59e49d1f14595a4e9bc16a646c518af8288358c9e1646c27ab18fbacafa394b13ab1c9d0324e7d9798c2b47d9790315ab31422c90ac34390328eeb24c8892f92ae475abc28525a3a16b34a86d2142bd2a429bd633f))
(br 129
(k 5 7 0x9546c4a838accb75092f28c9556ca427aad2e52b11)
(br 99
(k 6 8 0x1e6951f479a9242c834aac40f3054690b0fd85cc51f12579b5d2a4142c47979c94216959fc54fab9)
(br 149
(k 7 10 0xcd07f4a93a14249492c452aeb66acc22e7ea488a88b929f45264a855087f22aeb4aac48283cc543c8eb251d68d93b051277ea222ce4a953f9150229e4fb250ea4e88352cfb054589d1fa92a2a7d262598929e5ae9551ae42164a23649cd72ce4a7f24aeb4a9450eb550ea429124ac9546ad)
(k 6 9 0x1297589ca555f1f15e19ca399c945689724aad4392558825cfa2046d50c959a0fea3a16af0fe57a842055e4a5257596c1a45927a66c7ea622b290fb257991585a5d2b3f)))))
(br 126
(br 91
(k 5 7 0x2b44e9e4508819fc8b56ac450973051122255acd)
(br 163
(k 6 11 0x8728c81b34258e34cd1b253034391b237255188b29d2566ab42349d3c9464ad2a2760ab90ad335160de95928a161abc2be5612b257ca064cc4aaa3258688da067f2bc4291536a2d42b1)
(br 73
(k 6 10 0x2b4c709d42d72790b93f98e9509d255724343ea16f956a8c46d274a5259f85912ab32767d12aa1958fb4950b86895495f2b10f98d895116a113a4aae65617259a564b05)
(k 7 13 0x10d589f458a54254a33893f46cc2ad0954ce2a255058fae451a0a2859a58d3315a3c83fae52a668c7589f4a910d12ab3338f554df42a4b13e8b14a899c7c71a66a0c6d5a2348fa6630a5573599d856859cfd2b2947ca0c6c5890554ccc4cd6266dac2a4b13e9721fccd28d5a47d1b4cd2b59859bc24ab34a885a523ee76b330d3a19a3e9aab30d566b0d4225285a8d0522482a855281))))
(br 102
(br 146
(k 7 11 0x484c79987d3adc72f4ec949299ebcc508673552a4153b0309d73f4aca566810a10fe519f56218ce3256830c694a8d5a55c41883255032b5783e83c8c2d54aca50559d1c488d54498a2146a9b55ab718a2ccfa2bc538eba39e61e73f4ac8a4adaab34a8af3547d2655b11)
(br 134
(k 6 10 0x12a5696e1313aab4b7b5a640a23ec0e5e38e0a2749527e6f1e622a70ea829454142847d3796e5686f59cedd7330fa2458a21542c3)
(k 7 12 0x5087d56ca406f98a64379f55b210a161c64958a3ce5660de615681e54eb38892114e1a481618fb292564ce0623481908f312f3330c2069137a9e7f1162846cfa4aca41852b190614a9473ec840c2b34a95b116acf40c329ccec52b65213157a540de953091229d0aad0a7428a746b164242d3b2dc40cce485036ad1e320759e54eb30b23aab44a8ea29d1ac588d144aeaa2ab394858b05)))
(br 134
(br 60
(k 6 8 0x2c27d2e48186f446661f4fb22d268d24e1fc979d899415d65787d3ec499634ae224c551a3c9572952221667d4c858d1d117d94e9d)
(br 159
(k 7 10 0xc526671cbd0b0f54e911484accbd8a2a7114ed0b0a938d0337cbd5a6b0c34cd03978b315ec385892ab461a66c588a1c1f45f4283ea1412c5f42916ad37ac47d94e1fc973e9d629cfbac885acd0215f2f18e4d8fb57c2c2b5c61fd673b37824e7f7d8b392ced0b4986126425c6f3da56b92bc4ea9c4b8af37ace2295)
(br 49
(k 7 12 0x4ac936792747c4de4a93a9c1452e5640c61abccf9bc442be5630cfb93830cfbacc9d1b9bc2c4ae0675a36878c30eb4ac955f4724a30d2531c37a8c254de7dbac469067dc9c92c6f1e06f4ac963e264fb30e1f3b18e11a1d55aa91f51640d2743d3a30c46aa55f2f)
(k 7 10 0x5b31c2558e0aa95315253fd445892121d8a2342ce766f4a99c4bd0a4be8a9290352d0f62a2c1acb6445069d20a5886f2c4fa1c4550ceb10eb929f6af4a8851f4519d43f954a3a162c6766712b8892ba38a39d93340e5e8b1324ad2f3a9274bdf61847592abd5a2ccb10eaad10216cd295186267058f9c53b55))))
(br 86
(br 146
(k 7 11 0x5195e6f1471bcfe7d1ae3f85935cb35787f28e5ad4736a2d6211b94d1c3e8eb1151cac999265b8a32de5e58c228aaaf888670de9787d1b6228b0831bd2aafb588fd4d471162555ef32c6578af37cbcc721133458755784aca636f91665b92606d88c84954ccb30fe2a47f88bccb64852f2cc9338c3d96e49bcd2e4bd3b24c3f95eb307d9eb8c908af4abccdf3f)
(k 7 10 0x15d2226d3e422e221c56e1f4a71be8f2123e8d92f116b127e81a373d949038c84a52f4ae073d889294bd4711637bccaaccc3f92e2655e1e6959c48d45d1422e22116539c56e24c3eacc3e91703a389722c579bde73d90b549784b9467d3ec2c67e6f2667dc6e522fb472dc40cde5bcbe42f5))
(br 78
(k 7 10 0x81c649f92b11099c7e232104bce2c5909218c87d1c45ba07190958f8b781a57111e61c5165bc867ad523e2e4c50f28fcf46282fd2d339ec4656071aab16430521e8d887cae0a3ecc31862c5f71b94881cbc8dd1c415865ba1441ac642f5)
(br 70
(k 6 10 0x30e7aa1116126999872b13388927213cae420aa15484ca555ed506b28d52242933ed72f518e45ad64f4879f8799fc3fcfc4aa0a670be8290e8b538f322cfb30c30ce294a8d5ec5)
(br 62
(k 7 10 0x10ab111b3f946630999ea4a4944ceba9ec4572790fe6389d922675192740c4aa072912a2769592a7b3f12a21c958aa7ab94bb1450851e4a8aa844fd32455425752a975990545494a2a90cf43f8934589da4d8f2558b5449431d028327a519866f54837ca458cb1cfcdf251531509351d0631d3f4cd032771b37cf562f5)
(k 6 8 0x2cc54bd441482bd55258b544596e1fd0346cc722cc625f2510e2e6434d22210e61c45661426b5bcf67ec5)))))))))
(br 130
(br 60
(br 153
(br 134
(k 6 11 0x810855898293053a564b472dc50bb4409265b8f5a3c84a388124cb7759db1907d1c53a1d6956092725ca3bec25bb57311102a3842b04b14996ef9)
(k 7 14 0x93bd4b8919aabb4465da21e80c95eb5d1424953d4a89ea848fae5da7a89ea84b921ef5a093d888b9516032b1da46a82445590af3ae960fa7eae47ea852f719e8ed8c9417a9454f603170a122b599e8b3808a12ccc18c93d0b39ec643e8c176d0572e50fa8c87d11a4ebed721f48d28e9d7ac847ea02485ea52cb8a5c3552f1f9e860d664af9))
(br 147
(k 7 13 0x4ae772516f412564ad0ba0bb43b6b22dc7692eb931cfb63072c6cc7a08edb18639ca929f4fb29e7621ab129aa28eda0ae616932163ee42494ed8690d2645c9f4ed95a8c958930ce51a94b7a090b4c90d2769d538812169314ea57dacc7e8aba572509d1cab92c5262e4c752d04fa16681203114c852902b318e935388cb945ca1a7776d4c13aeb4996e8889eae5da2e642c3)
(k 7 12 0x45c3b61b2b038cb3a5a5e3e17271d5c509c65cd2c4dd3b506c695b1e4afd02cdd6b9728eb0c3759dab995c547ca1a97a4a14a5bd042e49da0a4ca0b0e570f22e869f24950a4959a203251f2599c7374f49e394f922e3f5f32524a85a08e58a87698745085336c2336b3254f435dda42d06571b12a18ea53e838e5eeb8c8a09f41f449696eb979259bbed7225efb86852a8e31d0b2b46deb21)))
(br 126
(br 92
(k 7 9 0x978f86f729338bcf43e8639852b2524a4cc9d266af8b927728c724aa30fa8b12aaf1069d95ce44595e13e362669752e3e10b9b8932dd479d9f63a224610ce4598e8d9f45792e2bd4b2a8b246cc295928b347c35d163e8af4a9bc1c47f2a4fa2bd2aa127254a365749)
(br 80
(k 7 11 0xe52cc8b8a945e665988ba9abc49c6196e852a68230c598e55b9fcaf2a67a33457986a9a4c6c2be5646d472de7a22f3325699abc5b95f1ba4b5499a3a8db8c4ec54a0492a2e3eadd061f51b47dc646d2b49d1749526c7)
(k 7 9 0x99c5c4e9aa2755e54d334bc7d271ca54c6c25d1b5984ce2e811c55e2671714b4cd2f1f49c45d8251d174191537c6e7a950c73e56246c971498d9bd5206f57a94579821bd531b14ae3448af22ea9b0451902214df1b15ee3049a0d8258b1d2b25)))
(br 82
(br 113
(k 5 7 0x8b12e9d998c78d8a121c9d75c5c8ba4a23636f9)
(br 99
(k 6 10 0x1da3ea343592a46c4ec42d8cde4bc2cfaa32764b8951ac7d469429312a3358a2a4a321485a7667394fa2541539394d3a7d4b8951ac7d18a3ea8d1a5349ebe54333)
(br 141
(k 7 12 0xed3347d45d0b1f33b12a2e4faa315eb31da3ea4c3395e45c5cbb4fb3185ca2d26315468d1021da494cc93458b742a842d8599bc8bbb4fb0a22c90a249f5463d4b710ac113a3b4eab9458959b4358de8910b334de76a047aa755e83)
(k 7 11 0x8b3144bb0425d822166f10b4ccdf3754d5e8307da54de1649ea5582a30669bd5eb310f49d217a81f676c7d5e83448fa4858a9d13a275d6090d1d062427d49bac4688d1f5261f55341ccd160fa9313a6087d27643334b89d13349df66bbb41be664593a45521729f546b9))))
(br 49
(br 55
(k 6 13 0x3eae41d476a548d5c9aa71abc9db1c9da563b42430d95a5e9512f3f9f495a428d5c8b1cbdaa52dc6eb2766a98e71c3c71876cde164de2e3e5252faacc5d419d84a8fab938e8f1b)
(br 70
(k 6 9 0x46c75a1f2b22b1f2a72717238d1757d1c2e5172a6c3759f7111173ed821f67f5ca4c2855e2573915e63c54a9c9d72ed)
(k 7 10 0x11f4eae42755f471821f5723347d548939ed2b4ec442e4929f6b13f83eced1763a4c8d98e5c83d4daa92c5aa2e5ca66adc758759fc8bb1c4aabe362bc2757257d4e4eed0c73699a428852be8e2547511b7d9166d11b49d0f3f9167d4987d0fec52143690a2367f3eb956e17257c9c8a953939165799a42c6ddaa1)))
(br 170
(br 113
(k 4 6 0x24a4666651c254df2f90bac92846b1642f9)
(br 99
(k 6 9 0xed1f33b2762c66f3b616a3127858589f676930c1202af408f50cd7cced0bac92626c712847d4ed6e1f5db33)
(br 106
(k 6 8 0xfab3728e57dc9c50676499870f15e9d8b14987d0fa972bc9d599211422bd0637cad86eb16e19d6219d523ad3a2ccb74b8b7458b70c266a044a88d979bd5f33)
(k 7 10 0x66c844ad463356727066c055f3315e4984a91ac15192759a67371663b53349d823952157d4c87849bec5796260bb64e2a7270afa3cac49d254a8b330d2550cedd62bc9716e8510ab10a175b341c51a28eeb24d0ac12a6670d0710e2a35798a2247161819c951f45b9c642c3296998891f682b34b9012543b8d6891663b5627d0fb578ed589c5069d))))
(br 192
(k 7 12 0x45966718729f54666a04b1146809ea22d8a9915e2bd667188babc60bac7da1a3eced460faa361a5460899bd499c356285022e185d73d40a55821c459c4457a053a2bc3364a869ea6f2dc8ba1a63bb5628305bb8c395d61f4fb3b636b33f86d0dab71068a99a6f3b41db3338c9e66a055e0c52799a813b51621a76ac4434c7a8a3672add0aa1)
(br 65
(k 6 9 0x2a666abc7691a7a88b9d73d4ab0457b8c459153355ed5242216b22bd0288a744ce2e205113b6a61826bbd676c7)
(br 80
(k 6 10 0x19a8aa4e2ddc67f0e55b98e7198685172719868b2661daac901aecce961033338e72938ed1cad531ce38a99aaf)
(k 7 13 0x1152774b0b943676eb16385a762c50d07dced2a3eae5d6a311242b0c63a1e75b8c729821829531458e72aea2a729f54613d4a8c59c875a2e95316ba8117289578753544cb151628c44abc44a2d9a1ea5461ab1061a9e1ac142ccc5c86f3b55e2e4a0a2aaf7188b1daaf61838b146292786b05468d)))))))))
(br 125
(br 134
(br 60
(k 7 12 0x51a7428ee524a97a7aaca8ed5508a5a4d110eba5d1d3ab310a1676b2668194b75c44339d74714e51a4d2ac10a39da9d7a8ea21c49c9d036a8a3a2ca342ac4ac933769264cc49d2c9740cf621e998e5356969723294c0e8eb9)
(br 70
(k 5 6 0x15e8712f6092962a8c43888b1546911263160649c9d19d86a7)
(br 80
(k 6 9 0x15ad515ee522e94b14819872f266568599fc973e8811fc97244ea2b50a87037a15863ad2725c9159875d2d2740c975c84093c9157a544a8ea6a95e459031fca3a2d0ab1)
(br 140
(k 6 9 0x27442ab46a94742ac49994b3aa1e9da8e951225886b95f4b40d5a1aab14286195f3f15e489d50f0eb2be973b4a9bc4e891629720d625e75439ed5a1bc84a04a59d4a3c3d2a97)
(br 40
(k 6 10 0x146b92a437a4243946ad07f22dea6a94711ba39bd0ab10979bd5a2e50e214e5222948dec551da41c53a0fa22ce2852756202c92d2e459acb128c88a1d5b55)
(k 7 11 0x93d2c8ba533d13d948a2c4442a132997a5c22f3d989331639fcf65214657ccc6ac0e5e6f09d27921548af3d8549f458946ad091308c181a54de12a43ab44aa452e254a315e4cd4658ca488a172127685c9c15f4b4a8eb1630f40c4a963339490f15f3340e5e42d2f909bc548714e92a1267b56a5c7b55))))))
(br 106
(br 88
(k 4 6 0x24e7f1273f9533f23675c5c7aa124f63303)
(k 7 12 0x10313d54b0c446062230314ae53e67aad1662b51981856c2446be6b227b194088b20667103395729752859a5c5c95a9ec0e228704ce7a7ea84a52329d59925465113f57279186338b375833ab24b1bca515b094649ec4606037ca51944606ad0a3ca51181ae44955d75a062864eb33f8711e64198441911819e6b90f2c306d1e4ae12cc24a4fd2d8619bd112785656b8f92c6fa0acd2e95))
(br 92
(br 114
(k 6 11 0x8fa62fd1461f424e6d185da95a083f9f425dda955094114bac94b49e82ed3cc941274b22ea3a5f5d4e8418de9507137a8d5a0a34cdd72f1d6498eb24e4b4b76c644e89d1f682534f321)
(k 7 10 0x909b41062c66f44c8632ad0e240d1a40d5a504ad9284ccdead2744e9e41e6828d90bd4495d624a576329512a9723292a867e5148c91b3946e2e2b23c9464aca45b4f31181bb42563e2562e16251a9449e1681a566211af51621e546a5206b68793da565216251a947916215f174aa864afd))
(br 78
(k 7 10 0x81c6481c4488c848193d4495a25c989e52afd0fa5688fa2294d54579e52a45e32ed26213d93ced2f84852accad316421daaf276b312676ab632e508d94781c5e621533f0a98dc5c4a902549630394853a34a52c4be91a4995352bce42f5)
(br 64
(k 6 10 0xa52546d2342353d8cb042264a24ac14a82ccaf4ac9440e528bcf542fd072c652a46566495822bd3d1cb1916672c9542ed079928af146a9948a51b4549f453a3642f52421b67a8c9420fea72551ac5)
(k 7 11 0xfe58d2ef943c23606c512156a4e29606f50a116260a5460a9606fd2668b8a130606ed01fc8543d1df24f58a2ccad0ad90c5dca14a5114a790ad948f24f7a8ac9535293da3c0c254a9a38cf24d4792c5dfa09594c0c98a522864b170a0c95195692560b95db1b))))))
(br 135
(br 60
(k 7 13 0x485e640cfab938c80849de72140e322e447d728d1e6809f62a25e90bac2e47d90bce4ad503ce4aa11aa7d23280a756e3cc9d24a7d5cb941f64a18258b1c61a76624bd1b061a747d3565f03093a0bce42f50c7396624c5f240c61a4a187035ca5652fd063ced297e86ac0e2a31e4acd20628eb13366619a3364b4775893066ca68f337c82d6a7ac8fa6ac0e5e4242554e84a4c3a9f27acce770d)
(br 102
(k 7 13 0x43515262d5186568fa2949d80a4a13b47869447c9869d85896e7f84880aa4a51c6892b46aa555e4753b554641aa94a1af9999c61f241cec7cccd86254ad4945b8fa4a90956d55e69708aa2499a555e40495618a762a3430e2a103292129988161cec4cca730e1a06761ca607477e86ac0c97b8c7186f0df476a902c3758639031d27e15e6f63c55e6a1)
(br 88
(k 7 9 0x1254543e55a3cd036ac744558e3555a2e442b1c42a06d58e9214ebd4263418193131df2fd1ea6a90922d0a2674707ca161299ceeaa8cc348a8d58e84291684bae1a1267f2660fa7f22d273b21b470d53f90a45c0dfaa1)
(br 74
(k 7 10 0x759c64e9aaad23227682b9061a08e52770d75886aba616aabc9995e495d63e503979091f3339d83eae4929aaad7989dc347aa1a7eae586970fd43515608b93f9331734130d2e38c8a921be9aaf31aa71a64455e6456b21bc41985ab331fa869aac357a3415ec78a8d531cb972863c547cb5431d5e5cb969a186f914e618c39dbae1a30dfaa1)
(k 7 11 0x6aa1ac5274ad0fa4ea945687d52c0c52bcc5298a23b033e50d6a879b1c1e72556b550d72a847a87f22d8a608e31ca8894ad55687aaa50d61a342e49ba4ead798a9274799ea729416aab479a94d60a0bd53a3555a3d54b030b9368a9294b93e85cb9497a82f54e8729ea9d1ea92ae4e312652b555af34b8759c72f045a82d556bcc798f554b0d1b21)))))
(br 140
(br 118
(k 7 11 0x334b925c8a8a59e99a49c93cf4cd50886ccd2e671334b886c6d3f49d6209788ccd1b9e88d89728d72e54349289d5bb1e96932969fa1219a588a356a1443875284cd57a545c98e2848525c4ace6ca2cc63b5c63abebaa50a59c8a52867ae599c5c4a66652ccd9f859a043895a4aa749cae62e15b1b12e9d0f28b84aa865eb9728306e54566299d2c568a14acf61aeb)
(br 117
(br 80
(k 6 11 0x2b430c42a12539873b45d2b0d21a4cd533ccb74082194b3d25572e521a23a6f29e964765e29caf22c979eb54355623556622ed538d4acd)
(k 7 12 0x14b456422b606d511b608a5b555ae53349da4240d159e849c5e970d1724e903485aa274d52e5ca354cd0d5276962b459ae4c12967ae50f21852a588ad668952b6130d9d90d335861824e91f5cb940ad30abe96d528a99933a5c362e8310d1173cb552a5b8668cd61accb74e846b544eb944ac3572354868459c4616ad555a2e40d6616aab54a97))
(br 121
(k 7 11 0x93a071d06d2358f1518e12b3d8184f54b5d2551714a4092b0346b1425e4e234af2c58e4ce2e15e939b44ba74579728d0932952ead9082555a6f26e22e7a99a9606d5057916a59e845a7642206d54a8d515b5517256a952e17263887255ab3d508ad0d552a1c0c2af6a8af2958e954680deb93694a6acf48d274f2e5)
(k 6 11 0xb94446727ad51ae2e4ad438b9518c12748f843c7d2e50ae4d59ec5c529aa2bc57a859a295111667915a46a8c46cbc20699b5cb35c8d5528974e8971bc1c5aaa156cf5cb01))))
(br 118
(k 7 11 0x33497a5243442ca6b23962e4a50d10f172d843562852528ab34cf03216395e6434e524cb38d897c344a90b291622487d5cc56067f21a21d5a454e51d4953343e92a728ea8759892cfd034358622a729f4a50f2368b2955ca5c8d91b86840c2cce22b1b13d4c5ca8acce2eaf)
(br 126
(k 7 12 0x28f1d09731d2b3b09743c5c4ad03948d53941f5cab72946a945529e44b98e57a567646d03a38c7266af40e2f3d0da42d174a837a555e12749a8e95355033f8a394c7f21a8bc0c2a96e528a725b1d0ab111735566578fa4ed0b29d17528a7a3838d8e2ce1b3b21b0b0972bd671740cdecd)
(k 6 11 0x1aa5cc544f62b1718a31e4a27b27495ca31c354e59e96266c9e3af323a0388da9784a073d6294b18f3311a548c342c6e1a4353d40c52e1b1b6a9314f51b0af409336a899cf58f250c779c75caf9)))))))))
(br 103
(br 129
(br 81
(k 6 10 0xad13a40bf456b944ebd42b54f0d21a8e95a6190d13a86ab5caa113a235821bc91a355b1914a25f0d4a88da1ae521a9560876c6c9d06f4ac355ac910a4a8957e891acdda2cc13ad791ac5eaf1)
(br 83
(k 7 10 0x15a7688b275ea2c4ad86c8c255fa394f54e8b116261a361b0f0c37685ba750f72a844a8953d4a394797c361e4a4ed252f54886513a8713d5150d4a8ed434ca7356bec2b4a5102f51da95948548f299234548e6958690d2a4a525443b953ac912f8799243cc94a88506f58a55fa3249d21491a55da19c91325eaf1)
(br 89
(br 100
(k 5 8 0x10eed3943d50d3e9f64348dc552976a544352aa91da729ea91)
(k 7 12 0xa51164bc48a1c9523a4e843cbe1a14a8b6ab9646a103f90633d1d2a21c952c52f5689d1314a5622b682a514191a52957e8509114a4246831b52a1c16394d05062ab2932942957684c92952a2c94a4494a2e0feb191a75ea25f0d24694a0c4bcfe43ab5aafb12b48d2a09cac646957e84a523419229576822e46950b191a75ea2469d0c3459114ecadaaf1))
(k 7 9 0x13a21afb4aac44ea8491a1e10a877888790f7aa34f15889543c6abc552354ed50a2c2c4459324e9e61e3547aa6416dea434d74590d76a75e21ea08797c35ca9907d7e8ad435da10e7d72a75922744eb5442bb4e520c3550248c6aa442470927a75ca8713d1ab4125e5050991a1dca769fd42b7))))
(br 135
(br 114
(k 6 7 0x86a9c4aa2644d4e434485f2d549ab41e65e908a182adc4ac82cce6e48e1a143052462328b99a55aaaf)
(br 124
(k 7 12 0x84ca51b049bec22d62548a957ccc418ca50b0d2b0d10d5895a23646e27412521ce1aaaccc94a36c34abf4548af5085895f4908b2be670d4ac14398555698257a1af5050a4c5092a8b5496e21aa12821ce6661a555e2dc3f92139a4c4aabd5ad5)
(br 134
(k 7 9 0xd514e8d24611a8b9db0c4588b3c88acec53c8d1ab103c9628b9d8af30c3b92aa710a2e6ba8b9192f414a892f48cee45516b199bd495a660774e9472dd1733978af15e2bd172f1055490515f2f45b0ca688ba4ac6462c49516e4a88ab0d3358a2e76f10c32c68e99a7630e5efb)
(k 6 9 0x9293a22c9d2c4af4ac1441495549622555ed5272166826b857b5662f504593a24d234ac144ab55e230d133ec2bebb231861aa6b08d5894a5991a2deb21))))
(br 87
(br 120
(k 7 12 0x26428429d924c9dc8b869f22570554a341724e543053d56629c41b0ced192fb86a74256d727422e573d1f295c960a0d791c84388ba4ca4b2b7a81be4a8dbe5fa22b3b10637a232b2af231479586f2a6761373aaa6472512f107236bbee1a1274188d275af0d76a541fa952968da85f2166f52ba22c37b0e7a1065d92a849e9231be829281be632320cb3aea5656d5)
(br 125
(k 7 11 0x27494bd49c992ed125829394abf49292a4e60a0812367ac9172588b92046f2352b397ec5c2a67320d2a264955986ba54272952e5068d17220d2a9d8281b54a4e91b3912a4eb5c46ab5eb2113d2052a2048d7a8254de73252f556be44cd3a485230cf334a8ad23456a361076f99a54c212156a648d0d7409929d2661946f2355a0b258d4dae9539832a544aa344a91aad13a46b25530d)
(br 100
(k 7 9 0xad14a4694627a8982c5c45d1b0d16622a9396f27b1799a361af520a7a8a12b5664552746c1dd5a4e87746cce1aed1398ca4a7a9fa1257ea2450a042656645542659b95522418e9693a853a284991429d10e51a361ae5)
(br 130
(k 7 10 0x1af210de5292120d3ab32569394713b5599c349993935e2efd09d2e4a1998952848d0b34ace44e636d78b8555073386bb46095250841886ccc9cc6cde732360de6720e667ea052a1528da85aaf910d4688d225520e6895290d4e89d1da8135486a3439854ace6e869aa6f4a89193b3949c6accd42e5)
(k 7 9 0x10d0ad909219c853c364ef50959ca1afd06acc5fa275ea8092786b945691a09599c5c568832b52b0d0a59e89da592f26e4ed2d1ae576c6448daa24ae527aa5a36d57c94b2973324e8ac34999194951da5a2b172969389d998b34ce6e2054b087278c72791b95daa1)))))
(br 81
(br 120
(k 6 9 0x7d7eaa4549f22a451d2399a2e1ab11234adea3b49920a0df3b4961a19d1b76b252a3b495963051021a4b191bd53ab3)
(br 100
(k 6 11 0x39cc4d74562e49c60cce1a46c93c35da950fd409318d89586b94434ea42aa4115509131b435da08dc9512fd529292670d0379ce661bd4b8a8379ce36ed4a8893d4868958dbb55ab3)
(k 7 10 0x80bf44a902f5266939da7ec34868fd4355ae5072ab4224815289da5acddb1905650b1b4261a1f2ad7282328d8d90d46c9ead12399818cea9d0ea4a88772c6e961d62ab376a843f5521ae8b3e4e508d7c88d6ba543e51a49d2b0d6090d2a4a3be56208a9d5daa108150a54728ed42d02254798da9449d4b2c50650a756705)))
(br 141
(br 69
(k 7 14 0x3b4e5435191f208772a2ab376a8486a722cd226bbec4acd78684aa44d77e8b3435da16658cadaaf1086895ce5da7e9bc790f186a6d720f132acc2d91ab94e89d0959d46737a556226cfb30c72bf5521aa46a4cb10a7a4c6e6b8951dae543acc4addac350876ce459cac0ed27d4d66d74045087e8e6b31bc24a868246b954b05)
(br 63
(k 7 11 0x152c9056be543131cb2310d3b4fb4ad72284c93ed5a9313a435e220a4cb94a96489ea0ae5126f950adc21cc9568ad48876bc46aa0a3abed3a1e5411fb253b41fa6fa08959ae6f929daf10ad1964a434ea21aad7cbec4364a435f654ddac94a891c243e90f4124af10d5394fa2c51356be42760a2b5aa86bec4a91d869ca41495a9bb542b3)
(k 7 11 0xf14e8f1488c93ecf143acc0fb4aa75720d578a7566284c910afb5687eb246191330cdf050de61bc4908c382bed529307da55623e56e266929db05058c95226bbc42a61a1053eaddcac94d85c8e55295286c145c952f10388fae55b95a54b2427305325523f52122f0d06592a1af956bed2615a3f4ed48bec4e922f13256673)))
(br 147
(k 7 10 0x828d77884aa9ca964c3408e9f50da9b254e1524eb256ee5030d069d828e5648204c3265066ba75e2b312b4a886bb4e5568995489913aa90992469d6492b48d42e55b878a5464b944a93a508e56487a9ab51275e27d425667f)
(br 120
(k 7 11 0x1054840baa16a8d54153a3ed231e47da46a120c6b9bd2ab31263d92b435423d441c14fd4e90d414fd54936b910624448515ac867a3a0cba242f5354fd28f0d378d51eb2143646b11da3f5054353a245aab7)
(k 7 11 0x10d2e50e2e4a94a90d58bf458bd42e5daa10d75c843a8567190b7769fa0de50ce4ce4e476cacf90ed37acc589530d3a87ea743f562a52dc3e8b12ddaa9b13a50962c34184e9aa86acdcb050732a439a76831fa76a4450ce566fb))))))))
(br 87
(br 97
(br 74
(br 135
(k 7 8 0x8b1ac7e9116a9bc8aa0a7a8a3bcdab2120a66854c6dfa1bcfd335aaf9106102fd398aeb54f51522a5aafd37cac3ae764bd02535512a6464ad234bc418a7234fb37ceeb20ba31a0c3a90222cde970a7455fa2bb2975a368f0d)
(br 125
(k 6 9 0x1faa93ac2a5177e9da46d3f49c2a7259f88121e4f5586a4466a527e9da3f4ed1fa76cfc7ec5cca1d53a334ed11f8bbf5033909d5159a4bd3f7a9daf3)
(k 7 11 0x4ac97ac86fa3c344261af91593ae1aed19a267552668da861a20d2b11b397a850a45da2848108398a7ad5106285230d23e86a731715220ede6acadfb231aa245118682461aeb768d51336ac5d2179c644e9237e9da48c39a1a505456a9be5622e6ac2ce321632a1a719234cd2b6a9bc86a4676ac44cdf295c7d0705)))
(br 98
(k 7 11 0x3c4759e28d123469424b8f548c4e49775c6479a72fb40c5c10ec912e8153946234f10f135b253a08793a1efb21e33656f122d4246449d921926b40bec91959979374bc85cfd0e1d48b51bc5230d0e6409e208175b249ea1afb3c5221f67b204974eacc43d1d4b8a30da9cc144590236cf542f9)
(br 78
(k 7 10 0x1f6fd23246542d53d450897256a13a8f17ac34324f62c50623f058088107551d62837a92f11a40b344191b0550895aab0544aa47e90111940a85aa3c5237a86aa8497978d505d79bd64248d190eafb1aaf16687b202890ed8fa0e0ab3)
(br 102
(k 7 11 0x8b2344b91720af944a641952e24682a360224b0f3ed0544aa4918fb40895a1e495e27d9aa818688b20c78a9289106449ec8c8d5b8a928691d3ccba3ccca872727e867a29471db234dcfb929373c5aa815988920a7da467b22a8287b918d537a3443dfa7da0552a1)
(k 7 12 0x2444093339a84106439cc51a05430d1053d62e1f63c46591bd44489e975430554850cbd153d41d5928714e50a8c1d437d54a154c14788a18a915122f13b8329bc87d1c1eca77a8cb2354ac61a8d105809214c46b1e2b37a891c161a43c41c141b4752360af5548458f3599524691d464fd3e4959f2f13ccbb3d10223446bc51d5491d59a1b2f0871453aa0d6620c8d5488d45c1542d5)))))
(br 91
(br 114
(br 130
(k 5 7 0x152435326513a711524eae476a5631c4ccaec69184c8de810ed3a8da8321e66a1)
(k 7 11 0x83206a620666a11324eb245293219481508812653b23036a0c329ec81508712053a4cb4c91899275921224e9ec4c9fda6117231323153ac913a4cb4c3f902a135cbc4b8459233da5d5a2b54a2b532324974ec845288fbcc5c93b234b88aa13370f927aacc5e6f333cca994b8bc8d423150d21a992843cd8a3b5429d648992944c9729d117328eb3f48bc34ea4ea85a687))
(br 124
(k 7 10 0x125868919ea8441532cd19a0da831adea34c41a3e6bc15121ab3d137273239ebf542a512e11644c1497528c70de81079d2ea686a0a9e9b542c507188b6ac8d2e38c37b5542116d50ba22ca9448554cc95e2ad)
(br 84
(k 6 13 0x2944768a38cf192ab456b542b450b55d60752649f9764aad355e248deb2f0836a84cbd53a1e71d1e6265e325354919a678bd55b210f17aac47a9122e4869728b285aa2653b051fa87a0acd)
(k 7 10 0x44b1478b3448dea79a943561e8c87b3542ea2432a65e2ad0cd314a53563248c62cce0a3f4829ea9d266919e6c50d35293a3f542d520acd40c5c424ed4e8d5266871da78ac522414c9246f14c84e943172664b8c5489426f19a99408fd12f0f4644cc14f145c34315721e2f5315223353210145c14d35290f34d3a29479b1478b5542c7))))
(br 67
(br 139
(br 105
(k 7 10 0x10d21a9d20a102a17ea9459942434a5902a13f63a10333808a179b544c881529011f698a253a28c9d5c8b92761a0eb1d3f42674b3ac3486a34205aa20501476727ea7542e51f27e84e96642df7050b99993d496467dbf6727983567a6b13b3114e49616fb13a4f5257ea8442eb291c35ca95)
(br 145
(k 6 7 0x424fd23f390d68486b9cd2c86a8e324d71b0c24c5456692541453a3f459c90913a5cce6965042c962286b62f0cd50941649ae3663)
(br 125
(k 6 10 0x28a7ac851b434fd10247d66c923e2cc39d4d4e28a1cdfb5785ce452d0651b944967e14ef509d9c8b92767e29e96e533642f3)
(br 130
(k 6 11 0x10d518d5598729934b2c6a6eb2a6598b3193533593985c6c28414349859d4de588b31f27ea848ca7ac59c89d23f536490b8088c8f99ea84a2a7b1f435cb33)
(br 100
(k 6 9 0x3ae6e474eda58e63f4ed4763646d4b86acc1671d62a0454d024e83487346cdc62a749ec3666275e6e5)
(k 7 10 0x1ab150b1a3c34315031d23a47502267394abf426295998a5c7566ed12a3f54a4750251daaf9040a8dd64c50d0ed229aa7ccf666e51454f666296a38a59c88d27aa172ccdda081a5c74768ed40ce451aa6284a2a0e66e57584f5ab212a7394cc296728485293ae53564299a5c3b44a9033d4951d50d2de719))))))
(br 114
(br 121
(k 7 10 0x9714afb34c5099211634d4f3d8c9252428ccf5f64668a8111248d198f98a1334bea7190a233c85f618c8ca4709475429d092916978c8ad092d6616952429d7d89d6983abb49d50ae451d414bc45d2d1a2cc8b4b93352d3d5085912b312328aa4a8ea85a6d5)
(br 145
(k 7 10 0x50ace666f1fb0908d50831bb431a2c9999c84d64cb0d0c631445a868a31499254a186822d424d29445bf6a68123e15599c9d4b84a743eced9ca4e216971db27b58d32549d284c6284952752725dfab9)
(k 7 10 0x10d354a10a135501a5c144e94b86b248c86325d3a12f196a953099285aab39bbac52d2721333ac851a75d6fb14e2ce664dc9d2e4a224a86d2cf924292a1afbac9256a88112550b547da75d6d30de76825c99a7ea197bb632264ed139b188aace666f8288aa4a991aa2550d5c9bda64952f10d93c14408b9434de52c842e50d9086f92d65f70b)))
(br 124
(br 145
(k 6 10 0x294cd2b44688d56c344f4fd2130d4a93d4e501272fd5289756899a34a125d8ae312a2559a3f50d12b255689294b9ebccad62bc428a84d561a7e93d20a9e942fd5290d4758a294c50fb78a559a81)
(k 7 12 0x10510dacbec4a9ea529aad30d5488a5b8d5af1139928f51faa5132d56991b4844352137ccc4cd213f68e808fd9cc960a265e219a62ce490ab4334ad90a94928cd314ad90d65f70b18a52a5224ac5335023d42864a2949590b55a61f69523ec5242d505d6283fcfd4b56c95e2f3))
(br 134
(k 7 10 0x2b499b24f115a64bb471851966ad166c97dd64d5166284f51da92bc522284f11168d568a71dab3648aba3693becae9517dbc451612274f646962fdac89d162494fb426a6950fb4259a1faaa9955a424694aacccf232aa414de48dfa5564a3c5322a62b5669f99c97a4e9fd65f649cf14cc774fc565425552a25cf156acddb0b)
(br 144
(k 7 11 0x3ac28cb37d875a2c2564ae378ab456b2420cad6682ce8a9527ac5415e259c8e8f156acc3c55a8b7ac8c569323144a819e8a9541b34598b992ab5f70b1aa4654a172fb1aaf15682b532d519a64a326aa9566172fb28297bc48cc5413b41235f6f508b1653147cb38c93d22d2578b547d885bed2578b352af3)
(k 7 11 0x40b247ab4c3d4ed335025cbec76a3214a6f264fd698ad335e20adacbf48cbb4cd7dc2c4092947d0b7d8c507f92ab450b34668ed94a2a2831f1fe4a9578bcc5c9253f54248cf1414acbf43ce5e2e47ea72f185bb52a0db053f47da464e61679bb54a1fa2173776994859cc7a9239292342ddaf1568928ca4a95af1266509f72f1f6495e2f366856bac7e9e24cc2c938ad78bcdab49))))))
(br 121
(br 102
(k 7 11 0x29445a2e59b5423ac7848c793a849389590a349292511a95909f22248aa54c52858f0f08d9092114325243454091112b214ebec485aa13d4ac85f6037a55ab311112467d8df214a9216acf5321114ab1dda102a1147a4a54b118e1432b4aa664af1)
(br 88
(k 6 9 0x31d0f34d2a1ccc750a9422e325c890c648ba12d327af14a8951159ea3ac750b542a6422349d87832a548d275f6f51722844e53a834a84ac644abc58eed)
(br 74
(br 70
(k 7 13 0x1192223ed237c92344656f11239e9454f5f229c6f28b178c88f92b98cf434d234ca2ea093147d4f4590b544cdaa888538c631cdf4b8c8c7127aa94d98b5446682205f74590b94484de14ac72465361ed5989ae204b91528bca5f6f52568b8f10f1a38672a47e8bdacba43e2202db15319fb1c78cad2110f62942e545cde31c63c3c1bc6763c654b15098c6433c8d8e4fc8cd2d394562eed)
(k 7 11 0x8ca74495e21be333d0e51a6485e2d59e86f24a47d316ab4c0752596c309be621f26a9be4af1568f176a6471871863c64bb2f1f70ba68fb1f691a332f0a734ce671be67a25c3e4e5aa8e58c9cce356885c6497ca4c77693115b5521290c8c92a430f036c869a1e4619ec65aaa5))
(br 60
(k 7 11 0x18e31cf94851a45c5387b7d933214ebd42969a4e91546827566fb3243c58e8d1178c9e2811e2f99eb14628a5a68f52e4a5b151a45d214e878b1caeacc34e0278a328114a4e97227567211a6315e2f99eb54509725153d409193c58eed)
(br 144
(k 7 10 0x15234cf14cb54648d51aaf14cab415ad309944b25ca34dea2467b205aa9d089699922249d8ca9414178a655a192e53d53a04ed163256b949889d4f456ca78bd15f6f5468ad2a440a747a97229d3d5755a8d6a9190d5569ea8d1ea63a254a5d)
(k 6 10 0x3c49708b8ea841e325568f1769ea3edca991ea6292959952495192329d72b243d51d1aa72c651531828683159f88145476b1cf922aa994a343d515469924f52545542115a6abac739632a5))))))
(br 61
(br 145
(br 99
(k 6 9 0x2c4879e45285cbb53a0f30d1cb014cc1452899295ca7eb4c2c4a98692152ccd19b396285cc9ccd768cd2e50d7ea340e25cc151a669aa2458af1)
(br 106
(k 6 9 0x27b0522e86a1e1330d9392b47446ab50f90bd492a1a9e89928aa143e0a3144b91aad909012b59af912e54a4e0e59ea860a5888ba859afd059916ad908ad7c890a629929c4f4cd50c9656f1)
(br 120
(k 6 10 0x6693a0c95398d8a3b44ee049ebf4ee45c342b532b320a6695a18c8b62be47aa0a3d53a242f54955aa9)
(br 92
(k 3 5 0x8ba5c3ecfd82aa4b1)
(br 78
(k 6 9 0xd31099392e58876c14c521ef540c349c9214264e3b69666acc8690d45dfa4146b09932ac5eaa90d38b832a64c91f6769765e25e42086fb14286bb480a660ae5)
(k 7 10 0x4847aaa4589424c9051e493ac458942a94684ba0a58a349915a728997a9faa932c341e42849ebf5530546850cf446bd4ed0a135bf47a9273f51249c7ece5420fd9ea241349ea1a2c154a404e509baea964cd3d5152f2111b390917d94e598fb72c9d8a28450a6450a02a523a9c9f680b159a81))))))
(br 151
(br 105
(k 6 9 0x1f6b92b254bd47d8d7444c9828997aa747a925192f554ab4102898284eaccc70d6a97aa943d50d2b4ba2b4a14c90d27592204c70fb44a754ae5)
(k 7 11 0x10d394879e2f90991bd8f0b296394de648929327f29e1e19a9929ca978cac7292e758eb4440e6a172bb60a2a49294e2b5326321aed788e514ea9648549fdf75310d7688d728ed18f0114a4351a29542e58290d4e4549f286ab44150d7691a1cc9d52b95f63e45cb947ab1d0d878f509ea24a13153ae51ca394f554c3593330ed142404c737a960a334912b452b95f614b3a95a48c3592b3))
(br 139
(br 105
(k 6 10 0x4e49fb947e858ce6ae9fc2c6a93a39456ce54a14ae58f8729f32185d4c09d2967ae51caad90890b94a59289d2b45095aa59cd2c3f672454d54160224499142a54844ea3e86c15cb33)
(k 7 11 0x4e4e599bb4a989ea96e599bac728485cb4b41966fb2562867252d66204d7394a59072b102889da31440a854b39a988698a5096c509bc5150d4e94a4f54550a0c5c8a55098b3911a514c752c049e9722649d35a1a4650d14b3d50b966705))
(k 7 10 0x64ccc326668325c52a0a58b4c25e0a78893a6692c152169a6431c93a670d24e434a199b960aed2664ccee34e7e294817c856c34b141492a1acd5491f49d2172893a670533566fb044943059582c50595d8d064ec99598fb10d395f72121a8cb345c92b2cc50b95aa394c98698f05998b314a46a1a435622b4e590ccc7295a58cfda66f))))
(br 55
(br 133
(br 144
(k 6 10 0x1aad30d762c14adac697841b350294972046d36de54ccd2f09964cfe1afb1aa314d54699a3555af1)
(br 130
(br 153
(k 7 12 0x9512a44a94d51ea8c85287ece52ab30957ea8693170b328a5552aa17ecac3b52a3d51ac712a629eaaa86aa36021b44abf64af929223515aa82048952bb450a3632e51455449a4acc93c8a92843aa646a952951aa54a36ab0d)
(k 7 10 0x1234ac2352ba08639735792bf4929f23b61a152838b876acd0d474c99b85092b17202f9a0c6c1ae8d3162e72a57150394fb50a054a1426d3b4cd4c8728b38bbb43eca11ac95ac64afd4a88c92a50b94a09dac74ac18ea13154669c5d1b39))
(br 102
(k 5 7 0x1173b486945435f3230c776c6486bec2658e7c83aa661af1)
(br 88
(k 6 8 0x142a51e2d50f57c90d3d47ea858e0fb41bd5528d1ea34cf5152fb868831cd3911750c55da1179ca8486beca09558a9599cb4dfa3b476c35e295)
(br 151
(k 6 11 0x3ee1ad31194a91b391aa19329495ea2b48ca35ca18e72c95197687da645555d8c9a634d528d0f5394a9a4aaac986ccc435921caa11315555986b25db151ea6a8a93e55a76864bb4a28958aa661af1)
(k 7 12 0x18e3f4fb4652aa51f2729394567e3148a9ca9563a2e8d0e550922408ed4c94a394869428118a39542c74690d3b48690d7a8c7435fb2321a2b494a4ad71ab31435ea234a57eb4c9f9f27288b9cc94a4a812e5fa86bec3e456c352b468ed2b44c55b0d4cbc52b59))))))
(br 145
(br 70
(br 99
(k 6 8 0x2845390f6ac3453b14254c2668959cbb4515da5658a38c87a9e0a43daaf10a08cd9cd5458e7241cf5423c4164a74aaa4cd98a1afd)
(br 139
(k 5 8 0x516af2146c869398fbf4668ad39642415459c921a5a366321a7291f435fad3)
(br 149
(k 6 9 0x35696548959cbd4869aae51052c552fd089b793d1e49ea55aa2554d1533d7a95d82862d761a2c4aea8295415faf1)
(k 7 11 0x1e2a71e2ed0950a756aa5e3211a61aafda0be4b7b946a8fd869ca2b4e590a722b456ab30d0a0a55fa8298a315aaf978869ccc7d9338690c86a9d52770fd3d42c906d5a08d53d522414828a94a9946a9e254a461a3d4d521a7a8f1335aa830d5ab8d50c2f5a0ab64209554c3451d6f0c3334a93382b55ca8b))))
(br 88
(k 6 8 0x48916a51fa485e2d50a931d062847145b3435478bd67a20af5152fb1495464af1868c745dda31ca924a0b950c965686bc5fa95)
(br 82
(k 6 12 0x3b4fd0ed3f52a3d6426538c7e9dac7102718ed63cbc44826cf44e489828899e93d50bf4516aecd40869cf4cd29d8e3f50571be49e99a142ad3353d7c90f27b217a8729adfad5)
(k 7 11 0x4bae47a972a90a93c49aa121a950f14ab341accd266959ebf48b8f93d50d3b52a1da7ca3a81434c7728ed0f5909f31b4347cb8c50642868aea73257cbc55a4bd1d0ea4aa0af9668e509143e1a568ad66be44a8ad908f221a7582bd443d9a3e52156bc5aa99))))
(br 105
(k 6 10 0x17248932d52b43e4fd4495aa50e51337c9cad59e95a86941256d521a38ac5fa951ca7e8e5989ae394fd8f882a8b2b4cc389934b8689cbf505395f68d)
(br 153
(k 7 12 0x3e44e67a4e52aa2bf4ed1463e4d52352ae50a5235ca76c64868c5434ea28aa4dac528f94a88ad65454692e560f959d25192e49e99a7e8fd46a844dd1ac59c8a51b4cd0d562a36021731f0d59ea850d72c14978f5396821e440a8d1ac9)
(k 7 10 0x11a6aa547691b7eac4a5a431932486942254a535c14335023f51a102eb8c88dc344a8633f51aa10c746b160a172235033930629e76e57d8e50f546a0592a31014769612b059588346446df305272fb528ed2b4fb12b35d2a5292b6ac153220462a2a8da2592b3)))))
(br 139
(br 105
(k 6 9 0x6aa94b11629d13a81264529aa1aca3729fa910d528eb1418d53b8e53550d7c86a8a739a949cac5fa950d53950d7c8a110c5892b1f758951594ac545196235d1f4ace5fa8d)
(k 7 12 0x46902a327a3b6963e4fd294ed58a0c235da20dd719116405324acd74a81cd3253a0452dca8b5090b29d1f09527a90a72716287350a8d1a0958fa34a513a5293976ac507050ee2754626462a75020a172a8d1a102a123482a7506c91164c8d74a8a51fa76ac506102f93547eac54227a4ea44816489898a52deb2120a8690d4c5da7ac6ca0a7a4351fa299a2851f9cbf51b23))
(k 7 10 0x20cd332486a027a9423d5010ba91a343948d80a860a648485aaf90e54e9aaf569866cc459bd44ad233a92164c34868f54365e9099aad78a64464c94145660b271931512a82895588ad97bc61a0ca5ca358e28c8c9432f1724a92750c15caed))))))))
(br 91
(br 135
(br 114
(k 7 11 0x13b19246799ab2514a4e8a57ccc46a919639724653b412469989927456dd68b6980e28b4ecc4869323153ac92461733143606972e898a945ca4a294a198d745c92550d3498c348090d81a74f32f04352691b15325288b12f45b4c79a5d5a1174134c69bac9ba628e83ebd4b9a0bcd3b210a93e83ed053a8691d11b354999269d9587d20c934cd8f415084767697a2d330b0d744992f6d3ed057305)
(br 124
(br 59
(k 6 9 0x2a4459053e87d58bd4d5136489054cb345899a21491c34d578ab47a87d35e0aa50a5459e2264f2c5)
(br 48
(k 5 8 0xfaa53546ac045754d2c4fa1a67d528a56abd48ea9a528794c8829f54d4752ec5)
(k 7 12 0x1e44190d3c50a488f25b079a454e226fd414c527ed55090d3c5327f122265061e5261e4cd4db1c3f50d428fd528a12a5aad31135081e5224cc359a2a4a16a81f672a926eb17a9550cb1d19b0d3d4d55689923aa162da435450b14fe355222c4a520a7ea1261a848ea1a994289121a99668a1132cd20aa53d450b14d53683eac425cfaa50792148337905354faa107d6689362a658e4b)))
(br 99
(k 7 10 0x20a2ed350d284d504bd23254d932cd049c4d8a12f253159af30869f5625492524b1f28331528a4d048b4253a0d6355271324a1be83050da0da7d49ac542fd1e69d89382898bcd3b4bd161631d0b13ec152f92844d160d68b69a9479a266989745a7682f5)
(br 134
(k 7 13 0x35410b4d51d3b459a6274f250ac41e5364bb345492f48e4a4bc93c0c4dc8d4e20a7125ead2b2cd4c848b1448b3421552484a48a1aacbd029d619052467709d5889d82ae516f10a92e60a12e9d22c415169fd75320c997c0d2312797b4d4e26449aa49724640d2e9d1055ca2d86f5162668849869d2c4cd94a764ac8b34c9db0e0aeb)
(br 129
(k 7 10 0xb912175b14949721b4909728b62c54898569724e9433158bf4276624551d898b92823cda69d12f5055a2ab2f5053af19088b3c562f511f2844b8774e9f682242ad0f2589f43cb15160f24ba74a161b54464c54c4f2cd)
(k 7 11 0x14a4eb5452b148e95d25daaad1238d8a5274504c2ad6a972f50ad5c93af31aa628f54e8f33d439b555af119a4e88dc94fa5c95a1aaad7891579861c6c8d9aad30fa4bd5a8b186798c6458ee9d7a92519b150d5aa943051864153a45bf4898c99796211ba69f60af59592f4751522a8e962fd3342b5e20ff1350b541ab558e94735464aab1d8989722c35b0c5cb4e5e58bd67ea9))))))
(br 63
(br 105
(br 86
(k 7 11 0xd53d444cd77a9aaf12022c5fa44c3ec85ea22dab0310929cee3ad170d1aa3f5253d4d54849e0faa10fa9d358979e32535494a5e90bd4ba24af1142fd58acc28499918eb3ce4240c4dc92a1353354d62bb192ebae5ee5)
(br 78
(k 7 9 0xf531d2125e829058ea42e51ea3f58e3d6063d6423f51d4152172d0472872d06061af053546bbd50d78a2c7292123a90b95ea9920223af5818f5908874ad2f474c98688ecf495c149cc844751181cbdcaa7)
(k 7 10 0xb10b10c6f93ea844cbd43e9235c87d4c848c8a7c8878e923504f91326b36cf443606475033e85cc944266ea2c75d72f50b94246e53e89321a91588f9394599f272a9c6391b7c891cf48aa072f729f542d5)))
(br 80
(br 114
(k 7 13 0x9291b7ccdc848f98d90d81c8ca09da929aa27f5323618e4e81d04f93566e40d2791859cec8ca6f5324e63a7ef348cd640c1e6458ca5d5f2a646d6681925475e7372072343cf495845431c266f53232455099bacdd649e4648c8e9591f61ac9109919e6072f0a75994195a464ed23638b309da7a6f7ed04a2a7a4ae82ed8d83b65e8e87d6aacdd705)
(br 99
(k 5 7 0x1627d0757ea0a3f6129d0f99289ebccf9849014cb143790d1018dbe4fad5)
(br 129
(k 6 11 0x439623793284a1aad10a1d4b13e94efd0f99ea3a424993cb147e8637c87d2b4fd1533d37b54454ca3a82c52f9bc54daed)
(k 7 13 0x3c44163a95bac75a4a8aa1a27f137e88ecfdaa3ad2b82aa41d5fa29e0a1d68da1a474b17e9f47ea1b09045758872c6361967a2c64f255690d06b8990f3f13a8488ca3a3aa4b4b3c67eeb23a58a564ee1a2c6a71b7683aa1a7d29cf106f29d2f2833f8e95aeb6aacc316123cc7e98b139f842bf4c53545698a6ad4e36f9))))
(br 100
(k 7 11 0x62a64ad1da9d15a21aed10ef508ea1a8197b15323f4ed0cb0d23ac54ec0c3b48690d3cb15220ed32a1c9f8c584a5d5ab30f512590a5f3f46d5a3f50d4153aa91035384352e7d5481b49338c344f6364fc8eaa71b40e1a7d0eb9b91d8da1ac54c8a723681887484889e6627d12123a97c25d629d0981b153ae5)
(br 120
(br 78
(k 6 10 0x3d42d94e76acc7a9aa6b9e7210ca3ad1b097a9ced93d552226491a9c59bb55a3b5af0d1ae3d4ca12ef54c8f525ec50e22a4caad3cd4e4c4aac35db03)
(k 7 11 0xb919a912c4434c52061951640cb39fb3522a714e3d5aaa909faab0d66a647c8a72660626e6324c2a4f94c96c2a6266f099548d559a5e7e12654c9486bb43e64a7aa663624b1321c81c8c898f5356461f2f39f8308ca91354a9819bc8da064bdd65b20d16ad))
(br 130
(k 6 10 0x4eceb72ae435c1eb1b3e895b1c8dc35da8349ac43794e8d8cd1f51643445ae44b9f5caa907d548eb8691b7c8769f4405f2c56390d46dca9918e07d91c9dca4343a9dab323a80b1c939d691b952e9d)
(k 7 10 0x13aa90ad31612f91726a8793f6a6e50e5a0856b54c5848fd274434d55698b09a5acc628f91aa628f709668c52e490a4e797289d7eb1c4e9ca314f209d7acbe821aaad316130310d395035682b6130331c6698a5693a2744bdd66aab612275dab30979c4ed4e8b325e4bd66eb4fd0356b952f19))))))
(br 143
(br 75
(br 130
(k 5 9 0x1aa8b9f2fd2469da3a80b1d271167c99280ccc7eb4c1323b4b91da7da5a4eb39da46e5)
(br 102
(k 5 7 0x84be47ca1a63bf42958f19133868ed59891638c57c9aaf1)
(br 60
(k 6 10 0x10d103a392280992fd09d24b0d789f2c50c71425ca046d418c748a02d518eed192599e652e4648ca0bcda621a6a9be06e5)
(k 7 11 0x86ccd093b46390d81bc4919a6212d3504c981b94505e68c992274929aaad78c84798ad2766654da627459ab4d22854a10d3c55a6aacc6994a34daaa9394de1a6e524648da6a91c669b1cbe6b1e2355092760631452c2486a7502314d518a6ac25662b4c543456bf456c6456bc5161173567a64c0c274b97e8a08ba9d81c8dca87))))
(br 105
(k 7 11 0x10aa1040bf4e52f8fa9d0d5142e53c8ad58a440b356ac522117505ca45daa7918eb1508ad13d3e95ae54ca0c24e9d4090a3cce6394892141e5ca9137a9c5295a4141755286ab5e22741aeb93ca950521a5c9553c55ab17e93d4bca0c1481905548dc52b1dca8b)
(br 99
(k 6 9 0x8087d7293a4c8ed40499b95362a4729da9941c143e4be3960a1fad50f282b9506a119a3b4cd355063b43c91641b3522f1)
(k 7 11 0x66a441fa728d53967b233c8a5b94912750ea1091274f641872a74f22744eb950ec913a7e98a29d9a6a9daf1166107277294b1ca83818b32a4f9282e51cb27829032065995327789cc66872a455a3b490a7ae5528f92cc95b0c434b941a022e4831bdcb33828b34cd0313a56aa4504eda989d2a66627acd43486bb6076f0b58b19dab4f337cfde28b))))
(br 151
(br 55
(br 105
(k 6 8 0x2a422c8954922d510d2e47d54932e50f55c8455caf5a68d73967a35c6a972e53ea9422c6ac0c5ca1ae57a890a1a8b2aa989ea4fe4a86aa5e2ad)
(br 75
(k 7 10 0x1f3232123cacc435663c6273f166918f589b1c334c535566eb0cd598cd3550d415f23150d122cd0d543516ad788b331c569930d76ccc7a9aa21a4450d78cfca08ad78a2c285aa869da79a3886b248690d62bc667030d52e43cced662e50d2ccc7918d519291d1e06e5)
(k 7 12 0x26480972a517286aa421aad35435d553550d56aa666f11aa768d543439a1dca054ca50d48bd486bb407353a461ae5648ed434c918a86a444fd226a952153471ab3345ab5e3031662022cd72a52651612b809aa5ca2d522e4a9265ca78872a64a96484751536c0cb32a43547343b9542eb1ca19b01999013953278942c7)))
(br 47
(br 105
(k 6 9 0x15a72a8456a1a7a9ca911524cdca9d03c9f5ca3954a1ea7d099d84fae54ea1c32502122569cd522146a85d21e1a912069d72a9c32502204750e6ad2c2869f55213a5ca1b4b40c92a1281c8dca97)
(k 7 11 0x1c70d3946a88772886bd486bb41b5da9d0a748853c353ae56484c94e852a421a4466848a9d8a6a9e4a58a791888d2ce6354f51ea30c7baac34b69d78c0c728ad2a5e21ca992a48298a72a75921e3032a424b4b9990343b9542eb26621ac93c60609199be482993171e23d59303408ad4fc448f53ea755221a5050991c0dca97))
(br 105
(k 7 10 0x12b35c9d14e8eb543552e2de4654155666d54581cdaa86a2de2ad18e439414e8359f52e1d45293ad706b78ab5164855b13a22d5b6f2a42752e7d4c845ab54ef507d4e8999f24cd0aa12750e0fa5756c938a9b55d66b4b85c9333eaa4990b93ea94505ea9d0baad45881a96a990254d0a7313a5694a8b1421f54a4ea1d4ee5)
(br 75
(k 6 10 0x52f066b2a63ca12354b972bacc304eacc78aa4f931cd7130e5938f5a5c8c72c0c3e59a76a1a9c876c6421a8545bc55a21af13b59219a82be60333)
(k 7 12 0x22c4db1c72bac1196693b5514e4e98ec51da40d3366888c0d334ec352209d99a2dae12229ced3553b032269194b1aa86c8e662929e921aaa1a6581a2d5af10f1869ca2a44cd0ee57590d474ed0e6869e2719aa911e276a743d90ee5819092758ea1166275524cdca1ea769ca991caa121a7a98a26ea772a441de1a5550d1b5da1ec7321dca9d8184d8b348b14ad2a450b95d6c9)))))
(br 159
(br 105
(br 55
(k 6 9 0x7d24289c7552f5132e508b2249154b54458ea489e61f4b972a948e89722e42588e33c445b5626ad)
(br 47
(k 7 10 0xa125c126d55487b5289356984162e38e8719271d1c6f90d649d06be24de67d08550922434fd3953a354e51caa50d69d43852952295f2729ad2e2b49d10e90b9527170895488721ab1489412971d3553a1aa86b94549ca6b24d0aa7)
(k 7 12 0x4a4498f71d0e535622949138ed742c63a7c90e89c947e9ea6a9ca485138ed0432445b5e524f44c9525693b211aa4eac63b6b03594ee535c3954e87a5835b5c759af4b9e8d714a22d5a5990822dd71d3e56353053b549d8e89d35602648fd15245bad5a2429310a48526eb1262754e8772872a74872668b6bc5c22c195271d5692121dea1729321dcaf3)))
(br 100
(k 6 9 0x8e9da912a48ea744c8e54d8e51dc7b4e9e439542488a713c27b953a8710a2a64a4748ea449d6289d2cdda28440a44a91e69d72bac4e9c63d481b15021e2ad315663d5521e68120679a75ca97)
(br 120
(k 7 12 0xa90c53544e94e878196c489e6c707933522568ed335e6970629274ec444b9173b0b3669ea5098b39488a91da4c94f031da972d616c97a98979da2d5a6b82c4d745ab44949d59bb4819163e52ecd0f945b15e64f14263a1a5490d3b44a542d524a14f4786b3486b15222cc8da32888912a65303133b5913a38b32a6768b568f922c63916c5142ed0ad908c392b35e66f)
(k 7 11 0x27445d3d81b9456a1a6389d226ad599caed1362a5263950e11714ef972a1e063e4e340c76a3b134b872a14a922e4f6530331c4551720679ca51d9e91d89a5cde0de13aa743b942445f1226f818915989d1da7907b475233d72bac274871d5da40dca9731e32a1))))
(br 55
(br 167
(br 99
(k 6 8 0x1f472899a2da6a5166414fa62a64315222127ec8e028e82cedf2372a5c315f26a9fa8e92372842922d539506a1)
(k 7 11 0x3946b8e599c14132cd35cad908cd354c512399ab5f2f111b82916909053262e3250572bac224855287abe4e54c8948e56a872ccd72a54586a94af93952214178a3aad242f523a4895ad539552d31da6695a8e8ad6a8d3035666f156a2c3c55ab390871bac2cdfad38b891b8c52b4c2b647337c85ccec262fd6ac8c3583e9662b4d6d591b4dca97))
(br 99
(k 4 5 0x12325691ddc718a135d8c79ab63f5c73b)
(br 75
(k 6 10 0x434f945c79c847cc2410e4679966e511d86a421e5098b826642b372bac908e31453567a92a1b17a588b2ce46d31173b54118ac3948ad10f3910e245873d918394f33d2a284c4c56c866f03)
(k 7 11 0x529428120aa9394b31ca3b60a1daad78a2c3c67a354f1a0a7271899244c92848c921649cc6692978a2ede264c912272a849f031524891619a812cc3c5aa6692b82aa4e522ede354ed12179bc48ea4295c1462b2481b949eeb14b252414e59ca631b10f2320a3f5632bb7844aa42e4ad4590ea51ea72a649ed3))))
(k 7 9 0x64aa4648f33cb94355d614b8ba7552213337c83cc5ca5cec274b9a5c8dca9713a3551d568fa272fd35480aa62e3d4d51e6a57c91b11d4ebcc1ad2e498ef23097274d65385c93a50bf5271772b4c121474fa9d698f1246a14d8b92a49911b4cdaa10a7972a85061cb1738c8ea72476d7134cc99cec7c8fd808fd8e85c942fd72c8d2ec7)))))))
(br 99
(br 73
(br 135
(br 121
(k 6 9 0x1ca1f63a1253cd748e95d46c4d8aa711a4754223ae54eae46a9ea2345351af53552aa903e9434d6a892d35ea35446bd63ab1)
(k 7 11 0x20a8d434f962a9c505ca789397eae44aa0a3551d436424eaa48690d788508fa5044b4ad54f9435fab11ea434f55390d5c854846a2d7253bf486bd52a474e522a549425cbf42a63af58983e58aa71423e61aa911a8ea82b98290d20a86be4282951f27d9890986bf48a95535ca49f27d8e88d9897922b3386bd5633b))
(br 63
(br 88
(k 7 12 0x24a44c8d829aaf11420cea134e4a2567cc144fe4af19d87d24a6f12a4ac8ea724b3ea135f07d7ca3b4f91bf453d279d92578bd409fc94faf127ed324e9fa85aa7abcc255fa5161a11a4ad54790959dcfe3224f3b12aa4ce4939272ab39afcac1e64ed78290b48c91a3252495928d74ae1b5f1e66b86f9dcfde2ed)
(k 7 12 0xf27d4b8504f27d3b60a9d07d3b60a1f5e2951ca246948e592a4e7d6a8e5075394fad5898729ae396ba7d828859546a8ae7d4aa843c67623b05098b95fb23a78f13d482a46e5a08729f482891b5de29510a4aa6c1e5ca20b0b4aa864a2461aeb378a543a8955991b49c6b9ca9cc8d3b0576ae4828fd4a905142d51fa82837cfde29592932a9))
(br 55
(br 167
(k 7 11 0xf31da1caa5285e7192368988dce4d71fb1d172e59dc148e8fd728a15c8e52848d4850552905236fd548fd58c8c3f52191839646fd486964642a5faa11ca23541529fb058dd7c908e53f63627aa52a5e635505394404e598bf646d3)
(k 7 12 0x12179cdc3f521698fd8296378cac255fa3951d162ed12a518e59e90d58bf64627ae58c85cb945487d5091d4ac8eb9566fd828c50f24adfab91faa90951665648ac5e33b0fd2a4b11fb053c6560b392bf424a955992554962f19d8a5acca9242a52c646d724a8e8a5909550e58ed0519162f1858599aaf1233172323d4fd78c2e26122b1046a55521e459a557224a76cac9158bc6773f))
(k 0 0 0x0))))
(br 121
(br 83
(br 135
(k 6 9 0x2a490a3a7d14b3146bd48eb947aa6250962d50929e5321f2795287922d2f1160f35d262e537c4d1ac5)
(k 7 11 0x296c548ca103ca358af134c356463d87ea788d11a9511b211dab1162246c53d9e6be7f0e623626354ed0e678d2c848c578cf46a94b21af8a53c4728c5394d59e8e58ea84464f21e67a89a369e6f0e68c837b55e26983e98af10992c4fad3ac8628aec9d424f51d4c845b4ca15891ad59189ec252327a4e91b190d63986b1f8ded3529254644abc5db2f))
(k 7 12 0x142072a2b4f469be320d7378bf336993308d8ab8e1ea50ed8c89d1e47aa361e7881f62aa5698cd1e2d510f52c5542b112a21f151f285bd4fa0d3928ba3e9da3b53aa55c82347d69a940de1bcd6d352bd4359124c5254a942d51252764687b35529713a1aa994b8474a5729156a99a6f0d5589fd420fe4cbb412ab1204fe28425a541f67a9937b55e2b3))
(br 133
(br 89
(k 6 11 0x1325087a9ca7b6992f2f092a5478a65a62652f1f0b1929da7f0d35292e1830534ca09daf10674fcd37e86776ce4504ed52b94d74a90135c6990182b943960aed3c5326f)
(k 7 11 0x1f43b672729ae6f0ed20b010de1ccd38b92376b954ab91ea245aa6682561af19f8f507b82c04d74e8979ec12b0d48a3a809ae6f69aa4284f15487ec944a8753960aed5ca6c25ca110d3a9cad39783eb047ea0a7a92a3f5421cb0d1f495315828d1da7e9ca468ed8c83ebd4fd6983aa025c9f490a72c582a9421a509d50a4e4869ea7d1faa1468cd1e27d48ac4dea3))
(br 139
(br 55
(k 7 11 0x2465093338e0a69a943b50d4a8fd50ac47287ec0491b95724fc3eb4d5297095315821a6829f4c552810dfaa13d498a1a62b051a0ed829f4f51db31434a158a8c53dfa52d2b48ede12ab108b6ba94d6404d799acc285fa3144aa7e2c5a64fd42fd105a8a7e60bb672464a89830534e3a264a5809caa7)
(k 6 10 0x97c152334d4a3b448d1a295a650ce5628b14214ad32fa8c1031d2470139542394a5698409da9b88169c74e546a9c4e54e4b858bb6322cc52e76a70e58fa5c4f1622354e5f828a52a4b12cda67b))
(br 145
(br 55
(br 83
(k 7 10 0x254468fd3b52b5f20a6a98a3c48d76828cb22c4975f7ecac2358a76846cc446a85fb1d19a868c52c70d788819f50d76a44829aa52c042860a6a99a2348ebe58a4c5634ee1a262a51629526286a35fb0f)
(k 7 13 0x3c42e4959898a2e4a1428b9284c58285c94262c14959c99aa50fd3b50d4a8cd3e4f150ac42547d2023b5cab9528d71aad354a5c1da729f58221a629c47ea547d20a7eaa51a254b93147d528a51e2cd24aa7bf486949434faed58a8c3f4e5a781daa0a54769ca9925d8c9cc4d4fb786bcbe660cd5090d226fd1aeed4aac4feb3))
(k 7 9 0x11b1d3c50109d7690f0f25f24a1e5da9b0e58f92587a5d4ab91e220305255a6354cd23a80b4c9d4b8f121a4aa354ea90e5698950e54a8d3528d31e5324f8f89d254feb31a63b51a7889924469a543b52a7f59876a54792568e89512b0d87a354eb1))
(k 7 12 0x8d404818e5999c625d523d5623d4a953c3c538a7468b92a52e1eab12a4de8883ea3e539cc394deb321e3e6021323cacdcb3338d4a35ce52c4459cab376c145c90d14ef554812a7387a9d62f11522cd620d621ea999bd54ad3))))))
(br 83
(br 97
(br 135
(br 74
(k 7 14 0x7d98c535aa669297ebe46a9313edea7e8fd1214bb55f275cfc415fa415d72b0cd948fb275ea046cc68e0e73137ca5fb032529788124c409264ad374bd3baca8e731094fd0a549594e9ed422744e9cd924687c9250c91aca5f64fc9fd1d3b75a442aaa497a5628e9dbeea28482eb2948bee7e8513b51d2f4150ac1379334ec5668e97c0c9791a3d8fb3e52f2b33b37cfd2f0d)
(k 7 14 0x264891aa9118a476063d44e92e314d51424ba749f0d978d513af5067469034b93ac590a049088d5888d122284973e9123551a6766819c97324fa163034ad0d46bd490b56a238cb11e2113484dea399cc93e91af524297b542362a928379edaacd9f897c34cd142d52422365ef521a19c7395c153aa9))
(br 129
(k 7 12 0x4550d1ea4a93a628814349d469432321a1d69fa3e274be8d2858a1bd9b1912f23efd21aed23286b3486b1522fb1237e89d10aa1768978de91669ea0de673cc1bd9a9162bc476897c362a12e54cbc408a354a35ea08146a5c9123a9d6288a93f94bd48a813c9d50cbd1f94bb4564278df2f50c352ac9)
(br 117
(k 6 8 0x45c868cd4346292b21598f118305959bc25d021bc4ea5d667dc7c86a3a10259c741bd9a918c8769aa24a6f86a45f6122b32a5e33f)
(k 7 14 0x2844eb24f124286bec7dc7c3ce422128e9932f869211aa6290182923414957e99af907ab262e3256686cbc8b9671f9987a98b130fb54b3462a5e31626094a4a8cc35f66f4a8889da770fb3b9f2549bd9a912331d0b376913235ea3c58a3b52ac99fa5c13ac986a663ec1ea76a052a4eb267e3e43d6a23267ea92f84acac6299af943464848becc940cfcdea3))))
(br 121
(br 135
(k 7 11 0x5891a4ebd469b54789ea275aa34d1d3d4498f646b55523c51d3d43e893296aa9891ad545ab44291362839c85ea21245ab5aaf90c58a9210a590a3a46a75eb030de4748d319198184c9194751146b153a4951911a22c4f4bc85aae5)
(br 105
(k 7 11 0x476067c89b9f497a7642f512a2852122e90a54a96aac4295030f53554b2f1e26aac44694a11b2f6ac85164752525e9286f7a91f6ac855223f213d44bd212ca627da3f254a852c7c52cbc5291b372748c845cbd1f11a7f90b55caad)
(br 75
(k 6 10 0x23315206ed22e7ca06f50992966e46502e50f997852cbd164949493af5242d55487d9da92884a95ab2f1ab1f4a8529261bc93295ab1972ab48a9ea7292a4e85d1f49d255aab3)
(br 129
(k 6 10 0x1379eb1422d5a13a5d1e49525e17c7f9ea2d8b231da7293a5889ec8c9ecdd8aa11292a32f7a83fa5f37729370a12b65e4aca5da3953ac907f918de888952b456c45daf1)
(k 7 9 0x35497bd51b230c52b64a9088723481295ca0f252b963efb0ad3ecc9908fb284c954897994a1325ca193254ac4694264aa478942648d543acc4387b21d2f7db94ff2704e916c58b9ca314e51024e9aab31ca1aa7f59cdd4213a9515b2107d275aa2549d76acde2eb)))))
(br 139
(br 55
(br 105
(k 5 7 0xc9192a5354414fd4352ac120a8e8957e8916a8eb4744aa461ab10d5435f6435fa4347db55caad)
(k 7 12 0x9db8c71c4c9196689d2c356023d4fd64ccca2902868c99988123264ca50dab8fb464609928138e7ea311d404c53954211ae58c8769faa298a7aa444a54539ab4464e6e57d8f522aed3f48a98a7aca4e364c0c1db194152a20ac54090595854cfc589822058b19183058e886bec62c65224142366e11aa386b15caeb))
(br 143
(k 5 9 0x3ed333ac8e9ca13a87648ed3f64651456a8aed232e527afd7dc0c970b12f852ab452ac4e6d3)
(k 7 11 0x28c409ca82bad0316249b4c7d992698ad3149ba8428dca2b4e575bec1f52ec9058c351d395d6d3498d51cb372c4768eb40d5a40dcafb13a47606c9162d34393143424dd6c51ca58a84970e35186381b245894618a21d932981bec52889a968d24d5a1ab1d21aad58b4cbf3f1da829f63b5053ecc91924f51876887569cafb1da8a8c17a9cac981886a451d0e6ad394876992f2f)))
(br 73
(br 135
(k 7 10 0x3d460bf4a920a98a3af90fd315f32915211b13415f272b5422cc14aa0a10a952a48b58c346a862a2de2314505aaf590882bc456b55f2292772772b2768b86c8c8686734d5272856aa45698262be4e50f24a9630d3b91315a62a1b211c66a9d633a54869f23d50d54ac67e39482be42352a4960b0d08d6288d56c843c5f22364286ac51747)
(k 7 10 0x22c69be46ab9434e4659886b4c86895788f1435a675cac3b4d54351d1aae575acebe6f1da474ad15aed86840a8c977286f08d8690297648811621955a729930d162d57d8a33ec90a269722638d463c5d62a4e5182f9699be8f3f))
(br 145
(br 55
(br 129
(k 6 8 0xc51ea62bc4295a66297c2550d30522808f156a1c4352a21e677a887bd495295820d37a92b0d09569bc55a10f789e58a9b)
(k 7 10 0x1530f1a6879dc20454a361e0912b67ad32c611a5b34d370f3bc3415aa318a609090f2c5304b70f04a8fafd1230d58b4ceef9092ab4c578895214a96a8a5a6c58a0b3b8683f51b0d2045698af1518255fa7aca4d53c42555a1e24b1e27ea6d630d69cac4b878bd4cd3149551895152d5295a6b3))
(br 67
(k 7 9 0xf53b478b342b5e27ac845684f16727519a6314609a69515a8b192b33fc3456a021e27f5187d2147e88586a450169be48099219445a34c9568f1192588f1569fe9e0ad78b344e9e2ed1226494511a64d555b0d20256992f59783c55a6493c6692a24562569fe3f03)
(k 7 11 0x2b426e3e2a493a7456a2e5f0321a406064355a40e3e9704ac34789eaa923a80992b39389b15a64d3c4a99a1daf10a12368b0d3d5637720223454bc55a314f564cbe067f2526a895788f5908f1818d57c85d33493936958689521a819fc3f5053d42fc351a50a2d630f)))
(br 151
(br 67
(k 7 9 0x434b3296e53ec325f67f20282899ab5e22cd337da2c3c456bee1a192c5335667c8c904fa590d9fbedcaa303790d8882da2ddaad7884abb4f521ae5648ed2ab0d3d4c9394434faad7dc0c3d44a93b0d355224347aacd922b2731f4325430d355cad3)
(k 7 11 0x10124f0508b22276c0d5af10f12743f8de738188b1cd0372bec7290d1cd034643e50d2a66689a06f156a5c869c67890d3951a52886a544a9fca914a8b58c3c12b03548a9398e310d4a8fb62c0c0a1819cd2ab33f899c34e51ea3c4a162c0d2ec9))
(k 0 0 0x0)))))))
(br 107
(br 89
(br 63
(k 7 10 0x34cf310d4a93a7ac8c21a7a90d495e3234a9bc78942ed15a42cf3236ed4ab24508928fa95698c91daf17988d9ea86a545c942e52068d92578ab4a5a36ed91a1c2e49d8e9f20f591d3c5692a1927890c573ed7e4e0ad929daf11da8ea5e7e93)
(br 55
(k 7 10 0x9578aa44a8c93c553030e5236ed52a0a24c79ab5e28b085a5ef5395323f5231ca15333869335bdeb2f21a434792a5ea7ec2d2a2e4a90f597a2d4ad30f134d522e50d7690d0a0c8d26b9729231a72f1a70b1da86a0ac31e242e1ac94a83e6464999269ca4649a70d3c55a97)
(k 7 10 0x87091a8d4228d9214a4f12227bd5a61a6358e58590d24664bd484bb66687091ccdea42464cfddac34bcbc4149d3b56213a7d3b54a458396470314ad33d86487887350cf4e548c0c78827d2d428b438993b44e92a82b0c3a8b9868f39f8ed3f52a2072923264c34f156885c3476a46b972a1d2f1f)))
(br 97
(k 7 11 0x4ab244693a5f08b8b89512ec58187892676a0a8b10f7e9da82a553a12a971e24597d46b9146819f21cd2ab115512efb09fa1e37a5df6958681425cc3d164bc4c2fa8c3791b25e1e957e89713f4b946fb09325e7e2c4de27e9797bc425d2a25546c92664bd164b89549c3deaa9)
(br 88
(k 7 11 0x91c6c3c6470f1e221ef591c0c24b0d9190503fa56470d7c91d455e6d312320a788f1959053ecf186a544a8fb7aaa4fe13af508ea75eaa91f63c6470d12386be61e455052a50d0f182887a7e9586be5a6930871a69386929434f17c952a3)
(br 92
(k 7 11 0x10d1e7030919a72f72869b94de454ed79a9478a0a13af34583b5169d86a0634d0b2072372a1c4fc729fc698f190869bc61a34dcb2f43a8c10272a1d2e51843947176988695248c8b72a5c3c4fd4a845dfa951fae552872a1a9554b4cde34c3f696698ed3ee4f0d1f7212467d876c15233ee4e4ad2369b947693b3b5e2395a62a70d395217dcfcfe3944352a3f4e589a0a8b21a72c8e1e93)
(br 86
(br 73
(k 7 11 0x973247c8f945bc4d312e21a78c843f652869e295699bc919f6788f94ac8ba58a31f6a939421afb4689d7890d64a564e1cb212464a50d3c56f95a55a61a6950f390a3a9d192243537d9a70d08b2652a468973edf2f19f9fc254f978a1a12b0d21a92bc6470f)
(k 7 12 0x37c8c1e299295a6f321e22c6f235e20f137c8cf36990d10d37bd4ed64a54919233cde206d3fc8e068709586846b4de24347293386b4e1634c2b2958690321ad3788ed04f72a653b232468987d9170d13ae569cbcf610337aa5292744c9daf1798f51413c49d79a2c99a470d0e691a1a1e73f78be491b947a8f5434e591c0d0e971924687c8a125cfb7288b78cbc729fd0ea3))
(k 6 9 0x11687864a32f38186f3cda621e8b275263e47291a42dfa812069d4b848d333e65e3e4fe8711a4e82361a7d1a66491a953fa4d46c1))))))
(br 89
(br 55
(br 97
(k 7 13 0x19278a0a324f19faa48288acfd7220ac91374a6069fa1a7550bb4448f35c8fd23a7e9949f8f27d1034ce7a978f27e88abcd1d9f97542d511d24a6aa2af39f9331f73f54b34476429f9191d71d32512c51ea0cb3f76a2a4fe1a304465033f9c90326e6acfde613f76ca41c4f59fc359295)
(br 106
(k 7 10 0x1332670b12f818979e696406664bc7da67171ea56a02255a70b9fa1c3965e394264ad255a64b9192f25f4b1f64852578cfde76320640c91bf63a4247d90991be469bd491bc55a2072f1a70b2067ec8dcb4f19a869174be3a4bdca04567a5d50c648fbc5e6eb)
(br 100
(k 6 9 0x4bd0b12a62a045765e3e98a3b4fd0faf556899a2af527ea0bb52b2925e8587d2b485a548abd4fd9dc3413f4abb5e63149990d6990d22aed9fa5616f1)
(br 76
(k 6 9 0x79889a7f37434eaed05093f929966e4ed234bd0b86b9447485b966e07991b961ac509193f9292390b966e1f73f869253d5e2ad)
(k 7 14 0x10b32a1ae523a0eb97a1737729e2c519a4fe1a25e91a1678b34c19c885cdd0d728cd204f179a54204733a87ece4409e2f34a8f34750b6683b4fd9ba1a6572a843cd2a4058a23efb44cf31393f5a647e972312f69a7f0b72ae40f31ccfe27f33858c1359966e0f93b666819237e996520fb32cbd2342e1a27f0b78ab4395423c58a21c4867f2914b43c34f15691d18a41523729f57293)))))
(br 63
(br 73
(k 7 12 0x42c7292590bcd4f0ad354e579a12871e62263d52590bcc82a428990cfb5f0ed4e95a415251eb21434fa246f51db0d348ed1fa90d3e3a4843cc94fb425aa15afd15b097cd2c6a882a3b0d1e7214ea124edcaeb28e24af390876c64f1898569aaf342d0f3f)
(k 7 13 0x49c7d9da810d53b4cd40bcc2b4d5818928c5354ad84bacfb18284873434b972bb6d609bb95d725193091224255a1753f72beea6394444fa5907ebee7e72c7c3967eed8587cb147e9dac134c5c90d8fb943b56f9ba1a0eaf91fb4194894ab68b09918e525492a12cd3548493f769e26a9ade687))
(br 143
(br 67
(br 39
(k 6 11 0x4343ec7d72ae446541798ad72b54f10f36a9e2828f32ed6472a0a355f678c44949e64fd3361a16ed0c3869e2c90fd1cb030fd84cce1a40de323)
(br 31
(k 6 12 0x25f6322a3a95a2128abb50d3f52a4bdca58dab032d6a9909394fd91d2c404f13f6a63c448c364612264c34d561ccca98f179986243193c6173f)
(k 7 11 0xa121a5cb940da72a257221a3ce7a5d50b54464ca449254349f95348cf3a4a1a6550b34489ca64923204c93b47e90b7691948d9a45338789933f394ba3f50d60a5485875244658688ca54ac9d652514ed08a76c94957887d975116aab411166a4499328e51b51d1e2cd448f14a8399e2591955ac5)))
(k 7 12 0x49541649054cc9c24a7d93f1fb55021e2ed23a9d3943cb5532f322a3c84eb56424349f93aed3248c9928122a13981a7f29769237ea1a754a87ea12752c68148c4a8759da953ac659a4355320264cce0ac3))
(br 151
(k 7 12 0x44cfa3ca648107a9ca9d3553227ed540bcc858435da9140486b2666434b93549d18a6a93a991236a93a2753f4261a7527b0c325d6395a61a48197439606284e57587d699649faaa54caf4b08135476ae516608d572bce8e1d4b5d2c18652591da5150d3555a809930999860ccc1f5ea6a9cad38592321ac93b4a58e58887d64e0c142ed324ad2e4b23550121ac984ccc3e99a809ca395da79c2c9e87)
(k 6 8 0x125789aa9910b8993b44ebe9312264932324ea4989c9e6f10f5315e2c9afb0c998b92b51d355e60fb72ae4f13b478bce1687)))))
(br 86
(br 67
(br 114
(k 7 10 0x25e1962e5924224c92bce7e40cf38f8eb28c93bcc86c0e5efb052cbcfba98939fa063ac47e7b0329450c4c819273f8b889c5cf34bd17191724bc97a3eb94369613a8693e4e3f50d2e43fa3e97a760723)
(br 69
(k 7 12 0x484f92064cc76c4d038cc5c7ca428192124292bc67ef30650a11654a769ec78dae66899094843564319242f1799532224a51144dda7a9aaf181cbc3f5f28692f3e4f59092143447d8297be66653d2f0fd78c7e0723)
(k 6 9 0x3c48b91d2a7254364709126869aa4bde33f14a7e92f868f11e29d7a92f6ac0c608f3849f612591c25f24bc1f3099193e1a3ce7e42419e4697bb60642481982849bc94909528fb7ec7c79cfe2e95)))
(br 73
(k 7 11 0x69c5c1a4f91a65f8bcfc35552729bc54d0b9f9f21a70d0de9fc94919a69fa2ef55489fc3492a3291ae5caa32324749fc94f55489fcdcf143df24648cae5cb130de848f135438cd53c67e356126d7c9554352527e4e91d69bd434d3f4cb555254d0d354a2aa69f8b98b9641a53a5057248e1a0d6f36a9dc2e4d5a5a7e282b98b8d59193dca3c43d5a68cd3c4669e2fa273f091d05828cc3d1721)
(br 61
(br 151
(k 6 10 0x86cfcd321a7aaa48b17234e1a165da9512334d0386b943b476b953a40e1a242f54950d335e29900fb3f78c94f5548769eb293c6064941cd594abb469bd61ac912a7288b1ead39491740c8cb9572a5)
(br 139
(k 5 7 0x119226d338c40e9e44ce39f86a9c74f1c713699bc368d5548d5494e59088ccfca50b238a352b1f)
(k 7 11 0xd3394999bc7719a909c6434d5394956985c8f92a5e26f89cfc8e9aa355e259d0f22dea49d0f192fd8690f0fa37933511c64944ad55ab0922df2354699fc4ac7c869ab0f7286f0de3d4d587c8487a3eaf8de5486f6aa56072311f6993a1ab091bd2a43d1f4586ac3df249d0f1aa76c7e06274b906f48eaa52b55ca294c944c7d9da9514acd22284a628e90990878b264b5f1257897226daa22cf9719be7ef3)))
(br 55
(br 139
(k 6 10 0xf31ab0338c394d6d30c94a8cd19295948e533495529cc2e5460a535b5606718b938c1199ec0d2135b55a74f0e62953f519c73b10934e525046995c69c2c8d5c91d495c713)
(br 121
(k 6 9 0x3c4d50c9ac9aa136d3548a5264d545c849fa52719e242426e5e8b6abe44fe6e5c925465090d627917216ab941ce6e12a73949e21ad09474459cb3d254358d38fc85ab03)
(k 7 11 0x43421af569aa49c89ef909b6ab946a8d57ca1a1ab0f728e5435a677172868cd485aa38cd539443d4f2fa263153721a087ac850d69a2c13d78a1afd2c64dca51a528528d33967a6b03d5a66ba7c849526dab030ce609ca21b21242e5698f9434e514f90b4cee335212a464a543e4a978c4ca338c868f53555272b4e7f0b)))
(k 7 12 0x132a93e44cb94998e569c5c255da928f5354ed1aaa91da354ba8b25e44d219b9aae513f22daa22c25bedca395da954692f44ccd1ea6ac846a9b4495e26abe489a5e1dc4f90b941ea929f48345d522aa8993dca484ed4bd16574c89fa12699ab170ed9792f6ac0cf9084a332f6ab94485161dc8b9cd2a2e48cb55ca3a8fd4af3)))))
(br 92
(br 114
(br 73
(k 7 11 0x51ca0aa63bc8c3e9da3ad4b4ec8b865458ef2337d7c85a4634c91c15fa246909f54a48c85a269da476754cfe42c475173b27a7ec8ca59d61f4a569c5cdf4f11d9d89d4144e9e6830f2269083ed05250de2f9315150f17698ed8c8a5a1c92a8c7990d85c85f73f)
(br 67
(k 7 11 0x9ba2f0b0ff23123a7845c8c3e94a50bce5e1da54c7b7ec8e3f4b085c4c8fbcc9f2725e0a54ecbd161bc85cbe2ed3262918ed3f8456827d943470ed509fe5e27afd4351d3b414a2ecf62f193ec8ea464f47d529da2ed063f0303db4ca37d850c0cd328e2e3b5190ed8ca8c8690d4642cc85f650b4e163ede73f)
(k 7 9 0xfd919bc90bcc9f8794fde62771f4fe2e43c2e9e498a7afd919ec232d51db2f282979be8e3548aa332f1a66f0f22e8c27b8f9191ec6f858fb3b48f88b37c8c44d2334cde40cb6a7ad38fc5c3b64e3ed1769c2caea5)))
(br 129
(k 7 11 0x47c4ac3c809014763f1710d454f587a032f1153b4d58f88fa46fd3d43d4a591bb67248cf53b63a1eb2380a1c4650f8a8a57a88aa3a7d0c23ec7daa1ea7922a9fa3e87254a576bcc80a3a3ce7e48cf14ce5e4063e454f53548a9ea6a9ec7aa2a2ea346a98a7aa048a947869237ea561ec3)
(br 139
(k 6 12 0x1871f22a2349d8289522c9d4fc41513528a54092ad37e88b2750520a52a8ca8a7e4ea55db39089cfd05226d37ec748a93d102d37ec047589d3b44ea965e3b490b55158f8fb2851330e7ef3)
(k 7 10 0xf5354a507dbd4d3979ec294f589a4c8e87aa561ec30f5899154abcc918c52753f6187f47d061eb2308d27516931ea3d48b549233d53ac38788b30e3a21e8ca9424d1a275f6f50f269a7e5488d1f516d579c843b63a2661dc8b919ec9093382a4c2765e8284f2463acde8b2673f4ab0e1f0d))))
(br 84
(br 78
(k 5 7 0x3a8a1a2b3450b544d8c90ea449763f0510f24d2327bd4435053a9e66489fbf4f50d22ec361e95)
(k 7 12 0x10343cfaf514290a0ad51f64060a93b34444819fb23414c98f90d11f6aa1b0337a1e951ea6a99a1ea6accc7a9ab033786ac8427c14cd40e1e671aa3f4833cd2a6692f7891d1c70125e434deeb8288d1aa7ea1a9587a2c4494210f409e2649f5ea0ea37a85216a844c3ca2a4a1d61a284896abed9a1fa51e1a1bca39d4f36abec47e1a1ec8b1163dccd1f6a9c70f3252b3f))
(k 7 11 0x3d4fa6291a24a7e86f4bdea7d4083e91b0d06f3ea05ca072a1b039193b8b88bc35926f0819bdfa3261ac34a8f30f5798f531503170ed3f4fa4bdea62c0c1f5ea4e50f62be4204fae51e62048a9ea4ddca5738cfa4151507330b951a21c81a2e6f3950f7ea554ac1)))))))))))))
(br 107
(br 125
(br 114
(br 86
(br 79
(k 5 7 0x4598c4aa4c8da2e9ec0c1bd3596834a752ad312f84a1a51d3b0d238cbe3214b478d85734e2ea3)
(br 85
(k 5 6 0x6f127979cc13d139fa5c1ac731de5ea312144d0a42d2f3994344d2f0f)
(br 73
(k 6 8 0x1172ecd329622e666991726690c2d734f28e14723ab9a62564e147190953d91b0d1724ec4e7e7f11742e42242b94344eca52b0f)
(k 7 10 0x48d5e4bc2c1da91c853a25e97869ec42e9a25c8babdf221a972be466f0af858919fcaf3d8d312f2312e6b2467c9234bc4c949232473186a54de8d0a9c5d161be3625e971166f5ca943f87c92a8bc0ca3a785d846919a0a5cf92067b3fc8e7e09ea327e1f26527aec51a9628d139fa5e5e87))))
(br 96
(k 7 12 0x8d12e4651a932061271343495232754b90d4651ac303dcf4399946f8b93f21a1e62f0f49887a1af52324661a850de449177aa547a881c5e7a8c885254998699586a7123378919961a1cc7b20a48d2a6f46abc262379dc4791b37cf52a4851922e85a3c97c6dea43c37d3c22c6d96c6572a512a40c81a8d1e0899ec5d2548446c650211a8112f7aa96362946d3f572244811b451a341bdea952161a9f)
(br 92
(br 140
(k 6 8 0x1424f9d425ea342c3424d424fbb42169755876d2d3e6d262918459f93125d8649876cfc9c8e2974fa740f68b0da40cf24ba7d3a2ec9f22c21e726d9696109722ca340ce5daa5)
(br 68
(k 6 9 0x45c32c4c8ba16292a589cb44ec55d4e273129a7e83f627551966a21e85cbc91a1697c4e5b0112346e92808319164fc045289f3ed265b0526a52a5a2930542e9b21)
(k 7 11 0x45d2f43c8992f87a5c49d1b9792f87d3443dfb3108727e3630d2f25e7b898798bcfc618ab21e4648cfd2470525b214b885d5c438794f86f1e69a969db4134d4a2744f9b449d2985a1e43d0b90a5c45cde3f5210fb414fa94a74f15643926284a93b49d2be4642c85a4c3f61e9faac81a7e87b0d2e65)))
(br 98
(k 7 11 0x40c4091781cfc43c27cbc329033f61a5c469ea42440c4d179ebe41132f48d0e4988d5389350aec8c9238690d4a9462424aa0ca34fabc15f87a167e24f2f43ce609f233e4448779c87c9dd0b3f5188d2548494d908b7cfe328957848d5f5715e535239793f2724292a5e918a3b0c9348e1a4f42e9032f8c85f89cfc49844c8444a558689c3d2eab)
(br 87
(k 7 12 0x55c8ca3246988ca49d2345e7a9510d2365e43448e16ab4aaa448454ce63d50d465a72f0e64c5a71748cf62421ce5e812424fe32ed2424ce33352a6424ee9fc8d56485193b490a2e4ce33354fa74266ab87825277a4a5482c0497bd6162541eda63786f4a89550cf451c043f50651bd62e58440ce49cc14a3156274ab4497632a5)
(k 7 11 0x1fd027b13581a1e8912f40a5c4bc9e4f8952267e27e811133587aac4ea1a7a8a39189fc349187597a8c404ca4bd2325e92cfcfb131297e85d9281be52fd4961a954b84fe4a586527d7c8f927b012c32d44aa48b847cb4ed858919bc8ba3ca346846d141943c9b62e8f49846cbc11b177ca466f11251a4d5208da1e5e5f1231172f8d897cf491c0519409bd4abb))))))
(br 134
(br 86
(br 103
(k 7 11 0x2ec2ed322ed2644c3dc0d2e6d13227f2107b9fa8f1322699cbd2e43d332ed267707f4c8899944ce5e754b840d4e6b46887a671310b2149aa425c9399858d1e069f043898909cd5e2a6739981ed2f1325e999cc998fe39a4e1e27cab8d8671cc9f25291a5e0695)
(br 79
(k 6 9 0x13318303097e0d464ec7c92f2f99a064f11681a9c49d264a6067b27622e5e0e2c15187f18214e7e3ba15621b418526c12aa649e27b27e8b9dd2ad3)
(k 7 12 0x8b09725a93b04f9a389baed278581de4e93af9fc3d853832be5772343891843c8df29728d5605d9952d3c5f2870953d89546962234f1246657ca4cff3f26624e7e25c1fe7e45a4e76162938bc3c2364625616484f6af1094b5f210ebb34d4e3e5561f2875187ca1c6f45848d3248cc1469bc699ed5e1dc8b11669a347b11687051cfeb296aad2f2f)))
(br 122
(br 88
(k 7 12 0xbb43c0fe9328cfa09191abd1a28d0a13f5195f2315e819ecc126687a06cf4e9dc46824e7e5f2be464b5f2a907f28cfa2067b206cf3053a1f2a340d1b42a7c48d5e27424cff3f3d84e9cc7f117419332b32f45ce6af67921242a89958295)
(br 84
(k 5 9 0x4bd230fa0cb611bd1a908c3979ac6191a4b8c34be467ca8c2bcf94c8c325dfa95)
(k 7 12 0x4ac3c81a1e4f894bf52f40a9c42d2f45ccf7684ba7c97b3e6a22e992548ba0646af11a4a90f5583ba643d99e1eccf48cf251a355ec90a313397a5c4bc3d5613e910ba3c9468d57845a073f25e619169712e3f95f2321ef953b142049f1239ea5e909f41a72f415024fa7482a4234e5e48493459214153e8525e8b92740e4690a554e10291a555e1f29313a4ab0c24d2a4ea7d46c1)))
(br 140
(k 7 12 0x13eb909f2fac4589031622bc9f60c9e0a8d04b90aab08524e7e67982b13b91627c4093e24c9f51b04ab117918cf27e6aaf10f19e753b8851d53eb138820b3567905215268b1da5890325e6a9f5ca7427e4e27cab15e22d03539ee7e0fe5da9c48a8caf91843d56771268b1565789330d2f53a04978499ae7e9f4b8a31469313d82891234d651a7d82c5)
(br 158
(br 98
(k 6 9 0x27cbb1460f73f4baac4bcb0cfd02235164f897a2c1872740d024bd176132a9c91891a34f62048d2ae955587b2453eaf)
(k 7 12 0x9aa7d232467b57a744155e33d521b5621231234cb3d5e48c81b3c93589dc1fd86187352c59ea922d3a651525883e532b1829f449d3f46d521cc7b33c973e5562ac97aaecf578f1414699ec1755ecf11a82b0478be5621faa90e64baacb112e91897a2e7320d2367abc49d234bd17538cf57b04ca24c9f2a4399464baac4f8a9558831cd9eaf1820cf8d8c193d460a78ac48295))
(br 59
(br 176
(k 6 11 0x15e4cd3f2669fa1562ed1528290558a34559234d50526a48c9ab3e5e6557840cf6679d4829f49482bcf6559273f15ecf9a995629d04cc7330e5e975584887346cbd5e26497a4546c5)
(k 7 12 0x4d5311e33f58a1457952415628d07b33d0907b33cca51a0b35578699d4a4c14829f4a893faa93f15ecf9a995629d01967ec354837aa4c113539a46cf578c1414f12344be7e9486d3e48d8fe57b3e6a6522e9fb4d62951761274cd2f2f1473f55885d5c234ba14c7328ce260cbc99959978bb4fe474d57b142c5da214592c51a1565899457c05314e887cd451d1c48e4251cfd8b85))
(k 7 13 0x58a344151a1568122c5892d49e0a9f4e9c4548cf27d627d12f11a9f5190f4fc51a7d561229f57b143148b12360a555e1b49f9829486d3e4cf9aa556219e9d0c39a88f7c8ab30d2e13a64cd52967a555213f43a0a0c34ba048b97b144151aaf025f3f40a5d8aab1169d2c46789716297c8c23d62cf4eaa6c265))))))
(br 124
(br 122
(k 7 11 0x13961cdca7c8c13ea340caf9b8d397840c0e470507d2b64a2b65214b052c448d5e69cbe5b0b03e9e5461b4ad578ad5d8a5a8c2944c94af3a5abcbb9692111f310fa2ec5d67eb14695b2981c5c0a52c4fa56c842a5632d9b842ab456cb5570f)
(k 7 11 0x45c3189732c242849f996132904f561554cb099f90951aac3fa5e10e499fe7ef10a148e5a49481cf52a1a691cf501157254844f6470352c14484da0ab91a530943c24e6e55c4d5a2470315e55a6f218284bd426d1f43995678ab64a09f9ec6f91c0c06d55cde4a12b379484baae5f09103a3878a2ebe4ce5e20456bc49a946ab9fc4c579761bc9f81c5e7ac5))
(br 129
(br 130
(k 7 10 0x2e447a94464f51127a92b3d47b042e4b13f8df230b93f94d25c93a6ec147b0c609371394f583478d88cd1e4e13a62972a51419b9199c88914ec524e959eb062e9f13d8b941a3a421631b10a458b130d3b179a8a52c4a72e453a7453cf646cf)
(br 122
(k 7 11 0x12116290b3c90a36c30a3a96369093f6199f290be21cc32c4fe2ec2a5774f378ad1e24eac59f23060a04a3a74574f8b1678cf23d7628cb113a2c4ad3d89d2b59f290b14e8b156cc6c21bc6196246a3c52982488ad27a7e3630c528ad67ca5fb17)
(k 7 10 0x45c7b14690a7c3689f4eb0c538de13a7b14e6f8b8465033f6191946c8ca13290a53066e2067f11233174fcf49a9354f68e5653d888b90ad9ac6c5692a2b456d1e362561f296784e91393a37352629e8379433d4aca58612a52cf53912a2555a18267a5456942a59eca44389ea7cb927ac39f8571ec9f528b92b49567cd62efd)))
(br 139
(br 126
(k 7 14 0x146b910e4b51abb12aaf04fa747b13e6d5684392689a2cd328d721ed5f3f10f0df4b46d165180f74b44e7e87a2ca312a51b4d7243d761e450c1442de6950aea357a949485da964a4f4f514b254085cc145ca4a4955a24e937aa8d3e0ef2908b94a4f3d0a7878c329ca54795e34d3e37c952ac117227cc38d8498f561a561e226a95d839a555ecf)
(br 118
(k 7 12 0xa327e8b1464847b295a69f0a5518529194ea7da6b111346d16254448f29f51ae44fcf61ccb9679234fc274e6cf051a26429c939494f393a95022e49d13a509255c9b44e9ec52d3a8d89d908d3242ad93a24419e660d4669a9441b3d3e48cd313d4c63690a2469a3624a659c92993a944191b39b3d2aaf045a84da11b34cde2855e815281eb535291b50a2d9ebb)
(br 122
(k 7 12 0x2767ea30cf1ec1bd324094af3a5abca1aec5695252d4657479d2c358a558aa55e2a5772d11e23c47a4c2b512529829f5197613a469ec51a7c2054ef357c9c4b5621064986d2351f43152c39b83d99f4315258a4c54b0d3b0f16229446962a95d9235786491a63518569526315e8318218d4aa34f832582a32a5871b)
(k 7 10 0xc92ec4fb4c27da72d2870f0b9529824fc645c91b569194e86d17319236ad928a313eaf2ec40c9c235771b9e89330430976a505ccfe725dc442e67e578c1295469f96b1425a9f529823044a906cf5792d5d82e65ac16984f5828f2bc9791e08334d4a7b57a0413ac15184eb05a69f938bb48c62a4a274c515e959eb0418ca34795e14c632bc31a8cd34fa941cd2a295162e53e12a7357b3e3705))))
(br 144
(br 118
(k 7 10 0x679e64bd76a504394b1997ab40893cd5ef54e87d464f55884091149d12af5282969a678f12ae7f1956a7c518893d451b25862165252582a955e14a653c43b9eb055885291b6799467a16c9024cff3f89bc55a95)
(br 122
(k 6 9 0xcf13a5696f52cbc46d4a10a79a949fcd53a4bd3b33d3f56a7c528fa314a59688da7c4fb0457a5ecf19f234ec145596330d43678a91e28b9d839aacd309754b0e5f0f)
(br 98
(k 7 12 0x82d754d15ea69354ea245353f1bd0f55848e0a92aad5e770de156c39f95f3d1114667e878a51ee5e8b27a294ee2955a4448dc15121e285ccd1b0a5518aa9e2891b55e4bcbc82a3327a690b4bd11103190da4ec15821e33509d6489755c244b6769ac667e9f)
(k 6 10 0x9333c33ce68d8875c8a35593107f3dcfde295049bc5e614ab93c65e8b1195c90928d5625e9fc45e29f0b9978b94f93525e8b25e4bd3b9392f45c653a15ea519e9199491a928925e929dd2b05))))
(br 84
(k 7 10 0x6793e27d7244c9327de33f0c333e36878932acc304ec3c55c6e8261b3e2630c618ab30d464ac44679871b2761fde625ca3558671fca9a5d9e1f44b994774f587139fbf461a164bc275629789561cd61ef5)
(k 7 11 0x254c52b4255fa2758a27499946ab56c9c2e54a2666d13336a5c36bc58a4cc99cf52f56c449685ccb4f1a58c328cd31a6f19f8cf14634cab3c65e274f19ecfe671912f07f50cc6618ad69cfcda1a7471a72f0ab5187f619a73f448a39193d65f39215275287890a6330d9f1b))))))))
(br 121
(br 122
(br 129
(k 6 10 0x9d1628d09d294f229461a74ad9088d58c6413f3713e9d31c4dd3ea76084fa74875b84fc855ad3040cfd0e4a52ac9)
(k 7 11 0x31c57c8c578c714aaf97aac5598e12d5291b2f54982d32971704ab4e5608123e7e8b2be2efd0af5593d93827566971f2af15624aa58cb1e5e13b1915ec98bc0497a4e1f28c8f9558b364cbc55ac55e22ab115297099a5b2f37857ac5daab63893a4a4951511e1bc6313d3f67959f29504b6921f6baa524aa96384965aa57ccbda70b))
(br 98
(br 129
(k 6 9 0xa703f98ea79184f89d539168d0815386d5b9e63227cad246a709b2756e3e523539e5e33d24629d9229de295)
(k 7 12 0x649e31119255c24464f14595e9f18298a2a15ac99f88a902792555f170af509152555609ec7d1aaf44de2f915e29caf888af1154f89f45c9ca2d4a5794e8d8c8f923a44e5a8cc0457c242e92a43c554215e53c45e20879fa4e10b1513b1997c0448c9fcad254ac4449492cb65f0b0de4b4e69fc4c4190e27f130ba4dcdb3d448794c93d4a84be47274ec2556c7))
(br 118
(br 99
(k 6 10 0x15695216445155289b8af2c5a70b4452b3115612b85a55a60654ab4d632512e12b4ac45e2b92165c885455095893325e90c2d4b19)
(br 89
(k 6 13 0x888ad4544855a6510e9589bc40f15688fbc52b114241954208724de325455721d4654e8f11925ca253d4a89d2828eaac92bc55b139fa5c294ad90888bc52aaf)
(k 7 11 0x2ac8f1e27f1e28b11584b4c848f11728b12a4251558b4e569f1194e8d34654a42d1924af11e28b5682b5254b95eab0ab85b4c1a64bc2d5656b24f14ac84464c94592332452c655e2749f27e9093e1cc9d4aab44fac44e9194089d4aabda717)))
(br 126
(br 137
(k 7 10 0x2a42a53a294a947b2456824e4aad2556624cc312532add52f10a9478b3061cfd5259bc4ff27061c9d667c8495e2ad056b264a1fd86a9156649258e878a1c932ae8261ace7e9711a788a7508a13c51e2845c952f12ae7ec7)
(br 74
(k 7 9 0x22eb90fe4f88bc0cdeb322a25692c9e1649453c4492c266e8faac5992526b1f1479f9161bd5f2b8a84fe7b2b88bc40a5639f325859034944f55e2acaf5ccae2a4ad038f93d27aa713ead2e48a8c752abe2ed3)
(k 7 9 0x125206284b995c5469a021a6a592c5c8a85cb4e16172d38b92d206c917256bc63e4742e5a680c5e96871038fa2e1145c9b4f98a814f3578c7c324d39ac5d3a47c69c5c1e31f81a1d5a34d034542bd667c853b4e071f18e9b857a35922347b0893ca7cf969c5d4b3d)))
(br 86
(k 7 12 0xf9212166b193a84ab21289a5c44d2188bc44bc9f84b4c5c8a7a3e872c6324845b93eb169848cfe4f4df4f4fc369f258c7de3031a622caf2ac939139f92d90a5c12b3d0452a52f139f8af0874b93e25cafa2cf73f90bc425c3c67e8b1e29f90b4e2249d234fc3252a4d53e9715e4fd2e4fd56b3848af043a7b099ba5c1273f84aac24c4996e8b9fbc5f325)
(k 7 11 0x24a8c8971928cabc57b4d1e34c7c86f0df254aabd5623481a5c11a8b81c6445e1622e06d35c8c14bc99cfc46abc2ad1212243912ab80885c4c872c5432d1164d65a224a157857d751a21d2522cdb191729e92d1128d12a6d9892d10b509b44f5f27d928a3a066d8cb4d8ea5))))))
(br 129
(br 122
(br 139
(k 7 11 0xa311b5d9bc4eb3c5894a19e8b4e89194aa32c51b190a94a91d275622c51a29cb13cc3c5388b4c89e9f48d5883ccdc9ec6d4a4d51d14a46d2b3d608a513e67acc1eccf9aa4652ac452a34a09239e9e53b050ad2949fa9c42a7d0e2ccad4a89f29ca58285f11a305029f25240b3d46c9)
(br 97
(k 7 13 0x3044aaa41e69e9f99e9d0a3548cf58a346293a2c51b1924648e362c4b71626f1827ca3c5ba7e6f051235384767e6789ccfccf91a0491a7eb720abf9474fc4b8f6584ff239e8919e59eb34e8cf07f4eacd6246d2106fa7a7f1d07fa78b19fc8d52f11024d5234a96e1234ba55524dca911a9558c3c13f8ea648d43895a6e998290d43c94a3686acc8da5286aa52a53c475022349512b2386cfd46c9)
(br 103
(k 7 11 0x3041d49929e1aad1628d08d4a54a2dca74e89756963190869f4a758853c35822732748c8b097938b391a9d3b05119408952dcad9485388b59a54ad86b244352a5b83ea7c9a9ec20e3a91a6453932b74e91913b210264ff473e89f4293b1d10d29ca33e93a29d2b2358bc412ac15395a29d6212ab1788b720a4aa9d3b0f)
(br 91
(k 6 9 0x1234ebc45295a29d414eb4c9b899af853a745d94e23aa74eb4c53b267e8721e1ecb378ac42156246cd357c93dad234c91b528b314f2311b4fa1e9390f91b4d3b05)
(br 133
(k 6 9 0xa7aecb31664c52952b4c31c8f98952129399bd5a06fa0b4cc959a5418f0f5d85293a7d0de46e9e27e4e9959c145d8fe0ea6f8c87ca469926ea09be0a31c8f11e639be1eb1)
(br 145
(k 7 10 0x5d92f4f1664b9762c4fe991e24e85f9f85787a9c569622c44eab69e2c43c5762b4be2b4b13f9f446c9ebc63a2927d1635986a02991664a8c140a9e7e871762c4ce14a793052e0a978aec7f21a9ba5d324f48108d5dc6c5488ec855a2cd62f1a78a714e99ac45495a58bc61e6f)
(k 6 9 0x1029abc4102796091b52c14ac89bb060ac9049cc6a760b4c2cc8eb0459bc67a09d6095ad30ad59bc6423c56222c4cacc4ca82b106098d4d9586393a9e0b47)))))))
(br 114
(br 130
(br 92
(k 5 7 0x9ec7d6f41052d063e23ea55ba2c8f96e273195293f170b32768213a5d9e9274d52347d2ec3)
(k 7 11 0x6785d48d86b307ca0576a530413e61a756627ccf1bc8d8f940c7d829507d294998593e0f69d67884c7c479418fc2c3d8de47c5c958819eb3d765043e93b611021b4fe29a919ed3b3d09d4754e23a8519e9d8487d236850f69da0cad6ea110a4694a2468d0da46b3c27cdab323a36add42116cf0e248c53b3d42b707959b0d3b1913e678539e56e565232dd864dc4acf5830d))
(br 105
(k 6 10 0x80a645990d569bc1173d528a53786f53c5c59c2c98a3248d6648c8b45d728714a4a93a56a7c2e49d98a1a22e9d8c8a10fa5ca948ba7480a667a4dd5f22e4c90d4751953cfd0eb7)
(br 135
(k 6 10 0x4652333c94972c3252276622763286adc5495a5ca1a8b9298584bab59e4a51145c4352ea90811752eb961a544a54e1354baa45ae529aa9d8713)
(br 140
(k 7 12 0x27c2853a56b3c46b0c294679651b1714a4e8ad4682e50b1d274b7a2ead508b9295014b86095b1708d8ba7c46b0c4e87356b3d460a519e9d8bd7491c34f34b1826293a19e8b1831752856a7c56b3cc34b85ba746d0878ba3b392b5433d08f52860a3d1a2e453a34167474ba7586294ad14a4e95a9723a8ba859f13)
(k 6 9 0x8493d455f2b71fa8a8b77cc5c8ac2c5689ec05024053a4750123a80b0d722b456a7a9912a51b0e1a0ad8fc24f926251c742750e5191b9ec054215a8715a86a5430cfe4050d67a8d1b23)))))
(br 126
(br 97
(k 7 11 0xa12e44d5720b93296150cd53b132d68b84ba75521428f22213f55626659aa5d729521a4e842cc53d23b1350898a15112629e8ca958a342cd572f111a51a262760228c9aa761ac913a4d53d21f2b08da143692e59a766a1669d9ec7d424d53d0959ec7c306be87cad7305)
(br 139
(k 7 10 0x7c93f3d15ac90b92b52a11653a349f9eb4c2544593eb99a8a113ea98c77ca9427cf95995160a5467a767b0509d0cf60a544f5f2a111e67ae60a08733d3aad6489e9163dc7c4387b4e9733f69c4c1134f56e59a75a62cd9301)
(br 103
(k 6 8 0x5052e53c4c569722b54e9526a5b8955483290b3525572f1053a761a434a0c4d5ac90598c12d69d53c7e7a2929aa2d7305)
(k 7 11 0x1e2b923e9eab47915a64a8c29cad6987cab5e29514e4a895a2d730518220ab92b4fa46ca58f19e8b982c7d175305685c9f46f52c3c3eb4d2a0b33ea84b982c2c5c8b998a1a06f47da6a59e8648a527aa769cfca09f33709d2b5e22b5931f4384cd411226f56bc44e856d054ad313a22d5ac913554df28e847aa682a18987922c9d13749cfa49c4ecf54ea12e60ab7))))
(br 120
(br 98
(k 6 9 0x27a0f24ac7cf6a726a8895a1ecf953a7c87a2613a693e49f9989f9ed233e54eb713e5083da473d4d491c153a1169d28c82a229f5c81f291ce5119ea047ca7d4ec3)
(br 130
(k 7 11 0x19e4f4a487db0c3646b11114fae42ccfa1669927a86a9e464f50d10ab1116b967a542cd3253886accb94f88fa2444cfe9ba4e2663eb313d53c8d6e13eb92cc958b92de3e8b2461c5614f63e86a9d9e26a91ae53d44c1c44fcf64e9bc35869d)
(k 7 10 0x14511f648851f4a9a3a7c0f943d54ca44cea23e872c44ccdf1342adc2c4c96789ea66655b899a7e98a158614e61cfe460b7162cf32a6458ccc1636132b0e6a0fb474443d89913f3da2c858eadc19c37aa68b23568a7167112665395122cb988b3c2cca94c8cf1630f53c8d2b0d)))
(k 7 10 0x7d2342052931e4669cf4ad08d8a8b730d179e89e99425e7a81146c79191742c4092ac314d3cade1ec523e9b87d2733d0ce45a354230c8fa574922e91845cc39bb063f3d4a91f14f16f0f95a3c13e9cc5e7ac713e27a46c5c9f53879618995bcdd8b05)))))
(br 135
(br 124
(br 134
(br 86
(k 6 8 0xab12a23676930956786f5596e2c5273312e25d322ed1a1768d588ab3c424caa8d4ac8c4c92e4989922d6e14e4d612851dd5624c4249e24e7e9767849ccc9fa9c49a2d1b13)
(br 98
(k 6 9 0x30c934b8f2117051e56e214972467955a6415e544f32324d4e1233ca9c9955a348b87923449a6d4e4253324d5695)
(k 7 12 0x1e5054295248cc3127331267910a48d2d4cd063c9f562f50f55489b2932324c498af4b5159186f2932324e66f558a3467899a5d8634d265786f33d1713323116c354869d2559037b4d4e99d5424c9aaab2334cf553a13570d348c8d33d4e106cf152ab24e66214c1619052362f612568293346d356295)))
(br 122
(k 7 13 0x1a72f2564b4a92bcad06f99ac6162869989e31ab439ac59e0a797b4d6e11a8f15e830e6938b84aa9ca910a5492ab161cdc255235691d122ad1627729b2b9984accc4a8c72312212aad42cad4e242e54b43c921728ad969cc9192b99abc48552d34c8c525586ab1564ed8213369a3521549210f24b6660fb4129d3369cbd4a25a9128699a344750a29d174694342c8ea5b3b3ea4d62c7)
(br 98
(k 7 10 0xc30f15b909558ab619b449894c4d6e2263ba1556ad060a94fa30c61aac4bd42b7a688b956954bc539571346c5445d2a24c3eb0d4e2856e12a97a268d55844d1b29053c4d0aab56b944ad6e61861d34da0fe3992e99294b73e91f2822ac93a6cad2346c14a1a42828a7142b71caab25255ab6271d)
(br 86
(k 7 9 0x12325214e855592f78cc422e522155607722d6f5578c4c949e225733256a74255612ecf0855bbc4958eea089553a12ab89bf45b88d33cb73989191349aa437926730cf24e269794890a145394348d2f3112b4a4e604f9aa9c285499ac250a29d094bc4d56e5)
(k 7 12 0x14d58c144a582fd0964689692a4b33c5d98e4592b48d5e8d82821245cad869516e6188d95c14558498ff375b8f158587137e83f6c289aac22a39cad2a133959e56f3716189b1dcaa1030cb723626a122618f1350a945599e2a4ab61a55fa0fd63a24186fd4aaa4558214f2ab63a85cb3118e1562472d63a960a25aab04c9b55652b1dcb01)))))
(br 122
(br 88
(k 7 12 0x1498bc8c26d9e5591748d273311a33d561eccf7888f2b48d2762e2b461a764222e6189d919ec5460ac1039dad359987f22eaf91b3e1a9521a4693a1bcab11ac312d4fd1a4ea4c3e9150ce57c351b2ad1a30d3b232f83ea3c20e5b1b2754aa915e53846c60cccde838b88d0de8f85899a9d56095234de214792354e25aa54543cb04fb3b0793e860cccdf0b04a8fa4eb0506434f2454a546c5d26c7)
(br 74
(br 97
(k 5 6 0x13712e25d830d27433c91a5d3aab0fe448e52752ea9)
(k 7 11 0x85c6c8b92b45e168f1a61e526c70671bd9e43541499a691a9c25ca58591722a69c2d26a911a43441a9452a468d8b8fd45c958838b98ea520a998592b107173c50d2759eaf22e45d9e234c98d93a23497a468bb261a1272378ab434e5e4accf396162b6463f4959ca69ab6821ca4be1b6704e4db5985cac52b1e6624c295159786f295159db4c31e7631d2ba0a5f3321a95c8d4e152d32bd32ab))
(br 130
(k 6 8 0x50d3acf2465794e46c46a054a2bca722d3b17246609233053226452646a71dc8b4ec344e88eced8211b3b42c29e7685b4d4ac7)
(br 144
(k 7 12 0xab33c15245b4d6e475394999e2ac78a2c5594352b1e833b0a5116b72b6ab116cfa1856d3aab0ad5493ab707b63a95a72f0a9296362949d093529e68717156608cf16e55b953a2744ba2a7d54b0c8d89930de22ba9930e1b23)
(br 151
(br 60
(k 5 8 0x1564cd1720469d754ac704eb0d4e29c91b1498a7556e52462668d2755e48d33265570d)
(k 7 10 0x14e275562755e4ccee2dcc345c342ae66156970993babe461170d4fda611aa722d86a904494aab99892932ab918ab618af2acb769b945489d558ab08f85a66d352b1c57861a35162bc999a6a70af2ae667708d5795a5b9868b868a72bc2755e2949d5bb4c2b4e6919869709137933539414b53209e9727586ab728ab266494aec64448fb4169a958e5d))
(k 5 6 0xab394c70ab72c8c505255388d2755e49463d054b17))))))
(br 126
(br 74
(br 97
(k 6 9 0x2a492ae49f9358993f216e545e4a4ecab252a9869944ee1a5584ea5d529b0535429d2ac4593a3fae4f62e4ab369832b)
(k 7 10 0x63a1a89a2c4351663a342a58f411352764d4df33426ee39437a4a89b1c3d86152cae82ab0c6698f65250d468a123456d052717105898ab24d1799929252e508b9dc3517469434cca1c943293ac106f72a6a8bab682cf02666f55b3e4a14349c958e2824ccdeab0935589cc954152c16560c149c962f0b))
(br 130
(k 5 7 0x161458a5a4ae442d4b250932ad422568b92585a4d72c71564ad6e45c4eb0d72e5)
(k 7 11 0x55b1c528c35c849987319db942dcb94e8c35092552c5c3b9ca548b28a5a0aa56e2744e8ad729ec56d059e1428d91612e679953aa904fcca975cb958613f44adcc3049cfd728d93acf31c67b963a14e45a7446ab486a564d63615ac99f867a9c9fa56c34e85b9869d14ac945aa4aea82142a755b1c1ec98a351d538a91524ba744e92eb961b967713)))
(br 120
(br 134
(k 7 12 0x135056a7f1d8991d99adc2b51a24d322c256c4cb199cec538f615a53a4b3f08b569565bcc44fd4f158989d2de672f0934e93b4a8b10b19aa5e9599b3c568c72bd2a1529d0c746b14ad1314d6564bd3656a554e26aa4cbcb1126959982bd1313649ac4eead1729787b24ccf1363bd2417724cde6d9ad45629592c8c22d8a4652b13532a56a916e5ca2d3ac3)
(k 6 9 0x4988b908b71213d96f2f1532392ab45693a5053b4998624c92aad2a1722354e9312fa691aab63b142769330d8a454cf48c4be2a9192309d5ca4d9f2b4a84ae769308d628539269592c8d8f05))
(k 7 13 0x48c13b4149ae491aac4e972c304c92244cb50d2755629c538a722d52c34685c8b961a5c234912265a2269aab2e861ae427586a709731d6196a1a2e4c52269a5353aab08b96a1a14a77a693ab73ccbc5c9234ec27612456672f558ab2e44d6c244aa498a5e91a6a9d61c4c6394109930e47354e89d2bca0b1d4a0c34ecd461cb44e8934b8830ee9352d057305)))))
(br 133
(br 118
(br 99
(br 88
(k 7 10 0x126a51271515e1bd272314a39837a9515498990774692aaf0ca37a4e460da932648da556705059c34ca27c42c64e24c5152cdea21293a2b554aaac988932569f0ee1fc9f95a564a10b3315e4fc9caac561a29632d3)
(k 7 11 0x4492b2312a44b4c1b5a638921448952428957871224958faac5592eb320a1a7211219188969a56622cc9734c2bd1f558b38292b69a564a1154952a2ce5ed31398d89334e4f057a925414558cb218ca942be4625496a332f4b89f13991a74b3141464f2a52c28ca5e0ab9))
(br 89
(br 105
(k 7 10 0x912c48a892cbd133a8439571372a844b8ab89855a5e4221a9158ab4464f54388920a90a055e21d22a51259c95e0879c994813f90d2ad2e4dd314ac8dcbc752567a8fd56c94a139a54979212acb1398952ad2e204692424a90c4ac7ca4895988658cac6729d)
(k 7 10 0x4849f53c8489d96a4286cbc28486b265e3264282abc2ae3e47cab4e850cbce61624a93b0512ac913743a84fe2549289986c1464c855f1b16215ea510d329ea9982886a1c40ae52e2122e65a72c4c4be1296a37051063fac542bb))
(br 114
(k 7 10 0x22aa4a330507f9b91f1350aecb0a3244921529195084ba2b254aabc9295646e3247d2f2248990d485254aa5c8ca95a60de49b4c43aec55a1a4a90d3ba5c3babe46ad04de2a9f11f4f89f50c9cfe22a91c155e0f2a110ea55d89792f89aec8990544cb28fc9d2eb9)
(br 134
(k 7 10 0x1270ad93b4c25f1b486322bd922744fab45895e56a55a7311273f8ab6983ca6d762555f2322634d199784aa0a429dc57bd413ed34aab64e23e57a744a9928c89569ab642970ab4657248d191374fb4d6315)
(k 7 9 0x15a58b4c17305324ab9384fac484a4a9ca2aab69a54588af528c934d5a1a6b12b469a0aaf19282a620f2972bc1852e3cb4e4aab4ac848d92d08352c64c922b05579195d812b314ea7c4fab4bb0899893a409314aabda717)))))
(br 122
(br 130
(k 6 9 0x1f259a65171f259aec295f24f89959b4c2a669a964a24ca52ce2ec71a697a9e2958e86857b04a5176b38bc6c69857ce52a59a1a2cc2cc3eb4d4b256389317657a0ca2a826494141ace2f27)
(br 88
(k 5 7 0x17657c341bd7657be433e664f96645d3363c644363648c6f5784a9bd8eab)
(br 151
(br 105
(k 6 10 0x96be423cfac70a0b94de4caac4958ea91ca4b8e54353ead09531e4a2948d25486ab4de394f94cabc568a52b4c20c746d1243a94648ada0a54de06d276932d4c852b1d1b434fab3)
(k 7 11 0xc912d618813264eab10d1326391872a942965a91a65560cf99c34b364abc096ccd4a6f55b1c2b646157339692314991a322a4559dc9f96cccc386893c8cc37284e92d2765215b2d7c87913a56d561b3309955c9d6615255ccc96acd8e97))
(k 7 10 0x2ec5993363a5c1ca858d98eab02ee9eb331d4a3e414a7d92b1d82d30cf99932618c749e821fc59a4e4359e9722a2ce668dabe464348aa1a92c9c86c6d924543286d3f4f231cc325266184e592cdc94a72495fa396362ae2b4f15a49d152a4ab4783090c6493c4364e634f846cc272c9492a527ea362ae2b4f37d9da695))))
(br 124
(br 105
(k 5 8 0xc32524a80c140da3ea864a80b944a844cc423cc231cfb2552942fd1150655886f54ccd2b0d)
(k 7 11 0x89bf44ac342350d55b1448c55cb64a4b61aad1254bcb124a58cce6e21a90ab42ad1256a965a23455cb4ad22a99c364621292a0c8695723256732564050d4c8c52564b6382abc7294a25f0d568c508d728a192ab44ca670d918425024252d55d1ea13150d82aec2864a44dfa40497a26a172857a849291546a1aab628b125a24a25d332d80a947e91f728fd4b4ca25b1f4da8484b160ac7))
(br 126
(br 130
(k 7 9 0x1a62955f2b1ca31c72aec59abe5615e639771f0a52cd772ba4a84166d39592b6186397657852cada739236295a7498bae415e69c5c20576b30a64e5495c89344cd30deb33eb1d4a15f171a61fcaf34e56b30d3528af6092b59b1d2b25)
(k 7 12 0x434e531c869ca63aac4954a10a52c95171cb4f5cb4c92a5631d1b0df331ca8d98e4ccdf254242ccdea19b85594a8f06152a7c2b4a5928b32ae566f21a1dc5998252994294caad92832c9509273178fd65a695099a7499ab61a21c8d2958e30dca31ce518ea507f3e82956672aec426dec737cdd42282cf04b59f33869ca97212c75582b61a976484eae4ad12e4ad1ea521a7298eab1578facda713))
(k 6 9 0x266d327267a9f2314a14aab18697968929872d8c91b25ac72670d91cbc4e5a68c8558b363a644bb0e5b130a5a094193852a342cd322cd868ba76720faa530c57863c8d762bcc752a665b05)))))
(br 124
(br 105
(k 6 9 0x10ec114e2672f378feb104bde2b12ad2b050ab22e3eadd42fd063cbd0e235764cca75582251a6f2ad52e507d72a2a18e7d928508fae51561f41be5e89638ab2dd1f159e829d573f1475ba3dfaa5)
(br 120
(k 7 9 0x2acb11424ac1447d162acc32de7e24cab2dcc350bf446853cae1a1264e51aa714663aac30cda928baa19eb144bd415d91f4be6625e3b9bc679286f06f5bc7c99cbd160932deab1d18a2de670d0a3a2d265bbf421e465588b1fd260f6651fca9abe8b5bc967ead)
(br 130
(k 6 9 0x9333cc318aab0c32ad2ab31174784690255cad9e2132f11e9330cababa8c50a127e8a13151e86aec47887212ab8f81b5433d27b1513d62c265ec7)
(k 7 10 0x5d8a763c546295a0ad72c7e5213f9eb9453b1502166c1314ad11f10e49cfd5b098684f54a53b158e970bb72a2a315159489fc54c51129eb958e13d84b144ad3d62c544fd265bbf49e9661cd5a2cd8ee59ba842ce6e15acf47e9611213292c8e7ac513584a822650929e46ad9f856b3d2f12a52849cad3d6284999f0956cfd463944f67e2672f729faa508aa351d44844c7c43902469132f9eb158eab))))
(br 126
(br 103
(k 7 12 0x4e97261aa45295256b9492a82618c39f8ad4b61a04254193cd53a4a9cd66122ad11225c9aaa6732355b3772aac5c9465d84f64e9d598a5255cb05021d5aa359845e4e9fa370112e4ea36ad548930f69722e1de6a9d2361ac9)
(br 159
(br 85
(k 6 11 0x186f15044e95a29cc34a861a829508aad5992530d521872d72a5c5692a494c3548c372a8c8f90a39495928b3395da2cce553b4c8482fd1d4ec7)
(br 97
(k 6 9 0x9eb32a427566065214be8b0ca444b67f54bc428c22cca9d868a950b242a53a2a42a4719aa761a0fae55c99222a5864a4eacc3aaa5e297)
(k 7 13 0x4598e4b8a922d9231ca90ed4ea5c568494ed3295a7f0ca9759bc44b90d45b26769313a5ca6e21c936390d20449a2d9228c40a9c7b095539665ca1da71702b56629d527f0b94353a13d5a8b7882253a56a2d922e49c8811dd0a9d13b0d15a528a74e4f14eacda6b7)))
(br 143
(k 7 12 0x15671117529f47298e8ba84869ca54c4cd164bb0e6a11abb31c294f6d38b99409569aa6b311ac7558a9acd6e142bb31c166a5274f6d38b8549428b13543566a9a5d873d10524e69cd478aa56e23a12eed9aaccc75581ed42bb31c25ab93db4e2e890649a6b35b8769224752eb355816f4b3db4e2ead)
(k 7 12 0x2943944754149ace6e1ca89284b9829e2bb156598b952b4c869ca59a5c1e34749859952f16181e2ad4996e61cc461b045b84ec1586b3af9fc5047694eab0c960b0ebe504ed2acb79b8609465d98e9319286adc7692e69aac78a2a6092ec3a38c71274a91a64b062e8f))))
(br 120
(br 134
(br 86
(k 6 10 0x13b09734c6f98895495675f0b727695276a4c95671f2a615f32ade3a25c45adcaba38b712eab9dcfc27e9576825ec2a4887a8cfc4b897b0c7e4b2324614f27988bb22c45827bb4f655a5e7f2f)
(br 151
(k 6 9 0x3bd2445cf493c8c5d88718ab72acda22cbb3d8539ec5494ec318aab4bcfc2153a2aca74a98b3118a29ca92c492aad2b15)
(k 7 11 0x125444ed1673b1669391b2768ec327604ebb4ef310b176c568e8f24e055bb4c3a39de620d3958ee7f918b0a742c4fe9559d7c99a7611a166994ec15153142cd1555a46959ec7c4c8c342a3619523b0892aac55cec1636192c8d2a22292986ab09523622a76284887b4aaccb70f6ab1665b8ab8d8b72cec29d13ab924a42925275662467f4aac5db3f)))
(k 5 8 0x11514b49ebe8f8b926eafd251f4e8499fc8dc7d2ab308fc8d1527a8facd2a284a72ad8ac7))
(br 118
(br 130
(k 7 10 0x4544964e8db3c5d833d42bb84a4f172462759e276370d0919372148ba5e9bd859ea15d897294b0c5572e50bb9b93d8f8bb25e5e23e9734c33cca2927d5caee5a2ecab2322eec2b98a822c9d61aa71f14a5092a4eb3c69cbe36b3)
(k 7 11 0x5dc3459c64d3232729238692aab16634d2ab11661d4992761a2562667ab34ab248a867aee2e1948c955b09d49ea556633d2326e8ccbc91a5e11e3dcbd9ebb72a84648c934c974591f12e55cfccf4bc650ab46e7e4dcc92ded310e9797cd56634cab0735992f4bb252a4bc4e92f86c8c4de5e10f376783da7646a134c1ee7e1cc7b67aadcaad))
(k 7 13 0x12f45ccf25c54a1a4e909639722248bcf5422ed1b2314a1ed2f4e92d22e6d1269d5089d46c52aed1b1924667831e73175293a27497a65665cc142e50e3d91ad328eaf84cc9d9e0d23d91b234b48c98e69a9c46ccd099f850b1c96a644ec245198e31e5b3397aac0feb34e8a94690d2cca9097ace4e9d0ba1f49d9cae52e4cc33e5f1b49d56c3))))))))))
(br 135
(br 99
(br 121
(br 122
(br 88
(k 7 9 0x22c819f44c51952d74294fa4ec8490a5af90c14c50a4aaac2551d3f4c2304f9455160f245982611251532da7a764b49cfa831153e54e14ef9282a6ac3152e91912b3122f212431514d8ea5af94988aa5b3325b170791848598a9d4a8d)
(br 74
(k 6 8 0x34caf152930f21bc83578971e46f5ca7c9892532a32465a61f450e4a98bf4f2a52624c4de13b3153aac379161fb3148552484a6cc45369e99ce54a8d)
(br 137
(k 5 8 0xb72a41f3354bd164be4aa50a592aac0fac131526274c55592f529194b51d1531525e8ebe51aa7)
(k 7 10 0xa74994b3129a4695d528a74ec64156fd3554b2515e172794f8539e43154e5d468629bc2748d62a9d565544ec644b9572d23296a2e8d1439691711f5d8c9194b64a5d2620ee53d7632574a79683b94e3ed764a7952cbc3e88d5c8851f48ba355229c6b224ae93b5d9e4698f2494c1969f4a49315262e8d5281ad314ba2c45d4a25d6e7d26e1aeaa1aeb61e493aac8d98a9d3b21))))
(br 140
(k 7 12 0x99a6a908459b435a2658a841b5a64595e95aea9410b31455565b9722ac2da9557a358218289a432d060a56da8d5285796e4594f310d35ca94294b78b94e974eb94448712254e2555e0dee5227352bd422344d65e89a24a129a955289d24c50a9562d526a296ba5052529e9a57492d34f20ee37aac810449cd573522e5349d9a88b2ac8d1e6baa5978ab2951d28253a34539ca9d08d8a88f22a8d52d7626c5)
(br 146
(br 102
(k 7 14 0x4bc508fb3f07952a2a0f2953dc9c4ac44508a51ed2a1527d02ba2b274455657a548aa84a74f15229eab14aaf4a9492c73f49d42650835898a14aaf4ab8c5487b579091e4a92c6b70f6af93a24224a55b95258852a2452a555e554309413c9ac52b155677)
(k 7 11 0x284b92c427f2d548b929ea1ae8699f64244c50ac5faa50f247626126a10fa368f29f5cb945295d58889cfc8ac9ce550849d532f15255c4d12d514e55844a84529e4ab97844a84a529c42912ab89b1450885c54791aaf10f250d34da13eb909f29d3c4b8f2789dce33e8a92ac4d5729f13e56616a5141246f13b88371ac5fa95))
(br 137
(br 98
(k 6 8 0x2e4349f2b7212a50fa4c8a5286129308d2e5424e91552a2c38a12214de25a6f25b0944aac8aa5a4546088d8a88d7c95c476468a91d7c9be9ea7)
(k 7 12 0x3f47e83baac4ca362a0eefd538973944c8a92c4b7a08729e48d1bd4e770b17e99a52b8cfa0935489d5b957411ca6a94a46a9d13310f97ea3a728fd474e51f22148b8ad547e8a53362a6a8f9455cb6129850646fd3e4469f272c547cc747ea3b49328d511a55bf446c742dc5437b95124745894afd14a4fd1b1571a845762a475ca4743285291b5d8aa2dfab9))
(k 6 9 0x162525274abf40da9f25ca550b344fb141f48d5284281e6ba7d52ac5fa22b2f6289f2943eaa4b1062a34de143154cabd9b31)))))
(br 113
(br 122
(br 139
(k 6 8 0x12e931430e2c55ca7c60a9c8292e494855f921415262151aa9083274723787d2748d0a9214bf3f3d89d24c418bf1e54349c9d82b10a725a8d9783ed748d5894f29e8f3160aa5)
(k 7 10 0x4194ab10be25afc2e68246d2552c145058a549132830552935282c1588a510a8eb054e9314e2b27d0e68b08d25a9d6226c46a3c468f2a75283ca3ca72fc5898a529843785f9b49d3d8792fd16b90962154a8d4fcbc4a8a5305310f29f24d6212fb1a94183631cd1eb105d2c5222c51a4aabcde2a4254f660ac4478d31e6ba4bd05a4a964b0b))
(br 126
(br 133
(k 5 8 0x4aabc2a4b129662809f45894a5252b0916233505528aacdd4750ca1a832b18247d0552d252b25)
(k 7 10 0x414bf0859892552ac492892a24989f68229492a254ecd2828fa5292a542634f458a140452cc6822a49ba9452982b19284d59a4aa24a51414ab054e9310d334a0a5542404a11133368331528a70af41916a10a15550d4595e9558931434669254aa94295164e94f49d2ab13d8b92841b52ab12022c66286d344c50d589c484a752723))
(br 120
(k 7 9 0x9f0f72f07b58c8c4be1a29a7d25e8b5c90b454a4a4a2c4af86c8d2b0515e49822d1a414fab92bd3ec50315259fa7d7622444a4c1e4f72f11a3dc8d4e0f624a6d49cfc4354e50c8d6226a92a250b12537c8d5ecd)
(k 7 10 0xaf24e462264fae52f0514d9791729a4e89d8b9ec4ea7c58e5a15e6fa693b2f0b1a4c8f2be570b82a944150b50865285522fca910aa10a11be5f4d20a9d15f0b08325d524ec453e1e48ba5c8ba5e5353e85a854acd))))
(br 105
(br 122
(br 82
(k 7 12 0xa72261f48f82adc1f6422ae2623692a3c5b9f60b4702ad2b311268f37861112b72e5161213ccc54e15582d6c95304fb3b2624c48aa4f671f6820c28f17293d9e4a4cc7d0fa3051f2582c2c2bece217634ad3b44d1e2ce6f998ab2bc1ed2a4d9b424f6744cb442cc28f928b70d63dae51603a9bc929ee168f20a9f0d6b73e898aad4f2f)
(k 6 9 0x12f3d91245adc55a9c254489f6764349da1a9510538a753e1bca70ee35a7556c111d275265bae45f96e25e7b0fa5fa7cab0de3e60a9399882c74829b48283dcbd6e7d928852347d20a4aa4d4ea9))
(br 126
(k 7 11 0x42c9f24aab13e868ab27c57c2e4b591720c25ca964b0509d06f4954a890538d74152a548494ea15584591ea52756f1313e5c812e8e9f07d3691651ce69350afc44d72116a109f2de9e899f489a56622847d156851264155f506560e6932167b5f8ab414ee95928b748c9316e29c93919dca189391afe1ab1)
(k 6 9 0x1b5565ba849d2e4157234e83da75730509f50afc7288eb95422fc8997e50b56021533b4cc5596e2de2627c935f88314e6554b561af9)))
(br 122
(k 7 11 0x1ec1e5829f0a94b94f4f83563b5129a869e4c1558670fd559e44792a5291ab114a55b06826f097a0aa523a93ac6161e44e60aa929e418f2b14f96e7d0de469273c860c344e91ac55586294a29493a15824e922ab11a93a7e5ea7053a356215258a0c3e9fa9723a98a36a22c44f94e7ea94f22c44d52a58bf5821729f2dc48505939f446a9d3b17)
(k 7 11 0x20a6aa8452905334795b8cd19a99558cd53b14628cd22a6aa844d932c55bc4c6294d6a99b0112a1f5726283da46a71235399c98a3279668c5465aa28eab132b714e315313ccbc2543ca6d3249c9b53c8e1af10792354228495a960242c53e8e9f2dcfa40466a249b0a58084dcc52a50889a8512ab0a52c48d988b186852b36032353a2efd)))))
(br 91
(br 129
(br 102
(k 7 11 0x2acf11e2a730c3e9862443152244bc54e15af110a9b0a7789199ba26ea670ee4da32448a726d8a44c9b3555a1869b23a86a9cca23cad4cc48a9c9955cfc448b0be5154a47ccc58a1aa29cc347cd430e6af18c9412acd580858a6c3ad22a71d699869e48ca02869562248693ea730de29d)
(br 88
(k 7 10 0x8e91f1f5fab90790a53c9f43693a4da85fb3111f8e9350832887d50cc5faad1e28a8a123c9d15a8b6ac641958629b2f48d5a10a6aca453987357e8c32b4d575c341eccf8684bc61cfe1aa19eccf78850e6a23e6295a2d06f5)
(br 130
(k 7 11 0x11d30e92fd1869d141b0b94aca9213a3eb96821614bb9586b9099d351d7cb147e9aa4e81eca545986fd0eb45a757222c9c9f51d2758b1306519e7714e61a6d3a50c91d25ca1426289a9ed1d27d3aa713e8ea6432a6e95b0dd70d11622d721b450c7ca3e3a86a145361a7d5488b34d3223c9bd347d528939f4959214e64f5b0c3a48c39cc8c4354e3eb3d3af5)
(br 137
(br 126
(k 6 11 0x26ead14b3121a6a88fa08b59dc3d9a6328f26aae51628289294f915a5293b6b13acf53850ae4d50a198a758735042cc4f5788274cac34cd72285ab1d)
(k 7 10 0x15af9045ab5f2d51aa6292f4a4b9314d53ec542e432943290a7428a74ceaaf156833aaceb628eb6ac742b453a767e2b485316624c414e8598ab63a09d2b6d73518a2855b1d355d70d0d5909613545c8a7559aaad19e9d4366a15a25d3b3545467a2b0d97819e99a1cd42869778ce46a8d53299278cbe3af5))
(br 144
(k 7 10 0xd51725b58b151862962a22e9d6ac64939366195a628c5116ad2747975c3415b4da15724c87d529271169b5695b286cf14e9b16f33d3248d6b53917adc9cc34e88b19e9d1e2539322b743a0d8c5694a4c8a72653b2730cbaf5)
(k 7 9 0x4d5150c39a95a628569ccc32b225e926513a489494cb25cb0d21a50c5695d4ecc6822653708b4c9230d64856a6461a75e2f51ca8a9291f228472ae587317e8c529ad504c5875d4eb96320f6e512372a6c53bae1a5344c54d72a7462853ca53172c365e79))))))
(br 121
(br 102
(k 6 8 0x892b426d8a3c4c6f90f14498a274f156a7c5683e9dc9fa123bab478956c57cc4c22e23e7e972ad521128123c0ef2144bc53f25)
(br 137
(k 7 11 0xa0c955af113a25c6f56ae428461ae43c4ab448c35091d30d733f7e82e66afd07f9f9424bc755a30d234849b9933f7aaa4294428a59ba85fa195293c4ab1317883ecfd091de6efd56842916ad454949571d629372adeaf9)
(k 7 14 0x629fb170b9284a632b9422eaea75cb191195292507d92ae45046512e714ec65ca4c4a0bac27e97a0c7c1ce6e2a46d08fab6b927f3772a5c5c9e2eba0836bc53f255682b49d294eeab11556e3a2b49da0986b913e4b8a926cc39f87d2b4699174ba76624ed175287d22ea52b5f3377ac842943991d78ab5f28c8ad1178ca964a1731712d9bbe5eab1)))
(br 117
(br 134
(br 130
(k 7 11 0x29e5629cee9d14e9b0735393648cee99050da63ca74ee2c4a15f861d0c539874d95dc4548e55088b334e54c8774ac4ecf76130d3a5328ea584b6ff612fe7630e6e15d9dabf4d52e567f11d4c94e1632d4762e3564a04ddad326313725a189daa42e67653a75a75b)
(k 7 12 0x99b5cd49193b1172356afc61a46cd1aa465ca0e627d0a4ba7469ab6424d4c52b4d5899624740ee919a923728a11a50aad5fc24286261221fc774ccd57e15a50c4daa09b31a64262794c943136284cafc4c5328b9e59af918a4d465334486aaad4c822ed7430858ec4c458ef23538cd19b1d19b239284c93a4fb3586f1))
(br 128
(k 6 9 0x7d42cad3b053348a8224979966a9d8289d46d9aa919a25a30d9b058dbe461a9a12f61968b9568a11e53a1732d12d8d9415c9f44ae821c44d186979966a9d828b91165cab57ee5)
(k 7 12 0xd518a56bc490a2a485aa82aa46a99a45425ca1369175d0a750c745294e4cb358a1e31d56be415ad54f899314ad13797a85ca3542e58a40c5c336366a87d5ca7c17247b4cfa1b5aa46d9aa98289f85cc4c3bcbd5aa919a56c85e3251216291713a569629f6a8316420f2c52865e9d0735fab5ca274ad0cd61a7de319)))
(br 124
(k 6 9 0x556d225a844c5faa5142d51ab0116244c29e261cd7ea16ac3425a36b54436264360a851321ae9e539f5522268f0d5979f48d9aa8294397cb54af5)
(br 122
(k 7 14 0xa513a164b952b545693a2744ea960a5fa7c45a7e48d3501ee3a8f5d9234752f358d553cfe2629c36cd57e2244bedea508f929b4d50da4bca72653b35829370de4d64b1b13a23cdad590aa445a6227e8ad0d1e11743358a527642172ad2a57ee52464be26274ad0da5693ab99d9494554f0d)
(k 6 8 0x7d549424e95a7b09dc35420d543676399ed5abf17e959018b8ad15e7712b39afc9f9159d89d91c4e1a0735687350afdcafd))))))
(br 83
(br 121
(br 144
(br 86
(k 7 11 0x4695f0aaa93bc4c6494a4b9d64249727d5613f11718af07b64a2de3251f24b52e295a64e827e4e6b12a4fbed562ac98a35c6f5097468a5398fb526524e82f8851dc9e970de2e9fc2249e7355b943789348c4f926eb295a65589509ee51ca8b26e1a47d92a32774b91f44c96a9b312aaa6c64a8a822a48baabd51ad5)
(k 7 9 0x232a529a274c198a4a2349d8cb941f64a2949515e8d29aaa847a5d2a9d8cb544c9373554a06b60aac54b563a2c4a5102c111d60b8cd53e83f92ab11f252cdce325ad5468729e44aa5c8d262af13e2548b4b9a62aa8113ea57db053af5))
(br 114
(br 137
(k 6 11 0x1151ea6293a0f939aac7c9aa6f56cd456ca4275571d1474e98a3992f13b3b4dd473f9826307a912ab608a50abb2cd48ca4a98d1c54ca55a770a523460b2652235aa8b)
(br 74
(k 6 10 0x1fb3107ed24ee0e35556ca47ea2a11b31888ad5340ae8d9888da4bf6531f0ab27662f50d5579293555a3545d4e852ab42052e9d97c643acab569412e8ab12f1ecc3649769a12e75ab5ab25)
(k 7 10 0x18b2524a98bd43ac75b153b190c515e39ab5f2314649f4324ba892b64a314a54745297464a3452ab44094a576b61c4ae9747998a763227c56ab64f2745691a3165a1747d12e548f28d4783ccc53b610632e8f227e76324a5398c161cddeb2f)))
(br 124
(k 7 10 0x57b545358b150a52355e6095afd09b7e95ab10ad255aafb1aa11ac58a845a1445b163a2848e83baae6aad156789ab317ec4c3e91a12342cc4954bc97a3b1355931097609a71d07358cb66e08d98a5b2f44daaf5)
(k 7 12 0x354ad0c956bd46a93a25cc956c4c4e8f5568c37ea545293a568f2304ad262609d69d4aa7c8ca4a232817a84d5ab190d58cc74adc94458a53264b1522a98bd65e29434e4aad1196988b50b542467d294f246bd56215e6295b1949471c544de4afd1866095e465314ebd52b1704e982c313656ac5fa11b15474b18c93549c97a341e48d98a744f90223c3c93aac8cf314aaac0e717988b18ccddeb03))))
(br 129
(br 97
(br 114
(k 7 13 0xfac129ac5202574cf3ae320c74798a740fa4693b294d6d62249121aa92648ea52812349899e9da3c4c1194087132495a335737dac4e875df61a47dfa3269a0a6973ad1b4794a223d494c662e9516b86c14226624558a5349d8088d23aab22b3705d98a75ea1022ea5c54a34a6a62c90b5da4cf30692654ac234c9a48c998bd61b2f)
(br 74
(k 7 11 0x4649d079758797cb344459b152a26093b052564ac7dca43ee534745e920e61e4c12bca4ab27662fd1526088d6492f51c98cd439b3d3af50648df6b9493f1d63789d214971cd9f6b9a84dbf4eb1d735a386f2349a9941be9b2b0972bbf4a6992f591864bd65f0d)
(k 7 11 0x20a4f902a11621e2a91530d82a344d6260a14093e8525f358690d82a744348aa44809e48ca1a852753e143291429fc3482a7552cd082c353e262f10cb0d3ed52102c113e2c50533aa43050254b24fa20435962a94693111b2312f9fa4648d2f12e3ccd59e812626087967a7d3af509d45442be53e3d419d3a8e92f8694d48dea973e490bad02c5)))
(br 103
(br 86
(k 7 9 0x23efd0e623626e502e9ed2e3f5929d09ac4c4d63e0cf3589a55fa254979aca3a5efb7a810a6b80cbc9492f122f99ac4dcaab26a8e91a216421cc3d9ca9723448d5646a165e5888d4bc97a466926a979cd2b0d)
(k 7 9 0x3f486a54988e58c89586a74394fd4a84091d42bd55641412a979391d89bd53a3949792f27dea850f597a261c60a9d0ce75864cbcfa9586b043f6628c848a548d11a3ebc5ea09aa7dea850ce45a34548a1458a939a561ab1))
(br 85
(br 145
(k 6 9 0x204454fd4da54b18772b64e254fd4dc35010792c493a9e6b0f2c528f0d3b8c54083f50a3c93b314352af5)
(br 151
(k 7 11 0x19a1833556be48e93556b9433662e315a72bec396522348510aad988e5a487313656a5cc1192a3cc515a184ba5515256e5acc342c47998a2a3e51511a4ecc6de12e42c348d276b2f508aa358a3d55a8691566898c353a2741cab5cb01)
(k 6 12 0x15b350c54453a7921a88a54cd1ea3061b051ca82872b16228d12a3060a66a7c7a9ca44c98a55fa2959a82d0418a60a049aa522348998942e5898c18291566c747a8772b582b1)))
(br 79
(k 7 11 0xb6cd21b052023366286bac464829eb212327a9c71da788e9cb314042d9c656c35d7830c53d50d908254ad8696d623c4e343419c797893a5b66dac4a9626684494ae34d88913ac113aa59398c9b8f571898a752938cbe4a43d66260a764e0cd71cc48e9cb1975c5c3c5ea1ecc1869011830d2f90d38c88bc456a1a7b4d860c3450cad8689d434f17acc64f2f)
(br 139
(k 6 9 0x404989ea9b9c74f12a72919152f5589cc39632eb09d8087c8f552ac4e64c4890e356962a52322748f7ab064e631ca7a8f52b53a1cb1994880c55050a593931a7bd5c67b)
(k 7 10 0x829cb490bb669cb3123a72ab4669cb0113a2c4ad325c62b5e2f50e52558211a6f4d55a15b355884e92ac11494a5355352aad64c344e9e2808a78fa98bc5ea19a58bac3d49b6087ac9ceb26d62571372f8687ea0a628b1315eaf10c115ab12353613162a34b175c34df23))))))
(br 125
(br 139
(br 97
(k 7 10 0x5246ac943950d979636124a668cd6aa2472848b34e5214428f639a561a214409ca9712a736aafc7599a12fb0a75ca26343868951ca853345b52a9d6ac644d53a12b356a83f5524853a739d89ba4a95204c926a4950d4de7e60b9696f5)
(k 7 9 0x26ad54346aa1b271fa728fd5449d17ee56a84c962cf2325f95a7b869cc436861fa7acdc45919a1c36761fb291830d93890b9498a6b0d75a4c15b29275ca294c17e8c12b460afc3ad0ab11d64ed2760a561a25427c99989f2bf14a75ac5aad3))
(br 97
(br 79
(k 5 9 0x11a4eb94d5314435d69513a4a9aa8913b908789aa4d53a5b97bd46a87a9f5520fd9a99d0abf)
(br 114
(k 7 9 0x2529506b1ec6f1ce9b2f25e5f9ea4f13a3549d448a913544a76627c889255826327618b2125486cecde4652521b214a6be23292c4c8ca4a94a544a48154afe8e23c9d097a3c348cb543257e8cca65f3f)
(k 7 11 0x314d597c645353f10ac197bd4265aabf119668c1275ea28e9733ceb0f651cff3f0c13184bd1e7f1906acfcc13265ef586a544c44ab3c494ca4acfdfa26a9d2c4cd27e67cbc4bd356690a2bd2abf868891133f19a97c35aa09d31cc437abe9d92da390d2baf10fe37b565f3f7aaa4194956698a12abf23ecd4b5aa4846acb5eaf9)))
(br 103
(k 7 12 0x13f350e655c84898ad2566afd113909134b42c65a89cddf2f512d2264b95212a674252d39ab5f2d5045ac68e2fe7613a4d55a4652a2c4996a9ce8622c79116b12fc9da5415a8ca548b5897e51c4e92ac9979ce663ac22d7f3b498305ea5fa044fd7e2147356a540e6955f8690b29507b2d8e72f56aa451e521628525c4aaa66a13a7315a97979de270d)
(br 151
(k 7 11 0x3950d1cb2702b51241729f21527cb34276c2e517e56c34f673093a75ca2bc8108d2755e45b261a3e55613a52b94f90e5435167b39ccc4b4f17a8973045f95a2b47722e621525b1928b9f9ee1a1173121ac14fc4c4e6ab728f515a7a8ad9ac34394e6ab7cc4c2b5ca58537355ea3e4c18685298e4ed3)
(br 157
(k 7 10 0xa921a729cc948adabf33152d38688ca14971eaa96acfc729fa3d45fb945fbe5aa1825695c3055a8cd7e1a8b1313061a1aa737284352a72ccd139faac5fa4246521458869aa56bac314ad23285868bf6aa2d2609d4355b2121a465aab107d2161a22c856aafda69f)
(k 7 10 0x930c1869ca0674299b3f9a92910a66cd5f31321a4cc6acd490d05ca4a499921a1ab43bb35f2730eb3566a58889a5cc10ad89bae1a355ca1632d3ac6a8ad86a53137c8c112a970735f88d35626e5558254b175a4c3557e58b4d3f47))))))
(br 117
(br 97
(k 7 12 0x242c5202869aa6684ae1a80c153aa9086c153a0e386c15aa0de339527d11a7f24a8ca1a50a1471935789e480a759a9f0c5274f99097e17e95c360ae50e54e8bf0a1c8c96a18694d0f2cd0ca536561ec735fc35f211e958fb2526a48d7e50dc64953595c360a95)
(br 103
(k 6 9 0x4650d5890d394ad5f9cc3550d56a4c3564a8084a97e56a3456b544589b17e8b4aac61b231ca808e5152589830d82860b945acc14ac34728852561aad355f313)
(br 79
(k 6 8 0x3544650a4ac340f29586b04ad13a6a88c97e56cee1ad30cd9292182a023c492a5b058690d4162ee3)
(br 73
(k 7 12 0x10123211a549094aac4c59588d56c343c55a162f11e242b552a2b55218af1355017c823516c5116ad0f213f32a148b5888d56a54698f2c186c8c18a6ac864a3144aab4a9788c1116c52b5f2808952a43c59a3c52a1e58a609dc628b1b0846ac5c6234f156a2e1b47232718c51a6952b415a957c839a5562714de1b17)
(br 139
(k 5 9 0x2c495b094b9595a1625452b2b37c341194aac61ad30b18692528ea4c360ae3)
(k 7 13 0x78ab413b2b829e29522a668e33560a12b2524aad78aa42b5e26abe44a92e508952c5e244cbf2c495468d525412a8d9f9162c6566512a9b09558b8c6a9163c52aadaf8a9143469dc58a2c569624ac775fa54af0d0c5788c56a8d5548b120a8d3344967e95b552a1aaa91aa5891a2c48d4d9c695113628d554857b54aea9a8d11ab14acac6a98a234d54a9de1a6f))))))
(br 113
(br 122
(br 134
(k 7 12 0x899624acd499a3a2744fa1460a566ac30ab12ac34b845a4cc360d1c0a9b18a92d8c945cfc2673f4295245d34f62148d3262a3243baac4ab0d832f131398bf4be4e27f3361c5c254a3cb4bccd6b25645765f4b12fae81dcb645cbeab479092d10a4e95a4acd6c21ec851627d17e235621e4bf2c68e7712626d1a8b9883b95245994215522156238a34558f661a741ed16ad0f661a569323)
(k 7 10 0x15a58c8c51d5a930c34be5622a60992c325e1635d91c84fa950b115a9889fac4fa7b918bf0b68d3265e2344e91b312463265616c3fcbe7e7d61aa461921a392b4fc484fb5b14b1508d90a573197a7c4294a1855a4e91a2ecc34f89d235522949d1524aa351e1cc589274f045d6e9e61a7c2fd828110a58aa490a2a92a54fb17))
(br 126
(k 7 12 0x5562657c8c22a733d982c302b5164e92d27416d164ec4e562bf139f9ee4609d3da84950f72b07f1ed2a50cfd86a90255121bc7952cd68e455869f24e334306be95618408ef130f64b9832719a2a50a4e8c14544b983274ab0e6a10ab13545589561a5c25586c1a38898a95f92a8d15ed508b6a88b42845a4e7b4aac46093a549351fc7b212accfd2b4ab0e470d)
(br 120
(k 6 11 0x455234ac144f8952a488a7e4aad26a91892a6a8924a9acc53ecd19a9a89f15697a3882a74cd618ad4d48509da688b3349d11685226959f9ec1ed9315978b109aa05869d162ad3343d88b58a56470d)
(k 7 11 0x19a8ab0c8295b3525e8a896c8d4d1869d8289327c888f691b0d9aa90bf6a8bf8a8c31868d2760a274a966c5c285aa61897828989cd2719a4eb0e2e33482a3427552c320a0c3a6a857e66b5646324792343541c4fe9d408ee45c8c27d9b1508d27c8b5690524f354e9ee5f0d))))
(br 124
(k 7 11 0xd50a17eaac20a4ad315fa35ab010bf27e6e2632d11abb24c5fa7daa21556f518225e3b93e49b04b142824d7ea16a9132fc8297ea922a2160ab14682b31546cec8a9572f0852aaa8a92c12a4df232764ac6f57c5d2b0d)
(k 7 12 0x17e8d17ed51aa930ad43486ced7e9f13b44a2a82aac08d254853bac61a3949dc35264ed5f1624ac344494ae5558b10ce454f23b9ca406674716282ced3e304954045662a60c362efd0a946857a5446912a96a83061a2fdab3b15217e4aab4c186c8d260ad256468a9830d27656c95cc51597b95564152f25f0d086a6e5f2b090b54fa2424ab051e305154bd212fe62454c186ced3ef5)))))))
(br 75
(br 129
(br 86
(br 74
(k 7 10 0x2431f222fb0e2348fba6c641bc7b2ae628886f45e32e523e27ccf2adf633e26fd05599f419086f233173591914b2107b45cd68610b3793ef12ae6233c9a9aa789ec2eaadf6f509fa8efb678fb558cf9a9330f6fb97a470d)
(k 7 11 0x4d5110b9729ab0113155646378f1648d552bd467956379273dc3472a0247478cc5ea1ca39b3c3b9caab1ca7b869745593e8e814a37a7eab1f465aa25e7b264fb868ab1ed231bc5c9aaa516b93a4626cde5293ca886f2ae8256c93d44f65d7ac847a9ca3261a4cc86cbc4ccd54726a338fb4e9b498a529aa8ee5558ab0da4d5724d53afd0fb5c8fb4ebd45592f1f7353dc349ab959f13))
(br 92
(br 97
(k 7 12 0x11d3950d13af50811758a6a85d7ac842058a51c0ba349953b357e90d1031d0674293b357a83fcbc40881a3c747e8da1ed3b3572c4c62a2a275ca2428d26a9d7a872cc4276027a836a7627357e9e44d4a0b963e8684693b337ac14829057288aa342ea75ea4a5355649ad3caca6c4d69efb26b1326af57e92f3f61a95)
(br 79
(k 6 9 0x115394d522a7ea944e89d395f6868a521a797acbc1f54a26afb6290d6a89aa748d11aa57ac844a5fa868f53f62e394f5434a7bf5f6434e33ea541c67d8f89d7aa1b05)
(k 7 11 0x9d8ba347a93345dfaa5232454f5469191354544b8bbd54af325e255fa8a9177a917829051fa86a547a9f686aa5aa232e511746c548f9c7050fb4e8fb46bd4404f5919051eb338589abd62efd529ec6a8fd1f686b55523ec9ac4d0d4147d916f54e8fd4087722c8a9aa82aa51a4547da26fd22e4592f7dbd54acf21a294d51aa957e8d53d41ea671fa889aa734ad1c7acbdf6ab)))
(br 85
(br 97
(k 7 11 0x4353a829196a9c44e89d8c89d1cb2f4161a651520718ea1ac14291a11a679f6714ebd4235ca6a81e662e5414f54ea24394ca474a69ca6d355121ca5d1ca409e51a48505194f50339b4e53ca6c2886d6aa253ac51ea394ba469fa1927b4e8f54348f9ea86a76b21fa86b94434f53da75523ed0d3d44ec65aa95)
(k 6 9 0x959f94d3cb147ea1a62b044a9824044ab558a1eaa51ca95a09bc8680ca774eb05ea1924fbd47aa1a4fb54275eb0125e8992f80b958a991474be1a21b2f7a895032c3511b09217acbd8afb))
(k 7 10 0x3ed3131472c64f504da4ef58584ea2ef579cdc85b8c728f54e8e535413a72cbccb0d2e90d0fa4ebd60a3947eca4d520a0ca34d55fa7aa74b08e56a8e50ca34a75fb0d4aaa41e4979f61a3d59260845983210fb056284346d3793ec55088cc54fd20a7e9eb3738c7aa028cb554abb))))
(br 139
(br 113
(k 7 10 0xb996c9537adc145095a234a52760a14a4faecad30d9b0104ea7d722e48d2b69f569355484693ab908d90a1aad30d2a2ec31462d6e5a27cc34eae60a11ab908d45a5aa913e9f89345982ad5fbd43549d5c8f55487349d5a24aad1eac34a8bb09d4b66292ab59af3)
(br 121
(br 122
(k 6 11 0x1fa46ae48ca744e9522349d11ed5578d5569254d51d455732f26e1864f94a60a7452ab4a8a357248d6f17256d1c6b2ec57d6dab210ad30e6e11eaf6a852ab45664a9abf48aa357223298b0d3a95)
(k 7 10 0x35498a42e509ad252afd1aa668e54a832a94d53357635444b346aa555e0f297a948eb547ea422865ee51aa729597ea557235457b352f1aa64a555b250a54849556827452ab66b2f17256c8415f3556a55aa12aaf097d753ab90939094b948d52e53752ab5cb19))
(br 125
(br 97
(k 6 9 0xfd12b0d12a27e6a1e52d40b544e99a4a8f52559e1ea7e99a8185abc4bdaa6281b5ea6a9e53e2243c97e7d25e90a75ca4fcc139451c869facf9aa752ab91aa72a423957e495353559a21a7eb3d2aa9)
(k 7 11 0x119435254d53e2bcf62bcb913f0d3552a2b4f5216b99083557e2955a2e4862e6167b09d5c89d56852bd4fd4355ecf39d0c8690d60935434f53149ab957209d52b147a9cab90f5395720e6f59ba52ad908ad0ad7a9cab90ad7ac357e2b49d15a54c359a93))
(k 6 9 0x50cc346450dab0117e172731f43552b319988312a5697273a18b920586f51869189330e3224c5c97656c8c51d05b0b0e1aeb))))
(br 79
(br 113
(k 7 13 0x3d4495fa80b343f52a6683d4a5bf4a6950ad2f9d6bf1facd23e3f4cd92c168e08f94d2a4c52566abde6414bf112cd20a7ea546293a4ac444e83cbf52ab961cd42555e24a9515a75afc404eb3bb3492c168e2550561c347a87d141adbc418a5c95b5ba0bd68e47e1617c494ad6691f4aabc4e8929f59a4a8468951e4fad55cb0de721)
(br 121
(br 102
(k 5 6 0xa12543c55e5da2493a22ad22215f35448ee354f126b274455b25)
(br 74
(k 6 8 0x11f30415c44c7dfa3d51947daa16c8f94d3aaf1aa275ea3d51907d9b8fd40c95ca3d49d24a3d5f661bf66ab90fb729357a85057278abceb92871185aaad)
(k 7 9 0x6a93a49d5b350ad6a8f549572a5172172e59881b572e5928d52745cb9632204a51724ecd5ea790528fab992912354494daa51aa9d8c8ab14a468fad50a536849d051ab90fa6185114c5726a4f7da75ea4942964e7b12649e6b411191aa52cde76759112ce9ba4ca59393d5b21)))
(br 125
(br 97
(k 6 8 0x172e5232c510a4e8faf504e88936ae5ca173217a9e46a921728b97e892b55123550d8c8ab2429aae5ea951e212aa1868f50da3eb957210a3ac34394fa0f33536ae5aabf)
(k 7 10 0x3e44e95b354346a87ed6456b566a4ed2f86a540dad507b5cab66a0859a9033b86afc2750d395722b285b94568fd0726d27573352770d4a89d294ad052ab5ca6284ea95eb3b18a2e5cb0b90a0c3957242d3b9086aa8446ae46a90d356764ccf193ab57e93))
(k 7 10 0x14c7ca42831fa465ca205eac310d5c95a3e42766b010f190c950da39091730124284c644ca130d9d9254346ac249092582ae48499aad49925404a12e4951aa668cd808cd8fa24395725c49586afc909ca86c6586eb))))
(br 69
(br 121
(k 7 11 0x3d53a56cd41aaad9286b7acbc23cb93564a8f8fd18715495c61aaad186fd9aa54529aa23af125ed556898b55eaf911323e9554844c94f508d949196aa555e1ec49994571329d232d55692f06f618d51ed4a9504ec75261b47d27587135cb9435495578f55488cb554a12a6a94a6d1f47a8f54994a9d22a0939fd05157aa35721f72923a5291ab90931ee4af11824ab8c4a8e398a4a8cb555b21)
(br 103
(k 5 7 0x1014646aabcbf2e44a895579055c829a5d4aaa57f0d17e274f97a9aa24c5fcee1afb)
(br 97
(k 6 9 0x6a929355ca51e1aaf21ab91aa72a3e8089586aa44a91a3c4369474693af55c82551aaf8690d4842fdfa2e5494060a1f43eafdeb711ea4343d8eb357ea5552e3)
(k 7 11 0xf13550d21aa914a46a1ab91aa454ad46846ae4ad90b8c4366626aad29626226ad7582b50d4ac7c3d57e3f4f54aa2615aeb8682b69ef590b8e467b04748d56c4e1a3d6421ca90a1ab975806972ae486b062621aad5f8b943642fb9d886ae41a4c1869ca2b4c17cc4c568ad788ad75c8444d0d5c9c7050e356afe8e93))))
(br 59
(br 121
(br 114
(k 7 11 0x9d5686f559734109d294ad84c64579520daab5c8ab56c945595e1cd5afb2320c235aae4a0e6ad252af7da544943ed824ec644c9f6f55589d1aa4ea555e4a49d2129287349df6ab09992b555a3d43e89356c95732113f50c7d9fc9351d564a49d2ca94959174fe498fba3aad5a24d7313)
(k 7 11 0x2accd0a52ae4b1513a5291af5092c255a4955ed51f6378929eaaf2765e276261aaad669253d4929ea495363ed2557a5492b345c91d45525789c7139f87d9ea9d1f62b4cd92abe42a92621fa4c90cc142455a5a6abed5a15b371324b5f6ab15a57b55eaf9))
(br 103
(k 6 9 0x13750d5e40491bd55ae51eaf92427c891abc425aaad728ad15256c9456c261aeb1ea226fd355522ac56b55f212a24e7e226ad9bca42b5f26acd40e6a95f86589d1c57899aace6274ad89cbe1afb)
(k 7 12 0x38c274f9436661e24eab47c9caeb8984fd2d27552e3919ec718fb9086a8dead728969bdf30b0f952866a26fb48c33513226fba3a16f91d6e556872d1c7dc843550b7db34294e5928deb954a4c434f99987cccd263952151c3950d5a4f9328e53e4a9a08f94366689cbce64044ccd47ac8489a528e9251fb094ce4626525a3c35c6ab)))
(br 159
(br 84
(br 121
(k 6 8 0x15b253d46a95a7ac840fb61728b938d5b131920af37a25561f47f1c67b61a5450a4a449c63555acd0e35693b26c92a3b135c8b90f5719f47aa3e71a55864f)
(k 7 12 0x1fac34043f59e3f5252fccd15a7a95e3d5354ecbc276664cd475584ac34fd67c4ca61eb3b51d21335264344bd477292f51deb134847a94772afc494fa50912cd089468ea3d489378f643492b949d3fa5586fb13a809e27a899498fd558fd3d4998584e97e6692afd2425f88d1d47b4abd586e3))
(br 114
(k 7 9 0x7ac8c7ab0c28eab898a3c4d264d54711f9a9ec9309585abc4851985a8eab61bec3d4949aa955789d3555a1ec98a5290a94930da4a9291ed3ac35c83fb0d09121448a3c4d5afb06d5c8c93552a1ac5f26d1356c9556f3)
(k 7 10 0x12319a62aac7e862aade2c311367866ccd135585c9573b4992f4a46697f4761bec929ea19ac37d83c64acd24b15186f515e61b55e60d57eaac9aa527ab0c14c2b4f71367899a26ad5588c97ecf1565fd1d86fb86a5430daa7a8529aaa10c38fa54ad0af2b5aaf5798a521a7892f6aab42258a484cd0cd1ae6b1356aac868c32ad8a7aa046695a2acad6a9ea15acf22634aacc386a55f6f9)))
(br 39
(br 114
(k 7 10 0x26cc31264d44aaaca961bec24a895589293227586ab7a92526a8aa4b6126c9aa82618fd2545d1b64af55c9274bd211f692d2c4d5254c9354a5271356bcc9186aab52621a425aaad6786aab5e643586eb)
(br 124
(k 6 8 0x3ccc325a609845498256b3c314cd558d51ea6acb552226cf3cd5afb14a2a484ab59e19a628cd4aaac3d65aa907ac4d9e79ab5f767)
(k 7 14 0xf561a743ec7a9e63d586315f679424da668fb4eaac7a9e6a50ab7d86ac25e6ad0f536a3a568fb3d642404f51aa33d5a30deafb0d57ac865a2b425482ae5c68085cd9deac31e661a5e3f59efb1f63ecc37ac853aa9061afd421f67e9eac35c92f19ec30cd3149d61b8d561ec4cd7256b3c4cdf6ab13a3047da76cec34a8fb156618c31872f7dcb449d86187357da75530d)))
(br 114
(k 6 8 0x40552c31722e65e12542626ad6788297e4aaa586eb21628f1355889d1d2647c1bd2b0b1254a97f4721a2acb92769a75cbd86fb)
(br 124
(k 6 8 0x30c7a9aa4a95acf0738589515ef53559e12a4b59b3344d5653d1349855b14d5152cd1ea86a5586fb)
(k 7 9 0x4bc5cc8c4e9aacf15e2fd72c312f7a8c371aac33cab788c37a87ab3cab19a13acf7ab0df648c25e7b7db3c13aad7daac48dfa19f2f13b477d8af75b0e1a95216335863c4f519efba8855986fd0fa2fd86f526a1aac344d9efb968ab33c509124ab0d5e15a7aa64979564991367bec47c9b0ba95868a1194890ea959ab0d3aa9))))))))))
(br 103
(br 139
(br 87
(k 6 8 0xfd20b0109d98873255050834aac686f51428c89ba8f0586bac20c4e89d39bd458bf45892b0da18fd14b4ebd586fb)
(k 7 10 0xa10d540a94bf10d35486ced7e21a7aac4a910d465d6a161a2c2b4bf868952fdfa06d39ab45ca75ea6188c8fb56c842b61a9509d86c15d69305cbd666418937d8fd1fa1e5ab01464588b16a890a6a7923572f581882a846a9fa126aca6a797aae4bf61820cc382c94729036ac642752661c35d69f))
(br 59
(br 125
(br 134
(k 7 10 0x4c52d13a4aa7e09332ab66e3549515a4e8a94a9aa2756265a3ca4152935693a2b57e0e6ad1923257ea92bd2a2648b13e45a1426f832d8a19e2735595e9d065398a93c55e9558cd4274be15a4692a50d3aab398468854a8a94eaae2604a91a6539d0d5f2f)
(k 7 11 0x1943995e2bd3f350af9bc845897e57a261563dc4cb117e9f0963995e27626959a8ab12b2981bf489878d8ceb2ec56aa66a05d24ce624e26ad7c9014a458c6606d52c63c55e15f2f9092112155cbe062bc56a5aab12d56b55f2f5))
(k 7 10 0x1052c4957acad210254e6ab26d5a1437aa0b3757b94157337abe42c4fa4c882ddd135d88521a951bc8083ccc4399adea17ca4a3a9ac4c3965e9a9ce1a9955c0c5c95a4ca128c882ae6020da3eaa44bc9f82a942555e54b54e5202ad928254de49ae4a915e5ac8d5697e991052fd522a49aa46f14a95b250bf56c261aeb))
(br 147
(k 7 10 0x274789ea2b4bf868f13d656951d6a9126404f55592b57b942663ec15ea9092540497bd5ca086c960b431055c8e55fb0dd69f0993f8e520286a5644a3ec321a4050d7287297dea99558869217aa64c321a7aa420faf58297c7ea1a9094182c7d3f03)
(br 155
(k 7 13 0x4a8d52e4950e6ad54a4c72895395d69b176254929f6a9499867f27e30cc630c868d54aa0e56af0af41a66102f561857ab420d624bd3b4d642f57da7c3f88302b4f57da54e6ab0e599a6c9e07ea6d5215a57bad2a72c950904a9cd56fb10d3953a3ec814452ac331861a6c21a95275867f12a30dd683958e5102f9112568a1cd44ed35b1c85eafb0817a8f57db0d3e57)
(br 51
(br 163
(k 7 9 0x4ac9472b0c2fe4a61a7c41572588869e2a15fa2c908f58287d47d6244c8c8a1254df41558b161c0c5487e8d586aa55624b6717256a7c434f5b3aad2a12511afd54a2c15242c344090b359988561a7d7efb)
(k 7 12 0x1253ec92c7c7d87dcd5d657d9c30dea276f57dc842bd424497280a1a929ea08b75ae484abc5c9524e942c395c1492a1a434ca40cf18c892a54f927d5a2549f22deab10e55095a4f891234950fd54a2df6bf))
(k 0 0 0x0))))))
(br 95
(br 139
(br 125
(k 7 10 0x1165dc3426516d521a2b4a16a8f6731163950d354f61770d0f922576d54fb4c2153e102cd39439a555ec311b588c15c9ca2e415dca4aa847aac5fa66896bd4732e439ca55a2b45d9313e4c15887c9cd5af526260b261a93)
(k 7 10 0x86a844f8b943526ad0a16a839a54d586be42b445a851a26aa8ab30d58886ab47292aa149860c6c6ac050d4fbf45055221aa16a8a12a59a1164fcd44593f0d5682358649a2c950e60a2469ec9345ab43090a8a8c912d769f11a8da7e27c8f9685f08d2fa7c468a2c30fa5691a7b45aa5eae3))
(br 59
(br 133
(k 5 7 0x3eb8dfa951f7211257ea0213e7d09671a65ea3f4f57daa44b44caa5ea3d5f6f9)
(br 145
(k 5 7 0x9510d75ab46a932af21a434f5699053f444d16f571aa4809ea3d5629306a9ea9986857c352aab)
(k 7 11 0x2027ab950d3e47cbec3ee1a12d7abedf2b109612d761ea7d49da61ea6aaec6ab4df64342559a5694338e1a1e2633ec9469bedd69f0c260866a1a992d8952027aa1a99578a91cac11fc4692a449cdf6ab03261b33579d63d445aa5c612aaf0f94a912730af4a895404f51153c86d579830d4cb8d562ec80b8c71bad3f2f)))
(br 147
(k 7 12 0x919d6a12ac335f67a8758f53f6461fe5f67868eb30c7ec2e56951563f58642c71aac255fa38d9a534eb86b0c1f67acb4af34cc72fb38789fb0b2ee75b0e56a907db4c7a9f6ad4998655b94319865d844b0cc13393b1297292f869356abec60902869aaf569886d0c86b4c668b972b0dd69f)
(br 155
(k 6 11 0xa969a7cf1216fd10b7ea245595e2acc334d521427ab4d3e72c547a9cac11264fbe443482aa4af4abac445fa3f4f5549f25591542cc122a60bd4f913f85b8d3e3d42a5ea9f3ad8667)
(br 163
(k 7 11 0x7f1a6931d61d6c354875b0c49bee1a12ac30f549bedf207355bedca63186434c13e4e35d87d20c5db8cc3758fb1832115a54b947dbe4eb69a7c4fd523edf21139f982fb558559421d6a145c34f939422dfa2468b7a9f6a9618c30fa3ae36948e53e5aad310d3d5863f51213554bf45699af1152f598905335d6e30c1998d52a450a15862b4f9152e51f2d569bed3e67)
(k 5 7 0x1521527d4a9572313650952c31a6066a84b99ab8d869f))))))
(br 87
(br 139
(br 125
(k 7 13 0xc523292b940e68f2e5e661bd50d0e5699866b13e30d8a4b45693a6b728990baa52b49d0f3ada35eb2126a7e94a29439a75ea3ccc3629e42761a27427d0623de6a57aac4798d327c47b0cd63cc3991ec32b892bd44de4a94bf6169507b1024aa3d86cd)
(k 7 10 0x1ec86c2486c1411a9528e235770506546ac61b2318a4aa3214246a54496970586b0c4360a0ee957c858a169511a4ac35fa2349d80b4c7298a4a8ad1a650a169594858a55722b43c96266a84956a8ad0f22752ac52b647a425752ae512a75858cb54ad58c8468f22948d5892a8f1624551ab911a4c56223d312628d4a85292a593148f3cb55eaf3))
(br 59
(br 121
(k 7 12 0x56c947abe413315b09095045293b5d8c899929f6e514a4e9f2791317aa4a1aa97c94fb23293a2a78a7e6a7c9191566ac94294a949e52fb72a54235ea3d5f2b11523e5f6504a0a7ea992b3424ee5212d58c86aa2c56d316a88d71a65ea3c4a195c205aabb143a68b3a874d8ac9c52899255aa132d5568d53c59b47928cd3d52909566bc5f721)
(br 133
(k 6 9 0x3d490a0ae50997abe48a90514ab1132cd058bd532a911e62a565690b8c909f214a7323292a5295485cafb)
(br 85
(k 7 10 0x4cbd4b10d52349d809233e5ea86c147a90d7ca544e99a628f508f95bf52a11248d2a30c94808829b5ea995488d2744e9aa66a644c8cd809237e9b4c186b8c938e64d429489adcbe864d5413e4869eab11f2cd0e54364e668f5548e5224f939cbe66fb)
(k 7 10 0x72ca4469930d99bec8084ec0482bd5a641484b4e1a25501095a3c345887aa65aa2361a3d4ada670d4ab4c4a860a34b12649586b8cdf23105929258687ca54b113a7a8d592c15a60792566a31643410a5828a55890d4a8a52249566c94809317aa1a997184abec9288d22a797a84e99a7922a66a36021ea86a652578b8e5e9f))))
(br 147
(k 7 12 0xf5699c6ab1c6c30f6668734a89572bcc3cd326184548a94b254abcc4cbd642212e3286c38684951f4abcdca631c608f4caa4529569585850912a9255872b12a418893058612f42d2a82bd47a9ca86beda61aaa50fd494b3bd4338fd456b31f4a82054214d2a569131f66cd47a856c9519a6852c962a988cd464ad8fc85e69f)
(br 155
(k 7 9 0x14a571fa6f2a47d92a82b9469be4719ea7c9f63f4fb2a47a9f6e51a6f92baac448957a8894fdf63e4a920ae52561e4ae9575b0c425f20c2957a86f42c9a95219ac333888a362af1155316564fd31456429abd5c612156a16830957298a4492f42deac3162102674ab4df69f)
(br 51
(br 163
(k 7 12 0x9510d829629f1ea8696222a98bd50d4a879a027aa3479a02a939419af38f9317aa542b4956988971a7e826f0b108979b355242cab0cd9f86a9b46ab3642f34a8957284492ad30eb4a912e34fc943d51a3c4f54e96214244aa49f3e59ac3)
(k 7 12 0x275051e32333450912569ea849863144694acd7dbe482b94799f630e0a588f323e85bed9aa90e3558394d5a699b1f4248fbede6233094948fa127dcfd2b85a549da168f81ab4d4a99b1f7990b92886b4cf338ccd849050e344b35869f))
(k 7 11 0x7cb4ce30928797aa651e33481234951e4def30cd4491ec311e156613952a1eb214347abe4e54c88f1d6956198c43532928956186f14a4a99a8923466a42869e5c6224449e4b169a7c495014364625586112529e43d6432312ac37184a88d7abe4254b96a87aa355b210466528d4ab95e68b))))))
(br 139
(br 117
(k 7 10 0x13a286930526a8a8ad66cc49893172bec5683eae4ad7991b3540fb5b5db8c3eae60b2509093ab9728ad172bb25a528b91a6fb9aac5aa4d59b191621de0a2c4ad1195897256a752624d196189a926b16989ac15c70d)
(br 105
(k 6 10 0xd548480a1b051124aa1ac10fb499c6494fd0da60c352aad13a465316a93b1f73513a93868719aa7b17cf31c6368bf3f1f686b055a494e34647eab54ab1)
(br 113
(k 6 9 0x8b484cd569211ea791164e9433cc15722949894af55897c47562668cd8084aab44e8f24147945ae41e6621bc794b54ab1162bb7ad3c669053360232482a35ea203310f545c5572c3)
(br 121
(k 6 9 0x242e512afd0a922d062b4b1254cd508bb2e4f3250b19885cb95821cab925ad518a9d52c64a78205872108b23296a754ab141861c84954683554ab11aabb1418a93f3f49d9aae4f2f5)
(k 7 10 0x304b912aad0f53f54ab12ec5698213aa558916830b92b64208d5c95b2115a7aac5160b97ac843d54ab15da4c48552c318a569ca2c5fa274ad0fd5c9e4cd8089d3545c92ae58c83f48db0a3c588c152a74415824e9163f4f22951546ae4296823e6424bd219ab55eb03)))))
(br 147
(br 117
(k 6 10 0xf134cf31e63350580a1a414d31a72f0ad90bce4a7d1e6789123ce4a80a1a24ad524af126b0d56a646a849ae45c9aaad72a1afb09d394fa5089d44846c14464f2d520a3cb9482a7572c3)
(br 105
(k 5 8 0x4650d3d4798c17a95b24d5b211821830d3549aa4286a755a9506aaec4ea1ac17ac14435f6b1)
(br 121
(k 7 11 0x3f51d464f51ea494b93d4f2454f5182fd07ebed727aa744e982ad4a861a84c5224ad1093c69b2566cd43fa6a528c12e4f24252544488cc5150795cb0460a952ae505b1fd5aa48e52b63e3c48907f559e2ad9288fb5632232e51f6f5608a517247d563c9e33598844c95193d62b21)
(br 129
(k 7 10 0xfb2843ba5f0d46458bd466a5ead0f582a3a4642ee0af5a6a24162957e9ca908fd4d59a0ee2755b0d21a56b94558fb4e8f264bd65f311ca39482bd4fa1ca7acbdf6a50f54360a13aa1bd5323f5864bdf6c1)
(k 6 10 0x1128c9fa7a9e4568ad4484eab4f65298295131305fa569eab11224bcf6254b14bd830d0b63c848a24569eca51fa86b052ae5262528ad3d50d608a51ea9285cb969ac1a085b15ae53d497c34f721)))))
(br 155
(br 97
(k 6 9 0x454f90f2c108982840d129d3c90d30460a752a3e4896695c628f23599a1157a9ac7cb35520f2f10e58ac0c4489cb05eafb5c9fc4e8f5548c50f26d26a3ccc5153057222ae3828f92a59a67)
(br 157
(k 6 11 0x10d2091256d2d4315a7a9f2609136319c2247291a7dbe55a3e562609213347cac4ce48576f3119434f5089305f6ad908849f6ad4a856bed62d3)
(br 77
(k 7 10 0x3d47cb4c24258a0b41318729826f22a9955c0c0f260d05ea69889454f571cbc07d7a8fdaca544c4ad1f5eab122b050de4c5193c8cecd81c2c39492a946094aad908ad2e4729337a9fac14a8953d492a95621852d15c7919c5d8c533b8c4d478957119f91252c959af3)
(k 7 12 0x58a0a90bd682505c61127a94156a543d54a608f57c8c13e4feb17d856a5440dfa7cac5a61f23262af50ad304de3fd0455b8c305ea2c5f2d3978c12947c85b52ac5e7631ea7c92146606262677180b669a966a7cac5f63d472c948ea2a34d0338dfa22a3f54d98c0ce37aac4455c7050679591981b36162543d5f21dd4ab113592b35e74f))))
(br 59
(br 163
(k 7 12 0x9b2862acf198a024c4c10f31586a648ca021f5014647a9565ca6e8741078ac63a2c4cd989153c64280921336334f1720f331588b11e2cd1e576e307e9eaad4a8c140460c960a494f958b4c28269ab4c14a898cd4f90962fc344c4a59a8f53f60741126911aad358bec80a1a19af14164a0d356a55f6eb)
(k 7 11 0x425c70b1f62e4ab928e3a18b92c666f30ab2e5c67f1c62343364a485ea7979aec828ad4a8fb1e67ec950d58b4c2ecb93c9922e5c6172793c5e6eb1a6719191332b18a5c962e320a4a962d385890bd519798813247192c3c9c6205e69b0324fa79719e6bb0b971bae5f57))
(br 163
(br 51
(k 7 13 0x274a50f543606b90f52428ca3f0338e8222af51157ad9e663f4f13ae4a2e4429f286ab4299262b5a615b2575d9df695055bd525435824947ac0c75b8d730509b2b50d464a1855cc69ef581925465a649486a4af110a54a067acc482a1aeb71ac45691f1f6060fb312243e95aeb718e310171aa586cd)
(br 105
(k 4 6 0xbb0a5305ea304eb92c147e9f22b5f6b1)
(br 117
(k 6 8 0x13ab91627d26292a545c82e60b2586a6c549151ca819e492c15728920a2ed9a2c61ae321a8090d495e243486ac5f6ad)
(k 7 12 0x609ca9b404aa9214561a30c952c662f51871901e6828f17dea39443532c122d37431361aa95335871f0cd416daa08c52e62a8081f5631d22b217a9151ea6aac4cd8c87a93a7ea547aac47893acd98d3c3c962334790797aa9576e30a0c0d725d84eab4c130c449f252d827f4a88c9eb031830d3e47aa623f4f581d0562fb))))
(k 7 11 0x1f27ab4c4650d4987aa5460c14b169cec8ca3e14a699c638deab13e88299afd3e4e5848e3484e592c2c173218c8b1485ea3342e4df418fbcc629521c6f35c84ec049abd49ab8e0a1c6a124a80aa59ac3)))))))))))))
(br 103
(br 125
(br 139
(br 129
(br 122
(k 6 12 0x485352c46086a83a93e79b0a75661064fcd5723549d135489067322d634713a29ce60a55ca53212429aa53134bab42629aac45cc869e25c8f89aec2cd0212ab32b652c9)
(br 130
(k 6 9 0x4ecd41f53b391929ca545da8227ced13e9d9a85088d20d3a4bd8672b911a1115853f354e53b1912a5090630cb112ac14f8892369ca85773d)
(k 7 9 0x1192b444d5a2c44b89f4eab6322b6033515a2b6222ccb12b456aee3214abb13ead2ce033d26a9c832cd5395c8b104ba766b13568b90b93566b13808bb0b352c04529139aab445a72959ebf4528c928464a5566285764c52912b394d57226a39cf4576529ac4c3993b2112e4ea555aed)))
(br 117
(k 7 12 0x2c415e774652a9f2ec96a5e1869d9a8b10634f906b9a387d0af3067a9527a304af8ca367227c86889285399e9398ca357615c9f2549d64c144a89f5484bce49f5c89f5888ca94a927d76d509f5389520d5e14a4ace4499069f5c82e54a2354281172485269f5dbb42e53e7c8653252a15e5c8858d9194ea55da1071110689be5aa0652368a9fa544fac43b94e96c4e1aad)
(br 141
(k 7 12 0x48d164993d55c8b5997c152fd416463e44a976ed1624abf454c15662a4672ec5c95a5dbb464a02292b933c15274f064aa4a52fea620264d4d1e25458a44264ba4a9623c993535984aa944053d8292aa915226f412352a2fd0d7cab526731524e491404e6c309510580a724e4a677918a52b4c91e45293b052556620a4a9dd861fa4849576a0b43272569935330ce6af)
(br 93
(k 7 11 0x1728d0a5286af46bd44c86552bb40d27ca4c8d339822355ead1524154a24d5a20aa52b56627cb30792c566d52461e4b159bd69e2e4768f591a34509eaa524659ab55e1da52a0449aa424cca1dd22122779fa96b389cb42fc5cac69e20aa5064d0d534585fd4e5aa903d54b534589159ac4e62b2a7949a9cb44b9274b8985cc1446ac55efd)
(br 87
(k 6 8 0x1728cd2c398d6ad1da7a88d083a5bd55a0894ebb4ad64c845c89a8e6955690564a02fd0b911a95768b128246a55fa142a523450a744e92346ae4398ea2049d2e50623283a5a560b39)
(k 7 11 0x9c85fc0552fd0ed4357e5c9212fcb1918a959cec243411a48d356462fd21498c12e44b61a5c8934eab6263f42da7c4a9ab39618c12b4b90969fb3b5c89556a0c5c85cd4dfa2fe72808a918295569cc609525ca72808a92555b132029c854a24a12e5aa7a84fae49693aa97eb0e9697))))))
(br 163
(br 129
(br 130
(k 7 13 0x870ee43b244e90e4b9d4254a2a761a19573111392c53a22c46b043b90e4b9aa33a76671921aa4a7a274a52545da1c224a1254b9a09f22253e679a9194f48cd06731b2c24489d0a9a4a54b91454ec666a2ee7b1f09d254ee274ab2e4d54b875a5c4e57258a1eae5153d3294f23)
(br 134
(br 83
(k 5 7 0x9d13a651132c4ee85192f511964a5418e26254e62750ead)
(k 7 11 0x11f1309d8989d3c84ebd498a6a85355621fc8b4a9dc215625088b4a885568b14ea1c44c85232959891b1624e92a50c4e6a2ecb11dc4ebd489962d52322755122dea95948753544e92a77192f597db458a3210eb191856a1e5f571164e92e2ccab3c84c93a7726a94a3c5495a9789864aacb30ce598419d52ead4a850acc9ea265dd4597ab50e1d5232368ccd529253511764ea1d6265))
(br 122
(k 6 9 0x970a4a94ad19295ba858a34244b21052aada88589fcad0c39a9023552a674eca41d44ea2d622b4619aa9d4a62719)
(br 118
(k 6 8 0x5c95a8717256a551b263130f2284b9236ad4393d13d8dab52a26aa1192950b29a95f4aab6272926213e75294655c83a8ca8756832ab432ae52b11)
(k 7 10 0xb14acf41531f9e89521d1b10f1356be44f63615b3589c0410643d555a2b445a567b1109d2b50e53562276262848b16256a7419d4245a567b1914a5c90e4a88715a9526256ac45689719c8b4acf63e15b294d42c5173d8d8236ada08a92e5862b4b958832a3cbb0b9254ceab6acd626fd)))))
(br 134
(br 141
(k 7 10 0x2b43ba142e4b14ebc41fcee1dd052fccea9142428776a89321d5abb0bb3a90a2a49d2c4953b8733c46a91abb8c897a6a8513e5db544f90e33a557f6d0bb2a60a4f4ad4a88b5f84c95abb4385faa4bb176ad3bd5c3256658839a4d5a2c5e20feb30fe45a022cd5a7713d4a8c35f8ab12ab38999d5210e992841cd1a1ddaaa90ee43ab57665)
(br 117
(k 6 9 0x2e41951a6aaec1950e53ac4968469864593ea17689721c9f4aafc538418ca9510e4fafc498935392e43c4e4a29c9321ca2a34d52c6462c65aad)
(k 7 11 0x29cb12142fe76a93c44ec879180bf2daa4eb2f6186191a5b89a5c4f84a9ccf1599521dd6227c23464a54cea95f84a8952357ec953827deab915224d3ebf25225273978871cd7e89ab52f33099285da469137e92f20a2b50e19562234d510eb191d8e5a464bf11a58bd45089f3d4fa3d50a264a96a87721d5a390875f8a93bd5c5087756889a4c8297e8b548875899666bb)))
(br 124
(k 6 9 0x39a1cbf1661cd5ad503f92a870ca778d9ea09c99c49cfd5aeb03f8ef2556c6dab132662ecd58f85f976a112ab12a63705)
(br 89
(k 7 10 0x1e26ac4478c6454a224b482a74ed13ad58cccc768a52c5aa568d5888d53d4ed89850bb4d51eaa4cb60abb26a404a6c65254f41b49d8ca034913d888ad2ee33356a9130fe459195da1c438339ccbb89cd5da12a4e9fc29495276822ed3e670a5254e61aa771aa67548670ca6d355764ed260b1b)
(k 7 11 0x13a255fa2e5aa25a9756c4430e7e0714e8da5f95a971aa76aee671917612a5cbf45cbb43f90aad318eb498ed3f5871b27e172568ad4a83c4659ea567f116a830cbf9fc442c439afcc39ac6c998670fe778d87f13a979fc4dfa47c99c4c0e65cd4c9f338953bc6e0aa9)))))
(br 155
(br 134
(br 86
(k 7 11 0x2a454abc50aec9091b26aeba1a662a31b3acbb2b23e52faaa5e262bc21d3250aef064f0af2ed662eceb12aaf3b9212aa46a552e2bc649cc850834aa5c26566bb43d5c24cee438933f877758234ee439cc3f91aa957899284935d89095589aa475a6610e7e9515e75891a5290a56c6899dd2e6513f898e6064d4ce6872355e10a6b0ca730d639aa4499139a88d919ddd6a7)
(k 6 9 0x11a4eabc4b95e9f13a46b240cad52355227d62bb0af4f82a4b132a344f89f58952d55d83291aaf2ed933d05ca7d2e2749f3255e27d76f5))
(br 124
(k 6 9 0x15ea12722bd3e9ea545091b54966d510b57bd42be5a10a7f1cc9a89faca5c4b8937595f55043d2cfe4bb56121fc3053f4bbd626ad)
(br 144
(k 6 8 0x1762753eb91124ac944484955e9f3252aed057a7cbb82bd44d56658e2207f25d2b1376846a5deaad)
(k 7 10 0x1aa56c24788b92c6ad4b9771112661c6c23627a959fb562225c4aabc2be7f1104a962779ac6c8d81d55a979fc4dfa46c4fbf60aa909ec8c27daa3260b4919256cd432455ab66a738d8568a52b67a42d2afd222ed0a527506254a52753e29593055789699489282494cb3d0a4a1d125cbf4528a55c91350bb49283ca94a9449050cafd5cb542c4ee1da654386ac4446d0e58bf444cd52c6ab099aab576b3))))
(br 143
(br 83
(k 6 10 0x4cc4093a275930315e10a4aaa67e30cb127e6a26a8981bf43ad3e192af59898a2448cf606ed1523e49f75b54a9a4a4f89d1ccd55484bb55f22744aca42c66a94bf606ad)
(br 75
(k 7 11 0x224952b4829b47ea0a7113a3555a415728305b9f9d6c31aa224aaa55577e9131cd5a44cd50952fe460ca3aa558615ab92755389bf67ea91162349d4f97627dda27c94aa64fbb55b21099aad5a284a906d84ab5aaf91722e4a54f97620aa914abb2e5aa2249ca55012521aa89202659aae5fa112b9768954a5350754abb44265e9e8aacd5194ab555b03)
(br 67
(br 129
(k 6 9 0xa52e4bb1729d0955889aae53a2e45cc04894f54afd0915989ca7572ed13d465625c8a55db540e691276520ce80cd44aca5fa12b293e47ccd5aaad)
(k 7 11 0x5f95a850af7ebc4529aabb095578a55d84e52aaf7695b211da2a64abf425592ed45846cf1769fa95272404e6a52722a73539ab55e5049e9944490b32bf44d53227f41233571fa6552b542a735398ca1b5356aab576b305d82ed4ce71b56859854cc69156aedaaf9))
(k 6 9 0x6acd5033e42b5db2109abf552bf0f96a89cacd037693540dfa95116579f2295761928b073a9a4647aec4492aaf548ab32450aee0705))))
(br 151
(br 83
(k 7 10 0x4052320264acc2760f695274e70d64ccc267132667356a5c2cc3991b0d64a021cca93e41ee661933339c355aaf09d648774041953ac986888a1a9f182c97693527c22e1a89b25ea274733d412ac939c355b03)
(br 75
(k 7 11 0x2bcdb194442763288b0c15b116a89d82aa4768ed61976464f54955b211ea6a8d51ab09568ad89be46189ad56668080f7132d91321cfc298ed44cf61ece644ee24d43bbb6ab33568a12b5770d076a1a53d437ac846a9da86c453e8085c90d50bb452b55763d488b5443935515553a88750c355b03)
(br 67
(br 171
(k 6 8 0x910b36a94b010fe3995e2bd6681ab45795a2be1a818f53b45692b0d59b244c9034355a0d58cacc90c0d4abb)
(k 7 11 0x2eceb46d3330c458a53b4ad578d52b576b31aa4d55af90c94595d3c55e264ad5dc347a85d95b29768ad405aa4c5018d8ed2b62255501324bb13aad86c0c21b232cd16425114344450daea72af9989d3b4d51aaad75844d32d51054253f59a42a51f2ad13256c35763d490bb4d514a56aee0767))
(k 7 10 0x1331012b47ab2566222444e6ad09d86b2557033ac32642848ed2b62230c2355a2a5933386abc768a56a88d56857a349f86aec466720d581aac8690d46abd5a2b459a9602046c35aaa92b43c8b3484ca6aa957609d829db2140c5d933398992748d57c359357))))
(br 83
(k 7 10 0x15b251ea6ac642a55a2b5ab110950953daa42a5d6935693b2bd930d0c98c9ea568af5995215e2bd1ac909621446aa5d657ab61b2315a549f207b5492aad8682469aa14499353d91aa956c342a55ad575c4c768ad8693d2b45688764c36528c90d21a9511a245873d2c64703)
(br 75
(k 7 11 0x2fd211aa9e8ed276ad90c64152ad3d84955b3b4f8569c4a96ac449ea424ed7e499761ec93127532521ee421ec935fced5b0d090a555a2fcbb12a55642ad2985f92b0d485870b2327a95a1ab111fb01549010bf21c9556d5e1b2327a56a1a4f6464f6330309d2ad5a4d606082ad7c8918a525475858952469aab53afd5489d9f28593b3b496a43590ea4aa4b110544dab9bb85b40ea7353dab61b13)
(br 67
(k 7 11 0xad3c458892a155aeb1863c566af13e648c98da2c7a824d5af92daa092532acdaa2831376899514ed86aec1db414466215b1b4666a4349132452aec4eab6530324a4a61a8890d818eb1fc35526bb8982ce526aa1abb858f52b481a744597681ae47abc4649770d91d9c8c8f18da162b6422b5f22b42b6475d3c42cd323e49956aee1a15aaca7b3527b191fa86c8e0757)
(k 7 10 0x11b3e486a4a326368ca54192a12b61a12364c3552bf054a561a42e72295762ec46abd5b210869ab237582561b235786a87f86ab46aaa4b32ac49854a4daabb89840c81cf66a2ee171917680c6c92a328682361aa95f919494f543563231922bd5a236a55dc86ae77)))))))))
(br 117
(br 134
(br 130
(br 139
(k 7 12 0x6aaa44cd52589728512e2bcb129e8e7293d1074595a542356227d7215f2b1069f4a84b9194ad07455091427d6225c328b28d5493d25b4710b451ab335096c9a93d9384f9cb3d5266647499a7c50b942bd1a4a90b2ba29c4938b94b89f20e8e4ce3a4ccb0cf5ca4f5231725890a8395a74928accad1d3963737)
(br 147
(k 7 9 0x2a44f4bfa8a227d0535089593ebf4ac942dcb94e842a3453576535ca7b5083049d21ae460afd3eed095a7d7221542256955889f46c4fa745fb9552c3202275520f6c14a8a9274c312ac108d5490abf728585875f2fd3ea7)
(k 7 12 0x7689ebb4f25fc6c929030975494e7799c4c4aa4a769aa5882fa6c318852a54345afc6a9deae1524ac945791aed3284e952274ef1d53c8c2e4b12de0626c8b20c9399890a564a1a490a345657260a7cb7768bf1795a63a57c8d4f2b1068e854ccced5d84e942ed30dca2e49d186a929cee898549dc186a93bc7461b9636127331825093aed4965737)))
(br 120
(k 7 10 0x28c4293e8fafc46849d3e7d5fae4538b74385ca16425189f16f1d48c999873558a742bcb18f8b1938819064b97f1f16228d7f274f89da6a91d5c76a3692cdc929623b57f271259aa222c646a79592312524aaf27e56b912b53ac42c451a7e4e8dafe8e95)
(br 95
(k 6 9 0x11b1258ac7c9290695cdc48d5248c8ea470950b944c83ba9e4608792c4d2d46df24747293f3b4d52384ab43949ba154227d5aed)
(k 7 13 0x2b48eb942be5622b2b6a8428ff3f46d0956be42ec28eaf2de2ad57c8a12e49d22e45e26ad4bcb42bca74e861b9501549723543bc4d5a44d3d05db954689c745193d7692ac312ab10c349d465b93d4bb55420c33b476d5d472b095549dc5d9626510e5192ead13f56a9d0146c8c4f89eb954225d3a21c28e2e8322e97568425635715a9713548d2a56a9d270a79191d1164394f2350cfe0719))))
(br 128
(k 7 11 0xb915e51e36a9236f911e5c9529a8b98189f2362bc37c6d532b82a948d82471b5f89fc6d92a93e64aad07d236468ca0a5f91912e5fc4c96a7a46c8d4213d5291a56c9c2965a4695a5fc7e8a46430e4f05152bf4781f542b711950443c8d42ad0da4688d5490956afe36e5)
(br 130
(br 140
(br 139
(k 7 10 0x4aac49ca8a496a6a535458836b052a192305ca36cf4ed528e50a3498de52b051a1ca7326a72a3b0316e61a5d3a8f0b10da9f528af4692a057a3672811768f7291d08d57b95aa394832669ec0c8ea5d3aa1)
(k 6 11 0x2549f10e4b838a756e25cb750b9415ea1958a9a94619db4311a4a93a5394a5ba3cb09233794e29271585daa172cdc6093a30429d429d4a8c1276422ec46b0427d4e9d818a511e5ba7453a85cb27))
(br 146
(k 7 10 0x8b9f53eb903690a9f8ba843685d1f5722a44de36f910695a728ec5d42d505d992578b8b90ae7d4bd5246c768fab94fa944f91b7c9279093722c9b9475fc6c36b04418671746d50abe562848dcac578971bc834de7a2e5db393262e95)
(k 7 13 0xc91aa5d983033e460b94355caa92ba4e872a367d3b57e304b117ee515260b267a951ca4751e4e9aa1531b4e43549d1ca8725cfa76cbc10a872edcb371023b51e6a91d3253b17a487c8b1818d54e62e673244e502bb0f64cc6d4088f272815db967aa12667689d54849d1e5b92e7d1764bbb6064e454aee2eb9)))
(br 129
(k 7 11 0x21c56a9c548e53557608d9ec55724255a9711d56b242edaaf11ca2ddda4755b1311729d3a8a8235765ba944588b4aac48b98623b1745a84508a15b9869d0971429d8b89784ab5aa14a27b1750aec45d4653b044e93d50adc25ca14e841943176aab5cb19)
(br 124
(k 6 9 0xf115abf0579062ddca28d5b3750c5c12aa95f8bf508f126615e4bcb586a16a86345d1b142d556c7c4f4ad6a9ca494538a74955223c815093756b957f13)
(k 7 11 0x464226ed5095a0bb5295aed0bb5293a56b5633170972fc56b263e08f46ddaa512e9d2b48b8ad4bb56329f0c99292547c5066e27e36bf5688e88197c8c19276902bf998bf4be471f22e48c2b67b3797c4d422943992f44d1f4ba741e4757689eadc4bafcda4ea848ba3e47d2e46d7e46c9d50ab632e5))))))
(br 129
(br 120
(br 122
(br 78
(k 6 9 0x21ab928eb32dc4368e91891d1c40a4727599f427e1a24291d1cb388348e4327598a1c756e991214768e1ec8193a462456ea712e4394e27c9729e5e2427910d5ca1c59ac68ec3)
(k 7 11 0x17622d671d0b38587d8e8bb23449d569586b2419c33a15564f88b4aae40b3474694e474794c87d4884ae1a4fc51d463a7d59851d067d4f893cac86922544ff474a82dcb637c742dcb6246472f08d908b350c7d8e96d4aca786d1d16b1))
(br 134
(br 74
(k 6 9 0x1db270978f8a1978993b4a793a7c1565cbb6ae3294f470a7b1867264a73b64f2b13f51d161dd56c9)
(k 7 13 0x2c429c659192b1725dccca712b93b0e0a8d11a04f9766d9e8c31f657051766525e5b9d45ba154212b82a34755cbb4215118284b9cc2157287458710835996e654c882acc1de5e8e992b726a0e33582ae5da12b8fa4f0527c32b254e25ca710f3f27a9a93e41455cd65727033cae6a0ceb1328b13ad1d869d))
(k 7 12 0xa10b0a75163eae44a8714ecf42751213d829f44f60a16243a766a8b5c9550ce27d7206f33cf5634f162a74abf45891d508a125408148cce9d59895589f45da667ad51674a9050c945a541565099d2a9d598a15b84ecd49aa544f83ea7d2e4d53b055cbb41634f4583cacc9ea858719)))
(br 140
(br 114
(br 86
(k 6 8 0x29c418e71714e4b96e3550929d0f4b29e43887249172acbe25d6e21d433d14e28e2e1dc84c9c46a9d564b94313)
(k 7 11 0x21a55a5451a34254a3a2e45d2a8d5188d5590d53b041aabb3051a166952267aa508b29c8786852cf50523a46c4d764f44356136c148ea1d6e1b45ba8e6f29d562ddaaa102048993c1450c4d4e49c8b1421dc7b1cd56a7599273554b0a750a1c25ce224e7b0fe4b94ca721d43055b9111028d25c93acc3292a44aad869d))
(k 7 10 0x1bca730c3554a58a2c599620cf051671353889a5c67166d561a744b8b13793123d0d5390d12e9d45844d2e9d61b04435822c48ea1ac120a2de72b0a754f270de6188d438c11aaad30d2e2b54e1d48b58853d168710ea71aac3a589d476273f14a254975ca3a14ab92c51a35425dab3f3055a12a90cc461a3c41acd3b17))
(br 130
(br 122
(k 7 11 0x10d29e95c842ad822ad625c9aa1665b9f4a74ec74235da43a9e53c8c4584ec4d2325cea13a9a94a76c853e2aca71824ec8cb78e8ab435932f1820d5a8ac45996e9d3e89d2e452841a74855594310b0d4fb05da27440b0455a7c4a8fac953c9c11a8ea3d6252827e7a7d475aa27c46a3a8b5c83b53eb913576a7a8ea3d8250435566830fa59893a0c97a1a7c5bc753b17)
(br 134
(k 7 10 0x4bca9a8eb593d97a564f51d93a9c5493a24f51524ca9584a9be7b3314e4b9234465e2749eaa64ec3246958c10ca9d083a2a432b17260cf63e2743e92ac913a44dcaa10fa9797820e8a888c10b738a76432b17260cf64eed)
(br 137
(k 6 9 0x19c52aec0ded55493a52b949589d9c9927287c92e3792755b967a951aa4e5ca76939424a3c6c3e94ee525eeda48355f2671dabb1566a976e59ea844b9398e8975d9415244d5494ecac4baeddab9)
(k 7 11 0x55547324e50ed3394f2b0bb3690a274b72edca1868f1869d0ceab768d5043add3ae51161c53aedaaa8419d665b9ca3942ed3efd5286a92ee51cafd548e560836bb45ba9a12eb72eec22ddaae550858982831566092e9f06f53a4e6a837aa5862a6a760b952b3d04fa2cc39a825d764f9f4234975d8a54fa2cc39e88b12e505123067a25c9db0a0c3044e92f354487ea2cc19ea7cb093a60caddab9))))
(br 100
(br 122
(k 7 10 0x4bd2745c9aa041f54a5b91314b525faa511376a55662555b2914189a3a1b4ad18272c7532224ad2554e2552709594a3a93c4ddaab0b73a9131665bcbcfa4681eca74b9832f28d5a10e3a8b345c8d2b0d)
(br 134
(k 7 11 0x28ca713548d4e9d226ad2661f65e21ca2c243396e43843cbd29b0ccca73291310e89cfc998aaddd324cc21d1399d7ec284cbcee0ab3ba648b29c53a54a32ab1395b94a3a5e24ea30a15588b5bd7d23958729f48d15f5ba74ee0873f916a10b745a645584bec35f5ba74ca2be91a2c95aad2a07797d1497a273510f2310e274978988321c8d1d5475513a25c9199c9d3aa555aed)
(k 7 11 0x112871432f2545993a558b721d421172912eab4a92f4844ea555aed252fd13a4c63a13b390a75593a15659d047bb0aab357e894aac8e9292ac9daaa844a84492aa38d93a2c29555cc4b289d4a6aa2743aa5cb39a9294aab5db1323aa094593855a9455ab66b01)))
(br 145
(br 122
(k 7 11 0x8596e56ca40fa875696e61a74295765b87d59c90d3d5556b54504529aece22c81aaae45d96e5c927053b3a1d5a538a761c3429576146a73555a08b35aaa86a5d721724ed9d3114e51ca761c35628d167202976189717d4e5b86f3b4a759c59a634f0f25892ac3a396f15ad5404b3bb41e4c13589533a9e4eab)
(br 128
(k 6 8 0xa52b50d3543c88130c8b43ae461aac5288b5494e3c85ca950e2b5468d26a9e89ea863611aad13284a861a294a7a4e46ab449d665ba85aa53c4bd5b092c6a793d93a6454b0d56e5)
(k 7 11 0x8321c989129e95a9714e2756621c9d5685851633a1c8e95a975c87925556ed12e448ab12a97b089d2e44ea9e9516e4697255a266211a87568c31aa39586971564592e2550e53a367afd1624188d5d88d29d5a2cc53956c112ab912f5992f49d760cb1d0cf2b61a844388d4aab5da2dc12a6561aa41dc25d2a51b0d528d1494f4ca4aaac43a563b499574d59ea84b18959392f2848d43ab5cb0d)))
(k 7 12 0xb756b5449d474a93151d2756bf458485509724a848acc1845933a555aed13d06f4bab5aa29442a84608f2b9242ad15a19ece19d429576c7c44c2b6274749dfa4bd1b0799ec9dcb011628e9439087f3043b4b2790852351e2c837a3cda2449d598ed4a99e2612ca530c44d4aa7226b7978274f2328da1b4bf351ca36a9472adc5ba9c3064289bb64ef5))))))
(br 122
(br 147
(k 7 12 0x324b10a5928fb051e26487d82a542060a23c56a548164c5c4a89f3e9053262e48c1825195f499785597651d9d131024f94936afec2c94cc3455855b2523978972b452aec4e52d4caae26e504e9f5061f4997895611ea5146ad22e3ea545d95e51a6592b3)
(br 139
(k 7 10 0x4fc398729cd0733267051154a8a5598ab9cd5ac910210a64a3c96a067ebf1063789b90637a3b338289ba8d0564abc82a5a11e568815fa8c96c4c72b0e7e99a5cb38a58983966696a96324b5335f88d2944f94b3382847a7cb30734348f51b9592bb)
(br 159
(k 6 10 0x21c899466f30c22aaf2ee1a2bcbb72c8c21a59a6458b0d5e166b15dbc41bd462bcee132a39bb245d946bf176568af254ad648bb25aad4c92d7c8b3c8c5d95b13102a372886b049792aaf2e58697)
(k 7 11 0x1e2a31662661a234f143abc0ad2bceec99984fb0496ab5f22b4c3186af72a5c2c92386896be44b6bb0d0fa50c7d8a856c94c396b95464342828d569234c94a132a364b957620ab39647d25415e77918579dcde4ad0215a9712aa32bd930d12b6096256be41dd924388757859e5a5925b0d50c7d51b966737))))
(br 120
(k 6 10 0x12e57a824ca5505152599314cb5519051ac4bb3251a27c88cac51b252a4e86511b2fcfe49d4626f2b57a5532093abe568d09f4ae6e1952b93a75870d)
(br 124
(br 130
(k 6 9 0x1aa3e87d8692d46e02a90af4cd1b92895cce1a9515e6190e1f51f4b89c92d959caa325c3558620d2b394deaf9b8899865fa8c972ec6a92a46abe2ea1)
(k 7 10 0xad1ca12b257e92b868a31475944d5a15f2b13346e4aad0ad9fa3624a61d655ed50a32be4ae550cdc4042be5e1beb2a1728978959666f256c3aca85aa2ec399ca47d096aa5c4b9624dd466f0de28d525d9564dd0d47d2f5956cb4186519378da55fa1bc8dc345661a8dc955a0a12b62e2b51b9ba8c1332d56aedaabf))
(br 126
(br 134
(k 7 10 0xe52b40ba9572c94929259389d1ca51aa4b911789946ad4bcb44d93a4a8a330d1a55cb3ccc93a7ec34bc8c5da6e2564e25caacdc4fc9e6613f27618235772d8bafc4e9762a4ad4b89ba6cad518972928ba357ec9)
(k 7 10 0x25cc90973ea6661afc5597e6483a99d462e44e94132ab52f131414b8ab5197f0127e2c41cd5b1393a0a146ad64acc25aad898a0c8d2d808952a4ad15a0de2ecdd2aab146c992b948281cb2d4bab44b52eb9898bb394ad28cbf05cce54a4ac1428dca28cbb5289720a5faecfa11242a8d5ac99283991ea319254afe0317))
(k 6 12 0x49c21c496366aa1aa3ab9390ad559aa86cfd2e5750d93c8c5288ba8d5b1927e938b5a6459d2f2512ec39784baec55c9c55b0e272d0fa61a2e5064e55d1b45c9cc9d5224f4145d4b05))))))))
(br 99
(br 121
(br 140
(br 151
(k 7 10 0x810a4a9e5aa512d5754b152ba9285762a284c596c968e2840dea196c5c5762a9087796c954a242a508f5888f52ceddb0b11d175aa22aa1628ab48c53a0499cd53a1b4af0af8acf49d05d5388ad3d162064b2d52c044e98a29c8f25c8b2929e84a9b69a316bb2552825d0291b9491b149688ac94a99767a1cc6da6a954309)
(br 139
(k 7 12 0x2c4b72cc46a94314d53944543916a112346962a71424854a254a139840d1aa521281a869e6f034a3ab74e931394d55096218a6a9da9512e9d5992d2166aa5c4ea5a72a354a8f0b92852e1da791da87528c5608d526260b1412e5f12f27359311aca13c86b23cc52850ea59e8a530642294ed58a7c224a75292a7292d2358a3149d2960209546b15010c16294b099e86ac256227446c2e42af)
(k 7 11 0xc524ae53b476c2c908d558c2429eb1982a74267a124b77a8529426f425ab03096d3d4e15652b94d584c4c8ea7a254629114aacc6995e72c54969a61855ea59289d09d72c44182c581cf5211aa5891a29497478ab15e9f135389d283130c1629495354b3d848555ca9d15e4f90e27cd6a525452c25db27)))
(br 120
(k 7 12 0xfa50cbc97b1458858c8d2a282952be4efd04fcfd2a4f4956281ee7e5787b59a559b1125e88a166680deaf4a8af93c550b7eb8c1733f8a83e549a783fcfe4aa12e50a23d4f16622ab1458989bcb1a08a3a82b192cfd2a224a1166950b12ae7e97c959a224255667ca4e8f123509f34f4bc4952a5884a9bd52255255592b4f43fd3d2550cfdaa24aa10952264aab29d8b13)
(br 105
(br 122
(k 6 10 0xa79780fa46be65ea714a274a560bb6430324e2e4a9099a1c999aeaa2265aa597c549f876a524fe2b670a59bc952a4cc7d14b2508f57bb65f0b)
(k 7 13 0x7ca5ea1045ac4b6cbd426d1f285a5e7d0d63e8f23e5433d1274fd4f438895865f2d16e2be2e49c25a472f84a162bd72e50890baa19794f2be2e2a4b12bc285565894b2f858a51274bcfab184b544fe42112af1274f9551952ab185bb41f4958b89ba561622f4b0958bcf54228495216a55c83f93e7d087298f942a8485a7e4fd232862e9558bf442c9aa7b174e89ec9c274a143abdab01))
(br 85
(br 122
(k 6 8 0x8ea2a8991396a9c85bb45298a4551353829d66a59288a8f945626a71be832f131539da24f2524eed858aa8f962a9e2737)
(br 128
(k 7 11 0x44d3d9a89f53a74a50795090944d3a0fe9d1e646d52960fe9d07fa7cb626c512d929151949d29612cd14244c9ac9d3a125a5a272d528871320fea11422fa7683136a8a5a1c4ea3a2665b136281bdaaa11119283c902a584cb4628531bd434166cfc4f444cb54a2748e89a9dd3b236a9154744ccb4409099aa758a48c53d3d50d043b86f50c945288150c259b2f)
(br 146
(k 7 11 0x12d36952d50f93ca5e4266e2bc88a2a89cfc3e62b2f96a9497927395111fa2567913f5566c266e44c7e99a49ddb0ba0a540d6a51b65e49dfa096b94d5334ff3f8984b51597b952785893a5ea513736b9497a464ac9f9966ecd84a844fe2649d374b61624e72a7f371332d888cd0f2224db2d1123c92a28495368990f29566cde12c5)
(k 7 9 0x9d294a78f94be12e51f2d54c4425ca8a9fa2826f27a91a824feab0966a543f92f5388eb945067f150852567efd3789fbf49aa46e50de3fb3612a107323a8aa5a6f1f24552d449fd321f34f4bd4e2542865a294959e93a87039cbe7a1bc7396a241f33d4c89ab05230ca66cfd3a08b2d449fe12c5))))
(br 80
(br 155
(k 7 9 0xe52c44f8decd103629136a8a5add0b020a9e731372be41f28e9bc2992a9f19b0b928919f25067e4c49fd052a6f08d9f88e9f34f3e88d539fe26fd12a5553511ea56682965e7ccf5ca19b354b47ccf58a09f5db3448cf93f87f5db15c612afd06d3e67ac525e4392ae5052d4cca95b364b09)
(br 145
(k 7 10 0x43c549ebf466c2418a6acf456d0ee58b8b10af438877c8872bd63177e8669cb2f84c943785bbf4d53c8579f2a523afd12722ab9a7b150e15e8724f1d4bc2fa4e22e8157b559b0110e2ee7e1723e51d23afdb88fd4acfcde11a8b21ca71665d94e6f979354f4849fb4f109a78d553cbc66952355665888a9aa92ac47eadcbe2ee93176599bc58a1c14d8ab7a7cfcff13)
(k 7 12 0x10b13d6299b0927a6299b1527a6a9ca15e8729f390b39eb5443b945984bd6d0efd8b81fd9b2718a15db0c54a49942392e37a9d4b2f848e549c8bb344788f72cbe17251154f64e2724e4d65c4baa5115a7b165e4750b2129294b2710952cbd9b0104552f6f3fa2e2cc3fc569e23c4b91e18b4137dc42cc97498b34388d2a46aaccde3156e7f9f872c549f966314878acd4479094fc9fa9f1537a965f13)))
(br 75
(k 7 11 0x72c944ec04425fa66866c251792a035f0951fa8eae6262dcb919aa91aab39289d1f2a535452952494d559b36033f2124262635454b36032f1ca334a50cd454e52967f1398866a64a91da42ebe4550944e7e97a964a0b79fc4c9f93d97a945993a1f53327f255481967f2513f2cc254acd8082965f15052aa4b397c2c27d2f529522a51e9882fa7567172de16e9d2a4a59f86094ea597c4deb2d)
(k 5 5 0x18b1519a62c44fd0fe1bd262c4b9458953154f13)))))))
(br 113
(br 122
(br 139
(k 7 10 0x52b044fc350b11a52a3b1309d30562485134b8b92c496a951b190c5a791e2ed3e21a24d1a16e9f13f473eac427cfaa97c92f2eb3327b1b25625d3e27d772d52c144f84b4c7471253e90a9f5491d2ec51cfa46cc42a65a2ed1af9588a70ea4b50d48839a4c858eac582bf)
(br 133
(k 6 9 0x126c11a6a50c15fac457846abc9f2c496a965e11ab911aaf12e4553969a9478ac67e6f0a596a0a2a44b65ea5698b12a493a54548f9589f57f25)
(k 7 10 0x4f9262956ed31521f54b051a682ccc51d3b6997e82c942c4bf6083e922d35286f2fc29e322c5e22c57f3f0f1478b15fd1d260def113a07d97a3d4ad309da788ecee7e975bc4c18af990852c6515a989d5b88da9413e7d58952f923a98bc44554a2a44eadcfa53b4e5f03)))
(br 126
(br 143
(k 6 10 0x5d9ec508a55ca7c2ec52be50e2551529451e7b054f92313e58a3ad31f3055b9f426b232557208391a556220a69d1cbb528a55b8a91a6a52e4954fc945884fa5d3a12e9f4a89525c4fb4c5da854b09)
(br 147
(k 5 8 0x92c2c5ba9e42e1253a84a78a50fe4aa861253c8c9294ef10fa5389314287919311272542616bf)
(br 155
(k 7 11 0x28458942bfa3a4c84a4a3e450d047cc968e9f17227c7cc14fa2827d42542b7027a3ea86831b4553f0304c4c15fd1d26284829f22863a7d5bc4c2dcfe142875f898a949511a4a84ad567ea13791d8dc8c12abf14a5551a4aabd4222a52cc4fa12319b1daaa86122c47f2bc2c5a69f10e4fafe4b0b)
(k 6 10 0x8ad05254f8a527442ac56ed323a284a580c8c29d625281be8ef111d53a4a25682bf095589722e4a12c4e22a53b23498a50978e897a0a129d5bc4c334a5509134a85889f8a94b31404fa2fe130b))))
(br 128
(k 7 12 0x5b95f2316e93a2ed30b729e4625e2f0522e54d2345c21e4696cbd4222a969bd0b08b1f5421ac2067aa123c7d37c6c4e5424cc46d0f3d3e93b1782a9442c8cc5d2e27c9314e2831b44cde85a2ea506f2bd4b235081bca750a945295317828a72169f22ea909722a898b88d86d9cc5c84c2d2645d0b4fa857ecd)
(br 120
(k 7 11 0x974ed2f22b0b14754963230de49a461f5528f91347c8fc545494e5d91d4ad5f235092f22c4ba5e7d24648d171f5c89f09f8fc544f5424f4fa8692b8fc8d2b0510d415034f92f47d0342c1f62a81a169f5c89f13746c2d5e1bc89c956ec50a11630d9189d92f0d4f8b116293898589ec47512264c598a7e063149893f2c4af86a6616cd)
(br 98
(k 7 10 0x23a9923b1723b09212af050a0d6e23a9ca855e264a516e37a8577231063c9092668ea724b2133d5087f07f8fa2e830fa9f4c8476131f2949989f8aa355e2276f08d5296f4c89f50c7c4f88f4c925529414f53950c5d7705)
(k 7 11 0x8593f1f13e5dcbc164715851ba3a3a5dc5c42d1722e6fa385da64a791926b12068d91b44c4548543c748da7cbb9789f22ca3a46998f88da074710b1d2261bc9639aee2ea109f4b89f699131773d5088ba361472d85a7c5788d4fa264b63e22e2663ebb9ea860aa5))))))
(br 129
(br 143
(br 118
(k 7 9 0x294f112b27d4ad30ab4e8ab6084fb4d4a33427da655a967a8903ab4cf6439053c4d35894f28f3d1064889b33d9c8a9662c66791b35569524613f055b96606523a9bb3aad821565b93ed314595c1425566f158c344a8f221ca54b84e9368312f3d96f2b22a60a7e0a10e5ba6c98a7de2b9)
(br 120
(k 6 11 0x48c2a4b13d8b9246b1438f90792627ca0cd3a7d1c814f9f42473d6a82ddf33d1565bcc59a10eb19372386a64254c59188d25412a9b91b34c555866cc462be53ea7)
(k 7 12 0x1433d27a29d56cd0ab8087d234b1cf542d51561763ccf420d56cd91b14a6a3a5051a4267a4d45593f4f21299a6c19d6e5591a508b72ad06132b71ed761b47d14ac10fa52c25634fcf58b0505091a9ea1e46414d309b17cce4faac4690155c8d4e44d392724fcf420e7a80c8c9a89f2ee7b0505ba0d7220e7a8094f4fb4e2efd)))
(br 151
(br 122
(k 7 10 0x3c983410f94f88d2629da0a9c8e8a52dd3e25c4aa1c9ca9437859a1ddac13a95114ab7a688b93d3ea7c1f4a4a1562549831d7cc141b48d4f54a2a4454ea4fa94b73e91b4552107b21d4ab312152addda08d1f5f29f53b4c54962a896e2a662f1)
(k 6 12 0x8eaac6ab4c3a97653c9b1773d62c14988d5315f2f10cd53853cc406f53d8d2226d7629e57233c9a61629112358aec3c4959368d5c9d44b93a78832a75a6b776c3466853b364701))
(br 139
(k 6 10 0xfd34c474de4f4f947c142869e3f4d569c05190a3a34f24758213141a7ca74e8b3474599768e9bc9a8b33e458b05063e5764f63a8f18a23d4a4f5f24dc539f33d26a2067ac560a7e0af5)
(br 147
(k 7 11 0x3b5eaab0ed29c76a1e1a808f585899424ed5b848a02a7424ed559fc7a932848b113982bd5da265091627abb56e8f0d3415da0fa538b176d44539da7934de2808d58c82de8ed30d58ebc469a623b583210812dc5069a34e72a53e8a55394d29a7d76c15ea9f)
(k 7 11 0x172245661dab92c4995da1c1eb4753d4e84858bd5daab07da0a122c5dab70ed5d8eda38ed85a3ca08b1768a125cf5466be3b476d3c3b5eb5f558cd21211a58a1ebf0d918958ab7aa32731da8c8bb2c49cb05ea87859bc76a56305368c852982484fb410c1829f285ccca89f2456a6a7162608c118321698a5242c182bb5ea9f)))))
(br 118
(br 88
(k 6 10 0x4fa54518bf1652648893cac4e6628a83c9b64ebf4f89127c8aa4e59cad2b250bf0ff3f4983b97e858e878cac78d85222629fa2a7d2553f0d0ca5284f9c50a47c59ac7250e63f9263dced2b19)
(k 7 10 0x1310ca24e9f38c344f9cb192629fbd486a324e5eaaf156b30265467d92855cac9127e1a2ac95a9212d3891f274e8873ea8deac1256449394c52a2549c9226512a27e9290a244f96647cae4a4149547c3951212240ce49cc952aaf12a23e560e61ce768972922b38c89f2bc27d2b82c9c4b515b3915accfc4ad494784fd153aa3d5e4ac9159cbdeaa5))
(br 122
(br 146
(k 6 8 0x9328cab27c166e54a926b923a968faa910e9ca564f9595781d4fac12bc9692a1f60a9f93823e571549c7d4b65ea5)
(k 7 10 0x9512a46ae44adfa44e5aa51724552d52cbc4752f49c47526a36092722a96cbc9ca56c1529f48691a5995e2545fa4d720f635a35521b48d528a3146b91828c9154aa26a51aa5fa264ad2aa912db38a5236aa4b44ab956627e1b2f37851b041ca871be5e4ad82a509ccbcde41429afd2f4faa4fb33))
(k 7 13 0x7d14689a842269959882a655e9d1190fb2d9f84cd473f49ae47289793e7d09fa3a24599524b5421f67222450afd22d50af50b964a132d58085f952d586be49593e2e50d828a146498a65aaf1050afc9584fa857f3f3ea022845092b1f848b121c4e52b52a3c9f14aaf12a57afc4f8955889f52c7e4a51c4050e4bcfc9f0935c84ace5665799472a02891464f9272b12a5c87b24c9f588a3a1c9350afe2efd))))))
(br 95
(br 117
(br 114
(br 151
(k 7 13 0x49424aa143c4c549721ec525da99a1d4230457a54255dab91164cd2776a8633050574a8496ce899ec9f09a14942c7d13768fa8724ab75091f2849f2dd5b0927a5351a09a0e73346a1cb7508c35c85ca7c0e7098da1c91a6250add5b010549dc973d8af2e4a961861c6c30cd38dd1c4091930d72971a7274f869923a2913466a61cca6a1636a10738dab50efb)
(k 7 11 0x43428309568a0c24f950a1c8287d246a12b61248e1ab720a84a1ac30609729f16e76a863208550952b715144552c308642a7e1a21cb710d2e6669f16e4fa9cc38088d8858695a8730c82a1a698a9282b961a7df72708cbed0143484b244892a424319170d568f92042ce7b84c3542879182e52e834cc408a18688dc068ed34f84bae429a8d80aa5871f))
(br 134
(br 147
(k 7 10 0xa12a48ea9cb112e3ba6410b1d25542304e35889556a1c1f4a754932123250693ba9c0d2433ba655a76adc46d52285da28c99284494ca82a7e8daa59a28f3f28f1b4ab0c2858610d3f4b453b4d5a1f4992849983ad164aad26a4cca788a55e24ed470d356cd5f651d1108150b3453a8e9582856b4c5cb0c699823bd4c5d9469f88328cf260d1dda9f)
(br 143
(k 7 12 0x14225562a388d2566e2554e2b48aa5445a5c4fc8b5689fab52aa73d8951021224299a534acfc50884a555a6312a244a1668cd56a2d0f231e284879425c62aaad6994e078ab64ae3a3a7caa94294a46147549948a96154d544dc9725a7aa17c9da12a25e02a92859ac3)
(k 6 9 0x8e8cd7c89fa56955889594f053b51a3b4cd058c25229507784ab50f230a72a499668a90a79a92392be55ab70ee768a966884a441727f92cad2a15250b344894795a5636c3)))
(br 124
(k 6 9 0x7d9239ba8454c04919861d49f97a548d8872de2638e12226116e391a1c8da7c89ade4aad09f30e3e103231324d55ab78991b16e56a2cfb47e02cd)
(br 130
(k 7 12 0x4fa542bc2bcf6648c961aa4619c69f3b88daa56f2b1722e5f6928b78cc84918b10e358d5451a845195ec39592b2dc3ba3692857d5656c354cdc3b4c98ca4a9589299b3546c7da4a8096ed35488112a50bc43e9dab90a334cc3ad9768f233210952e64a80cd53f27)
(k 6 10 0x21c3c6229f11d5b85099295c9471cd53f0110e5b92a214e34fc2424687568c3548999871b204e313e6196e48c8d9c69f282aaade7ea980b344be2627c958f92f097ab4c94a9194fc85f6ed)))))
(br 125
(br 139
(br 141
(br 73
(k 7 10 0x3d582bb1ea7289539472bd5824347aa1a8d648712559aa31161ccbb8286d4a8399b45d8e6577290166a844f893c14609f2f55dac4458fd39512434f534c4299a698e6fd069b28e5a0962bb368e524296bd52724a869ea4a9652345164341729cd821ea24a7a9b50ebb286949cdf2ad)
(k 6 12 0x1830bb57b4c2ee9e518bb57c8c214504f956b3466abc5687a9b532bb9188915356be4e61f2b11f23e5caa169a1c49d460879fd1c43aeda69f142548cd15d5e19a77075202993b90c4a95d46c3))
(br 147
(br 106
(k 6 9 0x56b946d0953952e1ccd3438a3096d34fd1c27d464350127ce561886a1da7350a769976518c32165db4d2e811865d94723)
(br 134
(k 7 12 0x42d26d317621c56a4da66d0d3438d34f925584e5618cd3d4ad39526584668ea4abf47a99a990f269a144f926adb4a5c162931267bb99252143dab464a545db962627c57ab4bb39453b2686126e513e3d926ad69cc457864b0d462c57723036a4d5a11a49932635d81eca77aa4dca2eca312ad34f8a311a9327d92c1)
(k 7 10 0xfd0bb5499260bd418c935095260b9427d462bd863d4fd2b461aa4234ad98982e539860bd457a5a2bd1ae50f560942ed0c380b3503451494a895768c92b464abdea182a72a439ab461abdcb291da3f60212eed2a5760c63dc2c69a4ca9568932eca0a8d3e34cbb30c5da7c39a4dcab9)))
(br 105
(k 7 12 0xb90814f8c15dbb486ab45d94728c914e4bb9f8bb27cad4b81ce8ea17cb54768b9252ed56c845c95a21d2a3553e2b50d15a4aae4509394a93ed59f8bb28a44e4aad2529527d82fd0574f9261faa1438ad2d68d4a50d1212b8a143ae42248d96b56622f24f92643c341b5014354281042a850eb909717c6d4f8f614ea143b567e204408816aa85f2e5)
(br 159
(br 93
(k 6 10 0xad4383d4d536a1cc7531da6a9ea15b453b50f231724359a204b9768b97a8876ac4c194ad7699a1268f11ab97ac8424c96234d521a5ca4e2657849ab50ee5)
(br 81
(k 6 10 0xc93b4cd15ee50c9768c927cc37e99a2bcc372a3c5684aa4caf192c37e89f30c6b186a724dcb0d1861fa76d253eb903bb0e8e30d4e18c811be16d5)
(k 7 14 0x1b4769ea869aa66a64a71f22b4c936a1c56993430a9245012b4de192a731856a153921acd43c8c15a58c34b93190e2c450a0456ae63e43480b554f1307b3e55a3d4cd4088095a8715af515ac9868769ea9f2bead5ca4c42ca78990e4f8cd39472a844b4e586ab4569cab94987514254bf4668a76ace42e5ea7e9aa9f0da434b920552e561a5c0c986902a7918cd3244687b4348154b9586af)))
(br 165
(k 7 10 0x57a5a7e8931ccc372d14769fa21dcab93543d9292e481395263f43d6525cb95864a53509f9ad4424d5a2e5da0575cca5357eb96d2972428692d2042fa7dda15b2d7a8c907b24ce6ad2542fa7dfa44c7329c9f07d0e6ad49a5c4993e0e6952048d2ba8caf72b047a84961aad17656bd45d8f551b565a2bc96aa43567a494d596a84439261bd2d6aab5caf9)
(k 7 12 0x404e55c8fd86c8c11afd56a02649cc7e88f2a5cac31726a992334ad39472bd65a2b456ae642a303e8daa12b4b94999212e6aab50e11ae5354729aaf90b93564631bd41655a1aa5cab4da354b90736aab512879689325c24e5a24e4ac1126439355161a6ac8dfa24a72a04394f54699a56d14609ea3d55a02bd9526ad72ae642bb))))))
(br 147
(br 79
(k 7 11 0xc62146d21a9149aec4d6768590d182436673b21b0b498e51e26aa1aa10ed39682b961a5c3e85687d96ced0b4b935449821830d488829db211da56cd682a30817a83c616ed908f53b4d52b66a204a39271b15ad5728b0c2c858a12b69a7b1762b4b12161731126978a12b616972162550276b061ad3)
(br 114
(k 7 13 0xd510d46abc94899abc738ca0a27e3babe1a046923333babd932f00f6a13f94e5dcfe260c6a169825ca631ab446e7e31a8646870a39cd8206d9fd1c4b9ab235092321a4ed236a9b49f85dc8cee27d7d5a932461426d30414245a3a5f130ad46889524ad48887508d510ecf233f8771134d14f311124891ac1399434cd2357aac2555621a8d2255e5c8a49ec8921a9712386abd52c3)
(br 134
(br 59
(k 7 10 0x192c31a65da4c3251a4c89313cd336cc45495a1928d2b55e7b15a97842e8ead4989112280a64194752568ea961a5ca38ab97b04162f518295162d54888d35602126b15d8549f45383dbd46557a343aa55924d4d51264392415e8daaa8a9a90b6ad443d9d55b23)
(k 7 13 0x4cd0b30c858bb3241a6ad324f695a68c92ac4aa4d82060a04d63faac3fa4c9792e7b1925d8974aa1c21556355013250224c7b4a93e476726228c21cdabb91864a5582630c961849a454606548b355625c4f50864a344bd32d55383f8754bb0c4688599d0aab2c6859ea11a9ac8e0226a1964699568329867f649ed52036d1d2e5590e1fd0b3da444990e42c5544f919fcd33dab430cfe51b252b3f))
(k 7 13 0x10b19aab0ab1e2a376b241e319978b99183ba8d5649616ad03392a64bf491bd4cd55846d2afd335863d491c164221655b3444c80c8c227633f94747325563251b618a30b9919ec4292aab12ec385bf434c4a64644d927b85bd67ea9))))
(br 143
(k 7 11 0x1aabb0ad4bcccc306d6a95ad313e2ad116690b1925c9572330dfa1564f89761bf4ad186cd9aaa425d3e25cc94a84595ec9768bb668872aca925e8b12e69a7d5b2110b2aea69188da1cab898bb46e0a42c56a1c5395ec3236ab66843aac9f25c4f831a1d5abb6abe44595e29c6993f91a5cf615f4b46d134cc25d424fd5a2bca125d7323438bb4cc22437cfe8e14281096d54bb4d3e1529710154abd86e5)
(br 75
(k 7 12 0x152152f5334ed9c8cd809351db213e50d568a921aaf729ec7299a0ea80c348990d69b95420539fa5489b9489a2d5a8705094748cfe1a1eb2d19a44d0d7acfd5207acfe1aa972b0c829da6aa1a4450d4588d354ad968d5849ca444ed1ca90d3d3b518d53950d1da88a1286a173f618769ca7aa0456bc48ca22d5435a69f)
(br 83
(k 7 12 0xbb34c7893f7a8f13362282aa4232c97699a4655b210cd1aaad8485dc242edab3f89be42b612234a12b444b5440956c18c8d34cc28cbb6acfe26e50bb32642215ca064b0e7ea322c5195f3310ebb918a9a4632626404e52b4898e6c999a2c649ca06554a655aaf3d82b4d55dc245195e21d7669cb5f22b4308e6951564fa15830d)
(br 67
(k 7 13 0x4ccbb1aad313e2bc9f0f691a2d5b211165d8d32ecbe080992a12b6668b13345abcd33d8d30ad4595e2b577232428dcc42b516579a6264ad5dcfcdb0d15e2ac9f5c88b2bc999ccbb5686311b91a2caf1cc3b63213f769ee1ad350b9415af1898899fc738d88dc8d5e264b1246458c64d52535522ad5d8b11396a91372a85a6f9)
(k 7 11 0x2ac17669a84ad3f946f9156e527c45848c6d3f27ec3518a921a9f5d8329225dc34649caab0e5436667b30d5e24627cab1465d8e70d60ccc4f8e561c6c2ac559aaa32f851aae260a972a8d873fa3886aa4a321aaf10d89933579ec5190d6485490aa372aac3d55228c51a36a972b0eae77)))))))
(br 113
(br 124
(br 86
(k 7 10 0x13f156a312f0b1aa7a8fda0a4a84c6c21ca38589f116870e6b78dcbc13e8b7ea1a504996a85d8b74b878a1d17530b74bcf64a097aa9fa9527b25356131f02c91a5890ebb9692d24a6ace4a91392a53e24a6ace4dea321247e5a9712d48cf622cdebb9f9252a443aee3717)
(br 106
(k 6 8 0x27c86c249e92386a03150fa2350d57c6c8d838a1a9f8f86d20246dea8d4362ebb1a625e7e117158984fb0c4c87561abe3e12f3f34e2e22c19c8b4fd0445b0c5191639c5e36a1)
(br 74
(k 7 11 0x1171158fabc0fb3d8bb4c3691a1f64b1b22614f4966e7d8d91b8bbd448e361f5090fb258584393e61c6c49616558a3a73254250e21d86af0a14393f285864fa5e3efd21629e2a8d852d86af212670a5d554757a1c4553f285864fa5e3e46c46d1595b4e2f0d)
(k 6 9 0x11729c4fe1627cb78d84fcfd1b8baa422c96aa636b1050c4eaa246a18a9158f846e1a45e02a915e47d175d89b873a3d045dc5e36a18288ac2c54c6c4fd764b4459462c3235dcfc48ec31b54c5dea8d))))
(br 122
(br 139
(br 93
(k 5 8 0xc12c46096250489cb55a8b12d49d3f4692311b2d3daa43e826496435933f3687d4ba2a9f)
(k 7 11 0x22aa915212ab12b583270b12b461aa6462b5828a8a9456362c496ab4568a78ca1453c543d8c9618c327c7b2b65aa99fa2c27d5a5484692ac98a8ad15ac960a8c9687b48c4f987474743cc044f8b0aa586c9998649e45c95a54cb44a95ac19384b66a4050d91ab41f5925197256a4c64b0cb70ad8092d86a7e7e97))
(k 6 11 0x1238983eadcc30fa0faa79783da5e7d5b89c9927d61c4c4c491993154c89761c2e7ea911d2ec3eab6272122a07ba4a9cb79fa1621c1d4c94c9524fb0e360c9aea649194997a9e4f0d))
(br 126
(br 134
(k 6 9 0xa726aab2dc454975552a51d52c31524aa9a43c8c254234953faa4a39b411a3ad1d529761c2c116879185baa4589569510e9f928266874ac8e122c445a845baa45088d20c750eb47548a14fa5d871f)
(k 7 8 0x2ac5789369c2c2accf1f1868891185c9c859472dc2b51692987358fa7c5ba368592d1871b2230b9394748c99adc5bb0c4584ba5587358f861c4d1b23e8091b4069a1fc972ae6f2313e0fa4a8ea9761c2e7ea9))
(br 128
(k 7 11 0x46c569272173f66aa49187b99a2a039a85aa66b0e362aca728425d86a90919dd3248d42d510b48cf61ed6ead93c3412e8b34e66284a98d825d1a9f20a4354e51a64518794fd2e214974f88730c4d4f67346c9aa471545a85aa27c4150222a714e49fb544f90e8545a8445a7e8daa59a25c4292ed327e8d88d495a6a92b646e624c464c354f21b139f935494d591a2d5b17)
(k 7 10 0x254a93344f91f5088f92f9ec552b0512f42c939ec979f93b13e494a764cbd0b8a861c9c50cc413f1f9aa3a1327729e5e12e9985cfd9a4fc4f88da1d173126625e7b2564b270b73d8b727e9f4bc7d5b0d)))))
(br 124
(k 5 6 0xa17ec34495fa22b1786a5425c4ccdd52f5095469173e8f54055e24a7d2029910e4bc5d42d5)
(k 7 10 0x13ead3544f96224e9356c342c4939b93e10e4fa4b37868ad14221e1a9f1398fa4a304974561a958bbf427cfa11d4b4ea77096974c837aa437926ad10237a7e1af514224aa12048f15a45656f14a8465428108525e3ef14f824a7d5d87d4f89f4aac43a90a4a9334fc8ba6f1524a42c9d3ea10518694bc9d2649d1a25d2a0614b983274fab61aed)))))
(br 91
(br 129
(br 143
(br 130
(br 114
(k 7 13 0xe349292a913d26c5992e65a4a6408b2c2abb0d2e714ec64356821ab630ce92247090da768fa4e9ab414d8851b49aa5c76a12b33e5151da2cd3b41b08fd3543c8a74e8ed425410edb09ecdb4d036a66821326db09ab152a3231639b87d6abe67a1b49d1c48ea828513b6122ed58ca842762e6184bbb4c3a483e93ab31da9ea945853d2ea5e82b9)
(k 7 12 0x71c353d13a62a9c356a24753d4eccc5cd045294d47484cf54225699d344dc33a6c9f4489f2ecb0cad32cd0972849971c7413ec3449321aac3b1836a8423cab176c28908327cfa9984cf58af909f52899a2e9f4e93330c8e98630cbb49117418f95d8a51f53f3d5094945cc35cbf42c64ae124ed24534db3d508a1166b113e59a4e9d86897274959068b0fe3c93a13a894ba7d72ed))
(br 102
(k 6 9 0x5386f1ce662b6121530110a3e4da59ab68276aac9188e995662449d11d3290aa78c91927441a65121224eccd8a246475f2a723a6accc8ed055af1)
(br 88
(k 6 10 0x13327b177e8a5455da8c91d3f4619b49d136bb10e7f91a8407356c5dfa454b08a59ea8442c340cb355987352ab5dad31fa09159d155a1b456acdda4cdaaf1)
(br 60
(br 118
(k 5 9 0x2564e992090a7da6a544cc41b4974c93b0d0a59e94b1e3554353d4f89bcc54172a84559e2b9)
(k 7 10 0x1f33d1f27d0f14ea9a187193c42ee4678be67ac529a14a5d542f99eb54405194e8c54069a0d57c839be612a117284b4c4e89d3889d294ba1869d6ac667ae50a77889e92f99bc58a6a90927b2312b4f6132f72c3412353c3461cc53a1f4a9c054a1867c92372cc49ac4d42137231cac313a44c5d72246d51f21cb1730daaa114e34c43c8e2e61a748b88bae4a191839a271769a967afd))
(br 67
(br 114
(k 6 9 0x9d1411767ab921a5c8994eab44889d2b44e8d556cf52f192826a91722aed27a56c265e3f439ab43fcf5f213aad4f64612e6ac743794f3d8ca845092f868974d91d27632c9)
(k 7 12 0x91bc43693d7ca942cc6d799f22ccf927a5553d4599de228a97a3af186ab45688b5c856903550da654e8a755819e668bbe4c3508ad15a4eccde208b4d9129d09ad4d16ad64bf40db415585ca7451566ad7884ec34a122445ab592ed212a0917505428c8a12b5e2d5))
(k 7 11 0x56cf50d22efd15aed0ed568eda0aac1ab177e850516ad76b4c22c894e88b56a2a62b24869da629336abc47295618a6abe4ed509412e50d27a86ab421a6d509353955aed6988abb4628a6d861ae5648c5354ed788d346476b246a9daf1908ad1233d1fa768bb9ea3c17256bb682ab09ec5dfa284506c2afab5dad30e38ab246293d6abc6265d))))))
(br 151
(br 122
(br 100
(k 6 11 0x970ba8b10d2cd0e2cc53aba7d2ea441b69a07798a1471b163a4c5da116c52deacb961a1fd1b0e38eb4ce53ea64208918c3a6c14faa908b9f89722d0e2649725286a2cbaad)
(k 7 11 0xe52750f55504396aa027c8d3b55538e5166989329da0aac539da274ad14a4c93a56c4c3b54a3b53a4ca1eaa394b90fa56c84295f28ac4e82d31f22e4b10faa90ed69916a52c899274a525d233a8b1236a52a4619fc9ea2c4ea5c1f5524e94ad34fc144c9229ea9a13f314e89925c48c974c94e912629f86898a644c58653aa42a586d58e834d41a38fe8b21a1fd432a6629902fc36de54a9d5af1))
(br 134
(br 120
(k 7 12 0xa12148e91d3883a93f5532432c767e474c99189f3243b936719d6629d136388ca264a726e4626662cd0791929d5389f325862267b1769745b14215da2625f1b4215da7b0a28bb78990f6ed12e8ba184597552ad)
(br 118
(k 7 9 0x989b43aacc4dc544b90ee513a598e54bc14958e24fcca414655885dd853d0db2b085ac90ee5508aa9ec3facc5da5d5ad312e394fa3683ed343a9ca36d85221d4598da12f49729f5320ca57cef3f0fb314e8771fc59a2c3aa5d5ac9)
(k 7 11 0x1328488ac25424b9090ee9903ed767a2ed5a97212938ad43a86461422cd3a56a9c9e95b096989d06f998863fa64275864c994a687d4e94d4c8274973a9f50e5353113b292ed8429d22458734c89d265872b648a92744b95523d664cd3d91d260ae5)))
(br 128
(k 6 9 0x15a4eb544f4ba4e83fc6d5ae50918ab344e8e55c91d4f4796a8a094ecd13a9e95ae555856a9a8eb14d527a4f50ee550c8c51535568812758ac9)
(br 113
(k 6 8 0x13ec927a98bc44dd4269c548a8ad559a6d515613a3bc759278b140fa4b2741e54a4ecf5422747d5c86d1364c89b9e9e4759fc75a758b05)
(k 7 12 0x9e99b154744551d62b2427a9d0fed55088f25c9d1fd3d13ad562973051aa1fd5a354cd314a09aaad558d5698a10b25db160af90fe36a2a0ea5da843aae60a27436a849aab5922241d4fe4dd6136a8494966ad69bb42166214e4f3e4eb2a6aa2aaad66809ead3ad55da4f60a1225da3ca12b5aa2744888b56cf58af1)))))
(br 139
(br 79
(k 5 8 0x3953a71b4c90b241f5d649deb0518a13b3d354f25891d1b49d0858e8d53693aeb8299b19)
(br 71
(k 6 9 0xed3f46a9ea35459916c58e85094b3d7283a91672a5d3a66c644dd76718bb06d5094a4eb963220d1d2edeb05)
(k 7 10 0x3d438e7a4e53d808a9324977a9f434d5a334d580a327aacc7589789b149e93d80862c74d51aae58c9371db291fb350fd9b9ab3d89a842ce7a7a838e26f50b92b4c59eb96320d593cf4b113a8ca1c768e36ac4da61ea871fa6288138deb1364838e267b081274e553a1c9e83da3ae507b729ab3d8c869b56265f0d59e9624650e26afd38cd5899bd433f)))
(br 79
(k 6 11 0x13a729ab0d46412f5b4dde231592275a61ab0d3cc841db0d78a32b10a718653c35e2cd12e20c97a38993b495b0ebe294afbae3234c4c825cfa3376d7deb05)
(br 71
(k 7 12 0xfd1870d15353848bb4e31aa7299b013d682ab0e5798c5334e55386a9ca9761c647a83149d336d6913cd4e46448c3479cdc4e98a6aa5d861473bc35daf121a23a9914aa77a83d87d176828ecf5ca425aa1ca50c34f576b4c7690d464fe232e5538d52c576176419a70d466de21a504b17aa6472a9ca0962eda38f526a58a65090f5a0962ed07aa663a3acb3589ab6b2127b0f2508396335b4bb0ebf05)
(br 63
(br 159
(k 6 10 0x10d2323b4a7558a7788d55090d3b44c942e5186c5354f33d1da508ed4b8ed55c4c598ed15aa78693535542b1086a9cca3b4a726556cd)
(k 7 10 0x1113cd3aeb2cc79cdc414b1508894ca0c29e322744153a6695b09598e51ea993b662ab032a029d61a120f54ebc4618f6c5538394ee2c55b0d282f54cc8c828ab07d91a744e98a56a5c4153d72a861221a97285da032c35e264a7413a6586a3297619050f5919923d60ac51caa10f5aa8f24b8791caa175c35335f))
(k 6 10 0x13a4c9dc975bc84b8c6991333556918ad156cd27485294f527ae543a9c5d9c6538849ec5d94e879e94112e55d1e2648c53aad9a5f)))))))
(br 117
(br 139
(br 130
(br 134
(k 6 9 0x1172b27b1d1524cb94514ea1c7458e91338d7630dca8f25618a4ecce3a11f4b4cdca4cd76af0d53b4ea0eaa96687925c3c8de4bd6c2c67aed3e871119939caa1428cd2143ca5cb0a9238b4d3a9f)
(br 140
(k 6 10 0x9f2944f91232a7427d6238d4a394c94ea3c4e49f5291d11238a7d3ab3040abdaa428da768c94e827d0b3372a841ed1e71a7a2863a668b0b253ac5)
(k 7 9 0x11d1b49d13eb904b9f53e27c9d13ed550cf4439424c91e4e84e5033d4bb145293a275aa3544e9ab3d50847cac3ece5723545c9aa6f1424ba3c9ea6e71cbd8b130e32e53e354e31aaaf2984b65664d3c479726a9c69fad8c92ec4fb8e5e294a12e45ca7ddb25)))
(br 124
(k 7 10 0x71cf456c945d95b0d14a38d5b2d26e9688f1764fb8e7a21a8d8e725568ad4342ecf257cf44792e578af9ecdd8a2b42b52ba5c342a67e3c8811032357cf448a5e436972d6a83593f23de73748dcaa1039a85ca09f3ec94a924a96a1a27c7293f4b9ea85aad3)
(k 7 11 0x1724fb4c56b245294b3953a2bc9f56c645698a34cc9284d53162618b2d2b431656569caa10e55095ad386850a1413f0d42a74a513a2c61aad13a5692f0e23695b3d50b94528894e89756b542153a4f5422b456acc4e91ee54bb163309)))
(br 147
(br 130
(k 7 10 0xc95993f2518a1a6b327d3b010b94f89f6984ea7e33210792751e14e61a74fe2029d11ed3548a10b3232c3af9e45894a6a87d4653ad34fcac27ca194e61a3c5c8e2b34e89d3b542294994f48d939584855c9f4618c3216fe29cc34ccf69d80b945989761a46226a730c53acd2baf8959a62c566a7162993b45092ec3478c30da3e90aa11da4ec8cd7e6679232970853e95229c7d58b4d3f0d)
(k 7 15 0x15290ab5e227da7251cb190ee2c2b126aa730c53986c50194feb31dc8f6194ecd3b5221da538c33b443a9cfe21cb129ced30d1e9d11e4b8b1274a732b363a3b41fc7b488771fd32768d348ca953cfd5a27aed334215da539a6ad4fc34869ca4f52f2d90d25ee59184d65ab309f96c349e91997b952e16644d52ad3159213ea715289ab42b49d9eb95a701))
(br 128
(k 7 11 0x1f32d06f8cb949a866c6df2728f93954214af939472a84b64d462cac71be459b94df050ad598ad54b242752d5caa654d667ca5c9ea3a56895c153a6691b25a56b8df22841fd431b12d2b52eb91524ba75cb23)
(br 130
(k 6 10 0x13d27cf911b5098b2b1921a68f2853e284334de45a944fa75662945c8e21da744e8de76a85cb1906aaedf32507d2e4a19591d0a1274ff2b1494b98ac9598c514a47542590a52658a50aedf313)
(k 7 11 0xe55095b23142285aa628a17295b2519a6295a47492ab49e8e346e3a9bb1456b55424f51d27ac53345563a92ab5e214a50b55a7131a6314f264895a7a568e647b954215a970d556b4c56b246a98a56be62622a9f1aa6294a4e8399aad325d5ab313a12e9d6295a27b1b50b963309)))))
(br 121
(br 139
(br 105
(k 6 11 0x142e50e622c9772ab4a50817e9ca9d14af90e65c8ed8c850972e515e4f8737ca949d9e9e43e4ca5ca3280a1c569728ca3f210b97e9f2b1)
(br 100
(k 6 9 0x1c69747c5d8ed3952e8f18a7a9128a8ad4babc11e4ea2d8a7a87323c9f8a980a75fa1eafd72d042a49d458f52327ab952e31472a755ec3)
(k 7 12 0x8b15a52abc6695a718e53d53a5c8e53d489a8a6513d5295ae37c871cc430cf9329c644c944c5c64fe2621d131caf98fab40d6a52b5f223e26f59687a9ca9d0b94fa944b5093967a90a26ad8ca5c0e58cd2c528ad2756640835a953e11e6b23a7ca049f72cf426f3f47dfa76c4d2e27c39a04629ca769e4b10f93791f135d8fd3b47e9ca1cc817ca1c7cac55ea1)))
(br 143
(k 7 13 0x8aacc7924e8709298a76bc67f13056aa52b91856acde2cd0a57699a1672527d5b21394294f25899a49c4b8c93c5173f2c455b35520cd1492b63b137692d61a5c789564bc9d6672bf44fc56ace264b44ed044e95ab313350552ab66c044054a455016695a13d71c541fe7f13508cd2b45299a56ccc4558a66abd5633422e7e92ab49288b2bca18ab15e2f9)
(k 7 12 0x8a8ed8c9e4b13342b5e28cc84078cfd5b2533622808509925587d4ba3c15a7acfd2e509fe26a91091e25593f25568ad22b0111256c959a13b3d484173419fc4dea285014648093584890c4484aac88a26f192ab4559e2222f19289d24aab80b34668ab848cd8084e95aab89b142ae26f53facc3f93e69992314ad558c51a655ab622284ab2e62a7a87693a56c242b5673d48632e5)))
(br 139
(k 7 11 0x2ec44d524fa5c25c9d6ac6427d2e8a8a956b2417d139f93e8a91327d5a09ecfd3a8127daad303ea753e2957669891a74a58dc1464841552c98d84fc144fb257614b2d11347c9c47496aa6273f4bbd42a60a294c51aa6291313d314de8752c15764fc6291386862ccc5298b3f9e9332273f4255b230a16a83e9433d529212133d56cb4528a506d27e7ac599c152e1433d4144f4fa262895492f50b55a6f9)
(br 143
(br 124
(k 7 11 0x18684a84415122367d15ec350b5413e973e813eaf25ebb8acf41f67a82a132d3f542a503693f1523b095089722a84abd567885d8a12248157cac212a1578a10fe995d98c0da895786f5d86d2667d4ba7e0ac51e24b454e4af186892bc4ab0672a67e97898ab10d495214f67e4fa5e12ad)
(k 6 9 0x2a42b64a27cad4cc344e84b9e2285a6791e2435a6b1172929860feb995c153e4148996282ccc25e2658a0b251421432b82b0d52fd))
(k 7 11 0x9f1762b5a61924fa2a62b0e370d1150c947cfd520a927de22a592c38dbd42a57641464aa461c363701099c14f15d8a515250b55a61e2ad184355423d5a67d0c5829e269a6636f9042c8c53cd53a22691a85fa14e9d315e2265ea1e2b126469a469d3b853ab43265e061cd53b0d89c0434cc94a44fcbe3c4ff23047cfda72f89bd426e91a84504c39fa5cab89bf55327))))))
(br 87
(br 139
(br 125
(br 114
(br 67
(br 165
(k 6 10 0xa513d52be4528817ca0c53a8c1b495274a53594e29576d31012266a0ba816288909d8cbad92c30a6398ae2e4892b4a55d94ef3)
(k 7 12 0x3f4529414f5fa970fd4b9f2528f92e523458a551ce42b4a541919314b979aeca78892842769f195289d15ca714abb9882267aa57cb4c47d2e5da4225c41aee8a247454a491cdc2cd4e72eb0d35389d858f334cc227a29bcc4eb0c35b4d2e059a9b4d1f0b9465a651c2c5189d69a9e720ca47972f314a5cb4d773f1731935b6190b27e98dada69189fa46bb42de727))
(br 81
(k 6 10 0x27e9f30c081224a5c195d3e61d2c7c8ad5289d2348c8d33ba053e618952e4254ee236328137ce473)
(br 74
(k 6 10 0x1410ae8d9190b232814a50d2e5a66f08f9ea4a464f942d4a2628cd147aca51af310647c8308cd15294093a5b7990d13b1f69a7c434ea418869d4ca4690d21a65183191828d4088fa5c8fa0e46c3)
(br 130
(k 6 11 0x1fab0a947ea74399d67ca46a11235093d13d9ca854a07b30d125d1d6919c5394ec64469234ec0411ac19396196c34b9)
(k 7 11 0x730de434a53db4c2366213a949dc7aa7a8f9f8ad3d48f23423e327aa965af31924093a275ea3241dd1a32d661ac3013b19529eda627486b258614b2314ad306f28440a0d4a2744ea95a67b27c27e7ecd5234e840cfceb22592c39e9ac2e4c913e96b15120c99ea24f54c93d3d54a2e4a51f232a655a13e893d4650d25cd04272816193f191314f512c94e8f50ad9884bd5e322b49d7ad151b21)))))
(br 121
(br 126
(k 7 11 0x1946d5cab44fdea56832a0512a5093cd4f54e927528a2ab43d5029d14e102895da950f3d172928a57aac4032d655b9fca5ea4a6924fe4a28aa555c13a978fcfc1cd4f279ea544fe4a0ca4f512a524a2367a952b68acd)
(br 150
(k 7 11 0x792c54a053d2d0ea527512252a549542ed27a5095a23c8192b34938b3a593a26b2f10f4b40840d2c4eb3622c51522a42a6c22cc77164baa52b652314acac21f2a742d0ea54085393f85a951e4bd211da9f0a72667a8112358aa41e4ae3d95215ca740d2d3af5)
(k 7 11 0x4a902a74052509ca4a81a2b344689526ab94a55a4c5194e84092b299ebd4204b992a324f4f527c9594bb40de9f5c935494468cb4566819a64cf68a8913aad047cc6a694a55da3045d2946d12952bb40b25d1c6525ca8a8d25227c8d5cab44c5232b931538734fc4c9da5287b20d034bada75eb21)))
(br 128
(br 126
(k 6 11 0xa2a6aad081a2a36a511b4386193e16191c9d0f354e91a29c3995c4f9aca29238da1d4b3d04fcd53a46886ab49d3a84fc9d4aa30872064a30cb3a28204a127a7959d154acd)
(k 7 10 0x12f4e95a92b141ec9f5291a102b3132a50a79ec8d3b05091c14978a7b0cd53a1924891b614958a1ec59a1c2cd0ebb56c3429461a068a24a8186b345190e628b3176ad28a2ce5ec586891a3491a7491a960a23459a46871124692540b0d9b1b))
(br 156
(br 86
(k 6 10 0x15d1b27cb3464f909f995193e50e2854acd11b7cc94378992b8a3469213d83a85da174532a1d661d48d4f8a51731914a2e5d68d4abb4529230e6b34382bacca55199a216972cc9f29438a352afd)
(br 98
(k 6 8 0x12d0ca648256467146cf49e92d2357225a9acfd234ec6429d0229451a35822ee4625436a0440a35d7051025090508340cf51af9)
(k 7 12 0x8127a4f4daa10194d68327e7a950a79e8758bb91cf5425c8eb48e328d1722e450cf453c65664f51991a744144682ba1c4f9acb152cf54227c8d5c9491863bc944b89f5989f54d4a91cf52afd0a9a054a4e89f13e9d08182a3572234a4a4a65075c169298d3c419224f832a0c9f58cf427d3a5cc652aed0fd4f5410a79ea347ea7a929952a2ec40925328bb9ebf5421668f27632cd)))
(br 100
(k 7 13 0x27aa2b1456a8a224ad92bb47693b0508727cd652c10236cf5ea13a224da40cf60a1673d4c61b6f2b90513146bd44f8c146c3450bb5771b12576859a1c9f7a8c30ee9f0c3ad9668786899284c52948ca760b270897684fcd48dc955a29488a3446ab44fa758b2115a4954a1cc29e92a08adacc9d464946191a65246f511a22cae2253ea59e827e7a8924652a860afd)
(br 93
(br 184
(k 7 11 0x8d204314f22259a3d5321f2a51ea3c93d4de0a66a345cac6462b456a95a66f0ca569123e42b4f5a9a94e6102c51f2ad295063b4a56985c922c518a7a8f5464fd32a942461a4650d32ab566870c5598ed295a69f)
(k 7 10 0x47a648d11b448ad4c8ad15aa5698a2be43d4ad7ca643d6528da34388ca86ac6466f14a3e47aa96a61f2c52b431502a54187cc6d0d0f962a0646295a623244922c519a54dfa49511628ed7aa948da1a399194850d32ab566870a510ec5598ed2367ea95a69f))
(br 86
(k 7 11 0xf5242ed237351199389a9729f1947aa36420def52348727e5b6b1ea4451932869a7c874e8f55ccfc9092d9b87cb346f27c9092d7a99a578da948fa5a9a8a0cd52a49d4666838943352542864e871464aa348da967afd)
(k 7 11 0x9fcf52716f88cb46098a468b0cd53a31469a3469a76221a71122262a74254a19ec6d4b05051c2e5a2e44cac29d9388d8dbd41427acb6c2256224f4a1254f58d9313d4954e89a87596d8496c4572ed14b4bd1196895234798d8b3304769e64f0d12a5c927868a124e8fa567a49deafd))))))))
(br 121
(br 140
(k 7 12 0x166ed39456e5ac51ea4758a6ac045298a23dca295ab0918a4e8c5969da7915d728ad929da354ed84a5429495768459024accd8a29450966d58085091ee50ad4eb16133d1da9982950349968ad274a512e52b56023947298a52a3c3948150847b952e9d14ad584cbc35612b10ad2568a7293176a4a11ee514a4e8b356b561321)
(br 105
(k 6 8 0x121568fd4a9644855a4acc4569da4a9723e5aaa113a27450cf42c942876ac04354813ca42588b48739ca2a2b44f91b3d4bbf52b1f)
(br 100
(k 5 10 0xe59ebf4479427e8a17690b5298a56c946293a15b452750f0111e11a813c847bf50ef5)
(k 7 12 0x23cad0ad3549d59885cbd1ef50cd2751213d19b6d6abe4234a59ebf55b1f1da355f21aa76cf5fa3b46299a72a5e42dda8f0790f33d4bdf2d592a84569025c8cd80941102f97a8ad1f29515a5292a7e9f33d0892567a56b363e3d433602b34c49ec7daa1154acf4968956abe44a8812567afd121255aa7ebd43c99b01468d53f46a8b97ec9413b3d102cd6ac054323))))
(br 117
(br 130
(br 134
(k 6 10 0x3bccc30952584a5984973cd1c46e6e4f51999a8f1d222286c2e51119e883a29594956126711ae8ac9ecaca8e634944f907610a740c4696099a2d651154cac285ca2e5aa628514ef234cd1abb)
(k 7 10 0xa11472ee5a7692f3b542a511d50b544f9429588128447aba6d3b6729512d3a840cb65612a509b672204b35d9928eb149289e3969614b3d12aed9c8a3192c52569c992b3036ce67a4e9aede1da46ce440c7447942e553823543231dab35d8953549d065529394a8974eacc2ea8411b37409724e91d6ab166719))
(br 124
(k 7 11 0x2b44f5ca8a8956a8952b64a314952b4254ee5d8a29c49ea8b61958bb56a361b231ca5288eb140c73748e4ae54092b3953948c9ea572d0eaad25a1862047959cb5239ec7daa097a3b542b64b372564adab2386a8403d974799ea85aa3561ad3)
(k 7 11 0xed3544a8b0b2452b4dcb3d1ca4e8418f6d36aab4508e5918ad1cb6164b14584ad7688e9928f12e9d6284d53a2b68b4b13a47cf423ea634e6f2f28b6172856a3a2b5cb4b2ec5692ad30e53153a4a8a556a5dab19123ab92d12a56c8c2b65a91d852e26f5948c62c749ba46e5508589aa952b5a70d)))
(k 7 10 0x4145092a808d52569586be456828e8ab35292a8090514a4952e11b599ca563e12b5986bf446d37598ad25662272a7a7458cde322844159272a2492a72952424aab63e5454924a774645d99272d844aab61aed))))
(br 143
(br 121
(br 128
(k 5 7 0x9693b351aaf90fd2b5f6354ad598c52b4d57ca1ca09f625cfb1f61fd56a99f854aae56355f2cd)
(br 136
(k 7 10 0xb308ca94c507f78ab56672a1c10f3f46a32152fd13d4bcfdf61fa4fcd47e88776859a1c4953e979ecfde29515695832cfdf625427d2ab378b3456852925aaab5a60f64fab412e9592b344f52a49444d155aed7893d27a953344953e2ab594388b53ab5f721)
(br 133
(k 7 13 0x7dbf4b13347880ca957dc9dfa22478ab65a9792d3b421df6fd1f6cd9facc3364f2b0cd1253ed0e66ab65af92321da8796b940954394afb569aa2648cb0c2949d25e322955afb7287d9a664ab64a04aa5d2792a2425d2b1913a78ab5db21)
(k 7 11 0x49d2d14a4abb497cd45693b22d2a12e93d354b2113e528b1ca5534392d9793b1669d2e55390b9414e956985caa5354ae462a4929da95a6a957882350ec518acd071a941767ad550cb46288d13f438cf3d4a84ba54254a145a1dc6284c56ac8c6a9254a853a828d62bc5f315))))
(br 125
(br 114
(br 67
(k 7 12 0x7ec141da54d4a7399856a32eb0b92b4a5286332d405672f0295772da98e61724c95a39daca53b5670b16645ac659dd64f67e4653d9c856932652e5772311225449e0a84a328911291903014e891232950e68d23280a758ac3)
(k 7 10 0x4f456a32951025cc1482852ccc4eacc2335369a5e5e7b097598d349c2ccae37a5e420d31ccaf5324eb382c2c42c42d3a255029749d06274112974ec14232ed5c93a955989d2b427513050ea465029569a7c29c84a32979781cc9744a744d4c94e91ac59090112e52d4e1019a87ba6acc9f93a260a2429741484a0a890a982cf475c652ac3))
(br 124
(k 6 10 0xa10874049f96a2444a028d0ab46d3e950da4a86d449214689f2ad099eb1452852a1d764f52a3c4ab08943aed3962852cb602cd153247292b8a9a1d0b399e2ad)
(br 144
(k 7 11 0x61a16c518654cb385b344f433c652a2542956619d2b196693b4bc295670b30d8b3901954acd59852b3616bb1da2cd8ac911a4653a1a693a949ca4a957688d27482cb44684ba4f4d4ea251927e11b11a6cf58a9f07584c6b296d4d1625a734a4aca5a75995668797892d4cd32a49392e1cd0eb3859191e3252662248759b153ead)
(br 89
(br 154
(k 7 9 0x979ec668cd4b53382a023aca28ed5cccc2b4cda9c6e5e870fd4389e8fd78c444bc652a25e5e12a629534ea5d2782a7c203274e90509f9e952957e882a5d39768829b53d13e48cb48ca0a80a758a4e59ac3)
(k 7 10 0x628ad4a99a6f016dfa76a5c928894f5fa7699d2a9f1fa3b488b14cd618fd204b918a4abc478902cd918fd3b47890140b3616870a5112529b65a13e9521d099e885a55fa25452878ce52b1976844a7c2753e97186a705d9954a14b2d628fd4aa1e0a052aec509130197a1c9c84e9d48180b0d9b49))
(k 6 10 0x2253a9749c25b534b90593a0c50893c1512415194a95ad312a3f5054e89749d8ac30f64f8ad247016693b0f6255012b4df2312ac31532c5562c53e25587357e89f15634d3ea50b97ec8e0aa9)))))
(br 117
(br 128
(k 5 7 0x4693f0d0f9246e54bcbc314ad599f24652372856c8e1a87)
(k 7 11 0x568ad76a7c15a874aa4a087569628b1618a8a395a879fa55db2312a234d562862b8c234959767ad55085051ac57881bc4a95a8799a4b2312a2469550b0e1af914a4e92a2555a8c9921ca870465668772b24274952b4629aa3555a8759a5c4853e72b4e5e12a5890f0d18a569aaf912e4a91921aad43b96461da3e52b6292b8aa842744eb15cac90c57c8c5908c527495868c52744ee329572a5d8709))
(br 113
(br 124
(br 75
(k 6 9 0x142d51fa27e7aa506d82a3a1864fcf5425294120b3313f1546b1410945c8d0b43ab4356127e933424f18689caac91b0c9da7e2a1fb4711a30a7e0a95)
(br 67
(k 7 9 0x1093f4529ab2d2a7151aa4e4a9c558a4251552aac4694227d474a8a3a5439a2aa12668d6289f2ed4b0520a43492bf52a4958a42d5af11422858a5692a2b4789fa8aa56a612a56c95093189528478ab51723)
(k 7 10 0xc396a843a93f050c52553ef11624688d1e2953793e234c510291a5556671159f8fd49441c16162944248a9bcce9523ac5558c561892a12fd142d511250a948e8a52567ac51e2ad22a999154ca353f37)))
(k 6 9 0xcd26422b2b4a95211b154fc148a8ab27d2f0d1095598651c416663c505928a161cd53e25c55c944152e48d0550b0d520c3a9a1697014d2a9f4bb4cf128e11a6f2ac66b0d2e1173343c8e1afd))
(k 6 10 0x4ba642b532f121a7292b39612fd20a4e53f4a8295254fa242333933a544aab6421214b92b1912aad869394b42b64e464ad4bc8449d2a44c15caed)))))
(br 125
(br 134
(br 145
(k 7 12 0x2048310241b0c8727a7a8c9569ec4b8c95387f5586d4381960264a0443b94f73f095234a31624a91a8355899244bb20d0e25421cb1469324a994a70fd368e525582916189109f995ca56a644be6a2188358a741650e5560a1235558a34f6770828f2993d8ad12d4065f3525f094389d314cd1ca41a5586b3)
(br 133
(k 6 10 0xe51b6b269cfc2647b21eb241592325053346190e4cd66c2b31493b4c997bd421d66768a364ab49799a3d8cd59830c7b4090c2458a5153f56d844aac6b22b4b17692141459cbd9277)
(br 97
(k 7 10 0x12e2649559d644a98a18295729da30593290ca19477ad8b30c9599947753cd45998232464accc19483b9ec4a99ab39ad7c39472cfcf64fc9f4b8956084a99b3519a81325673b27a8c8973043faccca1ca649943a8813b4c9929829150cee1da65404204ed32b942ccca3bb254f2f)
(k 7 11 0x28d331333d9832912e60a7e15a831353253a4158a4d4c9569ec519669129a276c256b4d3f3b0da1669134d3e10264d0c8098333558a71824f9351caed324ef3313e142ed325ca56b4c334adac9012b66a284a9314ad64accf72f))))
(br 114
(br 130
(k 5 9 0x13ab0ae42764701156619424a89d59897a254a2ac404ee9d91cf430d66235822ac9d2ce4719)
(br 133
(k 6 9 0x3f50914232c942e5fa80a4a172fd495e63f4ad84a1c2b54d2472d7aa122472d80864acca69de4b2f0ed1134da4852a54448ca9d24652ab6aa2b64b21)
(k 7 11 0x12909594bcd3b2529d8774e64627ca50ad94a1de73d1e611a2ad4a4edf6462953f27e77212aa96aca1667b16459a46f3b7965071304eb5d9482ed742ccba52cb6c32f2661212566669a7e7611940992949019aa75862329d2b42b6528710252a5295798a12b4556b2951555353a1ed5b2191892d34368c92e94b3d2b450549466ba2cca51e6325873f9e8a1a6a765f09)))
(br 144
(k 7 9 0x13b1623bc8c7a87776bcc4398679acc7a89d3c5da9f09d2b44ea7d8a2b4f366c24aaa622b43ce92957681dd2aed2b64b0b0834a82ad074d0834a8c94ec8cee1927b0b9a699a8710664b0d6616f42d3a9293b8cd353f05)
(br 89
(k 7 11 0x186fd19a1032d9792f3d93e4f4cd61c6412a9f21dfa10e652758a30c91a1d9b0925e10ead2aa32a55fa4c5ea1ec409e28766c2c3689f30cf34267a48c91a5e85a965a25b2f1922965b0b7a93b3cc3c421de6654ac2dfa10f233cc206128cb0d9b4909ea944fa5492b143cd0e4fa5ead186cd84897c8c586464065e7b27c3250153b0e0b35)
(k 6 11 0x10514a4e879a24a518679a66957e8f34958a3cd5b0913555a466180ca559dde6954bc799a6f50f380b36161013bc8e0aa9)))))
(br 121
(k 7 13 0x2228a9e32b22224266cc62aa9192255e24ac1a74f43a5ee51da3b5a664c86160ad599ca870f156c8476a54255e2cd888335026aacc3552a285cad332613250b312d4ca4ae585bd47286aacc7685693b4d6ac846a91597a429eb96131909d9a88ca748cb55664cd2d34c5c9aab343861aa450acd9b01)
(k 6 10 0x2b52d4c89982c04a4a1a928a4acc92b9532294b34360af509f2b52a284ad729ea284b11627725ef50f64fab61aed21a05892a50c3646fd3c5864843d5323f50161aa44c8cd4043352ef161c3616e3)))))
(br 83
(br 139
(br 125
(br 159
(br 98
(k 7 12 0x5b443ab4598bb439872d1663ac5da1d1672cf47c86321cc372cdc929ea485193d51a1199c93e8b22661a5c44e32bb968913ac235224f9928b12272a5c48d1a8993e438c6bb9ea0422cbe2b49ac04e53d8ad324eb28d0e23281244c91ea1025f8cb958640d3e9d1464f456c65d61162cd768728e5ad519a518875681bd66875d8c31ec9f938498f55851961a5dca1aa6f1222cd0ebb2b461b95d70d)
(br 76
(k 7 12 0x5d95acd09f1de629e92a2ec5db264a56bb454cc308f3e8ca56be67a1744091e7d176ed2b64a2b602e509d2b4c9989462b41f48d27586e54b88720659a3d76f513d7281950f3d5d8975682266f96aedea10ebb28e02d52025682eb0dca404c90e260b954649c875d8bb3944f9ca772b5d70d)
(br 164
(k 7 10 0x203452743049d4f8c1648a12344bc9f40a9576ed2026493e25582194c961bf44e90a2ecc92c4ca192652567a8cc345893e29576494469030311afd64bd46184abf43d90261c667230cd34f8a5286020ca7aaa444cd34391966a9576d5)
(br 32
(k 7 10 0xbb14a4ab24e524e22d0ead085378eb499862ed0f3717664901325fa27cc92edda404bb66852b0464b0dca8f0c97a9424a8509f227ddabb52a043d8c9439032cc8c9cad34f8f50fd9e90325dea253355f632e561a749ea324f89d809ca0ded328d5a0899bd12408d343a9576d5)
(br 175
(k 7 11 0x19a930ad498c959a1c24c7b7ec4c898ad39526394ad4387ab246491ae561a8c13a9f325da3261a2cc92b05fa7286f56b4c356262cd3e2b4599a6a543aec769ca4442ee22d52724f976ed18261b967a0871ee22d5568bb4e44eb349a8bb9eb545182fa7586e58c821c7b56b961aeb)
(k 7 10 0x1165d9947923456ac42249564889aed1a34cad5891315a58b4daa6f103162d32f8869aad39d8d32cdd69f14a648c90fa32a957619469a7d621171310a4ec0c31a8d5a87119356721eb034f825a35ca40d92c3))))))
(br 79
(k 7 12 0x2f84e97e960c1a597c2b4b315a4ab05fb3bb7b4c2058a20a7ab04c54e8f94387d234fd0c1224b69d61c0c468951767d2350227b0334cc37283067b032cc30502d3769311cb3d4653a274c311958b4daa1dd198686ab4d5aeb20a768a57298219c325125994a5b4e8729aa86b0c529aa4eacdd60a152983030f2b33cd7627b053b4304ad76ca44660a9d08182a32d51d6275662149560c35a727)
(br 143
(br 86
(k 6 10 0x2948d8990e3e4a5264e63e489b95aabb09d35626eb04291b29354ded30c63d9d61f2e522d0e21d3a26a5454b728a5a29bce703)
(br 140
(k 5 6 0x30cbb2969db4c6a8b35d84f502c372bac2753d6293d7299b03)
(k 7 10 0x4144148759bf43b4e5968c37ec9481897295fb0120a96b147c875a55aa798c513254902d55d8d3648609f43ea845299225d86951f2c5728e50c959982d318a3f52230461be5cb031826286a98b39488c372bac609053f4e5508204df133ac8762aeccb3d1a6395d63b5053f420ac372cf6062345865a3e67ae511afd0c6cd1fa5c56196b557689)))
(br 151
(br 147
(k 7 10 0x2ec72b0c3d90d4d4813958697050aedca4f525464ad69a946a99a969a6404f34e89eb54cd0bb6a99a52cb44066a52a751eb31da7a9356a8f32b4c94e90d6988d294ad30dcb3110543443532e52e8f327a86b95022ecf33954a1e681395da1dca289ec150d619cd92c1)
(k 7 11 0x2b4e6f3040bd5e68082ecd48172b0c395862b5013244693b3790e61b96aea310e23357898ad21e4207cbcd32529cc18ab3294f9aba1c768de528a5abc4e5abb15a3cc225aa52aecad9693127af927a8ca9452ab5cad319a1494eb260a262c976876cc5017282950ebb404608c152a62174870dea57cb967a4f5352744ea1c379da265ca7356830e62e52522a27398b25eb03))
(br 71
(br 183
(k 7 12 0x4a90272b0c8c8b148a027288d6490132464b9586a30409ca97225861ea95354cd19a52cb47994a9d59861a444a946c904a9ece61cd86e560c9c808c372c0c669da28c930819eb0dcaeb0cd355662a46aa0626264891aab33e5e6bb)
(k 7 9 0x1cb2d48443aec1cb31448e58cbac414f5395870324282a0286882c05127a9615263327023586e5ab83950f575d819e7a8cce424d824853961b95d62a4951aa66acc30cf359a7430d92c1182192c127aeb61b964f5f))
(k 6 9 0x2ccf9a8982544c17e8f344dcabb0c17e8b327a92a1ac1a5b4c0cd59d1444a32d55d86286a99d2b3d4667218a609ab3d14649c65caeb))))))
(br 117
(br 130
(k 7 12 0xe316650cace5166628409aab331656728e50e59eb54284c5408c1599cb19176e30c18e88572c36be6f25a6095f4dcc3166609bcce1863048119ab33799e7224c62a063a18a991825090362a044f51aa95d850c644652ba2a6e9ec35ca8f0378cea19e86693a19ae33791a8f0f21e53ab31163c8ed42a86321668f354e334e4a232306574b2323052d959c75f095608c13cb4e1a9f)
(br 105
(k 5 8 0x29582254f35893d14a6ac643052b0d4f852a7d5b091ca6a8d515f4aa7e1af9)
(br 80
(k 6 10 0x1cb3738e2a8e813af39eb142058b1d18ae58cc0c8e8877289eb14d52565da7f0d918e5146d596be4869da1ec6f628c58e9ca27c869da21a9562cace5b08e53b4214957698a72c65e709)
(k 7 10 0x4b41aaf98fcf43e5ab31045a2b1f27b3f7cb14569770d0bb7291662840c7456b9413b23204be478bb19d3f394dec581c64848c589a4a868c52b63e42492be43951f0d0ad848a52b5f31f968ad274234ad4749d628ad08161b15cb0318624d8a568c552c263297))))
(br 129
(br 105
(k 6 13 0x4765e4767eed09d9fbf4e515a23a9d9f98c7295a6f13a1424abb4fd396c23b4fd448a52545f44c52962739e89d132529cd5b1f1cb191ca5693b0120ae3)
(br 100
(k 6 11 0x26a82bb456bf43f49d448fd416c24149d5858a10e8b2755b1f04d646fd4ec0414a4ba344498a9d72c649786f0fa62cdcca4c4e612ab312ec540bd42b4829f5eae3)
(k 7 12 0x3e5153b4fd18ae50a7bf53a13a27ac59fa35ea4f4cd45456bb480a7afd8fc8c11a939873d6284eb0c4e91e0bf4562a35ea15c6293ac31119894a568912265197d8a8d14a62a85cb1923a23d7630cc172844a7cbb314304812753e5d8c172cf63e2edc6294c18c8bb26e37a7deb05)))
(br 121
(br 105
(k 5 8 0x3f46a962f91ca5689f528a56aa23191ab0127a56a0211a60a544aac5fb1f)
(k 7 12 0x1231aa2468ca1d8aa132464c9c22ce35287ea5b1347e462de939ac629ca769e4314e5468599ca6f52c4d4213160b94f5047a6566c506f97a944494a8d64aec1e495399094b4e38988986aa04e524a7aa329561d2c454a5394f5255922ce3327478928b37acb472a0244deac9292808e51caa514ad584c665e1fa4b5cb131fa6acce3e97))
(k 7 10 0x13349c459473f64ab414acd8c9158286f91aec6a89f56b4c2b44ac3456cb52e294d550821d1a404a152aee0a13327e1a951762ee2aa512d98a1ad569be45d852aee0a4351d30c90a5aad2ed2e13e4694a27e2abb262234ad86a2b3f0953793f33043627619f91e97c9d92f5)))))
(br 121
(br 129
(k 7 12 0x48d35246872472f2c455c54648a115646c8cd315af14a8255572334cf158858b4c58942254ae25667232467c9234a89d9abc67afd22a4853d44935214a51571550890b4c485a678a2d5a45561242ad4f4324ce3c8ab324f14e86315a6f69d9c6488d2c5e28b2ea26e78a473d7ea2aa14abb43e4f1454182818c9e24ddf33d3c9234549ebc42e983194ab1422b2f64a3214b3d1fa8cab5a6e5)
(br 124
(k 5 7 0x404971aa35646314d52b5f6354c52b5e2bb1aa2b52e4554235462c55e2eb)
(k 7 13 0x62cb4ed0bb6a9db1918a6ac042552e5dbf444daa4a869a64c956878b1421df64bb547e9013f6b22029d0a16abf6261aafd9ec9ceb598fd1faf127aab24efb34d3f3504452a732ae4e405d62c458a55a72b119768ed1e222c9f92ab6232112e9b99269899976c915ad3888284feb3304609947ea24ad2ec9996d968bb4cc94859a95ab279e85295b451669d90c65f6e5)))
(br 117
(br 97
(k 7 11 0x314a92544f9cb191cb011ca40433603195985353d3ca32c5274e581a5c2565627c8ca46958682550e27a9537a449f8193d31496b55f225681a1acd80a8484a0640ccd35512334c58c8819f2cd808894648cb553e224254c55adf284cf49a89d9dc65cafb)
(k 7 12 0x15c768bb6695af18190d354668cd4352a4ebc44e9da6abed66232354ad84a02464ad86ceda69f162226c540889ab4b15492b1aa4949fc35e2ad4a8d530481a26c512224606354ed1630d95a546a99aa9378c516256a54468f14888e9624b54546bc55a8b15a949021168d868c50494852567f0d45ab5e2f91226097604ce8a8b86a344352af156c0d0f23))
(br 125
(br 86
(k 7 11 0x1e26acfc9f8c6f940c2273f1aaf99187893a394ed39cbe067b1134cdca12331aec495e28b7c8ed1da7ea8a4e9e323202e581a1c44d2e4cdf233414acd33a5606ab1e2938871daf12ae06254a5305a69f)
(br 140
(k 7 12 0x2ed3334c45861bb4c54fc8449c93a7d3a4b4559864fa758a2c45d13e9d6a9051924e5e295295da111328c321d2a174a5a49339aa442aca5a4c0452aed9ab309f30e7a234305929d82878a1c9aa02ab26a80b0d9b0310e4b48d3b43898a9d176d54f93b1cc1758a971054ec0d86e5)
(br 68
(br 158
(k 6 9 0x21c81aac81b0c619114144152ac1698a3c16069f12782b24528a96a8f91aab3439050cea53553ebb064aed0e2cc4ee0ad313b034f93b1cc40a1282a5c2760a7cc0d86e5)
(k 7 13 0xcd849354edfa26f032ee0b4920640dfa88cc4618c334d3e648d53349f5d876b0dcb251aa4151a395054e8d5206ab7e87ca06c366c04769fa82849626ed354cd0fd529aa1db133364a1fabb82d248294a275aa66cd566186cd5489abf45dc1606202cd7c89dc1440e9a7691396cbc44e7e4164e4d50581b0dcb61))
(br 158
(k 7 11 0xa13143d90e25d035598695116415a612aed1054eb16069f0c52950e3153ebb13a529054a8bb22c9d62b2444e062ed0e2ccd312a629273e93b034f84ed667f3046297d414fa2052a970794a98b0361b949189fb0c3f5563f52761accf918a7ec0d2244c2ccf962a1d761da7e8bb22d8ab3649030c95da062edf287166609094152726a84cfd2e3e4c581b0dca65)
(k 6 9 0x10118a80cfc7ea0a3f464bb454891a4b364a42493c158ab31fa82a024158b0319af920262862942b343897a2682a5c7c98262c0d86e5)))))
(br 97
(k 7 9 0x13d47491a0ac5037a469555b344a8954b8954689127d4282bf44a88510b2b5092210aa11824ec153eed142469354153a25c286929d4a848e1a8d135476aa91a0a9d7eb244690d2542d66f4a96b86aa44ba6a76a760a12a9b994812ce979523f89b4652f0d08c96cf64485f4ba7592e5)
(br 145
(k 7 11 0x629e27f2ac6f28a4e8fd193057887e99a6289556bc4de294cd3147698a81192568ce9555d3c468bb4087891a3160b773d819d3a48acc4e94a62a05565f192314f24a8f1588a914a62a04488f156a54de18a82a047c83193c5bb7ab23e4ce9555a6c2c5166093a27afd065868b34abc522808a523476a559221a8d09966bc5762a68b0a2a2e1a8d2ac4abc55a87)
(br 85
(k 7 10 0x59c142749125566cd0ce0be9d4f992c521a8eab4405022849b2253e4a8b133452a555afd27a1961a14a4eacd422449f0f24bb24294ca20936674a89556844a7c1ec9764a544aab6a6ed14a1e501669053c58a314a0cd49e9faa5568cd475011419aab6a6f9)
(br 151
(k 7 12 0x3b476b948e9da10e8f5d93716660bb53e27c872941ed4286aec86b05cb0508b5688903ea1ab3306c244a1c4141969221c97a2a9b0db09edcac929e568892b54f0ae9b2845697ddad315a6288e9daad316623344fb148eab5f2f1)
(k 7 12 0xc5334fd394ed464a5886d647915b21255da1e5cac90c152c974e8639b8ed86c1476b0631b4c6295a415121da95314cd24e9d598fd33466b15057cbc43e60a649e214a60c1482bc4f9182ed9b92e20ae508b60bb5a753)))))))))
(br 125
(br 105
(br 86
(k 6 9 0x1d658a429313d495d649e52571622c64e4ec4a963273ad263acb12bc340af3b26b270aeeb518ed4d5623f50d2763ac652a9d2225293b3ac952c68e2c63ed5)
(br 93
(k 6 10 0xe22cc4967aa53e93d509053f5131b119768a14051972843a260a81060c14b1938b143c343b8e2414b1294fa06752a1d12d5)
(k 7 12 0x86a5451d114e446672ed3f502224792ba943c9461e54251d2a4f4a5a731f51c378aea352b5476a1a6a90143480a32d53c8a3a3e7121a9e9f447d479ea260a20b474aa7449492bf49e9024ec15128688fcf49ea74fd4352ac113d7e89e95dda20a951db194e83ec14752561a1d74712a8ca95aab1)))
(br 117
(br 86
(k 6 10 0x484ed0c1214a352a7f2511976a74485ca20e4ab914a25c40d1651a96322cc35a5e9ec0ca388b5449d2660d5331a7f0d)
(br 134
(k 5 6 0xd5182e51627b2444fd4b143535dc642468e2a448aee7e77)
(k 7 12 0x182952341b52a3e91a8f24a25459a967b1b11ab9292193614447b9ea329d0122a59ea55820e23ea4c448faa30a19e88928633035d8890da4ec6572e520661852cf5661bca4a7a92d1e0a27abb25a44ae62229659946508b3528a558cb45da349d8cb541f481a85764f44ec65622743e8a15292a4edb44e63292a4566414a113a831e488a4a8927e39696234b39cc6572ed)))
(br 93
(br 147
(k 5 6 0x40cf30e5529834318a3b51e304b38688920679a5c92a95aa91)
(br 67
(k 7 10 0x13f3e49fa94890d59f8d544844c6c24cfd4b530fa7c93f0ce319f54a1726acb4fd46d12a314a448d531452bd45cbb67ef30a5314a0b567e0faa532636b3046a7ad5809311633d3e846c65722e53d3949eb549ebf5122948f11a7eae452b55eb03)
(k 7 11 0x14a404b9518a15891912e5992d46d4aa126a52ae5da4853118252c6501206798499e73d3ca843e8dab9728a546c3f4ed428c93e91a8f14a3691ab97a87d13d819e66b2365ca8d8a03ecf60651a5c819468d2028c9ea2967a1e6f5969e5ab4f)))
(br 129
(br 143
(k 6 8 0x13d26a3e67ad5043ab66a304f99eb9413a8756a42ed1129e84ecd53db0c142e51228a9aae55a2b4b330450b0e7afd)
(br 43
(k 6 10 0x1da28c7ea828b52846672b09fb834bae449d4ab10fdc192e26e9ebf4f21e51914a3d68f414eacc3d67a7e8f53f4ed4f49e172e53f49e9fa4ebd682c1)
(br 53
(k 6 9 0x76992529113b4c94e894a5cf9116a56aab49a9da52ac43394617c52a1d1615a7ea95113b4629594858336cd52eb91124c4f922552c3)
(k 7 11 0xed1aa7295b3d0e53b4f51db595c86a93b3d56a1c5689aa75eb2109d7a92176ac47a9459385cbb4269727aa766a29444a74e59ec149a8f53b662142ed3545b5aa4eab48c8ed3f4f5aca0ab92c50e4142c67a919380f2b30fa3cbe67ad52028c8f99eb944d67af512e2553d60bf58747))))
(br 141
(k 6 11 0x2a6830b92b50e631620de9e930573182547952912b92424aab52620aa96196667127a388705764c9cc6182571f252a1f0618aa53045c8c1469925f0f264c9d26224434fd4a93a46b0586a3)
(br 147
(k 7 11 0x20c5c8c113aad1053969eb9a5a4c4d476a74d55697b52d72f320a24c49d0572c30b624e9612b0d48acc2e4c52b52e5c5826485994a8f15a96ae4a394ad5112598b12e43eb154a9d0952b49d31526106751e54a64b06822947e862b261a4eacc929da629ea254c586b0522a3)
(br 159
(k 7 11 0x296314ad1ea7288d1f58ab990a4c5c8b943bcca594b4392ab31aa4e85b4a9521ca7ad640a66d729114d58b2109329d2d72c30b9909623245ca950e1ae861e4315732121a7aac5262c54f23e8779a2c3149d2e5260b962a4d0ba790b438fd2047e9ea9d07d25d8ab9434d59d90b18a931ca6a9e48d09d60b2586a3)
(k 7 12 0x874ecc306e0af4f12dbbceedea50797e86196acc2543ea94c59e9124b55af904f498ad3f42f987411864f2bb043b582232ed5c8a507143ca55a1da2e5aa2e5ca0eac12cd8a2228756ca435566414d539572790a329e534657221d5aa596852b048ca7452b144693a445194e58a494c172ae45288794ab642112b913ab30e54491f4ab042569e1671f43ab5fa97))))))))
(br 105
(br 113
(k 5 7 0x43a02d508d448a53ec1424a7d529050854a9356ac35d6b110d518a55892a4fe02ad)
(br 117
(k 6 8 0x1aa15ad58cc24294956abe4112a525566255aa276330512a1c53a27420b3595a55821aa6f24c9ea324ae0aed588955ad5b0d)
(k 7 11 0x1ca0faa53964a16260a561af909d3052a568872c46095a5792a0216256cec40a1e1afd1312769e568892b53726250d3e4a2cc5694f59a763227eb118258a1c56c9e1aed09d3569e3b4fd4484e9ab4f9e8e53f4d556a322cc6a9668780c0c465022247d10e3ea95aa2558249c955688ca748cb5562f3)))
(br 117
(br 130
(br 134
(k 6 9 0x5c97660d5c4a8bb209ec2e4bb999dc938bb1771199c644d52d1bd625db8ca28c12ccbba39358c8b32ecb9ac89ac9d3317260cb42e65a2e53a60d2e232b)
(k 7 12 0x19aa10fa4eae427488a724453a389f572294972a4bb50cf44ad66254a112a42b2425582182955997761478c124e66ace3612e379424aacdaa2422ec97599f49c966ed5c8bb1213eae5c7250d55884693a1848d4f54ac10de76ac437992bb1da4693ab9478b12e4478c971aed4211e6a9b484bb450b342229595a756719))
(k 7 13 0x38d43091aa528e3568e3166d550be4274cd2e43567a71aecad4bc344e95a718728c14a95b3d84b242b4b1274b9768ad2e5ca6a9353344e845a955a668818e88d13a811c66688f45942a511e59c467a274568b34ea5e6ad515a2e4ad286962e4ad294a19eb9606166143534793aed0974e8c14ac34769924b852ca3b5a0c9786ab458845a955a294ad4bb561319))
(br 113
(br 75
(k 7 13 0x10901d54b3b7acb42232d3d4f91f32913d848f996a955a14b011113c94b055c8cd1930520ab961ccc1eac91eb2d56972354cd3d4f961cfc6a99a334c9809f24eca510e1ae76c97a87d0cd31512508f53ecee0abb2324545d95af5648b92ee0b03)
(k 7 11 0xd545976f90a922a9ec0df3372022c5ea11252bd546818f5294a15dc642a5f22e443a94c30b17c8f552c6d1645420c6f5c98aa503ea9562f95181ea854e54ab114ab9818528a546a1d370f914af59d9bd770510552843a2d0328d5a116a908745a0640c81a2430a9546ad27e2362a528a5518a5438428faa582aedeac9))
(br 121
(k 7 12 0x2246aab4528bb3e9aa56c943555a5d8d5988d527566f50d51ab1f4b9255d8b930c4f5fb032ee6ea1090ae4b121d4a445820c5395724453b312cc44572409354e91ac10c110e8b568e53d51a484b14e86b182e53567aa5818529e47694a871da728a53b64ea15d843a4ead14a8112956876a55669d0814e976568ad52b54768f50dad524236a9516608f54e82967b0372ae52f19)
(br 140
(k 7 12 0x56dd53f30425d869d1aa4e8c1276428297c3049d829d4355456291e94a6a2766258935828c113b3190a2c4695a23ac10a125e3a2953ab90be47ca143ab6962e4a512a5c88d47b060a1064e4d54bae436b049a89fa74d54bab45c8b96095aa50c52957656a867ae5)
(br 100
(k 6 8 0xfd4c4c51da7e862cd60b611fa4ea249a92a7eab44d4a54ec0497a2a50e6a989312bf4394898d466e25282acd02f5)
(k 7 12 0x1873d3948abb456a7afd12a5c98a2ecc52e6c22ec66a3ac51fa76ae5123e45cb044557259982871725493a60860a74d52d2b94bd3cc39e85998281182a529e6f0b92768f4108325d3b351726a89d356b614a6d12e9d609f33d172599434dc9ba87354f582ed060a3d024f4d537c75eb05)))))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 112 (by decide) [101] [] (by decide) OMA.W315FirstRed.r_bits112 OMA.W315FirstRed.b_bits112
      OMA.W315FirstRed.closed112 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
