import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1`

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

def rootR117 : Nat := 0x201000080000000000000000000000
def rootB117 : Nat := 0x20000000000000000000000001fe000000000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 108 ∨ x.val = 117 ∨ x.val ∈ ([91] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 < x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 119
(br 106
(br 120
(br 86
(br 69
(br 88
(k 6 7 0x9112f8e8a5476326d088a325b2c91e7511952459a87212985253d2ac851e4f4a6a8b19444aa831954a69ff339ec74b279)
(br 102
(k 6 9 0x4cc8e8611c6430324247521206486164721830c86c34323246521839214760689a2e8f2be7c86585a2eb32728c939465212891d0eb21649174844ccf319476e22168bcb5f259)
(br 60
(k 7 11 0x92d0c92acc4bd133691523685a232d495f211e55179298eea59090c44cda455257c8a2954218ca315433ba96436126c90a222272d14985a4a5064288d14aa22e83a1688a272d488aac4d211339edc63a59)
(k 7 12 0x11743c4cce35f0599cd12488c23a8e2154912caac2c8a9103a29ea8e964ea29caf1549b38c848aa3a0e315629034cd1e494f547447a44b22a451632b098422b59629667123a599090f28662c8cb08912caae265d0e223a7124606998a9244539c4488e243a190b3e49162824e22715983a91b45474f528e85a672f14546a1e24a8ed1d571311a474e243d1d4451348cf4b287))))
(br 83
(k 6 9 0x4387789aac628e22f4872acda9310e4e9ec45c4e84ea5a5948aae266691b44c839ff434cc9ca96a391da1c3d0e73)
(k 7 10 0x23c898bd8aa3a911629708f24e9a40e76244795581649d55c4c48e9a27479485570f12f4ee6612f3b49c0ca725246525199982ca33332990b4ce2644d56244a10a4a334b166668f39825d9a890e642cf28f12e25b4946525444f28759c5c285264751e2349b23aaa942931568f899254743a8da38d5423a6d4489354a3c8aa4a44c9b8ea850e24c44a3d9ab5)))
(br 98
(br 135
(k 6 7 0x12913b25048a764a7929a4c4f54693b211259192594c4c05994a764a0ee55a34b69229d45845a349125291a754f3d)
(k 7 11 0x8588981aaca112d85a8c235462346f24694bd626496062354d22f2d2f4508895199e173912922b7112f2f8391722e164a5170da5ec55253c845ca4539175f22e42ce74b1ea97a1617b293d9166f48e262348592d4d62e9d2f54691044d168d5795642d132268b12f8387781c9445c5d3ac9))
(br 80
(k 7 10 0xa29ea4f8731233328cde44ca9244a353a34989ea9284be0e819f3254892946443cc4f522e94c961e9d13e21697c4d2213e48c1cf99287328d3915e3ca7c1ce5e51a26918b851a454f2d11353843c4c9b5a89b98889c0e4a2cf234dc146b529d02b14bc538859c8a9ce54540953138c85768f1314689c5c9093989a9deb1d)
(br 122
(k 7 10 0x123130d66789129c9440e5e44e46476168b24224d620d26b91864c9492ca60e0b18ea2c33d3b2581b2c326265052528292c0c459473788b55c4e3a47494d3e164744fa1451d3b8eaa428e6f2ae3a4861ea513e4c61e9d8bacc48a2e08f94a445492945cde55c76261675351cab26255c8c2ce6a98c5e1ea7)
(br 68
(br 158
(k 6 9 0x6f0a7474b27c9944f8929561e22ca71be3aa90b337891458ab27d1d07343c3d4e9d1038e86b21ccd87ad41753e43cff4e91316aff223074d966c9)
(k 7 10 0x51cb54a3fd9a9f053acd9b0f16a538b535887a06cd272a2c4d1e227330669beae87c5d671d21e5749d4765e4b49d475461928d27464cb464c7626504c921e8bbe59b3125e2ae26969138e89120e81b250f28c48cbc29d4755c4d3a0cf8ec0c8bc3d9b25))
(k 7 9 0x8eaa48990e66ad443e7a8999a9d19a3351d4e96a9b27a64a3a55c66a9d3ab31621295496b3d14ecd87843a9c8111759a944cd1e5391759ac412d1e22d1759aa63a3fc5399b0f1965994f1d13d87889acca78eaa429ccd878cd26ca78ead4e319))))))
(br 134
(br 90
(br 86
(k 6 9 0xcd1ee13ca74388b0c69726d9b510c624e2624dee093319f51d23b5943a84819030e2859ce9610b46eb32d2074b438937b89caac96c8c57d3614e6d55d2e2711)
(br 135
(k 6 9 0x214870b19188789a2c43a2644ccd23a1ea1ce2409cc58a4c478cd3dd2e204b149b2c44c4b6a651cee87398899ee58c7526a1)
(br 79
(k 5 8 0x1f4f72c458b34476661e4cd0fab191a6c99898a7699c6523589eea1)
(k 7 12 0x48c9312349a844b48994639d2e624c6464c6229b19a58851a26512a6b13fc8da27114d8af4b5191474b44c99bfc15ea38cc5d4208da2f534cebea72224cdfe334b185a269b1195888cc5d0b51a26a133ce4334e240d1e2c5261f4811c52e1473f4cc22c93589023351323538236a33dd133488999b2338cc41463ccfd3d91c4440cfa1473748ceab14d849ac49fa8c81c8c9b821a067e58c65431d))))
(br 135
(br 139
(k 6 9 0x2b4589eea119a3c9297b95a538f7509ccb096110c549ae7a1e4a15899b230a160894a844fb04f20d697182799e88b2364ba848a92e795892d1e59ab3)
(br 83
(k 6 10 0x90aa491854ca6268b0e2909229301ccb342922878e8c19191310e732cc438f754a4e52a10e25c848c9e8a9c55a60898a42439137b9c490a267ba844a62691b050a50cf71263987345c4d22ab)
(k 7 11 0xa14c456943230e625c589e52624d4224d67292263dd212c438c4c89b1454ace522ac4292e8a9e4b131448556ad91846ae451131469295c9524855a710ab89a445c95ab1aea2c3c9133dd5644cf7508912267b8f73ea865228429a45133364725)))
(br 85
(k 7 13 0x38b14969119cae51d24691139888b912e7990896c4d224852d12323aeab4549422a4a18e9473dc55547899ee9b488793dc42cf2899ee91242888f748a2d5b2525a52d422267bae433d0b52d46899eea19ca3a2267b9bc898f744e72b94888a891a59e4f709196c4d5b171422231307390c8d5a45c88a2f130e645c8d22a7)
(br 80
(k 7 11 0x7b1627ba666348c96c4c4bacc29677304a5c6672a31824e4182b991a7c3c9ee89a448cc76664b47b891a5a72c11339cc662e6f1623fe4242cff207292731722f1d518a315b0b4a48eccc42a73178c9494a458d452146458a4b03306467d1460ba7328d2227c8ba7e99c76322448cc7646a7)
(k 7 10 0xc1276999338b9469f10b90ab46087928ca7489310f31109f5c98a53c844f936c1a383cc4440d172156c8c5c824537338e8669628b0fa16285c0d16795688b88bae5626704dccd631d1232533345d729f123459614844ee16b19996144445ac62ead8c9170b38ba24810408e3175ca7c99a2e9121691885a76919c511458898bab65a97)))))
(br 122
(br 100
(k 7 10 0x7cc3c58a17230a185c6466a1689ca44652985856aad298989e9237b91d58c3eba8b1622cd9a0fab18e84b942f740e0e4b41f56254def1d15a5347518cfb238791d15f2908ea850a26cab489bc3a92f4384da44b1949568b89d04488a12a4d618297c1d034383ea44a12b456aa6262a4a0ab59b250ad25e7ba84e6334509ac98bde46143451432d89830a1c3350a9f0b185a3c5899a54a2c858a196a5d6717)
(br 85
(br 135
(k 6 10 0xa1967251435909350d8a2a4c159cf456917173416286f508934784391f17598629432311d42acd4f210a19292351d16143234754f1324618a8b8981c516c529913478c511e989b54ef7)
(k 7 9 0x12256aba28450c7496942912b64a3dc8ea8cb38bc2c8e91da091d18a8e95b2145c0c94a4218250cb67222e538af21682a18e8a7141288e28b5682b51653ce422e064767341282279714a541a5856a2ca79ccb52313))
(br 80
(k 7 13 0x10344c44eb656e071d0e651a068d089c8e4242e32536524850744c7cc3c40d6240e4219d3f2be267bc76827d1454e451cdd198589d2b62687894c4c51c96ce49b899470b5792d42d2983889c648ccbc89947038ec9448d291199f95da091948e731d8991348c1cc932cd0f1d87a9ca59ee51cb13de464854115b454b6264bcf71ef2325b133992d22652e5b2b475461294bcb45891d90c3d6717)
(br 75
(k 7 9 0x1f4c50b1458a34864b1924a94a3b072320b18cab51d4589119ead92c2c91856cb5671727a48dee4ee425890b26290c8e9e50cb324ca1c7481c8e8248d0b9284c5417bc8c06558cc52dad8b185ace2f0f)
(k 7 10 0x4c429ec231445ab456a9e421ee910ad909d4cfa0c4d032c2a08ad90862d15f3172825067222ea956a0685c645c95a4c5216293115a66c84fa08790c4c4853128c8d4e144870a681c8e8227b214c4569ce2f0f)))))
(br 124
(br 86
(br 80
(k 5 6 0x92a4425a87398969cd153cad40634ed2c45536a5cbe4a7d)
(br 136
(k 7 11 0x64a1f3503265f5f25a87122ab45848aad4e10e691f56b5504eb244bc8cfa2ad4e24664cbc529432a922ab4591348c919f51757cf41f64610e791a4a59f56a21d9214b8595558d4b978599195c97a8652e26919b55725)
(k 7 10 0x21e7922e52e1e899541e49b8a9f443d2ecd21e22ecd9691343c335171515664c96c27122eaa83ec55174b9435561e44c4f61e8989ed0e2a8b45c44e832555a443e9161f438a2ca94690f29f1733d2e06d66a2d1724a19a572767a4f4827d6491729c1c6b252a2d5721)))
(br 98
(k 7 11 0x92a754d50cac1f5154d4f2143528fb5d08d98d3642257354c5ee2628d282b6c56260ab38a345593148c60ca4fb4f26225cfa21c8d25cab52d0427491a2d1aa707959c5e7b0f07d8b95645d1a509334943b92b4f4a3312569e9173bc853ac9)
(br 80
(k 7 10 0x1130af3ec8444e66578c94e86f26c48e2e9f2262162ec93ecc464a1626e64cc62e1f43e90f3187d3444d4b3ec5485a1e42c5396b151339787325dee27cc9123391472ba5c5e9216b0b43d1798cb41124dc2c58e961dd5f179692b26c898c69127c52e26c93e94b14b8bcac1574b89b253b25)
(k 7 12 0x136ab32414b8998288cac9f5a88745d9224466a350f21e4ad964dad45a92259843c450b10e516bf134db26627d13e25691c45174b9562cc2467d2cebf1145d9245c23d56a705299b5f96ace1e27c88a2e972ac9189b968cd247452232d95ad44692d5a92d4f5570f22688859c3c7bc44514cd4dc4ebe2d50e2d55625cb38bb26624b45e91722688af656b52c6ab0972762e55b264a89))))
(br 136
(br 86
(br 90
(k 6 11 0x40c2970347cd4218c615269499254bd1d8185490d6127b3514596a4b4ba1831a248e9e4aca3a6d0daa94789b0da31d2cfa8711622c6d3e8ab47c4c1367d918a5a6c8b898750da8f1f526f7)
(br 100
(k 6 9 0x55c4c299e4870e647967172261cc5522691abe8a1ef3b0e228f032ca1caea6aab8ea2c2434f1627bd76aa16444d3ba789d8bc842ba0e2bf2f48def5d9e881c864a7d)
(k 7 11 0x5e94d170e67d0e656e2a4f42aa4b2181a2c4595240c9ea1c81c844b6aa1cd179ebde1e1e445e7af791a3453e4291a3223b5b16190c0c49a167bcb4978b1a7c64589437bc8d1608b2ccbd859e48392d85a1e8707d91bde4a1ee7323cb38ba5c4892e1cd1525cf20e6597b847bdc973088f8b8711cc6d2aa9d5394f21d1311336890a7a89cd63b0311d4e48f898476ba5991bdd16ab)))
(br 92
(k 7 12 0x42d4145c26c574bd4dd5448cf5ef230f74f87d488468fa8bce43ea7e320f74fa2c4c5ef1796a5c8b92d4587bd041b4bd7bcb522ab0fa40c93468d6276599561267d2cd7b3d0ab9ec844f5163ed3d173c83ea2f3d5881e4ab459cc458de97055a2e4622c7d29d172f4ab39846a9c7d49cf5ef0f)
(br 140
(k 7 12 0xcd0b48cc925c294c9468b18ed043253b2527a27c32c766a474dab5192274f22a48ead49d978a524a8ba749a902b52a67a0719e8718ead562cb25a43e7a1c4658e95621d1328d1aa7054c94a78e853c74da494a74eacc5a9922d54e25c58b25667d)
(br 146
(k 6 11 0x559925aa6c4eacc166bd9685e9414b4da910ae966471d5592b1ee8186b91c756a1668717a79246a1bde1e1571d2759289048af53613a5e9e61e52c19cda40b2c27d7a9b5a852d3681c85927d)
(k 7 10 0x2f4592069f246971418eaac33ad423d437b8b52a43ca759617a7959c3c4d53a57d074d966c921e1ef0f17b2d4b82754ef75589ea267ba2c59c5d922ba5ea5a75136a0a471d065a4def0f136c95a88d43c19c9f4d858c74da0ce608e29b5ead49e8b2368872c4f7aeb24fb31)))))
(br 135
(k 7 9 0x4f52527a92c8434abea3cc519166a994f172629434789ca41f4a1494ce2848c9f491c945055a50ad4f22c4b32e48eab41e642c545c0c8b890d3d724858a1e456943593352192855d0c96942b398859b3459d2e330b)
(br 127
(k 7 10 0x9f2467ab9242ad3143e94e1d53e2a43ec855b190fa50c9125b395c814e5a91629172427d11ea1a2d5a97152908730d6a38b8791465798c8e8b156c8c338f227cada0c64fa1472d05899e928cc8d4ea10ce8c92d19c2c4fb1d27e624b496a7d1d50823d9a438f3412855ab5)
(br 133
(k 7 11 0x16a7d2ccc526e91a5aa10a5ad52d98858ace3222eab5c91b26e919138cabd2d24696d1d427516a6282d60f2d48d431d26222f2d5c828e5a976287d2a542910b15266e0fa459e422e428d2d4a4a4254a8646116388c36116a59a865a22c598fa2ad17211213ea8445ac632ad)
(k 7 13 0x5ca7ca0a42ad4a4196b9314ad998e659c5d1d25e2ce2e45d5a2bc6f1671729e3a4751724a48cbe5aa105092d59a5e5e29e4ce82a6a2d5b19096a853e5684f95a738b94112689cc63ab50fa504c21f6524945c94222d5b41558ad4756a2852b8c84699c5c95a5891a5aa2c5053e525222f521569e448b144643ed25253392b474ad3ca864703)))))))))
(br 136
(br 90
(br 134
(br 145
(k 7 11 0x104792c432b2c348412268abf1313893d44858a7a6565844af444a62655f844bc54f1d01457e7d53a7c2a8fa5193d43896d1caccfc5ecf53640d3d6592d182476073f4c57f0114f29f314ee362274706743cf68a13e5a0ca53a8c5750e234b13c55e9b9fb5c968c69fa7aa594b3ca260691454e7309932a2d7ead)
(br 150
(k 7 11 0x15343a4ca32a685c4c5f90b5195342e26147170a3a8d7f0b17e569af13ae8ada593c35c9f358d72b2ad4388db5d465f94742c9f2b6962b4d7899cca990ba18ad89a5c41c85a2ea1d2cf228f0742d460e35309babc2e26bb)
(k 7 13 0x42d1340c39a073b145858752662623a80cfe07251464ece71b09e9625fcfc51d434fd7f0b0bfa3c4e3a13b81afca3c4e4a0d3391468997f1d8dbc4a99538595b0afaa73d8e8bf34cd4a9cc6061af538b853ce46bcc63646d03126b1206bf9dc6481a162b62e2bc5fd1c9f226bb988cb2169b14e9f2263caec89a0685ab64b4b)))
(br 86
(br 107
(k 4 6 0x1cd033c67a872462126d4d55713)
(k 7 12 0x870a7439cc458f225f1d27629e7e97c950f03054cf42792f2f349ee93031a5c8d398aa9d463459ee1cc8b3c831a2c85869539ccab438731e4a2a132d10a1a57e2aaf93cc746b4306344c6d24af94e89332418d1324c73aabe4a98d831926872a52f05d98c7396d2c398c6bf7f9f4234859b4f21e513079369d4439ee89a659e1b4cf04f97a4c3e4e67908e9b526f706d18d2e0db1d55c4d928f))
(br 128
(br 95
(k 6 9 0x1030bd4e9cc46a8c8595911a4ea5b450f2318991c6ab1da988dc76466b04d4e6714683988551c6d7a11b4b6a63e4bd919ccae90f9a8895ec0d3b31)
(k 7 11 0x2748d1f25d99e7d2369187d439ee1038e9947d48d46bd13a9e9ee5191b274d61ee54e5f353e51e3e4fa15548e366b12f8a9fe7d5ea6c4ee1e2a6362a49d2064613b239792d27440cf4f222b1b40c81903af92f2f23a8a87d4093b23438ae98c478a9a371d274ca3ea4deecb17a27f238e94310f530e71b15f4750f0306b5e95240957239e8ab0bd4d8bd26d5723978ab15240c8d46d7))
(br 146
(br 62
(k 6 10 0x1474dd744fa04f908736952126c97c836d74f94e8519766f0bf42cea4f9774b2970940d4c4f91e1cd52325f24749f2ec91b5d022ecd713e6b92344d3612320c749f5f9cd7b45)
(k 7 10 0x24c9b21e8ea9c274ea648c98ea3c9e93b2ae3ad70bb4097a0d6c92f53623af12049a94340a7439af57e2f45ea6dae226bb212c919e64c751e710e6559766591d5f91d43cbb0f18eafc8e23a26d7aab12e64a76622f42fe3a8123af117a95a1e2f5929d3590f216bb324a988742e8278a1e64c751e89))
(br 140
(k 7 11 0x46a161b6a731177450a54796542c26d6536d4e626ba2412ea5338cb3a9ae651fe3fcda226bf2ed027d1fe9593b4ac36a9c28cb195a5effaa9573fccb26c55a7691a9ca9a0689a3e7a046aa4962a67fcfe6b3d448cf10e54d033dd1ecb0cf81a16d7328369522c497afd03532474525697bfcfb1d)
(br 152
(br 62
(k 6 7 0xff1b418d3e64be44f9765f91346cff4daf43688f46d5246c4d97eff5ec543a9623dd920ea970db034e8f9136bd22639946a98d84bd2e9b2c42569b31afdff1d)
(k 7 11 0x22697a169b21ebf10f39956d70da43cd7212bb468ff08742e128d9cc3caad7b150f7649ae1ff0b54c9d1fe8dae8cb3247f956bb35cda17e67324bb7c8bb0bb35a6cbf156d75ecb45f8439568d3247faf67a13abf136c912e53926558d74daf4cb1d))
(k 7 10 0x5ea751b3c464d9c4097a87896bfd762f63a2f5927d23a2f4ce17a733c439aad763c478c3c5488718d0212d7b1d5f839ceccf21c6365d0c1968d878358f28d5d91d64a3c96881afa1e5591d43d2381843c75e2d7)))))))
(br 94
(br 146
(br 95
(k 7 11 0x5643cc749112233a5a7d11d26cfa1e5093dd0a3251d44891c75034509f4292204c99ccb5509727cae26c9727ce6c93eca49f8ada5897968812244f92e79a286714648cfc8e865aa9e6070d0489d485388c915d1d25e81a6c87acd1206f8e9cc9b11d39a1cca9d09d21602275921bd22274448e244d0d4da14398de912b8195129d0e237a44448e232a163aab)
(br 85
(k 7 12 0x1ee591c44e92e650710f27b9950a1ef014ea9c57891868c127438b5c9fc350e23b232cd0d7ba6c6491d3244ba1c28b134b68e91bdcb244d2386943404a08f31d2ed4e283471ef0110e3cb243de170f21f1d59a244b6124250e2ab2324424697d54b330a5dee29d0d2cc53a1c9106529a1a0da8ec2cf759a5cf2ad)
(k 6 9 0x59ca49d15397a1e4a43ea0444a750d9190143d6614596c355a9709759897568305123e90b134d8992a49f10a44cfa9b0fa32ace5221c449ad3ac9)))
(br 134
(k 6 11 0x853c52d11d1722ae3b559fc8c1f4998d889afc8395389a5e5a44c216731b788406629e9af1b4fc9ea7e96d546b89f788bf25cfb4591d3c9c9764b85688d6bd164625b4517259cd5e317)
(br 92
(k 7 12 0xdf2f216a316384a17132060a6732ce970f09123456a8287a16121032b8f68553afcf1085808ce4b9e2282aaaac42bc5462cc97b5cf148c21731598afaa691a9d179ec3cf248c46d467d2363ca9c51e8695c257f150b34b88d09151afca2a2a1ad4a973e84c4d71f4b38a9e51312ea58b8a50ad55d2c6b9465fc5450c6b1f54a978483da8d4f2d)
(br 128
(k 6 10 0xf728ca514715246878f7648a3042d5546919acb35fa644b9155f9150f742b24aaafe3626c4890abf2cd574109d14715918a0a144e91d42bdd562149acfc4e855c8d0342d557ea7)
(br 86
(k 7 10 0x12ea510996a571519222f135597f3525a7b85fd3e362fdfe1925fbfcf14c88d3c44282271d91a1cf2ab10a475563dd1b39afd4f5525a9191721f098d849a1cc92fdfe35cb3087a46a0c750aa70734888ab5cb33c8a5368d70c2b342c2556215e33d)
(br 152
(k 7 10 0x43c87992b3039c6d459192d4b94564a6c7f92daaa8a2065995c978798189f0f291849ce2abf0972ee8a2148593c32a1c47566790ab26606c911b5990f0f13240d4e51d2b43e12bf9a8424a739afc50cb33caae2a89)
(k 6 9 0x1ac649f4236399e61e21c730798e9774355a9c1418e9cd4e40c55d0e12455453eafc8799244d2f48d1742556d70a511b8ed05562451d5f82965a1942ae12798ed4c5284263a7942c6e1e51592b3)))))))
(br 86
(br 146
(br 95
(k 6 11 0x9d2ac4e9e222d57030734e95753029e3a7322d3a22d5678d0c18c3a9cc3aa0e8b4e9f47b86910b459d4994e88b265560ab48d1de2b30893a89721491c745994f0734845c4c45aac53c0d330d)
(br 100
(k 7 11 0x40c1f53a4c91e9183a8fa59a4d0b33d2e4249d25c49a8e1947520a2d57131234592e2151e164a93e4478fa7b10f39a9633e06654e84e9171d5583290b475143285942c75e287296788ab48ede21e918e61f6969d0b2ab1f2f1a388b2973b26425d6615d1d2caae1679)
(k 6 11 0x2747b99e2764be86f72269689921ca991b3d3a2267533d1e45d1348e1a97099438991d4f207589a5c52932795dbc413e2623c58d2651e2629646597b90312127c4c295224b91e4348f4c9e576ab)))
(br 134
(k 7 12 0x13b19f134bcb5232262267539966bf2428c87596890a5b4302cc76ab3b121a3c4d7e0ea872c44b53f3a8cabf91846d2344ebe42de2bfa7a2c96890afca5a265fcb42fd4f32c8eaa9aa647891b40c96c4d5620e216374308eaae7e1ce770324296857cf721a7c4d7e2fc3cd14aa879a28bf04f34aac5f8c0de55d55d545f963459fa1646a714b968469e24ba972d2263cc8e8a2c4b344e6b17)
(br 138
(k 7 13 0xf22c43994e45a2e795cc3c217532cc87968b991a5c2966d23c48445be509a1a46d72ccf2ab25e4b52fa19434bd1b48c87a3691a9e7af105cc8d161ecab26431c2439956329072435f5c9217891d4b50f42c7897255c847f9e255be4f242c58cbc1d572a92367885542556f912f42de21d57255c86aa8ba18458e6791161d4e755116633e8f146d66bf)
(br 132
(k 6 10 0x25c2576f42c4ed1e427bb2451e42ab011a55b79cc39a16864ad3b42e06bf11b4291a46d4a286ab8788195545156818ab59a157e13e0b28f499662aeaaa8a5928a71398591c46155a15933d)
(br 83
(k 6 9 0x3c41e67a10a4694b3d909ee89aac89a7ea19191f543a28a0d0e6a48c3b9034583b9646942aac5490a7b0aea4446cb285349ceaabf)
(k 7 11 0x4d49a90e2ae263c5625fd544b9fe465e2093439197b9941c50e58891c65ee8564891a2659c643889d3fcab428ab3fcf13a8219667127655964cb555fa2c4692e5f95644de20ab90a6cb11fe2a6361d4ab45964ca242ff46c8d9e2246c955a2d0a25cf12ad4a48c48e265940448d7e48e2719a28ff1ff5f11a52992ab2666b41))))))
(br 82
(k 7 9 0x12365a5c7895643cab9ea242364687826cb557012021adae40480cb52e558d77888b1acb11ae59a82484fa8b9e61eb906321d09879415590f0a92ee82ab3c64a12f2308728cf7a0aae020dea29fe55d04788b355c9455a9e331d)
(br 95
(k 7 10 0x80a1480922652869da461232324681ceeaa751315950a23a48a9665aaa6a9912d3e85ca2c7d0e678a46aa2431308533c8e8e09932c8e034f23a40d2227e8a23b1b23b133c4aaa97039a90344c9fc8c8989fde55d9199c46c8ecfe470104d1f4e69f42a9c2092352d033e9120af2342c1ce9678d1d2228f0b4ed234f8792869d9944fccb2313b81bc63a14e858659dc0c25e5a2442accb1d9fc8e0325)
(k 6 10 0x24acb065265174959653c8c968cb91a5c299664049153aac49491a9e3a40d232648393f81c9596f1))))))
(br 124
(br 98
(br 120
(br 146
(k 6 8 0xad0d791c342767a51cd74bd5a27abb0aa52ab55627653131422c6bb35cda296bb35e1a1dca5b5d3a1dc899b49ba96792955b17)
(br 134
(k 6 8 0x9c94799c4c348695a8695395619ab519aa787c6c9899a21c793355a6bc8c99a6252c56b351310a57d1b44a8e7317)
(k 7 11 0x1292ec9888594a73131ae58c44a2e73170d74587153855a2ca74295a978ad23455d3d3308b46a9e7229aa1a629484e9a6468b0876695394947988cd91a9e1f3d0bb3261613a15743528a553c844eafc50d1648d4f3d04690b290e66ba1d4ecd87cd41568ba18551a69a29f290bd3ccccb0cbd3d5d94d29eb0a3422d1b3d6b89722c22cba5e904459542669ba5e8b3ca955b15)))
(br 100
(br 78
(k 6 8 0x202ad10199d344bd5a4ad33a6a5c508a2a9b3380a1498a4243d2380cd422f4d9091345d033d0634b8e62845eabb019185ec2c5e9571345e9725)
(br 80
(k 5 7 0x45c97c248b95b25043a146f998972262adee858b87307395a16131d)
(k 7 10 0x8b44c842d4e622cf742c04468a69b51e45cbb40847c5d131358d8e61b48547a1d5a9314344cda44d6a2155a29a9e9b4bd11644d2142ab526ab21642d254be122368a15ab308b8987b9756717112634794d45c43a2f2f22685859974599267d1268d8bd15024248492f99c75fe09cc5e7a5e939494858ea24428da3dc92c24e24749ea4b093cab55697)))
(br 135
(br 85
(k 7 13 0x22f4d2529aa2a7914145e9a47523a18a98b38bd3491d0cf33d15b498539189d5986d23446ab4a090b8494e87044a34ad9aa9a9ea3a79a1c84438e621743059a1c8d16bf09ec76a62631726b1b59898c753d91bdc2625710e21515458e6a707939aee864752914f230f73050b539c898a14a9ce63713)
(br 73
(k 6 8 0x1c4812345044ec5e9a7927a46d4d3c89d508731f51b2121a234a1949398dc4c8b94e4c9350774ccc5012056acd)
(br 89
(k 6 11 0xca8b2744d53d15b15459535384750a9a994811354369e569cd323353a274b0a648bab51e79286a989d23af742ee297)
(br 57
(k 7 12 0xa08a79ac6c4f6420f26935e621163c96a6935e6a2d4a125c8f3184c9424e98e8e4541e5328ac8617430a79ea6a8e8a786a7261c53d7d4f8dc8c4ca122748ea856a133411430922666ad51e42c5ebdc448d685a12475ef714b894a048f21c992529ca854f53)
(k 6 9 0x14d2f230cd4b884a5c4ca3e8623454cd68125c8f89aec7ba4213b218585694a792fc9731939099133395f9a49ea72c191842cc5392731b08d9cca6268b)))))
(br 95
(br 86
(k 5 7 0x7b14e4491a73109b8a5e424b3859ee9710926e2364715b0899236421323cc8e028b)
(k 7 11 0x1471b060a65662533751c2c439322848d9488d266ab13066cd62623451cde2a11a4e97a738489e89d9ac4c9ec24b32b0f2448b5194791bd3211a328f29990884855a2d4e8d2743fe62993890216a4c8aaa305d5aa127350c749784ec96161ce562349d0b55051a4ca8c4cace3612ea12724e4b28d23692a745189d45a664701))
(br 145
(br 107
(k 6 10 0x1330b0ad929329313a3ca9c4fd4b2c345133b0c54f221b614c5014e95e4f50d60a342744cab64a102af8a9014563aa1)
(br 86
(k 6 10 0x4c9c4929e4318cda0a035310d45d61388ff90cf4456b27aa8246e422147922e028d0e61e602b510e3c88b1e4f70a78ed44e21a4793de0223a794f44b9163ca3642ab12e4c8931cd6aa1)
(k 7 11 0x4a428a9d92c5c1c6a223453aae4227299dc453a1c4e54eab50c744349d4c89d5e86693a792044bcee995a88acbc51c349d508854349d10abd5590d3352b0855abd428439a349d439214c88d23b2f11a4ec85567710a4b834c551d46af47a13a5ec950d3d42ad5d25ce214e872f429e86ab42a4b1d11a5ab34b301)))
(br 90
(br 165
(k 5 6 0x11345c928849cd42ad22a494c244e6223c4cc35424552533492c3502bb)
(k 7 10 0x14d2ac15acd998ff2ae5f152629588f2ae4b1714695a024e5154bd5a4e451c049aab59b1b087a28cd959455d95a26aad55c4c8b886c6e0245cff8e9012855a2370122e8e964436728082ea85018ed6546115a99cca68ad439569883395b158ba4c8090123680c563a45c8e901304fa4e98e56a39784551b42d327329a4c5328ba4c8ea5680a8d9b37))
(k 7 12 0x15e630c64750e2530b3788ec8485cbd327313a4ca4c0891949d318f2458b91d35e122750b4acde2350d1ea958ef1d4ca8c235262cc45a4d0e49509115485271729e4564b0135cad3c95b0594693321126a113292c04d75191517b1b125484a38595328e2e4f4608f59ca342264abd89aec4957a24ca38b93d89b5c1e64a8b92f8d842c6c42e86599e64222b1b89ab682ab)))))))
(br 122
(br 145
(br 85
(k 5 6 0xb5116ad10e869422454ec1054c050f4e8539cc39a74368e22ca2d5abf)
(br 95
(k 7 10 0x731ac8aad41ce36a70c122cfa4088b4953a6315a4e860995155a8b5304a12b68212280a764a10c2b67e8b1cd4e871622a51a14e9ca459a4eca43588d3043ea45362b44ecc456a8f0d066d8cce4f9ad1613e236026b19aa72754699)
(k 7 10 0x9d2b427d321f49945dae26280c6d4e8d101289624c880c6d4e56ad49693a404fa868b3a267d4354e4b4a2a5a734344b4ba9d50b04408cd94a1a4a5410cd2b8d735a64569315163717468588cd0cb2f80c6c4bccd80a0458c356acb09b5a82868b1346cc64b4a2c4d0f0655ac6d0e14b3e95b2546e2ec9)))
(br 135
(k 7 13 0xad2a64b616871769916b42d7eab0ab4c86b2ee123356a47521b5850c349da3850992871925aac4bf13a5ab34bba998c90896ad59a48456b34bfa38cd8588712d5aafc4d63626ca72665acda99cc46d0e32d1b90835d0226b534ad1f4d11d64c6d6210e2d533390d74091f4d1174692d4c56b1b66a4c1f6868593d25a9ec368e4b6a619b2d4c62e19a61273538dacc434ab9c8a3d86429593915f53cd63713)
(br 137
(k 7 9 0x609b48d0a146aec84976ad25615b25a0ad45083ea648daa8992d63a4945588d336534121a0fb399489ca34cd8dd552226a97c6c2127348916ab56afc928cd57d4b24a1be7252e128fa989aa34cda289cab51d558872ac9ad7e36c9)
(br 139
(k 7 10 0x21aad14614a47d2d825d84ba42932568e9aea39ba842ec50b5d46ab0ad4391e15b2f15acd3992f15b3711e5d99b2d49831a3a5da8546b5142478ad25ea1398cd25f0916266c6d2d4993d47496ab4a2897c2d4b47a367d33566c9)
(br 133
(k 6 8 0x2fcab2873714350a832d0ad668ab2aa9907daaacd7e64c6c4c873679562acb5438bb518ab2743ea8c4e8993eacd7f2512f5083349d518979f566910b397a7d7f29)
(k 7 11 0x13712d5082059ea3202cd2c56b151252db2f4b5424bd6a64c2451a5a4bd015592f2c49ca02c112f4dc31d7e02cd5a8236135525229c46ad6ab530fa28501469569489d1f4a721297aa66b4ca8c5682bdad533eacd7e0935acbcbf12d5ab341315897f4db7c25931b))))))
(br 86
(br 146
(br 85
(k 6 10 0x22a9fa4e4685a1c2ee2e918299674b2ae77859e43987b08a11646734892342d16bf2369f8cf10b1b22c4259f0b09122daf3d2094110ac93c51f1325a44e962450128646f7)
(k 7 12 0xa9c052113a86c8c7b97621cf71273767a8446c8f43a2644cf7508f780ad48091b43842696a18991733e42c9045c362642d1b59829ea71b19f1339afc86a3617e9989889a4c1e696bb8bbc4203535a94b25d9208750a02c9166bf4e85ea2e45d929342c3192639b3e6e1331345de32f043b3e6e50489a840f74b4ea6f216491322611ebba5c5de2d7))
(br 138
(br 120
(k 6 10 0x43d3310e4cc8c09ea4e3b539b8299ae87116b111623ca66b9e6674d0b5264ce264f296831afc8594cab35d17431628997f1b2b2528cb1cc8e94a8b2d6aa50c8f35e7b2f)
(br 85
(k 5 8 0x1211228722e97a26264b5a191316b4367961424a75e9e44c94e2349921a5986526b81a1a4516bf)
(k 7 12 0x1f6a67326e54d37a0a2e8f02f54e4cd0e4696c349ba1a22d17264898f2bd91a3450d161ccfa2166559849a467d1095e99f437f92d479234b61a9725e2c493126cf3e8cf0e631aed32a119aa4865a1c8dc4c8e9092ecbd422469bcbc11e5b4dc99a1cf2cd80ad431829a270929cf62271b12f1225894e86ff43516242890add0d0d21a2c50ad4a3a5e1c62709091a988791a9ce62173746d66bf)))
(br 134
(k 7 10 0xf121e99c744b69e47466bc6671b08b55c8c4dc55a2f398d8509630f22ef18e88dd2429e873d91a145f8a1a44b18788d2ac29c992ad22bf8d91b4065a19a9919aa791cd49191b48d1db892d476b64748ec6c66c8e0244cbf11d4cb35e2b5)
(br 142
(br 90
(k 5 7 0x5fa275b2ab2f0bf21e6e979474ce26f112d48d37978cd2163625b2f0f242b368701)
(br 82
(k 5 7 0x11b2344de5e2ee86970f739976a11435daaca184bcce26f1)
(k 7 13 0x3fe5e870e248aac4bd3658a648da9c284f125f210dab17fccc2cc66d563646d2f4f5135584cc3c45867a9d0939966bf11b50d1353a12ab4888d324655884b8bb55d0c6799b1b10f48d573d9092f15664d0e03350a6a86ab324235fe87992236a1c2491a86a755d56421af0f08f24cfa45b25621fe84d55424cd370ab53c8e021ff5510f9ea26a745de285)))
(k 6 9 0x3c49092153c3d1709929cc92d63623c2cd7f1b89879264b535e1f35137878cd8d90b43e6a2ad013c445d2e78b354a2ad1b2965d8e626cfa84a843e87966c056b2d)))))
(br 134
(br 90
(br 95
(k 6 9 0x556364e52d879cc2661e8590f3191b0a12a68f0f39d0c2032585885ce4a9c04b5aa71d8da8c858a3cc61e21ccf3dc92a73478ec4ca28bd21ec24c5324064a1cd8323)
(k 7 12 0x89a1e91964274811a47d8990f669dc24cb64e887d850e65176808cd878cd918cd78a248989ba254643d1744c96c2c52cef4d5d91328d82a10972649358480a1cca334eecb17a54c98c4d23878cd48c91a66f1236998cd85a2739226a9a470f33892c8ca33dc215613cb360219b3348d3e42ca9c3c5ec4d769b))
(br 102
(k 6 9 0x14f42a9d1726445e1e4d891ccc2152317265969709d0659ca451623691c049153932bf13a53932264aa22c8da46a745cca0a787a671d14f231164c85b1946953c6c9cc5d0af1)
(k 7 12 0xa14b442a4af135c28cf743d5624b012130f50b0448e3a43c48d4e204913061273212195329723687bc66a3c49f1e31d2470192afc4054e6b880a246524a91a6d2e30422465599360f289cc54e854561e113428852464a9b1254492548acc2ecf2227312272342a9d56244991224288523a9932acc4c44dc741371d899650a214caa77894508d9f50948c542648980837a247d48c957ebd)))
(br 102
(br 128
(k 7 10 0x14a065a2a6d92147455fc6c25c195360c29b42b26662fd4f1d0fa214a553c3c539366b89b137234b84d9f4a787923236919acb35fc544dd5f4295f9c90f0a728cde225394dc6e5a0874dd12408cf21cf3610bd21d1240ce62a224810cf32974a2aaa1372f32a163ab5)
(k 7 10 0xa71455f84ea159219228a15e3131ae4b9415fc54274f153c3c4ba1e21593170a75e992192cf2f616272649be2e21e5fa666a43c67a2e28932f1116c94290f2372d0cb1d0c9899398bd156a21e852d45f91744d6a44d1764d14fb31))
(br 94
(br 146
(br 95
(k 6 9 0x1ac4eacc8d9563996627cc93ed0413ac98989f13ac985cc4559094c4e618566388979ccfa9109f9ee915593a28ca99cc44ace3701)
(k 7 11 0x1f48e977312449693b01202b308724c898d93a1cc9d9186b21689a367d09f2ee162ee27310cec11822765f014dad42127346c80a744ea36872364ec4d3628a891951b59b244e84293b23808919ee8996491b5d363dc474f74289b489c566324506267b964406821ef0191a9c438f2203417bacd12ab))
(k 7 9 0x26545192851365fad40cb518e879122bf17eff14e598916baae2a07164a149c889a6cbf8ead6628912f4d97e3dcbf878b58d8a717e9929446e464bcf764a148d87ba144c95542cbd362257eb58e83ea6cd70fa59a5c4bcfab516a53946ab0d65984c92238d54b38dafe2b01))
(br 90
(br 146
(k 7 12 0x14a98cb49d24645de31d22e204ce4f90b44d9223a4fafc4d889a6c82c998867325827d1132fe3a5d82fe362ee174d23a52d771723a5db3e8a5349d27c0ba8f29681a6a5a78aec84a2f1d978a6cac9f60a849197e54d1b2751d4c88928a812647d26e8dc759e14e9d4755701)
(br 128
(k 6 8 0xbf1ef0f07d97c6c4d97e21d124bc979765a4bcfb1523648d2b46d4615242c6dee32d2b0872ad0a4ca6e5e123439744565e152a38da657f1d)
(k 7 12 0x26487a168bce432536658995fc74a58a32fe72162cb1622c5929b29a4e562bf8e9f44e4fa17f394cc3ecbc478e6204fb2ba68175471722a1f6726722e8da7c5f9830f25ea2aec3fe2a4de1e8dd542e9329c9773196895ac52f2a6f721ebb09328e6ecf0872e8654cafc4392b67897a6d2b2fe9a1fe8da6d2b237132fc9597f2f4cd549597e0caf105967c6cff97cc63aa1)))
(k 6 11 0x5da64429334950887264ab808ab0735550a236c243d3221561226aaa6576a110e55933018a891b2c4be5a48e3aa10894c8a18bbc421697a26a15daae4aa5))))))))
(br 127
(br 134
(br 90
(k 7 11 0x48c989828093130450e4701468bf17f392ed0140cd450e5a919234d9394057ebd2329188bc667246576b105199a4e5633f8c8b128c58a0298a124fcaf9cd4cad8ad4fd3985d0c66963339b89fd4417f3398d36471d)
(br 95
(k 7 12 0x949098cc0c33c4e5330b5192981cdc848428eb3904cd2e174f0854fc2652575098ed0ca691d15ab115aa6d3d162b51d15a80a3a17a8533d354e2b48ad0c56a028ed35332313911b019a8ad58891405391229b5e8851d4429724c962509822f523554e6521028d18a792844d9651634545cdc48942404a1a6d563b33)
(k 7 11 0x47448a4222d62ad121306aa0995689962c863a2bb4310a99a428ad3490b06032317a1625ec54855c82659a914044cc8449a46b15681e55a991765690b4ccb58a972461469bb165222e4c93384cdd2313291b163a13749a46ad58a84948c54692124251a345364251c2d32424808bb3ca9d7a4dc84d0c53c8e3aab)))
(br 138
(br 86
(br 94
(k 5 8 0x1e429a1e5a4b602971094894380aac2129111b0139afc45ca7628539ce86f1)
(br 88
(k 5 7 0x479367925c1ee863e8819ec93509b415e4650d2e7884d5493cd0c91d557e8b)
(br 76
(k 6 11 0x85cb523a0d24a1cd41ce968726e91926404795d93562cbc5591d9b8c591c844de82584a1d05214bb34558534593315cc6bf)
(k 7 12 0x1210acd0d6a5597f012aaa1bc49097ea127a2435550d2e40491cf543559a42fe022fc45a1e8240443d05520c548d844dcf22acc55f88f3150f4118a99a6e31647019a9030f3231264d8a73301f4f25cd06aa8b90a345092e2ec8b55885ccd234dd3d1e28e89b22e826d0ab62cd4f225cab4044b956913c4a14399a4cc1f4c52869a22ca165c8e42a5))))
(br 98
(br 93
(k 6 8 0x28d5313d358816688929de208196b356b3313da689328e0f37099508995a8992d45ec252e4b496ad45ec25572f)
(k 7 12 0x1568d12e66a5e9097e992f4508815a85094e812657e672c213343093b190799a865348d2e508439468d2f5e22f442cee995fa44534ab4694a0b7cd5213cc8cab2fd32294919464d65e9097e99318b511d5a90c266bf8ea14788ab4696a234915fcd50248c55a8c132429ac7d4b9572f08d51afd7b01))
(br 94
(k 7 10 0x715aa6c264c627d1d3c838a344f9e652bf17627cbbb09222d4ab09f31afe628908d25cd625c97ad4fa3c4ab286358fa2d4cf23539534cc448c611a99269ac4c851c6d2f0d7234cce3555fc0429d7e4f9551f5222ac4ceaabf989557883ea5cf12ac51a4699afe02b9)
(br 102
(k 6 8 0x4049eaaa80ae4555723e81b6ab2353c6424d1a58a5c2c63280ad490a824083ea363224494a7c4fa04519335053e755c86b80932bf)
(k 7 10 0x474bb2ac448bb3ec644c8ab48d4e65c044d411a6b1f64651d3602b913709f35c8d9625e4bd21999cc46682908994265e635da84504f18e9760752657f1d09b2fe3a589f662204b10fa9f25e58aee3227ca6a5abb475421372f142cf25e1f646cb163237532aa31ccd238eafe02b5)))))
(br 142
(br 128
(br 90
(k 7 11 0x498b1aa6a39b8a39fc1c0b655a46879e93d2ad460bea30bdaa9cd7e23cc528a555239e9659b1b0e65584cce73556856996872ae7a314a751862974478a72c9c4a2a1442ab59b430cb314bf17e5098a854085557f3318a2b59a933a842a042fc9b99862a052771439313145fd54a8a045697e62cd4a94c8bb5587d2fd7b2f)
(br 98
(k 6 9 0x484cd4bc84923538bb12191a1532a1085998a1c1d2f84a5c29b333197a4cc99c250e1239098c90a5e734cb249ba468da8697aac1ce664aca6c8ca6ccd4e11b91a8d32bf)
(k 7 12 0x4247926a11684a66c942a1c284f149a6691c8484afc2167a97a12192919ad3210a2165ec93e95a10a8728c998aaa1ca38da86f108591a86ab538147318da9c1ceab3310b095faf40aaccd7e590348c92c93f335f8c956a151617a6512b4cd7e1651a2fc99bc57a8553b344382a6832367899286ad286a77889191e42686ad4b891c854214f232471b4bc53d0d56a5)))
(br 120
(k 7 12 0xd24cafc20485103395acf44c56aa1058b2d1729d9a4dc9f9434d031cdd234fcb2478b150ce448e7f2f5ac6499858a6759a185acfd234dcbf08b45e72b113f5acbe3246ca2864a3d4342ccc5897aa70a964ad67aad)
(k 7 11 0x4b9560635f9f4b11375f9629ea5e715ac6481881c86aa1772f8c8bb5aa842fe562fe861032157f43858b1484818c6214f63246939afe6617e558c34109736ac446d5664c867aad20e2ac97a18ab4dd46504c99e937979634cd2f26ea12ac99b264240c39ccc1cd2250d0d7ec5)))
(br 128
(k 7 11 0xbb97b242fcb1aa62ed4b2f8ccd4539395a85f9ae6617eb509b29cbfaa94a5ac6e5abd0592f52f2fe4625f3329e236674d908b516b2d4cc2669a25b0926e96a469997c866ac50a98d82bd16321e25ac6ca2c645691948d4f4d52829de25557e2fd6b1b14e5acb57a246090a153b5599a2c9987d2d4e648d4345ab592cd)
(br 132
(k 7 12 0x13e569927317e970e250902bb0b92b65abd051a5f2b5a91b1472b242ad5f92117648ca4309225697655d04a52f42ac738da42c99e84b87739d0c3c90e4acbb51c5c25d5a2645592ea525e8d5d83d89939a5f3364c865ac5)
(k 6 10 0x53a2e45d5abd09aaab215c8c9292a508b648c925d1e2c440d16c9266ab21569291721654e2d51eaacd632cd0a78d8ad19a53546bb3262e29e5219a8d29aa514d52ab48bb2642c5))))))
(br 133
(br 122
(br 100
(br 102
(k 7 9 0x408e61ce529f25299094c95520e235a6516bf0165172d7888b116929ec2148a36a6b4139ab4459253c59e49652504f1495291e294a37314ca6c8d91b4967624b4546cf18b885125309163ea4445aa652b3)
(br 86
(k 6 11 0x399093da5c9f8b347a2c45ccf4b833d17a2a5d1e22d5622f2d78c4c458f61ccaba883da3cab2127350bdc4b95625cf625af145afc2cd1e4b88f3c516b1)
(br 70
(k 6 10 0x24d231162848f399746792d25b61478c52868a42440b1496a12a19491d1332d78c4c4c8a921493102549cd42f71424dac44b952424994d8a191340e5f2946d16bf)
(k 7 10 0x4c47bcd44c8bf55c8c1672f479571922e3dcbf48889c5d422ed3226c8f0c1504da892056b2d05993f81a657e4fe2609939a844c956b37b929116ab45c45a262adee99628b15ac749b88cac4f7478971cc810f747859d2d03534dd1b0ba12e81508815053329968994a4244a99499e46c48a6d32bf25252636f713f949178dac63a7d))))
(br 88
(br 142
(k 5 8 0x5a92345b3c1e2a0acd325a840e1a78d344e8ad78d0c59c6d16bf)
(k 7 11 0x7889347aec49b5e9b1926e2e682103413c62a15ab91262e5674d8ccbc2d49fd36925262a2b45ab5e3206b45ae41af4d40c5683230cd8d91e2a53a2373748e1a0b56b9770d0d75aa1e8fa6cc4918b92b6322651a13b0903dae55a4ea2c4ea1a2ce36995f82e8b3a7c64215671778cd4668b9469e22349d1f57e3c42cd3a3eafd3e5d9af29))
(br 76
(br 95
(br 81
(k 7 10 0xc121aa14b4f1103411e2868cd4099c969e24b6720ee9daa8f12ac81a08a9434869535594a449693a78a7c276468d9352065b011e29686b9192d504f1a191546d2d9b89d20419e6280994469315249cd74ca915067f1d)
(k 7 11 0x9d43496a3a3366af1273290ea568eeab071194ce569364fc9d4352925286a6c22a9cd552945aaca7230674d8c543517131e29488e93a659888acdd296289ba86771961a1dc4895a8b558a11f50d4dc0c4086f0654d99c8e9ad0a12250a631d1559894248ca5413e84b2b484a5c9492d869e2674386b1e296a829494113af18e99478ab516b3))
(br 102
(k 5 10 0x26f4128287cc496a52d70711de6ac514156a5ca0ad49488dcd443d39246468d9b6628695af1)
(k 7 13 0x9bce4ce48e02c516a4b99ead0735aa1ed718225a5056a50a52d72b4e659d2c252aba0856c5460c0e6e2c2949cc932ce5a2ac9ccdc9688aa62b5a6c6e46285e32f0ad9188b1cc2050d96956b36290f1372360bdc60850ca50d4b90d5a8c5306462732311a4e63a56d0456922285772d5592d4a5e31316a59901474bb50886a84b51013baad8aa3)))
(br 82
(br 81
(k 5 7 0xbb19f01304f12e4b31294b901559294b496cd5e2c5)
(k 7 13 0x304f11194961e6ba04609e33528e8792d102c16bd0529246a18a1928732cd23628c5285835908095d5096a4a5e2731152eaae864b5251426093f4b602314b578d3460a0278cd45c896c041d516c57882ecb55741918a0c55254a60659cbc9aa7e949292e44daae8218a9718aab1254b68294a3aa139966f70379032d5096a142cfb09724d4235225d95a8ed0456a3a5dcb556142bb949194752d4a5e313))
(br 70
(br 160
(k 7 10 0xad314f1142ab24622e5e66ae45f86f50896bc434aad8a1e2872fd5a4a44592f2d5c964668af2ad8a24572424399766f509b411778a8cab6291308b9c90abf335720e645a1c55afd5b350a35f8a32bd42116bf5c889abc6baad8a2e4d73159a81)
(k 6 9 0xad314cd27ea2c8d1317e122bf5c9015691b62c245798a146c578c5c98959809e228d138bc74245722458a6b8bf314a13e91d2ec49b5e2e0d738922c52844fafe1329))
(br 142
(k 7 10 0x274b513a4b94229a9ca056ac5142284a0aaca690aa0ad58aa311948c815096a4b4a096b39559e3130ab5696a508ab284b55058af70f1549222a49d3482050a3ea84ada08ab204409f43a994ad15621502a11225093140491348a140a764a0cb3150442bc451a056abf)
(k 7 10 0x2fc8cae42ad1796b146b92e33c915f919232bf92a744b57216662973415f9e2cd19a628c555892a74a9272a0a4a915f8cd315e20da4ea1a6f21a7d508848fabf14278a4a0faa10fac518a598fa25d72cda0ce450b5d0329)))))))
(br 134
(br 90
(br 94
(k 6 12 0xe644d568922666925a5939608cd80923475e25c427b5c4051d2ee6e51c8ed9e464e4bba5a8c11b91a9696d4d1222532cd44e629b0813b8813c5013584e4d27527c9c99cf140536bf)
(br 142
(k 7 12 0x83a02c51329b1321a5464dafc5196226de23dcb18c93344d030f28993f81a6c3a93240a8d7f6d202788679473719f233c6b217f313c4d224c51c5cab4084997e17f3140547372b246e622fea32311340c9b28d7ef14c8bf26d626505693640c059a26d622c632273131324db35e357)
(k 7 10 0xbf50db4928a12b49b91d64176a32fe6e35e46a5cc4628bb35ce2808c57885fb1489608cd3045fbc427f23acc04809766b91b4d9015fcc53244ccd1ae9c939335e280b1419546bf40cd45d833ce491a7c9ca9abb4d87d13e9ca6d7e26691a6daeb1)))
(br 94
(k 7 11 0x1474f13651a64a68ad4c866c064a204912b5014951796a5c4b6264b49d3046b95a489e6967b85ca8c1e5667b9464e6272d8baac4e8f24750140859946c50f2ad488a326c51a0414cf64e5362728ddc69e92a44fa1ac48a1c24696406aa96a5c809229b0fa2047d3394b274ee404d6a34cafc299139c8bb4e58a4749f2456644d5a0b632a6cbf2b532f1)
(br 76
(k 7 11 0x80858898d0de31d404ca28caaa4b0308b32bc522bf11d789521564dc8d9e22a48a5c32a1cab0a68e9228b5fab40b63c9d4ad788ad26c3a91d44a8d7ecd1465688728d221ccb328ca5946a11161e422d2369599391431d4044a4ca9151afe6e19abb35c5fa2f35968d72441ac658084d49e37afd221228d56a2c5688513c42cfca6ab279808a59e5ae489de46c5)
(br 88
(k 6 8 0x4894d8ea6c5cacc4db345089d5f9f4568cd2b48d8c88ec6442d5442a2aad5f842ae43aa2aad78a2c28c8d0a32ce3b4511b358c85cb3445ab5e317)
(br 142
(k 7 10 0x99889a5e4a9b13628e2e92a8451936f1143286851034d998810a13a9949192afc8c9e22ac3e9ec789228b5fab40d271246322443aa6c50cac99516ad788910f15687548a2c4ed2240c957ecd06f22d46668409228b5f82acf250c94558f215b4d46a2e46c5)
(k 7 11 0x122bf1395f88b45de2cd1174955625b015f88b09d49c5de2c51013c53a4ccf12e440666bf0872acca3b9015fb144e52280ab5162272d464272a362bc62e8d03eafd3e6b8812441d5229b2e41f4814f9252727548afd9a45cab2845086f22d22bf11796aec2748d55b5d8b29))))))
(br 138
(br 94
(br 120
(k 5 6 0x17e91146598d717097266862144c9e566ad0975692f29e5da8e2ec5)
(br 152
(k 6 9 0xb503e9e4975987d22536bf087a24c54b88da6d6a7306b9e4a0c4cbf4485da258aab09135d568789127c7d0f64fc257eb9)
(k 7 12 0x83a5c5ab5c409225aa6c48902bf039a5cb5166bf09159aae82891560f3295f9c450561468a4ac2794252e5f8b0c941e5222fc7930d042934148c2556ad099282ad584a34684495a4b456ac27942522730fa44a052e0c284d84184ee0424be794b9855a12f309e51344d05561029728c3d946915fb14aa8bf25b170d79b8ad35e5b09b088d1395552256a1e970ad3c87751aac3daaa358a33eafe82b9)))
(br 98
(br 76
(k 7 10 0xa597f290e65588b47d0494a264757f4910f2fd222ad1b1562b6377925a2fd5a1cd9b61a088dc7466c3e633526a8e961505313991d2fe365591419d2343e52052d8516ad55c8425d6196a6e5f8cd87896a5cbf4888e9e4cd2262256166cb57681)
(k 7 12 0x15aab08ba44bb4b95615e919488b9568941cbf8ea04908af28c45ab66a4e451d8445ab6824c5371e287a6e931e2a38b877146bf1770716a45ab69a24d13284a39481dd6a4be12bb0849cc4594e8689b5c5a9414851345ab5568d15a584ad4b9410b31cc81a0ac2cd25321879232ec379cd421765d1774d22e0773ca2e9aad78844aec45a4689b5c4b9413c489a426145ab556a5))
(br 86
(k 7 13 0x25cab2fd2124248cab8997ea108b5fbc484a42690bfa08b59a87d9093e26a90afd1617f4154a3467956508cd12e509d43c99b1721c50873284dacf0da45aae827888f12eb93c445aae42a50bfa48a5d25095088f06da6a86c2334bf19a5fc6c4ba1e8f0299b48b2ccf21228b5faae820f245aae421e4a911659afde29908525cf64991b12eb90a6f13681d52e43afd662e4a1bc516b1)
(k 7 12 0x879f4204b1485765988d2adaf19136233030de4c86f409e255c4c4d879484fa4c9cd76a1055a142368290a2daeb9162788b126662233414c44dac5ae3c4a69e44951940c252d33d421627d28c47636475e29b5fad44a57e2348da651203ea057e992964a11b26cfa32d046b96644a94b11522a4fb298c8bf20445a2e27d0f35e5222c8ca7c48a6e828d21e4bac572cd))))
(br 120
(br 142
(k 7 10 0x9917eb50c9264668991a57eb544cc45a9664492116aa6b353622cbd146b55357f01045afc2c4cab36694d29acd284a6afd6b192668983a99258a2c58a645f99a43ad6861665ecdc5a90b438082c94acd22e45ac632ad)
(br 150
(k 7 11 0xc914b1914b0126a117334e932bf14ab32e40227712ca2eaa7564933117432cd4aad1325997e0cb175c848afc7926459c5d5abd11a2b54a1acbf64889ce41dd3f4694b6116152ab4a697eb08a511aa3839be824a4bd14a404bb8397f4d087529925ed840ef4b529925eab66624c83a8c24c5297aa3b0a444c507a68299e45ea8ec2bb07144b244399a5988d122bd5195352e27391662950e6694b89ab62ec5)
(k 7 10 0xc58ba7e2e452b142aa756494aad45c85194a416719058a449f26222eaa758cae59a0a5878ea64a2c27593310de2ba7713abf0bfa6a734f45ca43b94697845a9414a77195168d0c9205169d90c058b35)))
(br 128
(br 102
(k 7 11 0x2fd194b45497e2a5725353733314536325065a5344da5cb592a945689b5a826c22d66ad3a99f1ba284b936cf92b242966626d6a2049d1024ea6c2149d4db244b51b4dad44093abf92af44d99213659c6c26e6e2fe9b33379193244b9925fd14649555fc6c62a76678c5a695b374582cd525e87940afc5553a6784da757ac992925282ab8ad324a9328bf26d7b3717e62a042b552315022aa9b5ec6d6b1d)
(br 142
(k 7 9 0x56ad4505562b56a46e46c509b5a97a2ad0762a8c5592e236992b5922ac2658b1b91c845997a22c4592e812758a2d4bd0994eace0e3146297aab276919672f6669d0bd99cde4a11655c8cb31325e96aa30a35aaa636bf)
(br 94
(k 6 8 0x25e2757e991365fad45a9765552e2d5462665ad557f2d26e5a9561096496b3725aab97834c6c629668115548946ab2626296621c85aaa757f25)
(k 7 13 0x33c50566bf0a1a3e42484f22cd7ec905197f354e8c9568bb28c9aafe5ab510f90a8214321528bf485924852524639aae9912e132652e4ab5189c92e8d5fd043e97609927d96425fb265a0a319277122bf4e92f2fd5b252724e52d0eead978a79649696a7751851a74aea729892d4e4d2ab5fc8c2757e29e09e531326509e3b95a329ce868d8788d14aad0ca9894a9d2e646514b996c866ac5))))
(br 98
(br 146
(k 6 9 0xbf2b41cd42878ad55a945f8bf87ca42fd431d0774e95a2b561156bfae847956ad27642c917e64844aacbf12fa797e52cbf3bb2662bd)
(k 7 12 0x324bf948bf0b915a7346c3c4e95ac990d0c1ae1dd7656d0556282ad6497e9bcbc8799243d1221f21568a35fc6c8984b97ebd4dc5697f13978b90ad4baaca08bf60a43350772b51e558770f2ad39b242b4bf89af42ec733b97f29a1cb45597e28cbf9b94128c4b941558892ba7387c842453a40c8555afe871d))
(br 94
(k 6 9 0x4bd1b4b47d0a4cb51d55a361573548ab4489ae44d5a50cb38788795a855f8ad2fc9796ae4648c92d5ae226c9182b54d8912057e182b507bc3d66ab0b32ad2287a3abf44855a455b25)
(k 7 11 0x89167190909deaa92a32a11925f941558bf8c859ac4bf9ba3610abfa181cc5967a5c5654a4ca842454a4b47928532ab0ab4cafca88bf44d420c23b956679ee42c992ab45095a183191ae89284ad398ad2852e284815d85fd243dcbfa4ab49d8a39bc663a3251d29a64cc452932a114a64b043e8a35f85fd351d50a064ab5))))))))
(br 103
(br 142
(br 134
(br 145
(k 7 11 0xa129cad5142c49922cca2b54f5d058b2cbf5a97a069429ea21ca35a9c44ca845aac54f4d0f15e8a9334f11012c55b5f538428bf4cc0453912f12df315ac6c5696a17e9d17eb59885197e4fd32b5808cd7889d2654216b310bf5ac057b25)
(br 120
(k 7 10 0x5a93255916bf14e33447ac44ed16bf5a84cb364b3f13a5aa425899a0892153a732be8b5fccc2c41a4e6bf17ebd0694e9624cb36663364a2b265224348e244cf4bf5ac6c9ca36273193d5624cc8929d9b17)
(k 7 9 0x56ccc4ca768dc04164ad9991b89ac4496264fd3b8189b1ee66a10a35f93328d421cc66a4ca35a8b10f551a862f3714d5a81a56b531ef3319b0338899c0c99bdd4228c459395a87b22e77030b59cccd6319)))
(br 128
(br 141
(k 7 10 0x1ee54d04a11124dbc45094e16536ab12111a6494245428bf32552ad14a5495a2a64a3c4554d2bf53b3426de22b448d0a9b648539cc4250a4ca8d7ebd132539424495a28c44bdccd4f451afcb227b1515acd099458c618c569cc8a2ca169222c3590a930ad6697e7317e5286f9fa8d5224ca335c51afd7ab5)
(k 7 10 0x635ad4c5aaac495420ad3352e5a98c9347cac5f8a1a1ccd19b194792f50d56116bf2862d67a668ab22d7f3f09728445afd6b2f78c0c3c8bf45a4217e28c8b66c967e14ea52b42b686b51161aeb52b67e7bc955613650842af4a553d342d5965085ecf54f4313f5a94a66c95e323))
(br 132
(k 7 11 0xb50a692b978858dad481a9692a11925a92e5f89dc0c81aa73d16337a68a9cde5e2fd370856496a5598c6496a931556497e738dab43dc4bac4ea2c49da074d0b1286a72f5a8912c455a854b1916a4889bcbcf71ee3dd4aab2754325)
(k 7 12 0xc92d49d1434e522909434e542ab24b2989bd4508a0aad5a162b5132919258ca7428450afe832914e1329d28664a2d7e2825527542ab7a82d5133116b3d0a6a733f5ac649e8892857e5289f85991a9c51932bf66c9450d3a13b5fd0ca54588923cbfa09235385fcec2ccbc21c38a2eba24cb236cfd6a28650afc296a32f92bd5e303))))
(br 139
(k 7 11 0x55ab494a84c9056a5e5b2f89bd44495a508ad4b8815d8890c939ab4b95e8b908f2056aa10f250a8258ab62a15a9709328e5e24ca3a6a842b4d74c90223c6ba0562b512f44d225d92f44d5a09f2f6baac2c51e15647bdd262b4e689b25eb0913a13a8c9ee521a5321aeb53c57a2ec50ab44cd0298982d72329bce46bbc51a4cca31394b94635d3999c6414e66f11ae56c8d630d)
(br 145
(br 134
(k 7 10 0x6693a5ab5d290d2948d798855b5c9aab6ca990d79884cad497808b9788a7264971015fa8c9b0998092e29de36534af44869a051a9de24caf6020b59f8f3014855a26ea7ab251c6c2d5013c4c19e878a9d474d6ba3422c9ba689b5689911a1495456b4d3ea8c78a6daeb1)
(br 128
(k 7 12 0x11a215ae9b29c4f50ab925a46a843997240885a09f44c9352a64aad14a3e95a968538fa50a962ab512d1f4ad4c92107d45c5440cb54a4fd922d43597e7ba42572648a8a1a9642f146bd44b94e4d9e21e2a72b46ba6d4a08b5faa4ad26d92cd0f1538d75a8b50a566d3e5a136c92fe4a17e811325a97f1b06b5fae45cbc62abd)
(k 7 13 0xcd4942e57a2445c95b41116b13e88c9728d6b8ad50c54274ad15a46a83390a39f98259d1619c8b8ad342c9328acbc5054a64a7e97c96061d4ad091559022ad3246cd41432d234cd40836a35724b4912b557412c4272a13393948ca44b53613673a28a19492d55b2626f5)))
(k 7 12 0x4db264a5cc244ad13508b95e8bf4660715064cae1214d8c822cb28d90d04274a58c99325193098189714e5daac10946933551f522bf0912ed1a4e8bb96a84559362347d1b542c989bd43d4855f9762adaf0d))))
(br 100
(br 142
(br 122
(br 139
(k 5 9 0x9e9631b2a654c49c6e7a0cb23e369313d8dacd630f2a60e659d25318dbdc3c65b13)
(br 90
(k 7 9 0x7bc1d130f7a09630f0c5499414ca045893d126b187849a1d2d80cdc4bcf7989621cc858087b90f0144d531b1ae978878d9430c643cf4b1878872c60651c9326e26f121e819039788f405ee205413c626ab)
(br 146
(k 6 9 0x81cbc4a52254afc5053294c4c809039790729a4c9570f40d7e2aca128ef189a1487a36405513c65e142855f842aae26ad)
(k 7 12 0x81bc44055aab10f40d13788f71bc3e90a8113f83858a7b3b87cdc56bc4c63dc810931cd4387cdc56bc50e2a659bdc9cc4c4d9425888b5fc0e522b43dd0a6f55d042361e83a064b478a37011270397859c6c2051b3c6b622c7755c3c96a370740d7e5048dcc4506a707237017b9290ab4294339272f1139ad89cd1d56225477895794d062699))))
(br 128
(br 94
(k 7 12 0x15348c42acc49646d713692a1246e672f26626e062760e2d6361418d92399a128511b6bad67a494c52368484dc8e668511b3c5034dad65e8716a214428594ec94215e2059989ae8522636b54d88559b34274ab62855a1566f710a2744fa1666214409129d9289d1568da6e8584932bf)
(br 90
(k 7 11 0x9ed0d1b1ae9799a32dee11ecd3dd5b3b0e2274ca1c4a1a3647ab6920cb434be6a25d0211ead54a1c8d89fa068dd24479ae62a044795aa997840b148f7ba6450ca1cf6460cb3d8d88193c819965e46deeab)
(br 98
(k 7 11 0x2845ad2345a74931099595a4acad979ee0e681a74975fcec428774e95f48c2672b30cdd5a275ee102971169d5f98c25c39a1542116735687b4ea1c4bcee29a92a757e25c38a2c8556aac91a36257352065e16681975235f87348c1ce0f370654ad0b1b9085988139d4c5050b1b2adee99)
(k 7 11 0x25e9b42454c94328795984cce64ba0679a1cd41cd3e4592629b212fcafa46f71f89991b2673748c9f212fcc61f43e9668b43884cbd213dd56850a926cad32827666599bc4d84d90e31964894e84556a2d0a204ad08f9d89d43aa64acd))))
(k 7 13 0x4f418c871aeab9ead48986ba648966c946b9328b8591268f35d6a164ab11349b5e4aad0cd5a8890994d89944b364a10e4cd0b430cd44d2615143966672556c0c464b11c56a0735f9ee40cab350bf5088dccc30957474f64223c8da7c99b2d62242a2d55192adee852d455943255693d3dc4ad32710e291095cbc39afcf7aea840973c9045bd334795661569554c88d2aa8550c858b09)))
(br 139
(br 122
(k 7 11 0xa927c8d246a99594f4d246a1c2cd564b6a611b318dbdc788936b9253c44fc6d66cd135478499671b23e62b11294953d8d89312e66ace5b071ee559761328f0aebde5ea12b4e612f294f4978659b6a6871962e68547bdc40ac52654d2f0a1429ac568fab125e4f6960ab98a5285a9bdd6709046cbc56c968a12e28a9749cbe120a140c9478c1c2864b531e28d0d64999a126ad78cbe5b13)
(k 6 8 0x66c942824facc9392ab44864a2cc46a4c34a5f2583b14568ad5e9072f24cec32f13197cd41a48d4792f144914e81c5272f55cf58b09))
(br 128
(k 7 10 0x2847d0faaca5ab516a9a83eab2874bcbf92af42757a9689d1a44ecc66ac527e4b45f9eeab08d1aeb59ebc61e494928f74d4b4468a93e8cb10e9b5acf636f509d3e854c94195524ea2d7e22c319f55a1335054f9687d10eb512f35d6abd9ec6c17a7d429eb4d29a46c9d5ec9536cd)
(k 7 11 0x19b250d792ab41562453a56cf5165a89d1a41dd3a9192b14628cd92c0c2fc1f56ab1a689311658dbeba24a9b2528b668cd3dcab46c5a850d368253cb58d85acf426536cd78cc43e8f1568359aeb51f67a1f41f5831b2ad7e26cd746c4dbc59b25878cd4b48c8cda096a92d149ea5aab15a3165af118a26d9a96ca626f5))))
(br 120
(k 7 12 0x1464996628cb38ac1c59ab426297d8cad146bb1762727b899664bd2624448aed472d83b1428ccd44cee839612267741cb243cbb474ca2449f4748e9956614b3cd3466c3d395c89143c51a273911a48aed8a0a9d2eb27944d5b0d)
(br 134
(k 7 13 0x161304ad236d70bb96a5c10c533c88d15a539e4e64c43cb5c214f35b498f708ad6e6260a3a306a67959c3c28cf71ee8994446d0f988b32ed82651772db292918a899ee5124a2067298939949944564a2a30f35cada68c549652790f215a915da532da98ad172af262c54693d3dc214973cacc12eb33c947378eaac5da1e4c51a1c53e8e9820792a739449cdaeb5)
(k 6 11 0xb34495a62973414c42d4c12ac5a956d710f35d1d55acc5986bad50f3992f25b1355cc5121614b9cc50566ab568a543c898915992f44daeab5c90f0a306f42acd13a08bb98aad8b09))))))))))
(br 134
(br 95
(br 118
(br 86
(br 137
(k 7 10 0x99789dc9ba2c29278d1e4e2c45c66ef18e90f0f74742e4226f3526f0b0f19bc7478d1e634305ce8e51a590b908a3be442c7459c2d4215187c745588b3a8b322d334778c943c68e10392d554b132f19f95f5541cd674b7b885d2d5f10ba2bc485d564f11)
(br 105
(k 7 12 0xcb277252772b063428973491a1e3253d8f15e8ee534509e32532ca74fc9c2863a14258cdca79dc3c0eb4d5094d9096223c7722e6e22d96ff08f288ea4fd27a683f91e284ee45d366e296f713f270f250cde4b0b)
(br 89
(k 6 12 0xaaa3299bdc9d91da9c3d07276a9a06454589431d8391585cdc19432d56221574e90abb9a4f920f5326eaac2ca226441caa89788a8c1d0b3dd4325)
(br 129
(k 6 11 0x7fa4e9f2c488ae427de287a0f2513a4490ea7121349633711a13250c94a78e9378597aab1e27f8f124a53c861e48490a34b124b0b9ba2c889e2468789fd3218d3e4dd16cb)
(br 153
(k 6 9 0x1626307b859dc51cff39a7c3fcee1427755917370f252ca29087988839aa54222c3b8994fc9de32511a788730f2634b8f71632b4e885bc41f62ab145ae44593ecb)
(br 161
(k 7 11 0x12742e7ea90f221ef15ca2c10a4ec9d372f8f143e4a1e28b5c8a113f276598c7888f27ea218c3c48a349dc9f4e9251e2a71e2b9878b17f95117253a7ca385121d4e8b8392b25692a428b111284ea242795ea7dee73)
(k 7 12 0x12741c1fe4e45cdc879113c4a183c9422e0e49de2b90fe428f13fd16cb2422aaa7959214e66e4943594f4d25623e6f51041524f1a6a2214ef192a764e2c4a13c45888578aa3394961e4443d94e95d445ca4a53a7c1454e8b8388e8a790c3c445315ca9265a0f2717265cadee73)))))))
(br 107
(k 7 12 0x444b13c53313e4eb4d0b147070d39d939a987d4fc4490ad31e234d634d938d351c69c9e16224991524ebc499966b183d24209e24ccd32cd62264a916669ac67337099a4e9099459bc4989e2794e84593b3328c4e90ab3166f14c953250f1549254e8f12748b99888a247d1e29d51ae41f53a28d4b4c9525c84cd1cb97883c917470f14c8428eaf154cfe2313)
(br 79
(br 92
(k 6 9 0x468eaa120a3eac492854d473ac961e29a4164a9d93bc41e47d2f64a1f48d828414f199d1d531470b3ac4482839c151ac1)
(br 80
(k 7 10 0x99bfc5ad47a18751f4219a685a6c9c2654d3a8995a93121f2920e7ba8f33147a6a172742d2420ea1a158610fa9a964854d9585da1ca4e6a70754b89fa670727e69c9d0acb0770d3aca0a26d33274292923b6b21f531271d92739d1c30dee69c2ceb25)
(k 7 11 0x8ca0a9d112bd264297254653a5acc41d4a75490532d3a2f51210a8911242a4a7924a65a74b520c445396a069c9d0aa75480d2a732d0b274e843e4a9d44bc43c8794e90a196632aa9912bafa1649e8f053eac443c82c9d0a27417193d24c6256a782a14b22e2850aa2cd0a9910a214a7a2c1512c1)))
(br 135
(br 96
(k 6 10 0x7722c49d1d26a4a07b3749492a9285a998c3b8c62a6f54d477938509ec8b42c4c215422153ad324a4e8774ec4848ea4b491ed4d0ab308ea9ccf3b853d4d36598524b94eb3c58a3a34a9d1703)
(br 80
(k 7 10 0x2925250a54533270e64c9732b06d7aa0a14f3b15931d1d0a4cc842e93214f3d2261dd4f595250b1d14e253612155223b3759c1c1ec795a8fa07ad4d66b11ec3594ec34285c9ec42b0ceb4d0d30d3429dcf61293e8eaa91b4856189d11433e9254e528525207fa5cfc2193743a89d63b25)
(k 7 12 0x1612648994e85534224c382c944c8fa4e5252b30544af4428891f48211af5414b2a904d94e895a8894c844cfc1650a8b548536932729b2122653c7452e3a1331d32c953a1524d9d49a845d4c45b0e4a9d5cbc4348e64d8d61b45650ab3328b2264fa2145913a4c99449d0a2a6b34c9f6920fa9d26c45a66262644cc74591f47b9a6a90fa8b53846a2d72b1)))
(br 142
(br 58
(k 7 11 0x125132b5484077a5c941de9755328b232c895a82c9125f54c4444877155889653a22552f109bd157509d34d5217cee59a1417cee59a66864dccb839274fcf734c2cdef2927e7bcc44ded2f127ea1ad61ee8e6992778899a5d464aa1)
(br 44
(k 7 13 0x2a443942272f554a342c4a13c6ea0d3552858223489aaa6588a7488935788b4c44f1548a72ac33c8753911559e5820720e631a16939fe77b8a534341d42851e2588f142844bc446ac67222c22d3a6308b5388b4eb3d82b5)
(br 51
(k 7 9 0x42a4b3108244a331108b4c853d0c93c9512f11322262244c93a268978ad44284e93337554fa40c872cc44d1659cdd12c10b342893bd4fa1374cacccab106d7a96a1dcb342893bd44cad425255cdcee59a16861f43699478a164aa1)
(k 7 10 0x14e4cb0492a847aac45898213f34cdaf550a346085558278a24aa16278a6424e77aac44ca1a4b10772ea849086558a6450b05ea40c3bd2c448f25554b32c4444b0481a4ef11663b8631dc7233c8aa192a741e43b9113c51699328791b54252421e86a71e33718288c4d12b5))))
(br 149
(br 58
(k 6 10 0xf35330d3a4cb2cb903cc953a4c9532113a4c97a5499e32cb917caa9e60f11098a151a3d90714742d3494ab2a8c9586a1)
(br 44
(k 7 11 0xc1276aa650f6468a161a1469986b50589f45493a8d8288d5a8549427b0d350a344e92950b0d0a5f2062d4c1448c14288b468b52068b226854d8b52c52e2068b18288d54aba2313182908aac462665972634e89d25c7f21542452ae838b5a6a42508a71ecf960a222d56279)
(k 7 13 0x29ca124e07d224d29d0ca99226275728d6088a9f4b95888aa9a26e4a6d1dcb350d5429d620ee85509731909d889325c8899728d6084fd0ac3508b927e7d58c144493a4c82e516319669d26c59a65824cd4d4e56206f3e90b4d4954337)))
(br 156
(k 7 10 0xa325c9b136b117a26e9b6096285081a9c9b5e90b5a8a760a248887d58982414f55ca344dea622d1a7c9554de1658831a7f3798a64789213c44586916669c2d2e895e9115488b2169b116a311a45aa57275)
(k 7 10 0x5345cc945a88549d3a42d324129a4164b21153938a922cb34162620aa5c960e1525328c3bc4cb324f5585c441ec8ac2cf70ef27a18c342e9a0f729838839ec7bb0c98a4212eb3a8c2e4aa12868889f87ba8917258393f0634e9de4e54d3f034c953a7722e26f1))))))))
(br 130
(br 61
(br 90
(k 7 12 0x1ea9f23427d0ab13141459ca9ab13a84d8beb14684f936c1429640b2a907328a7d627d14644c7329a5553845a9d8a44ccb27e89a9cfa8109b29cd7889137894560880aa50e202a918253e02a385a242664d8e69f4285308516e7f1d273453a825c7489bd4da1d424a7cfaa1)
(br 97
(k 6 8 0x48b14b92c46287fa14eea10ea8791140491668afc847bbd443e4280dac3b91695ca44750f539215ccfd1aa9)
(br 83
(k 7 12 0x1173b08d2069a90881304a122cac20e8b16b93a0f3f8e88b4fe1e2527395890ca53f4328a608ce2847710a284b1a6cfcc11826690a3b9119fc04668da4fcc142a7e4e17a731169fa14cd0b2a93061f231014295205580aa45c85533480ae486853b8bd9592b19c4491a3dd3f42c051621489112cd4fcccab982214ee4588b4390f29ea3a2c9ccfdeb13)
(br 69
(k 6 9 0xb9314488851d55277101549945ca269094344e1689091b090a589f444d22449073c5335c914559466287d244895e8752f47d21572112bd24280b3491a8678a02855496349)
(k 7 10 0x852a4a6a44771222f5532b1222e442a259a9f039af536548c54886d2454227c91112a909140b144091248af4df251a62854642d1b34c6bc8e9212f23216a316290b4d7219ef542e262843aaa421539858b9a6a4418c7366a7e66122cd085b35225cb5e4a7d)))))
(br 178
(br 146
(br 98
(k 6 9 0x28425e02404ea9912b4750113ad73783693b274da0495a1e0eaa1a67518ea2417a6f28830ca2770ee6f2a86f26cea30cda91)
(br 94
(k 6 7 0x4c994891f487a3a275ae81051995022ac7f449374ec69a473f42c0480889a666f449292176109b2bd44fa91)
(br 102
(k 6 11 0xa916628e6bd45012885740a4443c81a7cd74c89b0ae61a17294449fa8f6128e879af49489f45196612251264813f93f1233727ea4c3e06891012e90135d022247d2053eb9)
(k 7 11 0x4c9051d0731fc9b598f114688c0d16264ee9113e26ea3c861e3042ad03ab84553bc63a0de511e2818de5d48a2443caa0e6b31dd2206f215565d204166959bcfe24557559d63aa123a4cd3b489111444da042cc9f39a447a264511d4913f93722227e43272430f818a3a0693a45ae7d08b51c3fa072b3a88b6b93eb9))))
(br 97
(br 66
(k 6 10 0x132f11663ba84b11524c97229cb919e2214e672e5624645919d432b0997896250c3c5493229e22789429f0a4cfc8cc6e6e26e99a56a1ca53f5397291)
(k 7 12 0x2a4b93c5010a946a845c85ccad1d46ac45491d4ea023148d1fe5394987a569d508a4cfd225d087a565d50829e7e5d48963611424884693aa11274aeee37a44a21f42a4b28c8928d58d3427c913e8ee26f1d27e9bc3c914048623493a062933f549f562991221123ea7c1f5961bcb15ccad3a50c83a0695cfc48ccd1b11))
(br 83
(br 79
(k 6 8 0x215291554a4e69dccc2247d93839a7444b0676d32869dc0c1226099d0a35866a06671ad162147d122284289650b5513a7aca4e723)
(br 72
(k 7 11 0x4ac9db4c94d0c93aa243e52334a99fc8c57e3688c4c40e5640d0729a88c8c519a72b0a4c7647439f91d446275d1a649d0f4dd3f29aa99192743c2a63b3fa187722e262522a25b93d0e076b07740d2b39839a053620556174b12351733)
(br 142
(k 7 10 0x2c44690aa11e254903369331836b10a5090e3ec8cee991012e8a34c89960a24146851f4891e8c11bcb11428533a0440839a754211651a0654a3450a769a3c428d1aa100cce65f4e97a814284ad3f1cd0340a748ca158259)
(k 7 11 0x264235724cc44c128421516518e681116b113a428cd7c96234c50a8d1a34c46a8c51917031113053a73081a35215ca14cd22964204892428d2a890a35ea2259a0e7230e713162d310258c0cfb0f17a6690a17323172d31454290e9bc4d1b01))))
(br 76
(br 153
(k 5 10 0x12b47494a929113a5890a1213c63a8524536474915597c8e9295252288c4c2c4fa5093ecb)
(k 7 12 0x1074852948c878f18e9aeaba565452952523372569192b81b2c85a56085a6c745358a9191c044768688c4c26e80cad0b5181047d2463737085246369597d662566b9233713f48c06462574742e274f12744ea2a48a39093744d49489274fd491eecb44c609e22cd2390cde3a4dc1fe4681b2c2c66ea3c4e1e25291d2478cdc9bc4dae236b328a96c4c5490b231368994659c9e036b))
(br 153
(k 7 10 0x4ad1d182911231305954962cb035a3458a14ce235224ac90a23473a89d234889d53eb928a4459a22d7217ccb18c4e8c6b9958a685960cdca8c4c50b2e3a2848932c5e99a4e982b94f88b2ac305114d9565f44c5268e306aa95ae5226f1194a6562863a2e53e232912e8a92e44fa84912c69a2849113eb142865a748d13ab10b131d1c22d7289a442467318d7265a7e227d)
(k 7 10 0xb30d328cb3488d32cca3958ff4f97c25b23959274f89f5192169ae4879478d89d2ce231327e47686214c19b86318b0132c90a464fe56b910fa1a231322858a744e952535225d2169212b2369191cdc698cd122c591c0495a3648616274752148da8b5f52646b928e85c4e9e8b))))))
(br 35
(br 97
(k 7 10 0x1492e48e8a14f9233b145b7cac3a8b322d225dd3f3329a4b539a18509524e9ac39a9e56245074e428d344d54d46c44b199bfca6a061626b13ea70b29a91db89636fa18571ac46a9e9f0f152224c61133359848d0c80866a7523334ed16f7)
(br 146
(k 6 10 0x12b4cd432e654666a1d1c29a1deee5dd033fa8c8c20691284962ae8151cec9f8c11831b1af13a3a46f91828183ecec274fb236ba7c99891a1822d224fcce0e27291246d7a785e99b5544e8f0b)
(br 90
(k 7 11 0x89a8f1b0a74fe0669a272b0ce8093f3323689a5623c3ea2d6226c7323640656a3468d340c4a5ff334fe0c1623063b47898f72742850a449165623af73fe66632025093d14ea3408cb44451c051a28c29d02d34f8631cc27cfad340d633b0a334e7228d0a80a270b)
(br 83
(k 6 11 0x2a448a2cbd2564ad3f91a7631666a1a048d88ecfe262249120656174c191be41171342ac42ad222ad0a5485e9532b518912151611659cceff43e068d08519a36a2c468fa409ae46286ff819a69f)
(k 7 11 0x9588d2c67643e466b256234b19dbdc9590fa1a462c51d89d1ca3a7f0b13b48c91c049d90f91ae4d643d13a38b17b8b935e1628c4eda635d4d91d248d835a7e4648469ce616b928e67a17133ed3ca38a94adee11a5c9d49109e9f8389ca22913142453e8ea74b119680a34488754f83aa7c42ac53a555474051ab94590b1528d1724d8d631a7c4593a42ac4fb33)))))
(br 191
(br 97
(br 88
(k 5 8 0xfe29e066d0474d68d2c88523a8d244ca3dc87a569d21ca73eaa44752b2453ab3)
(br 72
(k 7 12 0x15115132a9d011010de3b90ea79c93fa6a841bd3e3bae40ca21c9c398cb33a887727e5a0b5cdcde43a9c4c952599fc4c83b9cc2e7e0e7434cdeecd14e5349fdbcee26566c50a7818730ba7f5982c9cc939bd3e9d)
(k 7 11 0x13a2a51a4ccac4490a215321cc6b0e637ae51a9f053a24991129f9389d4961e14e8913f42a663af10754e8629fd320e6b91dc1669aa946893a5745166959fd130107ba5d8a0819b51e751fe4ce56891f56a0ba92a247d21c929d53a0baa681546d538873f3de72a9469330859d49f218858ecb933cfc539669d1334fbdd0aa1)))
(br 88
(k 6 8 0x489729d10a4e843a15669910327ce611d2e4d6d346a9c39913598a96989f13e5989f99c4423d66994e9f418d0e698591022153ea1398a70e68f27cfab5)
(br 133
(k 7 11 0x1234d1024890337c9440cfe4fd03378b0b34ee9903bd367e4cd3b0fa5acfd522d53ed313a244a13e854902448fa9d23a3ea84274ca5098a3ea464a21ca911e3b8fa9d0ee9110e274ee854cacc0de32901359541dec23790a5f1427d0de24f4d3ba45322026b1dd6a0fa992141d4ee4fa244287d2e4de811373b91337a464aa3)
(br 79
(k 7 11 0x2645aa4a6393d0c3987d5995f16639d1c96304448fa42a64428fab531cac17c4e9bd663595f25692d344e9832939889222509f47b8a105939b068e1f5fe8531ccc1832593820546b5358a293a609cccb2aa83acc4e982839fe6b99828459609331824ec0d22252b5275027334d4f3b0864ccc62d46093b33060c9ca24889d4a502a73992d2433f1014464e6ba7446b04d723)
(br 124
(k 6 9 0x122a7494539650f06f599a634ca3c94c72b1294c9374fc408da3ece59e0de2256a3ea8c3eace8e1674792c4c28491a19014cac221c9160a4b23)
(br 142
(br 76
(k 6 10 0x44c60853c9cffa8a8f4348c1d4914790e3bccc10e3bdad661dc6b51877558c113f91a670131a1483a56495074ad6689a0627f019185493a60acc4e99a48aae666f)
(br 83
(k 6 11 0x89112c11121cca342a8491112bd1231573340ca3508a348a342d49d2993350d035593b0854953a60c8c2d6450dd3b3313b433989fc8c5acb343518274b248cfda681)
(k 7 11 0x274a11a60e68d305425353a3049d245566f04e9d54213a5d127598ee629d522285023e8a32026996ba8aa41dd22207594483e9132740a744a5512a33340c51eb3274ea84df25089788a360843aa47750839a849d25c44d012ca8d02b5)))
(k 6 10 0x1a6a928c224e6548b0a02731ad2e40546b50819fc77558bd51a642a44890aab9193f06f54cad4648d2b698ab0cea381a9c3b92b1730135901244e62455733)))))))
(br 22
(br 90
(k 5 8 0x1d458a1427ca98088b404b28d085445627d10a4954d3aa8478885a14d78098289)
(k 7 11 0x2c41751148b34609728d089202851014490a9f222915e89115224480972c14f9bc658c180897215728b46ccc3c5013051227c1d616c50de584fabd48943251524488b48889245f2588891f4508a2854f94d2561dd224ad531113e28d228546a9c2156250892961a1925aaa9291668a32841469a91628b11222449f50a145096280d844fd22284b990d344ce9a80c451ac3))
(br 146
(k 6 10 0x1bc771b45496d1864fd65425c9d456532404d75c94285087a7d1d819ae7d21e8e878c75562a31d60a246b93b48e3a7c89bc0d861b4939d4449bc40e6e939de1691)
(br 153
(k 7 11 0x2ac7d514b9182908549f4b9888b90b2338c67d589292c521445872b11a524a744899444a12c4fa2e2aaa7455c9fd1e228d5ca7c21582224549d48d216361474fd575ca3623011e22ae02405525554d3c4a2aaf014c89907380a344ca158229a7d58c7415122a74e6464c10fab142c21632c3a194757cf78d93b51e0e0a7a1a6f515269a11a3ea9d1328ea6ae49e89da8c062291)
(br 97
(k 6 9 0x2033b4fc428cbb0a2247491a6c9c42e7e0fa44a7c919dc1c8589129e362c50f16f8ea469b371554fede1526f1dc7353cac5c84894ede07748cde161235543dee13e73132469dd4f43)
(br 174
(k 7 10 0x4dc2c4c18ed0c30443e86b18ececa3a1e28e7e4fc8c469632b222a1881a36560854f94442ac48890a8d91a9c4fe1640ca39d885c4e5a42d0344e522cc53c0c85c4c9da8f43938b19583ea74214be3e87748a8c48aae46990a3878a46171d4b6862c52920f1d9d873474b1958a3aaf450fa5c99b3f43e468b)
(k 7 11 0xd340c4c91b2b0a2cac8ba3c4c448b13e8a9469274dd0b2307d519a689895d0d134b9e242d134ac89c6c69a2685cfd0a43d1b28b2b21f4328f13398445473f8192b1964750fa4a033b15f8d903a6cdc48cc62571b89d1ef2b5))))))))))
(br 124
(br 90
(br 96
(k 6 9 0x4de3b1348c7f9ee34ca395a1e4fd2c43c8798e86285a63fd375189bd1d0b146cf89ce427c29e4628626673d831a969d27da623444ca72ca05472712b7f8cf29ca3d2e4e52e6e73)
(br 162
(k 7 10 0x9bc6c335ee25d9e628c348d134c8bd26f4d2ccac448630827d589e24ad47508ff49c91a27473dcce4e4bd26f4d2cc748d869d364e2724cc9e925347d92893b4c5ec8d4e9f222929114961619ea330c67b4e361332d95893d7e2630d394966f01)
(br 52
(k 7 11 0x12b186266266594d53c3c9f12e25d9632ca744ce6ad10f4e4ad9b89b25d963dccf42e26410fa4483b8c689338870e691a26772266356891a9d3f110895192e539392c8b0a9e1e4fa0428d378da2622444c749f9394332d3744e1ef1)
(br 184
(k 6 7 0x512c4789622647b509b4589f446e6e21e9bc6e72555514e6568912752e62536565366e42ca1c3d230ee31c9ca679)
(br 41
(k 7 11 0x8ea8e14ead4749bc06a727132469025688180c2c8e9e24e66f13045ab5014c97b23028d34da4c46d4c91a26487534f30f0a5bde261e269d3511494a793853c9c93d0c22d3267c4d5a49c92c2d138089bd4ca8893d46a62628ba3d0e1f87)
(k 6 10 0x27f13264889e31b14b7ba7f2521f290e66194652da61a725b99258991d43e87271025358640546534ad39887202811f4c7370895e8a34c92594947102a73de9b2b))))))
(br 98
(br 120
(k 5 8 0x29a9c95a4e587270349030f2b54e1430f61c6c54d475684ec4daf25)
(br 80
(k 6 8 0x2d6630eea314639a9c2acf7568a39b915516472507f51e4646c9bc8e3a4de5618c7387c24424f74b88921ca2a053ac3)
(k 7 11 0x13744c5692725ccd4c9e430c46a9c3c8633f8ee998784cc95ae0f24ba64a756944469860e69d538a714f2b13230d4f0f33925265ae8124a13a91c94f2494929e50248ca322691a2d1a234599e5132362347998c3c4c637234cc0421c7a4088b329270f41de4ea59274ad4b9c9943b9661663d35e96794c835e6e8b4251ac1)))
(br 122
(br 135
(k 6 9 0x5245589d05148ab6ba8b25a0ef4932e4709286a9a4628e8ad4e6e0ee3fc8d9651ca3d25354e626991521627d4c9494e942c30ab2645556ba494337a9a464fd3d2c33518250ce626a7)
(k 7 10 0x44c91b5c45946699864e4306731d8982652256d744555b0915a5bd83579184c9871d29e849314ca4445a2629c8b39ab637371a62c49d2b6922b62650c244ca1947d2b65b4909b918c64e44edad47371394895b134c848a3a56d4cb5aa6d31493063a3053e4fd5b2327256c4d4f27))
(br 146
(br 86
(k 7 11 0x12d3c4e72724e7ba1619432cc493c44a13c4fe23a8ac9d0b55d0c8d8a5bdc4ccde162971d1224e8f299132f193acca382ad3b27858bd2adee13f67a849fc46aa1334778c4c1cd155582f4e655a45af23)
(k 7 11 0x89d2d2724e89bc449e5a78a7c88922132656086d50cac49d823dd273c94b48c52dee93a44ca0ba5512e2cb3752e4e455093751d132972778c749691d262999ba47012169183989933c5193a5ac13e9234fd2d129265834b0b34cc9cf132b5c6b8991f44f94b48e3a8988851d3f329a432a64aaa5a4dd6669a46898089b0353788a891f522bd))
(br 138
(k 6 8 0x525133ea12911328093926522cd0b39b91b898b30f28dc4d3224689cdc9b9238090b89d3d16245431223cc8d135391310e9bc8e12ad)
(br 50
(k 7 12 0x12b399a65997c94a8b131234e82ae269156889a02a49e29d202bd13555ab69e8b12e559274dc3b8f3135984345845b5c78d157a50d492973744d011674f23a6b8a380d153a991228e85d4746939901549e248c3d917131224590e7356939444f11222451d1ce8622c55a46262448b2a4439ce46ad0ab4e522cdaa888c7469a270120254b34889e2bda2a9c46d0e888874c91d4068a4a49d2459ac3)
(k 7 12 0xc30c18498643c794b4445228ea632724e87bc54e592c24c8a78891d35c61c3de28918653922cd0fe334ee25c9ba5acd458b12aa9b99689a461212d44857e26510872ae37554b522730512ad22cd53ab4849869691a445128089923a5261ec378854b0c78a659a2ac1e48d98a022268b2ce9e99089acd23095692d23461c048494d61a843eaf68a55)))))))
(br 136
(br 90
(br 128
(k 7 10 0x9a8746856c2c873aaa44d89b85834e8a81ab53e27c77469e40d7333b83ba1c549170b3a89b27f03136d75ea244fe3a93885987319689fd646ba4f3191a6496a0629c4bcb68a22c9928dae40c93a5b4535d1281)
(br 86
(k 6 10 0x4488345152d740c34d3b4f9a491a0685a6448cd340ca21dc28a7cd2a70e63b94733cc63dd171311a4c83b8d6474ca994589923552cb)
(k 7 10 0x45a26519e47899689a645e89728c2aa9d02670d2a392728f07266f78e90b33c4c63af78981a51d4590596750bd4d8874c89b858a389b5c4697a58889bdcce32d13152409625f3a8a317a9b44dae266a3c1cf717b0b0e66987381a9d3e7d2562047ba6491b3c7ba4681af63a51d0b33c8ebdcd78992b0e74344c5e8f14e99d4e89)))
(br 86
(br 146
(k 7 10 0x4b8fe892443c99415c9f29cf25a45741ca2850a714e99cfe0627cb37b887839a425c7ba0ea9a5879104870f28f298f1266f72169d8f1a9c1d16751534ed0b81842d539399a43968a3c4d0713f2778881cfe4641c5e93e59bde9699)
(br 83
(k 7 12 0x3faa41e57a439568b0e645c0c89a463c4afc4c7999854a34990f28b32d144e99a4b434a74ca40c81d5443c4c27dee1cdfe819e4ab351198da565551d3c64e838f15768613f78d147ba7f192ae664fe460d2792ac8b4fe0649c99bdc45c1da62f45e9ecab22e2685)
(k 7 11 0x59d3c3983d9a74599ae49f83da7e8acb1968990a162cb1e24b45b18e0eb91214c52d7bc4cea57d233c50124296c4e9e28e3c616750f1464789632d3aae4cb15f8988d1ee750eab15c83c9d4b165d145c99689cd6668b2460791dc87328973aacc3dcca8b89955116650ee1d46545ccd9699)))
(br 94
(br 146
(k 7 10 0x11240cd7089999539fc04a369112116b91ee83a247d0fa8528d5415d222e4893acb493852e669f1131d7b95523a4fd2c226aa1f46b14e9753839e4136599474b83a5649c51d3faa94742e970708912e96f78e8811233f95681a24998084292d45a65ae65)
(k 7 11 0x7d4fbfd0b0fa78ae409096685d54fa757bc4c44d234cc041af5f89865808559ae8d5c8f72640cb1dafc4c96c041e516b99a84b93e7d11d35ebf1304593675a39ae22c7d4fae68b330fe81899a066526681a152b3388912c468f748cf221503aa927789663a4d432d56020919443d8e6793c6674511639c0d3ea7))
(br 102
(k 7 12 0x1aea913b57c872ad1652c83d85669108b8083c48aa72e66a1e24399e4523a809964a9d0b280839a9c7d4f922464f15ca144ecab3290a195522028511332e6661cd43ec953a1e44fcb572811525c91324478ae48a4048cabeb93c4898a35c9f69e0fa45c4c3eb2ca2c0432cca44cfa9109d3de968caa44e9360e6911f53e3c4549364fdf4202a3c2d367945ae66675053a7d0a4b4ea4ac96a469f35e4a99)
(br 146
(k 7 11 0x10b1d41129dd552351ccb1d0cfb28ea42ca9a17654c8a3a77554b603270b308b3297275a393380861966a19a70b25b334f93f4ed3311232855accf34b8ebdc4c84cacc814884c9e44cd552d4f92d152652e4eb0709da7e4e4fd3b8387527d070eb13a388914b44c9e3af1)
(br 58
(k 6 8 0x20c4ccb404aa9552073f659553c5724b6268b0fa166261e28b5c891a2e034f059378633e92b51e263dc459943ded2969f5961e48d4b4a299602122478fa9f23278a2d7333)
(br 66
(k 6 10 0x3490346a9c29dfe83b0c5399e7f99c51d864ca262043c44395679408872ad1a5953c744c9861e2c322c289cd4e9f2465548d45822e275f23693d55235393301)
(k 7 12 0x2343fd8634e660891f6aa51538cb29d329f2661864593c0489a025c91625a78a048d5388d618319164fa253244c489965c92d80ccc556025cb0c34cc34f8ee2568ea028127ce61e5554660609fa7c9de2a722cd422665a6446a9cc32cc81a2eaa41c4c91a32ca761c0c0d2a77fcd65626422def13091459864cb2c9d956244d24ca9e3a29cc322c45a3493a8a9aa660265))))))))
(br 127
(br 94
(br 128
(k 5 7 0x8122a8b25699a14a226491c248accd1a29c990a71dc6b42cceab4d)
(br 72
(k 6 8 0x146990e6558994d917330fa28d322469f4761209b4fdc5391534d91655d5667490858483ace44e5159999d16b9)
(k 7 10 0x22c8ea642f9e49bad439834a9cb9459232b53943ed615b530be5a9729f31899246a72e44c91653ab40e645d0d4f0f07353cacf251095a668b5c83e97c3e88b56a9ca234c5693f33838539735314f032ab332a699bdc99916d39cc845a88b2d6164dc5f2e49ba9cce0e6a70e65f172539e656134b91165354339a9e1e5244c9344c96a5f14333879146b5287512ca9e3a81)))
(br 88
(k 7 13 0x10a8b04fa149a27cbe2157343094b0e56116c38ec1c4284fa161210a8b618a927c8b4cb2c3988494e731d4994f899cdc398854554540c539d88543a9c1ac6d8a90a34d3340ceab91033a90a2433b4de2acb45ab4a1a6650e3a958d34f90f1171d0e669917399b89f26c2ca2c23ac114359a193721e72735390322c83ac32b25a339a645ce42a48b67c7596b5)
(br 142
(br 90
(k 6 10 0x266659a465a644e6660d33bcce6e3dd964dccb4ca8426f333dcbe6588b21d2953a044f9324cd024ce6e164892528153b0491a6701)
(br 98
(k 6 10 0x11b4330c489822369aa7029d374ccf34b2169a42453d449994ec1a1a644888197d013c93350d562649d6188199c959cd0711960d0d4e81)
(k 7 14 0x133a1cd46528501098cde661d5861034353dd44de02509330b250b0ceb4d2125389b83197e870929e6ac107750982146918c655c24c310e94956a72124ad3353a85022af3324699a9c53666536470980a1452c9bc068a4cd439a93130491a67014289acc445a450132a649c90a2450199842a72910ca8161842a454e48532cd13732c99c0516404809a6120e64595691538ab19680a2d32ad)))
(br 148
(k 7 12 0x43c4ccac3488b146459651a20586234c38793e850fa32d3240c518814f97d867509ca2cc3489151399b9965ca2c4eb0d02196519d4854cb345389d29d860ee30c489cd02a795b148793e27c4fa167550830e564f97c28c73958a69cd3ea706987a5661b2d024e50f27d82b5)
(br 154
(k 7 12 0x81a9c53d3450d4f0f2126189d95643d0c1e61eaad353953a442d48b9b972c116a5361222ebe62891d343bdcd2b99c0430e9227c775399627d2b13e61c3e622d487a7265315820c1aba9b2330e029909a50d4e6599a5a842982a70a732d3b09584538a76296a8cd36561864c934b91865ab2c0e661cad4fa694f42686a78792d07353ad67248c99d5cc512d9cad60281)
(k 5 6 0x2435512342c0461a16b50ee558cb404c64dc8ab2d0145ab4619014aceec5))))))
(br 133
(br 94
(br 146
(k 7 12 0x852746baa4992d4a3a3a6b9e4a39ae510fa5ca723de3a545ae8113a698d73c83cd1e5a07d288791f4654c94f49cd25cccc5cd36ab212a208a3ad46aa544f29392d0d3550a67915599ca60e26c8b1f450d394ceaa0feb3a5a5a537ba44aaa464ccd326723a784cd564e2cca7aa69b134244b93a8d24cd566f01)
(k 7 11 0x27c59a5c3da4444d229b272948ad90d3c9f83a90ab97b83c4d2b983856bc42469a9ca6c146622b5e255602859b890d5490846c8e3631673011139bbc69e8b1664752d0d632c1e92272a4a455115a22c9b81cc66e4b6261319bc7489ab5e211b3726af14b41a51d32d56029929289851a073744e6223a6513513788215a6d74e602b5))
(br 88
(k 7 11 0xb92064885cd35a6751664589f69a14548d726e4cc756665025cca8a935455229959853d5d8acdc78c4c21515a69153aae516ad16610a24f554b69289acd321f50733c476ba2451591a0737246b944d1646d1508da6a0e22e6f1d61bd422e726b89b1ed0334d3e35d071d88f34c9b081a52599c85934e3a8b9b88b4e626b5)
(br 142
(br 146
(k 7 12 0x1e42a64e224a99bc0462a4459e4e9b8b334e0e2cc9f7ba8456883a6ed34e8a333c6534d6a22c8916645912cd314ad48845b144fad58209da76ab270b393a662b5a737809a43ba0613d6a40cca2067920e66859d2d5556d452246d513dd4207959b1436ad58249c2a733459454ccee59cde02990a128e0e2cdee918914066e81)
(br 76
(k 7 11 0x9ba26b54849b91a4dd6ac126eaac046696af12024c4a13066e4845aa0459b047ba869610a7aa74b578db483a46aa90748c559af3798902204772cd42034cfe628da7337789233c5378099459aaa20f4b5569289862ce5490774688b2cc9c94cab32cc4c19b84c53a65226ad788c54cc315559bc6e0291)
(k 7 11 0x4fc46503070ad40456a44c13c67e244c19ccdc62a26808559666f0a6a74ad78a2e6f33091668914e8a162848b14a920234d0248a746293a2769a9c9491a73742a84ea18a4893f1dd43374051ac3042b0cd3508c334d02284f1304810eed39b939898a9085b3a6e7520602b5)))
(br 148
(k 7 12 0x4948d1ea9388b83a64075214b96196b43495ee3d4b524f5583a7c2e434e9f1393832a44244b90faa1a78b961bd5ee2e525838b91464c99c9fa5a186f5339a6a1304328ea1174f7a89930c8b62a466f391325a8c513630516b516b392a6275662a7314dc966ea793b166494b945cce0ed7)
(k 7 14 0xc53d5553c448a4e9093f91d24569ae91921aac94305ae0cf3935eda284f18a94b3d44551659ab4468f2c548cdc918c59bc045a8b922cc34889f6093980851cd7b697d132e5012265ca024669e8b17229af1a3a7280b0c31603251ae9ba4a8992580ad5021ea9f35c0b3938eeada4ac211659a26ada8a446ba72c12269ba8e26f0344daf3109f668892466ef105464f3792c053335)))))
(br 103
(br 142
(br 94
(k 6 10 0x5a9170f21321085848892656a093a7e65429a448cca992068992c043c885264595a89913a4296666f1)
(br 69
(k 6 10 0xb124a1964211b036087ac656243d1b1032a70f349132578a74789524cb34494d221f034c8929034cd4e690ca997881654e69112996092523499808259f49b9965396562b5)
(k 7 11 0x2c4c1099788b5275624f53350b2c4c94eab08d5a8848795396b015692111ac112534bc53a27533099bc4f6b508584a35424850113af115a4e90a66aad32771e22b4552154e32c9d4fc89996f710a4cbc666037d653aa113266c0434bc64a264a10734292e4391b469330123634932f111e23cca3eac56aa9)))
(br 148
(k 6 11 0x13229e8d50bd492a06465ee212851ee81ad4b32b042dad4e0fa32c0d328489d102bd928534a7274b281132c12848487381ac56b0f0a32c56a24a46a2ca3819ead7)
(k 7 10 0x6bbd455ab50113a3344261e6ba76ca3d4ad4047a98235e6280d4d322b46ba644261e6ba0489972c1099aba9b0146cd45154d125879af65848892644c89bd9499929a456531535328d80af44590f2b59616b0f35cad84853a130f35c10a3e8eb4987a2deab1)))
(br 76
(k 6 11 0x16a62c2422c671dee2a2880a34f13fc6c194a77889d46e03270fe3e890942f506b5abc6da488f140cca19ca99ad4f0f212589221635335945a386d1ad4f072a63d54d28a3fc9696f7)
(br 88
(k 6 7 0x166819954d14232a143e84b1651aa6853c3d0711a29ea6f742bd41669a51e724cd479b88d21c7ba5cbe22c9d11e43a8596b5)
(br 64
(k 7 11 0xf14649b88553a84328429299299522cd1ea849439a878c6c37c1eea20e6b17c4a4b2a726653a8ea142853a8437a96751193c54e29d4750a169a28481bc64a9d266535ee4cd373b8531e280d168eb51ee2d480cac914e897236852749bc042d4853dbdd4221483a4e8ca529d0ca8ca454ec5)
(k 7 10 0x1012e2a327cc50b58093778aa4928ca215396698a9112743c6993b073586993b27998851224e94c4dd2b496b345a38854e5257ba84808c548853bd4439744dca77ace462853bd4c524d3487a060f6a751e0e29d378493b7b9073dd032070994a15428d)))))))))))
(br 107
(br 130
(br 90
(br 79
(k 7 10 0x57c9589d0713dabec19389b1627d0ae710f6a79fc0c274a31ce8e858d613da3a9e9fc05254d8810f2409cc3e8b2388f29b53c8c292368939448120d3e1649d5b1012890258c2cfa45c39c8c4592339cad4ed3)
(br 88
(k 5 7 0xa721e9fa6c1ecfa19e71165464791d146f51a67d1654e81)
(br 133
(k 5 6 0x4eb4c899a6af0389cd034eb3c9c8ee1399bb06064048b205a68f)
(br 142
(k 7 10 0xd32269da2c4daf42248b1239f9de37010991dc9b3889944bc41dd1226ce2112a71122bd2938a6d7a314894cb044491e4fc6b0e657cd71340c3eb4d3a29632cde7123c919dca8a02894c835cfc959399ec4d031ea95b4d4e202891f4a5abd4681)
(k 7 12 0x790a74591e4d88b2f53a7113f5193a33d0129d13459032bf135ea2440d4e2f5034d925304679ccf121e4fd9f034eddc39877658774c888a24715582ee02bd4d8358a681538628e2530e277111ac83995ebd1de8a891f6261f45799e8b5181de7f0132c519ac40a9da628a9d22d3f1164e94681246f127f11306068d)))))
(br 105
(br 78
(br 120
(k 6 8 0x13f91837acc9f93a9c93bb42ccb99f94f9194f9dc94a58a72e66a2e6761fc892c244a9c58ae67f17)
(k 7 11 0x22f610b98bd348bc1c1727f5993e27cf942c8ea1671484c13bc9457c494fe4fd2e2e1f491a9c8594e6f23c4ad2d8b9498d9fe9e4f535879cc1fe2e8388093ba4d3e3622f3d4d480cee1e20412d4e29e32c10fab124648e4b019fa1457ce2a693b44cb913ecb8b81dce34d76837acc534de8105d398733ca7d4e56442cf948cd4b095158429a3ed73f4ee4b27))
(k 7 10 0x8e92748df2a713e8d08b558851e28b53ae45c8a33e89f94c389b54e122b31272bf2b4f9f5dab11da3e876a2e45e17394894f10b23493a7ae44462e245da8955876a444ace224a574e4851cd227d127769118ba253ebd))
(br 70
(br 129
(k 6 8 0x2f6a24ec9c464b6316473f0b1b0c3c6597a32cee45a646593632c9b3b93e1b418a819f99c3d9464da754e18294cfd3b27e67abe1c61f2b10b8ccdd175d)
(br 137
(k 7 11 0x71224a70c12bc919cc5c247119f8b93149d958a2a7f111824de7e2247d1bcb957ce62e810852ed4e2c2af132af95f118baf43785593e7e42cf157895d7e1e8b17276845ae55645ced4e91d2447d32d3277)
(k 7 13 0x2bc42a2c4e4f14457258bb413a81244c12f89f2bce20e29d658853c457ce44fc45722e563171da1dc8b878a73b64e2bc8b10aa73b6564ad350af5c8b62c4af38ce62f830579f62e538389e2c54593ea30af27d724dc1dde22be22b913a5793ecb8b9371764fd364f8a7a6cef010af3b93ecb4c8429722447f1e58a49cf12153a812f449a7d4f23)))
(br 85
(k 7 11 0x1668c8ee409251ed0b3e5221f2859c532cd1669fa1e224459c453a059e9d0e222d1245d0b0b992839a754f23173134089f8b09e473668734ea0442d23909dc9c99a8b4cb144291226d173b522274912f86fa7871224246a78ea044d91291878bb0ed44c4c38a4d5ebd)
(br 55
(br 89
(k 6 11 0x9ca22bd3045ea6c4283cb357260896a36609113ca24855ea7c2d6a76087922c855ea641cc328e244c9e8a1c4898e8a77a8552d692c757a49c38c1c408e325668c10cd49cf19da7c3890ab142d729d)
(br 129
(k 7 10 0x27c9d1513063a26d622753e2b72711737859392c2a38ef291972349ed699182888c18e8f65889d055a68f62763ac54091d1127b5e92b247274fa9c4897a4f96118b2b4c95742d36277271dd2b26d3b25)
(k 7 12 0x2f4bb0c54097aa719a2458a2457a9b13751d4549cc617693b14cd408f95e8ee990bd204f614e9297273958a5c3d4f26cee9d08565839c9c2af2b3996193d7d4e928a3dfc5153d889975f8b89390abd112cd0f14e99ab919a9b05953972274fa73a7a7c8b98a42dda20439976bd538811f26317657af4772be85a2d3251d2b15e770f187a2d3b13)))
(br 60
(br 118
(k 5 11 0xb917a7b078a22b9939214465652e2e9f42c57e56b1095ac478d2d3ea3222274f68596313)
(br 76
(k 7 11 0x9f1624f9f452d0f598b0c9d0352ce244448439a469691d84fabd136b0843e4e91d856248e2243d23163170ef4b38b343ba9e2070f12266c8ec22473f20691c3d3606b26c931ce4f511f285d84b0af48791d5191d42e062451d919de96c5)
(br 83
(k 6 8 0x3e4229669f0f6495114fae48dac257d2388ac48196640842ced030e635997234fa740f6b940b1459a4614b93d864a1542c9131d60889d7c91a7e22bd)
(k 7 11 0xcd0a22469f66891a7d7a14691a7c4459ab3589f42467d246b94f8a326d8a24c818911456691a7d7a42c9fa1f131465c8f13bc8c0f7615467e9da170309f289f53b25122125a5a4d7a518b344459c9478a22b92222e4399c6463051159af53e0fa9f5892553448dc43887729f271cc409234fb364b5110248d843e97243d66b120eb0a9a2e64a534a8ac32529bc53b17))))
(k 6 9 0x22c4fa9d9a29d8a9110ab11da9288da2ced13e7cc9522246770ee45ae448cee459da713d87153a748b916538916283b9167b08b38a4b1d3e48ea653a126b3264ed23666a9d6265)))))))
(br 90
(br 136
(k 7 12 0x3349fa9c99823ebf3f81b2c668bb10b45b366613f5b4054657e272d09f6692714f1b518872c44d91e4f916cd9994716257c7166cfe061573f2bc4488b99d7e26f10a74f8a7678a7608a326c2f93e7b9f865ced332c210a7121e265888766cfc29d133d7882668ecf2bc336a63bd3c4c88d5191d234279ed0e2f4af4dcfc66a7e032305493d42c8cafc4caf94727808a92c4ada8e0ed3)
(br 118
(k 6 10 0x52cf251a27531a689c2c27e9619679a989f6988951a26411a611a85b4d0e33d4b34d465862671089a990e46d462be47532cb89bc44793eb1)
(br 133
(k 6 10 0x1071325ec9440d325e9c48109b4fb04818a9205a667a1c4c899678814053ecd273130c12074d4e93e40d2d2065b52c46d53374783a8f23e8e293a7d36b1)
(k 7 12 0x534c141c4c91328d1a5e87d11aa723d6226453af42021cce35943a2614f3551a3426e21e92a33e8811ea51a354eb19189d0ee608e2991466689d14ea3348f6810813067a246a751a268d09ba4654a8cfa1ea8d5391eb19486910f81a6428dea21f03989c48188b2f54e8990351b048988d266470109d2a491a650e116a72659a2368951bc45391b54ac63acf))))
(br 105
(br 118
(br 88
(k 6 9 0x12246ab424cfa46c54539114e4fa27446d114e4f13fa45666509f8c87913e9fc64fa18c51accca0c68ba7d5a85)
(k 7 12 0x19443bd4891e442944a694b49e4a9108513f2751a26710e64964f2127627e4e4962e45e26f1046de28521645d3f4b3c88f0ee9d27c8b10b4f9e64257c495e31742e26ad0af4495a222389e53e2aa3c9c53a127aac4c7948af47a8a344d19b090b24ea344d2221ca32be9fc4e222171990844c84a313da9859a1ca39dc6c1dc899f94717056ccebe8bc4de2a9))
(k 7 12 0x99c84f5948a5c1e3a9d23aad09d2362eb111783841d16929d64245e2658c4424687538a321cfa609334a453a6687095a14e20773ca14fb4d051b065696885091406d3270e34b3c94f4fc2cd220ee8760d2cca27f1378c953af9027aa67e5793e928429733d0e2489834b0b94994b215224fc262e2bc9f099a535590d3e1624a9d1254f53e0a2c451b13549f41c4918b88510b1788a25f2bd))
(br 120
(br 118
(k 7 13 0x4fc9d4844e9e4b12770708b9dc3c1e69658c5c8d90f46c93a0e2e4ad92d2cf223692a7493a1ead9086521563530771175ca7cf22b49aae67a2b4928cf8da76422e563331324893a5c89d09d3f99454e368558acc9295f172ab52e2e938ab8da8c8e84cabe8e2c26516645ab6be15f478d89d1473aae43c95e878459223c8b242cfd0f55ab64a2bf334f4196be55cfe2313)
(br 124
(k 7 10 0x12749426e9989891ccd0a29c8b8a92349c10e4ccfe4655c4e4aad1320ca42a9c42a664e14e45d7c4cd0aab2662629c99918baa15118bb340ab929e4cd28e4e22d331572589821e7e3ca9d25918934cca319a22457a362622547390ee56c962ec5)
(k 7 10 0x14e8d0891dd3a66a6453ac44e99a58c5c0e34d1212c66651c6d254e9252c44ccee44a659b1d23691891a9e7a24655a664224a53933230b24291eab898a7588a329c428ca22ea7cd4ea9113322e89a674545ab44d8b92b432ace2e13e59a154eb115609b8eaac6f38a659b11)))
(br 85
(k 7 12 0x87a16a68dcf448d2d1304ec4ccd9a8f53348d948f54063acf13299a263369e44d5e67c2c3ca26908ad2a4b98c92144e1eed1538788bb169621733137232ce4a11f1726691cfca5917a9a470f43891b154615ebd27e5796b87b149fc962629c9922d174fc54d139fc3c488714ccb59af90f95686f29c5d95f2d5e89b1374f33c539333f075489332d4659b11)
(br 70
(k 7 12 0x44488922ed2230310799a2e13e730f29376d2c7a9522a66649853b3e06b122e889daa32963d4c52e45ca45019e9371c4b958881404c10c57c9da0cb8bbe4eda59e47688abe4f58bac52629d3d14eb18186296b658c518245dae72f93b6270f2262654f85880a650918280cf51318254a8c14ef540952b167851b149490e1ad320f2c52a49908bcfdeab1b0b2df227c538d610aa74391789af62323)
(k 6 9 0xb324d4d494b2a522f5294754e8b8ad0b191a3a8584b3c6280ef314cb1596256319264ad3159a1454d4e45e96c5a6be424b5344d2290962ed)))))))
(br 101
(br 135
(br 130
(br 129
(k 7 10 0x2342354eb124aa119a1e2cd4c96a929e42356a4c83ead4b9408b91723ca364223b434dde211af52e49ea72a19f5628b123494475424a52358d769227b232c23cc9d257893724a23aa7b5d0e429d162102154ba9d2d68d5387d11e3b9371d4c8a13143ea3a9d9289ed2c46cdd8751)
(br 63
(k 7 10 0x9d11aa90f73e9fe27c8d284b195877b5a644c93a264a12a899166a11a634cb337ac4fa13e9d12378a659aa70cd1f4f22744eb347d548c523a4f9f5323557227c3eb5543251664f89d27d720df214041753af154895a5d321264e9956227d1ac3)
(br 173
(k 7 13 0x13b1163ba643548b27e8f250679591651d6b3bad41c6c2236a22a5420fb5158c5c152551f4cd539324a458cb56a1632d8b8d592e0c29cb5264ee5ad16137252d4c7430de3c8a714e668fa5cceeba1e23c9dc65929610d55491d4ed446aa844b692a8ac62eb306a91b3b4942a8faa7548b91f5624ec4693ea74953a0b2811aa469c45393a7d12b3eac56ad3)
(br 41
(k 7 9 0x16b14269a2691d5c91d1c3c83aa74794993213a579dd1b4b13591a6e0f145c4e8e1528d264549e28b9de1c53840a5d721c44ba056a0e2789164ad1340d5c29c7d40d2d3a24c7d2348ba264ae46812cd4371)
(br 184
(k 7 10 0x538fa29c46b0ce29d10a8b94361ae4539a622d1ab10e60b39ccae2e41d2b61a84ab89355e5630e6e0591f526811de96b51724e92b3d5620699f50a66ac427ce2475029d5384fa74b92c58619a710e6154733889d13a933ea056a3d)
(k 6 10 0x548eea713b598b334d528f07d3d91e1f4a7409661e31d0e27b16a53a345a8fa813ba742754e29cb53ba6c909e230cd35497210aa758a7c378e64ad1e4d8a1c747d334ee99))))))
(br 124
(br 102
(k 6 8 0x24529094bdd2ec325223cc63bad43c902488b558c5c958f54aefe1e4f1b4828731b5a2e793c4ee99)
(br 88
(k 5 7 0x13e7d2448a8a745d0b5b29a4c99e7f1164f4938bbd47aa562847d26cf5b887a8fa9334eb6b5)
(k 7 11 0x2b4568992858b0918a56c5c468813bad445c8b8e298b555229d0945d5a2b717425422b421662c50a162c24f33d25231446ab45098b29152cf538ad12962a861222a1e48d9aab49889646b15321326794ca399e409e2695ac4c424a79a917428499c44692249ab461a2ea16a8791313ca6422e6198e7aa11328ba358a0cf98a1445a648125a21662450fa569435391e40d356af7)))
(br 106
(br 80
(k 6 9 0x12140c3fbdc618c383a7c21586b30b55894733e0630d210c39ea05ef1d2432316a286f761bfc1e50a1e6965884534def17)
(br 88
(k 5 7 0x938ca0e56c24498a90fb3d126b94593b10a48ca51753b4c5391e1649b9f526b5)
(k 7 12 0xb516a0fa975c95a4d51333456bdd525102ce529727d7225c8d1e55a21448cd3539868d54c8453859a5c468f29f5c9151cc7924c8b87340d168d22e975686b252a745c5791730dee975487b8f744d4e8b0cd54a3c7b99a975a9c425c45cf29f5c91722ca706b46b0c918f78b9bd520cd478e2a919a971177ba9d6a810ad8490947529898144e6ad13b4a54e61a2ea97b861a2ef71e59a91)))
(br 127
(k 7 13 0xa114e15242dcd2334e2e315868d0a76296a1163bad4428adb0c5d1a2125398a5aa048b96a8d11a2b53e99a59e462a3a29cc3468a6b153321132509172b5a6143699eca1b0ca5c756a30cb51869a96aa92868b46bdc4c8995ab340e31926cea3288b27d0a29d9a1a69f20648d034695b69a2d5a13a7b0f639aa4194f62b739585261f47139a0414e6738867cd51d2ca2d6ab1)
(br 103
(k 6 10 0x4e96a4c8b544c7bc5d1b350f281925899137b9133dd6b290499a43ba656a44cf738899236422d5e224a49bdd0350c7422d6a898a726c78853bc5ea8b9184ead48b0e645a9e06b1)
(k 7 11 0x9aad48d3349493246bdc42a2a232f54684e9ec9327a468fa8b1ea8f5aac45085094e9d314b540878a6462a847aa36420e240ad49ea84a5a35ee2443c4ca812659a1034e99445ca922d1af512650c38cf4f541cf623c9332ad5631d))))))
(br 127
(br 105
(k 7 14 0x11d6aaa46aac488a0a589234753f42a747ba22485aa1d41d6e3370a246ced62ad0a911d7ba849f6a8770b11194f69a83d2d267bc753a046c46966b2c428b5345bdd5b1709f588a10f21d53eb113b498f748b555b0924238922485054f88ea2c9127d6247490a7a9f5089122e9f0e24889ca2b3758846cee428b56bb450a0a24d62414b11629308f93bde3a0f949a1c93bdc3bc160212645bdd5ab5)
(br 90
(br 145
(k 6 10 0x932cd2d05334458ce26c8b24c67b0ac498853926b121ccda8c749888d474f94399aad06517c7d499361c4b12050ebb08d2051d3e50e66866cb60b01)
(br 155
(k 6 11 0x14b54d03262ad07340aec7c8818e8ad2729ec74bba986798e862ee06872a230d43051320fa9340b3414e6797753398bb8188f61854eaf1d2ec14267a9ce526b1)
(br 165
(k 7 12 0x18c58a9cf71ee58a4c2850a144b14787b94ea6a849d408819e4b1468452741553f3c9ef4d49cac7b9265bd5b24e7209bb795cf72721e4f7a6a2293959d40ee793992b818f713a669ef1110ea149ab4369522850233487256409e6a6bb)
(k 7 12 0x17610f0324e3b3f4ec23ce27b99b2b03b89340d1657051262c4e6669772d25a9c8a9a4c66963039fa864650125aad9d8969864fd398189d49ac44fd26cd25a40c939cc16564e461893a9a073f040a4e3a80c9d430399034e5165919d6224d9a4b445ce60b2b19d7c1dc47563039f9271767b9633f22f2da992d3347918c6694d4e54582c0e5615cf70a795d7e865b))))
(br 80
(k 7 13 0x8ec0ca59ee6a96249c5c8ec248ea427b96227e6714b35abdaac30850ea9330e96ed09f949f245cc36acb41774b8b8a192b81a7dda50c54c9c27467539272b61c14849da22a9907ca4e9658c5c7cc248abb6a642431bb6861763fbb6060cea70da54a4d87370ca2d8a60c6bb0a598d5a7f4c824df258ab4a5cac4c9f282962bb8b8672024f9ac4ea4d861627cab47cb161323)
(br 70
(br 145
(k 6 10 0x27cbb2b50115a24501628774c92b8b9e42b4bb3886291629a9d2222e028704ca14ad132c5a6854a9cc36ac8410338c76a24749f2ee4230c8b2a4458ee9980c142663a586564555ab1)
(k 7 12 0x2073f4ad3708b23b371521dd234b498872c606a703cd2cb9a96f72c5271715538842a967bcc427cd3215694b3dd720f34b3dd222151558bb44f94d908a97b88b58b0c4c9da2a48bd2c2a62258a3a76dcd262c4991329d22d6b162ed8184fd6d4323a15e714fd2c58cdc4dc4e95f4b90a228088b58cad8705))
(k 5 8 0x8b9da8087d2a32329ced4fa743b65616191c5ced4fac448d3e99)))))
(br 103
(br 145
(k 7 12 0x792850595a7454932ad13a5aa5216abb26aad4cd4c45c799583bad576485352a55a26aa92d6022ba5aa2f2b15250aed0182a344b88b264a778842a355a234f10a746c155224a53aa54207140e8e264ee9ea1d130e250c156b1d082a9c82a5d6a0e22c92b5cc15521528d25d5a45d2b12b3aaa44bc0d42d52122b50e5384dcacbb40952117468992bca70ce7d5acac7891a14f475ac7516b1)
(br 130
(k 7 14 0x24d330a94e4c61bcee12f332c34595c4c1de6614e8d25c8b0539da673d8fe4592e9d95c0c4984ba4e5623a8b12f2b99bdc29d5207694f51508a72567b4ec0cb6284274fa5aa04a94bc9c9587696a63a188b4ae6614e5aa043b49e31a56a10c6b189cdc2a4a1b993722293857a34979cd1e261c4b90e235622a92568ea74a690a0a73923b51464dea104693a7b22c8ea3ee61f51d37ac66717)
(k 7 11 0x1033d1f20a77cab663131f244deab111313989cac24c8725c7f89ab5f2a11114e9aa7c89d2e5021aaf950929444d53e4456569c976b15acb48e88d23ab53552781a421eb1714e22221c8b23e3ab59fc0d620ed4ba3a9d11d4e62e76a34ad252569338ead5ef1907722ca78e88ea1c8eac56a13d5a9431d0ee9ed1dda16b1d3b64e045ad42ca750e29d631d27a90bb606f1)))
(br 139
(br 79
(k 7 13 0x1c42b566793346aa84274ad3c99a3d51a35543230853567a588d54449166c641428cbb4d52b562d3037b55520f69734d3a23499b08b92e2a8a8a8cc8c5ca4c5caccd3408468fa38aa43e8795383e99a799583b9f5a69d0fa4b8cd274f21272b46ae6220fb2327ab319a41cfa29b2b525195c9e4214af3892b3eb4d6254483d14ed085338f257c654305)
(br 87
(k 7 12 0x1aa874cc6aa8b1310e58b0c6a9f230d2f2d12ba589cac66e2971d163399989595b4b0f6974e6264e4439633752d86b50f75a8f716ab1162d59989116a4694248d2c4696ab1272f761c6418a792c65614235be55a2843ba35772311a44daa588f70a661cce562858123c234eb1308d3896250b0e7244d3320446a84b18e8a92c49e91aa15dc142964b825ce30554c748288d24563399993927456a5cd6d3)
(br 71
(k 7 12 0x919e87995be47ba723555b3dd225d8d550cb41db13334f71266193799abeb11ee759585910250963378e8932273f4dd2d5dad42d562474d52c6122c48d4ad1d7bc646a9f2588c6618a2d2d5f4dd2653424e97113a8a72a4a10e6b130c5aa4c589422ccc34b9d6722648d25c355526f2049ea32a105b7b93a22c59afac63a111284ab3344d7705)
(br 159
(k 7 12 0x24c4e952c315a162f55dc8c26e939c89d20413d034b19a1c633310f64594e52d3749ac63a264935d8d55848993749cc489a4649c455ab507a48c59c650a48d195487b24cbb0d58cce424c42a1e3221c939bc749e053cdcb34650a355531d4e4bb37a8454942355222043ddaaa9274a590a1da8527a8449a7a83a32b18e8d52c4354b1458932fbdd5ad3)
(k 6 12 0x8d14226713142629e52e26469a354f2b0c6256b54643548d8ca564f68b05998284cf05598a969ce44b88c91b3154932264398a769a35621cc2326740a1489a5c7baa4b350c749192e508a73b5a691)))))
(br 123
(br 130
(k 5 8 0x59cce3a4ed338089334e568f0b393a3627280cccdf5f25622e6640586af)
(br 105
(k 7 12 0x495332670127e29ebf1d0931fc2667527a2e7ead2be478a98088b56ad44895a2c4a994829d62568a724c8b07a8f548852a47f50cfc3295a29d5222d6a50d7e3ad515f4cd22958214a999c052b5abe4274a147849ac49d2846a90a4e9272154291116ad9f9390b358859cf5431d2b6beed)
(k 7 10 0xa9893a6be4235524a5024acc71d093c75aa7685499622751134adf2ad089986af57c334334ca81808973355ab58882d59b012b51b1534ccadf32d0a90e2b510aa9abea19f88d2b493a6622d5ab588842ad49711d50acddb19)))
(br 131
(br 130
(k 6 9 0xc334c599a71d08b619a72b08b3b6be274b128566699fc9d9766993b61abc3b6be4b8539db2b51c53ced6612e2ccdf3b99825eb695d7c1c52e234de50ced869f)
(br 118
(k 6 10 0x42875378b13facc509622a6579de96b516627cf210aad11d4293ea10eeb59e8ad2cc9f58c64125a3a44bb116ad12681a669f3c82ca447b234c343824677190b327e8f1b49d62f1)
(k 7 11 0x7f4fcaf1221869f50cb46697719162b516257e56d3043abd861425899ac38c817d629340c25c9966837cfcaf58b0d6a0b5499290a148a1d4e28453ac6d73f0a75887f5096b5f69c749dabe30c43c74cd2b475356320f3252667527c458a2d2d4e5166692ab413e4cd1e4a13f333ab35e21632b474548b148b549f95e29ebead698093a5ab6a624ebe2c54b4ec81d7cd32f82c606699d4df3f18669abd6b11)))
(br 130
(br 79
(k 7 11 0x850f69d1327690324c548f51553b235392b61a3446d523b4fe2ccc348d0aa125a0c3388fb2b1ed3a971363b84e9464a0c72b4c81ed234e962cd5387726c7b18c4ac9b819275f769e41b4429c5524e9da1e4a92c4fad3)
(k 7 12 0x2849718691c6c509da2354e2c532790f62347b2c4c3958c380a7489a0659ad64ad132cd4e768a961d7c4b8a12d4809035d96c974b45992680a74284b125e06809e429cb58e8b580b4ed624c95aa43c8994bacc4ad0154b4e7625cd3272888a70d39cad4ed30cb32b0991f5524b96a20659d353a8d9a71d1325a869cad5259c06be8f))
(br 118
(k 6 9 0x919e936f104c66e8f5a82667f5304c9e4ff47788ad699dc10aa1242215625b28e18c99a589b2b6be7925de21e442ac5a69f)
(k 7 12 0x4ea5c4fa84b527a588931628f5a8b1264972d44e5626566bc429c2b54e7f27e46195194b52e6989aa9c21ccac30651de8e8e93f25091275860ca9153932cd1455384767e4fa664aad7889b264899a68d12366c74b11014993c34e028f5ac443363291823d773f5a92306b54b4dead5)))))))))
(br 89
(br 135
(br 139
(br 173
(k 7 11 0x3143e54224ef93ca1454931429e22c4f10ee7c9633166c6c5d50a10a8a9e4f15e8f912ef7098a14ad7c9e4f1628853160b4d0ed475ee0f1284ee3c5129f82c943c89710ea11e67a66842a85621ea3e93b8ed460ad5)
(br 149
(k 6 11 0x712e429df2769aaa10ed2b4d59b94e35572b13349286354da650bdc9ea9a5645c8f9354b12691f4f1834b09112c8f538a11bd735f9cc14545ee8294d4dc5e90a66a9cc57c89f285aa79)
(br 155
(k 6 11 0x4f4b12a3051393567a22aed2b4d55899b530c5489053c46aa841e8c5489e4ee356323c43c4fe795695110548b067219a829daf192d2c5887ca4cb982965173596695156458a4442c267b1b)
(k 7 10 0x5347b87ca44f1668d558ce52519a3546aae5621733982cec9a884cd5296a87b9c4589aaa71eeb99c850b0c1f6a2ac8c39ac1430e6af192d2c66a0a1a653c14ee98848c14b13365a0ef05928ed334b10d32146f2c673055c9052c47688530e0a6a90558a9c6a93982ae67b1b))))
(br 118
(br 80
(k 7 10 0x2447f3e43ba75032924f9297c92111492d26a685252484f713742ac6a62c676d3095bd490a5305454828f741653253e9491c49090f4d10e7bc94ea14e29d627bd4ca4a6e27c4167e6f21d2953cf50ac307524c895484f50e651d4a5a2a7d3f92e11d89a7f212563ba7a9f98269ca50ad5)
(k 7 12 0x10ac12c4089afa9d82589523d4589f4b94eb0c7c8892069d1f28ea15822e490aa438912c16aaac4f5aa5c8329a44eb0cd59091341489c241746d5cbdd221c4650e25cb55629715a4e8ad1f4895487ba0aa91ee82a74e214e4fa267ba0a856093d2529ac4c4d52923b39a9bdd054887d2b49f0fe429053ea74414fa1fc874e4ca9158b4c9e912328a758921173054e9050e222a7134c857af1))
(br 124
(br 97
(k 5 9 0xc55367a66cdc9bd2d1b1531fd2e274d550cac1953a3dcaf85b18ea67f4b89d3554343)
(br 132
(k 4 6 0x3cd0c98c4c4e95a5e8973047962842b05ab53)
(br 167
(k 7 13 0x4b5291e40b6794b54f430ef1b24e4e653130ada273d264358fe7d03c9e250d346994339939319ea9f0629a9d0e2448fa53af43494e4cb14c1258f744c7ba64898bd315ee2459aa755d7c4092221582589e23d43dc79629e269244225e248b354e2ca7a8a1305aa511ab292f4fa27250c4c62bdd3353)
(k 6 9 0x69cad4726a9ba57530fa20b434e95315743668811a498a528b1394c6267ba0a99628afa8456a2dab5d))))
(br 130
(br 97
(k 7 14 0x1fca7c6c25cff2b0e24ad295c92ba684e9fcf73064b4b11ba79354745cc852da187f24ca71424847f304deb903a8fb4d37c06575f25a1226ad44809269d1aac1938a6848d44f1405612ea74c510ab1142d525280b067a244850ba970fa1d50aa114d4e90a4e44ed34fe609bd733b)
(br 106
(k 6 10 0x242b92c44ecfea115224d722a4b116290ae6ba8b172609521dd0750c945587f0b6852a5421825c962508812147d224df8324ebe22460962d30fe3995242a8676a7)
(k 7 10 0x51c15b37d45033b0916289d1a6912849d98a815389d25c4ec84914cd745e9427893954583250715e9214a5724c8cd2f64a1a69d0e23e912bd12244b344e87d5e8792448966d1c4e8891e57a2459b3b53a7c6989c9bc428fa3889332a9d9ab1)))
(k 7 10 0x4dc4c9635526e38c647b8f7589942c53a2c59af10f73a9624edeaa116250a4a618c12e4a914e27cfab113d9d88521d862154e92a860e0a2851727907925e0eb18492144cb11a644c69c1d42a714ba8902608544f34b44d4325043a9d42c310260a422b4f24dca758c263ad5)))))
(br 139
(br 79
(br 105
(k 6 8 0x769aa5ea8c769aa56ac49a87d304bd9cc14285ee20a7f085416fef738842a96f792858a8482a7458b554f2b)
(k 7 14 0xb940a2258b3448af43887158b5452cb16aa8419a3cae4848b93cac5aa3554319161544c12963990b115e8c16a8589f49296214622a7668389125ccac3894e8507f1b47d0fa855888560b54408a758b34a8a2222582bd379331625ccacbd1ee910b1959226324a6a97a794b84653960a141f4fe4b8a74ac53ce50ad550c14414a7a0e5c95a795e89294e892b4174911e60a4e57a1e46d88ae59af1))
(br 86
(k 7 10 0xcd2c4559423b4d52c5a678c4c17b0b3e488ac4d54b9e44899a508bd10b1d2c5e269cfc1aab19685e9c5111f28897a915594b25ab150866be43caf432ac5e21e434bdc8ea226ac4ca482e923530bb3d9b91189ac5a67f2227b937588b196911245562c5e28f)
(br 142
(br 71
(k 6 10 0xd53341e6967b99a35563191325493a25c9d3a9026088ca5727588a5b1492b34ab25d2305092a459af1)
(br 63
(k 7 10 0x464304a10cab1b9c144e8b1669735ebc420442b04b1829a6194a6a74bd78869a144150ad550d7c4650234d190d34ec14e2256354cb0513ad35891327eaeaa3050f29fd2c769aad3509d46694241e32334ab16f92a734b2c49fa160a0ca92b34bd78852d43251e29d2f5a691)
(k 7 13 0x13a33522ab1da7a860c650a20a2b64329e32856aa84215422153a2f47748b4c4e8cd2f5222b6b99dc66c64f542bc48c92b41c656984eb4cbd29c4e91356ea281232a8a8466949545396aac4ad94ec1828f5788215aaa100864b19ca742b5543190a92760ed30d55493a4c8a927467408a9033a9e328550851916d514ecd588d3232a760c145ebc67e6f)))
(br 72
(k 7 13 0xc51e20a376b4cf10ab25c9a89c16730b01159a3ece69684866bc4d342be44e52e7883ebb5a6b10559a739858f134d633f10b769422f4a1222979693f1e51341d4910af92c60a2f44d622cd11132ac5e22c420e5ec465a9728420a9d21562d3958d33c5050d332ac4699e282af4465057b8f95589fa1482995e2cd20a4bb16727f058b34c59687cb35562c2b11f26196339828cd315e28f)
(br 58
(k 7 10 0x4441c60eb10d2859aaab12d26e94d2daaa12a252432c456228496ac425d622ac7f50d445cc45ab052226a838b556235430cbe3dce2b18c911222b182851af49d152d512e4eac5a609737b55432b1ee2f4b1968f75586530c54972d5057d2ecd32ac60a07d40a8c6aae46aaa4b16984bd3d5f1fd4339)
(k 7 11 0x1134bcb47bc644b8df051425e8a76ab4c35542142856991b4b48da5a7f1be0b5f1022666a12ecd35562226699ee9720aa113250cfd0a06558b34c52f451b4c42aac4150aa13f8b119a508cd969a6f90a36288966bc4194a7668c5335f21f43354e8907f29cfa5ca85aa142519a74f85c14df39))))))
(br 131
(br 130
(br 79
(k 7 11 0x429224e9c44eae422325a58c14c866d7c498bd336774b539e446d3f30494a15da30c0ee5b42a9daaa112b9d83049f0b19a5eced4719aa3cfee64fc6697b3b42e9619b3b46cbd13a5e8fe7128e3fae43b49cb0656274bd33676a7af9bca78a28ff7f9d81befe7d3b68e2e49d2f4991eec33b6be97)
(k 7 12 0x2c4a11628f1322645ea74e2508a730d6210a38912a72a29cc95826f1422644c98a58a5d1e25ca13f8d5187390fe4e91d51e6e3564a354548a358b36926518a15351444b1a3db46a9872b3786aaa48ea74b1699d43ca321e582285da474b130c4bc2c589868ed24b5a764963a19562859e51e3b4a3c945394b2849734e4b1d052e7294d3cfa52ca125cd3929db0b0a732ac4fe91))
(k 7 11 0x10b0bd928b12e4ad6ac44948b92b5aa3546aae622245da2c4911866a9c4619da84cde3b192162c48e93f19768859da6f1fc1fc3fcfe6e53c741fddaad23a5c88553a5a9f6aa845e92519a5ea7c92ab6222c4bd0715ea7c38ab5daf108f2be97284a78e8538ea2f5224955b3f14f5f888bd27e92c748e9627a97a911169292547ab616d3))
(br 123
(br 105
(k 7 10 0x27e4fccc5389f99d7c80a564ad3e53c4cd2b3ea7d7af909f53cfa23a4fa754e23b3f0894fd7e6695c142147d2253e2b51ea7888ab4446bf1d898aa9c42328594a9e56ed0999da9122276ab51e17aad3d53e12256a2c466728e95589bb67e04b97e6725075768915ece4495da24e915eab69f0b)
(br 130
(k 7 13 0x46c4b9113cccc61897264c329d3e1564bc7462c2d1f2714e27e4a6191d4466685cfc4b8ea4cd2525c99ac4f930c9fc2d2211eafbe4c3809251862174b215daa12162849161a5d3f4310b55885a148e2e4b105caae730b30cea494b1132f930c5885f7c98733079267552d88e55c6c8da4e94855d564a2969705d1d572ab9cc2d234f10a53c2f8fe4fc94f21fc76a7d2f2b)
(k 6 7 0x9d25cab0975e89c994ab66be453d5f66899a7d4f5e8328eacd55c4430c58a534f858a78cd53aae2213e8da85db19)))
(br 130
(br 79
(k 7 12 0xbd0e29d11153d25a58bd4c89db344457a4459b5f1269dd2d4e790c3085a5819a16bea76aa84669aa27861a74a38c3afb543c912cd5384c9f49294e895e85c5834d494af9833913a60b0cb6c2e9e1722e4be225869d10a449113c88960af4284b1428f226661d7d82d5959bc4e8f20fa7927499494be30c4ec2e9e9717a4ea4a53c28c94adaf4a7ac4fa0b16a8794eced4ed3)
(br 71
(k 7 10 0x716aaa49914e3c5329d09d328d53c879274e2b1156264f2c11720e31d30d3a275321cc7918697589d44759a25d8a34cfa1031d19af90cab1538c54c89761a447ca166181be4a53c7437939afbe4c366861a44379564ba658b01)
(br 55
(k 7 12 0x13713a6a885589334d182214899fce4a8c944cebe5949c8851e6575f538a74dd4d2a325053b55424c913391424e8f32bbf8c303050ad55093242d1339a799c8e89d2284e6675f2f89d132771a6893d6fe49539898d52751b4e66e274c5354c39594d495112c434e730b0a92c52e4d93350b545093ac3a79d444a566194e23aa70fa8ec967e4e456d7a60a64958bd33512a730ebf01)
(br 63
(k 6 10 0x910a92748ea459a1e497628a16a91d3ec949b881af8226d73757e02334c5488509131d24556a7032b352215532a453a2752ec3)
(k 7 12 0x24dab250ab6292553d7a9909350b0c388d5509122247d4dc4750aab33a02474c32c4ab48a9c1575b17a28583378ea02ae89112242902464466874b1ea2063285b5c7466ac4438fa408d342b554e1e4750d33ba56b093691151405473ba5651d371d2c24db564a16234d0b391323e9d44b9562647d588429c4a17c8c5182992727d85a469e5f)))))
(br 124
(k 7 9 0x2b499d7c8095b13202569e453b34379869295a2b5aaa115f4e95a1875f6a86aa7d5f132949115ed3d2e2b4cd55cb49c922146bd13d80a74de1013ca751e1253ca74448a59e4fabd4fb4c628c32f4618712254ecd8e8bd33522224cd2f53e2655af1)
(k 6 9 0xb166bc42847d30cea25aa134d3e46450b4e3ad51425592569866962c30975ea65e30b25a334d555913698a730d1d27c172a74291d32af41c58621465538b0a464acd2b5e311)))))))
(br 83
(br 98
(br 127
(br 94
(k 5 7 0x11d12b399264c6870f10a49901518670e2875da343dd1a474bb262ad3c84fd0a8723a569e686ab)
(br 64
(k 7 13 0x6b1867f16a3c9cc39a6e670398733ccdc5096a3ccae9a30e0e2ac3cd2c60aa305a188ca6f4d0ab82d0ccf1d12639903142c3206275422151a3dd6a154f259a686726cc316a3c9ce870f07991a6e2165621ef70e705a1c04499ee40c0ab0f40e9a931ccf29108d0aaa12d499a061547395c14959364fd2226c39cacaa79a6a0ebb)
(k 7 14 0x26e1e53656791424891b050bb91871212a13dccd87be494a9a4c9aa234918295a1074894260c1434ad63a24428e9a808b5a8cc34cd098ea847c91ab523a50e03059b8a1234790733ca442849130499416862842151a3ca469b1d0fe5a8f2ad12782a9b01919210cd4168701246818c113285a1c75560aa3ca7f4d0f29e99a2028d3551d82d0e1e77)))
(br 135
(br 124
(k 7 11 0x12691a3420586a12868714398a3a849e491830537438ec1454ce661bdca1a023889d78b3426485398c14dabe55e4626c9357ca1c8e7e2844d9ea8113a3c50a3caf6a646d39958b51e48aa34989828527298bc51713)
(k 7 12 0x1e27bb0c3dc4293a7ba85871d0819550222c8112b818948a34f919dd221033c516b92465d891a26f140d165753940cf149a451a0a1246d681a467708d389228b1254e62626e06818e8912358705060a155630c4998685186bb10549a464853189a2c899ee24e0a914689320542d5))
(br 130
(br 72
(k 6 12 0xc32340e76b4cd032d8b5d0c5dcce0e8b880a3aa1a573f53e4614b8ba6e8d246234ff3f15b4ad079f9bd867713748c7f46a2c1369d13a6f8e9aa2be5f1bc3fa2cbb15b40cd59fa4d1a81)
(k 7 12 0x717a85922d728d0ee991ee44e2e9f85cccebe811363f8bd204de142948a11e43fa3642b9334b32b1163b89d24e81a34f541ea22749960848d0330cb33f5084e9173f24689a067f073af99d031d045d3e669589d29e4da568112330e9e2474f3c8b0933239f9de4f010814c83e4c39391aa10aa814786191aa126421c9b8e8d520f1d2aa067ebb))
(br 124
(k 7 11 0x54d172027905156a02cd23a809314055b130c15187966a26b5061c9d2b9e895cfd4623af54ae26a11313355a5d89ea84c10f2898acd84cd9fc040a12fd0e7e60aec468fe071438d266c067e0ff313cab64f2327e44c871e43cb355a44c66a46bb22666ab62ef1)
(k 6 9 0x2447ba0410e9d3dd02a11029184ca3b3f10a5da054278844c795688d5dbc57b1722e244bb9188d2b4f75583fc5c42c7494883c7451c5d239f9dd42d5)))))
(br 122
(br 131
(k 7 10 0x3c42c4429628d8788169c742529321ec3508488811dd3f50a1c3dd232969b545d96a0f72c55245cec4ca06284b161c761eed0d59f8c14fa1e244bb5184fd76a90214df3fad8a11be5610aa1306769f6189fa564fed70f2561295263b3fb5a45a705)
(br 106
(br 105
(k 7 14 0x2a4a18e82b6959be7e94a8c94c4c4746d9fa570548823642a9569054fc9c8e90220a734f91d899291028e92d414db3b95bdcad840b3cada1e7a25723476422772b475ee57d1d48e2610ac12a290aa60b0f)
(br 80
(k 6 11 0x12b19f13126618f989c3c9c87f878328ab0f54808a2ac164e87a4c41482cae1e8bb0c3f983234fd7c8ba1e2a48ba8e6e45d0f6193f919294e6271d)
(k 7 10 0x2448ba568121e95b0c4093e54842a7d622148960929525232316b45d222a56313139619160c344e1e814291348848917132432356890c1490c8c256c3af86b24cdb0f54a348790f0adc3ce2ad21e44b0491a988797644b0491122cd91822ce2ad0ee45912c121e1cccd4e50f45a4626ab)))
(br 103
(k 7 11 0x12334c58a0b0f0856992b81c74828852c646205a6284b18e95b182408f9205433d1725a91a5092b40c1439916b18795b4d07ccac458cd7c92176d4c8e95b4f5f24ae0ad3879051da4752b82c3e060ce15667182509b487a04f70516a5090f609a6f94762739)
(br 139
(k 7 10 0x8296aa309f4ae0b231237ca3b13126919465460a2c4ab1224f8a358c159a4744ae0a9f12d829629ba570f61c6c21eb527a2d4f151aeea69184de7e5d88f4fc98a6e95c3d0aa114b8e84f19c7f1379faa61e1eea94f847a1ea15da35874d)
(br 135
(k 7 12 0x264b114da9a04a689ed4c27b5369d6d0e588b12ad9a4f43366b1b4e626f912181a262d458a430308ea1d6a55c4d8210e54cdc9c885a6cad864d47bd3490a26ab048c76b68712b7b95b438913052145ceda6ed2426185493ec334c549653b891458c334c6b534c14fc8e9e27d274852d2428ec0c4fa7e4fed6474388513ea7e76d3ad869d352120657da661ce656544608a91dd9b1b060be51da3ce62705)
(k 7 12 0xc111360a84b51472d09f60c8c2b71d27d2b9e93989b4c1c56a5091d226ab0da4fad58214d9f9dc56922a927da6ed09947440c93609a66d16a69a04ce4e43b8f936b049f94f3b93995b4d22284c114240d826d139a8aa576304adc0c284b560c8c3c4c19189127649b0656102489cc448fa934eeb6d34fc1414d4ee56d37688eb4c9f46c69cae0af7))))))
(br 92
(br 106
(br 105
(k 6 10 0x99c5cf71138b92945dee83a44839ee4ed5f3dc246bf07828306be6f8b88515212625b050b0567cac57d078893f11646c4e2ead2262328b58a0e10a8b1b495c5dee4a44091a3ec860b0f)
(br 85
(k 5 8 0x1052268d2847ba4445e26445eead1120c128626853b8f741485458db0f)
(br 80
(k 6 9 0x1178cd7d371472b11941d0b0f1379ea0e234850e628cde919587324c24e0b0787aa47f9052469221f2910fa1c160e770d65892b7b87715260cad1982854b0c9484d829ce0e9f)
(k 7 10 0x15242cac305130f08139a4661a7c174e61dd462569f107939dd8691133458a9a8a2218630e530f10f35c8e422530f89841e52930a6a1a0ec37b84ad268522c0e285338a94fc44126811dd0a549172118641c7749933445394da460a8d))))
(br 130
(br 79
(k 6 10 0x12b41cba6f61a741132337839a07113c4f2bd09111323378809e325232a287ba194b81a47113cb3491a06498afa9637cac16cee3793a48cccf10ee2449d37c1d868d)
(br 70
(k 7 12 0x13734cee8519e8b10a83850a167248d03272d330e421fcc315f83a2ed3888d329a30cd388c9d0311739133818cf49986445a68533cac459173ba0e20e7f9dd869110334c8b152a124445ac67226cc341e424f5352b6a19874d1173978c3c2463b85d95aa4f1a68a2aa48b1fe724ccff0ee2293b27888d317c1e5e2898f169a66772660d63c9664689a6d0b01)
(k 6 7 0x30cb110f404f621e512025d61a742e8f10ef013d962cd125808812249092137cad0f0de55c04f6bd)))
(k 7 12 0x10a54ab513678797fa340d350a1e8546ca4429e256ac42159a40458ab5a612245d3ecd2b5e227cf70a956a2e2b5ee15a8583b4d1b1111156856a026b998ff0797fa2e8d87846c441a50aff55887a143c91a0f2ad42c44898cd28d13a7a0e10b1356c5de2bd2264ad42163158c839a86819e5132c43c943251631587843e265193a3caf5e2ed)))
(br 128
(br 130
(br 149
(k 6 10 0x2aaec8509129a55298fe1873734e8aa906f8e93e2be9dc3d27698a961a744dd121bc7ccdcd3a2840a7c8d2a971514fa234818ead4449211c5592a9575663a1fcfabd112388770e649a7cf2cd)
(br 137
(k 6 8 0x2f46697a60d7c548ab5ecfcae8cd1567ba79dc335f20fe7d4695f48e7e1f5651223ebe478a35161223e99b6b3bc3c235523057a0f6b50c142af4a99f94911a57474eecf)
(br 161
(k 7 12 0x2ac2a63b2312146ebe2a5a6f70ab2f99e5d88147869aa455af49e2acd316554c8e7e1a68d1e43c9fc8e91d2447d91cfcee0792d5832334d3f2703baae4e4fd27157338e81e4ee4fc9c4295266cfe46ff07d458ee154699f51a0aa3eaf4cdb288926d3e2d491334939a658485266467d7c9870f)
(k 7 10 0xc390c3c27c4f8ee8d3358669c6c4f88b7b9ff3316a1c57a274b50e2bd2a8879e293a75224fc775c47f3e93f22c9f66c8c29aff998468bd8eb3c67a7b6708d4759e8b0608f31d679dc92982304551f4ee0fea94491d17c55244cd2996519a532acc14dcfe4737))))
(br 136
(k 6 9 0x33495a266f22666d7c0d25e9959a2342f48bafaa66589aac2f5468988533556335135a844ad59f2302a6bf1393845c4deed3)
(br 124
(k 7 10 0x2843fd0e7b9238989d2b48da468566aaca19234ac1e4af439e89a90b4317b2b7b854b3c9d1594c50a46af62611350d2342aad9b0f24a4d61e25b352be85495eed32a62b487a4669996862f4ff12b9bb3d46256d37b8ab246bd17a60d7c2f4ab988c13ec3c8e8a9abe87879591e55f4766ecf8985ea24229e59ab5)
(k 7 11 0xad9aa340ca9fa14d25a88716542c851306978a8d1abd13e7b99a2ac4288d54b4ccd2564de2611671a1ad42247110e6694689cdd6a78af59f1d115918ab05dab6469ca868d28650d02b59a92308d919565ad0e3a22aa19434394d265472314f99842b3686ab11d3dc55b34a3a1ad57aff))))
(k 6 9 0x354244b176c3c7686690e73087348ed28cc5aa3347b99b5f054a4c736ad2e22b50a9a875f0a29e57a66d2e22f11221c46911e512c4588d528d7e221e4d52c62ed3)))))
(br 98
(br 131
(br 130
(br 97
(k 4 7 0x585324ac5a95f1d2ed422849babc9f9bd2277)
(br 153
(k 6 9 0x2a347b699a22d727516a4c89b264aa26c9966aec2bc9b1fe57d2c97298af459321ab294ac85ce4de91)
(k 7 12 0x9d0ea2347948a1e9b21e9723a1518e97eca42c90af48ea1677a5a643d9294e616182389dca8a063ab52964c96a27442ceea112b47696495e21fc912be731722c1031d2fad48e8a8c74bd1de9699b9a4c11db99162e378509d56a1fe37a45324748d2429922e4c8de915e88ea167130437a441bce248b3448bc516a3)))
(k 7 15 0x5666f0b02b4a13bd2e6eff2161766b0eaa36193d102cd5a88d10b9c9d409785a64b512ec34091abb968c38ca1f291462b4997fa16878565264e4bb51c5de2bd21237932265021ff210a32ee7e848bb579dd86334304d2262a8bfd32545034b5a8c316a61cdc48a2c17d6a17cf761a06321228187c741868d2b61e22e61a44ad1031943d2e26e4a61f2545c95857cde3a4dd2287b0d42d5))
(br 137
(br 135
(k 7 11 0x2749113a48c94990b5a6d168d08f26c990d6b54089ca0491206c145c745695650a121123caacad45b54214ad3c91a18ce2235824c5295085da3c9b2f44d850d4d1e634c856944f128423d26c117627353304d6810962729b10260a3ea6635a91b2d6a9ce4c10964a4a7cd6d64a4ab42a3c9e91a4f4c657446d5e4611b01304f1a99ad16f9)
(br 139
(k 7 12 0x5a8f950951828f978c945a8a325c99234818287f2bd4215ef92f5e33924a2aca3285aa4dd058e8bd5685a8af50cdd2d09925cab408972bc7f5098248c14214ad7cbc6725f0f1568f11e2bb368ab474d52444d46f829e2bb409394b49cc149cbc5168f)
(k 6 11 0x2f437b543796a284972ac51d2b929bc23cf623e16b513985a650209b80a657b050bb4ae0a25678c94de246bb404bd4c8ad15af128495b04404bb2f91e815abe412e5e88b9ccb6162b5f2f7)))
(br 77
(br 127
(k 7 11 0x1f22028d5e85591abd3e460c748b431434ac448f3374bb543b81e6971d23b059b90f2032b087d2cf25191d82cde9a0559e6965460b1d4ac3ca0a7bc3c7b88591b2351a0b01a1a648795a43cad7c817cee998e89921e51a68994144cc748e8a3a6be542535051432fc74829ef0f608a32b2829de02b5)
(br 135
(k 6 8 0x26491a072520240d728d090aa2992a325a1c748299a7b9539b8cd48c3c95b82899669ef43268f733602f9)
(k 7 11 0x3e4a7c153920682b547c92b82b04859f27886f10b51d0237d3e0b250ee404812f66e335237c8ad890dae6e50e024764b3f12280d3e0a990a6cfd4f3b82890ba79de0a3350519aad20abb20b2b0cd4169e2029317680a8e7e777cad47c92d23b1985824516a3a033309922e7246d2780d0c57cae0af7)))
(br 71
(br 149
(k 7 11 0x3351d1325a98621e99040c3d1a21f2150b0c206967bad69aff0f24690f4dd5a45c90b0d42d5050d4c630cd5aa4cc39b82d499a99cc6327a66a4c66b0e1ef924a3987b1cc639986f176b52648b8186d6185cc5cc326480ad52705)
(br 161
(k 7 12 0x474618ad1871da59e2f912e1b5560ef011425350340aed1d5a881aec559dd320daa125d870508ca5d167c90182bdc3e5562d66e2d4425567716a61a063a18d2d41602ff1354c9866a83ca2d0916a84bfcc38e840c741de3a990818ead48e8916aa2cc38287726263424b5aa6398c6b520a8b16a4b86b50b0df30f)
(k 7 12 0x41443cf277102b50809e4879cc8118d3253439c2c8790b56ab23c99af95a8f945d0b45d4ca69298585abfc2d5fe818e9aa47501244bb0bb4049185901296991be3a77828a119b0119aad7c90545ccc8588b6a92516a8d3550b82c0c8e90f404bb142914384e932b521e3fd76a13582056a996690f2ec4c86d50994ff24a9c916284993ba460ac3)))
(k 7 10 0x5367f4b5abe451891a84fe1e450a8d5f1708a619324244ddaa4dc5cd2e9ac314ba6a6542334a34054d5abfc7f9aa212717c8849c4b99e850b56423e59b0f16a4fd326190328cc3378919867f0a330e72af8b848973231728ba4e1e202619334302467ea16196a4cd35ff05)))))
(br 92
(br 131
(br 130
(br 79
(k 7 11 0x51d0b22c508e6ed12e4594b2c4fa56d4b2964a539afcadda93092a56eda587d4b828eed45d0bb8a44a3a167737a8c4589b13a4da2cb61713cbb4318e67da58734b88b28e3049dbfa9e479cca3a6cdf330751f4915092e23c774684f2449984d1d49dadcacdec3)
(br 135
(k 5 8 0x6a9628b3b4285aa3e91676a4c1dd5f3e890aa4b145b4c49916c3)
(br 72
(k 7 12 0x4948b9113e90b37888bc5172d053a4ccc9f95d99ca415f3330e5a1a7819e8c3a692545ced30eb23b4c3147aecce532b1a62533324c8bb4d1a534234971bca614da74f1a645a4a76d6c459db598593345c8b5883ba358739)
(k 6 10 0x1395351e22dff330f658a8c6a9424692e932bed310a4693f49916214a1234eec30a9152a16188d6984d926d5049b562222d636d13f238a12d9ee8e09b2a48b998a149b54c322e61b4e5675))))
(br 135
(k 5 11 0x7940c242793dcb13e8792c5163dcb184a4c45b4c7bb0c8a90352daa24a27695a4e52d57b962ed)
(k 7 12 0x2c4ed0f2488c32529395b541bcc36a88bbd47aca51122abd17a379864f95ad54bcb41d53e5684bac44ba0649d3b4b69625e66793349089b2c52ead6ac6428d7a14628ccd45af6162f422d5a850f23346696d16379d5258884f95b1506f519d5daf10ea3dc85a4a8ba8d7a4fcaf57c92a5aafc442c4ff179583caf4b122c2e284917216a962ff0916a9631708f7b8f25888f458b18bc455ad3)))
(br 137
(br 135
(k 6 8 0x92ca48483c8d68b0ab849de52d52be3587b354ee142d5928bd274609e28d2c494b55170524e92a0a2a26aa4446b04b19a8a893b250791dd2250b5652ed)
(br 103
(k 7 10 0x4a4d53b46a8d576a846a880b34ad35556202bd4bcb44d9259586ac255a80c8c234ab1bc3b850aacea7b2f67222e3792f3909b378811c4452752f11958af80c14378fa0ee8d8b86aa3c4b9ae5612ebd80884b550b4443bc5d5ad3)
(br 139
(k 7 11 0x12514f3795f111a6788f14167e3555f3912e698bd78ab4508bd558d56992b4e44594669a44de44539788d5414f11e2ad0d542e0b399f854b5478c94469e3110114f655a168d829ab39579dc508579c49d8290506f4dd422af0b55b56721316aa22ab3c55a8f)
(k 6 9 0x9d82c4469b5434e226a888d7c34d1f33829f43051128ef182c94354ad558c14460a222912b5e2ed2222f61644429e8b9c80f228b55168f56c2da6f7))))
(br 77
(br 118
(k 7 10 0x35656ff3dc67bc446c4588d4fccdee4e5fe234bd0de60a7e4e53d5f0f24bb3c9cbfe570511a568cf206d53c962244304af22e728d1d442d22bd82cdc1e5053b97a1e4b1a983cd4cb1a1823583052c6070f)
(br 132
(k 5 7 0x2570f17a58c8c91b544a54d46962214ab1ee35a357a4ac2c55a95a5daaff)
(br 69
(k 7 11 0x206ff0f25890167c8c88a1608591c059e1334adaa674041e5aaad7fa5c9192340dff0f21688bc487831a152e14f7b848d3e173329e9bc8cde2568512b4049f9992b67b34f242d5d10a1652e33eba78c8d032ce42e9e1d59e203237fccd1b05)
(k 6 9 0x7588b343de22bd13e4e87727d9a4044ecac9f2457b0512795882cadeed52528890f4b47baad7a216f76a84fe0287b344eaf4578e65199a4e8712249d5e9be0b25))))
(br 71
(br 149
(k 7 12 0x135444398c661b54949176a8d52c5daa11fe3362276917484a124258a5dab190f5588c37f9da3fc359ef3b1ee7340c849da93142c36ac3c3e8cd459da14d8b8977f9ec1633929a4ec462e730de4b98e661f43d962ed22e0645c4f9627d13e508c146962ed4989f1bc4893a42a849761c146aa222748d152d530e0ad3)
(br 161
(k 7 11 0x116ab404859daad0ad1f4c38889d3546989d34e667d30e0a2c44893f0576c9c889113b63227c4ba2e0a44446c1456b55a6f70d51aa97968ed22cc38c834b355613e6aa2ced1424bb0e0a1870512748b548888b6aab5a6ff186588698f28b424c36a8f5354f72c5da3547d03cc85aa8b3b44fb0e0b0f)
(k 6 10 0x7fa2e61a34cd1ea66ca443cad45ac4569ea58bb487858a450199939217258189122d870507f2bd4226681aacc334d223fc849db531170330c485fed387845ccc93157031217fb4d5ad5)))
(k 7 11 0xbd126ed126d51fe3561e13e7313a6aa4cf235430e9aff4447f8d587ca6428d18628dda3b43a90a412bdaaa1094c859e3562ed319e929da1da37a7c9d13a6a9da1d48561a848222ced1466f2464994692911769e467b4cae14d9f9168d34c37890b3c22e22ff46a7442849b3d1a61a84274c12227fa2e79a58de9f9993348c6328c8bb4d5f05)))))
(br 86
(br 131
(br 105
(k 7 12 0x4bc242851eb513f3892258a2c4f6125a8459e48482a4b35b45c85aa22c4b9268490945c857a0eb5358bfc5a91622cea2425a9dca6a2daa5884992f211ee8b5ec2c1ff33458459c56a17b5392c445e9aa22a6a9fc6b048b548d3bd2cf24fd6317)
(br 106
(k 7 10 0x49429a77a896238bb422ce28789322e6e8d0b1768af06d58c241c5628b8c88bc241c5362227158a2e5a971253b94b2c62e1dc5f24b0f0a949cdddaa109f3988b08f4399a7324e621ac3ba1c3b871358f34b3dd421c4cd19b2d20638d2e22b5)
(k 7 10 0x10b2c4a1a071d117495e20e24fd523cd2d6b1102291a914391d22e8d42cf210b235e28754bb48b845a5c38a06b58e92513238a4af11364591e23c8b1e52d3988b12521cfe06b588b348b89185a228793307928b214cc2d1710e1ac5f3cbb5e2bd)))
(br 137
(k 7 10 0x22d1716a8b8b54245ab361ef90559de1e4750b69bb4142774c96a1dd3734dda4744fcaf50be672cf12248e424b52122c76916915588f22c55a45a63b51750b544c84ba657a1459ba36b58e82d4eecf2f6162ad23116455330f26e3361e2569a9dc1e51b399573767ad5f22acb519e5ac8c57ccf5ab4e2301)
(k 7 12 0xed33434e668496a2131d29aff908b566c049690f558f93b56a788ed69869bdd2745cbe1432b1aa858c75305ab35f2484b176a17431db031dad39b866c44f93c47cc3c2a51a858ff33454d6a54b3e3a2d4cd7ccdc0ff84c84f78e899bde22d380a3c2d64e2aced8799e19e991f2b512b87bb6b63547cb3476b3e6e3e4888ab2d5f2cd0669f4993bb3c789092652d43cf1099accdd0e156ff9090f7baf6029b)))
(br 77
(br 103
(k 6 10 0x48d0f21e990c12861eed20a8481dce30f76cac3c4c10fa42c78c8ceab119a5da66ba17723848415830f76cdc5da1e848a1414509823bc3ddb13)
(br 106
(k 3 3 0x2324dd42ed)
(k 7 12 0x14278a648e9764fad421e4fb0444cde55b35321c4b12568eb04bb051264ef0f0c12893238a7d6b0516b44d426693f5d93e2c4474afcacb2c11435367ebb27d6a0b1adad4849055ab042c56acd0b5668a4a72b560c4e1ef90b54160e24282a26a12c61e28457e5657e3a4fad44852b49d3f052425888b04fc85424752b49d6a63a192641450a0b21818319353ba143d9f24f63aa123ab589c3d82ed)))
(br 137
(k 7 11 0x16a87be44f53f3de3a85bb44ddda0778ebb4f98785abe672bb0991479cad60a090c3e8ea99518e9ddda2a624e8e5dd14849da49d0f3ecf43e96b397cb042ed32414f9207294756a26f211f23bca487a6f1d768f91f28ea647c8369ee0a8ead672cf272948ee4a62e43c9fa6e21e77a3c8452d2769ca5dad5)
(br 131
(k 7 13 0x4145a9dabb25ad522e4adaa76a3a7892b0fa4291a95a7e0ac30164859fb0e3ad30829da3b5aaa92047b96282a7ee63b461c165634c82cacee126d510594a3a9590587b0cd3298ed2ec49b548286aa7e5a13e4bc1656c3024c871de7ec38e92985b4eb6712565d857caf90cac408ead38e861d641a71d2eeb2a32c6162ec1de56c38284a60a58aec414eec3768d309321d5223d0a4bb0dab37)
(k 7 13 0x51c5c8e9aa43dda17717518a324ccf30e0a7123a7c8d330dda6aa4248cc38286ac5d473702ee0ab53b64e27dee2c4769870520a69b3cf7187179581631d5a93327216f743c2650f45cf739a0614d87bb4994987bbb5a62371761cace20f9609cc2ed325a858a431d43c8296287a16bb76d0c768f95a9aa930ed859216ac0c3e56a21f3d485dad323a5d84b90a8113d35a0a6d87b0e6e8f))))))))))))
(br 122
(br 124
(br 135
(br 106
(br 101
(k 5 9 0x45ca0a128b86333d172ecbc4f4c667c4c4b9525691746c8445d1acd11a19a46c855305)
(br 83
(k 7 12 0xa9cdc4aebe918c167a2e25b5b43cf41f5a628586285660e6ada6ea18b8d32859e4dd560ad4798b53126599a75b43c84498b355b34969479c93d9189ca5a9eacc90a5ad3ad8c39b8afcf54d424305864e6466f95c1484859a47619e8a393dafa1ccf27aab908ab284314c19e99b059c846abe8733c59aae6b13)
(k 7 9 0xc913a49b1438a846292f24e561a620586af156ad1178192648586c59ba3c1468233cab9090913b4124222e7a8f6289d0afa08af3b9f457aeaed50c4c5053a224a52765a2766249c2760b2f116204a13ecf43ece4558edafcd44e859195560fb5f50c8626b3)))
(br 141
(br 102
(k 7 10 0x17e46956a730ced2a63b8a74685a9dc8d4089929ced488a730c55ad603391da1bcb35393711acb29c8f2cd6229cc311240ad6032d14e598a9274995f8990ee59a9d56226ed2fccb22ec512628f554d626a746c845393210bada9ea1a655650d6a16a9b2fc4ca2ecb11749a9d1b31)
(br 156
(k 7 12 0x10509182a6c9b93782a9c0d34ca84ee0ad4745d5aa4d1e51d4f131423e98a44c7322c9b5a91334d32bf137829375fb0c899472ac1b532468b34d5f87d23cb3284609014798a3ccc3509674d82d3c50d365994eed)
(br 84
(k 6 11 0xa8cbc22ea1ac871286d3371665f9964152b1db1353cd432e5e16a46b2d621c4ad2645a8d330cdb4d5fcc4142a74284dd8629d335514f513e8a72844cafd3a132bf22ecb4683890aa17695b21)
(br 66
(k 6 9 0x526272f0a730cacc5f0228513b4cdc8291a508a72b45389965a36ab210613590e32d624754d32cd33b89b2028f29c58b2d1b3113659876a3c76a6e6e4244d966ed898c365921257050b3a3c4d4f35)
(k 7 10 0xa129490a627d12245a3426ccb9791d8297e294a1266426d0d398ad4a18b19b94311b379085fd24479365fcdccb14a568bf414da4ea9e6a1f4b52b45fa745693a535424bc2869abf5a9dc4797e65a36622b51d4c4468baa6921568f432d4a6289bc7531508509331332d1a284c9569b70273)))))
(br 155
(br 71
(br 133
(k 5 8 0x11545c8bd6498a5a8aac42a6724b53222ced50d561a72da6afc45a062d68b69cbc8b8c350e5b05)
(br 121
(k 6 9 0x7f22690a2c8ea6290a7490b4ca588d4b5624b60a898499b4ad90d4422f4b54cfe5cd261a6369175353cf4485164862f6f)
(k 7 14 0xc52869b2b0c618e42829866994e2731349dac595322269099a9955876aac8999a9919a80d35260cd9ca648986d4399aab19b4d53d4c31a066996f44c95b4d5335913060aa341105a8c24eda19a66354ca99a62b516ab3f91340c7696a405335349cbc24c49c0e5e0a89c5275316a0d66d50b0c98c0e9b17)))
(br 64
(br 107
(k 6 9 0xa75599e4769b5314b0b14233d05325162942e8d33e98e8218e132f2728a8a78edac19693978ab0fac92349fa869b17)
(k 7 13 0x8ebcca0aa32f25e5f96b5053633d053cd4f390849864c9342361261932715f854ad445a9a67dac2948d4596af330c48a6597430635663a2e8484da29e3b5d42889d7430ca734eba57c8453cf6c250469c752d4c9214745a9872d132d31a661abe7218e9aa117e42c2db13a0cbc9789360dae0a2fca75593f28263a68a7206cb8b8a729abf6184d94f27475e6c5))
(br 85
(k 7 9 0x5912667a843049e224c62bc66ad4ee41487334b69b0a544c40e0a13e266d509211e70513acd44d8aa70691b532274a1438734887f1cca9468388b343206a1cc44c91ac545afc1cd2114e41a9a2e11238bb5175485497e296435334c1cd5a414e22950544d0d161174341456afcc6d7)
(br 78
(k 7 11 0x8b0e64d8ee34c9a314d75288299e9b1162e96a398fabf318ababaa8b144267a5663aa189cbc21d36414cf264ee548970995faa51619e9b11639afcc618c38a2d874302864341424b54d93d48462c1454c4d4ef3)
(br 50
(k 7 14 0x3e916bf24485b5c40e72a186b98a8b22622cc1318a149d065e4b616226608ee9b0851dd323e98c7327e25a7d318ee9325a14b431f4c53b91d4b51a8bb592d61c14658589829b2623e9ae9912669a865e2849926c8ba1b3c24dae65c5c628b5304459325b4d92d08b529524cc85965452d242d30d6c118a50982772a45498262a2d4ef3)
(k 7 13 0xad2948d25c9111aa9097c067298ad411b6d5c6aa52905484bfb585fd54a150c50bccee1365fbb46bc5c4d97f6b31cb42a32f89921a98cb8ba562fc9b318bf32498ad479a9aa13bc245392f2d6819865ade7551633111a67d0d96325ae10e4ccbc79c4c4494a4c91b0512e46c858a2b49130ca95fa2c534f329490a65965f8511f4a5226b5538f3226995344bdae5f98d42d3))))))
(br 85
(br 137
(k 7 11 0x11514eb39387714eb322e7a109a99168f314a7ace6af301fcbba9d3c33cbba9a264233c90d4e4e0a12b4fe5d9de47430a19185f88b5994e4111693a3a8fa9ce418abf282b315a1b4ad3fa3d165243362b414e5321269b23d6a07739cf6132f)
(br 161
(k 7 12 0x6316a7713276acc429da4cb5c4cafc4bd093b5663b4b5479093b5ae26c8f134918281b5ae47a444796a8166840a657f4929e2fc636b91e35d051ae47b3447931458c6bf4c831976d723c318e6bf8488f21c909216bb34a788d9c8c62748d39afdda711662349d6b846c15320cd3ba6d6b01)
(k 7 10 0x12f52c2265e4be73530998083ba669253c8c2929929e46404a9a474997e2c34d238299a414cd539235f92d2fccd19aa759d3c4848bcf4c54c54e2722648b97a4c96a722651797d4c2265ed36b89ca5f535f83369b2d0ad4397e2459b3104d29e4f391312684d4c901136821124d8bcbd675b)))
(br 78
(br 176
(k 7 10 0xbf49c6b905a1a032f1ae29e4e35e473d13253d4e2fcd729e47350e253cc44d84c99482932d35f93f6b88291b438094f210a79ea462bb0504091f05458a184cf65e0995fd0c97a3caf932b39a8b32868d0eda1a864313)
(k 7 10 0x5253d0dc9aa7a42a2c4f535a7bcc404a52824d598b3292d36b8a0db4a4a033522e84cf6572f1354c45ac748ec16922648b30c22d7e4ddac4d97e6326a2665e416928f38861c84cd10a5766b0580d0c35e7a1ae564762652480d6c4267a9acac21ccf2663a9ac4e5e243137991d25e5899a5fd24174b13351e30ccf2657e710c62d50e485330118a4756a508a913335133215fc4e8753))
(br 71
(br 169
(k 7 12 0x25ea513656b24334b195ad45a95a4552d4cafc26cad6492b5a897a5a995f8ec3252d6b92d4869e0fac92343e916a91da61a846696f4565e4564299a18a111a6b0c64cc8446ac4cd959c445e7a2c4cd13321a784cce45899b4d95a9c90a5e2654da792f1166188d4cc8686133214bc5ab36570125e32476a84b53184565e4be3ab54249f982a74393511b0159457c55321771d15a66c85e713)
(k 6 9 0x90a9697b2ca59a652d3f81b5c49e0a8b8415a7278593149de74f0cb11b019088d11a995245ac044596a31897194b523532cb97d0c50d32af9e63064e2d4ed22c459325720a235327f099b5a4e5f13))
(k 7 11 0x17e9917e9b136325664bd496b845a6c995f93450d36284995f84cce5352b73f6b9c41928b335365993d4bd21335ae2d45aa657f010c135cc510aa10d72850ea59e84696b4d25af35889f9a6a1234f39087d28433b157ea719226464a6d8a425664e51d2354e2d4a733c59a657e24e50e429cd743ea1253cf44cc754313)))))))
(br 139
(br 155
(br 107
(k 7 11 0x1cc09347d360a8d1524089f97c8f36881339233f88f0fa633986290a6351a840da54cfd26458c55181f5528b2d62347d3367e9310a44a8d020be931342b56f3f99e633984b50949a160e6b1336a35325a2161245bcd1ec90c6458cd3395b42ca7146cf2790508d38a8d5eab)
(br 101
(k 6 10 0x4c4c53799e4792357a346285330d13578d64999e970932c897cc42cac63a18a6f226669024252d5892da8a3de64c55ab50679cd5a4c5521ac89b3d2e122d50d6815784b9accf10a54a4d1ec9)
(br 83
(k 6 8 0xc342a844fe9a30e371d08f558a9126899b542911133356a11f2144ccd55ab42858213db7a26ab2deaea8489ad58af3)
(k 7 10 0x8ea43130d62bca5828429327f2bd4623b5d1934513d60bcc94a42d589a8428a9397893798a2cbcd62d4c94144992951a84eec51266184e98293236c38e89310a36b0d9212ec37994d46c184815a8498d73f1fd42f312e45913558b51fc8549b258a192679cc50a170323a90c4c236de192cd3fa16f30fe1456a2c5921cc7f2266d50a4d5a8f))))
(br 101
(br 100
(k 6 10 0x25ca91261744993e4b9f48da2a04978a98292f4ad2d12646cc5631b0bb4b9315487d48b541ad2e4149ea626b5495f52ca2cac54d3d428fa46cc43ecb5628f)
(k 7 11 0x264ad244a9132628a94c52d1533daf9bc3599a9f0865dabc1267d315023346b6a85993252ca456b565a9725e1f44c92ecd113579328da292b8d8bb176a96ac141cc5d896985e68fa08799f497a5a95a3d62126594748ea4a48c6291f4b9488f96bcd022122c65a7323a5da3e62b5))
(br 107
(k 7 11 0xa708fa69e60e605d9ea3e9753928a749646a108d496964960656d492c237c953a1432b0e2a4cbe8b051255250a525253e91a4744acbe38d143ec95020e2a4a4b4b12637a4b5326296a4af347b2466a4e19b41988ad3365a29e47b35e629e712964b6a7492824860a2b4892847196d6e5e15b4110e51cb50548e4aab)
(br 89
(k 7 13 0xc13541034966a524aca12b5aa9701fe82ad438852b442a5a9166aac55a364bd2d5253d1ab254f92509155cbd1b8e94510260942d528a37c6e570512d4c4d54f819a812465e3565b4f4ac27d0246d0a25a98c6d235b2f89f11b58982852366aa244b93e10a9f25cbe26a0455832b347d8da4445982416361f65a8fa494127c5194f82dac43a3e4a49493a3a929bc49a3c5160a27b09a0cbe26c9)
(br 83
(k 7 10 0x66a574d2069391328cbb37c9444cdeafbcc26291669295852589892a4eafc4de6ab1466689f589e61bcb13cc79aed4221ccd55cb4668ad2ed8a2ec27e7a36b5456976c5469411f45dcc460a62c55a8912be3069ef30e655aec9e9216aa7d43230609aa9f918499869f0c38d9571d156bbad892aed1d89945157514a328b2337b5461c6e5705)
(k 7 12 0xc919246cd582b1452e5e25e57d2d2351838d151b3560aa10b1508c30cd62d25255a849a7a6b33456ac5925cd4b11b51542c382a3c5a8c96a890d055615155d051e15b4115a8291d244ada5c94768774e91d4791d55b041de52559055051ebb12f4968223cab9e87d2368ac928295890d055a4953d64b554219282cbc91a3a102b511eab28652f320a64b558b13))))))
(br 147
(br 137
(br 105
(k 6 9 0x404afa7e679f42a6028f07748a02bf17e3b59e33c506026b256a7af83ec0532324daa10a53794e2450115fa28a16acf4fa2444cc053ab3)
(br 95
(k 6 9 0x2042058a8d166990fa5151aa107d39899598306ba7d0fa47966cd9ca442a491668a126433b151a2653b010b59fa3619e8f46c92a74e646c18c774ea656646c9aa4a9d55ab43ea4a305dac9)
(br 100
(k 5 9 0x7d2ccc5284df410fa6295ab51823e95b251264b95647860b3d5f4d942ed)
(br 90
(k 6 8 0xf32bf01202a72b41bc6d9faec4ea02274799b54e23c9d50b3c4a542156f327e8dce502c505591f5d9ca4ac1)
(k 7 11 0x27aa29aa314a74ea349ca16274c1a0a524e4c10da9d678d51013e9aa9eb0453a7646a111e62942102c52854e768a7918ad19a79a029d27a76b0682ab14a214d54e982304a38da9d928cd4c85059a6f5988d1254f5826d0916a9f46a8d51aa6fa0a4a9d508d50979c9f49c966996289ecdd2311a244cf3e89ecdcda40459bcd3aa10b39c891ce67e336363cd3a6f16667aad4f05)))))
(br 130
(br 83
(k 7 12 0x18269ce4698fa51d3b2526e95bcc35cbfb58ab928abada5624cf39bc740db3f27cb65586f0c5b5afd4623c5868e56e3a9695b9ca8a7d698a7dacab59828a8f69cad3707d28a6b69d3de71b09f6b86bd140fb39aecfe6e4fc142c1315e67728a3d926355421cdae354c135a7e9f23)
(br 146
(k 7 11 0x2651d2e89333cbb236f33691d4ea3c3cc85a3c4eb3e6e23c9f1ab2f1824eb3e869b06d4786b408c9584b0c6cfa4753abf1375098269824e7ea13e8ab34d4a1b46f2ac81afc3b8711f53ed34eb5c34cc18e94a29b1b3e9aa50d4752d4f286a5a8f1d1474bda6505475fa653ab3)
(br 90
(k 6 8 0xa108ed0e0218af30c579a4e6e8f15b2f93f27c8f808ad95f80c6e5604f49a173f2168f9ba6c8e91dad85096260c766e23c9d0d647a3434e72b0a0602bf)
(k 7 11 0x1012d6285e63ce17371e63ce168086bc8c4789d6b97e7311e275ae93038a75aed313e509226289ab3a79f4474cd28e8da18d351ca3dad2b0d35f8ab34daf4f3889b35cbf4ac6b848935674fad81833f4d90b4757e672442527762bcc509822fd3a11eab24cda304c6d79b8a53145d0d33ba347d0f350eba2fcd72cec2a0a760299))))
(br 133
(k 7 12 0x24af3192b10cf5196216b3f66a6c335562ad9209d928873e92d4ccbda6b32464a4ab13e99698c9588c9132ab66b5c4891a4e94d4dc4a56669d3cfa26ea4ce4ad11a4e503015a94d2adda282b313e38b4c9692d34ce33109db496a574569af4da083ea443ea7cd72b65b491ae28c3bb4e733713a28cd32ce5b014c8134fa812ac6b94159a9234cda9d06d608ad27566404d769a3e4abf)
(br 138
(k 7 11 0x5890129c80ad59a12256d25015fa3ca18cf334bfa9cdc50cf3478bf508cd6b966ab13217e7d588e25354329053aac26c6323e02b56689f29ea1a6e8f2cd9225b5325323252a324ab35fc6c324216021ade7432432b47852cf479c854e05f27ca750a148e9294fa9566146a11da29d1a3eaa40d68f2ad0a27d46a56b846aa480ad57ed3)
(k 7 9 0x5397ed32422d65e4957f5324aa1aaca193d2bb217993d2fe4b3712334d4e9789c88f96ad59a4fd250d343ad44b5461ac8d275a64b566995fc6c2fe4650c53847b05433714f231da9294e35cada0afe4303)))))
(br 151
(br 137
(br 100
(k 7 12 0x1db352133d11b3551576a4611b453568223cd528a3568309b882a4b376a126bafa1c46e3a22c2a4fb45495099e8b566c141de6e4e53f1dd1e0bf10aa184a349e9f4cd40b3c8e8b5669092d438a2d5aab)
(br 130
(k 7 12 0x16a459830328a970d53068a9d4f4cd19a3058a0de4cd15665044ed1457e133d5083bcdcd526e6a9f43058a50cf462966cd9c99ca8a6e545399482a6a2b58dc746a929525514e5416693f08b2659b5523c546fa2a67aae939266aa7d5f9411aa6f0d5ae9f4a0c25424244e99a4c89cafcfb2946d669109bb367223422ca91165a9cd7e9d0fa4588f5ab368a2d45ac763701)
(br 105
(k 6 8 0x2cc1fe5267a84294995989ec5467d143ece542670c15f9664dd294fc4feab1b26f3950c743f89d5f91b599392c6a08abaec254291)
(br 95
(k 7 11 0x202991322b6128d1394ca12a119eb51394888b8a850c04c2513b48e95a2b51d3e89cc058a1cc3fa04a2a74265093faad43230c51f532469422ad39182ae91a669034e945221328d2744e922cd80845cdc46aad5b410712851a2a4b128450a645ab063a2d4cd1164ca36022644ca349499e4c9f52222ca8c743388f2ad168dc555b55)
(k 7 11 0x2028f0cf80d145088d3b4b329166508cd284b34888d18acd809094555aab21247445c058a42447a2d5a139b6ca426c6b6299c60c7501202ad5a8b515a992da56c249c9398eb049cb5425e7a246baa287f424af8a8c1156af9cb3d43371964058a42456a128712256a651a1650132cc52b56a145609cc8128a84a74d5508cd2128aab4a13155723)))))
(br 133
(br 107
(k 6 10 0xcf649567324c29556b309630b4c648b35f88b9b8876992d504cf1168d335571510e5589b21c69a648d11aab278a2a653e13aab3bc8c284ab399260fa4eafd66235a729)
(br 89
(k 5 9 0xab23694afcd3324558d38d869d3e525f20a185a627e53494041561a51ebf56a022ad9325)
(br 95
(k 7 11 0x22c4f93611b050a6468c2994582b47d5493a8b3b846a2c7755c8c4968649529081668da4a5253e984388c99ba028d4d8cd2029d0774c916ad20284a35570326e3349d48848b348d648812753e11a4ea6433c9940ad52580a8c2752256d3ed3)
(k 6 9 0x192d315a414ab64a034309f828c9a5882c0d2e1ccb55593f1aa8093c8b1aa649dc46a7e4620264a522b4c98ad0c8da2a4151651464d74ef23105ae8c992a2a94c0e6e9b))))
(br 129
(br 101
(k 6 10 0x2d48287f5f9925a90c2660a494ed5f8ed6491d5a95450d214757e2fe822b4c99b8d59191d1aa9f3260a8b17e07d5894a9f828ad5a8ad2444bb3d9309)
(br 95
(k 6 9 0x474c9928998094923a64c968632491a466e57282769238490513b23928ad32473a189115b2109958d171506356993099b9fc4088ead509494e65591516b1d14b8e99256c9686cf)
(k 7 11 0x354829925ab14468fa39a5219e5d4153a6a8a316d56612939ba842d5561571d8289333c49543059589140490a2aad9ba3c648978295635458a8a94ad4c90b6d168e495270595880ad4ab32482a2a275092130591d1c56992338c14249e939ba6c668ab6481bd3a27daa64c960ab3)))
(br 141
(k 7 11 0x48cd35f84cafcd3325674f123a7b2c5088929e7113223d6aa1b88adb0cdc19c919b865a4c2a596d32ce9e0a3a4ab6bf4dc6098a50cac5264669b2d6b050a34d9662a4469857e11e55b24bf10525a9965c8c65a4e9e18b0513749a3c28e6e9b2a649849d3e46cb1164d87754ce61029951afd6b01030afe922ce9e1a6a4c165634cb52570510e82b2596214325a76f4566f09)
(k 7 12 0x5aa1c96a64ab064a6c80afcd740862a2c6309b5ad7c2fcce4895a999b84c916bf35d571515a51c2b4c64ccac5055a64a8e3262b374d87d2346495b3712226463a3a7456aad7e26455c55ae324d565c24a293a6a89d3558a4ac1235d49509a3cdc9bc05365245853b252ae425233708d5594f4ec057e4944e9092be6f471394ca4b016b85764227c57b5e8a813559705)))))
(br 107
(br 133
(k 7 10 0x82ca42757f2512938a022ad0592c8c28a994164613abf4164b470f334e4a91834d7f394a46797f25a98f348c5f99aab182a789b2659e7311e5fb4c9e4944960a8f12536afe0624a2a29cc0cd394afc468cf50d0392c151737)
(br 145
(k 7 11 0x26f2124a29d259bcfcafa7e2827f4957f0324a948af9b86691af311b292ae9f151293890ab084ea5280cfc59547aecdcb0a52185024f90132cef4f4c93728a9ca054f25240cfc39a524ea7d4e4dc7d25255a942167e81a764b051422858a1424ccdc64942814a4fa29d37468ab56850d259fa52a12ac8d28692afd3b09)
(k 6 10 0x6487d235a70923a13b471433790c143244153abf0a1949256489b22c4153b255fc767e0992949d79884d7d421cca0ce57f211422b5925fc966f03)))
(br 103
(br 137
(k 7 12 0x7d2864acfa0fb254ad4281242959450d350d2e4a9d1362743ead4d3538912757e19cd307b24cce79a04a5a069d50ca44e54e4ad4269b54908c92d64a2968297e69c953a4950508592b24324ad92afc92a72d347925142d36acfcb090932ca7212c92528ead49f88525e42a17982b6422850234ca13b89e9fa648ead494850c863aeda188ed74a98af2a29f95e609b6aa1566d2bd434f11a4fd9a56d067337)
(k 6 9 0x9d4944ea9e43050a14e95a4843fa864b090a140c546594e15abf09d53905478b523c9d5fc767f031395f8d30e6ad04cb35e68a89cc164a9b10122d4669afe6f0b))
(br 133
(k 7 11 0x9b2ac8118a8d19aaa8fa988c162a6455902a1113459a6098b363699536aa116519367d0a33eb367291246274cd28cc309d0ee8d4cb4e361329d92c043e8cd55b242653a24b0347a261dc3892246a2d56ad)
(br 145
(k 7 11 0x284b511541532cd234286722c4c12baa11660a8ac742056a6691b4e8aaa9f1b46c044599a2a439a84fa46b2438a724c9034e859668518814da6484ca426c8b9cc14fa9104c90328a75162135f3988d244849fc648a246a2d56ad)
(k 6 9 0xa9a53150a7a9abe808504fe53d4d5b21076c768653d419c8628732ad43395388aa434307d3151739a3c4c45612132c3a39132024c4c5adadea30994091e26516c329a122774cb4ed71b)))))))))
(br 89
(br 139
(br 100
(br 137
(k 6 11 0x5090a489263c69624a42e5e8116224d094b65f293c52e24c99245565f08121232a14975888525c66a2d521032ae3b413c5321527d28a9fa1285152d5509bc5490a2ad4b25e97859ee8f)
(br 101
(k 6 11 0x37a1e991ee23cf730941475028511e25a6f19c6b2b5aa21d05256f740a5c6a9028283ea048f7baa44388143c34a3a8f7ba442365f23c478fa9f42842a3c7d5488513e479f522b1)
(br 146
(k 7 10 0x4309122d1f0b0ab489fc94883a867a6b27e9786f2967f25e0e1ab5b87a1c42d22215272a2a98d8a13049155819507a8a85aa355e30525e8589128426a04f1428a9285aaa3262a0952415024a455a5ea98611f53f492530748885033c3e824fa45e2cd)
(br 164
(br 47
(k 6 9 0x28c27d22cd4bc4644b9232d2e885518478a3429bc4991f4b25a9758c2c7884b4ea3eb549fa3685588f11461f67b1b48c142572fa2a5225685dcc48d7e36f7)
(k 7 10 0x35512429fc56a5ca0a0a35d0587835873328fa6f97a641ae63878fe9119a3545942885568409ab41244fa9f0cd15a3eac4fe2444c923050ea428309d55a1bcfab18584892f5686158d3dee8f0ab15646d0e9925e1e11b58a14a7a5c2ae5e28e16993788915a7ba5c7b92e55a44fe2443e99a811124b502d54f82b4ba669fc9689182860891969cd630b23a4f87d5887385bdd1e4d))
(k 7 11 0x15621d323552f0f0f14294f4b8978a385d3d326f10a4b8a92ad227f10a4892940885224a0a05aa9f1aa28a49d2d6ad9e32213354a4122cd85962f31093dd1e94cbc4a61684b569e23d29356564b53d1ab1910b31122245318d881505316a896d3de24d2366a93e7b98c8d9e22849f6acfc5199a4752d1524890acd85ca6b65f)))))
(br 120
(k 7 11 0x87840d349182b1408537a7cad43d6252496c1c53c2ed25234d17244845488512053f2582b344e885828816691914182c963a2941fe4b052c458b361ec308f9282c9fc58cfeb64b5410a992cfe262423366a98a9c21cda529424e99b25878379052f94e812941645f29d0242ac442a853e141a5a255ad5)
(br 85
(br 135
(k 6 12 0x354cd0d53364a63105476924b422499828ef2f19b25a08c126466b56624d20aa0a4208597d0421c8553c85aaa5102414ed24aa748b5c116a523daa3b5ee50490a82d5828409224d23d9b4f)
(k 7 11 0x8eb044494256b5444d824bc56c4daa5d3dc409293b522cd0d23347b99b4f858c144cf78e88f1fc89c75aa23ad597c64898d7978816681bc7faf8850be378ff27a7c4c53cb940b35e62b51d6ad04a6a4aa09416a87f23c3fc2c4659a5ccbd220b2246373d49448afe8f142329232f8e9af05))
(br 80
(k 7 11 0x8582c6c97887c2dda24a899d442a26539763a9d0972148289325e3a9d2f90525c814f8a787b0c8c93d878a527482a16be4844893f2d83896bb4dab91625060a10a5f119829be564b4214973ec153e2272d568a8c14544a8995414ae0a5f0338854fcfe0aa70fe4b4de1fe97138e85d2828710ab92429693d4850a26290a14a99fa9e1ed5)
(br 75
(br 130
(k 6 9 0x2159ab112258a3c8e96243d0749561a08812c6569d21e9096244892b35023dd2d3152220433ac49142ae432ca92744f8ceb94084fa144b52b2f9d49699562d5)
(k 7 13 0x1dab924abf85cac69ed5172859ee8f13a588810ea7995a4f8f747a64268ca56ac68a31440a749914966ac652122ed29a41d3ab15c835b2c40ae49d0c2ad0be1d481a4972b16acb42c53a44ccd23af708597e9289ac51e2a49d2c65231466ac44893a36bb57258c288c258ab458c74a791f0f4adab19))
(k 7 13 0x18d3ad51254eae429d254e95235c9f475325c887a3aa96ac8427d1d42952628a0a749f6684953ecd5c85193e66ae4a90b1ab69f43c63a0a5627d6b53a75aa810a90a4c6e7a5ca159653435c9fa4a159a2a48ea8c4768295a743e897a5b6356d2b409274f46342a7daab109d4090a4ac1ce5f41268991ae9592b51a764a13e4be569d5c8992244085d44a74589aa4ac9eced3e8ea154ec1))))))
(br 130
(br 151
(br 92
(br 118
(k 5 6 0x304a1135879828907f66a444e982505192a54275)
(k 7 12 0x12e48974808398ea9169a744492219cab40b34488972693b0914a4295d25e5a34d3a12240aad9a8b14a2c458d5da0c3d014288907a8129ea495b485491e9d65a22460942852e858a14a0a248089fc064a43d0b13f2a8cf13a0a059a2928799408f1353e6a56e434121ed324a4967aaecad3a6f0a5175123a8509750a20241e1f411942145d378aea425d4bcad3ac3))
(br 144
(k 7 12 0x334b135451d3219562207473defe4b0fa4c9a62657ea309d848509dd860ee9d1427516246d2950a15da2a46aa84429aab13e86b8eaed2366d1295853a55a375b17e25c9d62d25325f09f14b0f14ad7292526caaecac6b8ca69d853a49cadc3cd7558559a659102a913aa16ac940fb274e95227d3210ab118a42a64668fa25aa416516a5378a504f9f64e9d69b2c378fa4e8cd2764a46c8f2758701)
(br 164
(br 88
(k 5 7 0x10a2fcfb290fad525a2761e8edfc3e87d6a90f5144fcfc5f8df1b42cf43552e256d5324dea3)
(br 72
(k 7 11 0x2ac5be0669a749495640992cd096ca59a25b292751b5f8a5a75a646c94c95927d0cd928cd2e8a96989d335561f455b35928b0fa3691d52c4bcb6521746d558bf1de3615d5fc0d3a9923646d8a2fd3b09)
(k 7 11 0x4f52913ad50850faa91322bb415f8a090cde9d3b8559415f88b69835b548537a741f592a9087b2cde1bc8b425a6a59e8669bc5493a1bd4a3eb4c47492a36d74eafcc951a048e93a4b68223d1b2758701)))
(br 154
(k 7 11 0xdb192321a6ed8dd6ca086b96489a88a8a444eb0556192912c64f9ae8799281b0c9451487d851b40962cb060d461e42d2211643c6737a042ad0a22d3ac12c434d1676a448e2c2ed1dacd64c4c42a8a314995588b2826f112c325689a653b01)
(br 129
(k 7 11 0x4244250258b2c4e94248981585024acdaa0887a3a9d1424889f40d843251250952d5a8881286532513a4b8ea4f522648274a12c8a13a92383212ab3f84ca524ea5caeaaaa8ac2576d66f1165753284aae8e324971222753284aad2713)
(br 149
(k 7 11 0x58b2ebb0f089d761ed51a63b49d37d148d9453546f89ce46aa3719113a2a7a13345282d5aec241f562509094884b93d69a442fa26a136869c94ed2c47694b92a85525b5412db092972540ca48da8b01)
(k 7 13 0x56d13424609624e942c309ca82d5113479aa852649d6084c994ada271b24a89a3c92a752221489c6c9d509b42464a89893c6513051a8899b0c953a11342912c12c40ce7d8990792a85ab5d2728089c93313ae89399b0113a17d0a458bf34cfa13a3d214de2c26f66c4e8244e120bf4e9ab2725223cf7b0a147bb364a811439491b9ca3289850ca49486f285ab5192a02a9)))))))
(br 135
(br 144
(k 7 12 0x3c41f56250d2514361963614e8a1c75561b4cd28692a75e24b162559e249492a4d3b271568d866bc51d13a78a7e8e770a1a38b1186a96589cc9c496974709695ced4ed5037a7c1bcba284eac32c53a2826f1622ea9d9ab9)
(br 149
(k 6 11 0x5049dd250141d250de10a5d3b4cd2293e535621ac429da4953b6f61ae430501285871b03ea842054ec19c86b08a36902a724e82d5)
(br 154
(k 6 10 0x488ef612265869e2c4c342e86b914e58626a7c9c529da2459a4e8b94f9862c25cd3d438589f0fec378c942c50bb9a26212b11e232b0c84a4a5cc2e871b)
(k 7 10 0xcd30c5cbb429daa44ca778c74489726a8912e4d59c8812749166cb4505e6354f12e4789726ad742da5b3b972812a2a9a3c94a3a769c8afc4e821e6a7196a0d0d138e89ca834b50d3f92c0ca79860a79caac61c6e3a2c4af93f85a4485a0442e86ab0755889f2c50b40ae466c6e5a4f44eae450cb9a0a168119a2e466d94c9a388f2e6169109fa3bc64b49))))
(br 147
(br 83
(k 7 10 0x5f1fc6ba3b4b1223693f4296c19c42a7daaa110e448d5428276828ea44be244d54751e4847710a408fa36ced3ed306d47a9eab13e1029f9fa6a41e421326d162549f44fa3a6a89f58a1423a851b49d2189f39a04be0c14fa041b495c758227e7e8510a6092b6aa248a6f)
(br 76
(k 7 10 0x13f858818eb1485060d758a1430b2ba90c750a5d15d27250abb0b0e69f25240de255c750a6d23650529153019f9414a60628af734e427d1619fa6a4fd4f94a0215d5850232cc13697e8232d2524c92a022c49fb097e429d)
(br 62
(k 6 11 0x1a73f09d4b8de9f9a65f84e9bcd36ac4c449a6cb2726a94189889c654195a434f0548d34f9015463b3f8d880a425117e812cab0d053a204ae91d4ea85ab25)
(k 7 10 0x22436a44a0a16811a6a5256a38bf2063a8594b23c3a8b0935025fa0a743f83fa84d39f92b3251ed50b11aaa189885335722849d19a368d54ea041b542699824ea14be2945c8b29d202325e2a910a2153a36a848ca6a908a0b548a8910a2159a354cd2747242cd50a99fc74ca3346693a5fa08b9274d595a064a6f))))
(br 131
(br 144
(k 6 9 0xd74e5472020eac35cd0c4749723ca39bede1fc6f264c30d5304de3fa9c1746553986b9afcaca0932618a093e6ad1e4a27d1d8090127d4e3c430cea9d334174b14e925669bd733f)
(k 7 10 0x6ad7c6ad3c51d4396ca44b6526ac745468e9d83fa04913c69725147b789eced475f8a730ebe16cc934c4f9ae649be9f1b141858c33b63630cb929c5cc2e524a461913a08a153b563a1e34b0c18e9aad313e61afca391d808a919a810b2f194836a16836d0d5a588b274912a6d6275e75192cfc2535fa0857cdf416a9014a49f982d58e86aa729f5bc6aa524a6db3f9294718676d7e372b))
(k 7 11 0x2532b14992c2c379a6052d267a3bb4d3e29309242a4c957f1b28a9492119a3cd3b4f963498d9251398dd26174f28a9485f29c2665229de31d06d508bf4e9e3258183250a7896cb5afc529e24750ad38dcfc5bc69cfcbe5ca3a172a4d0e521734792848d3cab1469eafca7a8f210c3648c35fcd63653434d3e9485727d732546e56f7)))))
(br 118
(br 135
(br 92
(k 5 5 0x274b10da9aa44608cd48aac2a4ea4887b9d4fea1)
(br 106
(k 6 8 0xb11132d0c227582508a990c94274a9909564ac42c8542a723221430d74c92baa1060a266aaba08a5274a9152ab28e0ff438ea864313)
(br 141
(k 5 8 0x4744f55266c9464ce52b27a7b99a538a3b4c48891a8b2627350d3a38a3b4e2628e9da854f21)
(k 7 11 0x2b4a92643eac42c65a4d29c97c949aa5f1312529e420ea4cd25ee2b4a90969f692b106da4a657e30442ac42a57e66c94475ef1364d4c2c63a96a4224296dfc3191f5397921539351332f0752657f53898a91426d15390a64f392a74045a9c4d2244d499693552436a6a17e43b06930b122608c12857e66d4e4a15389a443250a4d549a1842d4e26c18e885224a1c7642ab))))
(br 131
(k 7 10 0x5cd7c8994b5ccfc5c9aa2c6929713f548d526442ac49165810b5f959bca0a3c2a51f3f89860c94475ef534a4608589fc852a67e96b5692c905889ca15824cd4e3a949414b529898a90c22749960d264abf)
(br 123
(k 7 12 0x5cc646488f4a5a72b0a7c952e4755658492a43474a44787557d3a55a5341475a64a53f2a68f64856c851d4a45095a8ec957f131136991923a8dd6c699572524b139a847b24928309827547afc26475478754eb4c60aae930b)
(k 7 13 0x1a71b19269a9e13b494954f5fc2c64848b2da617319232929733525a0c96a972b18cd261623b4949421d256a892aa652c98195f048cd65a9715294932206a4ca52e2247521c8528a15e5297043c18a9216a66f0ea19d0a4ba4ebec90ad4791d1d4994ea52bf14546c50b550e526be4c94994b4e272f))))
(br 133
(br 159
(br 105
(k 6 9 0x948a6993194746ac4eba8b13a649130755cc654a20e9d3c63a23aa5276534109f324ad9892d2371d23a64ca6922364ea8c4e87756afe021e32d4762699)
(br 95
(k 7 11 0x56d1313b0111b41c41e82754e92f4b54d3e8479e34156ac44b5024051e8d92d15a8f46ceac91024e9e227478a1e822843aa75871d29e4e6b6474c9a4ca494a8646d2d47529ad89d4b51d46c8e8adc768296ca6921074ed04a6c6d1d4b6024bd350ad54eba9c9e32d4762699)
(k 6 9 0x1b493cb4949aa5cd2c3350737bc49787d58a2641ca9668a4a268f3c41bcead54a696c909919b01648f13544e97278d06b64669f0f)))
(br 154
(br 135
(k 6 11 0x425014948484eafd2f80a4ad723a96896a3cf12758684a0225ab13357220455a64d52949797e7ba3e4b4314b8c8cd5c856a3cf73364b4f)
(br 151
(k 7 10 0x1ab192268d92d2b532c910e22692a751b3a88dd5420289c9d3b41127a4a0289cb532bf11e5290e46c9d2e4ea25b4925b1b49423e5aa2c4d32d30c989a4a13a89d052d4c8a0944336828109da0a5b013b92d33572ab)
(k 7 10 0xd319b4f2365064a29725a7afc1a69f44d3234e4a182c93c489b4e9e2924b6024b6269919a5055a2653b255fc9c53e3253d5646c47d0d5b44c66d3d9256d13155324da4953a4655b4f6987526426d6c4b5414094f30cea50440cb533492124b533130a0a663a56c957ef7)))
(br 129
(k 6 8 0x33592789255fc9c203412ab295f9254a5932f0bf19ac92c66217e4d8e84e9834b4bc2fc99559726ad0e4b0f)
(br 95
(k 7 9 0x45a4448953292821964a1824ed064e23aa9127a0a4a9d94a041571d4293b153293e855a2d5ac923a474459867528261ca53a1d55a4b44793b412371d11f4d4a4fab1055c76d246d292528e996aa2b48d9831d64931297254bd2911d6086b1bd2f4953b27a08650817bb141d5623087748ab4519276091b23ca5ca5224b9f65a99)
(br 135
(k 6 8 0x60c745694b59282125adb4d4a2ac8f64cbc69956067558ca4d4c84d0fa4ca3d92f702c8ca9d4b84d15a3ea3d92b1)
(k 7 11 0xd53dc314b92c5290ad58b565f2d052a526acb42e65b41979eeab3c446d2d8394b44c4b54f3eac64e4b48da3a23e5a994a4ab7b88c9f450556ad1aa378d54b8974c84ca5e52175572d97b2451d4b0752829992a6294d3e0e13932529a7a8c94c4e4e505292049494115b2d1951e991564752d4ca52c97b8a6a521af2d42682a512742529a094d5052996a649c95ad525a264fa56b265ed3))))))
(br 121
(k 7 11 0x23d354a6272d16252653071ae4a60ea1121115a0b349a86f266831393aac27f2981a3627a66c04182ab2f89747953504df139388ac9d250cd929fc2a6cd92a268f1253fa7f2983b2448535474b14e8cd08590ac5722751b2e54219a0c153acb1334cd4a799a89862c4d334114e908c189c755625a4d0fa2a59b250de45c4c25b4958a3c09192a5b412121a5273589aac2c4c3a48cd929252a73589c6d930f)
(br 106
(br 135
(k 7 13 0x484b944c2427d14a6f6586d20eada563a9566f5c8649568b1be27410ba17542274c965b0c1acda25d962ae27090a94388fa686323d2e23cc1559415454d242818a8a86a68783c949da2613b90864a2c6f58b2cad850a1caba3c4e824c53d485860a189aac528f15493f50a1e4a081304a96987f2a4258bb2150a1c89aad4f1d)
(k 7 11 0x9ec94559a61f5931328630d2564856aacd33261223a6f051ac4a9284dec9064a2d82142649bc648ad28a2e82ab232848a3275821f5424e52b142c90c2ada0b4e272f24a4852e152509d41851e284613fab5a60a13f8a14b953256492128458942f10a9284ead30fa50952c9948a71869718240c7f304de2a4c1928c12be96cbd86c913f65a2627e7fa08c12864a53b4e3b07))
(br 97
(k 7 11 0x324bf193030bf8dbdc2a49708123e7e8d9827ba15922c492aa43dd6292a1496a069d5fc1ca18652865e53a4a08f27583071524e92f4cafca70a92757e6094325a983fd0e3617f25143588b14eb2de30f)
(br 146
(k 6 10 0x4393255c9c97c0d132528d88f69c1c3050e1353247860d4e3613353788a39271355c3c304d3838bf8988718299878546a70f8d907949f48d95617f0344de2ad)
(k 7 13 0x1970f098c3c81cbcf75590f7892f49c4c65217f3f78c0c12da4ca65e4057f0712d97c4c608c189a02f7b5a641f5ee214609f50241d1309a306270f23d0e09fb5cc13de0e09b5b87a26814c842a4f0344c65a270f788a4c1c2fd13838b144cbf3ec0e522b626b4724e270f3dd5741)))))))))
(br 84
(br 107
(br 133
(k 6 10 0x459db37404ab16266b244c90f4bd0ed3116266461d498a02993b49ba9ea2a728b69afc43847b256226294cdd0f4659b1705aa3d62116c92d50f66892cdd7f03)
(br 118
(k 6 10 0x27f5f94b24bf15646c90aacc64bc4bc66ce63613a46ac6a228643533988f27466aad264953d0d72f26abf25e14f534be3250c85a70f)
(k 7 11 0x32d152c278c945aa4b0311a4f4fa66c043e881bc45f91a3ec05323c49fc0487a06a888540de2ad206809f64a23c87a462026b699473f40d6b1d27e23e962b5e224639873479ac334e22b4cd9299693878a32c492b36071714208f94b356a1fd3f64811f5392a52c9051cfe3a4a51d90b4e0e2351d04cb4e3b2133602f3)))
(br 95
(br 118
(k 7 12 0x23cf669c2c97a871309d8caa210a89a3c38a75630f0a334e4e2c4a104e91f5150c960e0f669c651d8591949454cc64dd1d2c32569a3c3d87549586b987892a328b116b91354be3292a3a8f89cfc23ca7a8915475620db2506d1d4e655c742193e2753f8eca5430304fc9e0a2733781851d5a8ed0e2624a508d3a1a7446942ab2060e671a1a2627743227537b8f769a3e1f21)
(br 130
(br 129
(k 6 7 0x1228f1f48ea1eb508ed9e5e9bb0c4fa6e1cc8b87a9c3688f669373e92724e9f08f78a42a8c3d3b25)
(br 159
(br 97
(k 6 9 0x5ca3438a74648f11c63a9cd9c3293a5c9e26b09d3c4b23c4ca3349d3889f235734309d90865275627d13a13a753250a13e855348da6e5cce51aa1)
(k 7 11 0xa4a02b529b4f494162715a8f192d0c5a8f192c4c4a51d8585ccbcc62e44e9725929f55102538919ba4a7d09d389734391878cbc59217432168f102589f6268b0a14689910248d0d9a1226513e813ea8c5a85a9331b3c48f3692f29c4bc9f28c94994e85a964b9469712645389137a04fad3))
(k 7 10 0x7b9a6911a6f114e405864ca349292f11b539870f08187c948e9d0f748861c6d13a8b3414e8d334839ee8d9f54614f371723dcbd8622d4f186a79ec4e91b4fa9e461dc6311a8b13e264c322e1e7bdb422e5222e8e1f5ee7ba18479027106b3ac94990b25ca3483a4e8d9f5a721)))
(br 133
(br 129
(k 5 7 0x87a2c2532f4dd16b50cd1429d55823d33371328ec3d172525e4566ec3)
(k 7 10 0x1230cd19ac364cc4618c3a6c64519a633469d369e34d6a1a69f19ac961ca43e91e4e8879b9e248d130caa312280865989e2d34c94344c899ec4ca8c12d0e4c532d35a8712524c9941de6e0eb39adb4d871d23a1ef2915635c8c23d171311a26f3166a8c3b91e3595ad34c8329933124651899699ac8989969a3e4a3c4b93dc7893a46b4c24a9d3a89d47532949958735))
(k 7 11 0x8d8dc0427af1b98f12848d0d638a9ab11e23ea64524c431c853fa3c3c4c94213ea11651a21c38a62509d49f0a14688b589667f0709d878659fe5e14298a75290b2f19fc0c43d168d9137b9130cd45933019f866c96062b47d09fc3d03989e21ae02992064fc8f80a62508f11a48556881d44fb2513f40de240d424041ae0f3f40d1a41d033eb0e3ac9))))
(br 101
(br 130
(br 62
(k 6 9 0x1290de7994e81ce438a4a8bd44257698d89d08f64c6e7aa890394ac444cd318c37b0e36a2c04798f71dcde1871b4dccd46893d15a721)
(br 71
(k 6 9 0x81a9c9ac6c485014ca745a8f327d2b53b4c69a3695bdc45a4229cb51fe562876b81c3ca18992d5264043f8b549cae260da4e91b2169878aa3252d6072f1626491a2ee06232b15462717)
(br 53
(k 6 10 0x3f93f27162a889d8089d235e30f09f4053a1e2c346cbc6184fb54da1326521e22e5ed34e99a11d27e5e87b0c91a3683a5e8793f4f46c844656230d13a88929aa8dc3d1d2ee4317)
(k 7 10 0x669c412646cbcee19a4ea2c66a4ce2c30851167187a9c909e22245f21e77469014859a1166516a30cb5979dc2765e1ee8b6196a7123d0c3b9121875146cd50891dd86f13682f9ec6f202789dcb14689703f9dd868ba344f85ca347197a2d9a1fc979212c61e8b0714b8714f92b3dd0f3fb0d3a59))))
(br 139
(k 7 10 0x1266a99a359ef0f0d67bc642c46b90a6211f211ee6688f588f7335ab318784e9ab3123e328d2a219af340894a328f5884c9631d43e62b50bb3e89faa2bb478b090f1c6a298cf49f91d236a3133588e91a8f13746e3a22c8f949f5621ab312527d11989a3deec9)
(br 121
(k 6 8 0xb13344792e5a9931313f8ea522aa46c75a664c1c2366a6691d11b315883e95a8b2745295b8eb4c668a758a36430f)
(k 7 10 0x11af1879ac8391b3c61eb121ef709ebc61e0fb3d8987d589292644091b3c61e1e280a665e6b10f1f58623d6ab10b52651e8da52f78eb244965e324f129c78c965281856c952932490a4a193318ea52d3838ad262319311aceb251217b871668d6c315506b61d0e420a2a71dd214ae63232be4f4f79d847992f714eb19fa0690c761ed5))))
(br 83
(br 106
(k 7 10 0x8711e50ca447456a528ea3de2475431709faec9f2522b663177887bc75a70717641d3e1a689a3c48846b0d3ea19f84f9ac8f11a4ea865623c4f93a44e3aa18bc141a6878e9234ac9cc860a4d487415173589320b131538e9219d92b4860ad3478d308b34ca290a5723066a35871798890bb443a431d12b4851a4ec1461c5d430f)
(br 130
(k 7 9 0x1039ca34468a194913479e33f0b94688d484b187a020d63ec8d3ecd12b878850f15ca3446a74d6234fa1da852749fa1e4fa9a2e51b9ca3542c3046d3d3f43cd62569f1139fa571d20e89a568d4783ce562444c92c9f9fc6c8093e83d14fad3)
(k 7 10 0x3c43c51abb13a5088ca634d46c3c7890f27d4219432bc53258907236485179bc3d1b1d22e918839174de3a8d50894a356a11b2144cb18791d11d90c1c2349bc76430f69bcc2c5218791b4a48f2c56a11a61cdc929133de3246e430f5088ec4c236879e92b7b91b8991b0a246a3ca190c3da6ed)))
(br 92
(k 7 12 0x6b34c46ae294a928088d90846c04d7051aa76a8494a4a79a2e234468d6cd8290520b0f20b2545ca115a878a12b62e6b6a88d2ac6b232a176c4c0d39fc04f113946c860a252d52563348d90c1479a52485aa4043d91b2182b0ceda185351b0508ba0b214a586d513794bb543071e68b88d11acd82919414568d336c942360a87c5daa28466c3c2459b19415da8f)
(br 86
(br 137
(k 7 9 0xd316a7893f69c745096a4bc50a429d1473bc6c85a3da6ed26e69a1e4dcbe47476cbc9a8a18e97e3622f1d7890b10e4cc75351e31747b246491a3c4d32864a13f50c645088b23da721768478d72132492a3227e7b90a862ed5)
(k 7 13 0x48464b3421e85b24eda491d4bcf71217693554d2f6a887858cd485e70f9287bb2602355011da6ac8464b34405926a9a6f795917354d31da6a99287101698d3769ab21192cd9ba3c2d47bb4e3a768d31ee66c6c4dd2545e623ce028f06b8bbc59245c509931d07ba5f0f508a5d4592789a7251168bc85ab07))
(br 137
(k 7 11 0x8ba34469a71d23a4a4fa46c1406b8e9f64a4a446cf454ea31d8bb2447a7e5783692b8dc752508f9fc6425e5f23e367b95f296492f4a446e3b3f28e8ec85a6ed0ea27f1d43d2b0ea6f4e92915f3d2569d27b1d8b8d340c9b9a72b27f1915f95a3a87c85dad5)
(br 131
(br 118
(k 5 9 0x4dc354e31d11e21daa4153b252be2369f9ef5f2fa4a4fe0a45482cfe6f29)
(k 7 12 0x11a13a752366ec334c2366e22a28c3890a57c865737618b504098e6e9584e9d4819fb0da71d22e9283d90a6d1f49d2563c53e9ba028d61c144762e09b90cbe35c75864042f90e35cdc4753d14635d366f174691b1ecd327239a3694c149fa2e1ce4a6b3dcfac90e64a469c848293f69c747b89fb4eb61ad3a7112169a57376188e92f4161e95a764ad5))
(k 6 9 0x4be0251b244861eed0ed87b54579764fd1b2bd8630c932348ba75ab050b58e91a829176489d45daa40c97a427b9c44850a36c94485a6828d37bcac40d0e2330b2360a234d590cddda8f)))))))))
(br 129
(br 64
(br 107
(br 130
(br 155
(k 6 8 0x2735d2772513a519179e8a366d042d46f4e8fa45d9ab1119a0a1214e314fe49d362e8d1252fd362fe5222d4a22d1f0b)
(br 146
(k 6 9 0x7d0f6b533443d27398f6134a5b78a1136bf9fa742d696918a326d7f291425288b0f73f5a89b0b29f6687b16a539044d96427ea2712853af1)
(k 7 12 0x8f27e8797e9b1466489d379f44c929476828b8c914a4c93a6f23a91afe924d1424e95b4a53e16aa1274f610b14232c75328bd6d265f11d42d6b4c8a4c75274acb7c6428e7e4593b295a92b8487b8b9c44f9170df27679171ed4b27a8cc8e7e4e45ad252b87a9c16a9d9185aa764e11e4ed862e49c4cbc4b5a761ecb)))
(k 7 12 0x24a9d28443962a714246a4c2848d4667ea310e29d62cb0a13c45096319a685199af192c5c2c632246a350892a74cd78865ac43894b53a8ccd5a88ca8d275fca4a0a128c8a3508cf0e6b133467a8d6af30524f6b5588b5668994953724b271324e88f273299ba2d7f0b0878659fa64a18e89b122609f5624743f99e8d5188d21292c8c1333745c2c4c9171d5f83e9361f5332913e1f53248d0b4dc959ac9))
(br 98
(k 7 11 0x4748bb5422ea16a880cdc5a9932b11d6a89764c1c7896a26592cb979745a88d2a31d8b878993176ac4c4d8b9898c96586acf4b98789d25665a271d4c88f44c4eb2d6a11a913cc55c7490a7246a3b0f5389123aa703249149d465f1309bc3d2f4593acb8bc14469e25a8b525290a660acd12f9c92f878b58e91d5399226c54e729788ca2b5d9ba2e164a44cb2483c7586bf)
(br 80
(br 78
(k 6 9 0x8e91d87c1c495368391721e7d09385fafd068e6f89b541ab2b43e2653b3c4960a808c324b0b29e3abf)
(k 7 11 0x8d1b43794e4d98617ec35a8495415faacfe13744e2e8d0bf3e86f468bf8ea8ea25519e354cf89851b3d4e1868d14e61a157e6722e17ca73d83794e7b2162194ec3428cf20e5fb0d6a33c7f0cf959e664a021fcbf29e3a5514e5f99d473f08f9b829de7378397e44c5160a94cad9e1b47d086518bf3fa359309))
(br 71
(k 7 10 0x14e1170565a948295630c539751ab91964b865c75e243c65bcd1ab126e0db0547556c119e33c49e0a58bcd96b51e68b9567896a1fc4dcfd5119e8b82b34099559fe0a06f55916914059e30460a6cc305cd0e1e9786d1227d9ba2e16bf)
(br 62
(k 7 12 0x9743c4e90f4959b0511d8990e22c48e328eb056266b2420279b3d6a244f382a9c5a88744d92294b513e8b21e4fa760a09d1d60a25c8b64cbc64a7c458b54ec3cae4154e25d0f16294ad4c914a25d3b0567b2c23a57649274dc4d95c4ea6e87a9e0a2c4c913b0508b48993296781164d87a4f5b21e97a4f4919293a1f250459361e64cde16bf)
(br 161
(k 7 11 0xab12f6a82ae5e87d1e0a19b0f799053c4c916266c3e169b0c98482c93e64c14cf23a5ae0a2c5e70f458c94c86483d9c47787c1427a8b87bcc25c59949e6cf5ab2c2d44754657141424b27f828a313a632ac4888b64ca59e1414f9932f084a34cd64cdc574b5494b924a2363a4d45c3e16bf)
(k 6 10 0x227051e24248b649413c42799b0524a84b265e9b23a324b525c9d13e5e23a82a74fe16a78a0aa0a759ecb192466164e4c98284eb0c4ead63abf)))))))
(br 54
(br 95
(br 118
(k 7 10 0x2165393e49d56c108f87838ca53eb524227cc9988fa1829f47a649c92938ae497a4e19455ce260d542085960d063a14160c744154960a832511e18341a1c861e9d1294967e97a6e10c93a5e9bc2d3643d5629c649fce6a1)
(br 130
(k 7 11 0x90a4b430d792cfc65c9c48a861c5972f12593a5e22c99a1aac488c350913468d742d3210b60c9c4c94344d2264cbd562272f49c93a7c246ba469330f13f92b5d3b6109b6b8a74fc9d938655049113a4c94233d231397ca48ea169d84ca764e2869911345a44244a1929329d978244998e8d792a2c92b0e7ef10a75084c8ff2f42e1e6b857246a72721bd56185170b48861a859337)
(br 100
(k 5 6 0x21245899285872909fa2cd74cbc44891626e8b28532ab)
(k 7 12 0x94a745bd29389e29914ea113228445a44d7949434bc92a8697a2c27e97a75161224bd829d39d4c30516538a14caac5a943291425a88b32d32f18eb3c5c93a508929a4275293c51661cfd278e8b526f092ac949419b9415ca2c9bb0d1a1234d2534312778a535b12f43d27479af4924e2a68f87c945693911f5d494aa91b0948847a2d098acdd330b))))
(br 102
(br 159
(k 6 9 0x137355229b29c4c88f4d9194154e8d324264ed283054784ca6c5d9aea794ad4659252d5362354e5692514e659af354c853a34ada88d514e6489b6aa44ad24a98a66baf1)
(k 7 12 0x991374111a5a993311358b90587bc429d5721192a08c99889b0a7949aa5ca34c918a4d94eab21e6789b97bc6c66714e27e2e037c9c89a4b2f4d9294dd4e9182853a34ad788ad648ad26c8f122a755d443c5ae41d174783c5ae65c5d074f8b9192ad0f14fb2c5a9e227e0a9b1e282a3e5e35d9e8b))
(br 130
(br 107
(k 7 11 0xa12648d119485e622e8665822d226f2864a23d3f4f499236c29d1274fd4e5a93d8484ea864b2914e4c93a5a892c3c4ca4e304c28f859174251b3713714f3d918a1a764216a4cd0e3a8b84f9424cad44f8f6a50f665a764af1)
(br 101
(k 6 10 0x99242234e21239ea4e27e5e71b0a744c87d528fe538a5328f314a4cb0d1e24e46c8446a5e714ecdc1c53ad5064a2d6a23d3235425f5d87a3a712653af1)
(br 83
(k 6 7 0x12521ef32ac618cf24f0f89d8450891628f3244a167ca44fd4262a26f1142314ae0baa10bac54685088746c3d8737)
(k 7 11 0x1cc67ca49d1373c61e24cc99799e4fccf1293c537499572f2fc4c9b9422132f4e84a4f149875325572f35626c502eaee4a30c67ca65642c30616bb0929761617d76c39b8cf0f6bb8985ac3c43ce32b16a48586848bb2462f3711a182752465e6ac4d8a8f26e545e24258a6a899050916822448924e5e1852785cdcd5608d512f42e6e6ab050e9b))))
(br 67
(k 7 9 0x78b24d5192325ab131e25aa3c5a9e21daab6092f464f16aa6c1e73747a7e11af308d47bb61e2d4f167a9c4be6e6a8d52329d4689d1e68f5a992324d509d2647f978991329d67c75e2cb13a29423d831d4a56a4a49294a4c94f1d7888ea6592d7)
(br 137
(k 7 10 0x2352f4d4569431d092aae828c99232ca723c5591ea18e8a727293a2e97a8652cf2128b89d2b5e2648c526c45a3d56d50b923d1a23c5cb3c4d94e47c3d563056a6491d0ea324c643d564959f411435861e0fe47aee6f2125e67ca542ed)
(br 144
(k 7 10 0xcb2328f14eab02c8f347a759650c8f5c8d562a346a90750d1e33c99659aef11174deda11f3741c4691ef3a0a5233cc324687a9e3a11f3776a84558a12ad0a32d2e0f353aac65a5c8e90f4dddaa1a88c52e46aa86ab0d7679daa10b96599e2b5aa97848a54749bbb41413551eed9baad824f)
(k 6 9 0x32494a846a9726289d3c5254dcb950c1ca08d52e61e35487a3b437888b2d4958ed87b0c56b566e8f1aa13b3146898a748f5a99208f67c75e2cb)))))))
(br 79
(br 95
(k 7 11 0xa107d4ea64399e2c90d713a518e7432b927ad83ec9d3f53c1424292d4e1e13b1d283299f85c8aaa0a591f53b5b0e6a79388aa825797bb422c9d2e68613a5cd0e7e1f44fe92789729b93882a75292e65f0b)
(br 107
(k 6 11 0xcd28423c4cca59ab50cd3e8b1334e6c90992459a3e91a1167d5a8c90fab5234a14a4e62d48d1bd1e32c712d422eae929bd3b05117668cb22e91c960af1)
(br 101
(k 6 9 0x4e9721f5ab2105c9ab0f9086ac8c5c9ab0f66a3425ecd23daaf11e26a8ad11d4a5aa7d58b244b8a71f53a162d52e445a3c92a56a1a761e2c49d23e2e1fc3ea746a91e484974ecac4bd0e5f05)
(k 7 10 0xcd35494861c15aaa1087bb542b912f5a8bb4be0a0b982c2cbb8791925f05172828b96ac3e568f1aa2e43eb54afa1f4382864942d52e4648715aa1f4358882cbd0f1925aa1f4366a6c8291941498bc62e3c61e20b0f95a9c5196219a4e972f31626693a5cbb4d587866a6c5899ad5649250cd92a422b4a798c5de307))))
(br 69
(br 95
(br 151
(k 7 10 0x13a47529648910cd47a64165229d828b9264ad121879558ea75da7f0c95264a2525318b239b84e95b252e456ad6870b2620918ea7499aa9491932545521064aae0a0b29d2aeaa245e31db38c904ccd43ed25214e8ed235730f1562c4918287132eaa2649178c7686cf)
(br 155
(k 6 10 0x7f18a3e88ca42929fca79d87d31647050928c92b4ba7f29e764544cc844e9327f07d56a9ea6ed2724e49ca0aa6cfc8f8c85356276a3e2a0a0ab51e9992892b24d74e6530b)
(k 7 13 0x90c14b7c74678a0c952176d4c9aa6215aab11e9d2e64b0b23a1e31dad91d05aa74ab13a4c96af18e9da711dab9a1cec2e6e72311d4a48ea1f3b76c1c94a0a9181c4c1aaa8261a0a9d09d2cca4274fe53bc63a4648cca4274b3231e22a7432929ac953b1d67894ce40e29d0b538bc63a94d0e173f)))
(br 135
(br 144
(k 6 11 0x1ae9d18a27a67b2d3a478b12b5720fa6295acb23daa9714e44c56d0d1eab0c52e8715682c5966bb3c4dd966b87ba1c14659374ed4347b553af11724d85d2c59620a79d554e4158a8d)
(k 7 12 0x83b14404b53c58a8f0b2648590b2f16791d4d5aacb14e4748d23a9d4f5ae87055c75aa4951d1365391f3576c4c4e98a227350c238923491da4eae51e56c9bc2d365446a97223c594e89930d044d9320eb35282594ebc59618a6711a915389e91b3723a92a742764a4ee3af16bc142629d3889d354fa54cf342d311f5365384de169713a8c9138ebc42cad51eb1))
(br 103
(k 6 10 0x55a3c7892295a9c828b191878a3291ac67e23282c74c98b90514a4ec8c13a5cc14f12c9929797b2c4153a19b1778882c5cded7)
(br 151
(k 7 13 0x3145a8a1b55e244d920c1a0aac3348d2cc1482bc572192484b982cac8b96a2430595cdd8a772825a856b542e95b0b788485327513744cde9112e33556b982a3c226474ad92bc5aa44d5326f2364858964c9245132568e83798e2691d1e0a5346698a99414a550e169b1aa1da595a8274ea4887f56b55e217261544b109d8ebc40c22949d909632b474aea38fe59828571055563a7691a6f1fd92cb)
(k 6 9 0x10720a649e211b0515ac99bb5c828f183855c653b0d23fa16334b50b156bc46bc16df378ba3c3ccad44d1e244ad538b53259623c591e73722ef18385191766b2478a6e4dcfe47c15af3f)))))
(br 95
(br 151
(k 7 11 0xed244234fea105d82935525212b494c75da9d07f425321325ac744cc145563aed4eb2c1e27f4cb0c2b4c984909214c123a62a26a1a7532ab23a768ed13a753250a4750110a66b25323343ac143a89d4cc2d22a3)
(k 7 10 0x10b3b52320a8eaa685d0c91b2c7684693b5313b0b2a685a6686ab0992520b7538ea759e61848d3b0551cfc12246a3aa78289914f1d21e50e3b537684ea8e17271325085093a32d3353768a724430d2529b093fb264610a3f8ce991324284cd0d3aab0c94287548864b349d4ca8e1737))
(br 135
(br 78
(k 7 13 0x355194c46590e89c7492a830513142d328e92576892d449124af182d2424a8744e3a46465d05aa2271d7692511d42c9b35ccb92d449592278d24899366b97265d060a590c550c2b5da4c94f1355865c5ca73b49946865c14d750de33522e3794e35d3241c9929c4cb2de62566f1f452a9c629ae65a660a24a89a84cb6a943285db21)
(br 96
(k 6 8 0x47a94d5087529aaa69746a9f410a5ac4d56226a16ac7489a92226ab3563a2166a26ea1aac8f14ab9828ab1aa286ab23cd542a8642ed)
(br 51
(k 6 9 0x4c904559325d1da6a8c53c4b93560a91050bb626354b92848b93253bc60a1f446a9ced26423572789566ad8e42851364291214ef14891a3c532cd)
(br 42
(k 6 7 0x4945cbb4ab18aa71aa3b5564851a33592ad0fa414ed4491ab520a6a9053567a3c4d58e889c74b24743fb5642a1)
(k 7 14 0x2962e12139a85da539fc76a6a354ad3b6ba910875295a2b4cb3f8d50ad6a9db130b976c15221e31d3b4789aa87142538f14dc150a20a8f20a4150af15a8ad1fc26cad4d5310a732c96ca2b512355969109929d1265a144c882bc50ab5668ad11ea13344788f26c9978ad44754211e78a860a659fc6a91d898d52e60a29cc966a44633f)))))
(br 103
(k 7 14 0x51d2f11965cfca386ac4ca732e7e6f0b5569130852d6526ac74f15092b44ca1a569acfd3a45c5a8ff2b0b93567f134983268f131258bb5ce64fd053c4c921223e7e78ad43b60a20a8e9c56a78a75974b1aa285722853a5d8f1275ae29478a64539325a8d778a75972314b2aa266864a48ece543470a1828ada0cbe26ab)
(br 151
(br 100
(k 6 9 0xab1322532b8ea8c355074debaa11264252b44ce624d56ad1562d4ed26e7d828b5438ed5192944c48d944caa27327eb566a6c42532cb)
(k 7 11 0x4accb1aa3b4948931fe42d59ba841bc56c25aaab101858592b5dab510732d862271723a1fd5b25196c36abc426cea26d2210b4da451da1848b34c111a55ae4272752451dae8f1474b2a1898cd304a0a42b921260a42c5186a094118a4ca8309ae837a746093a931fe42a19585aa949923a3889978a759705))
(br 159
(k 7 11 0x21628451b559244e3220ecd44de26f11332cd78b828ccb8bb55921da9d0a36bca56a0d792c5de34b2a676892b25e6336160ad5dbc45398a4795ab518ac9226264c935546a18bcdc6b92b35d472314e5a91e9b8b529c89a84c53789cd76464dc47543138b82e96a8f1254e850c94b59491778d2c4e92578c8daf05)
(k 6 10 0x8ea0a4de17271e282850aec2b4ba2ad9a7f1aa14321a993e6f170ab3b50b4164e9b8a5b5ccb0a15dcde2e17256a34c909bc5e0aa114eab1da41cd78b92535c6bc5e0a9d15626f1782c24ff6f))))))))))
(br 79
(br 139
(br 101
(k 6 9 0x2430f13a5d9ac2e4d587b34918cd618504d69d2e5e6971724b8b927545464d7918cd25d870510a24cfa10a9330d1e0fa42ac4204851f5621f60b2330daac9)
(br 107
(k 6 9 0xa108f2059ab51262d5460cd1cd4f1b91c144494ef107d214cd23cf14995f5cd5313d82c8ce63c546c9)
(br 83
(k 6 10 0xe65d9f45d9e64989d20f213dc5dc144eb35868d13a274ad6a96230d5b18707668236b6c348e0af10b1305261f64679ad4414e61cdaa48c1ce42f35d8adc85053047b8f11b52182a1586a1)
(k 7 12 0x3246ab3443e5e3560aa111a41542b90879ee7324d923dc1cdee499767125e829ef25508c32841cdee6f5ca3c6a96a19a589cd921cc93788f135430ebe4b9cc3586ac846b0e65dac65a485e230e0a711e24b4f14f4d63564223678a4c4bb0e0b2550847c144691ef1097619e212ec382a857307))))
(br 144
(br 130
(br 107
(k 6 9 0x10924ea70e665d3e466f0da39a841624e9ce862654691afc14e91bc41c5da5393292c9d3a2367d29d4ad3)
(br 80
(k 6 8 0x49c6ac3c5d8852ee868f1255d9aa1dac12ee869b186799393546ad3e46a701f4eda19ccc342afc3986a9f5267986a9746d214a7a36a29aa7d2358707)
(br 95
(k 6 8 0x2aa3ea8c56d2f4c88d5cb0c07dadc9d1b4eb4c608851f56249d2912e93b4d3a235734307d589821f53a5c835a744e9f54f23)
(k 7 11 0x1868d0de46a3c2351ea1c1c0b16acacde3351a9b11a27f0708d95c3d8649d0f7988dd3e4608b1ce568f028c9d3a7d69a9c619a62e47d1724e93263172a513a5cd56461f44e9c45888f529844e9dc50656a1847a74b0a94cda7a345299a4e94130d1ab987895a5ec33ce0e03ea869779a469d0592c27d4eb4e4ecb))))
(k 7 11 0x32cbf3dc42a921c4a12657e65c3c5088528442a657f0712e32da625c53b4dee23ca71a6618d3318668d68d14a4eb4e76cb87850a5c5c9970f126504c661bc430ca750c74508cb29c2354ea178ca60ed50d34ad1b8486aa8450d2550a3c286869b13abf29e1eed1a634e4e25e0e11ab92922864a5ca3c9da9c34c974e88d5cb2c53856d1ab9a0c1e1ef3))
(br 154
(br 135
(br 95
(k 7 12 0x4e892c2d1ed313a2048d5cb0c4e869305732324634e1629c4eb047311ed382882a4a9d2e5862e492a3ddb7304c96248a3c66a04619329d186275da71a48cd10ac110247a64ad13282a764a30c588cd30d3b056589798239987053b57343)
(k 7 10 0xb90cd648f73264a80866d0d728f064a4c47d4cb9768b9828828ed4959ac9a1a6c5899a17278c8e0a3545c9262358669c1656a71921c4816a9e60c6d597856b256230cf36689d1e2186714e89d19a8d5cd541dd3a0e261a5d73430b1428c34e8f30e2c3b894397a3e0acb))
(br 133
(k 7 12 0x2e59a48d929b17211a66a04165052629997a869d13ab95188524a9d12f49c97a4f254051ead69897a6441447a665e9d2e586bf0399be0a414ad8ad92b359213a24b4f47c15a6076c9d3a11e6156b4d7ed7)
(k 7 12 0x7ba14ad6492f49d7e2fd3a49d2f78c7415ac9918659db1907356831b2dab23978d326ca72fdef0919a4d880a7435ae57e2029d0a52752e66ae431bc5961a661ab6bf0f1619a6cb8d891a9c4968611f2530e36bf7b89b32cbf14e5f83069ea7919ac768f392a3e4e49c2fce65186f798529324ea3d093b439a9da71b09d80a120de78a94cd2764a12794a8a34de34f1a73f53c8daf05)))
(br 130
(br 92
(k 5 7 0x2949d13b550f739a3c1659635a5c40471358f324cc32c88b29d0940a34575aa182757691aa1)
(br 106
(k 5 7 0x324c10deb1081a08849f46f58b2c30646618c169a9ca087d9285d2bc972158630d4ea1)
(k 7 10 0xf70f350e332743c4f5418791993b2c24b1993b5c0f314ed340c9cf78c8d729c6594e9d1366594e2334f4fdae8191d1464925668d318707539964247312524b239fb35396b8bb0ed7b9cc3ea0543290c610ac916260ad526405e61929311a37b0c80b4d962d4f330c498f324cfa87b4d4e0b637bcc29de63cc63488a760b4dae16a40a4caf84e50936b0526799cc4988553b0d431b)))
(k 7 12 0x41c3de1287866a6ccb35c84d150249c93c1c4051ef72be3dd331b8e88d9ef0794b245b63234c53c8dee0e631a4a848cd61b260e29cc124a2bb255088f5c8630c69365cbe1ed5097b4cf78488d9726aa84b515f8d8636a9411375f25e7ba8652c98387516fa4a4a632745094ed50eab90ee4d949479732f87bb4668b16b866a8a94ad60ef3)))))
(br 139
(br 64
(br 107
(br 121
(k 5 8 0x19aab2844a6825048d2c61223e16b5141439461424789357a342bd267d5899ac9)
(k 7 13 0x43c5899ac9026652b52359e1123e99a990fea1649cc3364a2c61219692a741aca7a6a3427596b182c8c509e20a6a851a3eac5922743e9cc612145366ea4a4af1828a6a4b05668f12848d10ec90fa4ea3a8591b0519246ac42a2a4c165e92b34e218a60c154e23a58b25969309e5788d284fe5392f2970711aa16493749455d2492bc42154246c259ea3))
(br 101
(k 7 12 0xa50c595a3b1309d2bcb24163a4886f2bc57c65e62745899a7d1e657a3c9390a66b161e8d13a5288e9e68791367a74619e6a53e91e0f787b0c87a4d8a97044d9e57d0449a3cc52c858b0e3a282b086b47b0c4751961b161e505094a48e93d84d9ca0a328e8cd94b148e90f425628f79ad44796a23d1a2448b3e854dee8f5788d25233e267d18649a26c523d2e1868f25a2b7418eb1457889986f74b9f532c9)
(br 83
(k 7 9 0xb51aaa1037b5627052268291591b3c82a2624d139fc74468fa30d4211b909eec36289d1827d042a35868f085618c31cdaaa11ec3c3e889a349362a445a8214a0c9d5713628b11bc7f5088d30d1e10a8f28411d534d6a59eb161ef3)
(br 98
(k 7 10 0x64a4c0d72f3361e142579ad92c311d9e8858599af309313d3599ac33cd1f2b05c8972c9230529625ec2428af38b252611d5a9e25908723d0a5792ec96189d14b968a12528ead66e87335e7071564ad1d97882a3a752460e28248a34f1285aa25c7890a23b4b2160e9327a78a4e42aad9219a8d3248e992508853351a9324e6691d1fc4590b0b47aade713)
(k 7 10 0x12d2ac83a34469ac1870f3cd1a244c33cd2e43cf355a3c498852bc9761861a1497798931726b28c52c142d52615e6b61a3e5624258b0c4b58626ec32ccac0852fcdd871d04b97e6e12e5f96bcc25d86235463987327a9710961a14bec98381142c9ee4b2b1275752d13a96c66564f41fe96428e7418eb542354611d2fa4d2e4f51d42b2626a1)))))
(br 107
(k 7 11 0xe33713a931ce0a15a7387a343490f4c852682733cca20e72f334a3414e228d0560ad421f2f41447b35320cb3751b2438922519e633ce6264a0944714850a3ce2a33c8f66aac2965e1272f6497308ddce6ea312292a6ea08f646d8e0af1)
(br 101
(k 7 12 0x992461627519e59828732151587a342c89d164ad9885911a4cbccad3881c51ef30cf3999a5958ad45799e0fa6291e7519a7b945829665630d138e8415726ac8e1e48d135688f79a5c58932454993288dc3ca9b3ce6186976a897186992c51ec9)
(k 7 11 0x78c1c3246a992f13b8c9192d53e878b248d25cd71312d55a0a78a0e44cd6b9192878a5828c93ccd53c62611d4a66ea0ad42e68247643050a0c14d54895af183b14648b525c17532c9619e64dc4dd927319a292c958bcd5a1e6972ad7225cab23a489e63c592c50cd3c5563dc97c2d2ead89a3c788f18e8f15691533462aac8e95af13f9132d456a3aab3cd1e47491678b1304d51aac524282962f13ce1ea7))))
(br 130
(br 107
(k 6 9 0x2acc118a2ac28e5ebf66a645fa1e34c779799e1bccf4747b4283dc6d074bd9a43d07126a194669cbde29d21e558ab51937798613c5a6a5)
(br 98
(k 7 11 0x30d2309b4695630d7e0a59b9732b1559b972751864b4cda7c06472f1aa29cbf9184cafe360b2cb97bdc183374fc474c32366f01b58578715fd0c93a38610de710971866f9596461946468a3264e25c9d425c6fa78b92749961c065f070714c87313af13b899037b2e5e8e8cb61a94c25c84c902389cc408e297184b6bc51b0f)
(br 92
(k 6 9 0xde5f9cc9724a38bc41ecca30c4bcbcb2a509738ac40ea9b20e5f91e863c4d62149f897a1c1c6593f83bc4b28d0a1c8d9e2aaa1c8e5e28f433ce0ecd)
(k 7 10 0x19b3f0aa9bd464ad37406472f43c919237982cc8cf395887a468d0f348cea2c49d2ca5e86cf1a634cf38399e294c12c61ea71621b4655293a33c4e95552c3cce23443d1a1e691a5d9e9d10f48d9e0de46b0c8ea364ec8cd397a94b2cb18225f011861c4e64b8c378c3c838cba1c753a2741ceaa2ca34539f562bf))))
(br 121
(k 6 9 0x5c8cb4b9a72b02e56297236133735ca39a70720e8982c42ca366ecf4d8b10d68d5c87694ad32354e12e9d09756a6461a3aa52c4618b9a0a35970f)
(br 118
(k 6 10 0x46456b4e568dc24698a1cdc2344e95b41a1d1d7f131365f89dd6d2b10b3f538d5898c31aad3157372fd134783b85147b4c9b032a3d325588996f389cd3abfa18a52fc5594a4eb4daf0f)
(k 7 11 0x1a70712e2361e43de2cb0469a6714e9621ac8f1e2714cafc09b3a8b3090cb29d4b01918a732c23536235962757f432a64e57e539966b88d1943abc455b5c4eafc78b2e871d87b3c9186791997a5c23572d395848d2e559a72f568ab13a5c95ad3898752b4f123a17238cbd5ad38384e9567144c46ae46787d316761e29d2cb2c6795633c274e2ab8ea9c9788d29c3c4c228a3e7629c8f55ab61ed5))))))))))
(br 128
(br 94
(br 95
(br 98
(br 127
(k 5 7 0x13242a6c4dccc4b9326308d24612539cc3491a216120d631a14489dd32a3)
(br 130
(k 6 7 0x26c971168ea3448e3a1fc9b8da6446d25ac891a65258ea741bcb39c933388269cc812764a1371b2753291)
(k 7 11 0x22a0c32f25e699aa2c4553197a3699102558694ec948d9564d434c953b09051c6c4daad0a26c974090906945d3491893a06732072334c953a13a194631ae6e1946b8dc8c8dbdd331d097a753226f2313a9b9e32f45a12262348f148a2c918819ca65099689fcdc45c1c93c6e3a136810c251aac91a4e2052e1c6069d92c2c46c53c751a4c871246991273493738c953af9)))
(br 89
(br 130
(k 6 9 0x7110a282a312597a3a9d408999258e99a9d449bc3365e8ea16488851569124a9d388378cd2ea74ab44a2c8e891216362444d7883b8e244dfd3a99)
(k 7 11 0x4d8aa4a8111692a2440a642a6738d91b789568511d266a610315115a9a3675115a99158da16822a71d1564ecd48d957159987125eab13a564cd878812764f5392c4422d1248932122ab13248c6c8da0625aa0a664e9d92be450537133554284cc9d0f4dc84916ab12f45896d36129d21e49e72f19a81173748aac9d089135024edac22485558534ed564b0b))
(br 107
(br 85
(k 6 9 0x48d1309fc8d224ec9485c2487a161118e91d82d1c9ca5e9bc2e268b13a086651650a44a460a67726a89a2e1624a42d4c4890b3f1139aa2e2333)
(k 7 11 0x5ac6cd323a4766e16b54ce71d8d88d4bd3342d728b1020c6853291b3f90b20b1347442e4a829538ea04416271b45a649187b69899a4a5a9c4e62a439a44858d68b5ca7c4890a9291d45885a2c18d0a42d03459949191da9a06739b95319a42c2c429534fd6b232469091d2aa5ac46a6738da6c81881aa6852072539832c949b919f212581a6c215a689833cde068b85842d0b1327e93b4c45923929ce0a9d))
(br 152
(br 146
(k 7 11 0xf90674c91d42e6a42c3999c85b4d0a0c28b224854d9948e8652a69b858731949b7cc6c44899cfd2244422eab0b42aac48cd340e165490348e220de3512328a14b5388a9c4443c2c24f532b69fc0e2248c9fc0d277c9bc88a3a43e173509ba466364a6cca9d12d13a274ea512062aeaac0e5e4b6a6658884490a3713642d5616b9)
(br 154
(k 6 11 0x48c2ab4f4de470b1414590343c2aa1687a74f13fd3222667d045ca168d13ac911aff848f11329d2a654d5b31aaaff5acbc2d46393a7e4fd464bd3f818264b54ec9e26234651274ed0432ad5a711)
(br 138
(k 6 9 0x2be712a62d4a39792740d5614455206699157311042d6da622497839947558d9a68512d31a6ea6ff)
(k 7 11 0xf914188a1488ad43fd0b4444c9f23e55388996aa1278d9fe9913244866d4ce3115acb422454a066f29e222a49b4c839a071107340e226f3a8894cc3292f3489f1fe73574e232469195128b08948cca9913339a46898ffb6a9d0a1fe8d86588a242375b40d2f32a644fe0e41d371524cd9a78cfe368191b3c50320673979c56b1d))))
(br 170
(br 53
(br 145
(k 7 12 0x25e34a3a8b34c979944389b449321a52f428a7146549332f3284bd165aaa4a726c2d51a9f39c6c22c30a7e6653897a2d1225e34a2c34a9d0a0aa32a2c9721532ff105ac896a4b0b349273fd37222a6a4a7f0c999cbe3a50485d352566a744bd16234855393f9289d25e8927242e9a8d105b889d25c9b97a1666b9)
(br 153
(k 7 10 0x872f3dc8da760f627ce71b2e65f0513e234994b93a52432a0b210552e51b152a71d23b3545953116a98c7212b25cc54318539cc89a9c750aff0857f834a65e226c993297227e8b2d53a1737113269698b525c23572a90aa5aa6492a74a70b)
(k 7 10 0x12723b07132ff26e9791d4464e53d2f29d2511d97ad6367309baa71d8384eced539388d25e9da2c42a65fe3072f2933b13288a824756a92d4e361945123432a649690746e3ab50ca4e9732585a8c23a4cbfe6e1dc63223539385ad9c5ad4c4753a5ccfc2e64a8ecde1628c9d13f438fe34a6636d3)))
(br 44
(k 7 10 0x11113f8984ec4e4e8dc1440cab46e231d0912760a4b5350919c89b2369caad0b0530ccc26e734491b1567f1fea346839a07114e9054445260b1b14982a6b232a654e36998a313655c8e7e8191b89c750aa701f29b44cb59a05f519367113f978738da163ab5)
(br 146
(k 6 9 0x48c91a174711ba3aa6274ab91cfc4fe4681aa72f29e42d03b995c4fe371d0d340c3287129d4d3b07)
(k 7 12 0x1072731b13f8991181cbc7bc8c488914d92326a85cbd7213589cbd23474ca474b1a172f449353c52fa787fc747fa1691ce454cff8ec1eba8b1164e91340c3dae4459c51a46c34957230e645c4d034490f1471b40c8ec4c1a48eaaebe9ac8d0aa711145478c4e5e146cd8d83991397a06891fe83a3628c73979c63ab5))))
(br 53
(br 159
(k 7 11 0x1232d454d373c50a3c43c65e655ac744453a5ca6f3516f54d3a5c91d9b84766e81274b991c9446cb98895f4be0a4b42190b054d6160998296a92c6c3488d9786910a9ac755266a74414854d516b99193b25b0b1254299b2346c4953591a173724a85ae54610b9a9044e954929a49aa0a92ae5a767)
(br 49
(k 7 11 0x47666ff4bc415325aa4b2716f54d274bd3a283055c88b7fcac959099d8ff9987fc5525a9c1c4ce0a928b98aa128e9051a64ec744ec2647371371fe8ecac8ec8eba49d2f23a854d5321354e973111724bd3b059991109d8ecbd6a23b372469d2222760ab99292322a42bfe1367)
(k 7 12 0x1072173348c2e60a78a472f12f49e2a29f239ad4c3fd2f91cac4760a1fe5ca362a20aff14f91cbc97cde6a48c698e64ecde4a4d13578a0a4bc8ea2a9ad4ce6475355189ad4d0b6994f4e5494551d0459325a9965f352ba2354e1a52f9996b3d0b997c9646061475092e51a1a6874cc544f93a4cc142666e48d3b251162e51a10eff3c5324ecd49b67)))
(k 6 9 0xab21688cd412397a166b090738da468896b1473f8e91d25b119a88d9ecb59cc2149d5589c89da4dace72382a9c424cd91896a8c7b27a969ce3611a712147b1123890a8d9ce3ab5)))))))
(br 107
(br 130
(br 141
(k 7 11 0xd31bc87a9c6787d2153e1168929c97a6ed6b5102449221f489248ab1bcba4c826d9f372272f42d041cc770e69f918731dc8b27de613e7d69d3c9b89b27e8e9d84fc8c4c93ed3a7c841ac929325386b5aa6e46157418991311a6b08b3baac6788d2d4d69b79853aad660854f9f44e93eb516635a65a73f)
(br 92
(k 6 9 0x85274469222cd3a48d3e6f10a4ea9c8993753d251132f87a2c53841d0a392064a2bc6f13ad3a7c8444d1648d4e29c87a268b558ab275a73f)
(br 155
(k 7 12 0x8b079a648d4599449832d854f4c94a7d1e609332cfe4615632cfc8b89a9c14ec1398ab24e7e0fe39a64ab3190b3cc4be7b1345a244bccf39846aecaf33e4604f9795f2343d2724acf3190b3cd1649cf3032902a72799f239fa6c2ac979bd121bc37a264e43ca71f4a0aba6f4967ab3)
(k 7 9 0x66cfc48d2f3999b2114e1ed6a27cb337c9c1cc979be428784fa867334c224deb393dbc9287785a260ef2349e9e4ec45d3c4092229c8b44890a2edf438791313a4853659c9452512b504144a2e5e0ef270b593830a6cb50e2a7918b50e2a789d867eab))))
(br 85
(br 102
(k 6 10 0x1271e691d3c8aaaa929252167a5c8999bc90c94446a6b54dcbc1dca7091c94a74284288538c756a9b278a7494b52fcfc3b88d10af95382d44893f42c96a71114ef915392c2d370f)
(br 137
(k 7 10 0xb914e43d2f4593f8e88d27488a728b969944b65e4b67e879dc4be162bd3f7992f161a0cfcaf888afa5ef93ce2a42cf308b2d67f119692f08b9babc5aaea8884f42cfe3a891214dd5e878f954cb91154593a4cd0942ace5e23a88a6a42ccd0914e3bad67f3d)
(k 7 10 0x504b54b66b0b0751c485a7a6545899d54a51d4654484db244d93f538f342d0f45d550a12d9fbcc87a5b0b2ec844442d51210a4f53838ad5364e4a929c8e7e0ee14e7f2316a849094864a96c2e5e1234296a9b1f2224591166588cf61e87)))
(br 105
(k 6 8 0x2364e891aa48ea74d73d087a2d524f83ec9457995324fc8ed55254ec842165ca2d52475354c9354753b13)
(br 100
(br 78
(k 5 8 0x6f92b348e822d9a85aa96a2266b1066a8909b1de4249c7397a26c5)
(k 7 11 0x919239295f48e3a9910f45884c8c66c3d0a9b22a0f392a2d522434f23a8922692a3a654c833d0f42cf44d61287a2b2f1e6579821e64f42c843392d399154750b4591d9fb353737125474853cd1612d449ccb34c8732cc894f92322a27e6b5a8cf2473f27e6b42cf4214b591a66a9a7f2f125314e62671d4950b210de3ea4a1c5254589ba92f35049793f334950a1c43786387d4c92a3b3f5ab35371b))
(k 7 11 0x15526b610c52666b4f14e8e9534fc9f9993b3d17613284a24e64bd3f8d93a8704c9ce6e5c89f9ad3b1313314f1daaa2acd0a639ab29e8f98989d07daaa2a9b29d9b0f23a10ea526489a7aa79192f2473d14f2587913226f34e90b09f66bcc335e68992f91c742271d24e4459b2d378cd4bccf9184db361f5324a48e3b3f8d88ea2c2070b3990b475168911d3988b44de6a727a978f366a6e6eb5)))))
(br 89
(br 135
(k 7 10 0x32497aad1b26a92bdc4ae8210283d4e4acd282968d31162254eab8abe44de6a92943424aa94aa1c96422a72566c2c3c455a86f942eba224731dca70ee990b94b9f49792fad91b4be6e58d3b839370ff1b2e6566fa089f286ada0e95cbc9ac2e4b05)
(br 151
(k 7 12 0x15526a88c4c928cd4e87d22d7244c3b95b4dc39cae8299c6c495338e844c9d4a1c4a0a259a9d107227354ae8256d5599ae4df052168491345452b34554a57cc950996889cd5250611be0622c873de6b1113a2b52249437c55121846f42be68211238a2cad8894ce266f82aac5ad1312d49616739b967042d9e66215335f0518e69b26626506566f133378d825d368122a22e6692a2426f094da1556c9)
(br 159
(k 7 11 0x42c8999a24b111131d7bd0444e2229e4f2d0ab429279a8f79292d4d616d328285bc49399a1463fd4c92d050b1361bd3751c750213685559e2c907f838813c5922e49d2649f698851129d09f4297c3e87f2745ca16822049d8e93f0737842912a73dd5705)
(k 7 11 0x11d23b255043792ec93c444a8246cfa27a9d4ac8953c144b9e6496161024ec750b2574182c1c236f720b07a082832744aad4e1131d23b21112cd08979a23131e73d1362048527541958b929c3f9833744c144552178941888d33263a2644ec744e90a3fd060b0737d7c42d72275216999212f0b3cde20fad325c60925ad9be0a22555414d3325ee2e42e51b37c14c921682bc60e9f))))
(br 83
(br 85
(br 127
(k 6 10 0x1163f9847396bdd0510a2cb34919152671d3369a1498ec15e73723a3e4214b33f9e85ccfc1c4859fc760a23a9d0219967e8d27a27f3d8ea159b43)
(k 7 9 0xf327a66a0b431e6446275f0b26291322acd7c84eb3622164c582d3c9085950d9a898cd8888548c8898b1309d224bf4382cfc46de6556224ce0a164c511196d3c166233f89bdc66846b36864b42159a89cc42348566d0cc57c923236316d713082668f952d0e0b0f))
(br 120
(br 130
(k 6 9 0x879dc9197649cfc90a3a2872183a268787b2869fa36465306126a4cd4344d239f9650b711e64fe264dc329392cd9cc59183d9c48523a3d9949fa36867f)
(k 7 11 0x49c6ca9a7e93a0743262296ce27f3d23a9a996872324e8388ecdd07519370df07908851fc96d3e26f323a2148d8a93348c2dc1c15532c75e737908aca6aa1a468d27a1fc90a2a5346865314d35313d2b6871d4394322a1963b37518a513fa19438ea159aff))
(br 90
(k 7 13 0x33c88c3c494c19390f81a748a8f9928cf8e89f4fccf19a82c3ee221e93cb51d2cf0560c6c7c87d24a8ea2695a06f3226f9378a1dad2323a82a4af99f882be61e0ee449cc44902531e68ddc42b87d7c83e913449ce3ac167cdc9aaaa23a812244f95550e3a7120a669467db8839a2428c8e9ce868113727f438e9c4a61ef1d11da1c1582ff)
(br 70
(br 130
(k 7 10 0x2861c60f3f0712e4d662cac5d9dc8e8fa10a5923a669c47d8d871164c54e91112b2473f2ca15737111d3366e27467a2d720c28b28cbb7f94c336c248c45c4ca33ce6e1f6365c923176f32561644c9f4c59ba8dfe7f)
(k 7 11 0x33d3f9ba3650dff1d2669689d2369b99450d0aff8ed54899ee147372e59e50c51c75ff350b9678a6cdc2ecfa2b4d76750dff1514690a267b8851fc958a6a329abb7fb147c9233fd0e1ff35246c57b8f98987c9ff554559b0f))
(k 5 10 0x2e42747f89977370ee4f8a39f89f982852266e27d3a224855cd548d9727d0fe5c87b1cd3ac5)))))
(br 98
(br 131
(k 7 11 0x53e42ff43c22de622cff3ce5af124a4b4f725a92a8de62649ba8c51cb5fe24d53109276a72f4851306f4250a1bd3a4ca8c51bde3ac91164c82b73797d3c9b92e378994dd1d4612f3291a4ba2c3fa5e99a1818d2e9b1166f9989d21e8b4cc57497a3c945d82cae46b25e9b4b8af136b9274df4195848a2c28c7f4cb2428ce29c89ca44bb4ca34b59e64e82049d92a729b122a35c933789be7f05)
(br 77
(br 130
(k 6 9 0x8d20453ec27d17246cfa3dcaf26ebb25e8b4091b3c4458deb948ce413f5c93a6f488fa14ca7a7eab26e49d3b2f40c943990fad845c4d233242ece68d9790f1932f8d851a472f13748a35fe99)
(br 123
(k 4 6 0xbf434ac7fa5c287357fc3c14142cfe9eab)
(br 137
(k 5 8 0x17c6f12e559e222a8ea144752d30ab48d88aa5a4f9ba65932f1f30f)
(k 7 14 0x4cbfc19309192997fa8c8ea4a2463b8e620525a7c2c55be61e11a6488d11a991f69f4d7fc848489942686959351ff15a790921e1e15e8493b2313353dff2d4b884a1487558a7a5a8b3fde223b651cc132a31acef23092a13533984553292a124f2ee462148587791a654649607372461773748d472b266498bb918ff42c425772335884a149ba469951d3d932f))))
(k 6 10 0x7f89d97937132ff51b24798de8786f97864a65ff0507f4692e4144ebccde325ee2730509d4552d648994ac8d9e25ca2e0b4f19278ab65e4bc1f499328970e6c92ad5b373c4bf13)))
(br 92
(br 131
(k 7 10 0x2167f936a519b0f08b116ff968a33ce2af11fe44c504faa38a8a0bcd0b92b4c3d9a634c9703d94d2f1fcca4bcee8ba18931466f0a33fb4c25d265187f6997ca19334968e44ca5a08a528c52d3d4390851b4c6f9f94cfb05)
(br 77
(br 130
(k 7 10 0x95d053708d204de48c99a4689cbd174f10a089246273f08924673333789f89735a249d2144490b3792889cbc5c69e42c8d9b89ad3d13979ad17551562ad0a4fc528c695a5e4a3fd0b27e90cbc679fe4f89f979ad1743)
(k 7 12 0xf733410a9bcccd64cd9b23067c4c22d09429ae6a08b4291a6b8a854d2b35cbcf7928f724acd44e1e3fc89911aa99449533308f645a965a9706f2bc85c26264fdee2144090b2566aac488ff428f33790b15a1a50b3112129e9bc55fe2951521735979ad16f1))
(k 7 11 0x15e998a337c14909465060ad30af25f2d3cc9aa5b115590b699e225e8b06f999642ba66244a3579f60a29e6788b10b099aa2a25f0b26b1196a5cf112e4d62285b4c28c69a5c9d3784bd059e25c17a7e959bc9ca6b4f0df3397c14d713)))
(br 137
(k 6 11 0x8ac244bccf35cb4459158490b4753596a3445a5a0cf35cd612c913567a3a85b4c1a7755963a50c6b9a99419f1d067a5f3735c559269c6c458be25f0998aac1ad4a24ef38aa3af1)
(k 7 11 0x3fd2f34c3fd9233da66b0979b992324ab3c4428c93ecde6210aab3c6861927d116324fb43438918ff87d0dee22aff214425febb212426864269e9692d424398ca969866e9725e1cd2f9b884a1418e6ea1c55fec904de4250e7a8b22a997f88a9848aa665ef135a6c798c90d6d38e8699ad0b8d83cd4a6b10a4bb248a9154f4d6d37f879a944c916264d61166b79c55e307))))))))
(br 124
(br 98
(br 130
(br 78
(k 7 11 0x35c99a56f72568e8a6c8533c0cbd0f2424ac9b929255292f3de3a9717e24a9b226bf9fa564d44cc7497a7e47a565769e5fc94ee4ad4159c9c49c631de8225733485414083da568b26e93b0c458eea72ba29d2ba6c84e2cd)
(k 7 10 0xcd236870f05ac3e872f0632cc9330e1f2b1e63cc87d0cee59c9c9fa5e294a1c751a2049ca943b92f45a359aab125534fa46891d753348515182acc9e3a1e4a51153c85f9c5168d08b4d94a5aa059b3714226ca524ab53e92b0b5979cc97c545296a40aa3278e94107d8ad343b8b55fc751a1367920422cf2a50b53b92f0c2bf45a359b1b))
(br 142
(br 95
(k 6 8 0x21c5a9864dd571b0f24090f2f14e4ac8dcdd874d29a246792055725103979271666197451986b59b92f2bb2546e4699)
(k 7 11 0x3fd4d0ff4bd0aab2561ff4d1565acbd3625e8b56d7c50d25438f74bd320eea744c4c9ef2b132d74ea3644c50d259fb5d56264132a33354f431332b7fc8c2acf39f9fe3ccff0cd535ff733b9274845596acd44c16a998acbc2d582a6a4297bfd361434d12144d2f508a2cbd6a993ce563245092e99156a722c97ad55b37))
(br 138
(k 7 12 0x7913743e56a128250afc4c92e5a9f46b8a744cd7a79034da565f92326e87c84559332f2fcee264ab25ed71366ba422ae270f29abf45a3429ea1bfe462644c96b2f8784c96b2f9b97e48d0f2465f92fa1bfc5a8fb37318ab2fcc913279598c92fd232ac1e54b371329b9570f45ab422ce222c87a6f4d3c840a5c348f2ab52843e9a9b3ccab156770ab5fa2d1a15623d5a792056acd)
(br 146
(k 6 9 0x7bc6c2764e8daac97b24958adac856aae4297cdc5693b230730b340cf234a3c458d23caad5a0b385c9c85a073748d3abf)
(br 154
(k 7 11 0xb34dc4eafd212622fcd25284c96a559fe7722d5a0ee31cc45f9a4a54ec8c4e5564ade60d732aad3725ebf458a0a6e91cbc93bcd3a325232fc9394197aac79cdd5b1303b8f2990c9388a53ca2c116731dd3210e773cad55a09997bfc48686ab0d72fd568b0ee574ab459a4a5468469c423ce6388f2b31575f98c21c734c9dc4bd13398bf44e06939a4438f24ca953b0f)
(k 4 6 0xa70a78da27412268dad45053a46c9cc4d1abf))))))
(br 102
(br 90
(k 7 13 0x2a48902ed0537479e44d84fd274dde68f26cf244cb426c96a6e8f3c9131d08b8a839c6d13a291b11e879ff434381ccfb1b0b24ad133ea3e0a10f95bfcb888b1de8b1b0e6498328b31b45cdd9e2867911d4296556a712b8ea2611f050df5f8d84982c8fb1b4d88116d1e631364495a870fa44d1f059784b53982c6e1e48c96d7c877fb2c27c9b23cf228b39235120ca8f09f28e5a9c96502bf)
(br 130
(br 83
(k 6 9 0x89952528d711b4332cdc3de664de2695a3c87893a2691a1e65a1a74a1a6691aac3b9661647d1c6e21866f4fc2ce4f5f0decf2fe8a19477246592cd571b)
(k 7 13 0x9d026882a51765e8924f33051a24559de5e8b13a12f43e57414cd2e274de649f42743792e8f9396113b2b4de1ec323630e1e0b25991e8b113479666f9786f047a247753cdf1b54b2cb196623cb38985d272650ca9123432a751646d3724493a7586bf05593b139784ec4e4e0ee44d27a0a74fa0bf97c4d16d7))
(br 138
(k 7 9 0x3cc3c52aac7fa1ecb1566486f29c95a6ec32ae1eb321e26e8b26645a35921349994e4599556d728230c8b2a88f11eaa9ae8b32861a3cd729e2cc8fa09752257c8b0d6a746afc4d92e2fcab538ab0711e5573709ba3d4321bfd16ad)
(k 7 12 0x236bf116ab06b97e8b55ce45393945a3444d0f6795617e35d92718eaa429d5644d61153116488dac21866322e229d12f4598622d5646ca722d9ea95fd146591a282b30236871d46e6e91a9d5613a7d11a55a9e1e08f8ea2cb308b4d91d113458fb454eb5d92851ae5392e29cc314e32d872d8784f52d2b682b311349d234b68226c771bca0a5a8f99b5c1dcca48d1d23a96c6d3925b112ca9d56a5))))
(br 86
(br 146
(k 7 10 0x13a67cbc33e364bd6a4bcb44b99e33e5ec948c13647a84478fac925eb567cdc6794e21c793dd1e59aac46ce6262994fd2721655cde061424bcd69909950aae4625eab2829909d23cb0aca794ccdd66bf)
(br 138
(k 7 10 0x12d32405d45b26a70f113679232d44f916c997c6c3b96616a7722cb39783ca9ca108b3ca3cb387aac4594e2ac4d897a6d16c9a194303fa2c99a1c8d96ff23a4bd6a121a19dc6314e5a91b2bcfb1367cdc359665381ace681a268f0bab3458a108926e7939a3d6abf)
(k 6 10 0x97c3c5fc6d311e67d1fe1952e558b35f855b2448d37aeafd160cfa1aac96afd4e2ad4a48c1fe872ad16c942855cbd1319679943978735fcb42ae5e50dfe06b97cd57f2319e89a5e5fcdd6b1d)))
(br 90
(br 95
(k 7 12 0x1324d1452c8d347c14a2840c1440d1e196629992a748d830cd347a664e2221a68f14669911619ad3327a28508f25d23449cde9998cb4265253c86f26f254091b1032f07fa1eab11265254492f13b11112509028712550b3c4bd0398869cb49fa5f551a661cdd1e125a9c9d1b4dc54e4e8dd14a9a472f35a64ca25e8113a8299e5d304b31d)
(k 7 11 0x57c95b3e267d1ee4ec944e89d13993d148da4a51656cf3ec144ad9e2947d829ef2d2b213e4dd0c60cae0a1e72b7b8ab7f8d3414aca0b3727e1de6f131259bcad9f1d24a4bc44e5f4524a97c6e0a3fc87c4c5b4ee448fb2f12f8dc151a46d0f21e4bbdc23c7d4383fd0ea55147d4d91b0fb23a7cbe5a20b1b12ba2945554a98dcbc1128199a5e9593f4ad2f23ea68dbdc9792b7bbfe3acb))
(br 82
(k 7 12 0x4852f137508c321e1e55cf4539968d156599ae13243bfd972d0f353895bdd2e30c871eef309b979ee991328d9ff23187375087fa6ea713f91b5d571d13e55a1e1951d0ca5d2758227d1b23cf743d372758604ea7cf2274df2704e9e6870f59822d2e4cc6b2ecdf4522659a663794f91c6c516561f48d4765e2bc6f8dbdc2ce5e2352d8dc3d964bc37c9d3721e899e68f0b29d14e1846f18d123baadaf05)
(br 78
(br 107
(k 6 8 0x97c4d232473f21691c850f03bc96169192f8987d879cc584fa2cc476869f5387d1a679a871d928bf27c44acc1963a4884b3e9dd3327)
(k 7 10 0x9fc8ca7c6c3cda72b122214c33ec3c1e53e23c8e9643bac22668a7d698590baa127d832712792885538ab1cd2227a4f66e5355995c3c379613c83ea5c92ac27905d8e9beff276192b0929751e4953f270fb0f69acc1871d3292f1871d4b91348d0f26f1b1172f398a730d1d25e4784d59a664e1549116b4fd4793c764abf))
(k 6 9 0xde799f45d9943e86522636cb09132afc698e64f91622daec11338e91d28699c9d0b24e1bc9997c4e8a4fcd7132bf9b89593ecb14e4cafe36a1)))))))
(br 89
(br 130
(br 102
(br 149
(k 7 11 0x9f14e61a7413ea730ee2590398a7479752221ec34e887b0d4b491374d9e645a041e65d47a1e4865e21f410814864b2f1613cd729f3e91d57c92cbd160acd847548a3ca69e641d0f0e3272e8ea9d61a5c40a3a978a911e91112388ba3aa7586bf18623cfac9)
(br 144
(k 6 10 0x4f8559dcb91f4ad9be5f3313e41d0f85844a94b90e223d124f0e65f2515224a895293ac309d27e8914492a94dea7)
(br 159
(k 7 11 0x8cc2c48c7422e320f24590b19b68594dcbf2ad233314a6489d246ba0e454561299565fa4502102712fc449026f0fac954c944dcfa87826a048c8ee8b5584495240a2d7e2929d22442ae443eb62fc268fb61898f317244c2e6e8107517512a937d0427cb22e49d2291309d8e93f073788c97556a7)
(k 6 11 0x771be8261afe37373dc8e93716c9ba766f5395f4e53b06f53cdd861bc9f99c1c9d92da091b61c3c1be1e1f46f8d91346e664650f46d872f))))
(br 78
(br 35
(k 7 12 0x5485d78881224a12e50b410815f93f9dabe2fc43d235d85a5e1ee8f2167ba8ebf0bf5491b78cfc96a570f12e5493d42cbe828b27e8e93e41e762432b9790f48617251ee4ac37cec9f87a9c838908789e66b4313548cde1e0eb352465e1163992f071524bc3e56c3)
(br 191
(br 149
(k 7 10 0x699fc939bca2afc584851be770f06f87a8a2a52192cbc6997e2b26f4ed2f1593792ef3b78114f3ae9bc4b8dec524a99932bf9bc747b8bf34d0a41d2e2fc31b4c608f24748a6f93a7c1cc978383fa5cbf1113c9be4e57d591cc17572aca5c9ea9aa95761ec3)
(k 6 12 0xae94e17e698de3ec2c34cfa584df13a0c9c93952978f14fc942fd024c9e220e92afe8241d4e50c4ee4f2541da71d030e6f078ed244cd258582ec9d0727d4f21))
(k 7 11 0x8ca3a2be6f28abf958bf90c1c57e6695bdc41e3a8593e4752578cfc99a42486de27e99cf50a2fd2b54889ae4a2cad2f2f0fa1757244d4929c979872b3992b4955228f2578c3c4ae3a17e3793f074452f998f10e678cd48e93b51e16d328eaca3a97cae4a41c92c9d0f1522152540c754e43d27244aeabe8790f548a11e4bf93cad862d)))
(br 98
(k 7 9 0x552e4a508b5c839a64459863dd324d4883c516812444c9e54b2d0e65588b409491cd1b2052217460a5e7312f6497f1b1365faad331d0b637896c2d2e0df2b28ca512b4ba466e2651513321326361bc408aea5a6f95a5d727d)
(k 6 10 0x6f9ad04a721697a2c4f81cc812e5172f27cf213f072830f2569ca2a5253523b214291d1f42ecf5532f37b2c508a910f22a54cbd128b3792713e4ad37879cc45ae44860e87bc4f2c3))))
(br 142
(br 82
(k 5 6 0x12161bc47ba5e24448c942b67f411199fa9d9aab)
(br 98
(k 7 9 0xad20497a6447903190cd24e9fbdde6ab15a4889d244d250445a45024dca0975320f731a741e8f2504ba7ba6586bf0388f2973987947892a12459e4855592141cf70812e88510a817bafc3996ba492d0e699d7d379088397e95d7c8aaaf3740cbd32c9)
(br 102
(k 6 10 0x9d11ead10a1bcc33ac64929221e72540bc44e90a40846e76466a68b3a83ad052585892a044e9d586bf1415487514e8525e9fc9522116a09d46956aac92892a04aa49445a155ac9)
(k 7 12 0x232509e20fe47c1c44e6af76988b212691359ba644d5160f3354cc457e1fc54a5e9910e4b92141cf74f892a128726e999781150b090aa2ea2d7e730891a4798a890a12691850a8f24ef112f8a8979ee6117e4542aad92ad))))
(br 136
(k 7 11 0x7d2ac4bd92698459d4995f90f324839eed32ac21475478752653a55afe4aad107969250a553986928c34950279878399532f43c8ca8225b3309a56d04ea4f448cb496a9d41528811192ca964b3f5589d282929028528215a54d1666755f85591f5d0fa27f453aaa592cd)
(k 7 11 0x26a34e42c9242a090f4de6a2ac8f64afc0f3218797e2ac4861e97272bf9694924b213c4969414eaad4a12d15b4155cbc96a8690c3ca0939968911254bc8e9d40afe6a12f43ce72d21e4d65e22d7ead64b149294d485e227f4121e43e43255581573f2832f56d152564b343dd8a15a505eec54c86299a314cd34a16ab1278aa4a66bc54a49c48507479219fc943dd5ac513f41e4a27f2556b3592f3))))
(br 84
(br 130
(br 95
(br 102
(k 7 10 0x929872f25f330c253916234c937cfc4e64e9ba661949d246b99f89bd543acfcde6b0430ca0ca439f9be661173f89a3caaa721c99227431a2d131165aa3e5613a5c939444ca8b554555171328c8d9722455641d2f5351145cce7e59)
(br 78
(k 7 11 0x13d8dcfd2b998ab256730899791e8b89890a570706b5393327699214ad874524e698ca227411123288d4f4b29188f89a2c22c8d266aad39f89998d1334c1951644d4e929cc458fec395c7445a9a4cd2b888c311f3f4d44951e95a7f412e87f22ceab9)
(k 7 12 0x9f2272f47942550ff46cb250a264782aa2669a3e7f1d2aa328ff2c8999551e0b27fa2c99b4d7228a4ccd330ed767266a123c46d4e6182ac6d3729ab9999335590869d1469ae5130e669a3e56474328438d390db4aa14e29d4232a163b1b055a85222474d8ecdc0be43c6c862ac8b89911264a15186b10e8f69d141ec8b8982c8d68b9988f123a6a9c8b69ae67e8d)))
(br 101
(br 149
(k 7 12 0x14a47a34cd26a9e8590819e9f4a1318f3479415253d52a7497823e272f33d16579074bd3a23d0769d14398c61ccd34786791f1d294535929d3348d2c8479ccd311e9324a19f1d5a98d0a294a10e669a3cdf1b11e186591767d1e68f4694507752d0c459f43ccb658e1e8f5a8a730c5163ab507361a7542ff)
(k 7 12 0x46cde7d032c6cdf1d112186699669e4be0e165164648da67074f8a3ce4919872f14d78a373324e8794597d0cee8d10f3fe769985cd0d51133555164e3fc6597a742c8ff7988b4b88b25f1b37b342e4a6a3d4a1e27722449d13a29944f9861fe979ad16b94682ca940eb0f458469ad86b912fa297244499529953b35))
(br 83
(br 70
(k 7 11 0x3c47f9e27728a890aa48994459a6b90f7a6899b363613a45bcc8ec6e6e4dd338387b5548f2ee872128246c91cde721dd1926651c1e9a59c91d0e2223aa7c8d1350d9e29b2350c9b9e3135d91d242474891f6e31b0caf124241e9a48cd6b922683d15a73f0939f9ee223716993f7f85b8d891a0f3f27b1b9b93d4e833da7392668a2751b27e5d91e5909334e7e3ccd347ae4619a6799f69b2b)
(k 6 8 0x38955450719f87110247cacbb1d2561a628e7e6f3cd027d09f27f4323a8f0fa8111e3ea8a9969a7423cdecd))
(k 7 10 0x3091634cfb431430a747ae88b30e8a284206668f18743a6c1c1168d27627351a642c8d9b84deba8d2745584de735537b36260b279a2c5191e6f08f1f6821f48f46b4e0f3f0fa22c33cee44cd647b4c83b0d1a504c34e87d22c1dc6b45a359b2b))))
(br 102
(br 100
(k 7 11 0x8b3cc4b9171316b0722a9296a1a5e68f01c63a65aa83895b0b2671123a8989fa2c8f8d845cfe2265a2837a2e2a0e3311ac8f92afc21e4a10332c750b459150f323a79a2e7e650ab8e9e6b547892a7481a1626f2579a2cfad7)
(br 136
(k 7 9 0x24ab914a3a9e6cb22a5c94e8d11e538f365ad422cb547afca2a468795614e479ae8b5a846cc445b5ca0a4a5aa3d7f0314a32cd7a2925071928528eb1945b5d560810de75a0d14479ae40c957e29c1fe8bb18e2cb11ebf2c61f50e38b5d6b3f)
(k 7 9 0x27eff17e6bc2c8abcc7990b3cdaea506555879cfd6a48c79a5c9788f7988f1c5feb5658b55381379f9ade6b556847ad43291a3a90c3a8ca538756188d5a9649f8652e834d54b538a9a48c6b90303929bd7f1d)))
(br 142
(br 86
(br 95
(k 6 7 0x13f0735aa841756a8f11a4fcd62356a0e66b0d68d0c627e6b43b2516851929b8637f864a753711a53932ff3588b2642ead51f35)
(br 100
(k 6 8 0x25e8f13397b2c8991e23d331525f250d61f51eb50f744c89cdcd62267b9951f350d643a267b9133dda644ccb23d1633d2f44cf709fa3c6b24a1d6a85)
(k 7 11 0x1ff232844cbc47fa2623447a665eb512e5a8f77986b0d65364323284b57f890bfde2cb14e0d6990d689a9e4632c8f4b9255088da346591f2f13f9ba37133dd6acf1fe679070653c5328f29d350ff658a18394e234a13c4349452ecdd1ef39093f26e8db3e262328f3fdeed3)))
(br 90
(br 95
(k 6 12 0x3fce2206978e66ba2cca4c48da2355116d7449252154275085508874790b6ba048590e2ca344088b34dae34c3d4786b15d45b5c6ba3cca99)
(k 7 12 0x1a6873fc7bbcccf19e1e291cfc789237f99e11e9911ecf649765e1e73f1924ccbc4fe8a4fe36cf8983ecfca08f38c9a68f46c95a7e69bfdeecb22697a7a44d2f4593d69913819372ad752a6789e65595f2acbe4788f2ad9f130ca558f12ac43a243c49e77196472f0876786b1dc7d64cf67ed7))
(k 5 7 0x678cf3592e4fc7fcbd133de3222c67a6723112f114144aadaea5)))
(br 138
(k 7 11 0xc91ae4457e8d2227d0fa1ad1a23c7d27ab51e635a35961f51111af36ba9414e5791669cd5fe34d13798063459a6bf9abfc23da6a0bcd3211b0f10eb534c47afe22099988d70725e3c445bfe42cb116bf0cf79c4c87a5e5f842a2dfe41d1379a3d92ad)
(k 6 10 0x11107bb2c9fb5e2235d927d0d311ebf859e6132b51eed328a5c90318d3f9889947afe2233c87067cfd972310724e83a6e8f79c84839962169933d1f2f27e5091e48c1ca153598afd92ad)))))
(br 129
(br 142
(br 120
(k 6 8 0x90a3d130ab67a9c5699a2d4ad9788b67b2c558995a89d4964e244ad2d65ebf0f34953a116cf5284d8a52645fa2d9e79cfd6ad7)
(br 85
(k 5 5 0x11926c67a9c56a8e97c4c66840c964e1229915599c4e5ebf)
(br 78
(k 7 9 0x88b364e49c66cec62a060f1912f659af232264d8afcbd962b457d02c5838994ecb9a473f0fa5a8de45d7c9f6bb244586493e40c944d45947c464e31426b6f9898b23099648648ea5961d565e29cb793b88a2c5a91962a060ebf)
(br 162
(k 7 11 0x107113af95f16e7ed70eecf2769399e16a164decd478cb35c4fdaeb5315031915a4bd3604dad4adafcbccf6595f13e4d946b5335aec9016516752349911a22cea73133448d72b94e85a056a23d5a1328b0a126ca78ca058abf)
(k 7 12 0x49d072260b26f66c644f88b5684cb0d8a26c2b49b49d2f3a91a4ccd44bcea595aafc6ba466684d83fc1d32c94658a32c4bd3f6594f0711e4f95f325239fb5d6a0f245a7eb514e25e9fd35254d9234cb157e81)))))
(br 102
(k 7 10 0x10b0d78abcc31492b5e163c5e6a50ee24b0b16a45cc47d4d92524b0b5f892c2c4e93f4dbcdaec91454e9455c93f49c9fc6492c3c4788d5c85fd15254ea7c324b56ba0e8bae88d29430c4ecce3345193252c90f2ac8796acb125879454f452c956ad70c325e8b2d51e28c9b6bafd0311)
(br 98
(k 7 10 0x32c51b5c84a4a8a94d29a77958a6a75972f26a2764a20456a2c95a769abf1379a89ac3e42484788a6c961e4966f2f4d8a69254ec3dae484c929a811564dd1613655a3448a7503355fc2c8392548e7ef3)
(k 7 10 0xbf3246496432c51b5c9890b4cafd3b3519e22267cbd9619ea32233d6b89d5fa04216c90c69f91f115f843d37a191f2f27eada6e26f0b47afe6a32642ad107192d77988d1f43ea2e2235cf30fa43daf11528c93cc32c8f9789a91e8b5fc455b15))))
(br 79
(br 154
(br 86
(k 6 8 0xf30d648cf2ff25e7b8cb4e9273dd0f47b243fd962229d53834a1e4ae32f747b4c3dd2f888731a691cc53a445722227322285ccc49e16d3478630ea48d32794c44b6664ed4f0e75b69a3dfebf)
(br 90
(k 6 9 0xf30d379bdc4693a38c14618813c4618e69d3591e0994e9ac46a3c9a3fd1d11948ece30d1f052cafc5192397869c2d238291148c69c2d7ed7)
(br 82
(k 6 8 0x8f037b0d1e4dc148e9fe3c5e61ff431fe3c5868d05961a760aa725e23b237f8ff23e1e49c8f21e4bae430e4e9d1235387961bfe0acb246788f30f153c8e0ad7)
(k 7 12 0x23c99bfcd726626c4bcd6bf35d1635d4e17e9395b305ff333c586b90359e2b93fc478c35cc3c1ac8f61c9d961dc37a24710e62e473555161d4730e35561964938e631a7e2e6aa6b0c63fce66987361a3d7e0ab2334c7fa1e733c43dc9d4e0e70b0a73981ad4f3f78c8c538d392c9dae9d))))
(br 144
(br 130
(br 62
(k 6 10 0x4cdfe1cd86a5334619a69d0619a70f478a5214cd8d8f329f2334dfe1924b9a7274eb2c48d4a29cd34eb5c176c21cccd25e9a1466f25d02b9)
(k 7 10 0x23d864cc4bb0d256585cd0c42a854e495ae5d0ff9993330c2ecb2a75281cd7f33176a717657b0d425542c8bf35a2ca712fa2907a1907a693350c47a8707acb0d728d0d729d4a2366f2fc3f92337a9cd74485d204539168d5cb346b8c34cd9627e99b4d7e0e22fd0b3319a49d0b2353a4a9d))
(k 7 10 0x324d33cc69a1e91848d32ff6490f48c41cd778a46f352c542b5fe3c5e627499a4685246d7246ad64b3435ca70a742afc6bb259a25c799966bc8c6bbc54a25c65c8c26596f112f1a49991afc2872779b4c22c41ebe91a662a0d297ccd0a256a1a468584b255b1d))
(br 130
(br 92
(k 6 11 0x7d1e681145306ba2d83f92e592043f9167ba7e6095f5da6a344948b408a7468452462474d79a343cd96973eb343e84fd1a451f48fae8999869292d91dfcb29d)
(br 95
(k 6 9 0x3347fa3646902b50c63987361a743053f4689711661b34734e9ac214e64087346a847f8c633438ad44cce69d61861ad439a75a68f)
(k 7 9 0xe25d145699f41f4e679986a5126798ff6188123da68d0f24485a9cc46d1ac32cb34669e61642cb04e61e43cb343c9cd862de879cc1ccfa28a732cc9da69d236668c323c918a779986ff08b2665b79a054a0791c58634d4e590b6879a68f10a3c831c9da605f93d85454b9f53acb)))
(k 7 11 0xbf3ccc915a5fc442b62279c947992343c5fad4ad88c542b45395b4d529e630ca7172274b965a5c539728d22a4950a3aafc22902b588891a228aa2d2530c2149d2284296a637fa46ad64b343cd6a102d37b9232d59a05946b35960b56681a51ed37bbcc7b87ba5eb5a4b255a21464986cd0a124e7161ad45a9256492f49d869d5f818d0abf10a2fcea79b3429b235092e48de6a5056afcea2fd3279ad5ff1d))))
(br 130
(br 98
(k 7 11 0x5b4b69544dc74308793e91b1492ecde3a1bd4d2059aa50fab90de5f8bf3b9722e52e1ae978de712059a0f671205e29d25e14b0f6585cc3d4e1e260c3ca794f8d824d3de32f2d691cdd362369bc745593a408c24e66ecd5f8b9334788c29b0afd0d3751c61cbec23792c2e52e7883fd8c999872f669660e8d)
(br 102
(k 6 10 0x2948d13a2365923c9d97852a35fecb071097bfeaa590a2649953abf0f697a164bd0b52b5c42c26eab2f428f34cd1a28c8594397a6d02b9)
(k 7 11 0x6bc74474a2b0c0aeb94bcbd966b9f41f48d8857f96596554655f8a7136538ca26ca72feaa471f4409ac15c6b4b9e233cbf42965728d10f2359628dae2342a9aea35f97225ebf1925f9dc1957e8d0de5fae4e605946afc46ae52e0711651acb18626e97d563abf2e48e94f2aa6597b5de29d)))
(br 142
(k 7 12 0x13602ad4e5f9a46bb250b554eb34214b23fd964b8cf35d5678a94788ff1e2424f28f6997e3c54a0617fc8c7fbc49f9fed30d63cafd1a25cf127e41dfe26e7347b4cbf4c91525f3525e55aba8526a50c6142c2592ad25e48d374b9560a396c1c2053a45532c35f89929a8db5c9588f2fe36f70bf2b50e55857e132b4ccbd92c5)
(k 7 12 0xad25ac507fa355a4b4f10ab46afc4c881265365fc3c8ca5ad762cd46599a20f151aecd798cb15acd7f86bb3435c4bc1e9a91883a5e5a41de24d4a6a6cd787b1616a504797f0b026e5ea9d6686799311e64ce5e8f7fc555a0658594d7fa7485b5c23dfead6688d2745f8559e27997ab41f52e78cb456c544d88d5f84ca6cbf878878e69d6bc2d8ac9)))))))))
(br 107
(br 124
(br 146
(br 86
(br 120
(k 7 9 0x3c95679c9c5294f230bf93a471126e4f67e0869ba2d7f031e64c87994e4ccfe462473f0e72f559472ac558fe51d16995fc4c9b89bd6c3c957539894a54c939793f27eab8988f21c99474a522621cee910bb0ba529fca64c9e69717)
(k 7 10 0x48c21d9e33cfe4e86d1e51e39cdc22e89a1361a583cc843c9212885d50d2d234e90950445d0e3ccc440c398ff1743a8481a2f219bb2439885c0d1640c4c99f13081a65175347839c4c9b99e59917034eafc4250a458cf2472f085a0a473f8988b93329cbb91cfc2ece613a5391cbd0e26652de68f04317e5e730bb9f89997c8cf221691a265e9669122d7eab))
(br 98
(br 95
(k 5 7 0x268ba4087f36a843063a28cfa5ea640e70991a161cc78a2e264dca317a40a6c9ba2e069d)
(br 120
(k 5 8 0x25e9f93645e9e6d28a36cf4438fe4bd1345a9481a261ec8b53cb2a46a79de2e9d)
(br 85
(k 6 9 0x48ca705284a0a4682923414a69d0c238af482a4224e9da089d26e919b5433d27e1cc57c8e5e9b10917b0b14b79c5c4e97b233c8810c24c9028b2760b4f)
(k 7 12 0xa5a64732049ba3c3996193a069d01e681a6e6e811828f5294f4ac9593645cdc45a3d3249c48e567312bb7c0d3a6f1234de5e20a6da791d27a8ec8c9587f2be7a4dcdd0215e5d22e938819e761a58de6d15e4f4c64ac819e73d26cdb37479032066f1274f4f61fe564096f3bd2c2066f4dcdc3b85326d2b1de9681c8d3aa104250a8f15e815089894445e8241503b0a044151340a853ac9))))
(br 94
(k 6 9 0x48cdcb08de9d26ec91614c94b49c854eb4cb0a9e21d054daac40d0b4751610b40d16654c885aad22415034eafc2457e18254b24bf0a585b4cca1e44d93ec914f4bd324fb4c4dafce67d)
(br 82
(k 6 10 0x1bc8b98244d0b3cd05479273053ad310e21e5e378873f843cf537415021032d8df050af65cdc85b4d1e1fc7726c2427f8b86d89b4de21ec871e45792344cde3baed56a1)
(br 78
(k 7 12 0x28450b2432bc41f6960e214c59175434b3b8b0a9ef11674b328a195b4c1434b64811e5d50d85a619477788a949c508b31ccfb4b142f15fc4c2843884795e5d21d427725ea791e65698a91a7275fc2c40cde5f9599085fc26c227e93da44d8d355d7f1d78909474a7ade3b97e7323af10bf9b96f29d239fc0c489e25be3b2750849d3fb7a522ff02a120693d049bc842fce25087340d2740d84fb05)
(k 6 11 0x7d1e2116bf22e4c91310f0b47b4cfaa91a622f2d2c2d339829f0ba0aacf10732ce2e85cdc1e247cbe260431fe96732ac3ba9ef18b83b9ccab10e8f85b4d0aa1))))))
(br 152
(br 98
(br 142
(k 6 10 0x29c990bf4c98c999395f9928b17f031125694210b3764c5c2be8d898ad50e5e4bd2311a508bf3294d274714dcf36b4c9038b8852347922644d1a3ca2d4f0f)
(br 154
(k 6 8 0x4bd562b4995f9931313222681afd170b26e9789fc4c46cbd562349d2b57e0e2ad215930915614e44d16ab5688b1dd3a19a89a9c772268b4689d13a66aac45a35330f)
(k 7 10 0x11af10ee85a26ab08b1169989afc5fa1219723196c98b8ad0ba3c4daa11038b87991a9e1e3c478a3478a2431a841b5563c51a22e6d50ce46484798d4214ebd1426321e8b5586f29c97a1e8b78a148b9162fc9fa5eab286a61e68b78ab6273d)))
(br 86
(k 7 11 0x4b4398f34594f1d0f189bb43c516226f1538f121e28689c3d56235e2a719245de2226ab3c61e8b8e857d3f89aac858ab89cdcf176a141da8485145c4c44e829d10b2268d45cdd7e22644c8d9ba2c27626ed6488b22650e1ea7226ed0879454e0ee514cb355735)
(k 7 11 0x45c89a1445d13399e23c50a9d22e8589b9e227b4d4bda71712f69c2c699e29b94326e69cbe8b1342a848ea5a1171343c45c45561db0b45d13079558a96985f44d7f11a28c934c44c9e21f1d3caad0abd11a2657e6489978878c4d0f0bf4de161dabf324f1898f18bd14ca13a28932f111744dda1169d37b250acd)))
(br 137
(br 98
(br 158
(k 7 10 0x1564e855a14c623cab30d046497e2a6892155622ec99cc842bc9d64855ce6a213a55a1682812664e62e07b42cfc9d53933369332722ad0b170ab42c24c6a11794684798d421169d2857ec113a998a9c3c9ccfd4e4a53310a56cbd16f1)
(br 95
(k 5 7 0x14255946182734ec2451a64949e25595a3c5214e86126b0328290b342348e996baa0ce5328b)
(k 7 11 0x2149d22c3689ccdd168f23a2a31d79845a3e733f2524fcc12648b9cc3c40a1e2735127341829154e4a3275924dd452744e62e4cc754222e84a349d2f4177398b95599c755628305455e289115bca1e504c128329828a32759227479a5f1d50cac508c99a88d11545b24a19b92110f90a2c4e62e9992145c751555897a2de2ad)))
(br 86
(br 138
(k 6 9 0x45afc8487145aac679564cca73b4f2578c9284ab84857e4238b24488e2ab45cdc49cb0cbdda4dc10c859e8abb0cbd16f1)
(k 7 11 0x8b7899222d568529425e93bc62215678a9642ed12f2361e509925f879a2c5da948894285558b127aa116250a9450a422aca199d566e29c87956ed09913f45bce6e08b32bb65e57d2f99d55e31d09b8a9b0bb5920e62cd3aed1324ea6e8b5f9214441ce42ed0e63b94e2672f2c22c8e33f45b355735))
(br 80
(k 7 10 0xab06d53a67550d38b9372ae673d2562347db0869a048f2ae7b152563b9371f51daa87d1571727ea79e92912fa2a52771179f91757a1260cf51a1743ba14429833d4ec14b0929aa9490733ed862a25299528979dc9791e4ecac479e2558731a68f0c6f1658a29cc2ee1218da68f10ef197cf50aed)
(k 7 11 0xd32ac88a34f154bb440d02489e242a74878ed6988b474ed558ab26f515049b84eb4d036182a942428b1a6539ce6e4e84fcaf4bcc361123391219fa1e5065e8544556bd1024e89d8788b19ea32757e649e2cd))))
(br 98
(k 7 11 0x1174243fa9e4267ea719acb23a1471712f3ce7b0909328e2e4be13159ba84117378a93732e122848f274a38bb2448e2a5253784afc849925f99a29c28527178a8a10938bcdc94a2e28612cb0bd45cf242542a79ec3c50cf353a92284508cd4c9c487a2e84b2c79a9c3892724e51a47212470f53a76c20718adb440b35410e62849d5399709949032065198c4e62e97a4caba73232728e94b84bce6f05)
(br 86
(k 6 8 0x2a666c3c42a2ac92a681afc21e84afe6a9d10943eaa25b0f52867c3d099a876cbc58a3476916c911e45afc3f897c24e62129347a862b37)
(k 7 10 0x4154a810d352a4264a3c19e8baa5da3cd1766885242655e90f4148bb4d4b371176696182a740a79ea0469a3e2a2127323a84a3c23e2e4de124fd0953cf49b8a094f3d409033cd1ea52064282166f0916639a9e7a9d828a694597c5c4294b0f11a428ca47c55daa1))))))
(br 130
(br 140
(br 89
(br 78
(br 147
(k 6 10 0x48572216827d1213f8de0fe3795e8214240dbe3a0fb3b4f8b7c865f25037d7e821bc558de818e82e8db3b29ab0d7d3ea70b913ea7a691d92869a7c6f12637c4e5f17)
(k 7 12 0x48453885ae481cf4506075f3f881cf57f371414764a9583c8bb259d8669e66e4f46faf9254acb0a4b3b4fc5c1bc7fa5a0e0cd9dd25218d85c9bc37ac49ea4a9f8b87726a90ae6174f2122964223690a14cd33cbc22e92b34a111d42b4cfe2f96f4f4448e2cd21292c0d7e19a81ae4a72fc53b4d3f3f))
(k 7 13 0x12f27c1950ab11464890b3991b42a84245423eae409f2f4592f22c9111b76a244f9027d6981e696428de9796222e164f9f4ed5ca940df1b4494b19493cdc4fa1653c6c45c8b97aad2206f13e79399f4519364993f539956207d22a7c4f9bc4bd3f48aad72cd))
(br 129
(br 155
(k 7 10 0x5d16a7d1253f8929fe7a51a74528fa5396a8491762a3423d3a2942fe7a9d334b9a0a161727f0813f97ec546a2c4e9220c130a3c4dafe161bc539fcbf588538bf45d7423e9a9cc5c23ce64d88f49c251a6d)
(br 159
(k 7 10 0xa50a33894e9ead45f93927c2eca7b7ad4b68f0e214f2327ec292a7a4ac28d6a459c42054627cb6a70409ecb622d7e16cbf4fc96de9d08b46822a7d9a24a9f22d3a1164f9629d9eae413eb9459235382053abf48c4ea7e4a10223c8727543250f240860a74daa715d3e9258e9c56b29)
(k 7 9 0x4944f92936a9c378b9928812526d539295a9e494972c10cf5a8398cf3d9b43d8e69f5396f33c9f1bc2063a4fafe4a9d09fa584fad48994e65a95024ec236c34b478939227123aa296f27e76a70cfa5b2c27d2213e2063b4b0df3bb7c953a4ec679024953f4b1394fd7d7317)))
(br 79
(br 92
(k 7 12 0xfea1a48919a9d4508f23cd162043ec8546a500ae358e31595a2de622caf16c358bf1722b354984515c306973545ce68d14695a420b6f324717247219382ed24494f24545d350f32139a745fa4629b4b58d232346f8b89d126459d439a366a1be42cd)
(k 7 13 0x3356314e85d0cf307d5a90b52b4c499e62d5a61c427b2334d4ea52163ce568ba345183ce56b5459f50252d230fa53cad3522e9aa34cd39d143e8c13b43ead4e22d66b29282658a1928d35382e9c53d29a7d5a8a33cc519e66594f354682427d5896a52b4dda17ea348d9b1b085519a634d9653858a14a70734083b94693cad2290c94fa28c45d46d31a651a1429cbf9aa428b9cc908d38bc9ce29d))
(br 139
(br 64
(k 7 12 0x29c368bb28e3aa117633d4628d1334d4e7d0a73e95d5c8938eb143e82ad379ec4cd3978699f45c9378994669cf56252cd38589bce54b28cd38ea945783cb154e558a8d845795745156294d629d1737898e60fab12845db141e90ab9498b1d14a71c4978fe57cdd468d11224ca334ce228cd34bc3e98b61227259390a13497a4e1ec3fb4ca732e8b6b1e49794b67c4ce69d)
(k 6 8 0xb9274ab1739b956a314a4690a274ab2e59b6315d5465e2ac57cde7257e8a4dc5451153aae7f13053a95565c93ad3))
(k 5 9 0x2146797ecd518cf79c6c9fa870719a52838b353a1a69d5ccbc3353a1e669c954a294cd275730b)))))
(br 146
(br 94
(br 92
(k 7 10 0x43cab20625f5d3087741c4142a94578fa4292f282a72bcf2930576267b3783d0fa114ee616985f2529f8be4110f273170f73f2294c117494fce2bf55a4439a521645d09385881994f671b08790ca7f22c14c453c8732e92b37a46821e47190a7449d4966a061236120e9592b81d0483c8696446463cc48c8cde1f439a457e9f)
(br 56
(k 7 11 0x12341c4893f2b26a4be570f069984af3f12b879cc4746513e4d95e7f0314e2172715c6529e959cd3248d1d2070b4dcdc53839c2d3248ca8c745a97f0b4d869a4485246699235f9cd3f1b0b522d022169791d9fa6cbf4285786f2be5e9fa6c52421cfe5e4fcae0c34922e16bf48aac9393e1cc7b1bcbf48890ac32f2430b6685fd463a9d)
(br 98
(k 7 11 0x3ca641f46f1b5363b89b8da44379035f85d1f4959e43e9bd327314e1f4af15e9b6492b40c9e8a7959373737850d0345a6d7e810b0a9ea70c29b40aac3c8774889e97f670de5fcac40922773993f227171021bd23414864e26e069d)
(k 7 11 0x24c9b3b91659c3c1ec489272f2c74187cacb1a862448159a473f0c24089b27d220f6812c22fd22579fc0c1cc4993661a084c9cc3095e4240c4d9cd2215f2f1e68195d1d2070b40cdc2645293e27ef34d986821a639a64399e6699864226466a6d0242c89837a6de62fd66256af0c69f6995c15c5f9fe5619e9b0ae3fa7d0ba49cd231b))))
(br 79
(br 92
(k 6 11 0x1bc5254275116a50586467340e92909175252116c1ed4f2378849e56f3256b348cde9d0911f4de1e23c4bb493c822d2d232466f40b341f41ae468166838a8ca1a467340d3abf)
(k 7 12 0x2a90384949207293c63ab52463792122e909dc94a432b6992b244d35fa7448c90a066f2fc81a522fe369166847b4d4a54418693410e281ca43797e69a3c459462072939a056a34cbf1bd290734c893c0d9234ce23246f2fd036106f48c28b4e2e4f4bf81d4434cbf1bc6997e81946922fd03410de5f9a7214e9f42e9da053ad4e72b10303948f32cc9197e738d9e2a1))
(br 89
(br 92
(k 6 10 0x13f48b3478a429d09176843c8a9112651a059a0ba34cae7f135237494869e6f1e30f4ed0452e0e287498784ecd52113a76d269f0b042a2d4a1569124d9a2930f34c1c521459bd3b2f)
(k 7 10 0x1925fb34990573c902a51a65f837a64859464229ca0a16bf4085265e40cb59ccae85afd229d10b6692b05d69cfd0f2fc2f8cd49cde214cd5bd275fcbc24f035fc2d3a710e6789214294a41d492123987d1bd2193cbc959414ad7f1d1035fc2d3aa1))
(br 129
(br 95
(k 5 8 0x5ca6ea326c24499102b96685ca2c814ed044d838a053a4a4f14c86d205431d13a9b836cdd370b)
(br 135
(k 7 11 0x9b2645087d4dc2c205431d2d61f5161c53242d3608f369027b42d42b50f65ae3a26e169b9e222d72a514a42d2b13f42ec2774c92908194c2d36cd122545213e84d9f465936284b9499dc8ba087119c4ad43b796c0fb7795a2c509613ea044f467a45423e9b4f626d3d8e8652c2771613ba6e169d)
(k 7 11 0xb91413ba7a9da5c5c4ea821729d85cdc85836a74409e414a7720697172d8a5dbd273784c93b651370b9ba3c13a7711d4ecf6961be4ecf1324d96a4e84e9f4772469b6289d5c8b69f4cd1023ba768233c4e8b52748e8113a284b5789b4102b55094a1dc6d0fa814e96c1f4cd409e25c87f4ec8cf61dc50c25510ef4116a50849dac509b44e9265193681a5ca44f49b50bc63b3f)))
(k 7 10 0xcd0f13da746985f9cc5fb353a7d2c643c78cbc5597f0ba18ab27546c50d352897a16ab668d31cc11c8250d2f1ec72f11e2a54eae40f14ec3d261f4669e2c513a66ae6c61639faae26274f10f14eae5a63c4cd0fa1f5429d1723ea8c3c53a216712e59a2e47d51d8c668c51f53b2327a2947d020a864e9db08cd5c8506970778c4d0317)))))
(br 98
(br 94
(k 7 13 0x4a48bce415e5294f399b8911c65214f395cdc4a1a524be6e8d973212369c8bf29cb9a191b79d045f8bf0d65f9fcaf1e691a6e6e274993886f116a511549abd722346f53d84274be2649d38827a1e79a2c57a4d73070ab9c94e45c8bce499488539233917e9908b2bd1a45d122657e71a8840a9c44916a52745590248ce422c7346895cdcde5fa668313)
(br 129
(k 7 10 0x10f48494c741bcbf909298e89cac28d87a2c798f33f8de9f89ca361ea72724fd4e5088eca5824fc205171511b0fb0ad41fd3f3d89fae479cdd1a14738ca63b0912b2fd3d1ee523063a2fe861ec8d4767313)
(k 7 9 0x1965c98c29e1e5f9cc9317ea313a2fd466589d1e46f5cc1c1827f9b926141b091597850ae6729340846bc440ae4a3838613341726f9b9573914997a72f11513c65e4bc5c91aaf5245466f3d9ca062717)))
(br 92
(br 131
(br 139
(k 7 10 0x1163d9273f13e27e42102939785197c9f1626697a469fc675f121518e612639a35020f2935e814cf214c73509fd674b12f8984850b4e92d4ad3d4f9fd666f095a05261027f25e4692f85a2d4a2167f25697a7a6f22d3a0fe42c6f45a949d05f57a4d7ad3)
(br 94
(k 7 9 0x4facc48b4c9314a498792fd3e13ad30fe4f93ab337d044f93a2cd2212b2ed047144526ed10a4a51bb096115f112c2ed14a4fa7242d06560c361123392144f9c692085b4e9f610612154a1f4714fdb6428b)
(k 7 11 0x6691b1150450a3627a791bcbf88bb42db413e856e5ea0a16d30fa28e97afd46cd29ea0a7517210fe429494853a445292362846f94d241bd624f92634e172110a0de854ed04fa2743786fa0a16a54584e9bc969433f08b274de50d25dab3)))
(br 149
(br 94
(k 7 12 0x97d25211434be7aba90b4106f488ed45ce3610d33f89d3d86f1a62146137cbc818209bd0a1be734145a9419f612c2aa8891ce7b113d8cf43ca19e65d0e711a08b31cc9d378811c51146a9c48a223891644471398ed45d09237412437507730a421e691d3d1738d84afa464f5238bc44f22cc45bccde1227322d7e9f06f4893a0def34584be968a9e526089849413ea4da6af)
(br 79
(k 7 13 0x4a54128294a235f11558d24a11226f2fc4887f50a2275166459424b47d3b4f2a51271668208b8540ec22467340e9290893acc733787340d7e9d2825069a2c48148ec21f4afdb6225848b3b57ecd0e60e635d7c84c8c5b49909213230a74264622d3f79c44ae24d5e8d)
(k 7 12 0xa527446c2434e2e3e8a7126af4699a810a7668b2afc6f4e869cbc379a681d054a33d0f2bd1a8b19a4e83b54269cfc53c4e99a52d7c667f1021753a5294229a669e5270f0afd34afbcd3a6fa089118322f3b3fa744e8cd3ca4d6206f1f4ed45a94878de9d06787a4e5eb3)))
(br 94
(k 7 12 0xa714f492729e90945e929106f2e8919c91b4e6e65f859a44526362949d24e5e859ed044bd5657c91cfd4e5755e5f842cbc53d7caf9ec442252215d494597e24c8b9f8d322e790d3a09fc9f8aea72ab34c6f97a2d4a1c53a22e6f4fc498f646b3d4e08b1ec6f448e21c4ee91274459399f9398ba4d5f61)
(k 7 10 0x44446ce42b685a948db089d9ecbc9e89bcf51a66a049e89ad048b4e8949e4bf6691727a8122d1b0321e19a76cd4878ab0fad31be5f49448cd4b4ed25aa48b19a9bca08ed58cfca0c3c458fa7689d37cbec214b41222b12226f13958cfc26b413b6c30f11676821516a52929d37cbe7ab3))))
(br 80
(br 89
(k 6 10 0x32c76a06aec4c46c73769091bc93a4d3b2b0a310995a15da0733ea3697afc3f8e63b8df071093b5463bcad3b49081a088ed04de28679a5f2b848cb8b91d5391b5286d2563c46d8da15db3d)
(k 7 12 0x6d2267d2271d226a50e69d13a134a751a464bd071274ea7e4be128526e4de7e57ce6273d078a4e2e1fc63196f324c1fc93b6a92539ce569f1494dccba08949ed4e040a9cce60ca487d041b66f094695d26f4d27f1d11e4e54d425033d5a8369ed1d23ab527a524ef4108ed553d36c253a28a94a349d129469298e9b4949294ea3b491e245e3a24e8ea148bce5022753736cf62703))
(br 94
(k 7 10 0x51488a82a4c6c4e97c8d879a374158437b053aa72724bc53a06c21e71ba090923a57d0583372222f9274ea370711613932cdd2615e20517371da216831b5295f4fd1b2824091d60cdd4e58481a8284b053a45d3f1091065e9ca0442a449f91797c455713)
(k 7 10 0x47a36609920d38dd05094ecac4dd4a6493a1a69d4f853ad42ae264750e4e66ea5113938e644c7360a75031712f42885093c4e82789748987344ca740b053a23655d04658d39ca048d9571152acc9b9373c44598244d46815a9375288511340d84f13053b03)))))))
(br 118
(br 131
(br 94
(k 6 8 0x24c892b49d13a4891645526b92264ead42a69b2ce4a9493ac90fa4953a0fa38925456824e94154a2d72bf)
(br 84
(k 7 11 0x1113c44457e78ab446ca48b589d063a8aa8423678a14b59f845ad45b50a5b56b3f388a08f123d6b3f898a5116b50b538ca4a0a74f1a4c645688d9c41cc8f38d443ed0456bc5922367323c9d508f1274458a14ecac2cd3a7896194cfd7f2511522651a1f2550851c651522651c95e228c1d64a8aa2d7eb9)
(br 89
(k 7 11 0xca7f1cc9d04fe9687c95222c4feb91251a4b13f93e0cd3ba44172a527a2c328b95289d16ca1929fc13e6d92a167e27436912a524a85a4bc41b52210acb496362b5e2c92aa47519b68ad958a12644a6569d8989d2864a2852915a4950af10a13a90a0fea192a7692bf)
(k 7 9 0x4e9725ac644651219a899bd72f115f5c96a2751b2bf296495327456942929cc50ca44b5164a4753987551ae57e1cc5c892ae543192d48c8ad5aa2a1bd4b92b2456a4a146a525a99a5f15297255cbc62e9f))))
(br 133
(br 140
(k 7 10 0x89a448e922ad1167111622d225588b5fae42e65e9f23654c774e95611e7d295a613abf34c56943928a938c3d16236754bd3f211a64864a44ca59b8a7a1e97b4c9292544d0a3aafd3a24266c3c42833a153abf558589fcab5cacc28566244d3548a106d3fa94336a28b3286f43c54cdd1e2925f167371c497c4c23d13648399532169c953a10a9292552c8457c4c87b3556162a511b350a950c957317)
(br 146
(br 95
(k 6 7 0x2b466a7469a7c4e9412832145850a3da6a91365588b2153a09f99a268b5caf49a856a2d561444299a549c43fa853ab3)
(k 7 10 0x24d7256af44dd0f8ba42a10a154887b35662bc1dcf266c3d7a0ad286a6116ad2868659c3e42ab15a45d3e3356619b610918b9f4a1226ad54842d849b149a08cd44ec27d25e89ab57a13a7921e8f156a587987ab4a190b24548992a49d598b0c5ca7ac34914a1cc8f5494b49ca94ec84fa21c4393e54c5c23ca5b088fa7c85422929acbc5ea2f130e65593a53d1e1fe9656d5387c855ad3))
(k 7 11 0x1374bd7eb31375788b4dd275f88acde5ead08babd5611145af57eb91132b59269a4222ec92fc5f96244a428bb4cb94f84c99a4288526e7f56b244bd424e89f0ca7f56b4c5593abf598276969bb243292f44ce64eb4c2231357aac4e956bf22697a3644c799b88989f3c9cc656997e55ab45fae57b31)))
(br 132
(br 94
(k 6 11 0xd3222a0aad0a215115a833e262665e730e6d32fc44d0a88aae628913744c4dce6796997e13139cdd136483c9231355ab41122b523135597eb9)
(br 89
(k 6 11 0x27464ab45f848b4cbf08b38b255b351923255a1cd425c9d4508b9284fa324d32fcab56c542b5924854209f3ec64ad2fc8c95ac92922c62e21e9b98c87c4e42a1398bf4e9132fd5685)
(k 7 11 0x1a6a9a5f315aa244bda615f34c9397cc592ad1564551ab915a4e9723a96a23cab2750b1909ac64854e8c9192186333517e8556c8415ac90e6d38b8216431b10a5a93a5cc5e32324bf11e9492f1475546636d31425fae6569f)))
(br 121
(k 6 8 0x4e53d5cc5c5e95a8cad492925909198bbc4495524662e90866a4a2bd3f89d057aab0ad9083c6a72513d2c6a7198b84495a53a7d2923e56d3)
(k 7 13 0x935c91256cbd19038c953a2254a0a5a9c9452abe8ec4d5b211535592f4851609145cdc45a93433182fca75a90a8b2749ad0ce625e7129cb949826abfb58631ce5f4305d458bf31842a2c9097e9d39d4c45d21ad9214f45ccbec6a9a4e4a09397c742165f2524b2189aa40a142cf63a9491519a651628ea149c9125ca963213294c4d2115a1a50a3fafc4e922cd09d2a69166c5e4ab3)))))
(br 132
(br 94
(br 92
(k 7 11 0xad85c948aa7a445313583f9ad0f89a34244ba12f8bc54f2153486167992853cf443ce6ad1dc26a8ad05e685a228989aac1de261e492c4d224ac7912525715579ad26d308ac448ac2cf64fc8d1170b5593a4cd0348c8188b92c2d3ebf)
(br 98
(k 6 9 0x98c4c1cc9d3cc3c4eafc489254c89b8d8929dc208c2ad0bf92a6ce60e64dcdd132a6818a29087748c953ac926e2b4be5385062e4fde68989848536850a290a764aab)
(br 86
(k 7 10 0x48e4a89b24a487992a26d3246bf161227314692f485131e5a64844d5254c8f3316497f3710a44cd32fcc99a84c922d32fc484e6c9928c934c48d0b48afe2b1b1159797e4d5152f88a9e54e176429233545626116611e488a464aab)
(k 7 12 0xf348c40d925aca44c9360f2996996a104484829f26d9226d7e731925aa04445562ed6a226d309d89a6ebf22229cbf2831342aac46c1065f3744d3260a22b59a8bf1cc88aae2a09d5a91355c5c216264dda6204c15abcc4b55f43d4e10b1355c467a89))))
(br 98
(k 6 9 0x2ac1e61e5fa642ac9944e16c91155a91d25a89a65561566109d37a1e854551a1f44e9ac79a3c4be627144c4eb2d931711a2d6524663a5f89b28c5f9cc1de7e484a33f90b5fa759303)
(br 90
(k 7 13 0x94c95110e68ea2a92bcc798a32fe4a2232f2fd5b3509e8b18c93ce65d92b11250cf460839a748f4f8a125e7326e3ccbe34ca33899653d2cbb40c663a204ad14229c8940cf411ad356cc62b172929aa6e9488d444b14789bc6488cf5023cd454a49ec1c9a93fa98b1a2c663a3cc3cd1e1431d3cc51c8d3a07b679e74b17f2340cfc798bf85cde4b03)
(br 86
(br 138
(k 6 9 0x11d1a65fc44c91e68ea224752f3cd92b304fac5a65591a26e6d64c5c589374697e4dd93030b16984fac57e22c9f468cb44c24d6645cdd9335)
(k 7 11 0x79a0f212433d0b358d243c94213eb18c869956b340c34e0e9bc86aa751a6648cf5fa33350b15087911b4fac5a65f91733d920cb90a7ac9838a108f4fac6328500f27369c85034d6162acbf166818b340d32a18e8598794fb4cbf166ab888ab26ef310b0b1214ca7c42ce62ba8b2428555acc9b935285214ec0d9325))
(k 0 0 0x0)))))
(br 120
(br 129
(br 142
(k 7 10 0x2b43cd321524e939458cf4fd92895a93f05fa2d0a4fd6ac956cc4528796693a33d0f45a2e3342259a89a954e14e9990c6594ecf19e9d113998cb6790f53a2d6b1913a899464d89d2867a14645b3d7e2854a274a50814e89b2aebf4c9c59a04fb26971704cb3646335e61263f88754d2d933f043a7466a269319a992a5930f03890a8b64afd5b25)
(k 7 11 0x8cbcc8b921798b91733d022cea22d2346cfeba214b59e845a668bae66b1988b344653a9e9465f8992959a28c9e94a51b14ad1322b54acd79822e5f9dd3ac516a9ab344fe820cd3f8cd49d041e6969f8b8cd91ab5921c448d4a10f2fea69938972cd01b59b3f918a0a86126451ee7ecd87811517532769f5fab62325))
(br 131
(k 7 10 0x2fc4397e58aa4b511692b340d34593325568b914a4cc959b2105894b150c94fe4acd598b91161a75327c4cd064aad1169989f92b3642f31198882cd62ad2e4c596845966519a6b9314699e609fa4b269658ab62a18a26462a949f2cd9a6f0cd314ad64d2c1471fe27411172f56b4e4b17)
(k 7 14 0x22e7ab914190a2ead4641c56a2ccb966827d9b171a624ed34fc855b250a98992952fa1ab6222b63a045ad59e09397a42ad88c944945d91617e9ed0cc691a273f5a85a89392b252156c75520a992ab4668ad12252b364b115991d3348ec645a98a4bd212cd3a4bc486828e89397b255a14a4e95ab366c962f0f)))
(br 136
(br 129
(br 90
(k 7 9 0x226810878ea3c43cbf47cc42fd1347ab46590f53a260bf44e669ecfe8a22c22ccb290a9388f21c5168f66c6417a711362fd0f459f65213e585167d08b5f9c502226669bc1c51d15ea685afc564792fc40b36a685c3d1f25)
(k 7 11 0x131113528a29948f08b2bf179aae59b191622e40f63ac9572ad13d27b255caf4f214eb914e14f155c8812e64a7966c3c1f64a56844e8b190549f6532566b244cd25398929328f24ab9458ad13639c94282a927d16b95e8ad0ad2a68a9ac641372338845aa49913242d364faf4fa56c945054627d4145ae59abf))
(br 121
(k 7 11 0xab08f5c8b992b4d191256484fe27212cd561fc9f2c48388f22c9f92c85a6ad192698ab156a71a6b91a648d57253c93d08b69ae42e5a64fd5725908b932422e7e2255eab89af427d7244c2cc47aa49faf4478df13a0ae49fa4696c955608f54916ad0de918ad55c9592cd055c4d7a3353d15313568a0a041f59a9f091b34fa23d5aa909f3eaf64a4aca293e96c5e32b5)
(k 7 12 0x46423e4ad324a0989c6a71d0e21d53f3ec955246444cf469c962eb50b52fca9c3e4a08b32aa429446916a93289f14a9296aa947c5e32cd2622fd0f16ad32064abd17e2651769892c3c4851654afc49552d347ab457d210ff176990f12545afc21490a2f1545b4d5a12679092a2a9f2a516bf0aea2d4a2fc499e62a4b496a2e4ad35e84f81d6425ecb516bf43d9ab9)))
(br 129
(k 7 12 0x17285a2f0f2522b682a12fc4c5378b8cd92b24678b1c5c5e98a1f59b2922eb987885cdd7e670ad172a51722e4fa56ac45a98a56b26922e4c514145d628e992ad9086296b2923c58a52b93685aa84b911a859922d4a78eb15024dc3e98b29049682a78797eb95e9e4232cf57d375a85cb3d0b87862ca5376491d0b9a18c5234bd1296697aa911aad9bc2d7e8b)
(k 7 12 0x6695ac92d43369eab24e8ba9ed319a53ccd5e81b4812f4f34b192cd8b85eb4c56b26432506f22d925a957134642f56a52cd3236ad1a64cd414a4810b090b4145ae57ebd19227cb317a8b5f88f2e4ad1415caf5a7218585ca84c92525ead417256c85522e57ad3798b30a0a3d2979ad41be36c9089549422854a5e91b568378fea50f2bd5cb4e2f07))))))))
(br 131
(br 89
(br 130
(br 92
(br 79
(k 7 13 0x910ed1f4fea1127294399e29d6183faf45ea92b8b354e18c8b9fc3f8e70f1aa2668bc4519b881591719d057a2e27318d0f12f45cfe33a4a434b3e9e431838a75861c5da14144549484f25709095cf216652733ea5c3e94a1fc908ba4865a976a8a49e489149589f4a48d5b6a4a816683192e8907f51d334b9e57a22e90d849fc9487d2492cac5ecf53a6f)
(br 135
(k 7 14 0x13f5741dcba37a743c8ee37af492a56ed1a629449af4f229493328771fcba3ccde331023a8de498930cc3dc96408ea49a2c4ecfe6fa083f8de332da7b92c14e96b1a4e4a14237d754976cbc27516538cd379dab127624a79498a10dea70853ca4e7e0de2ea5ca72be9390b5424ce21743e93a2ea4cf23a82ea9cf739844a9cdec3)
(br 121
(k 6 10 0x8b214499e42429d334f28f078cfd214e8afcac22c9d1e57b210a9274af3fa084ad214e95ca7618a0a4294cfe166f)
(br 72
(k 7 11 0xa119a5e9e46692b7697b2f1ee33469cfcae588976189734e72116929da205ef2f2c4c395a3c1959a5e9162f4fa7689d3b4318babda089d334bd0ea2e97a7d22c34ca7173b65e524968bd9cc5e1629253a2ecd3b5627f)
(br 58
(k 7 11 0x3b4cd459fc66c84858c392cfc335634928497a1658b4c0fa9322c9e2748b28425e48617254eb4cfe19b210fe9fdb41fd2f909655b67f250cd4b6e234e5e7688b274a13fd24df4708b30d1e45d253f84993c4953a3e9da7f50858a9458a75a627e1febf2d0c392a7461bb4df2b)
(k 6 10 0x3ca2c9311612e79204c13b6be6f1395062e16c730936a99b713041f4deedafa3c495021f49da0876a2e9d12ecd589fc4b9161e5263dc9734d1e19a69c948b1627d3b4fe0973c93a571214e9fcdf2f))))))
(br 98
(br 144
(k 7 10 0x97b2c4965e6a92761a7437a5ea526e4dd123c84bcde9d3889720437a94d52cc743e94a4dca78e93709d4cb2c4793b259781bc973ea75aa13b2761c3c3887d3344b9831d30ca525e60a666e750929969728d120fb6128d32c9)
(br 139
(k 6 9 0x789924ba3c3c478a5cb23351525cf148889245927f18225cc14783ea3a97335021831d4e8976a9e26f)
(br 149
(k 7 9 0x22cc31cd390719493d4cca740dc44be4a5392535427652c338865cbc97c94a740d845763ac114a4c85e95d4ecdcd54486f1274e964f34092507f25e4a590810fe5faf64a1cd4f614883693a9106f44c758341)
(k 7 10 0x43c4ebcc4c9514e9c413b1d3ccc993879d852566a04208aa2749929e3ac11253f91e23c9e14e7f2523291e4f939614959a4e497a64c364885cdd2513271216928e3615fa44275aa6194130c4e94b25799922168b282a70dab8b0d22f1))))
(br 80
(br 106
(k 7 11 0x4bd244ad1711b4fd250b3d12e13f4513e559e9749286f958c34961e9d13fb594154495a755d9284f5634b9bc9f27a7f8b854a1c5493a9325c35a1685618a921437a744fd0a4b10a9f53c7426e6594e92c861e485495749712b93a74ea15592524a714b25315a4aba7f25d3e7d)
(k 7 12 0x12524a9f09f39a9c29ce6910e64fb2c4289723694a2e9f9b4a0a7a8c92f10ac394d748a9464b90b49328c927ca2a3694cac1f4a55165a1f5457bd24e646ca578bb43b47da490b928bf28a90cbc76996b10a737b0e561f4619bde6126c3097619f61e1826f17e183419f8bf3065725183171194bd2ec30c337a9e3a30c3fafd229d))
(br 140
(br 62
(k 6 12 0x37a9c40c74f30f2475a6a51a6a58818e9e6a922e4a51b13ed51633797e79d86929b83553e6f34d4e4e49cc5c9ccfe26b104bec68eb4c9fafd3a4a4b117f3f26f1766a445492227b497b9a6c9)
(k 7 11 0x24414e8bb063ad51163c9a6a51923249f8f292cdca4c6d22cd14e7989fd063a0bad32fd229d09fb25220a99fc75aa1d48eac421c8f54b2427ec99ba369166853c7442da65fa453a710b1668c33b44ee96a4ac69d18658a7e8bb352220434d3a4a59a9114e618b5a9cc39f9393562eb18e84ec85e63b4548769873f48b359265))
(br 146
(br 56
(k 7 11 0x325113e92278aa442d1d0fa9f2457e149489298ecbc8e9230b6992b2443c69288bb4c161a744dd0b3f854cfd4942dda4dc87a5648a765ecd24225e8593e85948c117f0b27e3625ecd4eaf427c4f9fc34ce64b90f66cbd3a4bc5521e64b355227582d5)
(br 68
(k 7 13 0x192cd12f69a9461921978cd25de619b2f30e1e2fc3e94a669bc668fa974f94b43c2eb4cbf48860c745065690c3c9f8971be42f30fe8782ea3da65fa46de9d1022e6b1c5ea249d1717b3fa08bd6087995c5299b2f25e60b0e43370d32f68290881244a52f4fe768bd60c6c325021f6220379b6a31d2f41be3b5d60b54668a5334a613ecd294fe525daf1)
(k 7 14 0x13f2cca4d511e6a93a275332113a4c91b52c7543c9f2528da948da66925e8d58891b1868593e9d21e4fb56425107325c9d3797e354bf43c85bcc4ba7c4b952c9c38a92746a9d44ba7c5e93a5912e54b265e8117a698d32fccd52c99a1e336a32919a3fc6e9215c9f42c5e9fc524c92167ba059a5ecbc64bb6c291)))
(k 7 13 0x54491304f14446a93a5e9c4999db1313e8ea9c4dd1b48897a95022f5824dc40869a054a5ed848d91b48a144097ac1182d5a08a518653a745e8fad588cac13f1b13e979870f4753a10361237412457a24487a36409bc48a1e4ad0f46e82d35288127d1d325ab4913a52a2235502608813063a13a7f23d2225d3e3559317))))))
(br 118
(br 95
(br 146
(k 7 10 0xc112b258f1a9a744f8eaa1112305321453a9ccf15082abc55a264890ca369c42287f1cceaa14ed2418d3a0f7509cc1cd429d3a9513c4a11f5921434554c8f2821cd4288a742abc55aa909728c992b4ca21e4f9c53abd)
(br 164
(k 6 10 0x11d0a194838a845167643ab4998e9945693754ce26089d8c84e8e6a19480fe4b9947350c768a750b7cbe1e43e52304a1143458e85066e949e33d13a78d9632850b13e912508a99cc8f3c55b15)
(k 7 10 0x12d3c68b3d17a4a4f18acc45e91147529328f18ad540eb55454bd9889d3c55a216336d25a5565213f32a8450cf5318e84c9d4c9212a12122f662ad8a9415b6333717a164c91d4bd09d2c8c12f4ea649f6622ba6523a166628525227473989d542324758c854a3c871e232a2c8ca6243898a74f13197a7f23a9895f958f7a99cd5b13)))
(br 100
(br 146
(k 6 12 0xa89e2ad10ea11e24c84392ed5508d560d2423cd59f866d85418d87d0fa9109721ce2509227323c21ccd38b56a25b4d52b5e2a914666a5219b1b13651b04cabd)
(k 7 10 0x2b4991432919a9fc648d91b8c8c3949d446e7a988652631b262a4a3e3a10f39cf65224447c244769294bdd1b8ca14788f1968a32f6368c836c246546d424251b56c540da8c9f562525124bd374c41563a8ad2438a5d5a11598dc41fc859887f9b91d65d743f90a1fc42c7583495093f10ead085948858ea8552d5))
(br 120
(k 7 11 0x1170456697a7f19a4654a4650a3364b3f232335124650aa78cd47892b34bd3f8295432d4a466c967ef3122195164291e4646acc4a48876ac94fead05b13a429bc9799a36172cd8b8cd9fa7c2933b8c8d53346aa8652054cfdaa8744c1fc3fd1e7ea4b364b0f)
(br 80
(br 106
(k 7 11 0x859f93c454ea0c127a7e8525e3a6f060d24439633f8e94149515569fc4e85563b5d12f3a93f494b85563b5d0873ad24ff2d065d2c9d21453aa67e1533f568972153f1925223a94a5a8a9fc9723285b88a0c74aaa7b29ae91d2e5530f)
(k 7 15 0x850858e8ea2c4524eac13f80ff094b519ae83f9d485a4b2c555253ab065e3053e0f7929d4a52127ba161e731ee4b887bdd0a27e872145265e7ba5ca0a5e4dd292935f12243cfe3a465627f6590f12987c95826515589962949132c63a29275968cb8c842d243dcea42b0e1e4bc61c3e4a9d07f9284f9e687c95153e94a4b5194548992b525ee51c94eab9))
(k 7 10 0x354425aaad17a23d497b94119b114ec9458866a7450692f7929aab909d2f4d598889a48a4a744eaf64a22ea489f43c915ec9413e489f57b15355732d13a58925668ad6a8b91726119a6a8d5568cd4e8f31aa9f5c9c41c5aa42ac69319)))))
(br 136
(br 106
(br 100
(k 5 7 0x8913d3eac44963a66aa49ea4a23c3364a7f8b838a5e1225c4867a4864a7934cfaad)
(k 7 10 0x2b41fc8b56b2c24e5a0fe9f24e7ab90cd2765224d7b2517a38972424cb2128b9c55a1729f2b632464ad07d4e95acb1294e8875683c9f41e6a6895ec942c65a2433d4b437af4f2b987a5c3364a465254f89687190a2c96c5c336761fe2f2556bc49fa5e47854c94b93a9194963a24aa524a9d13d9495343a9e1e45c890879ccea45d4a8b12532e5e9710b89a3d5ad3))
(br 102
(k 7 12 0x8ac3cbf324648bfa29e2ad226538b12a4ae8978bab68a21e56bc54b1905ec565a29e1e28a8578ae45c9025ea3254c5ca06959025e8b9294812f6a67987921204a9102910e2bd119a9ab57e4fd470d2f327c38a44b929422d223cab5e20c2ad2a5614a456bc59325)
(k 7 12 0x9297278847a1f2525a54e1eb92331d69a94698995f99232e8284a2a10e3cb249f8f21327947b4c0c35d3a90a1d4994eafe4a22628285194752664abf2128ca7a8a93f2651792b4e8a14b2578ab44e89d989135690f10f246a6bf1a68786564ca41e61e245a6122715fa764a0fa9f0a093ea9c540a74bac849cbc9fb19410a7595b6a7253cc3c274a33a92224b5387b4c2448793e798abc572bd)))
(br 120
(br 106
(k 6 9 0x1e53ac52845486f1e53a5096450a7cc907f459930b06321c2e88b4b25ab13f866a5d922427119aa724266c953f17)
(k 7 10 0xcd27c5688aae53ebd058ab62a3364a123411a4c362b245680ff4556af456a94528bf5e89164b165a172bd0b18b97a2c516242bf4cab62b0b0b9a6a5a2c41fe4ac95689d07f4fe5a1e4a34a64aa512251b258a294618c58bcb430e7a52ca45684ea06522b593256688b172a4a4221e8b1727998c544f891294fe0ff1762cb57af3))
(br 138
(br 106
(br 100
(k 5 7 0xe2a9224c514111f2130ab42a83fcb4ad98881d7c9793d09b493fc5c21cde42b0e3aa1)
(k 7 12 0x2c4112a52e4ad2f607410b94f8b94954a56c849096215a5cc0d212c68224a5ca074124a2f573213c8b91170f08b85ab6322f433502b92b45255a5cac65a9712f1fe3a0fa7f5692925ead8c91d13e8e95a21cb127cad8b9fe5a2046194f212a4474ad909fc408ad1871d909e52d87a8424a7f508a18e8494fa5ca94a14ac24325252b95294e50d4e1e22e1f65e971628b10b90a3d5ad3))
(br 100
(k 6 11 0x712368903fc6d12bd132475a68483f90947c5c8e921424424e73197a666e1330b11e3fc5e36ad0794084786915509244ff1707f8b88b9fe4284c766e17a90a648e8da1c4535ea465245e36c5)
(k 7 10 0x26e43d4ea13344861e2657ec50b95e9422e5a71725a5084c823e934158ab415b498d848c9502bd5f91928eb92851d172bd17e2c4a52f4fe47ab5a70b0b9508629e4314f28f1426299b2911629aa53341bca727e82bd3cae61ef3)))
(br 106
(k 7 13 0x14a27c935cd352d242428e69d2b492af462890d352d5c97b292425ec7438921629722432f0f258c5d5a2e496a5ead25e1c5631d8c92b13a2f4fa2f58a56896ca5732187a5c8e892a530f4754a2f4b94b81847997a3c8b87517a690e66397a5d5ad306d1f5620714991e7f15d9794d4b55d8b92590a5d5ac9)
(k 6 9 0x5cb4cc90bd96992c519205c9e64b0f3257a1221b51ec962bcc21e73509a64957a0fea125cbd11e92b255a4844bd0f4c97a972fc4b8f2429214c8e248b258b1d)))))))
(br 94
(br 98
(br 120
(k 7 12 0x9713f2fcff3ce5a82a6c123338290528de66f0714886b26d5a14f3893691948912b456afe160e29182899c552d79a2c5d9fe24cbb8284c517154b5e6a72520e22f94e1e57293126f30e22b49d24cbe3cc3faed4e1e69d25c6126234a34d7130c92eec208e4a4bba7a34a7a44e21fe72a39681c4a65d87164a8c28e5a98bce2a17664d845dc845dd0448ce60b17)
(br 130
(br 144
(k 6 8 0x4c97ca714b4996d555467105cd2c9b49c3c518275329328cbe0829d92b242bd360f2992f8d5928519e54ebb)
(br 160
(k 7 11 0x146590b0a6d0249d3a11337a6daa1466f5ca4449572f30811966e29daabb0fe24a89ce65246c3ccc3373283f9374b964bb3cd0258428c933fc9c92a26974e84dabc2be266f6a8af0a32c9fd0f21e4da5c26e2679891519bd732b1aa24c5c93aa32c86ac4c5ca4c1bd72a3489394cc813557717)
(k 6 9 0x45d74648df4f24a4ce568bce4458915c84db542ca045194e7194dc495848a4e2e22e7f8d8f324a8ba45724e42169328d32c924a53aec4fd3992cae5361)))
(k 7 9 0x99947170795c88b24c9729dab0f09b28c8b4895a7fafc1c53226c37abd022fd178d851c5dfec90b99092b7f85f44cb98b94124ab912e5d83b9e526d5878a35f88ec6c96a3a3ce4a9d23a23a6322aa39bbfd9309)))
(br 92
(br 152
(k 7 11 0x1252164f95b15354126798a89340ccd8891324dab0f05193694953a0c2e2a25b4508b1e6071521f258884d9d43086328e5a455253ca7c4b90945ab5dabf153928ad6a8a990f44c94d588824cf251bcc3c97ead8ab4c14545c2c2b68b17969da244799da711228784779a143cd1653a2e76ab62af1)
(br 62
(br 130
(k 7 11 0x22cd324c34d2e1ef415184bcad26592c28890b9089315e8b24295a7ea3a0bcc116bf3187925d26222a0842ee36130afd469f2ca9e95f29f3fb89431261bd473f948a3b4c99a9e1fc7115e5baecf44ce7a96a536d88937444d51ee8545c958f334ecf250b69ba2e0fc79c9435354859fdb68212e2fa4c9cb4c25d269f28e42e7e42e86a3b0893226972fc54b4c27e6635485a0d0e9291)
(k 7 11 0xa0c5495922ed12651c4484812679a0c55e6116053929e52741768f7206791ec454d53ca4e230f12128c4856150516505470b8a9094b481a824cd1396a2c27e821d49f96a8e222824b6228b1414fa8ddabf14a7f9e63fd2f6a8898f3210ad85a2e1e4a379d062a2354115a7928ad51e6878f7a0c944895e4b875518a352cb622d3))
(br 161
(k 7 13 0xbf34c4bbc44892e4f838a444b97e854dc1415b0b96825c56bc54b2d21e69b56221e29b0f3789a6444a0bce1e4704f95a631c62285afe2a0ee2ba4738936910e29f04790bce0a8b2223cde243c9f3ce0aa7097888f38a8ad43c4bb4dab0922222e1e20a8aa448aa5a21f2f4b48e8b7883da244543cc448a863829c53e454ea56a2d7eed)
(k 6 9 0x4dd045f92d505a7090ed5f92d25aa0c95a7111da45ced96bc44b82fe6669a449f3d92545c69cac3c9a6770fe25d3a53498bf25d253b53705))))
(br 86
(br 120
(br 152
(k 6 10 0x9096589bcc4c9fe44d21798f38bd144c85fc4d41458b2a2ca77f8899162354e7f798f38bc5445a2e45d4ed50714386b29cf25f8af1e4972fe26ed)
(k 7 10 0x25f4f29d17a29ac4594e768ed29c2fe668b35c545394a22c24cb317b384d9e68b29e872d12f223453591544c711217f871889e66b458a1c443cbcd4e76cf476891226ed9793744c1e4d6a708e7124e9984fccddb498a8991134d91379a2c889e6a79689726c1e73723885c4cd62226a9ace28b0d6990d67f89f79a9e4355))
(k 7 10 0xc92fd311a642d7e45e12262c976c6c84a42888631ac999da84a1484a5d922428898d7e4f55527b092aa27a6b09935917559084b9ac9326e214e28b98c55a6ff05f1ae1248531425118783ed043ecc425c91928899ec6b8b8973e917110c2112308f26b4b8f72bb1348c25a6d5))
(k 7 12 0x358c669a12ff3b4b091da093322d230508b212631ad3a2126334dff11136698ed3284f98c4f8ed85a8cd329dfe06334dff15081c753b110637f9114ebb513311114e882a233334cd646c88a7662122a314645a7490881276226b06521e8ea16a993e9d888c927c4fa75db313889b34c444ea6499428e222a7114152225d0964a04fb25))))
(br 129
(br 118
(br 95
(br 84
(k 6 9 0x10aa107d12faa9cd5a5cc44222735689d50c74282b945c543889d282f144911325413e88b478b910c95a3a1d4c961a754325)
(br 54
(k 6 8 0x2120eaa1aa96b290a7988218fe53ca5431d0fa23d095089f1d5731509927d823c44f9c44f9f53a1d494a7d7205d94c749587fa0aa27517239a7d4325)
(k 7 11 0x49427512554e31d13a226622749b5c9d444453c76625c96412faac451d49531228a89e2a0c9411f4158c54389631da48a292faac44a28631d6a71d2cab40a739ab5310eab9888a0d4ca78e88f0eab98a94115a389434d2664a1f44286330d1e24b3329ce6a10593aae6529f)))
(br 92
(k 6 8 0x751ab294544be5679c943aa86479392b48ba7c5189f66bce4af113d6a84f542d59488b1e62a0a8964f21532f50ca466bce4b0f)
(k 7 11 0x7884eb24f198a244e9aa13e9d929f41fe123293a788b125ef14fa8454a2a8481ed528f0732765ecb043c768284889a5e54d5622d55a89291d0792cc968249622d587854c9531424989410ba4fcc64a9d02754258d263a1535192a12d564854cbc2c9533d0874c48e479174bd4252c8722f13176a2cbcb21aa2ee5e8705f5091f1354c95e2ad)))
(br 106
(br 98
(k 6 7 0x21e8b2323250f909e41b456c8593090a52464a1925dc94a2c862e45c6f30c879228b242929b652f1)
(br 92
(k 5 7 0x445179e99a11f1756c644587961a4a24a23d867927694a2e2b0f)
(k 7 11 0x5493a711e2474cd8c9642949d222b512f4453ac9929f41e53e123251224fca5e2a1117908a13268227d211413e9b4f22430f465160a5336aa8b10e3ac940f245d16320fe5d9664b1778921242972d4a6a4aaab26120a947d2ca5cf48488f27d2fa5d5427cfa27725426aac9121458594867a4bc30916592768f92bc49e8da23c47b3553190e21f59611e8792c3e22ad)))
(br 142
(k 7 11 0xcd12f4fe8a94ad443d6a64a3250a741258cc459a56c576b65393e23d5240c456abf09f8c8a75f8889115ab340b2909d516bf4785a8731322b7133aa2d7f1116a2a32584b253aad12964a1e4651632502c5)
(br 136
(k 7 10 0x1f40fa81878409f53ebf05c9e61e2748f5a92f1648f788871e4f1648730c639aa49d9328b5fab443d6a424459f57e1e57208b5fa3c22d7eb956c5413b31879e28c89f43ca296b1904e89ba99f61e64c957e17e5aa3c1cc8b5f87d64a7423e4af156892c3c4f91627d4e92afc0ea8ba668ba289f92bc572cd)
(k 7 9 0x12918a56894b144f9134983ba758ac992bc45a850ab4c564c5478887ca59a464b5324262c95689ea04a362847b14c909b40ca59af1929095052914a23d622c65319252c911e335415c8b931462972cd94c3e2af3)))))
(br 84
(br 86
(br 118
(k 7 10 0x1191fea11113fe7eb512f929259fbc44451a474a0c95422831d038d2e7b115a88bc4452d138bc95e20c6285268716b1345e32d52823e8b50e2d58ea2a2366a943515045462ef192b248ca4a23292bc423292bc4f68b898a0a2c42a222163a92cfcc62851528250c944ec44e6bf)
(br 136
(br 106
(k 6 9 0xa2c6443bc4c9043a4e96b50c6458929ec8b7bb4c649a634c648af6996b4b358b566cacaf90e9283990e8b29eab211920e68f0e6899ae964c4a59ada717)
(k 7 12 0x17e5ad1453829d0a44d213dcbf32d76a62429eb4d19a28ff4ad6b1d1e264899afd163c447b255e23d552aa479ac4c8b995afda7151a643c4ccf327e87d4cd6c904f6a6af4bcd6d322618d0b6983ed5531a9afd3a132d3042d344cc76a6c94787bb4cbf5c8439648f1175152f2a9ade325))
(k 7 10 0xa093e979ae2ec922629d0e5162e1131ae9717928d315f9e86b4c69aff29b0b29c1cd130d6d3a2c5e42d50b9859e68b8bf282d33fcf34c88ba84b52fcf328225f17988692347f91e9990b4e3a26e7fc842bcd390a64b5126358af4786b69c5d924844694e3c51629da64314e579210d71769d2dab15)))
(br 92
(br 130
(br 149
(k 7 14 0x18653a3453b342971146bb44e492d3469cf6229089ea349d3b682334ed19a7687b46db4a088d276233da19640afa2e6f3cd033927aa198729b88a6db52530e421bcf31ee699da61061cfeda1bdda91a095d031afd16579a76d0b20e68d4893f3d889f41cd1a6687313e635f92f11af369a3c399864989327c619651a25f2530d3a46cf7275daa1)
(br 139
(k 5 7 0x51da6379f49ca8499a72234d33e8ed50837b351e9112e25c6f3e91e235429f)
(k 7 13 0x7d234cd06f3e99a2764b471a624c46b4cee0b34345c3c618494bb414e899a6ea1db51a66bcc46847a2d9a4e94317e37dc4a13ea7c22cfa50850c968e1bc1ec9330e7a0dec38ca3437bb4379190f621afc6f45946cd488929ec50cf65311e459473db4c4f542930f629cdec3878669ec3797ea198c46a4c1f57ea30b2125769d48d508fa37b0d3e30ced33430e436d11e50c95e73f)))
(k 6 9 0xf1141444fa47b4c45d1a455250ea92c650f88b341d6266687b99b0f13d7bb4e22d50445aa8aa361e26e3de1f25049c3e26495eed5509e21294fc95150a1929d57eed))
(br 95
(br 118
(k 6 10 0x94a3aa11868787ba85923c43eca53e0fac9828479165927d6a274f13ac6413e64b0d3a3249f225e23251e275432522213b5523c3aa2488a0aa09927d928215054752539bdc92a3a61a75432b)
(k 7 11 0x27c753ec962224a47a57118ead41f6528e9922d45ac643889f43cc93ec9622cd0b24ccc34f92210b414465613e27cc323a748db3427d3a66a24889559f8c99090a7d928c92869f23a30d3a1d4c92459a19a9f11e91448b11624e9d451a7c91324fb3f8c9254f4c328c4754692a7b2b0b24f91b3dc9994e61d565626e8c94ea30be32b0e7e8d073958c614e64cfd2b61a754305))
(br 130
(k 6 9 0x25e771925dc5c3249f8b8cdaa9c434e422751d336aa3348d49466a3a4f9771735a248883cd028bd0494c449ba3721929f430d3a5551a3dd1b27a4f4bad52aa8d24a9ea765623a8d1924fcf62ea1)
(k 7 11 0x2ecf31d4c93ec448c87d4c52b27f533fd6b1d232cd03351d4f67f311865ad54e20d398bdc6b449252273124a94a84534e250c85e2d50e2334d514a6a9ad122d4d33e845cba45d1a52430cc68bcf4d38eb554315)))))
(br 79
(br 144
(br 86
(k 7 13 0xa12a6424e6bf3245f9920591ad164c94e732aa52ccc4cd164cbcde2cd05ca5cbf3242649ba9a66335e6f188c942fe8a08b88afd722664cb24a9a66bf7f8359366594e4c9e44cabcb184cafe6679a2de3150ea12e266f197a225121288972212973c51999925a99d4e60712e51a5082fc252e75498495927d12e0e35378a2c4bc24649e24bcccc6262f112f331253594e999ce2ed5)
(br 92
(k 7 12 0x23ca121e7d03acb622495e2cd0f229ce65198623cba224816693a0e68f0e25388b1cd87431161cd1e1c4a712e39b0e876d4686f25c8d25258b34a58de4b89322c7346873146bf1bc9766dc4fa1f4578fe8d50c144b9111423ea7b29878753fd178c85d3344989761a341cd1a07358d34f21ccde1bd294b9f60ad5)
(k 6 9 0x7350861c953b0509d4960a47492c1512cd10510561a75aa2745560aa51252364ed560acd44888b344c592d513a6ac14fa3fc7f87fd551b050fe999260de970b6318868561b5542cb)))
(br 139
(br 92
(k 7 11 0xd50f258bb43362a5281ccbf3330daa970a17699a52c2c6792c666972c6cd6ac6451423ddb2566bc424e964692e146498e74b12639a34519bc3c996973e94b186498e65919a812346f4786311a930634887d4bb0c0fb49465aa609cd4305)
(k 7 10 0x17c6b79a74d5061a247d6ab244e87d92c144093a4cdaa356631923246c49bfe0a1e62ed26ff769192333309782b0daaa111166817d2e736a94b3356a33452c2125f4bccce6d58c86a931297498aa4a23e66731629364847a63154943983c9ce962927358b54798738ca620d673222f392b35e2ad))
(br 92
(br 130
(k 7 14 0x4699a1e5da9b1da5f11aa70ed30e2252c4ed04979288b252a0a7aa491a5fbb4c30cd3ca9e865909d498f3458a53348d2baa4a74e62948d0e69d61a3c43e82888499870f133a5c46e252d0fa489322ca59cd1a2224e55d48b0cde30c79b2d2e22c4ce225893a630b176853d859a4e9cc31a8e3b5eea35f9f46189eaba5d27aae9f5aa24cc31cd1a3051b49529525daa1)
(k 6 8 0x35443dab1522a529aa354cd8791524acd5fc443dceaa6abe1aa634b8a0a5a1d5432525b155f929142751429330e1eed))
(br 86
(k 6 9 0x11b3cc16b2f98b54475fe798b121e2d4c9498c72f6ac2479a1e0d53c8d55898d92274ff1fe45525a99cd7eed21e5f99217eb54e8c92d44ccc6bf7f8754ec58a4c4b52e4f4b1266cd6498dab11)
(k 7 10 0x79b34d5066b0dab0f1151f525768589f5aac9031a7512274409aa4453b253ec148a861c6c4994e61bfe0a20aff7683cbb425d87056aa8430e3a8a81027d92ad453a4acd8885191161a7428d3a274e213b2908151987613ec942d586182b539a860a0734e9d4854547f93a891820da714ec9425d864550522a94d6ca70ea42d244a4db2539a85dabf)))))
(br 139
(br 64
(br 98
(k 7 10 0x30d425aaec8e94b5abcc798a12bc976188dcf48d1c526c91925d84bcbc25cf6ff2c891324de22c859ac4e67a3098c52c971226f9cae452c53aee82d5898c92ec4893a4767a5c853a451b4b09e5d89d4b965270514a6684720b394894d3343b8a744c9346d2d7611aaf2759225a92d2c504a0a365b1324a1872552b35e6f1)
(k 7 11 0x212b53245a9930503ebcd6a13a592267d82c94234d3528f33253b191e625e9ead63a25c8ec6464cf45da360aa10f369915668751a6916a8d523451b34d30b142d4a509d4354498e7114e5196987d2bece47a460ab9))
(br 98
(k 7 13 0x1ab0923a2b4f38aad46ac64908de354b9184cd1133297339226519726a9bcea3541bd4a613345ca5c52a3623573392c8a8a72173398ca344553946d848989d354b9999bd230524a299291730524aa59c90535444d1b3912f28d15469aa2728d1b60b6120a6a96451a266f488d5568898cd94a344b6b22266d94a95e6f1)
(br 86
(k 7 9 0x11e6aac4f31ab091aa162cd162d54bc64a0897a26ed3566244cd533622b50f3528593ce220851e51f455891311eb16abc46a9e21536a9ae5e11d234b18a9534cdaa6b7f830b546abc45888d292a535c54fed3)
(k 7 13 0xb52445aa0a699052d4d33ec94698891f4595acc42c63a798cd0598ead4d598c643ce321254892579b35e23cc48b55a62569cb4c8f0a7469a6525395891e9107f698de275674889729b3313a0de4ba3c9d39997410379cccd25d6349958cd07d69a9434e7a8d9c9660ab9))))
(br 86
(br 121
(k 5 8 0x119131495324696222265266ff66bc4aa94aa28a0bc64a14e5ca3d0f3fe2ad3)
(br 136
(k 6 9 0xc24b8e7556ac3c99a4a4959a1643367b5f6abc4476aa928a72e6869989ed152528a78d5626bf14aa284bce7453feaa554b92c62a929550a51ccb29ed7daad3)
(k 7 10 0x2fcb8b4c2659a534998abc4162cd7884de2b530b12662b335f84c87d1ad631569bfc5362a4545351a8acbe1e16319038a4c6397c252e1fc47cbcff0e2a4a325051958c55a622aa0d344554fa9d7c3591ed315f06b31cdea6998590d6b169bfc0b6289a671a6c2de2d5)))
(br 98
(k 7 12 0x7511a18d4a4ec3c0e315879e329141a3c2c0d6234e265b0e1e13238b0d7f1d11a5c8712e6c6504d51722e6db2fa19862244e932379c4a78e851932431866f1469b2366a9e3250bf1bd467119ab93a8a30a3ae8c24b8a329e3a29d9a8d12e66a3a9d13732cde87861cdc99b2e5ea513657c4693a66cbe5611b4324cc387ae4b305)
(br 92
(k 7 11 0x5f8fa469d47888f69a1ef3222515252c5e6cd0ea4a61ed503dedb2f5296750c2fd0a24d2f6d468730a6974e87b25c8d6682fe869b1a6a1a569d047ccc42d7f434d946cd030a94a36997e34cbf589f4ea18616379699f4528c34e87d2d6651643de5f6d46d0e1e27f0b1a6b107d23d2e37a745b545464fa43cafa1a34a289729b35e705)
(k 5 9 0x2949d699e28cb543fa5e4bd4a8cc1412e7d4653a22519528f166bcc43d1d4653a41444a659abf))))))))))
(br 137
(br 98
(br 124
(br 135
(br 158
(br 132
(k 5 7 0xa9a52c150c4c471284c194bccae97a23ca1306a64c4713041ccc6a194826d7a851cd572f)
(k 7 11 0x40d44294ca46c843286146cc44be62274d2f10b36a921a9827966c1948c13c44e5e3290a5559479cc85174f16647831a3ccb0813cd3ab342931166a56a89b2744dc9d28ab4c112627566d53e8610d5408d530d743554b150d298bc517411825593110a93a3860ca6a61172308b91b540a7231cd565ed4c48e62f1a1947116a9d3e720f2f123b531823c53ab3061468c1185315593178a2de6a7))
(br 142
(k 7 12 0x215364854a4e956651368d272bf0e2ad26e0f22f4dd362048b478630aa8b5f89b54d291122855a11a8b4dcdc1fe7e7b93a45a3c3f89a9c48145afeba990558c2639895346d29509512a29ca2439afd0260ad49f8185176b9b9479495f3cc292854e5176b8d894a6b1b1655e5519f97b434e6a6a7)
(br 138
(k 6 10 0xa09fc3494a468d53c55a204fa48455a059a672aa3c69217ebd334a997a31966ada09e431a56af0429aa61a095d2bb374e4d5909231e7294bde28b)
(br 130
(k 6 9 0x2baa51f4cd11a4e983350bd3c53911a30b3636182b39389c99b1b35657411321f4bd33438a36aa284bd132cd0b34c902389f44094238a36db29)
(k 7 10 0x9729ca094eab0caa5262b5242608e23049098309bc88da532113638b06da2aca73543555d308e28b98a34216826094a52471296c184851484c1b695f1168d49e629d14e34909388558f2a5234a9db6421c52798ab453855966a79891b1029909d4495a4dbcc5f93656aae82cd)))))
(br 95
(br 86
(k 6 11 0x8b9aa132f24b270ab928264b59acc4a19791d273357bd4c24f350a315a093526b2faac6c424633f87d12e995989ec24b529ce61c42c8654c859468c72145cdc4be2a4be4af1)
(k 7 12 0x20482a24a11362059a990ab14e85a2e6e26e8ba28ab7ba348295318c814c915237054689ac15254e8a0d4c4265e9ccdc97a73299e92f4e4996684e99b350a094260cbe133d2724e65230637052ccac38902609039293954523555314c8a13048151d6a4e4c1116284459835da3a6413d82b51165ae3660a72a79b84cce51b495ef1d0bd275164e682276121f4a12f42acbd9386378a764ac9))
(br 151
(br 86
(k 6 10 0x2d423e4aab1924743dcd556712469b838a2c991269b16a849274f4825f1925a8b528a3d573122e115561ab2322a9ecdcc6a109ea2e2a2952345c47aae4af1)
(br 100
(k 7 11 0x10522e8d0ab9aa0a3c64a9d20a2752b8b89b55c7484878c9459ccc4ec250e3c4a12760a0bb24d02971aaa328442a762e2146d0be9d55cf4518854d89b9b8a310a9b8d89b0854da25564e89d09d35cf442a6de2bd)
(br 93
(k 6 7 0x95ca48ba7aab0bd4492b948816ac149e84ca06a62d4992f68a2acbd6ac8c21d36455314689b668610cd409be7a26d7af1)
(k 7 10 0xf14149b87d234cd828cd234b355d3c3e9374151a66a6c117371f60a78cf49e89d0d7375a9091bca099b1b0ded52daaa9394267b37828a2a748d24abd084cde7aa119ab5139a0884cf49d50983052ccac9e84f6731750895a84c15a8b59193d27a810f28d93a26cce4a49d46cb2a12564dc594db060b1d))))
(br 123
(k 7 12 0x14f27a53e6a08ba7a7e9d136bd92bcc156a5bce6a09da0bccad9288f2063ab523a4952ba29aa26c2c96a4fd57457989faac55942d556c8c4d5e64f5aa27415a9d3d91651b54ab9f84b9573d15735a78d525c6a957395786f28a6ad2c9727a8eaad1ec9)
(br 139
(br 146
(k 7 10 0x284a7a56b54144b942c924e4ae963ccad91a0a53c506966b64a744493a4acad5089d64b5456a9664a0a8f27e5044794f3f9e905282bb09da0bcc4eb269e48c3f93f2f91f4156aac9f8a5a7879a253a272988a51123cdb6824123d5af1)
(k 7 11 0xf315f391e61564bbc54b4de734f19b2b0cd9cc14988c1a5a0a414284fe5e93f328ab2855b379c92b27e5a93950cdde71d20a648a5ab4bb15e47aaec96a88d18214f3752d1aab07f304af9ba84509824fcaf305566ac14a7a7e23cab57b26721399ba844994e24cafa9e46a0aac98b25e73d))
(k 7 11 0xad0f24eb244acb34e905a8bcc29cc11936b6a89ea742ce6a82d44c17992b3245a9418aab6375f02ade664c6c2ade6c127813a6f79ad47997ac91aa8d983059582f4cda0bccad2560de55a75e660c141e48524a9d7995af10de1f52ec959d3c4f505a182b56a64cd410f4179c163608291aad3d416721e6f11aa78aa63c5e66f14179aae4b3f))))))
(br 94
(br 120
(k 6 9 0x25e13d94a9e1ed527e1365fcbd170b26293a5af315a0972fab65b171364bc48cfc1369197cccde2fc97b24f317e4dc3d162726ac3d4e35432ce62f05)
(br 130
(br 160
(k 7 11 0x16653c3cbb3cc5f86f1fde6136912ee5e99257391392732f95ca43f9569789b4e61e1849c9641fcc239a457f1b09c9bc9ca5e5e489e65e52b0c237c945d87ae44486f2be5687853a34891029b5d837a6d22d5)
(k 7 10 0x2e529354578af998c94590f2fd4e5cce4a786f5c82fd3c530999be5e9b0738dafe9222caf4ac6492e37a6cbf9c85fca41bd733907317c55499d265e6f4db56e29124a9c91d24f2f649e64a497cdd7621e5265e9b0822cafc9c89997cdc4d97f1b48887a344f54e8bc74122c99ea9f2f0a39c8e6938519172f81afce351))
(k 7 12 0x12f43c282b92e226c3c916a7a0d4e1ef324a2acc912d4b8bb2b5561379aa6cad64cbc5687b64afe1603097d5aab156c98b8988378bf17a0aac2adeec92625065a5955392829c9b42d0445966790854db2426e4f4da366b0f7982ee5f311365d86156aac53c3dab09)))
(br 89
(br 130
(br 120
(k 4 6 0x14e928d581c9c27b25a49ab0f037a267317)
(br 96
(k 5 8 0x25b270b94754e4cd2c8ec0c4248b4490f4e91d4caac25f0345932bf)
(k 7 11 0x8924a9d2ba9e86f25a87a5e4ab925a4ea644490f24e879bd3ad51125f8c927499979c45293219cc923697a3a6ac3ed21568b25c9ca949286f6aa767a2943ea5ccd1aa959e69d9392f43c7f14187a5c9593949682cd5ca044bd923cc2fe932f4c9172648bb24409164cafe722653949c8ec3c8aa728492526606266932f9484cc9d0f09397a1ec9149b5afe3621f250813ea5d7291)))
(k 7 12 0x4bc2ae1ed504c97335474326e208b29d5681264c9a0d4e1ef30a094aad558ad5f8274d33509d2b53252aade64f422f3196a648b82faac98a428f85ab5924a427489878a0c5d5aab22e55a1ec96ac244a5e60ad3cd1e3ccdea50bf96b261613b0f42c4499256c5daaf1))
(br 129
(br 130
(br 64
(k 6 9 0x9917339494afa2e7b2866088bcf6728d14794a2f1d13a13a6f4db5450caecf65255cb1cf6723c4789846a86738a6f3d19ab9091aea7692335371e29bcf4999323c64a9b0c9998913fafea32f)
(k 7 11 0x12f5fca53717e4f48d87a6e2728d5c89b6aa444dc8f979518791d1224ecbd7ec1272928327069b2fc235233d97bc4136c1192a19789ca34a895d9c848cf6132f9b92711b0f1254884ec94b54254226d832f9485291a9ece42949197c95e222448a6c48a75aa6d))
(k 5 6 0x9b94a2e1f1d055a2e1e25ec98488790f45ca4274ad92c5de2d5))
(br 69
(k 7 12 0xf71e27bb545f9562adab0b0972ad5a1848d13546a15e623d922acc96a8358c10b2cf48d409ae73370c24b925668cd25e1ac3f9666e8d9cae450612204c124672d582879b34ad15a9c9e627ef347cb429e6f9cc15e317)
(k 6 10 0x46456491294cd1ae726acb5251254e6162ecc99793d8e8bb1ac498af1fcd7399b89699b253041ed373f9822ac8d32c6b57ce57225ea0c94216a52465a6691b39788a1176a728278a75ab05))))))
(br 92
(br 94
(br 120
(k 7 11 0x3ce8b1125e15b2f458988d6ad8bcb497822c989dcb3a0c3de71522a10ba797f270ad246ab2f88bb4a48770ee45afe860ee5fc9c3b48b1bd362fc6f3bcbeaa5986f798854e42c9673d2463b48b97d261f05)
(br 130
(br 72
(k 7 12 0x29292a6c1ccaf558579852e1cc71073999848b5f893a5f112bd492673d1a65fc94ef43097308ab3891b22ce646d3f2749aa7e473783d9843084738a2c45a56184719fa666f5f897d744bcdf4125f250deed1aa93a721be4a999da593bd5469897d2546355115793f1a67322ca3a16a35f9f41761e1744b9a622d56572127698e5eb3)
(k 7 10 0x1394bcd51a65f91a2137912f6725eb340d843f99e5f93345d1a6a89ec251b24b3f4e65f1127e444d5af95f3f89d25c5193a599fe5e34c7f25d9e25c308f7555fd04a196622c770ca3789d2c817a248530d5449861259f43c8de498731bd02b3a0c3c102cfb0a224dc1bd373f077aa96658c1bd67494fe4b0f0d64ad4e598b38d93a9fc9e82f3))
(br 132
(k 7 11 0x853548ad842c87f35ab433de625f0b568f38aa4a2232b11742d1135ab65a9715a2b4d515b2f98897a44f359aac9288b99e25e5e6b25eb395897acd2233c4591719e97c452e6b56b4c42885c5415e2285c952211676a23432828588d97cc55abf26a92898967410ad98a35257993576935575ab0f)
(k 7 13 0x10f35411b350af126793b8ababea70a73cd8d214583b8d28b0f2105166f59d061ef314e2ab2f5f85795669b54488d511653d555b2d1a64fd7e2fd174895b257b8af1bc46c8de71112226c59a443fab44fe82f35584beaa710ada0c541e6a23dc971264b91d4314e7d0c2488f74bace832587856d0438ca53104fdee8b50c7da0a6212f55217415684da863ed061f2512b1ee85d54ea25c8b56c457eed))))
(br 118
(br 89
(k 7 11 0x1052444ba0b2b23278bcc3f91129f254b891294459193f91e7555bdc498fe212751fd224b87f2566f0fa48a5e0b2f0d24882e836c94a29712548aae82588a3c95e24941d60b0360893103a0a6a89285ab0f)
(br 84
(k 7 11 0x1150d54888f79aac1d5ee79c6450a2224a16636a1446564f4710fa33e832506f3e91b11488a091acf79c14f12524666a4f4979c60a8a83d917411e647a5c1751eab0f67ba84f19289111eab285ab0f26a8888b92905143250aa9660b119592907b22e5f0516145c55351ee4593a1d6a2b087b509e32587935117154949288b3ac455abf)
(k 7 11 0x57e572d1ee4895a79c642c35f9592305222929e6f1088d7d17478f10ef051121aa8f4895aab9f87f2aa92bc46591e24cef059788f1dc4891a1ed4255c159e08b18cfe67cbc33d3a4d4318eb2f45ab57e09da089da4cbc8b11636a93152aa5089d2869222caa9b5822aca16aca4a087d1d47127692136559e49d9a94913b354583c92e50ca44b8f6cf112ab36c961f03)))
(br 130
(br 89
(br 102
(k 6 9 0x5d3c956a71393ce7e6f13f9ca4b170910ce973e897149464ea19522ab4584d6aa2c6933937cbc5252e50535524de174b13554f0f)
(k 7 9 0x43c88911174df2f1161bd0ab10fe45d162beb1958a49172f2c61f2d25e58840d050b2c5a67d25e34e2e57d2f2be979be5622f4922f2b968931426714228da75d3e84114e1f5275f87b543f8de12b58c4485c962e12b2b9350eb490af5d3fb4c959be5e174609141be8284a932f1355250a22c6fb0ac61e9d))
(br 84
(k 7 12 0x1bcd347942d5282889f4a0a224ad3f9b963142489e7378c8a14441a645d7cafa09e30f17e116590e6a11f66e919ea342864a27e8b5f82cc9424f4192a845053d19f552cc46563c5410de509e3258794119f2b4fde69d125085cfd35aace44e6e3190971bcbf3d88b46e5e1bdab49488aa9bc9cafcb1a364ec3c11e6f24abf459352aa479be369108b3591e3b9259fa56f3a083ea440e33f58d2279c9622cd)
(br 129
(k 7 11 0x458ba5915617542d50a114288cf65e21f3da096209343c7f33ceea16a9f44ccf12c8919a90929c9b9e27f2c684a44c1ae85395c2bf3748c648490f19ce257e6f3d408aaa7b2f2aa57e7b0f2aabf45a349799e5f897c943ed061e4bc469e30f02cd953397afd169d0fa33cbf9589791d372fd220fb41879171f495a1f254088f1572f13397afd16cd)
(k 6 9 0x1250fa3351e911aa3e91a23c47a1447a5d3a4951166cac6a86b468a49648f66858d24af3ece427b399793d58a16116d328c91285aa19f3314e9995e9c99c3ea451a24aafd259a81))))
(k 7 12 0x8b8ab25ebf8189734cbf54c4440d9e1670f7990b152f356c545f8a7878103412c5670f798b178896a4ab327a2b68a92c5c1dc8f464a75592f2b57f0306f59836bdd1e91bcc4960659847c962ef188b348b8a9558ad047ab517212ba96a7a56c5da602b5174155cbc3ca4a2ad2945c3c15b2f465571181859c3c8b91721e6d59b4c8b9672d2aa5761e4ae2e81a3445d1a6995611eab81ab612d5))))
(br 95
(br 86
(br 124
(br 146
(k 6 9 0x242cf19f6112752d9e459669d0b39387f1cd9f1b1164e9222aa8b1169147927296f75984c88a7f3dd42ab0f654d565987f0c64323c992ae5ef1)
(br 138
(k 7 11 0x22c93a5f611160aa9948ec2938b0a2d0997aac2f4e655839956a131899598632cc264feabb18979cc48aae12584329f432acc8f45cdc474a1a2e6e938b527ab093d5851e8b97bc42ae6e4d561a09374beab1b)
(k 7 13 0x1374c92f56d473debb1d25e4dc43932f18e92f98bb423e2223c39cdc4cbc6621cc46eab110f6a108b4cbc63ab50e61cc8b8d88b1cc8496a399171b0ed3186321c9945a76862a24259e7314e7696a0ca991925a8a232d7d169d46e623b485a364ea656622c329669921e9b9312c65e156c2ed05198a22b5479552caad9ee9927e5766ea71320e24545b345960639bb55735)))
(br 118
(k 7 11 0x4c48789957dee43de3430cf54c3fcbd3a21ccf39898a134144487c75562863ea6353078d0e3b0f13a47aaa475e223cf13fcbd17031431f5161ee7b47925444a0a3b0f13a67cbd373dce610b45842a1c753dcfca0a5e4be3b0378aa43dc97a1337399315584cd0d3178af426a8ad1e1219c7f15278a2a8b8591d24b47878a2cd53f1325ec24274863fc0e5e24a88a7442c88d4cea8f11d39aadeeb3)
(k 7 11 0xab5ec2456c994950378c7423af15482448b84aac4c897cc516f15e8455325ec245e932f159c2c2aeaa928117358d84ccd51da9bdd5242423a8b494ea4248b559254cbdd661ccab153458f62cd5339956f73c57a23aab26a1ccab54e4b2716d0c65ed84aba0857ce655b3eaa16b3d5552578cbe0711)))
(br 80
(br 118
(k 7 12 0x3dc82a3b3f078cfe0b2f07d4761e6489faacf13ac948e821e3a1d6930b3dd0fa1885855d263af7928a4c145260a731494ae0a9d97acca08a0ccc9fb3d92415294961e0f12a254d4e4b0f8e8f113a2a54939b2427566658828548da7592a7509399fccf97c0c0f2998e92f182c94768a474b08e67d8a9314a494c3c4790e608771366d4cc756a1cc9d0e63c54b4ec741947d4eb264af9)
(br 130
(k 7 11 0x229ed1b1b0a7494e69d23678885cdc8ec6d4624a9d55cfc8e919584fa848a99291d2450f2aa43d0b2f23a87c969207f3795d84cbe56b325e33c7d3a92f8793f19f2f8e95549492cad0f10ab0ac492a1f1d0759286328cab678aab26672f4e89493b2743d37212998cf0e655cceab2f46c0c9fa1260860cdd1b23c85aac849ceaa1f433a364fe4b1d5a83e9c4b09833d24e8e92264c953af9)
(k 5 10 0x2727d13b25063978c1086990864eca68e09687538994a5ee11e4e98c7b67c75f2b5)))
(br 140
(k 7 12 0x23b1181ad49a87d599e216a93c4606cd23a46d2211f1d2749a91baa91ecd3889b9a6336364453b2b111469116693b3f2c8abc6c8d93b2714645cdc22e6e57e373f3e8ab0714699a0a7aa9653a1629d3ec9c3ecde060ea8b1f442c573ea4449eaa1f484cbe568ea7567050f76493554e1e1ee24af78e92f87a756621e690c94591ecd1ef1d10f668f18ea2426f2b82953257297b9f552ed)
(br 146
(br 62
(k 7 12 0x474a988ad425f2b19ec988b342524cbdd6621e47a6493860d25419792f4a467d061e9d818888f794d5467a523ad0433ce685b2552ed19a49cb0cfc87d253a4ac9f90b1b54826481244c94ecbc2a4648e69d132548a92053a5797ca60705152648a5c74c90c9b0c153a2049d1113059f1d5abe425c9b3a87ca1273648768c988c0cf9a9855522425932f20a84c3c3a8f948bde5223a3fc1448be636bd)
(br 68
(br 89
(k 6 10 0x43d1d24464855b04ea15678c74978d28eaa678c3d3aed23678b344161e156ed3a88522c9925d922743e511308f94450545aad22bd)
(k 7 12 0xea43cdb5381b043aaa425f1d25ec9242556c278c3e061e31d1e2c97c878c3d5240c54d5448a3a549f28f82a7482a3a19f1d81878c75f2b504cc0ca9768f12a60acd1f27b90514e4dbe6361228ec453a22c3e522f7558193417695588c0c64be425e9b6492f8ed148289b7cc6c4894e76a1243c84a4516aba18750f94253a24ef955a444be06275f2c943e62bd))
(br 89
(k 6 9 0x414ab264648eaa908ed552d7b91d87897cad0f4749182a744762222c9d76885a3a9d2460acd0829ee854d90f325321d50f4e911156f941522bd)
(k 7 12 0x2d4768ed4159aa9020a3aa92ad1628c7baad22bd25e548ed4143ac750b45885a2d7a9d04cc0c90a22a96696a2a4444f18ec0cf94e9111f31b0aac0e5e7bca57a116a933447552b508eaa4ab45922bd17a21e7328d024b92240d0b3e440e0a87c75169d23d0c444ed0cf97c760627488b35523c5f223a33d0f97c0c64be57b311521e31d11d31c3c549f3054e84c952ed0f197c159a19e54c756a8f))))
(br 152
(k 7 11 0x8191121ccf0ce56de2997cad47888b29c9906d4cad5f2cd12f889454748ead5f222a9143e12bd2a63dec254e2215f5553a59978b50ca5a9e23c4ce99206c18e88ea5f0344459a06c13a878d842f6164752f81a643dd6681b0592ed2068484e68acd07ba37118ead5f22f50b8a84ea52a9d5caac44514b226467c0eab2f10a40e2b1d052d824cbdd668197a75071214c14d842acd3219e97c0cf94eb25da7d)
(k 7 13 0x12b09197c0c0b2a71f4b32d63af75ec4412242557155e88e99e5e9945ec559af905ec2461a08879934390855acc90a3b036085ac762223ab578bb44690f4756a43d1d04b848fa87a3a48cbd3a28623ce278a75f247422e5e5063678c3c9154854672206c2889644cd1622d2e4eb240e645aa6364e956915e888cbcc1081246c222d8288a7419361408e2888ab48af56705))))))
(br 86
(br 124
(k 7 12 0x5a8fe8acbc8a9e70f22a5ab3c33d21768aac843f8ed1fe7ea18e81dc633cb3e2a651da0a18ab3e6e87c6c45c8a952cf10eaf1fd235087d2aa21e4b1122e51e5e52d9e4bccf9bcc49b8cf43a856a1533f2bf2f13650abd922344594f3d12629d1a488b550b3e1ed523a76a2a9295f4dcc6355152d4afbb44bc950e06d1963b55455254c89094ed514e4c83bd556b1d27a4cc561ef1)
(k 7 11 0x6a9e2af0f16a82363af179c3c34dee3561317222494c934d1b19269b55ee354505119283fcfe3af378aa40ed4b8ed355a72f8488ebb451519889da97324d37b8475e2f387acc3562e274d5325371554962222d376a931524af965daf1978d587888a3a76a742756a508a187b559f03))
(br 80
(br 124
(br 106
(k 6 9 0x136673249119e879235d15554a347887d1e9171f442a6e6321eb333838a6e5d22e24c7f4dcfa6348821da657cbcafbdc5487ba3d0a57c5d933d16a6989b4ac4de973d488852bd92ed)
(k 7 12 0x40c8dcad1715f3d12923e1e4e4bb1772f26e59831cdcb39ec3e0a25c34e2e53a4a4cd174dca79ea04879cc539ee8f8ea9426f0f0cf9b9b62a1f440a1e4a10f3f26e94c3ccf2aa98881438aaa62999ba244dcda9b28a8d88a33c21563559bcae3ab522e2d464bdebe213373243fb4e5e236c92361672f94b4c978fe4541fd0a6367cdcca1233722ac903fcac919b92b698f76498d1e2ec4898de2ed))
(br 89
(k 6 9 0x29437a1e45c7f0ff2f03a9fcfa53c3d3b050853793f24a4b929699fdee4acc925664c144dcff0397bb41da7f81837c5c3e8df2f43e0ad5)
(k 7 13 0xf332433d0a8e842b3caf9c88d2751d2c86ab3cea4bc57b55923242bd1b375dc14475aa23d270794249d9ecbc29cbb9ec3c274a63187d3db3e0a051e56cf43d2f4e8424ff2f9b892c3d2f78c14415254e8415153fcbe6e20b2f78bb4db030495234752987bc5aa3544f48d398ff1b2bc878fa49e4a9d0aa1f4a74ec0c9b9194f5254e83267a9d6ac5e0aa9)))
(br 140
(br 89
(k 6 9 0xf70f732ac43250f49843d1669c7552d50ed4b893245e21bcb182b349790f3c8ed08f97c15a6a51aa7695f4bd1d8289779a1e9d)
(k 7 13 0x64bb4f311d3cc2351d82a054a3cd3a3566216af7038962cd9ca3b050b15abcc5a8974eb245a9aa3248ea960a8147c5c57e0a878274a78e9768f8b88792eb50b247a948ea0a43daa9d67c0c8e894b551145ccf8191d335ee4545ac75e64ac4e89d47a07270d546c8da3e572f11a2be6e4e89d235aa0b12cc74bb1aac947c5e0aa9))
(br 146
(br 62
(k 7 12 0xf33541a4a95a80d2f38bad4d37b8c981c442d4c96ac2433d9213ab369bb48792f2a6562526ac3c2052e266c26a8a8c3d3b2f8189d204d58bc1416197a960a23647a944e62ed569840bcc0f79f99e8179a1d6a0d6af22e82cbc102975ab3d92f9)
(k 7 10 0x11b23c46e0a414f91f2ed69a942cd1b82b34829114155221e812224463a8f81819e7bd16231d7cad42d62234dda5848dd051182a7419e87c0cf95a8a90a98bbe5a664881a748e99a88aa60ad51e61323b52f0311d5abe65e19a8ebccd511d13acd81c161ef1))
(br 152
(k 7 11 0x1a623a276069912f33e067ca1592ed0f17cb345491d25e67bb6065149ba3678c7446c8f95992ed7cad45a992599522a49eb4c8d19a52ddab5325f2d51113e59a1ee7cb4c4e9323a8b319f033e50ac97690923b0308f46e3af95a8ed0b364c245a89b64be5aa7d)
(k 7 12 0x2ed03055293a1ab114242ecc940c14fa16a64c45091930547c5c4153a103055283c60b0f0da4150940aed6b031aa3c59a43c47835d85030521e48b4d4af90d5788cd1e2d57c8f1272979418d9aa78c3c3c537a895ebb82aa419af93561e355a6355e225e584d587a7437a5e2061ea582992b3)))))))))
(br 140
(br 101
(br 129
(br 130
(br 127
(k 7 12 0x8d0cd3ca945c89f3883ba232b49cb29d17e9b89d8489d14a4ea256a1944251d5a93a5296b669654f4323a9ca561e45fa764e1872b2ec46bce6e8f0ba3681754aa73385d1b61233c33a9d3aa108d909422d502c5)
(k 7 10 0x61a3c4e91aa10b946ce4c914a508a531447b354e25c7f2a5864f45297262a346d11e2e53ecd3c8cf2fc4797e23d3ec32d45f8a12063a798bf4fa9d3b27064b548d4754217f6a94e13ad5adc74bb4791d1aa4693aa1678b92744e8cd294de46a3c479726a86746a853f17))
(br 102
(k 6 9 0x1172522763a2752987a2ed528622e6e2b44d53ec32d49488da6a9de2ff246af8b55f89a94aa72d42d67e2d64e8f7f82d51eff16b5f87827d728d2d4b30a6a4b5b87a3e2f11)
(br 95
(k 5 7 0x424a1a2dfe88867a74f114eff8eab42b5fe8884ad164a54eff2120e2774e85945b3e3ab5)
(br 88
(k 6 9 0x1fe29de2ad0a726c9d3891e27a8150ad43ce1e116284dab5116ad7fc5445a122747fa6d6a45d663c49e93a8ead51e2d542d5)
(k 7 12 0x15a8ead45a8ff568ad6ac24478d57f93f67a743fc9f26b0f6a8b5142d508d295e630c8d3fd1748b169a5047fcd5112227fa2e9ab555a790a152829ca17f92767bccbb5a8cf11a50bfd5a27459ab440a85aa10f88ab4295ff150817f89a8f1458da8d1868179b147889d284bb14a5c9429f228509730f40b54f33d10f19252bfe2a0c3a6bfd176280fe8d275862b612ff13a56c5dab21)))))
(br 89
(br 130
(k 7 11 0x15f4cc76a9f2b2767989d29ebe14f5bd3af34ec6688da9ab09fd3a19a7953d7e5727192325ee3266a212c990866d8c426d25cbde572f1da116339959a1aa4e97c768b1529bc6189d6a86558a3e5656c19cdf5f8e88f152508a947b559223c4299ad52e49592e69a753f17)
(k 7 12 0x1294754a5698a4d4b119b1119b1d129668628a74ecf4b13366a90b55e30f1626a8c579864bb429b3513a56c852b87b565e0e6a12b45288f42bb48e992c513a56992112a52b5a610f3c9ad2ed58bc242763a08ba764aad26a4d4754bb3622274b9023d4a5693b3f69c45daf7))
(br 84
(br 130
(br 139
(k 6 9 0x19b39474bb13a710b18e9925d99411b1d326e60b18e97627592731721963a0cad56490e668f11a475aa2e5ee2355e28242a7a92c753aa1)
(k 7 10 0x2749323c7f8bb3265e7709d1728d799928b06f30e36234a70e2c37fa7c5288b1fe9f469273fcc924e9f4e92766c84668bb16a69a95125c87fa949d474cd328b91871b2be475a64ec9c66972f7aa88b2d48d93a7b9cc4694e5aa4c2d51d97b4c8e91a4e8daf3478579ee30d254e975432b))
(k 7 12 0x1110c39fc7457916117430d6c39796230cb19fa42d511590bcc9e88b5f94a4fc1c51eb111647a56bf5a8d307158ad49a992ad8a91b15a8b30d1713f5a83acc4a11ad872f11e34cc9234ad988c350c84116b522ed338ac5aa23d4322abf11647ad59aff15a4fc52d4e3a2d52545c47824d6a7556cd59af7))
(br 79
(br 130
(br 139
(k 5 7 0xff35448d129d19a4eae62949d13ab99988d325868f0c3529aa469331e499c250aa1)
(k 7 11 0xaa942d50a569c6c274a53363612e8aa34cd12e9d5ccd46a8aaa14cd8d88d27573211722aa9d2c85c9e42da74d347861c6d421a68f35446ae49d90c9c618459db6f1125c9fc3353a52a9e862244693a71aa861a3442bb542424cd222469a6a52c45299a4e88b30d1ab99a88f1da1b4af46a84668b949d3a15ec346d5642ff))
(br 127
(k 7 13 0x2fc5fcd5171a650a94448a190852a2c538d32fd173556c5458a4230c588a190bccb626a7922e26a791ade68d3243a90a2162e21642a1a589a9e4b115a52c85a613b3512b31a14788c3959d57eed076d2cf2588144d68d34c78a12619da792c66a28430cd73d2c62e11a6995578a7446ae42e91a76a8422ca745e464988b69ab642d50b946830eab357893529ced30d7ecd)
(k 6 8 0x121285aac30f2162ed8b82b67b3515a2e54b2187bcc8e875768c934daa4744bcb19a8ad90b561e2b49d10a4e87529572ed2469998669b562f09)))
(br 139
(br 64
(k 6 11 0x10aa112d798a5a5e7ba7b1d8489ec7542b511e26625d868f84b5411abb1a71d5293a14b1d324934788d11a4ecac219aa275271d1aac90732bd1abb50c14978bb469724ce3ac5)
(k 7 11 0xb10ce2ca3a11aff79a9479a1e225929d0d58491d15369a94cd7fab416b1d849923188e9930926e958598e993059985a9ab092669c8598e9930561858ad48e962ed79a3c3a89d2c50a6688f193091ee58bfd6a274b1193096a876c244750a5abfcd556cc427592485aa11a529860ac5))
(k 7 10 0xa5769927984294aed3555b0915a2b6122829ba76ad79c3c3c53a5554a294d5334b20f14e86552bb5e66488d0f2d529434d4a6ad543cd3b589922149bc55da235ab3156bfc0eecd4e891b3c2b9ee48d9f2f3fd4a57d372aaff338ff14a4ecdde62759305))))))
(br 95
(br 129
(br 130
(br 155
(k 6 8 0x28284d0c30d8b250c35064a18a47d6ca7a6cac3e98a244b91167d3151b3906d53522186a131430d0b929f53a4944eb0d9ac9)
(br 127
(k 7 11 0x4e45388e93f4d4e460ad46698a5353ac3adc9c11b395388badcec4589f4756a84893a4439a7c55c754f430634584e8fa8b619092b85ca928b678770811753a730fa555492ca2c556b6a188d556ce6299d4f2b)
(k 7 12 0xb923a64a744ea8c468916691da1aac3e9862ad4e47491628ab668c320453aacb99f91d2e582114591b41869129eaaa1a7c609224cc61a44e20b2a29034d0ab2e9034353822dbc18a7f2cede8192c7426c5b2aa7353961928635c88ecec3e96b5f2fcac6187d92b253b27)))
(br 98
(k 5 7 0x94c3cad94e29d02102c3102a794bfd1d11684a4ac9)
(br 102
(k 6 10 0x21e505fe8d07fa2ca7494b534c749b838a2dfec9186539fe09fccceaad13f4cce2c9a289f9a8274e64fc3c568fac99288f1e4256717fa2d6b11)
(k 7 11 0x85bfd16848ff0d2229cc4d686ab53811e8b9bc2c324b1848c90859d51eb145bfe2a156c90ab2ce4e11659a748f2ae3a78c464aad13724b0f858ad07d409628b425fe0fa7543cad888f1071258b29d28c4e983270a7a98cf19e7129de30f127ad8a1c2c50d16cf0753b8ba1164dd0c875b389274ad4353bfe3ab5))))
(br 89
(br 130
(k 7 10 0x3b4cd091aaa742453a52499986649c59b1b26a92a5250d399f93944494c96661229d1f4cd8da56f708ea569d3e8e223a48b14114c395a3a9d92c9c6693d336921227d9c844cfd278ea560c31f522cd06d48b159337)
(k 7 11 0x7b98b091250ea266619c66a92b35ef110f74dc64c5525568851d52526ef16684ea452947448b258b0b0754e88e9921846956a3c1dd5a9acfe6e15611f3b9ba14429521a55a284ad335560519fa14444e27511f254ec2c23a34c953a28456a2ca4a6a94a748e99a34cfd0af1878858c64453a43e521c5568508ed4ce2274ab85a227513a3355694c95eeed))
(br 84
(br 130
(br 149
(k 7 10 0x14547490b3447a6e910b18e9da15561c6c8f668c34e9c48d91d245ee474c34ea841ee7330d1a2341ad16756688f554a14eae488863172d330e7e2722ed042f94f112c85d3250a28cc31871b274f722240b4cde18669cfd627d)
(br 159
(k 7 12 0x11b334459da46942b90e2204b13e8ab508a150c96186a113ab12cc743e93330d7223d432e42669194d728b266086b9a1aaca1a8cc366a44216b19f4a10fa3b4e34394844b4cc31f53a24469986519f451986cd8d89198c66a8c4e91ac35ca7c286910c68f6694209d9198c4eb0cfac9)
(k 6 8 0x19a9f2aa47a447691123646deec96693a7105d2352213aff4fae43e99a0ee7d6485ca37331ef6326669d6c3e99a2748d5cd0d3f21)))
(br 118
(k 7 11 0x53a74e7530b94e8b945d0c4596d29d3ac30d34e9e25c845b0c47b4e1e34e6e266b90d39ba142b4789d5733507b78ad67f0b01427395a145c95b354e9671573587330eb72f0c6b1987372732b16a42a1e29c9c9c43aae66b434593569bfc42a4a23ca1c3d339a856a3b332864a5a64a4b961c3c3a97255c2e7e0693587d3185c9d48539d4c129428eb43399351428551bfe56f7)
(k 6 10 0x50d1661cfe3ab516b0b11d928ad073348ea2448b23ce2cd9abdc4d5165392b5a8518b915a8e91aa7a1987356687125264b3464ab62aff)))
(br 79
(br 130
(br 149
(k 7 12 0x16f0ae5bd3a66ae4519a661c6c4e86b51a661229d618478fab5036a9e769d69c9c5c945425274e99a575274e5da30c5cc24ae11663149a19cca3b784e942c3ad92310a4eb0d4eff0a75245c98e861f5435184ec24a2a9aa4ad45a99a4e9a639a9c18c3ea8d3b2513a66ae646f7)
(k 7 9 0x479fecd2124899a9d11a3dc47bfd6a4e9c4122c31cd1a2359a146cd1cd3a1868d07523686cd2369d7fae42745cb345c86ba79f64646c66ae666274cd13a4d9f44593a66ae6c62373313ad3ad87d0a7849273ea7429d3acd13a66ae68721))
(k 7 13 0x92c8e128888b1494955b9ab4e161d4459a69ac55fead2168883acccc37b9210889d57248c88d0d4e61cd5fecd0ad94f1d7f830cad7bc44888c338c2c1d46338bfe6ab514d07561bc61e50d330c65a8a14845a9c5113ad4c5361e88a74b9257297b90f0699c53a4bde228d0f5c9d61621497a873515a2850a5acac508a15aa6b2929a0c328d732f50e6a2e4389734315a509cc5ca8c4e6b6c3959d5feed))
(k 7 11 0x424628c956c2c589922e65e3269a15ac966bfc1f56215350c7d87a1485c953a1a6ff1fe7d26b0956bb43b4fa6697226e8d628b12e446b3422438b34b9102589f4ce214cd2ca744eb16563344e9f44eb159305)))))
(br 89
(br 130
(k 7 12 0x6f518d593a744eae493bcc6694a15cc33552f4e895974755c993210ab8e8b93cc37c753ac10f34e8939b4f329d4a1272fa7449493a7eab1bd3aa78e8a6cacf35ca04306b61b43991ecd08f17ca240a764a0a240c9c40bdd4e205722caa730c66c5c66a2b2f9b88b97c47c944e4fa61a13370813eae52e24a7d0be9b9b59291)
(k 7 11 0x294c93540a7a5a04c987bcc1230f859e61374ba44c18e830ab51d06156a3b2f12d4d5252e65e2b52d90c3daa1ee61245930904864a9d3361e45c2b4f24ea7b0f7989ca945299b0f8590b22ead24a53c3daaf1))
(br 129
(br 83
(k 7 11 0x814744f51d28e2e0c3475033d87bcc948cd2969a3ce3a14b50e6aa69e42369acd368a6a3a7940bfc3cc47503254e8f31e68ea051e11ebb4762e0bb4693a36a848eb0446a445d89d8ea067e23b4d3043ccba1ed826d1e68ea05ff05)
(k 7 12 0x29a5a91d292b2c1612ff16125d3b2ac55bce0a879052d5fe0d536902524b97fc16560f32067b35355211fecd0c3489093357623445b0de7059ba3c304d52d525828859e492b361e4149aa5611a79cd4d51ab059bc25fe9b))
(k 7 11 0x8f29cf187b543555a1565ca94d5879923dca1c3d370b1372e536538a52e48d274cd9589d6488f2e4a77bc1484a0a27305999090a53092305619e62ecf32446a927054095d1ab492e4f702e6ba6161c145c92681172184cd4cc6ace499926812ba4e99ab9829de560ab5291a6ac2495a3a0b99ca3523051aa535e630c4688d61cd4d5878299272b474bb82a054f17)))))
(br 124
(br 139
(br 98
(k 5 8 0x4b9770512fa98933bad48e8f32ee7aa10af4b91d4f542c90ad4b942d50b579842a85928f)
(k 7 12 0x2ccde1acb369a9469992d525a8ead45b44fc143ce4288b4d4a35592057db4812ccad1d222445eef31524bb256a7d06995e36cf41acd39bc76f615f3734eda29abb10e7bbcc4be9b2b137448f795c756a2972d16681cdc4294f39b4dda1a69f4e469b244b9221f5a7490a92067a2989e9f6721e47d95abdaaa11212852f126cf9b8e6262b51121e4d6c927a67a9257a85aaad))
(k 7 12 0x2d481ab425b378292109156afc54943058d85095ab516a56afe06cf0c52b5e2848ad888b531478ab532354f182882992d52d464bb42960a4756a136b5355927d17619f1d10247aed6a2565d9e5da1fd3f256796aa848e850c14f15d992c505a9928733daa0aa458f2872629978ab6072f23a2d5e6569293545ab3e56474ad4b46ab4e5e1a6a51e6b52b42d55ad5888d54bc286526acac338cf8ec6e0af7))
(br 129
(br 95
(k 7 11 0x2d4ad324142cf132cd2b5e31d03ec742053b0f5a8b94743ec3d9a1329d2e4f156c4487a3a0ea813e94209927e5e8f13e7d13eb96690f474c913e1868f3aae44f8ea44592545438790f3266e43c9f474c9939f44bcc38792f8e992a14ec149f9163e89f3241b5e31d22224e97b26427d4e9724dc90cbd5a4848e9b542ed)
(br 135
(br 130
(br 78
(k 6 11 0xcd1f49eae4628cf49d41544fa810529e4ee679720f2b9ac853ab629c731fede7993c843551e5287f25f5149d433e8575cc44a18812259a5ac8f1e572f106d27a41ac85d8e85d1ed72a1)
(k 7 11 0x3c436ab28f47447552d5282a51023c861cdd4a0aa5d07f2ac75aaa11e221542b90a51033d2e889186a1186a536a3ac51525a8fe4dcd5a88a51aaa133840a22b52529bb25164a490cdcb9142d53c9f4218fe3389907d26d73414444cbc4f2cd))
(k 7 9 0x354cf1aa56bc43cd4a6487d285aa504d5788d52b6232113d50de6649216a93d324ad12f4a53a56b55e2354b51aa90a749a8b93c4d5368d53c49990ab622790479e5326a88f0d5369024c9e62215ad5102f3265e2cd))
(br 151
(br 130
(k 7 11 0x8958c4a542544a8a85e31d1aa3366e4a4d5243373e83ca6c97628b0a3cf127b3750aec44942276122a2f18e9372749b0bb1fe6f613eb2427612a095d07d8483fb34f22f365575555853b4b8884c8bb52cdcd52e4678794dcfe444b933d2e9d909211e425d9e9d2ba9ec25432b)
(k 7 10 0x1ab094448e862d8daa76a84679aa142cf848bb1524eab622b518a1f5aa26c629dccf0ee3cc453a2429904acee7990a74a176843a9a4c9fccf56b245d95a2b5da2d49d3b4cd0793aab62233c2067aa12b63af1))
(k 7 11 0x1373f93e9fa3af319213f2178bb42b4cd7892f110f20b64dcfef34e8f325d3f05079c456a1aa4ea7d9282c5c1430915b115a89d2b592285e23c64e3c517908971e66485c8fa454ba749c9928ec5e0acf))))
(br 130
(br 139
(br 80
(k 5 7 0x4bd1d13aa927c4e89d2bcc60f23eb553ec348c6a8d53784ed2c6ad6e1e4752b9793eb3)
(br 92
(k 6 9 0x4ed05390c334c4e902b3a0a232b13a2bcfa4798a4ad4b30cd52972f2826ad6d670f1da1f49d4ba4625d8625d669f)
(k 7 12 0x12f33c34d3a9f13e9b8a96a90f4753a6b15b61a3c4e99a27c4fa3a6f13ed352acc27c4e964612a6821274e9ab0f13a6aa7cbb1aac99084f869a7cb243c265a64ba7cc9b0a741e4891653ad5889230a937acd027d0c221e9d19249d3a6ac856621f414752f21e8e8976a8c94ae5eb348d02c5)))
(br 144
(br 151
(k 6 9 0x274a514ab31aaa92ecc92a24e86a9f5a69f1660c69b0c666afe861736d24c1dc9f49d8c6a972d30fa66972264812854ab3ad86a9b4205729b9aa7d3345bd37b1a76570f)
(k 7 12 0x11b3543259e79cdc7985498452b3c29682b935656f71aa7b9a63ccc94e87f09d3fbcc3eb24b5d3d663b5511e65c8972fcfa9d0fad34fc9c53d2ba08f66a8d5598354d33ed1d3e282a5cdca787d9bdac5053a22cb36ad1ca6284a09aa61b144f91e5994225cc52861226ea3d8cb5d3d273e89f5ca744ca5a3cd6b4eb34fe1a6a505d5ca7427566cd13a5c9e69f1723eb56b70f))
(br 149
(k 7 12 0x23c939f4c51aa4f8b94265eb314a09334cfb0f0fb274e972274cd21ea52e43149d3e99a5297281598a52371d236cd1a67986f3cd027d0fa4e99ab954d0443d271536f4e89d6a92935425ccd878973564e9d0813564e2661eb3252a93e92f0b32a53a1f59b0f1a65989d99c9d731124e979da6a90f2132f5991b35446c3fc9e821fd2f94a7552a1)
(k 7 11 0x12f06531341bb8b90cd3b9415ca049e972a117266bc68e204a134d4397c3c528a54e99a1e6077aa91ef187a74cd5c83c5872713a5299a17266bc5870f05c94481879932f598cd46c14a66c3e8249e229d093a759af108166887a4f1121ef14eae53f35))))
(br 132
(k 6 8 0x25ead21e64b54f315a325aa13a888792e5e6ad25e90b561e9f11134dee4444adab2f1354758a56bce1eb3)
(br 123
(k 6 10 0x10f4bcd55681128179ad4adc3cd38b92145c4fd1256ad44fcb95688ba241ee7e8bab5aad319a2e55abf548ad19a56c3c25e9d56b4d6711)
(k 7 12 0x9aab53e79a58f166827d5af10ad1f53ed390c9c5699a9681f4f29f699921f48f5ac5c9499a14ab9334336525cd6e2e2e64215b352962d6b71705cab62e7913a56cb956c84484fa1662cd02795cb36221e65cb344d64627eb508b67a7ed50ea4cab65e23ab52b57ea91aa2b5e64a456bce7a3543488940bcd9ab30ad88864a22ad132cd79c85e30f))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [91] [] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
