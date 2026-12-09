import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3`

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

def rootR113 : Nat := 0x21010000000000000000000000000
def rootB113 : Nat := 0x200000000000000000000000001e400400000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 108 ∨ x.val = 113 ∨ x.val ∈ ([100] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 < x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([106, 94] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 86
(br 122
(br 139
(br 81
(br 79
(br 56
(k 6 10 0x11b4b5153ac849164391b312068a9d615cb1989e454a0678a2b2922a216bf3f09f9150a3fcfb81a2a8093f1ee851f703a89e2891d68590b8f93f2129697c62a1d964547b894d853184d7e8697)
(k 7 12 0x27f353f8cb62a2432c97859e4a185d60684a2b434690962852c25034fc14acb2cc54eb8598432d1a4261612546e1640e6a54cc5439bc043ac7340c973c8378e6424bf5f42ac421495234b23144dd498dc2cc21648d0be8dc2cf2f1))
(br 99
(k 7 9 0x2349727eaf97cbf06b2792712f0b1ae2c6628d2f830d7ca90c28d47bcc17c8f8d9167da1c435824950d1e72b08692ebf1b1e6fb93835a94509f6f32be8a8f92964f1b4688b2348f1164711e2365e73436166f)
(br 84
(k 6 9 0x35c2bafc859e69705f25ceb2b89779a341c54e5353f4bc9fbe492badae4ba4c3a8d23e48dbadae3e54e87)
(k 7 11 0x454feab1e2f726a17d1aa714a468ae4fc4dcfb9f9fd2618a40cfe794387155b5c24d821c49310d8593f629bc504c28d2fafc4547f42d1e1bc6ba35e242c52926379fd82156971e224c6faf8c17da9c60929456863063e305f6bf1123cc9fa4cab2f89fa4d82d738a541fde646d3f10b273144592a7f3787d9fc78b150eb3))))
(br 99
(br 69
(k 7 11 0x13ecd25e3e50a7892e8d0ae468295e28aa350e11b6b2ba66a2b534f90f0e22fac435c73454e22fafccd31d0c878a5ae86f20d3725f0f574e643d0a16221d7e8998ca29e68d4b8b127d9b3521e334bf149879e25fbb8a525c878a578cbc46cde294973c53eb112e78afc94a629fb36c63051522a15e1f2f15b8aafc46d2f379154fb35ae19b2d3c6270b)
(br 53
(k 7 12 0x1eeb70f75bcac47c2c0f23fa7c429528fafc6ca19e63dd6e50c89ade761434d53f034547c87c9f53ea98dda4a19155b89f2127bade561129f22a8f85d4c41915216a5478f3212b74b88925c3de6aa517e97c553e611e258a2a45423d1397bc512284b17c8a498430a3d4a213430c289bcd2e8d0a52247ba2b4329e54a2b1b4f8f7254529127cc951efb)
(br 65
(k 6 8 0xb68f1ee58adc5b8b144de72b1f24c4a181a2a17e7ba7c21d7ef95482a50ebf93c6c1531b43962305eefb)
(k 7 10 0x31a3c3dd1eb713e4556e4792c6b9124b88d1bd1e12eb13dd6e25e8d14a4b4fcac16266d7c3cc3d2e22acd22a46cbd3e22a7c9832f1f260ac51347c2c539434f8cd338f93c88f609314a5eefb1423eca51bd2a0cd2fe4e39c2d2e1bc4ece6668851cd6263073589eeb74791b0589ce4a8dbed0eb3))))
(br 69
(br 95
(br 141
(k 6 9 0x4f11b513bc5662b0b08199a5662b4f9f836bc4cd4565293169234a2c8cbe29cda544a97c8acc2e2a9f1523e4967d8f94551a87)
(br 161
(k 7 11 0x18c92a628ea6a2349532e82792a22c48d398389b4972823097d3e65ca45582c4e69731ccc9887321c5f35cc61ccd72ac870612fa7cf247c3c4a5264c5293bc5f4fbdc17eda5d48d474f95662a2da8a9e25f35cc635c455ae4b039456625897d3f3f)
(k 7 9 0x4d4ef01ccc6b19a9df570a94784fd5c6bdac85a3e1e26ab594ca8a6b5781c9440cc64cdde27d5240c43a5c48e7e8197d1acb22a3150b2daa0d447dd5c545f2176527f818c111a4f8d717d567923e1e434cb1e2669bc56d0b2fa7e7f2f)))
(br 83
(k 7 10 0x871129f0e221d627892e8d0f9388f9438714f86146aa43c8c246e3a24c872acfb978791f6715884ba626bdbd1a1c43c97ca505f7b99a890fb7b99a6d4fcd45890f7987d0c236a951e25cb126697bc443b061aef)
(k 7 13 0x46c3791b9bb3437a6e46d3f7dcbc23a58a1dee1525f1fc6f0979be170f6b90f25a87db452a1f570878788775d05deb30d79a86bcbd8a19a89c94334f196a82a99f72f7586685f97a7e061c43be8285a542f91eb1078b14716bcbe1e3bc7f54c38bedeeab07bbbc7b90e8d4b8411c45114137a6e2361f2f02f94a75bbcc2246879d67cbbc87cd50a1d73581ac53ecb)))
(br 75
(br 101
(k 6 10 0x234eb0731d4469aece29e1a60a546292a54c4c21d35968234d69f3c893a4c93a1c40cdab70c29f848ef60afc548ef8e91af7)
(k 7 12 0x1279296ca19433588ad0e16bf216217092c454c4cd62a64e42e06212b144dd61aceb4ac2d89f35d0deeb7143162b706f2c51e213412c56e5b9d90f16327286f7958a097c731e62fe4b2785884ac4f719b2575acc3dd6e2267b9a5de23e4fa86711ee7f0f2759eeef2267baded23bc950c52f8f3778f34951f1314af70e259b364eab))
(br 63
(br 95
(k 7 11 0x85aa49515650cc642cab2f88498d3f1e606f91033de765586b2070b26afb24e81aae862ac55c0c73979b41264788f5bc9e7616e49c0e1623ca1559257dacc8a9ee25f0b126fb11eab93b04548934a885a558224c8ac2d1d3686f21c4788f8aa4df210e498615bc55671b)
(k 7 11 0xf14ac6c2552f8d8957d84aa948f9d894c6ca54f906a71f22a5d61f26b26eeb97889236359b4eb7badc0fb53c0c3e4c13ae4eef0898187975a7e5e20675a7d9a103979b4449d69f7baac8d9d63ac7594346daf27236fb4a8879d6611561756f271d681bee5e42c92bac50de250b5c1ccc22ae064bdd69f66827e471b262eb21e91cac4abec49cfb97aadeeb3))
(br 57
(br 79
(k 7 11 0x2fc6b19a4565f0b28697bec858a52cdf70f05f294a1c8e7643d23959437dbdc4697b4d4d73e552162855b8af9f2b72ce563bcb71f20db319aaa54e16f5f203432b30b8ac6c56d2b319f63ed1b1f72f6b96eeb)
(k 7 12 0x152505de1d69da163ae82ef47acc23693b04b316646d2760a54a94388d11a7caa51e48ca09b5153e41f66598e4ec149afc2c5662c5f2425d617e93819132fc23d66b19388e9b4b37b83c48f75a07135a875c4c4391f2f20623636bf25ef754adc2c4bf938c119a979ae7dcd4b73686d3e48f12f93cec7cc6dde21aef1ae47c9c938e2fb4a87dcc443be552a7))
(br 51
(k 7 12 0x3bc47875a55aeab060a54cd4bd262a462952f71d6ef4391b0b65261eeb1f6f747acc21d424fd2f3bd265a848dee932368754adc4bcf7334da224793052a20d52a71e222b1b156eb9783ebc5ee46ceb1e2951663ad572f21e1f22fb2cb38d9314d5d6b10fb59956f7428f75483adde40ceb26a98a830f85acc1d68585aad9a9f)
(br 45
(k 7 11 0x9792777aac1b43c64a7975860bbdee46c1e682eb3dd668f10a5488f43d56d711e10e49c0d821ee933bc46cf74991eb307bac56660a2a954288754afc658872128f7584c65e8e9b4b37b824c8f36bdd6a1d68754adc1bc479e52a17e668697bd348e9f31b0ab3bcb7378c19acbcda43c26a6d43c6d52a7)
(br 117
(k 7 12 0x77813d0a97bbd5624a8dbbd66871ee348c6504953c8c53bc77b04da24aef59a3c1f4da4785893c1ba1c319568f429133dc8f21d52b70933e90620d5216266cfc779494953185a6b1b42498bdd0a2ac668fb8d9966320cf20559973142cd43dd0ab719a7baa49e9f)
(k 6 10 0xa58da4ccb11d4bcdaab17e558c165a545ba7c246b735996a90cb55846d0a935f84692a7910e46cfb49a6a6d5383ea4c1e26d49a156e16eb50b7314838d9f6558c565a153f03))))))))))
(br 124
(br 99
(br 121
(k 6 11 0xa312f92c9c58a4f090a342cfb4d52542887212929f68f29ca3938a321d531b24b1310b44e7e44e4e29c8b5065f15)
(br 133
(k 7 12 0x22e72bf2c4849f647cbf44c28ce72fa0896a368b424fb0bfa09f67b4bc50e124fd1f49d2fa09f657c19d4939273788ad0d1b849277d86f24f2f11ebf0732151e4bac42f91e23cdea392d7c2272f378aba7c9797e7b11e2368f779be4a26c51a5c3064a8f23692a7e12273271464f8c147c95f73b)
(k 7 11 0x11346c938ef8d91b81877c6e267d1158d8974563e4951b778712c4bf93c248a92784bec1df4b24e77ced1b3790346c6b26cfa44d1545877a4f0d45454a4e3beaa1f44da9ebf1b14e4dc0cf72f2067d8fb2fc81ac63623a92c0c84c7c848a95f94658c6e762764dc0c9a838a027d136a7afc6e5e9f10310f1b44cfa40c58c6d13928b144e12b7)))
(br 107
(br 129
(k 6 9 0x10b2129ca971f13311684cde9a26c4dced0b60850dff33a0c544d93e50d393e91653c7442cb7a593b57d3150422e16c15f8b7097afc2d6325)
(k 7 12 0x1461c5173312d17e96c95d60f25f92b413ec0deb33ca5e24c304c68f25d7e25d632593c2c5391f4c4b110ec199860bee4f0d12f3ec97a2c7d8f327f2f459c5421e685a2c45bec2868b7f9e6a32169786f25ea779c9d831510e8591fa68ac90ba5c7d271d622b372552f23a19334fc1c57e51cc421e4685b0485885c9d2e51ac64a28c47ccc8aa473f12a25d6251c9de709))
(br 95
(br 147
(k 7 11 0x79598db0128485b044392644cf685a827d2261d51e21cab3c8952cc8f37885a5c933ec9491a161bc7b24c3f92e879d83c9fd5709054a1e361830d9d956a70673d95618d1a0e63ec951e3143f9b5261c4a12a50efb)
(k 7 11 0x11f3fc42cff0ff45c5421e3f094bd2c3a86329c7d4b88998c7545cfc4bd1e3052a49492c4cfa0879cc4d0b25e21c62aae6f15459f644caea2b2322a4b91525d0f1f84bac263259b8b71419aa4b131514696e53c744dc874594e23683159787f93e2548b5599c9710646adc2d9d655953459f6878fc0c19ca74f88f24c8b28854917474dcea51c4a9521f4a74f9161fc732a5de4b14722b2345a3497bed0f1b))
(br 91
(k 6 10 0x21207f84d2e4e4550975853a4b2f42606494508ff0912f54a9e3687101212a142935495520fb414950923484a4b274bc4c13f039284fc0e1210b030e242c252eb1)
(k 7 10 0x13340cce28d0322a81a2d0e50ca34b897d04fb12ab593903115476068765851a5f1512f44d533340c9c8549ec9b3ec3faae5f2753bfc9990b75a3629658c349d9e7099388991384bac44e4a2543f9e56a25e13275592f3ac849fc5899c7588b13e368721a85a5d962028492f86a27332121f6262c4c186c9c9d89cd562621c96cbe0225e43b04b186c6d4eef)))))
(br 121
(br 99
(br 135
(k 6 10 0x2c6167da3c7da1c4688998c8d2a51e2a2a91f735439ac8a90b1ae823ed1e539cc183418a90914f4953e5a12e4aac5515064a24aada5c8f29e627b0b15064a1ce5a4be6242e2a8b)
(k 7 11 0x4942a64b6525b2f0a392a360fb3f4c52511efb93c2c94a4a53cef56c77b04a0cfe5b131de12ecd9f8308e3590734aac4859624fcf6cd92845bbe363046092eef19a5052f3f8995d254519355052b670da25cc141c4c0da3f9ed1e5189fc2c534ba7b4bb364f0911aa08c112b090a6a55824d93866a2661109939bc8b262fb15f849317dc2c2551385a4f419f829d53010a385d065f15))
(k 7 10 0x58851c2582d7098c3d4e0a798c55ae13f4bc4d6ea925a98a4a4966a24e30d04b1a49275b83fc9d1b04a9fe9e1631b49c3fc8e7f096bacc25e160a14fe82972822829753c9e26404b718249602a78d951227412a2588970975994e61a0c961e13553c6c9b90e53c3c398ab12a43acccd3fc9c1864a8794b4fe26254b3162ab12acb93a5e12ef))
(br 127
(br 119
(k 7 10 0x26629d3321634e3f4181ca42c4c1998b114ec19393f49c22cd3509633394893a5c938d399a8493b06730d25e15dada5e8b5f9a62bf392c458d06062fe4f1d266699231ed1642d2e4cd4212f13087459134ba86828086992f1342d832d)
(br 129
(br 152
(k 6 10 0xa797cfc628a38594932d37a1dd41f66ed323e86bdc5396e132b729e5e50c8eb4d277b8973057e6d17e2acbfa49159b89f21cbf65855bdda62fc9717ed785a2c22ca751885a2d7e6994b47deea9)
(k 7 11 0x16229d832745425e8b60c745f836d2e8647c99d0c3397e4394e5bcbe2b4107b25c8344d422548b24e8760836952a112ac18a82acdaa1053aac8745b063b3915f3d91307b9eebea5c350b4b885a868b16e6d1ae2868b5fccd4210da1ccd62116a11166111522cc3491969791534d0b459649516e5f8d3309b68329))
(br 134
(k 7 11 0x9f21e9389cca45b94f279f9ec9389f29e1e698a745c8c50e524a52727d0b9ca5c7d8d34f9434586d10e5b9ec971a68326634d17139ca844b894d0d16b11a613631c9d4e42c6bb4d16156d342c534633795349d0e959cb044b9467b8fb09738a8cf76985f0995b946711ee5fa0c3dd32cb07b29a97945eea754821cbfa490f2fd974342c4b92f6b8ab7bb4d1731)
(k 6 8 0x217614545199a978a185ca44be9a18c7521f4d96c0449d460eaa38aa1f3111d999ee32e1e1ae53b0458ca5014a9294047bcc5532b))))
(br 133
(br 99
(br 148
(k 6 11 0x4dcef047e268b368899b5433909b1cc7d2c94b4fd274b6921bd2a58c45a846149cdb2f16d1cc57e7e1c4410e66d9ba7e87090b15286111bafa96b159a2a47d2f98c9426e7e9292717e4acfe72fb)
(br 157
(k 7 11 0x44d312731d06d2562a27f139c9bc2367b5885f8f637ce5820dec129261a095328e632526e28d351319aa3c60a829520825d7e234715199b7124b5d11f1bd8295af889a3cdb092860a39f9c4959c9412bac145447c264afb)
(br 58
(k 7 11 0x6bd0c87ce4989e32f0d330672fb12dac91b50e6b0925a4b515a189523e47c4e722628a95c7d25a44e2a6f97d04455e2226ad87d9fcb53111397c5682226669b61250c3364f397ddc466931ae87396847cbcde4c4939a660ce5f623ca346c968e7438482f8dea314697a6c5fa4e47d469706fa486f4aa3e4b5f)
(k 6 9 0x3da6c93a5c2c6923e8de8f13647bec4744dcb5273e9317d81ce5b4346e1212eb10779ed364bb3447afe4a50c11f13a09f73946ee263))))
(br 107
(br 129
(k 6 9 0x59c6c1bd82950399bd664b95f25d3eb10fe3787f1bd662bf2522b374fb345992e4f87f24b09305260c73921f254dd15030a664b411159bca516bf)
(k 7 11 0x1571d68b34c49509758cd495098da7c4f8972c4c14acac588cd24ebfad92a304b19281334130c3c9ca4b279588da5f271a68da1e4bcbf939444b65e22d7e6110f2366f4a86f9789325c8b5fb041cc9792ac692b308acbda62cd391394ab064e07198ad498a66370d))
(br 91
(k 6 8 0x132499274bafc758bf2c52e2fcdaef0e6454eb358eb25d6220675a5d7e9f14924a93a5d623ac9391e509fc3ea2a92a4e975facc3ad3227e77a5ceb11ed38988dca44b91f250fe4dcf18aa657ea9)
(br 95
(k 7 11 0x1064fbac878994ee361568b09a984f60c28ba0a7dd6671de518a3758c13ac9f9d6156eb81d04133315c5291063ad1646d06071533cdc455e2608c10950eb3fa6556499b6061ed5208f9286f1ee3624e5e7f10a4a8f6a311e1ec6f4a9326759c9c3ad275991f49e060fb4332ca1a35de434929374fe865f8a8779a4868eb779f4f697)
(k 6 9 0x12aab132495624e43c96266c964eb30cb4b846d24574f3350b333a54cd4c86724ab10cecd3ed569f21e7587f2ae6e20675a1e4a52f43eaeb333892d0492ac4cb2352eef)))))
(br 145
(br 119
(k 7 11 0x5a81eda69727e75ade821b4a953ce42de3f251165a94e12e539ec876087514e4baac87a08658b1a1d0444e72a1bc63a0994f99c8725c54a9e4b0f13610e22def439a843ace4a4b6364bc93a36bf2ba9aa92f78ec0432cb73d893cbd1b539a625c4394e8b58855a9c8760858cce522ac9f116872dc43a4e4b96e7b13f9794d0a243d2636a70ab53b4de30d)
(br 134
(k 7 12 0xb121cab226cb1312f8f14a91b116ab34e921629b65a7c34d27a4a6a12b49589355258213fafa4f49788cd21c43a352798a9c9f8a721e36156670f665a5c4aa268718254a9e1e196254f65599e4ebf16a698d38f832e265faa64eb709aa4e69a55821564d94f0f16a53b4e5e12ab30a7549668703fa6552b70fe69a7e36d7)
(br 89
(k 7 11 0x1275f84fc9f9ac6dae13f35182957bc249396e2929ac7496a9a2fc1ce869f9ac25ef010ab3dc55c9d7e132d31624a9329b136ab09939bdd3e49c9f13593aad2e0ff4b26c3fcac499362d52a4c9ec938974d85f69aadae0f28b0c555a364c87945cd50f0f)
(k 7 11 0xa710f53b5c424b7759a6425ee1a6f729e1e08525ccd6b838962988851ccd380d0def090733353232cab4b855a2d0e525017b8cd53c3e6a9f097a3e4967eb723e50afe264945f9ae53cd4a10d792bc41a69922c46a9e6b31878f7292968a72dcbf92cfc0f74c88745afca787cd602a9))))
(br 134
(br 120
(k 7 10 0x14716e55a6695d342be4ccfe5f590a797869b5e364bd43878b70a797b4def3124e1f4711ee5f90e6d0f721dde3dd6e89538ef26c4d9de9916e44c2ad1663bddde891de27f2f28cf74f916713d87ba7c28d3e459c5a739)
(k 7 9 0x154399b55d06d3d88b1f5a739045cbd27aeac49d8ab29e4e2d55d9784d91f5f0a75f8b37ba4c3e91653a1c7b88b53aae72c10739785b9a6d718e53cbe063145a94eb727297b4c1ce5e1e6375f7b89f21cab46c97a361f31))
(br 129
(br 151
(k 7 12 0x29e629c89294f4594e8710a3691653aaea3351ee5f98e136c74f96e2dc8b55845d0ca1a4b2728d0e1f54e2951f9c8cb0daa714ea398d7477845982875f82fa7c4ca1dee2d56e544c16385191a36cc54f49)
(k 7 11 0xa7b5cf724ebf0973e96650d1b5f94eef10a46cda2c4bf1b5ae7b8b114e29e36bf236f777898a9cef35c59bde8e9315f6b8a1a36d72870f116a394e4bbbd621aeeb0f29f9df3b5f93b2bf1b7ba7c24e9729e1e29c29cdb275f87b32c43d0dde24e6d1161eca736ce5eeab08d9259fbbc92c7e262142164a975891f23e6d2149fa3e0db4193a5d7e0daa72d5eeb7))
(br 119
(k 6 9 0x8da4c639ee2d52575a36b70eb9caac216a29c9e32f17e4389cd6c4d9d7534f822e273950d270fe1632542d4d570f0ab2771b5f91b7b893cd493d265f01)
(k 7 11 0x2dcd3267357bc043f95624b3f3ad3197c3c17f271498d93597bde022649a97c162ab4be6b2517e5890e6089f21ea650d470b1a1a722c64b535592597d261eb3050eb68d8d33d93621c9ba9c3d3e1370f08f29c3ca6d4d879eca4a6aaea1e5e28292c4d6ec7))))))))))
(br 134
(br 127
(br 74
(br 96
(k 7 11 0x1ec6f0de9b21c32d0e5247ba5e3de4f4d4a4f6a711a2be553d88d1f6539ec7d927538d326c39bbe666f9d845afc1ce4ea716a53a669731a2e197172668b1ee1ce4ea743d1450d619684698c87aa9434ce8a16138a3438ac6523e449df2871de938f7389ec398a338a369b09)
(br 88
(k 5 8 0x26c4fb4c34ce64da2c468e214e8bd0c8bc468a29c69c5cd21c4aac1e1297)
(br 136
(k 5 7 0x12714ba6ccc81a4f5514b5554e7d9a4908a783b349393349c93d6d1245ca5ab64dccd2f45)
(br 128
(k 6 12 0xa3266ef09fcec9b3ed4e28d57271ee1ce5648d0f3d90f48d160c6cd1a54d515f622e964554d8485361f23109388ca534aa34c5431c9d3628c66a4e6713629b0934a5d5612e9b11e54d174b9a5a743)
(br 144
(k 7 12 0x2fc9729cd243a341ec875397e19d565514e9b0bf7d8ea2fd3225d570b08b9192e6597e55bbc23c97534f63a845b5c9755b4c4b996275090f6555f8ab264b524e6ba0efb85893b2c9192e93afdde21cb53ec9954884ca46b92e83d641a6b254d35a641)
(k 6 11 0x9b28c9f8e735d364f88b45c4f8f7094bb4c34ca36b90e335434baac0f73f3e67249d292134d13639d5f43cf655cfcf921e93c8e86a710e48d4e369f2cb))))))
(br 69
(br 90
(k 6 11 0x14e8d14e39c7b4bc4cf728ccd1ae7b9060ab97b4e262867928d4e11aa765cc47790b3bd9a5184cb5cab208ef979972114e7b94627cab66a5e29d97010d7278d729cf235d46c1)
(br 138
(k 6 10 0x39c7b32c4689b9cd7c35e7297c2c4e52e73838ce43a9572f6bb4c21ce245d966088b97c439c48bb2c1e4bf4f956595534391aa79894b2a70926e0343)
(k 7 12 0xd317eef32c5595791c851110e84b0485a869795f50d0b40e2234d5f1573f3d853c864634c8b95643ccd825348bc4450a6221ca790c8c5349cc5d3e42d568914348d0e3dca3262bfaf8d325e439eea728c4cd5277afe9a559ecab452be8587b26c4d9213e9ae243390d799c468a9769897a16d7216cd5594528a1eebea950d0b26681bbd7e2fc81a1d9675)))
(br 79
(k 7 12 0x22273889a5c0ca1bdc42517a1a8c999f6225239d9568bb4c2127132c2f8ab388996587f53cc42ad2e51c068685921101a19e4739018b9aea369c5434cf63dd2e3dc519a6832067ba9e620c246b4c859a68329cef908ab0e62ada67b8ab669474380ad444873508733086926489112512121cd3321444be0d334c45061a72f0d63d956f71aea326687a5a7ba12873893340cd37787f28c84a1d96c5)
(br 84
(k 7 14 0x2ca669710e9b17efb13228d4e1fcd39182dcbf29ccf2740c5354ea334cf644d3f242d30bf30ccd172652f4522e2fdf632d3221c670fb43cf73f19a97a9b0127e2365b3153c540d2bf3da2e7d8bf4cb14538699eeb7478534697b99a7b4b9361d480a3546b5)
(k 7 11 0xa714e7f089aacbf3a909628c15aa5c53843aaca73f9552d452cbf32cab98b15ee2d484b148a96a62aad2e21c43afc262b54e8439cd32b70b55b95593a9c849314262a3dd6a62a5e066d060d14b5538cb5f81ee8a5aa9ca2909aa98a1e56aab3f89d16e539568916e2c54f3f10e10f5553b06062fc5f8bf629ec5aa6c389093a8c543890ad4d2ab4b8839ce4856a9b0fa5593662a5da6ef)))))
(br 102
(br 119
(br 89
(k 6 10 0xf68da7c94863c06bf2f23610932a86aa25c3db1c63c6ebf3b13645845a1cca0612558f3323663c9463a2cf7232ae8392e0f72563c2c4584991b22cdef12c4ca13f1b42c58a2eaf17)
(br 99
(k 7 12 0x404f1979ec22e5e8d890a649da4ea725a186428b09b21e66485332f1322554f0716290a031b2027893f4ec9626c9930c94f723048cf6994d95757525139789ed170b2364949925d3642d2f46c97a37234594f4252511648d3b92bc4f6e7)
(k 7 12 0x78a249713e58c1c4ba0f1710f46cf64b8975889fa2d1727e8dc75e2e7043d2cb62b294a6a92c3c274b633c9cf60951fe1e7b4bc78a423c65b074d894a5f330f694cfd162c4a4ab2f12c2a4895acc049d93243c86372311b0938d916e71170b25e4ca7685845bc5ce7b9f887a4e9993f929ec9fa668b10629d173991721ce745c6e46bf)))
(br 133
(k 6 11 0x78a0e9f39c4c53e7db5c4966207f93a22957d89fc4c1b67e9578892c9d1780afc4c64a45c26c4e52f89a2cea9908b1ed324e62e9578893c9449cf1a2c5e0222c4587b4d9fc4e52a2647b92afdf6c7)
(br 115
(br 99
(k 6 8 0x1350f6a907b42492d0c4d8f72798c0c4d9354e5114192a2c4b2a6b314464afb23e9289728c4ee4a7b1254ca6e8645c3dc964ef1)
(k 7 11 0x24b351f6444f1938fb54a8c38a4a444264f6f14aa6c4a84abdc3692a4fcc7039a89593845c0cfb54afc43c45c6de21178d9ef314455225c4bd114a5ee26294aa47f819ec54a8c48de24a53181a6e864fc18c8745c6c224712529d90e6d98a230316288845c87459c43d90e6d98bde6aa7))
(br 139
(k 7 11 0x2544f916c71319a8a94984393e58d7d16a713f9a9114baac5893ea48872ace24aacc6393518e7125ea7988b346e2249c3688f59cd562fb14e5993e1a51d22a9f8488727d8e31d522fca30e2ab0fe848deb323ac793c044fcfe31cab978bf29cc78e9622ad2f31c5163a58ace4ef1)
(br 145
(k 7 10 0x92aac26d569f0513d93e46c54a6d0e55a9c46e4ebf12513651af8ea07d255375f4f90ec712e839075390f6b92f0fa254f29f25a9f9ed8e29c9f91f43b1e8631c24cab2ca7b4aa9cb593bc412a9b29c7f6b91b12f3fc9d7e24e9f9fc24ea74c9114aafc5fa1d8efb)
(k 7 11 0x13108759829e632f559c527097d7d8e7b8b331e4f01059c95ae638a710ec7a183db1c2d2872ae4ab393bc42375f638b331e4e1572712593acde22cc8db5df62ac6393f45046ef35f5381b65ea77dcd449cf653a5c24ce23ed2ab37b89b494928b31ee81a9d2a8727e0f11))))))
(br 107
(br 120
(br 142
(k 6 8 0x14ec722c46916d322e388b78987b22d555399426e5e2ce4e5bad4518c79789d1e56e31c8d8f2b39387f25e2ae268b274589f4989e5a725)
(br 139
(k 7 12 0x22ca322aa2b1c22d7e21d8e24c3aa1d4643c5fa5ec728c5188acfe5e8bafaa4b721e3f92f13f97a7c92a26bf4588b11b38a7d46c516e599265587f24cab51c9c1cd3e499314553f4591505f27ce23f8f331112598bf455196222e2616683d652ad3)
(br 145
(k 6 10 0x794fa7e97262acc3c2a5365996e4fc6c4fc12a92a7c7b4d9e6bec703cd14954c83fa55f645495539132556b271319284993f253e858d34632ad4ed3)
(k 7 10 0x34c518754daa48789b6287569a2c46d274c9132369511a3d8eaa35a834d667d1a651cc64b3b29a24e69c94fa127ada2439e2639e4e8fa5c1a73b8face8b111ce4544f892bed0ea925e4960e8fa6ebe5b9253ec89a3e4fc7ba1ca4a62acaae5e8b6287d29c97bec3c8ea558933ec964ef9))))
(br 124
(k 7 12 0xa352d2f2bf130f2254a333c9cafbdc25e6657d139fa4f0914b49d099a88497c99a131322e84916716294b4fd3311644d2f533ec838c52a6267da8c575094b4ea14e9b3cc9e4b3109512b3d26b2f44e6639c794b64e26689a2c93a9def111ee518872169aa358e24f2529c4a92792c252eb11094a8c722e2a48c97c553610943c4c52d0ef748e6a11e6f1f6919ec9d8fb319158ba4e4e22ac70d23ec9e16c1)
(br 125
(br 83
(k 6 10 0x46d0e5188b26a6d97963310b169b048d87f4be4f231125886d1475f98b9c4bcaa4c4da0db2f6992f14597bdebf11)
(k 7 11 0xfea3111698889566a48c7bc458a5aa2a9f062a1c7f5187b09e3d8819ecab352d44492f3d92f3de22c51468dc553f5b10e11547c2d8e45885c842a50e45cc4a217ee74bd0b27e69a7c2fe16c73d88f0bf85a2d832512f93869cbd078586d1179ca129d5894d55535112838da692369193542d13458894548d172229cc2d8295))
(k 7 11 0x1394a52524b4527f0913b69a1643892dd527518a78988b1171313542d17255fcc453a12146b310e9792ac4b391b5f8bf89c444f855ace4e237310a743b066a22c931352d65e9f0f238aada62ac2fa4238a7d8a1175f34c62853ceebe871162a4959da4c29ebe6284d4a3334eda69f24e62889a2ca769aae22f7))))
(br 77
(br 115
(br 105
(k 6 11 0x4c44ee624c65e792543788b98ac44b8de3dc4c8994214592c4e2249d62ef21e4964e89c044963a1c47da6891c4cea0b33bcdf259dbc448d290b1819df3b1f8a10ef4bac444e7691c04eb09)
(br 83
(k 6 9 0x254a910e54c3c27ca94392a7f11348eae18c950a2b122a91a1e36262b11f28aa1e5e8b04a523a1a03094a9250e234a5562970f63f8dea3)
(br 99
(k 7 11 0x1311f6424be4bd67451669524a7d878c8e2622c44cea991e281c94fb98893acc89a5d2384d5c898f110e5191843c0c43bc509598979253ebc492c9d097c99428a5528a79255322035924e28de281cbe4a40c3fc9df6147254c493a4701849ec255134c9f62173145935226a14061315)
(k 6 9 0x78bbd030496af1377a5c2556a2a479818b52064a5de252ef83c249287584c552e2468fdac8f20684d5c819038a9038ecbd1621c8fa162564e6f23d46b3))))
(br 119
(br 142
(k 7 12 0x918a731e262362ae5f453c88494f2716703116f1439544cd0916e3d95643a9d3a4ecab1f242566873f83dcec9927278a124ca1d8e246874599434d03207011567cbc65e27e9c8c725e8af18989d58c94978a72dde21474ed265b9564f25e839e642b5)
(k 7 13 0x107439a47b2c64b3b0f658aaca2aba304b32ae9e41e4b2f079928fa5a92563837cbd4e29cb555be42aa873e88731d324bd1b44497cd42ae5f451330ab073c4b226a4469a555654538a554e29c1fe5eab5ac8c24aab2dc92c2d2e14e872ac63c2d8231d2734c93cbc31e221ee1e78c964612eb71253eb1c2771b388d23ea9df31309789892a5e3e4ee362973b2ae4f09))
(br 99
(k 6 12 0x21d8298cbcf13ec5b95f979132dc53cbde31d10e9ea5e8ea12254879392f899274745bc4de221c9f7dc8c24b1f438a5955154f96e4549f127929f4a797be423a98a264abc53224f019284ac9df70b)
(k 7 12 0x558b52ae43c253e2a4438b54d4f284a7c50d2f9393584a554e2ac9f25e2564e98a9de227c4fa9e3b0f07f2553e13f235384acbd2342c4fa173178838c949527e4fb2c12a874fc9f8d84fe7643a546393a9df3070b3789f215f809672f167273981e3258facd2e27e06b7))))
(br 132
(br 67
(br 115
(k 6 9 0x2771b03da552e17f2981d0c8191350881c951311681a9e6207b4ba074380cd4a59078187b4bbbc3fa0646c4ba8c7b6396727)
(k 7 11 0x2dd3526b270fe93bec2f9664b9821cc9749c65a4e4bcd427e6a22cab11a2353f1bafc56021827349c9777c5c0f6ef39a4e2cd073060610343d2546ddeb341cca3bd8b1d0796288388b7b93ec518a3be4b61388650ef3a8ef32cd43f946458cb4bb148bc554224ec70ab779d41c52e95588c712a92a2b430ab92c9c4b52a29b3b51e4aef11b49dde7bcd582f9))
(br 57
(k 7 10 0xf7083bdcbf9dbbc779ee83a7c46dde83adc5f893afc50bbe7618c629ee77ced3e49c9398d6ef90f93ed7e14e639ec9aa7e1e18a46a7c4fbee0f2318e5f8bf468a32fe3a1a687d0c57e2b1b4f89f1b44aa5cb3305ee14653582b50bf60c55f22544bad4a119659c047c8bf46b05df17)
(k 7 11 0x20e2867660bbcf914e63c8c94962e70b1739d44edee57c5992f3b77a4618259bdcef226978b8459ecb32269773d142dc9749df244c69a265fcc50113a34d16b173c94918e716ef998a021a67b929252f781a7c89865c5ca1b9dee973887cbdd230937bc5d82b5)))
(br 137
(br 62
(br 99
(k 5 7 0x45cbc9194f738ef3e56e85d54738f191a163c62f4512e276d37889748cc17790b16f6949df325)
(k 7 13 0x3be4ae70b543d2ecb10345a4e858f124af95491112645cc1458549ec4990e2c4f68ba7d1422c498e721d164b9669e99d54609524b8b4bc4a5c44c12c5172577afc3dcf925e5abc51616af993917116e7698871e27cc5c40cf1a296ae7548c12467c8f660964445124b87b4be4660d1445de260ad42c91148529aac95dea7117445ee39e060e64bc9480ad5f22a43dbdd03222509cc3da5ddeb7))
(br 119
(k 6 10 0x5b46c7ca46304ca8b132459ec3dadc46d3b9293225f2345b1c7ba060f7254b81ee9e974e50f52d0345aac9189cbdc4592b1b7c84592b450f69795582a7)
(k 7 12 0x11654a9c2fd161168dafd5240c4bc5c81b9c73a5ec743e6a264a745e4e46cc75bc0492a2e8e845c5e6211663cbe2a196972dc87a9c87a2c45b1e46f112a638cb31d322ace7458952a48b538974c4c18bbdc4bd8e0c6bf2dc9db1e4a0a325d8b3349e2e18aab39cc7236bf4591b12af749d4ef9)))
(br 98
(k 5 7 0x9d22d271171b13a8d91646e2243e42ef12e4f9661ecb325d16f7)
(br 50
(k 7 13 0x9924e9aa9c7b8ab938fe14e29e4e7f31be43e57e5395620e7cc6c809ec3da068dadc3e636bf32cab4ebbc46dde7b88bbdcef508e751acc404ef3e8f18b8a31de80a069d92881a7532c710f1e2bf31e86404598e69cbdc73c0e6a18e733c43c5398d8a799be47891b88acdde8b)
(k 7 10 0xa7893ace4b0319663966f10f999898983358b86595663a7493a8e4a1ef35166ef4593c3bc81cd5162fc4064e819e2c74c90f4e480c9c4065f030b37796e638c75fbc64a7b23687a4e26260cd48b7b853e6af71835543c4c66ae7818a1a2de20e67ba0648e4f11247010593d94591bc5dea7)))))))))
(br 138
(br 124
(br 107
(br 69
(br 146
(k 5 7 0x3c4a1a5f1114b3ee4226d0b60d648595f4f6230925e4bcf222f4978982a5)
(k 7 12 0x25f2b11d5fa5f37089889e22fd214bd135089bd353522f390aa88cbce36d2263ec536971f44dce23e28e6e9b0631d58250d0dfe4de164ad1f44de61e6a10eaa926c89b150b97d540e24b10e79a8c8d6085fc5c5663ef378d2444436a858a4cc88c7d1373895266a0c4e5e2235f0319573388d0dfe4bca9222c518e9fd0e2e47d3f23e7f22284a34c523e9fa6de73d))
(br 83
(k 6 8 0x9787928cc79ec4445d2a3ed122768b9fe7e2dc9b3cc8445cf33f8f34b9461ed8ef107fa6cf23883cc9c710f345e4e7f07952a6d2ac1)
(br 55
(k 7 10 0x47c5d2f3cc5ba2224c9b9289ea96b326de67f1212856e0e339109959099bc4490c94fe0ce9b60c0c739fe1ff3d889339c83cb152742e4a1564dc9de69722e79a5e4be6a08f9ea4a89bce4e24b274dc92cbe16c7)
(br 125
(k 7 11 0x27c5f9467109f51cdc438f342d113c44db052a3c4c152c88982a34866f5517e5589f0c1529fe6e213113c44d8f34ed1722e26de7273fb052b3d04ee0663a7e9b13f799ce3062ea33f860c9c75c5c8bb1ca0854a8e2f3f4788f24c4fce2aca12955f90907f9ba2e790f63fcfd3f25)
(k 6 10 0x952aaa0a7a791c41c4f642d1749b049ba26a11379e85f946f1146c1a4937304a18aba6a26a11c6120c79789fb1a1225cf31112652bc491a2e39e4e25c8f85b064a53)))))
(br 127
(br 128
(k 6 10 0xa7a6e8b0a39f8a92de667592f939168f0de26d16a13ec1fca37d91d5a84aaac938a39fa6d4e52c53a6d1743)
(br 158
(k 6 9 0x4fc0fe63a1c24af88bb2e868b5c432c8b5294332e134114e459f68ec842ac2ae134b4b88bd0c9b2a462917a1a7d4610e4ba2e5bc25d623e99d7c8bd0d1711)
(k 7 12 0x243591f74d0bf4be6f4101056eb529c8b216fb908a7146fb0978f90328e6f0923e9785fd2e6e8b8885f9470910e5f85fcdca1a1d968b5084b89553a6c2fcc62fc28e6e874594f4360d541bc5fa2d4217e6f12aa71368594b26e55a8cbfa1a2d8349)))
(br 117
(k 6 9 0x10b16a2d65e1119ec262eb712e21cab4a887157277d850a1c2be8750cde1250c2135743c8c50462c950f2f0a131492d4d234387518a8755cdd16bf)
(br 82
(k 7 12 0x1438d9fc28d8acb07fa18971f67f93a9c0df275188ea767f1169b53b9c9d9e61fe2e50c8594f3b11e53c9e5e1434be3e8b2868dc5c7dcec50c2437a124063626d83274383491337494f11273a91ac10fb93c054614e42d16c10f345a844dc0626c7)
(br 77
(k 6 9 0x28279819092cd2e978851e4b393adc2d4f24f89740c4a88f1bd47275989ea5e89964fb53b9c6088fa1c1d5ce4388797c4d16538a30eb130712a8e748cca3aa1e12c7)
(br 67
(k 7 12 0x5498abf2dc8db1c2be975b850c6d8e6f29c9798e284c573897a36a0a4abf31e3e8b14697a369398a2cc975b86b46d8e17f3b2accb46cc70c59d87f12eb755996406366f8b91f0fe47d1346b1c1e68662c5c8da5e4066a4458ae7458c1117a1a2d4f1d073d2c25c4598ce7389553cafc2dcc78f8bccce2f3d8888f11a38afc38b1c9a847b1cb393b9d820bf9b845a363f55079b14ba428a19e6c732cf54309)
(k 5 7 0x28d1323649a465bafc2856e2dd7f2711a5b85fb064f17)))))))
(br 99
(br 121
(br 102
(k 7 11 0x24e8b9fc1ee1e9723c9a941859bc3ecfe3ec309f67f0613daa51e2166b0e2379ed2e3ec6f51cfc2a50e12a6f518439013daa51f1b0955192e0e735478399b480a5439a63353fc2439d2f35c38d3d139a87f17c97b5c97c4e168b)
(br 107
(k 6 11 0x45c1bd4b46ca1c264e8f03da9c8b27a235e2389494f5826f4a9475f0a722d2a438a907b84a351e1168d37d3c2351e4b88d5190906d47becf61ec2fa35173f11e3788f22e172f)
(k 7 10 0x8d9bc9922c2348f899464f446b05011c52a49c1cc6d93a3c3ee4e39e6b4f43c2434a5e42549404879ce97cc5139a9014ed1b2265192a6906f51b9c808fb438fb2cc7d9fd2a1bcfb519ee4e20f1105988cf453cc493a1e89d251a05f98a4a3c4c1a4a8ca19e260a544950947c4e16a5)))
(br 125
(br 102
(k 6 9 0x17e8f88dc9c4968280cfcf7230fe1b4694788f2831b43917171464d838c4438913319a93f4444790f1b54b9c4fcf624e9da543a8954ca6cfe2fc9b35d170b)
(k 7 11 0x48d0b1254064649c1c67a80cd5ce8709549e460849d4993f93e958584066a54a1c47a8c88a029573a6c4edce8b9374949ac050e42c98a7b1713798a03355190924af11ce1fc6f1ce2ec124f014aa94254872fc9f9358da7e4621c22cde43d045197e14645a94c19ea34bd94656438a8e3618d1628da69f8b92513e951273d91745afe16d7))
(br 128
(k 7 10 0xcd20f1d15f264878eadc4c6a64c66a23727528459d4876689ad7c8724236a663b2f09f668cd116875091d4252759c8c5197e27d2a22c8ea4f1b4388725445cd5275289388754c6c4fa2d9b17123849521ee4e45d27529231332f44d36e7)
(k 6 9 0x135236609531308d51846a8d8244da6a51329b0a30834faa49b8db34888bf8da2627d4f2fe624c64b091434d8d725e9b9f91335c73a5e9b4586bc5e0e13197a2ca48994aa9616f1))))
(br 129
(br 115
(br 102
(k 6 10 0x2a4859529f2622564a9b022c633c8e236cc66a444978ba9acc552a7262496160e24c4ea8b20d52bf)
(br 107
(k 7 10 0xc126f1113b4a6624968212e49b052a26d35236a943d2c4da6a22d1b1074d67e8dcc552a3139445161172b28284cdeaa46c8b5042354645b069224ca327231535ab93542e368b98862a2c9592afc45a125253560854ca454ced35988d32a68313)
(k 7 11 0x54cc44bd164bd012961f75746d7f0914f139a931236bf262ff54a1c3f9f628cc55988b2cc9513122d4f2f44da6a510983a360b75993f3120e59c04f2445014a8599bcff51888a8262cdd251670111654cc65e29c952a6269b)))
(br 127
(br 152
(k 7 13 0x69c443cd0cbaa8c28679ba88d84afc4c94f2f0f269c8488aa6978ab2fd4b25ea597e2ca8e9c5575d15611a4fca46b94f41a588d5fd2686226d7698bf17e97286d785a2c4256e0f64f9568b426864bda6132b725ea1a7c9645c872fca727e84adcd3a98872dca711653cbe226d0a39f897c3d4b0a797a965fd0d0b458b725da6a9)
(k 7 11 0x2366f212264592f2fd132c8da22c6d5088d28284a52956089588834e824ccd3a6c7c5b9a63a91b3790d5436a2e4fe6653489c752945869a3acb116116a32fccd30d0e8226ecb21669a3b399091729c1ae8d42d4a8ea2d8349))
(br 139
(k 7 9 0x13525f5f12a4388da345b91a735fc24539014bd3ea515226a54d05f64d446d0ea942d7e2a53ecd0d246838a4a0da7198afc62c853ed7065c3e4215f43a8dae48488a8325116858cb4be6b314f9374bd6eeb)
(k 7 13 0x1095b83ca943ca42eb1254c5d7093353f0704baadd60f29f66c3c4853e5bb5c5289b2a59a1330703caaa8b43afc3caddd72f12e09ac065e875f94e29c1e4cd4bd214d871404a7a198a9f839ae0f289a430747c265d62656636cbd6f1d1214b845a13375f827ca992cbd6e43d3709f9dc95af0b))))
(br 89
(br 128
(k 7 10 0x9f24f23212669d6474264ab75cbe4ebf07f27e3a4865e28c49d3f4da5de7071368482664e83c752f75adc5b8ab93a3623c2371d39afc9f8489f528a911d5fc9d9b17022e47099aa4e5292311f2724e2564683cfd2f25e93c3d36e7)
(br 125
(k 6 10 0x54c5c85c8479a2e85a5475a0e28c4ab4c254ce3ca36255a6eb8ba7c21dd621d232831742d9abf1362629da4ea526d46e7)
(br 121
(k 7 12 0x13112d93a2e9296acd16a84854e4a9b8789b4254606f5aa129b1363489f9be16cd4bc1c84adc4b84b64e6f2d5464bd16216a35288b27e93a8e12e7216495095944d88d8f64d9bd2b412be24c6fa5c2e4e085d7cdf2747ca09cf3f4b9252d49fc25464fc8dc448dc2d16d7)
(k 7 10 0x47c034d3cfe47cf56e09569cf53f171212d42551e1e53e998591f12a2dc93309fc85897c2e4a4aa3c25e161c495afa7e2f0714a50c4dd4e3a0f6d79191d8b89b35dce13b6bb9c46dae27dd7178390f39c98c1c8389f41e2eeb0958389522ca373a9616f1))))
(br 84
(br 127
(k 7 12 0xb728c39a9c518a3a4a7c1ec53a6cfb9991354c879f69fb199c48d37a299a80879d4e621af3326689a5f4b25f0f25297cdeda4c6168b11e4b8b5106995b883234994f83aa5cd745b4c3ece63acfb518fb32cce9689708351a7da61d4808bf31a528d0e22c88d1c63e42a7d17171315a9f65393e1fcd34c8ea0fb8098427c9728e62b512e51a9cd21f6a31ac9b11a1c53e8b6b8504a19f7013da9d9b3f)
(k 7 13 0x14ef32167993e698f327e0e3ec4c61ef3538d373a6c919ce8b8478fe4b9472d0a59cd1e3fc6c519373f22de63cc51b9c51a4c8da428ba1e8708b738e743afc4588b9f89fcd49a9599ec5e3645da69f7db5c42d164d53f1e64fdcea322e07f98cfdcea70f68588b4443d90f1b73afdf645c284fb91a2ebf80b3435e5e35d074f96e4064641e161070e292bed3ed72dc5b8fb4fb4e2eeb))
(br 79
(br 127
(k 7 10 0x11655ccc9892380cfc55996458ab42c3c75adc3f8ab4b88896546c5196558732ae8607fa093d88965461f7014ab4c2d4fb879d60f2cb458a58f6970794cbad6e41cfb85844a8c32e1e670fe12e6128cfb6bcfd8a11720cf5010734c85d0c2a3448894ace49b8b5266632f04ccdeaa9ec45a721)
(br 128
(k 6 9 0x9abad6f2f09b66845cd4d3445d70f41ce71168d93346cd32668da1e1212b4308b28d97355299b17)
(k 7 10 0x11f28257e6a1974128220c71256bf119ec5c2dd0b4c90b12eb78bc1c75846dae75c5e0e12f8ba944be2e83bae16f114e73a4222c06f9da8e2ed352821e36e78490713d24325255a7177584f62337236e70eb34e9e46e6f35246859a721098c6e6a91cfc50d160dac513f98cd6362373575859484909e2950f2348e2a369c5daefb)))
(br 74
(br 139
(k 7 15 0x6b89aa9cbf13f22cc63fa1669b5df6758fb12ed37fc8479a4e1fe759c48d9d67f21222ca36b88b7f9d68d9ec445288b11a938e73fa8c5fab2528a59ebedae22c939a6cb7fb0417455a5e73c9cd3235ae24e69a174952bc47f99a1fc8d47943116a5335f633466bed7e286ff6992719a7134d5701)
(br 149
(k 6 10 0x1e2ab19a75afc48e0248df679a9c6999ae7069c2c85b04559ce85c45f627e7f42c379162bf2753c445a95f7d81febf2739d2f53b05e648c46bcd2f39de2d7)
(k 7 10 0x4daac69c1c43de67d887bce2666a9c48ccd7da16bf1e20ff237d8879a645bee1614e379e4539f6c107f7dcfc85a2de6d7069538696b93d08d53d543d9d655a3c5ac7c53a0e9f982fb9389735d0717efb858208d24e5169716a4bd1627f077db5da6ff)))
(k 7 13 0xf310eab10e44de6a70c597923809237da16bf21642de6d71323a885264752b91a25c89b5e16061174759c91f88a5c4bcea4bd56d769bfc46e021ce870bf43c061232ce703fcd47da34d39ea5ea752873bed0142d9a7588790f55c74a187390b4c50d214b94e12e60d0d7e8d7f8a30bf62885a1bc49fa1ea08a3699111465fd0d1aff0d3538a74693f73bec1c4a0b14a4a35461c47f2354ef31f65fc2daf17))))))))
(br 142
(br 124
(br 139
(br 98
(k 6 11 0x7f12b4fa2c43a8c95a5c22daee723609f28a1dee4ba064cd0325ef7ae827a243f92e1ce8735d1627f5f519c6733108f8de8b2746b90e859c851b5c849ee45a1ebaa12da3aebb21)
(k 7 12 0x14310e5ba86f10c732c8b468b11ae559c47f51d7c6b87bcc43993343a8435e6675ac4c1afcf420699a375f43c041172f46ebe1173f25c8d9ce9b9e2c7a1853cbd1b1e240d1b80d44819e3433fa4e404f177a942347f9d6b79887d80ad417e8b2acb71e2eb9f88728c7f0eb78ade063bc31d7e4b07f43a8e362ac9c8c72cc51926d7b4b04b4c049cbc64f25))
(br 85
(br 127
(k 6 9 0x8b0ef45888963432233d84a14939114f6121fc7b8f29753903222ef45a948889ec4612c509b608a398a02b5)
(k 7 13 0x8b99b5c35e6622e26088b1516d70c538a5e131f10944d2eef17e24b136b92521231516d78f9252d50977bac18cef928b514a5aa4aef809253be132714e45822d0a872960206512f77a14c5439ae1b4c52baef52a2c3f9166b82cbbd4aa788838a14556765566e25c2c8e2859ec4612f70194a797a4e875f8bf0f243c7c5acbd6e22c52e9e8fa5e4beaa65116851013fa95ef03))
(br 67
(br 83
(k 6 10 0x731fc149778ff1b40d3a632363f9b47f92f4e5ee2aaf18d82feab2f39e068b1030db1b3f8d74bc97a72f71ce77c6c97c0d16a5)
(br 69
(k 7 13 0x17e6b9ee52d038f95b77d1c3ad1b77877c451b7b884d0d1b1de7b63c8c3beba4ce2632cbf8193326640eba659a8d7136c7075c44f75990163bbd0a32c89b5cc713342aba78bbd4a4cd136295d5a53340e4b2f1392971191a261ee668194b202f71673317f03978ef24abf8db9c88a86266a5d0ca1abe7bb2d0a25e9b207432067bb2d4aff)
(br 132
(k 7 11 0xa51ee7fa0e1d6b37799685236a19112844dd8ec1528a341d1b2367f87f839de7340cca1eeef1de6bac4598ff65b043fcaa2ca850b5523e52d337f8b39389dbbe364ed2113b4f5966ba860e214a8885aaa7a591c622c51dead9ae81893afd3d1965f93e1ce8559d2e2210ab331d8325)
(br 146
(k 7 9 0x13ab74e46296e77ccc758c72ce032710177c6c8fa4e738c72de5f0303bd8f13998639673b26e4e41c8fabeb724ee713b26d672f818f1306366f139758ef25c3be26c7998bf182b331e4e39c63cbc97d0c97adc978635fc9e060c7af87f77da49cc9e367d)
(k 7 10 0xc740c52dee81a4e8d877bdd0318e5b9df1baaa141eecb4b8b33f9434bd1b63a947fa4e7ba36c51ae46eaa62a022cca32768db1cca7f87f8ff9e8cb3beaa8509b3bd0a4b90163a944d83dbdd3e4e8d74bb14fb33)))))
(br 157
(br 79
(k 6 11 0x294d71627b91b20e8d9e4f75291b17f033dd8a7d1461af03588e735de2809331af0388c9441cf742842a84b1aa94b2fc81ac64a2fcf762c2425e7b9fd4aa71463e9073c9033dd4eb5)
(k 7 11 0x2cdae35d2e5f87d6381fdde7325d4e2ccd72fca701f4bfb4c9d0392b1e5e7b17e5383fbdc7b92eef2fc77a9cda12eef12e3fb5cbf598a722658bbc40d4ed7206bf31a4c7797e6396612eb3206a728dae2cca35285398c4b946b322684b1d36e7))
(br 166
(k 7 12 0x27ce713ab70e6788e731cb781a4f2f23608f98d3ab78189393afca31ae26d8e3dcef14697b5d2631cef3dc519eed72aa92cbd3e0d67b903589f43dc256e20651a6c8187b51b5dce1095b9acf728dfe850d73fcde0f7428f74bacc7b8e78186bbdc9d25ca29f10a4e98cfa1cf0345b141a44f9464229c9f2dce781873b061225677d54c10b7909467bcc5feb5)
(k 7 11 0x1166f0b5539d62fca77f8a7494c56b873accc74d9ec5a8839ce97c6ceb16a73c0c3c90ac74d88b21499a7e81c947b87b81b15ae9f08525e1216f272227fccc88c2413f25639252d56f4b3c83e903928eb203035a92eb712599a36a7898a718e818856ba7c639d64947d819033adaeb7588ff40ca70759cc9740eaa62c24848e781a4e2068b6bc957e63))))))
(br 128
(br 89
(br 154
(k 6 9 0xef1465fc9c21e66f714b3c8a5a14a59550e39d17518439d685127759557f25087738a521e2e3ac81a1ddf431ce639ee2069b3ad3224a1ee66552150e16f0314a43bdd562ae2f2f)
(k 7 13 0x3349b20e10aeb5f8970ef41e7627e2e50d5685669142ad17668388a2ef43863c2c8b9fc5059a7b8f73ac75a2cc72128b9fc93aae7aef5283dd1e3dd3eeb20e4f54177b356a6d11742881b1d4145d4a10a9f1ee8389f1bddecd0792660e73a6d6b491a64de128b891ccc3de470945d0a41c69bbd6b21))
(br 99
(k 7 10 0x2427ba64516427d12308f3dbbe9a27c92c2cc612f0b256a187385a7e2ecd1353c87b9787b66827c7b48e4285a682073148e6a794ca6c1ee429286b9a852e07350fa50c8cca26e0f67d91c84459b50a870fe9790e2a32f4c90b8b94123cefc2897a368b20e8da5ea6a9c52d2f81a36a2a6493c5e924244de5e91a64a18d648d0e7b89b1ee9906b26e668797d7c97903a1c5e6aa5)
(br 79
(k 7 12 0x26c7d3343ad7e7ba14668eba1a0eb51d625f033dd17428a725e334858dc5d4a1e441d2f81a6c7b9de83bad6b49085aad9a45c3e91eef43833636819eeef1decb528f733422ecda1aacd35a9b440cf734d4f424f69f9097594b48d3b11648d3784a1c42dfe779eeab45d0a2069b1328bc6c77a2f43133075ac844ec87739de14b334fe2e14aef15f4394b1739e0621c43c45ee2dc4391eef0ab97bddd735)
(br 119
(k 7 11 0x1430855b8eb40d9687334bf123428b729e3683825c8575adc91a9caba1c8450d2e0859192e52a1d964d54e0f643a15355f87ba94a1a1d568b10a1ee970a53ea1d9620e336366f0fa4ccf70ff1b22d1ea525ea1cd54e5f83dceb97a3c25dd65288543d0d566d)
(k 6 10 0x970a53faac499561567f5292f10f439aa9c43a6abf25e8594d21cab34dee7f88710e21d56f713625e875392f5fb9e0621ca52350b34c52c245597e69a143dd4a17e65c0cf743cd62e8b)))))
(br 120
(br 144
(k 6 9 0xef1df1312327cab5ac3c899274bc2cceba39333ae5eef818a1bbe175510342c8196e3ae171742846c3c4d96f0342d6b31)
(br 54
(k 6 10 0x1de81a2c50e0625f03698c785a9450d173be1e8592f3de06b522217eb30cda1b1c33636ef85828e875b9df1b2974314ba1843adcd30a731cab529d6ef97d760755)
(br 174
(k 7 11 0x2fce759851a962e7789b146a563c2c4682ad363faccc70bf3f956ef92c3c779ee3bcf73291f14a75bbe5e3be8628697a9445ce751a5e7bad6621de8717e69c5c69936e7126439164fb5c59adc29cd739d365b9de22c5b92f3da6c930ef7596687329644f94e638b77586b9fd4608b38b5d7e13a7f166ef669164b03)
(k 6 8 0x14387a16b309b87a16c724b1723e19685988c735ce70a7559cf4322e73b4c4d9d68996243ade4b03))))
(br 132
(br 119
(br 144
(k 7 11 0x12e1e56675d0c8bc1c628b53148227e75ab655cd4879568520e45d6655ad4a8b14b33d20e4ad2e7592b819112074d206eb1a675a0707a394d196699d7077f84fceb25e86998585982ca152e75c4475d0d5755)
(k 7 14 0x21c733aca550830a959a588a103d8cb3b50bde0e12b75afc9382add64294a599dbde222fc21c4fcedef0762859c44b192d745296a0498659fd03439573b7bc44b1049e868d9cd7e0f73b7b873b1cbf66a86aa6d066a84b1aa8712c67a33421ccd50d0481956a0ac6861c64a46ceb236871d616eeb3192740d0e3ad56b10c59d90e214735995f59c39d1dd6bf0ab9bbde2335))
(br 129
(k 6 8 0x143243071ee3044c957117f943182cb8f9290c74187b9654f3b4860f5523e4ee0e2865fa97110715fb05cf25)
(k 7 11 0x5054a60d0c9ec8429516518ab4b8ab888a0d0d078b83152f1118b0790a7c9093748c52a1e9b90f18a91cde429f087264ab9e93518a35e6aab9bacc9ba76c7888c52cc14260a34b79db1e0ef70ab5f9ee6b93d7fa2e35d1f41c9d86d8b90f9091722ed79acf488c953e13b9ea7c8745c95a3e4f62e5f055cfd1721f359e9c40ff074b8ab6b87f5b85b9cd7f3710f8888760c9566eb)))
(br 119
(br 146
(k 5 9 0x49c5fc3c24eeb5fa2616675d441a6459f54a2add64eceb16eab59d765f03)
(k 7 12 0x4d487a36a2a9414ab37b8ab45a141d65fa27030a553bde6a1325897eeb0992ae5e5fc9c2cc7d43842bad7f030369f676f7ae8214a28705398e654395626cc74c9064249c4997f0314da78eb34c5fc0cf7ae9f490855a5dd68d94d21cab7b8ab21d2f12f2b81a2c576464b93b83889c0c22d56f752a9cb3550f721e6a1327d0973e9164ca1e42c5))
(br 129
(k 7 14 0x22c6b97e0cb5d1b52117f5b2f8ff418bf6594e04fa9def3b19621d4f2f83810ee79aa2c2ada63fd6e6d89d5408b2a9a6a75290a21469a94da53d0f9a87f9ee978f714f2f9a9943e8872ad168510e4ca5e305fe3fc53cbda60ab2665ed37ba96bb3109f838bf52e1e1168720e9f156b797945296336a25450f3519a5f87b09f4d9445f99a63af845b346bafc4dcbd3252c459fc9b43d75cf25)
(k 7 11 0xfe698ab6283ae7b3326275a649ea62a72aa4cd8b214f88526ec515624c628e738a1cab45869b5d3335598aea349d95d52b4cb727a29d5d98cd58ef70a5316661374489ba56990beab4ba0ec50d3aaa2e42ff)))))))
(br 146
(br 124
(br 132
(br 88
(k 7 11 0x85254ab10ad7081a1c73328479cc6ba5cea42de425c4bb5c216734792ec73a8639cc81a2cfa4118e12ee735c85b1c25d8e413a873a2cc711620c0cfa0c6d71ce5b89f6b8e50a26c63c2cb70d74d96e8586357e4f5d0d7af947439576d3ccc440d1622c4fc0c558ea91a5d361ce77a2ca31468529e39d3f0323e3a8ab42a5d0e13e8531c4fa8c438f22ad0b4ad0a976b8c708757dae9f04bd7dae93afce671)
(br 96
(k 7 11 0x1273db9c24e77b9cde39cc73d9273b0b3779ce1cea36b8a3639d46390b48dae738e77784b926715f98c24ebf23e1ce4ec70c72ce9e2cce665bbe7609731c8b388c72cddf4f2364773863a967f2fe46870eb10e9749ddeab)
(br 56
(k 7 12 0x45b5cb724e971f69f117131f693afc9f97e21cab4fa8c1ce97999d621d8e27c4380f53e9755bbc4393ee710e3cade968987d2bb1f0ababb14459462dc9f1ae6321d2f5f5fc444b87921d6649dce538a6c0c872ac7f15f10ec51e84daac91a1d0a975b84bccd270fe4b8f3458874fd2c9fc4dae44c876389fb5c43b1ce727d4649c4586bd7d2e6313e498c54bcec45aac2769762a1d7f61)
(br 136
(k 7 11 0xb749cef9bd8483d5441cef3992e3ad0b3d043aadde738855bd2c39e063bce64b90a49cb73bec21df354eed3131d6399031aeeb428d72425fc0c599619097f273f9462744fa152e690a1d74ea4847796f4b107a58639d6efc8d543bcb7a5da4b239cb70e72de96aac4cafaaaaeafe620ec77bacbf0ef35cc73a906c279)
(k 7 12 0x2dca731c4598f1312ebf2265198e75097a98c79388b27e96116fb49d7e0e6c727d46791de42c4592ef36b98e13f3b10749d1e9f95577bccf208b25e8ef34ed4d2c29a8538f789a6a5428c79a16976b93b639d44b8ef2dd6a6916e1af53558d741d271af3f28eef798bf3bcc79d9e48321)))))
(br 107
(br 129
(k 7 10 0x10a9097e4384e9f6beb707d9f845afe2257e26e717e2c4bfafc2c379137393f1463e8febf49837d7c279213fd3c5485494c7da1afd0e1fd3f0fa7d9469d1214da16794fcec53946146850fba1a16794f89f13f519fc398febf498671f7432dd0e3145057f0b19c9f98aa324227d1f5fd0d1717)
(br 133
(k 6 9 0x6f2aea084793f177da9617e8b14a7912e75121504967d96b1c4797e45c9688bac3f92e6389b0de973c9212c53a1624a97f3918e4b8973c97f5d60839ac41ccf247d2c39cbca4afe5b27)
(br 139
(k 6 8 0x2a42fde217ef1628930fa9f54a2c90a721f68754b1c27e4227e7e22c9fa72a36289d2156eeb0a728cab4a8b718ca32ad1e2fceb3ec759567d99d2727)
(k 7 10 0x75c8d2f18e47dd72114a22c4b9169f3ea4297ccc4ecab3ce425fa5f270c514b37a6d2e27d4627c2427d4fa6d8e3ec932964dadc9d8f61fc9713a3c9bd3627ea331df6f393c1c4cd3f3183ca7e970715f9568b6289fa4c639d645a1d525b8398f75f09d4fe56f30a32149d9caae4f13))))
(br 117
(br 91
(k 6 10 0x77a5e7d24e4be068dd3425cf25aaac25c7f16673448fa25ce23c82288f5acc4629f4b2445313c50b17)
(k 7 10 0x10b09f10f27888978584f9e48898278a543c66e4ba1e2e11f4392f111214b87d4fc5d9624f111114bc2c22d0e14a7922d2f130792c6a9a1ca61fe5e10ac125a7947c5d56ef24e1f52e0fb4ad1c9749cf61163ed1d3b4f845c0c81cdc18d3b27559130f154c0d370c62a62281c7c89bbc318c5599f63ec9d0ebf))
(br 137
(br 62
(k 6 10 0x9395225d1b22c8dd55dea709d818875488bcfd1b18b0345afc49ce645c4ed7e064badc26cb7a9a4611f4bd0e9b3bd0b9d8b742e2e46d213c5e6c7)
(k 7 14 0x2dcef14618cef8d8752158e8f0ef49d2e8194618cc72a6b228cc716f03b68559969728cde46d032a463bbd171f2361eccb2ad2e5187145b1447d6e5397e2068dafca75492f11fa5a36536392f47c62afd173118e2c8c747881adcc78f8b76288fa7eb727e93a9cc798a6c4b92726c4b916ef539234ec939e2f345d8ea5))
(br 82
(br 147
(k 6 8 0x8ba5c4391b0dee751841e0278bbcfeb31173988b9e52e4f4953fa9c4d88525d6245cf31ec6f519174b51b2768bb050e0e62dcec0fb079d9ed0b26e5ec7)
(k 7 10 0x81a6dce8b11b839ce0fb2ae072f539fc88a5c85a0e73a8c29679236873f92f20697a1d361621d5472d85b1c27ca7818a739d1b3f94b10799cf52e23696c2cc513f0739d4652d2f216a30798183fd2c44cbe5b110efa58ef97bc49790b81ac44b9464d90343b058f3b))
(k 7 12 0x1534be06b71469788dacc9f3f89f98c4fcec27edb2f81c1c41e7e8d94f1473f4be06e72421ed4629e8fc0d0e40e5ec70399d65e7992e23d0e4bcf32adde445ce2ad0310a3cacd6e25e9fbec9f93f3bcc67d538b714690a5e7b1033ea1d8f27))))))
(br 132
(br 115
(br 154
(k 7 10 0x18c870bf7d8af9ec9f6b9293cc87599c46692e31c9f13e595286b90f43ccd67112ea6393e53c4f9044fa0e073129e57dae4397e77b0413e45a9cb33c89f518ad96627cb3a59e459a8c7d966954d887a067da7c91acd0f01)
(br 74
(k 7 10 0x809629b49c9f88726d3f938609fcd326eba3ec3d9c59ac722229d821ecd38f84051145a94c14784ba4f6109fa6c04c112e45ac49388ba5c4566ef162808fb2cc4fec2d7166b13065218213677d356737043acc97a5d0e2303)
(k 7 12 0x19ac7182a6a265359b030b14d814658cee9e5facc266222cd3f9490114ab19da7e0621e8389b116a508b59a1e965fc44438fa59c041d52e598b381ac45f90343b05de26475182589f460911669658f5d)))
(br 121
(br 99
(k 7 11 0x3341f48a970fa4399ab30fea515d4d67a5183890f77c4477a4f014a8710fe778e2590e2950c21149538cd59a1fc3fc9cbbbbe427b0cd3d8cd5991328c45b354a4ac528fa6b9ec3bd0f3d9cd2f0b09741916908971cd2ab1)
(k 7 11 0x27ed7053d0d2e26e0e12f112c4939274ba0e4d67f216ba548789e946669fc952c45192e27f4d3fc860e41c28c953fa6b4f0cd38a4258cfdaeb31561fc8b5387b11e951967f83845a9d4a222592c4b51369513642cb2b70b52caac20f11484b2cb4b843a2c15e6e095a995e4e1ee0e7f0cd5aa5d66ef))
(br 133
(k 7 13 0xa3afc17e4ba1e9914f51cc2ab75b5c5f8c1156eb6ba54879f611eab17ed70ab25e1e1eca5a65af2175a7c2661e2fdf60f30f132bf21e265af2175acc1d73749d7e26e996bc0c4a9321ae4d94b5d10f1835fae9cc306764cc9c1ee764cb35f6c708f22d8e2ad2929657296990cd638cd4b897254cd39ddd6612ab32fc4a97e9709539b1d820ae4ba549b890985114baac90adc4f956445324447b4bafdd6ef)
(br 145
(k 5 8 0x35c7593135cfb21f019aa7c8397e7dacc5f99a10e4f9622549f21d7f5d13f3db35f6c7)
(br 119
(k 7 10 0xb33accb27675996930cb4b9d6b716e43d274ac75c4e8e5a4eb41c484bf63dde767b0ab879d63acb70eb0b29765a1e962acb7156eb16e55a5cc789d4c8198e22cb325d2631c975b8c112a972cd56b125612f4b4852b6987f0b355a147325c55d2e1e099a3c3c90a971f27707758b33ac3e94a599d61d73b83d2c9dc86069f)
(k 6 9 0x17e6ba0e951ae5fc0c5faccc70c78fa1e40e0e28f0f41d6643d0731d4a9f0ab87a0e2a6ab6b9075b91f0b790c1c55935a3c3d3eeb))))))
(br 128
(br 102
(br 84
(k 5 8 0x48d0b13e31e4631e16630bf31d07818fb3be468745c21c7b7781f4619f9ed8ef3)
(k 7 11 0xef2cc9f22e778bf0f39fa5d663cd0b1e67b63843e168ba147d4f914838553be9a0d23dbbc978f6c779883acc1ede6c785c848b8f342d8e3bd1e14b1722e93a16bf24679a16c77d91718e83a6c91a2e63d0c348ab3c85755937c1de68bc9c4f98e3ad274ed7e1be0f0b2369d93b85890a7f072b32718f1b7990b22d1b8bbbd6695))
(br 117
(k 7 10 0x21cb7818b393afc2ad7e2aca5a5e994fc3c97c1c27c41d6687a597e52cbf2ae5eef1354f96e4d4a95f8871f5df231662ce0e2ad074f92f2cc9f5b84f9533123c4cacd7e2a4ab2fc484f255c974a8995facddf0b)
(k 7 10 0x73c0cc70c7979ce21d2f166fb87cd49194697aa441de72118211f075488f7792f12ae71314cc2d8e4bc8389777bcc2dd07909464ac2c9a90e5192ae759c9c52ca5bee1e28c4ccbd3b818479f6c72ce4e206599fc73a8c970c77d87f18e7959c9d2aa5)))
(br 120
(br 136
(br 102
(k 7 12 0x31ceb40c1ed8f432069b166638a731cb313a453f8d739cc74dd7463966938c727d372114a758f63184b966538de544f64f9644f9e4fe09f39e067912327c7b638e727ca19ee06594d845246439e681d94e295)
(br 82
(k 6 9 0xef0fe6998e1e5df4b0d34f98e77cbc35d4526cef4588996845b1caa13e738c7979fca9a069b3bcf295)
(k 7 10 0x12f1669512e1f60e59c84639de81862c0d363bc5397e206779ed2ea93ec4c255218391712e59c8439d2e39d6703a2897062c860669a7c5897e90acc799034390725d3ea93eb5c22c6b97e9517e5baa42a6964ed1790a7caa35c4fc5c77a2e97c0e8a45c21d965fbbc49acc2fcf62fd0ea90ef2293d4bc148e2bf548a934c9da2eef90a7cfaeb)))
(br 129
(br 115
(k 7 10 0x7928d2f988a0a5f3189a6c97a761e4316268b0d6c713b45cf2b3a48b34aa9422e2e116711e69220e59d2d132c83c916b31ec49cd359d149da2ea54ab5c4d9de4c543112bf14ac735e9214d77a9c77a7cb22527b1ac4a4f652b5d2acd)
(k 7 14 0xd716eeb294cd0a93e8a721c9da4ca322c43926b36b851b5cb77594a0894a98e7f66d04988fa31cab669d62acc752cbc24ccd5989512e498a725cded352ac4358a32f8d35992f2a4b7758c52764ee5ed3528ab3ad9a9f))
(br 135
(k 7 10 0x2944f9aeeb0a77798f134c41316bd0d660fa438f69b6383dacddecd1de59893a9449cf6cd0f21ee5e4aa6d8e136b36bb9c458a7548a533566294cd63bcc9384bd279897c4868273962b325ea56b8ab25e9f758c71672723675bbd9b17)
(k 7 12 0x11249d66cd1270de4fb4d2aa50a9a08ab97897b4d3eeb19a13669a951307b4fb5c25abd9ed36cd6391309559b35de1a6a535c66bbdce1416ba7ea911e439ae35d2e2929087da9c9cfeb31275288f1ec908f67f132a96b87b0f72766b1de6146639a6a5054a8e3613ea96389369b5ccd1a6505665b92f2a44abbcb74fbae2f07))))
(br 129
(br 102
(k 6 8 0x97c1c21e2ec722ed72fc8ba0e49c97a1d7e43cbf27daeeb0d731cf61fc1fd3e4d9e41fdae8b52a0ee7)
(k 7 11 0x90cec3e9672f39c2c5ce39e5f310d3738b377883a7c5998a29d073ebbc69a6ae7a5862da531254738fe39d076989941ddf5d97a944c4c59a92a305072944ed4e738975b9f4c577c4c8b97e4f89508b5989560afd1373b5c5b9ae878b32ac87226b77790f41ca0c5c8793b83d2d3e2ac9f24f0b059a664eb75f859a1cab22e3bd5183a7c5589943afc5993e1328754ade5eeb))
(br 119
(k 6 8 0x12b0734c42e96c7246839a629452a3d8e90c4c25cb34d87944cb15294b059a5536f325e58cee0f271565f889a42ab2fd2e2ac995b85923c4844fcbd965b9f41e54a10f3d4bd213eace0eeb)
(br 121
(k 7 11 0xe71ae35d162424bb5d533314e0a6cb6569741dae0fe47c1c669ae975489719a7f08f4b8ff2d29690897669e567271662ce4e12eb366c3c42d27079a5a4e7f5290f29e47d148595225c7b2cce2950529e4438f6719687b0f2b3939fd9a2a32719aae9520decd4acb4b7c85aec7)
(k 7 11 0x5b9a6a90a3a5e873e932b30fa4ca7c34e5b1719a6b8a535c73b358e18eb341c45d8283b5e422973518f5d13e63a6c6383d90ec7b1b3452a42304a52c6cd4a9522630b63b5e1e45c8b84dc3c8f1fd2a21d52d71354a8875988754afc4d68e1334787869cbdae83897b4d0f26a549a7218ba7dd6fb))))))))
(br 102
(br 128
(br 162
(k 7 11 0x11ea9282ef44d8ef31565993e4bd275f859cbcf363c4477819e5e8da2cfb5f846c989672f3a9312cde74124efb63c2c7b92e2a44a9bd4e2a44aa24975f842a5c3fa953e2a50b27c85a244594385a5c22cfe85a958e55d2b17e24e7f7b9df530fb57cba55cbc6391b5fc2c959de85a7c54d056717)
(br 150
(k 7 11 0x10b3eb1c5f9de3cd0b63a2c1ec9f6394e1437990785b1cd615277bfc1de549ec6963bcd1e3cd3b49c79a2c939e63ce170959a5441cf75992326684acdde5258e42ca7246ef24685845d0de6c70799e612b34aa943d93b4f8549ec9f18dfe27d5641c9727c4eddf0b0de4787f21697779277bbcd66b5)
(k 7 11 0x22e77d343cd8e7789b3bd1631df76507f1fe8baa453bbd1e45c4f90ec71fe25d078ba46a7a1848d4e2a5275f8f3639ec21d7eeb7d92318e7b845c6ddef31de3be129da4f1759a54838459527b0fa9f91a2e2769f1ee77bcc4fc5d663fd2f3cc97a871755ad413e7f8b884c1cf70ff1759849cc643c8c424fef3095c25273fc5d8e1171722e91d0c4251b79b1c8bacddea5)))
(br 132
(br 154
(k 7 11 0xce4baccc777c2c7bc8c40dce39ddf1b0956b84128450bdd6677850516479842567f36a858ef31ae639ee21f1114a5f91b59bbe2e222f7236ef738308da25d214ab5c4b8411c4f62854ac721e43ea6a0acde73d14e5f98e2153e41888a7cda2fc8b2cc91943859cec77d83d9ce4ed174f9fc3d9c448cf64f9ce39ce3437b86b9eeb307f508d71fcea56cf245d4338b1de731)
(k 7 11 0x31c9512a7149c4592aff0d74a84a96ad73dd075992121638a5425616a563bcc859e621721aabbc1369f10735c3d8e2f779acd0a1e6b31fe79c856a27c2a6f345deeb313618454473bce2e6d3fb1d4a3cd111fe8b9ce45e9a714a907162a52fc8dacc5fbfc8d97e2958ee714a2428529495242b559bcddf3d))
(br 136
(br 154
(br 123
(k 7 10 0x6393e9915673a6e89a2c2966ea718e4dc7159bec164f61f71f4bd173f822a2c53a54c70b5a550e4bd263dacce33d18e4f94f4595b44e2e1673720c45926717d85507b22c8a71081a1e5e73a2e4f89f559b54f31)
(k 7 8 0x6bbac6b836a9c418a736a2dcf311ce46ca92cc25e668da2dae1cca794f73d349ba9eb323687cc58ef3236738c787845a9cb0b1d4a2675146c4aa6ec75984aa1c388594ab5dd640c9b94f0f17e638a939d1753c6e62fb))
(br 162
(k 7 10 0x47c79845a5ceb7f8c77dc842fcd77583ccdd67031f67f8598a7919fcf307b29646fb6387ba5cb318e2cca57b9d67f2a62f3d07f7b859bcd524dd4f14e38bdc8bbed8e0be4bce73892f27d4f4349c73c2c5f93e73aa60731)
(k 7 12 0xa92cc44d3145b1c798eb7f8f3638d739cff29e569508b7fa2e14f45bcc3ccf33163a941c58e4d8738f64f96414eff3ec872caa463a6c95a2ea991731dce711e67f8839f67f6380b27b53bfcfb54937654a8f33ed1704c9f627d4f4345deec726d4b3d)))
(k 7 10 0x50e2f031667798e98c2c49cef8783d93eb531cef83cf441de68b86bbcd365164e41d1777877a7e45d16bf11f4bcef458219fc9722cfb9fb1e172122e639de2cc79b1c3be46a745e0e4dce71d6ef08fcfd31b1b1c2557e778954c58f4145e172d))))
(br 98
(br 124
(br 158
(br 132
(k 7 12 0xff35c3bcd7888f341c79b5e63131fe3bcff3de7635cef3dcff55c844b8fb3ac2debea3aa74b0a37faa6cb438851ee7f196979d88525c38d0c22dee4292f1155c7c7b9d61c4a11d7374292b2ac5286d1167943b2c77bad2f170e277a0e2acef2cde727)
(k 7 10 0x3dcfa4ce46cb065bfcd73ec843fcd79993b266ff26645b5def110559b45598e663cceb09d5bbdc1de875b907276f7659ae973e865a8299a1cf30a5a1dde295ee6baad17130d79f82ad2f133fc44d16d7998ab32c659f488a94ff7b836aac6b8fb219389caac55b5cb716ecb2622dccb3ec85d717))
(k 7 11 0x3dd1b1d66bc842fdd62428b6bc2c22cf75288b116f76bc441566d93a66088a95eeab11b43afc99b5d16262b75ac4c7990e2ac9d9cc8d8b393a1d7e24743262f31132c8e3117b83990ea110f2101047139a1e36939277bc45de26e2f93e55c8438c4422dee51bcdaf09))
(br 132
(br 154
(k 7 11 0x1d6bf1d679b5c8bbdc5596e45d0b6b90b5fc0c5b8873ad7e21d1715654d0f1110ef37bacc2cca58787b6b93145c9ba2e98c45ee9f2825051b5994a758792fe1621de63dcbf032dee93d6cb238a1c4fa161b438a150eb3059438597ba9622ef)
(k 7 12 0x872362ef71aef30a325e2e909177ba7c45dee21ca310ef779acc5f90e2fe8221d4244cbf1568ba8e9daa6f78884ed2f1142c4ba0e75a3642ef088a94f308765bae2e20f2114b172222943595697097999a66d8b859184cb1970790bfd3e14175c5c445eef3598b09fe79a527124e14a759fc8b14a978b9e7411d67fa53210ab3f873215663dcd38385590e6d07d3088745d3b2acb3214bc45df3d))
(br 120
(k 7 10 0x43c77c4c83a27211de2569f09f3eaa5af111134acef888a9242b30699bd4a75bbe0e2a452acc529d6ef0ab2fdd68b858bf15645a1c83bac27e0ed710b3dd163dd6607f1bcc2a33dd3e44cf736a962f2d)
(k 7 12 0xff1ae41dff210de898972a5fe3dde7171162dcbf3e88bb4c8b8bf3ea5dfe22d131568bbdd4aef04fb5df64b5fe3dc0b2a57bc4c8d9e6d71ee69bfc439ae4cca334dfea98b84589f6bbdc1324120e7d4fbfe420594bbdc6983dadcab7bc4c0973ec85a6ff77cf422dee3ccfb4d844dcf0309789bbc7788bc4d161fd664ed3ef75284f952fb1524cc52bed3ef72264dcfb7bc0daf35))))
(br 132
(k 7 12 0x3cdae73a5483a7c73acc2dd1a799ceef26260be47f84fc8513778a73bc9f2ce1e0c18bbbda63cc7cc1c4593e959f2ff1e689bbe96730f72aa9ebccff27aef1f242dfe778f93bcb3799a6428092110b1ecb2951e673a16b33e45986f65956ef608f32164ac5c8bac280a7c3cea673a16b31ce7ba26ef38a5c80982203355983fcef3987b6bb042acf359c052a3ddf327)
(k 7 10 0x39c12eb75496677bcc8d8ab878839de73ace4e2a6269b08f2dc9f296ef85bac9890f14e5bc4cfa50cf39594513e54cc4799524f9f6422428f2427d77bfc28e0e147314064e1cd0730432e427b8cb51cc4a1851c1e624852f3dcfb017f8c11fe5b9177bcc48dc05d6f9)))))))))
(br 102
(br 121
(br 89
(br 119
(br 132
(k 7 11 0xe3251364bbd4a51ea25eb60c29391cfea11419e845d364a4944124a8d83dc948593c04a127a41e4a71b296126a96a4ea11c69e95095929274289538927203414792d484506961c4754d9415dc9c348e240c952eb5)
(k 7 11 0x24ac703ea44af92220a54a1a088109b408c725c672452b4107b4092258d264a42c549427b0fab198c3c5947b92a161074ac944bd764bad64207b9dc9517938af9ec23d5250892c9c21cdb3d4ad063701))
(br 99
(br 84
(k 6 9 0xfb30ca48c382a853107b21e479c6222c447a7e7182c94455f68b8c34c461d261e2047d0811ee930f92bd41867b24a9321e5e10b9799c61cb493cfcf73f883c951704b9f94193bed1f01)
(br 133
(k 6 9 0x12505f4952ef5043e0b5d9289897c43ebb257aa4492a02a50718a937829ea4b602a1212485114264a06f93c944b527afa5e9fd16020f63fd056121480c949fce5ea95)
(br 63
(k 6 10 0x105494f522a23c8980a941ef1780a2a247011868124671848839ecc3889150e3091ef119a915405114264e9512780a0a1f6718a92312b2b9c612a1)
(k 7 10 0x494a11153d692244a592847a960224c80a94404dea110e13c78a025f3d94d49484a02a3214de952ac9c8088b98695888958490922278c3e4a11684a562a1f70112b0922280d14589014452b252921bd422ec47c6c37cfc47c252b15938f124b1120a84a866a71))))
(br 107
(k 7 10 0x12742ca12a4979375263e292b537a6c21e3e2f838a6c4a9430b37909153019fa2c42e3e41c2d4b192c144d9074290738c267e972121dc5f1015aa127b9387b20a80cbc9296b1f4d897c0552a32224fe0224e38cfe12f721242e963c47a87d92c148bc041ed4228c9b1ed6b099f8426825b14137911424ae9b24a4954180925888a1256127b24a4962a8086f57d4b7aa130b9391114215c7b4ac25ee7f)
(br 123
(k 6 8 0x43c4d47f4ac442927fa783bc7d870513526a428e27f50843a4e49ce245d2b49cff3d4ac2445e5e0e25294b25a715ac9ca94791116a2154a25695a2c5cff01)
(k 7 12 0x8aa5444478ad54130d2b3d22b3112a2564e58e0a1f4958882d5564dd8de32509b42d174d4be26a93d052a505351773f9285d254b52c4c3a4bd4102b54aa6256c9ea55ea92c24524e20b52c4e252c9c3f890c165e9b21e414e2a9928a92924964278a2284c9d2a16a7b276a5a8c49d2abb8089524f0120249d2b091274ac94495099d89fa543aad5094dd4c92ac48a93f25536c309fcb60292c2d2f07)))))
(br 99
(br 84
(k 7 10 0x1ed1e2943ee1e479ed2b25090bec43c8f88c952a45cc30e72351efb50c5458846ea2713d8c31874950c142363da1c29942939783da4c8b986973f81f4f725778528b72f22e6914afb0fa184839f4b2861afc6e4a22a82cfdf67b47c0422e9328e2a3d917216ef43c1ecfa61cfd2e25d151259fa028aa1e7b0f69887b8abed1ef5)
(k 7 11 0x4041fe221fe02950de4ba844d66226b25789095092a1b47f80a3c1c51a235124447dcd447c9d2a4d5150fe77c047887f8887f3be0295528a54d4528a596c04778fe2251af50ff0521e0e33549cde1bc424e68d47880d3539116379c49ea2e97a0e4264e993fc5542bb10547847c94fa1ec44d0f0e246c5d1e977a90521e77bd542b1))
(br 93
(br 119
(k 6 9 0xb107f92a6c28292a052e52a54528939ed319aa844d9095052e22687a12975881ee5b1307b96c3c25b1346c53d2b273dc2542f50a0a052548446c5d2e046cc62e8dbd54246d174954b01)
(k 7 11 0x142e72121094fd1e8d13f849fc9b8384bc25fe41c12726e7efb33c551121e48c9fc1cff0973a544b89288d80a051e4d5010e239c97a48978087140517153d5422942be8d8a88d83a3c5190e13278a24a53fb9c212c322280c9c445873538879424fe2927aa02b546a5d2b17))
(br 85
(br 74
(k 7 11 0xab271ea45e2a43aa4165361ea849e2889c62e223253d55242461c5c7a88f80aa5fe970718a8a99f89f94a1c4b58ac9c3ec8b2d62aa95191124a9ac249fa6c80a225aaa50b4bb5c889094450193952f7)
(k 7 11 0x21e204a5808f5405151ee8b38836cd4a5404f5085b5d171550c5c455ae1ecf710e22daf1550896a42283178a85ac8497a9a19683159fa3c4592e23ca522a8b16a979fb5c82bde0222f2d11eff22e8ab5deaa9))
(k 7 12 0x8d4d5162123ee7e426562262f27213354a88912f1f64492e3fcfcf64ca5536b52023d48392e52c0546a91ea8092e58942038a3d2e58880a254a29543174590908f8bc45010fe41d1e45d150e30927e21487c96132108f8bc052eb54a87f087a862a7ba1c9f8f5878f741c90a22ff43c889c52a21f051012ec54f550a5d52c3)))))
(br 131
(br 89
(br 133
(k 6 9 0x7f0deeb11710a67809015192575a7c8692a1c496a5490c95d609b49d6b3f80a5c26e6f4bd3f809511153890d4acfdf6c716a12eb58e9172d61a1594eeae33c6c94a76c73ae4aef)
(br 139
(k 6 11 0x8f101a88438a8ced3f015d9f629495759fc1be7e2129f5d9f62453709f48c944792e7111e4fa55d71908711b43a3df612a92a3dd6a916a4293d4749f1624f99e3611b4250a9f5d84fc95d6ef)
(br 145
(k 7 11 0x12aa725c187014b52a928fb828fb868950f28dc95de8712e24a7d91926d874924aef438afc04f71eeef4fa141370f6b8939530f539274ccf71522a52a2bf014dc3d8e12aa716a92a130124efb1f6f73f85263646577013dd3e13e2949563ccc52846d279dd84c74aa9c87896a669b4ed8e0955393e7319cc78dc95de7b)
(br 97
(k 6 9 0x1d72f089809d7191254352212f255490a52863beceb4ac444b91e2030f25c8694a50b1d3614e9123e92a5c4bce287548c746c7dbdc4f84bc047147bae3305)
(k 7 12 0x163250fb4ac3486c1429c8f80c7421612ef24e779365d84a873549df257583dd2b0d494495d6435197bc15f608f26ebeb51254ac4463a7e87a67053dc40e4aef1ee82becf72f14e9285aa1525808405132521285778852943ad3b3f90f2153695888eb1d73b0759f64a0fa19d0ab580a6c8083ec056a224909f64a53c660a9f)))))
(br 93
(br 119
(k 7 10 0x264509129f12d3ad2e23c57e3684a153f1711e4f84c90238cf52a5554221296a844ba94479333da9c47a3a96a7e02284750f64c87b5393e951174f932b586bfc494e22654e24a8127a929c52a10b55508951294acf43d8fa2666213e27cce891f4959dc95e22c44bd367513b4a8f11c54e509ec4ec44a7e4a5a9214a53d4aa661ae7)
(br 99
(k 6 10 0xa129c07fa7bc54e254990fe46a02a7979ec09dc1537253e9124ed2345d2a255191234150a9b80a7c23e2e2562226e0a086a660a9b7892345ca129602c3)
(br 79
(k 7 11 0x4abac90a2f0103c62e90c95124154222f014249ea03114ad4450890c54f10598bc452a3fd2340c42a3a8ac5e028d16a125829f4954c891c050a454448fb251018e89dc962285818b6a661a9b10129d4229d25448e73fc86c447fc252a45d2508fc44918ba5546092ac4fb050b18291ab52551e1fe61c147589584c5c888898ec0d0b19)
(br 129
(k 6 8 0x4a8f72f1f71710e27687c654e1dc6743c4a8963197d3619c4d9e551132b19199d9373f2869d886a84959fc24fee7)
(k 7 12 0x53c8c4b6f616a4b94f4d0ce999f8258f73f3f90927ea731bfc509464c867424fe265368cb9c4051e287154144bc0542455011fc8a8a1485090fb53947119e95f456028d24a96a13194ac5c4494223ce207147942ff938e74d91704da3df6c30b538a324db9cee27e4c91ec32468bbc41ec551c67e0f661a9cc613f53986849ee32ff25e9d83fa649fa369ea5a71a18a1444718cb9d2b0d)))))
(br 97
(br 99
(k 6 9 0x27c526024c90a9b1177d88bc6c9b80a3c22282bed1eb104cc449fc1441646978a7c14e3014daa488a1a8281330d82a6de220a8bc6c978e29b8084551f1723223d2b11415f6a7)
(k 7 11 0x94a5c1ed2ea708cc6d0b26d6a9f11e4f92e12a8ca3c9f75c5c4790b26d2e23c1ece285936971369f5a82227b4ac642367325cf74a9c44ba6d4f0d01c60aa12550e21a4fc2c8389d61aff3da5480a6d2e4f845e021ec9986a54445f72502867eff3dc5487a361f62c4f70d7bc154ea9))
(br 99
(k 7 14 0x1f68f0fb2653651c2c4060a49414fa6a4a829f6027da6c4052a4064a434fb82a9e4624a21a95495f69b859ec2860a48d0b45c4794227e7b3ec16029f0713bd252329f10d07331c95f71747823e2efb1234bd3b92919829ed4e45d0b41542b1)
(br 83
(k 7 9 0x142a513626e1a4f84d9226725dde222fb54c9426d3e3ed250526767b7b9ff0d54c14255461cc4ecfb4aa8dfe1de8f1de86a6c11b213c52aa373822eef39c6d3e26c78a429525286880bfe7e1c49f9f60aa921a434673dcfa4aa7c50ca973c0cf6b5)
(k 7 9 0x739dd032a426e1a0e74dc35024950d54a8c2154243517232853e90b2067d92a7c434a90f6957f8a921a2a64278a55ce075265cf0d10d4849da52f173a54435cea94d8a323c82882a153645d1f0120a1ee7b8684dbc64a4ed17416027d21a42e4245de280a553eb5))))))
(br 136
(br 74
(br 134
(k 7 9 0x85a2f271175d91755bc43d89a9c556f71e224e99aacbb7f89387b47aadef5b0a778853c9cf118efb3dc8c638a2c2dae8b83cc9423ebf459391b17e53c9c4fc7c38c5de246c33a2ebf186c77d87da4ca7a4eab27c5598e2fc38aac8da5efb9a9edeeb3)
(br 128
(k 7 11 0x7b55b0c55a7ca712e878c37583da9c51a5ceb96bfc21e939ed4e47927598759dca77dafc6192328b0b3a90f49d23127619ee48df75343b1c998b39387bace5e4ed2f8a8a712759afc43b1c9db5e4b0311e878972cc47a96662a6360a52cec70f14b279289f1528f143998ab93a5c61a5e7b93eb3a288b50d27116a188b1bebe53d4593a3e2b17)
(br 140
(k 7 11 0xa522e5fbac8791739c8794647b1d4a2fc9da2ec759a462aeab21e81a1dd6fb07b539867585d9568f28c45946a50ab478ab51bae2e2ad4381bfc0eb87cd4a56197e26a593ec8f538899ec619f6eb11f27dd62a661c7d2e2b6970de9793eeb47c5d035589310f534bca28999c66ac318648a7c8797e7b0eb25b738ba3d66f7)
(br 146
(k 7 10 0x4ca2e43d7e6b8a19eca1a95cf030a55d826d3eeb48d561ae5f93f3b45c478ab3d84fbac9b2accf0f59bc46b87b295ce978b311ea51322a4599c50f651890f39d1718e2a57e7b0875fbac738a963a945f8878787f18e2eb3398eb45c1c532276bf3db1e46fb)
(br 123
(k 6 9 0xa907b54a94438fe54acc59875accfe468598fb2ccab529d68f54c5c8da1e1ae38952ab4b8549ed4a2a4bf0e2ab75878a3c979ec8b90e559863d9c56735)
(k 7 11 0x48ceb55853cd566f12360e70987852aedce43c54badae48c3d9565491739d47151520e33555bac8d8ce0e3354391b8bacd7e18654a2ea51861fe2eb30991be2e618a32a5cf150714c8f72363bec45ca307351a2ebbaf83ad5f958eb57e2ebb3f8ab294eb038a5e6687c5e8614a3d92f330cf0f22aa308baad1e51bad52ff))))))
(br 128
(k 7 11 0x22ebf29c42a2a9f18e29d5611f5d1055162e8198e594357e9d10331c34accf62cc599ec63a3cda11f1740c18c9b47b1c81916518d725ec722e9f4286326d1eb32ca942956643cf753859116654357e2943a92e1d5367112643d3665638166879793ec73fc3a86546afd461570f20aff24a3de0b0d0879788d9b53ec710f9283eace0a1eeab5291b22e2a0da8714a8a9a49f63c5d1ea9)
(br 134
(k 7 11 0xa917e9918e18ea9236a77388dac4a96b9250f6a75fbec23d560653daa57e1327b05538cd54ef707d0a74c9c5e22c4a90591c553057f838aac3fd174ee0aa70591c60aa97ba5c26c93a9de229cd72fc53b1df7230ca45cd747ce231df614e8f11e717b87d18efb11e22e49d568f38bdd622fcc70ca1951e20a8f38bdd52b3)
(br 140
(br 56
(k 7 8 0x36aaca71d653ac42fd465587b53c0c2354e23d62c7097a1ea77d86d7b8fb1174b91ef758acc8b9fe3fcbf8193345c598d775bec3a8aa47bde6a26687a4675bee4a266bf31ceb1d6ff2669793547bde0aa9)
(k 7 9 0x759eeab29c2954f0307b538ff3dc3dd56eb47aa429c7daa68a29e4629ca31172a5f67ba3d4ac7087c9487a9df623c47a9deeb320a13eb129e2e082a7d62a7819253ecf714e7bac56641459c0c3ae4a82a3d527d))
(k 7 11 0x166fb3dc3dd665397f03022cf6a7819033ad3e1ec35d36b1599030eb4790f3dbed521ae2c54e2657f031321f69953962c708a58acc40d7e6b819d3245afc91a2a4bdd6d7055438f6c721e8a9d68f7daa4e325)))))
(br 81
(br 127
(br 156
(k 7 10 0x1d7172a44aa165248fa85531508914ea19093e534ab1d52a194a1116538fb29e7f1554c649691942e7e4f85a94e974fd52f50339c56a0e2952842564ebb12f39ce222495154a990ad423c8b414e2b19f8a19c4509fd0b045d2d3f90aa62b0d)
(k 6 12 0x7f2a4224eb90c6404f96a7735d573f549333ec29cd75acfc7dbae430127ef5202282f58190146643150e74a9ae252952654e09993aed120a99994e5d133559c490a662b0d))
(br 115
(br 120
(k 5 7 0x13545a373109b13a7f44c945fc2c8da2e1fd6a2d489a4e8bc952e26444ad6630d)
(k 7 12 0x12a5a94b2526244d490bf85cc44f97f198d89b12a40d552135d3192c542665e92827f3b4aaec4d5294852ab53d8a72d4455325396b2f495130d26a4fc4aafca592812b3b9fafc45d359f9214c56a25535495315fa261a1498ba04a931c8b10b458bb2fd022fd8e13b989c4a154cfc638a1548812544492a50b1ca90ea4a8e2bf9a893d2454cc62f1b22e2773f9088909da257e95a0c962afb))
(br 139
(br 146
(k 7 13 0x1af051d63ace22fd120e259ac61a42c3987f42d13418abec4b815e9a7142c82a9aa94886bbac164aeb30bf2ce16974087dcbc9f1665fc2e621163b94e44a64912544b9121f67f42d6681a0853a5c3ed0e204de4facd62f50a73792f4751e2557e16a4a99d2d1124a94a75a2c9d3fbc4448d7408894e8b35352a4155242c858fe952a54b01)
(br 156
(k 5 7 0x9f2adaf1913106f38ace1af10b33ae0a8aa321bd3f0deb306f63c2c59ac61afb)
(br 141
(k 7 10 0x23c6f4150d0b12f91242d66f506f93a1621c7da3d530116640447bd552d70b32a50e20ab324ce2254b337a9c235ea808855988d448f54050b4aa7c24c8d8aa1a4c50d788a949c5988598c2e0212242c2c9f08b38a344f84fd7d1a26471566171508585acdeabf)
(k 7 10 0x8cc14909d68c93f86bec9893186bc440d3f5f94e2849bcc5418a91211937cec93bec5f93f0b5984a84a9bebeb3038d453f7db5dd6f511a5a94d5484faec42e8a82afd1227cc70b254a3c95528459f68723285a7c4ce32858b5939bd6613f27d574349e2b01))))
(br 133
(br 99
(k 6 9 0xfb2c4414f512a577d9394963e0af259787a84acfdf73912b254bcdeb327e8087aa03412665e0f145bd41ea5f4ee7e434f593bee724ed0512b292664abf)
(k 7 11 0x3d4828f598a2b03a78574d5d73721240d332710d78937054cfd33277a87a93f86c9df7391154a9660eb9bbd43aa0a86c042447122662485d6f14587a93f86c9df62631543498a1a0ceeb818a0c9e7ef54ccbc12182bae8e4048a91259c0c2ac991325781bae6e12a549673b1524aaac7aa664f25))
(k 7 12 0xb38fa36f10c7276d79292731ca797c0c35d278186bcee3629d191572721ad709ba6b1e5f0109f47ca8a92598eb43475c0cb33f88b2cc44a7e320993bbac9f099899f644c99539ed532f5f85fcbc32942ab0fb24cab9fc3503075cbd0eb31255989d20285244898ca7dae47c8da4c5f9529f1018c8539ed522cc7b4dcbd8f05)))))
(br 141
(br 76
(br 95
(k 7 10 0xf5262ef126434f57787abbd3e41477c358e12384a2a713c52aa722a8289f1ed0a1b48f08977a7c39dde7b5d9053d49a92a40e2a7aa3419cd77ac2c4aa1a1edeaef45a84829214c61a2169adc43d84199c8b91d8485cc5eaa9)
(k 7 11 0xf5434a91e2859ce37a543c4eb4aa7c42d2312a91c843acc61ac70a52a5ce25482aa58e4f8733d4f710d7ba7c4aa2a7ba0a4c5eaa921a11f057db1d4ec30de45d2a10f45e6a892544d61e284891423693144a362ef54f92311f176388bc550d07192a2a86c0c81a1af1738435129f1317aa1243e1b1724a818a1256124e429e773f27b3186b9ddebb))
(br 71
(br 115
(k 6 8 0x953bd4e61c3c2958e116a531ddf09077a6d6a26ab12a4539524fad6630d1522fca931e6a294a72a62f15)
(br 139
(br 119
(k 6 8 0x10f0733791a8907380a94284de1ea9f44aec988a4ab2f10b75f868abd7c8ea7a2564b418082d8f57598c75a4e1eb3)
(k 7 14 0xc708928495879f6c31ea9292ab31e27a86d7da9c434f54058e202c72022035b7dbdd67271019798630d421f680a0ab3101599bc9316669474255f6c3538434fb82acd62710c750a1278875a849f2546392a1f6c32ecdaa77a8c32fc4a9431128ad7d3ebb80a3450458c35f61670d4960a0da4a898c3d4f4d162711314f8b358c95ea1ae9f2fcb312643d5f4fb1e02a9))
(k 7 11 0x3bcf74242ccca5a8b57b89d9ecbb15f9da9c5567629ebeb30b39dad5df0d1ee27dae26d8e29cb50a52d54f3b77c04638f54953e06d50b1d8629c58b1c7dacce230c7bacc6b9ee2fc8e9f0935893b4f9339789fbed86c78c82d53ed7166c74d8405254fafc599eea71013d8809ec41a029f3e87aa027b538232a8cfcfa52a7e4a7db1d5305)))
(br 89
(k 7 12 0x30c939ee7b117378f73da547ba4c43d0b4bc5f2fcf642c7b37b5c499364961626c4dbee0a24c4964685a0a4a9ee02c71ea31cbf7da124bc4a9ee024063a47c9abdcbf8284a943352027b8bb5fc9e2e4047a861496032345dde8724a495357a8a4bd46bc960a45cef80822e7bbbe5242e4a8ca6af524a496168b8ef8ec04c23c5092468bc043de468bbbe7a9f)
(k 7 11 0x12f42ce721c8b40c24675c64fa42484c6475c2d4205980a6c8ca02406427d1014da16955aa7c3d49f50b1c12a50c5cf74f852a84f563b0c738828c341a8461a6d8e3bd05136918a12262ef5082a6d8e77843d5f44bbe2f014faec245ea8088e91a73a166f20ac30e7779ec3d9d687061829238498622c7b859013ad1a1cc7b1eeeb77a7d42bf))))
(br 76
(br 146
(br 122
(k 6 10 0x45c1d70b4fb5c7789ac3cef0ef4d66278c5d3ebb11f42c9ac3d3e216bf8189397440cf245afc78a562eab2060bb9fcd62e1771777a9c87a161548b9f662a9)
(br 120
(k 7 12 0x434619370513e39ddebb1865f845e6ac710d2068ba1f352aa7c8b890c0d0d73bbd762ec779dc21a555da7c52898c344fe1b230ff172ab1d4e89089a1e82c8c3ed871763845b5d0311717558e73bc45936d75a9c427cc7156d715689a9e1e27e52c0c5dc3dce1d7352962e95)
(k 7 11 0x30c4ad062e85881484710a790a55cefb0638c73149d7627ee748c85c842a48b2e8e742eca29c879c66b317d90b2fc48e764d9213da9c24f3173aeddf0d0fa38838b1c63c2c4a8e2e77d8bf097294389edcebb77c2422cbb40d7e40dae07b539c58e11f0f152bf35dd705)))
(br 122
(k 7 11 0xf14c61a9b09b4f90d7b8f75484f93154c3c87a1a152fb8bbdd4ec321e29e062170f6184fc3cf6082a2698cfcf6a9758710e3312069a844cce8bcfe163addea145afc0eebf3fe1a4562e29c27cf27f07727e1a8b99e1e17e53cc44a8775f94f158180f2775fc0c509416bc5dd611522f350eb3bc2e06bf1d6d745823dd71748c3ae2f2706d47aa5eeab)
(br 134
(br 152
(k 5 9 0x4d97e5d9567517e53827caaa7788a1296bb778a72adef354546b8ef3dd1e30c77aed12b5)
(k 7 12 0x3c5210f761ad47f9e239ddebb18655a16116c32ecab7f85529cb51fe73aed121d57d595350a14a96b2906d508e3053d8bb0f69517635d561fc2ae6a6d539c41fd4e4d4ef5da25e2216f124e85bfc29cfe2fd1649c9b5dbec5abbe433f1fe4cdde24eff0539fe7e45bec5abbe422ac4daec4f89ac158e1769fcd52aa778c8c42c85c85ff15))
(k 6 9 0x26a1df0342e423ecc42866240d3d7fc54485d629e06638759ee1f6ff5d9030eeeb5f98e7f26e9305))))
(br 130
(k 7 13 0xa92cceb1f6c718e899d6d71664b8c327d8f1f12f51d664f89f0912c501a3acc5994ac74d8eb16a5293af19a83aef24bcabb4c05530f1522a5665287f5d86b3ec970de0c64f986f1ad901559f68b0febb9f8f118701162711e33513f80aa61e09f78cd418d3f512a5d717)
(br 139
(br 128
(k 5 8 0xab1569728227e9ab31024fc5992f278ead44ba7413ec7a6aa44a952a5)
(k 7 11 0x13e58aec2cdde9393f2749fad2959a82953b2b0953caec4a859ad49538aac9a9deeb87bc450431ac4c32ad2e758b32c45992a3bd3e58aec245662cd154092a54aac30c8ca7d6a13e913c56658d5654bae1ef510f0b14ecd6622242568258acc1564ad04b159c3ca0badea31c8b43440aacb52829524e4aa94a98a8ab12aa50ce4e8a5274fe38d344e87f504eb4a89552cd5e2fb))
(k 6 11 0x13638a5663a6a10e2d5570f49e1af12122cc4e83db1cbb2765dacccab12d61aef0b549ddf0124e27cc78790f212c77790d10952b1df6e7)))))))))
(br 98
(br 91
(br 78
(br 119
(br 117
(k 6 10 0x29a97a0e81d447fa073109945dfe494731f617211139aa3a4f62e4c4a5c864af91329290b20892be50b2168e90642217254891d50c248b88bbe64af1)
(k 7 11 0x9983a1a88bdc445ee4ec9981a443d8f9444e64e48bbc4157179cbe5117b9118191d3e511049966227d4bc4c7ca1a0a6d2d32731ca7d908359f6221330d44606ff11142d073e4e6142f929639c45ee1fe88cc492a3b078185126511284368b250a1c7287cc9499988659653129681a8a41889f52f09))
(br 114
(br 117
(k 7 12 0x4ca5e2625f4de9aff2630327a5349ba6682216630714d7f88ea649bc5e0f2122e45e0645d2f85c64a6a06858adcc412e6ba6cde2ef922e45c851213ba666e4fc47c5d970928290a124be1654c8f4fd2f42d178389fa8d2f2fe0725)
(br 127
(k 6 9 0x4251d0fa39c8445e9a849498683dd874d8e861d355525e5187d7bcc6224d24ea892286a1221440e2f4d988ab264918c3a5d34ad899a5c1e422ab272ab3720630dee51cc6225f)
(k 7 10 0x10745c8387921e4e9b02fcc7119b8989464b092223f8bf8da162169717f1b8bb0c07f8bb0df228e222624dd2532d0f2712583a8e12f30a32fe3a28c45e621cdf2bf8493128d370307b32e222227d265170cb88a463a56c8bc34474fa4c54b22f5b2f87f1ec9765c4586f7)))
(br 124
(br 146
(k 7 13 0x819d7531469f07598caa3c883a3681c251312ec33ac1f5ae61a7ca32104bc269622655a5e669387d26e07111131173bb5cc33acd21864d9d7531869f0f24d9d67798bc425d0389827f053bc0dae6193f206bf0ab81cbca0c5dd644c1bc792fcab6b9d6770564df1327a6c7390e1cd7e1cd21899f64e81)
(br 137
(k 6 10 0x29711988a19cc3430e233509788a733d13d509e2187354f50a112f109761a867211f57cf655bdc4d8fb030c344a5e226327a30d0a1863ecf67281)
(br 155
(k 6 7 0xb50bf88b0c2fe23092224cceb8b8a12971184cf440875c5c25cc6c3508c388c746b840d647d75a12535394863b05)
(k 7 10 0xc348430e233120e8596a6193149e2ef126252e42889212233131944758b545e4e810eb30e6a8e8ff35d1d1eec3868759178da1c3e91ef79884e5031d0fa48d863ae2f3d24e30e2230de30d0c38890d45de245c8da7ca3312fd6c3ad6a23aeb206535d6d78b94d42c99a4e2972747dee3dc878dc348da3a9ec5c78c158749))))
(br 79
(k 6 10 0xbf8d92345c91a368bc35030918dc15aef11172fa122931b2926b61bdc3590514b98c348ba0686c449a223211ac84a42a3039ced4b8691788bdc3dc0cbe41596ff)
(k 7 11 0x3ac828eb92bc4236d7236c31864da2f2778817e429727e4cc9dfe44c5a932a6bfc474f625d4d7fb0dee109266969fa66444518e69993bfc2d5179393345daef13bc3445e4a26cff86a0a42484c344bdd688c14da4c4d71aee7044a661a1968927e7b82bfc9aa4a495e247490cbc9f9514865f2582bacef03)))))
(br 76
(br 134
(br 89
(k 6 10 0x3dce6f521c7bb0c7aa8c28c4fd464ed0b5fc9d1b7a9054bce727c73afe0640c39c6dde0754b8e64796dee91)
(br 79
(k 6 10 0xbb1aea32362ecf7619fc8d884bfce78a884aed1b9187f839ee730e53dd0939841576174bfa5bfcf761a5c1dd465f9ee91)
(k 7 11 0x10327a18697a594b90bfc30d2ef70e7398f72ec9748bbc3f9573fd2e39448bdee235c4bbd449ce594bfc829ee5f9072a83c9ef2726a46c20fe5d92eff20a1ff3f46c7fb969607f25e7eff3be4759073448731fe0e20eff4bc7642810849e5fe196c31e4f53f8399ae7f17e9120e0a2ff136e7989e60622a9fbd45582faae5e4fea63953f85bfd4677)))
(br 114
(br 142
(k 7 12 0x839ccbb25cf528290a8697a2248c90a2297aeca32f831863a589f91aec38a6ea38382447d9fa4f3d24695a2283c845586b4f883974c74b4bbfc25c8897cb351c0c929fe0ff37838ff5189f91f072a21e692ffa58a11fe83d465e1ff3741c4bdff4990bac2456617ceb4bdfe888b318c65a4425dde389967d3ae0ef7)
(k 6 9 0x8abacf522a41d4990bfc7f9157a8ff45417c717fc1e133d04896da0d2c4b9673d8490b3fe422cc973de227d11541e4e81891c2497c5521759210717f9eaa33dd3e8d))
(br 89
(k 7 10 0x40d0520af54f42a3051058193d4952f09ae90540909416427d1097791b7a90704bc5ea290c14839df09758bf1df210e648511494fa9712175a8c525468293e0ef495f84b8cebf77a46062227120a88d6c4849182d247590a48bbdef1d)
(br 79
(k 7 11 0x47642ff40c4842fe0617e4267176359473f7fc548e92b9e865c1c25e0f1d909032ed0717e90a5ddf092668491d81852e0e47c9f92f2ba69745d92e7d90c145d8a39f85d87d4bc5d238489fa128ea8c85afc4fe3b05819311772345636f51217f9356189aa42c38284b9ae124c425e2e25c73919ac91c6deaf7)
(k 7 12 0x30cba243372868fd063aff0bb12ef70deeb8ec145063a4748575a364764e292a09762af5026ccb3c97f318a8ff3ad093d475c16ba4548bbd43d65f05a69510cb979465fcc43c97f3517e8a875d460b4905f32dd67fc863a22af51ea7d1257584ba85ea4862b1d40c0c81a367b82ee0e4bcf41cd2e2fcf7485d71d090c75d6778489cc4c899132fe3b032071b0a0a063af712e75c25eaef)))))
(br 80
(br 97
(k 7 12 0x176ff1ee3ad3d4bbd43fc8e9fef74b84be7e96bfd770d12e4157610d97a422260abb7f91b7ba7c29a8b90f1d8d94d10f1d1fe8b91784cf5d62133d10e8bc75ee1237b882bdc3dc38f5b888ba6eeb4ac859969fa29745347bc768a8507adc67e4e48bcc5ee22e82e1e126d4b909484ad9070509ea731736c4d76f9)
(br 132
(k 7 14 0x7325c4d8e68d0ea1ca7ccdcef46965414971de9136d84518f927cef21d2e5d06d2fca36b87fa168ec0c4757ee520a798c6f93bc5f9ee82a7c8d39841e3ae50631352ef94389f3bc7b9de4a505819b48ea52918ff988f7b0c348e9464757ee5489c42fcf73994510f3522a799bd1a1213ddfe9f0f39b86389996f99e9033ac65a6ef93bc7c9df1b0f99b84f1f26327d9677c1e3a85)
(br 139
(k 7 11 0x8e9fc0c6409bc37cde3a851ee11972c74a6a3a9ebe5d63dd1b09a41d377293d0c7377cbacfe3e4eb1d6e551832d022e865b950b1d09a65be52e871d640d1b3acfe3ad46d70eb8e9de3dd3e3dd4d4549793f05368b0bfcef272f78692d45519097b0c341be9a5451942c75ca91)
(k 7 9 0xef20e3ae16e51ae93a163ac93bd62a4e626f90ff476064bd1d1fe9f829033ac8abfc242eb7fa071d7287f90575d353d29a9c8ab21eaa90c75f241c1d6e58ec0d0d1d7050c68e90d29b1d4d9ae27b130ab151de4b89ecbd0b1d75be4df33))))
(br 90
(br 79
(k 7 11 0x3c4424ba8ec841f31b7aa12a308da3a5f7a986f70d7252f52369187bc36768b9a5e23d4909ef3b1ae1acf761c5cc22126b28c61bdce28d05dc14e620b0307335a7a82c6c46d06f77a841d177c9ff2120e6b3dd8610539c6c27f053dc0dae811178487a9fee522ef9978ff12528c2446e2e46e9af99084b97717103033e418586848972edff21829050a21b4e3091053dbfc8db0dee7d)
(br 81
(k 4 5 0x4744863af90ff44c341fe759c51ae5)
(br 77
(k 5 7 0x41c7fa5f313cc0c908f2829212150d121819f4c6f91313c88d3fe42e5)
(k 7 11 0x829ee4251d779f223a7972bac82a12d712f819052067cc4c368829b4bf2f226ef75a4c23aef3e5121ad1a20705196f7408f740c46902f93941f2f78b8f9898712063aef75884be503394908674b50989bbce644c3c6270d3dc909ee3dd123dd02f91fe21a8e9c5eee5618f91ee3ddf21c612ef20a3e49ec15197ba0424aef3fe4222f19474717bb94fa97))))
(br 72
(br 79
(br 130
(k 6 12 0xa4c742ee2e6191b2ee4b0d12b3898699a2e1663d9c6ba4943bc5c5d9eec3a492545d022667ba365dc5cc38693427f094cd1796925ae925409f41ecbb9986bc6c4b2ee2e2ecf76189740d1b446126d)
(k 7 10 0x495093c4f5212ff0bb3b8df171de8b87b7f93f85842e2ef52128bbfd4645c86bc4424e6ef8d84ee3b2510b948932cc7f95d9b9ce770913f426168dc5e06bf29a4748ea23091114366684bfcc33188690d8ecccc3223099d85992e2ef7))
(k 7 10 0x22e81afc4451d7b8c382d2c1c5ef2b0f5212a5bbd035fa0b0b1ee2fe1641c83b94f74263a3dd0745e0aeb0ff618bb3b8929e440a1b05818a4a0686c94115d681a9286c15662072572a6c82a2e848859ea7fc5c6f4261a26c8489bc24a79d717469c421d178e9093d484bfe1a777289283a97e2e20b2545c9babb0926cb4425cb1d03aafe2e84c3566a3))
(br 70
(br 79
(k 7 11 0x11b7bb0c5d89720e425febb3587325d7e3fc7a9ff09518ff0ef88c245063a55622c37bcec7a8973e85183597c7fa0e3be56859cd2e71848ff1075d9acbf61ca47b83e9ae61c6c61bdcfe32c6b0849ee71359f4c34b83c6d69f84fd1b1e9c49f984bef50bed7518a33fc1ff214b9f41e33735b0d7717)
(k 6 9 0x2ec789e43cdf21e6068110e3e42ec9788a9aff90b9445c2cc262205f7a9fe41d375849bcc5d71710e9b93727c24e2a3))
(br 81
(k 5 9 0x1fe7cc744d882accf975c9449c877a89faadfe6b91d7583fbad660e25d90a3c4baf535d3f17)
(br 75
(k 6 10 0x7bc5ceb1cc1eeb38e9f28723a86a6c8683d4db052fcf74f89b0f1908f15fa0b0b22e83bacf759b0c899ee13f218288745d0524a793ddf23fc7fc0cef3e47f9df2d3de227d)
(k 7 9 0xeb1fc408ef3e51736aec44cfa30c3ad03909f566125318c386be5769b1865f8ff0fa8ec846bafe062368eb0dee3dc3ebfc2371782b5c4560a236837bb0cfe21ac3276ff0f90be9bbfd87211ea445337f8f51eaf1222ff61c15769f)))))))))
(br 95
(br 81
(br 127
(k 7 12 0x22af93948accc869ca759f2fb20a8a8939ed154c61a991327d8264ef0d2a4939327da5499b94f6212730f6134954fa452e4b44c8834fc34a91454b62e84b966245c84c0c23522e58a84e8939a51b1713a4f51746c244abedf311)
(br 107
(k 7 11 0x82a547dc344a90545be481897c349d90d97be5f62244748d458fb4ac541f727444b284be62e931124751713a25ef144c351622af10699ca2a1a52f45de3050fba6a2b114a8f54455228422d12495114ac3445a7292a75f2ab1058d91b7a93b81884c149ba820d68999a13117b848cfd15224435128ac45f63c481a249f8d640d1b4fce3158b88b9f6891f6950e647d171e32534a748ba35f29f)
(br 117
(k 6 8 0x3e419d2a458ef0504ec0e6e40e5e495f23dd031424ebe47bb963aab0ae2cc4e91a8b2665e2cc9ba2d2d9c859c743ba764b0b)
(k 7 10 0x46cedee9f21a7d8e5498e541446def1d4f824b0d93bee160e58a9bc3ee4e45913464fb72a4c7b8f78ea7e2e9115627e764dc7c95259c9e161093e66e9f24f0b166234e53e52605d2148d2f9c53f178d90b04cc36171524e7b04c93522b311af91f2245662629921422c1867e9f38a344286fa786f868378e33f2153e912fc5e5ef5))))
(br 76
(br 136
(k 7 9 0x1df092428688924297a88971ee12ff12111335435ee10d7ba2daeab0ef27af79187b9f52e8a843522ef2064ebfc8991b2f9de9a8c386bde62a91764852e08b77c250e2367b92777c35223ec1f67a0859bc863a86bdd86b3)
(br 141
(k 7 11 0x1d71d3f8849eceb4a8759ea8aa343d9d71d43516a10f630cd745903415092468a8f6f55da7c4c477a2f3d7a87b2472121673cc61aa90a93ae0a3bd494c5ea3d5059e8f53acf710e3dc9e3a0f7311165da1c45b0c24e4da490b4752f77a461ab3)
(k 7 13 0x16645ce742c7f40e6291778e71273fb0cd77dc341527d2071d275d7050eb5593e12e9186725e167d4349ac7567090ab758bb40dfe1661fd866bbec2ed22ef20613e875dbfe1a1ff030677faec54890aa4fa2ce3a4ebae0a22a3daa48589181acc434ef40d56549fc779522631d59bac4c5668a881cc63a46848acc81cc51586a2deb2f)))
(br 136
(br 84
(k 6 10 0x9f22cc3035e373d7d8a6b0c6b9873d7bc8c2ec540ba8b3ec55bdd86b32263e5ae12e911f5fe8f096c9e4a7d986434ff12e3dd2ac32e8ff1ff331e289c6c96c9c9e889d7d3b96a9a82bdcfa7b)
(k 7 10 0x27a9691a48c249990d489094a8712551e5448ac24e542bfc3dc976188bcf47bcb47d9ee39cf74592e3dd0ac34a83d8779ee123dd869523a27e0627cc37bb948f89547c3522b317611347b5d161866ba2d2a35c3ddcac30f659cf461c750a21c1350feaef744b0d3aab))
(br 141
(k 7 10 0x42445d22f50bb8b86d2549f8489f1ed163d4eb3e586a11173dd223ad091f2c34aacc4387d35d3e35e1629a45bc4f9738d71614188b1f4e2f58baa421cc3598e71f6849227b12945d16c31ca3d4fb459153d62e425de87508f525efb1f67b42c8ab9c48d3b1eb291eb179e8f53de9ac3548f71f678b5c879f68586d17c4685f9ecc5158bbd44c62e9ec247b8a17ac753e85)
(k 6 9 0x59953050ab25c8b2ee2e156c335e1e2a48bb0cd70a997bae0af113e55884accab4a845d16d70baeb226759f55221d3af9)))))
(br 89
(br 119
(br 121
(k 5 8 0x46c3faed2752c448584882ed051f3d21e1ef525a2967a1c41ecfe914a91b22d0f09)
(br 136
(k 7 9 0x1ee4b916991ee1ec3d9330d4389921c21532f78ea4481a3625a9521e4e10e8b7b84f51d7ba1d3243d1b25a8d9a72713245a2ef747a941f42162f3d358215a6216373d25b4b4391708f52aadee2768b87325d4b36cf41ee4e42d2e5dcb52b09)
(k 7 13 0x2128721221cf78ea7c84a160f77acb452c744391d565230d21a84cf62e0a997479a0bad0f04bb95d70b1230d10e8e895486170992a3c123038e91d4bdea24a7d2371d84827c39cbe62f512f39d1652d2e8714b46d0e7b87ba7ce71ee8da968797a461a991253e54a2644c843a149972a44a58e80df2f4cc74f17589ecec4fa771d21a96842c6c4faec5292aeb9ec5e1307)))
(br 115
(k 7 11 0x2062443d916c37bc344c61e7c90d03ccc43ca461b034cc94818f94bd219389ec3c45d16f93ed8622ca5133038e83d87b22d1ea512223d4a1230d4cc744392e254f64851d25e8fc3532c37bc445d9250f910e23cf30d07d97c864a9b9890f6181372f92c0e3b0722a0679ea6c24a8b529373113d339162628ba5b0e1e21c96a6c3c51137911264889318a9750ea55d843d1f61c45eef3)
(br 123
(br 121
(k 6 8 0xe509972c44888f998a94978ab8f872cc61e1230514a25a9e96d2b113fb0c4d61e24438a54fe1274acf45294b157274acb51f09)
(br 136
(k 7 11 0x21c86a7d2221a9f137a2a5e26f213950dada1d331d1322075b8b92d93855a2c998ea9456e2e2955628c992069125a9523a854fc240e291548559ec5acab9ea152a262a912a26a148b4c8912944b4f6953f88b11d42aad2e1229929a45c8bbecab9e8ab8ea153ec3)
(br 131
(k 5 7 0x254a59d67d91d426468721246c849c63a9f10543532414f94a92e3e482bed3ec3)
(k 7 12 0x4743ed0e3e5d71720a2d5173ed3e23a86a2c34e2eeb21afb43856e2ef5149989cb1d1ea1499cc5dd61498fd463a0faeb476430504e51d4c49a9f48826bd51d4384d1229f61c35332f1f6918eb8b98610f75c5d1e0994360b6b1f67b1332311d43490923054cb0c548fb5188e9870d4c8f94750b174385289945d231d085264be244147174890a244854c97e92f51173e51d42b0d3f1b))))
(br 131
(br 79
(k 6 10 0x14643c24c325a4b4e598882c6c7c9cc976192d1f33d84a3b371f23e54a3e63a3e6121f71b1cc9761c945d8fb1bd4646cf925d86222fb27a86be61295)
(br 71
(k 7 10 0x11d1e70930c4158685a3a414e597bac8ea1a23aeb30ca52e92f25ef93948c8eb97c84fa3ac799fc618e575cbce221679a8c85c848e9862052175c1429452b4df2204a920b21395d72f26c949fa363e4f39390d05ba5a1e4953d4b576f38489761839642396ba4965b0b1212460a5362a1be5a4655f9ec5dd695)
(k 6 10 0x9da4c732449b1097ca1c1fc938e84f5053e9bd410de8fc762e242e5242485ca6f85bac0f284a55f21324ac85d6c3)))
(k 7 11 0x30d2a3d4fb43c6c5da3c42a06699761f65dc6dea99212474f13ed4a264851f642a44429231b7aa8c236f16191184a3a21dea22f1b22f3109182bd51e0ce84bec21eb60a0936b61744893692671ce5ef54c8476124747d2460aeb2167891d1e2c382a3c0fac378c452f0f)))))
(br 85
(br 107
(br 121
(k 6 9 0xa59ec4430cafc5cba97c544565e23e7a4ebe444df22545d8a913848f104f4ebe60b3f13a425111e288c544bc9ed062b174a896c555244d17425f2a320a849522833d08b8fc149ec444ec25f2f7)
(br 136
(k 7 11 0x34c47498cd53e4f51d7cbdc3dc7bb0c186f796c252a186952661a3dc3dcdaa51ee0f6f761a12957ca5c4c9f23dc96c5cfb135435ee994f89927a86bed2aa31154aa4243cda8693312b0d12a52c3de211d44c844ac35ee2551d12a27c8f4bdee6d7ca2c8784ca8c96c3c4cb4dfe28df622c7d916a327a86b4df20db3d047a966b2d0c398c35eea9)
(br 81
(k 7 11 0x1c4854862aff1d65089f30a2a2548b22b17788fb11652d331d90c143fe7e132ff112fb9084cbfcf798898a2b1778c34284854587dc151313f174e84abc43ec8b5492a7186be48688925e4fbee2e29e9fa5e8b22697a54455f69f27e23dd7178288b07750c5c548714ac34899f61a62e9d7cce412a714860a11752c15e241486cbc9f7d83c52b0d06978a75f325)
(k 6 7 0x11d1ee758a4985161171d90c147b90f3ecf745c3440a4284845c3452c15e21e254c35f212182bad3325))))
(br 119
(br 67
(k 6 9 0x1f284bacd321249509699097b8f734d1e27af73fd1d0514e8f98ec250b1122284845bd50987bcc24f094b84b8b71712d5062e2949d88c25ee494869f31714a428858b88593c25a6cb)
(k 7 13 0x12b093cc45d124e8bb4ac44729161163ccc6061330d4243cc3d0316a4ca12d310f45e7a973dd961e47ca7b09226bb1319ec3de6f52167a8f5206773de3a09720a751d23b092167ca128f92bac8488ec0d274253213d98c3cf91273f977097988ea168b9f227a6184a5d962ec8b23cb190349e5e7f06d84836a3e264f43dcb52a9727a8e8a911684cb4f625d9623e97cf51d2272d47bde22a5))
(br 123
(br 101
(k 7 10 0x86a129d22e7aa128f09ea5a615488ec5c8ebe423af93d8ef114ba947295206b989b4894e83daa47c9ca8910d27b217ca2e25a6f1ee229513f8ea224c5194362e774bb0c8484aa5e1a03fb0d124ec45ca1fe4458684c7d134345192e42c75f209893d3a8910af9294224958fa5e2e87)
(br 121
(k 6 9 0xa939412a97a3e2e44496a3d5223df2a520a2962e26f1172882c7d177cb0c6186194b114262e2264c587117282751f61c451708b9aa7b131114ec25f287)
(br 136
(k 7 11 0x1527b1ca28c8f8ba244491d4289d3f8a947be41dc8ea7d4613451a0c8b917134e847c5c8b22eff07b4b9f3094a8f90f98b917134c5528704b482974a91f1a531549314d420d3772d349a8978b828a75f33d13e29a98945ca1174f47cff1fe9f7cc750a26ee52a42750d44a7c434e2974cb0c0ff0309722e3a12f6f2a67af93d84ac5c8ec0cf95186d14136a7a25489d052f96c5c8ebe51ea5)
(k 6 10 0x4fa2422e3a8b9137ca1c7ca0a414f911e3bc762eeb22e7ca9421af97f8771c44f84f9c62e890718ebe50e46490c1422ca91dcfe2a49547c5dd61f3372554a0a982a1a23a86a253ec315282a95332f))))
(br 127
(br 136
(br 75
(k 5 8 0x84a7c2153e7cc5c9b12a1ee068b836cf5f2a505fad8779b83ba64891c60a4b4e58988f1ed2ac3)
(k 7 10 0x952a4f9099548674ac9c4c90a51899549dc5494a7c8bb61c5c4284ce0ad312a44a8cee2649d2065da549092a853384290544aec40cbb4a8893e51513a429134d51896a260a698ba7c5d952424fb4f89d2a4fb8688911261425ca2744353d30ccc4ec245dbedf225447946a90bb44889254858aa7c4e927868bb14ad39ebe62e87))
(k 7 13 0x672667d96a771523950d3b8fb4fa1c9587f1caeb3b8d31dc8ea429887125490cde2a674fa644561a2a67e7c82a5325aa130f0d2d33b93f06954c3e2e090c556aa927a909471714d5a93261c364e1215490a67137849058bc0c216128bb4c22b17424d2a34f87ca8c7c8f98486149d152162ed343b2c455521153491522a5d43d044ab0e2e22f311319ec242564e30e2e5345d43c55caf3))
(k 7 12 0xa332c69a2309132658f999842be4990957ca0b115db0c22e06264851e2895184b444ccce2a3112429030365bd4425050a54762e728e584a3dd630de2186f18891d0a998986f1052987179ea2630cf12060af56591d08f0ce98b2de2c34246182ea2cbe1fc5490b3d1130565bd53f0f)))))
(br 93
(br 115
(br 121
(k 5 9 0x2848887f21d2aa50294ff154a9111361b45d4a8e31543aa452bbc509362348a88b88cf54af9)
(k 7 10 0x18627e3af923a4f4999edfe534618877fcf43e4ff619ed521f33d52c441f2819df3b528a510e216429f8e90d3e499bbc1f50e3ec969f53f217f84aa5c7c89586a1d8707083bfe4210eff548a54f52a254a912a54b0c27f074f85d54bfc46a3b038a8256069b0a93fb0c5648719d2a21d524c42567f2183890a4e6788bfe1a99))
(br 119
(br 79
(k 7 10 0x7d0fa6593752e0eff20e45e2226707086d2e0e997fcbc27a7cb2d4a07d2949165c5dea20f3b07d244a59ec5e1222ecb12e1ca999ba2f1109ec26660fb21a5c1dfe6b22227a96c1c9da5c9dbe42452e52c5e12212cb1294b6121ca7d90c1c41e5a849328bc45fe95)
(k 7 10 0x244a92945092e758a1378971bc4bb2d4b1707b212a12960e8890921b2f21a2561307445321096590983a847ca1a3d8f543532a94790d4743ead4a50f7114bbfc44cf93d55207b96c24f55090f4450921e8b9f223696cf6220bb3d14295849fd4af3))
(br 79
(br 127
(br 101
(k 7 12 0x29a83c8622829f4a89079f83ec8430a1da69901123ec166f0320b0fa88a34f5219f8612046d1f4829bc82d844392a7121f1196833a542c288ced13052428aa1da7172469ba2e4de2248c429214350e3ed2e0f09)
(br 131
(br 114
(k 6 9 0x429334b242fb03eccd0e26ca11125f1f6435b084bed239e83e91d4bd3287a59c491a2a4be2252e3a2148ea66433722a1c61213241424209f64211a991f62295)
(k 7 10 0x1f71520a5844ac44719689b9f671222a0a562a28c4ce6f3d1339ea56131711784a3af9262129b6a626799881122246229513d5652e91a967196899246a59c44894b48d2d38a56130d27e1f53f4be9607d9999c3ecfc3ec26b61099e8674263a8507d9e93f4263a999b87d99d2d20a4fe1a96d6420499829f42e8fa3ed4b48e1a96c252b21))
(k 7 10 0x137242fb1378e91d23a3ec860a12372a1c678681c5ca871a623b219b99e2a9913641498a1a8745d1e47c43cbc484fa4ccec415219d890a1e5f5b2f843d2c3390f2f21a25c96c562e7ccf4e21f68711e19df7171226193d848fa974a9054844ccbc99a0a72a061f5150fa8ea26426711a17c72a5ce225ca54a92122ee522f2d44a8e6f11)))
(br 131
(k 6 8 0x92c5c9ea4af91f3311172d5f31d1237d8850e28d27a957cc248d9059f959908915b5598690d8492512f8b848cbe1a71789252149e9c492939869099ea55f2c3)
(k 7 11 0x262f10a4a1e46658cb82bd40def93ec4ee7a8eb2d4a14af9849051374488938a8c4c91e26a8938a1c528fa425224dc44d3c23cdf3b51a0a22ce50e32d2be48c6c52c24459331543b2dea22a45622fb13d4abe482a1e8f1150ce897da658717)))
(br 127
(k 7 12 0x28ca11b445e3a86833b0d428112b75a2e22e9120ec350883c248d51a545a883c14fa1e6829f4f621a445053e95c3e9ed32a913244484b2df216471242892654609a2e8e3073cc296a67c8f98bc441f3110f938c1e7a1f2a386bec39517889f41762a446a6434f621b5397a6552870fa619151154688d4f586958b82361261a561a30d0914b172630d475f226c870f67d728f911a4c89ea5b094aa8e2297)
(k 6 10 0x19717222c301ed4af99187c946878b84ac5d0d14a508a64252af961854a1a729f2870972544aa85f2c322630c92c25f24c49fc4c27c25caf312d8990e12aa161c5d1f07)))))
(br 90
(br 101
(br 75
(k 7 12 0x1f49b0f95069eada765053b7a87be0c3dd0575a27530e5389acfa21e7d21e9b859bc4d8f9414fa7b9ec44e2e778ef45dea43cef39828b9472c3cef3ea4c253217889582886bc44abe60e21b4d0951f47b2664305105536424150d21b4d8f83ed363af90be8984093cb0a865f9fc5deec3)
(k 6 10 0x3e552c30e67a907425d6ef098a65ea1f317758d31024a952671a67592b22b211370d879dc4149528dd7170da4087b549154ac9dfe0a9319eb173cc1ed52ff07b549f5ee8f))
(br 97
(k 7 11 0x2f936d71f24a9ee9f022e268bb9df239c4fc3c4f93b17789050ba33c5c415e2d721a255f2e78da3c27df68287bb9c11798bd516d720a7ba7e361fee71053d51e21ef545b5c86bdc7f887bd439bfcf7918ff8aa7e5e991363e475a551e102829ef0d262414faa9226829eef908b9c612954b8abc848299c7dc3c971f6264d6f74fc1c78915136f97384267e8aa2dae22cf939440a551ef3)
(br 107
(k 7 13 0x3c5ce24a8f0338e707909169986890a66062655226425307414f679bc52a9b1f64592a2647b1071ee42952a5fe11778a54a979a8c4150d7b886a12fb3c64a1e3210fb3d5326b1f678a543c4d347c143da0a91bde362550548490a0a4a9fc35a5c476430311d3884fe43053dbde0e20ef71214c92a38c14254f6242fb83bfc7888d1e2851c62a0ee3f90afb83c5d469f)
(k 6 8 0x8ebe64293089b949583bfc262998188f868852268f7cb9c7b9fea31de73882bd6363d4ff26d3211538bfd469f))))
(br 84
(br 97
(br 79
(k 7 12 0x11b11b86bdc3fe1e29a9ec3cf50d745e7afb3e63627b1b839233e507041c5cf99ea6b117ba1486a1e48487cbdfe2632f7a87fa7e5d2744b9f60a3d4989ff0d243050fa535354f50d3890d4d663117ba6490a7a9892e4860e27b0f7a89708b90c5df27f9073fc25cfe294973ec3e0acb)
(br 75
(k 7 11 0x1fe1c5ee23ef913b8fbdc90a0a4ae261dc93a435b7bbfcf71113f42ceb38892be44dc14828f9435ee9284ebe44450d9dbdceb4ac7c8992d09186cfd2aff3dc1c8f8f99f8f13d43e9eb058790d0eb13135528711f4774cc44879591f4a58fc1486a6a0fa5f8988352840c34839fc5deecb)
(br 107
(k 6 9 0x21e7bc3487a4c879164d48b7b843a2f3d1ea7bd3636111879ee8783a147b91b3fcf70e67bc1e1a435317aa644548aa267bbe5160bb153e50ef3)
(k 7 11 0x8fa1af9658f979852cc6221eb173e48692182a643c44cc860a47df30714d1f33d4d50a21b0721a9acc53244cfb20cf711222838f647df2f343bdc3cd16445ee1ef0d1ee789f31b0ba4a9ef111eef33f88ac6cf73c47d93129a869319a9edef1122af3033a6e1f071ee47cf6839157994d0f70d8dbe50ee7))))
(br 101
(k 7 11 0xf522eeb1ea759ee265fe7f22279a16294eb8b87ac147aa2643dd7172264154af37b8f93aca50f7889ea45d21829f42761e758f541515698f524305435ee997fa3c7a94a49c77cb4fa07d4d9d652c7cf714a2962286a16ef3d83acf591a0a85c3c90bbc7a9221b54b1749a5c1ac3693d414faf95281b47d82c3c1f67a5460a2144b4be7151c5dea48481c1482905819a62448520d47171464151569a65fe9f)
(br 107
(br 81
(k 7 10 0x8bbc4f91117cbcc8b8f345c548b9f23ec8fa0e7da2ef94f8993edff3d1ee45507799117f89f14a83bcc4453eff3d62f2d08b9163fe2a1eefb83cbcf94387dc5c4fdf6f94992545c8b0a21350efb25226a447da653f0d)
(k 7 10 0x39c75a17070ff88a641f5f222c7d4287d10b7c9e725478236872560f0d4ca6c4392f22a96a4b4b3590d7b91b1a6459743eda61179ebee368709ebee22f7428f51ea27f177ca2c7fb4c46c69cec8b88bdd1e4f4f73d48187ac6e460aa4e9ce0e1ac7fc852e7bc35329f))
(br 79
(k 6 10 0x3e47b905276f747946a50878d90d51bd43d5054553210e7b0f64d87b0f687414fb3345c8aa621f67a991f28abee22ff)
(k 7 11 0x759134947d7ccbc42886bee224c8899f49947bfc45932e710e22e877b84be1a7ca2e1c47cc35f64ca1dfea3026626e72261edef1f10e2471310f3b3dbbc8b87b3e87b42d32ff8883e932ff24e39e262648ca42829f5fe7b14a898997fc2c1f5fe73a6c485fe1f4e58591f8bbae0e97)))))
(k 7 11 0x44422e22d70ff264f388b9c829fe3fe2265a5c3f875c1d11105445eecb4b888b9c88b5c455ce414f56b9053dd2e990a1445eecb115799ea82892c151378a3d17170419e3174590520b1725d969f105475254b93b3de220ba454de0be3dcde5d6ba2c8aa4e739177b9fde61ce7f24a88a5c44d176b91b45dce8b4784ce0e45c9a85d9ec7d1d7ba5d96f9))))))))
(br 122
(br 70
(br 121
(br 99
(br 88
(k 7 11 0x45c93a9c49e123ee16254a7879ec3ee4e524fb8da6642c29e9b0f98887dd6321cb4d8489fa9aa49765aa525a49d2d8588f84853cc422e9b190c347cb61e9715f8b82f91f1796847d3438d1493b5e12f9)
(k 7 12 0x969bcba2551ea12964b83da544be82509762aa7030a3d4609593c2515051a44479c67b172624ac3c3e86d47c4d4e0738a94a9522a1be2ea325a9a9de464de30d1f1350aec4393f454f98988951adc43d0e3eca7519154a8c3097b0cb626a9))
(br 91
(k 7 10 0xe53e48dbbc25d0946dde17717425f33d07cbbe364fcef28aa09099ea6af95d8f92a4a089b84bbd2f131ca07398a5b1b212bb7c91730c73109729de9b4bac44489754835e133f47c5d8d79fc5df245dcaa3)
(br 83
(k 7 11 0x12f092a4f91caff22a1fca39392e2c47f25c3e65a8d9157da8c8da668bb7c5c5a9523f8a952d1626d2eef1157d8976591623298ac5de4b496d348aa624c52ec309796a62b1728952c53154c3c878a110ea31012852a23df33d24e96c4c536329a8f951850cb62614a952026d25af99edbe2e43c84a1e80a627ccf450a543892250c4ddebb)
(k 7 11 0x45c45d6a5489558b0c4aaec588b143d5245c4a8e5202955a9523951758a5d8615245458a1c80a5d2b1725298838cb6268ab9576ff12e8c897808549168cc3d6210989a1e254b1938898ba3c43c93c2562426267710f45e7a22f014aa262449b58a5d76ef042c5d16044a548151c5d6a09728e12f9588971194b9f28aa8d52d7))))
(br 101
(br 139
(br 88
(k 6 11 0x10f1528b1de4583b906492148da1f4d54cc40bea695fa2c345dc763681838aee5af90ef3dd0e14d54bdd1e40c8b53a945b831be481254398c23eaa51eeb)
(br 95
(k 7 10 0x29ca9262479cc98a2a1f2204be632628ab0d528b202489311f54e0911abe41c50e489b53ebb0e538827eae5f8a898a5b571131773b378a92fcfdf2a322a28e8217c6b10d224ec9d97c870e64ecd6b70a6c3ab8611016190c408e3350a66188126a1461a828a9669a30c4f9875109f5194e7913e8b09a9b4be879294c60693b945bcb6c297)
(br 91
(k 6 9 0x7314e4bc4c1cd5275845602a927d763ad134b9ac5392e8714e5442f91f313ad52504379419f9de47d352ef7)
(k 7 12 0xf27b92a971ee4aa9c7592a7baa4095939cd0f3ac93a8c548fa52bdd1e44c9528c4993b50e82f74b94d07d38a764321a8a92e819bc174fa25ce36153ad42a454a8d1e4b85186db0bfc1b626519bd4e146455274b54aff438711f4244fa276971b4eb389ac950d619e6e2452e1f28f37a8c8ca6a2266e1d76f55ebe115388ba395326b4ba1d3ebb))))
(br 127
(k 7 12 0x3bc5398c870a53e56229cc6438f92467ca044c61a3dd039490eb124dd45196222d4e6193140cef18d6a71098c0d0e18d6a61a14949de2533f48e1a3bc5ac364e4361e4c429cf72981d8487a2a0874f946bb2de823e43e91943e63032630d53838a5481a1af723a8aa1aa35a853c3c86bdd874d21a50d154352948877a071d456823bc5f96e36c0cc38bb28e7e459ef0d2a6623bc8aaa60299)
(br 133
(k 5 6 0x1364b86758bbc698ba152d38992740d62b70a925cfa25ca34c90f25d86bf)
(br 124
(k 5 9 0x81a9c1d72f8989785da7e7643a9e3610f2f81afc2de3616f1b4ce1aef)
(k 7 11 0x728d30d67f4fc6d1309997c0c49e1a4be06bf25e14ee56192f0914cafd3f0f162988539ed3178861ad52e25eb514ec32ddca10ea714e4cade06f7038afd763dd6a46c4cc0d6e40d62ef0a997a264be1a27e1333f80aa4e511625cbb4ce4f0d5f845aa45496a294a961a5c5484a97e5898e1aa717e29cc62ec9aafd329f878b716eb512a5f87758c3c5b9625ac35df23)))))
(br 91
(br 166
(br 139
(br 93
(k 5 6 0x4248aa84548891b54e870f93ad4231d12a3039be542b1)
(k 7 12 0x9698e2c64e0d697225ef2b22a4b88728c25bdd1231c36952789124bbdd1e3dc1b4febf112a31625196c3c4a97b915518bf1a47d4b9ae7f3b07f1cc54be438a03155f8f90fec328d4e27c4fa8d1229d5f455239486b9acb1081404a13fafcaf9f244a8e7e2a454b1c359ee4057e7f0da4f88a935527347c6c58851cfc28e7f373bd4216a1ad2e7110a548e64bbbd1eeb))
(br 127
(k 6 9 0x3e54f0831c546b50872fe061edee1363da05465da9c2a5eec32623bc2fcdb033963a2853186850b94369cb414062a99)
(br 124
(k 6 8 0x23709236bf23e8d91b8490928cbf212b125d7c4ae0609b77ac453946bf8d8bb28c9b35c28d07038fdaca09030db1b5391f46e1287)
(k 7 10 0x1ee46ddf010f11864c94f4b7b8589e2f7938a5cc477bc6370d07b7b8bf3dd3214eb15a88fa7e72a8c5267e8f9deb12fc538aaced3f47d123ebde830309793f5f9eea90a98d8979fbbe023acf71623ad7ee58492f14ebf12f6194e4f0b5266922c54f3f25e9f22a84c7c29cb58dbbe1b23))))
(br 141
(br 76
(k 6 10 0x5397f03091a48bb98c353d1d68a9318684057f239eaa4398733c4a9203151178acf4d63ad237b82fa254619c38a8d7e9f)
(br 139
(k 7 14 0x13d4c506a928c98a9c75a84a8853922f94342c5f32d456922c4a1a28eb48e7a3bc5da0c5f93750912a3206619465da9c52551409222ed4278a7eea5d09f5a8831ee2da9c9f488872c57629c4fdf2759bc5f1f2bf1129f519c413e732a6be15291418a77889f1625faa6462fc539433d368a123dd614253a92a2c35f36116213e54cc46d15251c557e2a49f47841a02564966187cda5599bc754285)
(k 7 13 0x2fe067298e77c2458ad43ad625fb0c14ebf86884afdca2c67e2fcf74f85a94f3d16b0d77c8c27d6a27ce53bd03538e527cc761c74848b16182fd86a93be46750819b54e31d8614f0d212e53be4607136a9d097ca1c1ef03538a93942c63b035a86397f0b44d863be1329)))
(br 151
(br 76
(k 6 10 0x24e28c9b819a62a4479b5ef311ef230b64d8a934cd6225473f206868478a334d4f312069fc055272c549a93e40cda549caeb)
(k 7 15 0x4c51516a4544f2c4eb61c2c39662a8a931d0b585885b0ca7368e50d328cf7a5a4f0d24f0b0b11c56a53c0e6230c53987758a8e51df0b16b0375ca425a7b54903a08a907135962c7619d431d8628cf734d0353a1c6392d7ba4e49d039893b42c2d8d66d146899f873042a84e70313750b1c9fa5a4c541ba9caa38a827cbaa8e8296c2df22244293e57d528f1de3788f1bcef10a37c4ebe4552d9ba85d717))
(k 7 12 0x13d4b51d21642dde80d3c518ef40d627b8395627ba3c2167fa06b172a6e52b50c72fe1627eb17f8ff7bb0c5f8ef3690d919f3090c70e6975897e12c5096dee216bf1034553e895182862ac717f3f0e22850af73588709f44a8c25d1eb15dc5c778d31b4a94388aa7d460a985a8c849ac77a06eb5f82d93f35c5dee99))))
(br 141
(br 76
(k 7 9 0x27c255362474342c80b4d3ed722e4a9ee255ae21c95548a953b0c77a461424aa7c6d14643a262ebb1011465da852a1176b90e61a8516454b0ca485cc485a2f01549311766d26aeb2164c5018bc553ebf)
(br 81
(k 7 9 0xe51ae7ba7c53b1c21b0929d8ef905fb94c75396a13b53afcc77ccbc63c2c5292a21d1223c4a906a90a137aed8e11ea911d4ad155aa7dae12c939122fa4c7ca6f3b5382444593e4755f729c6625f17639949514935364e4b51d9dbe57f17)
(br 66
(k 7 10 0x2469f18e31d4a5486bad41e62e52b0c4050ebb4fa3c0d6a56389f5d8d71ee9f22652b1d86a1043a7d7613eef35d6a9b1237b98e10f1730d5220c714f90b30c439871709f399866d09f21ddeeb087779ed42bf)
(k 7 10 0xef4faeca71de4bcf735d3eb509f879ae2c4bb4558ec305dcec875389f5f8930c23e84faee1253cec3e94f2f63be46197e6b8c363c2c17495539156381e53e4a962c3052ac506a75a8454f941b1c808e645506bf5488730c106a743895619b429d0ef920253a257717))))
(br 76
(k 6 11 0x1369f13621af74fc8bbad3ed711e1e280a630f4544abad3e1eef15389507b7ba9d52c315221e061ecfe27ea9759151d63daa44ed0b8a9d69f518eb45498a02a927e75a064350b8aa8516bf)
(k 7 10 0x12a47c5ca71f21bcf9478fb1f2759f7176b854bfd172067f9ec8992d49cfb868878bbe54eb111e7b87ca2a456522a69aff45d4e2565853186bfc75c5daeb511d8193f27e63c9cf63949dbfca0c2e2a47ca6c549dc4c9da9c4364efb7c88b3edd627eabc0d2727617e1715085cfe2a4760642cfb93be62ebf))))))
(br 62
(br 91
(br 142
(br 114
(k 6 9 0x53cbc4f92ef710e21d3653b0424b035f8a77b8c627ea70c153bdc658f94c636bf8ba441de81afc9c94181bde763bca718d0e46c75a7f2f8ba8421c7fbdd4240c9bbfd82206873de8299)
(br 124
(k 7 10 0x4dd7e06b11035897e2fc8d92581ac6be63053d0b1b5092f236819ecd33fca760a1c4bdd64fd2f818a14dd2f8dc148184ac9158d342452f4f92f517582c69b6916213eb127ea1b4d64488913054e58d463717)
(br 134
(k 7 12 0x2963debf3945c9384ccfdee8d93f15f449663dc6c448f65993b52d2ef734e72a10b327e939674d7ba36b127e6992f45cef8d94b2972f2971b13b50923397bcc49fa0625f5d9392f25f0327a3dd17b4c6e6210689a849b2267fa645a63681a262766f1674b7ba9e72c1)
(br 64
(k 6 11 0xb31d6133397bbbc75c5c19dd63bd67031d634cf759c6440d4e34d033dceb4fad43d91234d66c724e2ce7e49c658f73f8193f40da640d01207397ba5c638f73ad1b8b89726c4d94e8726606c1)
(k 7 11 0x20a911038289cc152f5092725e5fc0d326713282b4c8184994f035fb0440d2f50982f704067eeb40e0a27dee1eeb30876388781a6d823acc70ae92544e83034db05625912e1c53e3bca5c0d3220a9f29c7b8b323ea089398c0d7e994888dca539206bf236f71035f90382882a770322e4ccbdef5d5084c86f53c0d826d)))))
(br 134
(br 96
(k 7 10 0x12f236ef2371912789c24538f72c4ef29e6244d2f1eea594b97d3672ff26244e7244c77cc5330b0b1639ee42e4e1fc97962738d8b15dc5c698979cc5f95f4bc97398d824e26a125651636a711339a6e4e44c8bcf489c9d2ef9)
(br 88
(k 6 8 0x598f6f70f947c6c3e5364991b5496c5d83d966f7b08bb40c9e91793c6cf7a6a449392729b178493d1667cc9e367b9cc46d3e2ed360f659d84539974d4894d0f67cc6d0667)
(br 80
(k 7 10 0x4149fcbcf710382861a5c7b7b90f7f2364390346e0a4151b7ba0c5f8bb8b94b7f9054a51b7b87f2367ba066f0da59d2e5ea712e40d7e40cc79792f7bbbc49df240cc734e5e3fc82cfc61a16973e67313)
(br 72
(k 7 11 0x1093dd0522e9491b52e628497444cea4be2e828f713e4bc14e20e65d8f69f25c4b94eb32ed848194e82927197030f953c6d7e11b4fc5def4d2167c91b8282ce5f05236f953ce42fe7e32dee4fc2ce0b1b3de7217f23848bf3de6299)
(k 7 10 0xf691a7c4fa5c2ec9736a644f9323da4646df21eecb4baa432c9e7b90334cf74f8919f31b40c59bdc7cb4d525c4b310b7fa56994ba0425dde27dee1de65a5c77a3c22e3da3c977b8a7439c5524fc2a4bb8b89f2a65f1b0bf91c247fbdd3331)))))
(br 150
(br 84
(k 7 11 0x3d9ac870f67b9175460a47d7e4c4f92cc829ed629118e5f8ff45dee3e5622c4c782a7c47dfe8ba163dcb19f9667c9011627bc5e9a1c47cd443e4e2b118f0182a3c61a028ba2644d1722f514060a1ac197614e67e93afc4963e4e5019fc161697)
(br 88
(k 5 8 0x23675b047b9d65da7c46e4a42d82b316660b1c45d0b47823e2e7349e36244c17588b9cd8ef9)
(br 80
(k 7 10 0x45c25e02b31224b976ef22685a2e82b1c4151345c89a2f3d22e85c9d2e813943be128da0a4bc8dafd052b88718f0541be4979de45c7ca2f3729c45d2eef5f9ee3bc3bd2fad86b9fb1e262cc4b97684c5cf926e13eb689b1e0a6d)
(k 7 10 0x4bc2ec9b25dde63c4c779ca7c882be4e54d865bdcf92167cbbce54b8699d72f0ff45eba4bbdc12f1738a0223d3f40c153eb5039c5d3e3fc59c2cf912f175f8ff0974fc5dee0455d9364bbbcc789821717b0acc12e7597717a884b88f7597717b0a7c538a738917a8be60a91))))
(br 158
(br 132
(k 6 13 0xeb2cc1b54258b1c284b1639ca1831b77bcc75872a446d304b308165a5cbb3ae8218275a056227e6d2cc9da5cafbad3f1722e13695a96978f92b26e4ef9)
(k 7 11 0x2a426552ef91c6c758b1404f993a361973108a25d0254c05ef171d6136eb3ddde6382667f231ef175484db04eb34df31313f89a2e47c75966809a72f0da14e6d5986d6389f1ecc350cb5a5f5154cfc5455206f48cbcdb178d82a6473f0a750a032b18697c5def05))
(br 166
(br 124
(k 6 8 0x13f49c26c4bd2e124ac7b1629b81c7c4952f8190575c5c45e629c8b0c95393085f8c140d63254e6d20c7174944dd625fc264f1b)
(br 130
(k 7 10 0x4941d6f78ca4aa90a98d82a563197bcac8f892966a91b636c71d61d6f72769bc253e3dd863dc8d9eeb3232eb58c5c9c8b113f4bd53519293705f9f9fe8f9ec244961d6632ecb8ac33f308bb2573f3ba7c8f9d659ac63303)
(k 7 9 0x1531b1ee3bde70940c152f78c8699ef3109f29def1981bfc23675997039792746c27e3625d97035f853acc46d82599d7095889727c938b525e523ae3281081a7e522075349e6227e326d246948eb8caa5ef17)))
(br 130
(k 6 9 0x50d3e599373bc8c4f98e59c7c1d7099b880c8e7e56c53bde5f191ee34cb0bde473927e4dd3b4bc97a773f819036984fe066391f13f3f599f2911664ec859f97663ac61325)
(k 7 12 0x25e7984cc0c5f89997c9e1624eb14bc938b14be06c1065c0d7e97b942d4971249925675b0682f78bcc4305f21d6f915f9797e58c0e2e17f031d61334b81dac8f85c947f9033ac3fd1781b05623fc609d70b5fa5e13eff1d7177bc642fe161eeb3131af90ef93964613e8584ca5d96bf1324eceb07f22a66824fbdc6085b1ccc72ee86b18b8f918eb179885afc4ee06639e6918c77cac64b09)))))))
(br 121
(br 99
(br 84
(k 6 8 0x465254e41ee1e67101416362cc671ec43c6e1f4d27e829621f28f21c82a1e7ba789721e7b3e4e625497c3c53e1f0544e732d)
(br 88
(k 7 11 0x1090f70f0fb8ba5e0af4d12f4c4f62154a495675d87c6447a328993f23e12166fb12abb1ee1e3ed130fb47c25f32711611d261f2731f23892b5d47c2c8584aaed2725620e4f5d848a6c644ac941c485aecc61eef)
(k 7 12 0x348f625c8f12e47c2c809fd8625f1942c425199ba024e4a6c652a7f11945bbd82a522e46e5e828950fb46d0f3c87b4aa26c1939134141c69a44d82958c8a6c6c4ac244ac3c2832d60c4ddea70fb8da2e17497c9446cbb01202848aa959390543c49e0287cbe322bb2f143050ba24f5d9ca561646d090953792f0b093d0493ce52a12260a627b12b419ec3ddeb3)))
(br 119
(br 93
(k 7 9 0x4c94b0943c488f6202b34c87b52cf48c8c1504939ee12272a1272c107b5092d60d061e2a64fe83270f61ee9b1b27aa0c5e02950f6529822947b143410ae12aa73db065b1321212c7b1829b878879ed1eb1)
(k 7 12 0x968f99ea5c45d0f478a0c3d0b27b094052eb509b2628f87ac4a88a6a0682809092031b44df213187a2d6209192e8b8ba333312b3990944d3644c973dc9c7c93925f4b4587b12a89cbc96be4e71b2624c67a5353d458f70f60a9c84a4e29d1716293d3452c53c8e033d8d893c24a5c2d2e1279c89399ca725e82950d23da1c49e6292ac436a7229725a08b584891264b198cf61eb3))
(br 107
(k 6 9 0x7f5285887db052b2753c5c30d4a42d2ea91524252e45e66212a7212b193be44267e2163e67a7f938939523fcfe36b3)
(k 7 11 0x13d61c5c4b5415a896a62a5262a961b944d8be2a5173964a26d27282e54aacc43d523951722e2d5ca44d52976184a9531712a89b9576ff2662c64e4b5ca495191275992d60d04a0a5f31878bb2365d974870fb879135dc6444c872c65a21c87ac69aa90e64b857e9af92c6364bcb11663e4c1398ff3d7d87325d9653434cf5135dc9e2ea7))))
(br 101
(br 119
(br 88
(k 7 12 0xae893a6c3d0b11621e9f549f22eb0f3dc939eec1ae893236f921ea9a6c5d290f91d6938f998d744a93e49d362f0913e8584a9830f8b9f3251034588b408eb46df31d13e48cf91523dcc4e21ecbb126b522e91a2e9a42491cc5830d)
(k 7 10 0xbf3fc4ed2e7589da5d7e1c448bad2b171fe0f29f2562e2161ce2e7ba3c4ee2e85a5c7ca121f2978ba1d82a522e3fc87a167b2764c91b948972ee2e9f5faa41ee8f25d4a26c254f78ba5cde22f2f2549729a214978bbdd26b5))
(br 95
(k 7 10 0x48c5c7c8812546340ce5073498c131c5e4ea7236818952065da7e2e3050343418e2e959390f40e16b11131871b7c896c4d0f24f0d919231ee93cc5033e5fe3e433cfd032061ee7e97859231514f95161a5c8da06f927e244ea46cf74c9031b4972445d92e714f818d165f58cc62ea9)
(br 123
(k 6 10 0x23cd31ca435fe5062e61a9c1fe2c2938bc9cd3538c345d2eb511e22e7fa9c8ba1a8f93ac46184ae1e4c61a8f10f988f6a77f84ccc425a9898d628f21e9fa5e2ea9)
(br 127
(k 7 9 0x54aec54b4c2a6562a61a2a62f0f152162b5868b18bc9c818305370358a1c2a61e0a98bc3c8ec0d6212b87a2f512468eb4d769f1622a576544969059ca62a987894a3b518190d21c3061a950c186cbcb0ac64ea7)
(k 7 11 0x4f425c4b6a6a0b06c3134bc91ac44fdf261857cc73f17d62a912345a064b86d0d6975d881ac61657d2f11b80aa30520640d4a46cbe20b3d75ac5529f2161870520b0b217175a87b20ac35484c5630d39461c149589ea629b34c3193218e9b2786c8c4aa5e24d622c553175382960aa9086cf6464354782882aa62ebb21a18d5f2a646544a8aa60a19e16152a51525f262eb8bac53f0f)))))
(br 96
(br 139
(br 83
(k 7 11 0x3e6367325c37aec9288f9e94d55e560c647cf497cc43192f39c95f61f258a0c730b1398bf63a4c9e9ee3ed3f57d62638d86321c5f9bd772711622eae3dcb13388ec4c8ebdc7dac51e534499164f1ee730737dc9e5f190f94bce608fa687397c9c42682f79d94d2c50f45841c9c7c9ce3618c5f9bd76ef)
(br 89
(k 6 9 0x18e9323675976870936384392b0f6b84abdd1e3dc732ed7e63085afcf74b8a0d0d530f78cbec176a33d0bba99d7274a9fc0de953f83acc637a551e4b87ca8475d050eef)
(k 7 11 0x8c92f44e168b0f78c8953dcfe11f1385a4c319161c485b5c8da168f49ac47b84991ec725c7b92b1925e1cc974a9ee7f52863a543ae3225a86a3ac785a3d62c312f3ed0b0e24ac6d2623a85a4d161067315731a2c22e320e6fb9390d85a4d62bf1137797e04b95d2aef52818d7e4345777a5562bb)))
(br 127
(k 7 10 0x11d4348ec0c4a9137c9137789512a475f2465dea54db4c4d8a52c51e1ef0d1365ab952ec31161ca9710e8b12e45bbd42bf043c651d818b18692772913163191323d9630d77aec4381eddf139692724ef9868bf1369911e3da1e3a1de23c5f86f7b9ee4f0d05730c7b4a83dc9cef40d7e2567b7bc669a0f721e1b190671cd033d8439dcf940d3727266099869ce4e81bbe5ea7)
(br 133
(k 7 12 0x3386f4bbbc25af952881a6d6226419d36b121b2f1254be4e1d46396831ce61a9559b5c9da5e1ec8da5e6f020ce65a754a8978104ff2d4ad7c1fe724d92e4e5134787b23c9ccbeba44e3b3b5288b0e686a3c57c8e86a4d62c710640c86b1d262064a94163a4c8b50897134ae9f32524e18e5a4e61a951162858e4bbbd66bf)
(br 145
(k 7 13 0xe52ec4dacc7288ca550159bdc34c7f59849cd398c361ea704acfc2be954d9a695c3c3dcd33dc056616243c25f210f4dac44aacc8ca9e1ad70b17c90959a1a394f907b4a94f0d9383ee9a953945352a49d4f0d8cafc2c57e5353b0e64ba6cb153886962bf13d8da1e1e52f86acc1e63649d1324f0d97a9d0eef)
(br 124
(k 7 10 0x24e49e06bf21a8d9254760689b1ca1a4a8f92786a2631cbf2cca78dbbc2c458d1e368987d91b43677275f81a73b8ec0c1cd625f90d9dc9dae9317e3bd6635cc74d89b21aef5392721ad71a614f0d8da26c74991b0a78ec0c2857e53c4c639a6778d353c350f2f113639aec3)
(k 7 12 0x8da9cf721a4e606d724a9388b46cc63dda644d36c70e54361e89a36bf2061625fc0dae17f0344d8e206d37b8e507ba9e730d14f6b9ee5fc0d0f3b0e5435035f892d3492a273b638879ef1926c81a1ad353826d66d714259afc52936c71ee2730d40cc793936a71a6993d8b31423f936c7166d321e34d314661a34e06a743cbc29e1e2a64dc3d13638a712e26d4f0f72853ce4878a125ea77bc661ac3))))))
(br 76
(br 151
(k 7 10 0xf76b90f3dd4ea90539fe1a14e934c4eb8187b40c284da7f3adde0a71fe7ec313e61bac10e7e7b54afc19cd74d83bc3c49d0d33afc8db5e164a5314049ca82436629177961252910ef5f9ef312467bc055229d1d5047b9de53cc5a6b3)
(br 141
(k 7 10 0x35cef919ec829ae10b237793d13d6bc15a69f22e7b8f721dde3be066bc748b9de6bc2c77891c3cef0954f505a19df174faec1fc8baee8685882a2ea713d8bbdc7bb5d52c313e23ab345e4e436162cd311fd231771742dde27cc327a77a1b2307f61c5c98c2d52bf)
(k 6 12 0x1eddebf0bf4f84fbc52345d2a72aec3be468ba1643c9f3bcf229c69b5e0a20678bbd7e42cd3216ef3c52a414bf25d0224685a45cab323e30e1e1df1309f699cb0f918b327e87b0c75a7e2e2fe16a9)))
(br 71
(br 141
(br 139
(k 7 10 0x27b013c4911762d61627a85244bb77a7c4bcf993892a7ab33e42556b4d77a9c29cef989511df4d4f602255e2a514d1f2b55398e25a951f325858eb10af938842acc4fa1abb77ac41eeb310d58b1cc631c80a4a53accbb43838cc41c6632d05f98901529d73d0c752c94af8bb3ae1e5f8bf35c9d896c741d353ea9)
(k 7 11 0x4052b202c705ac065eef3943dc7bcc56a0e277cc5630d25e1f71918ea934d3e35d8651cbf152a7186d72a2698c38c841a7d52c79f8a92548ca9c1aeb52a6722c4a78ccfc48a327891953ace1b05043aa57e10eb312a89962a71662beaace54d53cbdde08580a9493886cbddeb10a89c501828bf14f38a0292c153e43aa58ef91ca7784aacca95f9ae2544aa9486ac482aa58f0b))
(br 139
(k 7 13 0x8b0589664bc2e5a78b1c52962598b116252b0c2c4bf8c9de9f458b1294b37d88288b5892aa5102ae92d4aace170f14a7c8b11f33b162fb5397e4ac3fbec5fc2d6727041632c35a8792a278c14870f243bbc489e29559bac2c53e72877acc4fbad2abb0b3162c72fcc6438c743cbb3ad3ea9)
(k 7 11 0x44c408b12058e77c3c5a8b521e1ee515112e9b34e1e548d335e5629cb3294b112f3d8a523e7dcfd3ea963c143bcb52fc939deb1848bf16254b1e26f9166729275f858a9458be5ae25dde1665497e1f30958d7c29497ace1f0502890218d235f598b33e562415532d16272c758f0b)))
(br 142
(k 5 7 0x1ae508f71debf4f9b410eb3778979deb31deb163be448877afd42e5)
(br 166
(k 7 12 0x4052ad72a49f080bdd662c57eef05719d5218619c574faa57e27cc36b89f1194fb5e562fc7b8fb4edae9f8186d0f6122589ecc359a544953e61aa58f050ef4f8c309ea19de9f368a19de9f2c448a4e27ddeb34a81a57ec3092afeae871ae17d7e9f54c5c778a113e43aa4509264fac58ef9)
(k 7 10 0x3dcd72a52b394c718e4f90eef0d7a19a651cf710e2c4574fafd5235e5625e545873f63c141fcef5997e2fc4aa4e549deb397893a54ef10ea9588a12947f1ae5f90ea9618e520a6d12a368ff4325220e62828bb35e02a917e59bbd3f17)))))))))
(br 54
(br 91
(br 90
(k 7 11 0x1050f71ee6b548f70812f9c52e25e779ad32cb1ee40926a71523ac4b626976191b47c75c5c699d72f22e45e3a475f31321a32dfe4bc9f14d409331d8bbdc3886127e75cf50223e29e373f45de3052f917152296714ccbc8a9d67c983130e278c14e68f10d1323ad56132eb97a371d89830e63174b50d10d7f84b9a4c38bd347791728298a4e071d7b95114d4e61a81bc60a89)
(br 114
(k 7 12 0x53557035f91e1568f10355afe2e22e55afe121f31b40c1be2e8d9a64750d81cbc0e7314363629a97c750d81afc4344fa5f315362e0df031664be634b8ebdd4e9111d438c1505ee0d65861acb14b97a3ce2990a793f173fc4ccbce6073539414cc7453bfc4f52d5051d4889f4bd1d39c5dee09bd3647091564ec7cc6ce7170ab48a9d7ea1)
(br 97
(k 6 8 0x97baca4c6cf759a64414bf9f83c60b3d8d846d2378c15eea925e216eb46d7e828837b91b22ef71ee8eb1e26a1)
(br 132
(k 5 8 0x1de0e2bf20a8f4f8ef59a4459a641f33d17f4d489354f44153e7cd34e6a1)
(k 7 11 0x1150a4c6d664fc14455fe46c9f82d348593947e0a4c62b5d2623bc32c0d7e3c4c1448819ef494c4819def1305661de7350c74488911cd42244a19389908348a843ae0a5fa7e7e26250c5450cbd1313525f1d81c14ce29a9ea3b2729a8ec0d8245430cbd051425a57e1435182c74979514fcf6360a8cf60b2f0b3259d69f1222253226448aaca1979518dc75ef17)))))
(br 96
(br 83
(br 74
(k 7 11 0x1bc405172330d4390d45cde7308bcd61a69a4c43e6a939de4b449e730d10e40e9b197f92f2367d8bb3ee824f2064657693d4e2e1775f7995c44e5a4b61a21d3b21a7dd36323dc87a1286c9c39bbc869af35919392ec9ec9de67b10f48c87c5e6ac322e1f6f344c93c5e7a1fc6f06f8ba3c8bb5e5a10eef10e1fcdf2734e1af9)
(br 114
(k 7 10 0x77c4c49e5b0f1139683d83faae5f2786bfc8685fd052f30e5a10349e632f26ac3a6c5c8ba26f90f77fa1e0f79d90f61a2f1b4be6a3dc878872adef2f8c8bf2a2f70ff7bce48bc6c5991b49996284f61ee5522e7f55cbe4f1d)
(k 7 10 0x11710f0f21f133dc24c8f63c9c978ff8187ba5f173cd8f191766391722e8dcbdf27f12f819f2d309a10e651348e44cf75087bc5d1eef10d0d38ea3e2643caba36979e72723b033c91715645cde892468ba5e48d2f45e3269a4deeb5)))
(br 85
(k 7 12 0x93cbc69c4c44916870224a18bc9e5e227270bb89c5d1e43443d1752cf44356a8b9d681cbc47913133b87c903979bc8b43bbc2262e2950e295391425293c80a127f8b38e9578ba14fe43489b9472bfc3ec4be9a8ec650a2bb2f15358e3213489a0d364f1747bdc81847bec329be4e1de915093d474a69178ea444be2e8ea1d0abf)
(br 82
(k 7 11 0x939177b90b1417bc5dde8f1ee42c4a9fdaec303bbcc1f2953fc5ddebb087a16f345e5e89913499093bc7dc5c9c93949c2d2a46d1320230e271d0fb7ba2717039cb5391267d98637ced174a91724cc389c2d1ec7)
(br 80
(k 6 9 0xf707f638d325b0b1bc8b9fdae950feef22e8991377aec45cfe4793222c7f116ff42cde127979fe733d90b45d232173913b93a468b9cca09f61f28ea82738bb9526bf)
(k 7 12 0x39a3c45d0b47b0c49d0b10b80b4dae5f90b2fc44a1dde30c873bc1cdee498994250ebf0d386a024d612d71194250f63893c25aef3096a334d1d7359790349d090f77da135d4f477cb68261c5c33a2e22ceb45c33c9d7e49c8bc341be4e399872d639390c7350c618e6b2d6bc2d2ab3)))))
(br 101
(br 90
(k 7 12 0xab12a08bbacef2f254534a53ae2ef7498d32828ebdc7f55bbc14b2d698536c298c361e0a99ec3e2e2564e24e8bcbc1d72f4c9cc49d1797a95de09397a648ea5e465317f8a9152578ba95ee8f1e68b8f38992a30c7f42ca98292315717255de2acc3257051518e84ed4d50d4aefa08a961c5dee971171272f1fe49ca98bbde6224e54c5cf91fe8b9cca5478792561aa7)
(br 82
(k 6 9 0xff22e87a5c7f842aa44aaee2e9f1177b9a63dc954b813f1735cf4955dbbc209a60833123a9c29693bbd2e21e84bbda6394ef09777953177b9868f)
(k 7 12 0x78a2e951174891730c21c9f489e30d4aa9c25cf76188b99d091ded323a4c62ef708f12f8ea9e1e34d0325dde3bc29e3b035f849cef98c5deee54883dd0f4bb0c85a46f122e42c6f1f2a74788b94e5d4e4539278bd361a914aaac5f84793ebf8b898afcf7618a70a786b0c53a4453bc52aa9)))
(br 121
(br 99
(k 7 11 0x6f30c3bc7f508a10a1899013f89520250cb6168f61a941425d528c34aa9c5088b935879091f7173f90f77cf430e368792d85c1453a9e42d862025d8bcbd4a42c87a12ef0fea1232859de2164f014aacc5991e43a265352d8294f29cfb12d80b0d2aa9)
(br 83
(k 7 11 0x9e9fd561fdf72707dcbe9a0d27f1517db0e7b1b08f24e8d9fe7a89aec4644acd4a98d92f2124f6029593b5c9392d4cc4ac9e2e09eaee2b2772bfc4bc389f630d42958b919262509fc82a5eb512295599154c42e8e32d0ab9390e3ed2b4d72c3c5aa2e8d84894b3d3c845c6d0f4385d9f238cf51911b9ec0449c93a373d80acc5da852a264529f28f28626ef)
(br 107
(k 6 8 0x82a168b22e8d9fcb510ea912f8aa322a48fbe52eab061cfd2e20295938a92849524f4d0953fcf636b3)
(k 7 12 0xe52ec4a952255cac310e618912f92ab312e5484aa5ca089761c5c27b0f3fb955624e9513f47aa41429593b9576ff1419691322695849191429ec5d09226448b5505094aa5e4e14aa68a0a2f3d21e628f28448942a0a561e0ab5acf45051e50c4c7c89723c8b488995091b80a55762ed0f45c87977271014264e14b3d8b9fc2452a43c93c2493c5e7a9723649d1b8488b1ed4187a1d66ef))))
(br 141
(br 76
(br 142
(k 5 9 0x6bb0c77aec7b8f72032f7788717d4940480b4daeb3166779caa704890eef59942bf)
(br 158
(k 7 11 0x48c29c4d566d73bcbf919ec21cd324680bbd660873daa4ef5fcbc2ee6a548b335da6284b329cbf26af714eef15269b5e462a4ef35c5d953058ba7c539ae45d7e1ee6bc1517a187113e539ae5fa85313c66ac3)
(k 6 11 0x48c3bc599debf919ec1ae7bc9cd33bd6649cef5fcbc7b97e3dcbf8b8b09e33582a7c8b89535c59bdca72fe6a2fc9554b0c254a9619173bd760f14abdc4ab5c43bbd661424d5e295539352857f0d)))
(br 71
(br 90
(k 6 9 0x8b92f45deeb314a548f73bd263e4779bc54a4e2ea7054c141ce5eef5392f1e238a562e7b9192a50b20ad36ba7c8584ac2e2e255aec3)
(k 7 11 0x3bc8ba544f8499c62e85871618953bd1730d76a122e7793d2168bbc48ba16914aacc122b33e434977170fb388fec34aa9c1264fd34618b9f62ec5b24c7b53aa42034d8b9f63dcc725ea72022a298a032f53c750b077a7e7a42cfb978fb4f60a54531404a6a3af17bc5d6635cc70f118f018292a7f22e45dae63c2d86a5))
(br 142
(k 5 9 0x872cacc20b1735c77bdd665fa7c22ef77789f5d822c91779ec9f0de4fc5d7e31cd72fd86a1)
(br 166
(k 7 10 0x18ebb0958b877c8cf61ae7b18e931524aa1e5eb308b9183da84a997afc31cbf5091712ab3142c735cbf54b0c4485dc15421f650aed2a21c43c1430cd382b5c619f6f712a254ff170958b894a63177bbbd661865d9c4ef1764151561aa57e9f)
(k 7 10 0xf73b0d721d665fc8c5997f171170a1246a2549a70559cbc4d5422fc871ae5fc5c50c1552c3152699de94a6a50c20d7ea93bc5f92a13d43358b861a8420259599427f0c35f9c430d42a918e6bb4e0a9f)))))
(br 95
(k 6 8 0x40cef2a4a4a0277acca10675993f3f1de8b1520ce9fd360627ea9758c329ca13f8712cc61a851695)
(k 7 12 0x54a16939a6d711e3f87b9fc4f9af0b5a94e29d52c31ca549a6939030bf0f0be3b85f2562eeb34d3e272eb29a758fe294eb3bc0c395d63f9a727778729fcd353885a2c2930f49e2eeb34dae14a7f2061fe2f2711ea925681b4c4063a8ba1aef7baac43ceb35e1621ed70fb436c229a919893d80bdd5213e4750ef721ed723a8a86f21e1ea7698f740d0d45c75c2ddeb3)))))))
(br 134
(br 90
(br 96
(br 142
(k 6 8 0x13128635cb729e5f49227390895b9ae0f743d2655a254e551494e52e4782dd56a32325bbdc9cc4d123d)
(br 166
(k 6 9 0x51a242c461a3ce223230e2ef716e4794e77cbd123d03bbfc988c38bbdd124d0a73bcd79187c9876f233437f89709a1ccc6388d729cab273bc978e661c662e95)
(k 7 10 0x22ca4a047ba249690b9ca549ca92292f71fe8ba8d123dca34c9494e44bd27a4a724d08bc9e920e2ff9c98d2a452722dcefa484dbbc0e6efa4a9cf2272ff04098e5aef293174abe40f24abe65a3bc9792d7784acb52f6bc2c8da1e3bcabc2e5a9991b28cd7053cbcde7393c5e9235cef0a1aacf24cbfc5188f35ca71564bd4eef3cc5e637d)))
(br 91
(k 6 9 0xd23da5c3dcb1a68f182a3c3b9061dde21acf720c8f25ce2990990f738a5d961c54e16c329fc9747a044b5270be399472fa4a721fea33de624bc1fe5e82cfc829471b3dde289)
(br 101
(k 6 9 0x204b14c42548f3dbdc4c89b1fe462044dac458a55f2ef0f6584f21c5023e47b4aa9c0d2f7558f73d8619c53242c619c52a23a8ba4661c3c61bdc4abbd0297)
(k 7 12 0x14ef12c27920416317539864153e7111735cc3408f9589e29510b778ef12b173dd3e42dae2621fe4eef03c61e674f9de9b0954f9eec31ee0f33177acc54a1626c39ace4ed797a64254b304ac6cdea78b9171661bd4e2c4f1133312fcbdee1134d454f94c48a9f2988a91f6a5a069aa70a7988b0a9d03397f89f0e240bfc8bc6c698d34f838c5469a255613f7da6cd33dcbdaea3))))
(br 74
(br 96
(br 139
(k 7 12 0x28cbb1774d26a57dde2bf7138ac42ee6ac30959f65dc9c4ba4e5dbbe7a0bbb89f649cef9187f1969728ebe5da2927087166519bc6393d7e9af91265892f28cfe186519624f2ee6a24c8d9f66f06f5fa5ea9acc5da363f91b3ec6f3895f43cfb97aa6a71965d8fb0e6cb2ecc6b193863a8e174915330d0b4eec24bc6555c498dea325ea7a4861a5cbb9a84adee7325c43aec58c9e9b19)
(br 133
(k 5 7 0x2fcd7272c709f91e6f63b0c5f9ae6317e49dae99)
(br 127
(k 7 10 0x1274cc3ee4f4d0bb2d14e9d897a9d0e3ecc30aea7a6c6421d3613349df67b0fb939bc93a65464b497c6421e5e1c4b797e55a6c9d4f490a69ec7c8bfa69bc4da65464ed2f3bcaf9f7271277d927afbe493919978ef24e555fd354f39)
(k 6 9 0x978a73ee4ebf1860a397c9df6d714e23e8da4f094cca743bbc439862cdde24e63264939323bd1626576875f8fb30c34e1261acdae1fcd30438f65593afc9a9351772734e930f0878cbbd4f23))))
(br 101
(k 6 9 0xbf29c9f3c430dfe7788b28cbb11bb091b58aa62ef9091559523dd0f20491bc54e424a92ec8b589ec29d175593f3dd0f618848718baac7ba1ec311761a9d0248d0b0bb174892342de297)
(br 81
(k 7 10 0x35c9dbdc3ee4e8fbe43ee4e63c2c122509ee9a2443da862a2bea70d393bedf2ff27e7c8c78585fc2c3f97653849c9c7f2a57ef98bc6c42d272a57e1ee6baac54a4ebfa695b1e2d74488b9aeab12250afc63a2ef18a89f22e7db5c8b8fe54afdf245cf71a6a735c4fa445f98e53a85672f)
(k 6 8 0x4154d0a72a62f151f661a16524175e248d862eb30b32edde1fca95f9272beef53be45d8f630d022cd422468baec8ba16b308b55cbde299))))
(k 6 9 0xd32fd397f8b117ea98ba8c588a115f2bf4d4bac62e2fc1c5495352eb161adc29b17559175b85f92f171ee5fb0d52cb0912855659894c2cf724659cbd6e99)))
(br 142
(br 90
(br 46
(br 71
(k 7 10 0x1493e4e50a722aab2f98681292728e53e445cfe698975bcf44bbbd02411a6778cb3bc57d3e55c04f1428c305f404fe698eb5bcf44b92755bbd02591fe6b9ee4bc58d24525d69f05f4ba062e0ab2fa5c4f92755badde1869722f3110f97badca71)
(k 6 9 0x8da7c92a36a313e5b89f182b751c0c518ef0ee409cab74c87b9fcb72068ba86710ab7bbbd2ecb1013c5514f9821a67b8852062e9f5189f1a6d73bd32b31821828b3c85bb5d02a7))
(br 30
(k 7 11 0xcb0a19c52e25c4953ea35994e0fe2c52ec347a041ee774b9de30c2f8eb38a7c2f94aef3e51e34cc127c89bbd3646c405ae4b9ac27daea310197a36f759a14559ae5b89729c2ad1eef1de8b956b78987ca3c8bb2c7ca06b78291b22e55b0429cab6088139596156cb778ef5bd35ee0ab2dd824bdee3dca72dc5bb5d03031015bbe43dacc45cab7fb954689)
(k 7 11 0x4942ec93bbd568f1365391ec112f598779dcb3328b309b23dde59996923dcc172a645b8eb3dcef4992e4bcf73bcc10d34fa8d662ccd7538eb1eeb31fe5bbe42c64e9cbbd1e8109b8189b779661de8f2cd02136ef136b77ca14306925d9021969729c51b5c414f728d02b781851b5c60a9d6632cb729cab16f130972ad965356ef777851bfc47996ef26280addf289)))
(br 82
(br 46
(k 7 14 0xc142cd321e8590b0775594f033bc1df3197acd3235c6ba2c9f31c85a2e4bd0b45cbe2331792acd4614f0331d821a70321669a7c4b97658bbd975d06bcfd0f8ca1629cd7818a710ac3216b14f8afc6ca714f0f146d759859a8c496161fe368f3058e23d2f16653c6c58b2ddf490a760861a3ca3304fe182c73fda622e42c6ccb77be4464d3244b151877cc453ac63660853c3c8cbdc4892e5dbbd96e5)
(br 38
(k 7 13 0x2ec41b0c9b0619ed8e35d1730cfe37877bdd3e404ef18e6b9df2545d0eb322e1fd4e61855bbcc718e599873f186598589868563c6c21d66d392a3c77834dae21dee8559a647281fe2ebb4f885c95176392f42c928d34cb5cf706f3fc5d66a31fe7b8ff7c861bddca28c972442c62e854f87ba147ba5cbb09f23d0ab177b2c538ab3fd361fe6b98df2156618cb8ba3ca772857e166186f8ba3c61a6d8ec1)
(k 7 11 0x3bc80b1cd79289f1fcef8bacc508c74db0c30cfe30d0a194591873f16663c6c59b4e4a8f29a2ce720ff4d8b9192cc59b5c8593669b1e4aa30559dd2e1de97478a3448f927c97bbd2230d0acb14e4d8d73fcd37c8a10c37fa6c899968f29dca16447a9ca126d8ec1)))
(br 80
(br 141
(k 6 11 0xd71667293eb726abf10eef2164cd3c2ccc725eef438d33bd5b1df2f35d3f33137405272029badcefa686b98d3517f0b202418bacae6eb7ac8e5087adcd45b9def9b4aa317113409139a89bb1df2c3)
(k 7 11 0x872fc819ca27f0349d158b91561adc0ab8b9c57e40481a7e93c5cc35bd0c1fe5fb94b331d8221c859fea345889c0c89b94899eeef4c8c71135bbe587391a67789f21cab1c4efae863c4c55c0443956c19991316f0157416ef780cd49aabaef16ee54c860afc9f9deb30f7304e23f9deab276358f755844ebf3f2329bd75d6b78b838d7489cd5872f))
(br 88
(br 56
(k 6 11 0x27c409162dd2e46d3ebf0ab30c45986c11eeeb408eb4f87badcab778694bc5b90f61b05ca35cc31fe6bccc2ae2f2713f1b7ca3c47a06778ef4593e2dca1bfc8dbbdf2cb)
(k 7 12 0xcb2cc3be328f11b4f877cbd1b479bc4c53e25c9f47d7e2068da7dae25c5ba16a32668da0687a7d6644c4f9570f24f0b47c944f97e13ed74193124e7ba364fc5ba5f2746ebe87d256615663156ef2dc42e4e878979ae9f8dd249ac651f172165b8e530459add2ec3206759ee658c716e6b94f63acc7c8b732dd62dcf746d67171ca6388d9eeb759b0d2622e7731c1be5e85a2e46d274fd175bacd4665))
(br 96
(k 7 11 0x57d8e6b21c63b0c819ca992165b8bf3de2e6190e4cc8b21635c8787b0d36174f709725ed36b96e34cb77b81dd6f495f93532b310e618c3a489b81a2e2cc8f2869b72887266939ca8ba3dfe26481a4f175b853e930f394459330311543923175f90326247b9430c9a80acdeeab)
(br 76
(k 7 14 0x11640c0c9f1312253ebb0ef27e9221e7bbbe623bc8978840d3e77a6e02ab143a49e240c19cd3819dc7ba7e6246cf70d381881a6e7e771064da7c5f91b1473f4da0602404f144adc2ac3dc9b2fa48f73bc5197e3de9291988928d756e363dd13357881af3fa1893a7f172fcef35e4a1ee77a2e5b97c9b21d0335e3616f3f49c671def79793602b3)
(k 7 11 0x46d3ebb2cc7c9ca65aac4f98e728829033bd7e9f5d86321c40e3e47c156e40cf92a223da6ef17e40dde09a8f87b95560e547855c9d7e7798e5359c94858be13e714b84788cafd5165882a248f8da7d764c48917e414f744882c6cf747a7d6e2dcbf1f2339ee135ca8f0f9a892740d0f729317bb2d5621c40d0fa8a7f252c6a88a3414bf9f9eeb70afd24894fc6d6717)))))))
(br 150
(br 90
(br 46
(k 7 13 0x6ba0c27c85b5ca7458559fc1d639c5d3e729c455bbd1e79077d0d2e1e6975994e3e48aa7c759178aaac6596e2c55697089c5d2ec347a041cd1e30ca332d2e0bb25e2e8f7582acc34793eeb1ec45d8697b087f23c3dd1751a7c59a9c619466588f1871f2cca0bbde6974086bc2c7cc6c7fa8c2cdde6bbce0245cf91f31b12e538976bbcc3e4eb47b2d6216661a5c8ba9c42c85bce568bb5d8295)
(k 7 11 0x609fc518ef60a0c478c327c7991eb14b9c4728c159859bcc60996ab778304eb24ef955bbc778f6216c155acd1e25e45c6bc164a8f4f9e4182ab183133ddde535ca3dd2f20af328c4d95651b056689105928ff518d77986b9eccb0d739a3d620ef858ef29de647dfe29c77ace2e167176b9bc25cd37f90b3cd2b6b9ed8295))
(br 82
(br 46
(br 96
(k 6 8 0x3bc3e5ae830d77c89777837a2d8ea11ca778c73e5ae25ef950a9c1fcd34b92734d4e146458ff0b63865a5c8baec1cceea77788b9fd0b1fe85b4dae95)
(br 101
(k 4 6 0x39445a4e6313e4bc2cd30d34892e25576ef)
(br 121
(k 7 9 0x2cce508b2465e58b1c87897619665d8b16398c25dae23c4588b1cd1ec312245acd8f0b1865d9f211ea772844c058e45d012164c5f280b5c8b95187880cbe4ea7598f914eb34052a7f080cbe4e4592e29c7914e49e2e7f22d660f6a712a7f3e576ef)
(k 6 9 0xc734c7791563c2ca488b2c8588b14898c7f4ac5c61863c2d62f914e49d8e1df3b1df2f42c3fc5d6611785a2c63a2e7f61c6c31e161caab22eb33f8e520a85acda6a3))))
(br 38
(br 96
(k 6 10 0x2c4186ff4794ee50ee4b8a789bbc4d91701cd875f18749859d51e29d22c718e25e3e1de63c2cff45cc3479ae35c39b1c37a5cb295)
(k 7 12 0x2cdae539fc5389577aec35df2729de970978096242522c71526394e0633facc54b1e2e1fd861862554e7f0e525586970fe548735888ca16731fd86c77984aaac858957790569acc7c92a7f22e7c9de970c32c4ea448f948b1c698c2a992a3c3cc23e979d48992c2d8e2a4e57f8950ab478a91fd67610f1184fe54d341669f8589f54c962ea3058a3c37986973a89f3bca34489f3dcff3bc47c5c39a9d22cb))
(br 96
(k 6 9 0x25dae7f98c478c311e65c5d2e53b940f713136539e52e25c73478a11650eef085a2e8f34917186a13a8f2c70f610eef22ec73986b98c63976ef0a637b4cea22e61a5c4db1ca735cf295)
(k 7 11 0x25c5dbbc2552ed712a3fd0f3bd2e226ef5da9c6b90959a624152f808a758b1c1deb331e2e0f67f5387f61861895539fc3949561a5c619621a459b0850b0e72c779882acc590c780be4a9156618732ca564a8f2169c8ff1ff4d998b32544492b4d8b8b335c8ba16c792a8c7f92a29cf7729522c5051e469bfc3b9123cc5d3e122d3216970f24aaeddecb))))
(br 74
(br 46
(br 96
(k 7 9 0x237171ec85a2e8b1e67fa2e61aec619175f845c2d8e25daeb1037b1e1623e6f7f8c735de60dea109785c7cd78ba8c918ef7987322e1635d860e64ba4e5d9fc31976ef8bacc618ff3cc93bbcf61e68da26ef438438bb79c3c2ecfe77c5d661e67b34daea7)
(br 81
(k 6 9 0xf927cff1f31712e9393f14315638479431525e2f0b1fe27e2ebb1fe7289711e6bc9d0b8baac4165e798789fe2e31c5fc5e16b3)
(k 7 10 0xeb1a6b31def90eb558c70a72759c2c2ed4e122eb25d563e5620e675a44ef1fd671722a22eb17584faecb129df21df3b1a72f30d0b06393c5d671b18e778c718e6b98697589173bc8b2ec0910ed05de9755893a5d153e425cf9939dea135d4e14b93a5c49d8e5524e22d1729d2249cd7809fc4b94242d2229c8b80bbd66f30e24883d9f2711174bb0d4e3bc8aa3c30e1e8b9de9755823e2eeb3e562cb)))
(br 38
(br 96
(k 6 10 0x17e6b98c9b1091bd8e799fe2171f35e2ea30318973ac241d67235cef399be1631cd71ae6f799230fed7216c7618319861ccde7f0fe4b8de1bce6ef8bacc18dfe8b879c3c3f9df175988ba25aea7)
(k 7 11 0x54976585671729c3fb0c46e021564fb4e0a2ac7cac41bd8e1be4eb3858c353c598f92cd62731769f8bc9461847a44bb1de97558d7538a72ec85b1c23cd73991f35e46975883fb1c970c73bca61a46753a44338f62a69e29e46b10de849ae2258f0159bcc4f853ace5e35de62fca77f909037acd8f2585859a04ab07f2cd034d10b59881a890ba09e3258ba8c7592e2c4f12c8c3a18589bca730d1ecb))
(br 96
(k 7 11 0x48c59c2c2fe4617e6b98c599d616166ef31cd779c24639963fc1ce16c7518f30ef39c2d666f17647cd717618c71399968f588931bc5fc2d4625c730e65dbbd67171ae08f859cd8e11f35ce2b12cd2ec301ccf7332363bc637f8f90e6b112ec38ba3c7f9e63ccff48cc68bb5ce22cc4db5cf2a7)
(br 101
(k 5 7 0x21e2ea19c5251523bc3bd22975589f589ac588b13783d9f271539868f)
(br 121
(k 6 10 0x2c40ded745ca0bbd2eab22e9287b2acb129aec2458e31e1228c538b8894e4deb307143d2e0e2976b8b12a447acd8ec30c62a9333887912e8a9177c9c51e1e48b8c780962716b881123b09e566a7)
(k 7 9 0x5f9761236159c5c1c5f2a70f2102a73fb0c17f1b8083aacc4baae160fe54d3c731769f8b8d32a43d9f2a70f22cacc69a7e0b25216638f711f92afcb33783dcbcff538559c47592755d344f9f285c6c8593e4bd0b27ea242e8278c962ea3))))))
(k 7 11 0x7f88b77aac7fa8c6397e5b84ba3c98a244788f8b9355643d0b2164d59a4498aa445d2e5b80c3a4b048fa1f254bc2d662dd3618292c2c5b96445cff42cde2ec7321e89855c9616976193445c87a2685b0d2e7147ac477a261c48991343b062ea1))))
(br 158
(br 46
(br 74
(br 119
(k 6 9 0xf93ad1e2ecab8fc4c78a8279c3c11f51879f251653170cb3062e176559ac3d9f23e562a0a3c25d574379c248d8ab7985dc6cd622e79aecaba188b9e6bb2ad1e46c609ee99a4e8dc5d6701)
(br 105
(k 5 8 0x12f0f14053f2b0f6c71ae5381cd669932d3f233fcf9)
(br 63
(k 7 10 0x23e4bcc38dc14ff10f1f647bae4a20ab38d983170976194a5186bad4bb4f98e4147bc04919e70f5986092ec3294a327e7ba1e8dacc808f348982bb8bd0c2d4a71f640636b3919fe29c87acc5d967431ae59c05e61ae305f6a71ae3cdf6a31827caec8d98279ace2f27)
(k 7 10 0x8a9ee8f27c47df245460aee2ebf182c71fe3cd23878f33063e544f30d6cb3062e9717653a563058e0fb60946bf0a37d9e6a77c87da9cab0f97da8c50a5c2edf28f8b91b394ff14e40566f31ca2ccbb799966090958c5c538a7798a722ebf60be4c727))))
(br 82
(k 7 11 0x3cc46d1e79b1c538ab47b942cc8f29cd779982f90c33e461b94c74788f22e639cb2753831cf78291b8ba3c4062ea31ae53951a48912092780bcd667f10f41566639ca3fdf2d304bc5e6224e8791784d0c25cbb8b8f348e1f313b88bb051b23687bcd4e3fcf319663ac443de649d0f3ae2eab4788d9e70f21e4ca3649d1b79c5d66ef)
(br 90
(k 7 10 0x1431aed308182adc12e8fa194311e23d0ab74f84794f27186539fc25d9653915156eb47add031716e43d2e2dcff05f4b8b775c5d1e1f68153b9450caecc4be4b8a09fe8b855c5e625f13e55bad1e23d4eef13215661a3c9f22e78a0213e59a4a148b8be5392345cf380a04fe2042653f236989f40434a02f326249d1b13e7380c5ddeb3)
(k 7 13 0xc12c45b9de6b0d6236b731c5bbe5ae830e528cfe1ee9928c9727c20e2ee55b8f746cb1122ab27ddebf0ef395562dd3e22e9716eeb1de5bbe5628f08bade92264be779050f3a4c3d0124682ccc939a6fb16ec30c34b93e998c11f258c9c60adc91a1eefa4c5c3dcd33be5e3bd3e61a649a404b2b31f22ccc73e5a6414b331c1ad0227d071722a898c149e2e3ac8fc4c8384be56ea1))))
(br 82
(br 66
(k 7 12 0x2a449cf713e58c3d09a187bc5c79c3e62ef1de22eef988f92369f6ba0c32e2e3bc1ad56a931e5e32c8bb1d6222ec732c60aadf22a4ef34d3e1fd868f0c21df1b426021e6ef31c89be5829b26245c0d71777cc43ce1e46e2f494888db5c8bbbd6245d090ef9793f1b09997bde02b3)
(br 76
(k 4 6 0xc248accef0ee438fe1dc7f97986a9)
(k 7 13 0x1fc72a5c4ba0295166910915998e0a9349874d0d3618b877a5c77b1c729224a9fde62a4b10fe549a40f6d39793e34d567993f46e2e9192a3c8d9ee639e6395fe1567721c4190f1b27e1069f8dc94404d2309fe2ea303da5c7788ba5e628314654a3cd21fe27e2ea934cef48b2c23dca23c4d9de971fdf23e4639de53bcc7786ba0ca723cc71748853987231ae77bcc4794e4b9de3fc5d2ac1)))
(br 90
(k 7 13 0x32d061e69b3c92a12e6b9e258a54ef22e405e6b3077c6e4610659c6e2e9f428d70ff418ff3faa446e469f0a36bc5c4a936ef079c05ae77acd324510f45e9272826d3227d0b0f04f9628f87c5c8a90f98bfd521d63cd2f17084b5cef798ef8bb052b4d11b80842ade2e404f134d174a87f22e7b9ae7923697a2e7b91b4bdae8507b9ecc342bc56705)
(br 74
(br 96
(k 6 9 0xc31665387f61c8c6b8b31f66ba9cfe29c80b5d362cd0177bcc4b966538afb0ca329c991bcfe06f39acddf17)
(br 121
(k 5 7 0x1764ba9cb31390f691405667f12e538b16b884a36d759a6c55909588a0c3d0940566ef)
(k 7 13 0x3be46b11223bd629f25e51cd73dd3e3ee462c4244fe77a7e2e2c586b31660731fc6fa689f30d0ab38b8d342513404398fe10eb32ac9f69c14a7880acc3ed0f46cc6b139875bbd3f1792a3c559761a6ab2a4bb918ff203178a8791a6788d721cf7136779a69f80a156699166558d734d3e455fe27c810f755aa62ea322e43d17b391721225e2f677788bd04f11d6b112e759177cd851ecb)))
(br 84
(k 7 10 0xf90d37ca1c9f16e4f8b34393f13f1b5f8b37b931455fe991fefb27e7fa1e7b96e13f0f65a36c310f3388f728c31d69f9f87da7c7baacbf0997bace5e49c23dd73f3dd6e1f6b10d741a7c5f966c38d8a32629f23d9717)
(br 88
(k 6 9 0x87a3c212b35ba8c8485f21e2e3bc8f9fe898c18bade9e21eb391a5c3ae2e545179983ad9717848cb878d71c4848b320e2eb73be369f)
(br 96
(k 5 8 0x3e50930c4bdde990de618b71ecc34d92f0f75bb0d32b3061c8e1e43dca779f230e2eab)
(k 7 10 0x22e9f10545cf94faec3e60a3e61217e17f5f47a7e2eb707cc5d6e438f6293050eb46d6f174facc779ca7c887b94f97d84513e6739465bde2eab16e0f797addde20c5b9debf1235da6d3e1e6d71eeb71de28cf7246d36b9ec46ec28091b3de463bc8dade2e9f1365bb0c828d38790f1ef05b09353be6245d2743c5b9df1b16ef780cbd6699))))))))
(br 74
(br 119
(k 6 10 0x8fa8c5cf38786b22e55a3cb380c948bca414ec17f865c3c65c9e2e2ea33c3de71923e9385db0440982588c125e82cb8b8b1162c711ea72ac8da2ebb11e50c9de709)
(br 105
(k 6 12 0x2ac05da3ea70f92a36071a8c963e9f18e46e728ccbcf913e1969f959cb2307cad54665851be582ff)
(br 147
(k 7 12 0x212bf1565f8bf4550f59c8c0a77cb5cc78aa123ec53b94c787bcc1f315464ce1caaba18f95fbfc8d98234865c65620a337c55f2183490635d9e665d042cd83190cba096329146659435dc26ce2c465c65097b89da9ccb0eb182fb37a8c3ccfeb31ee2aaae5f17)
(br 140
(k 7 10 0x21ea716a53956f723e8792f183237bacc1469f5f8a1286cb14ec17fc0c4bcf64bd666191b4bd0f79b1c32dee51851a7dd618297bdc799970f39884bac60847cbd2b59c3c658b360bdd0a3cccb13e3fa8d2e2fcc132e0717)
(k 7 10 0x11e4f9467318ebb23e91a5c80917a8c9451917399175da0645d2f291465d9565a8a32ae022d47fa8d83150f743d1b1871f829fe2cc92a3c38902a33062e45c97063c5582a51fe8ba8c4f8973dd8620541305aeb521e639165a872c5586454a38bace867f)))))
(br 82
(k 7 10 0x2cca111e40ca8c5d4e28cf3599fc539424f966d3032e2ef722f2f98bbc59912304b331e4e10a9f10a8b31e322c48dcbddf4912e6b93e28c6b9ee855988b2158e22c9718e6193e850b37b963273188f1e665a5c5a8c11fe91b2cf3aea2c183177b91b0ab3ba2cb597a15de5916213479acca7262893f9a621e32e2f31425dee5)
(br 90
(k 7 11 0x2cc58a3c27cb73bde2609646b81c686cb1e677acd2e34cb7146b34f8fb1e65bb5c4fa2e45dae7153875c5c93a2e3bcb734d3e3ac97c3c75c5c3fc9d56395274b97c8b87f1c4b797b0d1e810d3459de1a677a3d3e1dd661667f8f78bd049793e619c5021c5ca99)
(br 66
(k 7 12 0x990c13b93e304559466b4091f3ec519adcabf162558e55186bac53e8315634cb74f8396628cc5cf958a3c61877cc45bc95620d329c943f96f1724e27da6fb4889f30d32b30c345d1546566591664bcbb20a7badd3e1de7bb95562ecab2dd468925e4f98630cc630d6e22dde2fcc320661adc5bc044592f4cbbd021fed313f9b89ba0b1730d06b722e84bbdf2a1)
(k 5 7 0x6996e23d5643d66910f73bd56598c35ba6425c55c9cb73bd1eb1))))))))))))
(br 114
(br 134
(br 127
(br 96
(br 83
(br 62
(k 6 10 0x18c7b14b259f612afb619070997dcbc83d2d7621c993dc9ca5916132a595c4c89937cbd762be591559d9bcf6ef20e4c8c31ed2a41d0e9b2be5f8939ee732ee96b7)
(k 7 11 0x21c44cc49393949ebe17639c9c43ade971d0ef2de061ce4e910f22dd624dad49ca5ea68af9662212e338fe5dc9cef2e8fb2ec9b0de4c90f2f17e06339c9df68792949ebe7b0731fe86c32a92709b96a5e26e4f4913649c45bbe5e5894361ca52295))
(k 7 10 0x26c899ee4e52a9712a47ac41f52e2547d43821d2ab19391725e1ed2e7d2c5debb03fc9d0b3bd1e50849cbe899de89113448f29b5aaac509561f68b91643a8422ebe8ba8d1a07b4388d1ed16a12addebf142618a14c828d033ca6d6a2648fa96a1087388949e5de266bb90a6cfab7))
(br 91
(br 80
(k 6 10 0x714e43886d09f9da16979cd3c21c1ee978f9f67317028e66871f4f62fcb136a9c2ecda077ce4d67d4ba644ba2a14e3894c7f8383d9d41acbf399b69b09)
(br 62
(k 7 10 0x91129489c436897aee0e20d5b4b9074889920a7b27307272414f752e529738d8441d4e4d93a4b883a46bb25d332113a5490912f4b488a593653a46c226c519c89f2a4a5a9c4ba6ce3311ee5f85397e964d84c9e47f34c26696bb838f72fc9b10ba7d2d2f11)
(k 7 11 0x9d21261a5c849861cd6a8f03aa5d862c56a9b1023693110f114e9212bea5cc493a063dca3a594b5dc451aa71862ed3228c4eb0d7e13958ad41470790a22994d91516290c1c9c939a5cc4a5846bdc21d3a4895228d1b4b98c454e6509fa5d861cc85a5cbb4c825d62735a89fa0e5890382a0c7b846ced2b51d7c518a1952912d87928c875dd2d4e12ec32644b8a751a3494929588a3252b198ad53671)))
(br 131
(k 7 11 0x26c8ba5c20a8f4dad4399054d895485053d94625c45d1aa358a9c4688d1f5022c52a234953183e888cb4e21f5334b4f88d2c4969624b6221f6636d5481f51e9d8f64ccfc2775511afb1334b5398e4e162951629707d9fa3da6088a54b1938999ec7d266435507b9dcb44f890a7d3209f90a5e9947d2ddebb)
(br 136
(k 7 11 0x9512abb2fc2a5eec311a3895f4aa9c7b97e4ad330ff271ee29e4e49d1e1fd335b5593334cef297271334bd174f90552d4f5b5da245d89f2a57e619273dc939ef5f5386194e55c9c55bdcd312d52d1abb4785fa2c23513170b7d2d1aa751cc4286f749d8612a7326c7d538bf2ecab24e2c48da5a9c1c49b23696c34788d11aa751861a245d9f53297)
(k 6 9 0x4a9522570f3ed4b53b0c9395248aac21c55a967da9e4e1f5debb1473dc7da9e864561621da61627142c1ed4258a62a912e43b4c5d8975a953474b153a6e72a3)))))
(br 119
(br 132
(k 6 8 0x1765a92755b2c136b1818738dadc26cb79fa7a9dc1c5b9962a61cd27a1a76cb4b8d309539aee0f17)
(br 77
(k 7 13 0xe27d599625a9330710e1ed8e55b045ab2c46d829296ab7053a365a11ab73e8a72a45b9f50e48d6216653a1c4cc8c4caac53ac64e2eca712eab89c4463c2c0e2b598863a064badd0e46d118985a8b749d33239085ac1c538975aadd631d)
(br 137
(k 6 8 0x2ec9392eab0faa7117539175d89892e9114b48c45568f17655a64438872857e5d897a1d1753881a4556c1)
(k 7 13 0x2c44cacc20e879da9c53932ab22260843acd332314e46d7e6584bb2c99305571708da3d3e31cf64c87325d031318da66266064bbdd6e40c88c9cf755881c94cb27655c457e2dd6212ecb222509214cacc122a7264e607bafa75ee2858e2649d818f740d2eb70b74eaac29d6e38845a9c974688f4eac50f1d))))
(br 123
(br 97
(br 136
(k 7 10 0x25ce2b325e4be965f92ea7156598ab60c645f87b1969706daaa96c153860cbc7f2fd56224912649559c9c2348fa5d9647c4a8fabf3daa41c52229d3a29c6507b4892e71468912969d2a447d969714b48acc53b04fab7)
(k 7 11 0x82a2ea72cc5491259894d852153cbc20e623d92e52c57c4bd234b36cc47b53890a64a5871476369159adc3d91d1221c6c3174b84bad4ab122a717e878712faa662cb12e5896e265665582629cd2d6e8c9f54e2dcab07fa1a1e0cb3ecfb394c6be8ca9e2ec1))
(br 137
(k 5 7 0x2fc539522a5571108d12ea98884695331152976598317)
(br 142
(k 7 10 0xf6bf12f53a2e445571916645d4e4bd1155c9c07350b04978b93240c889078cc9c1c49e29294a626d39d2d4e464afcc4972634b264948a5cbcafc6e62c11329dc44fab710753852d82a72ccab93865a22ab1562247d53b0632156659426f0e232a642cc97305324e897305427d2764beb6a7855d4c97d6e321cc58ce418e0e5998327af846d226d41cb30fac1a5a9d6e87)
(k 6 10 0x2cc2967d598cb99adc37932ab12f498c11b4b30c659c6c839665b20ecb5b92f55a9c57cfb60858b057e0b72f2c56e11f11305565849711eab29abf14e55b059717))))
(br 125
(k 6 9 0xbb595341ccb160a9c12b0b598c158b1c24cab12655c5d82bf10b6392318f0b83a6c1769f83c248585dcc4b116229cb198c6e2e43c48a42c74c89ca4e8ca54b110b4a94e58b1d82c3)
(k 7 12 0xfa43936a76089114eab27d970f12f93858a5ea708ccecb1488b14da7c1f5665d93b43d2f53a1e3b070ab10e93cbd961572710e53843a9cfa46c7582bf02ad4e65cbc1bcfabf42e4e28525264399494c6764ee0e93a9c98a3e264a5ca65e52cafa973b5fa0a7d0c15f95f8389929298a9c3ec965e4947d2663e8704ee7f4b16a1f64b5f8394d09192d2d058fa6e3a17ea115f38ac612b7)))))
(br 80
(br 142
(br 158
(br 127
(k 6 9 0x2ec4d8ab69a8c45da62947d23ca727d77070ab848611162e4c8398f6a74e8632ac828a7318638b932733683dbdcd322eeb0eb8389b52ceb9c98c3ae2e1d64bd460a12e6b4ccfc4167297aecfab7)
(br 123
(k 6 9 0x14f072648dafc1327f97996ab22e244da0c717126c72ac27293c5cdaa7528658f75f4ec53997173eb047581f50b5146c45d0f39828873ac506b65059652c6f539f60eb7)
(k 7 11 0xb71510da3ece56f171a65f9960e68d997175bc241f56e60859a1c4199638a7c57e6e4fd96b78484faecd31391cd5f9b95b57c6d1f4e212e6f65ade2f0723e0fabf659822131f5b927196d30fa24f2b32cbb3990e455690da3e9c497a73370fa4bd0acb75ade2e24293a9d091762ed6e69c5e0ef9)))
(br 140
(k 7 13 0x10e3ae5ef72068281f57e2fcef47d0f033dc53c16720e75121c5462eeb97adc778a344c55a2ebf81852c5c2de2eeb82875adc4388ba154aab7bb2c5396e21cab0fb175f855a94871f475c5c29d0f2f7bb042ddee1ee7d2ccc1438a0adc43a8e1232ca30a32a30575adc51a26bb8b89cc5ca31963dbdd0516660a1d4f07)
(br 152
(br 131
(k 6 11 0xc13bc44c206ef5bbde762ccb7439f43fa5e608ffa68b7304a505bb05ee7d9d89d1c4650fe7d3050ea71d646ceb32d8210f1b32c57cde4fcd6398c64bd9677bad6e3ac4690aa516e4f9f57717)
(k 7 13 0x23665a8632da62fc559968da1ca687d9ca5eeb5bc5c8985ba1f17978a0c5e36f728e978f79d91b1ee5f9a6778ef3e8c153cbd0e3bcf710e60a9d5647c7bcecab23e97a1d6e17ec10bf469a6cb14da0ade2f030f64395629e5e0f614b319ccdaa711721e72979f56e18d1711746afc4daac45cfab70873ea9d82ff))
(k 7 10 0x2ad033043acc71d643bdcff51840d0ebf65821d7f0311aff60a2c21e0e21e067f8b710732a1ca59c882a4487388a560a9c1b576143a59b436a156e3bc9727c3b8d6b71ee3dcd66d7586b28c8396e51a3428d6e654d8c10615ba14599950e21c829b54a99))))
(br 132
(br 158
(k 7 11 0x119a3a7ccb2dc41ccb4f9412c436a7ca087d4fb2d6f1722e47c1967336842b2cfb175b91f49c93adc69c5e0ef904f9cca513e7d5d89d0455947f839f40a76b4fd2e3f92245c99c5495a77271d67f399b56eff0732951e2ecfe23c5d9fe0e12eb38784d839a564ebb7f84798c3e9c4439767f6387f0e665a747f9191fce66d0f93f9f56ef3)
(br 166
(k 7 10 0x16ef93ce3693846afc5056eff91cdc8d8ff93a460a7479274fcfe1cddef31d629cef5bbfe43070b77c9fe256471f1de52c3dc856e5f8ef2dc779d562146a70e6c70f3588c751aec135f23d9373bdd6b716ebf468730ef29e0e5b9e6b11033ac3f917819cd6e48d1765afcdb31)
(k 7 11 0x42d1765844dde7faec7f90eb7415e64142fe62cb22e91c1c415418ca62f3ae9f4759f23fcf90e65dc5eda556361217fd544c62e91d760e0fa3d94abb1213f88728e32b779a346597e1d70b3ccf94156e0cb43aacbf155999558388cd95357790b20a7b65add0a9d)))
(br 140
(br 117
(k 6 9 0xc15fbec2747d9792f5b8cb13eb707d5bcbdee2dc2ecfa9f3ee0f050c18392f1f56f0b0828719e92a9f83883a0a9f658bb2ad8242c4c65e3e8910de7d96a7b0713a15db08df2f0e29f3ec156f17)
(k 7 10 0x10714e63bcc77b2c45dde45d4e3ccfb63b044bc65bde2e18f2f08d87a1c1cd4ef721e9b79cc4ae89eaddee31cbf7d8bf0bfae8a59ebec29df614b3d5596e65bde2e2aca71f64e54ea515632c39a9e0e31df687196f779c9c10747a5e8790777982f3538244a5235eecb206c141c2acbb3065a9ebce2f13))
(br 130
(k 7 11 0x12e1fd7707156f71179e93d3e932c71394ea5a14e6598ea52a49b9ec4c1f576275462864d952ab09b9e83fcf4fabb7985493625b51528a8cf4fabb839172da14f49489b49d05dc5c3f9769784faed2fa8c8e7a7d5bbfc4cd6e4e85bc84fa0993ecfe858995b9b49da491b1f63e9175dc1c13e379f57ecb12206fa4aa2913693a4bd3946cfa274545226d10a3796124665ce53e585f27d8bade7aeb)
(br 124
(br 152
(k 6 10 0x6587d5b93b2de370316e2cc4da36b732cfa48c5dd353d7d94f0707d4e43e9c54f1307d6589b8b7658eb38a345b97e7dae842996a59e8368b73ece65a2dcbf3fc0de6d5bbae9b17)
(k 7 11 0xa51e69994f1305b97f2744c53582ff46c542960e3cd07539d616e5d94f072664594ec17fcb48fa0e01bcda46cdd6f15758c107d83c8429d6e16e8d60c55fe266c11f627551fe182a593836a4460a962a2dcc108521c911f56eff1961226d12f32cde7d5bbac3064e69a962e21c4ea6c9113632da6a51f6273d))
(br 138
(k 7 10 0x9ec5c16f6d46a170317e20e60a347587f34c9f52cf62e85bec468a74a8b74d842d8e3049911a8793d2443cc54a08d87a9e26f30c152860a94a688552cf49a14a69aecbf0554c4e648adcda3044c848adcbf60d047996e2fd834917e5b8a1afcb760cc51aff)
(k 7 11 0x3ec9893d4c60ef342c41e2e85877a9d1779c4c1f74d24e698cb5bcf62e292b725b0785bac4e839b065a1046096e55a68c116f0b13a2651a29cab07aa8c11e68396e9d20e235832d22e2fc46aedf62354f4d9884dbcd072de7a15513f3d8395525ca779aec3bd7e4b5555db04092c19684194125cbb7794f07aa85d915079eadcfaff)))))))
(br 74
(br 140
(br 117
(k 7 13 0x1570b4144f88f55c5c41e1632c9f2a44faeca38ba0a20eb31864f9525d94717416c2710097839f4fb8ba7d76186970a38ba0a9f5a8a355a0497a4627c83c2d6645c7dbdd255584157e7bc6ccb61a440deef858bb30c47a8e2ec120e2fc7baac4ce0eb33788393ebb0914fa16b33e84bd6655bbcbf156f74584faecab8b91704fccd2fb68a50e2609f6ba2acb396bdd8711)
(br 97
(k 7 10 0x31e0b1b02e9fc739e8a5236a1ca51763b0450e2a4b5662ec971823062b0f5384b8f62462a21efb60a9c1752243c979fd82a512f43e5a4bd0f3eacd8ef30b310552966275567b8888f922a522287acde64fca1a3e97295960fab322e4cd5f3ea9d82f7)
(br 132
(k 6 10 0x46ccb77c2c83c5d0508f2cc595412351ebb838811c4b3638972acb3878bb08d1f577072943eacddef3)
(br 137
(k 6 9 0x5abbcc71e6a71563054e871de6394e22ca760a94879ee638bb2adde6b22e31e16096c454a60c5dee244514a748a95e68f0bf888bb83883a9c23e0e17140c1ddebb798bb1ee4be2e21f2f79a9d827d)
(k 7 10 0x83cb47d94e910bb778f33ed8e41d033ed4ec10b343a761f64629cab2fd178185395711197177b8c72fc2baa560c5df611ab516b0f1075a888a0eb33ebbc2ceb29f582a704bdf6c1539561f463beca759a4420ea7888fb0f61ecfa4bdf6a760a95e727)))))
(br 146
(br 132
(k 7 10 0x14e445675d24e778bf29c3ce4e69ac5f33d20e918eb3bcc785851afd077c8bf1deab2164d9deb188a7487a0627c2eac5de2fc4fc1df22fc5fbae4618625d6290a9c5d890bec8f53967070f629cb361962c7156539662ccf658bbde74d)
(br 117
(k 6 8 0x34c4453f0f0439f65e7d9277cafc9da5e23c0eac12b932b385bbc4f8b38584faec968874884bc2c9f3eace2307)
(br 97
(k 7 10 0x9722a599112da3ec851308f1f4b390d652f0f10f22a59c9e220fe3eace16c7089304bf152484c13fc6c449824faee2e15285974242f353c9e1e048ace4e49e1ef307f1c4c1539631742d8efb07d9fc398e23fa3c9f8b8a907f47c9d7ef9)
(k 7 10 0x3e50b16a598bb2ccfa87859c1d117785061efb1f54ef3156858ab16329acc2ccbaa779859c0c5387d23c538fab3a5bce2211eb308f8b8732cde6558f32ea9c438f655afdf2910c72ee2285825ea72fcfb118184da1677c8493847c1c55976ef96c45e611710ea934d1e24f5f34cfaa723e444fa23c7d93afdf313))))
(br 158
(br 132
(br 121
(k 7 14 0x10f25645d0743e427f24214d90a5e1e485fe9b1865d9661336553416a732ec97a6a04912c54e059a6a9ca690a974d8bb29aa72cc5396a8114a59a44fe25c3d9867ca9cb0acc4fe9ab138c9c4b94e090a4f432ea5d560d23dc844b8f7415d848a83272cb2159850cba9729c52aec2e8e2c72cd62ef)
(k 6 12 0x1df1711f49d6624f3b5d853c9cb103ed84712c64e1628718c9f8f84b9a618e961fcd318df74d90aedfe31c3ad62d30fe779a6bb8bc1c17e61c7df21c4d315652bbe2ecb))
(br 130
(k 7 12 0x2866997eff07b27d6aeb21e8fa362cc4ba9e86c30a9348b30bf75b2c29c539ec9f5a967073ed440e65192ea71fc5da6c83b4dfe136bb2acb575a04698a9286c38d875ace0e14e9b79a4429cb583887b0c30d2e53a6de6b1)
(br 124
(k 6 10 0x3ad2748afc2ebfc5f88f182799f54f130a53f952698529fc14abb0fefb53c9de634d961f67594a7f0afcacbb0e6fb53c9d831707d8d38baedfe898379f6b311e3e9667da9e4f07)
(k 7 10 0xfb227071de0a760bed861fcef34dd7172827d87d3ee1e8983054d93c3d86f303ee2f273bde60faa7099a08d2594413eaee0eff060c9c93b1c6094a7587f2a41fd4ec161c5df630c19653b0e1e29e0e9b1865589b30c2e8c1176829153861b054b2779805d93b0de6910939752341485ff15))))
(br 144
(k 6 10 0x79a6c8798e8d9827b8938b385b1c89bdca68c729c41b6896976b30f79b0c26cd382a16eb0a7798bb176fb29d462ed323cc69a8c9920907588a302abee4e4da9d82ff)
(k 7 12 0x60c2d1316a539ff0705abacff0f7658a72cde6c396828cf34594e23e3891e2ebcd872d4892d038b0cff96bcc3fe5b0758c1410b32d073ccbb2d18e839d6938cb61831cab7d94f2712763b0de63cdff4d4887dc8c8982965aa793bcc63c2c5388591af363b0c25d862354614b2d53bfd8315)))))
(br 140
(br 62
(br 121
(k 7 10 0x3dcc712e548ef52aec4260e424c34b89730536b70b5849861c492a5e0e25d6e26ea563898a945290f4bb0dee2222429b83c9ca5425deb31828498625c8d30c4c54a43d872f2e89b22c8ba5e4be0ebb4392f41e0a0bb77a1f5b1de87cc40e28d1ed77071de4f61ec189897b048d8f72711a3dc4caf90f3db0deea7)
(br 96
(k 6 7 0x3de3a61acc639de3bd035b90343a6c618f763a948b91717f1d818a530df61ecc315d61c5c5ba5e9592f3dc75eea7)
(br 91
(k 7 10 0x43a228ec1c8bc248ea0a23b3125c47522b35fc0c29e228b8a8a0e88a463a1ec972cc245669fc1586f7043c5e0e0bb2f858a9c45177b831a7c9792f8b97c5a90b4bd52718289bc1488a0af70977ba162460aa95986f0ef88c0c91c244fd3e245524ec157e217211de8741536eb)
(k 7 11 0xb385bbc8bbec5d96613e4ec157e1d72f14e63b0d0b47c6c4f88f8b89f29c8b93ebf818b32fdde44ceb07b5489d2a54ec323a1de8f1ed4a24c9f758416da8ea1586b37bc446383ee2e82ad54e1ec53a1c90838a350e0beeb82a7d7624ef73ac49ddf2311e4fa430b07b7bc74545237785d9d69f97cec538857792354a1c8e84793e7175c156707))))
(br 68
(br 142
(k 7 10 0x11704faee2e23f1723d6b071563acbb1771321e0eef1178391741d3e77917414a310798966875388b10ea7197175fc0c9c8c311e4e662ab658b583845acca730c488eb3791611e910fe875384bcfe4f97e8561aae2214653a1c45cb57590e61aad82f7)
(br 78
(k 6 10 0x10b45d053ccbf14e32ca38ba4a2230319679c9d2219679bbd36222ef0a788bdd4a1de8b9174cdef1175aac7d8ae8ab29cf7110ab88a0acb7b850d173fbdcc70f7ad90f98a9de6c3)
(k 7 13 0x182ab7583052eab8993b27d2f42c2edd71783861b2c598eb55826aad4a32d87117b84bcf711636c4d5659a449b2d47b96ac3272187133de222cca730cbaa579cb428cb51071d6a38b9e731388839e62962ebb13652a9c12ea77bb0e2230c75a8d828d)))
(br 50
(k 7 13 0x5a84796eeb30d521e6608f3182f7559b41d68f559665d0b72ccc342c15233d09b04bdd6ef036a162e88bdd1eab0f72ad1ea70c37b8ef3dd1e8394640c53bdd6eb348c7483a06379862dcc354860b1cb75187badc9b12245d075da1c799eec353a3432c8f5a865bbd563ac3dd274898627e90c5c8bc2cf71230575a3c908c3209229b5b85b85bc0e3a1753979887bcc288ab48986f788cc44d90e48c1d4e9d)
(k 7 13 0x1ef1d0b78ea6c5983ad3ebf0f72fd3e51adc848f761ace3a28c61accea11eeb19675c5d09126438eb3ec9ec253eb30872b8879793e2073123c2ddeeb38ea9cda911f68285fa449b1eec396aa408f5ba5c9f7587ba5c9f61936b50f765877c4d360bb32dd72f1d6f721261884addd6bf4f88fadcc709f839eecb0f384a3c849d6bf51840e2e79cc4fb1469b12e7d9eec307daee0e2ec27a8c8b98a1d4e8d))))
(br 146
(br 62
(br 142
(k 7 12 0x10eb32dcbf0875992f5bc1c21e93843d4d23a8c1e7a2633f97849a9cbb898b716e915fbbc34e0e5994e5f88dc5d6e29c93afc43ade222dc6396e9b0bf44ebe43a9d82f9097a7d7613f2f25e875993b227171964c9832f538a727d7e57cef10e21e3f4b09dd2d5f4893243cbc1664bd3f3b45d223ad314eafd6f03)
(br 124
(k 6 11 0x226972a421d3624cf321d2eb30c38ba7c48b1c839278b90e90a5e1a693d7e26a720e424972749ba5a5e4f413d2e4ec85e6174c33ae2e0a29d43adc29e4e4c5171869d5b83ac7c618cb89d7d52bf)
(br 136
(k 7 12 0x28e992dc4bc871329f5995327c4cc844c94b4fcbd6f0709941d6643d4e25c5d92f4b5bbcc20eb34f92f5389f04cb2dd72f5bc0c265665384cacd3e16698c0c4cbad6e152282974caccb727d0e3042656eeb9081329f5d89d2a4995b89959bae5e2ee26ef09f778a7274a909dbbd2f75a7c65a1213f2f75ade06bf)
(k 6 7 0x16eeb13e3054efb1667784e932b775c2c838bb29e2642c5994f0f61bcc5f8bb29c4cacc838d2b779890adc5b93290ace1709))))
(br 68
(k 7 11 0x1e621448b1cbb1fdf6c31363cc75c2d46216ef558f95acb4599767c89f2fe0609189aacbf7784dc1c29cab89bbd6b1d11145c3fa630f79890c5df61e69b30d6a3ccfb146819f69f1313ae2228698b0c9b799f70f21649c8726d133ae22ef558438c703186fb3bd7e9d)
(k 7 11 0xb12d5e7091625acb42fd52588bf25e75986b34894d5a97427d7e17e9317e9f18c7c9de52d1b3ae0e81a1d660b7818b724caf91e8783acd822fc25e0625eef0ef9d89f97c0d6647a1cc3588ef10f1330747bad6b1d)))
(br 68
(br 142
(k 7 12 0x2ccb508dc457e18653c458e08dafa86a332e2e2d457d4ebb83be41464f90ea7838a72fc870bf65c5c26d96ab87c0c6099629e0e1c5113051a45c8bc6c5386321cab61c466af714e5d89b5585a94ebb8388d2ecb516aab518a72ad82ff024c7b5997655a2c87a9e2222eab40d9645cb3176a70eb26ccb49ad60eef)
(br 124
(k 7 10 0x156cb46c7988d1ee5fb2c53bcedb1313e538529fc4ea5ad3043aece28d518ab29de60e28d13ed365c5c295f62954e1f5660fe69937391ff4d5ac1c6394625f174f87d5988b3dc3f9a71755846c5c7d5f89b3fc7fc4c0f67f52956f72fd862be9d0875da354f11)
(br 136
(br 97
(k 6 8 0x10f13646a5e8997eff14e52836a9c1b4feab0fea593893a1e9b8ab17e87a9cc69d9a87b0cb93a9d1af7)
(k 7 10 0x176a51fe9b17e7ba7c7f9eeab0ef20e7fa7d763dd6d3bd667d17e15d97aadde79877acc1d72f77aadee2fcbb09d4fa5eab7fa2c5f92f28c699de759fe9f5d847bdc23deeef1fe7ba7c3bdef2f55c5ca58b69f41ed569d1364bd0e5fa36062747d19613aab3da948d7b81bebe77d4c4e9ec89a35e61b47d274296ef25f272975f5da35fea7))
(k 6 10 0x41c30d9660a0e14f4d7dc5c5d9665594e14f0f4d91313a5587d0fe4da748d53c3d86f31a62ec3f93677aade62ee0e1465594e2353677cb426cef559461866d53d3582ff2067d9e6235ff15))))
(br 142
(k 7 12 0x117214f740c08f43bfd763bc48bdd6613aef5fc440f64f9c54e294778e29f5d85a922ef0c65a9c567071ee40d7e40d7622f0341cef3dd6acb1034d9394452e21ceb1ec972223be730714b88a72ff10ea5c0d3a25c25c9b7fa06b5388978c63ae2f0727ea597e97bfc29c63838a718e22f714b9da2f0348adc294b329c83841e969153addee29c9b0bf53ade061295b8b743a6c2de2e1174b2ecc643a9dfec1)
(br 136
(br 150
(k 7 10 0x11ef314e1e56e3cd1e4fc1c4393e295e6ef1761e56e1768753bfc2ecd37f9de3bcff54879bbc23576ff53c4c45d225489f11e3daa5febf06192752d6ea72be25de6b3488cb0feb3528c315f31a768b87f79a4552f7)
(br 174
(br 95
(k 6 7 0xb73bd229f0973adde3dd0365a745b8cb206b7488bb2451aa711f75a4e30dee14e4cce241dcdfea9)
(k 7 11 0xef30c7793ebb09f77acc3bde62ecc17fa9c7fa0634d0325c8a17cc125d1ab705d96ecb1769f83a1e2ecb724ea77f859952572349f77a1c5d96e5989f206b76584faecb71524894ab377893a1eff0b72edfe3054a43c0d4f2f1de6194b1deeb0a254b2d6e25e61aa4ad9dea55994b2949d90f3d94349d96c33054ef7))
(k 7 11 0x29ca92fcbd9dea2adc5f893adcb37b89d90f0349cf7538ff49c93bdd8624e46afe1247c3cbfcaf853bfd03438cb8bcbc619763bc5dbfd4f1311a9990e4ccea3e4ef13affaf8bb32e2ebf0c64f8f3598f32354e304cb52bde8b6d)))
(br 124
(k 7 12 0x32cb7117b6ce426d9645d6eb520e21c9b90653c5d6e25f17659137990744c65cec8396e8711f5b99717226f39caa44287fce56e23ccb2dd6a512444d8633cd172354e3cd1b41d6627b0716e978b72becb7b8cb5fc5c9ec4d5271)
(k 7 10 0x41d1704d94f075bbfc4ebcc41dfe798cb29c3fe0eb74e9443bc5bbcc5bbfd3653b044f62e0a529c38a7d76ff8385394a4fc5d96103ae82ed067b1727a2757e245715960eff5b8468854eadc5967a52acde709))))))))))
(br 90
(br 134
(br 107
(br 96
(k 7 11 0x4bc2cc9b12a973d96f231214d92e1674b4c893d152a97c2c538a7236c34a947171362c62e858b11630b26d86fb16625d86f7116204772656e4650b4b87122c6996e77518a309740ac451add4e4c44a4f27125f0104ccbcf251a2d364a4a3132486764869a1c65223e96ce41c4fb29afa6d0b04b65f3b4a4de3d87b51b4d2aff)
(br 91
(k 7 13 0x4c5131324d93f2107f44a8cb105891540a0c838a99fa2a7113f5590289518a32c49fa629d20a225474d8189f09fd6c98cecbe89a3c519568913e27ca92054658a0c549461627b4f9c5a6ff08aa7e3ba254642d2f414a39289fa749928ca9246415a68aa7e3701083d2d3307b3bc9c3d937034e8588449ee0b039f81ad325387f51a0445d0647aa4988a338a7e36f1)
(br 81
(br 115
(k 7 10 0x1027b13e408f64c9c48b93f819277d9fe892064c4fb9f91f4d8972cc8ea767b939a7251574d5277884567e9b34dfe24e7b7dcbc4489f3d87b27e0622e4fc547b78c6c424f14a8752647b2cc909e2954d894875989c446a5552255a707)
(k 7 11 0x405051e35f34c2a84acfeda48501a2bec47517929152548ca4e69a265eab0d33c4e234e02254818fb9f9ee8d9c51923659b4e0a11e8dbc4fb202d38ba7c8a9314fca5c55365353129b158c8892548aa62716988120a559c43d9164aa6ca6aa4389154a88144b4e7213227c7b7d8812a676831f64d8f642502548fb4f9c434ca990a560eff))
(br 76
(k 7 11 0x22cab1013c66a8588d9c5212370120c1427c1172f38a6df62361c65f3525ea924a9b7891b1e2548e64fd172f809ac5587b2624fc1d3623697c0566791868389f1e293952ab24e54ace5ef709cbfcaa1cf27848671cc7f40873c9d0b2a64224eb321f2324e4fe8b2f24e48e171b8094520ea2955e295)
(br 71
(k 7 11 0x11739c39d169b20a5892ac309578a0a4c5ee4fe32406162030569a7c4543c8eb317d89ac3d3b12f0b45d1d12f058093509d98c5d0509b3ec75e3250ff21ee70e7589c4a94d858a0a9704bc251a85a55860e254bdd3f07)
(k 6 10 0xf10fa4aa5c908f18287d588f159882ac482bc52a9b07f8d91d819ee9f0f639c8287b7bb0d2e1663bcbc3fe5295084ca52a13969bfc4bb9ceeb11fe78c153639c42d058d9cc7f16282a5c82bdd3e71))))))
(br 97
(br 123
(k 7 11 0xf64f9c41dc8b46cfe4b89727d66101a2a367f4aa644badc5992f2367dc9d2a5b96d3fc44aac7b4bb044e92a3889f9c4954c98227454a4c3fa656e1dc712547d0459044f388378fe411174a6c24a47fa693cfa1c52b6d1053e9ed2ecb)
(br 91
(k 6 10 0x2749b2788f58c9c73854c04f18289b23d631b0ff3e845e7ef124a608cb8bbe4ff89878ccc78cfe0a26d62970ff4152e27c45c8696a1236a5d1e0fa7727d36bb)
(br 115
(k 6 9 0x12990a542552e7116289935254f141e1e1624aa745894d4ed2b099387c916b10f9588e23f916958da3c4d83fc3cbb3596108dcfcfe2a5077fc8484c052a99)
(k 7 11 0x25422c25687178789593b2c99917878812c41bce69593b042cc9391a43d0938a54e60e29b0ff38a5577070bb0714ac6e2e099a2b0197a0b171fe4062e954c87dc3c4648d1c51e1c52abb83a7c226cb45d0511309f1d41596f1878a69f485c4c38936b10e252e862874ba6a55fe182ff0e2b10949ec71305fe9503e9ec4967e1a6676d7884aa6c26e7e717fc160e97))))
(br 77
(br 91
(br 79
(k 6 8 0x1e4829059e9f438a348a9e23c4ef918f12c5ce670abb9d1541c4c65e8393cf3030ff3c8591c51a5343893128c1cfabb)
(k 7 10 0x44d1f3fc1824bd7e261e4399f5632713d3984f182b11fe495ce41cab8e9e60653444b9cf95d885d5c89962ff4b9211f28ea062a660a252f1311d3e57639c44c7606791768192eb131bbc7c9292665e132609e4b17f9052c4304fa4f0ff4be2a4760e1ff1d609e6061fe995182c848e128ec1ce28d0b1839f57677))
(br 115
(k 7 12 0x791e295081ca422b2f2530346cc4f229a34cbb40e53094a85d9a73125225c9f1de9b09589c4879071de41c4fc6cf289cc426259ceddf2121f0169a3c81893cbd033c897c9d2a404ef4bc9096d50cef9892f809e4224fe955da64485013c4f64a54d378574c87f1ed523fc8929a3abe51612aa69bc4a52a7b1fe5d9d4993b91f26284a3c808e24bd074a9bd66a3)
(br 127
(br 96
(k 6 11 0x23aa6c3d276588d699dc4ca2c939564ed4d2ada6ef25c378ee31916518459f56213340d29a69ec16a525bc7da69bc1cc973d98d2aa7)
(k 7 11 0x7f3c9dc0e24ac3d3e670ef3389593aec3b92e1619fca505262254a990d34254f658ce54ea3082aa6425884fe5295414b1388a90de274f6775184c962950ea4cbbc3e8ef3c932266fb48ce29f5d83b9c42c47538bbda707099838d340d273b87c99c69a1e7722a3dc9d1e28c839e43e86754916b10e23e50758a554ecb))
(k 7 10 0x659564bc46931475e3231568eb054e2128ea653f0f03ba06a70f14bc8cf60f965982a7499311c42966f59a5e164c4f11c438a540ceb13e92a4750538a9c4c8e2bb4fc1c34d3e0f3275599612f3cc9d82162cb2644c90343e0e9f0d347996ab8e89912797b04938ee4bb2e4625c47982ab2064bb2e16ef))))
(br 127
(br 62
(br 101
(k 6 11 0x4eadc7c9821ecb10f6c14e8f9116415a64154d7b9ed528f02366271584146634d11ec17b831a34f222d6223436927839c448d0738ac43187f93b052aa7)
(k 7 12 0xb11cc829627b34c1619fa3a8123425952b14789729c953d8478e31929638bbd3ebb06f2c43bd628b1627ba3225c952c64e7b53b04304f6304bb4b8a91fcf7216414f73da5c42d3e5350554b4c4155252ca6a0ad34faed1e49c2dc0c41bdc3caed4eb7))
(br 57
(k 7 11 0x1273bd2a2548f0ef4aa7e0ebb13e27ca947a8c21295414b138844a0e8113a7f102712a54607140a8c1df2f378155099398cf6952c582a70f216642266021154fb4d0938879608849c4c1588b11e48f1829d53897296a6a749909d40a8c898f252d46c144adc2656e13315162f90b2264e33107b264b193b051e1829d1073e5025892760a554ecb)
(k 7 12 0x41552973da9c7392e34c7120f214a844d34a6c9c449029c9fc4092a459c49da2e8d20a52e9aa953a8c3dc899ee9755897518a30f651a5c51a248b53b0420dee5187b29c3f8c1535a6ab060c4d569714e1fd564bbdc20d5622e4fd57391574d304eea344adc3f92a305465b851a04518e28d143819528b14d818b154a554ecb)))
(br 132
(br 57
(k 7 11 0x48c27df30723a57c58a3df25360eb70992dca34f8a332c40962b704ab4d4e5bb05f317242226b77c8952649ec1cb712acb06f2352ac18bbbc4a8949231df3b4a69a95388a5c3d270712c54f1b13b779a70747812a35ceddeb34c83fa9cb351840a743be369324e2c4ef8da3d6ee7)
(k 7 13 0x3bcf945ce71f225d2724eb334dcf25053a34d34a8a727dee34ca258834d2a7ba04b1478bb09573a9c255ce970fe1fe064b8ef5da7ce30711725d6648ca692f1753b04778979188f29c978bb2c279a6818f94749194b40e3acb4e88ebdc7b9f3271559d93b73c0cbb5389dbdd032ed3e1ec77aec7b9de7cb2d2eb7))
(k 7 12 0x116ef0ef73c6c9da0ad30ef8baec24c7b34c9cbbd4ec112e4bc78c8cf712637c5d4ecb1821f282a3d521ec3de969ca071d4153a1772f305050af9ce364fc58983454e5a6f940c60bdc1ce365dbbd4e1319fbe4b0c04aba42ef3dc77b052eb7))))))
(br 128
(br 142
(br 146
(k 7 11 0x24eb31ce6bc0c83a2f0520e40d3627d031034fc5daea322e16eeb40e5e2dce7093cbd365284cadcab75bbcf239c9f13b6bc0c40d276bc5d47351033bce645d8640cb708f2cd3223d56ef7585189928e7eb30a728e3693c5c45d47036ba044f88f739270b781a6c5bbae5e2ad17519072de0af9)
(br 131
(br 76
(k 5 8 0xc323c51b5c2ddae368d72dc9b3bc0c3dc529ad962ed1e4bd214dbbc9f2164d9de4fd2f4f4e2b3)
(k 7 13 0x25c9f1de8f1034b8f74f9c44b9364fa1423c9b7c81ef5d3ea4d66c114e29d024bcf74f8609bc8f27c38cf44793ea32aa8190349e932f598850979f566c17c893a072f13e1f56ef777cec25cbb214fa10a7d7c834d1e4b9f44fdae3789ea6d264fa141ec9f9f9c567050fa518a728c93698d348490c2576292a52827d13b51b5e062a30514a6ba8c6b8d3599de1fcd74fcf63717))
(br 141
(k 7 10 0x28cc129452986214fa9f10345d0211e3e4fb05264618fb174fadc4f8c33f8619febe14ef911eb39388b8c6f927d6ef720a4c80be8569a7e7e132b310a9f9085b93f3b8188f2dcb31025b88b60a9c4790a388853e88569a7c2cc8f34c714fa8e2ed722e45d963dc9b22e7ba7d0a13eeb13d31a6d6e1eeeb26d32ef)
(br 151
(br 76
(k 6 9 0x2dc5b849badde7706b9c5163fceb3dd3e29437956eb77a3c7b87bb0cd78b8b78186b77a247f83bb9e061ac8b7793e9b0f71ee93b5ce23addeb3)
(k 7 10 0x26e069d13a35d4e47a048b9f45983ea9d6e2349d14aa71f5964f445902779945393e7d479748b93645d3e558ab26d96414ab45d467109b779ee1ae4da7d6e35cf716e6b8b335def05073cfc8b6bc5d463dcef35c77a6d56850b37b9ae2ce763dcb75586bacc659665b8cb24c8b539f62ec1))
(k 6 9 0x40c5c75bbc35c55a6d0a4cc847f9173b93ea31fe454f98bc142dc9fa4e8f8b855be5fe485decb1036b903738791ae3f91ea38b851be5fec1)))))
(br 150
(br 96
(br 124
(k 5 7 0xc33fd2b45047b2ca797946a506f93a4249c79bbce71364bbfe963fceb49e5e7d)
(k 7 10 0x186e711226ca71e6973ebfc858891f5e6d71866b9ce7f8ff14e25d86e712ed79d89712b849361cf2b3ea9c25cf6d779a544b84dbcc379d70b12ec38384a9ec3e86f4a8634bc2c49cde1ee7e97bcdae12a909f45192e21e939ed2ad712ec373acc858a739d0b398b725c4bce6a72adfe2add64bc4bc2c93bcc90a5eb72ac79a353623c9725eab12797a9d4aef))
(br 146
(k 7 12 0x75bbc41c9db5e420e6972629b294479565bbaddf0b09b7792741ca35992faf92b27a97883c252aef48676e727e1094d94b3f5996e1366189593acdce25c952a497a7f216b8950954b87d59c2454a95def32425183ecbe4e39d867582ed2783cbca352be414f7cc1d861a7071f2b775825d073ec85af05)
(br 56
(k 7 10 0xc327c7590761acc1e6b36b9d7450d7538b3519363cd2a4f9541decb41dfe2ccef918a385cc47b9de6587fbbe0e0c37bacc4b966a5bbde7092168284bc9cd779885b2d070eb2f4141ee26f35487ba0a54adc85a0acb166f39592342c83bfd2f16627e85a5c4bbfe9697bcdde7d)
(br 46
(br 62
(k 7 11 0xf90a94b9664153e3fcf913e619670b10b39dde7ccec859530547c1c7c95225f5f24675a0eb0cec7f9d66bc153e3bca94badc7c8f95387fa2c85a3d524145b9df231df0b4bb2c3e54a2dc7fa266ba3d5225e959df233e54e35cff22d2b1aeb33e45b996599af3f0bb7fbbd2ef3)
(k 6 11 0xf31e70777c245192e25e85bbcf947966eb15259b5c3cd1a1de8da3ca3166f39ea94424a530d2e3bcd74188d2947f9d652bbcf92a51e295664d1d635e3630c9f966d7798a1a562edde6bbce1295))
(k 7 12 0xa93bc9f35d061b4399e4754793430cd779a54599522cca9828a92ccef799f441e76918b741dfe0813eade0a49c849fe6196e6bc84538a54787d6baa46186f1edaeb321252bbde623cb311b3cd2b451fe91893bbde7091669da0a2cde632c5396e4b966f3959f49361)))))
(br 130
(br 62
(k 7 10 0x12f22e2065ea2ccc4fd3383d7427c5ba0e972e85396ef332c4b9514fd7669c1dfe2dc41d3e3cd2e5d13e856bc8445d0743d8613f072ddd623687c5c59a0e26c9720e9f9fc85af250bb1fea73d87b4bd6e033a6cf6d7598f724a97c1cb73fc8db5d3e3acf73fc7f9eea934c7591b3dd52b79592f1077f9ae9f11b479965bb0e2f3d)
(k 7 11 0x65bac9ab0c598d32cc4fbacc335d2a4cc87cac9b12f478f741d3e27d6eeb08f4f95211e712656646d2ac308f4a9172cd32d7208a908da3d526d075a367bb5d0a1ee46cf76ba15664d52cf411e9f2685d4a8759866b94a9f20e46dae6194b179e8eb2428bb5c7ca964a9d))
(br 146
(br 78
(br 124
(k 4 8 0x10716eef0ea738795b9df27146a53ac73a0ec3)
(k 7 11 0x4c481a94812543cce7908b735ce78189b3aca577823c9587a4ec32466094ad78bd64738e735d07858b735c4d90b12a90cedaee781820e9b9db9c1565bcc536529d70b7785b8954fa1e93b0c3061e146b781873b05a62564ed78bdf48593e29dce2dce70c18490b98bbd3632c3bd967928d4a3bc4be16b775873a2c9516e9f6187520423cc3459024f9ac8ba8c84a55af35))
(br 62
(k 7 10 0x20f3b1174f8f35489b137273adf32f25e16e47a5e1635ce79d8f941c6bcbd3f79887a7cd78bc8491a167989f7c873a173b45c6ba4ef34a830d2e4dc2c3bcd7859cf3b107939076b9def316634d3e2ed0f61c5e435d04fbbe76738839074fdae951aeb321252bbde613e4b9744a93ed72962f3d)
(k 6 8 0x3acc335c25cb39a835e6ab3255e7091091ce8ba8e6a2371754a9475859b9cacc5d863cd3f02562b5920c5dae08f8baa54a5d)))
(br 70
(k 6 10 0x11e4d9122b3173ac9b30d2a990d74ab04818d70816ba8e2e08f399af174ac24318b21e65942982a5)
(k 7 13 0x262ff30cd70d78b9217fc1cf3060a6c9f3c84bdae146d726dceb32129f4292a1cea92cc34d1b98a129f0d64a89aa7cb33cb0d322cc46d3e1e6e759a154a27c254f64f9cc9aa14256120ff0961a642cd32a53687f8738954fc262e7311e598f3132609e67f2a52ac32767fa4697820acde6212810acc6cd34fa1450cfe5490769a562ed713e598b322e8f54a94bb3d))))))
(br 146
(br 62
(br 124
(br 91
(k 7 12 0xf32628bcbc819e64cd1f46d0349c93bce121274bc1c8d92f1761c8427da60c68f93a06618318734fc6c7389f1ec8fa128e98ebf034dac440c4ec9ce6274a96992e27460a5e2e15f39c9c9779c4c758c39091d44cd321289c0d6305)
(k 7 12 0x1d68f082c6c9792b275990b24da6226a9136b3095305368590b1831393b0d2e12128a6cc34fc1c182931ec93bcc9f4d8f3548936992734c1bda7138ba9c16289a3cb39393f49c4594f1b40d361370724226e0e89a3c44d4ec169b9c25e8f989e20e74ecf393c264225c9b608b14248ba768d86345c4c93bcc84a26c15384bd139891390a3c4251353936c16991724c1de0e9b25d96ef))
(br 130
(k 7 12 0x5392eb3083addd69f1ae35c2b91983a7dd6951ae13eeb40d6e811d63cdae408eb5484b8952a53e12e549768f2dd02eb8bd445b86993ed795a2e81ac44b8f35384f92ad73f90735d034d84fbac26c7b9fa1e4fb0d52f10f121e9741cb76190f40cf11a6799e33f1364fc1c26de2b31360f73f79a5daf21)
(br 120
(k 6 10 0x27c4fb5c32c9f778cb3be462cd2111eef7386b8a99792a58a3e2e167271531379c3c6b9970324e2542cde7214d84bd214fc5c89a4e8b88f25e7ef354875c5c89b9ddf07)
(k 7 11 0xb340c95a063ccc12c5de81103182ef85820f4d389625358303053ced4d60bbdce4acb179a548189711e4b94ec17793b858e735c1629ba68bb29d4777c1c87a7e127136e7a6965de216e7458b73bd029720e5392e2ec9740acde721))))
(br 74
(br 132
(k 7 12 0xef1ce779c5512c47c8c335cfb7392714eef79c840b341cc19dbbdce3bc77ac49a8ef39cd71df07a6c85e73d0d73ce563cdde5898220ef941450d4754d2e8390b739de42daef390cb479a0e29d071e661b9c65bbc5187f79b5d0239d070f341d869711e79b5d62186e70c373cec61a4673d35829d)
(k 7 11 0x7389d77d544b9cf1f107242a73bde629cef7c8f173c9c4f87134d1e7c89fa89176089d78bac7d9f2242f30eb4bc161e1d69f121829f297838fb13a9088f5884bc9c7f60be5cec300fe69d362efb152535419ebce426092124359829053cd45275e2d7))
(br 68
(k 7 9 0x414ef12198be48b8e7818b74bce77785bbacc382861bcc61a3ca3089c9cc620af175889a0a6361addf29d1131cea38191714e5bbc60a2072f0a74d96e29cb72addf1328c39cef1568bade2639cb751bc5f31d)
(k 6 11 0x818f377a751d1313c44f9670516681873ace6b09269033bc3c50542d0947bac8b966c308da7e8182a122a5e2d72e812f83a3cd725d67050eb29e2e779661aeb310317828a326c5b946d781bc63a71))))
(br 140
(br 130
(br 56
(k 7 11 0x16e4fbac40dfe6b841d3e5575822ef76188f75a568a254538d74b91e4f9b6134d18645dfe13e6975865c5e133d0eb8384f92e47bae2e1ee23dd71740d631d0c383858bad6e29c478259aeeb4fade56033cfd3eeb12e3ad3eb78b84d92eb78186b88f13fb6a7dd7071ae7bbcd667d)
(k 7 12 0x5b5ae7f88384bd35eec32ba27697c7c54a3cfba6bfd2a09f7fc1c2edfe6bbcc4fadc27e83a7dfe107aea7dae613ec8435cebb6a3a0d3a693aff13e4789f4ebad2a484b31ee484b36994d8da3c1eeff538b36bbcc4bc9f7f89f44dd68dadcfa8101a71b42a7dae5389f14ea94785dbfd2b45c69cfcf740c5495b4fbad6e1d6f712e65bfc899fe75c1d2ab1))
(br 138
(k 6 11 0x83c2c6bbec898c318652a12b383889c3d4e5b8a925e51acdaef30518ba7198a82065cecab3cd2a5d3040ce699a48f0cefb5152b4d908a6adc23490d354ecb09546b0606ff)
(k 7 12 0x35c60bbc758a6bbd8225c75a55962eceb83c5c2c56e0811052f21608a6c5cef3894d3ac4edde29abb8bc1c26ca393893a9c8f398c34bb052aff07d4786bb051610f3fe428ba5c8bc1c22e7d53b052a1f44d9135c52e7108f1f52f2109b29d2a29cfac177825d0225e4249c97609f566f31077b94620ef728ce21c54d32c4edde8bc1d6207d7bacc3ec0d831d)))
(br 74
(br 158
(br 130
(k 7 11 0x30ca741c50d86f714e7b8f34ba2eff1968387b30d1e1ee8b9a71b41d3eeb0eb83883a36c37b9fe20eff13eeb1074f92ec38bd448487bc5c559473f7f8b320e9f758eb3fcd73190935cfe3fc22f1b4fbac3eb5da68111775875b2dfe3fc759a7178389b20ed36bac47584f9fc34a6daef1)
(k 7 11 0x75bfd1705dc865234cef8bc1c9d8ef8bb0495a2e1654ba0e599c5de3be8213f41cbb431412ebbe4210fa1a5cd72568bc9c53966ef60bcc1076bc84738c38bb05f67891720e5384cc85ce9b0c1137074b89f9172112e3fb05cec31094687f07f7da2f3f909e21092e9fc9b23582d77981768d34e831714d26c821a419e9a419384169c85ff15))
(k 7 10 0xc10cb8ba0e60b0ceb0c13ce1e83899739d6087a5ca6b9de72108d73b058646d0711a235f6c129a9691af36bc5434d0f0aaf711e4fc1dd615979a5c4fc5c1c53e1c52f0715258865a0ea2cb4e2f76183cc9b34e4258d349d1e6174e258cb5af05))
(br 152
(br 62
(k 7 11 0x2cc838f75b997170715b91742d9660bbc5d8ef5b99629c8b9ce85bbd832120e13d6e658822dccb105ee27d6241cb711ecb10672f913e539033bd9623ca70ef5987f2349b5382c69a9b69c1c8b8f7a6881d347594f1758adc539171de5b94e6312e4d9274d208a720e25ca789a6ca22074d14e7f9de5b9a608b69a9ca33958b2df31d)
(k 7 11 0x10b1471707f47d2f519965bc0c42d46b3242899eeef1863dc8ba8dfe9c89b3bcb728c519ee7796ef10e78185bbdd862dc2fa8c5bbddff4d0ff41d3623ccb7796e26cb751ce63af92167d8859a636c85fe41cfb5988d196388a32de722dd3226cd760c760715))
(k 0 0 0x0)))))))
(br 130
(br 78
(br 91
(br 62
(br 136
(k 6 9 0x1017fbac3dd86267017f92575c5d212327592b80aa45dd2f20eadcedee898f7112d325dff0d14d465fe495d703)
(br 158
(k 7 10 0x3dbfcc309f4be0292bac3fceb80889933495d70154cac8d84fc05a6405ee27d2e4bcb127ca975c5c585ee1527b11d4adee99a5e030d1867b84bc4c4bb0e02c70ebb09225886bce475cdca72731350889ccc89bae02f9)
(k 7 11 0x1623e5d7250d74cc54bae4b012066389f31d031524fbae321ff210b1619ff390a744e72f986854bac4891d34cc740c69b5d62f9928850eb398d73ad0a9f10ac712b4fdd6a98092c42513638495f31324a80b5c8687b80bfda61ec4746b9ed62f98188190b1913354c04819f24fc9fd45023e602204bba124190c95d677)))
(br 80
(k 7 12 0x1374044e5f3133ac488f92462641c970e665ac5fe40dae0de5d23a8523b191617c92e5490b3d75c5c2373921c8d9ee737ca0628d0389852e1a730f6a91123dc0dfe3e5036ba9c3ae066394d22665bacc7aa8c711fb0be67b090856387b9cc971ef39214a931e7ac3)
(br 68
(k 7 9 0x47499a2e22e99c46069123a10b1d7c84452ec310ad74fc047c84ba7d8645c27e067ca45d640c8b9f3011177c91747e06f18ec943fcc3908f746e023fca730d1112f01a286d053c45fe3dd869f2267f9dd2230ca70f73992f0109929e42496d230d2544ca79cbc63b0d)
(k 7 11 0x63c8c54bad1d18e910c3888973e68a14f2124af18e8d7186b12446bbc41dde3231337fc1c9c92526c9cc75e248be4cb0d11d3ad023fceb35cee186f931d362151d4787c8c375d141dc8f29cbaa691b1373f9290b1d2c81dc3acc7253990af91862fc8f75aa44db1ccb01))))
(br 84
(br 97
(k 7 11 0x3deaa29e4a41c9786b2c4058e133015f87d9113c61a7b53994a99f6214bf1453db1c975887fbce0240431cf675865ccd2e839a46392e45dd74588a544c87b8c8eb92875996bf31d6226419689c3d2e44d4e32c855fc95e210f4b8f743d4e639ec41d3e538f72270f4bb2c4b8909054e63a66027d18e5f86512e5391f29e7e7d2160e31c879197fa5de625d96a1)
(k 6 11 0x18e7d40423c930f947932870faf36387ca1d7f132224283ee02f3265565f83e9a72341ca565bfc254995599609aa8afb80c452522292a3c80a644fb2d7eeb))
(br 95
(k 7 10 0x23e4b0922265b0c92996eb1e249501a88f9848a36b865a1c81aadd6619fc8d91e122ab1fe6ba7d461eec31ee29e06ff65830e569512b3fd0a9f14626eff65c0dd71924a898f92647ca8d222030f46c976191b6b89946c81c95d70b)
(br 85
(k 7 14 0x2544aa1a9b1961e275a64a3146951a6cb8ba7c2851686869b2e2e3ae0628cd307da2f1934d46202d346622892321131769b2d3e12b114bbfc7584ac44f332d863ac3fd125287dcbd1775a8cf31fe2961261b2e32404951fe52b2da6f721e3fe064050d34d321ff213e5e618652bdc1fd864dc3c7ba06ff65a9c224a5102285162253f3f13eeb22e3c478c5d2ad35184fd17213e5e6d7)
(br 88
(br 105
(k 5 8 0xc7222929f4495ae6392e950c71f6d741d2a8513e7d91727e4a35d36a31177f8ff3ad3ecb)
(k 7 10 0x2549723c50b1c30deecb12e4f93922661c3461a542728f21586a1638c312e47a8447c344b8854f8c747c95af0b12a10a954b8eb25c8b4790930cff1ee8f27d9628c9f6b81964a30d2a7b28c12ea1618909f44ba85ae850c34767235d134760e0cb393dd4a4ba3d8f1912a12ec383881b2dfe40d0d0ee7ca072507dc1c4ba07253da55ae9b))
(k 7 10 0x1018db5c8c89ac3e028f08f80be4465014790165a7c4e51e3e897a1e41d331370f4ba3e02c711b8ba0e3cdee4643fa3c879ee4bb2c21e6321f2b39925484a14452e7b4a841ce71b46446cfb44a6a9910f3fb2d3e2370109980943352229b0a53f91b20efb478973dc658ea7))))))
(br 82
(br 128
(br 84
(k 7 11 0x65b0c4c8c746cf761a545991e1fe7baacb331c2cd8ec34a97430cc74a96613f7fa2e7baacc74791b1514cbdcdb3d065bfd169289718e7b61cb446d961874d4f52d8793d27f2d8393f1972d7f89ea5ac37b87b26496c4d8e7d)
(br 89
(k 7 10 0x3fa3c5d9333c51d51a7c75c3c24a9f7589f5d885a7d463e51711b9da9cff0710f3d84ac3d3225a7347848d3685c6c1fe3696c1e3ac70479cca323a858c8eb0f6c33fbdc4593f3f8791fc8b3d86d22d322648ac5d464d487a37174950ad7)
(k 7 10 0xa725cf703fcbd0b24b1d45c5c3aca36b9eef914e23e2e4f8f77c89f45c4b64af94b8ff3dc7cb5c6b99642d1b4cd3547c5d16c31327f87fb2c3f946958b9f23acff095519971723a2162f074faec132a126e3a22c4a9fc1fd2a43d367b1354d88aa54fe992661b61e2231709b8acbd0f4589b21f0b969151b47f8da3d86c7)))
(br 80
(br 101
(k 5 8 0x2ec11740dff1953a2c3e586971d622eeb3fcc34592e10a36c65769f)
(k 7 11 0xa72548b2ccc71f230cbb29d3e6391dbf86bc65f60ff1704db0d0a9f07f8b9ee1b5496b8a74cacc4c8c30ff1742b1e7b1b04fbac97619762169730cbb7c8851f27f0eb429af491763fa543fa9d6612d7ca6c96c2c7bc658f0714e1fdae7b8c34b9073dc96915459eed77c83fbdc4586d214fed7598c31fc848fa07347b0e5b0b1863f8c31765e47c658ef3))
(br 140
(k 7 14 0x23d5231c7b9663ecb363bcc4f98ea30b331d1712b7fa0e7b98e424f78bd34ba31c75accda8f4aa44818eb20e8d9eec34a8b331c759168d87f986a97ba567a16663a3c5998e7b107166f7759037fa54da35c34c22d868f758b323def171fe3acf73fcd74f8f7033ec44639965191e45cc718e838c73dcff8889f29d966d4a88b2a479b1c4f85f5995285061c5d16638c754a3cfab1)
(br 74
(br 158
(k 7 11 0x23c276b383861d85e65d0fb638c7478c73fd46a918e1b42cec25d4785d51b4c7b93531d171221ec82b307b904f21b44ae865d10532c33f93641c4b85730e2eff22e61bdc7bb1d531111e6593631c8f32d5235c9731c53b2da6b1)
(k 7 11 0x22cb1859533926430d52698cb58d3417461c1d1e21717518c32a461c2de606d61c1c8f32d621e683a9c51c5c8b9176b88f89ce445cc7859525d78cb445d07a8887a07432a62213631d5220e7b69bc4b13e8c335cc72ccd308f8bd446989729cd70524e68f85b1de6b144423e2e47c8f2ce0e1a713638639469b146d36bbc65b25))
(k 6 9 0x2cda7112c411ec726c658d742b4d62f922231d6227c969a6c778aa42149142ca49f27f216d35988bc0c23de2f910f4ed1d3f9a6b353875c44759a6f111741dd6bb22243d0778b0d3e89)))))
(br 134
(br 127
(k 7 11 0xbb0e681d0c1373fb6a02a913222e53a46725d837a5c9f1a64d9ec29d7634d5626c53aa45d954d33dcbe9aa31761ee14ea9999ed2e152ab152bb20612ea926e668b08f9ecc354bde9b1110f459a62a5ee2a4bb34e46cb096a6d6232c9fb0d5225da64cd2d27e96aa41f67f1934d7707)
(br 107
(k 6 11 0x30cc6971fc2ad163f8c34ba3c2ccab38839bdd03888599ce021665578a641f4c359858c1d1b3d8b34ca6c81a370b097139388de8bace0ed30fe15671445012a9360f18baada6a3)
(k 7 11 0x5493628da62a4d387a9c8593f48cf954afc42d2e1a6f191b1c29e368f8398fe5d8a754c6e2e264539531b8792f4445d9531b0488da5d9533f8dbed8e43c87aa48db1cbb0b11c65a978388b2443797e731fc8fa5c2469e2fcaaa90e224288a5c43d1f4b9c553071454588dd14fe444b6c8552991f23f92e1fc9754b2deec3)))
(br 62
(br 89
(br 107
(k 7 11 0x3cc79a370b079d76421ee5b011d6819164fcf14292e13f073ccfe20e7f13c4c871839e76d1e691206639ed365444cc2445d752d8584bcde19c6f3d90f0713b4fe0227de29969c9445e0e798991e2854d85892f3dc1c8089f78a65a73d)
(k 7 11 0xfb3dc8fa1e8b9ee8f1f69ec6d111197bbcc45d070fea78da1e4444da170705b4860e87bcd2e1519ea331b10b47a0f0127e4852d5153985a32f36382d92f3d1e67f0a1545119eaa48d9e7197bb0c8c93d265a64f52521d170c347a5e1e13337048c2cce43cbd7e10b1b1198bc45ee22e859869713f429254642593f2b89ecfcfe7148a7c4650b279251ee9fc66da30d0b10b92a33174890b69a3e0eeb))
(br 84
(k 7 10 0x3cc31e032d10f538f95f90e8bcf45d8214ef2f3dd0b21e2427b0f68b97a1d7eeb1112c62e0a758c1e7e17eeb3cc69c1e321e683a2e8713f539ee02ff0f90ee43d0eeb5f8bb10796c3d3f1f29f858c95018bc6d4e1e665a2c65a2292a032d0ff3d92579cfd2e40420299918f71b14f80c1c8792e83a7ef36392d1d7194f49eca4ae8aa658a142d5441e7a8ccfdeec3)
(br 88
(k 7 10 0x13631c539f28bb2da73d0ff31cf722eeb478f731de6226c783c64196bf4587b5d83e6168f17e638c740c9b34dae7b48c945f875a7c75afe7a496161d69f3fc839eec31d6256eb8dafc89b1e3231c1d66bc6e7a1e2d792a7da685)
(k 7 10 0x8c93f1eceb9ec6c8587f9eb2c1fd961c48f0da3ddf27f13641e32c71963d87b4da5d86a70993f88cbfc4cb0c839fe7b53865a0eff25c659fe8ba0eeb1077f91722f0775c6419cfb7f8ff41dd69b34d3ebb))))
(br 150
(br 146
(k 7 10 0x152c722e63bc425cb331de70923e8ba0e808a71670709faa566c779b0c11f0f45d3e23d5623d7e42d0f21669c5c4da161bc8769c1d66eb11e79847bac8b34c42d1e79a5d5611e3da449758843b4c911ec6393f4bbcd6607f34d3eb30f169aad46d7)
(br 128
(k 5 7 0x3ac53b5c889e683b0c35cff4593f236d727eff53911286478a76b8f759bcd8745)
(br 158
(k 7 10 0x2acb329c41d66eb223091163987fcad3f41d2ec314e518eb425760918bbad09598a71e688acd867f061c1cd75998e9b0cb14f07445fe1747b89b47d2e639c4638c783c442eb2d86a9117b08ff10759bace235de258853a2ea322f0748a12d3)
(k 7 10 0xc725ea720f173cca6a2a2ec90a9de614f2365869ac60eff0b319651afd1632cab2ec42cd383ace2eeb10b559461670728e2e2365593658bcd4ed70a90eb48a3c278b331ce62cd2e3fd52718383f9364d0da8f15622cc725d622a522710fe85891485525d7985595271284b114229c975497596c3))))
(br 158
(br 54
(br 132
(k 6 10 0x2acb3244798c365a8465ac46394e45d5623e8bbdd661d69f14e8b98ec38d8b311959962c7798f929cb122e8711f45d2ec3659c4222c3539171c443d1f61a2f11186f3599fc59962d3)
(k 7 9 0xb13c511162ff04facd1e83996eb13f58838c3c8fbdec23ac8b3de22c31173edd67f8a76b8879ae7bc45861f6eb3fc88996c3549a4598ab2cdd612eab2cc7ba36a76182ce2eeb8c87b97e7fbeca720e41dee29c3eef68ba1e36c3548a71d69f16653c1da691))
(br 46
(br 84
(k 6 9 0x2ac7ca1c3dd7e22eb32fd0e22297bdd1755bac759ee10f538b92f41e7eff0cb4b98e758970febf4585392f079f88729c3db1e3625e8d9971708548dac83cfdeec3)
(br 105
(k 5 6 0x3fc9f1ae35ceb8baac28e2e8388dc04f1245aeb3)
(k 7 12 0xff3ac7f9d6ab2ccc31d67fa8c4fc8b559663dd3f539d62ae1220f3f61a5c51917559171eec3598ab3fc7b92ec353a4432c7faac65b0d2e244a325c85758c363863c6cf71ee27c9fb0e0e27c8f8bbad67191868485fbacd75187b3e4ff13f1ef01af9154c922c335d4e1ee8da9c8b25e3ed3e4fc48d462eeb20238845d0b1b3cc22e858dd455f48b0d667f)))
(k 7 13 0xeb11b3dd0ad730c411a49105fa154258c248490909f5d95651bae2e63c6410e4fc5cbf13e8bacdd60de1ed4eb36b87c8ff3d8eb4faecb384811ba4acd0a91619fc5d986849f225c61c1c46d8684b5d661ec9f202c363a6c2c5d66b8b329c5995653a3c4fa8c758ff7d859a1cab27e2e854888bac29f2444fa2eb30ff65ac612d3)))
(br 54
(br 166
(k 7 11 0x121156405115d95453890a7ebb7da026915241da648450962cb1215996307446daeb04c9e6559a8ab2c5a645521446dad715216346e92264f380cd45f9fe63aa4aa08b3de1e8a83cc82a990d26dac303dcf346e92c3549a620e47c5cfb29c23e2e2fc4ad2f59bdc5d967077dbae32912368f825d562fcf758b2c63bce3309)
(k 6 9 0x1ee2c51669a1c8899683bac1d70b1eea9a4a02c335c1d70b1fe61aa4d316661a1654bce9209f8b83ed1e4face0eeb8ca44799374fc58d0d611ee63bce3309))
(br 97
(k 7 10 0x2456625d4e5dc944c88f35c92bec46e934353848c95013ed11599fc8d9ee9f98e22eeb3dc8b9ee975587b9fc47b1c9f9ee97538a2c6c9fbdc9ba2e7b89183bad671908b4fd1b8a9220ee550ee4190883bad1b3dc8d9ef6b4fe324464a1e68dd1602a9)
(k 7 12 0x55d0ca934c5f9662fcf755c6421e8baed3e730fe2ce322cda654a1c21281a8e3269825c8534c0481916519494bc64d35588bc04d35d83dd244ce8b01264405193da9d52ff232699251f71951901265255489f2a576404849f68bc648188f87a2f255588ccbc92c3c232fb4f956f7069bee5e1bd3f070919292f495526988f11e9f8cc5d66eb04bd1653c052559925558912ac92c05a6d7)))))))))
(br 134
(br 74
(br 127
(br 96
(br 83
(br 77
(k 7 11 0x187292a72d14399a4f452529c927233290f2630b699aa86f12f37ca4634887b15f93a666317693a668a451439caaa12f9d9bc63488b0cb5294e43d933553edf425d2740cde19d4305b154de3d8248e33f50cae7d949112669fa970750cc622cbb43d9494a4650c318ce2b8df679382cc2439946339544c9f6421cc518e6338f41f5325b067938678787d52d0f819be5f4d)
(br 119
(k 6 10 0x40c93893cbe964b05f89948eb7273992e0aa264fb55819ec4b88781a2c3d8819685f98c99aa89495c6326696bb)
(br 140
(k 7 10 0x4ec58c5c1bcfb290ce15cc3252333987330cde4a4f65518630cde3d9fc39976458819ec3d8f7979cc3da5ea9aecaa22a5dd4cfe87296a187d21ea621c5505fa1a9b091f4f652caf9fc3fc3c16e86f725c83aed8663)
(k 7 10 0x296f72964e61f1525c2b8518e64b408f63192343d0e710911f652438918a86f1ec87a286f17687132c32127b3f8cb177531f641d76f9094d0c39d36123e9ec486566597650df632d43a5b0cc61bc3999652d76570fb398a2a64875dcbc3f883beccb3992f1fd76c30fb48e76af9492ab619490f3ec39976bf1ee5fc2487abe266aa6fa69ecab27))))
(br 81
(k 6 10 0x34d231714d7c8a1ca465c5caf091f623f458b8afb5c8b95e128d1ae1a6d77d89da674d1ae6997ea1ca6127b11a4d90749cf725c3dd1abf9d834d2284cb4bf948711fcd32362e6f10926dae99)
(k 7 9 0x469cc9722c15cc62a91a8710945ca5a64fe2648d4792ebb0671ccde32c3eaed1e1bd2e1767117e8b1a6389869712e2123e99dae9b94869a2cbb176699869711e2ecd330d2f458b849d76711161f576d3133339162066722c48ccebb3ea6c34cbf2ee123ea350eb1)))
(br 101
(br 138
(k 5 6 0x2644da9cc31278498649c5c4db1953a445386d34e2e1cc8b6192734e12a1)
(k 7 12 0x5dc249930c2a8a9af8bb4ca9c879a634e4e21c93a9d772312724f09275560ff2721e7340d4e1eec329d52264444aaa7425774d13240c2ac9d0f538a73dd2761927848a11275593e49d1953a442a5872114eb19f90f156d307f53c9c3e89153aee466d117093a5a63a5a46a710e48d3f095dc1c5d9a61369134c53aeee22ee221874334c96aa5ee22c7f34ca31cc69aee12f9))
(br 131
(br 93
(br 132
(k 6 10 0x8d0ef40a9c9d877d553d9985389b51a043da86c24927e319a652c4f9432d779745189f28d024889722a7b50d34909429928e9f84fd4b53d865a1de69d867a58499dc69a71)
(k 7 12 0x1ce991524fa2258becc30e78a927161969c4a15384f90e58cb62e25e9fc84d349df62a5875912339d4e1872d49ce230d422972d889544790e4f86321d4e11f27619193bcd38ba442e96d38825ce29b999337787b20471284b1938710e3278c85884f9c6972d88858a0c61a5d4b3ecd39c8ef18c99cb53f34c409628f266427d))
(k 6 8 0x29c3182eb299f9c53612913694c867e7b54a5c424348714da9c4fe5285936c34b87d1c427a949c6128ba5da6b1))
(br 136
(k 7 10 0x2ac19eaa19e8abb1761a4c3558bb29c93b0d333da5c5d88d13eab2ed462ec61aac7ba8d2e1f7331872740c29c7d33916bb15229ca95f91955bdcf74d14e93854afcc325a93a9c54aadee4b5762ec2ed533313a30e5b2717e53956f7478a949c4b62ebb286939272a8fb54aad46f9)
(k 7 12 0x22b432967dc9cbf2ac2ae4280aa4909214553654d0311e52d233ed4f3f9394d2ab3f77aec39d324ccfb264d75585514ebb0eeab155514554c94e49df67ba686bccc52e9a24652a72662a29c93bec6b9277daadf22ac9f13e970d32fcde4d9ec45d213489f42d223eca726d773f136216555f88ba44d755c5454893bed760ded32a42a4d311e71afc5cfb55be672a3)))))
(br 97
(br 123
(k 7 11 0xbf2329712ea717eb3232ab0973e8972fd222aca6afcaaa9099a9cb3399334b8a72ccab9393429c97889115491138c1c9c8b3399164850146d113f9011072ac4552990559531f3d8a783840a9c910bf47d53114b84bcd47f23e47d1b4b57e3faa5f2cb18e2350e4d494d0d174b88725c49df28b9fd662361be5e7f11b93be4afa1e7dc5d4ec1)
(br 124
(k 7 11 0x11f1ce5fc9c588fe4b9761632d0fe58c2425d629d9384ec9e222163fc5c389163fb9e368f15225a18d3a8f93838a6d0b4cc9d88f85c9d2e26c9faa5275dc1c4b88b13f54a5e2e27e9783b2c4b87da3e4e3f857d1f272ec0e32d4da161bcbb42e4e9783826e3e83a1697057cc6b1478af98d2e3fc9daec1)
(br 125
(k 7 12 0x1af1b13a2ccfe889154442ec7f2462a1fd67178da3c879214463624288c6c24f239091b80a22a73f9110e6b311b90a22a96391713f46e2ea72020ff1b91a22c713f2f91b424fee75da6445e36879110de47acc468e2b127ea963884a9c9f1095391b4253e7122e8f5dc1c5d811e731fe4f175387303fc5e4ea76b87f4442349947c2c93a872945d8ec1)
(k 7 10 0x711fd1742c1fce7848e745c566470f4585361e93b9ca2a2e5e990a7878a9639ae2fe4e35cc7858a9246bb23e2f1b17663a6635d178d8598f72d12e59d164f1104cc9d176390f1273989f2f6b92711349e5e1768787c8c87c5d4ec1))))
(br 107
(br 96
(k 7 10 0x40c97a772712f5387b14f3bafbdc4bd36fb1ee7d9a64bc631a6146fb93ced2634cb329d0ef90fa8489326a4264e7b538939a6b329df224ea77dc8c469a61472725a959162766f59946d37c818c97a4d4e51c9c2a6979bca2a4d4e51b4df7171a631df61a7171259d95f2fd2fa2c05670b)
(br 81
(k 7 9 0x7d8fb46afc1f6f95fa4c9f02aa12f95f93f1713229b274d5f61119abecf645c93bedf21373b4450713284c7c9dc5d66e7091445f21eefb27f172127dbe48b9f7273881d5f6f9548489e32f424495e217c9f7cc5da6ab)
(br 76
(k 5 7 0x216ab07b939362372f8589b2070b45acc25f3f46e4646c80cbd0b11697b9d6621c85b1e0ea9)
(k 7 14 0x4d98e4bac48da067bacc7baac0ce39a6c91b4c274974d9a725247090734d9a663bec63873c252e715883ec9469c2434d2784869a16b2d843c5614465a9ca534f09392f69be6c28888778c94fa34c7f1ce85a5cde7159c1c31d5242c9715285c1c4e9ee4bbe56222cd325c42d2e1e31369be442d2e49ca97bc45568f))))
(br 132
(br 115
(k 7 10 0x1272bacc24e7b5d8ef1de939c50159a643d8fe0ea3d933275d93b26d1f49d66a30a32657e122f924e77a65771b12e4f5a6253032320b73b779369728ca1a7ad35992d45ca1c8c51d3f77881a7d1f3bc2c4be4dcfe8729033963250a5dc4e32d77ced7707)
(br 139
(k 7 10 0x1152ec28d3e939a6b33bca2be42cc8c89f96aeddf07069aad2e15697778ef1de5153d5353ed37cb2c4d53b14d4d562cb7b88d0913788b32d0eb1778bb22b3d534af9de3bcafa26a70c69710ebb69d15f2c1)
(k 7 12 0x49d82bf0b17b9de1ded33ed4e182f749d7f3b127608bb1decb23e46c47a5b27779eec114e1cc97598a75dc1e768720e8d94625b075d82ee36ef3dc59977079da7c8f9de3dd96ab24e5f8bb2fc2ccbb3d93ec78084990ea70f67db1c23727439f20e63dc9df6bf609962ec43b0469c945398e2869f5dbee0f23)))
(br 137
(br 96
(k 6 8 0x3ea9c5fc450b45c69893a1d175fbe41a6a7438d38bbdc45d2e21d8e1ec8ba1c1ecfa22d0eb15f97622c24f233e9ec40e2246df2272d349d0397a1d4eef)
(k 7 12 0xf72ec7c88b55848a2c7b8b27d54afc0f1549f57e48c368872ade2690b22ece27d77a9c22ef117e5d8e7538ef55c452e8a88591a21d1754afcbb09192aac4595f116e78d9761a69155a9df28f0e78a8ef918a72463eaa57e559172468b936f13bd76992162fdce3dd5639d36a30ab5397e34c5494e8bafdf2034d22ab4bc5c558d38bbe5eecb))
(br 77
(k 7 9 0x91a1707182166f14c8993050b7db1c25ec1599561667b12358b2c978b391b04fa48ca58c791accab4cbbc3ed464fd1b0bebb0aa1bcf24bd1133acd32e720e304972adde3044b677077c90732c8da643e9f67c92f5147d0fe8777b0646a7)
(br 85
(k 5 8 0x3c50b1a6f911542c535f692be57ea30ef8b8f153b2c779ee378ef3dd4f11)
(br 139
(k 6 11 0x5888754afc58a9c1e33b42cfb928638dacc7caec5391b2ed0e2367b93b7d93b236d37ca9cde42cfb2ed62c103aafdce0d37c9452e33b17ef942df6c137a8c21ddecb)
(k 7 12 0x77ac46f29c929f630469abe7da3d4ef9266929f62fcc71de7cc94fb3a8bf1f2b317e6f17efb07dacd1e46cbb60996a743cbc445de32cc15385fb05f7230699f431962fb25d660b14794660bed8e3052514660bed7f0b07cafc1e277a169dcb4d3929f6b3478699d4a6bed46e7)))))))))
(br 146
(br 50
(br 124
(k 7 15 0x10ea72ac6b98eb11522fcc31866b90b3bc9e3ec9dd2d5f93952c758a3c24f35438bf11e43b1d622fd56c111331a2e52d0eb494b09b30d8f5f2ae6644c8739c4d87f55d2c4384b1132c51e5f98ce61fc87618872c4f6558c74dd7e4e1363f98c34e968da1d1778adc1094dac5ce5ba2e558b726d0e39c559e2d74590b2dcd726c5ba1d8ea3)
(k 7 12 0x88adc5bac435d5640d235b8f64d58229cab20685afd16186a72064bd864dadd8e1ed53010c3538a92c452d62c3639014845191eb1305ae42ca3225232cac15fbec35d624c57e35c5fb0d5220e3d9dd6ef104d92343b2d6232d5620e09b88d2e630310e4db1d6e10e55a122ae4f65127989132c53684cd582ef))
(br 68
(k 7 11 0x44dde8728c21d8251afc518c128d0e1134bddec14daac31c637c8632ac9395f819e223ef1a5a1e3a49cf940cc714e4848a8ebbd362be24f5f98a22f913355d2e44606ef0450ef4bd0e4d956ca27f0325e3af189adc4b8fb49c872fd4e49c8991b5f897a5be45f9274091b4fbc480b1d6ec3)
(br 62
(k 7 10 0x44c45de27cafc88878afd3225cf165b0c659823c8c1439231f7311f6c323acb11b22ddec15fa9c34dae35c39d16c310b2a5f242ce777b1d1e35c85afc859a6c717eef609070ee83a2e43a4eef65ac44ed2f8392124e81cbe02182730c14db1c739318e93144e2303212485364c4c12071189a5dde475171ce4cc4396307a5d348997e44c3c97f27162d3296c71a84bc4cb10e64ba36bf22d7df2b7)
(k 7 12 0x73afc5fa1c25d7ec30f22dd0228cab3b8a3418a947b5c2dcde204c7618792dc8a9b07f34d4630d9616ed730c778ef5b9d51e1a665ac44bdde3bd96ab1cea3077c6c21c811e5f32740f061134852ee7abadd360fec31cf210cb24e81add03131f26b8b74d9e4136815ba8c18697a3ab7838ef60a1d4e59))))
(br 58
(br 91
(k 7 9 0x7f9013c5af170cb7f89b73c244db0c2fd2341e2e20e914c9866522e39e121394bbfc4b90725c7b9cbdd86a1139265117f9394462626288bfd9618e7b0ffa6a22970c73d92f45809232127fc1c3fe9a39e727b0ff44ea6972064bc45de7d)
(k 7 13 0x4cb0c4bb2c4b9ae63986116c3093be58630d1a3ee16425dec74786bb1c6bb4c739ae9b5187fa1c7f9de8f65ac451861bdc43bfc4ca12ef65aac12f138884b9f532031e635f164a18b8d77dbe54645c8bc4c4ca46ff10f8ba4e788977b8f77fb0d96bf))
(br 154
(br 50
(br 96
(k 6 11 0x4bd2743cf722249e2eef0bf4595553c0cf912743cef3e54e9b08bcbe020f65bd7c877cb5c558bf9187b9de738bc24638b735caf880c9d0ec77c8539060d68720ca7a5b1deec3)
(k 7 10 0xa928ccb1f28095281adc3e50e618f9588d716ec378ce43bcf740e5e21cd717ec38d8cb1272a5ae2a5872f808b711b5bb5c2dca77b97ec378a643bca5bdc5397f0322f279888b3ec16f5f399e22ac8d9565fd7e4ea77c88b3ec789f221cab979ce77a9d360a72fdef3111e2dd0e55be58711))
(br 42
(k 7 11 0x30deeab1127ba9c35c43878b0d7ea744a641e2a714ef761891a1c49e46c35fb2c6b880b5d7ea30f95f93621261a22bf1f29b10236a9cb23e46d5086b8ef26e22a70f16ba64445ee49e022fc3dbdde2c344adc20687a9d173b84398689638a131cd72fdf2212872fc21d5640d6e2ac871ed4f137782651245d095084092f3bc754e8714ed70ab448c7508c753b0deec1)
(k 7 11 0x304658a760877b055620640ddea74256e9b27e7c8f73ee62788b18da721e28dafd323e4f1404808991a69fc5de2895b8a722582d70890fe2fcf74498c4494f175b92743cf114ef765878a265f9ee894c9133e42046953bdd82c3)))
(br 50
(br 162
(br 96
(br 124
(k 6 10 0x246978c321e364f1169d8779a66f30cb78b91b48c53cbd0e266b729cbf319cc4d9563ec4da1cab3b8c31ec2c4f661cec1bd07171063d98630d3687638b72ac7ba9c3e90e29cfb39afc63a6cc727)
(k 7 9 0x7349ebf170c793c445f9ae42d1763bec6998e45cab0a761b1e22f71467b9a610eab27895a5ef74cce62fc9b132ab32c21eca1fcbaa7938ab52d3f34c34d5f8994f3345bfc34d3618c875f826e5e871fe919ed4e3dc99b1c735b8d322ef749d56ef))
(br 136
(k 7 10 0x24e4796eef16e30d7e639f644c29d8ec37b854c04831ee8197c7ba06a77f8559ec40d1b53a2eb777cc446c53c9ddf2315631d4e0c761ac4a74788bafca75191714e4dd7c236a7439571d09baf84dd7e261375f53ccd6ef9)
(k 7 11 0x6b9873f14e778ef65c8c4cd1b5b962f92061127cd2ca929681a8e363bcf91f2731de4cdfe7caa499c0d6e40c77c8d97750ef5b8fb3bc77c2c558ee1dd6eff98831d86b10ff2fcd75591758a8c31abea48c329cef44d429889990f4b24e8b8ef8dd7d62b77cce42247f98f23908c714ebf16e63bdcff9888b31c2258eb72a60299)))
(k 7 11 0x8ecfc808ef65c8d071077fce41af0b21277c8c77c745596eff9088ecfc5b97e8498f238091d78a6430d6e18e77c6c5f89977c9e462dc7ba067f8874ee4ea730e0f1110e44cd75b9563dd861cd2717efb0872ae4eef91853c4443a349390940c619f650e13278c840e668713381a4eab90d95fec1))
(br 96
(k 7 10 0xa17b93c7f9ae7b9cc1869b5b87d5f94f271278b8d72fdf235df645d0934c39ccc8b9f628d4f277f81be2ea306f52dfea708793aadee770f71ee999cd6e22ef749d5624f532467fd94439561ecab3bcbd4eef0ef5b94e57c8b91b4bebf1d0bf3ebe4ef17e51bee4ec7)
(k 7 11 0x779eeab0c753861b1cab44a647c94227d121275f9ee48531445fe49dae8928556a30ef22e84932ff5fa463db2c186f95f8c34d94e3e5420999897c489111ef4d28911439ec5088dbbd0144ebe3bd1399be4fa30c5f44ca718653a27112264c5215391729d1388bfc4462e619112f9614e48bc4626f917eaf91769c0499a2e40c7353bbd12b7)))))))
(br 82
(br 138
(br 74
(br 96
(br 70
(k 6 8 0x6ba2cf307f6b8459fc79a2e7363bec4783f8e6c77dc6422d861e68b9fd7606f799f6731e68b63a847f8f3293178f87dc048f8bb7dd25ce30dae79)
(br 150
(k 7 10 0x1bc7c9fe799467b1ce6393d5262e45dfe73061a5cd7319a675136790e735df28b98e1ae7f618799ec8b8dea325663a2e732c9346383fd869724e7fa9c4f5014b916d731880b1c799ff1f053986f39ea02d73f9a65d)
(k 7 10 0x3ecff1fe18e7f7dc9c638f33fe8719233010fb919ce1a6d739df20ff2b31de630c3fc9cd38b88ba9cd70f98f8bb1278ba9c799ce49d1761b1df64047991f7cd0c93c5dae7f12f39c3f8df177cb4cbb3d)))
(br 128
(k 7 12 0xc749c25d768d18649d667f0c735d499688b12e3fb0e9aa92067f9073fcd731c9e92b2a43f952c7a69744fdce6b87f2a58f25798739ae63a6a152ab31ecf2d11a3f8794d8e731d533d889ec4b5864591a3f88b2cc8bb1d528f2325488bc6d0908b549767a1af2f4ecab18e6bbcc79b9cff9689f46a8c548619fca936846d526d0fe549767a99)
(br 120
(k 4 5 0x35c8bc1c5d96654bcc938f945e823e69325)
(br 136
(k 6 11 0x2a445df21ce83d2de72d11635c95a2e9708f165e6c7286659463c87b28cb2bb46861a3c61bcc8b986186fb63a644c8eb50c51c5d763cd66793f8f931d361ae23e36fb3fd533d)
(k 7 12 0x55a48ff3ce334d25b2514693a9a819f60a37f9e67daa446df67fa0e1874d79c9c96c2e9245cf93fcf307db0e2e7fa0e799fc7d9f23ecc322dfea99e8e71f681bfc5997163bce325d1f640c63a3e0e4f49598f192129ea928cd349687f9ece45d96793a162ec84c9e7a186c78c975e613e539164bb0c1cc7f91a7b53aed962926d0f33fcfe69cf532a1)))))
(br 80
(br 137
(k 6 8 0x69a6b1d1e635c73a72a4c7434dce22cd36bcf582f91322464d63b0108b4693b9ebe58206d47b0cc12333d08b60a35e6c7)
(k 7 11 0x3fcc301fd76f373be4b308b11abb65a7c80917838f939d8230d0179b1c7ca0e4c8c76085da7d960852657660b9c9f182c780863bccff40c22cc78c91b0108bb4e7af92ecbc2031d1f680cf497a6453a021fcd3a4c1ca49f24587f63bcd6623a46c0c7991d80b1c32cc7468d732cc7aa88d8092734c55d2f9ba02c79ebe58287))
(br 128
(br 38
(k 7 11 0xe735c619766584ba928f608bb73892a5cc3136c16bbe48b8a34493661a7c236851ce994d9964f52d47aa41fd765188da1461b047393197a65361b50946c7cb0445d2f8daa51ec70d739d0a1ec8f22e852665e0fb424fe7b23c2a44f9863684a1463a650e5246ba2e215cf3525e7988f73aa546b3)
(k 7 11 0x232549b481a34978f996c947c93e5486398c8d22e45dfe39d1763aa51e18c1ed768d5388508f27d0a6310a47aa56623ca330485235373d29224a51acc92b1c7c9765a3e45991163cd63a1f24faed1a892221ce6bbe426dae8b6087f2343fcd745845b5d82f911ea908daa51e4db1e7a3e42adf31126426c8f4cb1e3a65))
(k 6 10 0x659475d18f3d15231ca9478ff518a931de731166658a9478c751a4463b04488f309b42e06216a1c0dff1d05d9469f31e228d9888b8c7789e618f4b18e7991e65cbc7398ea37ccb64a89))))
(br 128
(br 124
(k 7 12 0x88a0ebb32ca74944cdfec10ff41d273dd82c3044c94a74f9821fc8528d6639d0749c3f93ef761844d4e61c1cef03fb0586f731cec1962369b639f5822ecc15383be368509b59c444794e7fb06661ce2cc73a6e5f0320e77c6c5d91b59c9e4a870bb7784e947279292b0a1afaed0a5454325e8d86bda64b2760c5c6b8999d69b18288c9dfe1967f91e30ca73fc45ee125939ef1132ddeab)
(br 154
(k 7 13 0x5d957170eb6b8ab2cdee29c771bc8f1fc81a6d8e266c73dceb2ec48c75d45277baadde990b322dae16687638b37791731c7598e87478d727c73accc751c9493a0673887206996384c957030a755c9dde11eef30c2665e30e4e11e6399acdef1113e7b8973dcbb77b2c29e6639c555ee50a9c51b5e0611736cbd8ec1)
(br 164
(k 7 10 0xcb187070a77798f1b20635d1731cef8dd348d9271671b8ba140a363967070e65d94b2ed8e59cbe4e24e59c1c31d363f865555274fddf2f818b33bc50936538dac78da6435ca7a5ea78184dd3c8da4ec309997a9c4792753c5d8ec1)
(k 7 11 0x1172cd0331c4fd8e44ca381a6c8b841d0af722ea3598f745c8bc1d8e3dca30ab51cfc9f81c64899172ad470b176559820cb99a373d8b88b8ab45dee851ee9959859a143190e8ba3c22c9345d4e45d1ec121610e7b9f4fe9963849d671120e8da5e41dee8525e7b9568f0f755b2c4bd66997788dc5d031ee40cc76099631d0345e0f1942c998b38d91b284ab7bbbf0a6d))))
(br 80
(k 7 10 0xcb77ac44289db1d82f706390ef7838b13dd971916618265c6460996d38b98e9acf44ec59a1d174288714e619a7391868f1864391b176d38ba160e29c839ef3b09f42a1c27d7677939215a7170857baad963dd3b2ac0c74d9a6413ea1c0c6c389a2f4920e50cd349e2e84cf582f9)
(br 68
(k 7 11 0x40c41ccb09b92cbc45a8e0649ceb1ce55a63037788cb1c4595622c45aae62ef7bd747385dc4dde1deab1035587f2767321587317bcd481a169a8998d845cff0342d464bd35055bbe5e3d92f9a8c751c0e4af1077b2d763bcf1428a326e7230c7b98c9987f2ed4e871ae778ef7baae2240ca3031b1e6641ce7818ab52ca393c4444cf644d1e51bc64af9)
(br 62
(k 7 11 0x779e3310e74c606265de265e32f25e839968cbdc034d0e8559c0c34d0a4588b4c5ee2747ba068b58bbe2214e29da635c65a1d370331d82590d3818d37b8f7226bb2c5de7885d84787b23deeef59c4429e0663b06326d2768b87f10ad3439867888b14b47b1c9b19663bbc42996d3588a714e7f2da31863904539650e9b0c622cc74386bda62ed36084118e4288b31d1e08543a2e8b65ac662f9)
(k 6 7 0xa72cc8f18e59a8c29e062c5decb0ab7b88f6390f14e57556f70eb589ef277787bacc7baaccb0f722ebe7fa8e0711))))))
(k 0 0 0x0))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [100] [106, 94] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
