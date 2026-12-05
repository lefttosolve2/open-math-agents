import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H3.R1.H1.R1.H2`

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

def rootR117 : Nat := 0x201080000000000000000000000000
def rootB117 : Nat := 0x20000000000000000000000001fe000080000000000000000000000

lemma r_bits117 : ∀ x : Fin 218, Bit rootR117 x.val → x.val = 108 ∨ x.val = 117 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits117 : ∀ x : Fin 218, Bit rootB117 x.val → (108 < x.val ∧ x.val < 117) ∨ x.val = 217 ∨ x.val ∈ ([91] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed117 : ClosedState 218 (rootR117, rootB117) :=
(br 119
(br 106
(br 86
(br 136
(br 90
(k 7 12 0x8f1ee970a74492e1b4818ee7947aac34cf7127699e4a347830bdc40eaea59ee7941a7c7d8752247d518771123ea9e261dc752ae69a247d7ba4c2a52632c54a4c2a5265191ee623ea324c658892a5265b0e623e691e5464991ebe1973b0fb2f50d1f4b8791c411cf238cd44ba2a9ca7f1f41825e8640e767323e40e768327644952937d88f23e47a0c39b2c348f254a8e9687)
(k 7 11 0x8b94eb113a3c9ee868b11e49d8c91729e5a970b98b94eab09b5883f8a625c9b514a89b4faf79289f2ae51c7c4b9f44ed2f0d8b94ed304a8ae7ba6d221229512f96a1c97a46f71064bd0e794b84794f132544d92e79079a285b96bdd7220c4392341a4c23e874bc299e449bdcda47d0697658478835390e9126a81a74438832ae2e7b9fc91a0618c7b698651c46d1a4751ef3b41a5d62fb))
(br 124
(k 6 8 0x9107d8aa2ea12ac389154881e62a972369365bec14655c4e6a7f84fa0c4792e4190ea30f786a2a4e54189a4d42b5)
(br 134
(k 7 10 0x2d4d346424e325a9f6698aca54cd91d44519ee21c69a469f246ac90ea3232919778ea4d6aa112d34dfe12e9929e4721156117509fc4f936790993ca5e4612f3312e28d333cc5ca78c88b88bd46467f22e91a5df61f68b9fc3fd233ea8c539f68ba5da6b1)
(k 7 10 0x4d56b4146428cce59c3e942794bc8c5254225e462865a1f6325ac2c908794b52e19aa78c88b8b254b2d4209366d04a15a850a8c4991f2112eb169bfc58923163358c86597a7921c48cf28d9a6b10f22c761464da54b3682fb1a624eab26628e2e53c656246428cce3b8b12831f4bc8e06117266978cac616f5))))
(br 92
(br 122
(k 6 8 0x1210a12ce9745c8c66c641bd424d917558a134c96a454f130cd22f2d48c2c126d3509173a84bccca725b1711653c8d3f0d)
(br 134
(k 7 11 0xa125293232465f62052144cb169a9cb193345df6335212c6324844090aa1232b169a5c222b5246a14987bc447ba27170f61bca6448ef475588b3ed367516a58e2e19b3344499c5e3245cb13ddf60fa7f22c4aa428d2acb524258c544baf49096266a9e469f)
(k 7 11 0x25e95a2cb5464a387922d2f2309b14e4b99e721267f40d22ff13625cab48c2c4b9364f89151e262448ca7c4f9f44f9364baf5620a133ce419c9791cac1949b3fa069166bec515555e8f79e93d8c89f9684fcf422def2d5593d1f48b45c9e8fa4f51625e2ef76981e67a7ba7d6a0654893e95cd48992a58d54aa963b69f45392e1e53ebd0792466a2c97a4a87ba6c9f1a6972276314e48d2e5b36cb5f711)))
(br 90
(br 80
(br 134
(k 6 12 0x6f2e2a8a629312653d1951889a167f8ff69d6cc122e8587d5899b1933ce44091228f133dccd3b9230fab1246cd8ca0c7b88334e2e464cd91a7c4988b24d51224499dee624d2333491ac6331d)
(k 7 11 0xb13349589796251a04fa66d3466a07250a32c952464a385854c949c9531981c741ff199692b8e889cc481a174928242e924bc69d3632813e93124681d249593f1966c548589f8b8938983ba567da6869bdc18cfa4ea8d0b1264193b1392889a5e44e927d8a84f94717454871565af9))
(br 101
(k 7 9 0xa325cce41c44519f22762245511146f93ecc48e8f728df21ef1d88881bc48e8f7368a34ad03111ee22488cad46f93ec947f93d9c851bfe5628c58c0e3b191524988ecf4f74b8329378cc74204b12ca0c9b8819e9f5470d)
(br 134
(k 6 11 0x810b18c9f466a241547d1a626246815193b4cc466733f43891a32692468c9f5621c41a646b166a0c4388c9f5621f59a9f19a112510fab12222c49f2ae46719e8669c43eac6331d)
(k 7 9 0x91849cc5233ec5433647192329ea561a73d0931ce7a7d4f925102204fa21d133d1352067b1941c4420ca3889114545e9131d98822d06b10e63c5261149f9b45941b343e94d274b2a38cbfc10e49d062644e6225a92a8ccd28a92c4d12f9))))
(br 94
(br 83
(k 6 10 0x8941c34146669828386c8c8b8c1898336627d8a89327c27b45304fa44a0e221628533458b049f86bec438f95199a1471710a408e22cc452af1)
(k 7 11 0x123254c62ed33ec4c5f61f5254c5a69f27a92892a62a3968082733c83ca5d069f7dc4448c45e72d35183ca5a46c8c3990a2c52efb2668b9177d9233eb4d3f0d0f98b917858f94f84f9461060c6414ba7df7119ebc40f791c452e07d92c442626f89a2a0fb2588be5a60ff989f5e2226f90fb150979889f9288325d2b117d896a5c91a6628ca992b4c4191b4fbee1a9b))
(br 96
(br 83
(k 7 12 0x24a4e6325888113a599e8654abec0fb130ca957d87d037cf62e956983ec4d42f90ab099204ce245f2d32321b48191840b4df28389bd47d84a8fa81698ab10e5892ad34f8a1040cd51189a2e9db4d1909fc4426489286734789bec1ea859096251c8d070d)
(k 7 11 0x3ec86b4c4189b9398ba0e3222ef907d107179c93f0d69a8c3e95608992aac4f4fa92b4c254ee0fa4ec953d7bbee222467d264a52ac3ea0c3dd070b7a8993dc1b672b11eea32469f86a6c44eaa147175565a42c9d1f64a147230fb1307d9cc2c44c8355947177a86f1fed3147899ee26e6f45d4748d46830d37ba7e1aa1))
(br 122
(k 6 11 0xa726c8e88ea8e1a19c19e1a81a2c9b21a958a75063aa391a8489a06117238688ba82a129e3aab21640d3e274cd9589749c50c0e3b1909519aa190a321f437a3c1f48baea863a46450d162cc7616f1)
(br 134
(br 140
(k 6 9 0x25c48d4ecd14222d564b88ba8c973388b94e670d23e99a8b418a10837fa543fd17519f5a739262116831e488b4cfa2859a9f0a126c97998d348c9cccd4f1d)
(k 7 10 0x20c9b14610245a8c83a781e4f73ea0d36a108b5388ea9c9b4b8a325c650f24ba6d432329e48d3612f4f155458f33d25291a6d0610491a6d3efb01a4ff41a5c91a7eaa1564f9163ed3d421f4a11948e8d248d113ed554e4443da0c91a7c53c7536d3))
(k 7 13 0x9b09128d3645c5409f22eba9b88b4c10632cf5f640c20d1653841a1c9d7dc45e295041d561642c25d170390a3a09fa7a561fe874d9f4819f6cd10b3fcfa66cc62aa112e4ccff2670b788ff6689ea544188345833a2e835184cd2341a2d4e7d9c810669a9c977dd3499a2e25df69d13620cff53b365622c7d13a091d35e248e2a81a2c7f222d33ebed3e4cc78b2ca114691a9e3b19))))))))
(br 86
(br 136
(br 134
(br 90
(k 7 13 0x28d3e1cca343926511464b92a206418e69510665a5c8d906a724e9fa5a91a8d0e40c7328c96a0c254e641a9c3dd0ad34f8853dca33e43ba267b87dc6d0f7722642c75266914348ce64991f42d2345c8fd654624c8f1264b9944b93cd3898a325a9712769a7d7e2aca31279a88f42a0c96a329323a4fb4dee752468fa729689342c9faca3a99)
(br 125
(k 7 12 0x10aa734c8d8bbd568610a692867b10ab107b899a6759f9459dc842a4859f8731e46728abd4f89d1e426cca7f1068525d632313b4ba8a12e2ec97b29648da46a3a6cea16491a369b4acb417e25d7a7b27e8a2fc25a3c9d4f7130f2b15ccd4107454852d9d9232ce25eeea3c4e86147899ecf9156658995f9a67f25)
(br 105
(k 5 8 0x474930835fa7c42ac415c9da0e8b1713e1264d93ef728d7a4751348d7f25)
(br 95
(k 7 12 0xf69727c27c7b42a8c4fa0c2145de7ea1a76533484a92e4fa0cc242cbbc4e5a4b443cfe472512727e3ccb6865ad3b055d56771d818ab21c4a9ecafcb6260e6870ce9f04feba929a50b1d2c646a71272369394e864fc558f7278984fc9d1d8189ac4e5a2ac4aac64699)
(k 6 11 0x45c58a9c939039d94527453a8a799182469b92a2f451a43aa4a48d367d2e65a970619685c9645ccd51948e2e174919a442ae48cac54e48d32ab)))))
(br 146
(br 85
(br 100
(k 6 10 0x13a3992e1cc9e25c4f7c89d2148ea5cb3130e64b8fb1f69d25cba1f67f214972649f212fc4fd0a4b81ccd2570e64b9053a95)
(k 7 12 0x50d3f27e572869fbe4908d71de7e84cbc1a475518a32ad049fc6412a6141843584da4ccb48b9272b94e4849e13e835192f0ee5912f69a3c97bedeec111e1dc97077979f2fb35c174da8f898fb35c36a3dee0e31d0d2f9345461c49925e52e866b9f65449d4fe3e694aad4a1897aae732443fa65f6bf))
(br 78
(k 7 9 0x23c7d246970a927c41895aaa5d96fb09f7bb4c47475aa89f264f92a4fa1cc2da65f6bf0832e8871464f92e713a8f910e499b4399269534893126771a69f4cad4486aa4244994cb222709479131f2bf3e9177d84d8e6699a49092a41b08872fc34d125dc449dc9f7dc842b912952a68ac9)
(k 7 11 0x10ebd2d44993ed313e4ab244f89b6484bdf6952469f5f9434b89726c1c4a93ea7da6571923dd2e50c7b9f57e1ee899f51f69c749d8d12f682246bd8e94348d3e2949f146bd23e9585a0c4b81b612995a8692942eb4c42c25922544aa5c41becd310b4a91d548a310ed13aad442c7727e42548694ab268a8f)))
(br 142
(br 104
(k 6 8 0x162ff274275628f123a29fe9704ea8d3e1d48f24e81a74ff438849f48f49ad44c9193a89323d6a055194fe27cf34111e4ec6562ab)
(br 90
(k 7 10 0x1b4f90f7559438d9ff790f23a9321cc5fbfcab7c90411d3a21e3628c877f935559c4216b6504d34ad1e21c23d3e48d0e55a8e8628c873fcab8fc040d3413688db266a21c9354cf435c8f9a91f05d47aa41d53b47a3f35a2851cfd2b47dff19)
(k 7 10 0x2fd53194051b0a95fbfc2c46bc4d1f55a3632458aacd32fdfe47e02990ab1ff1934d624648c9f5431567c91b50dff555fa9c162c934c8d9febf9593b1031fe8d966aabf2768d8a54b8711cc9342b24559fe10b578db4e7b09)))
(br 138
(br 124
(k 6 8 0x2d451a965f8b1c7df65545fd0e5aff12f84a5a4bec625e939e52da1aac49843d7d4650d5621cb17d8aad0d7f1b)
(br 58
(k 6 9 0xd325afb03cd0d560f34b5a92350d1f4adf6d116a48d41256fb3c9418d8bf69a5b01212698b50f2d1425562fcb534d722fe364b469c9c28d6a28cb169c7dfe4ac5fc6df755)
(k 7 11 0xfb126d31a68f16a5f84dac49369bfc4f96a5f9a6b9093a46a1a9c3f95cf26986996aac7d92f849a626a8fa5e7934d2d558fb34d2116a69c7d2d7f83fbecb54252d28697b4c4d8d34b465c8d2e795c8cc4a8ba4256250d3227d090ab3fe86995f843cbc46cfa84a7c4393e499a48f91e995a85ac9c49c5da65f)))
(br 150
(k 7 12 0x2aa689f44252ed7106fb0e65f9a67dc6c29c49906254e6fbaa94385bfc698791ec7d1b52eb903ebeeaaa792f52cf7a18870a29cd0f4315639b5c288ba2ecf252c633aa3c7c9a27daf84aaac9f0a1a255639a5c698d33a90b34c85c4d568f0ff46c8f39a1c1fe8d9a5f64251e9336884d84226123ebfc4f8fa3c8956488ccd4eb4512a6894328d564653d1464ad55fe694184ad84b0c2532b5)
(k 5 9 0x14355442636c923e84932d325e13649a14790f236a5d727f8498e63aa1636fb))))))
(br 124
(br 100
(k 7 11 0x1172268dcd48ba120ab8fa37015acb48b8216375584849c6c399272f2ad6b1d08ea1689ad496c5c89c251e4751345c44e5f0955bd43052a2c69390833a3690982952fe1623673214970654397ea11063997ec104f498732143aa5e6721848931cc9faac438694aa3c5fc6e02284c11f635d422fd829d1f693c6c1825093d0a1dcfb35ce64baae2725)
(br 127
(k 7 11 0x4aa450150c32e3a32e2a1f5551964390951c565aa118250d62ab10623755079a0c54fa073aaa6b1b1438dc554e4d51584afc809821271b66a1a0fe5585541d8c20ec72d13749b2c96d0c9a8a799c6e2afb11b8a88324c43a8d4224f3527293a6e4e6371523e8590e52cfa66cb4a18a32ae6f1d8089cc75a228c5188f21a8fa128739cb582b5)
(br 73
(k 7 11 0x45c334872dc4c43a2644e2a66c6c4962e8d92546e26ab09292f2da3d6a4b88acbd175587ba861a1428087d1cda2b51a2ab8dcb4aa892c2517455a25590d0ff250ff15508519ee0fa4391f1597a84979ee216370122eac91b45d1d05d3e8d31597834c25eed15acdc2672192896a43258b89f93f5593b25899572ac66a13378a90121ccd13f2864b138684aa424399432af44aa264050eb533636fb)
(br 154
(br 125
(k 6 8 0x7312192c24b095632e6f1524a2c6c24e9612121c4919fc95571303fac4d18a8a726d9b1b19a808b09e42150e66c6d630d)
(k 7 12 0x345014dd0d212688791a2a3122688d1245af13a08a35049b9ef09226d129d82424d158aac42d1319a39c6eaa282454cdb0a648da9e86212b1212c186afc9b913558ab1cc20a8ccd8d91f04de5e798aa16147378ea3d0d808752148d051c6c8e4bc9552d1e23d5679688438e70b44d0d42582b5))
(br 46
(k 7 11 0x8a8425a280a3e4ab5212142b54785ac7e36146aca861b2d0bf398426d6970fa2c61abf418a112e06ea18ac2421d432522ad10d18e88f3a9252031d4550eb551cdc46e5a2561a54c2c6670d19737139acc6e2a097a86123e922632c2830a1b0d1c848a18689f8d8bb47d664afb)
(k 7 12 0x196a1a0cb9a86734b91e42492b443aad547370d15183aa3c1d51e50a1d6a285435f8a732c96a4a737dc6c508a75f8a15a89bc95f70d08fa2f39456c614c86ad41c46992b45464951d0b58dc547dc36863ec60a368a9eb4189aac4953625a8e9434be2a1d45aa1e4a655192d16a5fc953a4dc39946305069bad45098230626bf142588bf404c19685098313182bf92bee1b47))))))
(br 142
(br 134
(k 7 12 0x9994e84ac493892c4d33a39fea111b329fe2124cafc5193228e8624e36b58084ca1283212ab588631622ea8c9324a5aa1249d5c8ba12ff50cdc13999bdc8ba12ff509393fd6319135272ff518d24692745cf7498ff404a15f8934057a45cff273351fe8558b4c5a8a7055cfe02a8ad686162a72d6364fd510bd2d442afccd9fc064b23)
(br 132
(br 141
(k 6 9 0xa324cab156498d139946b50853d94639afc26c7b2be9b9566324d0a1c521404e6c90bd4bd212fce628cbf2c50a29c49cde2ad3)
(br 146
(k 6 9 0x2845192b4cdee5284b95693344d3191eed310e404a15fb245647ba94990b2c950825c5eaeec72f0ca5096a5ea8c3dcee36a3e0224c8714a2acb534a8da337)
(k 7 11 0x11f12664a7439cdc9f8d12866eff26e5a9924dcff419374b9373fd7f57292405921ccbb0933256a52a5e3269897524c9292d3a2869d246bcf4699931f0a516a9ab26a7195584ba95352d44995731cac165564549740442cf4c61f468a3c0c35968a85276312e5d8e6428c99a8a13456a2d4a18ad4c1fc97508c947b4e6f2f)))
(br 128
(br 141
(k 6 9 0x1563fce651847aa4d149ad492847aa56ac916ad30d3152c93e9429b0bf2842fd52c99294e282ff48c11d3e47b256a85)
(k 7 12 0x1471f13268aaeff09328e6e233350cd49b243dd264b4a951cdd1e23d5628c5aa3c8faada32f1373fd464c94e4d44bc8c9aaada232425aa321e6a34d928f1354b8630c68d51cdc14c9bd150e4dc972a546ff08f3c946ab5ad0c5a97e649a6146d31473f142f79b83de6e4cad47bb4c9a8d354b251e49cbf28cd33dd5725))
(k 7 12 0x34557430bfa4c6c968a52c4bfa4a728dcdc4787955c0c509234dd7e27a8fa6f634b42c67ad39c8ab34cbf2833d8d8b10b5438b55199a284d3588338733c8c7035f8bf2c5574128225d62d1a1bfc858b1284b5226c934c2c4f785cdd1e12f4324b0b2468cc0d3a2c4a1c841213cd0e0689d04a7282b545c89851d06067bc9556f5))))
(br 127
(br 134
(k 6 10 0x1592c248eb248d4e48df684c0499a2e84b044a97e426420835fc066a990a36989fc8d2d80982bd2928c91948cbf3ed961a733a19192333f304999f68bb4e72b1)
(br 138
(k 7 14 0x197211f63eca7a1c045f830922bf21679122879a8a326ebf21cb221d5232e434106d508a925602688d390846c844a8f64842aa551b01344cd9a9211428707d3a942bf0daa48a91b6c2cda0a648d88d08749beca165a944685f97d226886997e34cd32d2867da3602bd1274dd234194648c438ab3f868c8ccf63146554fb2852ed39c828c532c9a3412466758c5192ed3a189b2ac5597aa334e36b1)
(k 5 8 0x21ca346c7c2e4999a8976491b47cfb5ecb425d92cd04cb2e5b09)))
(br 133
(br 100
(k 7 10 0xbd4b8ab2428f25e90a5cba25d7f2526a0e6b525ccd9689b2ac55a5c14c7312e834aa3e4b0128a0e23c92ad71f53e24ad74d825e5b431364651339cbc7ba27392264ac951e4b412eb596d0c25ca09ce5a44e132f0c15ace48997e4ac9556f5)
(br 82
(k 6 11 0x11522a8081e57341172f54241cc8f92c065a9711b4d976a10bb8a88f1fcbb508b94952e4dc8f41c646088f28cf78488bcb428e5a3dd83250c1a6a6a4be83097a848a4250aee2aab)
(br 154
(k 7 11 0x113424d107915556455094054139ad45846bc662a2e5ea3061b3323e3d6863051e18317202acad61a8324620c971068f8c84ba2623d4641c662e1aeab68827e328f11355b5e12b12022e50d405094b96740430c35095faf44b85ad052d4dd1e494b512555b5e1247c4dd2d5aa3e022fc9186da08bb96aadea2362d6af374b44ba2b233d45ab361a99)
(k 6 10 0x1371159ba0c4566e28c838cac4bd0496127acdd0d24a868f596a2a5d4c845e6f0d0975fc55635907d2ceb58a8597a9150ab7ad05320cb0d0d725cf233a371558828297399731517e4bc357b23))))
(br 139
(br 134
(k 6 10 0xf728e12c104f99b35a8942990d3a8851b4d82bd097319394191b4e5594d5461069aa8da64d5f626e93d3539041cccd39ccd63228ccb1562148d51c6e46b1)
(k 7 12 0x334418f28d8b969ac49e8d346d6266d04b19a72102957264a5c50a3eab08f2e52e49d571928214160aad4a2a28f182ab64c9626f51ae244d13046893264ad65a26a8d048a5c838c9421432f55a944bccb9b8a6a944f9af358cac497839cbd1e23c216272f55b25ea4b449cdcd3068d35359b935294a1a08a1699e45ea8c083a6a6aab9b91b69ac62b09))
(br 134
(k 7 11 0x3048a8aa50d730112a2ac835f9159083cc066a990d30f29fa88a70834a8f29f28d822fc8aa4a4f4634fc4d9464bcb6ca6914696a7c419328d80af44d92e28649d43a8a33650f250aa28cd34fa13a65a0c9b0feab25d3226c831159b9ae7f0cd8d84f455968725df628c4188d21d474346d4eb1)
(k 7 12 0xab14a504d15e962b946c494a62ea732ac58c852da18b9338498a54b962b9659412c54f28258b5c588cda0cde36fb0c92746484bc7ca14c9415a94eab2e62627453ae45a94eab81bd43e9f625e3e34e2a49515328f5264a51ea10a4ba564ac955897029e9a798a95c3ec3e9f6798aa949a8bf8aaf572126fb2942f4c95964f2d1325288d1f4fb5ec549f8bd5066e7bc963701))))))))
(br 96
(br 122
(br 124
(k 7 11 0xab0a12d4a39293a16ac9147378fc2425a9ca8e6e2ac9b90eb52fc3eb264b0b0999b8a587d51c944193f2d5a89d4b55611e399069f2ad93170c93e87d34cc92d50234cc947829e6a649b5562d49ab4d3b1305096b39699471af2717ebb24e26577434e65b0d)
(br 133
(k 7 10 0x9d51afc8b90d7baac0ea6bd4e5a1aeb50d75a95723a689cc349d22e7baae6a990bf2750d4f90d5d89d2d5aeb11372d4ab9281b69b0114b3dd06d78c843c04d717255aee5aa511e2fd562fc2c5ae9b1628f3e88114a4aa3c8baae5ac9)
(k 7 11 0x14d2944b556c9146295724bd3d14f4d5586bcd4b14ec0c2ad2f9a84f52d55a9682588ab64c4c4f89f4c88b49d4729c6594e9f0a75ab5d630d14a08148cfa52d356243441a95421aea327c27d06a5123458d7519092470d41ac56a2843d9628313596a444c9629f2ed562c4bb1069f2ad9317)))
(br 134
(br 90
(br 124
(k 6 8 0x29ca32229a8a7a38b128d139ca0c4b53751c043ba7c85885a0c9f9289aa7d398d843c0469a7c9ca02a3a0e4ebf)
(br 136
(k 6 8 0x106a72026bc2c5f9a6255311a447946539f50629c3ea8daeb104650646d7f570859e9233baf52a20639a05729f)
(k 7 10 0x4ac8c91a8c27cb191a9c262959193927d4613f2353848e6295246bf4c9190d79b8d78cc5c5f8691f54e4f853a8daf2358d346b8d7858712329512a5fae53e14e34d234aa7d7a2470135c20d7e6bc2c9f4c8d71466ba2440485a0cd7519194fa5424ebf4fae51a20c5f8d34aa7c46523418538cb2351b5d6335)))
(br 94
(k 6 10 0xa313e6ba6c4a52a1763991a41a553e40c226260f2850ca959e9cc3d96225291a167a8353855d1b4a9cc4aa264fa1489aed36fb2029c9234f91140491a7d36d3)
(br 74
(br 88
(k 6 10 0x13320685a2f390fa8baed07190f794a3235c46a6e6226cbb1368ca0cfafb1338c93e24f55465452468ccc448eaa7d418aaa33332aa8c9f4fb5dafc29c839c93ed3)
(k 7 12 0x13efb1461ed4e4fafc0f6bf34d4e42d060caa76b9761297d94ebf22e94b4d3e810919a7174f8b1c5d4607d2731751a0cd71f69f1f6bb94a3441a6e2864626c4f936bb7d8a313648d470124685a0c51a7c2b9294453533aed7e9926e2269b2edf645c4fa9da62268d9cc53ce44c9394064a53c9c2064a7daed7ef9))
(k 6 8 0x17f112528d17ef90bf32ac43d8a10ab2346845a1563550b9469562c5f621da61578195593cd4aaa157e9f13548d1a2c5f6d7))))
(br 94
(k 7 12 0x12a9f112b534c85cb42d5124acf416a954fa1609f7d992951365393e89a289f34c4db2653250835184189539a7df6d1064a6ca79285aa9d1227c4dd06a313efb68c242ee2e27c46d3e2547d20d46b568820e261cd2aa727c7ba2e12d3e1bd114db4c4a83ea554621c9553ad4236954f936c992be448d3648c5ac2d4625452a6ca728c32448d2ad34f923538b551c96360875aa9c255a65aa8dff01)
(br 146
(k 6 10 0xc914a64c0434a160e6d14f84a9f48593e9da280d28351b455711095a68d111e43a84959688f21cab20ca3146040caed25541c9c5f8594a992734e845906bf102a70bf3a94940a8cfaf9)
(k 7 11 0x68a7cd73245588335d464f09188323e174b528d125439ae51a11e4aa7cab64c0427da22ac39a7d724044f992809cc539015193d27a2a3621c952aa69afc80a8dff1104e91f1742d1b5554247d1b24f4512b519f60208327e2f4b12a4690226e8da8cfb390468fb013994641c9da2f9)))))
(br 101
(br 90
(br 142
(br 95
(k 7 10 0x11a4c8889f5629d1233a88d4e9321e29d338852a5ee8b0893390d7b9321c438c04d146a8c81a02232f18893348e1a4250d4c90d46a5c78a1a84aaa425a246cf1078cfd0332c35321a31111132c34869a2ff4e90d1a30318d4287)
(br 81
(br 104
(k 6 9 0x1c452a5c95a2e6f2745891a1552d424e640d3b450f98ba4f1b11b3ea2e454bb25e1337236819f2f1)
(k 7 12 0x3e484a07490939ba470d24e40cd791c0478a061a4b24dd5325123808f992a247891b3fcf13e8ff4247f9e29bbe542444f19284bd05233c4919c6032b086ac44dd62a93e886ac43fe1a8d38880a3488a95133d0af91654a3e8a9b9114e903789172ae6721dfe4446911643ac438a361b190de91847a946f48cb23e66e40de21bc9348e1af5))
(br 88
(k 5 7 0x78a844ec8b4195381886d0c84a1a7cd4c6bc0cc68f)
(k 7 11 0x8f2029311a9722223d1b80844a3da2a509b9dd2657c84cdd1e22a60e06f11ea68cb481c24404a1528259cd1e5d4bcbc9292325e0254d098c84bbc49d7a8f123c9d6890121a7124681a843fd1b8089d23e4a89206f514a4e8ff2070950b46b210d38d54d123688912a51113e91268a767a870a53186ba8b3b418712669b9119da0d2e1429b994405113090a54a3c88a748cc3526f7))))
(br 124
(br 134
(k 5 9 0x1064b90e8da5451917419768084192b35b09947b9dcf5236bf)
(k 7 10 0x1171a49597e46d114a88dc5d0968d3451dee64a12256f188a027d1091463266f318bbd44ad0950895425a27a8f5284689ea95368f54688dce4889272b256344b19b9e27fa0c97c04fb1512a2566246e0245dea21c3451e7fa0c4e4bb8b92f8aa4d420c939c5c8a8d18bcdc8ba23454b93112595a85012369bb44264818bbd445dea809a28d2222037d51e92419f5472d))
(br 136
(k 7 11 0x1314ad2f2c4fa8b141256692c5a34d03ea4cd221c8b23c835288b0d13ea3c45a55633d0a536897c0cae0baa9254549f43288315cfa81a28890699ea542b8a9349f5e20779792ac925e1f4d32b4ec94b184e92a63a1a4614aa2c04d114ab91a225cae7d35e82176295ae425928f1124a9a240d14809926bc6c176814b926b997cb4499066b849d7e9512a8728e8b1038c8ca8f2463e89aa46d732a8d630d)
(br 127
(k 6 9 0xc91424c902bb14a17e43d053264c04519015067a036cb683014c931176f1087a08a39ac051a0faa310347aec469313e8959ea0d63150bf4c89acc5014688f28cbb1614e50e4dd23aca0d630d)
(k 7 11 0x4b9ae64c0c6bbd41e28d2c5f7150c90d78da967a19293c6cb99688dcb41f5e227a5fa5d731546c0420315468938a699e8e830ca27b5d630d1a24c91a589ea12f7aa9441ac5350d1162f5a689996aec3d53228d62d70930da58a3c4ba05eac9848a9a649881775738c666a8d0218c6d73ec9ac651e4d437cdd2351ac61b17)))))
(br 122
(k 7 11 0x12311d939ee86a642648124e9f949038ea744c9035f9e240d0945d924a54abb12e94868c0d0d097459a281a1b2345d1a4048b868c06469752ae423d1d5293a45c8e917034691d13386c9c5da3b035f81f49922e3b037888b1e31d42410a8b18d1e41c5d924c44ec9d67146d709f42822b4d3ea7cf2518994e91713ca393f1545c3646b1)
(br 82
(k 7 11 0x23250c2464c0450bfc1773750834507118cac48c9011f490a22957d890ca424cceff50868bec22cbb190ca7f88b47a85624043392b0b19199cd74590aa11264786735d16fb12390a068489ea160248d2d2468b88a5d7315)
(br 134
(br 78
(k 6 9 0xfb4fc441964640c6bc5d098c8d727df619493a8f1113599c75e2b112748e221e2222919f6aab141893aaf2909993c453e494458f127e4aa92643fcf13e90932ac4215623aa863abf)
(k 7 10 0x1f68d232a10f17ca223e5115d8102bb27cfb29236f950afc408999f68117ea1948bf26c2fdf69f88ae426e461068b8c841c4445c8de213e20d7645cf44193e5dc65f63dc2a4bb94ccc43bec266534390648d3333a2d7eb1))
(k 0 0 0x0)))))
(br 136
(br 94
(br 81
(br 95
(k 7 10 0x2d44188d9c5e27d25a8e8ca4750b7f90b14ef94acc43eaaa8e8650cb55948911c53b250b529c99aa91d42dff0111d93a46196524044a932f98d8929ed0b408f9216831069f4753ad11131331b7c91b0b52652b231f53e16a790ca998e94f3de170d)
(k 7 10 0x869014350e435eed312d86886b4c949fe86cb4f13ea5c58a3a969251068ec341c63b015a83ea0c9ec75e2a72164353e4a48ba4685c3485bfe5a4043fe56a5be50b2363985f1c53a9f5a8b51f2a717649d172093d3ec35e2951ee474814a65a1133cbe5091628113e8e93141a745386727cfa8ec6d6ad1))
(br 61
(br 105
(k 5 8 0x24a1f52ea92364965e9f0fb28af998a024a49d928fb86a6c4052e3ed36b9)
(br 120
(k 5 9 0x3ec81a9c819365149ca5b5910346d4e7dcf52a1325494f435fc3429e863ec2149d95a9e06b9)
(k 7 12 0x129274a1a270d0a73468689ae454848907134d82752a1cda25c9e53e27c3ca548d93f89b5c3c9121af291af2532879274b995c0d4e26cd71ee96a54d11a345082989a29d276a1c34275519aa2a2551396ae52efb25286899244689729707d344e625d729f2aaa92561ce36a7a18428b94890d4bac4a0832c950d2e6aaa91064363aa789afc26cbf103929f69539892c4c4fe4abf5493ac9)))
(br 76
(k 7 10 0x12d13646cff5fc542d63a46e6a892361e4bf2d62a2171b96a5416a85cb52a5f8a71929b1927da4cd31a6bf8dc048aa5a1773f46c2952e5dcb420d63157d84ea0d7ed10835f84fbec41afcd317e4da164253ec994c94968b17d858a0d6a44cb15384193e5dbc420c734fad52a46c588bb4abc5360f21e442d1d2bcfd0a1945f1553a4c43cc74555aa0d7f0d)
(br 105
(k 5 8 0x9d25c3890d448fa9f10d4bdf62463249fb5d144ea532f92a6c4bcb14b936b9)
(br 95
(k 6 9 0x878ea9c9790919e761ee8dcee8628a6714e68a751b3de469f1f692a1a46d0d8e89f4bc9294f1d91a6c25d624f89f5384fa9caab453a83)
(k 7 13 0x869e440972f710613f4586a3a9d09325c8da7da20734fc8d2a0ce849ccff13d8ec3449a471b53ad40f2a708dcf4f2950f2d14f818cf284a5d7629c2e53b2f14ef912fa2a369f10946d4e6d49897c8c809ae654d853be49f2c458a7506fb0714fa360e64ea369f4a91d11b7da133d13b254db242369f7d89f5388327a9f16247d1b23b239ea9c9b86897a4c9b29d72f1))))))
(br 90
(br 81
(br 134
(k 6 10 0x9ca04973dc46d2778be49ea329f0753e87526487329234491f46d3e11f1919446506af827cfd3d919f562d723244865102438d2897c88c9f562a72268d8892663a34d3e3de16bf)
(br 142
(k 6 9 0x29cbf4648c8a95397e711194c57e7c8b1232d72fd527d0ab6b8c61ae75295528912d93a3e91903478791c46ba25565150323292aab274e8ada86aac9ca735e36d1)
(k 7 12 0x8090946da27d12a3fcfa47d2b48d0678cf45f9ae4791948cbf4fa16106ab68841d152a08f91e714f97434502204ab34a0cf19e8a6a0427cf942d02831f2f13e92b25685a0c204694ad2a1c5a29f4ec9442c4c9360235d123e441a7a27d0b8ca02813e8988ab419742ac734f9ae419a44068a514d647919217013ea0446cff989ae994a8790fa812722548f1f53e5d8ab6bd7c48e8a45cd755a0da32d)))
(br 71
(br 142
(k 6 10 0xbb3d44c22e32b10fa38912588712266a40519368b140c55c4d521630344e1ad713d358933c89da5e5ce4e9320d0e1f47920c3c93f22d3b8cc0d62d1)
(br 134
(k 5 7 0x12e5dcb5190814abe4818b9c6506539a69f0fa29893a62d732835e7693c0e32b1)
(br 150
(k 7 11 0xd119295274424a5b09b42acc64047d2044ca544094ad1419a6571453e9630c7434a96306d31d0d721067d2c64ecab4be865d68a7c28b7320298d0d2a1764aee6931574368be4464d141855b468628a952e6270b)
(k 7 13 0x1627d25e95a2cd312a2134b68d34528f134e5e2e47d2941e31b4a94b689753e254459f5633d0d15284a95c4abc4fa344f71033dd3e5552b325f252e1695a685d1b4f11060bb81906812acba206d752992570d1408c90d32aa125d38840a0cf13ea7e7a1a29f3253b25))))
(br 76
(k 7 9 0x1010ab80a5a890a63b8b1ab89732827c4d130d08b20c47606f19288dc76022464747527e068b162194d25fd438e92398a0e1abf125a69315841be631b10b98bfe5a4b53908b58891d36164fd64859624fcc61a95)
(br 134
(k 6 9 0x7ba5c9f2e47ca3a13e8e91d8d9a67a1f4476465319562a70d727a9f3487da4745216b94088b20c8dbec45c8d629503dd06b14a86720d4e3dd2e49d2346c93a375734d3ebf)
(k 7 9 0x4bcbf5ca2c5cb4c5f90636957250ff2e51b688f72fc55a564b4d14e2a4fa23eff1271b68835cd6a55c869174791628b1f678c6d2a0ba9f2044a9aeab0faf192cf48d9e227a89558224da3fd1b54cf54e25c9f1310cb5545aa57f1d)))))
(br 82
(k 6 8 0x8f7db443c4fa1e255a652abb1e234eaa34cf13e8ab34e7a12b45a5cab34d1eb9112202994d85d3dd1e26c4594e8f11e4bb4562125789f46ba25771d)
(br 78
(k 7 11 0x34c27c97aabec20a3af1464475e27da6c7883dbc43dbed3eb916207d41ac68e3c491a4e8d9f4fb24e8d87991a9d3e15244c949184eeaa5934a9e3a51d1d0d33ea7d460674fa8c8ea62438aa3ea0d32bf)
(k 7 10 0x24a90bc434946554f13ed4344cf62ed32bf17e7d8d7788ab3c5193ed1e232ab2fc45a2ef108a112d790becf6b9099a1833a64858989929c4c9964613f90c4d230855597f1b10610b3f46dae657d89f88f459770311e838c8ab11b5fa2c8faec9f8939f5173394745d16830a3a2e4235e4f030a722e8a4cc8de2b1)))))
(br 81
(br 94
(br 104
(k 7 10 0x678d97f0b13746d255a90b4757f0924625a92c2c92c766e2468ead48eafe370112a12b25328495073710a469374a86f3ec6c41a756a13325125899cc2464a9d0952464a8ac6d7ef91394aa3a17493292a1a6f1b8a91546ca8865968a58dc76022953981891a54a513133a371547491a6e5f8aaa032f20cd616f1)
(br 95
(k 7 11 0x2168dbe50922aff216475fef111346df23fcf93c47fcc62a950ff8a93723af19787149d3710aa711d378a72664649ca77fd5637010994a8fa4dd0b26f23809098e9290aa3e8f72528599d2a992f2a7236939277fa3a85ad6730d08185848c6c30922554e24c48dac7413ec4d0b7c8912061228e9ba5285947919234de3b312061a216196633727e196631b1374a9378e91d1a64685c360325)
(br 74
(k 7 10 0x98c2c2d50248a62ff24a257315a845e6248c95a6f910b45d0292a461234fcc4f90e240ce56a27c40ce5a70d081859fe1032511b3dd328d9191b0699291b4cc8c19d32ff699374351b3fc86a3620c999bbe492c2d6b012164d62e2d6024050b16396c5c8fa163e50b54e2f0d9c83fe5a8a92386d3c4f8ceb512380a9c9593986c5e36f1)
(k 7 9 0x1093fc7fbc43dd324252e3fc43c6da610e4bcbc43c6de30109978909698f134e730d0f908185a47014365a42491a370126a91c35a7251f2788505f2b59288323b231179cbc61a11b231fe0df1d48e36b5093a9f238dbc602a7))))
(br 90
(br 146
(br 124
(k 7 12 0x871a4041d8e267da09e2810ba435324349d408a9a8e5d1330d8089ac349d78a54809765163a0f1a39d4930ce97875a2a05121153c4bb4d12f9b9e31d12d1073753502789f4a59e29d9591d23c9d27280a05eaa10fa13a869e2831bd3221a890dea09e27d0fa4ea84ea2852d274a3a169b91b78c34a09e27d40afc149a9a6e41a04a5a6e4dd0678d34ba26e898e841d2cf10598e9cd3ad1)
(k 7 9 0x10d21a80c2c8a9ea80a1a4362e19d0121a2ed02a11eebf85a64789ea8088f0d73493e8b93785a0da2a50f19592329632295ea2a54e2a50d2021a478a261a7511b809e228e6586a657e43495a325921a78aa499508559e284a241e2849a50644a95a31d))
(br 156
(br 124
(k 6 10 0x2543c52b0d22f2b098c5e5a8e845a36f11ff3722ed386a24475424766246e0249c4de4f6b86afc21689a068244d1f24f0db5bd41f62a0fb1542c9bc5c3ec6e5a21c9322e8d236789f63ad1)
(k 7 11 0x1350a12fd19162d185919254a17fc542259a9688d9ac040cd409a28da08a150616f522e7f97e4648cc5cff58893a33532c50b085a052a42d128cc5e6b0d078cc57e3c67a19c8b8c93d22e9a9537fc6478942bf868ab216f1435ea07122e167aa35a31d))
(br 141
(k 7 12 0x26f093fc3462a1a3153365af910d789f210d7cc9cf75f845e160bfa69f5f31568a7c1633713e4693258c8e1ad709ea3499a08a0a6f151a69bc348a975669154ccb5f3012020859ea1b233e92b034963238687180cf54e24d231324064652b5d123e4592a44ca2444916548f9425267fcad423dc80a343988d37aa46694e7ba2c388fa9f5f93742446c044dcba2347da6be5a31d)
(k 7 12 0x508bb68c2442e5a12a5d2666b010a2a5b0b465094f8a5a05ae29602f5109a688b668a2a6f0b424d7af880a54a14c93140433a2de3150bf98a0217f0123e8bb465a4252b23f017a90109980bd49b9e2969454dcf13eb462af91ea3c484cdcab48e025149d48c80cdc80bc42c647190aec8d6222b377cbd5422069d206f15f84788f439373c4fa5d02ea3cf240c8f1f2f13ed34479034e88f55903789c5a31d))))
(br 95
(br 102
(k 7 12 0x869ea8122c102f59c9015491d3fc8150d04858957c87fa862a0814bc2c5093b137a8f53e51d4d4a3c4c9bbfd0b11d4d4cf1b86a6447513868992328d132957f91d4342363b012025552af98da9c54a1a1ea7894286ca50242c969424ebd4f11e24de52284f18ec353325)
(k 7 10 0x48d3507d508f72064b2924e4d63653837902a13c64af91f28e8f91029f0ca48d3728875509e31d92a744c47d949137c8852344b502789f5321ee990ab405332317640848ce4bb46ca42e956868a0c4d0b40502f90ab91c75423e43393f2f1a24c4d13c4a192c753af5))
(br 88
(k 6 9 0x45448daf0d1170d732c6de235c22a2abfe72a78c91d2c63fd163fe37152730d50b346b8d19192e424d1559e248c20612d726e13a8b13ad191c7542f5)
(k 7 10 0x25a8c9e3172527cc949b9e2990ab3c5324684cc2c4b52a4b51b2908d68c74495172365af950bd44b9ae464ab3c52a8e90b2122065a972acf192a948b9322964a23492a963245c86a4aa0a044de1a99508a093292825d2b394962f2d10b3d485c35320f94d52b398b881264a59299de2cd)))))
(br 76
(br 146
(br 90
(br 95
(k 6 10 0x23a46e02870814baec8e88dc048ec36464749d6988ec34f181a2c8aa12859314e881c75e226b0b113379311393c5272aa566af92468090378c761a83)
(k 7 11 0x1015852b23a50616f511d8489f42d1d86a0242cf10c238d2466a05ea830774190949878a1b1d81840a0dae23c3c6068b34cb0a129397a849786bcbd5646c33c353e2a648d3f0d3d464bc62e22a7acc49697b018590d106499a6584aaa13c501202f511b96837ac34754c9bcd54d868bb0e6935ecc5f295))
(br 94
(k 7 13 0xcd404404ca3eb5c809eed12560cb614192a19b0d19a9d27d2b22695b5d01538912ec2ec8586a12831525d99536fb23626e12c9212808f94052ad32029b9134550994848e627da6c4fb4e3620d3a13a8308541c061abf)
(k 7 11 0x8988b4abd4898f135c3586b40a854a19c789920a164c2cf996bd43c55619d430d4a894a84f511d50c34868d781bc59abb15645976247012ed52262a708598aac2168ea14ba2ac5526cdaa1142789f5ea11d81a0c40e62ab1234b5553c5070d4e91b2370b4a49493af50712863af1176788bb55491a8652246a18ec359abf)))
(br 141
(br 134
(k 6 9 0x530cd9aa6c35d37230254e69f0cd91b5df616214d9aa726de2bd09a87791a54e60736ba55560ef1d2029549ad47b9f2809358e91d8982f6033749e46bf)
(k 7 9 0x254bf93c0468a1234442da2f112a5a94b0196af498827d6a5fa55f2cd07fbe57a2fd6a09f69926b5508a5688979ee34d7ebd044aadae34d7eb580c7434c97a4c27e6280a556a40411b2f80a6c66849ad6029509f7db457a15713202530bd80b4d7f15))
(br 122
(k 7 10 0x50cb51d044cee85509b445e9a42d1744e5a9504ac0de244d0355ac49681dd571f26e69a3e722ae623c53711d78c8cd32028ea4d422ac85a12736bad45a9374064648caaca45563af18189b8990944da615c3f90a40c9f4e9dd56bf)
(k 7 10 0x1cc24d2a47d36f191c04216f16891f1e323808a11ae5dc248fa13015acb444c5aa55f2cd2061099b90378ad542688bd137958f15fad6031d05597f0b4a881926bb2fc24e6e5851e24de2b55084aad42ec935a82abc536bd246bf809a315))))
(br 141
(br 66
(br 94
(br 77
(k 7 11 0x1014348693d80892a827f9f30132bec689f6434808874fbee7a2470114f0d202fb66bc43ed0d9a8737f9553ecd109f98c343edee53c0646bf17e44cee21b1d27d0143b4c7f9f6495f28493d0d78e8d32bc9602c9)
(k 7 11 0x2a49d1f65f9921f648d6a64a547d9eed10711f59291afce6434f9404abafda69f0f14f8d311595a02fb1f68bbc57213eb53c48a9f28093efb68a4c334f9789f63e44c61a80c8c849238692380afc48e02fb2027c827e470d14f91c059af13987c90d12a66c0646b5091a3b0127b0d66bc4958ff334f980bed26a7))
(br 90
(k 7 10 0x27a64c04f911a344b113ebfa68d12c4296034113e6bcd67b151f2294c909353be602cd0d38ba4611a53b5c2067a5fa7c5397eb19a866a9d0112a3ba7df30d113226895587ca1a48e02cd44c84891ac61a24d233fde221ca580cf54e34d422469f9ee8b2849a9fe40646a711639a7d7f1d)
(k 6 8 0x26c89284b1202899019e835a84d158c5427429e471d5f855b5c9189529da69f2fd630d10d5087fa6a43562f15c853bfd0d23a64c057ecd)))
(br 90
(k 7 11 0x868b18a8b178886c74f966ccca9a76259f21a3353e4c91927cbed3e7322a21ab1a18c921b1d89aac4f89f5287fc550d21af14051a6490d40495a844265ed18e88ec4ccd10232662434c9788c94de029511525f399693986897cae9a5cc7bcde3aa125a979017bb45f293109435018e89ca3aa14bc4ad1d53c4c4f99280a55f2d3)
(k 6 10 0x5d1e4953dc4dcab34e5e89a7a8684d4ff78a028d66ae48a88b13578a761a46422dfe86bc47ca2a86bed9ab1)))
(br 90
(k 7 12 0x6bc250d334789ea27c2848129759505ead740616a51ea44c4b6029585b241a75925e899ee935088768884a849a953013c49b8d642c37c0d0943b454a4251364c74499a6126f526669d84d12e88128626204959452aa4c84a02d17b840469c7526a10d393a26a7438931a278cac509a2788a169a7c96aec85c0478a02c90fa2ed61868d12ca5a6a70196a052af9)
(k 5 9 0xbaa525a69916951421e21063d526a196be4c94a8a13259abb))))))))))
(br 104
(br 118
(br 140
(br 121
(k 7 11 0x4e853656837bbfc3fd0f4e84bbfc4bc3d2a12a7711a46d2aa75489b9213de9a1166b254f79cbfd1152b0c2b45087356c4e1e12a9b06750b2dfebb08fa5d2a49cf212ea50a7a59e433a6e2764e4ba55fe23e539ac4dd1f9a9e48fa6e95878b2abb2708d5392f0f89826c8f9b93a38a34295162826193f270d74fd2d3a8311332d2a2b4cb23cd752889d9d2b92a5deeb9)
(br 86
(k 7 10 0x434244f2245118992aab1268683aa5d3acb13fa691735e9624d17126d724699a5e5e22a46e6ad789ae4348f6468a59e91b13655847cdd07434a8255073f5d93f1768d1e4a10933f8874e8baa343da0cf20c6a122e8357d2c3494b2165bfc4f9061fc528d792a5c8312fa5a35260d24fc452f08d3b93e95c8d361174192e691272f13589943869fe7b26a8d0fe57946295354bd4d96f7)
(br 101
(k 7 10 0x5fa745f88ba545292b554e55e25e970959cc5d7227c8ba548ba8576fb13a4a9395289b4f49ca55720a5286971d083528834ace55e15320d5e9529aa15d89528449e568ea757eff1061dc839c89d2857e10620d4b39578434a0a5f5525f2b3aa6c468ea24c8d25e569d12e554fb41a9572f7)
(k 6 11 0x2a4539729d04ea5d727ba549ea5e5dc6f0ea9b7b9760f74ccea5493a266f74ac457e25efb12aff61a3c1114aafdeea3))))
(br 84
(k 7 12 0x7892f3ddf68f2264a9ee46ab4469130f7258790f78bcc8984a5e71335e1e4354244d5643cf30ab43d2b257893945423687212268b8af90cbc47957117daec3ce3e444a3092c0de22542853b2587bcd4e10b117db0c11ebb8185dc0d0d5189f4744ec9c8ec3c2867b87bdc8787721c855d897bc4eb039290f10db4aaa216833f21e9d06ba14a21d4852567e5053afb07599a1a89891a7d0f10ad792bde22bf)
(br 77
(br 135
(br 121
(k 5 7 0x13529452c4cf52262764a78af489aec1e6227a8f71ee973c64ab9)
(k 7 12 0x3ed2b1734311b5e97685156458788f2a7428833c57a12378c9491cbc869e3435da6486891bdd2e2870d3fd763ed0d24af75cab44dcf215d7e494f5214ab10e7bdac3c97f531ee7da1a274ab7a8ab2fe4a63a187ddaca5a567b1f62161a0ee792fc4ea1cf77ad0d064352521a559723dc31afd3af59190d2944293a1e48d868857bcd4b3a8250c945089110255d047ba18b997bd626c1))
(br 134
(k 7 12 0x15ac10ea6091d10a8abe55a5da840f7257b89cb2c6087565946f7958a72e4a1a66cb8f8a31321d53acb0454e91ac19382a675235722eca98c67550b2c3d48541976c19bafc2ed216088e976bf485962ecaf274b914290b05eb230274973d90abd2e6222427bcdc8dc4c4adeeb95683d627472425151b89cdc7a8ad2850af760bec2149d5fa362f4bb5192313a2755e5cc7c5cc9d96f1)
(br 136
(k 6 10 0x6bbdd2d24eab15649d3a13e4cd236bc95137bafc274b997a364784e9565cd1c2ad2ad70732e57e2e506f7a192b46c27c274ea7b99a37472521cc9d23cb999a36f7079a192113a5cd9e6689cbedafb)
(k 7 11 0x27a90bc490bec242a12ad823057f1d142558bb2f5e21964c9471f5f8cb2b5fe2bc5c9e51b7dc549282e6ce97176bf658b9798bb2ac0c7274ea85821353d66eab24a4c9961772760afdf20bd2e5e723182a1256bf7b91b122102774bd76c102be833746e2a3dd1b90ab5f713))))
(br 70
(br 96
(k 7 11 0x9197eff1065fc0c7b8b95fc3c3ce1e2acbf7f8a50bf8e8bf94d56071f206284a32fdee51423ea35f957357cc4c0bb89a2f45176851eea59486959422f395588f2ac499a48b9cd5a5dd147ba9642fb09cc9d1f0ab569773717f230ab4193e10d5a1235fa26555dbee8a2265cc3c9b90e2f8bb4e4aa27572bf9a931142bb09cbee8a4dc6998ab50b0d)
(br 86
(k 6 9 0x4e53520687890bce2644d17081d150e34c85f64dcfb21e44d2121df64866f4386aec3fc216430d9191746c45ce68d9ff2105510e8a428732e4559ac35f6cb)
(k 7 10 0x22cbb103435135d91d2728ec7c3e5766bc4c2ac357ea308f29dfe869f61eefb435731b14e8184e9eaa78790344d0f5c81dd43135dbcc474f12960614723146f18687a9f7171e64bc4c7b8f14fc35722470d20689a1aa322686922a15d89d09c99e5224f2b2ee422842a9ea1d63e9d8ec0c9589d8e9771313a9aac2262a142891a3e93a7c2aaed3217c51954b99cc357ecb)))
(br 147
(br 95
(br 96
(k 6 8 0xa728c3f90ea1063a388328e568790d0c6a1a5ef515550607258ea74514ea428ab2e4852761e10631a161a9f)
(k 7 10 0x4ec344ec0c4a88327c8f4ec444453e27d76154889064453e9d226a19fd569905cc353e1ee852067f50861cac4ca4a88c7418e1a9f4eb2c1c486bd4fa215421ea7cc4d112ab033c52a3e4aac0cf113e41c357a0f15064b1d25e4ac7cb5e4b1313e102f192c344191f2ab0d283258e9254fc453aa3))
(br 120
(k 5 7 0x51c953aa724aa507c9c5463cd0628cf353af49784ec3de627d96b9)
(k 7 12 0x21ad72220ad5c98de71322a496262f4b988cb421d764f8609e6c3538f313aad4b860a9cc31ae9ba276b1325449d5693710b0d60d0c9b8a789bcd070f01e6878e9fe6e23d8612b3ce269327ca323c41a6e4359628e267f6088693ecb35c7998296889bce6e7f5da84898956b83d65a954791330d4623cd744cb95688f0e23ca9c28d1f1f2827cc4d82ab)))
(br 63
(br 154
(k 6 11 0x11302666f43418bb15a4cabe262b5af0f14323e6e13ac121e9bab626ab0ab1ee6ba8e2687afc4acd78791b86bc42264fae44e9154aabd962269bd0d2f1418aae41e6264de2a8db2d5afb)
(br 161
(k 7 12 0xd7176474c15793e8314a1730f4f89d222a56182ed9660abc4555e5dab4ca22a9f0c6bb22a45511a5abc1d4b23fd37a5ab4f2fb14a1f6cb578d751bc43ecf75786152c8560881226879f7471f62061e2648189cdcd75da84419211253ed41a3c4cee0c3505f7210a0a5a1de3af56095b139baac495113a860a755610f2512587a26c110343b2d4235c89bdd46bf)
(k 7 12 0xf13fc25f255fc0c27292a3ccb46e6e49451c6de30d256143253057e2b5af0f0c1242cb86861cbe1e25ead1eac18b8958dbec50a5a8d887a5a97146bf1725795a5dbee5e35c7ba842b4ca474a39ed2f50c3c6b90350d048ba5e7bcb64b130a18985dc4e1ef3)))
(br 154
(br 49
(k 7 10 0x89aac5fa144fae45f889afd460f148c6ca35587fb2d5e95078c3c3c50b0d4f946bd0ab3b9065f8fb2ac8ea1ebf398bf428f34b865bfc79c3c5fc35e29d15627c86a0cab25e1e2747ca444a91548aec4ea5c22a915d8cb2e53e4b9e5f6ad)
(k 6 9 0xf92a3231fe7cafc2b5f2fb23a13a46d5afb868bd15695156418e64ba7453976255564b892cdcfb1ee4f9f32b41ab61f5521e868ff1070f5f83ce1e955d89d5c91f03ba7e36fb4357af1))
(br 120
(k 5 7 0x2fc5f89d618f35ea9c4c9224e82ee0687c952aab17a8d85ec7e062f61aa3)
(k 7 11 0x4748ea64c327492aaaa727c21a875d9554554e3d442c353e79086a1d5a3dc516223d485868b98a9e53efb15a4e8992748ea52918994622aad3c9133ec88a261de1ed7222c34aaac51890a3af5207254e895304a725e94a2243d039290352e3a9d296a33290343d1d11f13efba2c44a6a93153c81f53eb92f451a6428c798a9292ae229524a296ff40e3a3dd0388a76aabf)))))))))
(br 122
(br 121
(br 90
(k 6 9 0x13f1d052c760232c8ea9e1e2a7292ba4ebe627270a3a0a3a4a44793b1d81a124b51d87896d052915f20e8af9476268d2524f93741927096c9d3f4acdd1e4a5af0b)
(k 7 10 0x1092ec89ac42957225b134256240d0944ca0a5284a06b112b47e061d490d9e261ac9bd3612b946c8c4de1642c7ca758223c8588d89cdd761af0b1064cc4c8489d89c8c26c4c9fe2611c35d1e5d85cdd62a109b5894e29cc12ec419366594eb19b840d1aa714ec1137419961ec714dac53a42c9eac5350a74292144c0ae854dcbc959aa35730f))
(br 101
(br 70
(br 139
(k 6 9 0x43c87a9443d4e51ac4478a0a6b0f4b8974fae4505231465921a8395a1e25d278ead496967436468790f1733f2c32d9a89f11d4356aa31f651ac6a2bb)
(br 135
(k 6 10 0x58c8458cc45067a4e65ab93c50d16210a7749c96a5d7286886a7a4eae5e33516a14eb186be45f9626185397eb509dabaeab1868b5175e31d)
(k 7 12 0x16af124e49e462fd2305d28d6af18ec0c7b9033dd6a1065d93f2740d7e51c588b15dcdc9cbddf67c94716a5fc9e3a146bf2e4b506742a06b127f3525a3c4bb9fd0cb38b13294f2791c341725ace4ce1f6b948849a6ea3d4576404bb26a868b996d9c5897c759192f2869d43425cbb1d6869ccde3a25e4766ebf21a8ead5f313)))
(br 77
(k 6 9 0xa517252c8c4764e4748e9f48ec36260c74340509132275623ac3646bf04cc8e1af115e58a1a2c49d2963a4351d21a992944eac6470f)
(br 147
(k 6 9 0x1070f11e20c8f58ad48684eafcbb4c8b55290d4b42830f4fa75632311343486a757e0b186a0cbb5aca458858a757e11ea52c56b1d)
(br 154
(k 6 9 0x45c4088bbed0f58cf45c84fbec5393e3fc3d630d0bf15e4e576fb898f126f2d87a54215f6a503aabcb93890d23b135f87ba470d28f1345df648de229c851cc2648138a5c20499579725fbc61e9d)
(k 7 10 0x434b105d8a8b58982746558bec58ad61b2908abed0f58be42c53a4b881a757e275e22c56b1d0bf4c93a51c5d9ee1ec6544d15a3bed6211358afc2264b62b4758bec1333758c3df22c45797e206bf58a763a7f)))))
(br 96
(br 124
(k 6 9 0x53a0429d0b0d274479132161a4ea8444d0d4dbec4c9025092521e1473785cb52a2267340c879ae9aa8f274eafc23b0349d7eab09389887a057e474aa0a39ba0c9ca028f24e9bafe16b5)
(k 7 11 0x10b44c84a1a4b49d85afc96a1a17eab4ec3c869353f86d1f50d4d89d0d7a9cb4435595f855a1a9b91d3496a1a0cabf4ecd616991ae9a8a3a0ca6a6b094045592f4ec3d3629a96c9c55cd62e29a35d3b251573510f35d3b4123e2ae2626aaca0e6e20daf2d85a945085187589aac42e061cc49d57033aafd3a50ca128610fa1a0ca72e946286831427f26e26ab5290d0a344aac0a39ba0c8f85a956b1d))
(br 81
(br 151
(k 7 12 0x1014751a2acf152a3c236464f93748e3a11a2366e23647096bac42028d7892b4051d8989f22f2b47425b375285d235f22363b01479272028d6bad425a952d5024b47d4c90b44d1a2169ca04275332322735489092470b4f847e5af92d496a6491a6e47d328d80915425ae264b52068d13b351034ec8e3abf)
(br 146
(k 6 9 0x8e91d52aac8bbc4a10f94aaec4d481a2685ca442e5af94a90b206d71331d4eafc89a3a13af94764e1372e93af91064dd1ea508f52c7616b5)
(k 7 11 0x509e20fe5d15491a167d96a6486a068991f44caccde1647d3744cd791a3447c29617374794ec312d4a8f925223f35859f32d2850210b2ecb44d61a8521642ed64b6467d4c92723f0344c4050d8fa26f947415e6e0ae40ca50d7bc2c4de1689a072346afc4693f12d29f5f4dd1b0d24f139488d8e850ed6afc7d130ab277c9572272712d4fd1e4fd0645cde16b5)))
(k 7 10 0x2ac3f93785a943e52abb12d2555678ae43e44fa5b0b4a885be51d50885c753abf23a05d9691d4ebe64e13e5d29a96a04a585ad478956508fea18a111eab8583e455c2e5a955d89b42c36aec7f246286168528691a2681a169d5f8ab1f6559fc8f90f7da3455833aad1f0b1164788f6193623c9b35d56b111a1fc469ae8b8589f35d362068f07145a75621af0b24e48e068d1e21de069d55afe5e99)))))
(br 134
(br 90
(br 136
(br 133
(k 5 8 0x8151843a0d6220dee8f12d51c4c3dd3ed70834e8999ec3dcf6834f8812f44fbdd46bf)
(br 84
(k 6 9 0xbf1ee5f9ec5f87b7ba7c8983d9968b5f9461ae8b0f651cfd0e2b4d71f69f7b9a44b90e23a710e2659f51e27c659d516b1)
(k 7 12 0xb1095a5eee21c8dbdd3e1ee9f25d62fb13e5882c6272d12e7c8f74f962fb31cd45193e40c41d0cc62c6461029f14620d7ef911eb196c9c5f9467b93e27c4fbdcea24c9727cbf26632d264fbdca33488f13e1d52e13a7b9d47d479468329c95a3a5194ecb0fa2ecd7a2879286ff8e9c56319)))
(br 101
(br 88
(k 6 10 0x13553494a3a9188f9384391f274e95f1768ecdd235198c40e3a5788b5388cc5c9bc742ee1323519c43fd1e0de918fb2b5190f3fc8753a3429d1622ebb0737fc751ea9)
(k 7 13 0x57bfc5392e4e9ec4b9261acf7232bf3d92b146bba9ca43de2e2b453a1c53afc54bddfe1769729c5da1c81c4ca39fe20d0f81afc41a8c87906f794a3438a2628445aa57e0faa3084c8c6f38a5c930bf45926a9348970d2a744c48c6f4d52e5694e29dfe870d23fcb22a67260afc565519188b9c66a27f0328e9bbc4dea346c7420546226a71eead06f95a5a47de220cad9ba8d1af9))
(br 96
(br 124
(k 6 9 0xf744c4eafc409ee24e26102a320d7f2711e4187ba0e6e20c9f5fc2c418839b841cddee1dca326e9389833895a4e611a506a306141a7d7e8d)
(k 7 11 0x1272265f9ee51893bdd3e35e164ad0f35c43dee7b1ee9f42e6a811563dd3e27c91b5c37a12835184e557130834fbdc20d3ebf1238087b98506a39a89344c24c419be6e109b3a6e83212d791a8c247014f9231bd46bf8ea344992744d4e247434d5273dd3e44c38a3aa711d939234dd1a85a0d46bd))
(br 86
(k 6 9 0x1467bc5c7bc2c439eeff28615293898425468725c89a4cd229c919ac7f9233fe868712691a8c8dc4d1b1d097898a33c9531074326ea33dc5590e49c4e4e147378589ba8cf726a49c4d1af9)
(br 81
(k 7 10 0xd70f16ba34b114e5faf41566a4693e4b53780be4939521a41654e8d069a8ab27178c749485fa272745d3785824c8fa6e6f46bc63a4dc5fa269b98c41a269bc2c969e2164839ba35f3390874dc852766a85844c74d242c50d3785be43d93e20241cddf285cd5021070b159919c57b25)
(k 6 9 0x1f33725242e3a42df2bf1431028324df2f708d2c489be54e18c5f9cc5897f234f9353e52617e7ba3449c732357f1d0735fbe49a90b474a6156d74dcc645d371379ab5ca739ac51f1b))))))
(br 94
(br 81
(k 6 9 0x29c831f288a6c4d84053610e6541b051b46c8c418f94748d53936f1093d15157c8998e84d4aa992043de16859c95510b32cd442e02858889f20c9d1369924685a064abf)
(br 96
(k 6 7 0x40426e854dc851313e26a551e54e214286ff42a35370f0854f842a7d1a2468d226bb0f746a1536fb)
(br 86
(k 7 10 0x1274d492be49ac449fa365d9430ea9b2352f2309aa86bb418834f8a72ed1a227354947b94e1feb14d507434b8f94d44bc8c3de86ff4dc3c4395e2153e24c42a7c979a848d2e28b235dd0d1a08da1aec48cf746d1a8524688a5d36fb)
(k 7 11 0x9317e91a6c879e22469a9c5f648d7e9f20226a8d8789b5f8bf78a9c9689f26c97041a749b29c92a029faaa157e1ee2168a9f0754b8b1236a2a7d0b3512e35d0a9b7dc4414e551fc42a6d7e177454d442a6df626b0f11a21536fb3c453afe362747f26c970854dafe4a99))))
(br 86
(br 88
(br 154
(k 7 12 0x870ea9b07bd0cfe13a651374d93a7b9d6328311e4d93a0ea3ca6c5ca3d76fb11e518fb25a8dcdd133f89923c9b3c9274eaac3c88a44c3188344d0f43329093dcfb2b27bcdd133aa5c46d5739a121437fc6523a2a5a8d21227c4189f659fcd7878418b9424c69727df685)
(br 138
(k 5 7 0xf912d41a6f0b1097cd1c4269b230659fca1a6ecaff)
(k 7 11 0x1233fcacbe491a36564ffa1c7449d564bc444663a11da1c65fe2868325c4ba36461564bc66234503c830d0d42ff4d9133ec7fcdd563fd2328a106abaa9113fe327340d3a26e91d0c7da47512224ddff190fb889197f8872326ba6e4755041bfe3221c9b91d157648c7b87120e86ff1f63de33114b9d4858837f846a9e1e1fe1944ad2e4f9c623437d92742c5c90ea1a3684a364685)))
(br 124
(k 6 10 0x24c18c7fa1b2c89aac4690b92a2a9acb408d9ab049a91acb08d196799ad0e7a20c4bb2dee22b4712e2655632cf2286bb0aacb46cd6270f143455359e898a151509765cd626fb)
(br 136
(k 6 10 0x4f49a84db2ceaf724a3a84cceaf78c9254d65a970ca929133aaac4d93232c1ee4391677453289b2e50a0f6f70993dc4e6a4844fe622a49ba2a6b131264d93e0ca932669765bdceafb)
(k 7 11 0x7fbed231f642cca286658f6fb42e263ec977b848e868712380a8c48e871314643dee48e26c10a37b842a1c5591879246873ddfecb1fe91923428fb2174346e26b946cd4194757f86555cff1fec155889946831e4a18752126565a5c32ceaa1044cab35609450a75497651955968d918ff4d491a6aa38c92540c65bfe1f1d))))
(br 146
(k 6 9 0x47451be451aac49c977ccb489947231ee3de6a8ec3c51bc442cf19a87f2070b14281949558884446faaa64509d46587f4d443e6a37cc532f18e8732572709f4acd793cb48d8a393bc5f2bf)
(br 136
(k 7 9 0x58a6a9714e65c8c5188f32c938659d60683588aaa0def1924e13f2713e95cd65a23a95cd43dd96758c841c0c428830fecb32ac42648f4184d9e48f5c8f740d9675aaafc58896ac458d5506098a0d2eb117e25d62b995846562549d44b87554cd454a153efb)
(br 101
(br 142
(k 6 8 0xaf30440e3246903508a1bfd0332ac42366a15550e0699328a6c8c4ca9aff3aafc9a851a655e4d4a387f9aa657ef1)
(k 7 11 0x1f68c851cea95d35552064288332d96462fd232ab0f119ba90b657fac4519ee5f91a5884c4b946c8c3383fd728d4193ebf1624fbec4c927589575d4552e51b0f42ca45782bd94c327d7e0af7bc3cf10aa98afd32304988aabf1fe4fa2627cff5fae51a0f74b9e2af2e47fafcea4644d88541c3c4ac657b9577fafc4250a54bed6335))
(k 7 10 0x42c3ee2e91ac42fde31d0bf939e21f6b142be43c54e44d7223d621e2a316285a14146d79ba2653a6429d464291d7f3506bc9df2234f932820cd751a34ab13e35d1a8e9f2bf1563e57f279a887a34f910f20c9f94afd0ac1)))))))
(br 94
(br 120
(br 121
(k 6 8 0x22c7953c745192753c0c26f0b5284dcde6a136539ac53a6ea38ec044a94a2961629c7916a52a8e3a14f21254ff1369089b5193725c4692f2f4ac044f9464dc2e6b1f)
(k 7 11 0x81c7cfb1238f90b2471f9a89b8a89b2fe3b010ff42e3e12a9f7d89f26ca714e4fafe2a1dc13e959abec4aa6c4d52aa70a761afd331b25a8f8939371f8aa0613e5da72950915fcd51d858a50e293c5409721d3638cbe3f351274a94a47e6b0b26e26cbf97c7602a3))
(br 125
(br 154
(k 7 11 0x9f26c4f53e718ac6c8d89b9732f848b93fe02ad09d2e65e6185ca544a9065ca5d6212a9d46d3e2743996a35d72970e62553a25d729f3d89327c97568730973aab46b91b4f91b12eb997a142a8ea2e50a4e8951d52e7b4d89d13e850734fa965d954979865b53f4525e4f8933289f3cae4e311)
(k 6 10 0x2553ec11f2ad052a36ad8091b7c84ba94185064b881186da9588a6c3da3609f45a364c8af3dc448884b52eb946e467fab4949f2568af15e991625fa6c35e36a29729f889c68715))
(br 95
(br 81
(k 6 10 0x10b27295a3a7bc445263e898919b92b889158d89192c2485a2219446ad45ac463a0718fa269bc6e2a27c8313685a649d2169192be41032f24a4950239c7e6e495152a28591d23a7393d563701)
(k 7 11 0x14e4f89f35d37091234dc042c52e50d0b21e95907354e8a1b0c61c9d4e07192a743dd099a9cd3e42c1d5ef412369f4d85a9133fa5ca7216a1a7c3dd2e424f742a6cf71120630d1d7f9112227fc75257c93525c9f808812031b2028dbfe2a99))
(br 90
(br 81
(k 6 9 0x4252946c3e64e7b92e4a44067279cdc9d2fc4c949274e9093e48bca49d899091f21c63b012127c91d808454af6792c2e6e8324e45606475f23ce1225a8123a7123602a7)
(k 7 11 0x6ba7c46a9c8fa266b8d709535d2f133d91b9384f92a7744c4fb5e1627c4f8f68ea9ce3110f749c8d89883254935781dce71f21280b5d3e1fe8e9c54ec1093c6d3e4ba263fd134dd064dd1142446e2280a7dae20c84a028d08b8e91d809c54ef3))
(br 135
(br 107
(k 5 9 0x9902e51b46cd6127cab44e91a46e024a49d7cb048d8a71433da5d7311)
(k 7 11 0x2bc5d92e304ad3cd1a15a3da5c56aee267703f8e3115c925949117f884c95433ce260f9a1ab4809f2c112ef39ba0c304f34189aa2a4764b431635523e8ea2a7938884bcd1aa71727f89d6092b888568f6b911398c264a2549a9f3137989d424f7256a19ec4290992bcc1a4f3445727fab52e11356983353e46088fab4c19ac051a9b))
(k 7 11 0x6095b45182568c12b4f3898853044be2641ab663350b94a8658e8428499cd5a1066521220d827351cdc14f4347d5aff15ab99ac042266bc244f90a5195b019a87991356cd4848ad8ec051a42511212a31fe7b88d84ab53605195b378abe489a4a4d55b0908ecdd4647cb3a868fae55b010f749e266b87bc4c898ad93b5cfe28c1b572ad4dc4425e898519963b3780935848939ae49e274588bce5a97))))))
(br 90
(br 142
(br 70
(br 128
(k 7 12 0x13732d1b15647878a8e3610ea71274bde28da8d963c48f13735e46733fde6711fe23cff7989ba3e5e10e2ea3cab3fe861cc79c9ca98dab41471f23e6b97ea1c9d1b15751cdce67f92f1e423e734fa1cbf23235e9654c634ae6ea34782fcbc52d0d56c1)
(k 7 10 0x25e26aa714f033fe7af30a740cd623f0343b2c29cd74591f4de16a31373fd7e6b93797854d6747cdc4d66ed77984dd1f2f13a25e6e7fbcd1b9588ca46712b45594639a06c18fc2447869538a32c5965b47d2e851a3d8246d373fd5a2ac78a8c6094656cdc28d5aa71e27fb2e3e27455ce44e956c109355ab626f9))
(br 84
(k 7 11 0x1e2870ff88a028f0a77999611e65a9603511463cca3438a7202789fecb498ff19651a9438ac51f3f14628d1349897946a52c51f1b05fb2cea3cc819fe80b2c25cd738a0265c44fa1033fd01659dc5fa1c809197f8f387a9c7f9e680cdc5193779b5cba8b)
(br 133
(k 6 11 0xa1304f315a35c7c7990e58b5d1309d27d82bf2261621f54b37419375fa8c3fc718c94b2974380a4a0d7304f3444f34b13abf3a88f9254066ea352888c651f4dd628f)
(br 56
(k 7 9 0xab23e9d1fe938ff8ca3c3fcfa3fd5a1aef34f8872fd1e23d13206232cb78afd3a75111518f1212445e69f1e22fdfe973e8872127fa5d5a691ae46d1e8c888d0c88c660612e5391947c444eb2dfe1fe9389d8cc45e6b1)
(br 140
(k 7 12 0x14b031824dde6658d723c9326e65c8e5e3049bbcc2c942cb0faa3529372acd229acb26e91bcd63092464b91e32d131824bc7947cdd2623c6115640d1ec152c0423ca7798c11374786d1846953bcc308d250b2d0e3057e58bfc818751f48994e7911eb111e53a26f34e91f44c29ece11e53d9e3ef3058a7458a3e7f03a28611a41d51e12647d2d4e7913abf08f658439b48b53ac5ff11)
(k 7 11 0x26e8f44c4789389ab4659094dd1eb110649946569e4558874dc4551a2423c9711f25848a323cad495f221f2578a74182837c88332e2228c9bbcc4451e40d0ecb8f91140c20c8f21c9da5a6ef992856cb4225471b15a7908f438bf28e6ec18091109bbe5114791141cac78a0626f597cc945385d5182e9468f52841a3c41911479e4516227d4fc04ab27))))))
(br 138
(br 86
(k 5 9 0x46cff0eb350954d4f62ae5e2369abed3e712a50b25a8d87912f9ba27099a93744e16f9)
(br 101
(k 6 9 0xa6bfc4a4ff528a30fb58a54a59a92d9398c0d297d0d278888f1b4939f562711118090117e589d516a9)
(k 7 10 0x55cbe16a510985be4538fb4bcbf1f73d4f87daa5264d4a53e47cafc18e5a27cd73eac48486b529633d47c6c5ca0225a8f938d78582ecf46b8fb2fcf635d1e7d0fb9ec6d522c450cfa8b2bc9584a9674f87d58d0df74d0ff0b127cfa34bee873d38c4435e064dc697c919848b129446d53119e88cc2484be49ba270b968a945c80cbc81ac5292270b0a949e031125a85be4faa3)))
(br 146
(br 124
(k 7 10 0xf39bc248da6ead14b899134ac4191f3784a749b91ba693746d5a21d37968bf226f34ad3a1562ea3ca3041a8e5679a744dd0e41ab4ab270ad3b89d898ab3dc1022ecb4aa43c7d1e08151a3c1a546839b84dcbaa32757f0b)
(br 136
(br 133
(k 5 8 0x7759c424ef1f1724eafc19eceaba4e296aea5a832fdee8f14a55a9a9689f2ad5ad7)
(br 147
(k 5 8 0xf71417bd3424d725598224c8f7bab45288f7b9e72d15a505064f90f818b295c53a7de69d)
(k 7 11 0x12b40d0f0ba8b0ae2acdb3f172f70ba5682e6067bd2d0f3d852cbaf74f84e9d4a5ad2ae9765e71089c2432d134ebdc8ba569f0f74ecbe963de8258c2e4f32e9c455ab44192e399e69d87cd44f47bd34ab274819337ba5e8f5281c67a568754ec0cf325e44cd620c8ba18976b92f1e73347bdd7215a4ec0cf313a56bde8b19)))
(k 6 10 0x10114e1ac474f94652cbb47879a7c11e96a36bc2432ca310b3992ed784a744660613ad71031b5ae40d3b0b84ca44bca38188ca86215ae79cf60220c7711c6b23c3ce9b19848770a39ba0c8f40616a5)))
(br 124
(k 6 10 0x8dcac8885d9e55afb47c88a368f8519f4519560327041ce4bb49e2e0e655ab4c18790f07d93c6e028d17e9b8c12b42ac93a7cad2ed2a80a8c49d3e26f5947bce3f0b)
(br 136
(k 7 12 0x21f4310f4be86fb2372b1aea1ace8b90197c4c8991b0bf1379847a944194b79a7c5298e03271028d86914b3491721e97409ec3da969f2372f2c5f627d0f35c4795a93d151b7b8d75146bc6de7192027b97e4c4a194b016b9271573f59e270b)
(k 7 10 0x3cc79c64449623cd02226c1226f346cd435d8244de70b0cb2b4a690258bce322b489bcd1a9711320d1a2e55a2c59679aec4de16659e60fa32d7339172ad10b47a8a306122b4c15ccd51a047a6f3985a8c49e5ecb0baf30a31ce4ea5b054b01))))))
(br 86
(br 138
(br 88
(k 7 10 0x85a8489aac8da169ac8c20c9791c6485a33030a111d96a12979b8d747d1155be44b95611ba1a6ccb0a165aec4d467a1a5e32ff04aa0c9b0cb7fa1c9ba2e8f5d94723646d619bcd46bc449bbfd173f834d0c88ae4445355ca6f2d4252efb)
(k 7 11 0x246498eb37101a1aacff15691a0645df63edfe9911e22efb7f84ac7c90becd755c4454df60f31115389cd5560959abedfef91117d852cd49abec1d45da1849bee6af99b8fb8d8992428ca0c133354388357846e6a6549bec296828e9f2a17fb2c8789523e79559217d84f936790f2ab14f0f2d790becea1177d90a832ac8c8fb9692f4453584a5d4ab9))
(br 142
(br 85
(k 6 9 0xa780d0c26c9123e03370f251c7c47e027cc4c80847c266e1de3e4d4234ef432851f89892c25aebb1113feaa40cffa283fd378fa26f94266ab1)
(br 80
(k 5 7 0x7fb2c95a6e528bb46d6446e463cccb7f919a283fd369752ac4195259b865cddfef9)
(k 7 12 0xa70ea9b2ec1d488a6ab10b18184994b0193a2f450a52c51e14a7d1e68f80cdc23cea21d9623c9d58bfe32831358091923e5292701a2828d1e23d760d79abcce70926a2455723d83019ba3617626d830143c32d822ecf21e647cdccb9e963197fa345292d40c23d1f96c0447e3309a289acb447c0479a463cc7348d6265c266e4244d511478736b9114dac53a47c275098cac5fe97)))
(k 7 11 0x26aab0b991a160f75cc8d2e23c85c7d5625e7b9e7190b94b9573514255c2e12a51961acf7a190b1eca5127658f7a1a7d721a49f274528d28f22626c9323c9f7bae6324b48f2324ca749689f7b9194b54ab94b88f1831f26a85c2429e86506270355c44a1a4e46d3750841a8c42e2696aed56f9)))
(br 82
(br 138
(k 7 12 0x5cc3c2c572fb1e250c6c968979e8ab25285c95114a8f13ec3c4ab1e3379797480a5a8c9f6956191922e1169520e22fb58a3c2ad5e3c4fb286424ad1f97a642124055678a3d86a313615eff8c848d1696ae5034252e232ff508c32c422caf7fc644793e45877578af4baa5f6cb)
(br 96
(k 6 10 0x13a9b881a7537439372454689c648f89b20c8f9b8ff19689a3e26c3ea0e6e7308728a3e028d137465fe25f1921d1ea108d91f3709b2794f43909012028f5184d91f50cee53c0626ab)
(k 7 13 0x14241c6501021e971941bfc80a3e1e29ba0ca7799010611cd2780cdc0ff3784a031909bcbe02f108d8c9e26b478a12345092f2f4859626e928789572724e8fa5ca691692cde028f12ecb51b0c51823c5d8ccdde61429b10719658a28cb23dff1911e7fa5e22b1)))
(k 0 0 0x0))))))))
(br 107
(br 94
(br 86
(br 134
(k 6 9 0x126426468d1f276892c2c89c465a5451312585c464697151918ed23692c8c4bc453611b1b445522144c4b1429531b12e4f963119abec1539295f88a5e261359293388a5c9391a54a7ce6bf)
(br 92
(k 6 10 0x48d1a48d2e5fc0c2874191bec4950f4b52e5f84bcd44f926a97dc4410f889414b4c69713ebf9a8bf24a9a92d3da5e16163154d51b0911143c9ac252e12f095f849aa515445f6ed)
(br 141
(k 6 9 0x539370f092c253e0851ce6e21d2192c2536c9212bf2864566a152a71255484291aa99aa7ce645432c449088532bb536fb)
(k 7 12 0x10b3c9117b92511aa9c4e124d49288d47d2f89c265a972224460623612bf1da8490313685c264a1ee84a4c819e67b88d84a5e26c924a8a91545dda27ca926c97a273588bec8792f50cf39090b1e692a4df20634b818e8a9ac8d362633549cbc4992ef31263ec9ac8cc94dc96120797d9eeed22e8e88ba555596a4a0fa9729d2d8abe464831a5c46a4c9b978630634b9935392897136c979c24e737))))
(br 121
(br 92
(k 6 10 0xed20284cd4a920284a344252e1272f0f7355794e27caf2168b29e020e2ed29c37abc46a5c939095051a930e246a2e561069f12aaf14e5793e7115e13b614bc2e4b05)
(br 128
(k 6 9 0x1354944db244593653c1421245a04848a9459952e2953606527a0c5a9cc828e75322d4f370af27c4d91aa78288b0cd5495e9b6489ea7d6b1b)
(k 7 14 0x1828d5ac25111024ea6e538af29e270522a1ec9b46c5794f138291507696a53ce45794e76d850229cb55891360c15119ea5425a951099b9948492a9d4b9933115240a6e222a95a909445921fc5793f0b2369b82885a232d222b509d4b936c916a4f95e27caf3fa1621537054a866a6c24e26af2d44f9375391b4d841c85514ec14e325)))
(br 96
(br 134
(k 7 10 0x101227091622ed5e49d4e20c9312a58c8d370f091aed5e4f96b3e499c4458c8d36fb13a0bb33a369557917234fb20d3e12341c9442976fb4d8791948312641a6a710399bea649d1d91a6d4f050959c91b1ecab8ee834f9132c50513d224e641c9d4eb5)
(br 128
(k 6 9 0x29c4188b20d5e08322d4b051099aa4b234d891aa7051434dbe54e6527248c5256a734f927538fb12392b2448e7e0de41a9c15371b)
(k 7 10 0x3244d4b58489f29c9b94e29d377da6e0a22ef914e5aa2e8993725e88a369b7dc152b3d1f621e5acd613311f60657da6c4dc2e52849430954f93ac97c837a6c5d936570ca40abc318658592743d2342c7b4da0c2555e13a834f841c9c4ad6a41d0d4e0de950d281236852469d4d9c60b25)))
(br 76
(br 134
(k 7 11 0x123859529719a5484a9bc94a46654dbec8e99a939520ef2385ad43f9520caa94dafc8590b9690b13e58a17235a85a8f640d3345c2c7f2a491a6d7e334b12664f962a92469b7dc4429c9b8789f5a845aa488858aa4cd91a6df60a991a6d7f1b)
(k 7 11 0x242fb3e484a223b49ac26363e47d89abed0b94839a6d0b8dc452b31222324bf3f8649cd52544f94246497f114d86497e7f2427c839becc988a6d2a0b57ba17232170f16a398bf0e69b978734fbec2fcc9195f6ed0ca2757ef938c9412e5fc2e4a1534d916498e73524685a9e246fb246c94d885a0d7f259b8b52fc4d8b55fc9c4fe472503992591a6d925a9135fc763701))
(br 136
(br 61
(k 7 12 0x12507126cfa4489294e5ad0c5ac4c38936fb4a9cc13fa1a6c4f95e5a9c64a1fc7da6c4f8fe38a164dc940b558c3e064d49b7dcc52b2914e44d2a50e031b12742d6a0b54bc4d7e2244092a4489f19aa738cd42254e4fc9c8da6e0a25c9f206669c49b7dc348990985838a9c97878a3c4c89a0c4be269714e20d3e4bc9c538a74192f438292b27c5793e717d8414fba1a7d7eb9)
(k 6 12 0x26c829f6950286fb459ef25388a7448673dd2a731315389f1f69b4a8476469b80c6c27e0626ca72c439a7c5ac2e4624e91a369f8288da7c236734faa44fa6df70d1524990b212b14b8a92c54eb9))
(k 7 10 0x21654a2c3185a9f69510538afce69f20291901878ed1daa90e7357d8898f293a6a50d16712360aa71da5060a48e021c429e4701468999030b0fb80849e02734fc8d7e07348d2192c150910ba18bf4151da9892aa4494711f4e69f91c05929b))))))
(br 84
(br 118
(br 121
(k 5 7 0x929418cae426aad90a32c9232b51e223245cad6b11)
(br 81
(k 6 9 0x254b522c476764766a9ec6c7899224a4a9258ac7c8fc3424a7f9fc4d7ef923223688ad44fe4abf89a1af7)
(br 86
(k 6 11 0x45ca2c8446511484aa8f2828c92590a74a0a2a2fd2f8c89345d3f88ae4908b515e9f88c344bd214f838cd5214dc6c2264e9cd7e23c44e4a9d64be413ebf242c939889b2526f7)
(k 7 12 0x8992aab17ef11563c57f251f63c57e22d6b0d14215d2a254a144478c356b1b17e324bf7c889cbc4f8bf8694189cfc19a89c657264c5df644d0d028cce1a89afdee0f15ac3443497c656a1ccab5cbee360fa4abec4aaac558f7334957d9e2b91f627cf78ca1ab513f7d9ee12a4586310e7efb232f7998f71573f89afe228f02555678aecc91e21e271a1a4648e1e2ae26bf928ab3c48d12ab509588afe1a99))))
(br 134
(br 101
(k 7 11 0x23a888937cab4256224f9130de32a55f213d32a5562fb12358826cdeb113d34963111338fbe52af10899467bcc55a12b47df2f14a9628d0f7408f74c83dd2e519332912f113484a9467bcd44aa26519ef294691312e4c91aa3146f78e84a91aa711d7893f45c9fc45f626e637ba3d62b5)
(br 136
(k 7 10 0xab03891e6558bec5891b4c8fb4789951afc2fd320de8f2fcd223ca37c82ad0b1b23d62f12327d8a312a995fb344cd2513efb0fe995fab42ac9f8d9ee42d1b458872369f568858eeab2b445afd3223a85a643ee2646ce6b14792b0894392338c743e8f153ac546b5)
(k 7 11 0x13517e5ac74f911d3e57e4756aa317e25c98a1d6a2fdf21032a323ab8ab334ad29afc5d95645ad53223ab51018e9f2264f9aaafc948bf7cbec7cbc51e1f2474f9aa95191afc94a464dd238ead44756af151c949196a051266628d16a4c91af19a8479cc51bc45f96b0b06539878a55362acbf29d0a51c8d621479b91392a02bf17ef1131459375188d17e998088711eb12fc2c51ea378ad63b1b)))
(br 102
(k 7 14 0x8bc0ca32b51b192f30c9928c91255f91b4956b1d5188ead492b25e701080afd46798fb13a24e6ec956be43ed9251899216b5039cbd0b4c9463e51ec9988479462652a2ace2b51322652a3ece2bf92893a3c45cfc44d0347afc1568f23aa39fad6022070124a3489f2956a1a4a1a270126af7649033dd628f8c85f8fb3dd928f1925f89b7dc6d5a1f6933cc0aa5aa06820de698ca3d7311)
(br 138
(k 7 11 0x23c81b2c819f6789f44794611efb65a545d95f011560fa8b478fb23596b925e2e57e50d039e90345d0b27a3252a5fc451e404fb40d9640d465648ca572f798fb4ad178dad44788d5c9410937d91ab95788bbee36ad)
(br 142
(k 7 11 0x49519236658f1324ab92c041628f494e2464fa2ad314f5121164c88b4fd970f12547858a3d964653d17f2545c0de22348924e8f25e8b12f4dd1e55bdd0305fa2c5fa8e364f52f2fde22265b4dc88afd1e14646d1189a3d573f80ad43253f81a3624ac908bcc5924951750cddf2ad)
(k 7 11 0x9ea94c94d48b89ecd60217e9932e1e4a54117f4d1469acf606f10b99f9ee28cf71eebf0d240cbf85a547bae69a0a532516479949511e3dc8b42ae67a23c9f13e818fb95ccc4f91e459ee5710e45946a0a5e40cf328d3ef13ec44818972fc8b89f9f9eefb4785fa7c0feaf7da4d723ec7ba6e4eafc9b889a4c734eb25f2ad))))))
(br 124
(br 86
(br 134
(k 6 10 0x85c94b121711085c465aab089aac8d38913588538974ccd446a4d9624d830f125399255191149626bf25645c49cad13446a219b1112a8999a710cb9986389ac66afb)
(br 85
(k 7 10 0x4951549c28ce24887d9c4915d889a9d0922a18c7389bed633522e255f6929174bd2589a4c9aa5a8e91d4563e89838cd42568699c55f61c5414b49912a4c922bf92c441213cd0e1e45df68988991f44d0fa19c48fa268d0e651a27275fbb47a915858714dd138484453644424ce3139ab341e66f157d88922a7122a274850ee319ce27437693525b272129727449e261c52a13b2751a164ac9)
(br 155
(k 7 10 0x1e69b10e42c9aa4b534b97e23d927312e49d4249c544e27dcd592931365188aa2ec9498ed1f676c3d0b25b1511b1739a544251510e854d87f4990922f2522e4d613155192d163094b8bf0f5a883fc5e5a25c8584b2442a72c147865bb48b865c4d1776d442c5f72d22e7db0426df63051a4552e5f8f54552564c24e663)
(k 7 11 0x97076a4b134bb244d64a3b493c962649616bf2124bd25898ed3d62efb1177a94b25e4a45476c4c2664e2971385c957e1da4fe6a8ac4c9ac95f7610a74d4ed1cc9b24e1e0ed87a274349484a1e89cd424e1e9b7d884bd484cd4938e32513eed28d7e0ed87a168ea27652547d85589cd4939361ec9f85c95929d))))
(br 96
(br 122
(k 7 11 0xfb4fac443d36a723e9aa4a4150f45e7a42c8ba174523e8b8738590b9c8a793cde5a950b14d94e518a728ce62fc57b25023251e7d1627d8a35f8b13ec49d4f0542853a2f0523e28e4ebf136fb4ac34136a707153a0e0a7d8a350851c9c939cc92a6a858a393c0d7e9d)
(k 7 10 0x106a326e4792721693c953aa11f701097bec93c5e7a3eca78086d10b9bcb448a764a95024e72af28ce23ec5189b53c1439afd3a29c1be4a107458b94f051764692b4dbec49d0642d271ce9e7d97647d271274c9032551afd2b0d))
(br 88
(k 7 11 0x3c68e5849f95f39215023cd3a29d1727afb14ef34ac14cd1174688bc14fa1d49a936fb0fe19536f12267d885a0d339693378a562245c0cafb3f91a4cd369565c34298953989bc249b88d64c5d4614e4dc3c43d0d2166a22b4d22b433fbec45d2a26cfac91f620457b262e4348187a35961030929a4c9090974fc2cbb2d10940c1484b25e6f5)
(br 93
(k 6 9 0x1173ec3ed1765a34085cb52a8f2ae4af511a4d91351889d0c96c9e4a44d96ed038beced4a8f50bf88a55322ac3c52aed086afcf14aa6546cd)
(br 95
(k 7 11 0x9392d8591376a849d076a559b1107192913434f56682ae26ed50a643d4c946881a0a86c952a23ef5226951258a88149626a176876c4c40e860f140a54a5a0a819e2719a8509e2751a48688389a043e8e29f93c953a2231f2223ed041eb6b86a229912a888aaa229589bb59aa3)
(k 6 8 0x25a44dda95038a168b26a4dbed2b1112a226ed334e210a66bd44ec94ed93a8c7683c596ed0f322ea37aa340fb2579a7592af))))))
(br 134
(br 136
(br 90
(br 133
(k 5 8 0x89a6489cb52318217e8f25c418f69f2328ba7c0c96a4e1ee2655d1920c42a2e66f7)
(k 7 11 0x3dd1328a5cc1429df625eeecd4747ba0a9f12b668cd7dac45dcea51438b34b940851a263a1d53e25671262955898c4b9020892fcaa4526a379c52a8e89709748d027112338a556210ac11ecad09551cac20d322e5028f9548da46519621472b829ee714fc9c23ca332c519ecea1969728cd2097819467b4083e8e281588a31eca715a2051e40cf6b91ee518a7589c53f19))
(br 86
(k 6 8 0x10b22699cb429e067bc64265197baac9992e4c893a17254f8993b44cc2d2abf1353d96226d1919644ccd3dcd4ee2369b0cd25cf658cd52a1e453a4a9b0cb3ac641ce6681cd53efb)
(br 102
(k 6 9 0x2ac42d561a546bf12a0a34d92d85a557e9910a12b133da16539190fa8ba16b18f1819ed3eb907da5ca320a7da6d024b43ac641e4faf10fa53c153eb1)
(k 7 12 0x1e222d27829ec559d45fa0a24f052fcea9f0f620d3e13e3da6df609b4ca8d7e24e49cf6ab0fe3ee6a9f1565fc2d720fe07338d5c819ee9e4107b4bcac919562bca7829e22627f7d994788857d92d556161e2990f6fb3fafc8d9053ed823d891a66f165a6d6295))))
(br 96
(br 130
(br 70
(k 6 8 0x9f28c5193e27d73191124a8cb51095ce6be514b98c8498bb91abea2fb12a1dc954788357935083abc8d3e089a8a0546b51464e55e3484d9c4938e89327281cd5728b)
(k 7 12 0x272a706f5387da0d3e8589f24aa31f637a16af06f938a348d36a7408bf1f6831517a9bd629522e379034589b465f613e40a0c8e873a99190f727819bd4e9d13a48d354f891a7cd213548d064d52338a7c1b471a8a556225454e069ca8a712e421e7b112732c54e11c570e2b151838a8c7320d3f2701cea245d4d4e08a712c54654d234fc644a95e254834fc2d02b5))
(br 142
(k 6 9 0x13b0f13a4955abf13e22e26f5784ab66a212ad42a342368e27ca3224ad264b19a8af29ca323651a7e46b5)
(br 148
(k 7 10 0x1dc8b10f464bf81cd45fc941e4992c48d8784c51aa3065186623eac4b95f8812c48d2569b7da544e83dc4d4e1c519519191c53e8590b4c84a98c424f75191e4a9194f9c5621dcaf1727ba7c3de32a312a2ae9f5cafd1ab5)
(k 7 11 0x7a85fc9c27cf29b4a96a035a6e629546c8c2fc2fd06b591c2c7d8818c8954645fa32b58588524e8cbd4939364c51a9511a2b4857a84ace2a329c20ce29f5a84f94e85ad48d4ad3646b112a2549d5f884a8c7b2469f17f0b5a828d2a4eafc4f8b58f645afe16b54c89515a26d3a4cd2abf0919c487a46959884f9c612b558889cb51945c5ca0246c80a075784c8d1b35))))
(br 101
(br 88
(k 7 13 0x16a3d4af468f10a8bd62e8d10938a328b89ba56718287123646b551819caf5a9c47d4e83c5eb234153681135465f63ec2164717828939f43ea75e29f0653d56a43c46bee2e16a63107271f67f0871fd7657a344684fec29978a6e4615e7d96b350de329c47a9fc24e8bd45ea8d26e0a95)
(br 90
(br 70
(k 7 11 0x51d3538c147ba0a378414a3958f741632719a88c905b09c482946f176a2ca8a6a22691c14f7264de20a7b9c443bc5da7709aab49195137bd4e2247053b5e2950f235843d23b0bd52a58494a2e91bd44d53b2cc64319232bcad4681)
(k 7 10 0x3b5052264c87112a7ba26819492b12b2782838c4dda7b07b829da3b5291615191e4bc150207145bb47b8a37686f272595860a818c87109538bb425c8b389d40e67722c1ccae9538a645195e18d2a1544a94671228f70e6953da066b53026a754e9dc28e6a8b3883dcee459c5331d))
(k 7 10 0x12108d918999aa0a7111a8c853cd49b82a048291f768990f28125416e7e9f91bc446878a352a3c43ed1746c144d49ea55e249c93bc60aed4f84ade2ed13549de3054eae413693a42790f28d91815efb0e6899471738a366a48d1921e91a628d8e89f2344b8974fc6424c97236a21ee719a9352352a1e5214fbeddaad)))
(br 141
(br 88
(k 6 10 0xa710566885a2eab5aa3c4dde229e462d4a70715a91a7d82a8c3ecb5318f13ecbf216b5414e61c5462d499214455f6ad91a7c39863788b5859131cc42ce631a160a16aa71f6ab0f14ca6e4695)
(br 90
(k 7 11 0x48d0b095309133dc91a8ce228de21c45f99af142d3228c4693e0c6f151c8d0b40cd428c4cb36622349980887334bf11a31a8de31d10b4a88b2354e18d3e27c4f9448d08289a051e27d2308d27ce3350cd38a4e24e718c93e3c478a2d1a8151c1451a1228e3241451c66c24666244ca320a51ce4255564f94727a8847c14564e24688f31a5427ce218c8d4aa8de2ed)
(k 6 9 0xf11e31d24278c149908b4960aa34e90b13284c755abf0f14689d3c44d50b1e28d5594e85828ab3c455ab5dab9)))
(br 146
(k 7 10 0x2fc09abc502a35fa74336522fc5fbc5da13a7b27c4093f272024ec2e0ab909f2a6818288e8bf4f84f9c546751235188328d3e18c669c45fa8cf6819a83ba030513782a0616b50f15d8ed1fc9b42d7e28c8499a7b12b7d8a391a7d1d23b27066c8e9e4c491a6e8ec057f0b5aa642d64607b5ad443b93f319a9238590342c91d463a0bba8bec9a89f93afddaad)
(k 7 12 0x992fc0e2990e28d9a8b9cd5291514d51919a2bf61156a327a9c150212b5cce2f10e31947ca8c9ddab520a1c44662e1f4669c60a815aac442c38a366a5648ca5b3545d62464ab132bf17e58a34a8ad63a2d438a341f671a888bccc38d4e32770718c9177da7ddaad))))))
(br 129
(br 86
(k 7 12 0x3244aa427910b45d92232cd1332588d4442d32499254fc2414a58c64fb8b8a5858fb2fe6a16c972d492afe3a2d489a4a4aafc668b517e9f45e4afb88a3c2d5450b1abcd63242d351425fc745f9214fb264a27c5fcd47d92ab11425a8a35fc75ea9d12307942d4a46d0425d6219d0946cd62a2d4bf2429abec27d7e2329f5ab3427d6a4252e5fc9622b9)
(br 102
(br 121
(k 6 9 0x82a844fbd48290550888bc449e4b054fae49291180892bc5014467a2e65608d41a0a8124f237a894949a29292ac9d3522d46b5)
(k 7 11 0x21678a64648f14c81c686938719ac1502a312a20542246a1a6af14c883284f152aec1c44094a9aa3c47902a39f838cd428d4b1942d16b50690552ea7c8182ae40f14a81c5e3254ca8d7e0a34091f0110111f194f9467d17e4791653946710f69a83dcfe4e4c616955a847c6562116a720a7897e8c882a32b523216e56f13da7d7311))
(br 122
(br 96
(k 7 10 0x13514f194f4539b442e4a28ca6a9e327d23211945d27a99b60a26b051f6161bcbf8ea3c5f84a9be0a414a12fe421575fc7448525a18a72c66b053885fc741d4a52068208151dbe7f0517e4fac63220a4792ab508f45afe169d)
(br 101
(k 7 10 0x23428c9d8e93f20a9d9388109d40a8c1b449d41b7a7503058c82760a519648089cc15e26d09722e0a48d468126278a551ab522e4a43ec8c9aa320fb51b0c5d4621f274648d538b51f4829e25a8ff3d01fe47295da349d4a8850fa79102c90faf1071829e27da753eb1)
(br 121
(k 7 10 0x3e9cc8f27420e1209dc6506a33e88d07b20d1b1953a0464a0a951164a8469c43eac4a11629594885c95194fd2747882c9c1b44f93b589769b190bb0b1094669a28e8294897116a70839391fafa8ec28d40838a4e52e172910b1468d40d04414e25892940c653ab5)
(k 7 11 0x19247532bf25241529409294751945ad48591d478814748eb244a9321a4994f9354152940a754611e7510b36a64518a378a95764750514a27f054088e974c929427f4d2e93a8151c645191d2c305479054ec9c2057e4e8a52830547c2d6b25))))
(br 130
(br 92
(br 78
(k 7 9 0x9acad430ea499574f93545c648c87f4a91945884cac45c653ecb109469214d4e20b593a7c8b8cbcc25cf65293f505354988312e7b24e934a88b87b9fc6443cf652d0c3d94b0b4582fe7e7150c91a2e584c19fc648baaf0b0ba52c9d3f25)
(k 6 8 0x22c25e224f84b9ec60a7cbab50b622d25b186360a9493a1649d1913e718887149d9649d0b09f2056b19799f452822e6b194f895d8c3c67a7913ec12328b659234244f8a14091693c65e68d))
(br 146
(k 7 12 0x1ed0b14251afcc11960da65216a106d8ca172960a9428ca5286328593527c8108141a8ce227e4a8714f87d13e7140a8d7e9d10244447946810a547902a18c83dbc48f3049d93822d092751ea112ac18593f304a301e69fb6a067f29093975294f9091f6a685a3a8f0d23ea3af11279f959a19099aa74e2b5)
(br 140
(k 7 10 0x205e665ac42054650b045199632d760de8f4a582a50f332ca3304e60e28d127659e76d1433d1e622d467d408f308d409424251d38b2c4094a9ab0429c7b2c438a7cfb1147ad43e8715a8a11c44fac59627b232df2b27b1713595d5c3796a27c8153c9c8988494cb522d061165d2948153cfd829d)
(k 7 11 0x898b195b2cf30cb94a4e7d8588f66d196799f43da751d13b2712960a3656a10b516a252959ec8f58a56221027893a5092ab57988116346a842350218c8d44942b509d939234ac93d449d4aac596274a11292764e952c21469d4489513a6d50a35833d))))
(br 90
(br 142
(k 6 9 0x8ca6b0927a5fa2d2926292849e4a88afe022949ac46328f09fb06324d64a9d11e5f89ac94f34f865c64b14f4bf368cb0d25f947254e85197f4311228cbf38cd44453551c6516f1)
(k 7 13 0x4a4a6c4427ca55c8814a9091024c9b428de29d38cd42fc9d788c188c9c27c6d8899213ea0a3ca31468b252c152825cf71311ebf0f38885ccd54d21cda444bb3d13f424baa34085f87151a053b1912a2044ac44a693a995fc2c8ca163cd1a4f51907d1b4f64f9c44457f0b13d79a35161e71924b0b23280a361315))
(k 5 10 0x3c49e8a332e3211965ca57607f7dc4422e32f323222e6725c851e48b46b2d7315))))))
(br 139
(br 133
(k 6 10 0x27d82b515639ab41225d87d4b49d5c8772a7195aa3e4a13e1952b251164fc6583050a0a5a8caae662d4ad16a569cc82a0e4a2668b2ec731628288f4aa0d82f5)
(br 140
(br 79
(k 7 10 0x14a64d4d21196b17a85aa3ca5a42ad1065694b5cb2ddafb0ab568c90e6b5106f5608ed3d59709055d4d1e14b4b08347dcd2312529cb94988f39d4d82296a9a9460a345291ab929a9288393a759629f2328a13a711627db0d2c182cb448fa324ed38d4d4705)
(br 64
(br 122
(k 6 9 0x1099b84eac4b52ace22d64aa313a4692f13b05106a2a12a35a85195e8d1069d58b2c29447ac4a3a6841a8d3ac1)
(k 7 12 0x2ec89ad51e14abb14e9cad44191aaf14b4bd6b0965897ad546ed041ad45aaed1e08b3886d17693bb542b511e5d95e54d16a50a15d9165353957a345895e9d65845906a514a24d5e8d275821f425f373ead4508bb2ad4a284b0939a99c56aed29a389519b8589964541831cdc7157a343892541883938713052539a754705))
(k 6 9 0x14a5a99b1114a5c93d5a82949d5cd4e0acb16a295ea0de4999252d4e0ac10528c130a7266cdcab828c930612a3)))
(br 147
(k 7 12 0x4943c5262344ea562628c13a816589560c4e7a08350aec39906a70714793aa9aac5c9824ea4c294b527506a3083608a35a8ab20d729f09d5c9822ac329cc5c8a15d98293a986f13a830caab89841995469592c1497982658c1408ab16a2d44a902ab51c9420562041a8ea2815a8812c2b14eb2c41a4220d3e1b4276c28340b060af5)
(br 154
(br 122
(k 6 9 0x325050856492d414c9588812c51a484b12470f2e691c16c2cb20a649e2504789eca327ec6304813c54127e47250b14689328d92788848e2a34cd572f)
(br 130
(k 7 9 0x11b0bb40b2c5ac4446b0415713978b52c6361c43693ab165891162cb46cc14467a950c9102b5304c62bcc119ab538c948897348d9627c46a4e563349d1da6693a1da4ea0d3f6348e4a23455b346588d6092d88a5626b9)
(k 6 12 0x2e44acc44bc7b4ac944959a25b134f40f6ab2d52a5cb36222c4cd27a8d996958a88925e8d8b565a549789f65ae5da13ec9484b09968dc54335262e498d16271156bec4f56a25e89ad5724c55b09)))
(k 7 11 0x5d9115c8329929556bb4888bb28ccd92bc50927212b1112ac19e8a308f50aec4a93ac192c143980f6529b49d82b04ad14241a8e4af512a3ede2848a3142cb081449374ab060a0e2812544aab4519022c4e65db2dea8d)))))
(br 79
(br 154
(br 86
(k 7 13 0x13a1844ea36717692346e2afb01cd925f956997ac2c2ae4a0cd39972b57991b12f559733324c8d9cdf71124a7d8abc652585925444f3958398c10e671a5ad4a5b241c53a2d572972fc8ca4aab3ee5e524539963264a9d2ac0e72f46962b9918c948c39aac518e6bf3ee3709)
(br 92
(k 7 10 0xcb21611b016082ea54bf4f622254176233d79ad4445e6cd1968a92f8d84be325abce12ed05d5a99a42d270e71b4784aad40eb2539a741cd6a45a35820f14abb41c52e41a7478a32459157da35963349d1da66893c953a8319a4ea5c9e87b1c65620632b5084a4c8b9590922c8a8e74f8ca35e705)
(br 122
(k 6 9 0x28ccd2169508120a9d3c596af0a0a5f0b42532234496470512591c2546bf05552d55c2d321e2fb65ac44e9238286d648952757ec1)
(k 7 12 0x11b162cb29e0a9d0ed84a3a4154e07382b0482a8c7ba0af3b6ad44e82a93b052323b97e17e8325c51a0a5f9cd3b090f15fc756b251da46d113045293a66c660a890fb8a80c639a36fb98ad45f8815ab36222d45abb4888631ce36fb02abb49d64982274c15f8411556b2582a5412742e0ac152849ce69285fc765f5311e8f88f256174317e60c8c8c9274797e3252a17f1d38a8c9e88f0e2818cbcd6b01))))
(br 144
(br 118
(k 5 7 0x82c94658fb8d93611b52b2e32af22a8293288882c9d1951afc4661209d978cb91c65f6ad)
(k 7 13 0x25465abc65ae62aa501ce86fb9289b1922670b88c9612246fb8aab424ac980b3445509588b179a521e3018ebd42e52a52840ae59a1ea1e6a9cbd1b48c4bcae329d8491926c609725fcac5597f1b0f3978a5a1c2d160e28cc8c669254e8851066d24a9d60c9d4e0e62e4fe305369519608f46cda9b60a94658e21cd238ca75f705))
(br 130
(br 140
(k 7 10 0x17e8f19a529dab90cb648cb76d4c20476ae49d65c8c444cb5c85ca349d60a4c13abf3051213abf2d4b13e8b110247ad476a74e2a313a275622049d608524f24bbb49d15d498911ee3c93a71769028d5c9230fb110e225c8b50bb48a92e1c546292ed3da056af3)
(k 7 10 0x1230ed5cb2ca30f55a982789155cbcc305261e2cb91850ac4c179a6c608970e276a227b1829b79876a247d0c13fa54769ea929c54616a7110a589831b17e8f1da88911a688a2d445bb4e2b931d0ca98a707988ae5262d4ed1e2f517f25518a5444c11ea4448192ad4446be13aed2d4b64bae5e727))
(k 7 10 0x1622b65ef51ee5f8b946d5aed237150b95685c98d6a0c649ae5da0cd5cbc492972388b18cad5e7111da7a8569237a9732f46c768b991bcd1a2c4ed0c947ab53613a8aa4b231254ec7446d5a102f346d6a4bc979eef35cbb63309))))
(br 74
(br 149
(br 130
(br 70
(k 6 9 0x46c2bd9679a37611c41eaaf409722ec51abd423cd63391f6116af5cb0416a6324d961eab5518b126eb50af22a8bb088b9cae5e6f1)
(br 77
(k 4 6 0x2fc65aec4bc7b7d840cbc7b92b04609e6b1)
(k 7 11 0xa9a8cb10f15f9f617ea3769ec182a725cf6247251e2ed12397857a9a045a9da7b519c46097e5c90f25c3d946bf9285191e7d5a85a972972ec4792eb17d8bf2ec5fa8dda632361c487a06c243c87c6de2608af2d42fd167d9da3b56a63978c12eca72e4609025c8e2b53d86358cd4519262ec92a8c32d7260a4ea62e45f9762757325172ed29c4094260a224fc9d78ad4f611eb50973da9d6327)))
(k 6 8 0xf346c1ed7f251299282c596f17a85da643299232642ad76c3c7a82c5722e51b76ab5f679c5449c715a8b112e47ad59226ab53b431c6c3fae5f62e49ead49a92597b345cbb5e311))
(br 118
(k 6 8 0x24f250fb3dc6c9b136af09b196f5829111372f32df6bb15382a2644d328890551afc5fa1e46d114bdf61eb2343c1ee864dbecf20fe4dbed92ad)
(br 130
(k 7 11 0x46d0b0ab85d74f502c646cb24ef37aa9c3893625f630a531d0d53878af2ac1ec6951afc3c53a9b8d8609b45f97253a764e0ab2e57f4317273060a2e8683172f385c945c9621b450dea9d38817743609962be37531ec5f9eab13f8649627b1623da362c4a597b0536fb)
(k 6 10 0x2fcc915696831cd49b32992fb0c980843e4af11765f88f1567b9e8ab1942cb255a5cbee22cd0a73c4c979a1621f117dc542c5298a8b12661ef5))))
(k 7 10 0x1e71d10553b0450bb428643e5ebf7a91910b428f151afc42b047890b4b8de3a926b982a7450885a6482a02a311b1023da8e0a26616a15f829cab8d9e7050717da1653c4572cd12528e324950185841a0292bcca30a1bb418e0b533ce32cb5784de0b5d20220a9b7aa1582232f319632cc1a190b4ec1572a5)))))))))
(br 101
(br 84
(br 134
(br 86
(br 70
(k 6 10 0x2fcf7428fb0a78d96c154ee39cde6a3551d30cc47d8af8ba847ca6a7d94d0be2a95f3591c046a839a65fe13f91a163b21)
(k 7 13 0x1132267522626c9724deea10fa53afc4b8f71a526b509313f4a92651d174b9ec9f7d89712a7b27d7e25c935ac440fe49cdd425f80eb319ba4d6a2549727c4d4e25466e937dbe454511498f75a87ba4d420eaf74bb5444d210d2a2a4caf3b8888655566a91c4d2e26e4a9ee7725d6a1119991d446267b1fd7e99))
(br 90
(br 123
(k 6 10 0x4b9dc45afc829519b94d4d6332b27a116b1285115f8752c45fcc66e1c449d35118cc744a531255196187ca3b132528cb0d2e0d550cdd270f1024792e26a8ea648117905474e301)
(br 69
(k 6 8 0x2fd1a6a8a3a1ef14060a26e5723a1f6464ad1d7fa9d6259080ad677829623c491c05111024064688a5d7e75)
(br 141
(k 6 8 0x809012da3441511808bf2c63a8f1378992a0ef1323e0a9320a15cea0de9bcad3d27ebf8e8f94450548e02a3)
(br 159
(k 6 9 0x2323e66e6f13d44e6e931132d91d5f8ff3e4789631d9b8fb4649ea331d8ba3c2b29ac4c951f2bf2189bc4c7c97695499dc0865192d62468952342ca4cd224c8135480a34aaa7)
(k 7 10 0x12647cdc81a565fa9c1033747878cdd0f4992a770594689ba354612a5f9cc7c91a8ec4c4dd1aa3478879dc4162e93a464149587d344ad1737905254ef374987720257d2395a9c1dcb1355763e657371264663a9589bc4d235dc5c8751)))))
(br 106
(k 7 12 0x5dc845ca264a9ee0eeff90c3c518ff90c6457832b0dee971fe8b8ff43dee43cff21ef75790311657a4222caf4ac3c4767a95cdd1923a25c9387bdd86a124226d2e23c889625909b99a725c9d4959622549b9c6a30f28e9ba2ebb3793345c8b13e4cceaaf13e4687b964f624c973a89f29d0ac350c143dd264b846d2a25deec32c61e2c53e45c24c8d2a9dd76fb)
(br 78
(br 79
(k 5 6 0xf12c45391a30c771f52f0511e538ee222f110288c14fabf)
(k 7 12 0xb1105789dc2c60a9b07d22e0a116b188afc12e25d270561935243054688f1fc8b588f71e2b11e288c144c91661afceb2b08d3c66a284bf0657b97e991422ca36520cac31ec8b26d6229c7d11abf04d5473dc95e290ae4b126e536562567b22c63a1b0e0b0f08d285ee26e0a1118cbdc24cb229d0b056184d91ef1588484b250a3445ac423c789dc8b32a64618f1444ca3c4fa49497509d57f1d))
(br 74
(br 93
(k 5 6 0x162fb2843a9624cafc5c8f13e8fb1f67e15c772a95e8d)
(k 7 12 0xf11864948b34c143c5218289ba852194a3491a0a22d7e445e2b112e46911829e21e2af32837c14f14d9118c92306f58c14579f2a11115c92357bc461a5e56162ff16278c147894298be5115f9d40f14857e7b242789a60a2fd325344cafc298c6af4685fa641ef4d4851b2927294837cdc71a886f2fe43056184cafc9886f25ce22627550b0df22bca70c322d5e4d8af539bc8d14e0e6a745afd630f))
(k 7 11 0x2ec591354f87d2a2552bd76484b25d13755d164a501485ee3c501257218da14809620552bd76530df191862aa6ebf50837cdd01485721261bd472b0d3192c4a38ff9bafcb3391865793345caa3c4b1404fa48495bc461c057223691c04f10a730e027893390cad191234ae02bf2c4b34d))))))
(br 130
(br 128
(k 7 10 0x11e712e4bb3d08f9788b3fd1b1928f95c74978971928f1928b959f4479722248f11e6d9e82dd04a0d144b8b664cf44b9ef4d3e8225fe328fa47cad258ea944aca2a36bf2e50a5147d2e6724d48da147ca57392d93550c7d94e850d22bd7339909431723e85ccd5872f0af22d732329e539f31b14e78a364794230d7246cf73ecae9a8d)
(br 140
(br 78
(k 6 9 0x9f29c7b986538a738d5422477528712c63a5919253a3c64bec45cc33a84b22e24d86758e825cf63aae5e61ed92a1)
(k 7 11 0xa127c5288b5a8a8ad51e50bcc4794a5352ac9162272ff46c8f34847bdd1b5a8971bdaa15e58a548f529b4448c92c51e3fd420f7a0a254a2a289117a89c48b9174595ea16ac74354890b69bae682194b9408a294b4d588f727c4dd16f32ee4230c95cdc4f91b6195ea7256f705dbfe3a27c6f57c5d428d))
(br 146
(br 78
(k 6 12 0x7d22229512444fac33244a911204fabf10f49d2e5f90f4cd278881dc7b49cd20ef0f3cc799eca1cacba972fe420473ad548f0bf3a8f7430f64993f2778ae464926206f3324f626caf1fc3ea5ceaa1)
(k 7 10 0xf10aa52864bc52a3dcaf12af112f215c86193e8506f9e95490ae4545ab1d509746a8f123d1b509110bf3488f52c8434bc52a6d0b5529275b4a1a4e79ad481d45021d481325420af8ba56b9888f340c23e361d5172b12ec916d64a55e27d))
(k 7 11 0xaf46cfa4eac41551b2bd1a6a93a2366ac749da4a842d51729d628885ac3c8baed121624b27240a22bb2a2c93e89ba2ebb325433d0af43e7a4453ab90a511746eda7d0a164a76922428d2828893e9d5c94745c26f17a891757aec45d6245e2250b267afb))))
(br 106
(br 120
(k 6 10 0x26a9516a3fd0f53cf42ed2a1870f0953baee7afb11d2765e5185d2430f40d424ac9490a9a1264fd216188b81c3c3fe6ebb9e8c3254b14e8aba969fc3c53986ff14658c0e3b19)
(k 7 10 0x162af11a458ad4951957c845a94248632ff117031622867a29d1b56bec8c8c350dee24af71773d0e240cf744c744b926ad5a892bdc359ee4a89f1773338cf49d126254f74bab5f71115e5689e92b4f55ea111f4c91353ab61e0939291747c53c4e62ad5a85092a8d089255773d09307753a467e2a85566a938dab5f6f9))
(br 138
(k 7 12 0x7fa071911657c0422290ae51981846a7a90ae6024055e9708cbfd2a80b2440519468fa23c479947d16290a22959ebec2567d588f146a3a44525464b93a8b925f25163197988ca7a46a559223abf4f4474f13b87d474f14bcbe0208f64bec50be4475f3018dad424df25c8a73edfe5047d91ab91921dc7f2551aff578466465fbfc44e6e11aa75fbe44693e17e772a649a9df28bbee36ad)
(br 142
(br 90
(k 7 11 0x13f2330346c24c9fa868b23e32ff1423fc44e7337284649f429e367fab6624dc5f95b314464af9081afe6240e7a1d429e7f0f0a79f84b974c945c0e4a3fc81a1e8b11e24cee2c54f3f8cbc49f92f2fe4e25e8b12e8f8a79f93f93a3e8a47c47c9c97a4f2b117030919de5e5fcfde229c9fc9c93afdfe1dc47c9c44d1aa78d88ca82a532495bfc5192b2fd1e45c6def01)
(k 6 9 0x12e7b9ff1905d6192e49593012068d8992fdfe494ff2262354e99a2e92cddf23245f9931b0c92fd3253bfe02ad))
(k 7 13 0x1930326a1f65225c9564c3c4f66a1f5930122e958f11b67e325160db3f7b85392f81a5629452d0f25cbab99ad8c4a8fac99e869206731e664a3c7b9e27d1e60db3f7bae69b1111122ea1a687bbcc3c5167513f97a264bb24faf910320645d197b89540d921dca707b398d2972541ed2e49bddf62657e9d07d9743dabcf74b97e5aae6221925f8a727c937dc6df2ad))))))
(br 134
(br 70
(br 86
(br 79
(k 6 9 0xa721e455f6f91272bc974c88ad1df616d4f231233c8c14a92351c5c60a3251d177d853c9d1915781d449fc8646ed)
(br 74
(k 7 11 0x1ab2313b8c9f691bb426c33a1d762beed4dc4dc8d463e5351f64ee329abb5234b8f90638bcd451bfc0a6979a9ab23579c415dfe918575177f8aec8646af6a8acc845795fb09234dcc5da6122e7cb044d87fa2e7319d760ff43becfeb1)
(k 7 11 0x40449b042fe6eed10e49bed170fb175f217eb53edfe3edda3547dc850128a90bb64651c7ba4d1d45c51d177dbb426d2e3560723a891d0ff909eeed8c8792645790e3d47a96b5116b313c8b512f317b9c4539235a9237dc04399da5ab066a77)))
(br 88
(br 74
(br 93
(k 6 10 0xf917eff095cdcaf2326e7c82390e33d1e0a15c6791ccc0cebf3d50eb503f95ef59b93f2bd0efb0ce1f6734795f17)
(k 7 11 0xff48cae8b0fe14c6330cde454f191abc3fd7e7888b919725788b95f7fc647b9f251e0a22c81a1dfebf9c99c6188aafc7f8b93791791cac3fc6f4d9050ce43bfd7f3945931454f10f13791791cac8c9367fce55e7508b539151ea6357831abc732468b4dc3c3987d19c8b9cd8230cfe3dc5c99c3fd239b95d1611d5d0c68bc547d8fb55d6191bc47d9ee30dfe8bce55e83))
(br 69
(k 7 9 0x26b2323a415425cc64474429479cc1542bf0e25194ef506f19cf5464e24546f2869cbfd234d9d47a9193d62a29a9ccdc91a9c29e567ad1de228e8726a95a9e06590ff48d362fcf555cce4ac17d0a8abd5198b89da9a3d519a19cc2fa14958c37fce5ee83)
(k 6 10 0xf58b9bc1c4a116a57a9c9b8e9726d0c37a96a30caf1f4b92325fce4ce0fa2bc6199deaa726e1e0fa5cc14b527e818b530e568bbd5060fa46573172d57681)))
(br 92
(br 79
(k 6 9 0xc3242d50bf9998651df7291517ac5c4d5e2272f14a939116a13057eed246878ed939198b8909e293ccc4d64ec33b4183359cc5e5705)
(k 7 12 0x3dc7bcc43dea2811354a895a2e0af14044597635442917050ce9510a45bde561da7f22cbb8c9053b47f08533a2d7ea10c10f19aad4609e2ed3b8789dc42bdc4288360afd169d1161358993591a5cee1fe78cac78cd47ba423c50f2ec839bc644187fb04f1bb85db04f19a9dc409e2f54aabc256f794877829051153c507231fe43c406af233fe0b5d458d50e2789d483182bb0c18285da04c15fce5da9b))
(br 90
(br 74
(k 7 13 0x631bc575195e4ba04414fa349133dd35579c4829f29abc44088ac8ce249d823d482923769c5e23fc7fc1495bc4fb0e27705190e697686982c64bf3d6726714e4b863578af2269186f61a5cb214e579c4f533c3c58539769f22a34d27657ce42188e2b83ba2f3957d850226a76d849ace499789352067bca42ac14f960a0c3fec21f4873882b954a89f5023b43bc8de2bb)
(k 7 12 0x80a2c26a99809dc3c501305163c4c13b8a8c14f91065dd8501409f429cd6439ea1ac8c869959eaa34086a9578ecd4828a719d467bcac4c4ce418f7206a38ec64f5458a70c34bbdc7921cee711033b6567a85395e793b83e8ee35a5c1a4a61a481273013c4eea78284ae9a977b93f14eff51d2711625a94a9a7d1a5032b1e24ec6940c6491902f55190114e1a47d518694ba057e59))
(br 96
(k 7 11 0x8523b034599c2053519505254ce20a8122e9541a8c2849b8287ca0a834a828ce250c14948fb7c947829179a8677fa5672af08b9f6f94a94749d1728e9393526b198bcae0a9f2462857e195f63fc2bc8d3345c94bed2a11751994106af8b9f69522e4d81968efb233172aa860abb)
(br 80
(br 95
(k 6 10 0x3fc0ce5d9f52b291f6f910345c7487a0691903274a30da4593e85538f7247477d88b1164fa158613e85139a3a2c33aee67051762153e22b6113e859889f2ecfa2163aed)
(k 7 14 0x8127c9d06740a8c9489f90a3220c9fa281066f9ba86a6ac305356ba4a4f9232ff1f28b9177fb544ad193790245dff059c89521e3b66f0578876d0c76c662aaf13e0deb0c14ce0ce49e0b3320afb2325460b172a89ba2f0506745d069557876c1536bb))
(k 6 7 0x2561e48d3eaf12a3ec485ea4dc8d3ebb13e1947696453cc43d4b2815f88126a2663a768879867182bc55e9d)))))))
(br 77
(br 86
(k 6 8 0xff48c48d628e8997c91142493a6e7bbb6328312d7c83a9273dcb62276a46970d5919da43c4990910aed31cddf2a1)
(br 78
(k 6 9 0x17e810a35f9a43da0c2fd4e928a79a8a714e6914e7b82c3c889da414ed788f11e311127888ed22de3055c878c1445c4451ea6ed5f9d4578755fc74788f145a12b1)
(br 74
(k 7 13 0x29cbb27d7e29e1e13ebf4c887a9c53a7e0a29c4190f37c145dafdf2c1111354788789d4c21e27537c166625b1124ef11ee9391115327cc2811a57e1847b4b93751cdf0592888afc7bc6488c149bbc5dab90ea878bb0a795a1e6f788731fc99aec1bcea8b5f878c8c82a227f88b91d741b48b91ccd06b1)
(k 7 11 0x9aa3a7c84fa9e0a85040a2e0ab90a3c3df21c60a50d2791ac44289f82826e6327ceaaf0ea183274fafc9ba4ebb508508f3052fcf75cbb425c3c90b055c9090f23791653c156222c459dab91027b8754babd42d5))))
(br 140
(br 74
(br 88
(k 7 11 0xbb23c579166f091abe62a108b23e564d61e5dad420ce60e6fb30d3a21c8327287cd44ed07115a8871ee9ba0d5e4dc39c5d7647256938c39b887b0cfb17687dae5243cfb30e6a49cf78882ed0eb522e4654c57917238b98c7b8ff48e6e7d8bf26f2b1399b9ee8343d867f)
(br 106
(k 5 7 0x262af0d2ad24222eaf418de0c29f1bc814b87f0ba37a5d42b9)
(br 118
(k 7 14 0x1e2692e4349421ec22eba446aaa8951a69a56a2d49394e4ba8586067a6a84975ccac418931e23893f409ec458692a29da04cf53106c35ace4579272857e2fd1f2731717f275ca7c17281a98f645d274faec24c9f308e20f6f78888b9ef110757ba426116a4b9c4d2ad)
(k 7 11 0x2d4c30a730dfebf4f45abdc938bf266f7958b53ed763dd030b9a6b0e1f2922e15a4fa9c9dbfc5392f1f2b7179e8204aa40cf134a9c53c7c4ad4eff07b27d4e5a987275f939038ccceaad7bc441735315122d6a691d67214281172751175c9ec5c88b5a9a49b9423ab0e56182c3142a713957983174f9274dc13e5540c5d7705))))
(br 86
(k 6 10 0x162872229701a67ebf3de221c4754b89b9ab210b5a993388a3af7499dc4d40d317418fb29d0f23588849f653c8c4bc5daa3ee22242610a34192e71285da9f)
(br 78
(k 7 12 0x3b9ecc32c42d4d23dc4bc14f62230522276afcea1ee51ad4af0d2bf408971465fa05860a1518c341a048b58cac5fa521fe8b58c3c2d4af3dca33882ea2d4212659608bf3de22222819e28b58c7420d460a740cd493bb5115f95749d17588619da53c9e0a9f)
(k 7 12 0x939065fa7c4153ea11054f845a8c8b848c838bae4f29f588b90ff45e0aaf116b150b5449829ce28b5881ec9bb0e568e93d2069cc15aa2467f9c5628b508ed2226a88b9c5daa30a376afc1fe7151942b10b90f65547851c9d3731c14355424b8af29d6229aa15f8932a6977b9352c48bb0c84b54349aa61bb5472b1aa24c979a8f72c428497a6b0e530f02aa8ea60832aa8daa10ea358aed02b5))))
(br 147
(br 79
(br 95
(k 6 8 0x12a4ec444ec144153ac31725098255495c1457e56a9bc53aed1354c8ad24278a763a2b478a76221829518653a760a1e460d54444814e89ca1583050b94ebc5da55)
(k 7 12 0x3b57258bc45c917272889f4a758810c61cd622b92c53a2848360c144e8f1588589831730ca70fa6194e9d8283e97253986a16a878ae44a9aa42a85db3d24229d05609173b5721e499907053c562f50a191890a071d02f9e53253c8e1ead))
(br 74
(br 95
(k 7 9 0x732224c9da7b2c45c887a570558b0c4c88f20c4455a87348836184f1da8890560a9c76ab4f6550d23c6a63c622204829539a8879192b88ac56a4a450c151120ab1618789035305dd0d53509ec4ad3a50b0dda63)
(k 7 13 0x87a8443d4e41542c10c34192e354619aa76cad42b9099c14829ed42bb0c34188f29c9d1fc3faed42b10f1445264a5114149a869828f176cf4879942666a88a0a2a2f176cac94a0a76bd4f63d412e7b142609e293828349035f0f64e5265976cac48d3276a0abba987ba0b614f44bc3c1a60b2b6189ca568f21ea725abb58ad41fd324994e4b84450e990d23dbb56aad))
(k 7 11 0x15a9720a1edda2d562a11625689723d6a1fd7e99222829da2d4ea21d86588ad10ea72c6ca24258bc458c14f69d1725885d986a1768b116225d72a16a861ac461a1e28cc39586314f0f1423ecaecabf4e88f0f6bf274619aaa10f24397ea70ae4e52b24701618596aa8c186834e85f9dac310eb12564990ed55093748cbf5198c1cd4e274f74b94740482cad4628c9720d231630f8b88f29c973d9c56a81)))
(br 63
(br 154
(br 86
(k 6 9 0x4fc247b8bb3ca643e612769133dd3297212305da2026d4cafc4b97e2743da5ca3a7cf225c418951dcca930f29f388f7226972fc4062a819e532254a39eebf27d62fb)
(k 7 10 0x4dc8361c14bf4ab0428e4ba553eb913e13efb6a84188acdcf75fb0c418ca4fc78cb5ea51cf75fbed2ab1095a057e2573723b3f1870f578879ec3ca0a7897e7512e3b5e251e0a9f5c8fb43c41586849f68528f0314743d867dbc5629d))
(br 168
(br 86
(k 7 9 0x21e5f9431d17f110f75fa6e4761e40e4699049c3d377c84967f1d2c4d591c2451d37589aa4952327ef713e6a963478891b0b1a3a6f2d7cbec51e564849d8eef723692d1df612a4fd1e4648c953e66eed)
(k 7 11 0x27d7213e5f9d542ed172508a11474fbed62d505fca5111f6f915e4fc1582414ed3554230d1113eed142d55c8329ea2567d5fd744de0a273373dd7ec30bf3d68e2ec51ccaf59b8f57bbed629509fc45053b55e44428495bc52aed5c8879a4878f195b0c50c757e1053ee064b5234ade3471fe78cdd629d))
(br 88
(k 6 9 0x1237aa0c48d2a40d3abf1e250841a557e990f74a887a75e210f78a74879ee955fb0c4e52d0c71ba3848d7648d294e99491a0cad9b856c45eefb)
(k 7 10 0x2bc1e44ca0cbf4ab0425d3eb907b27e0a2ec25902bf7c95d2e5aa2bc4aae4871f6f74dc1f315a3a6e7bafddaa10fb30ced57878c443d93e61c148192b78bb572103052ef112643de56ed21e95b0d1d5fa74508a16a8f72fe22285f225c44486bf4c8b293f11222d50bf27e8e4ba6ef97d84a9424fbec256951de8e7b8f99bafddaad))))
(br 154
(br 56
(br 90
(k 7 10 0x14e4b9ec1edda6a92b3a8a33dd324f46195f2b58a2c589175184394655106c212f0f404bb9e95344c4bbdcb115e5893761a8e56810f12053a1d47ba052e15f133dd32772622b4bb2a85517628caf95a0426e575da66a643d8643cbb4ad6295)
(k 7 12 0x57a744c90ead1aab91ee275621ee9d206ad2552e0772549f56a6456932d51093d5034f916b13cc3c5d830e1e4fabd3a5c84acf46513a2549f42bd5621b47715e9f0875d95e650734a9ee22e7b89a5c45d2e4396221c9515e774c91540d3e7956bec2bc1be5687a9c9f4a84f986af4e83d9864fa75724cd170e681a7437a55630515e20a1ed2b76a7572f1))
(k 7 11 0x2fc2be0a5fa54788793c4bf4fae40ca81519113c4c10f64adf261a052ab517e42882ae443ad6062d49e92b5f83da4b478292b26e8fa56bf76ae5e29d0955a97e2d476afd821113aa544ea1c769f69f3cab426e655a8b92153e1f69f568247095fa0a7da147da0a87c0c11d41c3d867dbc53a4147a93720e0a43cf75fb0c2748b1e2857a822e7e873dd7efb05f9666211f5fce50f1172b20ad52ab1))
(br 90
(k 7 12 0x1234a447c4a9a6ee61c441164bcacf643c61cacd23ac144c853a8c871ff05458873fcef1d13d4ad16132ff3bb54438993b8f721c439ef311ed161ecc34abb425c834ac1064bcae0a7bbb92b14631c8d29a9851bb49c9ef296193d4adaa810bb7da4629e1e44529474ca2735f20d0f48e564dc9ba0495c151d10e45c8deab1)
(k 7 12 0x1ee564b946a112a82a7430d5d5089f20ac31424bb552a23a82bc53aaf0ed50aec1f6957c8a1768a730c9f274a2a3a34a160ac11421ecc34e8fb097a3c153eb9050b0c6aa9e1e43d2314f2b1e43de6661a0c539960a35429e1e4187321cd55d9944dcf71ef479488b27e46f57dac43fc4752ea78789729ced91898be4484795393eed2aa6ac444f9aa58c8df6ad))))))))
(br 124
(br 77
(k 7 11 0x10ea11830127a3e836b064a9502368eb1829920fab108e9f562bf133468af3eb26260fab187bd41ef1b47d1350976d50c1226bb1133eabd9215e5fc7c1d57e5dc4d42ed1aa22b3726eff22a89b554246cff8788e8851cddb1313542a4a44d2539c2476a131524a2be854568e1da9298e6f1b0a376bfd92ad)
(br 70
(br 122
(k 7 10 0x43caf22628d761471744d5ec92a2968968a790c3daaad11e45e6243c5192e47d0cc204bcbe268f8092943c25cb31740ad44566e8b87daec63328bb22e6322ce644c5dc5c7d8c98b98d1e0a32be6e3394f1314f0f0e681c5d02b1)
(br 128
(k 5 7 0xfb1ddff1511e8d88dbed83050fa87897a1e364bd0f46e0a2b47d8a85fa3d1b236a1bfe3ab5)
(k 7 11 0x13723c5fbfcd510e5391e1825d995da6ac4c2ecc1117339767dac52a0bf8fc0d17206429771322705355433d11338976578bf50939474a193931a243088dbc5da955a829a5450c4c45d2abb11344ad5ab3122e48439cd439c76261dc499465798e2a474899f6ed0c64de267dc563640c17ea32bdda5a98c46dda50e2afb7f8578b54dd466321e9f16a24c48a9e1f130e25089a9dd2246d171771398bedaaad)))
(br 63
(k 7 11 0x58d253d978b19bbec2a976608bf50c94579822ec10e6520626bf50bb44495ed5146324d5578879377d90f96a5464a8e7d58bd43d61e3d424ccaed898b0bec4c9da7dd0e2a13792b24bf09fa386549bee3626424d438abedfe084a5c797ac3c92a8449888cbd0e264932069fa39139b915445094bbedaaad)
(br 154
(k 7 10 0x57bd4c11da3b54657a547d843df6957aac42fd462fd373b51230460cb478bb5251db314aad4324bf0bf51927378489bb25da2ec58a7c1450a9308fb550e11346d0e6549a45f63041378f9e50ea31f6898953b8fb439313066e935aab43048eac489a1e957a890bd5aa09551b25da1aa970f24ba643ca9c3fd3210f37539dabf11b76b2425e265862a7f9158d87729c4450ebb22a4be22976abed5a71)
(k 6 9 0x14d2273d1464f464c745fa1e649f562f535412aa3648bb23a5162622e2abf50bb4264a7aa8c94dcfb7687923e7dbfc5f9f71b8a9157a84f6228abedaaad)))))
(br 129
(br 140
(br 86
(k 6 10 0x2546485914e8789f8bbee2210e6d14e9f8ea748b8b12968212e4fc5e6a25c7da7e22b92122354e42446a9e2aff0ee438874a9463ec20d47174f9211357d9e47d89588a7490c252ed5)
(br 78
(k 7 11 0x12b2230f3ccc907128449512509464457f555ac741e650a1ca35a89528562d50ee4394e938a749e462c5e628cb129658c3e2e44ca32fc478bf4fac63af512b53858cd49abec6096250c74c98b8a712a4194f431865389729e86590c1538955aa3c3268a175728ea864f05)
(br 70
(k 7 11 0x1821c516b51729194b948c322cb50b579a1ea77fc545caa248c81295822ec5da842eed61566a3054a8f272b98b860a8c45861d451ea5116a717629d173398223b1745a85ff050b5938588bb3257e53ca4479e31d9f84c56a20a9f5c8a758bec5da3e2ef51762052110238a429f2857228d6ad5)
(br 106
(k 5 7 0x2c45096a528b92c52a08b5abcc58861a5d729f2ecf458821d6a58a2d431d)
(br 90
(k 7 10 0x3d438a2c5cb044585392ef5409052054221f3f1e664a2d2a28450bfcf1127798ea4094a8f36d344452a5888b5290109729d16f32e8789a481142b11fe5c91ea536cf44a4ff23d4a2849714a8f368b120260962a50ff2e85d52a85171d)
(k 6 10 0x3244088b9491eb10bb30d425c836a2d621425d1b583050b14aa52142c37f8b147923142ff04fc5d16205823ccbb059e8a123c2ee0aff1eab93692908b44942ff050a2d620daa160a3e3aa5))))))
(br 70
(br 122
(br 154
(k 6 9 0xb3615fa748788b828c33b57eb90ed93a3a14f0589a2e8f17e87887ae48eafd162fddb430e6479e221ebf4ecc49084ea5ca789a1e14abb2e4ad14e47ac62efb)
(k 7 11 0x2830520b1327280c8c51e27290db1d16727461c3d2e25d55a3c8407b4bd1e524be2a5042d4b32916af18e8bf15a4e9169716278d1e424151d081a0bce1f43262414ed15a79d064245d1d9f8bf2426d286814ec9c162c914efb948bb82893c161e2c529162878b164cc62e3b46d8e92f287051865c8c36ac3c5c96256bee4351))
(k 7 14 0xd504c56a95182a10cab91314a88b5c8b91f542bf8f89112a50aecc9899311833d045a1d42bf2b436c4e3a23a52a844e982508c34acc47f9aaad90bb43ed5a09f25ec31f0adb0bed722e47f972ad988bf43c3555a25d731f3ee87150ce304955d89d3045390ebf11ebb50893a2e8f25d7224627c832ee2f3d097a3a2eb97dc146485295ab99a83b97eb515a5ad144bd3f45bc63b01))
(br 147
(br 122
(k 7 11 0x4c521132952426d202988b12b6425511e649e24757f3f1465297220a2fcc93c69a6a9f562354bf3255b5116a648c91db395f9051dabf4788f20a9f5cb041325ca5ca7878c12c60a264b978853c14409323ec8c4ca471d13e8ebb57e50458a5428e8294a056a9d)
(br 130
(k 6 10 0x9d1b4609512c458b052a0a55899cbb50cf44b93ab905d204c90daed35542528418b55fa3c4fae5822c2f117221c8127d7f2114e6188127d7f5110227d727f21e418b9192409f48e992a15f98d3b25)
(k 7 10 0x13a13e9d6489f18d7e3044aa756b111114ebc4928f180c744956a13ab578b542b5925045552a50ca51d5f84e91d50afcb978888afc94b26262746d14295081509821b49f5c8634ed042b4bf4eb2423aa112a4f8c69d5f89797e9d5cbc64aed)))
(br 63
(k 7 11 0x494f123a2864abf09d2b4a15fcbc76911568ad28612414f517256c953a2b418697d464a9d87a5c7a8b16a8b94e8ff12f11568bb2e43bab5da24a76a8450aec44525285dab91aa7aac464864a74b9889458e9111f7236a8b9355daada8d9c4c8f53552a226ed5084ec14d509588a2a7a84ea5e26ed5c87dc147db544a88ed44fa30c89bed3af5588f51ea993b4356228abed5b47)
(br 154
(br 56
(k 7 12 0x14eed3546a9094091d98ad48a89d3ee0a2ec98ad5da9512e5a89f7687dc153ab908f116f18ec04789aa30546538ed5c83ed0f4fa145d1ab1d58821e5d2648161a9c3edda22e9f82ae47dac43c63a30cfb29e1ebf4ebd46a89929e1e29c9911daabb57e4bc7b474d55a99212176a74b909788b55f6ad)
(k 7 10 0xd5414788fb82cf4619f68bbd43b52a11e3edaaf5589053548291f7897eed5ca7c112c1769aa5a8b517e5abb52aa320a92972476023ec7723dea1dd1f0ee47c1447ad447a526abee7aa517e1dc875a8b10ee43ad52a1e25fbb43ee2f055c88343c61bc427d7223d62fb11d43eaebf7aa744a97e51884b2455d1764bb4b93553e0ed4eafc6aad4444ed4e8914bd1f6abed0ead))
(k 7 10 0x12917280c447f8fb88ab43255a3c4575e3015ac745a9e20ad9ec45f6d512e325e6324b50b1a3bee523c4c928e64ad63af508725d6a5384f9932f7d864a8eb123ab57ac14445294754e2272915b1516a56c759229cb978a0a25ef52522863b1f5f898c55294842b50e2b62290cbdf6ed))))))
(br 139
(br 140
(br 74
(br 130
(k 7 11 0x2a2bb272af036b06563dc46b06722c592305768f15d1065793aa6d1656154af30457a3576155921fe6d1165d9063695e8d9ca8426b455d8b52c4bb648c12bc54dfe6a9b4294b93fd823fd5e8d1115cbb672fb)
(k 7 11 0x192fb09d3244ecb5f6b5039a75064b44bab4569c456a75f6d515e28572568b915e4c56b39324489218f8af2ba9ca0e62ad1069891e0f76150aedfe2e420c455c96b39089a5cae4188357ab45ab244864652e260ef4ba9aedf6ed02d5dabb16a58b251e3566225c529da589aaad17230dab0f1da949aa20c8f58aec4f91e398b15db25f6f5))
(br 79
(k 7 9 0x15a2729312641d2d72ed14b5c891ae5765889d61b544e87517256a95da0b92b696831720e32128d5a976ac242c50611d2e24cc38785ca4cc311a4d54a2b5db2124641ac5f6f50a1528a146860a948d4787928450a947d9428d5c88d2c491a85aa444c911a64907273ed3b05)
(br 64
(k 7 11 0xfb1925dc245d8a1368388bb509b56a192a14e86b28457ae42f97250cac508a115eb99ca0ca8942bb46c14276122860a173059c87db0e1e2948d5db542359225c425471f09e3554aa10e2829f7391f6c95a84ba8420c975295f395c8a50b551a3c52bec46a8576ed0a51dab511ab1162c9478a526a58a74d5325f6f5)
(k 7 10 0x14a611aa2856a3b441ae4a152ce425d3a1751d146ed16273186975a84156a9d284b16a9c439a72325f630c64bedea47420d72295433982a346a88e9daa15a91f065aea854a3543554216261a84a9b251ea530823d4a58d4ce663))))
(br 147
(k 7 10 0x24a2d4c976bdc608c92ed424e4bb3252a2844aa3c975c87d23c83106a1106305429f07d6494227461ae5069511e4e942518834a88317642a853e6392c1425e5a91858a3d92324bb4860a2e4d58790508f5a8a358b244994f0f4088326323064a3cd52756223d825cc153ef5)
(br 154
(br 122
(k 7 10 0x3543c89d106d598c3c4e92b47c145d95e5895ac912330d3a14ac36a89d1726b23e0a2bc569626b4c458a3d926325a2e461cdea243cd517687d864243c4fec3133585dc151e1629d15e5d95a4ab56628d1625695e2c4ad398ad2c50a294af122b92b52e27d7621e64abc25d3eb912a458834fac44fab4588934faece213eb913eb12b44faecc6fb)
(k 7 11 0x2d4ad49464bb445646ff1730916105558a3d2a274af11a971769ca3d722d49d2948890260a544eae64b050bb2d430c8d52c14ed44931354294c9236b19ec54889022bce22373d58c144c56a57bb52a3545893e4ac545d88d4fc144e95e4fbb57211a4fc845c9314ac5431c455afb))
(k 7 9 0x655c92a90bec5d8af20c9f12a23c832bd42bb7dc147d8a397891a68af15f2f535022e440ad44aac4ad3992115a2b4c938a5494a26479f681146586264152947586594b8fb1f66a90f252fb388af58a5576f5))))
(br 79
(br 154
(br 125
(k 7 11 0x78c6c61c7c5895a61cbc17e5698cc3978f13563e48c6a9e32f1ab0f3bd9c11a6b5c8a50712dae5860716aab48cae4354e2c38f8b3ae493097ae4956ab0e1e972ce3c67e4981c4b68fa1e9d61a9c3c4f58785c95a61b56222546aab45fae62a46e0b47)
(br 128
(k 5 8 0x12e25c4bc3c60c9d86b911a1e24bb0d72f51053251e1e49707925d87055ca94ad)
(k 7 11 0x3c48a853c65aa12a928c38cb55e30f04bab61e5f9922948a92ead1064bb5633090c95288f4e8af2fca517ec1176c94a8ed12e1d47b93a757221c978cc141314bcbc2e52f6791849572971164e97278c8c3054f278295d0ee53dbd2702d9c5869711614a4690238a5d86b917258a122c4a19ad3208e38a5d8653b54b3898c8d325384bce253a74b961bc61ef5)))
(br 144
(br 147
(k 6 8 0x929aa275e30f13a539e68e89929daaf523b010ed8c9ea494f530ca7a888f2e423cdaa71eaed60861a4679a9c295125cc9453bd53b05)
(k 7 12 0x2968684bd446c042e4a18a86aae42d8d6a579c644157261bec285da354e246c7c05cbd51a97829051055cc06461ea7689d2e60b2f7d9118f87aa5c505ea2949d2360ab93c4568ee0c34bd0dead587d9c8492380848e32ed7d876b0cf38f8d51e29b46461a361ea704bd0cb93c4a8a86d57a88d93a6a94a5cd0c91aa21db23a1bd60a4742e4a746c160347))
(br 130
(k 7 10 0xf196a732346c6194f0f28e3054e9b12e46e8e2e5414940e2b93552ec313aa787d0c2852f190b11dabb478b1789aa3b4c35c8c32fe360635f91112af15cc94588b12c8b92fcb147c653a14a6d1733311e4e972c30a14793aa73b58327)
(k 6 11 0x25c7684bbb52af1119254b16ac3c324b17889330c4ac8daaf51ea4d8ad1ea929e697a951d1064bd2ed50979797eed8cc242fe3a5c85cc5428d1f1d52864a3c46ae48ebc5eb01))))
(br 74
(br 144
(br 130
(br 125
(k 5 6 0xc32c66e8311958b24a29727f8589fc7aa366ebb)
(br 122
(k 6 10 0x52c9457976ed13779852a5e1ec31da3dd0f61860a9446ac51625a4eae44597660986a5116b1b396412e58cbd2779857c949bb0c9ba9e1e6b0b19792b7b8a73b64e8f)
(k 7 12 0x12f05530d462857628479976815789d5c9fc54cd50b97997664cbe8625ea526eb3aec4eae4b29b061a94da76895a9c4ad86b94ec9c79850cadfe304b11a42bc8b419762ba8b79a346054579a742ed4aed9b93320c999dac905ca5e5e13ab92c66ef315d25d16929db2b7b92508346b0c60a9c3cd2b6194e9d13a2757e5dbb64f19)))
(br 122
(k 6 9 0xed454529da4642ecad76c8d1a4a456bb57e2b42468d9baedf71312711af35887d9332f172c32c66a2c425e5e9ac949914a4ad5ec30d648c8e46a9dab0f)
(k 7 13 0x43c4eb245fbdc3fbec4961e14e29e32ff12557c3de2d5030d730f7986193745c65fe27a8d464235197fab5f7151e20c9568c92b57f137b8b1afcc30af529764eca99752be7628d7e4ed0669568bb2b59230c57bccc92ed43197f8c926ebb07b3c87f648ff468f78cab5f6ed)))
(br 130
(br 140
(k 7 10 0x93c4445ac47f9724eb043fcb9276ba116f710727a69273dddb431820dac1ae92522a8ba68c12c53a0d28b0b57ba0493c45da8f022e6ea52e6ba14aa2cdc970da7fa9c60c9e9a2e45ca5d3a0ce4b88d7bae45da95daa1)
(k 7 10 0x43d672235f04ea9cedaa858cdd1f3509d88c9c1b64ea10f13ea862c4c1898d5286f187bd4889e2252c1444a3a5ef1a188f0b987c44294dac10aa57847a7572f19a8a12a6c10c35bcd512eb94ec44a996a51d535cbc64f25))
(k 7 12 0xd515d15f256ac3c7f82764eb524ef192892962f16ac4494a222e4f179c542b4b94b84e9ede215578c9d6a2fc98943190a18c8a15f8a15aca5ee3c4508bf5383fd349ca9abf9384c69a832d451afcad0bfa9a85ef197fbb42a2949f43b56a3b52964a328f8988b24cc313578c8e1ef5)))
(br 82
(k 7 10 0xb91f664c044de1e7dbd4455720612cc142c8fb5cc3dea4549720b393043bb0c7b92eb980a3420a15e1e597a90121ef560923246833cd011e70f13a46c15729b2028f92b4050f23e87bcd4e1fe8343c304caf309d82b266e0da4e8971851b053b5ef19)
(k 7 11 0x11d28cb92c426d8226d42ed11550829c8eafe023dd378ca844d92e25e3225df6b98287ba0c789644b87b96536b97aa34495195f850973251922e52f1982879c247d8b92c4b30517eb78b15bd0a4b8b178c3dea9d043cf38ca855e09d82a1ef55886d12e7aa3572d5)))))))))
(br 95
(br 86
(br 134
(br 136
(br 105
(k 6 9 0x99a5c42d6a4293a20d334b9d427692a3c3aa5cf6a9099beced217254baf44ed337b94e47d27266f792841a9cfb2d6029f)
(br 84
(k 7 12 0x9f29c952648f2461ce4e8fa1c0a7939ec1ccd2874a87b4c90c12a80d5d0e10e952e4a70a721df73310e0b28729eab133d91d15c464f6a751cfc99a2621c9f399464cd131cca353c6c8c89f29ca29d095999558987b27ce62273f27d46f7)
(br 49
(k 6 9 0x969f74315f4bccc25e8699c7c8189d918652f47b43cfc40e4a999f62e47690348df699a56335711350df62d5330b999a26fb9ad1c286b5d564a554f9768439a4f92862e49d95a7d6b27)
(br 63
(k 6 10 0x28eab2ee85a869aa649692551932bd07b0f62468da5b4739ac5f6226939edda42cb1162bb1ed3295)
(k 7 13 0x8715620d0e6910eaa9ecbd10651820ed69d8b5a9d5703aa8a710a5ac06469f26621d4e275063dc769f61a56ab904d507032a8695aa9d3e28d23103399475f0e621cf7331da20c819cca3334d2554ac6425d0628c10a397b8ce8321c194695a9ee7e25c8781881a5ca35e8973dc8cccca309741946bd4f8ff3dc4c9393dd0620e3291d3c465ef332661ed6a4ccfcef0b)))))
(br 118
(br 96
(k 6 9 0x1374952b26b270f2a1828a3c7b21e6a6996126ed323e4c50b43172263579bcd51a7721e4942147248cd28326a4950a639389aae51a29d252569397c939cc53a4a919a5a69f)
(k 7 14 0x24e8c84a9ec8d27da62f49f1154d4f25aa5405f3e4f3351ee69a14ee29ca35e944479323dc694a8454dcf7468b91a67ba56a651d2734cf74f986864d52713ed392cc42c61cea7371475f469538c88c9d48e8959da35a611af50f546c8c29cbd0f534a56777722a899592b24c954519a52a0f64c9546953d4c7ac768649ca934e4b210878987b23a773e49f2f8775444fc9c3d8eaa90f64fb4e4aa1))
(br 124
(k 7 13 0x1fc98a544e63e29e4ef524e85c9450a122a54e4947344c92d0df63ec5ac9c2d4fb50aa44dd6b0b25d648d8a11f6b1a1889aeca320c7314689d7c5188744d76304b1418e743469134950124a2d52589cc55229c41ad420d325a94e4c431a84c192cb64f4716a1f69554a4e26eb5859276082fa84b116a5392ac1a1bfc264f2264755a90f1f653c6c51df7252887dc960208789bed0929d622d4a74258335)
(br 142
(k 7 10 0x4dd233fca19372a666990ffa1a362360234d62464d360a9c2a4d37fa6a3fc9950a0227c4fa3582b52326989aa3442b4eae4d4469cc9bb4e370913240d6a26b03288a934c2a4999fc8e020d34fc8d8251d2306d3fa654325)
(br 127
(k 6 9 0x3ed0929c7dc045aa12c102ed2a8d0bb4a8ef0b2a69a990a191c5d8fb39a34d34aac441818e6697698859e4d30e669ac68611aa742546bd)
(k 7 11 0x1a6b125a92af4aa90627d63590b958a4a202552e56a40555203374ccd42d5096090b0773faac1fc874a952bb0ab2ee6280cd532125a98fb4251a49d3e85cc52108d27ce69f87f4d4d326f0b92c057a254a713e1cd2b5709f9fc9f4c843a54b929df74309f39c6d6323))))))
(br 124
(br 122
(br 85
(k 6 11 0x84cdc4dc81a2727071669dd320e7378491f12b0f44df62271f3ec8d53cd48589593a1223c7f7db24304a1486861dc738f8791fc469ce6e1e48ea4a9d08f31b064eed)
(k 7 11 0x1c4a1a267f1434b946631da84a344bd358188d8f846cbc9fcd62649616133350fac993876a6b0344d0b0999a99245431c4ddb27a988ac9ca98ef130da51c2c305da5a98e6e8f10b9286316a76c3ca0c0c2d66f0ba190312d7da4a849743c982288e2ed398ed27d469d))
(br 125
(k 7 10 0x54d130a3c953589c6c2228ad0cc6ff20689913a99febb00e2558aa4b430e21c59b353b88d53aac899da3b51546892a7492c6d5244521242ed1ff2d1478dc5525a19434bca88f24ed8451e2622680cbe1f533fca9953ab82aa8736d4c9fa3c6e6a73)
(br 137
(k 7 10 0x1561551e1ecab5388f5acd4aa8ab23ca79a89d11e8da349ba36a95ac74a783ccdcaba1847a8e9911eb526eb0c265e147472833532637151310c7354e95613a3faac4547d3b88f319ce6e21d2726a9d22b379789d24eab88bb441a8651885d8493d4d1e55831cd44ea36a942ca99562a6634e8559b63727a08f728628ea91ce6b1b1357baaeab25)
(k 7 10 0x23e9528481935a9a3c5591e455fe12593aae069926a495359892526f352348daa63ea723647dfe3fcc6469112a6ff858a92362a2369bc9c8da6f0b92830696ff09298e4f378e87307328e3eff26e25f1d42ea681a3e6ab5))))
(br 94
(k 7 12 0x5c9ef1125e25d727bbb447e2220697978739b825cf7110f72f5ca37090975c9da3fc9ac244d64a2a642ed13e27c4b98e6a46cf754c44e62427f83dae6229769bec9a9922129fc964624b23445724d5fe0d391a172513f424a791a22b9146ffb3842c94849cc42a131b0ae41846cd6122a48d53ae446d4e84bfe6229d1d1fe54a4e69c553514618ce628da68d8d321669a0d73258f8548ff9a9cc7fb4df701)
(br 129
(br 118
(k 7 10 0x54c95434bc88888a54632a65e9723a46952a7031cbd4192a232717212597a5c4b854c452543d5c47d3ea739839a9cab89acccaa7755bec8ea5e0e65ccbd1a21c5dd53a0a5e77a1897087156773891d47cc75711aa79a8a0c944e9571d11e4e94355c8490a564ef5)
(br 136
(k 6 11 0x27e7e5492b4513e4394f35099aa68a26a9d3fcab5381c53e9d3fd6b1d07d4e841a7d7226a75479572525e2aa54c964f1309f5c89929d5614c3aad454a651f012ae5c892cbce629c4965e4c9dd56fb)
(k 7 11 0x1727a849deaab4c8aba5ef55884bd257aa741dd3253aae3b231565c8ab14eb97a89d0f59394e3baad3228697bd5622124056a405328f0997aa741dd3250d4eab8ecd4a889f8484fc953a26af54647aa168e8fb978254999abd48ec66ae771eb2755b2458a12ff)))
(br 84
(br 118
(k 6 9 0x3dc4488c4c256a37b847a867b69bfc2833f89a2a4fcf70d239a7469bfc1ed4e7bae632274b91732b8881a5ee8f0ee494e69d3fe42fb)
(k 7 12 0x34d1b46cd5fefb1a64949287399cd446cf7137b9150759a93f51447973353d8d38a88711e39a7c2af3f3dd1e5c9ee4b3327e9aa2a2af3f3dcd32764a997dc444c915495922e51b34ca2a4b3f8888d32488b4c34d33259a847cfc9187b24a8f69a6423636a71234fe5e23e228dad63b01))
(br 79
(br 154
(k 7 11 0x928b997a37090d35a89c8e666a3e664961243ddaf714e4c860d0c8fa869d2e5da2cf2384892c2420d3a69a6616f511193a3e47d5654c5ac8d72424b521753088c9d6a4c8e6d347c0422aab2e4c64051529cf70c6af88da4a7125ea398e671122a0c2544e35387bb4e62744290f769cda6fb)
(k 6 9 0x649db091250c6ed69bec698d332511479115cc043d63a40497a86f51418ca2afb91885aa691c04fb64892b4e220d38484ed0e1ef508d13b193989d25e7369beddb21))
(k 7 10 0x22a7fbec3ee467fa6429deab124a3347fc55f6c924a2ac7b1625d8f67f10f4be862e4c92c66a637dc4423d31898f734dfe047a3553a1c4ca1c3dea0f739d4c39aacff7dbb4588993260246cb90f631bec3d84665a7b66bfe221063d8f751861a1bfc2e5763dbeddb2b)))))))
(br 96
(br 134
(br 74
(br 88
(br 62
(k 6 10 0x29a731fe8b34c47881a2cd333cac4d8ff3dc3c4684b4ec637b846d5e468583f9a68591f42d37b5ce43f9a7277c89b1fd5588a0c91a168888d26dfebb)
(k 7 12 0x12d0fe34d174f06f7ba22858bb7f81bcdb5182ccc27ce642c85cd4a3c1506b5039a7deefb155465059c8630d35a9cd3e4ac5ac9c328c305105446665abdd063fc3fa6577451477d89da0c7b26c737ba16918f713e5dbee221a67b1cc39aedff311233187b1cd3e18c91a6e1e464993ed76f5))
(br 124
(k 7 11 0x878793ed312595a8c516021a71b4f9cc3f91669830a34d35a9474dc30a3447cce7ba6e9949546102d353ce40679ca024fa8d32204a11329f9281553e4c89f46a0c4ad024051aa311a1850f4ad02d35a89f1394ad02d353c9c3390e4b64e42c26d3240c9e4a26df6bb)
(br 76
(k 6 9 0x7b0674fc8c4fc445da463dd467f1464f90e3e83ea8c3e90ebb9186722c4d43eca4cea31463d90ebb7fa3480891c054648d3e15d769b24e9b8b512351c9c15d4737809273dd3e24f230ae43cdd770b)
(k 7 12 0x69a9c51855539ec5d9a63994e7da7c29cf60e6a73ed3f1109b5d815d46670298c6574dc3c4945751aeea612b5aa8c2aa5687a9cf616a92a8c49546bb8591126641c1420d1110f5a94f352ac645ac2c25282a46a739a6c5396a948b529e0ad34fa0440442caa8308385a7d6a3ed51484518b5418b5184730e6814f8fb5dd145a916b98289f0c2b50ce419767d1165d9364fae6528d))))
(br 90
(br 79
(k 6 10 0x1da831113b4f21ec8342d321a6734291a4d10648cf93b4f24142726969bb50a1a65f1a6a707729caa8340964918d376a8449dda20a9ac650b408f755d0523eaba72ed0e693cd51ab9)
(k 7 11 0x1dc631651e730ce81a2c4086334d623b51d55c36ae51a831f27688ebb469be50ea108d4590b235069903da04aa10a9ba1e7721e8b2c420e562c4f987a05a6a708d40d1629d130678985534d4f2b0f96991a85a0d02a3))
(br 78
(k 7 12 0x8d3bd1c318d32acee34c8d45c748c91a69a7c34d4e474559068ecd441a342048d878a18e906d33b89b34d0b0a743c74830b946a16674590b0691cd4ed34fa149587d164a1494c61a6319070f136419472b408418835cbb4214e641a9d3f270b94694306541cfcff43d0e1727aa0b191355ca36ae4144fa054e1cc469628321e810b97687353a7e4f03)
(br 70
(k 6 11 0x43956518ab5c99c4dd5651a0c9b8e6195465084dcd572bb10608b355ca7c17622d068099420dda89559461da894f89f177330bb9995422e671d5088b13976916ab1169b1da45a7d7305)
(k 7 11 0x4d9a6a7102a303dc3cbb32a843d9f226cbb4c87ca3a9b58bd427d0b2c646216992c66a264a72849c92342cd398cce3a27c2049f93a9ca1c860a26c1648b4d85921e8169a9c3d869d5c55d0e3aa1053aac539cc53a0c5098e4e2870f49c55d43879e448d4f05285361e49fc14a169a7dda85)))))
(br 122
(br 124
(k 7 10 0x34ca123e9292529c90bee7a42c49e1687d4c8fa1e496173796a5428e5e26f0f968939a71310264c2e4a23e3a7d1da8e88123cc610327107378592d0fb2511e43d0327475a6b514644da647ca3c4ce651d1d106106ed31c3e4e485254748ea1f3542c87c9e069d)
(br 129
(k 7 12 0x12f4748ec6447842d1da1cfd2f06345c3d3a872860ab3681cd0a9f7688fd550f4ecd410aed5589a9dd3b1d3889d13b05058cd53b1d8cd5caa8b18f90547632a72825344eac6464c44c9b49d9a8ab648950955396a5d11e559b420e1e9d82837992ab13e50d2531a763a1069d11eab14e5195687992811020832aa15562aa7118d3a5ca7ddb27)
(k 7 11 0x1051021921660a6d21f1d12782a1eed558ed47a142661629e0a9521618e1e829093986342d0593a7429e1e44d2d275322869d589231f6bb13e4a9b448d3e117434289f93a760a29c87a2c9d8e90509b42c3c43ca78284c7411027ba1c150a34c50e0b274ea7ddb21)))
(br 118
(k 6 8 0x2ae86a7153929724152f14155c94db270a73e831d1469ad43f9a6368f731c9542f90b931911698ab28492bdc8793669a9e421a7257c89d1f2ab27ca72625ca3606fb)
(br 130
(br 74
(k 7 11 0x1432508f95972b51624acf6a716a5386f22ca7909332744964e5dd341426f102a74888f285735d9587f9544588b28d4e9113eb981c6423ca1928f92356a1754f010853d8bb26e4655c773dcc6698a38d353c6df229c27d72f79082e6335729e06fb)
(k 7 12 0x4257323173354f8ab109559c4b91fea181c645c943010ab819017c8f751d3efb146509f21a72511ab92222e5022e66b190b946c053eb514229c509722064b2781892973213e446c0df624e9f077102a70e2418ee2054e9121cb99f95524ac90a7494db1d93c0e329d))
(k 6 10 0xf658c444645ccd6124742a66d2168d479733580a7c9aa0223285a4e9d8887fc6493aaf018ec0c5084ec9d0b03ec7413b47509d626d39280d34f8c727a2cb4478d350c7602f9)))))
(br 136
(br 134
(br 76
(br 84
(k 5 7 0x13f2764af109d3a99421d76950ca28a655a9235552b01)
(k 7 11 0x2eca316a8316a7b14e80b0c418834054630d4ebd15604533a0d6a519769511224acd274fa20c7b17c5199d2a9f09f5e99a2b3015a85d9168710a5a8f3273dd2a27e4749f406ceb51768097a23c7b19d2a19c834fc9c9cbdcab0b03bc743ba0c51cad3a19c834057a1f285c9cf728e9597678927aaac52a7f19a28c2a90a22cca8327d7a40422d62831e23ca7c85a8c17d0e2baed2a9b))
(br 81
(br 78
(k 6 8 0x1863c5f34711629c57408cd24af17c94749d872b0a74597b1d0fa216f7418d320418eae69a264a51cf7067ab97a1546395c9d2a9f)
(k 7 12 0x1d430e5a78a048c9014e616690fa1d59a2ed0142c809a425cf7859d52aa90fa194539650a4050b06580b0d021e2aa8f2f91da9f0fe40b0c9ca021e6ab0b4aaf427c9fabeab89fa3a04aa4ad133189f1d43caf5a608153a2449caa31a548a34c549a72529c618552861e656634fa569a4b453e0220d2a89c9c2553e8ebde16b5))
(br 66
(br 84
(k 7 11 0x80976952264abb42c93ea717280901162bb4a85927d4e430fa13e877d89f6189f5389f5ac6c255014383d96491a069f53a2c30e562263c54e598e9250e6a74fa742c93e80880a7e8a4fc9593f2776b4caa889d563a809254053ef7)
(br 105
(k 5 7 0x26c22d6aa7053cfd2795a3a9d0699f8f1939621da83495015e96a9f)
(br 77
(k 5 7 0x8153a74236459ef0540ae44fcf61e27b5c84492b3f0e71b12aa1bdd3ebd)
(k 7 11 0x8b3dc5caac4aac481a869589599a7c23a51d72f19989f7d8aacfd869d0959ecab4a84ab0d3a041c1441bc54e9d106bd4f8971629525612acda1a7c419431f53e554a1bc5869d31c9c0f74197695588ab256c30bd618c358a0d3a7f04051620deeb54b88b3dc3c4cd939eeab01a4b97ba0eaa5dac52a2c4b52aa78af53e23af11064585ea0c9f61d553b0b))))
(br 71
(k 7 12 0x4f9d4554f192a0aa90f64d93e13f0554b342a48b5887d986b94fa743a86342d02144752c53a24e7b8d32064a7d06342cea40ae53e1f427d7234e028154ad44f885a2c9f5c8870c685a056a0799390649d869f4e9010f64fd0ebb548414f19989726646506f74587f22d861f4ab9856b39031ad48ba1a2661d552b10e7bbed6295)
(br 74
(k 7 10 0x17645845c2cf2202795383ca9d3ecd23285a4e266bb1e43ca5d3e25d36b9079069439564e1e44cd3e692564f976818c831a046927e16b5063338b55d8b524e85cb461bdd2e11fa193999a566345895a26fb30cfeb120a3c64215cf10c69fccc27e877dc4cea16b138085522699cfd76a9)
(k 7 10 0x1a69f26c7514d21caa4cd134ae0a17d132e4eaa90974d893a169f3e84153e7d2267554b343a87f0fa974d89b53842d72699f4792253e08782a24829f44963a809944948b3b6aa7889fa1df67554af43a9728083b626a91528b53895a025ca0444e1644d527d4b83c902b90859ee83a19271f71942e66699f53eb5))))))
(br 128
(br 94
(k 6 9 0x2d4951a68e8d38aa6419495aaa8c61a272b0a97d96a828851a6aaad63b3f05aa65a62ab2d4ad356190b1224c51f4abe43889a4acad46ff07ba2cfb4d94e25c9f186a929cf6b9)
(k 7 12 0x14d4d47d8c347cac2a47da624d52b40d1e712e826a3cb94ac52e16699272b628c93b0ecf0b1274cb4e8af99688f27c34d3244be44c91e1d5122571b3fc34cba8f38aa63ab50a714efb1928f898a75191b2e44f96a53892a5b274654661a545191ea995851c5414e45a8c8f32aa4515f649ca323d86951024a8a38589528c8f54ad5f22ac93a8c256324bc875494593a3e06cd))
(br 140
(br 129
(k 6 10 0x3fe7295ac4a308b4f93f50d2b12b2729d469d116a6a7a1d49f4e80bb579a9c4b12a63a274448a93ec7546b5152255351642cc9d3e2a44f9f464a5546cd)
(br 149
(k 7 10 0x414751e2828f13aaa449c1f4c6a982a742760a415721f67511f2507d26689ae4f6055389133e9ed1f0554b34789054083ec14e21ed7222c971293fce2a30fa38a3d52b514d7d823d8651bfe5a1292e67f5d27e8dd345364e9d828c328c30dfe30df67b6685ccfc9d1293dbec4ccf651bc5da95)
(k 7 11 0x534c91721ecb1479f49d0a1c3de22e45ca7cbb82a3ab511222d7224af12e4ea24a53bc4fa43cbb4a94634cbb4751eed125558573e8915c8c94a88e9933344d1e51b342e899a369f4e90f2ec3fc2ea3ce31d08fbc63a4c52a0fb42cf6999865d5ca7d6a11f330751ef1d43cc938aa45193e64a559b35)))
(br 125
(br 92
(k 6 10 0x9ad34819524fa744a9520f7a5d74a90ba4ecd53eb5053aa65655e06ed14e2568f136909ed2a29e061ed52cd0d34b94e12f2f4d81e53ea70914d95269a5cf6bd)
(br 146
(k 7 11 0xab0714c83dbc464aad2acd0c914387c0cf95593534d3e9d06330d2a43cbb27e062246693a3d8956185d2753e719a9a6b50a713539a7c4fa74e227d362529f0e29d69af423d1217a4ea7cbb324e24fd2b1566697a9127c4fdda5aaec1cd7a23d9a4eb266611e4e9f45e87baad9a1870f27d3a714c81c4ba1d4fab510a1a745544ea0ea554492a1864bda72b40c4493f3f3ebb5e2a9)
(br 152
(k 6 10 0x3e5a69a8a754ad47c96aed1f251552cd11225e2626c895388710e9b27c878732753ea738af42067cd14ed454e207b53cacf94d84c87b64b355209d10f39c6d6214e7161af4324c38db366a95)
(k 7 11 0x256a940c2acf142bb49a952b513e538f6bd0911022ad92cd9a8cd324bd27d360b287325523347f10e64aa51e3c432556cd1fc2c9224f9929b21e3364264aa4f640c648919a84318cc3958914ac9f81c145890f5389a9cd3e24536bd1525a95616b4340de2ed0bd3c8bb5a8ab648f978b34e295))))
(br 92
(k 5 8 0x93cac1f49d3360a76aa42760a66855c9ddb030754d8a72c50b41884a5c95a9cf6bd)
(k 7 11 0x3b454ad427ea73daf433434dda474fab57c87d3355246c85a067ca7481a523e6367d5ecc4668815a8814e9432565dc9cd307718cd34ead5f20ab3abb447b349d1da4ea24275f24fc9d819f5522071d32495a067bca45547bc74e29d5ec945da564ea5a4bc2453af912551bdd7a0c92d68a9ebe4a39929f9f2f76684bd27aac0caabe5da4ad0314f3f04ecbe062748f9fc960a95))))))
(br 81
(br 146
(br 94
(k 7 12 0x90b24911f23086f48d547cc7c245f33124e3e50553848d55ee71081418973dcea42c73489f440e3a47491a6e7d288ed416424e54720a76c84c248c41c149bc2d030d1234d44298d3f24615e176708532d5408531c2ccb3109e4591d15cc69fc7e6e54d3f24e9fcc4255f31f8d89920a810694293226f0b40994828d34d64619b3785a561b01)
(br 134
(br 74
(k 6 9 0x54603231e240cd43dd03292b22164d9f4419550228ef134c14aa8612060a186752ed4247c28e694ec9de2ed10249c93a6f0b808a3c7c1a53b27788ed51c49d77610fa204ab1f137859bd42f9)
(k 7 12 0x69c9de27d022c74bb3e86326cd312e7baa4eaa110b4a50220305549553c532cd0938fa6f7c93e404a10a3a255250c745491250be4ea09bc2cd38ecc4f13481e31d32aa5324147ca0aa91f2818cb3510649d3780c2d02b51424ade22071d484a13c51649cd3144f14f83388e53d1c3f93631cad029d))
(br 124
(k 7 10 0x5550ca14b47d24e5091f10250c2e5a204faf503ea845091d3eaa449d929589bb41a685c065a09bb4d3301031cde02890f62a4d33aa863a1bc54d1cf115285a04fab5050c0e3a0eaa11ee4ae4e81127958a18e9276498e269d)
(br 84
(k 6 10 0xf1252789f4808789f60a3c42e8bb4fc714cc063ab509bc8d35142c9093c6c37cfd2264c4e0a42c9fc1434845995931d80b3414f3f819eeed)
(k 7 11 0xcd2741929d2860a404409222764209d48c6542809e30595a5455d27828b5848b57b8cd275217a88ea6ab524e90b36029f0cd274639a895192cd1928ea76321da95080a056b094b89923280a054e12aed12a3c50540b342060a285db3f0edaa9053b592464f18ea764f03)))))
(br 156
(br 122
(k 7 12 0x45be44f840c2d137c93586a644688523606235f2c911a11a3ea060614e818688124e53dacb594e7d7ca84458ed25249e0a76a061a0c27d2848592f89876954869dad393893a0d0129d378fa05f2b524e8690d9a92108db5c0c2d5020de8d50c36521030d21a49de2a18281a737899510812861b2d10286b4e4e0a186cb49fa5a45cde3f6b7c8f7206996490511f64c0c102d393c35da95)
(br 134
(br 118
(k 5 7 0x82c8469ac6b510524ef15e9f44666241519408b19a71f49de24164295)
(br 90
(k 7 10 0x95aa7350512064ea3c151d05ed1e26102f98f831c7d2b7fd8c8f9511f31b34e4e4c4a154493b4dff4d081af8378ce95b585e99cd3a792d34e270b10523ef94084ad870547449ed6f942cde0c72d2a654ea2b19548b34dff37)
(br 94
(k 7 9 0x44c9d88d156a6ff4743e878be49bc2c30a028d4a82551aff11b053e54f6b0a934c90a0254e6e8d7f8592a218516951e254e6e7d8287ba548b1e23c505409f6174f10129d37468a742937206829e2a73e8612044d65a186aa82c052ac3)
(k 7 9 0x40453a847fa6a949010a2cde036b7c834c060a42c264813eca43e91a1f61661c143a8699d4a70fe19c6f2aa66d6f950a541f49a95430e3a750fa1f54f055492906920586f94a84a952ff23a85bc532cd))))
(br 128
(k 7 10 0xa1042cf92ea44f150a54174812360a046eb7278588d9bbe65ab509f14215c6a1beaaa98288b30c1558653aa461a54548a99b9274de16b57cb344888161866a056a1059ba349fa368553878cd44092305269151fe78cd43499a29eab0538815e3642de248d2746dff55236789ff311fe7ca2a9ac7d2abd)
(k 7 11 0x1521c491544204fb494a8a4aa48ec0d43051424a8955e8aadac8292aa75059a26ea3a3b312856af90a9255fe40d6a07d9b94ea91430aaa12e91a204fa950e21d54215440cde7d40ad45393e4dc7fa9d52cd82819a711f5521a47d4ac144844596a3a9c47d5488fc84669273dcbf2b4abfddb19))))
(br 141
(br 134
(k 7 11 0x49c6191b375ec042645ecde030b16a1eea3c84a3986f19587bd242d50278a553e0694a97a46a9c9bb0c40ac2514cd42ad60305142788951e229c9540ad44aa8e3c4819bb0d099592751d491e23c561409864ca553e234549a6951374ab0c2aaa949d2a99152b09272a48d4cad602f91521e3471e295c9cf74dd864dcf70dea11a65490a49d330108f54bc56a216131d)
(br 128
(k 7 10 0x186538aea91e2618a153a548e90527f1d549150468aa9993cb41166554c75f2b512a29e4213f5a95c8289fc751aa754854b0c46a9c469415553754a16b57cb345391522d3f9b91593849dfe97a16954563e1848d2443a90b4ad342354e24495235865a9c4458735a93b22d4e850459963a8aa66aabd)
(k 6 8 0x4f44754ea15497b050a76697a29cb54a846c551d50be41ef354ad6a6693532416b357ba7c3e91a4e82baa49f66cae0b19)))
(br 122
(k 6 8 0x42d0925d270998093f2126a698b59b84056a632529f4b825a815ac04c993be41931f474e223ec947501468952348e9927908d64c252e0819fa649fad43388176b24a1aaa8ea764f03)
(k 7 11 0x3b692549495ec15091098289d1c44a942c9768c94164f0316a768b53b5122d464aaaed4a88ead42ecc993bb542f916a274b58484e8fa38a7c9b93f508e23eaa4938769a6429582c64255864144ca352d02e8f19a9c53e49c8d4ddf258c714dd531d5a90510b410a98ea0ac309f2a63a829024dc8a92d8fa05f2b56683288ea6a65848b5424af37032a665a4d481102b5264ce45bc57b01)))))
(br 76
(br 146
(br 134
(k 7 11 0x2d49d78a7c27c9aa9a955a9314ebe4ed03dca4f90a89b63acd24e8e8f6ed509fc13e857b9291e31d6690110a9f5ea6c2eccaa8a422ec81a270f1f6f9081c3ccb1d48e6230c28e6598c745d8f610ebb4abb5e216b375545ac742d6622d63b2380aa440d674385e93b0320291aa52e13b594d52d939ee4c4a114222d6a5ec066f0b)
(br 122
(k 7 11 0x9d2164ed044a90b66b24f10a187c8426e3e93876a3a7f1dabb2d49d8987d2d49d8591d23ced2743789da3ad5a6f908b5096a4e89d5585da84ab3f8cd16178a747f9a8f108387a764e11ea125247ad493aac5a91da0a761703)
(k 7 10 0x5ec245d9562a5eeed050b4d6a20c915e8bb34d550fe4d9a6a176be4274d31a6bd8494721ebd48e2a1a6b51524d8246374769af5f22a478d0c559e30f1f20eec954c4c5d855a2e863f897d443ebc5530304fbc68e89a1ed376bec1274de1642c37c6da6f99693521693c0c49da6f923e23723358d347aa63a1523dd3642d060e2b52a58612343ad5a73707f2a5862d49f69c6d7b01)))
(br 141
(k 7 13 0x26abd054b0df2cd1fe508ab8cda3d247fcc52b1511d15624536cd7cc4c7c81bda6f9968f92a63a2d43fd6a1feb5aac7434eaa4c4fb4a8fb26c557b012a69a83c52a8ba38f749c8151c58cd49aaac334ea9b89843d2a7f0f13e88b329312ab014aaa5860f153a6f33152559371324e9b88d2a47fa38b13c66ac38e8f71ef330458ef1d4066ec385826e93470a727d1a4dc245496a1528b1529b5ec06470d)
(k 7 11 0x669356993581be509242129a4c0c50b4e1eed212206a11034a97b317691d4543352b3504aad66226cd350bb5f31325a04fb0d1e78cd423ccaa98e845cd52d16a8103289b3561bc57b010c334e1684a0224669c3d0121e950ab9181dd564ea3586255a69f9085596b0f0b54093619c7755c4c12e754088f22c9f5ab4df21014bc2d3512a16a48a2a71a1878d348d3349d85a2c47e6a42cee19c9d93aae06f5)))
(br 141
(br 66
(br 134
(br 130
(k 7 12 0xab17254bc4b530c4096278a9c2e9479c8a711d53d1e4213729d87350f655d1de244cd32d52b40964788255e2b9558f111a69a054e2548b5882aaac46a2c50e164e51ac35099c1e2b94e84487751d72f15496226c3baac85952c3509d412af12e94714f2191853b4d029f1477d81ed524da9e26152558fb29d373f0a7558a74d8a92350b45cdd279184fad49fa9da701)
(k 6 9 0x9f08b4fd53235364fc049b8bd7b93e80c2c5496a29c53af4a9909095893330d095089f0a95a8a961cdc34c942c66a11639aa68ea778853af45492369ad6031d))
(br 128
(k 7 11 0x13f54c744a93e29c6992334e7f3d47448cd39fa3553051565094e42d2a4fb342d5251bc4fb24ffaa8495524dc15f6152a727c859313ed528b07353a4a4752598897a2b5f7da6e4629c7da3a9b8987da6c9faaa7da7da6bd)
(k 7 11 0x10904899229e1f3d2e5250a0d1d593267ea15489526ca75ec146685ccd57a0b99aaf6122467f84fc94e25c88b13e9b34d354aaf62a2564893f3f17a2a59295d5c6987324ad34f8a4a836d07d16291a4cf552254b92821cd3f255ed1c27c4fa6e9226e5613f2517a58a566a2841cd3e64a54b990bde0afb)))
(br 102
(k 6 8 0x3dc4761a7c8c940552531ee2a5363e557130234ef5711a64bdd5243486a02f74f9cc5588ec354249d3ec3)
(br 90
(k 6 10 0x187050699872b21701828939a6a18ec342550139880c9d8611d809fe43502a169be4699fe1630d8e91d1a681087698e68d80aa44d4e661886a02a96984d4e6c321a0b2f947602d3939ee9f)
(k 7 10 0x2849f13e80aa46188b55855a448b30d4230d130737bbed621a6898877da445591639a9ac90d3a691b0154845986b11622c516092b4cdf0154c14699861867f5887334d52f986a547c93e939e24749f2261ce4ac954861cd48287330e6a9f0e6849869ac761a9d))))
(br 118
(k 7 11 0x10366aac9d09d8184d895b0d3af18684d607573dc435035d90d4ec9d3eb90f6618c39094323b27818c313669c761a13b271ee4ea6c1d63ad37c89b464f710b2707ba3b0d42b4d3ea1206266f134cfb40c81aa24e850c35a7271338c9212861af74f87d14278974a887da0850d0f03789557613f086399deaefb27e93c4d92a9)
(br 100
(k 5 7 0x27e5d4b43c5527d050a55f2f50f154a742a60224e89aa60acd)
(br 64
(k 7 10 0x12e3fa52a11062ed5615543051033e542f521a26a938554d93eb921a8193ea1202a982b3440e328595244d2b22627e4e1ee9585c34a1a3285a4f0382885c345caa486a7c27cda54d0b86c066a041a7cab271425d8a9cb6030b17680aa5f2b5)
(br 124
(k 6 9 0x699b6022e8f10e669c061a434d317642d866997542950f10ea40d2737a863a9d04fc9d0b34d2a23a9d448c318c154db0b23ad35088097552b5)
(k 7 12 0x10d4e90113578c0c3189bc2cd350c356a54c7495a6e9392725427e92274a13684ec9d2b0310127d724e84dd2b0b50c349c9275da0249d2bac8f127f0142aa4ba16a4e90b50c344e89d93c0c819a6202c39389ca0281c9d37858d29523a85976808a224f031ccd334aa4de0911229f2ea544fb343a8b90ba714fad49584dd2739ac640d2795ae4ea2565d1453e9d0cd123513c5012eaa66b05)))))))))))
(br 122
(br 86
(br 124
(br 100
(k 7 11 0x12d424306269311742626a31824249e4262a9b096c550b938a38b85b899f642c8492580c7c9c9094b92593c4c92c5ec2404b1216c10871e4cd4d926771266d16a162852d67e1f4b596a1242d1744d82639ba3c11f27a19171da84a6c8a90985892c2e2e8f9b89512a5199a830a631a3c4252e3ca6e3e11539cdd272d484cbc50982a0c953989889a4b2f12a254ef5722650e2b3745df6ab)
(br 90
(k 6 11 0xaba5a0ca0c4c4f8f64dd13499da8f11e4dc436a24e94160c4d262768e4c4a1305da6321a9b88f4dcbb0b09bd0d2f988ab25a49a3e028d)
(br 125
(k 7 10 0x96d3489ce481a272f21a255136a9628d1aa43d3751d2f499134bdda9b22a4ae1a2b297087a9aecba2269d3548aa5689c368e26f2110f3b90e4ac3cb568ebb76d0c47c122956ac3d0d48447c4d76435131378789589cbd6335)
(k 7 12 0x31ac447e1647e2ed51630d101478a1a0e1a6a82266376a1c4364e9322e84ac66ea114e29c669da9b25c1f5e63b6868310e58a853a29ced226c109558860942bb76d0e1a1da498ed45d068f8ed11b4189aedab0f14126e8f8a099c55276269910f9b92f89c2481a1e89a9e6a1473722e24f1760c4d262871309ba18f25189b8ef4389b05daab))))
(br 79
(br 125
(k 7 10 0x4251924b0307bc6535339091aa5c9214b9ef19979213dd0d456872313587a2a3dd358c898a54f78692350642ed1064b8e61db218182950639ac5252072f9a84992341d7449a5c909ee588a53b4c92c65e730d558c0e3317)
(br 83
(k 5 10 0xb9354f6485e621ab133632832346099a40d1748d62ab07176ad43b642d3)
(br 143
(k 7 12 0x26491ac5353b4768a320d922d48bb2492a025b24e8ba0ec23b44066b6169a3c2d4d34c96216a69b05da9d23a4bd92768cd206b13b66a908953348f14627a0e2eab041a5d4a45d0958919255dab924a4c9da25cd3848a088f22e838cac606d526a3063a26b1948d620cd8cc5c58c8daa284c1485db0d)
(k 7 11 0x1dab549c93a8c858ed939ee830ed93aac7bb4c3de162e61e3b6422673548ced86a6c304ed8c8ed5a841c5d923dda626441ac4425195abb53a1632316b1d083a190f1eed360bb61a22e831629722e8d2d487a8260bb57226a4693723142418669dd2f190ed45d070f34dab2b))))
(br 74
(br 100
(k 5 7 0x125899f7170ed8f8777d8fb2163ee5f312c62eab0992d60276839ac49796285b062e8f)
(br 118
(k 6 11 0x869f7310d23d9e66ac8498848d0f4de871590a342ad221e647cdcd51a46acac26cfb388c30d1f65d5ab175dc644e61a4ad0da8811f43a9c3481cbe62b5)
(br 106
(k 7 11 0x4b9a68f216698b18ca0c85a322570f40d2e5592169c943c923468bb559a69921aa7121177314193148c42e3e1fd0b58cb52e1e42c66a0e6b14c6172d559314851a29c5d9c44b52e0d2bb418835798455839cd52325aa54bac633171199188d04bcb49d58c642ac8d9a93558d462efb)
(k 7 12 0x3cd173ec4bdf680ae4098c36463ee6a79216ab22e4c501919311e7214066a8d5d886a5669a2e85cc56a991e6608c18b91e45cfb5585592d4b9a72512f909831709745eb260bed72a51177d8fb45e320fb45dee26afb4ec6486a56539f644e2f2d4b8539f62e4a58ba5c4349fbee4679aed1a3ed2f2b23ec8f9ac5d56b1))))
(br 129
(k 7 12 0x4694152ae48c879ae51aa726a4fd178ca4c2d63a768a53b572464fb4790f3eccd1061e52e46c85aabb2867d876c7cfb1db4390890d0ca19f72f3c897b548ca871d03cd0686ed1091549d2e8d54bcf23b58335898d566aac26b2f7d92e1e4cd2321e66b1355b242d53a869132d4a755847aac93a16b54c860aac08f31d052eb95289125e50642972828c9418984caac971327990aedaa44c97bed926d)
(k 6 12 0x3893260cd48b8935a8d360c747b9a621e9b11355cd4899263db4d8201ec8d5dc3e8e26c4d91abb91c8460aa243cfb34c6991b2390c4c4dbde86ed011b0f48ddb215d99ad5)))))
(br 83
(br 121
(br 129
(k 6 11 0x10f0b987a3443d05409055c8a0a756a1730f4158327081588a6a05822c61e28294ad4b930425247974a5254a2a069a8eac63f19)
(br 124
(k 6 9 0x2264e827d42c193c14608c1275870f0fa2273749c9b93b0f60a6c4b493c150f408610bab112b0121e4063e4ae26815aa34848b58a90520ac193890b044092a5653d48582475675acde1ed3)
(k 7 10 0x1825cc3c10650b04d38288c982a50ed5a92750c4c204d5608b13e8b52c51e464589832750c152b2b1a62948d1a6c12c66e3548d2c4c18788d304b18f90547c34e6f0f14a43daa2860ac125a465422bc8b46ac52a1830534c9ac7c5c8a0a76d58fc3d3f21)))
(br 106
(br 79
(k 7 9 0x4850514246b3491838aace622c8541ac448e3223e7d9cc39c8d5643c82a6c45e0b1941b042ae1e7d9e248482c353519a9d469391e29d33632c320a43d3a12748e1a9523e9ca4f211274ad23869f647c1582d3)
(br 124
(k 6 10 0x9587895c3da6c321e43e4e04f4e626834d84ae1b27256206725ae8f13157428408de951f476a167255d6b93c3da6c1)
(br 134
(k 7 11 0xc12c4a134c7d9052564e28c973351d0815092b398c8415139cae51a24e9cae410595a064ec16999c428b14b99a126c19389330e324152144c3592ac346890842a060ab90a620482a149533b05a70f082a26af5c89b21f195888caa32b43d3960869a8434e2634e0ab91058c8854d90569b049ab34ee08546ae420ad340b044dac51683)
(k 7 10 0x34d0923269c3c46448d4269cae2611934d8258cae0a246c12c4c313941582d31232d6c33891a272c169c861e95131878c37d9e230428e5687a064e2546194a89a042c50544d02834744189561c3e3210633516b909587b0d1b17))))
(br 96
(br 105
(k 7 12 0x34ce4618c382a54484ce8e890c3dda24e49e568f82a7c878954f82ab5793a7c27eaf2b04fc9d0213f274284fc9c4fccd2b39040ad685256730f828a6cac5250b0f093a570540ce448646139adc9d232732b82a7dda27a82d5c44d0a3ece63b0d13986a4211f0509f256721034d12a40ce6570d938852d727040cad0a2049527e4f5715621a7da547d40ce61e264ab07d40ce626f9)
(br 77
(k 6 8 0x830fb82a544150241572415569f132588ab43e3a3ec1ed0a9cc3dda55d3910a8312a9f82c3493a3e21b2782855a1455ce61e0954f9edf6f9)
(br 140
(k 6 9 0x43c5362ea503ed034d4361e5344ac3646b10b527d631d14a4a9022044714a40d34da1b63a07b27c81abcac81c753a4749a895a6caca99373ec6f4ace61b05)
(k 7 12 0x2c5130812c4ed4293b0f0d644d174793986c1413f2358855d629f8e83dc3c54e1e8121e9f768a10f289ad70f7c8ab1ec4ebe487a560f6b59ca049ca4a1cc83ab88347a7c275424789f43c37ce61a958291d242ed055907514ec1448e1a2730d87939024e1f531ee730d82a045890d2847b13986a04b182a54558b1474ed87a462ac869ec86d5c419568f82a7cab27))))
(k 7 12 0x47d2ac310d21b053b52a184d37c8ed26eaf9a647d19768a9c4e0b0d117031a6f940ad41024fa75864157220a9f23a7cad64e204828ed66a7c4a93e52895a024fc1502b512ac316a4a90110182ad502a38c93616a9f11e4e89524f0544ca35abe5a725))))
(br 92
(br 106
(br 134
(br 79
(k 6 8 0x4598676d0c545198b9197688cab35791c7c879214695f0ef0f0cf2350876bdd1741848e3e174e28326aa19dd2f2b1431ec67a39052c62e4ac95ca5eefb)
(br 80
(k 6 12 0x45848e872108b1de8681aae3dca68e8324e34c69abc919da9bab8f7246769dc40a4697a1cac8b8c390a330f2663dcd3618f77d8c30ce4bbec8b8293330e1739)
(k 7 11 0x20440a5c3792e469210ce813050669a547b99a414d30c322d1a44da76b117439084151e8560aac34d052872390845a1495609392472112b7d923699d41de8e7b92e3ed9a8340a6c2168ca0d2e25c9b4592905d4b8fb5dd44948bba4c144ba1e5dc652ab1)))
(br 129
(k 7 10 0x24f054644790623c47a7d1a23277508769c48d4bcac43d4a3b542285093b5571311e2128d43c66c653e1873d2343cbb5094b8cd0a09b4eec309133479a0bb5571f08caac103094a51a9ad1cce1db2919b1914a335564fcd62e4244265e8292a8d3b52efb)
(br 139
(k 7 9 0x5ac23446a0cd620d432b10657956232af50c4c12a835790b4b9561214bc653f1f10b22d564f889aac9f5d905142418c34bc66568f12a4093e13eed9489f9289f20c4aca51a25a971165da94668b14aaac58a5e9f9a84b5069712f0f162bb25e9fa8a96a7e32fb)
(k 7 11 0x34c69c3c4d9a646c1460962234cd509da14258a5df7191a6919e69285d94395cb60a13957b4c8fb0e1e34d2d23450d9b05286699070f45c8425e5612f218f893a47430cd236428ca4e2349b466472b82824c8350dda772126184a88366cd5db1f8784692f8c90f21e0da711ae132f9aa5c84bddf69f))))
(br 121
(br 129
(k 6 8 0x9f25c468712352e465427704596b434b84ec14613b4b593a3c1dc831da5ac9d3e2c4a52745aa3446bb52f1f)
(k 7 11 0x4ba47050eb0f2321474ba74cd82cac2948d87c7c294da25cb14e8854682c4814dc159b3708ca85da12ea58084d92e6b1193b89d4ba849392e69a3e0a44c529a6234c39ac3c23c6f12e8b30d3b0590a5448d0b24293c1476c3e8603589d1ae5e90a5e3230ced87cd63e14a46c643b6464bc2416776c8ccd3b9254252e93c16569f))
(br 96
(br 118
(k 6 8 0x3dd354249c93693a6b0521e969257d882a3e4e27e6b1709d2ae6a0839cc164f0311f4f89f9393b0d)
(k 7 12 0x1a6950ee1372f30d2a10f424ee425ef2b3ed3e81903859192168fa0c95a3c4ae9afb8ba9422d4a13ea54092a1164fa944f90b26cd31354a1f72140a565a20414361a0ca15d8833ed5e952861874341895c65f69f2e93522e39a068b069cbcc33aa54419f69f4e86990637a548111661c8427d021333ed36814287da7c4fa1e814ace61b05))
(k 7 12 0x5d5a8b566ca44fa1623220cff2b8ba944f8f14a92b10b5596a81080c9d0b969a69512b5aa7cba0a54d516484f14acac49d069f4e88b0ba9f101559364fa059b05151465424153e177192322ec9f7dd462e12e8bbec93c1606ed))))
(br 77
(br 96
(br 134
(k 7 11 0x4e8fb4aac50b13258cd428532142992c6671d2460e645a7422c6f58a56661628312a9f162bb7dc145ae1e47d0e12b392861ded6839b90543cfba384e60a69cce4ef92468e95723a4296b9ccdc3bd1c829f6f74191f24f233ed3e246fb5db544295e11343d0aab2c8f71dcaf28d061ee3dcf282a153e43c9928576ed)
(br 124
(k 7 10 0x4bc97c4c55c7c3b5564ec3c34c3eb252f89a1e8fa1c6ad1c368fb4a91d44c51d2cfa2c496a54c213d0a1f61f592b10f22793aab3983ea8c1f67693d0aab9ccdc558852549a20a6aaacda2568f9bd3a3e855c4ddb27)
(k 7 10 0x1399ba944dd4a731068510f465024e8a9919999f6812760a0de7dc15aa1f679a5ea51f6b13546a9379693a26e832edf70590a541f6951a67da95023ec93c14509f669a951e20a8e893c150f76c85560f7699f70912795c15aa9f)))
(k 7 12 0x132cd3e428df2af12a3c53e1929f478649da1e27cb264a95518ed25247a7c23d4264be5e620a7da7c42c15d330d91a32829e27da55aabb109325f22543989591a7d324150913712448d2e714584ac8d332113720b3326f094088accc9bc2592f97984ea5c25d3a66c144ae0a465f69512382a129f2469584ae0a85897919d51648d3e1fc8b2ec25b2395976974ac35aab1))
(br 96
(br 134
(k 7 11 0x49c9c8ff1d42c49ea28ca7220c9f4e4bb4a9394294311e42ce4a30528e4b539859a60de82a0c49a3c9cc4e4ef90429ee9f21c27d0a7fa1841a1ef91069f938c32af1d24ef927da6ed2569c88f459034e4879a685123a1abcee34c918d349cad0f4a8579dc8b1f442cd32ea5485418711a683106852553ed5)
(br 124
(k 6 9 0xd51da8f1924dddaab076aae1e156ed899fc47d13439254b5138b823cde2ad924709daca1e6f0b216878ab89b4c44c41a8d3a44daa11376a0d562746d13a36a4cc906389bb51f27)
(k 7 12 0x1053dd4520ad51924648ca3c9d82891b4d13415196aa542acf3528558a5479b49d82a3a21421f4349d569f7692d2751d3b430c8ba1a4f0544dab211f68997606d47a94d510647a271d13e4ab243252abb8c851cdc324da294c94aa3d13858479926ac4e4f1710b528a582a3a49dda1274990e51c14ed4e876c7c82a32fb11e464ef135584152b2742c4ea424ac65ab03)))
(br 106
(k 7 13 0x45c34e1e14b69c2df2286af34e1a8ba0e6e464d340c86a0a8b88cc150d3babe5645c770d34ba94958974fa168b9f234c9ba8f390f62427718e869786abe3e2868527469a95f6c31f68994625d030978cc5d064ac79cdcfb1214352e42dee0fa52c650b8ba0d1622e83232fb0f145aac4ac3fc5d06af4a845a3c3de8645e328321e3de1a3f8978cbed3eb1)
(br 121
(br 71
(k 7 10 0xbb27e13eb12d63e872563e56a44c9558881c2d1934e3e972064f853324ed2652a58876a54252b0c167e4ec0c3191d274a9cb4aa69be56b270b18c861aecb1908c32170904aa8caa13a96a5c8785840a1d092b31d69ad5f337)
(k 7 11 0x25412a38a5e071f0ed909f3132262c63244c8b1dcb19084392eb57ccdc4186725c9f0a0c7d070327e20e5a21c25e6e838593769be56a44c33a4e174cd4b895a5e6e835888f91f7ca564ba0c7c91544ea67757a047c90305d41be56a28c9082ea5df281a0d629d))
(br 81
(k 7 11 0x9bbe4952068e962f126f0d272325175789ca02b52bcce811624750d2756a4e4b1272af40892aec9797680899414f99cad44e502af4ac4c4a51734c8bc2d2a7c88b9ec93be50b4092140c5d96b0d116ab15e14d416170d40c69be56a819ca0c588769a71d4056a2c480b0c92882c2d030ce969a6f99ca02b54084048340ad49bac51645c7ca2e76aec85a0a76819e72817cad48bb0d2a8f)
(br 76
(k 7 10 0x76a5521177033e4579767f11d3e56a27c8b9f2955dc9c23d86898b52ecab23c2826755b360652d137cc2c30d2a9082965d47a26b52adf2d324e11e9f8589f6989f58890d0c89c2cd35790f15e8d2070b242d3618fb1866499a8f1861fc8d819f230c89a06c9859dd572f)
(k 7 11 0x45a544fb3422cd34abe44a833c2cd3429176689742cd352b0c8189523a41c0c7da569f2e83ed3f032332b33424f034fc150246485a331724e85c0d4a4b49d1265510e80c2c44c8ea27272eb4df2b5075369da0bb0b10b2e9b5f2174c93b4cd4f842cbb0512742cba42e5af93241ecfe45e323e49f93bb52abb))))))))))
(br 125
(br 86
(br 124
(br 154
(br 102
(k 7 11 0x770d53c92263077559263a9116a9c423c930713baae228687724e375b04b8eeab1e4e24456a0e2ab2631b64a5425e930c938aac2751b49d1cee0e27925e9d4bc4c4bd1b325362a29fa366d0a2389dd5649cdc548e2a7)
(br 88
(k 4 5 0x1372ad844292e46e6221d3729e130d)
(br 100
(k 5 8 0x12f4fd0955c26284a1e4a9d0aa13138a56aeab28e2629544d2543c6c486128d91b89a2b37)
(k 7 11 0x24d2a7107149d1c0e29544e1a1c4936a8951e556770f2578ff12ad548a5c47eae2634386892a6240e3f570e28891144d2298d0c89a2248a1298cbdaa145112448fa5f0155d1e87143878878d925a590f40e5e2a224c8f29e7e29e36a912e6389897a1d132544f9e446e62a98884348f3fd0e2ac9f3c98c39aa489913869fe226939b95602b5))))
(br 84
(k 7 11 0x1269514e49a2e51e2688b545aa42ed0d54393e5789bc4c4d926cd8dc542bc88a5449b365619b398d8a721c5aa54cd142444935ac4e630d0818ed326268f2062841b50eb589b567e578af4e89fa8f138d8851cc43aec51d3764a6e8725)
(br 77
(br 161
(k 7 14 0x24b1b04f142778987b13d062987925cc70d22a89b54194794382161a65274ab3554e4b515878d59783c92546c66cb4cb0d274d5a3c4448843954795d9110ef1348497c9582ed06acb62225d3912b2d868ed4b6361632d8abfc4850e21e9bc85da23689a149b9ce4a236851fc4ccee9b9e62ac9)
(k 7 10 0x11376a1a6a91b8acdc4a8ed222d5436264188f1db2f0ed4299b1b31a1c4ae1a6aa2a44ca99ce36a70ab24b37222d5b1884cbd1b1154968f7349839c9496c3c66c6c8da6f15a9890bb49cb551525e23673a3c96276d11346d1166897c4c4beab117681552d4ace51128e9ba7266c6e1a4344194e38c45ab51))
(br 70
(k 6 8 0x11b3fc6091b80ad48b943898738d82add642ed0b14a9135a91baf8b10ab2b2b31b26313a1c3429d633395e44e3619337237470c62c65a8dbfe87151135a843a273121219d09989c489a4576d5)
(k 7 11 0x89898c4d1b76a1b5504b52eb186a5497a2ed51aa335563b5764852d4bcff4b88310d41a5c5890e6aaee8e22a831926691558aae6e3b41fea3a16630d05d92e53cae1b55262d509f226ab6081dd2aab6493f35488a5eab5dc941dd565d8ab3fcce2c34d5646acad213c83da9cab8dc54e343)))))
(br 134
(br 136
(br 88
(k 6 9 0x3ab4d2ebd1363de3248eaa14e7142a6a25c796a8f745c42a9da69f0ab25ce21ee4c436ae65a97194fe12e650fe5d831d1d2f2d4d89d25cf712e690f74bae63295)
(br 106
(k 6 9 0x43d649984f9e5062a54e2ed2b3d0a957d0e2a54e11f3f8b87f126a927e3ba6e8f131334b8a934d7213ed3126a95abdc25c93126713b838cd52a25c9354936cd)
(br 79
(k 6 10 0x4da2f450971ce6a4dae417a43d0d0a4d9a75912b48ece136c10d2b553a8e4d4d38bcf429d36548a769c84a181c56b333d97a27e3c93b47ccda6f7)
(k 7 13 0x13666aac75264558631767f26cea26d32951a654825d2ab94d8971ee6684cd6a934ac649b34c10e935aaa6ee6919a26c850a78ca6a69ad44c8e2cd3b81a4c12e438a5c514d238b36ef191733512e60a6d2a2e44fced53ad552152af29c399521ee6534d0a9b1365491769a5d7a7b))))
(br 118
(k 7 12 0x43ad51904aa9c972b29f5a895234d55d91b4945493ef75cd445a9aa92a32a111722ef744c89aee8a45cf79284693ef79cb048d834e2f1546d2a22e9f143a3a2e830e2608c14f8795ea9c1aabb0d2b538a567a1ab17077a1d1e26071a99aab508d5aa5420e568d9354662e45da69f7bcc42a44bb4d7a08d8dcde46305ff21)
(br 127
(k 7 10 0x4c49e88aa7295acc040bb80a54cd9aa644fd154b426c8d2a50ea9cc686bd047a7f311a759a19434d44bb4e7214e4bd0d7ab1038ab28727e969a695988cd50850e5a7f27f1904bcb52a9b13b4dd174bb4d62d5)
(br 139
(k 6 9 0x2621ed9a545312e51b3509f24da62a424d525d9c45db06a2bd1a648e323dccda88cd1ee898ab2659b319ab5412339a352a51d236a8d548e322b29f2629cab297698cd0f28d919234d39cae66ab1)
(k 7 12 0x1014dc2551a2557620298a54406871323698b366a99042994974d843a6c34a5ea6079a1d1d3e55ca384995e779b84aa4d4e43c6c969459883ac4c4ca5545a88579c4a8cdc87aca434346af412b31565154dc2ed0e53cfe8626e8709b39a9e36b10cd2b219d9a95a8942227479887f29c3ca5d62d5)))))
(br 118
(br 94
(k 7 10 0x215171a6a9a0634e2e7304bc4ea20a95392f13a0ae41cc854d8875491369c6ca1925698b92271ba0c54979ee12e49b4e2e1cc25ce6d30a0a6ce74321f2f9b9fe1cc5392532536850ee21d92a98dc84548f74d84993f17698651264853ed38d8a926d7311)
(br 84
(k 7 12 0x1a62894240d1345d935115e21e0614e4bc0c53cfe2741081c4e831525e8992a3fcd54394e2e5ee122953de560af4bae4919a891172af8bc64579a62768f01c6673f43b54b95ac444395e26c731ee8f10e7ba6f430d39ba332f27aa2c6c3b9414bd0e0e69327c8f8bc959321)
(br 74
(k 7 12 0x7132993510428e669c5d036492b28f031a7178acc43de9a46cd51566ac5c26c9729cf7958bb8bcc4e2092d4d571748c648d9aa13a975c8535726a94b4ec662e1fe071109b978f226f434bd1a1a63209b3f91740d3b311366989f26e9b3f9059321)
(k 7 11 0x79495115444be8a92a87210d53264a32643351ee3de220f7698e23dd731116a08395bdd7319ae9112233d4bcf724a24c738c8a7495a717097ae62292c0cb24c498c6525038c665eb99a8f71a7170a53ca9d2507334e6a21cf745d0626a8c9a71792b26429f))))
(br 136
(br 94
(k 7 12 0x90a6c8bb4c818d38b9ec54841c5da634cf738a7c4392e4a8d3928d338cbc1ee9b27ca7126a9077498954f94e739aa2b1b0974d89769bfc538a723e14ece979a844cf67ba5d5210aa73dc318f6974d8979ee931154d6762434108990cbe4a9769ae45d82550e49aec8f89587a5e979a8f725d521c4912a45c8da3aa127ba5d3622e831ee9b24c1e50655495ced724bcf792a5da6d5)
(br 84
(k 7 12 0xb91215cabc90b4d1b22e698999ec9f1a421d6a991a621e7e8bb251e15e5d45c4fe8a874e824da6af07b2ea9c2e85d6987b57a5c4fd264fbdd73250934b87b25c1b4f64ca3c45e3643a4d6a0ee9d135368d28f13a43a6d92cd14e4b9760f7334f68f24c44c5dccce236a060e33324a6d9fa1d6ad5)
(br 79
(br 106
(k 6 9 0x2320f32f9aa5c4662e0f33d8184a8e2971ee4ea0c41972799a853907170794194f3569ac41e6323dc796983dd061ec39a9d0e711e66ab5)
(k 7 10 0x14b2124bd733534c849a6479170799ecd426cf229cab2155a361633515e29cf3215cc548194334e423049aad4d34784ab2441d0c7b8ba45d034ac6464cd4979eed34e90325e7bcd445d93215581fcbb5d0972d4bb35020e97198b9354ba54539434bc8448e3226d4390bdd7325))
(br 74
(br 106
(k 6 7 0x2745d89d4b98c4ea6c71055c4c5d972839a88328a71276331712e3f84bd54651e66a1564b9c4872763303)
(k 7 11 0x4ac25cf7771572f2c45d8973d9450af2e4ca64c965e589fc297652c5fe3344bae64a51452a5aa2b342ca97258b93f27455a8a5c9eca2925514f6cd81c640a592a5d728d9fe2bc64b3439aca7b8973de5f2590a6c2ecfe4d956294c93181cd3a2d4972eae4a28ab66b24f61924849d5cc945a84c9c55607715ce2ab64b365e46d6335))
(k 7 9 0x5448f16a648ba66a74496424be6a164978f73566aaca1a3244ccd9ab544c8d24e88987197c94584ce0e32f3b94ecd5588ba3ca725d1514a978972c2a73d963355c8336a3251252e65e24c5da1e26232975888f0e29366cd5aa6d)))))
(br 138
(k 7 10 0x58ae52126a90a7c558b15c9356ac0c2e55e8d9aaa928650d725653d4d63626b416aaf464ac62355e69843a3466b5464c855225b0128650ceb3103cd0d1b9888d80cd5215ebfc25ab1b08b0ac49ba7a66d04b1cc5aa2c4cd8d8af1924a89aa4d9b1b548bd1e45e973210d54fac4496424951b98a55a717)
(k 7 11 0x9ac949784c4e2928975ccbc3990669a46b19ab549a92f12597cd5ab031a6928b946d253fe6a0ff1ef23a6a445892d495229b24a44c971948d98cd44993e123254bb4daabd0a964a5a2a64a2064faac5493eb99a825c3babe5e09b25e5f0939cd49289f2342152d4bcbe6ab90a94fe4b1b5e864b35352a4306a626e8612e95698959aaf5ff01))))))
(br 92
(br 106
(br 134
(br 77
(k 6 10 0x20a5899b3f25c444c1829626680f2819192b3da0d2f47123162473a8bd1b5134144c646cd0975898295418a8a045450258982955dcdc29a268da5625669ce60a27e522868327e22f7)
(br 140
(k 5 7 0x9ad344a67e29e6622e6f9cc144a8a72d8a922ce2cd13e13f38a2d4e07141bfc41c3d2eb1)
(k 7 13 0x34c2a5261eea9559d422d561c494a2ed34ba0c4092a54aec34d4220c409c4d34b9520e29726b174f9049a91a11a9555826288aacde7522ebb5484f2a5053354e4d53e8909f25d620304ed41bdd3e22c428694598283538793dd2f43388a1273051394f92ef746858a9c4d562970b14ba55a629c9707149bdd532b)))
(br 140
(k 6 10 0x25443c52d3338cbd3e47d2f2a466a9a959590f81a5c9aa0a54a9c22d357689f23445b34ed3889f13e40cbc97a969512acd2724f92a2ec698873940c169b17)
(br 130
(k 7 10 0x4b9f47ba6c49a4640a344b5114d9a69512b22d4f1709f205555b51b0309f4692b6984450a29d164ad2e8327c4b8717ba4536bd24624495a2f41b687b9164d92e9127d7a24c9b2364e6aa4ce4a26c65a4a444794e4bcad9aa9)
(br 136
(k 7 11 0x29c4299a9b00fe9b23cdb257baa44bd3e2249b9699a10687a5c44a9c4b8f29f5ecd417a66cd4ce1c492c3c26a6d3b4e32f4bc0c4f8e22c4cd12d4498c5e99a719a832d3c7bd84b091325548489069769c5c4f9362f52e2a43ca7c9b1366982ed74ed38a5e5e25a34d7a975882a5db554a838a5ca712ea90634ba6d9b2b)
(k 7 10 0x4a9532b44c8992b47d2f0325e7b92a9a9495b5531722ea18a72544aa7e6a4d96122f5119a899ef4111b3de56a154c9445e8245cbdb08ed40cbd899032f424c9b29e364ad16a966935053b099a25da71740c4b87524536bd58c547ba5e11b36ac42566b4bcbe6a4bc4bcd45853597a3606234d309158829c8d2f7ba6d7b09)))))
(br 96
(br 118
(k 5 7 0x26e0aa720af728a5aa4b171164f8fe4a5314e51a2724ec15370d21a92a0a45d0d2529cc151b03)
(k 7 11 0xa693a69c4434e2f2d09b898af26c95a7c27d6a817b8b50f78c9369588c3429e1a2bcbb1566712245d065f46869c348b8d342a069d0ce273198ba35164649b2d48ca748685b52650d072b2570d7ba2e8d4f937186f72723de4243521a1a3420e2ed309cbde421772b15e4fbdca59762cf450df4f9cc5e9a2072b27d3b1908695c1250615d768d9b83c89f434e68d7ba6d2b05))
(br 136
(br 71
(k 7 11 0x19a4154a4ec0c8ca544e99a13a66a2e424ce1a1a68b1a6a913a54a5497d5e56152ed81a5c45a064f93f13f0d19b038c8ed20a22d9b1934c8289366aa656a719a768d3908699a4b127e1af713a4a841987631765321a8920a27d2613a9561cae6a5044fad44f97695bc5521633914b5aa7c5a92ac320a2a59a1ecc327d6a7120a24cc395a763317)
(br 66
(k 7 13 0x13a1628b1168138a5c4097aa71760bda389555e56256f120e2e9d4986692a6721a14d9b175590d3347942441a74448e28b10129a5644af52e2c54f3509d4589729e1a13a932023291295a5d7ad316d4950d78855c150d7b8bd11295c154ea904acad3a6687b1a61a27e1ee8e832544844e9a7354bcbd7a9b)
(br 83
(k 6 8 0x22428f3581cac4e96a44a7c27d3a22c89a0482a7d6a22d9b19095af49d8285acac87a026566aa46692b5e93e9b)
(k 7 10 0x5e8955584abc4cd40d3a1e2894f99c11966a448ca555622c8ca5492a1a95aa5260fe9344ca917a4eb4d5e3b45aaa44e97a5acd5194fc5c40c834a8cd2f4b522e80d3ca62067134c54c3d0132859d3a9519a336867112a4e9fc254cd2bc9d29aa65609f82a74cd09f4e95244c5d40ad443cc320e9a08f0f27c58a0d3a958c921434246cebd07fcb49d4a90d5ecad3697))))
(br 141
(k 7 11 0x10d1db3711613f80c15524153e19a54a4cc334e56a709513958c34498e69f19a4049f86aa60a254414c649aa50d76bdc12af1769391153c5872b9a84fa4d531722a22c4ac9ba68a12c53a9512b46aa60a404202a79090305668286722847bc86563dcab1ee9b29e0305868238d3529173dd529326c868ff4160295a9d7a85)
(k 7 12 0xb52941ef2b4656a52ca44a9524f845c64d313aa953881a56979786695386a2c950d2a99b886a2c4a86954cfc12a5498cd3529272b1521f49d8ca7dee09fb1cd46693b198bc1444ccd53a3e25697979054366e4ac78cd42a2a13c656a920a66a27198b91723254cac95a1a4e4a98ba7deeed)))))
(br 80
(br 106
(br 88
(k 6 11 0x34e2f2d02e8fa9f8ba071525620c9f3f937050534fa66a2d4e25e061a72b43c52a0c9ea5a9f8bc64428f228e9f43c53cad164b89f3f8cd21ca725e3213f59103173fda61fc8b25d370d)
(br 90
(k 7 10 0x1053b44bc0c2627741a1e29e5627aa721c771daf74fc3420cf14087721c43d3a978189cc1449b361a3b482c0d0d1060f34d318ed38c5d3f1912f3ddda102a713176a7e2e2529310e8b0a78ba04439297ba7e1a4548ac344950e8bd2d2f103137cb4c12643bc61e455054f92344c2ac1440926f728e3fd29879313aa1e1a10f0d13e41515da43d9aa9)
(br 96
(k 5 6 0x1a71740c8ca2e46607050ee8b92527a89b4d4ef909f828a19de260aa4da7dee27d1934d4f0d)
(k 7 11 0x414f92367b92f0d1e245d038aa0a4c61a8d09540d3a2547929d2f1921a21e8bcf5f213d87be51910b0d4a91752b4c10e9d92842c3c1bcf187c95da09d4a61f3d7c93d25666bb6321da873362a2448da7c8ca349d24a95b360a1ef3110f3913f5392f2b10e2528712a9e99aa7afc3c8290e7b8829da878da7e1aa9))))
(br 96
(br 118
(k 6 8 0xd309b42c8413721828d38ba7c82a4a2268bc151b0321e8ba262167a92be44693629e56186851f61e2d4909ee854f89b0899de8a82a35770d)
(k 7 11 0x464a590945d1392be42352a083286bb4aa365211a69a5426e8f137cc349e93a27e1a1b50d13ea5274fe40c9f4344fa4211e9f36a944a4ff2e89f8688baed92951929d8c936255033e425577170f78d9f24dc2790af790c041772140cee255ee4e62f191474193e5797620c9f22e9b891d14eebb2ac351b05))
(br 76
(k 6 10 0x26cd330c24b1522e4544be2f4b7ccb5a6b522acd0d35a845e567f2349b5d8c927e362bc0cf2b3f936bb92bb44a99a5a9621f2bb2c4fe469370d)
(br 71
(k 7 12 0x12a9ec148b9eeed33442a2e8a8a52748582882b259ab119a435da0ee31a14cd8289d46876a550d8c9a6c30c3829da14e7b93a66c144abb50d8c8808934fc144fbb552256ed2029cbe5a6b514a13f177699a13f053e42e9f24fbb445d02cd5d854a3252ca46687b14a9f8c84f8aa5d33553050da2e92f25e5d69be56a3b44b99b0509f2560a76a5e335058bc644ddf276b4d8725)
(k 6 10 0x14eb109f548b13e4456527c93176a7da6b50ee4344550d3b5a6f90ed4167a3baa50e4147bbb4549a6774f84fbb5052344f5da82aa476b4d4ec3)))))
(br 96
(br 105
(k 7 11 0x45c80a4af922e13944d179ea55f2d509d92a024a90112a4ec95f213e1bca54ac944ac65019f8953549d4641c6ae354ce224958dcf62f05089be49f92882c5c92c8512ed2227c8b51024fa2685769136a8b5274958aa4052b34a1451656224c0a1673178289f0def93544e6527ca052a22c4f916d5255630d)
(br 140
(k 6 9 0x8b8a5818954fc44b109c93e95889112474d21e9558c340e32b4085893e6d528a2d350d21a30e56ff0de95c5d2a14b030c381cad3b0520a4a844d06810de958b826cfab109c99d0f37a561ad5)
(br 77
(k 7 10 0x1f29d0f63e5224fa02950958291350c957cb5427e4228f137cbb488a0a4961e4f8ed3e498c444fe272513f4de4b0541890c6d113e4ff1812966e485ff0580af448487c4c27d0f429e5da44cb10e6589949088389a157a28f13106458e6b16a8948f4878f98099427e52889f2794a90127d3917a4e90a69042af5064fd160b0d)
(k 7 11 0x418f232be4d51131e4b13fd7a2d44faf49f8ca55656b1948957c8772244fe473d1072b6ac34988419442f626659283ca1444c4c4c56a13f3142cf61aed095919034e68e2473f1f3479288d9febd80841c4cff08195db44193e30c8395d161b05))))
(br 106
(br 94
(k 7 14 0x654aa14b53341314a99d5746d0a4fd0f4ad9b0d16b1521e19d1b95bc41cc8b8789d1114559a82a2d07431f28a9e233422de29512684a266222c3888721f1398a149786a344361e11a38c34894faa4668854a8cd22c82a1288a24829054459b2511642c350648d1b47c4a91654cfd3e9b)
(br 88
(k 7 10 0x69a7c4b67a1a73d7893d11669cae0a950d34b8714592a21ecd5487110f45d3f38ad491aa445ce2d34fc6422e7a0d2839592b5492313b42543879cc25d0219b3f45a0e3220c9f4d88b13f2333b45a0c1f67e9f0e6348fa94c3da70d)
(br 97
(k 7 11 0xf94ea1d051f2cd0f94450daa8ca8291a25c95a763227d0f245a69523254448b4c4f88cd7cf187a1e7a0719fa7c92a460a21a8c9130f0898da7e916693113d1a68dc366288c3c43e7a76a224fe0a1114167a6f8da452aa9)
(k 7 12 0x3e48b9f2d32a4958415111a7171e3359ea7c419a72b929c44690569841b3489a0ad37c90f54a2427d52205a61033d11a7726288a262627c389dc41a243e8712a4d334cae0a4f46513e41869a7c839e9c44250689438770933b913352a59b0d0c233512388d34ad0f408712049cc144ad0f38b361a0499a6879e9358987b24d9b0f5487109fdc49ac3ce33d05940923389238bc153f19))))
(br 136
(br 94
(k 7 12 0xcd869128340495a0377106b11064988dcf4e69f10540cf14e89520d2b2250d07933a369f428834ad9ac30879e53e2c49f4588d93e732033f23678c3cf62bc7313e796184299b0d2aa80a4a650819ed3a2753f3d04ecee0621466a75db2b10a8941d0c224f64c5258783d88d9cce2b54f90380aa47c93e0ed42a0c9f4c84ba544bc044fe1a8327cf69b)
(br 90
(k 7 12 0x40e020d681419ec1173d4ae1ab10da4ea1a28f039e846e7a732570f20641cfe869f2065889347d172768bc0d3e24c899071712a668669dd070d19a19a3e9b48141c0c0691567e87c0ce2414b13ea7cf7190ed334f64983ea8a1767a86881a8a5d669ee02116464459178dcf4e671116399f53ea91459e9da51476a8a3e88934cfe1a05b9fa7d1ed3)
(k 7 11 0x32a55da4fd438284c9dc956689f0f6952941cc971e4809228f4ab36324348bc141133d4653ea5698ff4fc80c3421d3e82a7487886b4d0aed27e4cb3552c303889f12245a3e329582a1a256549370d1162568f54c659ab1)))
(br 141
(br 76
(k 6 8 0x4344dac41db252564dc361e4f891a6c4a90a8d24a89aa602bd10f5e879234c34a83b8c395cd4a926e1acd)
(br 66
(k 7 10 0x414a504acd5f246b3448490c341ce1e21de33d7689182aa476902349054f87cc051a3b5310ed9ebc427f4582c055221aed10e8109f7690d3b5f331405a6b5095a7b054a89f1a72b86ac415238bb49549867618490b6c303c67a71a39cd3e4d5251f30d08990a4a4f52186bb61e414f91364162654ce6690ca4da5602bd)
(k 6 10 0x78a7423476c652acd0548e69582a1a0e6a966ac41ec46952930a9205da829f2d3958d31a73f45d3e0a93367f0511a69be602b5)))
(k 6 9 0x52878cd4a966b0c44a563288321e809968619552242ed10a8327d014daf466905294cd9a89d19b178c89f255a65489f095959194fca48b93ea508ca06560e3174f869cfe030520269be56a8f))))))))
(br 92
(br 137
(br 94
(br 83
(k 6 12 0x8d8088d87c1420cb109b1274e8f27141a027b82c44768a94b91aad01ed1b0f0afa1a0e0ad516246846cd43cc5449682ed87825caf95d9d25085496830f49e0af3)
(br 75
(k 7 10 0x12f2c486c2c20d3a26e130522e22e539aa1a4bd0b92b4c809a62a44daaa910fb0124e8ba0e0a7b12322b41808454a5a094940491cc66b2f84884a1ad32123ecb469c96224951176ab48aa4a2350b09b9791a2361f358483cd048aa4b0f76888bb48793b25029d9e6a5252585c260af3)
(k 7 10 0x82aa46a9e683079a7446ab66a3546aa3552771261aa415e67745d060ee8bab44a87742522d569abc356121daad15e4961276bce1e49c93a0c851da12542d9e120e35537bcc1233749cded5828929256ac1488bdc4450a1ef115683bd1cf76ac25a69b)))
(br 84
(br 106
(k 7 10 0xb540c6688f6987ba4c8f5ac44508b545d1a0ee9323c9b66c1448d4269847926a130823da6f73789ca230534e2e0ee931a67ba3d6b0d08f5a95679894a22a0a4c9b2adeeed11a234cd4890d879053b5e6a7)
(br 121
(k 6 9 0x4ac95a7eb545488b342355e27e88c943b91f411113da9d3a24e8f1dc23d2537a6c9766c14496824b8a723d6a469111dc50a6c50a9c88a5c50a4a5049b8cbde56283054467eed)
(k 7 12 0x232ed1a63349da0c1423c2030d429dc2841ee930f429018689acad9aa7828a0c149176c6c2ac9b29e0a3b44992e53ad43e89516a75868912ec7576886a4c9721a9b6693b053d855bb45dad4808d3244bb92c148c8a0a056a24495a7f0182b351f1120685a1a1ef2534c4792e49ad62223425c8f88ad5daad)))
(br 74
(br 118
(k 5 8 0x4e90d4dc143de564151992905466228f23248e4a8191988ab4579564da06d516a4e9363dd2ef3)
(br 130
(k 7 11 0x2bcd323688ccc2bc9779a222bd821ec8d47ad434cfa96897223274ec942adaa8898244488a5d3b03023e72b1406362849593669ac5aa4d49a9374711e0de9b3d89b2287b4ad3b27888419a72508d57ad5830d13a58c9d3d8ab21625e29d75a6af6a820d42bb106af6089d18227623354645857648c2d1f17)
(k 6 8 0x1252d5e7150ad22ec14696211ac194c348591769b544ae4a8b8f745c86a2e9796825d3b0313b178c92d2041e6934ec9d191023dc2d6b11)))
(br 129
(k 7 12 0x3a8daed2ce1564ecd62e19b1750d1928238c9d03051412a25066b0f76ab48692514eb51263b83da832553c3dda2ac13b194990d286ed26a8d559dc8ca864647140a9e0ac119a49dda1564b9b455b36323b4cd15612e53a766a8c9de0a2329323213a569ed198b87b93a3c2763213a7b36902a715a2b53a975ac443b83bc3c8352876c9c774989aa3267076c9e828ca3c5a87176846d050f9a9178c9dd56d5)
(br 134
(k 7 11 0x10508f1014ad0aa782c6c969a61564b936cd828829a67b42d6b1111a2bc87a5669a9d6ac126a13941abd424144e61eb528487a3495a1ed3539231273794f0534d36d514346cc1468c19481ed4280c6c4d4d35a8a127287ad51ac18281c6a2ad0b52ac7b2366aa1b05da4b485ad44d44ea6cf70515a23d6ad38885093653c145a95624c8d87cd45593615f3950c2c2b45aa128d285562248d539094db4daa77)
(k 5 8 0x26a8ca170520a415dac10fa478829ec8f5a92711f19768ab66c440ed41a855e34c69c154ed5))))))
(br 134
(br 106
(br 83
(k 7 13 0x1168d0e29721e54d639ca86a111a918548ee8d12641c64205421077f46845c651e6b7fc845093625c36a2e3269ac4a1923465164989fd0d1941b342668193899d6e326994346517286466ab234195f45c4fe87231525a88960c9d3e50c8928694cf61e15f49e4288a4cc31368310a12e41d0ce220cc324e9346897215377124e4db049993e25c8bce4cd41c64215624988d24cee485521173f40b4e5705)
(br 77
(k 7 12 0x26f4720c82aec2534782cac8591196911698bd1373dd06950d390947889d41ccea4866e256566f82c94216461d44849733646839b8576434346e8e1a6751623b92e837f8831fe888444ffa1a0e172d06f3a93e0f27527e860c685d0d0705256d37ba2c46e46102977f93706d7fa46975892b3fdef090f24a83aa85eeed)
(br 71
(k 7 12 0x1c50b0ad4bbfc2b52e13f05559a727105419a6f702b4c6977fa1630c2d8debb206ab0bb8ba0c1628116295419035d9212c55a978c8ad69c7c4d48d4b88ba0c66a42978c899c9c509173dd526f22e7ba0c889195095258a5e0a4142a52682bdda72b0851fd423dd566988b45c4d5fe69cf47fa2f19418b124e8c9fe7ba8490aa65612aab0ab22e834aac482aa57619a7bcc52112e3fac55b37)
(br 65
(br 155
(k 7 11 0x1fcd32bd2a471a6b1a46859dc85bdc2c63269a5c4a942216952b869a84ee4d50934d2f6b0cd233053b8ff4a43bb4d0b7b90542484ac52f5720a24a76956771db191daad4a8ff3b4929da5598677508812c52f43)
(k 7 10 0x1174b41e61e5a8579dc3b5ee9f20a97a19c44aa424860a10b437ba3455cee4e4bb8b8a6c5c45d62849c52f1920a12f058b8937bb4c50845e32bb0d3464ceaf4a89aa32669dd174f84261e7125b0b0719e99a90891a770958c6461a2e84b4d2f1f))
(k 7 11 0x1423c92343d375a85aaa4829303ca4e1e91a7c3188d22c9591abc849521bd098c93d222cd9a881a474f494c3a1a5c105262b52e212972555ed3076c3d234f884c8c4263291c0c56b4d2e2544aaac87a469f0edac83cc0e7a66869c24c390a5cef1f)))))
(br 86
(br 88
(k 5 9 0x559434b93e4d5113fd1e4dccd090bb25c9f445064dc4ac651f1704b91b2317aff8a90aa7)
(k 7 11 0x202a745c7f93e35ad412342d37aba87015aa5450d217f92524b4385a1e13e7907953a3492a123ca429791892a2e9524c4960242642971097fa6da6bd0958b9ee26b033354e12b1905d2f52b2d4b86693ea7558f769866a4c9f19aa747c4f91e7b9d56b1108d11a5e93e792a850cc1469e56a2325acc5114a8b516a27d830f09b88c65eeed))
(br 96
(br 130
(k 7 11 0x8d27443e6a9f0bb46abc18695236da0ab2bd6a45a36ae234768856188546a8461a745a93a46830a06779aa7e568301072b40a7d6a2849f4688d4a92b2569f4ea3c878839293a12341a2d1a11739275da9b0d310f3d86969a2c1a72b07134e730fa9a048c822cd51938a7d6a22c41a7d3aa7)
(k 6 12 0x6996a9513e4d9179ea3411a6b5a92a08161a564221e69841cdc1bd0669cac9b46a544189f95ad5ef2912a254f75ac44468a727c5393e469ad6a43c93ad5eeed))
(br 136
(br 71
(br 105
(k 3 3 0x1872b1eeb5)
(k 7 11 0xa1b342c50b1632b4aa5c30e4e85ad44e99a1770b176970b14e845ac4f785a0d2a12a7ba04755ac649090b1069f1a49989741897a19ec25cf64fcad2a0ab3a9ec6926a939369f6688514f93a2e25e569558bc44188bcf5194f8c324f0313f332024fa6e9e13eb51165d8f65892761a5c939feab1fe27dee18658a549f4664e83a1827d2727069499866f24e24e9d8b88122d4e830c61e49d3d96261a5e5705))
(br 61
(k 7 13 0x6f07113aa9828cd8ca5c5a8095b3cd52e6313a2752e7182838d1c4ac5d277884b92725d3b052c4cd8ca0c25632097319a6770b54f8b13b53a2acbb04131a5d2a8378c7c24e8347c41d0c54cade21024fc9ca90ee20d134303ca0ce254cae0a2d44ac9f5a89f4ec144fb3632a70f1416563c4969a64ec164a0bd42bc42159a4ec154e24e9509d93c15da9b)
(k 6 10 0xb114e792d4589eed31262c4774b834a2d3649d4334c49c9ba78b1a1a0d011364998626d0669cad4f050ee17a834b93634c58a0d4e29c45d0653ac41dd2e53b0e56f1)))
(br 141
(br 71
(k 7 12 0x3dc78c5c16a957888bbc5633508b539a614c630f1349212848bbc51a9316a37b0cd3958a716a5396ca1aad3e34ca709f2da17273dc57d1a859873780c142d43491a4fa55e27b83f9173929a4fa842548b9c92b4fbc60aed)
(k 6 10 0x559dc11abd918919dca38753bccc69942558813bc960a9b1e243c33646f15e90f4ad6249d4f50ca1a9e8d34c3c67a2347b4dc3c99846bc5261bd863c5a72b0695493627b23256a7a4d1a69c060aa7))
(k 6 14 0x2d47bca41a5e2ed09d858f713908334d265dcdf2b4a93e40c9d0b90813b354fc9c95c5de213e409571ecd30de4b9a72b4ac9c9bc2e0305))))))
(br 94
(br 86
(k 6 10 0x95035cd61253a342bca592884c5485884cdd1f31c96464242466b958a7b389ba192f8fa965a9710b4a926494848a0c25e688cad1f4b8919ef3f0d67bc2536d3)
(k 7 11 0x4d9070f136a189720e570534c4b8d325f0546d0912e8290569c95360cd46c8d11091a6f5550e370553a1427d419a9524bd414d9351364f54e8546890826d2a8b29e3f3506714e853589b4ac55e21dc4aabc4aa427ba6da612e4595ea934c57a6e830d325e4a3dcd32563de9e9ba2d0a9b23693893d0e424851b9ba9e0af3))
(br 130
(br 149
(br 71
(k 6 9 0x40b3419a2356a9308d5abccb649cf741a7c18cf334cfa14f1b468ff24a9312f1166aa4419a64589b9748d5a8b51bc79a5c18c7f2e94d3ea0cd3929371422bc9c4465a69a5d8695)
(k 7 12 0x7d41a5441952cd136698d35489b15269a9e36850970836196a9f29cba27ca71064d94e5916a6194e25c90a15166b0854598653a851a05da6a341165798cd3ae8af15e4ba34d3a6a54505e25794ea93e846a7c9b136a966bcc468b516a61a353e17461a352ac1))
(k 6 9 0x11b1b42a9c29c8b3363626e5d26ecd92a3c13ea713e8f2e93704fc8d4ef346cd4305254d92d13753e5a9524e9b93e8d1024dd16cd4784dd43429e68d0a9234858db354f21))
(br 102
(k 6 9 0x9591581bcc9294e23ca75a822d3e53a0c5391945a5c4653e25ca723d52b5958b5232465275aa3c1163254a9e0711)
(k 7 11 0xf25492b2b14f030a7a6c849593d818a790a144f66a818459e2f39084bbcd254452a8f15213f3584854a428d2954e4d425d3e4acac53c0c4b92125d3e2ac7ba3296a5d2aa592ab43ce064ac9ec0d4a23ca721653c0c2945d29c2ea3cd39e9272565b2b8888890b6088f2355a9f22221f113cd3735cf42355a2b427d5a6b8f854d8c818979596c27d5b0b4dd1f2f11e8f896a3d02304f346a566ab5))))))
(br 86
(br 83
(k 7 11 0x34e1a079559a69f8e8ab528898f2ab7cb0423cab8188712ba8a362971d9f9ed521e53f46c549a68f0e2ab4f88684a953437f8ff79cd42acf321b1b4f84fd4669d0d1b54c751a25a8aa3a79049cde7e23acd23b138daa5f2b50f9869fe294918ff529a4a94b90f1439a8832d69fa8e1a4fe37230d627f23518a34abfd1abd)
(br 90
(br 124
(br 71
(k 7 11 0x89c751506491b85a8c87928ac99b1b8ad0442e4a4bd278a953286ff8ed2c2652a4353e47c4394b33593273183eb247f8ff8fa1d1a2ed4b25c649ff1f85cb48591a42cda2871d42cee11b47526649fe8910e2aa8492a6a3fe3ac13183e91a8ea8c44e624559a2bb3f8ea4d5337)
(k 7 9 0x2343365a1de4b0b097a19e6630ff4b97623aa91fe4de1b354989aa3aff0c646c35072b146868564c6a39b8ac99b0d19aab12a31bfd064dcff0e666aacef1f0ab2be55a6f1b8a8ab22aaecde3a24d350972ae868dcde1b13))
(br 134
(k 7 9 0x50c2553f23246106951de6e0979bd0c7789c2c3ba568fa26565139c87fd1491d66868d0ffa1a361324b3fc933b84fd5ca1a0d132869ea267791889bdc8d877a1a35a71d1138584caa50b0ab8fa7e464ad1f1dd133dda711)
(br 129
(k 5 7 0x11f42408d8ed0cee23a649de3eab26a24f358e889a5e8725c668f260c9e228f)
(k 7 11 0x47a651119a1ec8d106575192e47b244bcee5652f3587717d5642c51abe559a71f47834e2219a51c9cf723ad364a3e569f2367f851b249fc451d07397947358f84be3a931cc1de3b1b8989727e95d2c1f67e95b4c9a8933fc50e96698d34fd5d9b9763a8d1119294b4dc899eed39a87bd2c3dd273734e3a99236475ee24ca323b250da24e3acd9f8899ef1d69b251ea9))))
(br 132
(k 7 14 0x69c74558ab3b824a978faad9303069c348f47e3a2854a11f2b12155c7d929f00d6f30d6639b818cd72f89cd4928899ae6a7fc2c15932c96462166152a6a4ddfe86a6d2e2269bc8c7984c8c32f0caf33589186b9bbcdfe86cd51a4940ee6135cd4858899ae6a0d7352623ed4d36731154dc6c45536ff6491b4ac22a774990b0d6f34b83cea66b3dd361d48351cdc18d471f44da6bd)
(br 76
(k 7 10 0x3cc9c8725d3721f0308791aa43c826e1b234688f55a540f2775589b23cd311f254a91b2ac8f4f88f5145ad363cd1b8989db4d1f1523e4fd3623f4b4dcd347c9552c91fe44cbb868ff03babd3626e86a1d7723468af0e635bdc96bfc89c352e09b969ee73115495371b1154dbfd922427ba6c4dc4c20c4bd0e6a25e4a650ac9dd2a89c6c254f74dbfda6bd)
(br 146
(br 100
(k 7 14 0x40c1527749946256498c69fa3aa90c24f52f3eaf460a7ef94d8a90d63eaf4f939cdc7c82bd0c9389bc75533f1524a89baa63b2b26e85c849bbe5371b04ba553619a772429f2563eab26a2147710e7d7c825e56699a52a4fd1b0fa8eb4d528f)
(k 7 10 0x4b9570312e5095669a7ca90d3478d38690309b96c35571108f8ca164b9564fa06a508f127375089bb0556f921a3dc3092b3e9235789b7b9942ee4647c9b96c352e54c9b24c858a38e9944863e1471d27f234dc6c4189527ea38f8f7445234dc35a6bd))
(k 6 9 0x13e54a1b11152c93e46493f2ed132268f9923fd5332536a59683e5372d11391a34d38aaf4648cd19ac954a067c91522a26d136491369c6d7b41))))))
(br 94
(br 120
(k 7 11 0x26b2324693a570526226c99136851464a99b4f8694130ca5a1846b34a37f82432324e6e8b2aaa310a38b363a116959c46691648c91b369e95822e473f296868582c6c38871aa91510b552aa52996421f481a6e4d63f6b16a3290b555193911685045cdf0e718289ba3e9b50d272aa52cd52af3)
(br 90
(k 7 11 0x1053fe1e27e474323482a26a911b2067b5488da7c8d9ece31112a4dd1b4690d3fc91c6c3e495c7637375487b2368d08d09d039e88d95c74e2a32361c438a8c957f88eaa48d1167111a959bbcc1ed2a20a86a7c9ba367fc74e2c1)
(k 7 13 0x444214f986b0412b2d51896bfc84a5b3779913555529708abfe463fc851155192128ccd42c8e3644c8d895a8c4ca55ff2379a342275554a864688d92a7b8889f93f89896c4d3f4ae4f0d0e23e88d49d2a49e4b3726ea1a5688bfc3892b255364fd2b54921256714dd1b1b518aa91b1b2561c686ff236302529ac8d9f5173779865214951124290d419c4604a53289522636113557f8951268586a6d8305)))
(br 90
(br 124
(k 7 11 0x929253cd1b829f4829470d11b89a0b1d12a448ba47946cd12b9b82159a9325642c4c23a599ba8e3620a7d475e68d0609470d4448aa3a444a386d6410489a187d95c164e0fac187821e1a1de3b5928651e564acfb058d83ea0482a1a8ec6c408ab9fa3b1107743b0626d3)
(br 136
(k 6 10 0x5d41436cf450d133d93ecd0e31d23a21f433cc954fcd4254fa1ec9f2e94a2a59a1274acb51d152cd8d87b3348e99aa97fcac464fa26a9f2a5199e8a92ae3a1c4a966c0c4f881a4669a7d030d)
(k 7 12 0x43484c94a091546513a993d47d3ef32360aa84cd5e68d1e6a50874290327ce24aca940de63ccc11830352c741f50246c2a8ae9c4faf3468f348d431a634e3634de6295832b4f93f19b2b07d40c9403da04e36d24b1d3367f1b0459f656f354840d4d130d3a9cac1c4f64f87134ca32509f3889f6983890e2a8fb5327d021c51b1b07b38b061b05)))
(k 7 11 0x8d82ebfde6a91234c8a9146d37ca2228c8d9fef31e6435434dd2b8daa60a9525690a064c811f054acac46c850379a94878a191a2243df21bc5d6981bcd3a2c344654246ca2c35a65d82861a549f0a14fa071d52b04254a93e6361f22571b82aa5462949389740e32952a622cd))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 117 (by decide) [103] [91] (by decide) OMA.W315FirstRed.r_bits117 OMA.W315FirstRed.b_bits117
      OMA.W315FirstRed.closed117 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
