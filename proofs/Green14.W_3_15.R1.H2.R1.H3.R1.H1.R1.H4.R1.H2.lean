import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H4.R1.H2`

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

def rootR112 : Nat := 0x31000000000000000000000000000
def rootB112 : Nat := 0x200000000000000000000000000e020000000000000000000000000

lemma r_bits112 : ∀ x : Fin 218, Bit rootR112 x.val → x.val = 108 ∨ x.val = 112 ∨ x.val ∈ ([113] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits112 : ∀ x : Fin 218, Bit rootB112 x.val → (108 < x.val ∧ x.val < 112) ∨ x.val = 217 ∨ x.val ∈ ([101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed112 : ClosedState 218 (rootR112, rootB112) :=
(br 91
(br 94
(br 90
(br 128
(br 95
(k 5 10 0xb247a04246d34fcf72f8a349c476aa92bdcf634e2a13f158d93755497a7dd685)
(br 71
(k 7 10 0x2048ba0e710f655a060e72d8d92d5d8bb1079d977270f996c6cd72f0d63d8715592d274e620c979ce360e7631ce711ce9d8188522a8112f969c5761f23daa4474e29d69c4c83852cd45a4e31d818af0e29d24aa514aab93925475194292d49552f7)
(k 7 13 0x2749aa5a27eeb1029d898850f6429c426f3f499f54605f49a042669da7e5faa91948e6a2334392a144950a499f5eea708dc4c26681c743ae7f2546e5e2473f46e265926a92bdd0a0c31328c92bdcfa0a39f92f8d9ee851531773f9793f8987b5188ccfd037b9f4e29b)))
(br 140
(k 7 11 0x28caf3c49e84da367d51bbc4d93a3889309d6aa3c7d049cd51d156d5479e4a377c0c486726084bd1e4db065a29c9b6a86ba74419769f0d52d8d32bd564b4d55da3c13e0651a6ce217c5f9474d13e28cb628d7630537151264f9464d83ca7d772d3ebfc4f85905b49903214f67d5384b11d839825296c4f94a6b14aab11d78a4e819ed1e1c48e84fc951d38a147993f8e89fc750a819f536f7)
(k 7 11 0x7927e969304f9f9829b8ebac182a33acd39c869bad3e1a68f27e9b5dbfc4d90626d760ebb09e53e1e43c982a709e9b29627e9b73a8e3b0323645e5a17e9f20689a6c42a8e3af909b3889f23c759ee9b09f3c8ef519a627e60a5e9b759ee7d8389f27e0b33f6097e930f2609ee698a98da3c75883cfcef4bd4627c4f13e617ba6df325)))
(br 83
(br 95
(k 7 10 0x1ecf91fa4adfe8912b7c92b7e9fc404f63e8ef3f4ff1554667f0142a8c1f5262b44feab010fb1948d0a23a23b5512e56732028c927aa8aac955240488d549a94d8ec650a7b0feab44bdc1ee7f2ac476223de4a7344823b3faac044062a1e61aff222203558ebdd0aeb)
(br 120
(k 6 9 0x1568509d8188ea15ee5d99423a7f4e8833cc4c4be27f033dc750ab911310e899ef1d42ab4438bb28d021953a15aab1219fbac56a1c45cb2a3428652741464f964f65589f75a14f30d)
(br 100
(k 7 11 0x7ba069d0ff9384cd0e9d81c343de3221c9397665176893bc4e9130386d142ec51ccc97c9e0213b0127e44dde43443cc65e6581821c8f4ec649196648ccb017bcd444d127984490ebb28e032507fa8ce23fd030f2819fc809e619c44662797faed1315)
(br 115
(k 7 10 0x13ad713e421fc853049d8991526a9ec64216863ec7442c34f3031033fe422329ec0c44c34f2bb27e3e9014e90d27e7d3e44fe764dc1c77859819ed0aa309aa5b01899131463553a09b2ae7f5542c063a0c111f394e99499a941f6665153f8ea1632f7)
(br 85
(br 123
(k 6 9 0x7995b131e62155b110855697211142d54599e54192c740658ed04554b393cb5122cd3a0b616c872cd550b01032a24fe3ccf2528672cd3a23c4be66590b247c94478c12cc750b19)
(k 7 9 0xfd0a59693b010f2ff242504ba46492a24f2f323a568872149d80886c4dde22af97fbac809137e9018a87f2029d1e6820f2ef3fe3303202819fe25a810658c9e4854784447fc4cc32d0ff3f90ac123a88a2a3fe323e64a1fe87869e512bb))
(k 4 4 0x51cb43fd7679042c0ddec1))))))
(br 139
(br 95
(k 7 11 0x3dcf9214236f93c4fe3c5ee8f0f93c64e0e7011276abe4f18d94516616e4e354e72d18a8ebc5ee404f169a44216021f5f21ecb33c46aa4a73215ee3e44adf3152029f8d57ca443dd013da15a69f1e2809f23e4fe404f98d84fbfd013e5a61f2358f93dc95eea90b37884facdee455fe10b3128315122b3808434b23ea45f2a3)
(br 105
(k 7 11 0x27c4f94a7d14a4f878c344f5ab014e9452947ca023adef2548acc495f27b8f7809fe10b0d1ee6ba03353553a24af71474acbb92be54a24b2113b3ae4af74fa244bc7b52875bdcff0fa42c054635c6ba033527242c753ab90f11254752d3c4f6f7489210eb8ebdd2607b9f96675bdd3ead)
(br 100
(k 7 10 0x3fc6cf70899ee858ea4c41d1547aa48080de75cbe6a73448f71e2eb1d69362a74488eb1d65f106ff1d66f0eb3ba744dc6f979033de3a8562a8c2031b31c44aeceb359251e30d3c8429fec551935315ee9f)
(k 7 10 0x206790ff9397681a94b1a5a60a8c4e94a13a65598bb146b38684750aa31e641a948ea74295069f5c8f320cbb22a9112279a745d9e6176ef2d88522a91379153e506a30f628e765d9069f62897be448bdc5d881cc50a48c7422697d252d1774548c355af1))))
(br 146
(br 62
(k 7 11 0x11b3ac8db9c182bb96b24214792a592518c11e48ea822465ed375c1c938b3648519e60ef3096cbd920c72ec9b96cbc969079fa8dce24e4fe0ea369c043f89b6384dc4e3626d46244a928c48bac4f95251c6d7e23c6ba94a317e9f69be452936518655042165628ebb19808a91f2a314b77c457e44c97c1c8c87f466033f4842460ef90a528c8f89cada6f7)
(br 55
(br 72
(k 7 13 0xbb5594a8f26c192a33dd363e57e711157c8f98987921e0e20e61445277b883b4c97a26bb0ab93bdd1e20efd1fa26c8eaadef3f3bc26dee5f8f755be63e24f2d0fd3e4f243a5ed30f2e7176c9156bf86a242272d5d9557b8f773895bdda62469fbf4ef2aaf71ee49e36f95fab48a9d6798eb839eec5)
(br 82
(k 6 10 0x51bbc1465dc4dfa21ca34be02465017b82ee5e898857ba24449e5f2ab11f41c3da83130ad2ee262b60f2f7e84fa24ad7b897c545dc4d077cb4c22a89a25f226f1b147077e92f10aa33de02e7)
(k 7 11 0xbb0f33e576791197b90169a146990aad03dcebaaae4839e67c9eec542a8c1d69f982bb1076493f73a8c4bd5673abcf7408f727eaf0ef649cebb44a6c1ee7f2222669dc1eba1aa6ba58d38a9e4908f93caed123dc791d6445eebf0f27bb4c2fe02839ef190a383b250a9f)))
(br 48
(br 128
(k 6 10 0xe74da04839de8712741da627f0773a8c57976489461473f4d93f4b5564fd2d64cbc26c9fa26aa1fd66738ad224b369bdc7ba6a5550abf)
(k 7 11 0x59912c90a0cfcef559212cc47646ef075a7d122cc9f56b4c4893ebf88bdc1e4e25552b3cc485e6aab9c4fb4c46ceb488eb4fafd1218af7113411464db9c29512d3122bf89be428cbb23ef78983dd3e51c6dce2565da949f14ab909189ab5a62245595a51c4c2e53e27d5b1b5fbf408935a7c9b579461125689b0f34b5998aeb64851926b915548992890f7488f749ab5a707))
(br 123
(k 6 8 0x15a9127ca30894f839a455ad31492929fce456d2d22bf0794488f4e522ab101445122028f2024bc9f88a25a623d7ea9)
(k 7 14 0x915fbad150579569127ca3a58ab549772d054c8c2eeb31f9687391f5f9c45552b5791f5d92b2edce69a262a176792fc51b9c4bd12d389be44883fd2cbb15eab0f2d32fe3e2fc568b952946d389bf45182ad2254cbc3ad22bf91c044544fe2a88d2cf223f11908a92ee26f3146579922bca3738a31d6a520275aa5a707)))))
(br 62
(br 160
(k 7 12 0xd54b51902b58aeb3dcd328e0e2267b946e734c6515413d3c9ee9f28c9b73b56071d113136a59684893e4d94628c9b7bb9c4f946d36ac04798911e5de3e43066227c9b28e330325e2a49b8989b51c05ce5f84793f033e451c05a715)
(br 153
(k 7 13 0x2fc8ea5a699114357ead0791772d738ff3e47f9f31569a9473880a32f73fda621488a32f713b8abfd7ea30f21732128cf712d51a0c968a38a9446a93d8a9e5ce3dc444857bb159210d3c906ff2028cbdda6454853dc0c71575bfd7e9f08722a83982a3778969d4c512f80a15929b)
(k 7 11 0x548ff1b3ac96a8c2a63675be48a8a375bfc4b4d58888528e3af722a86a0244d017b89f10677c3497c0576475150f296c3546e7056c1dee177531ae5dcfc9f2425494620d3f0d7f88d95520d530d7c89ec6c8da4f0d4752d13b475471580b4c46cbb3dd8a2a60212642bdc3dd0b018e8a92ee1ac9)))
(br 153
(br 55
(br 72
(k 7 10 0x136d50bf6ac34405ae1469b869c44b5156b852cb54545632406aa1d4d51de791572f1a7132fe1a8914a3e5aa44eaa4751125a4393f5fbf63e17efd6b86ac4c78a1c78a0277afe1aad139445ee1464d99273c543d93719838eb4548ab9cf110719818a6a222b496aec9b97bc61ac5)
(br 78
(k 7 10 0x51c04328e29b1e23f434c050ab9079358ee10d7c9d6ab388f93c4c9438d70eec940b14315ee799ae44c75a072f3de021133de3a809ec7b842bde026b738f735c214d5899557bc05a620f194449ac0477c344462677b159289)
(k 7 11 0x4645cc54fd40456a032f202f92023f51125b015d8e639cd30d38ad55194288ca2ac522a7cd54f2891312020d66222afd406aab90f3359073bb150aa30af11198903444d58c8d53be1a7910d3caed1210d3c9ee34ceb3dd7e891ee21a7b5fab45f8717bb150a9f176528434c578992bb10d7890164a8c3dd56af40857aac97a2260b25129b)))
(br 128
(k 6 11 0x44c899ee9127ca31fe24485979139f8bb28e5a244857b844c7443c555eab136449554544bd364fcd50ac91aa2cd4623af74fb4c4551b42885518d545522bf)
(k 7 11 0x28a9a9558a9929b0f2648fd3fcf76997e9f1fa8a915738fd69a944f888a95121923dde29b1926997e41a7d0a1aaaac4c739a623e7b55bdc7eafd22ad073957038e86993435d0e41cf428c857fd562a34c8706778a6c9f1025550aa37eae4558f9176f14381071578907649155fa154610ac910abf17e834f83dd02af1117fb24408aac550af14d8899468e93d88b24968a38abc488afd22c5)))
(br 68
(k 7 10 0xd53ae3b0712735633033e4226a5968f713f5da0693cbe6a48c89a5f0349d1b6ac044bd1b9ba262bceb34e0e1833181923157130af7387f2ecaf55cbcbf80c548da0e34e2621c35cbb8aa372f2fc3f9766997f139888a9572f2065d89d69c4c91a36aea4ef72fe02fd)
(k 6 9 0x26c8f0c2405723ca947ba06039a3cca69809393543cc1d8a41c49cd64d5a7015ca744797e26c8f6a846d137ea9444e067ca02d556847515465139f91577c1d8a91))))))))
(br 86
(br 89
(br 105
(k 7 11 0x121378bf54a244c886a02839ef2554a3c3d5253e87ba255620286c9d0745dd6971ea117524f65f2124ad4992a3dee0f1929ed620349ce4a8f22e404f121245929ea7b5fa448b93a3f65e09d8e9aa25e4b0724af13d64243449636fd4048fc2478c5d7e2461d6570945c7892245e220ab4bc749f111aaa5b2f30c95ee7f)
(br 95
(br 75
(k 5 8 0x7e9f284c7cf70f13be1a80a133b1098b9097b9ac8ea2240496c364eeb)
(k 7 11 0x109092c9ca4984f13d8c5292869f3250b18bbd4e71b0f5494fa1f51e212c53d43e6725564e78c94f649517084d24f9929ece6f718a10d93a1c979ce4aeb1254884c8e71b23686bad0e404758691edef2547aa47ea824ec86a02eb3dc404c31b928f927f012027c8f578c6cad8f98da56f78b87bd2c8d8fd9391b22cd493893d548b251ee46dd6c5356127f))
(br 100
(k 6 11 0x80cbc1d6c583a06848f33c64b211567590d3d542872223d62e84bdc495263d5254788f1ea874caa4848fa213414750e21a7508ec1dd68194177b16422122ae221f63ac53d5ee97)
(k 7 10 0x1032061e72714b49e5af7849fc4487f2253a24af748bc4445eee707f8388fc351741ca59de75c250e247551df2d24a8bbc484a0f419091711d84a2f2d48c88b9dee971f280a0654880d0443c5cfe1d625e8fa4341819fd561f28091f84cdc3e5014ea7e84c8c24b1f3be1a3e62e84cb52e10d58c0dced5))))
(br 84
(br 95
(k 7 11 0x3da37011173d8eb1d69f0efaa9ee221d68d9cc3deaa8f9ec8fc5df245c8f03da162f3180c941257b9356992f4967e7b8987b12d3dc9cf78b83dc045a9323ebe636f52564cd4b4ae5a44e7e47d231cc6b04ceab3548e26889edee23c9f24a7c87b9f9f47c906998dbf452e4e405a61e3277589dcb43da02d38b9274cc7fb4d1b1fa7c9d646deb131f3253bcfa0d6970f53fc6ceb4c92734c93a7e69bad4f0d)
(br 106
(k 6 9 0x24686a0f252421edee3de5b1725a4b5ea86a842067b7ba1ae722e8189ec5dfe29c90c95177ba1a29dead32261ee970d69329696a3cdab5)
(br 105
(k 6 10 0x11f1311754c7b11e3dcbde241d17075c853e3ae2f117b8f780c9423e7b27c4fcbd01928ff4bc831217fc4d01494fa4bc7d2144bce65d53c3490890c0dee2464b9a45aa4a7b13f3dcbe26f5)
(k 7 12 0xf11ea8b841c4c20e4a7ac5ca70d64350345d0e3290699789ce20c44dea4848fc95f20d6f941a642e9d625b013d4f64952d7ca3d6abb09727e4f63644447cbdd7070eb97c064a0ce3dc9c1fe6b1ecea9712f4c8871ed4f03039cbce74cc6e1a24e1ee0626636870929ed2f131018d87b8991b25e6b8bbddeac9))))
(br 79
(br 95
(k 7 10 0x1f26b0c2789ec1edfed32020d2737cc6c8ebac3dda6425174448f8f18bb4cf61a6931cc7e9e2202c93c6223f47ecd46bc36d27b8d85ac0509223251ff0d75a14425119da3e4fe2e42486a232d3dc0fad584d2dfe12584a233b12199bfc7f90d426771f0d30e65ccb6d634d5b9493b9fc5cf63fdd697)
(br 123
(br 105
(k 6 10 0x5554310692c7c40d2145d1f41cc4848a522f3125cac4bd3388a3a8f89dc75098184ceb7551fe84cb6424052525a23b0147ed33b8b9ec92a3a4bd33494aac86220fe1fcfb3d223314962eeb)
(k 7 12 0x4e4738b9fc2da7f9ac889aa7b99a3e26292ceceb8ba5c3093b3ad2e13d92c247ca5640dab1da5ad49989b4ed0790a368884ee43119288324a7b8bbc416a7b8ea224751147d1b4ac13f3dad63b036ab9c25e121068bc449fa0f096286f20d1b2922d6da6b0da1fd132b2964bbac18aaa9f6064d6024d54e5349fc1e120c3012628fc0c9fc1d6a7b8e816a7b81c745ac6c9f8831ce624bc5deac9))
(k 7 12 0x4d92ef120e81ad4276068d8977f897495d6c91ea45cd781838a92ad9ec86badfed307c99d6a2847cad480b248ba4a4c96a2d5aef13f892b248bad5d623641b9c83ad42d52583bc55e21b070f96ac7c75c5c4fcf93ae2e1e74b3ae0e0c2d507da5b25ff214b9ac1097f9ec4250d8bbad2e1d48542443636fd09647cd73dc0c1eceb86bfda6b1)))
(br 119
(br 54
(br 93
(k 6 9 0x929ec7896a8f1fe5596a4351140de32111d282f55a856deaa110647aac7aa5e5a18b0d11e86c948da4af578c4c435ce495e2b1)
(br 95
(k 6 8 0x1ec5087aa4af9489cc1563da86262ae12f7086a3a4364a913dbac44c86ccc49626f7424f624b092470d44dd697)
(br 100
(k 6 9 0x7b1a52f11dad884a3cd2979cc418f62124f18a86c8526434f543c0c84a5a11eb58ebac9e884cf58a3161a40d332ac96a6a8ebae263d43db150e9708bc449ac258a25c8512647ad63a4751345deaf7)
(k 7 11 0x23c4e8935a9561eca09752f2116a39cb5818a12d4ab759031232c74192a72eb2ad2f130f64b509758eb789093ad568710624af944646157114265a1f28324aab22e929ede2f72067b903738b1246a09173fe5b2123a96bdd2e3e56ad5))))
(br 44
(br 93
(k 6 9 0xf91230d1564f5114bc842243aa3c7b7888f5a8505d6969ed564254124af1282a99113dcb52f1311e4952eb1)
(br 75
(k 7 12 0x92a1a496229ec84429093ea5a4fcf64b556495d7131d65583ea14f53dbdc4f49ec4c899ee737588186799a7e3ae1296c4c7887d64a5b2107d8e91d446aa45de228b2514a89c5e464ed254249dc465af73d8445ee3ae128755b148b91143489c25d644d2d4fd331137bc5c428eb62c24f6bf)
(k 7 11 0x24a8e8aac7525908759f50e0f65587d49c75eec90931ea7b7b8a775afc24a88bc5ee1d6f14386f226819117baac81b9daa3e47c9cc5263a9f911919f2f72124263a1ce1aeb5fa443e4eb3dc854d9033dc47592eb478f919d033ac2d84767e5b3a8a497f1d42bdd26b516a7b90eaf)))
(br 93
(k 4 4 0x86a444bc84435ce40c48c35e2b1)
(br 117
(k 6 9 0x2d45592d2752f131561852f211094b9e28721a5592525b174b96ad521288a4a8e91d2133589881c7492a1442a4a62a5e42c905acb489c252ebf)
(k 7 11 0xc92d4f116b4d1e28920286c8c39cf189936f91e2226f95a886c8c92c1d92731562265893ad5739e213589a430d2431d10e90a15925ac0c26cff4ee42898968a6404c218a5fcee127b1aa0eac986a6e6611141c83cfe3b132d64dc6ad06772181890cfc86a222d6429d21b2d21a1d4859298a5fc26969716a4b8839850646d0eaf)))))
(br 124
(br 49
(br 95
(k 5 9 0x12595892c269644889ad517425421e3253d495ad5327f1274c96aeb0ff42696425d697)
(br 93
(k 6 9 0x57a0c508554c9fc789255a9124952216a7f10150a245aa14d72f13620c849c5254b8789255a9fc834cc843d8e74290924f2d41ac45791f4961247d1796892cbc4ca4b1f090c7d2f92c5de287)
(k 7 11 0x3ad1b11775884bfe969724af11d63c4b58da072f1035596a474ab3c4b5a9c84789422ace73c53a39cf11d68da12a13f839d2f3fc6c275379a9eb033ad6a24b534bc4c788f1818a11ce78c0cfe45d0927e2ae12710ca7f956994b9254255f3d12746d033790d4f52d22643a74af9987f27a9d0e72d8b913424eb213035592349490c2475c5d2e485132856ad5)))
(br 95
(k 6 11 0x4ac3988b9ce4f1b0e63c4f655bdc86a12eb236f5092a128b9ce36425257bb541ccd22363564f0945d2650941283253d5327f2367b87b9138da4d424cad48987ba126ba59271273dc4dd697)
(br 106
(k 5 9 0x49d1f84a2f2d24f211534c52545e5af7206506264851325af784aaca6a5a3dc9b25e4ab5)
(k 7 10 0x2830343423ef5a0c4c15650c8e6a505ea9912d16297bc61a282ab2a69fbc627251ea928979681bc972578c5c24a99908a11332508f4c942f589ad486a6a9ea4a49492d044f6830955889cf50d2267bc95ce3dc39d3799c4c3dd379ec5c3de6a4de7b095088bc341be7e25e2f257891348446d4b48dee9092f46c6724c989a627354956ac5))))
(br 90
(k 6 9 0x1294bd094d4d50fe47a422bb2f4f40f647cfdd7498987b24c49d24d520e2849323e920bf2f98b4def1d11e1499fc762622e8ecc424da7297b84deca8ecc642f5)
(k 7 10 0x2953558bf497bd4848fd226f51ea84b5682ab27a6a9fa282d58ea1a84b9c7a8509ab1d8b889a3aa18491d13589bf44bc8ec7e26f5a0b4c849492267ba5e3dd2f98cd63a86917227417ab2423cd77ea1a4c54a4bc418889bd1f3da5f3d45d8a4bc44cf78e890b4e5e992629092f8ec5deaf1)))))))
(br 98
(br 134
(br 76
(br 130
(k 6 9 0x31c7fa5c7faec55d769584ba7dff3323a3fd76eb03fb9d1f35c33cbce639c3c92f32be5771b05d3f9462ad3a47d2e4bc97a56e7599d703)
(k 7 11 0x24e1fe36f93fcef256eb11d4b87f9fc9731d06489ae4f52f1423c8a11e5fe810ba439173cb1d772312f4c52725f039f89f2ce36206770e65d8ef2f17e154d69f7f8730f30327e1e509276969712ebb77b247f98e1e4ef5d83bcd6338f2bb8a8d74ac9798ebb1923bbfe4e4752b27c97aec64976ef8d8c919c339422b2a4a04b31dd925d22a8392e4ed2f599e606e7))
(br 97
(k 7 11 0x1769f12b7393eaf27e21d130cb055d9d697093a7e9727ebb12f2793f1b2bde22fdd6910e64cc38a273f1f3274b91f41d1b5791309fd862e8fc1444d4d0f67178cbd7610e4d10e829c5d6a1236237057c8f97389f14b2e91b4fb249389b27e36d77891d245d69d)
(br 132
(k 7 11 0x17689da47f9d67913e1de6abad224ecb43fd124e8ff3bc9d96aac7f95641c6408a59a8c51a7d1227c8dbbceb48afc38838a5dde0794bbbd3ac91760ee71648712fd3e1c5131ed1d7581fd065dc8df24b44bb25dea1)
(br 139
(k 7 12 0x910972ec8d9764ba460a5fa7c7892e3fc99a37051499fc647f9df2d2363bcf2f12290a1155f92f2d1fe75c644ba668d9d7051253c8eb96961565498dbc522a30a325cbb2e92d3c47cc8ce249ceb6a93331ca33ac4ad46325772f24e4153d28dd6d5378eb236475d67f106c71d6970ff27f273acee3c58ea31e28ca462e897bc52338aec8aa12468299227cc94b851a369f236c91468db5de29d)
(k 7 11 0xce6aa8497a0e6ac142446493e9d8886ba7435d3a4f9460e2849d0f64fd2d5d9369197bc428491a6a0eeb25e9197e3ad4d089245772f7889125c9d64bbc3bcf2969922ec648f34b738e73ae0a2ac51b244b946bb23e9f78873992ef1d7050a324675abe9217675abca317e9fb0bc52206d5d8c92ed2e4d8af15f332ed3e89105759de083d2cbf4f9476115e3ad474978a44df25)))))
(br 78
(br 124
(br 142
(k 7 12 0x4fcc54944c998f384875a369cc5c95c2457902c3509210faa32627944d6b372266bc8c4ccb58193d1ee8da66630a79f4d64db1e26e714944881a973d524e24f4b4825c0c73a4cad3211f389ec4cce6526072ba681bc8150881a666f389ee7305)
(k 7 11 0x11f20b1706b508694d92f3dd57131e24de0a73c6c8995627b09212a12d66e13989cd5ce4853923f494dc9e9351be731382cac8da4246e6a41d1f45d1b7889ec85ce27b1747c45cde73cad1b82a7c3c62e3c46183fb0dce559795acd62624f3748c49d573d84bcc84a2e8993349e4655830e6b1373903187134d5e222ea323e8bc0e0ad7))
(br 119
(k 7 10 0x10341c40ad5172268bbd4978b539e367987b9c864bac8111b3ad9321838772923bd7c97a261ed5590b9e071d1ce6487bb24973e87bb24f18bc444d49f2431d9b8eb2d489aac4fa5e5a40c8d9ec8ec1c8fa4296a6a8ea5c90a5a9a9218ebad9309)
(br 129
(br 132
(k 5 7 0x26a6a93f370c19e89f9aa3b1926ac9111598d59f88eb55d705)
(br 90
(k 6 10 0x41438cbc1de0a0be778eb2473a3a519364840e2f139e4247d3f829b439e424fe0a4d53d4e626813db5c83a361025f2429a9ce2368bcf51f829c4f69f)
(k 7 11 0x3b994798eb9c525138eb242af371d72b9082cceba4cae3a3ac8da42e72720be37acceba4a431db5c1439c9ebc4c98884f89f9dcf42fa27358c87f9d72b22244632910f6c90c747c9d9bcf69f828d520a649f497bac59956205212266f3db9e3b3303792e7b3ae324759235d2f0f69f0def57889bc6c4ec8db5e7e474d7ad9ec6492f8ebae0b17)))
(br 99
(k 6 9 0x4251d1078ea12f30de4bbd47bb9c8b93348d2b0b38e93f4b0a51ac246b67b37ce5ee44c90913ae92e4645ccad1b44e727d265cf05)
(br 89
(k 6 9 0x47dcec39a8f18bbdc485e30727a759ee3dd2f0912f7594d265397b88f9cc8fa5c7bce4738e7a4a6e1bd732b3386f25d3e39cf10e7ada6f2b09bd85e31722e4651f73d252305)
(k 7 12 0xf51e31b12b358f6f70f664a5c7f9e2829224151d64bac8387b7f90907190c1c1119d911a5c852eff3590726ec93c5464644de964bc844de97070f71f13f4b8a325eb7170732d5fe73cac07b38ad5e20399c4f6b573c6e0a12b398d74b296b520e4ecd62933b10790a2f5b3d85cc16566f099a226f2d4f6485190b982a332b35b9c1cce2277212771735a5dee9f))))))
(br 142
(br 124
(br 90
(br 62
(k 5 7 0x348693d89798c5960a6c52ceb40a5c1ee7e1ee364954d4c5ee40d1b3dd02296a33dcd29f)
(k 7 11 0x3098c4b93651964519ee9f146790f71647942825875cdc41d2ea663106772ea84296bf4187f106612969b92c3ae6e23c7fa5d4cba07b1b0ce50d551e8bcc6ceb2ec542fe367592f3399441a429782ed260b2b3b8831547ba153e990f719c89aed322ed421ec672ed2e2fcc32ec6b1ed3e0ce4188f20d76991d65da5c9c8819dd27a4a84ba81))
(br 80
(k 7 11 0x45cc332ce412f378ba12414bb25d86710fe3c9694e41fd3e524bb40cacaa1cc3caec9732a645d95e20d463ac89aed2e2e345574f24242bd8739073638ee991e94d22641a6ea4a8a28cafa6cacaa5d0eb1d71720f09379133bca5875a373797a27150eb40d3f46e5e899ef2b4c9133dd8685)
(br 76
(k 7 10 0x4ac3cd2f73c54738e7236bf0bfa18ab97d562a5540faf7b4b9c3f95551afe563d1ce1699e9c62a147370c69392f46e2abf262e7959e450d762ec9725e793dd561dc4db1c970b199e7a81aedce5f9942ec9a2ecba06f97bad1b1e831aecca3ac7329a97c0c97a363d0ba3ea8c2a8833193ebb95858e7a177634feab2f23e8dd349fce62b05)
(k 6 9 0xab0eb50d254255625c494faa35f92521461994797384b951525465d0ba25cfb4d1ee1555da4c960a89))))
(br 119
(k 7 11 0x1762d5464bcfd1b1571115b9088107328d6b218d812f412cad4909424bb25d70714246ceb5a8c90f23ead67a2acb5909333acaf8eb42a2b1b5fc245583ac9740a64b589899908a10ce243515255d2e9314f4f29909f2ad1e4992eb573c0c358f6759119684cc8d4213e910893990aa30531f4eb89a5d7e13e991029105d1f6763d94d41dd697648a0c947592e99425561470711eeb24a83a5d6af7)
(br 129
(br 115
(k 6 9 0x5f9fa5ca120a7ba7c5588acf531419053deb65553d31e260ab6b2565da4a640975dcf4e28989fa5cc1a487113f4d97cee0e3053dd3eb5)
(k 7 11 0x24c972aceb27c2656641c79a5a421036d099518992ed265e4fc4dcbe2628422496106af9f4f69f22e48932b37bb24091a48912f9733f5193f899391f50945c4d87da6ad5ef1927e8f93f12e4fe72eb8b89ec6c4893f3dce44ad3212e7d5ad35ee24475c5c908b3122eba4a6407128c9b3ed3440d24f61374975ad65f05))
(br 99
(k 6 8 0xe704cd2d1383a844b942f513e4247d4d91341d4226c4d9331173bdc9ca4a3e88ca9339083a48972cdcf254890725d422cc3dd668ab9d3305)
(br 89
(k 7 10 0x1d709027f2faea42c975c1c45e364fc55a931f7388b8f25fa8c970de5f92e9920e4e4978ba45d70512e27c425255fa8c8894192a5d122fc5fa8c83a3e44507328eb2fa4a974c95b07b27d7e4b96492a0430e5a17f252647a84d2522f7)
(k 6 12 0x839eeb51eec91d65dc147b842c1cf775a84839437a8929eceb7ba5c46e0e2ed1b9582d5173dc6dea2d45aa8de62ba2be9642a245092217e41c64c939d0a535252156a7b0f68f9394962e9741dee9f))))))
(br 150
(br 119
(k 7 10 0xa19c8304fb411771712eb57ac4c5aa2e27c7d2d4ab3ac1e56abb8abfc5192e2bcbb28c91bde4a1e2a32ec7b8a51f576978bc444f93bb093b3fce21421b557157993b9285da5c5195622e89aed2e8906d55a9622224b508752aac3e87d5da5d8309)
(br 99
(k 7 10 0x89b9e572513f1707da08973062ef52720d6a528c9b788e722ef188bdc4f8975084adce9111373a9425cf6959771729891a56f70913d95b4ed3e4ecbb97c5ca09ce142bb97c4cde2444864a27e569cbdc5753f9294a25d72e73ec1491aba24e1c62a5da85e709)
(br 89
(k 6 12 0x22ea322ef713e1571f45d254452e1f5464ac4ba7c8112e7d5c89f5291f2468f8e7959f48fa5647e92c30a346de23c4977b89775c5d23051d62ac9729413e716497e26ceb4ba45ef09)
(br 79
(k 7 11 0x39d170b551c2451dae4865e4948aad5ce52d1b4ac6aa5e92aee3e14b1b26e92aec8d8d55d8bb9fbd62f05083107092d55e256a5112c922a44afcb551883212712e4909f452888a24a584a2e444fa6b4b87d29244512c928484a2e444fa970a338ad576ff25647c8fa4b2b0fa30d2544c860a8886a8e292cfe1230c20d465fcec3dcfc789465acc44c5259da5e2ef7)
(k 5 7 0x3dceb1fcbb1060d541bfd055da9430d7e4e4f60f6f73fdd63fd7697)))))
(br 62
(br 158
(br 124
(k 6 8 0x30420cf305082c95ee45582e71064bd2b5194b0f741cacfe1ccc712b2d8d67f7383b9fc3fd13a592745656a35f92e99)
(br 144
(k 6 9 0x9f13e970b33044fa5d7e09f4bbfcf7648973dcff40dce990ff3dc5dc0c212bba09ceef4b9364947bc1c7bd353eb5)
(br 64
(k 6 10 0x7397e27d6b1517e246f74bc443adfe26e0620c9b2068ba5c4b96a9f7bc642ed3e206971769f3381ccd74fcacc745d038d88322e9711741a442067b4fad5ef05)
(k 7 11 0x46cf722284a0ab321282b1c27e0a7387ba7d6b032062cd0331cef0ef5fa462a4145989777c54f2445052cdc48aa3245c4dc0c73b1e0a1df1541482c0cf213f0509f5cc65ee25699246121d67f89f7b8c181c64818c707b4ae4a9f7bc15092cd74488ef5a8a9a0a20d6b034d83dd924bc147bafcb90ff5fa0a41519495eeb54f84fa5d051253c982415117bb9d4a6d))))
(br 166
(br 130
(k 7 11 0x6d73c6c9c8a31cebaf717624ab58d8a325cbb7f88307b37a8c30ad4977bc849f9d68d848afcc90b990a5deeb31211732b20dee12b8ca42f72431b73b1c4fe4225e3e1334bd3f2513f1f13251cadee2d636f91154465690a3e1f239e23371f290c7e661217ba5ca32428ca7d6b03)
(k 6 10 0x81c643bdee3bc52d1b5abe42369f5a9932109f5abde0f2508dad44f89f7bc6606f50ef207194b903136f9089266aa8cc85ce236236674cbe57e0ce5da5ca31de1ff212fca39f85f946f98da7d6b15))
(br 174
(br 130
(k 7 10 0x1fc35a5c95a8c48bac465254faec63897c8606792261be2e638f90a337c5dd613606f97cdd332122e97a7f398199c27e6e6aa4b092569c8992e646264a32e6424cc4fcbd2b1465d173398c845d06f9272b327241b1c25e7bada9627e83a8e769f14656d3f4fcae4af7)
(k 7 10 0x3ac4b98e5993ef709f5a8b58b8bf1827bb9c759464dad626f918e8c8eb3bcf95f8ef64c24244819debb27d2e27c5d5a8a59d6f91ae277094fbfd7e3bc77bfc6b9e6f90c18994b4ecf2136bb97c0dcf151ee2fcb590828d82b5182bf8a8818978999c89a06c11924f9064ad3989bde32f5))
(k 7 10 0x2047bc848ba12738f728c309467ba7c4fa5d6af913e27c4fbe69613eff0fe4f92e35cb32369f51be57e097839feef1134b93e5ac0d2111b9ba7e97be5cf1513f9288ba5725504da0f795a374104c8f6361ef2b35e13257c8bb12e9f1742edce1769f2fc445189f4b97725030a7e4a38ad44b8974fae44dd074ac7a2d62ee5f558aa664305))))
(br 158
(br 54
(br 80
(k 7 11 0x455092131b3dc46e0a8a87184cac83a2626ef384b1c4f9ce978979cebb35c7ba7c8d8f27ba0d6a1af530e29f84c0c41a2647d070af41c545dc4d8644c831c479cde12f91067a9924be6e25c79a4c832e909237372e48da0ec222b231f227cc384cdc8191bb0a1305389033dc11f2f30dd7052469bbe67317)
(br 82
(k 6 9 0xc73bc5dbe43dd3e40c7bc5d071905dc55de1e5137ca064acf384aac63a2e31e820b3759be5e35c92a2ebb20df23dd1725c834fc147b8979992746cf720e7c9ee82dbc3dd1b82d0e4ae7)
(k 7 9 0x41a5c1acf78ca7c8aa0645441c0d2635d36177031e6930ce7ba5c20c713d9764fd170ef57c1cf735a7d02b50c37b90545c81a2f0975841692f720a2230584c0c7ba12c74d9053bd5e0e2c91763dd173792f051058d89f91e7b7bafd3e91)))
(br 76
(k 7 9 0xbb1ee5dcbcc312f9ba0a485cf03236908673cc40aee2a12e5dd04a09927784bbc919ce176e782b1c819e66492b3260ab301fdcef335e9617e82a8ca0883829fe561e4a10678ab9c23f7744c8fd8d021fc8331c1576f9)
(k 7 10 0x1de930bb8183390679ad526414831063bd9240d76b54ba04639661076139df24ba94758eb4b97620c35c835aa06062bcbb2125d909579dc7997621c979ba26419e45d82be731561a05f22ec8310745682978bb7cc5c7cc258ea1)))
(br 54
(br 166
(br 90
(k 6 9 0x9b27c839fe81c84bf1364d5214944dc653ef70bb7c92640cff2fd053dd2e20c418e27b2ec8d8af839ee6b4fa043be2a3e57e2372b05d9de3ef90838dc0e0aa1)
(k 7 11 0x12183c5483a3e112f795c1488878c847894264cbcbf8a881aec9f20c41a8427d5e47d375da2447e065065648d1fa4a460b330f17c8e7242f18387789f2460ef11e64898e4fc65ee15f2b2ec3dd3ea50f759895bdd8e9182c945f942889213e60e12e5da7c8fa361766bc7df2a111b4fd2b59a460ac3))
(br 130
(k 7 14 0xa515e892842d642710ff26b038c84fc0e4291884a5cbb8b84fc860e224911865a8af2ed0315eeb37dfc7b95e610eb2ed127797dd45065e1fe81cdd2b16b2f8c8c73e64627c97a448194a40cf72ed3e4b176759de2f611174ae8248b541d66f45d4a45c918eb8b9dd4240d1348c1bdd71748ce44084fcad123c4eb488a50bb4fa2475a449611252be43dce752b1c1ec9b7ba7cc245c99c1c48bacef25)
(br 138
(k 7 11 0x2067fcdcc94647f9e644d4248d044bde28c9432065dcbe6e174d5a0d8c7c92e28650e4af95d849936b5819e42edde35df2818c91fcc724a819febb9785d9ae79cc46ad06265fcfc495f224af9978892d642af206778ef438c73be263bc48bad7f09)
(k 7 11 0x26317156528c3508f35ac4c1ed2b50992286db091137b87ba7dfe13e7fc85130be89906f781c644f8f1528c73bc4d8f15289b5abe6261ee4fc64e71364fad429679b1cf212f139f84dbcc9f7bbc60e122bf246791e66393f1984c9440e3214339354c3242b58988cc9d031764bc84529424c5194fbde2ef5))))
(k 7 12 0x28de25a9ae264ef64c1c64a660a38dbe5211ef1912f3e6368cbd56b031926385aaecf3778c9192990c14bd213b92f40ad6062644cb9cf10974092b236832ed32b528646cbb1af4b8f94b958429072b35e6ea17cc541dce74c875a6497a056a22441a6e8d895abc97106bb8fa845d820cff2b35cbb318d723e673ba65f213267132c959841a5647ce75da658f05))))))))
(br 90
(br 80
(br 124
(br 142
(k 7 12 0x26e46caf41ac48d83b97485a4a030526283a02f723646def13055408854c4a191397d54f22c4266032f44cca44c58a2682d24f53692d1463ba5f6d2266508f979464bcef3127e77896a3e5f0124e8f9def52eaec3deb649e5645513a59274e54d1332f7582e9022c8da932729f126518fe998dafc5192741e9626e80c6d175f9ee29e5e0ff1b0853d8fe47cbc97a7e196927ace626d3)
(k 7 12 0x11522644d2f8abd41a739809398293f226d37a9f44163e0db0520af58d895a3ebf34c5f9a62fcda4ac833ccbb2ebd62b4d1ea4e446c8dce60a9ac05aa9d0f322e77a3e97aee923ccbb7a8a2a5f1b8090523695afc9891f46dea5da6848dde7f90197c54939de2930197c6c5fc7c3f87f4be93179c931555ab2d))
(br 119
(k 7 10 0x11b29a424fb1509f2127d4bcb40da7328e367b93b4b897c050975c745049cabb2f3e85d4be9a22a7d1b5ea424a0a8c8c9eb13232456032f96875a042866d3ae06b105d3ae032f1d64e5eb138eaec25ca6a5aeb41ca693b038c84b94927f1975c0c4ee068d92f759417bc1e3a02d8d64dbde0e4bc7602d5)
(br 129
(br 106
(k 6 10 0x1064b9d73d13f1509d3a9064f53f1913a1026f1649fa2b3526e7b0114913e4b16c4fa6e0e1473f0811767a89b9cf73d89f3dd2e46440c4c4e83d9bc9f9fd25d71d)
(k 7 11 0x2c5134bd0520a233053d4da3cd742c5ea2327d23e8ca366d82d348d83c8f65d2727d0f22731744e7e20c73d6d3f8d9b60a2046d42436c6c2046db086d4c9e62b3d07d3d83ecfd2e4f54949d2f758b127a835249fa3697c4cdb1d096265619e85d9783f91ee71772f8987b3dc4fcbdea10307162979ee1f6267b25e41dee899b63ad3))
(br 84
(k 6 9 0x27e1772d22ed30bb9ecfdff150fa3cc97c4d1b96c043d9133690127296c4e7e2c33d08344cdb2d8bbd4808bb9e8259d6a6db446e72f513f46e9a1771320e733d368534f675cac9e88580cfcfb05)
(br 79
(k 7 10 0x8ebdc968791766d9e836cf52d8cbfc455fe2ec999773d82c7c829ee414f79ec6c3acbb96896c6c75c76020db1d294eb8487faec8d9767b2949ea3a12c778cbae0a25f0111b739d7058acac3ae0a119aec14fa3ac75c1c75c148297f011864c51975bde3a17eff4144bbde5a46c4bbdc8ab4c7faec3686b409a63dd094bbac69a36404ff5dcde7a22b1b06d82aedeb17)
(k 7 10 0x4543ea5e0fb396ac14828f7176eb8ccb49fa0e4fdd63dc849ee82bae9245469c1c50cf65da5e031d23a23a96bdd86f5073809ae3fd016988dc044bbdd863dc4fd49247519a839a74df016a882ce437a131d758273378ac043dbfc97c15773d))))))
(br 62
(br 124
(br 128
(k 5 8 0x9b23a969059ca4a75892bdc7a93b1347b4c3dd1b9285b4de2a49536d5)
(br 122
(k 6 8 0x3f9371b25626de649d1b40d0625e9b12b93a06a78eb04ad91da58a30ce4fd469f8dafc5fa064762644dfed3)
(k 7 11 0x5fc5c27e0ed51398988191375a9da623689ce57f1d13e146c11264fb4e5623a77a4c9f75893a36b10d358a0ca59d6972b6a591734cb1bde564bdd61cc75929b1a8e369f5f8f715b7b89f699ec608c1698ff1b25e4be9aeb12d474b224f2b24f4b24f1b419e65b4781cd1597a7c691eec30519eeef419398eb053725)))
(br 119
(br 122
(k 6 8 0x40c9712ef71ee8dafc4793b1ad2e51889a8d1b3dd034db043692d46d4a44c8ec8456d1d89cb52ebb)
(br 128
(k 5 7 0x3ac4b5524dcbc40a5af7092d051d5188f26e5ebb0f72c902d5)
(k 7 13 0x1ee8d859325d7070da4b9ce1372164c0c0f29b979828389b3ac9caedff1512e1364fbacf725cc93060e12ec9242bb1364bb061325089a7eff27f2f5d8816082ede70913652d46325394bc9f758758da9b25c9f28d76ff9683ad364b946c129a1d65d92f3d536770928e28e564fbde4a40c75bdc84afcbb8e84fbac9092b5193975bfca694d9d81b5373f8ec0dab19)))
(br 129
(br 122
(k 6 10 0x9f1371b3dc4f8b1474592a46d9f89b23c9f8daec09e9f2f88d9769f3684fd2f279ee9f274f65052f2368f9ee9f52b4c41829d1f216b858a3c9b29e3ac1)
(k 7 11 0x46c4f8da793044853ed314e698a726dce1ef5d13629dcf214f8bb29673a6cdb1d03c946bb136d727dfe5053d4e44f89fa7d923fd762569da7c95a767b6bd360a0a760c1c4d8a726e9af78e89f4acbb0be4f4e227626eb13e4f49c9b5217fa6dab1922e698819784dcf5aa3544f8f67592e6a964979aa1ab699ea063b01))
(br 84
(k 7 10 0x699395dbfc47c5990a8e0f721959170c947cfdd7051ee828d38a88aa7c8d9ee69a3e561ec64a7c970f64b48ba37052da3e7f010d23d91f07b2ee7f171a71520282c6d3e46c16e5ed3162bb1ee415764bda67b478f745c618d63dcfd2ef5)
(br 79
(br 144
(k 6 9 0x11b4fd073cc2fd46276ad9eda612f4d4549ea5a53cfd761a71517669b5662ff14d82a6227f0541c9792bdc1b4972ee7e34cbb7fa2af5)
(k 7 12 0x495ee495d7090e21c57e5394d7b8d727e52bdc97bae4a2731b3ddeb050bb20a96bae32ff08c9d6f7ae83aebaf740c047f9ee0d34fcbb96bfcadbdc82a122ecde3554eeb8c847c14f33de4a4f46ba2a25def5d17622ad36ba06022ed15125ae90a4bbdc429768ac6deb17))
(k 6 10 0x1e67bc747b85f947397f9e72d2726ac1423e0a7989328c977bc948d8a77b9464bbd428cf65d81ee7f1d6b85da5d1f01))))))
(br 122
(br 78
(k 5 7 0x35c810ee9b08e995f234cee0713db5cda1c53e8f)
(br 54
(k 7 12 0x40e5e0baff0996998303908aea9a4193e2645f8ec0dee27f1b23e4be36a911b2ee7f170d7a689f35e7e0bf3f5dc0c2c896aee3e2ee2ef9828969a6a547452952833cc25dde54b244fd3227e7b54aee268f07faed1b7c9de81a6c35d3220cd7548d31179dbdc4fe0a8ac6d3ebf)
(br 142
(k 7 12 0x106f927c3e4ca30447be4ba77053aec7b26e7e69982132209dc597c8519135dcfd030a35fc6c4bbddde11f1b11ebb12e7117e4d9653e850f71af1b34c608597ca8c7b833cfe369f1173da5d7e35d4e0f6591398a9f2650d32be2a40c972bcd37c9751e81)
(k 6 9 0x990e28f1ae810831dd3216502f90bf8abbc22a9f1de46e2e819dd3222a52a0c52a3d5210647bbc35cef5f94e1a657c551e812ecf425c7ca3d032d))))
(br 128
(br 78
(k 4 6 0x8126c1c5aa355de4d4714f846d3e79195f28f)
(br 142
(k 7 10 0x8f26c46d1e9fc4c9fa8c1e53647cbc24c9b23cf217e774cbe426c8f3c84bafd3223ce21d6930ba8f0a726dee5fa14b2ef11e6aa4a9f0559775513e3bd474335d4e28c75a649f25cd75f85d90a4552740cbb4c9945d8bb539561765f4b9751e81)
(k 7 10 0x135548710d74d62a794fa0c819de9b06a94a597789a9e53e22b3554a3c539ae2ec97478d71028f8183ca4c98a0c810b240a3dde2fc69a3622b4139c81b18f71a71b64a3d525d1021027b8bb97a3dde23d5246c77a6c25e797793e54a3c9b2d)))
(br 140
(k 7 11 0x28c47a5c9d09d5386ba3e35dfe6d4d87b2c43acdb1d0da4eb551f0312e0da830bba69aa8ea15361d74d274325d73d4b47b976424f72edd71d1fe47606d547bbc3dcf64b8817587b9ec4b51eeb268758eb699768f26c7f9ee3dcff75afcda1d63ada68f4ea7c3dd1e1768f5389691d839ee9b0d59e864cfe3a1aa5dcb5fe7ba3dde1766b88f6acf44fc9d538d350d070f258b551e2c4839e4f74dc760665)
(k 6 10 0x25ca314675c144c92e51bdc3dceb8489b0f73c67e7b25c9591e97a2eeb828d51d71783a7c11d98a6c8ea3e0e25c36a6c4f92e53d0d1f17660a3e12ef))))))
(br 106
(br 80
(br 97
(k 7 10 0x2bc59952898a92be1b1b15e2ce4e2cd17436370115e2bcee46d074f88fa5caf13e1ee569fc6d521531b25d66fd23e5f89b52d2e2571f5788744ca2c14af2fe36f923a4fc9f8c9177c84d2cca921b0711e25d3f1782bac80875c5d3e3f50554845d139ea448fa0c8da7c4f6468dc05f2f7)
(br 83
(br 117
(k 6 10 0x7793eff4549592b0919ece49f8bc144144b6561fe733d8b8d319e2a27f3d89be41fd5234d233b896c153e1a717266ff95c343990a2167227dee204b383a1a27283bdddf1d)
(k 7 11 0x3e5564347fa03173e47f97f2b39c9c2ce763bc45666ff0bf99a5a4067f1749cf61667a89d4b5f31709f9ed02435524fd2d7cbfc8a8ff3e65aef95a8c17e2fe5717809fa4bcab0b242c5df283b4c7787b548ef09ca764627556f9898730e68313d4b4857c96c9ea5a7a92b27b398289d809ee2e0f69f1561ccf683bbe3af7))
(br 139
(br 62
(k 7 11 0x4bc04f540d1f2a28506f34e2a4ecf47ba2a40dea27af709f9ebae0a27c7ba066f80d744b9392033d4ea3e811391ef5b3aeba1ee575394e9bd1f9ebe4938795466628e7e1df3327a795453f759518d8f9405a70d)
(br 55
(k 7 12 0x406664044fcf5ee4fc9cc16062149121a4ec0499a06939ef1dad9ec7c8f99390548c2767a96be5ef2b0ba40414685809eb3720e44966214f7058e8f996896a8c731f24c53d809fe1a262f93d4828819ec053b1b0912e905091a4be65a122f925648c153a5253d4649ea27033dca89458c8b5ab6631ee93058e8ef48d1926696c161aeb)
(br 34
(k 7 11 0x4150110125c4ba0c912e891103014ecf43ae327b8973ac4b9ee75cf60a25df27acb434e023dc7f1dea34490334e0e4b89d28c7f25d664fd0534c21636bf3dc7bbbc8196b4fd2e42bd4f640ca2a624dd0534e928575c74699d64062a0ff3aa8c809fc919391b28ca4bac7c87f80b4d0a56d3b3ad2f0d)
(k 7 10 0x7ca033320b0312e96a46f729e3fcf74067ed32669389fc749d4160627c4ec051d7bd6c21ad34f9ea26e91cd6022029d20a69c760613b010d340c75ef3b24e69896be47fc8def2b0f99693a868d32c63aeb))))
(br 62
(br 124
(k 6 9 0x972cc6992f8da7c938a318e2641c8391882a2b018d84bd231348c456031b4d8f746e3f410d38993d9b9de26d221a663418a6a149e8f74be0a4f6466f13d9192f4f62a9b808f720286c148fcf53f33)
(k 7 10 0x34c8ebdc82bac8e88dbad2b82851a048fa372b7e825e7f3357602b32028293d8a86f47e3a4553d13f1d998f71fe1ecdea306f80a750240475c15290e780c5441d13aa9ea2267bb9e031daec0c4669a8a8973aca0c0e3a48d19147151467b84dc06671d4087b92f44e071d20680c56baef1019e9274bd463ac82c6cd34f95b3bd664047fa8c34d06414d338a029f0e280acc8da468cbbe670d))
(br 153
(k 7 12 0x1d7054048ebdc2629fbde56fd20a25dfa28c9780acc2e93d465018e897c051d47d2744dfa23a1ee02814ec0c4ea2a233038e851a5e48def1d12f8ca469d80bbc48d1f4565a44c26d2421627557e92b24491c053a0914ec4c4f90648c7c488f780c8e7af925e15f2728d022153e4056612cb58b34549197a8ddf0d)
(k 7 11 0xfd013b1da4bae0e41c9aa931b7e849e7ea4c6e02b323a2e883c7458e931b49d137e91d25f01055488ea4bc89cfc97c1e02774ec0c11540d464bc74baef089a44ca194af1e49a40483244ba2269107781a4e918778dc053af9))))))
(br 92
(br 79
(k 7 11 0x3cc14bf39c4fcf7166e70deeb829177fcb44b87fcb48dbf5cea507f88b9adef2d4b8b148447511989418fbdd257397e6d12182883c85ce07b22e9fbacde41c14485157f9eebf1217f87b819038db9d4645c3f6e290c7c7fd2c8ba42f7121414bf9f9ec839fe45d2182bad2e7d)
(k 7 11 0xa51016987d22a9fd0e0aa31d6971464b8978b873a8c8f8da973ec0c5791d405461121ef1d428faa35f8a7558811f481c7445cba3ec052eef0a5698790df1724e8bb4c81b9d4611f82a071d23e759f43ec052eb31a65592e25ad33a8d31a655a2469956939588fbdcff1ea7b9b43dd4e61bf506a9))
(br 84
(k 7 10 0xd341482c5cb330c4ccca2edce3ac2edf211e9175995a6a725a3de0a12f058b92345cab414d3598d353bd4758f71137ca1a4b5117bc95564447b94efd435ce3fc3de2f1122ef91ee4b5f3253d441c5dcbd4f0d6991725a25d861762ecb54f0d1595448f9ef2d2e9330ff1b1a6eb256f736c960a89)
(br 78
(br 128
(k 7 12 0x2ace7037d048f0e2a727a7d6987112f39a2427b2f999f60af91052828ba36d37c83ea12e734e06771ce4b92b39cd3538ef40d36811ee8d92b46cde4b90307b81c747bcadce4647bcac26af72770544c5d1b69a7c1be4e205a623b0346d270f93ecccc345cf239e5e1f52722e93b4d4612f171a61127337c6e0ab3)
(k 7 12 0x11f033bc40e5642484c0e3ab31a625c61c150940d6634d4e9f1a641c59895acc8ba7dd7050a74fbfc598de2cc9f4b9a6474474f227d63414cdcf033be327d0445eed34f8eb06f73c0c829fe7786f8199c51949828eb34e964b8258453dc14a381a7e328913e2260646c81c5c8da071f7c91b40d661f2819de7d30c2ce3a4fc5d2e2068929d5613e8920627b057c9667d29da6f5))
(br 82
(k 7 11 0x3fc41bbd0303dd3373a04799e8b37ec0481a261a713928559a71353a2ef507793eff13ef71a6f511542498c5da6f9968f92cc81966e71664f9ead37ea248b9de1474d4f60640cf93bc9f4b8f72cc1634d2673d8c89e9e48180c0c8d84ae831981a02ef7385d907032cc41be43f4f7958f78b919818797ca7da67d)
(br 88
(br 62
(k 7 11 0x11b1cea314ed31cebb10511936b9d37032063054640dce5fbbc2fd264d843cbc979fad3232e751acc48475c65251761ee067b917435d66f20e0a465254c439c1cb37387a9fa73262f75f8f71ec7fcc4b33ada69f)
(k 7 11 0x4bc1475884a0eeb3fd3e1fe977788f26e06414ef1370332c642fdde20c42a36bf12d8ba5d3e25d66f50ef4d9661b44bbbe4a06f20e0a5f9a69f082a5aeb59a5e2e1669734c137034f976e7848699d6650d34fa154f0d))
(k 7 12 0x4245590930e329b1ea34cbf86a9c1f5de1565f9b428da65f9f5f244c89bbc8ec0d177a84d94e77aac368194fd5d9d6811dd4ed30ef3e95612795be451bfcef53afe1a9117e5192e17651b4c3fd76972fc3fd7e1febf22e7fb4d462ecf53ad5677869414344da263fd47198192515696bd40faa395c650d7785f9472b1035592e5fc756689)))))))
(br 82
(br 126
(br 99
(k 7 12 0x959768911b1d86b0e72b12ebb89a847385dc4d1b50c04699ce8287cc6e6e8988da7d7239e024c48dcdc95977131cf01a09f42edce3ccbb4492f07f5dcf54944d422268dcbc27a9ccbd3550c8ce780a643ccbb4ac9ed249597713508a0a84505432339e030920234c73c051e598f32ec28d66e71419593ed3449011e2f31e282a7d7244d23123849418db9c46d3ed327e47d3b46d3e5d8b395c14fb25)
(br 105
(k 7 10 0x11250a6497a9c2067a226bb989f489a4a4249e8c6a75082da3c98a4a8da568311392b5cfaf906f29cf50bb8fc95124f4a750898c0c20ca7989eb2b1ee7cc94fa9f1ea928a1494f5489032771f0a1a4c6d3e2e48f2628917220a89929447bcb44dca74953e7d9581f64b071253d87b9d899ae54997c6c92c7daeb3)
(k 7 10 0x4f9cf1b1ce3e8b31053c6369f92a8c414e753c0c6b85cb9e06c110539d121419bc6d1f508e71378da865624a89548979ce3c455a1e3f2523647e124244f6132d4194e89a85f21e2f51ce4c51f78a0a8920a7d23e4bc809562607d3b89ea026f1f66f418da8606bb)))
(br 122
(br 139
(k 6 9 0x11b47903598b94b87d4b49e9721ae266d5089f3dc1ed224fcb5e2c712ec1105508c13e88dc148da867a46c50d84449e24b8f92c507253065abb)
(br 146
(k 6 8 0x96aacd3097968f78cc04479e248c54b4e7a0dec718e2eddf1f968638bb77a5c9f98e7cb4cfb1318e1595dbe53f8f837b1cd78d895acc9f08f3792b3eb1def05)
(k 7 11 0x818d38acf480a2681a748a8c789cb4898b94e81b5431396ce42688ac0cba23f050b2415430336d34226c750896a7b1b8283e637051f3151f3136990325aef10144d423dd1f25b1382b1c40d06c1166639f24dc83818c789b4e827d06da0a36406263bca93e4c112f819f2d38a881c7c59cbc8dbe60a990c1819ee1df135d84093e4be2b0344da6a7)))
(br 130
(br 99
(k 7 12 0x2745d9374f95d4ac9f16623696a3e564ad13aeb9c4dbe64a7d10745d131cf2b46d1e39c455022c9bd661ce812a444d234d96d29f2d8dbe4fb011ce8087f132773685dc5cf94065a2ec8c9199ba7c7cc04fa2444090945cda0d631cdcfa9f23e8ba2629b1f0ff1b73aec4c88723cba3ec067aa10ea2746113aa09ce3d9be024b49d4f810a4bcfcf7010f69da561ae364b55d92a7cfab9)
(br 93
(k 7 10 0x27ea71af179e8a796c045489f3e43e63f2596a2427c2ea02f9968f92924cc0d171dcda14e536124ca2e8105b7c974536064e54d9983fc0d32227392662e6d9ea8407b4edce1e5fe9f95880a6e9f8b84cdcea0a720779bc269b19102548d336cf6067d)
(k 7 12 0x27c59a2ea30fa29d174ec0c819660db0314eb322e22e97a8f5d536569f1ee8b8959b43cd75664ad5220c59a7cd77cc94fa0d753acc2925398d3a9f11f1747d5493e12b3ed741fca37c9532d59c951210e4ea56418834acfaa92561fc378fe9d6bacd72d3)))
(br 62
(k 7 12 0x1030a35dbbc404f3968f36091f31c228aeef5da5c27c4f8ff8987997c0c15d3ca5b3797bbd7613ef308a4fa5f01638f3237017ca84778d77c8a92824c5374f6224f5fe26c7b4065eef23298836cc50197909111369e67b035d91322697c0cf9226f30a996a130163b9c2ecd713f177f8872625ccbd130a95d93f3d8192f4f493a2e1e53e2c2796bc95f2d3)
(br 158
(k 6 9 0x3bca094f030c72a4ba2ac92932e726c043cc8335c9f408d336ae4409f23e4992443f9762ed3281268a0c0cf926e9cc5c41a27091769936820d766d2cc80b1c25c835d88369be4baa1)
(k 7 12 0xc72a454c946395301063c065ea112f44d4235c3fd036bb4d726d0b34095641863c04ca3fc3bcff3ce13190f92a4ba44d8f01035946e723ebb409015486b23d1f1a6872cc59ac7417cc951218e779f253d54899b48087cb1d0e89934979664058e0df417c9754235c9f405732d))))))
(br 78
(br 122
(br 97
(k 7 12 0x3dc23df244a7a5cc6c2731f45c4e67f13226fd63863c4c2a4b382a6e406473d27e63966b98d8639673918e59c745498e59c05eea10b327c4f83fcf566d78d8b327deef10b33f50144dee4344dc4cf327e3e1ee2e97)
(br 105
(k 7 11 0x9f2cc89966b92267ea241af5b8695b828549f31b8087b3e626226f92369f0f950b1c9c9fab38e90313e8e9b447583213e6827d1f21b4a927c899058dbe51e3e481b5c8da7d1240c8d91ba4c148dc05669913b2d93993854967011671d27dee21a7c90359a44d70f795a7e5ea7)
(k 7 9 0x1663a881282b38e8ef2cde6113031669921a7b9194749799e06a755b042ce3a46d1d7c9132068f87589d052e1134de3aa10b38dc1479a32829052860609dcfd2e6b89d04de2cc79a5c9d92d49e56415378da862ec7)))
(br 130
(br 92
(k 7 12 0x22ed73dcfceb07d45e0225c8dcfc7b9d4739d72b26b0161aa40ff1723a3dcfe023a94b1ee8da3a3ae56671ee3f9d44d65f016188f8f18bb4c3c4de1fd871b0a745e7e8fc0daeb31552ba819f481c7cf65988f9ec3f8fab3338b341c59b9cea4d495d7425d4259c5cae9524bb0c0d6144f733ae91b2367b549f602c70909f4a71ee838b38d94b75b0cf22cceb08a89378c306b22917289f52e9f)
(br 128
(br 99
(k 6 8 0x9186f99917479ec25e269193348d2f61a6c14d3eaa473ce4c359cac17cc334d663e542264869f27d4287d285531b)
(k 7 12 0x12f1d09799a370d0f73ae5ea910a3dd332149744895bdc54c6ceb3ea7c13e9fc6e1a7c91b2a48dbe50d0429ec9f99854d15418dc5d122369f2568dbe4a947848df2ab0e74483ebddf32b15283bad4e39c9593f91bdc1bcf94fe37072569d8738dc5d66d32368b8f711e44c6c37bac974f8eb07397a231b13597bdd660fe509947d29a2e89788a2552c3))
(br 134
(k 7 11 0x28447d3e64a243ad66639c49098e758eb46eb631e2641cff1c488c4e667d10346d2b5988da3c27dfe8964a64192ff999498d88da2435ce235d12d378871225d71723e4ac324f6979f9216392b20ef19984aebe6f1926bbc4226566bb9e362851141dd6c31464bd3f8184fc1dd62acf925a4fe0683b9c41e3a4fbada6a7)
(br 140
(k 7 11 0x64bac45d122046d3e94e0ff0ef3f3e94e7b64c0c1a6eb538f740cd319269bacd706f34dd6a73e853c443dceb998eb8b94ed32964bb0d129f0fa0918b996921f5173893b35c8e93eeb5384f848cf69252d4ef709f175113992eeb61acc479661bcc35088f12261a84368be7dad89127c48b0ce20b325a8509166c32064b890b0d339c82fcad13ae9f5cec7)
(k 7 14 0x81a4631d038f883b1e2611731be461aa4b320e2451d7cb1c8e91d8b9171f2599bd8ea31414258e77a49394752b23a47d17488af95dc47bd6c9594d22f398e98ca913f4bcce12f7b93d22b31f24ad23272a48e2b33e4ce1b44e4c6f948b1cd70a730d5263b267aa1)))))
(br 134
(br 154
(k 7 11 0x32a6c64a84939de222c9898809dec91f278b4e5e891ae78881a4e778a378a2592990ef6490169889292d378c5c918754b90344dce60993091d64b60211395bf493c05426492b35c50bf493c05ce1926b9d72726675c5c4f992195af1b78b0c3ad8649cf13bc9789fcbd568c93f7381cdde9fa5e89a5c0d9225e5b1fb1345c97c0c93bada6a7)
(br 66
(k 6 8 0x80a6cab24e63a847f9df1913261b9c478818e9ae4fbc4809015084fa24de266aac048b955406669f266d73e893c04d727d4ed3)
(br 58
(k 6 10 0x45cc326c81869cbdfa77acc3ad86739e2699c4738ff3bd924b5a644c4051d1332163b9c4860e31d0397a22c9226809013f666d3aa9f41bdde45c979cec730ce2424919315250197b0dfaa1)
(br 50
(k 7 11 0x21cb11de80cbc4b8ef6491d324d72bf0169c5c93854bfcef40d9218d214bc979bc83a074b69a9c4b9924046b2c5cec30c7738ff40d92991de2cd321fe77ac5531832f998e74bc4452f699e487538c76192b14f270609dd4eff14ea48f14c8ef60cbc899de3254e49d8711b290318e2ce5e3ae0e9914e61c463b55)
(k 6 9 0xc338b9c202898b8809ae9793e8953b4c538c7809dec922e84880a3aa76986b21d8612f3ba2592a1)))))
(br 92
(k 6 9 0x31ca9171525668195234c9f9accca495239cd39aa9c3f90a39e5639c979a8959943ccd5664f833c8c9592b8ea368fb9d8ec3)
(k 7 11 0x54d544fb4c40d5678889d24f94d4283358da26d769a24819f21f31d5391b4751323a10e3b1f6364d41acde7589d04a28eb096389ac6c83a3e23af71672f8dd247ba9c35d524fc9748d8f1361a845992e1eeb373923135a0a1249c9748d86a124e9587b10a9b91b9d8e0eab324695a36c71418da3a27f1d50627030f78ea4689cd5a701)))))
(br 122
(br 62
(br 80
(br 141
(k 7 13 0xf928cbb1123693e27c7b5496613e13e6b414fec70f64153ea99f92f1123692f3dc4e1a0febf1139bb1c5fa5e89c9df2214a912d7ca3a9db1c3daec94a3a97a8ddf4f1f24fd13404835497627d1f06f8991d9bcfc9ba7b2f63b0c9883e66f3120b518e9373bc3fa0c82aee5a1b50113e834de7b17)
(br 123
(k 6 9 0x11d59a8c81a2e9720a89a7a283034be3a6d0d647cf644d1796aa49e84c6072f8e9271df2b48d2f8c9011932f8b8971de7b1df2389d742063a31e26fd)
(br 105
(k 5 6 0x3e441c351f10f0312f8691d4be064741acff2f639154743dce5f313)
(br 150
(k 6 9 0x505170f95f9fc2fc89b0e7e2fe4e9723aa329e9588287f7ca0e3e7792f1869725f150fd448da4ed2f3f8992f8bb1c45d3e1ed5216282c7d172b63fa3e9fc4d8e45c25c7b9cc4ddebb)
(k 7 10 0x1137ca2e44d17436a3270892cd930310536aec1df635d857627376388ab1dfa2ee4e4bd2b26e77ced170f6c92265893747e0abb8199c9ba5e11d9bb1e264dd465f889afc89b1c535391fd8e54aee4e226c77e91322f372261ed1d53c144bc53c760a89b26073f)))))
(br 100
(k 7 11 0x7ba0652e1aa712d25a8eb1e268688781a6c8b88dbbcc7898c70bb8bc6e0a22e9f14e817b882d7482a267bc7606414bf27e96ca61a9108ea2e9f27280accef7b8b345cef8d8aecc49790210f31504db1d8182ee631b86a643dd323dcbf98818d374f91f3f11f313689f9df1b3dca7113699ee4fd258da3cf6585394947b9258da3c819ee4f636995987b9ac929ed2ea9)
(br 96
(k 7 9 0x40cc714e5190d40d62ef13622ea325a817791d2269b6388bc9491bbd66970a7398ef7b877acd2e44d1722f5b22e59cec77d2d4611d3e522a38dafc3e48dacc8da26c7518f925f035387f95597a3a2426f16636c7e830312181a268dbe532d3)
(br 88
(k 6 8 0x31c46cb36397646d0348c8dbe50705152598434f69f1de869f2910f9b18f92ce8e6baa6363bcb31663daa5eebf)
(k 7 11 0x7b11b63be49698697096c4cf62267b13e6ba26a39f92d22f3b938244d78aa273f1f25192f2da586b1de9fa2e2435b829edee3f50d0f94891e650f94891e5853f2d1474e67f058dafc44cf9227230a786a272faa87ca5e994347cc94ca44c3fea63fd3e7c90d44e5f4f12f89c965a24690bfd1f1ee8fc94899219294b53cbe0ad3)))))
(br 126
(k 5 9 0x1473f226f746d52bf34c1871b5491363a06f12064f9032247b9ed4e46cf11357bc8d86a1)
(br 134
(k 6 9 0x4552717e5dcfc3c4bf58882a0cef50c6cc127e5d92f25ea9698bf25ed360a9c63889a867e6084197ea91133ba8636c3206414f10d6bf9f98211735d070514241bc444e4e30cee51afe3699)
(br 142
(k 7 11 0x464f11f25cc144f9dec91de638b14f9bc5f9e23e60a3dc4be367bbbc4d95d257492926d44c0d922030306d8d9eeef11369be54299040cfc2ada72f818f7778f74fa9c7b9057c882ae4b11ee4fe26a163b0c4552740cce414f1a886b172509ec28c8f64942bb9f8508a1225932f7b881c64c9609053c42fe92224f72fd3e22546c9105a8a863717)
(k 6 9 0x3fd0523614ea18abbc478b11ed424654f0314282be445d1550897c559245e321355093303142f782840d15648bf508449431b82a6414220d531b82b0e9a6d)))))
(br 92
(k 6 9 0x3dc9f9eea7021a86367bb0c414fa34d4f030a36992e50895ce60a1a6829e2a311369a5c4065e9b9284bde273a6c970f74bcda4ba8586c7)
(br 80
(br 97
(k 6 9 0x1052fc52636525317baa483a3e47e968291f7ba26f92624c50623f05a4a26c70bb1dc8db1d628997e262a4c6e5f0d)
(k 7 13 0x4199c4fc04bf0f75488dcdd3e10e4f1bc7c9fc4191b9ba7d8e2a489a62f914d4bda70d999f420a699b606204632931b23a95a0e8988998c779891b44e92d37c91b2ecbf4f8973e448ea30d0fe1b451636f99b9061fc33cbe27310ce829a74912f0163a649588093ebf8692b1a70d4dd131a7497cc2455855be49f6990d40c9f20a89be5764143dd524fafcf6a7))
(k 6 9 0x97be46997f3117e699e30d1ce78a0a5f880946bf9f8829f4c3082c94fa494a38f15a5af0d61afe3624a80afdeea9)))))))))))
(br 86
(br 95
(br 124
(br 141
(br 73
(k 7 10 0x425132b32724af70d53d487939ef2312515e51ce4f19b93f0de1fa6f3face4f0b1fa4fd2b0ea94ace4e2d459c95ef4724a8e94924a8f9682cad498a6f1d0695a8fb37963259c83f98a4ac3456cde58c95e31724a5a92a4f8af44c9e25b6324b139c8b50fb9a95b0ff6592935629354956a6d24a4d61a959390d254c52d49389551c95e2e7)
(br 79
(k 6 10 0x19c8b9cc9a9f64687ba2e73ce47ba2e45e5e7316a62bc4968b26e73845cb49a9a67245c6f398458de4ac943ea25e2a309b9f5ea2d439bd41cdf651c968e264b53ee6aa9)
(br 67
(k 7 12 0x12ae70b393c2c458fda09f618248acca922e163bc92a2dce21a929eabb8bd64459f60f6ef1528b73cd412cbb8b833c2d662827da2e4b11b0b45d1c3ee6a19caf27235939599fc7a4d4f5495293f4e649535548929274cacc8b0a4cb5ea92c5d7723)
(br 115
(k 6 9 0x31486a544a9221bd5e12d1652c4892a6f51c942450624a4b45ac486a3a20c8b9188b37a645a98a8d)
(k 7 12 0xa32469911754a34314fd152f54b5359785aa6b2f059ad4cf23938b5495ee3c4a49632d21a92a12495635917692a5b238b9ec9a8234e7370bd5790d41895265672724af791846947371fa7aa4a868da2656727858d54747dc9416a929ea8f39923564fe1aabd51c9c2561a2664af125a8690d6aa4a4c53f4b5ea4b50d3d5259daee2e6f)))))
(br 147
(br 127
(k 6 11 0x18dea7e841ad65b0b0ce3052d538d50c6a7255f70d09e94b869695054995bf66a5a877a7b4362811e6396d244ac35ab091aa7a8c186858aeca4ce65b17)
(br 154
(k 6 11 0x12f25e918fd4b54e0cb4b928a72552f495f70d142ae94e0de1b4554cce52f10e55bf6820ab9f98341928979ec92a4d6b132ae0daab48ce77e8e72d64b09)
(br 145
(k 6 8 0x2168ead425cbb8ba3a4be1ac50bb3d926579134351d609174e43f8e72f50e5af503f92e5dc5e7a19c5dd45092be1a45d0942e5ad5)
(br 163
(k 7 10 0xa0a0c49682970e64bc5c0eab3478c51332541b9c5d9460c1929cc47aec6aa4aa38b8a3859bc1cdf608f59abe161832575860a5b175da1c49492a86b52d92d52d0b24a2dbed2e2570942d5e1097788f8bcec8ba125052d9292d5acac3064a8692584bece612538af48686992a554693)
(k 7 12 0x244bb1667f28ca684ac94b523cc63db9c0f725ad939495f7170ce3d95e2cd470b14624b092a70d475ce0df252723d6861be4afb8b81bcf61a51e7f2bc1552aa385a4c7e92a5256a4250d628afaac89cbc5aa1a18e5b0b6a8598c70b45c1ec48a1c489bc932a90b7e9942449543956245260df0b7ed0473a5e9d93b848498de1746f47acc4b98e161be2f2d085a2e7549ad64b59)))))
(br 123
(br 139
(k 6 7 0x143390e64b86f2427b45b5462c744e5ab2d0ca968652d52d13e49bc496126f14b496947789bd4725)
(br 137
(k 7 10 0x11648d329a92354cef24673a2e3b391222ad233f8e6129b5d2ca39fe1c43d9f6475d4584ca4cab28cb527239a2e6ad525645935559357f850cd43d91684d5646fd0713d822d3b51d54a595516136bc65645b5d2622d2311651d5422ce22444b36bc5562972b27a9c94b78a2dcf25)
(k 6 11 0x2971d0ff24a3f4d54968e1fa929ab474f9fe7395837aac23d225a8fe4584b92b9c255fa4b5aaff8f896d0c11a8b0d295aabf496b5424c9e39c964709)))
(br 117
(k 7 10 0x12b4bc9293b1254fd1e131f24a9a89aaac9aa1e5f1325a182848a325e5b372a651d1e4b0b12e1de9712d92a9cf6494266723fcdc22c959c976a7559352bb1d434aacb42ae8b8f9de96c9422e864de4b0943c8c50e6a2d65a4aca48a7a1cb61aff)
(br 93
(br 139
(k 6 9 0x4947d925a0c850924a12f1f0f6439646f6acb448c92b064224a8711a1fed52b6f5439641764ab196d5c3f9160fe990aa6b86a9fc968d3186acb4969635910d49676899af233d88f11a6322cdf3f)
(k 7 10 0x7392d97bec0cb4b149a9bc4b1953accb64a1065a89992b9e131f0a715732c94a7887929017d94f2d8692535ca18912664ae784c8c539ae3c44d5fa8b4393d4fca98fd97d6425e8b6bcd5562a29929c496ae8b485094fe47130834594e2c74126a0ea87aaa2e261aa979f62245953c365a2ab39116d59084ae6afd23e95b5612ff))
(br 87
(k 6 10 0x97bed1f12f10f253f61a52c459257dd5e13230979f72d868fb0e73b21a47d2b6ad2e12ff11f495fa2aaa0c964225ed711747968f543422cfb7a96a425ab2d12d9794725a593725e7f0b)
(br 81
(k 7 10 0x7f8a4d8c38ceca4bfe2f2d1fe1662f2122e496263bc9f45c9dbfce64bc244bce77d8ab24ae7898849094b64b37858899ce8b2172d11685c8435e5690c25ff4b1097d93725e1627d3b24a9ea5b39084ced3e972a62e424859bc45eb29a9ec4d5aeab2964b8b5505179ca4e273f)
(br 75
(k 7 10 0x8d45a16631f685a7c355138b93b1fb1312584b5e467b2260f5b89828b27292cee2e7d85f0bf430fd899ee169309f8f8938982af1f43a2e4612d495ae9323c919164dd4349a346bbee161eac1094c2c1d6631347d16fd21647d1642d6a7dcb43292a5a89ed0d8a4d4957e91f6ac25ff4b)
(k 7 12 0x28f1342c92a3a58d0b3565b1723e2127e8e32347dce1ab09243398b9178989f39c27e73176b93c8b8469323ac35ce29c90c5ce73d91742d3ea912f7d9258f9474be2612e1616b1d4343d8b14996b47c6f258d77dc962ef1)))))))))
(br 89
(br 128
(br 139
(k 7 12 0xf63f9773f1aad324af71ea1c5aa1259f9a7270e71ba081ce37453d42a63725648d50e254c956b611a645839c94458e6cd13243aee361fc47aeca30953f9465dc6c4c92ad3939bc21d7607bb19fc3da8c4787b4c90ebb9387b21d161ec264953dc9da62b75f24e39bed237bcd48e8b50551b51230d05ab09)
(br 141
(k 6 10 0x9915e9ba4e6f25e7b84c96b2f4244a8bb4c9be4e7b24e93089759372d4cd9d8e69f27a4f65e938993ec92a13278691149dde87)
(br 133
(k 6 10 0xe725c3ed1124cbd96abc425123fb4c22c9725eaf91a3b3f0674bca9cde4aeb037bf4f5a0897cb50d28afd355f6848d34bd6a0f62bcd3479472b1471be5a64c364b27)
(k 7 10 0x21a8892d2664d5d65793596c465efb0e2888ab24b2b8ebdc959f625caf9d87da127f558929f67f25a7d9ec399d67da1e5e25e9abec92c7447535929ab0924b1173c9c2666a6a8f79285ac9e5e25b25356224fd2d3bc5792d5db9c9a8a8bedab2786818683351cf2508b73b561323))))
(br 132
(br 119
(k 6 9 0x176339ee7624c871edcf2713f1b0e724e7bad8a18733dc9e762c576177418dc5c8e89728d1b0c24bbae4b0b)
(br 117
(k 4 7 0x4bc94b5a3a7c51e3eab1254ba6f0b)
(br 123
(k 6 9 0x12b92a3a9324a38aac476921a64a1fd5656c950e666a4f490e7253dc8c95c5c48dfa4f5498e88b1ee6a51d23247490e2449273dcd64ae7)
(k 7 10 0x10d9292b1f2568f88ed266e554979f8a492b554964f0b27e2ee3e4fcaf2ee46255254d64ee72423f4d54a9474864a1ec9aa1c6a93d9a9c4535aa7ea7a1aaaac8e1a95047a4c379ee7628f2b85c964e1234abf445b542553d93cd493c349d95e2ed27869279ac95cefb))))
(br 134
(br 119
(k 6 9 0x12f214b425e433f24296a4aeb0e796a7e99c8d1b25e7387b9986f21c5d9ed3212f3b2ad2f176e792c9c22cbb998e72ee4e276f12ee3717)
(br 146
(k 7 14 0x1355db9d2f1ce52dae52457d664f0b0978f91fab8bb176af73c8c13b999ccaf338af438b127f6110e39c6e2e2ec3288724e5aaf738aac2d1721698d1ca8cd4a389e75d64264cec993bec24c3faae4e1564fc44a8c763e2edce4fc8b13e1265d3d8244892e9ec6b1b47da9d8493a7e545658d9a66f28e1968a6b92ab11a64ed6b545619fc7e2ef1)
(k 7 11 0x42c7ecbd1f39c9da4e8f8fd9789191ccc8d90b7ea648d91b64858a465a78c5c49c93c6d92554859ce48e662bd32657e85153520cad3d26a4ac93cf6f26512f9391749e36c90ce4392b48dce3f434cbc97a264f557d88fa371125693c2c938d316273a2a228dc5de295)))
(br 136
(br 125
(k 7 10 0x732ae7f246f739c8d9ef17131969311968a48490cf495a425ecb58a12f2d6a873abc1ce2f1b0cd64bdc4aec32d9a9c445ce72c8e22668d9eecd648f778843cbce71fb573acf7aaa545dd579081eeae671572be4287979ce4b49db4e2e45def25)
(k 7 9 0xc51d64de364b42be9696bae4aef116099aa9d4aaa565626f1f9abf4738932ace74587b0fa3da7c45aae6612390b144f8f7354c899aac30b9c3dc8e4a0e762cf462a632d192b4a5a73cd43d89fadc962ef7))
(br 133
(k 7 9 0x9ca4aeb46c50e4219424d7a22d92c596822ccb5513238ad63af1043cb5de6989745e7e293471163db5c1fca378c5e36244d31a67b22e9514725064a3e4a2d46f9cd264ef51370ded7698d78d825caf4c8af28cdf370ce2f8de518991bd5ee79f8fb1bcaa92a496935912e57c8e4efd)
(k 7 11 0x12d10e4f99246d2648439a545a21c9f3263e24c3d8fa39d6c49a556256c7f24e8d9a69537c9449d1b4393248878c6c8dc852a2ec9dcfd1b0e6f70994b4d32792bd435ed62d6872b6a49ee6a24e49cf649d2643cd646fd))))))
(br 119
(br 134
(br 117
(k 7 11 0x2369f03d8d2a721e6a087a3c9496c462628ea7087348f68ec964eab25a2aa18e5b4792c2c4b845a5a9711660a2610b4d9fa9cf61163fa9d562668b26a9912d88a86a7067a3c950f231119094391853b064eff)
(br 96
(k 6 11 0x2548b10f49c9522d4e4b9ec0ce954187b4b87fd5516b122e48484a2f451852a42c5da66ff1fe9710b1745a340ff4bcccf68591622c738da1c438bb2470f538912343da5e7f28e4eab)
(k 7 14 0x24eff03dccd165dc5c8793b10951aac55aee4e286236765eb9e363fd0b4b8aaccd0f1ce4ee132713b49dcf1b3dd341fca322dce24f3b12f0b1cf1b498979fc6f0fe459b55649c0fe37a6a64c964e8dcec538c993cbd0b21649d3b8db9cf73f0969ece61ecab1570f3f849ea222f274ce5a50d259f9ed2e42d5e1cf3f0234f6956aa5f33126438f655c3d1645c41917494fe5788745b9e3723)))
(br 98
(br 132
(k 6 12 0x88cb44f91ba0cd4177178d887a1c7426b117f8319763dc5cff25b0b2164f92d49cf711ada5c9d86d1ed435583265a9746e173f04bc751b09764a8f25859feeb08a42d2e2255642cff44490cf51ac1)
(k 7 12 0x116ab09ca4b233d93921557131462bc8b28d9a2471b116eb428eb11675a34a34bc2c27e758894fca3bac97a0a2f2d85bc45d860c5c21d1655c8e1e237292828b88d28d2f2d858979ec93a7e4587b7bc8c91a169730626f51165d92e25c48cc1aaa7a590f6bd2647ba2e9e1ef354b496a5c45c8cc18b885983212f64b11))
(br 80
(k 7 11 0x12d236247496a8b5968d545e6b0111b9ac2421e75d0e164d61222f3946c46d0a4bc2c3690f49cf675a3709a487b3dd27292073379267f36c6c91839c6d273ae92369279acbe031d096c3d1b49c85cfcf644cff42ca1c5d2e2369322c7baac45e1e45d3f939178d9137b9ee46f5)
(br 62
(k 7 13 0x8791b25c4bcfe171d10b445099683ac484b297858eb84d0d2f2464ed2e1ee851650975c463b55091b56227f84993eb584cf4758fe43d171264fc45ee46d23304097a5d452d88bae16217211b49d9cf3f13751e16eb0451b5cec184c942ecc18b843a2c7b9192d7f89725b0f46c1ed2f3f85822ca93d92160a9c21e729725e1ef2325cc12cd5626f5)
(br 161
(br 132
(k 6 9 0x39a349684a895aa9ee9a24c44a7c8725a649ee6acd0bb8b90f8591221449ad69a42c49cf6e79f85550a9f2ac42c2dd71d0eb4390a4490b458879eceb4f8eb4d4db25)
(k 7 10 0x1170874595645d273dcf7237a91715b45c8c42916ab8ec3c9693f46d2511621e962d4b32d7a84bcfc92bac458eb24c8b4bac48b96a25c873ad16858ec2c0f6f74b54e13587a2e3a1cc8b0f745c8c8b90b45a5daa08525dd70b3de4b11))
(k 7 12 0x11125b0907b46d0b8e89ac6e1349091bdd1b3ae2222e73c6e133d117021d167ba4c8e1e237294b616f5123878f5475258583090a3ad744c9174f10a608f79187ba149175c962210b4ecf639d8242c9175c961242c1163dc8e1e4bc970973dd1723116c189bd448a5f1d23a25c558f7233048ebad4f111d660c24b355))))))
(br 94
(br 117
(br 127
(k 5 8 0xb92568329eaa21c45cbc21df6539169f9ac4413e6721e660e643a55f6214874592d50d4f0d)
(k 7 11 0x8b29c9da230d14e495564f8a749429d253d916ab23e92a7e22f7043c9ca724f25868f729c4bd163dcf6ab26a879251533597a1c4d65e538630634299c9a9ce8e12a42cd5ee9f88bec9288527f2511653cd66210f2314f2786827e8e27e769192b4fe5f250ab87887a7e224b445c3e5f357dc044f886bc48745a4b0b))
(br 145
(br 126
(k 7 10 0x46c46d0e3d837bdd5733256226ab9faa610e73c352a3dd2725093a1ce67b89357bec3995e7d9561ee9f952671cc429fcf6a72163feae214891ec71538510ca289ec44d565dd133d914929c5ee46d0d236710959fc2dce236852a50e8b)
(k 7 11 0x9999cd32bc4be1e29e668b0a710f1b39821ca786ccd1b4592f35c4a87353c355efb1173d8629eea61ecab24c184511c67a92a268b6a892aac931563da9c8892589a2e3af726a2448b6a8f79288d9a657a4c3f8ce9695ea714e26b0f31a2673a2e6239c4590f3310e73c949f9a645a371715e23444ccd2d4590f22d3f42a9e1a1cc3d92639bdc21ce799a367ba2c9aabdf701))
(br 68
(br 126
(k 6 9 0x579d433a3669a1439d5728a2c44d1b378af3dd4e46c88a1f537d90f51d2f3fce742d175b26a22c45aac8da4e8e1171b7386f97a173f)
(br 128
(k 6 9 0xc942c745352a46d0b0d25a116c94b65f352368b8c927f2d86857c3cf725f311933f1ee7390e8bd6df725282234fe21e99d7487d0516d5)
(k 7 10 0x26b3324a2be6b0f1319ac6cad9524592f3992f57cb449ce71cf311d90f1cf1b15f2711657cfd2a1cc39a2c73abd4f0d12f578459f735698c51ab31968539f68799c7da2ed314eaf12f878d729c6799a5a8b86bfc9291d1520bf3542a7c22d3e22d5647cf7531fe4f9173d87f1bc7b55d6e22f7)))
(br 61
(br 159
(k 7 11 0x273130419393b35d27928a949d4efb125a0a5a3dd1737ab245d274989521473a4f256495f43c184a987a4f4121f2d9ac04738a925454a2c4b9a9130fb93cbc8da4ee737926fd09321a953f846d1d8ba4d0a04ac368a5d1bc4362e93488f721686b9c9c9318e85f12d1386c5d16f1)
(k 7 11 0x11b4cc8bc3d271521950a4cd0f49d4f0d11734d2785a1e226752161af10854394e8b91721497cd61e29c6323e4e4cd2773c0493aa635c88c9e1649c45c44939be5e237351278d9bdcefd2168788f9254d61f112668da1e93869cbd0f49e4a1173343c9790b2753c35f646ce725e444c94292f9ac3e0223b0116710a9f9d93349d1fa9c45ef4d))
(br 152
(k 7 10 0x11697c5c22cab8e88b97c3c49946215170b0519d5260ded5468714591722e85c9c22e5e85c3d0b0111655a5e038a1e5e8b2ae1e0c23890a8b85bf40a746a2f2d519176988d4d47ea8a9a9949987187b5421e618691343d0b7ea1516ff08b43cfb315e2029beeae45e36930fb1bcd2495528f0dea5a6a3250a8b8084fd53458de42c85a275349c9489a1e8d8611be8224c80a3c877d85145cd5fa6d)
(k 6 8 0x55a7c3193e378fb55a3c428857e947325352160211396b15e28b24a788fb1f66bc95fa22e93bee0293))))))
(br 84
(br 79
(br 117
(k 5 8 0x4d50109a9930f80a163ecf147c459a70f3de23251ff0d)
(br 159
(k 6 8 0x10d3f417cfaf510a17d161b4974704b3da1e3ee1a1170f1af1b7e91780cd4116f53e88b4950a42c929f67ac348dc04f6c9)
(k 7 11 0x9ac450f47c86a6a7ac5c80901968fb4064a24b177ad6c495ee11187c95e28084bcf68dc3dea43c42a4af1236f50d399a1eff86d343fd1142dfa9092d10f78a027bc9424a97a2e1e495ee32636f58b88dc04fb26669bfc7f8ff4192d46e027508b7fa1445d0f46cbe4190f53bd47e9e23244bd1df7258687d9fa1cc8b34e5f0f21e4962ef71257d9173edea7ec6e6b31)))
(br 67
(br 139
(k 6 9 0x5d87b45c3424b2724b0f12b1b86bec1ece65d93345892a16370108598842bed1b92bc45d86d1ecbb25d2f9684d68697c3d334585f26a7b48e36f5)
(br 134
(k 7 10 0x2553529c12b1b91beceb0af85891a44ff3592743cf63fc3ee5e4b5ff310551b53253c8d7649cff75d4c3e8bb0aa7b4c85d9ed4e14e216033124e0d3574be67237d8af42cff7598c4bce78da1e43dfe1ed0b4b90b0f72f1fe97d4e622544690f3dcbc0ce28cce5e25428cbe1f5312b1f9190b123a2bfdd68b)
(k 6 10 0x42c92becff11b4b5139192f7fbd44c411657c965eeb7d8a99167dc3e022ecfb0e748df6af1013acb51b10a0a3233aa2dfa07dcc65e22e470f25a45c4c97c6deb35)))
(br 76
(br 61
(k 7 12 0xfd434bd93f22cbe89bd411745869217abfc34e8aaac4473849e1ac94465e27efd226f50953d64f0d919212669392f536430d7f90c7a9273dc91cfd179286d21e45891bd48bbc4a2bfd7629dd6551168d839d2f1cb267e7586d847f8ff48d130f791a55fa44dea27e7bc8c789ef1792c7c7e8f53f61e236fd93832bf5ee3d4fd4052706716e1e5da9e5e1fa652d47ed05fe16aa09a7013d62f35)
(k 6 10 0xf10d39ac0417d16f511623cda759170fda08a1c34fd329a6634bc2c3589721aeb418971d67545bfc5553f48dfa20c8b1b61ae7))
(br 100
(k 7 11 0x75a8c75a2c3ac8b7f8ff85a5c29c8b7f92e3fc46c8b9892f177aa344f4fb4aa6a2554580887bc49fc064a0a797c3d2739c29e5e22dcef1043e9a955390f12aa2ccd16ff12a9391b7384acfd4efb86845bdc45cbc3e9f625d1611a3ea2d4f0d0898be8bbba1644d27226a797cfdea7b)
(br 122
(k 6 9 0x4b62e7b08b8b92729c8da5f2112e53cfc9f9ee8dc5cf7230973d8fa7d8999ec9735d1621e7b539239088b3de2eff)
(k 7 11 0xff25ea6a4285c8c73a2e45e160aa259ec51d11a2c0412cf675857a4f2191a55f61f48b12f45a1490a9a75a5445cc214d31ccd213ad1624e3acbe2eceb2a9ed4f457fc348fa2227f0d2631173845cc445cfc7d93145c46163dc44cf73f4dc4b95e25c57b9d170b919234c453825e970b45c35fefd))))))
(br 79
(br 117
(k 7 10 0x1478dc050949425f0f92c4484a227bc747f864a22f78e864c244261e2d6978f9ef1192c8443cff23e9e91f6689dd564af7888f70fb2ae4a2d65f0f476022aa0e6fb87c96133512a1e3474464a1093088b1cdf6496a7358783991696a9caa9a618430a0ca796c45ff0d)
(br 75
(br 139
(k 7 10 0x424859f6d31ea4e533788fb222ff9686acb61243488bc4fb6989ec45257bdac7b9fe3c4f5286f7515163c61634cf77d81f72587a2d09adca4459013ee6a3d480ce4b58f5406b69d9f7254981c68a8b06135a8d933f)
(k 7 12 0x496770909ea4b3b9ac442d678c961a4d4f105564a39cd676f788c7c4697288ab621a80ab68b10d495e221dfa80ab67ba9c3c2025c92b0f9a9471254b6430f1333dcd39ac7e22fb1f6424fb1f72d88a3e0694192b3343d1f1f6406632d86822e1a84b54869f63eeb71190bfc69a7e3c486bfe430b))
(br 159
(br 69
(k 7 12 0x8b9b48591f1457ec2dce0db5b5162f4f0fa4e4610f54962ef1388f10ab35494d5448849fa86a4a80b9cf719a3d52578c5cda4b14787a161fb0b73895c250f7b84d485988c986c04aebd446d2f86bc62e5f0da3d436c95e27e88dbecfd496120f71b0c2185e27dc961ad7)
(k 7 9 0x12f46d1b010fb699266d21e19c437b88bc05a67b0338deab0fb9d9edee35c85a369313b7b8fb6b9eda685046c062e45e167b8cd22e4f1ee8b9ae611ce7b9096ba2e951ee738849f7356b8f764a14f646c86c5c6ba16fd22ef70d786a429a90d64bed12a3))
(br 152
(br 123
(k 6 9 0x1013f48d9fb1d23a8796a43eba445017d91b52c87d54b592cd47fc84324f136a4a1b60208564b34f19488b28dcf17)
(br 105
(k 6 9 0x7ec2cfb2227ec7c97921a3c3c8da17371fa3d616485257db5c3d4d590bfc869257d90f2153980842c3428e6d7dc95e317)
(k 7 10 0xff4bcab2d4959177d896bfd173d9cc3f4e73d92f2022930d78c5ce71b23e4062e4845ae5aa5c35fe2af2f35c8089378c5c7d9357eb9e363fc868ff4066b4701b5f6859aa1c9a90d50c9c90a7b7f92111b0d4d65ea7286404f5ad8f5979019c92556d2f78c5e1e8b21a39e1626b1126652d3396c35217f93735c7e8abc961ae78d873c0496bfc809ea78d5c42d0d78c6e2ea3)))
(br 68
(k 7 13 0x11b1252be446ab353d80de47cf67da9711aa99335a6bdc3ecf11ef5b928d786b4c85a0243486c85fe44488c95ee3fe1244488a37354846bc35f6404fb11145cf645cbef7ada8c404f78ea225547d9eec51f67bc964244492becff21f019a91b43c539ce6bbec878a735e66ff21e97bc61a3fcf70f13ee5a3ecf73c64b171fe7b9f63de4b21117809fe35cff7bcd6b68b)
(k 6 9 0x12b0f58f9ce48445c35ff3310d7f90b47c90a1aff6bb4c20357978f16b90d73c6c7f8fb1cc284c9429e28b4392f12b4290d4ace621516ff53c3c25b3388a1e8d842c463e1f73b3fe4221e96c0656f7))))))
(br 74
(br 134
(br 117
(k 6 8 0x25ca71f7272a6a1a3e93a1c4286721e463c63e4fe4eab24f0b22256549a18589cc7b093d26864862265aa93d24650e5693d14256fb15f5588c851aff)
(br 96
(k 7 8 0x23422d0f2f1263d91b22d0f2342c1ed92f508b9cd620766f0e689469515548d0e693b24f60c2428e6d749d26fb2923d9495150e1ec3d87b32ac6aa28c8b21c8789799a4e7b648731bca288ba49851aff)
(br 145
(k 7 13 0x930aa7b2145588a8587f1ccaf25c8b438a2c243566687a2caf0f645b4dfe24c45aac9942ca59168da1e0211753236939ec5888b43a5df6650f639c8b1ecab229332ac8b438d34fd278581ece64bc24af0f6d32ae738f64ba2dfe12f3f0874b8f7330cea88979f95f277dd544c8fd3ed1222e73985161ea610fb39a255e1fefb22c7b4ba348d93f42473c6cfe19a8729c2c9126739d162127b22d2ec9)
(br 159
(k 7 10 0x1a657917236e73fa4c6ba2e73a2c73a5e8588d116c980837d548d1161a46751b25f622cab24de2892169726a49e5e73a160d265236027a8449212cd5425d6225cd265235f639cf524e29d2739d9afb6489746c739ae2c499ac853a4e7f64cbc4bc2c4588b1bd6249c5de27b)
(k 6 12 0x3ec0f72f8790f7a855c3d27121aa9932f236e70d34cd1b97839cbe1e739550e79acacc9939ec977d87325c69a127b1093986f19c7339d5e4248b3d8614ba3439927424f62246d4588b4bb25ff4d)))))
(br 139
(k 7 11 0x4d47d8c97ba123ee033d09727a7b7b84bd16121ec9727a5066afb80b54504c925e0221f3f788939e33f0b149a466d10f49d1b6493f78a24c116243a5df72515d49c286939089392bc4f60733dbdc3ed43aea2d1b918fb47c1163dc8e43430f78f8b121df7254b8c9097a0c8582f5)
(br 144
(k 6 8 0x216f13fc25e1648c88bfe7afb1435564625dfed503d9d72f7893b2adee1573b0eb306232f1ae93c2df72523e2ad2f2826bc8e1e1ae7dc8c5ab05fef5)
(k 7 11 0xf675c4448e6b09192156424f73d7dc0414591bdc1ef5591bfe1229a3de46fb80b541ee021ecc17b9d648c87bc5ae10f64a7e919d70107b304eb87c4460956554d791a17097dc9411b09aa911113426aaa0cd5ae39d0b24c85d1e7e504aa8e749c73a0ac442e8a446aa8d609350ea9a99473a1e579a7410f655a6e34e175514b3f84b17d16578fb39a3646fd))))
(br 139
(br 96
(k 6 8 0x6496253c3419443d0e46a161aff12e23b2d5057643d1b4984cebb410915dcb5624cc3aa5c8ea1592f5)
(br 75
(k 7 11 0x3c501286f50c9a29cc92a22809eb1311a54d5750c84d6daaff1ee9f892bc4f5b5aae3dc2c5ef2911d789eb3fa1a4c1c68a4a56b24b5b1ea809e33329a1c4298a2e5ea2661c65a311b4616a8f724af13d47abff0e44c7321c6a9eab9b891d24248572f51fed518a96a6b1110f4b5ea809ee78c96b621c2523b2e9cc538f53893380bfe8a7b)
(br 68
(k 6 11 0x2264f1ccfb0a2f729299bfc4b5febb0a2cd1ce46d3f37b243ecff5d8ff66886d1487a7e379ce3dc95e29923a47592496ba3dd2546d9a23a8513f96b1545495e293)
(br 61
(k 7 10 0x43d2d14f0d1339693343e1aff2664d61f0110a43d76f511d336527395b89bdc50932273530f794d0d26f110d7f8d5494285ab3526a9993346d0f0d809711ab5d28b091aa92a6b01485ee514999ef5d2661fe1e8daedeb231ae5391d7b8d54752510b0d132a094335808514b92790b5d2266baedea1bcb1098c7672242f54750da18adc4c11d0ad792a4de33f)
(k 7 12 0xf524a7ad6c7f91b7a9ef4521a39c6f24dee1ab0d8088d1626ad75ea24cff19a9ca6a24d0b010933e93242bd44381450b3f28d1b21743498614cbc6625f12f46cde4356243880899d05eabb335391ea51c6f92bc5321ef431ef3925273c6d2621c319017390f571aa73bdc6a9fe4605dbd47a94792bc532631aa8d87a9f69918a7ab265e6f10a6691b50de224af126b019ca4e7e6d)))))
(br 134
(br 115
(k 6 8 0x14b859e24ad0b7ecc45da1210f577ec8c91a4a495e27dc6c788f1192fb9283dbed4e48c42c2e033f)
(br 127
(k 7 13 0x1aa89304aabac304eb588eb3051a3548d31842a3442ac5564cca19559997c9898313404f757123306a62f9d621e99cc442b062621e99cc5233ae02872166a8329ea429236a94d450874283b46b06928093521c96c2c90a5a99c4498a5a99a6ac189a5c85a3e236665a52d43d3352e5e10b5d4ce26d725e6a87d2156248c973ad1a25f493ac23485a4c3c2de553092f3e86525eaa9450a44cccf6a7)
(br 151
(k 7 10 0x24a8986aa26026f202306262faac44dea7da020be89bf4fb55d5c176c1227237e9f62273178887cc44b5579ac8e02870e6429762ad0b21ed60f70f42dea1edf60daab14db7a3687a7e7b78b5c608c122485558f11fa7a9e30f3ecf6a7)
(k 7 10 0x9721c8590b1faaba387b4b92326a4d5337ab04eb43c4c2ac2af5391a1d0b7e9e32518229c226c14b94e7b0bba9885608fd1fcc146a1e460c278d1ca70ca17d7678a1d570f0f189854cf67887b7dc944d5fb135591b3ec98bf616d7))))
(br 127
(k 5 6 0x7b88b34d51316aa7229cc14c65e0fb230f658b0626f5)
(k 7 11 0x23efb1e27ac3c3562629a7b3ae22f7098c74ab7883054346d270f7a90f44c8991275aadef4710e15b3da5ca714e50e825c91a877a87f444a4c24b5aaf132228d9bc7593111ac589aac7a8316ef3d8895552612444aaa123147daeb56267b7bc8c3264a48dea324628c13ae4b117dcbc4452e12e6bcb447d2e21c933252f6bc95f64fd313ac970b998a1de30b)))))))))))
(br 89
(br 115
(br 67
(br 93
(k 7 11 0x86875196132340c8b91748cce1e3175192349c426de93c5de66f26e22284bce4e286abc34528ea434cb0991abc20711436aa21abd96901a0881a6b1d099a5b357d935356071125b0d289031230d32cbc4752d495f227b358884d4997ed244b44c995fa78c961a2826714150cea6aa5c50ca9ab3257c996131f)
(br 96
(k 6 11 0x84a16af20e8ba16a32128bbdc3bd25888ab848a385c9c47e124747cc960e29688c7d170e22234b92a3a48dfb0745884c9d1f558fd3be169709ec45fa4d63b03)
(k 7 9 0x20e8b91749df6a314b49df6af065839170de32cbe0648c4ac7de28b11622c78c2c88a1afb57893c350b1f249e1a92beca2c1c47c38cd622f74bb1442484d049b4b9034247b10924b2786bed4623f4b2123be033325e26b114263ef722e28a94c351d97c0d16c9)))
(br 123
(k 7 10 0x127192498b132493a797c5895617d931f04b4489b1925ea565f3e864a8c64ad4f69f1394bc5a993018e83d9a664c9e1249492c7d2718b0388925116818fb939e2bd12544516c507545b262e8f0758484fb1622af)
(br 81
(k 7 13 0x92a7c4f9c4083d2cf149e4a8f5894a4f9f4224ce27d2e0515eabd1625a818fb938ef20e85a232560944b525a3ee4ec9479d43253e7b129819e2125999a4719394b18303097274782be972f4cc41d175e92540592612668bbc48b8c98ec0d161c45ec048ea1aef17a60c94fa6f)
(br 88
(k 6 10 0x20efd21af140cde8b20622c3aa5e1212a30a068b23c388ea977eb0410d40cce6f3e92e0962468fc250d45ed612d4d8bf0d979bd16bb)
(br 74
(k 6 11 0x37bf5019986f8190d78a2c92a163c61aaf15e93a0611640cdefd5eb04097849e3252070d45b2410b93c9602848f1116c986852eb2a0a530742ca592e78c7c0f14595e6f5ec8dfad3)
(k 7 9 0x34cbb0be274de4f90d18a92a6483a4e9327d2e7d04267ef32f95e47d0311fa5a662be4707091a6e7ef337a2c244f63ecd316b03478f94043bcfb86a032d038c750d3791d435112fc0d162ec8b1a626d7629699b5c4b4c281a6d166f0fd17b012970745abcd72f))))))
(br 107
(br 100
(k 7 12 0x12e1fc4a9165192f3f92c24484379267f23687236699467b0fe4b9469f839552d60613b909472527691a2e9586bc422e228486522284cd44fad63af70878e91b8b92703fc964e958591b28c4588b2fcbc52d598d92797a561af5)
(k 7 11 0x58c2c7a9ee1e7091f3333dd0e1bd63232d4212f9919233d4fd5096a058c961b23162438873f852a1cb137c5de2bb0f745af48b8ab1594a8a09ee3683cbc1bd2b0b7e90324e2e82ae52b54ac2dea22284c8cab21288a7deed3))
(br 123
(br 100
(br 79
(k 5 8 0x16a4d5f71b48494c2426b01999075aa131d07b8e99a4cc55c243fbed8b111a63d5f717)
(br 67
(k 7 12 0x22f010fb9a80b2a59e8a52568b17075458951c5f7356692112f1712f45bbc4b8db3562c4452a7a9a8388d35322f3d24649d23a9cd58b091233ee363ee2ef5202424999a87325d8a45d2f405ea2127f23e2ad2377a2ccb1d)
(k 7 11 0x1f56a7a87a9f63a930d2ab08b2b8d22234f1014aad480bec84bcc49df684c8cf608945c450955884a22f31093ee4f2314a34c5c8496a8bc75267f0b6405f644556202fb1f680aae5e135a7c4496c041ee4e95c25e60ea349272d3ee2e8f)))
(br 105
(k 6 9 0x4d64b112942b696c96222962e1cc9b919fc1ed1e12f88c94b523e91c24feab22e11f4706140cf63fcd56a9f)
(br 94
(k 6 8 0x8f2bc0ff5327d17968499963af10fb1117da3d2214a32a5b113f91140c38c7c40cda8f092c7c1765b2f889fd16ab)
(br 102
(k 7 12 0x4445ac8f27e231711622d2624b0958c8c2964680891a1c938ea2e48c22a6e91cd491a9612a1057c8d1145d2610950cd432a031743bec293452541ec9f525e62c6472583a222932d4744f858a3df7258bbc48083f95e69848a18e89a9267524a7d1ed3eb505ac063a4d438c943f89a9fe4ef30ff238489f4bc97a6e96cd622ab)
(k 7 10 0x21c93057c9526fb09a9378e9df551961210e3fc8d1192aac21248df28bc9407675a490748e4a2bc49de6839fe6f1d49ad44850e23a196ab2312545c8b955a9c45f69f4b892bcc9187dd4e228ba1c88a7de2019d367da387b9aa7d6a4851d038c7443c8e4a48c3fc9de70912f0ff374b66a1fc9f23e424252524b2d77c4556c5)))))
(br 119
(br 100
(br 67
(k 6 9 0x6720675aa4919238d917425d6730f3425568194145c84a22f309b203413ec8e3621317759fc24f2512b0955917425d697117237012370d9e91d23681cbe228b)
(k 7 12 0x49d0722c8d9d62aca915683ad64e8f21a11da4a4b0b18a92c1c929170d4790342d2e22281a0e93a4c86a1283a3c9190979a5c9f2108b9ce36758a92d64e4f83ae4b370eb92c1c9c92575c5c79a462d9d61e66f48cf7273f845eaf0d06f2c8ab27ce23cd0b3a8d3254ba5486a128380df01a0c6ceb8b8494fa734f89ba0f0320e8bbac499d6424f7273f90d13f0722e49de709296494a1a4b2d75c2d2ecd))
(br 90
(k 6 9 0x1e6858bb52e5e8f25425d16484feab2169f24c3f892a5a8dc0509484fa4752540c8ba3a1f637010a1c9d0342d1b34c2526cd)
(br 120
(k 7 11 0xa321ab1091a294a4aaf45591712e8b1f46f1164baacba27d46117234944491b22e470d1168dc443e50d75c5c22cafa5a370b43b1427e7646c2bd1b4392f25918b146c448b11be93258b91d81892cec3d92558c8c90933868eb46e4b17838a0a2f2d4748bc3616cd)
(k 7 11 0x2230b19a9f10945d0b66a4c868f54356226483a17412168762896c350166c8c58846daa6f40c266819bccb5511d6ac048da5e8b9176a897ccd1b0de3ec9c3db56470d0459a92d52c259aa107f11684a1dd621e063048705d21e4a10ec5849fe4e4b4f512743c944450b4252743b152eab))))
(br 131
(br 79
(k 7 10 0x2247d089578a31213881d68a8792a5d8afb12a29495095224df2566844c948f87f28caf379c58af12424863a3892128e4a0c3013c4495013ed1d9ab516a425173ac694a87d1c58a1d6b58e8fb2668b87f7da561a2544a9cc789f67f12a12b1b78895225f6a321697089518fb3982aa7e4ee134b2421c4594abecfe4bbae4ac9)
(br 87
(k 6 9 0x9914a294459123ecf14aaf6466f12e5a85ec95f6495e2f318a494448e2c52821bd7a957d838a4ac57896a930954590b6698a50885b34c5495e21c4979f32543493a5e32af4788693292f86b35f687)
(br 71
(k 7 15 0x334d3324b5058b0443b35f628c87335e2146669fcc124e21dd72f648a324e7e9d72f698c119a652d42c59af11097d9e242c8775b2490a5ed326c943064a40d271219fa06939045e99a59aa92e17b3d17b55328bd789a65a909132328d213f84beceb13b3dbc4b32501a67a417dc35929511d25e4ac959301)
(k 7 11 0xc924e9da4c9292a31864c9de61f74522278a469528a92b147eb0492b250f1f0eb3ce4a42cfb3ad261fac119252e4709439fc5a8a39292a3f50e24afb589210fb90a4c609251c5f678a1d8a48c6abed0b1e2b16693b10992bcd0b6492342da66f))))
(br 87
(br 147
(k 7 11 0x978bd8da247d8a134c39bed4a15d3237c2c5a8fe4b8def3085bcd9a19b2578879a1725282aa97a951123884d61286ddcd215c6f19e16cd7d83ac249099b0b5aa4c24a80bcd76859095090b7884961280bcc7c8c58492f86c8c909554359a5ec2df687)
(k 6 9 0x34c6692af113e3e4953361737099858d312af13347899a894f99c4fa5c8587ea2d0b212bb918fd5089528a715049921a88c95e225f250979289738b141462242e42cd10b32af5f687))
(k 7 11 0x20662a8c4a98a40c92c6d9af128428de27d901216f13ad9a971e2818fe4b81bcfa9723d4640c5192f094059ab5097998929cc39b36364cd1b7a888a16a30953f88951c6de24d480c7428e5ef581821cfe39c6c4386744a8df623b034241fca392bedd6c90977d897809e258864c0492bc52ad3)))))))
(br 93
(br 119
(br 115
(k 7 10 0x1114045291af91330d1253e8f98f88bbe511628912648d869fc88a3a86a9c8680dea584c94789570d2c9171f31d0ad9be4e45d257cc357aa310f0fa32c264a25e4d636f906592a5e1ab106d0df038e8b54961227f2f4961a21a49612975888f892a5a7b2cc254acd)
(br 85
(k 7 10 0x28c4bcba3ad2d2f5472718228296c94b52f44b47ad04b52e9b64e8f04f84a2249d09445e64dd414b5fe1219bbfc8892d84c9d4624b0f4349aa4b0921aff5883ae124947fad65a5924a8889ca232d7f8a0c7d2d79a2e269721a2248d16a929ea8697642174bd0eb9292559d5596964789254452f96c3626a7)
(br 121
(k 6 9 0x505eb13226ff4446683dbd626a523a8484259aa596a841ed1d66962242f54688d1ea8ea6b1324ab1132494b129612cd4bc3c40521478a5c84a59fdf222d2e4b44752d3785365b217fa5d1ab5)
(k 7 11 0x10d53bc49090f6685d468cd5294e21252b34295e2b14b83d54a97086a4a97588a566c3c25cba435258892d494f552bc4f61f2b512e6097a5287ac84b1a8df32d0978690d495f2f10f5ad91b2959a305630f37c5c90a26a6a224454a10d97cb5424bccd2356aff))))
(br 94
(br 115
(br 67
(k 7 12 0x52bec236928b3fc4947f8c13794b4954dfa475e30f135979534d61f0112345896cbca7236fb25b257c88b3d857c3c3abf51b14e14f2f7dcb5130d21a4d63a4f4fb8dc0c818a578889296024352d495231bc47c5996a95f317)
(k 7 12 0x71459013ea6c8d1014347cdac57c8cff488f93f5254054a05f86bfc45c8ca50611c5164067e819bd3610d53cb44065a868404ff2d92a4449487c06824947cc35019690d78a2cbb2f106458117317e85f8690d46d257c9bd36b112511b173f880a6260c0c81c6c3ed257cc3480a1a52982295257cc5cdea3))
(br 107
(k 7 9 0x116d308b8784787145cc445a5a0de89a0a9626ab22e1171355be421ca786860bf61e224c13e65a21c33a9c3e65a8b5593d44c4ce5f350b160845cce5f0d13389bf5a6ff12f86a3629c3064a8f8b853c3446c45fe08938c344b48b97c455648462a24a521a92be50efb)
(br 83
(k 7 9 0x202798496426f11e2965e877d8eb1ec87295e31725e4bc96c4c4792d97a1d5628a96b546a86f1748797c34908d54be5b117dbfc4787f8df2d4486f13660bcc79a6a6a976421ecff11a4351647aac459e246bce2611260a3c809fa789ec22e027d9e246cbd0f0f)
(k 7 10 0x45b4d1710649d2d80bec13386cbcfd0fd435830f4684687196a2d5628b1724e9099cab86597a2c7592f7c9171124f5d67114b3788a032d7da1c79846ccc4de5e4de42fb7f845c3c45a1ef1046d4dfe14a3b22c468cb5397bed0eaf))))
(br 84
(br 67
(k 7 11 0x2470f0d57d83e5aafb96bfc759477c8f93ae2e4344b5aaf921aeb7f90d354f504cdeb2d7f9eceb8787f9d4851f2fd21e6b886beca75792d51490bcdfef591a347c897c94f58782ac94f58b93124af90ea9288d7ac8daef12227c8a722e6a14e4c9ed3514e851067586845e62fb40c4b5fe81c35aae7)
(k 7 12 0xa739c4347c9e6d51e6f58b95e3e4f56b8b535433917435113fa8dce3e415e8329e8a23caf29e5f0d28afd12d4f53188857a2c3d946a7868af0f6a790b5415ef3908fb1af2d51bd5fe8d0f63ac7b8b95e6b8830d68d1ead31aeb57f9ce99))
(br 69
(br 115
(br 67
(k 7 11 0x2629292d9ec450924af13ec99a1f0111d4d53d8ba363eca6c04445fa0cb358ecc65f03081cbe3a4264613d7e8accb64b098f825c6f96c962e49492c7e36f910f8b87f0ce3d8288cafdabd16461f3492a6a5c963e43d1f8d88d0a2264ca46cc44687b17cca14f454d4a32314b7ea5a8dbe65f0d)
(k 7 10 0x26cff125369257ca6424a3fb59e68da9aa51423290d3e4de1fef9468fd495015354a3ed01222809358ec0c929255291d46be4195323c52d5587b314d546c34bb2f1f68490926a9886f9ec7498c460614228a7508b2578a6497a3e7faae1acd24a818d54962e2465f11f48ce26abfe1a2127ec0c8da3e4be4af920628a7135525b589b17e3624a9b1e25f97c34deb1))
(br 107
(k 7 10 0x3f4f90de448f60defb7c8c13e51a4bc92bc492a5af93d54b171fa7a96a44cf55281edfb1310f86cbd1aff25a7d925315e24bca3a5ef125aff09e38be62644d1f43d4710d445f72f10d97bfe42ab0f999a263d497bfe1e3e4ff21a7ccbdf6294a1be4908468df31868fb1bdf32f788f53ecff1fe97c348f9139792f7fbe55687)
(br 127
(br 67
(k 7 10 0x3f4516ae22653d554597c341fb3181a42304979ee1b0f1ea44dfa3f4a2d5e1a3d47ac8444dfa7ac0c94a630d878908889d48d86d1444cb97a9112361ac196a5c2833147dfa7a846bd642263132af1f7c8f927a889ec48cf633a668d11a328a29965b2f86aac968f59089192d80d5c998db2f86886a5a90d5c86cbdf2fb)
(k 7 11 0x2c487abc7d962226f95599c1f2fb43d32285631711a5292345daa1038fbf443d2d8bbd4388bf0d58911247012224b5ab0d6682ae1b2d0de435563d9c43e50d5588f3d9e6f589888b3410b5746a230d1722e4999c8b923f1379bd4868719ea62334b1ad838cb523a4972d590a5c3e556294484f697aac798b53d43eb56424365e8d2e82965e3daad9aa7))
(k 7 11 0x21a12f251f6789c5f2870ab2270305f559130beab305e7214b83ce26979ec0e25f9093548497c3626ab53931355250f34bbec92bc450e8e305e612eb925a8d91bd44c4f6486863f53597c0c55d43a387ea0253a364611aa797c350f0f1620f6f54048e9eb033050e2d44bcba89a348999aa50f9295f648c3d94b0f46a1d4f17))))
(br 124
(br 49
(k 7 11 0x23487096a95f72f07aa1e4621e3e97abc47d564944fe4b099192d14e43bee5e25e92bc43fbee2ed703fc8d324689911b594d41fd325d97821296c963e9724a4d9066f5891b52c4750a2971f4be4a45d8b2324e8d892a44898b853c342b72d92c5e5e214c511250d23258fd648f92f4d94f3543b9c35c97b5884a5cf61321fdf653c365e3d44f52ed590886d5cfd1fa8d10945d2f2d212e712d97bed0eff)
(k 7 11 0x7da1c19d0e10e6f0af4fd2e999183552f17969135a8979630d24258c5c4bd2d86a2e877dbfc495434ca2e49517968992c219e272518a92c5de208792c344790f177db5c1fc83529251ed321fcab16a48c5d92a665e26486a36fb40c4c8de0f360cf54b174391b117439070d25a8d8878bc9562e7))
(k 7 9 0x1423d68210ec18796a264d51aa9769bfc5291e2d490b4dfe34cf13d9623c50ed712e5293209b529327f978a526c4c899339fd9a0defd12e41c356214d80b544f62250636fd2224f4de9ac7493a3697c350ee7))))))
(br 87
(br 94
(br 125
(br 134
(k 7 13 0x19d2a49dae2348b839bc23446b052342c4abe64e484ab9827ca55ae11b27243232430b83a4c0c2832766f83a7c4a906404aaa5483938a311a378e6955388d11665296aaa4e556426f24293a0e0eff0399f275d2ca97f9673e64e0837fa5e4f2a68595997d2c3aaa485a4697bc60e8712d13d41c9df246d2729697cb512e7)
(br 126
(k 6 9 0x47e0f5327e9a935b3a54859ce83a8c14a737992546dce4f92b06b93cfcde24e6f19487d4d0f2f2464a511a98a548e6af7)
(k 7 13 0x3fce32111a4190738c444bd4a083aac2df225e7bd4c3dc87329233ac834dceb5515544b1421c83a9a962242d2f0e6488c2a580cb4978294899b9ae7ba7c3793e43cbe233507a8d879d2d274191b2821b4a24988324c7b4b49cde49e1648d0b12b4fcde85c3e0221c43cbc41e430b0ea184308ce891d6aa96a7e2325)))
(br 120
(k 6 11 0x7ec1c878f93ac86c3d0e43d0d739ee2ba7105192a7194a4648e5efd1ce8594b97a470d83a2c75a1a2470d83843c34e252891c352aa7)
(br 115
(k 7 11 0x10620cd70110f46dfa1ae0212f35c063a12a4394693bf435c06826f1011470da590f9c90d21b0114b83a364f1064890f3910d4a86b4894727378f743498a1a254acaba839bca535c04c32521a8e9061848312a7f4da9c494e2404fd1fb2524683c750d46c9e06f41d0b35a1b013087b9d5528b)
(k 7 11 0x354c5379e70720eff06122e0e4454e7e88390735cdf3324e3fceb30a9e1a95037a4d4e47c88b1516f714e28a629c4730eaa945a1c7f9e642c53bad0e3acf33f48f107a58c293c352a22c48ce63554e3148ec1ceb45bdc7e83aeab233fe1a9546c3c51d260df270df0780848e0e6f7e89b1ac18e0e8309b839bdfed3))))
(br 102
(br 79
(k 7 11 0x184a508e91b9abdcc28941c8583aa24496166996a5c404d610677cd4628fd4266b3736a849289fa63418d9311df0f42d078e88b49441cae221a45924a89236a1142ef8491b21e8dbbc92c1c96a12ff86b9c3a83ac1ca53082a8ef3aa2c338d72520e869bd12f12024066247d0143c8fbfd0b4b87fc860eb5)
(br 119
(k 7 10 0x25d075ac245092f0b1425abfc9288b8ea1ae70a791883b9d238da16266e71fe9712e435ce50c8d168710d7388491b86b9d121ce5ad0c45b14236e792c36464348b42d2e9320e858a1808a1065928838db9e12a5)
(br 84
(k 6 10 0x86b9c1ad0b0ea8b4b942435ce4944a9553ac344bce74488fa1ef339d2e43647357da1c7994e43d0b4b84953f4b9a493a7f0b7d92b2630b46c7d93598c447f9274b51b7dc35ce93)
(br 74
(k 7 11 0x1113c4b516a0fd739acfb918f139d1293092995f642de23f4329071173a948796a25cb57f8b509916469aaa1c9f912937d90f42c42d0f0778c848588b7f835bfe1e12e919232870b0cb2f83a1c9f9273fd12937d895a46fb12e21689264879188783d5443995ce12f8389922646870e744a4de30d)
(k 6 10 0x21c7d92f265e30727a5a9f6ff08725e85bec97a16f183883194a1096d4c992292d8592d6aa5dfe2468d9c48da244b87150a1c6a8f192a65cf0d)))))
(br 98
(br 79
(br 123
(k 6 10 0x44487a3a39c54d3b4bbee2224aa1a5e133509ba96132b0b51f678a360e11145dad3b3fd2e11697037cbeaafb222f144c841bcb583a12f9)
(k 7 10 0x8dbc41167178c1cff20e2265e41dfefb1ce839fe236d716a78c1c4bbfe4220e8b26e508a578a265e6b0a58e6a11077fa169784883a1e970e2a14588923e87a5c4b846c460e7fc841cc837fc343894a9a9217fbe5f6871119b9116b92511b214360e3e47ca43075a90d42c51e428688992c1de2a3))
(br 119
(k 6 8 0x2d45abfcf728c73a2ca52123c491a5d165a8b551a4c91a36758a125e1239c32922f112338a5c234e625c86a0f2338a851687)
(k 7 10 0x1070a383c2c2469712ef138a1c3ec44bc61e3c60e930a38590f3ecf149841d2eeb3ec8fa0e97bc50e4bd1b10ef173c340ff24b077d96b214981ce89a089328bed0e28490a4c2d6428d24a26ea184a1cc620f2342ce71e21e2891c60e73a4c48ce750a1c508b24f486bc47bc8ce738a3516f9)))
(br 96
(br 119
(k 5 7 0x1ff0d10b4b8a373a9493a164684364696a2d2e06552c24a5c45ce87)
(br 124
(k 7 12 0x75022e0e75929217a90d4abec8da3a1ee7592b9c8e8f79292ab50ea9684989537c95f646c164de3a8db2573a9441cc647d074592d8585550792d2c4960e8b24b1b73a1c5296a23e47e3ab545891c352a8d)
(k 7 12 0xf50754b96a9305ac1e3a8d12e3fd0e21d1b0d03d4fd97a166f7d9ce2d4e74983ee8a9e9c51a1f6930ff5abd6423fd0b43c7da4c389d61d73316741cc3097f845bfe1e28b114a44acde48526555fe891fe3fc93908ff24e52717da361a95)))
(k 7 13 0x26475a0e9309323646f526275a7c7d91d789073fc43c3daa3f46b873c951275a4c7a8235eb0f34dab214a890a0cfb1fe8b06bc94fb4a9ee3d43d4f3879fe83b5642931ce8754890ad44ba1c809231ce91a9e228d7788ec1c495e225df7111ce4ad357dbf4283212341c46d458d64aa5e1e21e83c7511495ce1ef070db015ab553eb9)))))
(br 83
(br 94
(br 66
(br 120
(k 6 8 0x98c4c9fa464be6294c3d110f74fcf9222ebaa90309381c5c4988b8990f0f98c749187b3acaa25475ac4ce2671722291cbc498438f77591c3d164843ae92a2891d14c2952463e88b2fac67f0d)
(br 115
(k 6 10 0x7b4392a24a9ac042c6562c67efd2dc3c4d5297e90786a3b032261ecaa2767d9bc7b9fa8c4688d3084c54586a3a8d3883dc4c8732a2c4d5297e9130cb179288d15191d563af7)
(br 125
(k 6 10 0x8b9fe87a429792f7bc442430727e51c5d0f11155bdca24fd273acf71d6608f70f32c947b8799354fe5e7b8789fca60efd27697a461d6608f6654a8aab041cca28b588433ac8b4386f45c37bfd470d)
(k 7 10 0x979fe9fa2c86bac07b2cd563af707f19dfe15388860c463b55222d77b88b03dcfe1a7fbac445ae0f38ec4c9792f3be3b11aabde46ab03dc8cff3ce2622c759e6c1588989aefd0b2b4c3489962223250de88c75ee511163d911434a1c747bc95d64947fc358265558ef3cc48d11aa923a4bdc839ff0d20e3dbf51b0f))))
(br 69
(br 56
(br 106
(k 5 8 0x41cff3dc7b9ff2d10d5594b46c3c4750da5b9c25f073fe66445ee45e5a4b61efb)
(k 7 11 0x8321eab1e6c91f63cc73d2e5a35cf743d2f1ec3ee5ae79a90745cff0bb2f25e7fa0e871e26b9f6f7a29942070d73881c359222e83a1cf77887b90e9f4bcff7d84365aab21a40e62e70eb81bec919033db266a5524a1ff4543c87aac87a06e7206c922e41e46246871f2ab1ee5ef1869170872ac9f2f12986a6a92c3c39bfdf695))
(k 7 10 0x61152146589eca2354759fc3dcb1a28f76a9ecc28d0ba40c61144f64185d1ee4d6067b5585d1255298592891e63fc7993c498f6f721e5a25f133e47ba5f11226f1528f321e23d0f0f643cbccafb051aea7230b9c43e5e22f2143df643de6c99281851b0f1ee87a5efb0f730b9daa7d))
(br 81
(k 6 10 0x44481a7f0727e4787c983274fcdf1718296a7e4186f5152d25a8ba22d546bfc38bc42a91a0e21a4df0d30449de64365e7b4ab247e87f9f8957c895608551f445daa8d13581a54f6e7)
(br 63
(k 7 11 0xf139c8d25e2a8eb9692d3ad82ab1e2798f355c842ac92b247390624f0d55cb5125d0c910d73c0c3266b0f3d832c3d364bc59434f1202789fe35555435df270ab03558919fe87a6e93aacf175a1c27e3a7895523ac93c4a29aa8d3d9134951d3c53626f114d488b5423a889651a12530c443563a8896513551128f55bdc3dd03738f741d0124e81c3592222919640eb3dcfce230c35e295)
(k 6 9 0x3dc21e7bc95367d2241bcf62067b64a541ef174787ba066f9790d7f8f325efb21aff12f86a3b0323af7649cc44935818871f4890e6339ee1e2343551a87758731ce648d5469edeea9)))))
(br 100
(br 74
(br 134
(br 131
(k 7 11 0x12f48c92b9c998ff93a073b2669392f8793b242ff9f93b8493b29ea493baacbe067b0ba348a1855aac85254494d15d94a9b5b12939d0c4bcff908a994d543f91727ce73d2c8518e72950cacc9484a7e1ce6693cf4e2fb0a4c8d2519a1ed532925e9193f7fc84b221f29292acc94e29b)
(br 96
(k 5 7 0x7d95c398a31cd0337cbc8792f48dde24f49149514b26729294d0dfe7b)
(br 75
(k 5 8 0xde1ff3f48c779437f9ccf659091a6d1a558ff43d2748cf6711563fcf669)
(k 7 11 0x739fc38a2c9992f25ea9878fb9390f3fce70fb94aaa73cbe063fd2726a90c3e464a494b9c45c8c919164a546ff0fe45947250593f8819e2594592740d461369a9945d1a481921779f678965532f9f9ec3f91724f43292aaa6b2f4e87b45873cbda61de7fccca99ce7f8e797c3c698ff4ec9c9087b2ad5539e5f03a6893a1e9d22c39de2d3918819ec8b0e73fcf6a324673a2e1bc2e8aa7b979fe7e89))))
(k 7 14 0x2133d213352242430734a3c41e5222e4851783cf6121ef351ef3d8896426a7b41e123de220849c6568bcf602fb1070f7271273dd0e1222c41c9777c25e61533dc3c4d93f3dc1de203dc9ddf0924e8bc04328e7116f33c4b234c3c938e74ecb612f3f3dc1d1e48c84bcdae1cf091e697a7f0704be4295d3497cfcf652879d8d27449830f21e93a7e1a67f1cd4a60c5df7250d224b176b844cd492c5df6f5))
(br 84
(k 7 11 0x3d5fe739fc7309f21c39165167d10d13587c0445bfcf508d45bdcbf2324a235ea9709b3ee4b0714526b116684cdde9fc1c66a46798f127efb97c3e4a08728e8a9a95457ce71df23a29271173f1649b669961a28c2a9357bc3c4bcf33ec4dea7b)
(br 79
(k 6 10 0x10f3ec7dc1c3ed353d4a514a7ac0cfe154819eb3129516871492629c8894c65f350f61ee0eb58e897cd4819494d65f1d45deaf71253d82a9ecd24848787f83c94fa1ec3d94a7f2064d62e7fa2d12cd)
(br 69
(br 134
(k 7 11 0xcd38aac5199a3366a7b11a0cd5590e7123646234979f43fea6713d91d39c13c7f97aac5199a7b449547f9e23fce71572f8192f1748727ecd919032068727ecd3d881a1d826507d43838aac46a1c28de24d47d819ee5ef5)
(k 7 10 0x4247bc4421def0f0fa475252cc4c4bc73cd6227a877aac21ed6518889649ccd4f6e71353050e1c5562aa59065aaa63353dcbe3b0311d3891d3e838cd49ac8c7ab050e0e2b53d4974683e91a79a5ef53354b170f625f1d23a3dad443e5e8b90f79c94fa1de4f5ee8b87b97c751a0ab3501ec8af187c951321))
(k 7 10 0x1032967321aa59fc0f5938c187cd51e25c558f6c186c4c25d0f40d078e87d18289928654961b2103dc9d0f479253e881a1e84a3a7320687a6a39e127ba189a9ed070fe4bc961acd0f65290d495121ec21e1a73608499f48d5a843a344d61a41c55c3e4a893f846ad48bc944756a26c7b112ab92c4c3d956f7091a1e83c94a53db352e59)))))
(br 96
(br 74
(k 7 10 0x1172308bc94f5919ec3d88b1ae869ee46b10ff3d88b9cc7b5290d1fa24e1b551ea92d04de1ed1707baac344ad1792a94cafb1093da8212e7b329234ac88c0dfae722e738869bd620e74149b4c7c9eab5)
(br 69
(k 7 11 0xd305d90c3c39e26850b29091d3e49fa0e879ff213ead43f43ebd626a521a08b0f16a7a976420f9928858ed547fcc43d51d42a3c978bb0d89aac819fe24281a1a718787ca3a8523b0373a1c0ab86a4b2d21e43cff7dbd4e2294f53e887c744861e7dbd4879a67dc350ab1)
(k 7 11 0x52cf490bee7e970b17d9565ac9c5a9ce7dc0c1572725c8996243c3e4a1571340c9a92790c3dea1ec58c3c28f278787f25e5aab8683d96a738eb0b59a9f244dcf0912f7bc4557250eb2869ac3c49d2f3f92f2d55c34b2ef)))
(br 102
(k 7 9 0x6531c3445d2f0f1464ba12e70b2f10fa529e243ce710790a1af142a7c42886bfd5645cff7d828c3413f7fcb61a717387d2421461a8578a2c4d62e7f9522a5263fc50c1ff433d9a6129555845dee81861879ec22e8e7fc1c19c698ebad3eb5)
(k 7 14 0x206809078eb9c3ad074a90f41d529312a81aac4750f45dee4750f45dd69f1ea2ae3a20278c941eed343d269ac74f504f468fb4387d58b562e1feab2c47aa34445237ba0e2361e7fb56424444852e1c517432228ea427d20e1168d88965de11a8b1f62ae1eb1046c3daa5ac848e8fb11a7f6a890c1ceb5abdd3e1079f92187a4c9288925c8d7eb5c7d8f71ef551ee7dcb44b5fe7b9f68d88b5552b9)))))
(br 85
(br 119
(br 98
(br 67
(k 7 10 0x1830f1d63f888a1b275192e25ca31b58248d0f247117bc941950a1954225c8593989bac4e52d89bdc496230f38a2c8787f1e65193e9626b0f3ad0a4b5370e236c944a4e3434b8852869728296a8ca187f799b64f09)
(k 7 14 0x73a2c7f1d6103979fe6e12f504da222ff13b2f279fe4e08f379fe5d4bc844585a9b426af925b0944525798888de5e7f9385b0a587a2c295034596a929fdce43ceb0da8f0e35713588a4aa54bc4c207093f8853785aa125e9fe4e1bcaf9fe4f9c52ea323a133392464792f258989cc761e1169918291c96220f93ad6a96c94529824b89796c4612f7))
(br 96
(br 134
(k 6 8 0x84c3c28e4a494ff271d687a4e43d278488540d16872463fc879694326b2d848c921e851234b62649d0e589964a97)
(k 7 10 0x73a4e0ff8f9c52f095acb487a062832110e4bcb51644c3f91f215abd44ae12215110de438eb3fc24b24450b43c444eb8592784a1e87a18939ce7b9fc4461e7b836a964e45a1c4383d94452cb443d0cb2978f8a51eef542c759ef1125a28c5ac9dcf0914a9a9277a836a1cf788c3d1f25))
(br 94
(k 5 8 0x40c439fc8ea8c4790e428877592d3f838cb5460d2912141d661889fc428ff1f23def25)
(k 7 11 0x43c85a063dcb28b202b509544d3f459d60eb909fe6e21a4bc84c950d909fe4e1d63fc945282274742c95d70924a818652152575a2d0e2127f21447d238890197a2cf52d5ee10e3d88547a871d2267bbd40d249ce3094ac3410b092ca1a222f342e420e28b11242a3c3ad3f45a12594362622c0ae85349431434295ce3094ac952ec9))))
(br 107
(br 94
(k 7 10 0x7dc44999f6fd1f70d1f6698f97bc9419dfa2629fc85f60cf0d13137847c4e4afd69888bf51d13588bec4fca548e1e27e23257ba143e52a0de910a5a5b2f37a243ecf6448ff7c9c49e0df0d12f87a42fb3cc3789e4abf497a7e52bdcc22552127e99c4c4d50d7d8877ec3c44dfa92935496221130f8ebdd0a8b)
(br 124
(k 5 8 0x84a1407143c26861e27192a5c3fe12a31257d9ee8fa1a85827cbc37d0492bc6268b)
(br 79
(k 6 10 0x3fe63211fe38cfc3fe421f686a1c7d9ff21628ff64a5c88864c3444c45f612162c4496896a127164c35fea30c98484969ac525a2149764cd622f71fe445097b90b4256ad3)
(k 7 13 0xff12d7b821e6a88c3d0b4bdf6445e2c50ff2f8ff3ce260f68592b241e297c3d0b928f73ce3ab912f495f60f72f78892becf522225a8927e7b1b65ef164c342224bd2387bc451833c4c4a5353da5e46c3d0b45bf57212f0921e9f94afb12f48e1ef108b87bd41ed463c5164bc359295))))
(br 115
(br 94
(k 6 9 0x10f474479221c54643c25bdd0a0a37e86b28e02405ee7f30c9424f0d51a06fb0869f2715883dcda910da894784891238c4c14b2d809e25d28cfe2c42f8da912268fa1e42a064c4f9789c50e8b)
(k 7 12 0x85a1e7f8cd888f721eb909ecce2287892c45eec52223fd0f84b366a9f24a4c53f4590f10f78a2d8b0d09f05f98a3e3a3ecb55c893c243d8ff3f1fa5acc4a566827d2f7d93144d17110cd4bdf64bd1345c34669117b88925e5f26a44e227b45c758a11145bf421c8f45c75830327a8fa2647cf70fe4788b8fc4e4a424b510a8b11644d6a938e87bc743ee4f0d13225c7f5a89ac0c1c66af70bf3345c4d8af9))
(br 123
(br 79
(k 7 10 0xf525f553ed373549494d7a8d57cc7c6688f5e875cd5924d48f9bc1c5aab512f8fa02c981c7425c2866e6d6684766e8fb54959379a9474d67e1369dcddf325629930909b3791d648851925a984325f68719a2d4fb36a6c8fa4a7dbae6a4d495a62fd256f57fc3c4842a93166cd59223e1fe899ba6205142d564b3513b7da3e929250e2378db37adc858a4f52547d3b08f429168923e26a857dbad7b11)
(br 94
(k 7 10 0x2aa8fc0c87c948880e33588a16a644606fb18a12181cbc78c3df61943d9d6495f2718fa2c1c43891313629033c63e4b4a788b8f84d94a6187832a2e2355929fc43d11a791d808891b55d89911223551170f1172d9290f12b112232510388c05f68f)
(k 7 12 0x11f2524a47ad492879cd52584b14314c93d90923e3365efb438f53146698b111f680cbc3291d4d56ad53f84d5aab547c0c7a8d58992f8891f4fca7cbc9713147d928720289a3e3a097d553123e3ac9246444eb979114792f1128f258969e22361e899c50ec511f3fd2e6aae64212591c243c53925c8791c4df28b0f56486496a6b3ec669ab1f4b8cd2027ab251e95)))
(br 127
(br 75
(k 7 10 0x18a66c451f13f66888b343ed1f5cbd51623ecd27a8fa6ec54fc84484b144d8243c38cb58a314445161a6129564c3421a7a9f67121a7ec4d1613d84d0d8af91ea2423d50d89a2d8250c94a26f56492144d8b03)
(br 67
(k 7 10 0xcd48c66bac75884bad8af909690d42bac96a4293a8df6bd1d61f2c5336129f1925e87ad058233613031f2296f51961a4359228a9a9c57a2270d324324e232af50a11b0d172242899b682f521abd12a7ab260623e7dc8475c359a8b)
(k 6 12 0x9fa066d14181b045892a3ed7a50606215037cd5c6299a5a8c57c8cd3252a202a35ec9ca18fe6983d49586b240fb2a9c46d4592abd20623546c526e3252a58a1443487a6e6d9f92175b34ce9f)))
(br 79
(k 7 10 0x1166d12a8910a45bac2f8cd192334da9b17e7e1e27dc84b10fe4950acd9882166a2164a95172b110acd7599c758cd18a8b10a62bec45ae66a31418a7145af6221d70912938a2c629ea8688592bed92870b10c2959a8f39083ec5f88c858a22287223216489a90164d4c90c459a97)
(k 6 8 0x3d45f3247a9f61f67143b14282457a9aab91aa424fb669ea950f53ed82648c94ac343ed2a4591312b0d3d59244d8a2c52144d8303)))))))
(br 105
(br 79
(br 94
(k 7 11 0x92bae2e1c46d225aefb21a9a9aaff1ae92886bae2e3f48bc3464c950a951f68190d7f8f18b86d73875c343fd3739e62fd21af142ac42947dbae2290892c2c869fb1b738809e2404f12fcc478a9486883495f6eb8ba8c9591d8091d0eb2967a80c46662030f4844d555405124dd4a4b53575c45f622c809ec80bec9ea94eb8b86121e8ba232d085226223d15b22eeb889464af7)
(br 100
(k 7 11 0x4d4b51e222e897dc948d834897c34e2fb6b87ac35fe3fc9724a892947dbae2ea311b6b8eb39cd745e4a0f192b9c348711a67e36912d745c9786a543ec22cfb9ac3dea22297cc44fcbe8f9ae9711f8895b979ec23f358888597bae3af7)
(k 6 12 0x81b5ce712147606f70929eca4c0dee35c2428ea6c7b87a06f77a88ba544962e4963af780cfc4bdfe22f013fd46242ff40c8bc0492a5f1d7bcc47fa2e26a8bc24499259ac75eeeb)))
(br 75
(br 100
(k 6 10 0x1ec89a150d3d41cf0d26a92c5e263fe4222e853d5ee8b1ce22d457f83ac1e4a42c89bfdeaa91fe859179291704f529a1c24f622f0737bfc1ed078492792b9e1a95)
(k 7 12 0x107918d535e167fa2c92837bdcb16a8d5294b123a37bde8a5143ec30a95e3254ac5c3d51a3fd26a906ac5cf645d2623b1773844d16fd242f57fc0c7387aa96263d4ff908fd39c86bfd623f4554aa9edfe48d171292dea1a2f4923e91a4e90d14e21234dd24c2ff46c352ac1))
(br 81
(k 7 11 0x3c44bcff90a2e9525e7f939214f18baf44352a5497a2a4bd498bd7b92110790a54a906f459217daf5fe8f1823c4fe869251e244a0f0d4a95244d411fa7ba0f250a578c5c1827545a3c46dfa45e023c61a4950d23a92cfd17839bd7ae721a499ce26689b25217f886bfcf18b841c94b061a8d10786b9c0fb979fec986a2e7b21a8ba4d2a24d52d7)
(br 115
(k 6 9 0x12a58a2ca90956491d5ac0c476060fd4067e25491819be820953dcff3f928b11b47ea9406f7ec96d6496a7070f72bafd2033921af137c8d16bd)
(k 7 10 0x548fb5ecbc24257459524857aff1aa4587fa5eb58188b0839be461ee5f255e83d91d49c0ca9125499febd47bdc4996a485163255243464a1b2f0fe930c92d4f63243ecf646b04ceff10708d7fa5ec186890a373b819bd2a40c91c1c92c4410a4f97bec7b86f97bf452a6a1bc4a8e28b7e8710de1be0e9586bfd7ad7)))))
(br 79
(br 100
(k 7 11 0x7a9fe7d8fb9fa2c8390d09586c85fe971219288b494958690d7a8a52b27b27e4494b1722c3da0e737dc6c2561a8e91d2124ac36430307b296367a9258382f8e31d11684c348da2ef581896c24f50e24252b0d7f89ac45213d446d3f3d8890aa7b4ac3421a84cfcf652c95f6a311b7aa424d50784845bec9095f25d370da42bee6ac58891f4ac7b46c40e629bc45092125ac1e3af7)
(br 94
(k 5 8 0x1ee469cc214891c49e7b91a8b0869257ec6cfe21d16e7)
(br 98
(k 7 11 0x11145bc47d87dc46a67f8f697135819f67fad4458fe46837a2c7f7888b7393f41c9ac0d6a49490a4b074b9ac0e63fbec9aa1ae722e86bc63624afb20e7f9f7334ba1c8b90d8d91b425113e50d7d8ff2223fe424253f92bed2e4250341cff5aa8c8491d4254220f1d2964ba0f095a892c1c92c45e21559ac8425e424bc979ac45f6f7)
(k 6 8 0x7b87bc4446c6dfafb08da8c51c0e3a24a7f10e4aa5c92a3a8da8dfae70a58da228b9038e8839ee3f9bc83a5e4af1045c1e4a40c83bde3ab5))))
(br 81
(k 7 12 0xa597bc454b9cb50a53ed2523a8987592be48ec0dce5a83fe1a8d24ae72d52ac107ac5d6a3cc2dc5c4351a23cbde211b2f24af324df6c50f53dcfb9789fc5d262127a9e27dc5de67f8fb0ff03435ce4fc21b039fb9c3ecf186cbc1cf3f40e1aff3d888a12f32569fa2efb3d47d84fdf72f3d897a6a8910349df6849edce213072128d1f6849edff0d4a85a916ff22286a4a9712a24c8792c1d52c9)
(br 94
(k 6 9 0x23a88bdc21486a55830f1fe8b099cb422d2b0d7fb243f61e46d1d81838a1c9545b9c9a88b216628690f3dd033e47b90efd9b822cde46c97c3d0333c352a46cf72a63d92185c3e4afb)
(k 7 11 0xf5234fb2d45891a7dc34469f65ac0c42c46bfd234b890bd449963257dbe492a1a468fd3d50d0ff1861a8d87886a066f294930949c61a8d7d96a9510e908f781878a433f031a1dff3340c919e2f77cb140f197a1e1a4964249492c84929ea8754887a16798c14fdf72111b81bd44e8ff3f90307a32cfc9d3d8730f7031297d9c58255c7b212ff4bc352ac9)))))))))))
(br 106
(br 95
(br 124
(br 80
(br 128
(k 6 8 0x8bc9c45d17152468b917938a334c8b8a9748b88bcf64e8d8a334c378a34cc6c7fabc97a2e8b8aa348ba5e45cfb1f72f9381ce5e93d24a5cc6370d)
(br 79
(k 5 8 0x9796c342ba9ccf52d7bc5c69c541e5a63388d1f486935160b5abcbcf721b4745ce71b)
(br 72
(k 6 10 0x53a2f2d14f0d1263ecc314961bf425d27a4c34ea1bc5264efb29d1a3e9dc2727b2ad279e8af15e339a7490f71b8688dd04a715e4364e44dee8db0dfa9511722ef708d176931b3989e9747d9ca2a8b)
(br 149
(k 7 11 0xb51cc8b8ee42d173fcae254dea321a5a839a34de46d86af16a45ca70d616a933b88d37955461ee8bce51545822f3d7ba2cb525e7fa2ea33992d43445a34ab236c3579647ea5a8d90b1fb1346e7221a96c2c7da1aff9390b48cab30e2a67)
(k 7 10 0x9396ad421cb646d0d61abc46c9e4b47dc364ea32268b8a4cb50d8d8a4cb5f6730a4cb5f6186fd1872d85a5c0fe4bcdcef0a31fc97858978bd265a14713132518c3578c34bc2dfa1d43a8fb9e9341df0b9890ba488b3ee7a5d0ab22e262467f8ca9930e16fd23628c974c9f4cf39)))))
(br 90
(k 5 7 0xa30ea3dd069723e8b9177b873185398da7c9c8614193e1064bc2e9b3102686b9bc551b01)
(br 76
(br 93
(k 7 10 0x21a7ec4c51d3e404c526b0d43c6c2ce5e0db355586d21a632ce47270434ca875984d64e6d558c50db251c53f1f0da27a98a1c49d1bbead66f48d1a1bd270df051672386c5c14e6311f8aa7d1a369fa2971510691a569ac2453c9e1aff)
(br 75
(k 5 9 0x859f47e90b3f493c368e7512538a443ea0c15f2346c048ba3e485fe9f)
(br 147
(k 6 9 0x195412d2a098628cc3a387ea8dff2b0ff21b475190d579d44953d38a441fcaf9e8296af28ec22bca3a89e61a2acaf28d1b01)
(k 7 12 0xaf15e51cdc8711f55bdc578d37e8d38493123e246273d405ee504a388d80d344fcd636424af4fc7eb4c62a02f7ae838abc12aa32bd1a7ecdc57a1c4f91b80bde96611174595e3dc4aabcda122d31fc2a9173fd131ea8cfa44d1f7ece41a61e5467d92a1a11a27cfaa362848cff579b47fa360315))))
(br 94
(br 72
(k 6 9 0x34c4e62ef70969c64a5261a436031b2eea5893c3486c5cde3e87dc347d84bcdf15a0c04b2a310d4064e27a92c4deeab11b61a1a494e246d1f4352aaf)
(k 7 11 0xa3146578a322d3e4b51549d4f0d15e504fb28f175188ba2d3ec5057cf64e8d93d15e4d1c62b01146578e22cc59a2c29721bc8aac34b250602a321680a1aaf309211258d9cc7ea367bd2c86a4a28b2595c9cf29510122d564048b5388aa368ba2d3e89))
(br 98
(k 7 11 0x1b576ab105868933ea8c4251b454fa1770536a7c436364364e55849e570d5193d2121e6364252795c355e28d3e9522e2127da2f470d22c884bfc6f30cad2a45d163dc519172b12725aed562168d9ee8b1559b9764550d95c255e2368a84b13784bfcc2a31098f83892e2e455097faed3e8d)
(k 7 11 0x6d14e7d0459f70b45e5af508153843926a724eaba48fa15c5264e7b24caf2ac91832d264e3fc938bb2ed265aa72cc34579568d0f70eb474993724b278590d7f90d8b87d0871ee26fd2567e92b93c354e09393cad66256aac2492c2ca396924c8d958439ff09aac355e95))))))
(br 119
(br 128
(br 80
(k 7 11 0x16bae857a9c3da2e3225e91cfcaf46c8b9fe91a5e8b8aa3410b6b4be662ae4e48c7b7b8b324c37d04a4c8e371d1278c86f49cf78b8439749322e6f8d91ba68811ed270f6f72464bd2337c6e3a3fc5912f45e72818ab34918a6c8e1e1ec55cbe4e1ac97a2c7b9993324e9945e370d)
(br 89
(k 6 11 0x8b94b4cc24c7b9d9572545e4e0f4a0b36369515e1b68215d868db27454f29904993e594093d47532b5)
(br 134
(k 6 9 0x22ca324648e4a9523655933519154cd5e03fc8d279f9ec33a254ebd2460af55c8e1e28caf15eab93a362ac4bd56791fe15f4d91a362a99)
(br 152
(k 6 9 0xf6a71335195e4554e8d08799d4e890bd5384f9b4bd4483695e8b0fe4b95e16516a746ae44993e2d63693d2cae48a92f46e7a7146ad43dd1b42a2a468b52bcda99)
(k 7 11 0x13e31a2cab14e55c8c22d566d1568908b5594139d463dc9da473f539ec132af0997baae4618c5186d234cd9b9e457b9e2a2d446ae52e1565193e4bae457873c5546bd11525e3a2acda46a644c94b46e2a4bad6ce6b2669382d632ff42d2e0733d88d45a9c859162449935abc7baae4755)))))
(br 134
(br 135
(k 6 8 0x1174723625c45a84a73dc8c4b94345a3717093a64a79a84892a4cabc3ba2e8e07757a648b29e46ab)
(k 7 11 0x2cd2a49932af216a31622649559a2c969239992328c51cb445cce8e8312760a7e4be2a45455b053f96893a66af24e28cab96b0448d0b459573fa38c125c918939d8f630557271fe1ee4733aaa44a587fa5c7f9ec7fa2e6655d3b2a317276e78da7c12f3f4c83d93e43a2d3b998e724a93142539ec53932ab939271464c91750b9e371d))
(br 122
(k 7 11 0x938589428b2ac58939509edef2303d9f54e51956c1266938a38992d49e32ff24a8b82663b3745e370b055cd4f61268b182aba3822ed6973049890250e6a7b8b92d4945886d4c8259ed433185822d625094e6309745a36931164b93110a7d538adc74adcb5427b03dbdd1653aae470f)
(br 127
(k 6 9 0x28c4ad1a66abc4ba2f2d0ea29caf2aa5069aa395c9c1834b518c157857a9e4f1127a52c99a2d3e0a5c65467d12e09a811f54657ae44cd1657a867315)
(br 133
(k 7 12 0x12145425e4a25e4249439d464bce62b4b1464b8991ce8b28e225cea30f6978e873a8c314488ce25a85ce8b13150a6424e628cad62b3f0314a1a7c552545c5193245542e79c8931cea305a9be6262a6498a92a18ec6c534498b94bc756226262a1c9909543c95562d425c8b43c742595943c554251c97264988978cad44c44892f433898a4ac955f0f)
(k 6 8 0x48c538c5519427b14298a4c0f6a19caac22ed68d856d6331262a13d844dac7b55c3c559120f6a72ad8211653a4cab0ae9f6629f5c89f2ad8b11))))))
(br 89
(br 128
(br 80
(k 7 10 0x48d3261c2c1cc87998a373bec3793e2248121a776185d4350e0deaf21c33b0e6f1b0b530e16334fd15727c35f621c7da826f29286b0e372724e39893a36699cc972e89fc552724e1bce71b8e89749d158697727e939bd9b17)
(br 74
(k 7 9 0x6721c9b9234667f0b14642d5ee70e627cce438fd07abd1463cb366f1b13b1ec8b46d7a14645ccc3cc6d9b17282518d33c95d5051730c45cdea328237986af5e89e9c49e984848c35506f30d049e91ba2867aac641ec91a166f3392e8b9e59b27)
(k 6 9 0x49c8b9cea322445d3e46d2642d172369f22e739274989ec6d3e5940ad41e9fa22a93a8caf25e1a5248bcd51d5a95d0bb8ed4434e4e7dcd41e49b412bab50fb37869c5e2a1766f8dc14da99)))
(br 125
(br 93
(k 5 7 0x21e2e9721a9687d58851e328b9f56a9f20a8493526b237e84394993c5c2f90e93cbe1a99)
(k 7 10 0x1cea31498fa5c28dcf3319b1b12524b1709396d263225c37a8e1b270fd4c865135422ac871faa4a7f1f233274a88da335b4942865a669fb491fa3f67e8ba54eb3907ea2c3f5167150886a729399d3242c49ceb17519171472713345b9c73884a4a86c2ce79399d2b2b11739839d1ce72371751839d1c9cc5da61099fdac69c5d2e9f))
(br 122
(k 6 9 0x4a9328712ac31a69f09591a4b271324352b1f27206145c6cd3a389ca3a9912b2593c2c4b92725e3a4f80db494841b6931b82a657717)
(k 7 11 0x1152933985cfc4aa7e2649585a8c5092aaf16a5893f1bc3e8f643c7d32bb0a325e1648d0b588a4a661a2ecbd0bb32a644bd770d4481cf2bad92b9b964ada6e4de373543427c22e5e93b0e3613f73a2c4bb0e1749508526171f1378da7c46e6e42e4e22caf73cad2afd))))
(br 94
(br 128
(br 68
(k 6 9 0x7f1ce8b08ea44f622d1ef7125215ee698559fe97944619ff1945a7c4fcfe43c87becce1cc24e7b3f91d1572342d544d50afb7b842a97311559f9173fe670d0ff99bed16a7)
(br 138
(k 6 10 0x43448cffa68a32be7a4346b2689f2ac2ca9d7234c8b2aca72629eabce28d045bfc9bc5c3d916e751846c354e8115e27a8d0af91d04b291)
(br 61
(k 7 9 0x11b11722e66e713148d4f0f0ce58d4e21547272360b2850732ca544a91a24e7148aae46f708b4a91a1ef234888b881859dc45d0b7da554639d3b45d3e22c66a4e8d24e66a5449d199a9278e90d4d62e10c8b91a154f3f)
(k 7 10 0x8f12645a7c26a8b7d89147aac88a1689917998ab87885abca39384fbf4da093458d30e30f4f8b95197d0b311ee30c7148873c352a12c39bec42902215721852a3ece28b5393f122670ee488c346abc99a1e8b05142bdd5723))))
(br 123
(k 6 9 0x172314f67ecfc928b911162a455e1f449916b9538b93155615e55c452b2312588a3a2b71d24a42c453e2271d13e48c455689)
(br 126
(k 7 10 0x8b1169f0e63f86545a9c859129515e5593e5183393f314588b27d862264c61e8d098c3d1689538a327c94a6a14e8598c3df6b91465253e11aab32893aac93abc1173f738fb30e4e7b4a843b4cfb22cab448650fb1ecb28d0af91a543990f3f87fccd0f45a254f0d)
(br 125
(k 7 9 0x5594e1ed472b039d1d35998e78da7c4988b558989cc854f86725f3353c3c6989f13ea79989f8d92d10a5588553cc61f1121e48d2a1170f5589fa1e7b11612b1b42a253e0e748c9c2564f3f0fb315184fccc51c9c1ec8945861cfc2c9133142c3d4f0d)
(k 6 9 0x28caf29c45898a2d4e8908b34d3e518a31b56a1168953c644f94624caf10f45a9e460e63393345a9d130d05cce5461f50f10d87a2d4e296a334c8b8adcc50d8790d99a2d3f15)))))
(br 79
(br 127
(br 138
(k 7 9 0x143a587956cf69721a8097262890cdce7a5a8c3db4c404b987a6627ab99093121f5b8b8a186a2c989318093d4b4969b5724b58a4648ca7ab9316420e2b5081224dab93166a1013c9014bd1a993161abb)
(br 152
(k 6 9 0x12f7ec3c96c441b65b19095c3dfb3527a7a8f587855d1b013d5ee2347a9b65b170da3d45db14b946828d1669c64fb210fb3392d4b8a5a6546266a1459a61012030f46a643eac5770d)
(k 7 11 0x26a9dc651f2329988511942a9e1e7bcac41a661f4e2435320b2a34a88b1193eaed732108b2ecfd406564263e14ebb1170f426324bd1986845a2f0522f0944487c66b68923e2d496bec66c26324251f4b61a50c96a1b6b25b3b25afb0e23eaec4153d99a6b5b8b82347d4cb14952e41ecfa62d6e4297)))
(br 123
(k 7 10 0x105474828932036b8eb9c848738ed1c5a9f64760a28c8984cec444fb4285f1cc8e99b3b3d88ea148fa552e4744abf47ea12cd4487ac3c9298b0911d5ac04db350fa4a98a22cab0be416767b9fa621f55330c88ced2f2110a66869946fb0da8b0de13c5f4083ead4964059a7b9f8286b64acd41ee7e81173114b95b11f470b53699b3508d5cc466317)
(br 125
(k 7 11 0x4fc4be1ea71119886d9fd1c4457615f989ce36e70a121e28e7e4ba55fa1a6a5a662ee7f1928e0b95dc64fd73c6cb38259873f17731a380f6878cd4c4ab0d2f0f36cd42ee36988a322cbb9f8254da2552f4724a8094e1cc974acd421d7744845d1ca798cbe1e2ec9aa622ee7f1b73c346989c8895dcc63626a56e5a9721a1b66a88cc61e2370d20a86d8c458814b9767105f429464b84b5dbd67f17)
(br 122
(k 6 8 0x86aec4de621773b30e7f1b1764be624b91d2624bd1d2f868429ec970975c9b66b0f03686f42cfd1615d9f9ed461325c9b5315d92f17)
(br 128
(k 7 15 0xe62626761cbc5093f82c34888811b65e0f25a9674c5726d9a8951433526230e9a43cbe1b0f21208d21cd686a6244aec8aa628b2124590d3c97697999354c498a34cd24a98a6b0d879150da46cc5a6172508a138a2cbb1353d8bb38cee7e2853f2723788d88c544fcbb37cc63717)
(k 7 11 0x436b2889ed150f73f0f64493f458891bd762ee231723e95a1a378af9cd262b6cd2b6bb4488b2ec3dcee7e464c58ac6ca592b6990d2e5764c44aae44bd722e52f98cac589421ec974a8852566a26a448852347d22662a797c361e07ba4a84951ce61ae4505cf311425c93d4acd45249530e5e73c3636fd))))))
(br 134
(br 74
(br 96
(k 6 9 0x8c95e53d1c5788b1ed4f0f21e978af29e4649e16fd12224e1e45c9399c3da454649c911270f53bec49d4e2ab2751840a9caa99d5e2669387328c7b1f645996ab4948845cd43da428ca9c45abe1eff)
(br 145
(k 7 11 0x1fc73a1e8b1011170f3d880a1e7b1d586970931ece66982861e771eb1739d1621e631ed2eb10fe0f7014b84b93350ce67b879a624c7b45a9c6690a2033f29a809eb0f45aac808733361e42cab9392b22d01738e711655c3c3f5cf2b216a6c04da42d2eaf)
(k 7 11 0x7dca52742c203272529ac3d4317087a2d563fd4634ce70a799bfc7fc3c339533fe1e3fd23273d91f43d0b3fd2f4d11b42d5e0befb518fd39c93a52fb10b7e885c9df75518655d1d2210b93bec1b47b19a5f12d1657b9e5614ec32ac3dca46192645cf6f50f649894a5c3da9d8610a6755bee1e09722e2e7b11739cf6a31ce85abc25a4e4ba8473a1e93aae033f)))
(br 69
(br 80
(k 6 9 0x8b9fe910f58b9fe4bcf53ec4b8f6ff87a9c91887bf6628ac4c3990a8584cc3c30e5f1b0de61957334490f46c8bccd3f3d9174b853e472f39c99bfc9ac5e2b01)
(k 7 11 0x29c7393f32aac879227394639c73a2556c50bb558a712229d12ab8788b89321e1ea722e917a85da1eab25e4889342a9df6244af21e1947b5d89321d2243cbb42a9dfec1115225fe335158b8897388ac04808fd4065e405fe455ce655783f5215da2a651dc3bc3c4fe1689b9d56990a7428ea1b4752c8ff39c9188bcfcf622f3f3f491becff60a9cfab1))
(br 64
(k 7 11 0x186911fec11fe525ea454b8a5e6580a6427e7d25c894c897a2efb09a45e26ff60a8c828972bc7d9fe2265ebb3287b0f61cca32be562248c9f4a499576ff05951893488ff87899a5aff5dbed82a71fe7d8f589895bfc3dbd425e1efb5388dc5422a8da7f2f51833c9d3f46cfe891463f94d399ec7da5e02a1)
(br 80
(k 6 8 0x45c25e8efb0fe51a2e61c4c558ff95891c9c69cac4b8f70f7da9c22f2b8a90b12fa4bee4e246a3cc425df735878ab22f0b24efb9f891bed1730e3701)
(k 7 11 0x13f27ea705da25562ac933fc24df67fa4546c509112b48bfc93518893d495bfc49bed4e176893d42248d5dbed56c121e45c60bfe5649c9a9270f7d82166aa393526b2f3f93551cb70f55873d8c4167f13135525f63c8fb42eab271551e64eff5192342c85a36f50c38da17013fd5e990609e41f58273498670ce852bd3225f230f649cfc24df6525fec1488915d87522e2edf67f9952eb1)))))
(br 74
(br 149
(br 96
(k 6 8 0x119232a712785a2ea312551c57c8d17aebdc235558481bd5e53d3632ff1fe85849c255e5391315f119e972fd)
(k 7 11 0x21673a2c808c324dfaaf11e2ba66a4f4733aac20af79da1619a8b7383394f0f1fb27236e711993842a9e1eff20210b6b3fe0af7a69ec459053f5ee21211633bee32cd538ae919a6a34465f6cd156859fe88bf546891137e9ce14301050a2cab3390153bf61e3f441516a69fab111619a73214f6a7062a2e26ab7b87ba4ca7698fd1fa7bd0c24af740462c16ba3de9a7e9b55f23))
(k 7 13 0xc18995d87bd491a1248c9eb062225c554fb23062ce5566d8287ac8c4b94ec314d36aae1ef721e5186991657ce50f9190b14e7b22d2e0fb3943d82ff099d760a0a7919827324660b4c6090a3dd3fae99a8b1863a906971f67fa8e8e3fc8cbec34e469f9231167da5e7b059c892bec4846daebd61e10f13d91bdd3f66bec27efb66a8c272f746d274fe7a2369fcf59a4d4cd4ba860317))
(br 139
(br 64
(k 7 11 0x10105dbee320637daed720828f80a5c1167b5c8f760845bfcf7a189ebfc928c19ebdcf53e88d09f9c56a60cf48c8bb5c94960cb5f6a71f61731d2ecfa26e4dd533591f018a8b94b9122e4ff232fb3d582a325a1124bcb5f64b52b4e50f8290f7aa2a2b71b1173f1514bbd43d92ef78e89aa2c4d496399ec66a249aa731505d9aa5e02a1)
(br 80
(k 6 9 0x7ac7422523829ea8a87b3dc42bd63a592463da3a7aa2a910593d90e4f53908d99d749f87b99b348da7f15379154766b01)
(k 7 12 0x1253ea025d9ecc31f611a712468a93602991ea3ecf53fc36ae52eb1172448bb4745d9314f4b290ad4b93e8b92450e27a8e9231fec11eeba7d588404ff38ad43de2225897455feb946a9c22a7d3149925915304de19a893147d0fa7507d2e4c5958f58ea025918a44d253ea44f6a3)))
(k 7 10 0x119132c508ea648d09a3eac41b5324291aab11a304faa787bd49885c98a6d558990fab52e58631531738899561267d58bd455b14539564bae646f716229c58946539f6322c43eb05ea07b3ea8c4551a20c318bb3dcccfaa72620d698aed1a3ea5d72ff)))))))))
(br 87
(br 98
(br 97
(k 7 10 0x86a54574974ac3c25d2b05037c760a434952f61f07123176972861a22c4ba7e1ef52128383c92abd87bcc0f23ce4e955586d41c4fa0e9d8290545491a37071024352b2750be412e9f09738a745361e2475d82a564208d91c457a41cab2844ec15f2f7)
(br 132
(k 7 10 0x4341e64a419257ba5aa5156829661ee4fcf9829c53e9d1ee3dc25dfe83c853e48c43d3eff86841e424dd2b7bc8c95a3f057ca340f33512f054e83de8e959e7230711e66b0f0ff90a4a3ae5705ae875c8c25e470f21e12f358cbfe1a95)
(br 69
(br 115
(k 6 10 0x12127a52c9111a50a7e2a8ec1c26b4b87890d1e162449591a370d20e4bc958c85e88d4f5de7910f41d4f4cdde878abcc88bdc42d2e8a9660754ac860f05)
(k 7 10 0x12b4351525c3b8a543891c3446c852ef50955ebcc455567995d85886a1679d1c97918951dcaea72294c1a58f38aa1c85a5e1eef0972451d91925474913e60a17b2f246ef8789528519454504bd8ac3de7071e68e89748e2223a254a59caba6120e529cc7788d90a5e1e0da9523475cac4f52b46be60af7))
(br 146
(k 7 11 0x1e6951374a9e63e4ef3cd0e4fa0c3e443bbe1620ef74fa5c434bd48843cd6ef2cd4a12f053cd2ae70da7c8f9434368f7aec152aab093c3d2641479c3cf74192e434ae89f12f0fa5c15ce1e67bc3c7b84b9b61f05558439267925d051de52d058690d41cf75eb9d223bc77c1cf95294c7393e4b8b33e54a2f439e0b0d48886aace743c41de71921a39c73a1e3ace795976ba43c69184911cf2b36c152a6f)
(k 7 11 0x1ee254bd79c3c4b8a5959194553eff09590c1c41d2a59873a54eb2ce570526e82879c8e0ef9077a1d4a1c45ea0d2225cab0ff5d8f755a7c338f93bcff439213e5ee3bdce834689ec445e69a1d683c86ba9ec151913e43d057f9570d4a886a1ef512f8fbe48892b256f982bdc7ca1a2ee7e19ca320b6b9588292a674bca34fbfc4da1e48886a049b4fc1c20f155e9157cbccdf33)))))
(br 92
(br 90
(k 7 11 0x27c1cf7262ff0da21f0575a2a4041b62aff9a809a4f26e0ef33dc454974693136bfe429f12622a0ba9320642f383842d02e782836a0602b30116ff8a9e53e175264b441d0b909ee51c75024f5010599ec54f70e64b8aabfc9e27af38ac851aef)
(br 83
(k 6 10 0x1750ea11053de5a2ce3a4acf710782acdfa0bb4bd0ca120a83accba136e75ea047f90f79852e1e5d9e7211ee2860b2b5488721ef75e8f721dde8d)
(br 69
(k 7 10 0xa12c450a54255e62c495559dc3f4f38a982870959a8f511af390a5c46c3c92b2380a164744b9b44a90e8d87bbc50843d1b5d3b846943154387793190a34909b52eff11196895bae0a1b4eb242978795d414fd2a425cda1651b2123a8888d80bbc35af646f721e43c82a462a51587a341b53e97a18a91ee43a36622028ec156648d1d3f44651577a354307)
(k 7 12 0x11f1e45990a3446d0eb30f33dd0146af441c52c6b90a56ff8c895c3d1b808b382a5420c814f82ea052e1235ec05054a836a047b8ff41cf72ab0590a3439c4fc1d02b3051a6d021e67ba6d1abd1fa41d7a4148fc1e423acc19592f39d2359a54df3323a3682ea5c80a0e82b9d661747a90f799ee6d54907232ae9b52a0932561ef30aeb9d071ceb34ac0473bdd7b25))))
(br 80
(br 97
(k 7 13 0x4544de2a75cac87895c8dfa0ba66bcc9ebf62a2565d48e0aa920a087a4c15237e8fd0cd4091b42d0e256569ac064e2553704bbae3a46e027ed260eb312f8092759885c7c809170f4ba0e20b0775c342034b858958da1a0b67594c16b51cea533792d4349bcf5052edc4ab21a82a563e43449e473d2468dc160e4e5011170720f1f25a247317ec6deef9)
(k 7 11 0x13d73c049f1157fbe47b89bc3dfa465fe41453c555214e4fc5422ca77ea02a59590b48c9f2328da469f88793c044056af3598266630b13e4593253c1c2d49985c54116e7256ff53852bfc9f5ac642364622a9f23a815a88753c05de39d0f3bd0126639d4f0713e3288b2ea5c3790e4face1acd))
(br 74
(br 102
(br 140
(k 6 10 0x20e59cfca6cac1669f24c73a948390e73cccc220ee742d1639d4eef0c2294975388325c4bc349f8795289f4bcd612ff)
(k 7 10 0x1012028fbcc4ae1288bdc3fc92bce124adfa4ae1a4fc7bcacef102b30ff4bc360323256799de4e5410ab14a919e65642ddf258081b4f255c8c91c1c7f8d6405569786c3c46e7a4ae22848486ab099292b26cab22caaa5651dde43d2b36c8c93a462ae1e970849d68e4953e87c1e1ae7))
(br 97
(k 7 14 0x7ba163d485be63f371097b9f27a9fa1d4ab20e831fa8d868f910d83bf484a22f7aa87ac2cfd9c8779590780c8c435ea798f39389e8f390a1a9783c64919661fa8d9dc877c92e3ac48e3ef97b886a4425dd69f1f30183c141b425e329d23e80bf66a13b1911af59092711aa7959194057a48cc11354394e29e0aeb1d7072864595675a5e1b0f)
(br 94
(k 7 10 0x1114042ab079994f0d24e24b0b435f24450d75aac839ee0832cd75d61575524b0780875a0f4b1572786c3c41e023f4f921e93c0475a46485017fc1e6620f0121652d4583be64ad305764b0724a93ace0241c93ace1ae7079839071ceb314b83bccff378ff1e70745887b9d4f19)
(k 6 9 0x3f41beab0d23e4ae1a8d2568390d7a9de116426568d7f9074cca7425e7191278c92e469fa1d7231ea93a4c4bbfe1b0f27a848a3a5687bbc2c966f38c893cadfae7))))
(br 89
(k 7 11 0x1013d421d76992a43f50d3285dc7e0a3d55223e79a02c33d53a9707ac7d325297ad320e8290b77866c25077984fc1c33616ef10740883c94ef3c8839745e93e7938bce321268588191b344ce46978f21c60a2948166c1c61a5e24c9d3c94614a409868f24d9b2780ad45e8a52763214ebd868a512748d1d40ad421c93a16a340af602e7)
(br 83
(k 7 14 0x3bc43deebd0ba46890c1c8a8b1334a260887234caff5e88d098b9cff669c5df1914a7c841d15738f75aa0487a3214d24e999769fcf4e2cd91839d4643cf43fd23669c62a8d5ec04879862a576f5038a0a912e8ff08740c3c1471541d02e75e88739c3fd76a918660a442ee0a99328e710521d52ff082c3d52c314b2eceb438e751af51b0d)
(br 71
(k 7 14 0x79c3ce710743d0b5abbc60be441d0f7390f6196abd16222b0f24f07127334e2ff5e88599a5ec9441de652d2185852b34669c5feb577c647f9562f5ce3bcd305897aab77c3d0517ae792883b343291ac1848498fd3bd567fc3ce74c887a0a9126475a35870d21e1530f798997f845c6485aac77c3d821830f61bd41febb4c8799feb5778c324e8aad5f208aa05ce8b21ec31ee41d1540ad57b01)
(k 7 11 0x22dfe25e6f116ff116e786ac427c86bfe0a3d4404daff698406470d73a64434ef5584c9570d32822e8e3fd770d46b043be328081c516e73bca91ce9986b3483a3239d071ce91bde0215591c1c73c961a08d83c6432858cc466c34e2e745af44f9157797a3fc9f079962717faf4839feef8c8f90593cbbc4f59a35af602b5))))))))
(br 83
(br 93
(br 127
(br 94
(k 7 10 0xaa8ca8a86586834cfcc18ca1411eb58a88f3ee321d683146e786a043ad0e0e3158c94d3e49f8e31580a3439c28e7eb58a92311a22c97cfd6b158090f25e60bec4565ee786851cfc458cd28e7f1510ec18c9f4898c125e47cb50e12f7d9ce2e23fdad2f96c345267e96c659a89)
(k 7 12 0x8d21c3e8fb1d6479f719968829f7514b4479f73f9e9f24144bcca870a34bb061a8112e409214056a4f4f5528e71728d438973ed214359a8b04c98c7146921434b9234235724ad213ead60a1131916b014359a9f0e77e8874684169290a343f48746cc44b60afb5c9313ec90a0a8d7a82eb9c19c4590f9f8aa43d0e7b2ca34545493da5e5247b1228d2e9961aa9))
(br 135
(br 134
(k 6 11 0x1862355713044922ab45921408e720c32a1496a257a3ed525d1d6608449834726b5345d1e4d4f60be4b512fd3ecc197a1c448b24cc90cfd330512d4493f48932cd)
(k 7 11 0x119232fb405211d65ca030520a304a514a8d4385a88d5cbccf590a2c46a6a1d725404f50fa888733ad032b8284c4fa7aa6446ae6423acfd4059a9f1e6829fa4149a916fd5c848e428d7aaa4978659a9134840e2b545c9422cc189c65e63f52519b197d8871238990e8b1236692389cfe02bd))
(br 115
(k 6 11 0x19b0d40421a5e917154fe5e0ff154245e93740cfd464b50925d152cc166819dcfe0b1701171597af4979638ac5e0284bcc8babe45d054f85ec650d1370528e7e26696c451911a96c365efb)
(br 125
(k 6 9 0x2df2f4fc9f044af59b630a597a1c9799ac305c9bd464b437cfe0a2f59aeb0f31025e9bd4614b43978918debd14b010449bd7a4cc359b27)
(k 7 12 0xf50f33d54a7589f8f64b6ae4252d79c4c2f602cd91a341732d5199a97226759f211f1311a4dd02a327e48ce2cd80ad4599725aa264b480cf44bd0f0d7cb4c9fa461f4b52656634d3f8a837a5b0d7c9334b446cfc9f9bdea27e4fcfb2513f40c640deb39fae49fc35d705)))))
(br 94
(br 135
(br 134
(k 7 12 0x8911a559354fdd61573fa59fc838593d8a3a2f314a5d63ec511ec89a882dbec930952d9d67b07f53cc3218388b32975aae7e1ff2b11aeb0654a897cc53566bec336027d9d6ab33a143ee62838b13d9d64c4b219d12a92425892a3f82c48755bbcff29a98838a565297bed0ac102366301898e708942aac9aa9642a0cba10a651fe8d4393520f4b0fb328893ad56854a8ab1ce7d232969c5628b)
(br 128
(k 7 11 0x11a23489a5889559fc468f740ad498866cacfb1ecaa1ecab9f855a5491923a6b34ce15591cd5ee8514d0f7353894d0f61ed2f7d84f559073544a74041974fb1526247cd6264d5255352341dee0f731455074383fdf665232a6a46ab2352a8b)
(br 140
(k 6 9 0x7b08f0892e9fd562968a91f6320e1f62a98c4d16f3041a24e6224c152c832d95f20d16ff0f66088b49c73978855884593a89116c1a5820d129d12d449cc20d128399d9afb)
(k 7 11 0x20e8723af71167b8eb888589ec89a567da25fb550654292111687468a59e71d043a2dfe22de7153e8fd1e67f8f38e8a0cac8d0fe45aadfb131823f53a871d67d87d99dfacd44cc42d5d61ec8b11eab2d5ee1fcab0715a8449745a9f62a8b7992d335f725))))
(br 123
(k 7 13 0xab1e6b53f41d683bed3f11111448b5926919f56a18291c4dcf1d08b11641e967f9e810b5523e3a88a24f910a4482bb1d4e533aaa14b323558f924a1023ea4e3b0708d2c87f3ec8d6a45c224811f67f1d0591f63b2373892a6b3f445f701)
(br 117
(k 6 8 0x48c48e268bbe4098a4e267d8ec1cff27a13f1725628ccd96bfe2227e8ba7c3388d5193e41bfe1afb)
(br 81
(k 7 9 0x4560241bbc8abcc22d06ff22e22b197f87fcfc45a7f1524e8a89bbfe7e5980ad41649fc064e88893b06320594793f8088f79c9e2efb22a7e9f67fa3a3f5157993f266b311a4ecfa1f43ea367e4cc8345c5602e7)
(k 7 10 0x1013ec7dc1c669015a9f6ff0ff4fa02e70b5809e648c8312352de6b513efb83898bf427e32fb27e9793f01738cd0cd80ad444d1580b9c8688098e22fb7fccc798809ed6a4755623c79cbc868254b160bce3227602ff1fe23c9d80ad4e727)))))
(br 97
(br 123
(k 7 9 0xeb202fb21e48d0f21e80bee2e950fb2847dc5d128390f21f211f71775a7c4b9392435582892a62eb878eb5083fce5074444453f1726a7e91725b357ac3df6a9262808fa13b13559254060a41d0109d214df1345d42f9)
(br 135
(k 7 12 0x484328f51ecfb3ac97508eb3ed830d11582842a84509cd9a2142261a7f559f64d44ec8492a1b0521a4fe0ecd75a7c404fd50895d343dc8ceb41e1a06f86bac75866c65f6851d6465f67f1ea45df6979f87f2027db36123ecab22e9712b9ca321ee6aa14e89786f94c34435f69760a547a90d4fc2866af53d82850a398953dbd6564352113a9fc15d611283cbc9513f7e93586b35f6a9)
(k 7 11 0x1424bc79a024392a669fdf7270f633448cfdf69709fcf5428484451e9527e47b35f611f1182bac25f0d3cdf6092bed233f4b83363a13f37b353f19037cfc9f4a91166bec92a4220c6f4f84eacc9f8ec15d707)))
(br 96
(br 74
(k 7 12 0x4f487c348ba1f41111959f23fd0f86d5495895c9de645ca6c361f1904bcde3dc9ca4bfd0f8692b43cf37e9943ee2e465fe21b171367d95586c8d221ee1e4248b1ec8bbed0f07b3e9177dc65e6971ee48825e67197984ae9a12e7b4ec661ee722e13d434df1739e564251722f0d489193d4fd1233790e49c361ed3)
(br 134
(k 7 10 0x3ad073bc2c5de2c62e7fa5c9182ecb52748aac13f49d226f122ff51896c5cff58bec4990e2c475a1e2ed3126244759de3d49abbe26855584b51242aad21096a25572f2e8ab296910ca8b0ef55a150e2ac4b87b2ad0a770389ff1942a2d630f)
(br 89
(k 5 8 0x51bec0fa6f51962222fd73cac3ae0f1d11739d462aca325e4ef3)
(br 119
(k 7 9 0x2ace72d44897450c592e85d488a1975022e4f552cb41c6321071910e458f64d5570f7aa743dcf6aa9e63cc3cd02838c87a9ed17116f3879173e48cbfc518a6a0632f35a879c844c53d79c5445c3dce7d)
(k 7 11 0xfb190fb3179885274799f5eb0f0879f5e70713a39c973ebfc739a643cd31a6a323af7958f51fe7aa8c929eaf73d847ad43eb4dd649451cb48c9eb3d7d9092324bbfc10e58cc61ef309787bd47a90251962fb45c5c3ec838871be2ed31218b9eeb53e81472d7dc5deaf9)))))
(br 92
(br 119
(k 7 11 0xcf2d50bd43ce2a49c3ea573f0fa9593eeb8c8814ac9f96bfc22d157984b96b278ec1c22d0e1747d102b539d47011262e8fa29b074687aa352d10a558ab45c76264b44442ca951a8b4387d12e45c75630f21e43e2243ca688d2067b238090709383ad449a5c42aae3af7)
(br 89
(k 5 8 0xa334c0ba3ea8e0213f2d7d88b3ac75b4c3f92e459d73f82c5c525fa4fe027993f07)
(br 84
(k 7 9 0x24c7b32cb43fc95bee5a4ad0f8297450887a5c8987b87a84ba22cfb089c3e7e9321e829eccafd08bbdceb4f8fb1d673c14ff226293231d72182bde56484f7799052528a9ea82cfc899ee5060a3dcac3ceaa7ac861e8d)
(br 79
(k 6 8 0x19e1e4562e45d21419f44162e3ae4221c87c862a8d117759054d43ad1b21878eb485ee7f20e4fc3dc3ceb8291d45c83c85eeb5)
(k 7 10 0x34cf722aa31472b0e63f9054b92d2033f519ec28cfa13f9cc1542eb041c95ee1ec979cc8328e5afb12f3cdee21421dee7a9e68d08d24cb121de67d8782c5064b9f47990f43a35fe1fea13ec3cd433d07b21d0a40c745287b5195d588fb14ad3439f479887bcc9e3cc4062b0f43a362e8b)))))
(br 90
(k 7 13 0x115484f90b12cc3ae0a7d9ee9f4844fbe4fb2522e14b1727df71911727df67b89327df2a1051c5507408f74f88b9ce8159846c5c3ebddf3010ff3bcb338898a7259919778ef20aeb3dc75bfd3e5909f7789727c9ea9aaaa2dff213e8ef07b8bbec9f8eb7793eff1ff151d627def1d22e27e7e27e93055082473f3d9c47ba2e9f1173eacc7b88d24ca5958b61ee45a7c935088b38bbe02cd)
(k 7 11 0x485ce414e74f9de7d20e7d8837f8ff3ad3e13341a2c971164bbfddf1920a8e83ae3a3ae32854f90743c458eb7fc65dea10ab45885878ef14645a1efb988a91fe9fa2e4610650a2e0e1c47d8777f89143dde654b832aa4339193ea7c77a0e20c96a85fe8b75c3410d4e4de4fa860a13e37a86022852b14b017d8459d6a107b50c0475a7e0e1d64b93f1912327d430d03da77330f72724f2350c05deb3)))))))
(br 93
(br 115
(br 92
(br 79
(k 7 11 0x12d5892d88bec1027d9e83ecf62213f3ecf63b031339ea5a1f4fb8cbfc1b48da888e9f67e4948b87d2ce673d2071d3cc041672d0ea5ac750244888c5d0f2568ec0d1b2ba47d1ba6c8428d02485ff3f3e8a4cb490a5d1b052062247d236664b52b47c98c6df6fd)
(k 7 12 0x13d80a948093f8292d7da8c2241f50ec1519364f46d11b7e87dcd4da8713d8ba228c9fa775292743d3f0fa7da046d4bc0c3ed013f50343825afb1e46f1f65e875192f47cb51f67e9bd361117da074f20b1f2c4819214167e20b3f378fd03f9fc163e814bacc25a877d85191b43bedfa2cc8916a7da360aa9))
(br 98
(k 7 11 0x92a1cab2f49f11a5e8a59792d27a9f2ce2226c992ac9f86bec22a9f4693226f155289926ca53c84caac8aa948a8f29b9789b11546a7c0f2b337a6643032228c91945486a1c4688aa3533214fbfc8188b4693226f150f6911378a90d1f4be9910d2f94d21e4a46c4699e6e894f892a5c1f4ce36a7c27c8197d0223e7b27f6b2d72f37a656705)
(br 68
(br 102
(k 5 8 0x9a9de06a5119436b61097fc6437c36924250592882c947fc666e9f)
(k 7 11 0x2f4fb4050d1663fd015e88fd0d1b86854cd443e02bd24f030a99ac36b2870de1fa80865869bd322f55625afb1030122b031f681a02405fab35288d916fd292262adbed0f0d54cbc8695259915504ee20677206c12a49e3ed0d40ca93f8a97f8fd203172328d92d8bbec80c0c8cbfd3ea323a2ce2a2046d212b39292b43c37c6e1a1f68bd255305))
(br 89
(k 7 11 0x424ce4bac443a945a90324b0927c975893271037a6c9f5889f97d4a3ecfd9893f22284bec4f95d589214fd3305929f45184f92e7104fe5e6f4d9034f9f5625483ca7c3c8ca810bf230adcf481cfc3ca7f2f3e90341445cbcca6f4cc341369f9bd4625c22e7d2071d40a7d6a09da7d4643a0422a7d9e9e54a4bc3ca7c8b83ea8d059f88aa046d0fb0d979bd3301)
(k 7 10 0x7faf43ed3e5ec944f4cd81836a7c36c0d62236918b19fbed7b19028dfe97a7f155e91d0379f62b2f81c043ed7a14643bed5223681845cfdfe4fdf66d1fe971f67f8fb37c8d6227c292ff38a026d0e23297d330d)))))
(br 127
(br 75
(k 7 11 0x3142c505819b44d8e22d5174050d3e90d46512628b520a3151f9ec5d72810cd478b101d6330d58a3ce23e9120439f67b17023cc46b468fb215ca2c5191f8299a4142428d1b66e6b06b48546484ce7d1124f519484fa5f2122365a71628909b445cd6389052987190a344163e2324fe6f3d8b8aacdd314653d909f5729f)
(br 79
(br 105
(k 5 9 0x10d43cbc58a421212f4fb378a9f267071a384ccbd0e8f17a45e0a4dc3dccc8c93386cbd0e89)
(br 90
(k 6 9 0x1373ec5717a1e4da8f0a691715e7a712429fcde327d23247c044f4a38c83ea3e798a89b9f60a4fd1511a51cc642b9)
(br 70
(k 7 10 0x82a3289a488c9e4e2445190a72120a8ca42675cd1c97a66426324bc7cc7df61125ccbc4b4e280a3e1e872b69fa0a2244c642b90e280a3e1e43c5ccb5f7171321c41ad46a50e24c89128c673ec558a3ec339f48aa0a1b642535c8a4a123894642532872228493f18b15829098c99d1337)
(k 6 10 0xb14dc58c5c478fa629125c8b90ce899b87d2028f2e4968679ba262f0510d4c919435f63ec43c3c5ec64f521e8c9c443d3301478a515b7d8fb8caf51221e7dcb44452d7d9b48a93d909f57279))))
(k 7 12 0xbd0da992320de41bd47d9086f20e1a8b97ab11824056a202b524efb5ea8c46883414d324efb8687b0d332a644ca35eaa910506d5cb4d0d0da5cc0cf92f536113051f2fb075c5df6bd5193d4b49aa7a28e5a811ea22ab93d5a647c7d8cc0c45df6f95287da3c832261b44d2351e45d06f512d4691769896c4445e5af524e99a5e96c35f68911a20a90a2b674c5a67dae55287)))
(br 79
(br 139
(br 92
(k 6 9 0x75cf52113d81a0296a5c27b3780ad44d5e680898bccf5909630f03dd6cde112468faeba389eaba7d1d68d88c1427f2f13f4e6bb053e90546852ac488cbc88c165afb)
(br 98
(k 5 7 0xf625c147c8f9378f9415028889ba8c8752a347c92d25aa37d88730e0a97)
(k 7 13 0x23438ad42121c562eb8c8eb829bc98a1a3ce4a464eb389ea21d05336030f27e8287140df224a7d1627175bec1f4869e43789727eada8e6f3ec143eb4d320fafb34c7a87d9a7473e9bd621e4d3529033ec829f67d26a52839a767d26ecd40c056ab312e2352d7d92d10e294f30f01d72588af4f24b51afb10e7cb4e5e08d25d1c51c966f2a60a414438a59bc059a89)))
(k 7 11 0x17a872433107da1eb70d3d42f4b18c947869ea7128e3ce420f27d438758dafb3cce21f46d7ac944bd3543c0479935618759e5051e6cd3b8cd4b8495f680c443ca6e97c0c4b482c968e97c3434d32528790f225efb929b57b3543a24908fb43a0ac50f23e8e21e5024694f20a3cb0e6e234558f3252d4ee103050da1b563350fa7a814cfac379c852e07d3c9434bd170309708e619f67936cd50eb9))
(k 6 8 0x98ae462972f520a2e562172f33ed0140c5c5890122482b142434345ae5570306d4c91248505629630d))))
(br 97
(br 123
(br 79
(k 7 12 0xdb254452e46a247ca0a1f31b7ea8412ec59092120b1f7c8929f662c2425ceb4a94255c8f91d9b9334144c3e6a1d6953152188aac1b61e26222e0e4b9d70f0fa5487d7592f05908fb0eb879f7470eb8788d7d92f118bae43ea0226b1d3e54245c4ba0f215cad40f262a2e0e495d61130f1d7115596a2e501145838b975c45f6bd)
(br 75
(k 7 10 0x79a54b507d2560a3cc79a868b87ae44748fcb50240440ae56b170f34492a62a021f48ba02a15abe41233f91892cfe0e285053ee2e22441ae6220f683a0c7ea0a8891217542913ce3e223253d49ba84929217aa5445a2e9f87f7eae61ea9)
(k 7 10 0x2846292a183114045c98b0f5e86f7caac8891243d7247c3d475a566b0f419111130f55882c5c2ebe542a905e9f29b5a89cb145c891c458a1732322602bd1124e44d626f36292380be5563ed051067989abd61e8907ea22fb1553f64705418f343d1a9524620c88aae721d721263171573f87ae5527f)))
(br 79
(br 135
(k 7 12 0x3d525156c52544aae48b8ab172f39086d4450e404a166cc44d48b5c845c057a428f33d5055490166a245590692843a2d722e5fa1e48b8a143a2e03150b9908fd8d8737dc1c48572486322e4792323ca55f60f238ae43ca0a890e217cf29094386a5556970b58c94b51e1a16b1943482a2482a86da12f38ad45e92f3350554a264a43486af52a0f24ac4422a8d25c7990c1c1f64a83c1572eb)
(k 7 10 0x4b44492f1941517331f219b013e56a2ce0a1e41e66a7f079599cdf71b0b57c846ae60a51d35152236955e92f5cc45f6eb2321be0a4167e41490c642cd2a82bed2e19ab5464379270514739bee360954e8975c96a4bd1166c648da7e2f62286a12fb12f4fcde10a54cfd262a446a42b988c15d707))
(k 7 12 0xb549c2cd6aeb17b0f20279a768584f5f2f37d837be5010b57c922465e71f9988faa4848a3a6e6f47e3ab37587e99afb4744aa443356a425f6f39f8b521a13150c71468fab990a2c3d4f30611e9230d55a5466a0a274751ea82cdd424849fc15720ba7b22c9d4aaa61e97)))
(br 89
(br 115
(br 105
(k 7 10 0x5cc744c899254de47cac9f0fa26c9525d730517251cea13221b2f4a9bc8c90d4652a8f9589d434a112eb98e87d45cb54fc0c414a325c264f21ed0749d2a42d466f9f90349c4760693ad51e23ab527a4aa569dc5d3f01)
(br 129
(br 79
(k 6 7 0x1f51d1fa8e9e43ecda3ea5c908519e63ab50953c8224df194e96abd0958c92b1cc7d93e0a2ac9d9ad2ec5)
(k 7 12 0xef28426f054653ac50fb408fab9172628bd8c822d7b192330524294c368e751628285f2e65e12a7b20a4a99c3d87b4589928490a7488a429533d3d2f3790d04ec14e2c504b45825a2d7a465829547cac13a51c657a25e77a24a48a4c14ce9907913cde1e5214bc1be930533a758a2d4a31de975cc744396a2049323aef4b84aa2c27e812329537845a051ea31165a91d37a757b01))
(br 81
(k 7 9 0x272ef0953abec9b9de3bd124652af30f33ecfa3ec93c34fd4a899a7493a5449d1e4fc8bccc465f72737a0602bd11d3f5e613b4fc141de7b4ee67018b93349d3f44496c5df63bc4764e4b494bf51d9f9be16b9)
(k 7 11 0xb907b8f9194365e52460a551efb3bc12a6f4ec0497a3a808fb41c7ea0e7da032f379de0b130a2a5497c4f23a798a50be95308a11e6a526e2a6f9fa2c42c4abecfd3aa3a4fc5f3bc7ea55e642cfb2670508f9f733829d452e0e20f337da7d8a414fb13d4cdde24c1e8fb33a067f0104fcba3ecf60242e4247dfaf31fa8ba0e41c8fbf52d7da7d7297))))
(br 119
(br 90
(k 7 10 0x1312e4f30ce3352ea389779c645189766c740cd9da7e3249c978ec0c504f28d893d05e624ef30a39f59a9f8c84faf4939d72f13f21142cd8ec1c9c9e64fa6250be4574fa13ea38e846d3e7d13e4ba067a06f1767a7f13e7d204a35e89b24c81a4e8f10b40a5c99a0624c818da7d9b01)
(k 7 11 0x1be0e80c5c379270b07d4f88b7989da7e6658c8b8bae41f61645de6c10758b91d859174f9e72d0ce3363a808a0c9c8ad2de72304b9466f22e3a4041eabb1d123aec54fa116aa92383a071d10341e3a40d3f1924625b171f53f0d2461e495a092322b413e92345837ccd1b247278bc059aa112580925405e68189f75881a1d1620285bcd2eab))
(br 131
(br 79
(k 7 9 0x19a37c6c334deeb0e6254fe2ba7eae4f2fb1f63eceb3e899c0475a669511b338ff3766a844547310239b363611d4f4f2b925e294819db360619b252e5d6b5039a54871033e9fab97d8950793eae5d697)
(k 7 12 0x404eb20679bec51cf33884c926eb24ef39292780ad48ea02d321a136669bc9323e877d886a4a4a9bdd62e44088fa04b1858d319b372929bc2cde43926eb8e8378939fae44fe1642cde43b36024849d9373f0cd2da76858f97dc9de697))
(k 7 12 0x75c44889d6cd2568d87d2747f18ccd759bc2e4819d6953f91b17b030811f572eb51839c6c2f4e6eb13d4657b033cbec7d8fb819057589bc0c82bad9aa10fa8090341496bed722844dd030166ad4889037d8a125496ae5d6971f651881828814143ea8e020794a8868799ea54def9125435194abec4ac057ad3))))
(br 85
(br 119
(br 90
(k 6 8 0x818a51e4a39c51f1908f7bc044f89f43cf38a89722a798e83de3a8523a369e443d23454b236a3602b9)
(br 98
(k 7 14 0x3ca8cf71e71512f0f0b5a8679a2b0f4392e2271143dee0978691d79c3d037391342c8691547606e70ee4b9ef2312a0be8d2e64214ae78982ec75ee5acf323a8ad0d0f0fae8475ef1304693c977a87ba263b0fa0a2c7c90327d0f9080ef2325a362a40c1e6430f2728184b87bde3a27c25e469ac3e1a99282434f213f0d9688697a79283138784ba230f7b879a1e7b9b54a10f869e52a23a87c353325)
(k 7 14 0x910fe3c9ee891469508aa3d22245d625a893f8955189188f8ac3c4aa8c8692aeb3c91d43c4889575c445548f48c05ef251e64c8990819b5eb411321ee879b54a2f46d48c951e17af344481c6444d0f96bd443c88bdcda43c48bdd7b2504bcb52287c3512c11ee25c2552ef3878f70da7980820287a2a16607413b92e14396a630f4391343d01263117ba343de624f87713187a1cf72c9b45090a36c7516b9)))
(br 115
(br 94
(k 7 12 0x1f68f20695922455318791580cbc819fa2260220279a262b4110f4050d44982206809e6711e6893162a1f70d113010e2404f34498b152ed6480a4a5c98a19a51a348522e621dd0334c92a3af71e6478f744c968b4487dc643dd1e8960d1c7b8819ee89254c21e7133dc9514f818389124a92e1e1823dd124b89a3c4a915899ee13e5f22a4b81b151611f015a881c3481c65f735)
(k 7 10 0x12f0d28426e02b50fb22c8ea268981b0425e4a7d9052d44cd2b88bed5225436c9487ad41473f8ca22fb4f8c125c9f13d8084ba163ab53ee06b921e43d137b825e0b0f4a84461f05222fb13588bdd3e21e8b043c961e973ee1a12a9722a86a3a4a93e990964fd2f4ccbe4544ec7497c352ba792f26a4758252a3e268b0fe4fa2227e9f86bee06c5))
(br 123
(br 94
(k 7 12 0x87a3c87a22891f209f7dbae229521e13e898e89f48ceb88ae48986f13aeb16b2590f40cde892ba87c8e3a27d2388b145a8f94a9235c87f0aea0693d04de45a4b55449117d8911ecf924a215f645a251f01)
(k 7 11 0x2844f90323a9f11d819f28f80ad423c0da8f37c75ea7cb043ee1e24b0f828899581b5167f06b3ce1e9720a88a7e424151111625d6b1d81ae42727f23e264ae0a21447a6292bac9787825e0a030d050e9787c852a1f7112230516b4492f1d8188d043a762682ce482cac22e6a9292349612f37c91d0df0506f25e4211d4492e6b0f0859592e26e7e495f3092b698c453ec5))
(k 7 11 0x34cf30bd4486299a8f36d1c5092a628955c8b912b371f698d1cbe671721733f45496254be18a5c99b633f9a677112a38809f6bd1f6c50fb3f86d45ae66a117013ec45ae4c588a1c5a9251f68724a955e8fb414671dd72eb21a4a98220b0d1052fc0c9f24a8490d7da558a0ce0fb589b43c9fa954fcd4949054688b252fb7ea3b0306d2351d79c857297))))
(br 92
(k 7 10 0xfd2f67280a2cfb0979bd7a81845c850343bdc5e9528188ec0d6ae72420fa8b25afb8b919405155e890c5c8ba1dee4049520aa913f80af5cea322e1d71739e3e1d67d974fd1f5fe41c81b9c438ff1722e45dcf1f09522c7d9087d8187dd752d0ba294fb398bbfd063dca7b9c7ba7a27e8151c5e0297)
(br 94
(br 79
(k 7 10 0x40481b9cff3dc1e5fe7ba2c25e87879eefb0e243919588b173840e3b017ba6c3ee323ee4a12f7dcd481b9d17098c450d465f6ff43917223257ba247b9010df0373858df66f8b9251fe8bc347f9f681c65120fb2593d434fb379ff177c892c5c26a858bc35d695)
(k 6 9 0x4bc51d394050eff1074464a27f2380bdc1f47ea0e819bd622071d1ef015ab9c20cfa4560224e8a9f49522b01479017b8fd22aff093a567e24e8f8ac05cea3))
(k 7 12 0x409164d91221247e068ba1a914aa5c7e91d7b8fd73a1e3f50d7f8ff4dac4448934a87cbd50d22e90a1a49c978ca55fe1fa9573a8c738f940c5491d40606e74d881a429342c2070149bdc50a3249e02ff20680b9d1e3fc9b1fe7b9f245c4de06184714f642ff8c884a2e90bdcf9929f48791d7b91539cf74dc048e8ff405039e90325aff475621d71d7ba853eb5))))))))))
(br 126
(br 94
(br 92
(br 125
(br 146
(k 5 9 0x96c6c6b9275f92757c2ca98c32c48b27e6229c9f52929136458f72f9fc3c8793e2bc9f6b8f307)
(br 154
(k 6 10 0x22497b5c2bdce39c9f5f8af27daf1b15e27d7f1f12a9789d618459125289d22cf72f538b110f2f578954f849a149793e892a627c8b979ed7f0f)
(k 7 10 0x872fc2a57e7b21620f47978bf91d14539ae1270b48d7e8510e29c9f21e5e51a9421f2f42c80c8cca13e6bcbca352cb42953e1ee73c6e56254a56b84f9493da544fa961f29098cbd4e10f452555e0f70f0ab4292b2b5f8af21c9f7b94d15214f2f2fd0b3115242a95af11)))
(br 146
(br 150
(k 5 7 0x20c8109f979ee5fa2425f0f53887d4c87cfd362fd526522643cd797946a5)
(br 170
(k 7 11 0xde2fcc791a244fc4d9572387854cbd1314e54afcf66516613655c3e462b32f8a86518e793d85fc5546950f7699ce24c6f8797e10b63b4ce722624e16bf186858ee639170f9885fc4c1bc934492f3dc3e7e18ed3216bf8a93f14ee721e45833a2e7e69afc3c91626da6c70a71ce9b2ae7e95bde4685)
(k 6 11 0x2fca510b5f91341d0b69857c1dce083a2d863ddce85d246995e2fcd745d4d3f87994579ee6b94313f1f4c52335d7e4752b14a49b5da62570b09f6bc1dce123aecc4a9d661e79)))
(br 97
(k 7 14 0x8d1ce9d0872fe62246bf548e74e90f21f2325e35e2621e1e2a57e7baa9944993e3c53a2a435e1e21dce9d32cd444c87468f20fe5494e2570f33a357f1503c88aaadaf0f10f6bafc46e6ae73da540f72fd558e55413e621623ca5f319fa56a7058d551a17cf2c71064c51d4d53a1ed4e12a7b45556d787825f319f92f95c3c53936c77889f87b91c7c8dcc50773845aa47b8d745aac49d0f95a9d7e85)
(br 83
(br 138
(k 5 7 0xab11a2350e1ec4292f3dd54f30f2467986f2955597bc422355979430f755919febf)
(k 7 13 0x4e889955879ecb33ccd4aa8439172f2fe620ce470e743de633cc44d61ed744a0e39d661ce41e4616b98cd61f2f037cbc9fa5f3587c4c8993587afcf6650b11172f8781eeab8eafc559e626aab97c3c8eb9d123c4e723a1bd11978e70f232cbe6b0f3d9430c715132c3e6b31058cae1e0f258c3cbf6392b7b90f4e42fe031d9fd564643d1d4c60e8522613173a148984e99479979ee1ea5))
(br 69
(k 7 10 0x2ccff27c87abc3d9ee43854c8cab22aff339314553ebf08a92a67112224a587a155610a3fe2aab27d7ed718e10ac735e1e1fef712342a2ac7166d769847d3e4c5e6c7788a928c8319c31e2a9f13e54b5d7f4f04f9e6236021fed30f22350f0f9888d6bc549a1e4639ae5fa16aa48cb30ce4ad1343d2f3db5d2b5d)
(k 6 9 0x3fcb30ff3dd0e215aeab1152adfe73a8c5588aaac7b51afc5f89551a7c10ad7558e75993e2ac9f5f84bd3a650ce5fc542571541c73accce9557852a2a83d9c738ff8ad542fd0b312cd466f))))))
(br 128
(br 95
(br 74
(k 6 9 0x45bec38abc434ceab14e519561c51b151357d8ab42848ce6fb29c9f33a241af3f4593e5192b48c87a4634c349fa4648e4efb539ec2232f0f72342eaa46e82b3)
(br 68
(k 7 10 0x39c871bc7d91e9307b24a9aa1df6246e725e7b45aa431c31e9e8b978fb2364c52f85a2dae9f0fe494aaa15ee23d5e39c89bdc9fa1e9993f43e5ed745aac215563edce2ac8b1f667045196aa5350a7b91887a7e958ce7b2ac8b11657bee5ea7)
(k 7 11 0x518ab918f755146268e3150ce48dee23421e1e35e7e65458fb234595187da36714f824e564592f7d88b9197c2c9ed4e850af116979ae9f2ae7e1ee3890aab9189792f8da7c9f91638aac8d8ab1c646af8a923057dde4725454711656691021eaa469ecea5553529d0a48ca711ac38a846c8ca092346c549a135479b445c8c47935459eccaa9)))
(br 115
(br 74
(k 6 10 0x578af2cc8c166fb1465798659cd64e24eaf91c342be46838af599799f93f52c9fc9e8220e8b2ac45a942964eaf32c945994633851d067e28da628d5e25e6f48d1b15)
(br 123
(k 6 8 0xaf2ac3da46a1a6c495353d94352842d5646a70a5958a592a3c9184296442c8d4e2acaa90aa74483794e894789127444cd42bc8f1aa05671d)
(br 81
(k 6 8 0xb320e5990742840ace6b1d09fa5e815994a34d3f83c941666f1368b29e5e34c4d94f3f8384d94f3f22e0715)
(k 7 10 0xbb2744d91eaf22a2766aab22aa50a55d91e0d7459dc459fc30e1e819168f558a5275664b422e4a48e6a6553974226822830f41e4a275419387f13653c3c38abe4623a91a9c5593e11a8b539c481a1e93a3e961f68f14a9b0a544a9c2154e4e94a6f13540e2a4954aab14e29cde8d0a7988a791a0e529965e87))))
(br 105
(k 6 9 0x4d53e8944c19e468593e951258595f0712a4f90b51b1c46d0b4f95646c85c952a27e28e8b47aae26d7059c753e11e59c7487c95561253face46f7)
(br 125
(k 7 13 0x12325b2f04a946b39d895918379568910244ace5f0d1232965f0b08d9894a4492a10d4d65e8924e950892965e27e6785b355e1ec953344690a2ad1222c1966a9d2154d1373f3d8852ac274f66552cbd4f0f1029aa222bd4a116ab1169fa9cba43c5d93122432a961e8dcbd0e46c8d8ab939ec4595ea54ab5c08555cfca514e5793e6185490b3f295573587859cb46197797cd622f7)
(br 85
(br 123
(k 6 9 0x4fc4494e7f35c8f26661a6b110b323c8128289928a735c8f1ae22d1e89328aaa2429c89aac8d0b1d2824fd47928a985490b259fcbdaf0f)
(k 7 11 0x4ab0c6692a0ce955789d2141ec5d90b2f4489d214e33109d618692048a9c45da265e13ac391c354e0df2522c8ab0c14b2f3f8954590aa747c3c8589784d4f7419fa2e2625aa0a3ca0a2496889294ca8b12d5d8ce45a1c3790a45432a15162743d986a991597a2e6b1327e4293a454ce5785291b2f45a561ed7))
(k 6 9 0x1154352aaf20e23b557ba9c5393e50466abc3da9e46858a926a9d1ae2f8f68715257b34956189f19aaf09f4d91547b0c1ee5e1ee460f72f48d0a091b36ab2f8aa9c1ec8b53822e5f1557a551b0f))))))
(br 134
(br 83
(br 135
(br 145
(k 6 10 0xc102bd7671ac925216632f2d2ac98220c4196cab22d0a530854d93145c1c1366f1594c5e2ab978851e295588ab26d866714d94859d073550d3fac8654948598899a14bb3c6a27b)
(br 127
(k 6 10 0x850e20952fd1a3cd3e520e279236631526627ce79aa5a08dacc56622bd6b4c431956b5d265e891622acf2c1)
(br 151
(k 7 11 0x2ae4b4925298860a1c5d25a6fa4dac4965208b2ecc62ed5689156c1a4a63470788f21bd1a718a89b13e8b838389766f0e2813d832a043d9562ad0e5d9bd135914d0e3152f2b594d21df689aca92194429e442bc66335)
(k 7 10 0x234589c4650792c8b11e4e28518673907a3a54305620f2892c5561c444d1d3e19432a15150ca1953a4ab044e90e274953789d256be7b6181bc7922ed68512a3cc54988855aca647a244a879669edcf35))))
(k 7 9 0x5dbfc578ff41843a357723246246839392383bc45187b4188927c255f219d132b7fafc9f95e4f93520c97aee4e27e0e21c4a67e1ee4e950f221d123d9832f6bbec3887fcbdae19b230e32b35d5e5193b4bc97a7f290cd419e32b819432147b334a3115195024690a25aaf44cbd76e7))
(br 125
(br 107
(k 6 9 0x890f68384fc6d128713e2ac55abcca27c55abce225a439c53613f5915f5b10b4944cbc428f61d48544afc6988b5589a926acc9d5e95)
(br 115
(k 6 10 0x2628f81aac54956bf12a2530348acc448958da069f0955fa0e25566a31271271cd2b23aa93e49ca9112cd95abc2448110248cbd6648ccd2925653557cbd12bb)
(k 7 10 0x66855aee5e8925eb325659c670cf59aaa54618c12a6565568997838a1c7b25451d2a43a253f0f18621692a5e91d541875997c3d5e10a4aca4214de3cc953f07085085a38653daa49fa4497a2692116a910e579564fa264a13e8751c919125999c9a8accbd130f1565195e9fa4659c9d2abf)))
(br 97
(k 7 10 0x2bc1c4bb6baac10a7155936334b10f6275833548d06252930f7591156baaca4a352b0f16623e1e27c4ed2f47abe0e2c41c65e9b63bc42c53613a8f10e66a6cb332841d5e55a3c57acc8da1e235769b388ab2cc4692738abd2ae713e20d5222a912355e0429851aab2461f2671ed16a93282ce36731fc3d96259a2c87abd2abf)
(br 146
(br 115
(k 7 10 0x4bcb12fc57a1e43d1622522ab1ae5d90e5559a1c5629b1223c8b13882292c9d9bd12554449e50a9f15e35d6618e6715659a2c33ab2d306f0e64b49cceafaa85fd855156487aacac8de9f06f49d4b6baccf2950ac9c507a382cc1eaaa3)
(k 7 11 0x162c70b191a5eaf0f29f1552ee46938cd2c4438ce938893bcbc4a87921ce29f8789a89597c3daeab12f27e1e838b125ea31124552a9f6393b2970b4bc7c8e21e53e850a4cbcde9a93b0c32fac926956bb4c0f68b54845aa45792f48c8787aacab84543a7d121aeb314b97a171529628c57c7d0baabe42ab0f438ab2be8e63c8d2abf))
(br 153
(k 7 9 0x2ec879153e52a4bd12ab089255a68386f1c48911569a561e9f033a54ab919a622433a561eaf0ff2227f89542a7da64bca91772d03e6aa952ce5e6755b5c3fd461ed3e18445aa4ca116a90f6339169f08b42aad121ec8d8f69f15e456261173587aac8abfc458f62aa6755c8d2abf)
(k 7 12 0x1ed7ea92bc7f9ce43a6cb3057ac49f8790731c27e5ed7698af31c83a7de215e51a3c48d2f468ca48ca22ed2396a6c959ae4bc915dacdce710c727da60f6a92929f5f857b3491afca4cbdce8921e31c97b5da60b191b1c48a1e8735d7e2cc948af91d64858af95a46bf7385f98e83cbd232469ab9de295))))))
(br 146
(br 74
(br 60
(k 7 11 0x8fabcf709fc5682d70af839ee256a52bc9f63838a7c89a2aab21683a4c7c9bdaed322a42df22ac9f8f91b42d664545595ef9216b36bafc42d07478ab8f8b346d0b95847a8659d048dd65e65055946c52c2cb0a8254eb3076bb9cac92b4fe822fcaf85857d6419e7f4183bec35eba48c9adbc29d834ba8860cd4578bf2bc8f35d563ed3f53ac89f29c2bca724d823db5c3d8a72bd82fb14e8aa3e830f)
(br 50
(k 6 9 0xa98f343dcec7060916e725e79986fb87a9c21e7b3e5ee35da60c238b5d0b10a48ca530c3d16ab0d7698d78d854da6d783acc59a1619b232961e39c87bed3f19b53838fb0fbacc9d82af)
(br 160
(br 95
(k 5 8 0x16637a462ccba91166890d77ca46691ae46d4959873acd4661)
(br 85
(k 5 7 0x27e93bcc6b92357c2d130d73d91e5788f458cf0f)
(k 7 11 0x2bc8f35c7b9ae52d274fe0e29c60b0c33abe1e43c5195ea9c1d06fb1e62be1635c959aeaf8d93f52e0e30c9b29c39a4eaf87883abcc10ba30d645799d0646d0f27e838d78d94987dbc5191e7d9ae5999cdee70e635e2a35ce722b0f2a7074190f41c89a0e879ae4f11343cb2731ae9fc54de1cea315e5d107599077da2437aa67d86f519647a2946b8ce9b0871bdaeb327c4fa8cc2d3)))
(k 7 10 0xa31574326a2ae461ce7dc1d0f48cde670fb22ad33a8b331cd321eab28cc3590a727ca32a2acabdf6146c150c4bd5e42d46671462055f5973873a8caf5590b14c839bc27df63e52f166e737a243ed3e579465909f338c739d466169885a8c7b0a71bcf63ed0b33a24519857e3d))))
(br 68
(br 95
(k 6 9 0x1bc7d88b85a4c26b0f3d8879188b85aa4418f71147ba15223dc8b10afb23e1eab23a2ac21cf7230f633cbe1ea710f46d0ba78be43835114969f)
(br 115
(k 7 9 0x11528227e36bb286918bba98ab2966b0f25a8d89f698a760847aac87a9c558fe9f3cd2c54d769585395e79798b329c8aabe0e2bc47aac3995e43a9c9b87cbc5789f2bc428aca168647a9c47aae1ef71e65d8a51bcbb4f86f27ca55789fc1c7b95e3cc3d4ecd)
(k 7 11 0x29c4fa1c5395ecd1164f91549c52b355e22c939eca0cad4e790f7598f74f83ca7c25abb1e49aa569f9965f0f53879a16cd12b9193ef72161cc439946f87cbd5efb093cbd5e22c3babc5395e7911f1326aa993e878788f11e910fe8f91ef329228e4b4792f7dc3deeab021e5e9f878a52be0e25611f2f87a949f6381f72f87a94ab27deed3)))
(k 7 10 0x2fcb11460d749c2d235fa1423d562ace73ed361af0f3ed4e35c7cbdc91a7ebf11643e7e7ca0ea742994518612ed36156519673910b7cd2443ea639cbf7cd652228cab27e9b14987a9cb340cb4518b34f9264795907bac8d77cafcb0961918f354eb2b34883e51eab1f67397ea317eac8bf2fa7c2fa9d0a79)))
(br 74
(k 7 11 0x789336987b2cd7f1f17e31cbf29de31314b0f0af7d8d317e83bc461b9c20f474f8af618c173bee364acd730c2cd7e579aefb858fb1f69f29c3ed4e3ed5f0714ec11564f926a587ca4738d32fcad96459986826187b15ea513eb37d895a9c55a5e4fbec7d9ec7d8c2a515e53b061e34cbf1a6a53062735)
(br 83
(k 7 12 0x5f89b87a22d54f2852224be1e25aab8990f3ca94819fe21cf33fc459590f655d75553c8bb444ff46cbe1e116cd1e5ce39d2f3fd7f15081b9cbf8e87dcbcbf8883fd165daac3f98e45afe2625ea52d63ce8221dce0676690e6f3fe5f5523a7387997a264bd7e0e627977670e65d98c6093b0343cd61e65)
(br 125
(k 6 10 0x40d554d427d0f4b0bb7393e43c4d93f1b444a56b95f2f06f23e36598a557b344451b6ba1e43c42c2e92bf)
(k 7 13 0x31c8db5c4bd3720e2a4f94ae70af739a70715e27cab3c8a52ad0e1769f0ceaf66c3cbf14a55c4c4d8e71a6d75597e214672ecd32fd3e26c73acc2ecf36baacaa99aaf19a9f2fcdf33047b9c7fa1ed75593e0a56b93ed306552952e70bb739416baae5e27cbb2bd9a14ad308eccc3d91f416baae260856baac42cce20dce6baa41450a3a95522a7d7e8b))))))))
(br 99
(br 97
(br 80
(br 145
(k 7 10 0x404a289ccf60a8309e4b9d487a7e978755499c8293220a8adc49fd145d9314557253cbcce8d0da21a9ecd4e20de97c4c4191aa722b0133b3487a569e93914e57cd60240453c3c1d68624e731de02af4ca540de33cad6225f5b44d76116338de6d0de975c86f25d4e85)
(br 154
(k 6 10 0x8b23c49e3689a3ef910245acc4fc8f898d78f85311ed787a5c2a887c4ca4cbc578de47d6cdacd22621ae713f898b15cc3cda47c45c3d134ba1487845c3c2e9326d8a88b4b92b49d1b47d6695)
(br 163
(k 6 8 0x8990d4292a2e4f11724ac3deb3f12785847cfe261d4954b63e07598a5b712529587a5c47c9fc4d0af9)
(br 73
(k 5 8 0x25683895336364ad1b19b3f339bc9f23c4160e22d0b4b889cfc8b8a92b0f)
(k 7 11 0x23695abc3b915a58b3455cf2f13fa4a7a96915255cf1f12d4b9398ac3c8ea529693b83819e3a96cfe2641d4f10a4acfe3613a8f214959392d22b2b25a43e522ee3697a567112b4193f25ecd45885a3645c1c419b51a6720e9c90f948899af0f9889f9b6561b65e85b59bc2cd3f7a90b41c9f91597c4de247d1b27a80c55ce272f51ae4aa5c97c1c4fe72948f55550197c561e81)))))
(br 92
(br 70
(k 7 13 0x44c4ae1625c9fc562683bc48fa56524a9214958db9c47460cb429d2b2f8f62a4cb31aa9294a84bcb5ea1439799cc14fe2b0f11d4ae8a08316662204539663a8504543996aa5762a2564561e7b4ac8c1ed3f8fa0e4465648d07256712468f9ee7a47c9723a8fc1e9305)
(br 74
(k 6 10 0x47d0107baa83dd552e09d9ca4a9718235d2f353289b4a460cd4f30f1234bd1f4ae223ce361b4973049a935328f27b87b9c41d2b2f8d74b86f136524b30f21e8f90f8da0c8fa1e8db5cf705)
(k 7 11 0x5487b5383d9e4838f70527e9784d662694be1ef10793db9d3652c8fa1e58a2d2e8523e89a462149ca3af509b1ed2e3046b8f389a5cca214973ccd61e2368f8a9aa9948523a91a3687860a0e3f357393923e958839eaa4898832ae3da5e3f350652892f47d2b2ed260a9d)))
(br 74
(br 115
(k 7 11 0xcd0bf2345449d1b79893a2b5543e4a4451595b041fc799de9280886a03234ac87a571b2f92e21e5263e9d21e8fbdc86c6cf6a9236959e613f30445a5e1f414164a2572325e1ab10ca3c92380897a5715445e6b3)
(k 7 10 0x54e8e9583d95257a361a7508d8f91b5495e8320f0108d1e59a6087b08f9a9e48d5389913a8d9ec4c8f68d25d520f75510792d041eeaa4968297235630f1664b93925e7a1238fa0c9588523c7b878429ed074190f4bc95624ac25e930f20e247258783dc45498fa0d5305))
(br 78
(k 6 10 0x11314e54c3c89883918214e253cbc29ccb35878b12cdcf0d15244d2326b0f4b8a924e4d47597acdcf0123e4fe262a40cb35235533130458a5e1ef5)
(k 7 10 0x12ef186a9c41448c8b311e30d539f4c10ea39cf1428a7468f139c44d4e8d21e73b34ca25e023dcf1097c3d4e8d7a84d96ce70f640a8e3348791a0c3cd9a96a5c27f15414f553a34faa921e828a74287521453a361a2150d11e27f054bcc153c94fa226f112e0f6852568d53c3deab1)))))
(br 146
(br 82
(br 115
(k 7 12 0x23c85a5eb312b43d8228d363dd050b32b212bb21285bcc408f301599f450d321d51e1ad4640452e168abcd6623e7f28c78b344b61f2f5da248d882d26164f8a18fb1b4150b20a85ace56292acacc793c5e623c26e827d08f2d86b5782d8f2931ac939ed83438788f0f2b380a5427d2b5261624c7b26d0b29250ea63066a97a1e1e27cbb43e0ab9)
(br 105
(k 7 10 0x479bc85a4c256462cc9ba3e958589342e5647c7d2168fa39d442d2f478fa44887162932a67b0fa47c2d2a2c52f42caca0a979ed730f10f44c4a883be4fa43d727b978416ba23d2f7c9f412c614c97d2a74160a541eea621692b985b5c9f)
(br 120
(k 7 10 0x6b9ec8aa7c12a3e8df634f84997213e793eced2f6bc1c255625d9af131534f81f50e7b918a9abaa4a1c9f0bb2e686544fa7b97c3c9fa4e97858cfc48ea32f899532a2a4cbc58a5e7d1625265eb90b14595b3da561ef3)
(k 7 10 0x26453a14aca822828b26c4a97293a5a4ec11727b07d2ce56878b94f8a31ec1274b7ca167d2bab96b89592b4f9767d12a8f10b95976b30f60f30b2ecfa25e7b5cb5cdf052262b2f926c58a3c4fa92b98591f1496bc2e0a255012ecf3918b911e20a7b5cd6c479051e4f695172d70959183da541ed2b4985b061e97))))
(br 74
(br 88
(k 7 12 0x1824bb9c25e8eaca6ad309f8d923878bf25d2344c69c1c1ed7e48d074192f0fa9849dcec10af85a1f239590f34c47966bf25e7f4109725e7b8789325e2651c79a5e8fc4c2d9414594f3dc3e4627c9348e0ef11263d90f42d2e838379272b5984997e379067d47cb32563dd3f9c8a9ce53f879ee4705)
(br 79
(k 4 6 0x216bf10f41cf241de223e8590b3dc1e0ab9)
(k 7 11 0x2cc5f9a68282daa61e1f45faa49ca02b3919ec0f6a92cde2f30a3698a31ae93acd7e82c2c6090d57966e7105229150b286c8c87b055e17e78c549707b4188d9ed7e4bc8d52414e70d325cbf80c8c34d41808a9afdae82c2c78bcd668720a5f8a98782d92341aa48297eb317e2be1ec1a08f12fc539530f0b391c14f634c3a8c15792759afc59c1616304b91125552b43d82af21682a0279acdce93)))
(br 102
(k 6 9 0x78a24505ce78a0a7d0a7879e223e0a44abc1b68243535789053892f28c4c65e9f3eafc4f9e69192e21c9f5f87b2468727e0aa90f243c2ce73053887939c83a46f116691c14fab1)
(k 7 11 0x4b89fa7d7e78aa46097e78ac427dee8284fd2643c4d057888727d7e22a34e469b28c459a6970f64b8e71ef0f2feaa1ec973c84bc4de225c83a7e6b9ee0a935c8bf3c425d073e4f2829c4739235f955272a8ac2f11f305ad8a943453be65e7d12e369232268dd6d2f9aae56285))))
(br 132
(br 74
(k 7 11 0xb317e878a173cd52913b4f852d26161824bac4b3295cf1f1ee79a16878f321646a4cb11a6a5308b316705216d3182bf43ce62170f2fd9b2b216292aac2e1e0a31eeab0b5f90f13527f1b9ebcc85c05cf27012e56b33388d1ec43d5e59b9c95a4e468c10e63099c3a9eeaab1868af0f64cacc5296650cd60323)
(k 7 12 0x1630d25691a0a2aaf94343292382abc91afce617e51d564e2fd1312773be426f6f514ce86c8d76a113b39e1a2841ee470daa84067ae710e1d562a19a8b32c52e9d10f39d23869622348ea0489a4648c5db9eb73512e59a470550b341ce9bbcc47d1b828f366a274950885a850f1432313d938f791b9e02a5))
(br 83
(br 121
(k 6 9 0x9d07b92a8d91829656b9255e31112b3064e2948d3c65f150a5509e24584dcf197a94454a597a3577131355ca92234a52c66252d2f7a8b13d4f612d46c4d770f)
(br 145
(k 7 11 0x98a1a3391d234f94360e19d2f9592c4344a9624690152cae5e234a58396c33aec5f95e419318e94114342c7602338529014aabe0e1826714a4aa1b0787a4c41a628091d435018394320a7d5545292b010b14283ed754a2c4cd0f2a52766b3111a24e9558c361e7b)
(k 7 13 0x2ee06f12fc6692a528f21524b35cbb468399af2b10d254b939a4e6bd6c66aecde58d275fc3c306560a582a3c7c982bf89842a2c9a8cd8ea2447a944ab061e47489cb453e06d30a52ce562e63b059da4c22b3751c26c7b789a72f81882c542860b1d838792343363a892943d82e495378f27b0b24acfaa53988d4dcbe1e9f)))
(br 76
(br 128
(k 7 10 0x39cbf1465fa845064642c7b5f923195417390b4d49c9172325e7388b91c5483a2a1cd2791abc5ae5e49e4649e16b350a54578a0b9d669d07987889a3687cbc9c93d4d457a5682a9c8d0b5089523c7911591a16a10a92561e10e6d2a4958ad05cea5)
(br 134
(k 7 11 0x95c4d1b2968d87b4aa272f13e6b86f445274aeab0b12b574254718fa7e7609b4aa7c2c52a7b9782c4de28a955fcac2fd2a9f85bc43291522a4553f6b2629a8bfa49ee5f0f0832ecca4bd3112bb5931a393188d14ea17e5f262834285d24d5910f2eeb2cd8a83da2a59cec524ea87cbd114ab9c66962879762a4bf2c5062c497aee2626c93126598e757cac1ed1b548bf58a0c1ecaf2c6b2a8c3d2b23)
(br 80
(br 152
(k 6 10 0x5f9d4651b48a9066f15e5d97f2326a0933ccbb27cdb352ab3434d2e1e70f39c89c8d7648c9ac4d7e8511f66837b5cf30d78d8cd85abcbb9ba26a5)
(br 164
(k 6 8 0x10520e9511283b3439d0ba1876a519a798cd23ea573aec8d8878f873c7d2ab311f46d3e224f92ce5e1771b73835d0b1d5042163a166959cdae16bf)
(k 7 10 0x6f0df6b0df0720e48d76831514e5025442ab366a22a8f882abcbf91a35f3371f21f29abcd764d4f95fc4c1bd232fe2a16b95c549cc8c43c7d66950da177237c8a0c559a0734f9e71517f231e64993e24c9cc8d7e454a0c6d23579b491a726b91b79acd2a3cc89aed4b3d)))
(k 7 11 0x23e2ccbf858a987841afe4617628e16bf89d54469e26990b5f8de49c54518a3236f343cbb9b90f2ee26a51462bd3a11537aec2a8eaaf6690f3ccbb0bb439946bb4c6b9766685f51a26f152a241ee5e1ee462fc9306f59c8c5791159b9e561ce0f71f91aa48d8bf91a3eb141858c7d3e39cf122278acde647d1b3c48db4c89a36bf6b8d311369857b061f3511b549ae1ce3daa63e35d1f59c169295))))
(br 69
(br 160
(k 7 9 0x8d2741070f44deab110f899122930b43c4ae1697c4dea21ee780a942c53a174829b444e6a551959a41491a0c5dc4d1a52a848794943c4694b150f358c4e5e2fc5894b1316252c3e561cea52c480c544057ecd8d82c4ce79cf457c064695)
(br 174
(br 145
(k 6 9 0x11ab921a5cac427b05468b925619cdeb10b93791a43afd0aa1046afd421c4c15790120283a9e93599132273d15741a1f0d58a54286264a8bb3cc3d87b98c3d72a5)
(br 151
(k 6 10 0x34d0543ce289ac4b588d829137a836ac489afd0aa110a10e44d7f150f70546ae441566508af2e473b051a43d1358a5442d0f4a80fb31439432627d3dc3d721f5051ae21cfad343e26a5)
(k 7 11 0x85509628acfe620a550cc50d94c2c5c88d2e4b12966210a52a84b9256530f1727aa6a43d0b98c4c294bf898295730f4f889cfde62c42933f50c1458b4c41495498a12c4c1a3afc52931255630f8588a90aa10faa515e5990f5290d58a55cf2b)))
(br 145
(k 7 10 0x891630d08558895976879c6b65553d2ecbf89a849e8af2cc469e2b186a545094b010954692b588952944289533ac4de25c19d2b1517e854982561f354389d059879e680976a522a78935879e680a54f6b9)
(k 7 12 0x44d1b27214d2f0f1a695a36172bf2c61e1c458a0c3dae482c1c4d5ea8091522a6717e7b5cc3ea69f1152548aae60a44de22aab32c4a3a6a7ca2aa15f8b5c4da604b50afc509627111252a2ab920a3e5155fc6d074f837ae4f12b6d30958dafcf72f22221ab129419ed6456a645496a128e2c4a595a563e2ecc12c61ee70a55d852c4de22031522a88cadce14a58bd48aa849889d2966ab92561ef3))))
(br 62
(br 160
(k 7 13 0x51c475074688789907230dea30d727e2a4550610f2f2fe273d24e918a9274589bd232f90712354c3d06284a917e5d9528717eb124e2611a41aa62a2ec47c3ca3a1f3717687c4d4b3121618258d766e43d063045fac45da9626f50bb5289f24621cf728dcea554c0459a0e8aa460a541d3e13e97a96571b1ae4f9e71548e7a44d0f087a9583157a9232947393f91ace0295)
(br 145
(k 7 10 0x19d36284a92c506e710629576599bc8d8a51c48511b5499d3610aa9295768710a6084157258caca623ab92aac12c60e0e795d2c588ca958c18a96de64f501434f98da4c436b64f52a126b121c94a7a9508da1d52bf5c8a9296027b)
(br 163
(k 6 10 0x26ca309592d1e51ac4a511b5190f46d06f3105519a64d8a55da1c2e63a17ebb8f8bb878f98da7c4d860c4e56294c13e63693)
(br 82
(k 6 10 0x43d051ae1a71f1a71b4fcec47d1b6b9768091b34d3e2e4f122a9c972d33dcbc2e63e87b9c739e24c61ef3)
(br 181
(k 7 10 0x8d10628d1ae70c1519626f11a3797e21ea9739ec8fa3a79882915739a70320217ea95dc365e8711b43cf683a2a7c87aa02a912ab940866a5ebb1294aac48aae4de9f1421c495598bf1ceb360886bd505252955884565694a557293)
(k 7 11 0x1e2475a68723e8eb9c78942f32365c9769f1ce44c7cc6de64551d4b4d341676930d705cc560e414d38fa369f9d8f11a7531ae5f8b9789ec8a83dc6d7e2c5a69f9782ee5f151064f9771f09594c3dce43de759))))))
(k 7 12 0x11ea513a1a70b02cd261680a268f52bd452a243e50e22641cd56227a6d1959a5550507c8ecbb3385951cdc5dc4c4ac9ec6d5e5da0d1a52a84878936b85939d46304a15f843d826b182d710733946a15789ba4f0b1e680c6c2970b939079185fc0636932566ba02a55985519c24f2b8dcf487bd56295))))))))
(br 95
(br 74
(br 149
(br 145
(k 7 11 0x589d4a71562ac42ac4da2ac6f28e4b4c99c80a2a3686740532e713244d56086a2dff670ab26517773b82ae733d95c3d8fe9953c3c2cd264c859a4c42aac28516991f87322c3896693a188b0b345a645990645ac436af6ab33845ddc9ebfc50c4c46962733dbdc0ceb137850bdca749b4c9fa4a2349aa86022aab1235151ce7b9cd824950d21a75153014c87d9cc59a64418e6b110621aacceaf)
(br 127
(k 6 10 0x35c82a2286888b9d270674c94e142d729d170f21ef73dd348495e50555425ee26b0993be446972868991274c9114251aa310d4251aaf2c6aac1)
(br 136
(k 6 10 0x13346c214a95cc3d270459f6b9a6a242ad0b07b5cc3d1630e362aae724cab264c357c549791b9b9ae2bdce93acc49a162e5cec1)
(br 154
(k 7 11 0x6bc6c4c94f0f0b16084592751c4c50c6df293073879ee12c856991b3dd469f0696b88a9f284c9d4619c6ba2c264ce4bd1715878892ccf97b897c54f957aac86a2a304a127cb18db9c4561e2a4b38d90943d1b3f828636e7115508f954966d74589923ef92cd5ec3)
(br 163
(k 6 10 0x226a0c942bc8b9ea4b052164268282a9a891321cd3e14e84a8c8b4988b2bd8623c86a4aaf29642de28b58822e1ae730d52f914657a4e42dce1cf1b44d0d42d26c1)
(k 7 10 0x1dcd721ea70af9b87b6bc2c8790f47e0a21e8b28caf97aac538a0a2daec3216868f90a9a4c15418db9c6b9050b38db5d8644c6bc6e5e35e1629a3c6831b43457c2dce6f0f743e5235d5f07b879ef53828a6a52284afa094110b05b5c6dce28c3061ed708f57b9c3f95e51c9e1693))))))
(br 124
(br 141
(k 5 9 0xa0925aca1c92a4ec308724cc322d424d61a126a310ea92c64b470a1489469f)
(k 7 12 0x588b189bdca324e34e461a7391ef55142d789897c4c4e49f7bc7ed67b21a1397bacc82cf50d918d70a17bc8c272b1698a96bcbe2648cff28e3dd574fdae9c89cbdeab6b15221cd75083ad55634b8fa2c8f91f6b9232726bc7d5e24e4d5096bc4d462ab2315284c7c4d672489356bc4deeab2261ec9ca7e679193f2be3e12e57c7c61a1327a4827e8ba39af2f4a4a2987278684f9474b34c3c8d7a0c9e4b0b))
(br 134
(br 145
(k 7 10 0x30c428ce872ac69a4e999ec3feae738ab93a0c2c636304854588da16c15790b4b841c6c21d52285628b24eab33d1c1dd0e24cc312946942874589aa1d4d116a911aaaac4a73d84b29c872bc425514285897c849eeaa6755c3c5796619d5646c6508ba6a35521ce30d27559f63ec4b21cf73510e558f64ccf54301)
(br 133
(k 5 7 0xf6e79fca430e7e34d0e304a4cfe8e6bcbc35e9a59a8e46c8a966af3068a52455986914067f27)
(br 127
(k 5 7 0x43c4cd2743cf6a121e5550f458b1a5b0455a9650c5591a4fd2e5315)
(br 151
(k 7 9 0x1830f0d72d287898429ecc187a2c8790f45d2c6b95e4d53f899292b3355349ac561eab08b2cd0e34d3e2b27d21e6ba2c87a64f62933f2b3152cd871b045d1d352244a61e49e026b9ee7e27c73a4f0159982fb)
(k 7 13 0xb124e35e3e1121e48522cf68ad4e1eab21e8fa369f23e0b3478f6fb46e4e1277d91697454328a8a5c8b4feaa25d27509ee1ec30ab166c38f8ab93c442cc973069649df60f69f0f68aaacb591525d1e3db0e1f2909f966fb9381cca34fcd636e7)))))
(br 89
(k 7 11 0x1864f96b82c7d1b1ea80c2c5585719cf62647b19e7222c7b2ac9980c8c0c31eed65585d27df7058f86bc1435cbb2f8d9251399f8d769c7c9b9af1b182556b22bd272785d2488a4e7d8f54950191830dae8b0d745aacfb8f87330c4f8f661b5e3735)
(br 154
(k 7 12 0x22cb11f648e362031525d1687097cfc3d646f79c89f9ef238084c90e8b46c9fa3645cbcff879ec91a2a0589dc7b33c3e7e45421df64c9b489578406467720c890d27b7b8891ed16ab1f66b88b1066bc6d0a55448def01236292852ee91d55ef0f3db0c8f880c548fbdca35581ed0a1ed2f0f1a64bc7df60cd739ec619af3f456369f)
(k 6 11 0x29cf72f39d2947c61c6c94c2c73877559863ed1347d552268fce50f3dd644e61623e479b55625d8747101738971fc8b6187719d562167ace45090b7dc04928975c822ded0baac3cf723))))))
(br 102
(br 84
(k 7 11 0x1d442d1b15247250a78aa8e28ec327e4b3f24673a16439354fa4a892629190b9f9563d87b4acff8a92313f89a368fd260a9aa844fc9fc2e8e2343d996222bcf708d3dcfe470112530c991f4405425d8a84b946264ce579176914997a6a40647553a89722c459ec48893bed1e45aaccb0d)
(k 7 11 0x22b011fe9aa24a39fe134a71124c8bb2ad0b379aa84195562b28dcbd0b2167fc553e2447510aa710f42e629f0bb4f85da7eaa4bd0b78a253211342cd47f9566196c872030b0ff3d8ff2d90e85a2c2a8ff42a7d430d0935741571f186f782d264a114aea92758089f30caacbc5598727868c315647d87050879792f42e6e939bc42e4e475ee930e29ba0286c8c6190e1569221c24e56c3389099bcd542b3))
(br 66
(br 84
(br 159
(k 7 10 0xb96baac9f0da14f0f3db0d4702ba8c8b8588b7390b43c42df692c9c9ac4c9292f39e6ad7558a12e40a197c3cf6a726239cd786a4a8b619741fc9999cf624a1ee02f7127809726755880a267b2ac1ec5133b0d1723)
(br 123
(k 5 7 0xf59ad341f6ab11250a7cc39acc422dea50a0229a7b1f692aae5723)
(br 141
(k 6 7 0x10b51d110c34190e45c8c889114f91122331739470b9a6a631161cac2648b4388b738fb4953e3d445994b92858735)
(k 7 11 0xe73ec3dc3d2b98a2a5d1f66191221a89c9c97853a92a161c3cf630e2b3520a14e7b87a2aff07b8fa2639cff8a88923e4d5ae739ff1548e961123dc7c97c4cff1fe7390f23ab84565f131159a90d88c7c7394982bfc808f521e1b23998c31428748c4f8c32e9fe5f0ff3b9234d50e4bd4e7b2261e8b))))
(k 7 12 0xab21c4bb0ca4a6230e6b131564c87b48d0f0110e6195643cbb3da9c44ca73387b21cab1474d5234392ec38787b2ace75d8e725e91a1e028b12e29cfa4c4a7508789047d2265da8516b12621f70f46dea27e989f61a0da28e53cbe1a6f04d1dd3253897619f646c52636fb37cd44cc95c266a0f6a786bfd429f))
(br 70
(br 124
(k 7 11 0x1ee267d10baa9955331095a4693d151541915899554554f0d073c6cff24f0ba4839c266e49c7faed4e256859098fd24848af28e173729c69887459761bc993ac4eaa137a09bc2bcbb918bb7fa644f6b635e268b0bb34e4619c8b7fa9e2a42c9eb9c46dce859bc4588b39884c7d135dd1c89a36931ee5d8f79ec8e0aa1)
(br 134
(k 7 13 0xa3bed0b3fca748c2ed1665093c2e7e44e46753d429b2380845c8cff53c54988bb25c3d92e8b7aac45787daed562aa21d566545b047f8accbd473fec620c25e230114b919015267f558581474785cfc4c6171108b98bfc3da8b233a92f42c73a2622cbb53a03231325396335d0f45bfe2a10f53cbc9fd1c93a8e8984fe1e7b53c8c3d83dcccfa4c5494c913097a5d25162ec7b53bfdeaa9)
(k 7 11 0x80c541ae8b8a91533ae4217319188b2be2246c57c2cff48e8a1fe21711aacc442e62a2c8cea2e4a4a245cc8e0a4bcc339d0b1871b172af09957c8e2a27c85a248a8f6b9053c3cd797a16f511e46cce4587d51d1c406168a82e65687a3f4982974252675c887b0c879edea15667096859ec5554d3d95715161535554f4f6f580c8e7ea9)))
(k 6 8 0x2c45897d2511b44e5e8584592ec3a384cb0c539ee46a914748c6bbfd522c4a8a844beb2a989827f0f3dc8c2c5164fbfc458fb4fcbd4f0d)))))
(br 97
(br 74
(br 135
(br 134
(k 7 10 0x14d08d8ad643da0e29d834914e39c972b26592c8c29caf304a9328c14687b25ca6c554329071579825489706f16d4e2c4a94b9ec0b27b4bb06aa2029712e710a735cbe3d92ea9304ca24e23dce6d14e7b0f67da5d4335)
(k 7 11 0x16d0a3da9caf1ce45529469fc173233da5c8a8851fe7e1ee8735caf3688b4b8a11fca488b3de02e7142a71f62e5498f84f07a3989f557b8751725945a5cf64541c63e7da5d3f35060ac48f1527f0cd9189aa3e2a60abdce1649f8f257c548a81753aa1a68a93f9ecc15381fd4e1574d5c9ec1ed7254c5453b05af2b))
(br 115
(br 149
(k 6 8 0x1628f46c4463e152771be7e0bea98da2c5391b549fc49e1a306222a454be4c18d88da4ca94062aaf)
(k 7 11 0x454850a4c7de63de027b0d78da2b3f24a49d1fa4857a2a88c9d1f79892c1c458c127ea49752f1f6b92f48c4d55e47c9e02b323e1571fa492349c479278abcc52d338fa4ed79e8b31ee83abd4724e53b5c82ac64af90d78f848eaa1ed16911074bb5e7e2530748d5e11eb31fc5887b4ea5c11eb37dabe4e2a4235693aabc50a443fb5e370d))
(br 130
(k 6 9 0x1152a4972668d837abc9727e7e24a91a5c8d850ce646af7cc1c4964646d232468fbe50648c47e92b323e8d83dd5646f94889ac7c9a9f31b4fbdc5991f5581767f1f4b852d671f7b837ace36d7)
(br 125
(k 7 14 0x47c9e1a1d50d06f489294968e4fcfd2f0720e4358221ac13fa360c186c9d2ed70a99f98213550acd0e4fd2e4fd2b21242535a493b4bd3556541928565e709aa93580acc2ce0225ec1aac364e5543a93f2509f05b4b9d567491554893f0d83abc4065e495099f84fc6c91c066af7)
(k 6 9 0x95c2c4bb5c89bdc1279e8751829149e1a978389ac04122979f87cc2c7acaeaf1f14220c9186c1d5e42480cd451e4a284c11067baabe5ef23)))))
(br 134
(br 102
(k 7 10 0x2a4997d9e2041c9caa32c8d42af166578a7508972bdf62c4a7132af78c1c5793e0caa7549074c52310b290aa42cd5430f14e2bca74c8513c447a2d621d4655483d94e65215352529ac544a53587a1c9a9c542e7)
(br 88
(k 6 10 0xaf0851d5274b95e25caf7d92578c1c5792e2348553c3c928a29bd2314748ca1a2a6a9d3a8a710f27838a2e5653a850ae7)
(k 7 11 0x57a346b84b9066721e2be460f74521f13329eaa746822c43a6e5e43e26d71139fa9d0aa909790ee708acbd76a7083d1c80c8e5eaf4690f29c838717384fe1e7b53cbd1342a84838fb6b859c9dce2cc57c1c59b9c59b5c35c57b9d663ec508a154c3d4e5d978831ae7d21e41aacaf080c9dce20f2f878f957a84878811f66393a9d0e15650cd42866a5265e4bd52a715629c7d54b5e269d)))
(br 124
(k 6 10 0x47b9c7b9623c4b1929f435ce727b07236f7a293d1ef1b1ee6bc4e6a39cd723f5324635e3f3d8285562629e4682c1c47e0ad723e46e62e711f8291f23e3791f1bcef5591bdd0aa1)
(br 89
(k 7 11 0x3dc35ca7508650ce4f9af055c9ea15678a0ad720ae795835d567d91d73cbc9788fb9e3af712e22cde4987b5cc169210157c9c8da0ad72468f97224f2f80b9c579ae539ea2232f0ff270ff2380bde6a9d16212f0720aa4bdc798fab12a64a8087da1c414e31f14e23b05a4c1c91a6a23f4982bdd42cd)
(br 84
(br 159
(k 7 11 0x21e08d97c3e2aa70d72d92f251ee25f0f6b8194f61f6654287b25cfa0b198cbd1b0f53bd41ee752148fc169251d0f1264bb5e262047d0ce8505913b3525e85879ed4ea10d71ae6b1747abdca4c151a0653f8fa6710f53887c15ce7b4e84141427b2ecbccf0f20ae71e617c369fe1ef710f2ae267bb5d0ab9)
(k 7 12 0x22a91abc15e8d02ea365e2c65a4153a7b87a9c46c45c7ca720aaf50888c1572e71ea1172f21f138ab5c0f70f0f6a735cca1ae8303d9961ea77a81761e9723e20a80a269729e1e7b5086d1945d0414d22e8ca9787887c1465739ed726684ea9cd712332bdc4e90573887a36f16bae446dce25f1544dae09d539ee1e43c8fa1f237ba850b35))
(k 5 8 0xa3a84b91425c88299b1553c3c50972d7083404a74e91f43d053dc53b354225d7335))))))
(br 93
(br 82
(br 124
(k 5 7 0x73c6c6bc4c4163e0ee4fa1c828af4165eb373c944bd058f9064154e132d729e26a1)
(br 129
(k 7 13 0x608286920469f50e8b9883d90e8b80cbd4e3d5011ed3f0f35c14313a080fa870faa79787d58cc489bd61e11622e7aa114945ae60a2244ca8443ae48f889a5c87989f5a6ff20221d2f9884bd133120a3e9f6b913d46c06221ec26e1654f2f28cfb3108716353cba1f46543cbd17018a8505524f94997a24a4a843fae636e7)
(k 7 9 0x829a64052573a248792e46dceb914e3350aa126e5097243d4e334284b98299a7b73cac4f95e22487c043ee36b97385caace76baa45092f8f8829a72f6b888bed2b21257c9c4c8f6579014465f2307b5c82e4f705a4c7dceb3)))
(br 102
(k 7 11 0x8f94e0ce8913d4c9b484a36859ba84448e726b0f3fd432b014f35448a78aa85fe2249aa7a475354488510b359891b0e28b26e678aa85cf032461424cc8e3e15e8715eab27e1e1294bc2425d4253c8dfe0e2b126445932a713e45449d2f3ad54f14ca244d6628a935514e2a173c34b3)
(br 70
(br 124
(k 6 12 0x4563e6b9ce23c891628329dff0d22a589498284f9164cc3493c251544dfe1bc82905146559ea0c379fe2e9462131f82d241bc8b4268a0de45cf62a717382930982c7cff1ff136b91528d134154ea1)
(br 134
(k 7 10 0x872c45890f1f10e29e461dc4d8fb47a1c2a62aa797c3c225562acc197b5c10e97bed1225f15538454bb2f28d420e32358b9c5890e15289099978e751a869225e51a84b1388a314643aa491ac50620496aa44b9ae8b8987a90f8aaa54eff)
(k 7 11 0x20a58abc88b5c4062a1751182962e7044d260a7abfc15e5cc151239e2a20a897fa7c2e4a722b2f08797a0a9f879ae0a797cc47dc6c4c50197c74808855cc445cc1498897cc53d50854cbe031573854cc447e0a43d1398854cc62aa113e10f31042a1e630f09799c15164550553ae487851a1ea98abd5ff03)))
(k 7 12 0x10e58c3cd727c1eca1548a134d3eff1f6828d71ae8b55843c3501738699ce22d2e22c3fd16a755c0d7225c82bfcb9588e712f20a7b7f92f415cf031fe4353173be422cf95387d91653cbc7cc15ce22c1bd353fe26f96baac0ee4bc348f9fe37be5ceb11fe3fd3758a7d4285))))
(br 96
(br 74
(br 105
(k 7 11 0xb31ff0d40c48e0e48dee7f883c951f455cf552369e87d14a8f146f707d23e0e8db9e4a81d1c24dee23ca773cac81891ac443cbce753c3c13b37c0c42e4a81a5d4a24c2528d86bfc8ab9d4621e933e52f39d4e46c73c7c73a166f1378590d454a0c2d1b97a1d66d7)
(br 115
(k 7 11 0x13f49c478ff4b4251522b030f38a88ab5d0f8183caab1524aaac3e56a72469392583845bcd258a9258d83ed26a1a162af55889cc7ba7b2706724e7b1595abc08783c9515446aa26a88a3c93911819bc88a2aaf9584f64f094443c92f49e83157990b4449a849d04bb1506fa5a172514b4594b4bc7daeb3)
(k 7 10 0x79a9c79833c7cf7958838691f43419c597ca1b5523ef34babc7aa4a2172b21b151fe9757852895a4e823d9e54f0f1ee127979e70f53895c2c879273de569303ca4e4e49e56f35783ce1288a3488a9c425117991142d26af2230321642c8d49c35aefb)))
(br 89
(k 4 8 0x1a6d720e1e69734cab7b8d36b9ce9d)
(br 129
(k 7 10 0x972c48790621c977a972a526a08fa6da6f523eb95285cb9d46d71ea4497210f0f3d48f122892e5fe2e5ceab25e4c5417f889504978ab7f8872ae82f509ac4d5635d0f439953a20c39d2f2cc3c4adce3fce76b8e74be1eb909aa62ff0fb2f87bd54aa7)
(k 6 10 0x87858c3dfea715609755bfc1495593e5f0f538a76ba740978791247bfd564555e1fe8b2bdae8d073b4e8e39e5608789a16d339dae11eab2bc32a9c3fca769b5e1af9))))
(br 102
(br 89
(k 7 11 0x1e63cd1b42c858a92849579bed0e3c4a14f852a8442d2a52bc4203234394149895295e619ca385bee4eaf0869bd2e4054a272fb42d234390b46c1f64b0514e4a52a14b3b92bc53f071624ad4152425c8e0a46d1121c4887f2be56254a580c8df605d4d50e4fcbc84bcc202a53f95e474f343c8d4223e48cf327e12a11e64d53e88a5448d114ac0556f7)
(br 87
(br 134
(k 7 11 0x1d47d956650f2388713aac48783abec524eae70eaf144a642ac9927caa32a84808ab3393225d2313f077892f42d077d855cd4424993ed2608b2312f3555d4c4d90e0cf3555cbc849354ca7e1e0672f92e45292264fba29d425638c8e4a27f0f46d238494e55d2b7dcd5ce95)
(br 84
(k 6 9 0x29c498933a8f352bec0bb0f4994a4fc942354e2ac8d7d853c3c95b9c5291afb478ab235329513f7d888bed1f010f32e898b9c9a90b91aac877d94ea1)
(k 7 10 0x2467922a91a16a139c91a2a456aa8d046c261e535237d84594e7dcd4f373a4c3dc2d886679192539e2aab21e7d9ce5187d9e4a10da3caac88a92e74ca9439c92a651249473c2473a8c5588aaae3e994a82692b091074549a157350899ad24aa4d50726b154aa65429f)))
(k 6 10 0x21f0d21a1b53ea1095a861e54873842a961f318184b9e24503dc3e5e43dce43dfe459074fa161aa7)))
(br 107
(br 129
(k 6 9 0x7b0899edfe8b3ec859ceb3126236fb738e77fa8c9d83dc750f7384696c8b22673a0a7b7fa9c2760a254e712afb0973e9f7053d91d22c254a58dbc48db9c4a53514b478dbed469f)
(br 89
(k 6 9 0x1054d493126558ab978ab738959e5461573306f82843b9de3252e91b24e8dbc4e72168da3e92b4cf695078a2c45885a2e4ad33d846de6f108797b4c92b9d46a5)
(k 7 11 0x22a930d343d163c4d339cfa7d8dea51f64591549abc5195e3788528caf92833abca37d89350c978d2a31053fe7e3c543879ec8a99d16ab20a41473c6cf6236f114a88becab518970833c636a3078bee369d0fb8d8fb51a566a9f13f4b8fb5788724c7da2a26b151173f4aaacce21c3edee22516ab42889a2aab1568525a7d9e273a9546a9)))
(k 6 8 0x48cceaf15ee710f459ce47419dfe8b3ed2e4bc5588b2ae5f0f040a163a15640a161ee753c0c4060e7b895295ceb3)))))))))
(br 96
(br 122
(br 134
(br 74
(br 100
(k 6 10 0xef2fc93a2e24f2f6b8858f7275fd2455c1dcdf270dec735e5e0fb93d25fe42d198ba8c15e9a48c4ecf727a4915267350e68781ccdefb1ee4e81d265ea7)
(k 7 11 0xaf35c1074ba38ff24f0b0f68d96257c8daebf14ed30bfa387fa9caf95927237515247fa5f216bbec24ea64d4f66187997923079a9bfd2f30d5e09b1edfe2fe468b9874958c3c379fe18c5f9bc5fa1c5f95e83a3861926c72bca79584bb0c3d95b97986a70bf97a9a9aac61f19))
(br 78
(k 6 8 0x8cb1ca329c879ae971fe538b16bbec639ae5994ed3089a5dfe49d0326a19d2d97c3d4e24e9143ddeab)
(br 98
(k 6 8 0x5d922972bca321e28e2e1aeaf7da4c1235dafd66990ef10a97c3d167d84bc3c87bbc19d271de1e5dafd32ab)
(br 66
(k 7 9 0x4984bb0e1ec71f63b98ed70ee458ff4b91722d26bf0e2898485f68f7f8997783b9f70f2ec8b5faac24f193ec8cc3d6248cff1fe4d5f858c3c2c61e5fc8c8790f8ba1c49dde87aaeae5242c5f6698558cb495fd54878fb6b9e44598622d0e19c3b9170f55c665ea7)
(k 7 9 0x1a64bb5cbf12f4c592ef17e464d3438c735d26a31de35cc7878d77d889a4d7eb120677a4e87a4628cbf7f82fcf723262439235888764c5eae21c8b09158932fb13248afcd30de3d90e49c9998b265ea7)))))
(br 78
(br 85
(k 6 8 0x12e2871d13197a9e070f0a77c8671168729e06ff044cbcde4bd4e40d66f71ee8590b14f19819220b529e27277992342c53cd61eef)
(br 105
(k 6 8 0x4be06f714e89b1c81b5c10f2f5381f54a53cbd8f0f0294fa4bcdf4163c2c5c92240e1e3e4b528daeff)
(br 90
(k 6 8 0x22e424a91d25deec325e799f246502a7040a8e2e28d0b242ff8196615325e428b04f25e1e952cd86d7)
(k 7 11 0x51c0c58b1c438f6a730c24c79ac58e0faf322e7b5389526a4d498bce9623eb99cb1d870f0a7898d77fa163fc3cd8e1e6c761c4c35cb12e58e49d670b9686b9e6c70931bd62b30f6a72267b972c38c885a2e2e5e6c70f7254f6a70a1b1d72c387a5c8b8f76183d9869789094b2779c5c7ba424ac3d4e40c4aac44092aa728daefb))))
(br 62
(br 83
(br 142
(k 5 7 0x64b1c64c0c43d2397845c3de7212429ca32811375a9a645d7ef9)
(br 124
(k 6 9 0x3fc7987dc9e4a2ae63a0c45b5c4592e7dbce5b1715541a72798d392c4c35c77bce465a863a0d7e35da715)
(br 144
(k 6 9 0x206d71f6c30ce3d8f72fd0fabc8c6ba1e1bd7643cbbabc5c4c902ff0fb6b90f96cbc2d5de7d88122cfb132977fa1ef3)
(br 64
(k 6 10 0x45d0f1de4bcef8788b28c7325c4bd44459f7618bcb46b9e64bd2d8792d9cc543beaa45ec227f1727f2322e959337dcbeba3dc41cacc740c9790faf90f3ccae41bbe9b19)
(k 7 10 0x5fc54878ef8988b25ec92fc61a5e2f2d1fe3ce2a4e4871ec8cbccc789897c55198187b30c8cac4798a512245ac5f65f92f649162f5d1921f7278ba1e3cd0f2d4528f2488f343d33418a9233fd2b32499bcc7d8577fce477a06878fb0ff95c3ebe43d032bd363295)))))
(br 89
(k 7 10 0xc709e3f8ded71154cafc22abf4c9031e71742d2e5f12624dee35e2a12746d7ef90912ecc95fbee2e32443a5e58b5c8b8a399327ae84cb5df2bf85c947d927858fb1f703908b51aed31aebf8a8c913991a5ea6bdc2175da3a722bafb64afe32951e68596a45c9cc2d7e09796c2d92ef)
(br 81
(k 7 10 0xf9206f735c5fb1c3edae5f90f2f18e77bcc9b9de4dd3f3bcbf09395852cb55d9ca3ad363c2c529023ccbb4b96a09fcf4f649b5df607dc9d156b893a2b1b8ea4d7f170bf34e2a0bb4cafc6bb4c58ad6422428b40c953be3216b1520677c669a44d1726ef93be5aff)
(br 82
(k 7 9 0x27a1665b15233030870c97fa5c8cb5e0624a42cff4be2ad77cb4c6b8ff8189777aec4ed1709587c2c85bcd2e4ec46dae43cf72f10f928754789b92b4112a97c95af0b69824b0f3dcbc97c5c23e2611f2faec2d92c7)
(k 7 10 0x30c81b5c45cf95f90f3e447c5d86970ef5d881be4485364183fd0390a6d6a956b91911e1e68387a4d8e176ef10f15d2cd064211641d1c87d36329508b9092708b8ec6df22371709196a3b0b63a4d7eb1)))))
(br 142
(br 90
(k 7 9 0x11735ca71ae5390336a6c36a3c81903909f249d0336a4c2acc387849a9e2e1eeab35ca7819f28510f40dae3e57e2fd6605d45b5c7cafca4acc82992426188f2cdee216b33e55e0f390a5ca36b83dd66226597c88d9662e935f859ae54e81)
(k 7 9 0x3cc3d86c71ae25d8e23317126c75fac47b97eab12f8188f35d0226247c3c21c8f87c5c87b5d1617e879ecf307b26e1ec311e6997e23c98bce1e9363a9c518b342c59c5d2e21ec721e8b14717498b311542d66bf4c90308587a2c2cd7e7ba6556c5))
(br 150
(br 82
(k 7 11 0x5db5c26902a704d4784d57820cf32edf71753841164d312e69c2c51977176bbe42d64e459131021dcb315123275192e3fcf942d5e44c4dbcc28d134bbfc3b8b94b907175d92f1353123d4eef0f3898539172f878d72e48f8b88b12eb926c698de226d336a3e16c7)
(k 6 10 0x12eb321e85abca31366d0b336a4c599deab0ff7c887aadde2cc6d47855d1d17087bede664a9cd7458b315e6d4983ed4e2ccbf29d263e45f8ef59c2cc34b97502b5))
(br 54
(br 158
(k 5 6 0x951ae5fad45da9455855bbcc752c4c6996a3bd5703)
(br 166
(k 7 10 0x18e77c3d4a40ca56485fbbd035acc42fe4e25477ad61f2517e2fd260979edeefb648f721d3610b43d7e9517e24e957d8f75aa4d5e1eeef1ef0355887bbc47c0c11e6f63a5463cbc207413796a7dbdd4b19)
(k 7 10 0x34cb514177aac14ac72fe4e3e4b3166d7166c718ebf92c2c6396a3dc91a82ef5597f1317e324bf3ed6652c5c6498e7790b5f93642c7fa1693578ff3dc16a8f7fc0c5abbd5645c5dbbcc7176479de6390b6bc0c2ae067798e8bbdd4b19)))
(br 158
(k 7 14 0x8ba3c8b1668ba06990b32fca72be468b9176b9e63ecbf588fb619929522608155bbcc714e69be62a12ac91ae53bee2ea50bf0bb5facc455deab4c91f44d171ae2c8d734df31552835d871522abf34cfb2423cc6997ed78ad04c94a9031de818d78bc84294b2266423ccd7408c34ac556a5d)
(br 140
(k 7 11 0xab0c76b9f6a7049abca3206ab44902c50ab778f72173f14f03146ef40ad4538a77798ea515e2fd4351851afd165a98631c5aabcc3358c72fcaf15eb515ec38f85fc2c85c0d6607b9fc9cf71273dd5e3dd4f2b40df695)
(k 6 12 0x16a14a42d6b0f778c91ae53ad607310992941deaf294c34b90f126d76991f43cd75fa56821464ad4e59a55922cca71f240a8cbf0af358972fcafa18af30e3e3bd2759859cbc959ecc36ba556b15)))))))))
(br 98
(br 85
(br 119
(br 121
(k 5 7 0x43b9e5a4f5331125a39c871dd1b1526a13a46c9e7a44c9391aa321e2349d93a1e5b09)
(k 7 12 0x891ce8b24a858a308b28d1af91cf038a899496221b495921a3a2a88a349aa742fc85a8eae3aca3a38a393cb61224ebf2ae93cb61a8303deaea1c253a928a1a9aa0a362a24e44d2f09969271dc872fc2fe8f6512e4d6124d533532468d86c3c73846a65fe4962204ad2f73a2d1b157c9270992368f0f4b61a14787c352d0a53ba8e88a3612bb))
(br 124
(k 7 10 0x454f248d0e8d13d5294d1f6bb4749ebcd1b2721a1f70d5dbfc2ee1a4dc3cc9e3a22a5364f2b2131d10e1171597923938877faed1abf135496264ac9ebce122149d1e6819bc5aa068112589c8e3af708f9e84ecd436c962608b4188b5d93d44de68d8a89ebcc978be2d51f030817b88f8193345c4e3ae7)
(k 7 11 0x222978bb5f888a5e1e24d2f12d5dc45cefb1475f87787825e8193abc4be1e0968d0ce938ef2f5dafdf613225df70f11abb0e2424bf1332f879ddff0d1f612efb7391123a1fd3b097bacc43446976977f88cc75ee23289a2cb509947a333d0b52667a22d1b1507919d432f8f743c9acbcee22cb547c75cf03)))
(br 82
(br 99
(k 7 11 0xd72228488744c958a89795f3309ea56be57c25178cbcc85892a26d77ca5c22a8b859ee22de70f20621e89a2de627b030f6f711325516f3889314ac44d270309549843bbc8ca551345bce2a49407d23517138abcdf2e7)
(k 7 10 0x1f71713d8c851a34e78ac0c13f3ec552e7b9257d92551be44f5f64551a4f4aec65157390b22b2308b79a170f11620c87a566b21679a2e2ae77781e7097d91573cf48488311641b9e2a8d7cabc7d9fe3fcd723222e2ae781889bfd0f27a97a22e777844e2a8d3ec22f159eb9df2bb))
(br 87
(br 70
(br 134
(k 6 7 0x10b1df2312d858ef91d743acef9185faed0f7fccc3ad262fceb9190f2edff091ae83841a5ad785895b5d2612a3bcad0f07140aedfefb)
(k 7 11 0x424939ae73c547da2a1cefb45c8437a121071528c88a3221695a562a6f22228ca0a3238a562a8b1464f52b0979b1c111859e628dff2d848e70835a90f4ad170b3fc43946424a0ad491a2d2af38abbc3ce123cc4d88b38c1e3a116e70951167179c8c5f87191c7c5fa460c238a55cf2b0e724e5648ce74190b6bcde2af9))
(k 7 12 0x1742cc85bbd12970f36386d77885bbcff86a44879e622af39e88b1e73d8c8bf27a92b9c3ce7a3ccff9ac64da4661a951f231cf910f454ff20e8abe6829537813d8aa55cef311573be5161b4910ff5fa561206b8d773cf52b2113d83923212f342e4e05d95c843ccdb2d73accf924e878956bc35f61f64f43cc752183acc17f2536a3af927a1e67f9cf151cf3d2ea556a93))
(br 89
(br 73
(k 6 9 0x950fa7da5cc71f63ed2e4451522ef9639212573d0913ec5416b4f1e67a556431d81b9c1fc9793a3649df6bf)
(k 7 11 0x2ecf73bc85bec7b9deb51f27d88b25cbb9190d176f923af73ee2e1234d4351d85afc799760ce7d2ed07928799773d888819de5d2072b2444bcde27a5d7caec3bc959ebce2a17d2720e8abe4a4c0c81a22f78eb9c25b0b7788494786bbc3392345d765552af95f8ef1e695216489e63e5763ccf78ea65ce87))
(br 81
(k 7 11 0x1154abcc4abfd6a4448b9177cbcc86bfc45cfe7fa4df6d7037a2e2552f79a3632c71f27d8f70def93ee2e5350d22c4550d77b1e16434869ddfe3ec63be43e4fb2e921888f93ecdf171f277825bbd8f0b256455aeff4686bc85170956bc344acd74abfc3e8ea44d178e84252a45c4cff11b176bbe526bf)
(k 6 10 0x23287bcd264db1c3fe0645cef3e4ff1fe2347d7ca4c3be2a235f208b2089392c55a4be63a995fad4bb))))))
(br 134
(br 74
(br 100
(br 83
(k 7 11 0x21e93a469345c7b24e819330fe518e72740cf72f20e45d1e1be5e3fa1ec3081a1e5e15b2fe4e16e072f2664b8994ce4f233dbbc4862a9394341cc60e6fb0ce4a6869b22cae22b0f40c7da9637a8c8b0fb9394b819ce5e25c4be9a4bc3c4ad2faaa1f032860aa99a6a8a1f7432ba3ee8b2fa4c9c25d230e6fb908555fa86888399bcbf48cfb2930f97cccf6ff)
(k 7 11 0x731a633c9d0322e19e4ebf087a992740c1ce668da4e81a1e5e10397b1c2fe5e91c9cf604baec854585bbc07797a172724f175f92722e936b8971174251a3ecae3ed093db5c848971ce661bc4ca127b9384ccec37917330df4b8aafdfea3))
(br 135
(k 7 11 0xc70459ec45c5dde24df6bf0977db0c90a6a9790325ed769846a2c555354288b4b9ed7eff09749cf61ee2e4a41e4f6195632345cc375849a8ec31872f1274be93177d84bd4c5f9ec938792fea6127a9afcf65549ac6563431493285b22d7e3ccbdfea70b1235de7d86111a8728697a9c35c9c99c5458a5dfeaf)
(br 107
(k 7 12 0x126af1665395e3ea5c2c52eff22e9188ba8e2a42e4e296a37fafc2fcb329e462ce1610eb329ca38b89325c077a4a5261999334d6129b0308cf3346a8dfed314747a5e8d8ff25e8da066f4d8d35f90b3fc3dafd2e0f33f1a72724ec348d17266ff06f939a72f538979fe7b17e3c90946a4d460959be4f0b27e48d0b93a4d5efb)
(br 149
(k 6 9 0x1feaf4647c98ed30a2933266aaff5384bcdea70939da1611b4d7fc9d5efb0919dca749c24da7177c92745df649c2c47b939d6a71274c91aa30ee184735387324c6311b5593abdfebf)
(k 7 11 0x11925cd33bcc711749df23ac1ec8b12733bae475577afc8ba8c939265f8a5a1d077585564687778c324c49987277dabc579076196221661abcef22e14eb17fa5e3225c4bb0cff117379fe20eeb49d86a710b4bcde0de58d55fe0811beab2761abdf60c75894e6f14e871554b946ff698aa9ec759f68caaa6f0e649e321bc7baabfc52d1b3bcff3acca25ea3bbc53bfe32162579feebaaa1d7e91)))))
(br 94
(br 125
(k 7 12 0xa314621562bb14707047c9c5da6cca41c49c9e4aaf09324a9b5889357b5c4bc978ff1772f449744587b449e447ac4ca4bc192879768997a967928c1965ab192845976ff1ae878797fc8422dae30c33aac6f156ff8786f175772f11e0e2933fe1e6bac50aa7)
(k 7 11 0x2f3351574294355d1c9096261c1e1ea71ae578a75584e936d769be42ecd74d8c934d4621e9b57819d0e21d13335584548545cbc2c49994b216932f8784490f2f5daac3c84ce5e89a2890a5e898ab254eff15e2ed170f658a9e3228e93a44bb20648dd65da9d562bc58a9d1707723e26114854396221c92c4cb153aae1e2cc5daac2762607b39a24f249d0f26b0343a9d92ef))
(k 7 11 0x35cef31cab1f6699563fc97bbd92a70ef55acc25e1dc7aab7f855c3c4392f55b25de14eab38cd41fe7da6dae6188f63818f2f3db24c31d63be969394319287cbe06875389135d6629c25d3621d4eff2069390349d0628735878a712f53c0d2764bbd5665186638c76b844bfcef55865087c655555c8443d57130d732a1d4e85)))
(br 94
(br 140
(br 123
(br 142
(k 6 9 0xb516ab30856192319d6a9b26a2288f5a8499568f35d0aa704d9bcc324d5e2154e04527c946185953a15568908fa5a562d5461ce8512b49ad54e1269190a81ad5367d)
(br 146
(k 7 10 0x11b11efb166578ab429234fcef45e8a9114e23d567385988555a3c73a4697a9c73abdf72b08f73ce4499566189b25e738fb61a9c7d92f47aad0a39c51d1eab9cc3c3ed622be4629c37a6e5e29c5aa6d86d7)
(k 7 10 0xb328c45d1e11281a66654d8c71a673a8c73abd2a6f0ab15671478710b26ba15362bd2ab516649852d5f0f4a8852d536c31863265e206c935c42c3c40d935b3d871215364bc4a90ab1085879ec4284b39b9e560f323e264f40c2f30f525332ca1556a7)))
(br 127
(k 7 11 0x1a69545c1953621eaf4aad4579768192b52d0345c3caee1ea70a53e8a38b82ed1e6b97c717d82727149d560962b9c5468f1a657838ac5ae9b5a85da943ead443962398afa5a4e1f72f5d9954f2d1123e92a28cab083a4ef31170f4aabcd75a93b1474b10f116f35a889255935310f2ed5f2f0c935d16518a35db9d4f15)
(br 125
(k 7 12 0x43c5a94b2f0b397c9c559465794ae70935897616a714d90b39c52cbd5ed725e22e87a5e7d5a94b484b124e5dcbccaa718617717064a8cbb8ba5f27085908c349e5e58c3d4e2ccab29c3989fd1cc993a8c53aedce2429b13b408bb0f68b21e933ca9c2ec734d926b16b887c1c37926d70b14992b618ab97c9c96a4249e566b8a55db9d5f25)
(br 121
(k 7 11 0x27aa5d7d4ec7226d712aaf12d53bbc6b84aa94a36391530c6bad55f0b0a712f53a8c53b1c113414be4220c97b9ea6af14e51936ef8ac1c558ab7398e4549b29630c8b8aa555e0de7d2d49794a49d6b2d12f2a7134288ba58899e577351414bd35286aad4d1228297c845a9063cd4cfa0f75344d274ac554f0f)
(k 7 10 0x1570f095599466f0a337889aaca3459358ba3c1138791f35a99462768335d3f9ea9c2cca33791b26d0e73a2a02c91e8aa0d4eab146176a33e93d44c9ecd54ee781857ad42bd6b151925895d4d9565787d518c959c9616ef)))))
(br 146
(br 124
(br 74
(k 7 9 0x29caaa16af037a9e4e42d5ed72262be2a29cb32be5628caf44e8e29c93accaf6bb9c49849c1d177b95522ab37381950e3f8a5c1cdeb36bb4c2c8b33bc1bd66e7093898931bc4b8ba9c42cc637abe560de49abd06b5)
(k 7 11 0xeb2d11739d4615e55d64f2910e7558459767bb9cfb53a1420d07538a76b893049c1d3659bdc4db1c23c3ca4c8708783a6d4ad76984fc968b3dca391d41d1537a8c6394e6ba95ce1ee9b1ee779cea3226339398e893c5cef41a9d6a7d))
(k 7 11 0xb512647442b0e1ea70af236a37385aabcab1cea3858648ab87c2e22ef09b28da611212cfaa77388fa92a0a248f13f504216ab494488547c3d5621e8ba3c43d1747d2448d362468ba9cb3499f56a0f6a734c47c8f484ef87aae22f71ee4bcf722e4d855a16a62568ba15870f5385d861a161e7ba9dae2172121e95cbcf721661a555efb))
(br 74
(k 6 11 0x32435ca0ad46b8164dea329d8ec91464855ee77981bca76bb9e0635c5994e579062cca72bdae29c37a8c2ccd73c91a45abde6e70b36bb4df315)
(k 7 11 0x5d94653bfcef05ab9d4639c4fd0f4990f39e06b553c741a6ff3bd360a5479e6779fee7518799e443dfeb508f28c832ee06799fee753c5431c53bfcefa5a2629c7b0a77fcbcc39a8a70ab29e965dbcc73c0e3a3bc799fe73abc779337faac25ea9992e7818e732489a426487d3cc3de62ace706ac97fa9e2a89))))
(br 90
(br 146
(br 124
(k 6 11 0x28f0b030a0d7e12b20d1d8b9bd2353845d06a752847a0e8bbdce711d7bacc27ef78e906a71173dd2741afd263dce720e4aa267ba5d867d)
(k 7 11 0x11d11d53c5c41cbf59c2461a1673a9a1932f0fabe90f35e9a41ce735d170b908bf1cf2b1d43e94e73b256643ca38da1625fce4d79e8811b65b658bbec618a78e9474bce71aec30af588f614d3eac52673cac61c5d2a2132b09b25d86d7095a2e933ec7566f719252a5a39cbf2cc7b92b8488f87aacda21ea7256879cea521625c4bb9e1253b24faef))
(br 142
(k 7 10 0x23cbf29c49de611e4ba05eeb3157031e63ccf7409073cc40bdd6635c40a9e062cc49bdc24d661ce43e4293242c953c0e627d2165194e2270f2bc1f61ea735d1625caf03cabd270759827f4b49acdee2768da4c081a1a5d561dc5997caa8ef0f49b9e06b9)
(br 138
(k 7 10 0x2ca9cb3116ff12f52bbc6b87d5387d7f8a7598a714e51b5e0625e799f45fa3429c832ea5a46aaddf1915e538bf2bdfe778c33e84ad5ef317eef46846c5ce71af0322e7793545dae45d35738c339c4c9274115e8d83bce7a950810bf468bf3ea2c958788d6b89095e2427d539ae8b22e23e8d579ae9509383acde62ac2424abcd5e55a35deb9)
(k 7 12 0xd785a5e35de655d4735ca71cc6b87144cb9ab9e6977f829cd7529262fd02fb14653846a8c975fbfc53bce2e097325ae57bcc2fd26fb5988d276ab07d53966f31e6648b93ccbf46956ff0a55797e15d56324f34bc2ddf19))))
(br 138
(br 74
(k 7 11 0x15e6b47c798832ca4c79d0c1e63fe82971e61e43ca0b1cd7738f9698959e6e7206d30a0b9e1e39de6c78c9f4639ae4ac73a16a099250c51666ae985e6c78ca3407937d64378f22cd05ae39dde07b4b95ed712f48c51c5daed30d34ccaf9583d87945a9caf0fa8ba8daee77c863a345395ef9040a358f191ae35c5963b24538999ac7d6385d24c45a56d757b9de73d)
(k 7 12 0x27b0327a96bbc96cd41cea779843976539af190bb2ba59538bb4ac818cb9e0644c53bcd8e43cf30e7958e77988787a9c79a1e14ef314eff8c87fcbdcebb77853b9c7398ed307b91a162828ba8dce4bc8ba1c9fa5f1322ea30c67969b5df27d10f123aea358e7f8aea5c4bb4c21d76575ae8d818f318f0f15d468968faff21ef34baec2ee5a46aaddeb9))
(k 0 0 0x0)))))))
(br 121
(br 102
(br 128
(br 99
(k 7 10 0x5da16b312585aa4a51665dc8c4291b48d2a1bc9325e8110f238a84bd0b2ecb54aa108b24a8f125454de4bc8b47a8d7a24645d2597a9425e6f14d97a062aa15d84fcf72522aa11158b883a367b92a3d5230c8aa4aa924aa52129394130e364468a49cc38a89ba7f091de9fc6cafa0f2792a5566c9)
(br 119
(k 7 12 0x11523624a8ea473f0bd2da97273f84dccf1b4fad41ee4e27a678db2492a3a496168ba460b73b93a5c5290b4b88b9189ca4a950f225502b3284236822063a8f13d4552d48d1a715aabc14b2d12e93c55421028f26c8d1669f07f8ba944694a45d1d40a5d6a16a529432746c4956a5092552c5d92bb)
(br 139
(k 5 9 0x9f1424dd3ebb03f91eb507f23d2a52895a2b25ee11b9bad53eb3)
(br 123
(k 6 9 0x24a952bc5798692aa410747ad55e48c216ab3f254494b53d92552a3d56bd246509091234aa3a95c955630c52a4709649414b52308fa489f23e7b1b08f27caf95c945088138c756ab3)
(k 7 12 0xfb0ab92986495f6a92467d892bed123ec52a2ab547af44a94229452cf545495f625c4bd1d4094a8f216935aacc12523d235aabd7a28408f5293f3f92a4e91ad42964bc967ec959c1c2d4af8a9272d496a22af959274b45588f5ac557aff)))))
(br 98
(br 89
(k 6 9 0x2544e9234ac24838ef41e2a0935791e7912a479c612b50a592a0e88bec28caf0a596b1e1624eaf24a61a2ef7125528932047b1bd2ac78884aca48b8a59fc960ef1)
(br 99
(k 6 10 0x10b22a1ce9588ccc49824e2ae720ef14a88ab9c95bc54b250e78a84a94ae788a2c1c62a52838a364687c2439c46c3d3e222e73c54a2649f22a4693e52c2542bb)
(k 7 11 0x425eeab071496128892339e2aaf1ee15f1173823eab8abfc88bdc2ee22e709b579311322da674ac55564944490942cdd770f9aa7c41d0f478814f8455424454ae70f1426929287fa24a59ba7d77170b587a0e39c73c9411a7127f0773a2c4a8e24f92739d26b58a8a50938aa0eb51128394b0f8489927c27d6a2bca52649f878992bc9f73c54455424c9374f84693f0f52c2576ef)))
(br 80
(br 138
(k 7 10 0x20e9544c4fd92324a509964cfe26c71092658f2b1261468b2d49957893c25662129c932815dbbc3fce741d3e41d660e2bb8b81866f1fd922bc38aedcf0963cf44f82eb0d5259883187130c959935579c58e10f4cabc5291a3e932bb2cddf31)
(br 142
(k 6 8 0x2061eef5d845c8ca4aed8e850b32ae1227c4cbbc3daec98aae1f351de598bb3bc49accca0654ba0eef2ceaa1769720e9f2ce7ab5)
(k 7 13 0xc730cab25483cf41665da962f2d256638a52cdde13e20566b502ed2e3fd4dde4f8654ad8ea5a4891abc4b94a3da46bb13e2edde39d2363d6c5789761a54ab15b8ba463be9a38acc1ed277792718f234c83fbbd0b559a87f93e57cac2be4eb30b39a81be6eb34a92b52b1c31c4facc4f91e4baeeb612e52aec38accfe4ac5e7b09)))
(br 74
(br 146
(br 89
(k 7 9 0xab0c34b9270f30757bec838933bc52d3f071864fa6e91bde12b513b0d2fb5193f4b89b95d07216977789fc1c93c440f73b83a469bc258ec9093abc8ba4e3db1c8bbde2231ca992715f4bb2a1ca51369f24e9d93b9f9ee0ef1)
(k 7 10 0x8f07116592a327c14c991f47b64aa425cc95483fb9c9f0649ee7e84a5d6ac302d4c984c84a19533f4b88b03dad6430921e30e133f73895c25eeab091c5455c24ce25c789dc84a22791e226c40aacce59a184c89faaccf0f3c63e11514b1b73c24959e311115294b6484529dd3f55c3c8787797b4b739e30747888a1e9712b52a7f270659fa22e7078a1c81196425ec1df6af))
(br 158
(br 136
(k 6 9 0x2c94ac93c4c312e739eeab046e9eafb24f163845a128b91f61b2421c691ed16f17bacc47d1a48d1f41de211e52c7c90c1df6246c724623d430fe32bee0f2122a52cadceaf)
(k 7 11 0xe24cabe430715eb58af7388b986b36484bcfc4c81c4b247d2d6aa0abdff150692424ee4e23e36e73ed5e12e1ed8ec959857cad5612746dce49d077dabc7f93f738af95aac3dd869b87941df631cef41d92b33884793eb522a83921738e749d077dabc7b852a7f2757aad3309))
(k 4 5 0x15e94c1d3515625cab598712656b09)))
(br 68
(k 7 12 0x2ec63abcb30995796613ee713e57c3d7b1d1de648c32ec3bcba38932af738c31324faec3798631c2ec934b91aef4cabe1f1508b649ce39d3e548a9618c718e28677c25cea50a587a7d762471542428cc725e0ec909f5254af112efb59843d0b485ce1b52f413c42165d4baa43c8ca27dce7daf42f41958e77c25ce5250f78a955f25)
(k 7 13 0xbd0f14cabc3dd7aab0f296ac439d1741d1625caf7788aaad7ab50b5738af16af727ee75e8971325aabdde9b1f6149969863ed26972acc908783bc5224256226c2060e8f22a83a16975aacc2ce222f4a92ce2a2c49f1523c562c709f8b90f6390f325debb03fc3c25dcebb908e75e9de9b1f62a59241c9f2c5e228c47926ef3dc41d8649a5c839ee9f5aace4a7d))))))
(br 94
(br 146
(br 123
(br 85
(k 6 8 0xa511f3fc8c918d749cfc52d3f9186f28c36a3e82f906724e7e47cc59194d296330f13fb58b39a8aea6caf35e464e46ba1493cae33011665548923eb3619374f94d2ce4311)
(br 90
(k 7 9 0x27a9b1073e52a13d1eaf15e4f891c1d36d709f1ec8bc054a26c8b9183ec860e24230a4e9510799a4e41e427d7ca9c1fc8f9384d985272927cd2e0e1fc26e7e4f0814a8e70b74b47c9c4989f9f5364a98602b3)
(k 7 10 0x294c311e61a7c23ebaaf0f6a714648ca55389f11eaf12345a9c91a6a90a7e9b87847a949f116b30f653d16a72b6a314653c4df220453a1465247412722cca727c93abe56102b3aec644f9464e54e28c8b59c5e02e7)))
(br 135
(br 74
(k 6 8 0x21457527a69ec57a944d9413c8c70f27da9d161274b57c1c539560f6a72acf229d1652d2114b5d57c44638a99e43ca2d4e39c8b1ce6755847d2c2d479a1c848f87947d655f15)
(br 88
(k 4 5 0xa718e579569308b2be0f19)
(br 60
(k 7 10 0x5c8fa62926c718a3b93116b27478529fcb9314505598aa3dceab1594494b564c548883498bb1de9f88144559a9c551eaf12f564e24552f2227dd2c38a6e2225f2be42bb448a51166d5ca7c50e4244ea62ba47c1ca5cc44be86a083ed4e9715458592628aa3d5611e1c5213ec54a526a8b82e8c715a99752be42895d8af4c490c1df6a7)
(k 7 11 0x18e8b14a8f11eab03baac8b4491eaf1f6559762acbb479072a71545a9c63845a25561528f22a2ad5249a255e1767d1c4931153ea2c2acfe3395e283154588b2bd768953844aac9b1363e97226d129f03ea2e2a1474da2e0e19c8aa2d12a727c8401c62a8f14ac545b9d5623c232e745a958e0fe5dcb48aa6211238a2b53479211065a8b520e2b533ea2d4f13))))
(br 115
(br 128
(k 7 9 0x27e9b27c45a94599762ed561773f4d8b32ec45aac1f66ba2e66a72ecbc9f883a9f3345835e66958b59fc542b33b8ac9d5e952162972f45c59cfe2a10ab911657a56662cc1f4a547cb53f11e4aabe4ea3)
(br 124
(k 7 12 0x44cb427c8f96b1c4f9473f1472714612b4b5783ea9ca30c51c51641abe670718e93c4c938a728cf61e4891c5560b54aabc5da9c2bd2a3ea8cba24f4145c4cd3e5387d518449232f49d5f5922e2bc9b28e7f6b3789b29c3c92aaf918891f4b51132d0af49d667952c54529362953e2555e23c7d255471b)
(k 6 9 0x4f95f3346c598b32955f277d84fa2c57516af83c641664f9373f45845d2c9dcfd460b645d2c51916205373f5791b13ec7242af2964a8c73ea8e1715)))
(br 125
(k 7 11 0x24ea32362cc791bd7683a7c5be5a02f99488a7d17338389ea425d8f951a3d2f41e4ea714e27e3613f0746c46e033f45b5c6b82448113e95ae93c0f3597c984a90794a897d6493a58b78ce9524cc254c860e1e4a512a6f27e9314b49c2c51c048386f24d6652c664eaf)
(br 100
(k 7 10 0x22aa301e483a564e7f59889c9c47c0576ef088c9c4b626bb7787b0f2a383a9c0f685a543da9cab938485361fd2ab38d897a951b25ea59573f45b5c2ec97a2d1222d2a41d0b0d6454f645cbd1e0fa8f5484a92c44aec8ba5e8b12a25622839ed4e25e85a3caa90b47a5546c7)
(br 90
(br 107
(k 5 6 0x23c9f49c52abc52d162555f0708b979272bd1b27a91cfd2b01)
(k 7 11 0x30d270388f24ba5a8c146b38d97683a7c9388a9f28f5d8ab2969513627cf245c6749d2b1b11ebb1074d93e45d0711d5dc9d1ea359bbc80880a3c296712050b5994b7ca564e0ca38acc24e968f1275983ca4c599be8223c12cdeb3a589b22e469583abc93a268b891a5f152473345c2cd464a89557c9e021363ca8c48e668b08b4788b59abe0ea7))
(k 7 10 0x9f20e99a4ea714e4fb5c1e48b5388f22aef51845c1d3ec71de93814a49c551e2c5af4b11e6bc860eaf080a2a4051196a332757853aec2eca39694144c8ec44f32724eaf779014653f12188a02174389e44fe46958aabdaeab)))))))
(br 138
(br 74
(br 140
(k 7 11 0x2ccab14b3fa9e4e29c4bd4e67878ff3bce70f649d66a751d8c11eab2cca3739073fc47c3d4e21f7744d8e8b09f4ccc363c6c1be5e2044d586539a45396a37a8c538815a99e9a5048b30cab097a162aea66740ad67220c1dd86ab2826189da5693d35ce6f10629d0758429cc74d40ad4ba22c59a9c55a4e23cb35388f83ad4e2af)
(br 128
(k 7 9 0x29c539aeaf0a0c9c38a82d757aac59946338aaa8e7e5347157857a474d46b9c9f8d78d8835793f46c4be72af4090729cd725e9aabc6b89fcbd5f2327e2cd5e2668b2be6ae738ad48388b738599fc8dad499a2dae1cea32668b5389f869a088f45a8c45a9d8ec9)
(br 158
(k 7 9 0xa722229ce2af0d70df4157aac9f95e0baaf038c855f4b83ad49394e29ca5abe0e4fc45a22af63bc452e0e1bcb522dae28c8b53837916a3116a763b2417471458a5a7f214cd464cd2157833a7e3ca8c1e25d308f238a2c308f12e93338abdf2e7)
(k 6 9 0xab15e63c3c8395e5858ef115631ce715973abe5639cd7116c78985055e45aac49d5e2be0e41d8ef113f4588b2be5615f3383b9ec222c338d7559933911661c445188b55a16aac5))))
(br 81
(br 98
(k 4 5 0xff3bd070af22de2c72624cd318399317)
(k 7 12 0x6f53c1c85b9c459075a8b3276a988ba5bfd4e0a7b1c1c09645d2d4eff3ec641c54e41cef045d2d4eff4182bd07a5a3cb18fa4b445d2ce2a7083d2ce23bcaf40acd6a31c45cff4bd021c51aa76485ac9d561666f1662bd1eb511a9695ea711e205664d22e45852d1e5523485538b30af93a968f5a9c447975339174cd2f459274be5a0de5aace7e7d73c047f897a9c4bd16c72bde23bd56b9))
(br 137
(k 7 11 0x54b9c2d5debb0912d5de16a7f1314488f62a2dceab0b931556d712639d1e0c5739928b52b1c5d8c705d3f98e5da243d8ba7d04d9f53d3f98e5d9c65a1fc3dc3c448ef3eaecf229e97b1c8c83e8e34b98c3d16a7)
(br 60
(k 7 11 0x22273a7c77aac73a1ea7166214714f81751187a2c1c61ebb539f53d1de4589f618b310a59d2d215389f1165da9cfa27caf0d74fad48788b07da9aedfea738c64778ef5d8adb9cd73bd5623c930d739d07459c55ec50d7558d74f887a2d4e10735d16539c55eb9)
(br 53
(k 6 10 0x47c056aef559fc27daf1b0c37391920c99a3627e97012e5ae8b13e7384f936e780823e02b509b80b9ddebb0e73254a18a41972f139d3ec7)
(k 7 11 0x538f139ca73e8f138cc435ce25384588f5a94e7157c64578c7116a7878a731caf7886ba2caf55ae416a44abc578e7458af4487fa2cfaa78c818ec947c048091631576a51016496ab31194498aaf057c6512628ef11ee735e02ab038b2576558af324ab4493d32480a7ab527aab45a9e5e5d))))))
(br 142
(br 136
(k 7 11 0xaf0f27ba9c20f4b3ca2641c93bbd46266aed15ef192aa172af1125ca7c8ca62a73c8aaae5ef0f14e49c32bdd6648cb35cbc42430f1273cabc5564647d66f7328a73bcd717280bdd0aab14644c4fbdca3468a326659899a24b3a9bdd56c5)
(br 145
(k 7 10 0x274bb13ab30b57b97646c4056af76ba6c8784289b5ac04c57b86f2d5aeab2025a945314b538abc43d723de02a68b91f67221e405ef35202b538893c1c25f13aa89b44c55ac43e9e6630f40443eaa8c94916b510559bc8222c97aac9f5580bdd0aa7)
(br 154
(k 5 8 0x1e53e559130f67953a16630f044cfdce5a8e20b59fbdd0b01)
(br 73
(k 6 10 0x788e29c994879d4464fa448f107b58c3d726b9563c48cbdc9c8ab9b855ac5130f67998c3d4e8524e5591387b145991314ea30a742bde02b5)
(k 7 12 0xb916b0109ba0ec57b9474d17262ce487a0e899ee39d46a282bdeee715e559770f6288789fa6e9ea6c8b7ba97075a9c46192108b62a02f74f839bdcbb53889c3c43d19449f24fe02f75588098af951a141570114e55ae50a14f072cc49e0e59c056a1ce7ba6caf2ad8a81)))))
(br 150
(br 98
(k 6 9 0x272a6ab72f3dc7f8af7da8d131465792f0a563a8e1639c85946c789bc42ee2e6b98e3bcd731e2613ac313e5993744d57531664fc5dee44c7d18f333ec5289f59c5d4711)
(br 128
(k 7 10 0x1aeb51ce639116ba945d88f939ce46dae3258e26635df653a945391b47ad4bb2f07ca3c73accea11973bec739f54a2bc49d6719093acddf1b5aa8c99a5e7f85aace4e29449d66b58d82ad4b534d622f7044aac5aa3dee28dce1f47fcc54e29ca5638ab18e45a9daf13)
(k 7 12 0x1111364f96639d467510b44de229c9f88a943fcc73bd1388a2429cd73dcfa1134e88f51962751f445d62889966249c30cfb5784c6226553d2c97a4289aed1203c622793da9c5aa3c3ee5e899177ba2422c793dd4e44c89bdc7963976519f54a14b5aabc8b96aa322e779177bc445784d4e2bb7389795f2753bed6719)))
(br 154
(br 128
(k 7 11 0x13f73c5d231927392f25473a8df6888d729ce789c9c9189d1fc38a2d3312a52ce453a66858c84f91e539671709b23cb39cc65ce22c8ba3ca31ae22d1eab116b312f91a9d924fcb30fe57a5e73c8d6af7)
(br 136
(k 6 10 0x43d167d94e8914e7dacc3dc55b5d0f4583debec93c50f539f67b22e8d89bbdd563dc951e61e43d1f12a62bdc59c5de223717236d70af4ac3df69f1ae879ee2330f4a9194490f988fb0c57bbc566c3)
(k 7 12 0x15510b3187ae439d7614e518895db9cd79984d8894faecd78d9570bad726653642e7578bb033d5df653abdfe2963ec4fb0ca1a269792f30e96a742cc4578ab3ed1e538a710ab9226423ecff0a77d94a3dd8d2b4d8785a9635388961d342ad4e5abfc29cb545d1e91c4def19)))
(k 6 9 0x1cf172731302be4efba68999868bc1e7319123469927d8fb46483abc4595ed712346b1e66266ab325177b907266f731de311))))))
(br 98
(br 99
(br 93
(k 6 11 0x1111133e4a6cbc7b7893d4547b46843c3c4c88d9ec45cea51ce21d1a9f21288896c5de2a327a7793d8b88a9378ecbe1e14b3d8488b22a7c9bca522a8ea6626a1)
(br 89
(k 6 8 0x11742c4f51142d2a9312583a2e41cf73d907455f245e16a514a4e92f14aaf8a845d16873dc4ae2a93a56224948aa5a49499a5a1c22d3f8aa5616e7)
(br 87
(k 7 11 0x4ee2a9522a83a8c22a952d851a344aa4e165d11146911378958c28d25ccc475261ee4ac3d0612a9f11ea50531e6969e92a93738254a5a596d2b78c9493a2a21c8d9185d20f3d20ea314af78ca1f09028e2b2d2949a39c455ce7136824e3278a54a110f46515509e2465254f5cea52e8f145441c447891948ede48d1d8381cf455b4769520e2a5d091c467a968a325683a7a958a9c51a8b)
(k 6 9 0x1b51546a848ca1e78a948b91627a929e48b529114649ac3d3a932324953d10792a2a7d78a8c20f153de3222a4e9ac7310e495ee8b87839c45ce1079293f8a9f49a93d889b5e29f))))
(br 89
(br 123
(k 6 8 0x4e916e71257c99307117738458953fcd5931113e9387f12c3fc8c274ff275589589593cf44892747cb5930914a13e2967d7cc960e13ac304f94b2596c5e22f1)
(br 87
(k 7 10 0x8724b0712a1bd4a2323ca5526254a31f2710797ca325d43c9c4f50e42d2530c30e32fb9389d07c9bd2b3d83bc44268e254778fb52e4a424f942d2a939381f34b92a4c2ea0424e4a1bc5d8aa560eb501265da5c960e52e1624e95888870ba3884f4ba932964a791074ad192325b2d69a0b62d5165d9ea562ae7)
(k 7 10 0x3f92a5d86f51ad4788959384ab245aa7d47071114264e28d1b2ec5d9572724e559fc519769f5a81fe7a93977110953e88796843c6c3fc9cbb9ec2592ef09542de24bc4ccf49ea562a27af914a4f5331513543c4576e7)))
(br 124
(br 87
(k 7 10 0x93bec38c8c5ac743c9ce788935ac943ec2564eb592c2c8e83892afb9e8fb2d64b0913d3c85599d2a0e3233c50e14b59d0f232d5de4ac9194a20d423c4ab4acf424d6a78c964e11a24cbb2312b45a4af16b87915924e9a952ba2945aa54bb2512a49d1e2548d388a528295116a12ecf5cf15)
(br 93
(k 5 8 0x3ec23423e4f4b5abbc8e838a84a59e899234874944f9365085d52891a345d4ccf62ae7)
(k 7 12 0x4552a89a2c4e913256368f738425367f23a9f7bb0c4dd155193d21c92a7a7911a2d53b1304ecd525a59419ec2423612a39384392b150958aa273f13f11f2784a2aa36b89d4f52524a9e92512b3d13d4acfd171573836845a144f4e53b350db2511e3393f4e4fe2d49e0de47dbd171d27a2833d93a4a0df378e88ea4a7f91c25eeab)))
(br 119
(br 93
(k 6 8 0x96c2423d1a73c544f87739d4a45493c25573d16a55cbc1b47f5094a11a968969b51f2755c4c45493c255627d6aa3)
(br 87
(k 7 13 0x1cf0704693a52c9d57090a51168d8a88d24eab84d2c14ae722a52aae4a43c4961e14b4b93aae12284468da7145a1c234e713d2964996c797394149c9eb9d57250a5509415593d7387146a2c3389383893565ceb58a88aa0eb543e12952122571522b090a545613275588aa4a8ec1d6aa3)
(k 7 11 0x133417fc544cc4424a6d4b6965052d8984c91b152967b092128b0790ff2739c0ba4c51b1545a121b64a87a58872742950e8b1ea8a8851c50e26aa0c55ce7f89c3c8884b54b4b4fe1225e878a81e682494b596c55110b24b4ee52846cb5418ac264ea3)))
(br 139
(k 7 9 0x789155aa2c789f611b1509ea362a9522a455fe9f5aa8c43d164e88b4f89fb5c50915459154aa3c41d1540a7d6ac310e23a8aa7aa10de3f85d2650ea5738fb115618fb7fcf4888ff2951a870a53fd1a5aa8d3ebb)
(br 79
(k 7 12 0x236d7088b5e3639d1557a548c911222ab2d5aea30a584bdc888fb43884a2aa321212aab8aabc4266ebb7f85dcdc508449b48527556870b50e2afb3a6e2ad3a95878b51fc5a90e8b2bc4449fc244ac55564556aa36b85d9562949d9e8af4ac444ac3dce21e789ce50abc3dad488a124748893787a75120b57fc650923e9b892d36671136aadef35)
(k 6 8 0x109445151155a9cec311124b0927f1507b84a2aa36b91924647c25eeab12548e12889114954d4488ccbc8d42c5363288b9d4a29a9e91146c9c42d5648d1ad713d88b9e2aaf)))))))
(br 122
(br 99
(br 135
(br 82
(k 6 8 0x24b1b2924a8c992c2c8b142454a73e9314682e4a7aec653a851164b51a2e495858af29c92a2e5e49422d1e53cb5625d26aa4a662e4a7979254e52a465254b5627b)
(k 7 10 0x6f6191b1350aec4bcba4552a30d3aaf11324a8f254da13a83235124b87d4bc46c84953daa410e975089f1ec50d352a26a1ae4222c7b8ea5d3a5554d0ba89a5f1d2831514e61a832146ae4538832622367e933d88d274a694d56e3a969752eb1))
(br 100
(k 7 11 0x4bc9525aa50952967b1724e27e52cf62e09fd3566952a44791696a965f150c3a68c35094a4b5531b0955489511722e5e1bd472d0f21532f969f5670b08aa35424b5155385391e3ecb55225a8f11746aed4b13)
(k 7 12 0x454b59771714a0ef3ea8d520e292a3d630b0fa4fd1f1322e89a1640533177170854fb0e3628d2f0fa61c6c3bd27438f9235465c561564a597c549ea6e2ece3170efa08718b89fcbc7c92eb161c2c11b2f3be2a2c447b0e7e3bc8f52c4e5aa1093146813e92a3bc950de25586af858c3898a12548d5c89712e935893127293acc3be2685a5d3a4cd1725b2f25e928978bc2c4b5624b46d5091746c4d4b19)))
(br 100
(k 7 11 0x14645556d722aa70fb14a4b8d78aa2d4e61889a5c46a9d7717095618bb7f82ee5b1743d4e2368724e9fa368aa548b88d8aa8daea925a3ee4e12f8acfc52cfe1ed472727f1b2370b6bacc44d2e42c80a272712a368b596c3d5649c3dc6d0b5982cca58bcf49e91a2948f14aa72825051a9796c4d76ef)
(br 97
(k 7 11 0x4b5191f29fc2c4392efb0b32edf625a45a848dad497236fb408509f6bb53c5c4066616654a844643fd2d668aad45a952fb8db5c234b94b8234a0bee7e974a93f13f50e2a810a71f6974ecd53e25ca3c843684aa4289a752f355488aa045da9c0fb9fa54ba42cfb40a5e2f0f)
(br 93
(br 119
(k 7 11 0x43c4753258a84a6837a6b0f8eaac5889f2c5427d093a66a69f63225d1314e559f25d28e5a12d9ac4c464fab187a948792189890c3cba29ca13788ca1f3329c878a344e5b175291548490c64549432d7fa344b88f24245d469f27a23cb38ea64369134b89b29df28d3792d1325d1627dac889be68e25a90a5c4c9334f93314145d1f2d4851b157f91514f2529b1911a51cb54ab5)
(k 7 10 0x8094af947c1f33d1f32d528fb4b48b2a51a1425a9bc7d92596a953f1708e91ab94b88d538a78b8b10b937c853e0f72d2428d54c3c4c87dcf54a25d6210a8d11a2352eb10994794eb590887825c6d5a9c65b170b1c545ccfd6b214f847ad42429f5a9427d1561628f5acb48992d8b88f1123d946a790a3552ff))
(k 0 0 0x0)))))
(br 90
(br 93
(br 146
(k 7 11 0x45c5c92e454f90e225ca53eae4a7ace2e9f0b14b884a023ea5c4c94d40c54f947828e4f0926e8b847a664f0159bbc8a93e40452c55de4bdf25c89b202991023ea5c1c50245d213ea7d66e714a96847966818e880a04879deab294ba43c52c5c5985d52bbcfaa7)
(br 142
(k 7 10 0x117102204faef2cc25ca74096643d3e7c8a4a8d132c5dea107922d4e102ef22d2e07d908f2714fae47c9374f81fd4253a043ea7c4bd42f91274bd32b37389f234991325d1668113e7394e2666b2f13e39cf925cb340a8ddf01)
(br 150
(k 6 9 0x29d171fe8ba7c0e28d4b94e49c9747bbc4facc1754e3fc58a323fe7b174f83e65e9f77a844553e24697acdce16193a3c5396647cf42048d93a36a30b38d847c9ce70baa78acbddf01)
(k 7 11 0x44c97bbc9092e29e2625c7d235deb903ea9c5c8fa45bfe420ce8d25e9ca824be9a7d77c648984fbbcfa3e51714b99a5eef46c040a73c847cceb91f6429f7f84bd67017389757d2310950b9e2e04d91f613c8b323d0223c93acd33010fa0e29f4087146ae5df3d))))
(br 97
(br 138
(k 7 10 0x1ce6ba6c4f5ae9f27e4fe26971214f96719117479176b883a2f3d15f2f59c046b81751657c065e15eb30d69f9ea26a10a1c861e1528b27dae102468fb3f0a99fc4d2eb921e21e8b27e0e13d2ea2c8d94d4f5168f27a7f7391b27c22f3d8d9fc4fcf6478349433d2ea2dae17246c3c8bc245c8811b4aea9a5d9291741e7b3f4b88d27a839ce9911e49d0f4b88cc860e739755e95)
(br 146
(k 7 13 0x4abdc35d16549173dcd72e53e14b6b9b52b3f0f75352a3dc11eaf93a3e24e7da5421ae61f4d9085c92b0f0a69752b099f8ad9f73f8ba5c25c9f3e89712e3ed5e9527a4f52a5c89fa8e973ea2c4bd4d40a7e4225e2f0709f1ee973e8f7069739ee2bd273de0f4d4abe483852d2ad78d87f23e4e27e7d27e5d27e52d2784a552e1325d1e4839ce1fe4e95578af12a7f1029f0fa22cba22e6540a5deeb3)
(k 7 10 0x8ba5c4fb5c579eef91171ee9f4b89392ed724eaf3dd67190e711f274bc8dbdd667cc04508f742d2e534a48d75ccfc43e43074593d2e42e47d2adee9704dc3e427bc1d3e44cf70857bd2473a26285ef017c92715e4ba844bae435e362664f0113213e4b9c49940899116972ebdd671d)))
(br 100
(br 146
(k 7 12 0x950954bbbc28c7d459522ac504e72e88b8e75067e5d83884d34f6a31099087b9fa5d2ad711641c97295de5490f41d0920e3be6693cf52a12e5361e54ca983c851709b8394a4bbbcfaa709583835c9fb9cf647a8c1ed2a7f11b8084aa8c97839767a1ce6ba2ca325c4d1464b9c65a35c8b89b27a956bc6c1267f4ac9c2133f49d2a41d0b90a5cfab3)
(k 7 10 0x22c25d4eef0f73eacc4fdae7788dcf42a5172f1cea325e6b88f93bdd670112e4245d7388ba9a2ec254e0672c9346d4e48d859d367e5d6b822d2b53a546bace3211a2ea9c8bb5c4f60e6b84c8bb3d73ace0315))
(k 6 9 0xaf2cc25c8b36aac7b90141d4636a7c25d663dc484e241d461c5ee814d53f1d04597d4625c57a5436a3a8b5592b45d1a0f6970713c81b6967190a2caf2362970757e7e8e84d27e7d9ea8d3f15))))
(br 82
(br 99
(br 158
(k 6 10 0x464b913f5ca5c3e53212397aec7cabcbaa12128092f5092f236849ed2ac91464383290246e12205164ca3c1ccbaa15784c92a16cfaa3095a7a2c91a5e96a7e849b4378a340abd66e7)
(br 150
(k 6 8 0x1de7d29e25cfb25059c9e4a49d1f4b2321f42cdf289928c929e8f161a7976032f1ae5091f1309a24ee759917424648f973c95122cc35d2e2daa4faa3)
(k 7 10 0x113494b924a213438ca54479425c9191ed2a119739928915e4b90164a5484a02a12ed344fe1e8c90b27d2f1f32305d45c3d421ad1324a952167c85c926ba4be9a8b789254c440ce51b1464acfc84d748c90912b3f80d35ce7d0439f66224e77c2451850d2b4d2eabe3248d0f1172f14e45a15728d)))
(k 7 11 0x3c4971e2a30d71af015483d8baa71ce8b1ae4949fc049573a8d66c909a9e89f2bc80b9d5229c0819286f4ccfe02e75992547c92859cb4598992b25d50cf602e77c8e727c97a9cb910f39cfb2507d73c0429d92918b314e7d1322ea85cf3d8b8a71363ea5c4bcbaa11535364e25a3ecbd135393d28d134bc650f093d74fa80a4a10a4c94d2ec065e2cc98a4a8924a8ca627d51859c04409327d9eb9ddebb))
(k 0 0 0x0)))))))
(br 131
(br 98
(br 87
(br 81
(k 7 10 0xef2f44fceb4687daf5220f9485165058e8d859bc3c696759397d8eb3edfe49478a968b3ee16870c728e8b828c74941e48d1be8e8b788955a86bbe4bd7da4ca5895246768590b4ede213b2113f4a9230d7d861212891e271121889124a4e2fb4681f6771c5fe37926950c21ff2138a356a9f)
(br 56
(br 79
(k 7 11 0xc324222aef48696b511d7bc3c46e42234971bdf2485ff051264848d5a8434df3b42d1b61849a3446af516f1077a424b8aa0a414d62b24990b37c164a13d409ac1ff4b398d7215a88711a5ac8499a4b0545b9c14b4fd1b6d9093f3e44451a7fc867a1266d2f64a4944fcde7893f46c84486c687ca61afb)
(br 73
(k 6 9 0x43d050957cbc42563625696e712a5e9bc8789cbe60a2f491a35e227a952448d73a2c87c240bd48cf43a93a4697b217889cacc9582b0c12a5ec949fc85ae20b213e672fb)
(k 7 12 0x3fc7796a7db9c48c4561a7ca422467e6f8583b1af5973a2c789fe48cde1ae8b73af439c73a5ca1359d610585a5e4a848911cc48acdf621e5163a8d1ce2528d87a5486a3aa1115469e248ce77792339c97bc61a9145a1c3c61a4844f542f92f67217a7cc8c909f30539e3a20a9525e4592b0d2f61e22278af48288778c3522c3)))
(k 6 8 0xff21ce712273b0c498f9618bd3e48b7397c8496a39c75c3d86950935abbc4390f3c440ad52643c40a5d8646ca59478ddbc489af5924dcf25)))
(br 89
(br 100
(br 119
(k 6 9 0x24a953dc4952a7ba7c8d9d68704ac9439c751e1ccf74fad448e369d897c951d7591b1bd093d9fc255213e8255e284ceceb9e9230d627d2b3b42e1a1d7213de3a97)
(br 74
(k 7 10 0x4648ca2f3907313c97a6897bdc97b6c844fcba30ce7a697b150c3758733ac7f1d6973e8a33ad7b2513e16d1e1ee9f1ee75a3d6a518fb3ac97a46f73f93b26c61bad2f3d2063ecfe0ce39bed464951e7390b39d2f0d)
(k 7 9 0x11522b4d47428d3e4bc344f8eb4b9cf3d13e4750d2f5463c447677032128ebad2e475ef6d0eb3f91d2373d4148ebdd3e1bc475ee9f4c8870915ea7d47370fb4f8e63ecfe45c27f0d2f5f69f518f14b92109f976ba1f44d90a3dd725)))
(br 79
(k 7 11 0x11d4644ecf638bc4fb4e8fb3f84a8714ebc44fd324ed2afb519bc4ed460fe7122e958181bd467d13212ce28fa39034987d99c46c66cfcf67f3dd02b51ce24c1f5e3119d861cfe162767d07d90a4a992224fcf74092627f25082b0e7f3d3e91f4853a2132548529869c5f697)
(br 142
(k 6 8 0x711ef2511e991d66f14b1027cc94ef47ad41ef2338875c15261d6716190549537246ef4ca5c3789914538d2d2e2969306f77a6606e7)
(k 7 13 0x4956a8f037ccd0345b9c8c92a9299a40d454949586a5c39c4ca5cb5928c73ad3f3dccd82824cc32d885a7695274def13ec6192677ad44392620a9985882a333f61a5c0ba9945840ae490a0a994b9054eb9ccf391ee1fdf61fc24d8e43bbc4a5394962e61a3de221b0b1d691a16871de9323e47b0d2e23cef13f4aa1a435de9712a86c0dce91))))
(br 97
(k 7 12 0x42bdc27ef742bec459eef11164b84b8f16ba2d3a22c8ea5e2e1ce851ae9d5e8fb12f0517a1166f90bc53eb906f6b91e0f6d707ba7e593db252e43c8121e9735ca388edad23283474bbdc4c8e24a9aee74592521422cde710ce24d2efb12e25d164c8aaa6f1d42bdd3e1ae8b1d68f075204959c8eb8e9929720a22c81669f69f8b88b20a970ea8f116479134b87b22def1d242828857ba7df2b5)
(br 99
(k 6 9 0x10f022f3b37a454609b889847d22c8b8711119ea56766f4fbc412f6ba95164d87b1bd4635d0f0a38ebbd264ec8d2844589f9bcf651bc53eb9)
(k 7 12 0x1ee45c944a93281ad41ee46a2df6484951fc46a2dce1fc8ebdd923dc9506b3f90545c5c3dd921ef25408812547bc951e5351d4291d4c93f04b45d1c39bfce3215a8909cc7d92178849cfe0a8b0ff4b8484fee78d85aa56067b5ca7c22e8724d161f6934a892bed3e3fc484967d842c8517649217fa7d6aa3)))))
(br 102
(br 97
(br 128
(k 6 9 0x43d4ebd45c82887a5e9b6488928a82a748792f64a554e12ac959b1c29c6f16a82abd662d57a21e4da9c648deb312a5150550abd8e7122e638972d51722297b1c8daf6321d68daccc782897b1e1e8f)
(br 117
(k 7 9 0xbd04153b0f54888c64c911da4a426f59a5c42a7c8690d78a0a12ac95a88296a71494222917d91564a55668f078af4b33784b8deb347849522fb1222ce3a6f9f83da7ea924a4aaf61e0859f9bc42a4af122237c1437a2221a85a3c3d3ea7)
(br 125
(k 6 9 0x1930d4151f1b0bd13a9fc354f0f0a75e820aa1326928759bdc90a1a48dee4647521a0bab38c878d1e4a919fa1e97047acc959c8256b30d4461eaf)
(br 123
(k 6 10 0x8e99214264a1c972795e3dacc889e22bc5561e4da9c448fa888de9f8caf432612888648f69515591d163226c8910aa18e888a55191624cbc64a10f9f9f44d891324e2574fb192928ca860ac7)
(k 7 13 0x4850d10f86aa42f4b327d6a16653cfc9fa3c9f2bc8922e63a868a48e0a45c5a9129f0979f532578539f562c71924f88f48ace4a1064d92520d0f1174747ac4479924facc2759231e1e25e91b1c2165e91c3d36a72369d90f388a74cabe1af1)))))
(br 89
(br 79
(k 7 10 0x5aa367bd7c3c4af9ce36276c9088a5676f1819bc25e9dbacde12aeb12a929e5e2294953dc1bd2aeb6493b46cf72322064a1f437a4a792060213b2192f259bd2aeb5aa3c3e8eb4a8276026f8284cd1737a541bd2a52c95e229492a2414e4a849251119da4b0108192bacde956484fca592a0424b01409010d25ec968e7d28e2025368f25408399d72505592a046964a556aa3)
(br 61
(k 7 12 0x1bc29c6f80a9449dde3bdef23050a9453c8e02b524611eb521c99a7e6f80c143bcfa5092a1fc8f3bd22f10718c92a3387f23d22fb092c9cb58a392cfd0318f33206232c799bbcf724e28e7e819117bbee5e276c78587b94eef16a849ee7f11207d77c952229d0913346ddf254ab1e46c9)
(br 67
(k 7 13 0x9b1d632a4451cca51c6f78a543ad0b3ed222032342d2a971498294528e918451768b0d4544ce1b054892f515154160222c8a9548ba12a49963aa11d61ee8da56463acf797b241e2ef759f629675a84c9192fb97822f1577a8616a31e23ad92244c92373907b9cc672bcca3c8f764cbdf68f)
(k 7 10 0x970b17d91b0d28ebad928f097588f129478a0ab19c88297aeb8e91b23282cee020fe9525c4aa8c25636255d68f649014bd1d2c6466f15e10d494de97588c70f21f44a9bcb59fa5d9210152895649bd470b))))
(br 87
(br 79
(k 6 7 0x4948d39cf110baa8d620686b514a7f925829e24248b495ce891ce7890d828e73c478c352a4151d12b0d0ff77c554299)
(br 115
(k 7 10 0x75589c49922444471469329522a82aa492915494e2449154952abd1425492a22d6229cfb4957a12b0f08b4492a754cc3449458c8492ccd092322661a75a39192867224b0d4a61e11684a8429c8b50a345388920536bd11250a663aef)
(k 7 11 0x434254c645af4389e280b1c92932254c70f14cc34df0b0f1459f628a77a84359f680a548690d4a9de9991921434929154cbbe168721a8c8b529c5a9f695286721f69522a11ea72d4fb8caf4848469634b2133b42e32ef2165e90558c350610b22d6abd22a42e3291bbe02ff)))
(br 99
(br 79
(k 6 8 0x325191430514222f150979ecfb25648a788da1536c95ec040df0d494fa214a55088510a7d1178c9119e93b4cd1786a557af1)
(k 7 12 0x53c3c3ea030514a53887a9d62f104fe4a8f21e9b5483f9de9d96c868fab588cbbe766f43d4ec90ef16d4e26c9288d91b0fb3380b2536a92c46491d3250f7b8aac65250b31d09d87925255930d7787d25464af602a73dc8c4650d494de1628b9c9922f603171424959228cb178a030b))
(br 94
(br 61
(k 7 12 0xf716c2d6f7978ef40e766f20c1f488c353ef122256c5d295110fe1bc5d33dae5f0f05b2226787bec26e1e3bca340c8e8b58cbdc3deb64dc3c879ee28e7e81bee5e3bca306faa9f70323af79db24325462631d22a4fe324fc8acee1ac98189d1fe1ee721a8084c54986bbe1e459433ec87d4c23602406863ebbdef23)
(k 7 10 0x2073b3ec4f9feeb0f79187f738528ef91bdc7b8ce9f13a81b9d0a9b09f3fe3227de27d9013de4607d42a7dce8b1f620cf13ecc943845a768323222c4791b3d80ad4fb08d1be7623288a42957db25fe4ed1d0e21bc774ab25cea3))
(br 88
(k 7 12 0x11627e4248d52121789f5df2502cc5c41c851623c929f49ea9a52a8a5e64a1eeaa59778b5243252153f1908cbad3e27c10a9f8cd14a5a1f1d81919123458b548cb31d77a847d9e221f254860a3ac9125c770f6a93290f39cff21efb08375a7c27ee74f92341a2d0b0d)
(k 7 10 0x8b1ce7fbbca9131779521ee1e7d20611622cb2ff778919ed5301077a2eff246515fe7180a54518a37384dbbc3e88bced1e953785907d2567ea940cf6c910a2028b819011168f77a94759160f23dd06eb14a9b1428b428c91fe85143348ff324f295103649f47f93b45cde33a84f69f)))))))
(br 94
(br 146
(br 81
(br 115
(k 6 9 0x2142d4fa3ec57d552af915e978af9dc041852a40a720ea9ba39932123a64a964288f9cc6c9f90b57881566721375356d4b4ee0315)
(k 7 12 0x216ef07b4ed0baaa8e2bc8cd748520c2949344547a590a794fbec808de25ea73d89fa96809f480a55261bc933ec9d837a568e52acd3eb511e54c7b97a2e0b943abc52a02214a54390149a3e16d325e24e7e25e85c851e4f8957591534c859a75d2371711e2049da554e4fcfe02c9))
(br 66
(k 7 12 0x42c0b96bb4d4a8b0f7699925490f34d62931ee3ed263ecb554b0c739ee25e9fc3d1b21e7d96a73a2c5abddae1134bddec96387c9ee54cf943c8c6488b43cbce769a6c5a84abae1e4bd1b3ac88bddf616a7d9ce3ece738a2c7dbddae3258e9f09f9de09f4998747759e61e13e3dc3c8b226eb0f64ed264fbdd6a14b23e028b7382d66627e79759ee9f0328f353888c31ec8b97c3df6a7)
(br 71
(br 84
(k 5 7 0x236578d732bec3e87ba7daeb51f653897c058ec9031e1e649ee5e40616d3)
(k 7 13 0xf71ce43d1b22d6ab121e6999246cd32bd6a95192739f67b873a2c79878e70f248bee8a34ce715efb3690f23657b9cd33267213e69bdc4594a3ed3f0fae8af34c4d9f70f1263ed3ef75a93c528c9216d35987953842d26fb10f7db0d5e42c2c55e2be169308092a9357b0d6b270af738af5a873a9457a1c29d9215f3b5aa540f6a76483d9373f22caf5acbe0315))
(br 61
(k 7 11 0x43cd3498d30d769a2d4a54b1c16a6716a3fc6c2475d5abddae12f54b258e2baf70916b8f963cbc9fb9da69b16a324fe459233edee35c21c4f2467f1bdae951ee979ce9b69acc6484fd2ac93f83f8ce9525e91bdd6a474c91d63ae62869f70f3c91d4050f45a9c2a6798788b2a5f622dce1f49e8fe3ca54931eea55a90f1531b3ac9fb1d929f)
(br 90
(k 6 12 0x7d25d2cb10e730d5e22c7f272758e7809bd6695186254b1739231dee737a6c46cfe5794b7b94b759160ceb309b9f687a72673ea6c8310f52cfb27a2e8e1e42ccce3fa55929f)
(k 7 15 0x3f9ae955981263dcf937c8da6739fc73a2d3622d4e1014a8b149b4cfb1014ab9d5e65116579ae25e9b2bda615f157385393e8b126af7dc646b96621c6f0c33ee4e47696930e73790f49a555e474759f70f53857916fb23aac873abc8ba38fb43e234b1ce87c54574af7da1e954f9e40eb4e52777a54fe10eef488eb0eb4a9fcc74f89b31d4ec9))))))
(br 134
(br 66
(k 7 11 0x9358b1c40c9fa2dce27e1f6668b7d845d334abc58e9f09f22de23fd174cda62aa8f7da8c35cbe41845a3c73a1e95588871f6954fb0c49e46738c339c5d29679276999fe73a8c3e916b14194b20c99a5ef11063389099dd60967122516fb03ccfd16e74f812b3f3ae52c32420937ddd65347252e70438f2f1bac8c0ca2ca469b0de7b7882db0c877dcbe1ea7)
(br 74
(br 81
(k 6 10 0x9f1be5e27e668bbc47fa2ed325252e424562ee70ff24c739226f25f11aa86f24e8e4cd032323fe424be234b4fbec7f8a5bfc90b9d4e8b893242e727c8b82f9ee5e739277fa9df6c9)
(br 56
(k 7 12 0x34ce71f673986af0f106f81b9d665394b296e73c55f4715e13329e967915ea39bde219caf7d819e8f032bdce9f1a640dce1ce4f926af7db5c3ee5e4be923ee5212f8c9bcd32369b0f0fe63834e2e7da448b9fd661363d9fd4ec9)
(k 7 10 0xc71926bacc223033c4de18f33206fb648fb3ca7c3c87d8bb2f87888c0cc72067f64a9c39cc934d6639c88bc51625f0f18ec9538f18b98615f210832355f27123030f132566459195253a3c55e5d12f7892f81c45f68f)))
(br 138
(k 7 12 0x106d3324b30de64a7c22d3e5790677a3c4cd5e1e27399243a44759ae792bc879e273a2d3e71117789177393e34ce74cd17418ff45d92a309dbfd0678845a7dce21c79079378bb2f878949754685527e8d38a8c389e592a7)
(br 162
(k 7 10 0x579463ed528f0fb39d4628cf2a724e8188335df60de49b5da640dce0fb819e28f1a651de2b3489c41fcaf478fb1f68f518d308b19d3e57bed1239cd315e8728c3ee97191364f8b121d5e39c8f51a342bd3e51d46f1389d46b8919cf1d538ef29c6194e3c55e2a5ae5d1f678c451e2cca7296739e2af1865792339d4f1d0e74e90331cd35889357b5ce265)
(k 7 9 0x2a4a71de43d4e8f14e3ecf140c53c9d1f11192498833bd1e1e27ddd47d51921266618a37dc9c649ce28df70318622d3e3ed464852f4dbc4e21f661a67751f7111864bd27485f68f0e73c4fa4a527485f628e64cbc4fcecff99a8eaa75)))))
(br 138
(br 128
(br 105
(k 5 7 0x4cd2aa327e51c741c443d4d3611623d6a99d4d46ff07f4a94717)
(br 115
(k 6 12 0x3fa9cb30f64d87b5389159cfc599034d99c77a2e33837cec0fa4292a6f0fa7f9da9c1647d53a6e7ea31170429f54eff998a714b5acdeb397a2c52c40ced464cc4693b5acfce2af)
(k 7 11 0x1869f29ca32bc6193f37cbc2a6a322d4eff0a322dfe831860f6a730e5f0f0a730c8da7caf9d89ba549ba8e2e1eceb2bc8b06b22d3e6186f2ab0f3ddae5e14b9fa8ca5a5e8b07197abdfeb51525a87f4f91712ab55989f5192f14717638a931c2cc8f4a9fc26c23cff3b4a99c23cff45ec612b3b1ff4b9fa8d4ec9)))
(br 92
(k 5 6 0xd71870f0d77fb4c5783e9e54609b619313dcbe1ef1)
(br 140
(k 6 10 0x8b0fa9f2cca3276a71365994617c834f84fcbd4e21e5d2152a2bc9f15e53c3ce2f10a773a5e2d616ef0835793e6b84db4c9c93e11e9527ce2af5a89da7ea32bc41a2d4eff)
(k 7 10 0xeb4f9aeff1534e4d77fb4c1bc7118e5195e2bc99bacf3114fbc4b08ba388a32bd3e6bb9c598b38b87f538eb1ced35a93b4bceb14eff39d1751b24639661fee727d4618e3fda69b1cea3898b37784fbac4fbfc4bd3ef10fe5189f20d16e702ea2d4b73a5f0f5392f32435caf7fb4c2bca72e8e227c458f2a742b9d1331))))
(br 90
(k 7 11 0x10369c4dce77a6c1cf0359a7c37926a313952dd61e4a322d470f29332606a71665794614e7b15b52e5e8f14e26c9f29cfa851233d840c8ba39f53e26d86717bc644786f27c81dd427e96938a326c73a9c9f81cf4e235c9f27e127557ba9c478f753a8d0b01)
(k 7 11 0x80b4c4c6069cb9c93a0645cc39cc643e84069681a2e222bc81a9c4e8a5d4d210f645c0c4864e81a754f1132d5434c40d3a51b9d7229c538a373c0c48d1653986f78cd144587d2e5624d8c91ee649ced74f9011a68c9f4699ceb95191913a4dae5863dc3e89330dd65cc3c778aac4e0623c97d55ef1906f0b28181b9d4e85)))))
(br 90
(br 97
(br 142
(k 6 8 0x12e5b50a4fae423c9f8d89f12f465928f75c5c9f882c6d278084b9c4414e280a3dd626c992bc9f13675a5deeb31ee13f1b3de623de024151309f42bdd42f9)
(br 130
(k 7 11 0x12e952a447c044bb5c1c66623e364e67e0f73ea544fae642405f26f0738f922e9547ce63621e9521e4fae6422e48093e87a544b93e0f945e36879cd1e7d92a4c87880a555e2cdaf2307127e496427d4f88f1c43ad1e4fd2e7d5990f0733890a4549cc5d1eeb3dc485ee4ea5d2ac9)
(k 7 10 0x1664bcf74f9c4b925443cd727e423dc49c85724844fbe52b4d09f7b8d727d5225ceb46e2e4fcf713645d2e22d1e23d3ef19084aa3c9f13f89a5c4fbddf27d22e5993e23d2a27cd74047db28d71343e92a54cfd21a689f9aea912f17097649ae80accbb3d226324758eb64cf62e0d74bcfc4be1e8b2e64315)))
(br 105
(br 142
(k 6 8 0x6b8eb53c5c325ce39d4e0eee711ea749c0c23d2611e939884cb9c7b94e47a4e0228c7b0f73f94b47a4d42f91ce1ed1e52457a8447c0532b3)
(k 7 11 0x9342ce72a491a1673acd170f7808a711ea50fe5389547a4cfaf90eb35e2e1aea12542e99249845cf62f017388f35c11e95648956bc85177fc544051e53925126b908f3d947499197f92535dce959081edf68db5c7da9e2e1393ec9492c05f22e4d70d74a8af23c57ccd2548e02991014c87f1bd2a2730b47b256705))
(br 100
(br 89
(br 142
(k 6 10 0x40411f494c873a96859d67ba5c1ccd6519ee9f409c43dc7b9c53e3dd2e46c8ca5eeb13ef74851e7d)
(k 7 11 0x9ea5445e7b0107b9ecda13f4d08f0f73fa6a5412f3fa6827e7eeb3deba7d8ca023dd1b08c8fb8fd4d3e3ad1597cfc23dd7179ec1439d2a2643ca3c1cd3e414f69509fa54f625497739767a0f33d08f27dd72f23624c47a7c7b9fc14378a5cfdce12f3f4f92709f9ec6c4984f4fbad1e3da5449d1b47c84fb25))
(k 7 11 0x23a7140c73aa48a93d495ce40cf69513245552476069b06d1ef199090122e80a562a23628cf781c063a4748b8fe4b9f64a9f040cf65d808819ec8b9264f9214f4f74322e8f4a87d45c7d8a6bec7b9f633218284fd2f204f7032067ba7c93a0624dee4dbbe3a27c3e9ec1f65e1f53e0f67d73c8517093a3c93926959d89f4dbbe4aa7))
(k 6 11 0x9d8ba8c237053dacc3fc3ec951d9091d7b89fa0420d5e4fd2e39917473fe0a25c78c6c9ec0cf610252dff2114b7fc541ed028b8e790c941edce39d4ba3c75469f))))
(br 130
(br 99
(br 128
(br 78
(k 6 8 0x4750b10b4f86f43cf72f0993791b4e50f4993d4e43e967333dc8c4f8b33d8b9214a98dc5c1ee664b8979ed5246517444498df1b2aa89c8e72c3)
(k 7 9 0x9ba7f2509f8b8379ed87330c31ee662cc45c4caf9cc8c4bcf68593f27323498af4f92f48c4c8971bcf73346d874d2461672311597b24f648d2646d3e48d151323dccc54c6d873d26627ea8c95414565e0f72f48c9fc2e9a237232371727c97a668d91b919ee7aa5))
(br 120
(k 7 12 0x3243d9f258b5c9f292a10fab91ae49a465481c6470d23e91cf5424452118691a5f0f08b97a46d75ca340f72559890db48b93e25e9d9ec9faec94fa1af49469110fac924c2663e1f4c992a7c166c907d59962d73dc8e7a06bc5d626f2669f899a5e9da7ec95492548523589ec496769312657a7e1a95)
(br 123
(k 7 10 0x41cecaf1428b091ac43ea963232437ac469aa4928c94e56654c8d2a7b1ae35cde8795e4e457c8c5cc746b858b5d2b259da4c136a9ad85cc44c9a585ca2ea646d1f23aa12368fa3ab905ca7a6f3e8830da6f4ac96769f1494f519508730938e9ae855c95d2149c90aa11219c8d742ae53a2cc599ec850de4e6460f6a7649f4919398d8aa9af259da4c4193d64aa52ac3)
(k 5 6 0x2427d1524ed334ec349ca2e4e5864f93943636a1))))
(br 97
(br 78
(br 134
(k 6 10 0x23675a1e8f12ad712a970c943d2e4faa43ad1b4791b6b93e2552eb3087d651e418b327ce21c52aaf2429991d7589b3ae1ea7)
(k 7 12 0x1933d23a1bc9ca56324fd394cd1f47447caf7bc8c4793e1e2d737c6e92b309727e66085499929f23e3627d1d325d717097a989c9ec418de4ba146b9c5f609f35ce2b3192325397da563227e974750f116d727d732123a6b91b23691ce52a2733324635e3ef79e857c8c2be46f746e02f9))
(br 74
(k 7 12 0x11eeb064bdd0e3253e47accb108f35d624f90d8789f1423ca9dd61ae41ac4a73e5ee85246379ae5c8478e29c90a6f58a2c37a466491f1bd231eec923d665c921434eb21e7bc8d629713f4590f19246bdd0e12164bdc75c3d4e3242ea2264c7c45892dacc99fc3d2ea91239ca1a43d622423ae1b0f27d014c90d2c51eaf)
(k 5 7 0x2c4af10d5884bc85728b0f1126975ca7c75a1e43d1229c855087385d9fc3d7246e02a9)))
(br 100
(k 7 12 0x1214fc19dd646427dd7259f90b4bda67b87dd24759f71936d749ca3627d230a37dcbe422767dcbc3ecfe5192e9f9fd348c8f79192f1ee7b27c7a1bc993684652547ea69f4be7e13f46d1547bae2f3d1a69fa668d93312f3f216d316192a7b1b78c34858f7978a4c6cd33dcf64951b3dcd34781bc9f4acf546a5)
(k 7 11 0x1ec29c97458498f651a2d3a28d2b211f67384e4fa4ea0d014752e1f4eb3ed4f1714ab313e4bcff1f6e751849bec4fd268b06f3d8e29f4e84e8e31b0fb698a513a52a7e36a38b85d1467d1a63c5161ce7d51a944586fa4a2e90a7566d7))))
(br 134
(br 74
(br 97
(k 7 10 0xf693a5c2be36e70d73251e27e362a44845b4ecbe1e484489af2728f0f4b8911329f0a1aa75997c3d5efb11e5784bdad114884b9c4854f88309fa9cde2851e57a4425ce24c90a9f7d8a90a142d1e1eeb)
(br 100
(k 7 11 0x85a4c29c9b97a169d84fe5ea72649fc95de7b25229c6f979332224cc8449d3346e7691cf40e727e976113e3dd2677257893b2664ee069399c40d33ba9270f733929e440e5e73a173f1ce8b919206e709f92d2e770924a9ec6dde40c28cdea725e3d9fc849a68d89fc2e4e8f12f46cfe424426767351a7df6b3)
(k 6 9 0xf6b141c8c14d4b91aa1a7e7b58c3c4993e2aa879ec92a2e93548b59ec3d925379273b1334ecde49c5c1667b6bc8c8bc2d62f1)))
(k 6 9 0x3d8d7474de4f9261e450ac458b5e460792c6ab231630f325dec722221c59ac5322c523236e71525993efba284d91e5f099d554558a0c598f197897589c4ea21c3ec5d9089f43a9c5491663ac50ac3))
(k 6 9 0x1524649fc052a22f013691a1d7179e91740c851e2a31fe8788ba8daed35c92f193173bc2beba42e261176bb4caf519190fb254abc58f15)))))))
(br 81
(br 146
(br 94
(br 123
(k 7 12 0x12a0fa752452d5f87d2be95699cef915675848926bf34c62aac4e51e1f57ee77cc4c9591724efb9f89f25e7b28f27598ab39c959224fbed4b1927622e9127d4a23a7b097a8f5d7da7d6634cfb75c448b8752548524c2153f3b1f659c5d7e13f3b13f59c5da62143e92a9309510a714fced2f1f659c5d6a2e48ca548f5582ce673524f3f1559f837a14b57c95b59c744edf25295b59c5dcf01)
(br 125
(br 115
(k 6 9 0x2567ec928e6497651cc993acc8da5a5786f27caf9fa944d67e6492f0e32d12b2759c3421d5523693d1e1af914b4be1a9fa662cd2d0953797f3f085a056652abe4f01)
(k 7 10 0x4ec80cbc4994b0b222858c9908a79d901579d63247ca4cab42e4ebf25a404378c947accf9939d60bec99f859aec3e6c69fc845d8e62950f1b1223e9722d4c94abad3e4b41cd667cc6cb1842a7c91325019dcfc3a8b30def9488b364c9d7f17))
(br 124
(br 115
(k 6 9 0x5dc5496c341613c8ac9c65b4786c6cbb8bf2028f9d83ece493c06b256c96895accecde2554b170a39e4e2121a3a728b23aa3c6c9793b47b4cfa22cd346c9987769d552b13)
(k 7 9 0x2544a8419f49553c5c24cfa22e9f24d2aef02bd8a85cdc3c9261854a97c9ddeab14a58ceb4a8955790b26c479c4858a6979f58ed31439698a31c489bc31e1612c8d9be2e9f24cfa2963798444d0b30d54498de27cd2b511b39a961bc938a86f24d47939e52abf))
(k 7 11 0x4f94796893aacebaaafc8d927599558ab9c296e7598b32963622e63afc21cf24dd5eab0ee8b8ce57ad40fa819cb9e2a18aab28ebf75c2c17f3b8d82ce6e93afc529a64c57ec7858978eb85afc3ad1b4f8eb85ad425aeb8588f254af93aadde0ea4ad045992a2ccfa09f59c6e6eb50b38d9418ab2459a2a9fb4c9f9a7198b94b151ad8a0cfc8b34e2b1714b5994a2cca593c2dcf01))))
(br 102
(br 119
(k 6 10 0x4993ebf39c27c3e95e5da66621771775bc446d3e27cbb475cf0916a2d65e2fcb58bc044b852abdce454eb504b1833d1dd69f1224aa4d7e12a9f25ceb07d157aa96502b32956b0b)
(br 115
(k 6 8 0x1f49517657a25310719f8639c47d4b94a10b4fafc4f8a58baed13050bb8b844aecc98685fb252afb)
(k 7 13 0x42d124a94a59bec59a1a8989f42e0224eab27c86c2dd612aab256599930b075cac136ae75a4e0cf3b3ad279fb24f61d68b204a91d69555cbdf6bf059b242cd2abf859e2c707d598b5538b325c5282bacd2ac904aacd3eb5102548b34aafe021f4c513e89294eb1120bba3a7cfa52acc25d76254b159899988bb75c35e22d4b12ec59a7ec909fa4d225d88964afdf717)))
(br 98
(br 119
(k 7 11 0x8687cd062e52c8ed548ed06160eaf923612a4b2458f0b49885d5485d0444cb53ebf22e439473e5264551122f0d4fbc48590b4982367d8bbe41f5f30912e11ba7ac67d8a9637cc2d3eb5059859099e82ca965a42d0905989bde3a3c61aab)
(br 123
(k 7 10 0x505f2bf2945a88eafca58b9ec484f91be0a7d8789f64bace2e8725e25ceb1ec2fcf652cad2a4dd057caac4494a268a54fd172124ae0a27e6f2962f5d105a387b378bf2ce232110946d175f9095abe4fa1bc1be0b5d10a5acd45f9375a84fd326f82be63a9f)
(br 124
(k 7 10 0xfab51f63ed265596a52abc9787d529e2c7037c5cc73a89555875474951378d96308663c6c9dcfe2e7d4f9171ec27c938d8f482c342cd7685875499742cc77216c7379264253f51d3e7d4cafc24d7e2551d5583ec245593249d270d7d84cafe2ed7)
(k 7 12 0x216bf04fc6dae6384e4f62953f5d14a0b23087d9daeca54f9d72d8b857a4c2bd2aab13ed718f2f126438b32ed3f1786bc4789764ee7e294b35789fa54869dc9f2cceb2164250d42d2a2647b59c9c272939f96624d225d9922c69dcfd3f175f87b13f9794a8b13f13f86cbd173da544b8c9276979f91752a7daefb))))
(br 90
(br 62
(k 7 12 0x22c8152c5dae7b0ef3e54ae70f945dee73893be4779f2755fa4c849ce3ec75a3c57cf12ca42165013ed02b38b92f3ac84cec7586f59c5c8b8f79088f7cb9da642495a12f71097b92ba392173bec39cb325ceb77c2c7782ee369face0a2cdee24293205f71728e408b192c8645c859ee531eeef3786984be57e2033f4844ee4242656f72569f88ccad4afb1668a8fb3c4d352c5dae9f)
(br 142
(k 6 11 0x8dcc4eb12e75a047b93f2027bcc4eb8ba7c25ceb3888113e715fbbc4f9494d53239c404f78b93e738bf859c47bae502b31a634c79296815f8b2f9)
(k 7 12 0x12ad73dc7b9de2ca4c25f216b8d77b9deab1ae64b9c95c2c2cdce588739aeb317e739ae953d8d72555623c4cafc4cacc45532349351bda6954f84e5013ed669f1013ed3e2267da54f6d712a212fb59b9d92528d71ee5f9de931ee0f68aa55ae77aac648f7406864047b599f66bc5c7d9018b9de4150159b9cbb3d1021028f29cb32c8813897214a8b14ab32168b8bb828ea52a7c80aa49b2d)))
(br 82
(br 62
(k 7 11 0x59b9c3c4fb958fb3c62ed706f8292d7d86f185e245dae0b30de8182c5dce27ce777aec8b9018584ac9f85bd44f9176bbe5a645de21ae933e47b0f72f2569d8d31bc7ccee369f0d7af86f4c86bcb47cce5e3172564b5f2808f94fc2e0a57421689d760a2cdf339236576169f22e8592a7cc0482aedcec7)
(br 150
(k 7 11 0x1ea27d176b9ceb31053ec7d8def5598f90829f69f44acdce2cdae4bce715673a2455a2ef577aec39d0239d0b2c82e8de8f06f9786f8b86f3244bcead385acdea45c7aa02c9126216f53e4ea3db4c77a0216df2e744b1c7d9ee102b3738b32a5ae27d2f39d0b1026f25e379758eb9)
(k 6 8 0xd7324a91ae455ceb31ceef1de7ba5e405ce3bc84c150185b1c5988bacdea0f70539c8b9cec94a86bc146bbdd7235ce70d31be0ac70f5638f53edae73b249b3d)))
(k 7 10 0x85ae4c918e31d7235d1731d931d1053c49f638859e2829029f5f859c5c1667c9be0a78b1d627d1e2699264342a8d2444fa7b0f74fcba1761aab5f8ab27e739ae35d57050eb1d6551f675a7e3adef5d4f9f5722ace70c789a2e1f73f31c8db5c75c5e0b3d13e85a2e45de224e54cfc93a7ebf10b93a2eb37d91b1f73f2031521649df6b373c359295))))))
(br 136
(br 98
(br 125
(k 7 12 0x13ef73fc9a89aa7d179688193ed713ef709f9aa42ffa68d70af4bcbb6bd6e1a8912a10d40e8e9bb5c2364286bfcf745d3e970d712d99bfd3e4b47712ad7958d7818d725a9f8ba9443532ad86699d2a17b2f7b8bf2c64347b93b3d2c72db58f69da7e2eb3)
(br 119
(k 7 10 0x1fe85c241f4a523577171ee4c91d22a8d08a9651b2d84aac42e367b886da48aa348aa167bd5412eff3ecb69e1664492b2ed1b2d8b82ad131d216499132d12e14b85cdc958aa3612bf2161572f42d1613559c362ef1)
(br 127
(k 7 12 0x84aac55a2e415330d22e90898cce1a29495c8499a0a4c51796c36da21299a9484957030b8ac7155dc5c8b89d84cd446c866e1174852e7d5ca7c9e849d7e99256828bf64cce9a2068d2fc818912c684a7e6e8b9af0527ac98aa5499a2e26e9f2aabf22ec98a88bb254abd)
(k 7 13 0x40c4fb5c435036ba2c2ac9f5f89f6bccc9a83db5c0eebb0a596cae0a86a7eb616d4b4fa4e97a8c92d9589586a7d660b1d866f2d8ac5c5997a19237cbcf617f372764b459bc4adc6537b5931269032f53552ccc9bc253e4cc4fa264b8f72113144d162c92a4c53f0314abd55864acc3d93b4fafe2ef7))))
(br 94
(br 125
(k 7 11 0x19d2ab30959abac404f67588da027b5f9450de2ccb25c8b952cb438a025c84eaa28dacceb4acd53f1728a1d65a0fa5ccb54a22f452544aa7c4a9732f75bfc27d728083d8eb0f697c653e950a5214954f8eb97c066af7)
(br 139
(k 6 8 0x21a3fd2a4f44fcd51580b24455fe7b8255673545602bf172295153adfe45602d3027e6a9525a9aa96321354fa549a935778954fbae1af1)
(k 7 10 0x33a7c8aa1cf72161ec9f789fe7bafc80864c058e0b996a945ca03151a61dd7eeb7f875c4c2ce3280cbdee8b097b1c89afe0212a5c8faa50bf4facdee5149885fd4e03150c94a8d35ca95ff3307b9ed153ad264542ab015f992789ee5e09564c544ad0146badfea7)))
(br 102
(k 7 12 0x3ec639661054fafcb33ec6445ce77d89389aaee2ef13ec3ebfd2e27cff09929dfebf7587522f0559c34166912a50d5f8eb29425abf75c35fe0a96497f2f6384baeca71924facc8a95246afe2f011fe7385fcadf61178a9d6ff0eb5f9cefb649e217ef132445c9f78acc3c57eeb868bf17e8d17e42c59a2b2f6387dd162ec98084d495bfd2775afc7dabc4bcde2bd4a2fcf64face3295)
(br 82
(k 7 10 0x3fc40c9ebbdce7d25496893bbd0345dce25ae76392f206d739cff27b1764c043bc8bbfe5a45da678ae42ce023fc6ba2f3d4a845cfb191ce7f859cf47d8bc05762cc8b96446897bdc59c5ce79ea558e2cc13f2f638d32adae8b0d739e067d1fe40dae40dcefb1fe31cd73d859b1c69b5e5e40496aec3fb5dce09b2d06f9e8d7969f49d4fc5d7305)
(k 7 11 0x3fd4e5907d7fa2f011ce7fa241fe759661a26e8980afcc712b2acb2236026386b92e759178a89f13f1759cf5923ec45a2f3d1ae0597b8f35d2363cc553e7d5c8236e720affa696624f0b28e95bfdd6bf1ce4cd277f893b5c8dafd124b863c2c9f13f17037cbe0693b9d66c986a5427c86a55922cc25f0159c158e9d)))))
(br 141
(br 115
(br 134
(k 6 11 0x2f43bd42bb1423e9323bd0a414ef9f8bda68649af4d4aafc57864a7ecd1923269a955f8a909fad8c99fb35768905dbbe2e84c542bd3a2557e5d88f20c7d1c4950e24abed7af9)
(br 138
(k 6 9 0x4150320a6b9929517a152cd2d4bd7787d07d2659abb2d4bd81cc41033bcfabb528ef2123ec0d9a40d7b19)
(k 7 11 0x81a84b91a624d4950be63ab51ee4c6067d8819f719529f2bd17a778a58c89eaed1d8484d5debb2944d576898185e92b197db342857613d6ba557e27cc71af3f5c85499abf232bb0fa7dae51209f5d98f192546393d40c9eaa43eb1d7627b432329e9f4fb4f9494fc7f1f68ba7daeb95289d1768d255f305)))
(br 139
(br 95
(br 124
(k 6 9 0x27639a844c9012ec40aa51af51ea2661a9504cc75424a8809768d1512e9331d7a91d3d4fab504b468468fa4b4f88d1e30d47526c51158087d8690d4a8b0c558abd)
(br 138
(k 7 10 0x4d53e47526c523ab1c2ca7c342f662254933160a3bc4fb149586bc44697a53d2a58539408cd234bdac94f0bd8e91b3711f0517b41499454154164c042551a4c88687196a7eb21ed022e29f4042cc75262149509657d592fa3592f5)
(k 7 10 0x10d35c8690d1c60b011ae2a4bb35e0af50a946a1a4142eddf1d21b3f628f13ed050fb82d248ec041930d80cfd9a890cd2f5e216a3251d42b36022643eaf41924fa248578b161a13ea90ef5096a549edeb310bd9d88699a9516a7aa648689580af4de20b3d16a62c7462c344a90d4889580af4f643464b14968818e86f204fab527221a9578af440912415019cb353eb3)))
(br 107
(k 6 10 0x5d992f53140f197ae4c5829058088d4bdeaa50b916c838290d7885ac05a626ac525ab97d9ec8e9ea204a582852c14c578852c1452b15f60565031580ad5a60f552846c062ab50f52556a52acd929f)
(br 99
(k 6 9 0x14f8a966f51eaf90f94387cbd4df3710d4749e8bd256831580844aeca50deb37ab248690d2f602d30958a8b923c3cb154a4342ecde4351ea1315f21925f23c81a2a5d8a5669bd6705)
(br 79
(k 7 12 0x6f04a9bd7afb086a54cd37bc43d8fa2557a2049566ad41c5224750d448992056a3d448cf54a6681c58a915e88aaf478c34cd4ab247ca029681033b59c04f59b89abd4448f53154b372025c9be0a1f4b91059bb144694af5435e20a5809eab326ec51ea3360289648c518a5a97ab319289295f6bb0f18694a27a8aa542547d8ac056a404809153e4eb86a557ad3)
(k 5 7 0xbd17a8eb241fd8a7b2025d8404f95d9bd6a2445ec7429f0d37aede2ef)))))
(br 133
(k 7 12 0xd32d4f52027ad24bd2025e98af94347583e60a6697b011f30da386297ab317a4c4af669ea19a54c151d75cfc3d5015a9396297af99b87aacc80af48097a629017abe4649e280c364ebf21a1930d26e86c16024c44e66ec523a668a54dc3e95266cfe0b01a0a12c71423c4a15797a272f1628599159c8f54b6028ecdd6a0f59c8cd3d60216a669be3b375f826f09438cd454dea1080b348eb168284afd8eef)
(br 151
(br 61
(br 107
(k 6 8 0x9f43427d6af51925ac042d5ead326a8690d2d60210a471f499242b57aafc5c84d60a951e29f5a84fd3f35193216282e89564afe1afb)
(k 7 15 0x464f116a5e8174c59e97afb2628c9f73564bdc809017d83ed84809ea990f93ed05405525e9743e8f5414b52ca0409580a2c46a024abecb2c91165a8c97d89ec150d3d5333519a404ba3ed0144d0277ab88a98af94050d1f7351ea266023149fa6acd2f4598959fc35f6c993afc1e45292a5c9be0a3d5016483ebd5a6324ef3e4325eb0517a4cc057ec7))
(br 79
(k 7 12 0x334bb2f4c50a56388118e62a951a07d52b1cdf051de6bbc4639aec908abd4f91023bbbe1a10a46bd4468ea4292acd1d6bd8083ad9a62d1c336833519a6292ac982afc6b9f24f51918e6b9930d828bf7ab4ca3a6a314f5255f251e023d5031023b84b9bc05de7b869c15016bad475882bae8e0c95994ac52f5ee4345c98a64a246497262a95aefb)
(k 7 12 0xef19a8aa0a628ef3ed0477ccc6398a5d8c764a642f5ee6bbec3351581a02404f735df783041572d7459de26a869443ea9450be58e4b0f55998a10164acd7a3d47aacc629670d6b8f54547ab242e4c51f54a8ac14d36386698aa13c5df6b)))
(br 157
(k 7 10 0x18af912a4057a1ea8688ead603277cafcf70f9474fa17ef94c90d84b1c19ab3808b5202bd315f241482ccc868f517ec59bbe58e3143c94a4d67b051330d0bf3e886b25324853f26f035abd42659222a8ec0c2347db6a3b3f5ac05ae2d4504f99b8eb9ec146497a5fc05ee9f)
(k 7 11 0xf90c5435f2c716a23b013ed7a294c911ebf828224a57dc651d1034d54b0520af962bdc2e60a3244b628b55980b27da0841ae56a2e4c57dc154ad7202315f27b882a9482a1a5098af96390d4145e81cd2796a3b015a84dd6a4de131d24f0d62be57e93))))))
(br 151
(br 138
(br 127
(br 94
(k 7 9 0x34ce72ae439ce8b1a649d7e1165552a3ec05cf331333e8338ae9bce457c652a15ce717e73ccc206722973f38abe02b517e10f534ec578b5b9e7e9b22e0212a46cec9fa6c8b648808fab511a80837cfce2c90989c47d9fb9d76a7)
(br 98
(k 5 9 0x2fc33aec4ab245f84490a4caacee43833d8d2d2be6e9f1562d53f4a87d2d53ed7)
(br 90
(k 6 11 0x192770e24dd2a5ca7c5d8eb132bb33bbc5f94e405ce8b0ce558bb12aa5b254e1930173cfc5c96180847a7e6a405f21773377cb4739924fb4c7ca022e53eaf276559a673931a58ab2969f9aa42d7)
(k 7 10 0xa9077b9cfaa51524c8f93bc29cd77aaa51a1dea114b555330d4aafc4a8ef34c69a6ad7528a53eae490a0629c35e6652d4e2fce752d329586b244a873c3473bbc265129f5d90d3bc77cb4a08a12ab0d4c99c7389933a2d7e4355ecd))))
(br 100
(k 7 12 0xc50e72b317388739c54e1ae5fc5d8a18f0b26b174ac3422d1775c1411331059a55321e48b53c35cf0321649d13869ae1170b6393b0bf37c344b42fa357f0b8bbd40cd3daa50d14e55af486b5c4b5532a68b5eb9c22dcec78982354a5a86712a8b5eb9e064f49dd04b1cdc8e91a8688b12b755eb9e2f01)
(br 82
(k 6 10 0x62c14f134caf0bb27d6a0eebb176c555bbc19a3ec5e024685dcb5e22824e626f569b1c2d4c7808c57c90525af134e2ed70bb3e92a132890deb31527d15e96b1c9f87d969532451657af602e7)
(br 154
(k 7 9 0x2024f9af3d17f0d27a7ca062644c974a5c752d80ad4638f94157e3c4ef4390d3bd034f889be50321a96bbd56c50ab176e781b34958875d82ace740aedde39e0627c969ec429414aaac4090a4652ae712a57ad602bd)
(br 172
(br 128
(k 6 9 0x2f42059a5ead44352a1c48122d1a4f56a22e952059a29cb54cd4b1222ed057abf040a356a244b50af15e8d389332bd226f15e2d4af9ca057ae7)
(k 7 12 0x22e6393ec51525589398f0b45d7e2565dc5d7a35c37c5d8b0d02649f98afd9a27c6717ec7628bd3149917e9f04c9ed7e296f13795606f3eaf5cebb86bbc8b96a22e739bc9122e9f17639c5d9be2f0d5e8af1de6baac4fad435d1a224714fafd8af90ef5a82f6620f2a72661abb73c0c50440cb67231cbf3a88bad4ab34c58e2ebf17ec74f83dafdaef5))
(br 181
(k 7 10 0x18e8d19a63a844f62e6bad45e9422d53f370f5638f56bb4c6baac5d9015a99a0432bd6a4689e9c53928c057ae714e6b98e6988d284d34388735d5631c80ad486b349c90d5d9615d602bd739743d65a789a620a78aed4e4fc4fd6acd22e4dccec50f23acce9faf5de1015aaec81b347c90d2560652d034fcaf80af5ce12ae708b8697211b2d2bd8af127231516314cd4c8af2ed1aa134d8e6f)
(k 6 9 0x216ef3e4b90957ccf46685dbbc39cfa8b94ef15ec34469425c89d9af1722e94c2d7e1ed0b27cd335d6af50bd1aeb5429324dd0508d5e8af5ab9e7aa69331ce77ad65b01)))))))
(br 134
(br 124
(k 7 11 0x54a4e8d117a289993a5458942266d322f2d22e89c151a4b473c9d3ac722e899334b54ebb0d33ec1ed2af122e7db9e8a4cc45dde539171cefb29ce34524e53a1422f4578a4e9537869ccdfebd20a1766bc9df64cc6bbec10e5d1766fa2c5de2c5)
(br 89
(k 7 10 0x56cdf058bc04939052fc49d2ac98bbd46481bca764a543254ebd73c0c21d9a49d7e20693af5ceef0c99385ec055e3254745c324f7275f80e69f937210df2764a543e935192753890124ec94aaf5cefb)
(br 68
(k 7 10 0xff39c2eb1c5487714e9fa352a3c49f1f67793f3f66afc5395218e4f890afe7e9966aec0d755a2d17788ab7785d93e4fd2abf03dd6d3f2eb5df62641af3f4f86bcfd2afb7fb1418a771f627efb628fb4052ad75587f83b9d5cecd1fec55d81273dbee7ecd1f6938fb9fa541ae93cfdf67fb157ec9)
(br 61
(br 159
(k 7 14 0x5f9763ed7aa70952157a5db9cc710119c775f9ce638bf2f4bb539ae5d0ef5f9a640dce24ebf35df7590ef1017da9d7a3bca119a939ae809de951af053d57e812664062e35df735073a84a75d84a90a4ca7cbb35d8aff0bf31e6635c7aafce74c8953d5033fd4e276264c5284a69329593afc26a9593b5df6c9)
(k 6 11 0xd74acc91fe35cc97dc841e58e7d853af5cf0317629c9964c9c0955f97662bfc649a6fb908ef29c29d7a5db9c789ce64b1e06264a70c56b829d2a9d64bee4e324c73bc629275f8c55dbfe674d))
(k 5 10 0x78b3477893bedfe1277f8bb37becf153af43d5320de855eafc9a8bf3a9eac917e6488baf5e2c5)))))
(br 142
(br 129
(k 6 9 0x449f2ab7b889be58f0518e9e8b5989ea5cbc453862a24a72cdee224b363b245d97226289668a12e4f908164acd6a0bb37d1c216aa5a8f62d567012e57ae7)
(br 128
(k 7 11 0x2ec63a74296a163849cf6855f992f51de2fcc98bb340d75fa049f3d8ef75849d4b2ece7408f73da656649cbb7cad426693afce73a8939d6bf0f6e73250a17e73a4e759ee851273dcf64cc4ec9cf7598bf759c56abd)
(k 7 11 0x52542b51275fbd4c507b9f839d42b53d4c57cc4c2fc50b1cc57c859ae47a9425cb1c459d63d93e558f937b144e98a5a966c97b85f98e7b0d3599d6870bf284c57c8b1265666f0bf292bb5089fafdea5ca0475b262f05)))
(br 130
(br 139
(br 100
(k 5 7 0x9f66afcbb1124a98aa510e9d8877b8f59699ab318a0b39ea553eeb)
(br 82
(k 6 8 0xc508925ab95db9c1bc96cdd7669a7c4f4fa2726b4a85da026f598791764de726f628f5314954051ec728a3d4c51e29cae65ad7)
(k 7 11 0x4b42edf33d27e31cbf142bb7c863be41facd32314bb2fcc73d866acceb438a731cd725a9fafcb19ae2ed1231cbf142bb7c880a7a3f59b9c599d6874085fbec5db14eb17e5d8bb62be480895274c59c901668995daccdf6b1427d89f6292d4f5ae19abf19abb44899254c54b4258e64f9ae9d3356612a5ca7dd735)))
(br 137
(k 6 10 0x27e0eb558f73f5f9cea914a73c0c13d3ece57ef903e96c3eb4d0e2e47d7383ea5ab9314de11aa1314316729e9f5f2c7)
(br 140
(k 7 12 0x64d5c66cfce735c64a24b37d855a2c3e976b79ec3ec7da9cd7316de3ecfdff2118a44855b252a324c52245a98a4e656a54f8458fa99a958e29473a74739f44e9213e9cd66f709f485fe166c51217d9665ab25eeeb)
(k 6 9 0x7fafc758d77d8894eb2427ed77d8fb448fb599d6b90aba38d72fd923dcde534eb7f8b32daf91feeb9b8c93fc9a8de4f89d64bdc3dd3f3d93f7f992d77db1435df60f73f2cdee315fef5))))
(br 122
(k 7 14 0x27cc70b36498e7789509acfdae14ac52e4c97ba7c1747d1ec9f7b97e3dd92b37d896a7e9f263213bdff1914a598c77c8ef31d03a6a323e4af2fc64b1e4e2cc5fbe4ef282c796c2c0c95f9ee7e10e1f50127f2d37b1d4a31cbf7cc4c2d4d762896a8452bc58e4b50135c99a7e2ccf996a7d7e294175663dd4b3d14a24f4959cb59317)
(br 102
(k 7 12 0x4c4a4a631744c9692118e77cb58a3be630b22e2d5de45c3797aa394b2d27e2ae9f9d67b12aab5f89573cd5f62545dbbc8912a2554e4d5133f12aa512a2d5deeb7fc640bd57becb596875a7ebf31c5f8bf5e98f2d898b529417afb528ef2f56b2d8c837992b30deb52949b8bf7dd162f01)
(br 98
(k 6 9 0x1310eb96c5d1329a31cef528ef75c2c35d56234995f86bbee2e06baad3b139abe463a2e7b91712246d242fd92950f745cbd52cb4a5a669f89f17c957b8af12abf75cd5f609fbee5a9f2f5ff19)
(k 7 11 0x52c5cb314a1366a9f7d85ca7c2edd6ef7fc643acef0f64face320f73f89c0444d1752851df6b31ee3ed66b517627d72a58c8b5040acd6a2d42ee7efb52c64758c752c4e0245c1eceb5f931738c90b3166b5b59413db9c9fa4efb8bc0416a73956f7073ae54a1bcbf39d6733808a57f8abc853f172a50e727c873892ab30e7998859f84aa15ee7b7dc666abd))))))))
(br 139
(br 98
(k 7 10 0x2fc5fcb43c52d75bbc78c0c1ed7e6492d7892b3ae32f72562441f53f2b5981323eafe56b37b9d70507d2753e4f4524955f93b4f896a7a7b6bc167e75bec9ea3a2929d47444d324a8993e93a52cf60af9)
(br 102
(k 6 10 0xfb5987f1bcff75c14951427dcf4789f73117e2cdde13eeb82821cb153acc5fa55f612f3f2945889f5dbadff1909f2056a52a8a8a85fcce0b01)
(br 94
(k 7 10 0x1a7151fe7ccb43fd038a8f940e3ab52065296a96bc49889ac0d661feb5294fb190b38ca2a952067b8ff34e2a40cf73fe3214b2d4d5e2b914323dce5284aa82bf17e4fb4c26719b588f9db9d662fc1fec69f916e70833f8b54ab4e2b01)
(br 90
(k 7 13 0x75c650110169c545299252519405a69d1fe1d6ff6984f8b35f852d0dff331a6eb82cf40fb314f5fe13e17675cdcb3408d79e87f35e92b9828bf292a17c85f869d1d3efb07b294eb4589d1f53e294eb40bfe332d09f7583bd6634dd6811de8185fa26d37ccc4fa40cef0de498d3a4be54227b0540d731d)
(k 6 10 0x808d35cc542ce7a2cc9a2ecfa204379353d06f8c93320e7a1065920441cf65a7d5c8a111e37acc6b8d75289f1bd66b94e81853eb92746b86f6487b1ef2b6387bcacfb5fcf52b05)))))
(br 133
(br 99
(k 6 9 0x4a9ea62bbc8098a7a92a324a58ccfc314cd8a8c58ea645089d295721725d275ea2e41d57f130f937cdc5e9424cbbd8a46501414f506f77c552a44d011eb2717f37202295eb3f1198a98a7abbcfb41)
(br 115
(k 5 9 0xef8e9a6509721df2d80ad4466420b58acc51977b34809723c48ca631d1fe8cc54fabd)
(k 7 10 0x334c559bc42d59b013e4f51664057a314b51f45aaf5f2132b33e4bd7586296b2d4742cd92f593afc17b013e56a2f495257016684b66eb5242cd2625aaf62a49c9bbe4b93244dd273eafdeaff0fa1f66e5e84b94b4fcdeb3116454fa45532bf6684551da0aac8a9378eafc7abc52d6286725a3ae3b4703e98aeb8e92d296af8acdc66a3a27c9396a5d6aef)))
(br 127
(br 138
(br 94
(k 6 11 0x1a67d0fae71063b86734c4aabe6e405ceb510a4643e4fb2d2033f102af5a8f95f9922142bcb3012769f9f5cea716a64a6239d3517e739a753808bf34d7333)
(k 7 12 0x13d5f93d64a544a97634c45b5d72a526e4de320b25492b3f07ba9c841ae9590ccc57a7e485a65d9e8a93bc779765ab51ae27e4239df22d503484d35c83d6669f13e3d9ceef3e57e27d0316aef0e75493f3f5d9f40ab2be32959089ba66bf1264fad5decd))
(k 7 13 0x6bcac973ad727ac144b59a2957a7c92b40e0a34c3ea5c64976a517ef97ac4c25ceb4089d9a89f7785a829cfba6b252a5d0b5908bb819f42e67e52a760a0b92d4ba13eb53ea5c5d9724856a7b1925d972a57a8eb0b53ea7c4fcf614eb126a4993eb575bbc1573f4b94a26ab575a559a0e2b51725aa957b19))
(br 115
(k 6 9 0x4660af7232fb07d27e63a76328a8b9172b58e87bc645aa325cc74202a72327d9fc557b030cd4b811f355ec0505529031414d57b018a8bf11d3eaf5f313)
(br 157
(k 6 10 0xfa4fbd44fe32324c50c52d63a4645ac753a9f8193f89b5c2f60247607270c53d60a18b2d0bf3dbd626193034c45ec4e3af7)
(k 7 12 0x23b031f22942f57ef9459d713095c15ee7d94718a5e8f782c65150d79fc76069f0829ea7cc4cfb5f8f93edae17a2758a3e5eb130b55e9154758b037788e8759745ca949d8cc146492e2e54af509d8283ad354a9749a94a9d8c8f98994108b899ee3ac50b923ac5898a58caf5eeab))))))))))
(br 136
(br 71
(br 98
(br 89
(k 7 11 0x45d4b24212295d3d1782895c15194ac0c2fd8642d258f8a5a2d2542d037384fa2482a44a527481a36958bbc44bd562acc92971f1f5ce09d97c148193d90b9d322ae1213f359287b13e64d6d1b8bbdc49caba970b40dce09f7bc5de221693c951712b092128bbdd92ef)
(br 82
(k 5 8 0x8bb1c42c4165677b9e4a3be12af17a8184ca0c7b92e1b52d45b25deab)
(k 7 13 0x40c6198ef124af7125879052fd158b92d21e994248297e4c61f177f8c977aec0ef93a1ee72ed0b24cbd92846bbe120e725e1a5ebc586af0d739d0f7884ab9e0623e97a544d626897b90f13e8692af10c9938958788598a2aef06d4f81b53f5b9089dd35def79288912e950bd939351132b2f61ef16183dddf1d1b41775b455de8d1928aa56123bcbb1de226e78191d1edee8b1ee86a0677a5d32ab)))
(br 94
(br 146
(k 7 12 0x2cd7f2745c4d517067559a75343845c552a26252cb4af66891214a9116ab2bd7f0f05365abb2bd5625ebb49d9215eab1e48aa561eef15e2be3e6ba2e15f2f167179689f2a6a72bc6688544d342bd0e4a99aa515d9783cd0e2f3187bec29caf978f609e48cbd564bd3b17f174f8ab1567b17e379569da7e9a45c4fb4cab528909a6485572f0cd7dc5d66f7)
(br 128
(k 7 11 0xf743c87a36950c92fe3a1d65a3dc7da069391722e97bedef5b9aa24649270f6a925a89aa830d7e2755597c3e6b311a65f87ba4ec94aacc8792d29d5621e29d177bcd43ecb5923dc52def3515e3999a7bcb5f6a513e43d2f3fd163244ad354b6a650d5597c3d4e046b34bf25656234aba9c3d863262f15)
(br 134
(k 6 9 0x3fcef49c7dc0c24e81a9dde206d77d9ec2bd4e7787f88dcbdae57d6c81a9df6891868b94e45d2a46c27d2a5dc5df645ddeb3)
(br 140
(k 7 12 0x10f0714f8a52565ef71124292a3dd131f49552bfc13e8ebbe062244595ea57f8ff192458f72f24e97aadeea71358797678935818a52cdef1730c45e8a0bb8bd148b90653a965a3fd171564fbdc96a0652e1e1672f27dee5f20c52d3d3dd3e57897a2e9f2bcf7ad91713ef7599c445e063352f879eea71ee528af13ef759a566afb)
(k 6 10 0x2aaf70b37bb248abc45291f2071722e4fa5ef759bec53887a2a96a268b12f87a9c22aa7878a95f9a67d7f91725f0f22e6bc0c3361e43cbb8bcb5f731)))))
(br 102
(br 128
(k 7 10 0xeb49c939d6ff15e15f15538af29d52494c313aa74fc3c59861afe4e3adff0d21f03092c3d3e2fc1ed4e92b265e19282c6c4e92b0f61b1c12b1553846a5c64b1d52528950a592c644952a27d4ac91398d9257bc156717)
(br 74
(k 7 11 0x3dc75bfc7bb247ba0617ef764b9c25ceb5f92b578795980d3177bacc599563dd7eeb64bec59bc47b8599e475b25f63aca522eb378c94789170c98b93ef1598ff3c4bf75c3443d4e43d033dc7f9ee86a06eb55895a955e45c4ae3e8bbed0322e9788bafcab4fbdd6719)
(k 7 10 0x40c45cfb3dd6645c78b1d321d645c8bbc5769f1eea91e27d9eeb33ec9445c27dd6a72ac56e0a1954e3de4ab3488af20a9aacd3a2cd4b19054b9df622ef13ec64976ff4b91f28b172748bbed6647c27d665dc5c1329f5dbfdd70d)))
(br 82
(k 6 9 0x22d2b2b3bc808404da27e2ef782acc3c64a27ae73c52a32422e5ae780839e9a4685b1bce79ea5421e7b1be5e44d2b738f746c9d8bc060ac7)
(br 78
(k 6 8 0xc9166e7808a7778255ce80ace0ac71ce7d8b3788c71192562eeb2bc738e725e3e46ceb3c4978bace0ac3)
(k 7 10 0xeb2c98e1d659225770d22e4bc5361e7fcad175dc0446cb29288d809170f72510e498f7016387b31ca714d369ee4b92175aac8fa2e6391f2ba5749f9ec5c1b67aaecbdeeb3648f1132e72364b895bc50159880c9cff75afc06793aad2e31c42d8ef11de788ab42ccf271f67788bcd5e31b59b261a95))))))
(br 76
(br 98
(br 89
(k 7 11 0x2ec971164b89f0ce4350f2f237175dafc0bf1126764aee4245d2b1772114d4f4ce4853b338288b2429d07b4593a26f05254ce6f0be19c9d37cbc414953383dc153a9f81b9c8e848cf4738975fc74ca25e5fce49113a9f8288ea2c90a5d92f71564852713a26f214bccf03738f721aaaa2caaa5c84aed7e1ee81a2c4257ebb0ba3ea5d92ef)
(br 85
(k 7 12 0x10f4344cd2e5da1f211ae4b8485ce6ba2c9f5d92187bec25e1a1fc7387133aec23642974fbfc4e9312690523aa6a25231238993e9790bdc1373392e9f7f898a7dee16b3fa0c45aec3da2a4b99c0f72ba6a624de2a9f73c0c1edee4e93739d2743cf73f90f39c52bdd1627ce7212bf5d846c85133dd2eef)
(k 6 11 0x12e73a060a39e06638e7325de19a97097435fe21a21e42977d91577a349790e25c3ea2642c9115848977d9331135126b097fafc08d358fb3717e2a2427d4b83385f4ba9b212350d44c153ebb)))
(br 102
(k 7 11 0x11721e3dd4ec70f10eae7578af31d4f0d082aa475a7d4e1ce4354e9f5d8eb1ee4add69887fbae1a9f0f792a62a95f9f43dd56246f75f90317e63a0c2be2a9f738af7d9e23fcf711f7bb1d9215efb07dcad5ef10a71d6bf7db264a2bc4ad5ef10ab29d2b1fe9f5fbae1a95)
(br 134
(k 7 12 0x80afc35ce72be023c44acd778a03232024064659b9d8e40451dde21d2746e03230673d90145acc93845a3683a3a5649d1b80bad7e1fe46dce22c63c6e46a910345aac8d899bc50307b36c6c3d92151616485ce7963846de281b5c78afc8da06ef206e745acd929514e2bc49ceb8ba9c8da4ee761882a9c7390182acd8e9d)
(k 7 12 0x202e7598e72247f9de52c40da62ccf32f4f5ce7d5d864c04202b364a558ea51862ccd76382cdae5fc6c8b8a959bdc0f6f759b1d922fcc71d6c91ae35d665d8aecbc369ece763a964a0f76197e9527c13aa739d865d88d5fcac2747ba55522a48d5f82a4faa55dc5c2fe367b95e39cf72bd4a1ee9f2bd3ab31ae07a46c73abd2f36a5457a5e9d59b1e0305))))
(br 61
(br 98
(br 85
(k 7 12 0x10efb0b94fbfc0595fcac9f45b9c4b9fe25a64c25df2710d6b899c15ce27dfe425debb21277895a5efb29e8b73c0c7d8d7618c927cd744d1619cc90ce295921f75b22daebd0adbee5e9d8851615363e8ca76669f9a84163e10664c7df627e4b4d2761af2f9286bcbdf65552d89d6c9ec8e421bc8b4249da5efb8192f49432626938c99dc25def7)
(br 89
(k 7 10 0xbb22e8fb1c2449f7887f1f69f0b69564bdc489764f84ac9cf764bbc3bd767b8789de1fe2f1b2aa78c9caa9e2c70c927d551ebdd2abf091639172957607d5da249512f81a44ce09f96a06917b903103a7a5f05192f7206ef0de5f92240d92954587799c9111f7ba7d3ae7)
(k 7 11 0x4158e9d12e3c58e3c4818c97bbed7a1f71b31c09539cee9af75f88bc14c91fe9723e1c62e25b3345d097f896c5ddebf1e20b9a7c84cd8182e65b337f9250fa890fab982b9d769f0fe4592e2447888b2760ab963824a89cb60a66c5c10f3d50e2e1733d0be41b3606e71ce8192d12da88839ec162eff1e27392f64bbd76a5)))
(br 94
(br 123
(br 146
(k 6 9 0x45eb675a9c5992f35c8bc3d4e166794fbec4bd3625e9b59844baca2967171133b4fb4caa91d1f70153887aaa895483caaa96ced3ebf07dcbe026ba1e4f92f35c9f908aaceddeab)
(br 128
(k 7 11 0xfb14e5fc8c8c992a502745fa154f3baac747d8bf2aca7328b329cfb1deab52cb44f9664bd0f4ed4e24e2ce675f267190cb2d43d562cc44a7da61124a90aa72a499a7cb35f84fccd1713ead96675cbdf735)
(k 7 12 0xd7244cd48cfb12f48ce61663ecbcfb17e29d8f2366b24558a791bc44f54a25f2daa84cd4e7dd4c29ea677c8c4aa3ec32724fc5e8a0894f9668b25e1034beb6892553efb0894fc5c0aa9f9989f8b8b32eefb0851553e1cd935b97a9c43d4e59b0e6b19)))
(br 119
(k 7 10 0x42952bf2ec1524fafdd62fe1e2fc2465a3caae4e2fc43d2d64a958f2505493f1b43d7f1722648d8e17f1d0f24eb24bb1924392a5fc064e23a256032324e80afc91a4ef17589aa542d9d691a2ebf8792744c8ccec78cbe06a7)
(br 125
(k 7 10 0x929679aa1c81843a25a71704aa7dd61214bd0a5359b250a9bae4266a5f3587a9c64a022a49f8d9a619280aac43a7dd625464c963e27cd38b8a195399c94459522a77745d3e3ad4f3587afc1cd3e25e9f698a505594a85a1c9429c45aaca542cd61e1168ba7e06d7)
(br 120
(k 5 8 0x86c5c8fa1e4cd0fab90d2a495938b38bafc868a54a89b27c4fa9572c709a93e5dc362e4661ea7)
(k 7 13 0x14f0f0ab43a2e46496a6a8a88d4952d26335438429652a235254b59b0f53866c3c286958789f2549b12aa797b24d363840d4e8d2ac8da06c934c5585d90aa726aab439254d52b0f6b91b08b758c322cd78795193aac9292761a2e55d1745aa446e5e49533879198ba7c759554b64e1d7354b4b5cc55587a9d7f01)))))
(br 102
(br 89
(k 6 10 0x176f10de255e29f15246c8dc5c78c9d2abf05292b2f6497e255e2c705f9c44d65e4fa74a58ca4a45c5593a5494b2f27c54afe023ecbf13e48e7af107980c952af7)
(br 95
(k 7 11 0x458929f53e911ee22ceba18eb3ddf6869011174d5ef191d6f121e234fb809c4435fe43df67bb243dceb9e90f32478cae864adf649ceb869e54e950ca41531494fa3ad0d24af725664a1afb4a8459d48d2a28b92e4599427aa6cad1a4ad928693b2a3337da5602a9)
(k 7 10 0x40443cc980a548790d739ee18f0f21ef71357b9cefb4ab0c24a9710d4392eff26af71eec34aaacbb13a404fb20686bfcf74a83de0264892bed0187a547da02405ee4061ea96188ba06a55d878a4692a3298bdc82a1a52952095d361e43e46c94ac058ea7)))
(br 82
(br 130
(k 7 13 0xa940c4bd19405eeb312e2cdce1671b34c9ec0daeb91ce29d3e29ca697253b9cd7958e75987fc646b93d5393d3eae60621f2524a8908dace7b010fa25c9fb181aea2a865945a342c93d549f50e1bc7959ae62ebb00de969665eb380839e9a3dce79eacd2a29a4ec3d17166535ae92a3ef129e999332574f37b9d72c7)
(k 6 9 0x9ea5503202b32021a6929f496c065e29cd70b2e71f67abb25e4f52a39c46e7ac925f2d80b1c194255168d11a79878ff3be5a0d781a2eff698368fa96cbde2b9))
(br 78
(k 7 11 0x953bce709593a9c758ab2cc4ac6dcec3073a5ec329cb3809dec707592e95225fe2027da3e957b9034354e1ee73a5422ef71ee87b9e02a920273acc2a480acdee2a61ea7618435869521aa70e239d2a1532f80acd8e39c738a92561ec30d64ce3e59b1d7305)
(br 74
(br 134
(k 7 10 0x12b8db9c47ea23c64e49c3fea2eb0fb619cf1b958a891745ccd2728aa6c6e02bf0c3739e22370539e02c707fa2d270e7a6c6d7e0e78db0d8e1ff3340d27538ff25d2708b3be9b03558f117e63ccc39c53b1e5f030f3271f678a4e779ae63c6d66c9)
(k 7 10 0x43c9590f80b9c41890a2f0f9292f1671780bdc11b959667a23495d34fb2ce02bf0f70c395b9cb22cc41bde4a29ac3554b380b1c405ee5f855602c3638c70d7638c75497443cf7549f54e2568197421c977f93d7b9ae6d5591f35cc72468fa5e47caecbe7af759b2443d1b7392b404eb43c43a2e7393f1b5f9030f159c6dae27cb31665d0c354a358eb9))
(k 7 9 0xc70ff2caec3e85da9c438c34ce9a832cafc8790f5f8bf39c97a1e7fa9d76891ce4cd4e1fe87a9d7639d2f1cf2b45c96a5e8da668ba1d7f0121e7f94e2668b8b83fd16ab1aea7818a76389712ba6b9c739fe87a9c808ff39e561cf2b55642bf23e9eb1d52b9)))))))
(br 98
(br 85
(k 7 11 0x3dc2edae24abd7b8f777c8c17b0f3385f88736c3d16425fe116e781843a2d0977c5427cbd212ef879095d87db9e062fc9793e5fb9c2670d7db5d16484555867393e1dc9f4ecd4778aac853f1d18697a3a4cd3726a8cc948c92192d6d3ebd7ba244a99a21cff7b90f21efb29a47d0f4591f4dd254fbdc4fbfe421336bbec7dbfe1a2e60650ca1c94a1c25de97)
(k 6 9 0x234bd78b1c7bb0c3de464b9869d192116c7789f6554f1234c956dee19cc722c7dc6c45bdd7e25c86beccd1f6545097fafd769f))
(br 94
(br 83
(br 117
(k 6 9 0x3bc203558ebdc1e5de17533d55fe2ab0127deebf20227cc347662286f792c3c27e8a7b82ee8a677f89f30c4995619d3e2ad872587bec9a820c6793bbc2669fa2c5e1af1)
(k 7 12 0x2fc5fbfc26c732ec8b97a6627c43cbe06fb21e2ad0f779f618f0d78861c944dc405572faac75ef2324e4bd35878ab43dde2ae062fc5fa7d2f1335fc35fe25e4f92f5dccc97c0c4be6227cc325e6792c3df606f4ce322ac33bee4a9f1265f827eb691a5f55232d755c75ee890790f27ba7c988f77d9e2464b9405572f9a827c45cbe1efb1564fbde4aa515512f8790f22d7f317f8bf1165fa36024bde315))
(br 79
(k 7 11 0x1f63ae1a669ee9b2aa2668da8aeb86afc0d32f886b4dd6873dd360fb92c3c92c547d8fb3de4aeb5f9c4698fb11597b4cf76b90f1e277c5477a1a4be4aeb5f9f4808fb0f2339eeab1433b8ab3390d8d9eebf75a542ac2cb252a3bc34e6a86bfc868eb2b675c3e4afb3c84ce028b26626719809f6d31f71b23646cd33b8ceeb5f80ab2fd874d1f75b8ccd43ada65f875c7d5645c4669aad9d7357dc95ee89)
(br 85
(k 7 9 0xb921a4a9732f42c80972474c34864af70f24bdeeef09508b9acbe1e4bc46ccdfe25f3312f30e6b0f7d9257bb5c61892987152261e1fe80c5443dae89459251868ea25ee494c311afb12a79101438ce8b11d92bddd6bf)
(k 7 9 0xf73bc699e2c71eec30809ef2363a7410efb6b8d721d762e48ac050d1a67bc958e43ceb3c4f761834cbe1f5d687172448d7858b9439868b5faa47b8f76b83ecbcef0fb4065ed75d81172f809ee891a678ae58ea5))))
(br 102
(k 7 11 0x7f84be32c34fbac1eec99aa1a974aaac27d8e73aec458a54f83ddd69f21e7b81e64b0f232f775a558648c972958ea71d6808919d70d1f64b87f9ee9f75a554e03de33354a88088b19e8e9586bad56bf)
(br 82
(k 6 9 0xc70819de793e94b4be021ce8b9f427c4f94d73c0cfb1925663a2f0182aec3bcf2788c71e43beba87468e7046a2d4e5dc5c4b8ff39d761654e6bc0c9791a0b34d73b1e0ab9)
(k 7 14 0x39cbf1d6c3027dee27e026dae86d15c8797f5327cc3a68c7224eb17e638bf758c344c343ad7623444a3675c357e63c05521064db0cab17e638c74d9175754e22ebf31cc318e9b2acaaa5680a9e2a156bf117998ff95a9dd631c5dc852e8d5cc1425d2a27d126384fa9c638ab738f13eceb53c358612e8b14ea912ec70f747d062a4958789763b0d729d))))))))
(br 76
(br 141
(br 102
(br 87
(k 5 7 0xc73bc829e30d20a869237794aa120a456629289aa4af14161a8912392a122730b8a8fb3c61a95)
(br 95
(k 7 12 0x24a21f2543512f10c58491586bbc1871739d160389ec5f8ba2cef1ee9f62925425154aad4254fb4161aa91ee315de26aef84827e16ef8a9351163ad3e63d260a1164abec3686716cf6ef10e4fbae1aa1)
(k 7 11 0x21a3148f2556a25552e71e27ba7c5088bc951222c22cdf0d0a4a7aa122b0d37c0c8a9054554262886c0c869030544a7dce21f170894566e2262e9f11550a1a24a8aa24c54fb9ddebb23a8684faee2a21aa911514309435cebb779ee162549f50d0da52a8452b160ac7)))
(br 98
(br 89
(k 7 10 0x5db1cfb11d778ef23af74fad45d90513f1d7b93d2131d10f0d77b240eb1ec76923ae1a4f433c756a0c98698464c551649c6710d77a458e41482c5c49e1a7ac8c51cbe3e6769f21a26b177a94721b237ca1d76bf)
(br 93
(k 7 10 0x8ba2c45be48b852c5df643502d710d22e86a060a13d409fe062465290d409fc40afdf2e713743c8f2fe2e205150bf4094af9435ceef1f240c5f94af907d52c15cec71de27aa11f2b53262e22b03434f9738c94384d2d48d39cc98288aa1aef3ec3dbd425850a061a46be57e9f)
(k 7 10 0x7d9ce7b4f88289d06747c75f2e707b45b5c8a8f77ca7d86b507b24cfe0ce6488b92c9a3251b154584f9df1d1864393f0d428ef10b30d06f922b3d21282923909f28aa3424df23bca5be5021cef91d63da148b9cf154588aa2c42a2a674fc756abf)))
(br 122
(br 95
(br 89
(k 6 10 0x105455926d0f12a60a416033d08ba2d922bc8b6bc343d9474f976415ae22f6b20b4748c405865d13e618f64d9e88b9ae2ee4e6f1af4b8ead44f5614e5220f69135c3db25520f72324b173bd767d)
(br 124
(k 6 8 0x11536a844fc341fd42535527d11622d6257822e8b475494748c5493ea4a63175da344068a9893751c8322a9f2ee9a4543d9272722e4faee3ab5)
(br 61
(k 6 9 0x214bb4343f90a5dbbc428d74a88523516b125e35e46414d723442902a4c746baee2eb506f2850a45d6a07daca6a43c5d769f12aa6891992958690f1772327e77b251a43497a2e91cf477d34faa9)
(k 7 11 0x42d232470d12a325531707d88586a2d623bd6a53461cf422d0e22d865dc3552214b51175aa2c61976a927e620fa9f24685bbd171930d8a97c0933f91545977171161fd26ef50923085455165dc5c47526ef5a848cd65da1c3b90ec3548c94d4454cec334c8b26aa384b26e539daed3e6d))))
(br 97
(k 7 10 0x3c5050b3338fe5dbec4392a2ce0ac909b28495369130f16a7d8bb8288921a9587abc2a4af27e422a47f27e2e32480abc7da7d66f7091c844293178c5d6a2d5764d46d29a32c8d521165f1e25487939c8d66d7)
(k 7 13 0x909b4255f242d664fabc40d3625e7b5992110136a544fcf659c153ed70254da9f6b840d494d65e8f9174793ef722e8593e48d0eef0f62f92f43885a2c85b4cde0fa4753d36b4d3ed759b2410159b5e4621e8f08f9e9050f6b52951654966d78b937043a261f470f24689e9346d2cd6a4149bcf5424f4449670564c5d3ebb)))
(br 134
(br 74
(k 7 11 0x43916ef35c6495e24685a5ec9415661530f2069392154b25de1b4af07b82992a973b1c152fb6b98e43cfb579233e43f90f829f2a91473aabdcec324e779162cc21cf67f26a404c98aa2c6189f3da15421e28b1f624c879ae7b9f8d79192775a156239cb328e939cec324d5e1f23264648d061e2d7325668710f9a875c3e4621d2731d927b06b992877d9477c9233254b80b0c20e8e6b87b64b9d52bf)
(k 7 9 0xa90c735e46c306f3d84db9c52543477c91739d1235e46bb0a14288344c41a9265405522247b27620c87a3be4439af235dafc2bc20305478f941506a9206b363839cf141512af0fb414f147ac478acd869d))
(br 130
(br 128
(k 7 10 0x648c96188f09ab32357717176af09d1671716af961bdc6193f29452a057627c6f0e65dcbc2ecdf171773f59b5c18515379522bc45acca99e8c348c7cc7417717176b39e9bd6a4ad1d428429769f22a21c9f5dc5c21d175dbe4a946afc8a95e23d5222a34d533d59925504284ef4d0d753e461ee2e2cc37aeca997cf54a2a46995234ca99eacd3ac7)
(br 146
(k 7 10 0x1cebb1f2c70bf8b86b9ec36bad3e45cbf3dc3bb5d66b517e63895afc87b1c739ae35d86638852a57e771865f8c32fdae35d92fba688b8d76189f35dcf3f17e639af23294639923dd174f89da46f16bace7a95)
(br 158
(k 7 10 0xc714748cdabb0f630c6b826e7f4973aecda13e5dafcd759ad407f63b9d76a50a9246b36384be727b39d7e30c23d52c716a4552354afd060ce69afcc331d3e31c48cf13dafc91b0c5f9e2b36b83f88730d52bf17e27d6a0f64facde2d731c6397e6184fcac97a467b59bdd9295)
(k 7 12 0xc72ecb52142fce735df66d17e2fcef1d1036397e47451d3e891ec1bdcea3be5235da3451e7e7ca46152599cebf1cec71066b992c30e74e57e39d39638c331c9cafd3e30cbf23ec7878bf07b5f986fb6b8fb649b42a57e2a58663a369a95))))
(br 90
(br 146
(k 7 10 0x8b8b37784f967176bcf4f71ae598ef3e63abf05da3c3f97645afe2e1cebf7791d1366b9470eb9ad6cd75f9b53e3bcd720248d177d94d85afcf7599c435d1748df61df2318627c699bd671780864bbcf724673bec958bf4fbe69a95)
(k 7 11 0x2073d06d12a8d9e95e45dde48c61c5c8ba468d5fc043de6a34c78afdf240c77ac46b9df1316d3acb37786d17493976657cafc49d7ef7a482edcf033de7a4f4af02ce6f2f5dbbc2cd86f713e5da061233c8bb3d59b5c2ed158b86f24d237782e8aa38cf5662469ba96657cafe031d))
(k 4 7 0x3bc9eb9d76176e7284c913d9193d64c058f15)))))))
(br 146
(br 102
(br 123
(k 6 10 0x18a7922e27d8ab527e31e4648cef27d6b090a5639237787d246ef09b1ed123eb1c528ab9fa4695878bf07b6393e4a9f6a78bbc41c57e538bf548bf15e890f655b153e13f48cf67d3158f05)
(br 125
(k 6 9 0xc95fcbce70c9848eb0ceab29c4be7e42e56af87a54a908f5d97e53c5c2acbb738c943ca91929553833a54eb20a64aa44b9d6325523246748ceb4aa9d7e48c73895a046d97a46bb43d5f0d)
(br 120
(k 7 12 0x368aabb44a7c459d628227c8b90a25771727e29e464fcaf38b1c29caf779312bd8e13e4858ea707b6393ebb08119d8e4fabd124fc3cd4cb10673bcc7228b5a8f3f90a9cfa13f3d92f75afc758eb48cceab25e7394352a46af4ac3c958c92a8a9a764be8f053e9621d69555845d2318d8e3253e551c491897a46c727e4fe1e759de0a7d07f31e7e919d695538b0a628925c4ac8d5f0d)
(k 7 10 0xbb0895dc5c5da1e85a2e4fd029f090cfe1f0d15e52b1c538a717644a7e1e27ea921e9f26aa1a8e51e7f0d5fbac2d5d663843d1239d434ac555e14e27d7e73a1e7901567e7b5390f4fd76c98683d92ebf17e2edce790bb739154a89762ad45d92e52b2612ef))))
(br 98
(br 134
(k 7 12 0x5f954fb0e745df687c143e487bad7e3edae7391d2ed0f778bb24e49d764bbbd9239c39eba8b17e6b9cebb25e0aab1de28e8e976ef216eb5f82c2a3ab3274bd76ef739f6176e70875dafc998e7a590948485d2d2e5d873d2e4eef6484bd76e731d333ae0ab3)
(br 142
(k 7 12 0xc70814f98f3f2cc5fbac87875afe12ef102619de1ec974f93512e1ed7e2934175bbd562d52305d122338e64ba463da48791cc9711e5f93e55a5e77aec1566f70792728487925def05599131ae7389c935ef0555889bbce707b75a4ebf0a5d26562bb233dbdd6af9)
(k 7 10 0x6bc2d0f1ee3e62ab53245a875a2c975598e598f91ceb331d7705097559f67b852956f731c7bace0a414e703cc5d055dacdf33d0c71f69f3bd760793dd2ef91f64ed0b48d7e64c241ce736388bafcc739d762423d2168b9ef5d4bc15667d)))
(br 90
(br 142
(k 7 10 0xbf25c5fbe43acbb479351b49fa057e3ac2ad1ebb2861de62bf7796639cb31ee8f0f780a124064ebf7c9944fceb21ebb47878a933f1ee87cc57e2fc98bdc3ad0f3dd1e1ee75cd45d92d7e6d4f843d1ebb26242d09a1afdde424a592797895d2d275fc0445e723ae93051475154b80a12a4bdd6671)
(br 158
(k 7 10 0x9f73c145f8e784a2efb0b3959091664d54736c153ef70d71aee78293f2cc739af0545df61a72b0b382a129f13f48cb382b5dee9511f256f7828bf176ef89927186f7090cfc9a27ebf23cdabb8bbd40d79ac25f607b91acdee1774322ab37786197f2717e1b51e1c566bb0bf27d66d317e1ed2734c9183d8ee4f936b6c359bde2f01)
(br 166
(k 7 10 0x22a49e163bc7b97ea9879347786bc150b598c31a69f2ecd70e735e0a7bacc25885b5d66778811164b4fafcda710e717ef745493c2e5630d1517e61bae1e2cdae166ef39d922bc49e16bf07dbad7e39c21612f769a7c4f89f7b8f7738af23c9f6187b13f1f23c84a42fb5fc3c43c7dc860a29693a46f7242fb84b5cda95)
(k 7 10 0x17e3dd666bc1442d1e5988f2ccd78289b30dee4d52312c2987badacc59b5d7f011ee7790f34c4bdde43e2ebb479053dd6627d171eeb36b8af24ec30d74588b2ccf621f354f92d7e712023393e698af27c5793ed31264fafe8627cd3202c34790b2169f1ee3dce76990b45c8bbdc3dc9d7f015991742c4d61f3f0c31edee0f70169c8dae95))))
(br 82
(k 7 9 0x2a445bbc8288b34e7a3eacc4556697a0a20ad739c82accda39cef14e59c5c6b9de8bbd67a1ceb30f16b8b373c5c73bbcfabb1f280a262247d4382bd662cd93014a859934599b447cd710b39accba47c3de02b31ee78b5cda9507b9f9ee0ae9b23da61cc790f23c5ae6d5992f1ece75d9f60ac7)
(br 122
(k 7 10 0xd72bc27e7d54c3c598329b445de2829f552f709f20ab31e282887b5e46a93eaec5263a5493927c49e2ed74045d10111f0f82947789b52a21459aec45de24853982aa4fabf089bbd565484d5f87d88b559665d4a84bc5cef13ebb1a627c4bb0c979ee7ea92168baccfac9)
(br 134
(br 100
(k 6 8 0x939ec49df6c3073619e277b1c6baac879018a89fafcef07d9fb1cf6a90ef35ce7458731e2791de4b0e63cc9d8eb3)
(k 7 13 0x2bd5675c3d050a98795efb15ee710527ef1458f91b55e22a1473baac7b9f86791c3c404f9328f94d5e24147cbc4ba8b0f99a843accf9a387722c8791abc43d2761a76859279a887a1e460af559867729ca1aae87a3bad52bf0bf8792342c2c6470f779ce43ce78284984ec96b13dcfd1505fc5daeb309fa8ab13b83da56b1a8c8de2c7))
(k 7 11 0x3dc8b2bc20deea915e4fd234284fbdcd31667da2caf3694707b7b9d7231f67c9d621d665d1237b875a38f79594323d1f878fb0f73dace026d54afc3e827f23549f4f647c4986f3db5c5f91e8faa4da4043d8f416c2da165d548f35d0f74249fbc6563de7213f3dbc5ae1ecd3809b566c707b638d30f6c75388b34d560219f552bf7583c5aed322eeb11778b1d66c9)))))))
(br 134
(br 87
(k 7 13 0x3e444bfc53c8ca38404eea129e46c31f291b1c80a1e2a4bb9083baac26a2a8b7aafc2054e27d1220ae7598e763a74455fe4050e739ae1e290a2a7724e8ac04919f221eaaa47018a99c1de46d7558875988aa46f163829e1ef513e93a1efb13349e4648e2b0161a542551508baa97e5092182a25fe5549091636aec98c3df62544a89553a25e2cd)
(br 93
(br 98
(k 6 9 0x167211662ce922fc0c338f2242a4b9e7e19d3eff0c7919275f88d5a459c9dcef9033a7c6ba2d1249df210ee712143afd66fb24e5f8a6c548b1ec5faac1bc733cacdceef)
(k 7 8 0x224f91f26f226539127cd1c9093f484f644bfc44c45a1d7e6b98e53c8c5389fc843bd7f150e78acc4fa4d49fd2442cc49a8ff3bd0a7b1df155093556478cc478a468a99c3799231d4e0aaa714264bfd3f3f1e25f86d1543ecaac950a2d12cd))
(br 99
(k 7 10 0xf11f277a031512a5f91e2fc4057e64a54f61941ec654ab2536a904abc5167c9052fc13e43c966bcfd2af13dac43c586254cd1e5360b64fcdef12fc19b3578c3c4052a3c59a4ec8c6692a80a06255dec93da9c3260612790b25de22c458cec94147924e8ad560240c93b9d3a0f2ef1de1e606e724281c158ab3)
(br 95
(br 69
(k 7 9 0x3bc27cbe649aefb0c33ba2e3bd01325cf150a16692b32455b5d2af112a1923fdae953be423bc91bfc33923439aefba488552ca94548aa36033309a329423d515152652851a3ed8a4d478c84a4a022a5ff2310a1ed534d2027fc552b0f)
(k 7 12 0x3347fa154e1027fa1478b36d67b10a3b8669dcbe194a11348d2547fb34f63d4a4a429536aac2acc319a7b9fbec548a93ed0e07d5492a7b538428f2951e2cd5596c2ae7eb1a3a286021f6a71ec3bd8aab6483ed4ec3090cfc9fd254d4a9ec9394e17c7918b3f3baae1e7f))
(k 7 13 0xe72469fa9c27c3dcfd03338d7458d71e29385f81a9d3a12aff12aa766829e06206e745a5566c91ce10364bbce735d160bf0f35c8787f9ed1581b9cce1163243c8de6499e06e759b1473a663ecd71f6202ab3fb9e4e153011522a516d727c3d62a3d4cd3381f5521524fbd4fb4299a6719a3d4fb4a9fe7e1ec811129f4ea9e1ec3)))))
(br 122
(br 95
(k 7 12 0x7b27e98a2a9f0da2347d3daa40a79f9f5525b156918779ed922549faa61e7f1054064622f014756645e2a242fb22b0b11a9ea3b1308d4fa0264a3b170f18bb5e7e2628a86b89a853dc749092145e2a8d042c5d421dcd745d6a6d87a2c468da1b48a8ff90a3552217270b52028d7fc55f23ec93c2d66af0d7459154f84850e4f9b4899ed5223b2723a4fc55f24548ac2d66d3)
(br 97
(k 7 10 0xd70875488d2931d5342356a54cc5160fa3fa54469314eaa54e0ce53cfc859f69594f310a10dab54092b64c553f0f22a27c8aa544aaa61eaf11d13f9c94959c8c3ee7e598ab35d1d91c860a2a454a8691a6321878f13250f21e64bee2ef7)
(k 7 12 0x26cb31667fa3c3e449e16b333abc454e29b9154a91f13659c851d7ba7c5486d4764242d66d713e3dc459ee9f10f45b5c40e628a9f26755827c675abbc17c338e74982bdd66c507b91569ad53e5388fbdd15206779741532b7b92b6b83de9b0f4553e53606779b4202f729e0640ddf1d55877c9c539df0334c9c84da4a3e09f9ebee2e4c48bd25018ebdd66c9)))
(br 98
(br 130
(br 93
(k 7 10 0x31ce745c7ca436d22f613ec73a069a9f22dafb9097c378e64753d2a8f926639e06b33acce22e8122e9f22e73accc79f87da7a5d234cd10373c7517490878b86f2fd6612133c553e2cd8f371f28b8bf4598f13)
(k 7 11 0x1d68b27d86b51d663819c9f7cc5475b341762a4fceb66ad516bf0f775903454f93acce13933bdc1fe67739ef0327cfe0ce9c8778a8eb66afc339d6f722a7cb9c9088ebddf2d745aac4fceb5f88aa448a99c5849b1366f33c0dce2441ce55c76068b2428e8e72ae06671212a31d3c91d48592737b91d0e33d2067926e959bc45afd8eb3))
(br 138
(k 7 11 0x48bac5fb1c2adde6381e4ce64acc204ceab27a19e6e17ddebb73c0c13e7f0cd32606207374f99d5617e4848173bbc3bcb1cdcce9f5dbfc22d7e63808b2edadceb31ceab18e5055575afcce2d4bf4f819ddeb548c3f90e5b47fbbccee716a5a53548e3a48c50a825d9e88746afd76f9)
(k 6 10 0x1174842fe273518e559662ec18e45accbb73c5df209b17cef73aec3bd920bb493bca49de6f1dec973acc3adde7b88173aae071d)))
(br 102
(k 7 11 0x45440d4e26aa73dc73993038e873c0e2a890c940e2a952aa4f5ee0f764aaca48e777aec4d5763da9e062048fa4689cd443cf74fe2e2958e4fe0643d0345dd74982855976ff18e18f1313f3729d77030aaa2d7e39d555dbbe2aa1)
(br 130
(br 128
(k 7 11 0x1d6878a97baac45d1d7bacc3dceb455924ae46246f745487d347bad4549669d9ab0c8a8a906d47cae1e0ff8aabe7a48c57c551d5a875a15150af99a1e75aa51abf29a14f179e8d739d1717e7391739e2b3d5a89f11e27f153eaa439c509be2e91be51abb095d15668987b4ce465862a45523a688ad343da262ccbb8b93f2be2b3d5288f0f6a70f237acd3ac7)
(br 158
(k 7 11 0x1477c8d791b1c8aa464fd23a48b19bd4748df2bb19235ce71cec718e538c739cff175da944f88b2bd7e27c6bc4c4593e1ed664d5dad444d233ed2b5f82c5164d9b4b32467b638c73dcf140d1712b9a9ff154f91f48c31e46f76b8ff45cc74549f98ef106d54839accab0fe1ed4e7faa646186b38bbdd9295)
(k 7 11 0x23d43192192f795acc90b5c7f9f2aea349c9338f82bcc3358649b51e5ddaf2b878c323e7dafcc735c758da1b5f6c990d340febf2ecc73e90331c639135dbe51a18f0f11f99a06879239c8eb48c879d67bcad13ae9b463881be4ff5da347ba0613f759ef6d5ac7692a1)))
(br 138
(k 7 13 0x4f49ec0480acc7787f8e7779f66219250d360239c7ca845794e0f29b2cc7d0da2a86f3c8baa173c067abb0699f6623e67a2bc7d5041b45d4595ea108b9eb2602c71a68194d10398c7413ebb7fcf54230cc91c49b2fc598e761857d378ba7c59bbc59936e75d8b191717e7ebb22e73a2d7e57cf47784d966bb7395e4d49eaab235fc7602b5)
(k 6 8 0x1313dc5d9a617669a7ebf89be439d7669c0c5595e40d27206a5bdd6649c59bdceb618a126eef1f24d966e735d7616691aeca5bac7c9663dc9d7f01)))))))))
(br 141
(br 66
(br 95
(br 79
(br 117
(k 6 8 0x19a86a043ee5ec9212868cd4350264d5c8e895828f14145a97afb928bd808772769a8fb3c9cc8b86d1c43e3a23e0af7)
(br 138
(k 6 9 0x53cc345e162f49586bc47398a45c8bcd61a22e16ef18677a2e4bd3b45e1af51026490d2f4931595eb262e45e7701)
(k 7 11 0xf540676bb24c42e9e6b9868b23a668953154f86833bc4f540676204c96b887202c735c82a1ae70c93e9848690e34dae7713f6b8c5435cefba69ec2ed9a404fb5e87da02bd649013ed268921a929862f5f61f50d0f6a1202b533435df680af4de1ea474fab51f680af4789eac5498c533485a02bd3ed9331)))
(br 84
(k 7 10 0x4549289518725404b9a68b94051b0511a07d649ec3ea1c9fb0e9af522a9283dc9602bd0fa3edce077979012ee2e73a2cf64948a9353d9d643c46c04bb91a2c97a0aa38bb919f50e2848aa4675a5491a0c3b9ce6ba2d870d)
(br 80
(k 7 11 0x11a4788d45b9c31c95478435d68d459bc77886cbc773dcd72266bb9c0bcf5399af17459ec3ad2a20a475eb170e733c3516c320a4590d3bc4aa1a7790e2a474d723a66c049514d48d2a4d52326a91c3c91c05170d116ef3d92751c84bbdd687)
(k 6 9 0x28f051de7d86ba1e7b7a8872467b27e1ee563ecd7369be0b4d0fb8c8fb92af47d8fb82a7e43cd79194749c8775c344a841a560a2548eb1dea3d443e469fa561a3c4f73ec254c73dc357a93))))
(br 99
(br 97
(k 6 10 0x12aa92843ea3eb91728c99a152509732382bdc4ea0a41542f907b588a693ab90953dac49a91aa98784a926b12e449aa60a13187a0a6d2249aa6ef950843d05a6aa592f5)
(br 146
(k 6 8 0x2f4648c93dcf95ea7c7c90f7a8d70f691a544a91e9382ac45e8f56985313e7d829052f592a91ea34ce78c813647af59b01648cd23c34d527c9f43eae60aa5)
(br 139
(k 6 12 0x454f718a2a4b186be48ea1a324a166c0426aa90f6b12961e64bd4049ac4a97c94af54051e2c52a2948699abb21aa4a354213a7b2957305)
(k 7 11 0x10f17305058c35f22e603230f93d53e87886be4f569897a3af5648f923a8ac064614291a1c52a7c7aac4b9829f4285160faa51929b10d778a526e03233d8c9143153e47ca0a8c905808a120b4d7aa94435f245454c35de4551d1430d80c8d0e3e45cc15ce11d4be1ef53e43265e8ec04548809f54a1ed2a2955113b5d9bc5d94a8d50c153f33))))
(br 97
(br 107
(k 6 9 0x116b52a48990e58c3427cc52f64a12aa912ab186bec3166a8e891c657af70a14594d246b11494eae50d4a93f050950da8aa7d6a5888d4556d13587a2b4d21e162837892f48d357dc3552f5)
(br 115
(k 6 8 0x8b2a426d72bd15258c342f66a9283faa450aee1afb0bd17a4eb16424962ef70772c61a27f0f4a94d4d44aa7e44c3553050b19289d11ea1628a90834a89519c8b47ac61af9)
(k 7 11 0xcd16a508b52866a1eab549c1424cc982a0c2d4bb7a8bd7ccdc5b5ea24cc9828bb869254357afb2624485ec9443c35f619250c14954c4897a8669054aad44aaf5d70f0f54750545d723244a9425cc15523c5195e8a17c8b50b94960a535eaa93f8f5105759f2b524a8caf53ef7)))
(br 93
(br 79
(k 7 11 0x10d21b0121a9aa42f5007750c756b011ea80a133b9bbbc3d5f64941bdf2f54060a41515648bd19252c1440592cd448c96290d21ab11ea868fb2693b80c1423aa2cde02cd50c5c7da324164a3361a21a92af5052064960acd4488ca6f05206435decd50881b358ae7)
(k 6 9 0x508a12c4a5878a564c5c20a58c5d4210ef55485ec048bc142362ef552b5c8683156a8d2f4874d88190d7d9f2c521a8190977b34469730550840c84bbe32cd1423ec543e973051de7cc954ae7))
(k 7 13 0x25592b512f19287809ee1ed2321ae77daf41f6953dc7dc169a3d5013de3a454f7629173dc5a915495930121a27e7bc666afb5ea7c3ed7a1318191d495f2b57384be3a27ef5405171f238b9c92a027ab5e0a24a7d285620ee7388abd5af4d4aad48c88386a4a1c43e64a7d43962454739594d62f0d1f639df3254aaf53ed3)))))
(br 97
(br 90
(k 7 12 0x14710597a020b32f6032fab880acc39be68ebf0f11d6cd4f8fb3d68f0f14d7c901598fb17a205670129262a024abe55f270f5193019787d2353524c95a2ac982892bc50166892be464c150f3ec8a9059e8fb43e4aeb4a880ce4f10f54062a669e28b0714f9153e5424552a735fc5c879ea0e6957d82fe0a87bc45dbee7e3d5012029f202bd989013d62ad717a7d88aa560a4944eb14a6a3aa1255f2e7)
(br 78
(k 6 9 0x3c4f921a5e90d4f5161cc8293d2a2f5ae1ce4e60af963ac493851cc70d738e74a89abed011f673be57a3d44e60a73be58eaf1e245df6b3)
(br 94
(k 6 10 0x32891a092796c944fb1449cf286a2a9515ee721e122225169f0b33e68e12e4eaf5fc048c9158689f1f2af62bc42c43e64a4aa7ce627d7626b5712a92a032739d5efb)
(br 102
(k 6 10 0x24a8940410236c558e27c4f92a732028b12a86bad7ea12c44041cdf645e02955facc788b37d8b331e02af)
(k 7 12 0xc72c48b844d76c75088d58bd46391735cc79e88ab1dea2027d9b47f22c91868759f2733d445c54175170d21aaf5088b15e87a2e739ae73244578e6f50eb578bf43ce74590548c35629521e4690d1022ea2cbb5083ad2abf598bf43cf5059c9d0f86bc44351d5fbe422e1a829394ad1d1430d7cb9d5ec5)))))
(br 115
(br 95
(k 7 11 0x9298a912543892ab50b59a92a2129586a84a913e3354254a245e96a2d5ee435f7310954961a24c4252a27d6b350a12a67b1782c540db4d494a69525893f0d4a87dc34578734fc957a116a127d8a3149512a4fc956af9)
(k 7 14 0x22b054fb14929174953e27df6bd0954f89f294fa9289527a98c0c27e6227e4af95ab4c3e62e9290345d153e47cc954a10d4e97af92120fa8b19b2582a956220a86c5d52c709eb14cd528f95e8a5095498f1414c721eef3e54ac512a5890f4154acd08b7caf64a2951518e77b361222c495127c94b2b082a9656cd7d8bd21684bbc2f52a62be56aaf))
(br 139
(br 95
(br 84
(k 6 8 0x434f50f98693111a3ed85ea8305d3d8f943a544353d9fa2a10e3db34bd638f52d6c3010874a87d2c56a2029f668f71925a8cb0116a32be57b25)
(k 7 12 0x2f45e99a7517a66c0443a4482915202cda0a16c91154692a1f24891abb62826a694492af14059a1228a8e6f912a1cc64b364a8ac044abc57a1e28a99a6ba2c1f471258f540676bb24a4aa02495ea389cd6a9f1255e9313e56a35d312ccf97a9273c48289178acc86be52ab10c52c305ada2a315f22d43db34e2073368738ead427c815a93f8289cc1464d062acd809393c43db34f91414e60278c552aa1))
(br 99
(k 6 9 0x45506f51eaf9054c36022c446a4aa97ac3c15259b348aaf492a96022ec5291a494faa97ab246291a5089d295662cc2ed1af927a92a95623d49cc043ec955305)
(br 93
(k 7 11 0x10e64af4b5105469156688d3da84404f55a931315253d5e24052582880c159219af119a7ab247c9ea33602b51ea2d64a4ecc980c14de10d388cd92bc482c04f587838bd4b510d38a022d4c992af5f69f)
(k 7 10 0x1f61f516b53147daf41bd9a1ee80af47b8a541602415014fb356a14a9127c2449f6289f86af4489ee1bd3ecd7882d4e69f091928918283d926b580b35f610ea527a86a5409592d0602cd04aa4cb6335053d5f6f70cd7581cd7ab57da7d92b3))))
(br 133
(k 7 11 0x17ad3166405f2414a522c77c247c9de49cef49ad58a21af11de25602b55eabc13982bd6066498a494b55eb5c54916316123ad6a224435e27aacc4b5ea86a4af9a3862acc62be42564b0d1f2bd08ea4b015e8f549496a4b017c89359ad64e3d5aebf0c577854c16024561221a9517ec51f2bd19282a964ac7)
(br 151
(br 90
(k 6 10 0x4750f2ecc9405671f2818f940e03270bd80a1e19afb64bdc292fb4057ad720a32602878bb08126a40d5dd6bf3b8f540425afe8e7b85f9a70513139852c15a6fb405ae9f)
(br 125
(k 7 10 0xb31663dd357e9521a4a93a6b9762a43089ab5ce654a557f050710f65989f7ca557ef52320f6c9808b32a57e202b357b341663dc366a15f0d09f2be1b450f72fcd74fcd4e226b190bf3d8af59c352a2ccaf166950f996a9602bd)
(k 7 11 0x3c4c92fc5f92c6b880b258e5f9ec5d8274de3d5a61530517654c0592c71621e30d414f554afcf6324d340c78c3422d7e63c1464c053e7d17a4145fc059a41478c3cbf628d70c980b1c2f5aebf3d8cd3141a65fa1d524f8c752c54548f927e8e52c14fa17614b0163c144057612b0159b343c4f998a32464f94552a14b2d17f1580af4df41)))
(br 157
(k 7 13 0x2d4789a72520d3919a5ec745e8b566c04c912a5e8af2d5f240566bf0c9939092d55eef1925fbdc829923dcf9416823d4f73e49f9f305928ef84b1c24a4abe4ce779054945fa0aa0a1292be58e4945aa4a3e602bf7b8f540480d045e8a51f5532506da6a4a07b4a8a582c0c1ee7f0169ad5ae9f)
(br 73
(k 7 10 0xb31921925b5a8bd12582a02cd7dbdc7ba1e84880acc62a02f95aabc2bd121015aabd66212af0772ce027bad5f2bf202829f2414f923a2cca582c0682848a92c42f4cd579528919282acc2c60aa517a698a982be64ac7)
(k 7 11 0x34d6a5eb5c54b1cbf05f1c5257aaec3357e4957a3d46697a7d9eb255da241eb034041ead35ac15ae3d5011361bd170563a942fc5ebedeeb32024158a3edea424fb86a4a2fdee1ea62afcd3101a0a13051a682c958ef9)))))))))
(br 94
(br 123
(br 124
(k 5 7 0x294a72adcf130b65989f2a52d5f8b310a37a7c21496a7295cf17)
(br 128
(k 7 10 0x39c3ec2959a428daab9fcbc4f8b35a9a62155673842a96ab39e5e11950438ad67e59aae4f1d0ab27df614b3573857cac334f62946bac66d55cfe5f0f04fafc53bee7e18ee73ed4a2fc399165ab9c3999a0db275abed6717)
(k 7 11 0x156bf34c53a9a59b9c9f89f9dc9f92c44d1eb70f147558096858e8f635c9136aae7e0aba3b9d4a4bd1751c5592f3dd344d93e2243b9b5573f0962aceea5878b106d87a4eab0e62961e9f1272be56e70ab27d1227c668d749cdaab9f839cac39a4f475992b0b636cfd4b2f14e49d4719b6359c5df719)))
(br 125
(br 135
(k 7 11 0x22e43a7c45a2ea712685abc4b4e66991629c55abc53a15134d11790a5e2a4af5f8af668a9334f619aab1769f054b5caf5f8af66c04db3f0bb13ec9449523c8b19688b9947966822d4e4f97c511e50a085baa9c42a1c54afccd80cc4578af4392a2bd9aa5)
(k 7 11 0xe70d79f8a4aecaf86cbc2c52f6b9cf0b47cb19ae1f2a70de9f5dc5c2ecd31aeaf97835da65d95f2f8686babe160f9538b51bcc94faee2f2108baa57e39d662a296c5d4e156d70408f2c32ccf953c5d7610b54afda6073ace762065f0d040526b3296762cc55a965f191015994b4992f52c2d5f27))
(br 124
(k 7 11 0x52abc57bbc85b5c3c95e21a85994a596c9c5d95e14e791632d0794aabe4eb522e1af0b5784b62e85a7caf12da387b32aa58e4fc5aabc2bd4785cb64ebf03ca5b174f94a4555e2ac31d4b2d2be4ee709394aab6b8ab738c70772bc4b4faa9a394ad7152528bf5ac9e16d3)
(br 128
(k 7 12 0x1475fa5f0b18e5f84fa2c5d91741648a573c5c0f652a9cb36492f5a8432ecaf558b32aca5abdce176c90bf9fc64e78b8c72bd2f15e5aafe17271225790a1deafa587b2952a176b56689f116ab30c1929f45c5c98c2d7e2bc35cf655cfc8bc9c5497e4f9354fd365d84d5ae8b558ab579dc3269a35c9b9f89b22c10b751b48635d16ab52979117598ad4e5f0f)
(k 5 9 0x2ec1ec9f2ad76296a72ae4ec915ee71363d9764b485455570f22a59852b9cc96388ad2d5f0b)))))
(br 102
(br 125
(k 7 14 0x43abc55952eb095558b521a84a5566325520b2c056625ca555cec80cbc4d52ac357c9c82c7c52956549194142aca58c8a580cbd66f7152153a684b2be7e75aac29dd6c34a84fceb5595e9517e57956a997c3c25caf90a1ae7101409622a57e122b10973ad86952a54e2c57611693a44c92ec9397630ca575a9c52893338524bab11e2a5488a580bdd6717)
(br 123
(k 7 12 0xaf162c7025c1656b317e848b382a1e9f20a2a61e8982c49584acca0a9656ab20a425055797e639564fcec464a94ad5614ac710eb30c737a7c17535294408e24b2c6759dd66ab82840556a906d3ad569f14a0f2b13db1e1f2f14b8789f296562958ee71264f94a1ec972956210f3dac473a958e5f84994b192b62fe5616c9775c156717)
(br 128
(k 7 10 0x2bc9f5a9924ee4e97bbc528af4fd5251e1a27cc3638a9294558649ed8f3f13e578a95387b63cac5495e56547558a964c365f0f14a2ee4e0b34a952bf3268216a4aacca58ca0a18ea90d63dad4a52ee1f17)
(br 130
(k 6 12 0x5593f1f0ab3b8892953e0fab12958f0f01b4895dd6d3e538b14b856d3f6331c459773f5994b170a563863d6c63a961ee70a9055d5ca7a9a7e1e0c92d61e276bb37a7c295661bd3e54a9e2eeb)
(k 7 13 0x13f0f15ee7176276a5c9d66c926a8ea5e8b9170ab93a5e27e2f6547561488b33ad2f45c2ac9f9f8c927d6675cd52a1f451cca970fab35883da9cab16aeb156186a72add667156589e430c9f5a8931d6c353861a5d6218a9f0ee3ae6a9555cfc2d5024aabc5584b1ed8e2acc79f8e724d5ea587bc45a9921665dad4c99d93e43cb131c87abdcf09)))))
(br 98
(br 82
(k 5 8 0x105639eee720ac90892051636aac0f787bbcf955849905639df0f73887a5aef3e47cc1616af)
(br 90
(k 7 11 0x9743c59a2eeb13f8f86b93e5dcfceb8b89545c9f87bc4558af8589323aab27e12ef0b33c85999ceb4a87b39d1d4085992c610f659a053ef7059c5dee55849d5e932acf217647d0b579ee2ac85abe4e6d1ee7d0ab7bc7502f9)
(br 85
(k 7 10 0x2121d64b7bbbcf91de7ca144161e4f99249d1f43cef5d8f142c347b966102f177897bc505868eb3dca0bbe3a43ceb08b86bbd921e30d0f186bbd765d09ac3cef226f90eb87c15766d10f3c4ef21eeb1d6f72e8af3dceb0e73dd0f3499c9f10f3dc9782845c4d0f78b5cda1d63ac9787c149593e6b88acbd3587bc44bb261a95)
(k 7 10 0x87c1477b248690d8ba1e4150945df2bf1ce7b8829d485b252e0618bafd3e17f0d1d673c144f902f74887bafc859f27bb9c8b89f86bc439d8e759ef0510d45de2297274250b7790942dd6c94aacc8790f3acbb978779f26117e20af93ad06958590f24e87a16954989723abf39c45c3c85a0a3c61a9109d92785afce77c8bf25d0f75a5586af))))
(br 90
(br 62
(br 97
(k 6 8 0x10f35d3e49d0f3ad2b2b1ea82840a5d0f7dc8422cc92052e2ec3260aeb4f87dcfc3260aeb4ac5c4ba4e4fceb8b9cef9)
(k 7 10 0x43cd742c879ef1739c09541bddf259a4c8b90b3c4fb8788bd8d3b35dee75a7c3bc53a8f0f1f6828eb8ca5f174faec454eb958f73ee423ddf235ce73dc771ef3d37821f2f7b9aea93e54a3dc7b9cf2121e7b9ce951277bbe526d315207b97c3d3e29c4fb5c87b9e5613ed720a0f72f87bc4e79089f21287b9c75c2dde14a4ba9c42cfb9390575acc5052e20aeb4faee2ec9))
(br 54
(k 7 10 0x952a41ce1e35dee75a7c43e8e2062e1477aa02ef35d56bb0f9938f921f01739012a5ee20295216a96b887cfcf90bb3c92a6f1ee878614acd53e2fce73dc739ee9f1ce7b90b39e1e952a52609f7b8a96bbd54ad312a202879ec9f9a8af1aeab2e873d2d0f3ac87c543ec57c05667cc9cbb3c893a7af109f84bec8b9ae45e1ef525e93a1e8bc0502c3)
(br 46
(k 7 13 0x2047bacc59bbc156bb77824e7baacf259599f21cec91deab186974088ba168154c042edde7c85dbbc55accf93c8538ef55b243e49ec5d2ec340bd48b811621b0d2f17408bb176ab778c30ef64aad667122e498809aeab698af202973ad8622f151ceb31de8ba5c55986eb648619a6f91f682869c9e16415ef2b0ab6989761c3c43c84bed86d70e77d8e71de75aacc387b269a95)
(k 7 11 0x7793e9a9f28516622e2ce4e2cdef019a9f27910f3ddea17e7bacc7bbacf932a0430c779667caac8298645d055da7c598bb3ad3ec93c85db0cc927cea52822aab77839d927b20a80aad6645c9f9d70527e7b9d7354f9e44f986588b31ec1edae73b4c8bbad92952967a4d))))
(br 82
(k 7 11 0x4f45490f3adde5d1f4939a68a90e22e912a52a82acc27da645592325017390b3dc3c523051eab11ceaf216a996864aa464a1e82d24859ceaf1f21130fa6bc4ba25445d2f73c0443c93a1e96c2da644de2f50618590f7386988b73a45661ee5927d0154c14da0f985b4c95a02e732427de242d921ec9f0d77cc2da6a91f2ae90a2ba8b215ce22f0544d0f78ac4fac7)
(br 74
(br 100
(k 7 9 0x54c3d3f14e55a5c55c5449e2e8590b45e2ab327e2a61e2a58e29cab4b887aadd61d71759c143d83e9ed8e4549753854c3cd31a7272031521e4fdde97558ef13b8fa2ef11a6fb1de57d497d93b45ce778c9d670d)
(k 7 11 0x10f3dc7236c149ac341ecfb3ade21d70f8297428f053683ae1e3c64f351664bd1e1a3ed4128ef10eb879ef052eaac9306d1760a34cf10f70549b1c4b897878f16393f25c85accf943d7e2bc3db1c1667cbdd0f5f878acd8e7d82843d2e57bec87c141173f2cc4893f6ba5df625c9fa4eb3789091e33f49df2bf0ca39e1e8288b16c97122b378b1e1ab1))
(k 6 11 0x42d667d18e2057e648bb2fc3c58e5fa7c969e28289f5fa042cd0e4ed0b21e9fcbcf6c93eaa47c8973e63a3ec2a57e5d9052ba54a623c4a99fc3d8e7b1175d82d8df056397eb310563be4fab1))))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 112 (by decide) [113] [101] (by decide) OMA.W315FirstRed.r_bits112 OMA.W315FirstRed.b_bits112
      OMA.W315FirstRed.closed112 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
