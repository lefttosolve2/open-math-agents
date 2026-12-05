import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H4.R1.H3`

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

def rootR109 : Nat := 0x4003000000000000000000000000000
def rootB109 : Nat := 0x2000000000000000000000000100104104000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val ∈ ([122] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val = 217 ∨ x.val ∈ ([86, 98, 92, 104, 116] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 80
(br 91
(br 106
(br 128
(k 9 15 0x48cc734c4b9a663a047cc6c4092b47e0af70833f95e20d8e51857a3723399233dd074b8c747da72124634d23838c734e2641c1a75d3ec7c55c8dee4752f20e4dc8d1f2328e8ab9181fc4343cfcf715643a763e6f81d040c2f72769fc0eba246f727e30c0c7a10ea3021c0e7e699ee972e8971237bd7425c7f838f74d94134e3f033e87890739c6c4fe46f71074385115537030d348dee4ec9fa1e065312e246f7ae891a831f4fe067d4ec94a7a3e4160e2568da46ef51891c7c3090b076988dbc495a0f0523e83b4c778fe2f8ae9fc574fe859dc8deea717144d1f5784ec4c7ec1d8e44d1f1233992e7ec1da621c7b0919de5e14d46ce63e71abca323e38e5e738d848e3ea326e69a5c9789bc1d1e4dc9ba76a0c1d7e3e5238fa760634c25e0f0507b1453a9d846ce60b237bb0c275e22b691c844ba46fd578f122683bf58e2144ea5c638b34dd462cd234bbf444c7ea0d8e23d5ef19f873294a892e1c6a19848525e7f0508da1bc41fe7e7ec8dee09ec8cde7324248e7a8524a2069a98bc63623c4d6467f051cdd1247cbf21d447197f1b05f418f64d421d05221c65f90d2e48cfe51cfc4fd4148e3e71bdc5067e16339d060e17f4191a76071720620a7d26a579ee4154d2067e8d1054c5ee8186f9fa763e29a9889d59dac9b9e2a526e9593713ab39abf4419673f8b84eb0c732cca68839bc5c46a7e59c145366e4e60af98d882a74a50fe4e5354eacc47d364d4f6505054d49141cfe26df)
(br 79
(k 9 16 0xdf0851fca9539871b029da727758ef1a6488719a691944553fa9c42b0c3abb63612ec31da53b4dee3bcf713542a5a9bc6c578244a23ad5637236fc344b841986c746e6e093a9cff1b1521feba576821875f90a52f79187f31c29d223fc9c31cbe20caa398831ee63a3586a924a769869796c1c38a6e6f87d9288f90634e6e7d20e48eb61c63e25e6ec326edf0731fcfb252885d0be47d374190747d37619be34c1bc873776a149197e2fd5b2fa4a50506504df244979b9f65223e9fd6ced1072d9363d9c476a0c435296192976cdc3e9da27f5b3dd1f8ec94eb0317129d0a24edf1ee46cf76191b6fa161a1671b27b230df4b92229d0b291d68f059bad4e6f9864895e37c38906c34bcfcba3ace323f0329c2a4af918a983b0c53b7d1a14f270912163648495a3e93d05ef550eb41e3a24ef7206939561b290a78d9ee4895e3dd2e49c833fcfcfb05)
(br 72
(k 9 14 0x4748ec3491a3a53616b88fd86cc449d1b9894582be493a363de1b290e37b8f78f91d26e2f89d474df1f818f74fd3720cef24640e6e77903419be0e2762bd3f82d748192993be46387f1f2e347e4e27e2db397ca0e9d8187f759be274113744e5a8e886cdc4ed3f8ec14779461cca925d0625dc72da895d4b50d25a28e6f1d16341a469b944468baad9de31ca33ad1b9bdc66231c1453a6f14a6113a2c6fd1fa96974c3350299d65a20c91bbdfaa924e7b8e348e5b0d948379943d8a349d033797438d1337a3e7d1038e8419765a4513a959038e881c4c1ed1a610e6a5a4e819bee25909ba57230ef5192e44cbf81d6dfb35a0c5c49e2620e85a26eb22641c6c10c9d94c0e6e40d0b2164a6071f2820bf2794c4da62869b9de47c834dc25d4639bbe627cc2c46dde1fcf7a185d46cf741c1c1fd1fb8927548eb49e831396bb44dc4dd2394c7e062569bbf62e46c13b290e63dce57f2328248e52505f31f828eb14691abc5f9de4e53141c6cf786882d049187f56e0b392472989b7c89889bacf938913246f721a89bacde1bc2898486952f72261f3058db7d0612775c34439293b953071523bc4da622e3be368f9dc56d2b435d646d057c9bd4638cb1c4c839da38e2f1b0898ba8c91a0a83a1af70309fc30c7c3bc9e262834b2a52783b4cc6a7)
(br 65
(k 9 16 0x11722e9720ec707f8fc0c29452cde0626e4dcbb638bb7c8b9fa1131702ea3c7fb19fb076383faa31723e47d073fd06062571709bbf62e48e27636f9546f9461752e63936528df0fd3b4ea2edb442d04be20654b7c83b1c8b85f81a8c40e4a485233c62e53903a09fcab3f1da1767e13f85bb5de17430d2e2e1db0b09fbb616ef05517e9e55d3f17cba95ac7175189287361c1c256a9256738385d4bc5d8e43486a46097618e6fd29657170e6294ff136fcb47691f1daef3982f8e7051f49bc34a79294d50db694f538a59bd1c436332b6f8ed11a2148d769cc215da44c91a7f053e51adf548fd1868d08bcacbe851f2df6388bd3ca78bf3f14e76c7c9294e1571d8b92d76bbd4645c89b7c76a1a5288d7cdb48bd5c1ac6352a9cff1b2061be3f8e622e8d54cc430e168b85f2ea5ca50619152e0e6ed30c8d54c1e5a45c8bc2de205f4b85f5191f4ad1a21490a56973ecfc548aed150a4b87d234ff078293d17c6f282ef20a7eb7c1f517779be970e61bd361747d1bea0964bea308e9d4be215fa1be8b97d1aa92ae23b1f41e82539fe46f713f8990b7b90b4a45492942c74235524a50b3f12e5490a8f2428e92953a4a7f8391d2945d10aa7206859f43dd0a41c8d54b0c859ee0e6a581bb63ed3)
(br 58
(br 149
(k 7 11 0x1873949c6193c89b7c3acdf3daa44d84dc8cbe23c9b7585b137233dabc9288926cbe45d0b77a8c69966758af3dd2d34eb642d0723e4a48490c9d39246df899313ad071d63f6364c55f1915e7b9bf23779cc4dea24644a4bed37689bb1c4ea7eeb2269bc6cd361889c65be851c64b58634cc338e6e11f0b24307928af10b619032d025a5290b0e0ed324669bdcbe061919cce312d85a8dde97)
(k 9 17 0x8da7f591db553f42a58676cb4518fe4b9319f91f44d175790717d253bdef5d0fd9fa5a4b493cdc96a7eb327e96a5e522a44b9d64fd671715286bb42fe2e8fa5e2cc7ba5cbf9fb0ea36d0bf26d2e252a8bc5232a30592861c2e6e3ae263ac9777d5c47d1b23696c8c838f78fd2e621e291a7477c6c61cb48ba3e2d92e91abe8610b71117988ed30ea25648b5d0be17d66899dea915b83a27219f9ec4fcbe9ba2623ea19039f97d3727f1376881c7c25e7e2b73f38c1c25e1623c9783cdc23e7b9fc4d862a4a8d764ad30c345d1d11b86a42ed4947a4a5fa1d6919237bc86ba12eb31de929cc5490b24b0745d2ec39690748c9fa53030fe2bc98bdc40e333f20e8bcb4bf5b1be579034bcdc5992341ca2a5b1739bbc398eb12e4ec9d6613c7b9cca90be479667f1da9783c948c8ed15f239093f49d5d928c31d6ed4365313c18c34943bdd642d1759cb425e5b0d0df4d92d598e311796a4f0d4bca446ce637c3f8ed39c6d662cce313f61c2d034bc66da0af3bbac6f92e9b30c89acc5f8eb22e57c8e263adde73ab82ce3681ca46f9532d1ee57d6c61893a5dc64a606206c345cdf919c46f92d8b91737e46ef24e4fd23908af94c4c0ff51ae896a2717167059089fc1d1354c94f64b51940c4a587071073b91f372321d6ed9483b91e3db0c75bb643131212a60e5752189c95a7472168283d13b9f95e48dee69d763a25cb314d3a10db6cbcf710b96a4640da71f11f81c9417c893ac978589b2fc75a3c34e1a9781cdc5798e0f73f69c4d862370511f4d8975fc0c9b897948892cc81a5e5f0d0fe1fc9dad85fd6c7f97a5291c4dbf39))
(k 9 13 0x2a46395e7b85d699cc51a043b4e609e5d3f546890c33d95e1bd468d0df1be771bd1a30cdf1dc279bd12187214e437e2741408ed0c390913a0a048b893d04df899de8939a748c87ebde8246cf70bea0b4dda27ec73ac89a6f1b0fd47b4d860f7a0a32fd43448cd7136fa14619da2d23d928a90e634c5fcfd0e7f1d6af8984490ea32bdde07a8f112a32e847b4c3086143abd4a06f75a3c555869c87f3acb3a0a049c8ed20639b0c438e66fa0a253a4f54d05f44e7e7bd049493790903a0bb42fe369f93f23e83a7ed3ad8eb3883db4e260bec734ca39bb0d0a0c347830ca747bac1760a7b4e9c477875aa4970c385a2eaf478970ef5192e3bd5e610f6a74399446cca25cba2a8898b5411544b89e5d4ea241a6a726c9ba254629c40d139fd048934cfe40c1ae6ed34b90313729e0e89c853a7d29629e4e819072cc8ba82eb2a83f91353bac26eeb5386f226a1cdcbe439f88398e4fdd71312e23dd7371d6a74e838cfea71def122e619db378d82fc7d3741c3596675a0e1fe7f132264360ea769a14971d))))))
(br 105
(br 137
(k 9 16 0x11d017d0e708eb1d358f9419f425cbe28e859d51e3e506c32167c82d275529f28f4fc42d1d9f9f2af6183b8faf90859c98c730c33b4ae85a5d7f370ea135506726b29c3b45ac34ab7caed0b2164966aa0cfcbe3e44e4999aa52859d476a443b47d2f8eebb5790b14e915fc9c23499a092770925242929f42668a8d07d39a6e4851e63cf44892180a75f24fc4dca7b1d867529e42ca79ba1c63a36e18e87f4b49d163528ba1ecc39693a2b254c852d8ed3c51e3abf94c1c5da161b47d2468d296822369cb0c61a4aa50bb3691a999a8750eb23061ce65aa59482ee5b4102766a7b9fa06c370929494548e646d3fa3a0ca0a45da4b44a54b034943d9664a4ab0c2c752ce63b1f0e13e91a2a26b29c4b94e5f429292ac3eb84fe23696ca43d87f5ace47687b1ad865ad44a29520ff2975cacb22724249991abc39939468bf1298e97d0a7b0d642cbe0e1aeae29ad1d7e9727e4d51a47c83a7f4730a3c849da27e75bb44e4c6399851e514278c35d40cf14e4a6424615988ea6b25264ed5f9fcea3e4e10aba0a524a5f3090fe3d8f9398972be949fd662526147bb42ac633fa9d232f1f28e93712d41b1e821297caec2e90b1d5a88d0bb90a52f94c842a0c81a4e910c24fe0642c7490a5a9f886a0e4ebb769514fc0fa9796a071d24e969324650d76947849d423ca73188f3da465e1457cc247cc8449cda4eca51d23a2657631d2993cb60e1f2c70f67527e93cac4fe071d11e21556bb928612149d11d4350a4ea9c2ad1a9921a4ead672cf)
(br 131
(br 142
(k 8 14 0x27e436b67105f1fccf63a0c42c639e66b2ecbe67cdc5c48da427faa9767e81d58e5f18e7f9fc042045d18c384be3f99e834058e3cc5f99f2718e79cfe6f410ea3ad4a31c75a941d50e9d2993f2063fc6c9d14152d3f3f89f9ad2e33d06c73ec940f6e126e2fa950a3cc5f408731f254c9472902710cf1fcca4097d0e1297094a5711f2e9cc53d032fa0506b510a528712153f15b2f907390e2428972168f9ccdcea21446c8f4298ea5234812b24050275a687513a59272a0aa23aa150e20c17d0a1b506a502fa16b64b5399b8a8aa64a75948c72d447a743886b2a2752f91f23d068570b0c4388f13a47bcc852e84e9f44793a52cca8716a4e87742975c219442a970d2748f11ef321a47b3d1a06b17d0a21c633fc6c20cdb2908529ef336a3d4a21d1f2143188552d0e70b94f308f36a0d02a7)
(k 9 14 0x202810e68d30c988e5206030b1cb2f26226f21ae9239e93729e5a4848d98e7d1065d9e66d92842e6e53cb41cc4191e6d9b91b53cc42051b53c244798e2ecf336c969aa52024191e1743f9f46d39892a3c1b64a909fb3726e92b1d4a06b72a9c2665a93c2c679013993b2324623e3e0bec711f3790bcd1b410a77985f418b50c35d9b532425251fa4e61a0f6714953ac33a881a369fa4e6d13f494db3d26e42cc34186d53cb46193720ca7b793720ca796bf54b2914e0c39cc8e022751b2021f5ca3cce54ec8e6220ca70eac39492f25ea730e1a12f63a367d127959e64fd27729b4369414bdcafd92b841f4771cdca10eb530c9485d976422d61b5b2f890cfc485ca5da648698f0930ce20fa36a0461b1c1f4ba42d0263d3c9f8c7a79fc61a3c434fe6385aa04c793b3d060e54091e21d3a49de7210ca408f34ec8c4e81b51f31a69451fd4f96c6c9390a215225dc354e4e52d13230d3a31cfb2109d2154e21c2fd349d2149910a7da7847a75871b8085a901429744191b5d87325aa5798638479449939d35ca6d27e3ccca1fd01394f3398cf1fc9fc04e5639f430cc643843c04f32ea764af9))
(br 133
(k 8 14 0x435774d33c949fa9ca9a3b4c3388f733e4a33e028f0994a5ee0fa2fbdc86c9d9e830be4a64a0fa92a7c3e97e4e1d5292532597893a0d014959eb30b59ca021d48c8c3949c5259789ca622d652714964ebf052b0e6a8e961495da23d0d27e5a9868105d9dc9f97c8f61a349f82f9d51eed2366388ea5a4fa3e4a14506a5a68812128d0f141a959e2d44190223c8352b0c8ec96525748da4a97cb420d024785d9cb2520d0139d3441bb5331f01d57694c7c4c93994976cf3b9270d69713a274811f4679d4b60be6792f1d10a4ec04d6875f85d1d44ace635a944e8ea5294c4290247475ca4ea4a45a4611d9d54a475410d629d351ac311a818a63965e990bb4c8a527cbb036cfc5dc6e3275a6bb51e1f4a5052d35da3b52509239a1a7c9034d3e97c4492530ced52852c949fb0c5569aed2fc7c204fa49c96ce56a92b3d0737)
(k 9 14 0xcf1f31b23609f7cad45fbb47c92b8e91d27e52a793c3415f47cae5f091258d84fe3a27f1d67cad1b8089498f2b19e2049f252cf53c9e1217ccf4851b8fbcc29e4614f2995891a5eb30ed948852447547d0c94c7ca085598ea52366a19e8f2adda24aa53b452bf6532b84867cacc329c6196a53ca4618eb53c7493a5656ca72cccf97bb61a24b1d23a3e93a4ad4f23061a366a275c28ec7e02f725e4c8831ee5f76872cbc529daf79285a9da3e87695ede63a7c769868f9b867a333f19e4fc9c16c52a0d3e97cdd4e28233c86925da8323aae8e14756a848aba095b2aa52d0d3f7697c4045fa085d2063a4693e4c4a6a9627e62a541925132495db3105352a124c9db4d479cc57cbe928aa9774d44848bb499236621224691277538e13b49288d4c9db351db290da3e88131e8741102384f64a54a0c3431f59f1d41c9c12939d5cc73b84ece49f09f9d5531dc74bb4051ec38f818d0f1d0ed3f93d50ce20ea729fe4a53cbc474769ceb624a876788e98d4f27061ca4f93b4ae1cc63ad87c96c3e5ca6353cdc3984fc9c929cc4c6aa9f8758eb0cda67c7d7f03))))
(br 99
(br 155
(k 9 16 0x101414f9232f30bb33d4613f2917667a45070710725c46d0679be4d649d9e19e4bc7577132163950a4750742d032c681a03134e90b44d03207594690703950a6b2ee0f210e527cbb33e0e23aa338e161c68f99e833ccbb89c9cbaa9a4ec0c44d0b4750242dcafd3ed04415274fccf958a951cbb8d94d50ca3858fd46ca50eae51062f8e66f11d1f2709b5ca4e94c5d90656cbb33ec61ad0b33ea62ec93b3de67d8387cc6c8da948f93e27d767d1018fa76072519e9f8428fd4697c2190b72a5e0e1cb430bef319e19e979fc4cd629a52a1ca682d9f67e97718678cf2ee7f1340c528e62963a18c7358835bcc729cd1a610bb1ccfd3a87340d4a40d3a53479033f47d3942365d1bd0a47d3f33cfa3ac744285f33cfab1107224de44cfd08535a3f3f2f8911e25f44d9e8d41c5c4fe260852ad8c2d88611e8d5dcfc47a760e1768f0a55792927242c767f0b10510b9cc767f137884391e23b292ecfa1d477529052574d46c2c8ea565dc5c5292e25d77131529c88ec04ca4fe5620c9f23d77079690708f2ee9a83817d3e8d21d443791e9d818e30a59ca061d50a5d9dc18d3a3687c92d0a10a4b309768f082a355247ce34286d17d76838db0c3b8154eb512753633cf91c27cc6c30e528290346df27d22e45d059f99e7ca35065a4415364d50541cfc204752353620a5166a8d41b3e26df)
(br 137
(k 8 13 0x33d3f3a89d1f48580a6c3c52d3a9e65da3c579e21768d3c4385415d91e6d9f92d8385dcfdf210a6b22e9388f9fa5abb679bc7ca0a20e7cc16362824167e3789fc14ff073e49fa120dabb96b3cfa4654107fa09174d48cc148e9fa96d04db3f0bb8b845cff4f4fe0b073e43ea2e2c7274fdbe8490926adf8c8df96b3d1a831be06b8b9866fa947d9f87e8faa51254f4da2bacf4fcf93ec16121bc359f4c337d3a5a48291d8bc1d2720eadcbc43936618359fcc352885c142ec743597661b84fb3f0c32c6b69f83fa967a504b1b4b7c528833eb3e5a9722e236822bc57c5ca081acff2fbbc254a2124691f4ed05f224a84a5abb037c9d09a091796d8c84c0d9eab)
(br 65
(k 8 13 0x11710245dc241df26d1031871722ef7788e53dcb18c8838f930e366d20667a0e41c80be63641ccf7b9760a85067a3af3958f98d867cae2e1b4cf3e63e30c408bb1d0e6b1122a0be60e1033dd9ee112b67ac63211b9fb8c4f9037c87c94d426830367c7c3dcf39f884bcd9f2b0f358e4e092c74624fc9e7e27f2b494a594130d775b9693b2832b7ba3707829f4466122132781884986e38d884bdc27f4184bcc8c99f05958c31037cc2433e0a4152d7cb7e3e2448fd04a1a9a969e258481d3683311e23f6828908e3f92250cbecf8b909176548e7170a92c6bb8bb0c618732ee821cd1d177418bd6c5452249c5da4e7da092b46d8646c5496330d772d8bc160e8d)
(k 9 13 0x30e2e13f94c2d374314d39885235460d696c5d05425e629b1761caca688d849036f90308cd2e7e8d2367b9059fa15871f0f737d360754db0c618df8191cab8f88d24e9f9ee7d45c485394692ec30a33cca59fb413e8a31e6978b88d25d872d83d6c6190b4d91742c708cf46c647998705958c30c346cc481b3c82be63e0fe4fc142c62e9721282be5c63e42392ec32531722e27c8dcad8705839c43090342ca66190342d361f230c734e4bb52c2d050a51f5763dc9d2ae3b038f88ba172d058bf50a26cfa0617b9cc8db0cf352c645198679c16562561767da0d8c9ca565db0c589f2a0bcc1f4fe2747d5195b61895a7f5b0da4e8fa7f79c160f25082c6c46e0b3d0ab25e2e41ce337c7483bf50a3e48386f30cdf7ccb48f92e30e0f054e8974fc38e7ee120e679074b91b47dc21523992f071412dc7df32d23e6792b1473f8383ce7f0727f2b4bc14fa2153d10b1d10a256a0a14b64b9f4205391f23a87320e9740c947a23c83a5c912e830cf383a5cfb2d11b71a0e0e637cfe4bcb479a2f1995bf54b01))))
(br 93
(br 70
(br 177
(k 8 15 0x1b5871722e8d88dc5e0206f37c8f33e8b1720a6fc6d072b14f8d91b6f86b16c4b1551b1bc8f8ba9c8186f848a6d052d41498a7e8f0891b69a6f8bb8c4d54171956578de25a2aaace31bc8f2be2e272ab6791b12d82bc5bf1320a20adf8d86f818919bc1be8276b3c123051b506504ee54867a467720c739ab7e261be8315e6f9dc29c8338d223acaa3995e6f1d69fa3e2f3713e27e6e44ca70ae8327e3644c4ca12769cc1660241917475219bb0d1f071352ac559179b8438dbcc84a2ee33b88ca6f1b22ee344cd623678a8c21c4ce3378f933c7d10a4b42ec6cdaa54188ea9a26afd42521a0a24236df4266a1db1b90a94a6a3a76a6ea0c1c1db1b96be4e6ef)
(br 34
(k 8 14 0x3ccc30c38f85595e61c7e022bc45d5ec39b9dc91a021de6f070f121a789fcab358df33c7f1e2afa4648c8bbaccf9babc2ae504f99394d5eab3bc4c378eb41e5a7291718681a27053947ccb61a47c4de7e96c5de22061ade67f558a314a7cbcc8fc0c9f8f98f9bf130dec38da9c378ab1f23e4ee294d71b799194348ebc42bceeab89bbc849419b884a827f8991324637a9c89c244b627419384f141489bc52a462474f808a0cfe267f8b8506268bcb49f9f30925aa2a331b77b8c33e1a7186fc148ba0a7cc3422f27a69f2e319ef10daab4881fe2ee33c43591336aad4a11b829bc78b7d8683)
(k 9 15 0x61c1c3cce393a0ea708ca5a9ac6ce33c6be1c7273790d38e4655c4c7599e71837e2679a9cd61e74f1e6ed1ca57d0489b7cee2bd030d6c347cdc37e261bd177187b1bdde2bc3b5de839ccc3478eb22ee31079694f8dbcd0313f378fe6fc4cc35383f9bf1338c8f11b4fe3a1da7396bbc3591e3f889c5cde1bc89b7e46a75488ca3e91d14839ca57c8471cfd3e1ca7d3b4a7236c322e44dda61abc4ac4853521c4d5e087131ce5a0e74d48c39be636df3b8e30df3b91f3710d46c35cde0ea7055a9cfe3d8cf37ca71fcd626e91b7cef1315e5c38d438b9098f9090e6af8991747c9ad1489a3e51d3b505438bc843bcdf9a8ef98c6c619c64d6373f1065062653c9e3244d1b1bf1f2621fb712666b177888bb8c38cf3938719e74f8ba9c7c871c9c7c9ccc341847a3655d36023cd4f1f1e6578e62942669ef98d94d858f329e9db8e2eef1868691e40479bbce70707f1d6839ce42868a533e6b1396896a127741c8ba12e307f8391b71c041be2e8393b30c6f9ce3e830f6244de3f81fe7e6b278a0a2e61abc93c2486b7cef1322e839138f9be9f883a3e6fc361249d071f34f8da9e461e7273ac9aa6486907539334f20ec3080a26a533e6adf0a533c52e0ea194f8dc754db883094f3528839cd53237c90abc9086f7293ca9acc5c98952214af46e1a1de4fa1447baccf90bb41dc6f939fa11757bf66a1cd3f2be4220e6b1dc679bc52a4e75a0e7372d066f7d)))
(br 62
(k 9 15 0x415236fa0e57c84e509f9ca6f538fd214ee0bf073bd2e09f4c90741cb4528ea49c91c8532af2161329f83b94e73714a44d037091329caf4fc39cb53222681b8441cbe3f5de419d55244d3f0eb48c9789abc3bdd62bc24132739685784c1e432922625282c1c9fc4cbe778859cc949da70c648fa7e83c148e20b1f20aa744c5353f8cbbcde41c61a9c7987b5187b42ce6efa58730ee4f8e6a51da3b51d42cbf310be4754e35cfc4fc1e6e099809fc9f20e52932a79186d082944da1c26f0e13d97c8a490ed4a505908e1728e15495d071b02fd6e3e0b184c8c72861ca44cc165b5b83853cff1724ecf1c2df2364b5099199f1f14f2f8573f99f07418af46c67cb4679be57a1323898ed38496a370523627d3270c8d4e2768dc644c94346dc32d77893a2e6fc1481b842c427caa99948977090733c972660b2d09f37e4613ee1264da13f05264e1448b10e13b6632737cbf1b3941d64b99e5d5360a25dda589133bd32af9bc344ca5270913a08758e8b111d46e065062686b84de0f3a0c4d5e424b11328e9fc9f9e62647b4743dac69a6f8b9231034269a8327e57a07371413fc4e3e04bc4de6a6cb489bf4a2a330925aa29298cc6ddee3)
(br 82
(k 9 13 0x27c89a46718e3a691f37e721de4fa9cdf7e9dc424fd779094f9cc38cd61748e9fae32acee2bc2ca6afd39a24779133bca784937399231ac918e69f8d829d198da12ef7191b42446d097799e6b19e779dd56850fd3b61244cef488ef4b91914e77d2c53c8c8e9fa8922677a46361bf131231f09789bbde247c89a364b62e27f1984bbdc67b1564048e8da5f8f9252460cb2380c6e0e2724ccb49aa5b1b25a36bc424e8b9145051b36a64d60da992faae2606391c6c89bc43291d40cda31aad4e46d094b45065b1325b1f2822034d8ec5dc67f0c33a96145c929d65a1d43a8a3351173ab94779376f965fa24e90a7e49c6fcac3bcb3298487ca9e4ddbe535de598da14242858d95637d2d399d5da1c638cab849232433740cab8da14719e29724424e5f8f9de22f2d424a6c6dbe732e867d5c71c9c679c73f2527891f3bdc645d572d1175591771b9449c513f8470e677779136f8558932b2fc6cda83)
(k 9 17 0x9288f8bb845060e53917505c60e72d4dd1e991c61c3251078e879c762f374791d3850620c86cdc83a172d4c88dcac84a4e8da7f1327e4fe36ef11b958a2bad3f33e2627f2907341c6e0f0510b46e560e70b77841c6c3bcc3419cc778731b5068f83855bad0733c94a5e272d0a644d0742c83a7cbe3b8732bc1ce0f1b4790b20e8db0c30e0e7341cddda7523e4a4b13b63249c14f27a6c7c89b7c43626cf24f078283f6826f1c2a720ec30c31760a67b7c779278399eed9b8a723a7697c20c2ba9d2229d8614f0341cbf2911d45d2261b8e7e10593a0735071c8e7af91518191729ce35464e4a53738e7f1d1c230d1737e0b0d3f4aa187171871f37c938a730e3e6f9ec17cc33d9178e88994f03368a744ddb3f02fa9e4e6fbe4869173f86193f5176c1c37cc370880b7ca7bbcf638438626ed9fc64858e18e8df6193547420e168e9866d9f8b113f0547430cb14793eed83cdc45dc624a7f27e0e3e4c320e5f539bf238d87194f2319e75893c0df238d1fa6c1422e6fc8e6afd26a4ac488df95a0c6fc4c175f2a791c3444e0a4fceb8cbb6124dd1707348d3ea0a64869c6485419bac41571d91be4264a7818fd4362ee172a14073358a09b4be71a64fe20f211da8e8a717e5271cfc41c839cdda05f3be9ab13e43be96ed86c243d9f248c4f9df0739891a6e776188291376a3b3f23a5460b0728aa5be453c8cbf1b42861d442973986be48d91b86a65120ba6d096b8c2e8db1b8f896c4c768ba36c6dbec303693258c3447656384f71b24841cef86c247087b20b2b76882d0cbb1b2b97c379321b48f9df0725af92e9cd06b5))))
(br 103
(br 78
(k 8 13 0x8babca19e6eb20ea337c40d275191f37ceb2126fabcee1d66347848c0d7e3acf713591c248fb7d36710e5123278386f18de66f9d610ee50adc9cc69181a9c7983e9226f26c85a7e87518a30f6b348dee4acf94a51d75bbc41d0b1d7054d95e40c2ca5240df25d206b18e92341c91cad353b440cf64e61705272819e31d3a89bc7442d5eb121627e8781be5ca48c579d64b9be29e4f0524f0720e53c0de7250c6425361094967e9703bcb4b5b1ce55e0de3eaccbf1369724aaf938811643e51d3b5419f98c4952f31a5c929e727759050b341139829d4174e1b0a7291818234759c893a347b82894bad3925a9c9de6e9b0de91acdbf13)
(br 87
(k 7 11 0x633cc27280a7e6f9ae46519e71f26e4de021f64a43494c8c4047582a1b437b84c9f48d11a43109468faa3859e69b145aea5a90a4e0ea9b6f8f32465240475136f34092737d3924e6fa7275869390ea48c9d5713)
(br 81
(k 8 13 0x55c744cc34424f74161aed07b538be3e5060be634a429d033f4269a14f29106ab1eef18e8df1068ea0af74241d72191b961a2830576a140992c6ab0d0b3292f885204205ca875382fa1479a1c79a05de17c2ebc41da7cd548b0d2521bc5d43a0506b524695a3e539097789bc04f322e86b941e2f72fbbc8f896a1b2b47cde21a6f9ba6c3790d43845e5af1434be83b592d05f41aac4d8711e859428849be751bcab0d212405be81aa840447e02df42536819fa344feba10b9bcfc92cb5f24fdca0df96883849ef2b47470b961a4b485a52127819545baaa0c9692d48ea64fe6f0120a49c94c0caa415074665a84bcc91a2e97a827cb95027d)
(k 9 15 0x1ec89aac27ebf1caa7b982bc1d065b2268b88d9088f14eab8e8899e66b11ea0a2e63091c054e4d90e7e44c91cac91c04f38488f2173720691aac91c35caeb11340d06798ab27f373c60241517107031031322681c34aa2468112941c3441aae12df20a78a061de871012791d21a6e4618c5f1eca5a46875990d23cf121a45d4f55886d0c2fd3de24341bdc418ca14a46a9de2174ed4786f20d5611a3ed0455c2447c5c4191e55bb5ee1da9b2068f3c47691e474f937aadd61ec831947bbc441aadbe91075bcd0a40c2d87796d02f32467b90d81b950e17c89a067bc74e53d92721a40c1c83894cac4a503072dbdc8ba0686a2624679c1503256a99f30d2db7d06b5086c8dd63cc49696395570347829925404c6f701f6825f91c0e0e494859011cb2591bac728e592a023957324a72d0d57035f84350b1712279b7c3c50a9cbdc768ea799cb251e23e9bf015994f0a51f69f2710d7b90d9385f81d0c3dd562c7093de5237e1b2b10a3e92740e1a2154b1b50347c1d063cc3e9da4e65b292730d12db1aac3cc9ca352d4091e8688549d3955bac488de4e50d5f88ba3d0d41917425570315f48c8394895a0e1adf899fc819e648c8ec0d7e45c2950d31c8cf37793f2fc3b5224b53f52a3c4b5d65f91e7b27e0ea87294869f65a23d0d849ae2603ebdce59292943613230fa82a12f324a3e92f49dda5152943612435bf134d886881c35da752267288f3c5221bf0d3b5368508143ad41b4ed9b86d9486d78a94226578682487a57409f50697))))
(br 97
(br 128
(k 8 13 0x3d0e340bf4969e271a5c7591b6f839b85ee1bf2d3dc37a3f1b51871bdd2e44c90a8a535053e6371f1eee3579f43f60e1e29b29e5e8f9be0e68d9bf1f44c3ae6e8f0e61fb237bb8d5e41440d34fd54a341cd1740931207239a841dfa8745c4b82ca1c4b9d68f2e891c0e4a247357e9d45797e8f84bafe061ee7598c839d64bced1797a063a1d66f92c519d47b9d647d463dd2e47d136f9749ca360a1cc8720457e8a2475f81c1c8d95781c7c8db7df212f919398fbdc5991f1b11f23e6f032361bd378f8b389b7dc29d)
(br 65
(k 7 11 0x5f4ac76a57071da95aaf1f1694790b38c2f81f68a76ca4ae58d1f079fa5c8c8f12f8f14f84fd23428c31f0c3075a8949f48d20e8523e4a60f413984fe534128683a7d2ef7143848fd08d294e70995a2645c868e71f7b82bd549bd1c386332b20aa91f2414f9a29058c90576ad636df)
(br 79
(k 7 13 0x9e3dcfd399f48d9ee9b90553a3416c3ad1b839cc4960e6f9ee6b40ad45992b8393771892ab653c1d1f0b64fc87378190917f0b0e707758b36f8b68734a6825f29dee851be102f746c7b9ce3e3e439c8c1ce173771abc959024ace62047d1cd7e0faf72161025f1cc399f5ef25599c697)
(k 9 15 0x13727e9722e20a9bcfe0ea3216898fd8babc41e8e48d3735bac11b19495378d9093f62e89b7c8b8a5085789c643216838818ba767e47d075188f25e2fe0f5125e9d22e8592927451cde0f3f7585fd444d8975f91f3f136479135fa760652d0720689afc5fa272f085a3ce64bd47378d91347c78a264fd1b4866f175791f27278d6c4d9c6839c42065278c95ee25c3ad0a52903a6890a1ab12965244d0370cbc276071f0de94a6e8d88d2d49d13f9ba15d68192d275374bc1c2bc8f25c9ea6e2365f9fa16e24dce3a0857a24972064ba15c21378da14af0869752847c0c47bac53a8caf46c5c971d24a9b9134de0617c43652bf758b326dbe1365f7b8ed17e3dcbf2911341e7e8f9be37d7e87548279be7b1be5fa1c8f4e94b14b8fa6e8f38c9fa37135783f6529699445d0b40e336d17e71a0e38c83ca4c2712468ba1683c9483a0737090c8d1924af19f92f81c4d2e4345fbc47b881d34fd949432fe376d0f740cf62fdd63dd2f4b85492e7b839c425ce23ad1bb690babcdc12f78bf497a7f034b91b3f55f13025e26f120eeb9f88fd4497a3e9d23f3f81a362322ce97293c5ef258e896ca457c34435ee7b2168d8b37b91b4352d8fdb438e5e38dee207231ee3e214a325c7084f3da760e710b37b891c0e3e4b60f2510d819078282fa8caf25e162362fdd69fc2c2765303b68ada3f0342eaf3703853a4b4bf78a6e71cfd2e4dd234bd5e2bc9709770a75bf139c9254dc47bac85a3e4fd2d48c2fa7f3783a8c1fb094b51e839099789bc1e7e9714d46cfd8b92325ce245e4a45d0b9ba26af0919c5258491b4b5230a39192e711d68dcde1a89b7e5675))))
(br 114
(k 7 11 0xb338c9bab60e7232ce4a71d2ca1839ac64671c5c12f4348ce38b9251661c6467f0be424e258d53929ce0f2724a495663e5c63e45acdd0109d5883fc1dc21fdf32539c6c5893729c21d6a54c759294f078e9f2eb11712748d17558ad97c8bc04e741469171572550455a9c8ba3456d1f929d63a12e9b2125066e14183a7497929cd6248d1b1364e54d39c7d1d0632acda23c9b0a2874e83993a633ec95f303)
(k 9 15 0x25a99227250b1598f717226ed07eac62e2764a44d07769cc0fb25598e71b0ed4e917968599c71724292c4e7e50ce342c9f87d4ec4e4e9725225c7f4c9294164a41d0b2431376bac919664a4e64dcef0f72986839c8dfadf2164690b23461b1a5e70885bac7f25d324bc7b26a40c4fcbf230ff1382a35bf3909b21c589cd3a25c93a069fa36850e69d8b881a7e8522693897c4dd65554181a75da0e62f91b899fc3d89d39a5c42a6d6a25c4e626539033ac8b9cd528d07f0ff031cd0e1c27f1947d4bad440ceb388711667d588ba1f2839cc7694eeb46a74961cc970fe1ce0626e7d4bc5c3f8f1a88851e27f25e7e21683c9c83a2685baca9a524fe0a78a47034e9030f63987d599fe372510793892c2c1ccf70727f13758388a89ce4b4b81bb4eb1d16a4250a1c7090e342ad63621492aa28d925849ce06102b507890d668516a4250a737583dad4850e67187338e127d4ba7c9c8e61cdd622e849cc9b81881a26eb3e5be3ac39a071737d52226df11d839be475d655105265e271829e3aeb37cab3f13546c241be37ce68d829c245c2fa9e3b1b428414f939c6c25e3a13643c94a77cc0c4090b829031bdf28492f4968253bac45d1b11b138291b7cb7d3b010eb46d03b88599c7270e339c6c544e7038b885a27273ad1b40c8592746d038ec5c4eaa640d134365e3db7e5244ca71be750eb37c39c0c37cf71b9e83dc4c5f29e4e5d1c6424e67d0ea3acdf23a732ea760a0f6399748d9c639d34378e620693963849be732ea75f20fa44c89bf62e53c9c1fe2f1b07d8db7dc238cab20e8b92338e123e6261c71726a7cc26367308b9fd56151406364ec5c839137cc24e70314e2ae82226f984bac2753640d235594110991cd4f939b7d1a91))))))))
(br 95
(br 106
(br 128
(k 9 14 0x7b41c45c8c91a0e7307b25e2e53869a0697618f445c5792ec31e842cef999e463883c0cfe4bcfc42cef99abc41d86d3ae9d4779a64fe6a3be4253ca89cca71ea1410781b4e824fea255d4b4fd519a8971df3320f0326641e06d3ae91327e45c5c7ca470322648e0e4ee36d39e9746f91737cfe4cc89b7d5e46c89a3e4fe361ccdf8b9ec40e26264a737e36f909181873246366982c8c32145c1e8a25e27b3f8dc8c9ea064f49ba7a8b90c1c4c883c84a7c6d1647d1b6fbe4aa46c34e3e8d85f8bcfc40e7e459a68dc8c46e7a90c1d0a8d26e46e2e1fcd35388729c859fe42e5ec31871737d2e30d172368bb7d661de30ca769c844388fa0843c94a64dd162af37619356fc0c077b5a7e29da76d9ca6207739bbc43b4e4b1b7c8872149eb7c256629e9cc48e7a495172771da891d48da70310e40d86414e61cca7206c3af873779a72183a7441e3a4ce2e2ac7b1165d1d64620f1d48c30e362cd0797dc4a0a7b172c883c4d0b27a22ca730e9a15f394c90341e832314e3da824dd3348e7b174a90321723053cfe471327e56d0305d1eeb6c34b839d6ca5cf56655c7b91c5e6afd)
(br 100
(k 9 14 0x1fa8ec1c7c91d83a448389891759a0f5122f2d9393345c919175993d83a163673286318b37e9418387b2ccb8873476bb07a88b31f68bd0c7e9ec10d263bd2559c1e7e07b86bbd0b45c92c1e5a3e45063a27e5f21a95948254fb5192c1e0610eef26225567170fb251c6a78d9fc3f8e626c86a4c24b2749a067f21449cfda8a5a7383892a83274fc39cb4538ff1b7cb1c4be0685892c0d2783893974fd8b8c30c63d871619741764e1ed2a7c9f4fd9f8631c49990d4c90761838c1c7e8fc61a3e2e7510b928871ce2e539193f440c2d865d96a5c8d937236a72064a6371791829e36ff10f3f3d89185d92c0c2e90b3bcfa2f28746c6df2232ff2667ec5c428ba3ec2c3f4711765f034ba2c1671b23333868974643bd663bd2f0d0be5992efd8b886ccc53c9c8ca2e4ce1a973e5fe1de7b0d6459273dc8c1ee6618497a198c919f21d52ec312eb3859270a793c8c408731850eb310d23492a827d93be626af)
(br 79
(k 8 14 0xff3bd071192a6999db0d778797d9258da0f2726e236739391f46df24a55b47c435f69183c0c40c3bdf31b438ff4fc1847171c6d4e3f429d0b1b2a27ec0e0e8b09929e364cca748c16c7b998f91ec857694f278683cc9c254a793c35f649c939ecf97f83b91737236f981b4c14dfe8d8d347cff46c4691b3ec0df222c29c7993a4c7e8506c725939cc94a3a7d83ca6e4b0383b1c819370c22ea55fa17193a7f19232ff1fa24e4f0725e83c0ce20ba3c9ac9310c7f85d1ee1b337790d24e4d45f15e5e0bf2f86bec0ea9315e321d63aff12697c0da697)
(br 72
(k 9 13 0x4cc7f8b19a7277dc349992621da70b2664cce7171be24c73378d363c6c289054d67226b17a088bccd1b40c8b94f2721a45dfadf11b9387f58e2e1fd4e5155c8c34d0d7da2e6f92908b1d1a64a4bb0d49a5c29e1a44d030fb9488b8eb4c4b51b4a9cd0e1be591cc8e971988fb37e530d49c1c45e7e42c699bf070e648c733fc5eb6127a8c151711741cbb293888ebfc99c2c7ec5c48dfa94a5a22e3b070df45cfe37d17b888ba4f711fe530d778df49c11b1721e8221e733f127a0c1e2646cdf23685236939236fc1c23f293ab4d2a7b10791a3e0d37dc2c2be523cc345387b21e8313037d263f1ee1a0f74f85929126558f74189d8e4e505354a60621cc7252516627d049d3e4ea70ef94a6286b7e3637c37cb58aa29da6fb93c351f10e34c69a55f70b1de1949d234234de5d5388d435bf1b0b5db64e4685d235164bd1f10f277d86f53c4e72f9)
(br 142
(k 9 12 0x27291917598699ce0f131173b4fe3995e45bbc40e822cd0724c8f3988b9ec3f4e681c1d165d113599314854183a742f87f598b35591b34c69a42a0c1d0e1fc61b4c8b3da1439859a1d5e2ac7b10e408f6a74581ea0434dde7b4b85988679166af23c83939538791e2819c4868b10e3d8432c4f21de5729d02972e87310e7f246087038393f3da2c698a7408d31df3f3da5cfa41c379da459072ccfab12ac4ba1c45d41544351a693a9e0e1752e59a053a4b11722f1b3f869a6c3b877bb64e7f1369b8ee4cced93abe463bc43c9c14e2e4e64a496367f11749d023bd0eaf22643b4d6649c43a4e30d0ad311b1162e24727769fc4787f1e50eaf3d92524b2713649b1c91c0c2a28561b4c929fa939a649cd3779ce0e2147b1333d8ae8c47b9f885d74fd5792120e1c6075d3f5a61c53a7d24e1edde5ae1681852ea32783bb44de0e207250ff45cee71a585f1c4d342886bfc69a07074db0d2e75)
(k 9 16 0x871de7b10e9d08724e7b769fa08793be4b309f074e8a6bb52942b4c1be937cb1c58c4316c91a2659cbc3ed137ca4649566531362cd13439ee4e20e9325a1df0d93acc96c8dbe495231076f8f941e4a931298b9be49e4ab344e363ed0b25290c4c4a5f626e4b07699fc236299dc9b9189287d3b6431323644da6c326df21dc8d8533085393a1d6645cae85d48e5a7e9c485c944ce1648d3386bbc909e24652911a869db2193c4cf6af03dc35de9287d494ed8988d89d93ace2e0a63fe5e3dabc3f9fa46c6c8c91a255fa48ddedf0f948626d32b8f92363ee4e69acd0e226f96392511a4d9fa4b5dedf04f2564ad3839cc7f8957e83da5493c96162cc733f8872bc85a0e7fa4c8ba163fe32c3389254852d20e7f9257d95c41e5a7e9fe5f4d80eee32f3fc25b718c8f992c2c94a4a1c52590c1da6972062ce36097bed670d6984b48d8f74f9397c85c946984394c7b93bec93a468990da888cbed1f48d1396889a343dc3636df3f89b0d32984391329c9df626ed36188fc0dbef90ee93acd3a3bd131be7723691cdc4c9136fc9c2cd2a132b33e6272f11b42d13a38899a6779b91b2461fe5e2668f1342e4e5f5784e8d3275f640dbef9638fb243030ff969fb1905f26df64c93706334d2b2f61c2c6f8d31a6fb978c337c3d8c6fb1f6d34a8c326c42d86d39b857a64df77c352f39))))))
(br 111
(br 93
(k 8 14 0xed3ac214af233e44fc7b44c3fc5ca08f72724f07829130f7170e24a54177a4f077691b44c36a8249d133dc5dc224f1b0e217c7377a4f077ca4c3acfe1bc3f9b4fda08af17c21b29779fa709f4f60709ec499fe1b2741df29908da2e1ee46952369498e7d848e12465acb41e2b38b937918919d721949f49bbb6264f43f87f93cb44de7a96a46949f439bb60e247132460faf11cd671712b077eac44163624e2e267171171ce9b1b3d8202914992751ce71b7c83992d86c9dd623c9da4e93276ad91bb19ce0e0f69529c8d8de3b91741d17372423595f3b8e222f5b4a9ce460932bcdcc715e8f15e8d9ec10c8b1ee1a15f56c4ad8e8b1728b2715f3739c8c909da1ce8249d1b4b60b07109868e6a088f1cd0d82bae268d)
(k 9 15 0x12f3f03d9fe1b1b07b30e0a41d0d46d6f47df32d20a415869790d7cabc47aa223f0d968870a72741e363ad072367b8995226f051f30d44d5e44c7163a3448cb341c9fcbc25e068989383b0e5248d0724683a34c38290d0b2a4e4e918ef1272594c1c92aca4dd07b7c6c40d8e137037dc7df29d21a838ae48c9b14c83a4c839cd1a3f496c1d621fb1725a4b653076191b04da764a4963650cef96c1c1fd274a9df0d7c8599fc41cf94cd2321821c1d86870ba41dfa1c27ec1e4a779ceae077be64e8fc3425df719075a360a0fe47c35f31b0465297eb0d2e30d6717b6878a52fb1f68fa47051e24a5257ec5c9691e2a4fd246ef94c1c2ce2e7d87e9fc794a92d1e491abddf0d085071214a68d828958688d166a983c6cf747091a0e5995ea64365e3d85d2a2176529cd4c2ed047b8290d3f44150d3f646ab24c2e8fa7ea1a7b7087d13a710a73bc389de754ece48188493b270713bd3b1b49975f21133dcfc9cc8c75a3e8b8eb0e7078d93589a1218f3f8c8839039fc6d231529aa1b139cc1441e1a28b234fe3227f1b18f131fb232367ec1e72e104fd4e9bc0e3213981a9e3e4fe2e14f09156fd91905464498f691cd627410a78d849a073f2e8e248d1f0e229a8e8fc6e72f946a4446df22ac8ba36931ec96a9a7511f44d1b70a64da44d193bc4de7a8f93d8b899cf626244488f73d8db84ba22e89b85fa2644d8e62ec1454c979ee367eb850a20e45c40c4e821d58705087af9de10354e4a18e759ca6d358f821cbaef8dbe53a45c97a2f1b2a644ca6c5e6e22c938d91354c2448782c6cf73f14d3b87330c96a6f1382bac505378b91f484244e149986166271b82c1c27e4ec0e3e15f24c73a6adb391272d8dbe51b01))
(br 131
(br 66
(k 9 14 0x26e14f053b64f510bb589db091da27c325871b828c91ca64cbced8491713f1b48e033d075a070189869c24a729b018f9099185d8b31cd3f0593d047fa1a17e3623446bf68248d922aa93a46fd7082e28d434aa9f93b270a761c6e0b3909f40839a7c7eaec7eb956224f4d0e563a367d14172bf59209f8d91b72d343a9395454172bf5c218ea993b27102275523f893a7d2b1b82881a4e9f2eddb250bb468991768da083d91a619d446a1a9f21a46aee0b210d37d91b12e9d21ad361830d3aeb0731fe4b1b0fd61b4e8e11b34dc2871d52213639c0d2714326e0693c24588e161c6c0e727848c38dcf41cd25819258d8c316612fd648fd3b4991330b21a18e8b1412b8c67f3e92739ac5762ecc7237232cc8d9d6c3116768431da8b5488b7e84317c574dc0c3bdd615c21aa4fd8198e384fd3be36939cd3f290fd0b53f66e34ed33f0efaac6c76c9e5234c8b9695653d92c6d0325e1a75d9bbf6021862750f3f16a21b036191b40d4f5514e24a7f8dc142d44090e7338a02538871023aa6c7346e4b4ba893f4141ce0253d2d2727e9bbbc45cc3ab83ebbcf7439089f13e1d4c924ee1548c70dec9385ca1c29394c4fa2d03250431753e22cd34089f70ad4779fa7088169a9ca1a16709fa40d1b649713844392e7569b0e722048b102d326e205df3f11a234b2aebf4299da9287f07321bb5de34d4f2708d369012c89f2274334d2740c0c4091a2c48d5d94349cef4fc8456e6e4dc939fa70d4e4a53b96831d)
(br 76
(k 7 11 0x479fc9f87fc2cfd4e65a69a5c7e91b3f88f698a0bf60614d1340c81a3c30a061866140e36185fe8b46c0481846ce5034592e9f1092064e14c938d90d819094bb241fc7b23689bfc4990b458fd3b4f6652f9090f71b12669bfc2347b5390b4b994fabb)
(br 71
(k 8 14 0xa1a071712e69a06c30bb96a06ed1c21367f3a813d86753953b251f2649c2494ed3a8ed242b124428f257c8714964230e7275162e54e87f1cc8ec0ca94e4424ed39aed1b130da45c4f62e929b5c220669b0c3ad870510e10e3ab4d86f94e87317681c5c46ce65da0669c24759a681b0d1b011170d38fa5a94c24ed04b3252ec3a18d340c72a07170e569a071f07330c7ec0cd318e3960669dcc83257d8d33ad392ed031870b176406071720669869b0c8711a732485dc2ce11c2d32e8c31a6fb9cc7c3d880a8ed3618d384c6c3f606618e11867569c94a650470974969c4fd4e450529202a8cb4ba46d292a32d389fa30e73371093b652212c9394bb96a734325a9495d9cdcc84a7223684cf4ed9484b8e6c93942c4e6bb08da0ce65b6113f51cc9394bbb9c962695)
(br 61
(k 9 15 0x90b4c8ea4a41642eb05ac74e53f8e669c9c548796987d234a94e5160a949c53ce4be8d3f861974ed1f52e07d17489a35f22b72347dc2d3226eb2262121fc4f89a3646bb1ca15b91a55f6255135a9da4bd5392c9ce7451521929cb0d2e0819cad44e58675698972a42d5520ff434ba04544d33b47fa99cdd63bca725ca197c50cbe51d578995c1fcd38984abf646735d84b9a71d3243eaec3e89f5aa0456d637d8fa7689f12abb5a8de7393ca4253396985f1cd76139a1ca5d61765d1ca41576493f442df739938eb2ec9187fa9c9d4e2ecd31db2723aeb77c34a1871384fd498a99ce4e24f6308d90c4d764751313c80c7c1c5f23a8bb46c8446986fd1867d91d5ace412b39395f63851d2ed6b2769bfc8b9865a9094942ee4a7d30c49ad4a7c3892b84929d424cbb9ea26394a920abb929f46985dc1552262e50e71d2273970ad41cca7548fd29d392a51644ca75da34a61a6549c2b50e545922415761d4f9415527d14e488a752d394591729d768da284750e8b9d443a120e6fd2ee2e8d11d2f8e61c2e543ad4fe51d3120b3d0793f4e74b1f2829c24c51a30d2564aa41cce55aa120e696be50592c9c4596a0db054b64b390f94a4e69c892c9c8d82aed2b1b)
(k 9 15 0x1ad52eb1ca731da7f11d50e068b08d1f64230cb58eb4c4b82faec974988eb4c31a5d0e3b461a351634c4d927969a616dca9709f90a72728ed81a2d02207171277099258c94475024f92d58ad44f9275dbb48191d69b0ce73727e1fc972ee5a424a189fa89fb03126bb1094b854a069f45a0413c81d5d274f976489ccfa25c9f0fe4bb24910c33ab4c1cd264f86558aed2a2c487204bb20640c9716c81a2d022064f49c549c293d5ce69f5aca411a734f85f30c730e629aed262349f45846b4c5d8e71730c3987343916b5b88244e69f16245d1a8b23a474f94a4fa45d1a3aa4c7c88b116510ea5a90e3a87818871769310e731f270962394bb46a2d2a1628b8da2c5fa950c9438c938526589f458ad45d88149a2e753fc6c5a8b5938954587322e9349d2e44c58a4d760eac324296beda6ff1fa139a6a0449b2424e4ae136827d9258aec8b24c4093e3ed62734a8e10399c2937cb9422c7fa4d62bb0fe4b936398e149b24458aa936f912735937298192146d2749881c7d21494e69f3e84f9264d9b44d91749a4447e725da2c8b9cd1ac72063b52f42c4d84dd7602494aece52172be44592e398ed4dc750220a39a2c76a6d1a1d639a063e5211cd034592f1d12148d2547536e5588d311b011a69b09e81869c0cb23e50580a2c4760216cea97618972064b9a71d40434df24db9434df6252d361ce43e505808f9475ca7320a9488b1cd397ca45269d)))))
(br 126
(br 61
(k 8 13 0x34c3eabc44eae3c55e772269f913708fe1331357a9c4a6328689b2bcd38593f3c50d89a5c38e324ce1a2ed410ea5dcd486b251d898af21c57a9e36ef0d3869338ea32214ef254a78d8d34cc53c6e624cca5a671d4650b2e29a8abcb535b4c4d2eff10d4252e264a94351b425764a4912ed1d129548ef29e1ac9578f138c791329294f1b0bb5891b64c250a14f1b38c849cc77a260dac953abc898e153aed1a132bb0e139a7d2a1c291a270d46c58b8c38d4eff72c9c21a9758a6a1fcaf186979483fe828d38522152851165792eff10a216a31b1c25895142bc63a0e19ec6cf18087d2644a8fab1266a191b91a3444d2556cfa42b8576464ada34578752548539ac489a8646e7e91b85cb17)
(br 89
(k 7 11 0x939bd1730c27d1d77a4a4bdf68b987291274f8a6a832772894a83270e7175dac493a2e24e8b9df0994872a12424ff275589f252859bc3fc5c878db24324755791313f2745c86cbd2e2268589f1be372745d7699)
(k 9 16 0x30c61a3c31d3e618c347ca41f65398c5189a364049b9462e1448da6f178e8c726e89a2e8fa0a342165224c49c4d8e27c9321636226c347b244dcc749e1624e9322cc38d88f1fc8b08b46926c78989312661a3e2ee12161d4c98984fcd44fca636236c98ba646186f30e3a5046194f1d4684f91a47c2c4958e4964e9bc6dc21770d09f2ee4f0b13e5dc6d3227cc342c61c6d1d2363fc458e71b8ea347da1613ca78d88b7fac4194ff31c9ba5ed38594f30e36e124e2ee1a15e7527cbb8589f2ee36992fcc41d592588737083ad0e522555625445d223f9d440d168d8d846d923ecc345dc28d3688b1169d11622f1b4693c469943f9174590e207314e53546d5c43a5270b4ca20e6459a73713f0d17669d0c9ba1b2f0e12c48d1a6751a89f27c6c34e5214e61c754146839a7c8b23a978ae48aad92156e546c8b34dc26d13a728b1849574be0613a728c984c9cfe22ee54257613a9b9c73f1018bd5d162a6495094f9cc4faec84aac9f89eaba2e360ee8d02995e6e9f1695055d9faae77a1da651428bb4347d2144dd165d85da555613e4f2ee1a1766193e4f8d97c5d89f2ee1a15e8d558ab42c9f30e3640cd32bd370c95791b5dc9ea62ec8b26e85abe726d4cc8c1a6a1c2c9f4bca1a2e2565ec39491d12b0b09585a7cc313f2f7089490b639fe7d2163fe5e619d59223a4251772a74729764fa556227d1d17134de2719357f8ff4be52c32168e88b4f89f25e7561b848490344d8e395fec9226434c63fdca32586b1428899333ed0344d0b97901297694fe2ec30c32c9ca4286124a89b0cea0e6c32ec8bb952ab147884a7c1d58621c64b0e6a1169f212bb86a153297)))
(br 141
(k 9 15 0x849872f3fd57125708ea46b1d371927092d4dd1b17276899222355e15d873f14d3098655c6195f4d3b846984c3438e12028d2562e7b18e4a93a28e9b9b49d6181cd1a4e9c44385da3a56121cc9526e729b48087330cea72a764af910b3e4c343821e168eccc8ea172511a69a16c39bbac2ecee0e6bb8b8950e1234e669d5c8b9fd0e38cc3538425de53b8c7088e42d0ed3938811168d0be2d82fa9d169f11653b0c8ba4e20b1330d4e1933330c8ec4cd3439ee7e29c45ca73faac49ceebb0bb3b986203574394e8b22e92917809552ee6e779cc3253e27c37aad221d48d25e4251a4963aab27ce60ee8b29d866d13749d3e0d6d34389f2ed4e5f14e778469c2bb10146a1a9e9fe2e45d093bca7939ee4644d2f23a94a0a5a9059285d93eb13248593f0584c9c3251d779763247523a812c47b3fc5c869273be3a1014162f1d3f9a6875983bd0b4f8eb29089a9dde9382b30bb8a1c53aae6f1d084a7cc32351d43b24548a7618878584850f3330ca74684fc94b51135593ea793c15d6851fe2be6e1fc3babe4e2267f25a308da3ac75c4cfe429de8e1531de9a9e9b4850ab278c213c43a2e6140cfe21c30a064b4590a8d8082ce4e2cddeeb0ef49dd6b516a0b329886871ed0ad30852350e8b4f885c0c8b86140d0e8d07b46abc29cda3e92338d03469fc4f8fe17c7d2387b4f48d43a159227c7f12346c5c1b4b3379263f85f1f46d3d891a628d0f67d8b91c1c67d4f923469f21f48d3da9d7699)
(k 9 16 0x11742c750d385be489a061cacf11f81a26859521fc7544dcaeb42c744099e47cd342dd62ec7b0d38fa16eb1c2324859c34521737619a69717645889be4e169b3d2a5d1f2409c226f03206c74f857c2cd33857615426d2ec3186af21681a267d90361b4cea2071d13781a26f913f89b85ca6d085a26c34b9135790b699331a7038e90b26f034f8a1a2681c5d76ed2167588719eb181821e1630c28a1e06f98088b99eb172861cfc45d133ed0b61a5c34e268588730e06f911f42d86eb1d669b3cea9d216215762ec42d3e858090349c40ceb40a15924b4ea1a74711f45d0b40e6e78c042ae1285847da6f126e93aac8f81a7c42e6e7890344d175591ebb36878abc89a1669a5c78a7c44c3dc5de2bb1272129740b24fa3e447c2c8592734e069f22e818ab23e2623e16bb76807b77adb0d25313939fcd311342cee42d13939e2af25a929274b537869294d42be8b0d89a5c9f9a621a89cb4d33f87711a96c4c4aa6e89c355e4352f391164b88192c789fcaf214da10325a2c3fce330abd1b010859390b49dd64592729da60c3369da10cfb0b1df0d4ba7c7590d24709212eb0fa46a1b033f87590d236067713f4286d236071745889a2e869841563d9b62727578ff212869fe7d4bb265e99))))))
(br 99
(br 106
(br 131
(k 8 12 0x1214752d0c996c2c90a5a8d095969297dbf4535298e87364b4c4288ea1a977e897a5c8569a9c4f87541917798cd648c93cdf60fa831f64197d1326e37e5a4a5f671a187d9fc731f69729c4f9e615592939387324d1d12e49b261645c3ee570d47495a3b3111737ca79683a90a22cfb0d2566e27c96a0ca70e72b7dca44750245d2b417eac441847b359230c2247ba0d869b3a8475363cc8366d444d90547517419e721408631ac831927988b97c55418e68f4689d11aa737c948891ce568e8469bd92c3498c33ec252c39b8a74dd0b1d252fd12540b348da5a9890590a353ea9)
(br 124
(k 8 11 0x1a627461b4e6f0312d4cc28e5b277dc3418699abe6e0a39d43ace65aa97dc2c6f8a949cd31bf3753c6c4d94e146419d47d94e8d13941a75521334e5270ff2d64a9c23d870b5788da5a9c89b80b7cfb55c7c649a6538fb06f288e234d37272fb3a9e69d5492724f0513a21d2228b274e59230ceb372524dd0e21b332529cb0d253ab4d5e10b33193270ea42ce406f99d065e8f84dd053eceb391f653bce4e9d2355713)
(k 9 16 0x13e42cfd047b0e168bd7c1f447b0e17373a847d2b61c2cf311f1746abc26ca70f751a368334dfe1869b11a8f85aa445d0b4788f22e6e1467d41ac424efd7987f1c4cd4362eab1fa668f3468fa1d43aa1c1d54647a341cd1e45ac61613f51c9c2a51e1cc549d54679cb42a686f78b80ca3abdd1e41916b107f1cca3939296faae1afb1a6216324e4419e61e6fb66c947e9e31d1a612226ceb0b9b8750ea28c5df7310aa7e89f3cc834682aa0c9f66c65522149b1744da7446c0c2748d8bbec9b94e468a8c5c1ce72f7ad85598c348ca3629e2e3ed1786bf42f8fe4ccd38f8f1273195065f1355a24465fe18c31bf62e0f3409949c817e7f397d8fb8b8ff20e3a0fb858fb8bcb5fa750a71bd023cce226cfb3aa75524b451a86fd3fc41a322872d49d3386bec3ed470b07f8b82ecb6327ebcc7e92d2570d28e959e6fd7d9cc7da1a0fefb10ac98ba16cd58a5c79840a9dfe0fb799fe2e30e162043ba447da2e4e4df205e67f256799e4299bead9ce2644c8f1572507f558af47c5c4b91e1e63225c9fa3e1607e794d89b23d1369b0c44cfe93a3269a9e3a2152d1018f94e4dc9ac743c9232d1e75d899f6631179a937ae847a2cfb192c396c2c3ece622685cac96b24f310e4590b1d35b4cba34c24c6469c841cc97408fb42d191e6d34a91926cd3908f490a143f89b34e068995704998b26175d3e83f8c3194848ca423d1e68d8a790a1425479a9dfe1e6fb8ba16324911f6539bef389cb51a40d0b203172029b0e6799a645d1b619174a8c337d1780cac579166f8579ae2f3704f9e6958c83f91ec9252f38bbec7f8d34dde63ec2e8c240bce32204850fb4dcc635bce2e1a6858da9c96a6a4750126ac910a6fcfe822e669a2cab0594594eaf9cc4dfaa5)))
(br 111
(br 88
(k 8 13 0xa63ece68f10761845dfaa525a7ec1ce60e661bf52e5587ea5b07518c30ba61a5cab22e83a8c668a57e9cc22efd47b84b32b0f98d9378184ad2739c25197d9030fa9312b92a4e7383a7c4263e22e7149445ce69508d3f62f378393708b1fa7f96a6ea525a47b3e26bb1194b82552e67c6445dfa294f981cdd1e24f091f31b02f9752e1f59f195384796c1cd29709fb370855391947b3c256321cce196a5e261cc3e4ff2707f13fa0bf52e67c4c1cc854b88d1167d67c65f6f3)
(k 9 14 0x23e2e404f150626fd20e8f84b67275406269b26245d134b87ea5a9f25ac383853bfcfb14e419136693a971863352d3ed3f07409134651a20c44ea69308f9ca34c31378da7c20d136193e971454e506499210be48ce51a1d446e72836187d2a72107d419871b4fc1e0a1314191f1711f1b061cb52e24a23673051264787d1d52f2d9fc4c2362e27e521071b203252373982c1dc24b49684fcfa9f2bea9a7f0192c1c1862b90e834e8834065b1f13a4694d8384391a838f8a724c27d0a8311a8f9b81f4e2830faa723e5b1b7caa48c893a3e8bd36121e641c65177e919435c20da47d3ae198820d9b2914e8f9337d937050d61ac27a0c519065fb591923f03aaa349588d8ca06e167879a2c17de67f05f4685f3fbec80a6d4a3fd032ca2353753c6c41a72276031f23e07179c9e1210a9cc9e1afb7caac8389f106c3282618a949d3f0723e8383f9d626cf8284fc64fd4353f1136193e7d07589b3dc220f057c9051139ca4e44e366d23ea8a4ea1a272d14e3c52d25b414de26e108bd060e26b2d5053789bf54a1dc4aa3c7c88933e2e282890aa96b3dfe8307ca0dfe4851946de6a7041c5e8224e8da54a709130e368382c1caca6aa0a723865a8c94144896a4f05838775287723c3e9228367c4d1abb))
(br 81
(br 103
(k 7 11 0x9b9bd0945d250de384ea46aec8191979ac442cea1bd1a1c4f313a66c95628f109389010c72540939425253aa6c929fe8192712d46841ac4fb1979a9c42cea0fa8346893a3484b341bd27539072d0bb3365a17d439083ed052593cdd6307)
(br 124
(k 8 12 0xfb24b1d24a24e5f8f85397e3649cd39e9072068dc0483a3f0520f3720ed38e92714f1b86a1418c6f3891f0df3f9289fa3f254388fc058624b0b10ed31e7275789bb8470a0c419c2f3589f43860220279a3692d2d270fb30cea3eca740ce55e47c3fcaf93a3efb558f33ec385ca79cdd629d10790a3e47ce30799851f37998e341c55c7e1241c7993f2be73270a92f8ab9cc7df612737a443edfe379f43ce4e1c47d9be72af1038da727997d4e8d)
(k 9 15 0x10b3786f1548ba166566b243eac430d0b4e61a2c4fa4963a2c51d7e9d48fa6e3fd1d45d4e42517418ada0c8c95b8bbeca77990b23685b848dcd48ca17411069b94f1d7e853bfc7dc2c2670b9b94f1d9ca341527ec5c7d216c39b823f4b8094e9b9f426e0214e638f90b3f55f5b071abca99bcfd022bc7d93c8f1393f4ea8ea825f1f617e2e83106a7468409570107d8cbcc1f63230e6f1b14e8bbf47ba368b8d385c95c21dc7310e40502cd0fb30ce68d10d3f48d8b87ec2df6619d59289038e168ea04fa24a17e5a4b5fb0b474ea0de42ceac95d93f4bc97c0c4fceafb0815391f171f6204c953bfd863847d8b7a16ad97e2efd121434be1fb1742ce172a14389e63ccca42b3562970d340895b86022543891d384de8d648106cd37b2411d419bcfa087053259a811054a58605f8b987299693924ae12567fca5fa20c5f8e9d43ec2bc5d064748eb0c4e60afb12d6493727f5b8ec5cbe0fa631c29c9fa6f1922735b8e97d4e8d5481fe954753715305619d442c17e5a7eb0ceac908bc7c8bbfd061cd1e8d5d92945c66c2437cb447bec10ac93947da2e7137890b0cfb19a618e71747cdc668f332502909cb25117469290e7173fdfa70a0c1f4c618ebe3cccd9387d1930d395fa395c2a723a969fa22c836688eb9449e523962e7dc352142879a14833e9211ca52d275461a26ea1c5e421868ba82538f65b711179bd1445e1a8e91747541968474439fc5e435b4697d6307)))
(br 71
(br 131
(k 9 13 0x1a685cdc8592942da7130e61cc8b46e164e4fb7e83f672969d5a69512d3684bcb6162175f7ec0466a064e91742905326be29497252fb2364bb25fa40dc22350112ec969a9c82842b0d9219295498fd42d174244b616325fac33a8729cc64913a0c24a711764883a08358e7179b84191b485179bd444ad7e0ac346aec7093e10a42d2a6f648a71fafb3350220cc918445ce64a8befb0aa2fa9d1aa923a7b87f8d87f0e68d84810a5f1ce2e89d05291cb257e87092f475297ea9c8ea0623642c32422428d42cfd30c5c8e8bb1ce4247458d2a72c5dfb410f3474e57088bd8d5340dfb259b88fc248bc8490a52485038bd4494a434321a92c2c32439cae520e5a0c95298bbf5f625e1562eafa347da6f0b12a47446c5d0689bf43f916528a523479a54e74b0fe1cd1330dfa1cc4a93ac385a5c22c730ba2ab0d2a30d1abb0f32a8979c68646b365ab1)
(br 126
(k 8 13 0x8122ec91294750222ecd6488b97d1aa90fb668ea14e6316d1aaf1868e881c751b42cc3708fb30ca711d3cd4e5f468f721a85bec859f679cdd633110245d4144ca0a9d1a46d1342d171bc8b1038ea2e89a9dc219a438ea46abd92892263a902204bb618f323a9aa831313b0320679a272f216254750c63ab0ccd282e189cfc7292a3a85dc4cf3668831d43a98d862547539c5d62971a64744bd4114e45c767f1326f0b9c90b45de239909216818f314e572523681a9c22de6496360a72585a07372168cbec26e81318e527ea1a6ea7bccd63a8610c272cdc506c681bece7170c2a0873214758b89721445d0a8bbb8811ca851d67f135891b0949d52b0b27634ceb130e38d9254061634e272f2861cc8e2866322c734b8c97dc5d86a5)
(k 9 16 0x3e4c912f1934ce113f4090b30cea10b7da2642d13699d5f2af1c220acd40992a906f36837a1437a2ecd64867c2ce12e88ea5b1340c828e59b8cf96c2ceabb089b94f94290b38481be442ce142b3cba42cf933d3a0bb8ba5c8ba0650d194d626cf66ac47ca161d41f275859cd86226d38e84587c9ce5a1d48523c2c3b8e6184ea325013dd0a633840e642b0cead32e845c2c399fce11438098c42cead304fcb4fb8592f40d3642c3ac4d0369b0cdaa516247461cb4ea30cb1668af2a51a0dec915e385867503095e5dcde2e849094752f26f17539170bb85a073761a349d8be0df1d14e8d89871cec5f44d760c68d579134dcd30bb4ac15873f3693744c5da9c54c748ba4a26ebb61b843850b23576c94488ea1453a352d10171a264d50d10e9d2363f0514ed3085a14be44c30b4d5e0973921653a158614e8d54a07377c89298ce334c698859851611a6334d4e474d392ce445e6ea5a06b111610b9294f4b11d3191b3742838d43a58a69866f0b234da0c6852261d49f819b5a6c352c6c46490c4d6207caa6031b14a7c99f130a533d6229d1b1914123576234f92c4c227cf9232b1928a517d4f039b869c6c257253ed5305125589770911d19b51385622c4e1235763ed53139f8a719225aa557c049c8a78d8a0cfccf96c4c5291a69825e872d0a54bc656309978e12042bd026494b2f09d498ea4094b1d2821ccaf17e6244ca74494a8d19a174cd1cc96b852e25b1925ae110a8d52ac62ef3)))
(br 66
(k 9 13 0x85a7c46a9c14189aadc227c7fa5e2a936ab64a245d9130ff45d87571872f0ff458e51fe8b2f92f3fd3f61d0d62972263fc7dc2c61c5c7fc4eae34c7f24e9f14e4e626ff13e27d873f298f73fc7fc749b8fb4de5292c2c3fc5c3f9fe475359fc4e8638c3951634d8655c4c8093e44dcaa797a942acc3708c327c41aad920fe4fb24418831fc80a7d7630c8ca344f98705539b67e18634e4a536031f0ef370bb4dd1622d5661c4c27e6ee31fa1c67f8288d3f44f9c661d363269a9d4a2072530c9298683107370ab8e8bb2ae0a30e6e69c4c4dd164351320d3761b8c47e6a548839388d11a6193ea99b81fe5e9fc4da6a77cc6c0cf9bac47caad061f227e8b4bac4828de49c8bb952e12eff4fd16bb0de5287f141939bdf2ab8984662e7f1f26f23682a329f71890a2e8cac45283fc4df2ab7d91d27c22ce158a5c46cde46d3e2068dcdcd3979374142826fa7a5f1393be47f829bfcee14c8d984fe45c0fe3269cbc7dbfcd64dd1946c9baec9ba328b34cbea533d4ef326e6982fbf49cb4d2e48469ce44de3af74d87e91a5f4f8d311746a0c7e9c29f538c91f264bec1a65f3ab0c709020de8346a9c20d86929251ee8db0c11b1b41a9e0a3dc1f4fd41a9e6e252f77da7d5224a8325c2071735890b3c7ed0516394f30fd384de67a0d4e1fa17dc2831cd3f37072d3472d04f9929031921cd3e2567efd1e7279484a4ff5149c17d0617d3f4390bed622943f682b10b123516cf0be17ce69f24e7ea3a27e4a24a7f0be45cfe838d8899071d0fb2572b24106c38d84fc94a793c157707)
(br 121
(k 9 15 0x19f05156e10da1ff312273f41c5db3cfa4ad0744d1b66b248399f531562bd027089329caf2ad932f12d83841d527d40841d527d8283ec650770a7c27c8da328babc5594e5f98a0e46513226bb67a3444cda29c872428da7c49df689abcfa12f89aac55abd3a2ac57c851b12f93a6a908fb9cc4d1af919a7e90945c929318bd7c8e44c57e1307398fd2268397ccf1fa9f9b9174a47e931469cc49cfa9f7d83985f8b8ff4bd3f89a5c29e4ef910619a7f17e9e4f88d39c1e5a25c5344fd74facf8cac47f8835385f20c839cd3e4644f9fe7319ecd4585f1173ee7e4bc9592c9c14e7952c647d8cd4085f4abf42f9fee14b8535392fa341b473468a7978fb0da3c916a77fa95562ad3f1bc53e5a25e82ff33c4fb8c5893e24c9f9389f46c1c234de23aa50de8d7f90725a83c9c52a0f374fa9d76294cf2b69f9417c99f132324fe26266a53e64e1c43997e2efb1f2232a54a8f989b8c0f937c4d19468fb023a96326145a9d5e5d)
(k 8 13 0x13f292344183f916fb5791746c69a272f53b2489b841452746d1a286fb588ff12f61c2c929871b70cc422e5d9173ed86759484f986bb7089f42c7fb0c53cbd924d52f1fe97c64899d43992b2ed869527562971a67ca0a2729d25dc257503334951c24b62e8d0fa4aa5d9225a7da7c4f9f64e9fa3ec7db0e5a750a7a99261d5864fd294fc14405020eb2d0a641c6c41cfd3e106c34053af912625e733dc0fe524fd2982a7cfa20c9c92e8166b255230c4fcdc3a8a746be42447d30d2e30d061f51733d26186950974de527d4f8a71fec3424cf083988a796c5d1ac95d8830833e99a7f1067312a66a5c98a421f652484939fb29a79314a521618a6cc481ca5218b864a565d9f49d242cd92cdc3999272845a0c3cc0c24f293f4fa734fbec498419fc9d9392e5d8836696344c46a0ce6192971164192ebb61cb56307)))))))
(br 93
(br 131
(br 71
(k 9 15 0x7ca82d3398be9911630d0520a76cdd3e85093778c385861a4da61848b30e0a24d0513e126ef42cbb2d768d3424a721225e5a8589369b0d922130d2369e8c345e1a46dda45dfb371164b9513b4fe30ced0e62a873309761645d297ecb5621872d187370aa7f11b9b861226cf12e5aef21a769ca2ae7330e5b0b26e94a82fd12d7c84f52d8f9b586d34ca544148da7dda4b51b4249f6486d1de9f1fac34c8435219bd0c9bbf445ced9bbbd62cd0f99290b4c90b0c23f8fd42ce6b10e2778c385be4588ef3f61214c4717c4b4c89fc2cfd61ca52a474f91c42c9434fec30b09719e4727cbe39bbdda1df4d2130d0c34a899494fe49439b0e16265df2d1cafd648ed227430c314b96a37254a92576c2e0a37c4ab0ced1326f9daef0a614e4a3953246c949632d6182ccb4399871b76c2c4a52a45c85a65cafd9b87ccb4931cc2f99e532524b5f3092167ca643b896be44b4fd30ca52ac3699d424d1320e2e86a0a5051d1e6a0aa3179b8994240b33b96bb444e5a0db314866f1727290c159a2361b65a0f69582d7caf90a36836c14aa83059308298b4da4285920a8ea826d1dcab3705313dfe434858eb4d861328bc6c95c242bf0144c838dc14849be2a8962988fdcc8e0ba271525158d061e6a5bfc8fa375f809093cc848b0d062f4b77858507170b1aca82ff1623fd61a0d7e272d22e6f8a59e658a172d46c90b95323968276cdc79a167c91f486822e31d618f384b4ce68d)
(br 127
(k 9 16 0x1463d9414ccb496c2c1f50649c9c4592652d273db4c34d164850b3bcd30a55a9bf274195c8e95f909130b5958a641a8c99968ad8a641ad64e25b13698a6a648da2ec90713e94b146838b96a2e6899e65b0e74b20d332d12d4ca961332d486e621507410faa096a46d214b532d37791b046dcd2b2d0fd29a4ca308d3f55f96c4c528a5a0896c9df249c282fd2bcb51a836f9fc4c926619e62427ed0446ea3051fa30c99858c337c993ce0224cf377cb6e61c4852649330c9085393bce6e9f1214b62e5a91d0e24c9072d858a0a6441ad64e504476825ac9c3ccf6324e2519332d7789522c51a26e57e87ea5aa50758ea827d25a8990ac32429969a5c4c91a3bc8d3f54a242516c68d1de7ea94ae0f67ca64414f63f95f0fb4b1fcc68d5183d9de7ea949926e45c9996a0a8d8988da435f08546aa496a36fd6191d152264a5778a59fd1b2d14a4dd4b5051b210553594b29c9de6a7)
(br 57
(k 8 12 0x4dd4142a943b4e222d0a8d13246d0964a821c445d474a6125cd4b769ec52e2ea3a665a3cc94d1da67f1291f2a0bbd4a246fd5884b5219ba831724eafc151a1da4688da093b106ef57df212923d7d632d08d2a95157e37052361f47ca8258cb64e424a5234b17ec8cfedf2524252d071254ff631de2ccf358d2b2712d4a9df0d0ed1d4df24e9996846a560b452d8a925a8dc2c13e3649495406ae255befd0e22735b2cc7d4ac9e4646c4f0e24c8a63f4ef570f33b4e21f453428504aa7d4b5332721a4164220a3bd8c434ab23939fa77b7e6e9f)
(br 50
(k 8 13 0x1411da3d9472d2768b8a386d2c4363a94b4caf8f3a589309358a8e6e1e71d4a5a6772829488d828fd2364622e8d30ca324e6e3e5051da57df2918f924c8d82c6cafa47293fb7c7e91b6487b07baf9fcef34c94bf54a1f461a147e9de7b4c90548c8eb4ca5a4669c340a390c1491a43416fcdd1aa704cbf44c8619632d94875264b19b9c494b4c50e5a4a51d9bcfcbe2d4a525a66ac417d630d3f869ca47694a4c92158cddde9712a4852d898e28582e9332d7789312dafa467f9392d24c99295a6099969a6ef099968b19187b6997e1a2424c91a8b11d93a4e6ecf)
(k 9 14 0x22e2c612699fc4c8919a71f46a9c4e50964846926779b9a6ef18604990661d44ef0546b7c49d62469278284c9625f9bb3c6989bac4ee23446c14618ed589232bf05469ddbe1a634c7e850df919ec69b0c8ea4648e2e8d53c6c23a8b92744dda831f2d30ed419a6a70f664885418832ce96475a67f7788d3bd2312791ac41872da6be49b861d353b45e5a49e46ed07b3f848d0c49d067f24ea746c15be0c342a7640cc33a8c31868582cdc9386b3894342c8d3e3f47121630da61a65f38cfc2c4a541884cad4134cbe7f29c424fe1c441889c9d2e7b96879a54ed1e6779b8214fea569bbc778971da9125a9ba467d12ec3388c30faa1d0493c143be423ce4e3f52781cdc9398649cbe53c8d0a9f27644c71a1a164b5de2467f1ec768fa1f56252a0e4e2d436a95a6cf226a18c31d4969de7ea95061632d16252bf4ed9b8712a442907270ea52bf646df948a70b14189134cbe7f07e97e6e49d4e40c5a94e849db2330ce29f1234a89da4e7d0ea20a96c9cf66997d06076c9d0669a14a39bb3c48d277c89bd0c91c9dda2868d11a1068d24c4fa14ab2782b7c42926598c90b142cdc4a4f72d418a1c752969bbe1a57)))))
(br 111
(br 83
(k 8 12 0x246ed3843890af910a0fe853e8772e9f23cc388bb237687d435c29f1f23c8fe25b273f4f6384385f2a097d0a0b67f086c8cfe9f1de7e9c27b3ea6447e0a849fe27c919ecf98d935504769ee2646c47c832ae5b091e313778ab4141f6ba9ac4dc226aa0c4dfaa50eb9384b556f9385058f882a5a7cc3441c65fe0ff4154a7ca0e3626f2115b7fa6f191571f12d3d8a60a66d1dc7b1ae9a7cc6de620c3683ec1454b84f73f20a0839acb5fe20c779b9e2a51e623cf14360aeb898106eb9bc150906b20e6f1b0839b9d70d10a10cee459053861a27305272e178c4e468d)
(br 59
(k 9 12 0x15f7cc6c19f29afc4ca59190b15062661b8461a268d37c7c9190511b0d8f9292535f162469417e93970c8e275722670a0a47c84bbc15d4a58c4e52247093e415c7b27d667cc16363b4e10f7053e4828f9385de91a7c82a468d86c9c5999e226a1bc54a085494aea5a08ed0fd78a94969e29ea82a2b84f60e27ea0a7513578a944ad1311ba29d646e1618ef0cf969e24b4f11db4591c4c529664a646255e2fd58896baccf15e2158625689c8ce7452871b075d462696841d1495d3477d2c41d0e321ccaca132b28aa1c4e470d266a29455365a3bc2be572312b2ea94cf9abc51b1720a44dc241438bb4e1499190fb0511b44ce2ed0429d646e1618ed236e14153e45c8da0a89b8489bf54a48ccf0a58b9355052389bf56215e399fb170368e7058dd344d62610b1b44e0a3f43994d78974908ae858ba947984b6a7138294d28a90d0476a828294d86d462eeb0eb2be2e26696a7255092af89b3c58d1b419fa085a6c652126a46dc35986939504909fa8b092af89c8d1b37)
(k 9 16 0xc37f8ff41cac20e36b33bc1c2528f333d1b1f8091f8288d3be1a2466f30c9f8d84199f0d0cf46867a3507197f88b11a75a3c4688b11a8391811f7182a35d66f0b12351ecf89833e1a1b441b3e32ff2461da30e0a709b51f1b09db863686bbc46846a3dc216246a2c839194a2c48d14a4b51a8367c4caf370f644c55bbc4c9da1b5561d64946a0c418992c4fa236992c50ab3378ff1f30d21b5120a20cb32522adf2ef8687389cb423417e5a8fbe5068990d25af97783da94b159c6c899de48e361f252bbd563b499234f986c24fe48c9b956ef4f8f30eb21acf0e686c8cff131f24d541534f94688688d29612ab3f89691a7321aa30f942aacde4353eef07ea165227e362647b05d4a90a9f86acc2647fa948d9fe8d0ea5287f9551aab3f81f4f646924731f2ab37a0c8e25af94dc678595c25288c9551acf9bbfc1c30d107058dacc418b1599295287f0a594a0d9e14a589667f1ec33ce14694a8391c4c949298992914a7caae123b459b84f986bbcaf2701ce82991d6b112d7f8eb48ce61d72d78a34fe1414c9622270d286f12ad1a7f8f87d1c341075954923aca6a826d39a344c94a156424e6471e239c4c759e22272d424e63ad571f469fc678a527e43686cf89889b3e6e574184c94b2907d708e12a55e294fe2948e7b10a3e878c4c8d9e2953fac449878a943c4feb14a8ed3847529506575983e9c2769ec9b95670d04b111251509435d68d07b29a8d2c6321d68d9687b2c444e5a8d789290eb4694aaba09fc132b33dabdde16285282618ed4f4f630c8cac5d667a5458caf202c3958af779434acef4dd120c336cdd4315e448af154db139f99e4ac58e0b37137a28952bc55a88591b6831375a351f17)))
(br 121
(br 127
(k 8 14 0x3bd130892948c82ecb454cce3a90bbc999125291d9fb8d3e33c908538ecfd1f3713325a994f9c60cfa0a6f1d0fd3e8a55ac65df2724e3f6821eca59695ba584c9fd5e3248d11b312022c32d8988d3866f3f47c5c3a9624c8b89411f4b5adcdc4b66f1726e93893d354b56e2f19778ada4e2966f1d282968ef1c4b191ce19bc5c4b62f197188ecfc8ea332126e96870cb67f1725a7e8e19fd0626971272e893a5a8ca7dc21f449c973e9ed9212d98a7c3e9ed3212149cfa5355b579ec728aa1ec308ba6f57a251a0da52cfe5317c9685d8e93e2151a6b13752e3a6329682a3229f1b4ce028b86d29e6514b53e3773969ed4aa7)
(k 9 16 0x11b04c9f54e4a89526636b326a9f9f20e297266523e5571302ea547c9c612133233e45891a1f5334189b8c8992506f46d048992a49e4b05237013b8649ec9a901a6a341bc7b4c83847f96be51d25a8d9ed4a2627cc6d1a6506d4c93e3851a8f11d709d67c8eb3e49397d2a1745f1fd4a23c358ca3acaa7f46aad4f1f11b38d1a2648d9c68da7846c6c2651aab1239ea8225a8daf94148d2da7b8cfe11aeb4793711a8f23a46aae3e11a8ea821c653130f62027b8dacc4c94a25a91d3e36a723e25501a18eb4fe268f57c5c2564e8f9470f648cfe53d41099a0a73533792f278981c52f139b91f13f4bc4c2648d808993b6273747b3c3794e29e5a579254749bcd434e9f29252a6c649aa3a93929475353b91d53cc6362ac478ef3711e384a53e4ee08ea502eaad4b4d1a61765af90f969c754f1b8081ee9a908a52366a235f2a714d7c8d39a895296a1cb44b52a27c7b215dad39483fb242648d3f92b4111a3dcb46487ba68b123683197188911aa514146be5572784846d8caf23aa0b8c9bc8423e6f1b131235923b4a6a36320e3a79ee5a2cc2eac4991128da0c244b63629493948a555842a94979bbf62e27f250ab56dfa2367b66cd529067c9e52334b12343e9ec3f8de4ba65c64748d12149d1af955d0446e6a9da7248539ad99f1913211cab52a7e1ed9e2af2914ae34bcb626ef))
(br 126
(k 9 13 0x59c2c9a8256829991c4c475927088dc8d1a32499294529ec8d9463da34fe1ecc325d1e23278a467b0a63c4f7130c34c92943519226f148cf6a7132b32869b8c33852e8f57c5c9b89bb8d5e4c48ca3a23b332328ed06633712a9bc5d1e4dc5893295a3c4de3a8cb8c96841b4c699ca473d91747c4d2e11245cf74d5044c6368b9319a8c325a7b94a82990fa434e5448378f66d4bb24468f689a2ee1072a14a68d820e364d6272d1e3173da954eff051aae4e4261a25a699ee262a32514d84c9c5887b529dc4687b52a9e361f4a742496a3250ca310d649ee13270a51ed4e4b51993c6e5226e93d0452a9c4ba6e938588f72999c340a24cd052f1309aa527b0c641a954f1b7f893a6e7d0f6479563788b0ee4b94ed3429b48d88546c8f9d8ea14aa755cd41ed1a3aaa63a50c39a66a1bc41e3354691911ec98e88f2642be6a8da0a244c87d49a5c6493258acc84a364c8f13da962eef)
(br 141
(k 9 13 0x7c9a6c320a235e2448f14b6631747bfc30ebe30e6e234f9a39137f94b2ac44cde2e1c659c9d174cabc8e9da2b84fa641b5da8f988479571d808af06d76a3c4795e161354a6134b1fe9494d76c646992934d669f25aa31313e6961ecf9968d32cd3e07b3e65a7f27c8e99938a52cc53532f11661ed332d0f659abc1c72d3d855bc4468833dcb436cde628f8b88d384789a67b055bc5378b9da1ec2fac547312324750b9ba9428e5a0e6ed16a50d4b57dda8569be4eeef069bbdda0f6950ef34d3e3791f3bcf66d648559a6957c9171873f0de8906d47e0a30caf8b9ecf94689507b66b24319051de3fc5cf67ca354606d54b0c30dfe9f3b4698451455661be43fe0a187050c3829ee7e1fe4648d057ca34559238b83691b0506d30e9a46c65fe13b76935a6c642bb4ddea5428a694d989f2ff25a1b6631704f97cc3818a53c41546d8fcb5fe2bc9895e8d0a541b0e2f350da40e6ad30fe949230559a92a36cc51a1f5054b4a79c7233d93e34d234b5f3271063f93126a89468d32cd3e3c52d3d92d7cbbd32a7)
(k 9 13 0x2648d4346493246c0c1632aa5b0d2ce4e504379c22f86f47c2e6ecf03a95e6e33d1e2648f09941cdce34b8c90ba7b1278699a9914d3865672a7e449f28d53bfc0a746c651d7f84d65b2714e96bfe1a1dc5a9329785bbc49c368fa3d8e14d5e21a66d33556a78f9130aa859c2b31563c4e161870bc4f6a78b90b14155c4c0ff43559e3176782bced85cdc3849cca626f112d25aed89a2eab778993c4949e31722e9391742e6e59b3c7c929848f18b9371373b9ce16ef51842cd34a9743b9d434ccd4c8d32e9c2a7075cde160b18cac69f9a74789b3c8e86d4745592a5d3363e1539697494b36121326d1332d1d68507b1b4f925e5aed85875c7433da625ccf96bb4a0867a7f356496276b3626ef0ea1bc758e8eb48430d2e6790b75a54ba23a61a52750f68598699384da226af7683dbb44fd0336a64c91de4b99eb166c5d1f25))))))
(br 97
(br 111
(br 128
(k 7 12 0x232ff1fb171378c9474de3625c4492f431c246cde2e8f0d58c8eb1419bd34d51d68f4688d275c31f2b7132262748991fa6889ce60e8d8284ec7c83c6df244c8dc148ba3689cddc2a91534081ee0aa9386367883a8bb0522e8db853a09745d9b1904bc65358bbf5aab30ee2270545d5e2648f24a6aa5d3601d6a3358bbc5faa5)
(k 9 16 0x89a6c4d8e151c1c9b87b8babc8c9c2839198b91341c46c5c8ba0ee19ba3c06aa3643afa14af2887128c8f20e9b9490716b13708b1294a2a9aa0a0457a362e28c46abe6e771197f8a914afd83894cce26095275fab12962e9703f4a6a991a6e2a4ff4b8435c28ca5d663fc7b21d3650ca5a331f41ca1a0e9722e81a0e4844bc65ff374791320e89a6cb328c9d1ee26ca38384ec1c8287b96a4713438b313b0744d2ea923621af746d664d54326b198f88748d370a921a5e26af9c8252a92f9370726e8babc11e2e838ff44d1741e6e8f119599461fe6f55c50e4717075a9a558c9c337579dc7fa260bf1741c4e5239ac4dfa28ce20bf075490d25b0712999c4d3697959d41dd0a256754b894c1c4bc5dfa45d1311b4e4de9d7084ba6c0b8ca4af2383a260f32b8bbf54a21a8291b252f776c647694a4ca6c4e495c6e0e46e26e15a8ff44c8294b8fbdc9193748e5270846d3b3982c1c237058f9394b52325a4167213eab1b8381f49d83ca53520a91ce6268703a87595c65fe1f282a53210b3238382c9d535384d54ae2e4d49389a5d52830ff4d820a94c650d99a363f646f75988cbfd1b959234351b14a99ab62349b868898cbfc14b2146537039b8548d5a1c852b0ff82c6c3555215ca0a52810a6a2b55fb2325276a0a6a90505794bb4e15a9c48d8fd91a547691a4d9c246c7ca0b210856a8d54b4ed38ca553371aa0ea48d2b76ca42a72394a043b4ead554840ca5fa11b3e9db3770c960e9f))
(br 131
(br 79
(k 8 15 0x20a712832510b968d582a0ca195285cdc10aa93b50626f0b1660e242a0c535493c7e9666687ea144294d535739c6c4d9fa2154e23ae15a885355530311a2d4712148f8588512982b5552eb081a056a09e9fb2947494bb49e81548e62d4cd1cd3248d054342a50b50e0a50d0b3f64613df7290abca616549c33714b4104f919f6324e121b2921670c766ea094e811065989b94c831fab31ca82734287ea14a715713cea4692110653ca50aa96abdc1b5c23850a2a5aa0ae3eca4ff3543b4e12bad4e297)
(br 71
(k 7 12 0x830b185cdc9b9371fa0c32d4e616839fa2c809f70309b94e85468832149bac616eb2067e93f85838d0c4abf4e140c7e9c24de07470959692d75c2d62325033854e9719238446a4c8da5b0b9b8fd3847e9c3010814692ac953a8c255064dc949398ec4c369fb25428928839ea065710b899852e47442a0c4a9094bb254ed3)
(k 9 16 0x1ee361c47b215219487d93cd36aaa49ca0264890a363f63a1d4c920e52a9a79bc4148390854bec94ce64a24a6f03ab54bed313a26c6f6aa0c42c5f34d53378ecfc708e13b464a03054743a99241ca44752d64b55531f11b6484e8852a5aa1aaa98d93c3f48fb853a385530125246c81389314743292b296ab25ee20aa9758e13f40c681549237e86f275c3010fd6683d8df1b0fd9cc348dbfc3f42acb4de8146b2546236409ab01324850a3355922361b652c9b09291071d42cfc2a5932f08138499356026489d434d513a42ca5071f69a9c389521aaa921ae1819373552126e6ac743f55112b399da16a1ca5ee126c91d4a321410ac994a462163ad5698959d44e9ab010f74aa06c90c9afa1640dc2192f740dfb4f378336421ec5d96a0c859fa69cac90a2e8e90b474de4ad1d32cdc1f536388711a634d0a3895d0628c712154e1c4b3192a73791d324752643267a7d9c44b4fd3a9944d89cbedfa325c23f5a61e475518769d4c93895cbf290d3418a742881cf44a68efb3891d37a742f96648490a142fa6d0610b17495924948329c34d0a4d8755497c6f8eb567e4a4eb34c96a6e17ca769c7451e5a1dc9b3d8eb9586a97da6750e128c999b8e14e9ab0111d9c8d3968a72167b94e6f1324297c959a673948389faf734e1a2067bd442a4be3f4df3f0ee3acb5aac99790b0e20ea71354a70e26aa0d5250d0b44c89ab7214d83a97ca720cc97ecfc899132269b9691390b4dfe97)))
(br 123
(k 9 16 0xea64acc419c62cf0b59a7c278de7f9051d71948d374fa9ca395e20af11f485b35061c2af8089b38494c2c42d667320af14f8b321a71a72af12d5792f0110b45d1f4355e21b3538486a5d4ec91023991f818d31ce124947dca61686a7e5e0b396ce40e346abdc30113553b245a94e831c6538e159a7e36990fb5787534c9c91f92a6ca78e82e8fa3853a48c54a0a4cc6c47c6f91ce51aa780817d1a86bec86a364b50d9c86f2471b2328d931869ff3946a9d92a325297886a32757f88ca953e25e9709748d3f94a3286ce410294cfd2e83038c8d5ec904fc57a1ca6168ca1a9f7d84fa5f1912e298f697c7452c6c1c55e8e90620ca0a553e1c24cabe0323718a923a64a140fc999f91d32464a029997a5c24701202c94cabc85a468d84a633334bd1b48d0a9f5989d46c97a368c86f1ee46e306f919fe8da0c4651b1c72342a7c8ba4653d19949fe0fa978694f8db254efd26e1f67ecc69e10b8ecdc830c98bbee7e4e51d1d6c98f848e72fb38cc91173da0d2e23aff23e7dc0c46c153e2868310a4d9fa0bf0369a7d4a247352024c491ce4ea8d07b9a9526b2428e90152846a6a7ec0646e3579173fc549a71f08d3f50a54c6c868e2699fa215529f135435174693534cfd0f6615190d45d2e46c40c5d52c9135469fa234fd5288d3f6460f7234e8fd34d235186334cfd4bc054ed5)
(br 127
(k 9 15 0x22ca3207313e44dda64dc89a6e4ab25011fa8345a9427ed59b91f1ab3781852a0c778d8fd354770a96acdda69f1aa3c4809011c5ab4b20289b4d1e2941d512a311e34e725488f1ad4ad59b8fb1fa8f8b9134349bcd49bc2c449f2a314b34e0214a9511952a0a7cc063e464951c65689c6c9594b8fa2647d13699013254b27278cdd4a42cd37cb5444ebe69bf4eeaf1327e9923f4d511a4d5324e44648d30a94f96ac048d8a96a86d7eb255e1ec548c6893e425b4b4cd1ba68a97cc045499a2369f9ed2a1327b46b2546a71139a86d335134352d8591369869a4c80c2c64a9c232a71d65a69ce54608f57cb44d93769c84868a752d3f66842e969fa0c498c337106a7216a3823e8f715366e7596c649a8631c4a9958a195c754d838abdc615d4110b4d41447952759b896c64a953c7438ca709d80cd4c629ce21f6719d553176a86495c86a3b3342c1623ad6e3a8ca1a9b041c750d4669656c9599cac8ea32e314f56d0222f4b4195b4ad92a713534d061a7353a89ac5c1533f8c823e7f71789a6758e92d4644ca2f4114e215324bceb3964c4dfa97)
(k 9 15 0x7513538633391c27ca0b013244aa034b0a69d4eed305360a7cc04c9309db3726a3b5350a5ab9d75d859c22023ba8e7569c942167cce4cd8d9011cd393344050d46a6a435c22461d4c9a5cb4eb85cbc42cd3308e1234d38093734d3f1b3b88da7c66b250e99081235d67d8fb4384a84ace5f244c2c8099213c614e4eaeb3ba8c3d91e0d69f1f25290d75a3e6e14a7cc2c1f27511ac985d2cd322721059b36021667c8f4613ac6c12b4b4e6e23251d26f39ae891d1c264c33786bacee11b37acc54a16f926e8c91d4e616eb43b54579a63244293a54c0ceb0a547b4e4a0999ab2464c0c4a632eb1924192920d0a40d32d38d838a325492346b24eb12942923296267db4daa1f2474f9265d701044b348da3606c951a9c279922a454c6c8c93a54b55d61ec1c4638c9c21c5196a83ee9683325fa8f1aa4e840bf49913ad58088f355932f4b84ba042167e7b08dc8dfa4dd3197897478d58fc047e91b11b4acfc973884aa5d02c951892a6afd226464a959b5492a264951b9ba3c84889d15e24de3611f2d11ef146e4a48c479674b14b47a5daa1e34d14723266977e878c9475a362369a92a8caba464cd2efd26e2049aa628d78b54b32b14e3c4619b8f1928928eb9ba3ca7518f105978a5dfa44ca72ba4d5e254cdc478875994f4b1664794e9aa5dab1d08d788f14c828d024cbc64a16653a64296960a7a6a34e12966e8f8d89abc478a37237e8633f48d08d9bcc47ea9442d193f4e6b3121a5a6a23ce27ea5c46e868c92146d1a4d5fb236ac04384868e68d97a3623525296184cd9bc6d1e23c7311a44b3546294b31668988d21c8153c8c43bec8f25e2947547a5dfa1cc8b166870eb3b94e8d14a4ddd68f07121a7e9d51e976ab255f17)))))
(br 100
(br 87
(br 106
(k 9 14 0x4944cceb4d8d60ea759851f370998592334e265c44cd745c67313759dc7ca02759354e4a989a1c44e8212f2b47c8ea3f3714a7cc4e66ff0d328e162173129479be63e4143e50d99bfc9b89bcc5330b0fa85c953607d85a643f8991f4a585c95660e63dc8ca50fa1f50e4e532b313d99a4af907b9fa467cd06272710d42d321ac919c48297c4699b018f90d05d1866f1d0634cc7d1ef712d4788ec4d0e0ea39a3c436527988a7b16635a1e6642d1b28a8ccccf311a334fd436525587ec65e723145465232ae8f134585164a52c9729a79c9e32811458d885d764af91314a69e0f729466670d3e91b0cd9ac4c9699b0b13148cf64b8970eb2759c3532ef12b8c87d82893975018f9232331b23e918f98dc049387b99a468dc35de23b014149992f4bc3480a0b237b847d5b31ccc7ca8c29636294978cbcdfe14a46cd49abe41ed1aa916691b3448cf93b8de21a669fa651747ca7e91a34f617479a35033914a599f23788d1f47ca943eacd0e1f291a7e5b3dc9e26a707329e3650dee938ef25a7e9dc1f53240a9c9393f49de61d47f23546514a78d97e460ff2d0ef4b0ee3fc9c7ed744791a4d62616535779cd4a52d5d08f46aa5d625ea73bc2e886984ea1d4e68f11e18d4e3f5def34b8399f480873184868e6668a793954869fca937a1c3f4ea3ea5d6717)
(br 121
(k 8 15 0x1131fe8bbf47e9278485729cab8b8ab24f5389896c4dfe6d0594794d1f32d23e8b9575d2e8709a629d1720253a64ff2f0ef47be4899de46d2718d4e7b368431fca72c47fa4e7b7ea948ca3e89896c4e4e1323d9b4398ef4bd2e29eb0cb53d5554d93a04a9a5e3daa6522cc1ed52a70c20b687a9bbc4956647c7f7787c98c7b53c9e364cd1b14f270a707b8cbbe4e8dd345387b77cb4898972a5278cbf5fe7d14e3bc7da9e324e52789854a731f0c2548e7174788fc4c4d50e8bbbca5a72204f9938919ed52a78d84b5394c54f1b25b13263171318d8a945e5a3ec40952a79ca4f197fa34939018f84bbbc599de3be5255c9e122ccef8d9232ae7719e97236409572789929099368599fd02225fe1fd57410ef9192eb12362ecd)
(br 126
(k 8 13 0x1eca312e28e6e9b1322664ab32524a63256d254dd29859232cc91d0c2cc7b949f61afb23225a992ae721714cce616272fb29d09919099a836902992ae831321a8ca3a4750d50d2e286631cd4a4244a53d3884cd05299bbec4d4a93287b23502a79187d21a8da648dc044be1a4d636a759bdc12f2b9988eccc3ed066e08725eb69fd06264750d28c4beb64e4a99fc4d4eff2268da524cd1b25a439571307b97cf72345889a3c18d2999a26919ed4e3fd2925323236436467f95349e527b3e91b26c506268dcd489a4e8d91b2832794c2532ef046ac64629d2f4b859ca4949670b12384a3425d272529bcbcda1de89d5c9f414c88d06366cfc588da3aa5c18d2e4dcfb39a951e17c44a344d51259b354717)
(k 9 16 0x1851d1f25d06199a124f62e18cd3539b4afa9a848738b83e626630c6d353a343dca73d88d44897ccd0945c3d8c6a736b3485a2e0f52d1a642dde8bd754a45c8b9de5d66c9410ba2a04e53e9172a6a0a6b1312312745e26cf40c2d9a4b449c9387f69a9df625271235274d5ef091371f6ba47d379689bc8c7366c2c938a7998fb3996717069a4e7d1359fa4e699b67a4251a1cc3b94f390751761669a5c3695629c7540c9e5a0cf1de164da4e432526d25b710aa36cd59b1310b9c91f45d314790b14f2719ecd9490925a67ce425ccf9492d9cc9e270d97826ee134e5e3bca73f9b4778f7398b33bca7939f49ba267789198cd353a349ba26779450db2f53b36369921a11ef727e224eb47c5c7dc9c3fe964b64e1128f8ba9c8b82262f4b25a8bc9d4f1b10b3fc8f9b90d7d886bec959f621d124659e4dcfb2bf1f7cbfd4f3946882a7f27092cb64e224cf9bc2c4499eff0a74c902448631253bc2c4799e712e87114e59c6c8dc94ca4053714f1b46c5d9aa3))))
(br 85
(k 9 14 0x4bc66a3c669e71f45881a6481b34d504bcda995289923d9a3cd1b6ac5cfea72369391b3a8f33690d4749cbf446d3e854488d9a61fd4f2f282fd0e57ec754a29ca37cbfc29de64c853c4daa4bc97bce121cc539b41fd4e44caec8d16d5116857e87f22625b2f8ba64d57587e95242c94990f94291621612870d5214ff170916a94a3688b35672a78d82ebcc3a8da9914e5484cc34fed511b369178e87f46dfa3cd4d3f6128593bbc698759f68ba14cd458fe0fecd0709de7745881c3481c5cff2f4c927096a12cd47c5d46cf19e33c428e622e730ef3b92d4f48f93cfea536a1a66a665e1de59a145290545dd68f11d52a9c1fd4a0fea596a1a66a663609ad45418b8a78ccbc3bd0b1d0fb3f8cd1067da153e1dc9977c8c27cef42acc1b4fe2567d9fcef4291d20277ddd1ea57e839a7c8b9f67f05d8e8551cd31868754d50d7ea24968a78e84287f32cd5faa53adaaf7)
(br 89
(k 9 18 0x9793f10744e832d779c69723642443c6dde0cd77c247da127792d53a4b0710977bf49287ec25de0daa553c6cfe1f43f99f07698ef2a46685299aa79c9fc4fa02779cc869de548668fa9f398651b4753fbf5ee7b10b1eee134c71a1aef0ef948ef86cbcfa9908b9179abf5ee07f939d65509f7592f3f0fe7592f0920ed30cd4f51d839013bdfaf74087781f60f413ed170ef7989583c24ff2703fc1c83c25deeb1de8b84fbbe12971fa19f3d474fd83b4c4749f254ef8388393e831619383e9fe9eef7ebde5203fc9e12ef3ddc6424a6c1d1711d4f62ef71291a74d4d4f9475de8707f47e4e1ce0e7ba7e368512a0de958687b2042e87e9530710f1732b354e3f43f91b2fa140ba7b53840a730d3fa55ee09ca4b0b37a128bb344290942d070fe40c5d9b2902ac9d2a1ec84c1d3966c359ea3093a367f0ca434aa49cd32e99aa30be2a4cd10e40c9cde17c7d4b93f4b41945551c9c30a4f1b3fc5d4e10aeb34c496369389e95221cc31b0ca3e8ab27539fc29e4e0fb2529cfd9f8a70ba95968929fc92cbda69783846d0e850878d9cc23a6123a7d2a50e53b4ca08858b94e41c9294e8bc6c494a78d9254a52d83b4cc214f1914ea095192c1c53c3517939fc99a4e42c92a3b079f87510e409765a4642ec347e85d968751f64f0769a5dded5)
(k 8 12 0x335250399293e9c4fe4bc1c5288b3ebf441c83d043360f2510d7bbecfe3fc779f643652f74587ba0e779752ed5236107373edfa3f471c251b7791b12991bf5ee24a94a0c92a167e8fb20c2a97c53939ce0e851171370b19b134b824a9b93a067f8388b2124259a9779b3c1f5aa354fda5852bf452b54c2294fd818918aa23298c34fad56684699a7b3f48f24e81bcc48dee52e363ce4ed53f8f312779a54cd2952ea71f2214cd22ea0cdc42cfd4299b25838759cc4690a1d48d2151e5f7b88b90983b342f9fe4960e750ff23af72fa152e2363947fa2e83c369621a6393a347f8711fc8d25e2e4360ecd5382130749d3610983d2c86c9cbe8d1273dcbe850e29b9e642d0345e4a1c5255392d21b0983b359ea3))))
(br 102
(br 88
(k 9 13 0x2cca31be51b3c90a520f6df46abc2ce0e1fb1720f2551894a8c4eaccab6f9fc3dd173d9d637cfb83883a8d9e8f0fd4954d7d9da25242d1741e9aa35a84ecd54d20e89ca5be970939313b92983a8dde2cdee3fc49486cc61610a7f3be46424b5949ff074b8919ee7fbf443513779fe7bb544d523779ff1b04b8fe45bfc3f9df2990927131515df230fb2986c1d4e216a349cf721289d1c819234a5ee10938d55470767a0c20c794c87599e8f102d5107399071076a8e7233f8f2992a88ca469bb7c3f90739a641de53c363241e6e4850d10790a1a9991b54fa2046a9370f2a76fc641cc83107714cc2c788ff8c8a79192325e6e49494cde0efd12e51c8ca3637cfd91dc51621b290fc9933cf2ef2e8772cc868df84927839fc7b9fe1d659a9dbf1924a8d92983c2c6f9237b92948e0efd12e679d61d6939ee8d9ee461ee7b719073acf746d061ec3f98429e1a8496c6f1ee5f59bbd0a9f096c4c49e5a1fe631711724659b7d563bdc709ae89b8ba38c5d134944de063b4fb4960e2bcef8bcc46fa2f292c87fc5d070d5a0c4c8b92783a8325125ac8cf127a99ee9a20d133be83090ef84a06246ef8b9273be0f294084b9378189789b7c4a6567da0627e9789b3c2267f67bfc23d132cdbe11e9fbec9fa471357c5c1c4834961233e061fc4dd2ecf246af89c9c16a7f4b8a36792548d374fc1c67a0e147079b82753f599fc972bd0791bbe42f3)
(br 87
(k 9 14 0x8ba8c3b8fd97b7c45d461dc89a467b6f85145dfa8d246468df4092537d1748cf6d514e8b90b9c847c5d136f91348c14ca323e6f177e89fa349c8ff1258fc2d1740a8c45d1b47d134089fccc67a7f4344d1adf8291708d8baac8c88cbbe163fd3f828591bc998a79fd2e2e7b0ff8c92585873102638ba5c415174088da9639c5d0eb30a22425f8b917558a73dc3fa422cc5cf63bc82bdca0c5d03236ac04778fd26aff0e70b47c4be6e48c7ecdc4de66a18fd4d647257ba6c5363646e46ef11b9b91b77b8d322649ba6c82a36b31da1ccb394a46ef6f886bdcff47c3d87b25ce6ef0bae302ac153625501718514a4991eddf23086c9d1b0f72377acdaa9f0ef0ef91bf62e2575b255250fe9fab6ef8494124ecf0f7238991333c898e3848ef8bc8c93a263fe2efb27248c77c9e121dc9199f27898ab27e44bfe2f414691315644dc7231c689a2efb11396a472919e4a895939de0fe8fa3c7fbec48cfe7fbbe2e25a9fc5d2789d05322ac59894c9d1b77c24486464bc67a343f99e7b9695710246b7c4bcfc55c9e83137684b9170f6b389cb48b85052177c5e02077d065a90c5c4d921103413f8573dc9e27236a90144c91a26df03fc86564a64689b3c4695633cee1c46aa830143c7c559aa26cfb388b3141408f69d46cab07f59b564a0ae9b1ec239fc9789c9e0af3)
(br 89
(k 9 13 0x10728cdf083b3d461ed416fa0c3ddfa1257bc8e0e49449e46ef6fa7c11393c259e25ca37783f9ed23839170efa092791c2425e5ea092791c4dbef3202538f74f90b0fe8087f9294e9f0a73f92529d017b9ee0e1fc10b1349502cf798a71018591741cf641d1749d02cf5189113b411742523cc9c4741aac1fc7715ea63cc9b1133f90727a0a041e72741c83c4d362728154844e4ef3404fe7b08da46f741ce61ed0201e5568310aa793954ba9f6fc14778ef4f8812528da7c49441ca5ee7b8383bd030710e91518ab1ec3dd56226ef408f68305d55a4446d234291b8291b1df2983a7dbe41cef19e22f0977a8ceb0408f72d899170f640c4c9b11740bbe12df1df1b79bb4486023ad071fa3fc054e1294952d759367e82770548cfea793c1d3e29c28e1683a36870fe22e875192345d2f0108b91791c9cfe4bbcc41d2321a83a5e4e758851ce369f7788120e1eca246d131530724e520f7191fe0a55a0c2ac3dc5e3244d171fc9b82c0425c1fe4b27828931023d9fc1e47f4987e8ff41409de260fe7b10a3faae2ef31de3bd23869278287710b2707b53bbe362532313649cff0583a7dbed5)
(k 8 13 0xcf3bd2940a8c1ed4e252a3252df6792937c1be7b53c6dda2167f9054a5be77837c2cef1da7167a8d0242cff0868f8fedf28225e16ef0fe1ed419394177840a821746194a8e16cf4ca0c1fe5220d0725dfe45c9ba3f056f9073b5de24f292821072782bfc41cfe44c2aa8c97939de8167bcc107277981c8fe549ee0e20d076f83dcfe4d8548fe811ccf7070eb0ff2783bcc8c9520e72520e0e4dd362145d53b7e0a3bc20e5a918e62872942c1c24f2983bcc1373782854ca60edf7690720b0d3fce311f41cd63ac7f9fd072723e419c612746cf79494c831ce0f0b12d3ae0e9b11b85a0e8491b76909a0bbd329f))))
(br 103
(br 89
(k 9 14 0x12392c2492c2c2fc3442e4ab51e220438523aea7227c7548e4f0d97abc78a5ed31de9291d20484c349d4289b4e477a4b2711d137254ed2c93a644f492bb5028693a857b84a96a3e87d26d3af907d93b84438ea5290140a1440a65a70701f61285948854e830ca49ca74828a744e5229d3b2757bcc2ab2741a722160241c2ece48520a8ca5a1bcfb27a9821c835a90b415174297441d1742bb441c79c9df2409f6521e7270a7939ef051394964f0b24b171da4aa4a18c3e9d4fe1ed4e0fb4b214494fb2737c1d3a22e7b9d47bb9430884b4d0a14f1d10e554fa8393c1c2e9024c8eb398691d16a4b64f0b3dc4191d8b87b976032578a8c12b0d4f95617d263ccde2644293a2052a55c1483be5061da40ad44bc9f40abc27d021f50d82962558c8f71ef23203072031710183cec4a497c35ee0f6752452b4062e5f04f8eb053e4b13e9050eb0d2f8799b492c250752c9c96a72405638b896a729d8383eca43ac3458a764f133f88ca1af709d7d894c244fc15ee83c944bdee83c049390583c4d3607d53c64a3c340fafb40632f724a4a491a76722548693aa74964f07095496561752225b6349d0680c5c96883246528685d0f6378ba1eceb394ec4dc2df)
(br 88
(k 9 13 0x78abc3faac25af18587d818f70fb4ddee5340e1a9f10344d562bce186b944250d7b8598b94e127779ef0d40e3a4dc81a9dcaa30af3e885095a3a41a952e5d12e7ba751e45c3e93b0b1f31d26e4eb95472525a214999193e085205072710d48d1639438a4b274ea6dee49ce139448e4e435c29f8192d48490a142161a1f50213c594ec9c84a5a4b4857b82f9fe4dcb6964dca6cb496d064f2b0a1d2e42544e18187c9f64e52d2796c741369d4741ecb69681b95470711e20e534d84d956531572312d83a8c4dd371325a28d1a28e2e11a4ea5aa38392d27626599592d2667d14f0912791c1c48d193ec0d3edf20ea08495bf097d92744e5a29d03147278c8519be4bcb475a066f92f1947849d47071be4752d4bc4e6e49c77909939278cd344a9130f641c9cbb2d10a40d075ac741fc429be81a2c93abcae40d027d9481be7789abc48e12939be9b4e84ec8425c4db7e272d20693a5b191165a8b59089ba2cb572c75fef3)
(k 9 15 0x9b9fe2be1ae512f8f8ef848929b42ecb61642de249d0b3ecef86a7c768ba40a32699c21fe8bb85ca3847f90d43c75de1f2811023dcba8eca40ff9f9a65d20a7ca530d4385d2f89ba4f0b40c4b632ff70ce506a304e90272b860620494a95a649c7d129474bed31ee476061ca6997e4ee10f734d02435ca9949820d0a1c4851072740bdc49ce140c0d3e0ba8697c49cd32f9c240c77d0c2ecb50e1fe4997cb31d05f1f5c255494aaa9c9150e4c9391e41bc71438713ed55028310b0bed37c91d70b95470714621c838829554e3b44a5414093241df25551c9c529fc4a5414088776c648b8a721c7f94a4395ea620f2b47c4b49d9cc4d173d8ff2768225b1f7cb850610693c8c40c0c0fa8182899bed03709db1907d41943384499072740c1c8c8fe103053b4e30d4fb7c2b877be50e3bc77c9c93c1d3e578a320c5525aef051c9e9a49ddb191064e52735b4d4e1a693c1c4394b19090b4d278387ca9c53b7ca09f2978986f92e51c9c28e4e4b89f6fc660a819b91341c83d0c4b9be1be4bbee6681c648fa0e2be2620c41cdc41c1c7c92e57c4cb727042a9d2784843a3ea7818204be9314a40a9e0ed39484b855174d343a0c4086f2a889abcc669a9c8e84b975f2ef4e896a9b41264a501be7b96c4cfe20ca79380baa793d36330514e2e93741e421165792e5d52c75fef3)))
(k 8 13 0x1377287cc2d06a32aa43672485361f29b8e890a3b4b23a89a6dcb0723283a3af304750f0741bdc2048ea942163a878383fa04204ff41e3a87518ed4c90720e275097ca1de6ef0b343883528f924c9489caa34b8e90a810814a63aa583872870c1e3a870eb8f9de1de3fc7443ca41fe3ae183a05463bc77a1c3e5de23aef1fc8ea525f83a043be360be8142a95e6a70ff8e9ca3bce5438ff4c88d85729e4f091f6475deff79abc4a5da7c9c23b49c9551e69af9778a53e4ef7f8733fc7f9df1b4c8296071f3bc4767e2145d52bfde69f)))))))))
(br 95
(br 78
(br 128
(br 89
(k 8 12 0x45d051a6618c397a2e8f24a8b9861bcc37c8eb34cc382c1c61bf41867f22e92c74d2489171d741282c340adc20434902731029a88bbc5de7e8912056e5d8e88fa2e26cb740d045ba460a47c3c8ee51c772de5a48c6df2df2366991b34c83d05333794b157235061215f418b89747d0705ba0683176192f4ed2522f3522f4123e23e8bbc6daab9a425eb7898b78ba05bed5102428fd23ed34789741d174190b2dcd30f240abc913b826a75479064b1a65b8df33d4c4be2634cb78f9418b91726b2f859dc8299)
(br 124
(k 8 14 0x22cc32764698648cc340e3ea7034d0ea99283ac6d868f08769a0610e691448112515643c7e07413793f46d0723c83a1607192cde0621e373115244e364e53f4dc0ee5d43d06071f45913226d33ad1b08726e3f035392340d1b09c9650e4087147cdc19440d06071f61adc8f88d4151620ed361897538a7262c30e23cc96360f248c4d96f1fa09bc8b23ec381b5483a064bd0790881cbc81c1e4611b4540c3b91b398d92f25e1964b0b14b4b9a6246d381c1c4b4dea5c6e621a681c1c75a070b1414d6064de43130de2a6971b478b72469fa969cabc4c52d54a731b3acae95d9a85bd7683038fa6454a3a24c7796e731ac54a3c3294f318d88d0e75312d4e5525bb0c1ce6a2a48ea369613646aac26c871cca2b7a0c0e3edf)
(br 106
(k 8 11 0x11f42c156f18ec6c6f8df78c5cb491a24dbe4750544d1747d4f3f1162bcab1fc9e30c7745ce62454181881a373711b48c5c45cd642536af10b4d86b8d88fa6e0669adc6991b3f81feae8d93c8538a9ca3230858d8816390524323699be11f1303f9c4e71b10a48d31504e6d3109504b2554e21454147c0d6f0713134e1641cff908a5c1c4cd870b11f038e861a6c459867129c3a8c6288d21c5333114e4c9ae461a47116e6b2665ba3e2e97)
(k 9 16 0x11725e83c8c41ceb3585b9a7071a6eb8fa046d059978973ad074bd1e1561b5332f207079190737e3e16e9732c81c1c83b7c8394b91bf62e8d10925ec345d2e0a255c8d13758970539c65e4bca64fd3340d57338c3212515bc8c478b7919572dc8f4bc5dfa44c30e0677c8c91871d5d6114efd4bc5d960639f91e9711eeb06b23d2f170851c45d75c7dbe34c8bb7c9ba5e8fa2f030d343889a2e8d4bd0b5791744d0353cfc19dfaab91765853c0e5e16e8b22e5396e43c0c5bb4c27abca323030e5f2181a1618c9338c8730c5b9742de82cb8b89fcbc2dcd297a3e26117ab9fb310ce11b17658875b9ac31a6240caf35cbe46972161e2778f881a4689a5c1ae4689adca592248d5e77979beeb4ccd4658ef6f90b40dfa49423e2efd10353a2ecb1529a9de40d177eb7e7e29c77b2cb713755899aaca2fd91897b2c23e072510b44d032a4d25390352d862666b23e2efd2660d2fd89a06df4b8494555dea742c6c2065e0a99891e692064ab710221c8faacb72e9474dc81adce6df7582dda67592346c929fb533f94111b3f4f60687206206b711aa98dcec658b739c5e0f1d23e2663626b1f45d1b6f8b732c8bc6e4623c8badccb099a3e26df4b88f10b30d1f1b08d14ea92de36df758d31bf1f11a34c9f1be8d1396f8e2c33484f4d68f9c50212146ea66b23d1f4caa430c619ce3625d2146da634cc31867375ade0f05))))
(br 72
(br 106
(k 8 14 0x1171272737c94a3a8f91f45d137da9c1e3134588fc4dbe6994145d131c443a2ecb81adc848aabf44c94eff8d869ade163c4b8cb51d8bcc49682ae4e819be49cdf40d6f619493320adf14efb9c86fc250b45e6213255c4c7e8cb5bc0c7e9035bc5e8213e539ac8ba066fa0c45d03a0884a175d9891715c37a9c39ade927d06fcecae58e2e424fb106df3387326d6e5928c8c1ac40ca0c9e3a7da4840ca25052d8ba2ca09274c4a33b2c8754a891d2d2708b91b7c93b4d4e46d2724ed315584894aaa8e9be83030e247858d1da0c0d1b49cfa735bc1c40e3e40e3647d0b2468f8afa58e7090e71b1327d8932dcfa1445b53c9c1cc8350e36dfa387da625253185c9c84a1681893d04939bf3183c8c252df2c8fa37e861452d98c6c939273e9f713b1844e827d9056f96672f9)
(br 76
(k 9 16 0x1d6526470d20e86cc449c8fce4b3a4e5bc2c1b5fa65c5cb192734e73079690316f2720f1f12f81a3e5248332e4f0b12f32e4e2dd07818b76fc5e62067a04ff2712742d96838cb5bc0c759668b8b73f646df84d0422685b3c89bac7dc1c3bace4e58c42d2f679d683d560620e89bacb36f8eb1d66787759cbc5b9a69f06b1dc6759c2d02262fd0eb2bc8b2992659bbcd31663eadc8589f42eca7136893a066fc8c6facc589be2de070720e3bcb76fbae1b29246599d64f494a72a4a1b2310d78bac93ace362dc4e4db23282eb2cdbe0fb9ca832737e0f0511744e8211eb7b0847adce21be8da4cd30938976316f5538c0e6206f45994459ac4ee36459be8308b3b86fa062de5e85a2cca276a7358539ac8b389b6464cd27226d31177e91349d176591f26247b2d6f0367889c0c93a0684a272f26278c6c5390d47e0616f5589906df7583be4e8b9ac8da2e89a3c46cdf33a0c44c757e9a61d6699bf135b9dd673523644c1c6a73be1a0d32cc9b491c6161c5491674189cbc3fc1c968e24b486d3c8696709a48b5a1296d8e631b9389a8ca9891f2173138c9c38a621c4de4b63e1dc478e38f9c442e5b31b5c6e7211b2f46c93871262a744e5e4a491cc60e4d449efb318dd8c2350538ce606166831068d2dc93a3691bbc779f410659c6c4196635c8e924d1064987911b71819c5bef9)
(br 126
(k 8 11 0x13f2668b9f66fc8d0722e6facc21e268da2e40c53c6e621d5172ac424fb989464622c53c0ccb2266721689a2eb76790b10f130b76f91355c8c43c1c6590b40d135bb3c41dbe40d6f17a0a3491941838ab9888f1168b9659e37c40cdfa090398aad171034594ecf468729f49a9cb3320e59c5c2633536b7ceb1d0672dcdf988df19cb7949353968223aa0c5c2de4e506066fca60e117399e31b226424cf272261dc738bb7d663c485a3a8bccc1cd6e1f50933c9c45d1347883c8c83c7447c5d163e9177dc0d9eb1)
(k 9 15 0x11684a2e4251785ac41133f9756220a8d38c1c3a842d0344d9e8bd051a20689d044de0689a2d17588898899fcb38b8eb3e47cc7c949f2ef1f313459948388b819098d8cf8b91722e6e45d091f28b89a3c329038f88199662a72e9094a48995d818cf8b95d0e71783c7439916469d66787349e0f052968da4e20b5d8192d2350584be4e240c1f28399f0334cb3130aec8cd385a0e2964d1c60628307282f989a2c44c8e9f3038f88ea0b073e61aa79cadc8b9034c66a1fe85a07318e884d2c848e24d6c3270d67d8e2b0c0c539f73991893a2e45d1b410ea1167d9756329103458c746d4b40e2e49d0353c760e22f330fb2703eadcb194853ce63b0367b2c1367796f293a9355891a1f291c247c8b794a0b751414d61246d2349e0a9484c636f94a505bad8c1660a14eeb818b383941544a89fc8994eb70f12cbbeeb1d2e92908d75c144682cc15d683c745b91a3a90955893cf450e368f9272871b40e3b5182be4e23bc3a8b78191316f1b82cfc2366a5ba263ee0b230878ea0a4151b0711341c1d626b79490716f138e88da2624e0e59495939fc83a6c1fe26b782acc5a48d8d9f621c8d2ce0e2354181850e071d1f7270b3230b250ce31b82be672df))))
(br 114
(k 9 14 0x156fd2dc7eca43f45056e7e88f1a6b783c94839077eb2e3a6911a1a6a0ce5252148b9175060e92adc3ee7244c67a2f078eb2cd32116e4e51a11a8541c89a0ecb8e883addf24a4929352a59640d073fdfb1d24a5bbe66241cfd32c5bbe48b9036589cdb51d839fa8da094440d136591346d2333d177e88dc256e30c24a7eb0e2e973ae521fe8ba0f3120eb71075bad4a88ca3f4a8c1ed275107a187e91783d2ea240d073f6628d8e91340d1b14f07236918c31a4be9448d8186307381839c952769b3e0eb77c9c44a5d605ad44e31d3e60e15293854c5d1314f034b91324f0367ca4283034b9139185ad444d8a71f64f4183c75963ad031515ac1c4b99e91986435d62464259f5519e758b21ccc338ad607291618b9d64a51d23f258184fc599da2f1d83d0424a7d0fa4dd0c53925a0c7e0621271494a734c92d060ef95ba047d9292ae9fbe6260e6fb33e2e0fec326ef9282cf8190d2cc8698684bac619664ddd68f8d8a0a1449e4298849d463a7111a929094951d207414283edf35f20751388849c45463aa0c964e7323a92884c8c84a4af9474e29b8389bbac8d838cbdd70945c8496a45a4a3ad27a08eb22d36425170511963693c944964f4139c1c1872fa492f41d1b45c39c7ce223c4d8e6650cf47d16b59292511f38a4a730cac324a9b91894ad4c32631708f3296b259b883d25370ca30d1e4dc9683035b9312273508324e8398c93aaccf84c8c83891c0d0798c749393626e4a619f72925207327ca4e23c838a5caf0e27346c5c44d868ba0e45c4ce3a8ba2d9eff039b3dfe25c478e6cf81839897a4e7381b3e0e2bcc31f633d1e7320e6796e598bd05fab1)
(br 79
(br 56
(k 9 16 0x1170320629d17231434587fa2e06f92669388b81b3c4ba4c45845c6cc71f6829ff037c88b1acff4bb8c23c92bedf24b99ed309633c7da173f0a9919057cc6d074590b41d3320f574b8fb46d0b09707638c713c2aa8299e8bab8b741c9e4b8184b897819ac931075398e4ba0e4e18e93c1c8da4e81be48ea5dfe23a24f3f829b49733c859214951d8184b49e36f9699f44fe167f8a90ed476aa8293e0e41c978ff98a463fdf28399e3623f5709aa666223eb708d338b6a79f9b422d1f5bbe44a49953957458a73388ea535527c1e060538af3f819038f9b4819fef96989bc0c42c9e81c1c41e428ebfc3fcb6fb4bb0c8e9da46d276a882adc49daa46d097e9035b9464635481addf23fd2e3f59e24a8ecec27aaf291facf1f2146761535794a0b1b0f92c6763b448eaab1bee528299f27839cc819a642d0323e4a1a70b40d6e30c4a51d2d906d30aad5d472dce7091a7058d91d1031ccab92ec3aaca453c160eeb)
(k 9 16 0x23e3ae4e49dfe818f9838ff41dfb7924e474f23f4e7490699a91d354da411274960a6a9fa8e9f44696e48d27475966a9fa5907d9872911661c75fa6a91d3f434e4e13cd38186b4ba64d53e840e4b1d1036596eed2168f92746c76c2d09a4929869523ac97aab0310727103aac6e6a991a6d520cc43e41460b2541d5207d5396629dd71b14e3a9414687f94ea982c1d0a3b43c8b28d105719161f50a929a59641483a0642842ca482494fa695b9aa49c970de939a7030ce37906234d61bc6ba494434e4e4b8b734e0640c973bc75c9c82b4ca27d0ce3a86b1039aa5a2147d829a55225ceb778770ce4b9f56e0cf819a5a6414cc845b92e42dd61faa911e2730b40d6e42c2c8fb036584b99e597e9a63a40c599d71b19ecb2de0a2162a60729237054c859c6d036abc429dd634d663bca72560e30c3ca5af91a741414338ee359044b8ef339a67d4c90342c24e53c6cce45c8c414fa970b09f4c354c1c49e06cf6586930c58652829cc46ceb10939c9cd63acee411d63ad073996647529619644c839bac47ce7030e727929f56e3ed0325c2dd278491f81c8c849398d8829f606f924e206c3236939cd6f071de20a73939a6b36aa041ad6e2ce0e1dc92a3c408fd458ee33ceb2cd1e4d08b5b88392e67a2dfa590979288dbc50a25dfa95348d524a83aa4599298399e2c90733d2afd23641dd61c68f81adce609bbf61683cfc39877accf941eae7fc6c2dcd50a267bf4e72716e2ddf21da91d5d1d0fd8ed060e49c8ea0e93bf59f0320654892a4c83939f2c710a0cf274c8852660e0d69956cef5bbacfab1))
(br 142
(br 56
(k 9 18 0x23f391be18653b2cb723edf9cc8c1f49b30e8640d961f5aa6f8619bf439ca5c16b435b9beeb0518392740d2e7599e33ceb41c4b60e75a04619be839d6a994881adca1a46df0c31de93b7ed3077cac493a3e0b729e7e97c0c9391eff22e539ff670cf81a169388d25c27b3e2e196cf3e5ff4319e37dd67cc7ca191f9d93b16a5392cff1ce2e49d0367c1e9644c85d0c61be45bbac5249693a765255d2a4ea37e2f0796883cec6fa0f3f29f2720e6fa3c4fd1b2672745c46d8707ab92746d4e41dff6720e6f95e45d2741c9e206973e46fbac81a2ecf41eae16f2718707699077fd0c5b9f267a0f1f829050fd89a061d4828ead57fa5c4bd1b5b91340dbeeb097bb6061ff2714f03659337eb3c40e76678768816f92c82a768d1da6fc9ccfa489d92d2733eba37cc31867354c1eab5112325d9620b2325daa52d054b493cdc8b96b3d838eb33c61c1d1e11340d2e4164640d9ecb1d71b0a74164640d2ed514e33d6a0975134d8707aa825d6e3e4eb16e979b8b72d59f1324f031054b99f17186234c333c40d163f92eb75ac1e872109b40844d0345cd2b70b737cb28116e4d8fa6f92f619d52e1571b24e89b7c4be0650c8f89addd60b72c845e86b7909a422e92c0d6e7567bc41b5fa1fa25ceb46d6e6509b2bcc34b99e4f0d59b99e5bb4e1612e5399efd19e8bb2c8b923556ae53b7c3aa4633d2334d6a0b2cf24a619d5e2aa8c31cced45d1ab781852d5581b2c0fa75206cfa7846a5d862a666fd1174bb55fe23681ca48d9d61fcc324dbe50e073b25b1704b16e7381b3e0f31)
(br 88
(k 8 13 0x41c1ce0e8310775a062370b0e64bc1e6e77adcdf2068583996454a06838390367b2c839be7886f9cc59b0c4a5862a5272dce6650cf65a0e40d076f9048389dc8d0d5999e7d338cf22f1b0a949ce646d870741a1427e2a51e59bc6261671b19f27858549fc25eb3a4881a0c9e0e4a5515242dccb3112e8596f2311e67bc433e6a40d06072512781a161be20c0cff4b91b49c45cb76fc4d66075939f4506768ba04a4a6240d27a09652183b545999e0ea972cccf2083ecc5520df4bd4463a0e4ba07310df598c3226df4bdc47f9de81903619be598df5060f2918656ce65454159a0f171333990337927283033e88bbc54b4cd0345b3cb2fd)
(k 9 14 0x438b355b5423cb311e41339a4429031519cc4dbe659aa7e96492841d0d3513932aa483bbdbe1031df0742cff9c965966a8599646186faaccaa97e841d03369039a9a425aa43bccb2dc9b9968f34ce46f8b714e54a1cab33cd2fd14e258eed520cc440ca96593711661c1c4693b38c2ca2cd2cb0ca44c2cc1e8211314f07a0889b3d6a6920ade7224e14eb7679a43bca79193729dd61572333d9645cc30eab329e0e51429574c4b70d389acc41c9720a9c9192e5588bc1d66796ac847e889badbe12655acdaa10a87131928977e9d5522ce86a5c5bbaccf2cc478459beb74b892addd64959e599044949291e4b5b885b2c53adcdf11e5bc94d50a9459be53bf4823f4d53ecc421c8b22e8f5b8cf46c67b2c16f13599d6df428206cf458cf5aadc599de25cb389b7e720df98adc34d0337d6e9722ecf7e93122e44dbeb36a964d2f116653889a9dbe41d96246d525c619beb3a48829e225ca0c1d965056f252460ce971a68da4eb3a4b54fa4e421e72cb2829cadc3bcd34154ed50d340d0ba0c8c418ee49cdf2dcd53ea5c6a91f2a4b73590618e6b1a693c7d4f071278f96e29c7742bac9c96e42837d4183ced0545daab3208659bf3910b659bf411516f96f071bef90c35056e20e89d05beeb0baa72b5659be5ba5c3b4c38394130d6e4e48387f2de27416f8d30ed69a4e6fd2482ce449e0e34c6fade27416aaccb281)))
(br 65
(k 9 16 0x1d6b10ea3ad1a213233ad628510e61966216f12172775a6493a127f92149c468cf49ec323819278589ba4f238db2c829da46961408c31d5050c394a62ed38898c2c4292e54b0d32236c342493875b0ceb29025d3309918424e24cc9e53651d6214739089993d0496a4eed58c1c84a6220e81152389d425e262a60ec3948389d48d2666a23693bc441e369387d9192748eca718288fa4693a0491a3e93a6682df0cf38a82247414c8ff10993a373512741e1249e832358bf446d664a481c848db2c589ce0e283372366fa07571be8da9c4c8df408909c4815389758c1e46d51aa4248ba1735434a94c91b41ccb3543e92e354549a6c320a664208d42c6c61a0a7cc1c46b2c7c88d61a644b8e6d51f26a91f2ac69a4eb34cd043e5be7e87ea16972a465c9c619f2df4c9ab31289052161673561a6426566d5788df32d0724c4c51f49cdf4d8e68d09720f3123ca59526fc7d8635493be47caa4fa990734686fc8daaab38885a5ceb1457cc6c5492e1a7211d6ed38c1c41e366392ecb25a86a120a983b0e522360a0e31b47c49e1a82d85f241d17a0b7c8f8d359b5502097072167ea0e973ac45cfe33c6c7e9966aa6c33a0e3f64e2467c84b839fc4c99e3610b077598e7d22e48517839d69388ba5222e7f28c1c47be4eb186b38d9cd634710b3e4c328883a625146898d242cde24853120b0d3220e85bb4f916a41dda6fa34469cc919f24b8f93b60ec33886194347ce30719e40d0b4b894c360ecb0d359b544b9660a9d556561ca5055060e0b3639190746c93a370d47df2df12e7c85783b1d0339)
(br 156
(k 9 15 0x2dccaed11ef910341c5b9330b769044796e6a88f3542b70376add1a4de0a0ed28adcca1aa4cd545bc14832110b1bf2f5b932f10ed3565a7890b8292341cb33590b30cd53e4ed3c476c14b222682acccb20adf4aa043ee0e4b86fbe4cf5588b37c44d2f3515581bb56e20a76c1c63aac12eed819beb74d84a50545c1c18df69712e11b0325c82b4e0eb761905186978c3266163ecdf82a5c6183fe372d415326fbe55e711412d45991e53c1441ca776cc4d206930d2e5059e59c85324147f94ed515e34a6482a467c9168d252768a76a842a9e0a410fb468af4c994769aa1f735206ed3e51a32e0a5910316653c1d0b768b59379f91e657ccc45988221c8f18c8b2cc438c3459941fe42414c93720e85b2c469fb132cd04a2167052624b893c4d0b59b54438d51a471c2d2e679662169726ac32ccca997891347c47d4e619f7212461f7132bcc34b99e990971167dc1d861f721216af116479f69ab0d33290cf8f8a791a1623491a52c383bb44c91a1652737cfb91834a6490a347f9f6c34b83ed4e90a346fa3653b0e0e3fd271cd9f0527e8f91e44c3ac1ed241e5a1866fd0c4cbec8f8287da9cab1be9b1cc7d9beaf46be4e242d2341cb30b76786a96e6fd0566770d64151341df68fa9c6f92e67877be5073590520eef16a6f9867c93b6aa0a2dc5bb7e831359964778c6216cb678d512789a0e85d05669527e9199e1ce0e48c53c1d860c353c1dda2372d7c91324efb41c7da9c1ce0eff829c50267)
(k 9 13 0x24e9733cf924e8d99e7ccd48291b839f3291f267a0e758fd46c8fd5c7ebfe6a33c8fbae4a45c85bac8dbe4619a654c1e5b511f249e920f94a9e43acb31ab3fa8c164a3ad0737c75a0f2f3e483a6620f558db0e524146fa5e61ca459b5437cb24aa4a3e47dc1ce20d34aacdab5196a0486a0e41dfa49c83b7dda1be4bcb5aa217274d46fa4f0d4c90735483a16fd288af3ac972a44cc9c2664eff0d593a5b171524b9d66fc1ce3310974c88dc4d6e1c5252660e0e2928736ac5c07393b56471307154c1eae494929325948d30d6e2cc730a65b967276ac4c3e64a2a425a5d322a587076984cc1c30df21c52ed57fc841fa7fa5ccf30e2e868973ae1644d2f22e89b0e5208f929963adbe691330b82885cc41a72d85a5daaf122e868c31ce0e3e446df33549499907aa837d6727227337dca475a3685a0e1648b9f2839c49f2db684a6269724e44e5eb732c398f18992785c942dd66759f31b1868d9d7071293e60edf32848e864952d4c5f717078bf52a45dde65c3448cf992923909692ccf93ad2394c4c92a62908619bf55948eb1f2df0c6399362547161a5e5b07ab8cf41c226fd4593212afd61a5dfeb1))))))))
(br 90
(br 76
(k 9 17 0x3fe5b0508fbfce3709e34d12a41d0b1c2431c2951f641d86859c6ca3c4599c63fb840f6b33fce370a547d9fe718288dbc4951368f9c69a6d07f1ddf21ad021c2f926881102f932842d0e6307f70a2c204f185acd2a5d12104d185c2951c5fe8d2160ef59c1ca9a6e8fc2d02ed12a19495b08ed416422366207b93c15e30d1e2424ba468817688d3b48393c34cd2771fe3e1beed989072531b05265ae18d8df29b1b789346fbb56641d0b12e65c9c98a52eb24278b7c19e165b8b1468ff1b869432cc59a3f4d1c247c78acd2a216b347d020ff20cc481216899138da3ee17c97470870c7d317fa3447e0683a1640d0742d1f40bb476a0a46e62216ed4084de3693c15e30d9c8e11be8d9211c60f291c27fcb47f9e271d340ff0746d6246d273c69b0d162708e28d2167c9278690b15502edaaa0c41dd6162678d84bccc9bc0c4ab4d071211c6aa1f2958f92d556631b7f89fc0d1b2365d435e20be83bb4759a6610ba40d1f174458ceed389ad0217cb31ecc307fa2a7133a2c40e4a9771a7c9b9030878fc4ca6c5de2415432cc5d24e415c26d719234c48ba4eb326293be449d173d86525b277c871368939ec49cce8359b8427e6e03fbe61ab109fa187b59b84a69ff319397c7c8951c4da22f4349cd311548cb326b867a4c4858e17c9965a1f2951c51a42e1a878d91320a49c877cc6c23e878994d8bbc44c4f6468ef49df30d6f85f11b310832550e1f2ef2fc34868d3988d34c50d418e2ff041ac5419e8b1162f95065a42e1a1de85cc4b1769960ebb)
(br 111
(k 8 14 0x7b21c41c32bee8e196662b94e810617c9da236769a5c247d2d07b82c3486a3e54d66ed40a5438870c7d2a29e36868950c6a740a343889cc847122e8dbc4d212a5490494a3686985f21044d9524352a6112e71769154b4b722e9315558e26544791276383ca44a9cc89bc45344990f474ac6dc212d2b86149cce19c70c1d279ca547682ca1b2344cce0e191a2e499665a97408713841c2829f54e8146a0c08344cf6598d838c6d0d538f120489b84384ef8383cc1e9a3bd1329b1757965262dc93234b10fa24cb281054cec38d0e0e4862650e072911744ea22bd030d13f1de8616e9799caf10220d0a388932c8933ecfe26f14b84fe2624e0ee11cc7096240d862c5532907990c3475a3e0692ca14589f4708d27189bc5371d07cb8506414f94354e3b4f923478a36b14a8613c40fb1589839a5415c738ba527d83ac526bb)
(br 101
(k 8 13 0x23686a149e895869a44abe44b92aed14e4a92d2530d1de85bb52e8110715f0b19f134093720b3312e3d94e3ed0742ddb27869153e5277fa368d236498b11f24087d58a2c8ba0a8d5492711a58c0d3617486903829da692868690740d0baaa052e8310749cfe2351616e41cff4087d589274699d4e4c442c8442d039fbc42927cc94fab110349d1a3fcf13e883c0d86714d8594c44dd0d2469fb8d0b210b240d0b3ebc40bab721cc39488d71869789c442a962bc931fcb2814b824f253eac42c8b10ce813ea2c3c4d240a5c3fcb28d54c749ba1a7193625d5222e939eccf286465f633e261c54d81a1a9715249907253034352f1d408512044b9c44b92739919476074146808d4ba067f130909cc91a26814bc1c54c6c11b439888ea529740c0df2e5)
(br 91
(k 9 15 0x3893d12cfb1d0692060e205f2830f93860e1f606e50fa0e7171030541a3413991bac3c67e75a3647d0d9cc4cce384a92c48d8cf384ca789a4839033690367a05062768d9d61f60681728408e31d07183a0671b940ce813ea0d1aa724630e161650d89885102650d2709027d13f49e162c626710f14291a408fa30d57186899e249dc67b389663a1741c678c74ed4350a21a71c74e13e9a49488ed0c34c350ab114712740d631d0ae59a18573e8b186a0506434535c686c5c20d0220c739b8b186c1c7c91a0651f50d94d84474ca2c8fb414088311d949c5630372a5c7691a25c39c9c4696303418e10b2f10e130e521a5e2710e646ac63a1c3071630372a6c38cf1236e1418b1252ed414e241d0b46ce320e589c3551d669a0620e3671d0c106c3699e2718a69630339c7c948692365f58c350a0e382984718e651039b8e0a7146861bac4bc0cd31f249ceb0a3035888fc0e0a46dc215b58bac8f91f58c0e527303da2a738d8979ce06e33e86b0d60d73f2ed3420e8640d271073f8f8928bb3f35c74a6a0b0d0be7791b22c2fc0cd324e974196430c7335881dac1ae0a70cfc2e8be61ca6862370742d03aa90334cc322a838f6738f9c48d873979038fa4e23a709c48182f8a31540e3646e4f4daa84551639c6c3987161bac1c71b398a745c0e5223e83a06a74dc40e5270a0b6110638cd340d4e5d252708a925c69c9e0a20c8b819c48d9d622e07259f9f5029f)
(br 131
(k 9 14 0x928a726cf2469525113626dda27c9b13669be4fa414ed5491b394249f2bb09b3946984395a60f2959391d4e454b4c5492b27948e50e7271ca9cb4dfe12a124593953946aa49f8db842ed274993624c39a7cbb1528b3e88dc742f93625c9ae50fabb46897091ac72739a7c7fa3686b941ce2e678399fca994aed2ab10a5b852e226a727c49d4e25d064953f491a64b9293853e385cb613e92724e70a7c1f62641a5cb234c971d617525939c29f0399fcd3386c2e511b236e19f833b847f34e53394aa04484e14d8813852e144610c2ed2342cd2e21669c1459bb52a810971ce4e69a36e10d353869b85362c459a052f1d3388d9a626dda469844a5276988d8db840e74d3e822e87492a63a48470a52a9aa84592eef1fc8d86ac50610b4b92a54a1c829da932341f526121399fe94a2d5247c1ce9a7d24694c352ab15d8733fc2088daa60a46c843fe8261039bbcb24aa044192a152573e92746c94a36a92f8e6b124e1f636e14fa14828e54094d475621068176870b941fc7b58aed2a1c27690334e3a872c42edfe8d012eaa8fa2e3a34dca1c28b0d345c7d06815387323a34d036192d1f454c7563291053844e5218292170a35a6ff4d841a04a1a62b130c548a1a0d02554bb4756220c219631d61ca42c527418e1475ca2c576ff4b8768ed61bacbb287030e12d9771b10661bfc4591b918eb25d0646d8647433cb650d172981a0494a4654dd61db374a6065553154ca9bfc3c8ce40d4d4ee13299391d16247e4f29414e18d9cd3e71)
(k 7 12 0x234829c29529a86a0a46a9c4592621ab12354f1d03f9a6938291a29a8aa35c21fe398a92fc547b3ad628312624e0a4691d0b28d7087f99c8d24c8685f1ee9a9558aec2a4d39e90b2a4d30bf27544f1a687154491c847fa6e93a160eb34d55def18e91d29b1f23a42ca9a69f41d62fd35df0d588eb2ec2a4f647d4e0be43a05a73f828ff49c3d8d31ee173f2868f82a495a1a6f4d3ec55c29f))))))
(br 88
(br 62
(br 93
(k 9 16 0x81cdc81a2ef12068bb8c44e2e1c31342c268ab1759881a268bd24466264de169567a3ca4a1a84a2e31d173d9130a94192a92c5d6622eb324e8bc8c9da5270854c762f1509fa48c91262b8f7194a9523842bbbe1a14c57144793262f4d4289327c7f1fe1fe4e454b31bc5c59927949271ee16919fe674cc6c2531b7788d84f99c45b1c8f85c54214998d85f33c8c89b3e6e0f6c704a932af919663db8e4e4cd1b1c72724e4ccce8d97c9393749e8219caa9d44a4ce8b99c540ce954793345b3dfe2ae4de363c6861c4a315132cf2cc498e624a93254ae2558e7b22a255132362ac9566073b1a559e8f8bbf42668dcdd27858fd4cd2746dfe24e41a6493a7c8da4e95918256171f2668dbfc4c92b1713e26526214674ac9cf642c44d2644d0b4c894c4d0b4ac9c23ca09fd2b1759b541e31548ca8a5ab38b84aa4f2324648c7359c5e12384b31529d8c72a5c31d2ae4de2a265d7290953989524e996ac8c6a9e21ee4651496ca44cb5439893265c2f159c5e26df0f61ed1a0f6734588d1ec73478478f639c5d0926e9191798a348d893d5c7b928911ee12c90e6454ff3387f3885731c733d845e26399ec7eacc7ea4acf47cb46a87eb564649cfd39d052a13c2189e339526aa0c90a1a3ca827f20628685d250d418fd598a099d2a54a3d324952d4a49093147438ca686a892946cff779fa35494d7cff93d940e28da89fa4a4ff939cc46e769385d2665a2a293a0c95a58a8ac7172a2ed9bc35261e52d143389de3f52791c24ed12396854ca4a4b3d93251aa23cc785891a06957e8ff77d053f07)
(br 100
(k 9 14 0x1531342c5798f090b333a6e6387f8b94d49517548ff42445d531d2074d42c6c548e6093939cca9639093ac468fe54c6d1e40ceb24e8da5a731263991e7f12524b1b0e70912727a68a99e8a91ce5ac738854c0c4a9f72746c9389f2544fa9aa98dc9427d531d12b0942c1c89a2e44d1799886becff1f3131e29bc2c2a6471757822e2f231522a4ce53be420ca7548e624c733fc1e3629c42a4a789fc4694d49536af2621fc92a4e0e679ce4e0a6c6e628ea4af914d1372933892a6ce612a4dca4ff070ce4594e49d3ecf81b2c1cd9e41c9b31c3c5273dabc67a2cb21cc83c0c3391e7f0a783b1c91abc14f0367a2e1a2cc8d91b3fcc73d9671911b49cc73d87324a218e70331c47c6e0e23d672954bf42449f15e939383f5173f22e53c6c4fc9c42d27a488b5388b4f8aeabd030e7274d9464619ca7216899fe8b21686a3e7fabc85b1c398936389b24d5f273d8731267f097a4ce626c1be5231a4cff2712684884a4a93938937eb1c49cfd4f929495264351d1f6a0a4a7f4dc0e0e2544ac9c4a90d1de9b07295939fd66d5)
(br 142
(k 9 15 0x4dc458e647c1c4a4a745922b7091a58e6143a088f989662a42de281b2cdf15713d1e136cb12647b7d5e1fe81b2c5b94f1b08f1ce4240c1c47b7d161293fd969b27c8f549c441875c2e6e49c23e16eb0e3539531b1d667c0d6e49d1b45c3f88f5789f24d8f0b141a1a4f036583866f1b3bc8cc0dbe24e733ac5bc0ca1a4e70b7c8691e7f25a25b513983ca5a7120d1e8b24e81893b2d263852753b1c96aa60f4d152418b34788198f070e1278e163c6d2646c339518dc34218ae3daa5223ad0310b6385133e06cb18e7693f1c321a0c1ca49499b8859de7921a51aa8a978c6d3e851e24f91e0cf9498f030fe48e071ba488c9e28b2bd0249d037c88f16719166f154c941cd361cd3e2cccf479192cab4ca437e0e7f8cb81cc415493a6cfe24e935787b0c463954cf458a899cb71cce311765a268f48dc4b225b3118e59c641ede2818f123dbe16e539ee366392c1667331e32143a6aaa7b2cde32707b8c863966628d54bf49991b399be26c9f236999be93881a7c81a4e9b29ca34d23693a2681cee4611b4fa1419d274d926af23685a267fa2e8b13377933858591ddfa42c94bbd4956e4e4cd138ba44f6214c70aaa154f1b2a2779fadf0df4da463f683030504b27f1cd3619cc7282734f84890ca0954929e527278388da7c24b274d9fd66d5)
(br 79
(k 9 14 0x214a9132354e3489ac918a9719ec3bec69d9094964eb31aa0f2246512cc7b84b55f619f6348c92d4c8fade0e4dcff12d92c1e367320e7c99e283073e5362830726e2164e3f527838e35b944978fd93b3ce624ecb2dcd524e53bf4419268524e14efd132a935876aa536671fa20e852899e73b8c0c51d2729e3640c9390ab310940d5b979cd6e2148f4b49490b412827383bac45503196779fb711d667cb48f8fd91a37551f33710b7190b3fccf999d650ce38dd1cce38c8daa270b2c91a062367b48dc6fd2463bcfd8db554e20d1b3ac47cd51cca3035b8790a3554b439bac409ab3f08f35682506a2505fb0383a2c33841c9d966a893bec46dfaff1314fec67f89393c2cf646c1c3557f89320d1b93b2c24e16819f6fd8a87dc948d9638583ccde06cb7c87dda4939fb4124e54cb476a4a1cdf6485031aa7e90b27a08a996d8c4850a42ce13f62a20c73548428e2930f242a0c7393d560ec7)
(br 72
(br 163
(k 8 15 0x48ce15745bc348391b3ad6e455236f92921693cc5974d1c246ceb8390d22e85cb496c6c42e5a98a1b2719ef10fe3991e49d0b3858f156588da0ce35b88b92984a2b3d574638e13c91a78853bee334d6f9749fa32849c2114ef2dca9948839d7298689fa37492a278c348dca4479c639c243edbe4343f3863719a6a140bedf499060a98da0cce3b90d126af718af1e254c6cdf47a6489a0e9892314191d76122173346c98a472786b543d92923694c1c5564f3126294a83236a8e320c78a8233e33134788aa471b1178aa46af25224e2e91b7cae4b5091176fdcc46e2a67bc4e6fd)
(k 9 15 0xb71c2df0ea709bf5d16f0d08f838eb46d6e6f88590b8dcc5974d18e435c24251b94863a333f2325251986c6d09a6a1441d2f75859c8dbe48d5e10d93952af718cb0b78da0c1de2a549bf1347a641c286cbc579bf232b8cb20cb2c4d1e2272f3fce6fd2168391b2ba1faaeb2e4f0b9884c64f0b131506ba42d272de932384849cff232364264f0786b549195d70a1a18e47c1c6394edf08191adc8aa5205542e4ec798b2e9a4dd1727aa68eb96c1c93873839273854e29b0d4b44b5c32963b2c4551945ce1ae8e19e8498e679234f112a53c669adf10645adcba57486b8441e1b29067839498d8e123c709525b9ce2a848e186891b7c4a94f2f8cd350a24c8312340cd64d906a91be33acc779c25b9dc7ca0625f2746d5ee30df5986754a3d32166e11c245cfe4bd1712a86ca5238195e4a5be57083a2eb34a9962336520e5987fa6f15b2d06264dd0719f1741a3c33e6e8388519e4e24e858b87fd9cb3a272724667cdc24e95a0c1ea645d6e737e92716f2921a3f6362ab27858a0d750d8bcc49392739a7a24f417e88da4f5586c1c3fa0616f4516f418492742c49e17553f66226cfd0b2b794c8dab63))
(k 8 13 0x4a8674c87e9cc6f99d36a9046d1f154a88f4c92d55c9f92996c55367f07b7e8eb3fc32cfe37cfd3991f154a88a9fc18e2a7710d48cce234ee7b4c8938658a99c25315658671cdfa6accc85a272537d36af11920efd398a19fb2d465be788709ccc723c78bf62a1be96c1c99bfc37e0e338df5bc553625a7110796c948aa0f4d0f61ce0efd54a2c83907479076a85b9ce4e264950e148d32a91c22146723c8d549cc338f941d5253a2c5991f8a9f250cb31e3158b93d494254e7232f32d839fe361022161a39c1dd61158bb2cd51fefd1178a8a97cc6d8e32cfd354479ab0709b39c9c478992161a39bac41d16a790749d261aa8b53833aa47f4cc6c3f4d5899fe4ec792149390a19c8570a9ca983b1eaa83))))))
(br 74
(br 114
(k 8 14 0x22afb40c64a5b130e12ea5b170fe4b51754917468b33e50d235c21c2425934d4350b1b14324a7dc9d9250d27386821ec8f4254122ea0838c2541a1859c95093ec3f8c741939173ed2518e93d05c25d9e8a688fa0c5463a3646d1747cc51a3ec398bb3f9531718e8dc94928a5a36738ba3c929f65462e7196891c2493bec48d4b39c5c0e1b19ce2e8f2161b0702e8eb17949092364ccfb1ed0791cc51a3fc6397652d2f1707b12e67a3e2f299681cd039294591c1ca19f628681a5ccf47c5e82fd)
(br 100
(k 8 14 0x85cb5091f689a2e85974a687f1666731d1747c6c81a363ecc3a19de24a84a04c71f6739387b1253ee4e30d178da128508593859a15de4551b424fe5d9e87dc9c61a2f1b18f090ba45ce2a6c551a19e6f29cc317648cfe30d2e399c448925424e642d868f96861c6d092364a54d849ec1754d8499e1b0723650d3111646bec3f88b975170d0c31ce3626f4d81be449ce6434ff072188b0e7273d87f22e81a1a8b67b2c1669fc9c93a7f1341c45e0f1b9e8bb49d311ec3f927399175dc1c45d76b30a783a1613339a3c398d2b38ba5e5a18e7323612d59c5c948c70993a067f0e649e12bb0bb98a468b2ae4cd4e4590745d2784a5e1ad5)
(br 93
(k 9 15 0x3c48bcb455bb42e86795f0b9691776a3c899fe3d896c5d66454b348c8cd350d4287f45c4550d789273fe5a4699d331b0738b9174950922e84c3491a4a0e71515662ed328455de93cf48aa4eeda081c48f84838a9b093b6627346876a2e19e73469173b6165d0e7251138ba4a2865d459da7b0c245883338fe9912398a3e18f093b6861cd1e7196c1c16713103b4a831707f8da4f079e8b5c5c59c4c8cbfc3d9434b96691c2c545173f88b986161fc732ce4f07969312132312745e461164ca2f0b9890945e0f2d166918738b8757f9173dc661a12386c9d312630950489839acc938e67b8bc642ce260be6524e7b859431a47383cb5dad50738da4611b1b48e124d53b1276ac8e2613b39cb49387f24e7396bb422e868f87359c8e0e0e647e267b075479273d8fe4d5270d576c64e6b38bb7c3fd1542d1b48d07458971fc731ee2e6f883a2cdf0973495f17226858df91a2e283298391e8640c9aa471b1aa63c2c5062a8c93353e36ff0d2418e61aa39d064707988ff45c898e7071fe1a4af8ba5c83937859192832d898751a4738bb3d1e33c9905f9b99e465fe83a2c41e47090f625d5e1ec96b3ce71786891c1c719354a54139c9c3d8ea2669abc51907bb1cb4496c74139c5d66fd)
(br 163
(k 9 15 0x2364595f150c33ecdf8ac649891b37e3222e6fd8498a649f8af15e8d9cd1f4d8aa345788b0438aabd96839276a861a267f8dc344a51e4a5f698935455314684ce2e89a1a9722ecf455e2534cf1f694c54459ecff8cbf48a9493c616232fb45c47c2e4a434b31668f8d831df649cc78ba367322e42cff7cabd963edbe0e64d9173fbecb68f70b3fdaa22f5704bbed178c9ec98bfdfa0736f9fc918355be47399868b06a9cdf66f98637c6abecd275a5e0f2d10732e5a0e18dc350a29c59a3c1ed8e3394ecb0e63ed0932a8227e759fe5b071c20c77dc669adf2e87d9361d51785cb441e5b0d6a883a2f290e64bd45310cf25cee3f8df3d88f19e91a2a83bed3139d044b8754a42ed062a67bc43d87b25ce623c4bbecea17d561fc8b22e7d9cd9f197ea44709193c5fa1c67b2cd0a1e2857587ec9c9291984c6ce60e7151f624f4d859fa7b63838b54212fb39bf52e9f11342d1e21b2731d9631daa08b47cb4136d5969173f23e96a52eb83841e1a22ec34788f9fa5c4261b2705f8bb1dfa232fd29a869fae10991328f969faa91e24669a23e5a41d138688bc5496c1dfa7f10d2f88f39a363683)
(k 8 13 0x838fb65cb425e8bd361a8514e5993745d1e0fb94d34651c2a6d0433cff2d838539f23ee0e431ec7892796b3d9638418efb8cd35be5d08f1ec1d517859765a1373122e9192983cb61ad52365791ba5883ca55246cff4dd0745ce63ec3995671c246aa17319388a90383a172920e8ab8459aac81893c1ce6cf1f647873598f717a088ba52a0c541ee4e0ae738bacc858738bb3de244cff1663dc8c97d349b9339394e7dca41fcdf59c5e32fd1aa7e853893c661285232738d907758e320e8da1449e0e73638fb3b493b54859274fdf6fd4b9071961ce0e5d35493a3278a062131b19f2739bf4868e359a0646c7dc9ce646d0775a1442d1b0e7273d8939ce0ec72821c65a6aa5ec69f)))))
(br 70
(br 56
(k 8 11 0xbb1fa838ab6fa2c5590a236c9126e5459073947f8fd718c6754b97c41dd641c99458e511f3738c4d4e57ebfd2ec30ed20ec337e6e7f865bfd169b01852661a3e3611b7fa2f4b0ce3dc9c8b9f71565889a2e9191b7caec89c75be1fe5462e1c697b89646f9763fce34bcd489a2ee57eabc6f90945cbb11b84d54d639483c24ed45e628f883b95f641c97618bb0df8e9772125e7d9da6fbe48d8fb8386313e2e818c33ed0997b951e73)
(br 44
(k 9 14 0x30c2f98630d362ed371868347c1c67a2eb709b4595e4b483c75522368b106c78aa06cb18624461a5e0e5b83ecbe619fc8b2bc8aa0691658bb11b31dc255a45be5d22e618385525f1c29126c4bb0c61a3e0e0976188b4dd1c913956e24e7f22ca59522be4e0c33f98e45a0e2b470fe2a5034595ec924e819178aa45963848ad1c838e189aedbf6122e6191718efb30c7d9868f8388b45c8d8e581b0d6e1f6838af8b9178dd2c99a3663a0ea922e31df7270fe4588f579173ed8f151864dc0d96207191232f997151238ca2b472ec658c726c8f83899b2e071d6fd345d9136f88b9bf2d4760e678e33fc7fa6f1726a8e96f134b89715b25d15b8cbcff0df2b88b2bc7d9869771c8ccf1fe1067b638af47c5e3246ce331cff2167f91b42e9a2bc7fa2e3b331fe20e8b4190765b0c65bee6215e4bc5ce112ecf31c49877a267b2dd2ee3136579134ba3e82fd)
(br 50
(k 8 13 0x4b4869ca1beab1beaf3948bc6e2a394bb1f69196d244b88ad255e16f493988ab2ca4b7d2222e830c72ec971f68b986a93dc1c1cb175492eb718e4559240c732a63acb24dd439a2e618972ec248e661aa4899068f838c31528322e910978bb956e152833248aa459624483a26bb6fd8420f411f632cdf46e2639439a0cbb83c848390d9ea8a176df9ac26f23950d1ca394bf21b090310314f273388ab1e7ecb12244d76df17645470c852724f3b3391d4867e21aa72428abedca1770d84c1c0be489570d918539868bc360e4ec47c5cab8ac6e928513f1872d4b93129298cb4484c315578a39d65f1d6a9418df25c4d99c4b9ac4d9bc6faaa771074561a48e127ca62436064c50775a0d2244c7c8673dc6c48c1d7699)
(k 9 16 0x5153d08bbf5cb2d2827cc749ea9a0c783d3499968df8ec7c51ce596bec264fdac8b732cfd0c32454f07a8c343e65a544918e583d04658eb0e6c725cbb838918bb1ce0f172ae3649ba90d10d93b2cdf1ca31e4e49e1a848c796c1c20e8323d5237d561cb0923f071cb0d53c6e9a41c176df89a0f21424939d66592783c34908919d70d539571b4287ccb449d2d7cc347fa1a41977214c845d134ba0f5108f08b2ed9eff1165da46ab9a8a1c5c91c1dcb4123663c24978971078b99ea784aa30d7ede483a361be45ccf83cb42dcdf91a37752e829cfb9392d46d1f0712e93a3681adc25b0740e3adfa6839c9c86c0c8eb7c40e3a3ed094364f0708b833a454f0d91830e1aa783c6d0a46c4bcb48182fc6d1683156718ab7d84ba072f055c9d03919277cc6c81c1e1a9111b41cd646d0747aed3349067c4d1b05f1ccd67d87347c5dfa41d173ec41d547e99630c0e6c34bc5d1ec922623e2e8d9be1ce0ebb08f2de2e8d839c5e0ee5969071f275a463e4e66592345e0e831be37d0739aec83b96422971b1f72725c458cb5787322c93abcbb3d92f2324e81976cf3ac93853d1636f9083459225d881891919ad2e3ad271db034d92754c4592f2330c91c0d4f0786d8429e4629dd647875aa4971c646d038f92325ceb86a456e52ca6c9c29e3638d16127a68d55f2333d9626a3ed03a6a451d2edbe06f45d3728eb7cbe9b0d1174194e4baa5fb19))))
(br 66
(br 56
(k 8 14 0x12ec30eb33d073ed3e73107498e34b8ff41cc9097c4cff41d1641dbe47aa87f91c83a4c3843bcdcd56f92161a5c17c81a0e7f91d169fa19070d2a720e9f8f8eb0739b907aa8f264a328b0738387375b7c394e14bb0d1f1d21248c1ce4697d36320be9f13e47b3c2f986539517fa5e6a17c733ec83a3c30c7d97d924fe328b54833e6b1308f9ac5c47c74839c7091034b91e5385a62f4333dfe22e81a5ca77dca5cafd0e14651e1d68f4194323d761f675c653eed)
(br 32
(k 9 15 0xa0849e929ac2de223cb33ec978fb93a7e33631152930b7888f27e8dc2c1d5befb8cd1c24612123234bd418c9254643c48bc669a19e8e2331b22d7729549093ed41236f111e22e899d5f7472129188389a37559abf4478939d7194f837e32a95dbb44b91e132671d693c2425e3278a2c1fd264cc6c4ca363ac83a5c4992f2784891bf50746d17554193320f271326715651d554c8f18bc6c545293f9de8c844cfe5b9df7d26b19a3929aac25224251b1c3630779c3338dbc4938c7356c61d68f8dc643391624f078484cadc3bbbe37554f929293234dc84a36652364592984d5445e9a6a9238dc65770d091a06a73596649935204a94788f2cced29d3e1bf152829da8697c0c206821671342e33331be4b8b34fc9cce1be93acc1ac7393c1ccf0cf41c973593349d664cca6c9d078690c33e0625c89acccf99859a7c979399ea21ac25c9323c9e22e975993f350a613eeba989f24cb393a048b8b33ad1e11e78c0d3ea99f8aad443acb3408b3548eb86bc424cd637d6647d26362a48dc348d9fb5511733c7eaae6a40d04548cf86bc49fa6625e067587b7ec65171d2068da0e2dc40d6e70c6d07b48b711f07a091b41c30e92650e18d8e183da450d6e2dc53c9c6391ee183d063a22e9738445927187034bade1a544929067da6f2926a05f30e2e7fa5ca74de53695545994e31cff4bd05fae5)
(k 9 16 0x1191324f89f5388ed251947bac53875a0d3237d074344bdcafd2dd2ec3083a36e55385563675a0c38cf67fa82bb4c86ac8c91de43f6464f4e523d54474e52792f466827fd0c252fd72bec4090b2788bb5682b31fe0ce72cbeaa3f4f24bde22de330d4b88da1285a0e7fd0c50e4e8da6624e8da0ce34ceaa29e4646c8da4f233ae330d3ec3edaa71a36b34f97c838b320eeb478709073ad6e8cc3492a8241dd640d0767a3cfb084c9d077e9275bacd3e7321237d072aa78c6c9f8b38dbbc20c7381adc5056f099e8e346c3ed5245d1b72ca455884a2ec9556363ec55c4c9f84bb25cb1724659c6ec3357e8b71238dd24339ca41ceb266361df3584d5453a663ae36f18688dacc46cce46cfd35a9c40e92df8e8a707338e9b0932c8eb7c4fe464bbf406753c364616e93c34a775c6e32911ca6a84b97c739a8811065dcd446d073f96ee52e86199c40dab630ef49e0f091aa3ae6b1b16e538e19983ae6a70d26364a5353be12910ef848e18d848c8daabb20e29307708a75bb961a2b30d083d5642565e220437e2683c8449ce183b9683790e66186f97c7321670b0d261cac34b89fa371721aa7236df48d263a18670a5c3ad0348527b18909a45997e7e84a0c2f9be9293f4264224f0786aedda65)))
(k 9 14 0x715348ba061c31744e5a40e3b2529a26d1e4b4e20e29f0e29726c475368f928939fe63cb447c35f70720641d2e0ca91c0e3a1034bb0c9ba2e1a45c91891a5e2f0796adc1065a20f1d1364887fb0cfb4bc4c4893708f9ab2489cb52f17a895b20640c23d921ec8fb4d0e2e11e3dc5df6972cc1253da5c918bc8e521338ebfd03106929339bc6c7dc1e62fd12641c5f4f8a491e2f9070d1c52e3242cc59cee3a9327c838426bf2321681a0f1d3192d21a47966c98ba5d024a42f8f61ee8f352624c5930d22e3c5be2054f1d1278b9572d11b49c28bf48bcb662144ab25b179187ed052d839652210620f0d648b341d76930fe48cb31be9dc1cf29b20610d4dc1e128b85a6068b8a1c0dbe798e857c5c85a2eed5da5c40dda8681ec8e91cb442d1345e6a90bb485c3576991de5b87d97c85a2e9796855c8c9714e6fa2f078e855c9d3346c512924dc244d8fe5bca49689b84c1c41c83a6e128d9472ee5b3186a44ca0df4d8579be9b0839fdf6912f84cd244d964839ff213d89b2ed663fc0e3477dc5c49517246fba4a43071c6599173ec3d9348e3ecba4cd5d3ee470b4bcb44f9362052226c98a0e913790712d38a5d1640c1cd37076fc74939f614993acc818af93a43230ef99a4f31ae88ba4e5d97c8b97626c99938993dc8c1fdf7072cc97a4e7fa0e176631fcb78b8318fe4dd25f69796c3437d364c6ba45c45cfb64845b252d91893bed2d83ca426e463ed334bc648d9168c90b3fe5b3186bf4ead5)))))
(br 84
(br 70
(br 126
(k 8 12 0x559fe48d1d329ac55bec591c63e8ff45d929aa3b490733fc65c5d9319095859231be3649c61c6e6a0ca619463b310e33591e23d2a27e47c4c47c5e6a22e6514d4b53d9193d1aca79793d8bc6c99a2e8f64a3b011154c636404accb496d242c9f647ce6262631b13799c55fe49c338e3579378dcc4938fb23cda4b87dc9cf72d13799c561611b64c5446d079ec049b957391378591b83cc6464dc61c1e3a46c8f2cea1a6e48c47c067b154749b9f64793735897a4cb62ee1)
(br 76
(k 9 14 0xab20a6507f9c74d8aa6a414ca7d9053ed2496a2af924e8d92746e7247c7f91f0b2463fc8f4bc4c7f91f172467cc6e5a48c38cff64cbc43a2f1b237073e48da0e52cd37fce408633b8c33976493e84197663176699ac46ce32199c579438d97c9a24429c678f8933922ebb32d862ae11fe718f925d1e0cf3920cbb32835aec9f2868fa0c76d24a20c6a19078fd1c3e636bb0ff41ccb3914e414ff45c7d3d8654b91b1a6ff23e0f4970c841a72f8fa2a32c47d3616324bb8b84a9068f1761f7392eda6ff8383e6aa649359ecfc4dd0745d0664a3c93a6e83a2e3e54e384fa10d2abb8dcc43490e2f8f925a9cc1dfe719563e50725c8baac4be2a22f153e636e33590337caf34ca2a2b1b4b46fa0621c558da5a69c1c7ca9a9abac974787cafaa68df1b28a3e65a11c67a6869c1c41e8a1bc7b20c4199e9b1b7f9571f0831be3675a0e11c53368f68f4a91512f47c4c90a2b170a3ce5f282c6c4be6a3e6731f13590883c7c4bd1798c6e8a11f8da5f454c62b7d08b2bc9737e268391725e83c8cd644d1741d1e45c8bc1e6222a53e46839ac83a3d318dcf489a3e91a0a2ecd337c419a71b7c90b44d1f11f4c4cf1b70cb4cb01)
(br 66
(k 8 12 0x30c5f20e731da2f98621d1e591065d8bb828df117431be8f8e99429cc927cbe1871d394c932a048ba6a1948b9be6b1be598e853c6d070328658dd2646df82a445b93f3ad1d11f4d32e6623683c154e116cb1235da070713d82a3a0be48d0e399ac8fa6c6e2e11f3f23289a3eeb07b9f91b65c7483913758a2a7aeb53637056fc048d91b22e89a372118e44dbe0d330d132c9ee371d9f871a2cdf11735a871b9191b1f676ce422c83328c328edf22cb32183889b2d0720e8d8cb6140461907909662ae1)
(k 9 13 0xe12633322a98c5c2ee423251d988c74fd1b708fb3b4989cc41b851f071f276a3a72adc649214c63a52499a3663cc444d07aaaa2a488398965c2cb0834062e3e4ed26230ced8ab8422ae18b9da8f838a730c80c5cf93b56e25a7ca049127e759f3011078d90196b85be45c30d1796c1c4051796a62cb22a0c6cb3ec40e02df9ebe4839216fbb423672cc476c560e4c4418839ec540f753898fb858e58bcb59646d2d6fb8493611c24c430c06660a3314062e48c91c5c75a7e47ca78db0c404e68f838415173ea048b94e9122e2cc056e107a8a32809ac8f254619644652246d1908164c5ea240d332176b45c519891b455c238d1b3fc7fb0ca723717808d5960a89f63a8120a466069107ba48b39ed512c820d8e23e371d83b8481a3223e2e2074f3863e1642390670c7c999ac819063da3e37016fd343fc53c6d862c6ff31df67693731c829014de9a611c24abec70bb51e0e63d91e31cde3bd3745ccc414e1898ff40cd638662a71318d91342e6e11653c6e0e40c53abdfec32264b8909ce0e2bc91aae4e49dfe226f94158efb6591f2370b0eb2ca3f131074ed0532a9cc310390bb56e0ce3e50541a04769f22af1d3b43dc14b247456d1f81be50532c84194598e85982a44918c72ce91a7e598d88d9ec9ba5d2389847c6c8dc84a5a6e47cca4dcc72c88347c760ee1232135829c28f8990720e51d3f3ac61c1cb305106f98d8839f2e18fc05bf39))))
(br 62
(br 76
(k 9 15 0xf10e133a6c789fc3c461cb4d32168999c9648432d8632d2f89c54659672d2d8e310b65a26f13da5c7087fc85312167f91f8db865a3860a0eb536374f32c5992e98b85e20cb3108da46417ca0b2125241d0b3e65a1a681a36f990a04939be41da6e111b9487b8291b1fb2785bc6aa8310b1968f96885b2de253433cbc9ec6c46d1712f0ba4cb5c225a8dd260a1c68319614d132ce5a2268ab2de32f1c67b14b2bd279684d9066745d07196972dec70b94834e468dcc5050b8cbccb859238391f2aa6f8dcb5f2910c325c47a161f32f7fb4e5a236e12aa47c860a087150870b3ac4b94d3f52533c0c8aa4ad31d629da61ac719eccf1b78a7c96842ccb294887fd366220f2d3b505908a72168ba3ce325aff2629ea0a1be8ba177196c6dc241446dfe3862e7b11340e528291b27713236ff70d4c38c9bc0e369f2370b78aec3c63610b33a0493a7e8db8445ec2f19288f22683a16b8a04479fe25eb38db844be268d89da2e25e5f1324f0bb0bc65a2368f38c819618d859cbd5e8112f7193340cce4bd0b5786713ea78da444b9d6f19483392f939274965b0b27e96c1ca9a4e41e7a24f0b96c6e62c9)
(br 100
(k 9 14 0x3ec1d671a891d7893f70c4c70c2c59c5c758829ec82a7d2227c439fe24eeb82cf43d8574fd35e21ff4d708829eceb2cd4d1f29b90e1ecf963d3c599d67cc9442d671747c6c46e4a4951e3087b48c9f48818e5b4d4152909fa8c948f408638e72726292a3b03296938ff23c735d8730e69f63cb46191e494c3918e60e6c3263254fc6ce20c79290b2708561839a7c72a3e4b1b70c1c99a4e41e364fd1b41c8b92746e0f4d94838e4f0b045b86c249c37cf4e31720f1b22e1be374d98898c5c1ee6227f1324e4bc2c40c1ec2491078d91b25d33858538de2d18663414458574bd2e758988b102978b9c65a12ef1262e10ff3bd0b9892741d5324eff0df1ba886d14e939ec81a5de2711272931b709e2858e8838839ec83a2e81a5ec2810de3dcc441e7e25e6638e4e41e36e109781a26f192b2c858978b8ff8c923216972a6619254fc1c8d8c749e1646e0e7b9491712e3d8df290a69ce3248d0714f9195c3d9ce52754890b45d251861ecb38d89f1d6172928697a6e24b694a67e24b6993c75e214997c4d0b45c31d1bacc944dcc712f3dc6e931d04fc9cc725e162cc978b8618c721cfd1b83ca5c2fd)
(br 112
(k 8 13 0x16f313b427e0e6f91546d6f3d0915b85dc4dbf2d0bb3d96125a8da0d0242d072e31b4fd3431eaa22645d071b479611164bb0d96555314b44188dc160f4d6f91d20f550df476272d1c68dc156e4910b41e9a13f07908f18a92345442d8e789138d9ec3292782c1e3a851e28d88f1a56e1e28db7c8f438c749cdf46d0241ccb1134badcea42cf11499fc153e23c9f5d849cc746ea3053c63a2268ba372d72c9445dca20e9f9ca25636394cb2923685cc4a491b989319bc76d224f0b45463c76aa1ff1b25e8ec4c5b8bb3951d3d89746d871718631c974f91d2ec63a7cf70b9691b3fc3dc5c5dc2c85a3689c7444d0b46e8e8ea2ec31331973f49e1649d378da7de2fd)
(br 64
(k 8 15 0x464ed2ab05474e520e329234550720e48d8c83a7ce596840ccb41e7b557c92d23296b7ddb61032dfe32e1683d4424f07b19074fd865a37ccb7888ed260a20c8daa6123034146a2449f93adc81b7e334d12d839d64d88aa4e5b4b821683d45f276cb5191be6387b8fc1465a3648dbe37e0e48d0307b96a2b077690724e8d9ee0a5846fa0e8dc85f35541842d1b4865af920665863a4f2d838f11e33d1163e4ce63a0f2d8dca49392349d9647cc74ce3683c153e32c3d94edf206839518289fd3c4bb2de33d10737a3e41cdf4d90732d2f278e832d1b949f32d23b19729c48c9f23c65282896be48cbb463c14829d6585f232d3620a89a0f574b9d48c9f29488f23f3f82a7e8e31c3dd4c37c93c1ea68d8999ec9763c1444c65c0ea28cbc63a3e5cb25)
(k 9 14 0x48adccb37c4b8639ec58e16976587b226976f8fb27c7f8aec3839c437e329690345428eff658c383cb4e232ca78e6b7489030c74f92f0b37de34d27e8d8ca4fc9f8c84fb1c7f9863d93f192166190b3fd074fcb4e209fb0cb44b96e236b72bc65221969f0674f97c4fa5ca392718efb4f9ede2fd04fc6c65bfce24887b09789b7c2f9273d9274bb2de21d68f0ca21dfa13f1b0f669a3c8ca5aff38cc44b4e3211be21681b2d253f53ef134c74489e2484f19283dc7437d2e4fcf683cb432cdf41e5b29389474748d8c383a7c839be658bb11e9f9283ae3683a7ce3211033ad3e20c8f1d69f8d87b25ceb30dbe65bc4d3052420ea91a691d28e27e172d20a3a9054fc864a237552367fc74e5103419ca475be870878d9c6b711e41e5a34c7b47492a7e0a6924a8e8c7aa88d98f511bf218291b2367f98f0723663b7e5a7538be42668ac645b9be2ec9f83cb441ce641d8e34d1f5138882a7c25c8fa7ce644ceb40c8fb4d1eb718e47b7e42ed)))))
(br 74
(k 9 15 0x1864cb842cd32f109cc544cc1dc2455e241c83a2e8f11f1b80b24618fb6587d9867b32c788b380b7e0a17620efb3a9c446d073acc430e0e47c439871b6fc05f245d2522e539870708f389e21fc7b98b2d92324b30a9be63e24683a0c8759c05332d09124af122e8f892cb60e11f3d8d88ba373d4b48dce5bf01828c31e2cb25a29a96c060a78b7cea0df1966fc9e0b391e32508f80837e4621c7b30e37059ccf44cd271be61c6e0b4d70870ce44b662226df46de2bb11f789392728dd353d829054f46994e3f91e20b1b43d4e5b014c87f27219e620713864f059e9172069fb0e9a264c396c1c4c60614f313ee4e49e5acb0de5398630d322666f0e13da64438f6a70e270b0e9a18e43a2e6f29c99087389c2c39ec6d926d061d0c92a6641d87313ece22cc98898cbe32fb48931115a3bede2296bb4d48da172d037c6d3596c0442d7624e8dcc4b39abc5322147b1be618c746cf675099be91746e6a14c41d169922e3ee0e7b3a9941a48aaac990ce4c9d68ef170bf44b48587583a0a8cce41572da191ebb38891ce5c2ed)
(br 66
(br 118
(k 6 8 0x3ad151d7533ec24f0583d443891d20b39339194fa042dcdf3ee322dc48d76df82c8426c5920e8f3eca224e8327cbb1be839660ae1)
(k 9 20 0x97a44e511b28a7c909228090178a6448d3f3ae268b8f14062a1332f24a1cdf69f30e0e1332f0be39a7c4fb0e36c924e38e7e22ac9384999be2acff93c14ce24b0520270cd5a61c4389143c6033519683893c1cce2029945cc38db241239fa37394888da0e71a88cb37d2513f1b7891708f2cea71b80c167a40c27e0a649c32709130dc642c65c0de33f24a5d90b999be2046fc149932478b0e061fe71a448138481a16f19399c43882993171c2df29d22494a74f82f90ef14c82ca7d871b04fb0ca740925829c24cb4e9a6d13b4fe0e46ca737d220c98dcec326373780881b2c9a9179da7e4566f1b226df788459ec4f91e4170844c9b9fa0e598e2809e24cc83cfc0e643c1d1f1b70c948d9338a8f67590120432b860e8b0811ecd640d078fa9c40cff41ea255505909133fde21a68dc1dc2c316641d964864623d0127f1311e8d8cb0770b7ea601fe370738d448d9966fbc4246df2c880c6c5b93f072664594e6fbace269101aa9e219c2b94e9f3886722e9132a048b8638b38ba0f1ba8865ccc47c6c8b808cb0de459871b78b267a28659c5c34d028fa9c919c23860edf14e6fa6c47e4a46c83c7d4e9f9391924452cc983d444dd1b83b85cb1d13e61a321f7194889fbede209bda4d3010f64f91b0f68b13f3f3abc63a236650cb0113580bc53248c92c1c3fc650cb1b4c8a4c6c8cb962e46535207297da449f8998d88711729b2f8d86b9b97c7b45c048a84fc0c27e06679f8359063d9873f24a8b9871507f8bace360738bc5516f164889c8c93c541964f07091719be54d0b11f133eccf3f11d4d5233290b27f1348c32c1ea644d1741df68b0648ca992a68b3589f0ca9930ca9a2e8620f2547c6c45d1b9191d11f2583b95c2fd))
(k 7 14 0xe26496e44d171f3071164a52efb6584960eb70ca2cb2c4c6d28c9c63a07b1c5ff3111b45cf623291a2e6b2cc8bbed2208b32c6d1998ca43fd2e22f1948b2444d1741ce68d9fe22e3da0e8b22e16194c5d869732b85fa10241dc2df2dc20b397092118ee16f8819059cc8489a0ee15b9644b9be4b60e41496a2b0737d022dc759f2df55820d3f07639c5da75)))))
(br 100
(br 76
(k 9 17 0x1157fa164de3693a0e531ab2307d7888d3f43e8e32728294c1dab0308d3863e0e33526ee13be36e307d6a91a1034d434fd0fd4d4ca71a360654c1f495868988fb0745c45cc6fb6ac8c26363868d584b8c354a6234d54184ac347d71878cd4fd61c6c86878bf4fa38d1b033f90d38c3892338c8bb0cdad521a49c99a7e96b86c2a58939fa38dc2452627884cc932f70c348638c93b56127d4b8f13844f9df1b13e77c1c48d0742682fd10e41cfa46d073da5422ee1869fe24436c0471cc63646d0d3fe0e8d11b7f91b8ba0e11b36c4e6a2271f43442522a09f4919c731939130bf237eb5576a71de7085f5d88486b8d84d3f4ce910677ea6d0a49c8ba361fe4e6d1017ea1a1fb0324ebb2f84c4e29136c8daaab080bbc359c73d1e280bf50a49c49c77c6c40c1e9a3ea15d6216f138d2f11722f5b0efa0cbc9ad514142cd54bdde56d2f709f52e19498847c1c47bf52222efd42de238c8bbf4a492d4c6e31b709f48591b809e29503ecc64e1f6160ca3ec5dfad55dacc25e1698898d751b3fc8a24471368ef2169790b47a461a24a8dc2cef216971295068a26c26acc2fa4e5f274091742c42e6275cbc811454c6164c65f0d788fd06d97c548f92f89a2e8f11744d2e98865d262aff1350f72f898979b498cd5861c280a626d2633529c6c48cca98897c5432c8c91d253170c351a25b3126265202388b31019aa1b2332bf43f56691878cb4ea4d071405319a93186a34988fd12785a2f5d22909409232048d85593cc61a7d2822443fa06c242d714d42fca4e248c47e47358090d3fc5da4f1725f0b989b5aaaf)
(br 74
(k 9 12 0x9121a7b84848a147b3ec6c244a89c4fa1c44b4e32948e130711a20e7f9f48fc24e2d522a1c2489b69a3bc80d35d61f31b1f267aec8fa36eb47842517369f31b0da67c0d962ec9123663977312024885dc5c49d8efb989b4819761c47da464ef96aaac80897408c770937584819772912e5dcf431d373118626e071f18efb3882d937031c630e36819fc3862a4d4cf2628d8189ba5f0d78a2c3862e1c4e189a622046986a5d9607b9190d718c38d9fc2266d78a2c3d92641e26c71e20da632366220e899f436c7ce247c7f48aec41d17424fa186998c68186a5daaa71764b870cf4bb8b8e11fc30cff1721261a2e405de3bc84c9c914069a858d84265252d09869098d9fc84aec3e8bb3ae160e71b70a3c21c5d948586128dcf50246e0285838f127b1b0819e92d22ef110d7da2e8490921317a0a064e7f1098394127a7792d424c7578b88ba135721283d064e9710985a2e45e0278aedaab3)
(br 70
(k 9 13 0x1c27ca3c819c242d9efd07148e130726e38a02266ff1f30341d0ed522e1648f11522e972cb843ecf648d173e8ca911390eb273da461fe8b45cfb8a885a2e8f186ff4b9c5fa184e11c333093bedc243829c562e9105721e2630e1622c738ba5d961270b44c36a1b3330c48cf9898c711999cdd27859337f98c870a65d871086399f4318e68f4bc5daaaf0c231ccf4088a95393b1dc240c971fe3febebb096a3e98cecc625b514c62e70b1ce21fecf24631e264cd2386b8441cc23fd0d709ec22d178d86b5249686b9cb95fe45c89a2ee1639c5fa0e330e36819fc8ba1a8ca3627f133fe721177ea4486b848b9f6718a84c5fe8745c7fb3e068b0fa869277d8e17f9158babc474fa33d173861a1171771a5d961f5011165d92e7107fc9c5792f23409411f4c244c7fc643e55e5dc7c2eebf233898c46d1612789be55e0718dbe5075da1c3ee7e8386d938710db075d8409f441e62714bc5daaa7)
(k 9 15 0x53c1c4351744d5e53457b847136b2c25c86c0d4e3fc97578730bf2719f035588bb3c2792eaf1074bdf6b33abf4388714f81371347acc4f89f3858ea783870b8c4d9c281102af658cf24c24d2e2ecf125d273d87b91abc12e571cc8f3a89b3dacc3fd0349d1b41c67bbd371c4e647a7dfa7d2a284a0e4248f2927d8d87da13291df1b09f3991345d1e45de28dbf56649c424d67dc0c8ba131b1f68d9090eafb918fb1cb174259e0ce84c9c3fc5d66fd55a143e9077e90723b0320e8fc24e20a71717442517859fa779b448e2e4a5fa47d3114cba24cda7112624e629199432c3dbbe664a48ba17312047b91a263bd13499f55e24e86bec8da4e49cdb171353f4ce4341d4ce212651c4fefb938fd2069397c505fa389b62f2308d909939961a127849277d9c4daf9558ef3f491a3e24f3d7d8ef2bb279888fcb5f2711fa23731779351fe83a2f3147cfb389b4778da48d3141e3a27252e6248e66ef24698c9e1a1172341dfa6513348d134d886ccca5c6dde1bc8290944d0746c7e9393883ca5177e9f54ed5))))
(br 93
(k 9 15 0x36a2646c7d370e2488712464698c9c4c46d08d418d636a46471721a24c514959193136886c9df2e38d869961939b4ed0e224e4721cdb3526e1ee4f2311a93be6262548712f3712298c9e16485311f2470ea3595b3295b3686d4ace42992b0d7f90d0da4ba62a7a1b430db132b618c7ba187f4a91f388fa25cd7238babc4cd2d8b896c1e4641cf98f9011c7318d9073fd1321c47d137cabc7d9089192398c5d132467c8da48d1b1f11b98c366a21a84ccc46e2e57e0f230fa1c52a24a7136c4c1b6624251b3ea1ae3939171c71b44ca0a020bf0798c8dfa1f447c7d33c8cf92527c88f9fc939ac92a8298a427d91c1da6a71fa8f87ca1c918699f5434bcdca09224a9213e9552134347ce3278191f2631b3f5270fa8f8f98db4dfe0ab271fa1564f23042522719390150521469fb0383a7c48d0d8b87699432cb499a730122ef185894a47070c2809e3177e848cfa4a5212032543c1da6194429346d254a49f4869253e87d69c841ec873292a45d0b3ecc64eb3)
(br 79
(k 5 8 0x38c868fa1c6ef59a140e32748c0c8b20e4cd0777a5c1f64e19d278f9de25e8fbed4ed3)
(k 9 16 0xd686a631b0f937cd3254418990d30e367f21a971fa3c531104fe42aac21c9a23e87204ca4a90b44cd327a86c6d0ab30b3308871fa8690b769ec81328f9145214c51a23ebcc4d611fe89a1b212173124e8136abc909e298882c84d32167e9de69a5d661278990524e4bcb6176121b211fe49e17313c421b274e6c222e8fc14ff1daaec4c24f133be470d908769fa26d1f96c2e62121ae9f4fd78d1d5e751072fb233e5be698df1bef908dc8cfa58d3186c1cfe2970d1fa699f52e3c49ba2f0305f91a2edf558df10ad310b779a69759a0c4c4ca1c48692e4346b91995fa4d498c34714688f91f9ccfcad94197c8c2bb0b3f50d9b88bd6ddf3121294897c2d1747e62713690946c7745d4b126df3c41f29b2267b339313e4899ecef27017eb665c9e168ba5cfa0de65127227353f432c3646235f2246713699c46886c6cdf51e461ac3591f3136c5d561bf0725c48cfb2630d32bf412e7c92cca288fb4d44bc3491a26f927a34919f68f883a47618689348ce398931698fb1a71f2468da2e8fcc4e26d10d998df84a364cc9ea1b1b778aa937231f31338c8d92f1561286a4e4e17ce37e90941444e4ef948da67d53a44216aa4791346d172ab235791b45d2325c8d92369a156637c2430791b4c819beab2264c5338b9398f8ef47e46af15e69acc4b9be8d9a637c8bc0d1b5592345c91a669cc7d1b5791746c8dce46992f2359d34da46c8bc0cdf07f8d91f6f92e48c35c6d1f69a9c89a36918185f31345d1e45c69a1213e971b9887ca474b0da7cce4df8fabd1a23c69acc4c4b397c6c23967172365395e25cab27227abe6234c81aac4de72af358d32bc9759c8dfb01))))))))
(br 101
(br 90
(br 100
(br 119
(k 7 12 0xaf9684dc9caf8c9272a6a1abe3a8dbfc40a6224d373fe4e4ddee0fe938dc1c4993651439a04e33c52e25c9957c2c3f95e0819ea32f710f1b4288babc9ec6ce6126810daab9384fcba3ea04958811c62e24e4eab14193840d062ee34bc243f90e3c4b1498f71ee955583dc5999e7397d8439cc48d9eef14c848cff274d891a6c59a655e10b4c93c4c62e8ed5d2f0d)
(br 103
(k 8 15 0x7fc747f8997b91d8181e32f219e6af22e8aa3a3dcb186a8c3c6068ba2a2ae2644c97c0cf786a5ce34311d43889538599cd2a1cd2625489519254e53110d40a8c51a4c4b6a2989e258a5443662992a8951124a9647b88183acc4a9330d12e7d3f9552260f69728e0a8ad0c534bb314743c52e7d07b4b93d1334d849630d38c9c5352a448a530962073a6a1a95388710c69f9270bef72869fc0cbb4d22e899ff2d2724a45f22d3bb08f7a6c3503190fe3994a4c892a655e4b44cc35461f438a8a9b9cc494713ea043ebc44093252457d0d3938c352f0b099a4e8a9c457ac66e1f414695989c4455467c92ab17f8818972c91957cde4cd27b09c41cd4649d5eb1868b0c5c5792f130ffaaa867dc643893340d27b0838d86730d408a19f685c542be1629b277bc35e28d)
(k 9 14 0x21a9712f5112e4be663ee7e81c642368197d0222c4fd02973eaa459a6211aa325c7193e7e0bea310d7287184a5e5f270a93789496ca90fa9b8189322438a1c8d20417d1b0d5183eca449d667da049389c8e2a3afc34fe54425f2d40d5437cc41f4c240c978fe73388399fd550feb3216939f5032925226d0b2132797897a169d9c4ff0d4bc1c46526458a9129619c52e54d034650e11245c64a91164f15230ce230c7d2a4619c49e9797846a6478a1aa329a4c4e2549174688cca478c767e2a48923254a4c2050d262e38ba365ea711d719e294850dc7171e31d9f838ca4f10e246c365e972f90d1294c62e0e2978eaa44a52faa8978688b897979c663191870b3783c60b27166988fb4251ba685f1633b83ca48da328591b41d4d8e9312cd4d0932f8933ec1e534f102536328594d2a294c1e3b3f1267188697ce3a684bc367627afb4c428c932fc1c24c812fd36524353255cbcfef7132519561161fc8b81a6c7d8f986a8d0e38cb0a731312d98a0e22c798a88cc54fb9fa8c22e262a5471b0f1a88618c846cc552f715211738cc633031c643531818e33ccce1f6f313186b8cfe10e4697c8951c9d4eff22a204ab4b84352e8122632264a8a5e1607d96a051b12e8ac351a0a736cfc36cc44694e42cfaa521a85be44e48bcc5124e54f1b07158838d0e631523a8991d4488d8abc5fe42d192168cd742263223298bfd0d46d2c4be1a224b38da16f121a50d1a234619c6320fa38b0cb385a5dee2043ea9424ab3a59e65194a890fa21673156f338a5c3c4ab448512c4fa9b1fe9190d3fd0e44ca1a46631cc38a8e2e204ff79a343f898d749a50531368f14c51a0e36109b311054be86f186a664eaf)))
(br 114
(k 9 14 0x1f50d1531d24f4d2327dcfc2fa34938fb8ca948690d40885a643ea5a98a36824c50d8e92115285cdc4b4fe85a05f21f4a521a528a89f50d40c741fc3eaa5022a636f953c1c4be0e1c62334385c5c205e7079f83f9172f0e62a4ff078d846a5e731e620499435c62832338e1697129409295053a1e685d051a505327f9381323ed064e7f1431644b9f5022c2929f682474a52349d98cfc4a47db084bca4e22749929c929f6820faa51568ba36632f81adc4c5194854a08d98c5c1bd030ba0885a5cb34344352e29c3ed438ba3285a5e7e812324f54d8185985a96524a48da944661a5985bd2d1998cbca0a32a593a0e29d206521bc879b83ed05c73f8ebdc948714c94d294990991327b94bec91c4c204a5a884694a592ce830b93840859ca5330d04ba06a2204b3a0c2dee4344644e9c6462ca30eb69fa9a714bca486a828d03ed850244a94506861c43891b217d92986a662eaf13a5291a4c8a514a4351a5198841d139ca74f92325ba9489a1a8d0d6a196686a6642132216af216979b9cc4a87d5293329434c214b5ba749b84b9be1a8d02be869d43652993890b21b4d1e61ee8d2dc3fc9e0e4660611a4e966174110b12e81a17432e82be867107f49e26859653a49d0324f130e296c2cfa49c93c5d030e2b0a9af742e1b2922626eaf28c2c8fa9785be502cf)
(br 121
(k 9 15 0x3ec43bbccf242a09024eadc7788ca9d9f331f61adde5b8b7678fb1234d82c6131555966ef0fa27566cf2464a5f611a58bedfea71c65594e41529504849ad32163230b191c2467c14358fb074eadcff270fa0ff270faff5399e091a764e7f08620e9d3fcfc50d32538399648ea4a7d4eb3d6f030811c4a923446a965e0e32061250c7dbfc9c408a0c251771cfd6e102949654a54120a496835f4e9fc1f28e9cd522547d1c452a049d468a981929424505294092590a764f2f11d4a6422de8211d5b91b2123a714e85f226a9086b71f67f1293fc9d033f838612128c876c9e2624f133ea044b5021f4813f8409f56e3b51d21c731f4e3290594687d5b849e1289ca505474e29d01c53b27828a0a347120a94a832789cdd9e246e304754190d566e2ab2d0871f68292a3b3f2a296c9d024753b0707125e81769f21c69925693aaa9fa06830977a5c48d152431307d5b92e8a8b725c4ba76273f1195388d252714bcbd9e4aca0c25de44c2668246453cbd63150779f68e4554f217f93322a9f857a587199d0c52895588ff469f4b30992c4e24851afb8b84b92a2883eea305469294c9c4224a2156897687f9851a11c3dacd334119e5988976889528a7164a19f6891f471468711c623d0c3fbecb34cc84474e225c892568623aa6a249525250626972c894c4c94c251d1255847b053e8318ff4107f94c241fe828e8f70559853bb43f94f4d0fe97ca5f6811021ec9526e8625491a6cb225489a135f13a4ad2c4dc8cfa1ec4e92a7f7dac64eaf)
(br 65
(br 111
(k 8 13 0xa334bb4499562adde54be4778ff2ad52a519a46df29911a4b84695d4a4d88d558894c843a5c931da8e9f2ab0ca7f8a955a947f92d7c8b34368e46e729920c844d95212e4dc845d828ef126a90877fa0e9b7c8a325c86a6dda1cca1d051a4c50d46c4ad173bd2796a367321a76995326109d09ba5ea26982843a5c9b19a43936ab76867a8c8ea0a9b10e454cf33aad1a4a54733532710ff4ca520d30d0ab33e8650d1aff8e8a19ef2748c59c6e0af12821b48da2eed8c9521f51a1568d2068b90745cbe7faa44b9fe166952568ba5ce625cbf1922eef2189397c49d6649d46770cf51a1c388f7549de97a5846a8c5f1267713a498fb4dcf745c5454a7cbfc6796652c9d56672068b8e277a5cb224a1cc679ca54992a23fc8ea530745e5a7b867bfc879fa8cde81)
(br 103
(k 9 14 0x1f6a1c5c4ddfe8b95114d48eaaef8394315546c1c46c5c95a2eef0aa8959ca04b196894d45e30baba8c848977da2e1f2871e24090e978588b9154e4a5a871d43a8dff3f1324e9093fd5620eb711d435fe42d6f6320a8e8812949985acce6424473bc9c8aaa63293c50db1c2d2e0be4fcd28d109a0a64928fa8124249502a514320a94c35fe14a671032d8392d85ce43b4e21094b677073fd0b40d5450dfe2ce0e4289fa34a52cc7450e82a682752d91c1cb2bfd0baa8598eac547270812768650cfb3fe3229aa1c9e1a838ff097a1a967b0be50dfe8d504b18b850e0b3d2868d3b425e530d11a204f1828a3589f41630d4a482bc5465f1053fe42534852dd62121828978cd0d02a595927464712122c61a146a9c9e0f29040d3632ff11a5894b0baa825c8534904610d2274fa7112534bc407d7896546b18ebdc9396e27eb742eb2464fb8b89faaa4bc2c52adc4694a5850940963273e88b294ab05f93840cfd0e4a5eea310223af124f29348949f28ecfd0e52a5e8703)
(k 9 14 0x20529152388714e8a942d033f1327f0e3939174b89940cde20e8b12e194813c4aa92798b8e065f9f894a0a9714181a1686a644c84cc6d2954c1cfeb7071409320e2ed1371d43894aa44c5321032938cf14badc5887dca50223b037891747447606b771cfcbe09b21e7f1d2168dac2234b12069a21d2983d54de1629d236ab0d26196329094c1d6355093275da12729275622cd5650c41e5285cc4fb4c8839672938c9d2ac59bc60b4f0d2588992c53a0a98ec0c949330b789c73f3fbdc4c88d3688d265121ee81aaca59ee85a8c294f98187d434f951a6d0eff10d91a2e7c9231159bbfd0745c2ace3476564b6164762f57518992dc1949d2050ea32164250b4ca5e7e1fca51fe8d0a31327f7fa1341083bfcfeb1058903554c60e1267f28c9786bb42acfe4b90a1f50d4d87f58c764e10d78a3478c2c9090b40a945560e45cbe45cb752ac43fa468b84cb345bce616ed20e126992acee2ac768e6995b833ce50ef912658a2e3190e24e7f558a94848116eb152c76364ac4c931589254b5311031952c2c46e0e46e165561aed23621de21034d868a52a48783c75eeef)))
(br 142
(br 44
(k 9 16 0xdea30fa598de931263794d58a6c2a51259aac939ee4cc38cf1a6bdd362948124eab9ee631025894b1751849c6c7192749a8cf75589b24c49cec5198c8da4e7baacfeef07f4e8599fc89235562148923445cef330def712983855cad3b7b9fd460ef30c92a9af73bcdc7791a549bc1fc8193912ab498f71071eeff3bd2c1f485529624991a24cef3726e3f89fa97074987d1e2892347f8b1235e34d7b9bc3387f7baad36df06f9eeff2729d49846a243bc63234c23dc8d789627d1161f4789fe5f469c54644d250774ea4c7b94652a1417ce28d07710344e867f4e955295ee8955b3c4687f558ab1c655a24979de67a2d4a19f031cc7b8f7979de40d9e8b0f798a7e49e46839273dd03679fd3a1299fc0c97a064bdc655bdd36b710245481528559172ad6ea5448409fe719dc38838c3438bfd9e1fe869f48ca9633e6e718ba8c49d3945471a8689bc4eeab468f10b7449cc0e37faac78a72cf227174689ca94b315723409dc9499e44cff558cf589fd3a112ab2167ba9a55a344a44551aab38a4a434859f69ab14dabc4a44d9de46cdce30a52366e71986822948d13f348559dd4a412a23dd074d91a858e3435de2ad52519888d1f489a0e77ce45b89b2de5233e1a3bdc619cf755a16420f6559444e9742429d6789d559a441444cd2cf868f740c67c4d562bc9fbbdc68d3888bcfd0310b71a072720685aa293c1c8caa2554a520f29a7838967719fbdc7b90d8babc388fe1ef718c8388f73fca50da8b7c288a58b956ef4089fc0c93abcaa93fa8b7c1f51a273274fcd213fa19a4469f606cf2aa42c97a8f03948a699f039fbdc2061a1c68d0d2cf85bbde297)
(br 51
(k 9 14 0x12eed294429e2a92c4438ff558b32bc93952df08559bbe923bd232946facc59cfe3281086a42772c53a25ca71de4fc4bddc6f6facd0225c6f99ea71e25594a4bacd0a411e20a542c847f892a1dde6f86d4359ef13488d14a1bea59b852bbe469b054cdd4a468ef4fcd2973092325c8b9ee2f917579fe12f516fddc3bd2e6f4088b14649d4e41ccf3bd16435374d1de850ef8593b4a60e4de2e67c95627d0e31b6821eee30df2a66f1b2369cbfe621dee34dcff1bc5989b2dcb334877c6cff52a16423dc8babc9bb7cff12e3be4637e6e4310b38d2e5391b599bd022a4898853685ba1642690d6909528d15e7b9be7f889b7cef3fc863bcb337a05e28912e5587f9de579be9d28c28e7e9740891a9c5799ea315e779be67a5c6f9feab468276df33d1aa719eab1e2409de2adbe3c59e97429311461be57a052f0d0814b9f4678f138c89c352e18d4e8d3782adbeed21a5b9566915e779be157217fa1a8d4d8ff1531513b535de6fc8c5193748d4e26dbf0711a45b3d6271)
(k 8 14 0x9d234a9282274a34dcab25e621525178a2437c7f539462aa895790d1deb31be779f52e810ab388a740853c8c2955e5bcdc5b94e3faad120e2af26e91a9c358e2ab46859a043bd026526e235e28911a4dc7bbc552205de7d4b90c3e83ec6caf152f744859a049b9e2890f73bd027d4b9172a427ef1249f44fc3fd4e63519c51a6f077a5e662ad336f8a30fea708178a5e7e28c41cff3f8a96fa9e361564b9ac5192f0d121529f41de814b956b37ba145490e428719fe9bd64a915e6f9ff434484b9373fce37b898cddbe5127e7f897779be25d377b9843491af13e81fcf737d56691ee778ab6fbb47b95e2adbe8d38a6c678f73e87d53838a4a7f4e83dcdf53d3429cc62bd5671468869c41bdee48cfe24b376f9f536b1)))
(br 149
(br 44
(k 9 15 0x2827690d3b6528289b0fa5fa68de932cc44966ab29a294e67b93645d4d282a6a94f95194d3b4f91f2a33dd561f2a30de93162455da7caacfeef13a4144dd4b4e87fd2d3752bdd2611a10a7752bdd56504f9071338fe9d20a7cc344490d3fcf14697c44a942c493a065a5461a162f12069a7d51b3c1fdda3b53a528b122f410fe5293b29046b3e0ef9518671126f1fe7f5585047b1be0eed107a0a9a8d141899217fa941bc7f9da52a6ac47baad36df07f558f75283b505939fd3a4dadc0fe85b3cb34e85586740a5455a6df20ee494fecf13a4954d3ea6c95588599cc4a541929dca6a254a45d150df4e65b410cf2e8612268143672f92328b8ff38cf1858f18a8f986d351aaf0e3a6a5a2760e2acf14b6261673bcdce310b71d354a21a7120e435ee7f19e7badc7b877578a367c2c2053aa6a965233c4dd9f0b0fe434a24fcdf94c1c242819b88ad35c655bbdf24ec89b3d171f2a0aac545318b877a0557452268aacf371ee3f9073dd3644d6f292421fc89986df33ea30d7692728293a43070b31c6949e34328a719e34da7bdc9ca82528f13eb3e0a97)
(k 9 14 0xcf174711264b936389125120e7f8ff67c847f893bdd0b67bc44fd3337e8210acd1f6424e45d2374d98be43f87794e9326cf225c6fa6d0a19e614a859c848dcc5121364badc6faace2ed086a9c9b14e4dcc45048d9ff4d98a24a21370d1f4718fb410cf3e67238cff46e9b313087f87d2868967c15e246d2150c8dcc4839ee6f99f0d1fe4359e41d4390c14e28d0891437f986822374316e579be779fe7d2ce424a4ff46c8d9ff39236156f71572714e49c6dff4d98a944990a13b293887faac9748c28e464152e84a2433d464b9c47c94a3e4a5208f9232cf4a894a5c82b3ce247a18ed1da7ca9a4129c2be9a951236f99e48483ce60a19ea32bcdf21697949c61a24a8487b4e8cf4aabc6fa4e37d2746cc6a720e9fa4e7f87cbfc52c5d5e45dde1852720a85bc59ea328233df242c7194841e166f8292941612973e8858ff073dc4662eaf0f78c9132be1641482aae4ecf232254de42b7d668110aa687fa34e213a5b2ac6fc8c919c49b0cf85a2e465fe47a18469dc9b13a4851a710e2a6a56622bccf11b53a1491a0e679c467d361a24a9b28c454f9779be631fe3fdee26e9b6fca42bd4e15e8d51c5c5786fa35275389d51b3cfab1))
(k 9 13 0x214439c42bcdf3fd9a4ea247f93327a868594ec9d9e19a8927a86a540b286c9de238a75be6905b956cd434d2434c227e8da147fa368928be429c950ef90a74d20b29d1219ba368928877a5c3e4b79ba368926693a3641d1b6f90749d9e43a54c21be7795c5b9a45bc2cc338bb490a622ac9b2c8579bf37242ff46d12217313ec5392b0d12a53c6c7c91350e82ff3085799e6f91b485ff05788868878abbcdf33c5799e2270d3ed4e41c86b3dff0538a3434916438ff4291b3fd122bc89a0e85b3c46d12df0b29892144bfca215e235bf3708d6fc6c46bfcc2a521642e7e3ec94c4c48cb3b0c14869667d8ed535292cc2d5e464466669f83da83054a64f1342d9e21aa70f63e61a8cbec2472782a53136f829aaf21ddb0b7793b0fe67a17234fc3f9de252b316c51c8d9f271557c8436be6f53c6c48d134b889a5cfb498651ed41598868a959d854edf838898f98da334311327f1948482c6d1a485294153a112a3669642bca1b7ca9c9e0a7cc344ec7ccfe4213adf4fe528c885ca54d93bedfe81)))))))
(br 100
(br 87
(br 70
(k 9 14 0x9a8a79f84cd062a5043e8f186a9e471313118cfa1f531435330b22a037cde1b331e239a1a990631ce6e48c631ce4e7d8587d093cb4fa12f969f54e812aaa18fa1f4e73725e93897d86670d89b3c8d899c6e02474f907d9387b3092f23868e11f41dc9796a6616ef26a237018ea3225ec316298cce1a1319998675262992664c8869ccfacf85bdc23d318a898c644b4fb130f92970d519e64ad394bc97cfe2779538a5a72a19fa93c642c90e3f46d1659f1d1e31326e5389b965167cc568222b372368cd7c8a9d48da2a9961bfc4c64e0faa1879988a71c4218e3430f67d91c9e1a272cf0f110f0d91c9e2629cff0a1b3e1697bdc91923868a350cf37fc9e323fc439414c8f1286ffa69e7278abec6787114a7d23c7a48ca507d52a1c38a8e4e23d5223c80b543c98689a670d4b8ac9c480d362a11ea51437fb3c38531869fe3ec52eb30d1f69bcc4e228d1f1511ea907d1c6661f5aa1e69996d1e971b9152667e873969f4fb0ae7ba668aa3c6792f0d2a280a825141652e52cb430c6515479f6186971c24cce2cf86db4a891580897a09515041e953013e9157d94b14b80cd4a8a8270cb5192024ddc315478a724467a2ab114552eb2a4b861a46cac91547c349ab5491a674d988d6df17)
(br 82
(k 8 13 0x3543682b94cf2464ef384c2871234cdde3fdc222e299e5fa8b2163550942dde22aff70a644c9f60c73d474359274ddf6fd3290b3f5aa910d5488354d66311cda3847dbf4f20d6910d67da1c7089bbedfa8b32a9c49daa1f68bb84611de27cf9b886129e331b3550e26a54bf443c6d22b30a9308e12e85d0f64d23a7e9952207a30c9926870a2c612ccb41631945986fd3a870dc4ab1c32f14e30c644d62e8d8979fb3d808a71848b8c9948b95642e5e22e7bbeca722e3241079c65163f5861df41308fb45dc25936a3c9391d8d9395449ad05017e8994942acaebfe4e8d8ff8a97429cfb939418bbf5c28922e11e6ad76163bc97c2ca2212ef2c292c2cc214b8d8972374b6abbc7ba2e3552efd22e45cf78d8997faa6023fcfd22e7faa4779fa3dd1754a3d627d)
(k 9 15 0x81384b09c30d038a5dfaa922e22e8f9690b25e85bdc85c5e1a3dd271ec9490247c2dfa91031c5d2f47897c2498bdc8e92fa6c5e1a3ec8f55870c5509139389c30d4c9b42048b918811d4f60b38e89b22dfa8113622e9722dfa7510b45d2e23289a9d17479b55248cb309740cb41d6c223c7198c3424693ce4939c6c224f09a09358084591b49cbe71989b53223c8491efd1463190912f173bc34539748b90945d1e4c54e6d08f4c62e4a5097e88bc8cf925e1a48c79a5cf92e9714d4f922e84d442ac8679cc4da7111e1fa7722e6b24f0d9199522d522686a124da16778ae9e24bc2c45e967892eef13e18d03272e86f1ec89a5cf90f68f389234748ec5c3d8ca13e3dd8413eb32191d53d25032709b0ac3a96c94a8a9b90d029721a4a61633e3af17e91b13386a36ef23a25e1af70fd918433cd2f172522175d98a1a26c634093e1d489a1a8490cf7276a91322e44d0d78d0c989454b9e20ee67bc47287367a5e5a4c49bc8c39c5c4dd9f25aec2c7f8f74ccd58ba164c4f18688b9cc45e1a9784bbc2f8da21729424398b6248db61408ff24610d664bc3489a1686ca4918b64bae30948844d0ba2a06821ab09031b56bb0b1363989b948c70d9888110b7dc35e3274c83c5fa8b0ef49cbaa687b1de1fc631ee4f236a88690323102cf7ea4448dde67a4e9f0898eb27918ff7c8ff24f0b24f1367a6d6246c4a64a4cc2c20b1d09953c4cf646df2ff05f2ce3653494a0a978ebdc226f13fcf64d896c4d0b4c882c8d3e1053c5293d9253c52997c4c9b9e253e530b4bc9c3991e22e462648f368991028f598991bc9b8fd41501a2a5216194b0c80cbede814bc5d527d)))
(br 88
(k 9 14 0x1270faa906f48c0c0453897d1aa308f52891c6c3f4fb3f2fa2c0fa6f548278fd37a46064347d95f8697d4626c8da1a9507d8d95f3f61a8d1664a87d0c66526c91a564ed53f84a8fb294342cdf691b542cd0a54854a4e7d3fc6c9494aa307d40a1a1fc3ec9c92a6e52475251f692ca5ab034fc1c22f2d529f255e2a45c8ca3a3f62a2a51514752bf62e8b9f833b0c2a4a8bf54a8ac5e3646d270852067da09277dca442aad3e11a14afd48c0c455e61f6067f1fa71a362634b21a3ecde068b08a8bf1746a8d4eff24a84a6e8b829a14ff2453e167071fa246a0a4b07434fa1f613273f91942484a1a8bccc33841a962f1b45bbc4a9564d8425254d9233c53e7d3f89511a1f5faa710a19c33c9c939e27f3ea7e061ff1709b869157987ec35197d8738bccc4354f3fd4f034592741c2f85f599093f51f1710a41a6e26dfe3fc859fb1747a9419e667fa068392741d0353839cdc988b2ff43439a3e2e8d51b3c1f52645841a34499f44a9ec13b6a9f6821f4a5c36127d894bed4707094a1a933e94d434535f7294aaccfe0ca91294458fe9687f86a54434be46d1d318a92962e8d0498c6d5938b37e8fd458b33f917549f54e234a92321cca998899a5f0d0a9cbce719a69ec97a3a3fcfd8d8730e64296c8329ea1d2c98bee2e4b4fd0c2a31fa8b1faa915230a1632a50e63ed522a4734a91d429094347dc2c54c5cfab34783fa544651642842ce71708b39c650d4aa3c0ce428e7174352aab1061fa8c9851e50486c5c8ba3c714687ec5d1d42a8d9ef7)
(br 89
(k 9 14 0x6f3eaa45bc8dcecde2a5aaa31fa435c24fd2923d522a42ea1ae14a8fd2a5aa9714623621e4e953f89110e21a4b502953564e7f14a0cf2721ae14aa8d3e1f4548a71f64e70a544c82664ee13e87f3852b0d0fe7e861cfd2754b552f071e220e85a0c8baad2210b3ea54fe0ce96c9c7e885256522561b0711549c42ce72d4352a1fa93ca54b1751b3c52952425220de4cc2d170f948a1c4248ba0e2ae129167c9ce613d4ac9448c2410691c1d0d3e840a5613273f8838d58bcb415e2f090d583909264969f6173f08ed3e161cc8e9016acee2f330fa2467d0fad583899868869f49584c9d2eef10d4650b10d4c897c35f6754885d23a4747f4bbf423dde8592f42d2e99094c2d1d45d1e3c497ca52ea93e8cf05930a3c33c85a3cc61cc8f2adde4d4679cc8ca3c47aadfa911323ecc2404faa952885a3c7f0a912e7dc2d1e6788730d393f9243f92e7519e4783ebbd2e3ec87216c33fa047da2e21686bee7209785d848bd2cba9107dcd61a25c993ee16f14a8a0c5c4bd5647c648b8f64247dc665e61d3430e3633ca9282ef8bcf4848f18288ba16913c6527d1094648cd04c394855b3c8f30e2e22e8f33e16fd11e2928ca4481949018d848b3d5678c750af7)
(k 9 15 0x186327ea2c808c2a31462333781a3646c7e91aa383a7c206d5838fd235ee970e222cfa1c48d9f4ce22c3e99e6e085388fb1b1023ec0e0e0fa98810e7e7d949316ac1d2e2333f07d8e87d1b637310ea45cda3f46d3892a1e31d45cfa977baa42546a9027da1a47a3546254a51aa8d0a9384fd9f9f50d2f69da66a588d51a3d2e1f44fc673e93146c0c3ec37c351aa30819f6521f5aa86a5e0e0673e93146c0c94a5e2548f1121535f989f27d8d9fc3ed314352a4dd3f26440ccf1746a8dfe112950be4750737a344aa327e91d1aa86c5d1a972764665e11a4acc6367f11d4c4da0db314a89dc751746917474faa97ba9c4be06122d506938a54a54b917264fb2247dbe4539033690314f1b28d1246df2950fb4394ea57f821a5b171c697a2f0922e12e998687f14a4aa5e13270ff1b77850c388a57ecce2e26c52bf44352a712ce86b862697099c647114afd8ba8c849fe26453a1a978991311238a5c4c54a4352aa38bc9c2866d14efd488e10d67da450a14e9114e245f6fd14ee152927464e1115a1a326d4352b03678538ef18d1e910a7a69fa4c4ef3f62e06f3ed0b4d3f6321fa6f1aaa78ea240718ba1224e3693b2e9c61a9122ea96a891428389df0909dcbce277c352a970989a41a6770d0fb39c652a14da0a5e0fb42d05fb17047a162f1d48b3c0db193bca99883be6317424a70fd84a3c3f632fb488cf0da42c644751b42bbc47bf4a980a95eeab))))
(br 88
(br 125
(br 121
(k 7 11 0x22a0fa798382360e4b4798abfd4e7f11748447c55fe4551967a2c539157f852a547b252770f62752991a2a7f29e4e090bfca5a74f62548aa34e75b12a5729649c46d2cf6a78babc12a7b2964e23ca73e62615e8d2541fcaf46cc44f95ea50a596bfe322448d15e52d4e7b0af5391ea58b854cb446c842354f278389f12aab27e578a1c5d1e6524e4788ca2dfe9f815e9b2714e2f91f1757a362ac7)
(k 9 17 0xab22c2756633cb3455567f0fe459fe0f245c55be22c8cc0cb3119329cdee25a929951563a3c9f853e530b05f1ce2e1cc8b8cd1c4a50b59893a8f29839fdee40c8c85f8b9294650baabdd9e22e8aa3c4549d55894c1c9fc55475563a0c22a93bfccf09d9492784894bf48d8aa32df3b8cf8391340c89bfc94a470712989a2a8cb7c578ff3b881354ab3fcff275389da9b0d21286cd4538fe2869fa3caf15e7f858a6966839fe1b2924e5361643493a7efd9483b4cd47cfe6b197b87f42ca68a69aa5f0ab6aa9a7f84a17271f3131293d88d528f74fd27a6c658e1150f22891a264cb2757878a2aaf678fd24f091fb1511b196f9dc48dbf07081356462bcfd89a2a939090af93c3433dfb131fa42c649a152939fea322a8ca12df123153154cabccaa71566a851abc1fcfb29858599fc41cff298684699b4d214fd8cbdc2328aa3445616939f69a455193dd0a42d0744c55c9daac7aa8f720e4345846692b4d59c65ee7f166679dc2270367a2e6f8b325a2a6631725ab0841a569a2cd0a7ec65ee8f0fe5588ca5a631e48ba0d1ec711e638428f3196f8791aa5b45893acd1324f033fa9e8e911375788aa334781853cfdfe1527ea0c4e9fea309fbf4e1a08a0a74a2252fd242e13cc0e0e14f0907d3889dd1c78a53377ec542568f191fe38440bf4f3076f88585f3884fcdf0b3ea8ca389d1e66f031159ba7e3f49daa60e836389d2541aa18e7d274a2529ac7b818a51aa5f518a34983e9fc1f65278b7d66790be59aac274573fd461fe1f53b073f8750f61fca27d10a5f63a0e4e9f))
(br 120
(k 9 15 0x459be41986a1883287298ebfc7b8a77f87ba3d438ec0c29dbe5bc4c4a4e1379323dcc73ec2c24e2be562142d8de7d97bde1a08d1d51ef749c97c349794f6394f7bc76060c7999bc57a64578af7b86f639f6174d13e8e88ec2e821f513435324351d53857c4c86c0c4354f275b84cd223ec6c9fa3628e670b15e1fa3ca7e670d7781f55e23a7d53c4dbf230d647a3a23dfa0e199bbe1a4747fa4254a3c619bf4318e579df0d10b638c37f9417787fa27670aba0a9b436f9651a27c5793e6f96463899579bf4315e77c347798e6f9ed2a11d979164767e4752957849cfcaf85b1c3849147626df1324ecb0859a0b85294886f147374f89ba3c7ea86c741885252fd8ebfc46cfe2372724e494ee4dcce435185727d1b236ff459236f86326ea323a4f94d49499a389b27caf2357bbcfb1505bc6c518fd494ff277784a5234e92948d228ec4dbe4ccc3474af88f4a4c316e9941c2deeb313f4594628c7d9392723a19d173386895a648eccdee49c93a8c93a0c28c8b41d0c7ec64ab83e965fa0fd2ca8c8b37e871d7f81663a95a344dd5e4dd2b53e4e4a51d7b9f41dcb75792d4364e21b2b7ba6449c1f64e6751851cac23485a6c75ef338583ea4e9f2868c92748e1b470a723d434350a1068b4e853a670d0fda7a4a593ec7606cf)
(br 85
(k 9 15 0x2362462ecd048c5cff969d47f94118f2d8ba3443489bb41dc9b255e70908d959e648c5d5e46c17ddb2722efd77881a7485234a711a5f6fc8c474ed4348488f8b89f539da3b4fd6f9c50a3b499122c715f170f38b891a0bfc3c8ea48b7d9a25ec70a197c8f8b91d3cd4eff3bc799273bdda1cc98a1a4752b3ce86771e68f8babc19c91a48e226c8f2cb7d1a3fc9f3bc4b5fec710adf1fa46abd2b15236539de0215233538646a76f91b3fd8e2bca70929db1557bbc3b48d81a26c7143468af778a1c55fe19c428f29f81b7e6ef9127778274ff270cd49e131b04e9cc8f95a3a3f48f48c5dbe23cdf24e7f22f41053a4425a9e8f4288f4a83fa4458e56a7a3d9b197bacc4b4ba40cf737dfa26693c4c95c5d5e4b41552d93c4c5195f1540ca722a8e86729d221dc7357c5c475fe2460623e2edf46823e2ea31fe898738b8ce84c9c8e884a462edf16328747476830321a1671da0bdd0a0939fb1d39c5c7ba2f090fe418f740cee99212166738bb7d3acf)
(k 9 17 0x40d271494c5231b15f33817e375f3f52748c3479c5c8ba0645d1640d070f353c9cfeb71465bbbc29e0641d0d4550345890a048ba748bc3546cf24e46e2a33ca0c9e2622b470ce3bcdc8d915a0986b71da474fa274e398c9e1613af38b8cf52c3b5df15067999db27262aca571786abc2763a1027d518b788aa433767c4d5e24467122339f4908fd8ea049a9521f4f948c6d4edf067a555e30c8b37d3630c1cd2adf478fd0b631ce33fc8e91d0c5492a38cc73fce3310fe7f917578af67c347b9de8b9be8a9152a4855299e8f09557867c354637d3630cdf479d4578a5384cf5186f89b67a8c8b9beaf3891737e9a11f177e9665640c7fb7c6f867d0e07750df9194a850a97b9278693f23e074d0c73dcef37cc68b92719e63c0c7f98edf2c88f54bf63a18e455be9322a50dbeaf11549d5e5b93367840d0dbe9b2aa989234561aa74883fc9c7f8a767c0c9392745dfa071a5a9d177fabc40cfd988ff22efd528ed8ab1de620627c2153e7f93adc4dc294a39fa071747bfc7f94621a598b3329fe4e4950924e5bbb636ef22e45c45bfe7e22e799cc409fe8ba8e4e1169507ebfd16a581b3c8b90308f488bf1722eff3d884bcca0bfe2ac7085a2f4d3f51a152b71fec7046c5d528f3d8429522148b77adc1cc85769171faff45a3d4a10a53d2a7f236ef2121862e12a42d351776a3d6617c9b1cc45a5428e2e40d16a567bdd0719))))
(br 84
(br 120
(k 9 15 0x2356e7bc04ff1de49ca77fc540269f64eaf4b92b1063acc5ee2356f0b13a3fe3612e23d6e9d858991fe7dc643fd866fc6c7d9862dd330b46cd42cdfa42c971f7232cd3a15e42d8e7b093d3616972263bcf785accfa115978f6858ef37cf7418974f9f4206714fa753218e2bd2f0b085b1c7bb0cfa265f72d24a1bf133d8c30ca9944d2e9d16e63947619be37c85b1df6fd3aca43fe3614eff8a8df22a54ca3a3496cbe7ec78984bbbc7d986af14d4b4dec785b8442c9f3e841a64a714d3eb1c494fa9f11a3eabe4e4949708d23e374d11ba7a022647d95acdee535fe147405671b44d236fc1430d6e6388b2555e216f7216ef3fd064a453c6c94c4d22085a0a972cd023d8a746885cc52530ceaaf21689b1e563ec63c0c3ec1d67ec38c898b0e36ff4fb546f8df3390b11e49c4e7e29dee22c8988f81a9d6e3fc33b7cf761861bdc14f058da26415eedf598b72bc3d92e8b16ea706b408ab59b7c1d5ee1d5fe1d47ba0c976fb0d3a37c5447a93abc1fe859ec839f86f449034bb1c20d0b1064bc0d8e9f0ea0eaff1c23aa5dbe1074d12e757bb0cfa226c72bcb3081a268f638ef206f7929bc9b92e7b8ef3dd6e8b12e899317fa9c4c4af29dfe1ac9f9643aa17317bb0daa1f4a71317b9fec30d6478b34d0df29c7b358df2c91e850891866f9669a3fcef9886194f311942bcef31cea7dacbf51b1d)
(br 125
(k 9 14 0x1fe4e4fcf92532f27e93b552f0722e45e6a1fd1707e8fa914b8fd204cb0b10319949392732182bdc13b23709f22a67c9965249493b843367321829298c84bcbc6f2529189b7c40e0e3947293f035384e89497d026acfc4bc9f818f9242e13546a93a329215865b299fc1d2e2526f22ee507d1bc2325f1bd033f25a2047b4c5cb2f94897c95176aa5c8c8d527f29859fdeec30a719c9f919298c8409d4918988983eca62b37048c4e7279a9dfe2344cc2c918e539966e107d274f61f53e2724e8757ea5e17290f6469353a88d798f34fc164e2343f4ea52ca5050999aa0a1ec911946f94c2dee025d87619684fd86817e8810ca7b4eca41ed8646b84538ff4a49d296a73d856e4229e62e146bce2eaf13e4844793f2d79833513214c458632466623cc9f90a966a2744b84fcb60e7d071145fa1c4419453a2169f969d442c9f13a969ed2ea594893a0f3909f3888323493a7e0f5113a5289ca349f83c860a495150f327cfa20cf36689da249fa0c82a769f26e83bcd1b211294ee0e8a84f9c6172d7c87b11779a3c798ea9727c4ed170f38bdc65a2e32d09dcb6e33f8ca048ba4a8c84b5e71719b1938d4479a1625aff8c820c8f96bce2f312524b62608f29de72d8ba45aac7)
(br 130
(k 9 13 0x8cbdca2a3a23e5a49e33170da4b85f2bd1a46cf749d66a70719492331cb39cb7c1bf2da692d4a4e27d0df50d063e4a54784ba9c2767242b7d660de6b11a8f0de6f94eb344883c754d0971ee999be3a41d2779c94fa08f42c74798eacd1f246e0e7d0c7a7a2e6f88ba36df61a0cab23241e3a37e264762e1ec79a9e4e9738d448b86f25c837b8719aaf7207275b87d27424a973ea958e29caf45c11a6727d5edf9191b1f46382355f3729c20e9ec78db7df223545246a9ce453d1a9386691adf6387161d54468c3338c7798df2dcc74188db0c52a52c74f9f60e45c5183ec9cff0715630d06f719a41d1749d060de55a163adf59c848984f9f54a1f5f20959294e24a9727cfac72be4e0deb731c8f2568eabe2e28c3eb1c31c3ea74fe0fac74fc9c3f98e4fc6e0e12d3eb1dfe16648d27aaa0c41e4223e369f07518e834691b48d3a1fe3d99c29636834a8419b4919069d208a69b48d2cce41ac8f9c9122c8418b348d0732ce53a3e93b51d3342c75bee115e23ca18aba6abe6631c52abc20cab528af59a3e3628a970de1fd6e0dec34fc6c20e369692129f2d3eb1e0e14aaf0fac70c3838af31d4b1b7f9071071bca298e979694531e67132862748f31c57aae6717061c5cc7528a7b1df20dec38391720c24e0e6f29d671b6f8832666f14d4686f2ad5b40a247188d47a5c5b95e478e34b8b723cdf41956a50df418df55acc1be831551f5866f8dc1def01)
(br 85
(k 7 12 0x44c6ac644a60689cdc6aa3af712f6393e3e4e157891abdde1039bb1c51a36ef1aa8ebdcdf2524608d57c55de4ddfe46c8d8af1fe4f1340d6e7ba647b825f2d2fc9c59a471b11f0311d23632f75b8474d5a7881a6c654308d356323565b31639311ac811314663a8911239a348f57c5c46896bfe3a12c5f1c22963a7cc047c94aff8d894a632b4051d8b866ca51d23632df)
(br 140
(k 8 12 0x18e59a140fef7619295b9d4811861ef1730c7ea2d6ea511b40d6e11f1763b5419a1eec37e9d6528e92911d25ef347c945798e534a312da69ccb09c6639ed1f1723a246ef45dfa8b22e1fb297bb0d4a266ef1e62cd03170755463a0eb3330c3596647c5e5b0b18f036aa5c31caf23e2e3dcff61845ca7719fe29cdf47c049108f18e7fce642519a8ef3dc47a63370c329d1798bfc20731539513fd036f9514c62ec78e88b9e645c3fdfa69989841fea7908c345ca714e61bfe62510ff5398631863a0e2e29caf79a05aa8d)
(k 9 16 0xf324e77c5490859a04c7a69aa18f0114b4bd33217c8c314e6fb1c61b563a53cdf30cb3948f94749dcfd271326aacc1f54ec779c1c978df20249d375b8a51d48d202799f58f2f70846b1c70a02df9a86fb0c489c249e0f2f9493707194b7c1f49637d1ac78ec4c5986f638584c2af778750a34d262f93547798ee19288344c7b92f7785f4be4eb312f8987d398751ca7d59abd322527d2524a4caf725e1f5614c67f0761c2c4c9aa294993565215e898d5598799870723b1324e63c2cfb494087116e5791347a0452859cbd324091a6abcec229a94a3a5351e59a0447966d5a88f31ab1d908858e3216c7a6a9463c7431c6f95a3a79b566223d1d3944fcfa31d1e47567131710df61d6cfa47966fd70c5c3a9c23bd1771830e527529434b853a262716a85299b2914ae32422be62d5242225c224f0742d0398a74a244c9487d4cc2c8188992985a664eb709d356ba274e5a786a89f4ec0d87070e13e93a6a927a791599bbc3a8fa4a51d40881ca51d0eae14eb7eaa06f81c1c4a51d4089cbf51d70b7c30eaa22e85a2661cfd27a18a5385273591d3e449d039b93d71b847ea2e3864a39481b8587293eadc409c280893ca51d8983e932ef1293e9332785abc1d5c230c75949326a89493f6a99caf40accca1f27d21697880a666a8e86fc4d0b70a74838b344dbe59c72b0e2f2910b77a2ee324e265de8b92783b565a0675390314f1b4fc1c8e88ba06421fc670ca4ea5dc2df23620e899e67f9389090b98c9c394fa972368ba791b20298c0c29e07076190325c6a9bcef8badc9898644dbe38501485318b88bcc52a484e14053153838e034d47438d32f93eabd1b23))))))
(br 82
(br 85
(k 9 14 0x7e89989b3c33e4eef07ea151e49d1923a93a2efd67893a368777bdc23a80d05ee539273f4ce29c50481939fa7099d3a22afb23af746c23c7e99e831748b7c04cacd2313678404d6ef8d8849ca910ee5391f2f0ce10691989093b4b247b3e060e68914e81097a56ef14e76a3e3216645d06ef136598d611d1719d06cf2068fa0a1444833b3d0645d2f599032324265e8da2e8196d1e917b84ca3d2eb70a0c0dda8494e226e57d87294e8d8b8f316f17077a18a69b6324049196c2446448b843c8e1488fcd62446d1e6819e662a79788c9fa4523440493bcc46a44d629693bcd0398a9c4b63222739455214696311af393bedfe46c4a86315d134312a384fd44cc44691b7094324a8ec0d365922a90922fb6fb1c11b21385e625c8d808f328c0d6862c8d63f5f6454087684d4ea05323847685b18c67a19393586b1199c99df68126219df635a452a1de4e4d548bb43a902df0da2ef2f3e5023aa651e0ed3b9648f2128b9be245f624491c0682fd0fb3c8d61e7271db153b8ff3cc80c6cfb39b843b8d64045053a76964769fa5053b3139adc3c879c9c4cdf71516cee1e6fb39a3512af)
(br 125
(k 8 14 0x4fa8c146872f8fd4649cc2d9e3f49790a48c64244cb0b47bdc97a0a20c97a46522466a2724ec8c93a2a83ca5fa49c4ec1c4a5231370b7c2353e08d83a7d463f427e9f7ec1d2e0fd4b9aa5f7bb0c7992e3ccf24bcf749cff4089139440ce42ce4e184196c2819c87cd05ca47858a094437e463ce4e89832ce616504f38b94112e93ca632810f337e524e92e5050b32a45fa4dc9bc8c3d93f271fe3fe4f192727f896d54524ca2c8594ace4e593c2c121a5832d2d4e7b79c5dc218e5126e255213e5fe455194858e61246858cf89a32811274091549dfe49d1563a7c27513296232e145e4e8a8c73fe724314cee9111e4e4c73b8e64569a3dc85a26c7439c2103613f54d8bb949789aa0ac793853c9dfe1ec735bca78bbcd1aaf)
(br 75
(br 91
(k 9 12 0x10108d4666261212619194bccfa1a0433d2f22c7bb0e86651168498648d2d978f324b2338dde2468b1cd9e5924e465ee0da40b5446662e39f8e32053e4fc1e9db2d10b9f9ef1977834a2c85a0485cdd9e8322a858c338cf38b848d8497c062645479c5c76c2c22e7f1332879917719848b226ed2c84252dab8c3a5c5c76bdc8ba6f038285349a91122ed113769fa40d1320a0240d1340a2c206a5c5d02c3044e5f0963917a588bb8d139f85922ee37b845d1c949ab3f4de06618ca3c45ac615c84b3ce3a58e15057119e81141718e342dde2059e69216679c26acbe7e20c32bcc10283a0a630b0e11cb419f95ee39384bd1780b544fcdccf8192140489b84a09497e901a694d22f41b08e315ccfb887bc1d1710633ce70bad90b48cc344e5e811e618679bf65230d1322ef39b82cd05611de8bdc4216ef398f75b719865a29663c5c899e6cf42483c8444c4fbce4a206172723a90a564198645dc6f726e4dd3e67c0e0a7d)
(k 8 14 0x45d054647091977ca48b8244ea6b1f617373548c9de2350510230a031920270c5c8b95f45e32ef9992d49c4e6c28092b4649ccdce12ccce167309d3551a354951ca809f44a5373564e4a92724f373e90e164746ac044e9aa4090ddf230993b6c24dd9e4a4cf8c8a0cddfa26a22cb3371ca809236146c4c2362e385234153a3f4779c32d4147ec66521177e9df230c253c65aaf32128c88d89895262a08b2729f616257094143f682184a78e90546c65ee3cd1524f09095d5d3792a130b0d72306b309171977b8c50d374bdee26e4a65ef78c84aa044a5be4720e4c49d161a1a05bf2311e7bc65fa3dd07226465ee839444e50189a0e405ef0527e233016a88127446602d5579be25a810f65947c5d1a4fc859298c9194047597bdc2534783880cce261850182b7d36c3))
(k 9 14 0x51b3c8d92745d46ef07eca59e47a1227291215daf711b7f9eec30ed8d89f23e0622e76bbc8f7b8408ef7191f091eeed4888ac6d0308f81a36f745adc81841bbc8f7b87bb8ced29d2223ced638f740c89a073f4583cdaaed08b0e645cc4c240a5498a7250e2e76a244cce31fef398a9c798815393914b8b97c39adc99b8c45e9699bccc28f5788b2bc5794e23c8b0e6a6abca2ff1c67f94b57bdc538a34794b57c5d860cf8bc0c46d15778814050367a2c46d6e0a78da07074f87720e7e93a9f6fb0c0d440a5438cee89a1830a543ba3671a266228c71a1c7b1aa356827086740a548ba7222f1b38e2a1aa5310b6abb64e44dbe772c8a0a42511c66a98449e26859fa8114b6ac04faaf91a34405fe6f8ff37d3e404358fa4a98c299da21ca3a6e8b8c8fa4ac6fa4e9f3cd2a470892568635b855e27c13b4b8088cc05ee505213864eaf1ee14129ec29d93b3c2751b70b7d661c6f71da9d22c1ee614787d4fb1c7f881bfd1e090cde06ff4f830c743fe429f20e89a2e8dc05bec30890c240a56861da8111340b7c339e6b0895a68f73fc3b61689b1cf39c9851e1024fcb43d3eabd1a41c3864ecf10b478ed67bdc46dc2df08d20e9b6fb0c8d8cf23dee206cf45add0705))))
(br 78
(br 85
(k 9 17 0x25e93c247fc741bf333ccd60d6af37e862bdf7170f74bd2784871bde1a4250d7d8ef37c79abe2e1f6a0c9c6fc747b9df0d14157c4c1e68eabce25060317b4a5c3bc7f29e364bdee8191d1f68b8e17fc9c76893c251b45daa7093c769f647525a0c0c7e9037691b70b7d8e2448d2644f1aa46932730f243b7d5e25e5064f0912b29dee7dc344fa5e475bf0316e77879abce3174b8e13b413ed5a0c247e9e31b1ee779da40c40e5e7ebdcff538e10dafd6fc747d86315e8da0c5d13310694c90d5391310153c0e5e7786a90944dda1ab134c8a30d63f90c3a91a448a2537dc9c76bbc768871c4299dd1a1ac776ac5c10cce31882ce49f474d6df57c8c076964e713939ee244398ee9929e062570925699c3408d389131d6fbfc988812568e9c61a1c4631de871726a7689723aa09ce661d48d3b49993c4c48d0d0b29ac4e724fbed5ecf0899a54e97a2e09939a2f276785bc6c84c9dde49cb72128d834c151d93a5e7f1175b9fa1cd092664ecf23aef7b8e12464d42c903294164f091ee97a563364607f27ceb29414e193c343bc82c9cfd7bc74415013f83999dc220a7f7b83f923355391d08194c2453c164f1b12e1a51d1fb4133c5dbeb3)
(br 89
(k 9 14 0x61b5445d864fb846f93d618e123afd3e87f2268bb854e8115e4bd0b77879a024f9f56e45c97c4c93c2dc29910b3f5013a90737cef4f872a4e695b8ef07d2dadd322dc8596e7e9bf2b29c49d6e45c25a2edf7ed05021a453a044191341c752da6452cfa1fd86b770c8c48541938a0c9d9e6f8af33c9f4061612595a02f7202df092bce424949f0b6f3a0c9cfe41c6793f2711746e02df70893c1c2064ecf07d678fef720e8b881939172732770b7d0615ef749c938c37b92344dbe7f0c37b83ea7e4eb7040932af8b82653f278391313347683176fb852f051da6a89cc2d3210b4cca485bb427d2e8bb546f9fa23ccf27c4cabe161be7ba4f05354ff412887ba2f3513e2bc9f4cc9e4237c9793ea0a162bc0e67713e16f721a89b7e6a990f73fa16ed488df41c106df21a83a7e5237c2aa7e0a6ac9c3dd274349cc1d1794bf44f99e4e55f0b4084fc34195330b15f171211e649c9cfe484b09e7274fc1c57b3c1473a93f278687ecd4194eb3989b7dc2fb13227c539f68113e995782664f0b67829e0a435c31b02c9fe52828978e891475c3136f8d523b0109970a3b0d1330b7786790246d6f1d11d409330b1be61861c6e6a1be9314192a049993899859275bc15eef1)
(br 91
(k 9 16 0x1e6898c34fc1c29d0238b3c1ac4c50d93a9cc33f8ef226336033f458939dc1dca7170e2c35789913143b3d1730e07231139fa061a49fa069396c42d179fa4e6b4c8692aabe95f292aad5849552346527e8b2069f917729ed8619e6930c13c85a129f405326b4487799e8b25ec34d813e858f7273889f4c8a7a13550cf4140ca44849399f41349031d242a092140e7a1d49f93b54799ca434ea49d033f5418eb84fa0e14764e679f4809e61d4f327cfa9923a44d16474f38b879ca4d58490127cf34c8f344dda404e113e8d1aa70cf586719684c9ac7ba4e7d1274491749ce249e46af0819f64e9f25a7ba3c0e6799c5da40d160ea71384959e6813eb3e0a9722611f1d81a1611f0344d0b3d84761af725f1b1ee4cc2c948717093246c0e62045d0e3ae12643dd868d4489f0913f93ea70d5318c33a89f4053240d1370cbc4c90143516ef9184d5230b1164c94f036783865e67c0c32889cbe0240d3e9921626275355018190b23b2f7bb0d2ef1)
(k 9 16 0x81a7c9191b3de0f051fe0a25b4f91772bec476064c6364d501475eef10fe4765e1c32f838991a48d3f4809cae18ba5c8b90b3be724c50d2263861a9905998a2686bb489a1aa7939310b3134042cc5d9a2861dcb3131c30d6f88d385011c23ccf32710270b7c2c27527cf33cb3e0a244e11c27b1d4938918590b1e71770a644c8ea2247158cf6246df147274f8cd49c4c9c440bf4204ae29cf6e1799e41c498a2616908871ec4d672cf8993729c3b8e2532168287b388f31c2829324314cee244f353c9ca09059cb7e464841ce433550531089a08732b6cd908cd98bce2e8d7d86f9f63e8d69f13287102a70a740a6c4752f868993ee1642c2d9f7139f94f264a719a4d4eafb226df21686bbe467b01be598e8fb9aa1d1a828fb1befd709054d49f4ca241353aa3adf8686fc75fe7d8753ec3ba6616cf7887792f10238c9de709434234d595a3a3851d11a7ecad862648d3847d4c5e7171024c83aa64e6719370e13a91a8f61c2c234e24c881264389022ca367e2643ce828167c4c4752f8691d3549930e1689bc43890b7b89998630e8671266e18b84cb84899e671938711cc1d4e3133cd9f0508125233e5e75252e5898e539885b94389414693f70c5d864bc1c61227c7b82c9c0f6993887b70853cc51b1779bec1da8d205362343bcfa1e280a34e13ba647d92a264ee3bcfd3ea04206c27089918681236e22052a0eacf4aca7979c4b60e29f202728ef4fa64d60ee8d1029b085a8f7156d2f3a8d52059a713dc8d2eaf))))
(k 9 17 0xf7829e30127c8309fa5e0e28c93a4278a7e0eb0d42e5a9777acc243132430d9392d3dc262f39690146c5c86bbc2464e262389d65b0b4b83ba031b21286bdc4c4da1d491898752461b271273691a918798ea712352f1755846c04ff2024bbdc4f9232cde7278283aa4f1320212f2d3ac2de2af0a19c43b54185a2f31272798d545cf3a09022168bb5663230e33e418675959e6d538927435171439c8c395c2d131131fb17b38672825ba192b86c8d02970434ff7c9c4ea504f94088ba828d2827ca05e6fb14146889ca50242daaf1578ed1f6f912ed51ee355f6610d57e9de49cf23f50b3be824a4d51ee939fc24f0945de642e72ef9692d1393565b5110679d05f68110b779ee216ef6abc5663b4f9354468d23ddaaf11da25daa256df7c9c491a1a899418b9f259a05563ed0d45d131177691a12d38c5dab3125276c548986f9c4539be8d8dbe43b49f1aaa74688b2069f29de210b969ee7d45c419e689bb52e1eea724e7bbb44c5aa538f747c5d56b703bcb796a2e6f8b725b1737d02971de7bbc43ddbeab948ef1157da36df7c8408f71234be2a85a2eef25247ade5a8ca5c7bbec7baaddab348882a5a416724b493c150225c7b896cae2eab3ee62131958773d91249d2f4bc2d130f63bc714bc35e2216971157faac939ff051fe46d2349e16f14f9153bc354e34b884c8c38c543fcc55648e0a0ee3faacff7dc9c23cd54b8989c5561c490a828d7dc5de6af085c9d0d09f2047ba4440bccfa434e32d4b92724e711e68b91b1fcf327e0f211ef418290312e41455531505e7091e72d3f8f357c9c488af79c5cf75589722685a448187f25e168310642c2373185cd50d489c489a162bc8dbde0a8978add32cd)))))))
(br 89
(br 100
(br 131
(br 106
(k 8 12 0x15248d4e27a851cd3f1b1314a8b11df414288f54bac4c92a54839a548525aa94784aa1d4ed31121a693c7d324a81b65aa913284b4c4c962fd47891bf53ebb093c34fa3bd361258da4e7d4f95245cfb1f6832ba96c941f67a1f64e12d759a74130bbc8da13015291b4b440686a89a70924a8b8b12065a495178dcf4fb1414090d2472d58c9d2a236952373b0549be364944ac6da68710e2c437a052a44c9d4e7f1de1b4939f5a64c4755494129c979e496a4a849d4855881864acde53cf502256859bca758cb44bd364bda7091413794e848a72c3094092d29c6f58c9d2a97)
(br 134
(k 8 13 0x1d426c70a9cef478a4a52ef11e4fcedfa7d0fe4d8fb45dfa41917778fd53b3413677a3ca31d494a621fcefa49741d652fd668732ec77a3c7787f53bf4fab114614ea340ad427d2270893cec7529cef29870a5c679de049709f54f271def797a649c8ef4c83f933492367b8678fe7b29e4e1f2a742424ad5a761408699f73914e4b51b8b94b7d975221ee8f0e67ba4e7f0fabb25a975888b92f4b34c8a8e6456771b0fb29cba4cc9dc295)
(br 141
(k 9 15 0x1868325a9ec140f67cdc54a4c83dcf74d4b43dcf52aef12aa48855a84492d4aa127b13b45e3a204b1a6892c8d179ea15de7f09e1324aa8cde1331f12a5a895519bd521bdfa1324a9bda6224912c4549767b265de1274a923439ec4aa8cfea712208792a943cad49551829d6a125af90991c9d2a6713d4aa143856a19b0b3852aa30954292721d6a7f4085a94a429645a90a4ca0c2c4fe42c4cc05253be462c499419f4af896a467f93925264cd8584ccb43dd353d7792570a54e69f0f945dde699c245ca72627b925709f5523f4a9384a7a8ed31fa69a9d0127aa9917a1a96ef299291f2ef0f9b09174a5620da3ec14f980aa424501829f2d314a24aa93eb870e22e829051c277d2cd39e8d32a65a7ea9477a7a4a5fa85252122a7778a754b34549fa9889f1ca7396839aa4ef384d39e9f6e2112134c2a514a2c4c31714b090411f2654ed4aa70e552925548ef29c54c95627d3f925424a71f4a98733eaa4a9bbc92986e120a1f5f2d32a677b3480986488a95892545d4672cb41632d94858aa4ef3862e544a924ad30e6e182cf52a8f)
(br 148
(k 9 14 0x49c1654a3acb41650afd10a29d22cd13e265093f47793f275d88f759f42467dc9d3e0fb514b47b94153da64d478f714a42b4c204851f70f27678eb0a947b4e4a3dd27256d3538bb246f714347bac49c8591b4dde5319e26c67c9d2529d4624a77a7c859de54a3dd62a2549f47511e3ee4e3eea28533447bbc7da9dee2047514e910eaa92d4619224d8b28525a3bdee24a96cf67e133133bc3f5022e932a7939f52e0731b51ea509147a15a72f0ca3a92540922495521e49294e815a84552d2e9fb490fd32aa4308ef70875a3c826d5285491e911f6548fb1eea9a4a0440952474cd3f47baa692650cd409650a09b5889b549492a52267162852129f909758a9525ee8f3e9fc3acf70812490b270a70af2734d223dc3dc9dc26d1c2699ee7595f2d6a9a874116b230fe4fbee4e5da6842a4b3f272f71367788169c242056a13ea0a04b142891384db279e826d471516a29d463fc9c3f9a633d46731273be824789b51a5c10b8b83fced4f612ea44248bb25c53a2e7f2eac65a14e8ba4416a84c9e464943dd273fad4c3afa059a95)
(k 8 13 0x4a8facf0fd12b274f9634249299b2710993bf59ea324e496164951d77bac48d1d7791529a3ec9d9ed321214643b3c7e99a9f91a3e3bc9f8ebdc7ba7284a4e424fb8aa4a3ec75c94ba23b394944a9756a3bc5927e95055929f610e95849350a4249fc959a404ef10b257e9fc53870c54fd14f3f928cd3f6124e41fe5e85c5461c745494152cfe85c95d6384406964181fe975153c75ee14f2f1371f0fe4292a254ba4bdfa12a54c04e13ec942a4fa2827d29d4b1d6990921642dd642d415d92f69cb4296ef84877c26622a47f07f979862a562859ce5b171ee26cd38486d336721fc54c0469a9c53d5269a565b1f1624b4a96690a4b50918430bacd3528bb152eb0c270b4cfa42497a7e25ca99dcb475a042ee5ab127ee14ac96c28f)))))
(br 123
(br 126
(k 9 14 0x10d46d192faa29109123d0d123197d986236e14c9d44bcef1de754b87dc9c974f9093d917252a68eb091c23a94f4b4788ba174b041a062e84d048db848dc053221a911295361a0bf0d3f8e68f5884cc6c4c8994bca48594d8b9174be3220d4b8ea3d527d05929cef97830e2e85d847d10649c51aa62e413f89127e43aa4489627b106a38c88312995c742c90b26ab1b0c5c998a74ce522a6ef404a7978592a454ac62f194788099c8e8a98ba3d564d53d0fa2c29130932ef23258aa2a714b186a99692f9ec0636a50c211b4c97cef4088e88f9791d09b298594f8d87f33c3aa3e2f490ab3f8ab6791e8304bc5c4bc9a7323a659492f4750b2c6a2ac3174791710f4f8d97c3e9332663649d2f848558fe479295152f2f4762eef4888dcd455c7445ec3291f56248c439571d1571710e4ca2f1b80a143d91e9c92345e024aca71533348c3bca7949572f0fb9a92914f7197c34999234bd4f1b2827dc2c19c32dc485a494d8c8aba8951858872048f11eaba0c5d2222e8dcd50d093bbc8fa190913e5f29e5624ca725c53a3e9f290ea42857106731068f3ec6562cd)
(k 8 12 0xa9131549c22a47d15242cf603170a59b52d1f5de11e4d1027d69c24ae83e8731a68f3ad265b0b0fb52e620be912be13e97318589177c34294812162e214d3849273850b2a3191c28cc04ba2d480a94848a980a565a8e869873408d348a561a2548523b0512a3aa3b0b06914e4c97ce31d52b0d9ca8c2c49ea544054a618b8a93bd0145c45cfe709de5b20a8587f2a62e833e9351ca3099b1910e57bbca95384bc8f4ac5c1e25f3da9c2249510653a064e5493d4743fc35e2b55191d0955a84fd24957888f1fc4f9f5230527a8e877c762f0142949262ef042cfb494889ea55e25244fa55c305061a5ea99684f95ee115e42bbe7b010a72bc2fa7e4e23e164c485a6af177c35331b))
(br 119
(br 106
(k 8 14 0x4045495d4b54a28e8f11242a4e9f15e69a1c979998442d4112942ccd2a4cd5244c4ac6d0e11349aa49593886c9c2535799c2d2e6f1a6578eb1a733086a54de418f169d5cce226d34391944c58c364e42d2e7d1018da1a5062685896c2d134368e12d69c4c78a0269c6d0e1a657c4d0d9392742d2e99087698254a943c6c4489586c9cfe0fa93c642247d93c352e2941fa7b1b4811f62686a655ea706746c8f39896a168f75839a7a9529c30bac2c52b273f8fd07321c7d99a4e672969990126693bc6ae4ccfda09e43a9323c4814acb52e204a510d3289723c87269273ea655f17)
(br 126
(k 8 13 0x579a625278a1a7d2652e4a4f143478a94cd53c8c23ad3439230f14caec3c54ad3538b15052f084a065ea0a1a789f4559e2854bc4c15c8952922535291a73b4f9714bd32264910fa4f87f3dcf43f922264525e2a5699850e14f94a44a9252162a93c64697cf42a56261092cd5e21fc9daecd330a942766748b354f1b1412c28caa5024b53548c40957411293ec349493253c6c19d4e3cc19ecb290f7711e7413ec648cac24a4aba0c25221e47528281236a513e4ba1419e52409f5620ce3ec3424e4a4c92353c6de3270e6244fe2a2914b841956a514d545e2858e848d5e810674bb344252e850e6115e225cbb42a643f820ccef15d95ea5a08a71222947d2164e7f11ebb0792e96142a5d6317)
(k 9 16 0x808d384a7c4f4a69569f84c9c256ae48c5c8e9f22461223a8bcf602871d6579a6548eb34d2a3349f84829d7629d2e95097378c2850f142c752d162cd16270929475e27d8985292b2d17657d1c55cfa97858af52c5292b2d216eb8b8611521cd2a6f0b14a9e23847d5499b2514d4299b090610858e8617cc064a1a685246128710e0daaf528a59765d23b2515284a1b4d3e831cecbb2bd9aa721a4750db491d14a48cb4585230d3083f9634b9ec5e368f1e296a2e2ac34d2af11f434c9755cb6264061219c9712b2d8592d4341f59f0908f33bac29e5a29c968fb2784b4c42556216849f65224e96a127d86a5e5e08729ea70125297836d8436cc61248c39cbd1780cf43da5e14f234be0245e172d1767888baec4fa1691b8a5e22ef14a9575ac36369911f80855cf42829794b3449e5e2ad3fa0840d055e2828ba3d772d89843848cb54f130f64ca2e4b53d254a68af9e9f54f018d857866a5a8f5dc4c5794f52d771712a4c90a16d4b296af25d022967f04fe82815a93242a5dc62147f55c9c5a92a3e88529e5ad2e7a66c6e12f3)))
(br 103
(k 8 13 0x45d2abb226859e23c50a3c50b44d2ad31a6504e1899278b86999d1708196c9e1608f0b08f130859f4e61f5024c4e186abc07323e5a67858455279ea5a670fa47a9e26d397a648f91f9c91f929392729299cad8b523e959ca4b2d9390123270dcca78fe47d2ca2a52151a59fce149de3258ba8c1254cabcd30e65799eae19d25078a64cf5b0fb4f938a71022451ed3047a9da73f0811ce5e428733d90d1414ca04ab33c9e2623289a1c0cf411ed5ea7157102a7578a769cbdf60ce912642152219d4a7f0830ad915063791f414caec286f148839c2d413c532af081488732048f0f2f1428610fe17cf24286541ca45051217d2520ccaf152a8e2efd0fd91a5e55e3e2643f4ca9119a4656a815791347c8fa3d7642489a127d33429f0946522fd07d4892a5712a126b52655e0a782dbc5a92b2d51a064ef3)
(br 139
(k 8 15 0x952ec0a7d2e7b513f9531b1865da361c29797a6427a692c458cbb273f90949d2e23c7191f415dbcc0a5cbd025d264a5a668f4b9762c4fe0ab97a44488fab166820e367f2ed4afd0939fa992a57625424e814a98c448fafd102a94b93f2ec4a8fd44c6c0fab110e814a93f46d5144c9cfed50ca549324499a3848923a97a056a0f26f12d8c92f7087f93a052aa30733e8a725c5492e75488e12451b10e1952244bc54a102b5224488e14b9740ba815ad05e63f41ccfaa924a0ef2f24a7ec74b60e13c67efd7da951e12544ad48e91e534328eafd48912a551892c9ce13f41f5527083eaa4e18d8f11f5fac324a2364064a7da2c2c43526434fa5752d2630d85891505017e83e9cd5246cb570cbd320be8123c47a94918da869413c5017e8fd282989e3273ea65aaaf)
(k 9 15 0xa0c4cfb0de898e13c5f67b14e4343a995f6216751f6899ecfa910917d8e18d8524ce9abede2a50890fd78bed4a14e815aa8c3f6128a83ebf429ede4982aa04fb2f868f1094a467d4084d1f5e27b07da2d040fd4b69284dc4a2a5a5ad85024a6832f8991b0fa2262f9f68afd2b6989133a83861a65294a490d98a827d2fcbc968fb2585a641347d488a52a43edfa912823e9fa993285296a932249914e918d85d2a4a09134265e993341947d92884a0a932f8979f293898890c67d53ad502f32261a7134387524a53a0552263090988eb5b268989e35b2fa4b0b12db0881a09e3134cb5469a021f44bcaed1da61848d9e28aa24fe54a964a2127da023c64aa50874488940ad5460fa8f24423e4a7da9451936b57987f18c89b4c871024790ea96a8f1354a9a166aa825065f1312f268fb250fb010a92d878c94d5918d544d011123ec95a7470d52690d328f1435120d586a8313494fb2711528313405e626c80b865e15d789f64a1e29b2ba1e68a96c2c85a27270dad36a9dc435aa26a54b5626356021524d1f64a874c87f0faa914a4ab4c549354bda71b0a93ea5e385764d44d65aa98d8a51e27d46c1f6272f69a6420a97d15292e8f166a8c24e995789907d4cabda6264955487b19c66a8c54b4df6d5115578d55d8952827d54c828b17dca4ab1f6d5938354de2a3052ac9c2547da6c642460a809fc3e86d1f4a79be5aa98dbcd4f1f))))))
(br 102
(br 88
(k 9 17 0x93adccf1fa146b71293e92932a9e3627ea31d621636a751daaef0c6257297e839a7d6e3f51f46d1ef71e66a9ee494a3152a6a4a8f21610689bb4a73f9748b9069294ed583891204b09aa7509d4be26929298b964619da928914acf3494d58b9956e3cd1524b071e6356571744dbe424f71097b9de6722e92a124f52721241242939950b0709d778ef8bbcc3cdde194a73bc6f2ed2783b5414e92cb5098393f77a8c2050d3546f8b93f3dd861aa750828584adc428911aa75214be1cc6aa14811e49a0f3292049d2c84b52125b2989adc79bbc19e0e89aa4cadf9185b9177e87ba267323dbe910ed5b87ba45be6a994779612523dd1747d356e3bcf709497c8f95c5dfa3bd176a877a268f22729355be750f7479c637c49ccf17425aa0cf21434ca858ca5c1fa918b99e46c53bf5ee12e53a4f150ea29d1942927464750be939274dbcccb091ee23cf3232918bbf5beab13b41885127978fe41c344d9527ea3c49d2579906d54b849cff0720e7ea454e678194fe42892cbd1f0710621b35505224951945d1efd7b83caac9d232d50ab246d52fa26750ab8c8798aa444d9fa0fed5939253f5278a88f2741fe4ed525e26f36fbec8b85dbbe2629cf70915393eef8d88d9ee852169f14d8ba456e47c85bbd176a885b3c8ca260fa9f26aa78dbbc42851d8d2224c915dc5dfaf1)
(br 90
(k 8 14 0x14e1ede66fa2453a14a219ea33cc54c1c46e724f9e6df34c84117679a546f111f33cef5182564ecf3bde64c41cd0b211de42cef4fc6e0e4851524227e53074341852a3bd264fc6dbef91be1e683a36614a8df46d121846fa372142bb44f84a5eecf2524e4ce7f0fe9708585882c9496a54fe77a7e0e24a20b279cabc2561612983a565620f0b41b3c838cf0832567294c1e160854e52b294164e9f01669b554f90710e41d2767be672ef518fb44cef49c97067c1ddaa0a544b95149d2b2b03199d2a5194129af97790554a0c4949583894c1d0593915505de9f6f88babc89b7c4164a25cbe89d442f9062bc97899415852a12e3f95f614244ac1c4bc4df22bc41a8c9724a9f82c9c0f7051293392f136faa425e269093f2bd538aa128d92144d091be47d2357891a976193c549390f1b7cbbde681)
(br 72
(k 8 15 0x41c8cbf4b71fa8120e799fa5b879d045b9e72d40c5ca713e27e7bbbca34089f8cb7d2e236fd1fb1778867bf47badca7119868f7149a0c5d197eb7d572920e5b94e4550d6f875adc8a8a78db7d5614693c1c4d49b49e1a26e2adf7dbe43ddbe216b78d8799be673dc8b9e628c8f8390725eef42c949df1744d6f2d4652e25b073ddf622e7badcdf55bb40a947bdca78d9e61fc4bc5c2a506ed152246f7a4bec4291e3293ea783889c9cf727e93a367ba0c52ca246cf71d67baacbaa723e899d642d1f7ba36ed0a7a7e97859271e255d3683175b86911e40891a66939d55620cab8dd3447d567c8f626af749cfe246f749d1b5b97417fb1aae4e20c466668ba46972469986745e4eab7b855ade368510d8c93f898869024ea0c8caae4e0ca39902670e640bdc9d12729deeab918a914eb724eab8dce5bf05)
(br 84
(k 8 13 0xb737ced0a7779bed51216f94613af95b8b71d5216a83b4df95a2b550ce7c9aa654084850183be4405f23ccdf28dda81081858750ca93a060ed5968ed11785b5632970d58b880c5ced7b840bf5016faac28c3dd030711757bcdda226f324293c1cdf7c917032a065a93c1c91a261444b9d632df6abeca68df6a87bbec898cadf9c841b541ed1325a880f6819f8a78db7c37d0653c1c8d9c608f83d4d032524e83a2e3cc7523e83a0dbe20d4ed5908b72371711e24aeb0faa337861d152f0708f4188f55bdc20d264793a117379ed021b47555b7e0305)
(k 9 15 0xed1567dbe44b8df7d956d50df3ddda37daa3ccdf3b4226f36fb55f66115637c3cc8c6f8ab8bc65ab011fa42546429aa214df24ed53c82b99c8b9def322ed528cdfa093d283271ee1db3d77a3cdf1da8b9be3b52977a8c84a164f52783885cacf38bb565a11e7ebdc49e5a49e82df55825c7f9692d6fb546a851bb46fb565b512167e893a171f9c8df41893b7de7417da048d867c2d177e88127d0b07f53c7c29e3620e268590b80bbc5787f1468dbbc40abe025dc5daaf103b60e9f798a0945016f9214056e0eedf24eb740840c1d0b25679c5daa1def326a77b7c405f2b722e24e9a94662909173be02d50b741cd5938d52dcdf95893bccb737e8281918f322ed50a73fa828094140adca08f9213414091f35602df55833de649e0e21a816fbe445de683bb48b92783849d3584a26510a0c9e2650449e82f384a05bed57d893adc28b2741b7c8f8894948393bcc6789f33e4a2732727d4e41c79b3c41e4e9f12eb744c845b9be37de635491b7d071be83a6c67a2e6f90745cdeb7a48939aaaf0504df2779b3c4b8deb70f33d84b86f93bce82df8985910b49cde42e829f19e57dbe8396e07db09ecb0d064ef316ea1a1693cae4a3dc67855505bf2741a0437e3e8b9173dc47e82dfa19073dc898ab8fb7d3645d07858df2369f9bc4fcde6fa056f018290b0d20a74fc9e36203175183dd8637d049c8c327e4a5109f92a056f0515e4f882a04a72de3e4a50142dde2bc206ba5464a988812de83018bb55e29d)))))
(br 103
(br 90
(k 9 15 0x52cbb04e9460a25428a75f21069d2729527d032712a4e4a5a0b614e92513b2752deee10e141828be4e172939272e14ab4c27d0227ca55d84aa05ee12b40a54a569a14225da5290d7c89d0f9839e452a26423b43e6161ef0b25b2734e0f2911934dda7cc34c2095bdcd3050d2859eea5788399e47d1171cb073989f4e5e2951174a8fa42d073ca75c25340ce239f327779233dc4a85d41a4727838ef2530792a7c7b94e22a93a52951a670a9e0e49d171e2f714a94c1e4b2b041878c7cef33d5c4b52a19d2d41c9e1628648c6f93a74918a0a469d9399c7694a166532d1294190d33b4e0f3940a8c528a24644b54b7c94b27309073bc3d9051a43fa9643274e91920eef12f8cabc1752a5293a4a44fc14f907d7c87d829ec4154b7c9755e20f290fa22a7da5a5af90b24b52a494fb0551c9d02f31f245e4a41e7628aa5ac7173dcbe13aa5206261ef0d10239a770712b2f8e69dc5c4e4f340c4ea2274ab434f113a214899088e89f7b9a5e30507312a552969d83be4106f182a26184ab274475eef13fa94898833cc9f9489cc1df204ed047b89ce492a7c44cf62768252c9ca4a5553bce0a81939053b453889a0c53bcd263cc7b9e6ed4a8f324af74fa06321ee83cad2700fb3f92a77197d92583a042acf23c4fa20c465f683a7d0293041c9d3983a2e1033989a7449cce1574d10255c965620f254f833c650744e729570b7c3ce124a441a760e13b41898f95361a25292a5a4953b4113a86cc4f18583e60e8320e9f107768814ea1a78a8c504f14fbdc45de2bb7790b22685c9422681226769cccf2f0f94089889a832ee523953b0769855a5e6fc4c9794592c2c4e9e2418f15dc5c729da48469ce50220d214ec1dc299)
(br 78
(k 9 16 0x113978b1385413bc8ec5dfa1cca0a3b175bc9c9284ae4b095b9177ebdc918b192a1a0ae912c52d11d7ed062edf1ee2267bce56e1062ad6e819289114f2104e52a41d04de0a9ce4de81928813849153c9c929daf7838af0511392168281378510de819281bd02a353c9de61e69c9bc8324e107279ca4a544799bc833d841c9d4e20d1747c3ccde55907271e65590725a0a045b8839391349cf92ae729111d2e9230df139cb85bf050e13f47ebcd5e12a4e616485c3070752153991a2efd09acc4b18e6a5a7341288fd4088528e7358c95ee44c44d2244d633523e1023cd63090eb0792a269b083106f729e461064ac8e0e8683ccbc52903412c626fd0b183a3e25f2d28f3386841a9d3989b85befb21642d175b857a4e156537bc164a49c5b96753e4f0b25215f5b256824d6921b4399663b177e93348d0d09abf5229592b50c55c963b176fbc42570d7ba163dd0b2665e4147b90b4c944348faf1929254343e93292c2c9087b938a70b2709be73135b853d255b89cd3c737bc2c4e56f137e895944474a223a511068109534912e1a09bc829c27ca3a1ca492148ebf6825064a7d0f9384ea244488eb393d90afb1053851da590a204699c86f93a9c1ce5e2465225f2170839a4490a4ae5a0839c84959cb277ca660ed3)
(br 88
(k 8 11 0x3e87da6a8c4797608f7b9f5472524ef327e2ee2e102a3102a50ce959383e92b277bbf408392a3cfd08f7ea44839078692345d557ea15ee25a454f28c9f44d913709fb530913e8fd42ca5befb0f74284a844ce74142c9c4a8fb24b4142bddfa3f48b848c5dfa856faac45d2221af74283fbee4a0489f632fb6f851c9c4fd196fbec0fb4f93c2c5b94620caba187d2163a1224c94f4ed067d08f19e76955dc5dfaf1)
(k 9 14 0x1173dcf31eeb70e68f09fa4e7ba04fa76a8c41d4613f277992d20dbe0faf71133f9c2df4788494ef323adf1025385bbddda127909227f6fa0e5305139264929063f5228f08f41a15ee3844fa72fd1fa464fd94bcd5e1226513641d1544dfa48d1f2430744dc3530913f93641dc2455077eca5befb21642d462569cc2d6e485151066d1f60e464839df237e84be131f24afb04a9ce32f71254e4e70b0e685891a0a0a29e3b071259792f7da3e25a32cbe0e1a43f5229cd044b672729232f89913394899fb3985d851e1090e647c4e5e85a6449e164e4857ba8c8489cd044b5232f476265352525a9985adc2e9411e493cf4da2ec1856e9196a3b0712f7d91d7b93f3dc7b8655bd3e162445da732350e0efd94b4c25a12d97a451d8badc8e8e15062677941475093fbf64e117a0a14991238088f4be328e823e97018bbf442517405120b1c062f414150a42439a4ea5c5d22b77b829c5052d9799e269908524e9189adc2154e475de7bbf5a64547ec2449c95c950184895c063af70fd2de8217482a82b705f15e82fd489414ac3c9131d212135424bf417ea44454fda0c04ff176faac0be997b917404474a089b4d63b2b23a857b9a68f1017b9014762ea3928f714b50e3b17040d3499419a70b5b89b2dc93a47053ec406ca2026da09434949da867f286b78ec5dbe23ad323b27232fb1a65ba4f0b13b4895b2ac9515ca58b619d06bb0834a94b9a8af91c06824061610a7905da185b20e9e52e32911515066a898ec5dfaf1))))
(br 93
(k 9 16 0x42c96c5c3f65b0710d90a17052166f86f95efd8bbc490a161b47d49c3ea9e3e23ea725a90a3e0ed30ed779be6a8990908e3809c27d4c9aaa71326aabc45e02489c21f476a0c8f195321266d6ab7e0a4944150b3e91b53a647e88d9fa709f4af4cc5c252858e15362e7d4cbbc2364a62623ea782898b862e7d4cb7c0899ec4d4e2648712aaf8b88fc142654f13133176fb55e210b237274c843c9daaaf1e23b636ef1aa0da3ea651e1aa539323ea3d0f0769aa446dde1e68da9c70a36264a749de6af13e8dc1c3f858cff070fe2bc9d06254939fc96b84244fe49d521fced70a0e36df8288710e9929c1127f6a870c942dbf4184794a932d557c5c8b91b538a5c5d4610689a9c1fe9641c5dfaef11d4ed058f8418ee53c16361dc779fa1f5c2a7898930f6af25a2d9133c9fc4492277151b48a33f8ee838bb7de246c24b414389585b543383da65aa0834c912d553c7c7883d9f21a4f953a6636089265e24754f1b7ebbc474f913242ca48f843984fed553c1da6a51467e91e0d53f9fa11e9512ad596c1c255faef4b845cfa4c83ea642770d3ec5e3646c52892a768f3ec5dfaef09524a96a3a7d8b83e9514ac5dfadf78ac446ce179828cfe52c6c52bce2e25c414ed1121852af94394a7f0fa4a90d4c929434733f899494266629585a7e0e46c70bcc38de63e490a6618636ed42a7c7990aa510a3c52e997782a5da8285f7cc6d0d3c489a2ee123683a323e50593842be5de70a7c184fe54913708549f3312a2549df211f24fb863622e9307f8ea25e2a51e24a51b4364e1f30d3c5de22ef104d3d9453b5071b70a65beb5)
(br 97
(br 111
(k 9 14 0x4a4d51fa20e1f6272908383b55522556227694a3b072ce83a3a4d4b143657171294ad1d1c3012190199c4d3a21495a54949aaa98c95b0654ac958ca75949aaa912ab122e839024ad622dc58894a2e5940bf6821949544c9aa0dc29d91a5c4a54a27d1d20d3a07f41a9420e366aaa64220c8e92346c37c4e7226a8fbdc7ba0f3941a75c220c11f3fa0e36a53544752546e0e1bc838f8448f3331ee2e9d80c1428a41a03177e84b889a5e3a855882252e41c5c8ec4c4152333a2e7ba148b9ee414e1226994b9f55216e80c6c27c838d943918a1c6e02f716f131fa23a3a0893f96e023f4b70cea90a8a24ee7f41c5d4a246f724a418b786a031b0809a4476ae7f4b83fc75015bc4c2671315b165fb259582c8599aa5e0223c7f41c5d3af114a45cae44d314e87ba95e24351723b134088fc149ec5c7890313a88a4c4c4960e4e6269d1ef0d23a7bbc536164670c283093339211326141c6c1328383894cb4ed47626812528e8f782bc55225c9f04bc5cf786c7505112434c212f1340bb63244c40c1c8393a46d2a4ccac37917a58f14d889a052e44d3b1d22683a2e226814b91b4a896a72814e91f4ca0c4852946c3c9032583a7dc2b5)
(k 9 14 0x2524e9624c896ac5cb0b085152d5758385f639472b856a993555e153055bc7c78880906f13f91b15278b55d60fea908554853d06809fd4a4ebc56e1628f1332f078c053258bf43f53220d52d512d05f9fb55524fc32c64f1588164fe97c7482a5b2b4053ab74b9053ecf1384a50814b8817888112640bc54a1c2fb0814e8faf154bf41413c5fa92a5c3c92e75959053c6029912a20299275e21fa810ea809017ea6419502194eaa94bb555f1709ea72e14e82254e6f5496a4845ba74a92d5d620a96ca494a5ab12d40eb29474ed065254ea41ac65a828a942c94bf490b85f69d102828fd7d9320953a9072d54b542c65a0814053a58cb56e54bad2f070b516a41c142751d14a833f93ef114e09f0b4b84e8815ac2d3f0742894aa4b11c25050238481548a0a74396828ca1562970af27d0248d17708812168bb85520fe4f98433cc48152886b9562fb7e884a1683a5e972bc4bcce788851d52e47d073924646c4ec7e0a78c04859419192925257c9497c35f65ab94418977e841c7dc242c92a36e15aa7d3210542a941fd2982aa4588851067f5288ea027f27d3af10ea38cfa23a419cb293c4ca42c94c8c8e9ca418a5c752332a156220b4325292c2c4963a80c5c404fa32cbc3e8ca25f492528bc944cc0683234ea5d6ef7))
(br 105
(k 9 18 0x838990d2979f20ce818ea9d0a20e47d1e6d20ea76a8a7c7c6f1074bdf210137c1d1f82d143e51d38505838e14163e475057ba3c4bdf23e448c1489b869e3e4e19284065a93be50b13185c7c89cbd331b3e858529489c313272486271f3dddaa9081292729aa5111e990c24cca6160c23a9fc990c28f07f07f96a9e7a918984490a43d3ca71228597c4154e204f14145120e169f938ed2645f20a94a82849324c5da8315293927504c3250670c27fa38619c8618e8a7161aec248dbb523138f92927f2314f2f0a1c7dda27c3c5031d23b39538e13c64b0524e49c4fc7d2b0814f9232f539292ae4b0912547925949e30b7b86aa1c851329294f1f4bc4c8309664a1850a227091539c836d052d3090aa748a3c84a4a2250614e617288119494a5a7ec25227f83a948fa1a1f44fa661606f1cd325045a69ea0a664f0b20a4c90b76bdc489ca8e9053868223a72d04de2174512272cbd3307a48994142528f9ee9ca4e9f39531858478ff411d4e583944f19291b4344f849d2240cbe1af70e17287f48c1d4e0e72311e14390a36f90df23af8929d7054767f07132a084cc94709334139a771f8088525c7b28e8593253a3c406bea78d542d414767e6f059a0891384fa539fc1d4df2706f4083e9d5c21fd232f1c23c63a265394889cd06031f89a744f91d0ed24ef940a7dde4e51d13929d02112a512ae10674a94e4150b9ca064eaf13e4e48ea9d27408103398dbe486c750eef02fca4e14fa4af751892b943990244e72272958d844d1e4a67040c2e728d8954f90b44dcb271254fbdc3e4ed8d91b4193eef4c8ef2527090a52a9c1bcef418215def94963a72a1e0eb5)
(k 8 14 0x2031b3acdf1fc80912408c2a324e1fd4e08951a0c42947018b82262e8dc05bef111b448eb10945e0278c6ca09e245d1b80b7d0aab2428084d8e61ce2ea310795bac8fb7c448b22831356ec727409014b493917a0a0249d0182a244d941414fa814b829cfe96c85010eb37e821cc82b7e02895590123e779bc8d9d649ceb89a9c448a09bcb24fe031703393e8929259829398991746e02df78a742969fbbd1751885cfc9d1bf0910949d0a424ea32c6441d0b45d0211e349472fc5cdf09397e2e8132cb52e22685a2e8123a49cdf45dfa850de1662e44dbe9d78ac47e8fd9f8ed8d9be45c768ed8391d2632b24258902658bcb445dfb194b83ad2789c8556292a8c5ca737c8e8973693b218288dc5cdf113538a3bbd1f0655192f4f102898b891a5c896fc75e2a9)))))))
(br 83
(br 100
(br 106
(br 88
(k 8 12 0x7da2c3f8afa2e79c8c18c93bccff0722e83a1a974097441d261078ebdd1e15f2341d0219a49d1b86c8c8ea1a237294c59b07489944595d194fe11d329fcfd48a944cc7da3f2746e7a107919e67f0f61a60ea91278b9ee7fa0e979687f0ff272463bd2771a5e1a950636390720e630cd83bbc83bf5ee0613360e8306726e4e256372323693bccfe2963fd9b19246fd0ff46d133d90d91bbd164cc7ba4c3f54b1308ea5bcd0d079bbd164dc8d5e7d)
(br 84
(k 8 14 0x23689ce41fa4d4b847a3e7d9b67f190ca20efd33447cfb9c9b48247447cfb36ca4e225c9693b33653073e6e29124e7794d4fdfe19a6d48df64d49aa5e23e772d26a7b0af408af3dc8c66be6263ed291ee35a5c4691940c8e2e13f7b8fb93ca444d1e8fcb60f610973e423e5b074088f47c8ca368ba0ecd2aa4784fccc8ebdc4f9077bd4c4fc9e3e7d9b4e35111725b134788ec4e3e4a5f61de7fc6d1f44cf645d2e11b172271f3ee46f112719a574daf78b853ce2468e33ccdb2d09a5acf35351a5747bd34db1709a468a7bcc3fb0c9da9e830917998641d34db1b08330cdb1d7f834a3e951b48d0955dc8c69a4727046b1c9330c94a3ad3a78419866d4fa471b23a24e76254389b48d61bde0f31)
(br 87
(k 8 15 0x48c17c6b9192e34cef0de717c97449cef34e620534bec2a0a636711369be482389b434df24b8d322c9b18e4644c98bcc79b4c3cd1393be4de1f31b3cd267d10d3d891bf498c34ca22e9720a3bd27a487ea4f4540c8c25d2298c34fa40493cc412e71b8853b0a828092798d9c3f9fa584714c64e5f1273be62cd36a64868ff46c19b354bd1f1347c47c5c49cbb334e3313691b47d130da40a1aff0ef8da2693a3ef33d8f31ff0d12779c648691e55d2f2568f619e7174b886bbcbca135f2028492f1ee2686a6444dde8fbcc116813e95746ca38693f8fc5e46434ff09ab3527516bf1321a8f8718d89a9c626871278492789bcdf28d26a0fe5d488f94683d57448c8f48bf4ca23d1f1fa6991e9126b014c41fc8723cc24d1414c501b39f241368ae95149cda510d3a0a327c984faa5)
(br 93
(k 9 14 0x2948d109a7c9c3791e11a8f9fc4c718fa1f49889786a44868da8d26286a24de236798f346e474f084c8cce2a29eb8e3656d23799f48d89584cc4988e348c34fe264950c234a349f92d4fd1a6d2669f91322dfa8947c5c22e48ebf3115f98c244c55138cb51a1fc9f43491cc64e23484a4448cfe4f9f461a268f084c8d230d7e8a521c368fb3f15f53e4648cfa869fc3cd1a0b6711a52a7e92b84a3da70704acb62e2549e9f6362622565b1714b98871968389e32d12a368637ccc6bf1b4351a14b2d0913694b172e21c6931b141308a348c7448c35fa4c4969c4968c2a50c246c98cb4e28d8c83ce327d083cb5230d117a88f338e5a8dcc64eff10e448893f9130da1b6821b663274c8a6a5a536031920248de27f1232f9124251b48c96bccfe2273f46c2fcb479a2727369c52a3cc89cd44150779a272748899a37014b53525a48c34899333192d79be438886bfcc60e32d4262ec74688d48c9ca828929423602f30174be912254a1b53246c1da71f)
(k 9 14 0x1e28919a710479c59a34de277a2c8b9de45d2f22e86bbc8f3488bcc50d13d8ba3ce29711249c9187193b34da4ba64289e24b852e02789a4893f8510f74bc048fa36117238ba26f136a94899094751b112276d34bc35ee1ee8f12e23cfb3699a710e347a1a7d9fc9e8f747897869f6fd8b8c719af726c8d9fc3fa7278b4e3e21ad309786bdc7e93986c6dde21ad31f698a1a7e889c6c869faf721ad336a240658ba13230baf37d819dc665869fe4e911a63f4d3478d34a88fcd43891b98cec22682788f198c5d1a13169c7c97bfc4c51a23f4b3ed4a44c5c4765e4ec86d2c9493f9893197bee2e295391514fcda0db5144b349892f6989529489a8d2e3e4044063ed32623ed1f8ba03353f646f721a1b4f943506544838f90d45dc71b3f8869fa650f940a5447cc221a8fbfcf68d047e0286a34c222e8d7891746d9a89519314151d25f0d23a13195cb53f8cbfc9691a48dfa43497c8da7070c638847c65021fc3ebf53220c479fc3ddfa7d5291926a9d93f83cc4969fb0d27e08e279c65a29aa89c6128f46c5d2ec3)))))
(br 126
(br 62
(k 9 15 0x1c31314af312e40d2314aadbccfe2269747c5c3ce5208380a963645c2962f13788f186bbc4c844dc279a34969ca994b83da370344cf3448e113333bc54aff08d38845d3ba4c6c8f31e0208fa0a65230711b4c872a1a8d38844932450671ee462665f0d7886719ef12268b9453fde6970663d8f344c498f6fb48c973c44d9261993e5e994088911799917899e6971322646740c8c7da264a5e644cf37f9e2cf48abc33a363d84be267bb842050d3391f174b88ba050d838369291c30d3c52f1712ea091378bfc405764bc1d321fe8bb942ed4b8d91763c04475fe2648f8bbc54ac30c64749f419864bc27e37294744bc2dca4f320e368cd34f630d032caf318681c7419d87171174751940a02788c770c4d2e4a4f113f1b1e29488097e36991199ba3630c9f9486191b173bde2671de7b9189f3dc92b844f54d476364bd1d63c0427e069184f9f7610cee161ca60ea906799cc78c84199c1ee4648cf344d9eaf0fb48cf62328b94f81a0d9e8b4087ba2e6711e48ccf07123319e6949ed520ce3bcf723049b1d0394c1c8189b579234cd0345b3e1ab1)
(br 82
(k 7 12 0x1a47f949207415598e18e451ede2791225d1b4488d21eca0a64f21ecdb6725e67a361858e505fe3fc92c5de231c439330126ae108d33bc41745733a46ce6502455e659487b99c33b3c3fcbce1558b16392344c578459048933c5de2fb03ccfe912e88d8971fe2f35348789a47b12945d3b63b0cda11748d24459233520231de2489b4ca2bd128f)
(k 9 15 0x11738b0d411f6478f334d2e11e9733d569111e26a7121a8922e4f5298d9b5e246ca0c5c3ee460cf157f847d048acbe2e45d1312f7dc0d9eab4888f21a911c56246d192446391f0108f809226554b349199e44867c4e6e2bc2eddf0115e818d840ccf3b33c2268ad065ef3226b10cf89b848d99e46e7679a5e716387b12f8aa3a8dd64384f62ec79a5ce32d18630d02589c2677f85492e38576ff12f46dfe8b867b3bc43845f33cce4bd2b3db1c8b8812a5fe4ec993693b2660e334f667994409e21cabb7f93522a8da32b3cec61cbd17639c4d645d1b41c83a2b2b0c654c4c8399e41e3612e67cb467cd62f611c22bd0217cc34912e67c6454919368f3152ff45e2a678813845dc060e650f6678cf2bc30c7a97408cf07a97728cd1fe8b9714be0ec312e8a8ff45e7eaf369c436a6a7292b26b1b12640667172368bbcc7887b40c4d5e894791733c8ba24525418acdc8c8f722aaf8ba3c8a8a4c562ef122649de6525414644499f358bb1df612eef33c93bfc67c8c17d5e2ecaf25d871712e7b9fe22aa30a3a5a5e2e0a3919fecf18625d265189748ec31757a0425d0728e2e22f1548d5e912467d98e0f633c8dde0cf23678c3112af0af3889733ec24914658430d24716197c619ae2ef12c267a5e113458b9170fe8395e67c8c1c58e57cbeb213397a772712e67a0f17a4b8448cc625c5f8b85f2bd9e5554d8c92341c89a769185f8ba5c91a4ecf29b1938ac61a8d)))
(br 121
(br 62
(k 9 14 0x12f33ad93308157c9d0367c6481a3e8b8991c64e12448a64718dcc42071f28270a0693c5e624ad3148cb0a6327848b5294818672bc6f99dd41feb567a462a4b1989c4818fe40d1622d6a1ec8b5792e5d8c8bb25ec720b3310263c0c425c66399e988c7838b17cc9e4b5d1018b8ef18e5dc1c4b9771308daf8bb15e9777c5e1234ca5cc5238d89116a488ec25576490927b0c2488913797483a627c9c491a620ece35da647089731d9e839f32593cf4177018f9018b85458f252824187f2bdf717081a8c145d8bb2a9631c6bb3384da56ff0f6fb578c769c664e47c9791967945544d38fa04a89418b85522c678cbfc5462e53e32c78190710223cc78ccbc409c72323277a5e5884ba051b17094ad50220c7b1758e53cef1fdc727848d3254b52a447e0698a12204bb2a6028d048d0327578955d9053fd01549ec53d1f81ac48f9de4dd0593be6374d0f61ee9e708ff29654c6d270a949c8e49cbac7588e33fca90f954c6c3d9061f2e33fc9c33cf941d02d3089b3cef408ef7185d1c47b7fa5d6a0a947932459371f44c9394a679f252d163dd3c469627c91625cf65d23625dfe49c1ee4ecf3e489a4e8c9de9740ad41de54a4f134a5023be37235784c94b5309741cba4cd0431c3b2e9173fd2e31c8f83a34778ef718ef47d0747907639ed772d)
(br 70
(k 9 15 0x4551333abc8ca2ab11033fe323fe2ae11fe46d5f0115e9b8ef8d8cf53d2f6392d267157f9c422ad34085f246405f2ef8d9194548c8713865abb7f88ab8499a5e8da268cce446dfe979ec57e2a8c8919697446517456be71639ac8ba4e45c5d9f22a4a6aee02ef8d88489dc6d76ef71854c0d2d17d5069699a4f1509740cd7170952a483be8a9a6c6dfe0be791c26f12696952709ec8192f3fe3641e2e8aa72672368a88aabd262bcff96a2e7163cc42edca6993311551c9ca2c0cd322a80abd0229b0329b1526a8aa5af922a57e8a2ee5a112afa6c063640c9ea5a8aabcbb28a2ee5a7287b54df48a88a99d2d93a061ec6d22577410a951a66546364660624e8aa048ab94a9578710add7ce2e52a4955dd35ff1f2268b863ccc102551fc7f9026731c13502afa6c9e3231d278490715f1f14d49d1757d14e308b57bfc8b95245d5ec78abec52d4645d154cd2e14b969178a97ca8907b0a6270aa58e45441d1784a362831747e2a04f4b9c65a690da875d8a6a0257df31b44c8da328abfc3ee3289a2b2f063af9f6455a71f115a59f60e2634bc5d5e8f)
(k 9 14 0xf6af08f34a5c3846334d1e20cce9124e848e18a8914c6368b9fc5188f4b8fe2c4ce951124aad43d91e47c8f1f2692687912e8f9c56a2c41625f388b126a3c3bcf22c4f93887924a9c9a49b310fe45946698791a43d9c5771f4acb43e53349d1b7788322c7b4bdc269884d74709f3151277da2ee53f81fc8cac5235d089699c2e5a689912f3fa4470a62a48e1729f2419683f99c45855c252e404915dbbc23f1533b84338bb80b4c33881c7da61dc6745877d04478d72f4b8ef5d91b40cef0fe33c9d634d1a634d1649cd311e35bbd2e22c7f19e9749d6223ed32023887f48bbd772d4a83ed167909ca064662a8b8f8a6a2a8b7da04205a6779c249cd311b49cbe43d3440a2a1fca3939772d8f89ca4ee17da556a5d2c2a087dc9d1934c69aad224d45d1f2b2ce455d341765f4787caae3e1a72f3e43e57687989c412f193bc77a3ed35587f9df310d39ea3ca68f996c7d77011763e47da3e47c652712eef1038fb4d56914a88f9f63bcd347a44196a624c8f22e5e132ef0ca47b4d2246c49a2f274b47ca33390f74d20cc43bcba4cc054a09ea9a47e5a535f3612094d44a0427a939f72f5590e3d9c56a6d)))
(br 131
(br 71
(k 8 13 0x833eac46392e4b5153354645d150958aa8c425158bb1c51c6d8610e8ba8c84c4c8bb0d7619ac728c45d8e45e12971461871721296c4d2e66ac428cc320e368491330c8745ce2bba8a343363652c97335ee12a84c4d76ef14663b8444d1a0be8d11363b34ce2ecb988db1b1c4ac694aa8c235761f4b0a358f139683eaedca25a20b3d36a544f9f420d1363946cd2a21f562808b198a728d8d846a8c82c6c09a5f21d1a3ec75eea906f18cfa22ae14683e92a8710e8d5d897a34a50f223ebb3686f256634ba5586d3)
(br 76
(k 6 10 0x8d4a49191a4fc6c3e99a4c51a3348d518a925a8d89bfc4f9df0d13f7fa3610d3fd1a66a8d364b53f40c94a3ef720248c8357e628fc6d522050d7092f23640c7da6c3)
(k 9 15 0x8d2c4224953391a4d894bddc2b511a4a88ea9b1b0fb298191d23a82c6c3e8494aca5eea912943486c6e4646c8f9f729436067f262384708c2a93e9137f84692ab13861a972462949512a3eaa65258cc311a54c4dfe86aec12a3eac64e25d36186ff33d1a708972348f9297da5440d27495c27d54b1c4689b20d9a3348d3dcd37d854c0c34c54c0caeb503ea5cbb2ba565225c40c94bdcfaa912e20dee5253915329818a8d4d2969ad5021a66f27cef04f4692454a045a91a15269253031fcfb552a24a523938f94a5a6176f9335de234cd328668fa9516a5da3493310b51f4cd235068198630d0569c7e3620cc31fc3ea2661a5c6188daa88db0e628faedfe34c9c8d396a34206953f8953352eb10d34a8c346aec4a6fa1a67666866bdea646c4b9762dc9e4610e26ca23ec9e060cf97a537d69ad61a04352727589032368308394bdd527d07d26c9754b34829174165a38505928cd125a99f66230cd38f870b0cd3868d30da54b0df695151aaa064b5864991f3fcc6679c2187311039891f96d44e18ba358e7111221d524a891254a96687c95157e761524ad455f8bc6c67844d455f8b8691e5c24bcaf9c31738b1c8aa3693bfd1a14b7fa6c43aa4891272a50e811a61fe6f0e27b2065a9512221c915492acd19e2bf4d8d89daa72727657e9b1b12a549314e45dd05cb4b7f87f98d17106cf63a363e1c25d0952065221c93975feb522a45d8e455fe8d27e7f93b4151763b35f6136910b1388d340ad445d864892f23693cf497ce445d3b38cb6c219e8b8f25d8c671989154b452e120c6719682f9c62b5f22a1c65b27589c28d0cf9392933da617ccd30c9bb084d9a6c34092270a561aa3)))
(br 81
(k 9 16 0x7fa3e3fc5da2a8c9a71f809198bb0c45d1b988c38f892b0df62023862ec32ecf430e2e46dfe45c204718bb0d1e1393daec34d011c4be272ff3db0e3f2d0ff3d89740c4c4f97f9ef3922e5da071b1ee7fa2e8122ee161c348d9032128dbdc2ea3b172328e915476728dbfe62224950957fcb467881a6a4a266262a9a5bfe731d24e6992a49c3d99f1934d025d8f878a240f74d40975f6095a68870b12fc5ce3271a61e481b08892069a45ccf38cbc44843bfccf3888a9f2ff24e81b3d033986ad431df6202a91232f99e9520680a263e2641c586952a4b18b82be4e3e63efb048c364e548a924632ff9c84591f1720245ccf3885062a9fc5ccf34a54911263da247fa665e1132706344c6445d224c90d23d1f4a9c43e51e1948b9c66245438be63ea98db348aa3e47ec2184448ce810b62f9e445502809be9a4751547ce215f0d2628a87f448ff3c4f71f4c9031f7194547d9157fc35c247d9e40c63a6f3b15f8a91219d9f1f0de4c44f54baca631533c61a5c9a33d154c4f30d28a1fc711e64e9f8c321aaf44bec2f83ecba894555e1f68925c95c558625a84a5ccf456768f8b92f4ec6384ccbcf9868c78abec4752f6390d678f12a35918ea98fc0c23cfb8c88f3ee2a584b7a764ccf94eebe93cc61a1c4a8a241c69a2a63b31132a6a76396bf150fb31be4a586799a06cf8fbfe7208f17c6f718c6c70f18690d405120a943c752f2073b98a46f7132113039a9f31f09927617ebf4f98899132a92bf590a94cc54134713d8e52a4be405134d27657e9af98fbfc4481c749afc561a29a38cd43486f1a97c2fa464d42fd466f3b98c5e368d)
(br 76
(k 9 14 0x3f9769508fa2e96d04c35297424f136782bde31324f038f909778e149ce524eaf0674b89fa5dc2c38b9f471a8240c61c5e6224f0344c449871778b344a869869a5a453f97438d033f90940d13699b54a0f236a4667931939237b92e7108bc3486bddc64d4389b6067f6683f9c2234cd54c0c1c27d788e147a1a7fa5c204f13ece38b83f8f6a98fa1af70479fe3ed36191744c89c9cd3186709a6a511744d1e1f71744de27f8e148c78c4c989137891770b0e1a8d2262270d7891727e4fd2396c4d5224645cfb49c341ed022a50d78c4e4e25a78c4da67d0c38ba264c61a7f913435e2cd57cbc9a9a61273bd3e3bcf6bb2624c55269b0d2a0f61fcd3619b4488fe404db3d0fe3d9872d52869cbc48e4e549ec49cef34d3e0e398c9cef3daec1ee9a9187fd7e6269b0cfa0d380935789fc47e023c662a91de077cece330e626d276898b91504adf6be9dcc5febb0919ec920f19ab0cbeaf4693f48c469de55a443687fbbc81cd67e59cef1df0d91bc4548c33dc26eaf9b58613d1b179a89f20cbb246af9390977cc59b1b)
(k 8 16 0xef4d4a90fb3bd13679f220afb45c3867e7cc4d527d116276ef45cfe1fd123ea941c669a5e1234e3e1c68b34c1e586c77d8bb34c5293f5a497a7e70cf52eef1a6cf252829c267b1e261151e586c72ec4b53f89a5e2e9508c86d3e5de912627c8f621c7b0d24f8f6c736aa59a27cf910286866bbdf2b10253654167a1c63b3f13f4d369050c716d0671d34f629f2d106719a74d1df257caa4fa34c8c9a7151261a5a64f67e5962a1de5d95c9fa68d3619b44c515948ef3fe9a2a60a7b1527f869956bb335def94a8912726d1c61c63d1b47fce4f1a89fc7b9fe0da61a6c6438e96535e2ef07cabdded352829aec29b0c3f91d4d53b2274757d8e0c22277138cd428b13af8ef69be55e11f4e6beaf7f98c26af9106ff5d86326a7cc4cc334d5e871521c75f8a93118616d5e7136820d867f0daaf528bb24ce32bec344c5d1b1b)))))))
(br 90
(br 93
(k 9 14 0x1511052348ca94f97f9df21262868f98f8389121f31f54ce5fe3c4ef1e2389c2ff1de7f9e220aff3d8ef1fe8fc15127cc6d1aa314628cfe3fc850d2a3549a6153234f8ff3bcd3528288c30d0c2506260afc7e826151bfd1a484a921a7fa342366221e1aed38c1c3851a294e14291b38897224a0a34a525a4851ae17f87c94a46d170e32755bbcd6504a91fe77a0f2105124e5d7fc14076ff90a943bdc648424d05fe8d1de4851911690953157fb84fa1c23e4e15299444aa2127a0d341869a54a7e0a4143492a454fa44d051a4854a11b1525a4b4f2a570bfc4291a448f9294891f244a36423892110a46be5c2ab8fbcc48477cc4105571f3c516468654847c9dae14286d11b52a5241e3b21242e13e9311e31f0924f9f48fa14788e33ea34c21da3b5c2851c27d1e28d5492123678aa44350aed1da3eb842ad0d76a34e24c43ec848b9398fbc478877a3f4d23f39a0a34989e247642a521a3c63f050ef41e62282ab8fa1af944adc909c23cc3ec6c78c7e0a21ca30529f33193c8e0e54476941529c2651053850e1f54a474e14151af189844a94708e28d1527c94a70cc44f89f8294a20a79c851a2349f709f5fe08738bb4f914d414fa3c47143a361adf)
(br 105
(k 9 16 0x8d2948312975a7c545da8e8b0a05f2ef2824a5c223a8685f23a41a699d0221b1d20a4161a3853a8d11a0cf658e9ca19ce5458e14152941a04e30711246d1a4251546c949277cc1d020829c61a8d0ef41e1a41df6505298fa067220e869f7390f9868f9416368d1de3e438ca60e107679df0d3ec94c7e72814187d4143dc4e5d68d389030d09fa1cfa2090d234e2275c247c1f26f9f9f503078e840c7c8e843a05f223a8170c1dcaa310a1f5c2549311f4c20e183d542360f3122675c34e208593b3c14b3b4a4ab3865e67c4c21b2f95bdca690d8e91d89c7cce21af70fa38529988712061b0712934881529c31f27221b6f103278383ea049dc3606cf4192708720e4e9ba3f0314a1c44350e818e8610fa817c88ea048e8e29d70c1dca4c44de06419f449e071f075a74e240c353eb714a389c219f2740c504f977c550253c424f920a7ccad2f4dd02cf1494087122a7c94a8184bbc1949d7088e90502204e2bcc1cd6384939df1b242708e29d09f14d3e656af938aa94d93c25194559e1f246d27a6c25de28ab0de4584cea51412e72fb092d49c97c569a242a8c74e35583a04fa1f28110e40ca40d31940840c665e9bb3c48529678204be4dc852797c1df60d2ed23424e9d2ae0b51157410cf4e855a25da455410e3054682ed4cab2754b2108d296068a84aa760ee11daa694d8a9414e51919f2714d9bab6a797e0620625aa9d356193b3ca690aa582896a3b514e434893d54fa22cbf410e32983a063ef3)
(br 102
(k 8 13 0x46d072dc4996e8d8df55bb4558855bbe45ba0e6f9318d91b788ab414e28d0fa242714688c9df2338c9342ac44692a548a694448636ed10d2891378c148d9e28d44837cfb46c14e3390f2388a341c21642548e21c672df348349041a434a1e36559c5da1be5591b2ad315b90421a8da4c2ea1dbe46d6e617c87fa366120af111b37d5620e6fbee0a7146877c6c535f267adc989f686aaaa6a5228d9f0758a0c7691a3e5de0c28510ab1838eb058c7d0a22cfb0308558c34f15b84110aa087998944988857f905869843eac5be9f)
(br 121
(k 8 13 0x90a8283c9d190c22547d5883e92ab18c8851627d5b91f3ec7d4ac49e3e7d994e32911a23e8b5b92740cfb909051f4fb38a7436a421471f46471828439064291644c854a54430d048f88b7dc851a20c951de8ca2d62ff0b0c9e123be2a49c76a5adf898718c8eb25a94a6edf359091d66fc4ca6c54455be81adc84884a8c8b8abbc849132134d496824952d4ddf294884d35614960b2720a424eb37ca895e84c9d03a6c64fa2bc82ccceb1bf511056f88b81adcef1055187cbac224713dabca3378a39b881a2aeb13a3c84196a8d072703dabe4e515be25aa37f87d81c663e08ad7cf6af12d82b7c7f9299992f22c97a667b57899c15296fc65f681)
(k 9 15 0x10310d77a071d3948c8f977917708f98e9cb252067f903033a34e27ca3aff98872c0c8e9f219d1aff8f8469848c9de789a4819fe4a4f922483938ed8c8f977a043b505348ed415021fe6723aeb469c61b3901c5072309f3896c458714e8fb4f9cae1818e51e45890238d542c4811c457e56aaa35233388d21a40954589027d41c9c4e8f9474fa48e1aef13a4ad1d455033eb8547071074189da0e4643440a1a93a3a72c5ca59274188172c1d4644c9388195835a1b2b91a2667395d64253f28c8b0e24a48fd051940b9606b71337fa0e3fd0d2762612b7f8e10e17f98df7331fe839337da4c8f9054648cb85f62360f2310a2548d1f5623fc9d4363a3850d1c29d2ee2750d236c28fa06731333895a42f91e247c3ec4d024151d38d44389131db0d24905928408409f4e3070d254d023ace30d10313a89f327151829da3b4768fb511297dc950211d38d451b1908189adc276623e87d49d2b7f94f81955292409f6264847fcad2344df625a8d1f29d8fb850648c829c24ee32fb1239389370c1c9f89f93af91f73b70c0d3edf)))))
(br 93
(br 82
(br 143
(k 9 15 0xb73548389091de60baf324edf264b71bee132870b7d8f051e66f8f34163641c828a69c2671ec96a4305af9339bbcdfe41cdf6388912a909e66127e8487ca6a612465b2331daa8d11a7c92d0f296b84a99f31b4c82448b96bbca993d7c9318e85d2665a7f25a4b5f2e10ee3f8ce4143ccb467216f28d7984692270c1491c24475e6386a621d1b016f840d1b20a2c2ea5a4291b4b4fe990d211b4e4ff2d328da9108d3e636848f947482a825d45a256e237012364849196c4c968f931d1b096aaac44dde70a3623a46c0c5752132a3a4688ece44cc94db135b8a9cd5051de4748d08e919b56e70c4dbe474a9899df51aff0451b56f136abc4559e230c858da0e11d30e5211b2124636650414587f4c87f48912ab11d23626f15b88d2a63851a8e9942fa0aab798469121123ed052122891234da252f14ac4c5048a36848e82612452a90c1daad3)
(br 152
(k 8 13 0x1fefd22ed51870722e579de3551d7fbcc3562e3f60e46c5b9092bdab170fd0f931d7c9f8d8fd0667993b3e4c75f0a279a7dab0746c8c0cec71de4909248672ff4688d9c68d5b9293ccc73bc33bfdfa24ef309730c5c4e4c219cf33486938cf34b906ff6ac64206799fe4e246819c6b70691326ba7bcc25b4f7990971b562e06933bf419d1a8ebcdfe22e8dadc12a489ae36f377834c8c41a4eef23aff03f9a4939e65b1b6faac23afd25229eab8ec6dde81925206b70fed58b89a9c2df11b4691b9a890b0e32d526653e36fd7fbc481827e36f308d27d1d8dbf5de474359f28ec6c3ccda7eca44590e9f88ec6c1fa90d3cd7233fb560ed3)
(k 9 18 0x2428083dc4c3d8ff1b789b4265e66a9060ff6aa5c8dbc4f61b50a690c725aff1c265798939c3053c5be791a6909c23c63a3fcb70ca318ff31ccedf3551a8914f46c79b1e4e2dc79aae6393f789576a8c73c42836f91b56b63c51b958f31354b5e6ab2471b23291a5ad51fa96bc69e7f0fd789aaaf8b9053c478889ce52d46e32d52322366178bf44d41e4d546cee3244e0af37f83cdff1934c7e88ca16365b848cb5e6ab16e7ebc5de31cf3090a35ab2308d639277fc144894f0ff23247416ab4e0e0d5308559a71b3cd2213ef370c9c55935789236a878bf448de2d557c5c6a9053c4ab8d84d457cc33946c6493c15e6ff0f34b92d46d5616e4cc4de23cc42c6da6efb38910f17f87cb4dde991deb709f3864e34c93aadde49d370d24cc043cb85fef3113938f17fb549c89f8288d9186aa45a707aa9ac1c2f30c2fd14d30b546f883c86367190113d3f9be30c85ab234684c8c2fd0fd0c3198b9fed52266186a9fe47071aa7195e465fe13b80b8ddef30ff7e8ff79b852e1331b24e23699c04236b7217fbcc0bb514692193c1c41a264864e4044dd8f2146b7c71adc44dbee182907082c1e431b226247215060ed56988bbbd1b0e17f8898b8348c2ff3bcf64cbf4232af2267f24657bf62e465fed51337f8838da46234ef23afd20a91a52e189b7de27d)))
(br 84
(k 9 15 0x2dced1317e8890db317fb54349321b5aa244809a4e10eb809c2993e87c8ff44d443864b3f202a6847cfcff8e9db1b0ca23c4fa4644c7cdad515179a363864a11e7fc04e14c9f4df0508da8d0e23ca38291328c7fa2efd226df7091b37cfd22ee11236fc149186f8d8a79c641b0e2f4d4c837cb6994a8fd1fe12a7b227239687b11f3da263a3fd1748dfa6511f8284b8b91b4b448e5a21e3b3f8993f10661cc5fe6d6abc41058d9f56e1e69f20a1f5c2b714d414fa998f8f91f29977847c142150e47be46188f7ca660e0449bc998fc4c4a4d2619324c48f43c1daad318e22e23e3ef3226df2271b9a9da6a86f9e66abacd21e68da143fe3a76ce44c5134d11229b317fb54a22728f8fa910eb578fa44c844e423e6eeb898a69131b8b9391134d7fa3e1e689a3c47ea2ff1062162661c6e0f011bee18288fbcc4163e2033b11ef977c6c47e26d50f98d9aa53c7d0b635a1d1f076986f47caf1c28fb7c988a6cc62e6f9212c26b24280d544fcc60f1b0f33f55e2628d9e67f8bb8c45d071be83d56420913fc1e62d59184491798ac22667193581a3cef11effa688ad353526b314cc6c47e0a1071b4748cd34897f9054762644c70a0b1f91b7c37cef8e91d385fe9184ce2a53e466b8bbf423f058987b4c4897f91f1ed313acbca628fc8c898bb55e28d)
(k 9 15 0x2132320240491a0a6b7cc6c486471312d89a36ff25a8da42213310fa61c86470725a1249e4c52d3690910975cc423cb52a15b44c8e1f4af91df643170af0f198c6d090e32d4a907909234152d7cc7c89a1a8f86f262809227f47c4aabe2e212579674365b174b91b2361c49196c5c1c65b1f5586d22e8dbfde33520e52495848af9084fc1e624861a2130743448e0e86cb52e0db6108d3586d2363e244fb4111a86c860a213554c44b6271f0aa48c3557270da4c52a41cdf868af22e48e0f2d4b88f37d5644c47889b3c5de2fd2263cc3ea240df3f48e266d8f91f3f48fa0a2427d47e477d03fcc51f23cda3ec9411b313f86d47be60ed31560e2ab7691907fc660248ce27b1fe1a4878bbc447a3e23c89a471f38aadaa1ff1f1f23d8ab1ecf947c6c38a470708f8b8f148e6afd23e3fc8fc04d20e38ba3c22632ff0da91c7ce223e631d63ade291c5cc2d54690527c7eaac7ea0e47c7d51a349a8ab7688faadf213f1b23c7c93f0d11a46df31f82adc8fa0a45d1f16ef112344e4e49e3f059f855c5d234591f3fc469d691c5c4696f1316e3e51b07969310835b91b051fa3fe6a5bbc4ab8db55223fc46c1cd50fd8b83fb560e4c48db8c899098f84aa37318b88493e8fcc52183b551b2312d3f89684da09fc4851aa0a3e2e46dfe11744e5a84b551b11aa09f2b78faac2de362dc96c1d1bb08929ab170ab5b9276ac7e8247c46dfe8fa0e8d15620f23247616ac9c1b51e55ade430516e0898dc0e6a2066a9318dcd4448c33688946adc89a461bec68d95efd8b92146c8dcd422636fd7f8ff45c8dc3444a531377bc532cd)))
(br 97
(br 114
(k 8 15 0x2c65e8f3dc97886cad137ebfc4a62686a4a38411f6140a94958a89c69686ac5fb1723a205354688508342adc7b84798441a062efd52c641fce15888195270c5c252a0a762ef70e18b8275c3179f91742421a7bada9b4b0a93862f3f5788127454b8d0d7b8e181cbd3223e8ba04b126a7ca744ece44a4a9408a94c88ba75c24348ba1a8d58cbd460a58cbdc40827606548b13850b3f3d894a044a5024a53ae113f63a1a21652b14b8c74645885f40ca54b177ebec0e17ec4d1b2262528f8da958e404eb1448ea528138470aa444a2a75a6490a824d430ca494a4299252858d831a047d5ba963ed3)
(br 79
(k 8 13 0x16e6ac7c71a362a49d38d6e405aa7ebdc3346aaa5ee2a45b9fa9d81c1c1c6b73548311f30906851fa79528853547e96e6aa35531923e4789d12347d3a71bdd6e3ac4d9235b92346952f76a84191f3f10671a1af70de41bfc4686a90aa9379211c5012d89d294a941c7e362a42a5aa2a4b73853af716e54bac708cd4687d54b1e0f0509d29606638415aac71071b7f8a52464c63686a648d93191adc82a36d57bbc42645b4e8a90b69d8384e8f24d4e12dcbc86a325291991bf423552252fd3853b0710d9787ec8d0a25f0941d3a262a8c1d52d57b8fd1fa234fd5287125282a15530711f4e91924a216530754b558efb0a5237373ed8e274a513a8f05b4eadc0b7034ea648490d75b563e23e97a74fd21a0de2da763eb71f6868428da99274a98fb55eed3)
(br 128
(k 9 15 0x1c624d35393f4f92460698bc652ed50fd3f8fd57857a360a22ea3246af0faf778836a3441e46fd4b82a8fa36c7da69910747da67e823ea334c159a0c6a312efd24a31d2583c1441e0a29f0769be425ec75196e7eb847190744cff9691f69917788ff41d1f82a64fa41446e9a8b897d560e7f87f9034d8fa8c9ca9ab72368ba0e48cf19794d7f8ff8fa64719e2fd46aa4979fe8991d838fd1fa8bb54355fa2066f70c1c2ab5f6a9fa8b95f3860e1ac40e6a9920ee19795f20ee1273358fa36464d440c748ba6a991fe7b92326b318bb55e23dc0d53e91b98be6be48dc24851b40d1d47c1c41e3a4d53241daa2070770c7da646c2a6361e46ad5646f72464cd2547c5cff079929f31f12a7f8d53fcfa46ceb31cd3478c7276f734e3f0782a74478b73f4d51aaaf1177e8e32756e1ee7f2bdab23468b708b9fe419fc998dd2c5b90731d1f398293511aaf14b8b9fcc72647b98e1f48d57846c6c3fc5cf74eb541327f2bc6395e6b23e2efd2367b87f2053ab778883a2efd25e7ea64465fe23248d3b7e9f62e83b5445cfe46a3241d177ea3d2ea5)
(br 65
(k 9 14 0x3f52941537047cfdab13054b4c38953059fc6c6a9318d8f111a8cbac70871103196a87dd2dfa971aa7091a3f51b58b1d1e294b111e4e9d6992dc2c52e52bf4478a96388f75b5482847a6286d3de31b3fc5c1c6b7081af8a982b544fe32fd9187e9aa7f8b87f4dc1535582d3e36f7099204d52c5fa1c60a7d838a74a91aa9b0e2856984c5051aa94bed52252fb414e14ebdceb15282b1c82a524c69e3567e5553915f9cc6c4a6732b1051f72938cfd3ad3378973ac3b4e270962c714ad347c1c2dc3ecfed516e41d3a275aa5b20b1b7b81c4a982c6c46d52d5638429526ac65d616e4551e6a8f242a94415aa8d8854e60e9d08583875c6c94c1d32113052528ec1daa5baa5a71f1196a9fa13b2d2328bbf6962c47da0aa911a58bf43ee7e838fb338fb4153ad56391f3f5ee2a446952cd08f3543ea154a262d55499b1912b33846a9453d4b513fbc636ff)
(br 51
(k 9 14 0x34c7e9aa25ea56990534e361fa6acfdf6c71358d9aa295fa4bcd50c752bf5f641470a46fd22a978a57ebecf222b2f18e7595ed51e21e2a5455f691bf44353578a6f1b46878cbc448e242478cd452d451a8c952d502a5ab193c666fd4bc5c19a8d2a4e182866a743291aa91fa52952c77d84151a549fb3f3ad2e214384fa97aa44158e42840c25154865ea569c1c7885b55190a5c2a5f6c78386f15266a349711a4652f2112182ccc46512f16a90d464a6a66f17e9051311aa892948ef18dbfc708713860a11b07354fd10383b84814b8546365b9fa8d1fae13548b96e7e8fd70a05e213748cc240a341fefd354c240a5c41c41e632f30847b1d02d312f45c8dbfc8e918d52ddee20512f15286a94d3f4e146cbc6a9a63f51a6b07f1e2896a8b741cfd46cc469a0a788979ec7ba0e6f708839fa97408e11c278bf51a7d5487e9f4851fa42a5c9d9c28ba9a26f175ba3648e0e2043eaa5fa8d58c748688dbc4973edfe26a7108f3fe423fce28d10d7b9fef166898a5cd3113978e17b8d63dd07232ff98a3476a0a4c8816a8ed3f50a3847fa0e6aa251afb548f72be70c1c7f8fd0e32d3860e97063448823dcff41ce241dc30520626b0d7b87122446ea26d205fef12be1fb139f905435ee0999fc4d217f88920aa9246a092182a34fd0de90b860efb4e88c8f1205fa9708f42883a3d02d303c5fa7b4c8af25c9db1d026518e7fa468288d78889cbcf741da61e33546483a5ed37da254b39)
(k 7 13 0x7ba1463a367b9fcaf1124790a31d1746cf73f88f2255ef110ad31aa478d541c83a2e8f40a5c3860a1aa637884f12327a342148d839f2368c6d308d36bc4e20c6709aa7ea5c3fea2709177ebc48d9fa15135cbc5465e6f83b4d029d13a3850a214896a81ad0244b54851467d788358813863e856987d1c240a8c98b552e14d7fa8c70bf4b746aa43e8f7428854b8fd21a83d3483b851ab1))))))
(br 99
(br 88
(k 9 16 0x4342ea4506d53f47e91d45daa3f656ff046a3d4623c5d4187f2347186c1c1c45d49472bf51e6fc4c2360e8988d254939faa5238469137ea3cba4551744dc2f31f2234950a0c4d9e857e87122a850e2429174bd134b62a0e28d7c9ac17ce24acc5e60e242bcc3e6368188a9f28d799ad3147dbe0fd79a5daaab19e8d9136f9fa37cfd8e867a8c28d9edf48893a666b38c35cac8b92d4565e37c5365671c9c95c56be4705d1c47b3e82fcace3478279c6634b08f528fd67cdde612af31036f895215e7151becf5587f9096fa445292d4a823cba254e32d22ee22948ba56124ac4be7693bf4ff6abcd2e3347d1da7f8f71b19a20689b3cfafd1225548f4291522681a4ecf3ebcc7f853d1f171e6ff4bb55071912e67a2a334899f4428fb1d92842c74488e14963b136f92b1461f5071713e1f43ed3e3b031c241897234a51f63b137e820e2eff1fb136abc467955838856a867bf442b542367707668a311367bf4d50fe5184ed1e7f1fa8b28c7ba16ab073e8a9214174c6a3035a347f18ca6c64badf051c9e1228e2e8987d1fe1ad5488939ac939ec7eb8c3f4d51fa5485193c1cfa834f89510617d470720e898a58bbf5ca214839f45960e8984bcb62e267092be2a8d08d90a2a45c31dec9f96aa46a9334b4df2e81f677211476acb5fe0ffa38a5536972d8bc6444e8e9b83f97caf8bbf44a90a0d63da564a518771fca30fe6320ef607d3d8e28db28550f6df08d2a9fcaf2e8ab1ec834fc9de6fb)
(br 84
(br 70
(k 8 13 0x4548aa44819ff1d2067f9057dce453c851f28e90b1369842cfcf982c6c4e5170c69dbe5f627248be49c87da6841a3c8570c75a6384851f647ce60b0704e642f97d9e24ec81a267693f40e3b71536324b5c247d1b13f8ea1470866a0c7099c9132ce60adf11d9891d0898ec5de22268ba3af170bf4288a38b8f14860a415a613b898517f898cedf7194167241c8da2682be428b35064f9073e53148b5447a42988fa4891545d137088f1fb312267edc4578fd98b5632245511f283c860a4c51d485054541be4ea7c1da61ff1925b171132122f3141c93a771522a89be5f6f3)
(k 9 15 0x4147bbc44c5f6254897899c23eff8c91945df63fc7ec5de23c44ad9a7182a0c838978ca0a2a3272a3177dbcc3d8e1789a60e13d91d8391b7cc1470bc47687c9c35523e3ad3428478f623ce30566844cff41c648eb4c2aa833cce248c14475fe89bc5aa931463f4518899273f32c75e2414ed3e5f620a17e3b0722a8d870d563af969847c149fc7428e3afd1f2fb1fa3e51e40cf63ede6519bc51880be51d0e3058388f79b4c479be23a70a8c8f8a876bec4764b0583823b7c25a3cf64952d3cc79b4c92c15f283106414833ccf605741b7c7f8fb53ce137a8c38495c160241870cb5e67b21882a3b073cda6973e86f9e6838f3769f2fb0f94760e3e50779b4c3cd013d8495070725c824fc20ea70711b4e6023ede6f938c153a45c11e8fcfcda4bc6441cf932841d44a6c6420a3339368831053b050da7f9058991320ca38bbc48f882a773f3e6263cc96a4e90a3f05242a8c760ed30f389896a726d0e29d82879d462e20c8913941cfe32fb6aa04409da6a88da1441d3a712061060e8f206799f4369aa46ce1428e227e7b1e68dbe421c1cfa83829070f6f30a2798f337d07829aa837d8df3f48186fc14e1419f47e8fb36b55e21443e50b1b127428f949cfaf30da27e6d82b55a69f))
(k 9 15 0x5053927c4fbb41c556d507ddfd654c5f2434455f2fb11947ccf032620e28d7cc6dbe47c262717cc6d1724f136aa4444cf37c8f367841672a3102fd07cc9cf6f37d8f31aa79a05a64dcd30d21f6cf4090312e19d9f1370bf42347f214829c4fb1274be26e14b889b847107193bedf21c24bd277c9c662f321a3cd2e206ed3866220afb1070367884a4ef326f0325a43493cc66f1b09b81c7c93a3efb7cb7ca087dbcd2e3dd1f0df7d9e7091014e52725adf36c6c4b99a93c5e622631b47c8fbec8fc4df2d555a747e9aa22a7fa4e4752de646c49d1af3828e344c19e26fd08d2049189b55e23f44cd170893c86146c9cf6f37d91b19e22b377dbf44092948b5419d26f3698a6c648cbfc7f2031f122d31ca7d8e13c489a048da0731206fb33bf44c4fb2aa988f97dc9cfe226670d342891232851f8a7a9b194b442d54fe6b1039ba33319787e881246327093917485469ad3128e272914c52146bedfef32261f73921489bc4ce2267f11749cff317988b2147f8084c4fb3fbcd120d72f47c8da2e8f9f646cd325a8dc9e267f48b548d867225e62067f1e681a367998819d37038f833c0c338b1c9cfef37db7d56a5)))
(br 91
(br 105
(k 9 15 0x613c5394762648d032532b7b8419ca396631b2c279a04d51e62c28111a96a826172a3e0e20f4b23655903151ca89c0c89bc48e91d235e6235ca4f9863e3dc9fa6f0323b131034193723de6205cb0727689a064ec8ec4cc223b1378c7d163546d39420ee54791f19c9f6a98413e6147956e11fa23d1f156679a63af10d23388995c4719d164e51d20a469278cbcca0a32e535a050a0ca6ac1c2146583895bde320852d8c7078d89692d9ecbccf89a3c46d2779831a04d58488f0db2946ca6a521852731b560e2ac41c9e0618e271f48a940e144c7e0214a7589f91bdc2449f3ccfb271aa49de71f8292f20a893ae1a49c4f9214753f67a4f5b47e06384f11d67c99e7140424e7db29393c4cf7ea462610a3eb8442a0a679c2711aa3863a11e8fa24712060a0e12586543a073123c42a067d7cc0423b5d3e65a48d1d8188f33e42485038f86f19e8f91d07b413e98c7c902af9538f9ae4ef32420cb2f70881a09312425064e7d7c8718eb94a0a3a8688f47c94a3a82c367211d3e8e10e32986831b56626f938f947494a3b552349891d3ea3f4181a460e9d08d81882a7489a0a8d35879919546370540d133e84291a3e93b4a446bc43eb863a1f28f48c4e5e48c9589f91890cad236ac149fc0dee274469844e85f4754d469ab3120a515f23e51d44c7ca3a5fa78384def91537b9c31d9fa5e7d1294bdc24b43edf442d35f2828852965a6724a4f3a79a432b863a23a916a88eb94f322643a9e8346a3e0e1b476c544a63a6ac1c369da469076aa44455da29f072253ae10465031d13f053b4da385127d0409c31d1c2ed42870bb5053e91341daa1ab054697e3ea9)
(br 102
(k 9 15 0x81a7c44d3b012268190d23ed551a448d9aa46cd523e268186a9f480c7c26aa0c7d23030719c8df26eeb15245c6e021aa7d48c4e0a22e6711f9f87d47d1691202458911311f55301518d71b2623893e4c5225050580a745493e46c7b9c6021471f1f27d48b56468d1058992344d321624cc0d3e22627e711a646d58088ba348bb548f10536a6b1f24658a0b0d48bc42089cbe4e211f38be60211f91a2644e567f23e909e2854c8354eb37e1a8fc8c7ca3623dd7130be379be8691e8983f94517136671323491a48df3551f3018fc0d22ab20a206cf21a8a9f27f55882a1a8933de23551511b1911a246ef37d076a8ab7cc6c8291b7c86fa36f92b9056a9f4a0a527684582905206f12ae6a22683a0a456a86546cd5151819318daadf31f20e898f98d845976067ba3c20b1b7c891b7c8d9ef056ac352246cd508d9bf13769ab1911a2351f3291e226df3dc6f9ef1f6ac15520556471b354a23d90367c644364667bc56283)
(k 9 16 0x7ea9a8123ceb37c8684ae4e6715502a31d66fa068b21426ef343516033bccfa8143546146459068fa052228c8b0419f5465541fb453ebcd161748cbf481c7d22810938be67519170d91a344890d40d0af120a40de223f035584c652479e23c5be831be47aad224dc6fa06831174191f37ceb91a06f1206ab45a9420731799034c5220eb91a068999c9103ea8cdef3828df40d562a691c341a49151c5c8f849e731f48c0de29d11b4284046747d0b1b52843bf5521067f09ccfe268b08389aa498a0213e419fc4fa2c914043d89f404d64c5011ae769d2a4a22a454a0ca0a629110b018bc8d1a11f33a02891227122671a4e38dee24513759466f14647c9f469062a31f48aa60a1bf010ee4051620c6fc04fe8910946dbe4791b246f737e3e911120eb82c74e209b91bdcdf808e324e6fc8c91c7d229d5588b8fd2c43bdfaa58da0c47d12989d6a314f8da2e2751f8291b3dca79369d80c8c20d1e2464e0ab8ea52a58d9372028e91c48c8c8f94a836f811cab779be47c749175c4de2d5)))
(br 102
(k 9 15 0x3544aa4c389058d9236f9fa184b29c484a0a8bc8daa8d11b3ec485ab234692338d4124a6aa5f214b91346c891de7ec8c97c35e2990329ed52448415e2891fe33e267d9f2829c51a11b91a3438ca246bec3ece348e4238c14155122267da34e2f14cce41f3050c23e4e2a323e3fe267c91382b7c8ba46fd4689d20a919194145363e8bc8ce28d6ac048d9fa41cfd38e46234869c44690a23cba7ba1b1911a38d0d3c90b234b8f71aa7ec8d0d7883fd2ef737d1b55878bbc84bdc759eed51e27b90d7fbf47f8a33de461fe9721a4b5fe7f28df70707bca6321deeb788f97fc6c93886a2aff226459191e30d81b3dfa21a9721aeb6a875c7e3623d0d23e86c8c354ff9f92381bee0f47113779fe435ee21b2744c8cbfc7799f237e854a1aeb3dc9aa4678bbc7cbfe36054c9e9e46ddb231f27f92791bee0f5541891cd51923618d2e2267f464fd5585592d18daa7f7d9747e8ef41cfd41919236f10973b8ab33bf50a4d1c610b1b37c7f8be23d9efd8c90737c464fd2e9ee8f38d0d21ad57d8f72367e9ab23435e27d0ba428ef2a4469e2a32163610b231f2fb838a4a5298c8c8abec3ee92ae90b196f9071073f93654cb4246a983cc448cc63dd3677c35aa654883ebf4d51d68512219efd3c8679d691c9cfd1d71942aac42877c6cfd1fed53ebc53eb1)
(k 9 13 0x4750d2aa47a1afd20692870c0dbe22f3348d0306739607137eaac708833cc41c5dfafb23a8684890717435faf108345881a0d1d4ba0e22cfb1de23e3297798e11c2fb3c5be1029710a0ce813952e20516837ea943cd5e4592537cfd78819dbe8522d560637ea447eb948a9417e87ec4e5a0cefd0bb2d8cbcd2e95081a2dfa24a673ac81a2de623d0d0e28149455502fd5187ea444f8fd419e68b08b798fd0ff2ec6522df1be79abdf640c81a8d252327fb7c8ba06536464f845d239fa2c93c0d068ebf5e27d0f12ad2240dca22e81a44e55190310240d2786a8e0e0fb4c66a46502911225453b5193f0fb0345a0c81a26e57e91944c83c8c7f919789571d23a19c818c8819acfb32842503233c43fcbb193ea45be12f1346428ab09fb41918af25adf7d8a32466712fa5a0693a6e47c7da2d36328112e8f1f61c4fd8cbfde68d))))))))
(br 77
(br 91
(br 90
(k 8 12 0x41a6f0711d2c9060b194c2e5e971328f81be3a5983a8c4f89f9789d27cb78fae58fc0c4f9054bdc60df294348310a86a7e0e103949c686c7471a7c49606e58fbdc4763e275378192b23f1d89b7c3c4e23c49cc3512214a688699e7279a25f21c4909314866e897686111f829e6712068fa0a89aac2872744d1f82bc51a2ac1466e8fa621be47de65190a1a8921a559c43bd2f47e264bd0d8591f4193ef14c8711e678a3486a521ce9a22615e0f37799f562cd)
(br 102
(k 9 15 0x3cd013b4d50d580a3489a3e9b8f34964237c6f11f37b548d80c14101929460a42d130b3016abc4484f94d61244cf93547992789bb4235f22430742484c05ab234b847dbe8d55861a4ad57890d48c91c8491a163b60e37e273912583a26918f98fc044e5354851a7cbcd2b829c45591a828973546ac14ea11a12f2f23f2378b549f8de495418f9bf0580846be446d0437df21ac44c7e830579a04355e233c3e6071f828830f37787ec8d9e8fa343cd1a6a91347939206d58f9bc6a82ba3ef30ae7eb3d1a49c35656f7089819ef1f829f682207370d581c348aa067bc7c46c6451cf78c8f33de4e33e261f3033de3f056f91311f89aac8fc1485a2620d437bc65da9128223f3723c85890c8d3e13e7c889a0c7de64351f489bc6f94120f218f844c7c7d40890c7d2740cf737e1a8382889044d5e167521a9127c819434c6168fa268d1038f91f435ee1ef0b67a0de21e6810ce7ba1447cce7ba447b92f1be7bc7ce63cd5e7155a64355163dce60e27e9cc106cf206f3a08959e69d84c8d1a3dd1543430cea4959f0b24a76986495e70724a434e3130e2a0a4a1d5861d46aa1a7184c8c1ab092167bb0c89b7cea37d23194b8459d4166268fa1a9127de2b1)
(br 88
(k 8 14 0x24e9f9ee7d5193f3dd16cf206d51be4bc81a2b1f37d161ee1bc5f8fc8d461ef4b0df271cc39696938e70b455130e63e89d2cbf409a73a28714e8eb86c2444cf33ddfa53489bf4f3848736fc659e8d106287194b502474e54e8711451a42d0720ef72166f9ef1927e2049d2070d97c8cea4b41bf373a892cb4fd40a944ddfa899132270d8489bc4dbe8d1e63f52589889c950991a759e27481093cb6126f9d44b484c8cea7121a6f89176995aa9712229a7ed04df4963a1bf1d6191f13b131138ec943de068592f4fe268b09189b7daaf1)
(br 78
(k 9 14 0x4dcde3dc7ba2e0e49ceb89b3c808ea1d7131c59f090279c5017b86f47e06c324a4e62641d0d19e77c2e6218679c1d139083e99f13708df1f270b0e0219e7d1be679650244c71b544a61637e261d60ec338871125424e2751de3792f41e12144fb01216928e52ce3ec4e824ae12cf27e3865ec391a5c67a3e48cb09ab1319e8f9c6122444dd9e7176838a031f6192724e0eecf9bc4c40444d066f1f6f89cbdd032268fb7c79828a246f966721e681928518f449cf73ea1a4f23e89b7ce2cf0959650229693cace237c8f2826f96437cb2389131f4884fe46f737e02d537927495211be6ac04e1067c94d53e89bb3cb2810f749d039292b8493f638f711b3f61835c4dbe1bf4348c849be76c4c93a2637ced9ba56f3679c52f051278991f1ee93a3e896a882a2481080a25aa6f9291347c8f9de4ac9189b3c7b94344e5e1c4914063ed584840e7321384f31136aa4431e3e41513679c5da4ac51e071d434283017c87cc0daa67c7dbeab2468f88eb7e1a4e424672476828b8582471f81a2644e3a48d0380840480a26071f24675839c7d1313a09bc85a267b90b44dde8b23e1d66b27f1f89b7daa12e94c2d0325ef704be035b89b7d86f1)
(k 9 14 0x2067b8813bc1f502cf518d527e7bb3d1610b22d02cf82845880a2c4188580c264753116769136fcdc9189ba2ca21bf3738e0ac3186518ef4584049f3bd165191b54768cfa08cf40830e6e6710361881cde829f2889f4e5212126fa060ac746847444c063edf112c31be36889338df47c48d1f96c047b9866fc75461befd1be8f99c224ce224971d23a969fb0145994264df5186f99e77cfc42d9f3747d168378909109759eecf11f4751267b7c1b61276833c7dbec75590942cc7246c310742d06d50c730e56113b8a6ecf41d04639aa45986354fb2113731cd5458d53e9be18edf61c0444dbe61bc42c8fa3c65e3c5be42c96c1d1e42d1314344e3a799cb290f344d0b9690b4594172cdcf16784bcdf89a2c4665680c24e56398433e12619136f90922cc32032f116cf2267bb7e8642489a068b20272b0d1e22c898433de86df1be4b50147b0cca4b40e70b67a2c67c2444d9edf25e9f9ee91b0cb233c7b03f679cc3cc7ec04e53093c979de44d9e573ea052ea5)))))
(br 90
(br 111
(k 8 12 0x47c4de3b0d13a4fc0c09d436533395852ca5051e225d3ae19c825d3a78d5c96a73374542c4e14e88725de33f8ec4c2c9393390619c83968b13e458bb476b843786f70c766e4a4545da8e9f33728705869370b34123a1a652829c4b123ae14ec1ca1a2644ca8cde66465061217ccdd3e10c4ca53131314c9f30d466561634320c3c60b1307e184c61e3054684910a3c97ca2485f258cdc5893f41e0a718ebfc144717688990644d15485e68d11544cce9911540e6e4860e9f399313e49c89b9453f058688aa1a512063ae0a71558494fa4cca48aaac839569f1291273c8e2ab8abcd62cd)
(k 9 15 0x9f394c9217271053c53e7289f6989f66bdc42d921c70b66bbc699de04da0c4c7cbfc436724c50d858e34adf61c7398fb355e4250d10baea924c489bc61aaf648cd34c938f1759a6ef1311c62a4c61a40d860a1a3f614c49a38c55a6ff1c6669a64c61af74fcbc6990d13246bc437cdd921c52b132d30891c67292886a648d7db264e4744a88d3893f7da862948d9bce4e50e11c49908311a717d886cce6e879cb4c9b9434dd2e3c426b84468a94350e25a8e91b432869bc352e719cb25fe49440d6270b94959258eb4dee2728d1c678a1a992c40f986ce50e4cb4ddea312a1c60a242992344c91b412c455b26262c49932490b4e8e0f22c50538aac08e84d053244d62e31320f3491f325264a23090538b4c898791c47d948449c556c9939194548ca261c62aaf11a25a469c6863ea5c484308e34308d2662a52c7e4e0cea59b919127b3c548ac7d5e23a7d071386323862b432328abed0ed37f871c4c58c2412f2789a12c915647423e8d26683157f9474bc35c9e12d377bcc46932588b12144c89958c34289622c5d6734f82a4e31f2630d02b9c6524c5437f8949c61a970e27f871868612c4435293fa167139842932494e27381841abe7375a7d924747f871818e119a61103279c438c35ee9f01c53af7978529c2588e1294432c63a12a7b1f4309c285206712bca44a51d0d305384e29d9f9432622896228c7da16424a51d262c920b2138cfdfe9761842c14e1252a5264288a5798f93fd32ef032cfc869c63a4749d0718ec35de1123ed044e446a64c98a87d8ecc4133318ab84234d2234c2504f9448654cc844a4863f8ae4850d4c63a717fa1da707))
(br 97
(br 88
(k 7 13 0x25c991e228d92226f125ea3c644b6970d0752548e2749586ca52efd066a06755191523ecd6488f3fc969f63eeca70cfc43593034bc1c25286bedfa535253941c68e8ec1c123475c71941c72bee7e97943465fefd4bbdc9b8757f9071ff1920e0757ec65ff2b2268c8ff3de6f1d4b827652709370b2978ec4de2df)
(br 84
(k 9 15 0x67649e2fd2668183a8db3719da6d52024de3a648fb23b379c9132631d46411cfac908ef17e87ec649bc74698409e265224718ed0cfb6aa5c0d564c0d3e1927d929384c9355a72f12d7c9378e89689d7dce6524860a205920fb4e99cc97091d225ab3f11d4e5052623eb24fb9f915485a6ff4bc1c3563e23b076984ec1c3ed1f9c93141d1f8eb54de1216ac1410b7e996527180ca5198c2d1f6abec8e9aaf13f8fd1f6d51fa6aa0e8307da3f0314336c15aad34f8fb19d1d253191c29489bc750509d2787537ca4e248c3ee7e97ca4f707131204ca1966e23b2f789437fa8c7d8fb41e4a1c4f14c646909318eb552ef70c97d90b978c94e5fe0a51d4bed312d33672c98f89c9c43aa8c41c140ca5f3fcea4193efb0eaa69f21452d9492f7082fcfc95a031f82854e3e9fa5e7b12f70a163ad312966a3a21440b362a2724f9c65ac98388ec1ce11fe41c649f841c75fef126a0719c9073f94bec419f63fd079690b44c70c1c1f652fb9fb25fa20e9732483b4c8c88722616fb12e44c4fc7da627d92224f72329f7d9c483832c75a622683cb5f649483a272d4759244ca1bfc76c7c3f67efb8ca048fa324b8752047169c84475ee23b1312b85bee7e42d139788ca272b10610689a1a271d7fbc5aac714723b3923af7839393862618e7b9aaff0ed4a6267b9fe0a2a1bfdaa978c937243031438ea42ff0c7708c73fd3780c4c4064a384f78ea4307070a76020d5a5bdd071f8289bc043563218e4bd0c3788e3392f378ebfc0df1d9f8c711d4a4a505384166d31d4bc4de2df)
(br 111
(k 7 9 0xc31d0c28ace49cc1c8ea029cc4c83bdc3692547d1d2c8ff9089f0b290a871d30892a4307273131ef1f80c143e880cde2a18f2b4de3a50c7fc75ee22441a6e7731c9ca5c4b98e57c9ca2b2f3f8971e49d9991e26f1)
(k 9 16 0x147373ec8d1162723b8cf3751b2450cce273331fb478986aa72679bb4c6993340c33b4daa9f25242e9a164fb22a8ca3b4305915d02266d330cde721a7431a73125a50e32811313394944d1e5125623a7589bc5fa0f2408a3191020fb4d28c75aa970a37d90164882c742899c2150215d21309d4c96987d993034f88535469bfc8f0611024e85923cc3399fc2c96a720629cca5a62047da82969923110213a7ed05052c92b399f8205462436d44cd24acfca193989b4dfe574bc1c3c5460699650b298391d405aa35420e526ac1c9e1647513183c743d946145ab019793950c8ea32fd23ad57f8e33c44e53f4bc72d0c8e9cb1f949437f9e247e02a304e57197bee524bdc67fbf41463a484f141a02d53f8699f683a14404f13c8699e27da14a2d54fbdc40cfb7884be5a754052e145a6575013c5922031f15f858fb42e7e4551d4643b92d4bcacfb7f88d05f7fb4cc98fce4858f78c9a63dd0b7890342d920614b9934d80cbd4611e4e5467506947947012429c92f052128a925908329d43299e722153efb11d47d15424c24552d80b24234ce1d49cca50595817cea8120aa09863a18592d3838ff10744d022272f8092f3fe3297095bfd0744cc229b2f80b248990b0ce0fe8f4bc4e5e4ad137fbc47f84bd3f256534183897bc447cee26d309f8389292b299fbedfa2044dcce40d074b92b27df620e89cac40c747f93781a7da61f592512167f88ec0c97bf5930120613e80c6480a571d7f91d193298589b8674a5a72f3fd3f89bc5aac7))))
(br 99
(br 84
(k 9 15 0x25c47dfed3324d510782897c4d0113f47d071d78847cdd0325f1323a294959699b1f0cda8a5b076488fc4d564141451e97c0c3c5ab13070b265f07699050479b51d52b4c4059ac93083dc1452c741f23dc163e41d3e831463d8a547a5c78907829594151d5291341df241dc2d322609770c2dfa0d3979cc4de069f3860ec93ec940a3036990525cd3519211291463ed342daa0714bc8f28e5a9783bb447cf6335f219b3f1943d902c985895a9420a61528a29f07b3e4fa66b24859f264a8e4a42c69be494a0a911053e63e415fe830d33a8d333a947c92976a0a9f1253e8f92730b66b260e4d44fcaf8a8f64fe1620e834fca48aa0e5783dca50b9fb25fa1927f3dc7f9224fd2d494ca3f5930b1fe10664a04913c67f130d34f8a57f9390fe9f0fefd0f6cd9fc649aa7694838d460a414324e32983844a443292d41992717c933192a334c8398c7daafb0818e9da3fd1f6a8aac1c83c4c70c7e0a081a19ab192330325b0710223ae19693906524c760b134b86ac644189720e871d1aa70820e3ad54491d5292f4752f1378896a33430671ab199b8a523b313e63f0355889cd427e0e13f073a94b2904ccf6cd276724fc1419a4a907311073f8ca26d5066ce49f9089ca8e6509cc0e8e838fbe5f6df)
(k 8 12 0x929aaf11467ebec3e5aa20a8d494fd7d8d51ab130ea929fafb69a74216899f5aa22d09116ff22a8cbec89a1222b0b33df6fd21689a12d546b241932f898a50c997c4e121c4cf13a52ca5f60898fc4c5065e1127ccbe264bdee0daa519a538fc2434e3e868245f31f81bb4226919393e0cd8ccc44e56b48be63efb6a86725a2669690b018ed0c10680d0e3a9d11d4054a2631d4ea3222a9105933a949d9b83e4ce91282283014e5f29d23a3a86721602a58fc0c414d53e5221ab3126a94a0acf272f94e85f2427c9d4909e26752bedbeab))
(br 100
(br 87
(k 9 14 0x89a17254344de164de262047da4484ac64e435137fbf41d5250eafb5189b909899de4ddf6757e840c947d9c42064a7dc4c1c4eb09798779f6fd0712063e1c48193bcd52224714c48983bcbe16f1112338891034121b3121689a1af19395532cd102589051de93c2478c4c9ba4f0b19e96889cf4fb3acce1cd231d7133b90d42c86c4e4f2f4c8974dca6a46fb247130f14493344d2eff0751ed2e19c5064e7b91bbc2c4e248d1322685cdd274cb3dfa16291c251912f1309784a2691bbc4b62680c7c8ca26ff10929b191de89d150233c9748e52465ff27799f412333e5b13a49090f1918e70b12d9ba4f139a89199efb1e313868424fb38a031f2820cf9cd05338594123a8accdfe7dcdc133374b672504997f886a5e990af437dc9d46212424ea3c53313122588597890d3c532fb086a2b33a69c221b154cbfc4cd2e26646ef09928e6e34c43667377f886a5d272127121a9989889a2b377db3dfa2731f1de8a8cf899130e3158f9194264f5322648d137791329a4cc063e1331544e4f4512d898fb8c845d04adcccfb8abfde68d226999137c88d11d999f52e2a444c79c8cea3cd1a8b12389a1a9908ccad13698eb9b83b9ec9fa6667266f39190b4348d4b9f5de19b092a484a448687166a649990143532336128d1093ba1a4dd09212ebae8f966851502aec8de27d8f838a5c86be485cc43e627410ea4091358c942050d3a86548913262a1a26f346c24227434364607166c2c38c3662992ba27d0d226435df233d90d24686a452e21286a26917c9f64ed5)
(k 8 12 0x504fb3f40fd8aa153e990eb34c7588f69c4cfd9290d3ac89b4d32434fd84bbc4b84b9a7133edfa3ac898ff44dfad31fa3bd1397c9d32cf0977988d116a51f5fa14a9f25daa07186c243f5157da1225aa53364a8f07d388716a86aa547e9aa929f4e6425d61ec3ed253e9c484a821f41e4facd92b56069f8383ebf4d53cc6aa2c6abac97778970e21c4e70707d3f83a91a7145877830ccd0989a3c99a46469c52efd0fe48d374fd16425d622c92c55134252ef32164265e50dfe4cd094964e1fe79ccc294cd85c966e13796c947e847a059a94a1b0983a8d9eb1))
(br 102
(br 87
(k 9 15 0x89aac8c898a641c612b191bf4435ee212e38f919858ab89840897c2562651c6899098fd5c899de7b91b54435197bb7c35666768f72341c626ab4c88287b4be32f747c4a52e82c4dbe1be5126a19edf8292725df2711da7ca0a817d8fb2ae3da65e20516ac94ed10b3f51f46bec3e5057d8d54a50589b7c7d9233ed1a1447ca0a715589523e256168d78a64cf391622c4415f68d518a0a34848fa1ee9b9d5f6b17e83abc447a6e096954151378a349383ac9e267baad32234f125c55c4c4bbbc4b858c2646f76a9373548c91977858cd52989a5c86a6267aac58867a348cac66a4550d7cbedbf2b1e20817b9c7051eeab0919c72f85bc532465053bdbe425053bcf71de7bc8daa9f1fa47dbe7c8a30974de26df8290b44c7bc8c789233e5571f11f828ef0e228281288f6f791a75ab010979ce124d52908f40d04b1898a3cac95c54a19418a9150998a9f34189c9c133418ac7d564041de67a092176a13470e3848ed1c74189c9c424b1c4e4eab2124247d3b6266787d10258c55de979189724a9d44d3f0cf97a2a12ecf89b7cab8f92c6da2835789c7c2a2f94d4e2928990e2b13e556282992c5c6534f950458a8252646ab099a0b8e2a0998aa4658df2ab1da58961a09397ca7627277d8df0e28093f90a671f0512064a184266c244a062607b3e6c29d1f2ab246d538c9e0af3)
(k 8 11 0x48e1276a5c978910aef347bec4bc97a3e7f6a91e1aaf12ad3ef712e12e92a8c4bbf4d58c9253548992386bf5e2ef22a83a2625e324dc913cdf64dc26e6779c7c7c897bcd2f091333ed2e75c641d4923ce4a17d37494b21e69738c5556df11a4b8f12ad3210b51cac9f928f10a391bbc4bc4c51d37458434e2754bbec8688f8cbddfa28c92a46fb83913227192ac8aa323de564651348bedbe5050912989a12970fe115b0cfd374b889a5d376fbede6cf))
(k 9 15 0x48d37212f707d435eef121a84a5c3c4fa3dc44d5f471ee3c4ee9146a643c4fa1e2f711d5290b44d3a974788ea5cf151c943dd3214596d2c48a3b2721a93c254652c92a421c646737dc1c41e62a0a12244e54353242420461418b272d054628c51a451d0a3938a31ff437ba0e32226af10d3891ef755842cff8ea3c8e9caa31ee7288c9c5174326691bbc21a59464f61221663b3347c4d2e146282598ecdc8aa324de3aff0519f4b28c8a38e93386bbde228e4566e83a2caf08f1233a9c68e972321cd3e48d194890d14385a1a83a32711ed06f77dbf428e4e15e4254727039a668284c8d1a27e8b2668aaaeaf7d91925b252328b24644c89a3e5b091192682748d90a5a929fb139f84fe269d3d884a74e2fb4bbcc3991e23af744cf39b83b88f433cdfe3fc8aa12f3286799ff1911a1241cc9a8f1c25996c4d2e47ca1bfc46666f75581191666efd8ebfde247d154643de86466672b08cbf4e69113741ce69f1fb130899f49d0fa4e9948ca34ee3f4952268aa328d2269d4bbcdf6df)))))))
(br 113
(br 71
(br 99
(k 9 14 0x4148d2bc3848d8d846c6c3891b1f45d46c908d7c8f97d91345c7c92f055ba741f32582840c95e212a66c959223446c1422b1746b24c22351908d70bc423679a4b3f3d883495f23cd254bc147c9ee4c47b3e636c93e87d092a067f0511545de68d1ee4967e19a46cfe2ac91e6204c992be5f6a911b495923f5257d91747d3f1528d11b3ce1285b241f69af1232858831d4e58b93f7e8968a99fc5de6fb3d8468a93ec6c85a272f10392bedf224a7ea32fb212618c37ec2c2a5193864a1172d505fb1325a4649fbec9fc4de60cd8ccfc4acb50392c5d2eb10c20c31d27e3679884a2e5b0b71312a728fd53612998f33962e610e58a90a39696c38c896a3b2f187392028ec9485a26fd2349292545e025b788468858cc4c4b64b0b096bcc80c6e2e4b64a3dcfaa91173990a45cfe4043f92a1fe4a80d2e36c364909116404fd849870b0fa23296ce58625a8cbf5171309696484a5a7293478c069a4652d798c94051540c619632d92c5d2e42ca91524b62ef322a8c895c55194abf416261cfd2e2c49fa2f2b3ccca4fd0964c95f6a5)
(k 9 14 0xf71ec3f5257b889aad197fa5c47d1a8a88d7b8fb132ab1327da34da264829f68d449293cc8ca0295bdc2651a589aaff4babc77a361df0d46dee0a58b86ac5d2eff12e1071952bdd4608bd5d4619a8b116a999bfc84bbc5287789980a965e08b9a52e4054b352a48bbbdaaf755b240fd41a2c8c9130c3197ea5dfe11d44d194bbf56241492bec829f62c5192428ea32d54bbfd5ec31322c5e2115afc4c954692522c7ca8e9955a2e1054668e266ab2662c67ec98b84ca34c9232b14bbcc2a60a2a59251c970975893f54c5e32d525a09758d1e32fd7f84689f9ec929fa9758c64589328baac51c9745d3225d62f109784858a5e268b84fe131326717799178db25debb11a1f44ca363e13f82a362e12f193c5621013c478a0cfea511a4bde29d2ec42d134054a11d405e32f46abc2329698c831631d2ece59fa5d8629e9d8839f97717152ab09fc5d2e4b53f27f175491729b03202af52c647c9014b8f70f7a6a7f1754c15aab7))
(br 74
(k 9 16 0x9cd0532a31e69711a3bca1bdd329f0f112ef31e2a3408a09f6fd08abed1fa0bcd1a13e94ad447d152acfb9c8b52ad3e08d8ac7cfb79d0450512f14c8a0a0255c8c85a322061a976aabc4352e22a4b8e2455c2a30f98dbbc86a3291878c8e36f71ee25daab14f83e470c549751835a5de6ff04b9c48faa5aaf712712786b552e7bbbd56c902a5aa977f811a64aa4b53f93e9916252bf4404fe4b84bb2552d57b87fa5c8288713e72bddf64bd1b25ee53dd6a990f7919018290d4bb555ec304bac48d9569912e5590d91b54848faf31e222aab415e612338a343e612ab6ac7d5e25c938ab27c973592709793c64fa16a6491b4d4563ef321a2a60a49ca099241d343ecfe3246496a330d4bb5423458a5e32fd7f8f10995a8993cd93270994194b171e678956af11b253159ba7c156a55188d2adfa162ab16249d56c9799dc4a4f984a1a8b849d13424f6a523286ac5fa44d1705d528a0c2519588b15a9ac808c9a09f5e69777aec8281ee9aa92c5920e527d630b253190e15490b528859ed62f11025494a0ea1f93e9727e4f9ed62fb7e90916319152c94148093e1fd5222e8493e97589ac548a692ea58c8a964a0a7d15e25d2745d1958bede611aa510945e3ec911712e469f4fb2f8f11e28d0f6c98faa444879a343c5fa3cd1afb52abd46c7)
(k 9 17 0x90a7f053dc7989c9e7414cbbc084a26b5a0bcd1a26f3f1218fbce0a127a096a78c2c8d16a26b0b78a0a3c4b5414fb16b1fa0ce446a0a2352b789d41de93ad48da0bcc4860a42cfd78a7d32af282989e223a7f2324c61b2f7b9de021ce2434ff39519e6ff09925e4eef1194351d10d404ff2f5189aa4e77c7477a630d6abdd56c90394fe990991927db54fea51056aaa5ee2d49720af7105405ef1b1f6435e23956b2f57b0c156828a593bcc5591a234ab93a655e21a992d44c890a3a8ccdd3e14aab414a89cac94388e91ab54bbcc529522a6a24653e4652ed523aa09418cbf5fe1e61dc3bd05faa505351af3282475413bbf54b191170eefd52886cd48dc5d32f11f2282f34687752893a2f411f2212cda0a5d32b504fc6d32294ab22e89a5de6c977aec24a8ba8d921f279a755e3ccfd1c2469faf11018e87f7988d51b2479893c2cf37ebed4a1e67ea34384fa3847d7ebc43f66a7cbed52c701313c5015dd3498b551b171f42627bb551ac35488baec3fb0c5dbf4415760455dc5c5d8f73fb0e3a3c5317ea0c48d05a0846d15a6aecd58b8fd414404a698577238489f1ccaf115919e2829fd868d1ee1fe1245caf1fb095daad4a22e4b848881a46826f55881a3e405417b9be0ad511d27c7b91d8dc051a234af25c47e827089aa869cc8e02f7829130f71b45c4f91d86837c6e02f778b0d3a23e8319c8e886a65067f23a971328fabc2963af708da0a3a4250d48d417c88d2945292182a3a426827f1326f8b8692341fe7e414f98da12a529a869214c5411bd1a998f85351b4111a52c7486a82f977aed6ab7)))
(br 93
(k 9 15 0x11aa327c3f6523f4f37fa94768fd2828ba8ca94692512ef30c2a0931418519e729146ff4bbf54a37cf319e3d8cf47bf44348f8d8cf19e9ba2e8f7ea0c23dfa3fc8ba3de69758c64769f23b4f9479010eea315e990e6df5290d4551b1177ea121ac831de2b411e617ccf25d177e9bf1958aac2ade66f82ea963fe82617c827e366913e55b7c27e36869843cd3e17ccf25d56717694d02f994ff419561fe7fa589f9bcc4559317fd05320be7cc6c435319ba83070f98d956df19e4b88ca82851fcbe232ff3ebcd62b51e6838ed3e483a351e1e6ed3e4a084fc6d0798a656a5043fc6c4244b8ce4cbfe62f312e3fd1b2363fe826133bf47f884cb652226ffa0c1d4ad310b9891780896c2d13216899c427e3e3accf85a2f01089b3cfa3e49784ac51e2c498a029945c1a69bcc5329f26e8ba3e3645cff1274253e1f5632910669894a4c734fc6c388399c4914f90958c344c91a1324de4b2d46d094f91b21a24d1394c25628f8390941c41d1ea911e4baac558975a83b92eab989c452956910a54262e8fa37010b51f64e8d87d46cab0be3ea3e12b179b2447d32948649624cc4e4a14b3514b29125649628f2164c6524c66a4d66e991924ca2a2654b178d88ad0424a99a96373514a5892b8a88ad5e37291325051a26b770fa19cafa1d054a106a5282a1a66970ce4ec41d8e8699b3d63177e84b53523e23d054a58c5dbef1)
(k 9 19 0x7e9466f9326acac9f404f3202354f3989b5151be4c9e6893e44fa567988ad85023cc6522f2b988df3553927c6a91340bce821ee5062ed580c8c7e8f92347ca2e91a05be0e28d246a0a05e6119809e67110d91a05aa970974088ba8ca0a2efd4687548c9f13927e82894c90b45c8b917409324fc8c4062e976abc47887ba2d5611a4ecacfd13f22e2a8cbcd2eb10ed10d40be5be50531141409e33920d323b4f91fe40d05e62342834347d0d31a043f90d47cce991413c51a18d021e31f4c5332b0f94087fc7e82f35188dbb4518f94294122af979a04a094121b2322b37989e2994f82053ef941c8aa0e4549cc35da2ac612562d631c3672817ca8c3fd413e55e419091f3154fa64455f23fc19c7ca1e2a83a0682f369886ce4ab156831a68587386a7ca08e67b9a62467321af74fc1c496163e61a2472783919454464f12adc242df32522a3e4fa24eff98c1e563847fc548fa6e4bc2c7c9c276c1c25a817c9db0d9ca8c22af9408899cc51932ff13e465134b823c550751a068258bcd9eb521a13f2272d42502f34b93b21ccf3847087338c1c6990d39a653e3cc1fe949293ea1b27838f129a858d893c1d0d6aa7d62116d50f76ac5d1912779c2449cf78c86abde2e203691ef531ff278d84ba3c93c6c45d2e93bce134d0f78b849daad389885202d527c529d68f8d89910a4ba3c9391749d2ef384cf422c89a5e4a46c7599f2f4c893b4c6988e359313891e977985288bbc5d7136acb424ccf46cf74c87ba2c699ee976ac3556c9)))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [122] [86, 98, 92, 104, 116] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e6)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5) h3 h15
